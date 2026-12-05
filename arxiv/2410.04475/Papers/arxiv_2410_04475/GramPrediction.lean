module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziao Qin, Haifan Yin, "Partial
   reciprocity-based precoding matrix prediction in FDD massive MIMO with mobility",
   arXiv:2410.04475 (v1), https://arxiv.org/abs/2410.04475v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2410_04475.PrecodingCarriers
public import Papers.arxiv_2410_04475.PronyInterpolation
public import TauCeti.Analysis.InnerProductSpace.MoorePenrose
public import TauCeti.LinearAlgebra.Eigenspace.Comp

/-!
# Channel Gram Matrix Eigenvector Prediction, Calibration, and Spectral Efficiency Invariance

Formalizes the channel Gram matrix precoding prediction scheme (EGVP-PRCGM), the wideband-to-Gram
eigenspace equivalence and strict eigenvector correlation theorem, normalization and inner-product
phase alignment, Moore-Penrose pseudoinverse weight calibration, end-to-end Prony interpolated
eigenvector uniqueness, and multi-user EZF spectral efficiency phase invariance for
`arXiv:2410.04475v1` (`bare_jrnl.tex`).

## Main declarations

- `Papers.arxiv_2410_04475.angleDelayInter`,
  `Papers.arxiv_2410_04475.channelGramMatrix_truncatedDftChannel_apply`,
  `Papers.arxiv_2410_04475.channelGramMatrix_doppler_truncated_apply`: sparse Gram entries.
- `Papers.arxiv_2410_04475.gramEigenvectorSample`,
  `Papers.arxiv_2410_04475.gramWidebandEigenspaceEquiv`,
  `Papers.arxiv_2410_04475.existsUnique_gramEigenvectorSample_eq_smul`: eigenspace isomorphism
  and strict proportionality of Gram eigenvector samples under a simple nonzero eigenvalue.
- `Papers.arxiv_2410_04475.normalizedGramSample`, `Papers.arxiv_2410_04475.norm_unitPhaseAlign`,
  `Papers.arxiv_2410_04475.rawPhaseAlign_div_norm_eq_unitPhaseAlign`,
  `Papers.arxiv_2410_04475.unitPhaseAlign_unit_smul`,
  `Papers.arxiv_2410_04475.calibratedChannelWeight`,
  `Papers.arxiv_2410_04475.calibratedChannelWeight_eq_canonicalChannelWeight`,
  `Papers.arxiv_2410_04475.calibratedChannelWeight_rawPhaseAlign_normalizedGramSample`:
  normalization, phase alignment, and rank-free Moore-Penrose weight calibration.
- `Papers.arxiv_2410_04475.ezfUserSinr`, `Papers.arxiv_2410_04475.ezfSpectralEfficiency`,
  `Papers.arxiv_2410_04475.integral_ezfSpectralEfficiency_unit_phase_invariant`,
  `Papers.arxiv_2410_04475.egvpPrcgm_interpolated_eigenvector_unique`: multi-user SINR and SE
  phase invariance and end-to-end EGVP-PRCGM interpolated eigenvector uniqueness.

## Source correspondence

- `eigenvector phase align` (`bare_jrnl.tex:498-511, 627, 637`): `rawPhaseAlign_unit_smul`,
  `unitPhaseAlign_unit_smul`, `norm_unitPhaseAlign`,
  `rawPhaseAlign_div_norm_eq_smul_unitPhaseAlign`, `rawPhaseAlign_div_norm_eq_unitPhaseAlign`.
- `channel gram matrix definition`, `channel relevance reciprocity` (`bare_jrnl.tex:572-591`):
  `angleDelayInter`, `channelGramMatrix_truncatedDftChannel_apply`,
  `channelGramMatrix_doppler_truncated_apply`.
- `evd of channel gram matrix`, `eigenvector sample from channel relevance`, `Theorem 2`,
  `Appendix Theorem 2`, `channel weight definition`, `channel weight definition ergodic`,
  `weight diviation` (`bare_jrnl.tex:592-612, 819-839`): `gramEigenvectorSample`,
  `gramWidebandEigenspaceEquiv`, `hasEigenvalue_widebandMatrix_iff_channelGramMatrix`,
  `finrank_eigenspace_widebandMatrix_eq_channelGramMatrix`, `widebandMatrix_gramEigenvectorSample`,
  `existsUnique_gramEigenvectorSample_eq_smul`, `norm_gramScalarFactor_of_unit_eigenvectors`.
- `channel weight unify`, `channel weight calibarated` (`bare_jrnl.tex:613-637`):
  `normalizedGramSample`, `orthonormal_normalizedGramSample`,
  `normalizedGramSample_eq_unit_phase_smul`, `calibratedChannelWeight`, `calibratedWeightMatrix`,
  `channelMatrix_mul_calibratedWeightMatrix_eq`,
  `calibratedChannelWeight_eq_canonicalChannelWeight`,
  `calibratedChannelWeight_unitPhaseAlign_eq_init_phase`,
  `calibratedChannelWeight_unitPhaseAlign_normalizedGramSample`,
  `calibratedChannelWeight_rawPhaseAlign_eq_init_phase`,
  `calibratedChannelWeight_rawPhaseAlign_normalizedGramSample`.
- Spectral efficiency phase invariance and end-to-end EGVP-PRCGM prediction
  (`bare_jrnl.tex:637, 645, 647`): `ezfUserSinr`, `ezfSpectralEfficiency`,
  `ezfUserSinr_unit_phase_invariant`, `ezfSpectralEfficiency_unit_phase_invariant`,
  `integral_ezfSpectralEfficiency_unit_phase_invariant`,
  `egvpPrcgm_interpolated_eigenvector_unique`.

## Formalization notes

Simple-eigenvalue hypothesis made explicit in `existsUnique_gramEigenvectorSample_eq_smul` and
factor-order correction (`H^† * U_bar` vs `U_bar * H^†`) in `calibratedWeightMatrix` (see
`Papers/arxiv_2410_04475/README.md`).
-/

public section

namespace Papers.arxiv_2410_04475

open Matrix MeasureTheory
open scoped InnerProductSpace Matrix ComplexConjugate ComplexOrder

/-! ### Section 1: Sparse Channel Gram Matrix via Angle-Delay Support Intersections -/

/-- Intersection `S_j ∩ S_r` of the selected angle-delay index supports of two receive antennas. -/
def angleDelayInter {ι : Type*} [DecidableEq ι] (S_r S_j : Finset ι) : Finset ι := S_j ∩ S_r

theorem angleDelayInter_def {ι : Type*} [DecidableEq ι] (S_r S_j : Finset ι) :
    angleDelayInter S_r S_j = S_j ∩ S_r := by rfl

@[simp]
theorem mem_angleDelayInter {ι : Type*} [DecidableEq ι] {S_r S_j : Finset ι} {n : ι} :
    n ∈ angleDelayInter S_r S_j ↔ n ∈ S_j ∧ n ∈ S_r := Finset.mem_inter

/-- Sparse evaluation of the channel Gram matrix entry `(j, r)` for support-truncated orthonormal
basis channels as a sum over `angleDelayInter (S r) (S j)`. -/
theorem channelGramMatrix_truncatedDftChannel_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    {N_r : ℕ} (q : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) (S : Fin N_r → Finset ι)
    (g : Fin N_r → ι → ℂ) (j r : Fin N_r) :
    channelGramMatrix (fun k ↦ truncatedDftChannel q (S k) (g k)) j r =
      ∑ n ∈ angleDelayInter (S r) (S j), star (g j n) * g r n := by
  rw [channelGramMatrix_apply, inner_truncatedDftChannel, angleDelayInter_def]

/-- Multi-Doppler amplitude form of the sparse channel Gram matrix entry `(j, r)` over the shared
angle-delay support `angleDelayInter (S r) (S j)`. -/
theorem channelGramMatrix_doppler_truncated_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    {N_r M : ℕ} (q : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι)) (S : Fin N_r → Finset ι)
    (a : Fin N_r → ι → Fin M → ℂ) (w : Fin N_r → ι → Fin M → ℝ) (t : ℝ) (j r : Fin N_r) :
    channelGramMatrix
        (fun k ↦ truncatedDftChannel q (S k) (dopplerAmplitude (a k) (w k) t)) j r =
      ∑ n ∈ angleDelayInter (S r) (S j),
        star (∑ m : Fin M, a j n m * Complex.exp (Complex.I * (w j n m : ℂ) * (t : ℂ))) *
          ∑ m : Fin M, a r n m * Complex.exp (Complex.I * (w r n m : ℂ) * (t : ℂ)) := by
  rw [channelGramMatrix_truncatedDftChannel_apply]; simp only [dopplerAmplitude_apply]

/-! ### Section 2: Wideband-Gram Eigenspace Isomorphism and Strict Correlation -/

/-- Unnormalized eigenvector sample `∑ j, lam_tilde j • h j` reconstructed from a channel Gram
matrix weight vector `lam_tilde`. -/
def gramEigenvectorSample {ι : Type*} {N_r : ℕ} (h : Fin N_r → EuclideanSpace ℂ ι)
    (lam_tilde : EuclideanSpace ℂ (Fin N_r)) : EuclideanSpace ℂ ι :=
  linearCombChannel h lam_tilde.ofLp

theorem gramEigenvectorSample_def {ι : Type*} {N_r : ℕ} (h : Fin N_r → EuclideanSpace ℂ ι)
    (lam_tilde : EuclideanSpace ℂ (Fin N_r)) :
    gramEigenvectorSample h lam_tilde = linearCombChannel h lam_tilde.ofLp := by rfl

@[simp]
theorem gramEigenvectorSample_eq_toEuclideanLin {ι : Type*} {N_r : ℕ}
    (h : Fin N_r → EuclideanSpace ℂ ι) (lam_tilde : EuclideanSpace ℂ (Fin N_r)) :
    gramEigenvectorSample h lam_tilde = (channelMatrix h).toEuclideanLin lam_tilde := by
  rw [gramEigenvectorSample_def, toEuclideanLin_channelMatrix_apply]

section GramSampleInner
variable {ι : Type*} [Fintype ι] {N_r : ℕ}

/-- Inner product of two Gram-reconstructed eigenvector samples when the second weight vector is a
`χ`-eigenvector of `channelGramMatrix h`. -/
theorem inner_gramEigenvectorSample_of_eigenvector {h : Fin N_r → EuclideanSpace ℂ ι} {χ : ℂ}
    (lam₁ : EuclideanSpace ℂ (Fin N_r)) {lam₂ : EuclideanSpace ℂ (Fin N_r)}
    (heig : (channelGramMatrix h).toEuclideanLin lam₂ = χ • lam₂) :
    ⟪gramEigenvectorSample h lam₁, gramEigenvectorSample h lam₂⟫_ℂ = χ * ⟪lam₁, lam₂⟫_ℂ := by
  rw [gramEigenvectorSample_def, gramEigenvectorSample_def, inner_linearCombChannel]
  change ⟪lam₁, (channelGramMatrix h).toEuclideanLin lam₂⟫_ℂ = χ * ⟪lam₁, lam₂⟫_ℂ
  rw [heig, inner_smul_right]

/-- Euclidean norm of `gramEigenvectorSample h lam_tilde` for a nonnegative real eigenvalue `χ` of
`channelGramMatrix h`. -/
theorem norm_gramEigenvectorSample_of_eigenvector {h : Fin N_r → EuclideanSpace ℂ ι} {χ : ℝ}
    {lam_tilde : EuclideanSpace ℂ (Fin N_r)} (hχ : 0 ≤ χ)
    (heig : (channelGramMatrix h).toEuclideanLin lam_tilde = (χ : ℂ) • lam_tilde) :
    ‖gramEigenvectorSample h lam_tilde‖ = Real.sqrt χ * ‖lam_tilde‖ := by
  have hsq : ‖gramEigenvectorSample h lam_tilde‖ ^ 2 = (Real.sqrt χ * ‖lam_tilde‖) ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ),
      inner_gramEigenvectorSample_of_eigenvector lam_tilde heig, RCLike.re_to_complex,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      ← RCLike.re_to_complex, inner_self_eq_norm_sq (𝕜 := ℂ), mul_pow, Real.sq_sqrt hχ]
  nlinarith [norm_nonneg (gramEigenvectorSample h lam_tilde),
    mul_nonneg (Real.sqrt_nonneg χ) (norm_nonneg lam_tilde)]

/-- When `χ > 0` and both `u` and `lam_tilde` have unit Euclidean norm, any proportionality scalar
`δ` satisfying `gramEigenvectorSample h lam_tilde = δ • u` has modulus `‖δ‖ = √χ` and is nonzero. -/
theorem norm_gramScalarFactor_of_unit_eigenvectors {h : Fin N_r → EuclideanSpace ℂ ι} {χ : ℝ}
    {u : EuclideanSpace ℂ ι} {lam_tilde : EuclideanSpace ℂ (Fin N_r)} {δ : ℂ}
    (hχ : 0 < χ) (hu : ‖u‖ = 1) (hlam : ‖lam_tilde‖ = 1)
    (heig_lam : (channelGramMatrix h).toEuclideanLin lam_tilde = (χ : ℂ) • lam_tilde)
    (hδ : gramEigenvectorSample h lam_tilde = δ • u) :
    ‖δ‖ = Real.sqrt χ ∧ δ ≠ 0 := by
  have hnorm : ‖δ‖ = Real.sqrt χ := by
    calc ‖δ‖ = ‖δ‖ * ‖u‖ := by rw [hu, mul_one]
      _ = ‖δ • u‖ := (norm_smul δ u).symm
      _ = ‖gramEigenvectorSample h lam_tilde‖ := by rw [hδ]
      _ = Real.sqrt χ * ‖lam_tilde‖ := norm_gramEigenvectorSample_of_eigenvector hχ.le heig_lam
      _ = Real.sqrt χ := by rw [hlam, mul_one]
  exact ⟨hnorm, norm_ne_zero_iff.mp (hnorm ▸ (Real.sqrt_pos.mpr hχ).ne')⟩

end GramSampleInner

section GramWidebandEquiv
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {N_r : ℕ}

/-- Linear isomorphism carrying the nonzero `χ`-eigenspace of `(channelGramMatrix h).toEuclideanLin`
onto the `χ`-eigenspace of `(widebandMatrix h).toEuclideanLin` via
`(channelMatrix h).toEuclideanLin`, with inverse given by `canonicalChannelWeight h χ`. -/
noncomputable def gramWidebandEigenspaceEquiv (h : Fin N_r → EuclideanSpace ℂ ι) {χ : ℂ}
    (hχ : χ ≠ 0) :
    Module.End.eigenspace (channelGramMatrix h).toEuclideanLin χ ≃ₗ[ℂ]
      Module.End.eigenspace (widebandMatrix h).toEuclideanLin χ :=
  (LinearEquiv.ofEq _ _ (congrArg (Module.End.eigenspace · χ)
      (toEuclideanLin_channelGramMatrix_eq_comp h))).trans
    ((Module.End.eigenspaceCompEquiv (channelMatrix h).toEuclideanLin
        ((channelMatrix h)ᴴ).toEuclideanLin hχ.isUnit).trans
      (LinearEquiv.ofEq _ _ (congrArg (Module.End.eigenspace · χ)
        (toEuclideanLin_widebandMatrix_eq_comp h).symm)))

@[simp]
theorem gramWidebandEigenspaceEquiv_apply (h : Fin N_r → EuclideanSpace ℂ ι) {χ : ℂ} (hχ : χ ≠ 0)
    (x : Module.End.eigenspace (channelGramMatrix h).toEuclideanLin χ) :
    (gramWidebandEigenspaceEquiv h hχ x : EuclideanSpace ℂ ι) = gramEigenvectorSample h x.1 := by
  dsimp only [gramWidebandEigenspaceEquiv]
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.coe_ofEq_apply,
    Module.End.coe_eigenspaceCompEquiv_apply, LinearEquiv.coe_ofEq_apply,
    ← gramEigenvectorSample_eq_toEuclideanLin]

@[simp]
theorem gramWidebandEigenspaceEquiv_symm_apply (h : Fin N_r → EuclideanSpace ℂ ι) {χ : ℂ}
    (hχ : χ ≠ 0) (y : Module.End.eigenspace (widebandMatrix h).toEuclideanLin χ) :
    ((gramWidebandEigenspaceEquiv h hχ).symm y : EuclideanSpace ℂ (Fin N_r)) =
      WithLp.toLp 2 (canonicalChannelWeight h χ y.1) := by
  have hcoe : ((gramWidebandEigenspaceEquiv h hχ).symm y : EuclideanSpace ℂ (Fin N_r)) =
      ((hχ.isUnit.unit⁻¹ : ℂˣ) : ℂ) • ((channelMatrix h)ᴴ).toEuclideanLin y.1 := by
    dsimp only [gramWidebandEigenspaceEquiv]
    rw [LinearEquiv.symm_trans_apply, LinearEquiv.symm_trans_apply, LinearEquiv.ofEq_symm,
      LinearEquiv.ofEq_symm, LinearEquiv.coe_ofEq_apply,
      Module.End.coe_eigenspaceCompEquiv_symm_apply, LinearEquiv.coe_ofEq_apply]
  have hunit : ((hχ.isUnit.unit⁻¹ : ℂˣ) : ℂ) = χ⁻¹ := by
    rw [Units.val_inv_eq_inv_val, IsUnit.unit_spec]
  rw [hcoe, hunit]; ext j
  rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    toEuclideanLin_conjTranspose_channelMatrix_apply]
  exact (canonicalChannelWeight_apply h χ y.1 j).symm

/-- Wideband covariance and channel Gram matrices share the same nonzero eigenvalues. -/
theorem hasEigenvalue_widebandMatrix_iff_channelGramMatrix (h : Fin N_r → EuclideanSpace ℂ ι)
    {χ : ℂ} (hχ : χ ≠ 0) :
    Module.End.HasEigenvalue (widebandMatrix h).toEuclideanLin χ ↔
      Module.End.HasEigenvalue (channelGramMatrix h).toEuclideanLin χ := by
  rw [Module.End.hasEigenvalue_iff, Module.End.hasEigenvalue_iff,
    ← Submodule.nontrivial_iff_ne_bot, ← Submodule.nontrivial_iff_ne_bot]
  exact (gramWidebandEigenspaceEquiv h hχ).symm.toEquiv.nontrivial_congr

/-- At every `χ ≠ 0`, the `χ`-eigenspaces of `widebandMatrix h` and `channelGramMatrix h` have
equal finite dimension. -/
theorem finrank_eigenspace_widebandMatrix_eq_channelGramMatrix (h : Fin N_r → EuclideanSpace ℂ ι)
    {χ : ℂ} (hχ : χ ≠ 0) :
    Module.finrank ℂ (Module.End.eigenspace (widebandMatrix h).toEuclideanLin χ) =
      Module.finrank ℂ (Module.End.eigenspace (channelGramMatrix h).toEuclideanLin χ) :=
  (gramWidebandEigenspaceEquiv h hχ).symm.finrank_eq

/-- Every `χ`-eigenvector of `channelGramMatrix h` maps via `gramEigenvectorSample h` to a
`χ`-eigenvector of `widebandMatrix h`. -/
theorem widebandMatrix_gramEigenvectorSample {h : Fin N_r → EuclideanSpace ℂ ι} {χ : ℂ}
    {lam_tilde : EuclideanSpace ℂ (Fin N_r)}
    (heig : (channelGramMatrix h).toEuclideanLin lam_tilde = χ • lam_tilde) :
    (widebandMatrix h).toEuclideanLin (gramEigenvectorSample h lam_tilde) =
      χ • gramEigenvectorSample h lam_tilde := by
  rw [toEuclideanLin_widebandMatrix_eq_comp, gramEigenvectorSample_eq_toEuclideanLin,
    LinearMap.comp_apply]
  have hcomp := congrArg (channelMatrix h).toEuclideanLin heig
  rwa [toEuclideanLin_channelGramMatrix_eq_comp, LinearMap.comp_apply, map_smul] at hcomp

private lemma existsUnique_eq_smul_of_finrank_eq_one {V : Type*} [AddCommGroup V] [Module ℂ V]
    {p : Submodule ℂ V} (hdim : Module.finrank ℂ p = 1) {v w : V} (hv : v ∈ p) (hv0 : v ≠ 0)
    (hw : w ∈ p) : ∃! δ : ℂ, w = δ • v := by
  let v₀ : p := ⟨v, hv⟩
  have hv₀ : v₀ ≠ 0 := fun h ↦ hv0 (congrArg Subtype.val h)
  have hli : LinearIndependent ℂ (fun _ : Fin 1 ↦ v₀) := Fintype.linearIndependent_iff.mpr
    fun g hg i ↦ by
      rw [Fin.sum_univ_one] at hg; rw [Subsingleton.elim i 0]
      exact (smul_eq_zero.mp hg).resolve_right hv₀
  have hspan := hli.span_eq_top_of_card_eq_finrank (by rw [Fintype.card_fin, hdim])
  have hmem : (⟨w, hw⟩ : p) ∈ Submodule.span ℂ ({v₀} : Set p) := by
    rw [← Set.range_const (ι := Fin 1) (c := v₀), hspan]; exact Submodule.mem_top
  obtain ⟨δ, hδ⟩ := Submodule.mem_span_singleton.mp hmem
  have hw_eq : w = δ • v := (congrArg Subtype.val hδ).symm
  refine ⟨δ, hw_eq, fun δ' hδ' ↦ sub_eq_zero.mp ((smul_eq_zero.mp ?_).resolve_right hv0)⟩
  rw [sub_smul, ← hδ', ← hw_eq, sub_self]

/-- Under a simple nonzero eigenvalue `χ ≠ 0` of `widebandMatrix h`, any Gram eigenvector
`lam_tilde` is uniquely proportional to `canonicalChannelWeight h χ u`, and
`gramEigenvectorSample h lam_tilde` is uniquely proportional to `u`. -/
theorem existsUnique_gramEigenvectorSample_eq_smul {h : Fin N_r → EuclideanSpace ℂ ι} {χ : ℂ}
    {u : EuclideanSpace ℂ ι} {lam_tilde : EuclideanSpace ℂ (Fin N_r)} (hχ : χ ≠ 0) (hu0 : u ≠ 0)
    (hsimple : Module.finrank ℂ (Module.End.eigenspace (widebandMatrix h).toEuclideanLin χ) = 1)
    (heig_u : (widebandMatrix h).toEuclideanLin u = χ • u)
    (heig_lam : (channelGramMatrix h).toEuclideanLin lam_tilde = χ • lam_tilde) :
    (∃! δ : ℂ, lam_tilde = δ • WithLp.toLp 2 (canonicalChannelWeight h χ u)) ∧
      (∃! δ : ℂ, gramEigenvectorSample h lam_tilde = δ • u) ∧
      gramEigenvectorSample h lam_tilde =
        (⟪u, gramEigenvectorSample h lam_tilde⟫_ℂ / (‖u‖ ^ 2 : ℂ)) • u := by
  have hlam0 : WithLp.toLp 2 (canonicalChannelWeight h χ u) ≠ 0 := fun h0 ↦ hu0 (by
    rw [← linearCombChannel_canonicalChannelWeight_of_eigenvector hχ heig_u,
      ← toEuclideanLin_channelMatrix_apply (x := WithLp.toLp 2 (canonicalChannelWeight h χ u)),
      h0, map_zero])
  have hdim_gram :
      Module.finrank ℂ (Module.End.eigenspace (channelGramMatrix h).toEuclideanLin χ) = 1 := by
    rwa [← finrank_eigenspace_widebandMatrix_eq_channelGramMatrix h hχ]
  have huniq_lam := existsUnique_eq_smul_of_finrank_eq_one hdim_gram
    (Module.End.mem_eigenspace_iff.mpr
      (channelGramMatrix_canonicalChannelWeight_of_eigenvector hχ heig_u))
    hlam0 (Module.End.mem_eigenspace_iff.mpr heig_lam)
  have huniq_u := existsUnique_eq_smul_of_finrank_eq_one hsimple
    (Module.End.mem_eigenspace_iff.mpr heig_u) hu0
    (Module.End.mem_eigenspace_iff.mpr (widebandMatrix_gramEigenvectorSample heig_lam))
  refine ⟨huniq_lam, huniq_u, ?_⟩
  obtain ⟨δ, hδ, -⟩ := huniq_u
  have hnorm0 : (‖u‖ ^ 2 : ℂ) ≠ 0 := by exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr hu0)
  have hformula : ⟪u, gramEigenvectorSample h lam_tilde⟫_ℂ / (‖u‖ ^ 2 : ℂ) = δ := by
    rw [hδ, inner_smul_right, inner_self_eq_norm_sq_to_K]
    exact mul_div_cancel_right₀ δ hnorm0
  rw [hformula, hδ]

/-- Companion form of `existsUnique_gramEigenvectorSample_eq_smul` assuming simplicity directly on
the `χ`-eigenspace of `channelGramMatrix h`. -/
theorem existsUnique_gramEigenvectorSample_eq_smul_of_finrank_gram
    {h : Fin N_r → EuclideanSpace ℂ ι} {χ : ℂ}
    {u : EuclideanSpace ℂ ι} {lam_tilde : EuclideanSpace ℂ (Fin N_r)}
    (hχ : χ ≠ 0) (hu0 : u ≠ 0)
    (hsimple : Module.finrank ℂ (Module.End.eigenspace (channelGramMatrix h).toEuclideanLin χ) = 1)
    (heig_u : (widebandMatrix h).toEuclideanLin u = χ • u)
    (heig_lam : (channelGramMatrix h).toEuclideanLin lam_tilde = χ • lam_tilde) :
    (∃! δ : ℂ, lam_tilde = δ • WithLp.toLp 2 (canonicalChannelWeight h χ u)) ∧
      (∃! δ : ℂ, gramEigenvectorSample h lam_tilde = δ • u) ∧
      gramEigenvectorSample h lam_tilde =
        (⟪u, gramEigenvectorSample h lam_tilde⟫_ℂ / (‖u‖ ^ 2 : ℂ)) • u :=
  existsUnique_gramEigenvectorSample_eq_smul hχ hu0
    ((finrank_eigenspace_widebandMatrix_eq_channelGramMatrix h hχ).trans hsimple) heig_u heig_lam

end GramWidebandEquiv

/-! ### Section 3: Normalization, Phase Alignment, Calibration, and SE Invariance -/

section CalibrationAndPhaseInvariance
variable {ι : Type*} [Fintype ι] {N_r : ℕ}

/-- Normalized eigenvector sample `‖u_{r,g}‖⁻¹ • u_{r,g}` reconstructed from a Gram eigenvector. -/
noncomputable def normalizedGramSample (h : Fin N_r → EuclideanSpace ℂ ι)
    (lam_tilde : EuclideanSpace ℂ (Fin N_r)) : EuclideanSpace ℂ ι :=
  (‖gramEigenvectorSample h lam_tilde‖ : ℂ)⁻¹ • gramEigenvectorSample h lam_tilde

theorem normalizedGramSample_def (h : Fin N_r → EuclideanSpace ℂ ι)
    (lam_tilde : EuclideanSpace ℂ (Fin N_r)) :
    normalizedGramSample h lam_tilde =
      (‖gramEigenvectorSample h lam_tilde‖ : ℂ)⁻¹ • gramEigenvectorSample h lam_tilde := by rfl

/-- Orthonormal Gram eigenvectors corresponding to strictly positive eigenvalues produce
orthonormal unit eigenvectors of `widebandMatrix h` upon normalization. -/
theorem orthonormal_normalizedGramSample {κ : Type*} [DecidableEq ι]
    (h : Fin N_r → EuclideanSpace ℂ ι) {lam_tilde : κ → EuclideanSpace ℂ (Fin N_r)}
    {χ : κ → ℝ} (horth : Orthonormal ℂ lam_tilde)
    (heig : ∀ r : κ, 0 < χ r ∧
      (channelGramMatrix h).toEuclideanLin (lam_tilde r) = (χ r : ℂ) • lam_tilde r) :
    Orthonormal ℂ (fun r ↦ normalizedGramSample h (lam_tilde r)) ∧
      ∀ r : κ, ‖normalizedGramSample h (lam_tilde r)‖ = 1 ∧
        (widebandMatrix h).toEuclideanLin (normalizedGramSample h (lam_tilde r)) =
          (χ r : ℂ) • normalizedGramSample h (lam_tilde r) := by
  have hnorm_sample (r : κ) : 0 < ‖gramEigenvectorSample h (lam_tilde r)‖ := by
    rw [norm_gramEigenvectorSample_of_eigenvector (heig r).1.le (heig r).2, horth.1 r, mul_one]
    exact Real.sqrt_pos.mpr (heig r).1
  have hunit (r : κ) : ‖normalizedGramSample h (lam_tilde r)‖ = 1 := by
    rw [normalizedGramSample_def, norm_smul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg _)]
    exact inv_mul_cancel₀ (hnorm_sample r).ne'
  refine ⟨⟨hunit, fun {r j} hrj ↦ ?_⟩, fun r ↦ ⟨hunit r, ?_⟩⟩
  · dsimp only
    rw [normalizedGramSample_def, normalizedGramSample_def, inner_smul_left, inner_smul_right,
      inner_gramEigenvectorSample_of_eigenvector (lam_tilde r) (heig j).2, horth.2 hrj, mul_zero,
      mul_zero, mul_zero]
  · rw [normalizedGramSample_def, map_smul, widebandMatrix_gramEigenvectorSample (heig r).2,
      smul_comm]

/-- Under a simple positive eigenvalue `χ > 0` with unit `u` and `lam_tilde`, the normalized Gram
eigenvector sample differs from `u` by a unit-modulus complex phase factor `ζ` (`‖ζ‖ = 1`). -/
theorem normalizedGramSample_eq_unit_phase_smul [DecidableEq ι]
    {h : Fin N_r → EuclideanSpace ℂ ι} {χ : ℝ}
    {u : EuclideanSpace ℂ ι} {lam_tilde : EuclideanSpace ℂ (Fin N_r)}
    (hχ : 0 < χ) (hu : ‖u‖ = 1) (hlam : ‖lam_tilde‖ = 1)
    (hsimple : Module.finrank ℂ
      (Module.End.eigenspace (widebandMatrix h).toEuclideanLin (χ : ℂ)) = 1)
    (heig_u : (widebandMatrix h).toEuclideanLin u = (χ : ℂ) • u)
    (heig_lam : (channelGramMatrix h).toEuclideanLin lam_tilde = (χ : ℂ) • lam_tilde) :
    ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ normalizedGramSample h lam_tilde = ζ • u := by
  have hχc : (χ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hχ.ne'
  have hu0 : u ≠ 0 := by rw [← norm_ne_zero_iff, hu]; exact one_ne_zero
  obtain ⟨-, -, hδ⟩ := existsUnique_gramEigenvectorSample_eq_smul hχc hu0 hsimple heig_u heig_lam
  let δ : ℂ := ⟪u, gramEigenvectorSample h lam_tilde⟫_ℂ / (‖u‖ ^ 2 : ℂ)
  have hδ' : gramEigenvectorSample h lam_tilde = δ • u := hδ
  have hδ_norm : ‖δ‖ = Real.sqrt χ :=
    (norm_gramScalarFactor_of_unit_eigenvectors hχ hu hlam heig_lam hδ').1
  have hsqrt_pos : 0 < Real.sqrt χ := Real.sqrt_pos.mpr hχ
  refine ⟨δ / (Real.sqrt χ : ℂ), ?_, ?_⟩
  · rw [norm_div, hδ_norm, Complex.norm_real, Real.norm_of_nonneg hsqrt_pos.le,
      div_self hsqrt_pos.ne']
  · rw [normalizedGramSample_def, norm_gramEigenvectorSample_of_eigenvector hχ.le heig_lam,
      hlam, mul_one, hδ', smul_smul]
    congr 1; ring

private lemma star_mul_self_of_norm_eq_one {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    (starRingEnd ℂ) ζ * ζ = 1 := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hζ]; norm_num

/-- Raw inner-product phase alignment eliminates any unit-modulus EVD phase `ζ` (`‖ζ‖ = 1`) at the
current subframe, leaving only the initial-subframe scalar `ζ_in`. -/
theorem rawPhaseAlign_unit_smul (u u_in : EuclideanSpace ℂ ι) {ζ : ℂ} (ζ_in : ℂ) (hζ : ‖ζ‖ = 1) :
    rawPhaseAlign (ζ • u) (ζ_in • u_in) = ζ_in • rawPhaseAlign u u_in := by
  rw [rawPhaseAlign_def, rawPhaseAlign_def, phaseShift_apply, phaseShift_apply, inner_smul_left,
    inner_smul_right, smul_smul, smul_smul]
  congr 1
  calc ((starRingEnd ℂ) ζ * (ζ_in * ⟪u, u_in⟫_ℂ)) * ζ
    _ = ((starRingEnd ℂ) ζ * ζ) * (ζ_in * ⟪u, u_in⟫_ℂ) := by ring
    _ = ζ_in * ⟪u, u_in⟫_ℂ := by rw [star_mul_self_of_norm_eq_one hζ, one_mul]

/-- Unit-modulus inner-product phase alignment eliminates any current-subframe EVD phase `ζ`
(`‖ζ‖ = 1`), leaving only the constant initial-subframe unit phase `ζ_in` (`‖ζ_in‖ = 1`). -/
theorem unitPhaseAlign_unit_smul (u u_in : EuclideanSpace ℂ ι) {ζ ζ_in : ℂ}
    (hζ : ‖ζ‖ = 1) (hζ_in : ‖ζ_in‖ = 1) :
    unitPhaseAlign (ζ • u) (ζ_in • u_in) = ζ_in • unitPhaseAlign u u_in := by
  have hnorm_shift : ‖phaseShift (ζ • u) (ζ_in • u_in)‖ = ‖phaseShift u u_in‖ := by
    rw [phaseShift_apply, phaseShift_apply, inner_smul_left, inner_smul_right, norm_mul, norm_mul,
      Complex.norm_conj, hζ, hζ_in, one_mul, one_mul]
  rw [unitPhaseAlign_def, unitPhaseAlign_def, hnorm_shift, phaseShift_apply, phaseShift_apply,
    inner_smul_left, inner_smul_right, smul_smul, smul_smul]
  congr 1
  calc (((starRingEnd ℂ) ζ * (ζ_in * ⟪u, u_in⟫_ℂ)) / (‖⟪u, u_in⟫_ℂ‖ : ℂ)) * ζ
    _ = ((starRingEnd ℂ) ζ * ζ) * (ζ_in * (⟪u, u_in⟫_ℂ / (‖⟪u, u_in⟫_ℂ‖ : ℂ))) := by ring
    _ = ζ_in * (⟪u, u_in⟫_ℂ / (‖⟪u, u_in⟫_ℂ‖ : ℂ)) := by
      rw [star_mul_self_of_norm_eq_one hζ, one_mul]

/-- Unit-modulus inner-product phase alignment preserves Euclidean norm whenever
`⟪u, u_in⟫_ℂ ≠ 0`. -/
theorem norm_unitPhaseAlign {u u_in : EuclideanSpace ℂ ι} (hinner : ⟪u, u_in⟫_ℂ ≠ 0) :
    ‖unitPhaseAlign u u_in‖ = ‖u‖ := by
  rw [unitPhaseAlign_def, phaseShift_apply, norm_smul, norm_div, Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr hinner), one_mul]

/-- Normalizing `rawPhaseAlign u u_in` scales `unitPhaseAlign u u_in` by `‖u‖⁻¹`. -/
theorem rawPhaseAlign_div_norm_eq_smul_unitPhaseAlign (u u_in : EuclideanSpace ℂ ι) :
    (‖rawPhaseAlign u u_in‖ : ℂ)⁻¹ • rawPhaseAlign u u_in =
      (‖u‖ : ℂ)⁻¹ • unitPhaseAlign u u_in := by
  rw [rawPhaseAlign_def, unitPhaseAlign_def, phaseShift_apply, norm_smul, Complex.ofReal_mul,
    mul_inv, smul_smul, smul_smul, div_eq_inv_mul]
  ring_nf

/-- Normalizing `rawPhaseAlign u u_in` for a unit vector `u` (`‖u‖ = 1`) gives `unitPhaseAlign`. -/
theorem rawPhaseAlign_div_norm_eq_unitPhaseAlign {u u_in : EuclideanSpace ℂ ι} (hu : ‖u‖ = 1) :
    (‖rawPhaseAlign u u_in‖ : ℂ)⁻¹ • rawPhaseAlign u u_in = unitPhaseAlign u u_in := by
  rw [rawPhaseAlign_div_norm_eq_smul_unitPhaseAlign, hu, Complex.ofReal_one, inv_one, one_smul]

/-- Moore-Penrose calibrated channel weight vector `((channelMatrix h).toEuclideanLin)⁺ u_bar`. -/
noncomputable def calibratedChannelWeight (h : Fin N_r → EuclideanSpace ℂ ι)
    (u_bar : EuclideanSpace ℂ ι) : EuclideanSpace ℂ (Fin N_r) :=
  ((channelMatrix h).toEuclideanLin).moorePenroseInverse u_bar

theorem calibratedChannelWeight_def (h : Fin N_r → EuclideanSpace ℂ ι)
    (u_bar : EuclideanSpace ℂ ι) :
    calibratedChannelWeight h u_bar =
      ((channelMatrix h).toEuclideanLin).moorePenroseInverse u_bar := by rfl

/-- Matrix of Moore-Penrose calibrated channel weight columns across `N_r` eigenmodes. -/
noncomputable def calibratedWeightMatrix (h : Fin N_r → EuclideanSpace ℂ ι)
    (u_bar : Fin N_r → EuclideanSpace ℂ ι) : Matrix (Fin N_r) (Fin N_r) ℂ :=
  channelWeightMatrix fun r ↦ (calibratedChannelWeight h (u_bar r)).ofLp

theorem calibratedWeightMatrix_def (h : Fin N_r → EuclideanSpace ℂ ι)
    (u_bar : Fin N_r → EuclideanSpace ℂ ι) :
    calibratedWeightMatrix h u_bar =
      channelWeightMatrix fun r ↦ (calibratedChannelWeight h (u_bar r)).ofLp := by rfl

@[simp]
theorem calibratedWeightMatrix_apply (h : Fin N_r → EuclideanSpace ℂ ι)
    (u_bar : Fin N_r → EuclideanSpace ℂ ι) (j r : Fin N_r) :
    calibratedWeightMatrix h u_bar j r = (calibratedChannelWeight h (u_bar r)).ofLp j := by
  rw [calibratedWeightMatrix_def, channelWeightMatrix_apply]

/-- Reconstructing a vector `u_bar` in the column range of `channelMatrix h` from its Moore-Penrose
calibrated channel weights recovers `u_bar` exactly. -/
theorem linearCombChannel_calibratedChannelWeight_of_mem_range (h : Fin N_r → EuclideanSpace ℂ ι)
    {u_bar : EuclideanSpace ℂ ι} (hu : u_bar ∈ LinearMap.range (channelMatrix h).toEuclideanLin) :
    linearCombChannel h (calibratedChannelWeight h u_bar).ofLp = u_bar := by
  obtain ⟨x, rfl⟩ := hu
  rw [← toEuclideanLin_channelMatrix_apply, calibratedChannelWeight_def]
  exact
    ((channelMatrix h).toEuclideanLin).isMoorePenroseInverse_moorePenroseInverse.apply_apply_apply x

private lemma adjoint_toEuclideanLin_channelMatrix [DecidableEq ι]
    (h : Fin N_r → EuclideanSpace ℂ ι) :
    ((channelMatrix h).toEuclideanLin).adjoint = ((channelMatrix h)ᴴ).toEuclideanLin := by
  symm; rw [LinearMap.eq_adjoint_iff]; intro y x
  rw [PiLp.inner_apply, toEuclideanLin_channelMatrix_apply, linearCombChannel_def, inner_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [toEuclideanLin_conjTranspose_channelMatrix_apply, RCLike.inner_apply, inner_conj_symm,
    inner_smul_right]

/-- For any eigenvector `u` of `widebandMatrix h` with `χ ≠ 0`, Moore-Penrose calibration equals
`canonicalChannelWeight h χ u` without any rank or injectivity hypothesis on `channelMatrix h`. -/
theorem calibratedChannelWeight_eq_canonicalChannelWeight [DecidableEq ι]
    {h : Fin N_r → EuclideanSpace ℂ ι} {χ : ℂ} {u : EuclideanSpace ℂ ι} (hχ : χ ≠ 0)
    (heig : (widebandMatrix h).toEuclideanLin u = χ • u) :
    calibratedChannelWeight h u = WithLp.toLp 2 (canonicalChannelWeight h χ u) := by
  let T := (channelMatrix h).toEuclideanLin
  let B := T.moorePenroseInverse
  let x : EuclideanSpace ℂ (Fin N_r) := WithLp.toLp 2 (canonicalChannelWeight h χ u)
  have hx_adj : x = T.adjoint (χ⁻¹ • u) := by
    have hadj : T.adjoint = ((channelMatrix h)ᴴ).toEuclideanLin :=
      adjoint_toEuclideanLin_channelMatrix h
    ext j; rw [hadj, map_smul, WithLp.ofLp_smul, Pi.smul_apply,
      toEuclideanLin_conjTranspose_channelMatrix_apply, smul_eq_mul]
    exact canonicalChannelWeight_apply h χ u j
  have hMP := T.isMoorePenroseInverse_moorePenroseInverse
  have hadj_eq : (B ∘ₗ T) ∘ₗ T.adjoint = T.adjoint := by
    have hadj := congrArg LinearMap.adjoint
      ((LinearMap.comp_assoc T B T).symm.trans hMP.comp_comp_self)
    rwa [LinearMap.adjoint_comp, hMP.isSymmetric_comp'.adjoint_eq] at hadj
  have hBTx : B (T x) = x := by
    have happ := LinearMap.congr_fun hadj_eq (χ⁻¹ • u)
    rwa [LinearMap.comp_apply, LinearMap.comp_apply, ← hx_adj] at happ
  have hTx : T x = u := (toEuclideanLin_channelMatrix_apply h x).trans
    (linearCombChannel_canonicalChannelWeight_of_eigenvector hχ heig)
  rw [calibratedChannelWeight_def]; change B u = x; rw [← hTx]; exact hBTx

/-- When `(channelMatrix h).toEuclideanLin` is injective, Moore-Penrose calibration recovers every
channel weight vector `lam` uniquely from `linearCombChannel h lam`. -/
theorem calibratedChannelWeight_linearCombChannel_of_injective {h : Fin N_r → EuclideanSpace ℂ ι}
    (hinj : Function.Injective (channelMatrix h).toEuclideanLin) (lam : Fin N_r → ℂ) :
    calibratedChannelWeight h (linearCombChannel h lam) = WithLp.toLp 2 lam := by
  rw [← toEuclideanLin_channelMatrix_apply h (WithLp.toLp 2 lam), calibratedChannelWeight_def]
  exact LinearMap.congr_fun
    (((channelMatrix h).toEuclideanLin).moorePenroseInverse_comp_of_injective hinj) _

/-- Moore-Penrose calibrated weights of unit-phase-aligned eigenvectors eliminate the current
subframe EVD phase `ζ` (`‖ζ‖ = 1`), retaining only the initial-subframe unit phase `ζ_in`. -/
theorem calibratedChannelWeight_unitPhaseAlign_eq_init_phase (h : Fin N_r → EuclideanSpace ℂ ι)
    (u u_in : EuclideanSpace ℂ ι) {ζ ζ_in : ℂ} (hζ : ‖ζ‖ = 1) (hζ_in : ‖ζ_in‖ = 1) :
    calibratedChannelWeight h (unitPhaseAlign (ζ • u) (ζ_in • u_in)) =
      ζ_in • calibratedChannelWeight h (unitPhaseAlign u u_in) := by
  rw [unitPhaseAlign_unit_smul u u_in hζ hζ_in, calibratedChannelWeight_def, map_smul,
    ← calibratedChannelWeight_def]

/-- Matrix reconstruction identity `H * Λ_bar = U_bar` whenever every column `u_bar r` lies in
the column range of `channelMatrix h`. -/
theorem channelMatrix_mul_calibratedWeightMatrix_eq (h u_bar : Fin N_r → EuclideanSpace ℂ ι)
    (hu : ∀ r : Fin N_r, u_bar r ∈ LinearMap.range (channelMatrix h).toEuclideanLin) :
    channelMatrix h * calibratedWeightMatrix h u_bar = channelMatrix u_bar := by
  symm
  rw [calibratedWeightMatrix_def, channelMatrix_eq_mul_channelWeightMatrix_iff]
  exact fun r ↦ (linearCombChannel_calibratedChannelWeight_of_mem_range h (hu r)).symm

/-- End-to-end EGVP-PRCGM phase calibration: under simple positive eigenvalues at the current and
initial subframes, calibrating the normalized and phase-aligned Gram sample yields a weight vector
differing from the reference calibrated weights solely by a constant initial unit phase `ζ_in`. -/
theorem calibratedChannelWeight_unitPhaseAlign_normalizedGramSample [DecidableEq ι]
    {h h_in : Fin N_r → EuclideanSpace ℂ ι} {χ χ_in : ℝ} {u u_in : EuclideanSpace ℂ ι}
    {lam_tilde lam_in : EuclideanSpace ℂ (Fin N_r)}
    (hχ : 0 < χ) (hχ_in : 0 < χ_in) (hu : ‖u‖ = 1) (hu_in : ‖u_in‖ = 1)
    (hlam : ‖lam_tilde‖ = 1) (hlam_in : ‖lam_in‖ = 1)
    (hsimple : Module.finrank ℂ
      (Module.End.eigenspace (widebandMatrix h).toEuclideanLin (χ : ℂ)) = 1)
    (hsimple_in : Module.finrank ℂ
      (Module.End.eigenspace (widebandMatrix h_in).toEuclideanLin (χ_in : ℂ)) = 1)
    (heig_u : (widebandMatrix h).toEuclideanLin u = (χ : ℂ) • u)
    (heig_u_in : (widebandMatrix h_in).toEuclideanLin u_in = (χ_in : ℂ) • u_in)
    (heig_lam : (channelGramMatrix h).toEuclideanLin lam_tilde = (χ : ℂ) • lam_tilde)
    (heig_lam_in : (channelGramMatrix h_in).toEuclideanLin lam_in = (χ_in : ℂ) • lam_in) :
    ∃ ζ_in : ℂ, ‖ζ_in‖ = 1 ∧
      calibratedChannelWeight h (unitPhaseAlign (normalizedGramSample h lam_tilde)
          (normalizedGramSample h_in lam_in)) =
        ζ_in • calibratedChannelWeight h (unitPhaseAlign u u_in) := by
  obtain ⟨ζ, hζ, hsample⟩ :=
    normalizedGramSample_eq_unit_phase_smul hχ hu hlam hsimple heig_u heig_lam
  obtain ⟨ζ_in, hζ_in, hsample_in⟩ :=
    normalizedGramSample_eq_unit_phase_smul hχ_in hu_in hlam_in hsimple_in heig_u_in heig_lam_in
  refine ⟨ζ_in, hζ_in, ?_⟩
  rw [hsample, hsample_in]
  exact calibratedChannelWeight_unitPhaseAlign_eq_init_phase h u u_in hζ hζ_in

/-- Moore-Penrose calibrated weights of literal Eq. (6) raw inner-product phase-aligned
eigenvectors eliminate the current subframe EVD phase `ζ` (`‖ζ‖ = 1`), retaining only the
initial-subframe phase factor `ζ_in`. -/
theorem calibratedChannelWeight_rawPhaseAlign_eq_init_phase (h : Fin N_r → EuclideanSpace ℂ ι)
    (u u_in : EuclideanSpace ℂ ι) {ζ : ℂ} (ζ_in : ℂ) (hζ : ‖ζ‖ = 1) :
    calibratedChannelWeight h (rawPhaseAlign (ζ • u) (ζ_in • u_in)) =
      ζ_in • calibratedChannelWeight h (rawPhaseAlign u u_in) := by
  rw [rawPhaseAlign_unit_smul u u_in ζ_in hζ, calibratedChannelWeight_def, map_smul,
    ← calibratedChannelWeight_def]

/-- End-to-end EGVP-PRCGM phase calibration using literal Eq. (6) `rawPhaseAlign`: under simple
positive eigenvalues at the current and initial subframes, calibrating the raw phase-aligned
normalized Gram sample yields a weight vector differing from the reference calibrated weights
solely by a constant initial unit phase `ζ_in`. -/
theorem calibratedChannelWeight_rawPhaseAlign_normalizedGramSample [DecidableEq ι]
    {h h_in : Fin N_r → EuclideanSpace ℂ ι} {χ χ_in : ℝ} {u u_in : EuclideanSpace ℂ ι}
    {lam_tilde lam_in : EuclideanSpace ℂ (Fin N_r)}
    (hχ : 0 < χ) (hχ_in : 0 < χ_in) (hu : ‖u‖ = 1) (hu_in : ‖u_in‖ = 1)
    (hlam : ‖lam_tilde‖ = 1) (hlam_in : ‖lam_in‖ = 1)
    (hsimple :
      Module.finrank ℂ (Module.End.eigenspace (widebandMatrix h).toEuclideanLin (χ : ℂ)) = 1)
    (hsimple_in :
      Module.finrank ℂ (Module.End.eigenspace (widebandMatrix h_in).toEuclideanLin (χ_in : ℂ)) = 1)
    (heig_u : (widebandMatrix h).toEuclideanLin u = (χ : ℂ) • u)
    (heig_u_in : (widebandMatrix h_in).toEuclideanLin u_in = (χ_in : ℂ) • u_in)
    (heig_lam : (channelGramMatrix h).toEuclideanLin lam_tilde = (χ : ℂ) • lam_tilde)
    (heig_lam_in : (channelGramMatrix h_in).toEuclideanLin lam_in = (χ_in : ℂ) • lam_in) :
    ∃ ζ_in : ℂ, ‖ζ_in‖ = 1 ∧
      calibratedChannelWeight h (rawPhaseAlign (normalizedGramSample h lam_tilde)
          (normalizedGramSample h_in lam_in)) =
        ζ_in • calibratedChannelWeight h (rawPhaseAlign u u_in) := by
  obtain ⟨ζ, hζ, hs⟩ := normalizedGramSample_eq_unit_phase_smul hχ hu hlam hsimple heig_u heig_lam
  obtain ⟨ζ_in, hζ_in, hs_in⟩ :=
    normalizedGramSample_eq_unit_phase_smul hχ_in hu_in hlam_in hsimple_in heig_u_in heig_lam_in
  refine ⟨ζ_in, hζ_in, ?_⟩
  rw [hs, hs_in]
  exact calibratedChannelWeight_rawPhaseAlign_eq_init_phase h u u_in ζ_in hζ

/-! ### Section 4: Multi-User EZF Spectral Efficiency Phase Invariance -/

/-- Multi-user downlink signal-to-interference-plus-noise ratio (SINR) for user `k` under channel
vectors `hUser`, precoding vectors `fPrecoder`, and noise variances `σSq`. -/
noncomputable def ezfUserSinr {K : ℕ} (hUser : Fin K → EuclideanSpace ℂ ι)
    (fPrecoder : Fin K → EuclideanSpace ℂ ι) (σSq : Fin K → ℝ) (k : Fin K) : ℝ :=
  ‖⟪hUser k, fPrecoder k⟫_ℂ‖ ^ 2 /
    (σSq k + ∑ j ∈ Finset.univ.erase k, ‖⟪hUser k, fPrecoder j⟫_ℂ‖ ^ 2)

theorem ezfUserSinr_def {K : ℕ} (hUser : Fin K → EuclideanSpace ℂ ι)
    (fPrecoder : Fin K → EuclideanSpace ℂ ι) (σSq : Fin K → ℝ) (k : Fin K) :
    ezfUserSinr hUser fPrecoder σSq k =
      ‖⟪hUser k, fPrecoder k⟫_ℂ‖ ^ 2 /
        (σSq k + ∑ j ∈ Finset.univ.erase k, ‖⟪hUser k, fPrecoder j⟫_ℂ‖ ^ 2) := by rfl

/-- Multi-user downlink sum spectral efficiency `∑ k, log(1 + SINR_k)`. -/
noncomputable def ezfSpectralEfficiency {K : ℕ} (hUser : Fin K → EuclideanSpace ℂ ι)
    (fPrecoder : Fin K → EuclideanSpace ℂ ι) (σSq : Fin K → ℝ) : ℝ :=
  ∑ k : Fin K, Real.log (1 + ezfUserSinr hUser fPrecoder σSq k)

theorem ezfSpectralEfficiency_def {K : ℕ} (hUser : Fin K → EuclideanSpace ℂ ι)
    (fPrecoder : Fin K → EuclideanSpace ℂ ι) (σSq : Fin K → ℝ) :
    ezfSpectralEfficiency hUser fPrecoder σSq =
      ∑ k : Fin K, Real.log (1 + ezfUserSinr hUser fPrecoder σSq k) := by rfl

/-- Multiplying every user's precoder by an arbitrary unit-modulus phase shift `δ_bar j`
(`‖δ_bar j‖ = 1`) leaves every user's SINR strictly invariant. -/
theorem ezfUserSinr_unit_phase_invariant {K : ℕ} (hUser : Fin K → EuclideanSpace ℂ ι)
    (fPrecoder : Fin K → EuclideanSpace ℂ ι) (σSq : Fin K → ℝ) {δ_bar : Fin K → ℂ}
    (hδ : ∀ j : Fin K, ‖δ_bar j‖ = 1) (k : Fin K) :
    ezfUserSinr hUser (fun j ↦ δ_bar j • fPrecoder j) σSq k =
      ezfUserSinr hUser fPrecoder σSq k := by
  have hterm (j : Fin K) : ‖⟪hUser k, δ_bar j • fPrecoder j⟫_ℂ‖ = ‖⟪hUser k, fPrecoder j⟫_ℂ‖ := by
    rw [inner_smul_right, norm_mul, hδ j, one_mul]
  simp only [ezfUserSinr_def, hterm]

/-- Multiplying every user's precoder by an arbitrary unit-modulus phase shift leaves the multi-user
sum spectral efficiency strictly invariant. -/
theorem ezfSpectralEfficiency_unit_phase_invariant {K : ℕ} (hUser : Fin K → EuclideanSpace ℂ ι)
    (fPrecoder : Fin K → EuclideanSpace ℂ ι) (σSq : Fin K → ℝ) {δ_bar : Fin K → ℂ}
    (hδ : ∀ j : Fin K, ‖δ_bar j‖ = 1) :
    ezfSpectralEfficiency hUser (fun j ↦ δ_bar j • fPrecoder j) σSq =
      ezfSpectralEfficiency hUser fPrecoder σSq := by
  simp_rw [ezfSpectralEfficiency_def, ezfUserSinr_unit_phase_invariant hUser fPrecoder σSq hδ]

/-- Expected multi-user sum spectral efficiency is invariant under arbitrary random unit-modulus
precoder phase shifts `δ_bar ω j` (`‖δ_bar ω j‖ = 1`). -/
theorem integral_ezfSpectralEfficiency_unit_phase_invariant {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {K : ℕ} (hUser : Ω → Fin K → EuclideanSpace ℂ ι)
    (fPrecoder : Ω → Fin K → EuclideanSpace ℂ ι) (σSq : Fin K → ℝ) {δ_bar : Ω → Fin K → ℂ}
    (hδ : ∀ ω : Ω, ∀ j : Fin K, ‖δ_bar ω j‖ = 1) :
    ∫ ω, ezfSpectralEfficiency (hUser ω) (fun j ↦ δ_bar ω j • fPrecoder ω j) σSq ∂μ =
      ∫ ω, ezfSpectralEfficiency (hUser ω) (fPrecoder ω) σSq ∂μ :=
  integral_congr_ae (Filter.Eventually.of_forall fun ω ↦
    ezfSpectralEfficiency_unit_phase_invariant (hUser ω) (fPrecoder ω) σSq (hδ ω))

private lemma scaledExponentialWeight_smul {L : ℕ} (c : ℂ) (b : Fin L → ℂ) (w : Fin L → ℝ)
    (T_svd t : ℝ) :
    scaledExponentialWeight (fun l ↦ c * b l) w T_svd t =
      c * scaledExponentialWeight b w T_svd t := by
  simp_rw [scaledExponentialWeight_def, exponentialWeight_def, mul_assoc, ← Finset.mul_sum]

/-- End-to-end EGVP-PRCGM interpolated eigenvector uniqueness and EZF spectral efficiency
invariance: across `N_svd ≥ 2 * L j` periodic sample subframes (`IsSampleSubframe t_in T_svd t`),
normalizing (`normalizedGramSample`), unit-phase aligning (`unitPhaseAlign`), and applying
rank-free Moore-Penrose calibration (`calibratedChannelWeight`) matches `scaledExponentialWeight`
samples up to a constant initial unit phase `ζ_in` (`‖ζ_in‖ = 1`), uniquely determining the
interpolated eigenvector at every `IsInterpolatedSubframe t_in t_ed T_svd t_p` up to `ζ_in` and
preserving multi-user EZF spectral efficiency. -/
theorem egvpPrcgm_interpolated_eigenvector_unique [DecidableEq ι] {N_svd : ℕ}
    {L_ref L_rec L : Fin N_r → ℕ} {T_svd : ℕ} {t_in t_ed : ℤ} (hT : 0 < T_svd)
    (hL_ref : ∀ j, L_ref j ≤ L j) (hL_rec : ∀ j, L_rec j ≤ L j) (hN : ∀ j, 2 * L j ≤ N_svd)
    {b : (j : Fin N_r) → Fin (L_ref j) → ℂ} {w : (j : Fin N_r) → Fin (L_ref j) → ℝ}
    (hw_inj : ∀ j, Function.Injective (w j))
    (hw_mem : ∀ j l, w j l ∈ Set.Ioc (-Real.pi) Real.pi) (hb : ∀ j l, b j l ≠ 0)
    {b_rec : (j : Fin N_r) → Fin (L_rec j) → ℂ} {w_rec : (j : Fin N_r) → Fin (L_rec j) → ℝ}
    (hw_rec_inj : ∀ j, Function.Injective (w_rec j))
    (hw_rec_mem : ∀ j l, w_rec j l ∈ Set.Ioc (-Real.pi) Real.pi) (hb_rec : ∀ j l, b_rec j l ≠ 0)
    {h : ℤ → Fin N_r → EuclideanSpace ℂ ι} {χ : ℤ → ℝ}
    {u : ℤ → EuclideanSpace ℂ ι} {lam_tilde : ℤ → EuclideanSpace ℂ (Fin N_r)}
    (hspec : ∀ t : ℤ, IsSampleSubframe t_in T_svd t →
      (t = t_in ∨ (t_in ≤ t ∧ t < t_in + (N_svd : ℤ) * (T_svd : ℤ))) →
      0 < χ t ∧ ‖u t‖ = 1 ∧ ‖lam_tilde t‖ = 1 ∧
      Module.finrank ℂ (Module.End.eigenspace (widebandMatrix (h t)).toEuclideanLin (χ t : ℂ)) = 1 ∧
      (widebandMatrix (h t)).toEuclideanLin (u t) = (χ t : ℂ) • u t ∧
      (channelGramMatrix (h t)).toEuclideanLin (lam_tilde t) = (χ t : ℂ) • lam_tilde t)
    (hmodel : ∀ (j : Fin N_r) (t : ℤ), IsSampleSubframe t_in T_svd t → t_in ≤ t →
      t < t_in + (N_svd : ℤ) * (T_svd : ℤ) →
      canonicalChannelWeight (h t) (χ t : ℂ) (unitPhaseAlign (u t) (u t_in)) j =
        scaledExponentialWeight (b j) (w j) T_svd t)
    (hfit : ∀ (j : Fin N_r) (t : ℤ), IsSampleSubframe t_in T_svd t → t_in ≤ t →
      t < t_in + (N_svd : ℤ) * (T_svd : ℤ) →
      scaledExponentialWeight (b_rec j) (w_rec j) T_svd t =
        (calibratedChannelWeight (h t) (unitPhaseAlign (normalizedGramSample (h t) (lam_tilde t))
          (normalizedGramSample (h t_in) (lam_tilde t_in)))).ofLp j)
    (h_pred : Fin N_r → EuclideanSpace ℂ ι) :
    ∃ ζ_in : ℂ, ‖ζ_in‖ = 1 ∧
      (∀ (j : Fin N_r) (t : ℤ), IsSampleSubframe t_in T_svd t → t_in ≤ t →
        t < t_in + (N_svd : ℤ) * (T_svd : ℤ) →
        (calibratedChannelWeight (h t) (unitPhaseAlign (normalizedGramSample (h t) (lam_tilde t))
          (normalizedGramSample (h t_in) (lam_tilde t_in)))).ofLp j =
          ζ_in * scaledExponentialWeight (b j) (w j) T_svd t) ∧
      (∀ t_p : ℤ, IsInterpolatedSubframe t_in t_ed T_svd t_p →
        linearCombChannel h_pred (fun j ↦ scaledExponentialWeight (b_rec j) (w_rec j) T_svd t_p) =
          ζ_in • linearCombChannel h_pred (fun j ↦ scaledExponentialWeight (b j) (w j) T_svd t_p)) ∧
      (∀ {K : ℕ} (hUser : Fin K → EuclideanSpace ℂ ι) (σSq : Fin K → ℝ) (t_p : ℤ),
        IsInterpolatedSubframe t_in t_ed T_svd t_p →
        ezfSpectralEfficiency hUser (fun _ : Fin K ↦ linearCombChannel h_pred
            (fun j ↦ scaledExponentialWeight (b_rec j) (w_rec j) T_svd t_p)) σSq =
          ezfSpectralEfficiency hUser (fun _ : Fin K ↦ linearCombChannel h_pred
            (fun j ↦ scaledExponentialWeight (b j) (w j) T_svd t_p)) σSq) := by
  rcases hspec t_in (by simp) (Or.inl rfl) with ⟨hχ_in, hu_in, hlam_in, hs_in, hu_e_in, hl_e_in⟩
  obtain ⟨ζ_in, hζ_in, hsample_in⟩ :=
    normalizedGramSample_eq_unit_phase_smul hχ_in hu_in hlam_in hs_in hu_e_in hl_e_in
  have hcal_sample : ∀ (j : Fin N_r) (t : ℤ), IsSampleSubframe t_in T_svd t → t_in ≤ t →
      t < t_in + (N_svd : ℤ) * (T_svd : ℤ) →
      (calibratedChannelWeight (h t) (unitPhaseAlign (normalizedGramSample (h t) (lam_tilde t))
        (normalizedGramSample (h t_in) (lam_tilde t_in)))).ofLp j =
        ζ_in * scaledExponentialWeight (b j) (w j) T_svd t := fun j t ht_sub ht_lo ht_hi ↦ by
    rcases hspec t ht_sub (Or.inr ⟨ht_lo, ht_hi⟩) with ⟨hχ_t, hu_t, hlam_t, hs_t, hu_e, hl_e⟩
    obtain ⟨ζ, hζ, hsample⟩ :=
      normalizedGramSample_eq_unit_phase_smul hχ_t hu_t hlam_t hs_t hu_e hl_e
    have hcal_ref := calibratedChannelWeight_eq_canonicalChannelWeight (h := h t)
      (u := unitPhaseAlign (u t) (u t_in)) (Complex.ofReal_ne_zero.mpr hχ_t.ne')
      (by rw [unitPhaseAlign_def, map_smul, hu_e, smul_comm])
    rw [hsample, hsample_in,
      calibratedChannelWeight_unitPhaseAlign_eq_init_phase (h t) (u t) (u t_in) hζ hζ_in,
      hcal_ref, WithLp.ofLp_smul, Pi.smul_apply, WithLp.ofLp_toLp, smul_eq_mul,
      hmodel j t ht_sub ht_lo ht_hi]
  have hζ_in_ne : ζ_in ≠ 0 := norm_ne_zero_iff.mp (by rw [hζ_in]; exact one_ne_zero)
  have h_interp : ∀ t_p : ℤ, IsInterpolatedSubframe t_in t_ed T_svd t_p →
      linearCombChannel h_pred (fun j ↦ scaledExponentialWeight (b_rec j) (w_rec j) T_svd t_p) =
        ζ_in • linearCombChannel h_pred (fun j ↦ scaledExponentialWeight (b j) (w j) T_svd t_p) :=
      fun t_p _ht_p ↦ by
    have huniq := reconstructed_eigenvector_unique_of_sampleSubframes hT hL_rec hL_ref hN
      hw_rec_inj hw_rec_mem hb_rec hw_inj hw_mem (fun j l ↦ mul_ne_zero hζ_in_ne (hb j l))
      (fun j t ht_sub ht_lo ht_hi ↦ (hfit j t ht_sub ht_lo ht_hi).trans
        ((hcal_sample j t ht_sub ht_lo ht_hi).trans (scaledExponentialWeight_smul _ _ _ _ _).symm))
      h_pred t_p
    simpa only [scaledExponentialWeight_smul, linearCombChannel_smul_right] using huniq
  refine ⟨ζ_in, hζ_in, hcal_sample, h_interp, fun {K} hUser σSq t_p ht_p ↦ ?_⟩
  rw [h_interp t_p ht_p]
  exact ezfSpectralEfficiency_unit_phase_invariant hUser _ σSq (fun _ ↦ hζ_in)

end CalibrationAndPhaseInvariance

end Papers.arxiv_2410_04475
