module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manas Bhatnagar, Robin Young, "A Convergent
   Front Tracking Scheme", arXiv:2411.09086, https://arxiv.org/abs/2411.09086. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_09086.Reconstruction
public import Papers.arxiv_2411_09086.Initialization
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.VectorMeasure.IntegrationByParts
import TauCeti.MeasureTheory.VectorMeasure.WithDensity
import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# Local Zero-Residual Extension, Non-Vacuity, and Counterexamples (`lem:recon`)

Local zero-residual spacetime extension of individual reconstructed simple-wave profiles
(`reconProfileExtension`, `reconProfile_local_zero_residual_extension`), non-vacuity and support
witnesses (`reconstructWaveSeq_nonvacuity_burgers2`,
`reconProfile_local_zero_residual_extension_burgers2`), and overlapping-cancellation counterexample
(`reconstructWaveSeq_overlap_bv_counterexample`) on `burgers2Law` / `burgers2WaveFamily` for Lemma
`lem:recon` (`scheme-1.6.tex:7310-7324`) of Manas Bhatnagar and Robin Young, *Weak\* solutions III:
A convergent front tracking scheme* (`arXiv:2411.09086`), formalized under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2411_09086

open Set Filter MeasureTheory Topology
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### 1. Local Zero-Residual Spacetime Extension of Reconstructed Profiles (`lem:recon`) -/

section LocalZeroResidualExtension

variable {N : ℕ}

/-- Local spacetime extension of a single reconstructed simple-wave profile of `γ` from time `t`
as a centered simple wave. -/
noncomputable def reconProfileExtension {L : ConservationLaw N} (W : WaveCurveFamily L)
    (γ : WaveFront N) (t s x : ℝ) : EuclideanSpace ℝ (Fin N) :=
  centeredSimpleWave W γ.family γ.leftLevel γ.strength
    (γ.rightEdge L t - γ.leftEdge L t) (s - t) (x - γ.leftEdge L t)

/-- Definitional formula for `reconProfileExtension`. -/
theorem reconProfileExtension_def {L : ConservationLaw N} (W : WaveCurveFamily L)
    (γ : WaveFront N) (t s x : ℝ) :
    reconProfileExtension W γ t s x =
      centeredSimpleWave W γ.family γ.leftLevel γ.strength
        (γ.rightEdge L t - γ.leftEdge L t) (s - t) (x - γ.leftEdge L t) := by
  rw [reconProfileExtension]

private lemma selfSim_profile_props {L : ConservationLaw N} (W : WaveCurveFamily L)
    {k : Fin N} (hgnl : L.IsGenuinelyNonlinear k) {uL : EuclideanSpace ℝ (Fin N)}
    (huL : uL ∈ L.domain) {ζR : ℝ} (hζ : ζR ∈ W.simpleDomain k uL) :
    let uR := W.simpleCurve k uL ζR
    let lL := L.eigenval k uL
    let lR := L.eigenval k uR
    let lMap : ℝ → ℝ := fun y ↦ lL + y * (lR - lL)
    let ζ₀ : ℝ → ℝ := fun y ↦ eigenvalSimpleInv W k uL (lMap y)
    let u₀ : ℝ → EuclideanSpace ℝ (Fin N) := fun y ↦ W.simpleCurve k uL (ζ₀ y)
    let ζ₀' : ℝ → ℝ := fun y ↦ (lR - lL) * (L.charNonlinearity k (u₀ y))⁻¹
    let q₀' : ℝ → EuclideanSpace ℝ (Fin N) :=
      fun y ↦ fderiv ℝ L.conserved (u₀ y) (ζ₀' y • L.eigenvec k (u₀ y))
    let f₀' : ℝ → EuclideanSpace ℝ (Fin N) := fun y ↦ lMap y • q₀' y
    u₀ 0 = uL ∧ u₀ 1 = uR ∧
    (∀ y ∈ Icc (0 : ℝ) 1,
      ζ₀ y ∈ W.simpleDomain k uL ∧ u₀ y ∈ L.domain ∧ L.eigenval k (u₀ y) = lMap y ∧
      HasDerivAt ζ₀ (ζ₀' y) y ∧
      HasDerivAt u₀ (ζ₀' y • L.eigenvec k (u₀ y)) y ∧
      HasDerivAt (fun z ↦ L.conserved (u₀ z)) (q₀' y) y ∧
      HasDerivAt (fun z ↦ L.flux (u₀ z)) (f₀' y) y ∧
      HasDerivAt (fun z ↦ lMap z • L.conserved (u₀ z) - L.flux (u₀ z))
        ((lR - lL) • L.conserved (u₀ y)) y) ∧
    ContinuousOn u₀ (Icc 0 1) ∧ ContinuousOn q₀' (Icc 0 1) ∧ ContinuousOn f₀' (Icc 0 1) := by
  intro uR lL lR lMap ζ₀ u₀ ζ₀' q₀' f₀'
  have hsubD := (W.ordConnected_simpleDomain k uL huL).uIcc_subset
    (W.zero_mem_simpleDomain k uL huL) hζ
  have h0 : ζ₀ 0 = 0 := by
    dsimp only [ζ₀, lMap, lL]; simp only [zero_mul, add_zero]
    convert eigenvalSimpleInv_apply_eigenval W hgnl huL (W.zero_mem_simpleDomain k uL huL) using 2
    rw [W.simpleCurve_zero k uL huL]
  have h1 : ζ₀ 1 = ζR := by
    dsimp only [ζ₀, lMap]; simp only [one_mul, add_sub_cancel]
    exact eigenvalSimpleInv_apply_eigenval W hgnl huL hζ
  have hu0 : u₀ 0 = uL := by dsimp only [u₀]; rw [h0, W.simpleCurve_zero k uL huL]
  have hu1 : u₀ 1 = uR := by dsimp only [u₀]; rw [h1]
  have himg : ∀ y ∈ Icc (0 : ℝ) 1,
      lMap y ∈ (fun ζ ↦ L.eigenval k (W.simpleCurve k uL ζ)) '' W.simpleDomain k uL := by
    intro y hy
    refine image_mono hsubD ?_
    have hivt : uIcc lL lR ⊆ (fun ζ ↦ L.eigenval k (W.simpleCurve k uL ζ)) '' uIcc 0 ζR := by
      simpa [lL, lR, uR, W.simpleCurve_zero k uL huL] using intermediate_value_uIcc fun s hs ↦
        (W.hasDerivAt_eigenval_simpleCurve k huL (hsubD hs)).continuousAt.continuousWithinAt
    apply hivt
    rcases le_total lL lR with hle | hge
    · rw [uIcc_of_le hle]
      exact ⟨by dsimp [lMap]; nlinarith [hy.1, hy.2], by dsimp [lMap]; nlinarith [hy.1, hy.2]⟩
    · rw [uIcc_of_ge hge]
      exact ⟨by dsimp [lMap]; nlinarith [hy.1, hy.2], by dsimp [lMap]; nlinarith [hy.1, hy.2]⟩
  have hpt : ∀ y ∈ Icc (0 : ℝ) 1,
      ζ₀ y ∈ W.simpleDomain k uL ∧ u₀ y ∈ L.domain ∧ L.eigenval k (u₀ y) = lMap y ∧
      HasDerivAt ζ₀ (ζ₀' y) y ∧
      HasDerivAt u₀ (ζ₀' y • L.eigenvec k (u₀ y)) y ∧
      HasDerivAt (fun z ↦ L.conserved (u₀ z)) (q₀' y) y ∧
      HasDerivAt (fun z ↦ L.flux (u₀ z)) (f₀' y) y ∧
      HasDerivAt (fun z ↦ lMap z • L.conserved (u₀ z) - L.flux (u₀ z))
        ((lR - lL) • L.conserved (u₀ y)) y := by
    intro y hy
    have hmy := himg y hy
    have hζm : ζ₀ y ∈ W.simpleDomain k uL := eigenvalSimpleInv_mem_simpleDomain W hgnl huL hmy
    have hum : u₀ y ∈ L.domain := W.simpleCurve_mem_domain k uL huL _ hζm
    have heig : L.eigenval k (u₀ y) = lMap y :=
      eigenval_simpleCurve_eigenvalSimpleInv W hgnl huL hmy
    have hdl : HasDerivAt lMap (lR - lL) y := by
      have h := ((hasDerivAt_id y).mul (hasDerivAt_const y (lR - lL))).const_add lL
      simpa only [lMap, Pi.mul_apply, id_eq, one_mul, mul_zero, add_zero] using h
    have hdζ : HasDerivAt ζ₀ (ζ₀' y) y := by
      rw [show ζ₀' y = (L.charNonlinearity k (u₀ y))⁻¹ * (lR - lL) by dsimp only [ζ₀']; ring]
      exact (hasDerivAt_eigenvalSimpleInv W hgnl huL hmy).comp y hdl
    have hdu : HasDerivAt u₀ (ζ₀' y • L.eigenvec k (u₀ y)) y :=
      (W.hasDerivAt_simpleCurve k uL huL _ hζm).scomp y hdζ
    have hdq : HasDerivAt (fun z ↦ L.conserved (u₀ z)) (q₀' y) y :=
      (L.differentiableAt_conserved hum).hasFDerivAt.comp_hasDerivAt y hdu
    have hdf : HasDerivAt (fun z ↦ L.flux (u₀ z)) (f₀' y) y := by
      have hf1 := (L.differentiableAt_flux hum).hasFDerivAt.comp_hasDerivAt y hdu
      have heqf : f₀' y = fderiv ℝ L.flux (u₀ y) (ζ₀' y • L.eigenvec k (u₀ y)) := by
        dsimp only [f₀', q₀']
        rw [map_smul, map_smul, L.generalized_eigenvalue k _ hum, heig, smul_comm]
      rw [heqf]; exact hf1
    have hdG : HasDerivAt (fun z ↦ lMap z • L.conserved (u₀ z) - L.flux (u₀ z))
        ((lR - lL) • L.conserved (u₀ y)) y := by
      have hsm := (hdl.smul hdq).sub hdf
      have heqG : (lR - lL) • L.conserved (u₀ y) =
          lMap y • q₀' y + (lR - lL) • L.conserved (u₀ y) - f₀' y := by
        dsimp only [f₀']; abel
      rw [heqG]; exact hsm
    exact ⟨hζm, hum, heig, hdζ, hdu, hdq, hdf, hdG⟩
  have hcont_u : ContinuousOn u₀ (Icc 0 1) :=
    fun y hy ↦ (hpt y hy).2.2.2.2.1.continuousAt.continuousWithinAt
  have hu_maps : MapsTo u₀ (Icc 0 1) L.domain := fun y hy ↦ (hpt y hy).2.1
  have hcont_df_eig : ContinuousOn (fderiv ℝ (L.eigenval k)) L.domain :=
    ((L.contDiffOn_eigenval k).continuousOn_fderivWithin L.isOpen_domain.uniqueDiffOn le_rfl).congr
      fun _ hu ↦ (fderivWithin_of_isOpen L.isOpen_domain hu).symm
  have hcont_cnl : ContinuousOn (fun y ↦ L.charNonlinearity k (u₀ y)) (Icc 0 1) :=
    (ContinuousOn.clm_apply (hcont_df_eig.comp hcont_u hu_maps)
      ((L.contDiffOn_eigenvec k).continuousOn.comp hcont_u hu_maps)).congr fun y _ ↦
      L.charNonlinearity_def k (u₀ y)
  have hcont_ζ' : ContinuousOn ζ₀' (Icc 0 1) :=
    continuousOn_const.mul (hcont_cnl.inv₀ fun y hy hzero ↦ by
      have hinv := hasDerivAt_eigenvalSimpleInv W hgnl huL (himg y hy)
      rw [← (hpt y hy).2.2.1] at hinv
      have hcomp := hinv.comp (ζ₀ y) (W.hasDerivAt_eigenval_simpleCurve k huL (hpt y hy).1)
      have hid : HasDerivAt (fun ζ ↦ eigenvalSimpleInv W k uL
          (L.eigenval k (W.simpleCurve k uL ζ))) 1 (ζ₀ y) :=
        (hasDerivAt_id (ζ₀ y)).congr_of_eventuallyEq <|
          Filter.eventually_of_mem ((W.isOpen_simpleDomain k uL huL).mem_nhds (hpt y hy).1)
            fun _ hζ' ↦ eigenvalSimpleInv_apply_eigenval W hgnl huL hζ'
      have h1 := hcomp.unique hid; rw [hzero, mul_zero] at h1; exact zero_ne_one h1)
  have hcont_df_q : ContinuousOn (fderiv ℝ L.conserved) L.domain :=
    (L.contDiffOn_conserved.continuousOn_fderivWithin L.isOpen_domain.uniqueDiffOn
      (by norm_num)).congr fun _ hu ↦ (fderivWithin_of_isOpen L.isOpen_domain hu).symm
  have hcont_q' : ContinuousOn q₀' (Icc 0 1) :=
    ContinuousOn.clm_apply (hcont_df_q.comp hcont_u hu_maps)
      (hcont_ζ'.smul ((L.contDiffOn_eigenvec k).continuousOn.comp hcont_u hu_maps))
  have hcont_f' : ContinuousOn f₀' (Icc 0 1) :=
    (continuousOn_const.add (continuousOn_id.mul continuousOn_const)).smul hcont_q'
  exact ⟨hu0, hu1, hpt, hcont_u, hcont_q', hcont_f'⟩

private lemma reconProfileExtension_eq_selfSim {L : ConservationLaw N} (W : WaveCurveFamily L)
    (γ : WaveFront N) (t : ℝ) (hgnl : L.IsGenuinelyNonlinear γ.family)
    (huL : γ.leftLevel ∈ L.domain) (hζ : γ.strength ∈ W.simpleDomain γ.family γ.leftLevel)
    (hζ_ne : γ.strength ≠ 0) (hw0 : 0 < γ.rightEdge L t - γ.leftEdge L t) {s : ℝ}
    (hs : |s - t| < |simpleWaveCenterTime L γ.family γ.leftLevel
      (W.simpleCurve γ.family γ.leftLevel γ.strength) (γ.rightEdge L t - γ.leftEdge L t)| / 2) :
    let uR := W.simpleCurve γ.family γ.leftLevel γ.strength
    let lL := L.eigenval γ.family γ.leftLevel
    let lR := L.eigenval γ.family uR
    let xL := γ.leftEdge L t + lL * (s - t)
    let xR := γ.rightEdge L t + lR * (s - t)
    let u₀ : ℝ → EuclideanSpace ℝ (Fin N) := fun y ↦
      W.simpleCurve γ.family γ.leftLevel
        (eigenvalSimpleInv W γ.family γ.leftLevel (lL + y * (lR - lL)))
    xL < xR ∧
    (γ.rightEdge L t - γ.leftEdge L t) / 2 < xR - xL ∧
    (s - t) ≠ simpleWaveCenterTime L γ.family γ.leftLevel uR (γ.rightEdge L t - γ.leftEdge L t) ∧
    ∀ x : ℝ, reconProfileExtension W γ t s x = u₀ (max 0 (min 1 ((x - xL) / (xR - xL)))) := by
  intro uR lL lR xL xR u₀
  set w := γ.rightEdge L t - γ.leftEdge L t
  set tc := simpleWaveCenterTime L γ.family γ.leftLevel uR w
  set xc := simpleWaveCenterPos L γ.family γ.leftLevel uR w
  have hne : lL ≠ lR :=
    fun h ↦ hζ_ne ((W.eq_zero_iff_eigenval_simpleCurve_eq_eigenval hgnl huL hζ).mpr h.symm)
  have hsub_ne : lL - lR ≠ 0 := sub_ne_zero.mpr hne
  have htc_ne : tc ≠ 0 := simpleWaveCenterTime_ne_zero W hgnl huL hζ hζ_ne hw0
  have htc_abs : 0 < |tc| := abs_pos.mpr htc_ne
  have hst_ne : s - t ≠ tc := fun heq ↦ by rw [heq] at hs; linarith
  have hwidth_eq : xR - xL = w * (1 - (s - t) / tc) := by
    have hw_tc : w = (lL - lR) * tc := by
      dsimp only [tc]; rw [simpleWaveCenterTime_def, mul_div_cancel₀ _ hsub_ne]
    have hdiff : xR - xL = w - (lL - lR) * (s - t) := by dsimp only [xL, xR, w]; ring
    rw [hdiff, hw_tc]; field_simp [htc_ne]
  have hdiv_lt : (s - t) / tc < 1 / 2 :=
    (le_abs_self _).trans_lt (by rw [abs_div, div_lt_iff₀ htc_abs]; linarith)
  have hW_gt : w / 2 < xR - xL := by rw [hwidth_eq]; nlinarith
  have hW_pos : 0 < xR - xL := lt_trans (half_pos hw0) hW_gt
  have hu0 : u₀ 0 = γ.leftLevel := by
    have hinv0 : eigenvalSimpleInv W γ.family γ.leftLevel lL = 0 := by
      convert eigenvalSimpleInv_apply_eigenval W hgnl huL
        (W.zero_mem_simpleDomain γ.family γ.leftLevel huL) using 2
      rw [W.simpleCurve_zero γ.family γ.leftLevel huL]
    dsimp only [u₀]; simp only [zero_mul, add_zero, hinv0, W.simpleCurve_zero _ _ huL]
  have hu1 : u₀ 1 = uR := by
    dsimp only [u₀]; simp only [one_mul, add_sub_cancel]
    rw [eigenvalSimpleInv_apply_eigenval W hgnl huL hζ]
  refine ⟨sub_pos.mp hW_pos, hW_gt, hst_ne, fun x ↦ ?_⟩
  rw [reconProfileExtension_def, centeredSimpleWave_def,
    ite_eq_right_iff.mpr fun h ↦ absurd h hζ_ne]
  have hxL_iff : x - γ.leftEdge L t ≤ lL * (s - t) ↔ x ≤ xL := by
    dsimp only [xL]; constructor <;> intro h <;> linarith
  have hxR_iff : w + lR * (s - t) ≤ x - γ.leftEdge L t ↔ xR ≤ x := by
    dsimp only [xR, w]; constructor <;> intro h <;> linarith
  by_cases h1 : x ≤ xL
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd (hxL_iff.mpr h1) h]
    have hq : (x - xL) / (xR - xL) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h1) hW_pos.le
    rw [min_eq_right (hq.trans zero_le_one), max_eq_left hq, hu0]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd (hxL_iff.mp h) h1]
    by_cases h2 : xR ≤ x
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd (hxR_iff.mpr h2) h]
      have hq : 1 ≤ (x - xL) / (xR - xL) := (one_le_div hW_pos).mpr (by linarith)
      rw [min_eq_left hq, max_eq_right zero_le_one, hu1]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd (hxR_iff.mp h) h2]
      have hy0 : 0 ≤ (x - xL) / (xR - xL) :=
        div_nonneg (sub_nonneg.mpr (not_le.mp h1).le) hW_pos.le
      have hy1 : (x - xL) / (xR - xL) ≤ 1 :=
        (div_le_one hW_pos).mpr (by linarith [not_le.mp h2])
      rw [min_eq_right hy1, max_eq_right hy0]
      dsimp only [u₀]; congr 2
      have hxc_def : xc = lL * tc := simpleWaveCenterPos_def L γ.family γ.leftLevel uR w
      have hxc_R : xc = w + lR * tc := simpleWaveCenterPos_eq_add_mul hne w
      have hW_eq : xR - xL = (lR - lL) * ((s - t) - tc) := by
        dsimp only [xL, xR, w]; linarith [hxc_def, hxc_R]
      have hst_sub : (s - t) - tc ≠ 0 := sub_ne_zero.mpr hst_ne
      change (x - γ.leftEdge L t - xc) / (s - t - tc) = lL + (x - xL) / (xR - xL) * (lR - lL)
      field_simp [hst_sub, hW_pos.ne']
      calc (x - γ.leftEdge L t - xc) * (xR - xL)
          = ((x - xL) + lL * (s - t - tc)) * ((lR - lL) * (s - t - tc)) := by
            rw [hW_eq]; dsimp only [xL]; rw [hxc_def]; ring
        _ = (lL * ((lR - lL) * (s - t - tc)) + (x - xL) * (lR - lL)) * (s - t - tc) := by ring
        _ = (lL * (xR - xL) + (x - xL) * (lR - lL)) * (s - t - tc) := by rw [← hW_eq]
        _ = (s - t - tc) * (lL * (xR - xL) + (x - xL) * (lR - lL)) := mul_comm _ _

private lemma eVariationOn_comp_clamp_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g g' : ℝ → E) {M : ℝ≥0} (hd : ∀ y ∈ Icc (0 : ℝ) 1, HasDerivAt g (g' y) y)
    (hM : ∀ y ∈ Icc (0 : ℝ) 1, ‖g' y‖ ≤ M) {a b : ℝ} (hab : a < b) :
    eVariationOn (fun x ↦ g (max 0 (min 1 ((x - a) / (b - a))))) Set.univ ≤ M := by
  have hlip : LipschitzOnWith M g (Icc 0 1) :=
    (convex_Icc (0 : ℝ) 1).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (fun y hy ↦ (hd y hy).hasDerivWithinAt) (fun y hy ↦ by exact_mod_cast hM y hy)
  have hmono : MonotoneOn (fun x ↦ max 0 (min 1 ((x - a) / (b - a)))) Set.univ :=
    fun x _ y _ hxy ↦ max_le_max le_rfl (min_le_min le_rfl (div_le_div_of_nonneg_right
      (sub_le_sub_right hxy a) (sub_pos.mpr hab).le))
  change eVariationOn (g ∘ fun x ↦ max 0 (min 1 ((x - a) / (b - a)))) Set.univ ≤ M
  rw [eVariationOn.comp_eq_of_monotoneOn g _ hmono]
  calc eVariationOn g ((fun x ↦ max 0 (min 1 ((x - a) / (b - a)))) '' Set.univ)
      ≤ eVariationOn g (Icc 0 1) := eVariationOn.mono g (by
        rintro _ ⟨x, _, rfl⟩; exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩)
    _ ≤ M * eVariationOn id (Icc (0 : ℝ) 1) := by
        simpa only [Function.comp_id] using
          hlip.comp_eVariationOn_le (g := id) (s := Icc (0 : ℝ) 1) (mapsTo_id _)
    _ = M := by rw [eVariationOn_id_Icc (0 : ℝ) 1, sub_zero, ENNReal.ofReal_one, mul_one]

private lemma vectorMeasure_clamp_eq_withDensityᵥ {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {g g' : ℝ → E} {a b : ℝ} (hab : a < b)
    (hd : ∀ y ∈ Icc (0 : ℝ) 1, HasDerivAt g (g' y) y) (hc : ContinuousOn g' (Icc 0 1)) :
    let clamp : ℝ → ℝ := fun x ↦ max 0 (min 1 ((x - a) / (b - a)))
    let h : ℝ → E := fun x ↦ g (clamp x)
    let dens : ℝ → E := (Icc a b).indicator fun x ↦ (b - a)⁻¹ • g' ((x - a) / (b - a))
    (hbv : BoundedVariationOn h Set.univ) →
    Integrable dens volume ∧ hbv.vectorMeasure = volume.withDensityᵥ dens := by
  intro clamp h dens hbv
  have hba : 0 < b - a := sub_pos.mpr hab
  have hcont_g : ContinuousOn g (Icc 0 1) := fun y hy ↦ (hd y hy).continuousAt.continuousWithinAt
  have hcont_h : Continuous h :=
    hcont_g.comp_continuous (by dsimp only [clamp]; fun_prop) fun x ↦
      ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hcont_dens : ContinuousOn (fun x ↦ (b - a)⁻¹ • g' ((x - a) / (b - a))) (Icc a b) :=
    continuousOn_const.smul (hc.comp (by fun_prop) fun x hx ↦
      ⟨div_nonneg (sub_nonneg.mpr hx.1) hba.le, (div_le_one hba).mpr (by linarith [hx.2])⟩)
  have hint_dens : Integrable dens volume :=
    hcont_dens.integrableOn_Icc.integrable_indicator measurableSet_Icc
  refine ⟨hint_dens, VectorMeasure.ext_of_Icc _ _ fun c d hcd ↦ ?_⟩
  rw [hbv.vectorMeasure_Icc hcd, withDensityᵥ_apply hint_dens measurableSet_Icc,
    rightLim_eq_of_tendsto ((hcont_h.continuousAt.tendsto).mono_left nhdsWithin_le_nhds),
    leftLim_eq_of_tendsto ((hcont_h.continuousAt.tendsto).mono_left nhdsWithin_le_nhds),
    setIntegral_indicator measurableSet_Icc, Icc_inter_Icc]
  by_cases hle : max c a ≤ min d b
  · rw [Measure.restrict_congr_set Ioc_ae_eq_Icc.symm, ← intervalIntegral.integral_of_le hle]
    have hsub : uIcc (max c a) (min d b) ⊆ Icc a b := by
      rw [uIcc_of_le hle]; exact Icc_subset_Icc (le_max_right c a) (min_le_right d b)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x ↦ g ((x - a) / (b - a)))
      (fun x hx ↦ by
        have hxm := hsub hx
        have hy : (x - a) / (b - a) ∈ Icc (0 : ℝ) 1 :=
          ⟨div_nonneg (sub_nonneg.mpr hxm.1) hba.le, (div_le_one hba).mpr (by linarith [hxm.2])⟩
        have hinner : HasDerivAt (fun z ↦ (z - a) / (b - a)) (b - a)⁻¹ x := by
          simpa using ((hasDerivAt_id x).sub_const a).div_const (b - a)
        exact (hd _ hy).scomp x hinner)
      ((hcont_dens.mono hsub).intervalIntegrable)]
    have hcb : clamp d = (min d b - a) / (b - a) := by
      dsimp only [clamp]
      have h1 : (min d b - a) / (b - a) = min 1 ((d - a) / (b - a)) := by
        rcases le_total d b with hdb | hbd
        · rw [min_eq_left hdb, min_eq_right ((div_le_one hba).mpr (by linarith))]
        · rw [min_eq_right hbd, div_self hba.ne', min_eq_left ((one_le_div hba).mpr (by linarith))]
      rw [h1, max_eq_right]
      exact le_min zero_le_one (div_nonneg (by linarith [le_max_right c a, hle, min_le_left d b])
        hba.le)
    have hca : clamp c = (max c a - a) / (b - a) := by
      dsimp only [clamp]
      have h1 : (max c a - a) / (b - a) = max 0 ((c - a) / (b - a)) := by
        rcases le_total c a with hca | hac
        · rw [max_eq_right hca, sub_self, zero_div,
            max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hca) hba.le)]
        · rw [max_eq_left hac, max_eq_right (div_nonneg (sub_nonneg.mpr hac) hba.le)]
      rw [h1, min_eq_right ((div_le_one hba).mpr
        (by linarith [le_max_left c a, hle, min_le_right d b]))]
    dsimp only [h]; rw [hcb, hca]
  · rw [Icc_eq_empty hle, setIntegral_empty]
    have hcl_eq : clamp d = clamp c := by
      rcases lt_or_ge d a with hda | had
      · have h1 : (d - a) / (b - a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hda.le)
          hba.le
        have h2 : (c - a) / (b - a) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hcd.trans hda.le)) hba.le
        dsimp only [clamp]
        rw [min_eq_right (h1.trans zero_le_one), max_eq_left h1,
          min_eq_right (h2.trans zero_le_one), max_eq_left h2]
      · have hbc : b ≤ c := by
          by_contra hcb; push Not at hcb
          exact hle (max_le (le_min hcd hcb.le) (le_min had hab.le))
        have h1 : 1 ≤ (d - a) / (b - a) := (one_le_div hba).mpr (by linarith)
        have h2 : 1 ≤ (c - a) / (b - a) := (one_le_div hba).mpr (by linarith)
        dsimp only [clamp]
        rw [min_eq_left h1, max_eq_right zero_le_one, min_eq_left h2, max_eq_right zero_le_one]
    dsimp only [h]; rw [hcl_eq, sub_self]

private lemma integral_inner_comp_clamp_split {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {g : ℝ → E} {ψ : ℝ → E} {R a b : ℝ}
    (hg : ContinuousOn g (Icc 0 1)) (hψ : Continuous ψ)
    (hsupp : ∀ x, x ∉ Ioo (-R) R → ψ x = 0) (hRa : -R < a) (hab : a < b) (hbR : b < R) :
    (∫ x, ⟪g (max 0 (min 1 ((x - a) / (b - a)))), ψ x⟫) =
      (∫ x in (-R)..a, ⟪g 0, ψ x⟫) +
      (b - a) * (∫ y in (0 : ℝ)..1, ⟪g y, ψ (a + y * (b - a))⟫) +
      ∫ x in b..R, ⟪g 1, ψ x⟫ := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hc : Continuous (fun x ↦ ⟪g (max 0 (min 1 ((x - a) / (b - a)))), ψ x⟫) :=
    (hg.comp_continuous (by fun_prop) fun x ↦
      ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩).inner hψ
  have htr : (∫ x, ⟪g (max 0 (min 1 ((x - a) / (b - a)))), ψ x⟫) =
      ∫ x in (-R)..R, ⟪g (max 0 (min 1 ((x - a) / (b - a)))), ψ x⟫ := by
    rw [intervalIntegral.integral_of_le (by linarith : -R ≤ R),
      Measure.restrict_congr_set Ioc_ae_eq_Icc, ← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ Icc (-R) R
    · rw [indicator_of_mem hx]
    · simp [indicator_of_notMem hx, hsupp x (fun h ↦ hx (Ioo_subset_Icc_self h))]
  rw [htr,
    ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-R) b)
      (hc.intervalIntegrable b R),
    ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-R) a)
      (hc.intervalIntegrable a b)]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le hRa.le] at hx
    have hq : (x - a) / (b - a) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx.2) hba.le
    rw [min_eq_right (hq.trans zero_le_one), max_eq_left hq]
  · have hsub := intervalIntegral.integral_comp_mul_add
      (f := fun x ↦ ⟪g (max 0 (min 1 ((x - a) / (b - a)))), ψ x⟫)
      (a := 0) (b := 1) (c := b - a) hba.ne' a
    simp only [mul_zero, zero_add, mul_one, sub_add_cancel, smul_eq_mul] at hsub
    have hmid : (∫ y in (0 : ℝ)..1,
        ⟪g (max 0 (min 1 (((b - a) * y + a - a) / (b - a)))), ψ ((b - a) * y + a)⟫) =
        ∫ y in (0 : ℝ)..1, ⟪g y, ψ (a + y * (b - a))⟫ := by
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [uIcc_of_le zero_le_one] at hy
      rw [add_sub_cancel_right, mul_div_cancel_left₀ _ hba.ne', min_eq_right hy.2,
        max_eq_right hy.1,
        show (b - a) * y + a = a + y * (b - a) by ring]
    rw [hmid] at hsub
    calc ∫ x in a..b, ⟪g (max 0 (min 1 ((x - a) / (b - a)))), ψ x⟫
        = (b - a) * ((b - a)⁻¹ * ∫ x in a..b, ⟪g (max 0 (min 1 ((x - a) / (b - a)))), ψ x⟫) := by
          field_simp [hba.ne']
      _ = (b - a) * ∫ y in (0 : ℝ)..1, ⟪g y, ψ (a + y * (b - a))⟫ := by rw [← hsub]
  · refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le hbR.le] at hx
    have hq : 1 ≤ (x - a) / (b - a) := (one_le_div hba).mpr (by linarith [hx.1])
    rw [min_eq_left hq, max_eq_right zero_le_one]

private lemma reconProfileExtension_hasDerivAt_pairing {L : ConservationLaw N}
    (W : WaveCurveFamily L) (γ : WaveFront N) (t : ℝ)
    (hgnl : L.IsGenuinelyNonlinear γ.family) (huL : γ.leftLevel ∈ L.domain)
    (hζ : γ.strength ∈ W.simpleDomain γ.family γ.leftLevel) (hζ_ne : γ.strength ≠ 0)
    (hw0 : 0 < γ.rightEdge L t - γ.leftEdge L t)
    {φ : ℝ → EuclideanSpace ℝ (Fin N)} (hφ : ContDiff ℝ 1 φ) (hcφ : HasCompactSupport φ) :
    let uR := W.simpleCurve γ.family γ.leftLevel γ.strength
    let τ := |simpleWaveCenterTime L γ.family γ.leftLevel uR (γ.rightEdge L t - γ.leftEdge L t)| / 2
    ∀ s ∈ Icc (t - τ / 2) (t + τ / 2),
      HasDerivAt (fun r ↦ ∫ x, ⟪L.conserved (reconProfileExtension W γ t r x), φ x⟫)
        (∫ x, ⟪L.flux (reconProfileExtension W γ t s x), deriv φ x⟫) s := by
  intro uR τ s hs
  set k := γ.family
  set uL := γ.leftLevel
  set w := γ.rightEdge L t - γ.leftEdge L t
  set lL := L.eigenval k uL
  set lR := L.eigenval k uR
  let lMap : ℝ → ℝ := fun y ↦ lL + y * (lR - lL)
  let u₀ : ℝ → EuclideanSpace ℝ (Fin N) :=
    fun y ↦ W.simpleCurve k uL (eigenvalSimpleInv W k uL (lMap y))
  let xL : ℝ → ℝ := fun r ↦ γ.leftEdge L t + lL * (r - t)
  let xR : ℝ → ℝ := fun r ↦ γ.rightEdge L t + lR * (r - t)
  let Wf : ℝ → ℝ := fun r ↦ xR r - xL r
  let xMap : ℝ → ℝ → ℝ := fun r y ↦ xL r + y * Wf r
  obtain ⟨hu0', hu1', hpt, _, _, _⟩ := selfSim_profile_props W hgnl huL hζ
  have hu0 : u₀ 0 = uL := hu0'
  have hu1 : u₀ 1 = uR := hu1'
  have htc_pos : 0 < τ :=
    half_pos (abs_pos.mpr (simpleWaveCenterTime_ne_zero W hgnl huL hζ hζ_ne hw0))
  have hs_in : s ∈ Ioo (t - τ) (t + τ) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  obtain ⟨R0, hR0⟩ := hcφ.isCompact.isBounded.subset_closedBall (0 : ℝ)
  let R1 : ℝ := max (|γ.leftEdge L t| + |lL| * τ) (|γ.rightEdge L t| + |lR| * τ)
  let R : ℝ := max (max R0 0) R1 + 1
  have hR0_lt : R0 < R := by
    have h1 : R0 ≤ max (max R0 0) R1 := (le_max_left R0 0).trans (le_max_left _ R1)
    dsimp only [R]; linarith
  have hsupp_R : ∀ x, x ∉ Ioo (-R) R → φ x = 0 := fun x hx ↦ by
    by_contra hne
    have hm : |x| ≤ R0 := by
      simpa [Metric.mem_closedBall, Real.dist_eq] using hR0 (subset_tsupport φ hne)
    exact hx (abs_lt.mp (lt_of_le_of_lt hm hR0_lt))
  have hdsupp_R : ∀ x, x ∉ Ioo (-R) R → deriv φ x = 0 := fun x hx ↦ by
    by_contra hne
    have hm : |x| ≤ R0 := by
      simpa [Metric.mem_closedBall, Real.dist_eq] using
        hR0 (tsupport_deriv_subset (subset_tsupport _ hne))
    exact hx (abs_lt.mp (lt_of_le_of_lt hm hR0_lt))
  have hbox : ∀ r ∈ Ioo (t - τ) (t + τ),
      -R < xL r ∧ xL r < xR r ∧ xR r < R ∧
      ∀ x, reconProfileExtension W γ t r x = u₀ (max 0 (min 1 ((x - xL r) / Wf r))) := fun r hr ↦ by
    have habs : |r - t| < τ := abs_lt.mpr ⟨by linarith [hr.1], by linarith [hr.2]⟩
    obtain ⟨hlt, _, _, heq⟩ := reconProfileExtension_eq_selfSim W γ t hgnl huL hζ hζ_ne hw0 habs
    have h1 : |xL r| < R := by
      have h1a : |γ.leftEdge L t| + |lL| * τ ≤ R - 1 := by
        dsimp only [R, R1]; rw [add_sub_cancel_right]
        exact (le_max_left _ _).trans (le_max_right _ _)
      calc |xL r| = |γ.leftEdge L t + lL * (r - t)| := rfl
        _ ≤ |γ.leftEdge L t| + |lL * (r - t)| := abs_add_le _ _
        _ = |γ.leftEdge L t| + |lL| * |r - t| := by rw [abs_mul]
        _ ≤ |γ.leftEdge L t| + |lL| * τ := by gcongr
        _ < R := by linarith
    have h2 : |xR r| < R := by
      have h2a : |γ.rightEdge L t| + |lR| * τ ≤ R - 1 := by
        dsimp only [R, R1]; rw [add_sub_cancel_right]
        exact (le_max_right _ _).trans (le_max_right _ _)
      calc |xR r| = |γ.rightEdge L t + lR * (r - t)| := rfl
        _ ≤ |γ.rightEdge L t| + |lR * (r - t)| := abs_add_le _ _
        _ = |γ.rightEdge L t| + |lR| * |r - t| := by rw [abs_mul]
        _ ≤ |γ.rightEdge L t| + |lR| * τ := by gcongr
        _ < R := by linarith
    exact ⟨(abs_lt.mp h1).1, hlt, (abs_lt.mp h2).2, heq⟩
  have hcont_qu : ContinuousOn (fun y ↦ L.conserved (u₀ y)) (Icc 0 1) :=
    fun y hy ↦ (hpt y hy).2.2.2.2.2.1.continuousAt.continuousWithinAt
  have hcont_fu : ContinuousOn (fun y ↦ L.flux (u₀ y)) (Icc 0 1) :=
    fun y hy ↦ (hpt y hy).2.2.2.2.2.2.1.continuousAt.continuousWithinAt
  let F₁ : ℝ → ℝ := fun r ↦ ∫ x in (-R)..(xL r), ⟪L.conserved uL, φ x⟫
  let I₂ : ℝ → ℝ := fun r ↦ ∫ y in (0 : ℝ)..1, ⟪L.conserved (u₀ y), φ (xMap r y)⟫
  let F₂ : ℝ → ℝ := fun r ↦ Wf r * I₂ r
  let F₃ : ℝ → ℝ := fun r ↦ ∫ x in (xR r)..R, ⟪L.conserved uR, φ x⟫
  have hF_split : ∀ r ∈ Ioo (t - τ) (t + τ),
      (∫ x, ⟪L.conserved (reconProfileExtension W γ t r x), φ x⟫) = F₁ r + F₂ r + F₃ r := by
    intro r hr
    obtain ⟨hRL, hLR, hRR, heq⟩ := hbox r hr
    simp_rw [heq]
    have hsp := integral_inner_comp_clamp_split hcont_qu hφ.continuous hsupp_R hRL hLR hRR
    rw [hu0, hu1] at hsp
    exact hsp
  have hd_xL : HasDerivAt xL lL s := by
    have h :=
      ((hasDerivAt_const s lL).mul ((hasDerivAt_id s).sub_const t)).const_add (γ.leftEdge L t)
    simpa only [xL, Pi.mul_apply, id_eq, zero_mul, zero_add, mul_one] using h
  have hd_xR : HasDerivAt xR lR s := by
    have h :=
      ((hasDerivAt_const s lR).mul ((hasDerivAt_id s).sub_const t)).const_add (γ.rightEdge L t)
    simpa only [xR, Pi.mul_apply, id_eq, zero_mul, zero_add, mul_one] using h
  have hd_Wf : HasDerivAt Wf (lR - lL) s := hd_xR.sub hd_xL
  have hcont_qL : Continuous (fun x ↦ ⟪L.conserved uL, φ x⟫) := continuous_const.inner hφ.continuous
  have hcont_qR : Continuous (fun x ↦ ⟪L.conserved uR, φ x⟫) := continuous_const.inner hφ.continuous
  have hd_F1 : HasDerivAt F₁ (lL * ⟪L.conserved uL, φ (xL s)⟫) s := by
    rw [mul_comm]
    exact (intervalIntegral.integral_hasDerivAt_right (hcont_qL.intervalIntegrable (-R) (xL s))
      hcont_qL.stronglyMeasurable.stronglyMeasurableAtFilter hcont_qL.continuousAt).comp s hd_xL
  have hd_F3 : HasDerivAt F₃ (-(lR * ⟪L.conserved uR, φ (xR s)⟫)) s := by
    rw [show -(lR * ⟪L.conserved uR, φ (xR s)⟫) = (-⟪L.conserved uR, φ (xR s)⟫) * lR by ring]
    exact (intervalIntegral.integral_hasDerivAt_left (hcont_qR.intervalIntegrable (xR s) R)
      hcont_qR.stronglyMeasurable.stronglyMeasurableAtFilter hcont_qR.continuousAt).comp s hd_xR
  have hxMap_eq : ∀ r y, xMap r y = (γ.leftEdge L t + y * w) + lMap y * (r - t) := fun r y ↦ by
    dsimp only [xMap, xL, xR, Wf, lMap, w]; ring
  have hd_I2 : HasDerivAt I₂
      (∫ y in (0 : ℝ)..1, ⟪L.conserved (u₀ y), lMap y • deriv φ (xMap s y)⟫) s := by
    obtain ⟨Mq, hMq⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_qu
    obtain ⟨Mdφ, hMdφ⟩ := (hφ.continuous_deriv le_rfl).bounded_above_of_compact_support hcφ.deriv
    let Ml := |lL| + |lR - lL|
    have hderiv_param := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume.restrict (Ioc (0 : ℝ) 1))
      (F := fun r y ↦ ⟪L.conserved (u₀ y), φ (xMap r y)⟫)
      (F' := fun r y ↦ ⟪L.conserved (u₀ y), lMap y • deriv φ (xMap r y)⟫)
      (s := Ioo (t - τ) (t + τ)) (x₀ := s) (bound := fun _ ↦ (max Mq 0) * (Ml * max Mdφ 0))
      (isOpen_Ioo.mem_nhds hs_in)
      (Eventually.of_forall fun r ↦
        ((hcont_qu.inner (hφ.continuous.comp
          (by fun_prop : Continuous (fun y ↦ xMap r y))).continuousOn).mono
            Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
      ((hcont_qu.inner (hφ.continuous.comp
        (by fun_prop : Continuous (fun y ↦ xMap s y))).continuousOn).integrableOn_Icc.mono_set
          Ioc_subset_Icc_self)
      (((hcont_qu.inner ((continuousOn_const.add (continuousOn_id.mul continuousOn_const)).smul
        ((hφ.continuous_deriv le_rfl).comp
          (by fun_prop : Continuous (fun y ↦ xMap s y))).continuousOn)).mono
          Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy r _
        have hy' : y ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hy
        have hlb : |lMap y| ≤ Ml := by
          calc |lL + y * (lR - lL)| ≤ |lL| + y * |lR - lL| := by
                simpa [abs_mul, abs_of_nonneg hy'.1] using abs_add_le lL (y * (lR - lL))
            _ ≤ |lL| + 1 * |lR - lL| := by gcongr; exact hy'.2
            _ = Ml := by ring
        rw [Real.norm_eq_abs]
        calc |⟪L.conserved (u₀ y), lMap y • deriv φ (xMap r y)⟫|
            ≤ ‖L.conserved (u₀ y)‖ * (|lMap y| * ‖deriv φ (xMap r y)‖) := by
              simpa [norm_smul, Real.norm_eq_abs] using abs_real_inner_le_norm
                (L.conserved (u₀ y)) (lMap y • deriv φ (xMap r y))
          _ ≤ max Mq 0 * (Ml * max Mdφ 0) := by
              gcongr
              · exact (hMq y hy').trans (le_max_left _ _)
              · exact (hMdφ _).trans (le_max_left _ _))
      (integrableOn_const (by simp))
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with y _ r _
        have hdx : HasDerivAt (fun z ↦ xMap z y) (lMap y) r := by
          rw [show (fun z ↦ xMap z y) = fun z ↦ (γ.leftEdge L t + y * w) + lMap y * (z - t) from
            funext fun z ↦ hxMap_eq z y]
          have h := ((hasDerivAt_const r (lMap y)).mul
            ((hasDerivAt_id r).sub_const t)).const_add (γ.leftEdge L t + y * w)
          simpa only [Pi.mul_apply, id_eq, zero_mul, zero_add, mul_one] using h
        have hdφ := ((hφ.differentiable one_ne_zero (xMap r y)).hasDerivAt).scomp r hdx
        have hinner := (hasDerivAt_const r (L.conserved (u₀ y))).inner ℝ hdφ
        rw [inner_zero_left, add_zero] at hinner
        exact hinner)
    simpa only [I₂, intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤
      1)] using hderiv_param.2
  have hd_F2 : HasDerivAt F₂ ((lR - lL) * I₂ s +
      Wf s * ∫ y in (0 : ℝ)..1, ⟪L.conserved (u₀ y), lMap y • deriv φ (xMap s y)⟫) s := by
    convert hd_Wf.mul hd_I2 using 1
  have hd_sum : HasDerivAt (fun r ↦ F₁ r + F₂ r + F₃ r)
      (∫ x, ⟪L.flux (reconProfileExtension W γ t s x), deriv φ x⟫) s := by
    convert (hd_F1.add hd_F2).add hd_F3 using 1
    obtain ⟨hRL, hLR, hRR, heq⟩ := hbox s hs_in
    let G : ℝ → ℝ := fun y ↦ ⟪lMap y • L.conserved (u₀ y) - L.flux (u₀ y), φ (xMap s y)⟫
    let G' : ℝ → ℝ := fun y ↦
      (lR - lL) * ⟪L.conserved (u₀ y), φ (xMap s y)⟫ +
      Wf s * ⟪L.conserved (u₀ y), lMap y • deriv φ (xMap s y)⟫ -
      Wf s * ⟪L.flux (u₀ y), deriv φ (xMap s y)⟫
    have hG_deriv : ∀ y ∈ uIcc (0 : ℝ) 1, HasDerivAt G (G' y) y := fun y hy ↦ by
      rw [uIcc_of_le zero_le_one] at hy
      have hdx : HasDerivAt (fun z ↦ xMap s z) (Wf s) y := by
        have h := ((hasDerivAt_id y).mul (hasDerivAt_const y (Wf s))).const_add (xL s)
        simpa only [xMap, Pi.mul_apply, id_eq, one_mul, mul_zero, add_zero] using h
      have hd2 := ((hφ.differentiable one_ne_zero (xMap s y)).hasDerivAt).scomp y hdx
      have hd3 := (hpt y hy).2.2.2.2.2.2.2.inner ℝ hd2
      have hGeq : G' y = ⟪lMap y • L.conserved (u₀ y) - L.flux (u₀ y), Wf s • deriv φ (xMap s y)⟫ +
          ⟪(lR - lL) • L.conserved (u₀ y), φ (xMap s y)⟫ := by
        dsimp only [G']
        rw [inner_sub_left, inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
          inner_smul_right]
        simp only [RCLike.conj_to_real]; ring
      rw [hGeq]; exact hd3
    have hcont_t1 : ContinuousOn (fun y ↦ ⟪L.conserved (u₀ y), φ (xMap s y)⟫) (Icc 0 1) :=
      hcont_qu.inner (hφ.continuous.comp (by fun_prop : Continuous (fun y ↦ xMap s y))).continuousOn
    have hcont_t2 : ContinuousOn
        (fun y ↦ ⟪L.conserved (u₀ y), lMap y • deriv φ (xMap s y)⟫) (Icc 0 1) :=
      hcont_qu.inner ((continuousOn_const.add (continuousOn_id.mul continuousOn_const)).smul
        ((hφ.continuous_deriv le_rfl).comp
          (by fun_prop : Continuous (fun y ↦ xMap s y))).continuousOn)
    have hcont_t3 : ContinuousOn
        (fun y ↦ ⟪L.flux (u₀ y), deriv φ (xMap s y)⟫) (Icc 0 1) :=
      hcont_fu.inner ((hφ.continuous_deriv le_rfl).comp
        (by fun_prop : Continuous (fun y ↦ xMap s y))).continuousOn
    have hcont_G' : ContinuousOn G' (uIcc 0 1) := by
      rw [uIcc_of_le zero_le_one]
      exact ((continuousOn_const.mul hcont_t1).add (continuousOn_const.mul hcont_t2)).sub
        (continuousOn_const.mul hcont_t3)
    have hftc_G :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv hcont_G'.intervalIntegrable
    have hG1 : G 1 = lR * ⟪L.conserved uR, φ (xR s)⟫ - ⟪L.flux uR, φ (xR s)⟫ := by
      have hx1 : xMap s 1 = xR s := by dsimp only [xMap, Wf]; ring
      have hl1 : lMap 1 = lR := by dsimp only [lMap]; ring
      dsimp only [G]; rw [hx1, hl1, hu1, inner_sub_left, inner_smul_left]
      simp only [RCLike.conj_to_real]
    have hG0 : G 0 = lL * ⟪L.conserved uL, φ (xL s)⟫ - ⟪L.flux uL, φ (xL s)⟫ := by
      have hx0 : xMap s 0 = xL s := by dsimp only [xMap]; ring
      have hl0 : lMap 0 = lL := by dsimp only [lMap]; ring
      dsimp only [G]; rw [hx0, hl0, hu0, inner_sub_left, inner_smul_left]
      simp only [RCLike.conj_to_real]
    have hG_int : ∫ y in (0 : ℝ)..1, G' y =
        (lR - lL) * I₂ s +
        Wf s * (∫ y in (0 : ℝ)..1, ⟪L.conserved (u₀ y), lMap y • deriv φ (xMap s y)⟫) -
        Wf s * ∫ y in (0 : ℝ)..1, ⟪L.flux (u₀ y), deriv φ (xMap s y)⟫ := by
      have hi1 := (hcont_t1.mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable (μ := volume)
      have hi2 := (hcont_t2.mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable (μ := volume)
      have hi3 := (hcont_t3.mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable (μ := volume)
      dsimp only [G', I₂]
      rw [intervalIntegral.integral_sub ((hi1.const_mul _).add (hi2.const_mul _)) (hi3.const_mul _),
        intervalIntegral.integral_add (hi1.const_mul _) (hi2.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
    have hrhs_split : (∫ x, ⟪L.flux (reconProfileExtension W γ t s x), deriv φ x⟫) =
        ⟪L.flux uL, φ (xL s)⟫ +
        Wf s * (∫ y in (0 : ℝ)..1, ⟪L.flux (u₀ y), deriv φ (xMap s y)⟫) -
        ⟪L.flux uR, φ (xR s)⟫ := by
      simp_rw [heq]
      rw [integral_inner_comp_clamp_split hcont_fu (hφ.continuous_deriv le_rfl) hdsupp_R
          hRL hLR hRR, hu0, hu1]
      have hp1 : (∫ x in (-R)..(xL s), ⟪L.flux uL, deriv φ x⟫) = ⟪L.flux uL, φ (xL s)⟫ := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x ↦ ⟪L.flux uL, φ x⟫)
          (fun x _ ↦ by
            simpa only [inner_zero_left, add_zero] using
              (hasDerivAt_const x (L.flux uL)).inner ℝ (hφ.differentiable one_ne_zero x).hasDerivAt)
          ((continuous_const.inner (hφ.continuous_deriv le_rfl)).intervalIntegrable _ _),
          hsupp_R (-R) (by simp), inner_zero_right, sub_zero]
      have hp3 : (∫ x in (xR s)..R, ⟪L.flux uR, deriv φ x⟫) = -⟪L.flux uR, φ (xR s)⟫ := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x ↦ ⟪L.flux uR, φ x⟫)
          (fun x _ ↦ by
            simpa only [inner_zero_left, add_zero] using
              (hasDerivAt_const x (L.flux uR)).inner ℝ (hφ.differentiable one_ne_zero x).hasDerivAt)
          ((continuous_const.inner (hφ.continuous_deriv le_rfl)).intervalIntegrable _ _),
          hsupp_R R (by simp), inner_zero_right, zero_sub]
      rw [hp1, hp3]; dsimp only [xMap, Wf]; ring
    linarith [hftc_G, hG1, hG0, hG_int, hrhs_split]
  exact hd_sum.congr_of_eventuallyEq <|
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs_in) fun r hr ↦ hF_split r hr

/-- **Local zero-residual extension of a reconstructed simple-wave profile** (`\label{lem:recon}`,
`scheme-1.6.tex:7320-7324`): every positive-width genuinely nonlinear simple-wave profile of
$u^c_k(\cdot, t)$ extends as an exact centered simple wave `reconProfileExtension W γ t` to an
open time interval $(t - \tau, t + \tau)$ on which it matches $\gamma$'s profile at $s = t$, is
spatially continuous and constant outside the characteristic fan, satisfies $q(u)_s + f(u)_x = 0$
classically in the open fan, generates identically zero weak* residual on
$[t - \tau/2, t + \tau/2]$, and forms a shifted $BV$-weak* solution on $[0, \tau]$. -/
theorem reconProfile_local_zero_residual_extension {L : ConservationLaw N}
    (W : WaveCurveFamily L) (γ : WaveFront N) (t : ℝ)
    (hgnl : L.IsGenuinelyNonlinear γ.family) (huL : γ.leftLevel ∈ L.domain)
    (hζ : γ.strength ∈ W.simpleDomain γ.family γ.leftLevel)
    (hR : γ.rightLevel = W.simpleCurve γ.family γ.leftLevel γ.strength)
    (hw : 0 < γ.width) (hwt : 0 < γ.widthAt t)
    (hedge : γ.strength ≠ 0 → γ.leftEdge L t < γ.rightEdge L t) :
    ∃ τ : ℝ, 0 < τ ∧
      let u_ext := reconProfileExtension W γ t
      (∀ x, u_ext t x = γ.leftLevel + smoothedHeaviside W γ t x) ∧
      (∀ x, reconContFamily W ⟨1, ![γ]⟩ γ.family t x = smoothedHeaviside W γ t x) ∧
      (∀ s ∈ Ioo (t - τ) (t + τ),
        Continuous (u_ext s) ∧
        (∀ x ≤ γ.leftEdge L t + L.eigenval γ.family γ.leftLevel * (s - t),
          u_ext s x = γ.leftLevel) ∧
        (∀ x ≥ γ.rightEdge L t + L.eigenval γ.family γ.rightLevel * (s - t),
          u_ext s x = γ.rightLevel) ∧
        (∀ x, γ.leftEdge L t + L.eigenval γ.family γ.leftLevel * (s - t) < x →
          x < γ.rightEdge L t + L.eigenval γ.family γ.rightLevel * (s - t) →
          ∃ q_t f_x : EuclideanSpace ℝ (Fin N),
            HasDerivAt (fun r ↦ L.conserved (u_ext r x)) q_t s ∧
            HasDerivAt (fun ξ ↦ L.flux (u_ext s ξ)) f_x x ∧
            q_t + f_x = 0)) ∧
      (∀ t₁ ∈ Icc (t - τ / 2) (t + τ / 2), ∀ t₂ ∈ Icc (t - τ / 2) (t + τ / 2), t₁ ≤ t₂ →
        ∀ φ : ℝ → EuclideanSpace ℝ (Fin N), ContDiff ℝ 1 φ → HasCompactSupport φ →
          (∫ x, ⟪L.conserved (u_ext t₂ x) - L.conserved (u_ext t₁ x), φ x⟫) -
            ∫ s in t₁..t₂, ∫ x, ⟪L.flux (u_ext s x), deriv φ x⟫ = 0) ∧
      IsBVWeakStarSolution L.conserved L.flux (Icc 0 τ)
        (u_ext (t - τ / 2)) (fun s x ↦ u_ext (t - τ / 2 + s) x) := by
  have hcont_one : ∀ x, reconContFamily W ⟨1, ![γ]⟩ γ.family t x = smoothedHeaviside W γ t x :=
    fun x ↦ by
      simp only [reconContFamily_def, Fin.sum_univ_one, Matrix.cons_val_zero, hw, hwt,
        and_self, ↓reduceIte]
  have hmatch_t : ∀ x, reconProfileExtension W γ t t x =
      γ.leftLevel + smoothedHeaviside W γ t x := fun x ↦ by
    rw [reconProfileExtension_def, sub_self, centeredSimpleWave_zero, smoothedHeaviside_def]; abel
  by_cases hζ0 : γ.strength = 0
  · have hconst : ∀ r x, reconProfileExtension W γ t r x = γ.leftLevel := fun r x ↦ by
      rw [reconProfileExtension_def, centeredSimpleWave_def, ite_eq_left hζ0]
    have hzero_flux : ∀ φ : ℝ → EuclideanSpace ℝ (Fin N), ContDiff ℝ 1 φ → HasCompactSupport φ →
        ∫ x, ⟪L.flux γ.leftLevel, deriv φ x⟫ = 0 := fun φ hφ hcφ ↦ by
      have hd_int : Integrable (deriv φ) :=
        (hφ.continuous_deriv le_rfl).integrable_of_hasCompactSupport hcφ.deriv
      have h0 : ∫ x, deriv φ x = 0 :=
        integral_eq_zero_of_hasDerivAt_of_integrable
          (fun x ↦ (hφ.differentiable one_ne_zero x).hasDerivAt) hd_int
          (hφ.continuous.integrable_of_hasCompactSupport hcφ)
      rw [show (fun x ↦ ⟪L.flux γ.leftLevel, deriv φ x⟫) =
          fun x ↦ innerSL ℝ (L.flux γ.leftLevel) (deriv φ x) from rfl,
        ContinuousLinearMap.integral_comp_comm _ hd_int, h0, map_zero]
    refine ⟨1, zero_lt_one, hmatch_t, hcont_one, ?_, ?_, ?_⟩
    · intro s _
      have hreq : γ.rightLevel = γ.leftLevel := by
        rw [hR, hζ0, W.simpleCurve_zero γ.family γ.leftLevel huL]
      refine ⟨by rw [show reconProfileExtension W γ t s = fun _ ↦ γ.leftLevel from
          funext (hconst s)]; exact continuous_const,
        fun x _ ↦ hconst s x, fun x _ ↦ by rw [hconst s x, hreq], fun x _ _ ↦ ⟨0, 0, ?_, ?_,
          add_zero 0⟩⟩
      · rw [show (fun r ↦ L.conserved (reconProfileExtension W γ t r x)) =
          fun _ ↦ L.conserved γ.leftLevel from funext fun r ↦ by rw [hconst r x]]
        exact hasDerivAt_const s _
      · rw [show (fun ξ ↦ L.flux (reconProfileExtension W γ t s ξ)) =
          fun _ ↦ L.flux γ.leftLevel from funext fun ξ ↦ by rw [hconst s ξ]]
        exact hasDerivAt_const x _
    · intro t₁ _ t₂ _ _ φ hφ hcφ
      simp_rw [hconst, sub_self, inner_zero_left, integral_zero, hzero_flux φ hφ hcφ,
        intervalIntegral.integral_zero, sub_self]
    · have hcz : ∀ c : EuclideanSpace ℝ (Fin N), eVariationOn (fun _ : ℝ ↦ c) Set.univ = 0 :=
        fun c ↦ eVariationOn.constant_on fun _ hx _ hy ↦ by
          rcases hx with ⟨_, _, rfl⟩; rcases hy with ⟨_, _, rfl⟩; rfl
      have hconst_f : ∀ s : ℝ, L.flux ∘ (fun x ↦ reconProfileExtension W γ t (t - 1 / 2 + s) x) =
          fun _ ↦ L.flux γ.leftLevel := fun s ↦ funext fun x ↦ by simp [hconst]
      have hconst_q : ∀ s : ℝ,
          L.conserved ∘ (fun x ↦ reconProfileExtension W γ t (t - 1 / 2 + s) x) =
          fun _ ↦ L.conserved γ.leftLevel := fun s ↦ funext fun x ↦ by simp [hconst]
      have hVf : ∃ Vf : ℝ≥0, ∀ s ∈ Icc (0 : ℝ) 1,
          eVariationOn (L.flux ∘ fun x ↦ reconProfileExtension W γ t (t - 1 / 2 + s) x) Set.univ ≤
            Vf := ⟨0, fun s _ ↦ by rw [hconst_f s, hcz]; exact le_rfl⟩
      have hVq : ∃ Vq : ℝ≥0, ∀ s ∈ Icc (0 : ℝ) 1,
          eVariationOn (L.conserved ∘ fun x ↦ reconProfileExtension W γ t (t - 1 / 2 + s) x)
            Set.univ ≤ Vq := ⟨0, fun s _ ↦ by rw [hconst_q s, hcz]; exact le_rfl⟩
      refine (isBVWeakStarSolution_iff_forall_contDiff_one hVf hVq
        (funext fun x ↦ by simp) (fun s hs _ ↦ Icc_subset_Icc le_rfl hs.2) ?_).mpr ?_
      · intro s _ _ φ _ _
        have hfp : ∀ r, fluxDerivPair
            (L.flux ∘ fun x ↦ reconProfileExtension W γ t (t - 1 / 2 + r) x) φ = 0 := fun r ↦ by
          rw [hconst_f r]
          have hbv : BoundedVariationOn (fun _ : ℝ ↦ L.flux γ.leftLevel) Set.univ :=
            ne_top_of_le_ne_top ENNReal.zero_ne_top (hcz _).le
          rw [fluxDerivPair_of_bv hbv]
          have hvm0 : hbv.vectorMeasure = 0 := VectorMeasure.ext_of_Icc _ _ fun a b hab ↦ by
            rw [hbv.vectorMeasure_Icc hab, rightLim_eq_of_tendsto tendsto_const_nhds,
              leftLim_eq_of_tendsto tendsto_const_nhds, sub_self, zero_apply]
          rw [hvm0, measurePair_zero_left]
        simp_rw [hfp]; exact intervalIntegrable_const
      · intro s _ _ φ hφ hcφ
        simp_rw [hconst, sub_self, inner_zero_left, integral_zero, hzero_flux φ hφ hcφ,
          intervalIntegral.integral_zero, sub_self]
  · set w := γ.rightEdge L t - γ.leftEdge L t
    have hw0 : 0 < w := sub_pos.mpr (hedge hζ0)
    set uR := W.simpleCurve γ.family γ.leftLevel γ.strength
    set tc := simpleWaveCenterTime L γ.family γ.leftLevel uR w
    set τ := |tc| / 2
    have hτ : 0 < τ := half_pos (abs_pos.mpr (simpleWaveCenterTime_ne_zero W hgnl huL hζ hζ0 hw0))
    set lL := L.eigenval γ.family γ.leftLevel
    set lR := L.eigenval γ.family uR
    let lMap : ℝ → ℝ := fun y ↦ lL + y * (lR - lL)
    let u₀ : ℝ → EuclideanSpace ℝ (Fin N) :=
      fun y ↦ W.simpleCurve γ.family γ.leftLevel
        (eigenvalSimpleInv W γ.family γ.leftLevel (lMap y))
    let ζ₀' : ℝ → ℝ := fun y ↦ (lR - lL) * (L.charNonlinearity γ.family (u₀ y))⁻¹
    let q₀' : ℝ → EuclideanSpace ℝ (Fin N) :=
      fun y ↦ fderiv ℝ L.conserved (u₀ y) (ζ₀' y • L.eigenvec γ.family (u₀ y))
    let f₀' : ℝ → EuclideanSpace ℝ (Fin N) := fun y ↦ lMap y • q₀' y
    obtain ⟨hu0', hu1', hpt, hcont_u, hcont_q', hcont_f'⟩ := selfSim_profile_props W hgnl huL hζ
    have hu0 : u₀ 0 = γ.leftLevel := hu0'
    have hu1 : u₀ 1 = uR := hu1'
    have hcont_qu : ContinuousOn (fun y ↦ L.conserved (u₀ y)) (Icc 0 1) :=
      fun y hy ↦ (hpt y hy).2.2.2.2.2.1.continuousAt.continuousWithinAt
    have hcont_fu : ContinuousOn (fun y ↦ L.flux (u₀ y)) (Icc 0 1) :=
      fun y hy ↦ (hpt y hy).2.2.2.2.2.2.1.continuousAt.continuousWithinAt
    have hself : ∀ s ∈ Ioo (t - τ) (t + τ),
        γ.leftEdge L t + lL * (s - t) < γ.rightEdge L t + lR * (s - t) ∧
        ∀ x, reconProfileExtension W γ t s x = u₀ (max 0 (min 1
          ((x - (γ.leftEdge L t + lL * (s - t))) /
            ((γ.rightEdge L t + lR * (s - t)) - (γ.leftEdge L t + lL * (s - t)))))) :=
      fun s hs ↦ by
        have habs : |s - t| < τ := abs_lt.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
        obtain ⟨hlt, _, _, heq⟩ := reconProfileExtension_eq_selfSim W γ t hgnl huL hζ hζ0 hw0 habs
        exact ⟨hlt, heq⟩
    have hweak : ∀ t₁ ∈ Icc (t - τ / 2) (t + τ / 2), ∀ t₂ ∈ Icc (t - τ / 2) (t + τ / 2), t₁ ≤ t₂ →
        ∀ φ : ℝ → EuclideanSpace ℝ (Fin N), ContDiff ℝ 1 φ → HasCompactSupport φ →
          (∫ x, ⟪L.conserved (reconProfileExtension W γ t t₂ x) -
              L.conserved (reconProfileExtension W γ t t₁ x), φ x⟫) -
            ∫ s in t₁..t₂, ∫ x, ⟪L.flux (reconProfileExtension W γ t s x), deriv φ x⟫ = 0 := by
      intro t₁ ht₁ t₂ ht₂ h12 φ hφ hcφ
      have hsub : uIcc t₁ t₂ ⊆ Icc (t - τ / 2) (t + τ / 2) := by
        rw [uIcc_of_le h12]; exact Icc_subset_Icc ht₁.1 ht₂.2
      obtain ⟨Mf, hMf⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_fu
      have hcont_int : ContinuousOn
          (fun s ↦ ∫ x, ⟪L.flux (reconProfileExtension W γ t s x), deriv φ x⟫)
          (Icc (t - τ / 2) (t + τ / 2)) := by
        refine continuousOn_of_dominated (bound := fun x ↦ max Mf 0 * ‖deriv φ x‖) ?_ ?_
          (((hφ.continuous_deriv le_rfl).integrable_of_hasCompactSupport
            hcφ.deriv).norm.const_mul _) ?_
        · intro s hs
          obtain ⟨_, heq⟩ := hself s ⟨by linarith [hs.1], by linarith [hs.2]⟩
          have hc1 : Continuous (fun x ↦ L.flux (reconProfileExtension W γ t s x)) := by
            rw [show (fun x ↦ L.flux (reconProfileExtension W γ t s x)) =
                fun x ↦ L.flux (u₀ (max 0 (min 1
                  ((x - (γ.leftEdge L t + lL * (s - t))) /
                    ((γ.rightEdge L t + lR * (s - t)) - (γ.leftEdge L t + lL * (s - t))))))) from
              funext fun x ↦ congrArg L.flux (heq x)]
            exact hcont_fu.comp_continuous (by fun_prop) fun x ↦
              ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
          exact (hc1.inner (hφ.continuous_deriv le_rfl)).aestronglyMeasurable
        · intro s hs
          obtain ⟨_, heq⟩ := hself s ⟨by linarith [hs.1], by linarith [hs.2]⟩
          refine Eventually.of_forall fun x ↦ ?_
          rw [Real.norm_eq_abs, heq x]
          exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
            ((hMf _ ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩).trans
              (le_max_left _ _)) (norm_nonneg _))
        · refine Eventually.of_forall fun x ↦ ?_
          have hdiv_cont : ContinuousOn (fun s ↦
              (x - (γ.leftEdge L t + lL * (s - t))) /
                ((γ.rightEdge L t + lR * (s - t)) - (γ.leftEdge L t + lL * (s - t))))
              (Icc (t - τ / 2) (t + τ / 2)) :=
            ContinuousOn.div (by fun_prop) (by fun_prop) fun s hs ↦
              (sub_pos.mpr (hself s ⟨by linarith [hs.1], by linarith [hs.2]⟩).1).ne'
          have harg_cont : ContinuousOn (fun s ↦ max 0 (min 1
              ((x - (γ.leftEdge L t + lL * (s - t))) /
                ((γ.rightEdge L t + lR * (s - t)) - (γ.leftEdge L t + lL * (s - t))))))
              (Icc (t - τ / 2) (t + τ / 2)) :=
            (continuous_const.max (continuous_const.min continuous_id)).comp_continuousOn hdiv_cont
          exact ((hcont_fu.comp harg_cont fun _ _ ↦
              ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩).congr fun s hs ↦
                congrArg L.flux ((hself s ⟨by linarith [hs.1], by linarith [hs.2]⟩).2 x)).inner
            continuousOn_const
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s hs ↦ reconProfileExtension_hasDerivAt_pairing W γ t hgnl huL hζ hζ0 hw0 hφ hcφ s
          (hsub hs)) ((hcont_int.mono hsub).intervalIntegrable)
      have hint_q : ∀ r ∈ Ioo (t - τ) (t + τ),
          Integrable (fun x ↦ ⟪L.conserved (reconProfileExtension W γ t r x), φ x⟫) := fun r hr ↦ by
        obtain ⟨_, heq⟩ := hself r hr
        have hc1 : Continuous (fun x ↦ L.conserved (reconProfileExtension W γ t r x)) := by
          rw [show (fun x ↦ L.conserved (reconProfileExtension W γ t r x)) =
              fun x ↦ L.conserved (u₀ (max 0 (min 1
                ((x - (γ.leftEdge L t + lL * (r - t))) /
                  ((γ.rightEdge L t + lR * (r - t)) - (γ.leftEdge L t + lL * (r - t))))))) from
            funext fun x ↦ congrArg L.conserved (heq x)]
          exact hcont_qu.comp_continuous (by fun_prop) fun x ↦
            ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
        exact (hc1.inner hφ.continuous).integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact hcφ.isCompact fun x hx ↦
            subset_tsupport φ fun h0 ↦ hx (by simp [h0]))
      have hsub_int : (∫ x, ⟪L.conserved (reconProfileExtension W γ t t₂ x) -
          L.conserved (reconProfileExtension W γ t t₁ x), φ x⟫) =
          (∫ x, ⟪L.conserved (reconProfileExtension W γ t t₂ x), φ x⟫) -
          ∫ x, ⟪L.conserved (reconProfileExtension W γ t t₁ x), φ x⟫ := by
        simp_rw [inner_sub_left]
        exact integral_sub (hint_q t₂ ⟨by linarith [ht₂.1], by linarith [ht₂.2]⟩)
          (hint_q t₁ ⟨by linarith [ht₁.1], by linarith [ht₁.2]⟩)
      linarith [hftc, hsub_int]
    refine ⟨τ, hτ, hmatch_t, hcont_one, ?_, hweak, ?_⟩
    · intro s hs
      obtain ⟨hlt, heq⟩ := hself s hs
      have hW_pos : 0 < (γ.rightEdge L t + lR * (s - t)) - (γ.leftEdge L t + lL * (s - t)) :=
        sub_pos.mpr hlt
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [show reconProfileExtension W γ t s = fun x ↦ u₀ (max 0 (min 1
            ((x - (γ.leftEdge L t + lL * (s - t))) /
              ((γ.rightEdge L t + lR * (s - t)) - (γ.leftEdge L t + lL * (s - t)))))) from
          funext heq]
        exact hcont_u.comp_continuous (by fun_prop) fun x ↦
          ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
      · intro x hx
        rw [heq x]
        have hq : (x - (γ.leftEdge L t + lL * (s - t))) /
            ((γ.rightEdge L t + lR * (s - t)) - (γ.leftEdge L t + lL * (s - t))) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) hW_pos.le
        rw [min_eq_right (hq.trans zero_le_one), max_eq_left hq, hu0]
      · intro x hx
        rw [hR] at hx ⊢; rw [heq x]
        have hq : 1 ≤ (x - (γ.leftEdge L t + lL * (s - t))) /
            ((γ.rightEdge L t + lR * (s - t)) - (γ.leftEdge L t + lL * (s - t))) :=
          (one_le_div hW_pos).mpr (by linarith)
        rw [min_eq_left hq, max_eq_right zero_le_one, hu1]
      · intro x hxL hxR
        rw [hR] at hxR
        obtain ⟨q_t, f_x, hct, hfx, hsum⟩ := centeredSimpleWave_conservation_eq_zero W hgnl huL hζ
          hζ0 w (t := s - t) (x := x - γ.leftEdge L t) (by linarith) (by dsimp [w]; linarith)
        refine ⟨q_t, f_x, ?_, ?_, hsum⟩
        · simpa only [Function.comp_def, id_eq, one_smul, reconProfileExtension_def] using
            hct.scomp s ((hasDerivAt_id s).sub_const t)
        · simpa only [Function.comp_def, id_eq, one_smul, reconProfileExtension_def] using
            hfx.scomp x ((hasDerivAt_id x).sub_const (γ.leftEdge L t))
    · obtain ⟨Mf0, hMf0⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_f'
      obtain ⟨Mq0, hMq0⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_q'
      let Vf : ℝ≥0 := Real.toNNReal (max Mf0 0)
      let Vq : ℝ≥0 := Real.toNNReal (max Mq0 0)
      have hVf_bd : ∀ y ∈ Icc (0 : ℝ) 1, ‖f₀' y‖ ≤ Vf := fun y hy ↦ by
        simpa only [Vf, Real.coe_toNNReal _ (le_max_right Mf0 0)] using
          (hMf0 y hy).trans (le_max_left _ _)
      have hVq_bd : ∀ y ∈ Icc (0 : ℝ) 1, ‖q₀' y‖ ≤ Vq := fun y hy ↦ by
        simpa only [Vq, Real.coe_toNNReal _ (le_max_right Mq0 0)] using
          (hMq0 y hy).trans (le_max_left _ _)
      have hVf : ∃ Vf0 : ℝ≥0, ∀ s ∈ Icc 0 τ,
          eVariationOn (L.flux ∘ fun x ↦ reconProfileExtension W γ t (t - τ / 2 + s) x) Set.univ ≤
            Vf0 := ⟨Vf, fun s hs ↦ by
        obtain ⟨hlt, heq⟩ := hself (t - τ / 2 + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩
        rw [show (L.flux ∘ fun x ↦ reconProfileExtension W γ t (t - τ / 2 + s) x) =
            fun x ↦ L.flux (u₀ (max 0 (min 1
              ((x - (γ.leftEdge L t + lL * (t - τ / 2 + s - t))) /
                ((γ.rightEdge L t + lR * (t - τ / 2 + s - t)) -
                  (γ.leftEdge L t + lL * (t - τ / 2 + s - t))))))) from
          funext fun x ↦ congrArg L.flux (heq x)]
        exact eVariationOn_comp_clamp_le (fun y ↦ L.flux (u₀ y)) f₀'
          (fun y hy ↦ (hpt y hy).2.2.2.2.2.2.1) hVf_bd hlt⟩
      have hVq : ∃ Vq0 : ℝ≥0, ∀ s ∈ Icc 0 τ,
          eVariationOn (L.conserved ∘ fun x ↦ reconProfileExtension W γ t (t - τ / 2 + s) x)
            Set.univ ≤ Vq0 := ⟨Vq, fun s hs ↦ by
        obtain ⟨hlt, heq⟩ := hself (t - τ / 2 + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩
        rw [show (L.conserved ∘ fun x ↦ reconProfileExtension W γ t (t - τ / 2 + s) x) =
            fun x ↦ L.conserved (u₀ (max 0 (min 1
              ((x - (γ.leftEdge L t + lL * (t - τ / 2 + s - t))) /
                ((γ.rightEdge L t + lR * (t - τ / 2 + s - t)) -
                  (γ.leftEdge L t + lL * (t - τ / 2 + s - t))))))) from
          funext fun x ↦ congrArg L.conserved (heq x)]
        exact eVariationOn_comp_clamp_le (fun y ↦ L.conserved (u₀ y)) q₀'
          (fun y hy ↦ (hpt y hy).2.2.2.2.2.1) hVq_bd hlt⟩
      refine (isBVWeakStarSolution_iff_forall_contDiff_one hVf hVq
        (funext fun x ↦ by simp) (fun s hs _ ↦ Icc_subset_Icc le_rfl hs.2) ?_).mpr ?_
      · intro s hs _ φ hφ hcφ
        obtain ⟨Vf0, hVf0⟩ := hVf
        have hfp_eq : ∀ r ∈ Icc 0 τ,
            fluxDerivPair (L.flux ∘ fun x ↦ reconProfileExtension W γ t (t - τ / 2 + r) x) φ =
              ∫ y in (0 : ℝ)..1,
                ⟪φ ((γ.leftEdge L t + lL * (r - τ / 2)) +
                  y * ((γ.rightEdge L t + lR * (r - τ / 2)) -
                    (γ.leftEdge L t + lL * (r - τ / 2)))), f₀' y⟫ := fun r hr ↦ by
          obtain ⟨hlt, heq⟩ := hself (t - τ / 2 + r) ⟨by linarith [hr.1], by linarith [hr.2]⟩
          have hbv : BoundedVariationOn
              (L.flux ∘ fun x ↦ reconProfileExtension W γ t (t - τ / 2 + r) x) Set.univ :=
            ne_top_of_le_ne_top ENNReal.coe_ne_top (hVf0 r hr)
          set a := γ.leftEdge L t + lL * (t - τ / 2 + r - t)
          set b := γ.rightEdge L t + lR * (t - τ / 2 + r - t)
          have hfun : (L.flux ∘ fun x ↦ reconProfileExtension W γ t (t - τ / 2 + r) x) =
              fun x ↦ L.flux (u₀ (max 0 (min 1 ((x - a) / (b - a))))) :=
            funext fun x ↦ congrArg L.flux (heq x)
          obtain ⟨hdens_int, hvm_eq⟩ := vectorMeasure_clamp_eq_withDensityᵥ hlt
            (fun y hy ↦ (hpt y hy).2.2.2.2.2.2.1) hcont_f' (hfun ▸ hbv)
          rw [fluxDerivPair_of_bv hbv, measurePair_def]
          have hvm_eq2 : hbv.vectorMeasure = volume.withDensityᵥ
              ((Icc a b).indicator fun x ↦ (b - a)⁻¹ • f₀' ((x - a) / (b - a))) := by
            convert hvm_eq using 2
          rw [hvm_eq2]
          have hφ_int : (volume.withDensityᵥ
              ((Icc a b).indicator fun x ↦ (b - a)⁻¹ • f₀' ((x - a) / (b - a)))).Integrable φ := by
            have : IsFiniteMeasure (volume.withDensityᵥ
                ((Icc a b).indicator fun x ↦ (b - a)⁻¹ • f₀' ((x - a) / (b - a)))).variation := by
              rw [← hvm_eq2]; infer_instance
            obtain ⟨Cφ, hCφ⟩ := hφ.bounded_above_of_compact_support hcφ
            exact MeasureTheory.Integrable.of_bound hφ.aestronglyMeasurable Cφ
              (Eventually.of_forall hCφ)
          rw [VectorMeasure.integral_withDensityᵥ (innerSL ℝ) hdens_int hφ_int]
          simp only [innerSL_apply_apply ℝ]
          have hba : 0 < b - a := sub_pos.mpr hlt
          have hset : (∫ x, ⟪φ x, (Icc a b).indicator
              (fun z ↦ (b - a)⁻¹ • f₀' ((z - a) / (b - a))) x⟫) =
              ∫ x in a..b, ⟪φ x, (b - a)⁻¹ • f₀' ((x - a) / (b - a))⟫ := by
            rw [intervalIntegral.integral_of_le hlt.le, Measure.restrict_congr_set Ioc_ae_eq_Icc,
              ← integral_indicator measurableSet_Icc]
            refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
            by_cases hx : x ∈ Icc a b
            · simp [indicator_of_mem hx]
            · simp [indicator_of_notMem hx]
          rw [hset]
          have hsub := intervalIntegral.integral_comp_mul_add
            (f := fun x ↦ ⟪φ x, (b - a)⁻¹ • f₀' ((x - a) / (b - a))⟫)
            (a := 0) (b := 1) (c := b - a) hba.ne' a
          simp only [mul_zero, zero_add, mul_one, sub_add_cancel, smul_eq_mul] at hsub
          have hsim : (∫ y in (0 : ℝ)..1,
              ⟪φ ((b - a) * y + a), (b - a)⁻¹ • f₀' (((b - a) * y + a - a) / (b - a))⟫) =
              (b - a)⁻¹ * ∫ y in (0 : ℝ)..1, ⟪φ (a + y * (b - a)), f₀' y⟫ := by
            rw [← intervalIntegral.integral_const_mul]
            refine intervalIntegral.integral_congr fun y _ ↦ ?_
            rw [add_sub_cancel_right, mul_div_cancel_left₀ _ hba.ne', inner_smul_right,
              show (b - a) * y + a = a + y * (b - a) by ring]
          rw [hsim] at hsub
          rw [mul_left_cancel₀ (inv_ne_zero hba.ne') hsub.symm]
          refine intervalIntegral.integral_congr fun y _ ↦ ?_
          congr 2; dsimp only [a, b]; ring
        obtain ⟨Cφ, hCφ⟩ := hφ.bounded_above_of_compact_support hcφ
        have hcont_r : ContinuousOn
            (fun r ↦ ∫ y in (0 : ℝ)..1,
              ⟪φ ((γ.leftEdge L t + lL * (r - τ / 2)) +
                y * ((γ.rightEdge L t + lR * (r - τ / 2)) -
                  (γ.leftEdge L t + lL * (r - τ / 2)))), f₀' y⟫)
            (Icc 0 τ) := by
          simp_rw [intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
          refine continuousOn_of_dominated (bound := fun _ ↦ max Cφ 0 * Vf) ?_ ?_
            (integrableOn_const (by simp)) ?_
          · intro r _
            exact (((hφ.comp (by fun_prop)).continuousOn.inner hcont_f').mono
              Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
          · intro r _
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
            rw [Real.norm_eq_abs]
            exact (abs_real_inner_le_norm _ _).trans (mul_le_mul
              ((hCφ _).trans (le_max_left _ _)) (hVf_bd y (Ioc_subset_Icc_self hy))
              (norm_nonneg _) (le_max_right _ _))
          · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y _
            exact ((hφ.comp (by fun_prop)).inner continuous_const).continuousOn
        exact ((hcont_r.congr hfp_eq).mono
          (by rw [uIcc_of_le hs.1]; exact Icc_subset_Icc le_rfl hs.2)).intervalIntegrable
      · intro s hs _ φ hφ hcφ
        have h1 := hweak (t - τ / 2) ⟨le_rfl, by linarith⟩ (t - τ / 2 + s)
          ⟨by linarith [hs.1], by linarith [hs.2]⟩ (by linarith) φ hφ hcφ
        have hshift := intervalIntegral.integral_comp_add_left
          (f := fun r ↦ ∫ x, ⟪L.flux (reconProfileExtension W γ t r x), deriv φ x⟫)
          (t - τ / 2) (a := 0) (b := s)
        rw [add_zero] at hshift
        rw [hshift]; exact h1

end LocalZeroResidualExtension

/-! ### 2. Non-Vacuity, Support Witnesses, and Counterexamples (`lem:recon`) -/

section NonVacuity

private lemma burgers2_compactBall_props :
    let u0 : EuclideanSpace ℝ (Fin 2) :=
      (1 : ℝ) • EuclideanSpace.single 0 1 + (1 : ℝ) • EuclideanSpace.single 1 1
    let uMid : EuclideanSpace ℝ (Fin 2) :=
      (3 / 2 : ℝ) • EuclideanSpace.single 0 1 + (1 : ℝ) • EuclideanSpace.single 1 1
    let K : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall uMid (3 / 4)
    IsCompact K ∧ K ⊆ burgers2Law.domain ∧ u0 ∈ K ∧
    ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 → ∀ s ∈ uIcc 0 δ, burgers2WaveFamily.simpleCurve 0 u0 s ∈ K := by
  intro u0 uMid K
  have hK : IsCompact K := isCompact_closedBall uMid (3 / 4)
  have hKU : K ⊆ burgers2Law.domain := fun u hu ↦ by
    rw [burgers2Law_domain, mem_burgers2Domain_iff]
    have hd : ‖u - uMid‖ ≤ 3 / 4 := by simpa [K, Metric.mem_closedBall, dist_eq_norm] using hu
    have h0 : |u 0 - 3 / 2| ≤ 3 / 4 := by
      simpa [uMid, Real.norm_eq_abs] using (PiLp.norm_apply_le (u - uMid) 0).trans hd
    have h1 : |u 1 - 1| ≤ 3 / 4 := by
      simpa [uMid, Real.norm_eq_abs] using (PiLp.norm_apply_le (u - uMid) 1).trans hd
    rw [abs_le] at h0 h1; exact ⟨by linarith, by linarith, by linarith⟩
  have hseg : ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 → ∀ s ∈ uIcc 0 δ,
      burgers2WaveFamily.simpleCurve 0 u0 s ∈ K := fun δ hδ0 hδ1 s hs ↦ by
    rw [Set.uIcc_of_le hδ0] at hs; rw [Metric.mem_closedBall, dist_eq_norm]
    have hsub : burgers2WaveFamily.simpleCurve 0 u0 s - uMid =
        (s - 1 / 2) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
      rw [burgers2WaveFamily_simpleCurve]; ext i; fin_cases i <;> simp [u0, uMid]; ring
    rw [hsub, norm_smul, Real.norm_eq_abs, PiLp.norm_single, Real.norm_eq_abs, abs_one, mul_one,
      abs_le]
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hu0K : u0 ∈ K := by
    have h0 := hseg 0 le_rfl zero_le_one 0 (by simp)
    simpa [burgers2WaveFamily_simpleCurve] using h0
  exact ⟨hK, hKU, hu0K, hseg⟩

private lemma isConsistentWaveSequence_two {N : ℕ} {L : ConservationLaw N} (W : WaveCurveFamily L)
    (γ0 γ1 : WaveFront N) (t : ℝ) (hadj : γ0.rightLevel = γ1.leftLevel)
    (hdom0 : γ0.leftLevel ∈ L.domain ∧ γ0.rightLevel ∈ L.domain)
    (hdom1 : γ1.leftLevel ∈ L.domain ∧ γ1.rightLevel ∈ L.domain)
    (hw0 : 0 ≤ γ0.widthAt t) (hw1 : 0 ≤ γ1.widthAt t)
    (hr0 : γ0.widthRate = L.eigenval γ0.family γ0.rightLevel - L.eigenval γ0.family γ0.leftLevel)
    (hr1 : γ1.widthRate = L.eigenval γ1.family γ1.rightLevel - L.eigenval γ1.family γ1.leftLevel)
    (hc0 : (γ0.width = 0 ∧ γ0.strength ∈ W.elemDomain γ0.family γ0.leftLevel ∧
        γ0.rightLevel = W.elemCurve γ0.family γ0.leftLevel γ0.strength) ∨
      (0 < γ0.width ∧ L.IsGenuinelyNonlinear γ0.family ∧
        γ0.strength ∈ W.simpleDomain γ0.family γ0.leftLevel ∧
        γ0.rightLevel = W.simpleCurve γ0.family γ0.leftLevel γ0.strength))
    (hc1 : (γ1.width = 0 ∧ γ1.strength ∈ W.elemDomain γ1.family γ1.leftLevel ∧
        γ1.rightLevel = W.elemCurve γ1.family γ1.leftLevel γ1.strength) ∨
      (0 < γ1.width ∧ L.IsGenuinelyNonlinear γ1.family ∧
        γ1.strength ∈ W.simpleDomain γ1.family γ1.leftLevel ∧
        γ1.rightLevel = W.simpleCurve γ1.family γ1.leftLevel γ1.strength))
    (hu0 : IsUnit γ0.precond) (hu1 : IsUnit γ1.precond) (hpos : γ0.pos t ≤ γ1.pos t) :
    IsConsistentWaveSequence L W ⟨2, ![γ0, γ1]⟩ t := by
  rw [isConsistentWaveSequence_def]
  refine ⟨fun j hj ↦ by
      dsimp only at hj; have : j = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
      subst this; exact hadj,
    fun j ↦ by fin_cases j <;> first | exact hdom0 | exact hdom1,
    fun j ↦ by fin_cases j <;> first | exact hw0 | exact hw1,
    fun j ↦ by fin_cases j <;> first | exact hr0 | exact hr1,
    fun j ↦ by fin_cases j <;> first | exact hc0 | exact hc1,
    fun j ↦ by fin_cases j <;> first | exact hu0 | exact hu1,
    fun a b hab ↦ by
      fin_cases a <;> fin_cases b <;>
        first | exact le_rfl | exact hpos | exact absurd hab (by simp)⟩

/-- Non-vacuity theorem on `burgers2Law` / `burgers2WaveFamily` with a positive-width
$0$-rarefaction and a zero-width $1$-shock at $t = 0$, witnessing `IsConsistentWaveSequence`,
`HasNoSameFamilyOverlap`, `SeparatedFamilySupports`, `SeparatedWaveSupports`, and the uniform
two-sided BV equivalences `reconFamilyComponent_bv_equiv`,
`reconstructWaveSeq_bv_equiv_of_separated`, and `reconstructWaveSeq_bv_equiv_of_coercive`. -/
theorem reconstructWaveSeq_nonvacuity_burgers2 :
    let u0 : EuclideanSpace ℝ (Fin 2) :=
      (1 : ℝ) • EuclideanSpace.single 0 1 + (1 : ℝ) • EuclideanSpace.single 1 1
    let u1 : EuclideanSpace ℝ (Fin 2) :=
      (2 : ℝ) • EuclideanSpace.single 0 1 + (1 : ℝ) • EuclideanSpace.single 1 1
    let u2 : EuclideanSpace ℝ (Fin 2) :=
      (2 : ℝ) • EuclideanSpace.single 0 1 + (1 / 2 : ℝ) • EuclideanSpace.single 1 1
    let γ0 : WaveFront 2 :=
      { strength := 1, family := 0, leftLevel := u0, rightLevel := u1,
        speed := 3 / 2, width := 1, widthRefTime := 0, centerPos := -1, centerTime := -1,
        widthRate := 1, nextInteractTime := ⊤, precond := ContinuousLinearMap.id ℝ _ }
    let γ1 : WaveFront 2 :=
      { strength := -1 / 2, family := 1, leftLevel := u1, rightLevel := u2,
        speed := 15 / 4, width := 0, widthRefTime := 0, centerPos := 4, centerTime := 0,
        widthRate := -1 / 2, nextInteractTime := ⊤, precond := ContinuousLinearMap.id ℝ _ }
    let Γ : WaveSequence 2 := ⟨2, ![γ0, γ1]⟩
    IsConsistentWaveSequence burgers2Law burgers2WaveFamily Γ 0 ∧
    HasNoSameFamilyOverlap burgers2Law Γ 0 ∧
    (∀ k : Fin 2, SeparatedFamilySupports burgers2Law Γ k 0) ∧
    SeparatedWaveSupports burgers2Law Γ 0 ∧
    Γ.variation = 3 / 2 ∧
    reconstructWaveSeq burgers2WaveFamily u0 Γ 0 (-1) = u0 ∧
    reconstructWaveSeq burgers2WaveFamily u0 Γ 0 2 = u1 ∧
    reconstructWaveSeq burgers2WaveFamily u0 Γ 0 5 = u2 ∧
    (∀ k : Fin 2, BoundedVariationOn (reconFamilyComponent burgers2WaveFamily Γ k 0) Set.univ) ∧
    BoundedVariationOn (reconstructWaveSeq burgers2WaveFamily u0 Γ 0) Set.univ ∧
    (∃ C' : ℝ, 0 < C' ∧
      (1 / C') * (eVariationOn (reconstructWaveSeq burgers2WaveFamily u0 Γ 0) Set.univ).toReal ≤
        Γ.variation ∧
      Γ.variation ≤
        C' * (eVariationOn (reconstructWaveSeq burgers2WaveFamily u0 Γ 0) Set.univ).toReal) := by
  intro u0 u1 u2 γ0 γ1 Γ
  have hu0L : u0 ∈ burgers2Law.domain := by
    rw [burgers2Law_domain, mem_burgers2Domain_iff]; simp [u0]
  have hu1L : u1 ∈ burgers2Law.domain := by
    rw [burgers2Law_domain, mem_burgers2Domain_iff]; simp [u1]; norm_num
  have hu2L : u2 ∈ burgers2Law.domain := by
    rw [burgers2Law_domain, mem_burgers2Domain_iff]; simp [u2]; norm_num
  have h10 : u1 = burgers2WaveFamily.simpleCurve 0 u0 1 := by
    rw [burgers2WaveFamily_simpleCurve]; ext i; fin_cases i <;> simp [u0, u1]; norm_num
  have h21 : u2 = burgers2WaveFamily.elemCurve 1 u1 (-1 / 2) := by
    rw [burgers2WaveFamily_elemCurve]; ext i; fin_cases i <;> simp [u1, u2]; norm_num
  have hre0 : γ0.rightEdge burgers2Law 0 = 1 := by
    simp [WaveFront.rightEdge_apply, γ0, u1, burgers2Law_eigenval_zero]; norm_num
  have hle0 : γ0.leftEdge burgers2Law 0 = 0 := by
    simp [WaveFront.leftEdge_apply, γ0, u0, burgers2Law_eigenval_zero]
  have hsh_neg1 : smoothedHeaviside burgers2WaveFamily γ0 0 (-1) = 0 :=
    smoothedHeaviside_of_le_leftEdge burgers2WaveFamily γ0 0 (by linarith [hle0])
  have hsh2 := smoothedHeaviside_of_ge_rightEdge burgers2WaveFamily γ0 0 hu0L h10
    (by linarith [hle0, hre0]) (by linarith [hre0] : γ0.rightEdge _ 0 ≤ 2)
  have hsh5 := smoothedHeaviside_of_ge_rightEdge burgers2WaveFamily γ0 0 hu0L h10
    (by linarith [hle0, hre0]) (by linarith [hre0] : γ0.rightEdge _ 0 ≤ 5)
  have hnot1 : ¬ ((1 : ℝ) ≤ 0) := by norm_num
  have hcons : IsConsistentWaveSequence burgers2Law burgers2WaveFamily Γ 0 :=
    isConsistentWaveSequence_two burgers2WaveFamily γ0 γ1 0 rfl ⟨hu0L, hu1L⟩ ⟨hu1L, hu2L⟩
      (by simp [γ0, WaveFront.widthAt_apply]) (by simp [γ1, WaveFront.widthAt_apply])
      (by simp [γ0, u0, u1, burgers2Law_eigenval_zero]; norm_num)
      (by simp [γ1, u1, u2, burgers2Law_eigenval_one]; norm_num)
      (Or.inr ⟨by simp [γ0], isGenuinelyNonlinear_burgers2Law 0,
        by simp [γ0, u0, burgers2WaveFamily_simpleDomain_zero]; norm_num, h10⟩)
      (Or.inl ⟨rfl, by simp [γ1, u1, burgers2WaveFamily_elemDomain_one]; norm_num, h21⟩)
      isUnit_one isUnit_one (by simp [γ0, γ1, WaveFront.pos_apply]; norm_num)
  have hsepW : SeparatedWaveSupports burgers2Law Γ 0 := by
    rw [separatedWaveSupports_def, separatedSubsetSupports_def]
    refine ⟨fun j _ ↦ ?_, fun j _ h1 _ _ ↦ ?_, fun j' j _ _ hlt ↦ ?_⟩
    · dsimp only [Γ] at j ⊢; fin_cases j
      · simp [waveSupportLeft_def, waveSupportRight_def, γ0, u0, u1, WaveFront.widthAt_apply]
      · simp [waveSupportLeft_def, waveSupportRight_def, γ1]
    · dsimp only [Γ] at j h1 ⊢; fin_cases j
      · change γ0.leftEdge burgers2Law 0 < γ0.rightEdge burgers2Law 0; linarith [hle0, hre0]
      · simp [γ1] at h1
    · dsimp only [Γ] at j' j hlt ⊢; fin_cases j' <;> fin_cases j
      · exact absurd hlt (lt_irrefl _)
      · simp [waveSupportLeft_def, waveSupportRight_def, γ0, γ1, u1,
          WaveFront.widthAt_apply, WaveFront.pos_apply]; norm_num
      · exact absurd hlt (by decide)
      · exact absurd hlt (lt_irrefl _)
  have hsepF : ∀ k : Fin 2, SeparatedFamilySupports burgers2Law Γ k 0 := fun k ↦ by
    rw [separatedFamilySupports_def, separatedSubsetSupports_def]
    have hs := (separatedSubsetSupports_def _ _ _ _).mp ((separatedWaveSupports_def _ _ _).mp hsepW)
    exact ⟨fun j _ ↦ hs.1 j trivial, fun j _ h1 h2 hζ ↦ hs.2.1 j trivial h1 h2 hζ,
      fun j' j _ _ hlt ↦ hs.2.2 j' j trivial trivial hlt⟩
  obtain ⟨hK, hKU, _, hseg⟩ := burgers2_compactBall_props
  have hK_sim : ∀ j : Fin Γ.count, 0 < (Γ.waves j).width → 0 < (Γ.waves j).widthAt 0 →
      ∀ s ∈ uIcc 0 (Γ.waves j).strength,
        burgers2WaveFamily.simpleCurve (Γ.waves j).family (Γ.waves j).leftLevel s ∈
          Metric.closedBall ((3 / 2 : ℝ) • EuclideanSpace.single 0 1 +
            (1 : ℝ) • EuclideanSpace.single 1 1) (3 / 4) := by
    intro j hw _ s hs; dsimp only [Γ] at j hw hs ⊢; fin_cases j
    · exact hseg 1 zero_le_one le_rfl s hs
    · simp [γ1] at hw
  have hnorm_eq : ∀ j : Fin Γ.count,
      ‖(Γ.waves j).rightLevel - (Γ.waves j).leftLevel‖ = |(Γ.waves j).strength| := by
    intro j; dsimp only [Γ] at j ⊢; fin_cases j
    · have hsub : u1 - u0 = (1 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
        ext i; fin_cases i <;> simp [u0, u1]; norm_num
      simp [γ0, hsub]
    · have hsub : u2 - u1 = (-1 / 2 : ℝ) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
        ext i; fin_cases i <;> simp [u1, u2]; norm_num
      simp [γ1, hsub, norm_smul]; norm_num
  obtain ⟨_, _, hfam_bv⟩ := reconFamilyComponent_bv_equiv burgers2WaveFamily hK hKU
    (cl := 1) (cu := 1) zero_lt_one zero_lt_one
  obtain ⟨Csep, hCsep, hsep_bv⟩ := reconstructWaveSeq_bv_equiv_of_separated burgers2WaveFamily
    hK hKU (cl := 1) (cu := 1) zero_lt_one zero_lt_one
  obtain ⟨_, _, hcoerc_bv⟩ := reconstructWaveSeq_bv_equiv_of_coercive burgers2WaveFamily
    hK hKU (cl := 1) (cu := 1) (cCross := 1 / 2) zero_lt_one zero_lt_one (by norm_num)
  have hcoerc_Γ : ∀ x y : ℝ, (1 / 2 : ℝ) * ∑ k : Fin 2,
      ‖reconFamilyComponent burgers2WaveFamily Γ k 0 y -
        reconFamilyComponent burgers2WaveFamily Γ k 0 x‖ ≤
      ‖∑ k : Fin 2, (reconFamilyComponent burgers2WaveFamily Γ k 0 y -
        reconFamilyComponent burgers2WaveFamily Γ k 0 x)‖ := by
    intro x y
    have hsh1 : ∀ z : ℝ, smoothedHeaviside burgers2WaveFamily γ0 0 z 1 = 0 := fun z ↦ by
      rw [smoothedHeaviside_def, centeredWaveInitial_def]
      split_ifs <;> simp [γ0, u0, burgers2WaveFamily_simpleCurve]
    have hg0_1 : ∀ z : ℝ, reconFamilyComponent burgers2WaveFamily Γ 0 0 z 1 = 0 := fun z ↦ by
      dsimp only [Γ]; rw [reconFamilyComponent_def, reconContFamily_def, Fin.sum_univ_two,
        Fin.sum_univ_two]
      simp [γ0, γ1, hnot1, WaveFront.widthAt_apply, hsh1 z]
    have hg1_0 : ∀ z : ℝ, reconFamilyComponent burgers2WaveFamily Γ 1 0 z 0 = 0 := fun z ↦ by
      dsimp only [Γ]; rw [reconFamilyComponent_def, reconContFamily_def, Fin.sum_univ_two,
        Fin.sum_univ_two]
      simp [γ0, γ1, WaveFront.widthAt_apply, u1, u2]
    set d0 := reconFamilyComponent burgers2WaveFamily Γ 0 0 y -
      reconFamilyComponent burgers2WaveFamily Γ 0 0 x
    set d1 := reconFamilyComponent burgers2WaveFamily Γ 1 0 y -
      reconFamilyComponent burgers2WaveFamily Γ 1 0 x
    have hd0_1 : d0 1 = 0 := by simp [d0, hg0_1]
    have hd1_0 : d1 0 = 0 := by simp [d1, hg1_0]
    have hn0 : ‖d0‖ = |d0 0| := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, hd0_1]; simp [Real.sqrt_sq_eq_abs]
    have hn1 : ‖d1‖ = |d1 1| := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, hd1_0]; simp [Real.sqrt_sq_eq_abs]
    have hb0 : |d0 0| ≤ ‖d0 + d1‖ := by
      simpa [hd1_0, Real.norm_eq_abs] using PiLp.norm_apply_le (d0 + d1) 0
    have hb1 : |d1 1| ≤ ‖d0 + d1‖ := by
      simpa [hd0_1, Real.norm_eq_abs] using PiLp.norm_apply_le (d0 + d1) 1
    rw [Fin.sum_univ_two, Fin.sum_univ_two]; linarith
  have hcoerc_res := hcoerc_bv u0 Γ 0 hcons hsepF hK_sim
    (fun j ↦ by rw [one_mul, hnorm_eq]) (fun j _ ↦ by rw [one_mul, hnorm_eq]) hcoerc_Γ
  have hsep_res := hsep_bv u0 Γ 0 hcons hsepW hK_sim
    (fun j ↦ by rw [one_mul, hnorm_eq]) (fun j _ ↦ by rw [one_mul, hnorm_eq])
  have hrec : ∀ x : ℝ, reconstructWaveSeq burgers2WaveFamily u0 Γ 0 x =
      u0 + heavisideMidpoint (x - 4) • (u2 - u1) + smoothedHeaviside burgers2WaveFamily γ0 0 x :=
    fun x ↦ by
      dsimp only [Γ]; rw [reconstructWaveSeq_def, reconDiscont_def]
      simp_rw [reconContFamily_def, Fin.sum_univ_two]
      simp [γ0, γ1, hnot1, WaveFront.widthAt_apply, WaveFront.pos_apply]
  refine ⟨hcons, ?_, hsepF, hsepW, ?_, ?_, ?_, ?_, ?_, hcoerc_res.1,
    ⟨Csep, hCsep, hsep_res.2.1, hsep_res.2.2⟩⟩
  · rw [hasNoSameFamilyOverlap_def]; intro j' j hjj hfam; dsimp only [Γ] at j' j hjj hfam
    fin_cases j' <;> fin_cases j <;> simp [γ0, γ1] at hjj hfam
  · rw [WaveSequence.variation_def, Fin.sum_univ_two]; simp [Γ, γ0, γ1]; norm_num
  · rw [hrec, hsh_neg1, heavisideMidpoint_of_neg (by norm_num : (-1 : ℝ) - 4 < 0)]; simp
  · rw [hrec, hsh2, heavisideMidpoint_of_neg (by norm_num : (2 : ℝ) - 4 < 0)]; simp [γ0]
  · rw [hrec, hsh5, heavisideMidpoint_of_pos (by norm_num : 0 < (5 : ℝ) - 4)]; simp [γ0]; abel
  · intro k
    exact (hfam_bv Γ 0 k hcons (hsepF k) (fun j _ ↦ hK_sim j)
      (fun j _ ↦ by rw [one_mul, hnorm_eq]) (fun j _ _ ↦ by rw [one_mul, hnorm_eq])).1

/-- Non-vacuity witness instantiating the uniform compact BV-equivalence theorem
`reconstructWaveSeq_bv_equiv_of_compact` on `burgers2Law` / `burgers2WaveFamily` with a
small-variation separated two-wave sequence adapted to the uniform radius $\rho > 0$. -/
theorem reconstructWaveSeq_bv_equiv_compact_witness_burgers2 :
    let u0 : EuclideanSpace ℝ (Fin 2) :=
      (1 : ℝ) • EuclideanSpace.single 0 1 + (1 : ℝ) • EuclideanSpace.single 1 1
    ∃ C' : ℝ, 0 < C' ∧ ∃ Γ : WaveSequence 2,
      IsConsistentWaveSequence burgers2Law burgers2WaveFamily Γ 0 ∧
      (∀ k : Fin 2, SeparatedFamilySupports burgers2Law Γ k 0) ∧
      0 < Γ.variation ∧
      BoundedVariationOn (reconstructWaveSeq burgers2WaveFamily u0 Γ 0) Set.univ ∧
      (1 / C') * (eVariationOn (reconstructWaveSeq burgers2WaveFamily u0 Γ 0) Set.univ).toReal ≤
        Γ.variation ∧
      Γ.variation ≤
        C' * (eVariationOn (reconstructWaveSeq burgers2WaveFamily u0 Γ 0) Set.univ).toReal := by
  intro u0
  obtain ⟨hK, hKU, hu0K, hseg⟩ := burgers2_compactBall_props
  obtain ⟨ρ, hρ, C', hC', hcomp⟩ :=
    reconstructWaveSeq_bv_equiv_of_compact burgers2WaveFamily hK hKU hu0K
  let δ : ℝ := min ρ (1 / 2)
  have hδ0 : 0 < δ := lt_min hρ (by norm_num)
  have hδρ : δ ≤ ρ := min_le_left _ _
  have hδh : δ ≤ 1 / 2 := min_le_right _ _
  let u1 : EuclideanSpace ℝ (Fin 2) := u0 + δ • EuclideanSpace.single 0 1
  let u2 : EuclideanSpace ℝ (Fin 2) := u1 + (-δ / 2) • EuclideanSpace.single 1 1
  let γ0 : WaveFront 2 :=
    { strength := δ, family := 0, leftLevel := u0, rightLevel := u1,
      speed := 1 + δ / 2, width := δ, widthRefTime := 0, centerPos := -1, centerTime := -1,
      widthRate := δ, nextInteractTime := ⊤, precond := ContinuousLinearMap.id ℝ _ }
  let γ1 : WaveFront 2 :=
    { strength := -δ / 2, family := 1, leftLevel := u1, rightLevel := u2,
      speed := 4 - δ / 4, width := 0, widthRefTime := 0, centerPos := 4, centerTime := 0,
      widthRate := -δ / 2, nextInteractTime := ⊤, precond := ContinuousLinearMap.id ℝ _ }
  let Γ : WaveSequence 2 := ⟨2, ![γ0, γ1]⟩
  have hu0L : u0 ∈ burgers2Law.domain := hKU hu0K
  have hu1L : u1 ∈ burgers2Law.domain := by
    rw [burgers2Law_domain, mem_burgers2Domain_iff]; simp [u1, u0]; constructor <;> linarith
  have hu2L : u2 ∈ burgers2Law.domain := by
    rw [burgers2Law_domain, mem_burgers2Domain_iff, show u2 0 = 1 + δ by simp [u2, u1, u0],
      show u2 1 = 1 + -δ / 2 by simp [u2, u1, u0]]
    exact ⟨by linarith, by linarith, by linarith⟩
  have hle0 : γ0.leftEdge burgers2Law 0 = 0 := by
    simp [WaveFront.leftEdge_apply, γ0, u0, burgers2Law_eigenval_zero]
  have hre0 : γ0.rightEdge burgers2Law 0 = δ := by
    simp [WaveFront.rightEdge_apply, γ0, u1, u0, burgers2Law_eigenval_zero]
  have hcons : IsConsistentWaveSequence burgers2Law burgers2WaveFamily Γ 0 :=
    isConsistentWaveSequence_two burgers2WaveFamily γ0 γ1 0 rfl ⟨hu0L, hu1L⟩ ⟨hu1L, hu2L⟩
      (by simp [γ0, WaveFront.widthAt_apply, hδ0.le]) (by simp [γ1, WaveFront.widthAt_apply])
      (by simp [γ0, u0, u1, burgers2Law_eigenval_zero])
      (by simp [γ1, u1, u2, u0, burgers2Law_eigenval_one])
      (Or.inr ⟨hδ0, isGenuinelyNonlinear_burgers2Law 0,
        by simp [γ0, u0, burgers2WaveFamily_simpleDomain_zero]; constructor <;> linarith,
        (burgers2WaveFamily_simpleCurve 0 u0 δ).symm⟩)
      (Or.inl ⟨rfl, by simp [γ1, u1, u0, burgers2WaveFamily_elemDomain_one]; linarith,
        (burgers2WaveFamily_elemCurve 1 u1 (-δ / 2)).symm⟩)
      isUnit_one isUnit_one (by simp [γ0, γ1, WaveFront.pos_apply]; linarith)
  have hsepF : ∀ k : Fin 2, SeparatedFamilySupports burgers2Law Γ k 0 := fun k ↦ by
    rw [separatedFamilySupports_def, separatedSubsetSupports_def]
    refine ⟨fun j _ ↦ by
        dsimp only [Γ] at j ⊢; fin_cases j
        · simp [waveSupportLeft_def, waveSupportRight_def, γ0, u1, u0,
            WaveFront.widthAt_apply, hδ0]; linarith
        · simp [waveSupportLeft_def, waveSupportRight_def, γ1],
      fun j _ h1 _ _ ↦ by
        dsimp only [Γ] at j h1 ⊢; fin_cases j
        · change γ0.leftEdge burgers2Law 0 < γ0.rightEdge burgers2Law 0; linarith [hle0, hre0, hδ0]
        · simp [γ1] at h1,
      fun j' j hj' hj hlt ↦ by
        dsimp only [Γ] at j' j hj' hj hlt
        fin_cases j' <;> fin_cases j <;> simp [γ0, γ1] at hj' hj hlt
        · exact absurd (hj'.trans hj.symm) (by decide)⟩
  have hres := hcomp u0 Γ 0 hcons hsepF
    (fun j hw _ s hs ↦ by
      dsimp only [Γ] at j hw hs ⊢; fin_cases j
      · exact hseg δ hδ0.le (by linarith) s hs
      · simp [γ1] at hw)
    (fun j hw _ s hs ↦ by
      dsimp only [Γ] at j hw hs ⊢; fin_cases j
      · change s ∈ uIcc 0 δ at hs; rw [Set.uIcc_of_le hδ0.le] at hs
        change ‖burgers2WaveFamily.simpleCurve 0 u0 s - u0‖ ≤ ρ
        rw [burgers2WaveFamily_simpleCurve, add_sub_cancel_left]
        simp only [norm_smul, Real.norm_eq_abs, PiLp.norm_single, abs_one, mul_one,
          abs_of_nonneg hs.1]; linarith [hs.2]
      · simp [γ1] at hw)
    (fun j h0 ↦ by
      dsimp only [Γ] at j h0 ⊢; fin_cases j
      · change δ ≤ 0 ∨ γ0.widthAt 0 ≤ 0 at h0
        simp only [γ0, WaveFront.widthAt_apply] at h0; rcases h0 with h | h <;> linarith
      · change ‖(u2 - u1) - (-δ / 2) • burgers2Law.eigenvec 1 u0‖ ≤ ρ * |-δ / 2|
        have heig : burgers2Law.eigenvec 1 u0 = EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
          have hd1 := burgers2WaveFamily.hasDerivAt_simpleCurve 1 u0 hu0L 0
            (burgers2WaveFamily.zero_mem_simpleDomain 1 u0 hu0L)
          rw [burgers2WaveFamily.simpleCurve_zero 1 u0 hu0L] at hd1
          have ht2 : Tendsto (fun t : ℝ ↦ t⁻¹ • (burgers2WaveFamily.simpleCurve 1 u0 (0 + t) -
              burgers2WaveFamily.simpleCurve 1 u0 0)) (𝓝[≠] 0)
              (𝓝 (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) :=
            tendsto_const_nhds.congr' <| by
              filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
              rw [zero_add, burgers2WaveFamily_simpleCurve, burgers2WaveFamily_simpleCurve,
                zero_smul, add_zero, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ ht, one_smul]
          exact tendsto_nhds_unique (hasDerivAt_iff_tendsto_slope_zero.mp hd1) ht2
        rw [heig, show (u2 - u1) - (-δ / 2) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) = 0 by
          simp [u2], norm_zero]
        exact mul_nonneg hρ.le (abs_nonneg _))
  have hvar : 0 < Γ.variation := by
    rw [WaveSequence.variation_def, Fin.sum_univ_two]
    simp only [Γ, Matrix.cons_val_zero, Matrix.cons_val_one, γ0, γ1]
    rw [abs_of_pos hδ0, abs_of_neg (by linarith)]; linarith
  exact ⟨C', hC', Γ, hcons, hsepF, hvar, hres.1, hres.2.1, hres.2.2⟩

/-- Non-vacuity witness instantiating `reconProfile_local_zero_residual_extension` on the
positive-width $0$-rarefaction of `burgers2Law` / `burgers2WaveFamily` at $t = 0$. -/
theorem reconProfile_local_zero_residual_extension_burgers2 :
    let u0 : EuclideanSpace ℝ (Fin 2) :=
      (1 : ℝ) • EuclideanSpace.single 0 1 + (1 : ℝ) • EuclideanSpace.single 1 1
    let u1 : EuclideanSpace ℝ (Fin 2) :=
      (2 : ℝ) • EuclideanSpace.single 0 1 + (1 : ℝ) • EuclideanSpace.single 1 1
    let γ0 : WaveFront 2 :=
      { strength := 1, family := 0, leftLevel := u0, rightLevel := u1,
        speed := 3 / 2, width := 1, widthRefTime := 0, centerPos := -1, centerTime := -1,
        widthRate := 1, nextInteractTime := ⊤, precond := ContinuousLinearMap.id ℝ _ }
    ∃ τ : ℝ, 0 < τ ∧
      (∀ x : ℝ, reconProfileExtension burgers2WaveFamily γ0 0 0 x =
        u0 + smoothedHeaviside burgers2WaveFamily γ0 0 x) ∧
      (∀ t₁ ∈ Icc (-(τ / 2)) (τ / 2), ∀ t₂ ∈ Icc (-(τ / 2)) (τ / 2), t₁ ≤ t₂ →
        ∀ φ : ℝ → EuclideanSpace ℝ (Fin 2), ContDiff ℝ 1 φ → HasCompactSupport φ →
          (∫ x, ⟪burgers2Law.conserved (reconProfileExtension burgers2WaveFamily γ0 0 t₂ x) -
            burgers2Law.conserved (reconProfileExtension burgers2WaveFamily γ0 0 t₁ x), φ x⟫) -
          ∫ s in t₁..t₂, ∫ x, ⟪burgers2Law.flux
            (reconProfileExtension burgers2WaveFamily γ0 0 s x), deriv φ x⟫ = 0) ∧
      IsBVWeakStarSolution burgers2Law.conserved burgers2Law.flux (Icc 0 τ)
        (reconProfileExtension burgers2WaveFamily γ0 0 (-(τ / 2)))
        (fun s x ↦ reconProfileExtension burgers2WaveFamily γ0 0 (-(τ / 2) + s) x) := by
  intro u0 u1 γ0
  obtain ⟨τ, hτ, hmatch, _, _, hweak, hsol⟩ :=
    reconProfile_local_zero_residual_extension burgers2WaveFamily γ0 0
      (isGenuinelyNonlinear_burgers2Law 0)
      (by rw [burgers2Law_domain, mem_burgers2Domain_iff]; simp [γ0, u0])
      (by simp [γ0, u0, burgers2WaveFamily_simpleDomain_zero]; norm_num)
      (by rw [burgers2WaveFamily_simpleCurve]; ext i; fin_cases i <;> simp [γ0, u0, u1]; norm_num)
      (by simp [γ0]) (by simp [γ0, WaveFront.widthAt_apply])
      (fun _ ↦ by
        simp [WaveFront.leftEdge_apply, WaveFront.rightEdge_apply, γ0, u0, u1,
          burgers2Law_eigenval_zero])
  exact ⟨τ, hτ, hmatch, by simpa only [zero_sub, zero_add] using hweak,
    by simpa only [zero_sub] using hsol⟩

/-- **Counterexample for unguarded lower $BV$ bound
(`lem:recon`, `scheme-1.6.tex:7310-7324`)**: on `burgers2Law` / `burgers2WaveFamily` at $t = 0$,
two co-located shock fronts at $x = 0$ with nonzero strengths $+1$ and $-1$ give
`Γ.variation = 2 > 0` while `reconstructWaveSeq` is identically constant $u_0$, so
`eVariationOn (reconstructWaveSeq burgers2WaveFamily u0 Γ 0) Set.univ = 0` and no positive
constant $C'$ can satisfy `(1 / C') * Γ.variation ≤ eVariationOn ...`. -/
theorem reconstructWaveSeq_overlap_bv_counterexample :
    let u0 : EuclideanSpace ℝ (Fin 2) :=
      (1 : ℝ) • EuclideanSpace.single 0 1 + (2 : ℝ) • EuclideanSpace.single 1 1
    let u1 : EuclideanSpace ℝ (Fin 2) :=
      (2 : ℝ) • EuclideanSpace.single 0 1 + (2 : ℝ) • EuclideanSpace.single 1 1
    let γ0 : WaveFront 2 :=
      { strength := 1, family := 0, leftLevel := u0, rightLevel := u1,
        speed := 3 / 2, width := 0, widthRefTime := 0, centerPos := 0, centerTime := 0,
        widthRate := 1, nextInteractTime := ⊤, precond := ContinuousLinearMap.id ℝ _ }
    let γ1 : WaveFront 2 :=
      { strength := -1, family := 0, leftLevel := u1, rightLevel := u0,
        speed := 3 / 2, width := 0, widthRefTime := 0, centerPos := 0, centerTime := 0,
        widthRate := -1, nextInteractTime := ⊤, precond := ContinuousLinearMap.id ℝ _ }
    let Γ : WaveSequence 2 := ⟨2, ![γ0, γ1]⟩
    IsConsistentWaveSequence burgers2Law burgers2WaveFamily Γ 0 ∧
    Γ.variation = 2 ∧
    eVariationOn (reconstructWaveSeq burgers2WaveFamily u0 Γ 0) Set.univ = 0 ∧
    ∀ C' : ℝ, 0 < C' → ¬ (Γ.variation ≤ C' *
      (eVariationOn (reconstructWaveSeq burgers2WaveFamily u0 Γ 0) Set.univ).toReal) := by
  intro u0 u1 γ0 γ1 Γ
  have hu0L : u0 ∈ burgers2Law.domain := by
    rw [burgers2Law_domain, mem_burgers2Domain_iff]; simp [u0]
  have hu1L : u1 ∈ burgers2Law.domain := by
    rw [burgers2Law_domain, mem_burgers2Domain_iff]; simp [u1]; norm_num
  have h10 : u1 = burgers2WaveFamily.elemCurve 0 u0 1 := by
    rw [burgers2WaveFamily_elemCurve]; ext i; fin_cases i <;> simp [u0, u1]; norm_num
  have h01 : u0 = burgers2WaveFamily.elemCurve 0 u1 (-1) := by
    rw [burgers2WaveFamily_elemCurve]; ext i; fin_cases i <;> simp [u0, u1]; norm_num
  have hcons : IsConsistentWaveSequence burgers2Law burgers2WaveFamily Γ 0 :=
    isConsistentWaveSequence_two burgers2WaveFamily γ0 γ1 0 rfl ⟨hu0L, hu1L⟩ ⟨hu1L, hu0L⟩
      (by simp [γ0, WaveFront.widthAt_apply]) (by simp [γ1, WaveFront.widthAt_apply])
      (by simp [γ0, u0, u1, burgers2Law_eigenval_zero]; norm_num)
      (by simp [γ1, u0, u1, burgers2Law_eigenval_zero]; norm_num)
      (Or.inl ⟨rfl, by simp [γ0, u0, burgers2WaveFamily_elemDomain_zero]; norm_num, h10⟩)
      (Or.inl ⟨rfl, by simp [γ1, u1, burgers2WaveFamily_elemDomain_zero]; norm_num, h01⟩)
      isUnit_one isUnit_one (by simp [γ0, γ1, WaveFront.pos_apply])
  have hvar : Γ.variation = 2 := by
    rw [WaveSequence.variation_def, Fin.sum_univ_two]; simp [Γ, γ0, γ1]; norm_num
  have hconst : reconstructWaveSeq burgers2WaveFamily u0 Γ 0 = fun _ ↦ u0 := by
    ext x i; dsimp only [Γ]; rw [reconstructWaveSeq_def, reconDiscont_def]
    simp_rw [reconContFamily_def, Fin.sum_univ_two]
    simp [γ0, γ1, WaveFront.widthAt_apply, WaveFront.pos_apply]; ring
  have hevar : eVariationOn (reconstructWaveSeq burgers2WaveFamily u0 Γ 0) Set.univ = 0 := by
    rw [hconst]
    exact (eVariationOn.constant_on (f := fun _ : ℝ ↦ u0)
      (fun _ hx _ hy ↦ by rcases hx with ⟨_, _, rfl⟩; rcases hy with ⟨_, _, rfl⟩; rfl)).le.antisymm
      zero_le
  refine ⟨hcons, hvar, hevar, fun C' _ hle ↦ ?_⟩
  rw [hvar, hevar, ENNReal.toReal_zero, mul_zero] at hle; linarith

end NonVacuity

end Papers.arxiv_2411_09086

