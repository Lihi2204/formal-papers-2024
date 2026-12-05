module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. Chalendar, L. Oger, J.R. Partington,
   "Linear isometries of Hol(D)", arXiv:2402.14671, https://arxiv.org/abs/2402.14671, DOI:
   https://doi.org/10.1016/j.jmaa.2024.128619. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.AngularDerivative
public import Papers.arxiv_2402_14671.TwoSeminorms

import Mathlib.Analysis.Complex.AbsMax
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.Conformal.Moebius
import TauCeti.Analysis.Complex.Conformal.UnitDisc.Automorphism.Rotation

/-!
# Composition, Multiplication, and Weighted Invertibility for Similarity to Isometries

Formalization of Section 3.1, Section 3.2, and the invertibility preliminaries of Section 3.3 of
Chalendar--Oger--Partington, *Linear isometries of $\mathrm{Hol}(\mathbb{D})$*
(`arXiv:2402.14671`, `main.tex`, lines 540--673):

- **Composition operators (Theorem 3.2(i))**: `compOp φ hmaps` is similar to a Fréchet isometry
  on `HolUnitDisc` if and only if `extendDisc φ` is a bijective elliptic self-map of
  `Metric.ball 0 1` (`Complex.IsEllipticAut (extendDisc φ)`).
- **Multiplication operators (Theorem 3.2(ii) and Remark)**: `mulOp m` is similar to a Fréchet
  isometry on `HolUnitDisc` if and only if `m` is a unimodular constant `(α : ℂ) • 1`
  (`α : Circle`), equivalently `IsHolIsometry (mulOp m)`.
- **Invertibility of weighted composition operators
  (`\label{Lemme - Prop similaire isométries comp pond}` and `[ABCC, Prop. 2.1]`)**: any operator
  similar to an `IsHolIsometry` is a unit, and `weightedCompOp m φ hmaps` is a unit if and only if
  `extendDisc φ` maps `Metric.ball 0 1` bijectively onto itself and `extendDisc m` is zero-free on
  `Metric.ball 0 1`.

## Main declarations

- `Papers.arxiv_2402_14671.exists_compOp_conj_rotIsoOp_of_isEllipticAut`
- `Papers.arxiv_2402_14671.compOp_similar_isHolIsometry_iff`
- `Papers.arxiv_2402_14671.mulOp_similar_isHolIsometry_iff`
- `Papers.arxiv_2402_14671.mulOp_similar_isHolIsometry_iff_isHolIsometry`
- `Papers.arxiv_2402_14671.isUnit_of_similar_isHolIsometry`
- `Papers.arxiv_2402_14671.isUnit_weightedCompOp_iff`
- `Papers.arxiv_2402_14671.weightedCompOp_isUnit_of_similar_isHolIsometry`

## Source correspondence

- `main.tex` (`arXiv:2402.14671`):
  - Theorem 3.2(i) and Section 3.1:
    `Papers.arxiv_2402_14671.compOp_similar_isHolIsometry_iff`.
  - Theorem 3.2(ii), Section 3.2, and
    Remark at line 652:
    `Papers.arxiv_2402_14671.mulOp_similar_isHolIsometry_iff`,
    `Papers.arxiv_2402_14671.mulOp_similar_isHolIsometry_iff_isHolIsometry`.
  - `\label{Lemme - Prop similaire isométries comp pond}` and `[ABCC, Prop. 2.1]`
    (lines 661--673):
    `Papers.arxiv_2402_14671.isUnit_of_similar_isHolIsometry`,
    `Papers.arxiv_2402_14671.isUnit_weightedCompOp_iff`,
    `Papers.arxiv_2402_14671.weightedCompOp_isUnit_of_similar_isHolIsometry`.

## Formalization Notes

None for the results in this module.
-/

public section

namespace Papers.arxiv_2402_14671

open Complex Filter Metric Set Topology
open scoped ComplexConjugate

/-! ### Auxiliary helper on positive seminorm witness for nonzero elements -/

private lemma exists_discExhaustionSeminorm_pos_of_ne_zero {f : HolUnitDisc} (hf : f ≠ 0) :
    ∃ k : ℕ+, 0 < discExhaustionSeminorm k f := by
  obtain ⟨z, hz, hfz⟩ : ∃ z ∈ ball (0 : ℂ) 1, extendDisc f z ≠ 0 := by
    by_contra hzero
    push Not at hzero
    exact hf (HolOpenDisk.ext_ball fun z hz ↦ by rw [hzero z hz, extendDisc_zero])
  have hzn : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  obtain ⟨m, hm⟩ := (tendsto_discExhaustionRadius.eventually (lt_mem_nhds hzn)).exists
  refine ⟨m.succPNat, (norm_pos_iff.mpr hfz).trans_le ?_⟩
  exact norm_apply_le_discSeminorm (discExhaustionRadius_nonneg _)
    (discExhaustionRadius_lt_one _) f (mem_closedBall_zero_iff.mpr hm.le)

private lemma exists_mem_ball_inv_comp_ball_ne_zero {α : ℂ} (hα : ‖α‖ < 1) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : 1 - conj α * z ≠ 0 := by
  intro heq
  have h1 : ‖conj α * z‖ = 1 := by
    have : conj α * z = 1 := sub_eq_zero.mp heq |>.symm
    rw [this, norm_one]
  have hlt : ‖conj α * z‖ < 1 := by
    rw [norm_mul, Complex.norm_conj]
    have hzn : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    calc ‖α‖ * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hα.le (norm_nonneg z)
      _ < 1 := by simpa using hzn
  linarith

/-! ### 1. Composition Operators (Section 3.1, Theorem 3.2(i)) -/

/-- Conjugation of an elliptic automorphism `φ` by the disk involution
`ψ(z) = (α - z) / (1 - conj α * z)` reduces `compOp φ hmaps` to `rotIsoOp 1 β` for some
`β : Circle`, and provides an involutive unit `compOp ψ hψ`. -/
theorem exists_compOp_conj_rotIsoOp_of_isEllipticAut {φ : HolUnitDisc}
    (hmaps : Set.MapsTo (extendDisc φ) (ball (0 : ℂ) 1) (ball 0 1))
    (hell : Complex.IsEllipticAut (extendDisc φ)) :
    ∃ (ψ : HolUnitDisc)
      (hψ : Set.MapsTo (extendDisc ψ) (ball (0 : ℂ) 1) (ball 0 1))
      (β : Circle),
      (compOp ψ hψ).comp (compOp ψ hψ) = ContinuousLinearMap.id ℂ HolUnitDisc ∧
      (compOp ψ hψ).comp ((compOp φ hmaps).comp (compOp ψ hψ)) = rotIsoOp 1 β := by
  obtain ⟨hφd, hbij, α, hα_ball, hφα⟩ := Complex.isEllipticAut_iff.mp hell
  have hα : ‖α‖ < 1 := mem_ball_zero_iff.mp hα_ball
  let ψf : ℂ → ℂ := fun z ↦ (α - z) / (1 - conj α * z)
  have hψf_eq : ∀ z : ℂ, ψf z = -((z - α) / (1 - conj α * z)) := fun z ↦ by
    simp only [ψf]; ring
  have hψf_maps : MapsTo ψf (ball (0 : ℂ) 1) (ball 0 1) := fun z hz ↦ by
    rw [hψf_eq, mem_ball_zero_iff, norm_neg]
    exact mem_ball_zero_iff.mp
      (TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hα hz)
  have hψf_diff : DifferentiableOn ℂ ψf (ball (0 : ℂ) 1) := by
    have heq : ψf = fun z ↦ -((z - α) / (1 - conj α * z)) := funext hψf_eq
    rw [heq]
    exact (TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one hα).neg
  have hψf_inv : ∀ z ∈ ball (0 : ℂ) 1, ψf (ψf z) = z := fun z hz ↦ by
    have hd1 : 1 - conj α * z ≠ 0 := exists_mem_ball_inv_comp_ball_ne_zero hα hz
    have h1a : 1 - conj α * α ≠ 0 := exists_mem_ball_inv_comp_ball_ne_zero hα hα_ball
    have hden : 1 - conj α * ψf z = (1 - conj α * α) / (1 - conj α * z) := by
      dsimp only [ψf]
      field_simp [hd1]
      ring
    have hnum : α - ψf z = (z * (1 - conj α * α)) / (1 - conj α * z) := by
      dsimp only [ψf]
      rw [eq_div_iff hd1]
      rw [sub_mul, div_mul_cancel₀ _ hd1]
      ring
    dsimp only [ψf]
    rw [hnum, hden, div_div_div_cancel_right₀ hd1, mul_div_cancel_right₀ z h1a]
  have hψα : ψf α = 0 := by
    simp [ψf, sub_self, zero_div]
  have hψ0 : ψf 0 = α := by simp [ψf]
  let φinv : ℂ → ℂ := Function.invFunOn (extendDisc φ) (ball 0 1)
  have hφinv_diff : DifferentiableOn ℂ φinv (ball 0 1) := by
    rw [← hbij.image_eq]
    exact hφd.invFunOn isOpen_ball hbij.injOn
  have hφinv_maps : MapsTo φinv (ball (0 : ℂ) 1) (ball 0 1) := by
    intro w hw
    rw [← hbij.image_eq] at hw
    exact Function.invFunOn_mem hw
  have hφ_left : ∀ z ∈ ball (0 : ℂ) 1, φinv (extendDisc φ z) = z := fun z hz ↦
    hbij.injOn (hφinv_maps (hmaps hz)) hz
      (Function.invFunOn_eq (f := extendDisc φ) (Set.mem_image_of_mem _ hz))
  let φtilde : ℂ → ℂ := fun z ↦ ψf (extendDisc φ (ψf z))
  let φtilde_inv : ℂ → ℂ := fun z ↦ ψf (φinv (ψf z))
  have hft_diff : DifferentiableOn ℂ φtilde (ball (0 : ℂ) 1) :=
    hψf_diff.comp (hφd.comp hψf_diff hψf_maps) (hmaps.comp hψf_maps)
  have hfti_diff : DifferentiableOn ℂ φtilde_inv (ball (0 : ℂ) 1) :=
    hψf_diff.comp (hφinv_diff.comp hψf_diff hψf_maps) (hφinv_maps.comp hψf_maps)
  have hft_maps : MapsTo φtilde (ball (0 : ℂ) 1) (ball 0 1) :=
    hψf_maps.comp (hmaps.comp hψf_maps)
  have hfti_maps : MapsTo φtilde_inv (ball (0 : ℂ) 1) (ball 0 1) :=
    hψf_maps.comp (hφinv_maps.comp hψf_maps)
  have hft_left : ∀ z ∈ ball (0 : ℂ) 1, φtilde_inv (φtilde z) = z := fun z hz ↦ by
    dsimp only [φtilde_inv, φtilde]
    rw [hψf_inv _ (hmaps (hψf_maps hz)), hφ_left _ (hψf_maps hz), hψf_inv _ hz]
  have hft_zero : φtilde 0 = 0 := by simp [φtilde, hψ0, hφα, hψα]
  obtain ⟨c, hc_norm, hceq⟩ := TauCeti.exists_eqOn_const_mul_of_leftInvOn_ball_of_map_zero
    hft_diff hfti_diff hft_maps hfti_maps hft_left hft_zero
  let β : Circle := ⟨c, mem_sphere_zero_iff_norm.mpr hc_norm⟩
  let ψ : HolUnitDisc := ofDisc ψf hψf_diff
  have hψ : MapsTo (extendDisc ψ) (ball (0 : ℂ) 1) (ball 0 1) := fun z hz ↦ by
    rw [extendDisc_ofDisc_of_mem _ _ hz]
    exact hψf_maps hz
  refine ⟨ψ, hψ, β, ?_, ?_⟩
  · ext1 f
    refine HolOpenDisk.ext_ball fun z hz ↦ ?_
    rw [ContinuousLinearMap.comp_apply, compOp_apply ψ hψ _ hz, compOp_apply ψ hψ _ (hψ hz),
      extendDisc_ofDisc_of_mem _ _ hz, extendDisc_ofDisc_of_mem _ _ (hψf_maps hz),
      hψf_inv z hz, ContinuousLinearMap.id_apply]
  · ext1 f
    refine HolOpenDisk.ext_ball fun z hz ↦ ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      compOp_apply ψ hψ _ hz, compOp_apply φ hmaps _ (hψ hz),
      compOp_apply ψ hψ _ (hmaps (hψ hz)),
      extendDisc_ofDisc_of_mem _ _ hz, extendDisc_ofDisc_of_mem _ _ (hmaps (hψf_maps hz)),
      show ψf (extendDisc φ (ψf z)) = φtilde z from rfl, hceq hz,
      rotIsoOp_apply, Circle.coe_one, one_mul]

/-- **Theorem 3.2(i)**: A composition operator `compOp φ hmaps` on `HolUnitDisc` is similar to a
Fréchet isometry `V` if and only if `extendDisc φ` is an elliptic disk automorphism. -/
theorem compOp_similar_isHolIsometry_iff (φ : HolUnitDisc)
    (hmaps : Set.MapsTo (extendDisc φ) (Metric.ball (0 : ℂ) 1) (Metric.ball 0 1)) :
    (∃ V : HolUnitDisc →L[ℂ] HolUnitDisc,
        IsHolIsometry V ∧ AreSimilar (compOp φ hmaps) V) ↔
      Complex.IsEllipticAut (extendDisc φ) := by
  constructor
  · rintro ⟨V, hV, U, hU⟩
    by_contra hnot
    obtain ⟨w, ⟨-, hconv, -, -⟩, -⟩ :=
      Complex.denjoy_wolff (differentiableOn_extendDisc φ) hmaps hnot
    let g : HolUnitDisc := monom 1 1 - w • (1 : HolUnitDisc)
    have hg0 : g ≠ 0 := by
      intro hgz
      have h0 : extendDisc g 0 = 0 := by rw [hgz, extendDisc_zero]
      have hhalf : extendDisc g (1 / 2 : ℂ) = 0 := by rw [hgz, extendDisc_zero]
      have hm0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
      have hmhalf : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
      simp only [g, extendDisc_sub, extendDisc_monom 1 hm0, extendDisc_monom 1 hmhalf,
        extendDisc_smul, extendDisc_one hm0, extendDisc_one hmhalf, pow_one, mul_one] at h0 hhalf
      have : (1 / 2 : ℂ) = 0 := by linear_combination hhalf - h0
      norm_num at this
    have hUg0 : (↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc) g ≠ 0 := by
      intro h0
      have := congrArg (fun x ↦ (U.val : HolUnitDisc →L[ℂ] HolUnitDisc) x) h0
      have hinv : (U.val : HolUnitDisc →L[ℂ] HolUnitDisc)
          ((↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc) g) = g :=
        congrArg (fun (L : HolUnitDisc →L[ℂ] HolUnitDisc) ↦ L g) U.mul_inv
      rw [hinv, map_zero] at this
      exact hg0 this
    obtain ⟨k, hkpos⟩ := exists_discExhaustionSeminorm_pos_of_ne_zero hUg0
    have htend_C : Tendsto (fun n : ℕ ↦ ((compOp φ hmaps) ^ n) g) atTop (𝓝 0) := by
      rw [withSeminorms_discExhaustionSeminorm.tendsto_nhds]
      intro p ε hε
      let K : Set ℂ := closedBall 0 (discExhaustionRadius p)
      have hK_sub : K ⊆ ball (0 : ℂ) 1 := closedBall_subset_ball (discExhaustionRadius_lt_one p)
      have hK_cpt : IsCompact K := isCompact_closedBall 0 (discExhaustionRadius p)
      have hunif := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp
        hconv K hK_sub hK_cpt
      have hev := (Metric.tendstoUniformlyOn_iff.mp hunif) (ε / 2) (half_pos hε)
      refine hev.mono fun n hn ↦ ?_
      rw [sub_zero, discExhaustionSeminorm_apply]
      have hle : discExhaustionSeminorm p (((compOp φ hmaps) ^ n) g) ≤ ε / 2 := by
        rw [discExhaustionSeminorm_apply, discSeminorm_le_iff]
        intro z hz
        have hzb : z ∈ ball (0 : ℂ) 1 := hK_sub hz
        have hit : (extendDisc φ)^[n] z ∈ ball (0 : ℂ) 1 := hmaps.iterate n hzb
        rw [compOp_pow φ hmaps n g hzb]
        simp only [g, extendDisc_sub, extendDisc_monom 1 hit, extendDisc_smul,
          extendDisc_one hit, pow_one, mul_one]
        have hdz := hn z hz
        rw [dist_comm, Complex.dist_eq] at hdz
        exact hdz.le
      exact hle.trans_lt (half_lt_self hε)
    have htend_V : Tendsto
        (fun n : ℕ ↦ (V ^ n) ((↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc) g)) atTop (𝓝 0) := by
      have hseq : ∀ n : ℕ,
          (V ^ n) ((↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc) g) =
            (↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc) (((compOp φ hmaps) ^ n) g) := by
        intro n
        have hmul : (↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc) * compOp φ hmaps * U.val = V := by
          rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
            ContinuousLinearMap.comp_assoc]
          exact hU
        have hVpow : (↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc) * (compOp φ hmaps) ^ n * U.val =
            V ^ n := by
          induction n with
          | zero => rw [pow_zero, pow_zero, mul_one]; exact U.inv_mul
          | succ m ih =>
            have hmid : (↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc) *
                ((compOp φ hmaps) ^ m * compOp φ hmaps) * U.val =
                ((↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc) * (compOp φ hmaps) ^ m * U.val) *
                  ((↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc) * compOp φ hmaps * U.val) := by
              calc (↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc) *
                    ((compOp φ hmaps) ^ m * compOp φ hmaps) * U.val
                  = (↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc) * (compOp φ hmaps) ^ m *
                      ((U.val * (↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc)) *
                        (compOp φ hmaps * U.val)) := by
                    rw [U.mul_inv, one_mul]; simp only [mul_assoc]
                _ = ((↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc) * (compOp φ hmaps) ^ m * U.val) *
                      ((↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc) * compOp φ hmaps * U.val) := by
                    simp only [mul_assoc]
            rw [pow_succ, hmid, ih, hmul, ← pow_succ]
        have hUg : (U.val : HolUnitDisc →L[ℂ] HolUnitDisc)
            ((↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc) g) = g :=
          congrArg (fun (L : HolUnitDisc →L[ℂ] HolUnitDisc) ↦ L g) U.mul_inv
        calc (V ^ n) ((↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc) g)
            = ((↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc) * (compOp φ hmaps) ^ n * U.val)
                ((↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc) g) := by rw [hVpow]
          _ = (↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc) (((compOp φ hmaps) ^ n)
                ((U.val : HolUnitDisc →L[ℂ] HolUnitDisc)
                  ((↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc) g))) := rfl
          _ = (↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc) (((compOp φ hmaps) ^ n) g) := by rw [hUg]
      have h_u := ((↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc).continuous.tendsto 0).comp htend_C
      rw [map_zero] at h_u
      exact h_u.congr fun n ↦ (hseq n).symm
    have hnorm_tend : Tendsto
        (fun n : ℕ ↦ discExhaustionSeminorm k
          ((V ^ n) ((↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc) g))) atTop (𝓝 0) := by
      have hcont := (withSeminorms_discExhaustionSeminorm.continuous_seminorm k).tendsto 0
      rw [map_zero] at hcont
      exact hcont.comp htend_V
    have hconst : ∀ n : ℕ, discExhaustionSeminorm k
        ((V ^ n) ((↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc) g)) =
        discExhaustionSeminorm k ((↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc) g) := fun n ↦
      hV.pow n _ k
    have hlim := tendsto_nhds_unique (hnorm_tend.congr hconst) tendsto_const_nhds
    linarith
  · intro hell
    obtain ⟨ψ, hψ, β, hψ_sq, hconj⟩ := exists_compOp_conj_rotIsoOp_of_isEllipticAut hmaps hell
    let U : (HolUnitDisc →L[ℂ] HolUnitDisc)ˣ :=
      ⟨compOp ψ hψ, compOp ψ hψ,
        by rw [ContinuousLinearMap.mul_def, hψ_sq]; rfl,
        by rw [ContinuousLinearMap.mul_def, hψ_sq]; rfl⟩
    refine ⟨rotIsoOp 1 β, IsHolIsometry.rotIsoOp 1 β, U, ?_⟩
    exact hconj

/-! ### 2. Multiplication Operators (Section 3.2, Theorem 3.2(ii)) -/

/-- **Theorem 3.2(ii)**: A multiplication operator `mulOp m` on `HolUnitDisc` is similar to a
Fréchet isometry `V` if and only if `m` is a unimodular constant `(α : ℂ) • 1` (`α : Circle`). -/
theorem mulOp_similar_isHolIsometry_iff (m : HolUnitDisc) :
    (∃ V : HolUnitDisc →L[ℂ] HolUnitDisc,
        IsHolIsometry V ∧ AreSimilar (mulOp m) V) ↔
      ∃ α : Circle, m = (α : ℂ) • (1 : HolUnitDisc) := by
  constructor
  · rintro ⟨V, hV, U, hU⟩
    have hpow : ∀ n : ℕ, (V ^ n) ((↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc) 1) =
        (↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc) (m ^ n) := fun n ↦ by
      have hmul : (↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc) * mulOp m * U.val = V := by
        rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
          ContinuousLinearMap.comp_assoc]
        exact hU
      have hVpow : (↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc) * (mulOp m) ^ n * U.val = V ^ n := by
        induction n with
        | zero => rw [pow_zero, pow_zero, mul_one]; exact U.inv_mul
        | succ k ih =>
          have hmid : (↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc) *
              ((mulOp m) ^ k * mulOp m) * U.val =
              ((↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc) * (mulOp m) ^ k * U.val) *
                ((↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc) * mulOp m * U.val) := by
            calc (↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc) * ((mulOp m) ^ k * mulOp m) * U.val
                = (↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc) * (mulOp m) ^ k *
                    ((U.val * (↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc)) *
                      (mulOp m * U.val)) := by
                  rw [U.mul_inv, one_mul]; simp only [mul_assoc]
              _ = ((↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc) * (mulOp m) ^ k * U.val) *
                    ((↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc) * mulOp m * U.val) := by
                  simp only [mul_assoc]
          rw [pow_succ, hmid, ih, hmul, ← pow_succ]
      have hU1 : (U.val : HolUnitDisc →L[ℂ] HolUnitDisc)
          ((↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc) 1) = 1 :=
        congrArg (fun (L : HolUnitDisc →L[ℂ] HolUnitDisc) ↦ L 1) U.mul_inv
      calc (V ^ n) ((↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc) 1)
          = ((↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc) * (mulOp m) ^ n * U.val)
              ((↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc) 1) := by rw [hVpow]
        _ = (↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc) (((mulOp m) ^ n)
              ((U.val : HolUnitDisc →L[ℂ] HolUnitDisc)
                ((↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc) 1))) := rfl
        _ = (↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc) (((mulOp m) ^ n) 1) := by rw [hU1]
        _ = (↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc) (m ^ n) := by
            rw [mulOp_pow, mulOp_apply, mul_one]
    have hm_le : ∀ z ∈ ball (0 : ℂ) 1, ‖extendDisc m z‖ ≤ 1 := by
      intro z hz
      by_contra hgt
      rw [not_le] at hgt
      have hzn : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      obtain ⟨p₀, hp₀⟩ := (tendsto_discExhaustionRadius.eventually (lt_mem_nhds hzn)).exists
      let p : ℕ+ := p₀.succPNat
      have hzK : z ∈ closedBall (0 : ℂ) (discExhaustionRadius p) :=
        mem_closedBall_zero_iff.mpr hp₀.le
      let q : Seminorm ℂ HolUnitDisc := (discExhaustionSeminorm p).comp U.val.toLinearMap
      have hqc : Continuous q :=
        (withSeminorms_discExhaustionSeminorm.continuous_seminorm p).comp U.val.continuous
      obtain ⟨s, C, -, hC⟩ :=
        Seminorm.bound_of_continuous withSeminorms_discExhaustionSeminorm q hqc
      let M : ℝ := (C : ℝ) * (s.sup discExhaustionSeminorm)
          ((↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc) 1)
      have hbdd : ∀ n : ℕ, ‖extendDisc m z‖ ^ n ≤ M := fun n ↦ by
        have hm_n : m ^ n = (U.val : HolUnitDisc →L[ℂ] HolUnitDisc)
            ((V ^ n) ((↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc) 1)) := by
          rw [hpow n]
          exact (congrArg (fun (L : HolUnitDisc →L[ℂ] HolUnitDisc) ↦ L (m ^ n)) U.mul_inv).symm
        calc ‖extendDisc m z‖ ^ n
            = ‖extendDisc (m ^ n) z‖ := by rw [extendDisc_pow _ n hz, norm_pow]
          _ ≤ discExhaustionSeminorm p (m ^ n) :=
              norm_apply_le_discSeminorm (discExhaustionRadius_nonneg p)
                (discExhaustionRadius_lt_one p) (m ^ n) hzK
          _ = q ((V ^ n) ((↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc) 1)) := by
              rw [hm_n]; rfl
          _ ≤ (C • s.sup discExhaustionSeminorm)
                ((V ^ n) ((↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc) 1)) := hC _
          _ = (C : ℝ) * (s.sup discExhaustionSeminorm)
                ((V ^ n) ((↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc) 1)) := rfl
          _ = M := by
              congr 1
              rw [Seminorm.finset_sup_apply, Seminorm.finset_sup_apply]
              congr 1
              exact Finset.sup_congr rfl fun k _ ↦ Subtype.ext (hV.pow n _ k)
      have htend : Tendsto (fun n : ℕ ↦ ‖extendDisc m z‖ ^ n) atTop atTop :=
        tendsto_pow_atTop_atTop_of_one_lt hgt
      obtain ⟨N, hN⟩ := (htend.eventually_gt_atTop M).exists
      linarith [hbdd N]
    have hm_att : ∃ z₀ ∈ ball (0 : ℂ) 1, ‖extendDisc m z₀‖ = 1 := by
      by_contra hnone
      push Not at hnone
      have hlt : ∀ z ∈ ball (0 : ℂ) 1, ‖extendDisc m z‖ < 1 := fun z hz ↦
        lt_of_le_of_ne (hm_le z hz) (hnone z hz)
      have hpow_tend : Tendsto (fun n : ℕ ↦ m ^ n) atTop (𝓝 0) := by
        rw [withSeminorms_discExhaustionSeminorm.tendsto_nhds]
        intro k ε hε
        let K : Set ℂ := closedBall 0 (discExhaustionRadius k)
        have hK_cpt : IsCompact K := isCompact_closedBall 0 (discExhaustionRadius k)
        have hK_ne : K.Nonempty := ⟨0, mem_closedBall_self (discExhaustionRadius_nonneg k)⟩
        have hcont : ContinuousOn (fun z : ℂ ↦ ‖extendDisc m z‖) K :=
          ((differentiableOn_extendDisc m).continuousOn.mono
            (closedBall_subset_ball (discExhaustionRadius_lt_one k))).norm
        obtain ⟨z₀, hz₀K, hz₀max⟩ := hK_cpt.exists_isMaxOn hK_ne hcont
        have hk_lt : discExhaustionSeminorm k m < 1 := by
          have hle : discExhaustionSeminorm k m ≤ ‖extendDisc m z₀‖ := by
            rw [discExhaustionSeminorm_apply, discSeminorm_le_iff]
            intro z hz
            exact hz₀max hz
          exact hle.trans_lt
            (hlt z₀ (closedBall_subset_ball (discExhaustionRadius_lt_one k) hz₀K))
        have h0_le : 0 ≤ discExhaustionSeminorm k m := apply_nonneg _ _
        have hc_tend : Tendsto (fun n : ℕ ↦ (discExhaustionSeminorm k m) ^ n) atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one h0_le hk_lt
        have hle_pow : ∀ n : ℕ, discExhaustionSeminorm k (m ^ n) ≤
            (discExhaustionSeminorm k m) ^ n := fun n ↦ by
          induction n with
          | zero =>
            rw [pow_zero, pow_zero, discExhaustionSeminorm_apply, discSeminorm_one]
          | succ j ih =>
            rw [pow_succ, pow_succ, discExhaustionSeminorm_apply]
            exact (discSeminorm_mul_le (discExhaustionRadius_nonneg k)
              (discExhaustionRadius_lt_one k) (m ^ j) m).trans
              (mul_le_mul_of_nonneg_right
                (by simpa only [← discExhaustionSeminorm_apply] using ih) h0_le)
        refine (Metric.tendsto_nhds.mp hc_tend ε hε).mono fun n hn ↦ ?_
        rw [sub_zero]
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg h0_le n)] at hn
        exact (hle_pow n).trans_lt hn
      have hU10 : (↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc) 1 ≠ 0 := by
        intro h0
        have h1 : (1 : HolUnitDisc) = 0 := by
          have := congrArg (fun x ↦ (U.val : HolUnitDisc →L[ℂ] HolUnitDisc) x) h0
          have hinv : (U.val : HolUnitDisc →L[ℂ] HolUnitDisc)
              ((↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc) 1) = 1 :=
            congrArg (fun (L : HolUnitDisc →L[ℂ] HolUnitDisc) ↦ L 1) U.mul_inv
          rwa [hinv, map_zero] at this
        have hev := congrArg (fun f : HolUnitDisc ↦ extendDisc f 0) h1
        rw [extendDisc_one (mem_ball_self one_pos), extendDisc_zero] at hev
        exact one_ne_zero hev
      obtain ⟨k, hkpos⟩ := exists_discExhaustionSeminorm_pos_of_ne_zero hU10
      have htend_V : Tendsto
          (fun n : ℕ ↦ (V ^ n) ((↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc) 1)) atTop (𝓝 0) := by
        have h_u := ((↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc).continuous.tendsto 0).comp hpow_tend
        rw [map_zero] at h_u
        exact h_u.congr fun n ↦ (hpow n).symm
      have hnorm_tend : Tendsto
          (fun n : ℕ ↦ discExhaustionSeminorm k
            ((V ^ n) ((↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc) 1))) atTop (𝓝 0) := by
        have hcont := (withSeminorms_discExhaustionSeminorm.continuous_seminorm k).tendsto 0
        rw [map_zero] at hcont
        exact hcont.comp htend_V
      have hconst : ∀ n : ℕ, discExhaustionSeminorm k
          ((V ^ n) ((↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc) 1)) =
          discExhaustionSeminorm k ((↑U⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc) 1) := fun n ↦
        hV.pow n _ k
      have hlim := tendsto_nhds_unique (hnorm_tend.congr hconst) tendsto_const_nhds
      linarith
    obtain ⟨z₀, hz₀, hz₀_norm⟩ := hm_att
    have hmax : IsMaxOn (norm ∘ extendDisc m) (ball (0 : ℂ) 1) z₀ := fun z hz ↦ by
      change ‖extendDisc m z‖ ≤ ‖extendDisc m z₀‖
      rw [hz₀_norm]
      exact hm_le z hz
    have hconst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
      (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball (differentiableOn_extendDisc m) hz₀ hmax
    let α : Circle := ⟨extendDisc m z₀, mem_sphere_zero_iff_norm.mpr hz₀_norm⟩
    refine ⟨α, HolOpenDisk.ext_ball fun z hz ↦ ?_⟩
    rw [extendDisc_smul, extendDisc_one hz, mul_one]
    exact hconst hz
  · rintro ⟨α, rfl⟩
    have heq : mulOp ((α : ℂ) • (1 : HolUnitDisc)) = rotIsoOp α 1 := by
      ext1 f
      refine HolOpenDisk.ext_ball fun z _ ↦ ?_
      simp
    rw [heq]
    exact ⟨rotIsoOp α 1, IsHolIsometry.rotIsoOp α 1, AreSimilar.refl _⟩

/-- Remark at line 652 of `main.tex`: a multiplication operator is similar to an `IsHolIsometry`
if and only if it is itself an `IsHolIsometry`. -/
theorem mulOp_similar_isHolIsometry_iff_isHolIsometry (m : HolUnitDisc) :
    (∃ V : HolUnitDisc →L[ℂ] HolUnitDisc,
        IsHolIsometry V ∧ AreSimilar (mulOp m) V) ↔
      IsHolIsometry (mulOp m) := by
  constructor
  · intro h
    obtain ⟨α, rfl⟩ := (mulOp_similar_isHolIsometry_iff m).mp h
    have heq : mulOp ((α : ℂ) • (1 : HolUnitDisc)) = rotIsoOp α 1 := by
      ext1 f
      refine HolOpenDisk.ext_ball fun z _ ↦ ?_
      simp
    rw [heq]
    exact IsHolIsometry.rotIsoOp α 1
  · intro hm
    exact ⟨mulOp m, hm, AreSimilar.refl _⟩

/-! ### 3. Weighted Composition Operators: Invertibility Preliminaries (Section 3.3) -/

/-- Any continuous linear operator on `HolUnitDisc` similar to a Fréchet isometry is a unit. -/
theorem isUnit_of_similar_isHolIsometry {T V : HolUnitDisc →L[ℂ] HolUnitDisc}
    (hsim : AreSimilar T V) (hV : IsHolIsometry V) : IsUnit T :=
  hsim.isUnit_iff.mpr hV.isUnit

/-- Characterization of invertible weighted composition operators (`[ABCC, Prop. 2.1]`):
`weightedCompOp m φ hmaps` is a unit if and only if `extendDisc φ` maps `Metric.ball 0 1`
bijectively onto `Metric.ball 0 1` and `extendDisc m` is zero-free on `Metric.ball 0 1`. -/
theorem isUnit_weightedCompOp_iff (m φ : HolUnitDisc)
    (hmaps : Set.MapsTo (extendDisc φ) (Metric.ball (0 : ℂ) 1) (Metric.ball 0 1)) :
    IsUnit (weightedCompOp m φ hmaps) ↔
      Set.BijOn (extendDisc φ) (Metric.ball (0 : ℂ) 1) (Metric.ball 0 1) ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, extendDisc m z ≠ 0 := by
  constructor
  · intro hu
    have hsurj : Function.Surjective (weightedCompOp m φ hmaps) :=
      ((isUnit_iff_bijective _).mp hu).2
    have hm0 : ∀ z ∈ ball (0 : ℂ) 1, extendDisc m z ≠ 0 := by
      intro z hz hmz
      obtain ⟨g, hg⟩ := hsurj 1
      have hev := congrArg (fun h : HolUnitDisc ↦ extendDisc h z) hg
      rw [weightedCompOp_apply, hmz, zero_mul, extendDisc_one hz] at hev
      exact zero_ne_one hev
    have hu_mul : IsUnit (mulOp m) := (isUnit_mulOp_iff m).mpr hm0
    have hu_comp : IsUnit (compOp φ hmaps) := by
      let Um := hu_mul.unit
      have hUm : (Um : HolUnitDisc →L[ℂ] HolUnitDisc) = mulOp m := hu_mul.unit_spec
      have hfac : compOp φ hmaps =
          (↑Um⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc) * weightedCompOp m φ hmaps := by
        calc compOp φ hmaps
            = (1 : HolUnitDisc →L[ℂ] HolUnitDisc) * compOp φ hmaps := (one_mul _).symm
          _ = ((↑Um⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc) *
                (Um : HolUnitDisc →L[ℂ] HolUnitDisc)) * compOp φ hmaps := by rw [Um.inv_mul]
          _ = (↑Um⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc) *
                (mulOp m * compOp φ hmaps) := by rw [mul_assoc, hUm]
          _ = (↑Um⁻¹ : HolUnitDisc →L[ℂ] HolUnitDisc) * weightedCompOp m φ hmaps := rfl
      rw [hfac]
      exact (Um⁻¹).isUnit.mul hu
    let U := hu_comp.unit
    have hU_spec : (U : HolUnitDisc →L[ℂ] HolUnitDisc) = compOp φ hmaps := hu_comp.unit_spec
    let S : HolUnitDisc →L[ℂ] HolUnitDisc := ↑U⁻¹
    have hCS : ∀ f : HolUnitDisc, compOp φ hmaps (S f) = f := fun f ↦ by
      have hmul : (U : HolUnitDisc →L[ℂ] HolUnitDisc) * S = 1 := U.mul_inv
      rw [hU_spec] at hmul
      exact congrArg (fun L : HolUnitDisc →L[ℂ] HolUnitDisc ↦ L f) hmul
    have hSC : ∀ f : HolUnitDisc, S (compOp φ hmaps f) = f := fun f ↦ by
      have hmul : S * (U : HolUnitDisc →L[ℂ] HolUnitDisc) = 1 := U.inv_mul
      rw [hU_spec] at hmul
      exact congrArg (fun L : HolUnitDisc →L[ℂ] HolUnitDisc ↦ L f) hmul
    have hCinj : Function.Injective (compOp φ hmaps) := fun f g h ↦ by
      have := congrArg S h
      rwa [hSC, hSC] at this
    have hSmul : ∀ f g : HolUnitDisc, S (f * g) = S f * S g := fun f g ↦
      hCinj (by rw [hCS, compOp_mul, hCS, hCS])
    have hSone : S 1 = 1 := hCinj (by rw [hCS, compOp_one])
    have hSmon : ∀ n : ℕ, S (monom 1 n) = (S (monom 1 1)) ^ n := fun n ↦ by
      induction n with
      | zero => rw [monom_zero, pow_zero, hSone]
      | succ k ih =>
        rw [show monom 1 (k + 1) = monom 1 k * monom 1 1 from (monom_mul 1 k 1).symm,
          hSmul, ih, pow_succ]
    obtain ⟨ψ, hψ, hS_eq⟩ := (isCompOp_iff_map_monom S).mpr hSmon
    have hφψ : ∀ z ∈ ball (0 : ℂ) 1, extendDisc φ (extendDisc ψ z) = z := fun z hz ↦ by
      have hev1 := congrArg (fun f : HolUnitDisc ↦ extendDisc f z) (hSC (monom 1 1))
      rw [hS_eq, compOp_apply ψ hψ _ hz, compOp_apply φ hmaps _ (hψ hz),
        extendDisc_monom 1 (hmaps (hψ hz)), extendDisc_monom 1 hz, pow_one, pow_one] at hev1
      exact hev1
    have hψφ : ∀ z ∈ ball (0 : ℂ) 1, extendDisc ψ (extendDisc φ z) = z := fun z hz ↦ by
      have hev := congrArg (fun f : HolUnitDisc ↦ extendDisc f z) (hCS (monom 1 1))
      rw [hS_eq, compOp_apply φ hmaps _ hz, compOp_apply ψ hψ _ (hmaps hz),
        extendDisc_monom 1 (hψ (hmaps hz)), extendDisc_monom 1 hz, pow_one, pow_one] at hev
      exact hev
    refine ⟨⟨hmaps, fun x hx y hy hxy ↦ ?_, fun y hy ↦ ⟨extendDisc ψ y, hψ hy, hφψ y hy⟩⟩, hm0⟩
    rw [← hψφ x hx, hxy, hψφ y hy]
  · rintro ⟨hbij, hm0⟩
    have hu_mul : IsUnit (mulOp m) := (isUnit_mulOp_iff m).mpr hm0
    let g : ℂ → ℂ := Function.invFunOn (extendDisc φ) (ball 0 1)
    have hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1) := by
      rw [← hbij.image_eq]
      exact (differentiableOn_extendDisc φ).invFunOn isOpen_ball hbij.injOn
    have hg_maps : MapsTo g (ball (0 : ℂ) 1) (ball 0 1) := fun w hw ↦ by
      rw [← hbij.image_eq] at hw
      exact Function.invFunOn_mem hw
    let ψ : HolUnitDisc := ofDisc g hg_diff
    have hψ : MapsTo (extendDisc ψ) (ball (0 : ℂ) 1) (ball 0 1) := fun z hz ↦ by
      rw [extendDisc_ofDisc_of_mem _ _ hz]
      exact hg_maps hz
    have hleft : (compOp ψ hψ).comp (compOp φ hmaps) = ContinuousLinearMap.id ℂ HolUnitDisc := by
      ext1 f
      refine HolOpenDisk.ext_ball fun z hz ↦ ?_
      rw [ContinuousLinearMap.comp_apply, compOp_apply ψ hψ _ hz, compOp_apply φ hmaps _ (hψ hz),
        extendDisc_ofDisc_of_mem _ _ hz, ContinuousLinearMap.id_apply]
      have hzb : z ∈ extendDisc φ '' ball (0 : ℂ) 1 := by rwa [hbij.image_eq]
      rw [Function.invFunOn_eq (f := extendDisc φ) hzb]
    have hright : (compOp φ hmaps).comp (compOp ψ hψ) = ContinuousLinearMap.id ℂ HolUnitDisc := by
      ext1 f
      refine HolOpenDisk.ext_ball fun z hz ↦ ?_
      rw [ContinuousLinearMap.comp_apply, compOp_apply φ hmaps _ hz,
        compOp_apply ψ hψ _ (hmaps hz),
        extendDisc_ofDisc_of_mem _ _ (hmaps hz), ContinuousLinearMap.id_apply]
      rw [hbij.injOn (hg_maps (hmaps hz)) hz
        (Function.invFunOn_eq (f := extendDisc φ) (Set.mem_image_of_mem _ hz))]
    have hu_comp : IsUnit (compOp φ hmaps) :=
      ⟨⟨compOp φ hmaps, compOp ψ hψ, hright, hleft⟩, rfl⟩
    rw [weightedCompOp_eq_mulOp_comp, ← ContinuousLinearMap.mul_def]
    exact hu_mul.mul hu_comp

/-- **Lemma**: if
`weightedCompOp m φ hmaps` is similar to a Fréchet isometry `V`, then `weightedCompOp m φ hmaps`
is a unit (in particular `extendDisc φ` is bijective on `Metric.ball 0 1` and `extendDisc m` is
zero-free on `Metric.ball 0 1`). -/
theorem weightedCompOp_isUnit_of_similar_isHolIsometry {m φ : HolUnitDisc}
    {hmaps : Set.MapsTo (extendDisc φ) (Metric.ball (0 : ℂ) 1) (Metric.ball 0 1)}
    {V : HolUnitDisc →L[ℂ] HolUnitDisc}
    (hsim : AreSimilar (weightedCompOp m φ hmaps) V) (hV : IsHolIsometry V) :
    IsUnit (weightedCompOp m φ hmaps) :=
  isUnit_of_similar_isHolIsometry hsim hV

end Papers.arxiv_2402_14671

end
