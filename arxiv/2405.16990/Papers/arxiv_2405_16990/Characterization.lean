module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Firouzi Parizi, A. Alijani, M. A.
   Dehghan, "Biframes and some of their properties", arXiv:2405.16990,
   https://arxiv.org/abs/2405.16990, DOI: https://doi.org/10.1186/s13660-022-02844-7. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_16990.BiframeOperator

/-!
# Characterization of Biframes

Formalization of Section 5 of `arXiv:2405.16990`: operator-theoretic characterizations of
biframes and Parseval biframes formed from Bessel sequences via orthonormal bases, dual-frame
consequences for Parseval biframes, characterization of biframes with a fixed frame component via
generalized duals, and characterization of biframes with a fixed Riesz basis component.

## Main declarations

- Bessel-sequence realization (`Papers.arxiv_2405_16990`): `exists_clm_eq_of_isBesselFamily`.
- Bessel & Parseval biframe characterizations: `theorem_33`, `corollary_5_2_iff`,
  `corollary_5_2_isDualFramePair`.
- Frame & Riesz-basis biframe characterizations: `theorem_69_tfae`, `theorem_69_i_iff_ii`,
  `theorem_69_ii_iff_iii`, `theorem_5_4_iff`, `theorem_5_4_isRieszBasis`.

## Source correspondence

From `main.tex` (`arXiv:2405.16990`):

- Section 5 (`main.tex:522-555`): `exists_clm_eq_of_isBesselFamily`,
  `theorem_33`, `corollary_5_2_iff`, `corollary_5_2_isDualFramePair`.
- Section 5 (`main.tex:560-605`): `theorem_69_tfae`, `theorem_69_i_iff_ii`,
  `theorem_69_ii_iff_iii`, `theorem_5_4_iff`, `theorem_5_4_isRieszBasis`.

## Formalization Notes

None in this module; series convergence uses unconditional convergence (`HasSum`), avoiding
conditional-reordering issues documented in `README.md#formalization-notes`.
-/

public section

open Filter Set Topology ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate

namespace Papers.arxiv_2405_16990

/-! ### Private operator and Bessel-sequence helpers -/

section Helpers

private lemma ringInverse_apply_self {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] {A : H →L[𝕜] H} (hA : IsUnit A) (x : H) :
    Ring.inverse A (A x) = x :=
  DFunLike.congr_fun (Ring.inverse_mul_cancel A hA) x

private lemma self_apply_ringInverse {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] {A : H →L[𝕜] H} (hA : IsUnit A) (x : H) :
    A (Ring.inverse A x) = x :=
  DFunLike.congr_fun (Ring.mul_inverse_cancel A hA) x

private lemma isUnit_ringInverse {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] {A : H →L[𝕜] H} (hA : IsUnit A) :
    IsUnit (Ring.inverse A) := by
  obtain ⟨u, rfl⟩ := hA
  rw [Ring.inverse_unit]
  exact u⁻¹.isUnit

private lemma ringInverse_ringInverse {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] {A : H →L[𝕜] H} (hA : IsUnit A) :
    Ring.inverse (Ring.inverse A) = A := by
  obtain ⟨u, rfl⟩ := hA
  simp

private lemma ringInverse_comp {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] {A B : H →L[𝕜] H} (hA : IsUnit A) (hB : IsUnit B) :
    Ring.inverse (A ∘L B) = Ring.inverse B ∘L Ring.inverse A := by
  obtain ⟨u, rfl⟩ := hA
  obtain ⟨v, rfl⟩ := hB
  have huv : ((u : H →L[𝕜] H) ∘L (v : H →L[𝕜] H)) = ((u * v : (H →L[𝕜] H)ˣ) : H →L[𝕜] H) := rfl
  rw [huv, Ring.inverse_unit, Ring.inverse_unit, Ring.inverse_unit, mul_inv_rev]
  rfl

private lemma isPosBoundedBelow_ringInverse {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {S : H →L[ℂ] H} (hS : IsPosBoundedBelow S) :
    IsPosBoundedBelow (Ring.inverse S) := by
  have hsp : IsStrictlyPositive S := isPosBoundedBelow_iff_isStrictlyPositive.mp hS
  have hunit : IsUnit (Ring.inverse S) := isUnit_ringInverse hsp.isUnit
  have hpos : (Ring.inverse S).IsPositive := by
    rw [ContinuousLinearMap.isPositive_iff_complex]
    intro x
    set y : H := Ring.inverse S x
    have hy : S y = x := self_apply_ringInverse hsp.isUnit x
    have hSy := (ContinuousLinearMap.isPositive_iff_complex S).mp
      (ContinuousLinearMap.nonneg_iff_isPositive.mp hsp.nonneg) y
    have hinner : ⟪Ring.inverse S x, x⟫_ℂ = starRingEnd ℂ ⟪S y, y⟫_ℂ := by
      have h1 : ⟪Ring.inverse S x, x⟫_ℂ = ⟪y, S y⟫_ℂ := by
        dsimp only [y]
        rw [hy]
      rw [h1, ← inner_conj_symm]
    rw [hinner, ← hSy.1]
    simp only [RCLike.re_to_complex, Complex.conj_ofReal, Complex.ofReal_re, true_and, ge_iff_le]
    exact hSy.2
  exact isPosBoundedBelow_iff_isStrictlyPositive.mpr
    (hunit.isStrictlyPositive (ContinuousLinearMap.nonneg_iff_isPositive.mpr hpos))

private lemma hasSum_frameCLM {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] {f : ι → H} {B : ℝ}
    (hf : IsBesselFamily 𝕜 f B) (x : H) :
    HasSum (fun k ↦ ⟪f k, x⟫_𝕜 • f k) (hf.frameCLM x) := by
  rw [hf.frameCLM_apply]
  exact (hf.hasSum_synthesisCLM (hf.analysisCLM x)).congr_fun fun k ↦ by
    rw [hf.analysisCLM_apply]

private lemma isUnit_frameCLM {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] [CompleteSpace H] {f : ι → H} {A B : ℝ}
    (hf : IsHilbertFrame 𝕜 f A B) : IsUnit hf.isBesselFamily.frameCLM := by
  rw [← hf.coe_frameEquiv]
  exact ContinuousLinearMap.isUnit_iff_bijective.mpr hf.frameEquiv.bijective

private lemma isBesselFamily_comp_clm {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {u : ι → H} {B : ℝ}
    (hu : IsBesselFamily ℂ u B) (M : H →L[ℂ] H) :
    IsBesselFamily ℂ (fun k ↦ M (u k)) (B * ‖M.adjoint‖ ^ 2) := by
  refine isBesselFamily_iff.mpr ⟨mul_nonneg hu.nonneg (sq_nonneg _), fun x ↦ ?_⟩
  have hinner : ∀ k : ι, ‖⟪M (u k), x⟫_ℂ‖ ^ 2 = ‖⟪u k, M.adjoint x⟫_ℂ‖ ^ 2 := fun k ↦ by
    rw [ContinuousLinearMap.adjoint_inner_right]
  simp_rw [hinner]
  refine ⟨hu.summable (M.adjoint x), ?_⟩
  calc ∑' k, ‖⟪u k, M.adjoint x⟫_ℂ‖ ^ 2
      ≤ B * ‖M.adjoint x‖ ^ 2 := hu.tsum_le (M.adjoint x)
    _ ≤ B * (‖M.adjoint‖ * ‖x‖) ^ 2 :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (M.adjoint.le_opNorm x) 2) hu.nonneg
    _ = (B * ‖M.adjoint‖ ^ 2) * ‖x‖ ^ 2 := by ring

private lemma isBesselFamily_add {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {u v : ι → H} {Bu Bv : ℝ} (hu : IsBesselFamily ℂ u Bu)
    (hv : IsBesselFamily ℂ v Bv) :
    IsBesselFamily ℂ (fun k ↦ u k + v k) (2 * (Bu + Bv)) := by
  have hB : 0 ≤ 2 * (Bu + Bv) := by linarith [hu.nonneg, hv.nonneg]
  refine isBesselFamily_iff.mpr ⟨hB, fun x ↦ ?_⟩
  have hpt : ∀ k : ι,
      ‖⟪u k + v k, x⟫_ℂ‖ ^ 2 ≤ 2 * (‖⟪u k, x⟫_ℂ‖ ^ 2 + ‖⟪v k, x⟫_ℂ‖ ^ 2) := fun k ↦ by
    rw [inner_add_left]
    have htri : ‖⟪u k, x⟫_ℂ + ⟪v k, x⟫_ℂ‖ ≤ ‖⟪u k, x⟫_ℂ‖ + ‖⟪v k, x⟫_ℂ‖ := norm_add_le _ _
    calc ‖⟪u k, x⟫_ℂ + ⟪v k, x⟫_ℂ‖ ^ 2
        ≤ (‖⟪u k, x⟫_ℂ‖ + ‖⟪v k, x⟫_ℂ‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
      _ ≤ 2 * (‖⟪u k, x⟫_ℂ‖ ^ 2 + ‖⟪v k, x⟫_ℂ‖ ^ 2) := by
          nlinarith [sq_nonneg (‖⟪u k, x⟫_ℂ‖ - ‖⟪v k, x⟫_ℂ‖)]
  have hsum_rhs : Summable (fun k ↦ 2 * (‖⟪u k, x⟫_ℂ‖ ^ 2 + ‖⟪v k, x⟫_ℂ‖ ^ 2)) :=
    ((hu.summable x).add (hv.summable x)).mul_left 2
  have hsum_lhs : Summable (fun k ↦ ‖⟪u k + v k, x⟫_ℂ‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hpt hsum_rhs
  refine ⟨hsum_lhs, ?_⟩
  calc ∑' k, ‖⟪u k + v k, x⟫_ℂ‖ ^ 2
      ≤ ∑' k, 2 * (‖⟪u k, x⟫_ℂ‖ ^ 2 + ‖⟪v k, x⟫_ℂ‖ ^ 2) :=
        hsum_lhs.tsum_le_tsum hpt hsum_rhs
    _ = 2 * ((∑' k, ‖⟪u k, x⟫_ℂ‖ ^ 2) + (∑' k, ‖⟪v k, x⟫_ℂ‖ ^ 2)) := by
        rw [tsum_mul_left, (hu.summable x).tsum_add (hv.summable x)]
    _ ≤ 2 * (Bu * ‖x‖ ^ 2 + Bv * ‖x‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add (hu.tsum_le x) (hv.tsum_le x)) zero_le_two
    _ = (2 * (Bu + Bv)) * ‖x‖ ^ 2 := by ring

private lemma exists_isHilbertFrame_of_bessel_hasSum_id {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {u v : ι → H} {Bu Bv : ℝ}
    (hu : IsBesselFamily ℂ u Bu) (hv : IsBesselFamily ℂ v Bv)
    (hsum : ∀ x : H, HasSum (fun k ↦ ⟪u k, x⟫_ℂ • v k) x) :
    ∃ A B : ℝ, IsHilbertFrame ℂ u A B := by
  let Dv : ℝ := Bv + 1
  have hDv : 0 < Dv := by linarith [hv.nonneg]
  have hv' : IsBesselFamily ℂ v Dv := hv.mono (by linarith)
  let Du : ℝ := Bu + 1
  have hDu : 0 < Du := by linarith [hu.nonneg]
  have hu' : IsBesselFamily ℂ u Du := hu.mono (by linarith)
  let A : ℝ := min Dv⁻¹ Du
  have hA : 0 < A := lt_min (inv_pos.mpr hDv) hDu
  refine ⟨A, Du, isHilbertFrame_iff.mpr
    ⟨hA, min_le_right _ _, fun x ↦ ⟨hu.summable x, ?_, hu'.tsum_le x⟩⟩⟩
  have hsyn : HasSum (fun k ↦ ⟪u k, x⟫_ℂ • v k) (hv'.synthesisCLM (hu.analysisCLM x)) :=
    (hv'.hasSum_synthesisCLM (hu.analysisCLM x)).congr_fun fun k ↦ by
      rw [hu.analysisCLM_apply]
  have hx_eq : hv'.synthesisCLM (hu.analysisCLM x) = x := hsyn.unique (hsum x)
  have hnorm : ‖x‖ ≤ √Dv * ‖hu.analysisCLM x‖ := by
    calc ‖x‖ = ‖hv'.synthesisCLM (hu.analysisCLM x)‖ := by rw [hx_eq]
      _ ≤ ‖hv'.synthesisCLM‖ * ‖hu.analysisCLM x‖ := hv'.synthesisCLM.le_opNorm _
      _ ≤ √Dv * ‖hu.analysisCLM x‖ :=
          mul_le_mul_of_nonneg_right hv'.norm_synthesisCLM_le (norm_nonneg _)
  have hsq : ‖x‖ ^ 2 ≤ Dv * (∑' k, ‖⟪u k, x⟫_ℂ‖ ^ 2) := by
    calc ‖x‖ ^ 2 ≤ (√Dv * ‖hu.analysisCLM x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ = (√Dv) ^ 2 * ‖hu.analysisCLM x‖ ^ 2 := by ring
      _ = Dv * (∑' k, ‖⟪u k, x⟫_ℂ‖ ^ 2) := by
          rw [Real.sq_sqrt hDv.le, hu.norm_analysisCLM_apply_sq]
  have hinv : Dv⁻¹ * ‖x‖ ^ 2 ≤ ∑' k, ‖⟪u k, x⟫_ℂ‖ ^ 2 := (inv_mul_le_iff₀ hDv).mpr hsq
  exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)).trans hinv

end Helpers

/-! ### Bessel-sequence realization and Theorem 5.1 / Corollary 5.2 -/

section BesselAndParsevalBiframe

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H]

/-- Every Bessel sequence `f : ι → H` in a complete Hilbert space is the image of any given
orthonormal basis `e : HilbertBasis ι 𝕜 H` under a bounded linear operator `U : H →L[𝕜] H`. -/
theorem exists_clm_eq_of_isBesselFamily (e : HilbertBasis ι 𝕜 H) {f : ι → H} {B : ℝ}
    (hf : IsBesselFamily 𝕜 f B) :
    ∃ U : H →L[𝕜] H, ∀ k : ι, f k = U (e k) := by
  classical
  refine ⟨hf.synthesisCLM ∘L e.repr.toContinuousLinearEquiv.toContinuousLinearMap, fun k ↦ ?_⟩
  rw [ContinuousLinearMap.comp_apply]
  change f k = hf.synthesisCLM (e.repr (e k))
  have hs := hf.hasSum_synthesisCLM (e.repr (e k))
  have hterm : ∀ i : ι, (e.repr (e k) i) • f i = if i = k then f k else 0 := fun i ↦ by
    rw [HilbertBasis.repr_apply_apply]
    by_cases hik : i = k
    · subst hik
      simp [e.orthonormal.1 i]
    · rw [e.orthonormal.2 hik, zero_smul, ite_eq_right_iff.mpr fun h ↦ (hik h).elim]
  have hs' : HasSum (fun i : ι ↦ if i = k then f k else 0) (hf.synthesisCLM (e.repr (e k))) :=
    hs.congr_fun fun i ↦ (hterm i).symm
  exact (hasSum_ite_eq k (f k)).unique hs'

end BesselAndParsevalBiframe

section ComplexBesselCharacterization

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma biframeOp_hilbertBasis_eq_one (e : HilbertBasis ι ℂ H) :
    (hilbertBasis_isBiframe e).biframeOp = 1 := by
  obtain ⟨_, h1⟩ := isParsevalBiframe_iff_biframeOp_eq_one.mp (hilbertBasis_isParsevalBiframe e)
  exact h1

/-- Characterization of biframes formed by two Bessel sequences on a complex Hilbert space:
`(f, g)` is a biframe iff `f_k = Q^r W e_k` and `g_k = Q^t T e_k` for some `Q ∈ B^+_{b.b.}(H)` and
bounded operators `T, W` with `T ∘L W† = 1`, where `r + t = 1` and `e` is an orthonormal basis. -/
theorem theorem_33 (e : HilbertBasis ι ℂ H) {f g : ι → H} {B₁ B₂ r t : ℝ}
    (hf : IsBesselFamily ℂ f B₁) (hg : IsBesselFamily ℂ g B₂) (hrt : r + t = 1) :
    IsBiframe ℂ f g ↔
      ∃ (Q W T : H →L[ℂ] H), IsPosBoundedBelow Q ∧ T ∘L W.adjoint = 1 ∧
        (∀ k : ι, f k = (Q ^ r) (W (e k))) ∧ (∀ k : ι, g k = (Q ^ t) (T (e k))) := by
  have he1 : (hilbertBasis_isBiframe e).biframeOp = 1 := biframeOp_hilbertBasis_eq_one e
  have h1_nonneg : (0 : H →L[ℂ] H) ≤ (1 : H →L[ℂ] H) :=
    ContinuousLinearMap.nonneg_iff_isPositive.mpr ContinuousLinearMap.isPositive_one
  have h1u_nonneg : (0 : H →L[ℂ] H) ≤ ((1 : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) := by simp
  have hrpow0 : ((hilbertBasis_isBiframe e).biframeOp ^ (-0 : ℝ)) = 1 := by
    rw [he1, neg_zero, CFC.rpow_zero _ h1_nonneg]
  have hrpow1 : ((hilbertBasis_isBiframe e).biframeOp ^ (-1 : ℝ)) = 1 := by
    rw [he1, show (1 : H →L[ℂ] H) ^ (-1 : ℝ) = ((1 : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) ^ (-1 : ℝ) from rfl,
      CFC.rpow_neg_one_eq_inv (1 : (H →L[ℂ] H)ˣ) h1u_nonneg]
    simp
  refine ⟨fun hfg ↦ ?_, fun ⟨Q, W, T, hQ, hTW, hf_eq, hg_eq⟩ ↦ ?_⟩
  · obtain ⟨U, hU⟩ := exists_clm_eq_of_isBesselFamily e hf
    obtain ⟨V, hV⟩ := exists_clm_eq_of_isBesselFamily e hg
    have hfU : (fun k ↦ U (e k)) = f := funext fun k ↦ (hU k).symm
    have hgV : (fun k ↦ V (e k)) = g := funext fun k ↦ (hV k).symm
    have hUV : IsBiframe ℂ (fun k ↦ U (e k)) (fun k ↦ V (e k)) := by rwa [hfU, hgV]
    obtain ⟨Q, W, T, hQ, hTW, hU_eq, hV_eq⟩ :=
      (theorem_29_i (hilbertBasis_isBiframe e) hrt (p := 0) (q := 1) (by norm_num)).mp hUV
    rw [hrpow0, ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id] at hU_eq
    rw [hrpow1, ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id] at hV_eq
    refine ⟨Q, W, T, hQ, hTW, fun k ↦ ?_, fun k ↦ ?_⟩
    · rw [hU k, hU_eq, ContinuousLinearMap.comp_apply]
    · rw [hV k, hV_eq, ContinuousLinearMap.comp_apply]
  · let U : H →L[ℂ] H := (Q ^ r) ∘L W
    let V : H →L[ℂ] H := (Q ^ t) ∘L T
    have hU_eq : U = (Q ^ r) ∘L W ∘L ((hilbertBasis_isBiframe e).biframeOp ^ (-0 : ℝ)) := by
      rw [hrpow0, ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id]
    have hV_eq : V = (Q ^ t) ∘L T ∘L ((hilbertBasis_isBiframe e).biframeOp ^ (-1 : ℝ)) := by
      rw [hrpow1, ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id]
    have hUV : IsBiframe ℂ (fun k ↦ U (e k)) (fun k ↦ V (e k)) :=
      (theorem_29_i (hilbertBasis_isBiframe e) hrt (p := 0) (q := 1) (by norm_num)).mpr
        ⟨Q, W, T, hQ, hTW, hU_eq, hV_eq⟩
    have hfU : (fun k ↦ U (e k)) = f := funext fun k ↦ (hf_eq k).symm
    have hgV : (fun k ↦ V (e k)) = g := funext fun k ↦ (hg_eq k).symm
    rwa [hfU, hgV] at hUV

/-- Characterization of Parseval biframes formed by two Bessel sequences on a complex Hilbert
space: `(f, g)` is a Parseval biframe iff `f_k = W e_k` and `g_k = T e_k` for some bounded
operators `T, W` with `T ∘L W† = 1`, where `e` is an orthonormal basis. -/
theorem corollary_5_2_iff (e : HilbertBasis ι ℂ H) {f g : ι → H} {B₁ B₂ : ℝ}
    (hf : IsBesselFamily ℂ f B₁) (hg : IsBesselFamily ℂ g B₂) :
    IsParsevalBiframe ℂ f g ↔
      ∃ (W T : H →L[ℂ] H), T ∘L W.adjoint = 1 ∧
        (∀ k : ι, f k = W (e k)) ∧ (∀ k : ι, g k = T (e k)) := by
  have he1 : (hilbertBasis_isBiframe e).biframeOp = 1 := biframeOp_hilbertBasis_eq_one e
  have h1_nonneg : (0 : H →L[ℂ] H) ≤ (1 : H →L[ℂ] H) :=
    ContinuousLinearMap.nonneg_iff_isPositive.mpr ContinuousLinearMap.isPositive_one
  have h1u_nonneg : (0 : H →L[ℂ] H) ≤ ((1 : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) := by simp
  have hrpow0 : ((hilbertBasis_isBiframe e).biframeOp ^ (-0 : ℝ)) = 1 := by
    rw [he1, neg_zero, CFC.rpow_zero _ h1_nonneg]
  have hrpow1 : ((hilbertBasis_isBiframe e).biframeOp ^ (-1 : ℝ)) = 1 := by
    rw [he1, show (1 : H →L[ℂ] H) ^ (-1 : ℝ) = ((1 : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) ^ (-1 : ℝ) from rfl,
      CFC.rpow_neg_one_eq_inv (1 : (H →L[ℂ] H)ˣ) h1u_nonneg]
    simp
  refine ⟨fun hP ↦ ?_, fun ⟨W, T, hTW, hf_eq, hg_eq⟩ ↦ ?_⟩
  · obtain ⟨U, hU⟩ := exists_clm_eq_of_isBesselFamily e hf
    obtain ⟨V, hV⟩ := exists_clm_eq_of_isBesselFamily e hg
    have hfU : (fun k ↦ U (e k)) = f := funext fun k ↦ (hU k).symm
    have hgV : (fun k ↦ V (e k)) = g := funext fun k ↦ (hV k).symm
    have hUV : IsParsevalBiframe ℂ (fun k ↦ U (e k)) (fun k ↦ V (e k)) := by rwa [hfU, hgV]
    obtain ⟨W, T, hTW, hU_eq, hV_eq⟩ :=
      (theorem_29_ii (hilbertBasis_isBiframe e) (p := 0) (q := 1) (by norm_num)).mp hUV
    rw [hrpow0, ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id] at hU_eq
    rw [hrpow1, ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id] at hV_eq
    refine ⟨W, T, hTW, fun k ↦ ?_, fun k ↦ ?_⟩
    · rw [hU k, hU_eq]
    · rw [hV k, hV_eq]
  · have hW_eq : W = W ∘L ((hilbertBasis_isBiframe e).biframeOp ^ (-0 : ℝ)) := by
      rw [hrpow0, ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id]
    have hT_eq : T = T ∘L ((hilbertBasis_isBiframe e).biframeOp ^ (-1 : ℝ)) := by
      rw [hrpow1, ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id]
    have hWT : IsParsevalBiframe ℂ (fun k ↦ W (e k)) (fun k ↦ T (e k)) :=
      (theorem_29_ii (hilbertBasis_isBiframe e) (p := 0) (q := 1) (by norm_num)).mpr
        ⟨W, T, hTW, hW_eq, hT_eq⟩
    have hfW : (fun k ↦ W (e k)) = f := funext fun k ↦ (hf_eq k).symm
    have hgT : (fun k ↦ T (e k)) = g := funext fun k ↦ (hg_eq k).symm
    rwa [hfW, hgT] at hWT

/-- Every Parseval biframe formed by two Bessel sequences is a dual frame pair. -/
theorem corollary_5_2_isDualFramePair {f g : ι → H} {B₁ B₂ : ℝ}
    (hf : IsBesselFamily ℂ f B₁) (hg : IsBesselFamily ℂ g B₂)
    (hP : IsParsevalBiframe ℂ f g) : IsDualFramePair ℂ f g := by
  obtain ⟨h, h1⟩ := isParsevalBiframe_iff_biframeOp_eq_one.mp hP
  have hsum : ∀ x : H, HasSum (fun k ↦ ⟪f k, x⟫_ℂ • g k) x := fun x ↦ by
    have hs := h.hasSum_biframeOp x
    rwa [h1, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply] at hs
  refine isDualFramePair_iff.mpr ⟨exists_isHilbertFrame_of_bessel_hasSum_id hf hg hsum,
    exists_isHilbertFrame_of_bessel_hasSum_id hg hf fun x ↦ ?_, hsum⟩
  have hs := h.symm.hasSum_biframeOp x
  rwa [h.biframeOp_symm_eq, h1, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply] at hs

end ComplexBesselCharacterization

/-! ### Characterizations for biframes containing a frame or a Riesz basis -/

section FrameAndRieszCharacterization

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Three-way characterization of sequences `g` forming a biframe with a given frame `f` on a
complex Hilbert space (`Theorem 5.3` / `\label{69}`). -/
theorem theorem_69_tfae {f g : ι → H} {A₁ B₁ : ℝ} (hf : IsHilbertFrame ℂ f A₁ B₁) :
    [ (∃ B₂ : ℝ, IsBesselFamily ℂ g B₂) ∧ IsBiframe ℂ f g,
      ∃ (Q : H →L[ℂ] H) (h : ι → H) (Bh : ℝ),
        IsPosBoundedBelow Q ∧ IsBesselFamily ℂ h Bh ∧
          ∀ k : ι, g k = Ring.inverse (hf.isBesselFamily.frameCLM ∘L Q) (f k) + h k -
            ∑' j : ι, ⟪f j, Ring.inverse hf.isBesselFamily.frameCLM (f k)⟫_ℂ • h j,
      (∃ A₂ B₂ : ℝ, IsHilbertFrame ℂ g A₂ B₂) ∧ IsBiframe ℂ f g
    ].TFAE := by
  let Sf : H →L[ℂ] H := hf.isBesselFamily.frameCLM
  have hSf_unit : IsUnit Sf := isUnit_frameCLM hf
  tfae_have 1 → 2 := by
    rintro ⟨⟨B₂, hg⟩, hfg⟩
    let Q : H →L[ℂ] H := Ring.inverse hfg.biframeOp
    have hQ : IsPosBoundedBelow Q := isPosBoundedBelow_ringInverse hfg.isPosBoundedBelow_biframeOp
    have hQ_unit : IsUnit Q := (isPosBoundedBelow_iff_isStrictlyPositive.mp hQ).isUnit
    have hQ_inv : Ring.inverse Q = hfg.biframeOp :=
      ringInverse_ringInverse hfg.isUnit_biframeOp
    refine ⟨Q, g, B₂, hQ, hg, fun k ↦ ?_⟩
    have hcomp : Ring.inverse (Sf ∘L Q) (f k) =
        hfg.biframeOp (Ring.inverse Sf (f k)) := by
      rw [ringInverse_comp hSf_unit hQ_unit, hQ_inv, ContinuousLinearMap.comp_apply]
    have htsum : (∑' j : ι, ⟪f j, Ring.inverse Sf (f k)⟫_ℂ • g j) =
        hfg.biframeOp (Ring.inverse Sf (f k)) :=
      (hfg.hasSum_biframeOp (Ring.inverse Sf (f k))).tsum_eq
    rw [hcomp, htsum, add_sub_cancel_left]
  tfae_have 2 → 3 := by
    rintro ⟨Q, h, Bh, hQ, hh, hg_eq⟩
    have hQ_sp : IsStrictlyPositive Q := isPosBoundedBelow_iff_isStrictlyPositive.mp hQ
    have hQ_unit : IsUnit Q := hQ_sp.isUnit
    have hQinv : IsPosBoundedBelow (Ring.inverse Q) := isPosBoundedBelow_ringInverse hQ
    let L : H →L[ℂ] H := hh.synthesisCLM ∘L hf.isBesselFamily.analysisCLM
    have hL_apply : ∀ y : H, L y = ∑' j : ι, ⟪f j, y⟫_ℂ • h j := fun y ↦ by
      have hs := (hh.hasSum_synthesisCLM (hf.isBesselFamily.analysisCLM y)).congr_fun fun j ↦ by
        rw [hf.isBesselFamily.analysisCLM_apply]
      exact hs.tsum_eq.symm
    have hsum_fg : ∀ x : H, HasSum (fun k ↦ ⟪f k, x⟫_ℂ • g k) (Ring.inverse Q x) := by
      intro x
      have hs1 : HasSum (fun k ↦ ⟪f k, x⟫_ℂ • Ring.inverse (Sf ∘L Q) (f k))
          (Ring.inverse Q x) := by
        have hbase := (Ring.inverse (Sf ∘L Q)).hasSum (hasSum_frameCLM hf.isBesselFamily x)
        have hval : (Ring.inverse (Sf ∘L Q)) (Sf x) = Ring.inverse Q x := by
          rw [ringInverse_comp hSf_unit hQ_unit, ContinuousLinearMap.comp_apply,
            ringInverse_apply_self hSf_unit]
        rw [hval] at hbase
        refine hbase.congr_fun fun k ↦ ?_
        rw [map_smul]
      have hs2 : HasSum (fun k ↦ ⟪f k, x⟫_ℂ • h k) (L x) :=
        (hh.hasSum_synthesisCLM (hf.isBesselFamily.analysisCLM x)).congr_fun fun k ↦ by
          rw [hf.isBesselFamily.analysisCLM_apply]
      have hs3 : HasSum (fun k ↦ ⟪f k, x⟫_ℂ • ∑' j : ι, ⟪f j, Ring.inverse Sf (f k)⟫_ℂ • h j)
          (L x) := by
        have hbase := (L ∘L Ring.inverse Sf).hasSum (hasSum_frameCLM hf.isBesselFamily x)
        have hval : (L ∘L Ring.inverse Sf) (Sf x) = L x := by
          rw [ContinuousLinearMap.comp_apply, ringInverse_apply_self hSf_unit]
        rw [hval] at hbase
        refine hbase.congr_fun fun k ↦ ?_
        rw [ContinuousLinearMap.comp_apply, map_smul, map_smul, hL_apply]
      have hcomb := (hs1.add hs2).sub hs3
      rw [add_sub_cancel_right] at hcomb
      refine hcomb.congr_fun fun k ↦ ?_
      rw [hg_eq k, smul_sub, smul_add]
    have hfg : IsBiframe ℂ f g := theorem_32.mpr ⟨Ring.inverse Q, hQinv, hsum_fg⟩
    let M : H →L[ℂ] H := Ring.inverse (Sf ∘L Q) - L ∘L Ring.inverse Sf
    have hg_split : g = fun k ↦ M (f k) + h k := funext fun k ↦ by
      rw [hg_eq k, ← hL_apply]
      simp only [M, sub_apply, ContinuousLinearMap.comp_apply]
      abel
    have hg_bessel : IsBesselFamily ℂ g (2 * (B₁ * ‖M.adjoint‖ ^ 2 + Bh)) := by
      rw [hg_split]
      exact isBesselFamily_add (isBesselFamily_comp_clm hf.isBesselFamily M) hh
    let u : ι → H := fun k ↦ Q (f k)
    have hu_bessel : IsBesselFamily ℂ u (B₁ * ‖Q.adjoint‖ ^ 2) :=
      isBesselFamily_comp_clm hf.isBesselFamily Q
    have hQ_adj : Q.adjoint = Q := hQ.isPositive.isSelfAdjoint.adjoint_eq
    have hsum_ug : ∀ x : H, HasSum (fun k ↦ ⟪u k, x⟫_ℂ • g k) x := fun x ↦ by
      have hs := hsum_fg (Q x)
      rw [ringInverse_apply_self hQ_unit] at hs
      refine hs.congr_fun fun k ↦ ?_
      dsimp only [u]
      rw [← ContinuousLinearMap.adjoint_inner_right, hQ_adj]
    obtain ⟨A₂, B₂, hg_frame⟩ :=
      exists_isHilbertFrame_of_bessel_hasSum_id hg_bessel hu_bessel fun x ↦ by
      let D : ℝ := B₁ * ‖Q.adjoint‖ ^ 2 + 1
      have hD : 0 < D := by linarith [hu_bessel.nonneg]
      have hu' : IsBesselFamily ℂ u D := hu_bessel.mono (by linarith)
      have hs_syn : HasSum (fun k ↦ ⟪g k, x⟫_ℂ • u k)
          (hu'.synthesisCLM (hg_bessel.analysisCLM x)) :=
        (hu'.hasSum_synthesisCLM (hg_bessel.analysisCLM x)).congr_fun fun k ↦ by
          rw [hg_bessel.analysisCLM_apply]
      suffices heq : hu'.synthesisCLM (hg_bessel.analysisCLM x) = x by rwa [heq] at hs_syn
      refine ext_inner_right ℂ fun y ↦ ?_
      rw [hu'.inner_synthesisCLM_left]
      have hinner_lp : HasSum (fun k ↦ ⟪(hg_bessel.analysisCLM x : ι → ℂ) k,
          (hu'.analysisCLM y : ι → ℂ) k⟫_ℂ) ⟪hg_bessel.analysisCLM x, hu'.analysisCLM y⟫_ℂ :=
        lp.hasSum_inner _ _
      have hy : HasSum (fun k ↦ ⟪u k, y⟫_ℂ • g k) y := hsum_ug y
      have hy_inner : HasSum (fun k ↦ ⟪x, ⟪u k, y⟫_ℂ • g k⟫_ℂ) ⟪x, y⟫_ℂ :=
        (innerSL ℂ x).hasSum hy
      have hterm_eq : ∀ k : ι,
          ⟪(hg_bessel.analysisCLM x : ι → ℂ) k, (hu'.analysisCLM y : ι → ℂ) k⟫_ℂ =
            ⟪x, ⟪u k, y⟫_ℂ • g k⟫_ℂ := fun k ↦ by
        rw [hg_bessel.analysisCLM_apply, hu'.analysisCLM_apply, inner_smul_right,
          RCLike.inner_apply, inner_conj_symm, mul_comm]
      exact (hinner_lp.congr_fun fun k ↦ (hterm_eq k).symm).unique hy_inner
    exact ⟨⟨A₂, B₂, hg_frame⟩, hfg⟩
  tfae_have 3 → 1 := fun ⟨⟨_, B₂, hg⟩, hfg⟩ ↦ ⟨⟨B₂, hg.isBesselFamily⟩, hfg⟩
  tfae_finish

/-- Equivalence `(i) ↔ (ii)` of `Theorem 5.3`. -/
theorem theorem_69_i_iff_ii {f g : ι → H} {A₁ B₁ : ℝ} (hf : IsHilbertFrame ℂ f A₁ B₁) :
    ((∃ B₂ : ℝ, IsBesselFamily ℂ g B₂) ∧ IsBiframe ℂ f g) ↔
      ∃ (Q : H →L[ℂ] H) (h : ι → H) (Bh : ℝ),
        IsPosBoundedBelow Q ∧ IsBesselFamily ℂ h Bh ∧
          ∀ k : ι, g k = Ring.inverse (hf.isBesselFamily.frameCLM ∘L Q) (f k) + h k -
            ∑' j : ι, ⟪f j, Ring.inverse hf.isBesselFamily.frameCLM (f k)⟫_ℂ • h j :=
  (theorem_69_tfae hf).out 1 2

/-- Equivalence `(ii) ↔ (iii)` of `Theorem 5.3`. -/
theorem theorem_69_ii_iff_iii {f g : ι → H} {A₁ B₁ : ℝ} (hf : IsHilbertFrame ℂ f A₁ B₁) :
    (∃ (Q : H →L[ℂ] H) (h : ι → H) (Bh : ℝ),
      IsPosBoundedBelow Q ∧ IsBesselFamily ℂ h Bh ∧
        ∀ k : ι, g k = Ring.inverse (hf.isBesselFamily.frameCLM ∘L Q) (f k) + h k -
          ∑' j : ι, ⟪f j, Ring.inverse hf.isBesselFamily.frameCLM (f k)⟫_ℂ • h j) ↔
      ((∃ A₂ B₂ : ℝ, IsHilbertFrame ℂ g A₂ B₂) ∧ IsBiframe ℂ f g) :=
  (theorem_69_tfae hf).out 2 3

/-- Characterization of sequences `g` forming a biframe with a given Riesz basis `f` on a complex
Hilbert space (`Theorem 5.4`): `(f, g)` is a biframe iff `g_k = (S_f ∘L Q)⁻¹ f_k` for some
`Q ∈ B^+_{b.b.}(H)`. -/
theorem theorem_5_4_iff {f g : ι → H} {A₁ B₁ : ℝ} (hf : IsRieszBasis ℂ f A₁ B₁) :
    IsBiframe ℂ f g ↔
      ∃ Q : H →L[ℂ] H, IsPosBoundedBelow Q ∧
        ∀ k : ι, g k = Ring.inverse (hf.isHilbertFrame.isBesselFamily.frameCLM ∘L Q) (f k) := by
  classical
  let Sf : H →L[ℂ] H := hf.isHilbertFrame.isBesselFamily.frameCLM
  have hSf_unit : IsUnit Sf := isUnit_frameCLM hf.isHilbertFrame
  refine ⟨fun hfg ↦ ?_, fun ⟨Q, hQ, hg_eq⟩ ↦ ?_⟩
  · let Q : H →L[ℂ] H := Ring.inverse hfg.biframeOp
    have hQ : IsPosBoundedBelow Q := isPosBoundedBelow_ringInverse hfg.isPosBoundedBelow_biframeOp
    have hQ_unit : IsUnit Q := (isPosBoundedBelow_iff_isStrictlyPositive.mp hQ).isUnit
    have hQ_inv : Ring.inverse Q = hfg.biframeOp :=
      ringInverse_ringInverse hfg.isUnit_biframeOp
    obtain ⟨e, V, hfe⟩ := exists_hilbertBasis_continuousLinearEquiv_of_isRieszBasis hf
    let Vclm : H →L[ℂ] H := (V : H →L[ℂ] H)
    let VinvAdj : H →L[ℂ] H := (V.symm : H →L[ℂ] H).adjoint
    have hSf_eq : Sf = Vclm ∘L Vclm.adjoint := by
      ext x
      have hs1 := hasSum_frameCLM hf.isHilbertFrame.isBesselFamily x
      have hs2 := Vclm.hasSum (e.hasSum_repr (Vclm.adjoint x))
      have hterm : ∀ i : ι,
          Vclm ((e.repr (Vclm.adjoint x) i) • e i) = ⟪f i, x⟫_ℂ • f i := fun i ↦ by
        rw [HilbertBasis.repr_apply_apply, map_smul, ContinuousLinearMap.adjoint_inner_right, hfe i]
        rfl
      exact (hs1.congr_fun hterm).unique hs2
    have hSf_inv_fk : ∀ k : ι, Ring.inverse Sf (f k) = VinvAdj (e k) := fun k ↦ by
      have hadj_id : Vclm.adjoint (VinvAdj (e k)) = e k := by
        have hcomp : ((V.symm : H →L[ℂ] H) ∘L Vclm).adjoint = (1 : H →L[ℂ] H) := by
          have h1 : (V.symm : H →L[ℂ] H) ∘L Vclm = 1 := by
            ext z; exact V.symm_apply_apply z
          rw [h1, ContinuousLinearMap.one_def, ContinuousLinearMap.adjoint_id]
        rw [ContinuousLinearMap.adjoint_comp] at hcomp
        exact DFunLike.congr_fun hcomp (e k)
      have hSf_val : Sf (VinvAdj (e k)) = f k := by
        rw [hSf_eq, ContinuousLinearMap.comp_apply, hadj_id, hfe k]
        rfl
      rw [← hSf_val, ringInverse_apply_self hSf_unit]
    refine ⟨Q, hQ, fun k ↦ ?_⟩
    rw [ringInverse_comp hSf_unit hQ_unit, hQ_inv, ContinuousLinearMap.comp_apply, hSf_inv_fk k]
    have hs := hfg.hasSum_biframeOp (VinvAdj (e k))
    have hcoeff : ∀ i : ι, ⟪f i, VinvAdj (e k)⟫_ℂ • g i = if i = k then g k else 0 := fun i ↦ by
      rw [ContinuousLinearMap.adjoint_inner_right, hfe i]
      change ⟪V.symm (V (e i)), e k⟫_ℂ • g i = _
      rw [V.symm_apply_apply]
      by_cases hik : i = k
      · subst hik
        simp [e.orthonormal.1 i]
      · rw [e.orthonormal.2 hik, zero_smul, ite_eq_right_iff.mpr fun h ↦ (hik h).elim]
    exact (hasSum_ite_eq k (g k)).unique (hs.congr_fun fun i ↦ (hcoeff i).symm)
  · have h0 : IsBesselFamily ℂ (fun _ : ι ↦ (0 : H)) 0 :=
      isBesselFamily_iff.mpr ⟨le_rfl, fun x ↦ by simp⟩
    have hii : ∃ (Q : H →L[ℂ] H) (h : ι → H) (Bh : ℝ),
        IsPosBoundedBelow Q ∧ IsBesselFamily ℂ h Bh ∧
          ∀ k : ι, g k = Ring.inverse (hf.isHilbertFrame.isBesselFamily.frameCLM ∘L Q) (f k) +
            h k - ∑' j : ι,
              ⟪f j, Ring.inverse hf.isHilbertFrame.isBesselFamily.frameCLM (f k)⟫_ℂ • h j := by
      refine ⟨Q, fun _ ↦ 0, 0, hQ, h0, fun k ↦ ?_⟩
      simp [hg_eq k]
    exact ((theorem_69_ii_iff_iii hf.isHilbertFrame).mp hii).2

/-- If `f` is a Riesz basis and `(f, g)` is a biframe, then `g` is also a Riesz basis. -/
theorem theorem_5_4_isRieszBasis {f g : ι → H} {A₁ B₁ : ℝ} (hf : IsRieszBasis ℂ f A₁ B₁)
    (hfg : IsBiframe ℂ f g) : ∃ A₂ B₂ : ℝ, IsRieszBasis ℂ g A₂ B₂ :=
  (theorem_39 hfg).mp ⟨A₁, B₁, hf⟩

end FrameAndRieszCharacterization

end Papers.arxiv_2405_16990
