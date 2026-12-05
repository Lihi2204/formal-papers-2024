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

public import Papers.arxiv_2405_16990.Defs

import Mathlib.Analysis.InnerProductSpace.Positive
import TauCeti.Analysis.InnerProductSpace.Adjoint
import TauCeti.Analysis.InnerProductSpace.Coercive

/-!
# The Biframe Operator, Reconstruction Formulas, and Operator Characterizations

Formalization of Section 4 of `arXiv:2405.16990`: the biframe operator `S_{F,G}`, its boundedness,
quadratic-form bounds, positivity, invertibility, and adjoint symmetry, the pair-frame embedding,
the biframe reconstruction formulas, the `GL^+(H)` / `B^+_{b.b.}(H)` operator characterization on
complex Hilbert spaces, Riesz-basis interdependence across biframe pairs, and operator
transformations preserving biframes and Parseval biframes.

## Main declarations

- Biframe operator (`Papers.arxiv_2405_16990`): `IsBiframe.biframeOp`,
  `IsBiframe.hasSum_biframeOp`, `IsBiframe.biframeOp_apply`, `biframeOp_eq_of_forall_hasSum`.
- Operator properties & reconstruction: `IsBiframeWithBounds.re_inner_biframeOp_bounds`,
  `IsBiframe.isPositive_biframeOp`, `IsBiframe.isUnit_biframeOp`,
  `IsBiframe.adjoint_biframeOp`, `theorem_31_ii`, `corollary_44`, `theorem_43_left`,
  `theorem_43_right`, `theorem_43_complex`.
- Characterization & preservation: `theorem_32`, `theorem_32_biframeSumCLM`, `theorem_39`,
  `theorem_29_i`, `theorem_29_ii`, `theorem_29_parseval`, `corollary_46_i`, `corollary_46_ii`,
  `corollary_46_hilbertBasis`.

## Source correspondence

From `main.tex` (`arXiv:2405.16990`):

- Section 4 (`main.tex:255-354`):
  `IsBiframe.biframeOp`, `IsBiframeWithBounds.re_inner_biframeOp_bounds`,
  `IsBiframe.isPositive_biframeOp`, `IsBiframe.isUnit_biframeOp`, `IsBiframe.adjoint_biframeOp`,
  `theorem_31_ii`, `corollary_44`, `theorem_43_left`, `theorem_43_right`, `theorem_43_complex`.
- Section 4 (`main.tex:395-519`):
  `theorem_32`, `theorem_32_biframeSumCLM`, `theorem_39`, `theorem_29_i`, `theorem_29_ii`,
  `theorem_29_parseval`, `corollary_46_i`, `corollary_46_ii`, `corollary_46_hilbertBasis`.

## Formalization Notes

None in this module; series convergence of `S_{F,G}(x)` uses unconditional convergence (`HasSum`),
avoiding conditional-reordering failures documented in `README.md#formalization-notes`.
-/

public section

open Filter Set Topology ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate

namespace Papers.arxiv_2405_16990

/-! ### Definition and fundamental properties of the biframe operator -/

section BiframeOpGeneral

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H]

/-- Unconditional vector summability of `i ↦ ⟪f i, x⟫_𝕜 • g i` for any biframe `(f, g)`. -/
theorem IsBiframe.summable_vec {f g : ι → H} (h : IsBiframe 𝕜 f g) (x : H) :
    Summable (fun i ↦ ⟪f i, x⟫_𝕜 • g i) :=
  let ⟨_, _, hAB⟩ := isBiframe_iff.mp h; biframe_summable_vec hAB x

/-- The biframe operator `S_{F,G} : H →L[𝕜] H` defined by `S_{F,G}(x) = ∑' i, ⟪f i, x⟫_𝕜 • g i`
for a biframe `(f, g)`. -/
noncomputable def IsBiframe.biframeOp {f g : ι → H} (h : IsBiframe 𝕜 f g) : H →L[𝕜] H :=
  biframeSumCLM h.summable_vec

/-- Unconditional series convergence `HasSum (fun i ↦ ⟪f i, x⟫_𝕜 • g i) (h.biframeOp x)`. -/
theorem IsBiframe.hasSum_biframeOp {f g : ι → H} (h : IsBiframe 𝕜 f g) (x : H) :
    HasSum (fun i ↦ ⟪f i, x⟫_𝕜 • g i) (h.biframeOp x) :=
  hasSum_biframeSumCLM h.summable_vec x

/-- Pointwise evaluation of the biframe operator. -/
@[simp, grind =]
theorem IsBiframe.biframeOp_apply {f g : ι → H} (h : IsBiframe 𝕜 f g) (x : H) :
    h.biframeOp x = ∑' i, ⟪f i, x⟫_𝕜 • g i :=
  biframeSumCLM_apply h.summable_vec x

/-- Uniqueness of the biframe operator: any bounded operator representing `x ↦ ∑' i, ⟪f i, x⟫ • g i`
equals `h.biframeOp`. -/
theorem biframeOp_eq_of_forall_hasSum {f g : ι → H} (h : IsBiframe 𝕜 f g) {S : H →L[𝕜] H}
    (hS : ∀ x : H, HasSum (fun i ↦ ⟪f i, x⟫_𝕜 • g i) (S x)) : h.biframeOp = S := by
  ext x
  exact (h.hasSum_biframeOp x).unique (hS x)

/-- Quadratic-form identity and frame-like bounds `A * ‖x‖ ^ 2 ≤ re ⟪S_{F,G} x, x⟫ ≤ B * ‖x‖ ^ 2`
for an `(A, B)`-biframe `(f, g)`. -/
theorem IsBiframeWithBounds.re_inner_biframeOp_bounds {f g : ι → H} {A B : ℝ}
    (h : IsBiframeWithBounds 𝕜 f g A B) (x : H) :
    ⟪h.isBiframe.biframeOp x, x⟫_𝕜 = ((RCLike.re ⟪h.isBiframe.biframeOp x, x⟫_𝕜 : ℝ) : 𝕜) ∧
      A * ‖x‖ ^ 2 ≤ RCLike.re ⟪h.isBiframe.biframeOp x, x⟫_𝕜 ∧
      RCLike.re ⟪h.isBiframe.biframeOp x, x⟫_𝕜 ≤ B * ‖x‖ ^ 2 := by
  have h1 : HasSum (fun i ↦ ⟪f i, x⟫_𝕜 * ⟪x, g i⟫_𝕜) (⟪x, h.isBiframe.biframeOp x⟫_𝕜) := by
    have hs := (innerSL 𝕜 x).hasSum (h.isBiframe.hasSum_biframeOp x)
    simpa only [innerSL_apply_apply, inner_smul_right] using hs
  obtain ⟨h2, hlo, hhi⟩ := h.hasSum_real x
  have heq_right : ⟪x, h.isBiframe.biframeOp x⟫_𝕜 =
      ((∑' i, RCLike.re (⟪f i, x⟫_𝕜 * ⟪x, g i⟫_𝕜) : ℝ) : 𝕜) := h1.unique h2
  have heq : ⟪h.isBiframe.biframeOp x, x⟫_𝕜 =
      ((∑' i, RCLike.re (⟪f i, x⟫_𝕜 * ⟪x, g i⟫_𝕜) : ℝ) : 𝕜) := by
    rw [← inner_conj_symm, heq_right, RCLike.conj_ofReal]
  have hre : RCLike.re ⟪h.isBiframe.biframeOp x, x⟫_𝕜 =
      ∑' i, RCLike.re (⟪f i, x⟫_𝕜 * ⟪x, g i⟫_𝕜) := by
    rw [heq, RCLike.ofReal_re]
  rw [hre]
  exact ⟨heq, hlo, hhi⟩

/-- Nonnegativity of `RCLike.re ⟪S_{F,G} x, x⟫_𝕜` for any biframe `(f, g)`. -/
theorem IsBiframe.nonneg_re_inner_biframeOp {f g : ι → H} (h : IsBiframe 𝕜 f g) (x : H) :
    0 ≤ RCLike.re ⟪h.biframeOp x, x⟫_𝕜 := by
  obtain ⟨A, B, hAB⟩ := isBiframe_iff.mp h
  have hpos : 0 ≤ A * ‖x‖ ^ 2 := mul_nonneg hAB.lower_pos.le (sq_nonneg _)
  exact hpos.trans (hAB.re_inner_biframeOp_bounds x).2.1

/-- Invertibility of the biframe operator `S_{F,G}` on any complete Hilbert space
over `RCLike 𝕜`. -/
theorem IsBiframe.isUnit_biframeOp {f g : ι → H} (h : IsBiframe 𝕜 f g) :
    IsUnit h.biframeOp := by
  obtain ⟨A, B, hAB⟩ := isBiframe_iff.mp h
  exact ContinuousLinearMap.isUnit_of_coercive h.biframeOp hAB.lower_pos fun x ↦
    (hAB.re_inner_biframeOp_bounds x).2.1

/-- Adjoint identity `(S_{F,G})† = S_{G,F}` for any biframe `(f, g)`. -/
theorem IsBiframe.adjoint_biframeOp {f g : ι → H} (h : IsBiframe 𝕜 f g) :
    (h.biframeOp).adjoint = h.symm.biframeOp := by
  ext y
  refine ext_inner_right 𝕜 fun x ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  have h1 : HasSum (fun i ↦ ⟪f i, x⟫_𝕜 * ⟪y, g i⟫_𝕜) (⟪y, h.biframeOp x⟫_𝕜) := by
    have hs := (innerSL 𝕜 y).hasSum (h.hasSum_biframeOp x)
    simpa only [innerSL_apply_apply, inner_smul_right] using hs
  have h2 : HasSum (fun i ↦ ⟪f i, x⟫_𝕜 * ⟪y, g i⟫_𝕜) (⟪h.symm.biframeOp y, x⟫_𝕜) := by
    have hs := (innerSL 𝕜 x).hasSum (h.symm.hasSum_biframeOp y)
    have hc := (RCLike.conjCLE (K := 𝕜)).toContinuousLinearMap.hasSum hs
    simp only [ContinuousLinearEquiv.coe_coe, RCLike.conjCLE_apply, innerSL_apply_apply,
      inner_smul_right, map_mul, inner_conj_symm] at hc
    simpa only [mul_comm] using hc
  exact h1.unique h2

omit [CompleteSpace H] in
/-- Symmetry of the biframe property: `(f, g)` is a biframe iff `(g, f)` is a biframe. -/
theorem theorem_31_ii {f g : ι → H} : IsBiframe 𝕜 f g ↔ IsBiframe 𝕜 g f :=
  isBiframe_symm_iff

/-- Every biframe `(f, g)` is a pair frame. -/
theorem corollary_44 {f g : ι → H} (h : IsBiframe 𝕜 f g) : IsPairFrame 𝕜 f g :=
  isPairFrame_iff.mpr ⟨h.biframeOp, h.isUnit_biframeOp, h.hasSum_biframeOp⟩

/-- First biframe reconstruction formula: `x = ∑' k, ⟪S_{G,F}⁻¹ f_k, x⟫_𝕜 • g_k`. -/
theorem theorem_43_left {f g : ι → H} (h : IsBiframe 𝕜 f g) (x : H) :
    HasSum (fun k ↦ ⟪Ring.inverse h.symm.biframeOp (f k), x⟫_𝕜 • g k) x := by
  set Sfg := h.biframeOp
  set Sgf := h.symm.biframeOp
  have hSfg_unit : IsUnit Sfg := h.isUnit_biframeOp
  have hSgf_unit : IsUnit Sgf := h.symm.isUnit_biframeOp
  have hadj_inv : (Ring.inverse Sfg).adjoint = Ring.inverse Sgf := by
    have hadj_u : (Sfg).adjoint = Sgf := h.adjoint_biframeOp
    have hmul : Sgf * (Ring.inverse Sfg).adjoint = 1 := by
      have h1 := congrArg ContinuousLinearMap.adjoint (Ring.inverse_mul_cancel Sfg hSfg_unit)
      rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.adjoint_comp, hadj_u,
        ContinuousLinearMap.one_def, ContinuousLinearMap.adjoint_id,
        ← ContinuousLinearMap.mul_def] at h1
      exact h1
    calc (Ring.inverse Sfg).adjoint
        = (Ring.inverse Sgf * Sgf) * (Ring.inverse Sfg).adjoint := by
            rw [Ring.inverse_mul_cancel Sgf hSgf_unit, one_mul]
      _ = Ring.inverse Sgf * (Sgf * (Ring.inverse Sfg).adjoint) := mul_assoc _ _ _
      _ = Ring.inverse Sgf := by rw [hmul, mul_one]
  have hrecon : Sfg (Ring.inverse Sfg x) = x := by
    have hmul := Ring.mul_inverse_cancel Sfg hSfg_unit
    exact DFunLike.congr_fun hmul x
  have hs := h.hasSum_biframeOp (Ring.inverse Sfg x)
  rw [hrecon] at hs
  refine hs.congr_fun fun k ↦ ?_
  rw [← ContinuousLinearMap.adjoint_inner_left, hadj_inv]

/-- Second biframe reconstruction formula: `x = ∑' k, ⟪f_k, x⟫_𝕜 • S_{F,G}⁻¹ g_k`. -/
theorem theorem_43_right {f g : ι → H} (h : IsBiframe 𝕜 f g) (x : H) :
    HasSum (fun k ↦ ⟪f k, x⟫_𝕜 • Ring.inverse h.biframeOp (g k)) x := by
  set Sfg := h.biframeOp
  have hrecon : Ring.inverse Sfg (Sfg x) = x := by
    have hmul := Ring.inverse_mul_cancel Sfg h.isUnit_biframeOp
    exact DFunLike.congr_fun hmul x
  have hs := (Ring.inverse Sfg).hasSum (h.hasSum_biframeOp x)
  rw [hrecon] at hs
  refine hs.congr_fun fun k ↦ ?_
  rw [map_smul]

/-- Riesz-basis interdependence across biframe pairs: if `(f, g)` is a biframe, then `f` is a
Riesz basis if and only if `g` is a Riesz basis. -/
theorem theorem_39 {f g : ι → H} (h : IsBiframe 𝕜 f g) :
    (∃ A B : ℝ, IsRieszBasis 𝕜 f A B) ↔ (∃ A' B' : ℝ, IsRieszBasis 𝕜 g A' B') := by
  classical
  suffices hdir : ∀ {u v : ι → H}, IsBiframe 𝕜 u v →
      (∃ A B : ℝ, IsRieszBasis 𝕜 u A B) → (∃ A' B' : ℝ, IsRieszBasis 𝕜 v A' B') from
    ⟨hdir h, hdir h.symm⟩
  intro u v huv ⟨A, B, hu⟩
  obtain ⟨e, V, hue⟩ := exists_hilbertBasis_continuousLinearEquiv_of_isRieszBasis hu
  let U : H →L[𝕜] H := huv.biframeOp ∘L (V.symm : H →L[𝕜] H).adjoint
  have hU_unit : IsUnit U := by
    refine huv.isUnit_biframeOp.mul ?_
    exact ContinuousLinearMap.isUnit_iff_bijective.mpr V.symm.adjoint_bijective
  have hge : ∀ k : ι, v k = U (e k) := fun k ↦ by
    have hs := huv.hasSum_biframeOp ((V.symm : H →L[𝕜] H).adjoint (e k))
    have hcoeff : ∀ i : ι, ⟪u i, (V.symm : H →L[𝕜] H).adjoint (e k)⟫_𝕜 • v i =
        if i = k then v k else 0 := fun i ↦ by
      rw [ContinuousLinearMap.adjoint_inner_right, hue i]
      change ⟪V.symm (V (e i)), e k⟫_𝕜 • v i = _
      rw [V.symm_apply_apply]
      by_cases hik : i = k
      · subst hik
        simp [inner_self_eq_norm_sq_to_K, e.orthonormal.1 i]
      · rw [e.orthonormal.2 hik, zero_smul, ite_eq_right_iff.mpr fun h ↦ (hik h).elim]
    have hs' : HasSum (fun i : ι ↦ if i = k then v k else 0)
        (huv.biframeOp ((V.symm : H →L[𝕜] H).adjoint (e k))) :=
      hs.congr_fun fun i ↦ (hcoeff i).symm
    have hsingle : HasSum (fun i : ι ↦ if i = k then v k else 0) (v k) :=
      hasSum_ite_eq k (v k)
    exact (hsingle.unique hs').trans rfl
  obtain ⟨uUnit, huUnit⟩ := hU_unit
  let Uinv : H →L[𝕜] H := ((uUnit⁻¹ : (H →L[𝕜] H)ˣ) : H →L[𝕜] H)
  have hU_Uinv : ∀ x : H, U (Uinv x) = x := fun x ↦ by
    have hm : U * Uinv = 1 := huUnit ▸ uUnit.mul_inv
    exact DFunLike.congr_fun hm x
  have hUinv_U : ∀ x : H, Uinv (U x) = x := fun x ↦ by
    have hm : Uinv * U = 1 := huUnit ▸ uUnit.inv_mul
    exact DFunLike.congr_fun hm x
  set M₁ : ℝ := ‖Uinv‖ + 1
  set M₂ : ℝ := ‖U‖ + 1
  have hM₁ : 0 < M₁ := by positivity
  have hM₂ : 0 < M₂ := by positivity
  refine ⟨M₁⁻¹ ^ 2, M₂ ^ 2, isRieszBasis_iff.mpr ⟨?_, ?_⟩⟩
  · refine isRieszSequence_iff_finset.mpr ⟨by positivity, ?_, fun s c ↦ ?_⟩
    · have hM1_ge : 1 ≤ M₁ := le_add_of_nonneg_left (norm_nonneg _)
      have hM2_ge : 1 ≤ M₂ := le_add_of_nonneg_left (norm_nonneg _)
      have hinv_le : M₁⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hM1_ge
      have hle12 : M₁⁻¹ ≤ M₂ := hinv_le.trans hM2_ge
      nlinarith [sq_nonneg (M₂ - M₁⁻¹), inv_nonneg.mpr hM₁.le]
    · have he_orth : ∑ i ∈ s, ‖c i‖ ^ 2 = ‖∑ i ∈ s, c i • e i‖ ^ 2 := by
        have hseq := (isRieszSequence_iff_finset.mp e.orthonormal.isRieszSequence).2.2 s c
        linarith
      have hsum_eq : (∑ i ∈ s, c i • v i) = U (∑ i ∈ s, c i • e i) := by
        simp_rw [hge, ← map_smul, ← map_sum]
      rw [he_orth, hsum_eq]
      set z : H := ∑ i ∈ s, c i • e i
      refine ⟨?_, ?_⟩
      · have hnorm_z : M₁⁻¹ * ‖z‖ ≤ ‖U z‖ := by
          refine (inv_mul_le_iff₀ hM₁).mpr ?_
          calc ‖z‖ = ‖Uinv (U z)‖ := by rw [hUinv_U]
            _ ≤ ‖Uinv‖ * ‖U z‖ := Uinv.le_opNorm _
            _ ≤ M₁ * ‖U z‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        calc M₁⁻¹ ^ 2 * ‖z‖ ^ 2 = (M₁⁻¹ * ‖z‖) ^ 2 := by ring
          _ ≤ ‖U z‖ ^ 2 := pow_le_pow_left₀ (by positivity) hnorm_z 2
      · have hnorm_Uz : ‖U z‖ ≤ M₂ * ‖z‖ :=
          (U.le_opNorm z).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
        calc ‖U z‖ ^ 2 ≤ (M₂ * ‖z‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm_Uz 2
          _ = M₂ ^ 2 * ‖z‖ ^ 2 := by ring
  · have hdenseE : Dense (Submodule.span 𝕜 (Set.range e) : Set H) :=
      (isRieszBasis_iff.mp e.isRieszBasis).2
    rw [Metric.dense_iff] at hdenseE ⊢
    intro y ε hε
    obtain ⟨w, hdist, hw⟩ := hdenseE (Uinv y) (ε / M₂) (div_pos hε hM₂)
    refine ⟨U w, ?_, ?_⟩
    · rw [Metric.mem_ball] at hdist ⊢
      rw [dist_eq_norm, show U w - y = U (w - Uinv y) from by rw [map_sub, hU_Uinv]]
      calc ‖U (w - Uinv y)‖ ≤ ‖U‖ * ‖w - Uinv y‖ := U.le_opNorm _
        _ ≤ M₂ * ‖w - Uinv y‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        _ < M₂ * (ε / M₂) := mul_lt_mul_of_pos_left (by simpa [dist_eq_norm] using hdist) hM₂
        _ = ε := mul_div_cancel₀ _ hM₂.ne'
    · refine Submodule.span_induction (fun u ⟨i, hi⟩ ↦ ?_) (by simp)
        (fun a b _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
        (fun c a _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ c ha) hw
      subst hi
      rw [← hge i]
      exact Submodule.subset_span ⟨i, rfl⟩

end BiframeOpGeneral

/-! ### Complex Hilbert space operator characterizations and biframe-preserving maps -/

section ComplexBiframeOperator

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- On a complex Hilbert space, the biframe operator `S_{F,G}` is positive (`IsPositive`) and hence
self-adjoint. -/
theorem IsBiframe.isPositive_biframeOp {f g : ι → H} (h : IsBiframe ℂ f g) :
    (h.biframeOp).IsPositive := by
  obtain ⟨A, B, hAB⟩ := isBiframe_iff.mp h
  rw [ContinuousLinearMap.isPositive_iff_complex]
  intro x
  obtain ⟨heq, hlo, _⟩ := hAB.re_inner_biframeOp_bounds x
  exact ⟨heq.symm, (mul_nonneg hAB.lower_pos.le (sq_nonneg _)).trans hlo⟩

/-- Self-adjointness of the biframe operator on a complex Hilbert space. -/
theorem IsBiframe.isSelfAdjoint_biframeOp {f g : ι → H} (h : IsBiframe ℂ f g) :
    IsSelfAdjoint h.biframeOp :=
  h.isPositive_biframeOp.isSelfAdjoint

/-- Symmetry `S_{G,F} = S_{F,G}` of the biframe operator on a complex Hilbert space. -/
theorem IsBiframe.biframeOp_symm_eq {f g : ι → H} (h : IsBiframe ℂ f g) :
    h.symm.biframeOp = h.biframeOp := by
  rw [← h.adjoint_biframeOp, h.isSelfAdjoint_biframeOp.adjoint_eq]

/-- On a complex Hilbert space, `S_{F,G}` lies in `B^+_{b.b.}(H)` (`IsPosBoundedBelow`). -/
theorem IsBiframe.isPosBoundedBelow_biframeOp {f g : ι → H} (h : IsBiframe ℂ f g) :
    IsPosBoundedBelow h.biframeOp :=
  isPosBoundedBelow_iff_isStrictlyPositive.mpr
    (h.isUnit_biframeOp.isStrictlyPositive
      (ContinuousLinearMap.nonneg_iff_isPositive.mpr h.isPositive_biframeOp))

/-- On a complex Hilbert space, the biframe operator is strictly positive (`GL^+(H)`). -/
theorem IsBiframe.isStrictlyPositive_biframeOp {f g : ι → H} (h : IsBiframe ℂ f g) :
    IsStrictlyPositive h.biframeOp :=
  isPosBoundedBelow_iff_isStrictlyPositive.mp h.isPosBoundedBelow_biframeOp

/-- Complex-Hilbert-space reconstruction formula `x = ∑' k, ⟪S_{F,G}⁻¹ f_k, x⟫_ℂ • g_k`. -/
theorem theorem_43_complex {f g : ι → H} (h : IsBiframe ℂ f g) (x : H) :
    HasSum (fun k ↦ ⟪Ring.inverse h.biframeOp (f k), x⟫_ℂ • g k) x := by
  have hs := theorem_43_left h x
  rwa [h.biframeOp_symm_eq] at hs

/-- Characterization of biframes on a complex Hilbert space: `(f, g)` is a biframe if and only if
the series `x ↦ ∑' i, ⟪f i, x⟫_ℂ • g i` defines a bounded positive operator bounded below
(`B^+_{b.b.}(H)`). -/
theorem theorem_32 {f g : ι → H} :
    IsBiframe ℂ f g ↔
      ∃ S : H →L[ℂ] H, IsPosBoundedBelow S ∧ ∀ x : H, HasSum (fun i ↦ ⟪f i, x⟫_ℂ • g i) (S x) := by
  refine ⟨fun h ↦ ⟨h.biframeOp, h.isPosBoundedBelow_biframeOp, h.hasSum_biframeOp⟩, ?_⟩
  rintro ⟨S, hS, hsum⟩
  have hsp : IsStrictlyPositive S := isPosBoundedBelow_iff_isStrictlyPositive.mp hS
  obtain ⟨hsa, α, hα, hcoer⟩ := isStrictlyPositive_iff_exists_coercive.mp hsp
  have hpos : S.IsPositive := ContinuousLinearMap.nonneg_iff_isPositive.mp hsp.nonneg
  refine isBiframe_iff.mpr ⟨α, ‖S‖ + 1, isBiframeWithBounds_iff.mpr
    ⟨hα, by positivity, fun x ↦ ?_⟩⟩
  have hreal : RCLike.ofReal (RCLike.re ⟪S x, x⟫_ℂ) = ⟪S x, x⟫_ℂ := by
    simpa using ((ContinuousLinearMap.isPositive_iff_complex S).mp hpos x).1
  refine ⟨RCLike.re ⟪S x, x⟫_ℂ, ?_, by simpa only [inner_re_symm] using hcoer x, ?_⟩
  · rw [hreal, ← ContinuousLinearMap.adjoint_inner_right, hsa.adjoint_eq]
    have hs := (innerSL ℂ x).hasSum (hsum x)
    simpa only [innerSL_apply_apply, inner_smul_right] using hs
  · calc RCLike.re ⟪S x, x⟫_ℂ ≤ ‖⟪S x, x⟫_ℂ‖ := RCLike.re_le_norm _
      _ ≤ ‖S x‖ * ‖x‖ := norm_inner_le_norm _ _
      _ ≤ (‖S‖ * ‖x‖) * ‖x‖ := mul_le_mul_of_nonneg_right (S.le_opNorm x) (norm_nonneg _)
      _ = ‖S‖ * ‖x‖ ^ 2 := by ring
      _ ≤ (‖S‖ + 1) * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

/-- Equivalent formulation of `theorem_32` directly in terms of `biframeSumCLM`. -/
theorem theorem_32_biframeSumCLM {f g : ι → H} :
    IsBiframe ℂ f g ↔
      ∃ (hsum : ∀ x : H, Summable (fun i ↦ ⟪f i, x⟫_ℂ • g i)),
        IsPosBoundedBelow (biframeSumCLM hsum) := by
  rw [theorem_32]
  refine ⟨fun ⟨S, hS, hsum⟩ ↦ ?_, fun ⟨hsum, hS⟩ ↦
    ⟨biframeSumCLM hsum, hS, hasSum_biframeSumCLM hsum⟩⟩
  have hsum' : ∀ x : H, Summable (fun i ↦ ⟪f i, x⟫_ℂ • g i) := fun x ↦ (hsum x).summable
  have heq : biframeSumCLM hsum' = S := by
    ext x
    exact (hasSum_biframeSumCLM hsum' x).unique (hsum x)
  exact ⟨hsum', heq.symm ▸ hS⟩

/-- Helper: for any biframe `(f, g)` and bounded operators `U, V : H →L[𝕜] H`, the series for
`(U ∘ f, V ∘ g)` converges unconditionally to `(V ∘L S_{F,G} ∘L U†) x`. -/
theorem hasSum_biframe_comp_operators {𝕜' H' ι' : Type*} [RCLike 𝕜'] [NormedAddCommGroup H']
    [InnerProductSpace 𝕜' H'] [CompleteSpace H'] {f g : ι' → H'} (h : IsBiframe 𝕜' f g)
    (U V : H' →L[𝕜'] H') (x : H') :
    HasSum (fun i ↦ ⟪U (f i), x⟫_𝕜' • V (g i))
      ((V ∘L h.biframeOp ∘L U.adjoint) x) := by
  have hs := V.hasSum (h.hasSum_biframeOp (U.adjoint x))
  refine hs.congr_fun fun i ↦ ?_
  rw [map_smul, ContinuousLinearMap.adjoint_inner_right]

/-- Operator identity `S_{U ∘ f, V ∘ g} = V ∘L S_{F,G} ∘L U†` when `(U ∘ f, V ∘ g)` is a biframe. -/
theorem biframeOp_comp_eq {𝕜' H' ι' : Type*} [RCLike 𝕜'] [NormedAddCommGroup H']
    [InnerProductSpace 𝕜' H'] [CompleteSpace H'] {f g : ι' → H'} (h : IsBiframe 𝕜' f g)
    {U V : H' →L[𝕜'] H'} (hUV : IsBiframe 𝕜' (fun i ↦ U (f i)) (fun i ↦ V (g i))) :
    hUV.biframeOp = V ∘L h.biframeOp ∘L U.adjoint :=
  biframeOp_eq_of_forall_hasSum hUV (hasSum_biframe_comp_operators h U V)

/-- Characterization of bounded operator pairs `(U, V)` preserving the biframe property on a
complex Hilbert space: `(U ∘ f, V ∘ g)` is a biframe iff `U = Q ^ r ∘L W ∘L S_{F,G} ^ (-p)` and
`V = Q ^ t ∘L T ∘L S_{F,G} ^ (-q)` for some `Q ∈ B^+_{b.b.}(H)` and `T, W` with `T ∘L W† = 1`. -/
theorem theorem_29_i {f g : ι → H} (h : IsBiframe ℂ f g) {U V : H →L[ℂ] H} {p q r t : ℝ}
    (hrt : r + t = 1) (hpq : p + q = 1) :
    IsBiframe ℂ (fun i ↦ U (f i)) (fun i ↦ V (g i)) ↔
      ∃ (Q W T : H →L[ℂ] H), IsPosBoundedBelow Q ∧ T ∘L W.adjoint = 1 ∧
        U = (Q ^ r) ∘L W ∘L (h.biframeOp ^ (-p)) ∧
        V = (Q ^ t) ∘L T ∘L (h.biframeOp ^ (-q)) := by
  have hS : IsStrictlyPositive h.biframeOp := h.isStrictlyPositive_biframeOp
  refine ⟨fun hUV ↦ ?_, fun ⟨Q, W, T, hQ, hTW, hU, hV⟩ ↦ ?_⟩
  · have hQ : IsStrictlyPositive hUV.biframeOp := hUV.isStrictlyPositive_biframeOp
    have heq : hUV.biframeOp = V ∘L h.biframeOp ∘L U.adjoint := biframeOp_comp_eq h hUV
    obtain ⟨W, T, hTW, hU, hV⟩ := (prop_4_rpow_factorization hS hQ hrt hpq).mp heq
    exact ⟨hUV.biframeOp, W, T, hUV.isPosBoundedBelow_biframeOp, hTW, hU, hV⟩
  · have hQ_sp : IsStrictlyPositive Q := isPosBoundedBelow_iff_isStrictlyPositive.mp hQ
    have heq : Q = V ∘L h.biframeOp ∘L U.adjoint :=
      (prop_4_rpow_factorization hS hQ_sp hrt hpq).mpr ⟨W, T, hTW, hU, hV⟩
    refine theorem_32.mpr ⟨Q, hQ, fun x ↦ ?_⟩
    rw [heq]
    exact hasSum_biframe_comp_operators h U V x

/-- A biframe `(f, g)` on a complex Hilbert space is a Parseval biframe if and only if
`h.biframeOp = 1`. -/
theorem isParsevalBiframe_iff_biframeOp_eq_one {f g : ι → H} :
    IsParsevalBiframe ℂ f g ↔ ∃ h : IsBiframe ℂ f g, h.biframeOp = 1 := by
  refine ⟨fun hP ↦ ⟨hP.isBiframe, ?_⟩, fun ⟨h, h1⟩ ↦ ?_⟩
  · have hP' := isParsevalBiframe_iff.mp hP
    ext x
    refine ext_inner_right ℂ fun y ↦ ?_
    have hpol : ∀ u v : H, ⟪hP'.isBiframe.biframeOp u, v⟫_ℂ = ⟪u, v⟫_ℂ := by
      have hdiag : ∀ z : H, ⟪hP'.isBiframe.biframeOp z, z⟫_ℂ = ⟪z, z⟫_ℂ := fun z ↦ by
        obtain ⟨heq, hlo, hhi⟩ := hP'.re_inner_biframeOp_bounds z
        have hre : RCLike.re ⟪hP'.isBiframe.biframeOp z, z⟫_ℂ = ‖z‖ ^ 2 := by linarith
        rw [heq, hre, inner_self_eq_norm_sq_to_K, RCLike.ofReal_pow]
      intro u v
      have hp1 := hdiag (u + v)
      have hp2 := hdiag (u - v)
      have hp3 := hdiag (u + Complex.I • v)
      have hp4 := hdiag (u - Complex.I • v)
      simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right, inner_sub_left,
        inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_I] at hp1 hp2 hp3 hp4
      have hlin : (4 : ℂ) * ⟪hP'.isBiframe.biframeOp u, v⟫_ℂ = (4 : ℂ) * ⟪u, v⟫_ℂ := by
        linear_combination hp1 - hp2 - Complex.I * hp3 + Complex.I * hp4 +
          (2 * ⟪hP'.isBiframe.biframeOp u, v⟫_ℂ - 2 * ⟪u, v⟫_ℂ -
            2 * ⟪hP'.isBiframe.biframeOp v, u⟫_ℂ + 2 * ⟪v, u⟫_ℂ) * Complex.I_sq
      exact mul_left_cancel₀ (by norm_num : (4 : ℂ) ≠ 0) hlin
    exact hpol x y
  · refine isParsevalBiframe_iff.mpr (isBiframeWithBounds_iff.mpr
      ⟨zero_lt_one, zero_lt_one, fun x ↦ ⟨‖x‖ ^ 2, ?_, by simp, by simp⟩⟩)
    have hs := h.hasSum_biframeOp x
    rw [h1, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply] at hs
    have hs' := (innerSL ℂ x).hasSum hs
    have hxx : ((innerSL ℂ) x) x = RCLike.ofReal (‖x‖ ^ 2) := by
      simp [inner_self_eq_norm_sq_to_K]
    simpa only [innerSL_apply_apply, inner_smul_right, hxx] using hs'

/-- Characterization of bounded operator pairs `(U, V)` sending a biframe `(f, g)` to a Parseval
biframe on a complex Hilbert space. -/
theorem theorem_29_ii {f g : ι → H} (h : IsBiframe ℂ f g) {U V : H →L[ℂ] H} {p q : ℝ}
    (hpq : p + q = 1) :
    IsParsevalBiframe ℂ (fun i ↦ U (f i)) (fun i ↦ V (g i)) ↔
      ∃ (W T : H →L[ℂ] H), T ∘L W.adjoint = 1 ∧
        U = W ∘L (h.biframeOp ^ (-p)) ∧
        V = T ∘L (h.biframeOp ^ (-q)) := by
  have hS : IsStrictlyPositive h.biframeOp := h.isStrictlyPositive_biframeOp
  have h1_sp : IsStrictlyPositive (1 : H →L[ℂ] H) :=
    IsStrictlyPositive.iff_of_unital.mpr ⟨ContinuousLinearMap.nonneg_iff_isPositive.mpr
      ContinuousLinearMap.isPositive_one, isUnit_one⟩
  rw [isParsevalBiframe_iff_biframeOp_eq_one]
  refine ⟨fun ⟨hUV, hUV1⟩ ↦ ?_, fun ⟨W, T, hTW, hU, hV⟩ ↦ ?_⟩
  · have heq : (1 : H →L[ℂ] H) = V ∘L h.biframeOp ∘L U.adjoint := by
      rw [← hUV1]
      exact biframeOp_comp_eq h hUV
    obtain ⟨W, T, hTW, hU, hV⟩ :=
      (prop_4_rpow_factorization hS h1_sp (r := 0) (t := 1) (by norm_num) hpq).mp heq
    rw [CFC.rpow_zero _ h1_sp.nonneg] at hU
    rw [CFC.rpow_one _ h1_sp.nonneg] at hV
    simp only [← ContinuousLinearMap.mul_def, one_mul] at hU hV
    exact ⟨W, T, hTW, hU, hV⟩
  · have hU' : U = ((1 : H →L[ℂ] H) ^ (0 : ℝ)) ∘L W ∘L (h.biframeOp ^ (-p)) := by
      rw [CFC.rpow_zero _ h1_sp.nonneg]
      simp only [← ContinuousLinearMap.mul_def, one_mul]
      exact hU
    have hV' : V = ((1 : H →L[ℂ] H) ^ (1 : ℝ)) ∘L T ∘L (h.biframeOp ^ (-q)) := by
      rw [CFC.rpow_one _ h1_sp.nonneg]
      simp only [← ContinuousLinearMap.mul_def, one_mul]
      exact hV
    have heq : (1 : H →L[ℂ] H) = V ∘L h.biframeOp ∘L U.adjoint :=
      (prop_4_rpow_factorization hS h1_sp (r := 0) (t := 1) (by norm_num) hpq).mpr
        ⟨W, T, hTW, hU', hV'⟩
    have h1_pbb : IsPosBoundedBelow (1 : H →L[ℂ] H) :=
      isPosBoundedBelow_iff_isStrictlyPositive.mpr h1_sp
    have hUV : IsBiframe ℂ (fun i ↦ U (f i)) (fun i ↦ V (g i)) := by
      refine theorem_32.mpr ⟨1, h1_pbb, fun x ↦ ?_⟩
      rw [heq]
      exact hasSum_biframe_comp_operators h U V x
    refine ⟨hUV, ?_⟩
    rw [biframeOp_comp_eq h hUV, ← heq]

/-- Special case of `theorem_29_ii`: when `(f, g)` is already a Parseval biframe on a complex
Hilbert space, `(U ∘ f, V ∘ g)` is a Parseval biframe if and only if `V ∘L U† = 1`. -/
theorem theorem_29_parseval {f g : ι → H} (hP : IsParsevalBiframe ℂ f g) {U V : H →L[ℂ] H} :
    IsParsevalBiframe ℂ (fun i ↦ U (f i)) (fun i ↦ V (g i)) ↔ V ∘L U.adjoint = 1 := by
  obtain ⟨h, h1⟩ := isParsevalBiframe_iff_biframeOp_eq_one.mp hP
  rw [theorem_29_ii h (p := 0) (q := 1) (by norm_num), h1, neg_zero]
  have h1_nonneg : (0 : H →L[ℂ] H) ≤ (1 : H →L[ℂ] H) :=
    ContinuousLinearMap.nonneg_iff_isPositive.mpr ContinuousLinearMap.isPositive_one
  have h1u_nonneg : (0 : H →L[ℂ] H) ≤ ((1 : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) := by simp
  rw [CFC.rpow_zero _ h1_nonneg,
    show (1 : H →L[ℂ] H) ^ (-1 : ℝ) = ((1 : (H →L[ℂ] H)ˣ) : H →L[ℂ] H) ^ (-1 : ℝ) from rfl,
    CFC.rpow_neg_one_eq_inv (1 : (H →L[ℂ] H)ˣ) h1u_nonneg]
  simp only [Units.val_one, inv_one, ← ContinuousLinearMap.mul_def, mul_one]
  refine ⟨fun ⟨W, T, hTW, hU, hV⟩ ↦ ?_, fun hVU ↦ ⟨U, V, hVU, rfl, rfl⟩⟩
  rw [hU, hV]
  exact hTW

/-- Every dual frame pair `(f, g)` forms a Parseval biframe. -/
theorem isParsevalBiframe_of_isDualFramePair {𝕜' H' ι' : Type*} [RCLike 𝕜']
    [NormedAddCommGroup H'] [InnerProductSpace 𝕜' H'] {f g : ι' → H'}
    (h : IsDualFramePair 𝕜' f g) : IsParsevalBiframe 𝕜' f g := by
  refine isParsevalBiframe_iff.mpr (isBiframeWithBounds_iff.mpr
    ⟨zero_lt_one, zero_lt_one, fun x ↦ ⟨‖x‖ ^ 2, ?_, by simp, by simp⟩⟩)
  have hs := (innerSL 𝕜' x).hasSum (h.hasSum x)
  have hxx : ((innerSL 𝕜') x) x = RCLike.ofReal (‖x‖ ^ 2) := by
    simp [inner_self_eq_norm_sq_to_K]
  simpa only [innerSL_apply_apply, inner_smul_right, hxx] using hs

/-- Every pair of biorthogonal frames `(f, g)` forms a Parseval biframe. -/
theorem isParsevalBiframe_of_isBiorthogonal_frames {𝕜' H' ι' : Type*} [RCLike 𝕜']
    [NormedAddCommGroup H'] [InnerProductSpace 𝕜' H'] [CompleteSpace H'] {f g : ι' → H'}
    {A₁ B₁ A₂ B₂ : ℝ} (hf : IsHilbertFrame 𝕜' f A₁ B₁) (hg : IsHilbertFrame 𝕜' g A₂ B₂)
    (hbio : IsBiorthogonal 𝕜' f g) : IsParsevalBiframe 𝕜' f g := by
  classical
  have hbio' := isBiorthogonal_iff.mp hbio
  have hgk : g = hf.dualFamily := by
    ext k
    refine ext_inner_right 𝕜' fun x ↦ ?_
    have hs := (innerSL 𝕜' (g k)).hasSum (hf.isDualFramePair_dualFamily.hasSum_symm x)
    have hterm : ∀ i : ι', ((innerSL 𝕜') (g k)) (⟪hf.dualFamily i, x⟫_𝕜' • f i) =
        if i = k then ⟪hf.dualFamily k, x⟫_𝕜' else 0 := fun i ↦ by
      rw [innerSL_apply_apply, inner_smul_right, ← inner_conj_symm (g k) (f i)]
      by_cases hik : i = k
      · subst hik
        simp [(hbio' i i).1 rfl]
      · rw [(hbio' i k).2 hik, map_zero, mul_zero, ite_eq_right_iff.mpr fun h ↦ (hik h).elim]
    have hs' : HasSum (fun i : ι' ↦ if i = k then ⟪hf.dualFamily k, x⟫_𝕜' else 0) (⟪g k, x⟫_𝕜') :=
      hs.congr_fun fun i ↦ (hterm i).symm
    exact ((hasSum_ite_eq k (⟪hf.dualFamily k, x⟫_𝕜')).unique hs').symm
  have _ := hg
  rw [hgk]
  exact isParsevalBiframe_of_isDualFramePair hf.isDualFramePair_dualFamily

/-- For a dual frame pair `(f, g)` on a complex Hilbert space and `U, V : H →L[ℂ] H`,
`(U ∘ f, V ∘ g)` is a Parseval biframe if and only if `V ∘L U† = 1`. -/
theorem corollary_46_i {f g : ι → H} (h : IsDualFramePair ℂ f g) {U V : H →L[ℂ] H} :
    IsParsevalBiframe ℂ (fun i ↦ U (f i)) (fun i ↦ V (g i)) ↔ V ∘L U.adjoint = 1 :=
  theorem_29_parseval (isParsevalBiframe_of_isDualFramePair h)

/-- For biorthogonal frames `(f, g)` on a complex Hilbert space and `U, V : H →L[ℂ] H`,
`(U ∘ f, V ∘ g)` is a Parseval biframe if and only if `V ∘L U† = 1`. -/
theorem corollary_46_ii {f g : ι → H} {A₁ B₁ A₂ B₂ : ℝ} (hf : IsHilbertFrame ℂ f A₁ B₁)
    (hg : IsHilbertFrame ℂ g A₂ B₂) (hbio : IsBiorthogonal ℂ f g) {U V : H →L[ℂ] H} :
    IsParsevalBiframe ℂ (fun i ↦ U (f i)) (fun i ↦ V (g i)) ↔ V ∘L U.adjoint = 1 :=
  theorem_29_parseval (isParsevalBiframe_of_isBiorthogonal_frames hf hg hbio)

/-- For an orthonormal basis `e : HilbertBasis ι ℂ H` and `U, V : H →L[ℂ] H`,
`(U ∘ e, V ∘ e)` is a Parseval biframe if and only if `V ∘L U† = 1`. -/
theorem corollary_46_hilbertBasis (e : HilbertBasis ι ℂ H) {U V : H →L[ℂ] H} :
    IsParsevalBiframe ℂ (fun i ↦ U (e i)) (fun i ↦ V (e i)) ↔ V ∘L U.adjoint = 1 :=
  theorem_29_parseval (hilbertBasis_isParsevalBiframe e)

end ComplexBiframeOperator

end Papers.arxiv_2405_16990
