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

public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import PaperLib.Analysis.GeneralizedFrame.DualCascade
public import PaperLib.Analysis.GeneralizedFrame.Parameterization
public import PaperLib.Analysis.InnerProductSpace.BlockOperator
public import PaperLib.Analysis.InnerProductSpace.PositivePerturbation
public import TauCeti.Analysis.InnerProductSpace.Polar.Bounded

import Mathlib.Analysis.Normed.Operator.BanachSteinhaus

/-!
# Biframes: Core Definitions, Preliminary Operator Calculus, and Summability

Core definitions for biframes, Parseval biframes, pair frames, controlled frames, biorthogonality,
g-dual frames, and bounded-below positive operators (`B^+_{b.b.}(H)`), together with elementary
API, the continuous-functional-calculus operator factorization, weak-to-norm unconditional
convergence in Hilbert space, boundedness of the biframe sum operator, and the canonical Riesz
basis to orthonormal basis bridge.

## Main declarations

- Core predicates (`Papers.arxiv_2405_16990`): `IsPosBoundedBelow`, `IsBiframeWithBounds`,
  `IsBiframe`, `IsParsevalBiframe`, `IsPairFrame`, `IsUControlledFrame`, `IsTUControlledFrame`,
  `IsBiorthogonal`, `IsGDualFrame`.
- Operator & frame bridges: `isPosBoundedBelow_iff_isStrictlyPositive`,
  `isBiframeWithBounds_self_iff_isHilbertFrame`, `isBiframe_self_iff_isHilbertFrame`,
  `isParsevalBiframe_self_iff_isParsevalFrame`, `hilbertBasis_isParsevalBiframe`,
  `biframeSumCLM`, `isPairFrame_iff_forall_summable_and_bijective`,
  `prop_4_rpow_factorization`.
- Summability & operator infrastructure: `summable_of_forall_inner_norm_summable`,
  `biframe_summable_mixed`, `biframe_summable_vec`, `exists_hasSum_biframe_clm`,
  `exists_hilbertBasis_isStrictlyPositive_of_isRieszBasis`.

## Source correspondence

From `main.tex` (`arXiv:2405.16990`):

- Section 2 (`main.tex:90-128`): `IsPosBoundedBelow`, `IsBiorthogonal`,
  `IsUControlledFrame`, `IsTUControlledFrame`, `IsPairFrame`, `prop_4_rpow_factorization`.
- Section 3 (`main.tex:131-147`): `IsBiframeWithBounds`, `IsBiframe`,
  `IsParsevalBiframe`, `remark_3_1_i`, `remark_3_1_ii`, `remark_3_1_iii`.
- Section 5 (`main.tex:556-557`): `IsGDualFrame`.

## Formalization Notes

None in this module; series convergence in `IsBiframeWithBounds` and `IsPairFrame` uses
unconditional convergence (`HasSum`), avoiding conditional-reordering failures documented in
`README.md#formalization-notes`.
-/

public section

open Filter Set Topology ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate

namespace Papers.arxiv_2405_16990

/-! ### Bounded-below positive operators (`B^+_{b.b.}(H)`) -/

section PosBoundedBelow

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- A bounded operator `U : H →L[𝕜] H` is self-adjoint, positive, and bounded below
(`B^+_{b.b.}(H)`) if `U.IsPositive` and there exists `c > 0` with `c * ‖x‖ ≤ ‖U x‖` for all
`x : H`. -/
def IsPosBoundedBelow (U : H →L[𝕜] H) : Prop :=
  U.IsPositive ∧ ∃ c : ℝ, 0 < c ∧ ∀ x : H, c * ‖x‖ ≤ ‖U x‖

/-- Definitional equation for `IsPosBoundedBelow`. -/
theorem isPosBoundedBelow_def (U : H →L[𝕜] H) :
    IsPosBoundedBelow U = (U.IsPositive ∧ ∃ c : ℝ, 0 < c ∧ ∀ x : H, c * ‖x‖ ≤ ‖U x‖) := by
  rfl

/-- Characterization of `IsPosBoundedBelow`. -/
@[simp, grind =]
theorem isPosBoundedBelow_iff {U : H →L[𝕜] H} :
    IsPosBoundedBelow U ↔ U.IsPositive ∧ ∃ c : ℝ, 0 < c ∧ ∀ x : H, c * ‖x‖ ≤ ‖U x‖ := Iff.rfl

/-- Positivity of an operator satisfying `IsPosBoundedBelow`. -/
theorem IsPosBoundedBelow.isPositive {U : H →L[𝕜] H} (hU : IsPosBoundedBelow U) :
    U.IsPositive := hU.1

/-- Lower norm bound witness for an operator satisfying `IsPosBoundedBelow`. -/
theorem IsPosBoundedBelow.exists_bound {U : H →L[𝕜] H} (hU : IsPosBoundedBelow U) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : H, c * ‖x‖ ≤ ‖U x‖ := hU.2

/-- On a complete Hilbert space over `RCLike 𝕜`, `IsPosBoundedBelow U` (`B^+_{b.b.}(H)`) coincides
with strict positivity `IsStrictlyPositive U` (`GL^+(H)`). -/
theorem isPosBoundedBelow_iff_isStrictlyPositive [CompleteSpace H] {U : H →L[𝕜] H} :
    IsPosBoundedBelow U ↔ IsStrictlyPositive U := by
  refine ⟨fun ⟨hpos, c, hc, hlow⟩ ↦ ?_, fun hU ↦ ?_⟩
  · have hsa : IsSelfAdjoint U := hpos.isSelfAdjoint
    let c₀ : ℝ≥0 := ⟨c, hc.le⟩
    have hanti : AntilipschitzWith c₀⁻¹ U := U.antilipschitz_of_bound (K := c₀⁻¹) fun x ↦ by
      rw [NNReal.coe_inv]
      exact (le_inv_mul_iff₀ hc).mpr (by simpa [c₀] using hlow x)
    have hinj : Function.Injective U := hanti.injective
    have hclosed : IsClosed (Set.range U) := hanti.isClosed_range U.uniformContinuous
    have hbot : LinearMap.ker U.toLinearMap = ⊥ := LinearMap.ker_eq_bot.mpr hinj
    have hrange_top : LinearMap.range U.toLinearMap = ⊤ := by
      have horth : (LinearMap.range U.toLinearMap)ᗮ = ⊥ := by
        rw [ContinuousLinearMap.orthogonal_range, hsa.adjoint_eq, hbot]
      have hclo : (LinearMap.range U.toLinearMap).topologicalClosure = ⊤ := by
        rw [← Submodule.orthogonal_orthogonal_eq_closure, horth, Submodule.bot_orthogonal_eq_top]
      have hcl : IsClosed (LinearMap.range U.toLinearMap : Set H) := by
        simpa [LinearMap.coe_range] using hclosed
      rwa [hcl.submodule_topologicalClosure_eq] at hclo
    have hbij : Function.Bijective U := ⟨hinj, LinearMap.range_eq_top.mp hrange_top⟩
    have hunit : IsUnit U := ContinuousLinearMap.isUnit_iff_bijective.mpr hbij
    exact hunit.isStrictlyPositive (ContinuousLinearMap.nonneg_iff_isPositive.mpr hpos)
  · refine ⟨ContinuousLinearMap.nonneg_iff_isPositive.mp hU.nonneg, ?_⟩
    obtain ⟨u, hu⟩ := hU.isUnit
    let uinv : H →L[𝕜] H := ((u⁻¹ : (H →L[𝕜] H)ˣ) : H →L[𝕜] H)
    set M : ℝ := ‖uinv‖ + 1
    have hM : 0 < M := by positivity
    refine ⟨M⁻¹, inv_pos.mpr hM, fun x ↦ ?_⟩
    refine (inv_mul_le_iff₀ hM).mpr ?_
    have hx : uinv (U x) = x := by
      have hmul : uinv * U = 1 := by rw [← hu]; exact u.inv_mul
      exact congr_arg (fun T : H →L[𝕜] H ↦ T x) hmul
    calc ‖x‖ = ‖uinv (U x)‖ := by rw [hx]
      _ ≤ ‖uinv‖ * ‖U x‖ := uinv.le_opNorm _
      _ ≤ M * ‖U x‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

end PosBoundedBelow

/-! ### Biframes, pair frames, controlled frames, biorthogonality, and g-dual frames -/

section CoreDefs

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

variable (𝕜) in
/-- A pair `(f, g)` of `ι`-indexed families in `H` is an `(A, B)`-biframe over `𝕜` if `0 < A`,
`0 < B`, and for every `x : H`, `i ↦ ⟪f i, x⟫_𝕜 * ⟪x, g i⟫_𝕜` is unconditionally summable to a
real number `S` satisfying `A * ‖x‖ ^ 2 ≤ S ≤ B * ‖x‖ ^ 2`. -/
def IsBiframeWithBounds (f g : ι → H) (A B : ℝ) : Prop :=
  0 < A ∧ 0 < B ∧ ∀ x : H, ∃ S : ℝ,
    HasSum (fun i ↦ ⟪f i, x⟫_𝕜 * ⟪x, g i⟫_𝕜) (S : 𝕜) ∧
      A * ‖x‖ ^ 2 ≤ S ∧ S ≤ B * ‖x‖ ^ 2

variable (𝕜) in
/-- Definitional equation for `IsBiframeWithBounds`. -/
theorem isBiframeWithBounds_def (f g : ι → H) (A B : ℝ) :
    IsBiframeWithBounds 𝕜 f g A B =
      (0 < A ∧ 0 < B ∧ ∀ x : H, ∃ S : ℝ,
        HasSum (fun i ↦ ⟪f i, x⟫_𝕜 * ⟪x, g i⟫_𝕜) (S : 𝕜) ∧
          A * ‖x‖ ^ 2 ≤ S ∧ S ≤ B * ‖x‖ ^ 2) := by rfl

/-- Characterization of `IsBiframeWithBounds`. -/
@[simp, grind =]
theorem isBiframeWithBounds_iff {f g : ι → H} {A B : ℝ} :
    IsBiframeWithBounds 𝕜 f g A B ↔
      0 < A ∧ 0 < B ∧ ∀ x : H, ∃ S : ℝ,
        HasSum (fun i ↦ ⟪f i, x⟫_𝕜 * ⟪x, g i⟫_𝕜) (S : 𝕜) ∧
          A * ‖x‖ ^ 2 ≤ S ∧ S ≤ B * ‖x‖ ^ 2 := Iff.rfl

variable (𝕜) in
/-- A pair `(f, g)` of families in `H` is a biframe over `𝕜` if it admits positive biframe
bounds `A, B`. -/
def IsBiframe (f g : ι → H) : Prop := ∃ A B : ℝ, IsBiframeWithBounds 𝕜 f g A B

variable (𝕜) in
/-- Definitional equation for `IsBiframe`. -/
theorem isBiframe_def (f g : ι → H) :
    IsBiframe 𝕜 f g = ∃ A B : ℝ, IsBiframeWithBounds 𝕜 f g A B := by rfl

/-- Characterization of `IsBiframe`. -/
@[simp, grind =]
theorem isBiframe_iff {f g : ι → H} :
    IsBiframe 𝕜 f g ↔ ∃ A B : ℝ, IsBiframeWithBounds 𝕜 f g A B := Iff.rfl

variable (𝕜) in
/-- A pair `(f, g)` of families in `H` is a Parseval biframe if it is a `(1, 1)`-biframe. -/
def IsParsevalBiframe (f g : ι → H) : Prop := IsBiframeWithBounds 𝕜 f g 1 1

variable (𝕜) in
/-- Definitional equation for `IsParsevalBiframe`. -/
theorem isParsevalBiframe_def (f g : ι → H) :
    IsParsevalBiframe 𝕜 f g = IsBiframeWithBounds 𝕜 f g 1 1 := by rfl

/-- Characterization of `IsParsevalBiframe`. -/
@[simp, grind =]
theorem isParsevalBiframe_iff {f g : ι → H} :
    IsParsevalBiframe 𝕜 f g ↔ IsBiframeWithBounds 𝕜 f g 1 1 := Iff.rfl

variable (𝕜) in
/-- A pair `(f, g)` is a pair frame if its pair-frame operator `x ↦ ∑' i, ⟪f i, x⟫_𝕜 • g i` is
well-defined as a bounded invertible operator on `H`. -/
def IsPairFrame (f g : ι → H) : Prop :=
  ∃ S : H →L[𝕜] H, IsUnit S ∧ ∀ x : H, HasSum (fun i ↦ ⟪f i, x⟫_𝕜 • g i) (S x)

variable (𝕜) in
/-- Definitional equation for `IsPairFrame`. -/
theorem isPairFrame_def (f g : ι → H) :
    IsPairFrame 𝕜 f g =
      (∃ S : H →L[𝕜] H, IsUnit S ∧ ∀ x : H, HasSum (fun i ↦ ⟪f i, x⟫_𝕜 • g i) (S x)) := by rfl

/-- Characterization of `IsPairFrame`. -/
@[simp, grind =]
theorem isPairFrame_iff {f g : ι → H} :
    IsPairFrame 𝕜 f g ↔
      ∃ S : H →L[𝕜] H, IsUnit S ∧ ∀ x : H, HasSum (fun i ↦ ⟪f i, x⟫_𝕜 • g i) (S x) := Iff.rfl

variable (𝕜) in
/-- For an invertible bounded operator `U`, a family `f` is a `U`-controlled frame if
`(f, U ∘ f)` is a biframe. -/
def IsUControlledFrame (U : H →L[𝕜] H) (f : ι → H) : Prop :=
  IsUnit U ∧ IsBiframe 𝕜 f (fun i ↦ U (f i))

variable (𝕜) in
/-- Definitional equation for `IsUControlledFrame`. -/
theorem isUControlledFrame_def (U : H →L[𝕜] H) (f : ι → H) :
    IsUControlledFrame 𝕜 U f = (IsUnit U ∧ IsBiframe 𝕜 f (fun i ↦ U (f i))) := by rfl

/-- Characterization of `IsUControlledFrame`. -/
@[simp, grind =]
theorem isUControlledFrame_iff {U : H →L[𝕜] H} {f : ι → H} :
    IsUControlledFrame 𝕜 U f ↔ IsUnit U ∧ IsBiframe 𝕜 f (fun i ↦ U (f i)) := Iff.rfl

variable (𝕜) in
/-- For invertible bounded operators `T` and `U`, a family `f` is a `(T, U)`-controlled frame if
`(T ∘ f, U ∘ f)` is a biframe. -/
def IsTUControlledFrame (T U : H →L[𝕜] H) (f : ι → H) : Prop :=
  IsUnit T ∧ IsUnit U ∧ IsBiframe 𝕜 (fun i ↦ T (f i)) (fun i ↦ U (f i))

variable (𝕜) in
/-- Definitional equation for `IsTUControlledFrame`. -/
theorem isTUControlledFrame_def (T U : H →L[𝕜] H) (f : ι → H) :
    IsTUControlledFrame 𝕜 T U f =
      (IsUnit T ∧ IsUnit U ∧ IsBiframe 𝕜 (fun i ↦ T (f i)) (fun i ↦ U (f i))) := by rfl

/-- Characterization of `IsTUControlledFrame`. -/
@[simp, grind =]
theorem isTUControlledFrame_iff {T U : H →L[𝕜] H} {f : ι → H} :
    IsTUControlledFrame 𝕜 T U f ↔
      IsUnit T ∧ IsUnit U ∧ IsBiframe 𝕜 (fun i ↦ T (f i)) (fun i ↦ U (f i)) := Iff.rfl

variable (𝕜) in
/-- Two families `f, g : ι → H` are biorthogonal if `⟪f k, g j⟫_𝕜` equals `1` for `k = j` and `0`
for `k ≠ j`. -/
def IsBiorthogonal (f g : ι → H) : Prop :=
  ∀ k j : ι, (k = j → ⟪f k, g j⟫_𝕜 = 1) ∧ (k ≠ j → ⟪f k, g j⟫_𝕜 = 0)

variable (𝕜) in
/-- Definitional equation for `IsBiorthogonal`. -/
theorem isBiorthogonal_def (f g : ι → H) :
    IsBiorthogonal 𝕜 f g =
      (∀ k j : ι, (k = j → ⟪f k, g j⟫_𝕜 = 1) ∧ (k ≠ j → ⟪f k, g j⟫_𝕜 = 0)) := by rfl

/-- Characterization of `IsBiorthogonal`. -/
@[simp, grind =]
theorem isBiorthogonal_iff {f g : ι → H} :
    IsBiorthogonal 𝕜 f g ↔
      ∀ k j : ι, (k = j → ⟪f k, g j⟫_𝕜 = 1) ∧ (k ≠ j → ⟪f k, g j⟫_𝕜 = 0) := Iff.rfl

variable (𝕜) in
/-- A frame `g` is a generalized dual frame (`g`-dual frame) of a frame `f` if there exists an
invertible operator `A : H →L[𝕜] H` with `HasSum (fun i ↦ ⟪g i, A x⟫_𝕜 • f i) x` for all
`x : H`. -/
def IsGDualFrame (f g : ι → H) : Prop :=
  (∃ A₁ B₁, IsHilbertFrame 𝕜 f A₁ B₁) ∧
    (∃ A₂ B₂, IsHilbertFrame 𝕜 g A₂ B₂) ∧
    ∃ A : H →L[𝕜] H, IsUnit A ∧ ∀ x : H, HasSum (fun i ↦ ⟪g i, A x⟫_𝕜 • f i) x

variable (𝕜) in
/-- Definitional equation for `IsGDualFrame`. -/
theorem isGDualFrame_def (f g : ι → H) :
    IsGDualFrame 𝕜 f g =
      ((∃ A₁ B₁, IsHilbertFrame 𝕜 f A₁ B₁) ∧
        (∃ A₂ B₂, IsHilbertFrame 𝕜 g A₂ B₂) ∧
        ∃ A : H →L[𝕜] H, IsUnit A ∧ ∀ x : H, HasSum (fun i ↦ ⟪g i, A x⟫_𝕜 • f i) x) := by rfl

/-- Characterization of `IsGDualFrame`. -/
@[simp, grind =]
theorem isGDualFrame_iff {f g : ι → H} :
    IsGDualFrame 𝕜 f g ↔
      (∃ A₁ B₁, IsHilbertFrame 𝕜 f A₁ B₁) ∧
        (∃ A₂ B₂, IsHilbertFrame 𝕜 g A₂ B₂) ∧
        ∃ A : H →L[𝕜] H, IsUnit A ∧ ∀ x : H, HasSum (fun i ↦ ⟪g i, A x⟫_𝕜 • f i) x := Iff.rfl

end CoreDefs

/-! ### Basic properties of biframes, frames, and symmetries -/

section BiframeAPI

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
variable {f g : ι → H} {A B A' B' : ℝ}

/-- Positivity of the lower biframe bound. -/
theorem IsBiframeWithBounds.lower_pos (h : IsBiframeWithBounds 𝕜 f g A B) : 0 < A := h.1

/-- Positivity of the upper biframe bound. -/
theorem IsBiframeWithBounds.upper_pos (h : IsBiframeWithBounds 𝕜 f g A B) : 0 < B := h.2.1

/-- Any `(A, B)`-biframe is a biframe. -/
theorem IsBiframeWithBounds.isBiframe (h : IsBiframeWithBounds 𝕜 f g A B) : IsBiframe 𝕜 f g :=
  ⟨A, B, h⟩

/-- Any Parseval biframe is a biframe. -/
theorem IsParsevalBiframe.isBiframe (h : IsParsevalBiframe 𝕜 f g) : IsBiframe 𝕜 f g :=
  ⟨1, 1, h⟩

/-- Summability of the scalar biframe series `i ↦ ⟪f i, x⟫_𝕜 * ⟪x, g i⟫_𝕜`. -/
theorem IsBiframeWithBounds.summable (h : IsBiframeWithBounds 𝕜 f g A B) (x : H) :
    Summable (fun i ↦ ⟪f i, x⟫_𝕜 * ⟪x, g i⟫_𝕜) :=
  let ⟨_, hs, _⟩ := h.2.2 x; hs.summable

/-- Real quadratic-form value and bounds for `(f, g)` at `x : H`. -/
theorem IsBiframeWithBounds.hasSum_real (h : IsBiframeWithBounds 𝕜 f g A B) (x : H) :
    HasSum (fun i ↦ ⟪f i, x⟫_𝕜 * ⟪x, g i⟫_𝕜)
      ((∑' i, RCLike.re (⟪f i, x⟫_𝕜 * ⟪x, g i⟫_𝕜) : ℝ) : 𝕜) ∧
      A * ‖x‖ ^ 2 ≤ (∑' i, RCLike.re (⟪f i, x⟫_𝕜 * ⟪x, g i⟫_𝕜)) ∧
      (∑' i, RCLike.re (⟪f i, x⟫_𝕜 * ⟪x, g i⟫_𝕜)) ≤ B * ‖x‖ ^ 2 := by
  obtain ⟨S, hs, hlo, hhi⟩ := h.2.2 x
  have hre : HasSum (fun i ↦ RCLike.re (⟪f i, x⟫_𝕜 * ⟪x, g i⟫_𝕜)) S := by
    simpa [RCLike.reCLM_apply] using (RCLike.reCLM (K := 𝕜)).hasSum hs
  rw [hre.tsum_eq]
  exact ⟨hs, hlo, hhi⟩

/-- Monotonicity of biframe bounds `0 < A' ≤ A` and `B ≤ B'`. -/
theorem IsBiframeWithBounds.mono (h : IsBiframeWithBounds 𝕜 f g A B) (hA' : 0 < A') (hAA' : A' ≤ A)
    (hBB' : B ≤ B') : IsBiframeWithBounds 𝕜 f g A' B' :=
  ⟨hA', h.upper_pos.trans_le hBB', fun x ↦
    let ⟨S, hs, hlo, hhi⟩ := h.2.2 x
    ⟨S, hs, (mul_le_mul_of_nonneg_right hAA' (sq_nonneg _)).trans hlo,
      hhi.trans (mul_le_mul_of_nonneg_right hBB' (sq_nonneg _))⟩⟩

/-- On a nontrivial inner product space, biframe bounds satisfy `A ≤ B`. -/
theorem IsBiframeWithBounds.le [Nontrivial H] (h : IsBiframeWithBounds 𝕜 f g A B) : A ≤ B := by
  obtain ⟨x, hx⟩ := exists_ne (0 : H)
  obtain ⟨S, _, hlo, hhi⟩ := h.2.2 x
  have hpos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
  exact le_of_mul_le_mul_right (hlo.trans hhi) hpos

/-- Symmetry of `(A, B)`-biframe bounds: `(f, g)` is an `(A, B)`-biframe iff `(g, f)` is. -/
theorem IsBiframeWithBounds.symm (h : IsBiframeWithBounds 𝕜 f g A B) :
    IsBiframeWithBounds 𝕜 g f A B := by
  refine ⟨h.1, h.2.1, fun x ↦ ?_⟩
  obtain ⟨S, hs, hlo, hhi⟩ := h.2.2 x
  refine ⟨S, ?_, hlo, hhi⟩
  have hc := (RCLike.conjCLE (K := 𝕜)).toContinuousLinearMap.hasSum hs
  simp only [ContinuousLinearEquiv.coe_coe, RCLike.conjCLE_apply, map_mul, inner_conj_symm,
    RCLike.conj_ofReal] at hc
  simpa only [mul_comm] using hc

/-- Symmetry of the biframe property. -/
theorem IsBiframe.symm (h : IsBiframe 𝕜 f g) : IsBiframe 𝕜 g f :=
  let ⟨A, B, hAB⟩ := h; ⟨A, B, hAB.symm⟩

/-- Symmetry equivalence for `IsBiframe`. -/
theorem isBiframe_symm_iff : IsBiframe 𝕜 f g ↔ IsBiframe 𝕜 g f :=
  ⟨IsBiframe.symm, IsBiframe.symm⟩

/-- Symmetry of Parseval biframes. -/
theorem IsParsevalBiframe.symm (h : IsParsevalBiframe 𝕜 f g) : IsParsevalBiframe 𝕜 g f :=
  IsBiframeWithBounds.symm h

private lemma inner_mul_conj_self (x y : H) :
    ⟪y, x⟫_𝕜 * ⟪x, y⟫_𝕜 = ((‖⟪y, x⟫_𝕜‖ ^ 2 : ℝ) : 𝕜) := by
  rw [← inner_conj_symm x y, mul_comm, RCLike.conj_mul, ← RCLike.ofReal_pow]

/-- When `A ≤ B`, `(f, f)` is an `(A, B)`-biframe if and only if `f` is an `(A, B)`-frame. -/
theorem isBiframeWithBounds_self_iff_isHilbertFrame (hAB : A ≤ B) :
    IsBiframeWithBounds 𝕜 f f A B ↔ IsHilbertFrame 𝕜 f A B := by
  rw [isBiframeWithBounds_iff, isHilbertFrame_iff]
  refine ⟨fun ⟨hA, _, hx⟩ ↦ ⟨hA, hAB, fun x ↦ ?_⟩, fun ⟨hA, _, hx⟩ ↦
    ⟨hA, hA.trans_le hAB, fun x ↦ ?_⟩⟩
  · obtain ⟨S, hs, hlo, hhi⟩ := hx x
    simp_rw [inner_mul_conj_self] at hs
    have hre : HasSum (fun i ↦ ‖⟪f i, x⟫_𝕜‖ ^ 2) S := by
      simpa [RCLike.reCLM_apply] using (RCLike.reCLM (K := 𝕜)).hasSum hs
    exact ⟨hre.summable, hre.tsum_eq.symm ▸ hlo, hre.tsum_eq.symm ▸ hhi⟩
  · obtain ⟨hsum, hlo, hhi⟩ := hx x
    refine ⟨∑' i, ‖⟪f i, x⟫_𝕜‖ ^ 2, ?_, hlo, hhi⟩
    simp_rw [inner_mul_conj_self]
    exact (RCLike.ofRealCLM (K := 𝕜)).hasSum hsum.hasSum

/-- `(f, f)` is a biframe if and only if `f` is a Hilbert frame. -/
theorem isBiframe_self_iff_isHilbertFrame :
    IsBiframe 𝕜 f f ↔ ∃ A B : ℝ, IsHilbertFrame 𝕜 f A B := by
  refine ⟨fun ⟨A, B, h⟩ ↦ ?_, fun ⟨A, B, h⟩ ↦ ⟨A, B,
    (isBiframeWithBounds_self_iff_isHilbertFrame (isHilbertFrame_iff.mp h).2.1).mpr h⟩⟩
  by_cases hnt : Nontrivial H
  · exact ⟨A, B, (isBiframeWithBounds_self_iff_isHilbertFrame h.le).mp h⟩
  · rw [not_nontrivial_iff_subsingleton] at hnt
    exact ⟨1, 1, isHilbertFrame_iff.mpr ⟨zero_lt_one, le_rfl, fun x ↦ by
      simp [Subsingleton.elim x 0]⟩⟩

/-- `(f, f)` is a Parseval biframe if and only if `f` is a Parseval frame. -/
theorem isParsevalBiframe_self_iff_isParsevalFrame :
    IsParsevalBiframe 𝕜 f f ↔ IsParsevalFrame 𝕜 f := by
  rw [isParsevalBiframe_iff, isParsevalFrame_iff]
  exact isBiframeWithBounds_self_iff_isHilbertFrame le_rfl

/-- Every `HilbertBasis` forms a Parseval biframe with itself. -/
theorem hilbertBasis_isParsevalBiframe (e : HilbertBasis ι 𝕜 H) :
    IsParsevalBiframe 𝕜 e e :=
  isParsevalBiframe_self_iff_isParsevalFrame.mpr e.isParsevalFrame

/-- Every `HilbertBasis` forms a biframe with itself. -/
theorem hilbertBasis_isBiframe (e : HilbertBasis ι 𝕜 H) : IsBiframe 𝕜 e e :=
  (hilbertBasis_isParsevalBiframe e).isBiframe

/-- If `(F, F)` is a biframe for `H`, then `F` is a frame for `H`. -/
theorem remark_3_1_i (h : IsBiframe 𝕜 f f) : ∃ A B : ℝ, IsHilbertFrame 𝕜 f A B :=
  isBiframe_self_iff_isHilbertFrame.mp h

/-- If `(F, U ∘ F)` is a biframe for `U ∈ GL(H)`, then `F` is a `U`-controlled frame for `H`. -/
theorem remark_3_1_ii {U : H →L[𝕜] H} (hU : IsUnit U)
    (h : IsBiframe 𝕜 f (fun i ↦ U (f i))) : IsUControlledFrame 𝕜 U f :=
  ⟨hU, h⟩

/-- If `(T ∘ F, U ∘ F)` is a biframe for `T, U ∈ GL(H)`, then `F` is a `(T, U)`-controlled frame
for `H`. -/
theorem remark_3_1_iii {T U : H →L[𝕜] H} (hT : IsUnit T) (hU : IsUnit U)
    (h : IsBiframe 𝕜 (fun i ↦ T (f i)) (fun i ↦ U (f i))) : IsTUControlledFrame 𝕜 T U f :=
  ⟨hT, hU, h⟩

/-- Equivalence of `IsBiframeWithBounds` under index reparametrization `σ : ι' ≃ ι`. -/
theorem isBiframeWithBounds_comp_equiv_iff {ι' : Type*} (σ : ι' ≃ ι) :
    IsBiframeWithBounds 𝕜 (f ∘ σ) (g ∘ σ) A B ↔ IsBiframeWithBounds 𝕜 f g A B := by
  simp only [isBiframeWithBounds_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun x ↦
    exists_congr fun S ↦ and_congr_left fun _ ↦ ?_
  exact σ.hasSum_iff (f := fun i ↦ ⟪f i, x⟫_𝕜 * ⟪x, g i⟫_𝕜)

/-- Equivalence of `IsBiframe` under index reparametrization `σ : ι' ≃ ι`. -/
theorem isBiframe_comp_equiv_iff {ι' : Type*} (σ : ι' ≃ ι) :
    IsBiframe 𝕜 (f ∘ σ) (g ∘ σ) ↔ IsBiframe 𝕜 f g :=
  exists_congr fun _ ↦ exists_congr fun _ ↦ isBiframeWithBounds_comp_equiv_iff σ

/-- Equivalence of `IsParsevalBiframe` under index reparametrization `σ : ι' ≃ ι`. -/
theorem isParsevalBiframe_comp_equiv_iff {ι' : Type*} (σ : ι' ≃ ι) :
    IsParsevalBiframe 𝕜 (f ∘ σ) (g ∘ σ) ↔ IsParsevalBiframe 𝕜 f g :=
  isBiframeWithBounds_comp_equiv_iff σ

/-- Invariance of `IsBiframeWithBounds` under a surjective linear isometry `e : H ≃ₗᵢ[𝕜] H'`. -/
theorem isBiframeWithBounds_map_linearIsometryEquiv_iff {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace 𝕜 H'] (e : H ≃ₗᵢ[𝕜] H') :
    IsBiframeWithBounds 𝕜 (fun i ↦ e (f i)) (fun i ↦ e (g i)) A B ↔
      IsBiframeWithBounds 𝕜 f g A B := by
  simp only [isBiframeWithBounds_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  refine ⟨fun h x ↦ ?_, fun h y ↦ ?_⟩
  · simpa [e.inner_map_map, e.norm_map] using h (e x)
  · have hxy := h (e.symm y)
    simpa [e.inner_map_map, e.apply_symm_apply, e.symm.norm_map,
      show ∀ u : H, ⟪e u, y⟫_𝕜 = ⟪u, e.symm y⟫_𝕜 from fun u ↦ by
        simpa using e.inner_map_map u (e.symm y),
      show ∀ u : H, ⟪y, e u⟫_𝕜 = ⟪e.symm y, u⟫_𝕜 from fun u ↦ by
        simpa using e.inner_map_map (e.symm y) u] using hxy

/-- Invariance of `IsBiframe` under a surjective linear isometry `e : H ≃ₗᵢ[𝕜] H'`. -/
theorem isBiframe_map_linearIsometryEquiv_iff {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace 𝕜 H'] (e : H ≃ₗᵢ[𝕜] H') :
    IsBiframe 𝕜 (fun i ↦ e (f i)) (fun i ↦ e (g i)) ↔ IsBiframe 𝕜 f g :=
  exists_congr fun _ ↦ exists_congr fun _ ↦ isBiframeWithBounds_map_linearIsometryEquiv_iff e

end BiframeAPI

/-! ### Bounded sum operator, pair-frame bridge, and CFC factorization -/

section SumOperatorAndRpow

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H]

private lemma exists_clm_of_forall_summable {f g : ι → H}
    (hsum : ∀ x : H, Summable (fun i ↦ ⟪f i, x⟫_𝕜 • g i)) :
    ∃ S : H →L[𝕜] H, ∀ x : H, HasSum (fun i ↦ ⟪f i, x⟫_𝕜 • g i) (S x) := by
  classical
  let Tfun : H →ₗ[𝕜] H :=
    { toFun := fun x ↦ ∑' i, ⟪f i, x⟫_𝕜 • g i
      map_add' := fun x y ↦ by
        simp_rw [inner_add_right, add_smul]
        exact (hsum x).tsum_add (hsum y)
      map_smul' := fun c x ↦ by
        simp only [RingHom.id_apply, inner_smul_right]
        have hs : HasSum (fun i ↦ (c * ⟪f i, x⟫_𝕜) • g i) (c • ∑' i, ⟪f i, x⟫_𝕜 • g i) := by
          simpa only [smul_smul] using (hsum x).hasSum.const_smul c
        exact hs.tsum_eq }
  let Ts : Finset ι → H →L[𝕜] H := fun s ↦
    ∑ i ∈ s, ContinuousLinearMap.smulRight (innerSL 𝕜 (f i)) (g i)
  have hTs_apply : ∀ s x, Ts s x = ∑ i ∈ s, ⟪f i, x⟫_𝕜 • g i := fun s x ↦ by
    simp [Ts]
  have hpt : ∀ x : H, ∃ C : ℝ, ∀ s : Finset ι, ‖Ts s x‖ ≤ C := fun x ↦ by
    have ht : Tendsto (fun s : Finset ι ↦ Ts s x) atTop (𝓝 (Tfun x)) := by
      have ht0 : Tendsto (fun s : Finset ι ↦ ∑ i ∈ s, ⟪f i, x⟫_𝕜 • g i) atTop (𝓝 (Tfun x)) :=
        (hsum x).hasSum
      exact ht0.congr fun s ↦ (hTs_apply s x).symm
    obtain ⟨s₀, hs₀⟩ := Metric.tendsto_atTop.mp ht 1 zero_lt_one
    refine ⟨(∑ i ∈ s₀, ‖⟪f i, x⟫_𝕜 • g i‖) + 2, fun s ↦ ?_⟩
    have hsplit : Ts s x = Ts (s ∩ s₀) x + (Ts (s₀ ∪ s) x - Ts s₀ x) := by
      simp only [hTs_apply]
      have h1 : s = (s ∩ s₀) ∪ (s \ s₀) := by ext i; simp
      have h2 : s₀ ∪ s = s₀ ∪ (s \ s₀) := by ext i; simp
      have hd1 : Disjoint (s ∩ s₀) (s \ s₀) := Finset.disjoint_left.mpr fun i hi1 hi2 ↦
        (Finset.mem_sdiff.mp hi2).2 (Finset.mem_inter.mp hi1).2
      have hd2 : Disjoint s₀ (s \ s₀) := Finset.disjoint_left.mpr fun i hi1 hi2 ↦
        (Finset.mem_sdiff.mp hi2).2 hi1
      conv_lhs => rw [h1, Finset.sum_union hd1]
      rw [h2, Finset.sum_union hd2, add_sub_cancel_left]
    have ha : ‖Ts (s ∩ s₀) x‖ ≤ ∑ i ∈ s₀, ‖⟪f i, x⟫_𝕜 • g i‖ := by
      rw [hTs_apply]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg
        Finset.inter_subset_right fun _ _ _ ↦ norm_nonneg _)
    have hb : ‖Ts (s₀ ∪ s) x - Ts s₀ x‖ ≤ 2 := by
      have d1 : ‖Ts (s₀ ∪ s) x - Tfun x‖ < 1 := by
        simpa [dist_eq_norm] using hs₀ (s₀ ∪ s) Finset.subset_union_left
      have d2 : ‖Ts s₀ x - Tfun x‖ < 1 := by
        simpa [dist_eq_norm] using hs₀ s₀ le_rfl
      rw [← sub_sub_sub_cancel_right (Ts (s₀ ∪ s) x) (Ts s₀ x) (Tfun x)]
      exact (norm_sub_le _ _).trans (by linarith)
    exact (hsplit ▸ norm_add_le _ _).trans (add_le_add ha hb)
  obtain ⟨C, hC⟩ := banach_steinhaus hpt
  refine ⟨Tfun.mkContinuous C fun x ↦ ?_, fun x ↦ (hsum x).hasSum⟩
  have ht : Tendsto (fun s : Finset ι ↦ ‖Ts s x‖) atTop (𝓝 ‖Tfun x‖) := by
    have ht0 : Tendsto (fun s : Finset ι ↦ ∑ i ∈ s, ⟪f i, x⟫_𝕜 • g i) atTop (𝓝 (Tfun x)) :=
      (hsum x).hasSum
    exact (ht0.congr fun s ↦ (hTs_apply s x).symm).norm
  exact le_of_tendsto ht (Eventually.of_forall fun s ↦
    (Ts s).le_opNorm x |>.trans (mul_le_mul_of_nonneg_right (hC s) (norm_nonneg x)))

/-- Given families `f, g : ι → H` such that `i ↦ ⟪f i, x⟫_𝕜 • g i` is unconditionally summable
for every `x : H`, builds the bounded linear operator `x ↦ ∑' i, ⟪f i, x⟫_𝕜 • g i` via the
Uniform Boundedness Principle. -/
noncomputable def biframeSumCLM {f g : ι → H}
    (hsum : ∀ x : H, Summable (fun i ↦ ⟪f i, x⟫_𝕜 • g i)) : H →L[𝕜] H :=
  (exists_clm_of_forall_summable hsum).choose

/-- Unconditional series convergence to `biframeSumCLM hsum x`. -/
theorem hasSum_biframeSumCLM {f g : ι → H}
    (hsum : ∀ x : H, Summable (fun i ↦ ⟪f i, x⟫_𝕜 • g i)) (x : H) :
    HasSum (fun i ↦ ⟪f i, x⟫_𝕜 • g i) (biframeSumCLM hsum x) :=
  (exists_clm_of_forall_summable hsum).choose_spec x

/-- Pointwise evaluation of `biframeSumCLM`. -/
@[simp]
theorem biframeSumCLM_apply {f g : ι → H}
    (hsum : ∀ x : H, Summable (fun i ↦ ⟪f i, x⟫_𝕜 • g i)) (x : H) :
    biframeSumCLM hsum x = ∑' i, ⟪f i, x⟫_𝕜 • g i :=
  (hasSum_biframeSumCLM hsum x).tsum_eq.symm

/-- Pointwise unconditional convergence and bijectivity of the sum operator characterize
`IsPairFrame` on a complete Hilbert space. -/
theorem isPairFrame_iff_forall_summable_and_bijective {f g : ι → H} :
    IsPairFrame 𝕜 f g ↔
      (∀ x : H, Summable (fun i ↦ ⟪f i, x⟫_𝕜 • g i)) ∧
        Function.Bijective (fun x : H ↦ ∑' i, ⟪f i, x⟫_𝕜 • g i) := by
  refine ⟨fun ⟨S, hS, hsum⟩ ↦ ⟨fun x ↦ (hsum x).summable, ?_⟩, fun ⟨hsum, hbij⟩ ↦ ?_⟩
  · have hfun : (fun x : H ↦ ∑' i, ⟪f i, x⟫_𝕜 • g i) = S := funext fun x ↦ (hsum x).tsum_eq
    rw [hfun]
    exact ContinuousLinearMap.isUnit_iff_bijective.mp hS
  · have hfun : (fun x : H ↦ ∑' i, ⟪f i, x⟫_𝕜 • g i) = biframeSumCLM hsum :=
      funext fun x ↦ (biframeSumCLM_apply hsum x).symm
    rw [hfun] at hbij
    exact ⟨biframeSumCLM hsum, ContinuousLinearMap.isUnit_iff_bijective.mpr hbij,
      hasSum_biframeSumCLM hsum⟩

/-- Operator factorization via real fractional powers on a complex Hilbert space: for strictly
positive operators `S₁, S₂ ∈ GL^+(H)` and exponents `p + q = 1`, `r + t = 1`,
`S₂ = V ∘L S₁ ∘L U†` if and only if there exist `W, T : H →L[ℂ] H` with `T ∘L W† = 1`,
`U = S₂ ^ r ∘L W ∘L S₁ ^ (-p)`, and `V = S₂ ^ t ∘L T ∘L S₁ ^ (-q)`. -/
theorem prop_4_rpow_factorization {H' : Type*} [NormedAddCommGroup H']
    [InnerProductSpace ℂ H'] [CompleteSpace H'] {S₁ S₂ U V : H' →L[ℂ] H'}
    (hS₁ : IsStrictlyPositive S₁) (hS₂ : IsStrictlyPositive S₂) {p q r t : ℝ}
    (hrt : r + t = 1) (hpq : p + q = 1) :
    S₂ = V ∘L S₁ ∘L U.adjoint ↔
      ∃ W T : H' →L[ℂ] H', T ∘L W.adjoint = 1 ∧
        U = (S₂ ^ r) ∘L W ∘L (S₁ ^ (-p)) ∧
        V = (S₂ ^ t) ∘L T ∘L (S₁ ^ (-q)) := by
  have hadj_rpow : ∀ (S : H' →L[ℂ] H') (x : ℝ), (S ^ x).adjoint = S ^ x := fun S x ↦
    (ContinuousLinearMap.nonneg_iff_isPositive.mp CFC.rpow_nonneg).isSelfAdjoint.adjoint_eq
  refine ⟨fun hEq ↦ ?_, fun ⟨W, T, hTW, hU, hV⟩ ↦ ?_⟩
  · refine ⟨(S₂ ^ (-r)) ∘L U ∘L (S₁ ^ p), (S₂ ^ (-t)) ∘L V ∘L (S₁ ^ q), ?_, ?_, ?_⟩
    · have hpq' : q + p = 1 := add_comm p q ▸ hpq
      have hS1_mid : (S₁ ^ q) * (S₁ ^ p) = S₁ := by
        rw [← CFC.rpow_add hS₁.isUnit, hpq', CFC.rpow_one S₁ hS₁.nonneg]
      have hS2_mid : (S₂ ^ (-t)) * S₂ * (S₂ ^ (-r)) = 1 := by
        nth_rw 2 [← CFC.rpow_one S₂ hS₂.nonneg]
        rw [← CFC.rpow_add hS₂.isUnit, ← CFC.rpow_add hS₂.isUnit,
          show -t + 1 + -r = 0 from by linarith, CFC.rpow_zero S₂ hS₂.nonneg]
      simp only [ContinuousLinearMap.adjoint_comp, hadj_rpow]
      simp only [← ContinuousLinearMap.mul_def, mul_assoc]
      calc _
          = (S₂ ^ (-t)) * (V * ((S₁ ^ q) * (S₁ ^ p)) * U.adjoint) * (S₂ ^ (-r)) := by
              simp only [mul_assoc]
        _ = (S₂ ^ (-t)) * (V * S₁ * U.adjoint) * (S₂ ^ (-r)) := by rw [hS1_mid]
        _ = (S₂ ^ (-t)) * S₂ * (S₂ ^ (-r)) := by
              have hEq' : S₂ = V * S₁ * U.adjoint := by
                simpa only [← ContinuousLinearMap.mul_def, mul_assoc] using hEq
              rw [← hEq']
        _ = 1 := hS2_mid
    · have hr2 : (S₂ ^ r) * (S₂ ^ (-r)) = 1 := CFC.rpow_mul_rpow_neg r hS₂
      have hp1 : (S₁ ^ p) * (S₁ ^ (-p)) = 1 := CFC.rpow_mul_rpow_neg p hS₁
      simp only [← ContinuousLinearMap.mul_def]
      calc U = 1 * U * 1 := by rw [one_mul, mul_one]
        _ = ((S₂ ^ r) * (S₂ ^ (-r))) * U * ((S₁ ^ p) * (S₁ ^ (-p))) := by rw [hr2, hp1]
        _ = (S₂ ^ r) * (((S₂ ^ (-r)) * (U * (S₁ ^ p))) * (S₁ ^ (-p))) := by
              simp only [mul_assoc]
    · have ht2 : (S₂ ^ t) * (S₂ ^ (-t)) = 1 := CFC.rpow_mul_rpow_neg t hS₂
      have hq1 : (S₁ ^ q) * (S₁ ^ (-q)) = 1 := CFC.rpow_mul_rpow_neg q hS₁
      simp only [← ContinuousLinearMap.mul_def]
      calc V = 1 * V * 1 := by rw [one_mul, mul_one]
        _ = ((S₂ ^ t) * (S₂ ^ (-t))) * V * ((S₁ ^ q) * (S₁ ^ (-q))) := by rw [ht2, hq1]
        _ = (S₂ ^ t) * (((S₂ ^ (-t)) * (V * (S₁ ^ q))) * (S₁ ^ (-q))) := by
              simp only [mul_assoc]
  · rw [hU, hV]
    have hS1_mid : (S₁ ^ (-q)) * S₁ * (S₁ ^ (-p)) = 1 := by
      nth_rw 2 [← CFC.rpow_one S₁ hS₁.nonneg]
      rw [← CFC.rpow_add hS₁.isUnit, ← CFC.rpow_add hS₁.isUnit,
        show -q + 1 + -p = 0 from by linarith, CFC.rpow_zero S₁ hS₁.nonneg]
    have hS2_mid : (S₂ ^ t) * (S₂ ^ r) = S₂ := by
      rw [← CFC.rpow_add hS₂.isUnit, add_comm t r, hrt, CFC.rpow_one S₂ hS₂.nonneg]
    symm
    simp only [ContinuousLinearMap.adjoint_comp, hadj_rpow]
    simp only [← ContinuousLinearMap.mul_def, mul_assoc]
    calc _
        = (S₂ ^ t) * (T * ((S₁ ^ (-q)) * S₁ * (S₁ ^ (-p))) * W.adjoint) * (S₂ ^ r) := by
            simp only [mul_assoc]
      _ = (S₂ ^ t) * (T * W.adjoint) * (S₂ ^ r) := by rw [hS1_mid, mul_one]
      _ = S₂ := by
            have hTW' : T * W.adjoint = 1 := hTW
            rw [hTW', mul_one, hS2_mid]

end SumOperatorAndRpow

/-! ### Weak-to-norm unconditional convergence and biframe operator existence -/

section WeakToNormSummable

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

private lemma sum_sign_fin_norm_sq (M : ℕ) (w : Fin M → H) :
    (∑ σ : Fin M → Bool,
        ‖∑ m : Fin M, (if σ m then (1 : 𝕜) else -1) • w m‖ ^ 2) =
      (2 : ℝ) ^ M * ∑ m : Fin M, ‖w m‖ ^ 2 := by
  induction M with
  | zero => simp
  | succ M ih =>
    let hequiv : Bool × (Fin M → Bool) ≃ (Fin (M + 1) → Bool) :=
      { toFun := fun p ↦ Fin.cons (α := fun _ ↦ Bool) p.1 p.2
        invFun := fun σ ↦ (σ 0, Fin.tail σ)
        left_inv := fun ⟨_, _⟩ ↦ by ext <;> rfl
        right_inv := fun σ ↦ by ext i; refine Fin.cases rfl (fun _ ↦ rfl) i }
    let gsum : Bool × (Fin M → Bool) → ℝ := fun p ↦
      ‖∑ m : Fin (M + 1),
        (if Fin.cons (α := fun _ ↦ Bool) p.1 p.2 m then (1 : 𝕜) else -1) • w m‖ ^ 2
    rw [← Fintype.sum_equiv hequiv gsum _ fun _ ↦ rfl]
    dsimp only [gsum]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool]
    have hcons (b : Bool) (σ' : Fin M → Bool) :
        (∑ m : Fin (M + 1),
            (if Fin.cons (α := fun _ ↦ Bool) b σ' m then (1 : 𝕜) else -1) • w m) =
          (if b then (1 : 𝕜) else -1) • w 0 +
            ∑ j : Fin M, (if σ' j then (1 : 𝕜) else -1) • w j.succ := by
      rw [Fin.sum_univ_succ]; rfl
    simp_rw [hcons]
    simp only [↓reduceIte, Bool.false_eq_true, one_smul, neg_one_smul]
    have hpair (σ' : Fin M → Bool) :
        ‖w 0 + ∑ j : Fin M, (if σ' j then (1 : 𝕜) else -1) • w j.succ‖ ^ 2 +
          ‖-w 0 + ∑ j : Fin M, (if σ' j then (1 : 𝕜) else -1) • w j.succ‖ ^ 2 =
          2 * ‖w 0‖ ^ 2 +
            2 * ‖∑ j : Fin M, (if σ' j then (1 : 𝕜) else -1) • w j.succ‖ ^ 2 := by
      have hp := parallelogram_law_with_norm 𝕜
        (∑ j : Fin M, (if σ' j then (1 : 𝕜) else -1) • w j.succ) (w 0)
      rw [add_comm _ (w 0), sub_eq_neg_add] at hp
      linarith
    have hsum_pair :
        (∑ σ' : Fin M → Bool,
          ‖w 0 + ∑ j : Fin M, (if σ' j then (1 : 𝕜) else -1) • w j.succ‖ ^ 2) +
          (∑ σ' : Fin M → Bool,
            ‖-w 0 + ∑ j : Fin M, (if σ' j then (1 : 𝕜) else -1) • w j.succ‖ ^ 2) =
          ∑ σ' : Fin M → Bool,
            (2 * ‖w 0‖ ^ 2 +
              2 * ‖∑ j : Fin M, (if σ' j then (1 : 𝕜) else -1) • w j.succ‖ ^ 2) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun σ' _ ↦ hpair σ'
    rw [hsum_pair, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
      Nat.cast_ofNat, ← Finset.mul_sum, ih (fun j ↦ w j.succ), Fin.sum_univ_succ, pow_succ']
    ring

/-- In a complete Hilbert space, every weakly unconditionally summable family (`∀ y, Summable
fun i ↦ ‖⟪y, v i⟫_𝕜‖`) is norm unconditionally summable (`Summable v`). -/
theorem summable_of_forall_inner_norm_summable [CompleteSpace H] {v : ι → H}
    (hv : ∀ y : H, Summable (fun i ↦ ‖⟪y, v i⟫_𝕜‖)) : Summable v := by
  classical
  let T : Finset ι × (ι → Bool) → H →L[𝕜] 𝕜 := fun p ↦
    ∑ i ∈ p.1, (if p.2 i then (1 : 𝕜) else -1) • innerSL 𝕜 (v i)
  have hT_norm : ∀ p (y : H), ‖T p y‖ ≤ ∑' i, ‖⟪y, v i⟫_𝕜‖ := fun p y ↦ by
    calc ‖T p y‖ = ‖∑ i ∈ p.1, ((if p.2 i then (1 : 𝕜) else -1) • innerSL 𝕜 (v i)) y‖ := by
          simp [T, sum_apply]
      _ ≤ ∑ i ∈ p.1, ‖((if p.2 i then (1 : 𝕜) else -1) • innerSL 𝕜 (v i)) y‖ := norm_sum_le _ _
      _ = ∑ i ∈ p.1, ‖⟪y, v i⟫_𝕜‖ := Finset.sum_congr rfl fun i _ ↦ by
          simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, norm_mul, norm_inner_symm]
          split_ifs <;> simp
      _ ≤ ∑' i, ‖⟪y, v i⟫_𝕜‖ := (hv y).sum_le_tsum p.1 fun _ _ ↦ norm_nonneg _
  obtain ⟨C₀, hC₀⟩ := banach_steinhaus fun y ↦ ⟨∑' i, ‖⟪y, v i⟫_𝕜‖, fun p ↦ hT_norm p y⟩
  set C : ℝ := max C₀ 0
  have hC_nonneg : 0 ≤ C := le_max_right _ _
  have hC_bound : ∀ (s : Finset ι) (ε : ι → Bool),
      ‖∑ i ∈ s, (if ε i then (1 : 𝕜) else -1) • v i‖ ≤ C := fun s ε ↦ by
    set w : H := ∑ i ∈ s, (if ε i then (1 : 𝕜) else -1) • v i
    by_cases hw : w = 0
    · rw [hw, norm_zero]; exact hC_nonneg
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have hinner : ⟪w, w⟫_𝕜 = T (s, ε) w := by
      simp only [w, T, sum_apply, smul_apply, innerSL_apply_apply, sum_inner, inner_smul_left]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs <;> simp
    have hsq : ‖w‖ * ‖w‖ ≤ C * ‖w‖ := by
      calc ‖w‖ * ‖w‖ = ‖⟪w, w⟫_𝕜‖ := by rw [inner_self_eq_norm_sq_to_K]; simp [sq]
        _ = ‖T (s, ε) w‖ := by rw [hinner]
        _ ≤ ‖T (s, ε)‖ * ‖w‖ := (T (s, ε)).le_opNorm w
        _ ≤ C * ‖w‖ := mul_le_mul_of_nonneg_right ((hC₀ (s, ε)).trans (le_max_left _ _)) hw_pos.le
    exact le_of_mul_le_mul_right hsq hw_pos
  by_contra hnot
  rw [summable_iff_vanishing_norm] at hnot
  push Not at hnot
  obtain ⟨δ, hδ, hstep⟩ := hnot
  let chain : ℕ → Finset ι × Finset ι := Nat.rec
    ⟨(hstep ∅).choose, (hstep ∅).choose⟩
    fun _ p ↦ let nxt := (hstep p.2).choose; ⟨nxt, p.2 ∪ nxt⟩
  have hchain_sub : ∀ k m : ℕ, k ≤ m → (chain k).1 ⊆ (chain m).2 := by
    intro k m hkm
    induction m with
    | zero =>
      obtain rfl := Nat.le_zero.mp hkm
      exact Finset.Subset.rfl
    | succ m ih =>
      rcases Nat.lt_or_eq_of_le hkm with hlt | rfl
      · exact (ih (Nat.lt_succ_iff.mp hlt)).trans Finset.subset_union_left
      · exact Finset.subset_union_right
  have hchain_disj : ∀ m n : ℕ, m < n → Disjoint (chain m).1 (chain n).1 := by
    intro m n hmn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hmn
    have hd : Disjoint (chain (m + k + 1)).1 (chain (m + k)).2 :=
      (hstep (chain (m + k)).2).choose_spec.1
    exact hd.symm.mono_left (hchain_sub m (m + k) (by omega))
  have hchain_norm : ∀ m : ℕ, δ ≤ ‖∑ i ∈ (chain m).1, v i‖ := fun m ↦ by
    cases m with
    | zero => exact (hstep ∅).choose_spec.2
    | succ m => exact (hstep (chain m).2).choose_spec.2
  have hM_bound : ∀ M : ℕ, (M : ℝ) * δ ^ 2 ≤ C ^ 2 := fun M ↦ by
    let w : Fin M → H := fun m ↦ ∑ i ∈ (chain m.1).1, v i
    have havg : (2 : ℝ) ^ M * ∑ m : Fin M, ‖w m‖ ^ 2 ≤ (2 : ℝ) ^ M * C ^ 2 := by
      rw [← sum_sign_fin_norm_sq (𝕜 := 𝕜) M w]
      calc (∑ σ : Fin M → Bool, ‖∑ m : Fin M, (if σ m then (1 : 𝕜) else -1) • w m‖ ^ 2)
          ≤ ∑ _σ : Fin M → Bool, C ^ 2 := Finset.sum_le_sum fun σ _ ↦ ?_
        _ = (2 : ℝ) ^ M * C ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
              Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      · let s : Finset ι := Finset.univ.biUnion fun m : Fin M ↦ (chain m.1).1
        let ε : ι → Bool := fun i ↦
          if h : ∃ m : Fin M, i ∈ (chain m.1).1 then σ h.choose else true
        have hdisjFin : ∀ {m₁ m₂ : Fin M},
            m₁ ≠ m₂ → Disjoint (chain m₁.1).1 (chain m₂.1).1 := fun {m₁ m₂} hne ↦ by
          rcases lt_trichotomy m₁.1 m₂.1 with hlt | heq | hgt
          · exact hchain_disj _ _ hlt
          · exact (hne (Fin.ext heq)).elim
          · exact (hchain_disj _ _ hgt).symm
        have heq_sum :
            (∑ m : Fin M, (if σ m then (1 : 𝕜) else -1) • w m) =
              ∑ i ∈ s, (if ε i then (1 : 𝕜) else -1) • v i := by
          rw [Finset.sum_biUnion (fun m₁ _ m₂ _ hne ↦ hdisjFin hne)]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have hex : ∃ m' : Fin M, i ∈ (chain m'.1).1 := ⟨m, hi⟩
          have hchoose : hex.choose = m := by
            by_contra hne
            exact Finset.disjoint_left.mp (hdisjFin hne) hex.choose_spec hi
          simp [ε, hex, hchoose]
        rw [heq_sum]
        exact pow_le_pow_left₀ (norm_nonneg _) (hC_bound s ε) 2
    have hsum_w : ∑ m : Fin M, ‖w m‖ ^ 2 ≤ C ^ 2 :=
      le_of_mul_le_mul_left havg (by positivity)
    have hMδ : (M : ℝ) * δ ^ 2 ≤ ∑ m : Fin M, ‖w m‖ ^ 2 := by
      calc (M : ℝ) * δ ^ 2 = ∑ _m : Fin M, δ ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ ∑ m : Fin M, ‖w m‖ ^ 2 := Finset.sum_le_sum fun m _ ↦
            pow_le_pow_left₀ hδ.le (hchain_norm m.1) 2
    exact hMδ.trans hsum_w
  obtain ⟨M, hM⟩ := exists_nat_gt (C ^ 2 / δ ^ 2)
  have hlt : C ^ 2 < (M : ℝ) * δ ^ 2 := (div_lt_iff₀ (sq_pos_of_pos hδ)).mp hM
  linarith [hM_bound M]

private lemma abs_mul_le_polarization_real (p₁ p₂ q₁ q₂ : ℝ) :
    |p₁ * q₂| ≤ |p₁ * q₁| + |p₂ * q₂| +
      (1 / 2 : ℝ) * |(p₁ + p₂) * (q₁ + q₂)| +
      (1 / 2 : ℝ) * |(p₁ - p₂) * (q₁ - q₂)| := by
  have hbrahma : (p₁ * q₂) ^ 2 ≤ (p₁ * q₁ - p₂ * q₂) ^ 2 + (p₁ * q₂ + p₂ * q₁) ^ 2 := by
    have hid : (p₁ * q₁ - p₂ * q₂) ^ 2 + (p₁ * q₂ + p₂ * q₁) ^ 2 =
        (p₁ ^ 2 + p₂ ^ 2) * (q₁ ^ 2 + q₂ ^ 2) := by ring
    rw [hid]
    nlinarith [sq_nonneg (p₁ * q₁), sq_nonneg (p₂ * q₁), sq_nonneg (p₁ * q₂), sq_nonneg (p₂ * q₂)]
  have h1 : |p₁ * q₁ - p₂ * q₂| ≤ |p₁ * q₁| + |p₂ * q₂| := abs_sub _ _
  have h2 : |p₁ * q₂ + p₂ * q₁| ≤
      (1 / 2 : ℝ) * |(p₁ + p₂) * (q₁ + q₂)| + (1 / 2 : ℝ) * |(p₁ - p₂) * (q₁ - q₂)| := by
    have heq : p₁ * q₂ + p₂ * q₁ =
        (1 / 2 : ℝ) * ((p₁ + p₂) * (q₁ + q₂) - (p₁ - p₂) * (q₁ - q₂)) := by ring
    rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith [abs_sub ((p₁ + p₂) * (q₁ + q₂)) ((p₁ - p₂) * (q₁ - q₂))]
  have hsum_sq : (p₁ * q₂) ^ 2 ≤
      (|p₁ * q₁| + |p₂ * q₂| + (1 / 2 : ℝ) * |(p₁ + p₂) * (q₁ + q₂)| +
        (1 / 2 : ℝ) * |(p₁ - p₂) * (q₁ - q₂)|) ^ 2 := by
    calc (p₁ * q₂) ^ 2 ≤ |p₁ * q₁ - p₂ * q₂| ^ 2 + |p₁ * q₂ + p₂ * q₁| ^ 2 := by
          simpa only [sq_abs] using hbrahma
      _ ≤ (|p₁ * q₁| + |p₂ * q₂|) ^ 2 +
          ((1 / 2 : ℝ) * |(p₁ + p₂) * (q₁ + q₂)| + (1 / 2 : ℝ) * |(p₁ - p₂) * (q₁ - q₂)|) ^ 2 :=
          add_le_add (pow_le_pow_left₀ (abs_nonneg _) h1 2)
            (pow_le_pow_left₀ (abs_nonneg _) h2 2)
      _ ≤ (|p₁ * q₁| + |p₂ * q₂| +
          ((1 / 2 : ℝ) * |(p₁ + p₂) * (q₁ + q₂)| +
            (1 / 2 : ℝ) * |(p₁ - p₂) * (q₁ - q₂)|)) ^ 2 := by
          nlinarith [abs_nonneg (p₁ * q₁), abs_nonneg (p₂ * q₂),
            abs_nonneg ((p₁ + p₂) * (q₁ + q₂)), abs_nonneg ((p₁ - p₂) * (q₁ - q₂))]
      _ = _ := by ring
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hsum_sq⟩

/-- If `i ↦ ⟪f i, z⟫_𝕜 * ⟪z, g i⟫_𝕜` is unconditionally summable for every `z : H`, then the
mixed scalar series `i ↦ ‖⟪f i, x⟫_𝕜 * ⟪y, g i⟫_𝕜‖` is summable for all `x, y : H`. -/
theorem biframe_summable_mixed {f g : ι → H}
    (hdiag : ∀ z : H, Summable (fun i ↦ ⟪f i, z⟫_𝕜 * ⟪z, g i⟫_𝕜)) (x y : H) :
    Summable (fun i ↦ ‖⟪f i, x⟫_𝕜 * ⟪y, g i⟫_𝕜‖) := by
  have hdiag_norm : ∀ z : H, Summable (fun i ↦ ‖⟪f i, z⟫_𝕜 * ⟪z, g i⟫_𝕜‖) := fun z ↦
    summable_norm_iff.mpr (hdiag z)
  by_cases hI : (RCLike.I : 𝕜) = 0
  · have hre_eq : ∀ c : 𝕜, (RCLike.re c : 𝕜) = c := fun c ↦ by
      conv_rhs => rw [← RCLike.re_add_im c]
      simp [hI]
    have hre_norm : ∀ c : 𝕜, ‖c‖ = |RCLike.re c| := fun c ↦ by
      conv_lhs => rw [← hre_eq c]
      rw [RCLike.norm_ofReal]
    have hre_mul : ∀ a b : 𝕜, RCLike.re (a * b) = RCLike.re a * RCLike.re b := fun a b ↦ by
      conv_lhs => rw [← hre_eq a, ← hre_eq b]
      rw [← RCLike.ofReal_mul, RCLike.ofReal_re]
    have hbound : Summable (fun i ↦
        ‖⟪f i, x⟫_𝕜 * ⟪x, g i⟫_𝕜‖ + ‖⟪f i, y⟫_𝕜 * ⟪y, g i⟫_𝕜‖ +
          (1 / 2 : ℝ) * ‖⟪f i, x + y⟫_𝕜 * ⟪x + y, g i⟫_𝕜‖ +
          (1 / 2 : ℝ) * ‖⟪f i, x - y⟫_𝕜 * ⟪x - y, g i⟫_𝕜‖) :=
      (((hdiag_norm x).add (hdiag_norm y)).add
        (Summable.const_smul (1 / 2 : ℝ) (hdiag_norm (x + y)))).add
        (Summable.const_smul (1 / 2 : ℝ) (hdiag_norm (x - y)))
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun i ↦ ?_) hbound
    simp only [hre_norm, hre_mul, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      map_add, map_sub]
    exact abs_mul_le_polarization_real (RCLike.re ⟪f i, x⟫_𝕜) (RCLike.re ⟪f i, y⟫_𝕜)
      (RCLike.re ⟪x, g i⟫_𝕜) (RCLike.re ⟪y, g i⟫_𝕜)
  · have hI2 : (RCLike.I : 𝕜) * (RCLike.I : 𝕜) = -1 := RCLike.I_mul_I_of_ne_zero hI
    let q : H → ι → 𝕜 := fun z i ↦ ⟪f i, z⟫_𝕜 * ⟪z, g i⟫_𝕜
    have hpol : ∀ i : ι, (4 : 𝕜) * (⟪f i, x⟫_𝕜 * ⟪y, g i⟫_𝕜) =
        q (x + y) i - q (x - y) i + (RCLike.I : 𝕜) * (q (x + (RCLike.I : 𝕜) • y) i -
          q (x - (RCLike.I : 𝕜) • y) i) := fun i ↦ by
      have hexp : (4 : 𝕜) * (⟪f i, x⟫_𝕜 * ⟪y, g i⟫_𝕜) =
          q (x + y) i - q (x - y) i + (RCLike.I : 𝕜) * (q (x + (RCLike.I : 𝕜) • y) i -
            q (x - (RCLike.I : 𝕜) • y) i) -
            2 * ((RCLike.I : 𝕜) * (RCLike.I : 𝕜) + 1) *
              (⟪f i, y⟫_𝕜 * ⟪x, g i⟫_𝕜 - ⟪f i, x⟫_𝕜 * ⟪y, g i⟫_𝕜) := by
        simp only [q, inner_add_right, inner_add_left, inner_sub_right, inner_sub_left,
          inner_smul_right, inner_smul_left, RCLike.conj_I]
        ring
      rw [hexp, hI2]; ring
    have hsum4 : Summable (fun i ↦ (4 : 𝕜) * (⟪f i, x⟫_𝕜 * ⟪y, g i⟫_𝕜)) := by
      simp_rw [hpol]
      exact (((hdiag (x + y)).sub (hdiag (x - y))).add
        (Summable.const_smul (RCLike.I : 𝕜)
          ((hdiag (x + (RCLike.I : 𝕜) • y)).sub (hdiag (x - (RCLike.I : 𝕜) • y)))))
    have hsum1 : Summable (fun i ↦ ⟪f i, x⟫_𝕜 * ⟪y, g i⟫_𝕜) := by
      have hmul := hsum4.const_smul (4⁻¹ : 𝕜)
      simpa [smul_eq_mul, ← mul_assoc] using hmul
    exact summable_norm_iff.mpr hsum1

/-- Under `IsBiframeWithBounds 𝕜 f g A B`, `i ↦ ⟪f i, x⟫_𝕜 • g i` is unconditionally summable
in `H` for every `x : H`. -/
theorem biframe_summable_vec [CompleteSpace H] {f g : ι → H} {A B : ℝ}
    (h : IsBiframeWithBounds 𝕜 f g A B) (x : H) :
    Summable (fun i ↦ ⟪f i, x⟫_𝕜 • g i) :=
  summable_of_forall_inner_norm_summable fun y ↦ by
    have heq : (fun i ↦ ‖⟪y, ⟪f i, x⟫_𝕜 • g i⟫_𝕜‖) = fun i ↦ ‖⟪f i, x⟫_𝕜 * ⟪y, g i⟫_𝕜‖ := by
      funext i; rw [inner_smul_right]
    rw [heq]
    exact biframe_summable_mixed (fun z ↦ h.summable z) x y

/-- Every `(A, B)`-biframe `(f, g)` admits a bounded linear operator `S : H →L[𝕜] H` satisfying
`HasSum (fun i ↦ ⟪f i, x⟫_𝕜 • g i) (S x)` for all `x : H`. -/
theorem exists_hasSum_biframe_clm [CompleteSpace H] {f g : ι → H} {A B : ℝ}
    (h : IsBiframeWithBounds 𝕜 f g A B) :
    ∃ S : H →L[𝕜] H, ∀ x : H, HasSum (fun i ↦ ⟪f i, x⟫_𝕜 • g i) (S x) :=
  ⟨biframeSumCLM (biframe_summable_vec h), hasSum_biframeSumCLM (biframe_summable_vec h)⟩

end WeakToNormSummable

/-! ### Canonical Riesz basis to orthonormal basis bridge -/

section RieszToONB

attribute [local instance] ContinuousLinearMap.realAlgebra ContinuousLinearMap.realIsScalarTower

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H]

/-- Every `(A, B)`-Riesz basis `f : ι → H` over `[RCLike 𝕜]` has the form `f i = U (e i)` for an
orthonormal basis `e : HilbertBasis ι 𝕜 H` and a strictly positive operator `U : H →L[𝕜] H`
(`CFC.sqrt S_f`). -/
theorem exists_hilbertBasis_isStrictlyPositive_of_isRieszBasis {f : ι → H} {A B : ℝ}
    (hf : IsRieszBasis 𝕜 f A B) :
    ∃ (e : HilbertBasis ι 𝕜 H) (U : H →L[𝕜] H), IsStrictlyPositive U ∧ ∀ i : ι, f i = U (e i) := by
  have hriesz : IsRieszSequence 𝕜 f A B := (isRieszBasis_iff.mp hf).1
  have hdenseF : Dense (Submodule.span 𝕜 (Set.range f) : Set H) := (isRieszBasis_iff.mp hf).2
  let S := hriesz.isBesselFamily.frameCLM
  have hΛ : IsGRieszBasis (scalarGFamily 𝕜 f) :=
    isGRieszBasis_scalarGFamily_iff.mpr ⟨A, B, hf⟩
  have hbiorth : IsGBiorthonormal (scalarGFamily 𝕜 f)
      (canonicalDualGFrame (scalarGFamily 𝕜 f)) :=
    hΛ.isGBiorthonormal_canonicalDualGFrame
  have hbiorth_iff := isGBiorthonormal_iff.mp hbiorth
  have hS_eq : gFrameCLM (scalarGFamily 𝕜 f) = S := by
    ext x
    have h1 := hasSum_gFrameCLM hΛ.isGFrame.isGBessel x
    have h2 := hriesz.isBesselFamily.hasSum_synthesisCLM (hriesz.isBesselFamily.analysisCLM x)
    simp only [scalarGFamily_apply, adjoint_scalarGFamily_apply,
      IsBesselFamily.analysisCLM_apply] at h1 h2
    rw [← IsBesselFamily.frameCLM_apply] at h2
    exact h1.unique h2
  have hS_unit : IsUnit S := hS_eq ▸ isGFrame_iff_isUnit_gFrameCLM.mp hΛ.isGFrame
  have hS_sp : IsStrictlyPositive S :=
    hS_unit.isStrictlyPositive (ContinuousLinearMap.nonneg_iff_isPositive.mpr
      hriesz.isBesselFamily.isPositive_frameCLM)
  let R := CFC.sqrt S
  let Rinv := ContinuousLinearMap.invSqrt S
  have hR_sp : IsStrictlyPositive R := ContinuousLinearMap.isStrictlyPositive_cfcSqrt hS_sp
  have hRinv_sa : IsSelfAdjoint Rinv := ContinuousLinearMap.isSelfAdjoint_invSqrt S
  have hRinv_sq : Rinv ∘L Rinv = Ring.inverse S :=
    ContinuousLinearMap.invSqrt_comp_invSqrt_eq_inv hS_sp
  have hR_Rinv : R ∘L Rinv = 1 := ContinuousLinearMap.cfcSqrt_comp_invSqrt hS_sp
  have hdual_adj : ∀ k : ι,
      (canonicalDualGFrame (scalarGFamily 𝕜 f) k).adjoint 1 = (Rinv ∘L Rinv) (f k) := fun k ↦ by
    rw [canonicalDualGFrame_def, hS_eq, ← hRinv_sq, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.comp_apply, adjoint_scalarGFamily_one,
      ContinuousLinearMap.adjoint_comp, hRinv_sa.adjoint_eq]
  let efun : ι → H := fun i ↦ Rinv (f i)
  have horth : Orthonormal 𝕜 efun := by
    refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
    · have hinner : ⟪efun i, efun i⟫_𝕜 = 1 := by
        calc ⟪Rinv (f i), Rinv (f i)⟫_𝕜
            = ⟪f i, Rinv (Rinv (f i))⟫_𝕜 := by
                rw [← ContinuousLinearMap.adjoint_inner_right, hRinv_sa.adjoint_eq]
          _ = ⟪(scalarGFamily 𝕜 f i).adjoint 1,
                (canonicalDualGFrame (scalarGFamily 𝕜 f) i).adjoint 1⟫_𝕜 := by
                rw [← ContinuousLinearMap.comp_apply, ← hdual_adj i, adjoint_scalarGFamily_one]
          _ = ⟪(1 : 𝕜), 1⟫_𝕜 := hbiorth_iff.1 i 1 1
          _ = 1 := by simp
      have hsq : ‖efun i‖ ^ 2 = 1 := by
        rw [← inner_self_eq_norm_sq (𝕜 := 𝕜), hinner, RCLike.one_re]
      nlinarith [norm_nonneg (efun i)]
    · calc ⟪Rinv (f i), Rinv (f j)⟫_𝕜
          = ⟪f i, Rinv (Rinv (f j))⟫_𝕜 := by
              rw [← ContinuousLinearMap.adjoint_inner_right, hRinv_sa.adjoint_eq]
        _ = ⟪(scalarGFamily 𝕜 f i).adjoint 1,
              (canonicalDualGFrame (scalarGFamily 𝕜 f) j).adjoint 1⟫_𝕜 := by
              rw [← ContinuousLinearMap.comp_apply, ← hdual_adj j, adjoint_scalarGFamily_one]
        _ = 0 := hbiorth_iff.2 i j hij 1 1
  let eEquiv : H ≃L[𝕜] H := ContinuousLinearMap.cfcSqrtEquiv hS_sp
  have hdense : ⊤ ≤ (Submodule.span 𝕜 (Set.range efun)).topologicalClosure := by
    refine le_of_eq (Submodule.dense_iff_topologicalClosure_eq_top.mp ?_).symm
    rw [Metric.dense_iff]
    intro y ε hε
    let M : ℝ := ‖(eEquiv.symm : H →L[𝕜] H)‖ + 1
    have hM : 0 < M := by positivity
    obtain ⟨z, hdist, hz⟩ := (Metric.dense_iff.mp hdenseF) (eEquiv y) (ε / M) (div_pos hε hM)
    refine ⟨eEquiv.symm z, ?_, ?_⟩
    · rw [Metric.mem_ball] at hdist ⊢
      rw [dist_eq_norm, show eEquiv.symm z - y = eEquiv.symm (z - eEquiv y) from by
        rw [map_sub, eEquiv.symm_apply_apply]]
      calc ‖eEquiv.symm (z - eEquiv y)‖
          ≤ ‖(eEquiv.symm : H →L[𝕜] H)‖ * ‖z - eEquiv y‖ :=
            (eEquiv.symm : H →L[𝕜] H).le_opNorm _
        _ ≤ M * ‖z - eEquiv y‖ :=
            mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        _ < M * (ε / M) :=
            mul_lt_mul_of_pos_left (by simpa [dist_eq_norm] using hdist) hM
        _ = ε := mul_div_cancel₀ _ hM.ne'
    · refine Submodule.span_induction (fun u ⟨i, hi⟩ ↦ ?_) (by simp)
        (fun a b _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
        (fun c a _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ c ha) hz
      subst hi
      exact Submodule.subset_span ⟨i, rfl⟩
  refine ⟨HilbertBasis.mk horth hdense, R, hR_sp, fun i ↦ ?_⟩
  rw [HilbertBasis.coe_mk]
  change f i = R (Rinv (f i))
  rw [← ContinuousLinearMap.comp_apply, hR_Rinv, ContinuousLinearMap.one_def,
    ContinuousLinearMap.id_apply]

/-- Every `(A, B)`-Riesz basis `f : ι → H` over `[RCLike 𝕜]` admits an orthonormal basis
`e : HilbertBasis ι 𝕜 H` and an invertible bounded operator `V : H ≃L[𝕜] H` with `f i = V (e i)`
for all `i : ι`. -/
theorem exists_hilbertBasis_continuousLinearEquiv_of_isRieszBasis {f : ι → H} {A B : ℝ}
    (hf : IsRieszBasis 𝕜 f A B) :
    ∃ (e : HilbertBasis ι 𝕜 H) (V : H ≃L[𝕜] H), ∀ i : ι, f i = V (e i) := by
  obtain ⟨e, U, hU, hfe⟩ := exists_hilbertBasis_isStrictlyPositive_of_isRieszBasis hf
  have hbij := ContinuousLinearMap.isUnit_iff_bijective.mp hU.isUnit
  exact ⟨e, ContinuousLinearEquiv.ofBijective U (LinearMap.ker_eq_bot.mpr hbij.1)
    (LinearMap.range_eq_top.mpr hbij.2), hfe⟩

end RieszToONB

end Papers.arxiv_2405_16990
