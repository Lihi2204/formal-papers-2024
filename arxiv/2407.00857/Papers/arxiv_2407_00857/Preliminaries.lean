module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Najib Khachiaa, "$K-$frames for Super
   Hilbert Spaces", arXiv:2407.00857, https://arxiv.org/abs/2407.00857v2. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.DouglasFactorization
public import PaperLib.Analysis.InnerProductSpace.MinimalFrame

import PaperLib.Analysis.SeipSamplingInterpolation.FrameSynthesis

/-!
# Preliminaries on Hilbert Frames and $K$-Frames

This module formalizes Douglas's range-inclusion theorem, Bessel sequences, analysis/synthesis/frame
operators, ordinary frames, $K$-frames, the unilateral right shift counterexample, and the
Loewner-order, range-inclusion, and operator-factorization characterizations of $K$-frames from
Section 1 of the paper, proved under standard Lean axioms.

Mathlib's inner product `⟪u, v⟫_𝕜` is conjugate-linear in `u` and `𝕜`-linear in `v`, whereas the
analytic frame literature writes `⟨x, x_n⟩` linearly in the first argument. Accordingly, the frame
coefficient of `x : H` against `v i : H` is `⟪v i, x⟫_𝕜`, making the analysis operator
`analysisOp v : H →L[𝕜] lp (fun _ : ι ↦ 𝕜) 2` genuinely `𝕜`-linear with Hilbert adjoint equal to
the synthesis operator `synthesisOp v : lp (fun _ : ι ↦ 𝕜) 2 →L[𝕜] H`.

## Main declarations

* Douglas's theorem: `douglas_theorem_tfae`, `range_le_iff_exists_pos_loewner_le`,
  `range_le_iff_exists_comp`, `exists_pos_loewner_le_iff_exists_comp`.
* Bessel sequences and associated operators: `IsBesselWithBound`, `IsBesselSeq`, `analysisOp`,
  `synthesisOp`, `frameOp`, `hasSum_synthesisOp`, `hasSum_frameOp`,
  `ker_synthesisOp_eq_orthogonal_range_analysisOp`,
  `ker_analysisOp_eq_orthogonal_range_synthesisOp`.
* Ordinary Hilbert frames: `IsFrameWithBounds`, `IsFrameSeq`, `IsTightFrameWithBound`,
  `IsTightFrameSeq`, `IsParsevalFrameSeq`.
* $K$-frames and shift witness: `IsKFrameWithBounds`, `IsKFrame`, `IsTightKFrameWithBound`,
  `IsTightKFrame`, `IsParsevalKFrame`, `basisRightShift`,
  `not_isFrameSeq_basisRightShift`, `isParsevalKFrame_basisRightShift`.

## Source correspondence

From Section 1 of `main.tex` (`arXiv:2407.00857v2`):

* Theorem 1.1 (lines 60–67): `douglas_theorem_tfae`, `range_le_iff_exists_pos_loewner_le`,
  `range_le_iff_exists_comp`, `exists_pos_loewner_le_iff_exists_comp`.
* Definition 1.2 (lines 68–70): `IsBesselWithBound`, `IsBesselSeq`,
  `IsBesselWithBound.isBesselFamily`, `isBesselSeq_iff_exists_isBesselFamily`.
* Definition 1.3 (lines 72–89): `synthesisOp`, `analysisOp`, `frameOp`, `adjoint_synthesisOp`,
  `adjoint_analysisOp`, `hasSum_synthesisOp`, `hasSum_frameOp`, `synthesisOp_single`.
* Definition 1.4 (lines 90–93): `IsFrameWithBounds`, `IsFrameSeq`, `IsTightFrameWithBound`,
  `IsTightFrameSeq`, `IsParsevalFrameSeq`.
* Definition 1.5 (lines 94–97): `IsKFrameWithBounds`, `IsKFrame`, `IsTightKFrameWithBound`,
  `IsTightKFrame`, `IsParsevalKFrame`, `IsParsevalKFrame.isTightKFrameWithBound`,
  `IsTightKFrameWithBound.isKFrameWithBounds`, `IsTightKFrame.isKFrame`,
  `IsParsevalKFrame.isKFrame`.
* Example 1.6 (lines 98–101): `basisRightShift`, `hasSum_adjoint_basisRightShift`,
  `not_isFrameSeq_basisRightShift`, `isParsevalKFrame_basisRightShift`.
* Remark 1.7 (lines 102–108): `isKFrameWithBounds_id_iff`, `isKFrame_id_iff_isFrameSeq`,
  `IsFrameSeq.isKFrame`, `IsKFrame.isBesselSeq`, `not_surjective_synthesisOp_basisRightShift`,
  `not_injective_analysisOp_basisRightShift`, `not_isUnit_frameOp_basisRightShift`.

## Formalization Notes

None in the declarations of this module (see `Papers.arxiv_2407_00857.KDualityAndBases` for
Proposition 1.19).
-/

@[expose] public section

noncomputable section

open Filter Set Topology ContinuousLinearMap
open scoped ComplexOrder ENNReal InnerProduct InnerProductSpace NNReal ComplexConjugate lp

namespace Papers.arxiv_2407_00857

/-! ### Douglas's range-inclusion, majorization, and factorization theorem -/

section Douglas

variable {𝕜 H H₁ H₂ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]

/-- **Douglas's Theorem** with strict positive majorization constant: for bounded operators
`K : H₁ →L[𝕜] H` and `L : H₂ →L[𝕜] H` between complete Hilbert spaces, range inclusion
`LinearMap.range K ≤ LinearMap.range L`, Loewner majorization
`K ∘L K.adjoint ≤ (c : 𝕜) • (L ∘L L.adjoint)` for some `c > 0`, and bounded factorization
`K = L ∘L X` are equivalent. -/
theorem douglas_theorem_tfae (K : H₁ →L[𝕜] H) (L : H₂ →L[𝕜] H) :
    [LinearMap.range (K : H₁ →ₗ[𝕜] H) ≤ LinearMap.range (L : H₂ →ₗ[𝕜] H),
      ∃ c : ℝ, 0 < c ∧ K ∘L K.adjoint ≤ (c : 𝕜) • (L ∘L L.adjoint),
      ∃ X : H₁ →L[𝕜] H₂, K = L ∘L X].TFAE := by
  tfae_have 1 ↔ 3 :=
    (K.range_le_iff_exists_comp_eq L).trans (exists_congr fun _ ↦ eq_comm)
  tfae_have 2 → 3 := by
    rintro ⟨c, hc, hle⟩
    have hs : 0 ≤ √c := Real.sqrt_nonneg c
    have hle' : K ∘L K.adjoint ≤ ((√c ^ 2 : ℝ) : 𝕜) • (L ∘L L.adjoint) := by
      rwa [Real.sq_sqrt hc.le]
    obtain ⟨X, hLX, -⟩ := ((K.douglas_range_le_tfae L hs).out 2 3).mp hle'
    exact ⟨X, hLX.symm⟩
  tfae_have 3 → 2 := by
    rintro ⟨X, rfl⟩
    let s : ℝ := max ‖X‖ 1
    have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one (le_max_right ‖X‖ 1)
    have hex : ∃ D : H₁ →L[𝕜] H₂, L ∘L D = L ∘L X ∧ ‖D‖ ≤ s := ⟨X, rfl, le_max_left ‖X‖ 1⟩
    have hle := ((douglas_range_le_tfae (L ∘L X) L hs_pos.le).out 3 2).mp hex
    exact ⟨s ^ 2, sq_pos_of_pos hs_pos, hle⟩
  tfae_finish

/-- Range inclusion `LinearMap.range K ≤ LinearMap.range L` is equivalent to strict positive
Loewner majorization `∃ c > 0, K ∘L K.adjoint ≤ (c : 𝕜) • (L ∘L L.adjoint)`. -/
theorem range_le_iff_exists_pos_loewner_le (K : H₁ →L[𝕜] H) (L : H₂ →L[𝕜] H) :
    LinearMap.range (K : H₁ →ₗ[𝕜] H) ≤ LinearMap.range (L : H₂ →ₗ[𝕜] H) ↔
      ∃ c : ℝ, 0 < c ∧ K ∘L K.adjoint ≤ (c : 𝕜) • (L ∘L L.adjoint) :=
  (douglas_theorem_tfae K L).out 1 2

/-- Range inclusion `LinearMap.range K ≤ LinearMap.range L` is equivalent to bounded right
factorization `∃ X, K = L ∘L X`. -/
theorem range_le_iff_exists_comp (K : H₁ →L[𝕜] H) (L : H₂ →L[𝕜] H) :
    LinearMap.range (K : H₁ →ₗ[𝕜] H) ≤ LinearMap.range (L : H₂ →ₗ[𝕜] H) ↔
      ∃ X : H₁ →L[𝕜] H₂, K = L ∘L X :=
  (douglas_theorem_tfae K L).out 1 3

/-- Strict positive Loewner majorization `∃ c > 0, K ∘L K.adjoint ≤ (c : 𝕜) • (L ∘L L.adjoint)`
is equivalent to bounded right factorization `∃ X, K = L ∘L X`. -/
theorem exists_pos_loewner_le_iff_exists_comp (K : H₁ →L[𝕜] H) (L : H₂ →L[𝕜] H) :
    (∃ c : ℝ, 0 < c ∧ K ∘L K.adjoint ≤ (c : 𝕜) • (L ∘L L.adjoint)) ↔
      ∃ X : H₁ →L[𝕜] H₂, K = L ∘L X :=
  (douglas_theorem_tfae K L).out 2 3

end Douglas

/-! ### Bessel sequences -/

section Bessel

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

variable (𝕜) in
/-- An indexed family `v : ι → H` is Bessel with positive bound `B > 0` if `i ↦ ‖⟪v i, x⟫_𝕜‖^2`
is summable with sum at most `B * ‖x‖ ^ 2` for every `x : H`. -/
def IsBesselWithBound (v : ι → H) (B : ℝ) : Prop :=
  0 < B ∧ ∀ x : H, Summable (fun i ↦ ‖⟪v i, x⟫_𝕜‖ ^ 2) ∧ (∑' i, ‖⟪v i, x⟫_𝕜‖ ^ 2) ≤ B * ‖x‖ ^ 2

variable (𝕜) in
/-- Definitional equation for `IsBesselWithBound`. -/
theorem isBesselWithBound_def (v : ι → H) (B : ℝ) :
    IsBesselWithBound 𝕜 v B =
      (0 < B ∧ ∀ x : H, Summable (fun i ↦ ‖⟪v i, x⟫_𝕜‖ ^ 2) ∧
        (∑' i, ‖⟪v i, x⟫_𝕜‖ ^ 2) ≤ B * ‖x‖ ^ 2) := rfl

/-- Characterization of `IsBesselWithBound`. -/
@[simp, grind =] theorem isBesselWithBound_iff {v : ι → H} {B : ℝ} :
    IsBesselWithBound 𝕜 v B ↔
      0 < B ∧ ∀ x : H, Summable (fun i ↦ ‖⟪v i, x⟫_𝕜‖ ^ 2) ∧
        (∑' i, ‖⟪v i, x⟫_𝕜‖ ^ 2) ≤ B * ‖x‖ ^ 2 := Iff.rfl

/-- Strict positivity of a Bessel bound `B`. -/
theorem IsBesselWithBound.pos {v : ι → H} {B : ℝ} (hv : IsBesselWithBound 𝕜 v B) : 0 < B := hv.1

/-- Nonnegativity of a Bessel bound `B`. -/
theorem IsBesselWithBound.nonneg {v : ι → H} {B : ℝ} (hv : IsBesselWithBound 𝕜 v B) : 0 ≤ B :=
  hv.1.le

/-- Summability of squared inner products for a Bessel sequence with bound `B`. -/
theorem IsBesselWithBound.summable {v : ι → H} {B : ℝ} (hv : IsBesselWithBound 𝕜 v B) (x : H) :
    Summable (fun i ↦ ‖⟪v i, x⟫_𝕜‖ ^ 2) := (hv.2 x).1

/-- Upper Bessel inequality `(∑' i, ‖⟪v i, x⟫_𝕜‖ ^ 2) ≤ B * ‖x‖ ^ 2`. -/
theorem IsBesselWithBound.tsum_le {v : ι → H} {B : ℝ} (hv : IsBesselWithBound 𝕜 v B) (x : H) :
    (∑' i, ‖⟪v i, x⟫_𝕜‖ ^ 2) ≤ B * ‖x‖ ^ 2 := (hv.2 x).2

/-- Monotonicity of `IsBesselWithBound` in the upper bound `B`. -/
theorem IsBesselWithBound.mono {v : ι → H} {B B' : ℝ} (hv : IsBesselWithBound 𝕜 v B)
    (hBB' : B ≤ B') : IsBesselWithBound 𝕜 v B' :=
  ⟨hv.pos.trans_le hBB', fun x ↦
    ⟨hv.summable x, (hv.tsum_le x).trans (mul_le_mul_of_nonneg_right hBB' (sq_nonneg ‖x‖))⟩⟩

/-- Bridge from `IsBesselWithBound` to `InnerProductSpace.IsBesselFamily`. -/
theorem IsBesselWithBound.isBesselFamily {v : ι → H} {B : ℝ} (hv : IsBesselWithBound 𝕜 v B) :
    InnerProductSpace.IsBesselFamily 𝕜 v B :=
  InnerProductSpace.isBesselFamily_iff.mpr ⟨hv.nonneg, hv.2⟩

/-- `IsBesselWithBound 𝕜 v B` holds iff `0 < B` and `InnerProductSpace.IsBesselFamily 𝕜 v B`. -/
theorem isBesselWithBound_iff_pos_and_isBesselFamily {v : ι → H} {B : ℝ} :
    IsBesselWithBound 𝕜 v B ↔ 0 < B ∧ InnerProductSpace.IsBesselFamily 𝕜 v B :=
  ⟨fun hv ↦ ⟨hv.pos, hv.isBesselFamily⟩,
    fun ⟨hB, hv⟩ ↦ ⟨hB, (InnerProductSpace.isBesselFamily_iff.mp hv).2⟩⟩

variable (𝕜) in
/-- An indexed family `v : ι → H` is a Bessel sequence if it admits some Bessel bound `B > 0`. -/
def IsBesselSeq (v : ι → H) : Prop := ∃ B : ℝ, IsBesselWithBound 𝕜 v B

variable (𝕜) in
/-- Definitional equation for `IsBesselSeq`. -/
theorem isBesselSeq_def (v : ι → H) : IsBesselSeq 𝕜 v = ∃ B : ℝ, IsBesselWithBound 𝕜 v B := rfl

/-- Characterization of `IsBesselSeq`. -/
@[grind =] theorem isBesselSeq_iff {v : ι → H} :
    IsBesselSeq 𝕜 v ↔ ∃ B : ℝ, IsBesselWithBound 𝕜 v B := Iff.rfl

/-- Packaging a witness `IsBesselWithBound 𝕜 v B` into `IsBesselSeq 𝕜 v`. -/
theorem IsBesselWithBound.isBesselSeq {v : ι → H} {B : ℝ} (hv : IsBesselWithBound 𝕜 v B) :
    IsBesselSeq 𝕜 v := ⟨B, hv⟩

/-- Summability of squared inner products `i ↦ ‖⟪v i, x⟫_𝕜‖ ^ 2` for a Bessel sequence. -/
theorem IsBesselSeq.summable {v : ι → H} (hv : IsBesselSeq 𝕜 v) (x : H) :
    Summable (fun i ↦ ‖⟪v i, x⟫_𝕜‖ ^ 2) := let ⟨_, hB⟩ := hv; hB.summable x

/-- Equivalence between `IsBesselSeq` (requiring `B > 0`) and existence of a nonnegative bound in
`InnerProductSpace.IsBesselFamily` (via `max B 1`). -/
theorem isBesselSeq_iff_exists_isBesselFamily {v : ι → H} :
    IsBesselSeq 𝕜 v ↔ ∃ B : ℝ, InnerProductSpace.IsBesselFamily 𝕜 v B := by
  refine ⟨fun ⟨B, hv⟩ ↦ ⟨B, hv.isBesselFamily⟩, fun ⟨B, hv⟩ ↦ ?_⟩
  refine ⟨max B 1, lt_of_lt_of_le zero_lt_one (le_max_right B 1), ?_⟩
  exact (InnerProductSpace.isBesselFamily_iff.mp (hv.mono (le_max_left B 1))).2

/-- Any `InnerProductSpace.IsBesselFamily` is an `IsBesselSeq`. -/
theorem isBesselSeq_of_isBesselFamily {v : ι → H} {B : ℝ}
    (hv : InnerProductSpace.IsBesselFamily 𝕜 v B) : IsBesselSeq 𝕜 v :=
  isBesselSeq_iff_exists_isBesselFamily.mpr ⟨B, hv⟩

/-- The zero family is Bessel with bound `1`. -/
theorem isBesselWithBound_zero : IsBesselWithBound 𝕜 (fun _ : ι ↦ (0 : H)) 1 :=
  ⟨zero_lt_one, fun x ↦ ⟨by simp, by simp⟩⟩

/-- The zero family is a Bessel sequence. -/
@[simp] theorem isBesselSeq_zero : IsBesselSeq 𝕜 (fun _ : ι ↦ (0 : H)) :=
  isBesselWithBound_zero.isBesselSeq

/-- Every orthonormal family is Bessel with bound `1`. -/
theorem isBesselWithBound_one_of_orthonormal {v : ι → H} (hv : Orthonormal 𝕜 v) :
    IsBesselWithBound 𝕜 v 1 :=
  isBesselWithBound_iff_pos_and_isBesselFamily.mpr ⟨zero_lt_one, hv.isBesselFamily⟩

/-- Every orthonormal family is a Bessel sequence. -/
theorem isBesselSeq_of_orthonormal {v : ι → H} (hv : Orthonormal 𝕜 v) : IsBesselSeq 𝕜 v :=
  (isBesselWithBound_one_of_orthonormal hv).isBesselSeq

/-- Pointwise sum of two Bessel sequences with bounds `B₁, B₂` is Bessel with bound
`2 * B₁ + 2 * B₂`. -/
theorem IsBesselWithBound.add {v w : ι → H} {B₁ B₂ : ℝ} (hv : IsBesselWithBound 𝕜 v B₁)
    (hw : IsBesselWithBound 𝕜 w B₂) :
    IsBesselWithBound 𝕜 (fun i ↦ v i + w i) (2 * B₁ + 2 * B₂) := by
  have hB : 0 < 2 * B₁ + 2 * B₂ := by linarith [hv.pos, hw.pos]
  refine ⟨hB, fun x ↦ ?_⟩
  have hdom : Summable (fun i ↦ 2 * ‖⟪v i, x⟫_𝕜‖ ^ 2 + 2 * ‖⟪w i, x⟫_𝕜‖ ^ 2) :=
    ((hv.summable x).mul_left 2).add ((hw.summable x).mul_left 2)
  have hle : ∀ i, ‖⟪v i + w i, x⟫_𝕜‖ ^ 2 ≤ 2 * ‖⟪v i, x⟫_𝕜‖ ^ 2 + 2 * ‖⟪w i, x⟫_𝕜‖ ^ 2 := by
    intro i
    rw [inner_add_left]
    set a := ‖⟪v i, x⟫_𝕜‖
    set b := ‖⟪w i, x⟫_𝕜‖
    calc ‖⟪v i, x⟫_𝕜 + ⟪w i, x⟫_𝕜‖ ^ 2 ≤ (a + b) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
      _ ≤ 2 * a ^ 2 + 2 * b ^ 2 := by nlinarith [sq_nonneg (a - b)]
  have hsum : Summable (fun i ↦ ‖⟪v i + w i, x⟫_𝕜‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hle hdom
  refine ⟨hsum, (hsum.tsum_le_tsum hle hdom).trans ?_⟩
  rw [Summable.tsum_add ((hv.summable x).mul_left 2) ((hw.summable x).mul_left 2),
    tsum_mul_left, tsum_mul_left]
  nlinarith [hv.tsum_le x, hw.tsum_le x]

/-- Pointwise sum of two Bessel sequences is a Bessel sequence. -/
theorem IsBesselSeq.add {v w : ι → H} (hv : IsBesselSeq 𝕜 v) (hw : IsBesselSeq 𝕜 w) :
    IsBesselSeq 𝕜 (fun i ↦ v i + w i) := by
  obtain ⟨B₁, hB₁⟩ := hv; obtain ⟨B₂, hB₂⟩ := hw; exact (hB₁.add hB₂).isBesselSeq

/-- Image of a Bessel sequence under a bounded linear operator `M : H →L[𝕜] H'` is a Bessel
sequence. -/
theorem IsBesselSeq.map {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace 𝕜 H']
    [CompleteSpace H] [CompleteSpace H'] {v : ι → H} (hv : IsBesselSeq 𝕜 v) (M : H →L[𝕜] H') :
    IsBesselSeq 𝕜 (fun i ↦ M (v i)) := by
  obtain ⟨B, hB⟩ := hv
  have hBpos : 0 < B := hB.pos
  refine ⟨B * ‖M.adjoint‖ ^ 2 + 1, by positivity, fun y ↦ ?_⟩
  have hinner : ∀ i, ⟪M (v i), y⟫_𝕜 = ⟪v i, M.adjoint y⟫_𝕜 :=
    fun i ↦ (M.adjoint_inner_right (v i) y).symm
  simp_rw [hinner]
  refine ⟨hB.summable (M.adjoint y), (hB.tsum_le (M.adjoint y)).trans ?_⟩
  calc B * ‖M.adjoint y‖ ^ 2 ≤ B * (‖M.adjoint‖ * ‖y‖) ^ 2 := by
        gcongr; exact M.adjoint.le_opNorm y
    _ = (B * ‖M.adjoint‖ ^ 2) * ‖y‖ ^ 2 := by ring
    _ ≤ (B * ‖M.adjoint‖ ^ 2 + 1) * ‖y‖ ^ 2 := by nlinarith [sq_nonneg ‖y‖]

/-- Unconditional `ℓ²`-synthesis characterization of Bessel sequences in a complete Hilbert
space. -/
theorem isBesselSeq_iff_summable_lp_smul [CompleteSpace H] {v : ι → H} :
    IsBesselSeq 𝕜 v ↔ ∀ a : lp (fun _ : ι ↦ 𝕜) 2, Summable (fun i ↦ a i • v i) :=
  isBesselSeq_iff_exists_isBesselFamily.trans InnerProductSpace.isBesselFamily_iff_summable_lp_smul

end Bessel

/-! ### Analysis, synthesis, and frame operators -/

section Operators

section AnalysisOnly

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Bounded linear analysis operator (frame transform) `θ : H →L[𝕜] lp (fun _ : ι ↦ 𝕜) 2` sending
`x` to `(⟪v i, x⟫_𝕜)_i` when `IsBesselSeq 𝕜 v`, and `0` otherwise. -/
def analysisOp (v : ι → H) : H →L[𝕜] lp (fun _ : ι ↦ 𝕜) 2 := by
  classical
  exact if h : IsBesselSeq 𝕜 v then h.choose_spec.isBesselFamily.analysisCLM else 0

/-- Definitional characterization of `analysisOp`. -/
theorem analysisOp_def (v : ι → H) :
    (∀ h : IsBesselSeq 𝕜 v,
      analysisOp (𝕜 := 𝕜) v = (isBesselSeq_iff.mp h).choose_spec.isBesselFamily.analysisCLM) ∧
      (¬ IsBesselSeq 𝕜 v → analysisOp (𝕜 := 𝕜) v = 0) := by
  classical
  exact ⟨fun h ↦ dite_eq_left_of_eq_true (eq_true h),
    fun h ↦ dite_eq_right_of_eq_false (eq_false h)⟩

/-- Outside the Bessel regime, `analysisOp v` defaults to `0`. -/
@[simp, grind =] theorem analysisOp_of_not_isBesselSeq {v : ι → H} (hv : ¬ IsBesselSeq 𝕜 v) :
    analysisOp (𝕜 := 𝕜) v = 0 := (analysisOp_def v).2 hv

/-- Coordinate evaluation `(analysisOp v x) i = ⟪v i, x⟫_𝕜` for a Bessel sequence `v`. -/
@[simp, grind =] theorem analysisOp_apply {v : ι → H} (hv : IsBesselSeq 𝕜 v) (x : H) (i : ι) :
    (analysisOp (𝕜 := 𝕜) v x : ι → 𝕜) i = ⟪v i, x⟫_𝕜 := by
  rw [(analysisOp_def v).1 hv, InnerProductSpace.IsBesselFamily.analysisCLM_apply]

/-- Agreement of `analysisOp v` with `InnerProductSpace.IsBesselFamily.analysisCLM`. -/
theorem analysisOp_eq_analysisCLM {v : ι → H} {B : ℝ}
    (hv : InnerProductSpace.IsBesselFamily 𝕜 v B) : analysisOp (𝕜 := 𝕜) v = hv.analysisCLM := by
  ext x i
  rw [analysisOp_apply (isBesselSeq_of_isBesselFamily hv),
    InnerProductSpace.IsBesselFamily.analysisCLM_apply]

/-- Analysis operator of the zero sequence is `0`. -/
@[simp, grind =] theorem analysisOp_zero : analysisOp (𝕜 := 𝕜) (fun _ : ι ↦ (0 : H)) = 0 := by
  ext x i; simp [analysisOp_apply isBesselSeq_zero]

/-- Squared `ℓ²` norm of `analysisOp v x` equals `∑' i, ‖⟪v i, x⟫_𝕜‖ ^ 2` for a Bessel sequence. -/
@[simp, grind =] theorem norm_analysisOp_sq {v : ι → H} (hv : IsBesselSeq 𝕜 v) (x : H) :
    ‖analysisOp (𝕜 := 𝕜) v x‖ ^ 2 = ∑' i, ‖⟪v i, x⟫_𝕜‖ ^ 2 := by
  obtain ⟨B, hB⟩ := hv
  rw [analysisOp_eq_analysisCLM hB.isBesselFamily, hB.isBesselFamily.norm_analysisCLM_apply_sq]

/-- Operator norm bound `‖analysisOp v‖ ≤ √B` for a Bessel sequence with bound `B`. -/
theorem IsBesselWithBound.opNorm_analysisOp_le {v : ι → H} {B : ℝ}
    (hv : IsBesselWithBound 𝕜 v B) : ‖analysisOp (𝕜 := 𝕜) v‖ ≤ √B := by
  rw [analysisOp_eq_analysisCLM hv.isBesselFamily]; exact hv.isBesselFamily.norm_analysisCLM_le

/-- Additivity of `analysisOp` on Bessel sequences. -/
theorem analysisOp_add {v w : ι → H} (hv : IsBesselSeq 𝕜 v) (hw : IsBesselSeq 𝕜 w) :
    analysisOp (𝕜 := 𝕜) (fun i ↦ v i + w i) = analysisOp v + analysisOp w := by
  ext x i; simp [hv, hw, hv.add hw, inner_add_left]

end AnalysisOnly

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H]

/-- Bounded linear synthesis (pre-frame) operator `T : lp (fun _ : ι ↦ 𝕜) 2 →L[𝕜] H`, defined as
the Hilbert adjoint of `analysisOp v` (sending `a` to `∑' i, a i • v i` when `IsBesselSeq 𝕜 v`,
and `0` otherwise). -/
def synthesisOp (v : ι → H) : lp (fun _ : ι ↦ 𝕜) 2 →L[𝕜] H := (analysisOp (𝕜 := 𝕜) v).adjoint

/-- Definitional equation for `synthesisOp`. -/
theorem synthesisOp_def (v : ι → H) :
    synthesisOp (𝕜 := 𝕜) v = (analysisOp (𝕜 := 𝕜) v).adjoint := rfl

/-- The Hilbert adjoint of `analysisOp v` is `synthesisOp v`. -/
@[simp, grind =] theorem adjoint_analysisOp (v : ι → H) :
    (analysisOp (𝕜 := 𝕜) v).adjoint = synthesisOp (𝕜 := 𝕜) v := rfl

/-- The Hilbert adjoint of `synthesisOp v` is `analysisOp v`. -/
@[simp, grind =] theorem adjoint_synthesisOp (v : ι → H) :
    (synthesisOp (𝕜 := 𝕜) v).adjoint = analysisOp (𝕜 := 𝕜) v :=
  (analysisOp (𝕜 := 𝕜) v).adjoint_adjoint

/-- Agreement of `synthesisOp v` with `InnerProductSpace.IsBesselFamily.synthesisCLM`. -/
theorem synthesisOp_eq_synthesisCLM {v : ι → H} {B : ℝ}
    (hv : InnerProductSpace.IsBesselFamily 𝕜 v B) : synthesisOp (𝕜 := 𝕜) v = hv.synthesisCLM := by
  rw [synthesisOp_def, analysisOp_eq_analysisCLM hv,
    InnerProductSpace.IsBesselFamily.synthesisCLM_def]

/-- Outside the Bessel regime, `synthesisOp v` defaults to `0`. -/
@[simp, grind =] theorem synthesisOp_of_not_isBesselSeq {v : ι → H} (hv : ¬ IsBesselSeq 𝕜 v) :
    synthesisOp (𝕜 := 𝕜) v = 0 := by
  rw [synthesisOp_def, analysisOp_of_not_isBesselSeq hv, map_zero]

/-- Synthesis operator of the zero sequence is `0`. -/
@[simp, grind =] theorem synthesisOp_zero : synthesisOp (𝕜 := 𝕜) (fun _ : ι ↦ (0 : H)) = 0 := by
  rw [synthesisOp_def, analysisOp_zero, map_zero]

/-- Adjointness relation `⟪synthesisOp v a, x⟫_𝕜 = ⟪a, analysisOp v x⟫_𝕜`. -/
theorem inner_synthesisOp_left (v : ι → H) (a : lp (fun _ : ι ↦ 𝕜) 2) (x : H) :
    ⟪synthesisOp v a, x⟫_𝕜 = ⟪a, analysisOp v x⟫_𝕜 :=
  (analysisOp (𝕜 := 𝕜) v).adjoint_inner_left x a

/-- Adjointness relation `⟪x, synthesisOp v a⟫_𝕜 = ⟪analysisOp v x, a⟫_𝕜`. -/
theorem inner_synthesisOp_right (v : ι → H) (x : H) (a : lp (fun _ : ι ↦ 𝕜) 2) :
    ⟪x, synthesisOp v a⟫_𝕜 = ⟪analysisOp v x, a⟫_𝕜 :=
  (analysisOp (𝕜 := 𝕜) v).adjoint_inner_right x a

/-- Synthesis of a basis vector `lp.single 2 i c` equals `c • v i` for a Bessel sequence `v`. -/
@[simp, grind =] theorem synthesisOp_single [DecidableEq ι] {v : ι → H} (hv : IsBesselSeq 𝕜 v)
    (i : ι) (c : 𝕜) : synthesisOp v (lp.single 2 i c) = c • v i := by
  obtain ⟨B, hB⟩ := hv
  rw [synthesisOp_eq_synthesisCLM hB.isBesselFamily, hB.isBesselFamily.synthesisCLM_single]

/-- Synthesis of a finite linear combination of `lp.single` vectors for a Bessel sequence `v`. -/
theorem synthesisOp_sum_single [DecidableEq ι] {v : ι → H} (hv : IsBesselSeq 𝕜 v) (s : Finset ι)
    (c : ι → 𝕜) : synthesisOp v (∑ i ∈ s, lp.single 2 i (c i)) = ∑ i ∈ s, c i • v i := by
  simp [map_sum, synthesisOp_single hv]

/-- Unconditional `HasSum` expansion `∑' i, a i • v i = synthesisOp v a` for a Bessel sequence. -/
theorem hasSum_synthesisOp {v : ι → H} (hv : IsBesselSeq 𝕜 v) (a : lp (fun _ : ι ↦ 𝕜) 2) :
    HasSum (fun i ↦ a i • v i) (synthesisOp v a) := by
  obtain ⟨B, hB⟩ := hv
  rw [synthesisOp_eq_synthesisCLM hB.isBesselFamily]; exact hB.isBesselFamily.hasSum_synthesisCLM a

/-- Series evaluation `synthesisOp v a = ∑' i, a i • v i` for a Bessel sequence `v`. -/
theorem synthesisOp_apply_eq_tsum {v : ι → H} (hv : IsBesselSeq 𝕜 v) (a : lp (fun _ : ι ↦ 𝕜) 2) :
    synthesisOp v a = ∑' i, a i • v i := (hasSum_synthesisOp hv a).tsum_eq.symm

/-- Operator norm bound `‖synthesisOp v‖ ≤ √B` for a Bessel sequence with bound `B`. -/
theorem IsBesselWithBound.opNorm_synthesisOp_le {v : ι → H} {B : ℝ}
    (hv : IsBesselWithBound 𝕜 v B) : ‖synthesisOp (𝕜 := 𝕜) v‖ ≤ √B := by
  rw [synthesisOp_def, LinearIsometryEquiv.norm_map]; exact hv.opNorm_analysisOp_le

/-- Additivity of `synthesisOp` on Bessel sequences. -/
theorem synthesisOp_add {v w : ι → H} (hv : IsBesselSeq 𝕜 v) (hw : IsBesselSeq 𝕜 w) :
    synthesisOp (𝕜 := 𝕜) (fun i ↦ v i + w i) = synthesisOp v + synthesisOp w := by
  rw [synthesisOp_def, analysisOp_add hv hw, map_add, ← synthesisOp_def, ← synthesisOp_def]

/-- Kernel-range duality `N(T) = R(θ)ᗮ`: the kernel of `synthesisOp v` equals the orthogonal
complement of the range of `analysisOp v`. -/
theorem ker_synthesisOp_eq_orthogonal_range_analysisOp (v : ι → H) :
    LinearMap.ker (synthesisOp (𝕜 := 𝕜) v : lp (fun _ : ι ↦ 𝕜) 2 →ₗ[𝕜] H) =
      (LinearMap.range (analysisOp (𝕜 := 𝕜) v : H →ₗ[𝕜] lp (fun _ : ι ↦ 𝕜) 2))ᗮ := by
  rw [synthesisOp_def, (analysisOp (𝕜 := 𝕜) v).orthogonal_range]

/-- Kernel-range duality `N(θ) = R(T)ᗮ`: the kernel of `analysisOp v` equals the orthogonal
complement of the range of `synthesisOp v`. -/
theorem ker_analysisOp_eq_orthogonal_range_synthesisOp (v : ι → H) :
    LinearMap.ker (analysisOp (𝕜 := 𝕜) v : H →ₗ[𝕜] lp (fun _ : ι ↦ 𝕜) 2) =
      (LinearMap.range (synthesisOp (𝕜 := 𝕜) v : lp (fun _ : ι ↦ 𝕜) 2 →ₗ[𝕜] H))ᗮ := by
  rw [← adjoint_synthesisOp, (synthesisOp (𝕜 := 𝕜) v).orthogonal_range]

/-- Bounded linear frame operator `S := T ∘L θ : H →L[𝕜] H` of `v : ι → H`. -/
def frameOp (v : ι → H) : H →L[𝕜] H := synthesisOp (𝕜 := 𝕜) v ∘L analysisOp (𝕜 := 𝕜) v

/-- Definitional equation for `frameOp`. -/
theorem frameOp_def (v : ι → H) :
    frameOp (𝕜 := 𝕜) v = synthesisOp (𝕜 := 𝕜) v ∘L analysisOp (𝕜 := 𝕜) v := rfl

/-- Pointwise evaluation `frameOp v x = synthesisOp v (analysisOp v x)`. -/
@[simp, grind =] theorem frameOp_apply (v : ι → H) (x : H) :
    frameOp (𝕜 := 𝕜) v x = synthesisOp (𝕜 := 𝕜) v (analysisOp (𝕜 := 𝕜) v x) := rfl

/-- Agreement of `frameOp v` with `InnerProductSpace.IsBesselFamily.frameCLM`. -/
theorem frameOp_eq_frameCLM {v : ι → H} {B : ℝ}
    (hv : InnerProductSpace.IsBesselFamily 𝕜 v B) : frameOp (𝕜 := 𝕜) v = hv.frameCLM := by
  rw [frameOp_def, synthesisOp_eq_synthesisCLM hv, analysisOp_eq_analysisCLM hv,
    InnerProductSpace.IsBesselFamily.frameCLM_def]

/-- Outside the Bessel regime, `frameOp v` defaults to `0`. -/
@[simp, grind =] theorem frameOp_of_not_isBesselSeq {v : ι → H} (hv : ¬ IsBesselSeq 𝕜 v) :
    frameOp (𝕜 := 𝕜) v = 0 := by rw [frameOp_def, analysisOp_of_not_isBesselSeq hv, comp_zero]

/-- Frame operator of the zero sequence is `0`. -/
@[simp, grind =] theorem frameOp_zero : frameOp (𝕜 := 𝕜) (fun _ : ι ↦ (0 : H)) = 0 := by
  rw [frameOp_def, analysisOp_zero, comp_zero]

/-- Unconditional `HasSum` expansion `∑' i, ⟪v i, x⟫_𝕜 • v i = frameOp v x` for a Bessel
sequence. -/
theorem hasSum_frameOp {v : ι → H} (hv : IsBesselSeq 𝕜 v) (x : H) :
    HasSum (fun i ↦ ⟪v i, x⟫_𝕜 • v i) (frameOp (𝕜 := 𝕜) v x) := by
  simpa [frameOp_apply, analysisOp_apply hv] using hasSum_synthesisOp hv (analysisOp (𝕜 := 𝕜) v x)

/-- Series evaluation `frameOp v x = ∑' i, ⟪v i, x⟫_𝕜 • v i` for a Bessel sequence `v`. -/
theorem frameOp_apply_eq_tsum {v : ι → H} (hv : IsBesselSeq 𝕜 v) (x : H) :
    frameOp (𝕜 := 𝕜) v x = ∑' i, ⟪v i, x⟫_𝕜 • v i := (hasSum_frameOp hv x).tsum_eq.symm

/-- Self-adjointness of `frameOp v`. -/
theorem isSelfAdjoint_frameOp (v : ι → H) : IsSelfAdjoint (frameOp (𝕜 := 𝕜) v) :=
  (ContinuousLinearMap.isPositive_adjoint_comp_self (analysisOp (𝕜 := 𝕜) v)).isSelfAdjoint

/-- The Hilbert adjoint of `frameOp v` is `frameOp v`. -/
@[simp, grind =] theorem adjoint_frameOp (v : ι → H) :
    (frameOp (𝕜 := 𝕜) v).adjoint = frameOp (𝕜 := 𝕜) v := (isSelfAdjoint_frameOp v).adjoint_eq

/-- Positivity of `frameOp v` in the Loewner order. -/
theorem isPositive_frameOp (v : ι → H) : ContinuousLinearMap.IsPositive (frameOp (𝕜 := 𝕜) v) :=
  ContinuousLinearMap.isPositive_adjoint_comp_self (analysisOp (𝕜 := 𝕜) v)

/-- Sesquilinear form identity `⟪frameOp v x, y⟫_𝕜 = ⟪analysisOp v x, analysisOp v y⟫_𝕜`. -/
theorem inner_frameOp_left (v : ι → H) (x y : H) :
    ⟪frameOp (𝕜 := 𝕜) v x, y⟫_𝕜 = ⟪analysisOp (𝕜 := 𝕜) v x, analysisOp (𝕜 := 𝕜) v y⟫_𝕜 :=
  inner_synthesisOp_left v (analysisOp (𝕜 := 𝕜) v x) y

/-- Sesquilinear form identity `⟪x, frameOp v y⟫_𝕜 = ⟪analysisOp v x, analysisOp v y⟫_𝕜`. -/
theorem inner_frameOp_right (v : ι → H) (x y : H) :
    ⟪x, frameOp (𝕜 := 𝕜) v y⟫_𝕜 = ⟪analysisOp (𝕜 := 𝕜) v x, analysisOp (𝕜 := 𝕜) v y⟫_𝕜 :=
  inner_synthesisOp_right v x (analysisOp (𝕜 := 𝕜) v y)

/-- Scalar quadratic form identity `⟪frameOp v x, x⟫_𝕜 = ∑' i, ‖⟪v i, x⟫_𝕜‖ ^ 2` for a Bessel
sequence. -/
theorem inner_frameOp_self {v : ι → H} (hv : IsBesselSeq 𝕜 v) (x : H) :
    ⟪frameOp (𝕜 := 𝕜) v x, x⟫_𝕜 = ((∑' i, ‖⟪v i, x⟫_𝕜‖ ^ 2 : ℝ) : 𝕜) := by
  obtain ⟨B, hB⟩ := hv
  rw [frameOp_eq_frameCLM hB.isBesselFamily, hB.isBesselFamily.inner_frameCLM_self]

/-- Real quadratic form identity `RCLike.re ⟪frameOp v x, x⟫_𝕜 = ∑' i, ‖⟪v i, x⟫_𝕜‖ ^ 2` for a
Bessel sequence. -/
@[grind =] theorem re_inner_frameOp_self {v : ι → H} (hv : IsBesselSeq 𝕜 v) (x : H) :
    RCLike.re ⟪frameOp (𝕜 := 𝕜) v x, x⟫_𝕜 = ∑' i, ‖⟪v i, x⟫_𝕜‖ ^ 2 := by
  rw [inner_frameOp_self hv, RCLike.ofReal_re]

/-- Operator norm bound `‖frameOp v‖ ≤ B` for a Bessel sequence with bound `B`. -/
theorem IsBesselWithBound.opNorm_frameOp_le {v : ι → H} {B : ℝ}
    (hv : IsBesselWithBound 𝕜 v B) : ‖frameOp (𝕜 := 𝕜) v‖ ≤ B := by
  rw [frameOp_eq_frameCLM hv.isBesselFamily]; exact hv.isBesselFamily.norm_frameCLM_le

end Operators

/-! ### Ordinary frames, tight frames, and Parseval frames -/

section OrdinaryFrames

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

variable (𝕜) in
/-- An indexed family `v : ι → H` is a frame with positive bounds `A, B > 0` if `i ↦ ‖⟪v i, x⟫_𝕜‖^2`
is summable and lies in `[A * ‖x‖ ^ 2, B * ‖x‖ ^ 2]` for every `x : H`. -/
def IsFrameWithBounds (v : ι → H) (A B : ℝ) : Prop :=
  0 < A ∧ 0 < B ∧ ∀ x : H, Summable (fun i ↦ ‖⟪v i, x⟫_𝕜‖ ^ 2) ∧
    A * ‖x‖ ^ 2 ≤ (∑' i, ‖⟪v i, x⟫_𝕜‖ ^ 2) ∧ (∑' i, ‖⟪v i, x⟫_𝕜‖ ^ 2) ≤ B * ‖x‖ ^ 2

variable (𝕜) in
/-- Definitional equation for `IsFrameWithBounds`. -/
theorem isFrameWithBounds_def (v : ι → H) (A B : ℝ) :
    IsFrameWithBounds 𝕜 v A B =
      (0 < A ∧ 0 < B ∧ ∀ x : H, Summable (fun i ↦ ‖⟪v i, x⟫_𝕜‖ ^ 2) ∧
        A * ‖x‖ ^ 2 ≤ (∑' i, ‖⟪v i, x⟫_𝕜‖ ^ 2) ∧ (∑' i, ‖⟪v i, x⟫_𝕜‖ ^ 2) ≤ B * ‖x‖ ^ 2) := rfl

/-- Characterization of `IsFrameWithBounds`. -/
@[simp, grind =] theorem isFrameWithBounds_iff {v : ι → H} {A B : ℝ} :
    IsFrameWithBounds 𝕜 v A B ↔
      0 < A ∧ 0 < B ∧ ∀ x : H, Summable (fun i ↦ ‖⟪v i, x⟫_𝕜‖ ^ 2) ∧
        A * ‖x‖ ^ 2 ≤ (∑' i, ‖⟪v i, x⟫_𝕜‖ ^ 2) ∧ (∑' i, ‖⟪v i, x⟫_𝕜‖ ^ 2) ≤ B * ‖x‖ ^ 2 := Iff.rfl

/-- Every frame with bounds `(A, B)` is Bessel with bound `B`. -/
theorem IsFrameWithBounds.isBesselWithBound {v : ι → H} {A B : ℝ}
    (hf : IsFrameWithBounds 𝕜 v A B) : IsBesselWithBound 𝕜 v B :=
  ⟨hf.2.1, fun x ↦ ⟨(hf.2.2 x).1, (hf.2.2 x).2.2⟩⟩

/-- Bridge from `InnerProductSpace.IsHilbertFrame` to `IsFrameWithBounds`. -/
theorem isFrameWithBounds_of_isHilbertFrame {v : ι → H} {A B : ℝ}
    (hf : InnerProductSpace.IsHilbertFrame 𝕜 v A B) : IsFrameWithBounds 𝕜 v A B := by
  obtain ⟨hA, hAB, hx⟩ := InnerProductSpace.isHilbertFrame_iff.mp hf
  exact ⟨hA, hA.trans_le hAB, hx⟩

/-- Bridge from `IsFrameWithBounds` to `InnerProductSpace.IsHilbertFrame` via `max A B`. -/
theorem IsFrameWithBounds.isHilbertFrame_max {v : ι → H} {A B : ℝ}
    (hf : IsFrameWithBounds 𝕜 v A B) : InnerProductSpace.IsHilbertFrame 𝕜 v A (max A B) :=
  InnerProductSpace.isHilbertFrame_iff.mpr ⟨hf.1, le_max_left A B, fun x ↦
    ⟨(hf.2.2 x).1, (hf.2.2 x).2.1,
      ((hf.2.2 x).2.2).trans (mul_le_mul_of_nonneg_right (le_max_right A B) (sq_nonneg ‖x‖))⟩⟩

/-- On a nontrivial space `H`, `IsFrameWithBounds 𝕜 v A B` forces `A ≤ B` and coincides with
`InnerProductSpace.IsHilbertFrame 𝕜 v A B`. -/
theorem isFrameWithBounds_iff_isHilbertFrame [Nontrivial H] {v : ι → H} {A B : ℝ} :
    IsFrameWithBounds 𝕜 v A B ↔ InnerProductSpace.IsHilbertFrame 𝕜 v A B := by
  refine ⟨fun hf ↦ ?_, isFrameWithBounds_of_isHilbertFrame⟩
  obtain ⟨x, hx⟩ := exists_ne (0 : H)
  have hx_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
  have hAB : A ≤ B := le_of_mul_le_mul_right (((hf.2.2 x).2.1).trans (hf.2.2 x).2.2) hx_pos
  exact InnerProductSpace.isHilbertFrame_iff.mpr ⟨hf.1, hAB, hf.2.2⟩

variable (𝕜) in
/-- An indexed family `v : ι → H` is a frame for `H` if it admits frame bounds `A, B > 0`. -/
def IsFrameSeq (v : ι → H) : Prop := ∃ A B : ℝ, IsFrameWithBounds 𝕜 v A B

variable (𝕜) in
/-- Definitional equation for `IsFrameSeq`. -/
theorem isFrameSeq_def (v : ι → H) : IsFrameSeq 𝕜 v = ∃ A B : ℝ, IsFrameWithBounds 𝕜 v A B := rfl

/-- Characterization of `IsFrameSeq`. -/
@[grind =] theorem isFrameSeq_iff {v : ι → H} :
    IsFrameSeq 𝕜 v ↔ ∃ A B : ℝ, IsFrameWithBounds 𝕜 v A B := Iff.rfl

/-- Packaging `IsFrameWithBounds` into `IsFrameSeq`. -/
theorem IsFrameWithBounds.isFrameSeq {v : ι → H} {A B : ℝ} (hf : IsFrameWithBounds 𝕜 v A B) :
    IsFrameSeq 𝕜 v := ⟨A, B, hf⟩

/-- Every frame sequence is a Bessel sequence. -/
theorem IsFrameSeq.isBesselSeq {v : ι → H} (hf : IsFrameSeq 𝕜 v) : IsBesselSeq 𝕜 v :=
  let ⟨_, _, hAB⟩ := hf; hAB.isBesselWithBound.isBesselSeq

/-- Equivalence between `IsFrameSeq` and existence of bounds for `InnerProductSpace.IsHilbertFrame`.
-/
theorem isFrameSeq_iff_exists_isHilbertFrame {v : ι → H} :
    IsFrameSeq 𝕜 v ↔ ∃ A B : ℝ, InnerProductSpace.IsHilbertFrame 𝕜 v A B :=
  ⟨fun ⟨A, B, hf⟩ ↦ ⟨A, max A B, hf.isHilbertFrame_max⟩,
    fun ⟨A, B, hf⟩ ↦ ⟨A, B, isFrameWithBounds_of_isHilbertFrame hf⟩⟩

/-- Completeness of a frame: a vector orthogonal to every frame element is `0`. -/
theorem IsFrameSeq.eq_zero_of_forall_inner_eq_zero {v : ι → H} (hf : IsFrameSeq 𝕜 v) {x : H}
    (hx : ∀ i, ⟪v i, x⟫_𝕜 = 0) : x = 0 := by
  obtain ⟨_, _, hAB⟩ := isFrameSeq_iff_exists_isHilbertFrame.mp hf
  exact hAB.eq_zero_of_forall_inner_eq_zero hx

/-- The analysis operator of an ordinary frame is injective. -/
theorem IsFrameSeq.injective_analysisOp {v : ι → H} (hf : IsFrameSeq 𝕜 v) :
    Function.Injective (analysisOp (𝕜 := 𝕜) v) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  refine hf.eq_zero_of_forall_inner_eq_zero fun i ↦ ?_
  rw [← analysisOp_apply hf.isBesselSeq x i, hx, lp.coeFn_zero, Pi.zero_apply]

/-- The synthesis operator of an ordinary frame in a complete Hilbert space is surjective. -/
theorem IsFrameSeq.surjective_synthesisOp [CompleteSpace H] {v : ι → H} (hf : IsFrameSeq 𝕜 v) :
    Function.Surjective (synthesisOp (𝕜 := 𝕜) v) := by
  obtain ⟨A, B, hAB⟩ := isFrameSeq_iff_exists_isHilbertFrame.mp hf
  rw [synthesisOp_eq_synthesisCLM hAB.isBesselFamily]
  exact hAB.isBesselFamily.exists_isHilbertFrame_iff_surjective_synthesisCLM.mp ⟨A, B, hAB⟩

/-- The frame operator of an ordinary frame in a complete Hilbert space is invertible. -/
theorem IsFrameSeq.isUnit_frameOp [CompleteSpace H] {v : ι → H} (hf : IsFrameSeq 𝕜 v) :
    IsUnit (frameOp (𝕜 := 𝕜) v) := by
  obtain ⟨_, _, hAB⟩ := isFrameSeq_iff_exists_isHilbertFrame.mp hf
  rw [frameOp_eq_frameCLM hAB.isBesselFamily, ← hAB.coe_frameEquiv]
  exact ContinuousLinearMap.isUnit_iff_bijective.mpr hAB.frameEquiv.bijective

variable (𝕜) in
/-- An indexed family `v : ι → H` is an `A`-tight frame if `0 < A` and
`∑' i, ‖⟪v i, x⟫_𝕜‖ ^ 2 = A * ‖x‖ ^ 2` (with summability) for every `x : H`. -/
def IsTightFrameWithBound (v : ι → H) (A : ℝ) : Prop :=
  0 < A ∧ ∀ x : H, Summable (fun i ↦ ‖⟪v i, x⟫_𝕜‖ ^ 2) ∧ (∑' i, ‖⟪v i, x⟫_𝕜‖ ^ 2) = A * ‖x‖ ^ 2

variable (𝕜) in
/-- Definitional equation for `IsTightFrameWithBound`. -/
theorem isTightFrameWithBound_def (v : ι → H) (A : ℝ) :
    IsTightFrameWithBound 𝕜 v A =
      (0 < A ∧ ∀ x : H, Summable (fun i ↦ ‖⟪v i, x⟫_𝕜‖ ^ 2) ∧
        (∑' i, ‖⟪v i, x⟫_𝕜‖ ^ 2) = A * ‖x‖ ^ 2) := rfl

/-- Characterization of `IsTightFrameWithBound`. -/
@[simp, grind =] theorem isTightFrameWithBound_iff {v : ι → H} {A : ℝ} :
    IsTightFrameWithBound 𝕜 v A ↔
      0 < A ∧ ∀ x : H, Summable (fun i ↦ ‖⟪v i, x⟫_𝕜‖ ^ 2) ∧
        (∑' i, ‖⟪v i, x⟫_𝕜‖ ^ 2) = A * ‖x‖ ^ 2 := Iff.rfl

/-- Bridge between `IsTightFrameWithBound` and `InnerProductSpace.IsTightFrame`. -/
theorem isTightFrameWithBound_iff_isTightFrame {v : ι → H} {A : ℝ} :
    IsTightFrameWithBound 𝕜 v A ↔ InnerProductSpace.IsTightFrame 𝕜 v A := by
  rw [isTightFrameWithBound_iff, InnerProductSpace.isTightFrame_iff,
    InnerProductSpace.isHilbertFrame_iff]
  refine ⟨fun ⟨hA, hx⟩ ↦ ⟨hA, le_rfl, fun x ↦ ⟨(hx x).1, (hx x).2.ge, (hx x).2.le⟩⟩,
    fun ⟨hA, _, hx⟩ ↦ ⟨hA, fun x ↦ ⟨(hx x).1, le_antisymm (hx x).2.2 (hx x).2.1⟩⟩⟩

/-- Every `A`-tight frame is a frame with bounds `(A, A)`. -/
theorem IsTightFrameWithBound.isFrameWithBounds {v : ι → H} {A : ℝ}
    (hf : IsTightFrameWithBound 𝕜 v A) : IsFrameWithBounds 𝕜 v A A :=
  ⟨hf.1, hf.1, fun x ↦ ⟨(hf.2 x).1, (hf.2 x).2.ge, (hf.2 x).2.le⟩⟩

variable (𝕜) in
/-- An indexed family `v : ι → H` is a tight frame if it is `A`-tight for some `A > 0`. -/
def IsTightFrameSeq (v : ι → H) : Prop := ∃ A : ℝ, IsTightFrameWithBound 𝕜 v A

variable (𝕜) in
/-- Definitional equation for `IsTightFrameSeq`. -/
theorem isTightFrameSeq_def (v : ι → H) :
    IsTightFrameSeq 𝕜 v = ∃ A : ℝ, IsTightFrameWithBound 𝕜 v A := rfl

/-- Characterization of `IsTightFrameSeq`. -/
@[grind =] theorem isTightFrameSeq_iff {v : ι → H} :
    IsTightFrameSeq 𝕜 v ↔ ∃ A : ℝ, IsTightFrameWithBound 𝕜 v A := Iff.rfl

/-- Bridge between `IsTightFrameSeq` and `InnerProductSpace.IsTightFrame`. -/
theorem isTightFrameSeq_iff_exists_isTightFrame {v : ι → H} :
    IsTightFrameSeq 𝕜 v ↔ ∃ A : ℝ, InnerProductSpace.IsTightFrame 𝕜 v A :=
  exists_congr fun _ ↦ isTightFrameWithBound_iff_isTightFrame

/-- Every tight frame sequence is a frame sequence. -/
theorem IsTightFrameSeq.isFrameSeq {v : ι → H} (hf : IsTightFrameSeq 𝕜 v) : IsFrameSeq 𝕜 v :=
  let ⟨A, hA⟩ := hf; ⟨A, A, hA.isFrameWithBounds⟩

variable (𝕜) in
/-- An indexed family `v : ι → H` is a Parseval frame if `i ↦ ‖⟪v i, x⟫_𝕜‖ ^ 2` is summable with
sum `‖x‖ ^ 2` for every `x : H`. -/
def IsParsevalFrameSeq (v : ι → H) : Prop :=
  ∀ x : H, Summable (fun i ↦ ‖⟪v i, x⟫_𝕜‖ ^ 2) ∧ (∑' i, ‖⟪v i, x⟫_𝕜‖ ^ 2) = ‖x‖ ^ 2

variable (𝕜) in
/-- Definitional equation for `IsParsevalFrameSeq`. -/
theorem isParsevalFrameSeq_def (v : ι → H) :
    IsParsevalFrameSeq 𝕜 v =
      ∀ x : H, Summable (fun i ↦ ‖⟪v i, x⟫_𝕜‖ ^ 2) ∧ (∑' i, ‖⟪v i, x⟫_𝕜‖ ^ 2) = ‖x‖ ^ 2 := rfl

/-- Characterization of `IsParsevalFrameSeq`. -/
@[simp, grind =] theorem isParsevalFrameSeq_iff {v : ι → H} :
    IsParsevalFrameSeq 𝕜 v ↔
      ∀ x : H, Summable (fun i ↦ ‖⟪v i, x⟫_𝕜‖ ^ 2) ∧ (∑' i, ‖⟪v i, x⟫_𝕜‖ ^ 2) = ‖x‖ ^ 2 := Iff.rfl

/-- Bridge between `IsParsevalFrameSeq` and `InnerProductSpace.IsParsevalFrame`. -/
theorem isParsevalFrameSeq_iff_isParsevalFrame {v : ι → H} :
    IsParsevalFrameSeq 𝕜 v ↔ InnerProductSpace.IsParsevalFrame 𝕜 v := by
  rw [isParsevalFrameSeq_iff, InnerProductSpace.isParsevalFrame_iff,
    InnerProductSpace.isHilbertFrame_iff]
  refine ⟨fun hx ↦ ⟨zero_lt_one, le_rfl, fun x ↦ ?_⟩, fun ⟨_, _, hx⟩ x ↦ ?_⟩
  · obtain ⟨hs, heq⟩ := hx x; exact ⟨hs, by simp [heq], by simp [heq]⟩
  · obtain ⟨hs, hle1, hle2⟩ := hx x
    exact ⟨hs, le_antisymm (by simpa using hle2) (by simpa using hle1)⟩

/-- Every Parseval frame is a `1`-tight frame. -/
theorem IsParsevalFrameSeq.isTightFrameWithBound {v : ι → H} (hf : IsParsevalFrameSeq 𝕜 v) :
    IsTightFrameWithBound 𝕜 v 1 :=
  ⟨zero_lt_one, fun x ↦ ⟨(hf x).1, by simp [(hf x).2]⟩⟩

/-- Every Parseval frame is a tight frame sequence. -/
theorem IsParsevalFrameSeq.isTightFrameSeq {v : ι → H} (hf : IsParsevalFrameSeq 𝕜 v) :
    IsTightFrameSeq 𝕜 v := ⟨1, hf.isTightFrameWithBound⟩

/-- Every Parseval frame is an ordinary frame sequence. -/
theorem IsParsevalFrameSeq.isFrameSeq {v : ι → H} (hf : IsParsevalFrameSeq 𝕜 v) :
    IsFrameSeq 𝕜 v := hf.isTightFrameSeq.isFrameSeq

/-- Norm preservation `‖analysisOp v x‖ = ‖x‖` for a Parseval frame. -/
theorem IsParsevalFrameSeq.norm_analysisOp {v : ι → H} (hf : IsParsevalFrameSeq 𝕜 v) (x : H) :
    ‖analysisOp (𝕜 := 𝕜) v x‖ = ‖x‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_analysisOp_sq hf.isFrameSeq.isBesselSeq, (hf x).2]

/-- Every `HilbertBasis` is a Parseval frame sequence. -/
theorem isParsevalFrameSeq_hilbertBasis (b : HilbertBasis ι 𝕜 H) : IsParsevalFrameSeq 𝕜 b :=
  isParsevalFrameSeq_iff_isParsevalFrame.mpr b.isParsevalFrame

/-- Every `HilbertBasis` is an ordinary frame sequence. -/
theorem isFrameSeq_hilbertBasis (b : HilbertBasis ι 𝕜 H) : IsFrameSeq 𝕜 b :=
  (isParsevalFrameSeq_hilbertBasis b).isFrameSeq

end OrdinaryFrames

/-! ### $K$-frames, tight $K$-frames, Parseval $K$-frames, and unilateral shift example -/

section KFrames

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H]

/-- An indexed family `v : ι → H` is a `K`-frame with positive bounds `A, B > 0` if
`i ↦ ‖⟪v i, x⟫_𝕜‖ ^ 2` is summable and satisfies
`A * ‖K.adjoint x‖ ^ 2 ≤ ∑' i, ‖⟪v i, x⟫_𝕜‖ ^ 2 ≤ B * ‖x‖ ^ 2` for every `x : H`. -/
def IsKFrameWithBounds (K : H →L[𝕜] H) (v : ι → H) (A B : ℝ) : Prop :=
  0 < A ∧ 0 < B ∧ ∀ x : H, Summable (fun i ↦ ‖⟪v i, x⟫_𝕜‖ ^ 2) ∧
    A * ‖K.adjoint x‖ ^ 2 ≤ (∑' i, ‖⟪v i, x⟫_𝕜‖ ^ 2) ∧
    (∑' i, ‖⟪v i, x⟫_𝕜‖ ^ 2) ≤ B * ‖x‖ ^ 2

/-- Definitional equation for `IsKFrameWithBounds`. -/
theorem isKFrameWithBounds_def (K : H →L[𝕜] H) (v : ι → H) (A B : ℝ) :
    IsKFrameWithBounds K v A B =
      (0 < A ∧ 0 < B ∧ ∀ x : H, Summable (fun i ↦ ‖⟪v i, x⟫_𝕜‖ ^ 2) ∧
        A * ‖K.adjoint x‖ ^ 2 ≤ (∑' i, ‖⟪v i, x⟫_𝕜‖ ^ 2) ∧
        (∑' i, ‖⟪v i, x⟫_𝕜‖ ^ 2) ≤ B * ‖x‖ ^ 2) := rfl

/-- Characterization of `IsKFrameWithBounds`. -/
@[simp, grind =] theorem isKFrameWithBounds_iff {K : H →L[𝕜] H} {v : ι → H} {A B : ℝ} :
    IsKFrameWithBounds K v A B ↔
      0 < A ∧ 0 < B ∧ ∀ x : H, Summable (fun i ↦ ‖⟪v i, x⟫_𝕜‖ ^ 2) ∧
        A * ‖K.adjoint x‖ ^ 2 ≤ (∑' i, ‖⟪v i, x⟫_𝕜‖ ^ 2) ∧
        (∑' i, ‖⟪v i, x⟫_𝕜‖ ^ 2) ≤ B * ‖x‖ ^ 2 := Iff.rfl

/-- An indexed family `v : ι → H` is a `K`-frame for `H` if it admits `K`-frame bounds `A, B > 0`.
-/
def IsKFrame (K : H →L[𝕜] H) (v : ι → H) : Prop := ∃ A B : ℝ, IsKFrameWithBounds K v A B

/-- Definitional equation for `IsKFrame`. -/
theorem isKFrame_def (K : H →L[𝕜] H) (v : ι → H) :
    IsKFrame K v = ∃ A B : ℝ, IsKFrameWithBounds K v A B := rfl

/-- Characterization of `IsKFrame`. -/
@[grind =] theorem isKFrame_iff {K : H →L[𝕜] H} {v : ι → H} :
    IsKFrame K v ↔ ∃ A B : ℝ, IsKFrameWithBounds K v A B := Iff.rfl

/-- Packaging `IsKFrameWithBounds` into `IsKFrame`. -/
theorem IsKFrameWithBounds.isKFrame {K : H →L[𝕜] H} {v : ι → H} {A B : ℝ}
    (hv : IsKFrameWithBounds K v A B) : IsKFrame K v := ⟨A, B, hv⟩

/-- An indexed family `v : ι → H` is an `A`-tight `K`-frame if `0 < A` and
`A * ‖K.adjoint x‖ ^ 2 = ∑' i, ‖⟪v i, x⟫_𝕜‖ ^ 2` (with summability) for every `x : H`. -/
def IsTightKFrameWithBound (K : H →L[𝕜] H) (v : ι → H) (A : ℝ) : Prop :=
  0 < A ∧ ∀ x : H, Summable (fun i ↦ ‖⟪v i, x⟫_𝕜‖ ^ 2) ∧
    A * ‖K.adjoint x‖ ^ 2 = ∑' i, ‖⟪v i, x⟫_𝕜‖ ^ 2

/-- Definitional equation for `IsTightKFrameWithBound`. -/
theorem isTightKFrameWithBound_def (K : H →L[𝕜] H) (v : ι → H) (A : ℝ) :
    IsTightKFrameWithBound K v A =
      (0 < A ∧ ∀ x : H, Summable (fun i ↦ ‖⟪v i, x⟫_𝕜‖ ^ 2) ∧
        A * ‖K.adjoint x‖ ^ 2 = ∑' i, ‖⟪v i, x⟫_𝕜‖ ^ 2) := rfl

/-- Characterization of `IsTightKFrameWithBound`. -/
@[simp, grind =] theorem isTightKFrameWithBound_iff {K : H →L[𝕜] H} {v : ι → H} {A : ℝ} :
    IsTightKFrameWithBound K v A ↔
      0 < A ∧ ∀ x : H, Summable (fun i ↦ ‖⟪v i, x⟫_𝕜‖ ^ 2) ∧
        A * ‖K.adjoint x‖ ^ 2 = ∑' i, ‖⟪v i, x⟫_𝕜‖ ^ 2 := Iff.rfl

/-- An indexed family `v : ι → H` is a tight `K`-frame if it is `A`-tight for some `A > 0`. -/
def IsTightKFrame (K : H →L[𝕜] H) (v : ι → H) : Prop := ∃ A : ℝ, IsTightKFrameWithBound K v A

/-- Definitional equation for `IsTightKFrame`. -/
theorem isTightKFrame_def (K : H →L[𝕜] H) (v : ι → H) :
    IsTightKFrame K v = ∃ A : ℝ, IsTightKFrameWithBound K v A := rfl

/-- Characterization of `IsTightKFrame`. -/
@[grind =] theorem isTightKFrame_iff {K : H →L[𝕜] H} {v : ι → H} :
    IsTightKFrame K v ↔ ∃ A : ℝ, IsTightKFrameWithBound K v A := Iff.rfl

/-- An indexed family `v : ι → H` is a Parseval `K`-frame if `i ↦ ‖⟪v i, x⟫_𝕜‖ ^ 2` is summable
and `‖K.adjoint x‖ ^ 2 = ∑' i, ‖⟪v i, x⟫_𝕜‖ ^ 2` for every `x : H`. -/
def IsParsevalKFrame (K : H →L[𝕜] H) (v : ι → H) : Prop :=
  ∀ x : H, Summable (fun i ↦ ‖⟪v i, x⟫_𝕜‖ ^ 2) ∧ ‖K.adjoint x‖ ^ 2 = ∑' i, ‖⟪v i, x⟫_𝕜‖ ^ 2

/-- Definitional equation for `IsParsevalKFrame`. -/
theorem isParsevalKFrame_def (K : H →L[𝕜] H) (v : ι → H) :
    IsParsevalKFrame K v =
      ∀ x : H, Summable (fun i ↦ ‖⟪v i, x⟫_𝕜‖ ^ 2) ∧
        ‖K.adjoint x‖ ^ 2 = ∑' i, ‖⟪v i, x⟫_𝕜‖ ^ 2 := rfl

/-- Characterization of `IsParsevalKFrame`. -/
@[simp, grind =] theorem isParsevalKFrame_iff {K : H →L[𝕜] H} {v : ι → H} :
    IsParsevalKFrame K v ↔
      ∀ x : H, Summable (fun i ↦ ‖⟪v i, x⟫_𝕜‖ ^ 2) ∧
        ‖K.adjoint x‖ ^ 2 = ∑' i, ‖⟪v i, x⟫_𝕜‖ ^ 2 := Iff.rfl

/-- Every Parseval `K`-frame is a `1`-tight `K`-frame. -/
theorem IsParsevalKFrame.isTightKFrameWithBound {K : H →L[𝕜] H} {v : ι → H}
    (hv : IsParsevalKFrame K v) : IsTightKFrameWithBound K v 1 :=
  ⟨zero_lt_one, fun x ↦ ⟨(hv x).1, by simp [(hv x).2]⟩⟩

/-- Every Parseval `K`-frame is a tight `K`-frame. -/
theorem IsParsevalKFrame.isTightKFrame {K : H →L[𝕜] H} {v : ι → H}
    (hv : IsParsevalKFrame K v) : IsTightKFrame K v := ⟨1, hv.isTightKFrameWithBound⟩

/-- Every `A`-tight `K`-frame is a `K`-frame with bounds `(A, A * ‖K.adjoint‖ ^ 2 + 1)`. -/
theorem IsTightKFrameWithBound.isKFrameWithBounds {K : H →L[𝕜] H} {v : ι → H} {A : ℝ}
    (hv : IsTightKFrameWithBound K v A) :
    IsKFrameWithBounds K v A (A * ‖K.adjoint‖ ^ 2 + 1) := by
  have hA : 0 < A := hv.1
  refine ⟨hA, by positivity, fun x ↦ ⟨(hv.2 x).1, (hv.2 x).2.le, ?_⟩⟩
  rw [← (hv.2 x).2]
  calc A * ‖K.adjoint x‖ ^ 2 ≤ A * (‖K.adjoint‖ * ‖x‖) ^ 2 := by
        gcongr; exact K.adjoint.le_opNorm x
    _ = (A * ‖K.adjoint‖ ^ 2) * ‖x‖ ^ 2 := by ring
    _ ≤ (A * ‖K.adjoint‖ ^ 2 + 1) * ‖x‖ ^ 2 := by nlinarith [sq_nonneg ‖x‖]

/-- Every tight `K`-frame is a `K`-frame. -/
theorem IsTightKFrame.isKFrame {K : H →L[𝕜] H} {v : ι → H} (hv : IsTightKFrame K v) :
    IsKFrame K v := let ⟨_, hA⟩ := hv; hA.isKFrameWithBounds.isKFrame

/-- Every Parseval `K`-frame is a `K`-frame. -/
theorem IsParsevalKFrame.isKFrame {K : H →L[𝕜] H} {v : ι → H} (hv : IsParsevalKFrame K v) :
    IsKFrame K v := hv.isTightKFrame.isKFrame

/-- For `K = ContinuousLinearMap.id 𝕜 H`, `IsKFrameWithBounds` coincides with
`IsFrameWithBounds`. -/
theorem isKFrameWithBounds_id_iff {v : ι → H} {A B : ℝ} :
    IsKFrameWithBounds (.id 𝕜 H) v A B ↔ IsFrameWithBounds 𝕜 v A B := by
  simp [isKFrameWithBounds_iff, isFrameWithBounds_iff, adjoint_id]

/-- For `K = ContinuousLinearMap.id 𝕜 H`, `IsKFrame` coincides with `IsFrameSeq`. -/
theorem isKFrame_id_iff_isFrameSeq {v : ι → H} :
    IsKFrame (.id 𝕜 H) v ↔ IsFrameSeq 𝕜 v := exists₂_congr fun _ _ ↦ isKFrameWithBounds_id_iff

/-- For `K = ContinuousLinearMap.id 𝕜 H`, `IsTightKFrameWithBound` coincides with
`IsTightFrameWithBound`. -/
theorem isTightKFrameWithBound_id_iff {v : ι → H} {A : ℝ} :
    IsTightKFrameWithBound (.id 𝕜 H) v A ↔ IsTightFrameWithBound 𝕜 v A := by
  simp [isTightKFrameWithBound_iff, isTightFrameWithBound_iff, adjoint_id, eq_comm]

/-- For `K = ContinuousLinearMap.id 𝕜 H`, `IsTightKFrame` coincides with `IsTightFrameSeq`. -/
theorem isTightKFrame_id_iff_isTightFrameSeq {v : ι → H} :
    IsTightKFrame (.id 𝕜 H) v ↔ IsTightFrameSeq 𝕜 v :=
  exists_congr fun _ ↦ isTightKFrameWithBound_id_iff

/-- For `K = ContinuousLinearMap.id 𝕜 H`, `IsParsevalKFrame` coincides with
`IsParsevalFrameSeq`. -/
theorem isParsevalKFrame_id_iff_isParsevalFrameSeq {v : ι → H} :
    IsParsevalKFrame (.id 𝕜 H) v ↔ IsParsevalFrameSeq 𝕜 v := by
  simp [isParsevalKFrame_iff, isParsevalFrameSeq_iff, adjoint_id, eq_comm]

/-- For `K = 0`, `v` is a `0`-frame if and only if `v` is a Bessel sequence. -/
theorem isKFrame_zero_iff_isBesselSeq {v : ι → H} :
    IsKFrame (0 : H →L[𝕜] H) v ↔ IsBesselSeq 𝕜 v := by
  refine ⟨fun ⟨A, B, _, hB, hx⟩ ↦ ⟨B, hB, fun x ↦ ⟨(hx x).1, (hx x).2.2⟩⟩,
    fun ⟨B, hB, hx⟩ ↦ ⟨1, B, zero_lt_one, hB, fun x ↦ ⟨(hx x).1, ?_, (hx x).2⟩⟩⟩
  simp only [map_zero, zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero]
  exact tsum_nonneg fun _ ↦ sq_nonneg _

/-- Every ordinary `(A, B)`-frame is a `K`-frame with bounds `(A / (‖K.adjoint‖ ^ 2 + 1), B)` for
every bounded operator `K : H →L[𝕜] H`. -/
theorem IsFrameWithBounds.isKFrameWithBounds {v : ι → H} {A B : ℝ}
    (hf : IsFrameWithBounds 𝕜 v A B) (K : H →L[𝕜] H) :
    IsKFrameWithBounds K v (A / (‖K.adjoint‖ ^ 2 + 1)) B := by
  have hA : 0 < A := hf.1
  have hden : 0 < ‖K.adjoint‖ ^ 2 + 1 := by positivity
  refine ⟨div_pos hA hden, hf.2.1, fun x ↦ ⟨(hf.2.2 x).1, ?_, (hf.2.2 x).2.2⟩⟩
  refine le_trans ?_ (hf.2.2 x).2.1
  rw [div_mul_eq_mul_div, div_le_iff₀ hden]
  calc A * ‖K.adjoint x‖ ^ 2 ≤ A * (‖K.adjoint‖ * ‖x‖) ^ 2 := by
        gcongr; exact K.adjoint.le_opNorm x
    _ = A * (‖K.adjoint‖ ^ 2 * ‖x‖ ^ 2) := by ring
    _ ≤ A * ‖x‖ ^ 2 * (‖K.adjoint‖ ^ 2 + 1) := by nlinarith [sq_nonneg ‖x‖]

/-- Every ordinary frame for `H` is a `K`-frame for every bounded operator `K : H →L[𝕜] H`. -/
theorem IsFrameSeq.isKFrame {v : ι → H} (hf : IsFrameSeq 𝕜 v) (K : H →L[𝕜] H) :
    IsKFrame K v := by obtain ⟨A, B, hAB⟩ := hf; exact (hAB.isKFrameWithBounds K).isKFrame

/-- Every `K`-frame with bounds `(A, B)` is Bessel with bound `B`. -/
theorem IsKFrameWithBounds.isBesselWithBound {K : H →L[𝕜] H} {v : ι → H} {A B : ℝ}
    (hv : IsKFrameWithBounds K v A B) : IsBesselWithBound 𝕜 v B :=
  ⟨hv.2.1, fun x ↦ ⟨(hv.2.2 x).1, (hv.2.2 x).2.2⟩⟩

/-- Every `K`-frame is a Bessel sequence. -/
theorem IsKFrame.isBesselSeq {K : H →L[𝕜] H} {v : ι → H} (hv : IsKFrame K v) :
    IsBesselSeq 𝕜 v := let ⟨_, _, hAB⟩ := hv; hAB.isBesselWithBound.isBesselSeq

end KFrames

/-! ### Orthonormal synthesis identity and unilateral right shift on a `HilbertBasis` -/

section OrthonormalAndShift

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Action of `analysisOp` on the `i`-th basis vector equals `lp.single 2 i 1`. -/
theorem analysisOp_orthonormal_self [DecidableEq ι] {v : ι → H} (hv : Orthonormal 𝕜 v) (i : ι) :
    analysisOp (𝕜 := 𝕜) v (v i) = lp.single 2 i 1 := by
  ext j
  rw [analysisOp_apply (isBesselSeq_of_orthonormal hv), orthonormal_iff_ite.mp hv j i,
    lp.single_apply, Pi.single_apply, eq_comm]

private lemma orthonormal_basisRightShift_seq (e : HilbertBasis ℕ 𝕜 H) :
    Orthonormal 𝕜 (fun n ↦ e (n + 1)) :=
  e.orthonormal.comp (fun n ↦ n + 1) fun _ _ h ↦ Nat.succ.inj h

variable [CompleteSpace H]

/-- For any orthonormal family `x : ι → H`, `analysisOp x ∘L synthesisOp x = .id`. -/
theorem analysisOp_comp_synthesisOp_of_orthonormal {x : ι → H} (hx : Orthonormal 𝕜 x) :
    analysisOp x ∘L synthesisOp x = .id 𝕜 (lp (fun _ : ι ↦ 𝕜) 2) := by
  classical
  have hb : IsBesselSeq 𝕜 x := isBesselSeq_of_orthonormal hx
  let T : lp (fun _ : ι ↦ 𝕜) 2 →L[𝕜] lp (fun _ : ι ↦ 𝕜) 2 := analysisOp x ∘L synthesisOp x
  have hsingle : ∀ (j : ι) (c : 𝕜), T (lp.single 2 j c) = lp.single 2 j c := fun j c ↦ by
    ext i
    simp [T, synthesisOp_single hb, analysisOp_orthonormal_self hx, lp.single_apply,
      Pi.single_apply]
  ext a i
  have ha := lp.hasSum_single (E := fun _ : ι ↦ 𝕜) (p := 2) (by norm_num) a
  have hTa : HasSum (fun j ↦ lp.single 2 j (a j)) (T a) := by
    simpa [hsingle] using T.hasSum ha
  rw [hTa.unique ha, id_apply]

/-- Norm preservation `‖synthesisOp x a‖ = ‖a‖` for any orthonormal family `x : ι → H`. -/
theorem norm_synthesisOp_of_orthonormal {x : ι → H} (hx : Orthonormal 𝕜 x)
    (a : lp (fun _ : ι ↦ 𝕜) 2) : ‖synthesisOp x a‖ = ‖a‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have hadj : RCLike.re ⟪(analysisOp x ∘L synthesisOp x) a, a⟫_𝕜 =
      ‖synthesisOp (𝕜 := 𝕜) x a‖ ^ 2 := by
    rw [comp_apply, ← adjoint_synthesisOp, ContinuousLinearMap.adjoint_inner_left,
      inner_self_eq_norm_sq]
  rw [← hadj, analysisOp_comp_synthesisOp_of_orthonormal hx, id_apply, inner_self_eq_norm_sq]

/-- Injectivity of `synthesisOp x` for any orthonormal family `x : ι → H`. -/
theorem injective_synthesisOp_of_orthonormal {x : ι → H} (hx : Orthonormal 𝕜 x) :
    Function.Injective (synthesisOp (𝕜 := 𝕜) x) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  exact norm_eq_zero.mp (by rw [← norm_synthesisOp_of_orthonormal hx, ha, norm_zero])

/-- The unilateral right shift `K : H →L[𝕜] H` along a countable orthonormal basis
`e : HilbertBasis ℕ 𝕜 H`, sending `e n` to `e (n + 1)` for every `n : ℕ`. -/
def basisRightShift (e : HilbertBasis ℕ 𝕜 H) : H →L[𝕜] H :=
  synthesisOp (𝕜 := 𝕜) (fun n ↦ e (n + 1)) ∘L analysisOp (𝕜 := 𝕜) e

/-- Definitional equation for `basisRightShift`. -/
theorem basisRightShift_def (e : HilbertBasis ℕ 𝕜 H) :
    basisRightShift e = synthesisOp (𝕜 := 𝕜) (fun n ↦ e (n + 1)) ∘L analysisOp (𝕜 := 𝕜) e := rfl

/-- Action of `basisRightShift e` on basis vectors: `basisRightShift e (e n) = e (n + 1)`. -/
@[simp, grind =] theorem basisRightShift_apply_basis (e : HilbertBasis ℕ 𝕜 H) (n : ℕ) :
    basisRightShift e (e n) = e (n + 1) := by
  rw [basisRightShift_def, comp_apply, analysisOp_orthonormal_self e.orthonormal n,
    synthesisOp_single (isBesselSeq_of_orthonormal (orthonormal_basisRightShift_seq e)), one_smul]

/-- Orthonormality of the shifted sequence `n ↦ basisRightShift e (e n)`. -/
theorem orthonormal_map_basisRightShift (e : HilbertBasis ℕ 𝕜 H) :
    Orthonormal 𝕜 (fun n ↦ basisRightShift e (e n)) := by
  simpa only [basisRightShift_apply_basis] using orthonormal_basisRightShift_seq e

/-- Explicit operator factorization of `(basisRightShift e).adjoint`. -/
theorem adjoint_basisRightShift (e : HilbertBasis ℕ 𝕜 H) :
    (basisRightShift e).adjoint =
      synthesisOp (𝕜 := 𝕜) e ∘L analysisOp (𝕜 := 𝕜) (fun n ↦ e (n + 1)) := by
  rw [basisRightShift_def, adjoint_comp, adjoint_analysisOp, adjoint_synthesisOp]

/-- The adjoint of `basisRightShift e` annihilates `e 0`. -/
@[simp, grind =] theorem adjoint_basisRightShift_apply_zero (e : HilbertBasis ℕ 𝕜 H) :
    (basisRightShift e).adjoint (e 0) = 0 := by
  have h0 : analysisOp (𝕜 := 𝕜) (fun n ↦ e (n + 1)) (e 0) = 0 := by
    ext n
    rw [analysisOp_apply (isBesselSeq_of_orthonormal (orthonormal_basisRightShift_seq e)),
      lp.coeFn_zero, Pi.zero_apply]
    exact e.orthonormal.2 (Nat.succ_ne_zero n)
  rw [adjoint_basisRightShift, comp_apply, h0, map_zero]

/-- Unconditional series expansion `(basisRightShift e).adjoint x = ∑' n, ⟪K (e n), x⟫_𝕜 • e n`
for every `x : H`. -/
theorem hasSum_adjoint_basisRightShift (e : HilbertBasis ℕ 𝕜 H) (x : H) :
    HasSum (fun n ↦ ⟪basisRightShift e (e n), x⟫_𝕜 • e n) ((basisRightShift e).adjoint x) := by
  have hs := isBesselSeq_of_orthonormal (orthonormal_basisRightShift_seq e)
  have he := isBesselSeq_of_orthonormal e.orthonormal
  rw [adjoint_basisRightShift, comp_apply]
  simpa [analysisOp_apply hs, basisRightShift_apply_basis] using
    hasSum_synthesisOp he (analysisOp (𝕜 := 𝕜) (fun n ↦ e (n + 1)) x)

/-- The shifted basis sequence `n ↦ basisRightShift e (e n)` is not an ordinary frame for `H`
(since `e 0 ≠ 0` is orthogonal to every `e (n + 1)`). -/
theorem not_isFrameSeq_basisRightShift (e : HilbertBasis ℕ 𝕜 H) :
    ¬ IsFrameSeq 𝕜 (fun n ↦ basisRightShift e (e n)) := by
  intro hf
  have he0 : e 0 = 0 := hf.eq_zero_of_forall_inner_eq_zero fun n ↦ by
    rw [basisRightShift_apply_basis]; exact e.orthonormal.2 (Nat.succ_ne_zero n)
  have hnorm : ‖e 0‖ = 1 := e.orthonormal.1 0
  rw [he0, norm_zero] at hnorm
  exact zero_ne_one hnorm

/-- The shifted basis sequence `n ↦ basisRightShift e (e n)` is a Parseval
`(basisRightShift e)`-frame for `H`. -/
theorem isParsevalKFrame_basisRightShift (e : HilbertBasis ℕ 𝕜 H) :
    IsParsevalKFrame (basisRightShift e) (fun n ↦ basisRightShift e (e n)) := by
  have horth : Orthonormal 𝕜 (fun n ↦ basisRightShift e (e n)) := orthonormal_map_basisRightShift e
  have hb : IsBesselSeq 𝕜 (fun n ↦ basisRightShift e (e n)) := isBesselSeq_of_orthonormal horth
  intro x
  refine ⟨hb.summable x, ?_⟩
  have heq : (fun n ↦ basisRightShift e (e n)) = fun n ↦ e (n + 1) :=
    funext (basisRightShift_apply_basis e)
  rw [← norm_analysisOp_sq hb x, adjoint_basisRightShift, comp_apply,
    norm_synthesisOp_of_orthonormal e.orthonormal, heq]

/-- Witness that the synthesis operator of a `K`-frame need not be surjective. -/
theorem not_surjective_synthesisOp_basisRightShift (e : HilbertBasis ℕ 𝕜 H) :
    ¬ Function.Surjective (synthesisOp (𝕜 := 𝕜) (fun n ↦ basisRightShift e (e n))) := by
  intro hsurj
  obtain ⟨a, ha⟩ := hsurj (e 0)
  have hb := isBesselSeq_of_orthonormal (orthonormal_map_basisRightShift e)
  have h0 : analysisOp (𝕜 := 𝕜) (fun n ↦ basisRightShift e (e n)) (e 0) = 0 := by
    ext n
    rw [analysisOp_apply hb, basisRightShift_apply_basis, lp.coeFn_zero, Pi.zero_apply]
    exact e.orthonormal.2 (Nat.succ_ne_zero n)
  have hinner : ⟪e 0, e 0⟫_𝕜 = 0 := by
    calc ⟪e 0, e 0⟫_𝕜 = ⟪synthesisOp (𝕜 := 𝕜) (fun n ↦ basisRightShift e (e n)) a, e 0⟫_𝕜 := by
          rw [ha]
      _ = ⟪a, analysisOp (𝕜 := 𝕜) (fun n ↦ basisRightShift e (e n)) (e 0)⟫_𝕜 :=
          inner_synthesisOp_left _ _ _
      _ = 0 := by rw [h0, inner_zero_right]
  rw [inner_self_eq_norm_sq_to_K, e.orthonormal.1 0] at hinner
  norm_num at hinner

/-- Witness that the analysis operator of a `K`-frame need not be injective. -/
theorem not_injective_analysisOp_basisRightShift (e : HilbertBasis ℕ 𝕜 H) :
    ¬ Function.Injective (analysisOp (𝕜 := 𝕜) (fun n ↦ basisRightShift e (e n))) := by
  intro hinj
  have hb := isBesselSeq_of_orthonormal (orthonormal_map_basisRightShift e)
  have h0 : analysisOp (𝕜 := 𝕜) (fun n ↦ basisRightShift e (e n)) (e 0) =
      analysisOp (𝕜 := 𝕜) (fun n ↦ basisRightShift e (e n)) 0 := by
    ext n
    have hmap0 : analysisOp (𝕜 := 𝕜) (fun n ↦ basisRightShift e (e n)) (0 : H) = 0 := map_zero _
    rw [analysisOp_apply hb, basisRightShift_apply_basis, hmap0, lp.coeFn_zero, Pi.zero_apply]
    exact e.orthonormal.2 (Nat.succ_ne_zero n)
  have he0 : e 0 = 0 := hinj h0
  have hnorm : ‖e 0‖ = 1 := e.orthonormal.1 0
  rw [he0, norm_zero] at hnorm
  exact zero_ne_one hnorm

/-- Witness that the frame operator of a `K`-frame need not be invertible. -/
theorem not_isUnit_frameOp_basisRightShift (e : HilbertBasis ℕ 𝕜 H) :
    ¬ IsUnit (frameOp (𝕜 := 𝕜) (fun n ↦ basisRightShift e (e n))) := by
  intro hunit
  have hinj := (ContinuousLinearMap.isUnit_iff_bijective.mp hunit).1
  refine not_injective_analysisOp_basisRightShift e fun x y hxy ↦ hinj ?_
  simp only [frameOp_apply, hxy]

end OrthonormalAndShift

end Papers.arxiv_2407_00857
