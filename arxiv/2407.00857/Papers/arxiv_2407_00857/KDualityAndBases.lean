module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Najib Khachiaa, "$K-$frames for Super
   Hilbert Spaces", arXiv:2407.00857, https://arxiv.org/abs/2407.00857v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_00857.Preliminaries

/-!
# $K$-Duality, $K$-Minimal Frames, and $K$-Orthonormal Bases

This module formalizes the second half of Section 1 of the paper: Loewner-order, range-inclusion,
and duality characterizations of $K$-frames, $K$-minimal frames, operator isometries and
co-isometries, $K$-orthonormal bases, their isometric parametrization, their unique $K$-dual,
their unconditional adjoint stability, and the sharp co-isometry equivalences with the
`ℓ²(ℕ, ℂ)` shift counterexample to Proposition 1.19, proved under standard Lean axioms.

## Main declarations

* Characterizations and $K$-duality: `IsBesselSeq.smul_comp_adjoint_le_frameOp_iff`,
  `isKFrame_iff_exists_loewner_le_frameOp`, `isKFrame_iff_range_le_range_synthesisOp`,
  `IsKDualFrame`, `isKDualFrame_iff_synthesisOp_comp_analysisOp`,
  `isKFrame_iff_exists_isKDualFrame`, `IsKDualFrame.isKDualFrame_adjoint`,
  `IsKDualFrame.hasSum_adjoint`, `IsKDualFrame.isKFrame_adjoint`,
  `IsKDualFrame.interchangeable_iff_isSelfAdjoint`, `IsFrameSeq.isKFrame_map`.
* $K$-minimal frames: `IsKMinimalFrame`, `isKMinimalFrame_iff_ker_eq_bot`,
  `IsRieszBasis.isKMinimalFrame_id`, `isKMinimalFrame_id_iff_exists_isRieszBasis`,
  `IsKMinimalFrame.ne_zero`, `IsKMinimalFrame.existsUnique_isKDualFrame`,
  `isKMinimalFrame_iff_existsUnique_isKDualFrame`.
* $K$-orthonormal bases, isometries, and co-isometries: `IsOperatorIsometry`, `IsCoisometry`,
  `IsOrthonormalBasisSeq`, `IsOrthonormalBasisSeq.hilbertBasis`, `lpSingleHilbertBasis`,
  `IsKOrthonormalBasis`, `frameOp_eq_comp_adjoint_of_isKOrthonormalBasis`,
  `IsKOrthonormalBasis.frameOp_comp_self`, `isKOrthonormalBasis_iff_exists_isOperatorIsometry`,
  `IsKOrthonormalBasis.isKDualFrame_adjoint`, `IsKOrthonormalBasis.isKMinimalFrame`,
  `IsKOrthonormalBasis.existsUnique_isKDualFrame`,
  `IsKOrthonormalBasis.eq_adjoint_of_isKDualFrame`,
  `IsKOrthonormalBasis.isKOrthonormalBasis_adjoint`, `counterexample_prop1_19`,
  `IsKOrthonormalBasis.isCoisometry_iff_isOrthonormalBasisSeq`,
  `IsKOrthonormalBasis.isOperatorIsometry_iff_isOrthonormalBasisSeq_adjoint`.

## Source correspondence

From Section 1 of `main.tex` (`arXiv:2407.00857v1`):

* Proposition 1.8 (lines 110–116): `isKFrame_iff_exists_loewner_le_frameOp`.
* Proposition 1.9 (, lines 118–124): `isKFrame_iff_range_le_range_synthesisOp`.
* Proposition 1.10 (lines 127–134): `IsKDualFrame`, `isKFrame_iff_exists_isKDualFrame`.
* Remark 1.11 (lines 136–142): `IsKDualFrame.hasSum_adjoint`,
  `IsKDualFrame.isKDualFrame_adjoint`, `IsKDualFrame.isKFrame_adjoint`,
  `IsKDualFrame.interchangeable_iff_isSelfAdjoint`.
* Proposition 1.12 (, lines 143–145): `IsFrameSeq.isKFrame_map`.
* Definition 1.13 (lines 146–148): `IsKMinimalFrame`, `isKMinimalFrame_iff_ker_eq_bot`,
  `IsRieszBasis.isKMinimalFrame_id`.
* Remark 1.14 (lines 149–151): `IsKMinimalFrame.ne_zero`.
* Proposition 1.15 (lines 152–158): `IsKMinimalFrame.existsUnique_isKDualFrame`,
  `isKMinimalFrame_iff_existsUnique_isKDualFrame`.
* Definition 1.16 (lines 159–164): `IsKOrthonormalBasis`, `IsOrthonormalBasisSeq`,
  `HilbertBasis.isOrthonormalBasisSeq`, `IsOrthonormalBasisSeq.hilbertBasis`,
  `IsOperatorIsometry`, `IsCoisometry`.
* Theorem 1.17 (lines 165–171, correcting the minor slip `x_n = T u_n` to `x_n = L u_n`):
  `isKOrthonormalBasis_iff_exists_isOperatorIsometry`,
  `isKOrthonormalBasis_iff_exists_isOperatorIsometry_of_seq`.
* Proposition 1.18 (, lines 172–174):
  `frameOp_eq_comp_adjoint_of_isKOrthonormalBasis`, `IsKOrthonormalBasis.isKDualFrame_adjoint`,
  `IsKOrthonormalBasis.isKMinimalFrame`, `IsKOrthonormalBasis.existsUnique_isKDualFrame`,
  `IsKOrthonormalBasis.eq_adjoint_of_isKDualFrame`.
* Proposition 1.19 (, lines 175–181):
  `IsKOrthonormalBasis.isKOrthonormalBasis_adjoint`, `counterexample_prop1_19`,
  `IsKOrthonormalBasis.isCoisometry_iff_isOrthonormalBasisSeq`,
  `IsKOrthonormalBasis.isOperatorIsometry_iff_isOrthonormalBasisSeq_adjoint`.

## Formalization Notes

* In Proposition 1.19 (, lines 175–181 of `arXiv:2407.00857v1`), condition (i)
  (`{K^* x_n}` is a `K^*`-orthonormal basis) holds unconditionally for every bounded operator `K`
  and every `K`-orthonormal basis `{x_n}` (`IsKOrthonormalBasis.isKOrthonormalBasis_adjoint`). The
  unilateral right shift on `lp (fun _ : ℕ ↦ ℂ) 2` (`counterexample_prop1_19`) satisfies `K ≠ 0`
  and gives a `K`-orthonormal basis whose image under `K^*` is a `K^*`-orthonormal basis while
  `K` is not a co-isometry. The sharp equivalences characterize `IsCoisometry K` via `{x_n}`
  being an ordinary orthonormal basis (`IsKOrthonormalBasis.isCoisometry_iff_isOrthonormalBasisSeq`)
  and `IsOperatorIsometry K` via `{K^* x_n}` being an ordinary orthonormal basis
  (`IsKOrthonormalBasis.isOperatorIsometry_iff_isOrthonormalBasisSeq_adjoint`).
-/

@[expose] public section

noncomputable section

open Filter Set Topology ContinuousLinearMap
open scoped ComplexOrder ENNReal InnerProduct InnerProductSpace NNReal ComplexConjugate lp

namespace Papers.arxiv_2407_00857

/-! ### Operator, range, and $K$-duality characterizations of $K$-frames -/

section CharacterizationsAndDuality

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

section KDualDefs

/-- A sequence `f : ι → H` is a `K`-dual frame to `v : ι → H` if `f` is a Bessel sequence and
`K x = ∑' i, ⟪f i, x⟫_𝕜 • v i` unconditionally (`HasSum`) for every `x : H`. -/
def IsKDualFrame (K : H →L[𝕜] H) (v f : ι → H) : Prop :=
  IsBesselSeq 𝕜 f ∧ ∀ x : H, HasSum (fun i ↦ ⟪f i, x⟫_𝕜 • v i) (K x)

/-- Definitional equation for `IsKDualFrame`. -/
theorem isKDualFrame_def (K : H →L[𝕜] H) (v f : ι → H) :
    IsKDualFrame K v f =
      (IsBesselSeq 𝕜 f ∧ ∀ x : H, HasSum (fun i ↦ ⟪f i, x⟫_𝕜 • v i) (K x)) := rfl

/-- Characterization of `IsKDualFrame`. -/
@[simp, grind =] theorem isKDualFrame_iff {K : H →L[𝕜] H} {v f : ι → H} :
    IsKDualFrame K v f ↔
      IsBesselSeq 𝕜 f ∧ ∀ x : H, HasSum (fun i ↦ ⟪f i, x⟫_𝕜 • v i) (K x) := Iff.rfl

/-- Every `K`-dual frame is a Bessel sequence. -/
theorem IsKDualFrame.isBesselSeq {K : H →L[𝕜] H} {v f : ι → H} (hf : IsKDualFrame K v f) :
    IsBesselSeq 𝕜 f := hf.1

/-- Unconditional reconstruction `HasSum (fun i ↦ ⟪f i, x⟫_𝕜 • v i) (K x)` for a `K`-dual frame. -/
theorem IsKDualFrame.hasSum {K : H →L[𝕜] H} {v f : ι → H} (hf : IsKDualFrame K v f) (x : H) :
    HasSum (fun i ↦ ⟪f i, x⟫_𝕜 • v i) (K x) := hf.2 x

/-- Series identity `(∑' i, ⟪f i, x⟫_𝕜 • v i) = K x` for a `K`-dual frame. -/
theorem IsKDualFrame.tsum_eq {K : H →L[𝕜] H} {v f : ι → H} (hf : IsKDualFrame K v f) (x : H) :
    (∑' i, ⟪f i, x⟫_𝕜 • v i) = K x := (hf.2 x).tsum_eq

end KDualDefs

variable [CompleteSpace H]

private lemma isPositive_comp_adjoint_self (K : H →L[𝕜] H) :
    ContinuousLinearMap.IsPositive (K ∘L K.adjoint) := by
  simpa only [adjoint_adjoint] using ContinuousLinearMap.isPositive_adjoint_comp_self K.adjoint

/-- Fixed-constant Loewner characterization `(A : 𝕜) • (K ∘L K.adjoint) ≤ frameOp v` for a Bessel
sequence `v` and `A ≥ 0`. -/
theorem IsBesselSeq.smul_comp_adjoint_le_frameOp_iff {v : ι → H} (hv : IsBesselSeq 𝕜 v)
    (K : H →L[𝕜] H) {A : ℝ} (hA : 0 ≤ A) :
    (A : 𝕜) • (K ∘L K.adjoint) ≤ frameOp (𝕜 := 𝕜) v ↔
      ∀ x : H, A * ‖K.adjoint x‖ ^ 2 ≤ ∑' i, ‖⟪v i, x⟫_𝕜‖ ^ 2 := by
  have hsa : IsSelfAdjoint (frameOp (𝕜 := 𝕜) v - (A : 𝕜) • (K ∘L K.adjoint)) :=
    (isSelfAdjoint_frameOp v).sub
      ((isPositive_comp_adjoint_self K).smul_of_nonneg (RCLike.ofReal_nonneg.mpr hA)).isSelfAdjoint
  rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_def', and_iff_right hsa]
  refine forall_congr' fun x ↦ ?_
  have hKadj : RCLike.re ⟪(K ∘L K.adjoint) x, x⟫_𝕜 = ‖K.adjoint x‖ ^ 2 := by
    simpa only [adjoint_adjoint] using (K.adjoint.apply_norm_sq_eq_inner_adjoint_left x).symm
  simp only [ContinuousLinearMap.reApplyInnerSelf, sub_apply, smul_apply, inner_sub_left,
    inner_smul_left, RCLike.conj_ofReal, RCLike.re_ofReal_mul, map_sub,
    re_inner_frameOp_self hv, hKadj, sub_nonneg]

/-- **Loewner Characterization of $K$-Frames**: a Bessel sequence `v : ι → H` is a `K`-frame if and
only if there exists `A > 0` such that `(A : 𝕜) • (K ∘L K.adjoint) ≤ frameOp v`. -/
theorem isKFrame_iff_exists_loewner_le_frameOp {v : ι → H} (hv : IsBesselSeq 𝕜 v)
    (K : H →L[𝕜] H) :
    IsKFrame K v ↔ ∃ A : ℝ, 0 < A ∧ (A : 𝕜) • (K ∘L K.adjoint) ≤ frameOp (𝕜 := 𝕜) v := by
  refine ⟨fun ⟨A, B, hA, _, hx⟩ ↦ ⟨A, hA, (hv.smul_comp_adjoint_le_frameOp_iff K hA.le).mpr
    fun x ↦ (hx x).2.1⟩, fun ⟨A, hA, hle⟩ ↦ ?_⟩
  obtain ⟨B, hB⟩ := hv
  have hlow := (hB.isBesselSeq.smul_comp_adjoint_le_frameOp_iff K hA.le).mp hle
  exact ⟨A, B, hA, hB.pos, fun x ↦ ⟨hB.summable x, hlow x, hB.tsum_le x⟩⟩

/-- **Range-Inclusion Characterization of $K$-Frames**: a Bessel sequence `v : ι → H` is a `K`-frame
if and only if `LinearMap.range K ≤ LinearMap.range (synthesisOp v)`. -/
theorem isKFrame_iff_range_le_range_synthesisOp {v : ι → H} (hv : IsBesselSeq 𝕜 v)
    (K : H →L[𝕜] H) :
    IsKFrame K v ↔
      LinearMap.range (K : H →ₗ[𝕜] H) ≤
        LinearMap.range (synthesisOp (𝕜 := 𝕜) v : lp (fun _ : ι ↦ 𝕜) 2 →ₗ[𝕜] H) := by
  rw [isKFrame_iff_exists_loewner_le_frameOp hv K,
    range_le_iff_exists_pos_loewner_le K (synthesisOp (𝕜 := 𝕜) v), adjoint_synthesisOp,
    ← frameOp_def]
  refine ⟨fun ⟨A, hA, hle⟩ ↦ ⟨A⁻¹, inv_pos.mpr hA, ?_⟩,
    fun ⟨c, hc, hle⟩ ↦ ⟨c⁻¹, inv_pos.mpr hc, ?_⟩⟩
  · rw [ContinuousLinearMap.le_def] at hle ⊢
    have hpos := hle.smul_of_nonneg (RCLike.ofReal_nonneg.mpr (inv_nonneg.mpr hA.le))
    have hmul : ((A⁻¹ : ℝ) : 𝕜) * (A : 𝕜) = 1 := by
      rw [← RCLike.ofReal_mul, inv_mul_cancel₀ hA.ne', RCLike.ofReal_one]
    rw [smul_sub, smul_smul, hmul, one_smul] at hpos
    exact hpos
  · rw [ContinuousLinearMap.le_def] at hle ⊢
    have hpos := hle.smul_of_nonneg (RCLike.ofReal_nonneg.mpr (inv_nonneg.mpr hc.le))
    have hmul : ((c⁻¹ : ℝ) : 𝕜) * (c : 𝕜) = 1 := by
      rw [← RCLike.ofReal_mul, inv_mul_cancel₀ hc.ne', RCLike.ofReal_one]
    rw [smul_sub, smul_smul, hmul, one_smul] at hpos
    exact hpos

/-- Operator factorization characterization of `IsKDualFrame`: for a Bessel sequence `v`, `f` is a
`K`-dual frame to `v` if and only if `f` is Bessel and `synthesisOp v ∘L analysisOp f = K`. -/
theorem isKDualFrame_iff_synthesisOp_comp_analysisOp {v : ι → H} (hv : IsBesselSeq 𝕜 v)
    (K : H →L[𝕜] H) (f : ι → H) :
    IsKDualFrame K v f ↔ IsBesselSeq 𝕜 f ∧ synthesisOp v ∘L analysisOp f = K := by
  rw [isKDualFrame_iff]
  refine and_congr_right fun hf ↦ ?_
  have hsum : ∀ x : H, HasSum (fun i ↦ ⟪f i, x⟫_𝕜 • v i) ((synthesisOp v ∘L analysisOp f) x) :=
    fun x ↦ by
      simpa [comp_apply, analysisOp_apply hf] using hasSum_synthesisOp hv (analysisOp (𝕜 := 𝕜) f x)
  exact ⟨fun h ↦ ContinuousLinearMap.ext fun x ↦ (hsum x).unique (h x), fun h x ↦ h ▸ hsum x⟩

/-- **$K$-Dual Frame Characterization of $K$-Frames**: a Bessel sequence `v : ι → H` is a `K`-frame
if and only if `v` admits a `K`-dual frame `f : ι → H`. -/
theorem isKFrame_iff_exists_isKDualFrame {v : ι → H} (hv : IsBesselSeq 𝕜 v) (K : H →L[𝕜] H) :
    IsKFrame K v ↔ ∃ f : ι → H, IsKDualFrame K v f := by
  rw [isKFrame_iff_range_le_range_synthesisOp hv K,
    range_le_iff_exists_comp K (synthesisOp (𝕜 := 𝕜) v)]
  refine ⟨fun ⟨X, hKX⟩ ↦ ?_, fun ⟨f, hf⟩ ↦ ?_⟩
  · classical
    let f : ι → H := fun i ↦ X.adjoint (lp.single 2 i 1)
    have hinner : ∀ (x : H) (i : ι), ⟪f i, x⟫_𝕜 = (X x : ι → 𝕜) i := fun x i ↦ by
      simp [f, X.adjoint_inner_left, lp.inner_single_left]
    have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
    have hf_bessel : IsBesselSeq 𝕜 f := by
      refine ⟨‖X‖ ^ 2 + 1, by positivity, fun x ↦ ?_⟩
      simp_rw [hinner x]
      have hsum : Summable (fun i ↦ ‖(X x : ι → 𝕜) i‖ ^ 2) := by
        simpa [h2, Real.rpow_two] using (lp.memℓp (X x)).summable (by rw [h2]; positivity)
      have htsum : (∑' i, ‖(X x : ι → 𝕜) i‖ ^ 2) = ‖X x‖ ^ 2 := by
        have hn := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity) (X x)
        rw [h2] at hn; simpa [Real.rpow_two] using hn.symm
      refine ⟨hsum, ?_⟩
      rw [htsum]
      calc ‖X x‖ ^ 2 ≤ (‖X‖ * ‖x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (X.le_opNorm x) 2
        _ = ‖X‖ ^ 2 * ‖x‖ ^ 2 := by ring
        _ ≤ (‖X‖ ^ 2 + 1) * ‖x‖ ^ 2 := by nlinarith [sq_nonneg ‖x‖]
    have han : analysisOp (𝕜 := 𝕜) f = X := by
      ext x i; rw [analysisOp_apply hf_bessel, hinner]
    exact ⟨f, (isKDualFrame_iff_synthesisOp_comp_analysisOp hv K f).mpr
      ⟨hf_bessel, by rw [han, hKX]⟩⟩
  · obtain ⟨_, hcomp⟩ := (isKDualFrame_iff_synthesisOp_comp_analysisOp hv K f).mp hf
    exact ⟨analysisOp (𝕜 := 𝕜) f, hcomp.symm⟩

/-- If `v` is a `K`-frame and `f` is a `K`-dual frame to `v`, then `v` is a `K.adjoint`-dual frame
to `f`. -/
theorem IsKDualFrame.isKDualFrame_adjoint {K : H →L[𝕜] H} {v f : ι → H} (hv : IsKFrame K v)
    (hf : IsKDualFrame K v f) : IsKDualFrame K.adjoint f v := by
  obtain ⟨hf_bessel, hcomp⟩ :=
    (isKDualFrame_iff_synthesisOp_comp_analysisOp hv.isBesselSeq K f).mp hf
  refine (isKDualFrame_iff_synthesisOp_comp_analysisOp hf_bessel K.adjoint v).mpr
    ⟨hv.isBesselSeq, ?_⟩
  have hadj := congrArg ContinuousLinearMap.adjoint hcomp
  simpa only [adjoint_comp, adjoint_analysisOp, adjoint_synthesisOp] using hadj

/-- Adjoint reconstruction `K.adjoint x = ∑' i, ⟪v i, x⟫_𝕜 • f i` (`HasSum`) for a `K`-dual
frame `f` of a `K`-frame `v`. -/
theorem IsKDualFrame.hasSum_adjoint {K : H →L[𝕜] H} {v f : ι → H} (hv : IsKFrame K v)
    (hf : IsKDualFrame K v f) (x : H) :
    HasSum (fun i ↦ ⟪v i, x⟫_𝕜 • f i) (K.adjoint x) := (hf.isKDualFrame_adjoint hv).hasSum x

/-- Every `K`-dual frame `f` of a `K`-frame `v` is a `K.adjoint`-frame. -/
theorem IsKDualFrame.isKFrame_adjoint {K : H →L[𝕜] H} {v f : ι → H} (hv : IsKFrame K v)
    (hf : IsKDualFrame K v f) : IsKFrame K.adjoint f :=
  (isKFrame_iff_exists_isKDualFrame hf.isBesselSeq K.adjoint).mpr ⟨v, hf.isKDualFrame_adjoint hv⟩

/-- For a `K`-frame `v` and a `K`-dual frame `f`, `v` and `f` are interchangeable as `K`-dual
frames (`IsKDualFrame K f v`) if and only if `K` is self-adjoint. -/
theorem IsKDualFrame.interchangeable_iff_isSelfAdjoint {K : H →L[𝕜] H} {v f : ι → H}
    (hv : IsKFrame K v) (hf : IsKDualFrame K v f) :
    IsKDualFrame K f v ↔ IsSelfAdjoint K := by
  have hadj := hf.isKDualFrame_adjoint hv
  obtain ⟨_, hcomp_adj⟩ :=
    (isKDualFrame_iff_synthesisOp_comp_analysisOp hf.isBesselSeq K.adjoint v).mp hadj
  refine ⟨fun hfv ↦ ?_, fun hK ↦ ?_⟩
  · obtain ⟨_, hcomp⟩ := (isKDualFrame_iff_synthesisOp_comp_analysisOp hf.isBesselSeq K v).mp hfv
    rw [ContinuousLinearMap.isSelfAdjoint_iff']
    exact hcomp_adj.symm.trans hcomp
  · rwa [hK.adjoint_eq] at hadj

/-- Image of an ordinary `(A, B)`-frame `v` under `K : H →L[𝕜] H` is a `K`-frame with bounds
`(A, B * ‖K.adjoint‖ ^ 2 + 1)`. -/
theorem IsFrameWithBounds.isKFrameWithBounds_map {v : ι → H} {A B : ℝ}
    (hf : IsFrameWithBounds 𝕜 v A B) (K : H →L[𝕜] H) :
    IsKFrameWithBounds K (fun i ↦ K (v i)) A (B * ‖K.adjoint‖ ^ 2 + 1) := by
  have hB : 0 < B := hf.2.1
  refine ⟨hf.1, by positivity, fun x ↦ ?_⟩
  have hinner : ∀ i, ⟪K (v i), x⟫_𝕜 = ⟪v i, K.adjoint x⟫_𝕜 :=
    fun i ↦ (K.adjoint_inner_right (v i) x).symm
  simp_rw [hinner]
  obtain ⟨hsum, hlow, hupp⟩ := hf.2.2 (K.adjoint x)
  refine ⟨hsum, hlow, hupp.trans ?_⟩
  calc B * ‖K.adjoint x‖ ^ 2 ≤ B * (‖K.adjoint‖ * ‖x‖) ^ 2 := by
        gcongr; exact K.adjoint.le_opNorm x
    _ = (B * ‖K.adjoint‖ ^ 2) * ‖x‖ ^ 2 := by ring
    _ ≤ (B * ‖K.adjoint‖ ^ 2 + 1) * ‖x‖ ^ 2 := by nlinarith [sq_nonneg ‖x‖]

/-- Image `{K (v i)}` of an ordinary frame `v` under any `K : H →L[𝕜] H` is a `K`-frame. -/
theorem IsFrameSeq.isKFrame_map {v : ι → H} (hf : IsFrameSeq 𝕜 v) (K : H →L[𝕜] H) :
    IsKFrame K (fun i ↦ K (v i)) := by
  obtain ⟨A, B, hAB⟩ := hf; exact (hAB.isKFrameWithBounds_map K).isKFrame

end CharacterizationsAndDuality

/-! ### $K$-minimal frames and uniqueness of $K$-duals -/

section KMinimal

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H]

/-- An indexed family `v : ι → H` is a `K`-minimal frame if `v` is a `K`-frame and its synthesis
operator `synthesisOp v` is injective. -/
def IsKMinimalFrame (K : H →L[𝕜] H) (v : ι → H) : Prop :=
  IsKFrame K v ∧ Function.Injective (synthesisOp (𝕜 := 𝕜) v)

/-- Definitional equation for `IsKMinimalFrame`. -/
theorem isKMinimalFrame_def (K : H →L[𝕜] H) (v : ι → H) :
    IsKMinimalFrame K v = (IsKFrame K v ∧ Function.Injective (synthesisOp (𝕜 := 𝕜) v)) := rfl

/-- Characterization of `IsKMinimalFrame`. -/
@[simp, grind =] theorem isKMinimalFrame_iff {K : H →L[𝕜] H} {v : ι → H} :
    IsKMinimalFrame K v ↔ IsKFrame K v ∧ Function.Injective (synthesisOp (𝕜 := 𝕜) v) := Iff.rfl

/-- Every `K`-minimal frame is a `K`-frame. -/
theorem IsKMinimalFrame.isKFrame {K : H →L[𝕜] H} {v : ι → H} (hv : IsKMinimalFrame K v) :
    IsKFrame K v := hv.1

/-- Injectivity of `synthesisOp v` for a `K`-minimal frame `v`. -/
theorem IsKMinimalFrame.injective_synthesisOp {K : H →L[𝕜] H} {v : ι → H}
    (hv : IsKMinimalFrame K v) : Function.Injective (synthesisOp (𝕜 := 𝕜) v) := hv.2

/-- Kernel characterization `LinearMap.ker (synthesisOp v) = ⊥` of `IsKMinimalFrame`. -/
theorem isKMinimalFrame_iff_ker_eq_bot {K : H →L[𝕜] H} {v : ι → H} :
    IsKMinimalFrame K v ↔
      IsKFrame K v ∧
        LinearMap.ker (synthesisOp (𝕜 := 𝕜) v : lp (fun _ : ι ↦ 𝕜) 2 →ₗ[𝕜] H) = ⊥ :=
  and_congr_right fun _ ↦ (LinearMap.ker_eq_bot (f := (synthesisOp (𝕜 := 𝕜) v).toLinearMap)).symm

/-- Every `(A, B)`-Riesz basis is a `(.id 𝕜 H)`-minimal frame. -/
theorem IsRieszBasis.isKMinimalFrame_id {v : ι → H} {A B : ℝ}
    (hb : InnerProductSpace.IsRieszBasis 𝕜 v A B) : IsKMinimalFrame (.id 𝕜 H) v := by
  have hf : InnerProductSpace.IsHilbertFrame 𝕜 v A B := hb.isHilbertFrame
  have hk : IsKFrame (.id 𝕜 H) v :=
    isKFrame_id_iff_isFrameSeq.mpr (isFrameSeq_iff_exists_isHilbertFrame.mpr ⟨A, B, hf⟩)
  have hinj : Function.Injective (synthesisOp (𝕜 := 𝕜) v) := by
    rw [synthesisOp_eq_synthesisCLM hf.isBesselFamily]
    exact hf.injective_synthesisCLM_of_isMinimalFamily
      (InnerProductSpace.isRieszBasis_iff.mp hb).1.isMinimalFamily
  exact ⟨hk, hinj⟩

/-- Equivalence between `IsKMinimalFrame (.id 𝕜 H) v` and being a Riesz basis for `H`. -/
theorem isKMinimalFrame_id_iff_exists_isRieszBasis {v : ι → H} :
    IsKMinimalFrame (.id 𝕜 H) v ↔ ∃ A B : ℝ, InnerProductSpace.IsRieszBasis 𝕜 v A B := by
  refine ⟨fun ⟨hk, hinj⟩ ↦ ?_, fun ⟨_, _, hb⟩ ↦ IsRieszBasis.isKMinimalFrame_id hb⟩
  obtain ⟨A, B, hf⟩ := isFrameSeq_iff_exists_isHilbertFrame.mp (isKFrame_id_iff_isFrameSeq.mp hk)
  rw [synthesisOp_eq_synthesisCLM hf.isBesselFamily] at hinj
  exact ⟨A, B, hf.isRieszBasis_of_injective_synthesisCLM hinj⟩

/-- No member of a `K`-minimal frame is zero. -/
theorem IsKMinimalFrame.ne_zero {K : H →L[𝕜] H} {v : ι → H} (hv : IsKMinimalFrame K v) (i : ι) :
    v i ≠ 0 := by
  classical
  intro hvi
  have h0 : synthesisOp (𝕜 := 𝕜) v (lp.single 2 i 1) = synthesisOp (𝕜 := 𝕜) v 0 := by
    rw [synthesisOp_single hv.isKFrame.isBesselSeq, hvi, smul_zero, map_zero]
  have hsingle := hv.injective_synthesisOp h0
  have h1 : (1 : 𝕜) = 0 := by
    simpa using congrArg (fun a : lp (fun _ : ι ↦ 𝕜) 2 ↦ (a : ι → 𝕜) i) hsingle
  exact one_ne_zero h1

/-- Every `K`-minimal frame admits a unique `K`-dual frame. -/
theorem IsKMinimalFrame.existsUnique_isKDualFrame {K : H →L[𝕜] H} {v : ι → H}
    (hv : IsKMinimalFrame K v) : ∃! f : ι → H, IsKDualFrame K v f := by
  obtain ⟨f, hf⟩ := (isKFrame_iff_exists_isKDualFrame hv.isKFrame.isBesselSeq K).mp hv.isKFrame
  refine ⟨f, hf, fun g hg ↦ ?_⟩
  obtain ⟨hf_b, hf_eq⟩ :=
    (isKDualFrame_iff_synthesisOp_comp_analysisOp hv.isKFrame.isBesselSeq K f).mp hf
  obtain ⟨hg_b, hg_eq⟩ :=
    (isKDualFrame_iff_synthesisOp_comp_analysisOp hv.isKFrame.isBesselSeq K g).mp hg
  funext i
  refine ext_inner_right 𝕜 fun x ↦ ?_
  have hgx : analysisOp (𝕜 := 𝕜) g x = analysisOp (𝕜 := 𝕜) f x :=
    hv.injective_synthesisOp
      (by simpa [comp_apply] using DFunLike.congr_fun (hg_eq.trans hf_eq.symm) x)
  rw [← analysisOp_apply hg_b x i, ← analysisOp_apply hf_b x i, hgx]

/-- **Uniqueness-of-Dual Characterization of $K$-Minimal Frames**: on a nontrivial Hilbert space
`H`, a `K`-frame `v` is `K`-minimal if and only if `v` admits a unique `K`-dual frame. -/
theorem isKMinimalFrame_iff_existsUnique_isKDualFrame [Nontrivial H] {K : H →L[𝕜] H} {v : ι → H}
    (hv : IsKFrame K v) : IsKMinimalFrame K v ↔ ∃! f : ι → H, IsKDualFrame K v f := by
  refine ⟨IsKMinimalFrame.existsUnique_isKDualFrame, fun ⟨f, hf, huniq⟩ ↦ ⟨hv, ?_⟩⟩
  by_contra hnot_inj
  rw [injective_iff_map_eq_zero] at hnot_inj
  push Not at hnot_inj
  obtain ⟨c, hc0, hc_ne⟩ := hnot_inj
  obtain ⟨y, hy⟩ := exists_ne (0 : H)
  let h : ι → H := fun i ↦ conj ((c : ι → 𝕜) i) • y
  have hinner : ∀ (x : H) (i : ι), ⟪h i, x⟫_𝕜 = ⟪y, x⟫_𝕜 * (c : ι → 𝕜) i := fun x i ↦ by
    simp [h, inner_smul_left, mul_comm]
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  have hc_sum : Summable (fun i ↦ ‖(c : ι → 𝕜) i‖ ^ 2) := by
    simpa [h2, Real.rpow_two] using (lp.memℓp c).summable (by rw [h2]; positivity)
  have hc_tsum : (∑' i, ‖(c : ι → 𝕜) i‖ ^ 2) = ‖c‖ ^ 2 := by
    have hn := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity) c
    rw [h2] at hn; simpa [Real.rpow_two] using hn.symm
  have hh_bessel : IsBesselSeq 𝕜 h := by
    refine ⟨‖y‖ ^ 2 * ‖c‖ ^ 2 + 1, by positivity, fun x ↦ ?_⟩
    have heq : (fun i ↦ ‖⟪h i, x⟫_𝕜‖ ^ 2) = fun i ↦ ‖⟪y, x⟫_𝕜‖ ^ 2 * ‖(c : ι → 𝕜) i‖ ^ 2 := by
      ext i; rw [hinner x i, norm_mul, mul_pow]
    rw [heq]
    refine ⟨hc_sum.mul_left _, ?_⟩
    rw [tsum_mul_left, hc_tsum]
    have hyx : ‖⟪y, x⟫_𝕜‖ ^ 2 ≤ ‖y‖ ^ 2 * ‖x‖ ^ 2 := by
      calc ‖⟪y, x⟫_𝕜‖ ^ 2 ≤ (‖y‖ * ‖x‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm y x) 2
        _ = ‖y‖ ^ 2 * ‖x‖ ^ 2 := mul_pow _ _ 2
    nlinarith [sq_nonneg ‖c‖, sq_nonneg ‖x‖]
  have han_h : ∀ x : H, analysisOp (𝕜 := 𝕜) h x = ⟪y, x⟫_𝕜 • c := fun x ↦ by
    ext i; rw [analysisOp_apply hh_bessel, hinner, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
  obtain ⟨hf_b, hf_eq⟩ := (isKDualFrame_iff_synthesisOp_comp_analysisOp hv.isBesselSeq K f).mp hf
  have hfh : IsKDualFrame K v (fun i ↦ f i + h i) := by
    refine (isKDualFrame_iff_synthesisOp_comp_analysisOp hv.isBesselSeq K _).mpr
      ⟨hf_b.add hh_bessel, ?_⟩
    ext x
    rw [comp_apply, analysisOp_add hf_b hh_bessel, add_apply, map_add, han_h x, map_smul, hc0,
      smul_zero, add_zero, ← comp_apply, hf_eq]
  have heq := huniq (fun i ↦ f i + h i) hfh
  obtain ⟨i₀, hci₀⟩ : ∃ i₀ : ι, (c : ι → 𝕜) i₀ ≠ 0 := by
    by_contra hzero; push Not at hzero; exact hc_ne (lp.ext (funext hzero))
  have hhi₀ : h i₀ = 0 := by have hi := congrFun heq i₀; simpa using hi
  exact hy ((smul_eq_zero.mp hhi₀).resolve_left (star_ne_zero.mpr hci₀))

end KMinimal

/-! ### Operator isometries, co-isometries, and $K$-orthonormal bases -/

section KOrthonormalBases

section IsometryDefs

variable {𝕜 H₁ H₂ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂]

/-- A bounded linear operator `K : H₁ →L[𝕜] H₂` is an operator isometry if `‖K x‖ = ‖x‖` for
every `x : H₁`. -/
def IsOperatorIsometry (K : H₁ →L[𝕜] H₂) : Prop := ∀ x : H₁, ‖K x‖ = ‖x‖

/-- Definitional equation for `IsOperatorIsometry`. -/
theorem isOperatorIsometry_def (K : H₁ →L[𝕜] H₂) :
    IsOperatorIsometry K = ∀ x : H₁, ‖K x‖ = ‖x‖ := rfl

/-- Characterization of `IsOperatorIsometry`. -/
@[simp, grind =] theorem isOperatorIsometry_iff {K : H₁ →L[𝕜] H₂} :
    IsOperatorIsometry K ↔ ∀ x : H₁, ‖K x‖ = ‖x‖ := Iff.rfl

/-- Equivalence between `IsOperatorIsometry K` and metric `Isometry K`. -/
theorem isOperatorIsometry_iff_isometry (K : H₁ →L[𝕜] H₂) :
    IsOperatorIsometry K ↔ Isometry K := (AddMonoidHomClass.isometry_iff_norm K).symm

/-- Package an `IsOperatorIsometry` as a `LinearIsometry`. -/
def IsOperatorIsometry.toLinearIsometry {K : H₁ →L[𝕜] H₂} (hK : IsOperatorIsometry K) :
    H₁ →ₗᵢ[𝕜] H₂ where
  toLinearMap := K.toLinearMap
  norm_map' := hK

/-- An operator isometry preserves inner products: `⟪K x, K y⟫_𝕜 = ⟪x, y⟫_𝕜`. -/
theorem IsOperatorIsometry.inner_map_map {K : H₁ →L[𝕜] H₂} (hK : IsOperatorIsometry K)
    (x y : H₁) : ⟪K x, K y⟫_𝕜 = ⟪x, y⟫_𝕜 := hK.toLinearIsometry.inner_map_map x y

/-- Composition of two operator isometries is an operator isometry. -/
theorem IsOperatorIsometry.comp {H₃ : Type*} [NormedAddCommGroup H₃] [InnerProductSpace 𝕜 H₃]
    {L : H₂ →L[𝕜] H₃} {K : H₁ →L[𝕜] H₂} (hL : IsOperatorIsometry L) (hK : IsOperatorIsometry K) :
    IsOperatorIsometry (L ∘L K) := fun x ↦ (hL (K x)).trans (hK x)

/-- Adjoint characterization `K.adjoint ∘L K = .id` of `IsOperatorIsometry` on complete Hilbert
spaces. -/
theorem isOperatorIsometry_iff_adjoint_comp_self [CompleteSpace H₁] [CompleteSpace H₂]
    (K : H₁ →L[𝕜] H₂) : IsOperatorIsometry K ↔ K.adjoint ∘L K = .id 𝕜 H₁ := by
  refine ⟨fun hK ↦ ?_, fun h x ↦ ?_⟩
  · ext x; refine ext_inner_right 𝕜 fun y ↦ ?_
    rw [comp_apply, adjoint_inner_left, id_apply, hK.inner_map_map]
  · refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [K.apply_norm_sq_eq_inner_adjoint_left, h, id_apply, inner_self_eq_norm_sq]

/-- A bounded linear operator `K : H₁ →L[𝕜] H₂` between complete Hilbert spaces is a co-isometry
if its Hilbert adjoint `K.adjoint` is an operator isometry. -/
def IsCoisometry [CompleteSpace H₁] [CompleteSpace H₂] (K : H₁ →L[𝕜] H₂) : Prop :=
  IsOperatorIsometry K.adjoint

/-- Definitional equation for `IsCoisometry`. -/
theorem isCoisometry_def [CompleteSpace H₁] [CompleteSpace H₂] (K : H₁ →L[𝕜] H₂) :
    IsCoisometry K = IsOperatorIsometry K.adjoint := rfl

/-- Characterization of `IsCoisometry` via `IsOperatorIsometry K.adjoint`. -/
@[grind =] theorem isCoisometry_iff [CompleteSpace H₁] [CompleteSpace H₂] {K : H₁ →L[𝕜] H₂} :
    IsCoisometry K ↔ IsOperatorIsometry K.adjoint := Iff.rfl

/-- Norm characterization `∀ y, ‖K.adjoint y‖ = ‖y‖` of `IsCoisometry`. -/
@[simp, grind =] theorem isCoisometry_iff_norm_adjoint [CompleteSpace H₁] [CompleteSpace H₂]
    (K : H₁ →L[𝕜] H₂) : IsCoisometry K ↔ ∀ y : H₂, ‖K.adjoint y‖ = ‖y‖ := Iff.rfl

/-- Composition characterization `K ∘L K.adjoint = .id` of `IsCoisometry`. -/
theorem isCoisometry_iff_self_comp_adjoint [CompleteSpace H₁] [CompleteSpace H₂]
    (K : H₁ →L[𝕜] H₂) : IsCoisometry K ↔ K ∘L K.adjoint = .id 𝕜 H₂ := by
  rw [isCoisometry_iff, isOperatorIsometry_iff_adjoint_comp_self, adjoint_adjoint]

end IsometryDefs

section BasisDefs

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]

variable (𝕜) in
/-- An indexed family `v : ι → H` is an orthonormal basis sequence if it is both orthonormal and a
Parseval frame for `H`. -/
def IsOrthonormalBasisSeq (v : ι → H) : Prop := Orthonormal 𝕜 v ∧ IsParsevalFrameSeq 𝕜 v

variable (𝕜) in
/-- Definitional equation for `IsOrthonormalBasisSeq`. -/
theorem isOrthonormalBasisSeq_def (v : ι → H) :
    IsOrthonormalBasisSeq 𝕜 v = (Orthonormal 𝕜 v ∧ IsParsevalFrameSeq 𝕜 v) := rfl

/-- Characterization of `IsOrthonormalBasisSeq`. -/
@[simp, grind =] theorem isOrthonormalBasisSeq_iff {v : ι → H} :
    IsOrthonormalBasisSeq 𝕜 v ↔ Orthonormal 𝕜 v ∧ IsParsevalFrameSeq 𝕜 v := Iff.rfl

/-- Every `HilbertBasis` satisfies `IsOrthonormalBasisSeq`. -/
theorem HilbertBasis.isOrthonormalBasisSeq (b : HilbertBasis ι 𝕜 H) :
    IsOrthonormalBasisSeq 𝕜 b := ⟨b.orthonormal, isParsevalFrameSeq_hilbertBasis b⟩

/-- Construct a `HilbertBasis ι 𝕜 H` on a complete Hilbert space from `IsOrthonormalBasisSeq 𝕜 v`.
-/
def IsOrthonormalBasisSeq.hilbertBasis [CompleteSpace H] {v : ι → H}
    (hv : IsOrthonormalBasisSeq 𝕜 v) : HilbertBasis ι 𝕜 H :=
  HilbertBasis.mk hv.1 <| by
    have hf : InnerProductSpace.IsHilbertFrame 𝕜 v 1 1 :=
      InnerProductSpace.isParsevalFrame_iff.mp (isParsevalFrameSeq_iff_isParsevalFrame.mp hv.2)
    rw [Submodule.dense_iff_topologicalClosure_eq_top.mp hf.dense_span_range]

/-- Underlying family of `hv.hilbertBasis` is `v`. -/
@[simp, grind =] theorem IsOrthonormalBasisSeq.coe_hilbertBasis [CompleteSpace H] {v : ι → H}
    (hv : IsOrthonormalBasisSeq 𝕜 v) : (hv.hilbertBasis : ι → H) = v :=
  HilbertBasis.coe_mk hv.1 _

end BasisDefs

section LpBasis

/-- Standard coordinate vectors `i ↦ lp.single 2 i 1` form an orthonormal basis sequence of
`lp (fun _ : ι ↦ 𝕜) 2`. -/
theorem isOrthonormalBasisSeq_lpSingle (𝕜 ι : Type*) [RCLike 𝕜] [DecidableEq ι] :
    IsOrthonormalBasisSeq 𝕜 (fun i : ι ↦ lp.single 2 i (1 : 𝕜)) := by
  refine ⟨orthonormal_iff_ite.mpr fun i j ↦ ?_, fun x ↦ ?_⟩
  · simp [lp.inner_single_left, lp.single_apply, Pi.single_apply]
  · have hinner : ∀ i : ι, ⟪lp.single 2 i (1 : 𝕜), x⟫_𝕜 = (x : ι → 𝕜) i := fun i ↦ by
      simp [lp.inner_single_left]
    simp_rw [hinner]
    have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
    have hsum : Summable (fun i : ι ↦ ‖(x : ι → 𝕜) i‖ ^ 2) := by
      simpa [h2, Real.rpow_two] using (lp.memℓp x).summable (by rw [h2]; positivity)
    have htsum : (∑' i : ι, ‖(x : ι → 𝕜) i‖ ^ 2) = ‖x‖ ^ 2 := by
      have hn := lp.norm_rpow_eq_tsum (p := 2) (by rw [h2]; positivity) x
      rw [h2] at hn; simpa [Real.rpow_two] using hn.symm
    exact ⟨hsum, htsum⟩

/-- Canonical standard `HilbertBasis` `(lp.single 2 i 1)_i` of `lp (fun _ : ι ↦ 𝕜) 2`. -/
def lpSingleHilbertBasis (𝕜 ι : Type*) [RCLike 𝕜] [DecidableEq ι] :
    HilbertBasis ι 𝕜 (lp (fun _ : ι ↦ 𝕜) 2) :=
  (isOrthonormalBasisSeq_lpSingle 𝕜 ι).hilbertBasis

/-- Evaluation of `lpSingleHilbertBasis` at index `i` is `lp.single 2 i 1`. -/
@[simp, grind =] theorem lpSingleHilbertBasis_apply (𝕜 ι : Type*) [RCLike 𝕜] [DecidableEq ι]
    (i : ι) : lpSingleHilbertBasis 𝕜 ι i = lp.single 2 i (1 : 𝕜) :=
  congrFun (isOrthonormalBasisSeq_lpSingle 𝕜 ι).coe_hilbertBasis i

end LpBasis

variable {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H]

/-- An indexed family `v : ι → H` is a `K`-orthonormal basis if `v` is an orthonormal system in `H`
and a Parseval `K`-frame. -/
def IsKOrthonormalBasis (K : H →L[𝕜] H) (v : ι → H) : Prop :=
  Orthonormal 𝕜 v ∧ IsParsevalKFrame K v

/-- Definitional equation for `IsKOrthonormalBasis`. -/
theorem isKOrthonormalBasis_def (K : H →L[𝕜] H) (v : ι → H) :
    IsKOrthonormalBasis K v = (Orthonormal 𝕜 v ∧ IsParsevalKFrame K v) := rfl

/-- Characterization of `IsKOrthonormalBasis`. -/
@[simp, grind =] theorem isKOrthonormalBasis_iff {K : H →L[𝕜] H} {v : ι → H} :
    IsKOrthonormalBasis K v ↔ Orthonormal 𝕜 v ∧ IsParsevalKFrame K v := Iff.rfl

/-- Orthonormality of a `K`-orthonormal basis. -/
theorem IsKOrthonormalBasis.orthonormal {K : H →L[𝕜] H} {v : ι → H}
    (hv : IsKOrthonormalBasis K v) : Orthonormal 𝕜 v := hv.1

/-- Parseval `K`-frame property of a `K`-orthonormal basis. -/
theorem IsKOrthonormalBasis.isParsevalKFrame {K : H →L[𝕜] H} {v : ι → H}
    (hv : IsKOrthonormalBasis K v) : IsParsevalKFrame K v := hv.2

/-- Every `K`-orthonormal basis is a `K`-frame. -/
theorem IsKOrthonormalBasis.isKFrame {K : H →L[𝕜] H} {v : ι → H}
    (hv : IsKOrthonormalBasis K v) : IsKFrame K v := hv.2.isKFrame

/-- For `K = .id 𝕜 H`, `IsKOrthonormalBasis` coincides with `IsOrthonormalBasisSeq`. -/
theorem isKOrthonormalBasis_id_iff_isOrthonormalBasisSeq {v : ι → H} :
    IsKOrthonormalBasis (.id 𝕜 H) v ↔ IsOrthonormalBasisSeq 𝕜 v :=
  and_congr_right fun _ ↦ isParsevalKFrame_id_iff_isParsevalFrameSeq

private lemma eq_of_isSelfAdjoint_of_forall_re_inner_self_eq {S T : H →L[𝕜] H}
    (hS : IsSelfAdjoint S) (hT : IsSelfAdjoint T)
    (hre : ∀ z : H, RCLike.re ⟪S z, z⟫_𝕜 = RCLike.re ⟪T z, z⟫_𝕜) : S = T := by
  let A : H →L[𝕜] H := S - T
  have hA : IsSelfAdjoint A := hS.sub hT
  have hA0 : ∀ z : H, RCLike.re ⟪A z, z⟫_𝕜 = 0 := fun z ↦ by
    simp [A, sub_apply, inner_sub_left, hre z]
  suffices hzero : ∀ u : H, A u = 0 by ext u; exact sub_eq_zero.mp (hzero u)
  intro u
  have hexp : RCLike.re ⟪A (u + A u), u + A u⟫_𝕜 = 2 * ‖A u‖ ^ 2 := by
    have hsymm : ⟪A (A u), u⟫_𝕜 = ⟪A u, A u⟫_𝕜 := hA.isSymmetric (A u) u
    simp only [map_add, inner_add_left, inner_add_right, hsymm, hA0 u, hA0 (A u),
      inner_self_eq_norm_sq]
    ring
  rw [hA0 (u + A u)] at hexp
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))

/-- For any Parseval `K`-frame `v`, the frame operator satisfies `frameOp v = K ∘L K.adjoint`. -/
theorem IsParsevalKFrame.frameOp_eq_comp_adjoint {K : H →L[𝕜] H} {v : ι → H}
    (hv : IsParsevalKFrame K v) : frameOp (𝕜 := 𝕜) v = K ∘L K.adjoint := by
  refine eq_of_isSelfAdjoint_of_forall_re_inner_self_eq (isSelfAdjoint_frameOp v)
    (isPositive_comp_adjoint_self K).isSelfAdjoint fun z ↦ ?_
  have hKadj : RCLike.re ⟪(K ∘L K.adjoint) z, z⟫_𝕜 = ‖K.adjoint z‖ ^ 2 := by
    simpa only [adjoint_adjoint] using (K.adjoint.apply_norm_sq_eq_inner_adjoint_left z).symm
  rw [re_inner_frameOp_self hv.isKFrame.isBesselSeq, hKadj, (hv z).2]

/-- For a `K`-orthonormal basis `x`, `frameOp x = K ∘L K.adjoint`. -/
theorem frameOp_eq_comp_adjoint_of_isKOrthonormalBasis {K : H →L[𝕜] H} {x : ι → H}
    (hx : IsKOrthonormalBasis K x) : frameOp (𝕜 := 𝕜) x = K ∘L K.adjoint :=
  hx.isParsevalKFrame.frameOp_eq_comp_adjoint

/-- For any orthonormal family `x`, `frameOp x` is idempotent
(`frameOp x ∘L frameOp x = frameOp x`). -/
theorem frameOp_comp_self_of_orthonormal {x : ι → H} (hx : Orthonormal 𝕜 x) :
    frameOp (𝕜 := 𝕜) x ∘L frameOp (𝕜 := 𝕜) x = frameOp (𝕜 := 𝕜) x := by
  calc frameOp (𝕜 := 𝕜) x ∘L frameOp (𝕜 := 𝕜) x
      = synthesisOp x ∘L (analysisOp x ∘L synthesisOp x) ∘L analysisOp x := by
        simp only [frameOp_def, comp_assoc]
    _ = synthesisOp x ∘L analysisOp x := by
        rw [analysisOp_comp_synthesisOp_of_orthonormal hx, id_comp]
    _ = frameOp (𝕜 := 𝕜) x := rfl

/-- For any orthonormal family `x`, `frameOp x (x i) = x i` for all `i : ι`. -/
theorem frameOp_orthonormal_self {x : ι → H} (hx : Orthonormal 𝕜 x) (i : ι) :
    frameOp (𝕜 := 𝕜) x (x i) = x i := by
  classical
  rw [frameOp_apply, analysisOp_orthonormal_self hx,
    synthesisOp_single (isBesselSeq_of_orthonormal hx), one_smul]

/-- For any `K`-orthonormal basis `x`, `frameOp x ∘L K = K` (so `K` is a partial isometry with
final projection `frameOp x = K ∘L K.adjoint`). -/
theorem IsKOrthonormalBasis.frameOp_comp_self {K : H →L[𝕜] H} {x : ι → H}
    (hx : IsKOrthonormalBasis K x) : frameOp (𝕜 := 𝕜) x ∘L K = K := by
  let P : H →L[𝕜] H := frameOp (𝕜 := 𝕜) x
  let Q : H →L[𝕜] H := (.id 𝕜 H - P) ∘L K
  have hPP : P ∘L P = P := frameOp_comp_self_of_orthonormal hx.orthonormal
  have hPK : K ∘L K.adjoint = P := (frameOp_eq_comp_adjoint_of_isKOrthonormalBasis hx).symm
  have hP_sa : P.adjoint = P := adjoint_frameOp x
  have hQQ : Q ∘L Q.adjoint = 0 := by
    calc Q ∘L Q.adjoint
        = (.id 𝕜 H - P) ∘L (K ∘L K.adjoint) ∘L (.id 𝕜 H - P).adjoint := by
          simp only [Q, adjoint_comp, comp_assoc]
      _ = ((.id 𝕜 H - P) ∘L P) ∘L (.id 𝕜 H - P) := by
          rw [hPK, map_sub, adjoint_id, hP_sa, comp_assoc]
      _ = 0 := by
          have h0 : (.id 𝕜 H - P) ∘L P = 0 := by rw [sub_comp, id_comp, hPP, sub_self]
          rw [h0, zero_comp]
  have hQadj : Q.adjoint = 0 := by
    ext z
    refine norm_eq_zero.mp (sq_eq_zero_iff.mp ?_)
    have hn : ‖Q.adjoint z‖ ^ 2 = RCLike.re ⟪(Q ∘L Q.adjoint) z, z⟫_𝕜 := by
      simpa only [adjoint_adjoint] using Q.adjoint.apply_norm_sq_eq_inner_adjoint_left z
    rw [hn, hQQ, zero_apply, inner_zero_left, map_zero]
  have hQ : Q = 0 := by rw [← Q.adjoint_adjoint, hQadj, map_zero]
  have hsub : K - P ∘L K = 0 := by simpa [Q, sub_comp, id_comp] using hQ
  exact (sub_eq_zero.mp hsub).symm

private lemma range_comp_adjoint_of_isOperatorIsometry {M : H →L[𝕜] H}
    (hM : IsOperatorIsometry M) :
    LinearMap.range ((M ∘L M.adjoint : H →L[𝕜] H) : H →ₗ[𝕜] H) =
      LinearMap.range (M : H →ₗ[𝕜] H) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨z, rfl⟩; exact ⟨M.adjoint z, rfl⟩
  · rintro _ ⟨z, rfl⟩
    refine ⟨M z, ?_⟩
    change M (M.adjoint (M z)) = M z
    rw [← comp_apply M.adjoint M z, (isOperatorIsometry_iff_adjoint_comp_self M).mp hM, id_apply]

private lemma comp_adjoint_eq_of_isOperatorIsometry_of_range_eq {L K : H →L[𝕜] H}
    (hL : IsOperatorIsometry L) (hK : IsOperatorIsometry K)
    (hrange : LinearMap.range (L : H →ₗ[𝕜] H) = LinearMap.range (K : H →ₗ[𝕜] H)) :
    L ∘L L.adjoint = K ∘L K.adjoint := by
  let PL : H →L[𝕜] H := L ∘L L.adjoint
  let PK : H →L[𝕜] H := K ∘L K.adjoint
  have hPL_sa : PL.adjoint = PL := (isPositive_comp_adjoint_self L).isSelfAdjoint.adjoint_eq
  have hPK_sa : PK.adjoint = PK := (isPositive_comp_adjoint_self K).isSelfAdjoint.adjoint_eq
  have hPL_fix : ∀ y ∈ LinearMap.range (L : H →ₗ[𝕜] H), PL y = y := by
    rintro _ ⟨z, rfl⟩
    change L (L.adjoint (L z)) = L z
    rw [← comp_apply L.adjoint L z, (isOperatorIsometry_iff_adjoint_comp_self L).mp hL, id_apply]
  have hPK_fix : ∀ y ∈ LinearMap.range (K : H →ₗ[𝕜] H), PK y = y := by
    rintro _ ⟨z, rfl⟩
    change K (K.adjoint (K z)) = K z
    rw [← comp_apply K.adjoint K z, (isOperatorIsometry_iff_adjoint_comp_self K).mp hK, id_apply]
  have h1 : PL ∘L PK = PK := by ext z; exact hPL_fix (PK z) (hrange.symm ▸ ⟨K.adjoint z, rfl⟩)
  have h2 : PK ∘L PL = PK := by
    simpa only [adjoint_comp, hPL_sa, hPK_sa] using congrArg ContinuousLinearMap.adjoint h1
  have h3 : PK ∘L PL = PL := by ext z; exact hPK_fix (PL z) (hrange ▸ ⟨L.adjoint z, rfl⟩)
  exact h3.symm.trans h2

/-- **Isometric Parametrization of $K$-Orthonormal Bases**: for an operator isometry `K : H →L[𝕜] H`
and an orthonormal basis `u : HilbertBasis ι 𝕜 H`, a family `x : ι → H` is a `K`-orthonormal basis
if and only if `x i = L (u i)` for all `i` for some operator isometry `L : H →L[𝕜] H` with
`LinearMap.range L = LinearMap.range K`. -/
theorem isKOrthonormalBasis_iff_exists_isOperatorIsometry {K : H →L[𝕜] H}
    (hK : IsOperatorIsometry K) (u : HilbertBasis ι 𝕜 H) {x : ι → H} :
    IsKOrthonormalBasis K x ↔
      ∃ L : H →L[𝕜] H, IsOperatorIsometry L ∧
        LinearMap.range (L : H →ₗ[𝕜] H) = LinearMap.range (K : H →ₗ[𝕜] H) ∧
        ∀ i : ι, x i = L (u i) := by
  classical
  refine ⟨fun hx ↦ ?_, fun ⟨L, hL, hrange, hx_eq⟩ ↦ ?_⟩
  · let L : H →L[𝕜] H := synthesisOp (𝕜 := 𝕜) x ∘L analysisOp (𝕜 := 𝕜) u
    have hu_iso : IsOperatorIsometry (analysisOp (𝕜 := 𝕜) u) :=
      (isParsevalFrameSeq_hilbertBasis u).norm_analysisOp
    have hx_iso : IsOperatorIsometry (synthesisOp (𝕜 := 𝕜) x) :=
      norm_synthesisOp_of_orthonormal hx.orthonormal
    have hL_iso : IsOperatorIsometry L := hx_iso.comp hu_iso
    have hLL : L ∘L L.adjoint = K ∘L K.adjoint := by
      calc L ∘L L.adjoint
          = synthesisOp x ∘L (analysisOp u ∘L synthesisOp u) ∘L analysisOp x := by
            simp only [L, adjoint_comp, adjoint_analysisOp, adjoint_synthesisOp, comp_assoc]
        _ = frameOp (𝕜 := 𝕜) x := by
            rw [analysisOp_comp_synthesisOp_of_orthonormal u.orthonormal, id_comp, frameOp_def]
        _ = K ∘L K.adjoint := frameOp_eq_comp_adjoint_of_isKOrthonormalBasis hx
    have hrange : LinearMap.range (L : H →ₗ[𝕜] H) = LinearMap.range (K : H →ₗ[𝕜] H) := by
      rw [← range_comp_adjoint_of_isOperatorIsometry hL_iso, hLL,
        range_comp_adjoint_of_isOperatorIsometry hK]
    refine ⟨L, hL_iso, hrange, fun i ↦ ?_⟩
    rw [comp_apply, analysisOp_orthonormal_self u.orthonormal i,
      synthesisOp_single (isBesselSeq_of_orthonormal hx.orthonormal), one_smul]
  · have horth : Orthonormal 𝕜 x := by
      rw [orthonormal_iff_ite]
      intro i j
      rw [hx_eq i, hx_eq j, hL.inner_map_map]
      exact orthonormal_iff_ite.mp u.orthonormal i j
    refine ⟨horth, fun z ↦ ?_⟩
    have hinner : ∀ i, ⟪x i, z⟫_𝕜 = ⟪u i, L.adjoint z⟫_𝕜 := fun i ↦ by
      rw [hx_eq i, L.adjoint_inner_right]
    simp_rw [hinner]
    obtain ⟨hsum, htsum⟩ := isParsevalFrameSeq_hilbertBasis u (L.adjoint z)
    have hLK := comp_adjoint_eq_of_isOperatorIsometry_of_range_eq hL hK hrange
    have hnorm_eq : ‖L.adjoint z‖ ^ 2 = ‖K.adjoint z‖ ^ 2 := by
      rw [L.adjoint.apply_norm_sq_eq_inner_adjoint_left,
        K.adjoint.apply_norm_sq_eq_inner_adjoint_left, adjoint_adjoint, adjoint_adjoint, hLK]
    exact ⟨hsum, hnorm_eq.symm.trans htsum.symm⟩

/-- Variant of `isKOrthonormalBasis_iff_exists_isOperatorIsometry` taking
`IsOrthonormalBasisSeq 𝕜 u`. -/
theorem isKOrthonormalBasis_iff_exists_isOperatorIsometry_of_seq {K : H →L[𝕜] H}
    (hK : IsOperatorIsometry K) {u : ι → H} (hu : IsOrthonormalBasisSeq 𝕜 u) {x : ι → H} :
    IsKOrthonormalBasis K x ↔
      ∃ L : H →L[𝕜] H, IsOperatorIsometry L ∧
        LinearMap.range (L : H →ₗ[𝕜] H) = LinearMap.range (K : H →ₗ[𝕜] H) ∧
        ∀ i : ι, x i = L (u i) := by
  simpa only [hu.coe_hilbertBasis] using
    isKOrthonormalBasis_iff_exists_isOperatorIsometry hK hu.hilbertBasis (x := x)

/-- For a `K`-orthonormal basis `x`, `i ↦ K.adjoint (x i)` is a `K`-dual frame to `x`. -/
theorem IsKOrthonormalBasis.isKDualFrame_adjoint {K : H →L[𝕜] H} {x : ι → H}
    (hx : IsKOrthonormalBasis K x) :
    IsKDualFrame K x (fun i ↦ K.adjoint (x i)) := by
  have hb : IsBesselSeq 𝕜 x := isBesselSeq_of_orthonormal hx.orthonormal
  have hf_b : IsBesselSeq 𝕜 (fun i ↦ K.adjoint (x i)) := hb.map K.adjoint
  have han : analysisOp (𝕜 := 𝕜) (fun i ↦ K.adjoint (x i)) = analysisOp (𝕜 := 𝕜) x ∘L K := by
    ext z i; rw [analysisOp_apply hf_b, comp_apply, analysisOp_apply hb, K.adjoint_inner_left]
  refine (isKDualFrame_iff_synthesisOp_comp_analysisOp hb K _).mpr ⟨hf_b, ?_⟩
  rw [han, ← comp_assoc, ← frameOp_def, hx.frameOp_comp_self]

/-- Every `K`-orthonormal basis is a `K`-minimal frame. -/
theorem IsKOrthonormalBasis.isKMinimalFrame {K : H →L[𝕜] H} {x : ι → H}
    (hx : IsKOrthonormalBasis K x) : IsKMinimalFrame K x :=
  ⟨hx.isKFrame, injective_synthesisOp_of_orthonormal hx.orthonormal⟩

/-- Every `K`-orthonormal basis `x` admits a unique `K`-dual frame. -/
theorem IsKOrthonormalBasis.existsUnique_isKDualFrame {K : H →L[𝕜] H} {x : ι → H}
    (hx : IsKOrthonormalBasis K x) : ∃! f : ι → H, IsKDualFrame K x f :=
  hx.isKMinimalFrame.existsUnique_isKDualFrame

/-- The unique `K`-dual frame of a `K`-orthonormal basis `x` is `i ↦ K.adjoint (x i)`. -/
theorem IsKOrthonormalBasis.eq_adjoint_of_isKDualFrame {K : H →L[𝕜] H} {x f : ι → H}
    (hx : IsKOrthonormalBasis K x) (hf : IsKDualFrame K x f) :
    f = fun i ↦ K.adjoint (x i) :=
  hx.existsUnique_isKDualFrame.unique hf hx.isKDualFrame_adjoint

/-! ### Adjoint stability, counterexample to Proposition 1.19, and sharp co-isometry equivalences -/

/-- **Unconditional Adjoint Stability of $K$-Orthonormal Bases**: for *any* bounded linear operator
`K : H →L[𝕜] H` and any `K`-orthonormal basis `x : ι → H`, the family `i ↦ K.adjoint (x i)` is a
`K.adjoint`-orthonormal basis for `H` (without requiring `K` to be a co-isometry). -/
theorem IsKOrthonormalBasis.isKOrthonormalBasis_adjoint {K : H →L[𝕜] H} {x : ι → H}
    (hx : IsKOrthonormalBasis K x) :
    IsKOrthonormalBasis K.adjoint (fun i ↦ K.adjoint (x i)) := by
  classical
  have hKKx : ∀ i : ι, K (K.adjoint (x i)) = x i := fun i ↦ by
    calc K (K.adjoint (x i)) = (K ∘L K.adjoint) (x i) := rfl
      _ = frameOp (𝕜 := 𝕜) x (x i) := by rw [frameOp_eq_comp_adjoint_of_isKOrthonormalBasis hx]
      _ = x i := frameOp_orthonormal_self hx.orthonormal i
  have horth : Orthonormal 𝕜 (fun i ↦ K.adjoint (x i)) := by
    rw [orthonormal_iff_ite]
    intro i j
    calc ⟪K.adjoint (x i), K.adjoint (x j)⟫_𝕜
          = ⟪K.adjoint.adjoint (K.adjoint (x i)), x j⟫_𝕜 :=
            (K.adjoint.adjoint_inner_left (x j) (K.adjoint (x i))).symm
      _ = ⟪K (K.adjoint (x i)), x j⟫_𝕜 := by rw [K.adjoint_adjoint]
      _ = ⟪x i, x j⟫_𝕜 := by rw [hKKx i]
      _ = if i = j then 1 else 0 := orthonormal_iff_ite.mp hx.orthonormal i j
  refine ⟨horth, fun z ↦ ?_⟩
  have hinner : ∀ i, ⟪K.adjoint (x i), z⟫_𝕜 = ⟪x i, K z⟫_𝕜 := fun i ↦ K.adjoint_inner_left z (x i)
  simp_rw [hinner, adjoint_adjoint]
  obtain ⟨hsum, htsum⟩ := hx.isParsevalKFrame (K z)
  have hnorm_eq : ‖K.adjoint (K z)‖ ^ 2 = ‖K z‖ ^ 2 := by
    calc ‖K.adjoint (K z)‖ ^ 2
        = RCLike.re ⟪(K ∘L K.adjoint) (K z), K z⟫_𝕜 := by
          simpa only [adjoint_adjoint] using K.adjoint.apply_norm_sq_eq_inner_adjoint_left (K z)
      _ = RCLike.re ⟪(frameOp (𝕜 := 𝕜) x ∘L K) z, K z⟫_𝕜 := by
          rw [frameOp_eq_comp_adjoint_of_isKOrthonormalBasis hx]
          rfl
      _ = ‖K z‖ ^ 2 := by rw [hx.frameOp_comp_self, inner_self_eq_norm_sq]
  exact ⟨hsum, hnorm_eq.symm.trans htsum⟩

/-- **Counterexample on `ℓ²(ℕ, ℂ)`**: the unilateral right shift `K` on `lp (fun _ : ℕ ↦ ℂ) 2`
satisfies `K ≠ 0`, `x n = K (e n)` is a `K`-orthonormal basis, `n ↦ K.adjoint (x n)` is a
`K.adjoint`-orthonormal basis, yet `K` is *not* a co-isometry. -/
theorem counterexample_prop1_19 :
    ∃ (K : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)
      (x : ℕ → lp (fun _ : ℕ ↦ ℂ) 2),
      K ≠ 0 ∧ IsKOrthonormalBasis K x ∧
        IsKOrthonormalBasis K.adjoint (fun n ↦ K.adjoint (x n)) ∧ ¬ IsCoisometry K := by
  let e : HilbertBasis ℕ ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := lpSingleHilbertBasis ℂ ℕ
  let K : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 := basisRightShift e
  let x : ℕ → lp (fun _ : ℕ ↦ ℂ) 2 := fun n ↦ K (e n)
  have hx : IsKOrthonormalBasis K x :=
    ⟨orthonormal_map_basisRightShift e, isParsevalKFrame_basisRightShift e⟩
  have hK_ne : K ≠ 0 := by
    intro h0
    have he1 : e 1 = 0 := by simpa [K, h0] using (basisRightShift_apply_basis e 0).symm
    have hnorm : ‖e 1‖ = 1 := e.orthonormal.1 1
    rw [he1, norm_zero] at hnorm
    exact zero_ne_one hnorm
  have hnot_coiso : ¬ IsCoisometry K := by
    intro hco
    have hnorm := hco (e 0)
    rw [adjoint_basisRightShift_apply_zero e, norm_zero, e.orthonormal.1 0] at hnorm
    exact zero_ne_one hnorm
  exact ⟨K, x, hK_ne, hx, hx.isKOrthonormalBasis_adjoint, hnot_coiso⟩

/-- **Sharp Co-Isometry Characterization**: for a `K`-orthonormal basis `x : ι → H`, `K` is a
co-isometry if and only if `x` is an ordinary orthonormal basis sequence for `H`. -/
theorem IsKOrthonormalBasis.isCoisometry_iff_isOrthonormalBasisSeq {K : H →L[𝕜] H} {x : ι → H}
    (hx : IsKOrthonormalBasis K x) : IsCoisometry K ↔ IsOrthonormalBasisSeq 𝕜 x := by
  refine ⟨fun hK ↦ ⟨hx.orthonormal, fun z ↦ ?_⟩, fun hu z ↦ ?_⟩
  · obtain ⟨hsum, htsum⟩ := hx.isParsevalKFrame z
    exact ⟨hsum, htsum.symm.trans (by rw [hK z])⟩
  · refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [(hx.isParsevalKFrame z).2, (hu.2 z).2]

/-- **Sharp Isometry Characterization**: for a `K`-orthonormal basis `x : ι → H`, `K` is an
operator isometry if and only if `i ↦ K.adjoint (x i)` is an ordinary orthonormal basis sequence
for `H`. -/
theorem IsKOrthonormalBasis.isOperatorIsometry_iff_isOrthonormalBasisSeq_adjoint {K : H →L[𝕜] H}
    {x : ι → H} (hx : IsKOrthonormalBasis K x) :
    IsOperatorIsometry K ↔ IsOrthonormalBasisSeq 𝕜 (fun i ↦ K.adjoint (x i)) := by
  simpa only [isCoisometry_iff, adjoint_adjoint] using
    hx.isKOrthonormalBasis_adjoint.isCoisometry_iff_isOrthonormalBasisSeq

end KOrthonormalBases

end Papers.arxiv_2407_00857
