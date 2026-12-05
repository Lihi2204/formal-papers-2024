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

public import Papers.arxiv_2407_00857.SuperFrames

/-!
# $K \oplus L$-Orthonormal Bases for Super Hilbert Spaces

This module formalizes Section 2.4 of the paper: non-orthonormality of direct sums of two
orthonormal systems, necessary and sufficient conditions for $\{x_i \oplus y_i\}$ to be a
$(K \oplus L)$-orthonormal basis (both in degenerate cases $K = 0$ or $L = 0$ and in the
non-degenerate case $K \neq 0, L \neq 0$), block-diagonal operator isometries and co-isometries on
$H_1 \oplus H_2$, unconditional $(K^* \oplus L^*)$-orthonormal-basis stability of
$\{K^* x_i \oplus L^* y_i\}$, the `ℓ²(ℕ, ℂ)` counterexample and sharp co-isometry equivalences
for Proposition 2.26, and the repaired characterization of complete strongly disjoint pairs of
Parseval frames with orthogonal-complement analysis ranges (Corollary 2.27), proved under
standard Lean axioms.

## Main declarations

* Non-orthonormality and $(K \oplus L)$-orthonormal basis criteria:
  `not_orthonormal_directSumSeq`, `isKOrthonormalBasis_directSumOp_zero_left_iff`,
  `isKOrthonormalBasis_directSumOp_zero_right_iff`,
  `IsKOrthonormalBasis.existsUnique_isKDualFrame_directSumOp`,
  `IsKOrthonormalBasis.left_nonminimal_kFrame_and_dual`,
  `IsKOrthonormalBasis.right_nonminimal_kFrame_and_dual`,
  `prop2_23_iii_of_isKOrthonormalBasis`, `IsKOrthonormalBasis.isKFrame_directSumSeq_adjoint`.
* Block-diagonal isometries and co-isometries:
  `isOperatorIsometry_directSumOp_iff`, `isCoisometry_directSumOp_iff`.
* Adjoint stability, counterexamples, and sharp equivalences:
  `IsKOrthonormalBasis.directSumSeq_adjoint`, `counterexample_prop2_26`, `counterexample_cor2_27`,
  `IsKOrthonormalBasis.isCoisometry_and_iff_isOrthonormalBasisSeq_directSumSeq`,
  `IsKOrthonormalBasis.isOperatorIsometry_and_iff_isOrthonormalBasisSeq_directSumSeq_adjoint`.
* Complete strongly disjoint Parseval pairs and repaired Corollary 2.27:
  `IsCompleteStronglyDisjointParsevalPair`, `IsParsevalFrameSeq.isClosed_range_analysisOp`,
  `IsCompleteStronglyDisjointParsevalPair.inner_analysisOp_eq_zero`,
  `IsCompleteStronglyDisjointParsevalPair.isClosed_range_analysisOp_left`,
  `IsCompleteStronglyDisjointParsevalPair.isClosed_range_analysisOp_right`,
  `IsCompleteStronglyDisjointParsevalPair.topologicalClosure_range_analysisOp_left_eq_orthogonal`,
  `IsCompleteStronglyDisjointParsevalPair.topologicalClosure_range_analysisOp_right_eq_orthogonal`,
  `IsCompleteStronglyDisjointParsevalPair.range_analysisOp_left_eq_orthogonal`,
  `IsCompleteStronglyDisjointParsevalPair.range_analysisOp_right_eq_orthogonal`,
  `IsKOrthonormalBasis.isCompleteStronglyDisjointParsevalPair`,
  `IsKOrthonormalBasis.isClosed_range_analysisOp_left`,
  `IsKOrthonormalBasis.isClosed_range_analysisOp_right`,
  `IsKOrthonormalBasis.topologicalClosure_range_analysisOp_eq_orthogonal`,
  `IsKOrthonormalBasis.range_analysisOp_eq_orthogonal`, `example_cor2_27_lp`.

## Source correspondence

From Section 2.4 of `main.tex` (`arXiv:2407.00857v1`):

* Proposition 2.22 (lines 609–614): `not_orthonormal_directSumSeq`.
* Proposition 2.23 (, lines 617–656):
  `isKOrthonormalBasis_directSumOp_zero_left_iff`,
  `isKOrthonormalBasis_directSumOp_zero_right_iff`,
  `IsKOrthonormalBasis.existsUnique_isKDualFrame_directSumOp`,
  `IsKOrthonormalBasis.left_nonminimal_kFrame_and_dual`,
  `IsKOrthonormalBasis.right_nonminimal_kFrame_and_dual`,
  `prop2_23_iii_of_isKOrthonormalBasis`.
* Remark following Proposition 2.23 (line 657):
  `IsKOrthonormalBasis.isKFrame_directSumSeq_adjoint`.
* Lemma 2.24 (lines 659–682): `isOperatorIsometry_directSumOp_iff`.
* Lemma 2.25 (, lines 683–693): `isCoisometry_directSumOp_iff`.
* Proposition 2.26 (, lines 694–709):
  `IsKOrthonormalBasis.directSumSeq_adjoint`, `counterexample_prop2_26`,
  `IsKOrthonormalBasis.isCoisometry_and_iff_isOrthonormalBasisSeq_directSumSeq`,
  `IsKOrthonormalBasis.isOperatorIsometry_and_iff_isOrthonormalBasisSeq_directSumSeq_adjoint`.
* Corollary 2.27 (lines 711–719): `IsCompleteStronglyDisjointParsevalPair`,
  `counterexample_cor2_27`, `IsParsevalFrameSeq.isClosed_range_analysisOp`,
  `IsCompleteStronglyDisjointParsevalPair.inner_analysisOp_eq_zero`,
  `IsCompleteStronglyDisjointParsevalPair.isClosed_range_analysisOp_left`,
  `IsCompleteStronglyDisjointParsevalPair.isClosed_range_analysisOp_right`,
  `IsCompleteStronglyDisjointParsevalPair.range_analysisOp_left_eq_orthogonal`,
  `IsCompleteStronglyDisjointParsevalPair.range_analysisOp_right_eq_orthogonal`,
  `IsKOrthonormalBasis.isCompleteStronglyDisjointParsevalPair`,
  `IsKOrthonormalBasis.isClosed_range_analysisOp_left`,
  `IsKOrthonormalBasis.isClosed_range_analysisOp_right`,
  `IsKOrthonormalBasis.range_analysisOp_eq_orthogonal`, `example_cor2_27_lp`.

## Formalization Notes

* In Proposition 2.26 (, lines 694–709 of `arXiv:2407.00857v1`), condition (i)
  (`{K^* x_n ⊕ L^* y_n}` is a `(K^* ⊕ L^*)`-orthonormal basis) holds unconditionally for all
  bounded operators `K, L` and every `(K ⊕ L)`-orthonormal basis `{x_n ⊕ y_n}`
  (`IsKOrthonormalBasis.directSumSeq_adjoint`), inheriting the oversight in Proposition 1.19.
  The parity-masked basis witness on `lp (fun _ : ℕ ↦ ℂ) 2` (`counterexample_prop2_26`)
  satisfies `K ≠ 0`, `L ≠ 0`, and produces a `(K ⊕ L)`-orthonormal basis whose adjoint image is a
  `(K^* ⊕ L^*)`-orthonormal basis while neither `K` nor `L` is a co-isometry. Consequently,
  Corollary 2.27 (lines 711–719) fails on the same witness (`counterexample_cor2_27`) and is
  repaired by replacing condition (i) of Proposition 2.26 with the co-isometry hypothesis
  `IsCoisometry K ∧ IsCoisometry L`, with a concrete co-isometry witness constructed in
  `example_cor2_27_lp`.
-/

@[expose] public section

noncomputable section

open Filter Set Topology ContinuousLinearMap
open scoped ComplexOrder ENNReal InnerProduct InnerProductSpace NNReal ComplexConjugate lp

namespace Papers.arxiv_2407_00857

/-! ### Non-orthonormality of direct sums of orthonormal systems -/

section NonOrthonormal

variable {𝕜 H₁ H₂ ι : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂]

/-- **Non-Orthonormality of Direct Sums of Orthonormal Systems**: if `x : ι → H₁` and `y : ι → H₂`
are orthonormal systems over a nonempty index type `ι`, then `directSumSeq x y` is never
orthonormal in `WithLp 2 (H₁ × H₂)` (each vector has squared norm `1 + 1 = 2 ≠ 1`). -/
theorem not_orthonormal_directSumSeq [Nonempty ι] {x : ι → H₁} {y : ι → H₂}
    (hx : Orthonormal 𝕜 x) (hy : Orthonormal 𝕜 y) :
    ¬ Orthonormal 𝕜 (directSumSeq x y) := by
  intro hxy
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hsq : ‖directSumSeq x y i‖ ^ 2 = 2 := by
    rw [directSumSeq_apply, WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd,
      hx.1 i, hy.1 i]
    norm_num
  rw [hxy.1 i] at hsq
  norm_num at hsq

end NonOrthonormal

/-! ### Necessary and sufficient conditions for $(K \oplus L)$-orthonormal bases -/

section KOrthonormalBasisCriteria

variable {𝕜 H₁ H₂ ι : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]

private lemma isKDualFrame_comp_of_directSumSeq {K : H₁ →L[𝕜] H₁} {L : H₂ →L[𝕜] H₂}
    {x : ι → H₁} {y : ι → H₂} {f : ι → H₁} {g : ι → H₂}
    (hx : IsKFrame K x) (hy : IsKFrame L y)
    (hfg : IsKDualFrame (directSumOp K L) (directSumSeq x y) (directSumSeq f g)) :
    IsKDualFrame K x f ∧ IsKDualFrame L y g := by
  have hxy_b : IsBesselSeq 𝕜 (directSumSeq x y) :=
    isBesselSeq_directSumSeq_iff.mpr ⟨hx.isBesselSeq, hy.isBesselSeq⟩
  obtain ⟨hfg_b, hcomp⟩ :=
    (isKDualFrame_iff_synthesisOp_comp_analysisOp hxy_b (directSumOp K L) (directSumSeq f g)).mp hfg
  obtain ⟨hf_b, hg_b⟩ := isBesselSeq_directSumSeq_iff.mp hfg_b
  refine ⟨(isKDualFrame_iff_synthesisOp_comp_analysisOp hx.isBesselSeq K f).mpr ⟨hf_b, ?_⟩,
    (isKDualFrame_iff_synthesisOp_comp_analysisOp hy.isBesselSeq L g).mpr ⟨hg_b, ?_⟩⟩
  · ext u
    have hu := DFunLike.congr_fun hcomp (WithLp.toLp 2 (u, (0 : H₂)))
    simp only [comp_apply, analysisOp_directSumSeq_toLp hf_b hg_b, map_zero, add_zero,
      synthesisOp_directSumSeq_apply hx.isBesselSeq hy.isBesselSeq, directSumOp_toLp] at hu
    exact congrArg WithLp.fst hu
  · ext v
    have hv := DFunLike.congr_fun hcomp (WithLp.toLp 2 ((0 : H₁), v))
    simp only [comp_apply, analysisOp_directSumSeq_toLp hf_b hg_b, map_zero, zero_add,
      synthesisOp_directSumSeq_apply hx.isBesselSeq hy.isBesselSeq, directSumOp_toLp] at hv
    exact congrArg WithLp.snd hv

/-- **Degenerate Left Criterion (`K = 0`)**: `directSumSeq x y` is a
`(directSumOp K L)`-orthonormal basis for `WithLp 2 (H₁ × H₂)` if and only if `x i = 0` for all
`i : ι` and `y` is an `L`-orthonormal basis for `H₂` (generalizing Proposition 2.23(i) to all
`L`, without needing `L ≠ 0`). -/
theorem isKOrthonormalBasis_directSumOp_zero_left_iff
    {K : H₁ →L[𝕜] H₁} {L : H₂ →L[𝕜] H₂} (hK : K = 0)
    {x : ι → H₁} {y : ι → H₂} :
    IsKOrthonormalBasis (directSumOp K L) (directSumSeq x y) ↔
      (∀ i : ι, x i = 0) ∧ IsKOrthonormalBasis L y := by
  subst hK
  refine ⟨fun hxy ↦ ?_, fun ⟨hx0, hy⟩ ↦ ?_⟩
  · obtain ⟨hx_pf, hy_pf⟩ := hxy.isParsevalKFrame.of_directSumOp
    have hx0 : ∀ i : ι, x i = 0 := fun i ↦ by
      obtain ⟨hsum, htsum⟩ := hx_pf (x i)
      simp only [map_zero, zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow] at htsum
      have hle : ‖⟪x i, x i⟫_𝕜‖ ^ 2 ≤ ∑' i_1 : ι, ‖⟪x i_1, x i⟫_𝕜‖ ^ 2 :=
        le_hasSum hsum.hasSum i fun _ _ ↦ sq_nonneg _
      have hsq0 : ‖⟪x i, x i⟫_𝕜‖ ^ 2 = 0 := le_antisymm (htsum ▸ hle) (sq_nonneg _)
      exact inner_self_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))
    have hy_orth : Orthonormal 𝕜 y := by
      refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
      · have hn := hxy.orthonormal.1 i
        have hsq : ‖directSumSeq x y i‖ ^ 2 = ‖y i‖ ^ 2 := by
          rw [directSumSeq_apply, WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd,
            hx0 i, norm_zero]
          ring
        rw [hn] at hsq
        exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by linarith)
      · have hij' := hxy.orthonormal.2 hij
        dsimp only at hij' ⊢
        rw [directSumSeq_apply, directSumSeq_apply, WithLp.prod_inner_apply] at hij'
        change ⟪x i, x j⟫_𝕜 + ⟪y i, y j⟫_𝕜 = 0 at hij'
        rw [hx0 i, hx0 j, inner_zero_left, zero_add] at hij'
        exact hij'
    exact ⟨hx0, ⟨hy_orth, hy_pf⟩⟩
  · have horth : Orthonormal 𝕜 (directSumSeq x y) := by
      refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
      · refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
        rw [directSumSeq_apply, WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd,
          hx0 i, norm_zero, hy.orthonormal.1 i]
        norm_num
      · dsimp only
        rw [directSumSeq_apply, directSumSeq_apply, WithLp.prod_inner_apply]
        change ⟪x i, x j⟫_𝕜 + ⟪y i, y j⟫_𝕜 = 0
        rw [hx0 i, hx0 j, inner_zero_left, zero_add]
        exact hy.orthonormal.2 hij
    refine ⟨horth, fun z ↦ ?_⟩
    have hinner : ∀ i : ι, ⟪directSumSeq x y i, z⟫_𝕜 = ⟪y i, z.snd⟫_𝕜 := fun i ↦ by
      rw [directSumSeq_apply, WithLp.prod_inner_apply]
      change ⟪x i, z.fst⟫_𝕜 + ⟪y i, z.snd⟫_𝕜 = ⟪y i, z.snd⟫_𝕜
      rw [hx0 i, inner_zero_left, zero_add]
    simp_rw [hinner]
    have hnorm : ‖(directSumOp (0 : H₁ →L[𝕜] H₁) L).adjoint z‖ ^ 2 = ‖L.adjoint z.snd‖ ^ 2 := by
      rw [norm_adjoint_directSumOp_apply_sq, map_zero, zero_apply, norm_zero]
      ring
    rw [hnorm]
    exact hy.isParsevalKFrame z.snd

/-- **Degenerate Right Criterion (`L = 0`)**: `directSumSeq x y` is a
`(directSumOp K L)`-orthonormal basis for `WithLp 2 (H₁ × H₂)` if and only if `y i = 0` for all
`i : ι` and `x` is a `K`-orthonormal basis for `H₁` (generalizing Proposition 2.23(ii) to all
`K`, without needing `K ≠ 0`). -/
theorem isKOrthonormalBasis_directSumOp_zero_right_iff
    {K : H₁ →L[𝕜] H₁} {L : H₂ →L[𝕜] H₂} (hL : L = 0)
    {x : ι → H₁} {y : ι → H₂} :
    IsKOrthonormalBasis (directSumOp K L) (directSumSeq x y) ↔
      (∀ i : ι, y i = 0) ∧ IsKOrthonormalBasis K x := by
  subst hL
  refine ⟨fun hxy ↦ ?_, fun ⟨hy0, hx⟩ ↦ ?_⟩
  · obtain ⟨hx_pf, hy_pf⟩ := hxy.isParsevalKFrame.of_directSumOp
    have hy0 : ∀ i : ι, y i = 0 := fun i ↦ by
      obtain ⟨hsum, htsum⟩ := hy_pf (y i)
      simp only [map_zero, zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow] at htsum
      have hle : ‖⟪y i, y i⟫_𝕜‖ ^ 2 ≤ ∑' i_1 : ι, ‖⟪y i_1, y i⟫_𝕜‖ ^ 2 :=
        le_hasSum hsum.hasSum i fun _ _ ↦ sq_nonneg _
      have hsq0 : ‖⟪y i, y i⟫_𝕜‖ ^ 2 = 0 := le_antisymm (htsum ▸ hle) (sq_nonneg _)
      exact inner_self_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))
    have hx_orth : Orthonormal 𝕜 x := by
      refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
      · have hn := hxy.orthonormal.1 i
        have hsq : ‖directSumSeq x y i‖ ^ 2 = ‖x i‖ ^ 2 := by
          rw [directSumSeq_apply, WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd,
            hy0 i, norm_zero]
          ring
        rw [hn] at hsq
        exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by linarith)
      · have hij' := hxy.orthonormal.2 hij
        dsimp only at hij' ⊢
        rw [directSumSeq_apply, directSumSeq_apply, WithLp.prod_inner_apply] at hij'
        change ⟪x i, x j⟫_𝕜 + ⟪y i, y j⟫_𝕜 = 0 at hij'
        rw [hy0 i, hy0 j, inner_zero_left, add_zero] at hij'
        exact hij'
    exact ⟨hy0, ⟨hx_orth, hx_pf⟩⟩
  · have horth : Orthonormal 𝕜 (directSumSeq x y) := by
      refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
      · refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
        rw [directSumSeq_apply, WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd,
          hy0 i, norm_zero, hx.orthonormal.1 i]
        norm_num
      · dsimp only
        rw [directSumSeq_apply, directSumSeq_apply, WithLp.prod_inner_apply]
        change ⟪x i, x j⟫_𝕜 + ⟪y i, y j⟫_𝕜 = 0
        rw [hy0 i, hy0 j, inner_zero_left, add_zero]
        exact hx.orthonormal.2 hij
    refine ⟨horth, fun z ↦ ?_⟩
    have hinner : ∀ i : ι, ⟪directSumSeq x y i, z⟫_𝕜 = ⟪x i, z.fst⟫_𝕜 := fun i ↦ by
      rw [directSumSeq_apply, WithLp.prod_inner_apply]
      change ⟪x i, z.fst⟫_𝕜 + ⟪y i, z.snd⟫_𝕜 = ⟪x i, z.fst⟫_𝕜
      rw [hy0 i, inner_zero_left, add_zero]
    simp_rw [hinner]
    have hnorm : ‖(directSumOp K (0 : H₂ →L[𝕜] H₂)).adjoint z‖ ^ 2 = ‖K.adjoint z.fst‖ ^ 2 := by
      rw [norm_adjoint_directSumOp_apply_sq, map_zero, zero_apply, norm_zero]
      ring
    rw [hnorm]
    exact hx.isParsevalKFrame z.fst

/-- **Unique Dual of a $(K \oplus L)$-Orthonormal Basis**: if `directSumSeq x y` is a
`(directSumOp K L)`-orthonormal basis, then
`directSumSeq (fun i ↦ K.adjoint (x i)) (fun i ↦ L.adjoint (y i))` is its unique
`(directSumOp K L)`-dual frame (generalizing Proposition 2.23(iii)(a) to all `K, L`). -/
theorem IsKOrthonormalBasis.existsUnique_isKDualFrame_directSumOp
    {K : H₁ →L[𝕜] H₁} {L : H₂ →L[𝕜] H₂}
    {x : ι → H₁} {y : ι → H₂}
    (hxy : IsKOrthonormalBasis (directSumOp K L) (directSumSeq x y)) :
    (∃! f, IsKDualFrame (directSumOp K L) (directSumSeq x y) f) ∧
      IsKDualFrame (directSumOp K L) (directSumSeq x y)
        (directSumSeq (fun i ↦ K.adjoint (x i)) (fun i ↦ L.adjoint (y i))) := by
  refine ⟨hxy.existsUnique_isKDualFrame, ?_⟩
  have hdual := hxy.isKDualFrame_adjoint
  rw [adjoint_directSumOp, directSumOp_directSumSeq] at hdual
  exact hdual

/-- **First-Component Consequence for Non-Degenerate $(K \oplus L)$-Orthonormal Bases**: for
`K ≠ 0` and `L ≠ 0`, if `directSumSeq x y` is a `(directSumOp K L)`-orthonormal basis, then `x` is
a non-minimal `K`-frame for `H₁` with `K`-dual frame `i ↦ K.adjoint (x i)`. -/
theorem IsKOrthonormalBasis.left_nonminimal_kFrame_and_dual
    {K : H₁ →L[𝕜] H₁} {L : H₂ →L[𝕜] H₂} (hK : K ≠ 0) (hL : L ≠ 0)
    {x : ι → H₁} {y : ι → H₂}
    (hxy : IsKOrthonormalBasis (directSumOp K L) (directSumSeq x y)) :
    IsKFrame K x ∧ ¬ IsKMinimalFrame K x ∧ IsKDualFrame K x (fun i ↦ K.adjoint (x i)) := by
  obtain ⟨hx, hy⟩ := hxy.isKFrame.of_directSumOp
  have hnmin : ¬ IsKMinimalFrame K x := fun hmin ↦
    not_isKFrame_directSumSeq_of_isKMinimalFrame hK hL (Or.inl hmin) hxy.isKFrame
  have hdual := hxy.existsUnique_isKDualFrame_directSumOp.2
  exact ⟨hx, hnmin, (isKDualFrame_comp_of_directSumSeq hx hy hdual).1⟩

/-- **Second-Component Consequence for Non-Degenerate $(K \oplus L)$-Orthonormal Bases**: for
`K ≠ 0` and `L ≠ 0`, if `directSumSeq x y` is a `(directSumOp K L)`-orthonormal basis, then `y` is
a non-minimal `L`-frame for `H₂` with `L`-dual frame `i ↦ L.adjoint (y i)`. -/
theorem IsKOrthonormalBasis.right_nonminimal_kFrame_and_dual
    {K : H₁ →L[𝕜] H₁} {L : H₂ →L[𝕜] H₂} (hK : K ≠ 0) (hL : L ≠ 0)
    {x : ι → H₁} {y : ι → H₂}
    (hxy : IsKOrthonormalBasis (directSumOp K L) (directSumSeq x y)) :
    IsKFrame L y ∧ ¬ IsKMinimalFrame L y ∧ IsKDualFrame L y (fun i ↦ L.adjoint (y i)) := by
  obtain ⟨hx, hy⟩ := hxy.isKFrame.of_directSumOp
  have hnmin : ¬ IsKMinimalFrame L y := fun hmin ↦
    not_isKFrame_directSumSeq_of_isKMinimalFrame hK hL (Or.inr hmin) hxy.isKFrame
  have hdual := hxy.existsUnique_isKDualFrame_directSumOp.2
  exact ⟨hy, hnmin, (isKDualFrame_comp_of_directSumSeq hx hy hdual).2⟩

/-- Combined non-degenerate necessary conditions for a `(directSumOp K L)`-orthonormal basis
`directSumSeq x y` when `K ≠ 0` and `L ≠ 0`. -/
theorem prop2_23_iii_of_isKOrthonormalBasis
    {K : H₁ →L[𝕜] H₁} {L : H₂ →L[𝕜] H₂} (hK : K ≠ 0) (hL : L ≠ 0)
    {x : ι → H₁} {y : ι → H₂}
    (hxy : IsKOrthonormalBasis (directSumOp K L) (directSumSeq x y)) :
    ((∃! f, IsKDualFrame (directSumOp K L) (directSumSeq x y) f) ∧
      IsKDualFrame (directSumOp K L) (directSumSeq x y)
        (directSumSeq (fun i ↦ K.adjoint (x i)) (fun i ↦ L.adjoint (y i)))) ∧
    (IsKFrame K x ∧ ¬ IsKMinimalFrame K x ∧ IsKDualFrame K x (fun i ↦ K.adjoint (x i))) ∧
    (IsKFrame L y ∧ ¬ IsKMinimalFrame L y ∧ IsKDualFrame L y (fun i ↦ L.adjoint (y i))) :=
  ⟨hxy.existsUnique_isKDualFrame_directSumOp,
    hxy.left_nonminimal_kFrame_and_dual hK hL,
    hxy.right_nonminimal_kFrame_and_dual hK hL⟩

/-- If `directSumSeq x y` is a `(directSumOp K L)`-orthonormal basis for `WithLp 2 (H₁ × H₂)`,
then `directSumSeq (fun i ↦ K.adjoint (x i)) (fun i ↦ L.adjoint (y i))` is a
`(directSumOp K.adjoint L.adjoint)`-frame for `WithLp 2 (H₁ × H₂)`. -/
theorem IsKOrthonormalBasis.isKFrame_directSumSeq_adjoint
    {K : H₁ →L[𝕜] H₁} {L : H₂ →L[𝕜] H₂} {x : ι → H₁} {y : ι → H₂}
    (hxy : IsKOrthonormalBasis (directSumOp K L) (directSumSeq x y)) :
    IsKFrame (directSumOp K.adjoint L.adjoint)
      (directSumSeq (fun i ↦ K.adjoint (x i)) (fun i ↦ L.adjoint (y i))) := by
  have hk := hxy.isKDualFrame_adjoint.isKFrame_adjoint hxy.isKFrame
  rw [adjoint_directSumOp, directSumOp_directSumSeq] at hk
  exact hk

end KOrthonormalBasisCriteria

/-! ### Block-diagonal isometries and co-isometries on $H_1 \oplus H_2$ -/

section BlockIsometries

variable {𝕜 H₁ H₂ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂]

/-- **Block-Diagonal Operator Isometry Characterization**: `directSumOp K L` is an operator
isometry on `WithLp 2 (H₁ × H₂)` if and only if both `K` and `L` are operator isometries. -/
theorem isOperatorIsometry_directSumOp_iff (K : H₁ →L[𝕜] H₁) (L : H₂ →L[𝕜] H₂) :
    IsOperatorIsometry (directSumOp K L) ↔ IsOperatorIsometry K ∧ IsOperatorIsometry L := by
  refine ⟨fun hKL ↦ ⟨fun u ↦ ?_, fun v ↦ ?_⟩, fun ⟨hK, hL⟩ z ↦ ?_⟩
  · have hu := hKL (WithLp.toLp 2 (u, (0 : H₂)))
    have h1 : ‖directSumOp K L (WithLp.toLp 2 (u, (0 : H₂)))‖ = ‖K u‖ := by
      rw [directSumOp_toLp, map_zero]
      exact (WithLp.inlLi 2 𝕜 H₁ H₂).norm_map (K u)
    have h2 : ‖WithLp.toLp 2 (u, (0 : H₂))‖ = ‖u‖ :=
      (WithLp.inlLi 2 𝕜 H₁ H₂).norm_map u
    rwa [h1, h2] at hu
  · have hv := hKL (WithLp.toLp 2 ((0 : H₁), v))
    have h1 : ‖directSumOp K L (WithLp.toLp 2 ((0 : H₁), v))‖ = ‖L v‖ := by
      rw [directSumOp_toLp, map_zero]
      exact (WithLp.inrLi 2 𝕜 H₁ H₂).norm_map (L v)
    have h2 : ‖WithLp.toLp 2 ((0 : H₁), v)‖ = ‖v‖ :=
      (WithLp.inrLi 2 𝕜 H₁ H₂).norm_map v
    rwa [h1, h2] at hv
  · refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [norm_directSumOp_apply_sq, WithLp.prod_norm_sq_eq_of_L2, hK z.fst, hL z.snd]

/-- **Block-Diagonal Co-Isometry Characterization**: `directSumOp K L` is a co-isometry on
`WithLp 2 (H₁ × H₂)` if and only if both `K` and `L` are co-isometries. -/
theorem isCoisometry_directSumOp_iff [CompleteSpace H₁] [CompleteSpace H₂]
    (K : H₁ →L[𝕜] H₁) (L : H₂ →L[𝕜] H₂) :
    IsCoisometry (directSumOp K L) ↔ IsCoisometry K ∧ IsCoisometry L := by
  rw [isCoisometry_iff, isCoisometry_iff, isCoisometry_iff, adjoint_directSumOp,
    isOperatorIsometry_directSumOp_iff]

end BlockIsometries

/-! ### Adjoint stability, erratum counterexample, and sharp equivalences -/

section AdjointStabilityAndSharpEquivalences

variable {𝕜 H H₁ H₂ ι : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]

/-- **Unconditional Adjoint Stability for $(K \oplus L)$-Orthonormal Bases**: for *any* bounded
operators `K : H₁ →L[𝕜] H₁` and `L : H₂ →L[𝕜] H₂` and any `(directSumOp K L)`-orthonormal basis
`directSumSeq x y`, the adjoint image
`directSumSeq (fun i ↦ K.adjoint (x i)) (fun i ↦ L.adjoint (y i))` is always a
`(directSumOp K.adjoint L.adjoint)`-orthonormal basis (without requiring `K` or `L` to be
co-isometries). -/
theorem IsKOrthonormalBasis.directSumSeq_adjoint
    {K : H₁ →L[𝕜] H₁} {L : H₂ →L[𝕜] H₂} {x : ι → H₁} {y : ι → H₂}
    (hxy : IsKOrthonormalBasis (directSumOp K L) (directSumSeq x y)) :
    IsKOrthonormalBasis (directSumOp K.adjoint L.adjoint)
      (directSumSeq (fun i ↦ K.adjoint (x i)) (fun i ↦ L.adjoint (y i))) := by
  have hadj := hxy.isKOrthonormalBasis_adjoint
  rw [adjoint_directSumOp, directSumOp_directSumSeq] at hadj
  exact hadj

private def evenBasisMask (e : HilbertBasis ℕ 𝕜 H) (n : ℕ) : H :=
  if Even n then e n else 0

private def oddBasisMask (e : HilbertBasis ℕ 𝕜 H) (n : ℕ) : H :=
  if Odd n then e n else 0

private lemma isKOrthonormalBasis_evenOddMask (e : HilbertBasis ℕ 𝕜 H) :
    IsKOrthonormalBasis (directSumOp (basisEvenShift e) (basisOddShift e))
      (directSumSeq (evenBasisMask e) (oddBasisMask e)) := by
  refine ⟨⟨fun n ↦ ?_, fun n m hnm ↦ ?_⟩, fun z ↦ ?_⟩
  · refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [directSumSeq_apply, WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd]
    rcases Nat.even_or_odd n with hn | hn
    · have hn' : ¬ Odd n := Nat.not_odd_iff_even.mpr hn
      simp [evenBasisMask, oddBasisMask, hn, hn', e.orthonormal.1 n]
    · have hn' : ¬ Even n := Nat.not_even_iff_odd.mpr hn
      simp [evenBasisMask, oddBasisMask, hn, hn', e.orthonormal.1 n]
  · dsimp only
    rw [directSumSeq_apply, directSumSeq_apply, WithLp.prod_inner_apply]
    change ⟪evenBasisMask e n, evenBasisMask e m⟫_𝕜 + ⟪oddBasisMask e n, oddBasisMask e m⟫_𝕜 = 0
    have hx : ⟪evenBasisMask e n, evenBasisMask e m⟫_𝕜 = 0 := by
      dsimp only [evenBasisMask]
      split_ifs with hn hm hm
      · exact e.orthonormal.2 hnm
      · exact inner_zero_right _
      · exact inner_zero_left _
      · exact inner_zero_left _
    have hy : ⟪oddBasisMask e n, oddBasisMask e m⟫_𝕜 = 0 := by
      dsimp only [oddBasisMask]
      split_ifs with hn hm hm
      · exact e.orthonormal.2 hnm
      · exact inner_zero_right _
      · exact inner_zero_left _
      · exact inner_zero_left _
    rw [hx, hy, add_zero]
  · let fx : ℕ → ℝ := fun n ↦ ‖⟪evenBasisMask e n, z.fst⟫_𝕜‖ ^ 2
    let fy : ℕ → ℝ := fun n ↦ ‖⟪oddBasisMask e n, z.snd⟫_𝕜‖ ^ 2
    have hpt : ∀ n : ℕ,
        ‖⟪directSumSeq (evenBasisMask e) (oddBasisMask e) n, z⟫_𝕜‖ ^ 2 = fx n + fy n := fun n ↦ by
      rw [directSumSeq_apply, WithLp.prod_inner_apply]
      rcases Nat.even_or_odd n with hn | hn
      · have hn' : ¬ Odd n := Nat.not_odd_iff_even.mpr hn
        simp [fx, fy, evenBasisMask, oddBasisMask, hn, hn']
      · have hn' : ¬ Even n := Nat.not_even_iff_odd.mpr hn
        simp [fx, fy, evenBasisMask, oddBasisMask, hn, hn']
    have hfe : Function.Injective (fun k : ℕ ↦ 2 * k) := fun _ _ h ↦ by dsimp only at h; omega
    have hfo : Function.Injective (fun k : ℕ ↦ 2 * k + 1) := fun _ _ h ↦ by dsimp only at h; omega
    have hsuppx : ∀ n ∉ Set.range (fun k : ℕ ↦ 2 * k), fx n = 0 := fun n hn ↦ by
      have hne : ¬ Even n := fun hev ↦ by
        obtain ⟨k, rfl⟩ := hev
        exact hn ⟨k, two_mul k⟩
      simp [fx, evenBasisMask, hne]
    have hsuppy : ∀ n ∉ Set.range (fun k : ℕ ↦ 2 * k + 1), fy n = 0 := fun n hn ↦ by
      have hno : ¬ Odd n := fun hodd ↦ by
        obtain ⟨k, rfl⟩ := hodd
        exact hn ⟨k, rfl⟩
      simp [fy, oddBasisMask, hno]
    have hcompx : fx ∘ (fun k : ℕ ↦ 2 * k) = fun k : ℕ ↦ ‖⟪e (2 * k), z.fst⟫_𝕜‖ ^ 2 := by
      ext k
      have hev : Even (2 * k) := even_two_mul k
      simp [fx, evenBasisMask, hev]
    have hcompy : fy ∘ (fun k : ℕ ↦ 2 * k + 1) = fun k : ℕ ↦ ‖⟪e (2 * k + 1), z.snd⟫_𝕜‖ ^ 2 := by
      ext k
      have hodd : Odd (2 * k + 1) := odd_two_mul_add_one k
      simp [fy, oddBasisMask, hodd]
    obtain ⟨hsum_e, htsum_e⟩ := isParsevalKFrame_basisEvenShift e z.fst
    obtain ⟨hsum_o, htsum_o⟩ := isParsevalKFrame_basisOddShift e z.snd
    have hsum_fx : Summable fx := (hfe.summable_iff hsuppx).mp (hcompx.symm ▸ hsum_e)
    have hsum_fy : Summable fy := (hfo.summable_iff hsuppy).mp (hcompy.symm ▸ hsum_o)
    have hsuppx' : Function.support fx ⊆ Set.range (fun k : ℕ ↦ 2 * k) := fun n hn ↦
      by_contra fun hnr ↦ hn (hsuppx n hnr)
    have hsuppy' : Function.support fy ⊆ Set.range (fun k : ℕ ↦ 2 * k + 1) := fun n hn ↦
      by_contra fun hnr ↦ hn (hsuppy n hnr)
    have htsum_fx : (∑' n : ℕ, fx n) = ‖(basisEvenShift e).adjoint z.fst‖ ^ 2 := by
      rw [← Function.Injective.tsum_eq hfe hsuppx']
      exact (congrArg tsum hcompx).trans htsum_e.symm
    have htsum_fy : (∑' n : ℕ, fy n) = ‖(basisOddShift e).adjoint z.snd‖ ^ 2 := by
      rw [← Function.Injective.tsum_eq hfo hsuppy']
      exact (congrArg tsum hcompy).trans htsum_o.symm
    simp_rw [hpt]
    refine ⟨hsum_fx.add hsum_fy, ?_⟩
    rw [Summable.tsum_add hsum_fx hsum_fy, htsum_fx, htsum_fy,
      norm_adjoint_directSumOp_apply_sq]

private lemma not_isCoisometry_basisEvenShift (e : HilbertBasis ℕ 𝕜 H) :
    ¬ IsCoisometry (basisEvenShift e) := by
  intro hco
  have hnorm : ‖(basisEvenShift e).adjoint (e 1)‖ = 1 := by
    rw [hco (e 1), e.orthonormal.1 1]
  have hsq : ‖(basisEvenShift e).adjoint (e 1)‖ ^ 2 = 0 := by
    rw [norm_adjoint_basisEvenShift_sq]
    have h0 : ∀ n : ℕ, ‖⟪e (2 * n), e 1⟫_𝕜‖ ^ 2 = 0 := fun n ↦ by
      rw [e.orthonormal.2 (by omega), norm_zero]
      norm_num
    simp [h0]
  rw [hnorm] at hsq
  norm_num at hsq

private lemma not_isCoisometry_basisOddShift (e : HilbertBasis ℕ 𝕜 H) :
    ¬ IsCoisometry (basisOddShift e) := by
  intro hco
  have hnorm : ‖(basisOddShift e).adjoint (e 0)‖ = 1 := by
    rw [hco (e 0), e.orthonormal.1 0]
  have hsq : ‖(basisOddShift e).adjoint (e 0)‖ ^ 2 = 0 := by
    rw [norm_adjoint_basisOddShift_sq]
    have h0 : ∀ n : ℕ, ‖⟪e (2 * n + 1), e 0⟫_𝕜‖ ^ 2 = 0 := fun n ↦ by
      rw [e.orthonormal.2 (by omega), norm_zero]
      norm_num
    simp [h0]
  rw [hnorm] at hsq
  norm_num at hsq

/-- **Counterexample to Co-Isometry Necessity for $(K^* \oplus L^*)$-Orthonormal Bases on
`ℓ²(ℕ, ℂ)`**: taking `K = basisEvenShift e`, `L = basisOddShift e`, and the parity-masked
sequences `x = evenBasisMask e` and `y = oddBasisMask e` on `lp (fun _ : ℕ ↦ ℂ) 2` gives `K ≠ 0`,
`L ≠ 0`, a `(K ⊕ L)`-orthonormal basis `directSumSeq x y`, and a `(K^* ⊕ L^*)`-orthonormal basis
`directSumSeq (fun n ↦ K.adjoint (x n)) (fun n ↦ L.adjoint (y n))`, while neither `K` nor `L` is
a co-isometry. -/
theorem counterexample_prop2_26 :
    ∃ (K L : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)
      (x y : ℕ → lp (fun _ : ℕ ↦ ℂ) 2),
      K ≠ 0 ∧ L ≠ 0 ∧
        IsKOrthonormalBasis (directSumOp K L) (directSumSeq x y) ∧
        IsKOrthonormalBasis (directSumOp K.adjoint L.adjoint)
          (directSumSeq (fun n ↦ K.adjoint (x n)) (fun n ↦ L.adjoint (y n))) ∧
        ¬ IsCoisometry K ∧ ¬ IsCoisometry L := by
  let e := lpSingleHilbertBasis ℂ ℕ
  let K := basisEvenShift e
  let L := basisOddShift e
  let x := evenBasisMask e
  let y := oddBasisMask e
  have hxy : IsKOrthonormalBasis (directSumOp K L) (directSumSeq x y) :=
    isKOrthonormalBasis_evenOddMask e
  exact ⟨K, L, x, y, basisEvenShift_ne_zero e, basisOddShift_ne_zero e, hxy,
    hxy.directSumSeq_adjoint, not_isCoisometry_basisEvenShift e, not_isCoisometry_basisOddShift e⟩

/-- **Counterexample to Unconditional Parseval-Pair Decomposition on `ℓ²(ℕ, ℂ)`**: on the
parity-masked witness `K = basisEvenShift e`, `L = basisOddShift e`, `x = evenBasisMask e`,
`y = oddBasisMask e`, `directSumSeq x y` is a `(K ⊕ L)`-orthonormal basis and
`directSumSeq (fun n ↦ K.adjoint (x n)) (fun n ↦ L.adjoint (y n))` is a
`(K^* ⊕ L^*)`-orthonormal basis, yet neither `x` nor `y` is a Parseval frame and
`directSumSeq x y` is not an ordinary orthonormal basis sequence. -/
theorem counterexample_cor2_27 :
    ∃ (K L : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)
      (x y : ℕ → lp (fun _ : ℕ ↦ ℂ) 2),
      K ≠ 0 ∧ L ≠ 0 ∧
        IsKOrthonormalBasis (directSumOp K L) (directSumSeq x y) ∧
        IsKOrthonormalBasis (directSumOp K.adjoint L.adjoint)
          (directSumSeq (fun n ↦ K.adjoint (x n)) (fun n ↦ L.adjoint (y n))) ∧
        ¬ IsParsevalFrameSeq ℂ x ∧ ¬ IsParsevalFrameSeq ℂ y ∧
        ¬ IsOrthonormalBasisSeq ℂ (directSumSeq x y) := by
  let e := lpSingleHilbertBasis ℂ ℕ
  let K := basisEvenShift e
  let L := basisOddShift e
  let x := evenBasisMask e
  let y := oddBasisMask e
  have hxy : IsKOrthonormalBasis (directSumOp K L) (directSumSeq x y) :=
    isKOrthonormalBasis_evenOddMask e
  have hx_not : ¬ IsParsevalFrameSeq ℂ x := by
    intro hpf
    have h0 := (hpf (e 1)).2
    have hterm : ∀ n : ℕ, ‖⟪x n, e 1⟫_ℂ‖ ^ 2 = 0 := fun n ↦ by
      dsimp only [x, evenBasisMask]
      split_ifs with hn
      · have hne : n ≠ 1 := fun h ↦ Nat.not_even_one (h ▸ hn)
        rw [e.orthonormal.2 hne, norm_zero, zero_pow (by norm_num)]
      · rw [inner_zero_left, norm_zero, zero_pow (by norm_num)]
    simp_rw [hterm, tsum_zero] at h0
    have h1 : ‖e 1‖ ^ 2 = 1 := by rw [e.orthonormal.1 1, one_pow]
    linarith
  have hy_not : ¬ IsParsevalFrameSeq ℂ y := by
    intro hpf
    have h0 := (hpf (e 0)).2
    have hterm : ∀ n : ℕ, ‖⟪y n, e 0⟫_ℂ‖ ^ 2 = 0 := fun n ↦ by
      dsimp only [y, oddBasisMask]
      split_ifs with hn
      · have hne : n ≠ 0 := fun h ↦ Nat.not_odd_zero (h ▸ hn)
        rw [e.orthonormal.2 hne, norm_zero, zero_pow (by norm_num)]
      · rw [inner_zero_left, norm_zero, zero_pow (by norm_num)]
    simp_rw [hterm, tsum_zero] at h0
    have h1 : ‖e 0‖ ^ 2 = 1 := by rw [e.orthonormal.1 0, one_pow]
    linarith
  have honb_not : ¬ IsOrthonormalBasisSeq ℂ (directSumSeq x y) := fun honb ↦
    hx_not honb.2.of_directSumSeq.1
  exact ⟨K, L, x, y, basisEvenShift_ne_zero e, basisOddShift_ne_zero e, hxy,
    hxy.directSumSeq_adjoint, hx_not, hy_not, honb_not⟩

/-- **Sharp Co-Isometry Equivalence for $(K \oplus L)$-Orthonormal Bases**: for a
`(directSumOp K L)`-orthonormal basis `directSumSeq x y`, `K` and `L` are both co-isometries if
and only if `directSumSeq x y` is an ordinary orthonormal basis sequence for `WithLp 2 (H₁ × H₂)`.
-/
theorem IsKOrthonormalBasis.isCoisometry_and_iff_isOrthonormalBasisSeq_directSumSeq
    {K : H₁ →L[𝕜] H₁} {L : H₂ →L[𝕜] H₂} {x : ι → H₁} {y : ι → H₂}
    (hxy : IsKOrthonormalBasis (directSumOp K L) (directSumSeq x y)) :
    (IsCoisometry K ∧ IsCoisometry L) ↔ IsOrthonormalBasisSeq 𝕜 (directSumSeq x y) := by
  rw [← isCoisometry_directSumOp_iff, hxy.isCoisometry_iff_isOrthonormalBasisSeq]

/-- **Sharp Isometry Equivalence for $(K \oplus L)$-Orthonormal Bases**: for a
`(directSumOp K L)`-orthonormal basis `directSumSeq x y`, `K` and `L` are both operator
isometries if and only if `directSumSeq (fun i ↦ K.adjoint (x i)) (fun i ↦ L.adjoint (y i))` is an
ordinary orthonormal basis sequence for `WithLp 2 (H₁ × H₂)`. -/
theorem IsKOrthonormalBasis.isOperatorIsometry_and_iff_isOrthonormalBasisSeq_directSumSeq_adjoint
    {K : H₁ →L[𝕜] H₁} {L : H₂ →L[𝕜] H₂} {x : ι → H₁} {y : ι → H₂}
    (hxy : IsKOrthonormalBasis (directSumOp K L) (directSumSeq x y)) :
    (IsOperatorIsometry K ∧ IsOperatorIsometry L) ↔
      IsOrthonormalBasisSeq 𝕜
        (directSumSeq (fun i ↦ K.adjoint (x i)) (fun i ↦ L.adjoint (y i))) := by
  rw [← isOperatorIsometry_directSumOp_iff,
    hxy.isOperatorIsometry_iff_isOrthonormalBasisSeq_adjoint,
    adjoint_directSumOp, directSumOp_directSumSeq]

end AdjointStabilityAndSharpEquivalences

/-! ### Complete strongly disjoint Parseval pairs and $(K \oplus L)$-orthonormal bases -/

section StronglyDisjointParsevalPairs

variable {𝕜 H₁ H₂ ι : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂]

/-- A pair of indexed families `(x, y)` in `(H₁, H₂)` is a complete strongly disjoint pair of
Parseval frames if `x` is a Parseval frame for `H₁`, `y` is a Parseval frame for `H₂`, and
`directSumSeq x y` is an orthonormal basis sequence for `WithLp 2 (H₁ × H₂)`. -/
def IsCompleteStronglyDisjointParsevalPair (x : ι → H₁) (y : ι → H₂) : Prop :=
  IsParsevalFrameSeq 𝕜 x ∧ IsParsevalFrameSeq 𝕜 y ∧ IsOrthonormalBasisSeq 𝕜 (directSumSeq x y)

/-- Definitional equation for `IsCompleteStronglyDisjointParsevalPair`. -/
theorem isCompleteStronglyDisjointParsevalPair_def (x : ι → H₁) (y : ι → H₂) :
    IsCompleteStronglyDisjointParsevalPair (𝕜 := 𝕜) x y =
      (IsParsevalFrameSeq 𝕜 x ∧ IsParsevalFrameSeq 𝕜 y ∧
        IsOrthonormalBasisSeq 𝕜 (directSumSeq x y)) := rfl

/-- Characterization of `IsCompleteStronglyDisjointParsevalPair`. -/
@[simp, grind =] theorem isCompleteStronglyDisjointParsevalPair_iff {x : ι → H₁} {y : ι → H₂} :
    IsCompleteStronglyDisjointParsevalPair (𝕜 := 𝕜) x y ↔
      IsParsevalFrameSeq 𝕜 x ∧ IsParsevalFrameSeq 𝕜 y ∧
        IsOrthonormalBasisSeq 𝕜 (directSumSeq x y) := Iff.rfl

variable [CompleteSpace H₁] [CompleteSpace H₂]

omit [CompleteSpace H₁] [CompleteSpace H₂] in
/-- The analysis operators `θ₁ = analysisOp x` and `θ₂ = analysisOp y` of a complete strongly
disjoint pair of Parseval frames have mutually orthogonal ranges in `lp (fun _ : ι ↦ 𝕜) 2`. -/
theorem IsCompleteStronglyDisjointParsevalPair.inner_analysisOp_eq_zero
    {x : ι → H₁} {y : ι → H₂} (hpair : IsCompleteStronglyDisjointParsevalPair (𝕜 := 𝕜) x y)
    (u : H₁) (v : H₂) :
    ⟪analysisOp (𝕜 := 𝕜) x u, analysisOp (𝕜 := 𝕜) y v⟫_𝕜 = 0 := by
  obtain ⟨hx, hy, hxy⟩ := hpair
  have hre_zero : ∀ w : H₁, RCLike.re ⟪analysisOp (𝕜 := 𝕜) x w, analysisOp (𝕜 := 𝕜) y v⟫_𝕜 = 0 :=
    fun w ↦ by
      have hnorm :
          ‖analysisOp (𝕜 := 𝕜) x w + analysisOp (𝕜 := 𝕜) y v‖ ^ 2 =
            ‖analysisOp (𝕜 := 𝕜) x w‖ ^ 2 + ‖analysisOp (𝕜 := 𝕜) y v‖ ^ 2 := by
        rw [← analysisOp_directSumSeq_toLp hx.isFrameSeq.isBesselSeq hy.isFrameSeq.isBesselSeq w v,
          hxy.2.norm_analysisOp, hx.norm_analysisOp, hy.norm_analysisOp,
          WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd]
      have hexp :
          ‖analysisOp (𝕜 := 𝕜) x w + analysisOp (𝕜 := 𝕜) y v‖ ^ 2 =
            ‖analysisOp (𝕜 := 𝕜) x w‖ ^ 2 +
              2 * RCLike.re ⟪analysisOp (𝕜 := 𝕜) x w, analysisOp (𝕜 := 𝕜) y v⟫_𝕜 +
              ‖analysisOp (𝕜 := 𝕜) y v‖ ^ 2 :=
        norm_add_sq _ _
      linarith
  set c : 𝕜 := ⟪analysisOp (𝕜 := 𝕜) x u, analysisOp (𝕜 := 𝕜) y v⟫_𝕜
  have hc := hre_zero (c • u)
  rw [map_smul, inner_smul_left, RCLike.conj_mul, RCLike.re_ofReal_pow, sq_eq_zero_iff,
    norm_eq_zero] at hc
  exact hc

/-- For a complete strongly disjoint pair of Parseval frames `(x, y)`, the closed range of
`analysisOp x` equals the orthogonal complement of the range of `analysisOp y` in
`lp (fun _ : ι ↦ 𝕜) 2`. -/
theorem
    IsCompleteStronglyDisjointParsevalPair.topologicalClosure_range_analysisOp_left_eq_orthogonal
    {x : ι → H₁} {y : ι → H₂} (hpair : IsCompleteStronglyDisjointParsevalPair (𝕜 := 𝕜) x y) :
    (LinearMap.range
        (analysisOp (𝕜 := 𝕜) x : H₁ →ₗ[𝕜] lp (fun _ : ι ↦ 𝕜) 2)).topologicalClosure =
      (LinearMap.range
        (analysisOp (𝕜 := 𝕜) y : H₂ →ₗ[𝕜] lp (fun _ : ι ↦ 𝕜) 2))ᗮ := by
  let R₁ : Submodule 𝕜 (lp (fun _ : ι ↦ 𝕜) 2) :=
    LinearMap.range (analysisOp (𝕜 := 𝕜) x : H₁ →ₗ[𝕜] lp (fun _ : ι ↦ 𝕜) 2)
  let R₂ : Submodule 𝕜 (lp (fun _ : ι ↦ 𝕜) 2) :=
    LinearMap.range (analysisOp (𝕜 := 𝕜) y : H₂ →ₗ[𝕜] lp (fun _ : ι ↦ 𝕜) 2)
  have hle : R₁.topologicalClosure ≤ R₂ᗮ := by
    refine R₁.topologicalClosure_minimal ?_ R₂.isClosed_orthogonal
    rintro _ ⟨u, rfl⟩
    rw [Submodule.mem_orthogonal']
    rintro _ ⟨v, rfl⟩
    exact hpair.inner_analysisOp_eq_zero u v
  refine le_antisymm hle fun a ha ↦ ?_
  obtain ⟨hx, hy, hxy⟩ := hpair
  let z : WithLp 2 (H₁ × H₂) := synthesisOp (𝕜 := 𝕜) (directSumSeq x y) a
  have ha_eq : a = analysisOp (𝕜 := 𝕜) x z.fst + analysisOp (𝕜 := 𝕜) y z.snd := by
    have hcomp :=
      DFunLike.congr_fun (analysisOp_comp_synthesisOp_of_orthonormal hxy.1) a
    rw [comp_apply, id_apply,
      analysisOp_directSumSeq_apply hx.isFrameSeq.isBesselSeq hy.isFrameSeq.isBesselSeq] at hcomp
    exact hcomp.symm
  have hv_mem : analysisOp (𝕜 := 𝕜) y z.snd ∈ R₂ := ⟨z.snd, rfl⟩
  have hu_orth : analysisOp (𝕜 := 𝕜) x z.fst ∈ R₂ᗮ :=
    hle (R₁.le_topologicalClosure ⟨z.fst, rfl⟩)
  have hv_orth : analysisOp (𝕜 := 𝕜) y z.snd ∈ R₂ᗮ := by
    have hsub : a - analysisOp (𝕜 := 𝕜) x z.fst ∈ R₂ᗮ := R₂ᗮ.sub_mem ha hu_orth
    have heq : a - analysisOp (𝕜 := 𝕜) x z.fst = analysisOp (𝕜 := 𝕜) y z.snd :=
      sub_eq_of_eq_add' ha_eq
    rwa [heq] at hsub
  have hv_zero : analysisOp (𝕜 := 𝕜) y z.snd = 0 :=
    inner_self_eq_zero.mp ((Submodule.mem_orthogonal' R₂ _).mp hv_orth _ hv_mem)
  have ha_in_R₁ : a ∈ R₁ := ⟨z.fst, by
    change analysisOp (𝕜 := 𝕜) x z.fst = a
    rw [ha_eq, hv_zero, add_zero]⟩
  exact R₁.le_topologicalClosure ha_in_R₁

/-- Symmetric form of
`IsCompleteStronglyDisjointParsevalPair.topologicalClosure_range_analysisOp_left_eq_orthogonal`:
the closed range of `analysisOp y` equals the orthogonal complement of the range of
`analysisOp x`. -/
theorem
    IsCompleteStronglyDisjointParsevalPair.topologicalClosure_range_analysisOp_right_eq_orthogonal
    {x : ι → H₁} {y : ι → H₂} (hpair : IsCompleteStronglyDisjointParsevalPair (𝕜 := 𝕜) x y) :
    (LinearMap.range
        (analysisOp (𝕜 := 𝕜) y : H₂ →ₗ[𝕜] lp (fun _ : ι ↦ 𝕜) 2)).topologicalClosure =
      (LinearMap.range
        (analysisOp (𝕜 := 𝕜) x : H₁ →ₗ[𝕜] lp (fun _ : ι ↦ 𝕜) 2))ᗮ := by
  let R₁ : Submodule 𝕜 (lp (fun _ : ι ↦ 𝕜) 2) :=
    LinearMap.range (analysisOp (𝕜 := 𝕜) x : H₁ →ₗ[𝕜] lp (fun _ : ι ↦ 𝕜) 2)
  let R₂ : Submodule 𝕜 (lp (fun _ : ι ↦ 𝕜) 2) :=
    LinearMap.range (analysisOp (𝕜 := 𝕜) y : H₂ →ₗ[𝕜] lp (fun _ : ι ↦ 𝕜) 2)
  have hle : R₂.topologicalClosure ≤ R₁ᗮ := by
    refine R₂.topologicalClosure_minimal ?_ R₁.isClosed_orthogonal
    rintro _ ⟨v, rfl⟩
    rw [Submodule.mem_orthogonal']
    rintro _ ⟨u, rfl⟩
    exact inner_eq_zero_symm.mpr (hpair.inner_analysisOp_eq_zero u v)
  refine le_antisymm hle fun a ha ↦ ?_
  obtain ⟨hx, hy, hxy⟩ := hpair
  let z : WithLp 2 (H₁ × H₂) := synthesisOp (𝕜 := 𝕜) (directSumSeq x y) a
  have ha_eq : a = analysisOp (𝕜 := 𝕜) x z.fst + analysisOp (𝕜 := 𝕜) y z.snd := by
    have hcomp :=
      DFunLike.congr_fun (analysisOp_comp_synthesisOp_of_orthonormal hxy.1) a
    rw [comp_apply, id_apply,
      analysisOp_directSumSeq_apply hx.isFrameSeq.isBesselSeq hy.isFrameSeq.isBesselSeq] at hcomp
    exact hcomp.symm
  have hu_mem : analysisOp (𝕜 := 𝕜) x z.fst ∈ R₁ := ⟨z.fst, rfl⟩
  have hv_orth : analysisOp (𝕜 := 𝕜) y z.snd ∈ R₁ᗮ :=
    hle (R₂.le_topologicalClosure ⟨z.snd, rfl⟩)
  have hu_orth : analysisOp (𝕜 := 𝕜) x z.fst ∈ R₁ᗮ := by
    have hsub : a - analysisOp (𝕜 := 𝕜) y z.snd ∈ R₁ᗮ := R₁ᗮ.sub_mem ha hv_orth
    have heq : a - analysisOp (𝕜 := 𝕜) y z.snd = analysisOp (𝕜 := 𝕜) x z.fst :=
      sub_eq_of_eq_add ha_eq
    rwa [heq] at hsub
  have hu_zero : analysisOp (𝕜 := 𝕜) x z.fst = 0 :=
    inner_self_eq_zero.mp ((Submodule.mem_orthogonal' R₁ _).mp hu_orth _ hu_mem)
  have ha_in_R₂ : a ∈ R₂ := ⟨z.snd, by
    change analysisOp (𝕜 := 𝕜) y z.snd = a
    rw [ha_eq, hu_zero, zero_add]⟩
  exact R₂.le_topologicalClosure ha_in_R₂

/-- For any Parseval frame `x` on a complete Hilbert space `H₁`, the range of `analysisOp x` is
a closed subspace of `lp (fun _ : ι ↦ 𝕜) 2`. -/
theorem IsParsevalFrameSeq.isClosed_range_analysisOp {x : ι → H₁} (hx : IsParsevalFrameSeq 𝕜 x) :
    IsClosed (LinearMap.range (analysisOp (𝕜 := 𝕜) x : H₁ →ₗ[𝕜] lp (fun _ : ι ↦ 𝕜) 2) :
      Set (lp (fun _ : ι ↦ 𝕜) 2)) := by
  let f : H₁ →ₗᵢ[𝕜] lp (fun _ : ι ↦ 𝕜) 2 :=
    ⟨(analysisOp (𝕜 := 𝕜) x).toLinearMap, hx.norm_analysisOp⟩
  change IsClosed (Set.range f)
  exact f.isometry.antilipschitzWith.isClosed_range f.isometry.uniformContinuous

omit [CompleteSpace H₂] in
/-- For a complete strongly disjoint pair of Parseval frames `(x, y)`, `LinearMap.range
(analysisOp x)` is closed in `lp (fun _ : ι ↦ 𝕜) 2`. -/
theorem IsCompleteStronglyDisjointParsevalPair.isClosed_range_analysisOp_left
    {x : ι → H₁} {y : ι → H₂} (hpair : IsCompleteStronglyDisjointParsevalPair (𝕜 := 𝕜) x y) :
    IsClosed (LinearMap.range (analysisOp (𝕜 := 𝕜) x : H₁ →ₗ[𝕜] lp (fun _ : ι ↦ 𝕜) 2) :
      Set (lp (fun _ : ι ↦ 𝕜) 2)) :=
  hpair.1.isClosed_range_analysisOp

omit [CompleteSpace H₁] in
/-- For a complete strongly disjoint pair of Parseval frames `(x, y)`, `LinearMap.range
(analysisOp y)` is closed in `lp (fun _ : ι ↦ 𝕜) 2`. -/
theorem IsCompleteStronglyDisjointParsevalPair.isClosed_range_analysisOp_right
    {x : ι → H₁} {y : ι → H₂} (hpair : IsCompleteStronglyDisjointParsevalPair (𝕜 := 𝕜) x y) :
    IsClosed (LinearMap.range (analysisOp (𝕜 := 𝕜) y : H₂ →ₗ[𝕜] lp (fun _ : ι ↦ 𝕜) 2) :
      Set (lp (fun _ : ι ↦ 𝕜) 2)) :=
  hpair.2.1.isClosed_range_analysisOp

/-- Exact orthogonal-complement equality
`LinearMap.range (analysisOp x) = (LinearMap.range (analysisOp y))ᗮ` for a complete strongly
disjoint pair of Parseval frames. -/
theorem IsCompleteStronglyDisjointParsevalPair.range_analysisOp_left_eq_orthogonal
    {x : ι → H₁} {y : ι → H₂} (hpair : IsCompleteStronglyDisjointParsevalPair (𝕜 := 𝕜) x y) :
    LinearMap.range (analysisOp (𝕜 := 𝕜) x : H₁ →ₗ[𝕜] lp (fun _ : ι ↦ 𝕜) 2) =
      (LinearMap.range (analysisOp (𝕜 := 𝕜) y : H₂ →ₗ[𝕜] lp (fun _ : ι ↦ 𝕜) 2))ᗮ := by
  rw [← hpair.isClosed_range_analysisOp_left.submodule_topologicalClosure_eq,
    hpair.topologicalClosure_range_analysisOp_left_eq_orthogonal]

/-- Symmetric exact orthogonal-complement equality
`LinearMap.range (analysisOp y) = (LinearMap.range (analysisOp x))ᗮ` for a complete strongly
disjoint pair of Parseval frames. -/
theorem IsCompleteStronglyDisjointParsevalPair.range_analysisOp_right_eq_orthogonal
    {x : ι → H₁} {y : ι → H₂} (hpair : IsCompleteStronglyDisjointParsevalPair (𝕜 := 𝕜) x y) :
    LinearMap.range (analysisOp (𝕜 := 𝕜) y : H₂ →ₗ[𝕜] lp (fun _ : ι ↦ 𝕜) 2) =
      (LinearMap.range (analysisOp (𝕜 := 𝕜) x : H₁ →ₗ[𝕜] lp (fun _ : ι ↦ 𝕜) 2))ᗮ := by
  rw [← hpair.isClosed_range_analysisOp_right.submodule_topologicalClosure_eq,
    hpair.topologicalClosure_range_analysisOp_right_eq_orthogonal]

/-- **Complete Strongly Disjoint Parseval Pair from Co-Isometric $(K \oplus L)$-Orthonormal
Bases**: if `directSumSeq x y` is a `(directSumOp K L)`-orthonormal basis for
`WithLp 2 (H₁ × H₂)` and both `K` and `L` are co-isometries, then `(x, y)` is a complete
strongly disjoint pair of Parseval frames. -/
theorem IsKOrthonormalBasis.isCompleteStronglyDisjointParsevalPair
    {K : H₁ →L[𝕜] H₁} {L : H₂ →L[𝕜] H₂} {x : ι → H₁} {y : ι → H₂}
    (hxy : IsKOrthonormalBasis (directSumOp K L) (directSumSeq x y))
    (hco : IsCoisometry K ∧ IsCoisometry L) :
    IsCompleteStronglyDisjointParsevalPair (𝕜 := 𝕜) x y := by
  have honb : IsOrthonormalBasisSeq 𝕜 (directSumSeq x y) :=
    hxy.isCoisometry_and_iff_isOrthonormalBasisSeq_directSumSeq.mp hco
  obtain ⟨hx_pf, hy_pf⟩ := honb.2.of_directSumSeq
  exact ⟨hx_pf, hy_pf, honb⟩

/-- **Closed Range of First Analysis Operator**: if `directSumSeq x y` is a
`(directSumOp K L)`-orthonormal basis and `K, L` are co-isometries, then
`LinearMap.range (analysisOp x)` is closed in `lp (fun _ : ι ↦ 𝕜) 2`. -/
theorem IsKOrthonormalBasis.isClosed_range_analysisOp_left
    {K : H₁ →L[𝕜] H₁} {L : H₂ →L[𝕜] H₂} {x : ι → H₁} {y : ι → H₂}
    (hxy : IsKOrthonormalBasis (directSumOp K L) (directSumSeq x y))
    (hco : IsCoisometry K ∧ IsCoisometry L) :
    IsClosed (LinearMap.range (analysisOp (𝕜 := 𝕜) x : H₁ →ₗ[𝕜] lp (fun _ : ι ↦ 𝕜) 2) :
      Set (lp (fun _ : ι ↦ 𝕜) 2)) :=
  (hxy.isCompleteStronglyDisjointParsevalPair hco).isClosed_range_analysisOp_left

/-- **Closed Range of Second Analysis Operator**: if `directSumSeq x y` is a
`(directSumOp K L)`-orthonormal basis and `K, L` are co-isometries, then
`LinearMap.range (analysisOp y)` is closed in `lp (fun _ : ι ↦ 𝕜) 2`. -/
theorem IsKOrthonormalBasis.isClosed_range_analysisOp_right
    {K : H₁ →L[𝕜] H₁} {L : H₂ →L[𝕜] H₂} {x : ι → H₁} {y : ι → H₂}
    (hxy : IsKOrthonormalBasis (directSumOp K L) (directSumSeq x y))
    (hco : IsCoisometry K ∧ IsCoisometry L) :
    IsClosed (LinearMap.range (analysisOp (𝕜 := 𝕜) y : H₂ →ₗ[𝕜] lp (fun _ : ι ↦ 𝕜) 2) :
      Set (lp (fun _ : ι ↦ 𝕜) 2)) :=
  (hxy.isCompleteStronglyDisjointParsevalPair hco).isClosed_range_analysisOp_right

/-- **Closed-Range Orthogonal Complement**: if `directSumSeq x y` is a
`(directSumOp K L)`-orthonormal basis for `WithLp 2 (H₁ × H₂)` and both `K` and `L` are
co-isometries, then the closed range of `analysisOp x` equals `(LinearMap.range (analysisOp y))ᗮ`
in `lp (fun _ : ι ↦ 𝕜) 2`. -/
theorem IsKOrthonormalBasis.topologicalClosure_range_analysisOp_eq_orthogonal
    {K : H₁ →L[𝕜] H₁} {L : H₂ →L[𝕜] H₂} {x : ι → H₁} {y : ι → H₂}
    (hxy : IsKOrthonormalBasis (directSumOp K L) (directSumSeq x y))
    (hco : IsCoisometry K ∧ IsCoisometry L) :
    (LinearMap.range
        (analysisOp (𝕜 := 𝕜) x : H₁ →ₗ[𝕜] lp (fun _ : ι ↦ 𝕜) 2)).topologicalClosure =
      (LinearMap.range
        (analysisOp (𝕜 := 𝕜) y : H₂ →ₗ[𝕜] lp (fun _ : ι ↦ 𝕜) 2))ᗮ :=
  (hxy.isCompleteStronglyDisjointParsevalPair
    hco).topologicalClosure_range_analysisOp_left_eq_orthogonal

/-- **Exact Orthogonal Complement of Analysis Ranges**: if `directSumSeq x y` is a
`(directSumOp K L)`-orthonormal basis and `K, L` are co-isometries, then
`LinearMap.range (analysisOp x) = (LinearMap.range (analysisOp y))ᗮ` in
`lp (fun _ : ι ↦ 𝕜) 2`. -/
theorem IsKOrthonormalBasis.range_analysisOp_eq_orthogonal
    {K : H₁ →L[𝕜] H₁} {L : H₂ →L[𝕜] H₂} {x : ι → H₁} {y : ι → H₂}
    (hxy : IsKOrthonormalBasis (directSumOp K L) (directSumSeq x y))
    (hco : IsCoisometry K ∧ IsCoisometry L) :
    LinearMap.range (analysisOp (𝕜 := 𝕜) x : H₁ →ₗ[𝕜] lp (fun _ : ι ↦ 𝕜) 2) =
      (LinearMap.range (analysisOp (𝕜 := 𝕜) y : H₂ →ₗ[𝕜] lp (fun _ : ι ↦ 𝕜) 2))ᗮ :=
  (hxy.isCompleteStronglyDisjointParsevalPair hco).range_analysisOp_left_eq_orthogonal

private lemma summable_and_tsum_even_odd_pairs {f : ℕ → ℝ} (hf_nonneg : ∀ n : ℕ, 0 ≤ f n)
    (hpair : Summable (fun k : ℕ ↦ f (2 * k) + f (2 * k + 1))) :
    Summable f ∧ (∑' n : ℕ, f n) = ∑' k : ℕ, (f (2 * k) + f (2 * k + 1)) := by
  have heven : Summable (fun k : ℕ ↦ f (2 * k)) :=
    Summable.of_nonneg_of_le (fun k ↦ hf_nonneg (2 * k))
      (fun k ↦ le_add_of_nonneg_right (hf_nonneg (2 * k + 1))) hpair
  have hodd : Summable (fun k : ℕ ↦ f (2 * k + 1)) :=
    Summable.of_nonneg_of_le (fun k ↦ hf_nonneg (2 * k + 1))
      (fun k ↦ le_add_of_nonneg_left (hf_nonneg (2 * k))) hpair
  have hsum : Summable f := heven.even_add_odd hodd
  have htsum : (∑' n : ℕ, f n) = ∑' k : ℕ, (f (2 * k) + f (2 * k + 1)) := by
    rw [← tsum_even_add_odd heven hodd, Summable.tsum_add heven hodd]
  exact ⟨hsum, htsum⟩

/-- **Concrete Non-Vacuity Witness for Co-Isometric $(K \oplus L)$-Orthonormal Bases on
`ℓ²(ℕ, ℂ)`**: pairing `x n = (1 / √2) • e (n / 2)` and
`y n = ((if Even n then 1 else -1) / √2) • e (n / 2)` with co-isometries `K = L = .id` yields a
genuine `(K ⊕ L)`-orthonormal basis `directSumSeq x y` whose components `(x, y)` form a complete
strongly disjoint pair of Parseval frames with closed ranges and
`LinearMap.range (analysisOp x) = (LinearMap.range (analysisOp y))ᗮ`. -/
theorem example_cor2_27_lp :
    ∃ (K L : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)
      (x y : ℕ → lp (fun _ : ℕ ↦ ℂ) 2),
      K ≠ 0 ∧ L ≠ 0 ∧ IsCoisometry K ∧ IsCoisometry L ∧
        IsKOrthonormalBasis (directSumOp K L) (directSumSeq x y) ∧
        IsCompleteStronglyDisjointParsevalPair (𝕜 := ℂ) x y ∧
        IsClosed (LinearMap.range (analysisOp (𝕜 := ℂ) x :
            lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) :
          Set (lp (fun _ : ℕ ↦ ℂ) 2)) ∧
        IsClosed (LinearMap.range (analysisOp (𝕜 := ℂ) y :
            lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) :
          Set (lp (fun _ : ℕ ↦ ℂ) 2)) ∧
        LinearMap.range
            (analysisOp (𝕜 := ℂ) x :
              lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) =
          (LinearMap.range
            (analysisOp (𝕜 := ℂ) y :
              lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2))ᗮ := by
  let H := lp (fun _ : ℕ ↦ ℂ) 2
  let e : HilbertBasis ℕ ℂ H := lpSingleHilbertBasis ℂ ℕ
  let K : H →L[ℂ] H := .id ℂ H
  let L : H →L[ℂ] H := .id ℂ H
  let c : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
  let x : ℕ → H := fun n ↦ c • e (n / 2)
  let y : ℕ → H := fun n ↦ (if Even n then c else -c) • e (n / 2)
  have hc_norm_sq : ‖c‖ ^ 2 = (1 / 2 : ℝ) := by
    dsimp only [c]
    rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg 2)),
      inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hstar_c : starRingEnd ℂ c = c := Complex.conj_ofReal _
  have hstar_mul : star c * c = ((1 / 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, hc_norm_sq]
  have hK_ne : K ≠ 0 := by
    intro h0
    have he0 : e 0 = 0 := by simpa [K, H] using DFunLike.congr_fun h0 (e 0)
    have hn : ‖e 0‖ = 1 := e.orthonormal.1 0
    rw [he0, norm_zero] at hn
    exact zero_ne_one hn
  have hK_co : IsCoisometry K := fun u ↦ by simp [K, adjoint_id]
  have horth : Orthonormal ℂ (directSumSeq x y) := by
    refine ⟨fun n ↦ ?_, fun n m hnm ↦ ?_⟩
    · refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
      rw [directSumSeq_apply, WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd]
      have hxn : ‖x n‖ ^ 2 = 1 / 2 := by
        simp only [x, norm_smul, hc_norm_sq, e.orthonormal.1 (n / 2), mul_one]
      have hyn : ‖y n‖ ^ 2 = 1 / 2 := by
        dsimp only [y]
        split_ifs <;>
          simp [norm_smul, norm_neg, hc_norm_sq, e.orthonormal.1 (n / 2)]
      linarith
    · dsimp only
      rw [directSumSeq_apply, directSumSeq_apply, WithLp.prod_inner_apply]
      change ⟪x n, x m⟫_ℂ + ⟪y n, y m⟫_ℂ = 0
      by_cases hdiv : n / 2 = m / 2
      · have hpar : Even n ↔ ¬ Even m := by
          rw [Nat.even_iff, Nat.even_iff]
          omega
        have hcc : ⟪c • e (m / 2), c • e (m / 2)⟫_ℂ = ((1 / 2 : ℝ) : ℂ) := by
          rw [inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K,
            e.orthonormal.1 (m / 2)]
          simpa [Complex.star_def] using hstar_mul
        have hx_in : ⟪x n, x m⟫_ℂ = ((1 / 2 : ℝ) : ℂ) := by
          dsimp only [x]
          rw [hdiv]
          exact hcc
        have hy_in : ⟪y n, y m⟫_ℂ = -((1 / 2 : ℝ) : ℂ) := by
          dsimp only [y]
          rw [hdiv]
          split_ifs with hn hm hm
          · exact False.elim ((hpar.mp hn) hm)
          · rw [neg_smul, inner_neg_right, hcc]
          · rw [neg_smul, inner_neg_left, hcc]
          · exact False.elim (hn (hpar.mpr hm))
        rw [hx_in, hy_in, add_neg_cancel]
      · have horth_e : ⟪e (n / 2), e (m / 2)⟫_ℂ = 0 := e.orthonormal.2 hdiv
        dsimp only [x, y]
        split_ifs <;>
          simp [inner_smul_left, inner_smul_right, horth_e]
  have hpf : IsParsevalKFrame (directSumOp K L) (directSumSeq x y) := by
    intro z
    let f : ℕ → ℝ := fun n ↦ ‖⟪directSumSeq x y n, z⟫_ℂ‖ ^ 2
    have hpair : ∀ k : ℕ,
        f (2 * k) + f (2 * k + 1) = ‖⟪e k, z.fst⟫_ℂ‖ ^ 2 + ‖⟪e k, z.snd⟫_ℂ‖ ^ 2 := fun k ↦ by
      have hev : Even (2 * k) := even_two_mul k
      have hnev : ¬ Even (2 * k + 1) := Nat.not_even_iff_odd.mpr (odd_two_mul_add_one k)
      have hdiv1 : (2 * k) / 2 = k := by omega
      have hdiv2 : (2 * k + 1) / 2 = k := by omega
      have hf1 : f (2 * k) =
          (1 / 2 : ℝ) * ‖⟪e k, z.fst⟫_ℂ + ⟪e k, z.snd⟫_ℂ‖ ^ 2 := by
        simp only [f, directSumSeq_apply, WithLp.prod_inner_apply, x, y, hev, ↓reduceIte, hdiv1,
          inner_smul_left, hstar_c, ← mul_add, norm_mul, mul_pow, hc_norm_sq]
        rfl
      have hf2 : f (2 * k + 1) =
          (1 / 2 : ℝ) * ‖⟪e k, z.fst⟫_ℂ - ⟪e k, z.snd⟫_ℂ‖ ^ 2 := by
        simp only [f, directSumSeq_apply, WithLp.prod_inner_apply, x, y, hnev, ↓reduceIte, hdiv2,
          inner_smul_left, map_neg, hstar_c, neg_mul, ← sub_eq_add_neg, ← mul_sub, norm_mul,
          mul_pow, hc_norm_sq]
        rfl
      set a : ℂ := ⟪e k, z.fst⟫_ℂ
      set b : ℂ := ⟪e k, z.snd⟫_ℂ
      have hpar_law : ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 = 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
        have h1 : ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + 2 * RCLike.re ⟪a, b⟫_ℂ + ‖b‖ ^ 2 := norm_add_sq a b
        have h2 : ‖a - b‖ ^ 2 = ‖a‖ ^ 2 - 2 * RCLike.re ⟪a, b⟫_ℂ + ‖b‖ ^ 2 := norm_sub_sq a b
        linarith
      rw [hf1, hf2]
      linarith
    obtain ⟨hsum1, htsum1⟩ := isParsevalFrameSeq_hilbertBasis e z.fst
    obtain ⟨hsum2, htsum2⟩ := isParsevalFrameSeq_hilbertBasis e z.snd
    have hpair_sum : Summable (fun k : ℕ ↦ f (2 * k) + f (2 * k + 1)) := by
      simp_rw [hpair]
      exact hsum1.add hsum2
    obtain ⟨hf_sum, hf_tsum⟩ :=
      summable_and_tsum_even_odd_pairs (f := f) (fun _ ↦ sq_nonneg _) hpair_sum
    refine ⟨hf_sum, ?_⟩
    rw [hf_tsum]
    simp_rw [hpair]
    rw [Summable.tsum_add hsum1 hsum2, htsum1, htsum2,
      norm_adjoint_directSumOp_apply_sq]
    simp [K, L, adjoint_id]
  have hxy : IsKOrthonormalBasis (directSumOp K L) (directSumSeq x y) := ⟨horth, hpf⟩
  exact ⟨K, L, x, y, hK_ne, hK_ne, hK_co, hK_co, hxy,
    hxy.isCompleteStronglyDisjointParsevalPair ⟨hK_co, hK_co⟩,
    hxy.isClosed_range_analysisOp_left ⟨hK_co, hK_co⟩,
    hxy.isClosed_range_analysisOp_right ⟨hK_co, hK_co⟩,
    hxy.range_analysisOp_eq_orthogonal ⟨hK_co, hK_co⟩⟩

end StronglyDisjointParsevalPairs

end Papers.arxiv_2407_00857
