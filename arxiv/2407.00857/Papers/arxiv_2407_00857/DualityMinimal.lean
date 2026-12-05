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
# $K$-Duality, $L$-Duality, $K \oplus L$-Duality, and $K \oplus L$-Minimal Frames

This module formalizes Sections 2.2 and 2.3 of the paper: componentwise projections of
$(K \oplus L)$-dual frames, the cross-vanishing equivalence $T_2 \theta_1 = 0$ and
$T_1 \theta_2 = 0$ characterizing when a direct sum of a $K$-dual frame and an $L$-dual frame is
a $(K \oplus L)$-dual frame (along with an $\ell^2(\mathbb{N}, \mathbb{C})$ counterexample to the
unconditional converse), the kernel-intersection criterion $N(T_1) \cap N(T_2) = \{0\}$ for
$M$-minimal frames on $H_1 \oplus H_2$, the closed-span orthogonal complement characterization
$\overline{A} = B^\perp \iff A \perp B \wedge A^\perp \cap B^\perp = \{0\}$ (with a counterexample
showing why closed linear span rather than point-set closure is essential), the orthogonal-range
sufficiency criterion $\overline{R(\theta_1)} = R(\theta_2)^\perp$ for $(K \oplus L)$-minimal
frames, and the even/odd masked basis construction on $H_1 \oplus H_2$ and
$\ell^2(\mathbb{N}, \mathbb{C})$, proved under standard Lean axioms.

## Main declarations

* $(K \oplus L)$-duality (Section 2.2): `IsKDualFrame.of_directSumSeq_left`,
  `IsKDualFrame.of_directSumSeq_right`, `IsKDualFrame.of_directSumSeq`,
  `isKFrame_and_isKDualFrame_directSumSeq_iff`, `example_not_isKDualFrame_directSumSeq_lp`.
* $M$-minimal and $(K \oplus L)$-minimal frames (Section 2.3):
  `ker_synthesisOp_directSumSeq_eq_inf`, `isKMinimalFrame_directSumSeq_iff_ker_inf_eq_bot`,
  `isKMinimalFrame_directSumSeq_iff_forall_eq_zero`, `topologicalClosure_eq_orthogonal_iff`,
  `topologicalClosure_span_eq_orthogonal_iff`, `counterexample_pointwise_closure_ne_orthogonal_lp`,
  `isKMinimalFrame_directSumSeq_of_topologicalClosure_range_eq_orthogonal`.
* Even/odd masked frame example (Section 2.3): `evenMaskSeq`, `oddMaskSeq`,
  `isParsevalKFrame_evenMaskSeq`, `isParsevalKFrame_oddMaskSeq`,
  `analysisOp_evenMaskSeq_apply_basis`, `analysisOp_oddMaskSeq_apply_basis`,
  `topologicalClosure_range_analysisOp_evenMaskSeq_eq_orthogonal`,
  `isKMinimalFrame_directSumSeq_evenMaskSeq_oddMaskSeq`,
  `example_isKMinimalFrame_directSumSeq_lp`.

## Source correspondence

From Sections 2.2 and 2.3 of `main.tex` (`arXiv:2407.00857v1`):

* Proposition 2.16 (, lines 428–450): `IsKDualFrame.of_directSumSeq_left`,
  `IsKDualFrame.of_directSumSeq_right`, `IsKDualFrame.of_directSumSeq`.
* Proposition 2.17 (lines 454–490): `isKFrame_and_isKDualFrame_directSumSeq_iff`,
  `example_not_isKDualFrame_directSumSeq_lp`.
* Proposition 2.18 (, lines 501–511): `ker_synthesisOp_directSumSeq_eq_inf`,
  `isKMinimalFrame_directSumSeq_iff_ker_inf_eq_bot`,
  `isKMinimalFrame_directSumSeq_iff_forall_eq_zero`.
* Lemma 2.19 (, lines 515–539): `topologicalClosure_eq_orthogonal_iff`,
  `topologicalClosure_span_eq_orthogonal_iff`, `counterexample_pointwise_closure_ne_orthogonal_lp`.
* Proposition 2.20 (, lines 540–548):
  `isKMinimalFrame_directSumSeq_of_topologicalClosure_range_eq_orthogonal`.
* Example 2.21 (, lines 550–593): `evenMaskSeq`, `oddMaskSeq`,
  `isParsevalKFrame_evenMaskSeq`, `isParsevalKFrame_oddMaskSeq`,
  `analysisOp_evenMaskSeq_apply_basis`, `analysisOp_oddMaskSeq_apply_basis`,
  `topologicalClosure_range_analysisOp_evenMaskSeq_eq_orthogonal`,
  `isKMinimalFrame_directSumSeq_evenMaskSeq_oddMaskSeq`,
  `example_isKMinimalFrame_directSumSeq_lp`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set Topology ContinuousLinearMap
open scoped ComplexOrder ENNReal InnerProduct InnerProductSpace NNReal ComplexConjugate lp

namespace Papers.arxiv_2407_00857

/-! ### Section 2.2: $K$-duality, $L$-duality, and $K \oplus L$-duality -/

section KPlusLDuality

variable {𝕜 H₁ H₂ ι : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂]

/-- **First-Component Projection of $(K \oplus L)$-Dual Frames**: if `directSumSeq a b` is a
`(directSumOp K L)`-dual frame to `directSumSeq x y`, then `a` is a `K`-dual frame to `x`
(generalizing Proposition 2.16 by not needing `directSumSeq x y` to be a `(K ⊕ L)`-frame). -/
theorem IsKDualFrame.of_directSumSeq_left {K : H₁ →L[𝕜] H₁} {L : H₂ →L[𝕜] H₂}
    {x a : ι → H₁} {y b : ι → H₂}
    (hab : IsKDualFrame (directSumOp K L) (directSumSeq x y) (directSumSeq a b)) :
    IsKDualFrame K x a := by
  refine isKDualFrame_iff.mpr
    ⟨(isBesselSeq_directSumSeq_iff.mp hab.isBesselSeq).1, fun u ↦ ?_⟩
  have hsum := (WithLp.fstL 2 𝕜 H₁ H₂).hasSum (hab.hasSum (WithLp.toLp 2 (u, (0 : H₂))))
  have hterm : ∀ i : ι,
      WithLp.fstL 2 𝕜 H₁ H₂
        (⟪directSumSeq a b i, WithLp.toLp 2 (u, (0 : H₂))⟫_𝕜 • directSumSeq x y i) =
      ⟪a i, u⟫_𝕜 • x i := fun i ↦ by
    simp [directSumSeq_apply, WithLp.prod_inner_apply]
  have hlim : WithLp.fstL 2 𝕜 H₁ H₂ (directSumOp K L (WithLp.toLp 2 (u, (0 : H₂)))) = K u := by
    simp
  simpa only [hterm, hlim] using hsum

/-- **Second-Component Projection of $(K \oplus L)$-Dual Frames**: if `directSumSeq a b` is a
`(directSumOp K L)`-dual frame to `directSumSeq x y`, then `b` is an `L`-dual frame to `y`
(generalizing Proposition 2.16 by not needing `directSumSeq x y` to be a `(K ⊕ L)`-frame). -/
theorem IsKDualFrame.of_directSumSeq_right {K : H₁ →L[𝕜] H₁} {L : H₂ →L[𝕜] H₂}
    {x a : ι → H₁} {y b : ι → H₂}
    (hab : IsKDualFrame (directSumOp K L) (directSumSeq x y) (directSumSeq a b)) :
    IsKDualFrame L y b := by
  refine isKDualFrame_iff.mpr
    ⟨(isBesselSeq_directSumSeq_iff.mp hab.isBesselSeq).2, fun v ↦ ?_⟩
  have hsum := (WithLp.sndL 2 𝕜 H₁ H₂).hasSum (hab.hasSum (WithLp.toLp 2 ((0 : H₁), v)))
  have hterm : ∀ i : ι,
      WithLp.sndL 2 𝕜 H₁ H₂
        (⟪directSumSeq a b i, WithLp.toLp 2 ((0 : H₁), v)⟫_𝕜 • directSumSeq x y i) =
      ⟪b i, v⟫_𝕜 • y i := fun i ↦ by
    simp [directSumSeq_apply, WithLp.prod_inner_apply]
  have hlim : WithLp.sndL 2 𝕜 H₁ H₂ (directSumOp K L (WithLp.toLp 2 ((0 : H₁), v))) = L v := by
    simp
  simpa only [hterm, hlim] using hsum

/-- **Componentwise Projection of $(K \oplus L)$-Dual Frames**: if `directSumSeq a b` is a
`(directSumOp K L)`-dual frame to `directSumSeq x y`, then `a` is a `K`-dual frame to `x` and
`b` is an `L`-dual frame to `y` (generalizing Proposition 2.16). -/
theorem IsKDualFrame.of_directSumSeq {K : H₁ →L[𝕜] H₁} {L : H₂ →L[𝕜] H₂}
    {x a : ι → H₁} {y b : ι → H₂}
    (hab : IsKDualFrame (directSumOp K L) (directSumSeq x y) (directSumSeq a b)) :
    IsKDualFrame K x a ∧ IsKDualFrame L y b :=
  ⟨hab.of_directSumSeq_left, hab.of_directSumSeq_right⟩

variable [CompleteSpace H₁] [CompleteSpace H₂]

/-- **Necessary and Sufficient Condition for Direct-Sum $(K \oplus L)$-Dual Frames**: for a
`K`-frame `x` with `K`-dual frame `f` and an `L`-frame `y` with `L`-dual frame `g`,
`directSumSeq x y` is a `(directSumOp K L)`-frame with `(directSumOp K L)`-dual frame
`directSumSeq f g` if and only if `synthesisOp y ∘L analysisOp f = 0` and
`synthesisOp x ∘L analysisOp g = 0`. -/
theorem isKFrame_and_isKDualFrame_directSumSeq_iff
    {K : H₁ →L[𝕜] H₁} {L : H₂ →L[𝕜] H₂}
    {x f : ι → H₁} {y g : ι → H₂}
    (hx : IsKFrame K x) (hf : IsKDualFrame K x f)
    (hy : IsKFrame L y) (hg : IsKDualFrame L y g) :
    (IsKFrame (directSumOp K L) (directSumSeq x y) ∧
        IsKDualFrame (directSumOp K L) (directSumSeq x y) (directSumSeq f g)) ↔
      synthesisOp (𝕜 := 𝕜) y ∘L analysisOp (𝕜 := 𝕜) f = 0 ∧
        synthesisOp (𝕜 := 𝕜) x ∘L analysisOp (𝕜 := 𝕜) g = 0 := by
  have hx_b : IsBesselSeq 𝕜 x := hx.isBesselSeq
  have hy_b : IsBesselSeq 𝕜 y := hy.isBesselSeq
  have hf_b : IsBesselSeq 𝕜 f := hf.isBesselSeq
  have hg_b : IsBesselSeq 𝕜 g := hg.isBesselSeq
  have hxy_b : IsBesselSeq 𝕜 (directSumSeq x y) := isBesselSeq_directSumSeq_iff.mpr ⟨hx_b, hy_b⟩
  have hfg_b : IsBesselSeq 𝕜 (directSumSeq f g) := isBesselSeq_directSumSeq_iff.mpr ⟨hf_b, hg_b⟩
  obtain ⟨-, hxf⟩ := (isKDualFrame_iff_synthesisOp_comp_analysisOp hx_b K f).mp hf
  obtain ⟨-, hyg⟩ := (isKDualFrame_iff_synthesisOp_comp_analysisOp hy_b L g).mp hg
  have hcomp_eval : ∀ z : WithLp 2 (H₁ × H₂),
      (synthesisOp (𝕜 := 𝕜) (directSumSeq x y) ∘L analysisOp (𝕜 := 𝕜) (directSumSeq f g)) z =
        WithLp.toLp 2
          (K z.fst + (synthesisOp (𝕜 := 𝕜) x ∘L analysisOp (𝕜 := 𝕜) g) z.snd,
            (synthesisOp (𝕜 := 𝕜) y ∘L analysisOp (𝕜 := 𝕜) f) z.fst + L z.snd) := fun z ↦ by
    rw [comp_apply, analysisOp_directSumSeq_apply hf_b hg_b z,
      synthesisOp_directSumSeq_apply hx_b hy_b, map_add, map_add]
    have h1 : synthesisOp (𝕜 := 𝕜) x (analysisOp (𝕜 := 𝕜) f z.fst) = K z.fst :=
      DFunLike.congr_fun hxf z.fst
    have h2 : synthesisOp (𝕜 := 𝕜) y (analysisOp (𝕜 := 𝕜) g z.snd) = L z.snd :=
      DFunLike.congr_fun hyg z.snd
    rw [h1, h2, comp_apply, comp_apply]
  refine ⟨fun ⟨_, hdual⟩ ↦ ?_, fun ⟨h21, h12⟩ ↦ ?_⟩
  · obtain ⟨_, hcomp⟩ :=
      (isKDualFrame_iff_synthesisOp_comp_analysisOp hxy_b (directSumOp K L)
        (directSumSeq f g)).mp hdual
    refine ⟨ContinuousLinearMap.ext fun u ↦ ?_, ContinuousLinearMap.ext fun v ↦ ?_⟩
    · have hz := DFunLike.congr_fun hcomp (WithLp.toLp 2 (u, (0 : H₂)))
      rw [hcomp_eval, directSumOp_toLp] at hz
      have hsnd := congrArg WithLp.snd hz
      simp only [WithLp.toLp_snd, map_zero, add_zero] at hsnd
      exact hsnd
    · have hz := DFunLike.congr_fun hcomp (WithLp.toLp 2 ((0 : H₁), v))
      rw [hcomp_eval, directSumOp_toLp] at hz
      have hfst := congrArg WithLp.fst hz
      simp only [WithLp.toLp_fst, map_zero, zero_add] at hfst
      exact hfst
  · have hcomp : synthesisOp (𝕜 := 𝕜) (directSumSeq x y) ∘L analysisOp (𝕜 := 𝕜) (directSumSeq f g) =
        directSumOp K L := by
      ext z
      rw [hcomp_eval z, h12, h21, zero_apply, zero_apply, add_zero, zero_add, directSumOp_apply]
    have hdual : IsKDualFrame (directSumOp K L) (directSumSeq x y) (directSumSeq f g) :=
      (isKDualFrame_iff_synthesisOp_comp_analysisOp hxy_b (directSumOp K L)
        (directSumSeq f g)).mpr ⟨hfg_b, hcomp⟩
    exact ⟨(isKFrame_iff_exists_isKDualFrame hxy_b (directSumOp K L)).mpr
      ⟨directSumSeq f g, hdual⟩, hdual⟩

/-- **Counterexample to the Unconditional Converse of Componentwise $(K \oplus L)$-Duality**: on
`H := lp (fun _ : ℕ ↦ ℂ) 2` with the standard orthonormal basis `e := lpSingleHilbertBasis ℂ ℕ`
and `K = L = .id ℂ H`, `e` is a `K`-frame self-dual to `e`, yet `directSumSeq e e` is not a
`(directSumOp K K)`-dual frame to `directSumSeq e e`. -/
theorem example_not_isKDualFrame_directSumSeq_lp :
    let H := lp (fun _ : ℕ ↦ ℂ) 2
    let e := lpSingleHilbertBasis ℂ ℕ
    let K : H →L[ℂ] H := .id ℂ H
    IsKFrame K e ∧ IsKDualFrame K e e ∧
      ¬ IsKDualFrame (directSumOp K K) (directSumSeq e e) (directSumSeq e e) := by
  intro H e K
  have honb : IsKOrthonormalBasis K e :=
    isKOrthonormalBasis_id_iff_isOrthonormalBasisSeq.mpr (HilbertBasis.isOrthonormalBasisSeq e)
  have hdual : IsKDualFrame K e e := by
    simpa only [K, adjoint_id, id_apply] using honb.isKDualFrame_adjoint
  have hKne : K ≠ 0 := by
    intro h0
    have he0 : e 0 = 0 := by simpa [K, H] using DFunLike.congr_fun h0 (e 0)
    have hnorm : ‖e 0‖ = 1 := e.orthonormal.1 0
    rw [he0, norm_zero] at hnorm
    exact zero_ne_one hnorm
  refine ⟨honb.isKFrame, hdual, fun hsum ↦ ?_⟩
  have hxy_b : IsBesselSeq ℂ (directSumSeq e e) :=
    isBesselSeq_directSumSeq_iff.mpr ⟨honb.isKFrame.isBesselSeq, honb.isKFrame.isBesselSeq⟩
  have hframe : IsKFrame (directSumOp K K) (directSumSeq e e) :=
    (isKFrame_iff_exists_isKDualFrame hxy_b (directSumOp K K)).mpr ⟨directSumSeq e e, hsum⟩
  exact not_isKFrame_directSumSeq_self_of_ne_zero hKne honb.isKFrame hframe

end KPlusLDuality

/-! ### Section 2.3: $K \oplus L$-minimal frames and closed-span orthogonal complements -/

section KPlusLMinimal

variable {𝕜 H H₁ H₂ ι : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂] [CompleteSpace H₂]

/-- Kernel decomposition `N(T) = N(T₁) ⊓ N(T₂)` for the synthesis operator of a direct-sum
Bessel sequence `directSumSeq x y`. -/
theorem ker_synthesisOp_directSumSeq_eq_inf {x : ι → H₁} {y : ι → H₂}
    (hx : IsBesselSeq 𝕜 x) (hy : IsBesselSeq 𝕜 y) :
    LinearMap.ker
        (synthesisOp (𝕜 := 𝕜) (directSumSeq x y) :
          lp (fun _ : ι ↦ 𝕜) 2 →ₗ[𝕜] WithLp 2 (H₁ × H₂)) =
      LinearMap.ker (synthesisOp (𝕜 := 𝕜) x : lp (fun _ : ι ↦ 𝕜) 2 →ₗ[𝕜] H₁) ⊓
        LinearMap.ker (synthesisOp (𝕜 := 𝕜) y : lp (fun _ : ι ↦ 𝕜) 2 →ₗ[𝕜] H₂) := by
  ext a
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, Submodule.mem_inf,
    synthesisOp_directSumSeq_apply hx hy a]
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
  · simpa using congrArg WithLp.fst h
  · simpa using congrArg WithLp.snd h
  · exact WithLp.ofLp_injective 2 <| Prod.ext h1 h2

/-- **Kernel-Intersection Characterization of $M$-Minimal Direct-Sum Frames**: if
`directSumSeq x y` is an `M`-frame for `WithLp 2 (H₁ × H₂)`, then `directSumSeq x y` is
`M`-minimal if and only if `N(T₁) ⊓ N(T₂) = ⊥`. -/
theorem isKMinimalFrame_directSumSeq_iff_ker_inf_eq_bot
    {M : WithLp 2 (H₁ × H₂) →L[𝕜] WithLp 2 (H₁ × H₂)} {x : ι → H₁} {y : ι → H₂}
    (hM : IsKFrame M (directSumSeq x y)) :
    IsKMinimalFrame M (directSumSeq x y) ↔
      LinearMap.ker (synthesisOp (𝕜 := 𝕜) x : lp (fun _ : ι ↦ 𝕜) 2 →ₗ[𝕜] H₁) ⊓
        LinearMap.ker (synthesisOp (𝕜 := 𝕜) y : lp (fun _ : ι ↦ 𝕜) 2 →ₗ[𝕜] H₂) = ⊥ := by
  obtain ⟨hx, hy⟩ := isBesselSeq_directSumSeq_iff.mp hM.isBesselSeq
  rw [isKMinimalFrame_iff_ker_eq_bot, ker_synthesisOp_directSumSeq_eq_inf hx hy,
    and_iff_right hM]

/-- Elementwise form of `isKMinimalFrame_directSumSeq_iff_ker_inf_eq_bot`: an `M`-frame
`directSumSeq x y` is `M`-minimal if and only if `synthesisOp x a = 0` and `synthesisOp y a = 0`
jointly force `a = 0`. -/
theorem isKMinimalFrame_directSumSeq_iff_forall_eq_zero
    {M : WithLp 2 (H₁ × H₂) →L[𝕜] WithLp 2 (H₁ × H₂)} {x : ι → H₁} {y : ι → H₂}
    (hM : IsKFrame M (directSumSeq x y)) :
    IsKMinimalFrame M (directSumSeq x y) ↔
      ∀ a : lp (fun _ : ι ↦ 𝕜) 2,
        synthesisOp (𝕜 := 𝕜) x a = 0 → synthesisOp (𝕜 := 𝕜) y a = 0 → a = 0 := by
  rw [isKMinimalFrame_directSumSeq_iff_ker_inf_eq_bot hM, Submodule.eq_bot_iff]
  simp only [Submodule.mem_inf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, and_imp]

/-- **Closed Submodule Orthogonal Complement Criterion**: for submodules `A, B` of a complete
inner product space `H`, `A.topologicalClosure = Bᗮ` if and only if `A` and `B` are mutually
orthogonal and `Aᗮ ⊓ Bᗮ = ⊥`. -/
theorem topologicalClosure_eq_orthogonal_iff (A B : Submodule 𝕜 H) :
    A.topologicalClosure = Bᗮ ↔
      (∀ a ∈ A, ∀ b ∈ B, ⟪a, b⟫_𝕜 = 0) ∧ Aᗮ ⊓ Bᗮ = ⊥ := by
  have horth_iff : (∀ a ∈ A, ∀ b ∈ B, ⟪a, b⟫_𝕜 = 0) ↔ A ≤ Bᗮ := by
    refine ⟨fun h a ha ↦ (Submodule.mem_orthogonal' B a).mpr fun b hb ↦ h a ha b hb, ?_⟩
    exact fun h a ha b hb ↦ (Submodule.mem_orthogonal' B a).mp (h ha) b hb
  rw [horth_iff]
  refine ⟨fun hcl ↦ ⟨A.le_topologicalClosure.trans hcl.le, ?_⟩, fun ⟨hAB, hinf⟩ ↦ ?_⟩
  · rw [← A.orthogonal_closure, hcl, inf_comm]
    exact Bᗮ.inf_orthogonal_eq_bot
  · refine le_antisymm (A.topologicalClosure_minimal hAB B.isClosed_orthogonal) fun x hxB ↦ ?_
    have : A.topologicalClosure.HasOrthogonalProjection := inferInstance
    obtain ⟨a, ha, c, hc, rfl⟩ :=
      Submodule.exists_add_mem_mem_orthogonal (K := A.topologicalClosure) x
    have haB : a ∈ Bᗮ := A.topologicalClosure_minimal hAB B.isClosed_orthogonal ha
    have hcB : c ∈ Bᗮ := by
      have hsub : (a + c) - a ∈ Bᗮ := Bᗮ.sub_mem hxB haB
      simpa using hsub
    have hcA : c ∈ Aᗮ := A.orthogonal_closure ▸ hc
    have hc0 : c ∈ (⊥ : Submodule 𝕜 H) := hinf ▸ (⟨hcA, hcB⟩ : c ∈ Aᗮ ⊓ Bᗮ)
    simpa [(Submodule.mem_bot 𝕜).mp hc0] using ha

/-- **Closed-Span Orthogonal Complement Criterion for Sets**: for arbitrary subsets `A, B` of a
complete inner product space `H`, `(Submodule.span 𝕜 A).topologicalClosure = (Submodule.span 𝕜 B)ᗮ`
if and only if every `a ∈ A` is orthogonal to every `b ∈ B` and
`(Submodule.span 𝕜 A)ᗮ ⊓ (Submodule.span 𝕜 B)ᗮ = ⊥`. -/
theorem topologicalClosure_span_eq_orthogonal_iff (A B : Set H) :
    (Submodule.span 𝕜 A).topologicalClosure = (Submodule.span 𝕜 B)ᗮ ↔
      (∀ a ∈ A, ∀ b ∈ B, ⟪a, b⟫_𝕜 = 0) ∧
        (Submodule.span 𝕜 A)ᗮ ⊓ (Submodule.span 𝕜 B)ᗮ = ⊥ := by
  rw [topologicalClosure_eq_orthogonal_iff]
  refine and_congr_left'
    ⟨fun h a ha b hb ↦ h a (Submodule.subset_span ha) b (Submodule.subset_span hb),
     fun h u hu v hv ↦ ?_⟩
  have h1 : ∀ a ∈ A, Submodule.span 𝕜 B ≤
      LinearMap.ker (innerSL 𝕜 a : H →ₗ[𝕜] 𝕜) := fun a ha ↦
    Submodule.span_le.mpr fun b hb ↦ h a ha b hb
  have h2 : Submodule.span 𝕜 A ≤ (Submodule.span 𝕜 B)ᗮ :=
    Submodule.span_le.mpr fun a ha ↦
      (Submodule.mem_orthogonal' (Submodule.span 𝕜 B) a).mpr fun y hy ↦ h1 a ha hy
  exact (Submodule.mem_orthogonal' (Submodule.span 𝕜 B) u).mp (h2 hu) v hv

/-- **Counterexample Showing Closed Span (Not Point-Set Closure) Is Essential**:
on `H := lp (fun _ : ℕ ↦ ℂ) 2`, taking `A := Set.range (lpSingleHilbertBasis ℂ ℕ)` and `B := {0}`
satisfies `∀ a ∈ A, ∀ b ∈ B, ⟪a, b⟫_ℂ = 0` and `(Submodule.span ℂ A)ᗮ ⊓ (Submodule.span ℂ B)ᗮ = ⊥`,
yet the literal topological closure `closure A` does not equal `((Submodule.span ℂ B)ᗮ : Set H)`
(since `0 ∉ closure A` while `(Submodule.span ℂ B)ᗮ = ⊤`). -/
theorem counterexample_pointwise_closure_ne_orthogonal_lp :
    let H := lp (fun _ : ℕ ↦ ℂ) 2
    let A : Set H := Set.range (lpSingleHilbertBasis ℂ ℕ)
    let B : Set H := {0}
    (∀ a ∈ A, ∀ b ∈ B, ⟪a, b⟫_ℂ = 0) ∧
      (Submodule.span ℂ A)ᗮ ⊓ (Submodule.span ℂ B)ᗮ = ⊥ ∧
      closure A ≠ ((Submodule.span ℂ B)ᗮ : Set H) := by
  intro H A B
  have horth : ∀ a ∈ A, ∀ b ∈ B, ⟪a, b⟫_ℂ = 0 := by
    rintro a _ b rfl
    exact inner_zero_right a
  have hspanA : (Submodule.span ℂ A).topologicalClosure = ⊤ :=
    (lpSingleHilbertBasis ℂ ℕ).dense_span
  have hinf : (Submodule.span ℂ A)ᗮ ⊓ (Submodule.span ℂ B)ᗮ = ⊥ := by
    rw [← (Submodule.span ℂ A).orthogonal_closure, hspanA]
    simp
  have hnot_mem : (0 : H) ∉ closure A := by
    rw [Metric.mem_closure_iff]
    push Not
    refine ⟨1 / 2, by norm_num, ?_⟩
    rintro _ ⟨n, rfl⟩
    rw [dist_zero_left, (lpSingleHilbertBasis ℂ ℕ).orthonormal.1 n]
    norm_num
  have hne : closure A ≠ ((Submodule.span ℂ B)ᗮ : Set H) := by
    intro heq
    have h0 : (0 : H) ∈ ((Submodule.span ℂ B)ᗮ : Set H) :=
      ((Submodule.span ℂ B)ᗮ).zero_mem
    exact hnot_mem (heq ▸ h0)
  exact ⟨horth, hinf, hne⟩

/-- **Sufficient Condition for $(K \oplus L)$-Minimal Frames**: if `x` is a `K`-frame for `H₁`,
`y` is an `L`-frame for `H₂`, and `(LinearMap.range (analysisOp x)).topologicalClosure =
(LinearMap.range (analysisOp y))ᗮ`, then `directSumSeq x y` is a `(directSumOp K L)`-minimal
frame for `WithLp 2 (H₁ × H₂)`. -/
theorem isKMinimalFrame_directSumSeq_of_topologicalClosure_range_eq_orthogonal
    {K : H₁ →L[𝕜] H₁} {L : H₂ →L[𝕜] H₂} {x : ι → H₁} {y : ι → H₂}
    (hx : IsKFrame K x) (hy : IsKFrame L y)
    (hcl : (LinearMap.range
        (analysisOp (𝕜 := 𝕜) x : H₁ →ₗ[𝕜] lp (fun _ : ι ↦ 𝕜) 2)).topologicalClosure =
      (LinearMap.range (analysisOp (𝕜 := 𝕜) y : H₂ →ₗ[𝕜] lp (fun _ : ι ↦ 𝕜) 2))ᗮ) :
    IsKMinimalFrame (directSumOp K L) (directSumSeq x y) := by
  obtain ⟨horth, hinf⟩ := (topologicalClosure_eq_orthogonal_iff _ _).mp hcl
  have hle : LinearMap.range (analysisOp (𝕜 := 𝕜) x : H₁ →ₗ[𝕜] lp (fun _ : ι ↦ 𝕜) 2) ≤
      (LinearMap.range (analysisOp (𝕜 := 𝕜) y : H₂ →ₗ[𝕜] lp (fun _ : ι ↦ 𝕜) 2))ᗮ :=
    fun a ha ↦ (Submodule.mem_orthogonal' _ a).mpr fun b hb ↦ horth a ha b hb
  have hxy : IsKFrame (directSumOp K L) (directSumSeq x y) :=
    IsKFrame.directSumSeq_of_range_orthogonal hx hy hle
  rw [isKMinimalFrame_directSumSeq_iff_ker_inf_eq_bot hxy,
    ker_synthesisOp_eq_orthogonal_range_analysisOp,
    ker_synthesisOp_eq_orthogonal_range_analysisOp]
  exact hinf

end KPlusLMinimal

/-! ### Section 2.3: Even/odd masked basis frames on $H_1 \oplus H_2$ -/

section EvenOddMaskedExample

variable {𝕜 H₁ H₂ : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H₁] [InnerProductSpace 𝕜 H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace 𝕜 H₂]

/-- Even-masked sequence along `e : HilbertBasis ℕ 𝕜 H₁`, equal to `e n` when `Even n` and `0`
otherwise. -/
@[expose] def evenMaskSeq (e : HilbertBasis ℕ 𝕜 H₁) (n : ℕ) : H₁ :=
  if Even n then e n else 0

/-- Definitional equation for `evenMaskSeq`. -/
theorem evenMaskSeq_def (e : HilbertBasis ℕ 𝕜 H₁) :
    evenMaskSeq e = fun n : ℕ ↦ if Even n then e n else 0 := rfl

/-- Evaluation of `evenMaskSeq e` at index `n`. -/
@[simp, grind =] theorem evenMaskSeq_apply (e : HilbertBasis ℕ 𝕜 H₁) (n : ℕ) :
    evenMaskSeq e n = if Even n then e n else 0 := rfl

/-- Odd-masked sequence along `f : HilbertBasis ℕ 𝕜 H₂`, equal to `f n` when `Odd n` and `0`
otherwise. -/
@[expose] def oddMaskSeq (f : HilbertBasis ℕ 𝕜 H₂) (n : ℕ) : H₂ :=
  if Odd n then f n else 0

/-- Definitional equation for `oddMaskSeq`. -/
theorem oddMaskSeq_def (f : HilbertBasis ℕ 𝕜 H₂) :
    oddMaskSeq f = fun n : ℕ ↦ if Odd n then f n else 0 := rfl

/-- Evaluation of `oddMaskSeq f` at index `n`. -/
@[simp, grind =] theorem oddMaskSeq_apply (f : HilbertBasis ℕ 𝕜 H₂) (n : ℕ) :
    oddMaskSeq f n = if Odd n then f n else 0 := rfl

variable [CompleteSpace H₁] [CompleteSpace H₂]

/-- `evenMaskSeq e` is a Parseval `(basisEvenShift e)`-frame for `H₁`. -/
theorem isParsevalKFrame_evenMaskSeq (e : HilbertBasis ℕ 𝕜 H₁) :
    IsParsevalKFrame (basisEvenShift e) (evenMaskSeq e) := by
  rw [isParsevalKFrame_iff]
  intro u
  let g : ℕ → ℕ := fun n ↦ 2 * n
  have hg_inj : Function.Injective g := fun _ _ h ↦ by dsimp only [g] at h; omega
  have hrange : Set.range g = {n : ℕ | Even n} := by
    ext n
    simp only [Set.mem_range, g, Set.mem_ofPred_eq, even_iff_exists_two_nsmul, smul_eq_mul, eq_comm]
  let φ : ℕ → ℝ := fun n ↦ ‖⟪evenMaskSeq e n, u⟫_𝕜‖ ^ 2
  have hsupp : ∀ n ∉ Set.range g, φ n = 0 := fun n hn ↦ by
    rw [hrange] at hn
    have hne : ¬ Even n := by simpa using hn
    simp [φ, evenMaskSeq_apply, hne]
  have hcomp : φ ∘ g = fun n : ℕ ↦ ‖⟪e (2 * n), u⟫_𝕜‖ ^ 2 := by
    ext n
    have heven : Even (2 * n) := even_two_mul n
    simp [φ, Function.comp_apply, g, evenMaskSeq_apply, heven]
  have heven_b := isBesselSeq_of_orthonormal (orthonormal_even_subseq e)
  have hφ_sum : Summable φ := (hg_inj.summable_iff hsupp).mp (hcomp ▸ heven_b.summable u)
  have hsupp' : Function.support φ ⊆ Set.range g := fun n hn ↦
    by_contra fun hnr ↦ hn (hsupp n hnr)
  have hφ_tsum : (∑' n : ℕ, φ n) = ‖(basisEvenShift e).adjoint u‖ ^ 2 := by
    rw [← Function.Injective.tsum_eq hg_inj hsupp']
    change tsum (φ ∘ g) = ‖(basisEvenShift e).adjoint u‖ ^ 2
    rw [hcomp, norm_adjoint_basisEvenShift_sq e u]
  exact ⟨hφ_sum, hφ_tsum.symm⟩

/-- `oddMaskSeq f` is a Parseval `(basisOddShift f)`-frame for `H₂`. -/
theorem isParsevalKFrame_oddMaskSeq (f : HilbertBasis ℕ 𝕜 H₂) :
    IsParsevalKFrame (basisOddShift f) (oddMaskSeq f) := by
  rw [isParsevalKFrame_iff]
  intro v
  let g : ℕ → ℕ := fun n ↦ 2 * n + 1
  have hg_inj : Function.Injective g := fun _ _ h ↦ by dsimp only [g] at h; omega
  have hrange : Set.range g = {n : ℕ | Odd n} := by
    ext n
    simp only [Set.mem_range, g, Set.mem_ofPred_eq, Odd, eq_comm]
  let φ : ℕ → ℝ := fun n ↦ ‖⟪oddMaskSeq f n, v⟫_𝕜‖ ^ 2
  have hsupp : ∀ n ∉ Set.range g, φ n = 0 := fun n hn ↦ by
    rw [hrange] at hn
    have hno : ¬ Odd n := by simpa using hn
    simp [φ, oddMaskSeq_apply, hno]
  have hcomp : φ ∘ g = fun n : ℕ ↦ ‖⟪f (2 * n + 1), v⟫_𝕜‖ ^ 2 := by
    ext n
    have hodd : Odd (2 * n + 1) := odd_two_mul_add_one n
    simp [φ, Function.comp_apply, g, oddMaskSeq_apply, hodd]
  have hodd_b := isBesselSeq_of_orthonormal (orthonormal_odd_subseq f)
  have hφ_sum : Summable φ := (hg_inj.summable_iff hsupp).mp (hcomp ▸ hodd_b.summable v)
  have hsupp' : Function.support φ ⊆ Set.range g := fun n hn ↦
    by_contra fun hnr ↦ hn (hsupp n hnr)
  have hφ_tsum : (∑' n : ℕ, φ n) = ‖(basisOddShift f).adjoint v‖ ^ 2 := by
    rw [← Function.Injective.tsum_eq hg_inj hsupp']
    change tsum (φ ∘ g) = ‖(basisOddShift f).adjoint v‖ ^ 2
    rw [hcomp, norm_adjoint_basisOddShift_sq f v]
  exact ⟨hφ_sum, hφ_tsum.symm⟩

/-- Action of `analysisOp (evenMaskSeq e)` on basis vectors `e n`. -/
theorem analysisOp_evenMaskSeq_apply_basis (e : HilbertBasis ℕ 𝕜 H₁) (n : ℕ) :
    analysisOp (𝕜 := 𝕜) (evenMaskSeq e) (e n) = if Even n then lp.single 2 n 1 else 0 := by
  have hb : IsBesselSeq 𝕜 (evenMaskSeq e) := (isParsevalKFrame_evenMaskSeq e).isKFrame.isBesselSeq
  ext m
  rw [analysisOp_apply hb, evenMaskSeq_apply]
  by_cases hn : Even n <;> by_cases hm : Even m <;> simp only [hn, hm, ↓reduceIte, inner_zero_left,
    lp.single_apply, Pi.single_apply, lp.coeFn_zero, Pi.zero_apply]
  · rw [orthonormal_iff_ite.mp e.orthonormal m n, eq_comm]
  · have hne : m ≠ n := fun h ↦ hm (h ▸ hn)
    simp [hne]
  · exact e.orthonormal.2 fun h ↦ hn (h ▸ hm)

/-- Action of `analysisOp (oddMaskSeq f)` on basis vectors `f n`. -/
theorem analysisOp_oddMaskSeq_apply_basis (f : HilbertBasis ℕ 𝕜 H₂) (n : ℕ) :
    analysisOp (𝕜 := 𝕜) (oddMaskSeq f) (f n) = if Odd n then lp.single 2 n 1 else 0 := by
  have hb : IsBesselSeq 𝕜 (oddMaskSeq f) := (isParsevalKFrame_oddMaskSeq f).isKFrame.isBesselSeq
  ext m
  rw [analysisOp_apply hb, oddMaskSeq_apply]
  by_cases hn : Odd n <;> by_cases hm : Odd m <;> simp only [hn, hm, ↓reduceIte, inner_zero_left,
    lp.single_apply, Pi.single_apply, lp.coeFn_zero, Pi.zero_apply]
  · rw [orthonormal_iff_ite.mp f.orthonormal m n, eq_comm]
  · have hne : m ≠ n := fun h ↦ hm (h ▸ hn)
    simp [hne]
  · exact f.orthonormal.2 fun h ↦ hn (h ▸ hm)

/-- Exact orthogonal-complement identity
`(LinearMap.range (analysisOp (evenMaskSeq e))).topologicalClosure =
(LinearMap.range (analysisOp (oddMaskSeq f)))ᗮ` in `lp (fun _ : ℕ ↦ 𝕜) 2`. -/
theorem topologicalClosure_range_analysisOp_evenMaskSeq_eq_orthogonal
    (e : HilbertBasis ℕ 𝕜 H₁) (f : HilbertBasis ℕ 𝕜 H₂) :
    (LinearMap.range
        (analysisOp (𝕜 := 𝕜) (evenMaskSeq e) : H₁ →ₗ[𝕜] lp (fun _ : ℕ ↦ 𝕜) 2)).topologicalClosure =
      (LinearMap.range
        (analysisOp (𝕜 := 𝕜) (oddMaskSeq f) : H₂ →ₗ[𝕜] lp (fun _ : ℕ ↦ 𝕜) 2))ᗮ := by
  have he_b : IsBesselSeq 𝕜 (evenMaskSeq e) := (isParsevalKFrame_evenMaskSeq e).isKFrame.isBesselSeq
  have hf_b : IsBesselSeq 𝕜 (oddMaskSeq f) := (isParsevalKFrame_oddMaskSeq f).isKFrame.isBesselSeq
  rw [topologicalClosure_eq_orthogonal_iff]
  refine ⟨?_, ?_⟩
  · rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩
    change ⟪analysisOp (𝕜 := 𝕜) (evenMaskSeq e) u,
      analysisOp (𝕜 := 𝕜) (oddMaskSeq f) v⟫_𝕜 = 0
    rw [lp.inner_eq_tsum]
    have hterm : ∀ n : ℕ,
        ⟪(analysisOp (𝕜 := 𝕜) (evenMaskSeq e) u : ℕ → 𝕜) n,
          (analysisOp (𝕜 := 𝕜) (oddMaskSeq f) v : ℕ → 𝕜) n⟫_𝕜 = 0 := fun n ↦ by
      rw [analysisOp_apply he_b, analysisOp_apply hf_b, evenMaskSeq_apply, oddMaskSeq_apply]
      rcases Nat.even_or_odd n with hev | hodd
      · have hnot : ¬ Odd n := Nat.not_odd_iff_even.mpr hev
        simp [hev, hnot]
      · have hnot : ¬ Even n := Nat.not_even_iff_odd.mpr hodd
        simp [hodd, hnot]
    simp_rw [hterm, tsum_zero]
  · rw [Submodule.eq_bot_iff]
    rintro c ⟨hc1, hc2⟩
    ext n
    rcases Nat.even_or_odd n with hev | hodd
    · have hmem : lp.single 2 n (1 : 𝕜) ∈
          LinearMap.range
            (analysisOp (𝕜 := 𝕜) (evenMaskSeq e) : H₁ →ₗ[𝕜] lp (fun _ : ℕ ↦ 𝕜) 2) := by
        refine ⟨e n, ?_⟩
        change analysisOp (𝕜 := 𝕜) (evenMaskSeq e) (e n) = lp.single 2 n 1
        simp [analysisOp_evenMaskSeq_apply_basis, hev]
      have hinner : ⟪lp.single 2 n (1 : 𝕜), c⟫_𝕜 = 0 :=
        inner_eq_zero_symm.mp ((Submodule.mem_orthogonal' _ c).mp hc1 _ hmem)
      simpa [lp.inner_single_left] using hinner
    · have hmem : lp.single 2 n (1 : 𝕜) ∈
          LinearMap.range
            (analysisOp (𝕜 := 𝕜) (oddMaskSeq f) : H₂ →ₗ[𝕜] lp (fun _ : ℕ ↦ 𝕜) 2) := by
        refine ⟨f n, ?_⟩
        change analysisOp (𝕜 := 𝕜) (oddMaskSeq f) (f n) = lp.single 2 n 1
        simp [analysisOp_oddMaskSeq_apply_basis, hodd]
      have hinner : ⟪lp.single 2 n (1 : 𝕜), c⟫_𝕜 = 0 :=
        inner_eq_zero_symm.mp ((Submodule.mem_orthogonal' _ c).mp hc2 _ hmem)
      simpa [lp.inner_single_left] using hinner

/-- **Even/Odd Masked Direct-Sum Minimal Frame**: for orthonormal bases `e` of `H₁` and `f` of
`H₂`, the direct sum `directSumSeq (evenMaskSeq e) (oddMaskSeq f)` is a
`(directSumOp (basisEvenShift e) (basisOddShift f))`-minimal frame for `WithLp 2 (H₁ × H₂)`. -/
theorem isKMinimalFrame_directSumSeq_evenMaskSeq_oddMaskSeq
    (e : HilbertBasis ℕ 𝕜 H₁) (f : HilbertBasis ℕ 𝕜 H₂) :
    IsKMinimalFrame (directSumOp (basisEvenShift e) (basisOddShift f))
      (directSumSeq (evenMaskSeq e) (oddMaskSeq f)) :=
  isKMinimalFrame_directSumSeq_of_topologicalClosure_range_eq_orthogonal
    (isParsevalKFrame_evenMaskSeq e).isKFrame
    (isParsevalKFrame_oddMaskSeq f).isKFrame
    (topologicalClosure_range_analysisOp_evenMaskSeq_eq_orthogonal e f)

/-- Concrete instantiation of the even/odd masked minimal frame on `lp (fun _ : ℕ ↦ ℂ) 2`. -/
theorem example_isKMinimalFrame_directSumSeq_lp :
    let e := lpSingleHilbertBasis ℂ ℕ
    IsParsevalKFrame (basisEvenShift e) (evenMaskSeq e) ∧
      IsParsevalKFrame (basisOddShift e) (oddMaskSeq e) ∧
      IsKMinimalFrame (directSumOp (basisEvenShift e) (basisOddShift e))
        (directSumSeq (evenMaskSeq e) (oddMaskSeq e)) :=
  ⟨isParsevalKFrame_evenMaskSeq _, isParsevalKFrame_oddMaskSeq _,
    isKMinimalFrame_directSumSeq_evenMaskSeq_oddMaskSeq _ _⟩

end EvenOddMaskedExample

end Papers.arxiv_2407_00857
