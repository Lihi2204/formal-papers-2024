/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Hassi, H. S. V. de Snoo, "Representing
   maps for semibounded forms and their Lebesgue‐type decompositions", arXiv:2401.00584,
   https://arxiv.org/abs/2401.00584, DOI: https://doi.org/10.1112/jlms.70368. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_00584.FormClosures
public import PaperLib.Analysis.InnerProductSpace.ComplementaryRange
public import PaperLib.Analysis.OperatorDilation.MonotoneLimit
public import PaperLib.Analysis.InnerProductSpace.PositiveContraction

public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.RealAlgebra

/-!
# Sum Decompositions of Nonnegative Forms and Parallel Sums

Parametrization of sum decompositions `h = h₁ + h₂` of a nonnegative sesquilinear form with equal
domains via nonnegative contractions `C : K →L[ℂ] K` (`Theorem Lebtype`), uniqueness for minimal
representing maps, the column representing map `colOp`, characterization of minimality for the
column representation (`Theorem minim`), operator and form parallel sums `opParallelSum` and
`formParallelSum`, the parallel sum representation
`Proposition repparsum`, and mutual singularity (`Corollary inter0`).

All theorems in this module use only the standard Lean axioms.

## Main declarations

* `Papers.arxiv_2401_00584.lebtype_of_contraction`, `exists_contraction_of_add_eq`,
  `eq_of_formOfRep_posSqrt_eq`: `Theorem Lebtype` and contraction uniqueness for minimal
  representing maps.
* `Papers.arxiv_2401_00584.colOp`, `isRepresentingMap_colOp`, `rangeClosureSubspace`,
  `isMinimalRepresentingMap_colOp_posSqrt_iff`: column representing maps and `Theorem minim`.
* `Papers.arxiv_2401_00584.opParallelSum`, `re_inner_opParallelSum_self`,
  `opParallelSum_one_sub_self`: operator parallel sum and `(1 - C) : C`.
* `Papers.arxiv_2401_00584.formParallelSum`, `formParallelSum_diag_re`,
  `formParallelSum_eq_formOfRep`, `formParallelSum_form_eq_opParallelSum`, `IsMutuallySingular`,
  `isMutuallySingular_iff_isStarProjection`: form parallel sum,
  `Proposition repparsum`, and `Corollary inter0`.

## Source correspondence

Corresponds to Section 4 of `arXiv:2401.00584` (`main.tex:1024-1396`).

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open Complex Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Papers.arxiv_2401_00584

section NonnegativeSums

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-! ### Auxiliary lemmas on nonnegative contractions and Hilbert projections -/

/-- If `C : K →L[ℂ] K` satisfies `0 ≤ C` and `‖C‖ ≤ 1`, then `0 ≤ 1 - C`. -/
theorem one_sub_nonneg_of_opNorm_le_one {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {C : K →L[ℂ] K} (hC0 : 0 ≤ C) (hC1 : ‖C‖ ≤ 1) :
    0 ≤ 1 - C := by
  let _ := ContinuousLinearMap.realAlgebra (𝕜 := ℂ) (E := K)
  let _ := ContinuousLinearMap.realIsScalarTower (𝕜 := ℂ) (E := K)
  exact sub_nonneg.mpr ((ContinuousLinearMap.le_one_iff_opNorm_le_one_of_nonneg hC0).mpr hC1)

/-- Any form `formOfRep 0 Q` represented at `0` is nonnegative. -/
theorem isNonnegative_formOfRep {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (Q : H →ₗ.[ℂ] K) : (formOfRep 0 Q).IsNonnegative :=
  (SesquilinearForm.isNonnegative_def _).mpr (isRepresentingMap_formOfRep 0 Q).hasLowerBound

private lemma eq_of_isNonnegative_of_diag_re_eq {t₁ t₂ : SesquilinearForm H}
    (ht₁ : t₁.IsNonnegative) (ht₂ : t₂.IsNonnegative) (hdom : t₁.domain = t₂.domain)
    (hdiag : ∀ φ : t₂.domain,
      (t₁.diag ⟨φ.1, by rw [hdom]; exact φ.2⟩).re = (t₂.diag φ).re) :
    t₁ = t₂ := by
  refine SesquilinearForm.eq_of_isSymmetric_of_diag_eq ht₁.isSymmetric ht₂.isSymmetric hdom
    fun φ ↦ Complex.ext (hdiag φ) ?_
  have him₁ := ((SesquilinearForm.isNonnegative_iff t₁).mp ht₁ ⟨φ.1, by rw [hdom]; exact φ.2⟩).1
  have him₂ := ((SesquilinearForm.isNonnegative_iff t₂).mp ht₂ φ).1
  exact him₁.trans him₂.symm

private lemma diag_add_of_eq {h h₁ h₂ : SesquilinearForm H} (hsum : h = h₁ + h₂) {x : H}
    (hx1 : x ∈ h₁.domain) (hx2 : x ∈ h₂.domain) (hx : x ∈ h.domain) :
    h.diag ⟨x, hx⟩ = h₁.diag ⟨x, hx1⟩ + h₂.diag ⟨x, hx2⟩ := by
  subst hsum
  rfl

private lemma form_eq_of_eq {t₁ t₂ : SesquilinearForm H} (heq : t₁ = t₂) {x y : H}
    (hx1 : x ∈ t₁.domain) (hy1 : y ∈ t₁.domain)
    (hx2 : x ∈ t₂.domain) (hy2 : y ∈ t₂.domain) :
    t₁.form ⟨x, hx1⟩ ⟨y, hy1⟩ = t₂.form ⟨x, hx2⟩ ⟨y, hy2⟩ := by
  subst heq
  rfl

private lemma diag_eq_of_eq {t₁ t₂ : SesquilinearForm H} (heq : t₁ = t₂) {x : H}
    (hx1 : x ∈ t₁.domain) (hx2 : x ∈ t₂.domain) :
    t₁.diag ⟨x, hx1⟩ = t₂.diag ⟨x, hx2⟩ := by
  subst heq
  rfl

private lemma nonneg_adjoint_comp_left {K₁ K₂ : Type*} [NormedAddCommGroup K₁]
    [InnerProductSpace ℂ K₁] [CompleteSpace K₁] [NormedAddCommGroup K₂]
    [InnerProductSpace ℂ K₂] [CompleteSpace K₂] (J : K₁ →L[ℂ] K₂) {M : K₂ →L[ℂ] K₂}
    (hM : 0 ≤ M) : 0 ≤ J.adjoint ∘L M ∘L J := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive]
  have hMpos : M.IsPositive := ContinuousLinearMap.nonneg_iff_isPositive.mp hM
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · change ⟪J.adjoint (M (J x)), y⟫_ℂ = ⟪x, J.adjoint (M (J y))⟫_ℂ
    rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
    exact hMpos.1 (J x) (J y)
  · change 0 ≤ RCLike.re ⟪J.adjoint (M (J x)), x⟫_ℂ
    rw [ContinuousLinearMap.adjoint_inner_left]
    exact hMpos.2 (J x)

private lemma diag_re_posSqrt_compPMap {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (Q : H →ₗ.[ℂ] K) {B : K →L[ℂ] K}
    (hB : 0 ≤ B) (φ : Q.domain) :
    ((formOfRep 0 (B.posSqrt.toLinearMap.compPMap Q)).diag φ).re =
      RCLike.re ⟪B (Q φ), Q φ⟫_ℂ := by
  have hd : (formOfRep 0 (B.posSqrt.toLinearMap.compPMap Q)).diag φ =
      (((0 : ℝ) * ‖(φ : H)‖ ^ 2 + ‖(B.posSqrt.toLinearMap.compPMap Q) φ‖ ^ 2 : ℝ) : ℂ) :=
    formOfRep_diag 0 (B.posSqrt.toLinearMap.compPMap Q) φ
  rw [hd, Complex.ofReal_re, zero_mul, zero_add]
  change ‖B.posSqrt (Q φ)‖ ^ 2 = RCLike.re ⟪B (Q φ), Q φ⟫_ℂ
  exact ContinuousLinearMap.norm_posSqrt_apply_sq hB (Q φ)

private lemma form_posSqrt_compPMap {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (Q : H →ₗ.[ℂ] K) {B : K →L[ℂ] K}
    (hB : 0 ≤ B) (φ ψ : Q.domain) :
    (formOfRep 0 (B.posSqrt.toLinearMap.compPMap Q)).form φ ψ = ⟪Q ψ, B (Q φ)⟫_ℂ := by
  have hf : (formOfRep 0 (B.posSqrt.toLinearMap.compPMap Q)).form φ ψ =
      (0 : ℂ) * ⟪(ψ : H), (φ : H)⟫_ℂ +
        ⟪(B.posSqrt.toLinearMap.compPMap Q) ψ, (B.posSqrt.toLinearMap.compPMap Q) φ⟫_ℂ :=
    formOfRep_form 0 (B.posSqrt.toLinearMap.compPMap Q) φ ψ
  rw [hf, zero_mul, zero_add]
  change ⟪B.posSqrt (Q ψ), B.posSqrt (Q φ)⟫_ℂ = ⟪Q ψ, B (Q φ)⟫_ℂ
  rw [← ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_posSqrt,
    ContinuousLinearMap.posSqrt_posSqrt_apply hB]

private lemma eq_of_eqOn_denseRange_clm {K₁ K₂ : Type*} [NormedAddCommGroup K₁]
    [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₁] [InnerProductSpace ℂ K₂]
    {Q : H →ₗ.[ℂ] K₁} (hdense : Dense (LinearMap.range Q.toFun : Set K₁))
    {T : K₁ →L[ℂ] K₂} (hT : ∀ φ : Q.domain, T (Q φ) = 0) : T = 0 := by
  ext x
  have hcl : x ∈ closure (LinearMap.range Q.toFun : Set K₁) := by
    rw [hdense.closure_eq]
    exact Set.mem_univ x
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp hcl
  have h0 : Tendsto (fun n ↦ T (u n)) atTop (𝓝 0) :=
    tendsto_const_nhds.congr fun n ↦ by
      obtain ⟨φ, hφ⟩ := hu n
      have hφ' : Q φ = u n := hφ
      exact (hφ' ▸ hT φ).symm
  exact tendsto_nhds_unique (T.continuous.continuousAt.tendsto.comp hlim) h0

private lemma norm_sq_one_sub_starProjection_eq_sInf {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {D : Type*} [AddCommGroup D] [Module ℂ D]
    (L : D →ₗ[ℂ] E) (x : E) :
    let S : Submodule ℂ E := LinearMap.range L
    let M : Submodule ℂ E := S.topologicalClosure
    have : CompleteSpace ↥M := S.isClosed_topologicalClosure.completeSpace_coe
    ‖(1 - M.starProjection) x‖ ^ 2 =
      sInf { r : ℝ | ∃ d : D, r = ‖x + L d‖ ^ 2 } := by
  intro S M _
  let P := M.starProjection
  have horth : ∀ d : D, ⟪(1 - P) x, P x + L d⟫_ℂ = 0 := fun d ↦ by
    have hmem : P x + L d ∈ M :=
      M.add_mem (Submodule.starProjection_apply_mem M x)
        (Submodule.le_topologicalClosure _ ⟨d, rfl⟩)
    have hsub : (1 - P) x ∈ Mᗮ := by
      rw [sub_apply, one_apply_eq_self]
      exact Submodule.sub_starProjection_mem_orthogonal x
    exact inner_eq_zero_symm.mp ((Submodule.mem_orthogonal M ((1 - P) x)).mp hsub _ hmem)
  have hsplit : ∀ d : D, x + L d = (1 - P) x + (P x + L d) := fun d ↦ by
    rw [sub_apply, one_apply_eq_self]
    abel
  have hsq : ∀ d : D, ‖x + L d‖ ^ 2 = ‖(1 - P) x‖ ^ 2 + ‖P x + L d‖ ^ 2 := fun d ↦ by
    have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ (horth d)
    rw [← hsplit d] at hpyth
    simpa only [sq] using hpyth
  have hne : { r : ℝ | ∃ d : D, r = ‖x + L d‖ ^ 2 }.Nonempty := ⟨‖x + L 0‖ ^ 2, 0, rfl⟩
  apply le_antisymm
  · refine le_csInf hne ?_
    rintro r ⟨d, rfl⟩
    rw [hsq d]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hPx : P x ∈ M := Submodule.starProjection_apply_mem M x
    obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp hPx
    have hdist : Tendsto (fun n ↦ ‖P x - u n‖) atTop (𝓝 0) :=
      (tendsto_iff_norm_sub_tendsto_zero.mp hlim).congr fun n ↦ norm_sub_rev _ _
    have h0 : Tendsto (fun n ↦ ‖P x - u n‖ ^ 2) atTop (𝓝 0) := by
      simpa only [zero_pow two_ne_zero] using hdist.pow 2
    rw [Metric.tendsto_atTop] at h0
    obtain ⟨N, hN⟩ := h0 ε hε
    obtain ⟨d₀, hd₀⟩ := hu N
    have hlt : ‖P x + L (-d₀)‖ ^ 2 < ε := by
      have hbd := hN N le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at hbd
      simpa only [map_neg, ← sub_eq_add_neg, hd₀] using hbd
    have hmem : ‖x + L (-d₀)‖ ^ 2 ∈ { r : ℝ | ∃ d : D, r = ‖x + L d‖ ^ 2 } := ⟨-d₀, rfl⟩
    have hbdd : BddBelow { r : ℝ | ∃ d : D, r = ‖x + L d‖ ^ 2 } :=
      ⟨0, by rintro r ⟨d, rfl⟩; exact sq_nonneg _⟩
    have hinf := csInf_le hbdd hmem
    linarith [hsq (-d₀)]

/-! ### `Theorem Lebtype` and uniqueness remark (`main.tex:1044-1176`) -/

/-- Algebraic decomposition for `\label{lebB2}`: when `0 ≤ C` and `‖C‖ ≤ 1`, the forms
represented by `(1 - C).posSqrt` and `C.posSqrt` composed with `Q` sum to `formOfRep 0 Q`. -/
theorem formOfRep_posSqrt_sub_add_posSqrt {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (Q : H →ₗ.[ℂ] K) {C : K →L[ℂ] K}
    (hC0 : 0 ≤ C) (hC1 : ‖C‖ ≤ 1) :
    formOfRep 0 ((1 - C).posSqrt.toLinearMap.compPMap Q) +
      formOfRep 0 (C.posSqrt.toLinearMap.compPMap Q) = formOfRep 0 Q := by
  have h1C : 0 ≤ 1 - C := one_sub_nonneg_of_opNorm_le_one hC0 hC1
  refine eq_of_isNonnegative_of_diag_re_eq
    ((isNonnegative_formOfRep _).add (isNonnegative_formOfRep _)) (isNonnegative_formOfRep Q)
    (inf_idem Q.domain) fun φ ↦ ?_
  change ((formOfRep 0 ((1 - C).posSqrt.toLinearMap.compPMap Q)).diag φ).re +
      ((formOfRep 0 (C.posSqrt.toLinearMap.compPMap Q)).diag φ).re =
    ((formOfRep 0 Q).diag φ).re
  rw [diag_re_posSqrt_compPMap Q h1C φ, diag_re_posSqrt_compPMap Q hC0 φ]
  have hd : ((formOfRep 0 Q).diag φ).re = ‖Q φ‖ ^ 2 := by
    rw [formOfRep_diag, Complex.ofReal_re, zero_mul, zero_add]
  rw [hd, ← map_add, ← inner_add_left, ← add_apply, sub_add_cancel,
    one_apply_eq_self, ← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]

/-- Forward direction of `Theorem Lebtype` (`\label{lebB2}` to `\label{lebB1}`): any nonnegative
contraction `C : K →L[ℂ] K` generates a sum decomposition `h = h₁ + h₂` of nonnegative forms
with `h.domain = h₁.domain = h₂.domain`. -/
theorem lebtype_of_contraction {h : SesquilinearForm H} {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {Q : H →ₗ.[ℂ] K}
    (hQ : IsRepresentingMap h 0 Q) {C : K →L[ℂ] K} (hC0 : 0 ≤ C) (hC1 : ‖C‖ ≤ 1) :
    let h₁ := formOfRep 0 ((1 - C).posSqrt.toLinearMap.compPMap Q)
    let h₂ := formOfRep 0 (C.posSqrt.toLinearMap.compPMap Q)
    h₁.IsNonnegative ∧ h₂.IsNonnegative ∧ h = h₁ + h₂ ∧
      h.domain = h₁.domain ∧ h.domain = h₂.domain := by
  intro h₁ h₂
  refine ⟨isNonnegative_formOfRep _, isNonnegative_formOfRep _, ?_, hQ.domain_eq.symm,
    hQ.domain_eq.symm⟩
  rw [eq_formOfRep_of_isRepresentingMap hQ]
  exact (formOfRep_posSqrt_sub_add_posSqrt Q hC0 hC1).symm

/-- Converse direction of `Theorem Lebtype` (`main.tex:1067-1161`): every sum decomposition
`h = h₁ + h₂` with nonnegative `h₁, h₂` satisfying `h.domain = h₁.domain = h₂.domain` is
parametrized by a nonnegative contraction `C : K →L[ℂ] K`. -/
theorem exists_contraction_of_add_eq {h h₁ h₂ : SesquilinearForm H} {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] {Q : H →ₗ.[ℂ] K}
    (hQ : IsRepresentingMap h 0 Q) (hh₁ : h₁.IsNonnegative) (hh₂ : h₂.IsNonnegative)
    (hsum : h = h₁ + h₂) (hdom₁ : h.domain = h₁.domain) (hdom₂ : h.domain = h₂.domain) :
    ∃ C : K →L[ℂ] K, 0 ≤ C ∧ ‖C‖ ≤ 1 ∧
      h₁ = formOfRep 0 ((1 - C).posSqrt.toLinearMap.compPMap Q) ∧
      h₂ = formOfRep 0 (C.posSqrt.toLinearMap.compPMap Q) := by
  obtain ⟨K₁, _, _, _, Q₁, hQ₁⟩ :=
    exists_minimalRepresentingMap h₁ ((SesquilinearForm.isNonnegative_def h₁).mp hh₁)
  obtain ⟨K₂, _, _, _, Q₂, hQ₂⟩ :=
    exists_minimalRepresentingMap h₂ ((SesquilinearForm.isNonnegative_def h₂).mp hh₂)
  have hd1 : Q.domain ≤ Q₁.domain := by
    rw [hQ.domain_eq, hdom₁, hQ₁.isRepresentingMap.domain_eq]
  have hd2 : Q.domain ≤ Q₂.domain := by
    rw [hQ.domain_eq, hdom₂, hQ₂.isRepresentingMap.domain_eq]
  have hdiag_split : ∀ φ : Q.domain,
      ‖Q₁ ⟨φ.1, hd1 φ.2⟩‖ ^ 2 + ‖Q₂ ⟨φ.1, hd2 φ.2⟩‖ ^ 2 = ‖Q φ‖ ^ 2 := fun φ ↦ by
    let φh : h.domain := ⟨φ.1, hQ.domain_eq.le φ.2⟩
    let φ1 : h₁.domain := ⟨φ.1, hdom₁.le φh.2⟩
    let φ2 : h₂.domain := ⟨φ.1, hdom₂.le φh.2⟩
    have h0' : (h.diag φh).re = ‖Q φ‖ ^ 2 := by
      have h0 := congrArg Complex.re (hQ.diag_eq φ)
      simp only [zero_mul, zero_add, Complex.ofReal_re] at h0
      exact (congrArg Complex.re (diag_eq_of_eq rfl φh.2 _)).trans h0
    have h1' : (h₁.diag φ1).re = ‖Q₁ ⟨φ.1, hd1 φ.2⟩‖ ^ 2 := by
      have h1 := congrArg Complex.re (hQ₁.isRepresentingMap.diag_eq ⟨φ.1, hd1 φ.2⟩)
      simp only [zero_mul, zero_add, Complex.ofReal_re] at h1
      exact (congrArg Complex.re (diag_eq_of_eq rfl φ1.2 _)).trans h1
    have h2' : (h₂.diag φ2).re = ‖Q₂ ⟨φ.1, hd2 φ.2⟩‖ ^ 2 := by
      have h2 := congrArg Complex.re (hQ₂.isRepresentingMap.diag_eq ⟨φ.1, hd2 φ.2⟩)
      simp only [zero_mul, zero_add, Complex.ofReal_re] at h2
      exact (congrArg Complex.re (diag_eq_of_eq rfl φ2.2 _)).trans h2
    have hadd_re : (h.diag φh).re = (h₁.diag φ1).re + (h₂.diag φ2).re := by
      have heq := congrArg Complex.re (diag_add_of_eq hsum φ1.2 φ2.2 φh.2)
      simpa only [Complex.add_re] using heq
    rw [h0', h1', h2'] at hadd_re
    exact hadd_re.symm
  have hcd₂ : IsContractivelyDominated Q₂ Q := by
    rw [isContractivelyDominated_def]
    refine ⟨hd2, fun φ ↦ ?_⟩
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (by linarith [sq_nonneg ‖Q₁ ⟨φ.1, hd1 φ.2⟩‖, hdiag_split φ])
  obtain ⟨C₂, hC₂_norm, hC₂_eq, _⟩ := exists_contraction_of_isContractivelyDominated hcd₂
  let C : K →L[ℂ] K := C₂.adjoint ∘L C₂
  have hC0 : 0 ≤ C := nonneg_adjoint_comp_left C₂ (zero_le_one' _)
  have hC1 : ‖C‖ ≤ 1 := by
    refine (ContinuousLinearMap.opNorm_comp_le C₂.adjoint C₂).trans ?_
    rw [LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint]
    nlinarith [norm_nonneg C₂]
  have hh₂_eq : h₂ = formOfRep 0 (C.posSqrt.toLinearMap.compPMap Q) := by
    refine eq_of_isNonnegative_of_diag_re_eq hh₂ (isNonnegative_formOfRep _)
      (hdom₂.symm.trans hQ.domain_eq.symm) fun φ ↦ ?_
    rw [diag_re_posSqrt_compPMap Q hC0 φ]
    change _ = RCLike.re ⟪C₂.adjoint (C₂ (Q φ)), Q φ⟫_ℂ
    rw [ContinuousLinearMap.adjoint_inner_left,
      ← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (C₂ (Q φ)), hC₂_eq φ]
    have h2 := congrArg Complex.re (hQ₂.isRepresentingMap.diag_eq ⟨φ.1, hd2 φ.2⟩)
    simp only [zero_mul, zero_add, Complex.ofReal_re] at h2
    exact (congrArg Complex.re (diag_eq_of_eq rfl _ _)).trans h2
  have hh₁_eq : h₁ = formOfRep 0 ((1 - C).posSqrt.toLinearMap.compPMap Q) := by
    refine eq_of_isNonnegative_of_diag_re_eq hh₁ (isNonnegative_formOfRep _)
      (hdom₁.symm.trans hQ.domain_eq.symm) fun φ ↦ ?_
    have hsum_rep := formOfRep_posSqrt_sub_add_posSqrt Q hC0 hC1
    rw [← eq_formOfRep_of_isRepresentingMap hQ] at hsum_rep
    have hx_h : (φ : H) ∈ h.domain := hQ.domain_eq.le φ.2
    have hx_1 : (φ : H) ∈ h₁.domain := hdom₁.le hx_h
    have hx_2 : (φ : H) ∈ h₂.domain := hdom₂.le hx_h
    have heq1 := congrArg Complex.re (diag_add_of_eq hsum hx_1 hx_2 hx_h)
    have heq2 := congrArg Complex.re (diag_add_of_eq hsum_rep.symm φ.2 φ.2 hx_h)
    simp only [Complex.add_re] at heq1 heq2
    have hd₂ := congrArg Complex.re (diag_eq_of_eq hh₂_eq hx_2 φ.2)
    have hd₁_eq := congrArg Complex.re
      (diag_eq_of_eq (rfl : h₁ = h₁) ((hQ.domain_eq.trans hdom₁).le φ.2) hx_1)
    have hrhs_eq :
        ((formOfRep 0 ((1 - C).posSqrt.toLinearMap.compPMap Q)).diag ⟨φ.1, φ.2⟩).re =
        ((formOfRep 0 ((1 - C).posSqrt.toLinearMap.compPMap Q)).diag φ).re := rfl
    linarith
  exact ⟨C, hC0, hC1, hh₁_eq, hh₂_eq⟩

/-- Uniqueness remark (`main.tex:1163-1176`): when `Q` is a minimal representing map for `h` at
`0`, two nonnegative contractions yielding the same second summand coincide. -/
theorem eq_of_formOfRep_posSqrt_eq {h : SesquilinearForm H} {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {Q : H →ₗ.[ℂ] K}
    (hQ : IsMinimalRepresentingMap h 0 Q) {C₁ C₂ : K →L[ℂ] K} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (heq : formOfRep 0 (C₁.posSqrt.toLinearMap.compPMap Q) =
      formOfRep 0 (C₂.posSqrt.toLinearMap.compPMap Q)) :
    C₁ = C₂ := by
  have hinner : ∀ φ ψ : Q.domain, ⟪Q ψ, (C₁ - C₂) (Q φ)⟫_ℂ = 0 := fun φ ψ ↦ by
    have h1 := form_posSqrt_compPMap Q hC₁ φ ψ
    have h2 := form_posSqrt_compPMap Q hC₂ φ ψ
    have hform : (formOfRep 0 (C₁.posSqrt.toLinearMap.compPMap Q)).form φ ψ =
        (formOfRep 0 (C₂.posSqrt.toLinearMap.compPMap Q)).form φ ψ :=
      form_eq_of_eq heq φ.2 ψ.2 φ.2 ψ.2
    rw [h1, h2] at hform
    rw [sub_apply, inner_sub_right, hform, sub_self]
  have hrange : ∀ φ : Q.domain, (C₁ - C₂) (Q φ) = 0 := fun φ ↦ by
    have hcl : (C₁ - C₂) (Q φ) ∈ closure (LinearMap.range Q.toFun : Set K) := by
      rw [hQ.denseRange.closure_eq]
      exact Set.mem_univ _
    obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp hcl
    have h0seq : Tendsto (fun n ↦ ⟪u n, (C₁ - C₂) (Q φ)⟫_ℂ) atTop (𝓝 0) :=
      tendsto_const_nhds.congr fun n ↦ by
        obtain ⟨ψ, hψ⟩ := hu n
        have hψ' : Q ψ = u n := hψ
        exact (hψ' ▸ hinner φ ψ).symm
    have hlim_in : Tendsto (fun n ↦ ⟪u n, (C₁ - C₂) (Q φ)⟫_ℂ) atTop
        (𝓝 ⟪(C₁ - C₂) (Q φ), (C₁ - C₂) (Q φ)⟫_ℂ) :=
      (continuous_id.inner continuous_const).continuousAt.tendsto.comp hlim
    exact inner_self_eq_zero.mp (tendsto_nhds_unique hlim_in h0seq)
  exact sub_eq_zero.mp (eq_of_eqOn_denseRange_clm hQ.denseRange hrange)

/-! ### Column representing map and `Theorem minim` (`main.tex:1178-1269`) -/

/-- Column representing map `col (Q₁, Q₂) : H →ₗ.[ℂ] WithLp 2 (K₁ × K₂)` on
`Q₁.domain ⊓ Q₂.domain` (`main.tex:1180-1185`). -/
@[expose]
def colOp {K₁ K₂ : Type*} [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁]
    [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂]
    (Q₁ : H →ₗ.[ℂ] K₁) (Q₂ : H →ₗ.[ℂ] K₂) : H →ₗ.[ℂ] WithLp 2 (K₁ × K₂) where
  domain := Q₁.domain ⊓ Q₂.domain
  toFun :=
    { toFun := fun φ ↦ WithLp.toLp 2 (Q₁ ⟨φ.1, φ.2.1⟩, Q₂ ⟨φ.1, φ.2.2⟩)
      map_add' := fun φ ψ ↦ by
        apply WithLp.ofLp_injective 2
        ext1
        · exact Q₁.map_add ⟨φ.1, φ.2.1⟩ ⟨ψ.1, ψ.2.1⟩
        · exact Q₂.map_add ⟨φ.1, φ.2.2⟩ ⟨ψ.1, ψ.2.2⟩
      map_smul' := fun a φ ↦ by
        apply WithLp.ofLp_injective 2
        ext1
        · exact Q₁.map_smul a ⟨φ.1, φ.2.1⟩
        · exact Q₂.map_smul a ⟨φ.1, φ.2.2⟩ }

@[simp]
theorem colOp_domain {K₁ K₂ : Type*} [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁]
    [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂]
    (Q₁ : H →ₗ.[ℂ] K₁) (Q₂ : H →ₗ.[ℂ] K₂) :
    (colOp Q₁ Q₂).domain = Q₁.domain ⊓ Q₂.domain := rfl

theorem colOp_apply {K₁ K₂ : Type*} [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁]
    [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂]
    (Q₁ : H →ₗ.[ℂ] K₁) (Q₂ : H →ₗ.[ℂ] K₂) (φ : (colOp Q₁ Q₂).domain) :
    colOp Q₁ Q₂ φ = WithLp.toLp 2 (Q₁ ⟨φ.1, φ.2.1⟩, Q₂ ⟨φ.1, φ.2.2⟩) := rfl

/-- Representation of `h₁ + h₂` by `col (Q₁, Q₂)` (`\label{ortho11}`, `main.tex:1199-1205`). -/
theorem isRepresentingMap_colOp {h₁ h₂ : SesquilinearForm H} {K₁ K₂ : Type*}
    [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁]
    [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂]
    {Q₁ : H →ₗ.[ℂ] K₁} {Q₂ : H →ₗ.[ℂ] K₂}
    (hQ₁ : IsRepresentingMap h₁ 0 Q₁) (hQ₂ : IsRepresentingMap h₂ 0 Q₂) :
    IsRepresentingMap (h₁ + h₂) 0 (colOp Q₁ Q₂) := by
  rw [isRepresentingMap_def]
  refine ⟨by rw [colOp_domain, SesquilinearForm.add_domain, hQ₁.domain_eq, hQ₂.domain_eq],
    fun φ ψ ↦ ?_⟩
  simp only [Complex.ofReal_zero, zero_mul, sub_zero]
  change h₁.form ⟨φ.1, hQ₁.domain_eq.le φ.2.1⟩ ⟨ψ.1, hQ₁.domain_eq.le ψ.2.1⟩ +
      h₂.form ⟨φ.1, hQ₂.domain_eq.le φ.2.2⟩ ⟨ψ.1, hQ₂.domain_eq.le ψ.2.2⟩ =
    ⟪colOp Q₁ Q₂ ψ, colOp Q₁ Q₂ φ⟫_ℂ
  rw [colOp_apply, colOp_apply, WithLp.prod_inner_apply]
  have e1 := hQ₁.shiftSub_form_eq ⟨φ.1, φ.2.1⟩ ⟨ψ.1, ψ.2.1⟩
  have e2 := hQ₂.shiftSub_form_eq ⟨φ.1, φ.2.2⟩ ⟨ψ.1, ψ.2.2⟩
  simp only [SesquilinearForm.shiftSub_form, Complex.ofReal_zero, zero_mul, sub_zero] at e1 e2
  exact congrArg₂ (· + ·) e1 e2

/-- Closure range subspace `closure (ran T)` in `K` (`main.tex:1215`). -/
abbrev rangeClosureSubspace {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (T : K →L[ℂ] K) : Submodule ℂ K :=
  T.range.topologicalClosure

private lemma topologicalClosure_range_posSqrt_eq_rangeClosureSubspace {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {T : K →L[ℂ] K} (hT : 0 ≤ T) :
    T.posSqrt.range.topologicalClosure = rangeClosureSubspace T := by
  rw [ContinuousLinearMap.topologicalClosure_range_posSqrt hT]
  have hTsa : IsSelfAdjoint T := (ContinuousLinearMap.nonneg_iff_isPositive.mp hT).isSelfAdjoint
  have hker : T.ker = (LinearMap.range T.toLinearMap).topologicalClosureᗮ := by
    rw [Submodule.orthogonal_closure]
    ext y
    rw [LinearMap.mem_ker, Submodule.mem_orthogonal]
    constructor
    · intro hy _ ⟨z, hz⟩
      rw [← hz]
      change T y = 0 at hy
      change ⟪T z, y⟫_ℂ = 0
      rw [← ContinuousLinearMap.adjoint_inner_right, hTsa.adjoint_eq, hy, inner_zero_right]
    · intro hy
      change T y = 0
      have hsq : ‖T.posSqrt y‖ ^ 2 = RCLike.re ⟪T y, y⟫_ℂ :=
        ContinuousLinearMap.norm_posSqrt_apply_sq hT y
      rw [hy (T y) ⟨y, rfl⟩, map_zero] at hsq
      have hp0 : T.posSqrt y = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
      rw [← ContinuousLinearMap.posSqrt_posSqrt_apply hT y, hp0, map_zero]
  change T.kerᗮ = T.range.topologicalClosure
  rw [hker, Submodule.orthogonal_orthogonal]

/-- Branch representing map `T^{1/2} ∘ Q : H →ₗ.[ℂ] ↥(closure (ran T))` for `0 ≤ T`. -/
@[expose]
def repSqrtBranch {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (Q : H →ₗ.[ℂ] K) {T : K →L[ℂ] K} (hT : 0 ≤ T) :
    H →ₗ.[ℂ] ↥(rangeClosureSubspace T) where
  domain := Q.domain
  toFun :=
    (T.posSqrt.codRestrict (rangeClosureSubspace T) fun x ↦ by
      rw [← topologicalClosure_range_posSqrt_eq_rangeClosureSubspace hT]
      exact Submodule.le_topologicalClosure _ (LinearMap.mem_range.mpr ⟨x, rfl⟩)).toLinearMap.comp
      Q.toFun

@[simp]
theorem repSqrtBranch_domain {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (Q : H →ₗ.[ℂ] K) {T : K →L[ℂ] K} (hT : 0 ≤ T) :
    (repSqrtBranch Q hT).domain = Q.domain := rfl

theorem repSqrtBranch_apply_coe {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (Q : H →ₗ.[ℂ] K) {T : K →L[ℂ] K} (hT : 0 ≤ T) (φ : Q.domain) :
    ((repSqrtBranch Q hT φ : ↥(rangeClosureSubspace T)) : K) = T.posSqrt (Q φ) := rfl

private lemma denseRange_repSqrtBranch {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {Q : H →ₗ.[ℂ] K}
    (hQ_dense : Dense (LinearMap.range Q.toFun : Set K)) {T : K →L[ℂ] K} (hT : 0 ≤ T) :
    Dense (LinearMap.range (repSqrtBranch Q hT).toFun : Set ↥(rangeClosureSubspace T)) := by
  rw [dense_iff_closure_eq]
  ext ⟨y, hy⟩
  simp only [Set.mem_univ, iff_true]
  have hy' : y ∈ (LinearMap.range T.posSqrt.toLinearMap).topologicalClosure := by
    rw [topologicalClosure_range_posSqrt_eq_rangeClosureSubspace hT]
    exact hy
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨w, hw, hwy⟩ := Metric.mem_closure_iff.mp hy' (ε / 2) (half_pos hε)
  obtain ⟨x, rfl⟩ := hw
  have hhalf : 0 < (ε / 2) / (‖T.posSqrt‖ + 1) := div_pos (half_pos hε) (by positivity)
  have hx_cl : x ∈ closure (LinearMap.range Q.toFun : Set K) := by
    rw [hQ_dense.closure_eq]; exact Set.mem_univ _
  obtain ⟨z, hz, hzx⟩ := Metric.mem_closure_iff.mp hx_cl _ hhalf
  obtain ⟨φ, rfl⟩ := hz
  rw [dist_eq_norm] at hzx
  refine ⟨repSqrtBranch Q hT φ, ⟨φ, rfl⟩, ?_⟩
  rw [Subtype.dist_eq, repSqrtBranch_apply_coe]
  have hnorm : ‖y - T.posSqrt (Q φ)‖ ≤ ‖y - T.posSqrt x‖ + ‖T.posSqrt‖ * ‖x - Q φ‖ := by
    calc ‖y - T.posSqrt (Q φ)‖
        = ‖(y - T.posSqrt x) + T.posSqrt (x - Q φ)‖ := by rw [map_sub, sub_add_sub_cancel]
      _ ≤ ‖y - T.posSqrt x‖ + ‖T.posSqrt (x - Q φ)‖ := norm_add_le _ _
      _ ≤ ‖y - T.posSqrt x‖ + ‖T.posSqrt‖ * ‖x - Q φ‖ := by
        gcongr; exact T.posSqrt.le_opNorm (x - Q φ)
  have hmul : ‖T.posSqrt‖ * ‖x - Q φ‖ < ε / 2 := by
    by_cases h0 : ‖T.posSqrt‖ = 0
    · simp only [h0, zero_mul]; exact half_pos hε
    · have hlt := mul_lt_mul_of_pos_left hzx (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))
      have hle : ‖T.posSqrt‖ * ((ε / 2) / (‖T.posSqrt‖ + 1)) ≤ ε / 2 := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith [half_pos hε]
      exact hlt.trans_le hle
  have h1 : ‖y - T.posSqrt x‖ < ε / 2 := by simpa [dist_eq_norm] using hwy
  rw [dist_eq_norm]
  linarith

/-- `Theorem minim` (`\label{minim}`, `main.tex:1239-1254`): when `Q` is minimal
and `0 ≤ C`, `‖C‖ ≤ 1`, each branch `(1 - C)^{1/2} Q` and `C^{1/2} Q` has dense range in
`closure ran (1 - C)` and `closure ran C`, and `col ((1 - C)^{1/2} Q, C^{1/2} Q)` is minimal if
and only if `C` is an orthogonal projection. -/
theorem isMinimalRepresentingMap_colOp_posSqrt_iff {h : SesquilinearForm H} {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {Q : H →ₗ.[ℂ] K} (hQ : IsMinimalRepresentingMap h 0 Q) {C : K →L[ℂ] K}
    (hC0 : 0 ≤ C) (hC1 : ‖C‖ ≤ 1) :
    let h1C := one_sub_nonneg_of_opNorm_le_one hC0 hC1
    let Q₁ := repSqrtBranch Q h1C
    let Q₂ := repSqrtBranch Q hC0
    Dense (LinearMap.range Q₁.toFun : Set ↥(rangeClosureSubspace (1 - C))) ∧
      Dense (LinearMap.range Q₂.toFun : Set ↥(rangeClosureSubspace C)) ∧
      (IsMinimalRepresentingMap h 0 (colOp Q₁ Q₂) ↔ IsStarProjection C) := by
  intro h1C Q₁ Q₂
  have hQ₁_dense := denseRange_repSqrtBranch hQ.denseRange h1C
  have hQ₂_dense := denseRange_repSqrtBranch hQ.denseRange hC0
  have hrep₁ : IsRepresentingMap (formOfRep 0 ((1 - C).posSqrt.toLinearMap.compPMap Q)) 0 Q₁ := by
    rw [isRepresentingMap_def]
    refine ⟨rfl, fun φ ψ ↦ ?_⟩
    rw [formOfRep_form, Submodule.coe_inner]
    simp only [Complex.ofReal_zero, zero_mul, zero_add, sub_zero]
    rfl
  have hrep₂ : IsRepresentingMap (formOfRep 0 (C.posSqrt.toLinearMap.compPMap Q)) 0 Q₂ := by
    rw [isRepresentingMap_def]
    refine ⟨rfl, fun φ ψ ↦ ?_⟩
    rw [formOfRep_form, Submodule.coe_inner]
    simp only [Complex.ofReal_zero, zero_mul, zero_add, sub_zero]
    rfl
  have hrep_col : IsRepresentingMap h 0 (colOp Q₁ Q₂) := by
    have hsum := formOfRep_posSqrt_sub_add_posSqrt Q hC0 hC1
    rw [← eq_formOfRep_of_isRepresentingMap hQ.isRepresentingMap] at hsum
    rw [← hsum]
    exact isRepresentingMap_colOp hrep₁ hrep₂
  refine ⟨hQ₁_dense, hQ₂_dense, ?_⟩
  rw [isMinimalRepresentingMap_def, and_iff_right hrep_col]
  let _ := ContinuousLinearMap.realAlgebra (𝕜 := ℂ) (E := K)
  let _ := ContinuousLinearMap.realIsScalarTower (𝕜 := ℂ) (E := K)
  let W := ContinuousLinearMap.sqrtColOp h1C hC0
  have hW_iso : Isometry W := ContinuousLinearMap.isometry_sqrtColOp h1C hC0 (sub_add_cancel 1 C)
  have hcol_eq : ∀ φ : Q.domain, colOp Q₁ Q₂ ⟨φ.1, φ.2, φ.2⟩ = W (Q φ) := fun φ ↦ by
    apply WithLp.ofLp_injective 2
    ext1
    · apply Subtype.ext
      change ((repSqrtBranch Q h1C φ : ↥(rangeClosureSubspace (1 - C))) : K) = ((W (Q φ)).fst : K)
      rw [repSqrtBranch_apply_coe, ContinuousLinearMap.posSqrt_eq_sqrt h1C,
        ContinuousLinearMap.sqrtColOp_apply_fst_coe]
    · apply Subtype.ext
      change ((repSqrtBranch Q hC0 φ : ↥(rangeClosureSubspace C)) : K) = ((W (Q φ)).snd : K)
      rw [repSqrtBranch_apply_coe, ContinuousLinearMap.posSqrt_eq_sqrt hC0,
        ContinuousLinearMap.sqrtColOp_apply_snd_coe]
  have hcl_eq :
      closure (LinearMap.range (colOp Q₁ Q₂).toFun :
        Set (WithLp 2 (↥(rangeClosureSubspace (1 - C)) × ↥(rangeClosureSubspace C)))) =
        Set.range W := by
    have hrange_W_cl : IsClosed (Set.range W) := by
      rw [← isSeqClosed_iff_isClosed]
      intro u l hu hlim
      choose x hx using hu
      have hcauchy : CauchySeq x := by
        rw [Metric.cauchySeq_iff]
        intro ε hε
        obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq ε hε
        refine ⟨N, fun m hm n hn ↦ ?_⟩
        rw [← hW_iso.dist_eq, hx m, hx n]
        exact hN m hm n hn
      obtain ⟨x₀, hx₀⟩ := cauchySeq_tendsto_of_complete hcauchy
      have hlim' : Filter.Tendsto (W ∘ x) Filter.atTop (nhds l) := by
        simpa only [Function.comp_def, hx] using hlim
      exact ⟨x₀, tendsto_nhds_unique ((hW_iso.continuous.tendsto x₀).comp hx₀) hlim'⟩
    have hsub :
        (LinearMap.range (colOp Q₁ Q₂).toFun :
          Set (WithLp 2 (↥(rangeClosureSubspace (1 - C)) × ↥(rangeClosureSubspace C)))) ⊆
          Set.range W := by
      rintro _ ⟨φ, rfl⟩
      exact ⟨Q ⟨φ.1, φ.2.1⟩, (hcol_eq ⟨φ.1, φ.2.1⟩).symm⟩
    apply le_antisymm
    · exact hrange_W_cl.closure_subset_iff.mpr hsub
    · rintro _ ⟨x, rfl⟩
      rw [Metric.mem_closure_iff]
      intro ε hε
      have hx : x ∈ closure (LinearMap.range Q.toFun : Set K) := by
        rw [hQ.denseRange.closure_eq]; exact Set.mem_univ _
      obtain ⟨z, ⟨φ, rfl⟩, hzx⟩ := Metric.mem_closure_iff.mp hx ε hε
      refine ⟨colOp Q₁ Q₂ ⟨φ.1, φ.2, φ.2⟩, ⟨⟨φ.1, φ.2, φ.2⟩, rfl⟩, ?_⟩
      rw [hcol_eq φ, hW_iso.dist_eq]
      exact hzx
  have hdense_iff :
      Dense (LinearMap.range (colOp Q₁ Q₂).toFun :
        Set (WithLp 2 (↥(rangeClosureSubspace (1 - C)) × ↥(rangeClosureSubspace C)))) ↔
        Function.Surjective W := by
    rw [dense_iff_closure_eq, hcl_eq, ← Set.range_eq_univ]
  rw [hdense_iff, ContinuousLinearMap.surjective_sqrtColOp_iff h1C hC0 (sub_add_cancel 1 C)]
  exact ⟨fun h ↦ by simpa only [sub_sub_cancel] using h.one_sub, fun h ↦ h.one_sub⟩

/-! ### Parallel sums `opParallelSum`, `formParallelSum`, `repparsum`, and `inter0` -/

private def opParallelSumSubmodule {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (A B : K →L[ℂ] K) :
    Submodule ℂ (WithLp 2 (K × K)) :=
  (LinearMap.range (WithLp.inlL 2 ℂ K K ∘L A.posSqrt +
    WithLp.inrL 2 ℂ K K ∘L B.posSqrt).toLinearMap).topologicalClosure

/-- Operator parallel sum `A : B` for nonnegative `A, B : K →L[ℂ] K` (`\label{parsum0}`,
`main.tex:1285-1291`). -/
def opParallelSum {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (A B : K →L[ℂ] K) (_hA : 0 ≤ A) (_hB : 0 ≤ B) : K →L[ℂ] K :=
  let J := WithLp.inlL 2 ℂ K K ∘L A.posSqrt
  let S := LinearMap.range (WithLp.inlL 2 ℂ K K ∘L A.posSqrt +
    WithLp.inrL 2 ℂ K K ∘L B.posSqrt).toLinearMap
  let M := opParallelSumSubmodule A B
  have : CompleteSpace ↥M := S.isClosed_topologicalClosure.completeSpace_coe
  J.adjoint ∘L (1 - M.starProjection) ∘L J

private lemma opParallelSum_apply {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (A B : K →L[ℂ] K) (hA : 0 ≤ A) (hB : 0 ≤ B) (φ : K) :
    let J := WithLp.inlL 2 ℂ K K ∘L A.posSqrt
    let S := LinearMap.range (WithLp.inlL 2 ℂ K K ∘L A.posSqrt +
      WithLp.inrL 2 ℂ K K ∘L B.posSqrt).toLinearMap
    let M := S.topologicalClosure
    have : CompleteSpace ↥M := S.isClosed_topologicalClosure.completeSpace_coe
    opParallelSum A B hA hB φ = J.adjoint ((1 - M.starProjection) (J φ)) := rfl

private lemma isNonneg_opParallelSum_priv {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (A B : K →L[ℂ] K) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    0 ≤ opParallelSum A B hA hB := by
  let J := WithLp.inlL 2 ℂ K K ∘L A.posSqrt
  let S := LinearMap.range (WithLp.inlL 2 ℂ K K ∘L A.posSqrt +
    WithLp.inrL 2 ℂ K K ∘L B.posSqrt).toLinearMap
  let M := opParallelSumSubmodule A B
  have : CompleteSpace ↥M := S.isClosed_topologicalClosure.completeSpace_coe
  have hP : IsStarProjection (1 - M.starProjection) :=
    (⟨M.isIdempotentElem_starProjection, isSelfAdjoint_starProjection M⟩ :
      IsStarProjection M.starProjection).one_sub
  exact nonneg_adjoint_comp_left J
    (ContinuousLinearMap.nonneg_iff_isPositive.mpr
      (ContinuousLinearMap.IsPositive.of_isStarProjection hP))

theorem isNonneg_opParallelSum {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (A B : K →L[ℂ] K) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    0 ≤ opParallelSum A B hA hB :=
  isNonneg_opParallelSum_priv A B hA hB

theorem isSelfAdjoint_opParallelSum {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (A B : K →L[ℂ] K) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    IsSelfAdjoint (opParallelSum A B hA hB) :=
  (ContinuousLinearMap.nonneg_iff_isPositive.mp (isNonneg_opParallelSum A B hA hB)).isSelfAdjoint

private lemma re_inner_opParallelSum_self_priv {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {A B : K →L[ℂ] K} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (φ : K) :
    RCLike.re ⟪opParallelSum A B hA hB φ, φ⟫_ℂ =
      sInf { r : ℝ | ∃ h : K, r = RCLike.re ⟪A (h + φ), h + φ⟫_ℂ + RCLike.re ⟪B h, h⟫_ℂ } := by
  let L := WithLp.inlL 2 ℂ K K ∘L A.posSqrt + WithLp.inrL 2 ℂ K K ∘L B.posSqrt
  let J := WithLp.inlL 2 ℂ K K ∘L A.posSqrt
  let S := LinearMap.range L.toLinearMap
  let M := S.topologicalClosure
  have : CompleteSpace ↥M := S.isClosed_topologicalClosure.completeSpace_coe
  have hP : IsStarProjection (1 - M.starProjection) :=
    (⟨M.isIdempotentElem_starProjection, isSelfAdjoint_starProjection M⟩ :
      IsStarProjection M.starProjection).one_sub
  have hlhs : RCLike.re ⟪opParallelSum A B hA hB φ, φ⟫_ℂ =
      ‖(1 - M.starProjection) (J φ)‖ ^ 2 := by
    rw [opParallelSum_apply, ContinuousLinearMap.adjoint_inner_left]
    have hsq : ⟪(1 - M.starProjection) (J φ), J φ⟫_ℂ =
        ⟪(1 - M.starProjection) (J φ), (1 - M.starProjection) (J φ)⟫_ℂ := by
      have hidem : (1 - M.starProjection) ((1 - M.starProjection) (J φ)) =
          (1 - M.starProjection) (J φ) :=
        congrArg (· (J φ)) hP.isIdempotentElem
      have hadj : (1 - M.starProjection).adjoint = 1 - M.starProjection := hP.isSelfAdjoint
      calc ⟪(1 - M.starProjection) (J φ), J φ⟫_ℂ
          = ⟪(1 - M.starProjection) ((1 - M.starProjection) (J φ)), J φ⟫_ℂ := by rw [hidem]
        _ = ⟪(1 - M.starProjection) (J φ), (1 - M.starProjection).adjoint (J φ)⟫_ℂ :=
          (ContinuousLinearMap.adjoint_inner_right _ _ _).symm
        _ = ⟪(1 - M.starProjection) (J φ), (1 - M.starProjection) (J φ)⟫_ℂ := by rw [hadj]
    rw [hsq, ← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]
  rw [hlhs, norm_sq_one_sub_starProjection_eq_sInf L.toLinearMap (J φ)]
  refine congrArg sInf (Set.ext fun r ↦ ?_)
  constructor <;> rintro ⟨h, rfl⟩ <;> refine ⟨h, ?_⟩
  · change ‖J φ + L h‖ ^ 2 = RCLike.re ⟪A (h + φ), h + φ⟫_ℂ + RCLike.re ⟪B h, h⟫_ℂ
    rw [WithLp.prod_norm_sq_eq_of_L2]
    have hf : (J φ + L h).fst = A.posSqrt (h + φ) := by
      simp [J, L, WithLp.inlL_apply, WithLp.inrL_apply, map_add, add_comm]
    have hs : (J φ + L h).snd = B.posSqrt h := by
      simp [J, L, WithLp.inlL_apply, WithLp.inrL_apply]
    rw [hf, hs, ContinuousLinearMap.norm_posSqrt_apply_sq hA,
      ContinuousLinearMap.norm_posSqrt_apply_sq hB]
  · change RCLike.re ⟪A (h + φ), h + φ⟫_ℂ + RCLike.re ⟪B h, h⟫_ℂ = ‖J φ + L h‖ ^ 2
    rw [WithLp.prod_norm_sq_eq_of_L2]
    have hf : (J φ + L h).fst = A.posSqrt (h + φ) := by
      simp [J, L, WithLp.inlL_apply, WithLp.inrL_apply, map_add, add_comm]
    have hs : (J φ + L h).snd = B.posSqrt h := by
      simp [J, L, WithLp.inlL_apply, WithLp.inrL_apply]
    rw [hf, hs, ContinuousLinearMap.norm_posSqrt_apply_sq hA,
      ContinuousLinearMap.norm_posSqrt_apply_sq hB]

/-- Infimum characterization `\label{parsum0}` of `opParallelSum` (`main.tex:1287-1290`). -/
theorem re_inner_opParallelSum_self {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {A B : K →L[ℂ] K} (hA : 0 ≤ A) (hB : 0 ≤ B) (φ : K) :
    RCLike.re ⟪opParallelSum A B hA hB φ, φ⟫_ℂ =
      sInf { r : ℝ | ∃ h : K, r = RCLike.re ⟪A (h + φ), h + φ⟫_ℂ + RCLike.re ⟪B h, h⟫_ℂ } :=
  re_inner_opParallelSum_self_priv hA hB φ

/-- Parallel sum identity `(1 - C) : C = (1 - C) ∘L C` for a nonnegative contraction `C`
(`main.tex:1384-1386`). -/
theorem opParallelSum_one_sub_self {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {C : K →L[ℂ] K} (hC0 : 0 ≤ C) (hC1 : ‖C‖ ≤ 1) :
    opParallelSum (1 - C) C (one_sub_nonneg_of_opNorm_le_one hC0 hC1) hC0 = (1 - C) ∘L C := by
  have h1C := one_sub_nonneg_of_opNorm_le_one hC0 hC1
  have hC_sa : IsSelfAdjoint C := (ContinuousLinearMap.nonneg_iff_isPositive.mp hC0).isSelfAdjoint
  have h1C_sa : IsSelfAdjoint (1 - C) :=
    (ContinuousLinearMap.nonneg_iff_isPositive.mp h1C).isSelfAdjoint
  have hcomm : (1 - C) ∘L C = C ∘L (1 - C) := by
    ext x
    change (1 - C) (C x) = C ((1 - C) x)
    simp [sub_apply, one_apply_eq_self, map_sub]
  have hprod_sa : IsSelfAdjoint ((1 - C) ∘L C) := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff', ContinuousLinearMap.adjoint_comp,
      hC_sa.adjoint_eq, h1C_sa.adjoint_eq, ← hcomm]
  have hre : ∀ φ : K, RCLike.re ⟪opParallelSum (1 - C) C h1C hC0 φ, φ⟫_ℂ =
      RCLike.re ⟪((1 - C) ∘L C) φ, φ⟫_ℂ := fun φ ↦ by
    rw [re_inner_opParallelSum_self h1C hC0 φ]
    have hid : ∀ h : K, RCLike.re ⟪(1 - C) (h + φ), h + φ⟫_ℂ + RCLike.re ⟪C h, h⟫_ℂ =
        ‖h + (1 - C) φ‖ ^ 2 + RCLike.re ⟪((1 - C) ∘L C) φ, φ⟫_ℂ := fun h ↦ by
      let w := h + (1 - C) φ
      have h1 : h = w - (1 - C) φ := by dsimp [w]; abel
      have h2 : h + φ = w + C φ := by
        dsimp [w]
        rw [sub_apply, one_apply_eq_self]
        abel
      have hc1 : C ((1 - C) φ) = (1 - C) (C φ) := by
        change (C ∘L (1 - C)) φ = ((1 - C) ∘L C) φ
        rw [← hcomm]
      have hid1 : ⟪(1 - C) (w + C φ), w + C φ⟫_ℂ + ⟪C (w - (1 - C) φ), w - (1 - C) φ⟫_ℂ =
          ⟪w, w⟫_ℂ + ⟪((1 - C) ∘L C) φ, φ⟫_ℂ := by
        have hcross1 : ⟪(1 - C) w, C φ⟫_ℂ = ⟪C w, (1 - C) φ⟫_ℂ := by
          rw [← ContinuousLinearMap.adjoint_inner_right, h1C_sa.adjoint_eq]
          change ⟪w, ((1 - C) ∘L C) φ⟫_ℂ = _
          rw [hcomm]
          change ⟪w, C ((1 - C) φ)⟫_ℂ = _
          rw [← ContinuousLinearMap.adjoint_inner_left, hC_sa.adjoint_eq]
        have hcross2 : ⟪(1 - C) (C φ), w⟫_ℂ = ⟪C ((1 - C) φ), w⟫_ℂ := by
          rw [hc1]
        have hdiag_t : ⟪(1 - C) (C φ), C φ⟫_ℂ + ⟪C ((1 - C) φ), (1 - C) φ⟫_ℂ =
            ⟪((1 - C) ∘L C) φ, φ⟫_ℂ := by
          have hsumφ : C φ + (1 - C) φ = φ := by
            rw [sub_apply, one_apply_eq_self]; abel
          rw [← hc1, ← inner_add_right, hsumφ, hc1]
          rfl
        have hw_sum : ⟪(1 - C) w, w⟫_ℂ + ⟪C w, w⟫_ℂ = ⟪w, w⟫_ℂ := by
          rw [← inner_add_left, sub_apply, one_apply_eq_self, sub_add_cancel]
        simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left,
          inner_sub_right]
        rw [hcross1, hcross2]
        linear_combination hw_sum + hdiag_t
      have hre_id := congrArg RCLike.re hid1
      change (⟪(1 - C) (w + C φ), w + C φ⟫_ℂ + ⟪C (w - (1 - C) φ), w - (1 - C) φ⟫_ℂ).re =
        (⟪w, w⟫_ℂ + ⟪((1 - C) ∘L C) φ, φ⟫_ℂ).re at hre_id
      rw [Complex.add_re, Complex.add_re, ← h1, ← h2] at hre_id
      dsimp only [w] at hre_id
      change RCLike.re ⟪(1 - C) (h + φ), h + φ⟫_ℂ + RCLike.re ⟪C h, h⟫_ℂ =
          RCLike.re ⟪h + (1 - C) φ, h + (1 - C) φ⟫_ℂ + RCLike.re ⟪((1 - C) ∘L C) φ, φ⟫_ℂ
        at hre_id
      rwa [← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)] at hre_id
    have hne : { r : ℝ | ∃ h : K,
        r = RCLike.re ⟪(1 - C) (h + φ), h + φ⟫_ℂ + RCLike.re ⟪C h, h⟫_ℂ }.Nonempty :=
      ⟨_, 0, rfl⟩
    apply le_antisymm
    · refine csInf_le ⟨RCLike.re ⟪((1 - C) ∘L C) φ, φ⟫_ℂ, ?_⟩ ⟨-((1 - C) φ), ?_⟩
      · rintro r ⟨h, rfl⟩; rw [hid h]; linarith [sq_nonneg ‖h + (1 - C) φ‖]
      · rw [hid]; simp
    · refine le_csInf hne ?_
      rintro r ⟨h, rfl⟩; rw [hid h]; linarith [sq_nonneg ‖h + (1 - C) φ‖]
  have heq_inner : ∀ φ : K, ⟪opParallelSum (1 - C) C h1C hC0 φ, φ⟫_ℂ =
      ⟪((1 - C) ∘L C) φ, φ⟫_ℂ := fun φ ↦ by
    apply Complex.ext (hre φ)
    have h1im : (⟪opParallelSum (1 - C) C h1C hC0 φ, φ⟫_ℂ).im = 0 := by
      have hm1 := (ContinuousLinearMap.nonneg_iff_isPositive.mp
        (isNonneg_opParallelSum (1 - C) C h1C hC0)).1 φ φ
      have hconj : ⟪opParallelSum (1 - C) C h1C hC0 φ, φ⟫_ℂ =
          starRingEnd ℂ ⟪opParallelSum (1 - C) C h1C hC0 φ, φ⟫_ℂ :=
        (hm1 : ⟪opParallelSum (1 - C) C h1C hC0 φ, φ⟫_ℂ =
          ⟪φ, opParallelSum (1 - C) C h1C hC0 φ⟫_ℂ).trans (inner_conj_symm _ _).symm
      have him := congrArg Complex.im hconj
      simp only [conj_im] at him
      linarith
    have h2im : (⟪((1 - C) ∘L C) φ, φ⟫_ℂ).im = 0 := by
      have hm2 := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hprod_sa φ φ
      have hconj : ⟪((1 - C) ∘L C) φ, φ⟫_ℂ = starRingEnd ℂ ⟪((1 - C) ∘L C) φ, φ⟫_ℂ :=
        (hm2 : ⟪((1 - C) ∘L C) φ, φ⟫_ℂ = ⟪φ, ((1 - C) ∘L C) φ⟫_ℂ).trans
          (inner_conj_symm _ _).symm
      have him := congrArg Complex.im hconj
      simp only [conj_im] at him
      linarith
    rw [h1im, h2im]
  exact ContinuousLinearMap.coe_injective ((ext_inner_map _ _).mp heq_inner)

private def formParallelSumL {K₁ K₂ : Type*}
    [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁]
    [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂]
    (h₁ h₂ : SesquilinearForm H) (hdom : h₁.domain = h₂.domain)
    (Q₁ : H →ₗ.[ℂ] K₁) (Q₂ : H →ₗ.[ℂ] K₂)
    (hdom₁ : Q₁.domain = h₁.domain) (hdom₂ : Q₂.domain = h₂.domain) :
    h₁.domain →ₗ[ℂ] WithLp 2 (K₁ × K₂) where
  toFun ψ := WithLp.toLp 2
    (Q₁ ⟨ψ.1, hdom₁.symm.le ψ.2⟩, Q₂ ⟨ψ.1, hdom₂.symm.le (hdom.le ψ.2)⟩)
  map_add' φ ψ := by
    apply WithLp.ofLp_injective 2
    ext1
    · change Q₁ ⟨(φ + ψ).1, _⟩ = Q₁ ⟨φ.1, _⟩ + Q₁ ⟨ψ.1, _⟩
      exact Q₁.map_add ⟨φ.1, hdom₁.symm.le φ.2⟩ ⟨ψ.1, hdom₁.symm.le ψ.2⟩
    · change Q₂ ⟨(φ + ψ).1, _⟩ = Q₂ ⟨φ.1, _⟩ + Q₂ ⟨ψ.1, _⟩
      exact Q₂.map_add ⟨φ.1, hdom₂.symm.le (hdom.le φ.2)⟩ ⟨ψ.1, hdom₂.symm.le (hdom.le ψ.2)⟩
  map_smul' a φ := by
    apply WithLp.ofLp_injective 2
    ext1
    · change Q₁ ⟨(a • φ).1, _⟩ = a • Q₁ ⟨φ.1, _⟩
      exact Q₁.map_smul a ⟨φ.1, hdom₁.symm.le φ.2⟩
    · change Q₂ ⟨(a • φ).1, _⟩ = a • Q₂ ⟨φ.1, _⟩
      exact Q₂.map_smul a ⟨φ.1, hdom₂.symm.le (hdom.le φ.2)⟩

private def formParallelSumQ {K₁ K₂ : Type*}
    [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁]
    [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂]
    (h₁ h₂ : SesquilinearForm H) (hdom : h₁.domain = h₂.domain)
    (Q₁ : H →ₗ.[ℂ] K₁) (Q₂ : H →ₗ.[ℂ] K₂)
    (hdom₁ : Q₁.domain = h₁.domain) (hdom₂ : Q₂.domain = h₂.domain) :
    H →ₗ.[ℂ] WithLp 2 (K₁ × K₂) :=
  let L := formParallelSumL h₁ h₂ hdom Q₁ Q₂ hdom₁ hdom₂
  let M : Submodule ℂ (WithLp 2 (K₁ × K₂)) := (LinearMap.range L).topologicalClosure
  let _ : CompleteSpace ↥M := (LinearMap.range L).isClosed_topologicalClosure.completeSpace_coe
  { domain := h₁.domain
    toFun :=
      { toFun := fun φ ↦ (1 - M.starProjection)
          (WithLp.toLp 2 (Q₁ ⟨φ.1, hdom₁.symm.le φ.2⟩, 0))
        map_add' := fun φ ψ ↦ by
          rw [← map_add]
          congr 1
          apply WithLp.ofLp_injective 2
          ext1
          · exact Q₁.map_add ⟨φ.1, hdom₁.symm.le φ.2⟩ ⟨ψ.1, hdom₁.symm.le ψ.2⟩
          · simp
        map_smul' := fun a φ ↦ by
          rw [← map_smul, RingHom.id_apply]
          congr 1
          apply WithLp.ofLp_injective 2
          ext1
          · exact Q₁.map_smul a ⟨φ.1, hdom₁.symm.le φ.2⟩
          · simp } }

private lemma formParallelSumWithRep_spec {K₁ K₂ : Type*}
    [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁]
    [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂]
    (h₁ h₂ : SesquilinearForm H) (hdom : h₁.domain = h₂.domain)
    {Q₁ : H →ₗ.[ℂ] K₁} {Q₂ : H →ₗ.[ℂ] K₂}
    (hQ₁ : IsRepresentingMap h₁ 0 Q₁) (hQ₂ : IsRepresentingMap h₂ 0 Q₂) :
    let Qpar := formParallelSumQ h₁ h₂ hdom Q₁ Q₂ hQ₁.domain_eq hQ₂.domain_eq
    let t := formOfRep 0 Qpar
    t.domain = h₁.domain ∧ t.IsNonnegative ∧
      ∀ φ : h₁.domain, ∀ hmem : (φ : H) ∈ t.domain,
        (t.diag ⟨φ.1, hmem⟩).re = sInf { r : ℝ | ∃ ψ : h₁.domain,
          r = (h₁.diag (ψ + φ)).re + (h₂.diag ⟨ψ.1, hdom.le ψ.2⟩).re } := by
  intro Qpar t
  refine ⟨rfl, isNonnegative_formOfRep _, fun φ hmem ↦ ?_⟩
  let L := formParallelSumL h₁ h₂ hdom Q₁ Q₂ hQ₁.domain_eq hQ₂.domain_eq
  let M : Submodule ℂ (WithLp 2 (K₁ × K₂)) := (LinearMap.range L).topologicalClosure
  have : CompleteSpace ↥M := (LinearMap.range L).isClosed_topologicalClosure.completeSpace_coe
  have hdiag_t : (t.diag ⟨φ.1, hmem⟩).re =
      ‖(1 - M.starProjection)
        (WithLp.toLp 2 (Q₁ ⟨φ.1, hQ₁.domain_eq.symm.le φ.2⟩, (0 : K₂)))‖ ^ 2 := by
    have hre := congrArg Complex.re (formOfRep_diag 0 Qpar ⟨φ.1, hmem⟩)
    rw [Complex.ofReal_re, zero_mul, zero_add] at hre
    exact hre
  rw [hdiag_t, norm_sq_one_sub_starProjection_eq_sInf L
    (WithLp.toLp 2 (Q₁ ⟨φ.1, hQ₁.domain_eq.symm.le φ.2⟩, (0 : K₂)))]
  refine congrArg sInf (Set.ext fun r ↦ ?_)
  have hpt : ∀ ψ : h₁.domain,
      ‖WithLp.toLp 2 (Q₁ ⟨φ.1, hQ₁.domain_eq.symm.le φ.2⟩, (0 : K₂)) + L ψ‖ ^ 2 =
        (h₁.diag (ψ + φ)).re + (h₂.diag ⟨ψ.1, hdom.le ψ.2⟩).re := fun ψ ↦ by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    have h1 : ‖(WithLp.toLp 2 (Q₁ ⟨φ.1, hQ₁.domain_eq.symm.le φ.2⟩, (0 : K₂)) + L ψ).fst‖ ^ 2 =
        (h₁.diag (ψ + φ)).re := by
      have hfst :
          (WithLp.toLp 2 (Q₁ ⟨φ.1, hQ₁.domain_eq.symm.le φ.2⟩, (0 : K₂)) + L ψ).fst =
            Q₁ ⟨(ψ + φ).1, hQ₁.domain_eq.symm.le (ψ + φ).2⟩ := by
        change Q₁ ⟨φ.1, _⟩ + Q₁ ⟨ψ.1, _⟩ = Q₁ ⟨(ψ + φ).1, _⟩
        rw [add_comm, ← Q₁.map_add]
        rfl
      rw [hfst]
      have hd1 := congrArg Complex.re
        (hQ₁.diag_eq ⟨(ψ + φ).1, hQ₁.domain_eq.symm.le (ψ + φ).2⟩)
      simp only [zero_mul, zero_add, Complex.ofReal_re] at hd1
      exact (congrArg Complex.re (diag_eq_of_eq rfl (ψ + φ).2 _)).trans hd1 |>.symm
    have h2 : ‖(WithLp.toLp 2 (Q₁ ⟨φ.1, hQ₁.domain_eq.symm.le φ.2⟩, (0 : K₂)) + L ψ).snd‖ ^ 2 =
        (h₂.diag ⟨ψ.1, hdom.le ψ.2⟩).re := by
      have hsnd :
          (WithLp.toLp 2 (Q₁ ⟨φ.1, hQ₁.domain_eq.symm.le φ.2⟩, (0 : K₂)) + L ψ).snd =
            Q₂ ⟨ψ.1, hQ₂.domain_eq.symm.le (hdom.le ψ.2)⟩ := by
        simp [L, formParallelSumL]
      rw [hsnd]
      have hd2 := congrArg Complex.re
        (hQ₂.diag_eq ⟨ψ.1, hQ₂.domain_eq.symm.le (hdom.le ψ.2)⟩)
      simp only [zero_mul, zero_add, Complex.ofReal_re] at hd2
      exact (congrArg Complex.re (diag_eq_of_eq rfl (hdom.le ψ.2) _)).trans hd2 |>.symm
    rw [h1, h2]
  constructor <;> rintro ⟨ψ, rfl⟩ <;> exact ⟨ψ, (hpt ψ).symm ▸ rfl⟩

private lemma exists_formParallelSum (h₁ h₂ : SesquilinearForm H)
    (hh₁ : h₁.IsNonnegative) (hh₂ : h₂.IsNonnegative) (hdom : h₁.domain = h₂.domain) :
    ∃ t : SesquilinearForm H, t.domain = h₁.domain ∧ t.IsNonnegative ∧
      ∀ φ : h₁.domain, ∀ hmem : (φ : H) ∈ t.domain,
        (t.diag ⟨φ.1, hmem⟩).re = sInf { r : ℝ | ∃ ψ : h₁.domain,
          r = (h₁.diag (ψ + φ)).re + (h₂.diag ⟨ψ.1, hdom.le ψ.2⟩).re } := by
  obtain ⟨K₁, _, _, _, Q₁, hQ₁⟩ :=
    exists_minimalRepresentingMap h₁ ((SesquilinearForm.isNonnegative_def h₁).mp hh₁)
  obtain ⟨K₂, _, _, _, Q₂, hQ₂⟩ :=
    exists_minimalRepresentingMap h₂ ((SesquilinearForm.isNonnegative_def h₂).mp hh₂)
  exact ⟨_, formParallelSumWithRep_spec h₁ h₂ hdom hQ₁.isRepresentingMap hQ₂.isRepresentingMap⟩

/-- Parallel sum `h₁ : h₂` of nonnegative forms `h₁, h₂` with equal domains (`\label{parsum}`,
`main.tex:1276-1284`). -/
def formParallelSum (h₁ h₂ : SesquilinearForm H)
    (hh₁ : h₁.IsNonnegative) (hh₂ : h₂.IsNonnegative) (hdom : h₁.domain = h₂.domain) :
    SesquilinearForm H :=
  (exists_formParallelSum h₁ h₂ hh₁ hh₂ hdom).choose

private lemma formParallelSum_core_spec (h₁ h₂ : SesquilinearForm H)
    (hh₁ : h₁.IsNonnegative) (hh₂ : h₂.IsNonnegative) (hdom : h₁.domain = h₂.domain) :
    (formParallelSum h₁ h₂ hh₁ hh₂ hdom).domain = h₁.domain ∧
      (formParallelSum h₁ h₂ hh₁ hh₂ hdom).IsNonnegative ∧
      ∀ φ : h₁.domain, ∀ hmem : (φ : H) ∈ (formParallelSum h₁ h₂ hh₁ hh₂ hdom).domain,
        ((formParallelSum h₁ h₂ hh₁ hh₂ hdom).diag ⟨φ.1, hmem⟩).re =
          sInf { r : ℝ | ∃ ψ : h₁.domain,
            r = (h₁.diag (ψ + φ)).re + (h₂.diag ⟨ψ.1, hdom.le ψ.2⟩).re } :=
  (exists_formParallelSum h₁ h₂ hh₁ hh₂ hdom).choose_spec

@[simp]
theorem formParallelSum_domain (h₁ h₂ : SesquilinearForm H)
    (hh₁ : h₁.IsNonnegative) (hh₂ : h₂.IsNonnegative) (hdom : h₁.domain = h₂.domain) :
    (formParallelSum h₁ h₂ hh₁ hh₂ hdom).domain = h₁.domain :=
  (formParallelSum_core_spec h₁ h₂ hh₁ hh₂ hdom).1

theorem isNonnegative_formParallelSum (h₁ h₂ : SesquilinearForm H)
    (hh₁ : h₁.IsNonnegative) (hh₂ : h₂.IsNonnegative) (hdom : h₁.domain = h₂.domain) :
    (formParallelSum h₁ h₂ hh₁ hh₂ hdom).IsNonnegative :=
  (formParallelSum_core_spec h₁ h₂ hh₁ hh₂ hdom).2.1

/-- Diagonal infimum formula `\label{parsum}` (`main.tex:1278-1282`). -/
theorem formParallelSum_diag_re (h₁ h₂ : SesquilinearForm H)
    (hh₁ : h₁.IsNonnegative) (hh₂ : h₂.IsNonnegative) (hdom : h₁.domain = h₂.domain)
    (φ : h₁.domain) :
    ((formParallelSum h₁ h₂ hh₁ hh₂ hdom).diag
        ⟨φ.1, (formParallelSum_domain h₁ h₂ hh₁ hh₂ hdom).symm.le φ.2⟩).re =
      sInf { r : ℝ | ∃ ψ : h₁.domain,
        r = (h₁.diag (ψ + φ)).re + (h₂.diag ⟨ψ.1, hdom.le ψ.2⟩).re } :=
  (formParallelSum_core_spec h₁ h₂ hh₁ hh₂ hdom).2.2 φ _

/-- `Proposition repparsum` (`\label{repparsum}`, `main.tex:1293-1310`):
if `Q` is minimal for `h = h₁ + h₂` with contraction `C`, then `h₁ : h₂` is represented by
`((1 - C) : C)^{1/2} Q`, i.e., `(h₁ : h₂)[φ, ψ] = (((1 - C) : C) Q φ, Q ψ)` (in Mathlib inner
product order, `⟪((1 - C) : C) (Q ψ), Q φ⟫_ℂ`). -/
theorem formParallelSum_eq_formOfRep {h h₁ h₂ : SesquilinearForm H} {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] {Q : H →ₗ.[ℂ] K}
    (hQ : IsMinimalRepresentingMap h 0 Q) {C : K →L[ℂ] K} (hC0 : 0 ≤ C) (hC1 : ‖C‖ ≤ 1)
    (hh₁ : h₁.IsNonnegative) (hh₂ : h₂.IsNonnegative) (hdom₁ : h₁.domain = h.domain)
    (hdom₂ : h₁.domain = h₂.domain)
    (h1eq : h₁ = formOfRep 0 ((1 - C).posSqrt.toLinearMap.compPMap Q))
    (h2eq : h₂ = formOfRep 0 (C.posSqrt.toLinearMap.compPMap Q)) :
    formParallelSum h₁ h₂ hh₁ hh₂ hdom₂ =
      formOfRep 0 ((opParallelSum (1 - C) C (one_sub_nonneg_of_opNorm_le_one hC0 hC1)
        hC0).posSqrt.toLinearMap.compPMap Q) := by
  have h1C := one_sub_nonneg_of_opNorm_le_one hC0 hC1
  have hpar_nn := isNonneg_opParallelSum (1 - C) C h1C hC0
  have hdom_Q : h₁.domain = Q.domain := hdom₁.trans hQ.isRepresentingMap.domain_eq.symm
  have hdom_eq : (formParallelSum h₁ h₂ hh₁ hh₂ hdom₂).domain =
      (formOfRep 0 ((opParallelSum (1 - C) C h1C hC0).posSqrt.toLinearMap.compPMap Q)).domain :=
    (formParallelSum_domain h₁ h₂ hh₁ hh₂ hdom₂).trans hdom_Q
  refine eq_of_isNonnegative_of_diag_re_eq
    (isNonnegative_formParallelSum h₁ h₂ hh₁ hh₂ hdom₂) (isNonnegative_formOfRep _)
    hdom_eq fun φ ↦ ?_
  have hφQ : (φ : H) ∈ Q.domain := φ.2
  let φQ : Q.domain := ⟨φ.1, hφQ⟩
  have hφ1 : (φ : H) ∈ h₁.domain := hdom_Q.symm.le hφQ
  have hdiag_lhs := formParallelSum_diag_re h₁ h₂ hh₁ hh₂ hdom₂ ⟨φ.1, hφ1⟩
  have hdiag_lhs' : ((formParallelSum h₁ h₂ hh₁ hh₂ hdom₂).diag
      ⟨φ.1, by rw [hdom_eq]; exact φ.2⟩).re =
      sInf { r : ℝ | ∃ ψ : h₁.domain,
        r = (h₁.diag (ψ + ⟨φ.1, hφ1⟩)).re + (h₂.diag ⟨ψ.1, hdom₂.le ψ.2⟩).re } := by
    convert hdiag_lhs using 2
  change _ = ((formOfRep 0
    ((opParallelSum (1 - C) C h1C hC0).posSqrt.toLinearMap.compPMap Q)).diag φQ).re
  rw [hdiag_lhs', diag_re_posSqrt_compPMap Q hpar_nn φQ,
    re_inner_opParallelSum_self h1C hC0 (Q φQ)]
  have hstep : ∀ ψ : h₁.domain,
      (h₁.diag (ψ + ⟨φ.1, hφ1⟩)).re + (h₂.diag ⟨ψ.1, hdom₂.le ψ.2⟩).re =
        RCLike.re ⟪(1 - C) (Q ⟨ψ.1, hdom_Q.le ψ.2⟩ + Q φQ),
          Q ⟨ψ.1, hdom_Q.le ψ.2⟩ + Q φQ⟫_ℂ +
          RCLike.re ⟪C (Q ⟨ψ.1, hdom_Q.le ψ.2⟩), Q ⟨ψ.1, hdom_Q.le ψ.2⟩⟫_ℂ := fun ψ ↦ by
    let ψQ : Q.domain := ⟨ψ.1, hdom_Q.le ψ.2⟩
    have hd1 : (h₁.diag (ψ + ⟨φ.1, hφ1⟩)).re =
        RCLike.re ⟪(1 - C) (Q ψQ + Q φQ), Q ψQ + Q φQ⟫_ℂ := by
      have heq1 := diag_re_posSqrt_compPMap Q h1C (ψQ + φQ)
      have heq_f := congrArg Complex.re
        (diag_eq_of_eq h1eq (ψ + ⟨φ.1, hφ1⟩).2 (ψQ + φQ).2)
      have hsub : (⟨(ψ + ⟨φ.1, hφ1⟩).1, (ψQ + φQ).2⟩ :
          (formOfRep 0 ((1 - C).posSqrt.toLinearMap.compPMap Q)).domain) = ψQ + φQ :=
        Subtype.ext rfl
      change (h₁.diag (ψ + ⟨φ.1, hφ1⟩)).re = RCLike.re ⟪(1 - C) (Q ψQ + Q φQ), Q ψQ + Q φQ⟫_ℂ
      rw [heq_f, hsub, heq1, Q.map_add]
    have hd2 : (h₂.diag ⟨ψ.1, hdom₂.le ψ.2⟩).re =
        RCLike.re ⟪C (Q ψQ), Q ψQ⟫_ℂ := by
      have heq2 := diag_re_posSqrt_compPMap Q hC0 ψQ
      have heq_f := congrArg Complex.re (diag_eq_of_eq h2eq (hdom₂.le ψ.2) ψQ.2)
      exact heq_f.trans heq2
    rw [hd1, hd2]
  have hne_g : { r : ℝ | ∃ g : K,
      r = RCLike.re ⟪(1 - C) (g + Q φQ), g + Q φQ⟫_ℂ + RCLike.re ⟪C g, g⟫_ℂ }.Nonempty :=
    ⟨_, 0, rfl⟩
  have hbdd : BddBelow { r : ℝ | ∃ g : K,
      r = RCLike.re ⟪(1 - C) (g + Q φQ), g + Q φQ⟫_ℂ + RCLike.re ⟪C g, g⟫_ℂ } :=
    ⟨0, by
      rintro r ⟨g, rfl⟩
      have h1pos : 0 ≤ RCLike.re ⟪(1 - C) (g + Q φQ), g + Q φQ⟫_ℂ :=
        (ContinuousLinearMap.nonneg_iff_isPositive.mp h1C).2 (g + Q φQ)
      have h2pos : 0 ≤ RCLike.re ⟪C g, g⟫_ℂ :=
        (ContinuousLinearMap.nonneg_iff_isPositive.mp hC0).2 g
      exact add_nonneg h1pos h2pos⟩
  apply le_antisymm
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hlt_inf :
        sInf { r : ℝ | ∃ g : K,
          r = RCLike.re ⟪(1 - C) (g + Q φQ), g + Q φQ⟫_ℂ + RCLike.re ⟪C g, g⟫_ℂ } <
        sInf { r : ℝ | ∃ g : K,
          r = RCLike.re ⟪(1 - C) (g + Q φQ), g + Q φQ⟫_ℂ + RCLike.re ⟪C g, g⟫_ℂ } + ε / 2 :=
      lt_add_of_pos_right _ (half_pos hε)
    obtain ⟨r, hr_mem, hr_lt⟩ := exists_lt_of_csInf_lt hne_g hlt_inf
    obtain ⟨g, rfl⟩ := hr_mem
    let F : K → ℝ := fun u ↦
      RCLike.re ⟪(1 - C) (u + Q φQ), u + Q φQ⟫_ℂ + RCLike.re ⟪C u, u⟫_ℂ
    have hF_cont : Continuous F := by fun_prop
    obtain ⟨δ, hδ, hδ_ball⟩ := Metric.continuousAt_iff.mp hF_cont.continuousAt (ε / 2)
      (half_pos hε)
    have hg_cl : g ∈ closure (LinearMap.range Q.toFun : Set K) := by
      rw [hQ.denseRange.closure_eq]; exact Set.mem_univ _
    obtain ⟨z, hz_mem, hz⟩ := Metric.mem_closure_iff.mp hg_cl δ hδ
    obtain ⟨ψQ, rfl⟩ := hz_mem
    have hFz := hδ_ball (by rw [dist_comm]; exact hz)
    have hF_lt : F (Q ψQ) <
        sInf { r : ℝ | ∃ g : K,
          r = RCLike.re ⟪(1 - C) (g + Q φQ), g + Q φQ⟫_ℂ + RCLike.re ⟪C g, g⟫_ℂ } + ε := by
      rw [Real.dist_eq, abs_lt] at hFz
      dsimp only [F] at hFz hr_lt ⊢
      simp only [LinearPMap.toFun_eq_coe] at hFz
      linarith
    have hbdd_form : BddBelow { r : ℝ | ∃ ψ : h₁.domain,
        r = (h₁.diag (ψ + ⟨φ.1, hφ1⟩)).re + (h₂.diag ⟨ψ.1, hdom₂.le ψ.2⟩).re } := by
      refine ⟨0, by
        rintro r ⟨ψ, rfl⟩
        rw [hstep ψ]
        have h1pos : 0 ≤ RCLike.re ⟪(1 - C) (Q ⟨ψ.1, hdom_Q.le ψ.2⟩ + Q φQ),
            Q ⟨ψ.1, hdom_Q.le ψ.2⟩ + Q φQ⟫_ℂ :=
          (ContinuousLinearMap.nonneg_iff_isPositive.mp h1C).2 _
        have h2pos : 0 ≤ RCLike.re ⟪C (Q ⟨ψ.1, hdom_Q.le ψ.2⟩), Q ⟨ψ.1, hdom_Q.le ψ.2⟩⟫_ℂ :=
          (ContinuousLinearMap.nonneg_iff_isPositive.mp hC0).2 _
        exact add_nonneg h1pos h2pos⟩
    have hinf_le : sInf { r : ℝ | ∃ ψ : h₁.domain,
        r = (h₁.diag (ψ + ⟨φ.1, hφ1⟩)).re + (h₂.diag ⟨ψ.1, hdom₂.le ψ.2⟩).re } ≤
        F (Q ψQ) := by
      refine csInf_le hbdd_form ⟨⟨ψQ.1, hdom_Q.symm.le ψQ.2⟩, ?_⟩
      exact (hstep ⟨ψQ.1, hdom_Q.symm.le ψQ.2⟩).symm
    exact hinf_le.trans hF_lt.le
  · exact le_csInf ⟨_, 0, rfl⟩ (by
      rintro r ⟨ψ, rfl⟩
      rw [hstep ψ]
      exact csInf_le hbdd ⟨Q ⟨ψ.1, hdom_Q.le ψ.2⟩, rfl⟩)

/-- Form-level representation formula `\label{ppaarr}` (`main.tex:1306-1309`). -/
theorem formParallelSum_form_eq_opParallelSum {h h₁ h₂ : SesquilinearForm H} {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] {Q : H →ₗ.[ℂ] K}
    (hQ : IsMinimalRepresentingMap h 0 Q) {C : K →L[ℂ] K} (hC0 : 0 ≤ C) (hC1 : ‖C‖ ≤ 1)
    (hh₁ : h₁.IsNonnegative) (hh₂ : h₂.IsNonnegative) (hdom₁ : h₁.domain = h.domain)
    (hdom₂ : h₁.domain = h₂.domain)
    (h1eq : h₁ = formOfRep 0 ((1 - C).posSqrt.toLinearMap.compPMap Q))
    (h2eq : h₂ = formOfRep 0 (C.posSqrt.toLinearMap.compPMap Q))
    (φ ψ : (formParallelSum h₁ h₂ hh₁ hh₂ hdom₂).domain) :
    (formParallelSum h₁ h₂ hh₁ hh₂ hdom₂).form φ ψ =
      ⟪opParallelSum (1 - C) C (one_sub_nonneg_of_opNorm_le_one hC0 hC1) hC0
        (Q ⟨ψ.1, (hdom₁.trans hQ.isRepresentingMap.domain_eq.symm).le
          ((formParallelSum_domain h₁ h₂ hh₁ hh₂ hdom₂).le ψ.2)⟩),
        Q ⟨φ.1, (hdom₁.trans hQ.isRepresentingMap.domain_eq.symm).le
          ((formParallelSum_domain h₁ h₂ hh₁ hh₂ hdom₂).le φ.2)⟩⟫_ℂ := by
  have h1C := one_sub_nonneg_of_opNorm_le_one hC0 hC1
  have hdom_Q : h₁.domain = Q.domain := hdom₁.trans hQ.isRepresentingMap.domain_eq.symm
  let φQ : Q.domain := ⟨φ.1, hdom_Q.le ((formParallelSum_domain h₁ h₂ hh₁ hh₂ hdom₂).le φ.2)⟩
  let ψQ : Q.domain := ⟨ψ.1, hdom_Q.le ((formParallelSum_domain h₁ h₂ hh₁ hh₂ hdom₂).le ψ.2)⟩
  have heq := formParallelSum_eq_formOfRep hQ hC0 hC1 hh₁ hh₂ hdom₁ hdom₂ h1eq h2eq
  have hpar := form_posSqrt_compPMap Q (isNonneg_opParallelSum (1 - C) C h1C hC0) φQ ψQ
  have hf : (formParallelSum h₁ h₂ hh₁ hh₂ hdom₂).form φ ψ =
      (formOfRep 0 ((opParallelSum (1 - C) C h1C hC0).posSqrt.toLinearMap.compPMap Q)).form
        φQ ψQ :=
    form_eq_of_eq heq φ.2 ψ.2 φQ.2 ψQ.2
  rw [hf, hpar]
  exact ((ContinuousLinearMap.nonneg_iff_isPositive.mp
    (isNonneg_opParallelSum (1 - C) C h1C hC0)).1 _ _).symm

/-- Mutual singularity of nonnegative forms `h₁` and `h₂` with equal domains:
`h₁ : h₂ = 0` (`main.tex:1364-1367`). -/
def IsMutuallySingular (h₁ h₂ : SesquilinearForm H)
    (hh₁ : h₁.IsNonnegative) (hh₂ : h₂.IsNonnegative) (hdom : h₁.domain = h₂.domain) : Prop :=
  ∀ φ ψ : (formParallelSum h₁ h₂ hh₁ hh₂ hdom).domain,
    (formParallelSum h₁ h₂ hh₁ hh₂ hdom).form φ ψ = 0

/-- `Corollary inter0` (`\label{inter0}`, `main.tex:1369-1388`): under `Proposition repparsum`,
`h₁` and `h₂` are mutually singular if and only if `C` is an orthogonal projection. -/
theorem isMutuallySingular_iff_isStarProjection {h h₁ h₂ : SesquilinearForm H} {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] {Q : H →ₗ.[ℂ] K}
    (hQ : IsMinimalRepresentingMap h 0 Q) {C : K →L[ℂ] K} (hC0 : 0 ≤ C) (hC1 : ‖C‖ ≤ 1)
    (hh₁ : h₁.IsNonnegative) (hh₂ : h₂.IsNonnegative) (hdom₁ : h₁.domain = h.domain)
    (hdom₂ : h₁.domain = h₂.domain)
    (h1eq : h₁ = formOfRep 0 ((1 - C).posSqrt.toLinearMap.compPMap Q))
    (h2eq : h₂ = formOfRep 0 (C.posSqrt.toLinearMap.compPMap Q)) :
    IsMutuallySingular h₁ h₂ hh₁ hh₂ hdom₂ ↔ IsStarProjection C := by
  have h1C := one_sub_nonneg_of_opNorm_le_one hC0 hC1
  have hdom_Q : h₁.domain = Q.domain := hdom₁.trans hQ.isRepresentingMap.domain_eq.symm
  have hC_sa : IsSelfAdjoint C := (ContinuousLinearMap.nonneg_iff_isPositive.mp hC0).isSelfAdjoint
  have hproj_iff : IsStarProjection C ↔ (1 - C) ∘L C = 0 := by
    constructor
    · intro hC
      ext x
      have hid' : C (C x) = C x := congrArg (· x) hC.isIdempotentElem
      simp [ContinuousLinearMap.comp_apply, sub_apply, one_apply_eq_self, hid']
    · intro hcomp
      refine ⟨?_, hC_sa⟩
      ext x
      have h0 : (1 - C) (C x) = 0 := congrArg (· x) hcomp
      rw [sub_apply, one_apply_eq_self, sub_eq_zero] at h0
      exact h0.symm
  rw [hproj_iff]
  constructor
  · intro hms
    have hinner0 : ∀ φ ψ : Q.domain, ⟪((1 - C) ∘L C) (Q ψ), Q φ⟫_ℂ = 0 := fun φ ψ ↦ by
      let φp : (formParallelSum h₁ h₂ hh₁ hh₂ hdom₂).domain :=
        ⟨φ.1, (formParallelSum_domain h₁ h₂ hh₁ hh₂ hdom₂).symm.le (hdom_Q.symm.le φ.2)⟩
      let ψp : (formParallelSum h₁ h₂ hh₁ hh₂ hdom₂).domain :=
        ⟨ψ.1, (formParallelSum_domain h₁ h₂ hh₁ hh₂ hdom₂).symm.le (hdom_Q.symm.le ψ.2)⟩
      have hform := formParallelSum_form_eq_opParallelSum hQ hC0 hC1 hh₁ hh₂ hdom₁ hdom₂
        h1eq h2eq φp ψp
      rw [opParallelSum_one_sub_self hC0 hC1] at hform
      exact hform.symm.trans (hms φp ψp)
    have hran : ∀ ψ : Q.domain, ((1 - C) ∘L C) (Q ψ) = 0 := fun ψ ↦ by
      have hcl : ((1 - C) ∘L C) (Q ψ) ∈ closure (LinearMap.range Q.toFun : Set K) := by
        rw [hQ.denseRange.closure_eq]; exact Set.mem_univ _
      obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp hcl
      have h0seq : Tendsto (fun n ↦ ⟪((1 - C) ∘L C) (Q ψ), u n⟫_ℂ) atTop (𝓝 0) :=
        tendsto_const_nhds.congr fun n ↦ by
          obtain ⟨φ, hφ⟩ := hu n
          have hφ' : Q φ = u n := hφ
          exact (hφ' ▸ hinner0 φ ψ).symm
      have hlim_in : Tendsto (fun n ↦ ⟪((1 - C) ∘L C) (Q ψ), u n⟫_ℂ) atTop
          (𝓝 ⟪((1 - C) ∘L C) (Q ψ), ((1 - C) ∘L C) (Q ψ)⟫_ℂ) :=
        (continuous_const.inner continuous_id).continuousAt.tendsto.comp hlim
      exact inner_self_eq_zero.mp (tendsto_nhds_unique hlim_in h0seq)
    exact eq_of_eqOn_denseRange_clm hQ.denseRange hran
  · intro hcomp φ ψ
    rw [formParallelSum_form_eq_opParallelSum hQ hC0 hC1 hh₁ hh₂ hdom₁ hdom₂ h1eq h2eq φ ψ,
      opParallelSum_one_sub_self hC0 hC1, hcomp]
    simp

end NonnegativeSums

end Papers.arxiv_2401_00584
