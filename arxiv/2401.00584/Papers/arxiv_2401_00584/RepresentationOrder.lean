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

public import Papers.arxiv_2401_00584.RepresentationTheorems
public import PaperLib.Analysis.UnboundedOperator.SpectralPowersComposition

/-!
# Converse Representation, Form Order Equivalence, and Regular-Part Theorem

Constructs the closed semibounded form `formOfRel A` associated with a semibounded self-adjoint
relation `A` via `(A_reg - c)^{1/2}` (`Lemma converse`), establishes the
bijection `t ↔ A_t` (`\label{converse}` and `main.tex:1965-1973`), proves the order equivalence
`t₁ ≤ t₂ ↔ Q₁ ≺_c Q₂ ↔ H₁ ≤ H₂`, and proves `Corollary closable` and `Theorem terelst`.

All theorems in this module use only the standard Lean axioms.

## Main declarations

* `Papers.arxiv_2401_00584.relRepSqrt`, `formOfRel`, `symFormRel_formOfRel`,
  `formOfRel_eq_of_le`, `formOfRel_symFormRel`: `Lemma converse` and the bijection `t ↔ A_t`.
* `Papers.arxiv_2401_00584.RelLeNonneg`, `RelLe`, `relLe_iff_formLe`,
  `formLe_tfae_of_isClosedForm`: relation order and equivalence `\label{equequ}`.
* `Papers.arxiv_2401_00584.closable_rep_theorem`: `Corollary closable`.
* `Papers.arxiv_2401_00584.terelst_rep`: `Theorem terelst`.

## Source correspondence

Corresponds to Section 6 of `arXiv:2401.00584` (`main.tex:1930-2100`).

## Formalization Notes

None in this module (`Lemma converse` states `m(t_A) = γ` with the sharp lower-bound condition
`IsGreatest {r | RelHasLowerBound A r} γ`, avoiding degenerate `⊥` lower-bound totalization).
-/

public section

noncomputable section

open Complex Filter Topology
open scoped ComplexConjugate InnerProductSpace LinearPMap

namespace Papers.arxiv_2401_00584

section RepresentationOrder

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-! ### `Lemma converse`: From semibounded self-adjoint relations to closed forms -/

private lemma mem_map_subtype_mem {W : Submodule ℂ H} {D : Submodule ℂ ↥W} {x : H}
    (hx : x ∈ D.map W.subtype) :
    ∃ hxW : x ∈ W, (⟨x, hxW⟩ : ↥W) ∈ D := by
  obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.mp hx
  have hxW : x ∈ W := hyx ▸ y.2
  have hy_eq : y = ⟨x, hxW⟩ := Subtype.ext hyx
  exact ⟨hxW, hy_eq ▸ hy⟩

private def relShiftOpPart [CompleteSpace H] (A : Submodule ℂ (H × H)) (hA : IsSelfAdjointRel A)
    (c : ℝ) : ↥A.relIndetᗮ →ₗ.[ℂ] ↥A.relIndetᗮ :=
  (relOpPart A hA).addBounded ((-c : ℂ) • (1 : ↥A.relIndetᗮ →L[ℂ] ↥A.relIndetᗮ))

private lemma isSelfAdjoint_relShiftOpPart [CompleteSpace H] (A : Submodule ℂ (H × H))
    (hA : IsSelfAdjointRel A) (c : ℝ) :
    let : CompleteSpace ↥A.relIndetᗮ := A.relIndet.isClosed_orthogonal.completeSpace_coe
    IsSelfAdjoint (relShiftOpPart A hA c) := by
  let : CompleteSpace ↥A.relIndetᗮ := A.relIndet.isClosed_orthogonal.completeSpace_coe
  refine LinearPMap.isSelfAdjoint_addBounded (isSelfAdjoint_relOpPart A hA) ?_
  simp [IsSelfAdjoint]

private lemma isNonnegative_relShiftOpPart [CompleteSpace H] (A : Submodule ℂ (H × H))
    (hA : IsSelfAdjointRel A) {γ : ℝ} (hγ : RelHasLowerBound A γ) (c : ℝ) (hc : c ≤ γ) :
    let : CompleteSpace ↥A.relIndetᗮ := A.relIndet.isClosed_orthogonal.completeSpace_coe
    (relShiftOpPart A hA c).IsNonnegative := by
  let : CompleteSpace ↥A.relIndetᗮ := A.relIndet.isClosed_orthogonal.completeSpace_coe
  rw [LinearPMap.isNonnegative_iff]
  intro ⟨x₀, hx₀⟩
  have hx : x₀ ∈ (relOpPart A hA).domain := by
    have h := hx₀
    dsimp [relShiftOpPart] at h
    rwa [LinearPMap.addBounded_domain] at h
  have him : (⟪x₀, x₀⟫_ℂ).im = 0 := inner_self_im (𝕜 := ℂ) _
  have hre : (⟪x₀, x₀⟫_ℂ).re = ‖x₀‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) _
  change 0 ≤ RCLike.re
    ⟪x₀, ((relOpPart A hA).addBounded ((-c : ℂ) • (1 : ↥A.relIndetᗮ →L[ℂ] ↥A.relIndetᗮ))
      ⟨x₀, hx₀⟩ : ↥A.relIndetᗮ)⟫_ℂ
  rw [LinearPMap.addBounded_apply, inner_add_right, smul_apply,
    one_apply_eq_self, inner_smul_right, RCLike.re_to_complex, Complex.add_re,
    Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.neg_im, Complex.ofReal_im,
    neg_zero, zero_mul, sub_zero, hre]
  have hlb := ((LinearPMap.hasLowerBound_def _ _).mp (hγ.relOpPart hA) ⟨x₀, hx⟩)
  rw [RCLike.re_to_complex] at hlb
  nlinarith

/-- The representing operator `φ ↦ (A_reg - c)^{1/2} φ` from `H` to `↥A.relIndetᗮ` induced by a
self-adjoint relation `A` with lower bound `γ` and a shift `c ≤ γ` (`main.tex:1936-1960`). -/
def relRepSqrt [CompleteSpace H] (A : Submodule ℂ (H × H)) (hA : IsSelfAdjointRel A)
    {γ : ℝ} (hγ : RelHasLowerBound A γ) (c : ℝ) (hc : c ≤ γ) :
    H →ₗ.[ℂ] ↥A.relIndetᗮ :=
  let W := A.relIndetᗮ
  let : CompleteSpace ↥W := A.relIndet.isClosed_orthogonal.completeSpace_coe
  let B := relShiftOpPart A hA c
  let S := B.rpow (isSelfAdjoint_relShiftOpPart A hA c)
    (isNonnegative_relShiftOpPart A hA hγ c hc) (1 / 2)
  { domain := S.domain.map W.subtype
    toFun :=
      { toFun := fun x ↦ S ⟨⟨x.1, (mem_map_subtype_mem x.2).1⟩, (mem_map_subtype_mem x.2).2⟩
        map_add' := fun x y ↦ by rw [← S.map_add]; congr 1
        map_smul' := fun a x ↦ by rw [← S.map_smul]; congr 1 } }

private lemma relRepSqrt_domain_eq [CompleteSpace H] (A : Submodule ℂ (H × H))
    (hA : IsSelfAdjointRel A) {γ : ℝ} (hγ : RelHasLowerBound A γ) (c : ℝ) (hc : c ≤ γ) :
    let : CompleteSpace ↥A.relIndetᗮ := A.relIndet.isClosed_orthogonal.completeSpace_coe
    (relRepSqrt A hA hγ c hc).domain =
      ((relShiftOpPart A hA c).rpow (isSelfAdjoint_relShiftOpPart A hA c)
        (isNonnegative_relShiftOpPart A hA hγ c hc) (1 / 2)).domain.map A.relIndetᗮ.subtype :=
  rfl

private lemma isClosed_relRepSqrt [CompleteSpace H] (A : Submodule ℂ (H × H))
    (hA : IsSelfAdjointRel A) {γ : ℝ} (hγ : RelHasLowerBound A γ) (c : ℝ) (hc : c ≤ γ) :
    (relRepSqrt A hA hγ c hc).IsClosed := by
  let W := A.relIndetᗮ
  let : CompleteSpace ↥W := A.relIndet.isClosed_orthogonal.completeSpace_coe
  let B := relShiftOpPart A hA c
  have hB_sa := isSelfAdjoint_relShiftOpPart A hA c
  have hB_nn := isNonnegative_relShiftOpPart A hA hγ c hc
  let S := B.rpow hB_sa hB_nn (1 / 2)
  have hS_sa : IsSelfAdjoint S := LinearPMap.isSelfAdjoint_rpow hB_sa hB_nn (1 / 2)
  have hS_cl : S.IsClosed := hS_sa.isClosed
  change IsClosed ((relRepSqrt A hA hγ c hc).graph : Set (H × ↥A.relIndetᗮ))
  rw [← closure_subset_iff_isClosed]
  rintro ⟨x, z⟩ hmem
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp hmem
  have huW : ∀ n, (u n).1 ∈ W := fun n ↦ by
    obtain ⟨y, hy1, _⟩ := (LinearPMap.mem_graph_iff _).mp (hu n)
    exact hy1 ▸ (mem_map_subtype_mem y.2).1
  have hxW : x ∈ W := A.relIndet.isClosed_orthogonal.mem_of_tendsto
    (continuous_fst.continuousAt.tendsto.comp hlim) (Eventually.of_forall huW)
  have hlim_S : Tendsto (fun n ↦ ((⟨(u n).1, huW n⟩ : ↥W), (u n).2)) atTop
      (𝓝 ((⟨x, hxW⟩ : ↥W), z)) :=
    (tendsto_subtype_rng.mpr (continuous_fst.continuousAt.tendsto.comp hlim)).prodMk_nhds
      (continuous_snd.continuousAt.tendsto.comp hlim)
  have hmem_S : ∀ n, ((⟨(u n).1, huW n⟩ : ↥W), (u n).2) ∈ S.graph := fun n ↦ by
    obtain ⟨y, hy1, hy2⟩ := (LinearPMap.mem_graph_iff _).mp (hu n)
    have hmy := mem_map_subtype_mem y.2
    have hyw : (⟨(u n).1, huW n⟩ : ↥W) = ⟨y.1, hmy.1⟩ := Subtype.ext hy1.symm
    refine (LinearPMap.mem_graph_iff S).mpr ⟨⟨⟨y.1, hmy.1⟩, hmy.2⟩, hyw.symm, ?_⟩
    exact hy2
  have hz_S : ((⟨x, hxW⟩ : ↥W), z) ∈ S.graph :=
    (hS_cl : IsClosed (S.graph : Set (↥W × ↥W))).mem_of_tendsto hlim_S (Eventually.of_forall hmem_S)
  obtain ⟨y₀, hy₀1, hy₀2⟩ := (LinearPMap.mem_graph_iff S).mp hz_S
  have hx_dom : x ∈ (relRepSqrt A hA hγ c hc).domain :=
    (Submodule.mem_map).mpr ⟨y₀.1, y₀.2, congrArg Subtype.val hy₀1⟩
  refine (LinearPMap.mem_graph_iff _).mpr ⟨⟨x, hx_dom⟩, rfl, ?_⟩
  rw [← hy₀2]
  change S ⟨⟨x, _⟩, _⟩ = S y₀
  congr 1
  exact Subtype.ext (Subtype.ext (congrArg Subtype.val hy₀1.symm))

/-- The closed semibounded form `t_A` associated with a semibounded self-adjoint relation `A`
(`Lemma converse`, `main.tex:1936-1951`). -/
def formOfRel [CompleteSpace H] (A : Submodule ℂ (H × H)) (hA : IsSelfAdjointRel A)
    {γ : ℝ} (hγ : RelHasLowerBound A γ) (c : ℝ) (hc : c ≤ γ) : SesquilinearForm H :=
  formOfRep c (relRepSqrt A hA hγ c hc)

theorem isRepresentingMap_formOfRel [CompleteSpace H] (A : Submodule ℂ (H × H))
    (hA : IsSelfAdjointRel A) {γ : ℝ} (hγ : RelHasLowerBound A γ) (c : ℝ) (hc : c ≤ γ) :
    IsRepresentingMap (formOfRel A hA hγ c hc) c (relRepSqrt A hA hγ c hc) :=
  isRepresentingMap_formOfRep c (relRepSqrt A hA hγ c hc)

theorem isClosedForm_formOfRel [CompleteSpace H] (A : Submodule ℂ (H × H))
    (hA : IsSelfAdjointRel A) {γ : ℝ} (hγ : RelHasLowerBound A γ) (c : ℝ) (hc : c ≤ γ) :
    IsClosedForm (formOfRel A hA hγ c hc) :=
  (isClosedForm_iff_isClosed (isRepresentingMap_formOfRel A hA hγ c hc)).mpr
    (isClosed_relRepSqrt A hA hγ c hc)

theorem formOfRel_pair_of_mem_relDom [CompleteSpace H] (A : Submodule ℂ (H × H))
    (hA : IsSelfAdjointRel A) {γ : ℝ} (hγ : RelHasLowerBound A γ) (c : ℝ) (hc : c ≤ γ)
    {φ φ' : H} (hφ : (φ, φ') ∈ A) :
    ∃ hdom : φ ∈ (formOfRel A hA hγ c hc).domain,
      ∀ ψ : (formOfRel A hA hγ c hc).domain,
        (formOfRel A hA hγ c hc).form ⟨φ, hdom⟩ ψ = ⟪(ψ : H), φ'⟫_ℂ := by
  let W := A.relIndetᗮ
  let : CompleteSpace ↥W := A.relIndet.isClosed_orthogonal.completeSpace_coe
  let B := relShiftOpPart A hA c
  have hB_sa := isSelfAdjoint_relShiftOpPart A hA c
  have hB_nn := isNonnegative_relShiftOpPart A hA hγ c hc
  let S := B.rpow hB_sa hB_nn (1 / 2)
  have hS_sa : IsSelfAdjoint S := LinearPMap.isSelfAdjoint_rpow hB_sa hB_nn (1 / 2)
  have hS_nn : S.IsNonnegative := LinearPMap.isNonnegative_rpow hB_sa hB_nn (1 / 2)
  have hrpow2 : S.rpow hS_sa hS_nn 2 = B := by
    change (B.rpow hB_sa hB_nn (1 / 2)).rpow hS_sa hS_nn 2 = B
    rw [LinearPMap.rpow_rpow hB_sa hB_nn (by norm_num) 2]
    norm_num
    exact LinearPMap.rpow_one hB_sa hB_nn
  have hφ_dom : φ ∈ A.relDom := Submodule.mem_relDom.mpr ⟨φ', hφ⟩
  have hφW : φ ∈ W := relDom_le_orthogonal_relIndet hA hφ_dom
  have hφop : (⟨φ, hφW⟩ : ↥W) ∈ (relOpPart A hA).domain :=
    (mem_relOpPart_domain_iff hA _).mpr hφ_dom
  have hφB : (⟨φ, hφW⟩ : ↥W) ∈ B.domain := by
    dsimp [B, relShiftOpPart]
    rw [LinearPMap.addBounded_domain]
    exact hφop
  have hφS2 : (⟨φ, hφW⟩ : ↥W) ∈ (S.rpow hS_sa hS_nn 2).domain := by
    rw [hrpow2]; exact hφB
  obtain ⟨hφS, hSφS⟩ := (LinearPMap.mem_rpow_two_domain_iff hS_sa hS_nn _).mp hφS2
  have hS2_eq : S ⟨S ⟨⟨φ, hφW⟩, hφS⟩, hSφS⟩ = B ⟨⟨φ, hφW⟩, hφB⟩ := by
    have h := LinearPMap.rpow_two_apply hS_sa hS_nn hφS hSφS
    have hfn : ∀ (T : ↥W →ₗ.[ℂ] ↥W) (heq : T = B) (ht : (⟨φ, hφW⟩ : ↥W) ∈ T.domain),
        T ⟨⟨φ, hφW⟩, ht⟩ = B ⟨⟨φ, hφW⟩, hφB⟩ := by
      rintro T rfl ht; rfl
    exact h.symm.trans (hfn _ hrpow2 _)
  have hdom : φ ∈ (formOfRel A hA hγ c hc).domain :=
    (Submodule.mem_map).mpr ⟨⟨φ, hφW⟩, hφS, rfl⟩
  refine ⟨hdom, fun ψ ↦ ?_⟩
  obtain ⟨yψ, hyψS, hyψ⟩ := (Submodule.mem_map).mp ψ.2
  have hsym := hS_sa.isFormalAdjoint ⟨yψ, hyψS⟩ ⟨S ⟨⟨φ, hφW⟩, hφS⟩, hSφS⟩
  have hinner : ⟪S ⟨yψ, hyψS⟩, S ⟨⟨φ, hφW⟩, hφS⟩⟫_ℂ = ⟪yψ, B ⟨⟨φ, hφW⟩, hφB⟩⟫_ℂ := by
    rw [← hS2_eq]
    exact hsym
  have hB_apply : B ⟨⟨φ, hφW⟩, hφB⟩ =
      relOpPart A hA ⟨⟨φ, hφW⟩, hφop⟩ + (-c : ℂ) • (⟨φ, hφW⟩ : ↥W) :=
    LinearPMap.addBounded_apply _ _ _
  have hop_inner := relOpPart_inner_eq hA hφ (ψ := yψ)
  change (c : ℂ) * ⟪(ψ : H), φ⟫_ℂ + ⟪relRepSqrt A hA hγ c hc ψ,
      relRepSqrt A hA hγ c hc ⟨φ, hdom⟩⟫_ℂ = ⟪(ψ : H), φ'⟫_ℂ
  have hψ1 : relRepSqrt A hA hγ c hc ψ = S ⟨yψ, hyψS⟩ := by
    change S _ = S ⟨yψ, hyψS⟩
    congr 1
    exact Subtype.ext (Subtype.ext hyψ.symm)
  have hφ1 : relRepSqrt A hA hγ c hc ⟨φ, hdom⟩ = S ⟨⟨φ, hφW⟩, hφS⟩ := by
    change S _ = S ⟨⟨φ, hφW⟩, hφS⟩
    congr 1
  rw [hψ1, hφ1, hinner, hB_apply, inner_add_right, inner_smul_right]
  have hy_sub : (yψ : H) = (ψ : H) := hyψ
  have hy_in : ⟪yψ, (⟨φ, hφW⟩ : ↥W)⟫_ℂ = ⟪(ψ : H), φ⟫_ℂ := by rw [← hy_sub]; rfl
  have hy_op : ⟪yψ, relOpPart A hA ⟨⟨φ, hφW⟩, hφop⟩⟫_ℂ = ⟪(ψ : H), φ'⟫_ℂ := by
    change ⟪(yψ : H), ((relOpPart A hA ⟨⟨φ, hφW⟩, hφop⟩ : ↥W) : H)⟫_ℂ = ⟪(ψ : H), φ'⟫_ℂ
    rw [← hy_sub]
    exact hop_inner
  rw [hy_in, hy_op]
  ring

/-- The unique self-adjoint relation associated with `formOfRel A hA hγ c hc` is `A`
(`Lemma converse`, `main.tex:1950`). -/
theorem symFormRel_formOfRel [CompleteSpace H] (A : Submodule ℂ (H × H))
    (hA : IsSelfAdjointRel A) {γ : ℝ} (hγ : RelHasLowerBound A γ) (c : ℝ) (hc : c ≤ γ) :
    symFormRel (formOfRel A hA hγ c hc) = A := by
  have hrep := isRepresentingMap_formOfRel A hA hγ c hc
  have hcl := isClosedForm_formOfRel A hA hγ c hc
  have hfried := friedrichs_rep_theorem.{u, u} (formOfRel A hA hγ c hc) hrep.isSemibounded hcl
  refine (hfried.2.2.2.2.1 A hA ?_ ?_).symm
  · intro φ hφ
    obtain ⟨φ', hφ'⟩ := Submodule.mem_relDom.mp hφ
    exact (formOfRel_pair_of_mem_relDom A hA hγ c hc hφ').1
  · intro ⟨φ, φ'⟩ hφ
    exact formOfRel_pair_of_mem_relDom A hA hγ c hc hφ

private lemma relHasCore_dom_of_isClosed_representingMap [CompleteSpace H]
    {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {Q : H →ₗ.[ℂ] K} (hQ_cl : Q.IsClosed) :
    Q.HasCore (Q.graph.relComp Q.graph.adjoint).relDom := by
  let S₀ := Q.graph.relComp Q.graph.adjoint
  have hdom_le : S₀.relDom ≤ Q.domain := fun x hxy ↦ by
    obtain ⟨y, hy⟩ := Submodule.mem_relDom.mp hxy
    obtain ⟨g, hxg, _⟩ := Submodule.mem_relComp.mp hy
    obtain ⟨z, hz1, _⟩ := (LinearPMap.mem_graph_iff Q).mp hxg
    have hz1' : (z : H) = x := hz1
    exact hz1' ▸ z.2
  have hsurj : ∀ φ : H, ∃ u : H, (u, φ - u) ∈ S₀ := by
    intro φ
    obtain ⟨u, hu⟩ := surjective_add_one_relComp_topologicalClosure_adjoint Q.graph φ
    rw [hQ_cl.submodule_topologicalClosure_eq] at hu
    exact ⟨u, hu⟩
  have hdom_restr_le : Q.domRestrict S₀.relDom ≤ Q := LinearPMap.domRestrict_le
  have hdom_clos : (Q.domRestrict S₀.relDom).IsClosable :=
    hQ_cl.isClosable.leIsClosable hdom_restr_le
  have heq : (Q.domRestrict S₀.relDom).closure = Q := by
    apply LinearPMap.eq_of_eq_graph
    refine le_antisymm ?_ ?_
    · rw [← hdom_clos.graph_closure_eq_closure_graph]
      refine Submodule.topologicalClosure_minimal _ ?_ hQ_cl
      rintro ⟨x, y⟩ hxy
      obtain ⟨z, hz1, hz2⟩ := (LinearPMap.mem_graph_iff _).mp hxy
      exact (LinearPMap.mem_graph_iff Q).mpr ⟨⟨z.1, z.2.2⟩, hz1, hz2⟩
    · let e : WithLp 2 (H × K) ≃L[ℂ] H × K := WithLp.prodContinuousLinearEquiv 2 ℂ H K
      let W₂ : Submodule ℂ (WithLp 2 (H × K)) := Q.graph.comap e.toLinearMap
      have hW₂_cl : IsClosed (W₂ : Set (WithLp 2 (H × K))) :=
        (hQ_cl : IsClosed (Q.graph : Set (H × K))).preimage e.continuous
      let : CompleteSpace ↥W₂ := hW₂_cl.completeSpace_coe
      let G₂ : Submodule ℂ ↥W₂ :=
        (Q.domRestrict S₀.relDom).closure.graph.comap (e.toLinearMap.comp W₂.subtype)
      have hG₂_cl : IsClosed (G₂ : Set ↥W₂) := by
        have hcl_cl : IsClosed ((Q.domRestrict S₀.relDom).closure.graph : Set (H × K)) :=
          hdom_clos.closure_isClosed
        exact hcl_cl.preimage (e.continuous.comp continuous_subtype_val)
      let : CompleteSpace ↥G₂ := hG₂_cl.completeSpace_coe
      have : G₂.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace _
      have hG₂_top : G₂ = ⊤ := by
        rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
        intro ⟨w, hw⟩ hmem_orth
        have hwQ : ∃ hw1 : w.fst ∈ Q.domain, Q ⟨w.fst, hw1⟩ = w.snd := by
          obtain ⟨z, hz1, hz2⟩ := (LinearPMap.mem_graph_iff Q).mp hw
          have hz1' : (z : H) = w.fst := hz1
          have hz2' : Q z = w.snd := hz2
          have hw1 : w.fst ∈ Q.domain := hz1' ▸ z.2
          exact ⟨hw1, by rw [← hz2']; congr 1; exact Subtype.ext hz1'.symm⟩
        obtain ⟨hw1, hw2⟩ := hwQ
        have hinner0 : ∀ y : H, ∀ hy : y ∈ S₀.relDom,
            ⟪y, w.fst⟫_ℂ + ⟪Q ⟨y, hdom_le hy⟩, w.snd⟫_ℂ = 0 := fun y hy ↦ by
          have hy_dom : y ∈ (Q.domRestrict S₀.relDom).domain := ⟨hy, hdom_le hy⟩
          have hle := (Q.domRestrict S₀.relDom).le_closure
          have hy_mem : (y, Q ⟨y, hdom_le hy⟩) ∈ (Q.domRestrict S₀.relDom).closure.graph :=
            (LinearPMap.mem_graph_iff _).mpr
              ⟨⟨y, hle.1 hy_dom⟩, rfl, (hle.2 (x := ⟨y, hy_dom⟩) rfl).symm⟩
          let yw : ↥W₂ := ⟨WithLp.toLp 2 (y, Q ⟨y, hdom_le hy⟩),
            (LinearPMap.mem_graph_iff Q).mpr ⟨⟨y, hdom_le hy⟩, rfl, rfl⟩⟩
          have horth := (Submodule.mem_orthogonal G₂ ⟨w, hw⟩).mp hmem_orth yw hy_mem
          rw [Submodule.coe_inner, WithLp.prod_inner_apply] at horth
          exact horth
        obtain ⟨u, hu⟩ := hsurj w.fst
        obtain ⟨g, hug, hg_adj⟩ := Submodule.mem_relComp.mp hu
        have hu_dom : u ∈ S₀.relDom := Submodule.mem_relDom.mpr ⟨w.fst - u, hu⟩
        have hug_eq : Q ⟨u, hdom_le hu_dom⟩ = g := by
          obtain ⟨z, hz1, hz2⟩ := (LinearPMap.mem_graph_iff Q).mp hug
          have hz1' : (z : H) = u := hz1
          have hz2' : Q z = g := hz2
          rw [← hz2']; congr 1; exact Subtype.ext hz1'.symm
        have hadj := (Submodule.mem_adjoint_iff Q.graph (g, w.fst - u)).mp hg_adj
          w.fst w.snd hw
        have hadj' : ⟪Q ⟨u, hdom_le hu_dom⟩, w.snd⟫_ℂ = ⟪w.fst - u, w.fst⟫_ℂ := by
          have h1 : ⟪w.snd, g⟫_ℂ = ⟪w.fst, w.fst - u⟫_ℂ := sub_eq_zero.mp hadj
          have h2 := congrArg (starRingEnd ℂ) h1
          simp only [inner_conj_symm] at h2
          rw [hug_eq]
          exact h2
        have h0 := hinner0 u hu_dom
        rw [hadj', inner_sub_left] at h0
        have hw_fst0 : w.fst = 0 := inner_self_eq_zero.mp (by linear_combination h0)
        have hw_snd0 : w.snd = 0 := by
          rw [← hw2]
          have : (⟨w.fst, hw1⟩ : Q.domain) = 0 := Subtype.ext hw_fst0
          rw [this, Q.map_zero]
        apply Subtype.ext
        apply WithLp.ofLp_injective 2
        ext1 <;> [exact hw_fst0; exact hw_snd0]
      intro ⟨x, z⟩ hxz
      have h1 : (⟨WithLp.toLp 2 (x, z), hxz⟩ : ↥W₂) ∈ G₂ := by rw [hG₂_top]; trivial
      exact h1
  exact ⟨hdom_le, heq⟩

theorem isFormCore_relDom_of_isClosedForm [CompleteSpace H] {t : SesquilinearForm H}
    (ht : t.IsSemibounded) (hcl : IsClosedForm t) :
    IsFormCore t ht hcl (symFormRel t).relDom := by
  obtain ⟨c, hc⟩ := (SesquilinearForm.isSemibounded_def t).mp ht
  obtain ⟨K, _, _, _, Q, hQ⟩ := exists_minimalRepresentingMap t hc
  have hQ_cl : Q.IsClosed := (isClosedForm_iff_isClosed hQ.isRepresentingMap).mp hcl
  have hcore := relHasCore_dom_of_isClosed_representingMap hQ_cl
  rw [← relDom_relShiftAdd (Q.graph.relComp Q.graph.adjoint) c,
    ← symFormRel_eq_relShiftAdd hQ.isRepresentingMap] at hcore
  exact (isFormCore_iff_hasCore ht hcl hQ.isRepresentingMap _).mpr hcore

private lemma formClosure_congr_eq {u₁ u₂ : SesquilinearForm H} (hu : u₁ = u₂)
    (hs₁ : u₁.IsSemibounded) (hc₁ : IsClosableForm u₁)
    (hs₂ : u₂.IsSemibounded) (hc₂ : IsClosableForm u₂) :
    formClosure u₁ hs₁ hc₁ = formClosure u₂ hs₂ hc₂ := by
  subst hu
  rfl

/-- Independence of `c ≤ γ` in `Lemma converse` (`main.tex:1949`):
`formOfRel A hA hγ c₁ hc₁ = formOfRel A hA hγ c₂ hc₂`. -/
theorem formOfRel_eq_of_le [CompleteSpace H] (A : Submodule ℂ (H × H))
    (hA : IsSelfAdjointRel A) {γ : ℝ} (hγ : RelHasLowerBound A γ)
    {c₁ c₂ : ℝ} (hc₁ : c₁ ≤ γ) (hc₂ : c₂ ≤ γ) :
    formOfRel A hA hγ c₁ hc₁ = formOfRel A hA hγ c₂ hc₂ := by
  let t₁ := formOfRel A hA hγ c₁ hc₁
  let t₂ := formOfRel A hA hγ c₂ hc₂
  have hsem₁ := (isRepresentingMap_formOfRel A hA hγ c₁ hc₁).isSemibounded
  have hsem₂ := (isRepresentingMap_formOfRel A hA hγ c₂ hc₂).isSemibounded
  have hcl₁ := isClosedForm_formOfRel A hA hγ c₁ hc₁
  have hcl₂ := isClosedForm_formOfRel A hA hγ c₂ hc₂
  have hcore₁ := isFormCore_relDom_of_isClosedForm hsem₁ hcl₁
  have hcore₂ := isFormCore_relDom_of_isClosedForm hsem₂ hcl₂
  rw [symFormRel_formOfRel] at hcore₁ hcore₂
  have hdom₁ : A.relDom ≤ t₁.domain := fun x hx ↦ by
    obtain ⟨y, hy⟩ := Submodule.mem_relDom.mp hx
    exact (formOfRel_pair_of_mem_relDom A hA hγ c₁ hc₁ hy).1
  have hdom₂ : A.relDom ≤ t₂.domain := fun x hx ↦ by
    obtain ⟨y, hy⟩ := Submodule.mem_relDom.mp hx
    exact (formOfRel_pair_of_mem_relDom A hA hγ c₂ hc₂ hy).1
  have hres_dom : (t₁.restrict A.relDom).domain = (t₂.restrict A.relDom).domain := by
    rw [SesquilinearForm.restrict_domain, SesquilinearForm.restrict_domain,
      inf_eq_right.mpr hdom₁, inf_eq_right.mpr hdom₂]
  have hres_eq : t₁.restrict A.relDom = t₂.restrict A.relDom := by
    refine SesquilinearForm.eq_of_isSymmetric_of_diag_eq
      (hsem₁.isSymmetric.restrict _) (hsem₂.isSymmetric.restrict _) hres_dom fun φ ↦ ?_
    have hφA : (φ : H) ∈ A.relDom := φ.2.2
    obtain ⟨φ', hφ'⟩ := Submodule.mem_relDom.mp hφA
    have hp1 := formOfRel_pair_of_mem_relDom A hA hγ c₁ hc₁ hφ'
    have hp2 := formOfRel_pair_of_mem_relDom A hA hγ c₂ hc₂ hφ'
    have h1 : (t₁.restrict A.relDom).diag ⟨φ.1, (SetLike.ext_iff.mp hres_dom _).mpr φ.2⟩ =
        ⟪(φ : H), φ'⟫_ℂ :=
      (hp1.2 ⟨φ.1, hp1.1⟩).trans rfl
    have h2 : (t₂.restrict A.relDom).diag φ = ⟪(φ : H), φ'⟫_ℂ :=
      (hp2.2 ⟨φ.1, hp2.1⟩).trans rfl
    exact h1.trans h2.symm
  have hsem_r1 : (t₁.restrict A.relDom).IsSemibounded := hsem₁.restrict _
  have hclos_r1 : IsClosableForm (t₁.restrict A.relDom) :=
    isClosableForm_restrict_of_isClosedForm hsem₁ hcl₁ _
  have hsem_r2 : (t₂.restrict A.relDom).IsSemibounded := hsem₂.restrict _
  have hclos_r2 : IsClosableForm (t₂.restrict A.relDom) :=
    isClosableForm_restrict_of_isClosedForm hsem₂ hcl₂ _
  have h1 : formClosure (t₁.restrict A.relDom) hsem_r1 hclos_r1 = t₁ :=
    (isFormCore_def _ _ _ _).mp hcore₁ |>.2 hsem_r1 hclos_r1
  have h2 : formClosure (t₂.restrict A.relDom) hsem_r2 hclos_r2 = t₂ :=
    (isFormCore_def _ _ _ _).mp hcore₂ |>.2 hsem_r2 hclos_r2
  change t₁ = t₂
  exact h1.symm.trans ((formClosure_congr_eq hres_eq hsem_r1 hclos_r1 hsem_r2 hclos_r2).trans h2)

/-- Lower bound of `formOfRel` (`Lemma converse`, `main.tex:1949`): `t_A` always has lower bound
`γ`, and when `γ` is the sharp greatest lower bound of `A`, `m(t_A) = γ`. -/
theorem hasLowerBound_formOfRel [CompleteSpace H] (A : Submodule ℂ (H × H))
    (hA : IsSelfAdjointRel A) {γ : ℝ} (hγ : RelHasLowerBound A γ) (c : ℝ) (hc : c ≤ γ) :
    (formOfRel A hA hγ c hc).HasLowerBound γ := by
  have heq := formOfRel_eq_of_le A hA hγ hc le_rfl
  change (formOfRel A hA hγ c hc).HasLowerBound γ
  rw [heq]
  exact (isRepresentingMap_formOfRel A hA hγ γ le_rfl).hasLowerBound

theorem lowerBound_formOfRel_eq_of_isGreatest [CompleteSpace H] (A : Submodule ℂ (H × H))
    (hA : IsSelfAdjointRel A) {γ : ℝ} (hγ : IsGreatest {r : ℝ | RelHasLowerBound A r} γ)
    (c : ℝ) (hc : c ≤ γ) :
    (formOfRel A hA hγ.1 c hc).lowerBound = γ := by
  let tA := formOfRel A hA hγ.1 c hc
  have hsem := (isRepresentingMap_formOfRel A hA hγ.1 c hc).isSemibounded
  have hdom_ne : tA.domain ≠ ⊥ := by
    intro hbot
    have hnot : RelHasLowerBound A (γ + 1) := (relHasLowerBound_def _ _).mpr fun p hmem ↦ by
      have hmem_dom : p.1 ∈ tA.domain :=
        (formOfRel_pair_of_mem_relDom A hA hγ.1 c hc hmem).1
      rw [hbot, Submodule.mem_bot] at hmem_dom
      rw [hmem_dom]
      simp
    linarith [hγ.2 hnot]
  refine le_antisymm ?_ (SesquilinearForm.le_lowerBound_of_hasLowerBound
    (hasLowerBound_formOfRel A hA hγ.1 c hc) hdom_ne)
  have hlb_t : tA.HasLowerBound tA.lowerBound := SesquilinearForm.hasLowerBound_lowerBound hsem
  have hA_lb : RelHasLowerBound A tA.lowerBound := (relHasLowerBound_def _ _).mpr fun p hφ ↦ by
    have hp := formOfRel_pair_of_mem_relDom A hA hγ.1 c hc hφ
    have hd := (SesquilinearForm.hasLowerBound_def tA tA.lowerBound).mp hlb_t ⟨p.1, hp.1⟩
    rw [SesquilinearForm.diag_def, hp.2 ⟨p.1, hp.1⟩] at hd
    exact hd
  exact hγ.2 hA_lb

theorem relHasLowerBound_symFormRel {t : SesquilinearForm H} {c : ℝ}
    (hc : t.HasLowerBound c) :
    RelHasLowerBound (symFormRel t) c := by
  obtain ⟨K, _, _, _, Q, hQ⟩ := exists_minimalRepresentingMap t hc
  rw [symFormRel_eq_relShiftAdd hQ.isRepresentingMap, relHasLowerBound_relShiftAdd_iff, sub_self]
  exact (relIsNonneg_def _).mp (relIsNonneg_relComp_adjoint Q)

/-- Inverse correspondence (`main.tex:1965-1973`): for a closed semibounded form `t` with
lower bound `c`, `formOfRel (symFormRel t)` recovers `t`. -/
theorem formOfRel_symFormRel [CompleteSpace H] (t : SesquilinearForm H)
    (ht : t.IsSemibounded) (hcl : IsClosedForm t) {c : ℝ} (hc : t.HasLowerBound c) :
    formOfRel (symFormRel t) (friedrichs_rep_theorem.{u, u} t ht hcl).1
      (relHasLowerBound_symFormRel hc) c le_rfl = t := by
  let A := symFormRel t
  have hA : IsSelfAdjointRel A := (friedrichs_rep_theorem.{u, u} t ht hcl).1
  have hγ : RelHasLowerBound A c := relHasLowerBound_symFormRel hc
  let t' := formOfRel A hA hγ c le_rfl
  have hsem' : t'.IsSemibounded := (isRepresentingMap_formOfRel A hA hγ c le_rfl).isSemibounded
  have hcl' : IsClosedForm t' := isClosedForm_formOfRel A hA hγ c le_rfl
  have hsym' : symFormRel t' = A := symFormRel_formOfRel A hA hγ c le_rfl
  have hcore_t := isFormCore_relDom_of_isClosedForm ht hcl
  have hcore_t' := isFormCore_relDom_of_isClosedForm hsem' hcl'
  rw [hsym'] at hcore_t'
  have hdom' : A.relDom ≤ t'.domain := fun x hx ↦ by
    obtain ⟨y, hy⟩ := Submodule.mem_relDom.mp hx
    exact (formOfRel_pair_of_mem_relDom A hA hγ c le_rfl hy).1
  have hdom : A.relDom ≤ t.domain := (friedrichs_rep_theorem.{u, u} t ht hcl).2.2.1
  have hres_dom : (t'.restrict A.relDom).domain = (t.restrict A.relDom).domain := by
    rw [SesquilinearForm.restrict_domain, SesquilinearForm.restrict_domain,
      inf_eq_right.mpr hdom', inf_eq_right.mpr hdom]
  have hres_eq : t'.restrict A.relDom = t.restrict A.relDom := by
    refine SesquilinearForm.eq_of_isSymmetric_of_diag_eq
      (hsem'.isSymmetric.restrict _) (ht.isSymmetric.restrict _) hres_dom fun φ ↦ ?_
    have hφA : (φ : H) ∈ A.relDom := φ.2.2
    obtain ⟨φ', hφ'⟩ := Submodule.mem_relDom.mp hφA
    have hp' := formOfRel_pair_of_mem_relDom A hA hγ c le_rfl hφ'
    obtain ⟨hφt, hpair_t⟩ := mem_symFormRel.mp hφ'
    have h1 : (t'.restrict A.relDom).diag ⟨φ.1, (SetLike.ext_iff.mp hres_dom _).mpr φ.2⟩ =
        ⟪(φ : H), φ'⟫_ℂ :=
      (hp'.2 ⟨φ.1, hp'.1⟩).trans rfl
    have h2 : (t.restrict A.relDom).diag φ = ⟪(φ : H), φ'⟫_ℂ :=
      (hpair_t ⟨φ.1, hφt⟩).trans rfl
    exact h1.trans h2.symm
  have hsem_r : (t'.restrict A.relDom).IsSemibounded := hsem'.restrict _
  have hclos_r : IsClosableForm (t'.restrict A.relDom) :=
    isClosableForm_restrict_of_isClosedForm hsem' hcl' _
  have hsem_t : (t.restrict A.relDom).IsSemibounded := ht.restrict _
  have hclos_t : IsClosableForm (t.restrict A.relDom) :=
    isClosableForm_restrict_of_isClosedForm ht hcl _
  have h1 : formClosure (t'.restrict A.relDom) hsem_r hclos_r = t' :=
    (isFormCore_def _ _ _ _).mp hcore_t' |>.2 hsem_r hclos_r
  have h2 : formClosure (t.restrict A.relDom) hsem_t hclos_t = t :=
    (isFormCore_def _ _ _ _).mp hcore_t |>.2 hsem_t hclos_t
  change t' = t
  exact h1.symm.trans ((formClosure_congr_eq hres_eq hsem_r hclos_r hsem_t hclos_t).trans h2)

theorem formOfRel_congr_bound [CompleteSpace H] (A : Submodule ℂ (H × H))
    (hA : IsSelfAdjointRel A) {γ₁ γ₂ c : ℝ} (hγ₁ : RelHasLowerBound A γ₁)
    (hγ₂ : RelHasLowerBound A γ₂) (hc₁ : c ≤ γ₁) (hc₂ : c ≤ γ₂) :
    formOfRel A hA hγ₁ c hc₁ = formOfRel A hA hγ₂ c hc₂ := by
  let t₁ := formOfRel A hA hγ₁ c hc₁
  let t₂ := formOfRel A hA hγ₂ c hc₂
  have hs₁ := formOfRel_symFormRel t₁
    (isRepresentingMap_formOfRel A hA hγ₁ c hc₁).isSemibounded
    (isClosedForm_formOfRel A hA hγ₁ c hc₁)
    (isRepresentingMap_formOfRel A hA hγ₁ c hc₁).hasLowerBound
  have hs₂ := formOfRel_symFormRel t₂
    (isRepresentingMap_formOfRel A hA hγ₂ c hc₂).isSemibounded
    (isClosedForm_formOfRel A hA hγ₂ c hc₂)
    (isRepresentingMap_formOfRel A hA hγ₂ c hc₂).hasLowerBound
  have heq₁ : symFormRel t₁ = A := symFormRel_formOfRel A hA hγ₁ c hc₁
  have heq₂ : symFormRel t₂ = A := symFormRel_formOfRel A hA hγ₂ c hc₂
  have hA1 : formOfRel A hA (hγ₁.mono hc₁) c le_rfl = t₁ := by
    convert hs₁ using 2; exact heq₁.symm
  have hA2 : formOfRel A hA (hγ₁.mono hc₁) c le_rfl = t₂ := by
    convert hs₂ using 2; exact heq₂.symm
  exact hA1.symm.trans hA2

theorem symFormRel_shiftSub (t : SesquilinearForm H) (c : ℝ) :
    symFormRel (t.shiftSub c) = relShiftSub (symFormRel t) c := by
  ext ⟨φ, φ'⟩
  simp only [mem_symFormRel, mem_relShiftSub, SesquilinearForm.shiftSub_domain]
  constructor
  · rintro ⟨hφ, hpair⟩
    refine ⟨hφ, fun ψ ↦ ?_⟩
    have h := hpair ⟨ψ.1, ψ.2⟩
    change t.form ⟨φ, hφ⟩ ψ - (c : ℂ) * ⟪(ψ : H), φ⟫_ℂ = ⟪(ψ : H), φ'⟫_ℂ at h
    rw [inner_add_right, inner_smul_right]
    linear_combination h
  · rintro ⟨hφ, hpair⟩
    refine ⟨hφ, fun ψ ↦ ?_⟩
    have h := hpair ⟨ψ.1, ψ.2⟩
    change t.form ⟨φ, hφ⟩ ⟨ψ.1, ψ.2⟩ - (c : ℂ) * ⟪(ψ : H), φ⟫_ℂ = ⟪(ψ : H), φ'⟫_ℂ
    rw [inner_add_right, inner_smul_right] at h
    linear_combination h

theorem formOfRel_relShiftSub [CompleteSpace H] (A : Submodule ℂ (H × H))
    (hA : IsSelfAdjointRel A) {γ : ℝ} (hγ : RelHasLowerBound A γ) (c : ℝ) (hc : c ≤ γ) :
    formOfRel (relShiftSub A c) ((isSelfAdjointRel_relShiftSub_iff A c).mpr hA)
      ((relHasLowerBound_relShiftSub_iff A c 0).mpr (by simpa using hγ.mono hc)) 0 le_rfl =
      (formOfRel A hA hγ c hc).shiftSub c := by
  let t := formOfRel A hA hγ c hc
  have hrep := isRepresentingMap_formOfRel A hA hγ c hc
  have hsem_s : (t.shiftSub c).IsSemibounded :=
    (SesquilinearForm.isSemibounded_shiftSub_iff t c).mpr hrep.isSemibounded
  have hcl_s : IsClosedForm (t.shiftSub c) :=
    (isClosedForm_shiftSub_iff t c).mpr (isClosedForm_formOfRel A hA hγ c hc)
  have hlb_s : (t.shiftSub c).HasLowerBound 0 :=
    (SesquilinearForm.hasLowerBound_shiftSub_iff t c 0).mpr (by simpa using hrep.hasLowerBound)
  have hs := formOfRel_symFormRel (t.shiftSub c) hsem_s hcl_s hlb_s
  have hsym_eq : symFormRel (t.shiftSub c) = relShiftSub A c := by
    rw [symFormRel_shiftSub, symFormRel_formOfRel]
  convert hs using 2; exact hsym_eq.symm

/-! ### Order on semibounded self-adjoint relations and `\label{equequ}` -/

/-- Order on nonnegative self-adjoint relations (`main.tex:1995-2000`):
`H₁ ≤ H₂` iff `dom H₂^{1/2} ⊂ dom H₁^{1/2}` and `‖(H₁_reg)^{1/2} f‖ ≤ ‖(H₂_reg)^{1/2} f‖` for
all `f ∈ dom H₂^{1/2}`. -/
def RelLeNonneg [CompleteSpace H] (A₁ A₂ : Submodule ℂ (H × H))
    (hA₁ : IsSelfAdjointRel A₁) (h₁ : RelIsNonneg A₁)
    (hA₂ : IsSelfAdjointRel A₂) (h₂ : RelIsNonneg A₂) : Prop :=
  (relRepSqrt A₂ hA₂ ((relIsNonneg_def A₂).mp h₂) 0 le_rfl).domain ≤
      (relRepSqrt A₁ hA₁ ((relIsNonneg_def A₁).mp h₁) 0 le_rfl).domain ∧
    ∀ (f : H) (hf₂ : f ∈ (relRepSqrt A₂ hA₂ ((relIsNonneg_def A₂).mp h₂) 0 le_rfl).domain)
      (hf₁ : f ∈ (relRepSqrt A₁ hA₁ ((relIsNonneg_def A₁).mp h₁) 0 le_rfl).domain),
      ‖relRepSqrt A₁ hA₁ ((relIsNonneg_def A₁).mp h₁) 0 le_rfl ⟨f, hf₁⟩‖ ≤
        ‖relRepSqrt A₂ hA₂ ((relIsNonneg_def A₂).mp h₂) 0 le_rfl ⟨f, hf₂⟩‖

/-- Order on semibounded self-adjoint relations sharing lower bound `c` (`main.tex:1995-2007`):
`H₁ ≤ H₂` iff `H₁ - c ≤ H₂ - c` in `RelLeNonneg`. -/
def RelLe [CompleteSpace H] (A₁ A₂ : Submodule ℂ (H × H))
    (hA₁ : IsSelfAdjointRel A₁) (hA₂ : IsSelfAdjointRel A₂)
    (c : ℝ) (h₁ : RelHasLowerBound A₁ c) (h₂ : RelHasLowerBound A₂ c) : Prop :=
  RelLeNonneg (relShiftSub A₁ c) (relShiftSub A₂ c)
    ((isSelfAdjointRel_relShiftSub_iff A₁ c).mpr hA₁)
    ((relIsNonneg_def _).mpr ((relHasLowerBound_relShiftSub_iff A₁ c 0).mpr (by simpa using h₁)))
    ((isSelfAdjointRel_relShiftSub_iff A₂ c).mpr hA₂)
    ((relIsNonneg_def _).mpr ((relHasLowerBound_relShiftSub_iff A₂ c 0).mpr (by simpa using h₂)))

theorem relLeNonneg_iff_formLe [CompleteSpace H] (A₁ A₂ : Submodule ℂ (H × H))
    (hA₁ : IsSelfAdjointRel A₁) (h₁ : RelIsNonneg A₁)
    (hA₂ : IsSelfAdjointRel A₂) (h₂ : RelIsNonneg A₂) :
    RelLeNonneg A₁ A₂ hA₁ h₁ hA₂ h₂ ↔
      FormLe (formOfRel A₁ hA₁ ((relIsNonneg_def A₁).mp h₁) 0 le_rfl)
        (formOfRel A₂ hA₂ ((relIsNonneg_def A₂).mp h₂) 0 le_rfl) := by
  have hrep₁ := isRepresentingMap_formOfRel A₁ hA₁ ((relIsNonneg_def A₁).mp h₁) 0 le_rfl
  have hrep₂ := isRepresentingMap_formOfRel A₂ hA₂ ((relIsNonneg_def A₂).mp h₂) 0 le_rfl
  rw [formLe_iff_isContractivelyDominated hrep₁ hrep₂, isContractivelyDominated_def]
  constructor
  · rintro ⟨hdom, hnorm⟩
    exact ⟨hdom, fun φ ↦ hnorm φ.1 φ.2 (hdom φ.2)⟩
  · rintro ⟨hdom, hnorm⟩
    exact ⟨hdom, fun f hf₂ hf₁ ↦ by convert hnorm ⟨f, hf₂⟩⟩

/-- Order correspondence for semibounded self-adjoint relations (`main.tex:2005-2007`):
`H ≤ K ↔ t(H) ≤ t(K)`. -/
theorem relLe_iff_formLe [CompleteSpace H] (A₁ A₂ : Submodule ℂ (H × H))
    (hA₁ : IsSelfAdjointRel A₁) (hA₂ : IsSelfAdjointRel A₂)
    (c : ℝ) {γ₁ γ₂ : ℝ} (hγ₁ : RelHasLowerBound A₁ γ₁) (hγ₂ : RelHasLowerBound A₂ γ₂)
    (hc₁ : c ≤ γ₁) (hc₂ : c ≤ γ₂) (h₁ : RelHasLowerBound A₁ c) (h₂ : RelHasLowerBound A₂ c) :
    RelLe A₁ A₂ hA₁ hA₂ c h₁ h₂ ↔
      FormLe (formOfRel A₁ hA₁ hγ₁ c hc₁) (formOfRel A₂ hA₂ hγ₂ c hc₂) := by
  rw [RelLe, relLeNonneg_iff_formLe,
    formOfRel_congr_bound A₁ hA₁ hγ₁ h₁ hc₁ le_rfl,
    formOfRel_congr_bound A₂ hA₂ hγ₂ h₂ hc₂ le_rfl,
    formOfRel_relShiftSub A₁ hA₁ h₁ c le_rfl,
    formOfRel_relShiftSub A₂ hA₂ h₂ c le_rfl,
    formLe_shiftSub_iff]

/-- Equivalence `\label{equequ}` (`main.tex:2001-2004`): for closed semibounded forms `t₁, t₂`
represented at `c` by `Q₁, Q₂` with associated self-adjoint relations `H₁ = symFormRel t₁` and
`H₂ = symFormRel t₂`, `t₁ ≤ t₂ ↔ Q₁ ≺_c Q₂ ↔ H₁ ≤ H₂`. -/
theorem formLe_tfae_of_isClosedForm [CompleteSpace H] {t₁ t₂ : SesquilinearForm H}
    (ht₁ : t₁.IsSemibounded) (hcl₁ : IsClosedForm t₁)
    (ht₂ : t₂.IsSemibounded) (hcl₂ : IsClosedForm t₂)
    {c : ℝ} {K₁ K₂ : Type*} [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁]
    [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂]
    {Q₁ : H →ₗ.[ℂ] K₁} {Q₂ : H →ₗ.[ℂ] K₂}
    (hQ₁ : IsRepresentingMap t₁ c Q₁) (hQ₂ : IsRepresentingMap t₂ c Q₂) :
    List.TFAE
      [FormLe t₁ t₂,
       IsContractivelyDominated Q₁ Q₂,
       RelLe (symFormRel t₁) (symFormRel t₂)
         (friedrichs_rep_theorem.{u, u} t₁ ht₁ hcl₁).1
         (friedrichs_rep_theorem.{u, u} t₂ ht₂ hcl₂).1
         c (relHasLowerBound_symFormRel hQ₁.hasLowerBound)
           (relHasLowerBound_symFormRel hQ₂.hasLowerBound)] := by
  have h12 : FormLe t₁ t₂ ↔ IsContractivelyDominated Q₁ Q₂ :=
    formLe_iff_isContractivelyDominated hQ₁ hQ₂
  have h31 : RelLe (symFormRel t₁) (symFormRel t₂)
      (friedrichs_rep_theorem.{u, u} t₁ ht₁ hcl₁).1
      (friedrichs_rep_theorem.{u, u} t₂ ht₂ hcl₂).1
      c (relHasLowerBound_symFormRel hQ₁.hasLowerBound)
        (relHasLowerBound_symFormRel hQ₂.hasLowerBound) ↔ FormLe t₁ t₂ := by
    rw [relLe_iff_formLe _ _ _ _ c
      (relHasLowerBound_symFormRel hQ₁.hasLowerBound)
      (relHasLowerBound_symFormRel hQ₂.hasLowerBound) le_rfl le_rfl
      (relHasLowerBound_symFormRel hQ₁.hasLowerBound)
      (relHasLowerBound_symFormRel hQ₂.hasLowerBound),
      formOfRel_symFormRel t₁ ht₁ hcl₁ hQ₁.hasLowerBound,
      formOfRel_symFormRel t₂ ht₂ hcl₂ hQ₂.hasLowerBound]
  tfae_have 1 ↔ 2 := h12
  tfae_have 3 ↔ 1 := h31
  tfae_finish

/-! ### `Corollary closable` and `Theorem terelst` (`main.tex:2017-2100`) -/

/-- `Corollary closable` (`main.tex:2017-2031`): if `t` is semibounded and closable with closure
`\bar t`, then `A_{\bar t}` extends `S_t`, has lower bound `m(t)`, equals `\tilde A_t`, and for
every `c ≤ m(t)` with representing map `Q_c` of `t - c`, `S_t = Q_c^* Q_c + c` and
`A_{\bar t} = Q_c^* Q_c^{**} + c`. -/
theorem closable_rep_theorem [CompleteSpace H] (t : SesquilinearForm H)
    (ht : t.IsSemibounded) (hclos : IsClosableForm t) :
    let tbar := formClosure t ht hclos
    symFormRel t ≤ symFormRel tbar ∧
      RelHasLowerBound (symFormRel tbar) t.lowerBound ∧
      symFormRel tbar = extFormRel t ht ∧
      (∀ (c : ℝ) {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
        {Q : H →ₗ.[ℂ] K}, IsRepresentingMap t c Q →
        symFormRel t = relShiftAdd (Q.graph.relComp Q.graph.adjoint) c ∧
          symFormRel tbar =
            relShiftAdd (Q.graph.topologicalClosure.relComp Q.graph.adjoint) c) := by
  intro tbar
  have hsem_bar := isSemibounded_formClosure t ht hclos
  have hcl_bar := isClosedForm_formClosure t ht hclos
  have hfried := friedrichs_rep_theorem.{u, u} tbar hsem_bar hcl_bar
  obtain ⟨c₀, hc₀⟩ := (SesquilinearForm.isSemibounded_def t).mp ht
  obtain ⟨K₀, _, _, _, Q₀, hQ₀⟩ := exists_minimalRepresentingMap t hc₀
  have hQ₀_cl := isRepresentingMap_formClosure_closure ht hclos hQ₀.isRepresentingMap
  have heq_bar₀ := (hfried.2.2.2.2.2 c₀ hQ₀_cl.2).2
  rw [← hQ₀_cl.1.graph_closure_eq_closure_graph, Submodule.adjoint_topologicalClosure] at heq_bar₀
  have hext : symFormRel tbar = extFormRel t ht :=
    heq_bar₀.trans (extFormRel_eq_relShiftAdd ht hQ₀.isRepresentingMap).symm
  refine ⟨?_, ?_, hext, fun c K _ _ _ Q hQ ↦ ?_⟩
  · rw [hext]
    exact symFormRel_le_extFormRel t ht
  · rw [hext]
    exact (thm1_partB t ht).2.2.1
  · have hQ_cl := isRepresentingMap_formClosure_closure ht hclos hQ
    have heq_bar := (friedrichs_rep_theorem tbar hsem_bar hcl_bar).2.2.2.2.2 c hQ_cl.2 |>.2
    rw [← hQ_cl.1.graph_closure_eq_closure_graph,
      Submodule.adjoint_topologicalClosure] at heq_bar
    exact ⟨symFormRel_eq_relShiftAdd hQ, heq_bar⟩

/-- `Theorem terelst` (`main.tex:2067-2088`): for any
semibounded form `t` and any representing map `Q_c` of `t - c`, letting `sr = formRegPart t ht`
and `srbar = formClosure sr ...`, the relations `S_{sr}`, `\tilde A_{sr}` satisfy
`S_{sr} = Q_{c,reg}^* Q_{c,reg} + c`, `\tilde A_{sr} = Q_{c,reg}^* Q_{c,reg}^{**} + c`,
`S_t ≤ S_{sr}`, and `\tilde A_t = \tilde A_{sr} = A_{\bar \sr}` (which are canonical and
independent of the choice of `c` and `Q_c`). -/
theorem terelst_rep [CompleteSpace H] (t : SesquilinearForm H) (ht : t.IsSemibounded)
    {c : ℝ} {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {Q : H →ₗ.[ℂ] K} (hQ : IsRepresentingMap t c Q) :
    let sr := formRegPart t ht
    let hsem_sr := isSemibounded_formRegPart t ht
    let hclos_sr := isClosableForm_formRegPart t ht
    let srbar := formClosure sr hsem_sr hclos_sr
    symFormRel sr =
        relShiftAdd ((regRepMap Q).graph.relComp (regRepMap Q).graph.adjoint) c ∧
      extFormRel sr hsem_sr =
        relShiftAdd ((regRepMap Q).graph.topologicalClosure.relComp (regRepMap Q).graph.adjoint) c ∧
      symFormRel t ≤ symFormRel sr ∧
      extFormRel t ht = extFormRel sr hsem_sr ∧
      extFormRel sr hsem_sr = symFormRel srbar := by
  intro sr hsem_sr hclos_sr srbar
  have hQ_reg : IsRepresentingMap sr c (regRepMap Q) := by
    change IsRepresentingMap (formRegPart t ht) c (regRepMap Q)
    rw [formRegPart_eq_formOfRep ht hQ]
    exact isRepresentingMap_formOfRep c (regRepMap Q)
  have hthm_sr := thm1_partC sr hsem_sr c hQ_reg
  have hclos_sr_rep := (closable_rep_theorem.{u, u} sr hsem_sr hclos_sr).2.2.1
  let P := Q.graph.relSingProj
  have hP_sa : IsSelfAdjoint P := (Submodule.isStarProjection_relSingProj Q.graph).isSelfAdjoint
  have h1P_inner : ∀ x y : K, ⟪(1 - P) x, y⟫_ℂ = ⟪x, (1 - P) y⟫_ℂ := fun x y ↦ by
    simp only [sub_apply, one_apply_eq_self, inner_sub_left, inner_sub_right]
    congr 1
    rw [← ContinuousLinearMap.adjoint_inner_right, hP_sa.adjoint_eq]
  have hP_zero_of_adj : ∀ {g : K} {φ' : H}, (g, φ') ∈ Q.graph.adjoint → (1 - P) g = g := by
    intro g φ' hg
    have hg_dom : g ∈ Q.graph.adjoint.relDom := Submodule.mem_relDom.mpr ⟨φ', hg⟩
    have hg_ker : P g = 0 := by
      change P.toLinearMap g = 0
      rw [← LinearMap.mem_ker, Submodule.ker_relSingProj]
      exact Submodule.le_topologicalClosure _ hg_dom
    simp [hg_ker]
  have hadj_mem : ∀ {g : K} {φ' : H},
      (g, φ') ∈ Q.graph.adjoint → (g, φ') ∈ (regRepMap Q).graph.adjoint := by
    intro g φ' hg
    rw [Submodule.mem_adjoint_iff]
    intro a b hab
    obtain ⟨ψ, rfl, rfl⟩ := (LinearPMap.mem_graph_iff (regRepMap Q)).mp hab
    change ⟪(1 - P) (Q ⟨ψ.1, ψ.2⟩), g⟫_ℂ - ⟪(ψ : H), φ'⟫_ℂ = 0
    rw [h1P_inner, hP_zero_of_adj hg]
    exact (Submodule.mem_adjoint_iff Q.graph (g, φ')).mp hg (ψ : H) (Q ⟨ψ.1, ψ.2⟩)
      (Q.mem_graph ⟨ψ.1, ψ.2⟩)
  have hS_le : symFormRel t ≤ symFormRel sr := by
    rw [symFormRel_eq_relShiftAdd hQ, hthm_sr.1]
    rintro ⟨φ, φ'⟩ hmem
    rw [mem_relShiftAdd] at hmem ⊢
    obtain ⟨g, hφg, hgφ'⟩ := Submodule.mem_relComp.mp hmem
    refine Submodule.mem_relComp.mpr ⟨g, ?_, hadj_mem hgφ'⟩
    obtain ⟨z, hz1, hz2⟩ := (LinearPMap.mem_graph_iff Q).mp hφg
    refine (LinearPMap.mem_graph_iff (regRepMap Q)).mpr ⟨⟨z.1, z.2⟩, hz1, ?_⟩
    change (1 - P) (Q z) = g
    rw [hz2, hP_zero_of_adj hgφ']
  have hA_le : extFormRel t ht ≤ extFormRel sr hsem_sr := by
    rw [extFormRel_eq_relShiftAdd ht hQ, hthm_sr.2]
    rintro ⟨φ, φ'⟩ hmem
    rw [mem_relShiftAdd] at hmem ⊢
    obtain ⟨g, hφg, hgφ'⟩ := Submodule.mem_relComp.mp hmem
    refine Submodule.mem_relComp.mpr ⟨g, ?_, hadj_mem hgφ'⟩
    obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp
      (hφg : _ ∈ closure (Q.graph : Set (H × K)))
    have hmem_reg : ∀ n, ((u n).1, (1 - P) (u n).2) ∈ ((regRepMap Q).graph : Set (H × K)) :=
      fun n ↦ by
        obtain ⟨z, hz1, hz2⟩ := (LinearPMap.mem_graph_iff Q).mp (hu n)
        refine (LinearPMap.mem_graph_iff (regRepMap Q)).mpr ⟨⟨z.1, z.2⟩, hz1, ?_⟩
        change (1 - P) (Q z) = (1 - P) (u n).2
        rw [hz2]
    have hlim_reg : Tendsto (fun n ↦ ((u n).1, (1 - P) (u n).2)) atTop (𝓝 (φ, (1 - P) g)) :=
      (continuous_fst.continuousAt.tendsto.comp hlim).prodMk_nhds
        ((1 - P).continuous.continuousAt.tendsto.comp
          (continuous_snd.continuousAt.tendsto.comp hlim))
    rw [hP_zero_of_adj hgφ'] at hlim_reg
    exact mem_closure_iff_seq_limit.mpr ⟨fun n ↦ ((u n).1, (1 - P) (u n).2), hmem_reg, hlim_reg⟩
  have hA_eq : extFormRel t ht = extFormRel sr hsem_sr :=
    (thm1_partB t ht).1.eq_of_le (thm1_partB sr hsem_sr).1 hA_le
  exact ⟨hthm_sr.1, hthm_sr.2, hS_le, hA_eq, hclos_sr_rep.symm⟩

end RepresentationOrder

end Papers.arxiv_2401_00584
