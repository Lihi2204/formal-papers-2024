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

public import Papers.arxiv_2401_00584.RepresentingMaps
public import Papers.arxiv_2401_00584.FormClosability
public import Mathlib.Topology.Algebra.Module.LinearPMap

/-!
# Closures of Semibounded Forms and Form Cores

Constructs the sesquilinear form `formOfRep` induced by a representing map, defines the closure
`formClosure` of a closable semibounded form (`Lemma closure`),
establishes independence of the chosen lower bound and representing map, smallest closed extension
universality, lower bound preservation, shift equivariance, form cores vs.
operator cores (`LinearPMap.HasCore`), and monotonicity of form closure.

## Main declarations

* `Papers.arxiv_2401_00584.formOfRep`: form `c * ⟪ψ, φ⟫_ℂ + ⟪Q ψ, Q φ⟫_ℂ` on `Q.domain`.
* `Papers.arxiv_2401_00584.formClosure`: closure of a closable semibounded form (`Lemma closure`).
* `Papers.arxiv_2401_00584.tendsto_form_formClosure`: limit formula `\label{rep1a}`.
* `Papers.arxiv_2401_00584.isRepresentingMap_formClosure_closure`: closure representation
  `\label{rep1}`.
* `Papers.arxiv_2401_00584.IsFormCore`, `isFormCore_iff_hasCore`: equivalence of form cores
  and operator cores.
* `Papers.arxiv_2401_00584.formLe_formClosure`: closure preserves form order.

## Source correspondence

Corresponds to Section 2 of `arXiv:2401.00584` (`main.tex:592-665`,
`main.tex:755-760`).

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open Complex Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Papers.arxiv_2401_00584

section FormClosures

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-! ### Forms defined from representing maps -/

/-- The sesquilinear form on `Q.domain` represented at shift `c` by `Q : H →ₗ.[ℂ] K`, namely
`(φ, ψ) ↦ c * ⟪ψ, φ⟫_ℂ + ⟪Q ψ, Q φ⟫_ℂ`. -/
@[expose]
def formOfRep (c : ℝ) {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (Q : H →ₗ.[ℂ] K) : SesquilinearForm H where
  domain := Q.domain
  form :=
    { toFun := fun φ ↦
        { toFun := fun ψ ↦ (c : ℂ) * ⟪(ψ : H), (φ : H)⟫_ℂ + ⟪Q ψ, Q φ⟫_ℂ
          map_add' := fun ψ₁ ψ₂ ↦ by
            simp only [Submodule.coe_add, Q.map_add, inner_add_left]
            ring
          map_smul' := fun a ψ ↦ by
            simp only [SetLike.val_smul, Q.map_smul, inner_smul_left, smul_eq_mul]
            ring }
      map_add' := fun φ₁ φ₂ ↦ by
        ext ψ
        simp only [Submodule.coe_add, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
          Q.map_add, inner_add_right]
        ring
      map_smul' := fun a φ ↦ by
        ext ψ
        simp only [SetLike.val_smul, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
          Q.map_smul, inner_smul_right, smul_eq_mul, RingHom.id_apply]
        ring }

@[simp]
theorem formOfRep_domain (c : ℝ) {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (Q : H →ₗ.[ℂ] K) : (formOfRep c Q).domain = Q.domain := rfl

theorem formOfRep_form (c : ℝ) {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (Q : H →ₗ.[ℂ] K) (φ ψ : (formOfRep c Q).domain) :
    (formOfRep c Q).form φ ψ = (c : ℂ) * ⟪(ψ : H), (φ : H)⟫_ℂ + ⟪Q ψ, Q φ⟫_ℂ := rfl

@[simp]
theorem formOfRep_diag (c : ℝ) {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (Q : H →ₗ.[ℂ] K) (φ : (formOfRep c Q).domain) :
    (formOfRep c Q).diag φ = ((c * ‖(φ : H)‖ ^ 2 + ‖Q φ‖ ^ 2 : ℝ) : ℂ) := by
  change (c : ℂ) * ⟪(φ : H), (φ : H)⟫_ℂ + ⟪Q φ, Q φ⟫_ℂ = _
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

theorem isRepresentingMap_formOfRep (c : ℝ) {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] (Q : H →ₗ.[ℂ] K) :
    IsRepresentingMap (formOfRep c Q) c Q := by
  rw [isRepresentingMap_def]
  exact ⟨rfl, fun φ ψ ↦ by
    change ((c : ℂ) * ⟪(ψ : H), (φ : H)⟫_ℂ + ⟪Q ψ, Q φ⟫_ℂ) - _ = _
    ring⟩

theorem isMinimalRepresentingMap_formOfRep (c : ℝ) {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] (Q : H →ₗ.[ℂ] K)
    (hd : Dense (LinearMap.range Q.toFun : Set K)) :
    IsMinimalRepresentingMap (formOfRep c Q) c Q := by
  rw [isMinimalRepresentingMap_def]
  exact ⟨isRepresentingMap_formOfRep c Q, hd⟩

theorem eq_formOfRep_of_isRepresentingMap {t : SesquilinearForm H} {c : ℝ} {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] {Q : H →ₗ.[ℂ] K}
    (hQ : IsRepresentingMap t c Q) :
    t = formOfRep c Q := by
  refine SesquilinearForm.eq_of_isSymmetric_of_diag_eq hQ.isSymmetric
    (isRepresentingMap_formOfRep c Q).isSymmetric hQ.domain_eq.symm fun φ ↦ ?_
  have h1 := hQ.diag_eq ⟨φ.1, φ.2⟩
  have h2 := formOfRep_diag c Q φ
  change t.diag ⟨φ.1, (SetLike.ext_iff.mp hQ.domain_eq _).mp φ.2⟩ = _ at h1
  convert h1.trans h2.symm

@[simp]
theorem formOfRep_shiftSub (c a : ℝ) {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] (Q : H →ₗ.[ℂ] K) :
    (formOfRep c Q).shiftSub a = formOfRep (c - a) Q := by
  refine SesquilinearForm.ext rfl (heq_of_eq ?_)
  ext φ ψ
  change ((c : ℂ) * ⟪(ψ : H), (φ : H)⟫_ℂ + ⟪Q ψ, Q φ⟫_ℂ) - (a : ℂ) * ⟪(ψ : H), (φ : H)⟫_ℂ =
    ((c - a : ℝ) : ℂ) * ⟪(ψ : H), (φ : H)⟫_ℂ + ⟪Q ψ, Q φ⟫_ℂ
  push_cast
  ring

theorem isRepresentingMap_shiftSub_zero {t : SesquilinearForm H} {c : ℝ} {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] {Q : H →ₗ.[ℂ] K}
    (hQ : IsRepresentingMap t c Q) :
    IsRepresentingMap (t.shiftSub c) 0 Q := by
  rw [isRepresentingMap_def]
  refine ⟨hQ.domain_eq, fun φ ψ ↦ ?_⟩
  simp only [Complex.ofReal_zero, zero_mul, sub_zero]
  exact hQ.shiftSub_form_eq φ ψ

/-! ### Form closure (`Lemma closure`) -/

/-- The closure `bar t` of a closable semibounded sesquilinear form `t` (`Lemma closure`,
`main.tex:592-619`). -/
def formClosure (t : SesquilinearForm H) (hsem : t.IsSemibounded) (_ht : IsClosableForm t) :
    SesquilinearForm H :=
  let hc_ex := (SesquilinearForm.isSemibounded_def t).mp hsem
  let hK := exists_minimalRepresentingMap t hc_ex.choose_spec
  let _inst1 := hK.choose_spec.choose
  let _inst2 := hK.choose_spec.choose_spec.choose
  formOfRep hc_ex.choose hK.choose_spec.choose_spec.choose_spec.choose_spec.choose.closure

private theorem exists_graph_closure_seq {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] {Q : H →ₗ.[ℂ] K} (hclos : Q.IsClosable) (x : Q.closure.domain) :
    ∃ η : ℕ → Q.domain,
      Tendsto (fun n ↦ ((η n : Q.domain) : H)) atTop (𝓝 (x : H)) ∧
      Tendsto (fun n ↦ Q (η n)) atTop (𝓝 (Q.closure x)) := by
  have hmem : ((x : H), Q.closure x) ∈ Q.graph.topologicalClosure := by
    rw [hclos.graph_closure_eq_closure_graph]
    exact Q.closure.mem_graph x
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp
    (hmem : _ ∈ closure (Q.graph : Set (H × K)))
  choose η hη1 hη2 using fun n ↦ (LinearPMap.mem_graph_iff Q).mp (hu n)
  exact ⟨η,
    (continuous_fst.continuousAt.tendsto.comp hlim).congr fun n ↦ (hη1 n).symm,
    (continuous_snd.continuousAt.tendsto.comp hlim).congr fun n ↦ (hη2 n).symm⟩

private theorem formClosure_exists_closure_rep (t : SesquilinearForm H)
    (hsem : t.IsSemibounded) (ht : IsClosableForm t) :
    ∃ (c : ℝ) (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K)
      (_ : CompleteSpace K) (Q₀ : H →ₗ.[ℂ] K),
      t.HasLowerBound c ∧ Q₀.IsClosable ∧ IsMinimalRepresentingMap t c Q₀ ∧
        IsMinimalRepresentingMap (formClosure t hsem ht) c Q₀.closure := by
  let hc_ex := (SesquilinearForm.isSemibounded_def t).mp hsem
  let hK := exists_minimalRepresentingMap t hc_ex.choose_spec
  let _inst1 := hK.choose_spec.choose
  let _inst2 := hK.choose_spec.choose_spec.choose
  let _inst3 := hK.choose_spec.choose_spec.choose_spec.choose
  let Q₀ := hK.choose_spec.choose_spec.choose_spec.choose_spec.choose
  have hQ₀ := hK.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec
  have hclos : Q₀.IsClosable := (isClosableForm_iff_isClosable hQ₀.isRepresentingMap).mp ht
  refine ⟨hc_ex.choose, hK.choose, _inst1, _inst2, _inst3, Q₀, hc_ex.choose_spec, hclos, hQ₀, ?_⟩
  refine isMinimalRepresentingMap_formOfRep hc_ex.choose Q₀.closure ?_
  have hsub : (LinearMap.range Q₀.toFun : Set hK.choose) ⊆ LinearMap.range Q₀.closure.toFun := by
    rintro _ ⟨φ, rfl⟩
    exact ⟨⟨φ.1, Q₀.le_closure.1 φ.2⟩, (Q₀.le_closure.2 rfl).symm⟩
  exact hQ₀.denseRange.mono hsub

/-- `formClosure t hsem ht` extends `t` (`Lemma closure`). -/
theorem formExtends_formClosure (t : SesquilinearForm H) (hsem : t.IsSemibounded)
    (ht : IsClosableForm t) : FormExtends t (formClosure t hsem ht) := by
  obtain ⟨c, K, _, _, _, Q₀, _, _, hQ₀, hcl⟩ := formClosure_exists_closure_rep t hsem ht
  have hle : Q₀ ≤ Q₀.closure := Q₀.le_closure
  have hdom : t.domain ≤ (formClosure t hsem ht).domain := by
    rw [← hQ₀.isRepresentingMap.domain_eq, ← hcl.isRepresentingMap.domain_eq]
    exact hle.1
  rw [formExtends_def]
  refine ⟨hdom, fun φ ψ ↦ ?_⟩
  let φQ : Q₀.domain := ⟨φ.1, (SetLike.ext_iff.mp hQ₀.isRepresentingMap.domain_eq _).mpr φ.2⟩
  let ψQ : Q₀.domain := ⟨ψ.1, (SetLike.ext_iff.mp hQ₀.isRepresentingMap.domain_eq _).mpr ψ.2⟩
  let φcl : Q₀.closure.domain := ⟨φ.1, hle.1 φQ.2⟩
  let ψcl : Q₀.closure.domain := ⟨ψ.1, hle.1 ψQ.2⟩
  let φf : (formClosure t hsem ht).domain := ⟨φ.1, hdom φ.2⟩
  let ψf : (formClosure t hsem ht).domain := ⟨ψ.1, hdom ψ.2⟩
  have hf_cl : (formClosure t hsem ht).form φf ψf =
      (c : ℂ) * ⟪(ψ : H), (φ : H)⟫_ℂ + ⟪Q₀.closure ψcl, Q₀.closure φcl⟫_ℂ := by
    convert hcl.isRepresentingMap.form_eq φcl ψcl
  have hQeqφ : Q₀.closure φcl = Q₀ φQ := (hle.2 rfl).symm
  have hQeqψ : Q₀.closure ψcl = Q₀ ψQ := (hle.2 rfl).symm
  rw [hf_cl, hQeqφ, hQeqψ]
  exact (hQ₀.isRepresentingMap.form_eq φQ ψQ).symm

/-- `formClosure t hsem ht` is a closed semibounded form (`Lemma closure`). -/
theorem isClosedForm_formClosure (t : SesquilinearForm H) (hsem : t.IsSemibounded)
    (ht : IsClosableForm t) : IsClosedForm (formClosure t hsem ht) := by
  obtain ⟨_, _, _, _, _, _, _, hclos, _, hcl⟩ := formClosure_exists_closure_rep t hsem ht
  exact (isClosedForm_iff_isClosed hcl.isRepresentingMap).mpr hclos.closure_isClosed

/-- `formClosure t hsem ht` preserves any lower bound `c` of `t` (`main.tex:604`). -/
theorem hasLowerBound_formClosure_iff {t : SesquilinearForm H} (hsem : t.IsSemibounded)
    (ht : IsClosableForm t) (c : ℝ) :
    (formClosure t hsem ht).HasLowerBound c ↔ t.HasLowerBound c := by
  constructor
  · intro hc
    rw [SesquilinearForm.hasLowerBound_def] at hc ⊢
    intro φ
    obtain ⟨hdom, hagree⟩ := (formExtends_def t (formClosure t hsem ht)).mp
      (formExtends_formClosure t hsem ht)
    have hd := hc ⟨φ.1, hdom φ.2⟩
    have heq : (formClosure t hsem ht).diag ⟨φ.1, hdom φ.2⟩ = t.diag φ := hagree φ φ
    rwa [heq] at hd
  · intro hc
    rw [SesquilinearForm.hasLowerBound_def] at hc ⊢
    obtain ⟨c₀, K, _, _, _, Q₀, _, hclos, hQ₀, hcl⟩ := formClosure_exists_closure_rep t hsem ht
    intro x
    let xQ : Q₀.closure.domain :=
      ⟨x.1, (SetLike.ext_iff.mp hcl.isRepresentingMap.domain_eq _).mpr x.2⟩
    obtain ⟨η, hxlim, hQlim⟩ := exists_graph_closure_seq hclos xQ
    let ηt : ℕ → t.domain :=
      fun n ↦ ⟨(η n).1, (SetLike.ext_iff.mp hQ₀.isRepresentingMap.domain_eq _).mp (η n).2⟩
    have hdiag_lim : Tendsto (fun n ↦ t.diag (ηt n)) atTop
        (𝓝 ((formClosure t hsem ht).diag x)) := by
      have h1 : Tendsto (fun n ↦ (c₀ : ℂ) * ⟪((η n : Q₀.domain) : H),
          ((η n : Q₀.domain) : H)⟫_ℂ + ⟪Q₀ (η n), Q₀ (η n)⟫_ℂ) atTop
          (𝓝 ((c₀ : ℂ) * ⟪(xQ : H), (xQ : H)⟫_ℂ + ⟪Q₀.closure xQ, Q₀.closure xQ⟫_ℂ)) :=
        (tendsto_const_nhds.mul (hxlim.inner hxlim)).add (hQlim.inner hQlim)
      have h1' : Tendsto (fun n ↦ t.diag (ηt n)) atTop
          (𝓝 ((c₀ : ℂ) * ⟪(xQ : H), (xQ : H)⟫_ℂ + ⟪Q₀.closure xQ, Q₀.closure xQ⟫_ℂ)) :=
        h1.congr fun n ↦ (hQ₀.isRepresentingMap.form_eq (η n) (η n)).symm
      have hfx : (formClosure t hsem ht).diag x =
          (c₀ : ℂ) * ⟪(xQ : H), (xQ : H)⟫_ℂ + ⟪Q₀.closure xQ, Q₀.closure xQ⟫_ℂ :=
        hcl.isRepresentingMap.form_eq xQ xQ
      rwa [hfx]
    have him_seq : ∀ n, (t.diag (ηt n)).im = 0 := fun n ↦ (hc (ηt n)).1
    have hre_seq : ∀ n, c * ‖((η n : Q₀.domain) : H)‖ ^ 2 ≤ (t.diag (ηt n)).re :=
      fun n ↦ (hc (ηt n)).2
    have him_lim : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop
        (𝓝 ((formClosure t hsem ht).diag x).im) :=
      (Complex.continuous_im.continuousAt.tendsto.comp hdiag_lim).congr him_seq
    have hnorm_lim : Tendsto (fun n ↦ c * ‖((η n : Q₀.domain) : H)‖ ^ 2) atTop
        (𝓝 (c * ‖(x : H)‖ ^ 2)) :=
      tendsto_const_nhds.mul ((continuous_norm.continuousAt.tendsto.comp hxlim).pow 2)
    have hre_lim : Tendsto (fun n ↦ (t.diag (ηt n)).re) atTop
        (𝓝 ((formClosure t hsem ht).diag x).re) :=
      Complex.continuous_re.continuousAt.tendsto.comp hdiag_lim
    exact ⟨tendsto_nhds_unique him_lim tendsto_const_nhds,
      le_of_tendsto_of_tendsto hnorm_lim hre_lim (Filter.Eventually.of_forall hre_seq)⟩

theorem isSemibounded_formClosure (t : SesquilinearForm H) (hsem : t.IsSemibounded)
    (ht : IsClosableForm t) : (formClosure t hsem ht).IsSemibounded := by
  rw [SesquilinearForm.isSemibounded_def]
  have hc := (SesquilinearForm.isSemibounded_def t).mp hsem
  exact ⟨hc.choose, (hasLowerBound_formClosure_iff hsem ht hc.choose).mpr hc.choose_spec⟩

theorem lowerBound_formClosure {t : SesquilinearForm H} (hsem : t.IsSemibounded)
    (ht : IsClosableForm t) (hne : t.domain ≠ ⊥) :
    (formClosure t hsem ht).lowerBound = t.lowerBound := by
  obtain ⟨hdom, _⟩ := (formExtends_def t (formClosure t hsem ht)).mp
    (formExtends_formClosure t hsem ht)
  have hne_cl : (formClosure t hsem ht).domain ≠ ⊥ := fun hbot ↦ by
    apply hne
    rw [eq_bot_iff]
    exact hdom.trans hbot.le
  apply le_antisymm
  · exact SesquilinearForm.le_lowerBound_of_hasLowerBound
      ((hasLowerBound_formClosure_iff hsem ht _).mp
        (SesquilinearForm.hasLowerBound_lowerBound (isSemibounded_formClosure t hsem ht))) hne
  · exact SesquilinearForm.le_lowerBound_of_hasLowerBound
      ((hasLowerBound_formClosure_iff hsem ht t.lowerBound).mpr
        (SesquilinearForm.hasLowerBound_lowerBound hsem)) hne_cl

/-- Domain characterization of `formClosure`: `x ∈ dom (bar t)` iff there exists `φ_n ∈ dom t`
with `φ_n →_t x` (`Lemma closure`, `main.tex:596-598`). -/
theorem mem_domain_formClosure_iff {t : SesquilinearForm H} (hsem : t.IsSemibounded)
    (ht : IsClosableForm t) (x : H) :
    x ∈ (formClosure t hsem ht).domain ↔ ∃ φ : ℕ → t.domain, TendstoInForm t φ x := by
  obtain ⟨_, K, _, _, _, Q₀, _, hclos, hQ₀, hcl⟩ := formClosure_exists_closure_rep t hsem ht
  rw [← hcl.isRepresentingMap.domain_eq]
  constructor
  · intro hx
    obtain ⟨η, hxlim, hQlim⟩ := exists_graph_closure_seq hclos ⟨x, hx⟩
    let φ : ℕ → t.domain :=
      fun n ↦ ⟨(η n).1, (SetLike.ext_iff.mp hQ₀.isRepresentingMap.domain_eq _).mp (η n).2⟩
    exact ⟨φ, (tendstoInForm_iff_tendsto_and_cauchySeq hQ₀.isRepresentingMap φ x).mpr
      ⟨hxlim, hQlim.cauchySeq⟩⟩
  · rintro ⟨φ, hφ⟩
    obtain ⟨h, _, hh_mem, _, _, _, _⟩ := expl_tendsto_form hQ₀.isRepresentingMap hφ hφ
    rw [hclos.graph_closure_eq_closure_graph] at hh_mem
    obtain ⟨z, hz1, _⟩ := (LinearPMap.mem_graph_iff Q₀.closure).mp hh_mem
    have hz1' : (z : H) = x := hz1
    rw [← hz1']
    exact z.2

/-- Limit formula `\label{rep1a}` (`main.tex:599-603`): if `φ_n →_t x` and `ψ_n →_t y`, then
`t[φ_n, ψ_n] → (bar t)[x, y]`. -/
theorem tendsto_form_formClosure {t : SesquilinearForm H} (hsem : t.IsSemibounded)
    (ht : IsClosableForm t) {φ ψ : ℕ → t.domain} {x y : H}
    (hφ : TendstoInForm t φ x) (hψ : TendstoInForm t ψ y)
    (hx : x ∈ (formClosure t hsem ht).domain :=
      (mem_domain_formClosure_iff hsem ht x).mpr ⟨φ, hφ⟩)
    (hy : y ∈ (formClosure t hsem ht).domain :=
      (mem_domain_formClosure_iff hsem ht y).mpr ⟨ψ, hψ⟩) :
    Tendsto (fun n ↦ t.form (φ n) (ψ n)) atTop
      (𝓝 ((formClosure t hsem ht).form ⟨x, hx⟩ ⟨y, hy⟩)) := by
  obtain ⟨c, K, _, _, _, Q₀, _, hclos, hQ₀, hcl⟩ := formClosure_exists_closure_rep t hsem ht
  have hdom : Q₀.closure.domain = (formClosure t hsem ht).domain :=
    hcl.isRepresentingMap.domain_eq
  let hxQ : Q₀.closure.domain := ⟨x, (SetLike.ext_iff.mp hdom _).mpr hx⟩
  let hyQ : Q₀.closure.domain := ⟨y, (SetLike.ext_iff.mp hdom _).mpr hy⟩
  have hform : (formClosure t hsem ht).form ⟨x, hx⟩ ⟨y, hy⟩ =
      (c : ℂ) * ⟪y, x⟫_ℂ + ⟪Q₀.closure hyQ, Q₀.closure hxQ⟫_ℂ :=
    hcl.isRepresentingMap.form_eq hxQ hyQ
  obtain ⟨h, k, hh_mem, hk_mem, _, _, hlim⟩ :=
    expl_tendsto_form hQ₀.isRepresentingMap hφ hψ
  rw [hclos.graph_closure_eq_closure_graph] at hh_mem hk_mem
  obtain ⟨zx, hzx1, hzx2⟩ := (LinearPMap.mem_graph_iff Q₀.closure).mp hh_mem
  obtain ⟨zy, hzy1, hzy2⟩ := (LinearPMap.mem_graph_iff Q₀.closure).mp hk_mem
  have hh_eq : Q₀.closure hxQ = h := by
    have hzx2' : Q₀.closure zx = h := hzx2
    rw [← hzx2']
    congr 1
    exact Subtype.ext (hzx1 : (zx : H) = x).symm
  have hk_eq : Q₀.closure hyQ = k := by
    have hzy2' : Q₀.closure zy = k := hzy2
    rw [← hzy2']
    congr 1
    exact Subtype.ext (hzy1 : (zy : H) = y).symm
  rwa [hform, hh_eq, hk_eq]

/-- Representation `\label{rep1}` (`main.tex:606-619`): for ANY `c` and ANY representing map
`Q : H →ₗ.[ℂ] K` of `t - c` into a Hilbert space `K`, `Q` is closable and `Q.closure` represents
`(formClosure t) - c`. -/
theorem isRepresentingMap_formClosure_closure {t : SesquilinearForm H} (hsem : t.IsSemibounded)
    (ht : IsClosableForm t) {c : ℝ} {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] {Q : H →ₗ.[ℂ] K}
    (hQ : IsRepresentingMap t c Q) :
    Q.IsClosable ∧ IsRepresentingMap (formClosure t hsem ht) c Q.closure := by
  have hclos : Q.IsClosable := (isClosableForm_iff_isClosable hQ).mp ht
  refine ⟨hclos, ?_⟩
  have hdom : Q.closure.domain = (formClosure t hsem ht).domain := by
    ext x
    rw [mem_domain_formClosure_iff hsem ht x]
    constructor
    · intro hx
      obtain ⟨η, hxlim, hQlim⟩ := exists_graph_closure_seq hclos ⟨x, hx⟩
      let φ : ℕ → t.domain :=
        fun n ↦ ⟨(η n).1, (SetLike.ext_iff.mp hQ.domain_eq _).mp (η n).2⟩
      exact ⟨φ, (tendstoInForm_iff_tendsto_and_cauchySeq hQ φ x).mpr
        ⟨hxlim, hQlim.cauchySeq⟩⟩
    · rintro ⟨φ, hφ⟩
      obtain ⟨h, _, hh_mem, _, _, _, _⟩ := expl_tendsto_form hQ hφ hφ
      rw [hclos.graph_closure_eq_closure_graph] at hh_mem
      obtain ⟨z, hz1, _⟩ := (LinearPMap.mem_graph_iff Q.closure).mp hh_mem
      have hz1' : (z : H) = x := hz1
      rw [← hz1']
      exact z.2
  rw [isRepresentingMap_def]
  refine ⟨hdom, fun φ ψ ↦ ?_⟩
  obtain ⟨ηφ, hηφ_x, hQφ⟩ := exists_graph_closure_seq hclos φ
  obtain ⟨ηψ, hηψ_y, hQψ⟩ := exists_graph_closure_seq hclos ψ
  let σφ : ℕ → t.domain :=
    fun n ↦ ⟨(ηφ n).1, (SetLike.ext_iff.mp hQ.domain_eq _).mp (ηφ n).2⟩
  let σψ : ℕ → t.domain :=
    fun n ↦ ⟨(ηψ n).1, (SetLike.ext_iff.mp hQ.domain_eq _).mp (ηψ n).2⟩
  have htfφ : TendstoInForm t σφ (φ : H) :=
    (tendstoInForm_iff_tendsto_and_cauchySeq hQ σφ (φ : H)).mpr ⟨hηφ_x, hQφ.cauchySeq⟩
  have htfψ : TendstoInForm t σψ (ψ : H) :=
    (tendstoInForm_iff_tendsto_and_cauchySeq hQ σψ (ψ : H)).mpr ⟨hηψ_y, hQψ.cauchySeq⟩
  have hlim_bar := tendsto_form_formClosure hsem ht htfφ htfψ
    ((SetLike.ext_iff.mp hdom _).mp φ.2) ((SetLike.ext_iff.mp hdom _).mp ψ.2)
  have hlim_rep : Tendsto (fun n ↦ t.form (σφ n) (σψ n) - (c : ℂ) * ⟪(σψ n : H), (σφ n : H)⟫_ℂ)
      atTop (𝓝 ⟪Q.closure ψ, Q.closure φ⟫_ℂ) :=
    (hQψ.inner hQφ).congr fun n ↦ (hQ.shiftSub_form_eq (ηφ n) (ηψ n)).symm
  have hlim_sub : Tendsto (fun n ↦ t.form (σφ n) (σψ n) - (c : ℂ) * ⟪(σψ n : H), (σφ n : H)⟫_ℂ)
      atTop (𝓝 ((formClosure t hsem ht).form
        ⟨φ.1, (SetLike.ext_iff.mp hdom _).mp φ.2⟩
        ⟨ψ.1, (SetLike.ext_iff.mp hdom _).mp ψ.2⟩ -
        (c : ℂ) * ⟪(ψ : H), (φ : H)⟫_ℂ)) :=
    hlim_bar.sub (tendsto_const_nhds.mul (hηψ_y.inner hηφ_x))
  exact tendsto_nhds_unique hlim_sub hlim_rep

theorem isMinimalRepresentingMap_formClosure_closure {t : SesquilinearForm H}
    (hsem : t.IsSemibounded) (ht : IsClosableForm t) {c : ℝ} {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] {Q : H →ₗ.[ℂ] K}
    (hQ : IsMinimalRepresentingMap t c Q) :
    IsMinimalRepresentingMap (formClosure t hsem ht) c Q.closure := by
  rw [isMinimalRepresentingMap_def]
  refine ⟨(isRepresentingMap_formClosure_closure hsem ht hQ.isRepresentingMap).2, ?_⟩
  have hsub : (LinearMap.range Q.toFun : Set K) ⊆ LinearMap.range Q.closure.toFun := by
    rintro _ ⟨φ, rfl⟩
    exact ⟨⟨φ.1, Q.le_closure.1 φ.2⟩, (Q.le_closure.2 rfl).symm⟩
  exact hQ.denseRange.mono hsub

/-- Representation-independent identity `bar t = formOfRep c Q.closure` for any representing map
`Q` of `t - c`. -/
theorem formClosure_eq_formOfRep_closure {t : SesquilinearForm H} (hsem : t.IsSemibounded)
    (ht : IsClosableForm t) {c : ℝ} {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] {Q : H →ₗ.[ℂ] K}
    (hQ : IsRepresentingMap t c Q) :
    formClosure t hsem ht = formOfRep c Q.closure :=
  eq_formOfRep_of_isRepresentingMap (isRepresentingMap_formClosure_closure hsem ht hQ).2

/-- `formClosure` is the smallest closed semibounded extension of `t` (`Lemma closure`). -/
theorem formExtends_formClosure_of_isClosedForm {t t' : SesquilinearForm H}
    (hsem : t.IsSemibounded) (ht : IsClosableForm t)
    (hext : FormExtends t t') (hsem' : t'.IsSemibounded) (hcl' : IsClosedForm t') :
    FormExtends (formClosure t hsem ht) t' := by
  obtain ⟨c', hc'⟩ := (SesquilinearForm.isSemibounded_def t').mp hsem'
  obtain ⟨hdom_ext, hagree_ext⟩ := (formExtends_def t t').mp hext
  obtain ⟨K', _, _, _, Q', hQ'⟩ := exists_minimalRepresentingMap t' hc'
  have hle_dom : t.domain ≤ Q'.domain := by
    rw [hQ'.isRepresentingMap.domain_eq]
    exact hdom_ext
  let Q : H →ₗ.[ℂ] K' := Q'.domRestrict t.domain
  have hQ_dom : Q.domain = t.domain := inf_of_le_left hle_dom
  have hQ_rep : IsRepresentingMap t c' Q := by
    rw [isRepresentingMap_def]
    refine ⟨hQ_dom, fun φ ψ ↦ ?_⟩
    let φt : t.domain := ⟨φ.1, (SetLike.ext_iff.mp hQ_dom _).mp φ.2⟩
    let ψt : t.domain := ⟨ψ.1, (SetLike.ext_iff.mp hQ_dom _).mp ψ.2⟩
    let φ' : Q'.domain := ⟨φ.1, (SetLike.ext_iff.mp hQ'.isRepresentingMap.domain_eq _).mpr
      (hdom_ext φt.2)⟩
    let ψ' : Q'.domain := ⟨ψ.1, (SetLike.ext_iff.mp hQ'.isRepresentingMap.domain_eq _).mpr
      (hdom_ext ψt.2)⟩
    have h1 := hQ'.isRepresentingMap.shiftSub_form_eq φ' ψ'
    have h2 := hagree_ext φt ψt
    have h1' : t'.form ⟨φ.1, hdom_ext φt.2⟩ ⟨ψ.1, hdom_ext ψt.2⟩ -
        (c' : ℂ) * ⟪(ψ : H), (φ : H)⟫_ℂ = ⟪Q' ψ', Q' φ'⟫_ℂ := h1
    rw [h2] at h1'
    have hQφ : Q φ = Q' φ' := rfl
    have hQψ : Q ψ = Q' ψ' := rfl
    rw [hQφ, hQψ]
    exact h1'
  have hQ'_cl : Q'.IsClosed := (isClosedForm_iff_isClosed hQ'.isRepresentingMap).mp hcl'
  have hle_Q : Q ≤ Q' := LinearPMap.domRestrict_le
  have hQ'_closure : Q'.closure = Q' := by
    apply LinearPMap.eq_of_eq_graph
    rw [← hQ'_cl.isClosable.graph_closure_eq_closure_graph]
    exact hQ'_cl.submodule_topologicalClosure_eq
  have hQ_cl : Q.closure ≤ Q' := by
    have hmono := LinearPMap.IsClosable.closure_mono hQ'_cl.isClosable hle_Q
    rwa [hQ'_closure] at hmono
  have hcl_rep := (isRepresentingMap_formClosure_closure hsem ht hQ_rep).2
  have hdom_cl : (formClosure t hsem ht).domain ≤ t'.domain := by
    rw [← hcl_rep.domain_eq, ← hQ'.isRepresentingMap.domain_eq]
    exact hQ_cl.1
  rw [formExtends_def]
  refine ⟨hdom_cl, fun φ ψ ↦ ?_⟩
  let φc : Q.closure.domain := ⟨φ.1, (SetLike.ext_iff.mp hcl_rep.domain_eq _).mpr φ.2⟩
  let ψc : Q.closure.domain := ⟨ψ.1, (SetLike.ext_iff.mp hcl_rep.domain_eq _).mpr ψ.2⟩
  let φ' : Q'.domain := ⟨φ.1, (SetLike.ext_iff.mp hQ'.isRepresentingMap.domain_eq _).mpr
    (hdom_cl φ.2)⟩
  let ψ' : Q'.domain := ⟨ψ.1, (SetLike.ext_iff.mp hQ'.isRepresentingMap.domain_eq _).mpr
    (hdom_cl ψ.2)⟩
  have hQcφ : Q.closure φc = Q' φ' := hQ_cl.2 rfl
  have hQcψ : Q.closure ψc = Q' ψ' := hQ_cl.2 rfl
  have hf_bar := hcl_rep.form_eq φc ψc
  have hf' := hQ'.isRepresentingMap.form_eq φ' ψ'
  rw [hQcφ, hQcψ] at hf_bar
  change t'.form _ _ = (formClosure t hsem ht).form φ ψ
  convert hf'.trans hf_bar.symm using 2

/-- Uniqueness of closure: any closed semibounded extension of `t` with domain inside
`(formClosure t hsem ht).domain` equals `formClosure t hsem ht`. -/
theorem eq_formClosure_of_isClosedForm {t t' : SesquilinearForm H}
    (hsem : t.IsSemibounded) (ht : IsClosableForm t)
    (hext : FormExtends t t') (hsem' : t'.IsSemibounded) (hcl' : IsClosedForm t')
    (hdom : t'.domain ≤ (formClosure t hsem ht).domain) :
    t' = formClosure t hsem ht := by
  have hext1 := formExtends_formClosure_of_isClosedForm hsem ht hext hsem' hcl'
  obtain ⟨_, hagree1⟩ := (formExtends_def (formClosure t hsem ht) t').mp hext1
  refine formExtends_antisymm ?_ hext1
  rw [formExtends_def]
  refine ⟨hdom, fun φ ψ ↦ ?_⟩
  exact (hagree1 ⟨φ.1, hdom φ.2⟩ ⟨ψ.1, hdom ψ.2⟩).symm

/-- Shift equivariance of form closure (`main.tex:638-640`):
`overline{t - a} = (bar t) - a`. -/
theorem formClosure_shiftSub (t : SesquilinearForm H) (hsem : t.IsSemibounded)
    (ht : IsClosableForm t) (a : ℝ) :
    formClosure (t.shiftSub a) ((SesquilinearForm.isSemibounded_shiftSub_iff t a).mpr hsem)
      ((isClosableForm_shiftSub_iff t a).mpr ht) =
      (formClosure t hsem ht).shiftSub a := by
  obtain ⟨c, hc⟩ := (SesquilinearForm.isSemibounded_def t).mp hsem
  obtain ⟨K, _, _, _, Q, hQ⟩ := exists_minimalRepresentingMap t hc
  have hQa : IsRepresentingMap (t.shiftSub a) (c - a) Q := by
    rw [isRepresentingMap_def]
    refine ⟨hQ.isRepresentingMap.domain_eq, fun φ ψ ↦ ?_⟩
    have hmemφ : (φ : H) ∈ t.domain := (SetLike.ext_iff.mp hQ.isRepresentingMap.domain_eq _).mp φ.2
    have hmemψ : (ψ : H) ∈ t.domain := (SetLike.ext_iff.mp hQ.isRepresentingMap.domain_eq _).mp ψ.2
    change t.form ⟨φ.1, hmemφ⟩ ⟨ψ.1, hmemψ⟩ - (a : ℂ) * ⟪(ψ : H), (φ : H)⟫_ℂ -
      ((c - a : ℝ) : ℂ) * ⟪(ψ : H), (φ : H)⟫_ℂ = ⟪Q ψ, Q φ⟫_ℂ
    have hs := hQ.isRepresentingMap.form_eq φ ψ
    change t.form ⟨φ.1, _⟩ ⟨ψ.1, _⟩ = (c : ℂ) * ⟪(ψ : H), (φ : H)⟫_ℂ + ⟪Q ψ, Q φ⟫_ℂ at hs
    rw [hs]
    push_cast
    ring
  rw [formClosure_eq_formOfRep_closure hsem ht hQ.isRepresentingMap,
    formClosure_eq_formOfRep_closure
      ((SesquilinearForm.isSemibounded_shiftSub_iff t a).mpr hsem)
      ((isClosableForm_shiftSub_iff t a).mpr ht) hQa,
    formOfRep_shiftSub]

theorem formClosure_shiftAdd (t : SesquilinearForm H) (hsem : t.IsSemibounded)
    (ht : IsClosableForm t) (a : ℝ) :
    formClosure (t.shiftAdd a) ((SesquilinearForm.isSemibounded_shiftAdd_iff t a).mpr hsem)
      ((isClosableForm_shiftAdd_iff t a).mpr ht) =
      (formClosure t hsem ht).shiftAdd a :=
  formClosure_shiftSub t hsem ht (-a)

/-! ### Form cores and monotonicity of closure -/

/-- For a closed semibounded form `t`, a submodule `D ≤ t.domain` is a form core for `t`
(`main.tex:648-651`) if the closure of `t.restrict D` equals `t`. -/
def IsFormCore (t : SesquilinearForm H) (_hsem : t.IsSemibounded) (_hcl : IsClosedForm t)
    (D : Submodule ℂ H) : Prop :=
  D ≤ t.domain ∧
    ∀ (hsemD : (t.restrict D).IsSemibounded) (htD : IsClosableForm (t.restrict D)),
      formClosure (t.restrict D) hsemD htD = t

theorem isFormCore_def (t : SesquilinearForm H) (hsem : t.IsSemibounded) (hcl : IsClosedForm t)
    (D : Submodule ℂ H) :
    IsFormCore t hsem hcl D ↔
      D ≤ t.domain ∧
        ∀ (hsemD : (t.restrict D).IsSemibounded) (htD : IsClosableForm (t.restrict D)),
          formClosure (t.restrict D) hsemD htD = t := Iff.rfl

theorem formExtends_restrict (t : SesquilinearForm H) (D : Submodule ℂ H) :
    FormExtends (t.restrict D) t := by
  rw [formExtends_def]
  exact ⟨inf_le_left, fun _ _ ↦ rfl⟩

theorem isClosableForm_restrict_of_isClosedForm {t : SesquilinearForm H}
    (hsem : t.IsSemibounded) (hcl : IsClosedForm t) (D : Submodule ℂ H) :
    IsClosableForm (t.restrict D) :=
  isClosableForm_of_extends_isClosedForm (formExtends_restrict t D) hsem hcl

/-- Equivalence of form cores and operator cores (`main.tex:656-664`): `D` is a form core for a
closed semibounded form `t` iff `D` is an operator core (`Q.HasCore D`) for any representing map
`Q` of `t - c`. -/
theorem isFormCore_iff_hasCore {t : SesquilinearForm H} (hsem : t.IsSemibounded)
    (hcl : IsClosedForm t) {c : ℝ} {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] {Q : H →ₗ.[ℂ] K}
    (hQ : IsRepresentingMap t c Q) (D : Submodule ℂ H) :
    IsFormCore t hsem hcl D ↔ Q.HasCore D := by
  have hQ_cl : Q.IsClosed := (isClosedForm_iff_isClosed hQ).mp hcl
  have hdom_eq : D ≤ t.domain ↔ D ≤ Q.domain := by rw [hQ.domain_eq]
  have mk_res_rep : ∀ (hD : D ≤ t.domain),
      IsRepresentingMap (t.restrict D) c (Q.domRestrict D) := fun hD ↦ by
    have hQres_dom : (Q.domRestrict D).domain = (t.restrict D).domain := by
      rw [LinearPMap.domRestrict_domain, SesquilinearForm.restrict_domain, hQ.domain_eq, inf_comm]
    rw [isRepresentingMap_def]
    refine ⟨hQres_dom, fun φ ψ ↦ ?_⟩
    let φt : (t.restrict D).domain := ⟨φ.1, (SetLike.ext_iff.mp hQres_dom _).mp φ.2⟩
    let ψt : (t.restrict D).domain := ⟨ψ.1, (SetLike.ext_iff.mp hQres_dom _).mp ψ.2⟩
    let φQ : Q.domain := ⟨φ.1, (SetLike.ext_iff.mp hQ.domain_eq _).mpr φt.2.1⟩
    let ψQ : Q.domain := ⟨ψ.1, (SetLike.ext_iff.mp hQ.domain_eq _).mpr ψt.2.1⟩
    have h1 := hQ.shiftSub_form_eq φQ ψQ
    change (t.restrict D).form φt ψt - (c : ℂ) * ⟪(ψ : H), (φ : H)⟫_ℂ =
      ⟪(Q.domRestrict D) ψ, (Q.domRestrict D) φ⟫_ℂ
    rw [SesquilinearForm.restrict_form]
    have hQφ : (Q.domRestrict D) φ = Q φQ := rfl
    have hQψ : (Q.domRestrict D) ψ = Q ψQ := rfl
    rw [hQφ, hQψ]
    exact h1
  rw [isFormCore_def]
  constructor
  · rintro ⟨hD, hcore⟩
    have hD_Q : D ≤ Q.domain := hdom_eq.mp hD
    refine ⟨hD_Q, ?_⟩
    have hQres_rep := mk_res_rep hD
    have hsemD := hsem.restrict D
    have htD := isClosableForm_restrict_of_isClosedForm hsem hcl D
    have hres_cl := (isRepresentingMap_formClosure_closure hsemD htD hQres_rep).2
    rw [hcore hsemD htD] at hres_cl
    have hcl_dom : (Q.domRestrict D).closure.domain = Q.domain :=
      hres_cl.domain_eq.trans hQ.domain_eq.symm
    have hle_res : Q.domRestrict D ≤ Q := LinearPMap.domRestrict_le
    have hcl_le : (Q.domRestrict D).closure ≤ Q := by
      have hmono := LinearPMap.IsClosable.closure_mono hQ_cl.isClosable hle_res
      have hQ_closure : Q.closure = Q := by
        apply LinearPMap.eq_of_eq_graph
        rw [← hQ_cl.isClosable.graph_closure_eq_closure_graph]
        exact hQ_cl.submodule_topologicalClosure_eq
      rwa [hQ_closure] at hmono
    exact LinearPMap.ext hcl_dom fun {x} hx hy ↦ hcl_le.2 rfl
  · intro ⟨hD_Q, hcore⟩
    have hD : D ≤ t.domain := hdom_eq.mpr hD_Q
    refine ⟨hD, fun hsemD htD ↦ ?_⟩
    rw [formClosure_eq_formOfRep_closure hsemD htD (mk_res_rep hD), hcore]
    exact (eq_formOfRep_of_isRepresentingMap hQ).symm

/-- Contractive domination is preserved by operator closure (`main.tex:758-760`). -/
theorem isContractivelyDominated_closure {K₁ K₂ : Type*}
    [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁]
    [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂]
    {Q₁ : H →ₗ.[ℂ] K₁} {Q₂ : H →ₗ.[ℂ] K₂}
    (h1 : Q₁.IsClosable) (h2 : Q₂.IsClosable)
    (hcd : IsContractivelyDominated Q₁ Q₂) :
    IsContractivelyDominated Q₁.closure Q₂.closure := by
  obtain ⟨V, hVnorm, hVQ, _⟩ := exists_contraction_of_isContractivelyDominated hcd
  have hstep : ∀ x : Q₂.closure.domain, ∃ z : Q₁.closure.domain,
      (z : H) = (x : H) ∧ Q₁.closure z = V (Q₂.closure x) := by
    intro x
    obtain ⟨η, hx_lim, hQ₂_lim⟩ := exists_graph_closure_seq h2 x
    have hV_lim : Tendsto (fun n ↦ Q₁ ⟨(η n).1,
        ((isContractivelyDominated_def Q₁ Q₂).mp hcd).1 (η n).2⟩)
        atTop (𝓝 (V (Q₂.closure x))) :=
      (V.continuous.continuousAt.tendsto.comp hQ₂_lim).congr fun n ↦ hVQ (η n)
    have hmem1 : ((x : H), V (Q₂.closure x)) ∈ Q₁.graph.topologicalClosure :=
      Q₁.graph.isClosed_topologicalClosure.mem_of_tendsto (hx_lim.prodMk_nhds hV_lim)
        (Filter.Eventually.of_forall fun n ↦ Submodule.le_topologicalClosure _
          (Q₁.mem_graph ⟨(η n).1, ((isContractivelyDominated_def Q₁ Q₂).mp hcd).1 (η n).2⟩))
    rw [h1.graph_closure_eq_closure_graph] at hmem1
    obtain ⟨z, hz1, hz2⟩ := (LinearPMap.mem_graph_iff Q₁.closure).mp hmem1
    exact ⟨z, hz1, hz2⟩
  rw [isContractivelyDominated_def]
  have hdom : Q₂.closure.domain ≤ Q₁.closure.domain := by
    intro x hx
    obtain ⟨z, hz1, _⟩ := hstep ⟨x, hx⟩
    have hz1' : (z : H) = x := hz1
    rw [← hz1']
    exact z.2
  refine ⟨hdom, fun x ↦ ?_⟩
  obtain ⟨z, hz1, hz2⟩ := hstep x
  have hQ₁_eq : Q₁.closure ⟨x.1, hdom x.2⟩ = V (Q₂.closure x) := by
    rw [← hz2]
    congr 1
    exact Subtype.ext hz1.symm
  rw [hQ₁_eq]
  exact (V.le_opNorm (Q₂.closure x)).trans
    ((mul_le_mul_of_nonneg_right hVnorm (norm_nonneg _)).trans_eq (one_mul _))

/-- Monotonicity of form closure (`\label{prec1+}`, `main.tex:755-760`): if `t₁ ≤ t₂` for closable
semibounded forms, then `bar t₁ ≤ bar t₂`. -/
theorem formLe_formClosure {t₁ t₂ : SesquilinearForm H}
    (hsem₁ : t₁.IsSemibounded) (ht₁ : IsClosableForm t₁)
    (hsem₂ : t₂.IsSemibounded) (ht₂ : IsClosableForm t₂)
    (hle : FormLe t₁ t₂) :
    FormLe (formClosure t₁ hsem₁ ht₁) (formClosure t₂ hsem₂ ht₂) := by
  obtain ⟨c₁, hc₁⟩ := (SesquilinearForm.isSemibounded_def t₁).mp hsem₁
  have hc₂ : t₂.HasLowerBound c₁ := hc₁.of_formLe hle
  obtain ⟨K₁, _, _, _, Q₁, hQ₁⟩ := exists_minimalRepresentingMap t₁ hc₁
  obtain ⟨K₂, _, _, _, Q₂, hQ₂⟩ := exists_minimalRepresentingMap t₂ hc₂
  obtain ⟨h1, hcl1⟩ := isRepresentingMap_formClosure_closure hsem₁ ht₁ hQ₁.isRepresentingMap
  obtain ⟨h2, hcl2⟩ := isRepresentingMap_formClosure_closure hsem₂ ht₂ hQ₂.isRepresentingMap
  have hcd := (formLe_iff_isContractivelyDominated hQ₁.isRepresentingMap hQ₂.isRepresentingMap).mp
    hle
  exact (formLe_iff_isContractivelyDominated hcl1 hcl2).mpr
    (isContractivelyDominated_closure h1 h2 hcd)

end FormClosures

end Papers.arxiv_2401_00584
