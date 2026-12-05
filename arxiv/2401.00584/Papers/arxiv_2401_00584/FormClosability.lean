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

public import Papers.arxiv_2401_00584.FormConvergence
public import PaperLib.Analysis.UnboundedOperator.LinearRelation

/-!
# Closability, Closedness, and Singularity via Representing Maps

Characterizes form convergence, closability and closedness (`Lemma repform0`), singularity
(`Lemma repform01`), and non-closable indeterminacy (`Remark expl`) in terms of a
representing map `Q : H →ₗ.[ℂ] K` and its relation closure `Q.graph.topologicalClosure`.

## Main declarations

* `Papers.arxiv_2401_00584.tendstoInForm_iff_tendsto_and_cauchySeq`: characterization of
  `φ_n →_t x` via `φ_n → x` and Cauchy convergence of `(Q φ_n)`.
* `Papers.arxiv_2401_00584.isClosableForm_iff_isClosable`, `isClosedForm_iff_isClosed`:
  `Lemma repform0`.
* `Papers.arxiv_2401_00584.isClosableForm_of_extends_isClosedForm`: forms admitting a closed
  semibounded extension are closable.
* `Papers.arxiv_2401_00584.isSingularForm_iff_isRelSingular`,
  `IsSingularForm.lowerBound_eq_zero`: `Lemma repform01` and `\label{mq}`.
* `Papers.arxiv_2401_00584.isSingularForm_iff_range_le_relIndet`, `expl_tendsto_form`,
  `expl_non_closable_indeterminacy`: `Remark expl`.

## Source correspondence

Corresponds to Section 2 of `arXiv:2401.00584` (`main.tex:564-804`).

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open Complex Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Papers.arxiv_2401_00584

section FormClosability

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-! ### Form convergence and `Lemma repform0` -/

/-- Equivalence `φ_n →_t x` iff `φ_n → x` in `H` and `(Q φ_n)` is Cauchy in `K`
(`main.tex:576-580`). -/
theorem tendstoInForm_iff_tendsto_and_cauchySeq {t : SesquilinearForm H} {c : ℝ} {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] {Q : H →ₗ.[ℂ] K}
    (hQ : IsRepresentingMap t c Q) (φ : ℕ → t.domain) (x : H) :
    TendstoInForm t φ x ↔
      Tendsto (fun n ↦ (φ n : H)) atTop (𝓝 x) ∧
        CauchySeq (fun n ↦ Q ⟨(φ n).1, (SetLike.ext_iff.mp hQ.domain_eq _).mpr (φ n).2⟩) := by
  let φc : ℕ → (t.shiftSub c).domain := fun n ↦ ⟨(φ n).1, (φ n).2⟩
  have hshift : TendstoInForm (t.shiftSub c) φc x ↔ TendstoInForm t φ x :=
    tendstoInForm_shiftSub_iff t c φ x
  rw [← hshift, tendstoInForm_def]
  refine and_congr_right fun _ ↦ ?_
  have hdiag (p : ℕ × ℕ) : (t.shiftSub c).diag (φc p.1 - φc p.2) =
      ((‖Q ⟨(φ p.1).1, (SetLike.ext_iff.mp hQ.domain_eq _).mpr (φ p.1).2⟩ -
        Q ⟨(φ p.2).1, (SetLike.ext_iff.mp hQ.domain_eq _).mpr (φ p.2).2⟩‖ ^ 2 : ℝ) : ℂ) := by
    have hmem : ((φc p.1 - φc p.2 : (t.shiftSub c).domain) : H) ∈ Q.domain :=
      (SetLike.ext_iff.mp hQ.domain_eq _).mpr (φc p.1 - φc p.2).2
    have hd := hQ.shiftSub_diag_eq ⟨(φc p.1 - φc p.2).1, hmem⟩
    have hsub2 : (⟨(φc p.1 - φc p.2).1, hmem⟩ : Q.domain) =
        ⟨(φ p.1).1, (SetLike.ext_iff.mp hQ.domain_eq _).mpr (φ p.1).2⟩ -
        ⟨(φ p.2).1, (SetLike.ext_iff.mp hQ.domain_eq _).mpr (φ p.2).2⟩ := Subtype.ext rfl
    have hd' : (t.shiftSub c).diag (φc p.1 - φc p.2) =
        ((‖Q ⟨(φc p.1 - φc p.2).1, hmem⟩‖ ^ 2 : ℝ) : ℂ) := by convert hd
    rw [hd', hsub2, Q.map_sub]
  simp only [hdiag, Metric.cauchySeq_iff, Metric.tendsto_atTop, dist_eq_norm, sub_zero,
    Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), Prod.le_def]
  constructor
  · intro h ε hε
    obtain ⟨⟨N₁, N₂⟩, hN⟩ := h (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨max N₁ N₂, fun m hm n hn ↦ ?_⟩
    have hlt := hN (m, n) ⟨le_trans (le_max_left _ _) hm, le_trans (le_max_right _ _) hn⟩
    exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp hlt
  · intro h ε hε
    obtain ⟨N, hN⟩ := h (√ε) (Real.sqrt_pos.mpr hε)
    refine ⟨(N, N), fun p ⟨hp1, hp2⟩ ↦ ?_⟩
    have hlt := hN p.1 hp1 p.2 hp2
    exact (pow_lt_pow_left₀ hlt (norm_nonneg _) two_ne_zero).trans_le
      (by rw [Real.sq_sqrt hε.le])

/-- `Lemma repform0` (a) (`main.tex:570`): `t` is closable iff its representing map `Q_c` into a
Hilbert space `K` is closable. -/
theorem isClosableForm_iff_isClosable {t : SesquilinearForm H} {c : ℝ} {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] {Q : H →ₗ.[ℂ] K}
    (hQ : IsRepresentingMap t c Q) :
    IsClosableForm t ↔ Q.IsClosable := by
  rw [← isClosableForm_shiftSub_iff t c, LinearPMap.isClosable_iff_isRelClosable_graph]
  have hgr : Q.graph = Submodule.ofOperatorPair (Q.domain.subtype) Q.toFun := by
    ext ⟨x, y⟩
    simp only [LinearPMap.mem_graph_iff, Submodule.mem_ofOperatorPair,
      Submodule.coe_subtype, LinearPMap.toFun_eq_coe]
  rw [hgr, Submodule.isRelClosable_ofOperatorPair_iff_cauchySeq, isClosableForm_def]
  constructor
  · intro hclos η hη_lim hη_cau
    let φ : ℕ → t.domain := fun n ↦ ⟨(η n).1, (SetLike.ext_iff.mp hQ.domain_eq _).mp (η n).2⟩
    have htf : TendstoInForm t φ 0 :=
      (tendstoInForm_iff_tendsto_and_cauchySeq hQ φ 0).mpr ⟨hη_lim, hη_cau⟩
    have ht0 : Tendsto (fun n ↦ (t.shiftSub c).diag ⟨(φ n).1, (φ n).2⟩) atTop (𝓝 0) :=
      hclos φ ((tendstoInForm_shiftSub_iff t c φ 0).mpr htf)
    have hdiag (n : ℕ) : (t.shiftSub c).diag ⟨(φ n).1, (φ n).2⟩ =
        ((‖Q (η n)‖ ^ 2 : ℝ) : ℂ) := by
      have hd := hQ.shiftSub_diag_eq (η n)
      convert hd using 2
    have hnorm2 : Tendsto (fun n ↦ ‖Q (η n)‖ ^ 2) atTop (𝓝 0) := by
      have ht0' := ht0.norm
      simp only [hdiag, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), norm_zero] at ht0'
      exact ht0'
    rw [Metric.tendsto_atTop] at hnorm2 ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hnorm2 (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hlt := hN n hn
    rw [dist_zero_right, Real.norm_of_nonneg (sq_nonneg _)] at hlt
    rw [dist_zero_right]
    exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp hlt
  · intro hclos φ hφ
    obtain ⟨hφ_lim, hφ_cau⟩ := (tendstoInForm_iff_tendsto_and_cauchySeq hQ φ 0).mp
      ((tendstoInForm_shiftSub_iff t c φ 0).mp hφ)
    let η : ℕ → Q.domain := fun n ↦ ⟨(φ n).1, (SetLike.ext_iff.mp hQ.domain_eq _).mpr (φ n).2⟩
    have hQ0 : Tendsto (fun n ↦ Q (η n)) atTop (𝓝 0) := hclos η hφ_lim hφ_cau
    have hnorm0 : Tendsto (fun n ↦ ((‖Q (η n)‖ ^ 2 : ℝ) : ℂ)) atTop (𝓝 0) := by
      have hn : Tendsto (fun n ↦ ‖Q (η n)‖) atTop (𝓝 0) := by
        simpa only [norm_zero] using hQ0.norm
      simpa only [Function.comp_def, zero_pow two_ne_zero, Complex.ofReal_zero] using
        Complex.continuous_ofReal.continuousAt.tendsto.comp (hn.pow 2)
    refine hnorm0.congr fun n ↦ ?_
    have hd := hQ.shiftSub_diag_eq (η n)
    have hd' : (t.shiftSub c).diag (φ n) = ((‖Q (η n)‖ ^ 2 : ℝ) : ℂ) := by convert hd
    exact hd'.symm

/-- `Lemma repform0` (b) (`main.tex:571`): `t` is closed iff its representing map `Q_c` into a
Hilbert space `K` is closed. -/
theorem isClosedForm_iff_isClosed {t : SesquilinearForm H} {c : ℝ} {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] {Q : H →ₗ.[ℂ] K}
    (hQ : IsRepresentingMap t c Q) :
    IsClosedForm t ↔ Q.IsClosed := by
  rw [← isClosedForm_shiftSub_iff t c, isClosedForm_def, LinearPMap.IsClosed]
  constructor
  · intro hcl
    rw [← isSeqClosed_iff_isClosed]
    rintro u ⟨x, y⟩ hu hlim
    choose η hη1 hη2 using fun n ↦ (LinearPMap.mem_graph_iff Q).mp (hu n)
    have hx : Tendsto (fun n ↦ ((η n : Q.domain) : H)) atTop (𝓝 x) := by
      have h1 := continuous_fst.continuousAt.tendsto.comp hlim
      exact h1.congr fun n ↦ (hη1 n).symm
    have hy : Tendsto (fun n ↦ Q (η n)) atTop (𝓝 y) := by
      have h2 := continuous_snd.continuousAt.tendsto.comp hlim
      exact h2.congr fun n ↦ (hη2 n).symm
    let φ : ℕ → (t.shiftSub c).domain :=
      fun n ↦ ⟨(η n).1, (SetLike.ext_iff.mp hQ.domain_eq _).mp (η n).2⟩
    have htf : TendstoInForm t φ x :=
      (tendstoInForm_iff_tendsto_and_cauchySeq hQ φ x).mpr ⟨hx, by convert hy.cauchySeq⟩
    obtain ⟨hx_dom, hdiag_lim⟩ := hcl φ x ((tendstoInForm_shiftSub_iff t c φ x).mpr htf)
    have hmemQ : x ∈ Q.domain := (SetLike.ext_iff.mp hQ.domain_eq _).mpr hx_dom
    have hQdiff : Tendsto (fun n ↦ ‖Q (η n) - Q ⟨x, hmemQ⟩‖ ^ 2) atTop (𝓝 0) := by
      have hdiag' : ∀ n, ((t.shiftSub c).diag (φ n - ⟨x, hx_dom⟩)) =
          ((‖Q (η n) - Q ⟨x, hmemQ⟩‖ ^ 2 : ℝ) : ℂ) := fun n ↦ by
        have hs := hQ.shiftSub_diag_eq (η n - ⟨x, hmemQ⟩)
        rw [Q.map_sub] at hs
        convert hs using 2
      have hn := hdiag_lim.norm
      simp only [hdiag', Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), norm_zero] at hn
      exact hn
    have hQlim : Tendsto (fun n ↦ Q (η n)) atTop (𝓝 (Q ⟨x, hmemQ⟩)) := by
      rw [Metric.tendsto_atTop] at hQdiff ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hQdiff (ε ^ 2) (sq_pos_of_pos hε)
      refine ⟨N, fun n hn ↦ ?_⟩
      have hlt := hN n hn
      rw [dist_zero_right, Real.norm_of_nonneg (sq_nonneg _)] at hlt
      rw [dist_eq_norm]
      exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp hlt
    have hy_eq : y = Q ⟨x, hmemQ⟩ := tendsto_nhds_unique hy hQlim
    exact (LinearPMap.mem_graph_iff Q).mpr ⟨⟨x, hmemQ⟩, rfl, hy_eq.symm⟩
  · intro hcl φ x hφ
    obtain ⟨hx_lim, hQ_cau⟩ := (tendstoInForm_iff_tendsto_and_cauchySeq hQ φ x).mp
      ((tendstoInForm_shiftSub_iff t c φ x).mp hφ)
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hQ_cau
    let φQ : ℕ → Q.domain :=
      fun n ↦ ⟨(φ n).1, (SetLike.ext_iff.mp hQ.domain_eq _).mpr (φ n).2⟩
    have hmem : (x, y) ∈ Q.graph := hcl.mem_of_tendsto (hx_lim.prodMk_nhds hy)
      (Filter.Eventually.of_forall fun n ↦ Q.mem_graph (φQ n))
    obtain ⟨z, hz1, hz2⟩ := (LinearPMap.mem_graph_iff Q).mp hmem
    have hz1' : (z : H) = x := hz1
    have hx_dom : x ∈ (t.shiftSub c).domain := by
      rw [← hz1']
      exact (SetLike.ext_iff.mp hQ.domain_eq _).mp z.2
    refine ⟨hx_dom, ?_⟩
    have hQlim : Tendsto (fun n ↦ Q (φQ n) - Q z) atTop (𝓝 0) := by
      rw [hz2]
      simpa only [sub_self] using hy.sub (tendsto_const_nhds (x := y))
    have hQnorm : Tendsto (fun n ↦ ((‖Q (φQ n) - Q z‖ ^ 2 : ℝ) : ℂ)) atTop (𝓝 0) := by
      have hn : Tendsto (fun n ↦ ‖Q (φQ n) - Q z‖) atTop (𝓝 0) := by
        simpa only [norm_zero] using hQlim.norm
      simpa only [Function.comp_def, zero_pow two_ne_zero, Complex.ofReal_zero] using
        Complex.continuous_ofReal.continuousAt.tendsto.comp (hn.pow 2)
    refine hQnorm.congr fun n ↦ ?_
    have hd := hQ.shiftSub_diag_eq (φQ n - z)
    rw [Q.map_sub] at hd
    have hval : ((φ n - ⟨x, hx_dom⟩ : (t.shiftSub c).domain) : H) =
        ((φQ n - z : Q.domain) : H) := by
      change (φ n : H) - x = (φQ n : H) - (z : H)
      rw [hz1']
    have hd' : (t.shiftSub c).diag (φ n - ⟨x, hx_dom⟩) =
        ((‖Q (φQ n) - Q z‖ ^ 2 : ℝ) : ℂ) := by
      convert hd using 2
      exact Subtype.ext hval
    exact hd'.symm

/-- If a semibounded form `t` has a closed semibounded extension `t'`, then `t` is closable
(`main.tex:582-590`). -/
theorem isClosableForm_of_extends_isClosedForm {t t' : SesquilinearForm H}
    (hext : FormExtends t t') (_hsem' : t'.IsSemibounded) (hcl' : IsClosedForm t') :
    IsClosableForm t := by
  obtain ⟨hdom, hagree⟩ := (formExtends_def t t').mp hext
  rw [isClosableForm_def]
  intro φ hφ
  have htf' : TendstoInForm t' (fun n ↦ ⟨(φ n).1, hdom (φ n).2⟩) 0 := by
    rw [tendstoInForm_def]
    refine ⟨hφ.tendsto, hφ.tendsto_diag_sub.congr fun p ↦ ?_⟩
    have heq : (⟨(φ p.1 - φ p.2).1, hdom (φ p.1 - φ p.2).2⟩ : t'.domain) =
        ⟨(φ p.1).1, hdom (φ p.1).2⟩ - ⟨(φ p.2).1, hdom (φ p.2).2⟩ := rfl
    simp only [SesquilinearForm.diag_def]
    rw [← heq, hagree (φ p.1 - φ p.2) (φ p.1 - φ p.2)]
  have hlim' := (isClosableForm_def t').mp hcl'.isClosableForm
    (fun n ↦ ⟨(φ n).1, hdom (φ n).2⟩) htf'
  exact hlim'.congr fun n ↦ by
    simp only [SesquilinearForm.diag_def]
    exact hagree (φ n) (φ n)

/-! ### `Lemma repform01` and `Remark expl` -/

/-- `Lemma repform01` (`main.tex:694-708`): a nonnegative form `t` with representing map
`Q : H →ₗ.[ℂ] K` (at `c = 0`) is singular iff `Q` is singular as a linear relation. -/
theorem isSingularForm_iff_isRelSingular {t : SesquilinearForm H} {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] {Q : H →ₗ.[ℂ] K}
    (ht : t.IsNonnegative) (hQ : IsRepresentingMap t 0 Q) :
    IsSingularForm t ↔ Submodule.IsRelSingular Q.graph := by
  rw [Submodule.isRelSingular_iff_relRange_le_relIndet_topologicalClosure,
    isSingularForm_iff_tendsto_zero ht]
  constructor
  · intro h y hy
    obtain ⟨x, hxy⟩ := Submodule.mem_relRange.mp hy
    obtain ⟨φ, rfl, rfl⟩ := (LinearPMap.mem_graph_iff Q).mp hxy
    let φt : t.domain := ⟨φ.1, (SetLike.ext_iff.mp hQ.domain_eq _).mp φ.2⟩
    obtain ⟨χ, hχ0, hχd⟩ := h φt
    let χQ : ℕ → Q.domain :=
      fun n ↦ ⟨(χ n).1, (SetLike.ext_iff.mp hQ.domain_eq _).mpr (χ n).2⟩
    have hQlim : Tendsto (fun n ↦ Q (χQ n)) atTop (𝓝 (Q φ)) := by
      have hnorm : Tendsto (fun n ↦ ‖Q (χQ n) - Q φ‖ ^ 2) atTop (𝓝 0) := by
        have hdiag (n : ℕ) : t.diag (χ n - φt) = ((‖Q (χQ n) - Q φ‖ ^ 2 : ℝ) : ℂ) := by
          have hs := hQ.shiftSub_diag_eq (χQ n - φ)
          rw [Q.map_sub] at hs
          have h0 : (t.shiftSub 0).diag ⟨(χQ n - φ).1,
              (SetLike.ext_iff.mp hQ.domain_eq _).mp (χQ n - φ).2⟩ =
              t.diag (χ n - φt) := by
            rw [SesquilinearForm.shiftSub_diag]
            simp only [zero_mul, Complex.ofReal_zero, sub_zero]
            congr 1
          rw [← h0]
          exact hs
        have hn := hχd.norm
        simp only [hdiag, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), norm_zero] at hn
        exact hn
      rw [Metric.tendsto_atTop] at hnorm ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hnorm (ε ^ 2) (sq_pos_of_pos hε)
      refine ⟨N, fun n hn ↦ ?_⟩
      have hlt := hN n hn
      rw [dist_zero_right, Real.norm_of_nonneg (sq_nonneg _)] at hlt
      rw [dist_eq_norm]
      exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp hlt
    exact Submodule.mem_relIndet.mpr (Q.graph.isClosed_topologicalClosure.mem_of_tendsto
      (hχ0.prodMk_nhds hQlim) (Filter.Eventually.of_forall fun n ↦
        Submodule.le_topologicalClosure _ (Q.mem_graph (χQ n))))
  · intro h φ
    let φQ : Q.domain := ⟨φ.1, (SetLike.ext_iff.mp hQ.domain_eq _).mpr φ.2⟩
    have hmem : Q φQ ∈ Q.graph.topologicalClosure.relIndet :=
      h (Submodule.mem_relRange.mpr ⟨(φ : H), Q.mem_graph φQ⟩)
    obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp
      (Submodule.mem_relIndet.mp hmem : ((0 : H), _) ∈ closure (Q.graph : Set (H × K)))
    choose η hη1 hη2 using fun n ↦ (LinearPMap.mem_graph_iff Q).mp (hu n)
    let χ : ℕ → t.domain := fun n ↦ ⟨(η n).1, (SetLike.ext_iff.mp hQ.domain_eq _).mp (η n).2⟩
    refine ⟨χ, ?_, ?_⟩
    · exact (continuous_fst.continuousAt.tendsto.comp hlim).congr fun n ↦ (hη1 n).symm
    · have hQlim : Tendsto (fun n ↦ Q (η n) - Q φQ) atTop (𝓝 0) := by
        have h2 := (continuous_snd.continuousAt.tendsto.comp hlim).congr fun n ↦ (hη2 n).symm
        simpa only [sub_self] using h2.sub (tendsto_const_nhds (x := Q φQ))
      have hnorm : Tendsto (fun n ↦ ((‖Q (η n) - Q φQ‖ ^ 2 : ℝ) : ℂ)) atTop (𝓝 0) := by
        have hn : Tendsto (fun n ↦ ‖Q (η n) - Q φQ‖) atTop (𝓝 0) := by
          simpa only [norm_zero] using hQlim.norm
        simpa only [Function.comp_def, zero_pow two_ne_zero, Complex.ofReal_zero] using
          Complex.continuous_ofReal.continuousAt.tendsto.comp (hn.pow 2)
      refine hnorm.congr fun n ↦ ?_
      have hd := hQ.shiftSub_diag_eq (η n - φQ)
      have h0 : (t.shiftSub 0).diag ⟨(η n - φQ).1,
          (SetLike.ext_iff.mp hQ.domain_eq _).mp (η n - φQ).2⟩ = t.diag (χ n - φ) := by
        rw [SesquilinearForm.shiftSub_diag]
        simp only [zero_mul, Complex.ofReal_zero, sub_zero]
        congr 1
      rw [Q.map_sub] at hd
      rw [← h0]
      exact hd.symm

/-- A singular nonnegative form on a nontrivial domain has lower bound `0` (`\label{mq}`,
`main.tex:706-708`). -/
theorem IsSingularForm.lowerBound_eq_zero {t : SesquilinearForm H} (hs : IsSingularForm t)
    (hne : t.domain ≠ ⊥) : t.lowerBound = 0 := by
  have hlb0 : t.HasLowerBound 0 := (SesquilinearForm.isNonnegative_def t).mp hs.isNonnegative
  have hge : 0 ≤ t.lowerBound := SesquilinearForm.le_lowerBound_of_hasLowerBound hlb0 hne
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff t.domain).mp hne
  obtain ⟨ψ, hψ_lim, hψ_diag⟩ := ((isSingularForm_def t).mp hs).2 ⟨x, hx⟩
  have hle_seq : ∀ n, t.lowerBound * ‖(ψ n : H)‖ ^ 2 ≤ (t.diag (ψ n)).re := fun n ↦
    ((SesquilinearForm.hasLowerBound_def t t.lowerBound).mp
      (SesquilinearForm.hasLowerBound_lowerBound hs.isNonnegative.isSemibounded) (ψ n)).2
  have hnorm_lim : Tendsto (fun n ↦ t.lowerBound * ‖(ψ n : H)‖ ^ 2) atTop
      (𝓝 (t.lowerBound * ‖x‖ ^ 2)) :=
    tendsto_const_nhds.mul ((continuous_norm.continuousAt.tendsto.comp hψ_lim).pow 2)
  have hre_lim : Tendsto (fun n ↦ (t.diag (ψ n)).re) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Complex.zero_re] using
      Complex.continuous_re.continuousAt.tendsto.comp hψ_diag
  have hle_lim : t.lowerBound * ‖x‖ ^ 2 ≤ 0 := le_of_tendsto_of_tendsto hnorm_lim hre_lim
    (Filter.Eventually.of_forall hle_seq)
  have hpos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx0)
  have hle : t.lowerBound ≤ 0 := nonpos_of_mul_nonpos_left hle_lim hpos
  exact le_antisymm hle hge

/-- `Remark expl` (`main.tex:798-803`): for nonnegative `t` and representing map `Q`, singularity
of `t` is equivalent to `ran Q ⊂ mul Q^{**}`. -/
theorem isSingularForm_iff_range_le_relIndet {t : SesquilinearForm H} {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] {Q : H →ₗ.[ℂ] K}
    (ht : t.IsNonnegative) (hQ : IsRepresentingMap t 0 Q) :
    IsSingularForm t ↔ LinearMap.range Q.toFun ≤ Q.graph.topologicalClosure.relIndet := by
  rw [isSingularForm_iff_isRelSingular ht hQ,
    Submodule.isRelSingular_iff_relRange_le_relIndet_topologicalClosure]
  have hr : Q.graph.relRange = LinearMap.range Q.toFun := by
    ext y
    rw [Submodule.mem_relRange]
    simp [LinearPMap.mem_graph_iff]
  rw [hr]

/-- `Remark expl` (`\label{expl}`, `main.tex:771-779`): if `φ_n →_t φ` and `ψ_n →_t ψ` and `Q_c`
represents `t - c` into a Hilbert space `K`, then `Q_c φ_n → h` and `Q_c ψ_n → k` in `ran Q_c^{**}`
with `t[φ_n, ψ_n] → c * ⟪ψ, φ⟫_ℂ + ⟪k, h⟫_ℂ`. -/
theorem expl_tendsto_form {t : SesquilinearForm H} {c : ℝ} {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] {Q : H →ₗ.[ℂ] K}
    (hQ : IsRepresentingMap t c Q) {φ ψ : ℕ → t.domain} {x y : H}
    (hφ : TendstoInForm t φ x) (hψ : TendstoInForm t ψ y) :
    ∃ h k : K, (x, h) ∈ Q.graph.topologicalClosure ∧ (y, k) ∈ Q.graph.topologicalClosure ∧
      Tendsto (fun n ↦ Q ⟨(φ n).1, (SetLike.ext_iff.mp hQ.domain_eq _).mpr (φ n).2⟩)
        atTop (𝓝 h) ∧
      Tendsto (fun n ↦ Q ⟨(ψ n).1, (SetLike.ext_iff.mp hQ.domain_eq _).mpr (ψ n).2⟩)
        atTop (𝓝 k) ∧
      Tendsto (fun n ↦ t.form (φ n) (ψ n)) atTop (𝓝 ((c : ℂ) * ⟪y, x⟫_ℂ + ⟪k, h⟫_ℂ)) := by
  obtain ⟨hx_lim, hφ_cau⟩ := (tendstoInForm_iff_tendsto_and_cauchySeq hQ φ x).mp hφ
  obtain ⟨hy_lim, hψ_cau⟩ := (tendstoInForm_iff_tendsto_and_cauchySeq hQ ψ y).mp hψ
  obtain ⟨h, hh⟩ := cauchySeq_tendsto_of_complete hφ_cau
  obtain ⟨k, hk⟩ := cauchySeq_tendsto_of_complete hψ_cau
  let φQ : ℕ → Q.domain := fun n ↦ ⟨(φ n).1, (SetLike.ext_iff.mp hQ.domain_eq _).mpr (φ n).2⟩
  let ψQ : ℕ → Q.domain := fun n ↦ ⟨(ψ n).1, (SetLike.ext_iff.mp hQ.domain_eq _).mpr (ψ n).2⟩
  refine ⟨h, k, ?_, ?_, hh, hk, ?_⟩
  · exact Q.graph.isClosed_topologicalClosure.mem_of_tendsto (hx_lim.prodMk_nhds hh)
      (Filter.Eventually.of_forall fun n ↦ Submodule.le_topologicalClosure _ (Q.mem_graph (φQ n)))
  · exact Q.graph.isClosed_topologicalClosure.mem_of_tendsto (hy_lim.prodMk_nhds hk)
      (Filter.Eventually.of_forall fun n ↦ Submodule.le_topologicalClosure _ (Q.mem_graph (ψQ n)))
  · have hform_eq : ∀ n, t.form (φ n) (ψ n) =
        (c : ℂ) * ⟪((ψ n : t.domain) : H), ((φ n : t.domain) : H)⟫_ℂ +
          ⟪Q (ψQ n), Q (φQ n)⟫_ℂ := fun n ↦ by
      have hf := hQ.form_eq (φQ n) (ψQ n)
      convert hf
    have h1 : Tendsto (fun n ↦ (c : ℂ) * ⟪(ψ n : H), (φ n : H)⟫_ℂ) atTop
        (𝓝 ((c : ℂ) * ⟪y, x⟫_ℂ)) :=
      tendsto_const_nhds.mul (hy_lim.inner hx_lim)
    have h2 : Tendsto (fun n ↦ ⟪Q (ψQ n), Q (φQ n)⟫_ℂ) atTop (𝓝 ⟪k, h⟫_ℂ) :=
      hk.inner hh
    exact (h1.add h2).congr fun n ↦ (hform_eq n).symm

/-- `Remark expl` (`main.tex:780-790`): an indeterminate vector `ω ∈ mul Q_c^{**}` shifts the
form limit of `φ_n + a • χ_n` by `a * ⟪k, ω⟫_ℂ`. -/
theorem expl_non_closable_indeterminacy {t : SesquilinearForm H} {c : ℝ} {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] {Q : H →ₗ.[ℂ] K}
    (hQ : IsRepresentingMap t c Q) {φ ψ : ℕ → t.domain} {x y : H} {h k ω : K}
    (hφ : TendstoInForm t φ x) (hψ : TendstoInForm t ψ y)
    (hh : Tendsto (fun n ↦ Q ⟨(φ n).1, (SetLike.ext_iff.mp hQ.domain_eq _).mpr (φ n).2⟩)
      atTop (𝓝 h))
    (hk : Tendsto (fun n ↦ Q ⟨(ψ n).1, (SetLike.ext_iff.mp hQ.domain_eq _).mpr (ψ n).2⟩)
      atTop (𝓝 k))
    (hω : ω ∈ Q.graph.topologicalClosure.relIndet) :
    ∃ χ : ℕ → t.domain,
      (∀ a : ℂ, TendstoInForm t (fun n ↦ φ n + a • χ n) x ∧
        Tendsto (fun n ↦ t.form (φ n + a • χ n) (ψ n)) atTop
          (𝓝 ((c : ℂ) * ⟪y, x⟫_ℂ + ⟪k, h⟫_ℂ + a * ⟪k, ω⟫_ℂ))) := by
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.mp
    (Submodule.mem_relIndet.mp hω : ((0 : H), ω) ∈ closure (Q.graph : Set (H × K)))
  choose η hη1 hη2 using fun n ↦ (LinearPMap.mem_graph_iff Q).mp (hu n)
  let χ : ℕ → t.domain := fun n ↦ ⟨(η n).1, (SetLike.ext_iff.mp hQ.domain_eq _).mp (η n).2⟩
  have hχ0 : Tendsto (fun n ↦ (χ n : H)) atTop (𝓝 0) :=
    (continuous_fst.continuousAt.tendsto.comp hlim).congr fun n ↦ (hη1 n).symm
  have hQχ : Tendsto (fun n ↦ Q (η n)) atTop (𝓝 ω) :=
    (continuous_snd.continuousAt.tendsto.comp hlim).congr fun n ↦ (hη2 n).symm
  refine ⟨χ, fun a ↦ ?_⟩
  have hsum_x : Tendsto (fun n ↦ ((φ n + a • χ n : t.domain) : H)) atTop (𝓝 x) := by
    simpa only [add_zero, smul_zero, Submodule.coe_add, SetLike.val_smul] using
      hφ.tendsto.add ((tendsto_const_nhds (x := a)).smul hχ0)
  have hQsum : Tendsto (fun n ↦ Q ⟨(φ n + a • χ n).1,
      (SetLike.ext_iff.mp hQ.domain_eq _).mpr (φ n + a • χ n).2⟩) atTop (𝓝 (h + a • ω)) := by
    have hadd_Q : ∀ n, Q ⟨(φ n + a • χ n).1,
        (SetLike.ext_iff.mp hQ.domain_eq _).mpr (φ n + a • χ n).2⟩ =
        Q ⟨(φ n).1, (SetLike.ext_iff.mp hQ.domain_eq _).mpr (φ n).2⟩ + a • Q (η n) := fun n ↦ by
      have hsplit : (⟨(φ n + a • χ n).1,
          (SetLike.ext_iff.mp hQ.domain_eq _).mpr (φ n + a • χ n).2⟩ : Q.domain) =
          ⟨(φ n).1, (SetLike.ext_iff.mp hQ.domain_eq _).mpr (φ n).2⟩ + a • η n :=
        Subtype.ext rfl
      rw [hsplit, Q.map_add, Q.map_smul]
    exact (hh.add ((tendsto_const_nhds (x := a)).smul hQχ)).congr fun n ↦ (hadd_Q n).symm
  have htf : TendstoInForm t (fun n ↦ φ n + a • χ n) x :=
    (tendstoInForm_iff_tendsto_and_cauchySeq hQ _ x).mpr ⟨hsum_x, hQsum.cauchySeq⟩
  refine ⟨htf, ?_⟩
  have hform_eq : ∀ n, t.form (φ n + a • χ n) (ψ n) =
      (c : ℂ) * ⟪((ψ n : t.domain) : H), ((φ n + a • χ n : t.domain) : H)⟫_ℂ +
        ⟪Q ⟨(ψ n).1, (SetLike.ext_iff.mp hQ.domain_eq _).mpr (ψ n).2⟩,
          Q ⟨(φ n + a • χ n).1,
            (SetLike.ext_iff.mp hQ.domain_eq _).mpr (φ n + a • χ n).2⟩⟫_ℂ := fun n ↦ by
    have hf := hQ.form_eq
      ⟨(φ n + a • χ n).1, (SetLike.ext_iff.mp hQ.domain_eq _).mpr (φ n + a • χ n).2⟩
      ⟨(ψ n).1, (SetLike.ext_iff.mp hQ.domain_eq _).mpr (ψ n).2⟩
    convert hf
  have h1 : Tendsto (fun n ↦ (c : ℂ) * ⟪((ψ n : t.domain) : H), ((φ n + a • χ n : t.domain) : H)⟫_ℂ)
      atTop (𝓝 ((c : ℂ) * ⟪y, x⟫_ℂ)) :=
    tendsto_const_nhds.mul (hψ.tendsto.inner hsum_x)
  have h2 : Tendsto (fun n ↦ ⟪Q ⟨(ψ n).1, (SetLike.ext_iff.mp hQ.domain_eq _).mpr (ψ n).2⟩,
      Q ⟨(φ n + a • χ n).1, (SetLike.ext_iff.mp hQ.domain_eq _).mpr (φ n + a • χ n).2⟩⟫_ℂ)
      atTop (𝓝 ⟪k, h + a • ω⟫_ℂ) :=
    hk.inner hQsum
  have hlim_tot := (h1.add h2).congr fun n ↦ (hform_eq n).symm
  rw [inner_add_right, inner_smul_right, ← add_assoc] at hlim_tot
  exact hlim_tot

end FormClosability

end Papers.arxiv_2401_00584
