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

public import Papers.arxiv_2401_00584.LebesgueTypeDecomps
public import PaperLib.Analysis.UnboundedOperator.LebesgueParametrization
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Uniqueness of Lebesgue Type Decompositions and Closability/Singularity Implications

Uniqueness criterion for Lebesgue-type decompositions (`Theorem uniq`, `\label{uniq}`: the
Lebesgue decomposition of `t` is the unique Lebesgue-type decomposition if and only if `t_reg`
is bounded), together with the one-way operator-contraction implications `\label{alf}` and
`\label{bet}` and their `‖K‖ < 1` equivalence.

All theorems in this module use only the standard Lean axioms.

## Main declarations

* `Papers.arxiv_2401_00584.existsUnique_lebesgueTypeDecomp_iff_isBounded_formRegPart`:
  `Theorem uniq`.
* `Papers.arxiv_2401_00584.isRelClosable_posSqrt_sub_of_isRelClosable_sub`,
  `isRelClosable_one_sub_iff_of_opNorm_lt_one`, `isRelSingular_of_isRelSingular_posSqrt`:
  `\label{alf}`, and the `‖K‖ < 1` equivalence.

## Source correspondence

Corresponds to Section 5 of `arXiv:2401.00584` (`main.tex:1575-1660`).

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open Complex Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Papers.arxiv_2401_00584

section LebesgueTypeUniqueness

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-! ### `Theorem uniq`: Uniqueness iff `t_reg` is bounded (`main.tex:1578-1622`) -/

private lemma isClosableForm_of_isBounded {t : SesquilinearForm H} (hbd : t.IsBounded) :
    IsClosableForm t := by
  rw [isClosableForm_def]
  intro φ hφ
  rw [SesquilinearForm.isBounded_def] at hbd
  obtain ⟨M, _, hM⟩ := hbd
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ hM (φ n)) ?_
  have hnorm0 : Tendsto (fun n ↦ ‖(φ n : H)‖) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp hφ.tendsto
  simpa only [zero_pow two_ne_zero, mul_zero] using tendsto_const_nhds.mul (hnorm0.pow 2)

private lemma isSingularForm_of_formLe_of_domain_eq {b s : SesquilinearForm H}
    (hb : b.IsNonnegative) (hs : IsSingularForm s) (hdom : b.domain = s.domain)
    (hle : FormLe b s) : IsSingularForm b := by
  rw [isSingularForm_def]
  refine ⟨hb, fun φ ↦ ?_⟩
  obtain ⟨χ, hχ0, hχs⟩ := (isSingularForm_def s).mp hs |>.2 ⟨φ.1, hdom.le φ.2⟩
  refine ⟨fun n ↦ ⟨(χ n : H), hdom.symm.le (χ n).2⟩, hχ0, ?_⟩
  have hle_re : ∀ n, 0 ≤ (b.diag ⟨(χ n : H), hdom.symm.le (χ n).2⟩).re ∧
      (b.diag ⟨(χ n : H), hdom.symm.le (χ n).2⟩).re ≤ (s.diag (χ n)).re := fun n ↦
    ⟨((SesquilinearForm.isNonnegative_iff b).mp hb _).2,
      ((formLe_def b s).mp hle).2 (χ n) |>.2.2⟩
  have hnorm_eq : ∀ n, ‖b.diag ⟨(χ n : H), hdom.symm.le (χ n).2⟩‖ =
      (b.diag ⟨(χ n : H), hdom.symm.le (χ n).2⟩).re := fun n ↦ by
    have him := ((SesquilinearForm.isNonnegative_iff b).mp hb
      ⟨(χ n : H), hdom.symm.le (χ n).2⟩).1
    have hc : b.diag ⟨(χ n : H), hdom.symm.le (χ n).2⟩ =
        ((b.diag ⟨(χ n : H), hdom.symm.le (χ n).2⟩).re : ℂ) := Complex.ext rfl him
    rw [hc, Complex.norm_real, Real.norm_of_nonneg (hle_re n).1]
    exact Complex.ofReal_re _
  have hs_re : Tendsto (fun n ↦ (s.diag (χ n)).re) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Complex.zero_re] using
      Complex.continuous_re.continuousAt.tendsto.comp hχs
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [hnorm_eq]
  exact squeeze_zero (fun n ↦ (hle_re n).1) (fun n ↦ (hle_re n).2) hs_re

private lemma isStarProjection_nonneg' {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {P : K →L[ℂ] K}
    (hP : IsStarProjection P) : 0 ≤ P := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive]
  refine ⟨ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hP.isSelfAdjoint, fun x ↦ ?_⟩
  have hid : P (P x) = P x := congrArg (· x) hP.isIdempotentElem
  have hinner : ⟪P x, x⟫_ℂ = ⟪P x, P x⟫_ℂ := by
    conv_lhs => rw [← hid, ← ContinuousLinearMap.adjoint_inner_right, hP.isSelfAdjoint.adjoint_eq]
  rw [ContinuousLinearMap.reApplyInnerSelf_apply, hinner, inner_self_eq_norm_sq_to_K,
    RCLike.re_to_complex]
  simp only [Complex.coe_algebraMap, ← Complex.ofReal_pow, Complex.ofReal_re]
  positivity

/-- `Theorem uniq` (`\label{uniq}`, `main.tex:1578-1622`): the canonical Lebesgue decomposition
`t = formRegPart t + formSingPart t` is the unique Lebesgue-type decomposition of `t` if and
only if `formRegPart t` is bounded. -/
theorem existsUnique_lebesgueTypeDecomp_iff_isBounded_formRegPart [CompleteSpace H]
    (t : SesquilinearForm H) (ht : t.IsSemibounded) :
    (∀ t₁ t₂ : SesquilinearForm H, IsLebesgueTypeDecomp t t₁ t₂ →
        t₁ = formRegPart t ht ∧ t₂ = formSingPart t ht) ↔
      (formRegPart t ht).IsBounded := by
  constructor
  · intro huniq
    obtain ⟨c, hc⟩ := (SesquilinearForm.isSemibounded_def _).mp ht
    obtain ⟨K, _, _, _, Q, hQ⟩ := exists_minimalRepresentingMap t hc
    have hleb := lebtypepp_relSingProj_eq_lebesgueDecomp hQ.isRepresentingMap
    let P₀ := Q.graph.relSingProj
    have hparam_bot : ∀ L : Submodule ℂ K, Q.graph.IsRelLebesgueParam L → L = ⊥ := fun L hL ↦ by
      let P := Q.graph.relLebesgueSingProj L
      have hP_eq : P = (Q.graph.relLebesgueSingSubspace L).topologicalClosure.starProjection :=
        Submodule.relLebesgueSingProj_def Q.graph L
      have hcl :
          IsClosed ((Q.graph.relLebesgueSingSubspace L : Submodule ℂ K).topologicalClosure :
            Set K) := Submodule.isClosed_topologicalClosure _
      let : CompleteSpace ↥(Q.graph.relLebesgueSingSubspace L).topologicalClosure :=
        hcl.completeSpace_coe
      have hP_proj : IsStarProjection P := by
        rw [hP_eq]
        exact ⟨Submodule.isIdempotentElem_starProjection _, isSelfAdjoint_starProjection _⟩
      have hdec_rel :=
        (Submodule.isRelLebesgueDecomp_iff _ _ _).mp (Submodule.isRelLebesgueDecomp_of_param hL)
      have hreg_cl : Submodule.IsRelClosable (Q.graph.lmCompRel (1 - P).toLinearMap) := by
        simpa only [Submodule.relLebesgueRegOfParam_def] using hdec_rel.2.2.2.2.1
      have hsing_sg : Submodule.IsRelSingular (Q.graph.lmCompRel P.toLinearMap) := by
        simpa only [Submodule.relLebesgueSingOfParam_def] using hdec_rel.2.2.2.2.2
      have hP0 := isStarProjection_nonneg' hP_proj
      have hc1 : SatisfiesComsum1ap Q P := by
        rw [satisfiesComsum1ap_def]
        have hker : LinearMap.ker P.toLinearMap = LinearMap.range (1 - P).toLinearMap := by
          ext x
          simp only [LinearMap.mem_ker, LinearMap.mem_range, ContinuousLinearMap.coe_coe,
            sub_apply, one_apply_eq_self]
          exact ⟨fun hx ↦ ⟨x, by rw [hx, sub_zero]⟩, fun ⟨y, hy⟩ ↦ by
            have hid : P (P y) = P y := congrArg (· y) hP_proj.isIdempotentElem
            rw [← hy, map_sub, hid, sub_self]⟩
        have hcl1 : (LinearMap.range (1 - P).toLinearMap).topologicalClosure =
            LinearMap.range (1 - P).toLinearMap := by
          rw [← hker]
          exact (isClosed_eq P.continuous continuous_const).submodule_topologicalClosure_eq
        have hcomap : LinearMap.range (1 - P).toLinearMap ⊓
            Q.graph.adjoint.relDom.comap (1 - P).toLinearMap =
            LinearMap.range (1 - P).toLinearMap ⊓ Q.graph.adjoint.relDom := by
          ext x
          simp only [Submodule.mem_inf, Submodule.mem_comap, ContinuousLinearMap.coe_coe,
            and_congr_right_iff]
          rintro ⟨y, rfl⟩
          have hid : (1 - P) ((1 - P) y) = (1 - P) y :=
            congrArg (· y) hP_proj.one_sub.isIdempotentElem
          change (1 - P) ((1 - P) y) ∈ _ ↔ (1 - P) y ∈ _
          rw [hid]
        have hsa := hP_proj.one_sub.isSelfAdjoint
        have hrel := (Submodule.isRelClosable_lmCompRel_iff hsa).mp hreg_cl
        rw [hcl1] at hrel
        rw [hker]
        rwa [hcomap] at hrel
      have hc2 : SatisfiesComsum1bp Q P := by
        rw [satisfiesComsum1bp_def]
        exact (Submodule.isRelSingular_lmCompRel_iff hP_proj.isSelfAdjoint).mp hsing_sg
      have hdec := lebtypepp_of_isStarProjection hQ.isRepresentingMap hP_proj hc1 hc2
      have hsing_eq := (huniq _ _ hdec).2
      rw [← hleb.2.2.2.2] at hsing_eq
      have hP_pos_eq :
          formOfRep 0 (P.posSqrt.toLinearMap.compPMap Q) =
            formOfRep 0 (P₀.posSqrt.toLinearMap.compPMap Q) := by
        rwa [ContinuousLinearMap.posSqrt_of_isStarProjection hP_proj,
          ContinuousLinearMap.posSqrt_of_isStarProjection
            (Submodule.isStarProjection_relSingProj Q.graph)]
      have hQ0 : IsMinimalRepresentingMap (t.shiftSub c) 0 Q :=
        (isMinimalRepresentingMap_def _ _ _).mpr
          ⟨isRepresentingMap_shiftSub_zero hQ.isRepresentingMap, hQ.denseRange⟩
      have hPP₀ : P = P₀ := eq_of_formOfRep_posSqrt_eq hQ0 hP0
        (isStarProjection_nonneg' (Submodule.isStarProjection_relSingProj Q.graph))
        hP_pos_eq
      have hran : Q.graph.relLebesgueSingSubspace L = Q.graph.topologicalClosure.relIndet := by
        rw [← Submodule.range_relLebesgueSingProj_of_param hL,
          ← Submodule.range_relSingProj Q.graph]
        exact congrArg (fun R : K →L[ℂ] K ↦ LinearMap.range R.toLinearMap) hPP₀
      have hL_le_ind : L ≤ Q.graph.topologicalClosure.relIndet := by
        rw [← hran, Submodule.relLebesgueSingSubspace_def]
        exact le_sup_right
      have hL_le_orth : L ≤ Q.graph.adjoint.relDomᗮ := by
        rwa [← Submodule.relIndet_topologicalClosure_eq_orthogonal_relDom_adjoint Q.graph]
      have hL_le_cl : L ≤ Q.graph.adjoint.relDom.topologicalClosure :=
        ((Submodule.isRelLebesgueParam_iff _ _).mp hL).2.1
      rw [Submodule.eq_bot_iff]
      intro x hx
      have h1 : x ∈ Q.graph.adjoint.relDom.topologicalClosure := hL_le_cl hx
      have h2 : x ∈ Q.graph.adjoint.relDomᗮ := hL_le_orth hx
      rw [← Submodule.orthogonal_closure] at h2
      have hinner : ⟪x, x⟫_ℂ = 0 := h2 x h1
      exact inner_self_eq_zero.mp hinner
    have htfae := Submodule.existsUnique_relLebesgueDecomp_tfae Q.graph
    have hclosed : IsClosed (Q.graph.adjoint.relDom : Set K) :=
      (htfae.out 2 3).mp hparam_bot
    obtain ⟨M, _, hM⟩ := (Submodule.isBounded_relRegPart_iff_isClosed_relDom_adjoint Q.graph).mpr
      hclosed
    rw [SesquilinearForm.isBounded_def]
    refine ⟨|c| + M ^ 2, by positivity, fun φ ↦ ?_⟩
    have hmem_Q : (φ : H) ∈ Q.domain := by
      have hdom_reg : (formRegPart t ht).domain = t.domain := formRegPart_domain t ht
      exact (SetLike.ext_iff.mp hQ.isRepresentingMap.domain_eq _).mpr
        ((SetLike.ext_iff.mp hdom_reg _).mp φ.2)
    let φQ : Q.domain := ⟨φ.1, hmem_Q⟩
    have hmem_rep : (φ : H) ∈ (formOfRep c (regRepMap Q)).domain := by
      rw [formOfRep_domain, regRepMap_domain]
      exact hmem_Q
    let φRep : (formOfRep c (regRepMap Q)).domain := ⟨φ.1, hmem_rep⟩
    have hmem_reg : (φ : H) ∈ (regRepMap Q).domain := by
      rw [regRepMap_domain]
      exact hmem_Q
    let φReg : (regRepMap Q).domain := ⟨φ.1, hmem_reg⟩
    have hreg_eq := formRegPart_eq_formOfRep ht hQ.isRepresentingMap
    have hdiag_fn : ∀ (s : SesquilinearForm H) (_ : s = formOfRep c (regRepMap Q))
        (hs : (φ : H) ∈ s.domain), s.diag ⟨φ.1, hs⟩ = (formOfRep c (regRepMap Q)).diag φRep := by
      rintro s rfl hs; rfl
    have hdiag_eq : (formRegPart t ht).diag φ = (formOfRep c (regRepMap Q)).diag φRep :=
      hdiag_fn _ hreg_eq φ.2
    have hreg_apply_fn : ∀ (D : Submodule ℂ H) (hD : D = (regRepMap Q).domain) (hx : (φ : H) ∈ D),
        (regRepMap Q).toFun ⟨φ.1, hD ▸ hx⟩ = regRepMap Q φReg := by
      rintro D rfl hx; rfl
    have hreg_apply : (regRepMap Q).toFun ⟨φRep.1, (formOfRep_domain c (regRepMap Q)) ▸ φRep.2⟩ =
        regRepMap Q φReg :=
      hreg_apply_fn _ (formOfRep_domain c (regRepMap Q)) φRep.2
    rw [hdiag_eq, formOfRep_diag, Complex.norm_real]
    change |((c * ‖(φ : H)‖ ^ 2 + ‖(regRepMap Q).toFun
      ⟨φRep.1, (formOfRep_domain c (regRepMap Q)) ▸ φRep.2⟩‖ ^ 2 : ℝ))| ≤ _
    rw [hreg_apply]
    have hrel_mem : ((φ : H), regRepMap Q φReg) ∈ Q.graph.relRegPart := by
      rw [Submodule.relRegPart_def, Submodule.mem_lmCompRel]
      refine ⟨Q φQ, (LinearPMap.mem_graph_iff Q).mpr ⟨φQ, ⟨rfl, rfl⟩⟩, ?_⟩
      rw [regRepMap_apply]
      rfl
    have hreg_norm : ‖regRepMap Q φReg‖ ≤ M * ‖(φ : H)‖ := hM (φ : H) (regRepMap Q φReg) hrel_mem
    have hreg_sq : ‖regRepMap Q φReg‖ ^ 2 ≤ M ^ 2 * ‖(φ : H)‖ ^ 2 := by
      calc ‖regRepMap Q φReg‖ ^ 2 ≤ (M * ‖(φ : H)‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hreg_norm 2
        _ = M ^ 2 * ‖(φ : H)‖ ^ 2 := by ring
    have hc_bd : |c * ‖(φ : H)‖ ^ 2| = |c| * ‖(φ : H)‖ ^ 2 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg ‖(φ : H)‖)]
    calc |c * ‖(φ : H)‖ ^ 2 + ‖regRepMap Q φReg‖ ^ 2|
        ≤ |c * ‖(φ : H)‖ ^ 2| + |‖regRepMap Q φReg‖ ^ 2| := abs_add_le _ _
      _ = |c| * ‖(φ : H)‖ ^ 2 + ‖regRepMap Q φReg‖ ^ 2 := by
          rw [hc_bd, abs_of_nonneg (sq_nonneg ‖regRepMap Q φReg‖)]
      _ ≤ |c| * ‖(φ : H)‖ ^ 2 + M ^ 2 * ‖(φ : H)‖ ^ 2 := by gcongr
      _ = (|c| + M ^ 2) * ‖(φ : H)‖ ^ 2 := by ring
  · intro hreg_bd t₁ t₂ hdec
    rw [isLebesgueTypeDecomp_def] at hdec
    rcases hdec with ⟨hdom1, hdom2, hsum, ht1_sem, ht1_clos, ht2_nn, ht2_sing⟩
    obtain ⟨c₁, hc₁⟩ := (SesquilinearForm.isSemibounded_def _).mp ht1_sem
    obtain ⟨M, _, hM⟩ := (SesquilinearForm.isBounded_def _).mp hreg_bd
    have hle_t1_t : FormLe t₁ t := by
      rw [formLe_def]
      refine ⟨hdom1.le, fun φ ↦ ?_⟩
      have hsym1 := (SesquilinearForm.isSymmetric_iff_forall_im_eq_zero _).mp ht1_sem.isSymmetric
        ⟨φ.1, hdom1.le φ.2⟩
      have hsymt := (SesquilinearForm.isSymmetric_iff_forall_im_eq_zero _).mp ht.isSymmetric φ
      have h2nn := ((SesquilinearForm.isNonnegative_iff t₂).mp ht2_nn ⟨φ.1, hdom2.le φ.2⟩).2
      have hdiag : (t.diag φ).re = (t₁.diag ⟨φ.1, hdom1.le φ.2⟩).re +
          (t₂.diag ⟨φ.1, hdom2.le φ.2⟩).re := by
        have ht_add : t.diag φ = t₁.diag ⟨φ.1, hdom1.le φ.2⟩ + t₂.diag ⟨φ.1, hdom2.le φ.2⟩ := by
          subst hsum; rfl
        rw [ht_add, Complex.add_re]
      refine ⟨hsym1, hsymt, by linarith⟩
    have hle_t1_reg : FormLe t₁ (formRegPart t ht) :=
      formLe_formRegPart_of_isClosableForm ht1_sem ht1_clos ht hle_t1_t
    let b : SesquilinearForm H := formRegPart t ht - t₁
    have hdom_reg : (formRegPart t ht).domain = t.domain := formRegPart_domain t ht
    have hdom_b : b.domain = t.domain := by
      change (formRegPart t ht).domain ⊓ t₁.domain = t.domain
      rw [hdom_reg, ← hdom1, inf_idem]
    have hb_nn : b.IsNonnegative := by
      rw [SesquilinearForm.isNonnegative_iff]
      intro φ
      have hφ_reg : (φ : H) ∈ (formRegPart t ht).domain := φ.2.1
      have hle_φ := ((formLe_def t₁ (formRegPart t ht)).mp hle_t1_reg).2 ⟨φ.1, hφ_reg⟩
      have hsub_diag : b.diag φ = (formRegPart t ht).diag ⟨φ.1, hφ_reg⟩ -
          t₁.diag ⟨φ.1, φ.2.2⟩ := SesquilinearForm.sub_diag (formRegPart t ht) t₁ φ
      rw [hsub_diag]
      refine ⟨?_, ?_⟩
      · rw [Complex.sub_im, hle_φ.2.1, hle_φ.1, sub_self]
      · rw [Complex.sub_re]; linarith [hle_φ.2.2]
    have hb_bd : b.IsBounded := by
      rw [SesquilinearForm.isBounded_def]
      refine ⟨M + |c₁|, by positivity, fun φ ↦ ?_⟩
      have hφ_reg : (φ : H) ∈ (formRegPart t ht).domain := φ.2.1
      have hsub_diag : b.diag φ = (formRegPart t ht).diag ⟨φ.1, hφ_reg⟩ -
          t₁.diag ⟨φ.1, φ.2.2⟩ := SesquilinearForm.sub_diag (formRegPart t ht) t₁ φ
      have hre_nn := ((SesquilinearForm.isNonnegative_iff b).mp hb_nn φ).2
      have him0 := ((SesquilinearForm.isNonnegative_iff b).mp hb_nn φ).1
      have hnorm : ‖b.diag φ‖ = (b.diag φ).re := by
        have hc : b.diag φ = ((b.diag φ).re : ℂ) := Complex.ext rfl him0
        rw [hc, Complex.norm_real, Real.norm_of_nonneg hre_nn]
        exact Complex.ofReal_re _
      have hreg_sq : ((formRegPart t ht).diag ⟨φ.1, hφ_reg⟩).re ^ 2 ≤
          ‖(formRegPart t ht).diag ⟨φ.1, hφ_reg⟩‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq]
        linarith [sq_nonneg ((formRegPart t ht).diag ⟨φ.1, hφ_reg⟩).im]
      have hreg_re : ((formRegPart t ht).diag ⟨φ.1, hφ_reg⟩).re ≤ M * ‖(φ : H)‖ ^ 2 := by
        have hMφ := hM ⟨φ.1, hφ_reg⟩
        nlinarith [norm_nonneg ((formRegPart t ht).diag ⟨φ.1, hφ_reg⟩),
          sq_nonneg ‖(φ : H)‖]
      have hc1_le : c₁ * ‖(φ : H)‖ ^ 2 ≤ (t₁.diag ⟨φ.1, φ.2.2⟩).re :=
        ((SesquilinearForm.hasLowerBound_def _ _).mp hc₁ ⟨φ.1, φ.2.2⟩).2
      have hc1_neg : -c₁ ≤ |c₁| := neg_le_abs c₁
      rw [hnorm, hsub_diag, Complex.sub_re]
      nlinarith [sq_nonneg ‖(φ : H)‖]
    have hb_clos : IsClosableForm b := isClosableForm_of_isBounded hb_bd
    have hle_b_t2 : FormLe b t₂ := by
      rw [formLe_def]
      refine ⟨(hdom2.symm.trans hdom_b.symm).le, fun φ ↦ ?_⟩
      have hφ_t : (φ : H) ∈ t.domain := hdom2.symm.le φ.2
      have hφ_reg : (φ : H) ∈ (formRegPart t ht).domain := hdom_reg.symm.le hφ_t
      have hφ_1 : (φ : H) ∈ t₁.domain := hdom1.le hφ_t
      have hsub_diag : b.diag ⟨φ.1, hφ_reg, hφ_1⟩ = (formRegPart t ht).diag ⟨φ.1, hφ_reg⟩ -
          t₁.diag ⟨φ.1, hφ_1⟩ := SesquilinearForm.sub_diag (formRegPart t ht) t₁ _
      have hle_reg := ((formLe_def (formRegPart t ht) t).mp (formLe_formRegPart_self t ht)).2
        ⟨φ.1, hφ_t⟩
      have ht_add : t.diag ⟨φ.1, hφ_t⟩ = t₁.diag ⟨φ.1, hφ_1⟩ + t₂.diag φ := by
        subst hsum; rfl
      have hsym_b := ((SesquilinearForm.isNonnegative_iff b).mp hb_nn ⟨φ.1, hφ_reg, hφ_1⟩).1
      have hsym_2 := ((SesquilinearForm.isNonnegative_iff t₂).mp ht2_nn φ).1
      refine ⟨hsym_b, hsym_2, ?_⟩
      rw [hsub_diag, Complex.sub_re]
      have hle_re : ((formRegPart t ht).diag ⟨φ.1, hφ_reg⟩).re ≤ (t.diag ⟨φ.1, hφ_t⟩).re :=
        hle_reg.2.2
      have hadd_re : (t.diag ⟨φ.1, hφ_t⟩).re = (t₁.diag ⟨φ.1, hφ_1⟩).re + (t₂.diag φ).re := by
        rw [ht_add, Complex.add_re]
      linarith
    have hb_sing : IsSingularForm b :=
      isSingularForm_of_formLe_of_domain_eq hb_nn ht2_sing (hdom_b.trans hdom2) hle_b_t2
    have hb_zero : ∀ φ : b.domain, b.diag φ = 0 :=
      (isSingularForm_and_isClosableForm_iff hb_nn).mp ⟨hb_sing, hb_clos⟩
    have ht1_eq : t₁ = formRegPart t ht := by
      refine SesquilinearForm.eq_of_isSymmetric_of_diag_eq ht1_sem.isSymmetric
        (isSemibounded_formRegPart t ht).isSymmetric (hdom1.symm.trans hdom_reg.symm) fun φ ↦ ?_
      have hφ_b : (φ : H) ∈ b.domain := ⟨φ.2, hdom1.le (hdom_reg.le φ.2)⟩
      have h0 := hb_zero ⟨φ.1, hφ_b⟩
      have hsub_diag : b.diag ⟨φ.1, hφ_b⟩ =
          (formRegPart t ht).diag φ - t₁.diag ⟨φ.1, hdom1.le (hdom_reg.le φ.2)⟩ :=
        SesquilinearForm.sub_diag (formRegPart t ht) t₁ _
      rw [h0] at hsub_diag
      exact (sub_eq_zero.mp hsub_diag.symm).symm
    have ht2_eq : t₂ = formSingPart t ht := by
      refine SesquilinearForm.eq_of_isSymmetric_of_diag_eq ht2_nn.isSymmetric
        (isNonnegative_formSingPart t ht).isSymmetric
        (hdom2.symm.trans (formSingPart_domain t ht).symm) fun φ ↦ ?_
      have hφ_t : (φ : H) ∈ t.domain := (formSingPart_domain t ht).le φ.2
      have hφ_1 : (φ : H) ∈ t₁.domain := hdom1.le hφ_t
      have hφ_2 : (φ : H) ∈ t₂.domain := hdom2.le hφ_t
      have hφ_reg : (φ : H) ∈ (formRegPart t ht).domain := hdom_reg.symm.le hφ_t
      have ht_add : t.diag ⟨φ.1, hφ_t⟩ = t₁.diag ⟨φ.1, hφ_1⟩ + t₂.diag ⟨φ.1, hφ_2⟩ := by
        subst hsum; rfl
      have hsum_can := formRegPart_add_formSingPart t ht
      have hcan_fn : ∀ (s : SesquilinearForm H) (_ : s = t) (hs : (φ : H) ∈ s.domain),
          t.diag ⟨φ.1, hφ_t⟩ = s.diag ⟨φ.1, hs⟩ := by
        rintro s rfl hs; rfl
      have hcan : t.diag ⟨φ.1, hφ_t⟩ = (formRegPart t ht).diag ⟨φ.1, hφ_reg⟩ +
          (formSingPart t ht).diag φ :=
        (hcan_fn _ hsum_can ⟨hφ_reg, φ.2⟩).trans
          (SesquilinearForm.add_diag (formRegPart t ht) (formSingPart t ht) ⟨φ.1, hφ_reg, φ.2⟩)
      have hreg_diag : t₁.diag ⟨φ.1, hφ_1⟩ = (formRegPart t ht).diag ⟨φ.1, hφ_reg⟩ := by
        subst ht1_eq; rfl
      rw [ht_add, hreg_diag] at hcan
      exact add_left_cancel hcan
    exact ⟨ht1_eq, ht2_eq⟩

/-! ### Contraction implications `\label{alf}` / `\label{bet}` (`main.tex:1649-1663`) -/

/-- Implication `\label{alf}` (`main.tex:1651-1653`): if `(1 - C) Q` is closable (`0 ≤ C`,
`‖C‖ ≤ 1`), then `(1 - C)^{1/2} Q` is closable. -/
theorem isRelClosable_posSqrt_sub_of_isRelClosable_sub {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (Q : H →ₗ.[ℂ] K) {C : K →L[ℂ] K} (hC0 : 0 ≤ C) (hC1 : ‖C‖ ≤ 1)
    (hcl : Submodule.IsRelClosable (Q.graph.lmCompRel (1 - C).toLinearMap)) :
    Submodule.IsRelClosable (Q.graph.lmCompRel (1 - C).posSqrt.toLinearMap) := by
  have h1C := one_sub_nonneg_of_opNorm_le_one hC0 hC1
  rw [Submodule.isRelClosable_iff_forall_tendsto]
  intro u hu y hlim
  have hu' : ∀ n, ((u n).1, (1 - C).posSqrt (u n).2) ∈ Q.graph.lmCompRel (1 - C).toLinearMap :=
    fun n ↦ by
      obtain ⟨z, hzQ, hz⟩ := (Submodule.mem_lmCompRel).mp (hu n)
      refine (Submodule.mem_lmCompRel).mpr ⟨z, hzQ, ?_⟩
      change (1 - C) z = (1 - C).posSqrt (u n).2
      have hz' : (1 - C).posSqrt z = (u n).2 := hz
      rw [← hz', ContinuousLinearMap.posSqrt_posSqrt_apply h1C z]
  have hlim' : Tendsto (fun n ↦ ((u n).1, (1 - C).posSqrt (u n).2)) atTop
      (𝓝 ((0 : H), (1 - C).posSqrt y)) :=
    (continuous_fst.continuousAt.tendsto.comp hlim).prodMk_nhds
      (((1 - C).posSqrt.continuous.tendsto y).comp
        (continuous_snd.continuousAt.tendsto.comp hlim))
  have hker_sqrt : (1 - C).posSqrt y = 0 :=
    (Submodule.isRelClosable_iff_forall_tendsto _).mp hcl
      (fun n ↦ ((u n).1, (1 - C).posSqrt (u n).2)) hu' ((1 - C).posSqrt y) hlim'
  have hy_ker : y ∈ (1 - C).posSqrt.ker := hker_sqrt
  have hy_cl : y ∈ (1 - C).posSqrt.range.topologicalClosure := by
    have hmem : ∀ n, (u n).2 ∈ (1 - C).posSqrt.range.topologicalClosure := fun n ↦ by
      obtain ⟨z, _, hz⟩ := (Submodule.mem_lmCompRel).mp (hu n)
      exact Submodule.le_topologicalClosure _ ⟨z, hz⟩
    exact (LinearMap.range (1 - C).posSqrt.toLinearMap).isClosed_topologicalClosure.mem_of_tendsto
      (continuous_snd.continuousAt.tendsto.comp hlim) (Eventually.of_forall hmem)
  rw [ContinuousLinearMap.topologicalClosure_range_posSqrt h1C,
    ← ContinuousLinearMap.ker_posSqrt h1C] at hy_cl
  have hinner : ⟪y, y⟫_ℂ = 0 := hy_cl y hy_ker
  exact inner_self_eq_zero.mp hinner

/-- When `‖C‖ < 1`, `1 - C` is bounded below by `1 - ‖C‖ > 0`, so `(1 - C) Q` is closable if and
only if `Q` is closable (`main.tex:1655`). -/
theorem isRelClosable_one_sub_iff_of_opNorm_lt_one {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (Q : H →ₗ.[ℂ] K) {C : K →L[ℂ] K} (hC1 : ‖C‖ < 1) :
    Submodule.IsRelClosable (Q.graph.lmCompRel (1 - C).toLinearMap) ↔
      Submodule.IsRelClosable Q.graph := by
  have hpos : 0 < 1 - ‖C‖ := sub_pos.mpr hC1
  have hbd : ∀ z : K, (1 - ‖C‖) * ‖z‖ ≤ ‖(1 - C) z‖ := fun z ↦ by
    have htri : ‖z‖ - ‖C z‖ ≤ ‖z - C z‖ := norm_sub_norm_le z (C z)
    have hCbd : ‖C z‖ ≤ ‖C‖ * ‖z‖ := C.le_opNorm z
    change (1 - ‖C‖) * ‖z‖ ≤ ‖z - C z‖
    nlinarith
  constructor
  · intro hcl
    rw [Submodule.isRelClosable_iff_forall_tendsto]
    intro u hu y hlim
    have hu' : ∀ n, ((u n).1, (1 - C) (u n).2) ∈ Q.graph.lmCompRel (1 - C).toLinearMap :=
      fun n ↦ (Submodule.mem_lmCompRel).mpr ⟨(u n).2, hu n, rfl⟩
    have hlim' : Tendsto (fun n ↦ ((u n).1, (1 - C) (u n).2)) atTop (𝓝 ((0 : H), (1 - C) y)) :=
      (continuous_fst.continuousAt.tendsto.comp hlim).prodMk_nhds
        (((1 - C).continuous.tendsto y).comp (continuous_snd.continuousAt.tendsto.comp hlim))
    have hy0 : (1 - C) y = 0 :=
      (Submodule.isRelClosable_iff_forall_tendsto _).mp hcl _ hu' ((1 - C) y) hlim'
    have hle0 : (1 - ‖C‖) * ‖y‖ ≤ 0 := by simpa [hy0] using hbd y
    have hnorm0 : ‖y‖ ≤ 0 := le_of_mul_le_mul_left (by simpa using hle0) hpos
    exact norm_eq_zero.mp (le_antisymm hnorm0 (norm_nonneg y))
  · intro hcl
    rw [Submodule.isRelClosable_iff_forall_tendsto]
    intro u hu y hlim
    choose z hzQ hz using fun n ↦ (Submodule.mem_lmCompRel).mp (hu n)
    have hlim1 : Tendsto (fun n ↦ (u n).1) atTop (𝓝 0) :=
      continuous_fst.continuousAt.tendsto.comp hlim
    have hlim2 : Tendsto (fun n ↦ (1 - C) (z n)) atTop (𝓝 y) := by
      have hhz : (fun n ↦ (1 - C) (z n)) = fun n ↦ (u n).2 := funext fun n ↦ hz n
      rw [hhz]
      exact continuous_snd.continuousAt.tendsto.comp hlim
    have hcauchy : CauchySeq z := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hlim2.cauchySeq ((1 - ‖C‖) * ε) (mul_pos hpos hε)
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      rw [dist_eq_norm]
      have h1 : (1 - ‖C‖) * ‖z m - z n‖ ≤ ‖(1 - C) (z m - z n)‖ := hbd (z m - z n)
      have h2 : ‖(1 - C) (z m) - (1 - C) (z n)‖ < (1 - ‖C‖) * ε := by
        simpa only [dist_eq_norm] using hN m hm n hn
      rw [map_sub] at h1
      nlinarith
    obtain ⟨z₀, hz₀⟩ := cauchySeq_tendsto_of_complete hcauchy
    have hz₀_pair : Tendsto (fun n ↦ ((u n).1, z n)) atTop (𝓝 ((0 : H), z₀)) :=
      hlim1.prodMk_nhds hz₀
    have hz₀_zero : z₀ = 0 :=
      (Submodule.isRelClosable_iff_forall_tendsto _).mp hcl (fun n ↦ ((u n).1, z n))
        (fun n ↦ hzQ n) z₀ hz₀_pair
    have hlim2' : Tendsto (fun n ↦ (1 - C) (z n)) atTop (𝓝 ((1 - C) z₀)) :=
      (1 - C).continuous.tendsto z₀ |>.comp hz₀
    rw [hz₀_zero, map_zero] at hlim2'
    exact tendsto_nhds_unique hlim2 hlim2'

/-- Implication `\label{bet}` (`main.tex:1657-1659`): if `C^{1/2} Q` is singular (`0 ≤ C`), then
`C Q` is singular. -/
theorem isRelSingular_of_isRelSingular_posSqrt {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (Q : H →ₗ.[ℂ] K) {C : K →L[ℂ] K} (hC0 : 0 ≤ C)
    (hsing : Submodule.IsRelSingular (Q.graph.lmCompRel C.posSqrt.toLinearMap)) :
    Submodule.IsRelSingular (Q.graph.lmCompRel C.toLinearMap) := by
  have hcomp : Q.graph.lmCompRel C.toLinearMap =
      (Q.graph.lmCompRel C.posSqrt.toLinearMap).lmCompRel C.posSqrt.toLinearMap := by
    ext ⟨x, y⟩
    simp only [Submodule.mem_lmCompRel, ContinuousLinearMap.coe_coe]
    constructor
    · rintro ⟨z, hzQ, rfl⟩
      exact ⟨C.posSqrt z, ⟨z, hzQ, rfl⟩, ContinuousLinearMap.posSqrt_posSqrt_apply hC0 z⟩
    · rintro ⟨w, ⟨z, hzQ, rfl⟩, rfl⟩
      exact ⟨z, hzQ, (ContinuousLinearMap.posSqrt_posSqrt_apply hC0 z).symm⟩
  rw [hcomp]
  exact hsing.lmCompRel C.posSqrt


end LebesgueTypeUniqueness

end Papers.arxiv_2401_00584
