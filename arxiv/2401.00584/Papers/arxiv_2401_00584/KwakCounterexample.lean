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
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Counterexamples to Literal `Corollary kwak` without Minimality

Explicit genuine-carrier counterexamples proving that both conclusions of literal `Corollary kwak`
(`main.tex:1505-1517`) fail under the literal conditions of `Theorem Lebtypep` (including
`t₁.HasLowerBound c`) when `Q` is only a representing map (`IsRepresentingMap`) rather than a
minimal representing map (`IsMinimalRepresentingMap`).

All theorems in this module use only the standard Lean axioms.

## Main declarations

* `Papers.arxiv_2401_00584.not_kwak_literal`: on `H = ℂ`, `K = WithLp 2 (ℂ × ℂ)`,
  `Q φ = (φ, 0)`, and `C = diag(0, 1/2)`, all hypotheses of `Theorem Lebtypep` (plus
  `t₁.HasLowerBound 0`) hold and `(t₁ - 0)` and `t₂` are mutually singular, yet `C` is not an
  orthogonal projection.
* `Papers.arxiv_2401_00584.not_kwak_parallelSum_literal`: on `H = ℓ²(ℕ, ℂ)`,
  `K = WithLp 2 (ℓ²(ℕ, ℂ) × ℂ)`, `Q φ = (2^n φ_n, 0)`, and `C = (1/2)|u⟩⟨u|`, all hypotheses of
  `Theorem Lebtypep` (plus `t₁.HasLowerBound 0`) hold, yet
  `((t₁ - 0) : t₂)[φ, φ] ≠ ⟪((1 - C) : C) Q φ, Q φ⟫_ℂ`.

## Source correspondence

Addresses the Case-1 source erratum in `Corollary kwak` (`main.tex:1505-1517`) of
`arXiv:2401.00584`; see `README.md#formalization-notes`.
-/

public section

noncomputable section

open Complex Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Papers.arxiv_2401_00584

section KwakCounterexample

/-! ### Diagonal counterexample for the equivalence `(i) ↔ (ii)` of `Corollary kwak` -/

private def diagPairCLM (a b : ℝ) :
    WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ WithLp.toLp 2 ((a : ℂ) * x.fst, (b : ℂ) * x.snd)
      map_add' := fun x y ↦ by
        apply WithLp.ofLp_injective 2
        ext1 <;> simp [mul_add]
      map_smul' := fun r x ↦ by
        apply WithLp.ofLp_injective 2
        ext1
        · simp [smul_eq_mul]; ring
        · simp [smul_eq_mul]; ring }
    (max |a| |b|)
    (fun x ↦ by
      rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (le_max_of_le_left (abs_nonneg _))
        (norm_nonneg _)), mul_pow, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
      change ‖(a : ℂ) * x.fst‖ ^ 2 + ‖(b : ℂ) * x.snd‖ ^ 2 ≤
        max |a| |b| ^ 2 * (‖x.fst‖ ^ 2 + ‖x.snd‖ ^ 2)
      have ha : ‖(a : ℂ) * x.fst‖ ^ 2 ≤ max |a| |b| ^ 2 * ‖x.fst‖ ^ 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) 2) (sq_nonneg _)
      have hb : ‖(b : ℂ) * x.snd‖ ^ 2 ≤ max |a| |b| ^ 2 * ‖x.snd‖ ^ 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) 2) (sq_nonneg _)
      linarith)

private lemma diagPairCLM_apply (a b : ℝ) (x : WithLp 2 (ℂ × ℂ)) :
    diagPairCLM a b x = WithLp.toLp 2 ((a : ℂ) * x.fst, (b : ℂ) * x.snd) := rfl

private lemma diagPairCLM_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ diagPairCLM a b := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive]
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · change ⟪diagPairCLM a b x, y⟫_ℂ = ⟪x, diagPairCLM a b y⟫_ℂ
    rw [diagPairCLM_apply, diagPairCLM_apply, WithLp.prod_inner_apply, WithLp.prod_inner_apply]
    change ⟪(a : ℂ) * x.fst, y.fst⟫_ℂ + ⟪(b : ℂ) * x.snd, y.snd⟫_ℂ =
      ⟪x.fst, (a : ℂ) * y.fst⟫_ℂ + ⟪x.snd, (b : ℂ) * y.snd⟫_ℂ
    simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal]
    ring
  · rw [ContinuousLinearMap.reApplyInnerSelf_apply, diagPairCLM_apply, WithLp.prod_inner_apply,
      map_add]
    change 0 ≤ RCLike.re ⟪(a : ℂ) * x.fst, x.fst⟫_ℂ + RCLike.re ⟪(b : ℂ) * x.snd, x.snd⟫_ℂ
    have h1 : RCLike.re ⟪(a : ℂ) * x.fst, x.fst⟫_ℂ = a * ‖x.fst‖ ^ 2 := by
      rw [← smul_eq_mul, inner_smul_left, Complex.conj_ofReal, RCLike.re_to_complex,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        ← RCLike.re_to_complex, InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]
    have h2 : RCLike.re ⟪(b : ℂ) * x.snd, x.snd⟫_ℂ = b * ‖x.snd‖ ^ 2 := by
      rw [← smul_eq_mul, inner_smul_left, Complex.conj_ofReal, RCLike.re_to_complex,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        ← RCLike.re_to_complex, InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]
    rw [h1, h2]
    exact add_nonneg (mul_nonneg ha (sq_nonneg _)) (mul_nonneg hb (sq_nonneg _))

private lemma diagPairCLM_comp (a₁ b₁ a₂ b₂ : ℝ) :
    diagPairCLM a₁ b₁ ∘L diagPairCLM a₂ b₂ = diagPairCLM (a₁ * a₂) (b₁ * b₂) := by
  ext1 x
  apply WithLp.ofLp_injective 2
  ext1 <;> simp [diagPairCLM_apply, mul_assoc]

private lemma diagPairCLM_posSqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (diagPairCLM a b).posSqrt = diagPairCLM (Real.sqrt a) (Real.sqrt b) := by
  symm
  rw [ContinuousLinearMap.eq_posSqrt_iff (diagPairCLM_nonneg ha hb)]
  refine ⟨diagPairCLM_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
  rw [diagPairCLM_comp, Real.mul_self_sqrt ha, Real.mul_self_sqrt hb]

/-- Counterexample to the equivalence `(i) ↔ (ii)` of literal `Corollary kwak`
(`main.tex:1505-1517`) when `Q` is not assumed minimal: on `H = ℂ`, `K = WithLp 2 (ℂ × ℂ)`,
`c = 0`, `Q φ = (φ, 0)`, and `C = diag(0, 1/2)`, every hypothesis of `Theorem Lebtypep`
(including `t₁.HasLowerBound c`) holds and `t₁ - c` and `t₂` are mutually singular (`t₂ = 0`),
yet `C` is not an orthogonal projection. -/
theorem not_kwak_literal :
    ∃ (t t₁ t₂ : SesquilinearForm ℂ) (c : ℝ)
      (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (Q : ℂ →ₗ.[ℂ] K) (C : K →L[ℂ] K),
      t.IsSemibounded ∧ c ≤ t.lowerBound ∧ IsRepresentingMap t c Q ∧
        0 ≤ C ∧ ‖C‖ ≤ 1 ∧ SatisfiesKregQ Q C ∧ SatisfiesKsingQ0 Q C ∧
        t₁ = formOfRep c ((1 - C).posSqrt.toLinearMap.compPMap Q) ∧
        t₂ = formOfRep 0 (C.posSqrt.toLinearMap.compPMap Q) ∧
        IsLebesgueTypeDecomp t t₁ t₂ ∧ t₁.HasLowerBound c ∧
        ∃ (hh₁ : (t₁.shiftSub c).IsNonnegative) (hh₂ : t₂.IsNonnegative)
          (hdom : (t₁.shiftSub c).domain = t₂.domain),
          IsMutuallySingular (t₁.shiftSub c) t₂ hh₁ hh₂ hdom ∧ ¬ IsStarProjection C := by
  let K : Type := WithLp 2 (ℂ × ℂ)
  let Q : ℂ →ₗ.[ℂ] K := (WithLp.inlL 2 ℂ ℂ ℂ).toLinearMap.toPMap ⊤
  let t : SesquilinearForm ℂ := formOfRep 0 Q
  let C : K →L[ℂ] K := diagPairCLM 0 (1 / 2)
  let t₁ : SesquilinearForm ℂ := formOfRep 0 ((1 - C).posSqrt.toLinearMap.compPMap Q)
  let t₂ : SesquilinearForm ℂ := formOfRep 0 (C.posSqrt.toLinearMap.compPMap Q)
  have hQ : IsRepresentingMap t 0 Q := isRepresentingMap_formOfRep 0 Q
  have hne : t.domain ≠ ⊥ := by
    intro hbot
    have h1 : (1 : ℂ) ∈ t.domain := by
      change (1 : ℂ) ∈ Q.domain
      trivial
    rw [hbot, Submodule.mem_bot] at h1
    exact one_ne_zero h1
  have hlb : (0 : ℝ) ≤ t.lowerBound :=
    SesquilinearForm.le_lowerBound_of_hasLowerBound hQ.hasLowerBound hne
  have hC0 : 0 ≤ C := diagPairCLM_nonneg le_rfl (by norm_num)
  have hC1 : ‖C‖ ≤ 1 := by
    dsimp only [C, diagPairCLM]
    exact (LinearMap.mkContinuous_norm_le _ (le_max_of_le_left (abs_nonneg _)) _).trans
      (by norm_num)
  have h1C_eq : 1 - C = diagPairCLM 1 (1 / 2) := by
    ext1 x
    apply WithLp.ofLp_injective 2
    rw [sub_apply, one_apply_eq_self, diagPairCLM_apply, diagPairCLM_apply]
    ext1
    · change x.fst - ((0 : ℝ) : ℂ) * x.fst = ((1 : ℝ) : ℂ) * x.fst
      simp
    · change x.snd - ((1 / 2 : ℝ) : ℂ) * x.snd = ((1 / 2 : ℝ) : ℂ) * x.snd
      push_cast
      ring
  have h1C_sqrt : (1 - C).posSqrt = diagPairCLM 1 (Real.sqrt (1 / 2)) := by
    rw [h1C_eq, diagPairCLM_posSqrt zero_le_one (by norm_num), Real.sqrt_one]
  have hC_sqrt : C.posSqrt = diagPairCLM 0 (Real.sqrt (1 / 2)) := by
    rw [show C = diagPairCLM 0 (1 / 2) from rfl, diagPairCLM_posSqrt le_rfl (by norm_num),
      Real.sqrt_zero]
  have hadj_mem : ∀ y : K, (y, y.fst) ∈ Q.graph.adjoint := fun y ↦ by
    rw [Submodule.mem_adjoint_iff]
    intro a b hab
    obtain ⟨φ, rfl, rfl⟩ := (LinearPMap.mem_graph_iff Q).mp hab
    have hQb : Q φ = WithLp.toLp 2 ((φ : ℂ), (0 : ℂ)) := rfl
    rw [hQb, WithLp.prod_inner_apply]
    simp
  have hadj_top : Q.graph.adjoint.relDom = ⊤ := by
    rw [eq_top_iff]
    intro y _
    exact Submodule.mem_relDom.mpr ⟨y.fst, hadj_mem y⟩
  have hKreg : SatisfiesKregQ Q C := by
    rw [satisfiesKregQ_def, hadj_top]
    have hinf : ∀ x : K, x ∈ (LinearMap.range (1 - C).toLinearMap).topologicalClosure →
        x ∈ (LinearMap.range (1 - C).toLinearMap).topologicalClosure ⊓
          (⊤ : Submodule ℂ K).comap (1 - C).posSqrt.toLinearMap :=
      fun x hx ↦ ⟨hx, trivial⟩
    have hsub : (LinearMap.range (1 - C).toLinearMap).topologicalClosure ⊓
        (⊤ : Submodule ℂ K).comap (1 - C).posSqrt.toLinearMap =
        (LinearMap.range (1 - C).toLinearMap).topologicalClosure :=
      le_antisymm inf_le_left hinf
    rw [hsub]
    exact (Submodule.isClosed_topologicalClosure _).submodule_topologicalClosure_eq
  have hKsing : SatisfiesKsingQ0 Q C := by
    rw [satisfiesKsingQ0_def]
    rintro y ⟨⟨z, hz⟩, _⟩
    rw [Submodule.mem_relKer]
    have hy1 : y.fst = 0 := by
      have hz' : C.posSqrt z = y := hz
      rw [hC_sqrt, diagPairCLM_apply] at hz'
      have hfst := congrArg WithLp.ofLp hz'
      have hfst' := congrArg Prod.fst hfst
      simpa using hfst'.symm
    have hmem := hadj_mem y
    rwa [hy1] at hmem
  have hdec : IsLebesgueTypeDecomp t t₁ t₂ :=
    lebtypep_of_contraction hQ hC0 hC1 hKreg hKsing
  have ht1_lb : t₁.HasLowerBound 0 := (isRepresentingMap_formOfRep 0 _).hasLowerBound
  have hh₁ : (t₁.shiftSub 0).IsNonnegative := SesquilinearForm.IsNonnegative.shiftSub ht1_lb
  have hh₂ : t₂.IsNonnegative := ((isLebesgueTypeDecomp_def t t₁ t₂).mp hdec).2.2.2.2.2.1
  have hdom : (t₁.shiftSub 0).domain = t₂.domain :=
    (SesquilinearForm.shiftSub_domain t₁ 0).trans
      (((isLebesgueTypeDecomp_def t t₁ t₂).mp hdec).1.symm.trans
        ((isLebesgueTypeDecomp_def t t₁ t₂).mp hdec).2.1)
  have ht2_zero : ∀ ψ : t₂.domain, t₂.diag ψ = 0 := fun ψ ↦ by
    have hzero : (C.posSqrt.toLinearMap.compPMap Q) ψ = 0 := by
      change C.posSqrt (WithLp.toLp 2 ((ψ : ℂ), (0 : ℂ))) = 0
      rw [hC_sqrt, diagPairCLM_apply]
      apply WithLp.ofLp_injective 2
      ext1 <;> simp
    have hd := formOfRep_diag 0 (C.posSqrt.toLinearMap.compPMap Q) ψ
    change t₂.diag ψ = _ at hd
    rw [hd, hzero, norm_zero, zero_pow two_ne_zero, zero_mul, add_zero, Complex.ofReal_zero]
  have hms : IsMutuallySingular (t₁.shiftSub 0) t₂ hh₁ hh₂ hdom := by
    let Q₀ : ℂ →ₗ.[ℂ] ℂ := LinearMap.id.toPMap ⊤
    have hQ₀_rep : IsRepresentingMap (t.shiftSub 0) 0 Q₀ := by
      rw [isRepresentingMap_def]
      refine ⟨?_, fun φ ψ ↦ ?_⟩
      · rw [SesquilinearForm.shiftSub_domain]
        exact hQ.domain_eq
      · have hQt := ((isRepresentingMap_def t 0 Q).mp hQ).2 ⟨φ.1, trivial⟩ ⟨ψ.1, trivial⟩
        have hQφ : Q ⟨φ.1, trivial⟩ = WithLp.toLp 2 ((φ : ℂ), (0 : ℂ)) := rfl
        have hQψ : Q ⟨ψ.1, trivial⟩ = WithLp.toLp 2 ((ψ : ℂ), (0 : ℂ)) := rfl
        change t.form ⟨φ.1, trivial⟩ ⟨ψ.1, trivial⟩ - ((0 : ℝ) : ℂ) * ⟪(ψ : ℂ), (φ : ℂ)⟫_ℂ -
          ((0 : ℝ) : ℂ) * ⟪(ψ : ℂ), (φ : ℂ)⟫_ℂ = ⟪Q₀ ψ, Q₀ φ⟫_ℂ
        simp only [Complex.ofReal_zero, zero_mul, sub_zero] at hQt ⊢
        rw [hQt, hQψ, hQφ, WithLp.prod_inner_apply]
        simp [Q₀]
        rfl
    have hQ₀_dense : Dense (LinearMap.range Q₀.toFun : Set ℂ) := by
      have huniv : (LinearMap.range Q₀.toFun : Set ℂ) = Set.univ := by
        ext z
        exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨⟨z, trivial⟩, rfl⟩⟩
      rw [huniv]
      exact dense_univ
    have hQ₀_min : IsMinimalRepresentingMap (t.shiftSub 0) 0 Q₀ :=
      (isMinimalRepresentingMap_def _ _ _).mpr ⟨hQ₀_rep, hQ₀_dense⟩
    have hC₀_proj : IsStarProjection (0 : ℂ →L[ℂ] ℂ) := ⟨zero_mul _, star_zero _⟩
    have h1_dom : (t₁.shiftSub 0).domain =
        (formOfRep 0 ((1 - (0 : ℂ →L[ℂ] ℂ)).posSqrt.toLinearMap.compPMap Q₀)).domain := by
      rw [SesquilinearForm.shiftSub_domain, formOfRep_domain, formOfRep_domain]
      rfl
    have h1_eq : t₁.shiftSub 0 =
        formOfRep 0 ((1 - (0 : ℂ →L[ℂ] ℂ)).posSqrt.toLinearMap.compPMap Q₀) := by
      refine SesquilinearForm.eq_of_isSymmetric_of_diag_eq
        ((SesquilinearForm.isSemibounded_shiftSub_iff t₁ 0).mpr
          (isRepresentingMap_formOfRep 0 _).isSemibounded).isSymmetric
        (isRepresentingMap_formOfRep 0 _).isSymmetric h1_dom fun φ ↦ ?_
      have hφ1 : (φ : ℂ) ∈ (formOfRep 0 ((1 - C).posSqrt.toLinearMap.compPMap Q)).domain := by
        change (φ : ℂ) ∈ Q.domain
        trivial
      have hd1 := formOfRep_diag 0 ((1 - C).posSqrt.toLinearMap.compPMap Q) ⟨φ.1, hφ1⟩
      have hd2 := formOfRep_diag 0 ((1 - (0 : ℂ →L[ℂ] ℂ)).posSqrt.toLinearMap.compPMap Q₀) φ
      have hL : (t₁.shiftSub 0).diag ⟨φ.1, (SetLike.ext_iff.mp h1_dom _).mpr φ.2⟩ =
          (formOfRep 0 ((1 - C).posSqrt.toLinearMap.compPMap Q)).diag ⟨φ.1, hφ1⟩ := by
        rw [SesquilinearForm.shiftSub_diag, zero_mul, Complex.ofReal_zero, sub_zero]
        rfl
      have hnormL : ‖((1 - C).posSqrt.toLinearMap.compPMap Q) ⟨φ.1, hφ1⟩‖ ^ 2 =
          ‖(φ : ℂ)‖ ^ 2 := by
        change ‖(1 - C).posSqrt (WithLp.toLp 2 ((φ : ℂ), (0 : ℂ)))‖ ^ 2 = _
        rw [h1C_sqrt, diagPairCLM_apply, WithLp.prod_norm_sq_eq_of_L2]
        simp
      have hnormR : ‖((1 - (0 : ℂ →L[ℂ] ℂ)).posSqrt.toLinearMap.compPMap Q₀) φ‖ ^ 2 =
          ‖(φ : ℂ)‖ ^ 2 := by
        change ‖(1 - (0 : ℂ →L[ℂ] ℂ)).posSqrt (φ : ℂ)‖ ^ 2 = _
        rw [ContinuousLinearMap.posSqrt_of_isStarProjection hC₀_proj.one_sub]
        simp
      have hdiagL : (t₁.shiftSub 0).diag ⟨φ.1, (SetLike.ext_iff.mp h1_dom _).mpr φ.2⟩ =
          ((‖(φ : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
        rw [hL, hd1, zero_mul, zero_add]
        exact congrArg (fun r : ℝ ↦ (r : ℂ)) hnormL
      have hdiagR :
          (formOfRep 0 ((1 - (0 : ℂ →L[ℂ] ℂ)).posSqrt.toLinearMap.compPMap Q₀)).diag φ =
            ((‖(φ : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
        rw [hd2, zero_mul, zero_add]
        exact congrArg (fun r : ℝ ↦ (r : ℂ)) hnormR
      exact hdiagL.trans hdiagR.symm
    have h2_dom : t₂.domain =
        (formOfRep 0 ((0 : ℂ →L[ℂ] ℂ).posSqrt.toLinearMap.compPMap Q₀)).domain := by
      rw [formOfRep_domain, formOfRep_domain]
      rfl
    have h2_eq : t₂ = formOfRep 0 ((0 : ℂ →L[ℂ] ℂ).posSqrt.toLinearMap.compPMap Q₀) := by
      refine SesquilinearForm.eq_of_isSymmetric_of_diag_eq
        (isNonnegative_formOfRep _).isSymmetric (isNonnegative_formOfRep _).isSymmetric
        h2_dom fun φ ↦ ?_
      have hφ2 : (φ : ℂ) ∈ t₂.domain := by
        change (φ : ℂ) ∈ Q.domain
        trivial
      have hdR := formOfRep_diag 0 ((0 : ℂ →L[ℂ] ℂ).posSqrt.toLinearMap.compPMap Q₀) φ
      have hzeroR : ((0 : ℂ →L[ℂ] ℂ).posSqrt.toLinearMap.compPMap Q₀) φ = 0 := by
        change (0 : ℂ →L[ℂ] ℂ).posSqrt (φ : ℂ) = 0
        rw [ContinuousLinearMap.posSqrt_of_isStarProjection hC₀_proj]
        simp
      change t₂.diag ⟨φ.1, (SetLike.ext_iff.mp h2_dom _).mpr φ.2⟩ =
        (formOfRep 0 ((0 : ℂ →L[ℂ] ℂ).posSqrt.toLinearMap.compPMap Q₀)).diag φ
      rw [ht2_zero ⟨φ.1, hφ2⟩, hdR, hzeroR]
      simp
    have hdom₁ : (t₁.shiftSub 0).domain = (t.shiftSub 0).domain := by
      rw [SesquilinearForm.shiftSub_domain, SesquilinearForm.shiftSub_domain]
      exact ((isLebesgueTypeDecomp_def t t₁ t₂).mp hdec).1.symm
    exact (isMutuallySingular_iff_isStarProjection hQ₀_min le_rfl (by simp) hh₁ hh₂
      hdom₁ hdom h1_eq h2_eq).mpr hC₀_proj
  have hnot_proj : ¬ IsStarProjection C := by
    intro hC_proj
    have hid := congrArg (· (WithLp.toLp 2 ((0 : ℂ), (1 : ℂ)))) hC_proj.isIdempotentElem
    have hid2 : (C (C (WithLp.toLp 2 ((0 : ℂ), (1 : ℂ))))).snd =
        (C (WithLp.toLp 2 ((0 : ℂ), (1 : ℂ)))).snd := congrArg (fun z : K ↦ z.snd) hid
    have hv1 : (C (C (WithLp.toLp 2 ((0 : ℂ), (1 : ℂ))))).snd = (1 / 4 : ℂ) := by
      dsimp only [C]
      rw [diagPairCLM_apply, diagPairCLM_apply]
      change ((1 / 2 : ℝ) : ℂ) * (((1 / 2 : ℝ) : ℂ) * (1 : ℂ)) = (1 / 4 : ℂ)
      push_cast
      norm_num
    have hv2 : (C (WithLp.toLp 2 ((0 : ℂ), (1 : ℂ)))).snd = (1 / 2 : ℂ) := by
      dsimp only [C]
      rw [diagPairCLM_apply]
      change ((1 / 2 : ℝ) : ℂ) * (1 : ℂ) = (1 / 2 : ℂ)
      push_cast
      norm_num
    rw [hv1, hv2] at hid2
    norm_num at hid2
  exact ⟨t, t₁, t₂, 0, K, inferInstance, inferInstance, inferInstance, Q, C, hQ.isSemibounded, hlb,
    hQ, hC0, hC1, hKreg, hKsing, rfl, rfl, hdec, ht1_lb, hh₁, hh₂, hdom, hms, hnot_proj⟩

/-! ### `ℓ² ⊕ ℂ` counterexample for the parallel-sum formula of `Corollary kwak` -/

private def finSuppL2Dom : Submodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2) where
  carrier := {φ | ∃ N : ℕ, ∀ n ≥ N, φ n = 0}
  zero_mem' := ⟨0, fun _ _ ↦ rfl⟩
  add_mem' {φ ψ} hφ hψ := by
    obtain ⟨N₁, hN₁⟩ := hφ
    obtain ⟨N₂, hN₂⟩ := hψ
    exact ⟨max N₁ N₂, fun n hn ↦ by
      simp [hN₁ n (le_trans (le_max_left _ _) hn), hN₂ n (le_trans (le_max_right _ _) hn)]⟩
  smul_mem' c {φ} hφ := by
    obtain ⟨N, hN⟩ := hφ
    exact ⟨N, fun n hn ↦ by simp [hN n hn]⟩

private def exp2L2Dom : Submodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2) where
  carrier := {φ | Memℓp (fun n : ℕ ↦ ((2 ^ n : ℕ) : ℂ) * φ n) 2}
  zero_mem' := by
    change Memℓp (fun n : ℕ ↦ ((2 ^ n : ℕ) : ℂ) * (0 : lp (fun _ : ℕ ↦ ℂ) 2) n) 2
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal), ENNReal.toReal_ofNat]
    simp [summable_zero]
  add_mem' {φ ψ} hφ hψ := by
    change Memℓp (fun n : ℕ ↦ ((2 ^ n : ℕ) : ℂ) * (φ + ψ) n) 2
    have hsum := hφ.add hψ
    convert hsum using 1
    ext n
    change ((2 ^ n : ℕ) : ℂ) * (φ n + ψ n) =
      ((2 ^ n : ℕ) : ℂ) * φ n + ((2 ^ n : ℕ) : ℂ) * ψ n
    ring
  smul_mem' c {φ} hφ := by
    change Memℓp (fun n : ℕ ↦ ((2 ^ n : ℕ) : ℂ) * (c • φ) n) 2
    have hsm := hφ.const_smul c
    convert hsm using 1
    ext n
    change ((2 ^ n : ℕ) : ℂ) * (c * φ n) = c * (((2 ^ n : ℕ) : ℂ) * φ n)
    ring

private def exp2L2Map : exp2L2Dom →ₗ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 where
  toFun φ := ⟨fun n ↦ ((2 ^ n : ℕ) : ℂ) * (φ : lp (fun _ : ℕ ↦ ℂ) 2) n, φ.2⟩
  map_add' φ ψ := by
    ext n
    change ((2 ^ n : ℕ) : ℂ) * ((φ : lp (fun _ : ℕ ↦ ℂ) 2) n +
      (ψ : lp (fun _ : ℕ ↦ ℂ) 2) n) =
      ((2 ^ n : ℕ) : ℂ) * (φ : lp (fun _ : ℕ ↦ ℂ) 2) n +
      ((2 ^ n : ℕ) : ℂ) * (ψ : lp (fun _ : ℕ ↦ ℂ) 2) n
    ring
  map_smul' c φ := by
    ext n
    change ((2 ^ n : ℕ) : ℂ) * (c * (φ : lp (fun _ : ℕ ↦ ℂ) 2) n) =
      c * (((2 ^ n : ℕ) : ℂ) * (φ : lp (fun _ : ℕ ↦ ℂ) 2) n)
    ring

private lemma finSupp_le_exp2L2Dom : finSuppL2Dom ≤ exp2L2Dom := by
  intro φ hφ
  obtain ⟨N, hN⟩ := hφ
  change Memℓp (fun n : ℕ ↦ ((2 ^ n : ℕ) : ℂ) * φ n) 2
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal), ENNReal.toReal_ofNat]
  exact summable_of_ne_finset_zero (s := Finset.range N) fun n hn ↦ by
    rw [Finset.mem_range, not_lt] at hn
    simp [hN n hn]

private lemma dense_finSuppL2Dom :
    Dense (finSuppL2Dom : Set (lp (fun _ : ℕ ↦ ℂ) 2)) := by
  let H₀ := lp (fun _ : ℕ ↦ ℂ) 2
  rw [dense_iff_closure_eq]
  change (finSuppL2Dom.topologicalClosure : Set H₀) = Set.univ
  rw [← Submodule.top_coe (R := ℂ) (M := H₀), SetLike.coe_set_eq,
    ← Submodule.orthogonal_eq_bot_iff, Submodule.orthogonal_closure, Submodule.eq_bot_iff]
  intro y hy
  ext n
  have he : lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (1 : ℂ) ∈ finSuppL2Dom :=
    ⟨n + 1, fun k hk ↦ by simp [lp.single_apply, Pi.single_apply]; omega⟩
  have horth : ⟪lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (1 : ℂ), y⟫_ℂ = 0 := hy _ he
  rw [lp.inner_eq_tsum, tsum_eq_single n (fun k hk ↦ by simp [lp.single_apply, hk])] at horth
  simpa [lp.single_apply] using horth

private def rankOneProj {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (u : K) (hu : ‖u‖ = 1) : K →L[ℂ] K :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟪u, x⟫_ℂ • u
      map_add' := fun x y ↦ by simp [inner_add_right, add_smul]
      map_smul' := fun r x ↦ by simp [inner_smul_right, smul_smul] }
    1
    (fun x ↦ by
      change ‖⟪u, x⟫_ℂ • u‖ ≤ 1 * ‖x‖
      rw [one_mul, norm_smul, hu, mul_one]
      calc ‖⟪u, x⟫_ℂ‖ ≤ ‖u‖ * ‖x‖ := norm_inner_le_norm u x
        _ = ‖x‖ := by rw [hu, one_mul])

private lemma rankOneProj_apply {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    (u : K) (hu : ‖u‖ = 1) (x : K) :
    rankOneProj u hu x = ⟪u, x⟫_ℂ • u := rfl

private lemma isStarProjection_norm_le_one' {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {P : K →L[ℂ] K}
    (hP : IsStarProjection P) : ‖P‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  have hsq : ‖P x‖ ^ 2 + ‖x - P x‖ ^ 2 = ‖x‖ ^ 2 := by
    have horth : ⟪P x, x - P x⟫_ℂ = 0 := by
      rw [← ContinuousLinearMap.adjoint_inner_right, hP.isSelfAdjoint.adjoint_eq, map_sub]
      have hid : P (P x) = P x := congrArg (· x) hP.isIdempotentElem
      rw [hid, sub_self, inner_zero_right]
    have hnorm := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
      (𝕜 := ℂ) (P x) (x - P x) horth
    rw [add_sub_cancel, ← sq, ← sq, ← sq] at hnorm
    nlinarith
  nlinarith [sq_nonneg ‖x - P x‖, norm_nonneg (P x), norm_nonneg x]

private lemma isStarProjection_nonneg' {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {P : K →L[ℂ] K}
    (hP : IsStarProjection P) : 0 ≤ P := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive]
  refine ⟨ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hP.isSelfAdjoint, fun x ↦ ?_⟩
  have hid : P (P x) = P x := congrArg (· x) hP.isIdempotentElem
  have hinner : ⟪P x, x⟫_ℂ = ⟪P x, P x⟫_ℂ := by
    conv_lhs => rw [← hid, ← ContinuousLinearMap.adjoint_inner_right, hP.isSelfAdjoint.adjoint_eq]
  change 0 ≤ RCLike.re ⟪P x, x⟫_ℂ
  rw [hinner, ← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]
  positivity

private lemma isStarProjection_rankOneProj {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (u : K) (hu : ‖u‖ = 1) :
    IsStarProjection (rankOneProj u hu) := by
  have hnonneg : 0 ≤ rankOneProj u hu := by
    rw [ContinuousLinearMap.nonneg_iff_isPositive]
    refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
    · change ⟪⟪u, x⟫_ℂ • u, y⟫_ℂ = ⟪x, ⟪u, y⟫_ℂ • u⟫_ℂ
      rw [inner_smul_left, inner_smul_right, starRingEnd_apply, RCLike.star_def, inner_conj_symm,
        mul_comm]
    · rw [ContinuousLinearMap.reApplyInnerSelf_apply, rankOneProj_apply, inner_smul_left,
        RCLike.re_to_complex, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
      exact sq_nonneg _
  refine ⟨?_, (ContinuousLinearMap.nonneg_iff_isPositive.mp hnonneg).isSelfAdjoint⟩
  ext1 x
  change rankOneProj u hu (rankOneProj u hu x) = rankOneProj u hu x
  rw [rankOneProj_apply, rankOneProj_apply, inner_smul_right, inner_self_eq_norm_sq_to_K, hu]
  simp

private lemma posSqrt_half_rankOneProj {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (u : K) (hu : ‖u‖ = 1) :
    (((1 / 2 : ℝ) : ℂ) • rankOneProj u hu).posSqrt =
      ((Real.sqrt (1 / 2) : ℝ) : ℂ) • rankOneProj u hu := by
  have hP := isStarProjection_rankOneProj u hu
  have hP0 : 0 ≤ rankOneProj u hu := isStarProjection_nonneg' hP
  have hnn : ∀ {r : ℝ}, 0 ≤ r → 0 ≤ ((r : ℝ) : ℂ) • rankOneProj u hu := fun {r} hr ↦ by
    rw [ContinuousLinearMap.nonneg_iff_isPositive]
    have hp := ContinuousLinearMap.nonneg_iff_isPositive.mp hP0
    refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
    · simp only [ContinuousLinearMap.coe_coe, smul_apply, inner_smul_left,
        inner_smul_right, Complex.conj_ofReal]
      rw [← ContinuousLinearMap.coe_coe (rankOneProj u hu), hp.1 x y]
    · rw [ContinuousLinearMap.reApplyInnerSelf_apply, smul_apply, inner_smul_left,
        Complex.conj_ofReal, RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      exact mul_nonneg hr (hp.2 x)
  symm
  rw [ContinuousLinearMap.eq_posSqrt_iff (hnn (by norm_num))]
  refine ⟨hnn (Real.sqrt_nonneg _), ?_⟩
  ext1 x
  change (((Real.sqrt (1 / 2) : ℝ) : ℂ) • rankOneProj u hu)
      ((((Real.sqrt (1 / 2) : ℝ) : ℂ) • rankOneProj u hu) x) =
    (((1 / 2 : ℝ) : ℂ) • rankOneProj u hu) x
  rw [smul_apply, smul_apply, smul_apply, map_smul, smul_smul, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (by norm_num)]
  have hid : rankOneProj u hu (rankOneProj u hu x) = rankOneProj u hu x :=
    congrArg (· x) hP.isIdempotentElem
  rw [hid]

private lemma posSqrt_one_sub_half_rankOneProj {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] (u : K) (hu : ‖u‖ = 1) :
    (1 - ((1 / 2 : ℝ) : ℂ) • rankOneProj u hu).posSqrt =
      (1 - rankOneProj u hu) + ((Real.sqrt (1 / 2) : ℝ) : ℂ) • rankOneProj u hu := by
  have hP := isStarProjection_rankOneProj u hu
  have h1P := hP.one_sub
  have hP0 : 0 ≤ rankOneProj u hu := isStarProjection_nonneg' hP
  have h1P0 : 0 ≤ 1 - rankOneProj u hu := isStarProjection_nonneg' h1P
  have hC1 : ‖((1 / 2 : ℝ) : ℂ) • rankOneProj u hu‖ ≤ 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    have hle1 : ‖rankOneProj u hu‖ ≤ 1 := isStarProjection_norm_le_one' hP
    nlinarith [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hnn_C : 0 ≤ ((1 / 2 : ℝ) : ℂ) • rankOneProj u hu := by
    rw [ContinuousLinearMap.nonneg_iff_isPositive]
    have hp := ContinuousLinearMap.nonneg_iff_isPositive.mp hP0
    refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
    · simp only [ContinuousLinearMap.coe_coe, smul_apply, inner_smul_left,
        inner_smul_right, Complex.conj_ofReal]
      rw [← ContinuousLinearMap.coe_coe (rankOneProj u hu), hp.1 x y]
    · rw [ContinuousLinearMap.reApplyInnerSelf_apply, smul_apply, inner_smul_left,
        Complex.conj_ofReal, RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      exact mul_nonneg (by norm_num) (hp.2 x)
  have h1C_nn := one_sub_nonneg_of_opNorm_le_one hnn_C hC1
  let S := (1 - rankOneProj u hu) + ((Real.sqrt (1 / 2) : ℝ) : ℂ) • rankOneProj u hu
  have hS_nn : 0 ≤ S := by
    rw [ContinuousLinearMap.nonneg_iff_isPositive]
    have hp1 := ContinuousLinearMap.nonneg_iff_isPositive.mp h1P0
    have hp2 := ContinuousLinearMap.nonneg_iff_isPositive.mp hP0
    refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
    · simp only [S, ContinuousLinearMap.coe_coe, add_apply, smul_apply, inner_add_left,
        inner_add_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
      rw [← ContinuousLinearMap.coe_coe (1 - rankOneProj u hu), hp1.1 x y,
        ← ContinuousLinearMap.coe_coe (rankOneProj u hu), hp2.1 x y]
    · rw [ContinuousLinearMap.reApplyInnerSelf_apply]
      change 0 ≤ RCLike.re ⟪(1 - rankOneProj u hu) x +
        ((Real.sqrt (1 / 2) : ℝ) : ℂ) • rankOneProj u hu x, x⟫_ℂ
      rw [inner_add_left, inner_smul_left, Complex.conj_ofReal, map_add]
      simp only [RCLike.re_to_complex]
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      exact add_nonneg (hp1.2 x) (mul_nonneg (Real.sqrt_nonneg _) (hp2.2 x))
  symm
  rw [ContinuousLinearMap.eq_posSqrt_iff h1C_nn]
  refine ⟨hS_nn, ?_⟩
  ext1 x
  have hid : rankOneProj u hu (rankOneProj u hu x) = rankOneProj u hu x :=
    congrArg (· x) hP.isIdempotentElem
  have h1_id : (1 - rankOneProj u hu) ((1 - rankOneProj u hu) x) = (1 - rankOneProj u hu) x :=
    congrArg (· x) h1P.isIdempotentElem
  have hcross1 : (1 - rankOneProj u hu) (rankOneProj u hu x) = 0 := by
    simp [hid]
  have hcross2 : rankOneProj u hu ((1 - rankOneProj u hu) x) = 0 := by
    simp [map_sub, hid]
  have h1 : (1 - rankOneProj u hu) (S x) = (1 - rankOneProj u hu) x := by
    change (1 - rankOneProj u hu)
      ((1 - rankOneProj u hu) x + ((Real.sqrt (1 / 2) : ℝ) : ℂ) • rankOneProj u hu x) = _
    rw [map_add, map_smul, h1_id, hcross1, smul_zero, add_zero]
  have h2 : rankOneProj u hu (S x) = ((Real.sqrt (1 / 2) : ℝ) : ℂ) • rankOneProj u hu x := by
    change rankOneProj u hu
      ((1 - rankOneProj u hu) x + ((Real.sqrt (1 / 2) : ℝ) : ℂ) • rankOneProj u hu x) = _
    rw [map_add, map_smul, hcross2, hid, zero_add]
  change S (S x) = (1 - ((1 / 2 : ℝ) : ℂ) • rankOneProj u hu) x
  have hS2 : S (S x) = (1 - rankOneProj u hu) x +
      (((Real.sqrt (1 / 2) : ℝ) : ℂ) * ((Real.sqrt (1 / 2) : ℝ) : ℂ)) • rankOneProj u hu x := by
    change (1 - rankOneProj u hu) (S x) + ((Real.sqrt (1 / 2) : ℝ) : ℂ) • rankOneProj u hu (S x) = _
    rw [h1, h2, smul_smul]
  rw [hS2, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num), sub_apply, one_apply_eq_self,
    sub_apply, one_apply_eq_self, smul_apply]
  push_cast
  module

/-- Counterexample to the parallel-sum formula in literal `Corollary kwak`
(`main.tex:1505-1517`) when `Q` is not assumed minimal: on `H = ℓ²(ℕ, ℂ)` and `K = ℓ²(ℕ, ℂ) ⊕ ℂ`,
there exist a semibounded form `t`, representing map `Q` (non-minimal), and contraction `C`
satisfying every hypothesis of `Theorem Lebtypep` (including `t₁.HasLowerBound c`), yet
`((t₁ - c) : t₂)[φ, φ] ≠ ⟪((1 - C) : C) Q φ, Q φ⟫_ℂ`. -/
theorem not_kwak_parallelSum_literal :
    ∃ (t t₁ t₂ : SesquilinearForm (lp (fun _ : ℕ ↦ ℂ) 2)) (c : ℝ)
      (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (Q : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ.[ℂ] K) (C : K →L[ℂ] K),
      t.IsSemibounded ∧ c ≤ t.lowerBound ∧ IsRepresentingMap t c Q ∧
        ∃ (hC0 : 0 ≤ C) (hC1 : ‖C‖ ≤ 1),
          SatisfiesKregQ Q C ∧ SatisfiesKsingQ0 Q C ∧
          t₁ = formOfRep c ((1 - C).posSqrt.toLinearMap.compPMap Q) ∧
          t₂ = formOfRep 0 (C.posSqrt.toLinearMap.compPMap Q) ∧
          IsLebesgueTypeDecomp t t₁ t₂ ∧ t₁.HasLowerBound c ∧
          ∃ (hh₁ : (t₁.shiftSub c).IsNonnegative) (hh₂ : t₂.IsNonnegative)
            (hdom : (t₁.shiftSub c).domain = t₂.domain)
            (φ : (formParallelSum (t₁.shiftSub c) t₂ hh₁ hh₂ hdom).domain)
            (φQ : Q.domain),
            (φ : lp (fun _ : ℕ ↦ ℂ) 2) = (φQ : lp (fun _ : ℕ ↦ ℂ) 2) ∧
            (formParallelSum (t₁.shiftSub c) t₂ hh₁ hh₂ hdom).form φ φ ≠
              ⟪opParallelSum (1 - C) C (one_sub_nonneg_of_opNorm_le_one hC0 hC1) hC0 (Q φQ),
                Q φQ⟫_ℂ := by
  let H₀ : Type := lp (fun _ : ℕ ↦ ℂ) 2
  let K : Type := WithLp 2 (H₀ × ℂ)
  let Q₀ : H₀ →ₗ.[ℂ] H₀ := { domain := exp2L2Dom, toFun := exp2L2Map }
  let Q : H₀ →ₗ.[ℂ] K :=
    { domain := exp2L2Dom, toFun := (WithLp.inlL 2 ℂ H₀ ℂ).toLinearMap.comp exp2L2Map }
  let t : SesquilinearForm H₀ := formOfRep 0 Q
  have hQ : IsRepresentingMap t 0 Q := isRepresentingMap_formOfRep 0 Q
  have hne : t.domain ≠ ⊥ := by
    intro hbot
    have he : lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ) ∈ t.domain := by
      change lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ) ∈ Q.domain
      exact finSupp_le_exp2L2Dom ⟨1, fun k hk ↦ by simp [lp.single_apply, Pi.single_apply]; omega⟩
    rw [hbot, Submodule.mem_bot] at he
    have h1 := congrArg (fun v : H₀ ↦ v 0) he
    simp [lp.single_apply] at h1
  have hlb : (0 : ℝ) ≤ t.lowerBound :=
    SesquilinearForm.le_lowerBound_of_hasLowerBound hQ.hasLowerBound hne
  have hu₀_mem : Memℓp (fun n : ℕ ↦ (1 / 2 : ℂ) ^ n) 2 := by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal), ENNReal.toReal_ofNat]
    have hnorm : (fun n : ℕ ↦ ‖(1 / 2 : ℂ) ^ n‖ ^ (2 : ℝ)) = fun n ↦ (1 / 4 : ℝ) ^ n := by
      ext n
      rw [norm_pow, Real.rpow_two, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num, ← pow_mul, mul_comm,
        pow_mul]
      norm_num
    rw [hnorm]
    exact summable_geometric_of_lt_one (by norm_num) (by norm_num)
  let u₀ : H₀ := ⟨fun n ↦ (1 / 2 : ℂ) ^ n, hu₀_mem⟩
  let v₁ : H₀ := ((Real.sqrt (3 / 8) : ℝ) : ℂ) • u₀
  let u : K := WithLp.toLp 2 (v₁, ((Real.sqrt (1 / 2) : ℝ) : ℂ))
  have hu0_inner : ⟪u₀, u₀⟫_ℂ = ((4 / 3 : ℝ) : ℂ) := by
    rw [lp.inner_eq_tsum]
    have hterm : (fun n : ℕ ↦ ⟪u₀ n, u₀ n⟫_ℂ) = fun n : ℕ ↦ (((1 / 4 : ℝ) ^ n : ℝ) : ℂ) :=
      funext fun n ↦ by
        rw [RCLike.inner_apply]
        change (1 / 2 : ℂ) ^ n * starRingEnd ℂ ((1 / 2 : ℂ) ^ n) = _
        rw [map_pow, show starRingEnd ℂ (1 / 2 : ℂ) = (1 / 2 : ℂ) by simp [Complex.conj_ofNat],
          ← mul_pow, show (1 / 2 : ℂ) * (1 / 2 : ℂ) = ((1 / 4 : ℝ) : ℂ) by norm_num,
          Complex.ofReal_pow]
    rw [hterm]
    have hs := Complex.ofRealCLM.hasSum
      (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1))
    simp only [Complex.ofRealCLM_apply] at hs
    rw [hs.tsum_eq]
    norm_num
  have hv1_inner : ⟪v₁, v₁⟫_ℂ = ((1 / 2 : ℝ) : ℂ) := by
    simp only [v₁, inner_smul_left, inner_smul_right, Complex.conj_ofReal, hu0_inner,
      ← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3 / 8)]
    norm_num
  have hv1_norm_sq : ‖v₁‖ ^ 2 = 1 / 2 := by
    rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), hv1_inner, RCLike.re_to_complex,
      Complex.ofReal_re]
  have hu_inner : ⟪u, u⟫_ℂ = 1 := by
    rw [WithLp.prod_inner_apply]
    change ⟪v₁, v₁⟫_ℂ + ⟪((Real.sqrt (1 / 2) : ℝ) : ℂ), ((Real.sqrt (1 / 2) : ℝ) : ℂ)⟫_ℂ = 1
    rw [hv1_inner, RCLike.inner_apply, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num
  have hu_norm : ‖u‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg u) zero_le_one, one_pow,
      InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), hu_inner, RCLike.re_to_complex,
      Complex.one_re]
  let P : K →L[ℂ] K := rankOneProj u hu_norm
  have hP := isStarProjection_rankOneProj u hu_norm
  let C : K →L[ℂ] K := ((1 / 2 : ℝ) : ℂ) • P
  have hC0 : 0 ≤ C := by
    rw [ContinuousLinearMap.nonneg_iff_isPositive]
    have hp := ContinuousLinearMap.nonneg_iff_isPositive.mp (isStarProjection_nonneg' hP)
    refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
    · simp only [C, ContinuousLinearMap.coe_coe, smul_apply, inner_smul_left,
        inner_smul_right, Complex.conj_ofReal]
      rw [← ContinuousLinearMap.coe_coe P, hp.1 x y]
    · rw [ContinuousLinearMap.reApplyInnerSelf_apply, smul_apply, inner_smul_left,
        Complex.conj_ofReal, RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      exact mul_nonneg (by norm_num) (hp.2 x)
  have hC1 : ‖C‖ ≤ 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
    nlinarith [isStarProjection_norm_le_one' hP]
  have hC_sqrt : C.posSqrt = ((Real.sqrt (1 / 2) : ℝ) : ℂ) • P :=
    posSqrt_half_rankOneProj u hu_norm
  have h1C_sqrt : (1 - C).posSqrt = (1 - P) + ((Real.sqrt (1 / 2) : ℝ) : ℂ) • P :=
    posSqrt_one_sub_half_rankOneProj u hu_norm
  have hadj_fin : ∀ (x : H₀) (hx : x ∈ finSuppL2Dom) (a : ℂ),
      (WithLp.toLp 2 (x, a), Q₀ ⟨x, finSupp_le_exp2L2Dom hx⟩) ∈ Q.graph.adjoint := by
    intro x hx a
    rw [Submodule.mem_adjoint_iff]
    intro p q hpq
    obtain ⟨ψ, rfl, rfl⟩ := (LinearPMap.mem_graph_iff Q).mp hpq
    have hQψ : Q ψ = WithLp.toLp 2 (Q₀ ψ, (0 : ℂ)) := rfl
    rw [hQψ, WithLp.prod_inner_apply]
    change ⟪Q₀ ψ, x⟫_ℂ + ⟪(0 : ℂ), a⟫_ℂ - ⟪(ψ : H₀), Q₀ ⟨x, finSupp_le_exp2L2Dom hx⟩⟫_ℂ = 0
    rw [inner_zero_left, add_zero, lp.inner_eq_tsum, lp.inner_eq_tsum]
    have hx' := hx
    obtain ⟨N, hN⟩ := hx'
    have hs1 : (∑' n : ℕ, ⟪(Q₀ ψ) n, x n⟫_ℂ) = ∑ n ∈ Finset.range N, ⟪(Q₀ ψ) n, x n⟫_ℂ :=
      tsum_eq_sum fun n hn ↦ by
        rw [Finset.mem_range, not_lt] at hn
        simp [hN n hn]
    have hs2 : (∑' n : ℕ, ⟪(ψ : H₀) n, (Q₀ ⟨x, finSupp_le_exp2L2Dom hx⟩) n⟫_ℂ) =
        ∑ n ∈ Finset.range N, ⟪(ψ : H₀) n, (Q₀ ⟨x, finSupp_le_exp2L2Dom hx⟩) n⟫_ℂ :=
      tsum_eq_sum fun n hn ↦ by
        rw [Finset.mem_range, not_lt] at hn
        change ⟪(ψ : H₀) n, ((2 ^ n : ℕ) : ℂ) * x n⟫_ℂ = 0
        simp [hN n hn]
    rw [hs1, hs2, sub_eq_zero]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [RCLike.inner_apply, RCLike.inner_apply]
    change x n * starRingEnd ℂ ((Q₀ ψ) n) =
      (((2 ^ n : ℕ) : ℂ) * x n) * starRingEnd ℂ ((ψ : H₀) n)
    have hQψ_n : (Q₀ ψ) n = ((2 ^ n : ℕ) : ℂ) * (ψ : H₀) n := rfl
    rw [hQψ_n, map_mul, Complex.conj_natCast]
    ring
  have hadj_mem_exp2 : ∀ {y : K} {z : H₀}, (y, z) ∈ Q.graph.adjoint → y.fst ∈ exp2L2Dom := by
    intro y z hyz
    have hcoeff : ∀ n : ℕ, z n = ((2 ^ n : ℕ) : ℂ) * y.fst n := fun n ↦ by
      let e_n : H₀ := lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (1 : ℂ)
      have he_n : e_n ∈ exp2L2Dom := finSupp_le_exp2L2Dom
        ⟨n + 1, fun k hk ↦ by simp [e_n, lp.single_apply, Pi.single_apply]; omega⟩
      have hsub := (Submodule.mem_adjoint_iff Q.graph (y, z)).mp hyz e_n (Q ⟨e_n, he_n⟩)
        ((LinearPMap.mem_graph_iff Q).mpr ⟨⟨e_n, he_n⟩, rfl, rfl⟩)
      have hQe : Q ⟨e_n, he_n⟩ = WithLp.toLp 2 (((2 ^ n : ℕ) : ℂ) • e_n, (0 : ℂ)) := by
        apply WithLp.ofLp_injective 2
        ext1
        · ext k
          change ((2 ^ k : ℕ) : ℂ) * e_n k = ((2 ^ n : ℕ) : ℂ) * e_n k
          by_cases hk : k = n <;> simp [e_n, lp.single_apply, hk]
        · rfl
      rw [hQe, WithLp.prod_inner_apply] at hsub
      simp only [inner_zero_left, add_zero, inner_smul_left,
        Complex.conj_natCast, sub_eq_zero] at hsub
      have hz_n : ⟪e_n, z⟫_ℂ = z n := by
        rw [lp.inner_eq_tsum, tsum_eq_single n (fun k hk ↦ by simp [e_n, lp.single_apply, hk])]
        simp [e_n, lp.single_apply]
      have hy_n : ⟪e_n, y.ofLp.1⟫_ℂ = y.fst n := by
        rw [lp.inner_eq_tsum, tsum_eq_single n (fun k hk ↦ by simp [e_n, lp.single_apply, hk])]
        simp [e_n, lp.single_apply]
      rw [hz_n, hy_n] at hsub
      exact hsub.symm
    have hmem : Memℓp (fun n : ℕ ↦ ((2 ^ n : ℕ) : ℂ) * y.fst n) 2 := by
      have hz_mem := lp.memℓp z
      convert hz_mem using 1
      ext n
      exact (hcoeff n).symm
    exact hmem
  have hKreg : SatisfiesKregQ Q C := by
    let R_inv : K →L[ℂ] K := (1 - P) + (2 : ℂ) • P
    have h1C_range : (LinearMap.range (1 - C).toLinearMap).topologicalClosure = ⊤ := by
      rw [eq_top_iff]
      intro y _
      refine Submodule.le_topologicalClosure _ ⟨R_inv y, ?_⟩
      have hid : P (P y) = P y := congrArg (· y) hP.isIdempotentElem
      change (1 - C) ((1 - P) y + (2 : ℂ) • P y) = y
      simp only [C, sub_apply, one_apply_eq_self, smul_apply, map_add, map_sub, map_smul, hid]
      module
    let S_inv : K →L[ℂ] K := (1 - P) + ((Real.sqrt 2 : ℝ) : ℂ) • P
    have hS_right : ∀ w : K, (1 - C).posSqrt (S_inv w) = w := fun w ↦ by
      have hid : P (P w) = P w := congrArg (· w) hP.isIdempotentElem
      have h1P_id : (1 - P) ((1 - P) w) = (1 - P) w := congrArg (· w) hP.one_sub.isIdempotentElem
      have hcross1 : (1 - P) (P w) = 0 := by simp [hid]
      have hcross2 : P ((1 - P) w) = 0 := by simp [map_sub, hid]
      have ha : (1 - P) (S_inv w) = (1 - P) w := by
        change (1 - P) ((1 - P) w + ((Real.sqrt 2 : ℝ) : ℂ) • P w) = _
        rw [map_add, map_smul, h1P_id, hcross1, smul_zero, add_zero]
      have hb : P (S_inv w) = ((Real.sqrt 2 : ℝ) : ℂ) • P w := by
        change P ((1 - P) w + ((Real.sqrt 2 : ℝ) : ℂ) • P w) = _
        rw [map_add, map_smul, hcross2, hid, zero_add]
      rw [h1C_sqrt]
      change (1 - P) (S_inv w) + ((Real.sqrt (1 / 2) : ℝ) : ℂ) • P (S_inv w) = w
      rw [ha, hb, smul_smul, ← Complex.ofReal_mul]
      have hmul : Real.sqrt (1 / 2) * Real.sqrt 2 = 1 := by
        rw [← Real.sqrt_mul (by norm_num), show (1 / 2 : ℝ) * 2 = 1 by norm_num, Real.sqrt_one]
      rw [hmul, Complex.ofReal_one, one_smul, sub_apply, one_apply_eq_self]
      module
    rw [satisfiesKregQ_def, h1C_range, top_inf_eq, eq_top_iff]
    intro y _
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff]
    intro ε hε
    let z := (1 - C).posSqrt y
    have hdense := dense_finSuppL2Dom
    have hball : ∃ x ∈ (finSuppL2Dom : Set H₀),
        dist z.fst x < (ε / 2) / (‖S_inv‖ + 1) :=
      Metric.mem_closure_iff.mp (hdense z.fst) ((ε / 2) / (‖S_inv‖ + 1)) (by positivity)
    obtain ⟨x, hx_mem, hx_dist⟩ := hball
    let w : K := WithLp.toLp 2 (x, z.snd)
    have hw_dom : w ∈ Q.graph.adjoint.relDom :=
      Submodule.mem_relDom.mpr ⟨_, hadj_fin x hx_mem z.snd⟩
    have hSw_dom : S_inv w ∈ Q.graph.adjoint.relDom.comap (1 - C).posSqrt.toLinearMap := by
      change (1 - C).posSqrt (S_inv w) ∈ Q.graph.adjoint.relDom
      rwa [hS_right w]
    refine ⟨S_inv w, hSw_dom, ?_⟩
    have heq_y : y = S_inv z := by
      have hid : P (P y) = P y := congrArg (· y) hP.isIdempotentElem
      have h1P_id : (1 - P) ((1 - P) y) = (1 - P) y := congrArg (· y) hP.one_sub.isIdempotentElem
      have hcross1 : (1 - P) (P y) = 0 := by simp [hid]
      have hcross2 : P ((1 - P) y) = 0 := by simp [map_sub, hid]
      have hz_eq : z = (1 - P) y + ((Real.sqrt (1 / 2) : ℝ) : ℂ) • P y := by
        dsimp only [z]
        rw [h1C_sqrt]
        rfl
      have ha : (1 - P) z = (1 - P) y := by
        rw [hz_eq, map_add, map_smul, h1P_id, hcross1, smul_zero, add_zero]
      have hb : P z = ((Real.sqrt (1 / 2) : ℝ) : ℂ) • P y := by
        rw [hz_eq, map_add, map_smul, hcross2, hid, zero_add]
      change y = (1 - P) z + ((Real.sqrt 2 : ℝ) : ℂ) • P z
      rw [ha, hb, smul_smul, ← Complex.ofReal_mul]
      have hmul : Real.sqrt 2 * Real.sqrt (1 / 2) = 1 := by
        rw [← Real.sqrt_mul (by norm_num), show (2 : ℝ) * (1 / 2) = 1 by norm_num, Real.sqrt_one]
      rw [hmul, Complex.ofReal_one, one_smul, sub_apply, one_apply_eq_self]
      module
    have hwz_norm : ‖w - z‖ = dist z.fst x := by
      rw [dist_comm, dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
        WithLp.prod_norm_sq_eq_of_L2]
      change ‖x - z.fst‖ ^ 2 + ‖z.snd - z.snd‖ ^ 2 = ‖x - z.fst‖ ^ 2
      simp
    calc dist y (S_inv w) = ‖S_inv z - S_inv w‖ := by rw [dist_eq_norm, ← heq_y]
      _ = ‖S_inv (z - w)‖ := by rw [← map_sub]
      _ ≤ ‖S_inv‖ * ‖z - w‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖S_inv‖ * ‖w - z‖ := by rw [norm_sub_rev]
      _ = ‖S_inv‖ * dist z.fst x := by rw [hwz_norm]
      _ ≤ ‖S_inv‖ * ((ε / 2) / (‖S_inv‖ + 1)) :=
        mul_le_mul_of_nonneg_left hx_dist.le (norm_nonneg S_inv)
      _ ≤ (‖S_inv‖ + 1) * ((ε / 2) / (‖S_inv‖ + 1)) :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)
      _ = ε / 2 := mul_div_cancel₀ _ (by positivity)
      _ < ε := half_lt_self hε
  have hKsing : SatisfiesKsingQ0 Q C := by
    rw [satisfiesKsingQ0_def]
    rintro y ⟨⟨z, hz⟩, hy_dom⟩
    obtain ⟨w, hw⟩ := Submodule.mem_relDom.mp hy_dom
    have hy_fst : y.fst ∈ exp2L2Dom := hadj_mem_exp2 hw
    have hz' : C.posSqrt z = y := hz
    rw [hC_sqrt, smul_apply, rankOneProj_apply, smul_smul] at hz'
    let c₀ : ℂ := ((Real.sqrt (1 / 2) : ℝ) : ℂ) * ⟪u, z⟫_ℂ
    have hy_eq : y = c₀ • u := hz'.symm
    have hc0 : c₀ = 0 := by
      by_contra hne0
      have hv1_eq : v₁ = c₀⁻¹ • y.fst := by
        have hfst : y.fst = c₀ • v₁ := congrArg (fun p : K ↦ p.fst) hy_eq
        rw [hfst, smul_smul, inv_mul_cancel₀ hne0, one_smul]
      have hv1_exp : v₁ ∈ exp2L2Dom := by
        rw [hv1_eq]
        exact exp2L2Dom.smul_mem c₀⁻¹ hy_fst
      have hmem := (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)).mp hv1_exp
      rw [ENNReal.toReal_ofNat] at hmem
      have hterm : (fun n : ℕ ↦ ‖((2 ^ n : ℕ) : ℂ) * v₁ n‖ ^ (2 : ℝ)) = fun _ ↦ (3 / 8 : ℝ) := by
        ext n
        have hvn : ((2 ^ n : ℕ) : ℂ) * v₁ n = ((Real.sqrt (3 / 8) : ℝ) : ℂ) := by
          change ((2 ^ n : ℕ) : ℂ) * (((Real.sqrt (3 / 8) : ℝ) : ℂ) * (1 / 2 : ℂ) ^ n) = _
          rw [mul_left_comm, Nat.cast_pow, Nat.cast_ofNat, ← mul_pow,
            show (2 : ℂ) * (1 / 2 : ℂ) = 1 by norm_num, one_pow, mul_one]
        rw [hvn, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.sqrt_nonneg _), Real.rpow_two,
          Real.sq_sqrt (by norm_num)]
      rw [hterm] at hmem
      have hlim := hmem.tendsto_atTop_zero
      exact (by norm_num : (3 / 8 : ℝ) ≠ 0) (tendsto_nhds_unique tendsto_const_nhds hlim)
    have hy0 : y = 0 := by rw [hy_eq, hc0, zero_smul]
    rw [hy0]
    exact (Q.graph.adjoint.relKer).zero_mem
  let t₁ : SesquilinearForm H₀ := formOfRep 0 ((1 - C).posSqrt.toLinearMap.compPMap Q)
  let t₂ : SesquilinearForm H₀ := formOfRep 0 (C.posSqrt.toLinearMap.compPMap Q)
  have hdec : IsLebesgueTypeDecomp t t₁ t₂ :=
    lebtypep_of_contraction hQ hC0 hC1 hKreg hKsing
  have ht1_lb : t₁.HasLowerBound 0 := (isRepresentingMap_formOfRep 0 _).hasLowerBound
  have hh₁ : (t₁.shiftSub 0).IsNonnegative := SesquilinearForm.IsNonnegative.shiftSub ht1_lb
  have hh₂ : t₂.IsNonnegative := ((isLebesgueTypeDecomp_def t t₁ t₂).mp hdec).2.2.2.2.2.1
  have hdom : (t₁.shiftSub 0).domain = t₂.domain :=
    (SesquilinearForm.shiftSub_domain t₁ 0).trans
      (((isLebesgueTypeDecomp_def t t₁ t₂).mp hdec).1.symm.trans
        ((isLebesgueTypeDecomp_def t t₁ t₂).mp hdec).2.1)
  have hφ_mem : Memℓp (fun n : ℕ ↦ ((Real.sqrt (3 / 8) : ℝ) : ℂ) * (1 / 4 : ℂ) ^ n) 2 := by
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal), ENNReal.toReal_ofNat]
    have hnorm : (fun n : ℕ ↦ ‖((Real.sqrt (3 / 8) : ℝ) : ℂ) * (1 / 4 : ℂ) ^ n‖ ^ (2 : ℝ)) =
        fun n ↦ (3 / 8 : ℝ) * (1 / 16 : ℝ) ^ n := by
      ext n
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
        norm_pow, Real.rpow_two, mul_pow, Real.sq_sqrt (by norm_num),
        show ‖(1 / 4 : ℂ)‖ = 1 / 4 by norm_num, ← pow_mul, mul_comm n 2, pow_mul]
      norm_num
    rw [hnorm]
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  let φ_vec : H₀ := ⟨fun n ↦ ((Real.sqrt (3 / 8) : ℝ) : ℂ) * (1 / 4 : ℂ) ^ n, hφ_mem⟩
  have hφ_dom : φ_vec ∈ Q.domain := by
    change Memℓp (fun n : ℕ ↦ ((2 ^ n : ℕ) : ℂ) * φ_vec n) 2
    have heq : (fun n : ℕ ↦ ((2 ^ n : ℕ) : ℂ) * φ_vec n) = fun n ↦ v₁ n := funext fun n ↦ by
      change ((2 ^ n : ℕ) : ℂ) * (((Real.sqrt (3 / 8) : ℝ) : ℂ) * (1 / 4 : ℂ) ^ n) =
        ((Real.sqrt (3 / 8) : ℝ) : ℂ) * (1 / 2 : ℂ) ^ n
      rw [mul_left_comm, Nat.cast_pow, Nat.cast_ofNat, ← mul_pow,
        show (2 : ℂ) * (1 / 4 : ℂ) = 1 / 2 by norm_num]
    rw [heq]
    exact lp.memℓp v₁
  have hQφ : Q ⟨φ_vec, hφ_dom⟩ = WithLp.toLp 2 (v₁, (0 : ℂ)) := by
    apply WithLp.ofLp_injective 2
    ext1
    · ext n
      change ((2 ^ n : ℕ) : ℂ) * φ_vec n = v₁ n
      change ((2 ^ n : ℕ) : ℂ) * (((Real.sqrt (3 / 8) : ℝ) : ℂ) * (1 / 4 : ℂ) ^ n) =
        ((Real.sqrt (3 / 8) : ℝ) : ℂ) * (1 / 2 : ℂ) ^ n
      rw [mul_left_comm, Nat.cast_pow, Nat.cast_ofNat, ← mul_pow,
        show (2 : ℂ) * (1 / 4 : ℂ) = 1 / 2 by norm_num]
    · rfl
  have hdom_par : (formParallelSum (t₁.shiftSub 0) t₂ hh₁ hh₂ hdom).domain = Q.domain := by
    rw [formParallelSum_domain, SesquilinearForm.shiftSub_domain]
    exact ((isLebesgueTypeDecomp_def t t₁ t₂).mp hdec).1.symm.trans hQ.domain_eq.symm
  let φ_par : (formParallelSum (t₁.shiftSub 0) t₂ hh₁ hh₂ hdom).domain :=
    ⟨φ_vec, hdom_par.symm.le hφ_dom⟩
  have hrhs : (⟪opParallelSum (1 - C) C (one_sub_nonneg_of_opNorm_le_one hC0 hC1) hC0
      (Q ⟨φ_vec, hφ_dom⟩), Q ⟨φ_vec, hφ_dom⟩⟫_ℂ).re = 1 / 16 := by
    rw [opParallelSum_one_sub_self hC0 hC1, ContinuousLinearMap.comp_apply, hQφ]
    have hPφ : P (WithLp.toLp 2 (v₁, (0 : ℂ))) = ((1 / 2 : ℝ) : ℂ) • u := by
      rw [show P = rankOneProj u hu_norm from rfl, rankOneProj_apply, WithLp.prod_inner_apply]
      change (⟪v₁, v₁⟫_ℂ + ⟪((Real.sqrt (1 / 2) : ℝ) : ℂ), (0 : ℂ)⟫_ℂ) • u = _
      rw [inner_zero_right, add_zero, hv1_inner]
    have hCφ : C (WithLp.toLp 2 (v₁, (0 : ℂ))) = ((1 / 4 : ℝ) : ℂ) • u := by
      change ((1 / 2 : ℝ) : ℂ) • P (WithLp.toLp 2 (v₁, (0 : ℂ))) = _
      rw [hPφ, smul_smul]
      norm_num
    have h1Cφ : (1 - C) (((1 / 4 : ℝ) : ℂ) • u) = ((1 / 8 : ℝ) : ℂ) • u := by
      have hPu : P u = u := by
        rw [show P = rankOneProj u hu_norm from rfl, rankOneProj_apply, hu_inner, one_smul]
      rw [map_smul, sub_apply, one_apply_eq_self, show C u = ((1 / 2 : ℝ) : ℂ) • P u from rfl, hPu]
      module
    rw [hCφ, h1Cφ, inner_smul_left, Complex.conj_ofReal, WithLp.prod_inner_apply]
    change (((1 / 8 : ℝ) : ℂ) * (⟪v₁, v₁⟫_ℂ + ⟪((Real.sqrt (1 / 2) : ℝ) : ℂ), (0 : ℂ)⟫_ℂ)).re =
      1 / 16
    rw [inner_zero_right, add_zero, hv1_inner, ← Complex.ofReal_mul, Complex.ofReal_re]
    norm_num
  have hdiag_lhs : 3 / 32 ≤
      ((formParallelSum (t₁.shiftSub 0) t₂ hh₁ hh₂ hdom).diag φ_par).re := by
    have hφ1 : (φ_par : H₀) ∈ (t₁.shiftSub 0).domain :=
      (formParallelSum_domain (t₁.shiftSub 0) t₂ hh₁ hh₂ hdom).le φ_par.2
    have hpar := formParallelSum_diag_re (t₁.shiftSub 0) t₂ hh₁ hh₂ hdom ⟨φ_vec, hφ1⟩
    have hsub : (⟨φ_vec, (formParallelSum_domain (t₁.shiftSub 0) t₂ hh₁ hh₂ hdom).symm.le
        hφ1⟩ : (formParallelSum (t₁.shiftSub 0) t₂ hh₁ hh₂ hdom).domain) = φ_par :=
      Subtype.ext rfl
    rw [hsub] at hpar
    rw [hpar]
    refine le_csInf ⟨_, ⟨0, rfl⟩⟩ ?_
    rintro r ⟨ψ, rfl⟩
    have hψQ : (ψ : H₀) ∈ Q.domain :=
      ((SesquilinearForm.shiftSub_domain t₁ 0).trans
        (((isLebesgueTypeDecomp_def t t₁ t₂).mp hdec).1.symm.trans hQ.domain_eq.symm)).le ψ.2
    let ψQ : Q.domain := ⟨ψ.1, hψQ⟩
    let φQ : Q.domain := ⟨φ_vec, hφ_dom⟩
    let g : H₀ := Q₀ ψQ
    have hQψ : Q ψQ = WithLp.toLp 2 (g, (0 : ℂ)) := rfl
    have hQsum : Q (ψQ + φQ) = WithLp.toLp 2 (g + v₁, (0 : ℂ)) := by
      rw [Q.map_add, hQψ, hQφ]
      apply WithLp.ofLp_injective 2
      ext1
      · rfl
      · change (0 : ℂ) + 0 = 0
        simp
    have hd1 : ((t₁.shiftSub 0).diag (ψ + ⟨φ_vec, hφ1⟩)).re =
        ‖(1 - C).posSqrt (Q (ψQ + φQ))‖ ^ 2 := by
      have hmem1 : ((ψ : H₀) + φ_vec) ∈
          ((1 - C).posSqrt.toLinearMap.compPMap Q).domain := (ψQ + φQ).2
      have hdiag1 := formOfRep_diag 0 ((1 - C).posSqrt.toLinearMap.compPMap Q)
        ⟨(ψ : H₀) + φ_vec, hmem1⟩
      have heq_diag : (t₁.shiftSub 0).diag (ψ + ⟨φ_vec, hφ1⟩) =
          (formOfRep 0 ((1 - C).posSqrt.toLinearMap.compPMap Q)).diag
            ⟨(ψ : H₀) + φ_vec, hmem1⟩ := by
        rw [SesquilinearForm.shiftSub_diag, zero_mul, Complex.ofReal_zero, sub_zero]
        rfl
      rw [heq_diag, hdiag1, Complex.ofReal_re, zero_mul, zero_add]
      rfl
    have hd2 : (t₂.diag ⟨ψ.1, hdom.le ψ.2⟩).re = ‖C.posSqrt (Q ψQ)‖ ^ 2 := by
      have hdiag2 := formOfRep_diag 0 (C.posSqrt.toLinearMap.compPMap Q) ψQ
      have heq_diag : t₂.diag ⟨ψ.1, hdom.le ψ.2⟩ =
          (formOfRep 0 (C.posSqrt.toLinearMap.compPMap Q)).diag ψQ := rfl
      rw [heq_diag, hdiag2, Complex.ofReal_re, zero_mul, zero_add]
      rfl
    have hnorm1 : ∀ x : H₀,
        ‖(1 - C).posSqrt (WithLp.toLp 2 (x, (0 : ℂ)))‖ ^ 2 =
          ‖x‖ ^ 2 - (1 / 2 : ℝ) * ‖⟪v₁, x⟫_ℂ‖ ^ 2 := fun x ↦ by
      let z : K := WithLp.toLp 2 (x, (0 : ℂ))
      have hz_norm : ‖z‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]
        simp [z]
      have hPz_norm : ‖P z‖ ^ 2 = ‖⟪v₁, x⟫_ℂ‖ ^ 2 := by
        rw [show P = rankOneProj u hu_norm from rfl, rankOneProj_apply, norm_smul, hu_norm,
          mul_one, WithLp.prod_inner_apply]
        change ‖⟪v₁, x⟫_ℂ + ⟪((Real.sqrt (1 / 2) : ℝ) : ℂ), (0 : ℂ)⟫_ℂ‖ ^ 2 = _
        rw [inner_zero_right, add_zero]
      have horth : ⟪(1 - P) z, P z⟫_ℂ = 0 := by
        have hP_sa : P.adjoint = P := hP.isSelfAdjoint
        have hid : P (P z) = P z := congrArg (· z) hP.isIdempotentElem
        rw [sub_apply, one_apply_eq_self, inner_sub_left,
          ← ContinuousLinearMap.adjoint_inner_right P, hP_sa, hid, sub_self]
      have horth_sc : ⟪(1 - P) z, ((Real.sqrt (1 / 2) : ℝ) : ℂ) • P z⟫_ℂ = 0 := by
        rw [inner_smul_right, horth, mul_zero]
      rw [h1C_sqrt]
      change ‖(1 - P) z + ((Real.sqrt (1 / 2) : ℝ) : ℂ) • P z‖ ^ 2 = _
      have hsq1 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero ((1 - P) z)
        (((Real.sqrt (1 / 2) : ℝ) : ℂ) • P z) horth_sc
      simp only [← sq] at hsq1
      rw [hsq1, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (by norm_num)]
      have hsplit : ‖z‖ ^ 2 = ‖(1 - P) z‖ ^ 2 + ‖P z‖ ^ 2 := by
        have hz_eq : z = (1 - P) z + P z := by
          simp
        have hsq2 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero ((1 - P) z) (P z) horth
        simp only [← sq] at hsq2
        calc ‖z‖ ^ 2 = ‖(1 - P) z + P z‖ ^ 2 := by rw [← hz_eq]
          _ = ‖(1 - P) z‖ ^ 2 + ‖P z‖ ^ 2 := hsq2
      linarith [hz_norm, hPz_norm]
    have hnorm2 : ∀ x : H₀,
        ‖C.posSqrt (WithLp.toLp 2 (x, (0 : ℂ)))‖ ^ 2 = (1 / 2 : ℝ) * ‖⟪v₁, x⟫_ℂ‖ ^ 2 := fun x ↦ by
      rw [hC_sqrt, smul_apply, show P = rankOneProj u hu_norm from rfl,
        rankOneProj_apply, norm_smul, norm_smul, hu_norm, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt (by norm_num), WithLp.prod_inner_apply]
      change (1 / 2 : ℝ) * ‖⟪v₁, x⟫_ℂ + ⟪((Real.sqrt (1 / 2) : ℝ) : ℂ), (0 : ℂ)⟫_ℂ‖ ^ 2 = _
      rw [inner_zero_right, add_zero]
    rw [hd1, hd2, hQsum, hQψ, hnorm1 (g + v₁), hnorm2 g]
    let α : ℂ := (2 : ℂ) * ⟪v₁, g⟫_ℂ
    let w : H₀ := g - α • v₁
    have hw_orth : ⟪w, v₁⟫_ℂ = 0 := by
      dsimp only [w, α]
      rw [inner_sub_left, inner_smul_left, starRingEnd_apply, RCLike.star_def,
        map_mul, map_ofNat, inner_conj_symm, hv1_inner]
      push_cast
      ring
    have hw_orth' : ⟪w, (α + 1) • v₁⟫_ℂ = 0 := by
      rw [inner_smul_right, hw_orth, mul_zero]
    have hgv : ‖g + v₁‖ ^ 2 = ‖w‖ ^ 2 + (1 / 2 : ℝ) * ‖α + 1‖ ^ 2 := by
      have hdecomp : g + v₁ = w + (α + 1) • v₁ := by
        dsimp only [w]
        module
      have hsq3 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero w ((α + 1) • v₁) hw_orth'
      simp only [← sq] at hsq3
      rw [hdecomp, hsq3, norm_smul, mul_pow, hv1_norm_sq]
      ring
    have hinner_g : ⟪v₁, g⟫_ℂ = (1 / 2 : ℂ) * α := by
      dsimp only [α]
      ring
    have hinner_gv : ⟪v₁, g + v₁⟫_ℂ = (1 / 2 : ℂ) * (α + 1) := by
      rw [inner_add_right, hv1_inner, hinner_g]
      push_cast
      ring
    have hnorm_in1 : ‖⟪v₁, g + v₁⟫_ℂ‖ ^ 2 = (1 / 4 : ℝ) * ‖α + 1‖ ^ 2 := by
      rw [hinner_gv, norm_mul, mul_pow, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
      norm_num
    have hnorm_in2 : ‖⟪v₁, g⟫_ℂ‖ ^ 2 = (1 / 4 : ℝ) * ‖α‖ ^ 2 := by
      rw [hinner_g, norm_mul, mul_pow, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
      norm_num
    rw [hgv, hnorm_in1, hnorm_in2]
    have hquad : (3 / 8 : ℝ) * ‖α + 1‖ ^ 2 + (1 / 8 : ℝ) * ‖α‖ ^ 2 =
        (1 / 2 : ℝ) * ‖α + (3 / 4 : ℂ)‖ ^ 2 + 3 / 32 := by
      have hre_sq : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z ↦ by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        ring
      rw [hre_sq (α + 1), hre_sq α, hre_sq (α + (3 / 4 : ℂ))]
      simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, add_zero]
      have hre34 : ((3 / 4 : ℂ)).re = 3 / 4 := by norm_num
      have him34 : ((3 / 4 : ℂ)).im = 0 := by norm_num
      rw [hre34, him34, add_zero]
      ring
    have hw0 : 0 ≤ ‖w‖ ^ 2 := sq_nonneg _
    have ha0 : 0 ≤ ‖α + (3 / 4 : ℂ)‖ ^ 2 := sq_nonneg _
    linarith only [hw0, ha0, hquad]
  refine ⟨t, t₁, t₂, 0, K, inferInstance, inferInstance, inferInstance, Q, C, hQ.isSemibounded, hlb,
    hQ, hC0, hC1, hKreg, hKsing, rfl, rfl, hdec, ht1_lb, hh₁, hh₂, hdom, φ_par,
    ⟨φ_vec, hφ_dom⟩, rfl, ?_⟩
  intro heq
  have hre : ((formParallelSum (t₁.shiftSub 0) t₂ hh₁ hh₂ hdom).diag φ_par).re =
      (⟪opParallelSum (1 - C) C (one_sub_nonneg_of_opNorm_le_one hC0 hC1) hC0
        (Q ⟨φ_vec, hφ_dom⟩), Q ⟨φ_vec, hφ_dom⟩⟫_ℂ).re := by
    rw [SesquilinearForm.diag_def]
    exact congrArg Complex.re heq
  linarith only [hre, hrhs, hdiag_lhs]

end KwakCounterexample

end Papers.arxiv_2401_00584
