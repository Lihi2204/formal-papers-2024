/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Van Tuyen, Liguo Jiao, Vu Hong Quan,
   Duong Thi Viet An, "Approximate optimality conditions and sensitivity analysis in nearly
   convex optimization", arXiv:2410.04710v1, https://arxiv.org/abs/2410.04710. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_04710.Basic
public import Papers.arxiv_2410_04710.RelativeInterior
public import Papers.arxiv_2410_04710.SumAndValue
public import Papers.arxiv_2410_04710.Conjugate

/-!
# $\varepsilon$-Subdifferential and $\varepsilon$-Coderivative Calculus Rules (Section 2)

This module formalizes the remaining main results of Section 2 of
Tuyen, Jiao, Quan, and An (`arXiv:2410.04710v1`):
- `epsSubdifferential_nonempty`: nonemptiness of $\partial_\varepsilon \varphi(\bar x)$ at points
  $\bar x \in \mathrm{ri}(\mathrm{dom} \varphi)$ for $\varepsilon \ge 0$
  (Proposition 2.2);
- `epsSubdifferential_add_eq`: the $\varepsilon$-subdifferential sum rule for nearly convex
  functions under $\mathrm{ri}(\mathrm{dom} \varphi_1) \cap
  \mathrm{ri}(\mathrm{dom} \varphi_2) \ne \emptyset$ (Theorem 2.1);
- `subdifferential_add_eq_of_nearlyConvex`: the exact Moreau–Rockafellar sum rule at
  $\varepsilon = 0$ (Corollary 2.1);
- `epsNormalSet_inter_eq` and `epsNormalSet_iInter_fin_eq`: binary and finite intersection
  rules for $\varepsilon$-normal sets (Corollary 2.2);
- `epsCoderivative_add_eq`: the $\varepsilon$-coderivative sum rule for nearly convex
  set-valued mappings (Corollary 2.3);
- `epsCoderivative_iInter_fin_eq`: the $\varepsilon$-coderivative intersection rule for
  nearly convex set-valued mappings (Theorem 2.2).
-/

open Filter Set Topology
open scoped BigOperators InnerProductSpace Pointwise

namespace Papers.arxiv_2410_04710

public section

section Nonemptiness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Proposition 2.2 (nonemptiness)**: If $\varphi : E \to \overline{\mathbb{R}}$ is a proper
nearly convex function and $\varepsilon \ge 0$, then $\partial_\varepsilon \varphi(\bar x)$ is
nonempty for every $\bar x \in \mathrm{ri}(\mathrm{dom} \varphi)$. -/
theorem epsSubdifferential_nonempty {φ : E → EReal}
    (hbot : ∀ x, φ x ≠ ⊥) (hφ : IsNearlyConvexFn φ)
    {x₀ : E} (hx₀ : x₀ ∈ intrinsicInterior ℝ (effDom φ))
    {ε : ℝ} (hε : 0 ≤ ε) :
    (epsSubdifferential φ ε x₀).Nonempty := by
  have hfx₀ : φ x₀ ≠ ⊤ := mem_effDom_iff.1 (intrinsicInterior_subset hx₀)
  set r₀ := (φ x₀).toReal
  have hr₀ : (r₀ : EReal) = φ x₀ := EReal.coe_toReal hfx₀ (hbot x₀)
  let Ω : Set (WithLp 2 (E × ℝ)) := WithLp.toLp 2 '' epigraph φ
  have hΩ_nc : IsNearlyConvex Ω :=
    (isNearlyConvexFn_iff.1 hφ).continuousLinear_image
      (WithLp.linearEquiv 2 ℝ (E × ℝ)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hΩ_ne : Ω.Nonempty :=
    ⟨WithLp.toLp 2 (x₀, r₀), (x₀, r₀), mem_epigraph_iff.2 (le_of_eq hr₀.symm), rfl⟩
  have hp₀_not_ri : WithLp.toLp 2 (x₀, r₀ - ε) ∉ intrinsicInterior ℝ Ω := by
    intro hmem
    have hri_img : intrinsicInterior ℝ Ω =
        WithLp.toLp 2 '' intrinsicInterior ℝ (epigraph φ) := by
      simpa using (isNearlyConvexFn_iff.1 hφ).intrinsicInterior_linear_image
        (WithLp.linearEquiv 2 ℝ (E × ℝ)).symm.toContinuousLinearEquiv.toContinuousLinearMap
    rw [hri_img] at hmem
    obtain ⟨⟨x', r'⟩, hr', heq⟩ := hmem
    have hx' : x' = x₀ := congrArg (fun q : WithLp 2 (E × ℝ) ↦ (WithLp.ofLp q).1) heq
    have hr'_eq : r' = r₀ - ε := congrArg (fun q : WithLp 2 (E × ℝ) ↦ (WithLp.ofLp q).2) heq
    subst hx' hr'_eq
    have hlt := ((hφ.mem_intrinsicInterior_epigraph_iff hbot).1 hr').2
    rw [← hr₀, EReal.coe_lt_coe_iff] at hlt
    linarith
  obtain ⟨w, z₀, hz₀Ω, hsep_le, hsep_lt⟩ := hΩ_nc.exists_proper_sep_point hΩ_ne hp₀_not_ri
  set v : E := (WithLp.ofLp w).1
  set β : ℝ := (WithLp.ofLp w).2
  have hw_inner (p : E × ℝ) : inner ℝ w (WithLp.toLp 2 p) = inner ℝ v p.1 + β * p.2 := by
    rw [WithLp.prod_inner_apply]
    simp [v, β, mul_comm]
  have hle_epi : ∀ {x : E} {r : ℝ}, φ x ≤ (r : EReal) →
      inner ℝ v x₀ + β * (r₀ - ε) ≤ inner ℝ v x + β * r := by
    intro x r hxr
    have h := hsep_le (WithLp.toLp 2 (x, r)) ⟨(x, r), mem_epigraph_iff.2 hxr, rfl⟩
    rwa [hw_inner, hw_inner] at h
  obtain ⟨⟨x₁, lam₁⟩, hlam₁, rfl⟩ := hz₀Ω
  have hlt_epi : inner ℝ v x₀ + β * (r₀ - ε) < inner ℝ v x₁ + β * lam₁ := by
    have h := hsep_lt
    rwa [hw_inner, hw_inner] at h
  have hβ_nonneg : 0 ≤ β := by
    have h1 := hle_epi (x := x₀) (r := r₀ + 1)
      ((le_of_eq hr₀.symm).trans (EReal.coe_le_coe_iff.2 (by linarith)))
    nlinarith
  have hβ_pos : 0 < β := by
    refine lt_of_le_of_ne hβ_nonneg ?_
    intro hβ0
    rw [← hβ0] at hle_epi hlt_epi
    simp only [zero_mul, add_zero] at hle_epi hlt_epi
    have hx₁_dom : x₁ ∈ effDom φ := by
      rw [mem_effDom_iff]
      exact ne_top_of_le_ne_top (EReal.coe_ne_top lam₁) (mem_epigraph_iff.1 hlam₁)
    obtain ⟨C, hC, hCD, hDC⟩ := isNearlyConvex_iff.1 (hφ.isNearlyConvex_effDom)
    have hx₀C : x₀ ∈ intrinsicInterior ℝ C := by
      rwa [IsNearlyConvex.intrinsicInterior_eq_core hC hCD hDC] at hx₀
    have hv : x₁ - x₀ ∈ (affineSpan ℝ C).direction := by
      rw [← affineSpan_closure_eq C, direction_affineSpan]
      exact vsub_mem_vectorSpan ℝ (hDC hx₁_dom) (subset_closure (intrinsicInterior_subset hx₀C))
    have hev := TauCeti.eventually_add_smul_mem_of_mem_intrinsicInterior hx₀C hv
    obtain ⟨t, ht_mem, ht_neg⟩ :=
      (((hev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Iio (0 : ℝ)))).exists)
    replace ht_neg : t < 0 := mem_Iio.1 ht_neg
    have hy_dom : x₀ + t • (x₁ - x₀) ∈ effDom φ := hCD ht_mem
    have hy_top : φ (x₀ + t • (x₁ - x₀)) ≠ ⊤ := mem_effDom_iff.1 hy_dom
    have hy_le := hle_epi (x := x₀ + t • (x₁ - x₀)) (r := (φ (x₀ + t • (x₁ - x₀))).toReal)
      (EReal.le_coe_toReal hy_top)
    rw [inner_add_right, inner_smul_right, inner_sub_right] at hy_le
    nlinarith
  refine ⟨(-β⁻¹) • v, mem_epsSubdifferential_iff.2 ⟨hbot x₀, hfx₀, fun x ↦ ?_⟩⟩
  cases hφx : φ x with
  | bot => exact absurd hφx (hbot x)
  | top => exact le_top
  | coe r =>
    have hr_le := hle_epi (x := x) (r := r) (le_of_eq hφx)
    rw [← hr₀, ← EReal.coe_add, EReal.coe_le_coe_iff,
      inner_smul_left, RCLike.conj_to_real]
    have hmul : β * (r₀ + (-β⁻¹ * inner ℝ v (x - x₀) - ε)) ≤ β * r := by
      rw [inner_sub_right]
      have hcancel : β * (-β⁻¹ * (inner ℝ v x - inner ℝ v x₀) - ε) =
          -(inner ℝ v x - inner ℝ v x₀) - β * ε := by
        rw [mul_sub, ← mul_assoc, mul_neg, mul_inv_cancel₀ hβ_pos.ne']
        ring
      linarith
    exact le_of_mul_le_mul_left hmul hβ_pos

end Nonemptiness

section SumAndNormalRules

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- Fenchel conjugate characterization of membership in `epsSubdifferential φ δ x₀` when
`φ` is proper and finite at `x₀`. -/
private lemma mem_epsSubdifferential_iff_fenchelConjugate {φ : E → EReal}
    (hbot : ∀ x, φ x ≠ ⊥) {x₀ : E} (hfx₀ : φ x₀ ≠ ⊤) (δ : ℝ) (ζ : E) :
    ζ ∈ epsSubdifferential φ δ x₀ ↔
      TauCeti.fenchelConjugate (innerₗ E) φ ζ ≠ ⊤ ∧
        (TauCeti.fenchelConjugate (innerₗ E) φ ζ).toReal + (φ x₀).toReal -
          (innerₗ E x₀ ζ : ℝ) ≤ δ := by
  set a₀ := (φ x₀).toReal
  have ha₀ : (a₀ : EReal) = φ x₀ := EReal.coe_toReal hfx₀ (hbot x₀)
  have hconj_bot : TauCeti.fenchelConjugate (innerₗ E) φ ζ ≠ ⊥ :=
    TauCeti.fenchelConjugate_ne_bot (innerₗ E) hfx₀ ζ
  constructor
  · intro hζ
    have hsub := (mem_epsSubdifferential_iff.1 hζ).2.2
    have hconj_le : TauCeti.fenchelConjugate (innerₗ E) φ ζ ≤
        (((innerₗ E x₀ ζ : ℝ) - a₀ + δ : ℝ) : EReal) := by
      refine TauCeti.fenchelConjugate_le (innerₗ E) fun x ↦ ?_
      cases hφx : φ x with
      | bot => exact absurd hφx (hbot x)
      | top =>
        rw [EReal.sub_top]
        exact bot_le
      | coe r =>
        have hx := hsub x
        rw [hφx, ← ha₀, ← EReal.coe_add, EReal.coe_le_coe_iff] at hx
        rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
        have hinner : (innerₗ E x ζ : ℝ) - (innerₗ E x₀ ζ : ℝ) = inner ℝ ζ (x - x₀) := by
          rw [innerₗ_apply_apply, innerₗ_apply_apply, ← inner_sub_left, real_inner_comm]
        linarith
    have hconj_top : TauCeti.fenchelConjugate (innerₗ E) φ ζ ≠ ⊤ :=
      ne_top_of_le_ne_top (EReal.coe_ne_top _) hconj_le
    refine ⟨hconj_top, ?_⟩
    rw [← EReal.coe_toReal hconj_top hconj_bot, EReal.coe_le_coe_iff] at hconj_le
    linarith
  · rintro ⟨hconj_top, hreal⟩
    refine mem_epsSubdifferential_iff.2 ⟨hbot x₀, hfx₀, fun x ↦ ?_⟩
    cases hφx : φ x with
    | bot => exact absurd hφx (hbot x)
    | top => exact le_top
    | coe r =>
      have hsup := TauCeti.sub_le_fenchelConjugate (innerₗ E) φ x ζ
      rw [hφx, ← EReal.coe_sub, ← EReal.coe_toReal hconj_top hconj_bot,
        EReal.coe_le_coe_iff] at hsup
      rw [← ha₀, ← EReal.coe_add, EReal.coe_le_coe_iff]
      have hinner : (innerₗ E x ζ : ℝ) - (innerₗ E x₀ ζ : ℝ) = inner ℝ ζ (x - x₀) := by
        rw [innerₗ_apply_apply, innerₗ_apply_apply, ← inner_sub_left, real_inner_comm]
      linarith

/-- **Theorem 2.1**: Let $\varphi_1, \varphi_2 : E \to \overline{\mathbb{R}}$
be proper nearly convex functions and $\varepsilon \ge 0$. Under the qualification condition
$\mathrm{ri}(\mathrm{dom}\varphi_1) \cap
\mathrm{ri}(\mathrm{dom}\varphi_2) \ne \emptyset$, the sum $\varphi_1 + \varphi_2$
is nearly convex and
$$ \partial_\varepsilon(\varphi_1 + \varphi_2)(\bar x) =
  \bigcup_{\substack{\varepsilon_1 \ge 0,\, \varepsilon_2 \ge 0 \\
    \varepsilon_1 + \varepsilon_2 = \varepsilon}}
  [\partial_{\varepsilon_1}\varphi_1(\bar x) + \partial_{\varepsilon_2}\varphi_2(\bar x)] $$
for all $\bar x \in \mathrm{dom}\varphi_1 \cap \mathrm{dom}\varphi_2$. -/
theorem epsSubdifferential_add_eq {φ₁ φ₂ : E → EReal}
    (hbot₁ : ∀ x, φ₁ x ≠ ⊥) (hbot₂ : ∀ x, φ₂ x ≠ ⊥)
    (hφ₁ : IsNearlyConvexFn φ₁) (hφ₂ : IsNearlyConvexFn φ₂)
    (hri : (intrinsicInterior ℝ (effDom φ₁) ∩ intrinsicInterior ℝ (effDom φ₂)).Nonempty)
    (ε : ℝ) {x₀ : E} (hx₀ : x₀ ∈ effDom φ₁ ∩ effDom φ₂) :
    IsNearlyConvexFn (φ₁ + φ₂) ∧
      epsSubdifferential (φ₁ + φ₂) ε x₀ =
        ⋃ (ε₁ ≥ 0) (ε₂ ≥ 0) (_ : ε₁ + ε₂ = ε),
          (epsSubdifferential φ₁ ε₁ x₀ + epsSubdifferential φ₂ ε₂ x₀) := by
  refine ⟨hφ₁.add hbot₁ hbot₂ hφ₂ hri, ?_⟩
  have hfx₁ : φ₁ x₀ ≠ ⊤ := mem_effDom_iff.1 hx₀.1
  have hfx₂ : φ₂ x₀ ≠ ⊤ := mem_effDom_iff.1 hx₀.2
  have hsum_bot : ∀ x, (φ₁ + φ₂) x ≠ ⊥ := fun x ↦ by
    rw [Pi.add_apply, EReal.add_ne_bot_iff]
    exact ⟨hbot₁ x, hbot₂ x⟩
  have hsum_top : (φ₁ + φ₂) x₀ ≠ ⊤ := by
    rw [Pi.add_apply]
    exact EReal.add_ne_top hfx₁ hfx₂
  ext ξ
  simp only [mem_iUnion, exists_prop, Set.mem_add]
  constructor
  · intro hξ
    obtain ⟨hconj_top, hreal⟩ :=
      (mem_epsSubdifferential_iff_fenchelConjugate hsum_bot hsum_top ε ξ).1 hξ
    obtain ⟨ξ₁, ξ₂, hsum_ξ, hconj_eq⟩ :=
      exists_fenchelConjugate_add_eq hbot₁ hbot₂ hφ₁ hφ₂ hri hconj_top
    have hconj₁_bot : TauCeti.fenchelConjugate (innerₗ E) φ₁ ξ₁ ≠ ⊥ :=
      TauCeti.fenchelConjugate_ne_bot (innerₗ E) hfx₁ ξ₁
    have hconj₂_bot : TauCeti.fenchelConjugate (innerₗ E) φ₂ ξ₂ ≠ ⊥ :=
      TauCeti.fenchelConjugate_ne_bot (innerₗ E) hfx₂ ξ₂
    have hconj_top' : TauCeti.fenchelConjugate (innerₗ E) φ₁ ξ₁ +
        TauCeti.fenchelConjugate (innerₗ E) φ₂ ξ₂ ≠ ⊤ := hconj_eq ▸ hconj_top
    have hconj₁_top : TauCeti.fenchelConjugate (innerₗ E) φ₁ ξ₁ ≠ ⊤ := fun h ↦
      hconj_top' (by rw [h, EReal.top_add_of_ne_bot hconj₂_bot])
    have hconj₂_top : TauCeti.fenchelConjugate (innerₗ E) φ₂ ξ₂ ≠ ⊤ := fun h ↦
      hconj_top' (by rw [h, EReal.add_top_of_ne_bot hconj₁_bot])
    set ε₁ := (TauCeti.fenchelConjugate (innerₗ E) φ₁ ξ₁).toReal + (φ₁ x₀).toReal -
      (innerₗ E x₀ ξ₁ : ℝ)
    set ε₂ := (TauCeti.fenchelConjugate (innerₗ E) φ₂ ξ₂).toReal + (φ₂ x₀).toReal -
      (innerₗ E x₀ ξ₂ : ℝ)
    have hξ₁ : ξ₁ ∈ epsSubdifferential φ₁ ε₁ x₀ :=
      (mem_epsSubdifferential_iff_fenchelConjugate hbot₁ hfx₁ ε₁ ξ₁).2 ⟨hconj₁_top, le_rfl⟩
    have hξ₂ : ξ₂ ∈ epsSubdifferential φ₂ ε₂ x₀ :=
      (mem_epsSubdifferential_iff_fenchelConjugate hbot₂ hfx₂ ε₂ ξ₂).2 ⟨hconj₂_top, le_rfl⟩
    have hε₁_nonneg : 0 ≤ ε₁ := by
      have h0 := (mem_epsSubdifferential_iff.1 hξ₁).2.2 x₀
      rw [sub_self, inner_zero_right, zero_sub, ← EReal.coe_toReal hfx₁ (hbot₁ x₀),
        ← EReal.coe_add, EReal.coe_le_coe_iff] at h0
      linarith
    have hε₂_nonneg : 0 ≤ ε₂ := by
      have h0 := (mem_epsSubdifferential_iff.1 hξ₂).2.2 x₀
      rw [sub_self, inner_zero_right, zero_sub, ← EReal.coe_toReal hfx₂ (hbot₂ x₀),
        ← EReal.coe_add, EReal.coe_le_coe_iff] at h0
      linarith
    have hsum_toReal : (TauCeti.fenchelConjugate (innerₗ E) (φ₁ + φ₂) ξ).toReal =
        (TauCeti.fenchelConjugate (innerₗ E) φ₁ ξ₁).toReal +
          (TauCeti.fenchelConjugate (innerₗ E) φ₂ ξ₂).toReal := by
      conv_lhs =>
        rw [hconj_eq, ← EReal.coe_toReal hconj₁_top hconj₁_bot,
          ← EReal.coe_toReal hconj₂_top hconj₂_bot, ← EReal.coe_add]
      rw [EReal.toReal_coe]
    have hfx_toReal : ((φ₁ + φ₂) x₀).toReal = (φ₁ x₀).toReal + (φ₂ x₀).toReal := by
      conv_lhs =>
        rw [Pi.add_apply, ← EReal.coe_toReal hfx₁ (hbot₁ x₀),
          ← EReal.coe_toReal hfx₂ (hbot₂ x₀), ← EReal.coe_add]
      rw [EReal.toReal_coe]
    have hlin_toReal : (innerₗ E x₀ ξ : ℝ) = (innerₗ E x₀ ξ₁ : ℝ) + (innerₗ E x₀ ξ₂ : ℝ) := by
      rw [← hsum_ξ, map_add]
    have hε_sum_le : ε₁ + ε₂ ≤ ε := by linarith
    refine ⟨ε₁ + (ε - ε₁ - ε₂) / 2, by linarith, ε₂ + (ε - ε₁ - ε₂) / 2, by linarith, by ring, ξ₁,
      epsSubdifferential_mono (by linarith) x₀ hξ₁, ξ₂,
      epsSubdifferential_mono (by linarith) x₀ hξ₂, hsum_ξ⟩
  · rintro ⟨ε₁, -, ε₂, -, hε_eq, ξ₁, hξ₁, ξ₂, hξ₂, rfl⟩
    refine mem_epsSubdifferential_iff.2 ⟨hsum_bot x₀, hsum_top, fun x ↦ ?_⟩
    rcases eq_or_ne (φ₁ x) ⊤ with hxt₁ | hxt₁
    · simp [Pi.add_apply, hxt₁, EReal.top_add_of_ne_bot (hbot₂ x)]
    rcases eq_or_ne (φ₂ x) ⊤ with hxt₂ | hxt₂
    · simp [Pi.add_apply, hxt₂, EReal.add_top_of_ne_bot (hbot₁ x)]
    have h1 := (mem_epsSubdifferential_iff.1 hξ₁).2.2 x
    have h2 := (mem_epsSubdifferential_iff.1 hξ₂).2.2 x
    rw [← EReal.coe_toReal hfx₁ (hbot₁ x₀), ← EReal.coe_toReal hxt₁ (hbot₁ x),
      ← EReal.coe_add, EReal.coe_le_coe_iff] at h1
    rw [← EReal.coe_toReal hfx₂ (hbot₂ x₀), ← EReal.coe_toReal hxt₂ (hbot₂ x),
      ← EReal.coe_add, EReal.coe_le_coe_iff] at h2
    simp only [Pi.add_apply]
    rw [← EReal.coe_toReal hfx₁ (hbot₁ x₀), ← EReal.coe_toReal hfx₂ (hbot₂ x₀),
      ← EReal.coe_toReal hxt₁ (hbot₁ x), ← EReal.coe_toReal hxt₂ (hbot₂ x),
      ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
    rw [inner_add_left]
    linarith

/-- **Corollary 2.1 (eq. (8))**: Exact Moreau–Rockafellar subdifferential sum rule
for proper nearly convex functions under $\mathrm{ri}(\mathrm{dom}\varphi_1) \cap
\mathrm{ri}(\mathrm{dom}\varphi_2) \ne \emptyset$. -/
theorem subdifferential_add_eq_of_nearlyConvex {φ₁ φ₂ : E → EReal}
    (hbot₁ : ∀ x, φ₁ x ≠ ⊥) (hbot₂ : ∀ x, φ₂ x ≠ ⊥)
    (hφ₁ : IsNearlyConvexFn φ₁) (hφ₂ : IsNearlyConvexFn φ₂)
    (hri : (intrinsicInterior ℝ (effDom φ₁) ∩ intrinsicInterior ℝ (effDom φ₂)).Nonempty)
    {x₀ : E} (hx₀ : x₀ ∈ effDom φ₁ ∩ effDom φ₂) :
    TauCeti.subdifferential (innerₗ E) (φ₁ + φ₂) x₀ =
      TauCeti.subdifferential (innerₗ E) φ₁ x₀ +
        TauCeti.subdifferential (innerₗ E) φ₂ x₀ := by
  have hsum := (epsSubdifferential_add_eq hbot₁ hbot₂ hφ₁ hφ₂ hri 0 hx₀).2
  rw [epsSubdifferential_zero_eq_subdifferential] at hsum
  rw [hsum]
  ext ξ
  simp only [mem_iUnion, exists_prop, Set.mem_add]
  constructor
  · rintro ⟨ε₁, hε₁, ε₂, hε₂, hε_eq, ξ₁, hξ₁, ξ₂, hξ₂, rfl⟩
    have h1 : ε₁ = 0 := by linarith
    have h2 : ε₂ = 0 := by linarith
    subst h1 h2
    rw [epsSubdifferential_zero_eq_subdifferential] at hξ₁ hξ₂
    exact ⟨ξ₁, hξ₁, ξ₂, hξ₂, rfl⟩
  · rintro ⟨ξ₁, hξ₁, ξ₂, hξ₂, rfl⟩
    rw [← epsSubdifferential_zero_eq_subdifferential] at hξ₁ hξ₂
    exact ⟨0, le_rfl, 0, le_rfl, add_zero 0, ξ₁, hξ₁, ξ₂, hξ₂, rfl⟩

/-- **Corollary 2.2**: Binary intersection rule for $\varepsilon$-normal
sets of nearly convex sets under $\mathrm{ri}\Omega_1 \cap \mathrm{ri}\Omega_2 \ne
\emptyset$. -/
theorem epsNormalSet_inter_eq {Ω₁ Ω₂ : Set E}
    (h₁ : IsNearlyConvex Ω₁) (h₂ : IsNearlyConvex Ω₂)
    (hri : (intrinsicInterior ℝ Ω₁ ∩ intrinsicInterior ℝ Ω₂).Nonempty)
    (ε : ℝ) {x₀ : E} (hx₀ : x₀ ∈ Ω₁ ∩ Ω₂) :
    epsNormalSet (Ω₁ ∩ Ω₂) ε x₀ =
      ⋃ (ε₁ ≥ 0) (ε₂ ≥ 0) (_ : ε₁ + ε₂ = ε),
        (epsNormalSet Ω₁ ε₁ x₀ + epsNormalSet Ω₂ ε₂ x₀) := by
  have hind_add : TauCeti.erealIndicator (Ω₁ ∩ Ω₂) =
      TauCeti.erealIndicator Ω₁ + TauCeti.erealIndicator Ω₂ := by
    ext x
    by_cases hx₁ : x ∈ Ω₁ <;> by_cases hx₂ : x ∈ Ω₂ <;>
      simp [Pi.add_apply, hx₁, hx₂]
  have heff (Ω : Set E) : effDom (TauCeti.erealIndicator Ω) = Ω := by
    ext x
    simp [mem_effDom_iff, TauCeti.erealIndicator_eq_top_iff]
  have hri_ind :
      (intrinsicInterior ℝ (effDom (TauCeti.erealIndicator Ω₁)) ∩
        intrinsicInterior ℝ (effDom (TauCeti.erealIndicator Ω₂))).Nonempty := by
    rwa [heff, heff]
  have hx₀_ind : x₀ ∈ effDom (TauCeti.erealIndicator Ω₁) ∩ effDom (TauCeti.erealIndicator Ω₂) := by
    rwa [heff, heff]
  have hsub := (epsSubdifferential_add_eq
    (fun x ↦ TauCeti.erealIndicator_ne_bot Ω₁ x)
    (fun x ↦ TauCeti.erealIndicator_ne_bot Ω₂ x)
    ((isNearlyConvexFn_erealIndicator_iff Ω₁).2 h₁)
    ((isNearlyConvexFn_erealIndicator_iff Ω₂).2 h₂)
    hri_ind ε hx₀_ind).2
  rw [← hind_add, ← epsNormalSet_eq_epsSubdifferential_erealIndicator] at hsub
  simp only [← epsNormalSet_eq_epsSubdifferential_erealIndicator] at hsub
  exact hsub

/-- Finite $p$-fold intersection rule for $\varepsilon$-normal sets of nearly convex sets under
$\bigcap_{i} \mathrm{ri}\Omega_i \ne \emptyset$ (used in the proof of Theorem 2.2). -/
theorem epsNormalSet_iInter_fin_eq : ∀ {p : ℕ} {Ω : Fin (p + 1) → Set E},
    (∀ i, IsNearlyConvex (Ω i)) →
    (⋂ i, intrinsicInterior ℝ (Ω i)).Nonempty →
    ∀ {ε : ℝ}, 0 ≤ ε → ∀ {x₀ : E}, x₀ ∈ ⋂ i, Ω i →
    epsNormalSet (⋂ i, Ω i) ε x₀ =
      ⋃ (εs : Fin (p + 1) → ℝ) (_ : ∀ i, 0 ≤ εs i) (_ : ∑ i, εs i = ε),
        {u | ∃ us : Fin (p + 1) → E, (∀ i, us i ∈ epsNormalSet (Ω i) (εs i) x₀) ∧
          ∑ i, us i = u}
  | 0, Ω, _, _, ε, _, x₀, _ => by
    have h0 : (⋂ i : Fin 1, Ω i) = Ω 0 := by
      ext x
      simp [Fin.forall_fin_one]
    rw [h0]
    ext u
    simp only [mem_iUnion, exists_prop, mem_ofPred_eq]
    constructor
    · intro hu
      exact ⟨fun _ ↦ ε, fun _ ↦ ‹0 ≤ ε›, by simp, fun _ ↦ u,
        fun i ↦ by fin_cases i; exact hu, by simp⟩
    · rintro ⟨εs, _, hsum, us, hus, rfl⟩
      have hsum0 : εs 0 = ε := by simpa using hsum
      have hus0 := hus 0
      rw [hsum0] at hus0
      simpa using hus0
  | p + 1, Ω, hΩ, hri, ε, hε, x₀, hx₀ => by
    have hsplit : (⋂ i : Fin (p + 2), Ω i) = Ω 0 ∩ ⋂ j : Fin (p + 1), Ω j.succ := by
      ext x
      simp [Fin.forall_fin_succ]
    have hsplit_ri : (⋂ i : Fin (p + 2), intrinsicInterior ℝ (Ω i)) =
        intrinsicInterior ℝ (Ω 0) ∩ ⋂ j : Fin (p + 1), intrinsicInterior ℝ (Ω j.succ) := by
      ext x
      simp [Fin.forall_fin_succ]
    rw [hsplit_ri] at hri
    obtain ⟨hinter_nc, hri_tail⟩ :=
      IsNearlyConvex.iInter_fin (fun j ↦ hΩ j.succ) ⟨hri.choose, hri.choose_spec.2⟩
    have hri_pair : (intrinsicInterior ℝ (Ω 0) ∩
        intrinsicInterior ℝ (⋂ j : Fin (p + 1), Ω j.succ)).Nonempty := by
      rw [hri_tail]
      exact hri
    have hx₀_pair : x₀ ∈ Ω 0 ∩ ⋂ j : Fin (p + 1), Ω j.succ := by
      rwa [← hsplit]
    rw [hsplit, epsNormalSet_inter_eq (hΩ 0) hinter_nc hri_pair ε hx₀_pair]
    ext u
    simp only [mem_iUnion, exists_prop, Set.mem_add, mem_ofPred_eq]
    constructor
    · rintro ⟨ε₀, hε₀, ε_tail, hε_tail, hsum_ε, u₀, hu₀, u_tail, hu_tail, rfl⟩
      rw [epsNormalSet_iInter_fin_eq (fun j ↦ hΩ j.succ) ⟨hri.choose, hri.choose_spec.2⟩
        hε_tail hx₀_pair.2] at hu_tail
      simp only [mem_iUnion, exists_prop, mem_ofPred_eq] at hu_tail
      obtain ⟨εs_tail, hεs_tail, hsum_tail, us_tail, hus_tail, rfl⟩ := hu_tail
      refine ⟨Fin.cons ε₀ εs_tail, Fin.cases hε₀ hεs_tail, ?_,
        Fin.cons u₀ us_tail, Fin.cases hu₀ hus_tail, ?_⟩
      · rw [Fin.sum_univ_succ, Fin.cons_zero]
        simp only [Fin.cons_succ]
        linarith
      · rw [Fin.sum_univ_succ, Fin.cons_zero]
        simp only [Fin.cons_succ]
    · rintro ⟨εs, hεs, hsum_ε, us, hus, rfl⟩
      rw [Fin.sum_univ_succ] at hsum_ε ⊢
      refine ⟨εs 0, hεs 0, ∑ j : Fin (p + 1), εs j.succ,
        Finset.sum_nonneg fun j _ ↦ hεs j.succ, hsum_ε, us 0, hus 0,
        ∑ j : Fin (p + 1), us j.succ, ?_, rfl⟩
      rw [epsNormalSet_iInter_fin_eq (fun j ↦ hΩ j.succ) ⟨hri.choose, hri.choose_spec.2⟩
        (Finset.sum_nonneg fun j _ ↦ hεs j.succ) hx₀_pair.2]
      simp only [mem_iUnion, exists_prop, mem_ofPred_eq]
      exact ⟨fun j ↦ εs j.succ, fun j ↦ hεs j.succ, rfl, fun j ↦ us j.succ,
        fun j ↦ hus j.succ, rfl⟩

end SumAndNormalRules

section CoderivativeRules

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
private lemma inner_nested_withLp (u₁ u₂ : E) (v₁ v₂ w₁ w₂ : F) :
    inner ℝ (WithLp.toLp 2 (WithLp.toLp 2 (u₁, v₁), w₁))
      (WithLp.toLp 2 (WithLp.toLp 2 (u₂, v₂), w₂)) =
    inner ℝ u₁ u₂ + inner ℝ v₁ v₂ + inner ℝ w₁ w₂ := by
  rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
private lemma mem_epsNormalSet_liftedGraph₁_iff {G₁ : E → Set F} {δ : ℝ}
    {x₀ u₁ : E} {y₁ y₂ v₁ w₁ : F} (hy₁ : y₁ ∈ G₁ x₀) :
    WithLp.toLp 2 (WithLp.toLp 2 (u₁, v₁), w₁) ∈
        epsNormalSet (WithLp.toLp 2 '' ((WithLp.toLp 2 '' setGraph G₁) ×ˢ (univ : Set F))) δ
          (WithLp.toLp 2 (WithLp.toLp 2 (x₀, y₁), y₂)) ↔
      w₁ = 0 ∧ u₁ ∈ epsCoderivative G₁ δ x₀ y₁ (-v₁) := by
  have hmem_iff (q : WithLp 2 (WithLp 2 (E × F) × F)) :
      q ∈ (WithLp.toLp 2 '' ((WithLp.toLp 2 '' setGraph G₁) ×ˢ (univ : Set F))) ↔
        (WithLp.ofLp (WithLp.ofLp q).1).2 ∈ G₁ (WithLp.ofLp (WithLp.ofLp q).1).1 := by
    constructor
    · rintro ⟨⟨p, c⟩, ⟨⟨ab, hp, rfl⟩, -⟩, rfl⟩
      exact mem_setGraph_iff.1 hp
    · intro h
      exact ⟨(WithLp.toLp 2 (WithLp.ofLp (WithLp.ofLp q).1), (WithLp.ofLp q).2),
        ⟨⟨WithLp.ofLp (WithLp.ofLp q).1, mem_setGraph_iff.2 h, rfl⟩, trivial⟩, rfl⟩
  rw [mem_epsNormalSet_iff, hmem_iff]
  simp only [hy₁, true_and, mem_epsCoderivative_iff]
  constructor
  · intro h
    have hw₁ : w₁ = 0 := by
      by_contra hw
      have h1 := h (WithLp.toLp 2 (WithLp.toLp 2 (x₀, y₁), y₂ + ((δ + 1) / ‖w₁‖ ^ 2) • w₁))
        ((hmem_iff _).2 hy₁)
      have hsub : WithLp.toLp 2 (WithLp.toLp 2 (x₀, y₁), y₂ + ((δ + 1) / ‖w₁‖ ^ 2) • w₁) -
          WithLp.toLp 2 (WithLp.toLp 2 (x₀, y₁), y₂) =
          WithLp.toLp 2 (WithLp.toLp 2 (x₀ - x₀, y₁ - y₁),
            y₂ + ((δ + 1) / ‖w₁‖ ^ 2) • w₁ - y₂) := rfl
      rw [hsub, inner_nested_withLp, sub_self, sub_self, add_sub_cancel_left,
        inner_zero_right, inner_zero_right, zero_add, zero_add,
        inner_smul_right, real_inner_self_eq_norm_sq,
        div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.2 hw))] at h1
      linarith
    refine ⟨hw₁, fun x y hy ↦ ?_⟩
    have hxy := h (WithLp.toLp 2 (WithLp.toLp 2 (x, y), y₂)) ((hmem_iff _).2 hy)
    have hsub : WithLp.toLp 2 (WithLp.toLp 2 (x, y), y₂) -
        WithLp.toLp 2 (WithLp.toLp 2 (x₀, y₁), y₂) =
        WithLp.toLp 2 (WithLp.toLp 2 (x - x₀, y - y₁), y₂ - y₂) := rfl
    rw [hsub, inner_nested_withLp, sub_self, inner_zero_right, add_zero] at hxy
    simp only [inner_neg_left, sub_neg_eq_add]
    exact hxy
  · rintro ⟨rfl, h⟩ q hq
    have hq' := (hmem_iff q).1 hq
    have hsub : q - WithLp.toLp 2 (WithLp.toLp 2 (x₀, y₁), y₂) =
        WithLp.toLp 2 (WithLp.toLp 2 ((WithLp.ofLp (WithLp.ofLp q).1).1 - x₀,
          (WithLp.ofLp (WithLp.ofLp q).1).2 - y₁), (WithLp.ofLp q).2 - y₂) := rfl
    rw [hsub, inner_nested_withLp, inner_zero_left, add_zero]
    have h1 := h (WithLp.ofLp (WithLp.ofLp q).1).1 (WithLp.ofLp (WithLp.ofLp q).1).2 hq'
    simp only [inner_neg_left, sub_neg_eq_add] at h1
    exact h1

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
private lemma mem_epsNormalSet_liftedGraph₂_iff {G₂ : E → Set F} {δ : ℝ}
    {x₀ u₂ : E} {y₁ y₂ v₂ w₂ : F} (hy₂ : y₂ ∈ G₂ x₀) :
    WithLp.toLp 2 (WithLp.toLp 2 (u₂, v₂), w₂) ∈
        epsNormalSet {q : WithLp 2 (WithLp 2 (E × F) × F) |
          (WithLp.ofLp q).2 ∈ G₂ (WithLp.ofLp (WithLp.ofLp q).1).1} δ
          (WithLp.toLp 2 (WithLp.toLp 2 (x₀, y₁), y₂)) ↔
      v₂ = 0 ∧ u₂ ∈ epsCoderivative G₂ δ x₀ y₂ (-w₂) := by
  rw [mem_epsNormalSet_iff]
  simp only [mem_ofPred_eq, hy₂, true_and, mem_epsCoderivative_iff]
  constructor
  · intro h
    have hv₂ : v₂ = 0 := by
      by_contra hv
      have h1 := h (WithLp.toLp 2 (WithLp.toLp 2 (x₀, y₁ + ((δ + 1) / ‖v₂‖ ^ 2) • v₂), y₂)) hy₂
      have hsub : WithLp.toLp 2 (WithLp.toLp 2 (x₀, y₁ + ((δ + 1) / ‖v₂‖ ^ 2) • v₂), y₂) -
          WithLp.toLp 2 (WithLp.toLp 2 (x₀, y₁), y₂) =
          WithLp.toLp 2 (WithLp.toLp 2 (x₀ - x₀,
            y₁ + ((δ + 1) / ‖v₂‖ ^ 2) • v₂ - y₁), y₂ - y₂) := rfl
      rw [hsub, inner_nested_withLp, sub_self, sub_self, add_sub_cancel_left,
        inner_zero_right, inner_zero_right, zero_add, add_zero,
        inner_smul_right, real_inner_self_eq_norm_sq,
        div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.2 hv))] at h1
      linarith
    refine ⟨hv₂, fun x y hy ↦ ?_⟩
    have hxy := h (WithLp.toLp 2 (WithLp.toLp 2 (x, y₁), y)) hy
    have hsub : WithLp.toLp 2 (WithLp.toLp 2 (x, y₁), y) -
        WithLp.toLp 2 (WithLp.toLp 2 (x₀, y₁), y₂) =
        WithLp.toLp 2 (WithLp.toLp 2 (x - x₀, y₁ - y₁), y - y₂) := rfl
    rw [hsub, inner_nested_withLp, sub_self, inner_zero_right, add_zero] at hxy
    simp only [inner_neg_left, sub_neg_eq_add]
    exact hxy
  · rintro ⟨rfl, h⟩ q hq
    have hsub : q - WithLp.toLp 2 (WithLp.toLp 2 (x₀, y₁), y₂) =
        WithLp.toLp 2 (WithLp.toLp 2 ((WithLp.ofLp (WithLp.ofLp q).1).1 - x₀,
          (WithLp.ofLp (WithLp.ofLp q).1).2 - y₁), (WithLp.ofLp q).2 - y₂) := rfl
    rw [hsub, inner_nested_withLp, inner_zero_left, add_zero]
    have h1 := h (WithLp.ofLp (WithLp.ofLp q).1).1 (WithLp.ofLp q).2 hq
    simp only [inner_neg_left, sub_neg_eq_add] at h1
    exact h1

/-- **Corollary 2.3 (eq. (10))**: Sum rule for $\varepsilon$-coderivatives of
nearly convex set-valued mappings under $\mathrm{ri}(\mathrm{dom} F_1) \cap
\mathrm{ri}(\mathrm{dom} F_2) \ne \emptyset$. -/
theorem epsCoderivative_add_eq {F₁ F₂ : E → Set F}
    (hF₁ : IsNearlyConvexSetMap F₁) (hF₂ : IsNearlyConvexSetMap F₂)
    (hri : (intrinsicInterior ℝ (setDom F₁) ∩ intrinsicInterior ℝ (setDom F₂)).Nonempty)
    (ε : ℝ) {x₀ : E} {y₀ y₁ y₂ : F}
    (hy₁ : y₁ ∈ F₁ x₀) (hy₂ : y₂ ∈ F₂ x₀) (hy_sum : y₁ + y₂ = y₀) (v : F) :
    epsCoderivative (setMapAdd F₁ F₂) ε x₀ y₀ v =
      ⋃ (ε₁ ≥ 0) (ε₂ ≥ 0) (_ : ε₁ + ε₂ = ε),
        (epsCoderivative F₁ ε₁ x₀ y₁ v + epsCoderivative F₂ ε₂ x₀ y₂ v) := by
  let e : ((E × F) × F) ≃L[ℝ] WithLp 2 (WithLp 2 (E × F) × F) :=
    (((WithLp.linearEquiv 2 ℝ (E × F)).symm.prodCongr (LinearEquiv.refl ℝ F)).trans
      (WithLp.linearEquiv 2 ℝ (WithLp 2 (E × F) × F)).symm).toContinuousLinearEquiv
  let swap : ((E × F) × F) →L[ℝ] (E × F) × F :=
    { toLinearMap :=
        { toFun := fun q ↦ ((q.1.1, q.2), q.1.2)
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      cont := by fun_prop }
  let B₁ : Set ((E × F) × F) := setGraph F₁ ×ˢ (univ : Set F)
  let B₂ : Set ((E × F) × F) := {p : (E × F) × F | p.2 ∈ F₂ p.1.1}
  have hB₂_eq : swap '' (setGraph F₂ ×ˢ (univ : Set F)) = B₂ := by
    ext ⟨⟨x, z₁⟩, z₂⟩
    refine ⟨?_, fun h ↦ ⟨((x, z₂), z₁), ⟨mem_setGraph_iff.2 h, trivial⟩, rfl⟩⟩
    rintro ⟨⟨⟨a, b⟩, c⟩, ⟨hab, -⟩, heq⟩
    obtain ⟨rfl, rfl, rfl⟩ : a = x ∧ c = z₁ ∧ b = z₂ :=
      ⟨congrArg (fun p : (E × F) × F ↦ p.1.1) heq,
        congrArg (fun p : (E × F) × F ↦ p.1.2) heq,
        congrArg (fun p : (E × F) × F ↦ p.2) heq⟩
    exact mem_setGraph_iff.1 hab
  have hB₁_nc : IsNearlyConvex B₁ := (isNearlyConvexSetMap_iff.1 hF₁).prod isNearlyConvex_univ
  have hB₂_nc : IsNearlyConvex B₂ := by
    rw [← hB₂_eq]
    exact ((isNearlyConvexSetMap_iff.1 hF₂).prod isNearlyConvex_univ).continuousLinear_image swap
  let Ω₁ : Set (WithLp 2 (WithLp 2 (E × F) × F)) :=
    WithLp.toLp 2 '' ((WithLp.toLp 2 '' setGraph F₁) ×ˢ (univ : Set F))
  let Ω₂ : Set (WithLp 2 (WithLp 2 (E × F) × F)) :=
    {q | (WithLp.ofLp q).2 ∈ F₂ (WithLp.ofLp (WithLp.ofLp q).1).1}
  have he_mem (S : Set ((E × F) × F)) (q : WithLp 2 (WithLp 2 (E × F) × F)) :
      q ∈ e '' S ↔ e.symm q ∈ S :=
    ⟨by rintro ⟨p, hp, rfl⟩; simpa using hp, fun h ↦ ⟨e.symm q, h, e.apply_symm_apply q⟩⟩
  have he_symm_mem₁ (q : WithLp 2 (WithLp 2 (E × F) × F)) :
      e.symm q ∈ B₁ ↔ (WithLp.ofLp (WithLp.ofLp q).1).2 ∈ F₁ (WithLp.ofLp (WithLp.ofLp q).1).1 :=
    ⟨fun h ↦ mem_setGraph_iff.1 h.1, fun h ↦ ⟨mem_setGraph_iff.2 h, trivial⟩⟩
  have he_symm_mem₂ (q : WithLp 2 (WithLp 2 (E × F) × F)) :
      e.symm q ∈ B₂ ↔ (WithLp.ofLp q).2 ∈ F₂ (WithLp.ofLp (WithLp.ofLp q).1).1 := Iff.rfl
  have hΩ₁_eq : e '' B₁ = Ω₁ := by
    ext q
    rw [he_mem, he_symm_mem₁]
    constructor
    · intro h
      exact ⟨(WithLp.toLp 2 (WithLp.ofLp (WithLp.ofLp q).1), (WithLp.ofLp q).2),
        ⟨⟨WithLp.ofLp (WithLp.ofLp q).1, mem_setGraph_iff.2 h, rfl⟩, trivial⟩, rfl⟩
    · rintro ⟨⟨p, c⟩, ⟨⟨ab, hp, rfl⟩, -⟩, rfl⟩
      exact mem_setGraph_iff.1 hp
  have hΩ₂_eq : e '' B₂ = Ω₂ := by
    ext q
    rw [he_mem, he_symm_mem₂]
    rfl
  have hΩ₁_nc : IsNearlyConvex Ω₁ := by
    rw [← hΩ₁_eq]
    exact hB₁_nc.continuousLinear_image e.toContinuousLinearMap
  have hΩ₂_nc : IsNearlyConvex Ω₂ := by
    rw [← hΩ₂_eq]
    exact hB₂_nc.continuousLinear_image e.toContinuousLinearMap
  have hriΩ : (intrinsicInterior ℝ Ω₁ ∩ intrinsicInterior ℝ Ω₂).Nonempty := by
    obtain ⟨x₁, hx₁₁, hx₁₂⟩ := hri
    rw [hF₁.intrinsicInterior_setDom_eq] at hx₁₁
    rw [hF₂.intrinsicInterior_setDom_eq] at hx₁₂
    obtain ⟨⟨a₁, b₁⟩, hb₁, ha₁_eq⟩ := hx₁₁
    obtain ⟨⟨a₂, b₂⟩, hb₂, ha₂_eq⟩ := hx₁₂
    dsimp only at ha₁_eq ha₂_eq
    subst ha₁_eq
    rw [ha₂_eq] at hb₂
    have hriB₁ : ((a₁, b₁), b₂) ∈ intrinsicInterior ℝ B₁ := by
      dsimp only [B₁]
      rw [intrinsicInterior_prod_eq, TauCeti.intrinsicInterior_univ]
      exact ⟨hb₁, trivial⟩
    have hriB₂ : ((a₁, b₁), b₂) ∈ intrinsicInterior ℝ B₂ := by
      rw [← hB₂_eq,
        ((isNearlyConvexSetMap_iff.1 hF₂).prod isNearlyConvex_univ).intrinsicInterior_linear_image
          swap, intrinsicInterior_prod_eq, TauCeti.intrinsicInterior_univ]
      exact ⟨((a₁, b₂), b₁), ⟨hb₂, trivial⟩, rfl⟩
    have hri₁ : intrinsicInterior ℝ Ω₁ = e '' intrinsicInterior ℝ B₁ := by
      rw [← hΩ₁_eq]
      exact hB₁_nc.intrinsicInterior_linear_image e.toContinuousLinearMap
    have hri₂ : intrinsicInterior ℝ Ω₂ = e '' intrinsicInterior ℝ B₂ := by
      rw [← hΩ₂_eq]
      exact hB₂_nc.intrinsicInterior_linear_image e.toContinuousLinearMap
    rw [hri₁, hri₂]
    exact ⟨e ((a₁, b₁), b₂), mem_image_of_mem e hriB₁, mem_image_of_mem e hriB₂⟩
  have hinter_char (u : E) :
      u ∈ epsCoderivative (setMapAdd F₁ F₂) ε x₀ y₀ v ↔
        WithLp.toLp 2 (WithLp.toLp 2 (u, -v), -v) ∈
          epsNormalSet (Ω₁ ∩ Ω₂) ε (WithLp.toLp 2 (WithLp.toLp 2 (x₀, y₁), y₂)) := by
    have hmem_iff (q : WithLp 2 (WithLp 2 (E × F) × F)) :
        q ∈ Ω₁ ∩ Ω₂ ↔
          (WithLp.ofLp (WithLp.ofLp q).1).2 ∈ F₁ (WithLp.ofLp (WithLp.ofLp q).1).1 ∧
            (WithLp.ofLp q).2 ∈ F₂ (WithLp.ofLp (WithLp.ofLp q).1).1 := by
      rw [← hΩ₁_eq, ← hΩ₂_eq, mem_inter_iff, he_mem, he_mem, he_symm_mem₁, he_symm_mem₂]
    rw [mem_epsCoderivative_iff, mem_epsNormalSet_iff, hmem_iff]
    refine ⟨fun ⟨_, h⟩ ↦ ⟨⟨hy₁, hy₂⟩, fun q hq ↦ ?_⟩,
      fun ⟨_, h⟩ ↦ ⟨mem_setMapAdd_iff.2 ⟨y₁, hy₁, y₂, hy₂, hy_sum⟩, fun x y hy_add ↦ ?_⟩⟩
    · obtain ⟨hz₁, hz₂⟩ := (hmem_iff q).1 hq
      have hsub : q - WithLp.toLp 2 (WithLp.toLp 2 (x₀, y₁), y₂) =
          WithLp.toLp 2 (WithLp.toLp 2 ((WithLp.ofLp (WithLp.ofLp q).1).1 - x₀,
            (WithLp.ofLp (WithLp.ofLp q).1).2 - y₁), (WithLp.ofLp q).2 - y₂) := rfl
      rw [hsub, inner_nested_withLp, inner_neg_left, inner_neg_left]
      have hy_diff : ((WithLp.ofLp (WithLp.ofLp q).1).2 - y₁) + ((WithLp.ofLp q).2 - y₂) =
          ((WithLp.ofLp (WithLp.ofLp q).1).2 + (WithLp.ofLp q).2) - y₀ := by
        rw [← hy_sum]
        abel
      have h1 := h (WithLp.ofLp (WithLp.ofLp q).1).1
        ((WithLp.ofLp (WithLp.ofLp q).1).2 + (WithLp.ofLp q).2)
        (mem_setMapAdd_iff.2 ⟨(WithLp.ofLp (WithLp.ofLp q).1).2, hz₁, (WithLp.ofLp q).2, hz₂, rfl⟩)
      rw [← hy_diff, inner_add_right] at h1
      linarith
    · obtain ⟨z₁, hz₁, z₂, hz₂, hy_eq⟩ := mem_setMapAdd_iff.1 hy_add
      have hxy := h (WithLp.toLp 2 (WithLp.toLp 2 (x, z₁), z₂)) ((hmem_iff _).2 ⟨hz₁, hz₂⟩)
      have hsub : WithLp.toLp 2 (WithLp.toLp 2 (x, z₁), z₂) -
          WithLp.toLp 2 (WithLp.toLp 2 (x₀, y₁), y₂) =
          WithLp.toLp 2 (WithLp.toLp 2 (x - x₀, z₁ - y₁), z₂ - y₂) := rfl
      rw [hsub, inner_nested_withLp, inner_neg_left, inner_neg_left] at hxy
      have hy_diff : (z₁ - y₁) + (z₂ - y₂) = y - y₀ := by
        rw [← hy_eq, ← hy_sum]
        abel
      rw [add_assoc, ← neg_add, ← inner_add_right, hy_diff] at hxy
      linarith
  have hnorm_inter := epsNormalSet_inter_eq hΩ₁_nc hΩ₂_nc hriΩ ε
    (x₀ := WithLp.toLp 2 (WithLp.toLp 2 (x₀, y₁), y₂))
    ⟨⟨(WithLp.toLp 2 (x₀, y₁), y₂), ⟨⟨(x₀, y₁), mem_setGraph_iff.2 hy₁, rfl⟩, trivial⟩, rfl⟩, hy₂⟩
  ext u
  rw [hinter_char, hnorm_inter]
  simp only [mem_iUnion, exists_prop, Set.mem_add]
  constructor
  · rintro ⟨ε₁, hε₁, ε₂, hε₂, hε_eq, q₁, hq₁, q₂, hq₂, hq_sum⟩
    have hq₁_eq : WithLp.toLp 2 (WithLp.toLp 2
        ((WithLp.ofLp (WithLp.ofLp q₁).1).1, (WithLp.ofLp (WithLp.ofLp q₁).1).2),
        (WithLp.ofLp q₁).2) = q₁ := rfl
    have hq₂_eq : WithLp.toLp 2 (WithLp.toLp 2
        ((WithLp.ofLp (WithLp.ofLp q₂).1).1, (WithLp.ofLp (WithLp.ofLp q₂).1).2),
        (WithLp.ofLp q₂).2) = q₂ := rfl
    rw [← hq₁_eq] at hq₁
    rw [← hq₂_eq] at hq₂
    obtain ⟨hw₁, hu₁⟩ := (mem_epsNormalSet_liftedGraph₁_iff hy₁).1 hq₁
    obtain ⟨hv₂, hu₂⟩ := (mem_epsNormalSet_liftedGraph₂_iff hy₂).1 hq₂
    have he_inj : (WithLp.ofLp q₁) + (WithLp.ofLp q₂) = (WithLp.toLp 2 (u, -v), -v) :=
      congrArg WithLp.ofLp hq_sum
    have he1_inj : (WithLp.ofLp (WithLp.ofLp q₁).1) + (WithLp.ofLp (WithLp.ofLp q₂).1) = (u, -v) :=
      congrArg (fun p : WithLp 2 (E × F) × F ↦ WithLp.ofLp p.1) he_inj
    have hu_eq : (WithLp.ofLp (WithLp.ofLp q₁).1).1 + (WithLp.ofLp (WithLp.ofLp q₂).1).1 = u :=
      congrArg Prod.fst he1_inj
    have hv₁_eq : (WithLp.ofLp (WithLp.ofLp q₁).1).2 = -v := by
      have h := congrArg Prod.snd he1_inj
      dsimp only [Prod.snd_add] at h
      rw [hv₂, add_zero] at h
      exact h
    have hw₂_eq : (WithLp.ofLp q₂).2 = -v := by
      have h := congrArg Prod.snd he_inj
      dsimp only [Prod.snd_add] at h
      rw [hw₁, zero_add] at h
      exact h
    rw [hv₁_eq, neg_neg] at hu₁
    rw [hw₂_eq, neg_neg] at hu₂
    exact ⟨ε₁, hε₁, ε₂, hε₂, hε_eq, (WithLp.ofLp (WithLp.ofLp q₁).1).1, hu₁,
      (WithLp.ofLp (WithLp.ofLp q₂).1).1, hu₂, hu_eq⟩
  · rintro ⟨ε₁, hε₁, ε₂, hε₂, hε_eq, u₁, hu₁, u₂, hu₂, hu_eq⟩
    refine ⟨ε₁, hε₁, ε₂, hε₂, hε_eq, WithLp.toLp 2 (WithLp.toLp 2 (u₁, -v), 0), ?_,
      WithLp.toLp 2 (WithLp.toLp 2 (u₂, 0), -v), ?_, ?_⟩
    · exact (mem_epsNormalSet_liftedGraph₁_iff hy₁).2 ⟨rfl, by simpa using hu₁⟩
    · exact (mem_epsNormalSet_liftedGraph₂_iff hy₂).2 ⟨rfl, by simpa using hu₂⟩
    · apply WithLp.ofLp_injective 2
      ext
      · apply WithLp.ofLp_injective 2
        ext <;> simp [hu_eq]
      · simp

/-- **Theorem 2.2 (eq. (13))**: Let $F_0, \dots, F_p : E \to \mathrm{Set} F$
be nearly convex set-valued mappings and $F_\cap(x) = \bigcap_{i=0}^p F_i(x)$. Under the
qualification condition $\bigcap_{i=0}^p \mathrm{ri}(\mathrm{gph} F_i) \ne \emptyset$,
$F_\cap$ is nearly convex and for any $\varepsilon \ge 0$, $(\bar x, \bar y) \in
\mathrm{gph} F_\cap$, and $v \in F$,
$$ D^*_\varepsilon F_\cap(\bar x, \bar y)(v) =
  \bigcup_{\substack{\varepsilon_0 \ge 0, \dots, \varepsilon_p \ge 0 \\
    \sum_i \varepsilon_i = \varepsilon}}
  \left\{ \sum_{i=0}^p u_i \;\middle|\; \exists v_0, \dots, v_p,\; \sum_{i=0}^p v_i = v \land
    \forall i,\; u_i \in D^*_{\varepsilon_i} F_i(\bar x, \bar y)(v_i) \right\}. $$ -/
theorem epsCoderivative_iInter_fin_eq {p : ℕ} {G : Fin (p + 1) → E → Set F}
    (hG : ∀ i, IsNearlyConvexSetMap (G i))
    (hri : (⋂ i, intrinsicInterior ℝ (setGraph (G i))).Nonempty)
    {ε : ℝ} (hε : 0 ≤ ε) {x₀ : E} {y₀ : F} (hy₀ : ∀ i, y₀ ∈ G i x₀) (v : F) :
    IsNearlyConvexSetMap (fun x ↦ ⋂ i, G i x) ∧
      epsCoderivative (fun x ↦ ⋂ i, G i x) ε x₀ y₀ v =
        ⋃ (εs : Fin (p + 1) → ℝ) (_ : ∀ i, 0 ≤ εs i) (_ : ∑ i, εs i = ε),
          {u | ∃ (us : Fin (p + 1) → E) (vs : Fin (p + 1) → F),
            ∑ i, vs i = v ∧ (∀ i, us i ∈ epsCoderivative (G i) (εs i) x₀ y₀ (vs i)) ∧
            ∑ i, us i = u} := by
  let e : (E × F) ≃L[ℝ] WithLp 2 (E × F) :=
    (WithLp.linearEquiv 2 ℝ (E × F)).symm.toContinuousLinearEquiv
  let Ω : Fin (p + 1) → Set (WithLp 2 (E × F)) := fun i ↦ e '' setGraph (G i)
  have hΩ_nc : ∀ i, IsNearlyConvex (Ω i) := fun i ↦
    (isNearlyConvexSetMap_iff.1 (hG i)).continuousLinear_image e.toContinuousLinearMap
  have hΩ_ri : (⋂ i, intrinsicInterior ℝ (Ω i)).Nonempty := by
    obtain ⟨z, hz⟩ := hri
    rw [mem_iInter] at hz
    refine ⟨e z, mem_iInter.2 fun i ↦ ?_⟩
    have hri_i : intrinsicInterior ℝ (Ω i) = e '' intrinsicInterior ℝ (setGraph (G i)) := by
      simpa [Ω] using (isNearlyConvexSetMap_iff.1 (hG i)).intrinsicInterior_linear_image
        e.toContinuousLinearMap
    rw [hri_i]
    exact mem_image_of_mem e (hz i)
  have hgph_inter : setGraph (fun x ↦ ⋂ i, G i x) = ⋂ i, setGraph (G i) := by
    ext ⟨x, y⟩
    simp [mem_setGraph_iff]
  have hΩ_inter : (⋂ i, Ω i) = e '' setGraph (fun x ↦ ⋂ i, G i x) := by
    rw [hgph_inter]
    ext q
    refine ⟨fun hq ↦ ⟨WithLp.ofLp q, mem_iInter.2 fun i ↦ ?_, rfl⟩, ?_⟩
    · obtain ⟨x, hx, heq⟩ := mem_iInter.1 hq i
      have hx_eq : x = WithLp.ofLp q := congrArg WithLp.ofLp heq
      rwa [← hx_eq]
    · rintro ⟨x, hx, rfl⟩
      exact mem_iInter.2 fun i ↦ ⟨x, mem_iInter.1 hx i, rfl⟩
  have hG_inter_nc : IsNearlyConvexSetMap (fun x ↦ ⋂ i, G i x) := by
    rw [isNearlyConvexSetMap_iff]
    have himg : e.symm '' (⋂ i, Ω i) = setGraph (fun x ↦ ⋂ i, G i x) := by
      rw [hΩ_inter]
      ext p
      simp
    rw [← himg]
    exact (IsNearlyConvex.iInter_fin hΩ_nc hΩ_ri).1.continuousLinear_image
      e.symm.toContinuousLinearMap
  refine ⟨hG_inter_nc, ?_⟩
  have hnorm_inter := epsNormalSet_iInter_fin_eq hΩ_nc hΩ_ri hε
    (x₀ := WithLp.toLp 2 (x₀, y₀))
    (mem_iInter.2 fun i ↦ ⟨(x₀, y₀), mem_setGraph_iff.2 (hy₀ i), rfl⟩)
  ext u
  have hcod_eq : u ∈ epsCoderivative (fun x ↦ ⋂ i, G i x) ε x₀ y₀ v ↔
      WithLp.toLp 2 (u, -v) ∈ epsNormalSet (⋂ i, Ω i) ε (WithLp.toLp 2 (x₀, y₀)) := by
    rw [hΩ_inter, mem_epsCoderivative_iff, mem_epsNormalSet_iff]
    refine ⟨fun ⟨hy, h⟩ ↦ ⟨⟨(x₀, y₀), mem_setGraph_iff.2 hy, rfl⟩, ?_⟩,
      fun ⟨_, h⟩ ↦ ⟨mem_iInter.2 hy₀, ?_⟩⟩
    · rintro _ ⟨⟨x, y⟩, hxy, rfl⟩
      have hexy : e (x, y) = WithLp.toLp 2 (x, y) := rfl
      rw [hexy, ← WithLp.toLp_sub, WithLp.prod_inner_apply]
      simp only [Prod.fst_sub, Prod.snd_sub, inner_neg_left]
      linarith [h x y (mem_setGraph_iff.1 hxy)]
    · intro x y hy
      have hxy := h (WithLp.toLp 2 (x, y)) ⟨(x, y), mem_setGraph_iff.2 hy, rfl⟩
      rw [← WithLp.toLp_sub, WithLp.prod_inner_apply] at hxy
      simp only [Prod.fst_sub, Prod.snd_sub, inner_neg_left] at hxy
      linarith
  rw [hcod_eq, hnorm_inter]
  simp only [mem_iUnion, exists_prop, mem_ofPred_eq]
  constructor
  · rintro ⟨εs, hεs, hsum_ε, qs, hqs, hsum_q⟩
    refine ⟨εs, hεs, hsum_ε, fun i ↦ (WithLp.ofLp (qs i)).1,
      fun i ↦ -(WithLp.ofLp (qs i)).2, ?_, fun i ↦ ?_, ?_⟩
    · have hv_eq : ∑ i, (WithLp.ofLp (qs i)).2 = -v := by
        have h := congrArg (fun q : WithLp 2 (E × F) ↦ (WithLp.ofLp q).2) hsum_q
        rw [WithLp.ofLp_sum, Prod.snd_sum] at h
        exact h
      calc ∑ i, -(WithLp.ofLp (qs i)).2 = -(∑ i, (WithLp.ofLp (qs i)).2) := by
            rw [Finset.sum_neg_distrib]
        _ = -(-v) := by rw [hv_eq]
        _ = v := neg_neg v
    · rw [mem_epsCoderivative_iff]
      have hmem := hqs i
      rw [mem_epsNormalSet_iff] at hmem
      refine ⟨hy₀ i, fun x y hy ↦ ?_⟩
      have hxy := hmem.2 (WithLp.toLp 2 (x, y)) ⟨(x, y), mem_setGraph_iff.2 hy, rfl⟩
      have hqi_eq : WithLp.toLp 2 (WithLp.ofLp (qs i)) = qs i := rfl
      rw [← hqi_eq, ← WithLp.toLp_sub, WithLp.prod_inner_apply] at hxy
      simp only [Prod.fst_sub, Prod.snd_sub] at hxy
      simp only [inner_neg_left, sub_neg_eq_add]
      exact hxy
    · have h := congrArg (fun q : WithLp 2 (E × F) ↦ (WithLp.ofLp q).1) hsum_q
      rw [WithLp.ofLp_sum, Prod.fst_sum] at h
      exact h
  · rintro ⟨εs, hεs, hsum_ε, us, vs, hsum_v, hus, rfl⟩
    refine ⟨εs, hεs, hsum_ε, fun i ↦ WithLp.toLp 2 (us i, -vs i), fun i ↦ ?_, ?_⟩
    · rw [mem_epsNormalSet_iff]
      have hmem := (mem_epsCoderivative_iff.1 (hus i)).2
      refine ⟨⟨(x₀, y₀), mem_setGraph_iff.2 (hy₀ i), rfl⟩, ?_⟩
      rintro _ ⟨⟨x, y⟩, hxy, rfl⟩
      have hexy : e (x, y) = WithLp.toLp 2 (x, y) := rfl
      rw [hexy, ← WithLp.toLp_sub, WithLp.prod_inner_apply]
      simp only [Prod.fst_sub, Prod.snd_sub, inner_neg_left]
      linarith [hmem x y (mem_setGraph_iff.1 hxy)]
    · apply WithLp.ofLp_injective 2
      ext
      · simp [WithLp.ofLp_sum, Prod.fst_sum]
      · simp [WithLp.ofLp_sum, Prod.snd_sum, Finset.sum_neg_distrib, hsum_v]

end CoderivativeRules

end

end Papers.arxiv_2410_04710
