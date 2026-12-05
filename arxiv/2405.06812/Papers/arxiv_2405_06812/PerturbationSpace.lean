module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuan-Quang Bui, Nguyen Duc Huy, Vu Trong
   Luong, Nguyen Van Minh, "A generation theorem for the perturbation of strongly continuous
   semigroups by unbounded operators", arXiv:2405.06812, https://arxiv.org/abs/2405.06812, DOI:
   https://doi.org/10.1016/j.jde.2024.12.042. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_06812.Generation

import TauCeti.Analysis.Normed.Operator.Dense

/-!
# The Unbounded Perturbation Normed Space `𝒢ℒ_A(X)` and Contractive `X →L[ℂ] X` Embedding

This module formalizes the first half of Section 3 ("About the Space `𝒢ℒ_A(𝕏)`", lines 305–348) of
Xuan-Quang Bui, Nguyen Duc Huy, Vu Trong Luong, and Nguyen Van Minh, *A generation theorem for the
perturbation of strongly continuous semigroups by unbounded operators*
(`main.tex`):

1. **Resolvent-bounded perturbations and `𝒢ℒ_A(X)`**: `domainLinearMapEquivPMap hS` identifies
   `C : (S.complexGenerator hS).domain →ₗ[ℂ] X` with partial linear operators `P : X →ₗ.[ℂ] X`
   satisfying `P.domain = (S.complexGenerator hS).domain`. `IsResolventBoundedPerturbation hS hb C`
   characterizes operators with bounded `C R(μ, A)` and finite
   `sup_{μ > ω} (μ - ω) ‖C R(μ, A)‖`, forming the `ℂ`-submodule `resolventBoundedSubmodule hS hb`
   equipped with genuine `NormedAddCommGroup` and `NormedSpace ℂ` instances under
   `‖C‖ = M⁻¹ * ⨆ μ : Set.Ioi ω, ‖((μ - ω : ℂ) • C R(μ, A))‖`.
2. **Contractive `X →L[ℂ] X` embedding and authentic witnesses**: `ofCLM hS hb` embeds bounded
   operators injectively into `resolventBoundedSubmodule hS hb` with operator norm `≤ 1`
   (`ofCLM_one_ne_zero` on `[Nontrivial X]`), whereas on `lp (fun _ : ℕ ↦ ℂ) 2` the unbounded
   diagonal generator of `lpComplexNatSemigroup` does not belong to `𝒢ℒ_A`
   (`not_isResolventBoundedPerturbation_lpComplexNatSemigroup`).

## Main declarations

* `Papers.arxiv_2405_06812.domainLinearMapEquivPMap`,
  `Papers.arxiv_2405_06812.IsResolventBoundedPerturbation`,
  `Papers.arxiv_2405_06812.IsResolventBoundedPerturbation.compResolvent`,
  `Papers.arxiv_2405_06812.isResolventBoundedPerturbation_iff_bddAbove`,
  `Papers.arxiv_2405_06812.isResolventBoundedPerturbation_iff_iSup_lt_top`
* `Papers.arxiv_2405_06812.resolventBoundedSubmodule`,
  `Papers.arxiv_2405_06812.instNormResolventBoundedSubmodule`,
  `Papers.arxiv_2405_06812.resolventBoundedSubmodule_norm_eq_inv_mul_iSup`,
  `Papers.arxiv_2405_06812.mul_norm_compResolvent_le`,
  `Papers.arxiv_2405_06812.norm_compResolvent_le_mul_norm_div`,
  `Papers.arxiv_2405_06812.norm_resolventBoundedSubmodule_le_iff`,
  `Papers.arxiv_2405_06812.resolventBoundedSubmodule_core`,
  `Papers.arxiv_2405_06812.instNormedAddCommGroupResolventBoundedSubmodule`,
  `Papers.arxiv_2405_06812.instNormedSpaceResolventBoundedSubmodule`
* `Papers.arxiv_2405_06812.isResolventBoundedPerturbation_domRestrict`,
  `Papers.arxiv_2405_06812.ofCLMLinear`, `Papers.arxiv_2405_06812.norm_ofCLMLinear_le`,
  `Papers.arxiv_2405_06812.ofCLM`, `Papers.arxiv_2405_06812.norm_ofCLM_le_one`,
  `Papers.arxiv_2405_06812.norm_ofCLM_apply_le`, `Papers.arxiv_2405_06812.injective_ofCLM`,
  `Papers.arxiv_2405_06812.ofCLM_one_ne_zero`
* `Papers.arxiv_2405_06812.lpComplexNatSemigroup`,
  `Papers.arxiv_2405_06812.lpComplexNatSemigroup_isComplexLinear`,
  `Papers.arxiv_2405_06812.not_isResolventBoundedPerturbation_lpComplexNatSemigroup`

## Source correspondence

* `main.tex`, Section 3, Definition 3.1 & `\label{minh_distance}`
  (lines 309–319) — `domainLinearMapEquivPMap`, `IsResolventBoundedPerturbation`,
  `isResolventBoundedPerturbation_iff_bddAbove`, `isResolventBoundedPerturbation_iff_iSup_lt_top`,
  `resolventBoundedSubmodule`, `instNormResolventBoundedSubmodule`,
  `resolventBoundedSubmodule_norm_eq_inv_mul_iSup`, `norm_resolventBoundedSubmodule_le_iff`.
* `main.tex`, Section 3, Lemma 3.2 (lines 320–331) —
  `resolventBoundedSubmodule_core`, `instNormedAddCommGroupResolventBoundedSubmodule`,
  `instNormedSpaceResolventBoundedSubmodule`.
* `main.tex`, Section 3, Remark 3.3 (lines 332–348) —
  `isResolventBoundedPerturbation_domRestrict`, `ofCLMLinear`, `norm_ofCLMLinear_le`, `ofCLM`,
  `norm_ofCLM_le_one`, `norm_ofCLM_apply_le`, `injective_ofCLM`, `ofCLM_one_ne_zero`,
  `not_isResolventBoundedPerturbation_lpComplexNatSemigroup`.
-/

public section

noncomputable section

open Filter Set TauCeti.Semigroups
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2405_06812

/-! ### Section 1: Domain-operator bridge, `IsResolventBoundedPerturbation`, and `𝒢ℒ_A(X)` -/

section DomainBridge

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {S : StronglyContinuousSemigroup X}

/-- Equivalence between `C : (S.complexGenerator hS).domain →ₗ[ℂ] X` and partial operators
`P : X →ₗ.[ℂ] X` with `P.domain = (S.complexGenerator hS).domain`. -/
def domainLinearMapEquivPMap (hS : S.IsComplexLinear) :
    ((S.complexGenerator hS).domain →ₗ[ℂ] X) ≃
      {P : X →ₗ.[ℂ] X // P.domain = (S.complexGenerator hS).domain} where
  toFun C := ⟨LinearPMap.mk (S.complexGenerator hS).domain C, rfl⟩
  invFun P := P.1.toFun.comp
    (LinearEquiv.ofEq (S.complexGenerator hS).domain P.1.domain P.2.symm).toLinearMap
  left_inv C := by ext x; rfl
  right_inv P := Subtype.ext <| LinearPMap.ext P.2.symm fun x _ hy ↦ by
    change P.1 ⟨x, _⟩ = P.1 ⟨x, hy⟩; rfl

/-- Unfolding equation for `domainLinearMapEquivPMap`. -/
theorem domainLinearMapEquivPMap_def (hS : S.IsComplexLinear) :
    domainLinearMapEquivPMap hS =
      { toFun := fun C ↦ ⟨LinearPMap.mk (S.complexGenerator hS).domain C, rfl⟩
        invFun := fun P ↦ P.1.toFun.comp
          (LinearEquiv.ofEq (S.complexGenerator hS).domain P.1.domain P.2.symm).toLinearMap
        left_inv := fun C ↦ by ext x; rfl
        right_inv := fun P ↦ Subtype.ext <| LinearPMap.ext P.2.symm fun _ _ _ ↦ rfl } := by rfl

@[simp, grind =]
theorem domainLinearMapEquivPMap_apply (hS : S.IsComplexLinear)
    (C : (S.complexGenerator hS).domain →ₗ[ℂ] X) :
    (domainLinearMapEquivPMap hS C : X →ₗ.[ℂ] X) =
      LinearPMap.mk (S.complexGenerator hS).domain C := by rfl

@[simp, grind =]
theorem domainLinearMapEquivPMap_symm_apply (hS : S.IsComplexLinear)
    (P : {P : X →ₗ.[ℂ] X // P.domain = (S.complexGenerator hS).domain})
    (x : (S.complexGenerator hS).domain) :
    (domainLinearMapEquivPMap hS).symm P x = P.1 ⟨x.1, P.2.symm ▸ x.2⟩ := by rfl

private lemma norm_sub_smul_eq_mul_norm {ω μ : ℝ} (hμ : ω < μ) (L : X →L[ℂ] X) :
    ‖(((μ - ω : ℂ)) • L)‖ = (μ - ω) * ‖L‖ := by
  rw [norm_smul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg (sub_pos.mpr hμ).le]

end DomainBridge

section ResolventBoundedPredicate

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  {S : StronglyContinuousSemigroup X} {ω M : ℝ}

/-- `C : (S.complexGenerator hS).domain →ₗ[ℂ] X` is resolvent-bounded relative to `hb` if there
exists `K ≥ 0` with `‖C (R(μ, A) x)‖ ≤ (K / (μ - ω)) * ‖x‖` for all `μ > ω` and `x : X`. -/
@[expose]
def IsResolventBoundedPerturbation (hS : S.IsComplexLinear) (hb : S.HasGrowthBound ω M)
    (C : (S.complexGenerator hS).domain →ₗ[ℂ] X) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ (μ : ℝ) (hμ : ω < μ) (x : X),
    ‖C ⟨LinearPMap.resolvent (S.complexGenerator hS) (μ : ℂ) x, LinearPMap.resolvent_mem_domain
      (S.mem_resolventSet_complexGenerator hS hb (Complex.ofReal_re μ ▸ hμ)) x⟩‖ ≤
      K / (μ - ω) * ‖x‖

/-- Unfolding equation for `IsResolventBoundedPerturbation`. -/
theorem isResolventBoundedPerturbation_def (hS : S.IsComplexLinear) (hb : S.HasGrowthBound ω M)
    (C : (S.complexGenerator hS).domain →ₗ[ℂ] X) :
    IsResolventBoundedPerturbation hS hb C =
      (∃ K : ℝ, 0 ≤ K ∧ ∀ (μ : ℝ) (hμ : ω < μ) (x : X),
        ‖C ⟨LinearPMap.resolvent (S.complexGenerator hS) (μ : ℂ) x, LinearPMap.resolvent_mem_domain
          (S.mem_resolventSet_complexGenerator hS hb (Complex.ofReal_re μ ▸ hμ)) x⟩‖ ≤
          K / (μ - ω) * ‖x‖) := by rfl

@[simp, grind =]
theorem isResolventBoundedPerturbation_iff (hS : S.IsComplexLinear) (hb : S.HasGrowthBound ω M)
    (C : (S.complexGenerator hS).domain →ₗ[ℂ] X) :
    IsResolventBoundedPerturbation hS hb C ↔
      ∃ K : ℝ, 0 ≤ K ∧ ∀ (μ : ℝ) (hμ : ω < μ) (x : X),
        ‖C ⟨LinearPMap.resolvent (S.complexGenerator hS) (μ : ℂ) x, LinearPMap.resolvent_mem_domain
          (S.mem_resolventSet_complexGenerator hS hb (Complex.ofReal_re μ ▸ hμ)) x⟩‖ ≤
          K / (μ - ω) * ‖x‖ := Iff.rfl

section ImplicitBounds

variable {hS : S.IsComplexLinear} {hb : S.HasGrowthBound ω M}
  {C : (S.complexGenerator hS).domain →ₗ[ℂ] X}

/-- Every resolvent-bounded perturbation `C` has continuous `C R(μ, A)` for all `μ > ω`. -/
theorem IsResolventBoundedPerturbation.continuous_compResolventMap
    (hC : IsResolventBoundedPerturbation hS hb C) (μ : ℝ) (hμ : ω < μ) :
    Continuous ((S.complexGenerator hS).compResolventMap
      (LinearPMap.mk (S.complexGenerator hS).domain C) (μ : ℂ)
      (S.mem_resolventSet_complexGenerator hS hb (Complex.ofReal_re μ ▸ hμ)) le_rfl) := by
  obtain ⟨K, -, hK⟩ := hC
  exact (S.complexGenerator hS).continuous_compResolventMap_of_bound
    (LinearPMap.mk (S.complexGenerator hS).domain C) (μ : ℂ) _ le_rfl fun x ↦ by
      rw [LinearPMap.compResolventMap_apply]; exact hK μ hμ x

/-- Bundled continuous linear operator `C R(μ, A) : X →L[ℂ] X` for `μ > ω`. -/
def IsResolventBoundedPerturbation.compResolvent
    (hC : IsResolventBoundedPerturbation hS hb C) (μ : ℝ) (hμ : ω < μ) : X →L[ℂ] X :=
  (S.complexGenerator hS).compResolvent (LinearPMap.mk (S.complexGenerator hS).domain C) (μ : ℂ)
    (S.mem_resolventSet_complexGenerator hS hb (Complex.ofReal_re μ ▸ hμ)) le_rfl
    (hC.continuous_compResolventMap μ hμ)

/-- Unfolding equation for `IsResolventBoundedPerturbation.compResolvent`. -/
theorem IsResolventBoundedPerturbation.compResolvent_def
    (hC : IsResolventBoundedPerturbation hS hb C) (μ : ℝ) (hμ : ω < μ) :
    hC.compResolvent μ hμ =
      (S.complexGenerator hS).compResolvent (LinearPMap.mk (S.complexGenerator hS).domain C)
        (μ : ℂ) (S.mem_resolventSet_complexGenerator hS hb (Complex.ofReal_re μ ▸ hμ)) le_rfl
        (hC.continuous_compResolventMap μ hμ) := by rfl

@[simp, grind =]
theorem IsResolventBoundedPerturbation.compResolvent_apply
    (hC : IsResolventBoundedPerturbation hS hb C) (μ : ℝ) (hμ : ω < μ) (x : X) :
    hC.compResolvent μ hμ x = C ⟨LinearPMap.resolvent (S.complexGenerator hS) (μ : ℂ) x,
      LinearPMap.resolvent_mem_domain
        (S.mem_resolventSet_complexGenerator hS hb (Complex.ofReal_re μ ▸ hμ)) x⟩ := by
  rw [compResolvent_def, LinearPMap.compResolvent_apply]; rfl

/-- `(μ - ω) * ‖C R(μ, A)‖` on `Set.Ioi ω` is bounded above. -/
theorem IsResolventBoundedPerturbation.bddAbove_mul_norm_compResolvent
    (hC : IsResolventBoundedPerturbation hS hb C) :
    BddAbove (Set.range fun μ : Set.Ioi ω ↦
      ((μ : ℝ) - ω) * ‖hC.compResolvent (μ : ℝ) (Set.mem_Ioi.mp μ.2)‖) := by
  rcases (isResolventBoundedPerturbation_iff hS hb C).mp hC with ⟨K, hK0, hK⟩
  refine ⟨K, fun _ ⟨μ, hμ_eq⟩ ↦ hμ_eq ▸ ?_⟩
  have hμ : ω < (μ : ℝ) := Set.mem_Ioi.mp μ.2
  refine (le_div_iff₀' (sub_pos.mpr hμ)).mp
    (ContinuousLinearMap.opNorm_le_bound _ (div_nonneg hK0 (sub_pos.mpr hμ).le) fun x ↦ ?_)
  rw [hC.compResolvent_apply (μ : ℝ) hμ x]; exact hK μ.1 hμ x

end ImplicitBounds

/-- Two-way characterization of `IsResolventBoundedPerturbation` via `BddAbove`. -/
theorem isResolventBoundedPerturbation_iff_bddAbove
    (hS : S.IsComplexLinear) (hb : S.HasGrowthBound ω M)
    (C : (S.complexGenerator hS).domain →ₗ[ℂ] X) :
    IsResolventBoundedPerturbation hS hb C ↔
      ∃ hc : ∀ (μ : ℝ) (hμ : ω < μ), Continuous ((S.complexGenerator hS).compResolventMap
          (LinearPMap.mk (S.complexGenerator hS).domain C) (μ : ℂ)
          (S.mem_resolventSet_complexGenerator hS hb (Complex.ofReal_re μ ▸ hμ)) le_rfl),
        BddAbove (Set.range fun μ : Set.Ioi ω ↦ ((μ : ℝ) - ω) *
          ‖(S.complexGenerator hS).compResolvent (LinearPMap.mk (S.complexGenerator hS).domain C)
            ((μ : ℝ) : ℂ) (S.mem_resolventSet_complexGenerator hS hb
              (Complex.ofReal_re (μ : ℝ) ▸ Set.mem_Ioi.mp μ.2))
            le_rfl (hc μ.1 (Set.mem_Ioi.mp μ.2))‖) := by
  refine ⟨fun hC ↦ ⟨hC.continuous_compResolventMap, hC.bddAbove_mul_norm_compResolvent⟩, ?_⟩
  rintro ⟨hc, K₀, hK₀⟩; refine ⟨max K₀ 0, le_max_right K₀ 0, fun μ hμ x ↦ ?_⟩
  let hmem := S.mem_resolventSet_complexGenerator hS hb (Complex.ofReal_re μ ▸ hμ)
  let L := (S.complexGenerator hS).compResolvent (LinearPMap.mk (S.complexGenerator hS).domain C)
    (μ : ℂ) hmem le_rfl (hc μ hμ)
  have hLx : L x = C ⟨LinearPMap.resolvent (S.complexGenerator hS) (μ : ℂ) x,
      LinearPMap.resolvent_mem_domain hmem x⟩ := by rw [LinearPMap.compResolvent_apply]; rfl
  rw [← hLx]; exact (L.le_opNorm x).trans (mul_le_mul_of_nonneg_right
    ((le_div_iff₀' (sub_pos.mpr hμ)).mpr ((hK₀ ⟨⟨μ, hμ⟩, rfl⟩).trans (le_max_left K₀ 0)))
    (norm_nonneg x))

/-- `ℝ≥0∞`-supremum characterization of `IsResolventBoundedPerturbation`. -/
theorem isResolventBoundedPerturbation_iff_iSup_lt_top
    (hS : S.IsComplexLinear) (hb : S.HasGrowthBound ω M)
    (C : (S.complexGenerator hS).domain →ₗ[ℂ] X) :
    IsResolventBoundedPerturbation hS hb C ↔
      ∃ hc : ∀ (μ : ℝ) (hμ : ω < μ), Continuous ((S.complexGenerator hS).compResolventMap
          (LinearPMap.mk (S.complexGenerator hS).domain C) (μ : ℂ)
          (S.mem_resolventSet_complexGenerator hS hb (Complex.ofReal_re μ ▸ hμ)) le_rfl),
        (⨆ μ : Set.Ioi ω, ENNReal.ofReal ‖(((μ : ℝ) - ω : ℂ) •
          (S.complexGenerator hS).compResolvent (LinearPMap.mk (S.complexGenerator hS).domain C)
            ((μ : ℝ) : ℂ) (S.mem_resolventSet_complexGenerator hS hb
              (Complex.ofReal_re (μ : ℝ) ▸ Set.mem_Ioi.mp μ.2))
            le_rfl (hc μ.1 (Set.mem_Ioi.mp μ.2)))‖) < ⊤ := by
  rw [isResolventBoundedPerturbation_iff_bddAbove]
  refine exists_congr fun hc ↦ ⟨fun ⟨K, hK⟩ ↦ ?_, fun hlt ↦ ?_⟩
  · refine (iSup_le (a := ENNReal.ofReal (max K 0)) fun μ ↦
      ENNReal.ofReal_le_ofReal ?_).trans_lt ENNReal.ofReal_lt_top
    rw [norm_sub_smul_eq_mul_norm (Set.mem_Ioi.mp μ.2)]
    exact (hK ⟨μ, rfl⟩).trans (le_max_left K 0)
  · let f : Set.Ioi ω → ℝ≥0∞ := fun μ ↦ ENNReal.ofReal ‖(((μ : ℝ) - ω : ℂ) •
      (S.complexGenerator hS).compResolvent (LinearPMap.mk (S.complexGenerator hS).domain C)
        ((μ : ℝ) : ℂ) _ le_rfl (hc μ.1 (Set.mem_Ioi.mp μ.2)))‖
    refine ⟨(⨆ μ, f μ).toReal, fun _ ⟨μ, hμ_eq⟩ ↦ hμ_eq ▸ ?_⟩; dsimp only
    rw [← norm_sub_smul_eq_mul_norm (Set.mem_Ioi.mp μ.2), ← ENNReal.toReal_ofReal (norm_nonneg _)]
    exact ENNReal.toReal_mono hlt.ne (le_iSup f μ)

/-- The `ℂ`-submodule `𝒢ℒ_A(X)` of all resolvent-bounded operators on `D(A)`. -/
def resolventBoundedSubmodule (hS : S.IsComplexLinear) (hb : S.HasGrowthBound ω M) :
    Submodule ℂ ((S.complexGenerator hS).domain →ₗ[ℂ] X) where
  carrier := {C | IsResolventBoundedPerturbation hS hb C}
  zero_mem' := ⟨0, le_rfl, fun _ _ _ ↦ by simp⟩
  add_mem' := fun ⟨K₁, hK₁0, hK₁⟩ ⟨K₂, hK₂0, hK₂⟩ ↦ ⟨K₁ + K₂, add_nonneg hK₁0 hK₂0, fun μ hμ x ↦
    (norm_add_le _ _).trans ((add_le_add (hK₁ μ hμ x) (hK₂ μ hμ x)).trans_eq (by ring))⟩
  smul_mem' c := fun ⟨K, hK0, hK⟩ ↦ ⟨‖c‖ * K, mul_nonneg (norm_nonneg c) hK0, fun μ hμ x ↦ by
    rw [LinearMap.smul_apply, norm_smul]
    exact (mul_le_mul_of_nonneg_left (hK μ hμ x) (norm_nonneg c)).trans_eq (by ring)⟩

/-- Unfolding characterization of the carrier of `resolventBoundedSubmodule`. -/
theorem resolventBoundedSubmodule_def (hS : S.IsComplexLinear) (hb : S.HasGrowthBound ω M) :
    (resolventBoundedSubmodule hS hb : Set ((S.complexGenerator hS).domain →ₗ[ℂ] X)) =
      {C | IsResolventBoundedPerturbation hS hb C} := by rfl

@[simp, grind =]
theorem mem_resolventBoundedSubmodule (hS : S.IsComplexLinear) (hb : S.HasGrowthBound ω M)
    (C : (S.complexGenerator hS).domain →ₗ[ℂ] X) :
    C ∈ resolventBoundedSubmodule hS hb ↔ IsResolventBoundedPerturbation hS hb C := Iff.rfl

end ResolventBoundedPredicate

section ResolventBoundedNorm

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  {S : StronglyContinuousSemigroup X} {ω M : ℝ}
  {hS : S.IsComplexLinear} {hb : S.HasGrowthBound ω M}

/-- Membership witness of `C : resolventBoundedSubmodule hS hb` typed as
`IsResolventBoundedPerturbation hS hb C.1`. -/
theorem isResolventBoundedPerturbation_coe (C : resolventBoundedSubmodule hS hb) :
    IsResolventBoundedPerturbation hS hb C.1 := (mem_resolventBoundedSubmodule hS hb C.1).mp C.2

/-- The norm `‖C‖ = M⁻¹ * ⨆ μ : Set.Ioi ω, ‖((μ - ω : ℂ) • C R(μ, A))‖` on `𝒢ℒ_A(X)`. -/
instance instNormResolventBoundedSubmodule : Norm ↥(resolventBoundedSubmodule hS hb) where
  norm C := M⁻¹ * ⨆ μ : Set.Ioi ω, ‖(((μ : ℝ) - ω : ℂ) •
    (isResolventBoundedPerturbation_coe C).compResolvent (μ : ℝ) (Set.mem_Ioi.mp μ.2))‖

/-- Unfolding formula for the norm on `↥(resolventBoundedSubmodule hS hb)`. -/
theorem resolventBoundedSubmodule_norm_def (C : resolventBoundedSubmodule hS hb) :
    ‖C‖ = M⁻¹ * ⨆ μ : Set.Ioi ω, ‖(((μ : ℝ) - ω : ℂ) •
      (isResolventBoundedPerturbation_coe C).compResolvent (μ : ℝ) (Set.mem_Ioi.mp μ.2))‖ := by rfl

/-- Real-scalar supremum form `‖C‖ = M⁻¹ * ⨆ μ : Set.Ioi ω, (μ - ω) * ‖C R(μ, A)‖`. -/
theorem resolventBoundedSubmodule_norm_eq_inv_mul_iSup (C : resolventBoundedSubmodule hS hb) :
    ‖C‖ = M⁻¹ * ⨆ μ : Set.Ioi ω, ((μ : ℝ) - ω) *
      ‖(isResolventBoundedPerturbation_coe C).compResolvent (μ : ℝ) (Set.mem_Ioi.mp μ.2)‖ := by
  rw [resolventBoundedSubmodule_norm_def]; congr 1
  exact iSup_congr fun μ ↦ norm_sub_smul_eq_mul_norm (Set.mem_Ioi.mp μ.2) _

/-- Weighted resolvent-composition bound `(μ - ω) * ‖C R(μ, A)‖ ≤ M * ‖C‖` for `μ > ω`. -/
theorem mul_norm_compResolvent_le (C : resolventBoundedSubmodule hS hb) {μ : ℝ} (hμ : ω < μ) :
    (μ - ω) * ‖(isResolventBoundedPerturbation_coe C).compResolvent μ hμ‖ ≤ M * ‖C‖ := by
  have hM : 0 < M := zero_lt_one.trans_le hb.one_le
  rw [resolventBoundedSubmodule_norm_eq_inv_mul_iSup, ← mul_assoc, mul_inv_cancel₀ hM.ne', one_mul]
  exact le_ciSup (isResolventBoundedPerturbation_coe C).bddAbove_mul_norm_compResolvent ⟨μ, hμ⟩

/-- Resolvent-composition operator-norm bound `‖C R(μ, A)‖ ≤ M * ‖C‖ / (μ - ω)` for `μ > ω`. -/
theorem norm_compResolvent_le_mul_norm_div (C : resolventBoundedSubmodule hS hb) {μ : ℝ}
    (hμ : ω < μ) :
    ‖(isResolventBoundedPerturbation_coe C).compResolvent μ hμ‖ ≤ M * ‖C‖ / (μ - ω) :=
  (le_div_iff₀' (sub_pos.mpr hμ)).mpr (mul_norm_compResolvent_le C hμ)

/-- Upper-bound characterization `‖C‖ ≤ r ↔ ∀ μ > ω, (μ - ω) * ‖C R(μ, A)‖ ≤ M * r`. -/
theorem norm_resolventBoundedSubmodule_le_iff (C : resolventBoundedSubmodule hS hb) {r : ℝ} :
    ‖C‖ ≤ r ↔ ∀ (μ : ℝ) (hμ : ω < μ),
      (μ - ω) * ‖(isResolventBoundedPerturbation_coe C).compResolvent μ hμ‖ ≤ M * r := by
  have hM : 0 < M := zero_lt_one.trans_le hb.one_le
  have : Nonempty (Set.Ioi ω) := ⟨⟨ω + 1, lt_add_one ω⟩⟩
  refine ⟨fun h μ hμ ↦ (mul_norm_compResolvent_le C hμ).trans (mul_le_mul_of_nonneg_left h hM.le),
    fun h ↦ ?_⟩
  rw [resolventBoundedSubmodule_norm_eq_inv_mul_iSup]
  exact (mul_le_mul_of_nonneg_left (ciSup_le fun (μ : Set.Ioi ω) ↦ h μ.1 (Set.mem_Ioi.mp μ.2))
    (inv_nonneg.mpr hM.le)).trans_eq (inv_mul_cancel_left₀ hM.ne' r)

/-- Verification of the complex normed-space axioms on `↥(resolventBoundedSubmodule hS hb)`. -/
theorem resolventBoundedSubmodule_core (hS : S.IsComplexLinear) (hb : S.HasGrowthBound ω M) :
    NormedSpace.Core ℂ ↥(resolventBoundedSubmodule hS hb) where
  norm_nonneg C := by
    rw [resolventBoundedSubmodule_norm_eq_inv_mul_iSup]
    exact mul_nonneg (inv_nonneg.mpr (zero_le_one.trans hb.one_le))
      ((mul_nonneg (sub_pos.mpr (lt_add_one ω)).le (norm_nonneg _)).trans
        (le_ciSup (isResolventBoundedPerturbation_coe C).bddAbove_mul_norm_compResolvent
          ⟨ω + 1, lt_add_one ω⟩))
  norm_smul c C := by
    have hsmul_le (a : ℂ) (D : resolventBoundedSubmodule hS hb) : ‖a • D‖ ≤ ‖a‖ * ‖D‖ := by
      refine (norm_resolventBoundedSubmodule_le_iff (a • D)).mpr fun μ hμ ↦ ?_
      have h1 : (isResolventBoundedPerturbation_coe (a • D)).compResolvent μ hμ =
          a • (isResolventBoundedPerturbation_coe D).compResolvent μ hμ := by ext x; simp
      rw [h1, norm_smul]
      exact (by ring : (μ - ω) * (‖a‖ * _) = ‖a‖ * ((μ - ω) * _)).trans_le
        ((mul_le_mul_of_nonneg_left (mul_norm_compResolvent_le D hμ) (norm_nonneg a)).trans_eq
          (by ring))
    refine le_antisymm (hsmul_le c C) ?_
    rcases eq_or_ne c 0 with rfl | hc
    · rw [norm_zero, zero_mul, zero_smul, resolventBoundedSubmodule_norm_eq_inv_mul_iSup]
      exact mul_nonneg (inv_nonneg.mpr (zero_le_one.trans hb.one_le))
        ((mul_nonneg (sub_pos.mpr (lt_add_one ω)).le (norm_nonneg _)).trans
          (le_ciSup (isResolventBoundedPerturbation_coe 0).bddAbove_mul_norm_compResolvent
            ⟨ω + 1, lt_add_one ω⟩))
    · calc ‖c‖ * ‖C‖ = ‖c‖ * ‖c⁻¹ • (c • C)‖ := by rw [inv_smul_smul₀ hc]
        _ ≤ ‖c‖ * (‖c⁻¹‖ * ‖c • C‖) := mul_le_mul_of_nonneg_left (hsmul_le c⁻¹ _) (norm_nonneg c)
        _ = ‖c • C‖ := by rw [norm_inv, mul_inv_cancel_left₀ (norm_ne_zero_iff.mpr hc)]
  norm_triangle C₁ C₂ := by
    refine (norm_resolventBoundedSubmodule_le_iff (C₁ + C₂)).mpr fun μ hμ ↦ ?_
    have hadd : (isResolventBoundedPerturbation_coe (C₁ + C₂)).compResolvent μ hμ =
        (isResolventBoundedPerturbation_coe C₁).compResolvent μ hμ +
          (isResolventBoundedPerturbation_coe C₂).compResolvent μ hμ := by ext x; simp
    rw [hadd]
    exact (mul_le_mul_of_nonneg_left (norm_add_le _ _) (sub_pos.mpr hμ).le).trans
      (by linarith [mul_norm_compResolvent_le C₁ hμ, mul_norm_compResolvent_le C₂ hμ])
  norm_eq_zero_iff C := by
    have : Nonempty (Set.Ioi ω) := ⟨⟨ω + 1, lt_add_one ω⟩⟩
    refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
    · have hμ : ω < ω + 1 := lt_add_one ω
      have hle := mul_norm_compResolvent_le C hμ
      rw [h0, mul_zero, add_sub_cancel_left, one_mul] at hle
      have hCR : (isResolventBoundedPerturbation_coe C).compResolvent (ω + 1) hμ = 0 :=
        norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
      apply Subtype.ext; ext y
      have hmem := S.mem_resolventSet_complexGenerator hS hb (Complex.ofReal_re (ω + 1) ▸ hμ)
      set x : X := ((ω + 1 : ℝ) : ℂ) • (y : X) - S.complexGenerator hS y
      have hsub : (⟨LinearPMap.resolvent (S.complexGenerator hS) ((ω + 1 : ℝ) : ℂ) x,
          LinearPMap.resolvent_mem_domain hmem x⟩ : (S.complexGenerator hS).domain) = y :=
        Subtype.ext ((S.complexGenerator hS).resolvent_smul_sub_apply hmem y)
      calc C.1 y = (isResolventBoundedPerturbation_coe C).compResolvent (ω + 1) hμ x := by
            rw [IsResolventBoundedPerturbation.compResolvent_apply, hsub]
        _ = 0 := by rw [hCR, zero_apply]
    · subst h0; rw [resolventBoundedSubmodule_norm_def]
      have h0' (μ : Set.Ioi ω) :
          (isResolventBoundedPerturbation_coe (0 : resolventBoundedSubmodule hS hb)).compResolvent
            (μ : ℝ) (Set.mem_Ioi.mp μ.2) = 0 := by
        ext x; rw [IsResolventBoundedPerturbation.compResolvent_apply, Submodule.coe_zero,
          LinearMap.zero_apply, zero_apply]
      simp only [h0', smul_zero, norm_zero, ciSup_const, mul_zero]

/-- `↥(resolventBoundedSubmodule hS hb)` (`𝒢ℒ_A(X)`) is a normed additive commutative group. -/
instance instNormedAddCommGroupResolventBoundedSubmodule :
    NormedAddCommGroup ↥(resolventBoundedSubmodule hS hb) :=
  NormedAddCommGroup.ofCore (resolventBoundedSubmodule_core hS hb)

/-- `↥(resolventBoundedSubmodule hS hb)` (`𝒢ℒ_A(X)`) is a complex normed space. -/
instance instNormedSpaceResolventBoundedSubmodule :
    NormedSpace ℂ ↥(resolventBoundedSubmodule hS hb) :=
  NormedSpace.ofCore (resolventBoundedSubmodule_core hS hb)

end ResolventBoundedNorm

/-! ### Section 2: Contractive embedding of `X →L[ℂ] X` and authentic witnesses -/

section EmbeddingCLM

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  {S : StronglyContinuousSemigroup X} {ω M : ℝ}
  (hS : S.IsComplexLinear) (hb : S.HasGrowthBound ω M)

/-- Restricting `B : X →L[ℂ] X` to `(S.complexGenerator hS).domain` is resolvent-bounded. -/
theorem isResolventBoundedPerturbation_domRestrict (B : X →L[ℂ] X) :
    IsResolventBoundedPerturbation hS hb
      (B.toLinearMap.domRestrict (S.complexGenerator hS).domain) := by
  refine ⟨M * ‖B‖, mul_nonneg (zero_le_one.trans hb.one_le) (norm_nonneg B), fun μ hμ x ↦ ?_⟩
  have hR : ‖LinearPMap.resolvent (S.complexGenerator hS) (μ : ℂ)‖ ≤ M / (μ - ω) := by
    have h0 := S.norm_resolvent_complexGenerator_le hS hb (lambda := (μ : ℂ))
      (Complex.ofReal_re μ ▸ hμ)
    rwa [Complex.ofReal_re] at h0
  exact ((B.le_opNorm _).trans (mul_le_mul_of_nonneg_left
    (((LinearPMap.resolvent _ _).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right hR (norm_nonneg x))) (norm_nonneg B))).trans_eq (by ring)

/-- Unbundled `ℂ`-linear map restricting `B : X →L[ℂ] X` into `𝒢ℒ_A(X)`. -/
def ofCLMLinear : (X →L[ℂ] X) →ₗ[ℂ] ↥(resolventBoundedSubmodule hS hb) where
  toFun B := ⟨B.toLinearMap.domRestrict (S.complexGenerator hS).domain,
    isResolventBoundedPerturbation_domRestrict hS hb B⟩
  map_add' _ _ := Subtype.ext (LinearMap.ext fun _ ↦ rfl)
  map_smul' _ _ := Subtype.ext (LinearMap.ext fun _ ↦ rfl)

/-- Unfolding equation for `ofCLMLinear`. -/
theorem ofCLMLinear_def (B : X →L[ℂ] X) :
    (ofCLMLinear hS hb B : (S.complexGenerator hS).domain →ₗ[ℂ] X) =
      B.toLinearMap.domRestrict (S.complexGenerator hS).domain := by rfl

@[simp, grind =]
theorem ofCLMLinear_apply (B : X →L[ℂ] X) (x : (S.complexGenerator hS).domain) :
    ((ofCLMLinear hS hb B : resolventBoundedSubmodule hS hb) :
      (S.complexGenerator hS).domain →ₗ[ℂ] X) x = B x := by rfl

/-- Restricting `B : X →L[ℂ] X` satisfies `‖ofCLMLinear hS hb B‖ ≤ ‖B‖`. -/
theorem norm_ofCLMLinear_le (B : X →L[ℂ] X) : ‖ofCLMLinear hS hb B‖ ≤ ‖B‖ := by
  refine (norm_resolventBoundedSubmodule_le_iff (ofCLMLinear hS hb B)).mpr fun μ hμ ↦ ?_
  have hcomp : (isResolventBoundedPerturbation_coe (ofCLMLinear hS hb B)).compResolvent μ hμ =
      B * LinearPMap.resolvent (S.complexGenerator hS) (μ : ℂ) := by
    ext x; rw [IsResolventBoundedPerturbation.compResolvent_apply]; rfl
  have hR : ‖LinearPMap.resolvent (S.complexGenerator hS) (μ : ℂ)‖ ≤ M / (μ - ω) := by
    have h0 := S.norm_resolvent_complexGenerator_le hS hb (lambda := (μ : ℂ))
      (Complex.ofReal_re μ ▸ hμ)
    rwa [Complex.ofReal_re] at h0
  have hsub : 0 < μ - ω := sub_pos.mpr hμ
  rw [hcomp]
  exact (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_left hR (norm_nonneg B))) hsub.le).trans_eq (by field_simp [hsub.ne'])

/-- Bundled continuous `ℂ`-linear embedding into `↥(resolventBoundedSubmodule hS hb)`. -/
def ofCLM : (X →L[ℂ] X) →L[ℂ] ↥(resolventBoundedSubmodule hS hb) :=
  (ofCLMLinear hS hb).mkContinuous 1 fun B ↦ by
    simpa only [one_mul] using norm_ofCLMLinear_le hS hb B

/-- Unfolding equation for `ofCLM`. -/
theorem ofCLM_def : ofCLM hS hb = (ofCLMLinear hS hb).mkContinuous 1
    (fun B ↦ by simpa only [one_mul] using norm_ofCLMLinear_le hS hb B) := by rfl

@[simp, grind =]
theorem ofCLM_apply (B : X →L[ℂ] X) (x : (S.complexGenerator hS).domain) :
    ((ofCLM hS hb B : resolventBoundedSubmodule hS hb) :
      (S.complexGenerator hS).domain →ₗ[ℂ] X) x = B x := by
  rw [ofCLM_def, LinearMap.mkContinuous_apply, ofCLMLinear_apply]

/-- Operator-norm bound `‖ofCLM hS hb‖ ≤ 1`. -/
theorem norm_ofCLM_le_one : ‖ofCLM hS hb‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Pointwise norm contraction `‖ofCLM hS hb B‖ ≤ ‖B‖` for every `B : X →L[ℂ] X`. -/
theorem norm_ofCLM_apply_le (B : X →L[ℂ] X) : ‖ofCLM hS hb B‖ ≤ ‖B‖ := by
  rw [ofCLM_def, LinearMap.mkContinuous_apply]; exact norm_ofCLMLinear_le hS hb B

/-- Because `(S.complexGenerator hS).domain` is dense in `X`, `ofCLM hS hb` is injective. -/
theorem injective_ofCLM : Function.Injective (ofCLM hS hb) := fun B₁ B₂ h ↦
  ContinuousLinearMap.ext fun x ↦ closure_minimal (fun y hy ↦ by
      simpa only [Set.mem_ofPred_eq, ofCLM_apply] using
        congrArg (fun C : resolventBoundedSubmodule hS hb ↦ C.1 ⟨y, hy⟩) h)
    (isClosed_eq B₁.continuous B₂.continuous)
    (S.complexGenerator_domain hS ▸ S.dense_complexDomain hS x)

/-- On any nontrivial complex Banach space `X`, `ofCLM hS hb 1 ≠ 0`. -/
theorem ofCLM_one_ne_zero [Nontrivial X] : ofCLM hS hb 1 ≠ 0 := fun h0 ↦ by
  rw [← (ofCLM hS hb).map_zero] at h0
  obtain ⟨x, hx⟩ := exists_ne (0 : X)
  exact hx (by simpa using DFunLike.congr_fun (injective_ofCLM hS hb h0) x)

end EmbeddingCLM

section NegativeWitnessLp

private lemma lpComplexNatOp_bound (t : ℝ≥0) (n : ℕ) :
    ‖(Real.exp (-((t : ℝ) * ((n : ℝ) + 1))) : ℂ) • ContinuousLinearMap.id ℂ ℂ‖ ≤ 1 := by
  rw [norm_smul, ContinuousLinearMap.norm_id, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_nonneg _)]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))

private def lpComplexNatOp (t : ℝ≥0) : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  lp.mapCLM 2 (fun n : ℕ ↦ (Real.exp (-((t : ℝ) * ((n : ℝ) + 1))) : ℂ) • ContinuousLinearMap.id ℂ ℂ)
    zero_le_one (lpComplexNatOp_bound t)

@[simp]
private lemma lpComplexNatOp_apply (t : ℝ≥0) (x : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    lpComplexNatOp t x n = (Real.exp (-((t : ℝ) * ((n : ℝ) + 1))) : ℂ) * x n := by
  simp [lpComplexNatOp]

private lemma lpComplexNatOp_single (t : ℝ≥0) (n : ℕ) (a : ℂ) :
    lpComplexNatOp t (lp.single 2 n a) =
      lp.single 2 n ((Real.exp (-((t : ℝ) * ((n : ℝ) + 1))) : ℂ) * a) := by
  ext j; by_cases h : j = n <;> simp [lpComplexNatOp_apply, lp.single_apply, h]

/-- Complex-linear diagonal multiplication contraction semigroup on `lp (fun _ : ℕ ↦ ℂ) 2` acting
coordinatewise by `(t, x) ↦ (n ↦ exp (-t * (n + 1)) * x n)`. -/
def lpComplexNatSemigroup : ContractionSemigroup (lp (fun _ : ℕ ↦ ℂ) 2) where
  toFun t := (lpComplexNatOp t).restrictScalars ℝ
  map_zero' := by ext x n; simp
  map_add' s t := by
    ext x n; simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
      lpComplexNatOp_apply, NNReal.coe_add]
    rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]; congr 3; ring
  continuousAt_zero' x := by
    have hD : Dense {y : lp (fun _ : ℕ ↦ ℂ) 2 |
        ∃ (s : Finset ℕ) (a : ℕ → ℂ), y = ∑ i ∈ s, lp.single 2 i (a i)} := fun y ↦
      mem_closure_of_tendsto (lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ∞) y)
        (Eventually.of_forall fun s ↦ ⟨s, y, rfl⟩)
    have h0 : (lpComplexNatOp 0).restrictScalars ℝ = ContinuousLinearMap.id ℝ _ := by ext z i; simp
    have hnorm (t : ℝ≥0) : ‖(lpComplexNatOp t).restrictScalars ℝ‖ ≤ 1 := by
      rw [ContinuousLinearMap.norm_restrictScalars]
      exact lp.norm_mapCLM_le 2 _ zero_le_one (lpComplexNatOp_bound t)
    rw [ContinuousAt, h0]
    apply ContinuousLinearMap.tendsto_apply_of_dense hD (Eventually.of_forall hnorm) _ x
    rintro y ⟨s, a, rfl⟩; simp_rw [map_sum]
    have hsingle (i : ℕ) (c : ℂ) :
        ContinuousAt (fun t : ℝ≥0 ↦ lpComplexNatOp t (lp.single 2 i c)) 0 := by
      simp_rw [lpComplexNatOp_single]
      exact (lp.singleContinuousLinearMap ℂ (fun _ : ℕ ↦ ℂ) 2 i).continuous.continuousAt.comp
        (by fun_prop)
    simpa only [h0, ContinuousLinearMap.id_apply, ContinuousLinearMap.coe_restrictScalars',
      lpComplexNatOp_single, NNReal.coe_zero, zero_mul, neg_zero, Real.exp_zero,
      Complex.ofReal_one, one_mul] using tendsto_finsetSum s fun i _ ↦ (hsingle i (a i)).tendsto
  contracting t := by
    rw [ContinuousLinearMap.norm_restrictScalars]
    exact lp.norm_mapCLM_le 2 _ zero_le_one (lpComplexNatOp_bound t)

/-- Coordinatewise unfolding equation for `lpComplexNatSemigroup`. -/
theorem lpComplexNatSemigroup_def (t : ℝ≥0) (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    ⇑(lpComplexNatSemigroup t x) =
      fun n : ℕ ↦ (Real.exp (-((t : ℝ) * ((n : ℝ) + 1))) : ℂ) * x n :=
  funext fun n ↦ lpComplexNatOp_apply t x n

@[simp, grind =]
theorem lpComplexNatSemigroup_apply_apply_apply (t : ℝ≥0) (x : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) :
    lpComplexNatSemigroup t x n = (Real.exp (-((t : ℝ) * ((n : ℝ) + 1))) : ℂ) * x n :=
  lpComplexNatOp_apply t x n

/-- `lpComplexNatSemigroup` commutes with complex scalar multiplication. -/
theorem lpComplexNatSemigroup_isComplexLinear :
    lpComplexNatSemigroup.toStronglyContinuousSemigroup.IsComplexLinear :=
  StronglyContinuousSemigroup.isComplexLinear_iff _ |>.mpr fun t z x ↦
    (lpComplexNatOp t).map_smul z x

/-- Non-tautology witness on `lp (fun _ : ℕ ↦ ℂ) 2`: the unbounded diagonal generator of
`lpComplexNatSemigroup` does **not** satisfy `IsResolventBoundedPerturbation`. -/
theorem not_isResolventBoundedPerturbation_lpComplexNatSemigroup :
    ¬ IsResolventBoundedPerturbation lpComplexNatSemigroup_isComplexLinear
        lpComplexNatSemigroup.hasGrowthBound
        (lpComplexNatSemigroup.toStronglyContinuousSemigroup.complexGenerator
          lpComplexNatSemigroup_isComplexLinear).toFun := by
  let S := lpComplexNatSemigroup.toStronglyContinuousSemigroup
  let hS := lpComplexNatSemigroup_isComplexLinear; let hb := lpComplexNatSemigroup.hasGrowthBound
  let A := S.complexGenerator hS; rintro ⟨K, hK0, hK⟩
  set μ : ℝ := 2 * K + 2; have hμ : 0 < μ := by dsimp only [μ]; linarith
  set n : ℕ := ⌈μ⌉₊; have hn_ge : μ ≤ (n : ℝ) + 1 := by linarith [Nat.le_ceil μ]
  let e : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 n 1
  have he_norm : ‖e‖ = 1 := by
    dsimp only [e]; rw [lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_one]
  have he_tendsto : Tendsto (fun t : ℝ ↦ (1 / t) • (S.realOperator t e - e)) (𝓝[>] (0 : ℝ))
      (𝓝 ((-((n : ℝ) + 1) : ℝ) • e)) := by
    have hderiv : HasDerivAt (fun x : ℝ ↦ Real.exp (-(x * ((n : ℝ) + 1)))) (-((n : ℝ) + 1)) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).mul_const ((n : ℝ) + 1)).neg).exp
    have hslope0 : Tendsto (fun t : ℝ ↦ t⁻¹ * (Real.exp (-(t * ((n : ℝ) + 1))) - 1))
        (𝓝[>] (0 : ℝ)) (𝓝 (-((n : ℝ) + 1))) := by
      simpa only [zero_add, zero_mul, neg_zero, Real.exp_zero, smul_eq_mul] using
        (hasDerivAt_iff_tendsto_slope_zero.mp hderiv).mono_left
          (nhdsWithin_mono (0 : ℝ) fun _ (ht : _ ∈ Set.Ioi (0 : ℝ)) ↦ ne_of_gt (Set.mem_Ioi.mp ht))
    refine (hslope0.smul_const e).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < t := Set.mem_Ioi.mp ht
    have hSe : S t.toNNReal e = (Real.exp (-(t * ((n : ℝ) + 1))) : ℝ) • e := by
      ext k; rw [ContractionSemigroup.toStronglyContinuousSemigroup_apply,
        lpComplexNatSemigroup_apply_apply_apply, Real.coe_toNNReal t ht'.le, lp.coeFn_smul,
        Pi.smul_apply, RCLike.real_smul_eq_coe_smul (K := ℂ), smul_eq_mul]
      by_cases hk : k = n <;> simp [e, lp.single_apply, hk]
    rw [← Real.coe_toNNReal t ht'.le, S.realOperator_coe, hSe, Real.coe_toNNReal t ht'.le,
      mul_sub, mul_one, sub_smul, one_div, smul_sub, smul_smul]
  have he_dom : e ∈ S.domain := S.mem_domain_iff_tendsto e |>.mpr ⟨_, he_tendsto⟩
  have he_Adom : e ∈ A.domain := by rwa [S.complexGenerator_domain hS, S.mem_complexDomain_iff hS]
  have hAe : A ⟨e, he_Adom⟩ = (-(((n : ℝ) + 1 : ℝ) : ℂ)) • e :=
    (S.complexGenerator_apply hS ⟨e, he_Adom⟩).trans <|
      (S.generator_eq_of_tendsto he_dom he_tendsto).trans <| by
        ext k; simp [RCLike.real_smul_eq_coe_smul (K := ℂ)]
  have hmem := S.mem_resolventSet_complexGenerator hS hb (Complex.ofReal_re μ ▸ hμ)
  have hden_pos : 0 < μ + ((n : ℝ) + 1) := by positivity
  have hden_c : ((μ + ((n : ℝ) + 1) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hden_pos.ne'
  have hRe : LinearPMap.resolvent A (μ : ℂ) e = (((μ + ((n : ℝ) + 1))⁻¹ : ℝ) : ℂ) • e := by
    have h1 := A.resolvent_smul_sub_apply hmem ⟨e, he_Adom⟩
    have hsub : (μ : ℂ) • e - A ⟨e, he_Adom⟩ = ((μ + ((n : ℝ) + 1) : ℝ) : ℂ) • e := by
      rw [hAe, ← sub_smul]; congr 1; push_cast; ring
    rw [hsub, ContinuousLinearMap.map_smul] at h1
    rw [← one_smul ℂ (LinearPMap.resolvent A (μ : ℂ) e), ← inv_mul_cancel₀ hden_c,
      ← Complex.ofReal_inv, ← smul_smul, h1]
  have hARe : A.toFun ⟨LinearPMap.resolvent A (μ : ℂ) e, LinearPMap.resolvent_mem_domain hmem e⟩ =
      ((-(((n : ℝ) + 1) / (μ + ((n : ℝ) + 1))) : ℝ) : ℂ) • e := by
    have h2 : A.toFun ⟨LinearPMap.resolvent A (μ : ℂ) e, LinearPMap.resolvent_mem_domain hmem e⟩ =
        (μ : ℂ) • LinearPMap.resolvent A (μ : ℂ) e - e :=
      eq_sub_of_add_eq' (sub_eq_iff_eq_add.mp (A.smul_sub_apply_resolvent hmem e)).symm
    rw [h2, hRe, smul_smul]
    calc ((μ : ℂ) * (((μ + ((n : ℝ) + 1))⁻¹ : ℝ) : ℂ)) • e - e
        = ((μ : ℂ) * (((μ + ((n : ℝ) + 1))⁻¹ : ℝ) : ℂ) - 1) • e := by rw [sub_smul, one_smul]
      _ = ((-(((n : ℝ) + 1) / (μ + ((n : ℝ) + 1))) : ℝ) : ℂ) • e := by
          congr 1; rw [← Complex.ofReal_one, ← Complex.ofReal_mul, ← Complex.ofReal_sub]
          congr 1; field_simp [hden_pos.ne']; ring
  have hbound := hK μ hμ e
  rw [hARe, norm_smul, he_norm, mul_one, mul_one, sub_zero, Complex.norm_real, Real.norm_eq_abs,
    abs_neg, abs_of_pos (by positivity)] at hbound
  have hrat : (1 : ℝ) / 2 ≤ ((n : ℝ) + 1) / (μ + ((n : ℝ) + 1)) := by
    rw [div_le_div_iff₀ zero_lt_two hden_pos]; linarith
  have hlow : μ / 2 ≤ K := (by ring : μ / 2 = μ * (1 / 2)).trans_le
    ((mul_le_mul_of_nonneg_left hrat hμ.le).trans ((le_div_iff₀' hμ).mp hbound))
  dsimp only [μ] at hlow; linarith

end NegativeWitnessLp

end Papers.arxiv_2405_06812

end

end
