module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kristóf Bérczi, Boglárka Gehér, András
   Imolay, László Lovász, Balázs Maga, Tamás Schwarcz, "Matroid products via submodular
   coupling", arXiv:2411.02197, https://arxiv.org/abs/2411.02197, DOI:
   https://doi.org/10.19086/aic.2026.11. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_02197.Defs
public import Papers.arxiv_2411_02197.HelgasonBase

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Submodular and Polymatroid Couplings

This module formalizes the bilinear-slice submodular coupling $b$ and its monotonized
$(k_1 \cdot k_2)$-polymatroid coupling $\varphi(Z) = \min\{b(Z') \mid Z' \supseteq Z\}$ from
Sections 3.1 and 3.2 of Kristóf Bérczi, Boglárka Gehér, András Imolay, László Lovász, Balázs
Maga, and Tamás Schwarcz, *Matroid Products via Submodular Coupling* (`arXiv:2411.02197v3`), under
standard Lean axioms. It publicly re-exports `HelgasonBase` so downstream modules importing
`SubmodularCoupling` have direct access to Helgason's representation, superset monotonization, and
base polyhedron integrality.

## Main declarations

* `submodCouplingB`, `submodCouplingB_empty`, `submodCouplingB_prod`,
  `submodCouplingB_prod_eq_sub`, `submodCouplingB_prod_le`, `submodCouplingB_prod_eq_mul_iff`,
  `isSubmodular_submodCouplingB`, `isCoupling_submodCouplingB`,
  `submodCouplingB_isSubmodular_and_isCoupling`, `exists_submodular_coupling`,
  `exists_int_submodular_coupling`: bilinear-slice submodular couplings and rectangle identities.
* `monotonize_submodCouplingB_prod`, `polymatroidCoupling`, `polymatroidCoupling_prod`,
  `polymatroidCoupling_prod_le`, `polymatroidCoupling_prod_eq_mul_iff`,
  `polymatroidCoupling_empty`, `polymatroidCoupling_singleton_le`,
  `isPolymatroidSetFn_polymatroidCoupling`, `isCoupling_polymatroidCoupling`,
  `isKPolymatroidSetFn_polymatroidCoupling`, `isIntValued_polymatroidCoupling`,
  `exists_kPolymatroid_coupling`, `exists_polymatroid_coupling`: monotonized polymatroid and
  $(k_1 \cdot k_2)$-polymatroid couplings.

## Source correspondence

In `coupling_aic.tex` (`arXiv:2411.02197v3`):
* Section 3.1 (`\label{sec:submod}`), Equation (`\label{eq:submod_coupling}`), Equations
  (`\label{eq:Y1Y2_first}`, `\label{eq:Y1Y2}`), and Theorem 3.1 (`\label{thm:submod}`):
  `submodCouplingB`, `submodCouplingB_prod`, `submodCouplingB_prod_eq_sub`,
  `isSubmodular_submodCouplingB`, `isCoupling_submodCouplingB`,
  `submodCouplingB_isSubmodular_and_isCoupling`, `exists_submodular_coupling`,
  `exists_int_submodular_coupling`.
* Section 3.2 (`\label{sec:polymatroid}`), Claim 3.4 (`\label{cl:b}`), Claim 3.6
  (`\label{cl:varphi_on_product}`), and Theorem 3.3 (`\label{thm:poly}`):
  `submodCouplingB_empty`, `submodCouplingB_prod_le`, `submodCouplingB_prod_eq_mul_iff`,
  `monotonize_submodCouplingB_prod`, `polymatroidCoupling`,
  `isPolymatroidSetFn_polymatroidCoupling`, `isKPolymatroidSetFn_polymatroidCoupling`,
  `exists_kPolymatroid_coupling`, `exists_polymatroid_coupling`.
-/

public section

namespace Papers.arxiv_2411_02197

open Set Function

/-! ### 1. Submodular Couplings -/

section SubmodularCoupling
variable {S₁ S₂ : Type*} [Fintype S₁] [Fintype S₂]

/-- The bilinear-slice set function
$b(Z) = \sum_{e_1 \in S_1} \mu_1(e_1) \varphi_2(\pi_2(Z_{e_1})) +
\sum_{e_2 \in S_2} \mu_2(e_2) \varphi_1(\pi_1(Z^{e_2})) -
\sum_{(e_1, e_2) \in Z} \mu_1(e_1)\mu_2(e_2)$ on $S_1 \times S_2$. -/
noncomputable def submodCouplingB (φ₁ : Set S₁ → ℝ) (φ₂ : Set S₂ → ℝ)
    (μ₁ : S₁ → ℝ) (μ₂ : S₂ → ℝ) (Z : Set (S₁ × S₂)) : ℝ :=
  (∑ e₁ : S₁, μ₁ e₁ * φ₂ (xSlice Z e₁)) +
    (∑ e₂ : S₂, μ₂ e₂ * φ₁ (ySlice Z e₂)) -
    ∑ p : S₁ × S₂, Z.indicator (fun p ↦ μ₁ p.1 * μ₂ p.2) p

lemma submodCouplingB_def (φ₁ : Set S₁ → ℝ) (φ₂ : Set S₂ → ℝ) (μ₁ : S₁ → ℝ) (μ₂ : S₂ → ℝ) :
    submodCouplingB φ₁ φ₂ μ₁ μ₂ = fun Z ↦
      (∑ e₁ : S₁, μ₁ e₁ * φ₂ (xSlice Z e₁)) +
        (∑ e₂ : S₂, μ₂ e₂ * φ₁ (ySlice Z e₂)) -
        ∑ p : S₁ × S₂, Z.indicator (fun p ↦ μ₁ p.1 * μ₂ p.2) p := by rfl

@[simp] lemma submodCouplingB_apply (φ₁ : Set S₁ → ℝ) (φ₂ : Set S₂ → ℝ)
    (μ₁ : S₁ → ℝ) (μ₂ : S₂ → ℝ) (Z : Set (S₁ × S₂)) :
    submodCouplingB φ₁ φ₂ μ₁ μ₂ Z =
      (∑ e₁ : S₁, μ₁ e₁ * φ₂ (xSlice Z e₁)) +
        (∑ e₂ : S₂, μ₂ e₂ * φ₁ (ySlice Z e₂)) -
        ∑ p : S₁ × S₂, Z.indicator (fun p ↦ μ₁ p.1 * μ₂ p.2) p := by rfl

/-- When $\varphi_1(\emptyset) = \varphi_2(\emptyset) = 0$, `submodCouplingB` vanishes at
$\emptyset$. -/
theorem submodCouplingB_empty {φ₁ : Set S₁ → ℝ} {φ₂ : Set S₂ → ℝ}
    (hφ₁0 : φ₁ ∅ = 0) (hφ₂0 : φ₂ ∅ = 0) (μ₁ : S₁ → ℝ) (μ₂ : S₂ → ℝ) :
    submodCouplingB φ₁ φ₂ μ₁ μ₂ ∅ = 0 := by
  simp [hφ₁0, hφ₂0]

private lemma sum_indicator_prod_mul (μ₁ : S₁ → ℝ) (μ₂ : S₂ → ℝ) (Y₁ : Set S₁) (Y₂ : Set S₂) :
    (∑ p : S₁ × S₂, (Y₁ ×ˢ Y₂).indicator (fun p ↦ μ₁ p.1 * μ₂ p.2) p) =
      weightSum μ₁ Y₁ * weightSum μ₂ Y₂ := by
  rw [Fintype.sum_prod_type, weightSum_def, weightSum_def, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun e₁ _ ↦ Finset.sum_congr rfl fun e₂ _ ↦ by
    by_cases h₁ : e₁ ∈ Y₁ <;> by_cases h₂ : e₂ ∈ Y₂ <;> simp [h₁, h₂]

/-- Evaluation of `submodCouplingB` on a Cartesian rectangle $Y_1 \times Y_2$:
$b(Y_1 \times Y_2) = \mu_1(Y_1)\varphi_2(Y_2) + \mu_2(Y_2)\varphi_1(Y_1) -
\mu_1(Y_1)\mu_2(Y_2)$. -/
theorem submodCouplingB_prod {φ₁ : Set S₁ → ℝ} {φ₂ : Set S₂ → ℝ}
    (hφ₁0 : φ₁ ∅ = 0) (hφ₂0 : φ₂ ∅ = 0) (μ₁ : S₁ → ℝ) (μ₂ : S₂ → ℝ)
    (Y₁ : Set S₁) (Y₂ : Set S₂) :
    submodCouplingB φ₁ φ₂ μ₁ μ₂ (Y₁ ×ˢ Y₂) =
      weightSum μ₁ Y₁ * φ₂ Y₂ + weightSum μ₂ Y₂ * φ₁ Y₁ - weightSum μ₁ Y₁ * weightSum μ₂ Y₂ := by
  rw [submodCouplingB_apply, sum_indicator_prod_mul]
  refine congrArg₂ (· - ·) (congrArg₂ (· + ·) ?_ ?_) rfl
  · rw [weightSum_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun e₁ _ ↦ ?_
    by_cases h₁ : e₁ ∈ Y₁
    · simp [h₁, xSlice_prod_of_mem h₁]
    · simp [h₁, xSlice_prod_of_notMem h₁, hφ₂0]
  · rw [weightSum_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun e₂ _ ↦ ?_
    by_cases h₂ : e₂ ∈ Y₂
    · simp [h₂, ySlice_prod_of_mem h₂]
    · simp [h₂, ySlice_prod_of_notMem h₂, hφ₁0]

/-- Factored rectangle identity
$b(Y_1 \times Y_2) = \varphi_1(Y_1)\varphi_2(Y_2) -
(\varphi_1(Y_1) - \mu_1(Y_1))(\varphi_2(Y_2) - \mu_2(Y_2))$. -/
theorem submodCouplingB_prod_eq_sub {φ₁ : Set S₁ → ℝ} {φ₂ : Set S₂ → ℝ}
    (hφ₁0 : φ₁ ∅ = 0) (hφ₂0 : φ₂ ∅ = 0) (μ₁ : S₁ → ℝ) (μ₂ : S₂ → ℝ)
    (Y₁ : Set S₁) (Y₂ : Set S₂) :
    submodCouplingB φ₁ φ₂ μ₁ μ₂ (Y₁ ×ˢ Y₂) =
      φ₁ Y₁ * φ₂ Y₂ - (φ₁ Y₁ - weightSum μ₁ Y₁) * (φ₂ Y₂ - weightSum μ₂ Y₂) := by
  rw [submodCouplingB_prod hφ₁0 hφ₂0]; ring

/-- When $\mu_1 \in B(\varphi_1)$ and $\mu_2 \in B(\varphi_2)$, $b(Y_1 \times Y_2) \le
\varphi_1(Y_1)\varphi_2(Y_2)$ for all $Y_1 \subseteq S_1$ and $Y_2 \subseteq S_2$. -/
theorem submodCouplingB_prod_le {φ₁ : Set S₁ → ℝ} {φ₂ : Set S₂ → ℝ}
    (hφ₁0 : φ₁ ∅ = 0) (hφ₂0 : φ₂ ∅ = 0) {μ₁ : S₁ → ℝ} {μ₂ : S₂ → ℝ}
    (hμ₁ : μ₁ ∈ posBasePolyhedron φ₁) (hμ₂ : μ₂ ∈ posBasePolyhedron φ₂)
    (Y₁ : Set S₁) (Y₂ : Set S₂) :
    submodCouplingB φ₁ φ₂ μ₁ μ₂ (Y₁ ×ˢ Y₂) ≤ φ₁ Y₁ * φ₂ Y₂ := by
  rw [submodCouplingB_prod_eq_sub hφ₁0 hφ₂0]
  have h₁ := sub_nonneg.mpr ((mem_posBasePolyhedron_iff.mp hμ₁).2.2 Y₁)
  have h₂ := sub_nonneg.mpr ((mem_posBasePolyhedron_iff.mp hμ₂).2.2 Y₂)
  linarith [mul_nonneg h₁ h₂]

/-- Equality $b(Y_1 \times Y_2) = \varphi_1(Y_1)\varphi_2(Y_2)$ holds if and only if
$\varphi_1(Y_1) = \mu_1(Y_1)$ or $\varphi_2(Y_2) = \mu_2(Y_2)$. -/
theorem submodCouplingB_prod_eq_mul_iff {φ₁ : Set S₁ → ℝ} {φ₂ : Set S₂ → ℝ}
    (hφ₁0 : φ₁ ∅ = 0) (hφ₂0 : φ₂ ∅ = 0) (μ₁ : S₁ → ℝ) (μ₂ : S₂ → ℝ)
    (Y₁ : Set S₁) (Y₂ : Set S₂) :
    submodCouplingB φ₁ φ₂ μ₁ μ₂ (Y₁ ×ˢ Y₂) = φ₁ Y₁ * φ₂ Y₂ ↔
      φ₁ Y₁ = weightSum μ₁ Y₁ ∨ φ₂ Y₂ = weightSum μ₂ Y₂ := by
  rw [submodCouplingB_prod_eq_sub hφ₁0 hφ₂0, sub_eq_self, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- If $\varphi_1(Y_1) = \mu_1(Y_1)$ or $\varphi_2(Y_2) = \mu_2(Y_2)$, then
$b(Y_1 \times Y_2) = \varphi_1(Y_1)\varphi_2(Y_2)$. -/
theorem submodCouplingB_prod_eq_mul_of_eq {φ₁ : Set S₁ → ℝ} {φ₂ : Set S₂ → ℝ}
    (hφ₁0 : φ₁ ∅ = 0) (hφ₂0 : φ₂ ∅ = 0) (μ₁ : S₁ → ℝ) (μ₂ : S₂ → ℝ)
    {Y₁ : Set S₁} {Y₂ : Set S₂}
    (heq : φ₁ Y₁ = weightSum μ₁ Y₁ ∨ φ₂ Y₂ = weightSum μ₂ Y₂) :
    submodCouplingB φ₁ φ₂ μ₁ μ₂ (Y₁ ×ˢ Y₂) = φ₁ Y₁ * φ₂ Y₂ :=
  (submodCouplingB_prod_eq_mul_iff hφ₁0 hφ₂0 μ₁ μ₂ Y₁ Y₂).mpr heq

/-- For submodular $\varphi_1, \varphi_2$ and nonnegative weights $\mu_1, \mu_2 \ge 0$, the set
function `submodCouplingB φ₁ φ₂ μ₁ μ₂` is submodular on $S_1 \times S_2$. -/
theorem isSubmodular_submodCouplingB {φ₁ : Set S₁ → ℝ} {φ₂ : Set S₂ → ℝ}
    (hsub₁ : TauCeti.IsSubmodular φ₁) (hsub₂ : TauCeti.IsSubmodular φ₂)
    {μ₁ : S₁ → ℝ} {μ₂ : S₂ → ℝ} (hμ₁ : ∀ e₁, 0 ≤ μ₁ e₁) (hμ₂ : ∀ e₂, 0 ≤ μ₂ e₂) :
    TauCeti.IsSubmodular (submodCouplingB φ₁ φ₂ μ₁ μ₂) := by
  rw [TauCeti.isSubmodular_def]
  intro X Y
  change submodCouplingB φ₁ φ₂ μ₁ μ₂ (X ∪ Y) + submodCouplingB φ₁ φ₂ μ₁ μ₂ (X ∩ Y) ≤
    submodCouplingB φ₁ φ₂ μ₁ μ₂ X + submodCouplingB φ₁ φ₂ μ₁ μ₂ Y
  have hs₁ : (∑ e₁ : S₁, μ₁ e₁ * φ₂ (xSlice (X ∪ Y) e₁)) +
      (∑ e₁ : S₁, μ₁ e₁ * φ₂ (xSlice (X ∩ Y) e₁)) ≤
      (∑ e₁ : S₁, μ₁ e₁ * φ₂ (xSlice X e₁)) + (∑ e₁ : S₁, μ₁ e₁ * φ₂ (xSlice Y e₁)) := by
    simp only [← Finset.sum_add_distrib, ← mul_add, xSlice_union, xSlice_inter]
    exact Finset.sum_le_sum fun e₁ _ ↦
      mul_le_mul_of_nonneg_left (hsub₂.apply (xSlice X e₁) (xSlice Y e₁)) (hμ₁ e₁)
  have hs₂ : (∑ e₂ : S₂, μ₂ e₂ * φ₁ (ySlice (X ∪ Y) e₂)) +
      (∑ e₂ : S₂, μ₂ e₂ * φ₁ (ySlice (X ∩ Y) e₂)) ≤
      (∑ e₂ : S₂, μ₂ e₂ * φ₁ (ySlice X e₂)) + (∑ e₂ : S₂, μ₂ e₂ * φ₁ (ySlice Y e₂)) := by
    simp only [← Finset.sum_add_distrib, ← mul_add, ySlice_union, ySlice_inter]
    exact Finset.sum_le_sum fun e₂ _ ↦
      mul_le_mul_of_nonneg_left (hsub₁.apply (ySlice X e₂) (ySlice Y e₂)) (hμ₂ e₂)
  have hmod := weightSum_inter_add_union (fun p : S₁ × S₂ ↦ μ₁ p.1 * μ₂ p.2) X Y
  simp only [weightSum_def] at hmod
  simp only [submodCouplingB_apply]
  linarith

/-- When $\varphi_1(\emptyset) = \varphi_2(\emptyset) = 0$, $\mu_1(S_1) = \varphi_1(S_1)$, and
$\mu_2(S_2) = \varphi_2(S_2)$, `submodCouplingB φ₁ φ₂ μ₁ μ₂` is a coupling of $\varphi_1$ and
$\varphi_2$. -/
theorem isCoupling_submodCouplingB {φ₁ : Set S₁ → ℝ} {φ₂ : Set S₂ → ℝ}
    (hφ₁0 : φ₁ ∅ = 0) (hφ₂0 : φ₂ ∅ = 0) {μ₁ : S₁ → ℝ} {μ₂ : S₂ → ℝ}
    (hμ₁_univ : weightSum μ₁ univ = φ₁ univ) (hμ₂_univ : weightSum μ₂ univ = φ₂ univ) :
    IsCoupling (submodCouplingB φ₁ φ₂ μ₁ μ₂) φ₁ φ₂ := by
  rw [isCoupling_iff]
  exact ⟨fun X₁ ↦ submodCouplingB_prod_eq_mul_of_eq hφ₁0 hφ₂0 μ₁ μ₂ (Or.inr hμ₂_univ.symm),
    fun X₂ ↦ submodCouplingB_prod_eq_mul_of_eq hφ₁0 hφ₂0 μ₁ μ₂ (Or.inl hμ₁_univ.symm)⟩

/-- Submodular coupling theorem: for submodular $\varphi_1, \varphi_2$ vanishing on $\emptyset$
and nonnegative weights $\mu_1, \mu_2$ with $\mu_1(S_1) = \varphi_1(S_1)$ and
$\mu_2(S_2) = \varphi_2(S_2)$, `submodCouplingB φ₁ φ₂ μ₁ μ₂` is a submodular coupling of
$\varphi_1$ and $\varphi_2$. -/
theorem submodCouplingB_isSubmodular_and_isCoupling {φ₁ : Set S₁ → ℝ} {φ₂ : Set S₂ → ℝ}
    (hsub₁ : TauCeti.IsSubmodular φ₁) (hsub₂ : TauCeti.IsSubmodular φ₂)
    (hφ₁0 : φ₁ ∅ = 0) (hφ₂0 : φ₂ ∅ = 0) {μ₁ : S₁ → ℝ} {μ₂ : S₂ → ℝ}
    (hμ₁ : ∀ e₁, 0 ≤ μ₁ e₁) (hμ₂ : ∀ e₂, 0 ≤ μ₂ e₂)
    (hμ₁_univ : weightSum μ₁ univ = φ₁ univ) (hμ₂_univ : weightSum μ₂ univ = φ₂ univ) :
    TauCeti.IsSubmodular (submodCouplingB φ₁ φ₂ μ₁ μ₂) ∧
      IsCoupling (submodCouplingB φ₁ φ₂ μ₁ μ₂) φ₁ φ₂ :=
  ⟨isSubmodular_submodCouplingB hsub₁ hsub₂ hμ₁ hμ₂,
    isCoupling_submodCouplingB hφ₁0 hφ₂0 hμ₁_univ hμ₂_univ⟩

/-- When $\mu_1 \in B(\varphi_1)$ and $\mu_2 \in B(\varphi_2)$, `submodCouplingB φ₁ φ₂ μ₁ μ₂` is
everywhere nonnegative. -/
theorem submodCouplingB_nonneg {φ₁ : Set S₁ → ℝ} {φ₂ : Set S₂ → ℝ}
    {μ₁ : S₁ → ℝ} {μ₂ : S₂ → ℝ}
    (hμ₁ : μ₁ ∈ posBasePolyhedron φ₁) (hμ₂ : μ₂ ∈ posBasePolyhedron φ₂)
    (Z : Set (S₁ × S₂)) : 0 ≤ submodCouplingB φ₁ φ₂ μ₁ μ₂ Z := by
  obtain ⟨hμ₁0, -, hμ₁Z⟩ := mem_posBasePolyhedron_iff.mp hμ₁
  obtain ⟨hμ₂0, -, hμ₂Z⟩ := mem_posBasePolyhedron_iff.mp hμ₂
  have h1 : (∑ p : S₁ × S₂, Z.indicator (fun p ↦ μ₁ p.1 * μ₂ p.2) p) ≤
      ∑ e₁ : S₁, μ₁ e₁ * φ₂ (xSlice Z e₁) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun e₁ _ ↦ ?_
    have hrow : (∑ e₂ : S₂, Z.indicator (fun p ↦ μ₁ p.1 * μ₂ p.2) (e₁, e₂)) =
        μ₁ e₁ * weightSum μ₂ (xSlice Z e₁) := by
      rw [weightSum_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e₂ _ ↦ ?_
      by_cases hz : (e₁, e₂) ∈ Z <;> simp [hz]
    rw [hrow]
    exact mul_le_mul_of_nonneg_left (hμ₂Z (xSlice Z e₁)) (hμ₁0 e₁)
  have h2 : 0 ≤ ∑ e₂ : S₂, μ₂ e₂ * φ₁ (ySlice Z e₂) :=
    Finset.sum_nonneg fun e₂ _ ↦ mul_nonneg (hμ₂0 e₂)
      ((weightSum_nonneg hμ₁0 (ySlice Z e₂)).trans (hμ₁Z (ySlice Z e₂)))
  rw [submodCouplingB_apply]
  linarith

/-- If $\varphi_1, \varphi_2$ and $\mu_1, \mu_2$ are integer-valued, then
`submodCouplingB φ₁ φ₂ μ₁ μ₂` is integer-valued. -/
theorem isIntValued_submodCouplingB {φ₁ : Set S₁ → ℝ} {φ₂ : Set S₂ → ℝ}
    (hint₁ : IsIntValued φ₁) (hint₂ : IsIntValued φ₂)
    {μ₁ : S₁ → ℝ} {μ₂ : S₂ → ℝ}
    (hμ₁_int : ∀ e₁, ∃ n : ℤ, μ₁ e₁ = n) (hμ₂_int : ∀ e₂, ∃ n : ℤ, μ₂ e₂ = n) :
    IsIntValued (submodCouplingB φ₁ φ₂ μ₁ μ₂) := by
  classical
  rw [isIntValued_iff]
  intro Z
  choose m₁ hm₁ using hμ₁_int
  choose m₂ hm₂ using hμ₂_int
  choose a₁ ha₁ using isIntValued_iff.mp hint₁
  choose a₂ ha₂ using isIntValued_iff.mp hint₂
  refine ⟨(∑ e₁ : S₁, m₁ e₁ * a₂ (xSlice Z e₁)) +
    (∑ e₂ : S₂, m₂ e₂ * a₁ (ySlice Z e₂)) -
    ∑ p : S₁ × S₂, if p ∈ Z then m₁ p.1 * m₂ p.2 else 0, ?_⟩
  rw [submodCouplingB_apply]
  push_cast
  refine congrArg₂ (· - ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · exact Finset.sum_congr rfl fun e₁ _ ↦ by rw [hm₁, ha₂]
  · exact Finset.sum_congr rfl fun e₂ _ ↦ by rw [hm₂, ha₁]
  · refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases hp : p ∈ Z <;> simp [hp, hm₁, hm₂]

end SubmodularCoupling

section ExistsSubmodularCoupling
variable {S₁ S₂ : Type*} [Finite S₁] [Finite S₂]

/-- Existence of a nonnegative submodular coupling: any two nonnegative submodular set functions
$\varphi_1, \varphi_2$ on finite ground sets with $\varphi_1(\emptyset) = \varphi_2(\emptyset) = 0$
admit a nonnegative submodular coupling vanishing on $\emptyset$. -/
theorem exists_submodular_coupling {φ₁ : Set S₁ → ℝ} {φ₂ : Set S₂ → ℝ}
    (hnonneg₁ : ∀ X, 0 ≤ φ₁ X) (hnonneg₂ : ∀ X, 0 ≤ φ₂ X)
    (hsub₁ : TauCeti.IsSubmodular φ₁) (hsub₂ : TauCeti.IsSubmodular φ₂)
    (hφ₁0 : φ₁ ∅ = 0) (hφ₂0 : φ₂ ∅ = 0) :
    ∃ b : Set (S₁ × S₂) → ℝ,
      (∀ Z, 0 ≤ b Z) ∧ b ∅ = 0 ∧ TauCeti.IsSubmodular b ∧ IsCoupling b φ₁ φ₂ := by
  let _ := Fintype.ofFinite S₁
  let _ := Fintype.ofFinite S₂
  obtain ⟨μ₁, hμ₁⟩ := posBasePolyhedron_nonempty_of_map_empty hnonneg₁ hsub₁ hφ₁0
  obtain ⟨μ₂, hμ₂⟩ := posBasePolyhedron_nonempty_of_map_empty hnonneg₂ hsub₂ hφ₂0
  have h₁ := mem_posBasePolyhedron_iff.mp hμ₁
  have h₂ := mem_posBasePolyhedron_iff.mp hμ₂
  exact ⟨submodCouplingB φ₁ φ₂ μ₁ μ₂, submodCouplingB_nonneg hμ₁ hμ₂,
    submodCouplingB_empty hφ₁0 hφ₂0 μ₁ μ₂,
    isSubmodular_submodCouplingB hsub₁ hsub₂ h₁.1 h₂.1,
    isCoupling_submodCouplingB hφ₁0 hφ₂0 h₁.2.1 h₂.2.1⟩

/-- Existence of an integer-valued nonnegative submodular coupling when $\varphi_1$ and
$\varphi_2$ are integer-valued nonnegative submodular functions vanishing on $\emptyset$. -/
theorem exists_int_submodular_coupling {φ₁ : Set S₁ → ℝ} {φ₂ : Set S₂ → ℝ}
    (hnonneg₁ : ∀ X, 0 ≤ φ₁ X) (hnonneg₂ : ∀ X, 0 ≤ φ₂ X)
    (hsub₁ : TauCeti.IsSubmodular φ₁) (hsub₂ : TauCeti.IsSubmodular φ₂)
    (hφ₁0 : φ₁ ∅ = 0) (hφ₂0 : φ₂ ∅ = 0)
    (hint₁ : IsIntValued φ₁) (hint₂ : IsIntValued φ₂) :
    ∃ b : Set (S₁ × S₂) → ℝ,
      (∀ Z, 0 ≤ b Z) ∧ b ∅ = 0 ∧ TauCeti.IsSubmodular b ∧ IsCoupling b φ₁ φ₂ ∧ IsIntValued b := by
  let _ := Fintype.ofFinite S₁
  let _ := Fintype.ofFinite S₂
  obtain ⟨μ₁, hμ₁, hμ₁_int⟩ := exists_int_mem_posBasePolyhedron hnonneg₁ hsub₁ hint₁ (Or.inr hφ₁0)
  obtain ⟨μ₂, hμ₂, hμ₂_int⟩ := exists_int_mem_posBasePolyhedron hnonneg₂ hsub₂ hint₂ (Or.inr hφ₂0)
  have h₁ := mem_posBasePolyhedron_iff.mp hμ₁
  have h₂ := mem_posBasePolyhedron_iff.mp hμ₂
  exact ⟨submodCouplingB φ₁ φ₂ μ₁ μ₂, submodCouplingB_nonneg hμ₁ hμ₂,
    submodCouplingB_empty hφ₁0 hφ₂0 μ₁ μ₂,
    isSubmodular_submodCouplingB hsub₁ hsub₂ h₁.1 h₂.1,
    isCoupling_submodCouplingB hφ₁0 hφ₂0 h₁.2.1 h₂.2.1,
    isIntValued_submodCouplingB hint₁ hint₂ hμ₁_int hμ₂_int⟩

end ExistsSubmodularCoupling

/-! ### 2. Polymatroid and $k$-Polymatroid Couplings -/

section PolymatroidCoupling
variable {S₁ S₂ : Type*} [Fintype S₁] [Fintype S₂]

/-- On every Cartesian rectangle $Y_1 \times Y_2$, `monotonize (submodCouplingB φ₁ φ₂ μ₁ μ₂)`
coincides with `submodCouplingB φ₁ φ₂ μ₁ μ₂` whenever $\varphi_1, \varphi_2$ are polymatroid
functions and $\mu_1 \in B(\varphi_1)$, $\mu_2 \in B(\varphi_2)$. -/
theorem monotonize_submodCouplingB_prod {φ₁ : Set S₁ → ℝ} {φ₂ : Set S₂ → ℝ}
    (hφ₁ : IsPolymatroidSetFn φ₁) (hφ₂ : IsPolymatroidSetFn φ₂)
    {μ₁ : S₁ → ℝ} {μ₂ : S₂ → ℝ}
    (hμ₁ : μ₁ ∈ posBasePolyhedron φ₁) (hμ₂ : μ₂ ∈ posBasePolyhedron φ₂)
    (Y₁ : Set S₁) (Y₂ : Set S₂) :
    monotonize (submodCouplingB φ₁ φ₂ μ₁ μ₂) (Y₁ ×ˢ Y₂) =
      submodCouplingB φ₁ φ₂ μ₁ μ₂ (Y₁ ×ˢ Y₂) := by
  classical
  obtain ⟨hφ₁0, hφ₁_mono, -⟩ := isPolymatroidSetFn_iff.mp hφ₁
  obtain ⟨hφ₂0, hφ₂_mono, -⟩ := isPolymatroidSetFn_iff.mp hφ₂
  refine le_antisymm (monotonize_le_self _ _) (le_monotonize_iff.mpr fun Z hYZ ↦ ?_)
  obtain ⟨hμ₁0, -, hμ₁Z⟩ := mem_posBasePolyhedron_iff.mp hμ₁
  obtain ⟨hμ₂0, -, hμ₂Z⟩ := mem_posBasePolyhedron_iff.mp hμ₂
  have hineq₁ : weightSum μ₁ Y₁ * φ₂ Y₂ +
      (∑ p : S₁ × S₂, if p ∈ Z ∧ p.1 ∉ Y₁ then μ₁ p.1 * μ₂ p.2 else 0) ≤
      ∑ e₁ : S₁, μ₁ e₁ * φ₂ (xSlice Z e₁) := by
    rw [weightSum_def, Finset.sum_mul, Fintype.sum_prod_type, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun e₁ _ ↦ ?_
    by_cases he₁ : e₁ ∈ Y₁
    · have hsub₂ : Y₂ ⊆ xSlice Z e₁ := fun e₂ he₂ ↦ mem_xSlice_iff.mpr (hYZ ⟨he₁, he₂⟩)
      simp only [he₁, indicator_of_mem, not_true_eq_false, and_false, ↓reduceIte,
        Finset.sum_const_zero, add_zero]
      exact mul_le_mul_of_nonneg_left (hφ₂_mono hsub₂) (hμ₁0 e₁)
    · have hrow : (∑ e₂ : S₂, if (e₁, e₂) ∈ Z then μ₁ e₁ * μ₂ e₂ else 0) =
          μ₁ e₁ * weightSum μ₂ (xSlice Z e₁) := by
        rw [weightSum_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun e₂ _ ↦ ?_
        by_cases hz : (e₁, e₂) ∈ Z <;> simp [hz]
      simp only [he₁, not_false_eq_true, indicator_of_notMem, zero_mul, zero_add, and_true]
      rw [hrow]
      exact mul_le_mul_of_nonneg_left (hμ₂Z (xSlice Z e₁)) (hμ₁0 e₁)
  have hineq₂ : weightSum μ₂ Y₂ * φ₁ Y₁ +
      (∑ p : S₁ × S₂, if p ∈ Z ∧ p.2 ∉ Y₂ then μ₁ p.1 * μ₂ p.2 else 0) ≤
      ∑ e₂ : S₂, μ₂ e₂ * φ₁ (ySlice Z e₂) := by
    rw [weightSum_def, Finset.sum_mul, Fintype.sum_prod_type_right, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun e₂ _ ↦ ?_
    by_cases he₂ : e₂ ∈ Y₂
    · have hsub₁ : Y₁ ⊆ ySlice Z e₂ := fun e₁ he₁ ↦ mem_ySlice_iff.mpr (hYZ ⟨he₁, he₂⟩)
      simp only [he₂, indicator_of_mem, not_true_eq_false, and_false, ↓reduceIte,
        Finset.sum_const_zero, add_zero]
      exact mul_le_mul_of_nonneg_left (hφ₁_mono hsub₁) (hμ₂0 e₂)
    · have hcol : (∑ e₁ : S₁, if (e₁, e₂) ∈ Z then μ₁ e₁ * μ₂ e₂ else 0) =
          μ₂ e₂ * weightSum μ₁ (ySlice Z e₂) := by
        rw [weightSum_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun e₁ _ ↦ ?_
        by_cases hz : (e₁, e₂) ∈ Z <;> simp [hz, mul_comm]
      simp only [he₂, not_false_eq_true, indicator_of_notMem, zero_mul, zero_add, and_true]
      rw [hcol]
      exact mul_le_mul_of_nonneg_left (hμ₁Z (ySlice Z e₂)) (hμ₂0 e₂)
  have hrem : 0 ≤
      (∑ p : S₁ × S₂, if p ∈ Z ∧ p.1 ∉ Y₁ then μ₁ p.1 * μ₂ p.2 else 0) +
        (∑ p : S₁ × S₂, if p ∈ Z ∧ p.2 ∉ Y₂ then μ₁ p.1 * μ₂ p.2 else 0) -
        (∑ p : S₁ × S₂, Z.indicator (fun p ↦ μ₁ p.1 * μ₂ p.2) p) +
        weightSum μ₁ Y₁ * weightSum μ₂ Y₂ := by
    rw [← sum_indicator_prod_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_nonneg fun p _ ↦ ?_
    have hnn : 0 ≤ μ₁ p.1 * μ₂ p.2 := mul_nonneg (hμ₁0 p.1) (hμ₂0 p.2)
    by_cases h₁ : p.1 ∈ Y₁ <;> by_cases h₂ : p.2 ∈ Y₂
    · have hpZ : p ∈ Z := hYZ ⟨h₁, h₂⟩
      simp [mem_prod, h₁, h₂, hpZ]
    · by_cases hpZ : p ∈ Z <;> simp [mem_prod, h₁, h₂, hpZ]
    · by_cases hpZ : p ∈ Z <;> simp [mem_prod, h₁, h₂, hpZ]
    · by_cases hpZ : p ∈ Z <;> simp [mem_prod, h₁, h₂, hpZ, hnn]
  rw [submodCouplingB_prod hφ₁0 hφ₂0, submodCouplingB_apply]
  linarith

/-- The monotonized polymatroid coupling
$\varphi(Z) = \min\{b(Z') \mid Z' \supseteq Z\}$ associated with $\varphi_1, \varphi_2$ and base
vectors $\mu_1, \mu_2$. -/
noncomputable def polymatroidCoupling (φ₁ : Set S₁ → ℝ) (φ₂ : Set S₂ → ℝ)
    (μ₁ : S₁ → ℝ) (μ₂ : S₂ → ℝ) (Z : Set (S₁ × S₂)) : ℝ :=
  monotonize (submodCouplingB φ₁ φ₂ μ₁ μ₂) Z

lemma polymatroidCoupling_def (φ₁ : Set S₁ → ℝ) (φ₂ : Set S₂ → ℝ) (μ₁ : S₁ → ℝ) (μ₂ : S₂ → ℝ) :
    polymatroidCoupling φ₁ φ₂ μ₁ μ₂ = monotonize (submodCouplingB φ₁ φ₂ μ₁ μ₂) := by rfl

@[simp] lemma polymatroidCoupling_apply (φ₁ : Set S₁ → ℝ) (φ₂ : Set S₂ → ℝ)
    (μ₁ : S₁ → ℝ) (μ₂ : S₂ → ℝ) (Z : Set (S₁ × S₂)) :
    polymatroidCoupling φ₁ φ₂ μ₁ μ₂ Z = monotonize (submodCouplingB φ₁ φ₂ μ₁ μ₂) Z := by rfl

/-- On Cartesian rectangles $Y_1 \times Y_2$, `polymatroidCoupling` agrees with `submodCouplingB`
whenever $\varphi_1, \varphi_2$ are polymatroid functions and $\mu_i \in B(\varphi_i)$. -/
theorem polymatroidCoupling_prod {φ₁ : Set S₁ → ℝ} {φ₂ : Set S₂ → ℝ}
    (hφ₁ : IsPolymatroidSetFn φ₁) (hφ₂ : IsPolymatroidSetFn φ₂)
    {μ₁ : S₁ → ℝ} {μ₂ : S₂ → ℝ}
    (hμ₁ : μ₁ ∈ posBasePolyhedron φ₁) (hμ₂ : μ₂ ∈ posBasePolyhedron φ₂)
    (Y₁ : Set S₁) (Y₂ : Set S₂) :
    polymatroidCoupling φ₁ φ₂ μ₁ μ₂ (Y₁ ×ˢ Y₂) =
      submodCouplingB φ₁ φ₂ μ₁ μ₂ (Y₁ ×ˢ Y₂) :=
  monotonize_submodCouplingB_prod hφ₁ hφ₂ hμ₁ hμ₂ Y₁ Y₂

/-- Rectangle upper bound $\varphi(Y_1 \times Y_2) \le \varphi_1(Y_1)\varphi_2(Y_2)$ for
`polymatroidCoupling`. -/
theorem polymatroidCoupling_prod_le {φ₁ : Set S₁ → ℝ} {φ₂ : Set S₂ → ℝ}
    (hφ₁ : IsPolymatroidSetFn φ₁) (hφ₂ : IsPolymatroidSetFn φ₂)
    {μ₁ : S₁ → ℝ} {μ₂ : S₂ → ℝ}
    (hμ₁ : μ₁ ∈ posBasePolyhedron φ₁) (hμ₂ : μ₂ ∈ posBasePolyhedron φ₂)
    (Y₁ : Set S₁) (Y₂ : Set S₂) :
    polymatroidCoupling φ₁ φ₂ μ₁ μ₂ (Y₁ ×ˢ Y₂) ≤ φ₁ Y₁ * φ₂ Y₂ := by
  rw [polymatroidCoupling_prod hφ₁ hφ₂ hμ₁ hμ₂]
  exact submodCouplingB_prod_le (isPolymatroidSetFn_iff.mp hφ₁).1
    (isPolymatroidSetFn_iff.mp hφ₂).1 hμ₁ hμ₂ Y₁ Y₂

/-- Rectangle equality $\varphi(Y_1 \times Y_2) = \varphi_1(Y_1)\varphi_2(Y_2)$ for
`polymatroidCoupling` holds iff $\varphi_1(Y_1) = \mu_1(Y_1)$ or $\varphi_2(Y_2) = \mu_2(Y_2)$. -/
theorem polymatroidCoupling_prod_eq_mul_iff {φ₁ : Set S₁ → ℝ} {φ₂ : Set S₂ → ℝ}
    (hφ₁ : IsPolymatroidSetFn φ₁) (hφ₂ : IsPolymatroidSetFn φ₂)
    {μ₁ : S₁ → ℝ} {μ₂ : S₂ → ℝ}
    (hμ₁ : μ₁ ∈ posBasePolyhedron φ₁) (hμ₂ : μ₂ ∈ posBasePolyhedron φ₂)
    (Y₁ : Set S₁) (Y₂ : Set S₂) :
    polymatroidCoupling φ₁ φ₂ μ₁ μ₂ (Y₁ ×ˢ Y₂) = φ₁ Y₁ * φ₂ Y₂ ↔
      φ₁ Y₁ = weightSum μ₁ Y₁ ∨ φ₂ Y₂ = weightSum μ₂ Y₂ := by
  rw [polymatroidCoupling_prod hφ₁ hφ₂ hμ₁ hμ₂]
  exact submodCouplingB_prod_eq_mul_iff (isPolymatroidSetFn_iff.mp hφ₁).1
    (isPolymatroidSetFn_iff.mp hφ₂).1 μ₁ μ₂ Y₁ Y₂

/-- If $\varphi_1(Y_1) = \mu_1(Y_1)$ or $\varphi_2(Y_2) = \mu_2(Y_2)$, then
`polymatroidCoupling φ₁ φ₂ μ₁ μ₂ (Y₁ ×ˢ Y₂) = φ₁ Y₁ * φ₂ Y₂`. -/
theorem polymatroidCoupling_prod_eq_mul_of_eq {φ₁ : Set S₁ → ℝ} {φ₂ : Set S₂ → ℝ}
    (hφ₁ : IsPolymatroidSetFn φ₁) (hφ₂ : IsPolymatroidSetFn φ₂)
    {μ₁ : S₁ → ℝ} {μ₂ : S₂ → ℝ}
    (hμ₁ : μ₁ ∈ posBasePolyhedron φ₁) (hμ₂ : μ₂ ∈ posBasePolyhedron φ₂)
    {Y₁ : Set S₁} {Y₂ : Set S₂}
    (heq : φ₁ Y₁ = weightSum μ₁ Y₁ ∨ φ₂ Y₂ = weightSum μ₂ Y₂) :
    polymatroidCoupling φ₁ φ₂ μ₁ μ₂ (Y₁ ×ˢ Y₂) = φ₁ Y₁ * φ₂ Y₂ :=
  (polymatroidCoupling_prod_eq_mul_iff hφ₁ hφ₂ hμ₁ hμ₂ Y₁ Y₂).mpr heq

/-- `polymatroidCoupling` vanishes on $\emptyset$ when $\varphi_1, \varphi_2$ are polymatroid
functions and $\mu_i \in B(\varphi_i)$. -/
theorem polymatroidCoupling_empty {φ₁ : Set S₁ → ℝ} {φ₂ : Set S₂ → ℝ}
    (hφ₁ : IsPolymatroidSetFn φ₁) (hφ₂ : IsPolymatroidSetFn φ₂)
    {μ₁ : S₁ → ℝ} {μ₂ : S₂ → ℝ}
    (hμ₁ : μ₁ ∈ posBasePolyhedron φ₁) (hμ₂ : μ₂ ∈ posBasePolyhedron φ₂) :
    polymatroidCoupling φ₁ φ₂ μ₁ μ₂ ∅ = 0 := by
  have hempty : (∅ : Set (S₁ × S₂)) = (∅ : Set S₁) ×ˢ (∅ : Set S₂) := by simp
  rw [hempty, polymatroidCoupling_prod hφ₁ hφ₂ hμ₁ hμ₂, ← hempty]
  exact submodCouplingB_empty (isPolymatroidSetFn_iff.mp hφ₁).1
    (isPolymatroidSetFn_iff.mp hφ₂).1 μ₁ μ₂

/-- Singleton upper bound $\varphi(\{(e_1, e_2)\}) \le \varphi_1(\{e_1\})\varphi_2(\{e_2\})$ for
`polymatroidCoupling`. -/
theorem polymatroidCoupling_singleton_le {φ₁ : Set S₁ → ℝ} {φ₂ : Set S₂ → ℝ}
    (hφ₁ : IsPolymatroidSetFn φ₁) (hφ₂ : IsPolymatroidSetFn φ₂)
    {μ₁ : S₁ → ℝ} {μ₂ : S₂ → ℝ}
    (hμ₁ : μ₁ ∈ posBasePolyhedron φ₁) (hμ₂ : μ₂ ∈ posBasePolyhedron φ₂)
    (p : S₁ × S₂) :
    polymatroidCoupling φ₁ φ₂ μ₁ μ₂ {p} ≤ φ₁ {p.1} * φ₂ {p.2} := by
  have hsing : ({p} : Set (S₁ × S₂)) = {p.1} ×ˢ {p.2} := by ext ⟨a, b⟩; simp [Prod.ext_iff]
  rw [hsing]
  exact polymatroidCoupling_prod_le hφ₁ hφ₂ hμ₁ hμ₂ {p.1} {p.2}

/-- For polymatroid functions $\varphi_1, \varphi_2$ and base vectors $\mu_1 \in B(\varphi_1)$,
$\mu_2 \in B(\varphi_2)$, `polymatroidCoupling φ₁ φ₂ μ₁ μ₂` is a polymatroid function. -/
theorem isPolymatroidSetFn_polymatroidCoupling {φ₁ : Set S₁ → ℝ} {φ₂ : Set S₂ → ℝ}
    (hφ₁ : IsPolymatroidSetFn φ₁) (hφ₂ : IsPolymatroidSetFn φ₂)
    {μ₁ : S₁ → ℝ} {μ₂ : S₂ → ℝ}
    (hμ₁ : μ₁ ∈ posBasePolyhedron φ₁) (hμ₂ : μ₂ ∈ posBasePolyhedron φ₂) :
    IsPolymatroidSetFn (polymatroidCoupling φ₁ φ₂ μ₁ μ₂) :=
  isPolymatroidSetFn_iff.mpr ⟨polymatroidCoupling_empty hφ₁ hφ₂ hμ₁ hμ₂,
    monotone_monotonize _,
    isSubmodular_monotonize (isSubmodular_submodCouplingB
      (isPolymatroidSetFn_iff.mp hφ₁).2.2 (isPolymatroidSetFn_iff.mp hφ₂).2.2
      (mem_posBasePolyhedron_iff.mp hμ₁).1 (mem_posBasePolyhedron_iff.mp hμ₂).1)⟩

/-- For polymatroid functions $\varphi_1, \varphi_2$ and base vectors $\mu_1 \in B(\varphi_1)$,
$\mu_2 \in B(\varphi_2)$, `polymatroidCoupling φ₁ φ₂ μ₁ μ₂` is a coupling of $\varphi_1$ and
$\varphi_2$. -/
theorem isCoupling_polymatroidCoupling {φ₁ : Set S₁ → ℝ} {φ₂ : Set S₂ → ℝ}
    (hφ₁ : IsPolymatroidSetFn φ₁) (hφ₂ : IsPolymatroidSetFn φ₂)
    {μ₁ : S₁ → ℝ} {μ₂ : S₂ → ℝ}
    (hμ₁ : μ₁ ∈ posBasePolyhedron φ₁) (hμ₂ : μ₂ ∈ posBasePolyhedron φ₂) :
    IsCoupling (polymatroidCoupling φ₁ φ₂ μ₁ μ₂) φ₁ φ₂ := by
  have hcoupl := isCoupling_submodCouplingB (isPolymatroidSetFn_iff.mp hφ₁).1
    (isPolymatroidSetFn_iff.mp hφ₂).1
    (mem_posBasePolyhedron_iff.mp hμ₁).2.1 (mem_posBasePolyhedron_iff.mp hμ₂).2.1
  rw [isCoupling_iff] at hcoupl ⊢
  exact ⟨fun X₁ ↦ (polymatroidCoupling_prod hφ₁ hφ₂ hμ₁ hμ₂ X₁ univ).trans (hcoupl.1 X₁),
    fun X₂ ↦ (polymatroidCoupling_prod hφ₁ hφ₂ hμ₁ hμ₂ univ X₂).trans (hcoupl.2 X₂)⟩

private lemma polymatroidSetFn_le_sum_singleton {α : Type*} [Finite α] {φ : Set α → ℝ}
    (hφ : IsPolymatroidSetFn φ) (Z : Set α) :
    φ Z ≤ ∑ p ∈ Z.toFinite.toFinset, φ {p} := by
  classical
  obtain ⟨hφ0, -, hφsub⟩ := isPolymatroidSetFn_iff.mp hφ
  have haux : ∀ A : Finset α, φ (A : Set α) ≤ ∑ p ∈ A, φ {p} := fun A ↦ by
    induction A using Finset.induction_on with
    | empty => simp [hφ0]
    | @insert a A' ha ih =>
      have hsub := hφsub.apply (A' : Set α) {a}
      have hnn := hφ.nonneg ((A' : Set α) ∩ {a})
      have hstep : ((insert a A' : Finset α) : Set α) = (A' : Set α) ∪ {a} := by
        ext x; simp
      rw [hstep, Finset.sum_insert ha]
      linarith
  simpa using haux Z.toFinite.toFinset

/-- If $\varphi_1$ is a $k_1$-polymatroid function, $\varphi_2$ is a $k_2$-polymatroid function,
$\mu_1 \in B(\varphi_1)$, and $\mu_2 \in B(\varphi_2)$, then `polymatroidCoupling φ₁ φ₂ μ₁ μ₂` is
a $(k_1 \cdot k_2)$-polymatroid function. -/
theorem isKPolymatroidSetFn_polymatroidCoupling {k₁ k₂ : ℝ} {φ₁ : Set S₁ → ℝ} {φ₂ : Set S₂ → ℝ}
    (hk₁ : IsKPolymatroidSetFn k₁ φ₁) (hk₂ : IsKPolymatroidSetFn k₂ φ₂)
    {μ₁ : S₁ → ℝ} {μ₂ : S₂ → ℝ}
    (hμ₁ : μ₁ ∈ posBasePolyhedron φ₁) (hμ₂ : μ₂ ∈ posBasePolyhedron φ₂) :
    IsKPolymatroidSetFn (k₁ * k₂) (polymatroidCoupling φ₁ φ₂ μ₁ μ₂) := by
  obtain ⟨hk₁0, hφ₁, hk₁c⟩ := isKPolymatroidSetFn_finite_iff.mp hk₁
  obtain ⟨hk₂0, hφ₂, hk₂c⟩ := isKPolymatroidSetFn_finite_iff.mp hk₂
  rw [isKPolymatroidSetFn_finite_iff]
  have hpoly := isPolymatroidSetFn_polymatroidCoupling hφ₁ hφ₂ hμ₁ hμ₂
  refine ⟨mul_nonneg hk₁0 hk₂0, hpoly, fun Z ↦ ?_⟩
  have hsing : ∀ p : S₁ × S₂, polymatroidCoupling φ₁ φ₂ μ₁ μ₂ {p} ≤ k₁ * k₂ := fun p ↦ by
    have h₁ : φ₁ {p.1} ≤ k₁ := by simpa using hk₁c {p.1}
    have h₂ : φ₂ {p.2} ≤ k₂ := by simpa using hk₂c {p.2}
    exact (polymatroidCoupling_singleton_le hφ₁ hφ₂ hμ₁ hμ₂ p).trans
      (mul_le_mul h₁ h₂ (hφ₂.nonneg {p.2}) hk₁0)
  calc
    polymatroidCoupling φ₁ φ₂ μ₁ μ₂ Z
      ≤ ∑ p ∈ Z.toFinite.toFinset, polymatroidCoupling φ₁ φ₂ μ₁ μ₂ {p} :=
        polymatroidSetFn_le_sum_singleton hpoly Z
    _ ≤ ∑ _ ∈ Z.toFinite.toFinset, (k₁ * k₂) := Finset.sum_le_sum fun p _ ↦ hsing p
    _ = (k₁ * k₂) * (Z.ncard : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm, ← Set.ncard_coe_finset,
          Z.toFinite.coe_toFinset]

/-- If $\varphi_1, \varphi_2$ and $\mu_1, \mu_2$ are integer-valued, then
`polymatroidCoupling φ₁ φ₂ μ₁ μ₂` is integer-valued. -/
theorem isIntValued_polymatroidCoupling {φ₁ : Set S₁ → ℝ} {φ₂ : Set S₂ → ℝ}
    (hint₁ : IsIntValued φ₁) (hint₂ : IsIntValued φ₂)
    {μ₁ : S₁ → ℝ} {μ₂ : S₂ → ℝ}
    (hμ₁_int : ∀ e₁, ∃ n : ℤ, μ₁ e₁ = n) (hμ₂_int : ∀ e₂, ∃ n : ℤ, μ₂ e₂ = n) :
    IsIntValued (polymatroidCoupling φ₁ φ₂ μ₁ μ₂) :=
  isIntValued_monotonize (isIntValued_submodCouplingB hint₁ hint₂ hμ₁_int hμ₂_int)

end PolymatroidCoupling

section ExistsPolymatroidCoupling

private lemma exists_greedy_mem_posBasePolyhedron {S : Type*} [Fintype S] {φ : Set S → ℝ}
    (hφ : IsPolymatroidSetFn φ) :
    ∃ μ ∈ posBasePolyhedron φ, IsIntValued φ → ∀ e : S, ∃ n : ℤ, μ e = n := by
  classical
  obtain ⟨hφ0, hφ_mono, hφ_sub⟩ := isPolymatroidSetFn_iff.mp hφ
  let ψ : Finset S → ℝ := fun A ↦ φ (A : Set S)
  have hp : IsPolymatroidFn ψ :=
    ⟨by simp [ψ, hφ0], fun _ _ h ↦ hφ_mono (Finset.coe_subset.mpr h),
      (TauCeti.isSubmodular_def _).mpr fun A B ↦ by
        simpa [ψ, Finset.coe_union, Finset.coe_inter] using hφ_sub.apply (A : Set S) B⟩
  let σ := (Fintype.equivFin S).symm
  obtain ⟨hP, hB⟩ := hp.greedyVec_mem_polymatroid_and_basePolyhedron σ
  rw [mem_polymatroid_iff, mem_extendedPolymatroid_iff] at hP
  rw [mem_basePolyhedron_iff] at hB
  refine ⟨greedyVec ψ σ,
    mem_posBasePolyhedron_iff.mpr ⟨hP.1, by simpa [weightSum_univ, ψ] using hB.2, fun Z ↦ ?_⟩,
    fun hint e ↦ ?_⟩
  · rw [← Z.toFinite.coe_toFinset, weightSum_coe_finset]
    simpa [ψ] using hP.2 Z.toFinite.toFinset
  · obtain ⟨i, rfl⟩ := σ.surjective e
    rw [greedyVec_sigma]
    obtain ⟨n₁, hn₁⟩ := isIntValued_iff.mp hint (chainPrefix σ i.succ : Set S)
    obtain ⟨n₂, hn₂⟩ := isIntValued_iff.mp hint (chainPrefix σ i.castSucc : Set S)
    exact ⟨n₁ - n₂, by dsimp only [ψ]; push_cast; linarith⟩

private lemma isKPolymatroidSetFn_sum_singleton {S : Type*} [Fintype S] {φ : Set S → ℝ}
    (hφ : IsPolymatroidSetFn φ) :
    IsKPolymatroidSetFn (∑ e : S, φ {e}) φ := by
  rw [isKPolymatroidSetFn_finite_iff]
  have hk0 : 0 ≤ ∑ e : S, φ {e} := Finset.sum_nonneg fun e _ ↦ hφ.nonneg {e}
  refine ⟨hk0, hφ, fun X ↦ ?_⟩
  rcases X.eq_empty_or_nonempty with rfl | hXne
  · simp [(isPolymatroidSetFn_iff.mp hφ).1]
  · have hcard : (1 : ℝ) ≤ (X.ncard : ℝ) := by exact_mod_cast hXne.ncard_pos
    have hle : φ X ≤ ∑ e : S, φ {e} :=
      (polymatroidSetFn_le_sum_singleton hφ X).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun e _ _ ↦ hφ.nonneg {e})
    exact hle.trans (le_mul_of_one_le_right hk0 hcard)

variable {S₁ S₂ : Type*} [Finite S₁] [Finite S₂]

/-- Polymatroid coupling theorem: any $k_1$-polymatroid function $\varphi_1 \colon 2^{S_1} \to
\mathbb{R}_+$ and $k_2$-polymatroid function $\varphi_2 \colon 2^{S_2} \to \mathbb{R}_+$ over
finite ground sets admit a $(k_1 \cdot k_2)$-polymatroid coupling $\varphi$ that is integer-valued
whenever $\varphi_1$ and $\varphi_2$ are integer-valued. -/
theorem exists_kPolymatroid_coupling {k₁ k₂ : ℝ} {φ₁ : Set S₁ → ℝ} {φ₂ : Set S₂ → ℝ}
    (hk₁ : IsKPolymatroidSetFn k₁ φ₁) (hk₂ : IsKPolymatroidSetFn k₂ φ₂) :
    ∃ φ : Set (S₁ × S₂) → ℝ,
      IsKPolymatroidSetFn (k₁ * k₂) φ ∧ IsCoupling φ φ₁ φ₂ ∧
        (IsIntValued φ₁ → IsIntValued φ₂ → IsIntValued φ) := by
  let _ := Fintype.ofFinite S₁
  let _ := Fintype.ofFinite S₂
  have hφ₁ := (isKPolymatroidSetFn_iff.mp hk₁).2.1
  have hφ₂ := (isKPolymatroidSetFn_iff.mp hk₂).2.1
  obtain ⟨μ₁, hμ₁, hμ₁_int⟩ := exists_greedy_mem_posBasePolyhedron hφ₁
  obtain ⟨μ₂, hμ₂, hμ₂_int⟩ := exists_greedy_mem_posBasePolyhedron hφ₂
  exact ⟨polymatroidCoupling φ₁ φ₂ μ₁ μ₂,
    isKPolymatroidSetFn_polymatroidCoupling hk₁ hk₂ hμ₁ hμ₂,
    isCoupling_polymatroidCoupling hφ₁ hφ₂ hμ₁ hμ₂,
    fun hint₁ hint₂ ↦
      isIntValued_polymatroidCoupling hint₁ hint₂ (hμ₁_int hint₁) (hμ₂_int hint₂)⟩

/-- Unbounded polymatroid coupling corollary: any two polymatroid functions $\varphi_1, \varphi_2$
on finite ground sets admit a polymatroid coupling $\varphi$ that is integer-valued whenever
$\varphi_1$ and $\varphi_2$ are integer-valued. -/
theorem exists_polymatroid_coupling {φ₁ : Set S₁ → ℝ} {φ₂ : Set S₂ → ℝ}
    (hφ₁ : IsPolymatroidSetFn φ₁) (hφ₂ : IsPolymatroidSetFn φ₂) :
    ∃ φ : Set (S₁ × S₂) → ℝ,
      IsPolymatroidSetFn φ ∧ IsCoupling φ φ₁ φ₂ ∧
        (IsIntValued φ₁ → IsIntValued φ₂ → IsIntValued φ) := by
  let _ := Fintype.ofFinite S₁
  let _ := Fintype.ofFinite S₂
  obtain ⟨φ, hkp, hcoupl, hint⟩ := exists_kPolymatroid_coupling
    (isKPolymatroidSetFn_sum_singleton hφ₁) (isKPolymatroidSetFn_sum_singleton hφ₂)
  exact ⟨φ, (isKPolymatroidSetFn_iff.mp hkp).2.1, hcoupl, hint⟩

end ExistsPolymatroidCoupling

end Papers.arxiv_2411_02197
