module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel R. Kowal, "Facilitating
   heterogeneous effect estimation via statistically efficient categorical modifiers",
   arXiv:2408.00618 (v1), https://arxiv.org/abs/2408.00618, DOI:
   https://doi.org/10.1080/01621459.2026.2635078. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Statistics.Clustering.Standardization
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Pi

/-!
# Abundance-Based Constraints and Parameter Identification for Categorical Modifiers

Formalization of Sections 1, 2.1, and Appendix B of Daniel R. Kowal, *Facilitating heterogeneous
effect estimation via statistically efficient categorical modifiers* (`arXiv:2408.00618v1`).

## Main declarations

- `Papers.arxiv_2408_00618.mainOnlyReg`, `Papers.arxiv_2408_00618.catModifiedReg`,
  `Papers.arxiv_2408_00618.catModifiedSlope`, `Papers.arxiv_2408_00618.ancovaMainReg`,
  `Papers.arxiv_2408_00618.ancovaCatModReg`, `Papers.arxiv_2408_00618.twoWayMainReg`,
  `Papers.arxiv_2408_00618.twoWayCatModReg`: linear, ANCOVA, and two-way ANOVA models.
- `Papers.arxiv_2408_00618.sampleJointProp`, `Papers.arxiv_2408_00618.sampleMarginalProp`,
  `Papers.arxiv_2408_00618.samplePairProp`, `Papers.arxiv_2408_00618.levelProp`,
  `Papers.arxiv_2408_00618.jointLevelProp`, `Papers.arxiv_2408_00618.marginalWeight`,
  `Papers.arxiv_2408_00618.pairWeight`, `Papers.arxiv_2408_00618.condWeight₁₂`,
  `Papers.arxiv_2408_00618.condWeight₂₁`: sample proportions and weight distributions.
- `Papers.arxiv_2408_00618.IsRefGroupMain`, `Papers.arxiv_2408_00618.IsRefGroupCatMod`,
  `Papers.arxiv_2408_00618.IsRefGroupTwoWay`, `Papers.arxiv_2408_00618.IsSumToZeroMain`,
  `Papers.arxiv_2408_00618.IsSumToZeroCatMod`, `Papers.arxiv_2408_00618.IsAbcMain`,
  `Papers.arxiv_2408_00618.IsAbcCtsInt`, `Papers.arxiv_2408_00618.IsAbcCatCatPair`,
  `Papers.arxiv_2408_00618.IsAbcCatCatJoint`, `Papers.arxiv_2408_00618.IsAbcCatCat`: RGE, STZ,
  and abundance-based constraints (ABCs).
- `Papers.arxiv_2408_00618.abc_main_slope_eq_expectation`,
  `Papers.arxiv_2408_00618.abc_interaction_eq_partial_dep_diff`,
  `Papers.arxiv_2408_00618.abc_intercept_eq_expectation`,
  `Papers.arxiv_2408_00618.abc_cat_cat_omitted_constraint`,
  `Papers.arxiv_2408_00618.glm_abc_main_slope_eq_expectation`,
  `Papers.arxiv_2408_00618.logistic_abc_main_slope_eq_log_odds_ratio`,
  `Papers.arxiv_2408_00618.logistic_abc_exp_main_slope_eq_geom_mean`,
  `Papers.arxiv_2408_00618.poisson_abc_main_slope_eq_log_ratio`,
  `Papers.arxiv_2408_00618.poisson_abc_exp_main_slope_eq_geom_mean`: main parameter
  identifications.

## Source correspondence (`main.tex`, `arXiv:2408.00618v1`)

- `\label{reg-main}`, `\label{reg-cm}`, `\label{joint-slopes}`, `\label{ex:cts}`, `\label{ex:cat}`:
  `mainOnlyReg`, `catModifiedReg`, `catModifiedSlope`, `ancovaMainReg`, `ancovaCatModReg`,
  `twoWayMainReg`, `twoWayCatModReg`, and specialization bridges.
- `\label{sec-abcs}`, `\label{abcs-gen}`, `\label{joint-slopes-avg}`, `\label{abcs-cat-cat-gen}`:
  `sampleJointProp`, `levelProp`, `jointLevelProp`, `IsRefGroupCatMod`, `IsSumToZeroCatMod`,
  `IsAbcMain`, `IsAbcCtsInt`, `IsAbcCatCatPair`, `IsAbcCatCat`, `isAbcCatCat_iff_condWeight`,
  `abc_main_slope_eq_expectation`.
- `\label{lemma-int}`, `\label{lemma-cat-cat}`: `abc_intercept_eq_expectation`,
  `abc_twoWay_combined_eq_zero`, `abc_cat_cat_omitted_constraint`.
- `\label{sec-a-glm}`, `\label{joint-slopes-glm-0}`, `\label{joint-slopes-glm}`:
  `glm_link_slope_diff`, `glm_abc_main_slope_eq_expectation`, `odds`, `logitLink`,
  `logistic_abc_main_slope_eq_log_odds_ratio`, `logistic_abc_exp_main_slope_eq_geom_mean`,
  `poisson_abc_main_slope_eq_log_ratio`, `poisson_abc_exp_main_slope_eq_geom_mean`.

## Formalization notes
None.
-/

@[expose] public section
namespace Papers.arxiv_2408_00618
open ProbabilityTheory

/-! ### Section 1: Main-Only and Categorical-Modified Linear Models -/
private lemma sum_update_add_one_mul_sub {J : Type*} [Fintype J] [DecidableEq J]
    (x f : J → ℝ) (j : J) :
    (∑ j' : J, Function.update x j (x j + 1) j' * f j') - ∑ j' : J, x j' * f j' = f j := by
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j]
  · simp [add_mul]
  · intro j' _ hj'; simp [Function.update_of_ne hj']
  · intro hj; exact False.elim (hj (Finset.mem_univ j))
section MainOnlyModel
variable {J K : Type*} [Fintype J] [Fintype K] {L : K → Type*}
/-- Main-only linear regression function $\alpha_0 + \sum_j x_j \alpha_j + \sum_k \beta_{k,c_k}$. -/
def mainOnlyReg (α₀ : ℝ) (α : J → ℝ) (β : ∀ k : K, L k → ℝ) (x : J → ℝ) (c : ∀ k : K, L k) : ℝ :=
  α₀ + (∑ j : J, x j * α j) + ∑ k : K, β k (c k)
lemma mainOnlyReg_def (α₀ : ℝ) (α : J → ℝ) (β : ∀ k : K, L k → ℝ) :
    mainOnlyReg α₀ α β = fun x c ↦ α₀ + (∑ j : J, x j * α j) + ∑ k : K, β k (c k) := rfl
@[simp, grind =] lemma mainOnlyReg_apply (α₀ : ℝ) (α : J → ℝ) (β : ∀ k : K, L k → ℝ)
    (x : J → ℝ) (c : ∀ k : K, L k) :
    mainOnlyReg α₀ α β x c = α₀ + (∑ j : J, x j * α j) + ∑ k : K, β k (c k) := rfl
theorem mainOnlyReg_zero (α₀ : ℝ) (α : J → ℝ) (β : ∀ k : K, L k → ℝ) (c : ∀ k : K, L k) :
    mainOnlyReg α₀ α β 0 c = α₀ + ∑ k : K, β k (c k) := by simp [mainOnlyReg_apply]
/-- Unit increment of $x_j$ in `mainOnlyReg` yields the group-invariant global slope $\alpha_j$. -/
theorem mainOnlyReg_slope_eq [DecidableEq J] (α₀ : ℝ) (α : J → ℝ) (β : ∀ k : K, L k → ℝ)
    (x : J → ℝ) (c : ∀ k : K, L k) (j : J) :
    mainOnlyReg α₀ α β (Function.update x j (x j + 1)) c - mainOnlyReg α₀ α β x c = α j := by
  have h := sum_update_add_one_mul_sub x α j; simp only [mainOnlyReg_apply]; linarith
end MainOnlyModel
section CatModifiedSlopeDef
variable {J K : Type*} [Fintype K] {L : K → Type*}
/-- Group-specific continuous slope $\mu'_{x_j}(c) = \alpha_j + \sum_k \gamma_{j,k,c_k}$. -/
def catModifiedSlope (α : J → ℝ) (γCts : J → ∀ k : K, L k → ℝ) (j : J) (c : ∀ k : K, L k) : ℝ :=
  α j + ∑ k : K, γCts j k (c k)
lemma catModifiedSlope_def (α : J → ℝ) (γCts : J → ∀ k : K, L k → ℝ) (j : J) :
    catModifiedSlope α γCts j = fun c ↦ α j + ∑ k : K, γCts j k (c k) := rfl
@[simp, grind =] lemma catModifiedSlope_apply (α : J → ℝ) (γCts : J → ∀ k : K, L k → ℝ)
    (j : J) (c : ∀ k : K, L k) : catModifiedSlope α γCts j c = α j + ∑ k : K, γCts j k (c k) := rfl
end CatModifiedSlopeDef
section CatModifiedModel
variable {J K : Type*} [Fintype J] [Fintype K] [LinearOrder K] {L : K → Type*}
/-- Categorical-modified linear regression function over continuous and categorical covariates. -/
def catModifiedReg (α₀ : ℝ) (α : J → ℝ) (β : ∀ k : K, L k → ℝ) (γCts : J → ∀ k : K, L k → ℝ)
    (γCat : ∀ k k' : K, L k → L k' → ℝ) (x : J → ℝ) (c : ∀ k : K, L k) : ℝ :=
  α₀ + (∑ j : J, x j * α j) + (∑ k : K, β k (c k)) + (∑ k : K, ∑ j : J, x j * γCts j k (c k)) +
    ∑ k : K, ∑ k' ∈ Finset.univ.filter (k < ·), γCat k k' (c k) (c k')
lemma catModifiedReg_def (α₀ : ℝ) (α : J → ℝ) (β : ∀ k : K, L k → ℝ) (γCts : J → ∀ k : K, L k → ℝ)
    (γCat : ∀ k k' : K, L k → L k' → ℝ) : catModifiedReg α₀ α β γCts γCat = fun x c ↦
      α₀ + (∑ j : J, x j * α j) + (∑ k : K, β k (c k)) + (∑ k : K, ∑ j : J, x j * γCts j k (c k)) +
        ∑ k : K, ∑ k' ∈ Finset.univ.filter (k < ·), γCat k k' (c k) (c k') := rfl
@[simp, grind =] lemma catModifiedReg_apply (α₀ : ℝ) (α : J → ℝ) (β : ∀ k : K, L k → ℝ)
    (γCts : J → ∀ k : K, L k → ℝ) (γCat : ∀ k k' : K, L k → L k' → ℝ)
    (x : J → ℝ) (c : ∀ k : K, L k) : catModifiedReg α₀ α β γCts γCat x c =
      α₀ + (∑ j : J, x j * α j) + (∑ k : K, β k (c k)) + (∑ k : K, ∑ j : J, x j * γCts j k (c k)) +
        ∑ k : K, ∑ k' ∈ Finset.univ.filter (k < ·), γCat k k' (c k) (c k') := rfl
theorem catModifiedReg_zero (α₀ : ℝ) (α : J → ℝ) (β : ∀ k : K, L k → ℝ)
    (γCts : J → ∀ k : K, L k → ℝ) (γCat : ∀ k k' : K, L k → L k' → ℝ) (c : ∀ k : K, L k) :
    catModifiedReg α₀ α β γCts γCat 0 c = α₀ + (∑ k : K, β k (c k)) +
      ∑ k : K, ∑ k' ∈ Finset.univ.filter (k < ·), γCat k k' (c k) (c k') := by
  simp [catModifiedReg_apply]
theorem catModifiedReg_zero_interactions (α₀ : ℝ) (α : J → ℝ) (β : ∀ k : K, L k → ℝ)
    (x : J → ℝ) (c : ∀ k : K, L k) : catModifiedReg α₀ α β 0 0 x c = mainOnlyReg α₀ α β x c := by
  simp [catModifiedReg_apply, mainOnlyReg_apply]
/-- Unit increment of $x_j$ in `catModifiedReg` equals `catModifiedSlope α γCts j c`. -/
theorem catModifiedReg_slope_eq [DecidableEq J] (α₀ : ℝ) (α : J → ℝ) (β : ∀ k : K, L k → ℝ)
    (γCts : J → ∀ k : K, L k → ℝ) (γCat : ∀ k k' : K, L k → L k' → ℝ)
    (x : J → ℝ) (c : ∀ k : K, L k) (j : J) :
    catModifiedReg α₀ α β γCts γCat (Function.update x j (x j + 1)) c -
      catModifiedReg α₀ α β γCts γCat x c = catModifiedSlope α γCts j c := by
  have hα := sum_update_add_one_mul_sub x α j
  have hγ : (∑ k : K, ∑ j' : J, Function.update x j (x j + 1) j' * γCts j' k (c k)) -
      (∑ k : K, ∑ j' : J, x j' * γCts j' k (c k)) = ∑ k : K, γCts j k (c k) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ sum_update_add_one_mul_sub x (fun j' ↦ γCts j' k (c k)) j
  simp only [catModifiedReg_apply, catModifiedSlope_apply]; linarith
end CatModifiedModel
section AncovaAndTwoWayExamples
variable {R S : Type*}
/-- Main-only one-way ANCOVA regression function $\mu^M(x, r) = \alpha_0 + x \alpha_1 + \beta_r$. -/
def ancovaMainReg (α₀ α₁ : ℝ) (β : R → ℝ) (x : ℝ) (r : R) : ℝ := α₀ + x * α₁ + β r
lemma ancovaMainReg_def (α₀ α₁ : ℝ) (β : R → ℝ) :
    ancovaMainReg α₀ α₁ β = fun x r ↦ α₀ + x * α₁ + β r := rfl
@[simp, grind =] lemma ancovaMainReg_apply (α₀ α₁ : ℝ) (β : R → ℝ) (x : ℝ) (r : R) :
    ancovaMainReg α₀ α₁ β x r = α₀ + x * α₁ + β r := rfl
theorem ancovaMainReg_zero (α₀ α₁ : ℝ) (β : R → ℝ) (r : R) :
    ancovaMainReg α₀ α₁ β 0 r = α₀ + β r := by simp [ancovaMainReg_apply]
theorem ancovaMainReg_slope_eq (α₀ α₁ : ℝ) (β : R → ℝ) (x : ℝ) (r : R) :
    ancovaMainReg α₀ α₁ β (x + 1) r - ancovaMainReg α₀ α₁ β x r = α₁ := by
  simp only [ancovaMainReg_apply]; ring
/-- Categorical-modified ANCOVA model $\mu(x, r) = \alpha_0 + x \alpha_1 + \beta_r + x\gamma_r$. -/
def ancovaCatModReg (α₀ α₁ : ℝ) (β γ : R → ℝ) (x : ℝ) (r : R) : ℝ := α₀ + x * α₁ + β r + x * γ r
lemma ancovaCatModReg_def (α₀ α₁ : ℝ) (β γ : R → ℝ) :
    ancovaCatModReg α₀ α₁ β γ = fun x r ↦ α₀ + x * α₁ + β r + x * γ r := rfl
@[simp, grind =] lemma ancovaCatModReg_apply (α₀ α₁ : ℝ) (β γ : R → ℝ) (x : ℝ) (r : R) :
    ancovaCatModReg α₀ α₁ β γ x r = α₀ + x * α₁ + β r + x * γ r := rfl
theorem ancovaCatModReg_zero (α₀ α₁ : ℝ) (β γ : R → ℝ) (r : R) :
    ancovaCatModReg α₀ α₁ β γ 0 r = α₀ + β r := by simp [ancovaCatModReg_apply]
theorem ancovaCatModReg_slope_eq (α₀ α₁ : ℝ) (β γ : R → ℝ) (x : ℝ) (r : R) :
    ancovaCatModReg α₀ α₁ β γ (x + 1) r - ancovaCatModReg α₀ α₁ β γ x r = α₁ + γ r := by
  simp only [ancovaCatModReg_apply]; ring
/-- Specialization bridge from `ancovaMainReg` to `mainOnlyReg` on $\mathrm{Fin}\,1$. -/
theorem ancovaMainReg_eq_mainOnlyReg (α₀ α₁ : ℝ) (β : R → ℝ) (x : ℝ) (r : R) :
    ancovaMainReg α₀ α₁ β x r = mainOnlyReg (J := Fin 1) (K := Fin 1) (L := fun _ ↦ R)
      α₀ (fun _ ↦ α₁) (fun _ ↦ β) (fun _ ↦ x) (fun _ ↦ r) := by
  simp [ancovaMainReg_apply, mainOnlyReg_apply]
/-- Specialization bridge from `ancovaCatModReg` to `catModifiedReg` on $\mathrm{Fin}\,1$. -/
theorem ancovaCatModReg_eq_catModifiedReg (α₀ α₁ : ℝ) (β γ : R → ℝ) (x : ℝ) (r : R) :
    ancovaCatModReg α₀ α₁ β γ x r = catModifiedReg (J := Fin 1) (K := Fin 1) (L := fun _ ↦ R)
      α₀ (fun _ ↦ α₁) (fun _ ↦ β) (fun _ _ ↦ γ) (fun _ _ _ _ ↦ 0) (fun _ ↦ x) (fun _ ↦ r) := by
  simp [ancovaCatModReg_apply, catModifiedReg_apply]
/-- Main-only two-way ANOVA function $\mu^M(r, s) = \alpha_0 + \beta_{1, r} + \beta_{2, s}$. -/
def twoWayMainReg (α₀ : ℝ) (β₁ : R → ℝ) (β₂ : S → ℝ) (r : R) (s : S) : ℝ := α₀ + β₁ r + β₂ s
lemma twoWayMainReg_def (α₀ : ℝ) (β₁ : R → ℝ) (β₂ : S → ℝ) :
    twoWayMainReg α₀ β₁ β₂ = fun r s ↦ α₀ + β₁ r + β₂ s := rfl
@[simp, grind =] lemma twoWayMainReg_apply (α₀ : ℝ) (β₁ : R → ℝ) (β₂ : S → ℝ) (r : R) (s : S) :
    twoWayMainReg α₀ β₁ β₂ r s = α₀ + β₁ r + β₂ s := rfl
/-- Categorical-modified two-way ANOVA $\alpha_0 + \beta_{1,r} + \beta_{2,s} + \gamma_{r,s}$. -/
def twoWayCatModReg (α₀ : ℝ) (β₁ : R → ℝ) (β₂ : S → ℝ) (γ : R → S → ℝ) (r : R) (s : S) : ℝ :=
  α₀ + β₁ r + β₂ s + γ r s
lemma twoWayCatModReg_def (α₀ : ℝ) (β₁ : R → ℝ) (β₂ : S → ℝ) (γ : R → S → ℝ) :
    twoWayCatModReg α₀ β₁ β₂ γ = fun r s ↦ α₀ + β₁ r + β₂ s + γ r s := rfl
@[simp, grind =] lemma twoWayCatModReg_apply (α₀ : ℝ) (β₁ : R → ℝ) (β₂ : S → ℝ) (γ : R → S → ℝ)
    (r : R) (s : S) : twoWayCatModReg α₀ β₁ β₂ γ r s = α₀ + β₁ r + β₂ s + γ r s := rfl
end AncovaAndTwoWayExamples
section TwoWayBridges
universe u
variable {R S : Type u}
/-- Specialization bridge from `twoWayMainReg` to `mainOnlyReg` on $\mathrm{Fin}\,2$. -/
theorem twoWayMainReg_eq_mainOnlyReg (α₀ : ℝ) (β₁ : R → ℝ) (β₂ : S → ℝ) (r : R) (s : S) :
    twoWayMainReg α₀ β₁ β₂ r s = mainOnlyReg (J := Fin 0) (K := Fin 2)
      (L := fun | ⟨0, _⟩ => R | ⟨_ + 1, _⟩ => S) α₀ Fin.elim0
      (fun | ⟨0, _⟩ => β₁ | ⟨_ + 1, _⟩ => β₂) Fin.elim0 (fun | ⟨0, _⟩ => r | ⟨_ + 1, _⟩ => s) := by
  simp only [twoWayMainReg_apply, mainOnlyReg_apply, Finset.univ_eq_empty, Finset.sum_empty,
    Fin.sum_univ_two]; ring
/-- Specialization bridge from `twoWayCatModReg` to `catModifiedReg` on $\mathrm{Fin}\,2$. -/
theorem twoWayCatModReg_eq_catModifiedReg (α₀ : ℝ) (β₁ : R → ℝ) (β₂ : S → ℝ) (γ : R → S → ℝ)
    (r : R) (s : S) : twoWayCatModReg α₀ β₁ β₂ γ r s = catModifiedReg (J := Fin 0) (K := Fin 2)
      (L := fun | ⟨0, _⟩ => R | ⟨_ + 1, _⟩ => S) α₀ Fin.elim0
      (fun | ⟨0, _⟩ => β₁ | ⟨_ + 1, _⟩ => β₂) Fin.elim0
      (fun | ⟨0, _⟩ => (fun | ⟨0, _⟩ => fun _ _ ↦ 0 | ⟨_ + 1, _⟩ => γ)
           | ⟨_ + 1, _⟩ => fun _ _ _ ↦ 0)
      Fin.elim0 (fun | ⟨0, _⟩ => r | ⟨_ + 1, _⟩ => s) := by
  have h0 : (Finset.univ.filter ((0 : Fin 2) < ·)) = {1} := by decide
  have h1 : (Finset.univ.filter ((1 : Fin 2) < ·)) = ∅ := by decide
  simp only [twoWayCatModReg_apply, catModifiedReg_apply, Finset.univ_eq_empty, Finset.sum_empty,
    Fin.sum_univ_two, h0, h1, Finset.sum_singleton]; ring
end TwoWayBridges
/-! ### Section 2.1: Empirical Sample Proportions and Weight Distributions -/
private lemma sum_filter_mul {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (p : α → β) (w : α → ℝ) (g : β → ℝ) :
    ∑ b : β, (∑ a ∈ Finset.univ.filter (fun a ↦ p a = b), w a) * g b = ∑ a : α, w a * g (p a) := by
  have h : ∀ b : β, (∑ a ∈ Finset.univ.filter (fun a ↦ p a = b), w a) * g b =
      ∑ a ∈ Finset.univ.filter (fun a ↦ p a = b), w a * g (p a) := fun b ↦ by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a ha ↦ by rw [(Finset.mem_filter.mp ha).2]
  simp_rw [h]; exact Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _
section FactorSampleProps
variable {ι R S : Type*} [Fintype ι] [DecidableEq R]
/-- Empirical proportion $\hat{\pi}_\ell = |\iota|^{-1} |\{i : r_i = \ell\}|$ for factor $r$. -/
noncomputable def levelProp (r : ι → R) (ℓ : R) : ℝ :=
  ((Finset.univ.filter fun i ↦ r i = ℓ).card : ℝ) / (Fintype.card ι : ℝ)
lemma levelProp_def (r : ι → R) :
    levelProp r = fun ℓ ↦ ((Finset.univ.filter fun i ↦ r i = ℓ).card : ℝ) / (Fintype.card ι : ℝ) :=
  rfl
@[simp, grind =] lemma levelProp_apply (r : ι → R) (ℓ : R) :
    levelProp r ℓ = ((Finset.univ.filter fun i ↦ r i = ℓ).card : ℝ) / (Fintype.card ι : ℝ) := rfl
lemma levelProp_nonneg (r : ι → R) (ℓ : R) : 0 ≤ levelProp r ℓ :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
lemma levelProp_pos {r : ι → R} {ℓ : R} (hℓ : ∃ i : ι, r i = ℓ) : 0 < levelProp r ℓ := by
  obtain ⟨i, hi⟩ := hℓ; have : Nonempty ι := ⟨i⟩
  exact div_pos (Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr
    ⟨Finset.mem_univ i, hi⟩⟩)) (Nat.cast_pos.mpr Fintype.card_pos)
/-- Fiberwise sample-average decomposition over levels of a single categorical factor. -/
theorem fiberwise_sum_levelProp [Fintype R] (r : ι → R) (g : R → ℝ) :
    (∑ i : ι, g (r i)) / (Fintype.card ι : ℝ) = ∑ ℓ : R, levelProp r ℓ * g ℓ := by
  have h := sum_filter_mul r (fun _ : ι ↦ (1 : ℝ) / (Fintype.card ι : ℝ)) g
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one_div, one_div_mul_eq_div,
    ← Finset.sum_div] at h
  simpa only [levelProp_apply] using h.symm
lemma sampleMean_comp_eq_sum_levelProp [Fintype R] (r : ι → R) (g : R → ℝ) :
    sampleMean (fun i ↦ g (r i)) = ∑ ℓ : R, levelProp r ℓ * g ℓ := by
  rw [sampleMean_apply, fiberwise_sum_levelProp]
/-- Empirical level proportions sum to $1$ on any nonempty finite sample. -/
theorem sum_levelProp [Nonempty ι] [Fintype R] (r : ι → R) : ∑ ℓ : R, levelProp r ℓ = 1 := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simpa [hcard] using (fiberwise_sum_levelProp r (fun _ ↦ (1 : ℝ))).symm

variable [DecidableEq S]
/-- Empirical joint proportion $\hat{\pi}_{\ell_1, \ell_2}$ for two factors $r$ and $s$. -/
noncomputable def jointLevelProp (r : ι → R) (s : ι → S) (ℓ₁ : R) (ℓ₂ : S) : ℝ :=
  ((Finset.univ.filter fun i ↦ r i = ℓ₁ ∧ s i = ℓ₂).card : ℝ) / (Fintype.card ι : ℝ)
lemma jointLevelProp_def (r : ι → R) (s : ι → S) : jointLevelProp r s = fun ℓ₁ ℓ₂ ↦
    ((Finset.univ.filter fun i ↦ r i = ℓ₁ ∧ s i = ℓ₂).card : ℝ) / (Fintype.card ι : ℝ) := rfl
@[simp, grind =] lemma jointLevelProp_apply (r : ι → R) (s : ι → S) (ℓ₁ : R) (ℓ₂ : S) :
    jointLevelProp r s ℓ₁ ℓ₂ =
      ((Finset.univ.filter fun i ↦ r i = ℓ₁ ∧ s i = ℓ₂).card : ℝ) / (Fintype.card ι : ℝ) := rfl
lemma jointLevelProp_nonneg (r : ι → R) (s : ι → S) (ℓ₁ : R) (ℓ₂ : S) :
    0 ≤ jointLevelProp r s ℓ₁ ℓ₂ := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
/-- Fiberwise sample-average decomposition over pairs of categorical levels. -/
theorem fiberwise_sum_jointLevelProp [Fintype R] [Fintype S] (r : ι → R) (s : ι → S)
    (h : R → S → ℝ) : (∑ i : ι, h (r i) (s i)) / (Fintype.card ι : ℝ) =
      ∑ ℓ₁ : R, ∑ ℓ₂ : S, jointLevelProp r s ℓ₁ ℓ₂ * h ℓ₁ ℓ₂ := by
  have hp := fiberwise_sum_levelProp (fun i ↦ (r i, s i)) (fun p : R × S ↦ h p.1 p.2)
  rw [hp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ℓ₁ _ ↦ Finset.sum_congr rfl fun ℓ₂ _ ↦ ?_
  simp [jointLevelProp_apply, levelProp_apply, Prod.ext_iff]
/-- Marginalizing `jointLevelProp r s` over the second factor recovers `levelProp r`. -/
theorem sum_jointLevelProp_right [Fintype S] (r : ι → R) (s : ι → S) (ℓ₁ : R) :
    ∑ ℓ₂ : S, jointLevelProp r s ℓ₁ ℓ₂ = levelProp r ℓ₁ := by
  simp only [jointLevelProp_apply, levelProp_apply, ← Finset.sum_div]; congr 1
  have hpart : (Finset.univ.filter fun i : ι ↦ r i = ℓ₁).card =
      ∑ ℓ₂ : S, ((Finset.univ.filter fun i : ι ↦ r i = ℓ₁).filter fun i ↦ s i = ℓ₂).card :=
    Finset.card_eq_sum_card_fiberwise fun _ _ ↦ Finset.mem_univ _
  simp only [Finset.filter_filter] at hpart; exact_mod_cast hpart.symm
/-- Marginalizing `jointLevelProp r s` over the first factor recovers `levelProp s`. -/
theorem sum_jointLevelProp_left [Fintype R] (r : ι → R) (s : ι → S) (ℓ₂ : S) :
    ∑ ℓ₁ : R, jointLevelProp r s ℓ₁ ℓ₂ = levelProp s ℓ₂ := by
  rw [← sum_jointLevelProp_right s r ℓ₂]
  exact Finset.sum_congr rfl fun ℓ₁ _ ↦ by simp only [jointLevelProp_apply, and_comm]
theorem sum_jointLevelProp [Nonempty ι] [Fintype R] [Fintype S] (r : ι → R) (s : ι → S) :
    ∑ ℓ₁ : R, ∑ ℓ₂ : S, jointLevelProp r s ℓ₁ ℓ₂ = 1 := by
  simp_rw [sum_jointLevelProp_right, sum_levelProp]
end FactorSampleProps

section ProfileSampleProps
variable {ι K : Type*} [Fintype ι] {L : K → Type*} (C : ι → ∀ k : K, L k)
/-- Empirical joint proportion $\hat{\pi}_c = |\iota|^{-1} |\{i \in \iota : C_i = c\}|$. -/
noncomputable def sampleJointProp [Fintype K] [∀ k, DecidableEq (L k)] (c : ∀ k : K, L k) : ℝ :=
  ((Finset.univ.filter fun i ↦ C i = c).card : ℝ) / (Fintype.card ι : ℝ)
lemma sampleJointProp_def [Fintype K] [∀ k, DecidableEq (L k)] :
    sampleJointProp C =
      fun c ↦ ((Finset.univ.filter fun i ↦ C i = c).card : ℝ) / (Fintype.card ι : ℝ) := rfl
@[simp, grind =] lemma sampleJointProp_apply [Fintype K] [∀ k, DecidableEq (L k)]
    (c : ∀ k : K, L k) : sampleJointProp C c =
      ((Finset.univ.filter fun i ↦ C i = c).card : ℝ) / (Fintype.card ι : ℝ) := rfl
lemma sampleJointProp_nonneg [Fintype K] [∀ k, DecidableEq (L k)] (c : ∀ k : K, L k) :
    0 ≤ sampleJointProp C c := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
/-- Empirical marginal proportion $\hat{\pi}_{k, \ell} = |\iota|^{-1} |\{i : C_{i, k} = \ell\}|$. -/
noncomputable def sampleMarginalProp (k : K) [DecidableEq (L k)] (ℓ : L k) : ℝ :=
  ((Finset.univ.filter fun i ↦ C i k = ℓ).card : ℝ) / (Fintype.card ι : ℝ)
lemma sampleMarginalProp_def (k : K) [DecidableEq (L k)] : sampleMarginalProp C k =
    fun ℓ ↦ ((Finset.univ.filter fun i ↦ C i k = ℓ).card : ℝ) / (Fintype.card ι : ℝ) := rfl
@[simp, grind =] lemma sampleMarginalProp_apply (k : K) [DecidableEq (L k)] (ℓ : L k) :
    sampleMarginalProp C k ℓ =
      ((Finset.univ.filter fun i ↦ C i k = ℓ).card : ℝ) / (Fintype.card ι : ℝ) := rfl
lemma sampleMarginalProp_nonneg (k : K) [DecidableEq (L k)] (ℓ : L k) :
    0 ≤ sampleMarginalProp C k ℓ := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
/-- Empirical pairwise proportion $\hat{\pi}_{k, k', \ell, \ell'}$ for factors $k$ and $k'$. -/
noncomputable def samplePairProp (k k' : K) [DecidableEq (L k)] [DecidableEq (L k')]
    (ℓ : L k) (ℓ' : L k') : ℝ :=
  ((Finset.univ.filter fun i ↦ C i k = ℓ ∧ C i k' = ℓ').card : ℝ) / (Fintype.card ι : ℝ)
lemma samplePairProp_def (k k' : K) [DecidableEq (L k)] [DecidableEq (L k')] :
    samplePairProp C k k' = fun ℓ ℓ' ↦
      ((Finset.univ.filter fun i ↦ C i k = ℓ ∧ C i k' = ℓ').card : ℝ) / (Fintype.card ι : ℝ) := rfl
@[simp, grind =] lemma samplePairProp_apply (k k' : K) [DecidableEq (L k)] [DecidableEq (L k')]
    (ℓ : L k) (ℓ' : L k') : samplePairProp C k k' ℓ ℓ' =
      ((Finset.univ.filter fun i ↦ C i k = ℓ ∧ C i k' = ℓ').card : ℝ) / (Fintype.card ι : ℝ) := rfl
lemma samplePairProp_nonneg (k k' : K) [DecidableEq (L k)] [DecidableEq (L k')]
    (ℓ : L k) (ℓ' : L k') : 0 ≤ samplePairProp C k k' ℓ ℓ' :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
/-- Fiberwise sample-average decomposition over joint categorical profiles. -/
theorem fiberwise_sum_sampleJointProp [Fintype K] [DecidableEq K] [∀ k, Fintype (L k)]
    [∀ k, DecidableEq (L k)] (f : (∀ k : K, L k) → ℝ) :
    (∑ i : ι, f (C i)) / (Fintype.card ι : ℝ) = ∑ c, sampleJointProp C c * f c := by
  simpa only [sampleJointProp_apply, levelProp_apply] using fiberwise_sum_levelProp C f
/-- Empirical joint proportions sum to $1$ on any nonempty finite sample. -/
theorem sum_sampleJointProp [Nonempty ι] [Fintype K] [DecidableEq K] [∀ k, Fintype (L k)]
    [∀ k, DecidableEq (L k)] : ∑ c, sampleJointProp C c = 1 := by
  simpa only [sampleJointProp_apply, levelProp_apply] using sum_levelProp C
end ProfileSampleProps

section WeightDistributions
variable {K : Type*} {L : K → Type*} [Fintype K] [DecidableEq K] [∀ k, Fintype (L k)]
  (π : (∀ k : K, L k) → ℝ)
/-- Marginal weight $\pi_{k, \ell} = \sum_{c : c_k = \ell} \pi_c$ induced by $\pi$. -/
def marginalWeight (k : K) [DecidableEq (L k)] (ℓ : L k) : ℝ :=
  ∑ c ∈ Finset.univ.filter (fun c ↦ c k = ℓ), π c
lemma marginalWeight_def (k : K) [DecidableEq (L k)] :
    marginalWeight π k = fun ℓ ↦ ∑ c ∈ Finset.univ.filter (fun c ↦ c k = ℓ), π c := rfl
@[grind =] lemma marginalWeight_apply (k : K) [DecidableEq (L k)] (ℓ : L k) :
    marginalWeight π k ℓ = ∑ c ∈ Finset.univ.filter (fun c ↦ c k = ℓ), π c := rfl
/-- Pairwise weight summing $\pi_c$ over profiles with $c_k = \ell$ and $c_{k'} = \ell'$. -/
def pairWeight (k k' : K) [DecidableEq (L k)] [DecidableEq (L k')] (ℓ : L k) (ℓ' : L k') : ℝ :=
  ∑ c ∈ Finset.univ.filter (fun c ↦ c k = ℓ ∧ c k' = ℓ'), π c
lemma pairWeight_def (k k' : K) [DecidableEq (L k)] [DecidableEq (L k')] :
    pairWeight π k k' = fun ℓ ℓ' ↦ ∑ c ∈ Finset.univ.filter (fun c ↦ c k = ℓ ∧ c k' = ℓ'), π c :=
  rfl
@[grind =] lemma pairWeight_apply (k k' : K) [DecidableEq (L k)] [DecidableEq (L k')]
    (ℓ : L k) (ℓ' : L k') :
    pairWeight π k k' ℓ ℓ' = ∑ c ∈ Finset.univ.filter (fun c ↦ c k = ℓ ∧ c k' = ℓ'), π c := rfl
/-- Conditional weight `pairWeight π k k' ℓ ℓ' / marginalWeight π k' ℓ'`. -/
noncomputable def condWeight₁₂ (k k' : K) [DecidableEq (L k)] [DecidableEq (L k')]
    (ℓ : L k) (ℓ' : L k') : ℝ := pairWeight π k k' ℓ ℓ' / marginalWeight π k' ℓ'
lemma condWeight₁₂_def (k k' : K) [DecidableEq (L k)] [DecidableEq (L k')] :
    condWeight₁₂ π k k' = fun ℓ ℓ' ↦ pairWeight π k k' ℓ ℓ' / marginalWeight π k' ℓ' := rfl
@[simp, grind =] lemma condWeight₁₂_apply (k k' : K) [DecidableEq (L k)] [DecidableEq (L k')]
    (ℓ : L k) (ℓ' : L k') :
    condWeight₁₂ π k k' ℓ ℓ' = pairWeight π k k' ℓ ℓ' / marginalWeight π k' ℓ' := rfl
/-- Conditional weight `pairWeight π k k' ℓ ℓ' / marginalWeight π k ℓ`. -/
noncomputable def condWeight₂₁ (k k' : K) [DecidableEq (L k)] [DecidableEq (L k')]
    (ℓ : L k) (ℓ' : L k') : ℝ := pairWeight π k k' ℓ ℓ' / marginalWeight π k ℓ
lemma condWeight₂₁_def (k k' : K) [DecidableEq (L k)] [DecidableEq (L k')] :
    condWeight₂₁ π k k' = fun ℓ ℓ' ↦ pairWeight π k k' ℓ ℓ' / marginalWeight π k ℓ := rfl
@[simp, grind =] lemma condWeight₂₁_apply (k k' : K) [DecidableEq (L k)] [DecidableEq (L k')]
    (ℓ : L k) (ℓ' : L k') :
    condWeight₂₁ π k k' ℓ ℓ' = pairWeight π k k' ℓ ℓ' / marginalWeight π k ℓ := rfl
lemma sum_marginalWeight_mul (k : K) [DecidableEq (L k)] (f : L k → ℝ) :
    ∑ ℓ : L k, marginalWeight π k ℓ * f ℓ = ∑ c, π c * f (c k) := by
  simp_rw [marginalWeight_apply]; exact sum_filter_mul (fun c ↦ c k) π f
lemma sum_pairWeight_mul (k k' : K) [DecidableEq (L k)] [DecidableEq (L k')]
    (g : L k → L k' → ℝ) :
    ∑ ℓ : L k, ∑ ℓ' : L k', pairWeight π k k' ℓ ℓ' * g ℓ ℓ' = ∑ c, π c * g (c k) (c k') := by
  have h := sum_filter_mul (fun c ↦ (c k, c k')) π (fun p : L k × L k' ↦ g p.1 p.2)
  rw [← h, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_congr rfl fun ℓ' _ ↦ ?_
  simp [pairWeight_apply, Prod.ext_iff]
end WeightDistributions
section WeightBridges
variable {ι K : Type*} {L : K → Type*} [Fintype K] [DecidableEq K] [∀ k, Fintype (L k)]
lemma marginalWeight_nonneg {π : (∀ k : K, L k) → ℝ} (hπ : ∀ c, 0 ≤ π c) (k : K)
    [DecidableEq (L k)] (ℓ : L k) : 0 ≤ marginalWeight π k ℓ := Finset.sum_nonneg fun c _ ↦ hπ c
lemma pairWeight_nonneg {π : (∀ k : K, L k) → ℝ} (hπ : ∀ c, 0 ≤ π c) (k k' : K)
    [DecidableEq (L k)] [DecidableEq (L k')] (ℓ : L k) (ℓ' : L k') : 0 ≤ pairWeight π k k' ℓ ℓ' :=
  Finset.sum_nonneg fun c _ ↦ hπ c
/-- Summing `pairWeight π k k' ℓ ℓ'` over `ℓ : L k` recovers `marginalWeight π k' ℓ'`. -/
@[simp] theorem sum_pairWeight_left (π : (∀ k : K, L k) → ℝ) (k k' : K) [DecidableEq (L k)]
    [DecidableEq (L k')] (ℓ' : L k') : ∑ ℓ : L k, pairWeight π k k' ℓ ℓ' = marginalWeight π k' ℓ' :=
  by
  simp only [pairWeight_apply, marginalWeight_apply]
  simpa only [Finset.filter_filter, and_comm] using (Finset.sum_fiberwise_of_maps_to
    (s := Finset.univ.filter fun c : ∀ k : K, L k ↦ c k' = ℓ') (g := fun c ↦ c k)
    (fun _ _ ↦ Finset.mem_univ _) π)
/-- Summing `pairWeight π k k' ℓ ℓ'` over `ℓ' : L k'` recovers `marginalWeight π k ℓ`. -/
@[simp] theorem sum_pairWeight_right (π : (∀ k : K, L k) → ℝ) (k k' : K) [DecidableEq (L k)]
    [DecidableEq (L k')] (ℓ : L k) : ∑ ℓ' : L k', pairWeight π k k' ℓ ℓ' = marginalWeight π k ℓ :=
  by simpa only [pairWeight_apply, and_comm] using sum_pairWeight_left π k' k ℓ
/-- The marginal weight of `sampleJointProp C` equals `sampleMarginalProp C`. -/
@[simp] theorem marginalWeight_sampleJointProp [Fintype ι] [∀ k, DecidableEq (L k)]
    (C : ι → ∀ k : K, L k) (k : K) (ℓ : L k) :
    marginalWeight (sampleJointProp C) k ℓ = sampleMarginalProp C k ℓ := by
  have h1 := sum_marginalWeight_mul (sampleJointProp C) k (fun a ↦ if a = ℓ then (1 : ℝ) else 0)
  have h2 := fiberwise_sum_sampleJointProp C (fun c ↦ if c k = ℓ then (1 : ℝ) else 0)
  rw [Finset.sum_eq_single ℓ (fun a _ ha ↦ by simp [ha]) (fun hℓ ↦ (hℓ (Finset.mem_univ ℓ)).elim)]
    at h1; simp only [↓reduceIte, mul_one] at h1; rw [h1, ← h2]; simp [sampleMarginalProp_apply]
/-- The pairwise weight of `sampleJointProp C` equals `samplePairProp C`. -/
@[simp] theorem pairWeight_sampleJointProp [Fintype ι] [∀ k, DecidableEq (L k)]
    (C : ι → ∀ k : K, L k) (k k' : K) (ℓ : L k) (ℓ' : L k') :
    pairWeight (sampleJointProp C) k k' ℓ ℓ' = samplePairProp C k k' ℓ ℓ' := by
  have h1 := sum_pairWeight_mul (sampleJointProp C) k k' fun a b ↦ if a = ℓ ∧ b = ℓ' then 1 else 0
  have h2 := fiberwise_sum_sampleJointProp C (fun c ↦ if c k = ℓ ∧ c k' = ℓ' then (1 : ℝ) else 0)
  rw [Finset.sum_eq_single ℓ (fun a _ ha ↦ Finset.sum_eq_zero fun b _ ↦ by simp [ha])
    (fun hℓ ↦ (hℓ (Finset.mem_univ ℓ)).elim), Finset.sum_eq_single ℓ' (fun b _ hb ↦ by simp [hb])
    (fun hℓ' ↦ (hℓ' (Finset.mem_univ ℓ')).elim)] at h1
  simp only [and_self, ↓reduceIte, mul_one] at h1; rw [h1, ← h2]; simp [samplePairProp_apply]
end WeightBridges
/-! ### Competing Identifications (RGE and STZ) vs Abundance-Based Constraints (ABCs) -/
section RgeAndStz
variable {J K R S : Type*} {L : K → Type*}
/-- Reference group encoding (RGE) for the main-only model: $\beta_{k, \mathrm{ref}_k} = 0$. -/
def IsRefGroupMain (ref : ∀ k : K, L k) (β : ∀ k : K, L k → ℝ) : Prop := ∀ k : K, β k (ref k) = 0
@[simp, grind =] lemma isRefGroupMain_iff (ref : ∀ k : K, L k) (β : ∀ k : K, L k → ℝ) :
    IsRefGroupMain ref β ↔ ∀ k : K, β k (ref k) = 0 := Iff.rfl
/-- Reference group encoding (RGE) for the categorical-modified model at reference `ref`. -/
def IsRefGroupCatMod [LinearOrder K] (ref : ∀ k : K, L k) (β : ∀ k : K, L k → ℝ)
    (γCts : J → ∀ k : K, L k → ℝ) (γCat : ∀ k k' : K, L k → L k' → ℝ) : Prop :=
  (∀ k : K, β k (ref k) = 0) ∧ (∀ j : J, ∀ k : K, γCts j k (ref k) = 0) ∧
    ∀ k k' : K, k < k' →
      (∀ ℓ' : L k', γCat k k' (ref k) ℓ' = 0) ∧ (∀ ℓ : L k, γCat k k' ℓ (ref k') = 0)
@[simp, grind =] lemma isRefGroupCatMod_iff [LinearOrder K] (ref : ∀ k : K, L k)
    (β : ∀ k : K, L k → ℝ) (γCts : J → ∀ k : K, L k → ℝ) (γCat : ∀ k k' : K, L k → L k' → ℝ) :
    IsRefGroupCatMod ref β γCts γCat ↔ (∀ k : K, β k (ref k) = 0) ∧
      (∀ j : J, ∀ k : K, γCts j k (ref k) = 0) ∧ ∀ k k' : K, k < k' →
        (∀ ℓ' : L k', γCat k k' (ref k) ℓ' = 0) ∧ (∀ ℓ : L k, γCat k k' ℓ (ref k') = 0) := Iff.rfl
/-- Under `IsRefGroupCatMod`, the main slope $\alpha_j$ equals `catModifiedSlope` at `ref`. -/
theorem rge_catModifiedSlope_eq [Fintype K] [LinearOrder K] {ref : ∀ k : K, L k}
    {β : ∀ k : K, L k → ℝ} {γCts : J → ∀ k : K, L k → ℝ} {γCat : ∀ k k' : K, L k → L k' → ℝ}
    (hrge : IsRefGroupCatMod ref β γCts γCat) (α : J → ℝ) (j : J) :
    catModifiedSlope α γCts j ref = α j := by
  simp [catModifiedSlope_apply, (isRefGroupCatMod_iff _ _ _ _).mp hrge |>.2.1 j]
/-- Under `IsRefGroupCatMod`, the global intercept $\alpha_0$ equals $\mu(0, \mathrm{ref})$. -/
theorem rge_catModifiedReg_zero_eq [Fintype J] [Fintype K] [LinearOrder K] {ref : ∀ k : K, L k}
    {β : ∀ k : K, L k → ℝ} {γCts : J → ∀ k : K, L k → ℝ} {γCat : ∀ k k' : K, L k → L k' → ℝ}
    (hrge : IsRefGroupCatMod ref β γCts γCat) (α₀ : ℝ) (α : J → ℝ) :
    catModifiedReg α₀ α β γCts γCat 0 ref = α₀ := by
  rcases (isRefGroupCatMod_iff _ _ _ _).mp hrge with ⟨h1, _, h3⟩; rw [catModifiedReg_zero]
  have hβ : ∑ k : K, β k (ref k) = 0 := Finset.sum_eq_zero fun k _ ↦ h1 k
  have hγ : ∑ k : K, ∑ k' ∈ Finset.univ.filter (k < ·), γCat k k' (ref k) (ref k') = 0 :=
    Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun k' hk' ↦
      (h3 k k' (Finset.mem_filter.mp hk').2).1 (ref k')
  linarith
/-- Reference group encoding for two-way ANOVA anchored at reference pair `(r₀, s₀)`. -/
def IsRefGroupTwoWay (r₀ : R) (s₀ : S) (β₁ : R → ℝ) (β₂ : S → ℝ) (γ : R → S → ℝ) : Prop :=
  β₁ r₀ = 0 ∧ β₂ s₀ = 0 ∧ (∀ s : S, γ r₀ s = 0) ∧ ∀ r : R, γ r s₀ = 0
@[simp, grind =] lemma isRefGroupTwoWay_iff (r₀ : R) (s₀ : S) (β₁ : R → ℝ) (β₂ : S → ℝ)
    (γ : R → S → ℝ) : IsRefGroupTwoWay r₀ s₀ β₁ β₂ γ ↔
      β₁ r₀ = 0 ∧ β₂ s₀ = 0 ∧ (∀ s : S, γ r₀ s = 0) ∧ ∀ r : R, γ r s₀ = 0 := Iff.rfl
/-- Two-way ANOVA RGE anchor identities at `(r₀, s₀)` for $\alpha_0$, $\beta_1$, and $\beta_2$. -/
theorem rge_twoWay_anchor_identities {r₀ : R} {s₀ : S} {β₁ : R → ℝ} {β₂ : S → ℝ} {γ : R → S → ℝ}
    (hrge : IsRefGroupTwoWay r₀ s₀ β₁ β₂ γ) (α₀ : ℝ) (r : R) (s : S) :
    twoWayCatModReg α₀ β₁ β₂ γ r₀ s₀ = α₀ ∧
      twoWayCatModReg α₀ β₁ β₂ γ r s₀ - twoWayCatModReg α₀ β₁ β₂ γ r₀ s₀ = β₁ r ∧
      twoWayCatModReg α₀ β₁ β₂ γ r₀ s - twoWayCatModReg α₀ β₁ β₂ γ r₀ s₀ = β₂ s := by
  rcases (isRefGroupTwoWay_iff _ _ _ _ _).mp hrge with ⟨hβ₁, hβ₂, hγ₁, hγ₂⟩
  simp only [twoWayCatModReg_apply, hβ₁, hβ₂, hγ₁, hγ₂]; exact ⟨by ring, by ring, by ring⟩
/-- Sum-to-zero (STZ) identification for the main-only model: $\sum_\ell \beta_{k, \ell} = 0$. -/
def IsSumToZeroMain [∀ k, Fintype (L k)] (β : ∀ k : K, L k → ℝ) : Prop :=
  ∀ k : K, ∑ ℓ : L k, β k ℓ = 0
@[simp, grind =] lemma isSumToZeroMain_iff [∀ k, Fintype (L k)] (β : ∀ k : K, L k → ℝ) :
    IsSumToZeroMain β ↔ ∀ k : K, ∑ ℓ : L k, β k ℓ = 0 := Iff.rfl
/-- Sum-to-zero (STZ) identification for the categorical-modified model. -/
def IsSumToZeroCatMod [LinearOrder K] [∀ k, Fintype (L k)] (β : ∀ k : K, L k → ℝ)
    (γCts : J → ∀ k : K, L k → ℝ) (γCat : ∀ k k' : K, L k → L k' → ℝ) : Prop :=
  (∀ k : K, ∑ ℓ : L k, β k ℓ = 0) ∧ (∀ j : J, ∀ k : K, ∑ ℓ : L k, γCts j k ℓ = 0) ∧
    ∀ k k' : K, k < k' →
      (∀ ℓ' : L k', ∑ ℓ : L k, γCat k k' ℓ ℓ' = 0) ∧ (∀ ℓ : L k, ∑ ℓ' : L k', γCat k k' ℓ ℓ' = 0)
@[simp, grind =] lemma isSumToZeroCatMod_iff [LinearOrder K] [∀ k, Fintype (L k)]
    (β : ∀ k : K, L k → ℝ) (γCts : J → ∀ k : K, L k → ℝ) (γCat : ∀ k k' : K, L k → L k' → ℝ) :
    IsSumToZeroCatMod β γCts γCat ↔ (∀ k : K, ∑ ℓ : L k, β k ℓ = 0) ∧
      (∀ j : J, ∀ k : K, ∑ ℓ : L k, γCts j k ℓ = 0) ∧ ∀ k k' : K, k < k' →
        (∀ ℓ' : L k', ∑ ℓ : L k, γCat k k' ℓ ℓ' = 0) ∧
        (∀ ℓ : L k, ∑ ℓ' : L k', γCat k k' ℓ ℓ' = 0) := Iff.rfl
end RgeAndStz

section MarginalAbc
variable {ι J K : Type*} [Fintype K] [DecidableEq K] {L : K → Type*} [∀ k, Fintype (L k)]
/-- Abundance-based constraints on categorical main effects (`∀ k, ∑ c, π c * β k (c k) = 0`). -/
def IsAbcMain (π : (∀ k : K, L k) → ℝ) (β : ∀ k : K, L k → ℝ) : Prop :=
  ∀ k : K, ∑ c, π c * β k (c k) = 0
@[simp, grind =] lemma isAbcMain_iff (π : (∀ k : K, L k) → ℝ) (β : ∀ k : K, L k → ℝ) :
    IsAbcMain π β ↔ ∀ k : K, ∑ c, π c * β k (c k) = 0 := Iff.rfl
/-- Marginal reformulation $\sum_\ell \pi_{k, \ell} \beta_{k, \ell} = 0$ of `IsAbcMain`. -/
theorem isAbcMain_iff_marginal [∀ k, DecidableEq (L k)] (π : (∀ k : K, L k) → ℝ)
    (β : ∀ k : K, L k → ℝ) : IsAbcMain π β ↔ ∀ k : K, ∑ ℓ : L k, marginalWeight π k ℓ * β k ℓ = 0 :=
  by simp_rw [isAbcMain_iff, sum_marginalWeight_mul]
/-- Abundance-based constraints (ABCs) on continuous-categorical interactions. -/
def IsAbcCtsInt (π : (∀ k : K, L k) → ℝ) (γCts : J → ∀ k : K, L k → ℝ) : Prop :=
  ∀ j : J, ∀ k : K, ∑ c, π c * γCts j k (c k) = 0
@[simp, grind =] lemma isAbcCtsInt_iff (π : (∀ k : K, L k) → ℝ) (γCts : J → ∀ k : K, L k → ℝ) :
    IsAbcCtsInt π γCts ↔ ∀ j : J, ∀ k : K, ∑ c, π c * γCts j k (c k) = 0 := Iff.rfl
/-- Marginal reformulation $\sum_\ell \pi_{k, \ell} \gamma_{j,k,\ell} = 0$ of `IsAbcCtsInt`. -/
theorem isAbcCtsInt_iff_marginal [∀ k, DecidableEq (L k)] (π : (∀ k : K, L k) → ℝ)
    (γCts : J → ∀ k : K, L k → ℝ) :
    IsAbcCtsInt π γCts ↔ ∀ j : J, ∀ k : K, ∑ ℓ : L k, marginalWeight π k ℓ * γCts j k ℓ = 0 := by
  simp_rw [isAbcCtsInt_iff, sum_marginalWeight_mul]
/-- Under `IsAbcCtsInt` and $\sum_c \pi_c = 1$, $\alpha_j = \mathbb{E}_\pi\{\mu'_{x_j}(C)\}$. -/
theorem abc_main_slope_eq_expectation {π : (∀ k : K, L k) → ℝ} {γCts : J → ∀ k : K, L k → ℝ}
    (hπ : ∑ c, π c = 1) (hγ : IsAbcCtsInt π γCts) (α : J → ℝ) (j : J) :
    ∑ c, π c * catModifiedSlope α γCts j c = α j := by
  have hsum : ∑ c, π c * (∑ k : K, γCts j k (c k)) = 0 := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun k _ ↦ (isAbcCtsInt_iff π γCts).mp hγ j k
  calc
    ∑ c, π c * catModifiedSlope α γCts j c
        = (∑ c, π c) * α j + ∑ c, π c * (∑ k : K, γCts j k (c k)) := by
          simp_rw [catModifiedSlope_apply, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    _ = α j := by rw [hπ, hsum, one_mul, add_zero]
/-- Empirical specialization of `abc_main_slope_eq_expectation` for `sampleJointProp C`. -/
theorem sample_abc_main_slope_eq_expectation [Fintype ι] [Nonempty ι] [∀ k, DecidableEq (L k)]
    {C : ι → ∀ k : K, L k} {γCts : J → ∀ k : K, L k → ℝ}
    (hγ : IsAbcCtsInt (sampleJointProp C) γCts) (α : J → ℝ) (j : J) :
    ∑ c, sampleJointProp C c * catModifiedSlope α γCts j c = α j :=
  abc_main_slope_eq_expectation (sum_sampleJointProp C) hγ α j
/-- Partial-dependence interaction deviation formula isolating $\gamma_{j,k,\ell}$. -/
theorem abc_interaction_eq_partial_dep_diff {π : (∀ k : K, L k) → ℝ}
    {γCts : J → ∀ k : K, L k → ℝ} (hπ : ∑ c, π c = 1) (hγ : IsAbcCtsInt π γCts)
    (α : J → ℝ) (j : J) (k : K) (ℓ : L k) :
    (∑ c, π c * catModifiedSlope α γCts j (Function.update c k ℓ)) -
      (∑ c, π c * catModifiedSlope α γCts j c) = γCts j k ℓ := by
  have hpt : ∀ c : ∀ k : K, L k,
      catModifiedSlope α γCts j (Function.update c k ℓ) - catModifiedSlope α γCts j c =
        γCts j k ℓ - γCts j k (c k) := fun c ↦ by
    simp only [catModifiedSlope_apply, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single k]
    · simp
    · intro k' _ hk'; simp [Function.update_of_ne hk']
    · intro hk; exact False.elim (hk (Finset.mem_univ k))
  have hγk := (isAbcCtsInt_iff π γCts).mp hγ j k; rw [← Finset.sum_sub_distrib]
  simp_rw [← mul_sub, hpt, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [hπ, hγk]; ring
end MarginalAbc

section PairwiseAbc
variable {ι R S : Type*}
/-- Conditional expectation over $R$ given $S = s$ under pairwise weights $\pi_2$. -/
noncomputable def condExpFirst [Fintype R] (π₂ : R → S → ℝ) (γ : R → S → ℝ) (s : S) : ℝ :=
  ∑ r : R, (π₂ r s / ∑ r' : R, π₂ r' s) * γ r s
lemma condExpFirst_def [Fintype R] (π₂ : R → S → ℝ) (γ : R → S → ℝ) :
    condExpFirst π₂ γ = fun s ↦ ∑ r : R, (π₂ r s / ∑ r' : R, π₂ r' s) * γ r s := rfl
@[simp, grind =] lemma condExpFirst_apply [Fintype R] (π₂ : R → S → ℝ) (γ : R → S → ℝ) (s : S) :
    condExpFirst π₂ γ s = ∑ r : R, (π₂ r s / ∑ r' : R, π₂ r' s) * γ r s := rfl
/-- Conditional expectation over $S$ given $R = r$ under pairwise weights $\pi_2$. -/
noncomputable def condExpSecond [Fintype S] (π₂ : R → S → ℝ) (γ : R → S → ℝ) (r : R) : ℝ :=
  ∑ s : S, (π₂ r s / ∑ s' : S, π₂ r s') * γ r s
lemma condExpSecond_def [Fintype S] (π₂ : R → S → ℝ) (γ : R → S → ℝ) :
    condExpSecond π₂ γ = fun r ↦ ∑ s : S, (π₂ r s / ∑ s' : S, π₂ r s') * γ r s := rfl
@[simp, grind =] lemma condExpSecond_apply [Fintype S] (π₂ : R → S → ℝ) (γ : R → S → ℝ) (r : R) :
    condExpSecond π₂ γ r = ∑ s : S, (π₂ r s / ∑ s' : S, π₂ r s') * γ r s := rfl
/-- Unconditional equivalence `condExpFirst π₂ γ s = 0 ↔ ∑ r, π₂ r s * γ r s = 0`. -/
theorem condExpFirst_eq_zero_iff [Fintype R] {π₂ : R → S → ℝ} (hπ : ∀ r s, 0 ≤ π₂ r s)
    (γ : R → S → ℝ) (s : S) : condExpFirst π₂ γ s = 0 ↔ ∑ r : R, π₂ r s * γ r s = 0 := by
  have hdiv : condExpFirst π₂ γ s = (∑ r : R, π₂ r s * γ r s) / ∑ r' : R, π₂ r' s := by
    simp only [condExpFirst_apply, div_mul_eq_mul_div, ← Finset.sum_div]
  rw [hdiv]; by_cases hm : ∑ r' : R, π₂ r' s = 0
  · have hr0 : ∀ r : R, π₂ r s = 0 := fun r ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun r' _ ↦ hπ r' s).mp hm r (Finset.mem_univ r)
    simp [hr0]
  · exact div_eq_zero_iff.trans (or_iff_left hm)
/-- Unconditional equivalence `condExpSecond π₂ γ r = 0 ↔ ∑ s, π₂ r s * γ r s = 0`. -/
theorem condExpSecond_eq_zero_iff [Fintype S] {π₂ : R → S → ℝ} (hπ : ∀ r s, 0 ≤ π₂ r s)
    (γ : R → S → ℝ) (r : R) : condExpSecond π₂ γ r = 0 ↔ ∑ s : S, π₂ r s * γ r s = 0 := by
  simpa only [condExpFirst_apply, condExpSecond_apply] using
    condExpFirst_eq_zero_iff (π₂ := fun s r ↦ π₂ r s) (fun s r ↦ hπ r s) (fun s r ↦ γ r s) r
private lemma condExpFirst_eq_zero_iff_of_pos [Fintype R] {π₂ : R → S → ℝ} {s : S}
    (hs : 0 < ∑ r : R, π₂ r s) (γ : R → S → ℝ) :
    condExpFirst π₂ γ s = 0 ↔ ∑ r : R, π₂ r s * γ r s = 0 := by
  rw [condExpFirst_apply]; simp only [div_mul_eq_mul_div, ← Finset.sum_div]
  exact ⟨fun h ↦ (div_eq_zero_iff.mp h).resolve_right hs.ne',
    fun h ↦ (div_eq_iff hs.ne').mpr (by rw [zero_mul, h])⟩
private lemma condExpSecond_eq_zero_iff_of_pos [Fintype S] {π₂ : R → S → ℝ} {r : R}
    (hr : 0 < ∑ s : S, π₂ r s) (γ : R → S → ℝ) :
    condExpSecond π₂ γ r = 0 ↔ ∑ s : S, π₂ r s * γ r s = 0 :=
  condExpFirst_eq_zero_iff_of_pos (π₂ := fun s r ↦ π₂ r s) hr (fun s r ↦ γ r s)
variable [Fintype R] [Fintype S]
/-- Pairwise categorical-categorical ABCs via conditional proportions (`condExpFirst`/`Second`). -/
def IsAbcCatCatPair (π₂ : R → S → ℝ) (γ : R → S → ℝ) : Prop :=
  (∀ s : S, condExpFirst π₂ γ s = 0) ∧ ∀ r : R, condExpSecond π₂ γ r = 0
@[simp, grind =] lemma isAbcCatCatPair_iff (π₂ : R → S → ℝ) (γ : R → S → ℝ) :
    IsAbcCatCatPair π₂ γ ↔
      (∀ s : S, condExpFirst π₂ γ s = 0) ∧ ∀ r : R, condExpSecond π₂ γ r = 0 := Iff.rfl
/-- Joint-weight formulation of pairwise categorical-categorical ABCs. -/
def IsAbcCatCatJoint (π₂ : R → S → ℝ) (γ : R → S → ℝ) : Prop :=
  (∀ s : S, ∑ r : R, π₂ r s * γ r s = 0) ∧ ∀ r : R, ∑ s : S, π₂ r s * γ r s = 0
@[simp, grind =] lemma isAbcCatCatJoint_iff (π₂ : R → S → ℝ) (γ : R → S → ℝ) :
    IsAbcCatCatJoint π₂ γ ↔
      (∀ s : S, ∑ r : R, π₂ r s * γ r s = 0) ∧ ∀ r : R, ∑ s : S, π₂ r s * γ r s = 0 := Iff.rfl
/-- Exact equivalence between `IsAbcCatCatPair` and `IsAbcCatCatJoint` for nonnegative weights. -/
theorem isAbcCatCatPair_iff_joint {π₂ : R → S → ℝ} (hπ : ∀ r s, 0 ≤ π₂ r s) (γ : R → S → ℝ) :
    IsAbcCatCatPair π₂ γ ↔ IsAbcCatCatJoint π₂ γ := by
  simp_rw [isAbcCatCatPair_iff, isAbcCatCatJoint_iff, condExpFirst_eq_zero_iff hπ,
    condExpSecond_eq_zero_iff hπ]
/-- Combined-factor ABC consistency for two-way ANOVA under nonnegative joint weights $\pi_2$. -/
theorem abc_twoWay_combined_eq_zero {π₂ : R → S → ℝ} (hπ_nonneg : ∀ r s, 0 ≤ π₂ r s)
    {β₁ : R → ℝ} {β₂ : S → ℝ} {γ : R → S → ℝ} (hβ₁ : ∑ r : R, (∑ s : S, π₂ r s) * β₁ r = 0)
    (hβ₂ : ∑ s : S, (∑ r : R, π₂ r s) * β₂ s = 0) (hγ : IsAbcCatCatPair π₂ γ) :
    ∑ r : R, ∑ s : S, π₂ r s * (β₁ r + β₂ s + γ r s) = 0 := by
  have hjoint := (isAbcCatCatJoint_iff _ _).mp ((isAbcCatCatPair_iff_joint hπ_nonneg γ).mp hγ)
  have h1 : ∑ r : R, ∑ s : S, π₂ r s * β₁ r = 0 := by simpa only [Finset.sum_mul] using hβ₁
  have h2 : ∑ r : R, ∑ s : S, π₂ r s * β₂ s = 0 := by
    rw [Finset.sum_comm]; simpa only [Finset.sum_mul] using hβ₂
  have h3 : ∑ r : R, ∑ s : S, π₂ r s * γ r s = 0 := Finset.sum_eq_zero fun r _ ↦ hjoint.2 r
  simp_rw [mul_add, Finset.sum_add_distrib]; linarith
/-- Two-way ANOVA intercept identification $\sum_{r, s} \pi_{r, s} \mu(r, s) = \alpha_0$. -/
theorem abc_twoWay_intercept_eq_expectation {π₂ : R → S → ℝ} (hπ_nonneg : ∀ r s, 0 ≤ π₂ r s)
    (hπ_sum : ∑ r : R, ∑ s : S, π₂ r s = 1) {β₁ : R → ℝ} {β₂ : S → ℝ} {γ : R → S → ℝ}
    (hβ₁ : ∑ r : R, (∑ s : S, π₂ r s) * β₁ r = 0)
    (hβ₂ : ∑ s : S, (∑ r : R, π₂ r s) * β₂ s = 0) (hγ : IsAbcCatCatPair π₂ γ) (α₀ : ℝ) :
    ∑ r : R, ∑ s : S, π₂ r s * twoWayCatModReg α₀ β₁ β₂ γ r s = α₀ := by
  have hcomb := abc_twoWay_combined_eq_zero hπ_nonneg hβ₁ hβ₂ hγ
  have hsplit : ∀ r s, π₂ r s * twoWayCatModReg α₀ β₁ β₂ γ r s =
      π₂ r s * α₀ + π₂ r s * (β₁ r + β₂ s + γ r s) := fun r s ↦ by
    simp only [twoWayCatModReg_apply]; ring
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_mul]; rw [hπ_sum, one_mul, hcomb, add_zero]
/-- Omitted categorical-categorical constraint theorem: under positive marginal weights, if
`condExpFirst π₂ γ s = 0` for all $s$ and `condExpSecond π₂ γ r = 0` for all $r \ne r_0$, then
`condExpSecond π₂ γ r₀ = 0`. -/
theorem abc_cat_cat_omitted_constraint {π₂ : R → S → ℝ} (hmarg₁ : ∀ s : S, 0 < ∑ r : R, π₂ r s)
    (hmarg₂ : ∀ r : R, 0 < ∑ s : S, π₂ r s) {γ : R → S → ℝ} {r₀ : R}
    (hfirst : ∀ s : S, condExpFirst π₂ γ s = 0)
    (hsecond : ∀ r : R, r ≠ r₀ → condExpSecond π₂ γ r = 0) : condExpSecond π₂ γ r₀ = 0 := by
  classical
  rw [condExpSecond_eq_zero_iff_of_pos (hmarg₂ r₀)]
  have htot : ∑ r : R, ∑ s : S, π₂ r s * γ r s = 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun s _ ↦
      (condExpFirst_eq_zero_iff_of_pos (hmarg₁ s) γ).mp (hfirst s)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r₀)] at htot
  have herase : ∑ r ∈ Finset.univ.erase r₀, ∑ s : S, π₂ r s * γ r s = 0 :=
    Finset.sum_eq_zero fun r hr ↦
      (condExpSecond_eq_zero_iff_of_pos (hmarg₂ r) γ).mp (hsecond r (Finset.ne_of_mem_erase hr))
  linarith
/-- Enforcing $|R| + |S| - 1$ conditional-proportion constraints under positive marginal weights
implies `IsAbcCatCatPair π₂ γ`. -/
theorem isAbcCatCatPair_of_omitted_second {π₂ : R → S → ℝ} (hmarg₁ : ∀ s : S, 0 < ∑ r : R, π₂ r s)
    (hmarg₂ : ∀ r : R, 0 < ∑ s : S, π₂ r s) {γ : R → S → ℝ} (r₀ : R)
    (hfirst : ∀ s : S, condExpFirst π₂ γ s = 0)
    (hsecond : ∀ r : R, r ≠ r₀ → condExpSecond π₂ γ r = 0) : IsAbcCatCatPair π₂ γ := by
  rw [isAbcCatCatPair_iff]; refine ⟨hfirst, fun r ↦ ?_⟩; by_cases hr : r = r₀
  · subst hr; exact abc_cat_cat_omitted_constraint hmarg₁ hmarg₂ hfirst hsecond
  · exact hsecond r hr
/-- Empirical specialization of `abc_cat_cat_omitted_constraint` for `jointLevelProp r s` when all
marginal categories of $r$ and $s$ are observed. -/
theorem sample_abc_cat_cat_omitted_constraint [Fintype ι] [DecidableEq R] [DecidableEq S]
    {r : ι → R} {s : ι → S} (hr : ∀ ℓ₁ : R, ∃ i : ι, r i = ℓ₁)
    (hs : ∀ ℓ₂ : S, ∃ i : ι, s i = ℓ₂) {γ : R → S → ℝ} {r₀ : R}
    (hfirst : ∀ ℓ₂ : S, condExpFirst (jointLevelProp r s) γ ℓ₂ = 0)
    (hsecond : ∀ ℓ₁ : R, ℓ₁ ≠ r₀ → condExpSecond (jointLevelProp r s) γ ℓ₁ = 0) :
    condExpSecond (jointLevelProp r s) γ r₀ = 0 :=
  abc_cat_cat_omitted_constraint
    (fun ℓ₂ ↦ by rw [sum_jointLevelProp_left]; exact levelProp_pos (hs ℓ₂))
    (fun ℓ₁ ↦ by rw [sum_jointLevelProp_right]; exact levelProp_pos (hr ℓ₁)) hfirst hsecond
end PairwiseAbc
section MultiFactorAbc
variable {ι J K : Type*} [Fintype K] [LinearOrder K] {L : K → Type*}
  [∀ k, Fintype (L k)] [∀ k, DecidableEq (L k)]
/-- Pairwise categorical-categorical ABCs across all ordered factor pairs $k < k'$. -/
def IsAbcCatCat (π : (∀ k : K, L k) → ℝ) (γCat : ∀ k k' : K, L k → L k' → ℝ) : Prop :=
  ∀ k k' : K, k < k' → IsAbcCatCatPair (pairWeight π k k') (γCat k k')
@[simp, grind =] lemma isAbcCatCat_iff (π : (∀ k : K, L k) → ℝ)
    (γCat : ∀ k k' : K, L k → L k' → ℝ) : IsAbcCatCat π γCat ↔
      ∀ k k' : K, k < k' → IsAbcCatCatPair (pairWeight π k k') (γCat k k') := Iff.rfl
/-- Conditional expectation `condExpFirst (pairWeight π k k')` equals the `condWeight₁₂`-weighted
sum over `L k`. -/
theorem condExpFirst_pairWeight_eq_sum_condWeight₁₂ (π : (∀ k : K, L k) → ℝ) (k k' : K)
    (γ : L k → L k' → ℝ) (ℓ' : L k') :
    condExpFirst (pairWeight π k k') γ ℓ' = ∑ ℓ : L k, condWeight₁₂ π k k' ℓ ℓ' * γ ℓ ℓ' := by
  simp only [condExpFirst_apply, sum_pairWeight_left, condWeight₁₂_apply]
/-- Conditional expectation `condExpSecond (pairWeight π k k')` equals the `condWeight₂₁`-weighted
sum over `L k'`. -/
theorem condExpSecond_pairWeight_eq_sum_condWeight₂₁ (π : (∀ k : K, L k) → ℝ) (k k' : K)
    (γ : L k → L k' → ℝ) (ℓ : L k) :
    condExpSecond (pairWeight π k k') γ ℓ = ∑ ℓ' : L k', condWeight₂₁ π k k' ℓ ℓ' * γ ℓ ℓ' := by
  simp only [condExpSecond_apply, sum_pairWeight_right, condWeight₂₁_apply]
/-- Characterization of `IsAbcCatCat` directly via conditional weights `condWeight₁₂` and
`condWeight₂₁`. -/
theorem isAbcCatCat_iff_condWeight (π : (∀ k : K, L k) → ℝ)
    (γCat : ∀ k k' : K, L k → L k' → ℝ) :
    IsAbcCatCat π γCat ↔ ∀ k k' : K, k < k' →
      (∀ ℓ' : L k', ∑ ℓ : L k, condWeight₁₂ π k k' ℓ ℓ' * γCat k k' ℓ ℓ' = 0) ∧
      (∀ ℓ : L k, ∑ ℓ' : L k', condWeight₂₁ π k k' ℓ ℓ' * γCat k k' ℓ ℓ' = 0) := by
  simp_rw [isAbcCatCat_iff, isAbcCatCatPair_iff, condExpFirst_pairWeight_eq_sum_condWeight₁₂,
    condExpSecond_pairWeight_eq_sum_condWeight₂₁]
/-- Under `IsAbcMain` and `IsAbcCatCat`, $\alpha_0 = \mathbb{E}_\pi\{\mu(0, C)\}$. -/
theorem abc_intercept_eq_expectation [Fintype J] {π : (∀ k : K, L k) → ℝ}
    {β : ∀ k : K, L k → ℝ} {γCat : ∀ k k' : K, L k → L k' → ℝ}
    (hπ_nonneg : ∀ c, 0 ≤ π c) (hπ_sum : ∑ c, π c = 1) (hβ : IsAbcMain π β)
    (hγCat : IsAbcCatCat π γCat) (α₀ : ℝ) (α : J → ℝ) (γCts : J → ∀ k : K, L k → ℝ) :
    ∑ c, π c * catModifiedReg α₀ α β γCts γCat 0 c = α₀ := by
  have hmain : ∑ c, π c * (∑ k : K, β k (c k)) = 0 := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun k _ ↦ (isAbcMain_iff π β).mp hβ k
  have hpair : ∑ c, π c * (∑ k : K, ∑ k' ∈ Finset.univ.filter (k < ·),
      γCat k k' (c k) (c k')) = 0 := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun k' hk' ↦ ?_
    rw [← sum_pairWeight_mul π k k' (γCat k k')]
    have hjoint := (isAbcCatCatJoint_iff _ _).mp
      ((isAbcCatCatPair_iff_joint (pairWeight_nonneg hπ_nonneg k k') (γCat k k')).mp
        ((isAbcCatCat_iff π γCat).mp hγCat k k' (Finset.mem_filter.mp hk').2))
    exact Finset.sum_eq_zero fun ℓ _ ↦ hjoint.2 ℓ
  calc
    ∑ c, π c * catModifiedReg α₀ α β γCts γCat 0 c
        = (∑ c, π c) * α₀ + (∑ c, π c * ∑ k : K, β k (c k)) +
          ∑ c, π c * ∑ k : K, ∑ k' ∈ Finset.univ.filter (k < ·), γCat k k' (c k) (c k') := by
          simp_rw [catModifiedReg_zero, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    _ = α₀ := by rw [hπ_sum, hmain, hpair]; ring
/-- Empirical specialization of `abc_intercept_eq_expectation` for `sampleJointProp C`. -/
theorem sample_abc_intercept_eq_expectation [Fintype ι] [Nonempty ι] [Fintype J]
    {C : ι → ∀ k : K, L k} {β : ∀ k : K, L k → ℝ} {γCat : ∀ k k' : K, L k → L k' → ℝ}
    (hβ : IsAbcMain (sampleJointProp C) β) (hγCat : IsAbcCatCat (sampleJointProp C) γCat)
    (α₀ : ℝ) (α : J → ℝ) (γCts : J → ∀ k : K, L k → ℝ) :
    ∑ c, sampleJointProp C c * catModifiedReg α₀ α β γCts γCat 0 c = α₀ :=
  abc_intercept_eq_expectation (sampleJointProp_nonneg C) (sum_sampleJointProp C) hβ hγCat
    α₀ α γCts
end MultiFactorAbc
/-! ### Appendix B: Generalized Linear Models with Abundance-Based Constraints -/
section LogitPrimitives
/-- Odds ratio map $\mathrm{odds}(p) = p / (1 - p)$ for Bernoulli success probability $p$. -/
noncomputable def odds (p : ℝ) : ℝ := p / (1 - p)
lemma odds_def : odds = fun p ↦ p / (1 - p) := rfl
@[simp, grind =] lemma odds_apply (p : ℝ) : odds p = p / (1 - p) := rfl
lemma odds_pos {p : ℝ} (hp : p ∈ Set.Ioo 0 1) : 0 < odds p := div_pos hp.1 (sub_pos.mpr hp.2)
/-- Canonical logistic regression link $\mathrm{logit}(p) = \log(p / (1 - p))$. -/
noncomputable def logitLink (p : ℝ) : ℝ := Real.log (odds p)
lemma logitLink_def : logitLink = fun p ↦ Real.log (odds p) := rfl
@[simp, grind =] lemma logitLink_apply (p : ℝ) : logitLink p = Real.log (odds p) := rfl
/-- Logit difference equals the log-odds-ratio for $p_1, p_0 \in (0, 1)$. -/
theorem logitLink_sub_eq_log_odds_ratio {p₁ p₀ : ℝ} (hp₁ : p₁ ∈ Set.Ioo 0 1)
    (hp₀ : p₀ ∈ Set.Ioo 0 1) : logitLink p₁ - logitLink p₀ = Real.log (odds p₁ / odds p₀) := by
  simp only [logitLink_apply]; exact (Real.log_div (odds_pos hp₁).ne' (odds_pos hp₀).ne').symm
end LogitPrimitives
section GeneralizedLinearModels
variable {J K : Type*} [Fintype J] [Fintype K] [LinearOrder K] [DecidableEq J] {L : K → Type*}
  {μ : (J → ℝ) → (∀ k : K, L k) → ℝ} {α₀ : ℝ} {α : J → ℝ} {β : ∀ k : K, L k → ℝ}
  {γCts : J → ∀ k : K, L k → ℝ} {γCat : ∀ k k' : K, L k → L k' → ℝ}
/-- Link-scale unit-increment difference $g\{\mu(x_j + 1, x_{-j}, c)\} - g\{\mu(x, c)\}$. -/
theorem glm_link_slope_diff {g : ℝ → ℝ}
    (hlink : ∀ x c, g (μ x c) = catModifiedReg α₀ α β γCts γCat x c)
    (x : J → ℝ) (c : ∀ k : K, L k) (j : J) :
    g (μ (Function.update x j (x j + 1)) c) - g (μ x c) = α j + ∑ k : K, γCts j k (c k) := by
  rw [hlink, hlink, catModifiedReg_slope_eq, catModifiedSlope_apply]
/-- GLM main continuous effect $\alpha_j$ equals the abundance-weighted link-scale increment. -/
theorem glm_abc_main_slope_eq_expectation [∀ k, Fintype (L k)] {g : ℝ → ℝ}
    {π : (∀ k : K, L k) → ℝ} (hlink : ∀ x c, g (μ x c) = catModifiedReg α₀ α β γCts γCat x c)
    (hπ : ∑ c, π c = 1) (hγ : IsAbcCtsInt π γCts) (x : J → ℝ) (j : J) :
    ∑ c, π c * (g (μ (Function.update x j (x j + 1)) c) - g (μ x c)) = α j := by
  have hpt : ∀ c, g (μ (Function.update x j (x j + 1)) c) - g (μ x c) =
      catModifiedSlope α γCts j c := fun c ↦ by rw [hlink, hlink, catModifiedReg_slope_eq]
  simp_rw [hpt]; exact abc_main_slope_eq_expectation hπ hγ α j
/-- Logistic regression group-specific log-odds-ratio identity for a unit increment in $x_j$. -/
theorem logistic_log_odds_ratio_eq_slope
    (hlink : ∀ x c, logitLink (μ x c) = catModifiedReg α₀ α β γCts γCat x c)
    {x : J → ℝ} {c : ∀ k : K, L k} {j : J}
    (hμ₁ : μ (Function.update x j (x j + 1)) c ∈ Set.Ioo 0 1) (hμ₀ : μ x c ∈ Set.Ioo 0 1) :
    Real.log (odds (μ (Function.update x j (x j + 1)) c) / odds (μ x c)) =
      α j + ∑ k : K, γCts j k (c k) := by
  rw [← logitLink_sub_eq_log_odds_ratio hμ₁ hμ₀, glm_link_slope_diff hlink]
/-- Logistic regression group-averaged log-odds-ratio formula for $\alpha_j$ under `IsAbcCtsInt`. -/
theorem logistic_abc_main_slope_eq_log_odds_ratio [∀ k, Fintype (L k)] {π : (∀ k : K, L k) → ℝ}
    (hlink : ∀ x c, logitLink (μ x c) = catModifiedReg α₀ α β γCts γCat x c) {x : J → ℝ} {j : J}
    (hμ₁ : ∀ c, μ (Function.update x j (x j + 1)) c ∈ Set.Ioo 0 1)
    (hμ₀ : ∀ c, μ x c ∈ Set.Ioo 0 1) (hπ : ∑ c, π c = 1) (hγ : IsAbcCtsInt π γCts) :
    ∑ c, π c * Real.log (odds (μ (Function.update x j (x j + 1)) c) / odds (μ x c)) = α j := by
  have hpt : ∀ c, Real.log (odds (μ (Function.update x j (x j + 1)) c) / odds (μ x c)) =
      logitLink (μ (Function.update x j (x j + 1)) c) - logitLink (μ x c) := fun c ↦
    (logitLink_sub_eq_log_odds_ratio (hμ₁ c) (hμ₀ c)).symm
  simp_rw [hpt]; exact glm_abc_main_slope_eq_expectation hlink hπ hγ x j
/-- Poisson regression group-specific log-ratio identity under strictly positive mean rates. -/
theorem poisson_log_ratio_eq_slope
    (hlink : ∀ x c, Real.log (μ x c) = catModifiedReg α₀ α β γCts γCat x c)
    {x : J → ℝ} {c : ∀ k : K, L k} {j : J}
    (hμ₁ : 0 < μ (Function.update x j (x j + 1)) c) (hμ₀ : 0 < μ x c) :
    Real.log (μ (Function.update x j (x j + 1)) c / μ x c) = α j + ∑ k : K, γCts j k (c k) := by
  rw [Real.log_div hμ₁.ne' hμ₀.ne', glm_link_slope_diff hlink]
/-- Poisson regression group-averaged log-ratio formula for $\alpha_j$ under `IsAbcCtsInt`. -/
theorem poisson_abc_main_slope_eq_log_ratio [∀ k, Fintype (L k)] {π : (∀ k : K, L k) → ℝ}
    (hlink : ∀ x c, Real.log (μ x c) = catModifiedReg α₀ α β γCts γCat x c) {x : J → ℝ} {j : J}
    (hμ₁ : ∀ c, 0 < μ (Function.update x j (x j + 1)) c) (hμ₀ : ∀ c, 0 < μ x c)
    (hπ : ∑ c, π c = 1) (hγ : IsAbcCtsInt π γCts) :
    ∑ c, π c * Real.log (μ (Function.update x j (x j + 1)) c / μ x c) = α j := by
  have hpt : ∀ c, Real.log (μ (Function.update x j (x j + 1)) c / μ x c) =
      Real.log (μ (Function.update x j (x j + 1)) c) - Real.log (μ x c) := fun c ↦
    Real.log_div (hμ₁ c).ne' (hμ₀ c).ne'
  simp_rw [hpt]; exact glm_abc_main_slope_eq_expectation hlink hπ hγ x j
/-- Exponentiated weighted geometric mean odds-ratio interpretation for $\alpha_j$ in logistic
regression under `IsAbcCtsInt`. -/
theorem logistic_abc_exp_main_slope_eq_geom_mean [∀ k, Fintype (L k)] {π : (∀ k : K, L k) → ℝ}
    (hlink : ∀ x c, logitLink (μ x c) = catModifiedReg α₀ α β γCts γCat x c) {x : J → ℝ} {j : J}
    (hμ₁ : ∀ c, μ (Function.update x j (x j + 1)) c ∈ Set.Ioo 0 1)
    (hμ₀ : ∀ c, μ x c ∈ Set.Ioo 0 1) (hπ : ∑ c, π c = 1) (hγ : IsAbcCtsInt π γCts) :
    Real.exp (α j) = ∏ c, (odds (μ (Function.update x j (x j + 1)) c) / odds (μ x c)) ^ π c := by
  rw [← logistic_abc_main_slope_eq_log_odds_ratio hlink hμ₁ hμ₀ hπ hγ, Real.exp_sum]
  refine Finset.prod_congr rfl fun c _ ↦ ?_
  rw [Real.rpow_def_of_pos (div_pos (odds_pos (hμ₁ c)) (odds_pos (hμ₀ c))), mul_comm]
/-- Exponentiated weighted geometric mean rate-ratio interpretation for $\alpha_j$ in Poisson
regression under `IsAbcCtsInt`. -/
theorem poisson_abc_exp_main_slope_eq_geom_mean [∀ k, Fintype (L k)] {π : (∀ k : K, L k) → ℝ}
    (hlink : ∀ x c, Real.log (μ x c) = catModifiedReg α₀ α β γCts γCat x c) {x : J → ℝ} {j : J}
    (hμ₁ : ∀ c, 0 < μ (Function.update x j (x j + 1)) c) (hμ₀ : ∀ c, 0 < μ x c)
    (hπ : ∑ c, π c = 1) (hγ : IsAbcCtsInt π γCts) :
    Real.exp (α j) = ∏ c, (μ (Function.update x j (x j + 1)) c / μ x c) ^ π c := by
  rw [← poisson_abc_main_slope_eq_log_ratio hlink hμ₁ hμ₀ hπ hγ, Real.exp_sum]
  refine Finset.prod_congr rfl fun c _ ↦ ?_
  rw [Real.rpow_def_of_pos (div_pos (hμ₁ c) (hμ₀ c)), mul_comm]
end GeneralizedLinearModels

section NonvacuityWitness

/-- Joint non-degenerate non-vacuity witness on `J = Fin 2`, `K = Fin 2`, `L := fun _ ↦ Fin 2`,
and an unbalanced $5$-observation empirical distribution `sampleJointProp C` with marginal
proportions `(2/5, 3/5)` and `(3/5, 2/5)` showing nonzero parameters jointly satisfy RGE, STZ, and
ABC constraints together with the implied slope, interaction, and intercept identifications. -/
theorem identification_constraints_nonvacuity_witness :
    let C : Fin 5 → ∀ _ : Fin 2, Fin 2 := ![![0, 0], ![0, 1], ![1, 0], ![1, 0], ![1, 1]]
    let π := sampleJointProp (L := fun _ ↦ Fin 2) C
    ∃ (ref : ∀ _ : Fin 2, Fin 2)
      (β_rge : ∀ _ : Fin 2, Fin 2 → ℝ)
      (γCts_rge : Fin 2 → ∀ _ : Fin 2, Fin 2 → ℝ)
      (γCat_rge : ∀ _ _ : Fin 2, Fin 2 → Fin 2 → ℝ)
      (β_stz : ∀ _ : Fin 2, Fin 2 → ℝ)
      (γCts_stz : Fin 2 → ∀ _ : Fin 2, Fin 2 → ℝ)
      (γCat_stz : ∀ _ _ : Fin 2, Fin 2 → Fin 2 → ℝ)
      (β_abc : ∀ _ : Fin 2, Fin 2 → ℝ)
      (γCts_abc : Fin 2 → ∀ _ : Fin 2, Fin 2 → ℝ)
      (γCat_abc : ∀ _ _ : Fin 2, Fin 2 → Fin 2 → ℝ)
      (α₀ : ℝ) (α : Fin 2 → ℝ),
      sampleMarginalProp (L := fun _ ↦ Fin 2) C 0 0 = 2 / 5 ∧
      sampleMarginalProp (L := fun _ ↦ Fin 2) C 0 1 = 3 / 5 ∧
      sampleMarginalProp (L := fun _ ↦ Fin 2) C 1 0 = 3 / 5 ∧
      sampleMarginalProp (L := fun _ ↦ Fin 2) C 1 1 = 2 / 5 ∧
      IsRefGroupMain (L := fun _ ↦ Fin 2) ref β_rge ∧
      IsRefGroupCatMod (J := Fin 2) (L := fun _ ↦ Fin 2) ref β_rge γCts_rge γCat_rge ∧
      (∀ k, β_rge k 1 ≠ 0) ∧ (∀ j k, γCts_rge j k 1 ≠ 0) ∧ γCat_rge 0 1 1 1 ≠ 0 ∧
      IsSumToZeroMain (L := fun _ ↦ Fin 2) β_stz ∧
      IsSumToZeroCatMod (J := Fin 2) (L := fun _ ↦ Fin 2) β_stz γCts_stz γCat_stz ∧
      (∀ k, β_stz k 0 ≠ 0) ∧ (∀ j k, γCts_stz j k 0 ≠ 0) ∧ γCat_stz 0 1 0 0 ≠ 0 ∧
      IsAbcMain (L := fun _ ↦ Fin 2) π β_abc ∧
      IsAbcCtsInt (J := Fin 2) (L := fun _ ↦ Fin 2) π γCts_abc ∧
      IsAbcCatCat (L := fun _ ↦ Fin 2) π γCat_abc ∧
      (∀ k ℓ, β_abc k ℓ ≠ 0) ∧
      (∀ j k ℓ, γCts_abc j k ℓ ≠ 0) ∧
      (∀ ℓ ℓ', γCat_abc 0 1 ℓ ℓ' ≠ 0) ∧
      α₀ ≠ 0 ∧ (∀ j, α j ≠ 0) ∧
      (∀ j, catModifiedSlope (L := fun _ ↦ Fin 2) α γCts_rge j ref = α j) ∧
      catModifiedReg (L := fun _ ↦ Fin 2) α₀ α β_rge γCts_rge γCat_rge 0 ref = α₀ ∧
      (∀ j, ∑ c, π c * catModifiedSlope (L := fun _ ↦ Fin 2) α γCts_abc j c = α j) ∧
      (∀ j k ℓ,
        (∑ c, π c * catModifiedSlope (L := fun _ ↦ Fin 2) α γCts_abc j
            (Function.update c k ℓ)) -
          (∑ c, π c * catModifiedSlope (L := fun _ ↦ Fin 2) α γCts_abc j c) =
          γCts_abc j k ℓ) ∧
      (∑ c, π c * catModifiedReg (L := fun _ ↦ Fin 2) α₀ α β_abc γCts_abc γCat_abc 0 c = α₀) ∧
      catModifiedSlope (L := fun _ ↦ Fin 2) α γCts_abc 0 ![0, 0] ≠ α 0 ∧
      catModifiedReg (L := fun _ ↦ Fin 2) α₀ α β_abc γCts_abc γCat_abc 0 ![0, 0] ≠ α₀ := by
  intro C π
  let ref : ∀ _ : Fin 2, Fin 2 := fun _ ↦ 0
  let β_rge : ∀ _ : Fin 2, Fin 2 → ℝ := fun _ ℓ ↦ if ℓ = 0 then 0 else 1
  let γCts_rge : Fin 2 → ∀ _ : Fin 2, Fin 2 → ℝ := fun _ _ ℓ ↦ if ℓ = 0 then 0 else 1
  let γCat_rge : ∀ _ _ : Fin 2, Fin 2 → Fin 2 → ℝ :=
    fun _ _ ℓ ℓ' ↦ if ℓ = 1 ∧ ℓ' = 1 then 1 else 0
  let β_stz : ∀ _ : Fin 2, Fin 2 → ℝ := fun _ ℓ ↦ if ℓ = 0 then 1 else -1
  let γCts_stz : Fin 2 → ∀ _ : Fin 2, Fin 2 → ℝ := fun _ _ ℓ ↦ if ℓ = 0 then 1 else -1
  let γCat_stz : ∀ _ _ : Fin 2, Fin 2 → Fin 2 → ℝ := fun _ _ ℓ ℓ' ↦ if ℓ = ℓ' then 1 else -1
  let β_abc : ∀ _ : Fin 2, Fin 2 → ℝ :=
    fun k ℓ ↦ if k = 0 then (if ℓ = 0 then 3 else -2) else (if ℓ = 0 then 2 else -3)
  let γCts_abc : Fin 2 → ∀ _ : Fin 2, Fin 2 → ℝ :=
    fun j k ℓ ↦ ((j : ℕ) + 1 : ℝ) * β_abc k ℓ
  let γCat_abc : ∀ _ _ : Fin 2, Fin 2 → Fin 2 → ℝ :=
    fun _ _ ℓ ℓ' ↦ if ℓ = 0 then (if ℓ' = 0 then 2 else -2) else (if ℓ' = 0 then -1 else 2)
  let α₀ : ℝ := 5
  let α : Fin 2 → ℝ := fun j ↦ if j = 0 then 3 else -4
  have hm00 : sampleMarginalProp (L := fun _ ↦ Fin 2) C 0 0 = 2 / 5 := by
    have hc : (Finset.univ.filter fun i : Fin 5 ↦ C i 0 = 0).card = 2 := by
      dsimp only [C]; decide
    rw [sampleMarginalProp_apply, hc]; norm_num
  have hm01 : sampleMarginalProp (L := fun _ ↦ Fin 2) C 0 1 = 3 / 5 := by
    have hc : (Finset.univ.filter fun i : Fin 5 ↦ C i 0 = 1).card = 3 := by
      dsimp only [C]; decide
    rw [sampleMarginalProp_apply, hc]; norm_num
  have hm10 : sampleMarginalProp (L := fun _ ↦ Fin 2) C 1 0 = 3 / 5 := by
    have hc : (Finset.univ.filter fun i : Fin 5 ↦ C i 1 = 0).card = 3 := by
      dsimp only [C]; decide
    rw [sampleMarginalProp_apply, hc]; norm_num
  have hm11 : sampleMarginalProp (L := fun _ ↦ Fin 2) C 1 1 = 2 / 5 := by
    have hc : (Finset.univ.filter fun i : Fin 5 ↦ C i 1 = 1).card = 2 := by
      dsimp only [C]; decide
    rw [sampleMarginalProp_apply, hc]; norm_num
  have hp00 : samplePairProp (L := fun _ ↦ Fin 2) C 0 1 0 0 = 1 / 5 := by
    have hc : (Finset.univ.filter fun i : Fin 5 ↦ C i 0 = 0 ∧ C i 1 = 0).card = 1 := by
      dsimp only [C]; decide
    rw [samplePairProp_apply, hc]; norm_num
  have hp01 : samplePairProp (L := fun _ ↦ Fin 2) C 0 1 0 1 = 1 / 5 := by
    have hc : (Finset.univ.filter fun i : Fin 5 ↦ C i 0 = 0 ∧ C i 1 = 1).card = 1 := by
      dsimp only [C]; decide
    rw [samplePairProp_apply, hc]; norm_num
  have hp10 : samplePairProp (L := fun _ ↦ Fin 2) C 0 1 1 0 = 2 / 5 := by
    have hc : (Finset.univ.filter fun i : Fin 5 ↦ C i 0 = 1 ∧ C i 1 = 0).card = 2 := by
      dsimp only [C]; decide
    rw [samplePairProp_apply, hc]; norm_num
  have hp11 : samplePairProp (L := fun _ ↦ Fin 2) C 0 1 1 1 = 1 / 5 := by
    have hc : (Finset.univ.filter fun i : Fin 5 ↦ C i 0 = 1 ∧ C i 1 = 1).card = 1 := by
      dsimp only [C]; decide
    rw [samplePairProp_apply, hc]; norm_num
  have hrgeMain : IsRefGroupMain (L := fun _ ↦ Fin 2) ref β_rge := by
    intro k; simp [β_rge, ref]
  have hrgeCat : IsRefGroupCatMod (J := Fin 2) (L := fun _ ↦ Fin 2) ref β_rge γCts_rge γCat_rge :=
    ⟨hrgeMain, fun j k ↦ by simp [γCts_rge, ref],
      fun k k' _ ↦ ⟨fun ℓ' ↦ by simp [γCat_rge, ref], fun ℓ ↦ by simp [γCat_rge, ref]⟩⟩
  have hstzMain : IsSumToZeroMain (L := fun _ ↦ Fin 2) β_stz := by
    intro k; simp [Fin.sum_univ_two, β_stz]
  have hstzCat : IsSumToZeroCatMod (J := Fin 2) (L := fun _ ↦ Fin 2) β_stz γCts_stz γCat_stz := by
    refine ⟨hstzMain, fun j k ↦ ?_, fun k k' _ ↦ ⟨fun ℓ' ↦ ?_, fun ℓ ↦ ?_⟩⟩
    · simp [Fin.sum_univ_two, γCts_stz]
    · rw [Fin.sum_univ_two]; fin_cases ℓ' <;> simp [γCat_stz]
    · rw [Fin.sum_univ_two]; fin_cases ℓ <;> simp [γCat_stz]
  have habcMain : IsAbcMain (L := fun _ ↦ Fin 2) π β_abc := by
    rw [isAbcMain_iff_marginal, Fin.forall_fin_two]
    simp only [π, Fin.sum_univ_two, marginalWeight_sampleJointProp, hm00, hm01, hm10, hm11, β_abc]
    norm_num
  have habcCts : IsAbcCtsInt (J := Fin 2) (L := fun _ ↦ Fin 2) π γCts_abc := by
    rw [isAbcCtsInt_iff_marginal]
    simp only [π, Fin.forall_fin_two, Fin.sum_univ_two, marginalWeight_sampleJointProp,
      hm00, hm01, hm10, hm11, γCts_abc, β_abc]
    norm_num
  have habcCat : IsAbcCatCat (L := fun _ ↦ Fin 2) π γCat_abc := by
    rw [isAbcCatCat_iff]
    simp_rw [Fin.forall_fin_two]
    refine ⟨⟨fun h ↦ absurd h (by decide), fun _ ↦ ?_⟩,
      ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide)⟩⟩
    dsimp only [π]
    rw [isAbcCatCatPair_iff_joint
      (pairWeight_nonneg (sampleJointProp_nonneg (L := fun _ ↦ Fin 2) C) 0 1),
      isAbcCatCatJoint_iff]
    simp only [Fin.forall_fin_two, Fin.sum_univ_two, pairWeight_sampleJointProp,
      hp00, hp01, hp10, hp11, γCat_abc]
    norm_num
  refine ⟨ref, β_rge, γCts_rge, γCat_rge, β_stz, γCts_stz, γCat_stz, β_abc, γCts_abc, γCat_abc,
    α₀, α, hm00, hm01, hm10, hm11, hrgeMain, hrgeCat, ?_, ?_, ?_, hstzMain, hstzCat, ?_, ?_, ?_,
    habcMain, habcCts, habcCat, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k; simp [β_rge]
  · intro j k; simp [γCts_rge]
  · simp [γCat_rge]
  · intro k; simp [β_stz]
  · intro j k; simp [γCts_stz]
  · simp [γCat_stz]
  · simp [Fin.forall_fin_two, β_abc]
  · simp [Fin.forall_fin_two, γCts_abc, β_abc]
  · simp [Fin.forall_fin_two, γCat_abc]
  · norm_num [α₀]
  · simp [Fin.forall_fin_two, α]
  · exact fun j ↦ rge_catModifiedSlope_eq (L := fun _ ↦ Fin 2) hrgeCat α j
  · exact rge_catModifiedReg_zero_eq (J := Fin 2) (L := fun _ ↦ Fin 2) hrgeCat α₀ α
  · exact fun j ↦ abc_main_slope_eq_expectation (L := fun _ ↦ Fin 2)
      (sum_sampleJointProp (L := fun _ ↦ Fin 2) C) habcCts α j
  · exact fun j k ℓ ↦ abc_interaction_eq_partial_dep_diff (L := fun _ ↦ Fin 2)
      (sum_sampleJointProp (L := fun _ ↦ Fin 2) C) habcCts α j k ℓ
  · exact abc_intercept_eq_expectation (J := Fin 2) (L := fun _ ↦ Fin 2)
      (sampleJointProp_nonneg (L := fun _ ↦ Fin 2) C)
      (sum_sampleJointProp (L := fun _ ↦ Fin 2) C) habcMain habcCat α₀ α γCts_abc
  · simp [catModifiedSlope_apply, Fin.sum_univ_two, γCts_abc, β_abc, α]; norm_num
  · have h0 : (Finset.univ.filter ((0 : Fin 2) < ·)) = {1} := by decide
    have h1 : (Finset.univ.filter ((1 : Fin 2) < ·)) = ∅ := by decide
    simp [catModifiedReg_apply, Fin.sum_univ_two, h0, h1, α₀, β_abc, γCat_abc]; norm_num

end NonvacuityWitness
end Papers.arxiv_2408_00618
