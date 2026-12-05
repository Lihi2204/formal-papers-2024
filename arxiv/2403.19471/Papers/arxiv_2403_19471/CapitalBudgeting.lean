module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Merve Bodur, Timothy C. Y. Chan, Ian Yihang
   Zhu, "Network Flow Models for Robust Binary Optimization with Selective Adaptability",
   arXiv:2403.19471 (v1), https://arxiv.org/abs/2403.19471. Original paper copyright (c) 2024
   Merve Bodur, Timothy C. Y. Chan, Ian Yihang Zhu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5,
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md.
-/

public import PaperLib.Optimization.DecisionDiagram.KnapsackMerging
public import PaperLib.Optimization.DecisionDiagram.NetworkFlow
public import Papers.arxiv_2403_19471.SelectiveAdaptability

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Capital Budgeting Models and Network Flow Reformulations

Formalization of Section 6.1 (`\label{subsec:capital_budgeting}`, `\label{model:CP}`) and Electronic
Companion Section EC.2.1 (`main.tex` lines 1083–1141) of Merve Bodur, Timothy C. Y. Chan, and
Ian Yihang Zhu, *Network Flow Models for Robust Binary Optimization with Selective Adaptability*,
`arXiv:2403.19471v1`, under standard Lean axioms:

1. **Simplified capital budgeting (`\label{model:CP}`, `main.tex` lines 645–664)**:
   `cbFactorUncertainty`, `cbSimpLinkingSet`, `cbKnapsackSet`, `cbSimpOptVal`, exact negation
   correspondence `cbSimpOptVal_eq_neg_arboOptVal` to Problem (1), relaxed decision-diagram dual
   upper bound `cbSimpOptVal_le_distanceMerged_knapsack` under `greedyDistancePartition Q` and
   `minStateMerge`, and exact reformulation `cbSimpOptVal_eq_exact_knapsack` at `Q = 0`.
2. **Complete capital budgeting and step-by-step network flow derivation (`main.tex` lines
   1083–1141)**:
   `cbCompleteOptVal`, adversarial box LP duality `cbBoxAdversarialDual`, intermediate-dual
   inequality discrepancy disproof `errata_ec2_box_dual_ineq_ne_primal`, relaxed dual upper
   bound `cbCompleteOptVal_le_cbNFOptVal_of_isRelaxedFor`, and exact network flow equivalence
   `cbCompleteOptVal_eq_cbExactNFOptVal`.

See `Papers/arxiv-2403.19471/CapitalBudgetingKAdapt.lean` for Electronic Companion Section EC.2.2
(`\label{ECsub:KAdaptCapital}`, $K$-adaptability MILP, McCormick linearization, and Errata 4a).

## Main declarations

- `cbUnitBox`, `cbFactorUncertainty`, `cbSimpLinkingPairs`, `cbSimpLinkingSet`, `cbKnapsackSet`,
  `cbKnapsackSet_eq_binaryConstraintSet`, `cbSimpPayoff`, `cbSimpRecourseVal`, `cbSimpWorstCaseVal`,
  `cbSimpOptVal`, `cbSimpOptVal_eq_neg_arboOptVal`, `CBSimpNFFeasible`, `cbSimpNFOptVal`,
  `cbSimpOptVal_le_cbSimpNFOptVal_of_isRelaxedFor`, `cbSimpOptVal_eq_cbSimpNFOptVal_of_isExactFor`,
  `cbSimpOptVal_le_distanceMerged_knapsack`, `cbSimpOptVal_eq_exact_knapsack`.
- `cbPackRecourse`, `cbProjY`, `cbProjY0`, `cbProjW0`, `cbCompleteRecourseSet`,
  `cbCompleteLinkingSet`, `cbCompleteFirstStageSet`, `cbExposureVec`, `cbCompletePayoff`,
  `cbCompleteOptVal`, `CBBoxDualFeasible`, `cbBoxDualOptVal`, `cbBoxAdversarialDual`,
  `CBBoxDualIneqFeasible`, `cbBoxDualIneqObjSet`, `errata_ec2_box_dual_ineq_ne_primal`,
  `CBExactNFFeasible`, `cbExactNFOptVal`, `cbCompleteOptVal_le_cbNFOptVal_of_isRelaxedFor`,
  `cbCompleteOptVal_eq_cbExactNFOptVal`.

## Formalization notes

- **EC.2.1 intermediate-dual inequality (`main.tex` line 1119 vs. line 1129)**: In Section EC.2.1,
  the intermediate dual display at line 1119 prints `λ^1_m - λ^2_m ≤ β_m` (`CBBoxDualIneqFeasible`)
  before writing the equality constraint `λ^1_m - λ^2_m = β_m` (`CBBoxDualFeasible`) in the final
  network flow model at line 1129. Since `ξ_m ∈ [-1, 1]` is bounded on both sides without a sign
  restriction `ξ_m ≥ 0`, its dual constraint is an equality; `errata_ec2_box_dual_ineq_ne_primal`
  exhibits a concrete capital budgeting exposure vector (`n = 1`, `M = 1`) where the printed `≤`
  dual gives `0` while the primal box minimum and equality dual both equal `-1`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2403_19471

open Optimization

open scoped Pointwise in
private lemma sInf_neg_image_eq_neg_sSup_image {α : Type*} (s : Set α) (g : α → ℝ) :
    sInf ((fun a ↦ -g a) '' s) = -sSup (g '' s) := by
  have himg : ((fun a ↦ -g a) '' s) = -(g '' s) := by
    ext r; simp only [Set.mem_image, Set.mem_neg]
    exact ⟨by rintro ⟨a, ha, rfl⟩; exact ⟨a, ha, by ring⟩,
      by rintro ⟨a, ha, h⟩; exact ⟨a, ha, by linarith⟩⟩
  rw [himg, Real.sInf_neg]

private lemma sSup_neg_image_eq_neg_sInf_image {α : Type*} (s : Set α) (g : α → ℝ) :
    sSup ((fun a ↦ -g a) '' s) = -sInf (g '' s) := by
  have h := sInf_neg_image_eq_neg_sSup_image s (fun a ↦ -g a); simp only [neg_neg] at h; linarith

private lemma sSup_const_add_image {α : Type*} {s : Set α} (hs : s.Nonempty)
    {g : α → ℝ} (hbdd : BddAbove (g '' s)) (c : ℝ) :
    sSup ((fun a ↦ c + g a) '' s) = c + sSup (g '' s) := by
  have hbdd_c : BddAbove ((fun a ↦ c + g a) '' s) :=
    let ⟨B, hB⟩ := hbdd; ⟨c + B, by rintro _ ⟨a, ha, rfl⟩; linarith [hB ⟨a, ha, rfl⟩]⟩
  refine le_antisymm (csSup_le (hs.image _) fun _ ⟨a, ha, hae⟩ ↦
      hae ▸ by linarith [le_csSup hbdd ⟨a, ha, rfl⟩]) ?_
  have hle : sSup (g '' s) ≤ sSup ((fun a ↦ c + g a) '' s) - c :=
    csSup_le (hs.image _) fun _ ⟨a, ha, hae⟩ ↦ hae ▸ by linarith [le_csSup hbdd_c ⟨a, ha, rfl⟩]
  linarith

private lemma sInf_const_add_image {α : Type*} {s : Set α} (hs : s.Nonempty)
    {g : α → ℝ} (hbdd : BddBelow (g '' s)) (c : ℝ) :
    sInf ((fun a ↦ c + g a) '' s) = c + sInf (g '' s) := by
  have h1 : ((fun a ↦ c + g a) '' s) = (fun a ↦ -(-c + -g a)) '' s :=
    Set.image_congr fun _ _ ↦ by ring
  have hbdd_neg : BddAbove ((fun a ↦ -g a) '' s) :=
    let ⟨b, hb⟩ := hbdd; ⟨-b, by rintro _ ⟨a, ha, rfl⟩; linarith [hb ⟨a, ha, rfl⟩]⟩
  rw [h1, sInf_neg_image_eq_neg_sSup_image, sSup_const_add_image hs hbdd_neg (-c),
    sSup_neg_image_eq_neg_sInf_image]; ring

/-- Unit hypercube uncertainty set `[-1, 1]^M = {ξ : Fin M → ℝ | ∀ m, ξ m ∈ [-1, 1]}`
(`main.tex` line 1107). -/
def cbUnitBox (M : ℕ) : Set (Fin M → ℝ) := {ξ | ∀ m : Fin M, ξ m ∈ Set.Icc (-1 : ℝ) 1}

lemma cbUnitBox_def (M : ℕ) : cbUnitBox M = {ξ | ∀ m : Fin M, ξ m ∈ Set.Icc (-1 : ℝ) 1} := (rfl)

@[simp, grind =] lemma mem_cbUnitBox_iff {M : ℕ} {ξ : Fin M → ℝ} :
    ξ ∈ cbUnitBox M ↔ ∀ m : Fin M, ξ m ∈ Set.Icc (-1 : ℝ) 1 := Iff.rfl

private lemma cbUnitBox_eq_pi (M : ℕ) :
    cbUnitBox M = Set.pi Set.univ fun _ : Fin M ↦ Set.Icc (-1 : ℝ) 1 := by
  ext ξ; simp only [cbUnitBox, Set.mem_ofPred_eq, Set.mem_univ_pi]

/-- `cbUnitBox M` is nonempty (containing `0`). -/
theorem cbUnitBox_nonempty (M : ℕ) : (cbUnitBox M).Nonempty :=
  ⟨0, fun _ ↦ ⟨by norm_num, by norm_num⟩⟩

/-- `cbUnitBox M` is convex over `ℝ`. -/
theorem cbUnitBox_convex (M : ℕ) : Convex ℝ (cbUnitBox M) :=
  (cbUnitBox_eq_pi M) ▸ convex_pi fun _ _ ↦ convex_Icc (-1) 1

/-- `cbUnitBox M` is compact in `Fin M → ℝ`. -/
theorem cbUnitBox_isCompact (M : ℕ) : IsCompact (cbUnitBox M) :=
  (cbUnitBox_eq_pi M) ▸ isCompact_univ_pi fun _ ↦ isCompact_Icc

private lemma affine_dot_comb {n : Type*} [Fintype n] (c₀ : ℝ) (w x₁ x₂ : n → ℝ)
    {a b : ℝ} (hab : a + b = 1) :
    c₀ + w ⬝ᵥ (a • x₁ + b • x₂) = a * (c₀ + w ⬝ᵥ x₁) + b * (c₀ + w ⬝ᵥ x₂) := by
  simp only [dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hsum : (∑ i : n, w i * (a * x₁ i + b * x₂ i)) =
      a * (∑ i : n, w i * x₁ i) + b * (∑ i : n, w i * x₂ i) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum]; calc c₀ + (a * ∑ i, w i * x₁ i + b * ∑ i, w i * x₂ i)
      = (a + b) * c₀ + (a * ∑ i, w i * x₁ i + b * ∑ i, w i * x₂ i) := by rw [hab, one_mul]
    _ = a * (c₀ + ∑ i, w i * x₁ i) + b * (c₀ + ∑ i, w i * x₂ i) := by ring
private lemma convexOn_affine_dot {n : Type*} [Fintype n] {S : Set (n → ℝ)} (hS : Convex ℝ S)
    (c₀ : ℝ) (w : n → ℝ) : ConvexOn ℝ S (fun x ↦ c₀ + w ⬝ᵥ x) :=
  ⟨hS, fun x₁ _ x₂ _ _ _ _ _ hab ↦ (affine_dot_comb c₀ w x₁ x₂ hab).le⟩
private lemma concaveOn_affine_dot {n : Type*} [Fintype n] {S : Set (n → ℝ)} (hS : Convex ℝ S)
    (c₀ : ℝ) (w : n → ℝ) : ConcaveOn ℝ S (fun x ↦ c₀ + w ⬝ᵥ x) :=
  ⟨hS, fun x₁ _ x₂ _ _ _ _ _ hab ↦ (affine_dot_comb c₀ w x₁ x₂ hab).ge⟩
private lemma continuous_dot {n : Type*} [Fintype n] (w : n → ℝ) :
    Continuous (fun x : n → ℝ ↦ w ⬝ᵥ x) := by
  change Continuous fun x : n → ℝ ↦ ∑ i : n, w i * x i; fun_prop
private lemma continuous_affine_dot {n : Type*} [Fintype n] (c₀ : ℝ) (w : n → ℝ) :
    Continuous (fun x : n → ℝ ↦ c₀ + w ⬝ᵥ x) := continuous_const.add (continuous_dot w)

/-! ### 1. Simplified capital budgeting (`\label{model:CP}`) -/

section SimplifiedCapitalBudgeting

/-- Factor-model polyhedral uncertainty set `{ξ | ∃ α ∈ [-1, 1]^M, ξ = U *ᵥ α}`
(`main.tex` line 656). -/
def cbFactorUncertainty {n M : Type*} [Fintype M] (U : Matrix n M ℝ) : Set (n → ℝ) :=
  {ξ | ∃ α : M → ℝ, (∀ j : M, α j ∈ Set.Icc (-1 : ℝ) 1) ∧ ξ = U *ᵥ α}
@[simp, grind =] lemma mem_cbFactorUncertainty_iff {n M : Type*} [Fintype M]
    {U : Matrix n M ℝ} {ξ : n → ℝ} :
    ξ ∈ cbFactorUncertainty U ↔
      ∃ α : M → ℝ, (∀ j : M, α j ∈ Set.Icc (-1 : ℝ) 1) ∧ ξ = U *ᵥ α := Iff.rfl
/-- Zero belongs to `cbFactorUncertainty U` (via `α = 0`). -/
theorem zero_mem_cbFactorUncertainty {n M : Type*} [Fintype M] (U : Matrix n M ℝ) :
    (0 : n → ℝ) ∈ cbFactorUncertainty U := ⟨0, fun _ ↦ ⟨by norm_num, by norm_num⟩, by simp⟩
/-- `cbFactorUncertainty U` is nonempty. -/
theorem nonempty_cbFactorUncertainty {n M : Type*} [Fintype M] (U : Matrix n M ℝ) :
    (cbFactorUncertainty U).Nonempty := ⟨0, zero_mem_cbFactorUncertainty U⟩
/-- `cbFactorUncertainty U` is convex over `ℝ`. -/
theorem convex_cbFactorUncertainty {n M : Type*} [Fintype M] (U : Matrix n M ℝ) :
    Convex ℝ (cbFactorUncertainty U) := by
  have heq : cbFactorUncertainty U =
      U.mulVecLin '' Set.pi Set.univ fun _ : M ↦ Set.Icc (-1 : ℝ) 1 := by
    ext ξ; simp only [mem_cbFactorUncertainty_iff, Set.mem_image, Set.mem_univ_pi,
      Matrix.mulVecLin_apply, eq_comm]
  exact heq ▸ (convex_pi fun _ _ ↦ convex_Icc (-1) 1).linear_image U.mulVecLin
/-- `cbFactorUncertainty U` is compact in `n → ℝ`. -/
theorem isCompact_cbFactorUncertainty {n M : Type*} [Fintype M] (U : Matrix n M ℝ) :
    IsCompact (cbFactorUncertainty U) := by
  have heq : cbFactorUncertainty U =
      (fun α : M → ℝ ↦ U *ᵥ α) '' Set.pi Set.univ fun _ : M ↦ Set.Icc (-1 : ℝ) 1 := by
    ext ξ; simp only [mem_cbFactorUncertainty_iff, Set.mem_image, Set.mem_univ_pi, eq_comm]
  have hcont : Continuous (fun α : M → ℝ ↦ U *ᵥ α) :=
    continuous_pi fun i ↦ continuous_dot (U i)
  exact heq ▸ (isCompact_univ_pi fun _ ↦ isCompact_Icc).image hcont

/-- Diagonal selective linking index set `{(i, i) | i : n}` enforcing `x i ≤ y i`
(`main.tex` line 648). -/
def cbSimpLinkingPairs (n : Type*) : Set (n × n) := {p | p.1 = p.2}
/-- Selective adaptability linking set `cbSimpLinkingSet n x` enforcing `x ≤ y`. -/
def cbSimpLinkingSet (n : Type*) (x : n → ℝ) : Set (n → ℝ) :=
  selectiveLinkingSet ∅ ∅ (cbSimpLinkingPairs n) x
@[simp, grind =] lemma mem_cbSimpLinkingSet_iff {n : Type*} {x y : n → ℝ} :
    y ∈ cbSimpLinkingSet n x ↔ x ≤ y := by
  simp only [cbSimpLinkingSet, mem_selectiveLinkingSet_iff, Set.mem_empty_iff_false,
    IsEmpty.forall_iff, implies_true, true_and, cbSimpLinkingPairs, Set.mem_ofPred_eq, Pi.le_def]
  exact ⟨fun h i ↦ h (i, i) rfl, fun h p hp ↦ hp ▸ h p.1⟩

/-- Binary knapsack recourse set `{y : Fin n → ℝ | IsBinaryVec y ∧ g ⬝ᵥ y ≤ h}`. -/
def cbKnapsackSet {n : ℕ} (g : Fin n → ℝ) (h : ℝ) : Set (Fin n → ℝ) :=
  {y | IsBinaryVec y ∧ g ⬝ᵥ y ≤ h}
@[simp, grind =] lemma mem_cbKnapsackSet_iff {n : ℕ} {g : Fin n → ℝ} {h : ℝ} {y : Fin n → ℝ} :
    y ∈ cbKnapsackSet g h ↔ IsBinaryVec y ∧ g ⬝ᵥ y ≤ h := Iff.rfl
/-- `cbKnapsackSet g h` coincides with `binaryConstraintSet` for row matrix `-gᵀ` and `-h`. -/
theorem cbKnapsackSet_eq_binaryConstraintSet {n : ℕ} (g : Fin n → ℝ) (h : ℝ) :
    cbKnapsackSet g h =
      binaryConstraintSet (Matrix.of fun (_ : Unit) i ↦ -g i) (fun _ ↦ -h) := by
  ext y; simp only [mem_cbKnapsackSet_iff, mem_binaryConstraintSet_iff, Pi.le_def, Matrix.mulVec,
    dotProduct, Matrix.of_apply, neg_mul, Finset.sum_neg_distrib, neg_le_neg_iff]
  exact ⟨fun ⟨hb, hle⟩ ↦ ⟨hb, fun _ ↦ hle⟩, fun ⟨hb, hle⟩ ↦ ⟨hb, hle ()⟩⟩

/-- Simplified capital budgeting payoff `(1 - f) * (ξ ⬝ᵥ x) + f * (ξ ⬝ᵥ y)`
(`main.tex` line 647). -/
def cbSimpPayoff {n : Type*} [Fintype n] (f : ℝ) (x y ξ : n → ℝ) : ℝ :=
  (1 - f) * (ξ ⬝ᵥ x) + f * (ξ ⬝ᵥ y)

/-- Second-stage maximum payoff `max_{y ∈ F} ((1 - f) * ξᵀ x + f * ξᵀ y)`. -/
noncomputable def cbSimpRecourseVal {n : Type*} [Fintype n] (f : ℝ) (x ξ : n → ℝ)
    (F : Set (n → ℝ)) : ℝ := sSup ((fun y ↦ cbSimpPayoff f x y ξ) '' F)

/-- Worst-case payoff `min_{ξ ∈ Ξ} max_{y ∈ F} cbSimpPayoff f x y ξ` for first-stage `x`. -/
noncomputable def cbSimpWorstCaseVal {n : Type*} [Fintype n] (f : ℝ) (x : n → ℝ)
    (Ξ : Set (n → ℝ)) (F : Set (n → ℝ)) : ℝ := sInf ((fun ξ ↦ cbSimpRecourseVal f x ξ F) '' Ξ)

/-- Optimal value of the max-min-max simplified capital budgeting problem (`\label{model:CP}`). -/
noncomputable def cbSimpOptVal {n : Type*} [Fintype n] (f : ℝ) (X : Set (n → ℝ))
    (Ξ : Set (n → ℝ)) (Y : Set (n → ℝ)) (S : (n → ℝ) → Set (n → ℝ)) : ℝ :=
  sSup ((fun x ↦ cbSimpWorstCaseVal f x Ξ (Y ∩ S x)) '' {x ∈ X | (Y ∩ S x).Nonempty})

/-- Augmented recourse set `{Sum.elim x' y | IsBinaryVec x' ∧ y ∈ Y}` on `n ⊕ n → ℝ` representing
copies of first-stage decisions alongside second-stage decisions. -/
def cbSimpAugRecourseSet {n : Type*} (Y : Set (n → ℝ)) : Set ((n ⊕ n) → ℝ) :=
  {z | IsBinaryVec (z ∘ Sum.inl) ∧ (z ∘ Sum.inr) ∈ Y}

/-- Augmented selective linking set on `n ⊕ n → ℝ` enforcing `z (Sum.inl i) = x i` and
`y ∈ S x` for `y = z ∘ Sum.inr`. -/
def cbSimpAugLinkingSet {n : Type*} (S : (n → ℝ) → Set (n → ℝ)) (x : n → ℝ) :
    Set ((n ⊕ n) → ℝ) := {z | (∀ i : n, z (Sum.inl i) = x i) ∧ (z ∘ Sum.inr) ∈ S x}

/-- Negated augmented uncertainty vector `Sum.elim (-(1 - f) • ξ) (-f • ξ)` on `n ⊕ n → ℝ`. -/
def cbSimpAugUncertaintyVec {n : Type*} (f : ℝ) (ξ : n → ℝ) : (n ⊕ n) → ℝ :=
  Sum.elim (-(1 - f) • ξ) (-f • ξ)

private lemma cbSimpAugUncertaintyVec_dotProduct {n : Type*} [Fintype n] (f : ℝ) (ξ : n → ℝ)
    (z : (n ⊕ n) → ℝ) :
    cbSimpAugUncertaintyVec f ξ ⬝ᵥ z = -cbSimpPayoff f (z ∘ Sum.inl) (z ∘ Sum.inr) ξ := by
  simp only [cbSimpAugUncertaintyVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Pi.smul_apply, smul_eq_mul, neg_mul, Finset.sum_neg_distrib, cbSimpPayoff,
    Function.comp_apply, Finset.mul_sum]; ring_nf

/-- Negation correspondence for inner recourse optimization: minimizing
`cbSimpAugUncertaintyVec f ξ ⬝ᵥ z` over `cbSimpAugRecourseSet Y ∩ cbSimpAugLinkingSet S x`
equals `-cbSimpRecourseVal f x ξ (Y ∩ S x)` for every `x ∈ {0, 1}^n`. -/
theorem cbSimpRecourseVal_eq_neg_arboRecourseVal {n : Type*} [Fintype n] (f : ℝ)
    {x : n → ℝ} (hx : IsBinaryVec x) (ξ : n → ℝ) (Y : Set (n → ℝ)) (S : (n → ℝ) → Set (n → ℝ)) :
    cbSimpRecourseVal f x ξ (Y ∩ S x) =
      -arboRecourseVal (cbSimpAugUncertaintyVec f ξ)
        (cbSimpAugRecourseSet Y ∩ cbSimpAugLinkingSet S x) := by
  have himg : (fun z : (n ⊕ n) → ℝ ↦ cbSimpAugUncertaintyVec f ξ ⬝ᵥ z) ''
      (cbSimpAugRecourseSet Y ∩ cbSimpAugLinkingSet S x) =
      (fun y : n → ℝ ↦ -cbSimpPayoff f x y ξ) '' (Y ∩ S x) := by
    ext r; simp only [Set.mem_image, Set.mem_inter_iff, cbSimpAugRecourseSet, cbSimpAugLinkingSet,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨z, ⟨⟨_, hzY⟩, hzl, hzS⟩, rfl⟩
      have hzx : z ∘ Sum.inl = x := funext hzl
      exact ⟨z ∘ Sum.inr, ⟨hzY, hzS⟩, by rw [cbSimpAugUncertaintyVec_dotProduct, hzx]⟩
    · rintro ⟨y, ⟨hyY, hyS⟩, rfl⟩
      exact ⟨Sum.elim x y, ⟨⟨hx, hyY⟩, fun _ ↦ rfl, hyS⟩,
        by rw [cbSimpAugUncertaintyVec_dotProduct]; rfl⟩
  rw [arboRecourseVal_def, himg, sInf_neg_image_eq_neg_sSup_image, cbSimpRecourseVal, neg_neg]

/-- Negation correspondence for the worst-case second-stage value (`\label{model:CP}`). -/
theorem cbSimpWorstCaseVal_eq_neg_arboWorstCaseVal {n : Type*} [Fintype n] (f : ℝ)
    {x : n → ℝ} (hx : IsBinaryVec x) (Ξ Y : Set (n → ℝ)) (S : (n → ℝ) → Set (n → ℝ)) :
    cbSimpWorstCaseVal f x Ξ (Y ∩ S x) =
      -arboWorstCaseVal (0 : n → ℝ) x (cbSimpAugUncertaintyVec f '' Ξ)
        (cbSimpAugRecourseSet Y ∩ cbSimpAugLinkingSet S x) := by
  rw [arboWorstCaseVal_def, Set.image_image]
  have heq : (fun ξ : n → ℝ ↦ (0 : n → ℝ) ⬝ᵥ x +
      arboRecourseVal (cbSimpAugUncertaintyVec f ξ)
        (cbSimpAugRecourseSet Y ∩ cbSimpAugLinkingSet S x)) =
      fun ξ ↦ -cbSimpRecourseVal f x ξ (Y ∩ S x) := funext fun ξ ↦ by
    rw [zero_dotProduct, zero_add, cbSimpRecourseVal_eq_neg_arboRecourseVal f hx ξ Y S, neg_neg]
  rw [heq, sSup_neg_image_eq_neg_sInf_image, cbSimpWorstCaseVal, neg_neg]

/-- Exact negation correspondence between simplified max-min-max capital budgeting
(`\label{model:CP}`) and Problem (1) min-max-min (`arboOptVal`). -/
theorem cbSimpOptVal_eq_neg_arboOptVal {n : Type*} [Fintype n] (f : ℝ)
    {X : Set (n → ℝ)} (hX : ∀ x ∈ X, IsBinaryVec x) (Ξ Y : Set (n → ℝ))
    (S : (n → ℝ) → Set (n → ℝ)) :
    cbSimpOptVal f X Ξ Y S =
      -arboOptVal (0 : n → ℝ) X (cbSimpAugUncertaintyVec f '' Ξ)
        (cbSimpAugRecourseSet Y) (cbSimpAugLinkingSet S) := by
  have hset : {x ∈ X | (cbSimpAugRecourseSet Y ∩ cbSimpAugLinkingSet S x).Nonempty} =
      {x ∈ X | (Y ∩ S x).Nonempty} := by
    ext x; simp only [Set.mem_sep_iff]
    exact ⟨fun ⟨hxX, z, ⟨_, hzY⟩, _, hzS⟩ ↦ ⟨hxX, z ∘ Sum.inr, hzY, hzS⟩,
      fun ⟨hxX, y, hyY, hyS⟩ ↦ ⟨hxX, Sum.elim x y, ⟨hX x hxX, hyY⟩, fun _ ↦ rfl, hyS⟩⟩
  rw [arboOptVal_def, hset]
  have himg : ((fun x ↦ arboWorstCaseVal (0 : n → ℝ) x (cbSimpAugUncertaintyVec f '' Ξ)
      (cbSimpAugRecourseSet Y ∩ cbSimpAugLinkingSet S x)) '' {x ∈ X | (Y ∩ S x).Nonempty}) =
      ((fun x ↦ -cbSimpWorstCaseVal f x Ξ (Y ∩ S x)) '' {x ∈ X | (Y ∩ S x).Nonempty}) :=
    Set.image_congr fun x ⟨hxX, _⟩ ↦ by
      rw [cbSimpWorstCaseVal_eq_neg_arboWorstCaseVal f (hX x hxX) Ξ Y S, neg_neg]
  rw [himg, sInf_neg_image_eq_neg_sSup_image, cbSimpOptVal, neg_neg]

/-- Network flow MILP feasibility for simplified capital budgeting (`main.tex` line 662) over a
decision diagram `D : DecisionDiagram n`. -/
def CBSimpNFFeasible {n M : ℕ} (f : ℝ) (U : Matrix (Fin n) (Fin M) ℝ)
    (D : DecisionDiagram.{0} n) (x y : Fin n → ℝ) (z : D.Arc → ℝ)
    (lam1 lam2 : Fin M → ℝ) : Prop :=
  IsBinaryVec x ∧ x ≤ y ∧ (y, z) ∈ D.networkFlowSet ∧ 0 ≤ lam1 ∧ 0 ≤ lam2 ∧
    ∀ m : Fin M, lam1 m - lam2 m = (Uᵀ *ᵥ ((1 - f) • x + f • y)) m

/-- Set of objective values `-∑ m, (lam1 m + lam2 m)` attained by `CBSimpNFFeasible`. -/
def cbSimpNFObjSet {n M : ℕ} (f : ℝ) (U : Matrix (Fin n) (Fin M) ℝ)
    (D : DecisionDiagram.{0} n) : Set ℝ :=
  {val | ∃ (x y : Fin n → ℝ) (z : D.Arc → ℝ) (lam1 lam2 : Fin M → ℝ),
    CBSimpNFFeasible f U D x y z lam1 lam2 ∧ -∑ m : Fin M, (lam1 m + lam2 m) = val}

/-- Optimal value `sSup (cbSimpNFObjSet f U D)` of the simplified capital budgeting network flow
model (`main.tex` line 662). -/
noncomputable def cbSimpNFOptVal {n M : ℕ} (f : ℝ) (U : Matrix (Fin n) (Fin M) ℝ)
    (D : DecisionDiagram.{0} n) : ℝ := sSup (cbSimpNFObjSet f U D)

private lemma cbSimpPayoff_eq_dot_U_alpha {n M : ℕ} (f : ℝ) (U : Matrix (Fin n) (Fin M) ℝ)
    (x y : Fin n → ℝ) (α : Fin M → ℝ) :
    cbSimpPayoff f x y (U *ᵥ α) = (Uᵀ *ᵥ ((1 - f) • x + f • y)) ⬝ᵥ α := by
  have htr : ∀ v : Fin n → ℝ, (U *ᵥ α) ⬝ᵥ v = (Uᵀ *ᵥ v) ⬝ᵥ α := fun v ↦ by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [cbSimpPayoff, htr x, htr y]
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, smul_dotProduct, smul_eq_mul]

private lemma sInf_box_dotProduct_eq_neg_sum_abs {M : ℕ} (β : Fin M → ℝ) :
    sInf ((fun ξ : Fin M → ℝ ↦ β ⬝ᵥ ξ) '' cbUnitBox M) = -∑ m : Fin M, |β m| := by
  have hlow : ∀ ξ ∈ cbUnitBox M, -∑ m : Fin M, |β m| ≤ β ⬝ᵥ ξ := fun ξ hξ ↦ by
    simp only [dotProduct, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun m _ ↦ ?_
    have habs : |β m * ξ m| ≤ |β m| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr (hξ m))
    linarith [(abs_le.mp habs).1]
  refine le_antisymm ?_
    (le_csInf ((cbUnitBox_nonempty M).image _) (by rintro _ ⟨ξ, hξ, rfl⟩; exact hlow ξ hξ))
  let ξStar : Fin M → ℝ := fun m ↦ if 0 ≤ β m then -1 else 1
  have hξStar : ξStar ∈ cbUnitBox M := fun m ↦ by
    dsimp [ξStar]; split_ifs <;> constructor <;> norm_num
  have hval : β ⬝ᵥ ξStar = -∑ m : Fin M, |β m| := by
    simp only [dotProduct, ξStar, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    split_ifs with hm
    · rw [abs_of_nonneg hm]; ring
    · push Not at hm; rw [abs_of_neg hm]; ring
  exact hval ▸ csInf_le ⟨-∑ m, |β m|, by rintro _ ⟨ξ, hξ, rfl⟩; exact hlow ξ hξ⟩
    ⟨ξStar, hξStar, rfl⟩

/-- Adversarial factor minimization identity: minimizing `cbSimpPayoff f x y ξ` over
`ξ ∈ cbFactorUncertainty U` equals `-∑ m, |(Uᵀ *ᵥ ((1 - f) • x + f • y)) m|`. -/
theorem cbSimp_sInf_factorUncertainty_eq {n M : ℕ} (f : ℝ) (U : Matrix (Fin n) (Fin M) ℝ)
    (x y : Fin n → ℝ) :
    sInf ((fun ξ ↦ cbSimpPayoff f x y ξ) '' cbFactorUncertainty U) =
      -∑ m : Fin M, |(Uᵀ *ᵥ ((1 - f) • x + f • y)) m| := by
  set β : Fin M → ℝ := Uᵀ *ᵥ ((1 - f) • x + f • y)
  have himg : ((fun ξ ↦ cbSimpPayoff f x y ξ) '' cbFactorUncertainty U) =
      ((fun α : Fin M → ℝ ↦ β ⬝ᵥ α) '' cbUnitBox M) := by
    ext r; simp only [Set.mem_image, mem_cbFactorUncertainty_iff, cbUnitBox, Set.mem_ofPred_eq]
    exact ⟨by rintro ⟨_, ⟨α, hα, rfl⟩, rfl⟩
              exact ⟨α, hα, (cbSimpPayoff_eq_dot_U_alpha f U x y α).symm⟩,
      by rintro ⟨α, hα, rfl⟩; exact ⟨U *ᵥ α, ⟨α, hα, rfl⟩, cbSimpPayoff_eq_dot_U_alpha f U x y α⟩⟩
  rw [himg, sInf_box_dotProduct_eq_neg_sum_abs]

private lemma cbSimpRecourseVal_eq_sub_arboRecourseVal {n : ℕ} (f : ℝ) (x ξ : Fin n → ℝ)
    {F : Set (Fin n → ℝ)} (hF_comp : IsCompact F) (hF_ne : F.Nonempty) :
    cbSimpRecourseVal f x ξ F = (1 - f) * (ξ ⬝ᵥ x) - arboRecourseVal (-f • ξ) F := by
  rw [cbSimpRecourseVal, arboRecourseVal_def]
  have himg : ((fun y ↦ cbSimpPayoff f x y ξ) '' F) =
      ((fun y ↦ (1 - f) * (ξ ⬝ᵥ x) + -((-f • ξ) ⬝ᵥ y)) '' F) :=
    Set.image_congr fun y _ ↦ by simp only [cbSimpPayoff, smul_dotProduct, smul_eq_mul]; ring
  have hbdd : BddAbove ((fun y ↦ -((-f • ξ) ⬝ᵥ y)) '' F) :=
    (hF_comp.image (continuous_dot (-f • ξ)).neg).bddAbove
  rw [himg, sSup_const_add_image hF_ne hbdd, sSup_neg_image_eq_neg_sInf_image]; ring

private lemma cbSimpWorstCaseVal_convexHull_eq_minimax {n M : ℕ} (f : ℝ)
    (U : Matrix (Fin n) (Fin M) ℝ) (x : Fin n → ℝ) {F : Set (Fin n → ℝ)}
    (hF_fin : F.Finite) (hF_ne : F.Nonempty) :
    cbSimpWorstCaseVal f x (cbFactorUncertainty U) F =
      GameTheory.minimaxValue (cbFactorUncertainty U) (convexHull ℝ F)
        (fun ξ y ↦ cbSimpPayoff f x y ξ) := by
  rw [GameTheory.minimaxValue_def, cbSimpWorstCaseVal]
  congr 1; refine Set.image_congr fun ξ _ ↦ ?_
  change cbSimpRecourseVal f x ξ F = cbSimpRecourseVal f x ξ (convexHull ℝ F)
  rw [cbSimpRecourseVal_eq_sub_arboRecourseVal f x ξ hF_fin.isCompact hF_ne,
    cbSimpRecourseVal_eq_sub_arboRecourseVal f x ξ (hF_fin.isCompact_convexHull ℝ) hF_ne.convexHull,
    arboRecourseVal_convexHull_eq (-f • ξ) hF_fin hF_ne]

private lemma abs_linComb_le_of_unit {a b x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) : |a * x + b * y| ≤ |a| + |b| := by
  have hx1 : |x| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
  have hy1 : |y| ≤ 1 := abs_le.mpr ⟨by linarith [hy.1], hy.2⟩
  calc |a * x + b * y| ≤ |a * x| + |b * y| := abs_add_le _ _
    _ = |a| * |x| + |b| * |y| := by rw [abs_mul, abs_mul]
    _ ≤ |a| * 1 + |b| * 1 := by gcongr
    _ = |a| + |b| := by ring

private lemma cbSimpNFOptVal_bddAbove {n M : ℕ} (f : ℝ) (U : Matrix (Fin n) (Fin M) ℝ)
    (D : DecisionDiagram.{0} n) : BddAbove (cbSimpNFObjSet f U D) :=
  ⟨0, by rintro _ ⟨_, _, _, l1, l2, ⟨_, _, _, h1, h2, _⟩, rfl⟩
         linarith [Finset.sum_nonneg (s := Finset.univ) fun m _ ↦ add_nonneg (h1 m) (h2 m)]⟩

private lemma cbSimpNFObjSet_nonempty_of_feasible {n M : ℕ} (f : ℝ)
    (U : Matrix (Fin n) (Fin M) ℝ) {Y : Set (Fin n → ℝ)} {D : DecisionDiagram.{0} n}
    (hRelax : D.IsRelaxedFor Y)
    (hfeas : ∃ x : Fin n → ℝ, IsBinaryVec x ∧ (Y ∩ cbSimpLinkingSet (Fin n) x).Nonempty) :
    (cbSimpNFObjSet f U D).Nonempty := by
  rcases hfeas with ⟨x₀, hx₀, y₀, hy₀Y, hy₀S⟩
  rcases DecisionDiagram.mem_flowProjection_iff.mp
    (DecisionDiagram.convexHull_subset_flowProjection_of_isRelaxedFor hRelax
      (subset_convexHull ℝ _ hy₀Y)) with ⟨z₀, hz₀_nn, hz₀_fl, hz₀_y⟩
  set β₀ : Fin M → ℝ := Uᵀ *ᵥ ((1 - f) • x₀ + f • y₀)
  refine ⟨-∑ m, (max (β₀ m) 0 + max (-β₀ m) 0), x₀, y₀, z₀,
    fun m ↦ max (β₀ m) 0, fun m ↦ max (-β₀ m) 0,
    ⟨hx₀, mem_cbSimpLinkingSet_iff.mp hy₀S,
      DecisionDiagram.mem_networkFlowSet_iff.mpr ⟨hz₀_nn, hz₀_fl, hz₀_y⟩,
      fun _ ↦ le_max_right _ _, fun _ ↦ le_max_right _ _, fun m ↦ ?_⟩, rfl⟩
  dsimp only; rcases le_total 0 (β₀ m) with hm | hm
  · rw [max_eq_left hm, max_eq_right (by linarith), sub_zero]
  · rw [max_eq_right hm, max_eq_left (by linarith), zero_sub, neg_neg]

/-- Any relaxed decision diagram `D` for `cbKnapsackSet g h` yields a valid upper (dual) bound
on the simplified capital budgeting optimal value (`main.tex` line 664). -/
theorem cbSimpOptVal_le_cbSimpNFOptVal_of_isRelaxedFor {n M : ℕ} (f : ℝ)
    (U : Matrix (Fin n) (Fin M) ℝ) (g : Fin n → ℝ) (h : ℝ) (D : DecisionDiagram.{0} n)
    (hRelax : D.IsRelaxedFor (cbKnapsackSet g h))
    (hfeas : ∃ x : Fin n → ℝ, IsBinaryVec x ∧
      (cbKnapsackSet g h ∩ cbSimpLinkingSet (Fin n) x).Nonempty) :
    cbSimpOptVal f {x | IsBinaryVec x} (cbFactorUncertainty U)
      (cbKnapsackSet g h) (cbSimpLinkingSet (Fin n)) ≤ cbSimpNFOptVal f U D := by
  have hY_bin : cbKnapsackSet g h ⊆ {y | IsBinaryVec y} := fun _ hy ↦ hy.1
  rw [cbSimpOptVal, cbSimpNFOptVal]
  rcases hfeas with ⟨x₀, hx₀, y₀, hy₀Y, hy₀S⟩
  refine csSup_le (Set.Nonempty.image _ ⟨x₀, hx₀, y₀, hy₀Y, hy₀S⟩) ?_
  rintro _ ⟨x, ⟨hx, hne_x⟩, rfl⟩
  have hfin : (cbKnapsackSet g h ∩ cbSimpLinkingSet (Fin n) x).Finite :=
    ((finite_setOf_isBinaryVec (Fin n)).subset hY_bin).subset Set.inter_subset_left
  let C : Set (Fin n → ℝ) := convexHull ℝ (cbKnapsackSet g h ∩ cbSimpLinkingSet (Fin n) x)
  have hpay_ξ : ∀ y : Fin n → ℝ, (fun ξ : Fin n → ℝ ↦ cbSimpPayoff f x y ξ) =
      fun ξ ↦ 0 + ((1 - f) • x + f • y) ⬝ᵥ ξ := fun y ↦ funext fun ξ ↦ by
    rw [cbSimpPayoff, zero_add, add_dotProduct, smul_dotProduct, smul_dotProduct,
      dotProduct_comm x ξ, dotProduct_comm y ξ]; rfl
  have hpay_y : ∀ ξ : Fin n → ℝ, (fun y : Fin n → ℝ ↦ cbSimpPayoff f x y ξ) =
      fun y ↦ (1 - f) * (ξ ⬝ᵥ x) + (f • ξ) ⬝ᵥ y := fun ξ ↦ funext fun y ↦ by
    simp only [cbSimpPayoff, smul_dotProduct, smul_eq_mul]
  have hcont_ξ : ∀ y ∈ C, ContinuousOn (fun ξ ↦ cbSimpPayoff f x y ξ) (cbFactorUncertainty U) :=
    fun y _ ↦ (hpay_ξ y) ▸ (continuous_affine_dot 0 _).continuousOn
  obtain ⟨yStar, hyStar_C, hyStar_eq, _⟩ := exists_sInf_eq_minimaxValue_of_quasiconvexOn
    (nonempty_cbFactorUncertainty U) hne_x.convexHull (hfin.isCompact_convexHull ℝ)
    (fun y hy ↦ ((isCompact_cbFactorUncertainty U).image_of_continuousOn (hcont_ξ y hy)).bddBelow)
    (fun y hy ↦ (hcont_ξ y hy).lowerSemicontinuousOn)
    (fun y _ ↦ ((hpay_ξ y) ▸ convexOn_affine_dot (convex_cbFactorUncertainty U) 0 _).quasiconvexOn)
    (fun ξ _ ↦ ((hpay_y ξ) ▸ (continuous_affine_dot _ _).continuousOn).upperSemicontinuousOn)
    (fun ξ _ ↦ ((hpay_y ξ) ▸ concaveOn_affine_dot (convex_convexHull ℝ _) _ _).quasiconcaveOn)
  dsimp only
  rw [cbSimpWorstCaseVal_convexHull_eq_minimax f U x hfin hne_x, ← hyStar_eq,
    cbSimp_sInf_factorUncertainty_eq]
  have hyStar_sep : yStar ∈ convexHull ℝ (cbKnapsackSet g h) ∩ cbSimpLinkingSet (Fin n) x :=
    (convexHull_inter_selectiveLinkingSet_of_linked_binary (∅ : Set (Fin n × Fin n)) ∅
      (cbSimpLinkingPairs (Fin n)) hY_bin (x := x) (fun _ _ ↦ hx _)) ▸ hyStar_C
  rcases DecisionDiagram.mem_flowProjection_iff.mp
    (DecisionDiagram.convexHull_subset_flowProjection_of_isRelaxedFor hRelax hyStar_sep.1) with
    ⟨zStar, hz_nn, hz_fl, hz_y⟩
  set β : Fin M → ℝ := Uᵀ *ᵥ ((1 - f) • x + f • yStar)
  let lam1 : Fin M → ℝ := fun m ↦ max (β m) 0
  let lam2 : Fin M → ℝ := fun m ↦ max (-β m) 0
  have hfeas_nf : CBSimpNFFeasible f U D x yStar zStar lam1 lam2 := by
    refine ⟨hx, mem_cbSimpLinkingSet_iff.mp hyStar_sep.2,
      DecisionDiagram.mem_networkFlowSet_iff.mpr ⟨hz_nn, hz_fl, hz_y⟩,
      fun _ ↦ le_max_right _ _, fun _ ↦ le_max_right _ _, fun m ↦ ?_⟩
    dsimp only [lam1, lam2]; rcases le_total 0 (β m) with hm | hm
    · rw [max_eq_left hm, max_eq_right (by linarith), sub_zero]
    · rw [max_eq_right hm, max_eq_left (by linarith), zero_sub, neg_neg]
  have hobj_eq : -∑ m : Fin M, (lam1 m + lam2 m) = -∑ m : Fin M, |β m| := by
    congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
    dsimp only [lam1, lam2]; rcases le_total 0 (β m) with hm | hm
    · rw [max_eq_left hm, max_eq_right (by linarith), abs_of_nonneg hm, add_zero]
    · rw [max_eq_right hm, max_eq_left (by linarith), abs_of_nonpos hm, zero_add]
  exact hobj_eq ▸ le_csSup (cbSimpNFOptVal_bddAbove f U D)
    ⟨x, yStar, zStar, lam1, lam2, hfeas_nf, rfl⟩

/-- Exact network flow equality for simplified capital budgeting (`main.tex` line 662) whenever
`D` is exact for `cbKnapsackSet g h`. -/
theorem cbSimpOptVal_eq_cbSimpNFOptVal_of_isExactFor {n M : ℕ} (f : ℝ)
    (U : Matrix (Fin n) (Fin M) ℝ) (g : Fin n → ℝ) (h : ℝ) (D : DecisionDiagram.{0} n)
    (hExact : D.IsExactFor (cbKnapsackSet g h))
    (hfeas : ∃ x : Fin n → ℝ, IsBinaryVec x ∧
      (cbKnapsackSet g h ∩ cbSimpLinkingSet (Fin n) x).Nonempty) :
    cbSimpOptVal f {x | IsBinaryVec x} (cbFactorUncertainty U)
      (cbKnapsackSet g h) (cbSimpLinkingSet (Fin n)) = cbSimpNFOptVal f U D := by
  refine le_antisymm
    (cbSimpOptVal_le_cbSimpNFOptVal_of_isRelaxedFor f U g h D hExact.isRelaxedFor hfeas) ?_
  have hY_bin : cbKnapsackSet g h ⊆ {y | IsBinaryVec y} := fun _ hy ↦ hy.1
  have hbdd_opt : BddAbove ((fun x ↦ cbSimpWorstCaseVal f x (cbFactorUncertainty U)
      (cbKnapsackSet g h ∩ cbSimpLinkingSet (Fin n) x)) ''
      {x ∈ {x | IsBinaryVec x} | (cbKnapsackSet g h ∩ cbSimpLinkingSet (Fin n) x).Nonempty}) :=
    (((finite_setOf_isBinaryVec (Fin n)).subset
      (fun x (hx : x ∈ {x ∈ {x | IsBinaryVec x} |
        (cbKnapsackSet g h ∩ cbSimpLinkingSet (Fin n) x).Nonempty}) ↦ hx.1)).image _).bddAbove
  rw [cbSimpNFOptVal]
  refine csSup_le (cbSimpNFObjSet_nonempty_of_feasible f U hExact.isRelaxedFor hfeas) ?_
  rintro _ ⟨x, y, z, lam1, lam2, ⟨hx, hxy, hyz, h1, h2, hlam_eq⟩, rfl⟩
  have hy_conv : y ∈ convexHull ℝ (cbKnapsackSet g h) :=
    (DecisionDiagram.flowProjection_eq_convexHull_of_isExactFor hExact) ▸ ⟨(y, z), hyz, rfl⟩
  have hy_C : y ∈ convexHull ℝ (cbKnapsackSet g h ∩ cbSimpLinkingSet (Fin n) x) :=
    (convexHull_inter_selectiveLinkingSet_of_linked_binary (∅ : Set (Fin n × Fin n)) ∅
      (cbSimpLinkingPairs (Fin n)) hY_bin (x := x) (fun _ _ ↦ hx _)).symm ▸
      ⟨hy_conv, mem_cbSimpLinkingSet_iff.mpr hxy⟩
  have hne_x : (cbKnapsackSet g h ∩ cbSimpLinkingSet (Fin n) x).Nonempty :=
    (convexHull_nonempty_iff (𝕜 := ℝ)).mp ⟨y, hy_C⟩
  have hfin : (cbKnapsackSet g h ∩ cbSimpLinkingSet (Fin n) x).Finite :=
    ((finite_setOf_isBinaryVec (Fin n)).subset hY_bin).subset Set.inter_subset_left
  have hlam_le : -∑ m : Fin M, (lam1 m + lam2 m) ≤
      -∑ m : Fin M, |(Uᵀ *ᵥ ((1 - f) • x + f • y)) m| := by
    simp only [← Finset.sum_neg_distrib]; refine Finset.sum_le_sum fun m _ ↦ ?_
    have h1m : 0 ≤ lam1 m := h1 m; have h2m : 0 ≤ lam2 m := h2 m
    have habs : |(Uᵀ *ᵥ ((1 - f) • x + f • y)) m| ≤ lam1 m + lam2 m := by
      rw [← hlam_eq m, abs_le]; exact ⟨by linarith, by linarith⟩
    linarith
  have hwc_ge : -∑ m : Fin M, |(Uᵀ *ᵥ ((1 - f) • x + f • y)) m| ≤
      cbSimpWorstCaseVal f x (cbFactorUncertainty U)
        (cbKnapsackSet g h ∩ cbSimpLinkingSet (Fin n) x) := by
    rw [← cbSimp_sInf_factorUncertainty_eq, cbSimpWorstCaseVal]
    refine le_csInf ((nonempty_cbFactorUncertainty U).image _) ?_
    rintro _ ⟨ξ, hξ, rfl⟩
    have hbdd_ξ : BddBelow ((fun α ↦ cbSimpPayoff f x y α) '' cbFactorUncertainty U) := by
      have heq : (fun α : Fin n → ℝ ↦ cbSimpPayoff f x y α) =
          fun α ↦ ((1 - f) • x + f • y) ⬝ᵥ α := funext fun α ↦ by
        rw [cbSimpPayoff, add_dotProduct, smul_dotProduct, smul_dotProduct,
          dotProduct_comm x α, dotProduct_comm y α]; rfl
      rw [heq]; exact ((isCompact_cbFactorUncertainty U).image (continuous_dot _)).bddBelow
    refine (csInf_le hbdd_ξ ⟨ξ, hξ, rfl⟩).trans ?_
    dsimp only
    rw [cbSimpRecourseVal_eq_sub_arboRecourseVal f x ξ hfin.isCompact hne_x,
      ← arboRecourseVal_convexHull_eq (-f • ξ) hfin hne_x,
      ← cbSimpRecourseVal_eq_sub_arboRecourseVal f x ξ (hfin.isCompact_convexHull ℝ)
        hne_x.convexHull, cbSimpRecourseVal]
    have hbdd_c : BddAbove ((fun w ↦ cbSimpPayoff f x w ξ) ''
        convexHull ℝ (cbKnapsackSet g h ∩ cbSimpLinkingSet (Fin n) x)) :=
      ((hfin.isCompact_convexHull ℝ).image
        (continuous_const.add (continuous_const.mul (continuous_dot ξ)))).bddAbove
    exact le_csSup hbdd_c ⟨y, hy_C, rfl⟩
  rw [cbSimpOptVal]
  exact (hlam_le.trans hwc_ge).trans (le_csSup hbdd_opt ⟨x, ⟨hx, hne_x⟩, rfl⟩)

/-- Dual upper bound from `Q`-distance-merged knapsack compilation under `greedyDistancePartition Q`
and `minStateMerge` (`main.tex` lines 662–664). -/
theorem cbSimpOptVal_le_distanceMerged_knapsack {n M : ℕ} (f : ℝ)
    (U : Matrix (Fin n) (Fin M) ℝ) {g : Fin n → ℝ} (hg : 0 ≤ g) {h Q : ℝ}
    (hh : 0 ≤ h) (hQ : 0 ≤ Q) :
    cbSimpOptVal f {x | IsBinaryVec x} (cbFactorUncertainty U)
      (cbKnapsackSet g h) (cbSimpLinkingSet (Fin n)) ≤
      cbSimpNFOptVal f U
        (((knapsackRecursiveFormulation g h).compileDistanceMerged
          (greedyDistancePartition Q) minStateMerge).reduce) :=
  cbSimpOptVal_le_cbSimpNFOptVal_of_isRelaxedFor f U g h _
    (DecisionDiagram.isRelaxedFor_reduce_iff.mpr
      (isRelaxedFor_compileDistanceMerged_greedy_knapsack hg (Or.inr hh) hQ))
    ⟨0, isBinaryVec_zero, 0, ⟨isBinaryVec_zero, by simp [hh]⟩, mem_cbSimpLinkingSet_iff.mpr le_rfl⟩

/-- Exact network flow reformulation for simplified capital budgeting (`Q = 0`, `main.tex`
line 662) via the reduced exact knapsack decision diagram. -/
theorem cbSimpOptVal_eq_exact_knapsack {n M : ℕ} (f : ℝ)
    (U : Matrix (Fin n) (Fin M) ℝ) {g : Fin n → ℝ} (hg : 0 ≤ g) {h : ℝ} (hh : 0 ≤ h) :
    cbSimpOptVal f {x | IsBinaryVec x} (cbFactorUncertainty U)
      (cbKnapsackSet g h) (cbSimpLinkingSet (Fin n)) =
      cbSimpNFOptVal f U ((knapsackRecursiveFormulation g h).toExactBDD.reduce) := by
  have hExact : ((knapsackRecursiveFormulation g h).toExactBDD.reduce).IsExactFor
      (cbKnapsackSet g h) := by
    rw [DecisionDiagram.isExactFor_iff, RecursiveFormulation.solutionSet_reduce_toExactBDD,
      solutionSet_knapsackRecursiveFormulation hg (Or.inr hh)]; rfl
  exact cbSimpOptVal_eq_cbSimpNFOptVal_of_isExactFor f U g h _ hExact
    ⟨0, isBinaryVec_zero, 0, ⟨isBinaryVec_zero, by simp [hh]⟩, mem_cbSimpLinkingSet_iff.mpr le_rfl⟩

end SimplifiedCapitalBudgeting

/-! ### 2. Complete capital budgeting & step-by-step network flow (`main.tex` lines 1083–1141) -/

section CompleteCapitalBudgeting

/-- Pack `(y, y₀, w₀)` into a combined binary recourse vector `v : Fin (n + 2) → ℝ` with
`v i = y i` for `i < n`, `v n = y₀`, and `v (n + 1) = w₀` (`main.tex` lines 1131–1133). -/
def cbPackRecourse {n : ℕ} (y : Fin n → ℝ) (y₀ w₀ : ℝ) : Fin (n + 2) → ℝ :=
  fun k ↦ if hk : k.1 < n then y ⟨k.1, hk⟩ else if k.1 = n then y₀ else w₀

/-- Project the `n` project recourse coordinates from `v : Fin (n + 2) → ℝ`. -/
def cbProjY {n : ℕ} (v : Fin (n + 2) → ℝ) : Fin n → ℝ := fun i ↦ v ⟨i.1, by omega⟩

/-- Project the second-stage loan variable `y₀` (coordinate `n`) from `v : Fin (n + 2) → ℝ`. -/
def cbProjY0 {n : ℕ} (v : Fin (n + 2) → ℝ) : ℝ := v ⟨n, by omega⟩

/-- Project the auxiliary copy variable `w₀` (coordinate `n + 1`) from `v : Fin (n + 2) → ℝ`. -/
def cbProjW0 {n : ℕ} (v : Fin (n + 2) → ℝ) : ℝ := v ⟨n + 1, by omega⟩

@[simp] lemma cbProjY_cbPackRecourse {n : ℕ} (y : Fin n → ℝ) (y₀ w₀ : ℝ) :
    cbProjY (cbPackRecourse y y₀ w₀) = y := by
  funext i; simp [cbProjY, cbPackRecourse, i.isLt]

@[simp] lemma cbProjY0_cbPackRecourse {n : ℕ} (y : Fin n → ℝ) (y₀ w₀ : ℝ) :
    cbProjY0 (cbPackRecourse y y₀ w₀) = y₀ := by
  simp [cbProjY0, cbPackRecourse]

@[simp] lemma cbProjW0_cbPackRecourse {n : ℕ} (y : Fin n → ℝ) (y₀ w₀ : ℝ) :
    cbProjW0 (cbPackRecourse y y₀ w₀) = w₀ := by
  simp [cbProjW0, cbPackRecourse]

lemma isBinaryVec_cbPackRecourse_iff {n : ℕ} {y : Fin n → ℝ} {y₀ w₀ : ℝ} :
    IsBinaryVec (cbPackRecourse y y₀ w₀) ↔ IsBinaryVec y ∧ IsBinary y₀ ∧ IsBinary w₀ := by
  constructor
  · intro hv; exact ⟨fun i ↦ cbProjY_cbPackRecourse y y₀ w₀ ▸ hv ⟨i.1, by omega⟩,
      cbProjY0_cbPackRecourse y y₀ w₀ ▸ hv ⟨n, by omega⟩,
      cbProjW0_cbPackRecourse y y₀ w₀ ▸ hv ⟨n + 1, by omega⟩⟩
  · rintro ⟨hy, hy₀, hw₀⟩ k; dsimp [cbPackRecourse]; split_ifs
    · exact hy _
    · exact hy₀
    · exact hw₀

/-- Second-stage recourse set `Y ⊆ {0, 1}^{n + 2}` encoding
`c ⬝ᵥ y ≤ B + C₁ * w₀ + C₂ * y₀` (`main.tex` line 1094). -/
def cbCompleteRecourseSet {n : ℕ} (c : Fin n → ℝ) (B C₁ C₂ : ℝ) : Set (Fin (n + 2) → ℝ) :=
  {v | IsBinaryVec v ∧ c ⬝ᵥ cbProjY v ≤ B + C₁ * cbProjW0 v + C₂ * cbProjY0 v}
lemma cbCompleteRecourseSet_def {n : ℕ} (c : Fin n → ℝ) (B C₁ C₂ : ℝ) :
    cbCompleteRecourseSet c B C₁ C₂ =
      {v | IsBinaryVec v ∧ c ⬝ᵥ cbProjY v ≤ B + C₁ * cbProjW0 v + C₂ * cbProjY0 v} := (rfl)
@[simp, grind =] lemma mem_cbCompleteRecourseSet_iff {n : ℕ} {c : Fin n → ℝ} {B C₁ C₂ : ℝ}
    {v : Fin (n + 2) → ℝ} :
    v ∈ cbCompleteRecourseSet c B C₁ C₂ ↔
      IsBinaryVec v ∧ c ⬝ᵥ cbProjY v ≤ B + C₁ * cbProjW0 v + C₂ * cbProjY0 v := Iff.rfl

/-- Selective linking set `S(x, x₀)` enforcing `w₀ = x₀` (`U₂`) and `xᵢ ≤ yᵢ` (`U₃`)
(`main.tex` line 1094). -/
def cbCompleteLinkingSet (n : ℕ) (x : Fin n → ℝ) (x₀ : ℝ) : Set (Fin (n + 2) → ℝ) :=
  selectiveLinkingSet ∅ {((⟨n + 1, by omega⟩ : Fin (n + 2)), (Sum.inr () : Fin n ⊕ Unit))}
    {p | ∃ i : Fin n, p = (⟨i.1, by omega⟩, Sum.inl i)} (Sum.elim x fun _ ↦ x₀)
@[simp] lemma mem_cbCompleteLinkingSet_iff {n : ℕ} {x : Fin n → ℝ} {x₀ : ℝ}
    {v : Fin (n + 2) → ℝ} :
    v ∈ cbCompleteLinkingSet n x x₀ ↔ cbProjW0 v = x₀ ∧ x ≤ cbProjY v := by
  simp only [cbCompleteLinkingSet, mem_selectiveLinkingSet_iff, Set.mem_empty_iff_false,
    IsEmpty.forall_iff, implies_true, true_and, Set.mem_singleton_iff, forall_eq, Sum.elim_inr,
    Set.mem_ofPred_eq, Pi.le_def]
  exact ⟨fun ⟨hw, hy⟩ ↦ ⟨hw, fun i ↦ hy _ ⟨i, rfl⟩⟩,
    fun ⟨hw, hy⟩ ↦ ⟨hw, by rintro _ ⟨i, rfl⟩; exact hy i⟩⟩

/-- Canonical first-stage feasible set `{(x, x₀) ∈ {0,1}^n × {0,1} | c ⬝ᵥ x ≤ B + C₁ * x₀}`
(`main.tex` lines 1136–1137). -/
def cbCompleteFirstStageSet {n : ℕ} (c : Fin n → ℝ) (B C₁ : ℝ) : Set ((Fin n → ℝ) × ℝ) :=
  {p | IsBinaryVec p.1 ∧ IsBinary p.2 ∧ c ⬝ᵥ p.1 ≤ B + C₁ * p.2}
lemma cbCompleteFirstStageSet_def {n : ℕ} (c : Fin n → ℝ) (B C₁ : ℝ) :
    cbCompleteFirstStageSet c B C₁ =
      {p | IsBinaryVec p.1 ∧ IsBinary p.2 ∧ c ⬝ᵥ p.1 ≤ B + C₁ * p.2} := (rfl)
@[simp, grind =] lemma mem_cbCompleteFirstStageSet_iff {n : ℕ} {c : Fin n → ℝ} {B C₁ : ℝ}
    {p : (Fin n → ℝ) × ℝ} :
    p ∈ cbCompleteFirstStageSet c B C₁ ↔
      IsBinaryVec p.1 ∧ IsBinary p.2 ∧ c ⬝ᵥ p.1 ≤ B + C₁ * p.2 := Iff.rfl

/-- Uncertainty exposure vector `β_m(x, y) = ∑ i, (Q_{im} / 2) * p̄_i * ((1 - f) x_i + f y_i)`
(`main.tex` lines 1088 & 1129). -/
noncomputable def cbExposureVec {n M : ℕ} (Qmat : Matrix (Fin n) (Fin M) ℝ) (pBar : Fin n → ℝ)
    (f : ℝ) (x y : Fin n → ℝ) : Fin M → ℝ :=
  fun m ↦ ∑ i : Fin n, (Qmat i m / 2) * pBar i * ((1 - f) * x i + f * y i)
lemma cbExposureVec_def {n M : ℕ} (Qmat : Matrix (Fin n) (Fin M) ℝ) (pBar : Fin n → ℝ)
    (f : ℝ) (x y : Fin n → ℝ) :
    cbExposureVec Qmat pBar f x y =
      fun m ↦ ∑ i : Fin n, (Qmat i m / 2) * pBar i * ((1 - f) * x i + f * y i) := (rfl)
@[simp, grind =] lemma cbExposureVec_apply {n M : ℕ} (Qmat : Matrix (Fin n) (Fin M) ℝ)
    (pBar : Fin n → ℝ) (f : ℝ) (x y : Fin n → ℝ) (m : Fin M) :
    cbExposureVec Qmat pBar f x y m =
      ∑ i : Fin n, (Qmat i m / 2) * pBar i * ((1 - f) * x i + f * y i) := (rfl)

/-- Complete capital budgeting payoff (`main.tex` line 1088). -/
noncomputable def cbCompletePayoff {n M : ℕ} (Qmat : Matrix (Fin n) (Fin M) ℝ) (pBar : Fin n → ℝ)
    (f γ μ x₀ y₀ : ℝ) (x y : Fin n → ℝ) (ξ : Fin M → ℝ) : ℝ :=
  -γ * x₀ - γ * μ * y₀ + ∑ i : Fin n, pBar i * ((1 - f) * x i + f * y i) +
    cbExposureVec Qmat pBar f x y ⬝ᵥ ξ
lemma cbCompletePayoff_def {n M : ℕ} (Qmat : Matrix (Fin n) (Fin M) ℝ) (pBar : Fin n → ℝ)
    (f γ μ x₀ y₀ : ℝ) (x y : Fin n → ℝ) (ξ : Fin M → ℝ) :
    cbCompletePayoff Qmat pBar f γ μ x₀ y₀ x y ξ =
      -γ * x₀ - γ * μ * y₀ + ∑ i : Fin n, pBar i * ((1 - f) * x i + f * y i) +
        cbExposureVec Qmat pBar f x y ⬝ᵥ ξ := (rfl)
/-- Second-stage maximum payoff for the complete capital budgeting problem. -/
noncomputable def cbCompleteRecourseVal {n M : ℕ} (Qmat : Matrix (Fin n) (Fin M) ℝ)
    (pBar : Fin n → ℝ) (f γ μ x₀ : ℝ) (x : Fin n → ℝ) (ξ : Fin M → ℝ)
    (F : Set (Fin (n + 2) → ℝ)) : ℝ :=
  sSup ((fun v ↦ cbCompletePayoff Qmat pBar f γ μ x₀ (cbProjY0 v) x (cbProjY v) ξ) '' F)
lemma cbCompleteRecourseVal_def {n M : ℕ} (Qmat : Matrix (Fin n) (Fin M) ℝ)
    (pBar : Fin n → ℝ) (f γ μ x₀ : ℝ) (x : Fin n → ℝ) (ξ : Fin M → ℝ)
    (F : Set (Fin (n + 2) → ℝ)) :
    cbCompleteRecourseVal Qmat pBar f γ μ x₀ x ξ F =
      sSup ((fun v ↦ cbCompletePayoff Qmat pBar f γ μ x₀ (cbProjY0 v) x (cbProjY v) ξ) '' F) :=
  (rfl)
/-- Worst-case payoff over `ξ ∈ [-1, 1]^M` for the complete capital budgeting problem. -/
noncomputable def cbCompleteWorstCaseVal {n M : ℕ} (Qmat : Matrix (Fin n) (Fin M) ℝ)
    (pBar : Fin n → ℝ) (f γ μ x₀ : ℝ) (x : Fin n → ℝ)
    (F : Set (Fin (n + 2) → ℝ)) : ℝ :=
  sInf ((fun ξ ↦ cbCompleteRecourseVal Qmat pBar f γ μ x₀ x ξ F) '' cbUnitBox M)
lemma cbCompleteWorstCaseVal_def {n M : ℕ} (Qmat : Matrix (Fin n) (Fin M) ℝ)
    (pBar : Fin n → ℝ) (f γ μ x₀ : ℝ) (x : Fin n → ℝ)
    (F : Set (Fin (n + 2) → ℝ)) :
    cbCompleteWorstCaseVal Qmat pBar f γ μ x₀ x F =
      sInf ((fun ξ ↦ cbCompleteRecourseVal Qmat pBar f γ μ x₀ x ξ F) '' cbUnitBox M) := (rfl)
/-- Optimal value of the complete max-min-max capital budgeting problem (`main.tex` line 1088). -/
noncomputable def cbCompleteOptVal {n M : ℕ} (Qmat : Matrix (Fin n) (Fin M) ℝ)
    (pBar : Fin n → ℝ) (f γ μ : ℝ) (X : Set ((Fin n → ℝ) × ℝ))
    (Y : Set (Fin (n + 2) → ℝ)) : ℝ :=
  sSup ((fun p : (Fin n → ℝ) × ℝ ↦
      cbCompleteWorstCaseVal Qmat pBar f γ μ p.2 p.1 (Y ∩ cbCompleteLinkingSet n p.1 p.2)) ''
    {p ∈ X | (Y ∩ cbCompleteLinkingSet n p.1 p.2).Nonempty})
lemma cbCompleteOptVal_def {n M : ℕ} (Qmat : Matrix (Fin n) (Fin M) ℝ)
    (pBar : Fin n → ℝ) (f γ μ : ℝ) (X : Set ((Fin n → ℝ) × ℝ))
    (Y : Set (Fin (n + 2) → ℝ)) :
    cbCompleteOptVal Qmat pBar f γ μ X Y =
      sSup ((fun p : (Fin n → ℝ) × ℝ ↦
          cbCompleteWorstCaseVal Qmat pBar f γ μ p.2 p.1 (Y ∩ cbCompleteLinkingSet n p.1 p.2)) ''
        {p ∈ X | (Y ∩ cbCompleteLinkingSet n p.1 p.2).Nonempty}) := (rfl)

/-- Dual box LP feasibility (`main.tex` lines 1128–1129 & 1138):
`lam1, lam2 ≥ 0` and `lam1 m - lam2 m = β m`. -/
def CBBoxDualFeasible {M : ℕ} (β lam1 lam2 : Fin M → ℝ) : Prop :=
  0 ≤ lam1 ∧ 0 ≤ lam2 ∧ ∀ m : Fin M, lam1 m - lam2 m = β m
lemma cbBoxDualFeasible_def {M : ℕ} (β lam1 lam2 : Fin M → ℝ) :
    CBBoxDualFeasible β lam1 lam2 =
      (0 ≤ lam1 ∧ 0 ≤ lam2 ∧ ∀ m : Fin M, lam1 m - lam2 m = β m) := (rfl)
@[simp, grind =] lemma cbBoxDualFeasible_iff {M : ℕ} {β lam1 lam2 : Fin M → ℝ} :
    CBBoxDualFeasible β lam1 lam2 ↔
      0 ≤ lam1 ∧ 0 ≤ lam2 ∧ ∀ m : Fin M, lam1 m - lam2 m = β m := Iff.rfl
/-- Dual objective value set `{-∑ m, (lam1 m + lam2 m) | CBBoxDualFeasible β lam1 lam2}`. -/
def cbBoxDualObjSet {M : ℕ} (β : Fin M → ℝ) : Set ℝ :=
  {val | ∃ lam1 lam2 : Fin M → ℝ, CBBoxDualFeasible β lam1 lam2 ∧ -∑ m, (lam1 m + lam2 m) = val}
/-- Dual optimal value `sSup (cbBoxDualObjSet β)`. -/
noncomputable def cbBoxDualOptVal {M : ℕ} (β : Fin M → ℝ) : ℝ := sSup (cbBoxDualObjSet β)

/-- Explicit optimal split `lam1 = max β 0`, `lam2 = max (-β) 0` for `CBBoxDualFeasible`. -/
theorem cbBoxDualFeasible_abs {M : ℕ} (β : Fin M → ℝ) :
    CBBoxDualFeasible β (fun m ↦ max (β m) 0) (fun m ↦ max (-β m) 0) ∧
      ∑ m : Fin M, (max (β m) 0 + max (-β m) 0) = ∑ m : Fin M, |β m| := by
  refine ⟨⟨fun _ ↦ le_max_right _ _, fun _ ↦ le_max_right _ _, fun m ↦ ?_⟩,
    Finset.sum_congr rfl fun m _ ↦ ?_⟩
  · dsimp only; rcases le_total 0 (β m) with hm | hm
    · rw [max_eq_left hm, max_eq_right (by linarith), sub_zero]
    · rw [max_eq_right hm, max_eq_left (by linarith), zero_sub, neg_neg]
  · rcases le_total 0 (β m) with hm | hm
    · rw [max_eq_left hm, max_eq_right (by linarith), abs_of_nonneg hm, add_zero]
    · rw [max_eq_right hm, max_eq_left (by linarith), abs_of_nonpos hm, zero_add]

/-- Adversarial box LP duality identity (`main.tex` lines 1109–1121 & 1128–1129):
minimizing `β ⬝ᵥ ξ` over `ξ ∈ [-1, 1]^M` equals `-∑ m, |β m|` and equals `cbBoxDualOptVal β`. -/
theorem cbBoxAdversarialDual {M : ℕ} (β : Fin M → ℝ) :
    sInf ((fun ξ : Fin M → ℝ ↦ β ⬝ᵥ ξ) '' {ξ | ∀ m, ξ m ∈ Set.Icc (-1 : ℝ) 1}) =
      -∑ m : Fin M, |β m| ∧
    cbBoxDualOptVal β = -∑ m : Fin M, |β m| := by
  refine ⟨sInf_box_dotProduct_eq_neg_sum_abs β, ?_⟩
  obtain ⟨hfeasStar, hsumStar⟩ := cbBoxDualFeasible_abs β
  have hvalStar : -∑ m : Fin M, (max (β m) 0 + max (-β m) 0) = -∑ m : Fin M, |β m| := by
    rw [hsumStar]
  have hle : ∀ val ∈ cbBoxDualObjSet β, val ≤ -∑ m, |β m| := by
    rintro _ ⟨l1, l2, ⟨h1, h2, heq⟩, rfl⟩
    simp only [← Finset.sum_neg_distrib]; refine Finset.sum_le_sum fun m _ ↦ ?_
    have h1m : 0 ≤ l1 m := h1 m
    have h2m : 0 ≤ l2 m := h2 m
    have habs : |β m| ≤ l1 m + l2 m := by
      rw [← heq m, abs_le]; exact ⟨by linarith, by linarith⟩
    linarith
  exact le_antisymm (csSup_le ⟨_, _, _, hfeasStar, rfl⟩ hle)
    (hvalStar ▸ le_csSup ⟨-∑ m, |β m|, hle⟩ ⟨_, _, hfeasStar, rfl⟩)

/-- Intermediate inequality-dual feasibility printed in `main.tex` line 1119:
`lam1, lam2 ≥ 0` and `lam1 m - lam2 m ≤ β m`. -/
def CBBoxDualIneqFeasible {M : ℕ} (β lam1 lam2 : Fin M → ℝ) : Prop :=
  0 ≤ lam1 ∧ 0 ≤ lam2 ∧ ∀ m : Fin M, lam1 m - lam2 m ≤ β m

lemma cbBoxDualIneqFeasible_def {M : ℕ} (β lam1 lam2 : Fin M → ℝ) :
    CBBoxDualIneqFeasible β lam1 lam2 =
      (0 ≤ lam1 ∧ 0 ≤ lam2 ∧ ∀ m : Fin M, lam1 m - lam2 m ≤ β m) := (rfl)

@[simp, grind =] lemma cbBoxDualIneqFeasible_iff {M : ℕ} {β lam1 lam2 : Fin M → ℝ} :
    CBBoxDualIneqFeasible β lam1 lam2 ↔
      0 ≤ lam1 ∧ 0 ≤ lam2 ∧ ∀ m : Fin M, lam1 m - lam2 m ≤ β m := Iff.rfl

/-- Objective value set `{-∑ m, (lam1 m + lam2 m) | CBBoxDualIneqFeasible β lam1 lam2}` of the
intermediate inequality dual (`main.tex` lines 1118–1120). -/
def cbBoxDualIneqObjSet {M : ℕ} (β : Fin M → ℝ) : Set ℝ :=
  {val | ∃ lam1 lam2 : Fin M → ℝ, CBBoxDualIneqFeasible β lam1 lam2 ∧
    -∑ m, (lam1 m + lam2 m) = val}

lemma cbBoxDualIneqObjSet_def {M : ℕ} (β : Fin M → ℝ) :
    cbBoxDualIneqObjSet β =
      {val | ∃ lam1 lam2 : Fin M → ℝ, CBBoxDualIneqFeasible β lam1 lam2 ∧
        -∑ m, (lam1 m + lam2 m) = val} := (rfl)

@[simp, grind =] lemma mem_cbBoxDualIneqObjSet_iff {M : ℕ} {β : Fin M → ℝ} {val : ℝ} :
    val ∈ cbBoxDualIneqObjSet β ↔
      ∃ lam1 lam2 : Fin M → ℝ, CBBoxDualIneqFeasible β lam1 lam2 ∧
        -∑ m, (lam1 m + lam2 m) = val := Iff.rfl

/-- Concrete EC.2.1 intermediate-dual discrepancy (`main.tex` line 1119 vs. line 1129): on the
`n = 1, M = 1` capital budgeting exposure vector `β = cbExposureVec Qmat pBar 0 x y` (`β 0 = 1`),
both the primal box minimum over `[-1, 1]^1` and the repaired equality dual `cbBoxDualOptVal β`
equal `-1`, whereas the printed inequality dual `sSup (cbBoxDualIneqObjSet β)` equals `0`. -/
theorem errata_ec2_box_dual_ineq_ne_primal :
    let Qmat : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of (fun _ _ ↦ 2)
    let pBar : Fin 1 → ℝ := fun _ ↦ 1
    let fRate : ℝ := 0
    let x : Fin 1 → ℝ := fun _ ↦ 1
    let y : Fin 1 → ℝ := fun _ ↦ 1
    let β : Fin 1 → ℝ := cbExposureVec Qmat pBar fRate x y
    β 0 = 1 ∧
      sInf ((fun ξ : Fin 1 → ℝ ↦ β ⬝ᵥ ξ) '' {ξ | ∀ m, ξ m ∈ Set.Icc (-1 : ℝ) 1}) = -1 ∧
      cbBoxDualOptVal β = -1 ∧
      sSup (cbBoxDualIneqObjSet β) = 0 ∧
      sSup (cbBoxDualIneqObjSet β) ≠
        sInf ((fun ξ : Fin 1 → ℝ ↦ β ⬝ᵥ ξ) '' {ξ | ∀ m, ξ m ∈ Set.Icc (-1 : ℝ) 1}) := by
  intro Qmat pBar fRate x y β
  have hβ0 : β 0 = 1 := by simp [β, Qmat, pBar, fRate, x, y]
  have hsum : -∑ m : Fin 1, |β m| = -1 := by
    rw [Fin.sum_univ_one, hβ0]; norm_num
  obtain ⟨hPrim, hEqDual⟩ := cbBoxAdversarialDual β
  rw [hsum] at hPrim hEqDual
  have hZeroMem : (0 : ℝ) ∈ cbBoxDualIneqObjSet β :=
    ⟨0, 0, ⟨le_rfl, le_rfl, fun m ↦ by fin_cases m; simp [hβ0]⟩, by simp⟩
  have hLeZero : ∀ val ∈ cbBoxDualIneqObjSet β, val ≤ 0 := by
    rintro _ ⟨lam1, lam2, ⟨h1, h2, _⟩, rfl⟩
    have hnn : 0 ≤ ∑ m : Fin 1, (lam1 m + lam2 m) :=
      Finset.sum_nonneg fun m _ ↦ add_nonneg (h1 m) (h2 m)
    linarith
  have hIneqSup : sSup (cbBoxDualIneqObjSet β) = 0 :=
    le_antisymm (csSup_le ⟨0, hZeroMem⟩ hLeZero) (le_csSup ⟨0, hLeZero⟩ hZeroMem)
  refine ⟨hβ0, hPrim, hEqDual, hIneqSup, ?_⟩
  rw [hIneqSup, hPrim]; norm_num

/-- EC.2.1 Network flow MILP feasibility (`main.tex` lines 1129–1138) over a decision diagram
`D : DecisionDiagram (n + 2)` encoding `(y, y₀, w₀)`. -/
def CBExactNFFeasible {n M : ℕ} (Qmat : Matrix (Fin n) (Fin M) ℝ) (pBar c : Fin n → ℝ)
    (fRate B C₁ : ℝ) (D : DecisionDiagram.{0} (n + 2))
    (x : Fin n → ℝ) (x₀ : ℝ) (v : Fin (n + 2) → ℝ) (z : D.Arc → ℝ)
    (lam1 lam2 : Fin M → ℝ) : Prop :=
  IsBinaryVec x ∧ IsBinary x₀ ∧ c ⬝ᵥ x ≤ B + C₁ * x₀ ∧
    x ≤ cbProjY v ∧ cbProjW0 v = x₀ ∧ (v, z) ∈ D.networkFlowSet ∧
    0 ≤ lam1 ∧ 0 ≤ lam2 ∧
    ∀ m : Fin M, lam1 m - lam2 m = cbExposureVec Qmat pBar fRate x (cbProjY v) m
/-- Objective value of the EC.2.1 network flow MILP (`main.tex` line 1128). -/
noncomputable def cbExactNFObjVal {n M : ℕ} (pBar : Fin n → ℝ) (fRate γ μ x₀ : ℝ)
    (x : Fin n → ℝ) (v : Fin (n + 2) → ℝ) (lam1 lam2 : Fin M → ℝ) : ℝ :=
  -γ * x₀ + ∑ i : Fin n, pBar i * ((1 - fRate) * x i + fRate * cbProjY v i) -
    (∑ m : Fin M, (lam1 m + lam2 m)) - γ * μ * cbProjY0 v
/-- Set of objective values attained by `CBExactNFFeasible`. -/
def cbExactNFObjSet {n M : ℕ} (Qmat : Matrix (Fin n) (Fin M) ℝ) (pBar c : Fin n → ℝ)
    (fRate γ μ B C₁ : ℝ) (D : DecisionDiagram.{0} (n + 2)) : Set ℝ :=
  {val | ∃ (x : Fin n → ℝ) (x₀ : ℝ) (v : Fin (n + 2) → ℝ) (z : D.Arc → ℝ)
    (lam1 lam2 : Fin M → ℝ),
    CBExactNFFeasible Qmat pBar c fRate B C₁ D x x₀ v z lam1 lam2 ∧
      cbExactNFObjVal pBar fRate γ μ x₀ x v lam1 lam2 = val}
/-- Optimal value `sSup (cbExactNFObjSet ...)` of the EC.2.1 network flow MILP (`main.tex`
line 1128). -/
noncomputable def cbExactNFOptVal {n M : ℕ} (Qmat : Matrix (Fin n) (Fin M) ℝ)
    (pBar c : Fin n → ℝ) (fRate γ μ B C₁ : ℝ) (D : DecisionDiagram.{0} (n + 2)) : ℝ :=
  sSup (cbExactNFObjSet Qmat pBar c fRate γ μ B C₁ D)

private lemma cbCompletePayoff_eq_affine_v {n M : ℕ}
    (Qmat : Matrix (Fin n) (Fin M) ℝ) (pBar : Fin n → ℝ) (fRate γ μ x₀ : ℝ)
    (x : Fin n → ℝ) (ξ : Fin M → ℝ) :
    ∃ (c₀ : ℝ) (w : Fin (n + 2) → ℝ),
      ∀ v : Fin (n + 2) → ℝ,
        cbCompletePayoff Qmat pBar fRate γ μ x₀ (cbProjY0 v) x (cbProjY v) ξ = c₀ + w ⬝ᵥ v := by
  let w : Fin (n + 2) → ℝ := fun k ↦
    if hk : k.1 < n then fRate * pBar ⟨k.1, hk⟩ * (1 + ∑ m : Fin M, (Qmat ⟨k.1, hk⟩ m / 2) * ξ m)
    else if k.1 = n then -γ * μ else 0
  let c₀ : ℝ := -γ * x₀ +
    ∑ i : Fin n, pBar i * (1 - fRate) * x i * (1 + ∑ m : Fin M, (Qmat i m / 2) * ξ m)
  refine ⟨c₀, w, fun v ↦ ?_⟩
  have hw : w ⬝ᵥ v =
      (∑ i : Fin n, fRate * pBar i * (1 + ∑ m, (Qmat i m / 2) * ξ m) * cbProjY v i) +
        (-γ * μ) * cbProjY0 v := by
    simp only [dotProduct, Fin.sum_univ_castSucc]
    have hlast : w (Fin.last (n + 1)) = 0 := by simp [w]
    have hn : w (Fin.last n).castSucc = -γ * μ := by simp [w]
    have hv_n : v (Fin.last n).castSucc = cbProjY0 v := rfl
    rw [hlast, zero_mul, add_zero, hn, hv_n]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hwi : w i.castSucc.castSucc =
        fRate * pBar i * (1 + ∑ m : Fin M, (Qmat i m / 2) * ξ m) := by simp [w, i.isLt]
    rw [hwi]; rfl
  unfold cbCompletePayoff cbExposureVec
  rw [hw]; dsimp only [c₀, dotProduct]
  have hsum_comm :
      (∑ m : Fin M, (∑ i : Fin n, (Qmat i m / 2) * pBar i *
        ((1 - fRate) * x i + fRate * cbProjY v i)) * ξ m) =
      ∑ i : Fin n, ∑ m : Fin M, (Qmat i m / 2) * pBar i *
        ((1 - fRate) * x i + fRate * cbProjY v i) * ξ m := by
    simp_rw [Finset.sum_mul]; exact Finset.sum_comm
  have hsum_eq : (∑ i : Fin n, pBar i * ((1 - fRate) * x i + fRate * cbProjY v i) +
      ∑ i : Fin n, ∑ m : Fin M, (Qmat i m / 2) * pBar i *
        ((1 - fRate) * x i + fRate * cbProjY v i) * ξ m) =
      (∑ i : Fin n, pBar i * (1 - fRate) * x i * (1 + ∑ m : Fin M, (Qmat i m / 2) * ξ m)) +
        ∑ i : Fin n, fRate * pBar i * (1 + ∑ m : Fin M, (Qmat i m / 2) * ξ m) * cbProjY v i := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hinner :
        (∑ m : Fin M, (Qmat i m / 2) * pBar i * ((1 - fRate) * x i + fRate * cbProjY v i) * ξ m) =
        pBar i * ((1 - fRate) * x i + fRate * cbProjY v i) *
          (∑ m : Fin M, (Qmat i m / 2) * ξ m) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hinner]; ring
  rw [hsum_comm]; linarith

private lemma cbCompleteRecourseVal_convexHull_eq {n M : ℕ}
    (Qmat : Matrix (Fin n) (Fin M) ℝ) (pBar : Fin n → ℝ) (fRate γ μ x₀ : ℝ)
    (x : Fin n → ℝ) (ξ : Fin M → ℝ) {F : Set (Fin (n + 2) → ℝ)}
    (hF_fin : F.Finite) (hF_ne : F.Nonempty) :
    cbCompleteRecourseVal Qmat pBar fRate γ μ x₀ x ξ (convexHull ℝ F) =
      cbCompleteRecourseVal Qmat pBar fRate γ μ x₀ x ξ F := by
  obtain ⟨c₀, w, haff⟩ := cbCompletePayoff_eq_affine_v Qmat pBar fRate γ μ x₀ x ξ
  have hrec : ∀ S : Set (Fin (n + 2) → ℝ), IsCompact S → S.Nonempty →
      cbCompleteRecourseVal Qmat pBar fRate γ μ x₀ x ξ S = c₀ - arboRecourseVal (-w) S := by
    intro S hS_comp hS_ne
    rw [cbCompleteRecourseVal, arboRecourseVal_def]
    have himg1 : ((fun v ↦
        cbCompletePayoff Qmat pBar fRate γ μ x₀ (cbProjY0 v) x (cbProjY v) ξ) '' S) =
        ((fun v ↦ c₀ + -((-w) ⬝ᵥ v)) '' S) :=
      Set.image_congr fun v _ ↦ by rw [haff v, neg_dotProduct, neg_neg]
    have hbdd : BddAbove ((fun v ↦ -((-w) ⬝ᵥ v)) '' S) :=
      (hS_comp.image (continuous_dot (-w)).neg).bddAbove
    rw [himg1, sSup_const_add_image hS_ne hbdd, sSup_neg_image_eq_neg_sInf_image]
    ring
  rw [hrec _ (hF_fin.isCompact_convexHull ℝ) hF_ne.convexHull,
    hrec _ hF_fin.isCompact hF_ne, arboRecourseVal_convexHull_eq (-w) hF_fin hF_ne]

/-- Every feasible first-stage pair `p ∈ cbCompleteFirstStageSet c B C₁` admits a feasible
second-stage recourse vector (`y = x`, `y₀ = 0`, `w₀ = x₀`). -/
theorem cbComplete_firstStage_feasible {n : ℕ} {c : Fin n → ℝ} {B C₁ C₂ : ℝ}
    {p : (Fin n → ℝ) × ℝ} (hp : p ∈ cbCompleteFirstStageSet c B C₁) :
    (cbCompleteRecourseSet c B C₁ C₂ ∩ cbCompleteLinkingSet n p.1 p.2).Nonempty := by
  refine ⟨cbPackRecourse p.1 0 p.2, ⟨isBinaryVec_cbPackRecourse_iff.mpr
    ⟨hp.1, isBinary_zero, hp.2.1⟩, ?_⟩, mem_cbCompleteLinkingSet_iff.mpr ⟨by simp, by simp⟩⟩
  simp only [cbProjY_cbPackRecourse, cbProjW0_cbPackRecourse, cbProjY0_cbPackRecourse, mul_zero,
    add_zero]; exact hp.2.2

/-- The first-stage feasible set `cbCompleteFirstStageSet c B C₁` is finite. -/
theorem cbComplete_firstStage_finite {n : ℕ} (c : Fin n → ℝ) (B C₁ : ℝ) :
    (cbCompleteFirstStageSet c B C₁).Finite := by
  have hbin01 : {r : ℝ | IsBinary r}.Finite :=
    ((Set.finite_singleton (1 : ℝ)).insert 0).subset fun r hr ↦ by
      rcases (isBinary_iff r).mp hr with rfl | rfl <;> simp
  exact ((finite_setOf_isBinaryVec (Fin n)).prod hbin01).subset fun p hp ↦ ⟨hp.1, hp.2.1⟩

private lemma cbComplete_nf_nonempty {n M : ℕ} (Qmat : Matrix (Fin n) (Fin M) ℝ)
    (pBar c : Fin n → ℝ) (fRate γ μ B C₁ C₂ : ℝ) (hB : 0 ≤ B)
    (D : DecisionDiagram.{0} (n + 2))
    (hRelax : D.IsRelaxedFor (cbCompleteRecourseSet c B C₁ C₂)) :
    (cbExactNFObjSet Qmat pBar c fRate γ μ B C₁ D).Nonempty := by
  rcases cbComplete_firstStage_feasible
    (⟨isBinaryVec_zero, isBinary_zero, by simp [hB]⟩ : (0, 0) ∈ cbCompleteFirstStageSet c B C₁) with
    ⟨v₀, hv₀Y, hv₀S⟩
  have hv₀_fp : v₀ ∈ D.flowProjection :=
    DecisionDiagram.convexHull_subset_flowProjection_of_isRelaxedFor hRelax
      (subset_convexHull ℝ _ hv₀Y)
  rcases DecisionDiagram.mem_flowProjection_iff.mp hv₀_fp with ⟨z₀, hz₀_nn, hz₀_fl, hz₀_v⟩
  set β₀ := cbExposureVec Qmat pBar fRate 0 (cbProjY v₀)
  obtain ⟨⟨h1, h2, heq⟩, _⟩ := cbBoxDualFeasible_abs β₀
  have hlink := mem_cbCompleteLinkingSet_iff.mp hv₀S
  exact ⟨_, 0, 0, v₀, z₀, _, _,
    ⟨isBinaryVec_zero, isBinary_zero, by simp [hB], hlink.2, hlink.1,
      DecisionDiagram.mem_networkFlowSet_iff.mpr ⟨hz₀_nn, hz₀_fl, hz₀_v⟩, h1, h2, heq⟩, rfl⟩

private lemma isUnitIntervalVec_of_mem_flowProjection {n : ℕ} {D : DecisionDiagram.{0} n}
    {v : Fin n → ℝ} (hv : v ∈ D.flowProjection) : IsUnitIntervalVec v := by
  rw [DecisionDiagram.flowProjection_eq_convexHull_solutionSet] at hv
  have hsub : D.solutionSet ⊆ {u : Fin n → ℝ | IsUnitIntervalVec u} := fun u hu k ↦
    ⟨(DecisionDiagram.isBinaryVec_of_mem_solutionSet hu k).nonneg,
     (DecisionDiagram.isBinaryVec_of_mem_solutionSet hu k).le_one⟩
  exact convexHull_min hsub (convex_setOf_isUnitIntervalVec (Fin n)) hv

private lemma cbComplete_nf_bddAbove {n M : ℕ} (Qmat : Matrix (Fin n) (Fin M) ℝ)
    (pBar c : Fin n → ℝ) (fRate γ μ B C₁ : ℝ) (D : DecisionDiagram.{0} (n + 2)) :
    BddAbove (cbExactNFObjSet Qmat pBar c fRate γ μ B C₁ D) := by
  refine ⟨|γ| + (∑ i, |pBar i| * (|1 - fRate| + |fRate|)) + |γ * μ|, ?_⟩
  rintro _ ⟨x, x₀, v, z, lam1, lam2, ⟨hx, hx₀, _, _, _, hvz, h1, h2, _⟩, rfl⟩
  have hv_box : IsUnitIntervalVec v := isUnitIntervalVec_of_mem_flowProjection ⟨(v, z), hvz, rfl⟩
  have hlam_nn : 0 ≤ ∑ m, (lam1 m + lam2 m) :=
    Finset.sum_nonneg fun m _ ↦ add_nonneg (h1 m) (h2 m)
  have hsum_le : ∑ i : Fin n, pBar i * ((1 - fRate) * x i + fRate * cbProjY v i) ≤
      ∑ i, |pBar i| * (|1 - fRate| + |fRate|) := by
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have h1_abs := abs_linComb_le_of_unit (a := 1 - fRate) (b := fRate)
      ⟨(hx i).nonneg, (hx i).le_one⟩ (hv_box ⟨i.1, by omega⟩)
    exact (le_abs_self _).trans
      ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left h1_abs (abs_nonneg _)))
  have hgx : -γ * x₀ ≤ |γ| := by
    have hx₀_abs : |x₀| ≤ 1 := abs_le.mpr ⟨by linarith [hx₀.nonneg], hx₀.le_one⟩
    exact (le_abs_self _).trans
      (by rw [abs_mul, abs_neg]; exact mul_le_of_le_one_right (abs_nonneg _) hx₀_abs)
  have hgy : -(γ * μ * cbProjY0 v) ≤ |γ * μ| := by
    have h0 : 0 ≤ cbProjY0 v := (hv_box ⟨n, by omega⟩).1
    have h1y : cbProjY0 v ≤ 1 := (hv_box ⟨n, by omega⟩).2
    have hy₀_abs : |cbProjY0 v| ≤ 1 := abs_le.mpr ⟨by linarith, h1y⟩
    exact (le_abs_self _).trans
      (by rw [abs_neg, abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hy₀_abs)
  have hobj : cbExactNFObjVal pBar fRate γ μ x₀ x v lam1 lam2 =
      -γ * x₀ + ∑ i : Fin n, pBar i * ((1 - fRate) * x i + fRate * cbProjY v i) -
        (∑ m : Fin M, (lam1 m + lam2 m)) + -(γ * μ * cbProjY0 v) := by
    dsimp [cbExactNFObjVal]; ring
  linarith

private lemma cbComplete_sep {n : ℕ} {c : Fin n → ℝ} {B C₁ C₂ : ℝ} {x : Fin n → ℝ} {x₀ : ℝ}
    (hx : IsBinaryVec x) (hx₀ : IsBinary x₀) :
    convexHull ℝ (cbCompleteRecourseSet c B C₁ C₂ ∩ cbCompleteLinkingSet n x x₀) =
      convexHull ℝ (cbCompleteRecourseSet c B C₁ C₂) ∩ cbCompleteLinkingSet n x x₀ :=
  convexHull_inter_selectiveLinkingSet_of_linked_binary
    (∅ : Set (Fin (n + 2) × (Fin n ⊕ Unit)))
    {((⟨n + 1, by omega⟩ : Fin (n + 2)), (Sum.inr () : Fin n ⊕ Unit))}
    {p | ∃ i : Fin n, p = (⟨i.1, by omega⟩, Sum.inl i)}
    (fun _ (hv : _ ∈ cbCompleteRecourseSet c B C₁ C₂) ↦ hv.1)
    (x := Sum.elim x fun _ : Unit ↦ x₀) (by rintro ⟨_, i | ⟨⟩⟩ _; exacts [hx i, hx₀])

private lemma cbComplete_sInf_box {n M : ℕ} (Qmat : Matrix (Fin n) (Fin M) ℝ) (pBar : Fin n → ℝ)
    (fRate γ μ x₀ : ℝ) (x : Fin n → ℝ) (v : Fin (n + 2) → ℝ) :
    sInf ((fun ξ ↦ cbCompletePayoff Qmat pBar fRate γ μ x₀ (cbProjY0 v) x (cbProjY v) ξ) ''
        cbUnitBox M) =
      (-γ * x₀ - γ * μ * cbProjY0 v +
        ∑ i : Fin n, pBar i * ((1 - fRate) * x i + fRate * cbProjY v i)) -
        ∑ m : Fin M, |cbExposureVec Qmat pBar fRate x (cbProjY v) m| := by
  let base : ℝ := -γ * x₀ - γ * μ * cbProjY0 v +
    ∑ i : Fin n, pBar i * ((1 - fRate) * x i + fRate * cbProjY v i)
  set β := cbExposureVec Qmat pBar fRate x (cbProjY v)
  have himg : ((fun ξ ↦ cbCompletePayoff Qmat pBar fRate γ μ x₀ (cbProjY0 v) x (cbProjY v) ξ) ''
      cbUnitBox M) = ((fun ξ ↦ base + β ⬝ᵥ ξ) '' cbUnitBox M) := rfl
  rw [himg, sInf_const_add_image (cbUnitBox_nonempty M)
    ((cbUnitBox_isCompact M).image (continuous_dot β)).bddBelow base,
    sInf_box_dotProduct_eq_neg_sum_abs β]; ring

/-- Relaxed decision diagram dual upper bound for complete capital budgeting (`main.tex`
lines 1101–1140). -/
theorem cbCompleteOptVal_le_cbNFOptVal_of_isRelaxedFor {n M : ℕ}
    (Qmat : Matrix (Fin n) (Fin M) ℝ) (pBar c : Fin n → ℝ) (fRate γ μ B C₁ C₂ : ℝ)
    (hB : 0 ≤ B) (D : DecisionDiagram.{0} (n + 2))
    (hRelax : D.IsRelaxedFor (cbCompleteRecourseSet c B C₁ C₂)) :
    cbCompleteOptVal Qmat pBar fRate γ μ (cbCompleteFirstStageSet c B C₁)
      (cbCompleteRecourseSet c B C₁ C₂) ≤
      cbExactNFOptVal Qmat pBar c fRate γ μ B C₁ D := by
  have hY_bin : cbCompleteRecourseSet c B C₁ C₂ ⊆ {v | IsBinaryVec v} := fun _ hv ↦ hv.1
  have hbdd_nf := cbComplete_nf_bddAbove Qmat pBar c fRate γ μ B C₁ D
  have hp₀ : (0, 0) ∈ {p ∈ cbCompleteFirstStageSet c B C₁ |
      (cbCompleteRecourseSet c B C₁ C₂ ∩ cbCompleteLinkingSet n p.1 p.2).Nonempty} :=
    ⟨⟨isBinaryVec_zero, isBinary_zero, by simp [hB]⟩,
      cbComplete_firstStage_feasible (p := (0, 0)) ⟨isBinaryVec_zero, isBinary_zero, by simp [hB]⟩⟩
  rw [cbCompleteOptVal, cbExactNFOptVal]
  refine csSup_le (Set.Nonempty.image _ ⟨(0, 0), hp₀⟩) ?_
  rintro _ ⟨⟨x, x₀⟩, ⟨hxX, hne_x⟩, rfl⟩
  have hfin : (cbCompleteRecourseSet c B C₁ C₂ ∩ cbCompleteLinkingSet n x x₀).Finite :=
    ((finite_setOf_isBinaryVec (Fin (n + 2))).subset hY_bin).subset Set.inter_subset_left
  let C : Set (Fin (n + 2) → ℝ) :=
    convexHull ℝ (cbCompleteRecourseSet c B C₁ C₂ ∩ cbCompleteLinkingSet n x x₀)
  let L : (Fin M → ℝ) → (Fin (n + 2) → ℝ) → ℝ :=
    fun ξ v ↦ cbCompletePayoff Qmat pBar fRate γ μ x₀ (cbProjY0 v) x (cbProjY v) ξ
  have hcont_ξ : ∀ v ∈ C, ContinuousOn (fun ξ ↦ L ξ v) (cbUnitBox M) := fun v _ ↦
    (continuous_affine_dot (-γ * x₀ - γ * μ * cbProjY0 v +
      ∑ i, pBar i * ((1 - fRate) * x i + fRate * cbProjY v i))
      (cbExposureVec Qmat pBar fRate x (cbProjY v))).continuousOn
  have hconv_ξ : ∀ v ∈ C, ConvexOn ℝ (cbUnitBox M) (fun ξ ↦ L ξ v) := fun v _ ↦
    convexOn_affine_dot (cbUnitBox_convex M) (-γ * x₀ - γ * μ * cbProjY0 v +
      ∑ i, pBar i * ((1 - fRate) * x i + fRate * cbProjY v i))
      (cbExposureVec Qmat pBar fRate x (cbProjY v))
  have hcont_v : ∀ ξ ∈ cbUnitBox M, ContinuousOn (fun v ↦ L ξ v) C := fun ξ _ ↦ by
    obtain ⟨c₀, w, haff⟩ := cbCompletePayoff_eq_affine_v Qmat pBar fRate γ μ x₀ x ξ
    exact (funext haff : (fun v ↦ L ξ v) = _) ▸ (continuous_affine_dot c₀ w).continuousOn
  have hconc_v : ∀ ξ ∈ cbUnitBox M, ConcaveOn ℝ C (fun v ↦ L ξ v) := fun ξ _ ↦ by
    obtain ⟨c₀, w, haff⟩ := cbCompletePayoff_eq_affine_v Qmat pBar fRate γ μ x₀ x ξ
    exact (funext haff : (fun v ↦ L ξ v) = _) ▸ concaveOn_affine_dot (convex_convexHull ℝ _) c₀ w
  have hwc_eq : cbCompleteWorstCaseVal Qmat pBar fRate γ μ x₀ x
      (cbCompleteRecourseSet c B C₁ C₂ ∩ cbCompleteLinkingSet n x x₀) =
      GameTheory.minimaxValue (cbUnitBox M) C L := by
    rw [GameTheory.minimaxValue_def, cbCompleteWorstCaseVal]
    congr 1; refine Set.image_congr fun ξ _ ↦ ?_
    exact (cbCompleteRecourseVal_convexHull_eq Qmat pBar fRate γ μ x₀ x ξ hfin hne_x).symm
  obtain ⟨vStar, hvStar_C, hvStar_eq, _⟩ :=
    exists_sInf_eq_minimaxValue_of_quasiconvexOn (cbUnitBox_nonempty M) hne_x.convexHull
      (hfin.isCompact_convexHull ℝ)
      (fun v hv ↦ ((cbUnitBox_isCompact M).image_of_continuousOn (hcont_ξ v hv)).bddBelow)
      (fun v hv ↦ (hcont_ξ v hv).lowerSemicontinuousOn) (fun v hv ↦ (hconv_ξ v hv).quasiconvexOn)
      (fun ξ hξ ↦ (hcont_v ξ hξ).upperSemicontinuousOn) (fun ξ hξ ↦ (hconc_v ξ hξ).quasiconcaveOn)
  dsimp only; rw [hwc_eq, ← hvStar_eq, cbComplete_sInf_box]
  have hvStar_sep :=
    (cbComplete_sep (c := c) (B := B) (C₁ := C₁) (C₂ := C₂) hxX.1 hxX.2.1) ▸ hvStar_C
  rcases DecisionDiagram.mem_flowProjection_iff.mp
    (DecisionDiagram.convexHull_subset_flowProjection_of_isRelaxedFor hRelax hvStar_sep.1) with
    ⟨zStar, hz_nn, hz_fl, hz_v⟩
  set β := cbExposureVec Qmat pBar fRate x (cbProjY vStar)
  obtain ⟨⟨h1, h2, heq⟩, hsum_abs⟩ := cbBoxDualFeasible_abs β
  have hlink := mem_cbCompleteLinkingSet_iff.mp hvStar_sep.2
  have hfeas_nf : CBExactNFFeasible Qmat pBar c fRate B C₁ D x x₀ vStar zStar _ _ :=
    ⟨hxX.1, hxX.2.1, hxX.2.2, hlink.2, hlink.1,
      DecisionDiagram.mem_networkFlowSet_iff.mpr ⟨hz_nn, hz_fl, hz_v⟩, h1, h2, heq⟩
  have hobj_eq : cbExactNFObjVal pBar fRate γ μ x₀ x vStar
      (fun m ↦ max (β m) 0) (fun m ↦ max (-β m) 0) =
      (-γ * x₀ - γ * μ * cbProjY0 vStar +
        ∑ i : Fin n, pBar i * ((1 - fRate) * x i + fRate * cbProjY vStar i)) - ∑ m, |β m| := by
    dsimp [cbExactNFObjVal]; rw [hsum_abs]; ring
  exact hobj_eq ▸ le_csSup hbdd_nf ⟨x, x₀, vStar, zStar, _, _, hfeas_nf, rfl⟩

/-- **EC.2.1 Exact Network Flow Equivalence (`main.tex` lines 1127–1140)**: for any exact
decision diagram `D` encoding `cbCompleteRecourseSet c B C₁ C₂`, the complete max-min-max
capital budgeting optimal value equals `cbExactNFOptVal`. -/
theorem cbCompleteOptVal_eq_cbExactNFOptVal {n M : ℕ}
    (Qmat : Matrix (Fin n) (Fin M) ℝ) (pBar c : Fin n → ℝ) (fRate γ μ B C₁ C₂ : ℝ)
    (hB : 0 ≤ B) (D : DecisionDiagram.{0} (n + 2))
    (hExact : D.IsExactFor (cbCompleteRecourseSet c B C₁ C₂)) :
    cbCompleteOptVal Qmat pBar fRate γ μ (cbCompleteFirstStageSet c B C₁)
      (cbCompleteRecourseSet c B C₁ C₂) =
      cbExactNFOptVal Qmat pBar c fRate γ μ B C₁ D := by
  refine le_antisymm
    (cbCompleteOptVal_le_cbNFOptVal_of_isRelaxedFor Qmat pBar c fRate γ μ B C₁ C₂ hB D
      hExact.isRelaxedFor) ?_
  have hbdd_opt : BddAbove ((fun p : (Fin n → ℝ) × ℝ ↦
      cbCompleteWorstCaseVal Qmat pBar fRate γ μ p.2 p.1
        (cbCompleteRecourseSet c B C₁ C₂ ∩ cbCompleteLinkingSet n p.1 p.2)) ''
      {p ∈ cbCompleteFirstStageSet c B C₁ |
        (cbCompleteRecourseSet c B C₁ C₂ ∩ cbCompleteLinkingSet n p.1 p.2).Nonempty}) :=
    (((cbComplete_firstStage_finite c B C₁).subset
      (fun p (hp : p ∈ {p ∈ cbCompleteFirstStageSet c B C₁ |
        (cbCompleteRecourseSet c B C₁ C₂ ∩ cbCompleteLinkingSet n p.1 p.2).Nonempty}) ↦
        hp.1)).image _).bddAbove
  rw [cbExactNFOptVal]
  refine csSup_le (cbComplete_nf_nonempty Qmat pBar c fRate γ μ B C₁ C₂ hB D hExact.isRelaxedFor) ?_
  rintro _ ⟨x, x₀, v, z, lam1, lam2, ⟨hx, hx₀, hbud, hxy, hw₀, hvz, h1, h2, hlam_eq⟩, rfl⟩
  have hv_conv : v ∈ convexHull ℝ (cbCompleteRecourseSet c B C₁ C₂) :=
    (DecisionDiagram.flowProjection_eq_convexHull_of_isExactFor hExact) ▸ ⟨(v, z), hvz, rfl⟩
  have hv_C : v ∈ convexHull ℝ (cbCompleteRecourseSet c B C₁ C₂ ∩ cbCompleteLinkingSet n x x₀) :=
    (cbComplete_sep hx hx₀).symm ▸ ⟨hv_conv, mem_cbCompleteLinkingSet_iff.mpr ⟨hw₀, hxy⟩⟩
  have hne_x : (cbCompleteRecourseSet c B C₁ C₂ ∩ cbCompleteLinkingSet n x x₀).Nonempty :=
    (convexHull_nonempty_iff (𝕜 := ℝ)).mp ⟨v, hv_C⟩
  have hfin : (cbCompleteRecourseSet c B C₁ C₂ ∩ cbCompleteLinkingSet n x x₀).Finite :=
    ((finite_setOf_isBinaryVec (Fin (n + 2))).subset
      fun _ (hv : _ ∈ cbCompleteRecourseSet c B C₁ C₂) ↦ hv.1).subset Set.inter_subset_left
  let base : ℝ := -γ * x₀ - γ * μ * cbProjY0 v +
    ∑ i : Fin n, pBar i * ((1 - fRate) * x i + fRate * cbProjY v i)
  set β := cbExposureVec Qmat pBar fRate x (cbProjY v)
  have hobj_le : cbExactNFObjVal pBar fRate γ μ x₀ x v lam1 lam2 ≤ base - ∑ m : Fin M, |β m| := by
    have hsum_le : ∑ m : Fin M, |β m| ≤ ∑ m : Fin M, (lam1 m + lam2 m) := by
      refine Finset.sum_le_sum fun m _ ↦ ?_
      have h1m : 0 ≤ lam1 m := h1 m; have h2m : 0 ≤ lam2 m := h2 m
      rw [← hlam_eq m, abs_le]; exact ⟨by linarith, by linarith⟩
    dsimp [cbExactNFObjVal, base]; linarith
  have hwc_ge : base - ∑ m : Fin M, |β m| ≤
      cbCompleteWorstCaseVal Qmat pBar fRate γ μ x₀ x
        (cbCompleteRecourseSet c B C₁ C₂ ∩ cbCompleteLinkingSet n x x₀) := by
    rw [← cbComplete_sInf_box Qmat pBar fRate γ μ x₀ x v, cbCompleteWorstCaseVal]
    have hbdd_box : BddBelow ((fun ξ ↦ base + β ⬝ᵥ ξ) '' cbUnitBox M) :=
      ((cbUnitBox_isCompact M).image (continuous_affine_dot base β)).bddBelow
    refine le_csInf ((cbUnitBox_nonempty M).image _) ?_
    rintro _ ⟨ξ, hξ, rfl⟩
    refine (csInf_le hbdd_box ⟨ξ, hξ, rfl⟩).trans ?_
    dsimp only
    rw [← cbCompleteRecourseVal_convexHull_eq Qmat pBar fRate γ μ x₀ x ξ hfin hne_x,
      cbCompleteRecourseVal]
    obtain ⟨c₀, w, haff⟩ := cbCompletePayoff_eq_affine_v Qmat pBar fRate γ μ x₀ x ξ
    have hbdd_c : BddAbove ((fun u ↦ cbCompletePayoff Qmat pBar fRate γ μ x₀ (cbProjY0 u) x
        (cbProjY u) ξ) ''
        convexHull ℝ (cbCompleteRecourseSet c B C₁ C₂ ∩ cbCompleteLinkingSet n x x₀)) :=
      (funext haff : (fun u ↦ cbCompletePayoff Qmat pBar fRate γ μ x₀ (cbProjY0 u) x
        (cbProjY u) ξ) = _) ▸
        ((hfin.isCompact_convexHull ℝ).image (continuous_affine_dot c₀ w)).bddAbove
    exact le_csSup hbdd_c ⟨v, hv_C, rfl⟩
  rw [cbCompleteOptVal]
  exact (hobj_le.trans hwc_ge).trans (le_csSup hbdd_opt ⟨(x, x₀), ⟨⟨hx, hx₀, hbud⟩, hne_x⟩, rfl⟩)

end CompleteCapitalBudgeting

end Papers.arxiv_2403_19471
