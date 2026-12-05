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

public import PaperLib.Optimization.Minimax.SionMinimax
public import Papers.arxiv_2403_19471.CapitalBudgeting

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Capital Budgeting $K$-Adaptability Formulation and McCormick Linearization

Formalization of Electronic Companion Section EC.2.2 (`\label{ECsub:KAdaptCapital}`, `main.tex`
lines 1146–1191) and Section 6.2.1 (`main.tex` line 782) of Merve Bodur, Timothy C. Y. Chan, and
Ian Yihang Zhu, *Network Flow Models for Robust Binary Optimization with Selective Adaptability*,
`arXiv:2403.19471v1`, under standard Lean axioms:

1. **McCormick bilinear envelope (`main.tex` line 1183)**: `mccormick_bilinear_iff`, proving exact
   equivalence between `0 ≤ q ∧ q ≤ y ∧ q ≤ π ∧ π + y - 1 ≤ q` and `q = π * y` for binary
   `y ∈ {0, 1}` and simplex weight `π ∈ [0, 1]`.
2. **$K$-adaptability inner minimax duality & primal lower bound (`main.tex` lines 782,
   1151–1189)**: `cbKAdaptInnerVal_eq_cbKAdaptDualOptVal`, `bddAbove_cbKAdaptObjSet`, and
   `cbKAdaptOptVal_le_cbCompleteOptVal`.
3. **Errata 4a unboundedness disproof & concrete witness (`main.tex` lines 1170 & 1181)**:
   `errata4a_cbKAdapt_printed_min_not_bddBelow` and the unconditional concrete counterexample
   `errata4a_cbKAdapt_concrete_unbounded`.

## Main declarations

- `Papers.«arxiv-2403.19471».mccormick_bilinear_iff`,
  `Papers.«arxiv-2403.19471».cbKAdaptInnerVal`,
  `Papers.«arxiv-2403.19471».CBKAdaptDualFeasible`,
  `Papers.«arxiv-2403.19471».cbKAdaptObjVal`,
  `Papers.«arxiv-2403.19471».cbKAdaptDualObjSet`,
  `Papers.«arxiv-2403.19471».cbKAdaptDualOptVal`,
  `Papers.«arxiv-2403.19471».CBKAdaptFeasible`,
  `Papers.«arxiv-2403.19471».cbKAdaptObjSet`,
  `Papers.«arxiv-2403.19471».cbKAdaptOptVal`,
  `Papers.«arxiv-2403.19471».bddAbove_cbKAdaptObjSet`,
  `Papers.«arxiv-2403.19471».cbKAdaptInnerVal_eq_cbKAdaptDualOptVal`,
  `Papers.«arxiv-2403.19471».cbKAdaptOptVal_le_cbCompleteOptVal`,
  `Papers.«arxiv-2403.19471».errata4a_cbKAdapt_printed_min_not_bddBelow`,
  `Papers.«arxiv-2403.19471».errata4a_cbKAdapt_concrete_unbounded`.

## Formalization notes

- **Errata 4a (`main.tex` lines 1161, 1170, 1181)**: In Section EC.2.2
  (`\label{ECsub:KAdaptCapital}`), the dualized inner $K$-adaptability subproblem and resulting
  MILP print `\min` instead of `\max` with objective `-∑_m (λ^1_m + λ^2_m) + ...` over
  `λ^1, λ^2 ≥ 0`. Adding `(t, ..., t)` (`t ≥ 0`) to both `λ^1` and `λ^2` preserves `λ^1 - λ^2` and
  nonnegativity while driving the objective to `-∞`, so the printed minimization objective is
  unbounded below (`errata4a_cbKAdapt_printed_min_not_bddBelow`,
  `errata4a_cbKAdapt_concrete_unbounded`); maximizing restores strong duality and yields a valid
  primal lower bound (`cbKAdaptOptVal_le_cbCompleteOptVal`).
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

private lemma sInf_box_dotProduct_eq_neg_sum_abs {M : ℕ} (β : Fin M → ℝ) :
    sInf ((fun ξ : Fin M → ℝ ↦ β ⬝ᵥ ξ) '' cbUnitBox M) = -∑ m : Fin M, |β m| := by
  have hlow : ∀ ξ ∈ cbUnitBox M, -∑ m : Fin M, |β m| ≤ β ⬝ᵥ ξ := fun ξ hξ ↦ by
    have hξ' := mem_cbUnitBox_iff.mp hξ
    simp only [dotProduct, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun m _ ↦ ?_
    have habs : |β m * ξ m| ≤ |β m| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr (hξ' m))
    linarith [(abs_le.mp habs).1]
  refine le_antisymm ?_
    (le_csInf ((cbUnitBox_nonempty M).image _) (by rintro _ ⟨ξ, hξ, rfl⟩; exact hlow ξ hξ))
  let ξStar : Fin M → ℝ := fun m ↦ if 0 ≤ β m then -1 else 1
  have hξStar : ξStar ∈ cbUnitBox M := mem_cbUnitBox_iff.mpr fun m ↦ by
    dsimp [ξStar]; split_ifs <;> constructor <;> norm_num
  have hval : β ⬝ᵥ ξStar = -∑ m : Fin M, |β m| := by
    simp only [dotProduct, ξStar, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    split_ifs with hm
    · rw [abs_of_nonneg hm]; ring
    · push Not at hm; rw [abs_of_neg hm]; ring
  exact hval ▸ csInf_le ⟨-∑ m, |β m|, by rintro _ ⟨ξ, hξ, rfl⟩; exact hlow ξ hξ⟩
    ⟨ξStar, hξStar, rfl⟩

private def cbUnitSimplex (K : ℕ) : Set (Fin K → ℝ) :=
  {π | (∀ k : Fin K, 0 ≤ π k) ∧ ∑ k : Fin K, π k = 1}

private lemma single_mem_cbUnitSimplex {K : ℕ} (k : Fin K) :
    Pi.single k (1 : ℝ) ∈ cbUnitSimplex K :=
  ⟨fun j ↦ by simp only [Pi.single_apply]; split_ifs <;> norm_num, by simp⟩

private lemma mem_Icc_of_mem_cbUnitSimplex {K : ℕ} {π : Fin K → ℝ}
    (hπ : π ∈ cbUnitSimplex K) (k : Fin K) : π k ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨hπ.1 k, (Finset.single_le_sum (fun j _ ↦ hπ.1 j) (Finset.mem_univ k)).trans_eq hπ.2⟩

private lemma convex_cbUnitSimplex (K : ℕ) : Convex ℝ (cbUnitSimplex K) := by
  intro π₁ h₁ π₂ h₂ a b ha hb hab
  refine ⟨fun k ↦ add_nonneg (mul_nonneg ha (h₁.1 k)) (mul_nonneg hb (h₂.1 k)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    h₁.2, h₂.2]; linarith

private lemma isCompact_cbUnitSimplex (K : ℕ) : IsCompact (cbUnitSimplex K) := by
  have heq : cbUnitSimplex K =
      (⋂ k : Fin K, {π : Fin K → ℝ | 0 ≤ π k}) ∩ {π : Fin K → ℝ | ∑ k : Fin K, π k = 1} := by
    ext π; simp [cbUnitSimplex]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset (heq ▸ IsClosed.inter
    (isClosed_iInter fun k ↦ isClosed_le continuous_const (continuous_apply k))
    (isClosed_eq (by fun_prop) continuous_const))
    fun π hπ k _ ↦ mem_Icc_of_mem_cbUnitSimplex hπ k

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

private lemma continuous_dot {n : Type*} [Fintype n] (w : n → ℝ) :
    Continuous (fun x : n → ℝ ↦ w ⬝ᵥ x) := by
  change Continuous fun x : n → ℝ ↦ ∑ i : n, w i * x i; fun_prop

private lemma continuous_affine_dot {n : Type*} [Fintype n] (c₀ : ℝ) (w : n → ℝ) :
    Continuous (fun x : n → ℝ ↦ c₀ + w ⬝ᵥ x) := continuous_const.add (continuous_dot w)

section KAdaptabilityCapitalBudgeting

/-- McCormick bilinear envelope equivalence (`main.tex` line 1183): for binary `y ∈ {0, 1}` and
`π ∈ [0, 1]`, `0 ≤ q ∧ q ≤ y ∧ q ≤ π ∧ π + y - 1 ≤ q` holds if and only if `q = π * y`. -/
theorem mccormick_bilinear_iff {y π q : ℝ} (hy : IsBinary y) (hπ : π ∈ Set.Icc (0 : ℝ) 1) :
    (0 ≤ q ∧ q ≤ y ∧ q ≤ π ∧ π + y - 1 ≤ q) ↔ q = π * y := by
  rcases (isBinary_iff y).mp hy with rfl | rfl
  · constructor
    · rintro ⟨hq0, hqy, _, _⟩; simp [le_antisymm hqy hq0]
    · rintro rfl; simp [hπ.1, hπ.2]
  · constructor
    · rintro ⟨_, _, hqπ, hq_low⟩; simp only [mul_one]; linarith
    · rintro rfl; simp only [mul_one]; exact ⟨hπ.1, hπ.2, le_rfl, by linarith⟩

/-- Inner adversarial value `min_{ξ ∈ [-1, 1]^M} max_{k} cbCompletePayoff ... (y k) (y₀ k) ξ`
for a fixed `K`-policy tuple `(x, x₀, y, y₀)` (`main.tex` lines 1151–1155). -/
noncomputable def cbKAdaptInnerVal {n M K : ℕ} (Qmat : Matrix (Fin n) (Fin M) ℝ)
    (pBar : Fin n → ℝ) (fRate γ μ x₀ : ℝ) (x : Fin n → ℝ)
    (y : Fin K → Fin n → ℝ) (y₀ : Fin K → ℝ) : ℝ :=
  sInf ((fun ξ : Fin M → ℝ ↦
      sSup ((fun k : Fin K ↦
        cbCompletePayoff Qmat pBar fRate γ μ x₀ (y₀ k) x (y k) ξ) '' Set.univ)) ''
    cbUnitBox M)

lemma cbKAdaptInnerVal_def {n M K : ℕ} (Qmat : Matrix (Fin n) (Fin M) ℝ)
    (pBar : Fin n → ℝ) (fRate γ μ x₀ : ℝ) (x : Fin n → ℝ)
    (y : Fin K → Fin n → ℝ) (y₀ : Fin K → ℝ) :
    cbKAdaptInnerVal Qmat pBar fRate γ μ x₀ x y y₀ =
      sInf ((fun ξ : Fin M → ℝ ↦
          sSup ((fun k : Fin K ↦
            cbCompletePayoff Qmat pBar fRate γ μ x₀ (y₀ k) x (y k) ξ) '' Set.univ)) ''
        cbUnitBox M) := (rfl)

/-- Dual feasibility for the linearized $K$-adaptability inner problem (`main.tex` lines
1182–1183, 1187–1188). -/
def CBKAdaptDualFeasible {n M K : ℕ} (Qmat : Matrix (Fin n) (Fin M) ℝ) (pBar : Fin n → ℝ)
    (fRate : ℝ) (x : Fin n → ℝ) (y : Fin K → Fin n → ℝ) (y₀ : Fin K → ℝ)
    (lam1 lam2 : Fin M → ℝ) (π : Fin K → ℝ) (q : Fin K → Fin n → ℝ) (q₀ : Fin K → ℝ) : Prop :=
  0 ≤ lam1 ∧ 0 ≤ lam2 ∧ (0 ≤ π ∧ ∑ k : Fin K, π k = 1) ∧
    (∀ k : Fin K, 0 ≤ q k ∧ 0 ≤ q₀ k) ∧
    (∀ (k : Fin K) (i : Fin n), q k i ≤ y k i ∧ q k i ≤ π k ∧ π k + y k i - 1 ≤ q k i) ∧
    (∀ k : Fin K, q₀ k ≤ y₀ k ∧ q₀ k ≤ π k ∧ π k + y₀ k - 1 ≤ q₀ k) ∧
    ∀ m : Fin M, lam1 m - lam2 m =
      (∑ i : Fin n, (Qmat i m / 2) * pBar i * (1 - fRate) * x i) +
        ∑ k : Fin K, ∑ i : Fin n, (Qmat i m / 2) * pBar i * fRate * q k i

lemma cbKAdaptDualFeasible_def {n M K : ℕ} (Qmat : Matrix (Fin n) (Fin M) ℝ) (pBar : Fin n → ℝ)
    (fRate : ℝ) (x : Fin n → ℝ) (y : Fin K → Fin n → ℝ) (y₀ : Fin K → ℝ)
    (lam1 lam2 : Fin M → ℝ) (π : Fin K → ℝ) (q : Fin K → Fin n → ℝ) (q₀ : Fin K → ℝ) :
    CBKAdaptDualFeasible Qmat pBar fRate x y y₀ lam1 lam2 π q q₀ =
      (0 ≤ lam1 ∧ 0 ≤ lam2 ∧ (0 ≤ π ∧ ∑ k : Fin K, π k = 1) ∧
        (∀ k : Fin K, 0 ≤ q k ∧ 0 ≤ q₀ k) ∧
        (∀ (k : Fin K) (i : Fin n), q k i ≤ y k i ∧ q k i ≤ π k ∧ π k + y k i - 1 ≤ q k i) ∧
        (∀ k : Fin K, q₀ k ≤ y₀ k ∧ q₀ k ≤ π k ∧ π k + y₀ k - 1 ≤ q₀ k) ∧
        ∀ m : Fin M, lam1 m - lam2 m =
          (∑ i : Fin n, (Qmat i m / 2) * pBar i * (1 - fRate) * x i) +
            ∑ k : Fin K, ∑ i : Fin n, (Qmat i m / 2) * pBar i * fRate * q k i) := (rfl)

/-- Linearized $K$-adaptability objective function (`main.tex` line 1181). -/
def cbKAdaptObjVal {n M K : ℕ} (pBar : Fin n → ℝ) (fRate γ μ x₀ : ℝ) (x : Fin n → ℝ)
    (lam1 lam2 : Fin M → ℝ) (q : Fin K → Fin n → ℝ) (q₀ : Fin K → ℝ) : ℝ :=
  -(∑ m : Fin M, (lam1 m + lam2 m)) - γ * x₀ +
    (1 - fRate) * (∑ i : Fin n, pBar i * x i) +
    ∑ k : Fin K, ((∑ i : Fin n, fRate * pBar i * q k i) - γ * μ * q₀ k)

lemma cbKAdaptObjVal_def {n M K : ℕ} (pBar : Fin n → ℝ) (fRate γ μ x₀ : ℝ) (x : Fin n → ℝ)
    (lam1 lam2 : Fin M → ℝ) (q : Fin K → Fin n → ℝ) (q₀ : Fin K → ℝ) :
    cbKAdaptObjVal pBar fRate γ μ x₀ x lam1 lam2 q q₀ =
      -(∑ m : Fin M, (lam1 m + lam2 m)) - γ * x₀ +
        (1 - fRate) * (∑ i : Fin n, pBar i * x i) +
        ∑ k : Fin K, ((∑ i : Fin n, fRate * pBar i * q k i) - γ * μ * q₀ k) := (rfl)

/-- Set of dual objective values for fixed `(x, x₀, y, y₀)`. -/
def cbKAdaptDualObjSet {n M K : ℕ} (Qmat : Matrix (Fin n) (Fin M) ℝ) (pBar : Fin n → ℝ)
    (fRate γ μ x₀ : ℝ) (x : Fin n → ℝ) (y : Fin K → Fin n → ℝ) (y₀ : Fin K → ℝ) : Set ℝ :=
  {val | ∃ (lam1 lam2 : Fin M → ℝ) (π : Fin K → ℝ) (q : Fin K → Fin n → ℝ) (q₀ : Fin K → ℝ),
    CBKAdaptDualFeasible Qmat pBar fRate x y y₀ lam1 lam2 π q q₀ ∧
      cbKAdaptObjVal pBar fRate γ μ x₀ x lam1 lam2 q q₀ = val}

/-- Repaired maximization dual optimal value `sSup (cbKAdaptDualObjSet ...)` for fixed
`(x, x₀, y, y₀)`. -/
noncomputable def cbKAdaptDualOptVal {n M K : ℕ} (Qmat : Matrix (Fin n) (Fin M) ℝ)
    (pBar : Fin n → ℝ) (fRate γ μ x₀ : ℝ) (x : Fin n → ℝ)
    (y : Fin K → Fin n → ℝ) (y₀ : Fin K → ℝ) : ℝ :=
  sSup (cbKAdaptDualObjSet Qmat pBar fRate γ μ x₀ x y y₀)

/-- Full feasibility predicate for the repaired maximization $K$-adaptability MILP
(`main.tex` lines 1182–1189). -/
def CBKAdaptFeasible {n M K : ℕ} (Qmat : Matrix (Fin n) (Fin M) ℝ) (pBar c : Fin n → ℝ)
    (fRate B C₁ C₂ : ℝ) (x : Fin n → ℝ) (x₀ : ℝ) (y : Fin K → Fin n → ℝ) (y₀ : Fin K → ℝ)
    (lam1 lam2 : Fin M → ℝ) (π : Fin K → ℝ) (q : Fin K → Fin n → ℝ) (q₀ : Fin K → ℝ) : Prop :=
  IsBinaryVec x ∧ IsBinary x₀ ∧ c ⬝ᵥ x ≤ B + C₁ * x₀ ∧
    (∀ k : Fin K, IsBinaryVec (y k) ∧ IsBinary (y₀ k) ∧
      c ⬝ᵥ y k ≤ B + C₁ * x₀ + C₂ * y₀ k ∧ x ≤ y k) ∧
    CBKAdaptDualFeasible Qmat pBar fRate x y y₀ lam1 lam2 π q q₀

lemma cbKAdaptFeasible_def {n M K : ℕ} (Qmat : Matrix (Fin n) (Fin M) ℝ) (pBar c : Fin n → ℝ)
    (fRate B C₁ C₂ : ℝ) (x : Fin n → ℝ) (x₀ : ℝ) (y : Fin K → Fin n → ℝ) (y₀ : Fin K → ℝ)
    (lam1 lam2 : Fin M → ℝ) (π : Fin K → ℝ) (q : Fin K → Fin n → ℝ) (q₀ : Fin K → ℝ) :
    CBKAdaptFeasible Qmat pBar c fRate B C₁ C₂ x x₀ y y₀ lam1 lam2 π q q₀ =
      (IsBinaryVec x ∧ IsBinary x₀ ∧ c ⬝ᵥ x ≤ B + C₁ * x₀ ∧
        (∀ k : Fin K, IsBinaryVec (y k) ∧ IsBinary (y₀ k) ∧
          c ⬝ᵥ y k ≤ B + C₁ * x₀ + C₂ * y₀ k ∧ x ≤ y k) ∧
        CBKAdaptDualFeasible Qmat pBar fRate x y y₀ lam1 lam2 π q q₀) := (rfl)

/-- Set of objective values of the repaired maximization $K$-adaptability MILP. -/
def cbKAdaptObjSet {n M K : ℕ} (Qmat : Matrix (Fin n) (Fin M) ℝ) (pBar c : Fin n → ℝ)
    (fRate γ μ B C₁ C₂ : ℝ) : Set ℝ :=
  {val | ∃ (x : Fin n → ℝ) (x₀ : ℝ) (y : Fin K → Fin n → ℝ) (y₀ : Fin K → ℝ)
    (lam1 lam2 : Fin M → ℝ) (π : Fin K → ℝ) (q : Fin K → Fin n → ℝ) (q₀ : Fin K → ℝ),
    CBKAdaptFeasible Qmat pBar c fRate B C₁ C₂ x x₀ y y₀ lam1 lam2 π q q₀ ∧
      cbKAdaptObjVal pBar fRate γ μ x₀ x lam1 lam2 q q₀ = val}

/-- Optimal value `sSup (cbKAdaptObjSet ...)` of the repaired maximization $K$-adaptability MILP. -/
noncomputable def cbKAdaptOptVal {n M K : ℕ} (Qmat : Matrix (Fin n) (Fin M) ℝ)
    (pBar c : Fin n → ℝ) (fRate γ μ B C₁ C₂ : ℝ) : ℝ :=
  sSup (cbKAdaptObjSet (K := K) Qmat pBar c fRate γ μ B C₁ C₂)

lemma cbKAdaptOptVal_def {n M K : ℕ} (Qmat : Matrix (Fin n) (Fin M) ℝ)
    (pBar c : Fin n → ℝ) (fRate γ μ B C₁ C₂ : ℝ) :
    cbKAdaptOptVal (K := K) Qmat pBar c fRate γ μ B C₁ C₂ =
      sSup (cbKAdaptObjSet (K := K) Qmat pBar c fRate γ μ B C₁ C₂) := (rfl)

private lemma cbKAdaptDualFeasible_bilinear_eq {n M K : ℕ}
    {Qmat : Matrix (Fin n) (Fin M) ℝ} {pBar : Fin n → ℝ} {fRate : ℝ} {x : Fin n → ℝ}
    {y : Fin K → Fin n → ℝ} {y₀ : Fin K → ℝ}
    (hy : ∀ k, IsBinaryVec (y k)) (hy₀ : ∀ k, IsBinary (y₀ k))
    {lam1 lam2 : Fin M → ℝ} {π : Fin K → ℝ} {q : Fin K → Fin n → ℝ} {q₀ : Fin K → ℝ}
    (hf : CBKAdaptDualFeasible Qmat pBar fRate x y y₀ lam1 lam2 π q q₀) :
    (∀ k i, q k i = π k * y k i) ∧ (∀ k, q₀ k = π k * y₀ k) := by
  rcases hf with ⟨_, _, hπ, hq_nn, hmc, hmc₀, _⟩
  exact ⟨fun k i ↦ (mccormick_bilinear_iff (hy k i) (mem_Icc_of_mem_cbUnitSimplex hπ k)).mp
      ⟨(hq_nn k).1 i, (hmc k i).1, (hmc k i).2.1, (hmc k i).2.2⟩,
    fun k ↦ (mccormick_bilinear_iff (hy₀ k) (mem_Icc_of_mem_cbUnitSimplex hπ k)).mp
      ⟨(hq_nn k).2, (hmc₀ k).1, (hmc₀ k).2.1, (hmc₀ k).2.2⟩⟩

private lemma cbKAdaptObjVal_le_bound {n M K : ℕ} {Qmat : Matrix (Fin n) (Fin M) ℝ}
    {pBar : Fin n → ℝ} {fRate γ μ x₀ : ℝ} {x : Fin n → ℝ}
    {y : Fin K → Fin n → ℝ} {y₀ : Fin K → ℝ}
    (hy : ∀ k, IsBinaryVec (y k)) (hy₀ : ∀ k, IsBinary (y₀ k))
    {l1 l2 : Fin M → ℝ} {π' : Fin K → ℝ} {q' : Fin K → Fin n → ℝ} {q0' : Fin K → ℝ}
    (hf' : CBKAdaptDualFeasible Qmat pBar fRate x y y₀ l1 l2 π' q' q0') :
    cbKAdaptObjVal pBar fRate γ μ x₀ x l1 l2 q' q0' ≤
      |γ * x₀| + |1 - fRate| * ∑ i, |pBar i * x i| +
        ∑ _ : Fin K, ((∑ i, |fRate * pBar i|) + |γ * μ|) := by
  obtain ⟨hq_eq, hq0_eq⟩ := cbKAdaptDualFeasible_bilinear_eq hy hy₀ hf'
  have hπ' := hf'.2.2.1
  have hlam_nn : 0 ≤ ∑ m, (l1 m + l2 m) :=
    Finset.sum_nonneg fun m _ ↦ add_nonneg (hf'.1 m) (hf'.2.1 m)
  have hprod_le : ∀ {a b : ℝ}, a ∈ Set.Icc (0 : ℝ) 1 → IsBinary b → |a * b| ≤ 1 := fun ha hb ↦ by
    rw [abs_mul, abs_of_nonneg ha.1, abs_of_nonneg hb.nonneg]
    nlinarith [ha.1, ha.2, hb.nonneg, hb.le_one]
  have hk_sum : ∑ k : Fin K, ((∑ i : Fin n, fRate * pBar i * q' k i) - γ * μ * q0' k) ≤
      ∑ _ : Fin K, ((∑ i, |fRate * pBar i|) + |γ * μ|) := by
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hπk := mem_Icc_of_mem_cbUnitSimplex hπ' k
    have hq_le : ∑ i : Fin n, fRate * pBar i * q' k i ≤ ∑ i, |fRate * pBar i| :=
      Finset.sum_le_sum fun i _ ↦ (hq_eq k i) ▸ (le_abs_self _).trans
        ((abs_mul _ _).trans_le (mul_le_of_le_one_right (abs_nonneg _) (hprod_le hπk (hy k i))))
    have hq0_le : -(γ * μ * q0' k) ≤ |γ * μ| := (hq0_eq k) ▸ (le_abs_self _).trans
      (by rw [abs_neg, abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hprod_le hπk (hy₀ k)))
    linarith
  have hx_sum : (1 - fRate) * (∑ i : Fin n, pBar i * x i) ≤ |1 - fRate| * ∑ i, |pBar i * x i| :=
    (le_abs_self _).trans ((abs_mul _ _).trans_le
      (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)))
  have hgx : -γ * x₀ ≤ |γ * x₀| :=
    (show -γ * x₀ = -(γ * x₀) by ring) ▸ (le_abs_self _).trans_eq (abs_neg _)
  dsimp [cbKAdaptObjVal]; linarith

private lemma cbKAdaptDualObjSet_bddAbove {n M K : ℕ} (Qmat : Matrix (Fin n) (Fin M) ℝ)
    (pBar : Fin n → ℝ) (fRate γ μ x₀ : ℝ) (x : Fin n → ℝ)
    {y : Fin K → Fin n → ℝ} {y₀ : Fin K → ℝ}
    (hy : ∀ k, IsBinaryVec (y k)) (hy₀ : ∀ k, IsBinary (y₀ k)) :
    BddAbove (cbKAdaptDualObjSet Qmat pBar fRate γ μ x₀ x y y₀) :=
  ⟨|γ * x₀| + |1 - fRate| * ∑ i, |pBar i * x i| +
    ∑ _ : Fin K, ((∑ i, |fRate * pBar i|) + |γ * μ|),
    by rintro _ ⟨_, _, _, _, _, hf', rfl⟩; exact cbKAdaptObjVal_le_bound hy hy₀ hf'⟩

/-- Every objective value set `cbKAdaptObjSet` of the repaired maximization $K$-adaptability MILP
is bounded above (`lam1, lam2 ≥ 0` and binary `(x, x₀, y, y₀)`). -/
theorem bddAbove_cbKAdaptObjSet {n M K : ℕ} (Qmat : Matrix (Fin n) (Fin M) ℝ)
    (pBar c : Fin n → ℝ) (fRate γ μ B C₁ C₂ : ℝ) :
    BddAbove (cbKAdaptObjSet (K := K) Qmat pBar c fRate γ μ B C₁ C₂) := by
  refine ⟨|γ| + |1 - fRate| * (∑ i : Fin n, |pBar i|) +
    ∑ _ : Fin K, ((∑ i : Fin n, |fRate * pBar i|) + |γ * μ|), ?_⟩
  rintro _ ⟨x, x₀, y, y₀, lam1, lam2, π, q, q₀, ⟨hx, hx₀, _, hy_pol, hdual⟩, rfl⟩
  have hdual_bdd := cbKAdaptObjVal_le_bound (γ := γ) (μ := μ) (x₀ := x₀)
    (fun k ↦ (hy_pol k).1) (fun k ↦ (hy_pol k).2.1) hdual
  have hx0_le : |γ * x₀| ≤ |γ| := by
    rw [abs_mul, abs_of_nonneg hx₀.nonneg]
    exact mul_le_of_le_one_right (abs_nonneg _) hx₀.le_one
  have hx_le : ∑ i : Fin n, |pBar i * x i| ≤ ∑ i : Fin n, |pBar i| :=
    Finset.sum_le_sum fun i _ ↦ by
      rw [abs_mul, abs_of_nonneg (hx i).nonneg]
      exact mul_le_of_le_one_right (abs_nonneg _) (hx i).le_one
  have hmul_le : |1 - fRate| * (∑ i : Fin n, |pBar i * x i|) ≤
      |1 - fRate| * ∑ i : Fin n, |pBar i| :=
    mul_le_mul_of_nonneg_left hx_le (abs_nonneg _)
  linarith

private lemma cbKAdapt_L_eq_affine {n M K : ℕ} (Qmat : Matrix (Fin n) (Fin M) ℝ)
    (pBar : Fin n → ℝ) (fRate γ μ x₀ : ℝ) (x : Fin n → ℝ)
    (y : Fin K → Fin n → ℝ) (y₀ : Fin K → ℝ) (π : Fin K → ℝ) (ξ : Fin M → ℝ) :
    (∑ k : Fin K, π k * cbCompletePayoff Qmat pBar fRate γ μ x₀ (y₀ k) x (y k) ξ) =
      (∑ k : Fin K, π k * (-γ * x₀ - γ * μ * y₀ k +
        ∑ i : Fin n, pBar i * ((1 - fRate) * x i + fRate * y k i))) +
      (fun m : Fin M ↦ ∑ k : Fin K, π k * cbExposureVec Qmat pBar fRate x (y k) m) ⬝ᵥ ξ := by
  simp only [cbCompletePayoff_def, dotProduct, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma cbKAdapt_base_eq {n K : ℕ} (pBar : Fin n → ℝ) (fRate γ μ x₀ : ℝ) (x : Fin n → ℝ)
    (y : Fin K → Fin n → ℝ) (y₀ : Fin K → ℝ) {π : Fin K → ℝ} (hπ : ∑ k : Fin K, π k = 1) :
    (∑ k : Fin K, π k * (-γ * x₀ - γ * μ * y₀ k +
      ∑ i : Fin n, pBar i * ((1 - fRate) * x i + fRate * y k i))) =
    -γ * x₀ + (1 - fRate) * (∑ i : Fin n, pBar i * x i) +
      ∑ k : Fin K, ((∑ i : Fin n, fRate * pBar i * (π k * y k i)) - γ * μ * (π k * y₀ k)) := by
  have h1 : (∑ k : Fin K, π k * (-γ * x₀)) = -γ * x₀ := by rw [← Finset.sum_mul, hπ, one_mul]
  have h2 : (∑ k : Fin K, ∑ i : Fin n, π k * (pBar i * ((1 - fRate) * x i))) =
      (1 - fRate) * ∑ i : Fin n, pBar i * x i := by
    rw [Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.sum_mul, hπ]; ring
  have hexp : ∀ k : Fin K, π k * (-γ * x₀ - γ * μ * y₀ k +
      ∑ i : Fin n, pBar i * ((1 - fRate) * x i + fRate * y k i)) =
      (π k * (-γ * x₀) + ∑ i : Fin n, π k * (pBar i * ((1 - fRate) * x i))) +
      ((∑ i : Fin n, fRate * pBar i * (π k * y k i)) - γ * μ * (π k * y₀ k)) := fun k ↦ by
    simp only [mul_add, mul_sub, Finset.mul_sum, Finset.sum_add_distrib]
    have h4 : ∑ i : Fin n, π k * (pBar i * (fRate * y k i)) =
        ∑ i : Fin n, fRate * pBar i * (π k * y k i) := Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [h4]; ring
  simp only [hexp, Finset.sum_add_distrib]; rw [h1, h2]

private lemma cbKAdapt_beta_eq {n M K : ℕ} (Qmat : Matrix (Fin n) (Fin M) ℝ) (pBar : Fin n → ℝ)
    (fRate : ℝ) (x : Fin n → ℝ) (y : Fin K → Fin n → ℝ) {π : Fin K → ℝ}
    (hπ : ∑ k : Fin K, π k = 1) (m : Fin M) :
    (∑ k : Fin K, π k * cbExposureVec Qmat pBar fRate x (y k) m) =
      (∑ i : Fin n, (Qmat i m / 2) * pBar i * (1 - fRate) * x i) +
        ∑ k : Fin K, ∑ i : Fin n, (Qmat i m / 2) * pBar i * fRate * (π k * y k i) := by
  have hexp : ∀ k : Fin K, π k * cbExposureVec Qmat pBar fRate x (y k) m =
      (∑ i : Fin n, π k * ((Qmat i m / 2) * pBar i * ((1 - fRate) * x i))) +
      ∑ i : Fin n, π k * ((Qmat i m / 2) * pBar i * (fRate * y k i)) := fun k ↦ by
    simp only [cbExposureVec_apply, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
  simp only [hexp, Finset.sum_add_distrib]; congr 1
  · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.sum_mul, hπ]; ring
  · exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

/-- Exact inner minimax duality for the $K$-adaptability subproblem (`main.tex` lines 1151–1183):
when `1 ≤ K` and `(y k, y₀ k)` are binary, `cbKAdaptInnerVal` equals `cbKAdaptDualOptVal`. -/
theorem cbKAdaptInnerVal_eq_cbKAdaptDualOptVal {n M K : ℕ} (hK : 1 ≤ K)
    (Qmat : Matrix (Fin n) (Fin M) ℝ) (pBar : Fin n → ℝ) (fRate γ μ x₀ : ℝ) (x : Fin n → ℝ)
    {y : Fin K → Fin n → ℝ} {y₀ : Fin K → ℝ}
    (hy : ∀ k, IsBinaryVec (y k)) (hy₀ : ∀ k, IsBinary (y₀ k)) :
    cbKAdaptInnerVal Qmat pBar fRate γ μ x₀ x y y₀ =
      cbKAdaptDualOptVal Qmat pBar fRate γ μ x₀ x y y₀ := by
  have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  let Simp := cbUnitSimplex K
  have hSimp_ne : Simp.Nonempty := ⟨Pi.single ⟨0, hK⟩ 1, single_mem_cbUnitSimplex ⟨0, hK⟩⟩
  let L : (Fin M → ℝ) → (Fin K → ℝ) → ℝ := fun ξ π ↦
    ∑ k : Fin K, π k * cbCompletePayoff Qmat pBar fRate γ μ x₀ (y₀ k) x (y k) ξ
  have hcont_ξ : ∀ π ∈ Simp, ContinuousOn (fun ξ ↦ L ξ π) (cbUnitBox M) := fun π _ ↦
    (funext (cbKAdapt_L_eq_affine Qmat pBar fRate γ μ x₀ x y y₀ π) : (fun ξ ↦ L ξ π) = _) ▸
      (continuous_affine_dot _ _).continuousOn
  have hconv_ξ : ∀ π ∈ Simp, ConvexOn ℝ (cbUnitBox M) (fun ξ ↦ L ξ π) := fun π _ ↦
    (funext (cbKAdapt_L_eq_affine Qmat pBar fRate γ μ x₀ x y y₀ π) : (fun ξ ↦ L ξ π) = _) ▸
      convexOn_affine_dot (cbUnitBox_convex M) _ _
  have hcont_π : ∀ ξ ∈ cbUnitBox M, ContinuousOn (fun π ↦ L ξ π) Simp := fun ξ _ ↦
    (show Continuous fun π : Fin K → ℝ ↦
      ∑ k : Fin K, π k * cbCompletePayoff Qmat pBar fRate γ μ x₀ (y₀ k) x (y k) ξ by
      fun_prop).continuousOn
  have hconc_π : ∀ ξ ∈ cbUnitBox M, ConcaveOn ℝ Simp (fun π ↦ L ξ π) := fun ξ _ ↦
    ⟨convex_cbUnitSimplex K, fun π₁ _ π₂ _ a b _ _ _ ↦ le_of_eq <| by
      dsimp [L, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      simp only [Finset.mul_sum]; rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring⟩
  have hinner_eq : cbKAdaptInnerVal Qmat pBar fRate γ μ x₀ x y y₀ =
      GameTheory.minimaxValue (cbUnitBox M) Simp L := by
    rw [cbKAdaptInnerVal, GameTheory.minimaxValue_def]
    congr 1; refine Set.image_congr fun ξ hξ ↦ ?_
    let g : Fin K → ℝ := fun k ↦ cbCompletePayoff Qmat pBar fRate γ μ x₀ (y₀ k) x (y k) ξ
    refine le_antisymm (csSup_le ((Set.univ_nonempty (α := Fin K)).image _) ?_)
      (csSup_le (hSimp_ne.image _) ?_)
    · rintro _ ⟨k, _, rfl⟩
      have hv : L ξ (Pi.single k 1) = g k := by simp [L, g, Pi.single_apply]
      have hle := le_csSup ((isCompact_cbUnitSimplex K).image_of_continuousOn
        (hcont_π ξ hξ)).bddAbove ⟨Pi.single k 1, single_mem_cbUnitSimplex k, rfl⟩
      dsimp only [g] at hv hle ⊢; linarith
    · rintro _ ⟨π, hπ, rfl⟩
      calc L ξ π ≤ ∑ k : Fin K, π k * sSup (g '' Set.univ) := Finset.sum_le_sum fun k _ ↦
            mul_le_mul_of_nonneg_left (le_csSup (Set.toFinite _).bddAbove ⟨k, Set.mem_univ k, rfl⟩)
              (hπ.1 k)
        _ = sSup (g '' Set.univ) := by rw [← Finset.sum_mul, hπ.2, one_mul]
  have hbdd_below : ∀ π ∈ Simp, BddBelow ((fun ξ ↦ L ξ π) '' cbUnitBox M) :=
    fun π hπ ↦ ((cbUnitBox_isCompact M).image_of_continuousOn (hcont_ξ π hπ)).bddBelow
  rw [hinner_eq, ← maximinValue_eq_minimaxValue_of_convexOn_concaveOn (cbUnitBox_nonempty M)
    hSimp_ne (isCompact_cbUnitSimplex K) hbdd_below hcont_ξ hconv_ξ hcont_π hconc_π,
    GameTheory.maximinValue_def, cbKAdaptDualOptVal]
  have hslice_eq : ∀ π ∈ Simp, sInf ((fun ξ ↦ L ξ π) '' cbUnitBox M) =
      (-γ * x₀ + (1 - fRate) * (∑ i : Fin n, pBar i * x i) +
        ∑ k : Fin K, ((∑ i : Fin n, fRate * pBar i * (π k * y k i)) - γ * μ * (π k * y₀ k))) -
      ∑ m : Fin M, |(∑ i : Fin n, (Qmat i m / 2) * pBar i * (1 - fRate) * x i) +
        ∑ k : Fin K, ∑ i : Fin n, (Qmat i m / 2) * pBar i * fRate * (π k * y k i)| := fun π hπ ↦ by
    let base : ℝ := ∑ k : Fin K, π k * (-γ * x₀ - γ * μ * y₀ k +
      ∑ i : Fin n, pBar i * ((1 - fRate) * x i + fRate * y k i))
    let β : Fin M → ℝ := fun m ↦ ∑ k : Fin K, π k * cbExposureVec Qmat pBar fRate x (y k) m
    have himg : ((fun ξ ↦ L ξ π) '' cbUnitBox M) = ((fun ξ ↦ base + β ⬝ᵥ ξ) '' cbUnitBox M) :=
      Set.image_congr fun ξ _ ↦ cbKAdapt_L_eq_affine Qmat pBar fRate γ μ x₀ x y y₀ π ξ
    rw [himg, sInf_const_add_image (cbUnitBox_nonempty M)
      ((cbUnitBox_isCompact M).image (continuous_dot β)).bddBelow base,
      sInf_box_dotProduct_eq_neg_sum_abs β]
    dsimp only [base, β]
    rw [cbKAdapt_base_eq pBar fRate γ μ x₀ x y y₀ hπ.2]
    simp only [cbKAdapt_beta_eq Qmat pBar fRate x y hπ.2]; ring
  have hmk_dual : ∀ π ∈ Simp, ∃ (l1 l2 : Fin M → ℝ) (qv : Fin K → Fin n → ℝ) (q0v : Fin K → ℝ),
      CBKAdaptDualFeasible Qmat pBar fRate x y y₀ l1 l2 π qv q0v ∧
      cbKAdaptObjVal pBar fRate γ μ x₀ x l1 l2 qv q0v = sInf ((fun ξ ↦ L ξ π) '' cbUnitBox M) := by
    intro π hπ
    let qv : Fin K → Fin n → ℝ := fun k i ↦ π k * y k i
    let q0v : Fin K → ℝ := fun k ↦ π k * y₀ k
    let β : Fin M → ℝ := fun m ↦
      (∑ i : Fin n, (Qmat i m / 2) * pBar i * (1 - fRate) * x i) +
        ∑ k : Fin K, ∑ i : Fin n, (Qmat i m / 2) * pBar i * fRate * qv k i
    obtain ⟨hfeas_abs, hsum_abs⟩ := cbBoxDualFeasible_abs β
    obtain ⟨h1, h2, heq⟩ := cbBoxDualFeasible_iff.mp hfeas_abs
    refine ⟨_, _, qv, q0v, ⟨h1, h2, hπ,
      fun k ↦ ⟨fun i ↦ mul_nonneg (hπ.1 k) (hy k i).nonneg, mul_nonneg (hπ.1 k) (hy₀ k).nonneg⟩,
      fun k i ↦ ((mccormick_bilinear_iff (hy k i) (mem_Icc_of_mem_cbUnitSimplex hπ k)).mpr rfl).2,
      fun k ↦ ((mccormick_bilinear_iff (hy₀ k) (mem_Icc_of_mem_cbUnitSimplex hπ k)).mpr rfl).2,
      heq⟩, ?_⟩
    rw [hslice_eq π hπ]; dsimp [cbKAdaptObjVal]; rw [hsum_abs]; ring
  obtain ⟨l1₀, l2₀, qv₀, q0v₀, hf₀, _⟩ :=
    hmk_dual (Pi.single ⟨0, hK⟩ 1) (single_mem_cbUnitSimplex ⟨0, hK⟩)
  refine le_antisymm (csSup_le (hSimp_ne.image _) ?_)
    (csSup_le ⟨_, l1₀, l2₀, _, qv₀, q0v₀, hf₀, rfl⟩ ?_)
  · rintro _ ⟨π, hπ, rfl⟩
    obtain ⟨l1, l2, qv, q0v, hf, hobj⟩ := hmk_dual π hπ
    dsimp only; rw [← hobj]
    exact le_csSup (cbKAdaptDualObjSet_bddAbove Qmat pBar fRate γ μ x₀ x hy hy₀)
      ⟨l1, l2, π, qv, q0v, hf, rfl⟩
  · rintro _ ⟨l1, l2, π, q, q0, hf, rfl⟩
    obtain ⟨hq_eq, hq0_eq⟩ := cbKAdaptDualFeasible_bilinear_eq hy hy₀ hf
    have hπ := hf.2.2.1
    have hle_slice : cbKAdaptObjVal pBar fRate γ μ x₀ x l1 l2 q q0 ≤
        sInf ((fun ξ ↦ L ξ π) '' cbUnitBox M) := by
      rw [hslice_eq π hπ]
      have hsum_le : ∑ m : Fin M, |(∑ i : Fin n, (Qmat i m / 2) * pBar i * (1 - fRate) * x i) +
          ∑ k : Fin K, ∑ i : Fin n, (Qmat i m / 2) * pBar i * fRate * (π k * y k i)| ≤
          ∑ m : Fin M, (l1 m + l2 m) := Finset.sum_le_sum fun m _ ↦ by
        have h1m : 0 ≤ l1 m := hf.1 m; have h2m : 0 ≤ l2 m := hf.2.1 m
        have heqm : l1 m - l2 m = (∑ i : Fin n, (Qmat i m / 2) * pBar i * (1 - fRate) * x i) +
            ∑ k : Fin K, ∑ i : Fin n, (Qmat i m / 2) * pBar i * fRate * (π k * y k i) := by
          simpa only [hq_eq] using hf.2.2.2.2.2.2 m
        rw [← heqm, abs_le]; exact ⟨by linarith, by linarith⟩
      dsimp [cbKAdaptObjVal]; simp only [hq_eq, hq0_eq]; linarith
    have hbdd_sup : BddAbove ((fun π' ↦ sInf ((fun ξ ↦ L ξ π') '' cbUnitBox M)) '' Simp) := by
      obtain ⟨ξ₀, hξ₀⟩ := cbUnitBox_nonempty M
      obtain ⟨B, hB⟩ :=
        ((isCompact_cbUnitSimplex K).image_of_continuousOn (hcont_π ξ₀ hξ₀)).bddAbove
      exact ⟨B, by rintro _ ⟨π', hπ', rfl⟩; exact
        (csInf_le (hbdd_below π' hπ') ⟨ξ₀, hξ₀, rfl⟩).trans (hB ⟨π', hπ', rfl⟩)⟩
    exact hle_slice.trans (le_csSup hbdd_sup ⟨π, hπ, rfl⟩)

/-- **Primal lower bound (`main.tex` line 782)**: when `1 ≤ K` and `0 ≤ B`, the repaired
maximization $K$-adaptability MILP optimal value `cbKAdaptOptVal` is bounded above by the true
complete capital budgeting optimal value `cbCompleteOptVal`. -/
theorem cbKAdaptOptVal_le_cbCompleteOptVal {n M K : ℕ} (hK : 1 ≤ K)
    (Qmat : Matrix (Fin n) (Fin M) ℝ) (pBar c : Fin n → ℝ) (fRate γ μ B C₁ C₂ : ℝ)
    (hB : 0 ≤ B) :
    cbKAdaptOptVal (K := K) Qmat pBar c fRate γ μ B C₁ C₂ ≤
      cbCompleteOptVal Qmat pBar fRate γ μ (cbCompleteFirstStageSet c B C₁)
        (cbCompleteRecourseSet c B C₁ C₂) := by
  have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  have hfin_rec : ∀ (x : Fin n → ℝ) (x₀ : ℝ),
      (cbCompleteRecourseSet c B C₁ C₂ ∩ cbCompleteLinkingSet n x x₀).Finite := fun x x₀ ↦
    ((finite_setOf_isBinaryVec (Fin (n + 2))).subset
      (fun v hv ↦ (mem_cbCompleteRecourseSet_iff.mp hv).1)).subset Set.inter_subset_left
  have hne_ka : (cbKAdaptObjSet (K := K) Qmat pBar c fRate γ μ B C₁ C₂).Nonempty := by
    let π₀ : Fin K → ℝ := Pi.single ⟨0, hK⟩ 1
    have hπ₀ : π₀ ∈ cbUnitSimplex K := single_mem_cbUnitSimplex ⟨0, hK⟩
    refine ⟨_, 0, 0, fun _ ↦ 0, fun _ ↦ 0, 0, 0, π₀, fun _ _ ↦ 0, fun _ ↦ 0,
      ⟨isBinaryVec_zero, isBinary_zero, by simp [hB],
        fun _ ↦ ⟨isBinaryVec_zero, isBinary_zero, by simp [hB], le_rfl⟩,
        le_rfl, le_rfl, hπ₀, fun _ ↦ ⟨le_rfl, le_rfl⟩,
        fun k _ ↦ ⟨le_rfl, (mem_Icc_of_mem_cbUnitSimplex hπ₀ k).1, by
          change π₀ k + 0 - 1 ≤ 0; linarith [(mem_Icc_of_mem_cbUnitSimplex hπ₀ k).2]⟩,
        fun k ↦ ⟨le_rfl, (mem_Icc_of_mem_cbUnitSimplex hπ₀ k).1, by
          change π₀ k + 0 - 1 ≤ 0; linarith [(mem_Icc_of_mem_cbUnitSimplex hπ₀ k).2]⟩,
        fun _ ↦ by simp⟩, rfl⟩
  have hbdd_opt : BddAbove ((fun p : (Fin n → ℝ) × ℝ ↦
      cbCompleteWorstCaseVal Qmat pBar fRate γ μ p.2 p.1
        (cbCompleteRecourseSet c B C₁ C₂ ∩ cbCompleteLinkingSet n p.1 p.2)) ''
      {p ∈ cbCompleteFirstStageSet c B C₁ |
        (cbCompleteRecourseSet c B C₁ C₂ ∩ cbCompleteLinkingSet n p.1 p.2).Nonempty}) :=
    (((cbComplete_firstStage_finite c B C₁).subset
      (fun p (hp : p ∈ {p ∈ cbCompleteFirstStageSet c B C₁ |
        (cbCompleteRecourseSet c B C₁ C₂ ∩ cbCompleteLinkingSet n p.1 p.2).Nonempty}) ↦
        hp.1)).image _).bddAbove
  rw [cbKAdaptOptVal]; refine csSup_le hne_ka ?_
  rintro _ ⟨x, x₀, y, y₀, lam1, lam2, π, q, q₀, ⟨hx, hx₀, hbud, hy_pol, hdual⟩, rfl⟩
  have hdual_le : cbKAdaptObjVal pBar fRate γ μ x₀ x lam1 lam2 q q₀ ≤
      cbKAdaptInnerVal Qmat pBar fRate γ μ x₀ x y y₀ := by
    rw [cbKAdaptInnerVal_eq_cbKAdaptDualOptVal hK Qmat pBar fRate γ μ x₀ x
      (fun k ↦ (hy_pol k).1) (fun k ↦ (hy_pol k).2.1), cbKAdaptDualOptVal]
    exact le_csSup (cbKAdaptDualObjSet_bddAbove Qmat pBar fRate γ μ x₀ x
      (fun k ↦ (hy_pol k).1) (fun k ↦ (hy_pol k).2.1)) ⟨lam1, lam2, π, q, q₀, hdual, rfl⟩
  have hinner_le_wc : cbKAdaptInnerVal Qmat pBar fRate γ μ x₀ x y y₀ ≤
      cbCompleteWorstCaseVal Qmat pBar fRate γ μ x₀ x
        (cbCompleteRecourseSet c B C₁ C₂ ∩ cbCompleteLinkingSet n x x₀) := by
    rw [cbKAdaptInnerVal, cbCompleteWorstCaseVal_def]
    have hbdd_ka : BddBelow ((fun ξ : Fin M → ℝ ↦ sSup ((fun k : Fin K ↦
        cbCompletePayoff Qmat pBar fRate γ μ x₀ (y₀ k) x (y k) ξ) '' Set.univ)) ''
        cbUnitBox M) := by
      let k₀ : Fin K := ⟨0, hK⟩
      obtain ⟨B₀, hB₀⟩ := ((cbUnitBox_isCompact M).image (continuous_affine_dot
        (-γ * x₀ - γ * μ * y₀ k₀ + ∑ i, pBar i * ((1 - fRate) * x i + fRate * y k₀ i))
        (cbExposureVec Qmat pBar fRate x (y k₀)))).bddBelow
      refine ⟨B₀, ?_⟩
      rintro _ ⟨ξ, hξ, rfl⟩
      have h1 : B₀ ≤ -γ * x₀ - γ * μ * y₀ k₀ +
          (∑ i, pBar i * ((1 - fRate) * x i + fRate * y k₀ i)) +
          cbExposureVec Qmat pBar fRate x (y k₀) ⬝ᵥ ξ := hB₀ ⟨ξ, hξ, rfl⟩
      have h2 : cbCompletePayoff Qmat pBar fRate γ μ x₀ (y₀ k₀) x (y k₀) ξ ≤
          sSup ((fun k : Fin K ↦
            cbCompletePayoff Qmat pBar fRate γ μ x₀ (y₀ k) x (y k) ξ) '' Set.univ) :=
        le_csSup (Set.toFinite _).bddAbove ⟨k₀, Set.mem_univ k₀, rfl⟩
      rw [cbCompletePayoff_def] at h2; linarith
    refine le_csInf ((cbUnitBox_nonempty M).image _) ?_
    rintro _ ⟨ξ, hξ, rfl⟩
    refine (csInf_le hbdd_ka ⟨ξ, hξ, rfl⟩).trans ?_
    dsimp only; refine csSup_le ((Set.univ_nonempty (α := Fin K)).image _) ?_
    rintro _ ⟨k, _, rfl⟩
    let vk : Fin (n + 2) → ℝ := cbPackRecourse (y k) (y₀ k) x₀
    have hvk_mem : vk ∈ cbCompleteRecourseSet c B C₁ C₂ ∩ cbCompleteLinkingSet n x x₀ := by
      refine ⟨mem_cbCompleteRecourseSet_iff.mpr
        ⟨isBinaryVec_cbPackRecourse_iff.mpr ⟨(hy_pol k).1, (hy_pol k).2.1, hx₀⟩, ?_⟩,
        mem_cbCompleteLinkingSet_iff.mpr ⟨by simp [vk], by simp [vk, (hy_pol k).2.2.2]⟩⟩
      simpa [vk] using (hy_pol k).2.2.1
    have hpay_eq : cbCompletePayoff Qmat pBar fRate γ μ x₀ (y₀ k) x (y k) ξ =
        cbCompletePayoff Qmat pBar fRate γ μ x₀ (cbProjY0 vk) x (cbProjY vk) ξ := by simp [vk]
    dsimp only; rw [hpay_eq, cbCompleteRecourseVal_def]
    exact le_csSup ((hfin_rec x x₀).image _).bddAbove ⟨vk, hvk_mem, rfl⟩
  rw [cbCompleteOptVal_def]
  have hp_mem : (x, x₀) ∈ cbCompleteFirstStageSet c B C₁ :=
    mem_cbCompleteFirstStageSet_iff.mpr ⟨hx, hx₀, hbud⟩
  exact (hdual_le.trans hinner_le_wc).trans (le_csSup hbdd_opt ⟨(x, x₀), ⟨hp_mem,
    cbComplete_firstStage_feasible (p := (x, x₀)) (c := c) (B := B) (C₁ := C₁) (C₂ := C₂) hp_mem⟩,
    rfl⟩)

/-- **Errata 4a disproof (`main.tex` lines 1170 & 1181)**: whenever `1 ≤ M` and the
$K$-adaptability MILP is feasible, the literal minimization objective in `main.tex` lines 1170
and 1181 is unbounded below (`¬ BddBelow`), because shifting `lam1 ↦ lam1 + const t` and
`lam2 ↦ lam2 + const t` for `0 ≤ t` preserves all constraints while driving the printed objective
to `-∞`. -/
theorem errata4a_cbKAdapt_printed_min_not_bddBelow {n M K : ℕ} (hM : 1 ≤ M)
    (Qmat : Matrix (Fin n) (Fin M) ℝ) (pBar c : Fin n → ℝ) (fRate γ μ B C₁ C₂ : ℝ)
    (hfeas : ∃ (x : Fin n → ℝ) (x₀ : ℝ) (y : Fin K → Fin n → ℝ) (y₀ : Fin K → ℝ)
      (lam1 lam2 : Fin M → ℝ) (π : Fin K → ℝ) (q : Fin K → Fin n → ℝ) (q₀ : Fin K → ℝ),
      CBKAdaptFeasible Qmat pBar c fRate B C₁ C₂ x x₀ y y₀ lam1 lam2 π q q₀) :
    ¬ BddBelow (cbKAdaptObjSet (K := K) Qmat pBar c fRate γ μ B C₁ C₂) := by
  rintro ⟨L, hL⟩
  rcases hfeas with ⟨x, x₀, y, y₀, lam1, lam2, π, q, q₀,
    ⟨hx, hx₀, hbud, hy_pol, h1, h2, hπ, hq_nn, hmc, hmc₀, hlam_eq⟩⟩
  let baseObj : ℝ := cbKAdaptObjVal pBar fRate γ μ x₀ x lam1 lam2 q q₀
  let t : ℝ := max 0 ((baseObj - L + 1) / (2 * (M : ℝ)))
  have ht0 : 0 ≤ t := le_max_left _ _
  have hfeas' : CBKAdaptFeasible Qmat pBar c fRate B C₁ C₂ x x₀ y y₀
      (fun m ↦ lam1 m + t) (fun m ↦ lam2 m + t) π q q₀ :=
    ⟨hx, hx₀, hbud, hy_pol, fun m ↦ add_nonneg (h1 m) ht0, fun m ↦ add_nonneg (h2 m) ht0,
      hπ, hq_nn, hmc, hmc₀, fun m ↦ by linarith [hlam_eq m]⟩
  have hmem : cbKAdaptObjVal pBar fRate γ μ x₀ x (fun m ↦ lam1 m + t) (fun m ↦ lam2 m + t) q q₀ ∈
      cbKAdaptObjSet Qmat pBar c fRate γ μ B C₁ C₂ :=
    ⟨x, x₀, y, y₀, _, _, π, q, q₀, hfeas', rfl⟩
  have hobj_shift : cbKAdaptObjVal pBar fRate γ μ x₀ x (fun m ↦ lam1 m + t) (fun m ↦ lam2 m + t)
      q q₀ = baseObj - 2 * (M : ℝ) * t := by
    dsimp [baseObj, cbKAdaptObjVal]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]; ring
  have hmul : baseObj - L + 1 ≤ 2 * (M : ℝ) * t := by
    have hle : (baseObj - L + 1) / (2 * (M : ℝ)) ≤ t := le_max_right 0 _
    have h2M : (0 : ℝ) < 2 * (M : ℝ) := by positivity
    linarith [(div_le_iff₀ h2M).mp hle]
  linarith [hL hmem]

/-- Unconditional concrete counterexample for Errata 4a (`main.tex` lines 1170 & 1181): on the
`n = 1, M = 1, K = 1` capital budgeting instance (`Qmat = 2`, `pBar = 1`, `c = 1`, `fRate = 1 / 2`,
`γ = 0`, `μ = 0`, `B = 1`, `C₁ = 0`, `C₂ = 0`), `cbKAdaptObjSet` is nonempty and bounded above
(valid maximization MILP), yet not bounded below (unbounded printed minimization). -/
theorem errata4a_cbKAdapt_concrete_unbounded :
    let Qmat : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of (fun _ _ ↦ 2)
    let pBar : Fin 1 → ℝ := fun _ ↦ 1
    let c : Fin 1 → ℝ := fun _ ↦ 1
    (cbKAdaptObjSet (K := 1) Qmat pBar c (1 / 2) 0 0 1 0 0).Nonempty ∧
      ¬ BddBelow (cbKAdaptObjSet (K := 1) Qmat pBar c (1 / 2) 0 0 1 0 0) ∧
      BddAbove (cbKAdaptObjSet (K := 1) Qmat pBar c (1 / 2) 0 0 1 0 0) := by
  intro Qmat pBar c
  have hfeas0 : CBKAdaptFeasible (K := 1) Qmat pBar c (1 / 2) 1 0 0 0 0 (fun _ ↦ 0) (fun _ ↦ 0)
      0 0 (fun _ ↦ 1) (fun _ _ ↦ 0) (fun _ ↦ 0) :=
    ⟨isBinaryVec_zero, isBinary_zero, by simp,
      fun _ ↦ ⟨isBinaryVec_zero, isBinary_zero, by simp, le_rfl⟩,
      le_rfl, le_rfl, ⟨fun _ ↦ by norm_num, by simp⟩,
      fun _ ↦ ⟨le_rfl, le_rfl⟩,
      fun _ _ ↦ ⟨le_rfl, by norm_num, by norm_num⟩,
      fun _ ↦ ⟨le_rfl, by norm_num, by norm_num⟩,
      fun _ ↦ by simp⟩
  exact ⟨⟨_, 0, 0, _, _, 0, 0, _, _, _, hfeas0, rfl⟩,
    errata4a_cbKAdapt_printed_min_not_bddBelow (K := 1) (le_rfl : 1 ≤ 1) Qmat pBar c (1 / 2)
      0 0 1 0 0 ⟨0, 0, _, _, 0, 0, _, _, _, hfeas0⟩,
    bddAbove_cbKAdaptObjSet (K := 1) Qmat pBar c (1 / 2) 0 0 1 0 0⟩

end KAdaptabilityCapitalBudgeting

end Papers.arxiv_2403_19471
