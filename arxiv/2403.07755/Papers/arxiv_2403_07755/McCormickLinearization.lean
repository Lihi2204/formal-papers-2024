module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Nicholas Uhorchak, Ruben A. Proano, Sandra Eksioglu, Fatih Cengil, Burak Eksioglu, "Pediatric
   vaccine tender scheduling in low- and middle-income countries", arXiv:2403.07755 (v1),
   https://arxiv.org/abs/2403.07755v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import PaperLib.Optimization.IntegerProgramming.BilinearDiscretization.BinaryExpansion
public import Mathlib.Algebra.Group.Prod
public import Mathlib.Algebra.Module.Prod
public import Mathlib.Analysis.Convex.Basic
public import Papers.arxiv_2403_07755.Model

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# McCormick Envelope Linearization and Exact MINLP–MILP Equivalence

Formalizes the four-inequality McCormick envelope linearization of the bilinear delivery-within-
commitment constraint in Section 2 of Nicholas Uhorchak, Ruben A. Proano, Sandra Eksioglu,
Fatih Cengil, and Burak Eksioglu, *"Pediatric vaccine tender scheduling in low- and middle-income
countries"* (`arXiv:2403.07755v1`,
`IISE_Short_paper_19FEB24.tex`), together with binary exactness,
convexity, fractional LP relaxation gap, and exact MINLP–MILP feasibility and optimality
equivalence.

## Main declarations

- **Four-inequality box McCormick envelope**: `Papers.arxiv_2403_07755.IsMcCormickBox`,
  `Papers.arxiv_2403_07755.isMcCormickBox_zero_one_iff_isMcCormickBinaryProduct`,
  `Papers.arxiv_2403_07755.isMcCormickBox_mul_self`,
  `Papers.arxiv_2403_07755.IsMcCormickBox.eq_mul_of_isBinary`,
  `Papers.arxiv_2403_07755.IsMcCormickBox.mem_Icc_of_isBinary`,
  `Papers.arxiv_2403_07755.isMcCormickBox_iff_eq_mul_of_isBinary`,
  `Papers.arxiv_2403_07755.existsUnique_isMcCormickBox_of_isBinary`,
  `Papers.arxiv_2403_07755.convex_isMcCormickBox`,
  `Papers.arxiv_2403_07755.exists_fractional_gap_isMcCormickBox`.
- **McCormick MILP decision variables, bounds, and feasibility**:
  `Papers.arxiv_2403_07755.McCormickSchedule`, `Papers.arxiv_2403_07755.McCormickBounds`,
  `Papers.arxiv_2403_07755.TenderSchedule.toMILP`,
  `Papers.arxiv_2403_07755.totalObjective_toMILP`,
  `Papers.arxiv_2403_07755.MeetsMcCormickLinearization`,
  `Papers.arxiv_2403_07755.IsMILPFeasible`,
  `Papers.arxiv_2403_07755.IsRepairedMILPFeasible`,
  `Papers.arxiv_2403_07755.IsMILPOptimal`,
  `Papers.arxiv_2403_07755.IsRepairedMILPOptimal`,
  `Papers.arxiv_2403_07755.canonicalMcCormickBounds`.
- **MINLP–MILP equivalence, optimal-value preservation, and sharpness**:
  `Papers.arxiv_2403_07755.cumDelivery_nonneg`,
  `Papers.arxiv_2403_07755.cumDelivery_le_canonicalUpper`,
  `Papers.arxiv_2403_07755.IsMINLPFeasible.toMILP`,
  `Papers.arxiv_2403_07755.IsRepairedMINLPFeasible.toMILP`,
  `Papers.arxiv_2403_07755.IsMILPFeasible.bilinearAux_eq`,
  `Papers.arxiv_2403_07755.IsRepairedMILPFeasible.bilinearAux_eq`,
  `Papers.arxiv_2403_07755.IsMILPFeasible.toMINLP`,
  `Papers.arxiv_2403_07755.IsRepairedMILPFeasible.toMINLP`,
  `Papers.arxiv_2403_07755.isMINLPFeasible_iff_exists_isMILPFeasible`,
  `Papers.arxiv_2403_07755.isRepairedMINLPFeasible_iff_exists_isRepairedMILPFeasible`,
  `Papers.arxiv_2403_07755.isMINLPOptimal_iff_isMILPOptimal_toMILP`,
  `Papers.arxiv_2403_07755.isRepairedMINLPOptimal_iff_isRepairedMILPOptimal_toMILP`,
  `Papers.arxiv_2403_07755.not_isMILPFeasible_of_xUpper_lt`,
  `Papers.arxiv_2403_07755.not_isRepairedMILPFeasible_of_xUpper_lt`,
  `Papers.arxiv_2403_07755.exists_minlpFeasible_excluded_by_tight_xUpper`.

## Source correspondence

- `IISE_Short_paper_19FEB24.tex` (Section 2, lines 131–156):
  - Cumulative delivery definition `\label{McCormick_1}` and commitment bound
    `\label{McCormick_2}`: `MeetsMcCormickLinearization`.
  - Four McCormick box envelope inequalities `\label{McCormick_3}`–`\label{McCormick_6}`:
    `IsMcCormickBox`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2403_07755

/-! ### Four-Inequality Box McCormick Envelope -/

section McCormickBox

open PaperLib

/-- Four-inequality McCormick envelope on `[xL, xU] × [wL, wU]` relaxing the bilinear product
`k = x * w`:
`xU * w + x * wU - xU * wU ≤ k`, `xL * w + x * wL - xL * wL ≤ k`,
`k ≤ xU * w + x * wL - xU * wL`, and `k ≤ xL * w + x * wU - xL * wU`. -/
def IsMcCormickBox (xL xU wL wU x w k : ℝ) : Prop :=
  xU * w + x * wU - xU * wU ≤ k ∧
    xL * w + x * wL - xL * wL ≤ k ∧
    k ≤ xU * w + x * wL - xU * wL ∧
    k ≤ xL * w + x * wU - xL * wU

lemma isMcCormickBox_def (xL xU wL wU x w k : ℝ) :
    IsMcCormickBox xL xU wL wU x w k =
      (xU * w + x * wU - xU * wU ≤ k ∧
        xL * w + x * wL - xL * wL ≤ k ∧
        k ≤ xU * w + x * wL - xU * wL ∧
        k ≤ xL * w + x * wU - xL * wU) := rfl

@[simp, grind =]
lemma isMcCormickBox_iff {xL xU wL wU x w k : ℝ} :
    IsMcCormickBox xL xU wL wU x w k ↔
      xU * w + x * wU - xU * wU ≤ k ∧
        xL * w + x * wL - xL * wL ≤ k ∧
        k ≤ xU * w + x * wL - xU * wL ∧
        k ≤ xL * w + x * wU - xL * wU := Iff.rfl

/-- On `[0, xU] × [0, 1]`, `IsMcCormickBox` coincides with
`Optimization.IsMcCormickBinaryProduct`. -/
theorem isMcCormickBox_zero_one_iff_isMcCormickBinaryProduct {xU x w k : ℝ} :
    IsMcCormickBox 0 xU 0 1 x w k ↔ Optimization.IsMcCormickBinaryProduct xU x w k := by
  rw [isMcCormickBox_iff, Optimization.isMcCormickBinaryProduct_iff]
  constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;>
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Box validity: whenever `x ∈ [xL, xU]` and `w ∈ [wL, wU]`, the exact product `k = x * w`
satisfies `IsMcCormickBox xL xU wL wU x w (x * w)`. -/
theorem isMcCormickBox_mul_self {xL xU wL wU x w : ℝ}
    (hxL : xL ≤ x) (hxU : x ≤ xU) (hwL : wL ≤ w) (hwU : w ≤ wU) :
    IsMcCormickBox xL xU wL wU x w (x * w) := by
  rw [isMcCormickBox_iff]
  have h1 : 0 ≤ (xU - x) * (wU - w) := mul_nonneg (sub_nonneg.mpr hxU) (sub_nonneg.mpr hwU)
  have h2 : 0 ≤ (x - xL) * (w - wL) := mul_nonneg (sub_nonneg.mpr hxL) (sub_nonneg.mpr hwL)
  have h3 : 0 ≤ (xU - x) * (w - wL) := mul_nonneg (sub_nonneg.mpr hxU) (sub_nonneg.mpr hwL)
  have h4 : 0 ≤ (x - xL) * (wU - w) := mul_nonneg (sub_nonneg.mpr hxL) (sub_nonneg.mpr hwU)
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Binary exactness of the box McCormick envelope: whenever `w ∈ {0, 1}`, any `k` satisfying
`IsMcCormickBox xL xU 0 1 x w k` equals `x * w`. -/
theorem IsMcCormickBox.eq_mul_of_isBinary {xL xU x w k : ℝ}
    (hw : Optimization.IsBinary w) (h : IsMcCormickBox xL xU 0 1 x w k) :
    k = x * w := by
  rw [isMcCormickBox_iff] at h
  rcases h with ⟨h1, h2, h3, h4⟩
  rcases (Optimization.isBinary_iff w).mp hw with rfl | rfl <;> linarith

/-- Box containment from binary McCormick feasibility: whenever `w ∈ {0, 1}` and
`IsMcCormickBox xL xU 0 1 x w k`, the continuous factor satisfies `xL ≤ x ∧ x ≤ xU`. -/
theorem IsMcCormickBox.mem_Icc_of_isBinary {xL xU x w k : ℝ}
    (hw : Optimization.IsBinary w) (h : IsMcCormickBox xL xU 0 1 x w k) :
    xL ≤ x ∧ x ≤ xU := by
  rw [isMcCormickBox_iff] at h
  rcases h with ⟨h1, h2, h3, h4⟩
  rcases (Optimization.isBinary_iff w).mp hw with rfl | rfl <;>
    exact ⟨by linarith, by linarith⟩

/-- Exact characterization of `IsMcCormickBox xL xU 0 1 x w k` when `w ∈ {0, 1}` and
`x ∈ [xL, xU]`. -/
theorem isMcCormickBox_iff_eq_mul_of_isBinary {xL xU x w k : ℝ}
    (hw : Optimization.IsBinary w) (hxL : xL ≤ x) (hxU : x ≤ xU) :
    IsMcCormickBox xL xU 0 1 x w k ↔ k = x * w :=
  ⟨fun h ↦ h.eq_mul_of_isBinary hw, fun hk ↦ by
    rw [hk]
    exact isMcCormickBox_mul_self hxL hxU hw.nonneg hw.le_one⟩

/-- Unique representation of the bilinear product `x * w` in `IsMcCormickBox xL xU 0 1 x w` when
`w ∈ {0, 1}` and `x ∈ [xL, xU]`. -/
theorem existsUnique_isMcCormickBox_of_isBinary {xL xU x w : ℝ}
    (hw : Optimization.IsBinary w) (hxL : xL ≤ x) (hxU : x ≤ xU) :
    ∃! k : ℝ, IsMcCormickBox xL xU 0 1 x w k :=
  ⟨x * w, isMcCormickBox_mul_self hxL hxU hw.nonneg hw.le_one,
    fun _ hk ↦ hk.eq_mul_of_isBinary hw⟩

/-- Convexity of the McCormick envelope polyhedron in `(x, w, k) ∈ ℝ × ℝ × ℝ`. -/
theorem convex_isMcCormickBox (xL xU wL wU : ℝ) :
    Convex ℝ {p : ℝ × ℝ × ℝ | IsMcCormickBox xL xU wL wU p.1 p.2.1 p.2.2} := by
  rw [convex_iff_add_mem]
  rintro ⟨x₁, w₁, k₁⟩ hp₁ ⟨x₂, w₂, k₂⟩ hp₂ a b ha hb hab
  rw [Set.mem_ofPred_eq, isMcCormickBox_iff] at hp₁ hp₂ ⊢
  rcases hp₁ with ⟨h1₁, h2₁, h3₁, h4₁⟩
  rcases hp₂ with ⟨h1₂, h2₂, h3₂, h4₂⟩
  have h1 : xU * (a * w₁ + b * w₂) + (a * x₁ + b * x₂) * wU - xU * wU ≤ a * k₁ + b * k₂ := by
    have ha1 := mul_le_mul_of_nonneg_left h1₁ ha
    have hb1 := mul_le_mul_of_nonneg_left h1₂ hb
    have hconst : (a + b) * (xU * wU) = xU * wU := by rw [hab, one_mul]
    linarith
  have h2 : xL * (a * w₁ + b * w₂) + (a * x₁ + b * x₂) * wL - xL * wL ≤ a * k₁ + b * k₂ := by
    have ha2 := mul_le_mul_of_nonneg_left h2₁ ha
    have hb2 := mul_le_mul_of_nonneg_left h2₂ hb
    have hconst : (a + b) * (xL * wL) = xL * wL := by rw [hab, one_mul]
    linarith
  have h3 : a * k₁ + b * k₂ ≤ xU * (a * w₁ + b * w₂) + (a * x₁ + b * x₂) * wL - xU * wL := by
    have ha3 := mul_le_mul_of_nonneg_left h3₁ ha
    have hb3 := mul_le_mul_of_nonneg_left h3₂ hb
    have hconst : (a + b) * (xU * wL) = xU * wL := by rw [hab, one_mul]
    linarith
  have h4 : a * k₁ + b * k₂ ≤ xL * (a * w₁ + b * w₂) + (a * x₁ + b * x₂) * wU - xL * wU := by
    have ha4 := mul_le_mul_of_nonneg_left h4₁ ha
    have hb4 := mul_le_mul_of_nonneg_left h4₂ hb
    have hconst : (a + b) * (xL * wU) = xL * wU := by rw [hab, one_mul]
    linarith
  exact ⟨h1, h2, h3, h4⟩

/-- Strict LP-relaxation gap at interior points: whenever `xL < x < xU` and `0 < w < 1`, there
exist `k₁ < x * w < k₂` both satisfying `IsMcCormickBox xL xU 0 1 x w`. -/
theorem exists_fractional_gap_isMcCormickBox {xL xU x w : ℝ}
    (hxL : xL < x) (hxU : x < xU) (hw0 : 0 < w) (hw1 : w < 1) :
    ∃ k₁ k₂ : ℝ, k₁ < x * w ∧ x * w < k₂ ∧
      IsMcCormickBox xL xU 0 1 x w k₁ ∧ IsMcCormickBox xL xU 0 1 x w k₂ := by
  have hgap1 : 0 < (xU - x) * (1 - w) := mul_pos (sub_pos.mpr hxU) (sub_pos.mpr hw1)
  have hgap2 : 0 < (x - xL) * w := mul_pos (sub_pos.mpr hxL) hw0
  have hgap3 : 0 < (xU - x) * w := mul_pos (sub_pos.mpr hxU) hw0
  have hgap4 : 0 < (x - xL) * (1 - w) := mul_pos (sub_pos.mpr hxL) (sub_pos.mpr hw1)
  let k₁ : ℝ := max (xU * w + x * 1 - xU * 1) (xL * w + x * 0 - xL * 0)
  let k₂ : ℝ := min (xU * w + x * 0 - xU * 0) (xL * w + x * 1 - xL * 1)
  have hk₁_lt : k₁ < x * w := max_lt (by linarith) (by linarith)
  have hlt_k₂ : x * w < k₂ := lt_min (by linarith) (by linarith)
  refine ⟨k₁, k₂, hk₁_lt, hlt_k₂, ?_, ?_⟩
  · rw [isMcCormickBox_iff]
    exact ⟨le_max_left _ _, le_max_right _ _,
      hk₁_lt.le.trans (by linarith), hk₁_lt.le.trans (by linarith)⟩
  · rw [isMcCormickBox_iff]
    exact ⟨(by linarith : xU * w + x * 1 - xU * 1 ≤ x * w).trans hlt_k₂.le,
      (by linarith : xL * w + x * 0 - xL * 0 ≤ x * w).trans hlt_k₂.le,
      min_le_left _ _, min_le_right _ _⟩

end McCormickBox

/-! ### McCormick MILP Formulation and Canonical Bounds -/

section MILPFormulation

/-- Decision variables of the McCormick-linearized MILP formulation, extending `TenderSchedule`
with cumulative delivery variables $\tilde{X}_{vpt\tau}$ and McCormick auxiliary variables
$K_{vpt\tau}$. -/
@[ext]
structure McCormickSchedule (V A P : Type*) where
  /-- Underlying MINLP schedule decisions. -/
  base : TenderSchedule V A P
  /-- Auxiliary cumulative delivery variable $\tilde{X}_{vpt\tau} = \sum_{l=t}^{\tau} X_{vpl}$. -/
  cumDelivery : V → P → ℕ → ℕ → ℝ
  /-- McCormick envelope variable $K_{vpt\tau}$ linearizing $W_{pt\tau} \tilde{X}_{vpt\tau}$. -/
  bilinearAux : V → P → ℕ → ℕ → ℝ

/-- Lower and upper variable bounds $(w^l, w^u, \tilde{x}^l, \tilde{x}^u)$ parameterizing the
McCormick envelope relaxation. -/
@[ext]
structure McCormickBounds (V P : Type*) where
  /-- Lower bound $w_{pt\tau}^l$ on $W_{pt\tau}$. -/
  wLower : P → ℕ → ℕ → ℝ
  /-- Upper bound $w_{pt\tau}^u$ on $W_{pt\tau}$. -/
  wUpper : P → ℕ → ℕ → ℝ
  /-- Lower bound $\tilde{x}_{vpt\tau}^l$ on $\tilde{X}_{vpt\tau}$. -/
  xLower : V → P → ℕ → ℕ → ℝ
  /-- Upper bound $\tilde{x}_{vpt\tau}^u$ on $\tilde{X}_{vpt\tau}$. -/
  xUpper : V → P → ℕ → ℕ → ℝ

/-- Canonical extension of a `TenderSchedule` to a `McCormickSchedule` with
$\tilde{X}_{vpt\tau} = \sum_{l=t}^{\tau} X_{vpl}$ and
$K_{vpt\tau} = W_{pt\tau} \tilde{X}_{vpt\tau}$. -/
def TenderSchedule.toMILP {V A P : Type*} (sched : TenderSchedule V A P) :
    McCormickSchedule V A P where
  base := sched
  cumDelivery := fun v p t τ ↦ ∑ l ∈ Finset.Icc t τ, sched.delivery v p l
  bilinearAux := fun v p t τ ↦
    sched.hasCommitment p t τ * ∑ l ∈ Finset.Icc t τ, sched.delivery v p l

lemma TenderSchedule.toMILP_def {V A P : Type*} (sched : TenderSchedule V A P) :
    sched.toMILP =
      { base := sched
        cumDelivery := fun v p t τ ↦ ∑ l ∈ Finset.Icc t τ, sched.delivery v p l
        bilinearAux := fun v p t τ ↦
          sched.hasCommitment p t τ * ∑ l ∈ Finset.Icc t τ, sched.delivery v p l } := rfl

@[simp]
lemma TenderSchedule.toMILP_base {V A P : Type*} (sched : TenderSchedule V A P) :
    sched.toMILP.base = sched := rfl

@[simp]
lemma TenderSchedule.toMILP_cumDelivery {V A P : Type*} (sched : TenderSchedule V A P)
    (v : V) (p : P) (t τ : ℕ) :
    sched.toMILP.cumDelivery v p t τ = ∑ l ∈ Finset.Icc t τ, sched.delivery v p l := rfl

@[simp]
lemma TenderSchedule.toMILP_bilinearAux {V A P : Type*} (sched : TenderSchedule V A P)
    (v : V) (p : P) (t τ : ℕ) :
    sched.toMILP.bilinearAux v p t τ =
      sched.hasCommitment p t τ * ∑ l ∈ Finset.Icc t τ, sched.delivery v p l := rfl

/-- Lifting a `TenderSchedule` via `TenderSchedule.toMILP` preserves `totalObjective`
identically. -/
theorem totalObjective_toMILP {V A P : Type*} [Fintype V] [DecidableEq V] [Fintype A] [Fintype P]
    (net : SupplyNetwork V A P) (params : TenderParameters V A P)
    (sched : TenderSchedule V A P) :
    totalObjective net params sched.toMILP.base = totalObjective net params sched := by
  rw [TenderSchedule.toMILP_base]

/-- Linearized McCormick constraints replacing the bilinear delivery-within-commitment bound:
cumulative delivery definition $\tilde{X}_{vpt\tau} = \sum_{l=t}^{\tau} X_{vpl}$, commitment
inequality $K_{vpt\tau} \le Q_{vpt\tau}$, and the four-inequality box McCormick envelope on
$K_{vpt\tau}$. -/
def MeetsMcCormickLinearization {V A P : Type*} [Fintype P] [DecidableEq V]
    (net : SupplyNetwork V A P) (params : TenderParameters V A P)
    (bounds : McCormickBounds V P) (msched : McCormickSchedule V A P) : Prop :=
  ∀ v : V, ∀ p ∈ net.vaccineProducers v,
    ∀ t ∈ horizonSet params.horizon, ∀ τ ∈ tenderEndSet params.horizon t,
      msched.cumDelivery v p t τ = ∑ l ∈ Finset.Icc t τ, msched.base.delivery v p l ∧
      msched.bilinearAux v p t τ ≤ msched.base.commitment v p t τ ∧
      IsMcCormickBox (bounds.xLower v p t τ) (bounds.xUpper v p t τ)
        (bounds.wLower p t τ) (bounds.wUpper p t τ)
        (msched.cumDelivery v p t τ) (msched.base.hasCommitment p t τ)
        (msched.bilinearAux v p t τ)

lemma meetsMcCormickLinearization_def {V A P : Type*} [Fintype P] [DecidableEq V]
    (net : SupplyNetwork V A P) (params : TenderParameters V A P)
    (bounds : McCormickBounds V P) (msched : McCormickSchedule V A P) :
    MeetsMcCormickLinearization net params bounds msched =
      ∀ v : V, ∀ p ∈ net.vaccineProducers v,
        ∀ t ∈ horizonSet params.horizon, ∀ τ ∈ tenderEndSet params.horizon t,
          msched.cumDelivery v p t τ = ∑ l ∈ Finset.Icc t τ, msched.base.delivery v p l ∧
          msched.bilinearAux v p t τ ≤ msched.base.commitment v p t τ ∧
          IsMcCormickBox (bounds.xLower v p t τ) (bounds.xUpper v p t τ)
            (bounds.wLower p t τ) (bounds.wUpper p t τ)
            (msched.cumDelivery v p t τ) (msched.base.hasCommitment p t τ)
            (msched.bilinearAux v p t τ) := rfl

lemma meetsMcCormickLinearization_iff {V A P : Type*} [Fintype P] [DecidableEq V]
    {net : SupplyNetwork V A P} {params : TenderParameters V A P}
    {bounds : McCormickBounds V P} {msched : McCormickSchedule V A P} :
    MeetsMcCormickLinearization net params bounds msched ↔
      ∀ v : V, ∀ p ∈ net.vaccineProducers v,
        ∀ t ∈ horizonSet params.horizon, ∀ τ ∈ tenderEndSet params.horizon t,
          msched.cumDelivery v p t τ = ∑ l ∈ Finset.Icc t τ, msched.base.delivery v p l ∧
          msched.bilinearAux v p t τ ≤ msched.base.commitment v p t τ ∧
          IsMcCormickBox (bounds.xLower v p t τ) (bounds.xUpper v p t τ)
            (bounds.wLower p t τ) (bounds.wUpper p t τ)
            (msched.cumDelivery v p t τ) (msched.base.hasCommitment p t τ)
            (msched.bilinearAux v p t τ) := Iff.rfl

/-- Full feasibility predicate for the McCormick MILP reformulation of the manuscript model. -/
def IsMILPFeasible {V A P : Type*} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq A]
    (net : SupplyNetwork V A P) (params : TenderParameters V A P)
    (bounds : McCormickBounds V P) (msched : McCormickSchedule V A P) : Prop :=
  MeetsInitialState params msched.base ∧
  MeetsTenderSupply net params msched.base ∧
  MeetsNoSameStartOverlap params msched.base ∧
  MeetsHorizonCoverage params msched.base ∧
  MeetsPortfolioLinking net params msched.base ∧
  MeetsCommitmentCapacity net params msched.base ∧
  MeetsMcCormickLinearization net params bounds msched ∧
  MeetsPeriodCapacity net params msched.base ∧
  MeetsInventoryBalance net params msched.base ∧
  MeetsUnvaxBalance net params msched.base ∧
  MeetsProducerROI net params msched.base ∧
  MeetsNonnegativity net params msched.base ∧
  MeetsBinaryIntegrality params msched.base

lemma isMILPFeasible_def {V A P : Type*} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq A]
    (net : SupplyNetwork V A P) (params : TenderParameters V A P)
    (bounds : McCormickBounds V P) (msched : McCormickSchedule V A P) :
    IsMILPFeasible net params bounds msched =
      (MeetsInitialState params msched.base ∧
      MeetsTenderSupply net params msched.base ∧
      MeetsNoSameStartOverlap params msched.base ∧
      MeetsHorizonCoverage params msched.base ∧
      MeetsPortfolioLinking net params msched.base ∧
      MeetsCommitmentCapacity net params msched.base ∧
      MeetsMcCormickLinearization net params bounds msched ∧
      MeetsPeriodCapacity net params msched.base ∧
      MeetsInventoryBalance net params msched.base ∧
      MeetsUnvaxBalance net params msched.base ∧
      MeetsProducerROI net params msched.base ∧
      MeetsNonnegativity net params msched.base ∧
      MeetsBinaryIntegrality params msched.base) := rfl

lemma isMILPFeasible_iff {V A P : Type*} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq A]
    {net : SupplyNetwork V A P} {params : TenderParameters V A P}
    {bounds : McCormickBounds V P} {msched : McCormickSchedule V A P} :
    IsMILPFeasible net params bounds msched ↔
      MeetsInitialState params msched.base ∧
      MeetsTenderSupply net params msched.base ∧
      MeetsNoSameStartOverlap params msched.base ∧
      MeetsHorizonCoverage params msched.base ∧
      MeetsPortfolioLinking net params msched.base ∧
      MeetsCommitmentCapacity net params msched.base ∧
      MeetsMcCormickLinearization net params bounds msched ∧
      MeetsPeriodCapacity net params msched.base ∧
      MeetsInventoryBalance net params msched.base ∧
      MeetsUnvaxBalance net params msched.base ∧
      MeetsProducerROI net params msched.base ∧
      MeetsNonnegativity net params msched.base ∧
      MeetsBinaryIntegrality params msched.base := Iff.rfl

/-- Full feasibility predicate for the repaired McCormick MILP reformulation using
`MeetsActiveHorizonCoverage`. -/
def IsRepairedMILPFeasible {V A P : Type*} [Fintype V] [DecidableEq V] [Fintype P]
    [DecidableEq A] (net : SupplyNetwork V A P) (params : TenderParameters V A P)
    (bounds : McCormickBounds V P) (msched : McCormickSchedule V A P) : Prop :=
  MeetsInitialState params msched.base ∧
  MeetsTenderSupply net params msched.base ∧
  MeetsNoSameStartOverlap params msched.base ∧
  MeetsActiveHorizonCoverage params msched.base ∧
  MeetsPortfolioLinking net params msched.base ∧
  MeetsCommitmentCapacity net params msched.base ∧
  MeetsMcCormickLinearization net params bounds msched ∧
  MeetsPeriodCapacity net params msched.base ∧
  MeetsInventoryBalance net params msched.base ∧
  MeetsUnvaxBalance net params msched.base ∧
  MeetsProducerROI net params msched.base ∧
  MeetsNonnegativity net params msched.base ∧
  MeetsBinaryIntegrality params msched.base

lemma isRepairedMILPFeasible_def {V A P : Type*} [Fintype V] [DecidableEq V] [Fintype P]
    [DecidableEq A] (net : SupplyNetwork V A P) (params : TenderParameters V A P)
    (bounds : McCormickBounds V P) (msched : McCormickSchedule V A P) :
    IsRepairedMILPFeasible net params bounds msched =
      (MeetsInitialState params msched.base ∧
      MeetsTenderSupply net params msched.base ∧
      MeetsNoSameStartOverlap params msched.base ∧
      MeetsActiveHorizonCoverage params msched.base ∧
      MeetsPortfolioLinking net params msched.base ∧
      MeetsCommitmentCapacity net params msched.base ∧
      MeetsMcCormickLinearization net params bounds msched ∧
      MeetsPeriodCapacity net params msched.base ∧
      MeetsInventoryBalance net params msched.base ∧
      MeetsUnvaxBalance net params msched.base ∧
      MeetsProducerROI net params msched.base ∧
      MeetsNonnegativity net params msched.base ∧
      MeetsBinaryIntegrality params msched.base) := rfl

lemma isRepairedMILPFeasible_iff {V A P : Type*} [Fintype V] [DecidableEq V] [Fintype P]
    [DecidableEq A] {net : SupplyNetwork V A P} {params : TenderParameters V A P}
    {bounds : McCormickBounds V P} {msched : McCormickSchedule V A P} :
    IsRepairedMILPFeasible net params bounds msched ↔
      MeetsInitialState params msched.base ∧
      MeetsTenderSupply net params msched.base ∧
      MeetsNoSameStartOverlap params msched.base ∧
      MeetsActiveHorizonCoverage params msched.base ∧
      MeetsPortfolioLinking net params msched.base ∧
      MeetsCommitmentCapacity net params msched.base ∧
      MeetsMcCormickLinearization net params bounds msched ∧
      MeetsPeriodCapacity net params msched.base ∧
      MeetsInventoryBalance net params msched.base ∧
      MeetsUnvaxBalance net params msched.base ∧
      MeetsProducerROI net params msched.base ∧
      MeetsNonnegativity net params msched.base ∧
      MeetsBinaryIntegrality params msched.base := Iff.rfl

/-- Global optimality predicate for the McCormick MILP formulation. -/
def IsMILPOptimal {V A P : Type*} [Fintype V] [DecidableEq V] [Fintype A] [Fintype P]
    [DecidableEq A] (net : SupplyNetwork V A P) (params : TenderParameters V A P)
    (bounds : McCormickBounds V P) (msched : McCormickSchedule V A P) : Prop :=
  IsMILPFeasible net params bounds msched ∧
    ∀ msched' : McCormickSchedule V A P, IsMILPFeasible net params bounds msched' →
      totalObjective net params msched.base ≤ totalObjective net params msched'.base

lemma isMILPOptimal_def {V A P : Type*} [Fintype V] [DecidableEq V] [Fintype A] [Fintype P]
    [DecidableEq A] (net : SupplyNetwork V A P) (params : TenderParameters V A P)
    (bounds : McCormickBounds V P) (msched : McCormickSchedule V A P) :
    IsMILPOptimal net params bounds msched =
      (IsMILPFeasible net params bounds msched ∧
        ∀ msched' : McCormickSchedule V A P, IsMILPFeasible net params bounds msched' →
          totalObjective net params msched.base ≤ totalObjective net params msched'.base) := rfl

lemma isMILPOptimal_iff {V A P : Type*} [Fintype V] [DecidableEq V] [Fintype A] [Fintype P]
    [DecidableEq A] {net : SupplyNetwork V A P} {params : TenderParameters V A P}
    {bounds : McCormickBounds V P} {msched : McCormickSchedule V A P} :
    IsMILPOptimal net params bounds msched ↔
      IsMILPFeasible net params bounds msched ∧
        ∀ msched' : McCormickSchedule V A P, IsMILPFeasible net params bounds msched' →
          totalObjective net params msched.base ≤ totalObjective net params msched'.base := Iff.rfl

/-- Global optimality predicate for the repaired McCormick MILP formulation. -/
def IsRepairedMILPOptimal {V A P : Type*} [Fintype V] [DecidableEq V] [Fintype A] [Fintype P]
    [DecidableEq A] (net : SupplyNetwork V A P) (params : TenderParameters V A P)
    (bounds : McCormickBounds V P) (msched : McCormickSchedule V A P) : Prop :=
  IsRepairedMILPFeasible net params bounds msched ∧
    ∀ msched' : McCormickSchedule V A P, IsRepairedMILPFeasible net params bounds msched' →
      totalObjective net params msched.base ≤ totalObjective net params msched'.base

lemma isRepairedMILPOptimal_def {V A P : Type*} [Fintype V] [DecidableEq V] [Fintype A]
    [Fintype P] [DecidableEq A] (net : SupplyNetwork V A P) (params : TenderParameters V A P)
    (bounds : McCormickBounds V P) (msched : McCormickSchedule V A P) :
    IsRepairedMILPOptimal net params bounds msched =
      (IsRepairedMILPFeasible net params bounds msched ∧
        ∀ msched' : McCormickSchedule V A P, IsRepairedMILPFeasible net params bounds msched' →
          totalObjective net params msched.base ≤ totalObjective net params msched'.base) := rfl

lemma isRepairedMILPOptimal_iff {V A P : Type*} [Fintype V] [DecidableEq V] [Fintype A]
    [Fintype P] [DecidableEq A] {net : SupplyNetwork V A P} {params : TenderParameters V A P}
    {bounds : McCormickBounds V P} {msched : McCormickSchedule V A P} :
    IsRepairedMILPOptimal net params bounds msched ↔
      IsRepairedMILPFeasible net params bounds msched ∧
        ∀ msched' : McCormickSchedule V A P, IsRepairedMILPFeasible net params bounds msched' →
          totalObjective net params msched.base ≤ totalObjective net params msched'.base := Iff.rfl

/-- Canonical capacity-derived McCormick variable bounds with `wLower = 0`, `wUpper = 1`,
`xLower = 0`, and `xUpper v p t τ` equal to the maximum cumulative extended capacity of producer
`p` over periods `t` through `τ`. -/
def canonicalMcCormickBounds {V A P : Type*} (params : TenderParameters V A P) :
    McCormickBounds V P where
  wLower := 0
  wUpper := 1
  xLower := 0
  xUpper := fun _ p t τ ↦
    ∑ l ∈ Finset.Icc t τ,
      (params.baseCapacity p l + ∑ k ∈ Finset.Icc 1 l, params.baseCapacity p k * params.capExtRate)

lemma canonicalMcCormickBounds_def {V A P : Type*} (params : TenderParameters V A P) :
    canonicalMcCormickBounds params =
      { wLower := 0
        wUpper := 1
        xLower := 0
        xUpper := fun _ p t τ ↦
          ∑ l ∈ Finset.Icc t τ,
            (params.baseCapacity p l +
              ∑ k ∈ Finset.Icc 1 l, params.baseCapacity p k * params.capExtRate) } := rfl

@[simp]
lemma canonicalMcCormickBounds_wLower_apply {V A P : Type*} (params : TenderParameters V A P)
    (p : P) (t τ : ℕ) :
    (canonicalMcCormickBounds params).wLower p t τ = 0 := rfl

@[simp]
lemma canonicalMcCormickBounds_wUpper_apply {V A P : Type*} (params : TenderParameters V A P)
    (p : P) (t τ : ℕ) :
    (canonicalMcCormickBounds params).wUpper p t τ = 1 := rfl

@[simp]
lemma canonicalMcCormickBounds_xLower_apply {V A P : Type*} (params : TenderParameters V A P)
    (v : V) (p : P) (t τ : ℕ) :
    (canonicalMcCormickBounds params).xLower v p t τ = 0 := rfl

@[simp]
lemma canonicalMcCormickBounds_xUpper_apply {V A P : Type*} (params : TenderParameters V A P)
    (v : V) (p : P) (t τ : ℕ) :
    (canonicalMcCormickBounds params).xUpper v p t τ =
      ∑ l ∈ Finset.Icc t τ,
        (params.baseCapacity p l +
          ∑ k ∈ Finset.Icc 1 l, params.baseCapacity p k * params.capExtRate) := rfl

end MILPFormulation

/-! ### Exact MINLP–MILP Equivalence and Optimal-Value Preservation -/

section Equivalence

private lemma mem_horizonSet_of_mem_Icc_tenderEndSet {T t τ l : ℕ}
    (ht : t ∈ horizonSet T) (hτ : τ ∈ tenderEndSet T t) (hl : l ∈ Finset.Icc t τ) :
    l ∈ horizonSet T := by
  rw [mem_horizonSet_iff] at ht ⊢
  rw [mem_tenderEndSet_iff_le] at hτ
  rw [Finset.mem_Icc] at hl
  omega

private lemma cumDelivery_nonneg_aux {V A P : Type*} [Fintype P] [DecidableEq V]
    {net : SupplyNetwork V A P} {params : TenderParameters V A P} {sched : TenderSchedule V A P}
    (hnn : MeetsNonnegativity net params sched)
    {v : V} {p : P} (hp : p ∈ net.vaccineProducers v)
    {t : ℕ} (ht : t ∈ horizonSet params.horizon)
    {τ : ℕ} (hτ : τ ∈ tenderEndSet params.horizon t) :
    0 ≤ ∑ l ∈ Finset.Icc t τ, sched.delivery v p l := by
  rw [meetsNonnegativity_def] at hnn
  refine Finset.sum_nonneg fun l hl ↦ ?_
  exact (hnn.1 v p hp l (mem_horizonSet_of_mem_Icc_tenderEndSet ht hτ hl)).2

/-- Cumulative deliveries over any allowable tender window `[t, τ]` are nonnegative for every
MINLP-feasible schedule. -/
theorem cumDelivery_nonneg {V A P : Type*} [Fintype V] [DecidableEq V] [Fintype P] [DecidableEq A]
    {net : SupplyNetwork V A P} {params : TenderParameters V A P} {sched : TenderSchedule V A P}
    (hfeas : IsMINLPFeasible net params sched)
    {v : V} {p : P} (hp : p ∈ net.vaccineProducers v)
    {t : ℕ} (ht : t ∈ horizonSet params.horizon)
    {τ : ℕ} (hτ : τ ∈ tenderEndSet params.horizon t) :
    0 ≤ ∑ l ∈ Finset.Icc t τ, sched.delivery v p l := by
  rw [isMINLPFeasible_def] at hfeas
  exact cumDelivery_nonneg_aux hfeas.2.2.2.2.2.2.2.2.2.2.2.1 hp ht hτ

/-- Cumulative deliveries over any allowable tender window `[t, τ]` are nonnegative for every
repaired-MINLP-feasible schedule. -/
theorem IsRepairedMINLPFeasible.cumDelivery_nonneg {V A P : Type*} [Fintype V] [DecidableEq V]
    [Fintype P] [DecidableEq A] {net : SupplyNetwork V A P} {params : TenderParameters V A P}
    {sched : TenderSchedule V A P} (hfeas : IsRepairedMINLPFeasible net params sched)
    {v : V} {p : P} (hp : p ∈ net.vaccineProducers v)
    {t : ℕ} (ht : t ∈ horizonSet params.horizon)
    {τ : ℕ} (hτ : τ ∈ tenderEndSet params.horizon t) :
    0 ≤ ∑ l ∈ Finset.Icc t τ, sched.delivery v p l := by
  rw [isRepairedMINLPFeasible_def] at hfeas
  exact cumDelivery_nonneg_aux hfeas.2.2.2.2.2.2.2.2.2.2.2.1 hp ht hτ

private lemma cumDelivery_le_canonicalUpper_aux {V A P : Type*} [Fintype P] [DecidableEq V]
    {net : SupplyNetwork V A P} {params : TenderParameters V A P}
    (hadm : IsAdmissibleParameters params) {sched : TenderSchedule V A P}
    (hcap : MeetsPeriodCapacity net params sched)
    (hnn : MeetsNonnegativity net params sched)
    (hbin : MeetsBinaryIntegrality params sched)
    {v : V} {p : P} (hp : p ∈ net.vaccineProducers v)
    {t : ℕ} (ht : t ∈ horizonSet params.horizon)
    {τ : ℕ} (hτ : τ ∈ tenderEndSet params.horizon t) :
    ∑ l ∈ Finset.Icc t τ, sched.delivery v p l ≤
      (canonicalMcCormickBounds params).xUpper v p t τ := by
  rw [isAdmissibleParameters_def] at hadm
  rw [meetsPeriodCapacity_def] at hcap
  rw [meetsNonnegativity_def] at hnn
  rw [meetsBinaryIntegrality_def] at hbin
  rw [canonicalMcCormickBounds_xUpper_apply]
  refine Finset.sum_le_sum fun l hl ↦ ?_
  have hl_hor : l ∈ horizonSet params.horizon :=
    mem_horizonSet_of_mem_Icc_tenderEndSet ht hτ hl
  have hsingle : sched.delivery v p l ≤ ∑ v' ∈ net.producerVaccines p, sched.delivery v' p l := by
    refine Finset.single_le_sum (f := fun v' ↦ sched.delivery v' p l)
      (fun v' hv' ↦ ?_) ((SupplyNetwork.mem_vaccineProducers_iff).mp hp)
    exact (hnn.1 v' p ((SupplyNetwork.mem_vaccineProducers_iff).mpr hv') l hl_hor).2
  have heff_nonneg : 0 ≤ effectiveCapacity params sched p l := by
    rw [effectiveCapacity_def]
    refine add_nonneg (hadm.2.2.2.2.1 p l) (Finset.sum_nonneg fun k hk ↦ ?_)
    have hk_hor : k ∈ horizonSet params.horizon := by
      rw [mem_horizonSet_iff] at hl_hor ⊢
      rw [Finset.mem_Icc] at hk
      omega
    exact mul_nonneg (mul_nonneg (hadm.2.2.2.2.1 p k) hadm.2.2.2.2.2.2.2.2.2.2.1)
      (hbin.2.2 p k hk_hor).2.nonneg
  have hprod_le : sched.produces p l * effectiveCapacity params sched p l ≤
      effectiveCapacity params sched p l :=
    mul_le_of_le_one_left heff_nonneg (hbin.2.2 p l hl_hor).1.le_one
  have heff_le : effectiveCapacity params sched p l ≤
      params.baseCapacity p l +
        ∑ k ∈ Finset.Icc 1 l, params.baseCapacity p k * params.capExtRate := by
    rw [effectiveCapacity_def]
    refine add_le_add le_rfl (Finset.sum_le_sum fun k hk ↦ ?_)
    have hk_hor : k ∈ horizonSet params.horizon := by
      rw [mem_horizonSet_iff] at hl_hor ⊢
      rw [Finset.mem_Icc] at hk
      omega
    exact mul_le_of_le_one_right
      (mul_nonneg (hadm.2.2.2.2.1 p k) hadm.2.2.2.2.2.2.2.2.2.2.1)
      (hbin.2.2 p k hk_hor).2.le_one
  exact hsingle.trans ((hcap p l hl_hor).trans (hprod_le.trans heff_le))

/-- Cumulative deliveries over any allowable tender window `[t, τ]` are bounded above by
`(canonicalMcCormickBounds params).xUpper v p t τ` for any MINLP-feasible schedule under
admissible parameters. -/
theorem cumDelivery_le_canonicalUpper {V A P : Type*} [Fintype V] [DecidableEq V] [Fintype P]
    [DecidableEq A] {net : SupplyNetwork V A P} {params : TenderParameters V A P}
    (hadm : IsAdmissibleParameters params) {sched : TenderSchedule V A P}
    (hfeas : IsMINLPFeasible net params sched)
    {v : V} {p : P} (hp : p ∈ net.vaccineProducers v)
    {t : ℕ} (ht : t ∈ horizonSet params.horizon)
    {τ : ℕ} (hτ : τ ∈ tenderEndSet params.horizon t) :
    ∑ l ∈ Finset.Icc t τ, sched.delivery v p l ≤
      (canonicalMcCormickBounds params).xUpper v p t τ := by
  rw [isMINLPFeasible_def] at hfeas
  exact cumDelivery_le_canonicalUpper_aux hadm hfeas.2.2.2.2.2.2.2.1
    hfeas.2.2.2.2.2.2.2.2.2.2.2.1 hfeas.2.2.2.2.2.2.2.2.2.2.2.2 hp ht hτ

/-- Cumulative deliveries over any allowable tender window `[t, τ]` are bounded above by
`(canonicalMcCormickBounds params).xUpper v p t τ` for any repaired-MINLP-feasible schedule under
admissible parameters. -/
theorem IsRepairedMINLPFeasible.cumDelivery_le_canonicalUpper {V A P : Type*} [Fintype V]
    [DecidableEq V] [Fintype P] [DecidableEq A] {net : SupplyNetwork V A P}
    {params : TenderParameters V A P} (hadm : IsAdmissibleParameters params)
    {sched : TenderSchedule V A P} (hfeas : IsRepairedMINLPFeasible net params sched)
    {v : V} {p : P} (hp : p ∈ net.vaccineProducers v)
    {t : ℕ} (ht : t ∈ horizonSet params.horizon)
    {τ : ℕ} (hτ : τ ∈ tenderEndSet params.horizon t) :
    ∑ l ∈ Finset.Icc t τ, sched.delivery v p l ≤
      (canonicalMcCormickBounds params).xUpper v p t τ := by
  rw [isRepairedMINLPFeasible_def] at hfeas
  exact cumDelivery_le_canonicalUpper_aux hadm hfeas.2.2.2.2.2.2.2.1
    hfeas.2.2.2.2.2.2.2.2.2.2.2.1 hfeas.2.2.2.2.2.2.2.2.2.2.2.2 hp ht hτ

private lemma meetsMcCormickLinearization_toMILP {V A P : Type*} [Fintype P] [DecidableEq V]
    {net : SupplyNetwork V A P} {params : TenderParameters V A P}
    {bounds : McCormickBounds V P} {sched : TenderSchedule V A P}
    (hbil : MeetsBilinearDeliveryBound net params sched)
    (hbin : MeetsBinaryIntegrality params sched)
    (hwL : ∀ p, ∀ t ∈ horizonSet params.horizon, ∀ τ ∈ tenderEndSet params.horizon t,
      bounds.wLower p t τ = 0)
    (hwU : ∀ p, ∀ t ∈ horizonSet params.horizon, ∀ τ ∈ tenderEndSet params.horizon t,
      bounds.wUpper p t τ = 1)
    (hx : ∀ v : V, ∀ p ∈ net.vaccineProducers v,
      ∀ t ∈ horizonSet params.horizon, ∀ τ ∈ tenderEndSet params.horizon t,
        bounds.xLower v p t τ ≤ ∑ l ∈ Finset.Icc t τ, sched.delivery v p l ∧
          ∑ l ∈ Finset.Icc t τ, sched.delivery v p l ≤ bounds.xUpper v p t τ) :
    MeetsMcCormickLinearization net params bounds sched.toMILP := by
  rw [meetsMcCormickLinearization_iff]
  rw [meetsBilinearDeliveryBound_def] at hbil
  rw [meetsBinaryIntegrality_def] at hbin
  intro v p hp t ht τ hτ
  refine ⟨rfl, ?_, ?_⟩
  · simpa [mul_comm] using hbil v p hp t ht τ hτ
  · rw [TenderSchedule.toMILP_cumDelivery, TenderSchedule.toMILP_base,
      TenderSchedule.toMILP_bilinearAux, hwL p t ht τ hτ, hwU p t ht τ hτ,
      mul_comm (sched.hasCommitment p t τ)]
    exact isMcCormickBox_mul_self (hx v p hp t ht τ hτ).1 (hx v p hp t ht τ hτ).2
      (hbin.2.1 p t ht τ hτ).nonneg (hbin.2.1 p t ht τ hτ).le_one

/-- Forward embedding from MINLP feasibility to McCormick MILP feasibility when `wLower = 0`,
`wUpper = 1`, and cumulative deliveries lie in `[xLower, xUpper]`. -/
theorem IsMINLPFeasible.toMILP {V A P : Type*} [Fintype V] [DecidableEq V] [Fintype P]
    [DecidableEq A] {net : SupplyNetwork V A P} {params : TenderParameters V A P}
    {bounds : McCormickBounds V P} {sched : TenderSchedule V A P}
    (hfeas : IsMINLPFeasible net params sched)
    (hwL : ∀ p, ∀ t ∈ horizonSet params.horizon, ∀ τ ∈ tenderEndSet params.horizon t,
      bounds.wLower p t τ = 0)
    (hwU : ∀ p, ∀ t ∈ horizonSet params.horizon, ∀ τ ∈ tenderEndSet params.horizon t,
      bounds.wUpper p t τ = 1)
    (hx : ∀ v : V, ∀ p ∈ net.vaccineProducers v,
      ∀ t ∈ horizonSet params.horizon, ∀ τ ∈ tenderEndSet params.horizon t,
        bounds.xLower v p t τ ≤ ∑ l ∈ Finset.Icc t τ, sched.delivery v p l ∧
          ∑ l ∈ Finset.Icc t τ, sched.delivery v p l ≤ bounds.xUpper v p t τ) :
    IsMILPFeasible net params bounds sched.toMILP := by
  rw [isMINLPFeasible_def] at hfeas
  rw [isMILPFeasible_iff]
  exact ⟨hfeas.1, hfeas.2.1, hfeas.2.2.1, hfeas.2.2.2.1, hfeas.2.2.2.2.1,
    hfeas.2.2.2.2.2.1,
    meetsMcCormickLinearization_toMILP hfeas.2.2.2.2.2.2.1 hfeas.2.2.2.2.2.2.2.2.2.2.2.2
      hwL hwU hx,
    hfeas.2.2.2.2.2.2.2.1, hfeas.2.2.2.2.2.2.2.2.1, hfeas.2.2.2.2.2.2.2.2.2.1,
    hfeas.2.2.2.2.2.2.2.2.2.2.1, hfeas.2.2.2.2.2.2.2.2.2.2.2.1,
    hfeas.2.2.2.2.2.2.2.2.2.2.2.2⟩

/-- Forward embedding from repaired MINLP feasibility to repaired McCormick MILP feasibility when
`wLower = 0`, `wUpper = 1`, and cumulative deliveries lie in `[xLower, xUpper]`. -/
theorem IsRepairedMINLPFeasible.toMILP {V A P : Type*} [Fintype V] [DecidableEq V] [Fintype P]
    [DecidableEq A] {net : SupplyNetwork V A P} {params : TenderParameters V A P}
    {bounds : McCormickBounds V P} {sched : TenderSchedule V A P}
    (hfeas : IsRepairedMINLPFeasible net params sched)
    (hwL : ∀ p, ∀ t ∈ horizonSet params.horizon, ∀ τ ∈ tenderEndSet params.horizon t,
      bounds.wLower p t τ = 0)
    (hwU : ∀ p, ∀ t ∈ horizonSet params.horizon, ∀ τ ∈ tenderEndSet params.horizon t,
      bounds.wUpper p t τ = 1)
    (hx : ∀ v : V, ∀ p ∈ net.vaccineProducers v,
      ∀ t ∈ horizonSet params.horizon, ∀ τ ∈ tenderEndSet params.horizon t,
        bounds.xLower v p t τ ≤ ∑ l ∈ Finset.Icc t τ, sched.delivery v p l ∧
          ∑ l ∈ Finset.Icc t τ, sched.delivery v p l ≤ bounds.xUpper v p t τ) :
    IsRepairedMILPFeasible net params bounds sched.toMILP := by
  rw [isRepairedMINLPFeasible_def] at hfeas
  rw [isRepairedMILPFeasible_iff]
  exact ⟨hfeas.1, hfeas.2.1, hfeas.2.2.1, hfeas.2.2.2.1, hfeas.2.2.2.2.1,
    hfeas.2.2.2.2.2.1,
    meetsMcCormickLinearization_toMILP hfeas.2.2.2.2.2.2.1 hfeas.2.2.2.2.2.2.2.2.2.2.2.2
      hwL hwU hx,
    hfeas.2.2.2.2.2.2.2.1, hfeas.2.2.2.2.2.2.2.2.1, hfeas.2.2.2.2.2.2.2.2.2.1,
    hfeas.2.2.2.2.2.2.2.2.2.2.1, hfeas.2.2.2.2.2.2.2.2.2.2.2.1,
    hfeas.2.2.2.2.2.2.2.2.2.2.2.2⟩

private lemma bilinearAux_eq_aux {V A P : Type*} [Fintype P] [DecidableEq V]
    {net : SupplyNetwork V A P} {params : TenderParameters V A P}
    {bounds : McCormickBounds V P} {msched : McCormickSchedule V A P}
    (hmcc : MeetsMcCormickLinearization net params bounds msched)
    (hbin : MeetsBinaryIntegrality params msched.base)
    (hwL : ∀ p, ∀ t ∈ horizonSet params.horizon, ∀ τ ∈ tenderEndSet params.horizon t,
      bounds.wLower p t τ = 0)
    (hwU : ∀ p, ∀ t ∈ horizonSet params.horizon, ∀ τ ∈ tenderEndSet params.horizon t,
      bounds.wUpper p t τ = 1)
    {v : V} {p : P} (hp : p ∈ net.vaccineProducers v)
    {t : ℕ} (ht : t ∈ horizonSet params.horizon)
    {τ : ℕ} (hτ : τ ∈ tenderEndSet params.horizon t) :
    msched.bilinearAux v p t τ =
      msched.base.hasCommitment p t τ * ∑ l ∈ Finset.Icc t τ, msched.base.delivery v p l := by
  rw [meetsMcCormickLinearization_iff] at hmcc
  rw [meetsBinaryIntegrality_def] at hbin
  obtain ⟨hcum, _, hbox⟩ := hmcc v p hp t ht τ hτ
  rw [hwL p t ht τ hτ, hwU p t ht τ hτ] at hbox
  rw [hbox.eq_mul_of_isBinary (hbin.2.1 p t ht τ hτ), hcum, mul_comm]

private lemma meetsBilinearDeliveryBound_of_mccormick {V A P : Type*} [Fintype P] [DecidableEq V]
    {net : SupplyNetwork V A P} {params : TenderParameters V A P}
    {bounds : McCormickBounds V P} {msched : McCormickSchedule V A P}
    (hmcc : MeetsMcCormickLinearization net params bounds msched)
    (hbin : MeetsBinaryIntegrality params msched.base)
    (hwL : ∀ p, ∀ t ∈ horizonSet params.horizon, ∀ τ ∈ tenderEndSet params.horizon t,
      bounds.wLower p t τ = 0)
    (hwU : ∀ p, ∀ t ∈ horizonSet params.horizon, ∀ τ ∈ tenderEndSet params.horizon t,
      bounds.wUpper p t τ = 1) :
    MeetsBilinearDeliveryBound net params msched.base := by
  rw [meetsBilinearDeliveryBound_def]
  intro v p hp t ht τ hτ
  rw [← bilinearAux_eq_aux hmcc hbin hwL hwU hp ht hτ]
  exact ((meetsMcCormickLinearization_iff.mp hmcc) v p hp t ht τ hτ).2.1

/-- Exact bilinear identity `K_{vptτ} = W_{ptτ} * ∑ l ∈ Icc t τ, X_{vpl}` for any MILP-feasible
schedule when `wLower = 0` and `wUpper = 1`. -/
theorem IsMILPFeasible.bilinearAux_eq {V A P : Type*} [Fintype V] [DecidableEq V] [Fintype P]
    [DecidableEq A] {net : SupplyNetwork V A P} {params : TenderParameters V A P}
    {bounds : McCormickBounds V P} {msched : McCormickSchedule V A P}
    (hfeas : IsMILPFeasible net params bounds msched)
    (hwL : ∀ p, ∀ t ∈ horizonSet params.horizon, ∀ τ ∈ tenderEndSet params.horizon t,
      bounds.wLower p t τ = 0)
    (hwU : ∀ p, ∀ t ∈ horizonSet params.horizon, ∀ τ ∈ tenderEndSet params.horizon t,
      bounds.wUpper p t τ = 1)
    {v : V} {p : P} (hp : p ∈ net.vaccineProducers v)
    {t : ℕ} (ht : t ∈ horizonSet params.horizon)
    {τ : ℕ} (hτ : τ ∈ tenderEndSet params.horizon t) :
    msched.bilinearAux v p t τ =
      msched.base.hasCommitment p t τ * ∑ l ∈ Finset.Icc t τ, msched.base.delivery v p l := by
  rw [isMILPFeasible_iff] at hfeas
  exact bilinearAux_eq_aux hfeas.2.2.2.2.2.2.1 hfeas.2.2.2.2.2.2.2.2.2.2.2.2 hwL hwU hp ht hτ

/-- Exact bilinear identity `K_{vptτ} = W_{ptτ} * ∑ l ∈ Icc t τ, X_{vpl}` for any
repaired-MILP-feasible schedule when `wLower = 0` and `wUpper = 1`. -/
theorem IsRepairedMILPFeasible.bilinearAux_eq {V A P : Type*} [Fintype V] [DecidableEq V]
    [Fintype P] [DecidableEq A] {net : SupplyNetwork V A P} {params : TenderParameters V A P}
    {bounds : McCormickBounds V P} {msched : McCormickSchedule V A P}
    (hfeas : IsRepairedMILPFeasible net params bounds msched)
    (hwL : ∀ p, ∀ t ∈ horizonSet params.horizon, ∀ τ ∈ tenderEndSet params.horizon t,
      bounds.wLower p t τ = 0)
    (hwU : ∀ p, ∀ t ∈ horizonSet params.horizon, ∀ τ ∈ tenderEndSet params.horizon t,
      bounds.wUpper p t τ = 1)
    {v : V} {p : P} (hp : p ∈ net.vaccineProducers v)
    {t : ℕ} (ht : t ∈ horizonSet params.horizon)
    {τ : ℕ} (hτ : τ ∈ tenderEndSet params.horizon t) :
    msched.bilinearAux v p t τ =
      msched.base.hasCommitment p t τ * ∑ l ∈ Finset.Icc t τ, msched.base.delivery v p l := by
  rw [isRepairedMILPFeasible_iff] at hfeas
  exact bilinearAux_eq_aux hfeas.2.2.2.2.2.2.1 hfeas.2.2.2.2.2.2.2.2.2.2.2.2 hwL hwU hp ht hτ

/-- Backward projection: the underlying `TenderSchedule` of any MILP-feasible schedule with
`wLower = 0` and `wUpper = 1` is MINLP-feasible. -/
theorem IsMILPFeasible.toMINLP {V A P : Type*} [Fintype V] [DecidableEq V] [Fintype P]
    [DecidableEq A] {net : SupplyNetwork V A P} {params : TenderParameters V A P}
    {bounds : McCormickBounds V P} {msched : McCormickSchedule V A P}
    (hfeas : IsMILPFeasible net params bounds msched)
    (hwL : ∀ p, ∀ t ∈ horizonSet params.horizon, ∀ τ ∈ tenderEndSet params.horizon t,
      bounds.wLower p t τ = 0)
    (hwU : ∀ p, ∀ t ∈ horizonSet params.horizon, ∀ τ ∈ tenderEndSet params.horizon t,
      bounds.wUpper p t τ = 1) :
    IsMINLPFeasible net params msched.base := by
  rw [isMILPFeasible_iff] at hfeas
  rw [isMINLPFeasible_def]
  exact ⟨hfeas.1, hfeas.2.1, hfeas.2.2.1, hfeas.2.2.2.1, hfeas.2.2.2.2.1,
    hfeas.2.2.2.2.2.1,
    meetsBilinearDeliveryBound_of_mccormick hfeas.2.2.2.2.2.2.1
      hfeas.2.2.2.2.2.2.2.2.2.2.2.2 hwL hwU,
    hfeas.2.2.2.2.2.2.2.1, hfeas.2.2.2.2.2.2.2.2.1, hfeas.2.2.2.2.2.2.2.2.2.1,
    hfeas.2.2.2.2.2.2.2.2.2.2.1, hfeas.2.2.2.2.2.2.2.2.2.2.2.1,
    hfeas.2.2.2.2.2.2.2.2.2.2.2.2⟩

/-- Backward projection: the underlying `TenderSchedule` of any repaired-MILP-feasible schedule with
`wLower = 0` and `wUpper = 1` is repaired-MINLP-feasible. -/
theorem IsRepairedMILPFeasible.toMINLP {V A P : Type*} [Fintype V] [DecidableEq V] [Fintype P]
    [DecidableEq A] {net : SupplyNetwork V A P} {params : TenderParameters V A P}
    {bounds : McCormickBounds V P} {msched : McCormickSchedule V A P}
    (hfeas : IsRepairedMILPFeasible net params bounds msched)
    (hwL : ∀ p, ∀ t ∈ horizonSet params.horizon, ∀ τ ∈ tenderEndSet params.horizon t,
      bounds.wLower p t τ = 0)
    (hwU : ∀ p, ∀ t ∈ horizonSet params.horizon, ∀ τ ∈ tenderEndSet params.horizon t,
      bounds.wUpper p t τ = 1) :
    IsRepairedMINLPFeasible net params msched.base := by
  rw [isRepairedMILPFeasible_iff] at hfeas
  rw [isRepairedMINLPFeasible_def]
  exact ⟨hfeas.1, hfeas.2.1, hfeas.2.2.1, hfeas.2.2.2.1, hfeas.2.2.2.2.1,
    hfeas.2.2.2.2.2.1,
    meetsBilinearDeliveryBound_of_mccormick hfeas.2.2.2.2.2.2.1
      hfeas.2.2.2.2.2.2.2.2.2.2.2.2 hwL hwU,
    hfeas.2.2.2.2.2.2.2.1, hfeas.2.2.2.2.2.2.2.2.1, hfeas.2.2.2.2.2.2.2.2.2.1,
    hfeas.2.2.2.2.2.2.2.2.2.2.1, hfeas.2.2.2.2.2.2.2.2.2.2.2.1,
    hfeas.2.2.2.2.2.2.2.2.2.2.2.2⟩

private lemma isMINLPFeasible_iff_isMILPFeasible_toMILP {V A P : Type*} [Fintype V] [DecidableEq V]
    [Fintype P] [DecidableEq A] {net : SupplyNetwork V A P} {params : TenderParameters V A P}
    (hadm : IsAdmissibleParameters params) (sched : TenderSchedule V A P) :
    IsMINLPFeasible net params sched ↔
      IsMILPFeasible net params (canonicalMcCormickBounds params) sched.toMILP := by
  refine ⟨fun hfeas ↦ hfeas.toMILP (fun _ _ _ _ _ ↦ rfl) (fun _ _ _ _ _ ↦ rfl)
    (fun _ _ hp _ ht _ hτ ↦ ⟨cumDelivery_nonneg hfeas hp ht hτ,
      cumDelivery_le_canonicalUpper hadm hfeas hp ht hτ⟩),
    fun hmfeas ↦ hmfeas.toMINLP (fun _ _ _ _ _ ↦ rfl) (fun _ _ _ _ _ ↦ rfl)⟩

private lemma isRepairedMINLPFeasible_iff_isRepairedMILPFeasible_toMILP {V A P : Type*} [Fintype V]
    [DecidableEq V] [Fintype P] [DecidableEq A] {net : SupplyNetwork V A P}
    {params : TenderParameters V A P} (hadm : IsAdmissibleParameters params)
    (sched : TenderSchedule V A P) :
    IsRepairedMINLPFeasible net params sched ↔
      IsRepairedMILPFeasible net params (canonicalMcCormickBounds params) sched.toMILP := by
  refine ⟨fun hfeas ↦ hfeas.toMILP (fun _ _ _ _ _ ↦ rfl) (fun _ _ _ _ _ ↦ rfl)
    (fun _ _ hp _ ht _ hτ ↦ ⟨hfeas.cumDelivery_nonneg hp ht hτ,
      hfeas.cumDelivery_le_canonicalUpper hadm hp ht hτ⟩),
    fun hmfeas ↦ hmfeas.toMINLP (fun _ _ _ _ _ ↦ rfl) (fun _ _ _ _ _ ↦ rfl)⟩

/-- Exact feasibility equivalence under `canonicalMcCormickBounds` and `IsAdmissibleParameters`:
`sched` is MINLP-feasible if and only if there exists an MILP-feasible extension `msched` with
`msched.base = sched`. -/
theorem isMINLPFeasible_iff_exists_isMILPFeasible {V A P : Type*} [Fintype V] [DecidableEq V]
    [Fintype P] [DecidableEq A] {net : SupplyNetwork V A P} {params : TenderParameters V A P}
    (hadm : IsAdmissibleParameters params) (sched : TenderSchedule V A P) :
    IsMINLPFeasible net params sched ↔
      ∃ msched : McCormickSchedule V A P,
        msched.base = sched ∧ IsMILPFeasible net params (canonicalMcCormickBounds params) msched :=
  ⟨fun hfeas ↦ ⟨sched.toMILP, TenderSchedule.toMILP_base sched,
    (isMINLPFeasible_iff_isMILPFeasible_toMILP hadm sched).mp hfeas⟩,
    fun ⟨_, hbase, hmfeas⟩ ↦
      hbase ▸ hmfeas.toMINLP (fun _ _ _ _ _ ↦ rfl) (fun _ _ _ _ _ ↦ rfl)⟩

/-- Exact feasibility equivalence for the repaired model under `canonicalMcCormickBounds` and
`IsAdmissibleParameters`: `sched` is repaired-MINLP-feasible if and only if there exists a
repaired-MILP-feasible extension `msched` with `msched.base = sched`. -/
theorem isRepairedMINLPFeasible_iff_exists_isRepairedMILPFeasible {V A P : Type*} [Fintype V]
    [DecidableEq V] [Fintype P] [DecidableEq A] {net : SupplyNetwork V A P}
    {params : TenderParameters V A P} (hadm : IsAdmissibleParameters params)
    (sched : TenderSchedule V A P) :
    IsRepairedMINLPFeasible net params sched ↔
      ∃ msched : McCormickSchedule V A P, msched.base = sched ∧
        IsRepairedMILPFeasible net params (canonicalMcCormickBounds params) msched :=
  ⟨fun hfeas ↦ ⟨sched.toMILP, TenderSchedule.toMILP_base sched,
    (isRepairedMINLPFeasible_iff_isRepairedMILPFeasible_toMILP hadm sched).mp hfeas⟩,
    fun ⟨_, hbase, hmfeas⟩ ↦
      hbase ▸ hmfeas.toMINLP (fun _ _ _ _ _ ↦ rfl) (fun _ _ _ _ _ ↦ rfl)⟩

/-- Exact global optimality equivalence under `canonicalMcCormickBounds` and
`IsAdmissibleParameters`: `sched` is MINLP-optimal if and only if `sched.toMILP` is
MILP-optimal. -/
theorem isMINLPOptimal_iff_isMILPOptimal_toMILP {V A P : Type*} [Fintype V] [DecidableEq V]
    [Fintype A] [Fintype P] [DecidableEq A] {net : SupplyNetwork V A P}
    {params : TenderParameters V A P} (hadm : IsAdmissibleParameters params)
    (sched : TenderSchedule V A P) :
    IsMINLPOptimal net params sched ↔
      IsMILPOptimal net params (canonicalMcCormickBounds params) sched.toMILP := by
  rw [isMINLPOptimal_def, isMILPOptimal_iff, isMINLPFeasible_iff_isMILPFeasible_toMILP hadm sched]
  refine and_congr_right fun _ ↦ ⟨fun hopt msched' hm' ↦ ?_, fun hmopt sched' hs' ↦ ?_⟩
  · exact hopt msched'.base (hm'.toMINLP (fun _ _ _ _ _ ↦ rfl) (fun _ _ _ _ _ ↦ rfl))
  · exact hmopt sched'.toMILP ((isMINLPFeasible_iff_isMILPFeasible_toMILP hadm sched').mp hs')

/-- Exact global optimality equivalence for the repaired model under `canonicalMcCormickBounds` and
`IsAdmissibleParameters`: `sched` is repaired-MINLP-optimal if and only if `sched.toMILP` is
repaired-MILP-optimal. -/
theorem isRepairedMINLPOptimal_iff_isRepairedMILPOptimal_toMILP {V A P : Type*} [Fintype V]
    [DecidableEq V] [Fintype A] [Fintype P] [DecidableEq A] {net : SupplyNetwork V A P}
    {params : TenderParameters V A P} (hadm : IsAdmissibleParameters params)
    (sched : TenderSchedule V A P) :
    IsRepairedMINLPOptimal net params sched ↔
      IsRepairedMILPOptimal net params (canonicalMcCormickBounds params) sched.toMILP := by
  rw [isRepairedMINLPOptimal_def, isRepairedMILPOptimal_iff,
    isRepairedMINLPFeasible_iff_isRepairedMILPFeasible_toMILP hadm sched]
  refine and_congr_right fun _ ↦ ⟨fun hopt msched' hm' ↦ ?_, fun hmopt sched' hs' ↦ ?_⟩
  · exact hopt msched'.base (hm'.toMINLP (fun _ _ _ _ _ ↦ rfl) (fun _ _ _ _ _ ↦ rfl))
  · exact hmopt sched'.toMILP
      ((isRepairedMINLPFeasible_iff_isRepairedMILPFeasible_toMILP hadm sched').mp hs')

end Equivalence

/-! ### Tightness Sharpness and Non-Vacuity Witnesses -/

section Sharpness

private lemma not_mccormick_of_xUpper_lt {V A P : Type*} [Fintype P] [DecidableEq V]
    {net : SupplyNetwork V A P} {params : TenderParameters V A P}
    {bounds : McCormickBounds V P} {msched : McCormickSchedule V A P}
    {v : V} {p : P} (hp : p ∈ net.vaccineProducers v)
    {t : ℕ} (ht : t ∈ horizonSet params.horizon)
    {τ : ℕ} (hτ : τ ∈ tenderEndSet params.horizon t)
    (hwL : bounds.wLower p t τ = 0) (hwU : bounds.wUpper p t τ = 1)
    (hlt : bounds.xUpper v p t τ < ∑ l ∈ Finset.Icc t τ, msched.base.delivery v p l)
    (hmcc : MeetsMcCormickLinearization net params bounds msched)
    (hbin : MeetsBinaryIntegrality params msched.base) : False := by
  obtain ⟨hcum, _, hbox⟩ := (meetsMcCormickLinearization_iff.mp hmcc) v p hp t ht τ hτ
  rw [hwL, hwU] at hbox
  have hbin' := (meetsBinaryIntegrality_def params msched.base).mp hbin
  have hmem := hbox.mem_Icc_of_isBinary (hbin'.2.1 p t ht τ hτ)
  linarith

/-- Structural bound-tightness exclusion: if `wLower = 0` and `wUpper = 1` at an active index
`(v, p, t, τ)` where `bounds.xUpper v p t τ < ∑ l ∈ Finset.Icc t τ, msched.base.delivery v p l`,
then `msched` cannot be MILP-feasible. -/
theorem not_isMILPFeasible_of_xUpper_lt {V A P : Type*} [Fintype V] [DecidableEq V] [Fintype P]
    [DecidableEq A] {net : SupplyNetwork V A P} {params : TenderParameters V A P}
    {bounds : McCormickBounds V P} {msched : McCormickSchedule V A P}
    {v : V} {p : P} (hp : p ∈ net.vaccineProducers v)
    {t : ℕ} (ht : t ∈ horizonSet params.horizon)
    {τ : ℕ} (hτ : τ ∈ tenderEndSet params.horizon t)
    (hwL : bounds.wLower p t τ = 0) (hwU : bounds.wUpper p t τ = 1)
    (hlt : bounds.xUpper v p t τ < ∑ l ∈ Finset.Icc t τ, msched.base.delivery v p l) :
    ¬ IsMILPFeasible net params bounds msched := by
  rw [isMILPFeasible_iff]
  intro hfeas
  exact not_mccormick_of_xUpper_lt hp ht hτ hwL hwU hlt
    hfeas.2.2.2.2.2.2.1 hfeas.2.2.2.2.2.2.2.2.2.2.2.2

/-- Structural bound-tightness exclusion for the repaired MILP: if `wLower = 0` and `wUpper = 1`
at an active index `(v, p, t, τ)` where
`bounds.xUpper v p t τ < ∑ l ∈ Finset.Icc t τ, msched.base.delivery v p l`, then `msched` cannot be
repaired-MILP-feasible. -/
theorem not_isRepairedMILPFeasible_of_xUpper_lt {V A P : Type*} [Fintype V] [DecidableEq V]
    [Fintype P] [DecidableEq A] {net : SupplyNetwork V A P} {params : TenderParameters V A P}
    {bounds : McCormickBounds V P} {msched : McCormickSchedule V A P}
    {v : V} {p : P} (hp : p ∈ net.vaccineProducers v)
    {t : ℕ} (ht : t ∈ horizonSet params.horizon)
    {τ : ℕ} (hτ : τ ∈ tenderEndSet params.horizon t)
    (hwL : bounds.wLower p t τ = 0) (hwU : bounds.wUpper p t τ = 1)
    (hlt : bounds.xUpper v p t τ < ∑ l ∈ Finset.Icc t τ, msched.base.delivery v p l) :
    ¬ IsRepairedMILPFeasible net params bounds msched := by
  rw [isRepairedMILPFeasible_iff]
  intro hfeas
  exact not_mccormick_of_xUpper_lt hp ht hτ hwL hwU hlt
    hfeas.2.2.2.2.2.2.1 hfeas.2.2.2.2.2.2.2.2.2.2.2.2

private def witnessNet : SupplyNetwork Unit Unit Unit where
  vaccineAntigens := fun _ ↦ {()}
  producerVaccines := fun _ ↦ {()}

private def witnessParams : TenderParameters Unit Unit Unit where
  horizon := 1
  roi := fun _ _ ↦ 0
  demand := fun _ _ ↦ 1
  prodSetupCost := fun _ _ _ ↦ 1
  baseCapacity := fun _ _ ↦ 2
  holdingRate := fun _ ↦ 0
  tenderSetupCost := fun _ ↦ 1
  reservationPrice := fun _ _ _ ↦ 1
  capExtCost := fun _ ↦ 0
  avgPrice := fun _ _ ↦ 1
  capExtRate := 0
  initUnvax := fun _ ↦ 0
  initInventory := fun _ ↦ 0
  unvaxPenalty := 1
  discountFactor := 1

private def witnessSched : TenderSchedule Unit Unit Unit where
  tender := fun _ _ _ ↦ 1
  commitment := fun _ _ _ _ ↦ 2
  delivery := fun _ _ _ ↦ 2
  produces := fun _ _ ↦ 1
  hasCommitment := fun _ _ _ ↦ 1
  extendsCap := fun _ _ ↦ 0
  inventory := fun _ t ↦ if t = 0 then 0 else 1
  vaccinated := fun _ _ ↦ 1
  unvaccinated := fun _ _ ↦ 0

private def tightWitnessBounds : McCormickBounds Unit Unit where
  wLower := 0
  wUpper := 1
  xLower := 0
  xUpper := fun _ _ _ _ ↦ 1

private lemma witnessNet_vaccineProducers :
    witnessNet.vaccineProducers () = ({()} : Finset Unit) := by
  rw [SupplyNetwork.vaccineProducers_def]
  ext p
  simp [witnessNet]

private lemma witnessNet_producerAntigens :
    witnessNet.producerAntigens () = ({()} : Finset Unit) := by
  rw [SupplyNetwork.producerAntigens_def]
  ext a
  simp [witnessNet]

private lemma witnessNet_antigenProducers :
    witnessNet.antigenProducers () = ({()} : Finset Unit) := by
  rw [SupplyNetwork.antigenProducers_def]
  ext p
  simp [witnessNet, SupplyNetwork.producerAntigens_def]

private lemma witnessNet_antigenVaccines :
    witnessNet.antigenVaccines () = ({()} : Finset Unit) := by
  rw [SupplyNetwork.antigenVaccines_def]
  ext v
  simp [witnessNet]

private lemma mem_horizonSet_witness_eq {t : ℕ} (ht : t ∈ horizonSet witnessParams.horizon) :
    t = 1 := by
  rw [mem_horizonSet_iff] at ht
  dsimp only [witnessParams] at ht
  omega

private lemma mem_tenderEndSet_witness_eq {t τ : ℕ}
    (ht : t ∈ horizonSet witnessParams.horizon)
    (hτ : τ ∈ tenderEndSet witnessParams.horizon t) :
    τ = 1 := by
  have ht1 : t = 1 := mem_horizonSet_witness_eq ht
  rw [mem_tenderEndSet_iff_le] at hτ
  dsimp only [witnessParams] at hτ
  omega

private lemma witnessParams_admissible : IsAdmissibleParameters witnessParams := by
  rw [isAdmissibleParameters_def]
  refine ⟨by norm_num [witnessParams], fun _ _ ↦ by norm_num [witnessParams],
    fun _ _ ↦ by norm_num [witnessParams], fun _ _ _ ↦ by norm_num [witnessParams],
    fun _ _ ↦ by norm_num [witnessParams], fun _ ↦ by norm_num [witnessParams],
    fun _ ↦ by norm_num [witnessParams], fun _ _ _ ↦ by norm_num [witnessParams],
    fun _ ↦ by norm_num [witnessParams], fun _ _ ↦ by norm_num [witnessParams],
    by norm_num [witnessParams], fun _ ↦ by norm_num [witnessParams],
    fun _ ↦ by norm_num [witnessParams], by norm_num [witnessParams],
    by norm_num [witnessParams], by norm_num [witnessParams]⟩

private lemma witnessSched_repaired_feasible :
    IsRepairedMINLPFeasible witnessNet witnessParams witnessSched := by
  rw [isRepairedMINLPFeasible_def, meetsInitialState_def, meetsTenderSupply_def,
    meetsNoSameStartOverlap_def, meetsActiveHorizonCoverage_def, meetsPortfolioLinking_def,
    meetsCommitmentCapacity_def, meetsBilinearDeliveryBound_def, meetsPeriodCapacity_def,
    meetsInventoryBalance_def, meetsUnvaxBalance_def, meetsProducerROI_def,
    meetsNonnegativity_def, meetsBinaryIntegrality_def]
  refine ⟨⟨fun _ ↦ rfl, fun _ ↦ rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨⟩ t ht τ hτ
    obtain rfl := mem_horizonSet_witness_eq ht
    obtain rfl := mem_tenderEndSet_witness_eq ht hτ
    simp [witnessNet_antigenProducers, witnessSched]
  · rintro ⟨⟩ t ht τ hτ τ' hτ' hne
    obtain rfl := mem_tenderEndSet_witness_eq ht hτ
    obtain rfl := mem_tenderEndSet_witness_eq ht hτ'
    exact absurd rfl hne
  · rintro ⟨⟩ l hl
    obtain rfl := mem_horizonSet_witness_eq hl
    have hIcc : Finset.Icc (max 1 (1 - 4)) 1 = {1} := rfl
    have hfilt : (tenderEndSet witnessParams.horizon 1).filter (fun τ ↦ 1 ≤ τ) = {1} := by
      ext τ
      rw [Finset.mem_filter, mem_tenderEndSet_iff_le, Finset.mem_singleton]
      dsimp only [witnessParams]
      omega
    rw [hIcc, Finset.sum_singleton, hfilt, Finset.sum_singleton]
    norm_num [witnessSched]
  · rintro ⟨⟩ t ht τ hτ
    simp [witnessNet_producerAntigens, witnessSched]
  · rintro ⟨⟩ t ht τ hτ
    obtain rfl := mem_horizonSet_witness_eq ht
    obtain rfl := mem_tenderEndSet_witness_eq ht hτ
    simp [witnessNet, effectiveCapacity_def, witnessParams, witnessSched]
  · rintro ⟨⟩ ⟨⟩ _ t ht τ hτ
    obtain rfl := mem_horizonSet_witness_eq ht
    obtain rfl := mem_tenderEndSet_witness_eq ht hτ
    norm_num [witnessSched]
  · rintro ⟨⟩ t ht
    obtain rfl := mem_horizonSet_witness_eq ht
    simp [witnessNet, effectiveCapacity_def, witnessParams, witnessSched]
  · rintro ⟨⟩ t ht
    obtain rfl := mem_horizonSet_witness_eq ht
    simp [witnessNet_vaccineProducers, witnessSched]
    norm_num
  · rintro ⟨⟩ t ht
    obtain rfl := mem_horizonSet_witness_eq ht
    simp [witnessNet_antigenVaccines, witnessParams, witnessSched]
  · rintro ⟨⟩ t ht
    simp [witnessNet, witnessParams, witnessSched]
  · refine ⟨fun ⟨⟩ ⟨⟩ _ t _ ↦ ⟨fun τ _ ↦ by norm_num [witnessSched], by norm_num [witnessSched]⟩,
      fun ⟨⟩ t _ ↦ ⟨?_, by norm_num [witnessSched]⟩, fun ⟨⟩ t _ ↦ by norm_num [witnessSched]⟩
    dsimp only [witnessSched]
    split_ifs <;> norm_num
  · refine ⟨fun _ _ _ _ _ ↦ Optimization.isBinary_one,
      fun _ _ _ _ _ ↦ Optimization.isBinary_one,
      fun _ _ _ ↦ ⟨Optimization.isBinary_one, Optimization.isBinary_zero⟩⟩

private lemma witnessSched_feasible : IsMINLPFeasible witnessNet witnessParams witnessSched := by
  have hrep := witnessSched_repaired_feasible
  rw [isRepairedMINLPFeasible_def] at hrep
  rw [isMINLPFeasible_def]
  refine ⟨hrep.1, hrep.2.1, hrep.2.2.1, ?_, hrep.2.2.2.2.1, hrep.2.2.2.2.2.1,
    hrep.2.2.2.2.2.2.1, hrep.2.2.2.2.2.2.2.1, hrep.2.2.2.2.2.2.2.2.1,
    hrep.2.2.2.2.2.2.2.2.2.1, hrep.2.2.2.2.2.2.2.2.2.2.1,
    hrep.2.2.2.2.2.2.2.2.2.2.2.1, hrep.2.2.2.2.2.2.2.2.2.2.2.2⟩
  rw [meetsHorizonCoverage_def]
  rintro ⟨⟩ l hl
  obtain rfl := mem_horizonSet_witness_eq hl
  have hIcc : Finset.Icc (max 1 (1 - 4)) 1 = {1} := rfl
  have hend : tenderEndSet witnessParams.horizon 1 = {1} := by
    ext τ
    rw [mem_tenderEndSet_iff_le, Finset.mem_singleton]
    dsimp only [witnessParams]
    omega
  rw [hIcc, Finset.sum_singleton, hend, Finset.sum_singleton]
  norm_num [witnessSched]

/-- Tightness sharpness witness: there exist a supply network, admissible parameters, and a
repaired-MINLP-feasible (hence MINLP-feasible) schedule `sched` that is admitted under
`canonicalMcCormickBounds params` yet excluded from McCormick MILP feasibility when `xUpper` is
set strictly below the required cumulative delivery (`1 < 2`). -/
theorem exists_minlpFeasible_excluded_by_tight_xUpper :
    ∃ (net : SupplyNetwork Unit Unit Unit) (params : TenderParameters Unit Unit Unit)
      (sched : TenderSchedule Unit Unit Unit) (bounds : McCormickBounds Unit Unit),
      IsAdmissibleParameters params ∧
      IsRepairedMINLPFeasible net params sched ∧
      IsMINLPFeasible net params sched ∧
      IsMILPFeasible net params (canonicalMcCormickBounds params) sched.toMILP ∧
      (∀ p, ∀ t ∈ horizonSet params.horizon, ∀ τ ∈ tenderEndSet params.horizon t,
        bounds.wLower p t τ = 0 ∧ bounds.wUpper p t τ = 1) ∧
      bounds.xUpper () () 1 1 < ∑ l ∈ Finset.Icc 1 1, sched.delivery () () l ∧
      ¬ ∃ msched : McCormickSchedule Unit Unit Unit,
        msched.base = sched ∧ IsMILPFeasible net params bounds msched := by
  refine ⟨witnessNet, witnessParams, witnessSched, tightWitnessBounds,
    witnessParams_admissible, witnessSched_repaired_feasible, witnessSched_feasible,
    (isMINLPFeasible_iff_isMILPFeasible_toMILP witnessParams_admissible witnessSched).mp
      witnessSched_feasible,
    fun _ _ _ _ _ ↦ ⟨rfl, rfl⟩, ?_, ?_⟩
  · simp [tightWitnessBounds, witnessSched]
  · rintro ⟨msched, hbase, hmfeas⟩
    have hp : (() : Unit) ∈ witnessNet.vaccineProducers () := by
      simp [witnessNet_vaccineProducers]
    have ht : 1 ∈ horizonSet witnessParams.horizon := by
      rw [mem_horizonSet_iff]
      simp [witnessParams]
    have hτ : 1 ∈ tenderEndSet witnessParams.horizon 1 := self_mem_tenderEndSet ht
    have hlt : tightWitnessBounds.xUpper () () 1 1 <
        ∑ l ∈ Finset.Icc 1 1, msched.base.delivery () () l := by
      rw [hbase]
      simp [tightWitnessBounds, witnessSched]
    exact not_isMILPFeasible_of_xUpper_lt hp ht hτ rfl rfl hlt hmfeas

end Sharpness

end Papers.arxiv_2403_07755
