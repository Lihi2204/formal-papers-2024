/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Bobbia, Matthias Picard, "Active
   Learning for Regression based on Wasserstein distance and GroupSort Neural Networks",
   arXiv:2403.15108 (v1), https://arxiv.org/abs/2403.15108v1. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2403_15108/README.md.
-/

public import PaperLib.Analysis.Approximation.GroupSortNetwork.Approximation
public import PaperLib.Analysis.Approximation.GroupSortNetwork.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2403_15108.Framework
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein

/-!
# GroupSort Neural Networks, Wasserstein Duality, and Complexity Bounds

Formalization of `WAR.tex` (`arXiv:2403.15108v1`, §3
`\label{sec:GS_NN}`): concrete GroupSort evaluation on the paper's 15-element example,
Kantorovich--Rubinstein duality over $\mathrm{GS}_2$ (`GroupSortNetwork.GS 2 d`), the $d = 1$
equivalence and $d \ge 2$ $\ell_1$ obstruction for Proposition 2, and Proposition 3
error-splitting and size/depth complexity bounds, under standard Lean axioms.

## Main declarations & source correspondence (`Papers.arxiv_2403_15108`, `WAR.tex`)
* §3 (`WAR.tex:295-303`) — `groupSort_three_running_example_15`.
* §3.1 Defs. 2–3 & Assumption 1 (`WAR.tex:308-338`) — imported
  directly from `PaperLib.Analysis.Approximation.GroupSortNetwork.Defs`
  (`GroupSortNetwork.block`, `GroupSortNetwork.groupSort`, `Matrix.maxRowL1Norm`,
  `Matrix.maxRowEuclideanNorm`, `GroupSortNetwork.GroupSortNet`, `GroupSortNetwork.GS`,
  `GroupSortNetwork.GSNet`, `GroupSortNetwork.lipschitzWith_of_mem_GS`,
  `GroupSortNetwork.GS_closed_neg`).
* §3.1 Prop. 2 (`WAR.tex:340-365`) — `potentialDiff`, `supNormOn`,
  `potentialDiff_lipschitz_bound`, `potentialDiff_lipschitz_supNormOn`,
  `prop2_wassersteinEDist_ne_top`, `prop2_wassersteinEDist_eq_iSup_groupSort2`,
  `prop2_wasserstein_toReal_eq_sSup_groupSort2`, `piLpOneEquivEuclideanFinOne`,
  `prop2_wasserstein_groupSort2_l1_dim1`, `prop2_wasserstein_toReal_groupSort2_l1_dim1`,
  `not_prop2_wasserstein_groupSort2_l1`.
* §3.2 Prop. 3 (`WAR.tex:375-408`) —
  `exists_oneLipschitz_potential_within`, `wasserstein_approx_error_splitting`,
  `groupSort2_wasserstein_approx_bounds`.

## Formalization Notes
* Prop. 2 (`WAR.tex:341`) assumes the $\ell_1$ metric on
  $\mathbb{R}^d$; this holds for $d = 1$ (`prop2_wasserstein_groupSort2_l1_dim1`) but fails for
  all $d \ge 2$ (`not_prop2_wasserstein_groupSort2_l1`), since $\mathrm{GS}_2$ has first-layer
  Euclidean constraint $\|V_1\|_{2,\infty} \le 1$. On `EuclideanSpace ℝ (Fin d)`
  (`prop2_wasserstein_toReal_eq_sSup_groupSort2`), duality holds in every dimension.
* In the proof of Prop. 3 (`WAR.tex:391`, `407`), the integral difference omits a sign flip and
  the closing sentence swaps size and depth; the statement (`WAR.tex:382-383`) is formalized
  with its exact quantifier order (`∃ φ* ∈ GS₂, ∀ δ ∈ (0, ε)`).
-/

public section

noncomputable section

open Filter GroupSortNetwork MeasureTheory Metric Set
open scoped ENNReal NNReal Matrix RealInnerProductSpace

namespace Papers.arxiv_2403_15108

/-! ### 1. Concrete GroupSort Running Example -/

section ActivationExample

private lemma groupSort_eval_idx_of_perm {k n : ℕ} (hk : 0 < k) (hdvd : k ∣ n)
    (x : Fin n → ℝ) (b : Fin (n / k)) (σ : Equiv.Perm (Fin k))
    (hσ : Antitone (block k hdvd x b ∘ σ)) (r : Fin k) (i : Fin n)
    (hlt : b.1 * k + r.1 < n) (hi : i = ⟨b.1 * k + r.1, hlt⟩) {val : ℝ}
    (hval : block k hdvd x b (σ r) = val) :
    groupSort k x i = val := by
  subst hi
  have h1 := congrFun (groupSort_block_eq hk hdvd x b) r
  have h2 := congrFun
    (Tuple.unique_antitone (Tuple.antitone_sortDesc (block k hdvd x b)) hσ) r
  dsimp only [Function.comp_apply] at h1 h2
  rw [block_apply] at h1
  rw [h1, h2]
  exact hval

/-- Concrete evaluation of `groupSort 3` on a `15`-element vector partitioned into five `3`-element
blocks. -/
theorem groupSort_three_running_example_15 :
    groupSort 3 ![9, 6, 10, 8, 6, 10, 7, 9, 5, 9, 6, 4, 5, 8, 8] =
      ![10, 9, 6, 10, 8, 6, 9, 7, 5, 9, 6, 4, 8, 8, 5] := by
  let x : Fin 15 → ℝ := ![9, 6, 10, 8, 6, 10, 7, 9, 5, 9, 6, 4, 5, 8, 8]
  let cyc201 : Equiv.Perm (Fin 3) :=
    { toFun := ![2, 0, 1]
      invFun := ![1, 2, 0]
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  let cyc120 : Equiv.Perm (Fin 3) :=
    { toFun := ![1, 2, 0]
      invFun := ![2, 0, 1]
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  let sw01 : Equiv.Perm (Fin 3) :=
    { toFun := ![1, 0, 2]
      invFun := ![1, 0, 2]
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  have hk : (0 : ℕ) < 3 := by decide
  have hdvd : 3 ∣ 15 := ⟨5, rfl⟩
  have hb0 : block 3 hdvd x 0 = ![9, 6, 10] := by funext j; fin_cases j <;> simp [x]
  have hb1 : block 3 hdvd x 1 = ![8, 6, 10] := by funext j; fin_cases j <;> simp [x]
  have hb2 : block 3 hdvd x 2 = ![7, 9, 5] := by funext j; fin_cases j <;> simp [x]
  have hb3 : block 3 hdvd x 3 = ![9, 6, 4] := by funext j; fin_cases j <;> simp [x]
  have hb4 : block 3 hdvd x 4 = ![5, 8, 8] := by funext j; fin_cases j <;> simp [x]
  have h0 : Antitone (block 3 hdvd x 0 ∘ cyc201) := by
    rw [hb0]; intro i j hij; fin_cases i <;> fin_cases j <;>
      simp [cyc201] at hij ⊢ <;> norm_num at hij ⊢
  have h1 : Antitone (block 3 hdvd x 1 ∘ cyc201) := by
    rw [hb1]; intro i j hij; fin_cases i <;> fin_cases j <;>
      simp [cyc201] at hij ⊢ <;> norm_num at hij ⊢
  have h2 : Antitone (block 3 hdvd x 2 ∘ sw01) := by
    rw [hb2]; intro i j hij; fin_cases i <;> fin_cases j <;>
      simp [sw01] at hij ⊢ <;> norm_num at hij ⊢
  have h3 : Antitone (block 3 hdvd x 3 ∘ Equiv.refl (Fin 3)) := by
    rw [hb3]; intro i j hij; fin_cases i <;> fin_cases j <;>
      simp at hij ⊢ <;> norm_num at hij ⊢
  have h4 : Antitone (block 3 hdvd x 4 ∘ cyc120) := by
    rw [hb4]; intro i j hij; fin_cases i <;> fin_cases j <;>
      simp [cyc120] at hij ⊢ <;> norm_num at hij ⊢
  funext i
  fin_cases i
  · exact groupSort_eval_idx_of_perm hk hdvd x 0 cyc201 h0 0 0 (by decide) rfl (by rw [hb0]; rfl)
  · exact groupSort_eval_idx_of_perm hk hdvd x 0 cyc201 h0 1 1 (by decide) rfl (by rw [hb0]; rfl)
  · exact groupSort_eval_idx_of_perm hk hdvd x 0 cyc201 h0 2 2 (by decide) rfl (by rw [hb0]; rfl)
  · exact groupSort_eval_idx_of_perm hk hdvd x 1 cyc201 h1 0 3 (by decide) rfl (by rw [hb1]; rfl)
  · exact groupSort_eval_idx_of_perm hk hdvd x 1 cyc201 h1 1 4 (by decide) rfl (by rw [hb1]; rfl)
  · exact groupSort_eval_idx_of_perm hk hdvd x 1 cyc201 h1 2 5 (by decide) rfl (by rw [hb1]; rfl)
  · exact groupSort_eval_idx_of_perm hk hdvd x 2 sw01 h2 0 6 (by decide) rfl (by rw [hb2]; rfl)
  · exact groupSort_eval_idx_of_perm hk hdvd x 2 sw01 h2 1 7 (by decide) rfl (by rw [hb2]; rfl)
  · exact groupSort_eval_idx_of_perm hk hdvd x 2 sw01 h2 2 8 (by decide) rfl (by rw [hb2]; rfl)
  · exact groupSort_eval_idx_of_perm hk hdvd x 3 (Equiv.refl (Fin 3)) h3 0 9
      (by decide) rfl (by rw [hb3]; rfl)
  · exact groupSort_eval_idx_of_perm hk hdvd x 3 (Equiv.refl (Fin 3)) h3 1 10
      (by decide) rfl (by rw [hb3]; rfl)
  · exact groupSort_eval_idx_of_perm hk hdvd x 3 (Equiv.refl (Fin 3)) h3 2 11
      (by decide) rfl (by rw [hb3]; rfl)
  · exact groupSort_eval_idx_of_perm hk hdvd x 4 cyc120 h4 0 12 (by decide) rfl (by rw [hb4]; rfl)
  · exact groupSort_eval_idx_of_perm hk hdvd x 4 cyc120 h4 1 13 (by decide) rfl (by rw [hb4]; rfl)
  · exact groupSort_eval_idx_of_perm hk hdvd x 4 cyc120 h4 2 14 (by decide) rfl (by rw [hb4]; rfl)

end ActivationExample

/-! ### 2. Kantorovich--Rubinstein Duality over `GS 2 d` -/

section Proposition2

/-- Linear functional `Φ(φ) = ∫ φ dP - ∫ φ dQ` on Borel-measurable potentials `φ : E → ℝ`. -/
def potentialDiff {E : Type*} [MeasurableSpace E] (P Q : Measure E) (φ : E → ℝ) : ℝ :=
  ∫ x, φ x ∂P - ∫ x, φ x ∂Q

/-- Definitional equation for `potentialDiff`. -/
theorem potentialDiff_def {E : Type*} [MeasurableSpace E] (P Q : Measure E) (φ : E → ℝ) :
    potentialDiff P Q φ = ∫ x, φ x ∂P - ∫ x, φ x ∂Q := by rfl

@[simp] theorem potentialDiff_zero {E : Type*} [MeasurableSpace E] (P Q : Measure E) :
    potentialDiff P Q 0 = 0 := by simp [potentialDiff_def]

@[simp] theorem potentialDiff_neg {E : Type*} [MeasurableSpace E] (P Q : Measure E) (φ : E → ℝ) :
    potentialDiff P Q (-φ) = -potentialDiff P Q φ := by
  simp only [potentialDiff_def, Pi.neg_apply, integral_neg]; ring

/-- Uniform supremum norm `sup_{x ∈ X} |g x|` on a subset `X`. -/
def supNormOn {E : Type*} (X : Set E) (g : E → ℝ) : ℝ := sSup ((fun x ↦ |g x|) '' X)

/-- Definitional equation for `supNormOn`. -/
theorem supNormOn_def {E : Type*} (X : Set E) (g : E → ℝ) :
    supNormOn X g = sSup ((fun x ↦ |g x|) '' X) := by rfl

private lemma nonempty_of_compl_eq_zero {E : Type*} [MeasurableSpace E] {X : Set E}
    {P : Measure E} [IsProbabilityMeasure P] (hP : P Xᶜ = 0) : X.Nonempty := by
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.compl_empty] at hP
  simp at hP

/-- On a compact set `X`, any continuous `g : E → ℝ` satisfies `|g x| ≤ supNormOn X g` for
`x ∈ X`. -/
theorem abs_le_supNormOn_of_isCompact {E : Type*} [TopologicalSpace E] {X : Set E}
    (hX : IsCompact X) {g : E → ℝ} (hg : Continuous g) {x : E} (hx : x ∈ X) :
    |g x| ≤ supNormOn X g := by
  rw [supNormOn_def]; exact le_csSup (hX.image hg.abs).bddAbove ⟨x, hx, rfl⟩

/-- On a nonempty set `X`, if `|g x| ≤ M` for all `x ∈ X`, then `supNormOn X g ≤ M`. -/
theorem supNormOn_le_of_forall {E : Type*} {X : Set E} (hX : X.Nonempty) {g : E → ℝ} {M : ℝ}
    (hM : ∀ x ∈ X, |g x| ≤ M) : supNormOn X g ≤ M := by
  rw [supNormOn_def]
  refine csSup_le (hX.image _) ?_
  rintro _ ⟨x, hx, rfl⟩
  exact hM x hx

/-- Uniform Lipschitz bound on `potentialDiff`: if `|φ₁ x - φ₂ x| ≤ M` on the compact support
`X` of probability measures `P, Q`, then `|potentialDiff P Q φ₁ - potentialDiff P Q φ₂| ≤ 2 * M`. -/
theorem potentialDiff_lipschitz_bound {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    [BorelSpace E] {X : Set E} (hX : IsCompact X) {P Q : Measure E} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hP : P Xᶜ = 0) (hQ : Q Xᶜ = 0) {φ₁ φ₂ : E → ℝ}
    (hφ₁ : LipschitzWith 1 φ₁) (hφ₂ : LipschitzWith 1 φ₂) {M : ℝ}
    (hM : ∀ x ∈ X, |φ₁ x - φ₂ x| ≤ M) :
    |potentialDiff P Q φ₁ - potentialDiff P Q φ₂| ≤ 2 * M := by
  obtain ⟨x₀, _⟩ := nonempty_of_compl_eq_zero hP
  have hPm : TauCeti.HasFiniteMoment 1 P :=
    TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded x₀ hX.isBounded (ae_iff.mpr hP)
  have hQm : TauCeti.HasFiniteMoment 1 Q :=
    TauCeti.hasFiniteMoment_of_ae_mem_of_isBounded x₀ hX.isBounded (ae_iff.mpr hQ)
  have hint_diff (R : Measure E) [IsProbabilityMeasure R] (hRm : TauCeti.HasFiniteMoment 1 R)
      (hR : R Xᶜ = 0) : |∫ x, φ₁ x ∂R - ∫ x, φ₂ x ∂R| ≤ M := by
    have h1i := hRm.integrable_of_lipschitzWith hφ₁
    have h2i := hRm.integrable_of_lipschitzWith hφ₂
    rw [← integral_sub h1i h2i]
    calc |∫ x, (φ₁ x - φ₂ x) ∂R| ≤ ∫ x, |φ₁ x - φ₂ x| ∂R := abs_integral_le_integral_abs
      _ ≤ ∫ _x, M ∂R := integral_mono_ae (h1i.sub h2i).abs (integrable_const M)
          (by filter_upwards [ae_iff.mpr hR] with x hx; exact hM x hx)
      _ = M := by simp
  rw [potentialDiff_def, potentialDiff_def]
  calc |(∫ x, φ₁ x ∂P - ∫ x, φ₁ x ∂Q) - (∫ x, φ₂ x ∂P - ∫ x, φ₂ x ∂Q)|
      = |(∫ x, φ₁ x ∂P - ∫ x, φ₂ x ∂P) - (∫ x, φ₁ x ∂Q - ∫ x, φ₂ x ∂Q)| := by ring_nf
    _ ≤ |∫ x, φ₁ x ∂P - ∫ x, φ₂ x ∂P| + |∫ x, φ₁ x ∂Q - ∫ x, φ₂ x ∂Q| := abs_sub _ _
    _ ≤ M + M := add_le_add (hint_diff P hPm hP) (hint_diff Q hQm hQ)
    _ = 2 * M := by ring

/-- Explicit `2`-Lipschitz continuity of `potentialDiff P Q` with respect to `supNormOn X` for
`1`-Lipschitz potentials on a compact support `X`. -/
theorem potentialDiff_lipschitz_supNormOn {E : Type*} [PseudoMetricSpace E] [MeasurableSpace E]
    [BorelSpace E] {X : Set E} (hX : IsCompact X) {P Q : Measure E} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hP : P Xᶜ = 0) (hQ : Q Xᶜ = 0) {φ₁ φ₂ : E → ℝ}
    (hφ₁ : LipschitzWith 1 φ₁) (hφ₂ : LipschitzWith 1 φ₂) :
    |potentialDiff P Q φ₁ - potentialDiff P Q φ₂| ≤ 2 * supNormOn X (φ₁ - φ₂) :=
  potentialDiff_lipschitz_bound hX hP hQ hφ₁ hφ₂ fun _ hx ↦
    abs_le_supNormOn_of_isCompact hX (hφ₁.continuous.sub hφ₂.continuous) hx

/-- Finiteness of `TauCeti.wassersteinEDist 1 P Q` for compactly supported probability measures on
`EuclideanSpace ℝ (Fin d)`. -/
theorem prop2_wassersteinEDist_ne_top {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))}
    (hX : IsCompact X) {P Q : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hP : P Xᶜ = 0) (hQ : Q Xᶜ = 0) :
    TauCeti.wassersteinEDist 1 P Q ≠ ⊤ :=
  (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment measurable_edist
    (hasFiniteMoment_one_of_isCompact_support hX hP)).mp
    (hasFiniteMoment_one_of_isCompact_support hX hQ)

/-- Existence of a `1`-Lipschitz potential `φ₀` within any `δ > 0` of
`(TauCeti.wassersteinEDist 1 P Q).toReal` for compactly supported probability measures `P, Q`. -/
theorem exists_oneLipschitz_potential_within {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))}
    (hX : IsCompact X) {P Q : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hP : P Xᶜ = 0) (hQ : Q Xᶜ = 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ φ₀ : EuclideanSpace ℝ (Fin d) → ℝ, LipschitzWith 1 φ₀ ∧
      |(TauCeti.wassersteinEDist 1 P Q).toReal - potentialDiff P Q φ₀| ≤ δ := by
  have hPm := hasFiniteMoment_one_of_isCompact_support hX hP
  have hQm := hasFiniteMoment_one_of_isCompact_support hX hQ
  have hW_ne_top := prop2_wassersteinEDist_ne_top hX hP hQ
  simp only [potentialDiff_def]
  by_cases hWδ : (TauCeti.wassersteinEDist 1 P Q).toReal ≤ δ
  · refine ⟨0, (LipschitzWith.const 0).weaken (by simp), ?_⟩
    simpa [abs_of_nonneg ENNReal.toReal_nonneg] using hWδ
  · have hlt : 0 < (TauCeti.wassersteinEDist 1 P Q).toReal - δ := by linarith
    have hW_lt : ENNReal.ofReal ((TauCeti.wassersteinEDist 1 P Q).toReal - δ) <
        TauCeti.wassersteinEDist 1 P Q :=
      (ENNReal.ofReal_lt_iff_lt_toReal hlt.le hW_ne_top).mpr (by linarith)
    nth_rw 2 [TauCeti.wassersteinEDist_one_eq_iSup hPm hQm] at hW_lt
    rw [lt_iSup_iff] at hW_lt; obtain ⟨φ₀, hφ₀⟩ := hW_lt
    rw [lt_iSup_iff] at hφ₀; obtain ⟨hφ₀lip, hφ₀val⟩ := hφ₀
    have hlo := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hlt.le).mp hφ₀val
    have hhi : ∫ x, φ₀ x ∂P - ∫ x, φ₀ x ∂Q ≤ (TauCeti.wassersteinEDist 1 P Q).toReal :=
      (ENNReal.ofReal_le_iff_le_toReal hW_ne_top).mp
        (TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hφ₀lip
          (hPm.integrable_of_lipschitzWith hφ₀lip) (hQm.integrable_of_lipschitzWith hφ₀lip))
    exact ⟨φ₀, hφ₀lip, abs_le.mpr ⟨by linarith, by linarith⟩⟩

/-- Kantorovich--Rubinstein representation of `TauCeti.wassersteinEDist 1 P Q` in `ℝ≥0∞` as a
supremum over `GSNet 2 d` for compactly supported probability measures on
`EuclideanSpace ℝ (Fin d)` (both signed and absolute-value forms). -/
theorem prop2_wassersteinEDist_eq_iSup_groupSort2 {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))}
    (hX : IsCompact X) {P Q : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hP : P Xᶜ = 0) (hQ : Q Xᶜ = 0) :
    TauCeti.wassersteinEDist 1 P Q =
        (⨆ net : GSNet 2 d, ENNReal.ofReal (potentialDiff P Q net.1.evalEuclidean)) ∧
      TauCeti.wassersteinEDist 1 P Q =
        ⨆ net : GSNet 2 d, ENNReal.ofReal |potentialDiff P Q net.1.evalEuclidean| := by
  have hX_ne : X.Nonempty := nonempty_of_compl_eq_zero hP
  have hPm := hasFiniteMoment_one_of_isCompact_support hX hP
  have hQm := hasFiniteMoment_one_of_isCompact_support hX hQ
  have hW_ne_top := prop2_wassersteinEDist_ne_top hX hP hQ
  have hmem_le : ∀ φ ∈ GS 2 d,
      ENNReal.ofReal (potentialDiff P Q φ) ≤ TauCeti.wassersteinEDist 1 P Q := by
    intro φ hφ
    have hlip := lipschitzWith_of_mem_GS hφ
    rw [potentialDiff_def]
    exact TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hlip
      (hPm.integrable_of_lipschitzWith hlip) (hQm.integrable_of_lipschitzWith hlip)
  have hsigned_le :
      (⨆ net : GSNet 2 d, ENNReal.ofReal (potentialDiff P Q net.1.evalEuclidean)) ≤
        TauCeti.wassersteinEDist 1 P Q := by
    refine iSup_le fun net ↦ hmem_le net.1.evalEuclidean ?_
    obtain ⟨Knet, hKnet, hnb⟩ := net.2
    exact mem_GS_iff.mpr ⟨Knet, hKnet, net.1, hnb, rfl⟩
  have habs_le :
      (⨆ net : GSNet 2 d, ENNReal.ofReal |potentialDiff P Q net.1.evalEuclidean|) ≤
        TauCeti.wassersteinEDist 1 P Q := by
    refine iSup_le fun net ↦ ?_
    obtain ⟨Knet, hKnet, hnb⟩ := net.2
    have hφ : net.1.evalEuclidean ∈ GS 2 d := mem_GS_iff.mpr ⟨Knet, hKnet, net.1, hnb, rfl⟩
    rcases le_total 0 (potentialDiff P Q net.1.evalEuclidean) with h0 | h0
    · simpa [abs_of_nonneg h0] using hmem_le net.1.evalEuclidean hφ
    · rw [abs_of_nonpos h0, ← potentialDiff_neg]
      exact hmem_le (-net.1.evalEuclidean) (GS_closed_neg hφ)
  have hle_signed :
      TauCeti.wassersteinEDist 1 P Q ≤
        ⨆ net : GSNet 2 d, ENNReal.ofReal (potentialDiff P Q net.1.evalEuclidean) := by
    refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
    have hr_lt : (r : ℝ) < (TauCeti.wassersteinEDist 1 P Q).toReal :=
      (ENNReal.ofReal_lt_iff_lt_toReal r.2 hW_ne_top).mp (by simpa using hr)
    let ε : ℝ := (TauCeti.wassersteinEDist 1 P Q).toReal - (r : ℝ)
    have hε : 0 < ε := sub_pos.mpr hr_lt
    obtain ⟨φ₀, hφ₀, hφ₀_bd⟩ := exists_oneLipschitz_potential_within hX hP hQ (half_pos hε)
    obtain ⟨φStar, hφStar_mem, hφStar_unif⟩ :=
      exists_groupSort2_approx_compact hX hφ₀ (by positivity : 0 < ε / 4)
    obtain ⟨Knet, hKnet, net, hnb, heq⟩ := mem_GS_iff.mp hφStar_mem
    have hnet_lip : LipschitzWith 1 net.evalEuclidean := by
      rw [heq]; exact lipschitzWith_of_mem_GS hφStar_mem
    have hsup_le : supNormOn X (φ₀ - net.evalEuclidean) ≤ ε / 4 := by
      refine supNormOn_le_of_forall hX_ne fun x hx ↦ ?_
      rw [Pi.sub_apply, abs_sub_comm, heq]
      exact (hφStar_unif x hx).le
    have hdiff_bd := potentialDiff_lipschitz_supNormOn hX hP hQ hφ₀ hnet_lip
    have herr_tot : |(TauCeti.wassersteinEDist 1 P Q).toReal -
        potentialDiff P Q net.evalEuclidean| ≤ ε := by
      have hsplit : (TauCeti.wassersteinEDist 1 P Q).toReal - potentialDiff P Q net.evalEuclidean =
          ((TauCeti.wassersteinEDist 1 P Q).toReal - potentialDiff P Q φ₀) +
            (potentialDiff P Q φ₀ - potentialDiff P Q net.evalEuclidean) := by ring
      rw [hsplit]
      exact (abs_add_le _ _).trans (by linarith)
    have hr_le_pot : (r : ℝ) ≤ potentialDiff P Q net.evalEuclidean := by
      linarith [(abs_le.mp herr_tot).2]
    let gnet : GSNet 2 d := ⟨net, Knet, hKnet, hnb⟩
    have hiSup_ge : ENNReal.ofReal (potentialDiff P Q gnet.1.evalEuclidean) ≤
        ⨆ m : GSNet 2 d, ENNReal.ofReal (potentialDiff P Q m.1.evalEuclidean) :=
      le_iSup (fun m : GSNet 2 d ↦ ENNReal.ofReal (potentialDiff P Q m.1.evalEuclidean)) gnet
    exact ENNReal.ofReal_coe_nnreal.symm.trans_le
      ((ENNReal.ofReal_le_ofReal hr_le_pot).trans hiSup_ge)
  have hsigned_le_abs :
      (⨆ net : GSNet 2 d, ENNReal.ofReal (potentialDiff P Q net.1.evalEuclidean)) ≤
        ⨆ net : GSNet 2 d, ENNReal.ofReal |potentialDiff P Q net.1.evalEuclidean| :=
    iSup_mono fun net ↦ ENNReal.ofReal_le_ofReal (le_abs_self _)
  exact ⟨le_antisymm hle_signed hsigned_le,
    le_antisymm (hle_signed.trans hsigned_le_abs) habs_le⟩

/-- Real-valued Kantorovich--Rubinstein representation of `(TauCeti.wassersteinEDist 1 P Q).toReal`
over `GS 2 d` for compactly supported probability measures on `EuclideanSpace ℝ (Fin d)`. -/
theorem prop2_wasserstein_toReal_eq_sSup_groupSort2 {d : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin d))} (hX : IsCompact X)
    {P Q : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hP : P Xᶜ = 0) (hQ : Q Xᶜ = 0) :
    (TauCeti.wassersteinEDist 1 P Q).toReal = sSup (potentialDiff P Q '' GS 2 d) ∧
      (TauCeti.wassersteinEDist 1 P Q).toReal =
        sSup ((fun φ ↦ |potentialDiff P Q φ|) '' GS 2 d) := by
  have hPm := hasFiniteMoment_one_of_isCompact_support hX hP
  have hQm := hasFiniteMoment_one_of_isCompact_support hX hQ
  have hW_ne_top := prop2_wassersteinEDist_ne_top hX hP hQ
  obtain ⟨hED_signed, _⟩ := prop2_wassersteinEDist_eq_iSup_groupSort2 hX hP hQ
  have hmem_le_real : ∀ φ ∈ GS 2 d,
      potentialDiff P Q φ ≤ (TauCeti.wassersteinEDist 1 P Q).toReal := by
    intro φ hφ
    have hlip := lipschitzWith_of_mem_GS hφ
    refine (ENNReal.ofReal_le_iff_le_toReal hW_ne_top).mp ?_
    rw [potentialDiff_def]
    exact TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hlip
      (hPm.integrable_of_lipschitzWith hlip) (hQm.integrable_of_lipschitzWith hlip)
  let S₁ := potentialDiff P Q '' GS 2 d
  let S₂ := (fun φ ↦ |potentialDiff P Q φ|) '' GS 2 d
  have hS₁_ne : S₁.Nonempty := ⟨0, 0, zero_mem_GS 2 d, potentialDiff_zero P Q⟩
  have hS₂_ne : S₂.Nonempty := ⟨0, 0, zero_mem_GS 2 d, by simp⟩
  have hS₁_bdd : BddAbove S₁ :=
    ⟨(TauCeti.wassersteinEDist 1 P Q).toReal, fun _ ⟨φ, hφ, h⟩ ↦ h ▸ hmem_le_real φ hφ⟩
  have hS₂_ub : ∀ y ∈ S₂, y ≤ (TauCeti.wassersteinEDist 1 P Q).toReal := by
    rintro _ ⟨φ, hφ, rfl⟩
    dsimp only
    rcases le_total 0 (potentialDiff P Q φ) with h0 | h0
    · rw [abs_of_nonneg h0]; exact hmem_le_real φ hφ
    · rw [abs_of_nonpos h0, ← potentialDiff_neg]
      exact hmem_le_real (-φ) (GS_closed_neg hφ)
  have hS₂_bdd : BddAbove S₂ := ⟨(TauCeti.wassersteinEDist 1 P Q).toReal, hS₂_ub⟩
  have hle_sSup₁ : (TauCeti.wassersteinEDist 1 P Q).toReal ≤ sSup S₁ := by
    by_contra! hlt
    let r : ℝ := (sSup S₁ + (TauCeti.wassersteinEDist 1 P Q).toReal) / 2
    have h0_mem : (0 : ℝ) ∈ S₁ := ⟨0, zero_mem_GS 2 d, potentialDiff_zero P Q⟩
    have hs_nonneg : 0 ≤ sSup S₁ := le_csSup hS₁_bdd h0_mem
    have hr_pos : 0 < r := by dsimp only [r]; linarith
    have hsr : sSup S₁ < r := by dsimp only [r]; linarith
    have hr_lt : r < (TauCeti.wassersteinEDist 1 P Q).toReal := by dsimp only [r]; linarith
    have hW_lt : ENNReal.ofReal r < TauCeti.wassersteinEDist 1 P Q :=
      (ENNReal.ofReal_lt_iff_lt_toReal hr_pos.le hW_ne_top).mpr hr_lt
    rw [hED_signed, lt_iSup_iff] at hW_lt
    obtain ⟨net, hnet_lt⟩ := hW_lt
    obtain ⟨Knet, hKnet, hnb⟩ := net.2
    have hφ_mem : net.1.evalEuclidean ∈ GS 2 d := mem_GS_iff.mpr ⟨Knet, hKnet, net.1, hnb, rfl⟩
    have hr_lt_pot : r < potentialDiff P Q net.1.evalEuclidean :=
      (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr_pos.le).mp hnet_lt
    exact not_le_of_gt (hsr.trans hr_lt_pot) (le_csSup hS₁_bdd ⟨net.1.evalEuclidean, hφ_mem, rfl⟩)
  have hsSup₁_eq : (TauCeti.wassersteinEDist 1 P Q).toReal = sSup S₁ :=
    le_antisymm hle_sSup₁ (csSup_le hS₁_ne fun _ ⟨φ, hφ, h⟩ ↦ h ▸ hmem_le_real φ hφ)
  have hsSup₁_le_sSup₂ : sSup S₁ ≤ sSup S₂ := by
    refine csSup_le hS₁_ne ?_
    rintro _ ⟨φ, hφ, rfl⟩
    exact (le_abs_self _).trans (le_csSup hS₂_bdd ⟨φ, hφ, rfl⟩)
  exact ⟨hsSup₁_eq, le_antisymm (hsSup₁_eq.trans_le hsSup₁_le_sSup₂) (csSup_le hS₂_ne hS₂_ub)⟩

/-- Linear isometric equivalence `PiLp 1 (fun _ : Fin 1 ↦ ℝ) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1)`. -/
def piLpOneEquivEuclideanFinOne :
    PiLp 1 (fun _ : Fin 1 ↦ ℝ) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) where
  toFun x := WithLp.toLp 2 x.ofLp
  invFun y := WithLp.toLp 1 y.ofLp
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' x := by
    rw [EuclideanSpace.norm_eq, PiLp.norm_eq_of_L1, Fin.sum_univ_one, Fin.sum_univ_one,
      Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]; rfl

@[simp] theorem piLpOneEquivEuclideanFinOne_apply (x : PiLp 1 (fun _ : Fin 1 ↦ ℝ)) :
    piLpOneEquivEuclideanFinOne x = WithLp.toLp 2 x.ofLp := by rfl

@[simp] theorem piLpOneEquivEuclideanFinOne_symm_apply (y : EuclideanSpace ℝ (Fin 1)) :
    piLpOneEquivEuclideanFinOne.symm y = WithLp.toLp 1 y.ofLp := by rfl

private lemma prop2_dim1_map_support {X : Set (PiLp 1 (fun _ : Fin 1 ↦ ℝ))} (hX : IsCompact X)
    {P : Measure (PiLp 1 (fun _ : Fin 1 ↦ ℝ))} (hP : P Xᶜ = 0) :
    IsCompact (piLpOneEquivEuclideanFinOne '' X) ∧
      (P.map piLpOneEquivEuclideanFinOne) (piLpOneEquivEuclideanFinOne '' X)ᶜ = 0 := by
  let e := piLpOneEquivEuclideanFinOne
  have hXc : IsCompact (e '' X) := hX.image e.continuous
  refine ⟨hXc, ?_⟩
  rw [Measure.map_apply e.continuous.measurable hXc.measurableSet.compl]
  have hpre : e ⁻¹' (e '' X)ᶜ = Xᶜ := by
    ext x; simp [Set.mem_preimage, Set.mem_compl_iff, e.injective.mem_set_image]
  rw [hpre, hP]

private lemma prop2_dim1_integral_map {P : Measure (PiLp 1 (fun _ : Fin 1 ↦ ℝ))}
    {φ : EuclideanSpace ℝ (Fin 1) → ℝ} (hφ : Continuous φ) :
    ∫ y, φ y ∂(P.map piLpOneEquivEuclideanFinOne) = ∫ x, φ (WithLp.toLp 2 x.ofLp) ∂P := by
  rw [integral_map piLpOneEquivEuclideanFinOne.continuous.aemeasurable hφ.aestronglyMeasurable]
  simp only [piLpOneEquivEuclideanFinOne_apply]

/-- Dimension-`1` `ℓ₁` Kantorovich--Rubinstein representation (`ℝ≥0∞` supremum over `GSNet 2 1`)
for compactly supported probability measures on `PiLp 1 (fun _ : Fin 1 ↦ ℝ)`. -/
theorem prop2_wasserstein_groupSort2_l1_dim1 {X : Set (PiLp 1 (fun _ : Fin 1 ↦ ℝ))}
    (hX : IsCompact X) {P Q : Measure (PiLp 1 (fun _ : Fin 1 ↦ ℝ))} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hP : P Xᶜ = 0) (hQ : Q Xᶜ = 0) :
    TauCeti.wassersteinEDist 1 P Q =
      ⨆ net : GSNet 2 1, ENNReal.ofReal
        (∫ x, net.1.evalEuclidean (WithLp.toLp 2 x.ofLp) ∂P -
          ∫ x, net.1.evalEuclidean (WithLp.toLp 2 x.ofLp) ∂Q) := by
  let e := piLpOneEquivEuclideanFinOne
  obtain ⟨hXc, hPe⟩ := prop2_dim1_map_support hX hP
  obtain ⟨_, hQe⟩ := prop2_dim1_map_support hX hQ
  have heq : TauCeti.wassersteinEDist 1 P Q = TauCeti.wassersteinEDist 1 (P.map e) (Q.map e) :=
    (TauCeti.wassersteinEDist_map_eq e.toHomeomorph.measurableEmbedding e.isometry P Q).symm
  rw [heq, (prop2_wassersteinEDist_eq_iSup_groupSort2 hXc hPe hQe).1]
  refine iSup_congr fun net ↦ ?_
  have hcont := (lipschitzWith_evalEuclidean_of_isNormBounded net.2.choose_spec.2).continuous
  rw [potentialDiff_def, prop2_dim1_integral_map hcont, prop2_dim1_integral_map hcont]

/-- Real-valued dimension-`1` `ℓ₁` Kantorovich--Rubinstein representation over `GS 2 1` for
compactly supported probability measures on `PiLp 1 (fun _ : Fin 1 ↦ ℝ)`. -/
theorem prop2_wasserstein_toReal_groupSort2_l1_dim1 {X : Set (PiLp 1 (fun _ : Fin 1 ↦ ℝ))}
    (hX : IsCompact X) {P Q : Measure (PiLp 1 (fun _ : Fin 1 ↦ ℝ))} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hP : P Xᶜ = 0) (hQ : Q Xᶜ = 0) :
    (TauCeti.wassersteinEDist 1 P Q).toReal =
      sSup ((fun φ : EuclideanSpace ℝ (Fin 1) → ℝ ↦
        ∫ x, φ (WithLp.toLp 2 x.ofLp) ∂P - ∫ x, φ (WithLp.toLp 2 x.ofLp) ∂Q) '' GS 2 1) := by
  let e := piLpOneEquivEuclideanFinOne
  obtain ⟨hXc, hPe⟩ := prop2_dim1_map_support hX hP
  obtain ⟨_, hQe⟩ := prop2_dim1_map_support hX hQ
  have heq : TauCeti.wassersteinEDist 1 P Q = TauCeti.wassersteinEDist 1 (P.map e) (Q.map e) :=
    (TauCeti.wassersteinEDist_map_eq e.toHomeomorph.measurableEmbedding e.isometry P Q).symm
  rw [heq, (prop2_wasserstein_toReal_eq_sSup_groupSort2 hXc hPe hQe).1]
  congr 1; ext r; simp only [Set.mem_image, potentialDiff_def]
  refine ⟨?_, ?_⟩ <;> rintro ⟨φ, hφ, rfl⟩ <;>
    have hcont := (lipschitzWith_of_mem_GS hφ).continuous <;>
    exact ⟨φ, hφ, by rw [prop2_dim1_integral_map hcont, prop2_dim1_integral_map hcont]⟩

/-- Failure of `GS 2 d` Kantorovich--Rubinstein duality under the ambient `ℓ₁` metric on
`PiLp 1 (fun _ : Fin d ↦ ℝ)` for every `d ≥ 2`: for `P₁ = δ_0` and `Q₁ = δ_1` supported on the
compact unit cube `[0, 1]^d`, `W₁(P₁, Q₁) = d > √d` while every `φ ∈ GS 2 d` has potential
difference at most `√d`. -/
theorem not_prop2_wasserstein_groupSort2_l1 {d : ℕ} (hd : 2 ≤ d) :
    let x₀ : PiLp 1 (fun _ : Fin d ↦ ℝ) := 0
    let x₁ : PiLp 1 (fun _ : Fin d ↦ ℝ) := WithLp.toLp 1 (fun _ ↦ (1 : ℝ))
    let P₁ : Measure (PiLp 1 (fun _ : Fin d ↦ ℝ)) := Measure.dirac x₀
    let Q₁ : Measure (PiLp 1 (fun _ : Fin d ↦ ℝ)) := Measure.dirac x₁
    let K₁ : Set (PiLp 1 (fun _ : Fin d ↦ ℝ)) := { x | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1 }
    IsCompact K₁ ∧ P₁ K₁ᶜ = 0 ∧ Q₁ K₁ᶜ = 0 ∧
      TauCeti.wassersteinEDist 1 P₁ Q₁ = (d : ℝ≥0∞) ∧
      (TauCeti.wassersteinEDist 1 P₁ Q₁).toReal = (d : ℝ) ∧
      (∀ φ ∈ GS 2 d,
        ∫ x, φ (WithLp.toLp 2 x.ofLp) ∂P₁ - ∫ x, φ (WithLp.toLp 2 x.ofLp) ∂Q₁ ≤ Real.sqrt d) ∧
      (⨆ net : GSNet 2 d,
        ENNReal.ofReal (∫ x, net.1.evalEuclidean (WithLp.toLp 2 x.ofLp) ∂P₁ -
          ∫ x, net.1.evalEuclidean (WithLp.toLp 2 x.ofLp) ∂Q₁)) <
        TauCeti.wassersteinEDist 1 P₁ Q₁ ∧
      sSup ((fun φ : EuclideanSpace ℝ (Fin d) → ℝ ↦
        ∫ x, φ (WithLp.toLp 2 x.ofLp) ∂P₁ - ∫ x, φ (WithLp.toLp 2 x.ofLp) ∂Q₁) '' GS 2 d) <
        (TauCeti.wassersteinEDist 1 P₁ Q₁).toReal := by
  intro x₀ x₁ P₁ Q₁ K₁
  have hK₁ : IsCompact K₁ := by
    have hcube := isCompact_univ_pi fun _ : Fin d ↦ (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1))
    have himg : (PiLp.continuousLinearEquiv 1 ℝ (fun _ : Fin d ↦ ℝ)).symm ''
        (Set.univ.pi fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1) = K₁ := by
      ext x
      simp only [Set.mem_image, Set.mem_pi, Set.mem_univ, forall_true_left, K₁, Set.mem_ofPred_eq]
      exact ⟨fun ⟨y, hy, h⟩ ↦ h ▸ hy, fun hx ↦ ⟨x.ofLp, hx, by ext i; rfl⟩⟩
    exact himg ▸ hcube.image (PiLp.continuousLinearEquiv 1 ℝ (fun _ : Fin d ↦ ℝ)).symm.continuous
  have hP₁ : P₁ K₁ᶜ = 0 := by rw [Measure.dirac_apply]; simp [x₀, K₁]
  have hQ₁ : Q₁ K₁ᶜ = 0 := by rw [Measure.dirac_apply]; simp [x₁, K₁]
  have hW₁ : TauCeti.wassersteinEDist 1 P₁ Q₁ = (d : ℝ≥0∞) := by
    rw [TauCeti.wassersteinEDist_dirac_dirac one_ne_zero x₀ x₁, edist_dist, dist_zero_left,
      PiLp.norm_eq_of_L1]; simp [x₁]
  have hW₁_real : (TauCeti.wassersteinEDist 1 P₁ Q₁).toReal = (d : ℝ) := by
    rw [hW₁, ENNReal.toReal_natCast]
  have hbound : ∀ φ ∈ GS 2 d,
      ∫ x, φ (WithLp.toLp 2 x.ofLp) ∂P₁ - ∫ x, φ (WithLp.toLp 2 x.ofLp) ∂Q₁ ≤ Real.sqrt d := by
    intro φ hφ; rw [integral_dirac, integral_dirac]
    have hdist : dist (φ (WithLp.toLp 2 x₀.ofLp)) (φ (WithLp.toLp 2 x₁.ofLp)) ≤
        dist (WithLp.toLp 2 x₀.ofLp) (WithLp.toLp 2 x₁.ofLp) := by
      simpa using (lipschitzWith_of_mem_GS hφ).dist_le_mul _ _
    have hnorm : dist (WithLp.toLp 2 x₀.ofLp) (WithLp.toLp 2 x₁.ofLp) = Real.sqrt d := by
      rw [show WithLp.toLp 2 x₀.ofLp = (0 : EuclideanSpace ℝ (Fin d)) by ext; rfl,
        dist_zero_left, EuclideanSpace.norm_eq]; simp [x₁]
    rw [Real.dist_eq, hnorm] at hdist; exact (le_abs_self _).trans hdist
  have hsqrt_lt : Real.sqrt d < (d : ℝ) := by
    have hd_real : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hsq : (Real.sqrt d) ^ 2 < (d : ℝ) ^ 2 := by rw [Real.sq_sqrt (by positivity)]; nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
  have hiSup_lt :
      (⨆ net : GSNet 2 d,
        ENNReal.ofReal (∫ x, net.1.evalEuclidean (WithLp.toLp 2 x.ofLp) ∂P₁ -
          ∫ x, net.1.evalEuclidean (WithLp.toLp 2 x.ofLp) ∂Q₁)) <
        TauCeti.wassersteinEDist 1 P₁ Q₁ := by
    have hle : (⨆ net : GSNet 2 d,
        ENNReal.ofReal (∫ x, net.1.evalEuclidean (WithLp.toLp 2 x.ofLp) ∂P₁ -
          ∫ x, net.1.evalEuclidean (WithLp.toLp 2 x.ofLp) ∂Q₁)) ≤
          ENNReal.ofReal (Real.sqrt d) := by
      refine iSup_le fun net ↦ ENNReal.ofReal_le_ofReal ?_
      obtain ⟨Knet, hKnet, hnb⟩ := net.2
      exact hbound net.1.evalEuclidean (mem_GS_iff.mpr ⟨Knet, hKnet, net.1, hnb, rfl⟩)
    refine hle.trans_lt ?_
    rw [hW₁, ← ENNReal.ofReal_natCast]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hsqrt_lt
  have hsSup_lt :
      sSup ((fun φ : EuclideanSpace ℝ (Fin d) → ℝ ↦
        ∫ x, φ (WithLp.toLp 2 x.ofLp) ∂P₁ - ∫ x, φ (WithLp.toLp 2 x.ofLp) ∂Q₁) '' GS 2 d) <
        (TauCeti.wassersteinEDist 1 P₁ Q₁).toReal := by
    have hne : ((fun φ : EuclideanSpace ℝ (Fin d) → ℝ ↦
        ∫ x, φ (WithLp.toLp 2 x.ofLp) ∂P₁ -
          ∫ x, φ (WithLp.toLp 2 x.ofLp) ∂Q₁) '' GS 2 d).Nonempty := ⟨0, 0, zero_mem_GS 2 d, by simp⟩
    have hle : sSup ((fun φ : EuclideanSpace ℝ (Fin d) → ℝ ↦
        ∫ x, φ (WithLp.toLp 2 x.ofLp) ∂P₁ - ∫ x, φ (WithLp.toLp 2 x.ofLp) ∂Q₁) '' GS 2 d) ≤
        Real.sqrt d := by
      refine csSup_le hne ?_; rintro _ ⟨φ, hφ, rfl⟩; exact hbound φ hφ
    exact hle.trans_lt (hW₁_real.symm ▸ hsqrt_lt)
  exact ⟨hK₁, hP₁, hQ₁, hW₁, hW₁_real, hbound, hiSup_lt, hsSup_lt⟩

end Proposition2

/-! ### 3. Error Splitting and Quantitative Complexity Bounds -/

section Proposition3

/-- Error-splitting inequality: for a `1`-Lipschitz potential `φ₀` within `δ` of
`(TauCeti.wassersteinEDist 1 P Q).toReal` and `φStar ∈ GS 2 d`,
`|(W₁(P, Q)).toReal - potentialDiff P Q φStar| ≤ δ + 2 * supNormOn X (φ₀ - φStar)`. -/
theorem wasserstein_approx_error_splitting {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))}
    (hX : IsCompact X) {P Q : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] (hP : P Xᶜ = 0) (hQ : Q Xᶜ = 0)
    {φ₀ φStar : EuclideanSpace ℝ (Fin d) → ℝ} (hφ₀ : LipschitzWith 1 φ₀)
    (hφStar : φStar ∈ GS 2 d) {δ : ℝ}
    (hδ : |(TauCeti.wassersteinEDist 1 P Q).toReal - potentialDiff P Q φ₀| ≤ δ) :
    |(TauCeti.wassersteinEDist 1 P Q).toReal - potentialDiff P Q φStar| ≤
      δ + 2 * supNormOn X (φ₀ - φStar) := by
  have hcont := potentialDiff_lipschitz_supNormOn hX hP hQ hφ₀ (lipschitzWith_of_mem_GS hφStar)
  have hsplit : (TauCeti.wassersteinEDist 1 P Q).toReal - potentialDiff P Q φStar =
      ((TauCeti.wassersteinEDist 1 P Q).toReal - potentialDiff P Q φ₀) +
        (potentialDiff P Q φ₀ - potentialDiff P Q φStar) := by ring
  rw [hsplit]; exact (abs_add_le _ _).trans (add_le_add hδ hcont)

private lemma size_rescale_global {d : ℕ} {ε Δ C_sz size : ℝ} (hΔ : 0 < Δ) (hΔε : Δ < ε)
    (hC_sz : 0 < C_sz)
    (hsz : size ≤ C_sz * (1 + (Real.sqrt d / (ε / 4)) ^ (d ^ 2))) :
    size ≤ (C_sz * (4 : ℝ) ^ (d ^ 2)) * (1 + (Real.sqrt d / Δ) ^ (d ^ 2)) := by
  have hε : 0 < ε := hΔ.trans hΔε
  have hratio : Real.sqrt d / (ε / 4) ≤ 4 * (Real.sqrt d / Δ) := by
    rw [show Real.sqrt d / (ε / 4) = 4 * (Real.sqrt d / ε) by ring]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (Real.sqrt_nonneg d) hΔ hΔε.le) (by norm_num)
  have hpow : (Real.sqrt d / (ε / 4)) ^ (d ^ 2) ≤
      (4 : ℝ) ^ (d ^ 2) * (Real.sqrt d / Δ) ^ (d ^ 2) := by
    have hnonneg : 0 ≤ Real.sqrt d / (ε / 4) := div_nonneg (Real.sqrt_nonneg d) (by linarith)
    calc (Real.sqrt d / (ε / 4)) ^ (d ^ 2)
        ≤ (4 * (Real.sqrt d / Δ)) ^ (d ^ 2) := pow_le_pow_left₀ hnonneg hratio _
      _ = (4 : ℝ) ^ (d ^ 2) * (Real.sqrt d / Δ) ^ (d ^ 2) := mul_pow _ _ _
  have hfour_ge : (1 : ℝ) ≤ (4 : ℝ) ^ (d ^ 2) := one_le_pow₀ (by norm_num)
  have hnn : 0 ≤ (Real.sqrt d / Δ) ^ (d ^ 2) := by positivity
  calc size ≤ C_sz * (1 + (Real.sqrt d / (ε / 4)) ^ (d ^ 2)) := hsz
    _ ≤ C_sz * (1 + (4 : ℝ) ^ (d ^ 2) * (Real.sqrt d / Δ) ^ (d ^ 2)) := by gcongr
    _ ≤ C_sz * ((4 : ℝ) ^ (d ^ 2) * (1 + (Real.sqrt d / Δ) ^ (d ^ 2))) := by
        gcongr; linarith
    _ = (C_sz * (4 : ℝ) ^ (d ^ 2)) * (1 + (Real.sqrt d / Δ) ^ (d ^ 2)) := by ring

private lemma depth_rescale_global {d : ℕ} {ε Δ C_dp depth : ℝ} (hΔ : 0 < Δ) (hΔε : Δ < ε)
    (hC_dp : 0 < C_dp)
    (hdp : depth ≤ C_dp * (1 + (d : ℝ) ^ 2 * max 0 (Real.logb 2 (4 * Real.sqrt d / (ε / 4))))) :
    depth ≤ (4 * (1 + (d : ℝ) ^ 2) * C_dp) *
      (1 + (d : ℝ) ^ 2 * max 0 (Real.logb 2 (4 * Real.sqrt d / Δ))) := by
  have hε : 0 < ε := hΔ.trans hΔε
  by_cases hd0 : d = 0
  · subst hd0
    have hdp0 : depth ≤ C_dp := by simpa using hdp
    have hdp0' : C_dp ≤ 4 * (1 + ((0 : ℕ) : ℝ) ^ 2) * C_dp := by norm_num; linarith
    simpa using hdp0.trans hdp0'
  · have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd0
    have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd1)
    let u : ℝ := 4 * Real.sqrt d / Δ
    have hu_pos : 0 < u := by positivity
    have h4_eq : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
    have hlog4 : Real.logb 2 4 = 2 := by
      rw [h4_eq, Real.logb_rpow (by norm_num) (by norm_num)]
    have hmax_le : max 0 (Real.logb 2 (4 * Real.sqrt d / (ε / 4))) ≤
        2 + max 0 (Real.logb 2 u) := by
      have harg_le : 4 * Real.sqrt d / (ε / 4) ≤ 4 * u := by
        rw [show 4 * Real.sqrt d / (ε / 4) = 4 * (4 * Real.sqrt d / ε) by ring]
        exact mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left (by positivity) hΔ hΔε.le) (by norm_num)
      have harg_pos : 0 < 4 * Real.sqrt d / (ε / 4) :=
        div_pos (mul_pos (by norm_num) hsqrt_pos) (by linarith)
      have hlog_le : Real.logb 2 (4 * Real.sqrt d / (ε / 4)) ≤ 2 + Real.logb 2 u := by
        have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) harg_pos harg_le
        rwa [Real.logb_mul (by norm_num) hu_pos.ne', hlog4] at h1
      exact max_le (by positivity) (hlog_le.trans (add_le_add le_rfl (le_max_right _ _)))
    have hd2_nn : (0 : ℝ) ≤ (d : ℝ) ^ 2 := by positivity
    have hmax_nn : 0 ≤ (d : ℝ) ^ 2 * max 0 (Real.logb 2 u) := by positivity
    calc depth ≤ C_dp * (1 + (d : ℝ) ^ 2 * max 0 (Real.logb 2 (4 * Real.sqrt d / (ε / 4)))) := hdp
      _ ≤ C_dp * (1 + (d : ℝ) ^ 2 * (2 + max 0 (Real.logb 2 u))) := by gcongr
      _ ≤ C_dp * ((4 * (1 + (d : ℝ) ^ 2)) * (1 + (d : ℝ) ^ 2 * max 0 (Real.logb 2 u))) := by
          gcongr; nlinarith
      _ = (4 * (1 + (d : ℝ) ^ 2) * C_dp) * (1 + (d : ℝ) ^ 2 * max 0 (Real.logb 2 u)) := by ring

private lemma one_le_two_pow_mul_ratio_pow {d : ℕ} {Δ : ℝ} (hΔ : 0 < Δ)
    (hΔd : Δ / 2 ≤ Real.sqrt d) :
    (1 : ℝ) ≤ (2 : ℝ) ^ (d ^ 2) * (Real.sqrt d / Δ) ^ (d ^ 2) := by
  have hhalf : (1 / 2 : ℝ) ≤ Real.sqrt d / Δ := by
    rw [div_le_div_iff₀ (by norm_num) hΔ]; linarith
  have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hhalf (d ^ 2)
  have hmul := mul_le_mul_of_nonneg_left hpow (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (d ^ 2))
  rw [← mul_pow, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_pow] at hmul
  exact hmul

private lemma one_le_d_sq_mul_logb {d : ℕ} (hd1 : 1 ≤ d) {Δ : ℝ} (hΔ : 0 < Δ)
    (hΔd : Δ / 2 ≤ Real.sqrt d) :
    (1 : ℝ) ≤ (d : ℝ) ^ 2 * Real.logb 2 (4 * Real.sqrt d / Δ) := by
  have hd1_r : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
  have hd2_ge1 : (1 : ℝ) ≤ (d : ℝ) ^ 2 := by nlinarith
  have hu_ge2 : (2 : ℝ) ≤ 4 * Real.sqrt d / Δ := by
    rw [le_div_iff₀ hΔ]; linarith
  have hlog_ge1 : 1 ≤ Real.logb 2 (4 * Real.sqrt d / Δ) := by
    have hle := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) hu_ge2
    rwa [Real.logb_self_eq_one (by norm_num)] at hle
  nlinarith

/-- Quantitative approximation of `1`-Wasserstein distance by norm-bounded `GS 2 d` networks on a
compact Euclidean support `X`: for every `ε > 0`, a single `net : GroupSortNet 2 d 1` approximates
`W₁(P, Q).toReal` within `ε` and simultaneously obeys global shifted bounds and small-regime
`O((√d / (ε - δ))^{d^2})` size and `O(d^2 log_2(4√d / (ε - δ)))` depth bounds for all
`0 < δ < ε`. -/
theorem groupSort2_wasserstein_approx_bounds {d : ℕ} {X : Set (EuclideanSpace ℝ (Fin d))}
    (hX : IsCompact X) :
    ∃ C_size > (0 : ℝ), ∃ C_depth > (0 : ℝ),
      ∀ {P Q : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P]
        [IsProbabilityMeasure Q], P Xᶜ = 0 → Q Xᶜ = 0 →
          ∀ {ε : ℝ}, 0 < ε →
            ∃ Knet : ℝ, 0 < Knet ∧ ∃ net : GroupSortNet 2 d 1,
              net.IsNormBounded Knet ∧ net.evalEuclidean ∈ GS 2 d ∧
              TauCeti.wassersteinEDist 1 P Q ≠ ⊤ ∧
              |(TauCeti.wassersteinEDist 1 P Q).toReal -
                (∫ x, net.evalEuclidean x ∂P - ∫ x, net.evalEuclidean x ∂Q)| ≤ ε ∧
              ∀ {δ : ℝ}, 0 < δ → δ < ε →
                (net.size : ℝ) ≤ C_size * (1 + (Real.sqrt d / (ε - δ)) ^ (d ^ 2)) ∧
                (net.depth : ℝ) ≤
                  C_depth * (1 + (d : ℝ) ^ 2 * max 0 (Real.logb 2 (4 * Real.sqrt d / (ε - δ)))) ∧
                (1 ≤ d → (ε - δ) / 2 ≤ Real.sqrt d →
                  (net.size : ℝ) ≤ C_size * (Real.sqrt d / (ε - δ)) ^ (d ^ 2) ∧
                  (net.depth : ℝ) ≤
                    C_depth * (d : ℝ) ^ 2 * Real.logb 2 (4 * Real.sqrt d / (ε - δ))) := by
  obtain ⟨C_sz, hC_sz, C_dp, hC_dp, happrox⟩ := exists_groupSort2_approx_compact_bounds hX
  let C_size0 : ℝ := C_sz * (4 : ℝ) ^ (d ^ 2)
  let C_depth0 : ℝ := 4 * (1 + (d : ℝ) ^ 2) * C_dp
  let C_size : ℝ := 2 * C_sz * (16 : ℝ) ^ (d ^ 2)
  let C_depth : ℝ := 2 * C_depth0
  refine ⟨C_size, by positivity, C_depth, by positivity, fun {P Q} _ _ hP hQ {ε} hε ↦ ?_⟩
  obtain ⟨φ₀, hφ₀, hφ₀_bd⟩ := exists_oneLipschitz_potential_within hX hP hQ (half_pos hε)
  obtain ⟨Knet, hKnet, net, hnb, hunif, hsz0, hdp0, -⟩ :=
    happrox hφ₀ (by positivity : 0 < ε / 4)
  have hGS : net.evalEuclidean ∈ GS 2 d := mem_GS_iff.mpr ⟨Knet, hKnet, net, hnb, rfl⟩
  have hW_ne_top := prop2_wassersteinEDist_ne_top hX hP hQ
  have hsup_le : supNormOn X (φ₀ - net.evalEuclidean) ≤ ε / 4 := by
    refine supNormOn_le_of_forall (nonempty_of_compl_eq_zero hP) fun x hx ↦ ?_
    rw [Pi.sub_apply, abs_sub_comm]
    exact (hunif x hx).le
  have herr_split := wasserstein_approx_error_splitting hX hP hQ hφ₀ hGS hφ₀_bd
  have herr : |(TauCeti.wassersteinEDist 1 P Q).toReal -
      (∫ x, net.evalEuclidean x ∂P - ∫ x, net.evalEuclidean x ∂Q)| ≤ ε := by
    rw [← potentialDiff_def]; linarith
  refine ⟨Knet, hKnet, net, hnb, hGS, hW_ne_top, herr, fun {δ} hδ hδε ↦ ?_⟩
  have hΔ : 0 < ε - δ := sub_pos.mpr hδε
  have hΔε : ε - δ < ε := sub_lt_self ε hδ
  have hsz_g0 : (net.size : ℝ) ≤ C_size0 * (1 + (Real.sqrt d / (ε - δ)) ^ (d ^ 2)) :=
    size_rescale_global hΔ hΔε hC_sz hsz0
  have hdp_g0 : (net.depth : ℝ) ≤
      C_depth0 * (1 + (d : ℝ) ^ 2 * max 0 (Real.logb 2 (4 * Real.sqrt d / (ε - δ)))) :=
    depth_rescale_global hΔ hΔε hC_dp hdp0
  have hfour_le_sixteen : (4 : ℝ) ^ (d ^ 2) ≤ (16 : ℝ) ^ (d ^ 2) :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hC0_le : C_size0 ≤ C_size := by
    have hpos : (0 : ℝ) ≤ C_sz * (4 : ℝ) ^ (d ^ 2) := by positivity
    dsimp only [C_size0, C_size]
    linarith [mul_le_mul_of_nonneg_left hfour_le_sixteen hC_sz.le]
  have hsz_g : (net.size : ℝ) ≤ C_size * (1 + (Real.sqrt d / (ε - δ)) ^ (d ^ 2)) := by
    have hnn : 0 ≤ 1 + (Real.sqrt d / (ε - δ)) ^ (d ^ 2) := by positivity
    exact hsz_g0.trans (mul_le_mul_of_nonneg_right hC0_le hnn)
  have hdp_g : (net.depth : ℝ) ≤
      C_depth * (1 + (d : ℝ) ^ 2 * max 0 (Real.logb 2 (4 * Real.sqrt d / (ε - δ)))) := by
    have hnn : 0 ≤ 1 + (d : ℝ) ^ 2 * max 0 (Real.logb 2 (4 * Real.sqrt d / (ε - δ))) := by
      positivity
    dsimp only [C_depth]; nlinarith
  refine ⟨hsz_g, hdp_g, fun hd1 hΔd ↦ ⟨?_, ?_⟩⟩
  · have h1 := one_le_two_pow_mul_ratio_pow hΔ hΔd
    have htwo_le : (2 : ℝ) ^ (d ^ 2) ≤ (4 : ℝ) ^ (d ^ 2) :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have hnn : 0 ≤ (Real.sqrt d / (ε - δ)) ^ (d ^ 2) := by positivity
    have h1' : (1 : ℝ) ≤ (4 : ℝ) ^ (d ^ 2) * (Real.sqrt d / (ε - δ)) ^ (d ^ 2) :=
      h1.trans (mul_le_mul_of_nonneg_right htwo_le hnn)
    have hfour_ge : (1 : ℝ) ≤ (4 : ℝ) ^ (d ^ 2) := one_le_pow₀ (by norm_num)
    have hratio_le : (Real.sqrt d / (ε - δ)) ^ (d ^ 2) ≤
        (4 : ℝ) ^ (d ^ 2) * (Real.sqrt d / (ε - δ)) ^ (d ^ 2) := by
      simpa using mul_le_mul_of_nonneg_right hfour_ge hnn
    have h16_eq : (4 : ℝ) ^ (d ^ 2) * (4 : ℝ) ^ (d ^ 2) = (16 : ℝ) ^ (d ^ 2) := by
      rw [← mul_pow]; norm_num
    calc (net.size : ℝ) ≤ C_size0 * (1 + (Real.sqrt d / (ε - δ)) ^ (d ^ 2)) := hsz_g0
      _ ≤ C_size0 * (2 * ((4 : ℝ) ^ (d ^ 2) * (Real.sqrt d / (ε - δ)) ^ (d ^ 2))) := by
          gcongr; linarith
      _ = C_size * (Real.sqrt d / (ε - δ)) ^ (d ^ 2) := by
          dsimp only [C_size, C_size0]
          calc C_sz * (4 : ℝ) ^ (d ^ 2) *
                (2 * ((4 : ℝ) ^ (d ^ 2) * (Real.sqrt d / (ε - δ)) ^ (d ^ 2)))
              = 2 * C_sz * ((4 : ℝ) ^ (d ^ 2) * (4 : ℝ) ^ (d ^ 2)) *
                  (Real.sqrt d / (ε - δ)) ^ (d ^ 2) := by ring
            _ = 2 * C_sz * (16 : ℝ) ^ (d ^ 2) * (Real.sqrt d / (ε - δ)) ^ (d ^ 2) := by
                rw [h16_eq]
  · have hlog1 := one_le_d_sq_mul_logb hd1 hΔ hΔd
    have hlog_pos : 0 < Real.logb 2 (4 * Real.sqrt d / (ε - δ)) := by
      have hd1_r : (1 : ℝ) ≤ d := by exact_mod_cast hd1
      nlinarith [sq_pos_of_pos (by linarith : (0 : ℝ) < d)]
    rw [max_eq_right hlog_pos.le] at hdp_g0
    calc (net.depth : ℝ) ≤
          C_depth0 * (1 + (d : ℝ) ^ 2 * Real.logb 2 (4 * Real.sqrt d / (ε - δ))) := hdp_g0
      _ ≤ C_depth0 * (2 * ((d : ℝ) ^ 2 * Real.logb 2 (4 * Real.sqrt d / (ε - δ)))) := by
          gcongr; linarith
      _ = C_depth * (d : ℝ) ^ 2 * Real.logb 2 (4 * Real.sqrt d / (ε - δ)) := by
          dsimp only [C_depth]; ring

end Proposition3

end Papers.arxiv_2403_15108

end
