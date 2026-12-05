module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Junyoung Kim and Kyungsik Lee, "Non-convex relaxation and 1/2-approximation algorithm for the
chance-constrained binary knapsack problem", arXiv:2403.06686, https://arxiv.org/abs/2403.06686.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2403_06686.ParametricReformulation

import Mathlib.Data.Finset.Powerset
import TauCeti.Probability.Distributions.Gaussian.Quantile

/-!
# Reverse Points and Finite Candidate Enumeration for the Parametric Sequence

This module formalizes the first part of Section 3.2 of Kim and Lee (arXiv:2403.06686), analyzing
how the canonical parametric item permutation `τ(δ)` changes with `δ > 0`. We define the relative
order relation `PrecedesInTau`, reverse points `IsReversePoint` for pairs of items, the algebraic
reversal condition `HasReverseCondition`, and the closed-form reversal parameter `pairReverseVal`.
When `1 / 2 < P.ρ` (equivalently `0 < P.phi`), we prove that a pair `{k, l}` with
`σ_k^2 / c_k ≤ σ_l^2 / c_l` admits a unique reverse point if and only if `HasReverseCondition k l`
holds, and that the relative order switches once at `pairReverseVal k l`. For every CKP instance
(including the boundary case `ρ = 1 / 2`), we construct the finite set `reversePointFinset` of size
at most `n * (n - 1) / 2` and the candidate set `deltaCandFinset γ = {0, γ} ∪ Q` of size at most
`n * (n - 1) / 2 + 2`, proving that `{τ(q) | q ∈ Δ}` exhausts `{τ(δ) | δ ≥ 0}` and hence contains an
optimal parameter for the non-convex relaxation. Finally, we formalize both the boundary
counterexample at `ρ = 1 / 2` and the concrete 3-item discontinuity example from Section 3.2 with
reverse points `{1, 4, 9}`.

## Main declarations

* `Papers.«arxiv-2403.06686».CKPInstance.PrecedesInTau`,
  `Papers.«arxiv-2403.06686».CKPInstance.tau_eq_iff_forall_precedesInTau`: relative item order in
  `τ(δ)` and characterization of equality of `τ(δ₁)` and `τ(δ₂)`.
* `Papers.«arxiv-2403.06686».CKPInstance.IsReversePoint`,
  `Papers.«arxiv-2403.06686».CKPInstance.HasReverseCondition`,
  `Papers.«arxiv-2403.06686».CKPInstance.pairReverseVal`: reverse points of item pairs, strict
  inequality condition for reversal, and explicit reversal value `q`.
* `Papers.«arxiv-2403.06686».CKPInstance.existsUnique_isReversePoint_iff`,
  `Papers.«arxiv-2403.06686».CKPInstance.isReversePoint_iff_eq_pairReverseVal`,
  `Papers.«arxiv-2403.06686».CKPInstance.precedesInTau_of_isReversePoint`,
  `Papers.«arxiv-2403.06686».CKPInstance.precedesInTau_iff_of_no_reversePoint_in_Ioc`: unique
  reverse-point characterization when `1 / 2 < P.ρ`, single-crossing order reversal at `q`, and
  unconditional constancy of pairwise order on intervals free of reverse points.
* `Papers.«arxiv-2403.06686».CKPInstance.reversePointFinset`,
  `Papers.«arxiv-2403.06686».CKPInstance.IsValidGamma`,
  `Papers.«arxiv-2403.06686».CKPInstance.defaultGamma`,
  `Papers.«arxiv-2403.06686».CKPInstance.deltaCandFinset`,
  `Papers.«arxiv-2403.06686».CKPInstance.card_reversePointFinset_le`,
  `Papers.«arxiv-2403.06686».CKPInstance.card_deltaCandFinset_le`,
  `Papers.«arxiv-2403.06686».CKPInstance.exists_mem_deltaCandFinset_tau_eq`,
  `Papers.«arxiv-2403.06686».CKPInstance.exists_mem_deltaCandFinset_paramSol_eq`: finite set `Q`
  of reverse points, valid choice of `γ`, candidate set `Δ = {0, γ} ∪ Q` of cardinality at most
  `n * (n - 1) / 2 + 2`, and unconditional sufficiency of `Δ` for enumerating all `τ(δ)` and solving
  the non-convex relaxation.
* `Papers.«arxiv-2403.06686».rhoHalfCounterexample`,
  `Papers.«arxiv-2403.06686».rhoHalfCounterexample_hasReverseCondition_and_no_reversePoint`:
  2-item CKP instance with `ρ = 1 / 2` satisfying all standing assumptions and `HasReverseCondition`
  with no reverse point.
* `Papers.«arxiv-2403.06686».exam2Instance`,
  `Papers.«arxiv-2403.06686».exam2Instance_reversePointFinset`,
  `Papers.«arxiv-2403.06686».exam2Instance_tau_of_pos`: concrete 3-item CKP instance with reverse
  points `{1, 4, 9}` and explicit four-interval piecewise formula for `τ(δ)`.

## Source correspondence

Formalizes Section 3.2 (up to candidate-set sufficiency) of Junyoung Kim and Kyungsik Lee,
arXiv:2403.06686:

* `\label{exam2}`: `exam2Instance`, `exam2Instance_phi`, `exam2Instance_paramRatio_of_pos`,
  `exam2Instance_paramRatio_eq_at_reversePoints`, `exam2Instance_reversePointFinset`,
  `exam2Instance_tau_of_pos`.
* `\label{prop:orderchange}`, `\label{uniquecondition}`, `\label{eqchange}`:
  `CKPInstance.PrecedesInTau`, `CKPInstance.IsReversePoint`, `CKPInstance.HasReverseCondition`,
  `CKPInstance.pairReverseVal`, `CKPInstance.paramRatio_eq_iff_of_pos`,
  `CKPInstance.existsUnique_isReversePoint_iff`, `CKPInstance.isReversePoint_iff_eq_pairReverseVal`,
  `CKPInstance.precedesInTau_of_isReversePoint`,
  `CKPInstance.precedesInTau_iff_of_no_reversePoint_in_Ioc`, `rhoHalfCounterexample`,
  `rhoHalfCounterexample_hasReverseCondition_and_no_reversePoint`.
* `\label{chap4:prop:equiv}` and the ensuing finite candidate-set reduction:
  `CKPInstance.reversePointFinset`, `CKPInstance.card_reversePointFinset_le`,
  `CKPInstance.IsValidGamma`, `CKPInstance.defaultGamma`, `CKPInstance.isValidGamma_defaultGamma`,
  `CKPInstance.deltaCandFinset`, `CKPInstance.card_deltaCandFinset_le`,
  `CKPInstance.exists_mem_deltaCandFinset_tau_eq`,
  `CKPInstance.exists_mem_deltaCandFinset_paramSol_eq`,
  `CKPInstance.exists_mem_deltaCandFinset_isMaxOn_feasibleNC`.
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2403_06686

namespace CKPInstance

section RelativeOrder

variable {n : ℕ} (P : CKPInstance n)

/-! ### Relative item order in `τ(δ)` -/

/-- Item `k` precedes (is followed by) item `l` in the canonical parametric sequence `P.tau δ`,
meaning `(P.tau δ).symm k < (P.tau δ).symm l`. -/
def PrecedesInTau (δ : ℝ) (k l : Fin n) : Prop := (P.tau δ).symm k < (P.tau δ).symm l

/-- Definitional formula for `CKPInstance.PrecedesInTau`. -/
theorem precedesInTau_def (δ : ℝ) (k l : Fin n) :
    P.PrecedesInTau δ k l = ((P.tau δ).symm k < (P.tau δ).symm l) := rfl

/-- Characterization of `CKPInstance.PrecedesInTau` in terms of inverse positions in `P.tau δ`. -/
@[simp, grind =] theorem precedesInTau_iff {δ : ℝ} {k l : Fin n} :
    P.PrecedesInTau δ k l ↔ (P.tau δ).symm k < (P.tau δ).symm l := Iff.rfl

/-- `P.PrecedesInTau δ` is irreflexive. -/
theorem precedesInTau_irrefl (δ : ℝ) (k : Fin n) : ¬ P.PrecedesInTau δ k k := lt_irrefl _

/-- `P.PrecedesInTau δ` is asymmetric. -/
theorem precedesInTau_asymm {δ : ℝ} {k l : Fin n} (h : P.PrecedesInTau δ k l) :
    ¬ P.PrecedesInTau δ l k := lt_asymm h

/-- Any two distinct items `k ≠ l` satisfy either `P.PrecedesInTau δ k l` or
`P.PrecedesInTau δ l k`. -/
theorem precedesInTau_or_symm_of_ne (δ : ℝ) {k l : Fin n} (hkl : k ≠ l) :
    P.PrecedesInTau δ k l ∨ P.PrecedesInTau δ l k :=
  lt_or_gt_of_ne fun h ↦ hkl ((P.tau δ).symm.injective h)

/-- For distinct items `k ≠ l`, `¬ P.PrecedesInTau δ k l` holds iff `P.PrecedesInTau δ l k`. -/
theorem not_precedesInTau_iff_of_ne {δ : ℝ} {k l : Fin n} (hkl : k ≠ l) :
    ¬ P.PrecedesInTau δ k l ↔ P.PrecedesInTau δ l k :=
  ⟨fun h ↦ (P.precedesInTau_or_symm_of_ne δ hkl).resolve_left h, P.precedesInTau_asymm⟩

/-- Explicit tie-broken characterization of `P.PrecedesInTau δ k l` for `0 < δ`. -/
theorem precedesInTau_iff_of_pos {δ : ℝ} (hδ : 0 < δ) {k l : Fin n} :
    P.PrecedesInTau δ k l ↔
      P.paramRatio δ l < P.paramRatio δ k ∨
        (P.paramRatio δ l = P.paramRatio δ k ∧
          ((P.σ l) ^ 2 / P.c l < (P.σ k) ^ 2 / P.c k ∨
            ((P.σ l) ^ 2 / P.c l = (P.σ k) ^ 2 / P.c k ∧ k < l))) :=
  P.tau_lt_iff_of_pos hδ

/-- Two canonical permutations `P.tau δ₁` and `P.tau δ₂` are equal if and only if they induce the
same pairwise relative order on all items. -/
theorem tau_eq_iff_forall_precedesInTau {δ₁ δ₂ : ℝ} :
    P.tau δ₁ = P.tau δ₂ ↔ ∀ k l : Fin n, P.PrecedesInTau δ₁ k l ↔ P.PrecedesInTau δ₂ k l := by
  refine ⟨fun h _ _ ↦ by simp only [precedesInTau_iff, h], fun hall ↦ ?_⟩
  refine P.eq_tau_of_strictMono_key (P.tau δ₁) fun i j hij ↦ ?_
  have h1 : P.PrecedesInTau δ₁ (P.tau δ₁ i) (P.tau δ₁ j) := by simpa using hij
  exact P.tau_symm_lt_iff.mp ((hall _ _).mp h1)

/-- When `P.phi = 0`, for every `δ > 0` the parametric ratio `P.paramRatio δ j` equals the static
profit-to-mean-weight ratio `P.c j / P.a j`. -/
theorem paramRatio_of_pos_of_phi_eq_zero (hphi : P.phi = 0) {δ : ℝ} (hδ : 0 < δ) (j : Fin n) :
    P.paramRatio δ j = P.c j / P.a j := by
  rw [P.paramRatio_def, P.paramWeight_of_pos hδ, hphi, zero_div, zero_mul, add_zero]

/-- When `P.phi = 0`, the canonical sequence `P.tau δ` is constant across all `δ > 0`. -/
theorem tau_eq_of_phi_eq_zero (hphi : P.phi = 0) {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) :
    P.tau δ₁ = P.tau δ₂ := by
  rw [P.tau_eq_iff_forall_precedesInTau]
  intro k l
  rw [P.precedesInTau_iff_of_pos hδ₁, P.precedesInTau_iff_of_pos hδ₂,
    P.paramRatio_of_pos_of_phi_eq_zero hphi hδ₁, P.paramRatio_of_pos_of_phi_eq_zero hphi hδ₁,
    P.paramRatio_of_pos_of_phi_eq_zero hphi hδ₂, P.paramRatio_of_pos_of_phi_eq_zero hphi hδ₂]

end RelativeOrder

section ReversePointTheory

variable {n : ℕ} (P : CKPInstance n)

/-! ### Reverse points and pairwise order-reversal characterization -/

private lemma paramWeight_div_c_of_pos {δ : ℝ} (hδ : 0 < δ) (j : Fin n) :
    P.paramWeight δ j / P.c j =
      P.a j / P.c j + ((P.σ j) ^ 2 / P.c j) * (P.phi / (2 * Real.sqrt δ)) := by
  rw [P.paramWeight_of_pos hδ, add_div]; congr 1; ring

/-- For `0 < δ`, equality of parametric ratios `P.paramRatio δ k = P.paramRatio δ l` is equivalent
to `((σ_k^2 / c_k) - (σ_l^2 / c_l)) * (Φ⁻¹(ρ) / (2 √δ)) = a_l / c_l - a_k / c_k`. -/
theorem paramRatio_eq_iff_of_pos {δ : ℝ} (hδ : 0 < δ) {k l : Fin n} :
    P.paramRatio δ k = P.paramRatio δ l ↔
      ((P.σ k) ^ 2 / P.c k - (P.σ l) ^ 2 / P.c l) * (P.phi / (2 * Real.sqrt δ)) =
        P.a l / P.c l - P.a k / P.c k := by
  have hkc := P.c_pos k; have hlc := P.c_pos l
  have hkw := P.paramWeight_pos hδ.le k; have hlw := P.paramWeight_pos hδ.le l
  rw [P.paramRatio_def, P.paramRatio_def, div_eq_div_iff hkw.ne' hlw.ne']
  have hrecip : P.c k * P.paramWeight δ l = P.c l * P.paramWeight δ k ↔
      P.paramWeight δ k / P.c k = P.paramWeight δ l / P.c l := by
    rw [div_eq_div_iff hkc.ne' hlc.ne']; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hrecip, P.paramWeight_div_c_of_pos hδ k, P.paramWeight_div_c_of_pos hδ l]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- For `0 < δ`, the strict parametric-ratio inequality `P.paramRatio δ l < P.paramRatio δ k` is
equivalent to `((σ_k^2 / c_k) - (σ_l^2 / c_l)) * (Φ⁻¹(ρ) / (2 √δ)) < a_l / c_l - a_k / c_k`. -/
theorem paramRatio_lt_iff_of_pos {δ : ℝ} (hδ : 0 < δ) {k l : Fin n} :
    P.paramRatio δ l < P.paramRatio δ k ↔
      ((P.σ k) ^ 2 / P.c k - (P.σ l) ^ 2 / P.c l) * (P.phi / (2 * Real.sqrt δ)) <
        P.a l / P.c l - P.a k / P.c k := by
  have hkc := P.c_pos k; have hlc := P.c_pos l
  have hkw := P.paramWeight_pos hδ.le k; have hlw := P.paramWeight_pos hδ.le l
  rw [P.paramRatio_def, P.paramRatio_def, div_lt_div_iff₀ hlw hkw]
  have hrecip : P.c l * P.paramWeight δ k < P.c k * P.paramWeight δ l ↔
      P.paramWeight δ k / P.c k < P.paramWeight δ l / P.c l := by
    rw [div_lt_div_iff₀ hkc hlc]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hrecip, P.paramWeight_div_c_of_pos hδ k, P.paramWeight_div_c_of_pos hδ l]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- A parameter `q > 0` is a reverse point for a pair of distinct items `{k, l}` if
`P.paramRatio q k = P.paramRatio q l` and the relative order of `k` and `l` reverses between
`P.tau (q - α)` and `P.tau q` for all sufficiently small `α > 0`. -/
def IsReversePoint (k l : Fin n) (q : ℝ) : Prop :=
  k ≠ l ∧ 0 < q ∧ P.paramRatio q k = P.paramRatio q l ∧
    ∃ α₀ > 0, α₀ ≤ q ∧ ∀ α, 0 < α → α < α₀ →
      (P.PrecedesInTau (q - α) k l ↔ ¬ P.PrecedesInTau q k l)

/-- Definitional formula for `CKPInstance.IsReversePoint`. -/
theorem isReversePoint_def (k l : Fin n) (q : ℝ) :
    P.IsReversePoint k l q =
      (k ≠ l ∧ 0 < q ∧ P.paramRatio q k = P.paramRatio q l ∧
        ∃ α₀ > 0, α₀ ≤ q ∧ ∀ α, 0 < α → α < α₀ →
          (P.PrecedesInTau (q - α) k l ↔ ¬ P.PrecedesInTau q k l)) := rfl

/-- `CKPInstance.IsReversePoint` is symmetric in the item pair `(k, l)`. -/
theorem IsReversePoint.symm {P : CKPInstance n} {k l : Fin n} {q : ℝ}
    (h : P.IsReversePoint k l q) : P.IsReversePoint l k q := by
  rcases h with ⟨hkl, hq, hrat, α₀, hα₀_pos, hα₀_le, hsw⟩
  refine ⟨hkl.symm, hq, hrat.symm, α₀, hα₀_pos, hα₀_le, fun α hα_pos hα_lt ↦ ?_⟩
  rw [← P.not_precedesInTau_iff_of_ne hkl, ← P.not_precedesInTau_iff_of_ne hkl, not_not]
  exact (not_congr (hsw α hα_pos hα_lt)).trans ⟨not_not.mp, not_not.mpr⟩

/-- Every reverse point `q` is strictly positive. -/
theorem IsReversePoint.pos {P : CKPInstance n} {k l : Fin n} {q : ℝ}
    (h : P.IsReversePoint k l q) : 0 < q := h.2.1

/-- Existence of any reverse point forces `0 < P.phi`, because when `P.phi = 0` the permutation
`P.tau δ` is constant on `(0, ∞)`. -/
theorem IsReversePoint.phi_pos {P : CKPInstance n} {k l : Fin n} {q : ℝ}
    (h : P.IsReversePoint k l q) : 0 < P.phi := by
  rcases eq_or_lt_of_le P.phi_nonneg with h0 | hpos
  · exfalso
    rcases h with ⟨-, hq, -, α₀, hα₀_pos, hα₀_le, hsw⟩
    have hα_pos : 0 < α₀ / 2 := half_pos hα₀_pos
    have hα_lt : α₀ / 2 < α₀ := half_lt_self hα₀_pos
    have hqα_pos : 0 < q - α₀ / 2 := by linarith
    have heq := P.tau_eq_of_phi_eq_zero h0.symm hqα_pos hq
    have hiff := hsw (α₀ / 2) hα_pos hα_lt
    simp only [precedesInTau_iff, heq] at hiff
    exact iff_not_self hiff
  · exact hpos

/-- Existence of any reverse point forces `1 / 2 < P.ρ`. -/
theorem IsReversePoint.half_lt_ρ {P : CKPInstance n} {k l : Fin n} {q : ℝ}
    (h : P.IsReversePoint k l q) : (1 : ℝ) / 2 < P.ρ := by
  rcases eq_or_lt_of_le P.ρ_ge_half with hhalf | hlt
  · exfalso
    have hphi0 : P.phi = 0 := by
      rw [P.phi_def, ← hhalf, ProbabilityTheory.stdNormalQuantile_one_half]
    exact h.phi_pos.ne' hphi0
  · exact hlt

/-- The strict reversal condition `(P.σ k)^2 / P.c k < (P.σ l)^2 / P.c l` and
`P.a l / P.c l < P.a k / P.c k` characterizing when item `k` starts ahead of item `l` for small
`δ > 0` and is overtaken by `l` at a unique positive parameter. -/
def HasReverseCondition (k l : Fin n) : Prop :=
  (P.σ k) ^ 2 / P.c k < (P.σ l) ^ 2 / P.c l ∧ P.a l / P.c l < P.a k / P.c k

/-- Definitional formula for `CKPInstance.HasReverseCondition`. -/
theorem hasReverseCondition_def (k l : Fin n) :
    P.HasReverseCondition k l =
      ((P.σ k) ^ 2 / P.c k < (P.σ l) ^ 2 / P.c l ∧ P.a l / P.c l < P.a k / P.c k) := rfl

/-- Characterization of `CKPInstance.HasReverseCondition`. -/
@[simp, grind =] theorem hasReverseCondition_iff {k l : Fin n} :
    P.HasReverseCondition k l ↔
      (P.σ k) ^ 2 / P.c k < (P.σ l) ^ 2 / P.c l ∧ P.a l / P.c l < P.a k / P.c k := Iff.rfl

/-- `P.HasReverseCondition k l` implies `k ≠ l`. -/
theorem HasReverseCondition.ne {P : CKPInstance n} {k l : Fin n}
    (h : P.HasReverseCondition k l) : k ≠ l :=
  fun hEq ↦ h.1.ne (by rw [hEq])

/-- `P.HasReverseCondition` is asymmetric. -/
theorem HasReverseCondition.asymm {P : CKPInstance n} {k l : Fin n}
    (h : P.HasReverseCondition k l) : ¬ P.HasReverseCondition l k :=
  fun h' ↦ lt_asymm h.1 h'.1

/-- Classical decidability of `CKPInstance.HasReverseCondition`. -/
noncomputable instance instDecidableHasReverseCondition (k l : Fin n) :
    Decidable (P.HasReverseCondition k l) :=
  Classical.dec _

/-- Closed-form candidate reversal parameter
`(((Φ⁻¹(ρ) / 2) * ((σ_l^2 / c_l) - (σ_k^2 / c_k))) / ((a_k / c_k) - (a_l / c_l))) ^ 2`
solving `p_k(q) = p_l(q)`. -/
noncomputable def pairReverseVal (k l : Fin n) : ℝ :=
  ((P.phi / 2) * ((P.σ l) ^ 2 / P.c l - (P.σ k) ^ 2 / P.c k) /
    (P.a k / P.c k - P.a l / P.c l)) ^ 2

/-- Definitional formula for `CKPInstance.pairReverseVal`. -/
theorem pairReverseVal_def (k l : Fin n) :
    P.pairReverseVal k l =
      ((P.phi / 2) * ((P.σ l) ^ 2 / P.c l - (P.σ k) ^ 2 / P.c k) /
        (P.a k / P.c k - P.a l / P.c l)) ^ 2 := rfl

/-- `P.pairReverseVal k l` is symmetric in `k` and `l`. -/
theorem pairReverseVal_comm (k l : Fin n) : P.pairReverseVal k l = P.pairReverseVal l k := by
  rw [pairReverseVal_def, pairReverseVal_def]
  have hnum : (P.phi / 2) * ((P.σ k) ^ 2 / P.c k - (P.σ l) ^ 2 / P.c l) =
      -((P.phi / 2) * ((P.σ l) ^ 2 / P.c l - (P.σ k) ^ 2 / P.c k)) := by ring
  have hden : P.a l / P.c l - P.a k / P.c k = -(P.a k / P.c k - P.a l / P.c l) := by ring
  rw [hnum, hden, neg_div_neg_eq]

/-- Under `0 < P.phi` and `P.HasReverseCondition k l`, `P.pairReverseVal k l` is strictly positive.
-/
theorem pairReverseVal_pos_of_hasReverseCondition {k l : Fin n} (hphi : 0 < P.phi)
    (hcond : P.HasReverseCondition k l) : 0 < P.pairReverseVal k l := by
  rw [pairReverseVal_def]
  exact sq_pos_of_pos (div_pos (mul_pos (half_pos hphi) (sub_pos.mpr hcond.1))
    (sub_pos.mpr hcond.2))

private lemma sqrt_pairReverseVal_of_hasReverseCondition {k l : Fin n} (hphi : 0 < P.phi)
    (hcond : P.HasReverseCondition k l) :
    Real.sqrt (P.pairReverseVal k l) =
      (P.phi / 2) * ((P.σ l) ^ 2 / P.c l - (P.σ k) ^ 2 / P.c k) /
        (P.a k / P.c k - P.a l / P.c l) := by
  rw [pairReverseVal_def]
  exact Real.sqrt_sq (div_pos (mul_pos (half_pos hphi) (sub_pos.mpr hcond.1))
    (sub_pos.mpr hcond.2)).le

/-- Under `0 < P.phi` and `P.HasReverseCondition k l`, `P.paramRatio` of `k` and `l` coincide at
`P.pairReverseVal k l`. -/
theorem paramRatio_pairReverseVal_eq {k l : Fin n} (hphi : 0 < P.phi)
    (hcond : P.HasReverseCondition k l) :
    P.paramRatio (P.pairReverseVal k l) k = P.paramRatio (P.pairReverseVal k l) l := by
  have hq := P.pairReverseVal_pos_of_hasReverseCondition hphi hcond
  rw [P.paramRatio_eq_iff_of_pos hq, P.sqrt_pairReverseVal_of_hasReverseCondition hphi hcond]
  have hΔσ : (P.σ l) ^ 2 / P.c l - (P.σ k) ^ 2 / P.c k ≠ 0 := (sub_pos.mpr hcond.1).ne'
  have hΔa : P.a k / P.c k - P.a l / P.c l ≠ 0 := (sub_pos.mpr hcond.2).ne'
  field_simp [hphi.ne', hΔσ, hΔa]; ring

/-- Under `0 < P.phi` and `P.HasReverseCondition k l`, item `k` precedes `l` in `P.tau δ` for all
`0 < δ < P.pairReverseVal k l`, whereas item `l` precedes `k` for all `P.pairReverseVal k l ≤ δ`. -/
theorem precedesInTau_of_hasReverseCondition {k l : Fin n} (hphi : 0 < P.phi)
    (hcond : P.HasReverseCondition k l) :
    (∀ δ, 0 < δ → δ < P.pairReverseVal k l → P.PrecedesInTau δ k l) ∧
      (∀ δ, P.pairReverseVal k l ≤ δ → P.PrecedesInTau δ l k) := by
  have hq := P.pairReverseVal_pos_of_hasReverseCondition hphi hcond
  have heq_q := (P.paramRatio_eq_iff_of_pos hq).mp (P.paramRatio_pairReverseVal_eq hphi hcond)
  have hΔσ_pos : 0 < (P.σ l) ^ 2 / P.c l - (P.σ k) ^ 2 / P.c k := sub_pos.mpr hcond.1
  refine ⟨fun δ hδ hlt ↦ ?_, fun δ hge ↦ ?_⟩
  · rw [P.precedesInTau_iff_of_pos hδ]; left; rw [P.paramRatio_lt_iff_of_pos hδ]
    have hdiv_gt : P.phi / (2 * Real.sqrt (P.pairReverseVal k l)) < P.phi / (2 * Real.sqrt δ) :=
      div_lt_div_of_pos_left hphi (mul_pos zero_lt_two (Real.sqrt_pos.mpr hδ))
        (mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt hδ.le hlt) zero_lt_two)
    exact (mul_lt_mul_of_neg_left hdiv_gt (by linarith)).trans_eq heq_q
  · have hδ : 0 < δ := hq.trans_le hge
    rw [P.precedesInTau_iff_of_pos hδ]
    rcases eq_or_lt_of_le hge with rfl | hgt
    · exact Or.inr ⟨P.paramRatio_pairReverseVal_eq hphi hcond, Or.inl hcond.1⟩
    · left; rw [P.paramRatio_lt_iff_of_pos hδ]
      have hdiv_lt : P.phi / (2 * Real.sqrt δ) < P.phi / (2 * Real.sqrt (P.pairReverseVal k l)) :=
        div_lt_div_of_pos_left hphi (mul_pos zero_lt_two (Real.sqrt_pos.mpr hq))
          (mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt hq.le hgt) zero_lt_two)
      linarith [mul_lt_mul_of_pos_left hdiv_lt hΔσ_pos]

/-- Under `0 < P.phi` and `P.HasReverseCondition k l`, `P.pairReverseVal k l` is a reverse point
for `(k, l)`. -/
theorem isReversePoint_pairReverseVal_of_hasReverseCondition {k l : Fin n} (hphi : 0 < P.phi)
    (hcond : P.HasReverseCondition k l) :
    P.IsReversePoint k l (P.pairReverseVal k l) := by
  have hq := P.pairReverseVal_pos_of_hasReverseCondition hphi hcond
  obtain ⟨hlt, hge⟩ := P.precedesInTau_of_hasReverseCondition hphi hcond
  refine ⟨hcond.ne, hq, P.paramRatio_pairReverseVal_eq hphi hcond, P.pairReverseVal k l,
    hq, le_rfl, fun α hα_pos hα_lt ↦
      iff_of_true (hlt (P.pairReverseVal k l - α) (by linarith) (by linarith))
        (P.precedesInTau_asymm (hge (P.pairReverseVal k l) le_rfl))⟩

/-- If `q` is a reverse point for `(k, l)` and `(P.σ k)^2 / P.c k ≤ (P.σ l)^2 / P.c l`, then
`P.HasReverseCondition k l` holds and `q = P.pairReverseVal k l`. -/
theorem IsReversePoint.hasReverseCondition_and_eq_of_le {P : CKPInstance n} {k l : Fin n} {q : ℝ}
    (h : P.IsReversePoint k l q) (hσ : (P.σ k) ^ 2 / P.c k ≤ (P.σ l) ^ 2 / P.c l) :
    P.HasReverseCondition k l ∧ q = P.pairReverseVal k l := by
  have hphi := h.phi_pos
  rcases h with ⟨hkl, hq, hrat, α₀, hα₀_pos, hα₀_le, hsw⟩
  have heq := (P.paramRatio_eq_iff_of_pos hq).mp hrat
  have hsqrt_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq
  have hfac_pos : 0 < P.phi / (2 * Real.sqrt q) :=
    div_pos hphi (mul_pos zero_lt_two hsqrt_pos)
  have hσ_lt : (P.σ k) ^ 2 / P.c k < (P.σ l) ^ 2 / P.c l := by
    rcases eq_or_lt_of_le hσ with hσ_eq | hlt
    · exfalso
      have ha_eq : P.a l / P.c l = P.a k / P.c k := by
        rw [hσ_eq, sub_self, zero_mul] at heq; linarith
      have hrat_all : ∀ δ, 0 < δ → P.paramRatio δ l = P.paramRatio δ k := fun δ hδ ↦
        ((P.paramRatio_eq_iff_of_pos hδ).mpr (by rw [hσ_eq, ha_eq]; ring)).symm
      have hqα_pos : 0 < q - α₀ / 2 := by linarith
      have hiff := hsw (α₀ / 2) (half_pos hα₀_pos) (half_lt_self hα₀_pos)
      rw [P.precedesInTau_iff_of_pos hqα_pos, P.precedesInTau_iff_of_pos hq,
        hrat_all _ hqα_pos, hrat_all _ hq, hσ_eq] at hiff
      simp only [lt_self_iff_false, true_and, false_or] at hiff
      exact iff_not_self hiff
    · exact hlt
  have ha_lt : P.a l / P.c l < P.a k / P.c k := by
    linarith [mul_neg_of_neg_of_pos (by linarith : (P.σ k) ^ 2 / P.c k - (P.σ l) ^ 2 / P.c l < 0)
      hfac_pos]
  refine ⟨⟨hσ_lt, ha_lt⟩, ?_⟩
  have hΔa_pos : 0 < P.a k / P.c k - P.a l / P.c l := sub_pos.mpr ha_lt
  have hsqrt_eq : Real.sqrt q =
      (P.phi / 2) * ((P.σ l) ^ 2 / P.c l - (P.σ k) ^ 2 / P.c k) /
        (P.a k / P.c k - P.a l / P.c l) := by
    have hmul : (P.a k / P.c k - P.a l / P.c l) * (2 * Real.sqrt q) =
        P.phi * ((P.σ l) ^ 2 / P.c l - (P.σ k) ^ 2 / P.c k) := by
      have h1 : ((P.σ l) ^ 2 / P.c l - (P.σ k) ^ 2 / P.c k) * (P.phi / (2 * Real.sqrt q)) =
          P.a k / P.c k - P.a l / P.c l := by linarith
      field_simp [hsqrt_pos.ne'] at h1 ⊢; linarith
    rw [eq_div_iff hΔa_pos.ne']; linarith
  rw [P.pairReverseVal_def, ← hsqrt_eq, Real.sq_sqrt hq.le]

/-- Single-crossing order reversal at a reverse point: if `q` is a reverse point for `(k, l)` and
`(P.σ k)^2 / P.c k ≤ (P.σ l)^2 / P.c l`, then `k` precedes `l` in `P.tau δ` for all `0 < δ < q`,
and `l` precedes `k` in `P.tau δ` for all `q ≤ δ`. -/
theorem precedesInTau_of_isReversePoint {k l : Fin n} {q : ℝ} (h : P.IsReversePoint k l q)
    (hσ : (P.σ k) ^ 2 / P.c k ≤ (P.σ l) ^ 2 / P.c l) :
    (∀ δ, 0 < δ → δ < q → P.PrecedesInTau δ k l) ∧
      (∀ δ, q ≤ δ → P.PrecedesInTau δ l k) := by
  obtain ⟨hcond, rfl⟩ := h.hasReverseCondition_and_eq_of_le hσ
  exact P.precedesInTau_of_hasReverseCondition h.phi_pos hcond

/-- Unconditional characterization of `P.IsReversePoint k l q` across all CKP instances and all
pairs `(k, l)`. -/
theorem isReversePoint_iff_phi_pos_and_eq_pairReverseVal {k l : Fin n} {q : ℝ} :
    P.IsReversePoint k l q ↔
      0 < P.phi ∧ (P.HasReverseCondition k l ∨ P.HasReverseCondition l k) ∧
        q = P.pairReverseVal k l := by
  constructor
  · intro h
    refine ⟨h.phi_pos, ?_⟩
    rcases le_total ((P.σ k) ^ 2 / P.c k) ((P.σ l) ^ 2 / P.c l) with hle | hle
    · obtain ⟨hcond, hq⟩ := h.hasReverseCondition_and_eq_of_le hle
      exact ⟨Or.inl hcond, hq⟩
    · obtain ⟨hcond, hq⟩ := h.symm.hasReverseCondition_and_eq_of_le hle
      exact ⟨Or.inr hcond, hq.trans (P.pairReverseVal_comm l k)⟩
  · rintro ⟨hphi, hcond | hcond, rfl⟩
    · exact P.isReversePoint_pairReverseVal_of_hasReverseCondition hphi hcond
    · rw [P.pairReverseVal_comm]
      exact (P.isReversePoint_pairReverseVal_of_hasReverseCondition hphi hcond).symm

/-- Every pair of items `(k, l)` admits at most one reverse point. -/
theorem IsReversePoint.unique {P : CKPInstance n} {k l : Fin n} {q₁ q₂ : ℝ}
    (h₁ : P.IsReversePoint k l q₁) (h₂ : P.IsReversePoint k l q₂) : q₁ = q₂ := by
  rw [(P.isReversePoint_iff_phi_pos_and_eq_pairReverseVal.mp h₁).2.2,
    (P.isReversePoint_iff_phi_pos_and_eq_pairReverseVal.mp h₂).2.2]

/-- When `1 / 2 < P.ρ` and `P.HasReverseCondition k l` holds, `q` is a reverse point for `(k, l)`
if and only if `q = P.pairReverseVal k l`. -/
theorem isReversePoint_iff_eq_pairReverseVal {k l : Fin n} (hρ : (1 : ℝ) / 2 < P.ρ)
    (hcond : P.HasReverseCondition k l) {q : ℝ} :
    P.IsReversePoint k l q ↔ q = P.pairReverseVal k l := by
  rw [P.isReversePoint_iff_phi_pos_and_eq_pairReverseVal]
  exact ⟨fun h ↦ h.2.2, fun hq ↦ ⟨P.phi_pos_of_half_lt hρ, Or.inl hcond, hq⟩⟩

/-- When `1 / 2 < P.ρ` and `(P.σ k)^2 / P.c k ≤ (P.σ l)^2 / P.c l`, a reverse point for `(k, l)`
uniquely exists if and only if `P.HasReverseCondition k l` holds. -/
theorem existsUnique_isReversePoint_iff {k l : Fin n}
    (hσ : (P.σ k) ^ 2 / P.c k ≤ (P.σ l) ^ 2 / P.c l) (hρ : (1 : ℝ) / 2 < P.ρ) :
    (∃! q, P.IsReversePoint k l q) ↔ P.HasReverseCondition k l :=
  ⟨fun ⟨_, hq, _⟩ ↦ (hq.hasReverseCondition_and_eq_of_le hσ).1, fun hcond ↦
    ⟨P.pairReverseVal k l, (P.isReversePoint_iff_eq_pairReverseVal hρ hcond).mpr rfl,
      fun _ hq ↦ (P.isReversePoint_iff_eq_pairReverseVal hρ hcond).mp hq⟩⟩

private lemma precedesInTau_iff_of_no_reversePoint_of_le {k l : Fin n}
    (hσ : (P.σ k) ^ 2 / P.c k ≤ (P.σ l) ^ 2 / P.c l) {δ₁ δ₂ : ℝ}
    (hδ₁ : 0 < δ₁) (hδ₁₂ : δ₁ ≤ δ₂)
    (hno : ∀ q ∈ Set.Ioc δ₁ δ₂, ¬ P.IsReversePoint k l q) :
    P.PrecedesInTau δ₁ k l ↔ P.PrecedesInTau δ₂ k l := by
  have hδ₂ : 0 < δ₂ := hδ₁.trans_le hδ₁₂
  rcases eq_or_lt_of_le P.phi_nonneg with hphi0 | hphi_pos
  · have heq := P.tau_eq_of_phi_eq_zero hphi0.symm hδ₁ hδ₂
    simp only [precedesInTau_iff, heq]
  · rcases eq_or_lt_of_le hσ with hσ_eq | hσ_lt
    · rcases lt_trichotomy (P.a k / P.c k) (P.a l / P.c l) with ha_lt | ha_eq | ha_gt
      · have hk_all : ∀ δ, 0 < δ → P.PrecedesInTau δ k l := fun δ hδ ↦ by
          rw [P.precedesInTau_iff_of_pos hδ]; left
          rw [P.paramRatio_lt_iff_of_pos hδ, hσ_eq, sub_self, zero_mul]; linarith
        exact iff_of_true (hk_all δ₁ hδ₁) (hk_all δ₂ hδ₂)
      · have hrat_all : ∀ δ, 0 < δ → P.paramRatio δ l = P.paramRatio δ k := fun δ hδ ↦
          ((P.paramRatio_eq_iff_of_pos hδ).mpr (by rw [hσ_eq, ha_eq]; ring)).symm
        rw [P.precedesInTau_iff_of_pos hδ₁, P.precedesInTau_iff_of_pos hδ₂,
          hrat_all δ₁ hδ₁, hrat_all δ₂ hδ₂, hσ_eq]
        simp only [lt_self_iff_false, true_and, false_or]
      · have hl_all : ∀ δ, 0 < δ → P.PrecedesInTau δ l k := fun δ hδ ↦ by
          rw [P.precedesInTau_iff_of_pos hδ]; left
          rw [P.paramRatio_lt_iff_of_pos hδ, hσ_eq, sub_self, zero_mul]; linarith
        exact iff_of_false (P.precedesInTau_asymm (hl_all δ₁ hδ₁))
          (P.precedesInTau_asymm (hl_all δ₂ hδ₂))
    · rcases le_or_gt (P.a k / P.c k) (P.a l / P.c l) with ha_le | ha_gt
      · have hk_all : ∀ δ, 0 < δ → P.PrecedesInTau δ k l := fun δ hδ ↦ by
          rw [P.precedesInTau_iff_of_pos hδ]; left; rw [P.paramRatio_lt_iff_of_pos hδ]
          have hfac_pos : 0 < P.phi / (2 * Real.sqrt δ) :=
            div_pos hphi_pos (mul_pos zero_lt_two (Real.sqrt_pos.mpr hδ))
          have hneg :
              ((P.σ k) ^ 2 / P.c k - (P.σ l) ^ 2 / P.c l) * (P.phi / (2 * Real.sqrt δ)) < 0 :=
            mul_neg_of_neg_of_pos (by linarith) hfac_pos
          linarith
        exact iff_of_true (hk_all δ₁ hδ₁) (hk_all δ₂ hδ₂)
      · have hcond : P.HasReverseCondition k l := ⟨hσ_lt, ha_gt⟩
        have hrev := P.isReversePoint_pairReverseVal_of_hasReverseCondition hphi_pos hcond
        obtain ⟨hlt, hge⟩ := P.precedesInTau_of_hasReverseCondition hphi_pos hcond
        have hnotMem : P.pairReverseVal k l ∉ Set.Ioc δ₁ δ₂ := fun hm ↦
          hno (P.pairReverseVal k l) hm hrev
        rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hnotMem
        rcases hnotMem with hq_le | hq_gt
        · exact iff_of_false (P.precedesInTau_asymm (hge δ₁ hq_le))
            (P.precedesInTau_asymm (hge δ₂ (hq_le.trans hδ₁₂)))
        · exact iff_of_true (hlt δ₁ hδ₁ (hδ₁₂.trans_lt hq_gt)) (hlt δ₂ hδ₂ hq_gt)

/-- Unconditional pairwise constancy: for any CKP instance `P` (including `ρ = 1 / 2`), any items
`k, l`, and any `0 < δ₁ ≤ δ₂`, if `(δ₁, δ₂]` contains no reverse point of `(k, l)`, then the
relative order of `k` and `l` is identical in `P.tau δ₁` and `P.tau δ₂`. -/
theorem precedesInTau_iff_of_no_reversePoint_in_Ioc {k l : Fin n} {δ₁ δ₂ : ℝ}
    (hδ₁ : 0 < δ₁) (hδ₁₂ : δ₁ ≤ δ₂)
    (hno : ∀ q ∈ Set.Ioc δ₁ δ₂, ¬ P.IsReversePoint k l q) :
    P.PrecedesInTau δ₁ k l ↔ P.PrecedesInTau δ₂ k l := by
  by_cases hkl : k = l
  · subst hkl
    exact iff_of_false (P.precedesInTau_irrefl δ₁ k) (P.precedesInTau_irrefl δ₂ k)
  · rcases le_total ((P.σ k) ^ 2 / P.c k) ((P.σ l) ^ 2 / P.c l) with hle | hle
    · exact P.precedesInTau_iff_of_no_reversePoint_of_le hle hδ₁ hδ₁₂ hno
    · have hno' : ∀ q ∈ Set.Ioc δ₁ δ₂, ¬ P.IsReversePoint l k q :=
        fun q hq hrev ↦ hno q hq hrev.symm
      have hsymm := P.precedesInTau_iff_of_no_reversePoint_of_le hle hδ₁ hδ₁₂ hno'
      rw [← P.not_precedesInTau_iff_of_ne hkl, ← P.not_precedesInTau_iff_of_ne hkl] at hsymm
      exact ⟨fun h1 ↦ by_contra fun h2 ↦ hsymm.mpr h2 h1,
        fun h2 ↦ by_contra fun h1 ↦ hsymm.mp h1 h2⟩

end ReversePointTheory

section CandidateFinset

variable {n : ℕ} (P : CKPInstance n)

/-! ### Finite set of reverse points `Q`, candidate set `Δ`, and sufficiency -/

/-- The finite set `Q` of all reverse points across all pairs of items in `P`. -/
noncomputable def reversePointFinset : Finset ℝ :=
  if P.phi = 0 then ∅
  else ((Finset.univ ×ˢ Finset.univ).filter
    (fun p : Fin n × Fin n ↦ P.HasReverseCondition p.1 p.2)).image
    (fun p ↦ P.pairReverseVal p.1 p.2)

/-- Definitional formula for `CKPInstance.reversePointFinset`. -/
theorem reversePointFinset_def :
    P.reversePointFinset =
      if P.phi = 0 then ∅
      else ((Finset.univ ×ˢ Finset.univ).filter
        (fun p : Fin n × Fin n ↦ P.HasReverseCondition p.1 p.2)).image
        (fun p ↦ P.pairReverseVal p.1 p.2) := rfl

/-- Membership characterization for `CKPInstance.reversePointFinset`: `q ∈ P.reversePointFinset`
if and only if `q` is a reverse point for some pair `(k, l)`. -/
@[simp, grind =] theorem mem_reversePointFinset_iff {q : ℝ} :
    q ∈ P.reversePointFinset ↔ ∃ k l : Fin n, P.IsReversePoint k l q := by
  rw [reversePointFinset_def]; split_ifs with hphi0
  · simp only [Finset.notMem_empty, false_iff]; exact fun ⟨_, _, hrev⟩ ↦ hrev.phi_pos.ne' hphi0
  · have hphi_pos : 0 < P.phi := lt_of_le_of_ne P.phi_nonneg (Ne.symm hphi0)
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
      Prod.exists]
    refine ⟨fun ⟨k, l, hcond, hq⟩ ↦ ⟨k, l, hq ▸
      P.isReversePoint_pairReverseVal_of_hasReverseCondition hphi_pos hcond⟩, ?_⟩
    rintro ⟨k, l, hrev⟩
    rcases (P.isReversePoint_iff_phi_pos_and_eq_pairReverseVal.mp hrev).2 with ⟨hc | hc, rfl⟩
    · exact ⟨k, l, hc, rfl⟩
    · exact ⟨l, k, hc, P.pairReverseVal_comm l k⟩

/-- Every element of `P.reversePointFinset` is strictly positive. -/
theorem pos_of_mem_reversePointFinset {q : ℝ} (hq : q ∈ P.reversePointFinset) : 0 < q :=
  let ⟨_, _, hrev⟩ := P.mem_reversePointFinset_iff.mp hq; hrev.pos

/-- There are at most `n * (n - 1) / 2` reverse points in `P.reversePointFinset`, since each
unordered 2-element subset `{k, l}` satisfies `HasReverseCondition` in at most one orientation. -/
theorem card_reversePointFinset_le : P.reversePointFinset.card ≤ n * (n - 1) / 2 := by
  rw [reversePointFinset_def]
  split_ifs with hphi0
  · simp
  · let S := (Finset.univ ×ˢ Finset.univ).filter
      (fun p : Fin n × Fin n ↦ P.HasReverseCondition p.1 p.2)
    have hcard_S : S.card ≤ n * (n - 1) / 2 := by
      have hmaps : ∀ p ∈ S,
          ({p.1, p.2} : Finset (Fin n)) ∈ (Finset.univ : Finset (Fin n)).powersetCard 2 := by
        intro p hp
        have hcond : P.HasReverseCondition p.1 p.2 := (Finset.mem_filter.mp hp).2
        exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hcond.ne⟩
      have hinj : Set.InjOn (fun p : Fin n × Fin n ↦ ({p.1, p.2} : Finset (Fin n))) S := by
        intro p₁ hp₁ p₂ hp₂ (heq : ({p₁.1, p₁.2} : Finset (Fin n)) = {p₂.1, p₂.2})
        have hc₁ : P.HasReverseCondition p₁.1 p₁.2 := (Finset.mem_filter.mp hp₁).2
        have hc₂ : P.HasReverseCondition p₂.1 p₂.2 := (Finset.mem_filter.mp hp₂).2
        have hm₁ : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Fin n)) := heq ▸ Finset.mem_insert_self _ _
        have hm₂ : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Fin n)) :=
          heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm₁ hm₂
        rcases hm₁ with h11 | h12 <;> rcases hm₂ with h21 | h22
        · exact False.elim (hc₁.ne (h11.trans h21.symm))
        · exact Prod.ext h11 h22
        · exact False.elim (hc₂.asymm (h12 ▸ h21 ▸ hc₁))
        · exact False.elim (hc₁.ne (h12.trans h22.symm))
      calc
        S.card ≤ ((Finset.univ : Finset (Fin n)).powersetCard 2).card :=
          Finset.card_le_card_of_injOn _ hmaps hinj
        _ = n.choose 2 := by rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
        _ = n * (n - 1) / 2 := Nat.choose_two_right n
    exact Finset.card_image_le.trans hcard_S

/-- If `0 < δ₁ ≤ δ₂` and no reverse point in `P.reversePointFinset` lies in `(δ₁, δ₂]`, then
`P.tau δ₁ = P.tau δ₂`. -/
theorem tau_eq_of_disjoint_Ioc_reversePointFinset {δ₁ δ₂ : ℝ}
    (hδ₁ : 0 < δ₁) (hδ₁₂ : δ₁ ≤ δ₂)
    (hdisj : ∀ q ∈ P.reversePointFinset, q ∉ Set.Ioc δ₁ δ₂) :
    P.tau δ₁ = P.tau δ₂ :=
  P.tau_eq_iff_forall_precedesInTau.mpr fun k l ↦
    P.precedesInTau_iff_of_no_reversePoint_in_Ioc hδ₁ hδ₁₂ fun q hq hrev ↦
      hdisj q (P.mem_reversePointFinset_iff.mpr ⟨k, l, hrev⟩) hq

/-- A positive parameter `γ` is a valid sub-minimum representative for `P` if `0 < γ` and `γ < q`
for every reverse point `q ∈ P.reversePointFinset`. -/
def IsValidGamma (γ : ℝ) : Prop := 0 < γ ∧ ∀ q ∈ P.reversePointFinset, γ < q

/-- Definitional formula for `CKPInstance.IsValidGamma`. -/
theorem isValidGamma_def (γ : ℝ) :
    P.IsValidGamma γ = (0 < γ ∧ ∀ q ∈ P.reversePointFinset, γ < q) := rfl

/-- Characterization of `CKPInstance.IsValidGamma`. -/
@[simp, grind =] theorem isValidGamma_iff {γ : ℝ} :
    P.IsValidGamma γ ↔ 0 < γ ∧ ∀ q ∈ P.reversePointFinset, γ < q := Iff.rfl

/-- Canonical choice of `γ`: half the minimum reverse point when `P.reversePointFinset` is nonempty,
and `1` when `P.reversePointFinset` is empty. -/
noncomputable def defaultGamma : ℝ :=
  if h : P.reversePointFinset.Nonempty then P.reversePointFinset.min' h / 2 else 1

/-- Definitional formula for `CKPInstance.defaultGamma`. -/
theorem defaultGamma_def :
    P.defaultGamma =
      if h : P.reversePointFinset.Nonempty then P.reversePointFinset.min' h / 2 else 1 := rfl

/-- The canonical choice `P.defaultGamma` satisfies `P.IsValidGamma`. -/
theorem isValidGamma_defaultGamma : P.IsValidGamma P.defaultGamma := by
  rw [isValidGamma_iff, defaultGamma_def]; split_ifs with hne
  · have hm_pos : 0 < P.reversePointFinset.min' hne :=
      P.pos_of_mem_reversePointFinset (Finset.min'_mem _ hne)
    exact ⟨half_pos hm_pos, fun q hq ↦ (half_lt_self hm_pos).trans_le (Finset.min'_le _ q hq)⟩
  · exact ⟨zero_lt_one, fun q hq ↦ False.elim (hne ⟨q, hq⟩)⟩

/-- The finite candidate parameter set `Δ = {0, γ} ∪ Q` sufficient to enumerate all distinct
canonical sequences `P.tau δ` for `δ ≥ 0`. -/
noncomputable def deltaCandFinset (γ : ℝ) : Finset ℝ := insert 0 (insert γ P.reversePointFinset)

/-- Definitional formula for `CKPInstance.deltaCandFinset`. -/
theorem deltaCandFinset_def (γ : ℝ) :
    P.deltaCandFinset γ = insert 0 (insert γ P.reversePointFinset) := rfl

/-- Membership characterization for `CKPInstance.deltaCandFinset`. -/
@[simp, grind =] theorem mem_deltaCandFinset_iff {γ q : ℝ} :
    q ∈ P.deltaCandFinset γ ↔ q = 0 ∨ q = γ ∨ q ∈ P.reversePointFinset := by
  simp only [deltaCandFinset_def, Finset.mem_insert]

/-- `P.deltaCandFinset γ` is nonempty (since it contains `0`). -/
theorem deltaCandFinset_nonempty (γ : ℝ) : (P.deltaCandFinset γ).Nonempty :=
  ⟨0, P.mem_deltaCandFinset_iff.mpr (Or.inl rfl)⟩

/-- When `P.IsValidGamma γ`, every element of `P.deltaCandFinset γ` is nonnegative. -/
theorem nonneg_of_mem_deltaCandFinset {γ q : ℝ} (hγ : P.IsValidGamma γ)
    (hq : q ∈ P.deltaCandFinset γ) : 0 ≤ q := by
  rcases P.mem_deltaCandFinset_iff.mp hq with rfl | rfl | hmem
  · exact le_rfl
  · exact hγ.1.le
  · exact (P.pos_of_mem_reversePointFinset hmem).le

/-- The candidate set `P.deltaCandFinset γ` has cardinality at most `n * (n - 1) / 2 + 2`. -/
theorem card_deltaCandFinset_le (γ : ℝ) :
    (P.deltaCandFinset γ).card ≤ n * (n - 1) / 2 + 2 := by
  have hQ := P.card_reversePointFinset_le
  rw [deltaCandFinset_def]
  calc
    (insert 0 (insert γ P.reversePointFinset)).card
        ≤ (insert γ P.reversePointFinset).card + 1 := Finset.card_insert_le _ _
    _ ≤ (P.reversePointFinset.card + 1) + 1 :=
        Nat.add_le_add_right (Finset.card_insert_le _ _) 1
    _ ≤ n * (n - 1) / 2 + 2 := by omega

/-- Candidate-set sufficiency for `τ(δ)`: for every CKP instance `P`, every valid `γ`, and every
`δ ≥ 0`, there exists `q ∈ P.deltaCandFinset γ` such that `P.tau δ = P.tau q`. -/
theorem exists_mem_deltaCandFinset_tau_eq {γ : ℝ} (hγ : P.IsValidGamma γ) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∃ q ∈ P.deltaCandFinset γ, P.tau δ = P.tau q := by
  rcases eq_or_lt_of_le hδ with rfl | hδ_pos
  · exact ⟨0, P.mem_deltaCandFinset_iff.mpr (Or.inl rfl), rfl⟩
  · let S := P.reversePointFinset.filter (fun q ↦ q ≤ δ)
    by_cases hS : S.Nonempty
    · obtain ⟨hqₘ_Q, hqₘ_le⟩ := Finset.mem_filter.mp (Finset.max'_mem S hS)
      refine ⟨S.max' hS, P.mem_deltaCandFinset_iff.mpr (Or.inr (Or.inr hqₘ_Q)),
        (P.tau_eq_of_disjoint_Ioc_reversePointFinset (P.pos_of_mem_reversePointFinset hqₘ_Q)
          hqₘ_le fun q hq ⟨hgt, hle⟩ ↦
            hgt.not_ge (Finset.le_max' S q (Finset.mem_filter.mpr ⟨hq, hle⟩))).symm⟩
    · refine ⟨γ, P.mem_deltaCandFinset_iff.mpr (Or.inr (Or.inl rfl)), ?_⟩
      have hδ_lt_all : ∀ q ∈ P.reversePointFinset, δ < q := fun q hq ↦
        by_contra fun hle ↦ hS ⟨q, Finset.mem_filter.mpr ⟨hq, not_lt.mp hle⟩⟩
      rcases le_total δ γ with hδγ | hγδ
      · exact P.tau_eq_of_disjoint_Ioc_reversePointFinset hδ_pos hδγ
          fun q hq ⟨_, hle⟩ ↦ (hγ.2 q hq).not_ge hle
      · exact (P.tau_eq_of_disjoint_Ioc_reversePointFinset hγ.1 hγδ
          fun q hq ⟨_, hle⟩ ↦ (hδ_lt_all q hq).not_ge hle).symm

/-- Every parametric solution `P.paramSol δ` with `δ ≥ 0` is realized at some candidate parameter
`q ∈ P.deltaCandFinset γ`. -/
theorem exists_mem_deltaCandFinset_paramSol_eq_of_nonneg {γ : ℝ} (hγ : P.IsValidGamma γ)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    ∃ q ∈ P.deltaCandFinset γ, P.paramSol q = P.paramSol δ := by
  obtain ⟨q, hq, htau⟩ := P.exists_mem_deltaCandFinset_tau_eq hγ hδ
  exact ⟨q, hq, by rw [P.paramSol_def, P.paramSol_def, htau]⟩

/-- For any optimal solution `xStar` of the non-convex relaxation and any valid `γ`, there exists
`qStar ∈ P.deltaCandFinset γ` such that `P.paramSol qStar = P.paramSol (P.varSum xStar)` and
`P.paramSol qStar` is optimal for `P.feasibleNC`. -/
theorem exists_mem_deltaCandFinset_paramSol_eq {γ : ℝ} (hγ : P.IsValidGamma γ)
    {xStar : Fin n → ℝ} (hxStar : xStar ∈ P.feasibleNC)
    (hoptStar : IsMaxOn P.obj P.feasibleNC xStar) :
    ∃ qStar ∈ P.deltaCandFinset γ,
      P.paramSol qStar = P.paramSol (P.varSum xStar) ∧
        IsMaxOn P.obj P.feasibleNC (P.paramSol qStar) := by
  obtain ⟨qStar, hqStar, hsol⟩ := P.exists_mem_deltaCandFinset_paramSol_eq_of_nonneg hγ
    (P.varSum_isMaxOn_paramSol_Ici hxStar hoptStar).1
  exact ⟨qStar, hqStar, hsol, hsol ▸ P.paramSol_isMaxOn_feasibleNC hxStar hoptStar⟩

/-- Finite candidate optimality: for every CKP instance `P` and every valid `γ`, the finite set
`P.deltaCandFinset γ` contains a parameter `qStar` whose greedy packing `P.paramSol qStar` solves
the non-convex relaxation and achieves `P.zNC`. -/
theorem exists_mem_deltaCandFinset_isMaxOn_feasibleNC {γ : ℝ} (hγ : P.IsValidGamma γ) :
    ∃ qStar ∈ P.deltaCandFinset γ,
      IsMaxOn P.obj P.feasibleNC (P.paramSol qStar) ∧ P.obj (P.paramSol qStar) = P.zNC := by
  obtain ⟨xStar, hxStar, hoptStar⟩ := P.exists_isMaxOn_feasibleNC
  obtain ⟨qStar, hqStar, -, hoptQ⟩ := P.exists_mem_deltaCandFinset_paramSol_eq hγ hxStar hoptStar
  exact ⟨qStar, hqStar, hoptQ,
    (P.isMaxOn_feasibleNC_iff_obj_eq_zNC (P.paramSol_mem_feasibleNC qStar)).mp hoptQ⟩

end CandidateFinset

end CKPInstance

/-! ### Boundary counterexample at `ρ = 1 / 2` -/

/-- A concrete 2-item CKP instance with probability threshold `ρ = 1 / 2` (so `Φ⁻¹(ρ) = 0`),
profits `(1, 1)`, mean weights `(2, 1)`, standard deviations `(1, 2)`, and capacity `5 / 2`,
satisfying all standing CKP assumptions. -/
noncomputable def rhoHalfCounterexample : CKPInstance 2 where
  c := ![1, 1]
  a := ![2, 1]
  σ := ![1, 2]
  b := 5 / 2
  ρ := 1 / 2
  c_pos := fun j ↦ by fin_cases j <;> norm_num
  a_pos := fun j ↦ by fin_cases j <;> norm_num
  σ_nonneg := fun j ↦ by fin_cases j <;> norm_num
  b_pos := by norm_num
  ρ_ge_half := le_rfl
  ρ_lt_one := by norm_num
  sum_gt_b := by
    rw [ProbabilityTheory.stdNormalQuantile_one_half, zero_mul, add_zero]
    simp [Fin.sum_univ_two]
    norm_num
  single_le_b := fun j ↦ by
    rw [ProbabilityTheory.stdNormalQuantile_one_half, zero_mul, add_zero]
    fin_cases j <;> norm_num

/-- On `rhoHalfCounterexample`, the standard normal quantile `Φ⁻¹(1 / 2)` vanishes. -/
theorem rhoHalfCounterexample_phi : rhoHalfCounterexample.phi = 0 := by
  rw [CKPInstance.phi_def]
  exact ProbabilityTheory.stdNormalQuantile_one_half

/-- On `rhoHalfCounterexample` (`ρ = 1 / 2`), items `0` and `1` satisfy
`HasReverseCondition 0 1` (`σ_0^2 / c_0 = 1 < 4 = σ_1^2 / c_1` and
`a_1 / c_1 = 1 < 2 = a_0 / c_0`), yet no reverse point exists for `(0, 1)`. -/
theorem rhoHalfCounterexample_hasReverseCondition_and_no_reversePoint :
    rhoHalfCounterexample.HasReverseCondition 0 1 ∧
      ¬ ∃ q, rhoHalfCounterexample.IsReversePoint 0 1 q := by
  refine ⟨?_, fun ⟨_, hq⟩ ↦ hq.phi_pos.ne' rhoHalfCounterexample_phi⟩
  rw [CKPInstance.hasReverseCondition_iff]
  change (1 : ℝ) ^ 2 / 1 < 2 ^ 2 / 1 ∧ 1 / 1 < 2 / 1
  norm_num

/-- On `rhoHalfCounterexample`, the finite set of reverse points is empty. -/
theorem rhoHalfCounterexample_reversePointFinset :
    rhoHalfCounterexample.reversePointFinset = ∅ := by
  rw [CKPInstance.reversePointFinset_def, ite_eq_left rhoHalfCounterexample_phi]

/-! ### Concrete 3-item discontinuity example with reverse points `{1, 4, 9}` -/

/-- The 3-item CKP instance with `Φ⁻¹(ρ) = 2` (`ρ = Φ(2)`), profits `(1, 1, 1)`, mean weights
`(2, 3, 5 / 2)`, squared standard deviations `(3, 1, 3 / 2)` (i.e., `σ = (√3, 1, √(3 / 2))`), and
capacity `b = 6`. -/
noncomputable def exam2Instance : CKPInstance 3 where
  c := ![1, 1, 1]
  a := ![2, 3, 5 / 2]
  σ := ![Real.sqrt 3, 1, Real.sqrt (3 / 2)]
  b := 6
  ρ := ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) 2
  c_pos := fun j ↦ by fin_cases j <;> norm_num
  a_pos := fun j ↦ by fin_cases j <;> norm_num
  σ_nonneg := fun j ↦ by
    fin_cases j
    · exact Real.sqrt_nonneg 3
    · exact zero_le_one
    · exact Real.sqrt_nonneg (3 / 2)
  b_pos := by norm_num
  ρ_ge_half := by
    rw [← TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
    exact (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero zero_lt_two).le
  ρ_lt_one := TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero 2
  sum_gt_b := by
    rw [ProbabilityTheory.stdNormalQuantile_cdf_gaussianReal]
    have ha : ∑ j : Fin 3, (![2, 3, 5 / 2] : Fin 3 → ℝ) j = 15 / 2 := by
      simp [Fin.sum_univ_three]; norm_num
    linarith [ha, mul_nonneg zero_le_two (Real.sqrt_nonneg
      (∑ j : Fin 3, ((![Real.sqrt 3, 1, Real.sqrt (3 / 2)] : Fin 3 → ℝ) j) ^ 2))]
  single_le_b := fun j ↦ by
    rw [ProbabilityTheory.stdNormalQuantile_cdf_gaussianReal]; fin_cases j
    · dsimp; linarith [(Real.sqrt_le_sqrt (by norm_num : (3 : ℝ) ≤ 2 ^ 2)).trans_eq
        (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2))]
    · dsimp; norm_num
    · dsimp; linarith [(Real.sqrt_le_sqrt (by norm_num : (3 / 2 : ℝ) ≤ (7 / 4) ^ 2)).trans_eq
        (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 4))]

/-- `exam2Instance` has standard normal quantile `Φ⁻¹(ρ) = 2`. -/
theorem exam2Instance_phi : exam2Instance.phi = 2 :=
  ProbabilityTheory.stdNormalQuantile_cdf_gaussianReal 2

private lemma exam2Instance_σ_sq :
    (exam2Instance.σ 0) ^ 2 = 3 ∧
      (exam2Instance.σ 1) ^ 2 = 1 ∧
      (exam2Instance.σ 2) ^ 2 = 3 / 2 :=
  ⟨by change (Real.sqrt 3) ^ 2 = 3; exact Real.sq_sqrt (by norm_num),
    by change (1 : ℝ) ^ 2 = 1; norm_num,
    by change (Real.sqrt (3 / 2)) ^ 2 = 3 / 2; exact Real.sq_sqrt (by norm_num)⟩

/-- Explicit formulas for the three parametric ratios `p_1(δ), p_2(δ), p_3(δ)` (0-indexed as
`0, 1, 2`) of `exam2Instance` when `0 < δ`. -/
theorem exam2Instance_paramRatio_of_pos {δ : ℝ} (hδ : 0 < δ) :
    exam2Instance.paramRatio δ 0 = 1 / (2 + 3 / Real.sqrt δ) ∧
      exam2Instance.paramRatio δ 1 = 1 / (3 + 1 / Real.sqrt δ) ∧
      exam2Instance.paramRatio δ 2 = 1 / (5 / 2 + (3 / 2) / Real.sqrt δ) := by
  have hsqrt : Real.sqrt δ ≠ 0 := (Real.sqrt_pos.mpr hδ).ne'
  obtain ⟨hσ0, hσ1, hσ2⟩ := exam2Instance_σ_sq
  refine ⟨?_, ?_, ?_⟩
  · rw [CKPInstance.paramRatio_def, CKPInstance.paramWeight_of_pos _ hδ, exam2Instance_phi, hσ0]
    change (1 : ℝ) / (2 + 2 / (2 * Real.sqrt δ) * 3) = _; congr 1; field_simp [hsqrt]
  · rw [CKPInstance.paramRatio_def, CKPInstance.paramWeight_of_pos _ hδ, exam2Instance_phi, hσ1]
    change (1 : ℝ) / (3 + 2 / (2 * Real.sqrt δ) * 1) = _; congr 1; field_simp [hsqrt]
  · rw [CKPInstance.paramRatio_def, CKPInstance.paramWeight_of_pos _ hδ, exam2Instance_phi, hσ2]
    change (1 : ℝ) / (5 / 2 + 2 / (2 * Real.sqrt δ) * (3 / 2)) = _; congr 1; field_simp [hsqrt]

private lemma exam2Instance_pairs :
    (exam2Instance.HasReverseCondition 1 2 ∧ exam2Instance.pairReverseVal 1 2 = 1) ∧
      (exam2Instance.HasReverseCondition 1 0 ∧ exam2Instance.pairReverseVal 1 0 = 4) ∧
      (exam2Instance.HasReverseCondition 2 0 ∧ exam2Instance.pairReverseVal 2 0 = 9) := by
  obtain ⟨hσ0, hσ1, hσ2⟩ := exam2Instance_σ_sq
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [CKPInstance.hasReverseCondition_iff, hσ1, hσ2]
    change (1 : ℝ) / 1 < (3 / 2) / 1 ∧ (5 / 2) / 1 < 3 / 1; norm_num
  · rw [CKPInstance.pairReverseVal_def, exam2Instance_phi, hσ1, hσ2]
    change ((2 / 2) * ((3 / 2) / 1 - 1 / 1) / (3 / 1 - (5 / 2) / 1)) ^ 2 = (1 : ℝ); norm_num
  · rw [CKPInstance.hasReverseCondition_iff, hσ1, hσ0]
    change (1 : ℝ) / 1 < 3 / 1 ∧ 2 / 1 < 3 / 1; norm_num
  · rw [CKPInstance.pairReverseVal_def, exam2Instance_phi, hσ1, hσ0]
    change ((2 / 2) * (3 / 1 - 1 / 1) / (3 / 1 - 2 / 1)) ^ 2 = (4 : ℝ); norm_num
  · rw [CKPInstance.hasReverseCondition_iff, hσ2, hσ0]
    change (3 / 2 : ℝ) / 1 < 3 / 1 ∧ 2 / 1 < (5 / 2) / 1; norm_num
  · rw [CKPInstance.pairReverseVal_def, exam2Instance_phi, hσ2, hσ0]
    change ((2 / 2) * (3 / 1 - (3 / 2) / 1) / ((5 / 2) / 1 - 2 / 1)) ^ 2 = (9 : ℝ); norm_num

/-- At the reverse points `1`, `4`, and `9`, `exam2Instance` satisfies `p_2(1) = p_3(1)`,
`p_1(4) = p_2(4)`, and `p_1(9) = p_3(9)` (0-indexed as `(1, 2)`, `(0, 1)`, and `(0, 2)`). -/
theorem exam2Instance_paramRatio_eq_at_reversePoints :
    exam2Instance.paramRatio 1 1 = exam2Instance.paramRatio 1 2 ∧
      exam2Instance.paramRatio 4 0 = exam2Instance.paramRatio 4 1 ∧
      exam2Instance.paramRatio 9 0 = exam2Instance.paramRatio 9 2 := by
  have hphi : 0 < exam2Instance.phi := by rw [exam2Instance_phi]; norm_num
  obtain ⟨⟨hc12, hv12⟩, ⟨hc10, hv10⟩, ⟨hc20, hv20⟩⟩ := exam2Instance_pairs
  exact ⟨hv12 ▸ exam2Instance.paramRatio_pairReverseVal_eq hphi hc12,
    hv10 ▸ (exam2Instance.paramRatio_pairReverseVal_eq hphi hc10).symm,
    hv20 ▸ (exam2Instance.paramRatio_pairReverseVal_eq hphi hc20).symm⟩

private lemma exam2Instance_pairReverseVal_mem {k l : Fin 3}
    (hcond : exam2Instance.HasReverseCondition k l) :
    exam2Instance.pairReverseVal k l = 1 ∨
      exam2Instance.pairReverseVal k l = 4 ∨
      exam2Instance.pairReverseVal k l = 9 := by
  obtain ⟨hσ0, hσ1, hσ2⟩ := exam2Instance_σ_sq
  obtain ⟨⟨_, hv12⟩, ⟨_, hv10⟩, ⟨_, hv20⟩⟩ := exam2Instance_pairs
  have hn01 : ¬ exam2Instance.HasReverseCondition 0 1 := fun h ↦ by
    rw [CKPInstance.hasReverseCondition_iff, hσ0, hσ1] at h
    change (3 : ℝ) / 1 < 1 / 1 ∧ _ at h; norm_num at h
  have hn02 : ¬ exam2Instance.HasReverseCondition 0 2 := fun h ↦ by
    rw [CKPInstance.hasReverseCondition_iff, hσ0, hσ2] at h
    change (3 : ℝ) / 1 < (3 / 2) / 1 ∧ _ at h; norm_num at h
  have hn21 : ¬ exam2Instance.HasReverseCondition 2 1 := fun h ↦ by
    rw [CKPInstance.hasReverseCondition_iff, hσ2, hσ1] at h
    change (3 / 2 : ℝ) / 1 < 1 / 1 ∧ _ at h; norm_num at h
  rcases k with ⟨_ | _ | _ | k, hk⟩
  · rcases l with ⟨_ | _ | _ | l, hl⟩
    · exact False.elim (hcond.ne rfl)
    · exact False.elim (hn01 hcond)
    · exact False.elim (hn02 hcond)
    · omega
  · rcases l with ⟨_ | _ | _ | l, hl⟩
    · exact Or.inr (Or.inl hv10)
    · exact False.elim (hcond.ne rfl)
    · exact Or.inl hv12
    · omega
  · rcases l with ⟨_ | _ | _ | l, hl⟩
    · exact Or.inr (Or.inr hv20)
    · exact False.elim (hn21 hcond)
    · exact False.elim (hcond.ne rfl)
    · omega
  · omega

/-- The finite set of reverse points of `exam2Instance` is `{1, 4, 9}`. -/
theorem exam2Instance_reversePointFinset :
    exam2Instance.reversePointFinset = {1, 4, 9} := by
  have hphi : 0 < exam2Instance.phi := by rw [exam2Instance_phi]; norm_num
  obtain ⟨⟨hc12, hv12⟩, ⟨hc10, hv10⟩, ⟨hc20, hv20⟩⟩ := exam2Instance_pairs
  ext q
  simp only [CKPInstance.mem_reversePointFinset_iff, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun ⟨k, l, hrev⟩ ↦ ?_, ?_⟩
  · rcases (exam2Instance.isReversePoint_iff_phi_pos_and_eq_pairReverseVal.mp hrev).2 with
      ⟨hcond | hcond, rfl⟩
    · exact exam2Instance_pairReverseVal_mem hcond
    · exact exam2Instance.pairReverseVal_comm k l ▸ exam2Instance_pairReverseVal_mem hcond
  · rintro (rfl | rfl | rfl)
    · exact ⟨1, 2, hv12 ▸ exam2Instance.isReversePoint_pairReverseVal_of_hasReverseCondition hphi
        hc12⟩
    · exact ⟨1, 0, hv10 ▸ exam2Instance.isReversePoint_pairReverseVal_of_hasReverseCondition hphi
        hc10⟩
    · exact ⟨2, 0, hv20 ▸ exam2Instance.isReversePoint_pairReverseVal_of_hasReverseCondition hphi
        hc20⟩

private lemma tau_fin3_eq_of_precedes {P : CKPInstance 3} {δ : ℝ} {i₀ i₁ i₂ : Fin 3}
    (h01 : P.PrecedesInTau δ i₀ i₁) (h12 : P.PrecedesInTau δ i₁ i₂) :
    (P.tau δ : Fin 3 → Fin 3) = ![i₀, i₁, i₂] := by
  rw [P.precedesInTau_iff] at h01 h12
  have ha : (P.tau δ).symm i₀ = 0 := Fin.ext (by omega)
  have hb : (P.tau δ).symm i₁ = 1 := Fin.ext (by omega)
  have hc : (P.tau δ).symm i₂ = 2 := Fin.ext (by omega)
  have h0 : P.tau δ 0 = i₀ := by rw [← ha, Equiv.apply_symm_apply]
  have h1 : P.tau δ 1 = i₁ := by rw [← hb, Equiv.apply_symm_apply]
  have h2 : P.tau δ 2 = i₂ := by rw [← hc, Equiv.apply_symm_apply]
  funext j; rcases j with ⟨_ | _ | _ | j, hj⟩
  · exact h0
  · exact h1
  · exact h2
  · omega

/-- Explicit piecewise formula for `exam2Instance.tau δ` across the four intervals `(0, 1)`,
`[1, 4)`, `[4, 9)`, and `[9, ∞)` (0-indexed as `![1, 2, 0]`, `![2, 1, 0]`, `![2, 0, 1]`, and
`![0, 2, 1]`, corresponding to 1-indexed `(2, 3, 1)`, `(3, 2, 1)`, `(3, 1, 2)`, and `(1, 3, 2)`). -/
theorem exam2Instance_tau_of_pos {δ : ℝ} (hδ : 0 < δ) :
    (exam2Instance.tau δ : Fin 3 → Fin 3) =
      if δ < 1 then ![1, 2, 0] else if δ < 4 then ![2, 1, 0]
      else if δ < 9 then ![2, 0, 1] else ![0, 2, 1] := by
  have hphi : 0 < exam2Instance.phi := by rw [exam2Instance_phi]; norm_num
  obtain ⟨⟨hc12, hv12⟩, ⟨hc10, hv10⟩, ⟨hc20, hv20⟩⟩ := exam2Instance_pairs
  obtain ⟨h12_lt, h12_ge⟩ := exam2Instance.precedesInTau_of_hasReverseCondition hphi hc12
  obtain ⟨h10_lt, h10_ge⟩ := exam2Instance.precedesInTau_of_hasReverseCondition hphi hc10
  obtain ⟨h20_lt, h20_ge⟩ := exam2Instance.precedesInTau_of_hasReverseCondition hphi hc20
  rw [hv12] at h12_lt h12_ge; rw [hv10] at h10_lt h10_ge; rw [hv20] at h20_lt h20_ge
  split_ifs with hlt1 hlt4 hlt9
  · exact tau_fin3_eq_of_precedes (h12_lt δ hδ hlt1) (h20_lt δ hδ (by linarith))
  · exact tau_fin3_eq_of_precedes (h12_ge δ (not_lt.mp hlt1)) (h10_lt δ hδ hlt4)
  · exact tau_fin3_eq_of_precedes (h20_lt δ hδ hlt9) (h10_ge δ (not_lt.mp hlt4))
  · exact tau_fin3_eq_of_precedes (h20_ge δ (not_lt.mp hlt9)) (h12_ge δ (by linarith))

end Papers.arxiv_2403_06686
