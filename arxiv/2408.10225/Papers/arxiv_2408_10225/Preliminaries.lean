module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Abderrahman Baza, Mohamed Rossafi, "On the stability of radical functional equation in modular
space", arXiv:2408.10225 (v1), https://arxiv.org/abs/2408.10225v1. Original paper copyright (c)
2024 Abderrahman Baza, Mohamed Rossafi, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Analysis.ModularSpace.Instances

import Mathlib.Order.Filter.ENNReal

/-!
# Finite Real-Valued Modulars and Modular Space Preliminaries

This module formalizes the modular-space preliminaries of Section 1 of Abderrahman Baza and
Mohamed Rossafi, *On the stability of radical functional equation in modular space*
(`arXiv:2408.10225v1`), complementing `Papers.arxiv-2408.10225.RadicalEquation`.

While `FunctionModular` in `PaperLib.Analysis.ModularSpace.Basic` models extended-real modulars
$\rho : Y \to [0, \infty]$ (`ℝ≥0∞`, needed for the Luxemburg-type function-space modular in
Section 4), Section 1 of `arXiv:2408.10225v1` introduces finite real-valued modulars
$\rho_0 : Y \to [0, \infty)$ on an arbitrary real vector space $Y$. We provide paper-aligned
predicates `FunctionModular.IsRealModular` and `FunctionModular.IsRealConvexModular` on
`ρ₀ : Y → ℝ`, embed them canonically into `FunctionModular ℝ Y` via `FunctionModular.ofRealFun`,
define the real modular vector space `FunctionModular.realModularSpace`, real modular convergence,
Cauchy sequences, sequential completeness, the Fatou property, and the $\Delta_k$ / $\Delta_2$
growth conditions with exact equivalence theorems (`_iff`) to `FunctionModular`, and establish all
calculus, convergence, sharpness, and counterexample results from Section 1.

## Main declarations

* `FunctionModular.IsRealModular`, `FunctionModular.IsRealConvexModular`,
  `FunctionModular.IsRealConvexModular.isRealModular`: finite real-valued modular and convex
  modular predicates on `ρ₀ : Y → ℝ` over a real vector space `Y`.
* `FunctionModular.IsRealModular.toFunctionModular`, `FunctionModular.IsRealConvexModular.isConvex`,
  `FunctionModular.IsRealModular.isConvex_toFunctionModular_iff`: canonical `FunctionModular ℝ Y`
  embedding and exact convexity equivalence.
* `FunctionModular.realModularSpace`, `FunctionModular.realModularSpace_eq_space`,
  `FunctionModular.IsRealConvexModular.realModularSpace_eq_top`: real modular subspace
  $Y_{\rho_0} = \{u \in Y : \rho_0(\lambda u) \to 0 \text{ as } \lambda \to 0\}$ and agreement with
  `FunctionModular.space`.
* `FunctionModular.RealTendsto`, `FunctionModular.IsRealCauchySeq`,
  `FunctionModular.IsRealComplete`, `FunctionModular.IsRealCompleteSpace`,
  `FunctionModular.HasRealFatouProperty`, `FunctionModular.HasRealGlobalFatou`,
  `FunctionModular.HasRealDeltaK`, `FunctionModular.HasRealDelta2`: real-valued modular
  convergence, Cauchy, completeness, Fatou, and $\Delta_k$ / $\Delta_2$ predicates with exact
  `_iff` equivalences to `FunctionModular`.
* `FunctionModular.tendsto_add_const_realModular`,
  `FunctionModular.tendsto_add_const_realModular_iff`,
  `FunctionModular.tendsto_smul_add_smul_realModular`,
  `FunctionModular.subconvex_ge_one_empty_and_normModular_witness`: translation invariance and
  subconvex combination preservation of modular convergence, together with emptiness of the literal
  $\alpha, \beta \ge 1$, $\alpha + \beta \le 1$ parameter set and non-vacuity on `normModular`.
* `FunctionModular.mono_real_smul_of_lt`, `FunctionModular.IsRealModular.mono_smul`,
  `FunctionModular.IsRealModular.mono_smul_of_lt`,
  `FunctionModular.map_real_smul_le_of_abs_le_one`,
  `FunctionModular.IsRealConvexModular.map_smul_le_of_abs_le_one`,
  `FunctionModular.isRealConvexModular_norm`, `FunctionModular.isRealConvexModular_abs`,
  `FunctionModular.isRealConvexModular_abs_not_smul_le_unabs`: radial monotonicity, balanced convex
  contraction for $|\alpha| \le 1$, and counterexample to un-absoluted $\rho_0(\alpha u) \le
  \alpha \rho_0(u)$ at $\alpha = -1$.
* `FunctionModular.map_sum_range_smul_le`,
  `FunctionModular.IsRealConvexModular.map_sum_smul_le`,
  `FunctionModular.IsRealConvexModular.map_sum_range_smul_le`: finite convex combination (Jensen)
  inequality in `ℝ≥0∞` and `ℝ`.
* `FunctionModular.tendsto_real_smul_of_abs_le_one`,
  `FunctionModular.tendsto_smul_of_abs_le_one_realModular`,
  `FunctionModular.nakanoVarSeqModular_tendsto_not_smul_gt_one`,
  `FunctionModular.exists_tendsto_not_tendsto_smul_gt_one_nakanoVarSeqModular`: preservation of
  modular convergence under $|c| \le 1$ and failure for $|\alpha| > 1$ in Nakano's variable-exponent
  sequence space.
* `FunctionModular.map_le_div_of_hasDeltaK`, `FunctionModular.map_eq_zero_of_hasDeltaK_lt`,
  `FunctionModular.le_of_hasDeltaK`,
  `FunctionModular.IsRealConvexModular.le_div_of_hasRealDeltaK`,
  `FunctionModular.IsRealConvexModular.map_eq_zero_of_hasRealDeltaK_lt`,
  `FunctionModular.IsRealConvexModular.le_of_hasRealDeltaK`: subcritical $\Delta_k$ degeneracy
  ($0 < \tau_k < k \implies \rho = 0$ on $Y_\rho$) and sharpness $\tau_k \ge k$ for nontrivial
  convex modular spaces when $1 < k$.

## Source correspondence

* Section 1, Definition 1.1 (, lines 75–92) of `arXiv:2408.10225v1` ↔
  `FunctionModular.IsRealModular`, `FunctionModular.IsRealConvexModular`,
  `FunctionModular.realModularSpace`, `FunctionModular.HasRealFatouProperty`,
  `FunctionModular.HasRealDeltaK`, `FunctionModular.HasRealDelta2`, and their `_iff` bridges to
  `FunctionModular`.
* Section 1, Definition 1.2 (lines 93–103) of `arXiv:2408.10225v1` ↔
  `FunctionModular.RealTendsto`, `FunctionModular.IsRealCauchySeq`,
  `FunctionModular.IsRealComplete`, `FunctionModular.IsRealCompleteSpace`, and their `_iff`
  bridges to `FunctionModular`.
* Section 1, Proposition 1.3 (lines 104–110) of `arXiv:2408.10225v1` ↔
  `FunctionModular.tendsto_add_const_realModular`,
  `FunctionModular.tendsto_add_const_realModular_iff`,
  `FunctionModular.tendsto_smul_add_smul_realModular`,
  `FunctionModular.subconvex_ge_one_empty_and_normModular_witness`.
* Section 1, Remark 1.4 (lines 111–124) of `arXiv:2408.10225v1` ↔
  `FunctionModular.mono_real_smul_of_lt`, `FunctionModular.IsRealModular.mono_smul_of_lt`,
  `FunctionModular.map_real_smul_le_of_abs_le_one`,
  `FunctionModular.IsRealConvexModular.map_smul_le_of_abs_le_one`,
  `FunctionModular.isRealConvexModular_abs_not_smul_le_unabs`,
  `FunctionModular.map_sum_range_smul_le`,
  `FunctionModular.IsRealConvexModular.map_sum_range_smul_le`,
  `FunctionModular.tendsto_real_smul_of_abs_le_one`,
  `FunctionModular.tendsto_smul_of_abs_le_one_realModular`,
  `FunctionModular.nakanoVarSeqModular_tendsto_not_smul_gt_one`,
  `FunctionModular.map_eq_zero_of_hasDeltaK_lt`,
  `FunctionModular.le_of_hasDeltaK`,
  `FunctionModular.IsRealConvexModular.map_eq_zero_of_hasRealDeltaK_lt`,
  `FunctionModular.IsRealConvexModular.le_of_hasRealDeltaK`.

## Formalization Notes

* Statement and proof notes on Section 1 of `arXiv:2408.10225v1`:
  1. In Definition 1.1 items 3 and 4 (lines 80, 83), "if and only if $\alpha + \beta = 1$ and
     $\alpha, \beta \ge 0$" is formalized in the standard implication direction ("whenever
     $\alpha + \beta = 1$ and $\alpha, \beta \ge 0$"), since at $u = v = 0$ the inequality
     $0 \le 0$ holds for every $\alpha, \beta \in \mathbb{R}$. Line 82 also writes `\eqref{item1}`
     where item (3) is intended: convex modulars retain definiteness ($\rho(u) = 0 \iff u = 0$)
     while strengthening pseudoconvexity to convexity.
  2. In Proposition 1.3 bullet 2 (line 108), the printed condition "$\alpha + \beta \le 1$ and
     $\alpha, \beta \ge 1$" defines the empty set because $\alpha, \beta \ge 1$ implies
     $\alpha + \beta \ge 2 > 1$ (`FunctionModular.subconvex_ge_one_empty_and_normModular_witness`).
     The intended non-vacuous subconvex domain $0 \le \alpha$, $0 \le \beta$, $\alpha + \beta \le 1$
     is formalized in `FunctionModular.tendsto_smul_add_smul_realModular` without assuming
     convexity.
  3. In Remark 1.4, line 113 cites property (4) (convexity) for radial monotonicity
     $\rho(au) \le \rho(bu)$ ($0 < a < b$), whereas property (3) (pseudoconvexity) suffices for all
     modulars (`FunctionModular.IsRealModular.mono_smul_of_lt`). On line 114, the literal inequality
     $\rho(\alpha u) \le \alpha \rho(u)$ for $|\alpha| \le 1$ fails for negative $\alpha$ (refuted
     at $\alpha = -1$, $u = 1$ for $\rho_0(u) = |u|$ in
     `FunctionModular.isRealConvexModular_abs_not_smul_le_unabs`); the repaired bound is
     $\rho(\alpha u) \le |\alpha|\,\rho(u)$
     (`FunctionModular.IsRealConvexModular.map_smul_le_of_abs_le_one`). On line 119, "convergent to
     $\alpha u_n$" is a typographical slip for "convergent to $\alpha u$" (witnessed in
     `FunctionModular.nakanoVarSeqModular_tendsto_not_smul_gt_one`). On lines 121–123, the bound
     $\rho(\frac{1}{k} u) \le \frac{1}{k} \rho(u)$ requires $1 < k$ (so that $0 < \frac{1}{k} < 1$),
     and rescaling any nonzero $u \in Y_\rho$ to a finite-modular scalar multiple yields $\rho = 0$
     on $Y_\rho$ when $0 < \tau_k < k$ and $\tau_k \ge k$ whenever $Y_\rho$ contains a nonzero
     element (`FunctionModular.map_eq_zero_of_hasDeltaK_lt`, `FunctionModular.le_of_hasDeltaK`).
-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal NNReal

namespace FunctionModular

/-! ### Finite Real-Valued Modulars and Bridge to `FunctionModular` -/

section RealModularInterface

variable {Y : Type*} [AddCommGroup Y] [Module ℝ Y]

/-- Predicate that a functional `ρ₀ : Y → ℝ` on a real vector space `Y` is a finite nonnegative
modular (`ρ₀ : Y → [0, ∞)`): nonnegativity, definiteness (`ρ₀ u = 0 ↔ u = 0`), unit-scalar
invariance (`|α| = 1 → ρ₀ (α • u) = ρ₀ u`), and pseudoconvexity on convex combinations. -/
structure IsRealModular (ρ₀ : Y → ℝ) : Prop where
  /-- Nonnegativity: `ρ₀` takes values in `[0, ∞)`. -/
  nonneg (u : Y) : 0 ≤ ρ₀ u
  /-- Modular definiteness: `ρ₀ u = 0` if and only if `u = 0`. -/
  map_eq_zero_iff (u : Y) : ρ₀ u = 0 ↔ u = 0
  /-- Balanced unit-sphere invariance: `|α| = 1` implies `ρ₀ (α • u) = ρ₀ u`. -/
  map_smul_of_abs_eq_one {α : ℝ} (hα : |α| = 1) (u : Y) : ρ₀ (α • u) = ρ₀ u
  /-- Modular pseudoconvexity: `0 ≤ α`, `0 ≤ β`, and `α + β = 1` imply
  `ρ₀ (α • u + β • v) ≤ ρ₀ u + ρ₀ v`. -/
  map_smul_add_le {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β = 1) (u v : Y) :
    ρ₀ (α • u + β • v) ≤ ρ₀ u + ρ₀ v

/-- Logical characterization of `FunctionModular.IsRealModular`. -/
theorem isRealModular_iff {ρ₀ : Y → ℝ} :
    IsRealModular ρ₀ ↔
      (∀ u, 0 ≤ ρ₀ u) ∧ (∀ u, ρ₀ u = 0 ↔ u = 0) ∧
        (∀ {α : ℝ}, |α| = 1 → ∀ u, ρ₀ (α • u) = ρ₀ u) ∧
        (∀ {α β : ℝ}, 0 ≤ α → 0 ≤ β → α + β = 1 → ∀ u v, ρ₀ (α • u + β • v) ≤ ρ₀ u + ρ₀ v) :=
  ⟨fun h ↦ ⟨h.nonneg, h.map_eq_zero_iff, h.map_smul_of_abs_eq_one, h.map_smul_add_le⟩,
    fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨h₁, h₂, h₃, h₄⟩⟩

/-- Predicate that `ρ₀ : Y → ℝ` on a real vector space `Y` is a finite nonnegative convex modular:
nonnegativity, definiteness (`ρ₀ u = 0 ↔ u = 0`), unit-scalar invariance, and convexity on convex
combinations. -/
structure IsRealConvexModular (ρ₀ : Y → ℝ) : Prop where
  /-- Nonnegativity: `ρ₀` takes values in `[0, ∞)`. -/
  nonneg (u : Y) : 0 ≤ ρ₀ u
  /-- Modular definiteness: `ρ₀ u = 0` if and only if `u = 0`. -/
  map_eq_zero_iff (u : Y) : ρ₀ u = 0 ↔ u = 0
  /-- Balanced unit-sphere invariance: `|α| = 1` implies `ρ₀ (α • u) = ρ₀ u`. -/
  map_smul_of_abs_eq_one {α : ℝ} (hα : |α| = 1) (u : Y) : ρ₀ (α • u) = ρ₀ u
  /-- Modular convexity: `0 ≤ α`, `0 ≤ β`, and `α + β = 1` imply
  `ρ₀ (α • u + β • v) ≤ α * ρ₀ u + β * ρ₀ v`. -/
  map_smul_add_le_convex {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β = 1) (u v : Y) :
    ρ₀ (α • u + β • v) ≤ α * ρ₀ u + β * ρ₀ v

/-- Logical characterization of `FunctionModular.IsRealConvexModular`. -/
theorem isRealConvexModular_iff {ρ₀ : Y → ℝ} :
    IsRealConvexModular ρ₀ ↔
      (∀ u, 0 ≤ ρ₀ u) ∧ (∀ u, ρ₀ u = 0 ↔ u = 0) ∧
        (∀ {α : ℝ}, |α| = 1 → ∀ u, ρ₀ (α • u) = ρ₀ u) ∧
        (∀ {α β : ℝ}, 0 ≤ α → 0 ≤ β → α + β = 1 →
          ∀ u v, ρ₀ (α • u + β • v) ≤ α * ρ₀ u + β * ρ₀ v) :=
  ⟨fun h ↦ ⟨h.nonneg, h.map_eq_zero_iff, h.map_smul_of_abs_eq_one, h.map_smul_add_le_convex⟩,
    fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨h₁, h₂, h₃, h₄⟩⟩

/-- Every finite real convex modular is a finite real modular. -/
theorem IsRealConvexModular.isRealModular {ρ₀ : Y → ℝ} (h : IsRealConvexModular ρ₀) :
    IsRealModular ρ₀ where
  nonneg := h.nonneg
  map_eq_zero_iff := h.map_eq_zero_iff
  map_smul_of_abs_eq_one := h.map_smul_of_abs_eq_one
  map_smul_add_le {α β} hα hβ hαβ u v := by
    have hα1 : α ≤ 1 := by linarith
    have hβ1 : β ≤ 1 := by linarith
    have hu0 : 0 ≤ ρ₀ u := h.nonneg u
    have hv0 : 0 ≤ ρ₀ v := h.nonneg v
    calc
      ρ₀ (α • u + β • v) ≤ α * ρ₀ u + β * ρ₀ v := h.map_smul_add_le_convex hα hβ hαβ u v
      _ ≤ 1 * ρ₀ u + 1 * ρ₀ v := by gcongr
      _ = ρ₀ u + ρ₀ v := by ring

/-- Characterization of `IsRealConvexModular` as `IsRealModular` together with the convex
combination inequality. -/
theorem isRealConvexModular_iff_isRealModular {ρ₀ : Y → ℝ} :
    IsRealConvexModular ρ₀ ↔
      IsRealModular ρ₀ ∧
        ∀ {α β : ℝ}, 0 ≤ α → 0 ≤ β → α + β = 1 →
          ∀ u v : Y, ρ₀ (α • u + β • v) ≤ α * ρ₀ u + β * ρ₀ v :=
  ⟨fun h ↦ ⟨h.isRealModular, h.map_smul_add_le_convex⟩,
    fun ⟨hm, hc⟩ ↦ ⟨hm.nonneg, hm.map_eq_zero_iff, hm.map_smul_of_abs_eq_one, hc⟩⟩

/-- Every finite real modular vanishes at `0`. -/
theorem IsRealModular.map_zero {ρ₀ : Y → ℝ} (h : IsRealModular ρ₀) : ρ₀ 0 = 0 :=
  (h.map_eq_zero_iff 0).2 rfl

/-- Strict positivity characterization for a finite real modular: `0 < ρ₀ u ↔ u ≠ 0`. -/
theorem IsRealModular.pos_iff_ne_zero {ρ₀ : Y → ℝ} (h : IsRealModular ρ₀) (u : Y) :
    0 < ρ₀ u ↔ u ≠ 0 :=
  ⟨fun hpos hu ↦ hpos.ne' (hu ▸ h.map_zero),
    fun hu ↦ lt_of_le_of_ne (h.nonneg u) (Ne.symm ((h.map_eq_zero_iff u).not.2 hu))⟩

/-- Symmetry under negation for a finite real modular: `ρ₀ (-u) = ρ₀ u`. -/
theorem IsRealModular.map_neg {ρ₀ : Y → ℝ} (h : IsRealModular ρ₀) (u : Y) : ρ₀ (-u) = ρ₀ u := by
  rw [← neg_one_smul ℝ u]
  exact h.map_smul_of_abs_eq_one (by norm_num) u

/-- Symmetry of differences for a finite real modular: `ρ₀ (u - v) = ρ₀ (v - u)`. -/
theorem IsRealModular.map_sub_rev {ρ₀ : Y → ℝ} (h : IsRealModular ρ₀) (u v : Y) :
    ρ₀ (u - v) = ρ₀ (v - u) := by
  rw [← h.map_neg (v - u), neg_sub]

/-- Canonical embedding of a finite real-valued modular `ρ₀ : Y → ℝ` into `FunctionModular ℝ Y` via
`u ↦ ENNReal.ofReal (ρ₀ u)`. -/
noncomputable def IsRealModular.toFunctionModular {ρ₀ : Y → ℝ} (h : IsRealModular ρ₀) :
    FunctionModular ℝ Y :=
  ofRealFun ρ₀ h.nonneg h.map_eq_zero_iff
    (fun {α} hα u ↦ h.map_smul_of_abs_eq_one (by simpa only [Real.norm_eq_abs] using hα) u)
    (fun {α β} hα hβ hαβ u v ↦ h.map_smul_add_le hα hβ hαβ u v)

/-- Definitional unfolding of `IsRealModular.toFunctionModular`. -/
theorem IsRealModular.toFunctionModular_def {ρ₀ : Y → ℝ} (h : IsRealModular ρ₀) (u : Y) :
    h.toFunctionModular u = ENNReal.ofReal (ρ₀ u) := rfl

@[simp, grind =]
theorem IsRealModular.toFunctionModular_apply {ρ₀ : Y → ℝ} (h : IsRealModular ρ₀) (u : Y) :
    h.toFunctionModular u = ENNReal.ofReal (ρ₀ u) := rfl

/-- `h.toFunctionModular` takes only finite values (`≠ ⊤`). -/
theorem IsRealModular.toFunctionModular_ne_top {ρ₀ : Y → ℝ} (h : IsRealModular ρ₀) (u : Y) :
    h.toFunctionModular u ≠ ⊤ :=
  ENNReal.ofReal_ne_top

/-- Recovering `ρ₀ u` from `h.toFunctionModular u` via `ENNReal.toReal`. -/
@[grind =]
theorem IsRealModular.toReal_toFunctionModular {ρ₀ : Y → ℝ} (h : IsRealModular ρ₀) (u : Y) :
    (h.toFunctionModular u).toReal = ρ₀ u :=
  ENNReal.toReal_ofReal (h.nonneg u)

/-- Order equivalence between `h.toFunctionModular u ≤ ENNReal.ofReal r` and `ρ₀ u ≤ r` for
`0 ≤ r`. -/
theorem IsRealModular.toFunctionModular_le_ofReal_iff {ρ₀ : Y → ℝ} (h : IsRealModular ρ₀)
    {u : Y} {r : ℝ} (hr : 0 ≤ r) :
    h.toFunctionModular u ≤ ENNReal.ofReal r ↔ ρ₀ u ≤ r :=
  ENNReal.ofReal_le_ofReal_iff hr

/-- For `h : IsRealConvexModular ρ₀`, the associated `FunctionModular ℝ Y` is convex. -/
theorem IsRealConvexModular.isConvex {ρ₀ : Y → ℝ} (h : IsRealConvexModular ρ₀) :
    h.isRealModular.toFunctionModular.IsConvex :=
  isConvex_ofRealFun ρ₀ h.nonneg h.map_eq_zero_iff _ _
    fun hα hβ hαβ u v ↦ h.map_smul_add_le_convex hα hβ hαβ u v

/-- Exact equivalence between `FunctionModular.IsConvex` on `h.toFunctionModular` and
`IsRealConvexModular ρ₀`. -/
theorem IsRealModular.isConvex_toFunctionModular_iff {ρ₀ : Y → ℝ} (h : IsRealModular ρ₀) :
    h.toFunctionModular.IsConvex ↔ IsRealConvexModular ρ₀ := by
  rw [isRealConvexModular_iff_isRealModular, and_iff_right h]
  refine ⟨fun hconv {α β} hα hβ hαβ u v ↦ ?_, fun hc ↦
    (isRealConvexModular_iff_isRealModular.2 ⟨h, hc⟩).isConvex⟩
  have hle := @FunctionModular.map_real_smul_add_le_convex Y _ _ h.toFunctionModular hconv
    α β hα hβ hαβ u v
  rw [h.toFunctionModular_apply, h.toFunctionModular_apply, h.toFunctionModular_apply,
    ← ENNReal.ofReal_mul hα, ← ENNReal.ofReal_mul hβ,
    ← ENNReal.ofReal_add (mul_nonneg hα (h.nonneg u)) (mul_nonneg hβ (h.nonneg v))] at hle
  exact (ENNReal.ofReal_le_ofReal_iff
    (add_nonneg (mul_nonneg hα (h.nonneg u)) (mul_nonneg hβ (h.nonneg v)))).1 hle

private lemma tendsto_ofReal_nhds_zero_iff {ι : Type*} {f : ι → ℝ} {l : Filter ι}
    (hf : ∀ i, 0 ≤ f i) :
    Filter.Tendsto (fun i ↦ ENNReal.ofReal (f i)) l (𝓝 0) ↔ Filter.Tendsto f l (𝓝 0) := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have ht := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h
    exact ht.congr fun i ↦ ENNReal.toReal_ofReal (hf i)
  · simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp h

/-- The modular vector space `Y_{ρ₀} = {u : Y | ρ₀ (lam • u) → 0 as lam → 0}` generated by a
finite real-valued modular `ρ₀ : Y → ℝ` as an `ℝ`-submodule of `Y`. -/
def realModularSpace (ρ₀ : Y → ℝ) (h : IsRealModular ρ₀) : Submodule ℝ Y where
  carrier := {u : Y | Filter.Tendsto (fun lam : ℝ ↦ ρ₀ (lam • u)) (𝓝 0) (𝓝 0)}
  zero_mem' := by simp [h.map_zero]
  add_mem' {u v} hu hv := by
    rw [Set.mem_ofPred_eq] at hu hv ⊢
    have hu' : u ∈ h.toFunctionModular.space :=
      h.toFunctionModular.mem_space_iff.2 ((tendsto_ofReal_nhds_zero_iff
        (fun lam ↦ h.nonneg (lam • u))).2 hu)
    have hv' : v ∈ h.toFunctionModular.space :=
      h.toFunctionModular.mem_space_iff.2 ((tendsto_ofReal_nhds_zero_iff
        (fun lam ↦ h.nonneg (lam • v))).2 hv)
    exact (tendsto_ofReal_nhds_zero_iff (fun lam ↦ h.nonneg (lam • (u + v)))).1
      (h.toFunctionModular.mem_space_iff.1 (h.toFunctionModular.space.add_mem hu' hv'))
  smul_mem' a {u} hu := by
    rw [Set.mem_ofPred_eq] at hu ⊢
    have hmul : Filter.Tendsto (fun lam : ℝ ↦ lam * a) (𝓝 0) (𝓝 0) := by
      simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).mul (tendsto_const_nhds (x := a))
    simpa only [Function.comp_def, smul_smul] using hu.comp hmul

/-- Membership characterization for `FunctionModular.realModularSpace`. -/
theorem mem_realModularSpace_iff {ρ₀ : Y → ℝ} (h : IsRealModular ρ₀) {u : Y} :
    u ∈ realModularSpace ρ₀ h ↔ Filter.Tendsto (fun lam : ℝ ↦ ρ₀ (lam • u)) (𝓝 0) (𝓝 0) :=
  Iff.rfl

/-- `realModularSpace ρ₀ h` coincides with `h.toFunctionModular.space`. -/
@[simp, grind =]
theorem realModularSpace_eq_space {ρ₀ : Y → ℝ} (h : IsRealModular ρ₀) :
    realModularSpace ρ₀ h = h.toFunctionModular.space := by
  ext u
  rw [mem_realModularSpace_iff, h.toFunctionModular.mem_space_iff]
  simp only [h.toFunctionModular_apply]
  exact (tendsto_ofReal_nhds_zero_iff (fun lam ↦ h.nonneg (lam • u))).symm

/-- Every finite real convex modular has `realModularSpace` equal to the ambient space `⊤`. -/
theorem IsRealConvexModular.realModularSpace_eq_top {ρ₀ : Y → ℝ} (h : IsRealConvexModular ρ₀) :
    realModularSpace ρ₀ h.isRealModular = ⊤ := by
  have hconv : h.isRealModular.toFunctionModular.IsConvex := h.isConvex
  rw [realModularSpace_eq_space]
  exact h.isRealModular.toFunctionModular.space_eq_top_of_ne_top
    h.isRealModular.toFunctionModular_ne_top

end RealModularInterface

/-! ### Real-Valued Convergence, Cauchy Sequences, Completeness, Fatou, and `Δ_k` -/

section RealConvergenceDefs

variable {Y : Type*} [AddCommGroup Y]

/-- Real-valued modular convergence along a filter `l`: `u` `ρ₀`-converges to `x` if
`ρ₀ (u i - x) → 0` in `ℝ`. -/
def RealTendsto (ρ₀ : Y → ℝ) {ι : Type*} (u : ι → Y) (l : Filter ι) (x : Y) : Prop :=
  Filter.Tendsto (fun i ↦ ρ₀ (u i - x)) l (𝓝 0)

/-- Definitional unfolding of `FunctionModular.RealTendsto`. -/
theorem realTendsto_def (ρ₀ : Y → ℝ) {ι : Type*} (u : ι → Y) (l : Filter ι) (x : Y) :
    RealTendsto ρ₀ u l x = Filter.Tendsto (fun i ↦ ρ₀ (u i - x)) l (𝓝 0) := rfl

/-- Logical equivalence unfolding `FunctionModular.RealTendsto`. -/
theorem realTendsto_iff {ρ₀ : Y → ℝ} {ι : Type*} {u : ι → Y} {l : Filter ι} {x : Y} :
    RealTendsto ρ₀ u l x ↔ Filter.Tendsto (fun i ↦ ρ₀ (u i - x)) l (𝓝 0) := Iff.rfl

/-- A sequence `u : ℕ → Y` is `ρ₀`-Cauchy if `ρ₀ (u n - u m) → 0` in `ℝ` as `(n, m) → ∞`. -/
def IsRealCauchySeq (ρ₀ : Y → ℝ) (u : ℕ → Y) : Prop :=
  Filter.Tendsto (fun p : ℕ × ℕ ↦ ρ₀ (u p.1 - u p.2)) Filter.atTop (𝓝 0)

/-- Definitional unfolding of `FunctionModular.IsRealCauchySeq`. -/
theorem isRealCauchySeq_def (ρ₀ : Y → ℝ) (u : ℕ → Y) :
    IsRealCauchySeq ρ₀ u =
      Filter.Tendsto (fun p : ℕ × ℕ ↦ ρ₀ (u p.1 - u p.2)) Filter.atTop (𝓝 0) := rfl

/-- Sequential `ρ₀`-completeness of a subset `C ⊆ Y`: every `ρ₀`-Cauchy sequence in `C`
`ρ₀`-converges to an element of `C`. -/
def IsRealComplete (ρ₀ : Y → ℝ) (C : Set Y) : Prop :=
  ∀ u : ℕ → Y, (∀ n, u n ∈ C) → IsRealCauchySeq ρ₀ u →
    ∃ x ∈ C, RealTendsto ρ₀ u Filter.atTop x

/-- Definitional unfolding of `FunctionModular.IsRealComplete`. -/
theorem isRealComplete_def (ρ₀ : Y → ℝ) (C : Set Y) :
    IsRealComplete ρ₀ C =
      ∀ u : ℕ → Y, (∀ n, u n ∈ C) → IsRealCauchySeq ρ₀ u →
        ∃ x ∈ C, RealTendsto ρ₀ u Filter.atTop x := rfl

/-- Logical equivalence unfolding `FunctionModular.IsRealComplete`. -/
theorem isRealComplete_iff {ρ₀ : Y → ℝ} {C : Set Y} :
    IsRealComplete ρ₀ C ↔
      ∀ u : ℕ → Y, (∀ n, u n ∈ C) → IsRealCauchySeq ρ₀ u →
        ∃ x ∈ C, RealTendsto ρ₀ u Filter.atTop x := Iff.rfl

/-- Global real-valued Fatou property on the ambient space `Y`. -/
def HasRealGlobalFatou (ρ₀ : Y → ℝ) : Prop :=
  ∀ (u : ℕ → Y) (x : Y), RealTendsto ρ₀ u Filter.atTop x →
    Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop (fun n ↦ ρ₀ (u n)) →
      ρ₀ x ≤ Filter.liminf (fun n ↦ ρ₀ (u n)) Filter.atTop

/-- Definitional unfolding of `FunctionModular.HasRealGlobalFatou`. -/
theorem hasRealGlobalFatou_def (ρ₀ : Y → ℝ) :
    HasRealGlobalFatou ρ₀ =
      ∀ (u : ℕ → Y) (x : Y), RealTendsto ρ₀ u Filter.atTop x →
        Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop (fun n ↦ ρ₀ (u n)) →
          ρ₀ x ≤ Filter.liminf (fun n ↦ ρ₀ (u n)) Filter.atTop := rfl

end RealConvergenceDefs

section RealConvergenceBridges

variable {Y : Type*} [AddCommGroup Y] [Module ℝ Y]

/-- Exact equivalence between `RealTendsto ρ₀` and `h.toFunctionModular.Tendsto`. -/
theorem IsRealModular.realTendsto_iff_tendsto {ρ₀ : Y → ℝ} (h : IsRealModular ρ₀)
    {ι : Type*} {u : ι → Y} {l : Filter ι} {x : Y} :
    RealTendsto ρ₀ u l x ↔ h.toFunctionModular.Tendsto u l x := by
  rw [realTendsto_iff, h.toFunctionModular.tendsto_iff]
  simp only [h.toFunctionModular_apply]
  exact (tendsto_ofReal_nhds_zero_iff (fun i ↦ h.nonneg (u i - x))).symm

/-- Uniqueness of `ρ₀`-limits along any nontrivial filter `[l.NeBot]`. -/
theorem IsRealModular.realTendsto_unique {ρ₀ : Y → ℝ} (h : IsRealModular ρ₀) {ι : Type*}
    {u : ι → Y} {l : Filter ι} [l.NeBot] {x y : Y}
    (hx : RealTendsto ρ₀ u l x) (hy : RealTendsto ρ₀ u l y) : x = y :=
  h.toFunctionModular.tendsto_unique (h.realTendsto_iff_tendsto.1 hx)
    (h.realTendsto_iff_tendsto.1 hy)

/-- Exact equivalence between `IsRealCauchySeq ρ₀` and `h.toFunctionModular.IsCauchySeq`. -/
theorem IsRealModular.isRealCauchySeq_iff_isCauchySeq {ρ₀ : Y → ℝ} (h : IsRealModular ρ₀)
    {u : ℕ → Y} :
    IsRealCauchySeq ρ₀ u ↔ h.toFunctionModular.IsCauchySeq u := by
  rw [isRealCauchySeq_def, h.toFunctionModular.isCauchySeq_def]
  simp only [h.toFunctionModular_apply]
  exact (tendsto_ofReal_nhds_zero_iff (fun p : ℕ × ℕ ↦ h.nonneg (u p.1 - u p.2))).symm

/-- Epsilon-`N` characterization of `IsRealCauchySeq ρ₀` for a finite real modular `ρ₀`. -/
theorem IsRealModular.isRealCauchySeq_iff {ρ₀ : Y → ℝ} (h : IsRealModular ρ₀) {u : ℕ → Y} :
    IsRealCauchySeq ρ₀ u ↔ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ρ₀ (u n - u m) < ε := by
  rw [h.isRealCauchySeq_iff_isCauchySeq, h.toFunctionModular.isCauchySeq_iff]
  refine ⟨fun hc ε hε ↦ ?_, fun hc ε hε ↦ ?_⟩
  · rcases hc (ENNReal.ofReal ε) (ENNReal.ofReal_pos.2 hε) with ⟨N, hN⟩
    exact ⟨N, fun m hm n hn ↦ (ENNReal.ofReal_lt_ofReal_iff hε).1 (hN m hm n hn)⟩
  · rcases eq_or_ne ε ⊤ with rfl | htop
    · exact ⟨0, fun _ _ _ _ ↦ ENNReal.ofReal_lt_top⟩
    · have hpos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' htop
      rcases hc ε.toReal hpos with ⟨N, hN⟩
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      rw [h.toFunctionModular_apply, ← ENNReal.ofReal_toReal htop]
      exact (ENNReal.ofReal_lt_ofReal_iff hpos).2 (hN m hm n hn)

/-- Exact equivalence between `IsRealComplete ρ₀ C` and `h.toFunctionModular.IsComplete C`. -/
theorem IsRealModular.isRealComplete_iff_isComplete {ρ₀ : Y → ℝ} (h : IsRealModular ρ₀)
    {C : Set Y} :
    IsRealComplete ρ₀ C ↔ h.toFunctionModular.IsComplete C := by
  simp only [isRealComplete_iff, h.toFunctionModular.isComplete_iff,
    h.isRealCauchySeq_iff_isCauchySeq, h.realTendsto_iff_tendsto]

/-- Sequential `ρ₀`-completeness of the modular vector space `realModularSpace ρ₀ h`. -/
def IsRealCompleteSpace (ρ₀ : Y → ℝ) (h : IsRealModular ρ₀) : Prop :=
  IsRealComplete ρ₀ (realModularSpace ρ₀ h : Set Y)

/-- Definitional unfolding of `FunctionModular.IsRealCompleteSpace`. -/
theorem isRealCompleteSpace_def (ρ₀ : Y → ℝ) (h : IsRealModular ρ₀) :
    IsRealCompleteSpace ρ₀ h = IsRealComplete ρ₀ (realModularSpace ρ₀ h : Set Y) := rfl

/-- Exact equivalence between `IsRealCompleteSpace ρ₀ h` and
`h.toFunctionModular.IsCompleteSpace`. -/
theorem IsRealModular.isRealCompleteSpace_iff_isCompleteSpace {ρ₀ : Y → ℝ}
    (h : IsRealModular ρ₀) :
    IsRealCompleteSpace ρ₀ h ↔ h.toFunctionModular.IsCompleteSpace := by
  rw [isRealCompleteSpace_def, h.isRealComplete_iff_isComplete, realModularSpace_eq_space,
    h.toFunctionModular.isCompleteSpace_def]

private lemma ofReal_le_liminf_ofReal_iff {f : ℕ → ℝ} (hf0 : ∀ n, 0 ≤ f n) {c : ℝ} :
    ENNReal.ofReal c ≤ Filter.liminf (fun n ↦ ENNReal.ofReal (f n)) Filter.atTop ↔
      (Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop f → c ≤ Filter.liminf f Filter.atTop) := by
  let g : ℕ → ℝ≥0 := fun n ↦ Real.toNNReal (f n)
  have hg_coe : (fun n ↦ (g n : ℝ)) = f := funext fun n ↦ Real.coe_toNNReal (f n) (hf0 n)
  by_cases hcob : Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop f
  · have hcob_g : Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop g :=
      NNReal.isCoboundedUnder_ge_toReal.1 (hg_coe.symm ▸ hcob)
    have hlim_enn : ((Filter.liminf g Filter.atTop : ℝ≥0) : ℝ≥0∞) =
        Filter.liminf (fun n ↦ ENNReal.ofReal (f n)) Filter.atTop :=
      ENNReal.ofNNReal_liminf hcob_g
    have hlim_real : Filter.liminf f Filter.atTop = ((Filter.liminf g Filter.atTop : ℝ≥0) : ℝ) := by
      rw [← hg_coe, NNReal.toReal_liminf]
    rw [← hlim_enn, show ENNReal.ofReal c = (Real.toNNReal c : ℝ≥0∞) from rfl,
      ENNReal.coe_le_coe, Real.toNNReal_le_iff_le_coe, ← hlim_real]
    exact ⟨fun h _ ↦ h, fun h ↦ h hcob⟩
  · refine ⟨fun _ h ↦ (hcob h).elim, fun _ ↦ ?_⟩
    have hex : ∃ a : ℝ, (∀ᶠ n in Filter.atTop, a ≤ f n) ∧ ¬ a ≤ c := by
      by_contra hall
      push Not at hall
      exact hcob ⟨c, hall⟩
    rcases hex with ⟨a, ha, hac⟩
    have hle : ∀ᶠ n in Filter.atTop, ENNReal.ofReal c ≤ ENNReal.ofReal (f n) :=
      ha.mono fun n hn ↦ ENNReal.ofReal_le_ofReal ((lt_of_not_ge hac).le.trans hn)
    exact Filter.le_liminf_of_le (by isBoundedDefault) hle

/-- Real-valued Fatou property on `realModularSpace ρ₀ h`: for every sequence `u` in
`realModularSpace ρ₀ h` that `ρ₀`-converges to `x ∈ realModularSpace ρ₀ h` and whose modular values
do not diverge to `+∞` (`Filter.IsCoboundedUnder (· ≥ ·)`), `ρ₀ x ≤ liminf_{n → ∞} ρ₀ (u n)`. -/
def HasRealFatouProperty (ρ₀ : Y → ℝ) (h : IsRealModular ρ₀) : Prop :=
  ∀ (u : ℕ → Y) (x : Y), (∀ n, u n ∈ realModularSpace ρ₀ h) → x ∈ realModularSpace ρ₀ h →
    RealTendsto ρ₀ u Filter.atTop x →
    Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop (fun n ↦ ρ₀ (u n)) →
      ρ₀ x ≤ Filter.liminf (fun n ↦ ρ₀ (u n)) Filter.atTop

/-- Definitional unfolding of `FunctionModular.HasRealFatouProperty`. -/
theorem hasRealFatouProperty_def (ρ₀ : Y → ℝ) (h : IsRealModular ρ₀) :
    HasRealFatouProperty ρ₀ h =
      ∀ (u : ℕ → Y) (x : Y), (∀ n, u n ∈ realModularSpace ρ₀ h) → x ∈ realModularSpace ρ₀ h →
        RealTendsto ρ₀ u Filter.atTop x →
        Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop (fun n ↦ ρ₀ (u n)) →
          ρ₀ x ≤ Filter.liminf (fun n ↦ ρ₀ (u n)) Filter.atTop := rfl

/-- Exact equivalence between `HasRealFatouProperty ρ₀ h` and
`h.toFunctionModular.HasFatouProperty`. -/
theorem IsRealModular.hasRealFatouProperty_iff_hasFatouProperty {ρ₀ : Y → ℝ}
    (h : IsRealModular ρ₀) :
    HasRealFatouProperty ρ₀ h ↔ h.toFunctionModular.HasFatouProperty := by
  rw [hasRealFatouProperty_def, h.toFunctionModular.hasFatouProperty_iff]
  refine forall₂_congr fun u x ↦ ?_
  simp only [realModularSpace_eq_space, h.realTendsto_iff_tendsto, h.toFunctionModular_apply]
  exact imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦
    (ofReal_le_liminf_ofReal_iff (fun n ↦ h.nonneg (u n))).symm

/-- Exact equivalence between `HasRealGlobalFatou ρ₀` and `h.toFunctionModular.HasGlobalFatou`. -/
theorem IsRealModular.hasRealGlobalFatou_iff_hasGlobalFatou {ρ₀ : Y → ℝ}
    (h : IsRealModular ρ₀) :
    HasRealGlobalFatou ρ₀ ↔ h.toFunctionModular.HasGlobalFatou := by
  rw [hasRealGlobalFatou_def, h.toFunctionModular.hasGlobalFatou_iff]
  refine forall₂_congr fun u x ↦ ?_
  simp only [h.realTendsto_iff_tendsto, h.toFunctionModular_apply]
  exact imp_congr_right fun _ ↦
    (ofReal_le_liminf_ofReal_iff (fun n ↦ h.nonneg (u n))).symm

/-- Closedness of real modular sublevel bounds under `HasRealFatouProperty`: if `u n → x` in
`realModularSpace ρ₀ h` and `ρ₀ (u n) ≤ M` eventually, then `ρ₀ x ≤ M`. -/
theorem HasRealFatouProperty.le_of_eventually_le {ρ₀ : Y → ℝ} {h : IsRealModular ρ₀}
    (hF : HasRealFatouProperty ρ₀ h) {u : ℕ → Y} {x : Y} {M : ℝ}
    (hu : ∀ n, u n ∈ realModularSpace ρ₀ h) (hx : x ∈ realModularSpace ρ₀ h)
    (ht : RealTendsto ρ₀ u Filter.atTop x) (hM : ∀ᶠ n in Filter.atTop, ρ₀ (u n) ≤ M) :
    ρ₀ x ≤ M := by
  have hM0 : 0 ≤ M := by
    rcases hM.exists with ⟨n, hn⟩
    exact (h.nonneg (u n)).trans hn
  have hF' := (h.hasRealFatouProperty_iff_hasFatouProperty.1 hF).le_of_eventually_le
    (M := ENNReal.ofReal M) (by simpa only [realModularSpace_eq_space] using hu)
    (by simpa only [realModularSpace_eq_space] using hx) (h.realTendsto_iff_tendsto.1 ht)
    (hM.mono fun n hn ↦ ENNReal.ofReal_le_ofReal hn)
  exact (h.toFunctionModular_le_ofReal_iff hM0).1 hF'

/-- Real-valued `Δ_k`-condition on `realModularSpace ρ₀ h` with constant `τ`: `0 < τ` and
`ρ₀ (k • u) ≤ τ * ρ₀ u` for all `u ∈ realModularSpace ρ₀ h`. -/
def HasRealDeltaK (ρ₀ : Y → ℝ) (h : IsRealModular ρ₀) (k τ : ℝ) : Prop :=
  0 < τ ∧ ∀ u ∈ realModularSpace ρ₀ h, ρ₀ (k • u) ≤ τ * ρ₀ u

/-- Definitional unfolding of `FunctionModular.HasRealDeltaK`. -/
theorem hasRealDeltaK_def (ρ₀ : Y → ℝ) (h : IsRealModular ρ₀) (k τ : ℝ) :
    HasRealDeltaK ρ₀ h k τ =
      (0 < τ ∧ ∀ u ∈ realModularSpace ρ₀ h, ρ₀ (k • u) ≤ τ * ρ₀ u) := rfl

/-- Logical equivalence unfolding `FunctionModular.HasRealDeltaK`. -/
theorem hasRealDeltaK_iff {ρ₀ : Y → ℝ} {h : IsRealModular ρ₀} {k τ : ℝ} :
    HasRealDeltaK ρ₀ h k τ ↔
      0 < τ ∧ ∀ u ∈ realModularSpace ρ₀ h, ρ₀ (k • u) ≤ τ * ρ₀ u := Iff.rfl

/-- Exact equivalence between `HasRealDeltaK ρ₀ h k τ` and `h.toFunctionModular.HasDeltaK k τ`. -/
theorem IsRealModular.hasRealDeltaK_iff_hasDeltaK {ρ₀ : Y → ℝ} (h : IsRealModular ρ₀)
    {k τ : ℝ} :
    HasRealDeltaK ρ₀ h k τ ↔ h.toFunctionModular.HasDeltaK k τ := by
  rw [hasRealDeltaK_iff, h.toFunctionModular.hasDeltaK_real_iff, realModularSpace_eq_space]
  refine and_congr_right fun hτ ↦ forall₂_congr fun u _ ↦ ?_
  rw [h.toFunctionModular_apply, h.toFunctionModular_apply, ← ENNReal.ofReal_mul hτ.le,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg hτ.le (h.nonneg u))]

/-- Real-valued `Δ_2`-condition on `realModularSpace ρ₀ h` with constant `τ`:
`HasRealDeltaK ρ₀ h 2 τ`. -/
def HasRealDelta2 (ρ₀ : Y → ℝ) (h : IsRealModular ρ₀) (τ : ℝ) : Prop :=
  HasRealDeltaK ρ₀ h 2 τ

/-- Definitional unfolding of `FunctionModular.HasRealDelta2`. -/
theorem hasRealDelta2_def (ρ₀ : Y → ℝ) (h : IsRealModular ρ₀) (τ : ℝ) :
    HasRealDelta2 ρ₀ h τ = HasRealDeltaK ρ₀ h 2 τ := rfl

/-- Exact equivalence between `HasRealDelta2 ρ₀ h τ` and `h.toFunctionModular.HasDelta2 τ`. -/
theorem IsRealModular.hasRealDelta2_iff_hasDelta2 {ρ₀ : Y → ℝ} (h : IsRealModular ρ₀) {τ : ℝ} :
    HasRealDelta2 ρ₀ h τ ↔ h.toFunctionModular.HasDelta2 τ := by
  rw [hasRealDelta2_def, h.hasRealDeltaK_iff_hasDeltaK, h.toFunctionModular.hasDelta2_def]

end RealConvergenceBridges

/-! ### Translation and Subconvex Preservation of Modular Convergence -/

section ConvergenceProperties

/-- Translation equivalence of real modular convergence: `fun i ↦ u i + a` `ρ₀`-converges to
`x + a` if and only if `u` `ρ₀`-converges to `x`. -/
@[simp] theorem tendsto_add_const_realModular_iff {Y : Type*} [AddCommGroup Y]
    (ρ₀ : Y → ℝ) {ι : Type*} {u : ι → Y} {l : Filter ι} {x a : Y} :
    RealTendsto ρ₀ (fun i ↦ u i + a) l (x + a) ↔ RealTendsto ρ₀ u l x := by
  simp [realTendsto_iff]

variable {Y : Type*} [AddCommGroup Y] [Module ℝ Y]

/-- Translation invariance of real modular convergence: if `u` `ρ₀`-converges to `x` and `a` is a
constant vector, then `fun i ↦ u i + a` `ρ₀`-converges to `x + a`. -/
theorem tendsto_add_const_realModular {ρ₀ : Y → ℝ} (h : IsRealModular ρ₀) {ι : Type*}
    {u : ι → Y} {l : Filter ι} {x : Y} (hu : RealTendsto ρ₀ u l x) (a : Y) :
    RealTendsto ρ₀ (fun i ↦ u i + a) l (x + a) :=
  h.realTendsto_iff_tendsto.2 (h.toFunctionModular.tendsto_add_const
    (h.realTendsto_iff_tendsto.1 hu) a)

/-- Subconvex linear combinations preserve real modular convergence for any modular `ρ₀` (without
assuming convexity): if `0 ≤ α`, `0 ≤ β`, `α + β ≤ 1`, `u` `ρ₀`-converges to `x`, and `v`
`ρ₀`-converges to `y`, then `fun i ↦ α • u i + β • v i` `ρ₀`-converges to `α • x + β • y`. -/
theorem tendsto_smul_add_smul_realModular {ρ₀ : Y → ℝ} (h : IsRealModular ρ₀) {ι : Type*}
    {u v : ι → Y} {l : Filter ι} {x y : Y} {α β : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hαβ : α + β ≤ 1)
    (hu : RealTendsto ρ₀ u l x) (hv : RealTendsto ρ₀ v l y) :
    RealTendsto ρ₀ (fun i ↦ α • u i + β • v i) l (α • x + β • y) :=
  h.realTendsto_iff_tendsto.2 (h.toFunctionModular.tendsto_real_smul_add_smul hα hβ hαβ
    (h.realTendsto_iff_tendsto.1 hu) (h.realTendsto_iff_tendsto.1 hv))

private lemma not_exists_subconvex_ge_one : ¬ ∃ α β : ℝ, α + β ≤ 1 ∧ 1 ≤ α ∧ 1 ≤ β := by
  rintro ⟨α, β, hsum, hα, hβ⟩
  linarith

/-- The literal parameter set `{p : ℝ × ℝ | p.1 + p.2 ≤ 1 ∧ 1 ≤ p.1 ∧ 1 ≤ p.2}` is empty, whereas
the repaired subconvex domain `0 ≤ α`, `0 ≤ β`, `α + β ≤ 1` is non-vacuously inhabited at
`(1 / 3, 1 / 2)` for sequences converging under `normModular ℝ ℝ`. -/
theorem subconvex_ge_one_empty_and_normModular_witness :
    {p : ℝ × ℝ | p.1 + p.2 ≤ 1 ∧ 1 ≤ p.1 ∧ 1 ≤ p.2} = ∅ ∧
      ∃ α β : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ α + β ≤ 1 ∧ α ≠ 0 ∧ β ≠ 0 ∧
        (normModular ℝ ℝ).Tendsto
          (fun n : ℕ ↦ α • (1 / ((n : ℝ) + 1)) + β • (2 / ((n : ℝ) + 1)))
          Filter.atTop (α • (0 : ℝ) + β • (0 : ℝ)) := by
  refine ⟨Set.eq_empty_iff_forall_notMem.2 fun ⟨α, β⟩ hmem ↦
    not_exists_subconvex_ge_one ⟨α, β, hmem⟩, ?_⟩
  have hu : (normModular ℝ ℝ).Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) Filter.atTop 0 :=
    (tendsto_normModular_iff ℝ ℝ).2 tendsto_one_div_add_atTop_nhds_zero_nat
  have hv : (normModular ℝ ℝ).Tendsto (fun n : ℕ ↦ 2 / ((n : ℝ) + 1)) Filter.atTop 0 := by
    refine (tendsto_normModular_iff ℝ ℝ).2 ?_
    simpa only [mul_one_div, mul_zero] using
      (tendsto_const_nhds (x := (2 : ℝ))).mul tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨1 / 3, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  exact (normModular ℝ ℝ).tendsto_real_smul_add_smul (by norm_num) (by norm_num) (by norm_num)
    hu hv

end ConvergenceProperties

/-! ### Radial Monotonicity, Balanced Convex Scaling, Jensen, and Sharpness -/

section ModularRemarks

variable {Y : Type*} [AddCommGroup Y] [Module ℝ Y]

/-- Strict-order radial monotonicity for any `FunctionModular ℝ Y`: if `0 < a` and `a < b`, then
`ρ (a • u) ≤ ρ (b • u)`. -/
theorem mono_real_smul_of_lt (ρ : FunctionModular ℝ Y) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) (u : Y) :
    ρ (a • u) ≤ ρ (b • u) :=
  ρ.mono_real_smul ha.le hab.le u

/-- Radial monotonicity for any finite real modular `ρ₀` (without assuming convexity): if `0 ≤ a`
and `a ≤ b`, then `ρ₀ (a • u) ≤ ρ₀ (b • u)`. -/
theorem IsRealModular.mono_smul {ρ₀ : Y → ℝ} (h : IsRealModular ρ₀) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (u : Y) :
    ρ₀ (a • u) ≤ ρ₀ (b • u) :=
  (h.toFunctionModular_le_ofReal_iff (h.nonneg (b • u))).1
    (h.toFunctionModular.mono_real_smul ha hab u)

/-- Strict-order radial monotonicity for any finite real modular `ρ₀`: if `0 < a` and `a < b`, then
`ρ₀ (a • u) ≤ ρ₀ (b • u)`. -/
theorem IsRealModular.mono_smul_of_lt {ρ₀ : Y → ℝ} (h : IsRealModular ρ₀) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) (u : Y) :
    ρ₀ (a • u) ≤ ρ₀ (b • u) :=
  h.mono_smul ha.le hab.le u

/-- Balanced scalar monotonicity for any finite real modular `ρ₀`: `|a| ≤ |b|` implies
`ρ₀ (a • u) ≤ ρ₀ (b • u)`. -/
theorem IsRealModular.mono_smul_of_abs_le {ρ₀ : Y → ℝ} (h : IsRealModular ρ₀) {a b : ℝ}
    (hab : |a| ≤ |b|) (u : Y) :
    ρ₀ (a • u) ≤ ρ₀ (b • u) :=
  (h.toFunctionModular_le_ofReal_iff (h.nonneg (b • u))).1
    (h.toFunctionModular.mono_smul_of_norm_le (by simpa only [Real.norm_eq_abs] using hab) u)

/-- Balanced scalar contraction for a convex modular over `ℝ`: if `|α| ≤ 1`, then
`ρ (α • u) ≤ ENNReal.ofReal |α| * ρ u`. -/
theorem map_real_smul_le_of_abs_le_one (ρ : FunctionModular ℝ Y) [ρ.IsConvex] {α : ℝ}
    (hα : |α| ≤ 1) (u : Y) :
    ρ (α • u) ≤ ENNReal.ofReal |α| * ρ u := by
  simpa only [Real.norm_eq_abs] using
    ρ.map_smul_le_of_norm_le_one (by simpa only [Real.norm_eq_abs] using hα) u

/-- Balanced scalar contraction for a finite real convex modular `ρ₀`: if `|α| ≤ 1`, then
`ρ₀ (α • u) ≤ |α| * ρ₀ u`. -/
theorem IsRealConvexModular.map_smul_le_of_abs_le_one {ρ₀ : Y → ℝ} (h : IsRealConvexModular ρ₀)
    {α : ℝ} (hα : |α| ≤ 1) (u : Y) :
    ρ₀ (α • u) ≤ |α| * ρ₀ u := by
  have hconv : h.isRealModular.toFunctionModular.IsConvex := h.isConvex
  have hle := h.isRealModular.toFunctionModular.map_real_smul_le_of_abs_le_one hα u
  rw [h.isRealModular.toFunctionModular_apply u, ← ENNReal.ofReal_mul (abs_nonneg α)] at hle
  exact (h.isRealModular.toFunctionModular_le_ofReal_iff
    (mul_nonneg (abs_nonneg α) (h.nonneg u))).1 hle

/-- Nonnegative scalar contraction for a finite real convex modular `ρ₀`: if `0 ≤ α` and `α ≤ 1`,
then `ρ₀ (α • u) ≤ α * ρ₀ u`. -/
theorem IsRealConvexModular.map_smul_le_of_nonneg_of_le_one {ρ₀ : Y → ℝ}
    (h : IsRealConvexModular ρ₀) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (u : Y) :
    ρ₀ (α • u) ≤ α * ρ₀ u := by
  have hle := h.map_smul_le_of_abs_le_one (by rwa [abs_of_nonneg hα0]) u
  rwa [abs_of_nonneg hα0] at hle

/-- The norm functional `fun u : E ↦ ‖u‖` on any normed `ℝ`-space `E` is a finite real convex
modular. -/
theorem isRealConvexModular_norm (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    IsRealConvexModular (fun u : E ↦ ‖u‖) where
  nonneg := norm_nonneg
  map_eq_zero_iff _ := norm_eq_zero
  map_smul_of_abs_eq_one {α} hα u := by rw [norm_smul, Real.norm_eq_abs, hα, one_mul]
  map_smul_add_le_convex {α β} hα hβ _ u v := by
    calc
      ‖α • u + β • v‖ ≤ ‖α • u‖ + ‖β • v‖ := norm_add_le _ _
      _ = α * ‖u‖ + β * ‖v‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg hα, abs_of_nonneg hβ]

/-- Embedding `fun u : E ↦ ‖u‖` via `IsRealModular.toFunctionModular` recovers
`FunctionModular.normModular ℝ E`. -/
@[simp]
theorem toFunctionModular_norm_eq_normModular (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] :
    (isRealConvexModular_norm E).isRealModular.toFunctionModular = normModular ℝ E := by
  ext u
  rfl

/-- The absolute value functional `abs : ℝ → ℝ` is a finite real convex modular on `ℝ`. -/
theorem isRealConvexModular_abs : IsRealConvexModular (abs : ℝ → ℝ) := by
  simpa only [Real.norm_eq_abs] using isRealConvexModular_norm ℝ

/-- Counterexample to the un-absoluted inequality `ρ₀ (α • u) ≤ α * ρ₀ u` for `|α| ≤ 1`:
`abs : ℝ → ℝ` satisfies `IsRealConvexModular abs`, `|(-1 : ℝ)| ≤ 1`, and
`¬ (abs ((-1 : ℝ) • (1 : ℝ)) ≤ (-1 : ℝ) * abs (1 : ℝ))`. -/
theorem isRealConvexModular_abs_not_smul_le_unabs :
    IsRealConvexModular (abs : ℝ → ℝ) ∧ |(-1 : ℝ)| ≤ 1 ∧
      ¬ (abs ((-1 : ℝ) • (1 : ℝ)) ≤ (-1 : ℝ) * abs (1 : ℝ)) := by
  refine ⟨isRealConvexModular_abs, by norm_num, ?_⟩
  norm_num

/-- Finite convex combination inequality on `Finset.range n` for a convex `FunctionModular ℝ Y`:
if `0 ≤ lam i` for all `i ∈ Finset.range n` and `∑ i ∈ Finset.range n, lam i = 1`, then
`ρ (∑ i ∈ Finset.range n, lam i • u i) ≤ ∑ i ∈ Finset.range n, ENNReal.ofReal (lam i) * ρ (u i)`. -/
theorem map_sum_range_smul_le (ρ : FunctionModular ℝ Y) [ρ.IsConvex] (n : ℕ)
    {lam : ℕ → ℝ} (hlam : ∀ i ∈ Finset.range n, 0 ≤ lam i)
    (hsum : ∑ i ∈ Finset.range n, lam i = 1) (u : ℕ → Y) :
    ρ (∑ i ∈ Finset.range n, lam i • u i) ≤
      ∑ i ∈ Finset.range n, ENNReal.ofReal (lam i) * ρ (u i) :=
  ρ.map_sum_real_smul_le (Finset.range n) hlam hsum.le u

/-- Finite subconvex Jensen inequality for a finite real convex modular `ρ₀`: if `0 ≤ lam i` for
all `i ∈ s` and `∑ i ∈ s, lam i ≤ 1`, then
`ρ₀ (∑ i ∈ s, lam i • u i) ≤ ∑ i ∈ s, lam i * ρ₀ (u i)`. -/
theorem IsRealConvexModular.map_sum_smul_le {ρ₀ : Y → ℝ} (h : IsRealConvexModular ρ₀)
    {ι : Type*} (s : Finset ι) {lam : ι → ℝ} (hlam : ∀ i ∈ s, 0 ≤ lam i)
    (hsum : ∑ i ∈ s, lam i ≤ 1) (u : ι → Y) :
    ρ₀ (∑ i ∈ s, lam i • u i) ≤ ∑ i ∈ s, lam i * ρ₀ (u i) := by
  have hconv : h.isRealModular.toFunctionModular.IsConvex := h.isConvex
  have hle := h.isRealModular.toFunctionModular.map_sum_real_smul_le s hlam hsum u
  have hrhs : (∑ i ∈ s, ENNReal.ofReal (lam i) * h.isRealModular.toFunctionModular (u i)) =
      ENNReal.ofReal (∑ i ∈ s, lam i * ρ₀ (u i)) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun i hi ↦ mul_nonneg (hlam i hi) (h.nonneg (u i))]
    exact Finset.sum_congr rfl fun i hi ↦ by
      rw [h.isRealModular.toFunctionModular_apply, ENNReal.ofReal_mul (hlam i hi)]
  rw [hrhs] at hle
  exact (h.isRealModular.toFunctionModular_le_ofReal_iff
    (Finset.sum_nonneg fun i hi ↦ mul_nonneg (hlam i hi) (h.nonneg (u i)))).1 hle

/-- Finite convex combination inequality on `Finset.range n` for a finite real convex modular
`ρ₀`: if `0 ≤ lam i` for all `i ∈ Finset.range n` and `∑ i ∈ Finset.range n, lam i = 1`, then
`ρ₀ (∑ i ∈ Finset.range n, lam i • u i) ≤ ∑ i ∈ Finset.range n, lam i * ρ₀ (u i)`. -/
theorem IsRealConvexModular.map_sum_range_smul_le {ρ₀ : Y → ℝ} (h : IsRealConvexModular ρ₀)
    (n : ℕ) {lam : ℕ → ℝ} (hlam : ∀ i ∈ Finset.range n, 0 ≤ lam i)
    (hsum : ∑ i ∈ Finset.range n, lam i = 1) (u : ℕ → Y) :
    ρ₀ (∑ i ∈ Finset.range n, lam i • u i) ≤ ∑ i ∈ Finset.range n, lam i * ρ₀ (u i) :=
  h.map_sum_smul_le (Finset.range n) hlam hsum.le u

/-- Scalar multiplication by `c : ℝ` with `|c| ≤ 1` preserves `FunctionModular.Tendsto` over `ℝ`. -/
theorem tendsto_real_smul_of_abs_le_one (ρ : FunctionModular ℝ Y) {ι : Type*} {u : ι → Y}
    {l : Filter ι} {x : Y} {c : ℝ} (hc : |c| ≤ 1) (hu : ρ.Tendsto u l x) :
    ρ.Tendsto (fun i ↦ c • u i) l (c • x) :=
  ρ.tendsto_smul_of_norm_le_one (by simpa only [Real.norm_eq_abs] using hc) hu

/-- Scalar multiplication by `c : ℝ` with `|c| ≤ 1` preserves `RealTendsto ρ₀` for any finite real
modular `ρ₀`. -/
theorem tendsto_smul_of_abs_le_one_realModular {ρ₀ : Y → ℝ} (h : IsRealModular ρ₀) {ι : Type*}
    {u : ι → Y} {l : Filter ι} {x : Y} {c : ℝ} (hc : |c| ≤ 1) (hu : RealTendsto ρ₀ u l x) :
    RealTendsto ρ₀ (fun i ↦ c • u i) l (c • x) :=
  h.realTendsto_iff_tendsto.2
    (h.toFunctionModular.tendsto_real_smul_of_abs_le_one hc (h.realTendsto_iff_tendsto.1 hu))

/-- In Nakano's variable-exponent sequence space (`nakanoVarSeqModular`), the sequence
`u n = Pi.single n (3 / 4 : ℝ)` in `nakanoVarSeqModular.space` converges to `0 ∈ space`, yet for
`α = 2` (`|α| > 1`), `fun n ↦ α • u n` fails to converge to `α • 0`. -/
theorem nakanoVarSeqModular_tendsto_not_smul_gt_one :
    (∀ n : ℕ, Pi.single n (3 / 4 : ℝ) ∈ nakanoVarSeqModular.space) ∧
      (0 : ℕ → ℝ) ∈ nakanoVarSeqModular.space ∧
      nakanoVarSeqModular.Tendsto (fun n : ℕ ↦ Pi.single n (3 / 4 : ℝ)) Filter.atTop 0 ∧
      |(2 : ℝ)| > 1 ∧
      ¬ nakanoVarSeqModular.Tendsto
          (fun n : ℕ ↦ (2 : ℝ) • Pi.single n (3 / 4 : ℝ)) Filter.atTop ((2 : ℝ) • 0) := by
  refine ⟨single_three_fourths_mem_space_nakanoVarSeqModular, nakanoVarSeqModular.space.zero_mem,
    tendsto_single_three_fourths_nakanoVarSeqModular, by norm_num, ?_⟩
  simpa only [smul_zero] using not_tendsto_two_smul_single_three_fourths_nakanoVarSeqModular

/-- Modular convergence of `u_n` to `x` in a convex modular space does not imply modular
convergence of `α • u_n` to `α • x` for scalars `α` satisfying `|α| > 1`. -/
theorem exists_tendsto_not_tendsto_smul_gt_one_nakanoVarSeqModular :
    ∃ (u : ℕ → ℕ → ℝ) (x : ℕ → ℝ) (α : ℝ),
      (∀ n, u n ∈ nakanoVarSeqModular.space) ∧ x ∈ nakanoVarSeqModular.space ∧
        1 < |α| ∧ nakanoVarSeqModular.Tendsto u Filter.atTop x ∧
        ¬ nakanoVarSeqModular.Tendsto (fun n ↦ α • u n) Filter.atTop (α • x) := by
  rcases nakanoVarSeqModular_tendsto_not_smul_gt_one with ⟨hu, h0, ht, h2, hnt⟩
  exact ⟨fun n ↦ Pi.single n (3 / 4 : ℝ), 0, 2, hu, h0, h2, ht, hnt⟩

/-- Convex `Δ_k` chain inequality on `ρ.space`: if `ρ` is convex, `1 < k`, and `ρ.HasDeltaK k τ`,
then `ρ u ≤ ENNReal.ofReal τ * ρ ((1 / k) • u)` and
`ENNReal.ofReal τ * ρ ((1 / k) • u) ≤ ENNReal.ofReal (τ / k) * ρ u` for all `u ∈ ρ.space`. -/
theorem map_le_div_of_hasDeltaK (ρ : FunctionModular ℝ Y) [ρ.IsConvex] {k τ : ℝ}
    (hk : 1 < k) (hΔ : ρ.HasDeltaK k τ) {u : Y} (hu : u ∈ ρ.space) :
    ρ u ≤ ENNReal.ofReal τ * ρ ((1 / k) • u) ∧
      ENNReal.ofReal τ * ρ ((1 / k) • u) ≤ ENNReal.ofReal (τ / k) * ρ u := by
  have hk0 : 0 < k := zero_lt_one.trans hk
  have h1k_pos : 0 < 1 / k := one_div_pos.2 hk0
  have h1k_abs : |1 / k| ≤ 1 := by
    rw [abs_of_pos h1k_pos]
    exact div_le_one_of_le₀ hk.le hk0.le
  have hmem : (1 / k) • u ∈ ρ.space := ρ.space.smul_mem (1 / k) hu
  have hku : k • ((1 / k) • u) = u := by
    rw [smul_smul, mul_one_div_cancel hk0.ne', one_smul]
  refine ⟨?_, ?_⟩
  · simpa only [RCLike.ofReal_real_eq_id, id_eq, hku] using hΔ.smul_le hmem
  · calc
      ENNReal.ofReal τ * ρ ((1 / k) • u)
          ≤ ENNReal.ofReal τ * (ENNReal.ofReal |1 / k| * ρ u) :=
        mul_le_mul_right (ρ.map_real_smul_le_of_abs_le_one h1k_abs u) _
      _ = ENNReal.ofReal (τ / k) * ρ u := by
        rw [abs_of_pos h1k_pos, ← mul_assoc, ← ENNReal.ofReal_mul hΔ.pos.le, mul_one_div]

/-- Subcritical `Δ_k` degeneracy on `ρ.space`: if `ρ` is a convex `FunctionModular ℝ Y` satisfying
`ρ.HasDeltaK k τ` with `1 < k` and `τ < k`, then `ρ u = 0` (and `u = 0`) for every `u ∈ ρ.space`. -/
theorem map_eq_zero_of_hasDeltaK_lt (ρ : FunctionModular ℝ Y) [ρ.IsConvex] {k τ : ℝ}
    (hk : 1 < k) (hΔ : ρ.HasDeltaK k τ) (hτk : τ < k) {u : Y} (hu : u ∈ ρ.space) :
    ρ u = 0 ∧ u = 0 := by
  have hu0 : u = 0 := ρ.eq_zero_of_hasDeltaK_lt hk hΔ hτk hu
  exact ⟨(ρ.map_eq_zero_iff u).2 hu0, hu0⟩

/-- Sharpness lower bound `k ≤ τ` for a convex `FunctionModular ℝ Y` satisfying `ρ.HasDeltaK k τ`
(`1 < k`) whenever `ρ.space` contains a nonzero element. -/
theorem le_of_hasDeltaK (ρ : FunctionModular ℝ Y) [ρ.IsConvex] {k τ : ℝ}
    (hk : 1 < k) (hΔ : ρ.HasDeltaK k τ) (hne : ∃ u ∈ ρ.space, u ≠ 0) :
    k ≤ τ :=
  ρ.hasDeltaK_le hk hΔ hne

/-- Real-valued convex `Δ_k` chain inequality: if `h : IsRealConvexModular ρ₀`, `1 < k`, and
`HasRealDeltaK ρ₀ h.isRealModular k τ`, then `ρ₀ u ≤ τ * ρ₀ ((1 / k) • u)` and
`τ * ρ₀ ((1 / k) • u) ≤ (τ / k) * ρ₀ u` for all `u : Y`. -/
theorem IsRealConvexModular.le_div_of_hasRealDeltaK {ρ₀ : Y → ℝ} (h : IsRealConvexModular ρ₀)
    {k τ : ℝ} (hk : 1 < k) (hΔ : HasRealDeltaK ρ₀ h.isRealModular k τ) (u : Y) :
    ρ₀ u ≤ τ * ρ₀ ((1 / k) • u) ∧ τ * ρ₀ ((1 / k) • u) ≤ (τ / k) * ρ₀ u := by
  have hk0 : 0 < k := zero_lt_one.trans hk
  have h1k_pos : 0 < 1 / k := one_div_pos.2 hk0
  have h1k_le : 1 / k ≤ 1 := div_le_one_of_le₀ hk.le hk0.le
  have hmem : (1 / k) • u ∈ realModularSpace ρ₀ h.isRealModular := by
    rw [h.realModularSpace_eq_top]
    trivial
  have hku : k • ((1 / k) • u) = u := by
    rw [smul_smul, mul_one_div_cancel hk0.ne', one_smul]
  refine ⟨?_, ?_⟩
  · simpa only [hku] using hΔ.2 ((1 / k) • u) hmem
  · calc
      τ * ρ₀ ((1 / k) • u) ≤ τ * ((1 / k) * ρ₀ u) :=
        mul_le_mul_of_nonneg_left
          (h.map_smul_le_of_nonneg_of_le_one h1k_pos.le h1k_le u) hΔ.1.le
      _ = (τ / k) * ρ₀ u := by ring

/-- Real-valued subcritical `Δ_k` degeneracy: if `h : IsRealConvexModular ρ₀` satisfies
`HasRealDeltaK ρ₀ h.isRealModular k τ` with `1 < k` and `τ < k`, then `ρ₀ u = 0` (and `u = 0`)
for every `u : Y`. -/
theorem IsRealConvexModular.map_eq_zero_of_hasRealDeltaK_lt {ρ₀ : Y → ℝ}
    (h : IsRealConvexModular ρ₀) {k τ : ℝ} (hk : 1 < k)
    (hΔ : HasRealDeltaK ρ₀ h.isRealModular k τ) (hτk : τ < k) (u : Y) :
    ρ₀ u = 0 ∧ u = 0 := by
  have hconv : h.isRealModular.toFunctionModular.IsConvex := h.isConvex
  have hu_mem : u ∈ h.isRealModular.toFunctionModular.space := by
    rw [← realModularSpace_eq_space, h.realModularSpace_eq_top]
    trivial
  have hu0 : u = 0 := h.isRealModular.toFunctionModular.eq_zero_of_hasDeltaK_lt hk
    (h.isRealModular.hasRealDeltaK_iff_hasDeltaK.1 hΔ) hτk hu_mem
  exact ⟨(h.map_eq_zero_iff u).2 hu0, hu0⟩

/-- Sharpness lower bound `k ≤ τ` for a finite real convex modular satisfying `HasRealDeltaK`
(`1 < k`) whenever `realModularSpace ρ₀ h.isRealModular` contains a nonzero element. -/
theorem IsRealConvexModular.le_of_hasRealDeltaK {ρ₀ : Y → ℝ} (h : IsRealConvexModular ρ₀)
    {k τ : ℝ} (hk : 1 < k) (hΔ : HasRealDeltaK ρ₀ h.isRealModular k τ)
    (hne : ∃ u ∈ realModularSpace ρ₀ h.isRealModular, u ≠ 0) :
    k ≤ τ := by
  have hconv : h.isRealModular.toFunctionModular.IsConvex := h.isConvex
  exact h.isRealModular.toFunctionModular.le_of_hasDeltaK hk
    (h.isRealModular.hasRealDeltaK_iff_hasDeltaK.1 hΔ)
    (by simpa only [realModularSpace_eq_space] using hne)

/-- Sharpness lower bound `k ≤ τ` for a finite real convex modular on any `[Nontrivial Y]`
satisfying `HasRealDeltaK` (`1 < k`). -/
theorem IsRealConvexModular.le_of_hasRealDeltaK_of_nontrivial [Nontrivial Y] {ρ₀ : Y → ℝ}
    (h : IsRealConvexModular ρ₀) {k τ : ℝ} (hk : 1 < k)
    (hΔ : HasRealDeltaK ρ₀ h.isRealModular k τ) :
    k ≤ τ := by
  obtain ⟨u, hu0⟩ := exists_ne (0 : Y)
  refine h.le_of_hasRealDeltaK hk hΔ ⟨u, ?_, hu0⟩
  rw [h.realModularSpace_eq_top]
  trivial

end ModularRemarks

end FunctionModular
