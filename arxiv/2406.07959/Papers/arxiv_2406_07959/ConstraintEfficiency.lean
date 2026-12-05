module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elisabeth Halser, Elisabeth Finhold, Neele
   Leithäuser, Jan Schwientek, Katrin Teichert, Karl-Heinz Küfer, "Multicriteria Adjustable
   Robustness", arXiv:2406.07959, https://arxiv.org/abs/2406.07959. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_07959.MaroEfficiency

import Mathlib.Tactic.Linarith

/-!
# Constraint MARO-Efficiency (Section 4.2)

Formalization of Section 4.2 ("Constraint efficiency") of *Multicriteria Adjustable Robustness*
(`arXiv:2406.07959v1`, Halser et al.) in `namespace Papers.arxiv_2406_07959`, building on
`Papers.arxiv_2406_07959.MaroEfficiency` and `PaperLib.Optimization.Multiobjective.*`:

- **Three-stage $\varepsilon$-constraint objective in `EReal`**: `maroConstraintInnerVal` and
  `maroConstraintObj`, where empty inner minimization evaluates to `⊤` (`+∞`) and empty outer
  maximization evaluates to `⊥` (`-∞`) by complete-lattice conventions, together with singleton
  evaluations, threshold congruence, antitonicity in `ε`, Weierstrass inner attainment, Pareto-set
  infimum invariance, and `maroConstraintObj_le_coe_iff` / `maroConstraintObj_le_self_iff`.
- **Constraint MARO-efficiency**: `IsStrictlyConstraintMaroEfficient`,
  `IsConstraintMaroEfficient`, and `IsWeaklyConstraintMaroEfficient`, characterizations (`<`, `≤`,
  `IsMinOn`, `⨅`), strict-to-non-strict implication, and automatic finiteness of the guarantee on
  nontrivial decision sets.
- **Objective-index switching**:
  `IsStrictlyConstraintMaroEfficient.switch_index` and
  `IsStrictlyConstraintMaroEfficient.of_update_guarantee`.
- **Scenario-wise guarantee bounds**:
  `exists_mem_le_of_maroConstraintObj_ne_top`, `IsConstraintMaroEfficient.exists_mem_le`,
  `IsStrictlyConstraintMaroEfficient.exists_mem_le`, and `remark18_infeasible_bound_counterexample`.
- **Objective-space image and weak nondominance**:
  `maroConstraintMinVal`, `maroConstraintPointEReal`, `maroConstraintImageEReal`,
  `maroConstraintPoint`, and `maroConstraintImage`.
- **Multi-scenario MARO-efficiency**:
  `IsStrictlyConstraintMaroEfficient.isStrictlyMultiScenarioMaroEfficient_lower`, continuum
  adjustable benchmark, and sharpness witnesses.

## Main declarations

- `Papers.arxiv_2406_07959.maroConstraintInnerVal`,
  `Papers.arxiv_2406_07959.maroConstraintObj`,
  `Papers.arxiv_2406_07959.exists_isMinOn_maroConstraintInnerVal`,
  `Papers.arxiv_2406_07959.maroConstraintInnerVal_eq_iInf_paretoSet`,
  `Papers.arxiv_2406_07959.maroConstraintObj_le_coe_iff`,
  `Papers.arxiv_2406_07959.maroConstraintObj_le_self_iff`.
- `Papers.arxiv_2406_07959.IsStrictlyConstraintMaroEfficient`,
  `Papers.arxiv_2406_07959.IsConstraintMaroEfficient`,
  `Papers.arxiv_2406_07959.IsWeaklyConstraintMaroEfficient`,
  `Papers.arxiv_2406_07959.IsStrictlyConstraintMaroEfficient.isConstraintMaroEfficient`,
  `Papers.arxiv_2406_07959.IsStrictlyConstraintMaroEfficient.maroConstraintObj_ne_top`,
  `Papers.arxiv_2406_07959.IsStrictlyConstraintMaroEfficient.maroConstraintObj_ne_bot`.
- `Papers.arxiv_2406_07959.maroConstraintObj_update_le_of_eq_coe`,
  `Papers.arxiv_2406_07959.IsStrictlyConstraintMaroEfficient.of_update_guarantee`,
  `Papers.arxiv_2406_07959.IsStrictlyConstraintMaroEfficient.switch_index`.
- `Papers.arxiv_2406_07959.exists_mem_le_of_maroConstraintObj_ne_top`,
  `Papers.arxiv_2406_07959.IsConstraintMaroEfficient.exists_mem_le`,
  `Papers.arxiv_2406_07959.IsStrictlyConstraintMaroEfficient.exists_mem_le`,
  `Papers.arxiv_2406_07959.remark18_infeasible_bound_counterexample`.
- `Papers.arxiv_2406_07959.maroConstraintMinVal`,
  `Papers.arxiv_2406_07959.maroConstraintPointEReal`,
  `Papers.arxiv_2406_07959.maroConstraintImageEReal`,
  `Papers.arxiv_2406_07959.isWeaklyEfficient_of_mem_maroConstraintImageEReal`,
  `Papers.arxiv_2406_07959.maroConstraintPoint`,
  `Papers.arxiv_2406_07959.maroConstraintImage`,
  `Papers.arxiv_2406_07959.isWeaklyEfficient_of_mem_maroConstraintImage`.
- `Papers.arxiv_2406_07959.IsStrictlyConstraintMaroEfficient`
  (`isStrictlyMultiScenarioMaroEfficient_lower`),
  `Papers.arxiv_2406_07959.adjustableContinuum_isStrictlyConstraintMaroEfficient`,
  `Papers.arxiv_2406_07959.exists_strictlyMultiScenario_lower_not_constraint`.

## Source correspondence

Anchored to Section 4.2 (`lines 616–739`, plus the `line 860` weak-efficiency note) of
`paper.tex` (`arXiv:2406.07959v1`):
- Objective $f_{\varepsilon, j}$ (`lines 619–625`): `maroConstraintInnerVal`, `maroConstraintObj`,
  `exists_isMinOn_maroConstraintInnerVal`, `maroConstraintInnerVal_eq_iInf_paretoSet`,
  `maroConstraintObj_le_coe_iff`, `maroConstraintObj_le_self_iff`.
- Constraint MARO-efficiency (`lines 627–632`, `line 860`): `IsStrictlyConstraintMaroEfficient`,
  `IsConstraintMaroEfficient`, `IsWeaklyConstraintMaroEfficient`,
  `isStrictlyConstraintMaroEfficient_iff_lt`, `isConstraintMaroEfficient_iff_eq_iInf`,
  `isStrictlyConstraintMaroEfficient_iff_isConstraintMaroEfficient_and_eq`.
- `\label{switchlem}` (`lines 636–648`): `maroConstraintObj_update_le_of_eq_coe`,
  `IsStrictlyConstraintMaroEfficient.of_update_guarantee`,
  `IsStrictlyConstraintMaroEfficient.switch_index`,
  `exists_isConstraintMaroEfficient_not_switch_index`.
- `\label{constraintbound}` (`lines 652–657`): `exists_mem_le_of_maroConstraintObj_ne_top`,
  `exists_mem_le_toReal_of_maroConstraintObj_ne_top`, `IsConstraintMaroEfficient.exists_mem_le`,
  `IsConstraintMaroEfficient.exists_mem_le_toReal`,
  `IsStrictlyConstraintMaroEfficient.exists_mem_le`,
  `IsStrictlyConstraintMaroEfficient.exists_mem_le_toReal`,
  `remark18_infeasible_bound_counterexample`.
- Objective image & `\label{constraintfront}` (`lines 661–685`): `maroConstraintMinVal`,
  `maroConstraintPointEReal`, `maroConstraintImageEReal`,
  `isWeaklyEfficient_of_mem_maroConstraintImageEReal`, `weakParetoSet_maroConstraintImageEReal`,
  `maroConstraintPoint`, `maroConstraintImage`, `isWeaklyEfficient_of_mem_maroConstraintImage`,
  `weakParetoSet_maroConstraintImage`, `maroConstraintImage_infeasible_toReal_counterexample`,
  `exists_mem_maroConstraintImage_not_isEfficient`.
- `\label{theostrictconst}` (`lines 690–738`):
  `IsStrictlyConstraintMaroEfficient.isStrictlyMultiScenarioMaroEfficient_lower`,
  `exists_isConstraintMaroEfficient_not_multiScenario_lower`,
  `exists_strictlyMultiScenario_lower_not_constraint`,
  `adjustableContinuum_isStrictlyConstraintMaroEfficient`.

## Formalization Notes

1. **Bracket order and quantifier domain (`lines 627–632`)**: the displayed condition writes
   $f_{\varepsilon, j}(x') \; [< / \leq] \; f_{\varepsilon, j}(x)$ opposite `[strictly / -]` without
   restricting $x'$ to $\mathcal{X} \setminus \{x\}$. As confirmed in `\label{switchlem}` (`line
   641`) and `\label{theostrictconst}` (`lines 694–700`), strict efficiency negates $\leq$ on
   $\mathcal{X} \setminus \{x\}$ while non-strict efficiency negates $<$ on $\mathcal{X}$.
2. **Extended-real codomain and feasibility in `\label{constraintbound}` (`lines 619, 624,
   652–657`)**: if $\varepsilon$ is infeasible for all $x' \in \mathcal{X}$, then $f_{\varepsilon,
   j} \equiv +\infty$, making every $x \in \mathcal{X}$ non-strictly efficient (and strictly so on
   singletons) while violating the off-$j$ scenario bounds
   (`remark18_infeasible_bound_counterexample`).
   The bound holds whenever $f_{\varepsilon, j}(x) < +\infty$ (automatic under strict efficiency
   when $|\mathcal{X}| \geq 2$).
3. **Finiteness in $im_j^f(E)$ (`lines 661–685`)**: weak nondominance holds unconditionally in
   `ι → EReal`, and in `ι → ℝ` when $\inf_{x \in \mathcal{X}} f_{\varepsilon, j}(x)$ is finite for
   every $\varepsilon \in E$; unguarded `.toReal` truncation of $+\infty$ to $0$ breaks weak
   nondominance (`maroConstraintImage_infeasible_toReal_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2406_07959

open Multiobjective
open PaperLib.Optimization.Multiobjective (epsilonConstraintSet epsilonConstraintSet_empty
  epsilonConstraintSet_congr_threshold epsilonConstraintSet_mono_of_forall_ne
  exists_isMinOn_epsilonConstraintSet_of_isCompact)

/-! ### Three-stage $\varepsilon$-constraint objective in `EReal` -/

section ConstraintObjective

variable {X Ω W ι : Type*}

/-- Inner wait-and-see $\varepsilon$-constraint value
`⨅ y ∈ epsilonConstraintSet (Y x u) (f x u) j ε, (f x u y j : EReal)` (`⊤` when empty). -/
noncomputable def maroConstraintInnerVal (Y : X → Ω → Set W) (f : X → Ω → W → ι → ℝ)
    (ε : ι → ℝ) (j : ι) (x : X) (u : Ω) : EReal :=
  ⨅ y ∈ epsilonConstraintSet (Y x u) (f x u) j ε, (f x u y j : EReal)

theorem maroConstraintInnerVal_def (Y : X → Ω → Set W) (f : X → Ω → W → ι → ℝ) (ε : ι → ℝ)
    (j : ι) (x : X) (u : Ω) : maroConstraintInnerVal Y f ε j x u =
      ⨅ y ∈ epsilonConstraintSet (Y x u) (f x u) j ε, (f x u y j : EReal) := rfl

@[grind =]
theorem maroConstraintInnerVal_apply (Y : X → Ω → Set W) (f : X → Ω → W → ι → ℝ) (ε : ι → ℝ)
    (j : ι) (x : X) (u : Ω) : maroConstraintInnerVal Y f ε j x u =
      ⨅ y ∈ epsilonConstraintSet (Y x u) (f x u) j ε, (f x u y j : EReal) := rfl

/-- If `epsilonConstraintSet (Y x u) (f x u) j ε` is empty, `maroConstraintInnerVal` equals `⊤`. -/
theorem maroConstraintInnerVal_of_eq_empty {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ}
    {ε : ι → ℝ} {j : ι} {x : X} {u : Ω}
    (hempty : epsilonConstraintSet (Y x u) (f x u) j ε = ∅) :
    maroConstraintInnerVal Y f ε j x u = ⊤ := by
  simp only [maroConstraintInnerVal_def, hempty, Set.mem_empty_iff_false, iInf_false, iInf_top]

@[simp, grind =]
theorem maroConstraintInnerVal_empty (f : X → Ω → W → ι → ℝ) (ε : ι → ℝ) (j : ι) (x : X)
    (u : Ω) : maroConstraintInnerVal (fun _ _ ↦ (∅ : Set W)) f ε j x u = ⊤ :=
  maroConstraintInnerVal_of_eq_empty (epsilonConstraintSet_empty (f x u) j ε)

/-- `maroConstraintInnerVal Y f ε j x u = ⊤` iff `epsilonConstraintSet (Y x u) (f x u) j ε = ∅`. -/
theorem maroConstraintInnerVal_eq_top_iff {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ}
    {ε : ι → ℝ} {j : ι} {x : X} {u : Ω} : maroConstraintInnerVal Y f ε j x u = ⊤ ↔
      epsilonConstraintSet (Y x u) (f x u) j ε = ∅ := by
  refine ⟨fun htop ↦ Set.eq_empty_iff_forall_notMem.mpr fun y hy ↦ ?_,
    maroConstraintInnerVal_of_eq_empty⟩
  have hle : maroConstraintInnerVal Y f ε j x u ≤ (f x u y j : EReal) :=
    biInf_le (fun y' ↦ (f x u y' j : EReal)) hy
  rw [htop] at hle
  exact EReal.coe_ne_top (f x u y j) (top_unique hle)

/-- `maroConstraintInnerVal Y f ε j x u ≠ ⊤` iff `epsilonConstraintSet` is nonempty. -/
theorem maroConstraintInnerVal_ne_top_iff {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ}
    {ε : ι → ℝ} {j : ι} {x : X} {u : Ω} : maroConstraintInnerVal Y f ε j x u ≠ ⊤ ↔
      (epsilonConstraintSet (Y x u) (f x u) j ε).Nonempty := by
  rw [ne_eq, maroConstraintInnerVal_eq_top_iff, Set.nonempty_iff_ne_empty]

theorem maroConstraintInnerVal_le_of_mem {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ}
    {ε : ι → ℝ} {j : ι} {x : X} {u : Ω} {y : W}
    (hy : y ∈ epsilonConstraintSet (Y x u) (f x u) j ε) :
    maroConstraintInnerVal Y f ε j x u ≤ (f x u y j : EReal) :=
  biInf_le (fun y' ↦ (f x u y' j : EReal)) hy

theorem le_maroConstraintInnerVal_iff {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ} {ε : ι → ℝ}
    {j : ι} {x : X} {u : Ω} {c : EReal} : c ≤ maroConstraintInnerVal Y f ε j x u ↔
      ∀ y ∈ epsilonConstraintSet (Y x u) (f x u) j ε, c ≤ (f x u y j : EReal) := le_iInf₂_iff

/-- On singleton wait-and-see `Y x u = {y₀}` satisfying off-`j` bounds, `maroConstraintInnerVal`
evaluates to `(f x u y₀ j : EReal)`. -/
theorem maroConstraintInnerVal_eq_coe_of_eq_singleton {Y : X → Ω → Set W}
    {f : X → Ω → W → ι → ℝ} {ε : ι → ℝ} {j : ι} {x : X} {u : Ω} {y₀ : W}
    (hY : Y x u = {y₀}) (hε : ∀ i, i ≠ j → f x u y₀ i ≤ ε i) :
    maroConstraintInnerVal Y f ε j x u = (f x u y₀ j : EReal) := by
  apply le_antisymm (maroConstraintInnerVal_le_of_mem ⟨hY ▸ Set.mem_singleton y₀, hε⟩)
  refine le_maroConstraintInnerVal_iff.mpr fun y hy ↦ ?_
  have hy_eq : y = y₀ := Set.mem_singleton_iff.mp (hY ▸ hy.1)
  rw [hy_eq]

/-- On singleton wait-and-see `Y x u = {y₀}` violating an off-`j` bound, `maroConstraintInnerVal`
evaluates to `⊤`. -/
theorem maroConstraintInnerVal_eq_top_of_eq_singleton {Y : X → Ω → Set W}
    {f : X → Ω → W → ι → ℝ} {ε : ι → ℝ} {j : ι} {x : X} {u : Ω} {y₀ : W}
    (hY : Y x u = {y₀}) {i : ι} (hij : i ≠ j) (hgt : ε i < f x u y₀ i) :
    maroConstraintInnerVal Y f ε j x u = ⊤ := by
  refine maroConstraintInnerVal_of_eq_empty (Set.eq_empty_iff_forall_notMem.mpr fun y hy ↦ ?_)
  exact not_lt_of_ge (Set.mem_singleton_iff.mp (hY ▸ hy.1) ▸ hy.2 i hij) hgt

theorem maroConstraintInnerVal_congr_threshold {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ}
    {ε ε' : ι → ℝ} {j : ι} (hε : ∀ i, i ≠ j → ε i = ε' i) (x : X) (u : Ω) :
    maroConstraintInnerVal Y f ε j x u = maroConstraintInnerVal Y f ε' j x u := by
  simp only [maroConstraintInnerVal_def, epsilonConstraintSet_congr_threshold hε]

@[simp]
theorem maroConstraintInnerVal_update_self [DecidableEq ι] (Y : X → Ω → Set W)
    (f : X → Ω → W → ι → ℝ) (ε : ι → ℝ) (j : ι) (r : ℝ) (x : X) (u : Ω) :
    maroConstraintInnerVal Y f (Function.update ε j r) j x u =
      maroConstraintInnerVal Y f ε j x u :=
  maroConstraintInnerVal_congr_threshold (fun _ hi ↦ Function.update_of_ne hi r ε) x u

theorem maroConstraintInnerVal_anti_of_forall_ne {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ}
    {ε ε' : ι → ℝ} {j : ι} (hε : ∀ i, i ≠ j → ε i ≤ ε' i) (x : X) (u : Ω) :
    maroConstraintInnerVal Y f ε' j x u ≤ maroConstraintInnerVal Y f ε j x u :=
  biInf_mono (epsilonConstraintSet_mono_of_forall_ne Set.Subset.rfl hε)

theorem maroConstraintInnerVal_anti {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ}
    {ε ε' : ι → ℝ} (hε : ε ≤ ε') (j : ι) (x : X) (u : Ω) :
    maroConstraintInnerVal Y f ε' j x u ≤ maroConstraintInnerVal Y f ε j x u :=
  maroConstraintInnerVal_anti_of_forall_ne (fun i _ ↦ hε i) x u

/-- On compact `Y x u` with continuous `y ↦ f x u y j`, `maroConstraintInnerVal` is never `⊥`. -/
theorem maroConstraintInnerVal_ne_bot_of_isCompact [TopologicalSpace W] {Y : X → Ω → Set W}
    {f : X → Ω → W → ι → ℝ} {ε : ι → ℝ} {j : ι} {x : X} {u : Ω} (hY : IsCompact (Y x u))
    (hf : ContinuousOn (fun y ↦ f x u y j) (Y x u)) :
    maroConstraintInnerVal Y f ε j x u ≠ ⊥ := by
  obtain ⟨m, hm⟩ := (hY.image_of_continuousOn hf).bddBelow
  refine ne_bot_of_le_ne_bot (EReal.coe_ne_bot m) (le_maroConstraintInnerVal_iff.mpr fun y hy ↦ ?_)
  exact EReal.coe_le_coe_iff.mpr (hm ⟨y, hy.1, rfl⟩)

/-- Weierstrass attainment for `maroConstraintInnerVal` on compact `Y x u` under continuity. -/
theorem exists_isMinOn_maroConstraintInnerVal [TopologicalSpace W] {Y : X → Ω → Set W}
    {f : X → Ω → W → ι → ℝ} {ε : ι → ℝ} {j : ι} {x : X} {u : Ω} (hY : IsCompact (Y x u))
    (hf : ∀ i, ContinuousOn (fun y ↦ f x u y i) (Y x u))
    (hne : (epsilonConstraintSet (Y x u) (f x u) j ε).Nonempty) :
    ∃ y ∈ epsilonConstraintSet (Y x u) (f x u) j ε,
      IsMinOn (fun y' ↦ f x u y' j) (epsilonConstraintSet (Y x u) (f x u) j ε) y ∧
        IsWeaklyEfficient (Y x u) (f x u) y ∧
        maroConstraintInnerVal Y f ε j x u = (f x u y j : EReal) := by
  obtain ⟨y, hy, hmin, hweak⟩ := exists_isMinOn_epsilonConstraintSet_of_isCompact hY hne hf
  refine ⟨y, hy, hmin, hweak, le_antisymm (maroConstraintInnerVal_le_of_mem hy) ?_⟩
  exact le_maroConstraintInnerVal_iff.mpr fun _ hy' ↦ EReal.coe_le_coe_iff.mpr (hmin hy')

/-- Ehrgott external-stability invariance of `maroConstraintInnerVal` over `paretoSet`. -/
theorem maroConstraintInnerVal_eq_iInf_paretoSet [TopologicalSpace W] [Finite ι]
    {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ} (ε : ι → ℝ) (j : ι) {x : X} {u : Ω}
    (hY : IsCompact (Y x u)) (hf : ∀ i, ContinuousOn (fun y ↦ f x u y i) (Y x u)) :
    maroConstraintInnerVal Y f ε j x u =
      ⨅ y ∈ epsilonConstraintSet (paretoSet (Y x u) (f x u)) (f x u) j ε,
        (f x u y j : EReal) :=
  (iInf_epsilonConstraintSet_paretoSet_eq hY hf j ε).symm

/-- Exact real upper-bound characterization of `maroConstraintInnerVal` on compact `Y x u`. -/
theorem maroConstraintInnerVal_le_coe_iff [TopologicalSpace W] {Y : X → Ω → Set W}
    {f : X → Ω → W → ι → ℝ} {ε : ι → ℝ} {j : ι} {x : X} {u : Ω} (hY : IsCompact (Y x u))
    (hf : ∀ i, ContinuousOn (fun y ↦ f x u y i) (Y x u)) {c : ℝ} :
    maroConstraintInnerVal Y f ε j x u ≤ (c : EReal) ↔
      ∃ y ∈ Y x u, (∀ i, i ≠ j → f x u y i ≤ ε i) ∧ f x u y j ≤ c := by
  refine ⟨fun hle ↦ ?_, fun ⟨y, hyY, hyε, hyc⟩ ↦
    (maroConstraintInnerVal_le_of_mem ⟨hyY, hyε⟩).trans (EReal.coe_le_coe_iff.mpr hyc)⟩
  have hne_top := ne_top_of_le_ne_top (EReal.coe_ne_top c) hle
  obtain ⟨y, hy, _, _, heq⟩ :=
    exists_isMinOn_maroConstraintInnerVal hY hf (maroConstraintInnerVal_ne_top_iff.mp hne_top)
  rw [heq, EReal.coe_le_coe_iff] at hle
  exact ⟨y, hy.1, hy.2, hle⟩

/-- Three-stage $\varepsilon$-constraint MARO objective
`f_{ε, j}(x) = ⨆ u ∈ U, maroConstraintInnerVal Y f ε j x u` in `EReal` (`⊥` when `U = ∅`, and
serving as the guarantee `𝒢_{ε, j} := f_{ε, j}(x)` at an efficient `x`). -/
noncomputable def maroConstraintObj (U : Set Ω) (Y : X → Ω → Set W) (f : X → Ω → W → ι → ℝ)
    (ε : ι → ℝ) (j : ι) (x : X) : EReal :=
  ⨆ u ∈ U, maroConstraintInnerVal Y f ε j x u

theorem maroConstraintObj_def (U : Set Ω) (Y : X → Ω → Set W) (f : X → Ω → W → ι → ℝ)
    (ε : ι → ℝ) (j : ι) (x : X) :
    maroConstraintObj U Y f ε j x = ⨆ u ∈ U, maroConstraintInnerVal Y f ε j x u := rfl

@[grind =]
theorem maroConstraintObj_apply (U : Set Ω) (Y : X → Ω → Set W) (f : X → Ω → W → ι → ℝ)
    (ε : ι → ℝ) (j : ι) (x : X) :
    maroConstraintObj U Y f ε j x = ⨆ u ∈ U, maroConstraintInnerVal Y f ε j x u := rfl

theorem maroConstraintObj_of_eq_empty {U : Set Ω} (hU : U = ∅) (Y : X → Ω → Set W)
    (f : X → Ω → W → ι → ℝ) (ε : ι → ℝ) (j : ι) (x : X) :
    maroConstraintObj U Y f ε j x = ⊥ := by
  simp only [maroConstraintObj_def, hU, Set.mem_empty_iff_false, iSup_false, iSup_bot]

@[simp, grind =]
theorem maroConstraintObj_empty (Y : X → Ω → Set W) (f : X → Ω → W → ι → ℝ) (ε : ι → ℝ)
    (j : ι) (x : X) : maroConstraintObj (∅ : Set Ω) Y f ε j x = ⊥ :=
  maroConstraintObj_of_eq_empty rfl Y f ε j x

@[simp, grind =]
theorem maroConstraintObj_singleton (u₀ : Ω) (Y : X → Ω → Set W) (f : X → Ω → W → ι → ℝ)
    (ε : ι → ℝ) (j : ι) (x : X) :
    maroConstraintObj {u₀} Y f ε j x = maroConstraintInnerVal Y f ε j x u₀ := by
  simp only [maroConstraintObj_def, iSup_singleton]

theorem le_maroConstraintObj_of_mem {U : Set Ω} {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ}
    {ε : ι → ℝ} {j : ι} {x : X} {u : Ω} (hu : u ∈ U) :
    maroConstraintInnerVal Y f ε j x u ≤ maroConstraintObj U Y f ε j x :=
  le_biSup (maroConstraintInnerVal Y f ε j x) hu

theorem maroConstraintObj_le_iff {U : Set Ω} {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ}
    {ε : ι → ℝ} {j : ι} {x : X} {c : EReal} :
    maroConstraintObj U Y f ε j x ≤ c ↔ ∀ u ∈ U, maroConstraintInnerVal Y f ε j x u ≤ c :=
  iSup₂_le_iff

theorem maroConstraintObj_congr_threshold (U : Set Ω) (Y : X → Ω → Set W)
    (f : X → Ω → W → ι → ℝ) {ε ε' : ι → ℝ} {j : ι} (hε : ∀ i, i ≠ j → ε i = ε' i) (x : X) :
    maroConstraintObj U Y f ε j x = maroConstraintObj U Y f ε' j x :=
  iSup_congr fun u ↦ iSup_congr fun _ ↦ maroConstraintInnerVal_congr_threshold hε x u

@[simp]
theorem maroConstraintObj_update_self [DecidableEq ι] (U : Set Ω) (Y : X → Ω → Set W)
    (f : X → Ω → W → ι → ℝ) (ε : ι → ℝ) (j : ι) (r : ℝ) (x : X) :
    maroConstraintObj U Y f (Function.update ε j r) j x = maroConstraintObj U Y f ε j x :=
  maroConstraintObj_congr_threshold U Y f (fun _ hi ↦ Function.update_of_ne hi r ε) x

theorem maroConstraintObj_anti_of_forall_ne (U : Set Ω) (Y : X → Ω → Set W)
    (f : X → Ω → W → ι → ℝ) {ε ε' : ι → ℝ} {j : ι} (hε : ∀ i, i ≠ j → ε i ≤ ε' i) (x : X) :
    maroConstraintObj U Y f ε' j x ≤ maroConstraintObj U Y f ε j x :=
  iSup₂_mono fun u _ ↦ maroConstraintInnerVal_anti_of_forall_ne hε x u

theorem maroConstraintObj_anti (U : Set Ω) (Y : X → Ω → Set W) (f : X → Ω → W → ι → ℝ)
    {ε ε' : ι → ℝ} (hε : ε ≤ ε') (j : ι) (x : X) :
    maroConstraintObj U Y f ε' j x ≤ maroConstraintObj U Y f ε j x :=
  maroConstraintObj_anti_of_forall_ne U Y f (fun i _ ↦ hε i) x

theorem maroConstraintObj_mono_set {U₁ U₂ : Set Ω} (hU : U₁ ⊆ U₂) (Y : X → Ω → Set W)
    (f : X → Ω → W → ι → ℝ) (ε : ι → ℝ) (j : ι) (x : X) :
    maroConstraintObj U₁ Y f ε j x ≤ maroConstraintObj U₂ Y f ε j x := biSup_mono hU

theorem maroConstraintObj_ne_bot_of_isCompact [TopologicalSpace W] {U : Set Ω}
    {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ} {ε : ι → ℝ} {j : ι} {x : X} {u₀ : Ω}
    (hu₀ : u₀ ∈ U) (hY : IsCompact (Y x u₀))
    (hf : ContinuousOn (fun y ↦ f x u₀ y j) (Y x u₀)) :
    maroConstraintObj U Y f ε j x ≠ ⊥ :=
  ne_bot_of_le_ne_bot (maroConstraintInnerVal_ne_bot_of_isCompact hY hf)
    (le_maroConstraintObj_of_mem hu₀)

/-- Under scenario-wise compact `Y x u` and continuous `f x u · j`, `maroConstraintObj = ⊥` iff
`U = ∅`. -/
theorem maroConstraintObj_eq_bot_iff_of_isCompact [TopologicalSpace W] {U : Set Ω}
    {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ} {ε : ι → ℝ} {j : ι} {x : X}
    (hY : ∀ u ∈ U, IsCompact (Y x u))
    (hf : ∀ u ∈ U, ContinuousOn (fun y ↦ f x u y j) (Y x u)) :
    maroConstraintObj U Y f ε j x = ⊥ ↔ U = ∅ :=
  ⟨fun hbot ↦ Set.eq_empty_iff_forall_notMem.mpr fun u hu ↦
      maroConstraintObj_ne_bot_of_isCompact hu (hY u hu) (hf u hu) hbot,
    fun hU ↦ maroConstraintObj_of_eq_empty hU Y f ε j x⟩

theorem nonempty_epsilonConstraintSet_of_maroConstraintObj_ne_top {U : Set Ω}
    {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ} {ε : ι → ℝ} {j : ι} {x : X}
    (hne_top : maroConstraintObj U Y f ε j x ≠ ⊤) {u : Ω} (hu : u ∈ U) :
    (epsilonConstraintSet (Y x u) (f x u) j ε).Nonempty :=
  maroConstraintInnerVal_ne_top_iff.mp
    (ne_top_of_le_ne_top hne_top (le_maroConstraintObj_of_mem hu))

/-- Under a uniform upper bound `M` on `f x u y j` across `u ∈ U` and `y ∈ Y x u`,
`maroConstraintObj ≠ ⊤` holds iff `epsilonConstraintSet (Y x u) (f x u) j ε` is nonempty for all
`u ∈ U`. -/
theorem maroConstraintObj_ne_top_iff_of_bddAbove {U : Set Ω} {Y : X → Ω → Set W}
    {f : X → Ω → W → ι → ℝ} {ε : ι → ℝ} {j : ι} {x : X}
    (hbdd : ∃ M : ℝ, ∀ u ∈ U, ∀ y ∈ Y x u, f x u y j ≤ M) :
    maroConstraintObj U Y f ε j x ≠ ⊤ ↔
      ∀ u ∈ U, (epsilonConstraintSet (Y x u) (f x u) j ε).Nonempty := by
  refine ⟨fun h u hu ↦ nonempty_epsilonConstraintSet_of_maroConstraintObj_ne_top h hu, fun hne ↦ ?_⟩
  obtain ⟨M, hM⟩ := hbdd
  refine ne_top_of_le_ne_top (EReal.coe_ne_top M) (maroConstraintObj_le_iff.mpr fun u hu ↦ ?_)
  obtain ⟨y, hy⟩ := hne u hu
  exact (maroConstraintInnerVal_le_of_mem hy).trans (EReal.coe_le_coe_iff.mpr (hM u hu y hy.1))

/-- Exact real upper-bound characterization of `maroConstraintObj` under scenario-wise compact
`Y x u` and continuous coordinate objectives. -/
theorem maroConstraintObj_le_coe_iff [TopologicalSpace W] {U : Set Ω} {Y : X → Ω → Set W}
    {f : X → Ω → W → ι → ℝ} {ε : ι → ℝ} {j : ι} {x : X}
    (hY : ∀ u ∈ U, IsCompact (Y x u))
    (hf : ∀ u ∈ U, ∀ i, ContinuousOn (fun y ↦ f x u y i) (Y x u)) {c : ℝ} :
    maroConstraintObj U Y f ε j x ≤ (c : EReal) ↔
      ∀ u ∈ U, ∃ y ∈ Y x u, (∀ i, i ≠ j → f x u y i ≤ ε i) ∧ f x u y j ≤ c := by
  rw [maroConstraintObj_le_iff]
  exact forall₂_congr fun u hu ↦ maroConstraintInnerVal_le_coe_iff (hY u hu) (hf u hu)

/-- Index-independent characterization `maroConstraintObj U Y f ε j x ≤ (ε j : EReal) ↔
∀ u ∈ U, ∃ y ∈ Y x u, f x u y ≤ ε`. -/
theorem maroConstraintObj_le_self_iff [TopologicalSpace W] {U : Set Ω} {Y : X → Ω → Set W}
    {f : X → Ω → W → ι → ℝ} {ε : ι → ℝ} {j : ι} {x : X}
    (hY : ∀ u ∈ U, IsCompact (Y x u))
    (hf : ∀ u ∈ U, ∀ i, ContinuousOn (fun y ↦ f x u y i) (Y x u)) :
    maroConstraintObj U Y f ε j x ≤ (ε j : EReal) ↔
      ∀ u ∈ U, ∃ y ∈ Y x u, f x u y ≤ ε := by
  rw [maroConstraintObj_le_coe_iff hY hf]
  refine forall₂_congr fun u _ ↦ exists_congr fun y ↦ and_congr_right fun _ ↦ ?_
  exact ⟨fun ⟨h_ne, hj⟩ i ↦ (em (i = j)).elim (fun hij ↦ hij ▸ hj) (fun hij ↦ h_ne i hij),
    fun h ↦ ⟨fun i _ ↦ h i, h j⟩⟩

end ConstraintObjective

/-! ### Constraint MARO-efficiency -/

section ConstraintDefs

variable {X Ω W ι : Type*}

/-- `x` is strictly constraint MARO-efficient for `(ε, j)` on `(S, U, Y, f)` if `x ∈ S` and no
distinct `x' ∈ S` satisfies `maroConstraintObj U Y f ε j x' ≤ maroConstraintObj U Y f ε j x`. -/
def IsStrictlyConstraintMaroEfficient (ε : ι → ℝ) (j : ι) (S : Set X) (U : Set Ω)
    (Y : X → Ω → Set W) (f : X → Ω → W → ι → ℝ) (x : X) : Prop :=
  x ∈ S ∧ ∀ x' ∈ S, x' ≠ x → ¬ maroConstraintObj U Y f ε j x' ≤ maroConstraintObj U Y f ε j x

theorem isStrictlyConstraintMaroEfficient_def (ε : ι → ℝ) (j : ι) (S : Set X) (U : Set Ω)
    (Y : X → Ω → Set W) (f : X → Ω → W → ι → ℝ) (x : X) :
    IsStrictlyConstraintMaroEfficient ε j S U Y f x =
      (x ∈ S ∧ ∀ x' ∈ S, x' ≠ x →
        ¬ maroConstraintObj U Y f ε j x' ≤ maroConstraintObj U Y f ε j x) := rfl

@[simp, grind =]
theorem isStrictlyConstraintMaroEfficient_iff {ε : ι → ℝ} {j : ι} {S : Set X} {U : Set Ω}
    {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ} {x : X} :
    IsStrictlyConstraintMaroEfficient ε j S U Y f x ↔
      x ∈ S ∧ ∀ x' ∈ S, x' ≠ x →
        ¬ maroConstraintObj U Y f ε j x' ≤ maroConstraintObj U Y f ε j x := Iff.rfl

theorem IsStrictlyConstraintMaroEfficient.mem {ε : ι → ℝ} {j : ι} {S : Set X} {U : Set Ω}
    {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ} {x : X}
    (h : IsStrictlyConstraintMaroEfficient ε j S U Y f x) : x ∈ S := h.1

theorem IsStrictlyConstraintMaroEfficient.not_le {ε : ι → ℝ} {j : ι} {S : Set X} {U : Set Ω}
    {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ} {x x' : X}
    (h : IsStrictlyConstraintMaroEfficient ε j S U Y f x) (hx' : x' ∈ S) (hne : x' ≠ x) :
    ¬ maroConstraintObj U Y f ε j x' ≤ maroConstraintObj U Y f ε j x := h.2 x' hx' hne

theorem IsStrictlyConstraintMaroEfficient.lt {ε : ι → ℝ} {j : ι} {S : Set X} {U : Set Ω}
    {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ} {x x' : X}
    (h : IsStrictlyConstraintMaroEfficient ε j S U Y f x) (hx' : x' ∈ S) (hne : x' ≠ x) :
    maroConstraintObj U Y f ε j x < maroConstraintObj U Y f ε j x' :=
  lt_of_not_ge (h.not_le hx' hne)

/-- Strict-inequality characterization of `IsStrictlyConstraintMaroEfficient` via `<` in `EReal`. -/
theorem isStrictlyConstraintMaroEfficient_iff_lt {ε : ι → ℝ} {j : ι} {S : Set X} {U : Set Ω}
    {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ} {x : X} :
    IsStrictlyConstraintMaroEfficient ε j S U Y f x ↔
      x ∈ S ∧ ∀ x' ∈ S, x' ≠ x →
        maroConstraintObj U Y f ε j x < maroConstraintObj U Y f ε j x' := by
  simp only [isStrictlyConstraintMaroEfficient_iff, not_le]

theorem isStrictlyConstraintMaroEfficient_singleton (ε : ι → ℝ) (j : ι) (U : Set Ω)
    (Y : X → Ω → Set W) (f : X → Ω → W → ι → ℝ) (x : X) :
    IsStrictlyConstraintMaroEfficient ε j {x} U Y f x :=
  ⟨rfl, fun _ hx' hne ↦ (hne hx').elim⟩

theorem IsStrictlyConstraintMaroEfficient.congr_threshold {ε ε' : ι → ℝ} {j : ι} {S : Set X}
    {U : Set Ω} {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ} {x : X}
    (h : IsStrictlyConstraintMaroEfficient ε j S U Y f x) (hε : ∀ i, i ≠ j → ε i = ε' i) :
    IsStrictlyConstraintMaroEfficient ε' j S U Y f x := by
  refine ⟨h.mem, fun x' hx' hne ↦ ?_⟩
  rw [← maroConstraintObj_congr_threshold U Y f hε x',
    ← maroConstraintObj_congr_threshold U Y f hε x]
  exact h.not_le hx' hne

/-- Whenever `S` contains `x' ≠ x`, strict constraint MARO-efficiency forces `U.Nonempty`. -/
theorem IsStrictlyConstraintMaroEfficient.nonempty_uncertainty {ε : ι → ℝ} {j : ι} {S : Set X}
    {U : Set Ω} {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ} {x x' : X}
    (h : IsStrictlyConstraintMaroEfficient ε j S U Y f x) (hx' : x' ∈ S) (hne : x' ≠ x) :
    U.Nonempty := by
  rw [Set.nonempty_iff_ne_empty]; rintro rfl; exact h.not_le hx' hne (by simp)

/-- Whenever `S` contains `x' ≠ x`, strict constraint MARO-efficiency forces
`maroConstraintObj U Y f ε j x ≠ ⊤`. -/
theorem IsStrictlyConstraintMaroEfficient.maroConstraintObj_ne_top {ε : ι → ℝ} {j : ι}
    {S : Set X} {U : Set Ω} {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ} {x x' : X}
    (h : IsStrictlyConstraintMaroEfficient ε j S U Y f x) (hx' : x' ∈ S) (hne : x' ≠ x) :
    maroConstraintObj U Y f ε j x ≠ ⊤ :=
  (lt_of_lt_of_le (h.lt hx' hne) le_top).ne

/-- Whenever `S` contains `x' ≠ x` and `Y x u` is compact with continuous `f x u · j`, strict
constraint MARO-efficiency forces `maroConstraintObj U Y f ε j x ≠ ⊥`. -/
theorem IsStrictlyConstraintMaroEfficient.maroConstraintObj_ne_bot [TopologicalSpace W]
    {ε : ι → ℝ} {j : ι} {S : Set X} {U : Set Ω} {Y : X → Ω → Set W}
    {f : X → Ω → W → ι → ℝ} {x x' : X}
    (h : IsStrictlyConstraintMaroEfficient ε j S U Y f x) (hx' : x' ∈ S) (hne : x' ≠ x)
    (hY : ∀ u ∈ U, IsCompact (Y x u))
    (hf : ∀ u ∈ U, ContinuousOn (fun y ↦ f x u y j) (Y x u)) :
    maroConstraintObj U Y f ε j x ≠ ⊥ := by
  obtain ⟨u₀, hu₀⟩ := h.nonempty_uncertainty hx' hne
  exact maroConstraintObj_ne_bot_of_isCompact hu₀ (hY u₀ hu₀) (hf u₀ hu₀)

/-- `x` is (non-strictly) constraint MARO-efficient for `(ε, j)` on `(S, U, Y, f)` if `x ∈ S`
and no `x' ∈ S` satisfies `maroConstraintObj U Y f ε j x' < maroConstraintObj U Y f ε j x`. -/
def IsConstraintMaroEfficient (ε : ι → ℝ) (j : ι) (S : Set X) (U : Set Ω)
    (Y : X → Ω → Set W) (f : X → Ω → W → ι → ℝ) (x : X) : Prop :=
  x ∈ S ∧ ∀ x' ∈ S, ¬ maroConstraintObj U Y f ε j x' < maroConstraintObj U Y f ε j x

theorem isConstraintMaroEfficient_def (ε : ι → ℝ) (j : ι) (S : Set X) (U : Set Ω)
    (Y : X → Ω → Set W) (f : X → Ω → W → ι → ℝ) (x : X) :
    IsConstraintMaroEfficient ε j S U Y f x =
      (x ∈ S ∧ ∀ x' ∈ S, ¬ maroConstraintObj U Y f ε j x' < maroConstraintObj U Y f ε j x) := rfl

@[simp, grind =]
theorem isConstraintMaroEfficient_iff {ε : ι → ℝ} {j : ι} {S : Set X} {U : Set Ω}
    {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ} {x : X} :
    IsConstraintMaroEfficient ε j S U Y f x ↔
      x ∈ S ∧ ∀ x' ∈ S, ¬ maroConstraintObj U Y f ε j x' < maroConstraintObj U Y f ε j x :=
  Iff.rfl

theorem IsConstraintMaroEfficient.mem {ε : ι → ℝ} {j : ι} {S : Set X} {U : Set Ω}
    {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ} {x : X}
    (h : IsConstraintMaroEfficient ε j S U Y f x) : x ∈ S := h.1

theorem IsConstraintMaroEfficient.not_lt {ε : ι → ℝ} {j : ι} {S : Set X} {U : Set Ω}
    {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ} {x x' : X}
    (h : IsConstraintMaroEfficient ε j S U Y f x) (hx' : x' ∈ S) :
    ¬ maroConstraintObj U Y f ε j x' < maroConstraintObj U Y f ε j x := h.2 x' hx'

theorem IsConstraintMaroEfficient.le {ε : ι → ℝ} {j : ι} {S : Set X} {U : Set Ω}
    {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ} {x x' : X}
    (h : IsConstraintMaroEfficient ε j S U Y f x) (hx' : x' ∈ S) :
    maroConstraintObj U Y f ε j x ≤ maroConstraintObj U Y f ε j x' :=
  le_of_not_gt (h.not_lt hx')

theorem isConstraintMaroEfficient_iff_ne {ε : ι → ℝ} {j : ι} {S : Set X} {U : Set Ω}
    {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ} {x : X} :
    IsConstraintMaroEfficient ε j S U Y f x ↔
      x ∈ S ∧ ∀ x' ∈ S, x' ≠ x →
        ¬ maroConstraintObj U Y f ε j x' < maroConstraintObj U Y f ε j x := by
  refine and_congr_right fun _ ↦ ⟨fun h x' hx' _ ↦ h x' hx', fun h x' hx' hlt ↦ ?_⟩
  exact (em (x' = x)).elim (fun heq ↦ lt_irrefl _ (heq ▸ hlt)) (fun hne ↦ h x' hx' hne hlt)

theorem isConstraintMaroEfficient_iff_le {ε : ι → ℝ} {j : ι} {S : Set X} {U : Set Ω}
    {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ} {x : X} :
    IsConstraintMaroEfficient ε j S U Y f x ↔
      x ∈ S ∧ ∀ x' ∈ S, maroConstraintObj U Y f ε j x ≤ maroConstraintObj U Y f ε j x' := by
  simp only [isConstraintMaroEfficient_iff, not_lt]

theorem isConstraintMaroEfficient_iff_isMinOn {ε : ι → ℝ} {j : ι} {S : Set X} {U : Set Ω}
    {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ} {x : X} :
    IsConstraintMaroEfficient ε j S U Y f x ↔
      x ∈ S ∧ IsMinOn (maroConstraintObj U Y f ε j) S x := by
  rw [isConstraintMaroEfficient_iff_le, isMinOn_iff]

/-- Infimum-attainment characterization of `IsConstraintMaroEfficient`. -/
theorem isConstraintMaroEfficient_iff_eq_iInf {ε : ι → ℝ} {j : ι} {S : Set X} {U : Set Ω}
    {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ} {x : X} :
    IsConstraintMaroEfficient ε j S U Y f x ↔
      x ∈ S ∧ maroConstraintObj U Y f ε j x = ⨅ x' ∈ S, maroConstraintObj U Y f ε j x' := by
  rw [isConstraintMaroEfficient_iff_le]
  refine and_congr_right fun hx ↦ ⟨fun h ↦ le_antisymm (le_iInf₂ h) (biInf_le _ hx), ?_⟩
  exact fun heq x' hx' ↦ heq ▸ biInf_le (maroConstraintObj U Y f ε j) hx'

theorem isConstraintMaroEfficient_singleton (ε : ι → ℝ) (j : ι) (U : Set Ω)
    (Y : X → Ω → Set W) (f : X → Ω → W → ι → ℝ) (x : X) :
    IsConstraintMaroEfficient ε j {x} U Y f x :=
  ⟨rfl, by rintro x' rfl; exact lt_irrefl _⟩

theorem IsConstraintMaroEfficient.congr_threshold {ε ε' : ι → ℝ} {j : ι} {S : Set X} {U : Set Ω}
    {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ} {x : X}
    (h : IsConstraintMaroEfficient ε j S U Y f x) (hε : ∀ i, i ≠ j → ε i = ε' i) :
    IsConstraintMaroEfficient ε' j S U Y f x := by
  refine ⟨h.mem, fun x' hx' ↦ ?_⟩
  rw [← maroConstraintObj_congr_threshold U Y f hε x',
    ← maroConstraintObj_congr_threshold U Y f hε x]
  exact h.not_lt hx'

/-- Strict constraint MARO-efficiency implies (non-strict) constraint MARO-efficiency. -/
theorem IsStrictlyConstraintMaroEfficient.isConstraintMaroEfficient {ε : ι → ℝ} {j : ι}
    {S : Set X} {U : Set Ω} {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ} {x : X}
    (h : IsStrictlyConstraintMaroEfficient ε j S U Y f x) :
    IsConstraintMaroEfficient ε j S U Y f x :=
  isConstraintMaroEfficient_iff_ne.mpr ⟨h.mem, fun _ hx' hne hlt ↦ h.not_le hx' hne hlt.le⟩

/-- `x` is strictly constraint MARO-efficient iff `x` is constraint MARO-efficient and has trivial
optimal fiber on `S`. -/
theorem isStrictlyConstraintMaroEfficient_iff_isConstraintMaroEfficient_and_eq {ε : ι → ℝ}
    {j : ι} {S : Set X} {U : Set Ω} {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ} {x : X} :
    IsStrictlyConstraintMaroEfficient ε j S U Y f x ↔
      IsConstraintMaroEfficient ε j S U Y f x ∧
        ∀ x' ∈ S, maroConstraintObj U Y f ε j x' = maroConstraintObj U Y f ε j x → x' = x := by
  refine ⟨fun h ↦ ⟨h.isConstraintMaroEfficient, fun x' hx' heq ↦ ?_⟩, fun ⟨hc, huniq⟩ ↦
    ⟨hc.mem, fun x' hx' hne hle ↦ hne (huniq x' hx' (le_antisymm hle (hc.le hx')))⟩⟩
  by_contra hne; exact h.not_le hx' hne heq.le

/-- Weak constraint MARO-efficiency (`line 860`): on `EReal`, coincides with
`IsConstraintMaroEfficient`. -/
def IsWeaklyConstraintMaroEfficient (ε : ι → ℝ) (j : ι) (S : Set X) (U : Set Ω)
    (Y : X → Ω → Set W) (f : X → Ω → W → ι → ℝ) (x : X) : Prop :=
  IsConstraintMaroEfficient ε j S U Y f x

theorem isWeaklyConstraintMaroEfficient_def (ε : ι → ℝ) (j : ι) (S : Set X) (U : Set Ω)
    (Y : X → Ω → Set W) (f : X → Ω → W → ι → ℝ) (x : X) :
    IsWeaklyConstraintMaroEfficient ε j S U Y f x =
      IsConstraintMaroEfficient ε j S U Y f x := rfl

@[simp, grind =]
theorem isWeaklyConstraintMaroEfficient_iff {ε : ι → ℝ} {j : ι} {S : Set X} {U : Set Ω}
    {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ} {x : X} :
    IsWeaklyConstraintMaroEfficient ε j S U Y f x ↔
      IsConstraintMaroEfficient ε j S U Y f x := Iff.rfl

/-- Strict constraint MARO-efficiency implies weak constraint MARO-efficiency. -/
theorem IsStrictlyConstraintMaroEfficient.isWeaklyConstraintMaroEfficient {ε : ι → ℝ} {j : ι}
    {S : Set X} {U : Set Ω} {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ} {x : X}
    (h : IsStrictlyConstraintMaroEfficient ε j S U Y f x) :
    IsWeaklyConstraintMaroEfficient ε j S U Y f x :=
  h.isConstraintMaroEfficient

theorem isWeaklyConstraintMaroEfficient_singleton (ε : ι → ℝ) (j : ι) (U : Set Ω)
    (Y : X → Ω → Set W) (f : X → Ω → W → ι → ℝ) (x : X) :
    IsWeaklyConstraintMaroEfficient ε j {x} U Y f x :=
  isConstraintMaroEfficient_singleton ε j U Y f x

end ConstraintDefs

/-! ### Index-switching invariance for strict constraint MARO-efficiency -/

section IndexSwitching

variable {X Ω W ι : Type*} [TopologicalSpace W] [DecidableEq ι]

/-- Updating `ε` at `j` by `g` with `maroConstraintObj U Y f ε j x ≤ (g : EReal)` bounds
`maroConstraintObj U Y f (Function.update ε j g) i x ≤ ((Function.update ε j g) i : EReal)` for
every `i : ι`. -/
theorem maroConstraintObj_update_le_of_eq_coe {U : Set Ω} {Y : X → Ω → Set W}
    {f : X → Ω → W → ι → ℝ} {ε : ι → ℝ} {j : ι} {x : X} {g : ℝ}
    (hg : maroConstraintObj U Y f ε j x ≤ (g : EReal))
    (hY : ∀ u ∈ U, IsCompact (Y x u))
    (hf : ∀ u ∈ U, ∀ k, ContinuousOn (fun y ↦ f x u y k) (Y x u)) (i : ι) :
    maroConstraintObj U Y f (Function.update ε j g) i x ≤
      ((Function.update ε j g) i : EReal) := by
  rw [maroConstraintObj_le_self_iff hY hf]
  have hself : maroConstraintObj U Y f (Function.update ε j g) j x ≤
      ((Function.update ε j g) j : EReal) := by
    simpa only [maroConstraintObj_update_self, Function.update_self] using hg
  exact (maroConstraintObj_le_self_iff hY hf).mp hself

/-- Explicit-guarantee index switching: strict constraint MARO-efficiency at `(ε, j)` with
`maroConstraintObj U Y f ε j x = (g : EReal)` transfers to `(Function.update ε j g, i)` for every
`i : ι`. -/
theorem IsStrictlyConstraintMaroEfficient.of_update_guarantee {ε : ι → ℝ} {j : ι} {S : Set X}
    {U : Set Ω} {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ} {x : X} {g : ℝ}
    (h : IsStrictlyConstraintMaroEfficient ε j S U Y f x)
    (hg : maroConstraintObj U Y f ε j x = (g : EReal))
    (hY : ∀ x' ∈ S, ∀ u ∈ U, IsCompact (Y x' u))
    (hf : ∀ x' ∈ S, ∀ u ∈ U, ∀ k, ContinuousOn (fun y ↦ f x' u y k) (Y x' u)) (i : ι) :
    IsStrictlyConstraintMaroEfficient (Function.update ε j g) i S U Y f x := by
  by_cases hij : i = j
  · subst hij; exact h.congr_threshold fun k hk ↦ (Function.update_of_ne hk g ε).symm
  · refine ⟨h.mem, fun x' hx' hne hle ↦ h.not_le hx' hne ?_⟩
    have hx_bound := maroConstraintObj_update_le_of_eq_coe hg.le (hY x h.mem) (hf x h.mem) i
    have hx'_all := (maroConstraintObj_le_self_iff (hY x' hx') (hf x' hx')).mp (hle.trans hx_bound)
    have hx'_j := (maroConstraintObj_le_self_iff (j := j) (hY x' hx') (hf x' hx')).mpr hx'_all
    simpa only [maroConstraintObj_update_self, Function.update_self, ← hg] using hx'_j

/-- Objective-index switching: strict constraint MARO-efficiency at `(ε, j)` implies strict
constraint MARO-efficiency at `(Function.update ε j (maroConstraintObj U Y f ε j x).toReal, i)`
for every `i : ι`. -/
theorem IsStrictlyConstraintMaroEfficient.switch_index {ε : ι → ℝ} {j : ι} {S : Set X}
    {U : Set Ω} {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ} {x : X}
    (h : IsStrictlyConstraintMaroEfficient ε j S U Y f x)
    (hY : ∀ x' ∈ S, ∀ u ∈ U, IsCompact (Y x' u))
    (hf : ∀ x' ∈ S, ∀ u ∈ U, ∀ k, ContinuousOn (fun y ↦ f x' u y k) (Y x' u)) (i : ι) :
    IsStrictlyConstraintMaroEfficient
      (Function.update ε j (maroConstraintObj U Y f ε j x).toReal) i S U Y f x := by
  by_cases hex : ∃ x' ∈ S, x' ≠ x
  · obtain ⟨x', hx', hne⟩ := hex
    have htop := h.maroConstraintObj_ne_top hx' hne
    have hbot := h.maroConstraintObj_ne_bot hx' hne (hY x h.mem) fun u hu ↦ hf x h.mem u hu j
    exact h.of_update_guarantee (EReal.coe_toReal htop hbot).symm hY hf i
  · exact ⟨h.mem, fun x' hx' hne ↦ (hex ⟨x', hx', hne⟩).elim⟩

end IndexSwitching

/-! ### Scenario-wise guarantee bounds -/

section ScenarioBounds

variable {X Ω W ι : Type*} [TopologicalSpace W]

/-- Guarded scenario-wise bound: if `maroConstraintObj U Y f ε j x ≠ ⊤` and `Y x u` is compact
with continuous coordinates, every `u ∈ U` admits `y ∈ Y x u` meeting all off-`j` bounds `ε i` and
`(f x u y j : EReal) ≤ maroConstraintObj U Y f ε j x`. -/
theorem exists_mem_le_of_maroConstraintObj_ne_top {U : Set Ω} {Y : X → Ω → Set W}
    {f : X → Ω → W → ι → ℝ} {ε : ι → ℝ} {j : ι} {x : X}
    (hne_top : maroConstraintObj U Y f ε j x ≠ ⊤) (hY : ∀ u ∈ U, IsCompact (Y x u))
    (hf : ∀ u ∈ U, ∀ i, ContinuousOn (fun y ↦ f x u y i) (Y x u)) {u : Ω} (hu : u ∈ U) :
    ∃ y ∈ Y x u, (∀ i, i ≠ j → f x u y i ≤ ε i) ∧
      (f x u y j : EReal) ≤ maroConstraintObj U Y f ε j x := by
  have hne : (epsilonConstraintSet (Y x u) (f x u) j ε).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    exact hne_top (top_unique ((maroConstraintInnerVal_of_eq_empty hempty).symm.le.trans
      (le_maroConstraintObj_of_mem hu)))
  obtain ⟨y, hy, _, _, heq⟩ := exists_isMinOn_maroConstraintInnerVal (hY u hu) (hf u hu) hne
  exact ⟨y, hy.1, hy.2, heq ▸ le_maroConstraintObj_of_mem hu⟩

/-- Real-valued form of `exists_mem_le_of_maroConstraintObj_ne_top` at any scenario `u ∈ U`. -/
theorem exists_mem_le_toReal_of_maroConstraintObj_ne_top {U : Set Ω} {Y : X → Ω → Set W}
    {f : X → Ω → W → ι → ℝ} {ε : ι → ℝ} {j : ι} {x : X}
    (hne_top : maroConstraintObj U Y f ε j x ≠ ⊤) (hY : ∀ u ∈ U, IsCompact (Y x u))
    (hf : ∀ u ∈ U, ∀ i, ContinuousOn (fun y ↦ f x u y i) (Y x u)) {u : Ω} (hu : u ∈ U) :
    ∃ y ∈ Y x u, (∀ i, i ≠ j → f x u y i ≤ ε i) ∧
      f x u y j ≤ (maroConstraintObj U Y f ε j x).toReal := by
  have hne_bot := maroConstraintObj_ne_bot_of_isCompact (ε := ε) hu (hY u hu) (hf u hu j)
  obtain ⟨y, hyY, hyε, hle⟩ := exists_mem_le_of_maroConstraintObj_ne_top hne_top hY hf hu
  rw [← EReal.coe_toReal hne_top hne_bot, EReal.coe_le_coe_iff] at hle
  exact ⟨y, hyY, hyε, hle⟩

/-- Scenario-wise guarantee bound for a constraint MARO-efficient `x` when some `x' ∈ S` has
`maroConstraintObj U Y f ε j x' ≠ ⊤`. -/
theorem IsConstraintMaroEfficient.exists_mem_le {ε : ι → ℝ} {j : ι} {S : Set X} {U : Set Ω}
    {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ} {x : X}
    (h : IsConstraintMaroEfficient ε j S U Y f x)
    (hfeas : ∃ x' ∈ S, maroConstraintObj U Y f ε j x' ≠ ⊤)
    (hY : ∀ u ∈ U, IsCompact (Y x u))
    (hf : ∀ u ∈ U, ∀ i, ContinuousOn (fun y ↦ f x u y i) (Y x u)) {u : Ω} (hu : u ∈ U) :
    ∃ y ∈ Y x u, (∀ i, i ≠ j → f x u y i ≤ ε i) ∧
      (f x u y j : EReal) ≤ maroConstraintObj U Y f ε j x := by
  obtain ⟨x', hx', htop'⟩ := hfeas
  exact exists_mem_le_of_maroConstraintObj_ne_top (ne_top_of_le_ne_top htop' (h.le hx')) hY hf hu

/-- Real-valued scenario-wise guarantee bound for a constraint MARO-efficient `x`. -/
theorem IsConstraintMaroEfficient.exists_mem_le_toReal {ε : ι → ℝ} {j : ι} {S : Set X}
    {U : Set Ω} {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ} {x : X}
    (h : IsConstraintMaroEfficient ε j S U Y f x)
    (hfeas : ∃ x' ∈ S, maroConstraintObj U Y f ε j x' ≠ ⊤)
    (hY : ∀ u ∈ U, IsCompact (Y x u))
    (hf : ∀ u ∈ U, ∀ i, ContinuousOn (fun y ↦ f x u y i) (Y x u)) {u : Ω} (hu : u ∈ U) :
    ∃ y ∈ Y x u, (∀ i, i ≠ j → f x u y i ≤ ε i) ∧
      f x u y j ≤ (maroConstraintObj U Y f ε j x).toReal := by
  obtain ⟨x', hx', htop'⟩ := hfeas
  exact exists_mem_le_toReal_of_maroConstraintObj_ne_top
    (ne_top_of_le_ne_top htop' (h.le hx')) hY hf hu

/-- Automatic scenario-wise guarantee bound for a strictly constraint MARO-efficient `x` when `S`
contains a distinct decision `x' ≠ x`. -/
theorem IsStrictlyConstraintMaroEfficient.exists_mem_le {ε : ι → ℝ} {j : ι} {S : Set X}
    {U : Set Ω} {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ} {x x' : X}
    (h : IsStrictlyConstraintMaroEfficient ε j S U Y f x) (hx' : x' ∈ S) (hne : x' ≠ x)
    (hY : ∀ u ∈ U, IsCompact (Y x u))
    (hf : ∀ u ∈ U, ∀ i, ContinuousOn (fun y ↦ f x u y i) (Y x u)) {u : Ω} (hu : u ∈ U) :
    ∃ y ∈ Y x u, (∀ i, i ≠ j → f x u y i ≤ ε i) ∧
      (f x u y j : EReal) ≤ maroConstraintObj U Y f ε j x :=
  exists_mem_le_of_maroConstraintObj_ne_top (h.maroConstraintObj_ne_top hx' hne) hY hf hu

/-- Real-valued automatic scenario-wise guarantee bound for a strictly constraint MARO-efficient
`x` when `S` contains `x' ≠ x`. -/
theorem IsStrictlyConstraintMaroEfficient.exists_mem_le_toReal {ε : ι → ℝ} {j : ι} {S : Set X}
    {U : Set Ω} {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ} {x x' : X}
    (h : IsStrictlyConstraintMaroEfficient ε j S U Y f x) (hx' : x' ∈ S) (hne : x' ≠ x)
    (hY : ∀ u ∈ U, IsCompact (Y x u))
    (hf : ∀ u ∈ U, ∀ i, ContinuousOn (fun y ↦ f x u y i) (Y x u)) {u : Ω} (hu : u ∈ U) :
    ∃ y ∈ Y x u, (∀ i, i ≠ j → f x u y i ≤ ε i) ∧
      f x u y j ≤ (maroConstraintObj U Y f ε j x).toReal :=
  exists_mem_le_toReal_of_maroConstraintObj_ne_top (h.maroConstraintObj_ne_top hx' hne) hY hf hu

end ScenarioBounds

/-! ### Constraint MARO-efficiency objective-space image and weak nondominance -/

section ObjectiveSpaceImage

section MinVal

variable {X Ω W ι : Type*}

/-- Optimal three-stage $\varepsilon$-constraint value `⨅ x ∈ S, maroConstraintObj U Y f ε j x`. -/
noncomputable def maroConstraintMinVal (S : Set X) (U : Set Ω) (Y : X → Ω → Set W)
    (f : X → Ω → W → ι → ℝ) (ε : ι → ℝ) (j : ι) : EReal :=
  ⨅ x ∈ S, maroConstraintObj U Y f ε j x

theorem maroConstraintMinVal_def (S : Set X) (U : Set Ω) (Y : X → Ω → Set W)
    (f : X → Ω → W → ι → ℝ) (ε : ι → ℝ) (j : ι) :
    maroConstraintMinVal S U Y f ε j = ⨅ x ∈ S, maroConstraintObj U Y f ε j x := rfl

@[grind =]
theorem maroConstraintMinVal_apply (S : Set X) (U : Set Ω) (Y : X → Ω → Set W)
    (f : X → Ω → W → ι → ℝ) (ε : ι → ℝ) (j : ι) :
    maroConstraintMinVal S U Y f ε j = ⨅ x ∈ S, maroConstraintObj U Y f ε j x := rfl

@[simp, grind =]
theorem maroConstraintMinVal_empty (U : Set Ω) (Y : X → Ω → Set W) (f : X → Ω → W → ι → ℝ)
    (ε : ι → ℝ) (j : ι) : maroConstraintMinVal (∅ : Set X) U Y f ε j = ⊤ := by
  simp only [maroConstraintMinVal_def, Set.mem_empty_iff_false, iInf_false, iInf_top]

@[simp, grind =]
theorem maroConstraintMinVal_singleton (x₀ : X) (U : Set Ω) (Y : X → Ω → Set W)
    (f : X → Ω → W → ι → ℝ) (ε : ι → ℝ) (j : ι) :
    maroConstraintMinVal {x₀} U Y f ε j = maroConstraintObj U Y f ε j x₀ := by
  simp only [maroConstraintMinVal_def, iInf_singleton]

theorem maroConstraintMinVal_le_of_mem {S : Set X} {U : Set Ω} {Y : X → Ω → Set W}
    {f : X → Ω → W → ι → ℝ} {ε : ι → ℝ} {j : ι} {x : X} (hx : x ∈ S) :
    maroConstraintMinVal S U Y f ε j ≤ maroConstraintObj U Y f ε j x :=
  biInf_le (maroConstraintObj U Y f ε j) hx

theorem IsConstraintMaroEfficient.maroConstraintObj_eq_minVal {ε : ι → ℝ} {j : ι} {S : Set X}
    {U : Set Ω} {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ} {x : X}
    (h : IsConstraintMaroEfficient ε j S U Y f x) :
    maroConstraintObj U Y f ε j x = maroConstraintMinVal S U Y f ε j :=
  (isConstraintMaroEfficient_iff_eq_iInf.mp h).2

theorem maroConstraintMinVal_congr_threshold (S : Set X) (U : Set Ω) (Y : X → Ω → Set W)
    (f : X → Ω → W → ι → ℝ) {ε ε' : ι → ℝ} {j : ι} (hε : ∀ i, i ≠ j → ε i = ε' i) :
    maroConstraintMinVal S U Y f ε j = maroConstraintMinVal S U Y f ε' j :=
  iInf_congr fun x ↦ iInf_congr fun _ ↦ maroConstraintObj_congr_threshold U Y f hε x

theorem maroConstraintMinVal_anti_of_forall_ne (S : Set X) (U : Set Ω) (Y : X → Ω → Set W)
    (f : X → Ω → W → ι → ℝ) {ε ε' : ι → ℝ} {j : ι} (hε : ∀ i, i ≠ j → ε i ≤ ε' i) :
    maroConstraintMinVal S U Y f ε' j ≤ maroConstraintMinVal S U Y f ε j :=
  iInf₂_mono fun x _ ↦ maroConstraintObj_anti_of_forall_ne U Y f hε x

theorem maroConstraintMinVal_anti (S : Set X) (U : Set Ω) (Y : X → Ω → Set W)
    (f : X → Ω → W → ι → ℝ) {ε ε' : ι → ℝ} (hε : ε ≤ ε') (j : ι) :
    maroConstraintMinVal S U Y f ε' j ≤ maroConstraintMinVal S U Y f ε j :=
  maroConstraintMinVal_anti_of_forall_ne S U Y f (fun i _ ↦ hε i)

end MinVal

section Decidable

variable {X Ω W ι : Type*} [DecidableEq ι]

/-- Extended-real constraint objective-space image point `im_j^f(ε) : ι → EReal`. -/
noncomputable def maroConstraintPointEReal (S : Set X) (U : Set Ω) (Y : X → Ω → Set W)
    (f : X → Ω → W → ι → ℝ) (j : ι) (ε : ι → ℝ) : ι → EReal :=
  Function.update (fun i ↦ (ε i : EReal)) j (maroConstraintMinVal S U Y f ε j)

theorem maroConstraintPointEReal_def (S : Set X) (U : Set Ω) (Y : X → Ω → Set W)
    (f : X → Ω → W → ι → ℝ) (j : ι) (ε : ι → ℝ) : maroConstraintPointEReal S U Y f j ε =
      Function.update (fun i ↦ (ε i : EReal)) j (maroConstraintMinVal S U Y f ε j) := rfl

@[simp]
theorem maroConstraintPointEReal_apply_self (S : Set X) (U : Set Ω) (Y : X → Ω → Set W)
    (f : X → Ω → W → ι → ℝ) (j : ι) (ε : ι → ℝ) :
    maroConstraintPointEReal S U Y f j ε j = maroConstraintMinVal S U Y f ε j :=
  Function.update_self j _ _

theorem maroConstraintPointEReal_apply_of_ne (S : Set X) (U : Set Ω) (Y : X → Ω → Set W)
    (f : X → Ω → W → ι → ℝ) {j i : ι} (hij : i ≠ j) (ε : ι → ℝ) :
    maroConstraintPointEReal S U Y f j ε i = (ε i : EReal) :=
  Function.update_of_ne hij _ _

/-- Extended-real constraint MARO-efficiency objective-space image `im_j^f(E)`. -/
noncomputable def maroConstraintImageEReal (S : Set X) (U : Set Ω) (Y : X → Ω → Set W)
    (f : X → Ω → W → ι → ℝ) (j : ι) (E : Set (ι → ℝ)) : Set (ι → EReal) :=
  maroConstraintPointEReal S U Y f j '' E

theorem maroConstraintImageEReal_def (S : Set X) (U : Set Ω) (Y : X → Ω → Set W)
    (f : X → Ω → W → ι → ℝ) (j : ι) (E : Set (ι → ℝ)) :
    maroConstraintImageEReal S U Y f j E = maroConstraintPointEReal S U Y f j '' E := rfl

@[simp, grind =]
theorem mem_maroConstraintImageEReal_iff {S : Set X} {U : Set Ω} {Y : X → Ω → Set W}
    {f : X → Ω → W → ι → ℝ} {j : ι} {E : Set (ι → ℝ)} {z : ι → EReal} :
    z ∈ maroConstraintImageEReal S U Y f j E ↔
      ∃ ε ∈ E, maroConstraintPointEReal S U Y f j ε = z := Iff.rfl

theorem maroConstraintImageEReal_eq_biUnion_singleton (S : Set X) (U : Set Ω)
    (Y : X → Ω → Set W) (f : X → Ω → W → ι → ℝ) (j : ι) (E : Set (ι → ℝ)) :
    maroConstraintImageEReal S U Y f j E =
      ⋃ ε ∈ E, {maroConstraintPointEReal S U Y f j ε} := by
  ext z
  simp only [mem_maroConstraintImageEReal_iff, Set.mem_iUnion₂, Set.mem_singleton_iff,
    exists_prop, eq_comm]

theorem not_stronglyDominates_maroConstraintPointEReal (S : Set X) (U : Set Ω)
    (Y : X → Ω → Set W) (f : X → Ω → W → ι → ℝ) (j : ι) (ε₁ ε₂ : ι → ℝ) :
    ¬ StronglyDominates (maroConstraintPointEReal S U Y f j ε₂)
        (maroConstraintPointEReal S U Y f j ε₁) := by
  intro hdom
  have hle_off : ∀ i, i ≠ j → ε₂ i ≤ ε₁ i := fun i hij ↦ by
    have hlt := stronglyDominates_iff.mp hdom i
    rw [maroConstraintPointEReal_apply_of_ne S U Y f hij,
      maroConstraintPointEReal_apply_of_ne S U Y f hij, EReal.coe_lt_coe_iff] at hlt
    exact hlt.le
  have hle_j : maroConstraintPointEReal S U Y f j ε₁ j ≤
      maroConstraintPointEReal S U Y f j ε₂ j := by
    simp only [maroConstraintPointEReal_apply_self]
    exact maroConstraintMinVal_anti_of_forall_ne S U Y f hle_off
  exact not_lt_of_ge hle_j (stronglyDominates_iff.mp hdom j)

/-- Unconditional extended-real weak nondominance of `maroConstraintImageEReal`. -/
theorem isWeaklyEfficient_of_mem_maroConstraintImageEReal {S : Set X} {U : Set Ω}
    {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ} {j : ι} {E : Set (ι → ℝ)} {z : ι → EReal}
    (hz : z ∈ maroConstraintImageEReal S U Y f j E) :
    IsWeaklyEfficient (maroConstraintImageEReal S U Y f j E) id z := by
  obtain ⟨ε₁, hε₁, rfl⟩ := hz
  refine ⟨⟨ε₁, hε₁, rfl⟩, ?_⟩
  rintro _ ⟨ε₂, _, rfl⟩
  exact not_stronglyDominates_maroConstraintPointEReal S U Y f j ε₁ ε₂

/-- The weak Pareto set of `maroConstraintImageEReal S U Y f j E` equals the entire set. -/
theorem weakParetoSet_maroConstraintImageEReal (S : Set X) (U : Set Ω) (Y : X → Ω → Set W)
    (f : X → Ω → W → ι → ℝ) (j : ι) (E : Set (ι → ℝ)) :
    weakParetoSet (maroConstraintImageEReal S U Y f j E) id =
      maroConstraintImageEReal S U Y f j E :=
  Set.Subset.antisymm (weakParetoSet_subset _ _) fun _ hz ↦
    isWeaklyEfficient_of_mem_maroConstraintImageEReal hz

/-- Real-valued constraint objective-space image point `im_j^f(ε) : ι → ℝ`, replacing `ε j` with
`(maroConstraintMinVal S U Y f ε j).toReal` (faithful when `maroConstraintMinVal ≠ ⊥, ⊤`). -/
noncomputable def maroConstraintPoint (S : Set X) (U : Set Ω) (Y : X → Ω → Set W)
    (f : X → Ω → W → ι → ℝ) (j : ι) (ε : ι → ℝ) : ι → ℝ :=
  Function.update ε j (maroConstraintMinVal S U Y f ε j).toReal

theorem maroConstraintPoint_def (S : Set X) (U : Set Ω) (Y : X → Ω → Set W)
    (f : X → Ω → W → ι → ℝ) (j : ι) (ε : ι → ℝ) : maroConstraintPoint S U Y f j ε =
      Function.update ε j (maroConstraintMinVal S U Y f ε j).toReal := rfl

@[simp]
theorem maroConstraintPoint_apply_self (S : Set X) (U : Set Ω) (Y : X → Ω → Set W)
    (f : X → Ω → W → ι → ℝ) (j : ι) (ε : ι → ℝ) :
    maroConstraintPoint S U Y f j ε j = (maroConstraintMinVal S U Y f ε j).toReal :=
  Function.update_self j _ _

theorem maroConstraintPoint_apply_of_ne (S : Set X) (U : Set Ω) (Y : X → Ω → Set W)
    (f : X → Ω → W → ι → ℝ) {j i : ι} (hij : i ≠ j) (ε : ι → ℝ) :
    maroConstraintPoint S U Y f j ε i = ε i :=
  Function.update_of_ne hij _ _

theorem maroConstraintPoint_coe_eq {S : Set X} {U : Set Ω} {Y : X → Ω → Set W}
    {f : X → Ω → W → ι → ℝ} {j : ι} {ε : ι → ℝ}
    (hbot : maroConstraintMinVal S U Y f ε j ≠ ⊥)
    (htop : maroConstraintMinVal S U Y f ε j ≠ ⊤) :
    (fun i ↦ (maroConstraintPoint S U Y f j ε i : EReal)) =
      maroConstraintPointEReal S U Y f j ε := by
  ext i
  by_cases hij : i = j
  · subst hij
    simp only [maroConstraintPoint_apply_self, maroConstraintPointEReal_apply_self,
      EReal.coe_toReal htop hbot]
  · simp only [maroConstraintPoint_apply_of_ne S U Y f hij,
      maroConstraintPointEReal_apply_of_ne S U Y f hij]

/-- Real-valued constraint MARO-efficiency objective-space image `im_j^f(E) ⊆ ι → ℝ`. -/
noncomputable def maroConstraintImage (S : Set X) (U : Set Ω) (Y : X → Ω → Set W)
    (f : X → Ω → W → ι → ℝ) (j : ι) (E : Set (ι → ℝ)) : Set (ι → ℝ) :=
  maroConstraintPoint S U Y f j '' E

theorem maroConstraintImage_def (S : Set X) (U : Set Ω) (Y : X → Ω → Set W)
    (f : X → Ω → W → ι → ℝ) (j : ι) (E : Set (ι → ℝ)) :
    maroConstraintImage S U Y f j E = maroConstraintPoint S U Y f j '' E := rfl

@[simp, grind =]
theorem mem_maroConstraintImage_iff {S : Set X} {U : Set Ω} {Y : X → Ω → Set W}
    {f : X → Ω → W → ι → ℝ} {j : ι} {E : Set (ι → ℝ)} {z : ι → ℝ} :
    z ∈ maroConstraintImage S U Y f j E ↔ ∃ ε ∈ E, maroConstraintPoint S U Y f j ε = z := Iff.rfl

theorem maroConstraintImage_eq_biUnion_singleton (S : Set X) (U : Set Ω) (Y : X → Ω → Set W)
    (f : X → Ω → W → ι → ℝ) (j : ι) (E : Set (ι → ℝ)) :
    maroConstraintImage S U Y f j E = ⋃ ε ∈ E, {maroConstraintPoint S U Y f j ε} := by
  ext z
  simp only [mem_maroConstraintImage_iff, Set.mem_iUnion₂, Set.mem_singleton_iff,
    exists_prop, eq_comm]

theorem not_stronglyDominates_maroConstraintPoint {S : Set X} {U : Set Ω} {Y : X → Ω → Set W}
    {f : X → Ω → W → ι → ℝ} {j : ι} {ε₁ ε₂ : ι → ℝ}
    (hbot₁ : maroConstraintMinVal S U Y f ε₁ j ≠ ⊥)
    (htop₁ : maroConstraintMinVal S U Y f ε₁ j ≠ ⊤)
    (hbot₂ : maroConstraintMinVal S U Y f ε₂ j ≠ ⊥)
    (htop₂ : maroConstraintMinVal S U Y f ε₂ j ≠ ⊤) :
    ¬ StronglyDominates (maroConstraintPoint S U Y f j ε₂)
        (maroConstraintPoint S U Y f j ε₁) := by
  intro hdom
  refine not_stronglyDominates_maroConstraintPointEReal S U Y f j ε₁ ε₂ ?_
  rw [← maroConstraintPoint_coe_eq hbot₂ htop₂, ← maroConstraintPoint_coe_eq hbot₁ htop₁,
    stronglyDominates_iff]
  exact fun i ↦ EReal.coe_lt_coe_iff.mpr (stronglyDominates_iff.mp hdom i)

/-- Real-valued weak nondominance of `maroConstraintImage` when every `ε ∈ E` has finite
`maroConstraintMinVal`. -/
theorem isWeaklyEfficient_of_mem_maroConstraintImage {S : Set X} {U : Set Ω}
    {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ} {j : ι} {E : Set (ι → ℝ)}
    (hfin : ∀ ε ∈ E,
      maroConstraintMinVal S U Y f ε j ≠ ⊥ ∧ maroConstraintMinVal S U Y f ε j ≠ ⊤)
    {z : ι → ℝ} (hz : z ∈ maroConstraintImage S U Y f j E) :
    IsWeaklyEfficient (maroConstraintImage S U Y f j E) id z := by
  obtain ⟨ε₁, hε₁, rfl⟩ := hz
  refine ⟨⟨ε₁, hε₁, rfl⟩, ?_⟩
  rintro _ ⟨ε₂, hε₂, rfl⟩
  exact not_stronglyDominates_maroConstraintPoint
    (hfin ε₁ hε₁).1 (hfin ε₁ hε₁).2 (hfin ε₂ hε₂).1 (hfin ε₂ hε₂).2

/-- When all bounds in `E` have finite optimal constraint value, `weakParetoSet` of
`maroConstraintImage S U Y f j E` equals `maroConstraintImage S U Y f j E`. -/
theorem weakParetoSet_maroConstraintImage {S : Set X} {U : Set Ω} {Y : X → Ω → Set W}
    {f : X → Ω → W → ι → ℝ} {j : ι} {E : Set (ι → ℝ)}
    (hfin : ∀ ε ∈ E,
      maroConstraintMinVal S U Y f ε j ≠ ⊥ ∧ maroConstraintMinVal S U Y f ε j ≠ ⊤) :
    weakParetoSet (maroConstraintImage S U Y f j E) id = maroConstraintImage S U Y f j E :=
  Set.Subset.antisymm (weakParetoSet_subset _ _) fun _ hz ↦
    isWeaklyEfficient_of_mem_maroConstraintImage hfin hz

end Decidable

end ObjectiveSpaceImage

/-! ### Strict constraint MARO-efficiency implies strict `.lower` multi-scenario MARO-efficiency -/

section MultiScenarioConnection

/-- Strict constraint MARO-efficiency at `(ε, j)` implies strict multi-scenario MARO-efficiency for
`SetOrderSpec.lower` when `Y x u` is compact with continuous coordinate objectives on `u ∈ U`. -/
theorem IsStrictlyConstraintMaroEfficient.isStrictlyMultiScenarioMaroEfficient_lower
    {X Ω W ι : Type*} [TopologicalSpace W] [Fintype ι] {ε : ι → ℝ} {j : ι} {S : Set X}
    {U : Set Ω} {Y : X → Ω → Set W} {f : X → Ω → W → ι → ℝ} {x : X}
    (h : IsStrictlyConstraintMaroEfficient ε j S U Y f x)
    (hY : ∀ u ∈ U, IsCompact (Y x u))
    (hf : ∀ u ∈ U, ∀ i, ContinuousOn (fun y ↦ f x u y i) (Y x u)) :
    IsStrictlyMultiScenarioMaroEfficient .lower S U Y f x := by
  refine ⟨h.mem, fun x' hx' hne hmap ↦ h.not_le hx' hne ?_⟩
  rw [maroConstraintObj_apply, maroConstraintObj_apply]
  refine iSup₂_mono fun u hu ↦ ?_
  rw [maroConstraintInnerVal_apply, maroConstraintInnerVal_apply,
    ← iInf_epsilonConstraintSet_paretoSet_eq (hY u hu) (hf u hu) j ε]
  refine le_iInf₂ fun y hy ↦ ?_
  have hlow : SetLowerLe (maroInnerFront Y f x' u) (maroInnerFront Y f x u) :=
    (SetOrderSpec.le_lower _ _).mp (setMapLe_iff.mp hmap u hu)
  have hy_front : f x u y ∈ maroInnerFront Y f x u := by
    rw [maroInnerFront_apply, mem_paretoFront_iff]
    exact ⟨y, mem_paretoSet_iff.mp hy.1, rfl⟩
  obtain ⟨a, ha, hle⟩ := setLowerLe_iff.mp hlow (f x u y) hy_front
  rw [maroInnerFront_apply, mem_paretoFront_iff] at ha
  obtain ⟨y', hy'E, rfl⟩ := ha
  exact iInf₂_le_of_le y' ⟨hy'E.mem, fun i hi ↦ (hle i).trans (hy.2 i hi)⟩
    (EReal.coe_le_coe_iff.mpr (hle j))

end MultiScenarioConnection

/-! ### Continuum adjustable benchmark, sharpness, and source discrepancy witnesses -/

section Witnesses

private lemma vec1_zero_ne_one : (![0] : Fin 1 → ℝ) ≠ ![1] := by
  intro h; have h0 := congr_fun h 0; norm_num at h0

private lemma compact_pair_fin1 : IsCompact ({![0], ![1]} : Set (Fin 1 → ℝ)) :=
  ((Set.finite_singleton _).insert _).isCompact

private lemma const_innerVal_coe {X Ω W ι : Type*} (y₀ : W) (f : X → Ω → W → ι → ℝ)
    (ε : ι → ℝ) (j : ι) (x : X) (u : Ω) (hε : ∀ i, i ≠ j → f x u y₀ i ≤ ε i) :
    maroConstraintInnerVal (fun _ _ ↦ ({y₀} : Set W)) f ε j x u = (f x u y₀ j : EReal) :=
  maroConstraintInnerVal_eq_coe_of_eq_singleton rfl hε

private lemma const_innerVal_top {X Ω W ι : Type*} (y₀ : W) (f : X → Ω → W → ι → ℝ)
    (ε : ι → ℝ) (j : ι) (x : X) (u : Ω) {i : ι} (hij : i ≠ j) (hgt : ε i < f x u y₀ i) :
    maroConstraintInnerVal (fun _ _ ↦ ({y₀} : Set W)) f ε j x u = ⊤ :=
  maroConstraintInnerVal_eq_top_of_eq_singleton rfl hij hgt

private lemma fin2_point_eq {S : Set (Fin 1 → ℝ)} {U : Set (Fin 1 → ℝ)}
    {Y : (Fin 1 → ℝ) → (Fin 1 → ℝ) → Set (Fin 1 → ℝ)}
    {f : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) → Fin 2 → ℝ} {ε : Fin 2 → ℝ} {a b : ℝ}
    (h0 : ε 0 = a) (h1 : (maroConstraintMinVal S U Y f ε 1).toReal = b) :
    maroConstraintPoint S U Y f 1 ε = ![a, b] :=
  funext (Fin.forall_fin_two.mpr
    ⟨by rw [maroConstraintPoint_apply_of_ne S U Y f (by decide), h0]; rfl,
     by rw [maroConstraintPoint_apply_self, h1]; rfl⟩)

/-- Source discrepancy witness for scenario-wise guarantee bounds: infeasible `ε = ![0, 0]` makes
`maroConstraintObj ≡ ⊤`, so `![0]` is constraint MARO-efficient on `{![0], ![1]}` (and strictly so
on `{![0]}`) while at `![0] ∈ U` no wait-and-see reaction satisfies the off-`1` bound. -/
theorem remark18_infeasible_bound_counterexample :
    ∃ (S : Set (Fin 1 → ℝ)) (U : Set (Fin 1 → ℝ))
      (Y : (Fin 1 → ℝ) → (Fin 1 → ℝ) → Set (Fin 1 → ℝ))
      (f : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) → Fin 2 → ℝ) (ε : Fin 2 → ℝ),
      IsCompact S ∧ S.Nontrivial ∧ IsCompact U ∧ U.Nonempty ∧ ![0] ∈ U ∧
      (∀ x u, IsCompact (Y x u) ∧ (Y x u).Nonempty) ∧
      Continuous (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ f p.1 p.2.1 p.2.2) ∧
      IsConstraintMaroEfficient ε 1 S U Y f ![0] ∧
      IsStrictlyConstraintMaroEfficient ε 1 {![0]} U Y f ![0] ∧
      ¬ ∃ y ∈ Y ![0] ![0], ∀ i : Fin 2, i ≠ 1 → f ![0] ![0] y i ≤ ε i := by
  let S : Set (Fin 1 → ℝ) := {![0], ![1]}
  let U : Set (Fin 1 → ℝ) := {![0]}
  let Y : (Fin 1 → ℝ) → (Fin 1 → ℝ) → Set (Fin 1 → ℝ) := fun _ _ ↦ {![0]}
  let f : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) → Fin 2 → ℝ := fun _ _ _ ↦ ![1, 1]
  let ε : Fin 2 → ℝ := ![0, 0]
  have htop : ∀ x, maroConstraintObj U Y f ε 1 x = ⊤ := fun x ↦ by
    rw [maroConstraintObj_singleton]
    exact const_innerVal_top ![0] f ε 1 x ![0] (i := 0) (by decide) (by norm_num [f, ε])
  refine ⟨S, U, Y, f, ε, compact_pair_fin1, ⟨![0], by simp [S], ![1], by simp [S],
      vec1_zero_ne_one⟩,
    (Set.finite_singleton _).isCompact, Set.singleton_nonempty _, rfl,
    fun _ _ ↦ ⟨(Set.finite_singleton _).isCompact, Set.singleton_nonempty _⟩,
    continuous_const,
    isConstraintMaroEfficient_iff_le.mpr ⟨by simp [S], fun x' _ ↦ by rw [htop, htop]⟩,
    isStrictlyConstraintMaroEfficient_singleton ε 1 U Y f ![0], ?_⟩
  rintro ⟨y, -, hy⟩; have h0 := hy 0 (by decide); norm_num [f, ε] at h0

/-- Finiteness-guard sharpness witness for `maroConstraintImage`: mixing feasible `![3, 9]` and
infeasible `![1, 9]` breaks weak nondominance under unguarded `.toReal` truncation while
`maroConstraintImageEReal` remains weakly nondominated. -/
theorem maroConstraintImage_infeasible_toReal_counterexample :
    ∃ (S : Set (Fin 1 → ℝ)) (U : Set (Fin 1 → ℝ))
      (Y : (Fin 1 → ℝ) → (Fin 1 → ℝ) → Set (Fin 1 → ℝ))
      (f : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) → Fin 2 → ℝ) (E : Set (Fin 2 → ℝ))
      (z : Fin 2 → ℝ),
      IsCompact S ∧ S.Nonempty ∧ IsCompact U ∧ U.Nonempty ∧
      (∀ x u, IsCompact (Y x u) ∧ (Y x u).Nonempty) ∧
      Continuous (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ f p.1 p.2.1 p.2.2) ∧
      z ∈ maroConstraintImage S U Y f 1 E ∧
      ¬ IsWeaklyEfficient (maroConstraintImage S U Y f 1 E) id z ∧
      ∀ w ∈ maroConstraintImageEReal S U Y f 1 E,
        IsWeaklyEfficient (maroConstraintImageEReal S U Y f 1 E) id w := by
  let S : Set (Fin 1 → ℝ) := {![0]}
  let U : Set (Fin 1 → ℝ) := {![0]}
  let Y : (Fin 1 → ℝ) → (Fin 1 → ℝ) → Set (Fin 1 → ℝ) := fun _ _ ↦ {![0]}
  let f : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) → Fin 2 → ℝ := fun _ _ _ ↦ ![2, 2]
  let E : Set (Fin 2 → ℝ) := {![3, 9], ![1, 9]}
  have hmin_feas : maroConstraintMinVal S U Y f ![3, 9] 1 = ((2 : ℝ) : EReal) := by
    rw [maroConstraintMinVal_singleton, maroConstraintObj_singleton]
    exact const_innerVal_coe ![0] f ![3, 9] 1 ![0] ![0]
      (Fin.forall_fin_two.mpr ⟨fun _ ↦ by norm_num [f], fun h1 ↦ (h1 rfl).elim⟩)
  have hmin_infeas : maroConstraintMinVal S U Y f ![1, 9] 1 = ⊤ := by
    rw [maroConstraintMinVal_singleton, maroConstraintObj_singleton]
    exact const_innerVal_top ![0] f ![1, 9] 1 ![0] ![0] (i := 0) (by decide) (by norm_num [f])
  have hp1 : maroConstraintPoint S U Y f 1 ![3, 9] = ![3, 2] :=
    fin2_point_eq rfl (by rw [hmin_feas, EReal.toReal_coe])
  have hp2 : maroConstraintPoint S U Y f 1 ![1, 9] = ![1, 0] :=
    fin2_point_eq rfl (by rw [hmin_infeas, EReal.toReal_top])
  refine ⟨S, U, Y, f, E, ![3, 2],
    (Set.finite_singleton _).isCompact, Set.singleton_nonempty _,
    (Set.finite_singleton _).isCompact, Set.singleton_nonempty _,
    fun _ _ ↦ ⟨(Set.finite_singleton _).isCompact, Set.singleton_nonempty _⟩,
    continuous_const, ⟨![3, 9], by simp [E], hp1⟩, fun hweak ↦ ?_,
    fun _ hw ↦ isWeaklyEfficient_of_mem_maroConstraintImageEReal hw⟩
  refine hweak.not_stronglyDominates ⟨![1, 9], by simp [E], hp2⟩ ?_
  rw [id_eq, id_eq, stronglyDominates_fin_two]; norm_num

/-- Sharpness witness for `isWeaklyEfficient_of_mem_maroConstraintImage`: on feasible bounds
`E = {![2, 9], ![3, 9]}`, every point of `maroConstraintImage` is weakly nondominated, yet
`![3, 1]` is dominated by `![2, 1]` and not nondominated (`¬ IsEfficient`). -/
theorem exists_mem_maroConstraintImage_not_isEfficient :
    ∃ (S : Set (Fin 1 → ℝ)) (U : Set (Fin 1 → ℝ))
      (Y : (Fin 1 → ℝ) → (Fin 1 → ℝ) → Set (Fin 1 → ℝ))
      (f : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) → Fin 2 → ℝ) (E : Set (Fin 2 → ℝ))
      (z : Fin 2 → ℝ),
      IsCompact S ∧ S.Nonempty ∧ IsCompact U ∧ U.Nonempty ∧
      (∀ x u, IsCompact (Y x u) ∧ (Y x u).Nonempty) ∧
      Continuous (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ f p.1 p.2.1 p.2.2) ∧
      (∀ ε ∈ E, maroConstraintMinVal S U Y f ε 1 ≠ ⊥ ∧ maroConstraintMinVal S U Y f ε 1 ≠ ⊤) ∧
      z ∈ maroConstraintImage S U Y f 1 E ∧
      IsWeaklyEfficient (maroConstraintImage S U Y f 1 E) id z ∧
      ¬ IsEfficient (maroConstraintImage S U Y f 1 E) id z := by
  let S : Set (Fin 1 → ℝ) := {![0]}
  let U : Set (Fin 1 → ℝ) := {![0]}
  let Y : (Fin 1 → ℝ) → (Fin 1 → ℝ) → Set (Fin 1 → ℝ) := fun _ _ ↦ {![0]}
  let f : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) → Fin 2 → ℝ := fun _ _ _ ↦ ![1, 1]
  let E : Set (Fin 2 → ℝ) := {![2, 9], ![3, 9]}
  have hval : ∀ ε : Fin 2 → ℝ, 1 ≤ ε 0 → maroConstraintMinVal S U Y f ε 1 = ((1 : ℝ) : EReal) := by
    intro ε hε
    rw [maroConstraintMinVal_singleton, maroConstraintObj_singleton]
    exact const_innerVal_coe ![0] f ε 1 ![0] ![0]
      (Fin.forall_fin_two.mpr ⟨fun _ ↦ hε, fun h1 ↦ (h1 rfl).elim⟩)
  have hfin : ∀ ε ∈ E,
      maroConstraintMinVal S U Y f ε 1 ≠ ⊥ ∧ maroConstraintMinVal S U Y f ε 1 ≠ ⊤ := by
    rintro ε (rfl | rfl) <;> rw [hval _ (by norm_num)] <;>
      exact ⟨EReal.coe_ne_bot 1, EReal.coe_ne_top 1⟩
  have hp2 : maroConstraintPoint S U Y f 1 ![2, 9] = ![2, 1] :=
    fin2_point_eq rfl (by rw [hval ![2, 9] (by norm_num), EReal.toReal_coe])
  have hp3 : maroConstraintPoint S U Y f 1 ![3, 9] = ![3, 1] :=
    fin2_point_eq rfl (by rw [hval ![3, 9] (by norm_num), EReal.toReal_coe])
  have hz : (![3, 1] : Fin 2 → ℝ) ∈ maroConstraintImage S U Y f 1 E := ⟨![3, 9], by simp [E], hp3⟩
  refine ⟨S, U, Y, f, E, ![3, 1],
    (Set.finite_singleton _).isCompact, Set.singleton_nonempty _,
    (Set.finite_singleton _).isCompact, Set.singleton_nonempty _,
    fun _ _ ↦ ⟨(Set.finite_singleton _).isCompact, Set.singleton_nonempty _⟩,
    continuous_const, hfin, hz,
    isWeaklyEfficient_of_mem_maroConstraintImage hfin hz, fun heff ↦ ?_⟩
  refine heff.not_lt ⟨![2, 9], by simp [E], hp2⟩ ?_
  exact Pi.lt_def.mpr ⟨Fin.forall_fin_two.mpr ⟨by norm_num, by norm_num⟩, 0, by norm_num⟩

/-- Sharpness witness for index switching: non-strict `IsConstraintMaroEfficient` at `(ε, j)` with
finite real guarantee does not survive updating `ε j` and switching the primary index. -/
theorem exists_isConstraintMaroEfficient_not_switch_index :
    ∃ (S : Set (Fin 1 → ℝ)) (U : Set (Fin 1 → ℝ))
      (Y : (Fin 1 → ℝ) → (Fin 1 → ℝ) → Set (Fin 1 → ℝ))
      (f : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) → Fin 2 → ℝ) (ε : Fin 2 → ℝ),
      IsCompact S ∧ S.Nonempty ∧ IsCompact U ∧ U.Nonempty ∧
      (∀ x u, IsCompact (Y x u) ∧ (Y x u).Nonempty) ∧
      Continuous (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ f p.1 p.2.1 p.2.2) ∧
      maroConstraintObj U Y f ε 1 ![0] = ((1 : ℝ) : EReal) ∧
      IsConstraintMaroEfficient ε 1 S U Y f ![0] ∧
      ¬ IsConstraintMaroEfficient (Function.update ε 1 1) 0 S U Y f ![0] := by
  let S : Set (Fin 1 → ℝ) := {![0], ![1]}
  let U : Set (Fin 1 → ℝ) := {![0]}
  let Y : (Fin 1 → ℝ) → (Fin 1 → ℝ) → Set (Fin 1 → ℝ) := fun _ _ ↦ {![0]}
  let f : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) → Fin 2 → ℝ := fun x _ _ ↦ ![2 - x 0, 1]
  let ε : Fin 2 → ℝ := ![2, 2]
  have hobj1 : ∀ x ∈ S, maroConstraintObj U Y f ε 1 x = ((1 : ℝ) : EReal) := by
    rintro x (rfl | rfl) <;> rw [maroConstraintObj_singleton]
    · exact const_innerVal_coe ![0] f ε 1 ![0] ![0]
        (Fin.forall_fin_two.mpr ⟨fun _ ↦ by norm_num [f, ε], fun h1 ↦ (h1 rfl).elim⟩)
    · exact const_innerVal_coe ![0] f ε 1 ![1] ![0]
        (Fin.forall_fin_two.mpr ⟨fun _ ↦ by norm_num [f, ε], fun h1 ↦ (h1 rfl).elim⟩)
  refine ⟨S, U, Y, f, ε, compact_pair_fin1, Set.insert_nonempty _ _,
    (Set.finite_singleton _).isCompact, Set.singleton_nonempty _,
    fun _ _ ↦ ⟨(Set.finite_singleton _).isCompact, Set.singleton_nonempty _⟩,
    ?_, hobj1 ![0] (by simp [S]),
    isConstraintMaroEfficient_iff_le.mpr ⟨by simp [S], fun x' hx' ↦ by
      rw [hobj1 ![0] (by simp [S]), hobj1 x' hx']⟩, ?_⟩
  · exact continuous_pi (Fin.forall_fin_two.mpr
      ⟨continuous_const.sub ((continuous_apply 0).comp continuous_fst), continuous_const⟩)
  · intro hsw
    have h0 : maroConstraintObj U Y f (Function.update ε 1 1) 0 ![0] = ((2 : ℝ) : EReal) := by
      rw [maroConstraintObj_singleton, const_innerVal_coe ![0] f (Function.update ε 1 1) 0 ![0] ![0]
        (Fin.forall_fin_two.mpr ⟨fun h0 ↦ (h0 rfl).elim, fun _ ↦ by simp [f]⟩)]
      exact EReal.coe_eq_coe_iff.mpr (by norm_num [f])
    have h1 : maroConstraintObj U Y f (Function.update ε 1 1) 0 ![1] = ((1 : ℝ) : EReal) := by
      rw [maroConstraintObj_singleton, const_innerVal_coe ![0] f (Function.update ε 1 1) 0 ![1] ![0]
        (Fin.forall_fin_two.mpr ⟨fun h0 ↦ (h0 rfl).elim, fun _ ↦ by simp [f]⟩)]
      exact EReal.coe_eq_coe_iff.mpr (by norm_num [f])
    have hle := hsw.le (x' := ![1]) (by simp [S])
    rw [h0, h1, EReal.coe_le_coe_iff] at hle; norm_num at hle

/-- Sharpness witness for strictness in the multi-scenario efficiency theorem: non-strict
constraint MARO-efficiency with finite guarantee need not imply strict `.lower` multi-scenario
MARO-efficiency. -/
theorem exists_isConstraintMaroEfficient_not_multiScenario_lower :
    ∃ (S : Set (Fin 1 → ℝ)) (U : Set (Fin 1 → ℝ))
      (Y : (Fin 1 → ℝ) → (Fin 1 → ℝ) → Set (Fin 1 → ℝ))
      (f : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) → Fin 2 → ℝ) (ε : Fin 2 → ℝ),
      IsCompact S ∧ S.Nonempty ∧ IsCompact U ∧ U.Nonempty ∧
      (∀ x u, IsCompact (Y x u) ∧ (Y x u).Nonempty) ∧
      Continuous (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ f p.1 p.2.1 p.2.2) ∧
      maroConstraintObj U Y f ε 0 ![0] = ((1 : ℝ) : EReal) ∧
      IsConstraintMaroEfficient ε 0 S U Y f ![0] ∧
      ¬ IsStrictlyMultiScenarioMaroEfficient .lower S U Y f ![0] := by
  let S : Set (Fin 1 → ℝ) := {![0], ![1]}
  let U : Set (Fin 1 → ℝ) := {![0]}
  let Y : (Fin 1 → ℝ) → (Fin 1 → ℝ) → Set (Fin 1 → ℝ) := fun _ _ ↦ {![0]}
  let f : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) → Fin 2 → ℝ := fun x _ _ ↦ ![1, 2 - x 0]
  let ε : Fin 2 → ℝ := ![2, 2]
  have hobj0 : ∀ x ∈ S, maroConstraintObj U Y f ε 0 x = ((1 : ℝ) : EReal) := by
    rintro x (rfl | rfl) <;> rw [maroConstraintObj_singleton]
    · exact const_innerVal_coe ![0] f ε 0 ![0] ![0]
        (Fin.forall_fin_two.mpr ⟨fun h0 ↦ (h0 rfl).elim, fun _ ↦ by norm_num [f, ε]⟩)
    · exact const_innerVal_coe ![0] f ε 0 ![1] ![0]
        (Fin.forall_fin_two.mpr ⟨fun h0 ↦ (h0 rfl).elim, fun _ ↦ by norm_num [f, ε]⟩)
  refine ⟨S, U, Y, f, ε, compact_pair_fin1, Set.insert_nonempty _ _,
    (Set.finite_singleton _).isCompact, Set.singleton_nonempty _,
    fun _ _ ↦ ⟨(Set.finite_singleton _).isCompact, Set.singleton_nonempty _⟩,
    ?_, hobj0 ![0] (by simp [S]),
    isConstraintMaroEfficient_iff_le.mpr ⟨by simp [S], fun x' hx' ↦ by
      rw [hobj0 ![0] (by simp [S]), hobj0 x' hx']⟩, ?_⟩
  · exact continuous_pi (Fin.forall_fin_two.mpr
      ⟨continuous_const, continuous_const.sub ((continuous_apply 0).comp continuous_fst)⟩)
  · intro hms
    refine hms.2 ![1] (by simp [S]) vec1_zero_ne_one.symm (setMapLe_iff.mpr fun u hu ↦ ?_)
    rw [Set.mem_singleton_iff] at hu; subst hu
    rw [SetOrderSpec.le_lower, maroInnerFront_singleton, maroInnerFront_singleton,
      setLowerLe_singleton_iff]
    exact Fin.forall_fin_two.mpr ⟨by norm_num [f], by norm_num [f]⟩

private noncomputable def converseWitnessObj (x u _y : Fin 1 → ℝ) : Fin 2 → ℝ :=
  let g0 : Fin 2 → ℝ := (1 - u 0) • (![2, 4] : Fin 2 → ℝ) + u 0 • ![4, 2]
  let g1 : Fin 2 → ℝ := (1 - u 0) • (![3, 1] : Fin 2 → ℝ) + u 0 • ![1, 3]
  (1 - x 0) • g0 + x 0 • g1

/-- Converse-failure witness: `![0]` is strictly highly and strictly multi-scenario MARO-efficient
for `.lower`, yet not strictly constraint MARO-efficient for any `ε : Fin 2 → ℝ` and `j : Fin 2`. -/
theorem exists_strictlyMultiScenario_lower_not_constraint :
    ∃ (S : Set (Fin 1 → ℝ)) (U : Set (Fin 1 → ℝ))
      (Y : (Fin 1 → ℝ) → (Fin 1 → ℝ) → Set (Fin 1 → ℝ))
      (f : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) → Fin 2 → ℝ),
      IsCompact S ∧ S.Nonempty ∧ IsCompact U ∧ U.Nonempty ∧
      (∀ x u, IsCompact (Y x u) ∧ (Y x u).Nonempty) ∧
      Continuous (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ f p.1 p.2.1 p.2.2) ∧
      IsStrictlyHighlyMaroEfficient .lower S U Y f ![0] ∧
      IsStrictlyMultiScenarioMaroEfficient .lower S U Y f ![0] ∧
      ∀ (ε : Fin 2 → ℝ) (j : Fin 2), ¬ IsStrictlyConstraintMaroEfficient ε j S U Y f ![0] := by
  let S : Set (Fin 1 → ℝ) := {![0], ![1]}
  let U : Set (Fin 1 → ℝ) := {![0], ![1]}
  let Y : (Fin 1 → ℝ) → (Fin 1 → ℝ) → Set (Fin 1 → ℝ) := fun _ _ ↦ {![0]}
  have heval00 : converseWitnessObj ![0] ![0] ![0] = ![2, 4] :=
    funext (Fin.forall_fin_two.mpr ⟨by simp [converseWitnessObj], by simp [converseWitnessObj]⟩)
  have heval01 : converseWitnessObj ![0] ![1] ![0] = ![4, 2] :=
    funext (Fin.forall_fin_two.mpr ⟨by simp [converseWitnessObj], by simp [converseWitnessObj]⟩)
  have heval10 : converseWitnessObj ![1] ![0] ![0] = ![3, 1] :=
    funext (Fin.forall_fin_two.mpr ⟨by simp [converseWitnessObj], by simp [converseWitnessObj]⟩)
  have heval11 : converseWitnessObj ![1] ![1] ![0] = ![1, 3] :=
    funext (Fin.forall_fin_two.mpr ⟨by simp [converseWitnessObj], by simp [converseWitnessObj]⟩)
  have hhigh : IsStrictlyHighlyMaroEfficient .lower S U Y converseWitnessObj ![0] := by
    refine ⟨by simp [S], fun u hu x' hx' hne hle ↦ ?_⟩
    rcases hx' with rfl | rfl
    · exact hne rfl
    · rw [SetOrderSpec.le_lower, maroInnerFront_singleton, maroInnerFront_singleton,
        setLowerLe_singleton_iff] at hle
      rcases hu with rfl | rfl
      · rw [heval10, heval00] at hle; have h0 := hle 0; norm_num at h0
      · rw [heval11, heval01] at hle; have h1 := hle 1; norm_num at h1
  have hcont : Continuous
      (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦
        converseWitnessObj p.1 p.2.1 p.2.2) := by
    have hu : Continuous (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ p.2.1 0) :=
      (continuous_apply 0).comp (continuous_fst.comp continuous_snd)
    have hx : Continuous (fun p : (Fin 1 → ℝ) × (Fin 1 → ℝ) × (Fin 1 → ℝ) ↦ p.1 0) :=
      (continuous_apply 0).comp continuous_fst
    exact ((continuous_const.sub hx).smul
      (((continuous_const.sub hu).smul continuous_const).add (hu.smul continuous_const))).add
      (hx.smul (((continuous_const.sub hu).smul continuous_const).add (hu.smul continuous_const)))
  refine ⟨S, U, Y, converseWitnessObj, compact_pair_fin1, Set.insert_nonempty _ _,
    compact_pair_fin1, Set.insert_nonempty _ _,
    fun _ _ ↦ ⟨(Set.finite_singleton _).isCompact, Set.singleton_nonempty _⟩,
    hcont, hhigh, hhigh.isStrictlyMultiScenarioMaroEfficient (Set.insert_nonempty _ _), ?_⟩
  intro ε
  refine Fin.forall_fin_two.mpr ⟨fun hcon ↦ hcon.not_le (x' := ![1]) (by simp [S])
      vec1_zero_ne_one.symm ?_, fun hcon ↦ hcon.not_le (x' := ![1]) (by simp [S])
      vec1_zero_ne_one.symm ?_⟩
  · by_cases hε1 : 4 ≤ ε 1
    · have hle1 : maroConstraintObj U Y converseWitnessObj ε 0 ![1] ≤ ((3 : ℝ) : EReal) := by
        refine maroConstraintObj_le_iff.mpr fun u hu ↦ ?_
        rcases hu with rfl | rfl
        · rw [const_innerVal_coe ![0] converseWitnessObj ε 0 ![1] ![0]
            (Fin.forall_fin_two.mpr ⟨fun h0 ↦ (h0 rfl).elim,
              fun _ ↦ by rw [heval10]; norm_num; linarith⟩), heval10]
          exact EReal.coe_le_coe_iff.mpr (by norm_num)
        · rw [const_innerVal_coe ![0] converseWitnessObj ε 0 ![1] ![1]
            (Fin.forall_fin_two.mpr ⟨fun h0 ↦ (h0 rfl).elim,
              fun _ ↦ by rw [heval11]; norm_num; linarith⟩), heval11]
          exact EReal.coe_le_coe_iff.mpr (by norm_num)
      have hge0 : ((4 : ℝ) : EReal) ≤ maroConstraintObj U Y converseWitnessObj ε 0 ![0] := by
        refine le_trans ?_ (le_maroConstraintObj_of_mem (u := ![1]) (by simp [U]))
        dsimp only [maroConstraintInnerVal]
        refine le_iInf₂ fun y hy ↦ ?_
        rw [Set.mem_singleton_iff.mp hy.1, heval01]; exact EReal.coe_le_coe_iff.mpr (by norm_num)
      exact hle1.trans ((EReal.coe_le_coe_iff.mpr (by norm_num : (3 : ℝ) ≤ 4)).trans hge0)
    · have htop0 : maroConstraintObj U Y converseWitnessObj ε 0 ![0] = ⊤ := by
        refine top_unique (le_trans ?_ (le_maroConstraintObj_of_mem (u := ![0]) (by simp [U])))
        rw [const_innerVal_top ![0] converseWitnessObj ε 0 ![0] ![0] (i := 1) (by decide)
          (by rw [heval00]; norm_num; linarith)]
      rw [htop0]; exact le_top
  · by_cases hε0 : 4 ≤ ε 0
    · have hle1 : maroConstraintObj U Y converseWitnessObj ε 1 ![1] ≤ ((3 : ℝ) : EReal) := by
        refine maroConstraintObj_le_iff.mpr fun u hu ↦ ?_
        rcases hu with rfl | rfl
        · rw [const_innerVal_coe ![0] converseWitnessObj ε 1 ![1] ![0]
            (Fin.forall_fin_two.mpr ⟨fun _ ↦ by rw [heval10]; norm_num; linarith,
              fun h1 ↦ (h1 rfl).elim⟩), heval10]
          exact EReal.coe_le_coe_iff.mpr (by norm_num)
        · rw [const_innerVal_coe ![0] converseWitnessObj ε 1 ![1] ![1]
            (Fin.forall_fin_two.mpr ⟨fun _ ↦ by rw [heval11]; norm_num; linarith,
              fun h1 ↦ (h1 rfl).elim⟩), heval11]
          exact EReal.coe_le_coe_iff.mpr (by norm_num)
      have hge0 : ((4 : ℝ) : EReal) ≤ maroConstraintObj U Y converseWitnessObj ε 1 ![0] := by
        refine le_trans ?_ (le_maroConstraintObj_of_mem (u := ![0]) (by simp [U]))
        dsimp only [maroConstraintInnerVal]
        refine le_iInf₂ fun y hy ↦ ?_
        rw [Set.mem_singleton_iff.mp hy.1, heval00]; exact EReal.coe_le_coe_iff.mpr (by norm_num)
      exact hle1.trans ((EReal.coe_le_coe_iff.mpr (by norm_num : (3 : ℝ) ≤ 4)).trans hge0)
    · have htop0 : maroConstraintObj U Y converseWitnessObj ε 1 ![0] = ⊤ := by
        refine top_unique (le_trans ?_ (le_maroConstraintObj_of_mem (u := ![1]) (by simp [U])))
        rw [const_innerVal_top ![0] converseWitnessObj ε 1 ![0] ![1] (i := 0) (by decide)
          (by rw [heval01]; norm_num; linarith)]
      rw [htop0]; exact le_top

/-- Genuine three-stage continuum adjustable benchmark on `S = [0, 1]`, `U = [0, 1]`, and
wait-and-see recourse `Y x u = [0, 1]` with `f x u y = ![x + u + y, x + u + (1 - y)]`: `x = 0` is
strictly constraint MARO-efficient at `(![0, 2], 0)` and index-switched `(![1, 2], 1)`, and
strictly multi-scenario MARO-efficient for `.lower`. -/
theorem adjustableContinuum_isStrictlyConstraintMaroEfficient :
    (∀ x ∈ Set.Icc (0 : ℝ) 1,
      maroConstraintObj (Set.Icc (0 : ℝ) 1) (fun _ _ ↦ Set.Icc (0 : ℝ) 1)
        (fun x u y ↦ ![x + u + y, x + u + (1 - y)]) ![0, 2] 0 x = ((2 * x + 1 : ℝ) : EReal)) ∧
      IsStrictlyConstraintMaroEfficient ![0, 2] 0 (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1)
        (fun _ _ ↦ Set.Icc (0 : ℝ) 1) (fun x u y ↦ ![x + u + y, x + u + (1 - y)]) 0 ∧
      IsStrictlyConstraintMaroEfficient ![1, 2] 1 (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1)
        (fun _ _ ↦ Set.Icc (0 : ℝ) 1) (fun x u y ↦ ![x + u + y, x + u + (1 - y)]) 0 ∧
      IsStrictlyMultiScenarioMaroEfficient .lower (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1)
        (fun _ _ ↦ Set.Icc (0 : ℝ) 1) (fun x u y ↦ ![x + u + y, x + u + (1 - y)]) 0 := by
  let Y : ℝ → ℝ → Set ℝ := fun _ _ ↦ Set.Icc 0 1
  let f : ℝ → ℝ → ℝ → Fin 2 → ℝ := fun x u y ↦ ![x + u + y, x + u + (1 - y)]
  have hf_cont : ∀ x u : ℝ, ∀ i : Fin 2, ContinuousOn (fun y ↦ f x u y i) (Y x u) :=
    fun _ _ ↦ Fin.forall_fin_two.mpr
      ⟨(continuous_const.add continuous_id).continuousOn,
       (continuous_const.add (continuous_const.sub continuous_id)).continuousOn⟩
  have hobj : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      maroConstraintObj (Set.Icc 0 1) Y f ![0, 2] 0 x = ((2 * x + 1 : ℝ) : EReal) := by
    intro x hx
    apply le_antisymm
    · rw [maroConstraintObj_le_coe_iff (Y := Y) (fun _ _ ↦ isCompact_Icc)
        (fun u _ ↦ hf_cont x u)]
      intro u hu
      refine ⟨max 0 (x + u - 1), ⟨le_max_left 0 _, max_le (by norm_num) (by linarith [hx.2, hu.2])⟩,
        Fin.forall_fin_two.mpr ⟨fun h0 ↦ (h0 rfl).elim, fun _ ↦ ?_⟩, ?_⟩
      · simp only [f, Matrix.cons_val_one, Matrix.cons_val_zero]
        linarith [le_max_right (0 : ℝ) (x + u - 1)]
      · simp only [f, Matrix.cons_val_zero]
        have hmax : max 0 (x + u - 1) ≤ x := max_le hx.1 (by linarith [hu.2])
        linarith [hu.2]
    · refine le_trans ?_ (le_maroConstraintObj_of_mem (u := 1) ⟨by norm_num, by norm_num⟩)
      dsimp only [maroConstraintInnerVal]
      refine le_iInf₂ fun y hy ↦ EReal.coe_le_coe_iff.mpr ?_
      have h1 := hy.2 1 (by decide)
      simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one] at h1 ⊢
      linarith
  have hstrict0 : IsStrictlyConstraintMaroEfficient ![0, 2] 0 (Set.Icc 0 1) (Set.Icc 0 1) Y
      f 0 := by
    refine isStrictlyConstraintMaroEfficient_iff_lt.mpr
      ⟨⟨le_rfl, zero_le_one⟩, fun x' hx' hne ↦ ?_⟩
    rw [hobj 0 ⟨le_rfl, zero_le_one⟩, hobj x' hx', EReal.coe_lt_coe_iff]
    have hpos : 0 < x' := lt_of_le_of_ne hx'.1 hne.symm
    linarith
  have hupd : Function.update (![0, 2] : Fin 2 → ℝ) 0 1 = ![1, 2] :=
    funext (Fin.forall_fin_two.mpr ⟨by simp, by simp⟩)
  have hstrict1 : IsStrictlyConstraintMaroEfficient ![1, 2] 1 (Set.Icc 0 1) (Set.Icc 0 1) Y
      f 0 := by
    rw [← hupd]
    refine hstrict0.of_update_guarantee ?_ (fun _ _ _ _ ↦ isCompact_Icc)
      (fun x _ u _ ↦ hf_cont x u) 1
    simpa using hobj 0 ⟨le_rfl, zero_le_one⟩
  exact ⟨hobj, hstrict0, hstrict1,
    hstrict0.isStrictlyMultiScenarioMaroEfficient_lower (fun _ _ ↦ isCompact_Icc)
      (fun u _ ↦ hf_cont 0 u)⟩

end Witnesses

end Papers.arxiv_2406_07959
