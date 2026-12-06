module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleksandr Maslyuchenko, Ziemowit Wójcicki,
   "Takagi-van der Waerden functions in metric spaces and its Lipschitz derivatives",
   arXiv:2406.05684v2, https://arxiv.org/abs/2406.05684v2. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Module.Basic
public import Papers.arxiv_2406_05684.TakagiVanDerWaerden
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Hermetic Metric Spaces and Little Lipschitz Derivatives

Formalization of Section 6 of Maslyuchenko and Wójcicki (`arXiv:2406.05684v2`), defining open
shells, shell porosity, pointwise hermeticity, global hermeticity, and the radius of hermeticity,
establishing the duality `p^s(X, x) = 1 - H(X, x)`, characterizing the radius of hermeticity,
showing that subspaces `M ⊆ interior (closure M)` of normed spaces are hermetic (with
`H(M, x) = 1` when the ambient normed space is nontrivial), and proving that `lip f(x) = ⊤` at
every non-isolated point `x` for Takagi–van der Waerden functions of type `(a, b)` on a hermetic
metric space when `2b / (a - b) + 1 / (b - 1) < H(X) / 8`.

## Main declarations

* `openShell`, `isOpen_openShell`, `shellPorosity`: open shells
  `B(x, R) \ closure (B(x, r))` and shell porosity `p^s(X, x)`.
* `pointwiseHermeticity`, `hermeticity`, `IsHermetic`: pointwise hermeticity `H(X, x)`,
  global hermeticity `H(X)` (infimum in `[0, 1]` over `X^d`), and the hermetic metric space
  predicate `0 < H(X)`.
* `shellPorosity_eq_one_sub_pointwiseHermeticity`, `isHermetic_iff_exists_shellPorosity_le`:
  Proposition 6.1 relating shell porosity and hermeticity.
* `pointwiseHermeticity_eq_toReal_littleLipDeriv_dist`, `hermeticityRadius`,
  `hermeticityRadius_pos`: identification `H(X, x) = lip d_x(x)` and the `ℝ≥0∞`-valued radius of
  hermeticity `RH_λ(X, x)`.
* `exists_dist_mem_Icc_of_lt_hermeticityRadius`, `le_pointwiseHermeticity`,
  `le_hermeticityRadius_of_lt`, `prop_6_2_counterexample`: Proposition 6.2, its sharp radius
  bound, and a counterexample on `[0, 1/4] ∪ [1/2, 1]` to the unrelaxed radius inequality.
* `pointwiseHermeticity_subtype_eq_one_of_subset_interior_closure`,
  `prop_6_3_trivial_counterexample`, `isHermetic_subtype_of_subset_interior_closure`,
  `isHermetic_normedSpace`: Proposition 6.3 and counterexample on `Fin 0 → ℝ` showing
  `[Nontrivial E]` is necessary for the pointwise claim `H(M, x) = 1`.
* `exists_abs_sub_infDist_ge_of_isMaximalEpsilonSeparated`: Lemma 6.4 lower-bounding the
  variation of `d(·, S)` on `closedBall x ε`.
* `littleLipDeriv_eq_top_of_isTWFunction`: Theorem 6.5 proving `lip f(x) = ⊤` at every
  non-isolated point `x ∈ X^d`.

## Source correspondence

* Section 6, Definition 6 (`main.tex`, lines 697–704).
* Section 6, Definition 7 (`main.tex`, lines 708–720).
* Section 6, Proposition 6.1 (`main.tex`, lines 722–746).
* Section 6, Radius of hermeticity (`main.tex`, lines 747–755).
* Section 6, Proposition 6.2 (`main.tex`, lines 758–764).
* Section 6, Proposition 6.3 (`main.tex`, lines 766–768).
* Section 6, Lemma 6.4 (`main.tex`, lines 770–812).
* Section 6, Theorem 6.5 (`main.tex`, lines 816–871).

## Formalization Notes

* In Definition 7 (`main.tex`, line 713), `H(X) = inf_{x ∈ X^d} H(X, x)` is the infimum of values
  in `[0, 1]`, so we define `hermeticity X` as `sInf (pointwiseHermeticity X '' derivedSet univ)`
  when `X^d` is nonempty and `1` when `X^d = ∅`, matching the unconditional equivalence in
  Proposition 6.1 (`isHermetic_iff_exists_shellPorosity_le`).
* In Proposition 6.2 (`main.tex`, line 763), the converse asserts both `H(X, x) ≥ λ` and
  `RH_λ(X, x) ≥ ε` when `∀ r ∈ [0, ε), ∃ u ∈ X, λ r ≤ |x - u|_X ≤ r`. While `H(X, x) ≥ λ`
  holds (`le_pointwiseHermeticity`) and `RH_{λ'}(X, x) ≥ ε` holds for every `0 ≤ λ' < λ`
  (`le_hermeticityRadius_of_lt`), `RH_λ(X, x) ≥ ε` fails in general (even when `λ < H(X, x)`):
  on `M = [0, 1/4] ∪ [1/2, 1] ⊆ ℝ` at `x = 0` with `λ = 1/2` and `ε = 1`, we have `H(M, 0) = 1`,
  the covering hypothesis holds for all `r ∈ [0, 1)`, yet `lip_{1/2} d_0(0) = 1/2`, so
  `RH_{1/2}(M, 0) = 1/2 < 1` (`prop_6_2_counterexample`).
* In Proposition 6.3 (`main.tex`, lines 766–768), the pointwise equality `H(M, x) = 1` requires
  the ambient normed space `E` to be nontrivial (`[Nontrivial E]`): in `E = Fin 0 → ℝ`, the
  subspace `M = univ` satisfies `M ⊆ interior (closure M)` and `M.Nonempty`, yet `H(M, 0) = 0 ≠ 1`
  (`prop_6_3_trivial_counterexample`).
-/

public section

noncomputable section

open Filter Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2406_05684

/-! ### Open shells, shell porosity, and hermeticity (Definitions 6 & 7) -/

/-- The open shell `S(x, r, R) = B(x, R) \ closure (B(x, r))` about `x` of radii `r` and `R`. -/
@[nolint defsWithUnderscore]
def openShell {X : Type*} [MetricSpace X] (x : X) (r R : ℝ) : Set X :=
  Metric.ball x R \ closure (Metric.ball x r)

theorem openShell_def {X : Type*} [MetricSpace X] (x : X) (r R : ℝ) :
    openShell x r R = Metric.ball x R \ closure (Metric.ball x r) := by
  unfold openShell; rfl

theorem isOpen_openShell {X : Type*} [MetricSpace X] (x : X) (r R : ℝ) :
    IsOpen (openShell x r R) :=
  Metric.isOpen_ball.sdiff isClosed_closure

@[simp]
theorem mem_openShell {X : Type*} [MetricSpace X] {x u : X} {r R : ℝ} :
    u ∈ openShell x r R ↔ dist u x < R ∧ u ∉ closure (Metric.ball x r) := by
  rw [openShell_def, Set.mem_sdiff, Metric.mem_ball]

/-- Definition 6: the shell porosity `p^s(X, x)` of a metric space `X` at `x ∈ X`. -/
@[nolint defsWithUnderscore]
def shellPorosity (X : Type*) [MetricSpace X] (x : X) : ℝ :=
  limsup (fun r : ℝ ↦
    (sSup {h : ℝ | 0 ≤ h ∧ h ≤ r ∧ ∃ t : ℝ, 0 ≤ t ∧ t ≤ r - h ∧ openShell x t (t + h) = ∅}) / r)
    (𝓝[>] 0)

theorem shellPorosity_def (X : Type*) [MetricSpace X] (x : X) :
    shellPorosity X x =
      limsup (fun r : ℝ ↦
        (sSup {h : ℝ | 0 ≤ h ∧ h ≤ r ∧ ∃ t : ℝ, 0 ≤ t ∧ t ≤ r - h ∧ openShell x t (t + h) = ∅}) /
          r)
        (𝓝[>] 0) := by
  unfold shellPorosity; rfl

/-- Definition 7 (part 1): the pointwise hermeticity
`H(X, x) = liminf_{r → 0⁺} (sup_{u ∈ B(x, r)} dist u x) / r` at `x ∈ X`. -/
@[nolint defsWithUnderscore]
def pointwiseHermeticity (X : Type*) [MetricSpace X] (x : X) : ℝ :=
  liminf (fun r : ℝ ↦ (sSup ((fun u ↦ dist u x) '' Metric.ball x r)) / r) (𝓝[>] 0)

theorem pointwiseHermeticity_def (X : Type*) [MetricSpace X] (x : X) :
    pointwiseHermeticity X x =
      liminf (fun r : ℝ ↦ (sSup ((fun u ↦ dist u x) '' Metric.ball x r)) / r) (𝓝[>] 0) := by
  unfold pointwiseHermeticity; rfl

/-- Definition 7 (part 2): the hermeticity `H(X) = inf_{x ∈ X^d} H(X, x)` of `X` in `[0, 1]`,
taking `1` when `X^d = ∅`. -/
@[nolint defsWithUnderscore]
def hermeticity (X : Type*) [MetricSpace X] : ℝ := by
  classical
  exact if (derivedSet (univ : Set X)).Nonempty then
    sInf (pointwiseHermeticity X '' derivedSet (univ : Set X)) else 1

theorem hermeticity_def (X : Type*) [MetricSpace X] :
    hermeticity X = by
      classical
      exact if (derivedSet (univ : Set X)).Nonempty then
        sInf (pointwiseHermeticity X '' derivedSet (univ : Set X)) else 1 := by
  unfold hermeticity; rfl

theorem hermeticity_eq_sInf_of_nonempty {X : Type*} [MetricSpace X]
    (hnd : (derivedSet (univ : Set X)).Nonempty) :
    hermeticity X = sInf (pointwiseHermeticity X '' derivedSet (univ : Set X)) := by
  rw [hermeticity_def]
  classical
  exact ite_eq_left hnd

theorem hermeticity_eq_one_of_derivedSet_eq_empty {X : Type*} [MetricSpace X]
    (hem : derivedSet (univ : Set X) = ∅) :
    hermeticity X = 1 := by
  rw [hermeticity_def]
  classical
  exact ite_eq_right (by simp [hem])

/-- Definition 7 (part 3): a metric space `X` is hermetic if `0 < H(X)`. -/
@[nolint defsWithUnderscore]
def IsHermetic (X : Type*) [MetricSpace X] : Prop :=
  0 < hermeticity X

theorem isHermetic_def (X : Type*) [MetricSpace X] :
    IsHermetic X ↔ 0 < hermeticity X := Iff.rfl

@[simp]
theorem isHermetic_iff {X : Type*} [MetricSpace X] :
    IsHermetic X ↔ 0 < hermeticity X := Iff.rfl

private lemma dist_image_ball_nonempty {X : Type*} [MetricSpace X] (x : X) {r : ℝ} (hr : 0 < r) :
    ((fun u ↦ dist u x) '' Metric.ball x r).Nonempty :=
  ⟨0, x, Metric.mem_ball_self hr, dist_self x⟩

private lemma dist_image_ball_bddAbove {X : Type*} [MetricSpace X] (x : X) (r : ℝ) :
    BddAbove ((fun u ↦ dist u x) '' Metric.ball x r) :=
  ⟨r, forall_mem_image.2 fun _ hu ↦ (Metric.mem_ball.1 hu).le⟩

private lemma sSup_dist_ball_nonneg {X : Type*} [MetricSpace X] (x : X) {r : ℝ} (hr : 0 < r) :
    0 ≤ sSup ((fun u ↦ dist u x) '' Metric.ball x r) :=
  le_csSup (dist_image_ball_bddAbove x r) ⟨x, Metric.mem_ball_self hr, dist_self x⟩

private lemma sSup_dist_ball_le {X : Type*} [MetricSpace X] (x : X) {r : ℝ} (hr : 0 < r) :
    sSup ((fun u ↦ dist u x) '' Metric.ball x r) ≤ r :=
  csSup_le (dist_image_ball_nonempty x hr) (forall_mem_image.2 fun _ hu ↦ (Metric.mem_ball.1 hu).le)

/-- At any isolated point `x ∉ X^d`, the pointwise hermeticity vanishes. -/
theorem pointwiseHermeticity_eq_zero_of_notMem_derivedSet {X : Type*} [MetricSpace X] {x : X}
    (hx : x ∉ derivedSet (univ : Set X)) : pointwiseHermeticity X x = 0 := by
  rw [mem_derivedSet_univ_iff, not_neBot] at hx
  have hx' : ({x} : Set X) ∈ 𝓝 x := by
    have hempty : (∅ : Set X) ∈ 𝓝[≠] x := hx ▸ Filter.mem_bot
    simpa [nhdsWithin, Filter.mem_inf_principal] using hempty
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.1 hx'
  have hev : ∀ᶠ r : ℝ in 𝓝[>] 0,
      (sSup ((fun u ↦ dist u x) '' Metric.ball x r)) / r = 0 := by
    filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
    have himg : (fun u ↦ dist u x) '' Metric.ball x r = {0} := by
      ext y
      simp only [mem_image, mem_singleton_iff]
      constructor
      · rintro ⟨u, hu, rfl⟩
        have hux : u = x := hsub (Metric.ball_subset_ball hr.2.le hu)
        simp [hux]
      · rintro rfl
        exact ⟨x, Metric.mem_ball_self hr.1, dist_self x⟩
    simp [himg]
  rw [pointwiseHermeticity_def, liminf_congr hev, liminf_const]

/-- Pointwise hermeticity is always nonnegative: `0 ≤ H(X, x)`. -/
theorem pointwiseHermeticity_nonneg (X : Type*) [MetricSpace X] (x : X) :
    0 ≤ pointwiseHermeticity X x := by
  rw [pointwiseHermeticity_def]
  have h_up : IsBoundedUnder (· ≤ ·) (𝓝[>] (0 : ℝ))
      (fun r : ℝ ↦ (sSup ((fun u ↦ dist u x) '' Metric.ball x r)) / r) := by
    refine ⟨1, eventually_map.2 ?_⟩
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    exact div_le_one_of_le₀ (sSup_dist_ball_le x hr) hr.le
  refine le_liminf_of_le h_up.isCoboundedUnder_ge ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  exact div_nonneg (sSup_dist_ball_nonneg x hr) hr.le

/-- Pointwise hermeticity is bounded above by `1`: `H(X, x) ≤ 1`. -/
theorem pointwiseHermeticity_le_one (X : Type*) [MetricSpace X] (x : X) :
    pointwiseHermeticity X x ≤ 1 := by
  rw [pointwiseHermeticity_def]
  have h_lo : IsBoundedUnder (· ≥ ·) (𝓝[>] (0 : ℝ))
      (fun r : ℝ ↦ (sSup ((fun u ↦ dist u x) '' Metric.ball x r)) / r) := by
    refine ⟨0, eventually_map.2 ?_⟩
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    exact div_nonneg (sSup_dist_ball_nonneg x hr) hr.le
  have h_hi : ∀ᶠ r : ℝ in 𝓝[>] 0,
      (sSup ((fun u ↦ dist u x) '' Metric.ball x r)) / r ≤ 1 := by
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    exact div_le_one_of_le₀ (sSup_dist_ball_le x hr) hr.le
  refine liminf_le_of_le h_lo fun b hb ↦ ?_
  obtain ⟨r, hbr, hr1⟩ := (hb.and h_hi).exists
  exact hbr.trans hr1

/-- Global hermeticity is always nonnegative: `0 ≤ H(X)`. -/
theorem hermeticity_nonneg (X : Type*) [MetricSpace X] : 0 ≤ hermeticity X := by
  by_cases hnd : (derivedSet (univ : Set X)).Nonempty
  · rw [hermeticity_eq_sInf_of_nonempty hnd]
    exact Real.sInf_nonneg fun _ ⟨x, _, hx⟩ ↦ hx ▸ pointwiseHermeticity_nonneg X x
  · rw [Set.not_nonempty_iff_eq_empty] at hnd
    rw [hermeticity_eq_one_of_derivedSet_eq_empty hnd]
    exact zero_le_one

/-- Global hermeticity is bounded above by `1`: `H(X) ≤ 1`. -/
theorem hermeticity_le_one (X : Type*) [MetricSpace X] : hermeticity X ≤ 1 := by
  by_cases hnd : (derivedSet (univ : Set X)).Nonempty
  · obtain ⟨x, hx⟩ := hnd
    rw [hermeticity_eq_sInf_of_nonempty ⟨x, hx⟩]
    refine (csInf_le ⟨0, forall_mem_image.2 fun y _ ↦ pointwiseHermeticity_nonneg X y⟩
      (mem_image_of_mem _ hx)).trans (pointwiseHermeticity_le_one X x)
  · rw [Set.not_nonempty_iff_eq_empty] at hnd
    rw [hermeticity_eq_one_of_derivedSet_eq_empty hnd]

/-- When `X^d` is nonempty, `H(X) ≤ 1`. -/
theorem hermeticity_le_one_of_nonempty_derivedSet {X : Type*} [MetricSpace X]
    (_hnd : (derivedSet (univ : Set X)).Nonempty) :
    hermeticity X ≤ 1 :=
  hermeticity_le_one X

/-- For every non-isolated point `x ∈ X^d`, `H(X) ≤ H(X, x)`. -/
theorem hermeticity_le_pointwiseHermeticity {X : Type*} [MetricSpace X] {x : X}
    (hx : x ∈ derivedSet (univ : Set X)) :
    hermeticity X ≤ pointwiseHermeticity X x := by
  rw [hermeticity_eq_sInf_of_nonempty ⟨x, hx⟩]
  exact csInf_le ⟨0, forall_mem_image.2 fun y _ ↦ pointwiseHermeticity_nonneg X y⟩
    (mem_image_of_mem _ hx)

/-! ### Duality between shell porosity and hermeticity (Proposition 6.1) -/

private def shellWidthSet {X : Type*} [MetricSpace X] (x : X) (r : ℝ) : Set ℝ :=
  {h : ℝ | 0 ≤ h ∧ h ≤ r ∧ ∃ t : ℝ, 0 ≤ t ∧ t ≤ r - h ∧ openShell x t (t + h) = ∅}

private def outerShellWidthSet {X : Type*} [MetricSpace X] (x : X) (r : ℝ) : Set ℝ :=
  {h : ℝ | 0 ≤ h ∧ h ≤ r ∧ openShell x (r - h) r = ∅}

private lemma outerShellWidthSet_subset_shellWidthSet {X : Type*} [MetricSpace X]
    (x : X) (r : ℝ) :
    outerShellWidthSet x r ⊆ shellWidthSet x r := by
  rintro h ⟨hh0, hhr, hemp⟩
  refine ⟨hh0, hhr, r - h, sub_nonneg.2 hhr, le_rfl, ?_⟩
  rwa [sub_add_cancel]

private lemma zero_mem_outerShellWidthSet {X : Type*} [MetricSpace X]
    (x : X) {r : ℝ} (hr : 0 < r) :
    (0 : ℝ) ∈ outerShellWidthSet x r := by
  refine ⟨le_rfl, hr.le, ?_⟩
  rw [sub_zero, openShell_def, Set.sdiff_eq_empty]
  exact subset_closure

private lemma shellWidthSet_bddAbove {X : Type*} [MetricSpace X] (x : X) (r : ℝ) :
    BddAbove (shellWidthSet x r) :=
  ⟨r, fun _ hh ↦ hh.2.1⟩

private lemma sSup_outerShellWidthSet_eq {X : Type*} [MetricSpace X]
    (x : X) {r : ℝ} (hr : 0 < r) :
    sSup (outerShellWidthSet x r) = r - sSup ((fun u ↦ dist u x) '' Metric.ball x r) := by
  set d := sSup ((fun u ↦ dist u x) '' Metric.ball x r)
  have hd0 : 0 ≤ d := sSup_dist_ball_nonneg x hr
  have hdr : d ≤ r := sSup_dist_ball_le x hr
  have hne : (outerShellWidthSet x r).Nonempty := ⟨0, zero_mem_outerShellWidthSet x hr⟩
  have hbdd : BddAbove (outerShellWidthSet x r) :=
    (shellWidthSet_bddAbove x r).mono (outerShellWidthSet_subset_shellWidthSet x r)
  refine le_antisymm ?_ ?_
  · refine csSup_le hne ?_
    rintro h ⟨_, _, hemp⟩
    have hd_le : d ≤ r - h := by
      refine csSup_le (dist_image_ball_nonempty x hr) ?_
      rintro _ ⟨u, hu, rfl⟩
      have hu_cl : u ∈ closure (Metric.ball x (r - h)) := by
        by_contra hu_not
        have hu_shell : u ∈ openShell x (r - h) r :=
          mem_openShell.2 ⟨Metric.mem_ball.1 hu, hu_not⟩
        rw [hemp] at hu_shell
        exact hu_shell
      exact Metric.mem_closedBall.1 (Metric.closure_ball_subset_closedBall hu_cl)
    linarith
  · by_contra hlt
    push Not at hlt
    have h0_le_sup : 0 ≤ sSup (outerShellWidthSet x r) :=
      le_csSup hbdd (zero_mem_outerShellWidthSet x hr)
    set h : ℝ := (sSup (outerShellWidthSet x r) + (r - d)) / 2
    have hh_eq : h = (sSup (outerShellWidthSet x r) + (r - d)) / 2 := rfl
    have hh0 : 0 ≤ h := by dsimp [h]; linarith
    have hh_lt : h < r - d := by dsimp [h]; linarith
    have hhr : h ≤ r := by linarith
    have hh_mem : h ∈ outerShellWidthSet x r := by
      refine ⟨hh0, hhr, ?_⟩
      rw [openShell_def, Set.sdiff_eq_empty]
      intro u hu
      have hud : dist u x ≤ d := le_csSup (dist_image_ball_bddAbove x r) ⟨u, hu, rfl⟩
      exact subset_closure (Metric.mem_ball.2 (by linarith))
    have hh_le_sup : h ≤ sSup (outerShellWidthSet x r) := le_csSup hbdd hh_mem
    linarith [hh_eq]

/-- Proposition 6.1 (part 1): at every point `x ∈ X`, `p^s(X, x) = 1 - H(X, x)`. -/
theorem shellPorosity_eq_one_sub_pointwiseHermeticity (X : Type*) [MetricSpace X] (x : X) :
    shellPorosity X x = 1 - pointwiseHermeticity X x := by
  let f : ℝ → ℝ := fun r ↦ (sSup ((fun u ↦ dist u x) '' Metric.ball x r)) / r
  let g : ℝ → ℝ := fun r ↦ sSup (shellWidthSet x r) / r
  have hf_bdd_below : IsBoundedUnder (· ≥ ·) (𝓝[>] (0 : ℝ)) f := by
    refine ⟨0, eventually_map.2 ?_⟩
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    exact div_nonneg (sSup_dist_ball_nonneg x hr) hr.le
  have hf_bdd_above : IsBoundedUnder (· ≤ ·) (𝓝[>] (0 : ℝ)) f := by
    refine ⟨1, eventually_map.2 ?_⟩
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    exact div_le_one_of_le₀ (sSup_dist_ball_le x hr) hr.le
  have hq_eq : 1 - pointwiseHermeticity X x = limsup (fun r : ℝ ↦ 1 - f r) (𝓝[>] 0) := by
    rw [pointwiseHermeticity_def]
    exact (limsup_const_sub (𝓝[>] (0 : ℝ)) f 1
      hf_bdd_above.isCoboundedUnder_ge hf_bdd_below).symm
  have hev_outer : ∀ᶠ r : ℝ in 𝓝[>] 0, 1 - f r = sSup (outerShellWidthSet x r) / r := by
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    rw [sSup_outerShellWidthSet_eq x hr, sub_div, div_self hr.ne']
  have hq_outer : 1 - pointwiseHermeticity X x =
      limsup (fun r : ℝ ↦ sSup (outerShellWidthSet x r) / r) (𝓝[>] 0) := by
    rw [hq_eq, limsup_congr hev_outer]
  have hg_bdd_below : IsBoundedUnder (· ≥ ·) (𝓝[>] (0 : ℝ)) g := by
    refine ⟨0, eventually_map.2 ?_⟩
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    have h0 : (0 : ℝ) ≤ sSup (shellWidthSet x r) :=
      le_csSup (shellWidthSet_bddAbove x r)
        (outerShellWidthSet_subset_shellWidthSet x r (zero_mem_outerShellWidthSet x hr))
    exact div_nonneg h0 hr.le
  have hg_bdd_above : IsBoundedUnder (· ≤ ·) (𝓝[>] (0 : ℝ)) g := by
    refine ⟨1, eventually_map.2 ?_⟩
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    have h1 : sSup (shellWidthSet x r) ≤ r :=
      csSup_le ⟨0, outerShellWidthSet_subset_shellWidthSet x r (zero_mem_outerShellWidthSet x hr)⟩
        fun _ hh ↦ hh.2.1
    exact div_le_one_of_le₀ h1 hr.le
  have houter_bdd_below : IsBoundedUnder (· ≥ ·) (𝓝[>] (0 : ℝ))
      (fun r : ℝ ↦ sSup (outerShellWidthSet x r) / r) := by
    refine ⟨0, eventually_map.2 ?_⟩
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    have h0 : (0 : ℝ) ≤ sSup (outerShellWidthSet x r) :=
      le_csSup ((shellWidthSet_bddAbove x r).mono
        (outerShellWidthSet_subset_shellWidthSet x r)) (zero_mem_outerShellWidthSet x hr)
    exact div_nonneg h0 hr.le
  have hq_le_p : 1 - pointwiseHermeticity X x ≤ shellPorosity X x := by
    rw [hq_outer, shellPorosity_def]
    refine limsup_le_limsup ?_ houter_bdd_below.isCoboundedUnder_le hg_bdd_above
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    refine div_le_div_of_nonneg_right ?_ hr.le
    exact csSup_le_csSup (shellWidthSet_bddAbove x r) ⟨0, zero_mem_outerShellWidthSet x hr⟩
      (outerShellWidthSet_subset_shellWidthSet x r)
  refine le_antisymm ?_ hq_le_p
  by_contra hlt
  push Not at hlt
  have hq_nonneg : 0 ≤ 1 - pointwiseHermeticity X x :=
    sub_nonneg.2 (pointwiseHermeticity_le_one X x)
  obtain ⟨γ, hqγ, hγp⟩ := exists_between hlt
  have hγ_pos : 0 < γ := hq_nonneg.trans_lt hqγ
  rw [shellPorosity_def] at hγp
  have hfreq : ∃ᶠ r : ℝ in 𝓝[>] 0, γ < g r :=
    frequently_lt_of_lt_limsup hg_bdd_below.isCoboundedUnder_le hγp
  have hfreq_outer : ∃ᶠ r₁ : ℝ in 𝓝[>] 0, γ < sSup (outerShellWidthSet x r₁) / r₁ := by
    rw [frequently_iff] at hfreq ⊢
    intro U hU
    obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhdsWithin_iff.1 hU
    have hIoo : Ioo (0 : ℝ) ε ∈ 𝓝[>] 0 := Ioo_mem_nhdsGT hε
    obtain ⟨r, hrIoo, hgr⟩ := hfreq hIoo
    have hr0 : 0 < r := hrIoo.1
    have hγr : γ * r < sSup (shellWidthSet x r) := (lt_div_iff₀ hr0).1 hgr
    obtain ⟨h, hh_mem, hγrh⟩ := exists_lt_of_lt_csSup
      ⟨0, outerShellWidthSet_subset_shellWidthSet x r (zero_mem_outerShellWidthSet x hr0)⟩ hγr
    rcases hh_mem with ⟨_, hhr, t, ht0, htrh, hemp⟩
    have hh_pos : 0 < h := (mul_pos hγ_pos hr0).trans hγrh
    let r₁ : ℝ := t + h
    have hr₁_pos : 0 < r₁ := add_pos_of_nonneg_of_pos ht0 hh_pos
    have hr₁_le_r : r₁ ≤ r := by dsimp [r₁]; linarith
    have hr₁_mem_U : r₁ ∈ U := by
      refine hεU ⟨?_, hr₁_pos⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr₁_pos]
      exact hr₁_le_r.trans_lt hrIoo.2
    have hh_outer : h ∈ outerShellWidthSet x r₁ := by
      refine ⟨hh_pos.le, by dsimp [r₁]; linarith, ?_⟩
      have hsub : r₁ - h = t := add_sub_cancel_right t h
      rwa [hsub]
    have hh_le_sup : h ≤ sSup (outerShellWidthSet x r₁) :=
      le_csSup ((shellWidthSet_bddAbove x r₁).mono
        (outerShellWidthSet_subset_shellWidthSet x r₁)) hh_outer
    have hγ_lt_r₁ : γ < sSup (outerShellWidthSet x r₁) / r₁ := by
      rw [lt_div_iff₀ hr₁_pos]
      calc γ * r₁ ≤ γ * r := mul_le_mul_of_nonneg_left hr₁_le_r hγ_pos.le
        _ < h := hγrh
        _ ≤ sSup (outerShellWidthSet x r₁) := hh_le_sup
    exact ⟨r₁, hr₁_mem_U, hγ_lt_r₁⟩
  have hγ_le_q : γ ≤ 1 - pointwiseHermeticity X x := by
    rw [hq_outer]
    refine le_limsup_of_frequently_le (hfreq_outer.mono fun _ h ↦ h.le) ?_
    refine ⟨1, eventually_map.2 ?_⟩
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    have h1 : sSup (outerShellWidthSet x r) ≤ r :=
      csSup_le ⟨0, zero_mem_outerShellWidthSet x hr⟩ fun _ hh ↦ hh.2.1
    exact div_le_one_of_le₀ h1 hr.le
  exact not_lt_of_ge hγ_le_q hqγ

/-- Proposition 6.1 (part 2): `X` is hermetic if and only if there exists `λ < 1` such that
`p^s(X, x) ≤ λ` for all `x ∈ X^d`. -/
theorem isHermetic_iff_exists_shellPorosity_le {X : Type*} [MetricSpace X] :
    IsHermetic X ↔ ∃ lam < 1, ∀ x ∈ derivedSet (univ : Set X), shellPorosity X x ≤ lam := by
  rw [isHermetic_iff]
  constructor
  · intro hH
    refine ⟨1 - hermeticity X / 2, by linarith, fun x hx ↦ ?_⟩
    rw [shellPorosity_eq_one_sub_pointwiseHermeticity]
    have hxH : hermeticity X ≤ pointwiseHermeticity X x :=
      hermeticity_le_pointwiseHermeticity hx
    linarith
  · rintro ⟨lam, hlam, hpor⟩
    by_cases hnd : (derivedSet (univ : Set X)).Nonempty
    · have himg_ne : (pointwiseHermeticity X '' derivedSet (univ : Set X)).Nonempty :=
        hnd.image _
      have hle : 1 - lam ≤ hermeticity X := by
        rw [hermeticity_eq_sInf_of_nonempty hnd]
        refine le_csInf himg_ne ?_
        rintro _ ⟨x, hx, rfl⟩
        have hx_por := hpor x hx
        rw [shellPorosity_eq_one_sub_pointwiseHermeticity] at hx_por
        linarith
      linarith
    · rw [Set.not_nonempty_iff_eq_empty] at hnd
      rw [hermeticity_eq_one_of_derivedSet_eq_empty hnd]
      exact zero_lt_one

/-! ### Radius of hermeticity and Proposition 6.2 -/

private lemma bigLipBall_dist_eq_ofReal {X : Type*} [MetricSpace X] (x : X) {r : ℝ} (hr : 0 < r) :
    bigLipBall (fun u ↦ dist u x) x r =
      ENNReal.ofReal ((sSup ((fun u ↦ dist u x) '' Metric.ball x r)) / r) := by
  rw [bigLipBall_def]
  have hr_ne : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.2 hr).ne'
  have hiSup_eq :
      (⨆ (u : X) (_ : u ∈ Metric.ball x r), edist (dist u x) (dist x x) / ENNReal.ofReal r) =
        (⨆ (u : X) (_ : u ∈ Metric.ball x r), ENNReal.ofReal (dist u x)) / ENNReal.ofReal r := by
    refine le_antisymm ?_ ?_
    · refine iSup₂_le fun u hu ↦ ?_
      rw [dist_self, edist_dist, Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
      have hle : ENNReal.ofReal (dist u x) ≤
          ⨆ (u : X) (_ : u ∈ Metric.ball x r), ENNReal.ofReal (dist u x) :=
        le_iSup₂_of_le u hu le_rfl
      exact ENNReal.div_le_div_right hle (ENNReal.ofReal r)
    · rw [ENNReal.div_le_iff_le_mul (Or.inl hr_ne) (Or.inl ENNReal.ofReal_ne_top)]
      refine iSup₂_le fun u hu ↦ ?_
      have hterm : ENNReal.ofReal (dist u x) =
          (edist (dist u x) (dist x x) / ENNReal.ofReal r) * ENNReal.ofReal r := by
        rw [dist_self, edist_dist, Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg,
          ENNReal.div_mul_cancel hr_ne ENNReal.ofReal_ne_top]
      rw [hterm]
      exact mul_le_mul_of_nonneg_right (le_iSup₂_of_le u hu le_rfl) zero_le
  rw [hiSup_eq, ENNReal.ofReal_div_of_pos hr]
  congr 1
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun u hu ↦ ?_
    exact ENNReal.ofReal_le_ofReal (le_csSup (dist_image_ball_bddAbove x r) ⟨u, hu, rfl⟩)
  · have htop : (⨆ (u : X) (_ : u ∈ Metric.ball x r), ENNReal.ofReal (dist u x)) ≤
        ENNReal.ofReal r :=
      iSup₂_le fun _ hu ↦ ENNReal.ofReal_le_ofReal (Metric.mem_ball.1 hu).le
    have hne_top : (⨆ (u : X) (_ : u ∈ Metric.ball x r), ENNReal.ofReal (dist u x)) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top htop
    rw [← ENNReal.ofReal_toReal hne_top]
    refine ENNReal.ofReal_le_ofReal ?_
    refine csSup_le (dist_image_ball_nonempty x hr) ?_
    rintro _ ⟨u, hu, rfl⟩
    dsimp only
    rw [← ENNReal.toReal_ofReal (dist_nonneg (x := u) (y := x))]
    exact ENNReal.toReal_mono hne_top (le_iSup₂_of_le u hu le_rfl)

private lemma littleLipDeriv_dist_eq_ofReal {X : Type*} [MetricSpace X] (x : X) :
    littleLipDeriv (fun u ↦ dist u x) x = ENNReal.ofReal (pointwiseHermeticity X x) := by
  let f : ℝ → ℝ := fun r ↦ (sSup ((fun u ↦ dist u x) '' Metric.ball x r)) / r
  have hf_bdd_below : IsBoundedUnder (· ≥ ·) (𝓝[>] (0 : ℝ)) f := by
    refine ⟨0, eventually_map.2 ?_⟩
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    exact div_nonneg (sSup_dist_ball_nonneg x hr) hr.le
  have hf_bdd_above : IsBoundedUnder (· ≤ ·) (𝓝[>] (0 : ℝ)) f := by
    refine ⟨1, eventually_map.2 ?_⟩
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    exact div_le_one_of_le₀ (sSup_dist_ball_le x hr) hr.le
  have hcongr : ∀ᶠ r : ℝ in 𝓝[>] 0,
      bigLipBall (fun u ↦ dist u x) x r = ENNReal.ofReal (f r) := by
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    exact bigLipBall_dist_eq_ofReal x hr
  rw [littleLipDeriv_eq_liminf, liminf_congr hcongr, pointwiseHermeticity_def]
  exact (Monotone.map_liminf_of_continuousAt
    (fun _ _ h ↦ ENNReal.ofReal_le_ofReal h) f
    ENNReal.continuous_ofReal.continuousAt
    hf_bdd_above.isCoboundedUnder_ge
    hf_bdd_below).symm

/-- Identification `H(X, x) = lip d_x(x)` for the distance function `d_x(u) = dist u x`. -/
theorem pointwiseHermeticity_eq_toReal_littleLipDeriv_dist (X : Type*) [MetricSpace X] (x : X) :
    pointwiseHermeticity X x = (littleLipDeriv (fun u ↦ dist u x) x).toReal := by
  rw [littleLipDeriv_dist_eq_ofReal x, ENNReal.toReal_ofReal (pointwiseHermeticity_nonneg X x)]

/-- The radius of hermeticity `RH_λ(X, x) = sup {r > 0 : lip_r d_x(x) > λ}` in `ℝ≥0∞`. -/
@[nolint defsWithUnderscore]
def hermeticityRadius (X : Type*) [MetricSpace X] (x : X) (lam : ℝ) : ℝ≥0∞ :=
  ⨆ (r : ℝ) (_ : 0 < r) (_ : ENNReal.ofReal lam < infBigLipBall (fun u ↦ dist u x) x r),
    ENNReal.ofReal r

theorem hermeticityRadius_def (X : Type*) [MetricSpace X] (x : X) (lam : ℝ) :
    hermeticityRadius X x lam =
      ⨆ (r : ℝ) (_ : 0 < r) (_ : ENNReal.ofReal lam < infBigLipBall (fun u ↦ dist u x) x r),
        ENNReal.ofReal r := by
  unfold hermeticityRadius; rfl

/-- For `0 ≤ λ < H(X, x)`, the radius of hermeticity `RH_λ(X, x)` is strictly positive. -/
theorem hermeticityRadius_pos {X : Type*} [MetricSpace X] {x : X} {lam : ℝ} (hlam0 : 0 ≤ lam)
    (hlam : lam < pointwiseHermeticity X x) :
    0 < hermeticityRadius X x lam := by
  have hlt : ENNReal.ofReal lam < littleLipDeriv (fun u ↦ dist u x) x := by
    rw [littleLipDeriv_dist_eq_ofReal x]
    exact (ENNReal.ofReal_lt_ofReal_iff (hlam0.trans_lt hlam)).2 hlam
  rw [littleLipDeriv_eq_iSup_infBigLipBall] at hlt
  obtain ⟨r, h1⟩ := lt_iSup_iff.1 hlt
  obtain ⟨hr0, h2⟩ := lt_iSup_iff.1 h1
  rw [hermeticityRadius_def]
  exact (ENNReal.ofReal_pos.2 hr0).trans_le
    (le_iSup₂_of_le r hr0 (le_iSup_of_le h2 le_rfl))

/-- Proposition 6.2 (part 1): if `0 ≤ λ < H(X, x)` and `0 ≤ r < RH_λ(X, x)`, then there exists
`u ∈ X` with `λ r ≤ dist x u ≤ r`. -/
theorem exists_dist_mem_Icc_of_lt_hermeticityRadius {X : Type*} [MetricSpace X] {x : X}
    {lam r : ℝ} (_hlam0 : 0 ≤ lam) (_hlam : lam < pointwiseHermeticity X x)
    (hr0 : 0 ≤ r) (hr : ENNReal.ofReal r < hermeticityRadius X x lam) :
    ∃ u : X, lam * r ≤ dist x u ∧ dist x u ≤ r := by
  rcases hr0.eq_or_lt with rfl | hr_pos
  · exact ⟨x, by simp, by simp⟩
  · rw [hermeticityRadius_def] at hr
    obtain ⟨R, h1⟩ := lt_iSup_iff.1 hr
    obtain ⟨hR0, h2⟩ := lt_iSup_iff.1 h1
    obtain ⟨hR_inf, hrR_enn⟩ := lt_iSup_iff.1 h2
    have hrR : r < R := (ENNReal.ofReal_lt_ofReal_iff hR0).1 hrR_enn
    have hr_ball : ENNReal.ofReal lam < bigLipBall (fun u ↦ dist u x) x r := by
      refine hR_inf.trans_le ?_
      rw [infBigLipBall_def]
      exact iInf₂_le_of_le r hr_pos (iInf_le_of_le hrR le_rfl)
    rw [bigLipBall_def] at hr_ball
    obtain ⟨u, h3⟩ := lt_iSup_iff.1 hr_ball
    obtain ⟨hu_ball, hquot⟩ := lt_iSup_iff.1 h3
    rw [dist_self, edist_dist, Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg,
      ← ENNReal.ofReal_div_of_pos hr_pos] at hquot
    have hdu_pos : 0 < dist u x := by
      by_contra h0
      have hdu0 : dist u x = 0 := le_antisymm (not_lt.1 h0) dist_nonneg
      simp [hdu0] at hquot
    have hdiv : lam < dist u x / r :=
      (ENNReal.ofReal_lt_ofReal_iff (div_pos hdu_pos hr_pos)).1 hquot
    refine ⟨u, ?_, ?_⟩
    · rw [dist_comm]
      exact ((lt_div_iff₀ hr_pos).1 hdiv).le
    · rw [dist_comm]
      exact (Metric.mem_ball.1 hu_ball).le

private lemma ofReal_le_infBigLipBall_of_forall_exists_dist {X : Type*} [MetricSpace X] {x : X}
    {lam ε : ℝ} (hlam0 : 0 ≤ lam) (_hε : 0 < ε)
    (h : ∀ r : ℝ, 0 ≤ r → r < ε → ∃ u : X, lam * r ≤ dist x u ∧ dist x u ≤ r) :
    ENNReal.ofReal lam ≤ infBigLipBall (fun u ↦ dist u x) x ε := by
  rw [infBigLipBall_def]
  refine le_iInf₂ fun ρ hρ0 ↦ le_iInf fun hρε ↦ ?_
  rw [bigLipBall_dist_eq_ofReal x hρ0]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [le_div_iff₀ hρ0]
  by_contra hnot
  push Not at hnot
  rcases hlam0.eq_or_lt with rfl | hlam_pos
  · linarith [sSup_dist_ball_nonneg x hρ0]
  · set s := sSup ((fun u ↦ dist u x) '' Metric.ball x ρ)
    have hs_lt : s / lam < ρ := (div_lt_iff₀' hlam_pos).2 hnot
    set r : ℝ := (max 0 (s / lam) + ρ) / 2
    have hmax_nonneg : 0 ≤ max 0 (s / lam) := le_max_left _ _
    have hmax_lt_ρ : max 0 (s / lam) < ρ := max_lt hρ0 hs_lt
    have hr0 : 0 ≤ r := by dsimp [r]; linarith
    have hr_lt_ρ : r < ρ := by dsimp [r]; linarith
    obtain ⟨u, hlo, hhi⟩ := h r hr0 (hr_lt_ρ.trans hρε)
    have hu_ball : u ∈ Metric.ball x ρ :=
      Metric.mem_ball.2 (by rw [dist_comm]; exact hhi.trans_lt hr_lt_ρ)
    have hu_le_s : dist u x ≤ s := le_csSup (dist_image_ball_bddAbove x ρ) ⟨u, hu_ball, rfl⟩
    have hslam_lt_r : s / lam < r := by
      have h1 : s / lam ≤ max 0 (s / lam) := le_max_right _ _
      dsimp [r]
      linarith
    have hsr : s < lam * r := (div_lt_iff₀' hlam_pos).1 hslam_lt_r
    rw [dist_comm] at hlo
    linarith

/-- Proposition 6.2 (part 2, hermeticity lower bound): if `0 ≤ λ`, `0 < ε`, and for every
`0 ≤ r < ε` there exists `u ∈ X` with `λ r ≤ dist x u ≤ r`, then `λ ≤ H(X, x)`. -/
theorem le_pointwiseHermeticity {X : Type*} [MetricSpace X] {x : X} {lam ε : ℝ}
    (hlam0 : 0 ≤ lam) (hε : 0 < ε)
    (h : ∀ r : ℝ, 0 ≤ r → r < ε → ∃ u : X, lam * r ≤ dist x u ∧ dist x u ≤ r) :
    lam ≤ pointwiseHermeticity X x := by
  have hinf : ENNReal.ofReal lam ≤ infBigLipBall (fun u ↦ dist u x) x ε :=
    ofReal_le_infBigLipBall_of_forall_exists_dist hlam0 hε h
  have hle : ENNReal.ofReal lam ≤ ENNReal.ofReal (pointwiseHermeticity X x) := by
    rw [← littleLipDeriv_dist_eq_ofReal x, littleLipDeriv_eq_iSup_infBigLipBall]
    exact hinf.trans (le_iSup₂_of_le ε hε le_rfl)
  exact (ENNReal.ofReal_le_ofReal_iff (pointwiseHermeticity_nonneg X x)).1 hle

/-- Proposition 6.2 (part 2, sharp radius bound): under the hypotheses of
`le_pointwiseHermeticity`, for every `0 ≤ λ' < λ`, `ENNReal.ofReal ε ≤ RH_{λ'}(X, x)`. -/
theorem le_hermeticityRadius_of_lt {X : Type*} [MetricSpace X] {x : X} {lam lam' ε : ℝ}
    (hlam0 : 0 ≤ lam) (hε : 0 < ε)
    (h : ∀ r : ℝ, 0 ≤ r → r < ε → ∃ u : X, lam * r ≤ dist x u ∧ dist x u ≤ r)
    (hlam'0 : 0 ≤ lam') (hlam' : lam' < lam) :
    ENNReal.ofReal ε ≤ hermeticityRadius X x lam' := by
  have hinf : ENNReal.ofReal lam ≤ infBigLipBall (fun u ↦ dist u x) x ε :=
    ofReal_le_infBigLipBall_of_forall_exists_dist hlam0 hε h
  have hlt : ENNReal.ofReal lam' < infBigLipBall (fun u ↦ dist u x) x ε :=
    ((ENNReal.ofReal_lt_ofReal_iff (hlam'0.trans_lt hlam')).2 hlam').trans_le hinf
  rw [hermeticityRadius_def]
  exact le_iSup₂_of_le ε hε (le_iSup_of_le hlt le_rfl)

/-- Counterexample to the unrelaxed radius lower bound `RH_λ(X, x) ≥ ε` in Proposition 6.2:
on `M = [0, 1/4] ∪ [1/2, 1] ⊆ ℝ` at `x = 0` with `λ = 1/2` and `ε = 1`, we have `H(M, 0) = 1 > λ`,
the covering condition holds for all `0 ≤ r < 1`, yet `RH_{1/2}(M, 0) ≤ 1/2 < 1`. -/
theorem prop_6_2_counterexample :
    let M : Set ℝ := Icc (0 : ℝ) (1 / 4) ∪ Icc (1 / 2) 1
    let x₀ : M := ⟨0, Or.inl ⟨le_rfl, by norm_num⟩⟩
    pointwiseHermeticity M x₀ = 1 ∧
      (∀ r : ℝ, 0 ≤ r → r < 1 → ∃ u : M, (1 / 2) * r ≤ dist x₀ u ∧ dist x₀ u ≤ r) ∧
      hermeticityRadius M x₀ (1 / 2) ≤ ENNReal.ofReal (1 / 2) := by
  intro M x₀
  have hcov : ∀ r : ℝ, 0 ≤ r → r < 1 → ∃ u : M, (1 / 2) * r ≤ dist x₀ u ∧ dist x₀ u ≤ r := by
    intro r hr0 hr1
    by_cases hr14 : r ≤ 1 / 4
    · refine ⟨⟨r, Or.inl ⟨hr0, hr14⟩⟩, ?_, ?_⟩
      · change (1 / 2) * r ≤ |(0 : ℝ) - r|
        rw [zero_sub, abs_neg, abs_of_nonneg hr0]
        linarith
      · change |(0 : ℝ) - r| ≤ r
        rw [zero_sub, abs_neg, abs_of_nonneg hr0]
    · push Not at hr14
      by_cases hr12 : r ≤ 1 / 2
      · refine ⟨⟨1 / 4, Or.inl ⟨by norm_num, le_rfl⟩⟩, ?_, ?_⟩
        · change (1 / 2) * r ≤ |(0 : ℝ) - 1 / 4|
          norm_num
          linarith
        · change |(0 : ℝ) - 1 / 4| ≤ r
          norm_num
          linarith
      · push Not at hr12
        refine ⟨⟨r, Or.inr ⟨hr12.le, hr1.le⟩⟩, ?_, ?_⟩
        · change (1 / 2) * r ≤ |(0 : ℝ) - r|
          rw [zero_sub, abs_neg, abs_of_nonneg hr0]
          linarith
        · change |(0 : ℝ) - r| ≤ r
          rw [zero_sub, abs_neg, abs_of_nonneg hr0]
  have hH1 : pointwiseHermeticity M x₀ = 1 := by
    refine le_antisymm (pointwiseHermeticity_le_one M x₀) ?_
    refine le_pointwiseHermeticity zero_le_one (by norm_num : (0 : ℝ) < 1 / 4) fun r hr0 hr14 ↦ ?_
    refine ⟨⟨r, Or.inl ⟨hr0, hr14.le⟩⟩, ?_, ?_⟩
    · change 1 * r ≤ |(0 : ℝ) - r|
      rw [zero_sub, abs_neg, abs_of_nonneg hr0, one_mul]
    · change |(0 : ℝ) - r| ≤ r
      rw [zero_sub, abs_neg, abs_of_nonneg hr0]
  refine ⟨hH1, hcov, ?_⟩
  rw [hermeticityRadius_def]
  refine iSup₂_le fun r hr0 ↦ iSup_le fun hinf ↦ ENNReal.ofReal_le_ofReal ?_
  by_contra hr12
  push Not at hr12
  have hhalf_pos : (0 : ℝ) < 1 / 2 := by norm_num
  have hle_ball : infBigLipBall (fun u : M ↦ dist u x₀) x₀ r ≤
      bigLipBall (fun u : M ↦ dist u x₀) x₀ (1 / 2) := by
    rw [infBigLipBall_def]
    exact iInf₂_le_of_le (1 / 2) hhalf_pos (iInf_le_of_le hr12 le_rfl)
  have hball_le : bigLipBall (fun u : M ↦ dist u x₀) x₀ (1 / 2) ≤ ENNReal.ofReal (1 / 2) := by
    rw [bigLipBall_def]
    refine iSup₂_le fun u hu ↦ ?_
    rw [dist_self, edist_dist, Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg,
      ← ENNReal.ofReal_div_of_pos hhalf_pos]
    refine ENNReal.ofReal_le_ofReal ?_
    have hu_lt : |(u : ℝ)| < 1 / 2 := by
      have h := Metric.mem_ball.1 hu
      change |(u : ℝ) - 0| < 1 / 2 at h
      simpa using h
    have hu14 : (u : ℝ) ≤ 1 / 4 := by
      rcases u.2 with ⟨_, h14⟩ | ⟨h12, _⟩
      · exact h14
      · have hnonneg : (0 : ℝ) ≤ u := by linarith
        rw [abs_of_nonneg hnonneg] at hu_lt
        linarith
    have hdist_le : dist u x₀ ≤ 1 / 4 := by
      change |(u : ℝ) - 0| ≤ 1 / 4
      rw [sub_zero]
      rcases u.2 with ⟨h0, h14⟩ | ⟨h12, _⟩
      · rwa [abs_of_nonneg h0]
      · linarith
    linarith
  exact not_lt_of_ge (hle_ball.trans hball_le) hinf

/-! ### Hermeticity of subspaces with `M ⊆ interior (closure M)` (Proposition 6.3) -/

/-- Proposition 6.3 (pointwise form): if `M` is a subset of a nontrivial normed space `E` with
`M ⊆ interior (closure M)`, then `H(M, x) = 1` for every `x ∈ M`. -/
theorem pointwiseHermeticity_subtype_eq_one_of_subset_interior_closure
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    {M : Set E} (hM : M ⊆ interior (closure M)) (x : M) :
    pointwiseHermeticity M x = 1 := by
  refine le_antisymm (pointwiseHermeticity_le_one M x) ?_
  by_contra hlt
  push Not at hlt
  have hx_int : (x : E) ∈ interior (closure M) := hM x.2
  obtain ⟨ε, hε0, hε_ball⟩ := Metric.isOpen_iff.1 isOpen_interior (x : E) hx_int
  obtain ⟨v, hv0⟩ := exists_ne (0 : E)
  let w : E := ‖v‖⁻¹ • v
  have hw_norm : ‖w‖ = 1 := by
    dsimp [w]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hv0)]
  set lam : ℝ := (max 0 (pointwiseHermeticity M x) + 1) / 2
  have hmax_nonneg : 0 ≤ max 0 (pointwiseHermeticity M x) := le_max_left _ _
  have hmax_lt_one : max 0 (pointwiseHermeticity M x) < 1 := max_lt zero_lt_one hlt
  have hpt_le_max : pointwiseHermeticity M x ≤ max 0 (pointwiseHermeticity M x) := le_max_right _ _
  have hlam0 : 0 ≤ lam := by dsimp [lam]; linarith
  have hlam1 : lam < 1 := by dsimp [lam]; linarith
  have hlam_gt : pointwiseHermeticity M x < lam := by dsimp [lam]; linarith
  have hle : lam ≤ pointwiseHermeticity M x := by
    refine le_pointwiseHermeticity hlam0 hε0 fun r hr0 hrε ↦ ?_
    rcases hr0.eq_or_lt with rfl | hr_pos
    · exact ⟨x, by simp, by simp⟩
    · set μ : ℝ := (lam + 1) / 2
      have hlam_μ : lam < μ := by dsimp [μ]; linarith
      have hμ1 : μ < 1 := by dsimp [μ]; linarith
      have hμ0 : 0 < μ := hlam0.trans_lt hlam_μ
      let y : E := (x : E) + (μ * r) • w
      have hy_dist : dist y (x : E) = μ * r := by
        dsimp [y]
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hw_norm, mul_one,
          Real.norm_of_nonneg (mul_nonneg hμ0.le hr0)]
      have hy_cl : y ∈ closure M :=
        interior_subset (hε_ball (Metric.mem_ball.2 (by rw [hy_dist]; nlinarith)))
      let δ : ℝ := min ((μ - lam) * r) ((1 - μ) * r)
      have hδ0 : 0 < δ := lt_min (mul_pos (sub_pos.2 hlam_μ) hr_pos)
        (mul_pos (sub_pos.2 hμ1) hr_pos)
      obtain ⟨z, hzM, hyz⟩ := Metric.mem_closure_iff.1 hy_cl δ hδ0
      refine ⟨⟨z, hzM⟩, ?_, ?_⟩
      · change lam * r ≤ dist (x : E) z
        have htri : dist (x : E) y ≤ dist (x : E) z + dist z y := dist_triangle (x : E) z y
        rw [dist_comm (x : E) y, hy_dist, dist_comm z y] at htri
        have hδ1 : δ ≤ (μ - lam) * r := min_le_left _ _
        linarith
      · change dist (x : E) z ≤ r
        have htri : dist (x : E) z ≤ dist (x : E) y + dist y z := dist_triangle (x : E) y z
        rw [dist_comm (x : E) y, hy_dist] at htri
        have hδ2 : δ ≤ (1 - μ) * r := min_le_right _ _
        linarith
  exact not_lt_of_ge hle hlam_gt

/-- Counterexample showing that `[Nontrivial E]` is necessary for the pointwise claim
`H(M, x) = 1` in Proposition 6.3: in the trivial normed space `E = Fin 0 → ℝ`, the subspace
`M = univ` satisfies `M ⊆ interior (closure M)` and `M.Nonempty`, yet `H(M, 0) = 0 ≠ 1`. -/
theorem prop_6_3_trivial_counterexample :
    let E := Fin 0 → ℝ
    let M : Set E := Set.univ
    let x₀ : M := ⟨0, trivial⟩
    M ⊆ interior (closure M) ∧ M.Nonempty ∧ pointwiseHermeticity M x₀ = 0 := by
  intro E M x₀
  refine ⟨by simp [M], ⟨0, trivial⟩, ?_⟩
  apply pointwiseHermeticity_eq_zero_of_notMem_derivedSet
  intro hxd
  rw [mem_derivedSet_univ_iff] at hxd
  obtain ⟨y, hy⟩ := hxd.nonempty_of_mem self_mem_nhdsWithin
  exact hy (Subsingleton.elim y x₀)

/-- Proposition 6.3 (subspace form): every nonempty subset `M` of a normed space `E`
satisfying `M ⊆ interior (closure M)` is hermetic. -/
theorem isHermetic_subtype_of_subset_interior_closure
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Set E} (hM : M ⊆ interior (closure M)) (hne : M.Nonempty) :
    IsHermetic M := by
  by_cases hnt : Nontrivial E
  · obtain ⟨z₀, hz₀⟩ := hne
    let x₀ : M := ⟨z₀, hz₀⟩
    have hx₀_der : x₀ ∈ derivedSet (univ : Set M) := by
      by_contra hnot
      have h0 := pointwiseHermeticity_eq_zero_of_notMem_derivedSet (X := M) hnot
      have h1 := pointwiseHermeticity_subtype_eq_one_of_subset_interior_closure hM x₀
      linarith
    rw [isHermetic_iff, hermeticity_eq_sInf_of_nonempty ⟨x₀, hx₀_der⟩]
    have himg_ne : (pointwiseHermeticity M '' derivedSet (univ : Set M)).Nonempty :=
      ⟨pointwiseHermeticity M x₀, mem_image_of_mem _ hx₀_der⟩
    have h1_le : 1 ≤ sInf (pointwiseHermeticity M '' derivedSet (univ : Set M)) := by
      refine le_csInf himg_ne ?_
      rintro _ ⟨x, _, rfl⟩
      exact (pointwiseHermeticity_subtype_eq_one_of_subset_interior_closure hM x).ge
    linarith
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have hder : derivedSet (univ : Set M) = ∅ := by
      ext ⟨x, hx⟩
      simp only [mem_empty_iff_false, iff_false]
      intro hxd
      rw [mem_derivedSet_univ_iff] at hxd
      obtain ⟨y, hy⟩ := hxd.nonempty_of_mem self_mem_nhdsWithin
      exact hy (Subsingleton.elim y ⟨x, hx⟩)
    rw [isHermetic_iff, hermeticity_eq_one_of_derivedSet_eq_empty hder]
    exact zero_lt_one

/-- Proposition 6.3 (whole-space form): every normed space `E` is hermetic. -/
theorem isHermetic_normedSpace
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    IsHermetic E := by
  by_cases hnt : Nontrivial E
  · have hsub : (univ : Set E) ⊆ interior (closure (univ : Set E)) := by simp
    have hpt : ∀ x : E, pointwiseHermeticity E x = 1 := by
      intro x
      have h1 := pointwiseHermeticity_subtype_eq_one_of_subset_interior_closure hsub ⟨x, trivial⟩
      have heq : pointwiseHermeticity E x = pointwiseHermeticity (univ : Set E) ⟨x, trivial⟩ := by
        rw [pointwiseHermeticity_def, pointwiseHermeticity_def]
        congr 1
        ext r
        congr 2
        ext d
        simp only [mem_image, Metric.mem_ball]
        constructor
        · rintro ⟨u, hu, rfl⟩
          exact ⟨⟨u, trivial⟩, hu, rfl⟩
        · rintro ⟨⟨u, _⟩, hu, rfl⟩
          exact ⟨u, hu, rfl⟩
      exact heq.trans h1
    have h0_der : (0 : E) ∈ derivedSet (univ : Set E) := by
      by_contra hnot
      have h0 := pointwiseHermeticity_eq_zero_of_notMem_derivedSet (X := E) hnot
      linarith [hpt 0]
    rw [isHermetic_iff, hermeticity_eq_sInf_of_nonempty ⟨0, h0_der⟩]
    have himg_ne : (pointwiseHermeticity E '' derivedSet (univ : Set E)).Nonempty :=
      ⟨pointwiseHermeticity E 0, mem_image_of_mem _ h0_der⟩
    have h1_le : 1 ≤ sInf (pointwiseHermeticity E '' derivedSet (univ : Set E)) := by
      refine le_csInf himg_ne ?_
      rintro _ ⟨x, _, rfl⟩
      exact (hpt x).ge
    linarith
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have hder : derivedSet (univ : Set E) = ∅ := by
      ext x
      simp only [mem_empty_iff_false, iff_false]
      intro hxd
      rw [mem_derivedSet_univ_iff] at hxd
      obtain ⟨y, hy⟩ := hxd.nonempty_of_mem self_mem_nhdsWithin
      exact hy (Subsingleton.elim y x)
    rw [isHermetic_iff, hermeticity_eq_one_of_derivedSet_eq_empty hder]
    exact zero_lt_one

/-! ### Variation of `d(·, S)` on closed balls and Theorem 6.5 -/

/-- Lemma 6.4: if `x ∈ X^d`, `0 < λ < H(X, x)`, `0 < ε < RH_λ(X, x)`, and `S` is maximal
`ε`-separated in `X`, then there exists `u ∈ closedBall x ε` such that
`λ ε / 8 ≤ |d(u, S) - d(x, S)|`. -/
theorem exists_abs_sub_infDist_ge_of_isMaximalEpsilonSeparated {X : Type*} [MetricSpace X]
    {x : X} (_hx : x ∈ derivedSet (univ : Set X)) {lam ε : ℝ}
    (hlam0 : 0 < lam) (hlam : lam < pointwiseHermeticity X x)
    (hε0 : 0 < ε) (hε : ENNReal.ofReal ε < hermeticityRadius X x lam)
    {S : Set X} (hS : IsMaximalEpsilonSeparated ε S) :
    ∃ u ∈ Metric.closedBall x ε, lam * ε / 8 ≤ |Metric.infDist u S - Metric.infDist x S| := by
  rw [isMaximalEpsilonSeparated_iff] at hS
  obtain ⟨hS_sep, hS_max⟩ := hS
  have hdense : ∀ y : X, ∃ s ∈ S, dist y s < ε := by
    rw [← isEpsilonDense_iff,
      ← isMaximalEpsilonSeparated_iff_isEpsilonDense hε0 hS_sep, isMaximalEpsilonSeparated_iff]
    exact ⟨hS_sep, hS_max⟩
  have hS_ne : S.Nonempty := by
    obtain ⟨s₀, hs₀, _⟩ := hdense x
    exact ⟨s₀, hs₀⟩
  let α : ℝ := lam / 8
  have hα0 : 0 < α := by positivity
  have hα_lt : α < 1 / 8 := by
    have hH1 : pointwiseHermeticity X x ≤ 1 := pointwiseHermeticity_le_one X x
    dsimp [α]
    linarith
  by_cases hcase : α * ε ≤ Metric.infDist x S
  · obtain ⟨u, huS, hxu⟩ := hdense x
    refine ⟨u, Metric.mem_closedBall.2 (by rw [dist_comm]; exact hxu.le), ?_⟩
    rw [Metric.infDist_zero_of_mem huS, zero_sub, abs_neg,
      abs_of_nonneg Metric.infDist_nonneg]
    have hmul : lam * ε / 8 = α * ε := by dsimp [α]; ring
    rwa [hmul]
  · push Not at hcase
    obtain ⟨s, hsS, hxs⟩ := (Metric.infDist_lt_iff hS_ne).1 hcase
    let r : ℝ := 3 * ε / 8
    have hr0 : 0 ≤ r := by positivity
    have hr_lt_ε : r < ε := by dsimp [r]; linarith
    have hr_lt_RH : ENNReal.ofReal r < hermeticityRadius X x lam :=
      (ENNReal.ofReal_lt_ofReal_iff hε0).2 hr_lt_ε |>.trans hε
    obtain ⟨u, hlo, hhi⟩ :=
      exists_dist_mem_Icc_of_lt_hermeticityRadius hlam0.le hlam hr0 hr_lt_RH
    have hu_cl : u ∈ Metric.closedBall x ε := by
      rw [Metric.mem_closedBall, dist_comm]
      exact hhi.trans hr_lt_ε.le
    have hus_lt : dist u s < ε / 2 := by
      calc dist u s ≤ dist u x + dist x s := dist_triangle u x s
        _ = dist x u + dist x s := by rw [dist_comm]
        _ < r + α * ε := add_lt_add_of_le_of_lt hhi hxs
        _ < r + (1 / 8) * ε := by gcongr
        _ = ε / 2 := by dsimp [r]; ring
    have hinf_u : Metric.infDist u S = dist u s := by
      refine le_antisymm (Metric.infDist_le_dist_of_mem hsS) ?_
      refine (Metric.le_infDist hS_ne).2 fun t htS ↦ ?_
      by_cases hts : t = s
      · subst hts; exact le_rfl
      · rw [isEpsilonSeparated_iff] at hS_sep
        have hst : ε ≤ dist s t := hS_sep s hsS t htS (Ne.symm hts)
        have htri : dist s t ≤ dist s u + dist u t := dist_triangle s u t
        rw [dist_comm s u] at htri
        linarith
    have hinf_u_ge : 2 * (α * ε) ≤ Metric.infDist u S := by
      have htri : dist x u ≤ dist x s + dist s u := dist_triangle x s u
      rw [dist_comm s u, ← hinf_u] at htri
      have hcalc : lam * r - α * ε = 2 * (α * ε) := by dsimp [α, r]; ring
      linarith
    have hdiff : lam * ε / 8 ≤ Metric.infDist u S - Metric.infDist x S := by
      have hcalc : lam * ε / 8 = α * ε := by dsimp [α]; ring
      linarith
    refine ⟨u, hu_cl, hdiff.trans (le_abs_self _)⟩

private lemma twRemainder_eq_twTerm_add_twRemainder_succ {X : Type*} [MetricSpace X]
    {a b : ℝ} (hb : 0 < b) (hba : b < a)
    {S : ℕ → Set X} (hS : ∀ n : ℕ, IsMaximalEpsilonSeparated (1 / a ^ n) (S n))
    (n : ℕ) (x : X) :
    twRemainder b S n x = twTerm b S n x + twRemainder b S (n + 1) x := by
  have hsum : Summable (fun k : ℕ ↦ twTerm b S (n + k) x) := by
    have ha : 0 < a := hb.trans hba
    have hgeom : Summable (fun k : ℕ ↦ (b / a) ^ (n + k)) := by
      simpa only [Nat.add_comm] using
        (summable_nat_add_iff n).2
          (summable_geometric_of_lt_one (by positivity) ((div_lt_one ha).2 hba))
    refine Summable.of_nonneg_of_le
      (fun k ↦ by rw [twTerm_apply]; exact mul_nonneg (pow_nonneg hb.le _) Metric.infDist_nonneg)
      (fun k ↦ ?_) hgeom
    have hSk := hS (n + k)
    rw [isMaximalEpsilonSeparated_iff] at hSk
    have hdense : IsEpsilonDense (1 / a ^ (n + k)) (S (n + k)) :=
      (isMaximalEpsilonSeparated_iff_isEpsilonDense (by positivity) hSk.1).1
        (isMaximalEpsilonSeparated_iff.2 hSk)
    calc twTerm b S (n + k) x = b ^ (n + k) * Metric.infDist x (S (n + k)) :=
          twTerm_apply b S (n + k) x
      _ ≤ b ^ (n + k) * (1 / a ^ (n + k)) :=
          mul_le_mul_of_nonneg_left (infDist_lt_of_isEpsilonDense hdense x).le
            (pow_nonneg hb.le _)
      _ = (b / a) ^ (n + k) := by rw [div_pow, mul_one_div]
  rw [twRemainder_apply, hsum.tsum_eq_zero_add, add_zero, twRemainder_apply]
  congr 1
  refine tsum_congr fun k ↦ ?_
  simp only [Nat.add_left_comm, Nat.add_comm]

/-- Theorem 6.5: let `X` be a hermetic metric space and `1 < b < a` satisfy
`2b / (a - b) + 1 / (b - 1) < H(X) / 8`. Then `lip f(x) = ⊤` for every Takagi–van der Waerden
function `f` of type `(a, b)` and every non-isolated point `x ∈ X^d`. -/
theorem littleLipDeriv_eq_top_of_isTWFunction {X : Type*} [MetricSpace X]
    {a b : ℝ} (_hX : IsHermetic X) (hb : 1 < b) (hba : b < a)
    (hineq : 2 * b / (a - b) + 1 / (b - 1) < hermeticity X / 8)
    {f : X → ℝ} (hf : IsTWFunction a b f) {x : X} (hx : x ∈ derivedSet (univ : Set X)) :
    littleLipDeriv f x = ⊤ := by
  have hb0 : 0 < b := zero_lt_one.trans hb
  have ha0 : 0 < a := hb0.trans hba
  have ha1 : 1 < a := hb.trans hba
  have hab : 0 < a - b := sub_pos.2 hba
  have hb1 : 0 < b - 1 := sub_pos.2 hb
  let c : ℝ := 2 * b / (a - b) + 1 / (b - 1)
  have hc0 : 0 < c := by positivity
  let lam : ℝ := (8 * c + hermeticity X) / 2
  have hlam0 : 0 < lam := by dsimp [lam]; linarith
  have hlam_H : lam < hermeticity X := by dsimp [lam]; linarith
  let γ : ℝ := lam / 8 - c
  have hγ0 : 0 < γ := by dsimp [γ, lam]; linarith
  have hlam_pt : lam < pointwiseHermeticity X x :=
    hlam_H.trans_le (hermeticity_le_pointwiseHermeticity hx)
  have hRH_pos : 0 < hermeticityRadius X x lam := hermeticityRadius_pos hlam0.le hlam_pt
  let δ_enn : ℝ≥0∞ := min (ENNReal.ofReal 1) (hermeticityRadius X x lam)
  have hδ_enn_pos : 0 < δ_enn := lt_min (ENNReal.ofReal_pos.2 zero_lt_one) hRH_pos
  have hδ_enn_ne_top : δ_enn ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_left _ _)
  let δ : ℝ := δ_enn.toReal
  have hδ0 : 0 < δ := ENNReal.toReal_pos hδ_enn_pos.ne' hδ_enn_ne_top
  have hδ_ofReal : ENNReal.ofReal δ = δ_enn := ENNReal.ofReal_toReal hδ_enn_ne_top
  have hδ_le_one : δ ≤ 1 := by
    have h1 : ENNReal.ofReal δ ≤ ENNReal.ofReal 1 := hδ_ofReal ▸ min_le_left _ _
    exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).1 h1
  have hδ_le_RH : ENNReal.ofReal δ ≤ hermeticityRadius X x lam :=
    hδ_ofReal ▸ min_le_right _ _
  rw [isTWFunction_iff] at hf
  obtain ⟨S, hS_max, hf_eq⟩ := hf
  have hpow_tendsto : Tendsto (fun n : ℕ ↦ (1 : ℝ) / a ^ n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt ha1)
  have hball_step : ∀ ρ : ℝ, 0 < ρ → ρ < δ →
      ∃ n : ℕ, 1 / a ^ n ≤ ρ / 2 ∧
        ENNReal.ofReal ((γ / (2 * a)) * b ^ n) ≤ bigLipBall f x ρ := by
    intro ρ hρ0 hρδ
    let r : ℝ := ρ / 2
    have hr0 : 0 < r := half_pos hρ0
    have hrδ : r < δ := by dsimp [r]; linarith
    have hex_n : ∃ n : ℕ, 1 / a ^ n ≤ r := by
      obtain ⟨n, hn⟩ := ((tendsto_order.1 hpow_tendsto).2 r hr0).exists
      exact ⟨n, hn.le⟩
    classical
    let n : ℕ := Nat.find hex_n
    have hn_le : 1 / a ^ n ≤ r := Nat.find_spec hex_n
    have hn_ne_zero : n ≠ 0 := by
      intro hn0
      have h1 : (1 : ℝ) ≤ r := by simpa [hn0] using hn_le
      linarith
    have hn_pos : 1 ≤ n := Nat.one_le_iff_ne_zero.2 hn_ne_zero
    have hn_prev : r < 1 / a ^ (n - 1) :=
      not_le.1 (Nat.find_min hex_n (Nat.sub_lt hn_pos zero_lt_one))
    let ε : ℝ := 1 / a ^ n
    have hε0 : 0 < ε := by positivity
    have hε_lt_RH : ENNReal.ofReal ε < hermeticityRadius X x lam :=
      ((ENNReal.ofReal_lt_ofReal_iff hδ0).2 (hn_le.trans_lt hrδ)).trans_le hδ_le_RH
    obtain ⟨u, hu_cl, hinf_diff⟩ :=
      exists_abs_sub_infDist_ge_of_isMaximalEpsilonSeparated hx hlam0 hlam_pt hε0 hε_lt_RH
        (hS_max n)
    have hdux_le_ε : dist u x ≤ ε := Metric.mem_closedBall.1 hu_cl
    have hu_ball : u ∈ Metric.ball x ρ := by
      rw [Metric.mem_ball]
      have : r < ρ := half_lt_self hρ0
      linarith
    have hdecomp : f u - f x =
        b ^ n * (Metric.infDist u (S n) - Metric.infDist x (S n)) +
          (twPartialSum b S n u - twPartialSum b S n x) +
          (twRemainder b S (n + 1) u - twRemainder b S (n + 1) x) := by
      rw [hf_eq u, hf_eq x,
        twFunction_eq_twPartialSum_add_twRemainder hb0 hba hS_max n u,
        twFunction_eq_twPartialSum_add_twRemainder hb0 hba hS_max n x,
        twRemainder_eq_twTerm_add_twRemainder_succ hb0 hba hS_max n u,
        twRemainder_eq_twTerm_add_twRemainder_succ hb0 hba hS_max n x,
        twTerm_apply, twTerm_apply]
      ring
    have hmain : (lam / 8) * b ^ n * ε ≤
        |b ^ n * (Metric.infDist u (S n) - Metric.infDist x (S n))| := by
      rw [abs_mul, abs_of_nonneg (pow_nonneg hb0.le n)]
      have hcalc : (lam / 8) * b ^ n * ε = b ^ n * (lam * ε / 8) := by ring
      rw [hcalc]
      exact mul_le_mul_of_nonneg_left hinf_diff (pow_nonneg hb0.le n)
    have hpart : |twPartialSum b S n u - twPartialSum b S n x| ≤ (1 / (b - 1)) * b ^ n * ε := by
      have hlip := (lipschitzWith_twPartialSum hb S n).dist_le_mul u x
      rw [Real.dist_eq] at hlip
      calc |twPartialSum b S n u - twPartialSum b S n x|
          ≤ (b ^ n / (b - 1)) * dist u x := hlip
        _ ≤ (b ^ n / (b - 1)) * ε := mul_le_mul_of_nonneg_left hdux_le_ε (by positivity)
        _ = (1 / (b - 1)) * b ^ n * ε := by ring
    have hrem : |twRemainder b S (n + 1) u - twRemainder b S (n + 1) x| ≤
        (2 * b / (a - b)) * b ^ n * ε := by
      have hu_nonneg : 0 ≤ twRemainder b S (n + 1) u :=
        twRemainder_nonneg hb0 hba hS_max (n + 1) u
      have hx_nonneg : 0 ≤ twRemainder b S (n + 1) x :=
        twRemainder_nonneg hb0 hba hS_max (n + 1) x
      have hu_le : twRemainder b S (n + 1) u ≤ b ^ (n + 1) / ((a - b) * a ^ n) := by
        simpa using twRemainder_le_of_pos hb0 hba hS_max (Nat.le_add_left 1 n) u
      have hx_le : twRemainder b S (n + 1) x ≤ b ^ (n + 1) / ((a - b) * a ^ n) := by
        simpa using twRemainder_le_of_pos hb0 hba hS_max (Nat.le_add_left 1 n) x
      have habs_le : |twRemainder b S (n + 1) u - twRemainder b S (n + 1) x| ≤
          twRemainder b S (n + 1) u + twRemainder b S (n + 1) x := by
        rw [abs_le]
        constructor <;> linarith
      refine habs_le.trans ?_
      have hcalc : b ^ (n + 1) / ((a - b) * a ^ n) + b ^ (n + 1) / ((a - b) * a ^ n) =
          (2 * b / (a - b)) * b ^ n * ε := by
        dsimp [ε]
        rw [pow_succ']
        field_simp
        ring
      linarith
    have habs_f : γ * b ^ n * ε ≤ |f u - f x| := by
      set A := b ^ n * (Metric.infDist u (S n) - Metric.infDist x (S n))
      set B := twPartialSum b S n u - twPartialSum b S n x
      set C := twRemainder b S (n + 1) u - twRemainder b S (n + 1) x
      have htri1 : |A| - |B| ≤ |A + B| := abs_sub_abs_le_abs_add A B
      have htri2 : |A + B| - |C| ≤ |A + B + C| := abs_sub_abs_le_abs_add (A + B) C
      have hγ_eq : γ * b ^ n * ε =
          (lam / 8) * b ^ n * ε - (1 / (b - 1)) * b ^ n * ε - (2 * b / (a - b)) * b ^ n * ε := by
        dsimp [γ, c]
        ring
      rw [hdecomp, hγ_eq]
      linarith
    have hε_ge : (1 / a) * r ≤ ε := by
      have hpow_n : a ^ n = a * a ^ (n - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hn_pos, pow_succ']
      have hε_eq : ε = (1 / a) * (1 / a ^ (n - 1)) := by
        dsimp [ε]
        rw [hpow_n]
        field_simp
      rw [hε_eq]
      exact mul_le_mul_of_nonneg_left hn_prev.le (by positivity)
    have hquot : (γ / (2 * a)) * b ^ n ≤ |f u - f x| / ρ := by
      rw [le_div_iff₀ hρ0]
      calc (γ / (2 * a)) * b ^ n * ρ
          = γ * b ^ n * ((1 / a) * r) := by dsimp [r]; ring
        _ ≤ γ * b ^ n * ε := mul_le_mul_of_nonneg_left hε_ge (by positivity)
        _ ≤ |f u - f x| := habs_f
    refine ⟨n, hn_le, ?_⟩
    rw [bigLipBall_def]
    refine le_trans ?_ (le_iSup₂_of_le u hu_ball le_rfl)
    rw [edist_dist, Real.dist_eq, ← ENNReal.ofReal_div_of_pos hρ0]
    exact ENNReal.ofReal_le_ofReal hquot
  rw [littleLipDeriv_eq_liminf]
  refine ENNReal.eq_top_of_forall_nnreal_le fun M ↦ ?_
  have hα_pos : 0 < γ / (2 * a) := by positivity
  have htend_top : Tendsto (fun n : ℕ ↦ (γ / (2 * a)) * b ^ n) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hb).const_mul_atTop hα_pos
  obtain ⟨N, hN⟩ := eventually_atTop.1 (tendsto_atTop.1 htend_top (M : ℝ))
  let δ₁ : ℝ := min δ (1 / a ^ N)
  have hδ₁0 : 0 < δ₁ := lt_min hδ0 (by positivity)
  refine le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [Ioo_mem_nhdsGT hδ₁0] with ρ hρ
  obtain ⟨hρ0, hρδ₁⟩ := hρ
  have hρδ : ρ < δ := hρδ₁.trans_le (min_le_left _ _)
  obtain ⟨n, hn_le, hball_ge⟩ := hball_step ρ hρ0 hρδ
  have hρ_half : ρ / 2 < ρ := half_lt_self hρ0
  have hpow_lt : 1 / a ^ n < 1 / a ^ N :=
    hn_le.trans_lt (hρ_half.trans (hρδ₁.trans_le (min_le_right _ _)))
  have hpow_gt : a ^ N < a ^ n := (one_div_lt_one_div (pow_pos ha0 n) (pow_pos ha0 N)).1 hpow_lt
  have hNn : N ≤ n := le_of_lt ((pow_lt_pow_iff_right₀ ha1).1 hpow_gt)
  have hM_le : (M : ℝ≥0∞) ≤ ENNReal.ofReal ((γ / (2 * a)) * b ^ n) := by
    simpa using ENNReal.ofReal_le_ofReal (hN n hNn)
  exact hM_le.trans hball_ge

end Papers.arxiv_2406_05684
