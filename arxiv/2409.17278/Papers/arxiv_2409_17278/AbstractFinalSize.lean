module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joan Ponce, Horst R. Thieme, "A
   Kermack--McKendrick type epidemic model with double threshold phenomenon (and a possible
   application to Covid-19)", arXiv:2409.17278 (v1), https://arxiv.org/abs/2409.17278v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_17278.Defs
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.LeftRight
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Abstract Final-Size Equation, Jump Equivalences, and Convexity Inheritance

This module formalizes the abstract final-size theory of Joan Ponce and Horst R. Thieme,
*"A Kermack--McKendrick type epidemic model with double threshold phenomenon (and a possible
application to Covid-19)"* (`arXiv:2409.17278v1`), under standard Lean axioms.

## Main declarations

- `F_nonneg_of_nonneg`, `le_kernelLimit`, `kernelLimit_nonneg`, `tendsto_kernelLimit`:
  positivity, supremum bound, and asymptotic limit $F(\infty)$ of $F$.
- `finalSizeIter_zero_at_zero`, `le_finalSizeIter`, `finalSizeIter_nonneg`,
  `finalSizeIter_mono_nat`, `finalSizeIter_mono_x`, `finalSizeIter_le_add_kernelLimit`,
  `tendsto_finalSizeIter`, `finalSizeCurve_eq`: monotone recursion $z_n(x)$ and fixed-point limit
  $z(x) = F(z(x)) + x$.
- `finalSizeCurve_le_of_fixedPoint`, `isLeast_finalSizeCurve`,
  `continuousWithinAt_finalSizeCurve_Iic`, `continuousWithinAt_finalSizeCurve_Icc`,
  `finalSizeCurve_eq_self_iff`, `monotoneOn_finalSizeCurve_sub_id`,
  `strictMonoOn_finalSizeCurve`, `tendsto_finalSizeCurve_atTop`,
  `tendsto_finalSizeCurve_sub_id_atTop`, `minimal_sol_app`: minimal nonnegative solution,
  left-continuity, strict monotonicity, and asymptotic excess $z(x) - x \to F(\infty)$.
- `excessMap_finalSizeCurve`, `isLeast_preimage_excessMap`, `Ici_subset_image_excessMap`,
  `tendsto_excessMap_atTop`, `finalSizeCurve_equivalences`,
  `jump_iff_not_strictMonoOn_excessMap`, `finalSizeCurve_comp_excessMap`,
  `invOn_finalSizeCurve_excessMap`: right-inverse properties of $E(y) = y - F(y)$ and jump
  characterization.
- `convexOn_finalSizeCurve_Ico`, `concaveOn_finalSizeCurve_Ico`, `convexOn_finalSizeCurve_Ici`,
  `concaveOn_finalSizeCurve_Ici`, `convexOn_finalSizeCurve_Icc`, `concaveOn_finalSizeCurve_Icc`,
  `measureKernel`, `minimal_sol_measureKernel`: convexity/concavity inheritance and finite-measure
  resistance kernels.

## Source correspondence

- `main.tex`, Section `sec:abst-fin-size`:
  `(eq:final-size-function)`, `(eq:measure)`,
  `(eq:recurs-functions-app)`--`(eq:recursion-limit-equation-app)`, `re:minimal-sol-app`,
  `re:right-inverse`, `re:equivalences`, `re:jump-equiv`, and `re:convex-inherit`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_17278

open Filter MeasureTheory Set Topology

/-! ### Kernel positivity and asymptotic limit -/

/-- A kernel $F$ with $F(0) = 0$ that is monotone on $[0, \infty)$ is nonnegative there. -/
theorem F_nonneg_of_nonneg {F : ℝ → ℝ} (hF_mono : MonotoneOn F (Ici 0)) (hF0 : F 0 = 0)
    {y : ℝ} (hy : 0 ≤ y) : 0 ≤ F y := by
  rw [← hF0]; exact hF_mono (le_rfl : (0 : ℝ) ∈ Ici 0) hy hy

/-- Every value of a bounded-above kernel $F$ on $[0, \infty)$ is at most `kernelLimit F`. -/
theorem le_kernelLimit {F : ℝ → ℝ} (hF_bdd : BddAbove (F '' Ici 0)) {y : ℝ} (hy : 0 ≤ y) :
    F y ≤ kernelLimit F := by
  rw [kernelLimit_def]; exact le_csSup hF_bdd ⟨y, hy, rfl⟩

/-- If $F$ is bounded above on $[0, \infty)$ and $F(0) = 0$, then $0 \le F(\infty)$. -/
theorem kernelLimit_nonneg {F : ℝ → ℝ} (hF_bdd : BddAbove (F '' Ici 0)) (hF0 : F 0 = 0) :
    0 ≤ kernelLimit F := by
  simpa [hF0] using le_kernelLimit hF_bdd (le_refl (0 : ℝ))

/-- An increasing, bounded-above kernel $F$ on $[0, \infty)$ tends to `kernelLimit F` at
$+\infty$. -/
theorem tendsto_kernelLimit {F : ℝ → ℝ} (hF_mono : MonotoneOn F (Ici 0))
    (hF_bdd : BddAbove (F '' Ici 0)) : Tendsto F atTop (𝓝 (kernelLimit F)) := by
  rw [kernelLimit_def, tendsto_order]
  have hne : (F '' Ici (0 : ℝ)).Nonempty := ⟨F 0, 0, le_rfl, rfl⟩
  refine ⟨fun l hl ↦ ?_, fun u hu ↦ ?_⟩
  · obtain ⟨_, ⟨y₀, hy₀, rfl⟩, hly₀⟩ := exists_lt_of_lt_csSup hne hl
    filter_upwards [Ici_mem_atTop y₀] with y hy using hly₀.trans_le (hF_mono hy₀ (hy₀.trans hy) hy)
  · filter_upwards [Ici_mem_atTop (0 : ℝ)] with y hy
    exact (le_csSup hF_bdd ⟨y, hy, rfl⟩).trans_lt hu

/-! ### Monotone recursion and pointwise convergence -/

/-- Every recursive approximant $z_n(x)$ vanishes at $x = 0$ when $F(0) = 0$. -/
theorem finalSizeIter_zero_at_zero {F : ℝ → ℝ} (hF0 : F 0 = 0) (n : ℕ) :
    finalSizeIter F n 0 = 0 := by
  induction n with | zero => simp | succ _ ih => simp [ih, hF0]

/-- Each recursive approximant $z_n(x)$ dominates $x$ for $x \ge 0$. -/
theorem le_finalSizeIter {F : ℝ → ℝ} (hF_mono : MonotoneOn F (Ici 0)) (hF0 : F 0 = 0) (n : ℕ)
    {x : ℝ} (hx : 0 ≤ x) : x ≤ finalSizeIter F n x := by
  induction n with
  | zero => simp
  | succ _ ih => rw [finalSizeIter_succ]; linarith [F_nonneg_of_nonneg hF_mono hF0 (hx.trans ih)]

/-- Each recursive approximant $z_n(x)$ is nonnegative for $x \ge 0$. -/
theorem finalSizeIter_nonneg {F : ℝ → ℝ} (hF_mono : MonotoneOn F (Ici 0)) (hF0 : F 0 = 0)
    (n : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ finalSizeIter F n x := by
  exact hx.trans (le_finalSizeIter hF_mono hF0 n hx)

/-- For fixed $x \ge 0$, the recursion $n \mapsto z_n(x)$ is monotone increasing in $n$. -/
theorem finalSizeIter_mono_nat {F : ℝ → ℝ} (hF_mono : MonotoneOn F (Ici 0)) (hF0 : F 0 = 0)
    {x : ℝ} (hx : 0 ≤ x) : Monotone (fun n ↦ finalSizeIter F n x) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  induction n with
  | zero => simpa using le_finalSizeIter hF_mono hF0 1 hx
  | succ k ih =>
    rw [finalSizeIter_succ, finalSizeIter_succ]
    linarith [hF_mono (finalSizeIter_nonneg hF_mono hF0 k hx)
      (finalSizeIter_nonneg hF_mono hF0 (k + 1) hx) ih]

/-- For each $n \in \mathbb{N}$, the approximant $x \mapsto z_n(x)$ is monotone on $[0, \infty)$. -/
theorem finalSizeIter_mono_x {F : ℝ → ℝ} (hF_mono : MonotoneOn F (Ici 0)) (hF0 : F 0 = 0)
    (n : ℕ) : MonotoneOn (finalSizeIter F n) (Ici 0) := by
  induction n with
  | zero => intro _ _ _ _ hle; simpa using hle
  | succ k ih =>
    intro x₁ hx₁ x₂ hx₂ hle; rw [finalSizeIter_succ, finalSizeIter_succ]
    linarith [hF_mono (finalSizeIter_nonneg hF_mono hF0 k hx₁)
      (finalSizeIter_nonneg hF_mono hF0 k hx₂) (ih hx₁ hx₂ hle)]

/-- For $x \ge 0$, every iterate $z_n(x)$ is bounded above by $F(\infty) + x$. -/
theorem finalSizeIter_le_add_kernelLimit {F : ℝ → ℝ} (hF_mono : MonotoneOn F (Ici 0))
    (hF_bdd : BddAbove (F '' Ici 0)) (hF0 : F 0 = 0) (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    finalSizeIter F n x ≤ kernelLimit F + x := by
  cases n with
  | zero => rw [finalSizeIter_zero]; linarith [kernelLimit_nonneg hF_bdd hF0]
  | succ k =>
    rw [finalSizeIter_succ]
    linarith [le_kernelLimit hF_bdd (finalSizeIter_nonneg hF_mono hF0 k hx)]

/-- For $x \ge 0$, the sequence $(z_n(x))_{n \in \mathbb{N}}$ is bounded above. -/
theorem bddAbove_range_finalSizeIter {F : ℝ → ℝ} (hF_mono : MonotoneOn F (Ici 0))
    (hF_bdd : BddAbove (F '' Ici 0)) (hF0 : F 0 = 0) {x : ℝ} (hx : 0 ≤ x) :
    BddAbove (range fun n ↦ finalSizeIter F n x) := by
  exact ⟨kernelLimit F + x, by rintro _ ⟨n, rfl⟩; exact
    finalSizeIter_le_add_kernelLimit hF_mono hF_bdd hF0 n hx⟩

private lemma finalSizeIter_le_finalSizeCurve {F : ℝ → ℝ} (hF_mono : MonotoneOn F (Ici 0))
    (hF_bdd : BddAbove (F '' Ici 0)) (hF0 : F 0 = 0) (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    finalSizeIter F n x ≤ finalSizeCurve F x := by
  rw [finalSizeCurve_apply]; exact le_ciSup (bddAbove_range_finalSizeIter hF_mono hF_bdd hF0 hx) n

/-- For $x \ge 0$, $z_n(x)$ converges to `finalSizeCurve F x` as $n \to \infty$. -/
theorem tendsto_finalSizeIter {F : ℝ → ℝ} (hF_mono : MonotoneOn F (Ici 0))
    (hF_bdd : BddAbove (F '' Ici 0)) (hF0 : F 0 = 0) {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun n ↦ finalSizeIter F n x) atTop (𝓝 (finalSizeCurve F x)) := by
  rw [finalSizeCurve_apply]
  exact tendsto_atTop_ciSup (finalSizeIter_mono_nat hF_mono hF0 hx)
    (bddAbove_range_finalSizeIter hF_mono hF_bdd hF0 hx)

/-- The final-size curve satisfies $z(0) = 0$ when $F(0) = 0$. -/
theorem finalSizeCurve_zero {F : ℝ → ℝ} (hF0 : F 0 = 0) : finalSizeCurve F 0 = 0 := by
  rw [finalSizeCurve_apply]; simp [finalSizeIter_zero_at_zero hF0]

/-- For $x \ge 0$, the final-size curve satisfies $x \le z(x)$. -/
theorem le_finalSizeCurve {F : ℝ → ℝ} (hF_mono : MonotoneOn F (Ici 0))
    (hF_bdd : BddAbove (F '' Ici 0)) (hF0 : F 0 = 0) {x : ℝ} (hx : 0 ≤ x) :
    x ≤ finalSizeCurve F x := by
  simpa using finalSizeIter_le_finalSizeCurve hF_mono hF_bdd hF0 0 hx

/-- For $x \ge 0$, the final-size curve value $z(x)$ is nonnegative. -/
theorem finalSizeCurve_nonneg {F : ℝ → ℝ} (hF_mono : MonotoneOn F (Ici 0))
    (hF_bdd : BddAbove (F '' Ici 0)) (hF0 : F 0 = 0) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ finalSizeCurve F x := by
  exact hx.trans (le_finalSizeCurve hF_mono hF_bdd hF0 hx)

/-- For $x \ge 0$, the excess $z(x) - x$ satisfies $0 \le z(x) - x \le F(\infty)$. -/
theorem finalSizeCurve_sub_le_kernelLimit {F : ℝ → ℝ} (hF_mono : MonotoneOn F (Ici 0))
    (hF_bdd : BddAbove (F '' Ici 0)) (hF0 : F 0 = 0) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ finalSizeCurve F x - x ∧ finalSizeCurve F x - x ≤ kernelLimit F := by
  refine ⟨sub_nonneg.mpr (le_finalSizeCurve hF_mono hF_bdd hF0 hx), ?_⟩
  have hle : finalSizeCurve F x ≤ kernelLimit F + x := by
    rw [finalSizeCurve_apply]
    exact ciSup_le fun n ↦ finalSizeIter_le_add_kernelLimit hF_mono hF_bdd hF0 n hx
  linarith

/-- The final-size curve $z$ is monotone increasing on $[0, \infty)$. -/
theorem monotoneOn_finalSizeCurve {F : ℝ → ℝ} (hF_mono : MonotoneOn F (Ici 0))
    (hF_bdd : BddAbove (F '' Ici 0)) (hF0 : F 0 = 0) :
    MonotoneOn (finalSizeCurve F) (Ici 0) := by
  intro x₁ hx₁ x₂ hx₂ hle; rw [finalSizeCurve_apply]
  exact ciSup_le fun n ↦ (finalSizeIter_mono_x hF_mono hF0 n hx₁ hx₂ hle).trans
    (finalSizeIter_le_finalSizeCurve hF_mono hF_bdd hF0 n hx₂)

/-- For $x \ge 0$, the limit curve $z(x)$ solves $z(x) = F(z(x)) + x$. -/
theorem finalSizeCurve_eq {F : ℝ → ℝ} (hF_cont : ContinuousOn F (Ici 0))
    (hF_mono : MonotoneOn F (Ici 0)) (hF_bdd : BddAbove (F '' Ici 0)) (hF0 : F 0 = 0)
    {x : ℝ} (hx : 0 ≤ x) : finalSizeCurve F x = F (finalSizeCurve F x) + x := by
  have hlim := tendsto_finalSizeIter hF_mono hF_bdd hF0 hx
  have hlim_succ :
      Tendsto (fun n ↦ F (finalSizeIter F n x) + x) atTop (𝓝 (finalSizeCurve F x)) := by
    simpa only [finalSizeIter_succ] using (tendsto_add_atTop_iff_nat 1).mpr hlim
  have hlim_Ici : Tendsto (fun n ↦ finalSizeIter F n x) atTop (𝓝[Ici 0] (finalSizeCurve F x)) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨hlim, Eventually.of_forall fun n ↦ finalSizeIter_nonneg hF_mono hF0 n hx⟩
  exact tendsto_nhds_unique hlim_succ (((hF_cont (finalSizeCurve F x)
    (finalSizeCurve_nonneg hF_mono hF_bdd hF0 hx)).tendsto.comp hlim_Ici).add_const x)

/-! ### Minimal solution, left-continuity, strict monotonicity, and asymptotics -/

/-- For $x \ge 0$, $z(x) \le \tilde z$ for every solution $\tilde z \ge 0$ of
$\tilde z = F(\tilde z) + x$. -/
theorem finalSizeCurve_le_of_fixedPoint {F : ℝ → ℝ} (hF_mono : MonotoneOn F (Ici 0))
    (hF0 : F 0 = 0) {x z_tilde : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z_tilde)
    (hfix : z_tilde = F z_tilde + x) : finalSizeCurve F x ≤ z_tilde := by
  rw [finalSizeCurve_apply]; refine ciSup_le fun n ↦ ?_
  induction n with
  | zero => rw [finalSizeIter_zero]; linarith [F_nonneg_of_nonneg hF_mono hF0 hz]
  | succ k ih =>
    rw [finalSizeIter_succ]; linarith [hF_mono (finalSizeIter_nonneg hF_mono hF0 k hx) hz ih]

/-- For $x \ge 0$, `finalSizeCurve F x` is the least nonnegative solution of
$\tilde z = F(\tilde z) + x$. -/
theorem isLeast_finalSizeCurve {F : ℝ → ℝ} (hF_cont : ContinuousOn F (Ici 0))
    (hF_mono : MonotoneOn F (Ici 0)) (hF_bdd : BddAbove (F '' Ici 0)) (hF0 : F 0 = 0)
    {x : ℝ} (hx : 0 ≤ x) :
    IsLeast {z_tilde ∈ Ici 0 | z_tilde = F z_tilde + x} (finalSizeCurve F x) := by
  exact ⟨⟨finalSizeCurve_nonneg hF_mono hF_bdd hF0 hx,
    finalSizeCurve_eq hF_cont hF_mono hF_bdd hF0 hx⟩,
    fun _ ⟨hz, hfix⟩ ↦ finalSizeCurve_le_of_fixedPoint hF_mono hF0 hx hz hfix⟩

/-- At every $x > 0$, the final-size curve $z$ is continuous from the left on $(-\infty, x]$. -/
theorem continuousWithinAt_finalSizeCurve_Iic {F : ℝ → ℝ} (hF_cont : ContinuousOn F (Ici 0))
    (hF_mono : MonotoneOn F (Ici 0)) (hF_bdd : BddAbove (F '' Ici 0)) (hF0 : F 0 = 0)
    {x : ℝ} (hx : 0 < x) : ContinuousWithinAt (finalSizeCurve F) (Iic x) x := by
  rw [← continuousWithinAt_Iio_iff_Iic, ContinuousWithinAt]
  have hne : (Ioo 0 x).Nonempty := ⟨x / 2, by linarith, by linarith⟩
  have hmono : MonotoneOn (finalSizeCurve F) (Ioo 0 x) :=
    (monotoneOn_finalSizeCurve hF_mono hF_bdd hF0).mono fun u hu ↦ hu.1.le
  have hbdd : BddAbove (finalSizeCurve F '' Ioo 0 x) := ⟨finalSizeCurve F x, by
    rintro _ ⟨u, hu, rfl⟩; exact monotoneOn_finalSizeCurve hF_mono hF_bdd hF0 hu.1.le hx.le hu.2.le⟩
  set L := sSup (finalSizeCurve F '' Ioo 0 x)
  have hlim : Tendsto (finalSizeCurve F) (𝓝[<] x) (𝓝 L) :=
    hmono.tendsto_nhdsWithin_Ioo_left hne hbdd
  have hL_le : L ≤ finalSizeCurve F x := csSup_le (hne.image _) (by
    rintro _ ⟨u, hu, rfl⟩; exact monotoneOn_finalSizeCurve hF_mono hF_bdd hF0 hu.1.le hx.le hu.2.le)
  have hL_nn : 0 ≤ L := (finalSizeCurve_nonneg hF_mono hF_bdd hF0 (by linarith : 0 ≤ x / 2)).trans
    (le_csSup hbdd ⟨x / 2, ⟨by linarith, by linarith⟩, rfl⟩)
  have hlim_Ici : Tendsto (finalSizeCurve F) (𝓝[<] x) (𝓝[Ici 0] L) :=
    tendsto_nhdsWithin_iff.mpr ⟨hlim, eventually_of_mem (Ioo_mem_nhdsLT hx) fun u hu ↦
      finalSizeCurve_nonneg hF_mono hF_bdd hF0 hu.1.le⟩
  have hlim_rhs : Tendsto (fun u ↦ F (finalSizeCurve F u) + u) (𝓝[<] x) (𝓝 (F L + x)) :=
    ((hF_cont L hL_nn).tendsto.comp hlim_Ici).add (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
  have hlim_lhs : Tendsto (fun u ↦ F (finalSizeCurve F u) + u) (𝓝[<] x) (𝓝 L) :=
    hlim.congr' (by filter_upwards [Ioo_mem_nhdsLT hx] with u hu; exact
      finalSizeCurve_eq hF_cont hF_mono hF_bdd hF0 hu.1.le)
  rwa [le_antisymm hL_le (finalSizeCurve_le_of_fixedPoint hF_mono hF0 hx.le hL_nn
    (tendsto_nhds_unique hlim_lhs hlim_rhs))] at hlim

/-- At every $x \ge 0$, the final-size curve $z$ is continuous within $[0, x]$ at $x$. -/
theorem continuousWithinAt_finalSizeCurve_Icc {F : ℝ → ℝ} (hF_cont : ContinuousOn F (Ici 0))
    (hF_mono : MonotoneOn F (Ici 0)) (hF_bdd : BddAbove (F '' Ici 0)) (hF0 : F 0 = 0)
    {x : ℝ} (hx : 0 ≤ x) : ContinuousWithinAt (finalSizeCurve F) (Icc 0 x) x := by
  rcases hx.eq_or_lt with rfl | hpos
  · rw [Icc_self]; exact continuousWithinAt_singleton
  · rw [continuousWithinAt_Icc_iff_Iic hpos]
    exact continuousWithinAt_finalSizeCurve_Iic hF_cont hF_mono hF_bdd hF0 hpos

/-- For $x \ge 0$, $z(x) = x$ holds if and only if $F(x) = 0$. -/
theorem finalSizeCurve_eq_self_iff {F : ℝ → ℝ} (hF_cont : ContinuousOn F (Ici 0))
    (hF_mono : MonotoneOn F (Ici 0)) (hF_bdd : BddAbove (F '' Ici 0)) (hF0 : F 0 = 0)
    {x : ℝ} (hx : 0 ≤ x) : finalSizeCurve F x = x ↔ F x = 0 := by
  refine ⟨fun hz ↦ ?_, fun hFx ↦ le_antisymm
    (finalSizeCurve_le_of_fixedPoint hF_mono hF0 hx hx (by linarith))
    (le_finalSizeCurve hF_mono hF_bdd hF0 hx)⟩
  have heq := finalSizeCurve_eq hF_cont hF_mono hF_bdd hF0 hx; rw [hz] at heq; linarith

/-- The excess $x \mapsto z(x) - x$ is monotone increasing on $[0, \infty)$. -/
theorem monotoneOn_finalSizeCurve_sub_id {F : ℝ → ℝ} (hF_cont : ContinuousOn F (Ici 0))
    (hF_mono : MonotoneOn F (Ici 0)) (hF_bdd : BddAbove (F '' Ici 0)) (hF0 : F 0 = 0) :
    MonotoneOn (fun x ↦ finalSizeCurve F x - x) (Ici 0) := by
  intro x₁ hx₁ x₂ hx₂ hle
  have hF_le := hF_mono (finalSizeCurve_nonneg hF_mono hF_bdd hF0 hx₁)
    (finalSizeCurve_nonneg hF_mono hF_bdd hF0 hx₂)
    (monotoneOn_finalSizeCurve hF_mono hF_bdd hF0 hx₁ hx₂ hle)
  linarith [finalSizeCurve_eq hF_cont hF_mono hF_bdd hF0 hx₁,
    finalSizeCurve_eq hF_cont hF_mono hF_bdd hF0 hx₂]

/-- The final-size curve $z$ is strictly increasing on $[0, \infty)$. -/
theorem strictMonoOn_finalSizeCurve {F : ℝ → ℝ} (hF_cont : ContinuousOn F (Ici 0))
    (hF_mono : MonotoneOn F (Ici 0)) (hF_bdd : BddAbove (F '' Ici 0)) (hF0 : F 0 = 0) :
    StrictMonoOn (finalSizeCurve F) (Ici 0) := by
  intro x₁ hx₁ x₂ hx₂ hlt
  linarith [monotoneOn_finalSizeCurve_sub_id hF_cont hF_mono hF_bdd hF0 hx₁ hx₂ hlt.le]

/-- The final-size curve $z(x)$ tends to $+\infty$ as $x \to \infty$. -/
theorem tendsto_finalSizeCurve_atTop {F : ℝ → ℝ} (hF_mono : MonotoneOn F (Ici 0))
    (hF_bdd : BddAbove (F '' Ici 0)) (hF0 : F 0 = 0) :
    Tendsto (finalSizeCurve F) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ tendsto_id
  filter_upwards [Ici_mem_atTop (0 : ℝ)] with x hx using le_finalSizeCurve hF_mono hF_bdd hF0 hx

/-- As $x \to \infty$, the excess $z(x) - x$ converges to $F(\infty)$. -/
theorem tendsto_finalSizeCurve_sub_id_atTop {F : ℝ → ℝ} (hF_cont : ContinuousOn F (Ici 0))
    (hF_mono : MonotoneOn F (Ici 0)) (hF_bdd : BddAbove (F '' Ici 0)) (hF0 : F 0 = 0) :
    Tendsto (fun x ↦ finalSizeCurve F x - x) atTop (𝓝 (kernelLimit F)) := by
  refine ((tendsto_kernelLimit hF_mono hF_bdd).comp
    (tendsto_finalSizeCurve_atTop hF_mono hF_bdd hF0)).congr' ?_
  filter_upwards [Ici_mem_atTop (0 : ℝ)] with x hx
  dsimp only [Function.comp_def]; linarith [finalSizeCurve_eq hF_cont hF_mono hF_bdd hF0 hx]

/-- Combined fundamental properties of the minimal final-size curve $z$: least nonnegative fixed
point, left-continuity, zero-kernel criterion $z(x) = x \iff F(x) = 0$, monotonicity of
$z(x) - x$, strict monotonicity of $z$, and asymptotic limit $z(x) - x \to F(\infty)$. -/
theorem minimal_sol_app {F : ℝ → ℝ} (hF_cont : ContinuousOn F (Ici 0))
    (hF_mono : MonotoneOn F (Ici 0)) (hF_bdd : BddAbove (F '' Ici 0)) (hF0 : F 0 = 0) :
    (∀ x ≥ 0, IsLeast {z_tilde ∈ Ici 0 | z_tilde = F z_tilde + x} (finalSizeCurve F x)) ∧
      (∀ x > 0, ContinuousWithinAt (finalSizeCurve F) (Iic x) x) ∧
      (∀ x ≥ 0, finalSizeCurve F x = x ↔ F x = 0) ∧
      MonotoneOn (fun x ↦ finalSizeCurve F x - x) (Ici 0) ∧
      StrictMonoOn (finalSizeCurve F) (Ici 0) ∧
      Tendsto (fun x ↦ finalSizeCurve F x - x) atTop (𝓝 (kernelLimit F)) := by
  exact ⟨fun _ hx ↦ isLeast_finalSizeCurve hF_cont hF_mono hF_bdd hF0 hx,
    fun _ hx ↦ continuousWithinAt_finalSizeCurve_Iic hF_cont hF_mono hF_bdd hF0 hx,
    fun _ hx ↦ finalSizeCurve_eq_self_iff hF_cont hF_mono hF_bdd hF0 hx,
    monotoneOn_finalSizeCurve_sub_id hF_cont hF_mono hF_bdd hF0,
    strictMonoOn_finalSizeCurve hF_cont hF_mono hF_bdd hF0,
    tendsto_finalSizeCurve_sub_id_atTop hF_cont hF_mono hF_bdd hF0⟩

/-! ### Auxiliary excess map $E(y) = y - F(y)$ and minimal right-inverse property -/

private lemma continuousOn_excessMap {F : ℝ → ℝ} (hF_cont : ContinuousOn F (Ici 0)) :
    ContinuousOn (excessMap F) (Ici 0) := by
  rw [excessMap_def]; exact continuousOn_id.sub hF_cont

/-- For every $x \ge 0$, the final-size curve satisfies $E(z(x)) = x$. -/
theorem excessMap_finalSizeCurve {F : ℝ → ℝ} (hF_cont : ContinuousOn F (Ici 0))
    (hF_mono : MonotoneOn F (Ici 0)) (hF_bdd : BddAbove (F '' Ici 0)) (hF0 : F 0 = 0)
    {x : ℝ} (hx : 0 ≤ x) : excessMap F (finalSizeCurve F x) = x := by
  rw [excessMap_apply]; linarith [finalSizeCurve_eq hF_cont hF_mono hF_bdd hF0 hx]

/-- For every $x \ge 0$, `finalSizeCurve F x` is the least nonnegative solution of $E(y) = x$. -/
theorem isLeast_preimage_excessMap {F : ℝ → ℝ} (hF_cont : ContinuousOn F (Ici 0))
    (hF_mono : MonotoneOn F (Ici 0)) (hF_bdd : BddAbove (F '' Ici 0)) (hF0 : F 0 = 0)
    {x : ℝ} (hx : 0 ≤ x) : IsLeast {y ∈ Ici 0 | excessMap F y = x} (finalSizeCurve F x) := by
  refine ⟨⟨finalSizeCurve_nonneg hF_mono hF_bdd hF0 hx,
    excessMap_finalSizeCurve hF_cont hF_mono hF_bdd hF0 hx⟩, fun y ⟨hy, hEy⟩ ↦ ?_⟩
  rw [excessMap_apply] at hEy; exact finalSizeCurve_le_of_fixedPoint hF_mono hF0 hx hy (by linarith)

/-- The image $E([0, \infty))$ contains $[0, \infty)$. -/
theorem Ici_subset_image_excessMap {F : ℝ → ℝ} (hF_cont : ContinuousOn F (Ici 0))
    (hF_mono : MonotoneOn F (Ici 0)) (hF_bdd : BddAbove (F '' Ici 0)) (hF0 : F 0 = 0) :
    Ici (0 : ℝ) ⊆ excessMap F '' Ici 0 := by
  exact fun x hx ↦ ⟨finalSizeCurve F x, finalSizeCurve_nonneg hF_mono hF_bdd hF0 hx,
    excessMap_finalSizeCurve hF_cont hF_mono hF_bdd hF0 hx⟩

/-- When $F$ is bounded above on $[0, \infty)$, $E(y) = y - F(y) \to +\infty$ as $y \to \infty$. -/
theorem tendsto_excessMap_atTop {F : ℝ → ℝ} (hF_bdd : BddAbove (F '' Ici 0)) :
    Tendsto (excessMap F) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_
    (tendsto_atTop_add_const_right atTop (-kernelLimit F) tendsto_id)
  filter_upwards [Ici_mem_atTop (0 : ℝ)] with y hy
  rw [excessMap_apply]; dsimp only [id]; linarith [le_kernelLimit hF_bdd hy]

/-! ### Equivalences for continuity and absence of jumps -/

private lemma excessMap_nonneg_of_strictMonoOn {F : ℝ → ℝ} (hF0 : F 0 = 0)
    (hE : StrictMonoOn (excessMap F) (Ici 0)) {y : ℝ} (hy : 0 ≤ y) : 0 ≤ excessMap F y := by
  rcases hy.eq_or_lt with rfl | hpos
  · simp [hF0]
  · have h0 : excessMap F 0 < excessMap F y := hE (le_rfl : (0 : ℝ) ∈ Ici 0) hy hpos
    rw [excessMap_apply, excessMap_apply, hF0] at h0; rw [excessMap_apply]; linarith

/-- When $E$ is strictly increasing on $[0, \infty)$, $z(E(y)) = y$ holds for all $y \ge 0$. -/
theorem finalSizeCurve_comp_excessMap {F : ℝ → ℝ} (hF_cont : ContinuousOn F (Ici 0))
    (hF_mono : MonotoneOn F (Ici 0)) (hF_bdd : BddAbove (F '' Ici 0)) (hF0 : F 0 = 0)
    (hE : StrictMonoOn (excessMap F) (Ici 0)) {y : ℝ} (hy : 0 ≤ y) :
    finalSizeCurve F (excessMap F y) = y := by
  have hEy : 0 ≤ excessMap F y := excessMap_nonneg_of_strictMonoOn hF0 hE hy
  exact hE.injOn (finalSizeCurve_nonneg hF_mono hF_bdd hF0 hEy) hy
    (excessMap_finalSizeCurve hF_cont hF_mono hF_bdd hF0 hEy)

private lemma continuousOn_finalSizeCurve_of_strictMonoOn_excessMap {F : ℝ → ℝ}
    (hF_cont : ContinuousOn F (Ici 0)) (hF_mono : MonotoneOn F (Ici 0))
    (hF_bdd : BddAbove (F '' Ici 0)) (hF0 : F 0 = 0)
    (hE : StrictMonoOn (excessMap F) (Ici 0)) : ContinuousOn (finalSizeCurve F) (Ici 0) := by
  intro x hx
  rw [continuousWithinAt_iff_continuous_left_right, Ici_inter_Iic,
    inter_eq_right.mpr (Ici_subset_Ici.mpr hx)]
  refine ⟨continuousWithinAt_finalSizeCurve_Icc hF_cont hF_mono hF_bdd hF0 hx, ?_⟩
  rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt]
  have hx1 : x < x + 1 := by linarith
  have hne : (Ioo x (x + 1)).Nonempty := ⟨x + 1 / 2, by linarith, by linarith⟩
  have hmono : MonotoneOn (finalSizeCurve F) (Ioo x (x + 1)) :=
    (monotoneOn_finalSizeCurve hF_mono hF_bdd hF0).mono fun u hu ↦ hx.trans hu.1.le
  have hbdd : BddBelow (finalSizeCurve F '' Ioo x (x + 1)) := ⟨finalSizeCurve F x, by
    rintro _ ⟨u, hu, rfl⟩
    exact monotoneOn_finalSizeCurve hF_mono hF_bdd hF0 hx (hx.trans hu.1.le) hu.1.le⟩
  set R := sInf (finalSizeCurve F '' Ioo x (x + 1))
  have hlim : Tendsto (finalSizeCurve F) (𝓝[>] x) (𝓝 R) :=
    hmono.tendsto_nhdsWithin_Ioo_right hne hbdd
  have hzx_le : finalSizeCurve F x ≤ R := le_csInf (hne.image _) (by
    rintro _ ⟨u, hu, rfl⟩
    exact monotoneOn_finalSizeCurve hF_mono hF_bdd hF0 hx (hx.trans hu.1.le) hu.1.le)
  have hR_nn : 0 ≤ R := (finalSizeCurve_nonneg hF_mono hF_bdd hF0 hx).trans hzx_le
  have hlim_Ici : Tendsto (finalSizeCurve F) (𝓝[>] x) (𝓝[Ici 0] R) :=
    tendsto_nhdsWithin_iff.mpr ⟨hlim, eventually_of_mem (Ioo_mem_nhdsGT hx1) fun u hu ↦
      finalSizeCurve_nonneg hF_mono hF_bdd hF0 (hx.trans hu.1.le)⟩
  have hlim_ER := (continuousOn_excessMap hF_cont R hR_nn).tendsto.comp hlim_Ici
  have hlim_Ex : Tendsto (fun u ↦ excessMap F (finalSizeCurve F u)) (𝓝[>] x) (𝓝 x) :=
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).congr' (by
      filter_upwards [Ioo_mem_nhdsGT hx1] with u hu
      exact (excessMap_finalSizeCurve hF_cont hF_mono hF_bdd hF0 (hx.trans hu.1.le)).symm)
  have hER_eq : excessMap F R = excessMap F (finalSizeCurve F x) := by
    rw [tendsto_nhds_unique hlim_ER hlim_Ex, excessMap_finalSizeCurve hF_cont hF_mono hF_bdd hF0 hx]
  rwa [hE.injOn hR_nn (finalSizeCurve_nonneg hF_mono hF_bdd hF0 hx) hER_eq] at hlim

private lemma surjOn_finalSizeCurve_of_continuousOn {F : ℝ → ℝ} (hF_mono : MonotoneOn F (Ici 0))
    (hF_bdd : BddAbove (F '' Ici 0)) (hF0 : F 0 = 0)
    (hcont : ContinuousOn (finalSizeCurve F) (Ici 0)) :
    SurjOn (finalSizeCurve F) (Ici 0) (Ici 0) := by
  have hivt := intermediate_value_Ici hcont (tendsto_finalSizeCurve_atTop hF_mono hF_bdd hF0)
  rwa [finalSizeCurve_zero hF0] at hivt

private lemma strictMonoOn_excessMap_of_surjOn_finalSizeCurve {F : ℝ → ℝ}
    (hF_cont : ContinuousOn F (Ici 0)) (hF_mono : MonotoneOn F (Ici 0))
    (hF_bdd : BddAbove (F '' Ici 0)) (hF0 : F 0 = 0)
    (hsurj : SurjOn (finalSizeCurve F) (Ici 0) (Ici 0)) :
    StrictMonoOn (excessMap F) (Ici 0) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  obtain ⟨x₁, hx₁, rfl⟩ := hsurj hy₁; obtain ⟨x₂, hx₂, rfl⟩ := hsurj hy₂
  have hx_lt : x₁ < x₂ := by
    by_contra! hge; exact hlt.not_ge (monotoneOn_finalSizeCurve hF_mono hF_bdd hF0 hx₂ hx₁ hge)
  rwa [excessMap_finalSizeCurve hF_cont hF_mono hF_bdd hF0 hx₁,
    excessMap_finalSizeCurve hF_cont hF_mono hF_bdd hF0 hx₂]

/-- On $[0, \infty)$, strict monotonicity of $E$, surjectivity of $z$, and continuity of $z$ are
mutually equivalent. -/
theorem finalSizeCurve_equivalences {F : ℝ → ℝ} (hF_cont : ContinuousOn F (Ici 0))
    (hF_mono : MonotoneOn F (Ici 0)) (hF_bdd : BddAbove (F '' Ici 0)) (hF0 : F 0 = 0) :
    List.TFAE
      [StrictMonoOn (excessMap F) (Ici 0),
       SurjOn (finalSizeCurve F) (Ici 0) (Ici 0),
       ContinuousOn (finalSizeCurve F) (Ici 0)] := by
  tfae_have 1 → 3 :=
    continuousOn_finalSizeCurve_of_strictMonoOn_excessMap hF_cont hF_mono hF_bdd hF0
  tfae_have 3 → 2 := surjOn_finalSizeCurve_of_continuousOn hF_mono hF_bdd hF0
  tfae_have 2 → 1 := strictMonoOn_excessMap_of_surjOn_finalSizeCurve hF_cont hF_mono hF_bdd hF0
  tfae_finish

/-- Strict monotonicity of $E$ on $[0, \infty)$ is equivalent to continuity of $z$ on
$[0, \infty)$. -/
theorem strictMonoOn_excessMap_iff_continuousOn_finalSizeCurve {F : ℝ → ℝ}
    (hF_cont : ContinuousOn F (Ici 0)) (hF_mono : MonotoneOn F (Ici 0))
    (hF_bdd : BddAbove (F '' Ici 0)) (hF0 : F 0 = 0) :
    StrictMonoOn (excessMap F) (Ici 0) ↔ ContinuousOn (finalSizeCurve F) (Ici 0) := by
  exact ⟨continuousOn_finalSizeCurve_of_strictMonoOn_excessMap hF_cont hF_mono hF_bdd hF0,
    fun hc ↦ strictMonoOn_excessMap_of_surjOn_finalSizeCurve hF_cont hF_mono hF_bdd hF0
      (surjOn_finalSizeCurve_of_continuousOn hF_mono hF_bdd hF0 hc)⟩

/-- Strict monotonicity of $E$ on $[0, \infty)$ is equivalent to surjectivity of $z$ onto
$[0, \infty)$. -/
theorem strictMonoOn_excessMap_iff_surjOn_finalSizeCurve {F : ℝ → ℝ}
    (hF_cont : ContinuousOn F (Ici 0)) (hF_mono : MonotoneOn F (Ici 0))
    (hF_bdd : BddAbove (F '' Ici 0)) (hF0 : F 0 = 0) :
    StrictMonoOn (excessMap F) (Ici 0) ↔ SurjOn (finalSizeCurve F) (Ici 0) (Ici 0) := by
  exact ⟨fun hE ↦ surjOn_finalSizeCurve_of_continuousOn hF_mono hF_bdd hF0
      (continuousOn_finalSizeCurve_of_strictMonoOn_excessMap hF_cont hF_mono hF_bdd hF0 hE),
    strictMonoOn_excessMap_of_surjOn_finalSizeCurve hF_cont hF_mono hF_bdd hF0⟩

/-- Surjectivity of $z$ onto $[0, \infty)$ is equivalent to continuity of $z$ on $[0, \infty)$. -/
theorem surjOn_finalSizeCurve_iff_continuousOn_finalSizeCurve {F : ℝ → ℝ}
    (hF_cont : ContinuousOn F (Ici 0)) (hF_mono : MonotoneOn F (Ici 0))
    (hF_bdd : BddAbove (F '' Ici 0)) (hF0 : F 0 = 0) :
    SurjOn (finalSizeCurve F) (Ici 0) (Ici 0) ↔ ContinuousOn (finalSizeCurve F) (Ici 0) := by
  exact ⟨fun hs ↦ continuousOn_finalSizeCurve_of_strictMonoOn_excessMap hF_cont hF_mono hF_bdd hF0
      (strictMonoOn_excessMap_of_surjOn_finalSizeCurve hF_cont hF_mono hF_bdd hF0 hs),
    surjOn_finalSizeCurve_of_continuousOn hF_mono hF_bdd hF0⟩

/-- The final-size curve $z$ makes a jump on $[0, \infty)$ if and only if $E$ is not strictly
increasing on $[0, \infty)$. -/
theorem jump_iff_not_strictMonoOn_excessMap {F : ℝ → ℝ} (hF_cont : ContinuousOn F (Ici 0))
    (hF_mono : MonotoneOn F (Ici 0)) (hF_bdd : BddAbove (F '' Ici 0)) (hF0 : F 0 = 0) :
    ¬ ContinuousOn (finalSizeCurve F) (Ici 0) ↔ ¬ StrictMonoOn (excessMap F) (Ici 0) := by
  exact not_congr
    (strictMonoOn_excessMap_iff_continuousOn_finalSizeCurve hF_cont hF_mono hF_bdd hF0).symm

/-- When $E$ is strictly increasing on $[0, \infty)$, $z$ and $E$ are two-sided inverses on
$[0, \infty)$. -/
theorem invOn_finalSizeCurve_excessMap {F : ℝ → ℝ} (hF_cont : ContinuousOn F (Ici 0))
    (hF_mono : MonotoneOn F (Ici 0)) (hF_bdd : BddAbove (F '' Ici 0)) (hF0 : F 0 = 0)
    (hE : StrictMonoOn (excessMap F) (Ici 0)) :
    InvOn (finalSizeCurve F) (excessMap F) (Ici 0) (Ici 0) := by
  exact ⟨fun _ hy ↦ finalSizeCurve_comp_excessMap hF_cont hF_mono hF_bdd hF0 hE hy,
    fun _ hx ↦ excessMap_finalSizeCurve hF_cont hF_mono hF_bdd hF0 hx⟩

/-! ### Convexity and concavity inheritance -/

private lemma convexOn_finalSizeCurve_of_mapsTo {F : ℝ → ℝ} (hF_mono : MonotoneOn F (Ici 0))
    (hF_bdd : BddAbove (F '' Ici 0)) (hF0 : F 0 = 0) {s t : Set ℝ} (hs0 : s ⊆ Ici 0)
    (hs_conv : Convex ℝ s) (hmaps : ∀ n, MapsTo (finalSizeIter F n) s t)
    (hconv : ConvexOn ℝ t F) : ConvexOn ℝ s (finalSizeCurve F) := by
  have hiter : ∀ n, ConvexOn ℝ s (finalSizeIter F n) := fun n ↦ by
    induction n with
    | zero =>
      rw [show finalSizeIter F 0 = id from funext (finalSizeIter_zero F)]
      exact convexOn_id hs_conv
    | succ k ih =>
      refine ⟨hs_conv, fun x hx y hy a b ha hb hab ↦ ?_⟩
      simp only [smul_eq_mul, finalSizeIter_succ]
      have hih := ih.2 hx hy ha hb hab; simp only [smul_eq_mul] at hih
      have hw0 := finalSizeIter_nonneg hF_mono hF0 k (hs0 (hs_conv hx hy ha hb hab))
      simp only [smul_eq_mul] at hw0
      have hu0 := finalSizeIter_nonneg hF_mono hF0 k (hs0 hx)
      have hv0 := finalSizeIter_nonneg hF_mono hF0 k (hs0 hy)
      have huv0 : 0 ≤ a * finalSizeIter F k x + b * finalSizeIter F k y := by positivity
      have hF1 := hF_mono hw0 huv0 hih
      have hF2 := hconv.2 (hmaps k hx) (hmaps k hy) ha hb hab
      simp only [smul_eq_mul] at hF2; linarith
  refine ⟨hs_conv, fun x hx y hy a b ha hb hab ↦ ?_⟩; simp only [smul_eq_mul]
  exact le_of_tendsto_of_tendsto
    (tendsto_finalSizeIter hF_mono hF_bdd hF0 (hs0 (hs_conv hx hy ha hb hab)))
    (((tendsto_finalSizeIter hF_mono hF_bdd hF0 (hs0 hx)).const_mul a).add
      ((tendsto_finalSizeIter hF_mono hF_bdd hF0 (hs0 hy)).const_mul b))
    (Eventually.of_forall fun n ↦ (hiter n).2 hx hy ha hb hab)

private lemma concaveOn_finalSizeCurve_of_mapsTo {F : ℝ → ℝ} (hF_mono : MonotoneOn F (Ici 0))
    (hF_bdd : BddAbove (F '' Ici 0)) (hF0 : F 0 = 0) {s t : Set ℝ} (hs0 : s ⊆ Ici 0)
    (hs_conv : Convex ℝ s) (hmaps : ∀ n, MapsTo (finalSizeIter F n) s t)
    (hconc : ConcaveOn ℝ t F) : ConcaveOn ℝ s (finalSizeCurve F) := by
  have hiter : ∀ n, ConcaveOn ℝ s (finalSizeIter F n) := fun n ↦ by
    induction n with
    | zero =>
      rw [show finalSizeIter F 0 = id from funext (finalSizeIter_zero F)]
      exact concaveOn_id hs_conv
    | succ k ih =>
      refine ⟨hs_conv, fun x hx y hy a b ha hb hab ↦ ?_⟩
      simp only [smul_eq_mul, finalSizeIter_succ]
      have hih := ih.2 hx hy ha hb hab; simp only [smul_eq_mul] at hih
      have hw0 := finalSizeIter_nonneg hF_mono hF0 k (hs0 (hs_conv hx hy ha hb hab))
      simp only [smul_eq_mul] at hw0
      have hu0 := finalSizeIter_nonneg hF_mono hF0 k (hs0 hx)
      have hv0 := finalSizeIter_nonneg hF_mono hF0 k (hs0 hy)
      have huv0 : 0 ≤ a * finalSizeIter F k x + b * finalSizeIter F k y := by positivity
      have hF1 := hF_mono huv0 hw0 hih
      have hF2 := hconc.2 (hmaps k hx) (hmaps k hy) ha hb hab
      simp only [smul_eq_mul] at hF2; linarith
  refine ⟨hs_conv, fun x hx y hy a b ha hb hab ↦ ?_⟩; simp only [smul_eq_mul]
  exact le_of_tendsto_of_tendsto
    (((tendsto_finalSizeIter hF_mono hF_bdd hF0 (hs0 hx)).const_mul a).add
      ((tendsto_finalSizeIter hF_mono hF_bdd hF0 (hs0 hy)).const_mul b))
    (tendsto_finalSizeIter hF_mono hF_bdd hF0 (hs0 (hs_conv hx hy ha hb hab)))
    (Eventually.of_forall fun n ↦ (hiter n).2 hx hy ha hb hab)

private lemma mapsTo_finalSizeIter_Ico {F : ℝ → ℝ} (hF_cont : ContinuousOn F (Ici 0))
    (hF_mono : MonotoneOn F (Ici 0)) (hF_bdd : BddAbove (F '' Ici 0)) (hF0 : F 0 = 0)
    {x₁ x₂ : ℝ} (hx₁ : 0 ≤ x₁) (n : ℕ) :
    MapsTo (finalSizeIter F n) (Ico x₁ x₂) (Ico x₁ (finalSizeCurve F x₂)) := fun _ hx ↦
  ⟨hx.1.trans (le_finalSizeIter hF_mono hF0 n (hx₁.trans hx.1)),
    (finalSizeIter_le_finalSizeCurve hF_mono hF_bdd hF0 n (hx₁.trans hx.1)).trans_lt
      (strictMonoOn_finalSizeCurve hF_cont hF_mono hF_bdd hF0 (hx₁.trans hx.1)
        ((hx₁.trans hx.1).trans hx.2.le) hx.2)⟩

private lemma mapsTo_finalSizeIter_Icc {F : ℝ → ℝ} (hF_mono : MonotoneOn F (Ici 0))
    (hF_bdd : BddAbove (F '' Ici 0)) (hF0 : F 0 = 0) {x₁ x₂ : ℝ} (hx₁ : 0 ≤ x₁) (n : ℕ) :
    MapsTo (finalSizeIter F n) (Icc x₁ x₂) (Icc x₁ (finalSizeCurve F x₂)) := fun _ hx ↦
  ⟨hx.1.trans (le_finalSizeIter hF_mono hF0 n (hx₁.trans hx.1)),
    (finalSizeIter_le_finalSizeCurve hF_mono hF_bdd hF0 n (hx₁.trans hx.1)).trans
      (monotoneOn_finalSizeCurve hF_mono hF_bdd hF0 (hx₁.trans hx.1)
        ((hx₁.trans hx.1).trans hx.2) hx.2)⟩

/-- If $F$ is convex on $[x_1, z(x_2))$ for $x_1 \ge 0$, then $z$ is convex on $[x_1, x_2)$ and
continuous on $(x_1, x_2)$. -/
theorem convexOn_finalSizeCurve_Ico {F : ℝ → ℝ} (hF_cont : ContinuousOn F (Ici 0))
    (hF_mono : MonotoneOn F (Ici 0)) (hF_bdd : BddAbove (F '' Ici 0)) (hF0 : F 0 = 0)
    {x₁ x₂ : ℝ} (hx₁ : 0 ≤ x₁) (hconv : ConvexOn ℝ (Ico x₁ (finalSizeCurve F x₂)) F) :
    ConvexOn ℝ (Ico x₁ x₂) (finalSizeCurve F) ∧
      ContinuousOn (finalSizeCurve F) (Ioo x₁ x₂) := by
  have hz := convexOn_finalSizeCurve_of_mapsTo hF_mono hF_bdd hF0
    (Ico_subset_Ici_self.trans (Ici_subset_Ici.mpr hx₁)) (convex_Ico x₁ x₂)
    (mapsTo_finalSizeIter_Ico hF_cont hF_mono hF_bdd hF0 hx₁) hconv
  exact ⟨hz, by simpa [interior_Ico] using hz.continuousOn_interior⟩

/-- If $F$ is concave on $[x_1, z(x_2))$ for $x_1 \ge 0$, then $z$ is concave on $[x_1, x_2)$ and
continuous on $(x_1, x_2)$. -/
theorem concaveOn_finalSizeCurve_Ico {F : ℝ → ℝ} (hF_cont : ContinuousOn F (Ici 0))
    (hF_mono : MonotoneOn F (Ici 0)) (hF_bdd : BddAbove (F '' Ici 0)) (hF0 : F 0 = 0)
    {x₁ x₂ : ℝ} (hx₁ : 0 ≤ x₁) (hconc : ConcaveOn ℝ (Ico x₁ (finalSizeCurve F x₂)) F) :
    ConcaveOn ℝ (Ico x₁ x₂) (finalSizeCurve F) ∧
      ContinuousOn (finalSizeCurve F) (Ioo x₁ x₂) := by
  have hz := concaveOn_finalSizeCurve_of_mapsTo hF_mono hF_bdd hF0
    (Ico_subset_Ici_self.trans (Ici_subset_Ici.mpr hx₁)) (convex_Ico x₁ x₂)
    (mapsTo_finalSizeIter_Ico hF_cont hF_mono hF_bdd hF0 hx₁) hconc
  exact ⟨hz, by simpa [interior_Ico] using hz.continuousOn_interior⟩

/-- If $F$ is convex on $[x_1, \infty)$ for $x_1 \ge 0$, then $z$ is convex on $[x_1, \infty)$
and continuous on $(x_1, \infty)$. -/
theorem convexOn_finalSizeCurve_Ici {F : ℝ → ℝ} (hF_mono : MonotoneOn F (Ici 0))
    (hF_bdd : BddAbove (F '' Ici 0)) (hF0 : F 0 = 0) {x₁ : ℝ} (hx₁ : 0 ≤ x₁)
    (hconv : ConvexOn ℝ (Ici x₁) F) :
    ConvexOn ℝ (Ici x₁) (finalSizeCurve F) ∧ ContinuousOn (finalSizeCurve F) (Ioi x₁) := by
  have hz := convexOn_finalSizeCurve_of_mapsTo hF_mono hF_bdd hF0 (Ici_subset_Ici.mpr hx₁)
    (convex_Ici x₁) (fun n _ hx ↦ hx.trans (le_finalSizeIter hF_mono hF0 n (hx₁.trans hx))) hconv
  exact ⟨hz, by simpa [interior_Ici] using hz.continuousOn_interior⟩

/-- If $F$ is concave on $[x_1, \infty)$ for $x_1 \ge 0$, then $z$ is concave on $[x_1, \infty)$
and continuous on $(x_1, \infty)$. -/
theorem concaveOn_finalSizeCurve_Ici {F : ℝ → ℝ} (hF_mono : MonotoneOn F (Ici 0))
    (hF_bdd : BddAbove (F '' Ici 0)) (hF0 : F 0 = 0) {x₁ : ℝ} (hx₁ : 0 ≤ x₁)
    (hconc : ConcaveOn ℝ (Ici x₁) F) :
    ConcaveOn ℝ (Ici x₁) (finalSizeCurve F) ∧ ContinuousOn (finalSizeCurve F) (Ioi x₁) := by
  have hz := concaveOn_finalSizeCurve_of_mapsTo hF_mono hF_bdd hF0 (Ici_subset_Ici.mpr hx₁)
    (convex_Ici x₁) (fun n _ hx ↦ hx.trans (le_finalSizeIter hF_mono hF0 n (hx₁.trans hx))) hconc
  exact ⟨hz, by simpa [interior_Ici] using hz.continuousOn_interior⟩

/-- If $F$ is convex on $[x_1, z(x_2)]$ for $x_1 \ge 0$, then $z$ is convex on $[x_1, x_2]$ and
continuous on $(x_1, x_2)$. -/
theorem convexOn_finalSizeCurve_Icc {F : ℝ → ℝ} (hF_mono : MonotoneOn F (Ici 0))
    (hF_bdd : BddAbove (F '' Ici 0)) (hF0 : F 0 = 0) {x₁ x₂ : ℝ} (hx₁ : 0 ≤ x₁)
    (hconv : ConvexOn ℝ (Icc x₁ (finalSizeCurve F x₂)) F) :
    ConvexOn ℝ (Icc x₁ x₂) (finalSizeCurve F) ∧
      ContinuousOn (finalSizeCurve F) (Ioo x₁ x₂) := by
  have hz := convexOn_finalSizeCurve_of_mapsTo hF_mono hF_bdd hF0
    (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hx₁)) (convex_Icc x₁ x₂)
    (mapsTo_finalSizeIter_Icc hF_mono hF_bdd hF0 hx₁) hconv
  exact ⟨hz, by simpa [interior_Icc] using hz.continuousOn_interior⟩

/-- If $F$ is concave on $[x_1, z(x_2)]$ for $x_1 \ge 0$, then $z$ is concave on $[x_1, x_2]$ and
continuous on $(x_1, x_2)$. -/
theorem concaveOn_finalSizeCurve_Icc {F : ℝ → ℝ} (hF_mono : MonotoneOn F (Ici 0))
    (hF_bdd : BddAbove (F '' Ici 0)) (hF0 : F 0 = 0) {x₁ x₂ : ℝ} (hx₁ : 0 ≤ x₁)
    (hconc : ConcaveOn ℝ (Icc x₁ (finalSizeCurve F x₂)) F) :
    ConcaveOn ℝ (Icc x₁ x₂) (finalSizeCurve F) ∧
      ContinuousOn (finalSizeCurve F) (Ioo x₁ x₂) := by
  have hz := concaveOn_finalSizeCurve_of_mapsTo hF_mono hF_bdd hF0
    (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hx₁)) (convex_Icc x₁ x₂)
    (mapsTo_finalSizeIter_Icc hF_mono hF_bdd hF0 hx₁) hconc
  exact ⟨hz, by simpa [interior_Icc] using hz.continuousOn_interior⟩

/-! ### Finite-measure resistance kernel -/

/-- Final-size kernel $F_\mu(y) = \int_{[0, \infty)} f([y - m]_+) \, \mu(dm)$ for a Borel
resistance measure $\mu$ on $\mathbb{R}_+$. -/
noncomputable def measureKernel (μ : Measure ℝ) (y : ℝ) : ℝ :=
  ∫ m in Ici (0 : ℝ), skellam (posPart (y - m)) ∂μ

/-- Function-level unfolding equation for `measureKernel`. -/
theorem measureKernel_def (μ : Measure ℝ) :
    measureKernel μ = fun y ↦ ∫ m in Ici (0 : ℝ), skellam (posPart (y - m)) ∂μ := by rfl

/-- Pointwise evaluation equation for `measureKernel`. -/
@[simp, grind =]
theorem measureKernel_apply (μ : Measure ℝ) (y : ℝ) :
    measureKernel μ y = ∫ m in Ici (0 : ℝ), skellam (posPart (y - m)) ∂μ := by rfl

private lemma integrableOn_skellam_posPart (μ : Measure ℝ) [IsFiniteMeasure μ] (y : ℝ) :
    IntegrableOn (fun m ↦ skellam (posPart (y - m))) (Ici 0) μ := by
  have hcont : Continuous (fun m ↦ skellam (posPart (y - m))) :=
    continuous_skellam.comp
      (lipschitzWith_posPart.continuous.comp (continuous_const.sub continuous_id))
  refine (integrable_const (1 : ℝ)).mono' hcont.aestronglyMeasurable
    (Eventually.of_forall fun m ↦ ?_)
  rw [Real.norm_of_nonneg (skellam_nonneg (posPart_nonneg (y - m)))]
  exact skellam_le_one (posPart (y - m))

/-- The measure resistance kernel vanishes at $0$: $F_\mu(0) = 0$. -/
theorem measureKernel_zero (μ : Measure ℝ) : measureKernel μ 0 = 0 := by
  rw [measureKernel_apply]
  refine setIntegral_eq_zero_of_forall_eq_zero fun m (hm : 0 ≤ m) ↦ ?_
  rw [posPart_of_nonpos (by linarith), skellam_zero]

/-- For a finite Borel measure $\mu$, $F_\mu$ is continuous on $[0, \infty)$ by dominated
convergence. -/
theorem continuousOn_measureKernel (μ : Measure ℝ) [IsFiniteMeasure μ] :
    ContinuousOn (measureKernel μ) (Ici 0) := by
  refine (?_ : Continuous (measureKernel μ)).continuousOn
  rw [measureKernel_def]
  refine continuous_of_dominated
    (fun y ↦ (integrableOn_skellam_posPart μ y).aestronglyMeasurable)
    (fun y ↦ Eventually.of_forall fun m ↦ ?_) (integrable_const (1 : ℝ))
    (Eventually.of_forall fun m ↦ (lipschitzWith_skellam_posPart m).continuous)
  rw [Real.norm_of_nonneg (skellam_nonneg (posPart_nonneg (y - m)))]
  exact skellam_le_one (posPart (y - m))

/-- For a finite Borel measure $\mu$, $F_\mu$ is monotone increasing on $[0, \infty)$. -/
theorem monotoneOn_measureKernel (μ : Measure ℝ) [IsFiniteMeasure μ] :
    MonotoneOn (measureKernel μ) (Ici 0) := by
  intro y₁ _ y₂ _ hle; rw [measureKernel_apply, measureKernel_apply]
  exact integral_mono (integrableOn_skellam_posPart μ y₁) (integrableOn_skellam_posPart μ y₂)
    fun m ↦ skellam_mono (posPart_mono (sub_le_sub_right hle m))

/-- For a finite Borel measure $\mu$, $F_\mu$ is bounded above on $[0, \infty)$. -/
theorem bddAbove_image_measureKernel (μ : Measure ℝ) [IsFiniteMeasure μ] :
    BddAbove (measureKernel μ '' Ici 0) := by
  refine ⟨∫ _ in Ici (0 : ℝ), (1 : ℝ) ∂μ, fun _ ⟨y, _, hy⟩ ↦ hy ▸ ?_⟩
  rw [measureKernel_apply]
  exact integral_mono (integrableOn_skellam_posPart μ y) (integrable_const (1 : ℝ))
    fun m ↦ skellam_le_one (posPart (y - m))

/-- All properties of the minimal final-size curve apply to the finite-measure resistance kernel
$F_\mu$. -/
theorem minimal_sol_measureKernel (μ : Measure ℝ) [IsFiniteMeasure μ] :
    (∀ x ≥ 0, IsLeast {z_tilde ∈ Ici 0 | z_tilde = measureKernel μ z_tilde + x}
        (finalSizeCurve (measureKernel μ) x)) ∧
      (∀ x > 0, ContinuousWithinAt (finalSizeCurve (measureKernel μ)) (Iic x) x) ∧
      (∀ x ≥ 0, finalSizeCurve (measureKernel μ) x = x ↔ measureKernel μ x = 0) ∧
      MonotoneOn (fun x ↦ finalSizeCurve (measureKernel μ) x - x) (Ici 0) ∧
      StrictMonoOn (finalSizeCurve (measureKernel μ)) (Ici 0) ∧
      Tendsto (fun x ↦ finalSizeCurve (measureKernel μ) x - x) atTop
        (𝓝 (kernelLimit (measureKernel μ))) := by
  exact minimal_sol_app (continuousOn_measureKernel μ) (monotoneOn_measureKernel μ)
    (bddAbove_image_measureKernel μ) (measureKernel_zero μ)

end Papers.arxiv_2409_17278
