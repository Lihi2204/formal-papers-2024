module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shakil Rafi, Joshua Lee Padgett, Ukash
   Nakarmi, "Towards an Algebraic Framework For Approximating Functions Using Neural Network
   Polynomials", arXiv:2402.01058 (v1), https://arxiv.org/abs/2402.01058. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Holder.LipschitzEnvelope.Basic

/-!
# Pasch–Hausdorff Upper Envelope Properties for Maximum-Convolution Interpolation

This module formalizes the metric-space Pasch–Hausdorff upper envelope lemma (`capF_lemma`) and its
full-domain corollary (`Corollary 9.7.6.1`) from Section 2.11 / Appendix A.5 of Rafi, Padgett, and
Nakarmi (`arXiv:2402.01058v1`) under standard Lean axioms, built directly on
`Metric.paschHausdorffUpperOn` from `PaperLib.Analysis.LipschitzEnvelope.Basic`.

## Main declarations

- `Papers.arxiv_2402_01058.bddAbove_paschHausdorffUpper_of_lip`: finiteness (boundedness above)
  of `y ↦ f y - L * dist x y` on nonempty `C ⊆ D` under pairwise `L`-Lipschitz control between `D`
  and `C`.
- `Papers.arxiv_2402_01058.paschHausdorffUpperOn_eq_of_mem`: exact interpolation `F x = f x` on
  `C`.
- `Papers.arxiv_2402_01058.paschHausdorffUpperOn_le_of_mem`: domination `F x ≤ f x` on `D`.
- `Papers.arxiv_2402_01058.lipschitzWith_paschHausdorffUpperOn_of_lip`: global `L`-Lipschitz
  regularity of `F` on `E`.
- `Papers.arxiv_2402_01058.abs_paschHausdorffUpperOn_sub_le`: pointwise approximation bound
  `|F x - f x| ≤ 2 * L * sInf ((fun y ↦ dist x y) '' C)` on `D`.
- `Papers.arxiv_2402_01058.paschHausdorffUpperOn_univ_summary`: full-domain (`D = E`) corollary
  and `Papers.arxiv_2402_01058.paschHausdorffUpperOn_univ_item3_counterexample` showing that item
  (3) of the full-domain corollary requires `|F x - F y|` rather than `|F x - f y|`.

## Source correspondence

From `main.tex` (`arXiv:2402.01058v1`):
- Appendix A.5, Lemma `\label{capF_lemma}`: `paschHausdorffUpperOn_eq_of_mem`,
  `paschHausdorffUpperOn_le_of_mem`, `bddAbove_paschHausdorffUpper_of_lip`,
  `lipschitzWith_paschHausdorffUpperOn_of_lip`, `abs_paschHausdorffUpperOn_sub_le`.
- Appendix A.5, Corollary `\label{9.7.6.1}`: `paschHausdorffUpperOn_univ_summary` (with item (3)
  repaired to `|F x - F y| ≤ L * dist x y`, witnessed by
  `paschHausdorffUpperOn_univ_item3_counterexample`).

## Formalization Notes

- In Appendix A.5, Corollary `\label{9.7.6.1}`, item (3) (line 2879) states
  `|F(x) - f(y)| ≤ L d(x, y)` for all `x, y ∈ E`, whereas `f` is only assumed `L`-Lipschitz
  between `E` and `C` (and the proof at line 2886 cites Lemma `\label{capF_lemma}`, which proves
  `|F(x) - F(y)| ≤ L d(x, y)`). Formalized with `|F x - F y| ≤ L * dist x y` and a concrete
  counterexample on `ℝ` (`paschHausdorffUpperOn_univ_item3_counterexample`).
-/

public section

namespace Papers.arxiv_2402_01058

open Set Metric PaperLib.Metric
open scoped NNReal

section PaschHausdorffPaper

variable {E : Type*} [PseudoMetricSpace E]

/-- Under pairwise `L`-Lipschitz control between `D` and nonempty `C ⊆ D`, the upper envelope
image `{f y - L * dist x y | y ∈ C}` is bounded above for every `x ∈ E` (so `paschHausdorffUpperOn`
is finite everywhere on `E`). -/
theorem bddAbove_paschHausdorffUpper_of_lip {L : ℝ} (hL : 0 ≤ L) {D C : Set E} {f : E → ℝ}
    (hC : C.Nonempty) (hCD : C ⊆ D) (hLip : ∀ x ∈ D, ∀ y ∈ C, |f x - f y| ≤ L * dist x y)
    (x : E) :
    BddAbove ((fun y ↦ f y - L * dist x y) '' C) := by
  obtain ⟨z, hz⟩ := hC
  refine ⟨f z + L * dist x z, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  have hzy : f y - f z ≤ L * dist z y := by
    have habs := hLip z (hCD hz) y hy
    rw [abs_sub_comm] at habs
    exact (abs_le.mp habs).2
  have htri : dist z y ≤ dist x z + dist x y := by
    rw [dist_comm x z]
    exact dist_triangle z x y
  have hmul : L * dist z y ≤ L * (dist x z + dist x y) := mul_le_mul_of_nonneg_left htri hL
  linarith

/-- On `D`, the upper Pasch–Hausdorff envelope `F x = sup_{y ∈ C} (f y - L * dist x y)` satisfies
`F x ≤ f x`. -/
theorem paschHausdorffUpperOn_le_of_mem {L : ℝ} {D C : Set E} {f : E → ℝ}
    (hC : C.Nonempty) (hLip : ∀ x ∈ D, ∀ y ∈ C, |f x - f y| ≤ L * dist x y)
    {x : E} (hx : x ∈ D) :
    paschHausdorffUpperOn L C f x ≤ f x := by
  rw [paschHausdorffUpperOn_apply]
  refine csSup_le (hC.image _) ?_
  rintro _ ⟨y, hy, rfl⟩
  have hle := (abs_le.mp (hLip x hx y hy)).1
  linarith

/-- On `C`, the upper Pasch–Hausdorff envelope `F x = sup_{y ∈ C} (f y - L * dist x y)` interpolates
`f` exactly: `F x = f x`. -/
theorem paschHausdorffUpperOn_eq_of_mem {L : ℝ} (hL : 0 ≤ L) {D C : Set E} {f : E → ℝ}
    (hCD : C ⊆ D) (hLip : ∀ x ∈ D, ∀ y ∈ C, |f x - f y| ≤ L * dist x y)
    {x : E} (hx : x ∈ C) :
    paschHausdorffUpperOn L C f x = f x := by
  refine le_antisymm (paschHausdorffUpperOn_le_of_mem ⟨x, hx⟩ hLip (hCD hx)) ?_
  rw [paschHausdorffUpperOn_apply]
  have hle : f x - L * dist x x ≤ sSup ((fun y ↦ f y - L * dist x y) '' C) :=
    le_csSup (bddAbove_paschHausdorffUpper_of_lip hL ⟨x, hx⟩ hCD hLip x) ⟨x, hx, rfl⟩
  simpa [dist_self] using hle

/-- The upper Pasch–Hausdorff envelope `F x = sup_{y ∈ C} (f y - L * dist x y)` is globally
`L`-Lipschitz on `E` (when `0 ≤ L`). -/
theorem lipschitzWith_paschHausdorffUpperOn_of_lip {L : ℝ} (hL : 0 ≤ L) {D C : Set E} {f : E → ℝ}
    (hC : C.Nonempty) (hCD : C ⊆ D) (hLip : ∀ x ∈ D, ∀ y ∈ C, |f x - f y| ≤ L * dist x y) :
    LipschitzWith L.toNNReal (paschHausdorffUpperOn L C f) := by
  refine LipschitzWith.of_le_add_mul' L fun x₁ x₂ ↦ ?_
  rw [paschHausdorffUpperOn_apply L C f x₁]
  refine csSup_le (hC.image _) ?_
  rintro _ ⟨y, hy, rfl⟩
  have hle : f y - L * dist x₂ y ≤ paschHausdorffUpperOn L C f x₂ := by
    rw [paschHausdorffUpperOn_apply]
    exact le_csSup (bddAbove_paschHausdorffUpper_of_lip hL hC hCD hLip x₂) ⟨y, hy, rfl⟩
  have htri : dist x₂ y ≤ dist x₁ x₂ + dist x₁ y := by
    rw [dist_comm x₁ x₂]
    exact dist_triangle x₂ x₁ y
  have hmul : L * dist x₂ y ≤ L * (dist x₁ x₂ + dist x₁ y) := mul_le_mul_of_nonneg_left htri hL
  linarith

/-- Pointwise approximation error bound for the upper Pasch–Hausdorff envelope on `D`:
`|F x - f x| ≤ 2 * L * sInf ((fun y ↦ dist x y) '' C)`. -/
theorem abs_paschHausdorffUpperOn_sub_le {L : ℝ} (hL : 0 ≤ L) {D C : Set E} {f : E → ℝ}
    (hC : C.Nonempty) (hCD : C ⊆ D) (hLip : ∀ x ∈ D, ∀ y ∈ C, |f x - f y| ≤ L * dist x y)
    {x : E} (hx : x ∈ D) :
    |paschHausdorffUpperOn L C f x - f x| ≤ 2 * L * sInf ((fun y ↦ dist x y) '' C) := by
  have hF_lip := lipschitzWith_paschHausdorffUpperOn_of_lip hL hC hCD hLip
  have hpt : ∀ y ∈ C, |paschHausdorffUpperOn L C f x - f x| ≤ 2 * L * dist x y := by
    intro y hy
    have hFy : paschHausdorffUpperOn L C f y = f y :=
      paschHausdorffUpperOn_eq_of_mem hL hCD hLip hy
    have h1 : |paschHausdorffUpperOn L C f x - paschHausdorffUpperOn L C f y| ≤ L * dist x y := by
      have hd := hF_lip.dist_le_mul x y
      rwa [Real.dist_eq, Real.coe_toNNReal L hL] at hd
    have h2 : |f y - f x| ≤ L * dist x y := by
      rw [abs_sub_comm]
      exact hLip x hx y hy
    calc
      |paschHausdorffUpperOn L C f x - f x|
          = |(paschHausdorffUpperOn L C f x - paschHausdorffUpperOn L C f y) + (f y - f x)| := by
            rw [hFy]; ring_nf
      _ ≤ |paschHausdorffUpperOn L C f x - paschHausdorffUpperOn L C f y| + |f y - f x| :=
            abs_add_le _ _
      _ ≤ L * dist x y + L * dist x y := add_le_add h1 h2
      _ = 2 * L * dist x y := by ring
  rcases eq_or_lt_of_le hL with rfl | hLpos
  · obtain ⟨y₀, hy₀⟩ := hC
    have h0 := hpt y₀ hy₀
    simp only [zero_mul, mul_zero] at h0 ⊢
    exact h0
  · have h2Lpos : 0 < 2 * L := by linarith
    rw [← div_le_iff₀' h2Lpos]
    refine le_csInf (hC.image _) ?_
    rintro _ ⟨y, hy, rfl⟩
    rw [div_le_iff₀' h2Lpos]
    exact hpt y hy

/-- Full-domain (`D = E`) summary for the upper Pasch–Hausdorff envelope:
exact interpolation on `C`, global domination `F x ≤ f x`, global `L`-Lipschitz continuity
`|F x - F y| ≤ L * dist x y`, and distance-to-`C` approximation bound on `E`. -/
theorem paschHausdorffUpperOn_univ_summary {L : ℝ} (hL : 0 ≤ L) {C : Set E} {f : E → ℝ}
    (hC : C.Nonempty) (hLip : ∀ x : E, ∀ y ∈ C, |f x - f y| ≤ L * dist x y) :
    (∀ x ∈ C, paschHausdorffUpperOn L C f x = f x) ∧
    (∀ x : E, paschHausdorffUpperOn L C f x ≤ f x) ∧
    (∀ x y : E, |paschHausdorffUpperOn L C f x - paschHausdorffUpperOn L C f y| ≤ L * dist x y) ∧
    (∀ x : E, |paschHausdorffUpperOn L C f x - f x| ≤ 2 * L * sInf ((fun y ↦ dist x y) '' C)) := by
  have hLip' : ∀ x ∈ (Set.univ : Set E), ∀ y ∈ C, |f x - f y| ≤ L * dist x y :=
    fun x _ y hy ↦ hLip x y hy
  refine ⟨fun x hx ↦ paschHausdorffUpperOn_eq_of_mem hL (subset_univ C) hLip' hx,
    fun x ↦ paschHausdorffUpperOn_le_of_mem hC hLip' (mem_univ x),
    fun x y ↦ ?_,
    fun x ↦ abs_paschHausdorffUpperOn_sub_le hL hC (subset_univ C) hLip' (mem_univ x)⟩
  have hF_lip := lipschitzWith_paschHausdorffUpperOn_of_lip hL hC (subset_univ C) hLip'
  have hd := hF_lip.dist_le_mul x y
  rwa [Real.dist_eq, Real.coe_toNNReal L hL] at hd

/-- Counterexample showing that `|F x - f y| ≤ L * dist x y` for all `x, y ∈ E` fails on `E \ C`
when `f` is only `L`-Lipschitz between `E` and `C`, whereas `|F x - F y| ≤ L * dist x y` holds. -/
theorem paschHausdorffUpperOn_univ_item3_counterexample :
    ∃ (L : ℝ) (C : Set ℝ) (f : ℝ → ℝ) (x y : ℝ),
      0 ≤ L ∧ C.Nonempty ∧
      (∀ u : ℝ, ∀ v ∈ C, |f u - f v| ≤ L * dist u v) ∧
      ¬ (|paschHausdorffUpperOn L C f x - f y| ≤ L * dist x y) := by
  refine ⟨1, {0}, (fun u : ℝ ↦ if u = 2 then (1 : ℝ) else 0), 1, 2, zero_le_one,
    ⟨0, mem_singleton 0⟩, ?_, ?_⟩
  · intro u v hv
    rw [mem_singleton_iff] at hv
    subst hv
    by_cases hu : u = 2
    · subst hu
      norm_num [Real.dist_eq]
    · dsimp only
      rw [ite_eq_right_iff.mpr (fun h ↦ (hu h).elim),
        ite_eq_right_iff.mpr (fun h ↦ by norm_num at h)]
      simp [Real.dist_eq]
  · have hF1 : paschHausdorffUpperOn 1 ({0} : Set ℝ)
        (fun u : ℝ ↦ if u = 2 then (1 : ℝ) else 0) 1 = -1 := by
      simp [paschHausdorffUpperOn_apply, Real.dist_eq]
    rw [hF1]
    simp [Real.dist_eq]
    norm_num

end PaschHausdorffPaper

end Papers.arxiv_2402_01058
