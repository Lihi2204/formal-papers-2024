module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Toon Ingelaere, Vince Maes, Giovanni
   Samaey, "Cell Escape Probabilities for Markov Processes on a Grid", arXiv:2404.00314 (v1),
   https://arxiv.org/abs/2404.00314v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_00314.GeneralFramework

/-!
# Conditional Escape Probability for One-Dimensional Linear Mesh Elements

Formalization of Section 3.1 of Toon Ingelaere, Vince Maes, and Giovanni Samaey,
*Cell Escape Probabilities for Markov Processes on a Grid* (`arXiv:2404.00314v1`).

## Main declarations

- `Papers.arxiv_2404_00314.unitIntervalCell`: reference 1D unit interval $U_1 = [0, 1]$.
- `Papers.arxiv_2404_00314.lineCell`: general 1D linear cell $[a, a + l]$.
- `Papers.arxiv_2404_00314.volume_real_lineCell_inter_translateBack`: exact intersection length
  $V(\Omega_j \cap (\Omega_j - \Delta x)) = \max(0, l - |\Delta x|)$.
- `Papers.arxiv_2404_00314.condEscapeProb_lineCell`: conditional escape probability
  $P(x_{k+1} \notin \Omega_j \mid x_k \in \Omega_j, \Delta x)
    = \text{if } |\Delta x| \le l \text{ then } |\Delta x| / l \text{ else } 1$.
- `Papers.arxiv_2404_00314.condEscapeProb_unitIntervalCell`: unit-interval specialization
  $l = 1$.

## Source correspondence

- Section 3.1: intersection length formula (lines 320–323) and
  conditional escape probability formula (lines 327–330) for one-dimensional line segments.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2404_00314

open MeasureTheory Set

/-- Reference one-dimensional unit cell $U_1 = [0, 1] \subset \mathbb{R}$. -/
def unitIntervalCell : Set ℝ :=
  Icc 0 1

/-- One-dimensional linear mesh element $\Omega_j = [a, a + l] \subset \mathbb{R}$ of length
$l$ starting at $a$. -/
def lineCell (a l : ℝ) : Set ℝ :=
  Icc a (a + l)

lemma unitIntervalCell_def : unitIntervalCell = Icc 0 1 := rfl

lemma lineCell_def (a l : ℝ) : lineCell a l = Icc a (a + l) := rfl

lemma lineCell_zero_one : lineCell 0 1 = unitIntervalCell := by
  simp [lineCell, unitIntervalCell]

lemma measurableSet_lineCell (a l : ℝ) : MeasurableSet (lineCell a l) :=
  measurableSet_Icc

lemma measurableSet_unitIntervalCell : MeasurableSet unitIntervalCell :=
  measurableSet_Icc

lemma volume_lineCell_ne_top (a l : ℝ) : volume (lineCell a l) ≠ ⊤ := by
  simp [lineCell, Real.volume_Icc]

@[simp]
lemma volume_real_lineCell {a l : ℝ} (hl : 0 ≤ l) :
    volume.real (lineCell a l) = l := by
  simp [lineCell, measureReal_def, Real.volume_Icc, hl]

@[simp]
lemma volume_real_unitIntervalCell :
    volume.real unitIntervalCell = 1 := by
  rw [← lineCell_zero_one]
  exact volume_real_lineCell zero_le_one

/-- Set-theoretic intersection of a 1D interval $[a, a + l]$ with its backward translate
$[a, a + l] - \delta = [a - \delta, a + l - \delta]$. -/
lemma lineCell_inter_translateBack (a l δ : ℝ) :
    lineCell a l ∩ translateBack (lineCell a l) δ =
      Icc (max a (a - δ)) (min (a + l) (a + l - δ)) := by
  ext x
  simp only [lineCell, mem_inter_iff, mem_translateBack, mem_Icc, max_le_iff, le_min_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    exact ⟨⟨h1, by linarith⟩, ⟨h2, by linarith⟩⟩
  · rintro ⟨⟨h1, h3⟩, ⟨h2, h4⟩⟩
    exact ⟨⟨h1, h2⟩, ⟨by linarith, by linarith⟩⟩

/-- Intersection length formula for a 1D linear cell of length $l > 0$ (Section 3.1, eq. (18)):
$V(\Omega_j \cap (\Omega_j - \Delta x)) = \text{if } |\Delta x| \le l \text{ then } l - |\Delta x|
\text{ else } 0$. -/
theorem volume_real_lineCell_inter_translateBack {a l : ℝ} (hl : 0 < l) (δ : ℝ) :
    volume.real (lineCell a l ∩ translateBack (lineCell a l) δ) =
      if |δ| ≤ l then l - |δ| else 0 := by
  rw [lineCell_inter_translateBack, measureReal_def, Real.volume_Icc]
  split_ifs with hδ
  · have h_sub : min (a + l) (a + l - δ) - max a (a - δ) = l - |δ| := by
      rcases le_total 0 δ with h0 | h0
      · rw [abs_of_nonneg h0, min_eq_right (by linarith), max_eq_left (by linarith)]
        ring
      · rw [abs_of_nonpos h0, min_eq_left (by linarith), max_eq_right (by linarith)]
        ring
    rw [h_sub, ENNReal.toReal_ofReal (by linarith)]
  · push Not at hδ
    have h_le : min (a + l) (a + l - δ) - max a (a - δ) ≤ 0 := by
      rcases le_total 0 δ with h0 | h0
      · rw [abs_of_nonneg h0] at hδ
        rw [min_eq_right (by linarith), max_eq_left (by linarith)]
        linarith
      · rw [abs_of_nonpos h0] at hδ
        rw [min_eq_left (by linarith), max_eq_right (by linarith)]
        linarith
    rw [ENNReal.ofReal_of_nonpos h_le, ENNReal.toReal_zero]

/-- Conditional escape probability for a 1D linear mesh element $\Omega_j = [a, a + l]$ of length
$l > 0$ (Section 3.1, eq. (19)):
$P(x_{k+1} \notin \Omega_j \mid x_k \in \Omega_j, \Delta x_k)
  = \text{if } |\Delta x_k| \le l \text{ then } |\Delta x_k| / l \text{ else } 1$. -/
theorem condEscapeProb_lineCell {a l : ℝ} (hl : 0 < l) (δ : ℝ) :
    condEscapeProb (lineCell a l) δ =
      if |δ| ≤ l then |δ| / l else 1 := by
  rw [condEscapeProb_eq_one_sub_condTransitionProb (measurableSet_lineCell a l)
    (by rw [volume_real_lineCell hl.le]; exact hl) (volume_lineCell_ne_top a l) δ,
    condTransitionProb_def, volume_real_lineCell hl.le,
    volume_real_lineCell_inter_translateBack hl δ]
  split_ifs with hδ
  · rw [sub_div, div_self hl.ne']
    ring
  · rw [zero_div, sub_zero]

/-- Conditional escape probability for the 1D reference unit interval $U_1 = [0, 1]$:
$P(\xi_{k+1} \notin U_1 \mid \xi_k \in U_1, \Delta\xi_k)
  = \text{if } |\Delta\xi_k| \le 1 \text{ then } |\Delta\xi_k| \text{ else } 1$. -/
theorem condEscapeProb_unitIntervalCell (δ : ℝ) :
    condEscapeProb unitIntervalCell δ =
      if |δ| ≤ 1 then |δ| else 1 := by
  rw [← lineCell_zero_one, condEscapeProb_lineCell zero_lt_one δ]
  simp only [div_one]

end Papers.arxiv_2404_00314
