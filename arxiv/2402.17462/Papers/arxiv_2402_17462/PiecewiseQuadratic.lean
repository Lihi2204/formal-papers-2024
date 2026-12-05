module

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Xinpeng Li, Jingxu Niu, Ke Zhou, "On the upper and lower covariances under multiple
probabilities", arXiv:2402.17462 (v1), https://arxiv.org/abs/2402.17462. Original paper copyright
(c) 2024 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv-2402.17462/README.md.
-/

public import Mathlib.Analysis.Normed.Order.Lattice

import Mathlib.Tactic.Positivity

/-!
# Piecewise-Quadratic Minimax and Pairwise Reduction

Closed-form finite-dimensional 1D and 2D piecewise-quadratic minimax theory underlying upper and
lower covariance computation under finitely many probability measures (declared inside
`namespace Papers.«arxiv-2402.17462»`):

* **1D piecewise-quadratic minimax**: closed-form global minimum of the finite upper envelope
  $\alpha \mapsto \max_{1 \le i \le K} (\alpha^2 - 2\mu_i\alpha + d_i)$ via vertex values
  $d_i - \mu_i^2$ and clamped pairwise intersection points (`pairQuadEval`, `pairQuadClamp`,
  `isLeast_range_max_quad`, `isLeast_range_sup'_quad_of_two_le`, `sInf_range_sup'_quad_of_two_le`,
  `isLeast_range_sup'_quad`, `sInf_range_sup'_quad`).
* **2D max-min-max pairwise reduction**: reduction of
  $\sup_{\beta \in \mathbb{R}} \inf_{\alpha \in \mathbb{R}} \max_{1 \le i \le K}
  (\alpha^2 - 2 u_i \alpha - \beta^2 + 2 v_i \beta + \kappa_i)$ for $K \ge 2$ to the maximum over
  strict index pairs $i < j$ of the corresponding two-branch max-min-max values.

## Main declarations (in `Papers.«arxiv-2402.17462»`)

* `pairQuadEval`, `pairQuadClamp`, `isLeast_range_max_quad`, `sInf_range_max_quad`,
  `bddBelow_range_sup'_quad`, `isLeast_range_sup'_quad_of_two_le`, `sInf_range_sup'_quad_of_two_le`,
  `isLeast_range_sup'_quad`, `sInf_range_sup'_quad`.
* `bddBelow_range_sup'_saddleQuad`, `bddAbove_range_sInf_sup'_saddleQuad`,
  `isGreatest_range_sInf_sup'_saddleQuad`, `sInf_range_sup'_saddleQuad_eq_sup'_pairs`,
  `sSup_sInf_sup'_saddleQuad_eq_sup'_pairs`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2402.17462v1`):

* `\label{lem_minmax}` (lines 739–752): `pairQuadEval`, `pairQuadClamp`,
  `isLeast_range_max_quad`, `sInf_range_max_quad`, `bddBelow_range_sup'_quad`,
  `isLeast_range_sup'_quad_of_two_le`, `sInf_range_sup'_quad_of_two_le`,
  `isLeast_range_sup'_quad`, `sInf_range_sup'_quad`.
* Pairwise max-min-max proof reduction of `\label{lem_ucov}` (lines 771–797):
  `bddBelow_range_sup'_saddleQuad`, `bddAbove_range_sInf_sup'_saddleQuad`,
  `isGreatest_range_sInf_sup'_saddleQuad`, `sInf_range_sup'_saddleQuad_eq_sup'_pairs`,
  `sSup_sInf_sup'_saddleQuad_eq_sup'_pairs`.
-/

@[expose] public section

namespace Papers.arxiv_2402_17462

/-! ### 1. One-dimensional piecewise-quadratic minimax -/

section PairwiseQuadratic

/-- Monic quadratic branch evaluation $h_i(x) = x^2 - 2 \mu_i x + d_i$. -/
noncomputable def pairQuadEval (μ_i d_i x : ℝ) : ℝ :=
  x ^ 2 - 2 * μ_i * x + d_i

/-- Unapplied definitional formula for `Papers.«arxiv-2402.17462».pairQuadEval`. -/
theorem pairQuadEval_def (μ_i d_i : ℝ) :
    pairQuadEval μ_i d_i = fun x ↦ x ^ 2 - 2 * μ_i * x + d_i :=
  rfl

@[simp, grind =]
theorem pairQuadEval_apply (μ_i d_i x : ℝ) :
    pairQuadEval μ_i d_i x = x ^ 2 - 2 * μ_i * x + d_i :=
  rfl

/-- Evaluating `pairQuadEval μ_i d_i` at its vertex $x = \mu_i$ yields $d_i - \mu_i^2$. -/
theorem pairQuadEval_self (μ_i d_i : ℝ) :
    pairQuadEval μ_i d_i μ_i = d_i - μ_i ^ 2 := by
  rw [pairQuadEval_apply]
  ring

/-- Clamped intersection point $\mu_{ij}$ of two monic quadratics $x^2 - 2\mu_i x + d_i$ and
$x^2 - 2\mu_j x + d_j$: equal to $\mu_i$ when $\mu_i = \mu_j$, and otherwise equal to
$\frac{d_j - d_i}{2(\mu_j - \mu_i)}$ clamped to $[\min(\mu_i, \mu_j), \max(\mu_i, \mu_j)]$. -/
noncomputable def pairQuadClamp (μ_i d_i μ_j d_j : ℝ) : ℝ :=
  if μ_i = μ_j then μ_i
  else ((min μ_i μ_j) ⊔ ((d_j - d_i) / (2 * (μ_j - μ_i)))) ⊓ (max μ_i μ_j)

/-- Definitional formula for `Papers.«arxiv-2402.17462».pairQuadClamp`. -/
theorem pairQuadClamp_def (μ_i d_i μ_j d_j : ℝ) :
    pairQuadClamp μ_i d_i μ_j d_j =
      if μ_i = μ_j then μ_i
      else ((min μ_i μ_j) ⊔ ((d_j - d_i) / (2 * (μ_j - μ_i)))) ⊓ (max μ_i μ_j) :=
  rfl

@[simp, grind =]
theorem pairQuadClamp_apply (μ_i d_i μ_j d_j : ℝ) :
    pairQuadClamp μ_i d_i μ_j d_j =
      if μ_i = μ_j then μ_i
      else ((min μ_i μ_j) ⊔ ((d_j - d_i) / (2 * (μ_j - μ_i)))) ⊓ (max μ_i μ_j) :=
  rfl

/-- Simplification of `pairQuadClamp` when $\mu_i = \mu_j$. -/
theorem pairQuadClamp_of_eq {μ_i d_i μ_j d_j : ℝ} (h : μ_i = μ_j) :
    pairQuadClamp μ_i d_i μ_j d_j = μ_i := by
  simp [h]

/-- Simplification of `pairQuadClamp` when $\mu_i \ne \mu_j$. -/
theorem pairQuadClamp_of_ne {μ_i d_i μ_j d_j : ℝ} (h : μ_i ≠ μ_j) :
    pairQuadClamp μ_i d_i μ_j d_j =
      ((min μ_i μ_j) ⊔ ((d_j - d_i) / (2 * (μ_j - μ_i)))) ⊓ (max μ_i μ_j) := by
  simp [h]

/-- The clamped intersection point lies in $[\min(\mu_i, \mu_j), \max(\mu_i, \mu_j)]$. -/
theorem pairQuadClamp_mem_Icc (μ_i d_i μ_j d_j : ℝ) :
    pairQuadClamp μ_i d_i μ_j d_j ∈ Set.Icc (min μ_i μ_j) (max μ_i μ_j) := by
  rw [pairQuadClamp_def]
  split_ifs with h
  · subst h
    simp
  · refine ⟨?_, inf_le_right⟩
    exact le_inf (le_sup_left) (min_le_max)

private lemma quad_lower_bound (μ d α : ℝ) : d - μ ^ 2 ≤ α ^ 2 - 2 * μ * α + d := by
  linarith [sq_nonneg (α - μ)]

private lemma quad_sub_quad_eq_of_ne {μ₁ μ₂ : ℝ} (d₁ d₂ : ℝ) (hne : μ₁ ≠ μ₂) (x : ℝ) :
    (x ^ 2 - 2 * μ₁ * x + d₁) - (x ^ 2 - 2 * μ₂ * x + d₂) =
      2 * (μ₂ - μ₁) * (x - (d₂ - d₁) / (2 * (μ₂ - μ₁))) := by
  have hsub : 2 * (μ₂ - μ₁) ≠ 0 := mul_ne_zero two_ne_zero (sub_ne_zero.mpr hne.symm)
  field_simp [hsub]; ring

private lemma isLeast_range_max_quad_of_lt {μ₁ d₁ μ₂ d₂ : ℝ} (hlt : μ₁ < μ₂) :
    IsLeast
      (Set.range fun α : ℝ ↦ max (α ^ 2 - 2 * μ₁ * α + d₁) (α ^ 2 - 2 * μ₂ * α + d₂))
      (max (max (d₁ - μ₁ ^ 2) (d₂ - μ₂ ^ 2))
        (pairQuadEval μ₁ d₁ (pairQuadClamp μ₁ d₁ μ₂ d₂))) := by
  set M : ℝ → ℝ := fun α ↦ max (α ^ 2 - 2 * μ₁ * α + d₁) (α ^ 2 - 2 * μ₂ * α + d₂)
  set r : ℝ := (d₂ - d₁) / (2 * (μ₂ - μ₁))
  have hclamp : pairQuadClamp μ₁ d₁ μ₂ d₂ = (μ₁ ⊔ r) ⊓ μ₂ := by
    rw [pairQuadClamp_of_ne hlt.ne, min_eq_left hlt.le, max_eq_right hlt.le]
  rcases le_or_gt r μ₁ with hr_le | hr_gt
  · have hc : pairQuadClamp μ₁ d₁ μ₂ d₂ = μ₁ := by
      rw [hclamp, sup_eq_left.mpr hr_le, inf_eq_left.mpr hlt.le]
    have hdiff := quad_sub_quad_eq_of_ne d₁ d₂ hlt.ne μ₁
    have hq2_le : μ₁ ^ 2 - 2 * μ₂ * μ₁ + d₂ ≤ d₁ - μ₁ ^ 2 := by nlinarith
    have hd2_le : d₂ - μ₂ ^ 2 ≤ d₁ - μ₁ ^ 2 := (quad_lower_bound μ₂ d₂ μ₁).trans hq2_le
    rw [hc, pairQuadEval_self, max_eq_left hd2_le, max_self]
    refine ⟨⟨μ₁, ?_⟩, fun _ ⟨α, hα⟩ ↦ hα ▸ (quad_lower_bound μ₁ d₁ α).trans (le_max_left _ _)⟩
    dsimp only [M]; rw [show μ₁ ^ 2 - 2 * μ₁ * μ₁ + d₁ = d₁ - μ₁ ^ 2 by ring, max_eq_left hq2_le]
  · rcases le_or_gt r μ₂ with hr_le_max | hr_gt_max
    · have hc : pairQuadClamp μ₁ d₁ μ₂ d₂ = r := by
        rw [hclamp, sup_eq_right.mpr hr_gt.le, inf_eq_left.mpr hr_le_max]
      have hdiff := quad_sub_quad_eq_of_ne d₁ d₂ hlt.ne r
      have heq_r : r ^ 2 - 2 * μ₁ * r + d₁ = r ^ 2 - 2 * μ₂ * r + d₂ := by linarith
      have hd1_le : d₁ - μ₁ ^ 2 ≤ pairQuadEval μ₁ d₁ r := quad_lower_bound μ₁ d₁ r
      have hd2_le : d₂ - μ₂ ^ 2 ≤ pairQuadEval μ₁ d₁ r := by
        rw [pairQuadEval_apply, heq_r]; exact quad_lower_bound μ₂ d₂ r
      rw [hc, max_eq_right (max_le hd1_le hd2_le)]
      refine ⟨⟨r, by dsimp only [M]; rw [pairQuadEval_apply, heq_r, max_self]⟩, ?_⟩
      rintro _ ⟨α, rfl⟩
      set t : ℝ := (r - μ₁) / (μ₂ - μ₁)
      have hsub : μ₂ - μ₁ ≠ 0 := sub_ne_zero.mpr hlt.ne.symm
      have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
      have ht1 : t ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      have hconv_μ : (1 - t) * μ₁ + t * μ₂ = r := by dsimp only [t]; field_simp [hsub]; ring
      have h1 : (1 - t) * (α ^ 2 - 2 * μ₁ * α + d₁) ≤ (1 - t) * M α :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith)
      have h2 : t * (α ^ 2 - 2 * μ₂ * α + d₂) ≤ t * M α :=
        mul_le_mul_of_nonneg_left (le_max_right _ _) ht0
      have hid :
          (1 - t) * (α ^ 2 - 2 * μ₁ * α + d₁) + t * (α ^ 2 - 2 * μ₂ * α + d₂) =
            (α - r) ^ 2 + pairQuadEval μ₁ d₁ r := by
        rw [pairQuadEval_apply]
        calc (1 - t) * (α ^ 2 - 2 * μ₁ * α + d₁) + t * (α ^ 2 - 2 * μ₂ * α + d₂)
            = α ^ 2 - 2 * ((1 - t) * μ₁ + t * μ₂) * α + ((1 - t) * d₁ + t * d₂) := by ring
          _ = (α - r) ^ 2 + (r ^ 2 - 2 * ((1 - t) * μ₁ + t * μ₂) * r +
                ((1 - t) * d₁ + t * d₂)) := by rw [hconv_μ]; ring
          _ = (α - r) ^ 2 + ((1 - t) * (r ^ 2 - 2 * μ₁ * r + d₁) +
                t * (r ^ 2 - 2 * μ₂ * r + d₂)) := by ring
          _ = (α - r) ^ 2 + (r ^ 2 - 2 * μ₁ * r + d₁) := by rw [← heq_r]; ring
      linarith [sq_nonneg (α - r)]
    · have hc : pairQuadClamp μ₁ d₁ μ₂ d₂ = μ₂ := by
        rw [hclamp, sup_eq_right.mpr (hlt.trans hr_gt_max).le, inf_eq_right.mpr hr_gt_max.le]
      have hdiff := quad_sub_quad_eq_of_ne d₁ d₂ hlt.ne μ₂
      have hq1_le : pairQuadEval μ₁ d₁ μ₂ ≤ d₂ - μ₂ ^ 2 := by rw [pairQuadEval_apply]; nlinarith
      have hd1_le : d₁ - μ₁ ^ 2 ≤ d₂ - μ₂ ^ 2 :=
        (quad_lower_bound μ₁ d₁ μ₂).trans (by rw [← pairQuadEval_apply]; exact hq1_le)
      rw [hc, max_eq_right hd1_le, max_eq_left hq1_le]
      refine ⟨⟨μ₂, ?_⟩, fun _ ⟨α, hα⟩ ↦ hα ▸ (quad_lower_bound μ₂ d₂ α).trans (le_max_right _ _)⟩
      dsimp only [M]
      rw [show μ₂ ^ 2 - 2 * μ₂ * μ₂ + d₂ = d₂ - μ₂ ^ 2 by ring, max_eq_right]
      simpa only [pairQuadEval_apply] using hq1_le

/-- **Two-branch piecewise-quadratic global minimum**: for any real parameters
$\mu_1, d_1, \mu_2, d_2 \in \mathbb{R}$ (in arbitrary order of $\mu_1$ and $\mu_2$), the upper
envelope $\alpha \mapsto \max(\alpha^2 - 2\mu_1\alpha + d_1, \alpha^2 - 2\mu_2\alpha + d_2)$
attains its global minimum on $\mathbb{R}$ with least value
$\max(\max(d_1 - \mu_1^2, d_2 - \mu_2^2), h_1(\mu_{12}))$. -/
theorem isLeast_range_max_quad (μ₁ d₁ μ₂ d₂ : ℝ) :
    IsLeast
      (Set.range fun α : ℝ ↦ max (α ^ 2 - 2 * μ₁ * α + d₁) (α ^ 2 - 2 * μ₂ * α + d₂))
      (max (max (d₁ - μ₁ ^ 2) (d₂ - μ₂ ^ 2))
        (pairQuadEval μ₁ d₁ (pairQuadClamp μ₁ d₁ μ₂ d₂))) := by
  rcases lt_trichotomy μ₁ μ₂ with hlt | heq | hgt
  · exact isLeast_range_max_quad_of_lt hlt
  · subst heq
    have heval : pairQuadEval μ₁ d₁ (pairQuadClamp μ₁ d₁ μ₁ d₂) = d₁ - μ₁ ^ 2 := by
      simp [pairQuadEval_apply]; ring
    rw [heval, max_eq_left (le_max_left _ _)]
    refine ⟨⟨μ₁, ?_⟩, fun _ ⟨α, hα⟩ ↦ hα ▸ max_le
      ((quad_lower_bound μ₁ d₁ α).trans (le_max_left _ _))
      ((quad_lower_bound μ₁ d₂ α).trans (le_max_right _ _))⟩
    dsimp only
    rw [show μ₁ ^ 2 - 2 * μ₁ * μ₁ + d₁ = d₁ - μ₁ ^ 2 by ring,
      show μ₁ ^ 2 - 2 * μ₁ * μ₁ + d₂ = d₂ - μ₁ ^ 2 by ring]
  · have hsw :
        (Set.range fun α : ℝ ↦ max (α ^ 2 - 2 * μ₁ * α + d₁) (α ^ 2 - 2 * μ₂ * α + d₂)) =
          (Set.range fun α : ℝ ↦ max (α ^ 2 - 2 * μ₂ * α + d₂) (α ^ 2 - 2 * μ₁ * α + d₁)) := by
      ext z; simp only [Set.mem_range]; exact exists_congr fun α ↦ by rw [max_comm]
    have hgt_least := isLeast_range_max_quad_of_lt (d₁ := d₂) (d₂ := d₁) hgt
    rw [← hsw] at hgt_least
    have hc_symm : pairQuadClamp μ₁ d₁ μ₂ d₂ = pairQuadClamp μ₂ d₂ μ₁ d₁ := by
      rw [pairQuadClamp_of_ne hgt.ne', pairQuadClamp_of_ne hgt.ne, min_comm μ₁ μ₂, max_comm μ₁ μ₂]
      rw [show (d₂ - d₁) / (2 * (μ₂ - μ₁)) = (d₁ - d₂) / (2 * (μ₁ - μ₂)) by
        rw [← neg_div_neg_eq]; congr 1 <;> ring]
    have hval_eq :
        max (max (d₁ - μ₁ ^ 2) (d₂ - μ₂ ^ 2)) (pairQuadEval μ₁ d₁ (pairQuadClamp μ₁ d₁ μ₂ d₂)) =
          max (max (d₂ - μ₂ ^ 2) (d₁ - μ₁ ^ 2))
            (pairQuadEval μ₂ d₂ (pairQuadClamp μ₂ d₂ μ₁ d₁)) := by
      set c := pairQuadClamp μ₁ d₁ μ₂ d₂
      rw [← hc_symm, max_comm (d₁ - μ₁ ^ 2) (d₂ - μ₂ ^ 2)]
      set r := (d₂ - d₁) / (2 * (μ₂ - μ₁))
      have hclamp : c = (μ₂ ⊔ r) ⊓ μ₁ := by
        dsimp only [c]; rw [pairQuadClamp_of_ne hgt.ne', min_eq_right hgt.le, max_eq_left hgt.le]
      rcases le_or_gt r μ₂ with hr | hr
      · rw [show c = μ₂ by rw [hclamp, sup_eq_left.mpr hr, inf_eq_left.mpr hgt.le],
          pairQuadEval_self]
        have hdiff := quad_sub_quad_eq_of_ne d₁ d₂ hgt.ne' μ₂
        have hq1_le : pairQuadEval μ₁ d₁ μ₂ ≤ d₂ - μ₂ ^ 2 := by rw [pairQuadEval_apply]; nlinarith
        rw [max_eq_left (hq1_le.trans (le_max_left _ _)), max_eq_left (le_max_left _ _)]
      · rcases le_or_gt r μ₁ with hrm | hrm
        · rw [show c = r by rw [hclamp, sup_eq_right.mpr hr.le, inf_eq_left.mpr hrm]]
          have hdiff := quad_sub_quad_eq_of_ne d₁ d₂ hgt.ne' r
          rw [show pairQuadEval μ₁ d₁ r = pairQuadEval μ₂ d₂ r by
            simp only [pairQuadEval_apply]; linarith]
        · rw [show c = μ₁ by
              rw [hclamp, sup_eq_right.mpr (hgt.trans hrm).le, inf_eq_right.mpr hrm.le],
            pairQuadEval_self]
          have hdiff := quad_sub_quad_eq_of_ne d₁ d₂ hgt.ne' μ₁
          have hq2_le : pairQuadEval μ₂ d₂ μ₁ ≤ d₁ - μ₁ ^ 2 := by rw [pairQuadEval_apply]; nlinarith
          rw [max_eq_left (le_max_right _ _), max_eq_left (hq2_le.trans (le_max_right _ _))]
    rwa [hval_eq]

/-- Closed-form `sInf` of the two-branch piecewise-quadratic upper envelope over $\mathbb{R}$. -/
theorem sInf_range_max_quad (μ₁ d₁ μ₂ d₂ : ℝ) :
    sInf (Set.range fun α : ℝ ↦ max (α ^ 2 - 2 * μ₁ * α + d₁) (α ^ 2 - 2 * μ₂ * α + d₂)) =
      max (max (d₁ - μ₁ ^ 2) (d₂ - μ₂ ^ 2))
        (pairQuadEval μ₁ d₁ (pairQuadClamp μ₁ d₁ μ₂ d₂)) :=
  (isLeast_range_max_quad μ₁ d₁ μ₂ d₂).csInf_eq

private lemma continuous_finset_sup' {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {f : ι → ℝ → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ s.sup' hs (fun i ↦ f i x)) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa only [Finset.sup'_singleton] using hf a (Finset.mem_singleton_self a)
  | cons a t hat ht ih =>
    simp only [Finset.sup'_cons ht]
    exact (hf a (Finset.mem_cons_self a t)).max (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

/-- For $K \ge 1$, the range of $\alpha \mapsto \max_{i} (\alpha^2 - 2\mu_i\alpha + d_i)$ is
bounded below on $\mathbb{R}$. -/
theorem bddBelow_range_sup'_quad {K : ℕ} [NeZero K] (μ d : Fin K → ℝ) :
    BddBelow (Set.range fun α : ℝ ↦
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ α ^ 2 - 2 * μ i * α + d i)) :=
  ⟨d 0 - (μ 0) ^ 2, fun _ ⟨α, hα⟩ ↦ hα ▸ (quad_lower_bound (μ 0) (d 0) α).trans
    (Finset.le_sup' (fun i ↦ α ^ 2 - 2 * μ i * α + d i) (Finset.mem_univ 0))⟩

private lemma exists_global_min_sup'_quad {K : ℕ} [NeZero K] (μ d : Fin K → ℝ) :
    ∃ αStar : ℝ, ∀ α : ℝ,
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ αStar ^ 2 - 2 * μ i * αStar + d i) ≤
        Finset.univ.sup' Finset.univ_nonempty (fun i ↦ α ^ 2 - 2 * μ i * α + d i) := by
  set F : ℝ → ℝ := fun α ↦ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ α ^ 2 - 2 * μ i * α + d i)
  set m : ℝ := Finset.univ.inf' Finset.univ_nonempty μ
  set M : ℝ := Finset.univ.sup' Finset.univ_nonempty μ
  have hmM : m ≤ M :=
    (Finset.inf'_le μ (Finset.mem_univ (0 : Fin K))).trans (Finset.le_sup' μ (Finset.mem_univ 0))
  have hcont : Continuous F := continuous_finset_sup' Finset.univ_nonempty fun i _ ↦ by fun_prop
  obtain ⟨αStar, _, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨m, le_rfl, hmM⟩ hcont.continuousOn
  refine ⟨αStar, fun α ↦ ?_⟩
  rcases lt_or_ge α m with hlt | hge
  · refine (hmin ⟨le_rfl, hmM⟩).trans (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_)
    have hmi : m ≤ μ i := Finset.inf'_le μ (Finset.mem_univ i)
    have hprod : 0 ≤ (m - α) * (2 * μ i - m - α) := mul_nonneg (by linarith) (by linarith)
    exact (by linarith : m ^ 2 - 2 * μ i * m + d i ≤ α ^ 2 - 2 * μ i * α + d i).trans
      (Finset.le_sup' (fun j ↦ α ^ 2 - 2 * μ j * α + d j) (Finset.mem_univ i))
  · rcases le_or_gt α M with hle | hgt
    · exact hmin ⟨hge, hle⟩
    · refine (hmin ⟨hmM, le_rfl⟩).trans (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_)
      have hMi : μ i ≤ M := Finset.le_sup' μ (Finset.mem_univ i)
      have hprod : 0 ≤ (α - M) * (α + M - 2 * μ i) := mul_nonneg (by linarith) (by linarith)
      exact (by linarith : M ^ 2 - 2 * μ i * M + d i ≤ α ^ 2 - 2 * μ i * α + d i).trans
        (Finset.le_sup' (fun j ↦ α ^ 2 - 2 * μ j * α + d j) (Finset.mem_univ i))

private lemma not_forall_active_lt_of_isMin {K : ℕ} [NeZero K] {μ d : Fin K → ℝ} {αStar : ℝ}
    (hmin : ∀ α : ℝ,
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ αStar ^ 2 - 2 * μ i * αStar + d i) ≤
        Finset.univ.sup' Finset.univ_nonempty (fun i ↦ α ^ 2 - 2 * μ i * α + d i)) :
    ¬ ∀ i : Fin K,
      αStar ^ 2 - 2 * μ i * αStar + d i =
        Finset.univ.sup' Finset.univ_nonempty (fun j ↦ αStar ^ 2 - 2 * μ j * αStar + d j) →
          μ i < αStar := by
  intro hall
  set v : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun j ↦ αStar ^ 2 - 2 * μ j * αStar + d j)
  let I : Finset (Fin K) := Finset.univ.filter fun i ↦ αStar ^ 2 - 2 * μ i * αStar + d i = v
  obtain ⟨i₀, _, hi₀_eq⟩ :=
    Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j ↦ αStar ^ 2 - 2 * μ j * αStar + d j)
  have hI_ne : I.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀_eq.symm⟩⟩
  set ε₁ : ℝ := I.inf' hI_ne (fun i ↦ αStar - μ i)
  have hε₁_pos : 0 < ε₁ :=
    (Finset.lt_inf'_iff hI_ne).mpr fun i hi ↦ sub_pos.mpr (hall i (Finset.mem_filter.mp hi).2)
  let J : Finset (Fin K) := Finset.univ.filter fun i ↦ i ∉ I
  have hdrop : ∀ {ε : ℝ}, 0 < ε → ε ≤ ε₁ →
      (∀ j ∈ J, ε * (2 * (μ j - αStar) + ε) < v - (αStar ^ 2 - 2 * μ j * αStar + d j)) →
      False := by
    intro ε hε_pos hε_le hJ_lt
    have hlt_all :
        Finset.univ.sup' Finset.univ_nonempty
          (fun i ↦ (αStar - ε) ^ 2 - 2 * μ i * (αStar - ε) + d i) < v := by
      rw [Finset.sup'_lt_iff]
      intro i _
      by_cases hi : i ∈ I
      · have hi_eq : αStar ^ 2 - 2 * μ i * αStar + d i = v := (Finset.mem_filter.mp hi).2
        have hgap : ε₁ ≤ αStar - μ i := Finset.inf'_le (fun k ↦ αStar - μ k) hi
        have hpos_prod : 0 < ε * (2 * (αStar - μ i) - ε) := mul_pos hε_pos (by linarith)
        linarith
      · have hj : i ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
        linarith [hJ_lt i hj]
    exact (hlt_all.trans_le (hmin (αStar - ε))).false
  by_cases hJ : J.Nonempty
  · set δ : ℝ := J.inf' hJ (fun j ↦ v - (αStar ^ 2 - 2 * μ j * αStar + d j))
    have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hJ).mpr fun j hj ↦ sub_pos.mpr (lt_of_le_of_ne
      (Finset.le_sup' (fun k ↦ αStar ^ 2 - 2 * μ k * αStar + d k) (Finset.mem_univ j))
      fun h ↦ (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩))
    set B : ℝ := J.sup' hJ (fun j ↦ 2 * |αStar - μ j| + 1)
    obtain ⟨j₀, hj₀⟩ := hJ
    have hB_pos : 0 < B :=
      lt_of_lt_of_le (by linarith [abs_nonneg (αStar - μ j₀)])
        (Finset.le_sup' (fun j ↦ 2 * |αStar - μ j| + 1) hj₀)
    set ε : ℝ := min ε₁ (min 1 (δ / (2 * B)))
    have hε_pos : 0 < ε := lt_min hε₁_pos (lt_min one_pos (div_pos hδ_pos (by positivity)))
    refine hdrop hε_pos (min_le_left _ _) fun j hj ↦ ?_
    have hδ_le : δ ≤ v - (αStar ^ 2 - 2 * μ j * αStar + d j) := Finset.inf'_le _ hj
    have hB_ge : 2 * |αStar - μ j| + 1 ≤ B := Finset.le_sup' (fun k ↦ 2 * |αStar - μ k| + 1) hj
    have hε1 : ε ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
    have hεB : ε ≤ δ / (2 * B) := (min_le_right _ _).trans (min_le_right _ _)
    have habs : μ j - αStar ≤ |αStar - μ j| := by rw [abs_sub_comm]; exact le_abs_self _
    have hbound : ε * (2 * (μ j - αStar) + ε) ≤ δ / 2 := by
      calc ε * (2 * (μ j - αStar) + ε)
          ≤ ε * (2 * |αStar - μ j| + 1) := mul_le_mul_of_nonneg_left (by linarith) hε_pos.le
        _ ≤ ε * B := mul_le_mul_of_nonneg_left hB_ge hε_pos.le
        _ ≤ (δ / (2 * B)) * B := mul_le_mul_of_nonneg_right hεB hB_pos.le
        _ = δ / 2 := by field_simp [hB_pos.ne']
    linarith [hδ_le, hbound]
  · exact hdrop hε₁_pos le_rfl fun j hj ↦ absurd ⟨j, hj⟩ hJ

/-- **One-dimensional piecewise-quadratic minimax closed form ($K \ge 2$)**: for $K \ge 2$ and
vectors $\mu, d : \mathrm{Fin}\, K \to \mathbb{R}$, the global minimum over $\alpha \in \mathbb{R}$
of $\max_{i} (\alpha^2 - 2\mu_i\alpha + d_i)$ is attained and equals
$\max\bigl(\max_i (d_i - \mu_i^2),\, \max_{i < j} h_i(\mu_{ij})\bigr)$. -/
theorem isLeast_range_sup'_quad_of_two_le {K : ℕ} (hK : 2 ≤ K) (μ d : Fin K → ℝ) :
    let hUniv : (Finset.univ : Finset (Fin K)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    let hPairs : (Finset.univ.filter fun p : Fin K × Fin K ↦ p.1 < p.2).Nonempty :=
      ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp⟩
    IsLeast
      (Set.range fun α : ℝ ↦ Finset.univ.sup' hUniv (fun i ↦ α ^ 2 - 2 * μ i * α + d i))
      (max (Finset.univ.sup' hUniv (fun i ↦ d i - (μ i) ^ 2))
        ((Finset.univ.filter fun p : Fin K × Fin K ↦ p.1 < p.2).sup' hPairs
          (fun p ↦ pairQuadEval (μ p.1) (d p.1)
            (pairQuadClamp (μ p.1) (d p.1) (μ p.2) (d p.2))))) := by
  have : NeZero K := ⟨by omega⟩
  intro hUniv hPairs
  set F : ℝ → ℝ := fun α ↦ Finset.univ.sup' hUniv (fun i ↦ α ^ 2 - 2 * μ i * α + d i)
  set V : ℝ :=
    max (Finset.univ.sup' hUniv (fun i ↦ d i - (μ i) ^ 2))
      ((Finset.univ.filter fun p : Fin K × Fin K ↦ p.1 < p.2).sup' hPairs
        (fun p ↦ pairQuadEval (μ p.1) (d p.1)
          (pairQuadClamp (μ p.1) (d p.1) (μ p.2) (d p.2))))
  have hlower : ∀ α : ℝ, V ≤ F α := by
    intro α
    refine max_le (Finset.sup'_le hUniv _ fun i _ ↦ (quad_lower_bound (μ i) (d i) α).trans
      (Finset.le_sup' (fun j ↦ α ^ 2 - 2 * μ j * α + d j) (Finset.mem_univ i)))
      (Finset.sup'_le hPairs _ fun p _ ↦ ?_)
    have h2 := (isLeast_range_max_quad (μ p.1) (d p.1) (μ p.2) (d p.2)).2 ⟨α, rfl⟩
    have hmax_le := max_le (Finset.le_sup' (fun j ↦ α ^ 2 - 2 * μ j * α + d j)
        (Finset.mem_univ p.1))
      (Finset.le_sup' (fun j ↦ α ^ 2 - 2 * μ j * α + d j) (Finset.mem_univ p.2))
    exact (le_max_right _ _).trans (h2.trans hmax_le)
  obtain ⟨αStar, hmin⟩ := exists_global_min_sup'_quad μ d
  have hle_V : F αStar ≤ V := by
    have hnot_lt := not_forall_active_lt_of_isMin hmin
    have hmin_neg : ∀ α : ℝ,
        Finset.univ.sup' Finset.univ_nonempty
          (fun i ↦ (-αStar) ^ 2 - 2 * (-μ i) * (-αStar) + d i) ≤
          Finset.univ.sup' Finset.univ_nonempty (fun i ↦ α ^ 2 - 2 * (-μ i) * α + d i) := by
      intro α
      simp_rw [show ∀ i : Fin K, (-αStar) ^ 2 - 2 * (-μ i) * (-αStar) + d i =
          αStar ^ 2 - 2 * μ i * αStar + d i from fun i ↦ by ring,
        show ∀ i : Fin K, α ^ 2 - 2 * (-μ i) * α + d i = (-α) ^ 2 - 2 * μ i * (-α) + d i from
          fun i ↦ by ring]
      exact hmin (-α)
    have hnot_gt_neg := not_forall_active_lt_of_isMin hmin_neg
    push Not at hnot_lt hnot_gt_neg
    obtain ⟨i₁, hi₁_eq, hi₁_ge⟩ := hnot_lt
    obtain ⟨i₂, hi₂_eq_neg, hi₂_le_neg⟩ := hnot_gt_neg
    rw [show (fun j : Fin K ↦ (-αStar) ^ 2 - 2 * (-μ j) * (-αStar) + d j) =
        fun j : Fin K ↦ αStar ^ 2 - 2 * μ j * αStar + d j from funext fun j ↦ by ring] at hi₂_eq_neg
    have hi₁_eq' : αStar ^ 2 - 2 * μ i₁ * αStar + d i₁ = F αStar := hi₁_eq
    have hi₂_eq : αStar ^ 2 - 2 * μ i₂ * αStar + d i₂ = F αStar := by
      simpa only [neg_mul, mul_neg, neg_sq, neg_neg] using hi₂_eq_neg
    have hi₂_le : μ i₂ ≤ αStar := by linarith
    rcases eq_or_lt_of_le hi₁_ge with h_eq1 | h_lt1
    · rw [show F αStar = d i₁ - (μ i₁) ^ 2 by rw [← hi₁_eq', h_eq1]; ring]
      exact (Finset.le_sup' (fun i ↦ d i - (μ i) ^ 2) (Finset.mem_univ i₁)).trans (le_max_left _ _)
    · rcases eq_or_lt_of_le hi₂_le with h_eq2 | h_lt2
      · rw [show F αStar = d i₂ - (μ i₂) ^ 2 by rw [← hi₂_eq, ← h_eq2]; ring]
        exact (Finset.le_sup' (fun i ↦ d i - (μ i) ^ 2) (Finset.mem_univ i₂)).trans
          (le_max_left _ _)
      · have hμ_ne : μ i₂ ≠ μ i₁ := (h_lt2.trans h_lt1).ne
        have hi_ne : i₂ ≠ i₁ := fun h ↦ hμ_ne (congrArg μ h)
        set p₁ : Fin K := min i₁ i₂
        set p₂ : Fin K := max i₁ i₂
        have hp_mem : (p₁, p₂) ∈ Finset.univ.filter fun p : Fin K × Fin K ↦ p.1 < p.2 :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, min_lt_max.mpr hi_ne.symm⟩
        have hp_act :
            (αStar ^ 2 - 2 * μ p₁ * αStar + d p₁ = F αStar) ∧
              (αStar ^ 2 - 2 * μ p₂ * αStar + d p₂ = F αStar) ∧
              min (μ p₁) (μ p₂) ≤ αStar ∧ αStar ≤ max (μ p₁) (μ p₂) ∧ μ p₁ ≠ μ p₂ := by
          rcases lt_or_gt_of_ne hi_ne with h_ord | h_ord
          · rw [show p₁ = i₂ from min_eq_right h_ord.le, show p₂ = i₁ from max_eq_left h_ord.le]
            exact ⟨hi₂_eq, hi₁_eq', (min_eq_left (h_lt2.trans h_lt1).le).trans_le h_lt2.le,
              h_lt1.le.trans_eq (max_eq_right (h_lt2.trans h_lt1).le).symm, hμ_ne⟩
          · rw [show p₁ = i₁ from min_eq_left h_ord.le, show p₂ = i₂ from max_eq_right h_ord.le]
            exact ⟨hi₁_eq', hi₂_eq, (min_eq_right (h_lt2.trans h_lt1).le).trans_le h_lt2.le,
              h_lt1.le.trans_eq (max_eq_left (h_lt2.trans h_lt1).le).symm, hμ_ne.symm⟩
        rcases hp_act with ⟨hp1_eq, hp2_eq, hmin_α, hα_max, hμp_ne⟩
        have hdiff := quad_sub_quad_eq_of_ne (d p₁) (d p₂) hμp_ne αStar
        have hsub_ne : 2 * (μ p₂ - μ p₁) ≠ 0 :=
          mul_ne_zero two_ne_zero (sub_ne_zero.mpr hμp_ne.symm)
        have hα_eq_r : αStar = (d p₂ - d p₁) / (2 * (μ p₂ - μ p₁)) := by
          rcases mul_eq_zero.mp (by linarith :
              2 * (μ p₂ - μ p₁) * (αStar - (d p₂ - d p₁) / (2 * (μ p₂ - μ p₁))) = 0) with h | h
          · exact absurd h hsub_ne
          · linarith
        have hclamp_eq : pairQuadClamp (μ p₁) (d p₁) (μ p₂) (d p₂) = αStar := by
          rw [pairQuadClamp_of_ne hμp_ne, ← hα_eq_r, sup_eq_right.mpr hmin_α,
            inf_eq_left.mpr hα_max]
        rw [show F αStar = pairQuadEval (μ p₁) (d p₁)
            (pairQuadClamp (μ p₁) (d p₁) (μ p₂) (d p₂)) by
          rw [hclamp_eq, pairQuadEval_apply, hp1_eq]]
        exact (Finset.le_sup' (fun p : Fin K × Fin K ↦
          pairQuadEval (μ p.1) (d p.1) (pairQuadClamp (μ p.1) (d p.1) (μ p.2) (d p.2)))
          hp_mem).trans (le_max_right _ _)
  exact ⟨⟨αStar, le_antisymm hle_V (hlower αStar)⟩, fun _ ⟨α, hα⟩ ↦ hα ▸ hlower α⟩

/-- **One-dimensional piecewise-quadratic `sInf` closed form ($K \ge 2$)**: closed-form value of
$\inf_{\alpha \in \mathbb{R}} \max_{i} (\alpha^2 - 2\mu_i\alpha + d_i)$ over strict index pairs
$i < j$. -/
theorem sInf_range_sup'_quad_of_two_le {K : ℕ} (hK : 2 ≤ K) (μ d : Fin K → ℝ) :
    let hUniv : (Finset.univ : Finset (Fin K)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    let hPairs : (Finset.univ.filter fun p : Fin K × Fin K ↦ p.1 < p.2).Nonempty :=
      ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp⟩
    sInf (Set.range fun α : ℝ ↦ Finset.univ.sup' hUniv (fun i ↦ α ^ 2 - 2 * μ i * α + d i)) =
      max (Finset.univ.sup' hUniv (fun i ↦ d i - (μ i) ^ 2))
        ((Finset.univ.filter fun p : Fin K × Fin K ↦ p.1 < p.2).sup' hPairs
          (fun p ↦ pairQuadEval (μ p.1) (d p.1)
            (pairQuadClamp (μ p.1) (d p.1) (μ p.2) (d p.2)))) :=
  (isLeast_range_sup'_quad_of_two_le hK μ d).csInf_eq

/-- **One-dimensional piecewise-quadratic minimax closed form ($K \ge 1$)**: indexing over weak
pairs $i \le j$ extends the closed-form global minimum uniformly to all $K \ge 1$ (`[NeZero K]`). -/
theorem isLeast_range_sup'_quad {K : ℕ} [NeZero K] (μ d : Fin K → ℝ) :
    IsLeast
      (Set.range fun α : ℝ ↦
        Finset.univ.sup' Finset.univ_nonempty (fun i ↦ α ^ 2 - 2 * μ i * α + d i))
      (max (Finset.univ.sup' Finset.univ_nonempty (fun i ↦ d i - (μ i) ^ 2))
        ((Finset.univ.filter fun p : Fin K × Fin K ↦ p.1 ≤ p.2).sup'
          ⟨(0, 0), by simp⟩
          (fun p ↦ pairQuadEval (μ p.1) (d p.1)
            (pairQuadClamp (μ p.1) (d p.1) (μ p.2) (d p.2))))) := by
  have hK_pos : 0 < K := NeZero.pos K
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hK_pos) with hK1 | hK2
  · subst hK1
    have huniv : (Finset.univ : Finset (Fin 1)) = {0} := rfl
    have hfilt : (Finset.univ.filter fun p : Fin 1 × Fin 1 ↦ p.1 ≤ p.2) = {(0, 0)} := by
      ext p; rcases p with ⟨a, b⟩; fin_cases a; fin_cases b; simp
    simp only [huniv, hfilt, Finset.sup'_singleton, pairQuadClamp_apply, ↓reduceIte,
      pairQuadEval_self, max_self]
    exact ⟨⟨μ 0, by ring⟩, fun _ ⟨α, hα⟩ ↦ hα ▸ quad_lower_bound (μ 0) (d 0) α⟩
  · have hstrict := isLeast_range_sup'_quad_of_two_le hK2 μ d
    suffices hEq :
        max (Finset.univ.sup' Finset.univ_nonempty (fun i ↦ d i - (μ i) ^ 2))
          ((Finset.univ.filter fun p : Fin K × Fin K ↦ p.1 < p.2).sup'
            ⟨(⟨0, by omega⟩, ⟨1, hK2⟩),
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr (by simp)⟩⟩
            (fun p ↦ pairQuadEval (μ p.1) (d p.1)
              (pairQuadClamp (μ p.1) (d p.1) (μ p.2) (d p.2)))) =
        max (Finset.univ.sup' Finset.univ_nonempty (fun i ↦ d i - (μ i) ^ 2))
          ((Finset.univ.filter fun p : Fin K × Fin K ↦ p.1 ≤ p.2).sup' ⟨(0, 0), by simp⟩
            (fun p ↦ pairQuadEval (μ p.1) (d p.1)
              (pairQuadClamp (μ p.1) (d p.1) (μ p.2) (d p.2)))) by
      rwa [← hEq]
    refine le_antisymm
      (max_le (le_max_left _ _) (Finset.sup'_le _ _ fun p hp ↦ (Finset.le_sup'
        (fun q : Fin K × Fin K ↦
          pairQuadEval (μ q.1) (d q.1) (pairQuadClamp (μ q.1) (d q.1) (μ q.2) (d q.2)))
        (Finset.mem_filter.mpr ⟨Finset.mem_univ p, (Finset.mem_filter.mp hp).2.le⟩)).trans
        (le_max_right _ _)))
      (max_le (le_max_left _ _) (Finset.sup'_le _ _ fun p hp ↦ ?_))
    rcases eq_or_lt_of_le (Finset.mem_filter.mp hp).2 with hp_eq | hp_lt
    · rw [← hp_eq, pairQuadClamp_of_eq rfl, pairQuadEval_self]
      exact (Finset.le_sup' (fun i ↦ d i - (μ i) ^ 2) (Finset.mem_univ p.1)).trans
        (le_max_left _ _)
    · exact (Finset.le_sup' (fun q : Fin K × Fin K ↦
        pairQuadEval (μ q.1) (d q.1) (pairQuadClamp (μ q.1) (d q.1) (μ q.2) (d q.2)))
        (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp_lt⟩)).trans (le_max_right _ _)

/-- **One-dimensional piecewise-quadratic `sInf` closed form ($K \ge 1$)**: closed-form value of
$\inf_{\alpha \in \mathbb{R}} \max_{i} (\alpha^2 - 2\mu_i\alpha + d_i)$ over weak index pairs
$i \le j$. -/
theorem sInf_range_sup'_quad {K : ℕ} [NeZero K] (μ d : Fin K → ℝ) :
    sInf (Set.range fun α : ℝ ↦
        Finset.univ.sup' Finset.univ_nonempty (fun i ↦ α ^ 2 - 2 * μ i * α + d i)) =
      max (Finset.univ.sup' Finset.univ_nonempty (fun i ↦ d i - (μ i) ^ 2))
        ((Finset.univ.filter fun p : Fin K × Fin K ↦ p.1 ≤ p.2).sup'
          ⟨(0, 0), by simp⟩
          (fun p ↦ pairQuadEval (μ p.1) (d p.1)
            (pairQuadClamp (μ p.1) (d p.1) (μ p.2) (d p.2)))) :=
  (isLeast_range_sup'_quad μ d).csInf_eq

end PairwiseQuadratic

/-! ### 2. Two-dimensional max-min-max pairwise reduction -/

section SaddlePairwiseReduction

/-- For every $\beta \in \mathbb{R}$ and $K \ge 1$, the inner slice
$\alpha \mapsto \max_{i} (\alpha^2 - 2 u_i \alpha - \beta^2 + 2 v_i \beta + \kappa_i)$ is bounded
below on $\mathbb{R}$. -/
theorem bddBelow_range_sup'_saddleQuad {K : ℕ} [NeZero K] (u v κ : Fin K → ℝ) (β : ℝ) :
    BddBelow (Set.range fun α : ℝ ↦
      Finset.univ.sup' Finset.univ_nonempty
        (fun i ↦ α ^ 2 - 2 * u i * α - β ^ 2 + 2 * v i * β + κ i)) := by
  have hEq :
      (fun α : ℝ ↦ Finset.univ.sup' Finset.univ_nonempty
        (fun i ↦ α ^ 2 - 2 * u i * α - β ^ 2 + 2 * v i * β + κ i)) =
      (fun α : ℝ ↦ Finset.univ.sup' Finset.univ_nonempty
        (fun i ↦ α ^ 2 - 2 * u i * α + (-β ^ 2 + 2 * v i * β + κ i))) := by
    ext α; exact Finset.sup'_congr Finset.univ_nonempty rfl fun i _ ↦ by ring
  rw [hEq]
  exact bddBelow_range_sup'_quad u (fun i ↦ -β ^ 2 + 2 * v i * β + κ i)

/-- For $K \ge 1$, the outer function
$\beta \mapsto \inf_{\alpha \in \mathbb{R}} \max_{i}
(\alpha^2 - 2 u_i \alpha - \beta^2 + 2 v_i \beta + \kappa_i)$ is bounded above on $\mathbb{R}$. -/
theorem bddAbove_range_sInf_sup'_saddleQuad {K : ℕ} [NeZero K] (u v κ : Fin K → ℝ) :
    BddAbove (Set.range fun β : ℝ ↦
      sInf (Set.range fun α : ℝ ↦
        Finset.univ.sup' Finset.univ_nonempty
          (fun i ↦ α ^ 2 - 2 * u i * α - β ^ 2 + 2 * v i * β + κ i))) := by
  refine ⟨Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (v i) ^ 2 + κ i), ?_⟩
  rintro _ ⟨β, rfl⟩
  refine (csInf_le (bddBelow_range_sup'_saddleQuad u v κ β) ⟨0, rfl⟩).trans
    (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_)
  have hsq : 0 ≤ (β - v i) ^ 2 := sq_nonneg (β - v i)
  exact (by linarith :
      (0 : ℝ) ^ 2 - 2 * u i * 0 - β ^ 2 + 2 * v i * β + κ i ≤ (v i) ^ 2 + κ i).trans
    (Finset.le_sup' (fun j ↦ (v j) ^ 2 + κ j) (Finset.mem_univ i))

private lemma continuous_sInf_sup'_saddleQuad {K : ℕ} [NeZero K] (u v κ : Fin K → ℝ) :
    Continuous (fun β : ℝ ↦
      sInf (Set.range fun α : ℝ ↦
        Finset.univ.sup' Finset.univ_nonempty
          (fun i ↦ α ^ 2 - 2 * u i * α - β ^ 2 + 2 * v i * β + κ i))) := by
  have hEq :
      (fun β : ℝ ↦ sInf (Set.range fun α : ℝ ↦
        Finset.univ.sup' Finset.univ_nonempty
          (fun i ↦ α ^ 2 - 2 * u i * α - β ^ 2 + 2 * v i * β + κ i))) =
      (fun β : ℝ ↦
        max (Finset.univ.sup' Finset.univ_nonempty
            (fun i ↦ (-β ^ 2 + 2 * v i * β + κ i) - (u i) ^ 2))
          ((Finset.univ.filter fun p : Fin K × Fin K ↦ p.1 ≤ p.2).sup' ⟨(0, 0), by simp⟩
            (fun p ↦ pairQuadEval (u p.1) (-β ^ 2 + 2 * v p.1 * β + κ p.1)
              (pairQuadClamp (u p.1) (-β ^ 2 + 2 * v p.1 * β + κ p.1)
                (u p.2) (-β ^ 2 + 2 * v p.2 * β + κ p.2))))) := by
    ext β
    rw [show (fun α : ℝ ↦ Finset.univ.sup' Finset.univ_nonempty
          (fun i ↦ α ^ 2 - 2 * u i * α - β ^ 2 + 2 * v i * β + κ i)) =
        fun α : ℝ ↦ Finset.univ.sup' Finset.univ_nonempty
          (fun i ↦ α ^ 2 - 2 * u i * α + (-β ^ 2 + 2 * v i * β + κ i)) from
      funext fun α ↦ Finset.sup'_congr Finset.univ_nonempty rfl fun i _ ↦ by ring,
      sInf_range_sup'_quad]
  rw [hEq]
  refine Continuous.max (continuous_finset_sup' Finset.univ_nonempty fun i _ ↦ by fun_prop)
    (continuous_finset_sup' ⟨(0, 0), by simp⟩ fun p _ ↦ ?_)
  have hclamp_cont :
      Continuous (fun β : ℝ ↦
        pairQuadClamp (u p.1) (-β ^ 2 + 2 * v p.1 * β + κ p.1)
          (u p.2) (-β ^ 2 + 2 * v p.2 * β + κ p.2)) := by
    by_cases hu : u p.1 = u p.2
    · simp only [pairQuadClamp_of_eq hu]; exact continuous_const
    · simp only [pairQuadClamp_of_ne hu]
      exact Continuous.min (Continuous.max continuous_const (by fun_prop)) continuous_const
  simp only [pairQuadEval_apply]; fun_prop

/-- For $K \ge 1$, the outer supremum over $\beta \in \mathbb{R}$ of
$\inf_{\alpha \in \mathbb{R}} \max_{i} (\alpha^2 - 2 u_i \alpha - \beta^2 + 2 v_i \beta + \kappa_i)$
is attained at a global maximizer (`IsGreatest`). -/
theorem isGreatest_range_sInf_sup'_saddleQuad {K : ℕ} [NeZero K] (u v κ : Fin K → ℝ) :
    IsGreatest
      (Set.range fun β : ℝ ↦
        sInf (Set.range fun α : ℝ ↦
          Finset.univ.sup' Finset.univ_nonempty
            (fun i ↦ α ^ 2 - 2 * u i * α - β ^ 2 + 2 * v i * β + κ i)))
      (sSup (Set.range fun β : ℝ ↦
        sInf (Set.range fun α : ℝ ↦
          Finset.univ.sup' Finset.univ_nonempty
            (fun i ↦ α ^ 2 - 2 * u i * α - β ^ 2 + 2 * v i * β + κ i)))) := by
  set G : ℝ → ℝ := fun β ↦
    sInf (Set.range fun α : ℝ ↦
      Finset.univ.sup' Finset.univ_nonempty
        (fun i ↦ α ^ 2 - 2 * u i * α - β ^ 2 + 2 * v i * β + κ i))
  set m : ℝ := Finset.univ.inf' Finset.univ_nonempty v
  set M : ℝ := Finset.univ.sup' Finset.univ_nonempty v
  have hmM : m ≤ M :=
    (Finset.inf'_le v (Finset.mem_univ (0 : Fin K))).trans (Finset.le_sup' v (Finset.mem_univ 0))
  obtain ⟨βStar, _, hmax_Icc⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨m, le_rfl, hmM⟩
      (continuous_sInf_sup'_saddleQuad u v κ).continuousOn
  have hmono_β : ∀ β₁ β₂ : ℝ,
      (∀ i : Fin K, -β₁ ^ 2 + 2 * v i * β₁ ≤ -β₂ ^ 2 + 2 * v i * β₂) → G β₁ ≤ G β₂ := by
    intro β₁ β₂ hβ
    refine le_csInf ⟨_, ⟨0, rfl⟩⟩ fun _ ⟨α, hα⟩ ↦ hα ▸
      (csInf_le (bddBelow_range_sup'_saddleQuad u v κ β₁) ⟨α, rfl⟩).trans
        (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦
          (by linarith [hβ i] : α ^ 2 - 2 * u i * α - β₁ ^ 2 + 2 * v i * β₁ + κ i ≤
            α ^ 2 - 2 * u i * α - β₂ ^ 2 + 2 * v i * β₂ + κ i).trans
          (Finset.le_sup' (fun j ↦ α ^ 2 - 2 * u j * α - β₂ ^ 2 + 2 * v j * β₂ + κ j)
            (Finset.mem_univ i)))
  have hall : ∀ β : ℝ, G β ≤ G βStar := by
    intro β
    rcases lt_or_ge β m with hlt | hge
    · refine (hmono_β β m fun i ↦ ?_).trans (hmax_Icc ⟨le_rfl, hmM⟩)
      have hvi : m ≤ v i := Finset.inf'_le v (Finset.mem_univ i)
      have hprod : 0 ≤ (m - β) * (2 * v i - m - β) := mul_nonneg (by linarith) (by linarith)
      linarith
    · rcases le_or_gt β M with hle | hgt
      · exact hmax_Icc ⟨hge, hle⟩
      · refine (hmono_β β M fun i ↦ ?_).trans (hmax_Icc ⟨hmM, le_rfl⟩)
        have hvi : v i ≤ M := Finset.le_sup' v (Finset.mem_univ i)
        have hprod : 0 ≤ (β - M) * (β + M - 2 * v i) := mul_nonneg (by linarith) (by linarith)
        linarith
  have hGreatest : IsGreatest (Set.range G) (G βStar) :=
    ⟨⟨βStar, rfl⟩, fun _ ⟨β, hβ⟩ ↦ hβ ▸ hall β⟩
  rwa [hGreatest.csSup_eq]

/-- Pointwise-in-$\beta$ pairwise reduction ($K \ge 2$): for every $\beta \in \mathbb{R}$,
$\inf_{\alpha \in \mathbb{R}} \max_{i} (\alpha^2 - 2 u_i \alpha - \beta^2 + 2 v_i \beta + \kappa_i)$
equals the maximum over strict pairs $p.1 < p.2$ of the corresponding two-branch infimum. -/
theorem sInf_range_sup'_saddleQuad_eq_sup'_pairs {K : ℕ} (hK : 2 ≤ K) (u v κ : Fin K → ℝ)
    (β : ℝ) :
    let hUniv : (Finset.univ : Finset (Fin K)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    let hPairs : (Finset.univ.filter fun p : Fin K × Fin K ↦ p.1 < p.2).Nonempty :=
      ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp⟩
    sInf (Set.range fun α : ℝ ↦
        Finset.univ.sup' hUniv
          (fun i ↦ α ^ 2 - 2 * u i * α - β ^ 2 + 2 * v i * β + κ i)) =
      (Finset.univ.filter fun p : Fin K × Fin K ↦ p.1 < p.2).sup' hPairs
        (fun p ↦ sInf (Set.range fun α : ℝ ↦
          max (α ^ 2 - 2 * u p.1 * α - β ^ 2 + 2 * v p.1 * β + κ p.1)
            (α ^ 2 - 2 * u p.2 * α - β ^ 2 + 2 * v p.2 * β + κ p.2))) := by
  intro hUniv hPairs
  set d : Fin K → ℝ := fun i ↦ -β ^ 2 + 2 * v i * β + κ i
  have hinner :
      (fun α : ℝ ↦ Finset.univ.sup' hUniv
        (fun i ↦ α ^ 2 - 2 * u i * α - β ^ 2 + 2 * v i * β + κ i)) =
      fun α : ℝ ↦ Finset.univ.sup' hUniv (fun i ↦ α ^ 2 - 2 * u i * α + d i) :=
    funext fun α ↦ Finset.sup'_congr hUniv rfl fun i _ ↦ by dsimp only [d]; ring
  have hpair_inner : ∀ p : Fin K × Fin K,
      (fun α : ℝ ↦ max (α ^ 2 - 2 * u p.1 * α - β ^ 2 + 2 * v p.1 * β + κ p.1)
        (α ^ 2 - 2 * u p.2 * α - β ^ 2 + 2 * v p.2 * β + κ p.2)) =
      fun α : ℝ ↦ max (α ^ 2 - 2 * u p.1 * α + d p.1) (α ^ 2 - 2 * u p.2 * α + d p.2) :=
    fun p ↦ funext fun α ↦ by dsimp only [d]; congr 1 <;> ring
  rw [hinner, sInf_range_sup'_quad_of_two_le hK u d]
  simp_rw [hpair_inner, sInf_range_max_quad]
  refine le_antisymm (max_le (Finset.sup'_le hUniv _ fun i _ ↦ ?_)
    (Finset.sup'_le hPairs _ fun p hp ↦ (le_max_right _ _).trans
      (Finset.le_sup' (fun q : Fin K × Fin K ↦
        max (max (d q.1 - (u q.1) ^ 2) (d q.2 - (u q.2) ^ 2))
          (pairQuadEval (u q.1) (d q.1) (pairQuadClamp (u q.1) (d q.1) (u q.2) (d q.2)))) hp)))
    (Finset.sup'_le hPairs _ fun p hp ↦ max_le (max_le
      ((Finset.le_sup' (fun i ↦ d i - (u i) ^ 2) (Finset.mem_univ p.1)).trans (le_max_left _ _))
      ((Finset.le_sup' (fun i ↦ d i - (u i) ^ 2) (Finset.mem_univ p.2)).trans (le_max_left _ _)))
      ((Finset.le_sup' (fun q : Fin K × Fin K ↦
        pairQuadEval (u q.1) (d q.1) (pairQuadClamp (u q.1) (d q.1) (u q.2) (d q.2))) hp).trans
        (le_max_right _ _)))
  by_cases hi0 : (i : ℕ) = 0
  · refine (le_max_left _ _).trans ((le_max_left _ _).trans (Finset.le_sup'
      (fun q : Fin K × Fin K ↦ max (max (d q.1 - (u q.1) ^ 2) (d q.2 - (u q.2) ^ 2))
        (pairQuadEval (u q.1) (d q.1) (pairQuadClamp (u q.1) (d q.1) (u q.2) (d q.2))))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ (i, ⟨1, by omega⟩),
        by change (i : ℕ) < 1; simp [hi0]⟩)))
  · refine (le_max_right _ _).trans ((le_max_left _ _).trans (Finset.le_sup'
      (fun q : Fin K × Fin K ↦ max (max (d q.1 - (u q.1) ^ 2) (d q.2 - (u q.2) ^ 2))
        (pairQuadEval (u q.1) (d q.1) (pairQuadClamp (u q.1) (d q.1) (u q.2) (d q.2))))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ (⟨0, by omega⟩, i),
        by change 0 < (i : ℕ); omega⟩)))

/-- **Two-dimensional max-min-max pairwise reduction ($K \ge 2$)**: the outer supremum over
$\beta \in \mathbb{R}$ of
$\inf_{\alpha \in \mathbb{R}} \max_{i} (\alpha^2 - 2 u_i \alpha - \beta^2 + 2 v_i \beta + \kappa_i)$
equals the maximum over strict pairs $p.1 < p.2$ of the two-element max-min-max values. -/
theorem sSup_sInf_sup'_saddleQuad_eq_sup'_pairs {K : ℕ} (hK : 2 ≤ K) (u v κ : Fin K → ℝ) :
    let hUniv : (Finset.univ : Finset (Fin K)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    let hPairs : (Finset.univ.filter fun p : Fin K × Fin K ↦ p.1 < p.2).Nonempty :=
      ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp⟩
    sSup (Set.range fun β : ℝ ↦
        sInf (Set.range fun α : ℝ ↦
          Finset.univ.sup' hUniv
            (fun i ↦ α ^ 2 - 2 * u i * α - β ^ 2 + 2 * v i * β + κ i))) =
      (Finset.univ.filter fun p : Fin K × Fin K ↦ p.1 < p.2).sup' hPairs
        (fun p ↦ sSup (Set.range fun β : ℝ ↦
          sInf (Set.range fun α : ℝ ↦
            max (α ^ 2 - 2 * u p.1 * α - β ^ 2 + 2 * v p.1 * β + κ p.1)
              (α ^ 2 - 2 * u p.2 * α - β ^ 2 + 2 * v p.2 * β + κ p.2)))) := by
  have : NeZero K := ⟨by omega⟩
  intro hUniv hPairs
  have hbdd_outer := bddAbove_range_sInf_sup'_saddleQuad u v κ
  have hpair_bdd : ∀ p : Fin K × Fin K,
      BddAbove (Set.range fun β : ℝ ↦
        sInf (Set.range fun α : ℝ ↦
          max (α ^ 2 - 2 * u p.1 * α - β ^ 2 + 2 * v p.1 * β + κ p.1)
            (α ^ 2 - 2 * u p.2 * α - β ^ 2 + 2 * v p.2 * β + κ p.2))) := by
    intro p
    have h2 := bddAbove_range_sInf_sup'_saddleQuad ![u p.1, u p.2] ![v p.1, v p.2] ![κ p.1, κ p.2]
    have hsup2 : ∀ f : Fin 2 → ℝ,
        Finset.univ.sup' Finset.univ_nonempty f = max (f 0) (f 1) := by
      intro f
      refine le_antisymm (Finset.sup'_le _ _ fun t _ ↦ ?_)
        (max_le (Finset.le_sup' f (Finset.mem_univ 0)) (Finset.le_sup' f (Finset.mem_univ 1)))
      fin_cases t <;> [exact le_max_left _ _; exact le_max_right _ _]
    simp_rw [hsup2] at h2
    exact h2
  refine le_antisymm (csSup_le ⟨_, ⟨0, rfl⟩⟩ fun _ ⟨β, hβ⟩ ↦ hβ ▸
    (sInf_range_sup'_saddleQuad_eq_sup'_pairs hK u v κ β).trans_le
      (Finset.sup'_le hPairs _ fun p hp ↦ (le_csSup (hpair_bdd p) ⟨β, rfl⟩).trans
        (Finset.le_sup' (fun q : Fin K × Fin K ↦ sSup (Set.range fun β' : ℝ ↦
          sInf (Set.range fun α : ℝ ↦
            max (α ^ 2 - 2 * u q.1 * α - β' ^ 2 + 2 * v q.1 * β' + κ q.1)
              (α ^ 2 - 2 * u q.2 * α - β' ^ 2 + 2 * v q.2 * β' + κ q.2)))) hp)))
    (Finset.sup'_le hPairs _ fun p hp ↦ csSup_le ⟨_, ⟨0, rfl⟩⟩ fun _ ⟨β, hβ⟩ ↦ hβ ▸
      le_trans (Finset.le_sup' (fun q : Fin K × Fin K ↦ sInf (Set.range fun α : ℝ ↦
          max (α ^ 2 - 2 * u q.1 * α - β ^ 2 + 2 * v q.1 * β + κ q.1)
            (α ^ 2 - 2 * u q.2 * α - β ^ 2 + 2 * v q.2 * β + κ q.2))) hp)
        ((sInf_range_sup'_saddleQuad_eq_sup'_pairs hK u v κ β).symm.trans_le
          (le_csSup hbdd_outer ⟨β, rfl⟩)))

end SaddlePairwiseReduction

end Papers.arxiv_2402_17462
