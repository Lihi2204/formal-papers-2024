module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cristian Cobeli, Aaditya Raghavan,
   Alexandru Zaharescu, "On the central ball in a translation invariant involutive field",
   arXiv:2408.01864v2, https://arxiv.org/abs/2408.01864v2. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.Bounded
public import Papers.arxiv_2408_01864.AreaAndPerimeter

/-!
# Euclidean Strip Width and Global Euclidean Diameter of $\mathscr{B}_{\mathrm{pc}}(O, r)$

This module formalizes Section 2.2.3 of Cristian Cobeli, Aaditya Raghavan, and Alexandru
Zaharescu, *On the central ball in a translation invariant involutive field* (`arXiv:2408.01864`):

1. The canonical embedding `toEuclideanPlane` of $\mathbb{Z} \times \mathbb{Z}$ into Mathlib's
   `EuclideanSpace ℝ (Fin 2)` and the Euclidean strip width $\sqrt{2}\,r$ of
   $\mathscr{B}_{\mathrm{pc}}(O, r)$.
2. The exact equivalence conditions for the stepwise Euclidean distance monotonicity inequalities
   `\eqref{eqdE1}` ($y - x > 1 - r$) and `\eqref{eqdE2}` ($y < \binom{r}{2}$), together with
   explicit boundary counterexamples on
   $\mathscr{B}_{\mathrm{pc}}(O, r) \cap \mathcal{Q}_{\mathrm{III}}$.
3. The exact global Euclidean diameter $\mathrm{diam}_E(\mathscr{B}_{\mathrm{pc}}(O, r))$ realized
   by the antipodal pair $P(r), Q(r) \in \partial\mathscr{B}_{\mathrm{pc}}(O, r)$ and its initial
   squared values for $r = 0, \dots, 9$.

All results are formalized under standard Lean axioms.

## Main declarations
- `Papers.«arxiv-2408.01864».toEuclideanPlane`,
  `Papers.«arxiv-2408.01864».euclidStripWidth_parabolicBall_origin`: Euclidean strip width
  $\sqrt{2}\,r$ of $\mathscr{B}_{\mathrm{pc}}(O, r)$.
- `Papers.«arxiv-2408.01864».euclidFarPoint`,
  `Papers.«arxiv-2408.01864».euclidOppIntercept`,
  `Papers.«arxiv-2408.01864».euclidOppX`,
  `Papers.«arxiv-2408.01864».euclidOppY`,
  `Papers.«arxiv-2408.01864».euclidOppPoint`: the diametrically opposite boundary points $Q(r)$ and
  $P(r)$ in `\eqref{eqQr}`–`\eqref{eqyr}`.
- `Papers.«arxiv-2408.01864».euclidDist_farPoint_gt_step_down_right`,
  `Papers.«arxiv-2408.01864».euclidDist_farPoint_lt_step_down_right_at_bottom`,
  `Papers.«arxiv-2408.01864».euclidDist_farPoint_gt_step_up`,
  `Papers.«arxiv-2408.01864».euclidDist_farPoint_lt_step_up_at_radius_one`: stepwise Euclidean
  distance inequalities `\eqref{eqdE1}` and `\eqref{eqdE2}` and their boundary counterexamples.
- `Papers.«arxiv-2408.01864».euclidFarPoint_mem_parabolicSphere_origin`,
  `Papers.«arxiv-2408.01864».euclidOppPoint_mem_parabolicSphere_origin`,
  `Papers.«arxiv-2408.01864».dist_euclidOppPoint_euclidFarPoint`,
  `Papers.«arxiv-2408.01864».euclidDiam_parabolicBall_origin`,
  `Papers.«arxiv-2408.01864».euclidDiamSq_parabolicBall_origin_initial_values`,
  `Papers.«arxiv-2408.01864».euclidDiamSq_parabolicBall_origin_six_ne_1360`,
  `Papers.«arxiv-2408.01864».euclidDiamSq_parabolicBall_origin_nine_ne_6516`: global Euclidean
  diameter of $\mathscr{B}_{\mathrm{pc}}(O, r)$.

## Source correspondence
- `arXiv:2408.01864`, Section 2.2.3 (Euclidean width $\sqrt{2}\,r$, inequalities `\eqref{eqdE1}` and
  `\eqref{eqdE2}`, points $Q(r)$ and $P(r)$ in `\eqref{eqQr}`–`\eqref{eqyr}`, and closed-form
  diameter `\eqref{eqEdiar}`).
-/

@[expose] public section

namespace Papers.arxiv_2408_01864

section EuclideanWidthAndDiameter

/-- Canonical embedding of the integer lattice $\mathbb{Z} \times \mathbb{Z}$ into Mathlib's
2-dimensional Euclidean space `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def toEuclideanPlane (p : ℤ × ℤ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(p.1 : ℝ), (p.2 : ℝ)]

/-- Definitional unfolding of `toEuclideanPlane`. -/
lemma toEuclideanPlane_def (p : ℤ × ℤ) :
    toEuclideanPlane p = WithLp.toLp 2 ![(p.1 : ℝ), (p.2 : ℝ)] := rfl

/-- The squared Euclidean distance between two lattice points embedded in
`EuclideanSpace ℝ (Fin 2)`. -/
lemma dist_sq_toEuclideanPlane (p q : ℤ × ℤ) :
    dist (toEuclideanPlane p) (toEuclideanPlane q) ^ 2 =
      ((p.1 : ℝ) - (q.1 : ℝ)) ^ 2 + ((p.2 : ℝ) - (q.2 : ℝ)) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [toEuclideanPlane, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.dist_eq, sq_abs]
  rw [Real.sq_sqrt (by positivity)]

/-- The Euclidean distance $d_E(p, q)$ between two lattice points in `EuclideanSpace ℝ (Fin 2)`. -/
lemma dist_toEuclideanPlane (p q : ℤ × ℤ) :
    dist (toEuclideanPlane p) (toEuclideanPlane q) =
      Real.sqrt (((p.1 : ℝ) - (q.1 : ℝ)) ^ 2 + ((p.2 : ℝ) - (q.2 : ℝ)) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [toEuclideanPlane, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.dist_eq, sq_abs]

/-- Section 2.2.3, Euclidean strip width: for every integer $r \ge 0$, the closed ball
$\mathscr{B}_{\mathrm{pc}}(O, r)$ lies completely between the parallel lines $y = x - r$ and
$y = x + r$ (with signed orthogonal height
$\frac{y - x}{\sqrt{2}} \in [-\frac{r}{\sqrt{2}}, \frac{r}{\sqrt{2}}]$), both bounding lines are
attained by $(r, 0), (0, r) \in \mathscr{B}_{\mathrm{pc}}(O, r)$, and the orthogonal width of
this strip is $\sqrt{2}\,r$. -/
theorem euclidStripWidth_parabolicBall_origin {r : ℤ} (hr : 0 ≤ r) :
    (∀ p ∈ parabolicBall (0, 0) r,
      -(r : ℝ) / Real.sqrt 2 ≤ ((p.2 : ℝ) - (p.1 : ℝ)) / Real.sqrt 2 ∧
        ((p.2 : ℝ) - (p.1 : ℝ)) / Real.sqrt 2 ≤ (r : ℝ) / Real.sqrt 2) ∧
    ((0, r) ∈ parabolicBall (0, 0) r ∧
      (((r : ℝ) - (0 : ℝ)) / Real.sqrt 2 = (r : ℝ) / Real.sqrt 2)) ∧
    ((r, 0) ∈ parabolicBall (0, 0) r ∧
      (((0 : ℝ) - (r : ℝ)) / Real.sqrt 2 = -(r : ℝ) / Real.sqrt 2)) ∧
    ((r : ℝ) / Real.sqrt 2 - (-(r : ℝ) / Real.sqrt 2) = Real.sqrt 2 * (r : ℝ)) := by
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ⟨?_, by ring⟩, ⟨?_, by ring⟩, ?_⟩
  · intro p hp
    rw [mem_parabolicBall_iff] at hp
    have habs := abs_sub_coords_le_parabolicTaxicabDist p
    have hbounds : -(r : ℝ) ≤ (p.2 : ℝ) - (p.1 : ℝ) ∧ (p.2 : ℝ) - (p.1 : ℝ) ≤ (r : ℝ) := by
      have hbounds_z : -r ≤ p.2 - p.1 ∧ p.2 - p.1 ≤ r := by
        rcases abs_cases (p.2 - p.1) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
      exact ⟨by exact_mod_cast hbounds_z.1, by exact_mod_cast hbounds_z.2⟩
    constructor
    · exact div_le_div_of_nonneg_right hbounds.1 (le_of_lt hsq2_pos)
    · exact div_le_div_of_nonneg_right hbounds.2 (le_of_lt hsq2_pos)
  · rw [mem_parabolicBall_iff]
    have h0 : (0 : ℤ) ∈ frontierProj r r := by
      rw [frontierProj_diag hr, Set.mem_Icc]
      exact ⟨by omega, choose_two_nonneg hr⟩
    rw [mem_frontierProj_iff] at h0
    have hdist : (parabolicTaxicabDist (0, 0) (0, r) : ℤ) = r := by simpa using h0
    omega
  · rw [mem_parabolicBall_iff]
    have h0 : r ∈ frontierProj r (-r) := by
      rw [frontierProj_antiDiag hr, Set.mem_Icc]
      refine ⟨hr, ?_⟩
      have h2 : 2 * Ring.choose (r + 1) 2 = (r + 1) * r := by
        have := two_mul_choose_two (r + 1)
        simpa using this
      have hr_sq : r ≤ r * r := by
        by_cases hr0 : r = 0
        · subst hr0; simp
        · nlinarith
      linarith
    rw [mem_frontierProj_iff] at h0
    have hrr : r + -r = 0 := by omega
    rw [hrr] at h0
    simp [h0]
  · field_simp [ne_of_gt hsq2_pos]
    rw [hsq2_sq]
    ring

/-- The lower-right extreme point $Q(r) = \left(\frac{r(r+1)}{2}, \frac{r(r-1)}{2}\right)$
(`\eqref{eqQr}`) realizing the Euclidean diameter of $\mathscr{B}_{\mathrm{pc}}(O, r)$. -/
def euclidFarPoint (r : ℤ) : ℤ × ℤ :=
  (Ring.choose (r + 1) 2, Ring.choose r 2)

/-- The diagonal line intercept $c(r) = r - 2\lfloor r/3 \rfloor$ (`\eqref{eqcr}`) of the
diametrically opposite point $P(r)$. -/
def euclidOppIntercept (r : ℤ) : ℤ :=
  r - 2 * (r / 3)

/-- The first coordinate $x(r) = -\lfloor (r+1)(r+2)/6 \rfloor$ (`\eqref{eqxr}`) of the
diametrically opposite point $P(r)$. -/
def euclidOppX (r : ℤ) : ℤ :=
  -(((r + 1) * (r + 2)) / 6)

/-- The second coordinate $y(r) = x(r) + c(r)$ (`\eqref{eqyr}`) of the diametrically opposite
point $P(r)$. -/
def euclidOppY (r : ℤ) : ℤ :=
  euclidOppX r + euclidOppIntercept r

/-- The diametrically opposite point $P(r) = (x(r), y(r))$ (`\eqref{eqPr}`) to $Q(r)$ in
$\mathscr{B}_{\mathrm{pc}}(O, r)$. -/
def euclidOppPoint (r : ℤ) : ℤ × ℤ :=
  (euclidOppX r, euclidOppY r)

/-- Exact domain characterization for `\eqref{eqdE1}`: moving down-right from $(x, y)$ to
$(x + 1, y - 1)$ strictly decreases Euclidean distance to $Q(r)$ if and only if $y - x > 1 - r$. -/
theorem euclidDist_farPoint_step_down_right_iff {r x y : ℤ} :
    dist (toEuclideanPlane (euclidFarPoint r)) (toEuclideanPlane (x + 1, y - 1)) <
      dist (toEuclideanPlane (euclidFarPoint r)) (toEuclideanPlane (x, y)) ↔ 1 - r < y - x := by
  have h1 := dist_sq_toEuclideanPlane (euclidFarPoint r) (x + 1, y - 1)
  have h2 := dist_sq_toEuclideanPlane (euclidFarPoint r) (x, y)
  have hch1 := two_mul_choose_two (r + 1)
  have hch2 := two_mul_choose_two r
  have hdiff : ((euclidFarPoint r).1 : ℤ) - (euclidFarPoint r).2 = r := by
    dsimp only [euclidFarPoint]
    nlinarith
  have hdiff_r : ((euclidFarPoint r).1 : ℝ) - ((euclidFarPoint r).2 : ℝ) = (r : ℝ) := by
    exact_mod_cast hdiff
  have hd1_nonneg :
      0 ≤ dist (toEuclideanPlane (euclidFarPoint r)) (toEuclideanPlane (x + 1, y - 1)) :=
    dist_nonneg
  have hd2_nonneg :
      0 ≤ dist (toEuclideanPlane (euclidFarPoint r)) (toEuclideanPlane (x, y)) :=
    dist_nonneg
  constructor
  · intro hlt
    have hsq_lt :
        dist (toEuclideanPlane (euclidFarPoint r)) (toEuclideanPlane (x + 1, y - 1)) ^ 2 <
          dist (toEuclideanPlane (euclidFarPoint r)) (toEuclideanPlane (x, y)) ^ 2 := by
      nlinarith
    rw [h1, h2] at hsq_lt
    push_cast at hsq_lt
    have hreal : (1 : ℝ) - (r : ℝ) < (y : ℝ) - (x : ℝ) := by nlinarith
    exact_mod_cast hreal
  · intro hxy
    have hxy_r : (1 : ℝ) - (r : ℝ) < (y : ℝ) - (x : ℝ) := by exact_mod_cast hxy
    have hsq_lt :
        dist (toEuclideanPlane (euclidFarPoint r)) (toEuclideanPlane (x + 1, y - 1)) ^ 2 <
          dist (toEuclideanPlane (euclidFarPoint r)) (toEuclideanPlane (x, y)) ^ 2 := by
      rw [h1, h2]
      push_cast
      nlinarith
    nlinarith

/-- Stepwise Euclidean distance inequality `\eqref{eqdE1}`: moving down-right from $(x, y)$ to
$(x + 1, y - 1)$ strictly decreases Euclidean distance to $Q(r)$ whenever $y - x > 1 - r$. -/
theorem euclidDist_farPoint_gt_step_down_right {r x y : ℤ} (hxy : 1 - r < y - x) :
    dist (toEuclideanPlane (euclidFarPoint r)) (toEuclideanPlane (x + 1, y - 1)) <
      dist (toEuclideanPlane (euclidFarPoint r)) (toEuclideanPlane (x, y)) :=
  euclidDist_farPoint_step_down_right_iff.mpr hxy

/-- Counterexample showing that `\eqref{eqdE1}` fails at the bottom corner
$(0, -r) \in \mathscr{B}_{\mathrm{pc}}(O, r) \cap \mathcal{Q}_{\mathrm{III}}$ for every $r \ge 1$.
-/
theorem euclidDist_farPoint_lt_step_down_right_at_bottom {r : ℤ} (hr : 1 ≤ r) :
    (0, -r) ∈ parabolicBall (0, 0) r ∩ quadrantIII ∧
      dist (toEuclideanPlane (euclidFarPoint r)) (toEuclideanPlane (0, -r)) <
        dist (toEuclideanPlane (euclidFarPoint r)) (toEuclideanPlane (1, -r - 1)) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [mem_parabolicBall_iff]
    have h0 : (0 : ℤ) ∈ frontierProj r (-r) := by
      rw [frontierProj_antiDiag (by omega), Set.mem_Icc]
      exact ⟨le_rfl, choose_two_nonneg (by omega)⟩
    rw [mem_frontierProj_iff] at h0
    have h0r : (0 : ℤ) + -r = -r := by omega
    rw [h0r] at h0
    exact le_of_eq h0
  · simp only [mem_quadrantIII_iff, le_rfl, Left.neg_nonpos_iff, true_and]
    omega
  · have h1 := dist_sq_toEuclideanPlane (euclidFarPoint r) (0, -r)
    have h2 := dist_sq_toEuclideanPlane (euclidFarPoint r) (1, -r - 1)
    have hch1 := two_mul_choose_two (r + 1)
    have hch2 := two_mul_choose_two r
    have hdiff : ((euclidFarPoint r).1 : ℤ) - (euclidFarPoint r).2 = r := by
      dsimp only [euclidFarPoint]
      nlinarith
    have hdiff_r : ((euclidFarPoint r).1 : ℝ) - ((euclidFarPoint r).2 : ℝ) = (r : ℝ) := by
      exact_mod_cast hdiff
    have hr_r : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hsq_lt :
        dist (toEuclideanPlane (euclidFarPoint r)) (toEuclideanPlane (0, -r)) ^ 2 <
          dist (toEuclideanPlane (euclidFarPoint r)) (toEuclideanPlane (1, -r - 1)) ^ 2 := by
      rw [h1, h2]
      push_cast
      nlinarith
    nlinarith [dist_nonneg (x := toEuclideanPlane (euclidFarPoint r))
      (y := toEuclideanPlane (0, -r)),
      dist_nonneg (x := toEuclideanPlane (euclidFarPoint r))
      (y := toEuclideanPlane (1, -r - 1))]

/-- Exact domain characterization for `\eqref{eqdE2}`: moving upward from $(x, y)$ to
$(x, y + 1)$ strictly decreases Euclidean distance to $Q(r)$ if and only if $y < \binom{r}{2}$,
which holds throughout $\mathcal{Q}_{\mathrm{III}}$ whenever $r \ge 2$. -/
theorem euclidDist_farPoint_step_up_iff {r x y : ℤ} :
    dist (toEuclideanPlane (euclidFarPoint r)) (toEuclideanPlane (x, y + 1)) <
      dist (toEuclideanPlane (euclidFarPoint r)) (toEuclideanPlane (x, y)) ↔
        y < Ring.choose r 2 := by
  have h1 := dist_sq_toEuclideanPlane (euclidFarPoint r) (x, y + 1)
  have h2 := dist_sq_toEuclideanPlane (euclidFarPoint r) (x, y)
  have hid :
      (((Ring.choose r 2 : ℤ) : ℝ) - ((y : ℝ) + 1)) ^ 2 +
          (2 * (((Ring.choose r 2 : ℤ) : ℝ) - (y : ℝ)) - 1) =
        (((Ring.choose r 2 : ℤ) : ℝ) - (y : ℝ)) ^ 2 := by
    ring
  have hd1_nonneg :
      0 ≤ dist (toEuclideanPlane (euclidFarPoint r)) (toEuclideanPlane (x, y + 1)) :=
    dist_nonneg
  have hd2_nonneg :
      0 ≤ dist (toEuclideanPlane (euclidFarPoint r)) (toEuclideanPlane (x, y)) :=
    dist_nonneg
  constructor
  · intro hlt
    have hsq_lt :
        dist (toEuclideanPlane (euclidFarPoint r)) (toEuclideanPlane (x, y + 1)) ^ 2 <
          dist (toEuclideanPlane (euclidFarPoint r)) (toEuclideanPlane (x, y)) ^ 2 := by
      nlinarith
    rw [h1, h2] at hsq_lt
    dsimp only [euclidFarPoint] at hsq_lt
    push_cast at hsq_lt
    have hreal : (y : ℝ) < ((Ring.choose r 2 : ℤ) : ℝ) := by linarith
    exact_mod_cast hreal
  · intro hy
    have h1_le : (y : ℝ) + 1 ≤ ((Ring.choose r 2 : ℤ) : ℝ) := by
      exact_mod_cast (show y + 1 ≤ Ring.choose r 2 by omega)
    have hsq_lt :
        dist (toEuclideanPlane (euclidFarPoint r)) (toEuclideanPlane (x, y + 1)) ^ 2 <
          dist (toEuclideanPlane (euclidFarPoint r)) (toEuclideanPlane (x, y)) ^ 2 := by
      rw [h1, h2]
      dsimp only [euclidFarPoint]
      push_cast
      linarith
    nlinarith

/-- Stepwise Euclidean distance inequality `\eqref{eqdE2}`: moving upward from $(x, y)$ to
$(x, y + 1)$ strictly decreases Euclidean distance to $Q(r)$ whenever $y < \binom{r}{2}$. -/
theorem euclidDist_farPoint_gt_step_up {r x y : ℤ} (hy : y < Ring.choose r 2) :
    dist (toEuclideanPlane (euclidFarPoint r)) (toEuclideanPlane (x, y + 1)) <
      dist (toEuclideanPlane (euclidFarPoint r)) (toEuclideanPlane (x, y)) :=
  euclidDist_farPoint_step_up_iff.mpr hy

/-- Counterexample showing that `\eqref{eqdE2}` fails at $r = 1$ for
$(-1, 0) \in \mathscr{B}_{\mathrm{pc}}(O, 1) \cap \mathcal{Q}_{\mathrm{III}}$. -/
theorem euclidDist_farPoint_lt_step_up_at_radius_one :
    (-1, 0) ∈ parabolicBall (0, 0) 1 ∩ quadrantIII ∧
      dist (toEuclideanPlane (euclidFarPoint 1)) (toEuclideanPlane (-1, 0)) <
        dist (toEuclideanPlane (euclidFarPoint 1)) (toEuclideanPlane (-1, 1)) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [mem_parabolicBall_iff]
    have hmem : (-1, 0) ∈ parabolicSphere (0, 0) 1 := by
      rw [parabolicSphere_origin_one]; simp
    rw [mem_parabolicSphere_iff] at hmem
    omega
  · simp [mem_quadrantIII_iff]
  · have hq : euclidFarPoint 1 = (1, 0) := by
      dsimp only [euclidFarPoint]
      have h1 : Ring.choose (2 : ℤ) 2 = 1 := by
        have := two_mul_choose_two 2
        omega
      have h2 : Ring.choose (1 : ℤ) 2 = 0 := by
        have := two_mul_choose_two 1
        omega
      ext <;> simp [h1, h2]
    rw [hq]
    have h1 := dist_sq_toEuclideanPlane (1, 0) (-1, 0)
    have h2 := dist_sq_toEuclideanPlane (1, 0) (-1, 1)
    have hsq_lt :
        dist (toEuclideanPlane (1, 0)) (toEuclideanPlane (-1, 0)) ^ 2 <
          dist (toEuclideanPlane (1, 0)) (toEuclideanPlane (-1, 1)) ^ 2 := by
      rw [h1, h2]
      norm_num
    nlinarith [dist_nonneg (x := toEuclideanPlane (1, 0)) (y := toEuclideanPlane (-1, 0)),
      dist_nonneg (x := toEuclideanPlane (1, 0)) (y := toEuclideanPlane (-1, 1))]

/-- For every integer $r \ge 0$, the point $Q(r)$ lies on the sphere
$\partial\mathscr{B}_{\mathrm{pc}}(O, r)$. -/
theorem euclidFarPoint_mem_parabolicSphere_origin {r : ℤ} (hr : 0 ≤ r) :
    euclidFarPoint r ∈ parabolicSphere (0, 0) r := by
  have hch1 := two_mul_choose_two (r + 1)
  have hch2 := two_mul_choose_two r
  have hdiff : Ring.choose r 2 = Ring.choose (r + 1) 2 + -r := by nlinarith
  have hx : Ring.choose (r + 1) 2 ∈ frontierProj r (-r) := by
    rw [frontierProj_antiDiag hr, Set.mem_Icc]
    exact ⟨choose_two_nonneg (by omega), le_rfl⟩
  rw [mem_frontierProj_iff] at hx
  rw [mem_parabolicSphere_iff]
  dsimp only [euclidFarPoint]
  rwa [hdiff]

/-- For every integer $r \ge 0$, the point $P(r)$ lies on the sphere
$\partial\mathscr{B}_{\mathrm{pc}}(O, r)$. -/
theorem euclidOppPoint_mem_parabolicSphere_origin {r : ℤ} (hr : 0 ≤ r) :
    euclidOppPoint r ∈ parabolicSphere (0, 0) r := by
  by_cases hr3 : r < 3
  · interval_cases r
    · have hp : euclidOppPoint 0 = (0, 0) := by
        dsimp only [euclidOppPoint, euclidOppX, euclidOppY, euclidOppIntercept]; decide
      rw [hp, parabolicSphere_zero]; simp
    · have hp : euclidOppPoint 1 = (-1, 0) := by
        dsimp only [euclidOppPoint, euclidOppX, euclidOppY, euclidOppIntercept]; decide
      rw [hp, parabolicSphere_origin_one]; simp
    · have hp : euclidOppPoint 2 = (-2, 0) := by
        dsimp only [euclidOppPoint, euclidOppX, euclidOppY, euclidOppIntercept]; decide
      rw [hp, parabolicSphere_origin_two]; simp
  · have hr_ge : 3 ≤ r := by omega
    set k : ℤ := r / 3
    set s : ℤ := r % 3
    have hrs : r = 3 * k + s := (Int.mul_ediv_add_emod r 3).symm
    have hs0 : 0 ≤ s := Int.emod_nonneg r (by norm_num)
    have hs3 : s < 3 := Int.emod_lt_of_pos r (by norm_num)
    have hk1 : 1 ≤ k := by omega
    have hc_eq : euclidOppIntercept r = r - 2 * k := rfl
    have hc_pos : 0 < euclidOppIntercept r := by omega
    have hcr : euclidOppIntercept r ≤ r - 2 := by omega
    have hpar : euclidOppIntercept r ≡ r [ZMOD 2] :=
      Int.modEq_iff_dvd.mpr ⟨k, by dsimp only [euclidOppIntercept, k]; ring⟩
    have hck : |euclidOppIntercept r| = r - 2 * k := by
      rw [abs_of_pos hc_pos, hc_eq]
    have hx_val : 2 * euclidOppX r = -(k + 1) * (2 * r - 3 * k) := by
      have hopp_eq : euclidOppX r = -(((r + 1) * (r + 2)) / 6) := rfl
      have heven : 2 * (((k + 1) * (2 * r - 3 * k)) / 2) = (k + 1) * (2 * r - 3 * k) := by
        by_cases hk0 : k % 2 = 0
        · have h2 : (2 * r - 3 * k) % 2 = 0 := by omega
          obtain ⟨m, hm⟩ := Int.dvd_of_emod_eq_zero h2
          have hfac : (k + 1) * (2 * r - 3 * k) = 2 * ((k + 1) * m) := by rw [hm]; ring
          rw [hfac, Int.mul_ediv_cancel_left _ (by norm_num)]
        · have h1 : (k + 1) % 2 = 0 := by omega
          obtain ⟨m, hm⟩ := Int.dvd_of_emod_eq_zero h1
          have hfac : (k + 1) * (2 * r - 3 * k) = 2 * (m * (2 * r - 3 * k)) := by rw [hm]; ring
          rw [hfac, Int.mul_ediv_cancel_left _ (by norm_num)]
      have heven' :
          2 * (((k + 1) * (2 * r - 3 * k)) / 2) = -(-(k + 1) * (2 * r - 3 * k)) := by
        linarith
      have hdiv : ((r + 1) * (r + 2)) / 6 = ((k + 1) * (2 * r - 3 * k)) / 2 := by
        rcases (show s = 0 ∨ s = 1 ∨ s = 2 by omega) with hs | hs | hs <;> rw [hs] at hrs
        · have h2 : 2 * Ring.choose (k + 1) 2 = (k + 1) * k := by
            have := two_mul_choose_two (k + 1)
            simpa using this
          have hnum : (r + 1) * (r + 2) = 18 * Ring.choose (k + 1) 2 + 2 := by
            rw [hrs]
            have : (3 * k + 0 + 1) * (3 * k + 0 + 2) = 9 * ((k + 1) * k) + 2 := by ring
            linarith
          have hnum2 : (k + 1) * (2 * r - 3 * k) = 6 * Ring.choose (k + 1) 2 := by
            rw [hrs]
            have : (k + 1) * (2 * (3 * k + 0) - 3 * k) = 3 * ((k + 1) * k) := by ring
            linarith
          omega
        · have hnum : (r + 1) * (r + 2) = 3 * ((k + 1) * (2 * r - 3 * k)) := by
            rw [hrs]; ring
          omega
        · have hnum : (r + 1) * (r + 2) = 3 * ((k + 1) * (2 * r - 3 * k)) := by
            rw [hrs]; ring
          omega
      omega
    have hx_mem : euclidOppX r ∈ frontierProjNeg r (euclidOppIntercept r) := by
      rw [frontierProjNeg_of_pos hr hc_pos hcr hpar hck]
      split_ifs with hmod
      · refine ⟨0, Set.left_mem_Icc.mpr (by omega), ?_⟩
        have hch := two_mul_choose_two (k + 1)
        nlinarith
      · refine ⟨k - r, Set.left_mem_Icc.mpr (by omega), ?_⟩
        have hch := two_mul_choose_two k
        nlinarith
    rw [mem_frontierProjNeg_iff, mem_frontierProj_iff] at hx_mem
    rw [mem_parabolicSphere_iff]
    exact hx_mem.1

/-- Closed-form Euclidean distance formula `\eqref{eqEdiar}` between $P(r)$ and $Q(r)$ for every
integer $r \ge 0$. -/
theorem dist_euclidOppPoint_euclidFarPoint {r : ℤ} (_hr : 0 ≤ r) :
    dist (toEuclideanPlane (euclidOppPoint r)) (toEuclideanPlane (euclidFarPoint r)) =
      Real.sqrt
        ((((r : ℝ) * ((r : ℝ) + 1)) / 2 + (((((r + 1) * (r + 2)) / 6 : ℤ)) : ℝ)) ^ 2 +
          (((r : ℝ) * ((r : ℝ) - 3)) / 2 + (((((r + 1) * (r + 2)) / 6 : ℤ)) : ℝ) +
            2 * (((r / 3 : ℤ)) : ℝ)) ^ 2) := by
  rw [dist_toEuclideanPlane]
  have hch1 : 2 * Ring.choose (r + 1) 2 = (r + 1) * r := by
    have := two_mul_choose_two (r + 1)
    simpa using this
  have hch2 := two_mul_choose_two r
  have hch1_r : ((Ring.choose (r + 1) 2 : ℤ) : ℝ) = ((r : ℝ) * ((r : ℝ) + 1)) / 2 := by
    have h : ((2 * Ring.choose (r + 1) 2 : ℤ) : ℝ) = (((r + 1) * r : ℤ) : ℝ) :=
      congrArg Int.cast hch1
    simp only [Int.cast_mul, Int.cast_ofNat, Int.cast_add, Int.cast_one] at h
    linarith
  have hch2_r : ((Ring.choose r 2 : ℤ) : ℝ) = ((r : ℝ) * ((r : ℝ) - 1)) / 2 := by
    have h : ((2 * Ring.choose r 2 : ℤ) : ℝ) = ((r * (r - 1) : ℤ) : ℝ) :=
      congrArg Int.cast hch2
    simp only [Int.cast_mul, Int.cast_ofNat, Int.cast_sub, Int.cast_one] at h
    linarith
  dsimp only [euclidOppPoint, euclidOppX, euclidOppY, euclidOppIntercept, euclidFarPoint]
  rw [hch1_r, hch2_r]
  push_cast
  congr 1
  ring

private lemma sq_le_sq_of_abs_le {a M : ℤ} (hlo : -M ≤ a) (hhi : a ≤ M) : a ^ 2 ≤ M ^ 2 := by
  have hprod : 0 ≤ (M - a) * (M + a) := mul_nonneg (by omega) (by omega)
  linarith

private lemma quad_le_euclidOppX_bound {r m : ℤ} (hr : 0 ≤ r) :
    m * (2 * r + 3 - 3 * m) ≤ 2 * (((r + 1) * (r + 2)) / 6) := by
  have hrem : (r + 1) * (r + 2) = 6 * (((r + 1) * (r + 2)) / 6) + ((r + 1) * (r + 2)) % 6 :=
    (Int.mul_ediv_add_emod _ 6).symm
  have hmod_le : ((r + 1) * (r + 2)) % 6 ≤ 2 := by
    have hs0 : 0 ≤ r % 3 := Int.emod_nonneg r (by norm_num)
    have hs3 : r % 3 < 3 := Int.emod_lt_of_pos r (by norm_num)
    generalize hq3 : r / 3 = q3
    generalize hs3 : r % 3 = s3
    have hrs : r = 3 * q3 + s3 := by
      have := (Int.mul_ediv_add_emod r 3).symm
      rw [hq3, hs3] at this
      exact this
    rcases (show s3 = 0 ∨ s3 = 1 ∨ s3 = 2 by omega) with hs | hs | hs <;> rw [hs] at hrs
    · have : (r + 1) * (r + 2) = 6 * (3 * q3 * (q3 + 1) / 2) + 2 := by
        have hdiv2 : 2 * (3 * q3 * (q3 + 1) / 2) = 3 * q3 * (q3 + 1) := by
          by_cases hq0 : q3 % 2 = 0
          · obtain ⟨a, ha⟩ := Int.dvd_of_emod_eq_zero hq0
            have hfac : 3 * q3 * (q3 + 1) = 2 * (3 * a * (q3 + 1)) := by rw [ha]; ring
            rw [hfac, Int.mul_ediv_cancel_left _ (by norm_num)]
          · have hq1 : (q3 + 1) % 2 = 0 := by omega
            obtain ⟨a, ha⟩ := Int.dvd_of_emod_eq_zero hq1
            have hfac : 3 * q3 * (q3 + 1) = 2 * (3 * q3 * a) := by rw [ha]; ring
            rw [hfac, Int.mul_ediv_cancel_left _ (by norm_num)]
        have hpoly : (r + 1) * (r + 2) = 3 * (3 * q3 * (q3 + 1)) + 2 := by rw [hrs]; ring
        omega
      omega
    · have : (r + 1) * (r + 2) = 6 * (((3 * q3 + 2) * (q3 + 1)) / 2) := by
        have hdiv2 : 2 * (((3 * q3 + 2) * (q3 + 1)) / 2) = (3 * q3 + 2) * (q3 + 1) := by
          by_cases hq0 : q3 % 2 = 0
          · obtain ⟨a, ha⟩ := Int.dvd_of_emod_eq_zero hq0
            have hfac : (3 * q3 + 2) * (q3 + 1) = 2 * ((3 * a + 1) * (q3 + 1)) := by rw [ha]; ring
            rw [hfac, Int.mul_ediv_cancel_left _ (by norm_num)]
          · have hq1 : (q3 + 1) % 2 = 0 := by omega
            obtain ⟨a, ha⟩ := Int.dvd_of_emod_eq_zero hq1
            have hfac : (3 * q3 + 2) * (q3 + 1) = 2 * ((3 * q3 + 2) * a) := by rw [ha]; ring
            rw [hfac, Int.mul_ediv_cancel_left _ (by norm_num)]
        have hpoly : (r + 1) * (r + 2) = 3 * ((3 * q3 + 2) * (q3 + 1)) := by rw [hrs]; ring
        omega
      omega
    · have : (r + 1) * (r + 2) = 6 * (((q3 + 1) * (3 * q3 + 4)) / 2) := by
        have hdiv2 : 2 * (((q3 + 1) * (3 * q3 + 4)) / 2) = (q3 + 1) * (3 * q3 + 4) := by
          by_cases hq0 : q3 % 2 = 0
          · obtain ⟨a, ha⟩ := Int.dvd_of_emod_eq_zero hq0
            have hfac : (q3 + 1) * (3 * q3 + 4) = 2 * ((q3 + 1) * (3 * a + 2)) := by rw [ha]; ring
            rw [hfac, Int.mul_ediv_cancel_left _ (by norm_num)]
          · have hq1 : (q3 + 1) % 2 = 0 := by omega
            obtain ⟨a, ha⟩ := Int.dvd_of_emod_eq_zero hq1
            have hfac : (q3 + 1) * (3 * q3 + 4) = 2 * (a * (3 * q3 + 4)) := by rw [ha]; ring
            rw [hfac, Int.mul_ediv_cancel_left _ (by norm_num)]
        have hpoly : (r + 1) * (r + 2) = 3 * ((q3 + 1) * (3 * q3 + 4)) := by rw [hrs]; ring
        omega
      omega
  set t : ℤ := 3 * m - r - 2
  have hconsec : 0 ≤ t * (t + 1) := by
    by_cases ht0 : 0 ≤ t
    · exact mul_nonneg ht0 (by omega)
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  have hquad3 : 3 * (m * (2 * r + 3 - 3 * m)) ≤ (r + 1) * (r + 2) := by
    dsimp only [t] at hconsec
    linarith
  have _ := hr
  omega

private lemma neg_two_mul_u_le_of_nonpos {r d' c' k z u : ℤ} (hd'r : d' ≤ r) (hk0 : 0 ≤ k)
    (hc' : c' = -(d' - 2 * k))
    (hcase : (k - d' ≤ z ∧ z + (c' * (k - 1) - Ring.choose k 2) = u) ∨
      (0 ≤ z ∧ z + (c' * k - Ring.choose (k + 1) 2) = u)) :
    -2 * u ≤ k * (2 * r + 3 - 3 * k) := by
  have hch1 := two_mul_choose_two k
  have hch2 := two_mul_choose_two (k + 1)
  have hrk : 0 ≤ (r - d') * k := mul_nonneg (by omega) hk0
  rcases hcase with ⟨hz, hzu⟩ | ⟨hz, hzu⟩
  · subst hc' hzu
    nlinarith
  · subst hc' hzu
    nlinarith

private lemma neg_two_mul_u_le_of_pos {r d' c' k z u : ℤ} (hd'r : d' ≤ r) (hk0 : 0 ≤ k)
    (hc' : c' = d' - 2 * k)
    (hcase : (0 ≤ z ∧ z + (-c' * (k + 1) - Ring.choose (k + 1) 2) = u) ∨
      (k - d' ≤ z ∧ z + (-c' * k - Ring.choose k 2) = u)) :
    -2 * u ≤ (k + 1) * (2 * r + 3 - 3 * (k + 1)) := by
  have hch1 := two_mul_choose_two k
  have hch2 := two_mul_choose_two (k + 1)
  have hrk : 0 ≤ (r - d') * (k + 1) := mul_nonneg (by omega) (by omega)
  rcases hcase with ⟨hz, hzu⟩ | ⟨hz, hzu⟩
  · subst hc' hzu
    nlinarith
  · subst hc' hzu
    nlinarith

private lemma neg_sum_le_of_nonpos {r d' c' k z u : ℤ} (hd'r : d' ≤ r) (hk0 : 0 ≤ k)
    (hc' : c' = -(d' - 2 * k))
    (hcase : (k - d' ≤ z ∧ z + (c' * (k - 1) - Ring.choose k 2) = u) ∨
      (0 ≤ z ∧ z + (c' * k - Ring.choose (k + 1) 2) = u)) :
    3 * (-(2 * u + c')) ≤ r ^ 2 + 2 * r := by
  have hch1 := two_mul_choose_two k
  have hch2 := two_mul_choose_two (k + 1)
  have hrk : 0 ≤ (r - d') * (2 * k + 1) := mul_nonneg (by omega) (by omega)
  set t : ℤ := 3 * k - r
  have hconsec : 0 ≤ t * (t + 1) := by
    by_cases ht0 : 0 ≤ t
    · exact mul_nonneg ht0 (by omega)
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  dsimp only [t] at hconsec
  rcases hcase with ⟨hz, hzu⟩ | ⟨hz, hzu⟩
  · subst hc' hzu
    nlinarith
  · subst hc' hzu
    nlinarith

private lemma neg_sum_le_of_pos {r d' c' k z u : ℤ} (hd'r : d' ≤ r) (hk0 : 0 ≤ k)
    (hc' : c' = d' - 2 * k)
    (hcase : (0 ≤ z ∧ z + (-c' * (k + 1) - Ring.choose (k + 1) 2) = u) ∨
      (k - d' ≤ z ∧ z + (-c' * k - Ring.choose k 2) = u)) :
    3 * (-(2 * u + c')) ≤ r ^ 2 + 2 * r := by
  have hch1 := two_mul_choose_two k
  have hch2 := two_mul_choose_two (k + 1)
  have hrk : 0 ≤ (r - d') * (2 * k + 1) := mul_nonneg (by omega) (by omega)
  set t : ℤ := 3 * k - r
  have hconsec : 0 ≤ t * (t + 1) := by
    by_cases ht0 : 0 ≤ t
    · exact mul_nonneg ht0 (by omega)
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  dsimp only [t] at hconsec
  rcases hcase with ⟨hz, hzu⟩ | ⟨hz, hzu⟩
  · subst hc' hzu
    nlinarith
  · subst hc' hzu
    nlinarith

private lemma neg_euclidOpp_sum_eq {r : ℤ} :
    -(euclidOppX r + euclidOppY r) = (r ^ 2 + 2 * r) / 3 := by
  have hs0 : 0 ≤ r % 3 := Int.emod_nonneg r (by norm_num)
  have hs3 : r % 3 < 3 := Int.emod_lt_of_pos r (by norm_num)
  generalize hq3 : r / 3 = q3
  generalize hs3 : r % 3 = s3
  have hrs : r = 3 * q3 + s3 := by
    have := (Int.mul_ediv_add_emod r 3).symm
    rw [hq3, hs3] at this
    exact this
  dsimp only [euclidOppY, euclidOppX, euclidOppIntercept]
  rw [hq3]
  rcases (show s3 = 0 ∨ s3 = 1 ∨ s3 = 2 by omega) with hs | hs | hs <;> rw [hs] at hrs
  · have hdiv6 : ((r + 1) * (r + 2)) / 6 = (3 * q3 * (q3 + 1)) / 2 := by
      have hpoly : (r + 1) * (r + 2) = 3 * (3 * q3 * (q3 + 1)) + 2 := by rw [hrs]; ring
      have hdiv2 : 2 * (3 * q3 * (q3 + 1) / 2) = 3 * q3 * (q3 + 1) := by
        by_cases hq0 : q3 % 2 = 0
        · obtain ⟨a, ha⟩ := Int.dvd_of_emod_eq_zero hq0
          have hfac : 3 * q3 * (q3 + 1) = 2 * (3 * a * (q3 + 1)) := by rw [ha]; ring
          rw [hfac, Int.mul_ediv_cancel_left _ (by norm_num)]
        · have hq1 : (q3 + 1) % 2 = 0 := by omega
          obtain ⟨a, ha⟩ := Int.dvd_of_emod_eq_zero hq1
          have hfac : 3 * q3 * (q3 + 1) = 2 * (3 * q3 * a) := by rw [ha]; ring
          rw [hfac, Int.mul_ediv_cancel_left _ (by norm_num)]
      omega
    have hdiv3 : (r ^ 2 + 2 * r) / 3 = 3 * q3 ^ 2 + 2 * q3 := by
      have hpoly : r ^ 2 + 2 * r = 3 * (3 * q3 ^ 2 + 2 * q3) := by rw [hrs]; ring
      omega
    have hdiv2 : 2 * (3 * q3 * (q3 + 1) / 2) = 3 * q3 * (q3 + 1) := by
      by_cases hq0 : q3 % 2 = 0
      · obtain ⟨a, ha⟩ := Int.dvd_of_emod_eq_zero hq0
        have hfac : 3 * q3 * (q3 + 1) = 2 * (3 * a * (q3 + 1)) := by rw [ha]; ring
        rw [hfac, Int.mul_ediv_cancel_left _ (by norm_num)]
      · have hq1 : (q3 + 1) % 2 = 0 := by omega
        obtain ⟨a, ha⟩ := Int.dvd_of_emod_eq_zero hq1
        have hfac : 3 * q3 * (q3 + 1) = 2 * (3 * q3 * a) := by rw [ha]; ring
        rw [hfac, Int.mul_ediv_cancel_left _ (by norm_num)]
    have hlin : 3 * q3 * (q3 + 1) - (r - 2 * q3) = 3 * q3 ^ 2 + 2 * q3 := by rw [hrs]; ring
    omega
  · have hdiv6 : ((r + 1) * (r + 2)) / 6 = ((3 * q3 + 2) * (q3 + 1)) / 2 := by
      have hpoly : (r + 1) * (r + 2) = 3 * ((3 * q3 + 2) * (q3 + 1)) := by rw [hrs]; ring
      have hdiv2 : 2 * (((3 * q3 + 2) * (q3 + 1)) / 2) = (3 * q3 + 2) * (q3 + 1) := by
        by_cases hq0 : q3 % 2 = 0
        · obtain ⟨a, ha⟩ := Int.dvd_of_emod_eq_zero hq0
          have hfac : (3 * q3 + 2) * (q3 + 1) = 2 * ((3 * a + 1) * (q3 + 1)) := by rw [ha]; ring
          rw [hfac, Int.mul_ediv_cancel_left _ (by norm_num)]
        · have hq1 : (q3 + 1) % 2 = 0 := by omega
          obtain ⟨a, ha⟩ := Int.dvd_of_emod_eq_zero hq1
          have hfac : (3 * q3 + 2) * (q3 + 1) = 2 * ((3 * q3 + 2) * a) := by rw [ha]; ring
          rw [hfac, Int.mul_ediv_cancel_left _ (by norm_num)]
      omega
    have hdiv3 : (r ^ 2 + 2 * r) / 3 = 3 * q3 ^ 2 + 4 * q3 + 1 := by
      have hpoly : r ^ 2 + 2 * r = 3 * (3 * q3 ^ 2 + 4 * q3 + 1) := by rw [hrs]; ring
      omega
    have hdiv2 : 2 * (((3 * q3 + 2) * (q3 + 1)) / 2) = (3 * q3 + 2) * (q3 + 1) := by
      by_cases hq0 : q3 % 2 = 0
      · obtain ⟨a, ha⟩ := Int.dvd_of_emod_eq_zero hq0
        have hfac : (3 * q3 + 2) * (q3 + 1) = 2 * ((3 * a + 1) * (q3 + 1)) := by rw [ha]; ring
        rw [hfac, Int.mul_ediv_cancel_left _ (by norm_num)]
      · have hq1 : (q3 + 1) % 2 = 0 := by omega
        obtain ⟨a, ha⟩ := Int.dvd_of_emod_eq_zero hq1
        have hfac : (3 * q3 + 2) * (q3 + 1) = 2 * ((3 * q3 + 2) * a) := by rw [ha]; ring
        rw [hfac, Int.mul_ediv_cancel_left _ (by norm_num)]
    have hlin : (3 * q3 + 2) * (q3 + 1) - (r - 2 * q3) = 3 * q3 ^ 2 + 4 * q3 + 1 := by
      rw [hrs]; ring
    omega
  · have hdiv6 : ((r + 1) * (r + 2)) / 6 = ((q3 + 1) * (3 * q3 + 4)) / 2 := by
      have hpoly : (r + 1) * (r + 2) = 3 * ((q3 + 1) * (3 * q3 + 4)) := by rw [hrs]; ring
      have hdiv2 : 2 * (((q3 + 1) * (3 * q3 + 4)) / 2) = (q3 + 1) * (3 * q3 + 4) := by
        by_cases hq0 : q3 % 2 = 0
        · obtain ⟨a, ha⟩ := Int.dvd_of_emod_eq_zero hq0
          have hfac : (q3 + 1) * (3 * q3 + 4) = 2 * ((q3 + 1) * (3 * a + 2)) := by rw [ha]; ring
          rw [hfac, Int.mul_ediv_cancel_left _ (by norm_num)]
        · have hq1 : (q3 + 1) % 2 = 0 := by omega
          obtain ⟨a, ha⟩ := Int.dvd_of_emod_eq_zero hq1
          have hfac : (q3 + 1) * (3 * q3 + 4) = 2 * (a * (3 * q3 + 4)) := by rw [ha]; ring
          rw [hfac, Int.mul_ediv_cancel_left _ (by norm_num)]
      omega
    have hdiv3 : (r ^ 2 + 2 * r) / 3 = 3 * q3 ^ 2 + 6 * q3 + 2 := by
      have hpoly : r ^ 2 + 2 * r = 3 * (3 * q3 ^ 2 + 6 * q3 + 2) + 2 := by rw [hrs]; ring
      omega
    have hdiv2 : 2 * (((q3 + 1) * (3 * q3 + 4)) / 2) = (q3 + 1) * (3 * q3 + 4) := by
      by_cases hq0 : q3 % 2 = 0
      · obtain ⟨a, ha⟩ := Int.dvd_of_emod_eq_zero hq0
        have hfac : (q3 + 1) * (3 * q3 + 4) = 2 * ((q3 + 1) * (3 * a + 2)) := by rw [ha]; ring
        rw [hfac, Int.mul_ediv_cancel_left _ (by norm_num)]
      · have hq1 : (q3 + 1) % 2 = 0 := by omega
        obtain ⟨a, ha⟩ := Int.dvd_of_emod_eq_zero hq1
        have hfac : (q3 + 1) * (3 * q3 + 4) = 2 * (a * (3 * q3 + 4)) := by rw [ha]; ring
        rw [hfac, Int.mul_ediv_cancel_left _ (by norm_num)]
    have hlin : (q3 + 1) * (3 * q3 + 4) - (r - 2 * q3) = 3 * q3 ^ 2 + 6 * q3 + 2 := by
      rw [hrs]; ring
    omega

private lemma coord_bounds_of_mem_parabolicBall_origin {r x y : ℤ} (hr : 0 ≤ r)
    (hmem : (x, y) ∈ parabolicBall (0, 0) r) :
    euclidOppX r ≤ x ∧ x ≤ Ring.choose (r + 1) 2 ∧
      euclidOppX r ≤ y ∧ y ≤ Ring.choose (r + 1) 2 ∧
      euclidOppX r + euclidOppY r ≤ x + y ∧ x + y ≤ r ^ 2 := by
  rw [mem_parabolicBall_iff] at hmem
  set d : ℤ := (parabolicTaxicabDist (0, 0) (x, y) : ℤ)
  have hd0 : 0 ≤ d := Int.natCast_nonneg _
  have hdr : d ≤ r := hmem
  set c : ℤ := y - x
  have hmem_slice : x ∈ frontierProj d c := by
    rw [mem_frontierProj_iff]
    have hxy : x + c = y := by ring
    rw [hxy]
  have hnot_empty : frontierProj d c ≠ ∅ := Set.nonempty_iff_ne_empty.mp ⟨x, hmem_slice⟩
  have hpar : c ≡ d [ZMOD 2] := by
    by_contra hnp
    exact hnot_empty (frontierProj_eq_empty_of_not_modEq_or_abs_gt hd0 (Or.inl hnp))
  have habs_le : |c| ≤ d := by
    by_contra hgt
    exact hnot_empty (frontierProj_eq_empty_of_not_modEq_or_abs_gt hd0 (Or.inr (not_le.mp hgt)))
  have hch_r1 := two_mul_choose_two (r + 1)
  have hch_r1_nonneg : 0 ≤ Ring.choose (r + 1) 2 := choose_two_nonneg (by omega)
  have hch_mono : ∀ a b : ℤ, 0 ≤ a → a ≤ b → Ring.choose a 2 ≤ Ring.choose b 2 := by
    intro a b ha hab
    have h1 := two_mul_choose_two a
    have h2 := two_mul_choose_two b
    by_cases hb0 : b = 0
    · subst hb0
      have ha0 : a = 0 := by omega
      subst ha0
      exact le_rfl
    · have hprod : 0 ≤ (b - a) * (a + b - 1) := mul_nonneg (by omega) (by omega)
      linarith
  have hx_upper_and_sum : x ≤ Ring.choose (r + 1) 2 ∧ x + y ≤ r ^ 2 := by
    by_cases hcd : c = d
    · rw [hcd, frontierProj_diag hd0, Set.mem_Icc] at hmem_slice
      have h1 : x ≤ Ring.choose (r + 1) 2 :=
        le_trans hmem_slice.2 (hch_mono d (r + 1) hd0 (by omega))
      have hch_d := two_mul_choose_two d
      have hsum : x + y ≤ r ^ 2 := by
        have hy : y = x + d := by omega
        have hdiff : 0 ≤ (r - d) * (r + d) := mul_nonneg (by omega) (by omega)
        nlinarith
      exact ⟨h1, hsum⟩
    · by_cases hcnd : c = -d
      · rw [hcnd, frontierProj_antiDiag hd0, Set.mem_Icc] at hmem_slice
        have h1 : x ≤ Ring.choose (r + 1) 2 :=
          le_trans hmem_slice.2 (hch_mono (d + 1) (r + 1) (by omega) (by omega))
        have hch_d1 := two_mul_choose_two (d + 1)
        have hsum : x + y ≤ r ^ 2 := by
          have hy : y = x - d := by omega
          have hdiff : 0 ≤ (r - d) * (r + d) := mul_nonneg (by omega) (by omega)
          nlinarith
        exact ⟨h1, hsum⟩
      · have habs_lt : |c| < d := by
          rcases abs_cases c with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
        by_cases hx0 : 0 ≤ x
        · have hmem_nn : x ∈ frontierProj d c ∩ {z : ℤ | 0 ≤ z} := ⟨hmem_slice, hx0⟩
          rcases Int.modEq_iff_dvd.mp hpar with ⟨q, hq⟩
          by_cases hc0 : 0 ≤ c
          · set k : ℤ := (d - c) / 2
            have hck : |c| = d - 2 * k := by rw [abs_of_nonneg hc0]; omega
            have hk0 : 0 ≤ k := by omega
            have hkd : k ≤ d - k := by omega
            rw [frontierProj_inter_nonneg hd0 habs_lt hpar hck, ite_eq_left hc0, Set.mem_Icc]
              at hmem_nn
            have h1 : x ≤ Ring.choose (r + 1) 2 := by
              have hstep := choose_two_add_self (d - k)
              have hle := hch_mono (d - k + 1) (r + 1) (by omega) (by omega)
              omega
            have hch_dk := two_mul_choose_two (d - k)
            have hsum : x + y ≤ r ^ 2 := by
              have h2x : 2 * x ≤ (d - k) * (d - k - 1) + 2 * k := by linarith
              have hxy_d : x + y = 2 * x + d - 2 * k := by omega
              have hdiff1 : 0 ≤ (r - d) * (r + d) := mul_nonneg (by omega) (by omega)
              have hdiff2 : 0 ≤ k * (2 * d - k - 1) := by
                by_cases hk : k = 0
                · rw [hk]; norm_num
                · exact mul_nonneg (by omega) (by omega)
              linarith
            exact ⟨h1, hsum⟩
          · have hc_neg : c < 0 := not_le.mp hc0
            set k : ℤ := (d + c) / 2
            have hck : |c| = d - 2 * k := by rw [abs_of_neg hc_neg]; omega
            have hk0 : 0 ≤ k := by omega
            have hkd : k ≤ d := by omega
            rw [frontierProj_inter_nonneg hd0 habs_lt hpar hck, ite_eq_right hc0, Set.mem_Icc]
              at hmem_nn
            have h1 : x ≤ Ring.choose (r + 1) 2 :=
              le_trans hmem_nn.2 (hch_mono (d - k + 1) (r + 1) (by omega) (by omega))
            have hch_dk1 := two_mul_choose_two (d - k + 1)
            have hsum : x + y ≤ r ^ 2 := by
              have hy : y = x + c := by omega
              have hdiff1 : 0 ≤ (r - d) * (r + d) := mul_nonneg (by omega) (by omega)
              have hdiff2 : 0 ≤ k * (2 * d - k) := mul_nonneg (by omega) (by omega)
              nlinarith
            exact ⟨h1, hsum⟩
        · have hx_neg : x < 0 := not_le.mp hx0
          refine ⟨le_trans (le_of_lt hx_neg) hch_r1_nonneg, ?_⟩
          have hc_def : c = y - x := rfl
          have hy_le : y ≤ r := by
            rcases abs_cases c with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
          have hr_sq : r ≤ r ^ 2 := by nlinarith
          omega
  have hy_upper : y ≤ Ring.choose (r + 1) 2 := by
    have hy_mem : y ∈ frontierProj d (-c) := by
      rw [mem_frontierProj_neg_iff]
      have hyc : y - c = x := by dsimp only [c]; ring
      rwa [hyc]
    have hnot_empty' : frontierProj d (-c) ≠ ∅ := Set.nonempty_iff_ne_empty.mp ⟨y, hy_mem⟩
    have hpar' : -c ≡ d [ZMOD 2] := by
      by_contra hnp
      exact hnot_empty' (frontierProj_eq_empty_of_not_modEq_or_abs_gt hd0 (Or.inl hnp))
    by_cases hcd : -c = d
    · rw [hcd, frontierProj_diag hd0, Set.mem_Icc] at hy_mem
      exact le_trans hy_mem.2 (hch_mono d (r + 1) hd0 (by omega))
    · by_cases hcnd : -c = -d
      · rw [hcnd, frontierProj_antiDiag hd0, Set.mem_Icc] at hy_mem
        exact le_trans hy_mem.2 (hch_mono (d + 1) (r + 1) (by omega) (by omega))
      · have habs_lt : |-c| < d := by
          rw [abs_neg]
          rcases abs_cases c with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
        by_cases hy0 : 0 ≤ y
        · have hmem_nn : y ∈ frontierProj d (-c) ∩ {z : ℤ | 0 ≤ z} := ⟨hy_mem, hy0⟩
          rcases Int.modEq_iff_dvd.mp hpar' with ⟨q, hq⟩
          by_cases hc0 : 0 ≤ -c
          · set k : ℤ := (d - -c) / 2
            have hck : |-c| = d - 2 * k := by rw [abs_of_nonneg hc0]; omega
            rw [frontierProj_inter_nonneg hd0 habs_lt hpar' hck, ite_eq_left hc0, Set.mem_Icc]
              at hmem_nn
            have hstep := choose_two_add_self (d - k)
            have hle := hch_mono (d - k + 1) (r + 1) (by omega) (by omega)
            omega
          · have hc_neg : -c < 0 := not_le.mp hc0
            set k : ℤ := (d + -c) / 2
            have hck : |-c| = d - 2 * k := by rw [abs_of_neg hc_neg]; omega
            rw [frontierProj_inter_nonneg hd0 habs_lt hpar' hck, ite_eq_right hc0, Set.mem_Icc]
              at hmem_nn
            exact le_trans hmem_nn.2 (hch_mono (d - k + 1) (r + 1) (by omega) (by omega))
        · exact le_trans (by omega) hch_r1_nonneg
  have hx_and_sum_lower_of_mem :
      ∀ u v : ℤ, (u, v) ∈ parabolicBall (0, 0) r →
        euclidOppX r ≤ u ∧ euclidOppX r + euclidOppY r ≤ u + v := by
    intro u v huv
    have hopp_nonpos : euclidOppX r ≤ 0 := by
      dsimp only [euclidOppX]
      have hpos : 0 ≤ ((r + 1) * (r + 2)) / 6 := Int.ediv_nonneg (by nlinarith) (by norm_num)
      omega
    have hopp_sum_nonpos : euclidOppX r + euclidOppY r ≤ 0 := by
      have hns := neg_euclidOpp_sum_eq (r := r)
      have hpos : 0 ≤ (r ^ 2 + 2 * r) / 3 := Int.ediv_nonneg (by nlinarith) (by norm_num)
      omega
    by_cases hu0 : 0 ≤ u
    · refine ⟨le_trans hopp_nonpos hu0, ?_⟩
      by_cases hv0 : 0 ≤ v
      · omega
      · have hv_neg : v < 0 := not_le.mp hv0
        have hswap : (v, u) ∈ parabolicBall (0, 0) r := swap_mem_parabolicBall_origin_iff.mpr huv
        rw [mem_parabolicBall_iff] at hswap
        set d' : ℤ := (parabolicTaxicabDist (0, 0) (v, u) : ℤ)
        have hd'0 : 0 ≤ d' := Int.natCast_nonneg _
        have hd'r : d' ≤ r := hswap
        set c' : ℤ := u - v
        have hv_slice : v ∈ frontierProj d' c' := by
          rw [mem_frontierProj_iff]
          have hvu' : v + c' = u := by ring
          rw [hvu']
        have hne' : frontierProj d' c' ≠ ∅ := Set.nonempty_iff_ne_empty.mp ⟨v, hv_slice⟩
        have hpar' : c' ≡ d' [ZMOD 2] := by
          by_contra hnp
          exact hne' (frontierProj_eq_empty_of_not_modEq_or_abs_gt hd'0 (Or.inl hnp))
        have habs' : |c'| ≤ d' := by
          by_contra hgt
          exact hne' (frontierProj_eq_empty_of_not_modEq_or_abs_gt hd'0 (Or.inr (not_le.mp hgt)))
        have hns := neg_euclidOpp_sum_eq (r := r)
        have hdiv3 : 3 * ((r ^ 2 + 2 * r) / 3) ≤ r ^ 2 + 2 * r :=
          Int.mul_ediv_self_le (by norm_num : (3 : ℤ) ≠ 0)
        by_cases hcd' : c' = d'
        · rw [hcd', frontierProj_diag hd'0, Set.mem_Icc] at hv_slice
          have : 3 * (-(u + v)) ≤ r ^ 2 + 2 * r := by nlinarith
          omega
        · by_cases hcnd' : c' = -d'
          · rw [hcnd', frontierProj_antiDiag hd'0, Set.mem_Icc] at hv_slice
            have : 3 * (-(u + v)) ≤ r ^ 2 + 2 * r := by nlinarith
            omega
          · have habs_lt' : |c'| < d' := by
              rcases abs_cases c' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
            have hv_neg_mem : v ∈ frontierProjNeg d' c' := ⟨hv_slice, hv_neg⟩
            rcases Int.modEq_iff_dvd.mp hpar' with ⟨q, hq⟩
            have hc'_pos : 0 < c' := by omega
            set k : ℤ := (d' - c') / 2
            have hck' : |c'| = d' - 2 * k := by rw [abs_of_pos hc'_pos]; omega
            have hc'_eq : c' = d' - 2 * k := by rw [abs_of_pos hc'_pos] at hck'; omega
            have hk0 : 0 ≤ k := by omega
            have hkd : 2 * k < d' := by omega
            rw [frontierProjNeg_of_pos hd'0 hc'_pos (by omega) hpar' hck'] at hv_neg_mem
            have hvu_sum : u + v = 2 * v + c' := by dsimp only [c']; ring
            split_ifs at hv_neg_mem with hmod
            · rcases hv_neg_mem with ⟨z, hz, hzu⟩
              dsimp only at hzu
              rw [Set.mem_Icc] at hz
              have hlin := neg_sum_le_of_pos hd'r hk0 hc'_eq (Or.inl ⟨hz.1, hzu⟩)
              omega
            · rcases hv_neg_mem with ⟨z, hz, hzu⟩
              dsimp only at hzu
              rw [Set.mem_Icc] at hz
              have hlin := neg_sum_le_of_pos hd'r hk0 hc'_eq (Or.inr ⟨hz.1, hzu⟩)
              omega
    · have hu_neg : u < 0 := not_le.mp hu0
      rw [mem_parabolicBall_iff] at huv
      set d' : ℤ := (parabolicTaxicabDist (0, 0) (u, v) : ℤ)
      have hd'0 : 0 ≤ d' := Int.natCast_nonneg _
      have hd'r : d' ≤ r := huv
      set c' : ℤ := v - u
      have hu_slice : u ∈ frontierProj d' c' := by
        rw [mem_frontierProj_iff]
        have huv' : u + c' = v := by ring
        rw [huv']
      have hne' : frontierProj d' c' ≠ ∅ := Set.nonempty_iff_ne_empty.mp ⟨u, hu_slice⟩
      have hpar' : c' ≡ d' [ZMOD 2] := by
        by_contra hnp
        exact hne' (frontierProj_eq_empty_of_not_modEq_or_abs_gt hd'0 (Or.inl hnp))
      have habs' : |c'| ≤ d' := by
        by_contra hgt
        exact hne' (frontierProj_eq_empty_of_not_modEq_or_abs_gt hd'0 (Or.inr (not_le.mp hgt)))
      have hopp_le_neg_r : euclidOppX r ≤ -r := by
        dsimp only [euclidOppX]
        have hconsec : 0 ≤ (r - 2) * (r - 1) := by
          by_cases hr2 : 2 ≤ r
          · exact mul_nonneg (by omega) (by omega)
          · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
        have h1 : 6 * r ≤ (r + 1) * (r + 2) := by linarith
        omega
      have hns := neg_euclidOpp_sum_eq (r := r)
      have hdiv3 : 3 * ((r ^ 2 + 2 * r) / 3) ≤ r ^ 2 + 2 * r :=
        Int.mul_ediv_self_le (by norm_num : (3 : ℤ) ≠ 0)
      have huv_sum : u + v = 2 * u + c' := by dsimp only [c']; ring
      by_cases hcd' : c' = d'
      · rw [hcd', frontierProj_diag hd'0, Set.mem_Icc] at hu_slice
        have : 3 * (-(u + v)) ≤ r ^ 2 + 2 * r := by nlinarith
        exact ⟨by omega, by omega⟩
      · by_cases hcnd' : c' = -d'
        · rw [hcnd', frontierProj_antiDiag hd'0, Set.mem_Icc] at hu_slice
          have : 3 * (-(u + v)) ≤ r ^ 2 + 2 * r := by nlinarith
          exact ⟨by omega, by omega⟩
        · have habs_lt' : |c'| < d' := by
            rcases abs_cases c' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
          have hu_neg_mem : u ∈ frontierProjNeg d' c' := ⟨hu_slice, hu_neg⟩
          rcases Int.modEq_iff_dvd.mp hpar' with ⟨q, hq⟩
          by_cases hc'0 : c' ≤ 0
          · set k : ℤ := (d' + c') / 2
            have hck' : |c'| = d' - 2 * k := by rw [abs_of_nonpos hc'0]; omega
            have hc'_eq : c' = -(d' - 2 * k) := by rw [abs_of_nonpos hc'0] at hck'; omega
            have hk0 : 0 ≤ k := by omega
            have hkd : 2 * k ≤ d' := by omega
            have hquad := quad_le_euclidOppX_bound (m := k) hr
            have hquad' : k * (2 * r + 3 - 3 * k) ≤ -2 * euclidOppX r := by
              change k * (2 * r + 3 - 3 * k) ≤ -2 * (-(((r + 1) * (r + 2)) / 6)); omega
            rw [frontierProjNeg_of_nonpos hd'0 (by omega) hc'0 hpar' hck'] at hu_neg_mem
            split_ifs at hu_neg_mem with hmod
            · rcases hu_neg_mem with ⟨z, hz, hzu⟩
              dsimp only at hzu
              rw [Set.mem_Icc] at hz
              have hlin := neg_two_mul_u_le_of_nonpos hd'r hk0 hc'_eq (Or.inl ⟨hz.1, hzu⟩)
              have hlin2 := neg_sum_le_of_nonpos hd'r hk0 hc'_eq (Or.inl ⟨hz.1, hzu⟩)
              exact ⟨by omega, by omega⟩
            · rcases hu_neg_mem with ⟨z, hz, hzu⟩
              dsimp only at hzu
              rw [Set.mem_Icc] at hz
              have hlin := neg_two_mul_u_le_of_nonpos hd'r hk0 hc'_eq (Or.inr ⟨hz.1, hzu⟩)
              have hlin2 := neg_sum_le_of_nonpos hd'r hk0 hc'_eq (Or.inr ⟨hz.1, hzu⟩)
              exact ⟨by omega, by omega⟩
          · have hc'_pos : 0 < c' := not_le.mp hc'0
            set k : ℤ := (d' - c') / 2
            have hck' : |c'| = d' - 2 * k := by rw [abs_of_pos hc'_pos]; omega
            have hc'_eq : c' = d' - 2 * k := by rw [abs_of_pos hc'_pos] at hck'; omega
            have hk0 : 0 ≤ k := by omega
            have hkd : 2 * k < d' := by omega
            have hquad := quad_le_euclidOppX_bound (m := k + 1) hr
            have hquad' : (k + 1) * (2 * r + 3 - 3 * (k + 1)) ≤ -2 * euclidOppX r := by
              change (k + 1) * (2 * r + 3 - 3 * (k + 1)) ≤ -2 * (-(((r + 1) * (r + 2)) / 6)); omega
            rw [frontierProjNeg_of_pos hd'0 hc'_pos (by omega) hpar' hck'] at hu_neg_mem
            split_ifs at hu_neg_mem with hmod
            · rcases hu_neg_mem with ⟨z, hz, hzu⟩
              dsimp only at hzu
              rw [Set.mem_Icc] at hz
              have hlin := neg_two_mul_u_le_of_pos hd'r hk0 hc'_eq (Or.inl ⟨hz.1, hzu⟩)
              have hlin2 := neg_sum_le_of_pos hd'r hk0 hc'_eq (Or.inl ⟨hz.1, hzu⟩)
              exact ⟨by omega, by omega⟩
            · rcases hu_neg_mem with ⟨z, hz, hzu⟩
              dsimp only at hzu
              rw [Set.mem_Icc] at hz
              have hlin := neg_two_mul_u_le_of_pos hd'r hk0 hc'_eq (Or.inr ⟨hz.1, hzu⟩)
              have hlin2 := neg_sum_le_of_pos hd'r hk0 hc'_eq (Or.inr ⟨hz.1, hzu⟩)
              exact ⟨by omega, by omega⟩
  have h1 := hx_and_sum_lower_of_mem x y hmem
  have h2 := hx_and_sum_lower_of_mem y x (swap_mem_parabolicBall_origin_iff.mpr hmem)
  exact ⟨h1.1, hx_upper_and_sum.1, h2.1, hy_upper, h1.2, hx_upper_and_sum.2⟩

private lemma euclidDiam_pair_sq_le_ordered {r xQ yQ xP yP x₁ y₁ x₂ y₂ : ℤ} (hr_ge : 3 ≤ r)
    (hxQyQ : xQ - yQ = r) (hxQyQ_sum : xQ + yQ = r ^ 2) (hr_le_yQ : r ≤ yQ)
    (hxP_le_yP : xP ≤ yP) (hyP_le : yP ≤ -1)
    (h3x : 4 * xQ ≤ 3 * (xQ - xP)) (hy_ord : y₁ ≤ y₂)
    (hb₁ : xP ≤ x₁ ∧ x₁ ≤ xQ ∧ xP ≤ y₁ ∧ y₁ ≤ xQ ∧ xP + yP ≤ x₁ + y₁ ∧ x₁ + y₁ ≤ r ^ 2)
    (hb₂ : xP ≤ x₂ ∧ x₂ ≤ xQ ∧ xP ≤ y₂ ∧ y₂ ≤ xQ ∧ xP + yP ≤ x₂ + y₂ ∧ x₂ + y₂ ≤ r ^ 2)
    (hba₁ : -r ≤ y₁ - x₁ ∧ y₁ - x₁ ≤ r) (hba₂ : -r ≤ y₂ - x₂ ∧ y₂ - x₂ ≤ r) :
    (x₂ - x₁) ^ 2 + (y₂ - y₁) ^ 2 ≤ (xQ - xP) ^ 2 + (yQ - yP) ^ 2 := by
  obtain ⟨hx₁P, hx₁Q, hy₁P, hy₁Q, hsum₁_lo, hsum₁_hi⟩ := hb₁
  obtain ⟨hx₂P, hx₂Q, hy₂P, hy₂Q, hsum₂_lo, hsum₂_hi⟩ := hb₂
  have hxQP : 0 ≤ xQ - xP := by omega
  have hyQP : 0 ≤ yQ - yP := by omega
  by_cases hq12 : yQ < y₂ ∧ 0 ≤ x₁ ∧ 0 ≤ y₁
  · obtain ⟨hy₂_gt, hx₁0, hy₁0⟩ := hq12
    have hxQ_nn : 0 ≤ xQ := by omega
    have hx₂_pos : 0 < x₂ := by omega
    have hx₂_lt_xQ : x₂ < xQ := by omega
    have hdx_q_lo : -xQ ≤ x₂ - x₁ := by linarith
    have hdx_q_hi : x₂ - x₁ ≤ xQ := by linarith
    have hdx_q : (x₂ - x₁) ^ 2 ≤ xQ ^ 2 :=
      sq_le_sq_of_abs_le hdx_q_lo hdx_q_hi
    have hdy_q_lo : -xQ ≤ y₂ - y₁ := by linarith
    have hdy_q_hi : y₂ - y₁ ≤ xQ := by linarith
    have hdy_q : (y₂ - y₁) ^ 2 ≤ xQ ^ 2 :=
      sq_le_sq_of_abs_le hdy_q_lo hdy_q_hi
    have htwo_xQ : 2 * xQ ^ 2 ≤ (xQ - xP) ^ 2 + (yQ - yP) ^ 2 := by
      have hr_sq : 6 * r - 6 ≤ r ^ 2 + r := by nlinarith
      have h3y : 2 * xQ ≤ 3 * (yQ - yP) := by omega
      have hsqx : (4 * xQ) ^ 2 ≤ (3 * (xQ - xP)) ^ 2 :=
        sq_le_sq_of_abs_le (by omega) (by omega)
      have hsqy : (2 * xQ) ^ 2 ≤ (3 * (yQ - yP)) ^ 2 :=
        sq_le_sq_of_abs_le (by omega) (by omega)
      have hxQ_sq_nn : 0 ≤ xQ ^ 2 := sq_nonneg xQ
      ring_nf at hsqx hsqy ⊢
      linarith
    linarith
  · set δ₁ : ℤ := max 0 (yP - y₁)
    set δ₂ : ℤ := max 0 (y₂ - yQ)
    set δ : ℤ := δ₁ + δ₂
    have hδ₁_nn : 0 ≤ δ₁ := le_max_left 0 _
    have hδ₁_le : δ₁ ≤ yP - xP := max_le (by omega) (by omega)
    have hδ₂_nn : 0 ≤ δ₂ := le_max_left 0 _
    have hδ₂_le : δ₂ ≤ xQ - yQ := max_le (by omega) (by omega)
    have hx₁_ge : xP + δ₁ ≤ x₁ := by
      by_cases hy₁_yP : yP ≤ y₁
      · have : δ₁ = 0 := max_eq_left (by omega)
        omega
      · have : δ₁ = yP - y₁ := max_eq_right (by omega)
        omega
    have hy₁_ge : yP - δ₁ ≤ y₁ := by
      by_cases hy₁_yP : yP ≤ y₁
      · have : δ₁ = 0 := max_eq_left (by omega)
        omega
      · have : δ₁ = yP - y₁ := max_eq_right (by omega)
        omega
    have hx₂_le : x₂ ≤ xQ - δ₂ := by
      by_cases hy₂_yQ : y₂ ≤ yQ
      · have : δ₂ = 0 := max_eq_left (by omega)
        omega
      · have : δ₂ = y₂ - yQ := max_eq_right (by omega)
        omega
    have hy₂_le : y₂ ≤ yQ + δ₂ := by
      by_cases hy₂_yQ : y₂ ≤ yQ
      · have : δ₂ = 0 := max_eq_left (by omega)
        omega
      · have : δ₂ = y₂ - yQ := max_eq_right (by omega)
        omega
    have hδ_nn : 0 ≤ δ := by omega
    have hδ_le : δ ≤ (xQ - xP) - (yQ - yP) := by omega
    have hconv :
        (xQ - xP - δ) ^ 2 + (yQ - yP + δ) ^ 2 ≤ (xQ - xP) ^ 2 + (yQ - yP) ^ 2 := by
      have hfac :
          ((xQ - xP) ^ 2 + (yQ - yP) ^ 2) -
            ((xQ - xP - δ) ^ 2 + (yQ - yP + δ) ^ 2) =
              2 * δ * ((xQ - xP) - (yQ - yP) - δ) := by ring
      have hprod : 0 ≤ 2 * δ * ((xQ - xP) - (yQ - yP) - δ) := by
        have : 0 ≤ δ * ((xQ - xP) - (yQ - yP) - δ) := mul_nonneg hδ_nn (by omega)
        linarith
      linarith
    have hdx'_hi : x₂ - x₁ ≤ xQ - xP - δ := by linarith
    have hdx'_lo : -(xQ - xP - δ) ≤ x₂ - x₁ := by
      by_cases hy₂_yQ : y₂ ≤ yQ
      · have hδ₂_zero : δ₂ = 0 := max_eq_left (by omega)
        by_cases hy₁_yP : yP ≤ y₁
        · have hδ₁_zero : δ₁ = 0 := max_eq_left (by omega)
          linarith
        · have hδ₁_eq : δ₁ = yP - y₁ := max_eq_right (by omega)
          have hx₁_le_r : x₁ ≤ r - δ₁ := by omega
          linarith
      · have hδ₂_eq : δ₂ = y₂ - yQ := max_eq_right (by omega)
        have hx₂_pos : 0 < x₂ := by omega
        by_cases hx₁0 : x₁ < 0
        · linarith
        · have hy₁_neg : y₁ < 0 := by omega
          by_cases hy₁_yP : yP ≤ y₁
          · have hδ₁_zero : δ₁ = 0 := max_eq_left (by omega)
            have hx₁_lt_r : x₁ < r := by omega
            linarith
          · have hδ₁_eq : δ₁ = yP - y₁ := max_eq_right (by omega)
            have hx₁_le_r : x₁ ≤ r - δ₁ := by omega
            linarith
    have hdx' : (x₂ - x₁) ^ 2 ≤ (xQ - xP - δ) ^ 2 :=
      sq_le_sq_of_abs_le hdx'_lo hdx'_hi
    have hdy'_lo : -(yQ - yP + δ) ≤ y₂ - y₁ := by linarith
    have hdy'_hi : y₂ - y₁ ≤ yQ - yP + δ := by linarith
    have hdy' : (y₂ - y₁) ^ 2 ≤ (yQ - yP + δ) ^ 2 :=
      sq_le_sq_of_abs_le hdy'_lo hdy'_hi
    linarith

private lemma euclidDiam_pair_sq_le {r x₁ y₁ x₂ y₂ : ℤ} (hr_ge : 3 ≤ r)
    (hb₁ : euclidOppX r ≤ x₁ ∧ x₁ ≤ Ring.choose (r + 1) 2 ∧
      euclidOppX r ≤ y₁ ∧ y₁ ≤ Ring.choose (r + 1) 2 ∧
      euclidOppX r + euclidOppY r ≤ x₁ + y₁ ∧ x₁ + y₁ ≤ r ^ 2)
    (hb₂ : euclidOppX r ≤ x₂ ∧ x₂ ≤ Ring.choose (r + 1) 2 ∧
      euclidOppX r ≤ y₂ ∧ y₂ ≤ Ring.choose (r + 1) 2 ∧
      euclidOppX r + euclidOppY r ≤ x₂ + y₂ ∧ x₂ + y₂ ≤ r ^ 2)
    (hdiff₁ : |y₁ - x₁| ≤ r) (hdiff₂ : |y₂ - x₂| ≤ r) :
    (x₂ - x₁) ^ 2 + (y₂ - y₁) ^ 2 ≤
      (Ring.choose (r + 1) 2 - euclidOppX r) ^ 2 + (Ring.choose r 2 - euclidOppY r) ^ 2 := by
  have hch1 := two_mul_choose_two (r + 1)
  have hch2 := two_mul_choose_two r
  have hxQyQ : Ring.choose (r + 1) 2 - Ring.choose r 2 = r := by nlinarith
  have hxQyQ_sum : Ring.choose (r + 1) 2 + Ring.choose r 2 = r ^ 2 := by nlinarith
  have hr_le_yQ : r ≤ Ring.choose r 2 := by nlinarith
  have hdiv3 : 3 * (r / 3) ≤ r ∧ r ≤ 3 * (r / 3) + 2 := by
    have hrem3 := Int.mul_ediv_add_emod r 3
    have hnn3 := Int.emod_nonneg r (by norm_num : (3 : ℤ) ≠ 0)
    have hlt3 := Int.emod_lt_of_pos r (by norm_num : (0 : ℤ) < 3)
    omega
  have hdiv6 : 6 * (((r + 1) * (r + 2)) / 6) ≤ (r + 1) * (r + 2) ∧
      (r + 1) * (r + 2) ≤ 6 * (((r + 1) * (r + 2)) / 6) + 5 := by
    have hrem6 := Int.mul_ediv_add_emod ((r + 1) * (r + 2)) 6
    have hnn6 := Int.emod_nonneg ((r + 1) * (r + 2)) (by norm_num : (6 : ℤ) ≠ 0)
    have hlt6 := Int.emod_lt_of_pos ((r + 1) * (r + 2)) (by norm_num : (0 : ℤ) < 6)
    omega
  have hxP_le_yP : euclidOppX r ≤ euclidOppY r := by
    dsimp only [euclidOppY, euclidOppIntercept]; omega
  have hyP_nonpos : euclidOppY r ≤ -1 := by
    dsimp only [euclidOppX, euclidOppY, euclidOppIntercept]; nlinarith
  have h3x : 4 * Ring.choose (r + 1) 2 ≤ 3 * (Ring.choose (r + 1) 2 - euclidOppX r) := by
    dsimp only [euclidOppX]; nlinarith
  have hba₁ : -r ≤ y₁ - x₁ ∧ y₁ - x₁ ≤ r := by
    rcases abs_cases (y₁ - x₁) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  have hba₂ : -r ≤ y₂ - x₂ ∧ y₂ - x₂ ≤ r := by
    rcases abs_cases (y₂ - x₂) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  by_cases hy_ord : y₁ ≤ y₂
  · exact euclidDiam_pair_sq_le_ordered hr_ge hxQyQ hxQyQ_sum hr_le_yQ hxP_le_yP hyP_nonpos
      h3x hy_ord hb₁ hb₂ hba₁ hba₂
  · have hswap := euclidDiam_pair_sq_le_ordered hr_ge hxQyQ hxQyQ_sum hr_le_yQ hxP_le_yP hyP_nonpos
      h3x (by omega : y₂ ≤ y₁) hb₂ hb₁ hba₂ hba₁
    linarith [show (x₂ - x₁) ^ 2 + (y₂ - y₁) ^ 2 = (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 by ring]

/-- Section 2.2.3, global Euclidean diameter: for every integer $r \ge 0$, the Euclidean diameter
$\mathrm{diam}_E(\mathscr{B}_{\mathrm{pc}}(O, r))$ in `EuclideanSpace ℝ (Fin 2)` equals
$d_E(P(r), Q(r))$. -/
theorem euclidDiam_parabolicBall_origin {r : ℤ} (hr : 0 ≤ r) :
    Metric.diam (toEuclideanPlane '' parabolicBall (0, 0) r) =
      dist (toEuclideanPlane (euclidOppPoint r)) (toEuclideanPlane (euclidFarPoint r)) := by
  have hp_mem : euclidOppPoint r ∈ parabolicBall (0, 0) r := by
    have h := euclidOppPoint_mem_parabolicSphere_origin hr
    rw [mem_parabolicSphere_iff] at h
    rw [mem_parabolicBall_iff]
    omega
  have hq_mem : euclidFarPoint r ∈ parabolicBall (0, 0) r := by
    have h := euclidFarPoint_mem_parabolicSphere_origin hr
    rw [mem_parabolicSphere_iff] at h
    rw [mem_parabolicBall_iff]
    omega
  have hbdd : Bornology.IsBounded (toEuclideanPlane '' parabolicBall (0, 0) r) :=
    ((finite_parabolicBall (0, 0) r).image toEuclideanPlane).isBounded
  apply le_antisymm
  · refine Metric.diam_le_of_forall_dist_le dist_nonneg ?_
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    have hsq_goal :
        dist (toEuclideanPlane u) (toEuclideanPlane v) ^ 2 ≤
          dist (toEuclideanPlane (euclidOppPoint r)) (toEuclideanPlane (euclidFarPoint r)) ^ 2 := by
      by_cases hr3 : r < 3
      · interval_cases r
        · rw [parabolicBall_zero, Set.mem_singleton_iff] at hu hv
          subst hu; subst hv
          simp
        · have hu' : u ∈ parabolicBallFinset (0, 0) 1 := by
            have h1 : (1 : ℤ) = ((1 : ℕ) : ℤ) := rfl
            rwa [h1, ← coe_parabolicBallFinset, Finset.mem_coe] at hu
          have hv' : v ∈ parabolicBallFinset (0, 0) 1 := by
            have h1 : (1 : ℤ) = ((1 : ℕ) : ℤ) := rfl
            rwa [h1, ← coe_parabolicBallFinset, Finset.mem_coe] at hv
          rw [dist_sq_toEuclideanPlane, dist_sq_toEuclideanPlane]
          have hp1 : euclidOppPoint 1 = (-1, 0) := by
            dsimp only [euclidOppPoint, euclidOppX, euclidOppY, euclidOppIntercept]; decide
          have hq1 : euclidFarPoint 1 = (1, 0) := by
            dsimp only [euclidFarPoint]
            have h1 : Ring.choose (2 : ℤ) 2 = 1 := by
              have := two_mul_choose_two 2
              omega
            have h2 : Ring.choose (1 : ℤ) 2 = 0 := by
              have := two_mul_choose_two 1
              omega
            ext <;> simp [h1, h2]
          rw [hp1, hq1]
          have hcheck :
              ∀ a ∈ parabolicBallFinset (0, 0) 1, ∀ b ∈ parabolicBallFinset (0, 0) 1,
                (a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2 ≤ 4 := by
            decide
          have hle_z : (u.1 - v.1) ^ 2 + (u.2 - v.2) ^ 2 ≤ 4 := hcheck u hu' v hv'
          have hle_r : ((u.1 : ℝ) - (v.1 : ℝ)) ^ 2 + ((u.2 : ℝ) - (v.2 : ℝ)) ^ 2 ≤ 4 := by
            exact_mod_cast hle_z
          norm_num
          linarith
        · have hu' : u ∈ parabolicBallFinset (0, 0) 2 := by
            have h2 : (2 : ℤ) = ((2 : ℕ) : ℤ) := rfl
            rwa [h2, ← coe_parabolicBallFinset, Finset.mem_coe] at hu
          have hv' : v ∈ parabolicBallFinset (0, 0) 2 := by
            have h2 : (2 : ℤ) = ((2 : ℕ) : ℤ) := rfl
            rwa [h2, ← coe_parabolicBallFinset, Finset.mem_coe] at hv
          rw [dist_sq_toEuclideanPlane, dist_sq_toEuclideanPlane]
          have hp2 : euclidOppPoint 2 = (-2, 0) := by
            dsimp only [euclidOppPoint, euclidOppX, euclidOppY, euclidOppIntercept]; decide
          have hq2 : euclidFarPoint 2 = (3, 1) := by
            dsimp only [euclidFarPoint]
            have h1 : Ring.choose (3 : ℤ) 2 = 3 := by
              have := two_mul_choose_two 3
              omega
            have h2 : Ring.choose (2 : ℤ) 2 = 1 := by
              have := two_mul_choose_two 2
              omega
            ext <;> simp [h1, h2]
          rw [hp2, hq2]
          have hcheck :
              ∀ a ∈ parabolicBallFinset (0, 0) 2, ∀ b ∈ parabolicBallFinset (0, 0) 2,
                (a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2 ≤ 26 := by
            decide
          have hle_z : (u.1 - v.1) ^ 2 + (u.2 - v.2) ^ 2 ≤ 26 := hcheck u hu' v hv'
          have hle_r : ((u.1 : ℝ) - (v.1 : ℝ)) ^ 2 + ((u.2 : ℝ) - (v.2 : ℝ)) ^ 2 ≤ 26 := by
            exact_mod_cast hle_z
          norm_num
          linarith
      · have hr_ge : 3 ≤ r := by omega
        have hb₁ := coord_bounds_of_mem_parabolicBall_origin hr hu
        have hb₂ := coord_bounds_of_mem_parabolicBall_origin hr hv
        have hd₁ : |u.2 - u.1| ≤ r := by
          have := abs_sub_coords_le_parabolicTaxicabDist u
          rw [mem_parabolicBall_iff] at hu
          omega
        have hd₂ : |v.2 - v.1| ≤ r := by
          have := abs_sub_coords_le_parabolicTaxicabDist v
          rw [mem_parabolicBall_iff] at hv
          omega
        have hmain_z := euclidDiam_pair_sq_le hr_ge hb₁ hb₂ hd₁ hd₂
        rw [dist_sq_toEuclideanPlane, dist_sq_toEuclideanPlane]
        dsimp only [euclidFarPoint, euclidOppPoint]
        have hmain_r := Int.cast_le (R := ℝ).mpr hmain_z
        simp only [Int.cast_add, Int.cast_sub, Int.cast_pow] at hmain_r
        linarith [show ((u.1 : ℝ) - (v.1 : ℝ)) ^ 2 + ((u.2 : ℝ) - (v.2 : ℝ)) ^ 2 =
            ((v.1 : ℝ) - (u.1 : ℝ)) ^ 2 + ((v.2 : ℝ) - (u.2 : ℝ)) ^ 2 by ring,
          show ((euclidOppX r : ℝ) - (Ring.choose (r + 1) 2 : ℝ)) ^ 2 +
              ((euclidOppY r : ℝ) - (Ring.choose r 2 : ℝ)) ^ 2 =
            ((Ring.choose (r + 1) 2 : ℝ) - (euclidOppX r : ℝ)) ^ 2 +
              ((Ring.choose r 2 : ℝ) - (euclidOppY r : ℝ)) ^ 2 by ring]
    nlinarith [dist_nonneg (x := toEuclideanPlane u) (y := toEuclideanPlane v),
      dist_nonneg (x := toEuclideanPlane (euclidOppPoint r))
        (y := toEuclideanPlane (euclidFarPoint r))]
  · exact Metric.dist_le_diam_of_mem hbdd ⟨euclidOppPoint r, hp_mem, rfl⟩
      ⟨euclidFarPoint r, hq_mem, rfl⟩

/-- Section 2.2.3 initial values of $\mathrm{diam}_E(\mathscr{B}_{\mathrm{pc}}(O, r))^2$ for
$r = 0, 1, \dots, 9$: $0, 4, 26, 106, 306, 680, 1384, 2500, 4122, 6570$. In the paper's prose
list at the end of Section 2.2.3, $r = 6$ is written as $1360$ (vs. $1384$) and $r = 9$ is
written as $6516$ (vs. $6570$). -/
theorem euclidDiamSq_parabolicBall_origin_initial_values :
    Metric.diam (toEuclideanPlane '' parabolicBall (0, 0) 0) ^ 2 = 0 ∧
    Metric.diam (toEuclideanPlane '' parabolicBall (0, 0) 1) ^ 2 = 4 ∧
    Metric.diam (toEuclideanPlane '' parabolicBall (0, 0) 2) ^ 2 = 26 ∧
    Metric.diam (toEuclideanPlane '' parabolicBall (0, 0) 3) ^ 2 = 106 ∧
    Metric.diam (toEuclideanPlane '' parabolicBall (0, 0) 4) ^ 2 = 306 ∧
    Metric.diam (toEuclideanPlane '' parabolicBall (0, 0) 5) ^ 2 = 680 ∧
    Metric.diam (toEuclideanPlane '' parabolicBall (0, 0) 6) ^ 2 = 1384 ∧
    Metric.diam (toEuclideanPlane '' parabolicBall (0, 0) 7) ^ 2 = 2500 ∧
    Metric.diam (toEuclideanPlane '' parabolicBall (0, 0) 8) ^ 2 = 4122 ∧
    Metric.diam (toEuclideanPlane '' parabolicBall (0, 0) 9) ^ 2 = 6570 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [euclidDiam_parabolicBall_origin (by norm_num),
      dist_euclidOppPoint_euclidFarPoint (by norm_num),
      Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]; norm_num)

/-- At $r = 6$, $\mathrm{diam}_E(\mathscr{B}_{\mathrm{pc}}(O, 6))^2 = 1384 \neq 1360$. -/
theorem euclidDiamSq_parabolicBall_origin_six_ne_1360 :
    Metric.diam (toEuclideanPlane '' parabolicBall (0, 0) 6) ^ 2 ≠ 1360 := by
  rw [euclidDiamSq_parabolicBall_origin_initial_values.2.2.2.2.2.2.1]
  norm_num

/-- At $r = 9$, $\mathrm{diam}_E(\mathscr{B}_{\mathrm{pc}}(O, 9))^2 = 6570 \neq 6516$. -/
theorem euclidDiamSq_parabolicBall_origin_nine_ne_6516 :
    Metric.diam (toEuclideanPlane '' parabolicBall (0, 0) 9) ^ 2 ≠ 6516 := by
  rw [euclidDiamSq_parabolicBall_origin_initial_values.2.2.2.2.2.2.2.2.2]
  norm_num

end EuclideanWidthAndDiameter

end Papers.arxiv_2408_01864
