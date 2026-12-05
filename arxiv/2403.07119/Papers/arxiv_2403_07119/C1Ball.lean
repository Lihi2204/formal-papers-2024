module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuming Chen, Vitali Vougalter, "Solvability
   of a class of systems of quadratic integral equations", arXiv:2403.07119,
   https://arxiv.org/abs/2403.07119v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2403_07119/README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.Convex

/-!
# $C^1$ Ball Calculus on Closed Euclidean Balls

This module develops the uniform supremum norm, coordinate partial derivatives, scalar $C^1$ norm,
vector $C^1(I, \mathbb{R}^N)$ norm, closed $C^1$ ball $D_M$, gradient operator-norm bounds, segment
integral identities, and pointwise Lipschitz and sublinear estimates on closed Euclidean balls in
`EuclideanSpace ℝ (Fin N)`, formalizing the finite-dimensional $C^1$ calculus of Yuming Chen and
Vitali Vougalter, *"Solvability of a class of systems of quadratic integral equations"*
(`arXiv:2403.07119v1`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2403_07119.uniqueDiffOn_closedBall_zero`: every positive-radius closed Euclidean
  ball centered at the origin satisfies `UniqueDiffOn ℝ`.
- `Papers.arxiv_2403_07119.c0NormOn`, `Papers.arxiv_2403_07119.abs_le_c0NormOn`,
  `Papers.arxiv_2403_07119.exists_mem_abs_eq_c0NormOn`,
  `Papers.arxiv_2403_07119.c0NormOn_le_iff`, `Papers.arxiv_2403_07119.c0NormOn_add_le`,
  `Papers.arxiv_2403_07119.c0NormOn_sub_le`, `Papers.arxiv_2403_07119.c0NormOn_smul`,
  `Papers.arxiv_2403_07119.c0NormOn_pos_of_ne_zero`: the uniform supremum norm
  $\|\phi\|_{C(I)} = \max_{z \in I} |\phi(z)|$ on a subset of $\mathbb{R}^N$.
- `Papers.arxiv_2403_07119.euclidPartialDerivOn`,
  `Papers.arxiv_2403_07119.continuousOn_euclidPartialDerivOn`,
  `Papers.arxiv_2403_07119.c1ScalarNormOn`, `Papers.arxiv_2403_07119.c1ScalarNormOn_add_le`,
  `Papers.arxiv_2403_07119.c1ScalarNormOn_sub_le`,
  `Papers.arxiv_2403_07119.c1ScalarNormOn_smul`: coordinate partial derivatives
  $\partial \phi / \partial z_n$ within a domain and the scalar $C^1(I)$ norm
  $\|\phi\|_{C^1(I)} = \|\phi\|_{C(I)} + \sum_{n=1}^N \|\partial \phi / \partial z_n\|_{C(I)}$.
- `Papers.arxiv_2403_07119.c1VecNormOn`, `Papers.arxiv_2403_07119.c1VecClosedBall`,
  `Papers.arxiv_2403_07119.c1VecNormOn_pos_of_exists_ne_zero`,
  `Papers.arxiv_2403_07119.pos_of_mem_c1VecClosedBall_of_exists_ne_zero`: the vector
  $C^1(I, \mathbb{R}^N)$ norm $\|g\|_{C^1(I, \mathbb{R}^N)} = \sum_{m=1}^N \|g_m\|_{C^1(I)}$ and
  the closed ball $D_M$.
- `Papers.arxiv_2403_07119.norm_fderivWithin_le_sum_partial`,
  `Papers.arxiv_2403_07119.norm_fderivWithin_le_c1ScalarNormOn`: $\ell^2 \le \ell^1$ gradient
  operator-norm bounds via the standard orthonormal basis on $\mathbb{R}^N$.
- `Papers.arxiv_2403_07119.sub_eq_intervalIntegral_fderivWithin`,
  `Papers.arxiv_2403_07119.apply_eq_intervalIntegral_fderivWithin`: segment integral formulas
  along line segments in a closed Euclidean ball.
- `Papers.arxiv_2403_07119.abs_sub_le_c1ScalarNormOn_mul_norm`,
  `Papers.arxiv_2403_07119.abs_comp_sub_le_c1VecNormOn_mul_norm`,
  `Papers.arxiv_2403_07119.abs_comp_sub_le_of_mem_c1VecClosedBall`,
  `Papers.arxiv_2403_07119.abs_comp_le_c1VecNormOn_mul_norm`,
  `Papers.arxiv_2403_07119.abs_comp_le_of_mem_c1VecClosedBall`,
  `Papers.arxiv_2403_07119.abs_sub_apply_le_c1ScalarNormOn_sub_mul_norm`,
  `Papers.arxiv_2403_07119.abs_sub_apply_le_c1VecNormOn_sub_mul_norm`: pointwise Lipschitz and
  origin-anchored sublinear estimates on `Metric.closedBall 0 R`.

## Source correspondence

Corresponds to Sections 1–3 of `main.tex` (`arXiv:2403.07119v1`):
- `\label{i}` (lines 274–277): closed Euclidean balls `Metric.closedBall 0 R` in
  `EuclideanSpace ℝ (Fin N)` and `Papers.arxiv_2403_07119.uniqueDiffOn_closedBall_zero`.
- `\label{M}` (lines 284–288) and Assumption 1.2 (lines 304–308):
  `Papers.arxiv_2403_07119.c1VecClosedBall`,
  `Papers.arxiv_2403_07119.mem_c1VecClosedBall_iff`,
  `Papers.arxiv_2403_07119.c1VecNormOn_pos_of_exists_ne_zero`,
  `Papers.arxiv_2403_07119.pos_of_mem_c1VecClosedBall_of_exists_ne_zero`.
- `\label{gn1}` (lines 291–293): `Papers.arxiv_2403_07119.c1VecNormOn`.
- `\label{gn2}` and uniform norm (lines 295–299): `Papers.arxiv_2403_07119.c0NormOn`,
  `Papers.arxiv_2403_07119.euclidPartialDerivOn`,
  `Papers.arxiv_2403_07119.c1ScalarNormOn`.
- `\label{gi}` and `\label{G}` (lines 433–455):
  `Papers.arxiv_2403_07119.apply_eq_intervalIntegral_fderivWithin`,
  `Papers.arxiv_2403_07119.norm_fderivWithin_le_sum_partial`,
  `Papers.arxiv_2403_07119.abs_comp_le_c1VecNormOn_mul_norm`,
  `Papers.arxiv_2403_07119.abs_comp_le_of_mem_c1VecClosedBall`.
- `\label{gu0v12iz}` and `\label{gu0v12m}` (lines 583–592):
  `Papers.arxiv_2403_07119.sub_eq_intervalIntegral_fderivWithin`,
  `Papers.arxiv_2403_07119.abs_sub_le_c1ScalarNormOn_mul_norm`,
  `Papers.arxiv_2403_07119.abs_comp_sub_le_c1VecNormOn_mul_norm`,
  `Papers.arxiv_2403_07119.abs_comp_sub_le_of_mem_c1VecClosedBall`.
- `\label{g12u0up2}` and `\label{g12u0up2m}` (lines 743–754):
  `Papers.arxiv_2403_07119.abs_sub_apply_le_c1ScalarNormOn_sub_mul_norm`,
  `Papers.arxiv_2403_07119.abs_sub_apply_le_c1VecNormOn_sub_mul_norm`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators Pointwise

namespace Papers.arxiv_2403_07119

/-! ### 1. Closed Euclidean balls and `UniqueDiffOn` -/

section UniqueDiff

variable {N : ℕ} {R : ℝ}

/-- Every closed ball of positive radius centered at the origin in $\mathbb{R}^N$ has unique
differentiability within the ball at each of its points. -/
theorem uniqueDiffOn_closedBall_zero (hR : 0 < R) :
    UniqueDiffOn ℝ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) R) :=
  uniqueDiffOn_convex (convex_closedBall (0 : EuclideanSpace ℝ (Fin N)) R)
    ⟨0, Metric.ball_subset_interior_closedBall (Metric.mem_ball_self hR)⟩

end UniqueDiff

/-! ### 2. Uniform supremum norm `c0NormOn` -/

section C0Norm

variable {N : ℕ} {s : Set (EuclideanSpace ℝ (Fin N))}
  {φ ψ : EuclideanSpace ℝ (Fin N) → ℝ}

/-- The uniform supremum norm $\|\phi\|_{C(s)} := \sup_{z \in s} |\phi(z)|$ of a real-valued
function $\phi$ on a subset $s \subseteq \mathbb{R}^N$. When $s$ is nonempty and compact and
$\phi$ is continuous on $s$, this supremum is attained as $\max_{z \in s} |\phi(z)|$. -/
@[expose] def c0NormOn (s : Set (EuclideanSpace ℝ (Fin N)))
    (φ : EuclideanSpace ℝ (Fin N) → ℝ) : ℝ :=
  sSup ((fun z ↦ |φ z|) '' s)

/-- Unfolding identity for `c0NormOn`. -/
theorem c0NormOn_def (s : Set (EuclideanSpace ℝ (Fin N))) (φ : EuclideanSpace ℝ (Fin N) → ℝ) :
    c0NormOn s φ = sSup ((fun z ↦ |φ z|) '' s) :=
  rfl

/-- The uniform supremum norm `c0NormOn s φ` is unconditionally nonnegative. -/
theorem c0NormOn_nonneg (s : Set (EuclideanSpace ℝ (Fin N))) (φ : EuclideanSpace ℝ (Fin N) → ℝ) :
    0 ≤ c0NormOn s φ := by
  apply Real.sSup_nonneg
  rintro _ ⟨z, _, rfl⟩
  exact abs_nonneg (φ z)

@[simp, grind =]
theorem c0NormOn_zero (s : Set (EuclideanSpace ℝ (Fin N))) :
    c0NormOn s 0 = 0 := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp [c0NormOn]
  · simp [c0NormOn, hne]

/-- On a compact set $s$, the image $\{|\phi(z)| : z \in s\}$ of a continuous function $\phi$ is
bounded above. -/
theorem bddAbove_image_abs_of_isCompact (hs : IsCompact s) (hφ : ContinuousOn φ s) :
    BddAbove ((fun z ↦ |φ z|) '' s) :=
  (hs.image_of_continuousOn hφ.abs).bddAbove

/-- Pointwise bound $|\phi(z)| \le \|\phi\|_{C(s)}$ at every point $z$ of a compact set $s$. -/
theorem abs_le_c0NormOn (hs : IsCompact s) (hφ : ContinuousOn φ s)
    {z : EuclideanSpace ℝ (Fin N)} (hz : z ∈ s) :
    |φ z| ≤ c0NormOn s φ :=
  le_csSup (bddAbove_image_abs_of_isCompact hs hφ) (Set.mem_image_of_mem _ hz)

/-- On a nonempty compact set $s$, a continuous function $\phi$ attains its uniform norm
$\|\phi\|_{C(s)} = \max_{z \in s} |\phi(z)|$ at some point of $s$. -/
theorem exists_mem_abs_eq_c0NormOn (hs : IsCompact s) (hne : s.Nonempty) (hφ : ContinuousOn φ s) :
    ∃ z ∈ s, |φ z| = c0NormOn s φ := by
  have hcomp : IsCompact ((fun z ↦ |φ z|) '' s) := hs.image_of_continuousOn hφ.abs
  have himg : ((fun z ↦ |φ z|) '' s).Nonempty := hne.image _
  rcases Set.mem_image _ _ _ |>.mp (hcomp.sSup_mem himg) with ⟨z, hz, hval⟩
  exact ⟨z, hz, hval⟩

/-- On a nonempty compact set $s$, $\|\phi\|_{C(s)} \le C$ holds if and only if $|\phi(z)| \le C$
for all $z \in s$. -/
theorem c0NormOn_le_iff (hs : IsCompact s) (hne : s.Nonempty) (hφ : ContinuousOn φ s) {C : ℝ} :
    c0NormOn s φ ≤ C ↔ ∀ z ∈ s, |φ z| ≤ C := by
  rw [c0NormOn, csSup_le_iff (bddAbove_image_abs_of_isCompact hs hφ) (hne.image _)]
  simp

/-- If $0 \le C$ and $|\phi(z)| \le C$ for every $z \in s$, then $\|\phi\|_{C(s)} \le C$ (even when
$s$ is empty). -/
theorem c0NormOn_le_of_forall_le {C : ℝ} (hC : 0 ≤ C) (h : ∀ z ∈ s, |φ z| ≤ C) :
    c0NormOn s φ ≤ C := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simpa [c0NormOn] using hC
  · refine csSup_le (hne.image _) ?_
    rintro _ ⟨z, hz, rfl⟩
    exact h z hz

private theorem c0NormOn_congr_abs (h : ∀ z ∈ s, |φ z| = |ψ z|) :
    c0NormOn s φ = c0NormOn s ψ := by
  have himg : ((fun z ↦ |φ z|) '' s) = ((fun z ↦ |ψ z|) '' s) := by
    ext y
    simp only [Set.mem_image]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, hz, (h z hz).symm⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, hz, h z hz⟩
  rw [c0NormOn, himg, c0NormOn]

/-- Negation invariance of `c0NormOn`. -/
@[simp, grind =]
theorem c0NormOn_neg (s : Set (EuclideanSpace ℝ (Fin N))) (φ : EuclideanSpace ℝ (Fin N) → ℝ) :
    c0NormOn s (-φ) = c0NormOn s φ := by
  simp [c0NormOn]

/-- Symmetry of `c0NormOn` in differences: $\|\phi - \psi\|_{C(s)} = \|\psi - \phi\|_{C(s)}$. -/
theorem c0NormOn_sub_comm (s : Set (EuclideanSpace ℝ (Fin N)))
    (φ ψ : EuclideanSpace ℝ (Fin N) → ℝ) :
    c0NormOn s (φ - ψ) = c0NormOn s (ψ - φ) := by
  simp only [c0NormOn, Pi.sub_apply, abs_sub_comm]

/-- Triangle inequality for `c0NormOn` on a compact set. -/
theorem c0NormOn_add_le (hs : IsCompact s) (hφ : ContinuousOn φ s) (hψ : ContinuousOn ψ s) :
    c0NormOn s (φ + ψ) ≤ c0NormOn s φ + c0NormOn s ψ := by
  refine c0NormOn_le_of_forall_le (add_nonneg (c0NormOn_nonneg s φ) (c0NormOn_nonneg s ψ)) ?_
  intro z hz
  exact (abs_add_le (φ z) (ψ z)).trans
    (add_le_add (abs_le_c0NormOn hs hφ hz) (abs_le_c0NormOn hs hψ hz))

/-- Subadditivity of `c0NormOn` on differences over a compact set. -/
theorem c0NormOn_sub_le (hs : IsCompact s) (hφ : ContinuousOn φ s) (hψ : ContinuousOn ψ s) :
    c0NormOn s (φ - ψ) ≤ c0NormOn s φ + c0NormOn s ψ := by
  rw [sub_eq_add_neg, ← c0NormOn_neg s ψ]
  exact c0NormOn_add_le hs hφ hψ.neg

/-- Absolute homogeneity $\|c \cdot \phi\|_{C(s)} = |c| \, \|\phi\|_{C(s)}$ of `c0NormOn`. -/
theorem c0NormOn_smul (c : ℝ) (s : Set (EuclideanSpace ℝ (Fin N)))
    (φ : EuclideanSpace ℝ (Fin N) → ℝ) :
    c0NormOn s (c • φ) = |c| * c0NormOn s φ := by
  have himg : ((fun z ↦ |(c • φ) z|) '' s) = |c| • ((fun z ↦ |φ z|) '' s) := by
    ext y
    simp only [Set.mem_image, Set.mem_smul_set, Pi.smul_apply, smul_eq_mul, abs_mul,
      exists_exists_and_eq_and]
  rw [c0NormOn, himg, Real.sSup_smul_of_nonneg (abs_nonneg c), smul_eq_mul, c0NormOn]

/-- If $\phi$ is continuous on a compact set $s$ and $\phi(z) \ne 0$ at some $z \in s$, then
$0 < \|\phi\|_{C(s)}$. -/
theorem c0NormOn_pos_of_ne_zero (hs : IsCompact s) (hφ : ContinuousOn φ s)
    {z : EuclideanSpace ℝ (Fin N)} (hz : z ∈ s) (h : φ z ≠ 0) :
    0 < c0NormOn s φ :=
  (abs_pos.mpr h).trans_le (abs_le_c0NormOn hs hφ hz)

end C0Norm

/-! ### 3. Coordinate partial derivatives and scalar $C^1(I)$ norm -/

section C1Scalar

variable {N : ℕ} {s : Set (EuclideanSpace ℝ (Fin N))}
  {φ ψ : EuclideanSpace ℝ (Fin N) → ℝ}

/-- The $n$-th coordinate partial derivative $\frac{\partial \phi}{\partial z_n}(z)$ of $\phi$
within a domain $s \subseteq \mathbb{R}^N$, evaluated as the directional Fréchet derivative along
the $n$-th standard Euclidean basis vector. -/
@[expose] def euclidPartialDerivOn (s : Set (EuclideanSpace ℝ (Fin N)))
    (φ : EuclideanSpace ℝ (Fin N) → ℝ) (n : Fin N)
    (z : EuclideanSpace ℝ (Fin N)) : ℝ :=
  fderivWithin ℝ φ s z (EuclideanSpace.single n 1)

/-- Unfolding identity for `euclidPartialDerivOn`. -/
theorem euclidPartialDerivOn_def (s : Set (EuclideanSpace ℝ (Fin N)))
    (φ : EuclideanSpace ℝ (Fin N) → ℝ) (n : Fin N)
    (z : EuclideanSpace ℝ (Fin N)) :
    euclidPartialDerivOn s φ n z = fderivWithin ℝ φ s z (EuclideanSpace.single n 1) :=
  rfl

/-- Continuity on $s$ of the $n$-th coordinate partial derivative when $\phi$ is $C^1$ on a
`UniqueDiffOn` set $s$. -/
theorem continuousOn_euclidPartialDerivOn (hφ : ContDiffOn ℝ 1 φ s)
    (hs : UniqueDiffOn ℝ s) (n : Fin N) :
    ContinuousOn (euclidPartialDerivOn s φ n) s :=
  (hφ.continuousOn_fderivWithin hs le_rfl).clm_apply continuousOn_const

/-- The scalar $C^1(s)$ norm
$\|\phi\|_{C^1(s)} := \|\phi\|_{C(s)} + \sum_{n=1}^N \|\partial \phi / \partial z_n\|_{C(s)}$. -/
@[expose] def c1ScalarNormOn (s : Set (EuclideanSpace ℝ (Fin N)))
    (φ : EuclideanSpace ℝ (Fin N) → ℝ) : ℝ :=
  c0NormOn s φ + ∑ n : Fin N, c0NormOn s (euclidPartialDerivOn s φ n)

/-- Unfolding identity for `c1ScalarNormOn`. -/
theorem c1ScalarNormOn_def (s : Set (EuclideanSpace ℝ (Fin N)))
    (φ : EuclideanSpace ℝ (Fin N) → ℝ) :
    c1ScalarNormOn s φ =
      c0NormOn s φ + ∑ n : Fin N, c0NormOn s (euclidPartialDerivOn s φ n) :=
  rfl

/-- The scalar $C^1(s)$ norm is unconditionally nonnegative. -/
theorem c1ScalarNormOn_nonneg (s : Set (EuclideanSpace ℝ (Fin N)))
    (φ : EuclideanSpace ℝ (Fin N) → ℝ) :
    0 ≤ c1ScalarNormOn s φ :=
  add_nonneg (c0NormOn_nonneg s φ) (Finset.sum_nonneg fun _ _ ↦ c0NormOn_nonneg s _)

@[simp, grind =]
theorem c1ScalarNormOn_zero (s : Set (EuclideanSpace ℝ (Fin N))) :
    c1ScalarNormOn s 0 = 0 := by
  have hpart : ∀ n : Fin N, euclidPartialDerivOn s 0 n = 0 := by
    intro n
    ext z
    simp [euclidPartialDerivOn]
  simp [c1ScalarNormOn, hpart]

/-- Negation invariance of `c1ScalarNormOn` on a `UniqueDiffOn` set. -/
@[simp, grind =]
theorem c1ScalarNormOn_neg (hs : UniqueDiffOn ℝ s) (φ : EuclideanSpace ℝ (Fin N) → ℝ) :
    c1ScalarNormOn s (-φ) = c1ScalarNormOn s φ := by
  have hpart : ∀ n : Fin N,
      c0NormOn s (euclidPartialDerivOn s (-φ) n) =
        c0NormOn s (euclidPartialDerivOn s φ n) := by
    intro n
    refine c0NormOn_congr_abs fun z hz ↦ ?_
    simp [euclidPartialDerivOn, fderivWithin_neg (hs z hz)]
  simp [c1ScalarNormOn, hpart]

/-- Triangle inequality for `c1ScalarNormOn` on a compact `UniqueDiffOn` set. -/
theorem c1ScalarNormOn_add_le (hs : IsCompact s) (huniq : UniqueDiffOn ℝ s)
    (hφ : ContDiffOn ℝ 1 φ s) (hψ : ContDiffOn ℝ 1 ψ s) :
    c1ScalarNormOn s (φ + ψ) ≤ c1ScalarNormOn s φ + c1ScalarNormOn s ψ := by
  have h0 := c0NormOn_add_le hs hφ.continuousOn hψ.continuousOn
  have hsum :
      ∑ n : Fin N, c0NormOn s (euclidPartialDerivOn s (φ + ψ) n) ≤
        ∑ n : Fin N, c0NormOn s (euclidPartialDerivOn s φ n) +
          ∑ n : Fin N, c0NormOn s (euclidPartialDerivOn s ψ n) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun n _ ↦ ?_
    refine c0NormOn_le_of_forall_le
      (add_nonneg (c0NormOn_nonneg s _) (c0NormOn_nonneg s _)) fun z hz ↦ ?_
    have hd := fderivWithin_add (huniq z hz)
      (hφ.differentiableOn one_ne_zero z hz) (hψ.differentiableOn one_ne_zero z hz)
    have hval : euclidPartialDerivOn s (φ + ψ) n z =
        euclidPartialDerivOn s φ n z + euclidPartialDerivOn s ψ n z := by
      simp [euclidPartialDerivOn, hd]
    rw [hval]
    exact (abs_add_le _ _).trans
      (add_le_add
        (abs_le_c0NormOn hs (continuousOn_euclidPartialDerivOn hφ huniq n) hz)
        (abs_le_c0NormOn hs (continuousOn_euclidPartialDerivOn hψ huniq n) hz))
  calc
    c1ScalarNormOn s (φ + ψ)
      = c0NormOn s (φ + ψ) + ∑ n : Fin N, c0NormOn s (euclidPartialDerivOn s (φ + ψ) n) := rfl
    _ ≤ (c0NormOn s φ + c0NormOn s ψ) +
          (∑ n : Fin N, c0NormOn s (euclidPartialDerivOn s φ n) +
            ∑ n : Fin N, c0NormOn s (euclidPartialDerivOn s ψ n)) := add_le_add h0 hsum
    _ = c1ScalarNormOn s φ + c1ScalarNormOn s ψ := by
          simp only [c1ScalarNormOn]
          ring

/-- Subadditivity of `c1ScalarNormOn` on differences over a compact `UniqueDiffOn` set. -/
theorem c1ScalarNormOn_sub_le (hs : IsCompact s) (huniq : UniqueDiffOn ℝ s)
    (hφ : ContDiffOn ℝ 1 φ s) (hψ : ContDiffOn ℝ 1 ψ s) :
    c1ScalarNormOn s (φ - ψ) ≤ c1ScalarNormOn s φ + c1ScalarNormOn s ψ := by
  rw [sub_eq_add_neg, ← c1ScalarNormOn_neg huniq ψ]
  exact c1ScalarNormOn_add_le hs huniq hφ hψ.neg

/-- Absolute homogeneity $\|c \cdot \phi\|_{C^1(s)} = |c| \, \|\phi\|_{C^1(s)}$ of
`c1ScalarNormOn` on a `UniqueDiffOn` set. -/
theorem c1ScalarNormOn_smul (huniq : UniqueDiffOn ℝ s) (hφ : ContDiffOn ℝ 1 φ s) (c : ℝ) :
    c1ScalarNormOn s (c • φ) = |c| * c1ScalarNormOn s φ := by
  have hpart : ∀ n : Fin N,
      c0NormOn s (euclidPartialDerivOn s (c • φ) n) =
        |c| * c0NormOn s (euclidPartialDerivOn s φ n) := by
    intro n
    rw [← c0NormOn_smul c s (euclidPartialDerivOn s φ n)]
    refine c0NormOn_congr_abs fun z hz ↦ ?_
    have hd := fderivWithin_const_smul (huniq z hz) (hφ.differentiableOn one_ne_zero z hz) c
    simp [euclidPartialDerivOn, hd]
  simp only [c1ScalarNormOn, c0NormOn_smul, hpart, ← Finset.mul_sum, mul_add]

end C1Scalar

/-! ### 4. Vector $C^1(I, \mathbb{R}^N)$ norm and closed ball $D_M$ -/

section C1Vec

variable {N : ℕ} {s : Set (EuclideanSpace ℝ (Fin N))}
  {g : EuclideanSpace ℝ (Fin N) → Fin N → ℝ} {M : ℝ}

/-- The vector $C^1(s, \mathbb{R}^N)$ norm
$\|g\|_{C^1(s, \mathbb{R}^N)} := \sum_{m=1}^N \|g_m\|_{C^1(s)}$. -/
@[expose] def c1VecNormOn (s : Set (EuclideanSpace ℝ (Fin N)))
    (g : EuclideanSpace ℝ (Fin N) → Fin N → ℝ) : ℝ :=
  ∑ m : Fin N, c1ScalarNormOn s (fun z ↦ g z m)

/-- Unfolding identity for `c1VecNormOn`. -/
theorem c1VecNormOn_def (s : Set (EuclideanSpace ℝ (Fin N)))
    (g : EuclideanSpace ℝ (Fin N) → Fin N → ℝ) :
    c1VecNormOn s g = ∑ m : Fin N, c1ScalarNormOn s (fun z ↦ g z m) :=
  rfl

/-- The closed ball $D_M := \{g \in C^1(s, \mathbb{R}^N) : \|g\|_{C^1(s, \mathbb{R}^N)} \le M\}$. -/
@[expose] def c1VecClosedBall (s : Set (EuclideanSpace ℝ (Fin N))) (M : ℝ) :
    Set (EuclideanSpace ℝ (Fin N) → Fin N → ℝ) :=
  {g | (∀ m : Fin N, ContDiffOn ℝ 1 (fun z ↦ g z m) s) ∧ c1VecNormOn s g ≤ M}

/-- Membership characterization for `c1VecClosedBall`. -/
theorem mem_c1VecClosedBall_iff :
    g ∈ c1VecClosedBall s M ↔
      (∀ m : Fin N, ContDiffOn ℝ 1 (fun z ↦ g z m) s) ∧ c1VecNormOn s g ≤ M :=
  Iff.rfl

/-- The vector $C^1(s, \mathbb{R}^N)$ norm is unconditionally nonnegative. -/
theorem c1VecNormOn_nonneg (s : Set (EuclideanSpace ℝ (Fin N)))
    (g : EuclideanSpace ℝ (Fin N) → Fin N → ℝ) :
    0 ≤ c1VecNormOn s g :=
  Finset.sum_nonneg fun _ _ ↦ c1ScalarNormOn_nonneg s _

/-- If $g \in C^1(s, \mathbb{R}^N)$ does not vanish identically on a compact set $s$, then
$0 < \|g\|_{C^1(s, \mathbb{R}^N)}$. -/
theorem c1VecNormOn_pos_of_exists_ne_zero (hs : IsCompact s)
    (hg : ∀ m : Fin N, ContDiffOn ℝ 1 (fun z ↦ g z m) s)
    (hne : ∃ m : Fin N, ∃ z ∈ s, g z m ≠ 0) :
    0 < c1VecNormOn s g := by
  rcases hne with ⟨m, z, hz, hgmz⟩
  have h0 : 0 < c0NormOn s (fun w ↦ g w m) :=
    c0NormOn_pos_of_ne_zero hs (hg m).continuousOn hz hgmz
  have hm : 0 < c1ScalarNormOn s (fun w ↦ g w m) :=
    add_pos_of_pos_of_nonneg h0 (Finset.sum_nonneg fun _ _ ↦ c0NormOn_nonneg s _)
  exact hm.trans_le
    (Finset.single_le_sum (f := fun k : Fin N ↦ c1ScalarNormOn s (fun w ↦ g w k))
      (fun _ _ ↦ c1ScalarNormOn_nonneg s _) (Finset.mem_univ m))

/-- Any radius $M$ of a closed ball $D_M$ containing a vector field $g$ that does not vanish
identically on a compact set $s$ satisfies $0 < M$. -/
theorem pos_of_mem_c1VecClosedBall_of_exists_ne_zero (hs : IsCompact s)
    (hg : g ∈ c1VecClosedBall s M) (hne : ∃ m : Fin N, ∃ z ∈ s, g z m ≠ 0) :
    0 < M :=
  (c1VecNormOn_pos_of_exists_ne_zero hs hg.1 hne).trans_le hg.2

end C1Vec

/-! ### 5. Gradient operator-norm bounds ($\ell^2 \le \ell^1$) -/

section GradientBounds

variable {N : ℕ} {s : Set (EuclideanSpace ℝ (Fin N))}
  {φ : EuclideanSpace ℝ (Fin N) → ℝ}

private theorem apply_eq_sum_partial (s : Set (EuclideanSpace ℝ (Fin N)))
    (φ : EuclideanSpace ℝ (Fin N) → ℝ) (z v : EuclideanSpace ℝ (Fin N)) :
    fderivWithin ℝ φ s z v = ∑ n : Fin N, v n * euclidPartialDerivOn s φ n z := by
  have hv : ∑ n : Fin N, v n • EuclideanSpace.single n (1 : ℝ) = v := by
    simpa [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin N) ℝ).sum_repr v
  calc
    fderivWithin ℝ φ s z v
      = fderivWithin ℝ φ s z (∑ n : Fin N, v n • EuclideanSpace.single n (1 : ℝ)) := by rw [hv]
    _ = ∑ n : Fin N, v n * euclidPartialDerivOn s φ n z := by
          simp [map_sum, map_smul, smul_eq_mul, euclidPartialDerivOn]

/-- The operator norm of `fderivWithin ℝ φ s z` on $\mathbb{R}^N$ is bounded by the $\ell^1$ sum
of the coordinate partial derivatives $\sum_{n=1}^N |\partial \phi / \partial z_n (z)|$. -/
theorem norm_fderivWithin_le_sum_partial (s : Set (EuclideanSpace ℝ (Fin N)))
    (φ : EuclideanSpace ℝ (Fin N) → ℝ) (z : EuclideanSpace ℝ (Fin N)) :
    ‖fderivWithin ℝ φ s z‖ ≤ ∑ n : Fin N, |euclidPartialDerivOn s φ n z| := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) fun v ↦ ?_
  rw [Real.norm_eq_abs, apply_eq_sum_partial]
  calc
    |∑ n : Fin N, v n * euclidPartialDerivOn s φ n z|
      ≤ ∑ n : Fin N, |v n * euclidPartialDerivOn s φ n z| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ n : Fin N, |v n| * |euclidPartialDerivOn s φ n z| := by
          refine Finset.sum_congr rfl fun n _ ↦ abs_mul _ _
    _ ≤ ∑ n : Fin N, ‖v‖ * |euclidPartialDerivOn s φ n z| := by
          refine Finset.sum_le_sum fun n _ ↦ ?_
          have hvn : |v n| ≤ ‖v‖ := by
            simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le v n)
          exact mul_le_mul_of_nonneg_right hvn (abs_nonneg _)
    _ = (∑ n : Fin N, |euclidPartialDerivOn s φ n z|) * ‖v‖ := by
          rw [← Finset.mul_sum, mul_comm]

/-- On a compact `UniqueDiffOn` set $s$, the operator norm of `fderivWithin ℝ φ s z` at any
$z \in s$ is bounded by $\|\phi\|_{C^1(s)}$. -/
theorem norm_fderivWithin_le_c1ScalarNormOn (hs : IsCompact s) (huniq : UniqueDiffOn ℝ s)
    (hφ : ContDiffOn ℝ 1 φ s) {z : EuclideanSpace ℝ (Fin N)} (hz : z ∈ s) :
    ‖fderivWithin ℝ φ s z‖ ≤ c1ScalarNormOn s φ := by
  have hsum :
      ∑ n : Fin N, |euclidPartialDerivOn s φ n z| ≤
        ∑ n : Fin N, c0NormOn s (euclidPartialDerivOn s φ n) :=
    Finset.sum_le_sum fun n _ ↦
      abs_le_c0NormOn hs (continuousOn_euclidPartialDerivOn hφ huniq n) hz
  exact (norm_fderivWithin_le_sum_partial s φ z).trans
    (hsum.trans (le_add_of_nonneg_left (c0NormOn_nonneg s φ)))

end GradientBounds

/-! ### 6. Segment integral identities and Lipschitz / sublinear bounds -/

section SegmentEstimates

variable {N : ℕ} {R M : ℝ}
  {φ φ₁ φ₂ : EuclideanSpace ℝ (Fin N) → ℝ}
  {g g₁ g₂ : EuclideanSpace ℝ (Fin N) → Fin N → ℝ}

private theorem hasDerivAt_seg (z₁ z₂ : EuclideanSpace ℝ (Fin N)) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ z₂ + τ • (z₁ - z₂)) (z₁ - z₂) t := by
  simpa using ((hasDerivAt_id t).smul_const (z₁ - z₂)).const_add z₂

private theorem seg_mapsTo_closedBall {z₁ z₂ : EuclideanSpace ℝ (Fin N)}
    (hz₁ : z₁ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) R)
    (hz₂ : z₂ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) R) :
    Set.MapsTo (fun t : ℝ ↦ z₂ + t • (z₁ - z₂)) (Set.Icc (0 : ℝ) 1)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) R) :=
  fun _ ht ↦ (convex_closedBall (0 : EuclideanSpace ℝ (Fin N)) R).add_smul_sub_mem hz₂ hz₁ ht

/-- Fundamental theorem of calculus along the line segment from $z_2$ to $z_1$ inside a closed
Euclidean ball $\overline{B}(0, R)$ ($R > 0$). -/
theorem sub_eq_intervalIntegral_fderivWithin (hR : 0 < R)
    (hφ : ContDiffOn ℝ 1 φ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) R))
    {z₁ z₂ : EuclideanSpace ℝ (Fin N)}
    (hz₁ : z₁ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) R)
    (hz₂ : z₂ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) R) :
    φ z₁ - φ z₂ =
      ∫ t in (0 : ℝ)..1,
        fderivWithin ℝ φ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) R)
          (z₂ + t • (z₁ - z₂)) (z₁ - z₂) := by
  set s := Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) R
  set γ : ℝ → EuclideanSpace ℝ (Fin N) := fun t ↦ z₂ + t • (z₁ - z₂)
  have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  have hγ_maps : Set.MapsTo γ (Set.Icc (0 : ℝ) 1) s := seg_mapsTo_closedBall hz₁ hz₂
  have hcomp_cont : ContinuousOn (φ ∘ γ) (Set.Icc (0 : ℝ) 1) :=
    hφ.continuousOn.comp hγ_cont.continuousOn hγ_maps
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (φ ∘ γ) (fderivWithin ℝ φ s (γ t) (z₁ - z₂)) t := by
    intro t ht
    have hγt : γ t ∈ s := hγ_maps (Set.Ioo_subset_Icc_self ht)
    have hf : HasFDerivWithinAt φ (fderivWithin ℝ φ s (γ t)) s (γ t) :=
      (hφ.differentiableOn one_ne_zero (γ t) hγt).hasFDerivWithinAt
    have hg : HasDerivWithinAt γ (z₁ - z₂) (Set.Icc (0 : ℝ) 1) t :=
      (hasDerivAt_seg z₁ z₂ t).hasDerivWithinAt
    exact (hf.comp_hasDerivWithinAt t hg hγ_maps).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hint_cont : ContinuousOn (fun t : ℝ ↦ fderivWithin ℝ φ s (γ t) (z₁ - z₂))
      (Set.Icc (0 : ℝ) 1) :=
    ((hφ.continuousOn_fderivWithin (uniqueDiffOn_closedBall_zero hR) le_rfl).comp
      hγ_cont.continuousOn hγ_maps).clm_apply continuousOn_const
  have hint : IntervalIntegrable
      (fun t : ℝ ↦ fderivWithin ℝ φ s (γ t) (z₁ - z₂)) MeasureTheory.volume 0 1 :=
    hint_cont.intervalIntegrable_of_Icc zero_le_one
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    zero_le_one hcomp_cont hderiv hint
  have h1 : (φ ∘ γ) 1 = φ z₁ := by simp [γ]
  have h0 : (φ ∘ γ) 0 = φ z₂ := by simp [γ]
  rw [hftc, h1, h0]

/-- Origin-anchored segment integral formula $\phi(z) = \int_0^1 D\phi(tz)(z)\,dt$ when
$\phi(0) = 0$. -/
theorem apply_eq_intervalIntegral_fderivWithin (hR : 0 < R)
    (hφ : ContDiffOn ℝ 1 φ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) R))
    (hφ0 : φ 0 = 0) {z : EuclideanSpace ℝ (Fin N)}
    (hz : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) R) :
    φ z =
      ∫ t in (0 : ℝ)..1,
        fderivWithin ℝ φ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) R) (t • z) z := by
  have h := sub_eq_intervalIntegral_fderivWithin hR hφ hz (Metric.mem_closedBall_self hR.le)
  simpa [hφ0] using h

/-- Scalar Lipschitz bound $|\phi(z_1) - \phi(z_2)| \le \|\phi\|_{C^1(\overline{B}(0, R))}
\|z_1 - z_2\|$ on $\overline{B}(0, R)$ ($R > 0$). -/
theorem abs_sub_le_c1ScalarNormOn_mul_norm (hR : 0 < R)
    (hφ : ContDiffOn ℝ 1 φ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) R))
    {z₁ z₂ : EuclideanSpace ℝ (Fin N)}
    (hz₁ : z₁ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) R)
    (hz₂ : z₂ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) R) :
    |φ z₁ - φ z₂| ≤
      c1ScalarNormOn (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) R) φ * ‖z₁ - z₂‖ := by
  set s := Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) R
  rw [sub_eq_intervalIntegral_fderivWithin hR hφ hz₁ hz₂, ← Real.norm_eq_abs]
  have hbound :
      ∀ t ∈ Set.uIoc (0 : ℝ) 1,
        ‖fderivWithin ℝ φ s (z₂ + t • (z₁ - z₂)) (z₁ - z₂)‖ ≤
          c1ScalarNormOn s φ * ‖z₁ - z₂‖ := by
    intro t ht
    rw [Set.uIoc_of_le zero_le_one] at ht
    have hzt : z₂ + t • (z₁ - z₂) ∈ s :=
      seg_mapsTo_closedBall hz₁ hz₂ (Set.Ioc_subset_Icc_self ht)
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right
        (norm_fderivWithin_le_c1ScalarNormOn (isCompact_closedBall 0 R)
          (uniqueDiffOn_closedBall_zero hR) hφ hzt)
        (norm_nonneg _))
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const hbound

/-- Componentwise Lipschitz bound $|g_m(z_1) - g_m(z_2)| \le \|g\|_{C^1(\overline{B}(0, R),
\mathbb{R}^N)} \|z_1 - z_2\|$ on $\overline{B}(0, R)$ ($R > 0$). -/
theorem abs_comp_sub_le_c1VecNormOn_mul_norm (hR : 0 < R)
    (hg : ∀ m : Fin N, ContDiffOn ℝ 1 (fun z ↦ g z m)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) R))
    {z₁ z₂ : EuclideanSpace ℝ (Fin N)}
    (hz₁ : z₁ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) R)
    (hz₂ : z₂ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) R)
    (m : Fin N) :
    |g z₁ m - g z₂ m| ≤
      c1VecNormOn (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) R) g * ‖z₁ - z₂‖ := by
  set s := Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) R
  have hm : c1ScalarNormOn s (fun z ↦ g z m) ≤ c1VecNormOn s g :=
    Finset.single_le_sum (f := fun k : Fin N ↦ c1ScalarNormOn s (fun z ↦ g z k))
      (fun _ _ ↦ c1ScalarNormOn_nonneg s _) (Finset.mem_univ m)
  exact (abs_sub_le_c1ScalarNormOn_mul_norm hR (hg m) hz₁ hz₂).trans
    (mul_le_mul_of_nonneg_right hm (norm_nonneg _))

/-- Componentwise Lipschitz bound $|g_m(z_1) - g_m(z_2)| \le M \|z_1 - z_2\|$ for
$g \in D_M$ on $\overline{B}(0, R)$ ($R > 0$). -/
theorem abs_comp_sub_le_of_mem_c1VecClosedBall (hR : 0 < R)
    (hg : g ∈ c1VecClosedBall (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) R) M)
    {z₁ z₂ : EuclideanSpace ℝ (Fin N)}
    (hz₁ : z₁ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) R)
    (hz₂ : z₂ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) R)
    (m : Fin N) :
    |g z₁ m - g z₂ m| ≤ M * ‖z₁ - z₂‖ :=
  (abs_comp_sub_le_c1VecNormOn_mul_norm hR hg.1 hz₁ hz₂ m).trans
    (mul_le_mul_of_nonneg_right hg.2 (norm_nonneg _))

/-- Origin-anchored sublinear bound $|g_m(z)| \le \|g\|_{C^1(\overline{B}(0, R), \mathbb{R}^N)}
\|z\|$ when $g_m(0) = 0$. -/
theorem abs_comp_le_c1VecNormOn_mul_norm (hR : 0 < R)
    (hg : ∀ m : Fin N, ContDiffOn ℝ 1 (fun z ↦ g z m)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) R))
    {m : Fin N} (hg0 : g 0 m = 0) {z : EuclideanSpace ℝ (Fin N)}
    (hz : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) R) :
    |g z m| ≤ c1VecNormOn (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) R) g * ‖z‖ := by
  have h := abs_comp_sub_le_c1VecNormOn_mul_norm hR hg hz (Metric.mem_closedBall_self hR.le) m
  simpa [hg0] using h

/-- Origin-anchored sublinear bound $|g_m(z)| \le M \|z\|$ for $g \in D_M$ when $g_m(0) = 0$. -/
theorem abs_comp_le_of_mem_c1VecClosedBall (hR : 0 < R)
    (hg : g ∈ c1VecClosedBall (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) R) M)
    {m : Fin N} (hg0 : g 0 m = 0) {z : EuclideanSpace ℝ (Fin N)}
    (hz : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) R) :
    |g z m| ≤ M * ‖z‖ :=
  (abs_comp_le_c1VecNormOn_mul_norm hR hg.1 hg0 hz).trans
    (mul_le_mul_of_nonneg_right hg.2 (norm_nonneg _))

/-- Difference-of-functions sublinear estimate
$|\phi_1(z) - \phi_2(z)| \le \|\phi_1 - \phi_2\|_{C^1(\overline{B}(0, R))} \|z\|$ when
$\phi_1(0) = \phi_2(0) = 0$. -/
theorem abs_sub_apply_le_c1ScalarNormOn_sub_mul_norm (hR : 0 < R)
    (hφ₁ : ContDiffOn ℝ 1 φ₁ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) R))
    (hφ₂ : ContDiffOn ℝ 1 φ₂ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) R))
    (hφ₁0 : φ₁ 0 = 0) (hφ₂0 : φ₂ 0 = 0) {z : EuclideanSpace ℝ (Fin N)}
    (hz : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) R) :
    |φ₁ z - φ₂ z| ≤
      c1ScalarNormOn (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) R) (φ₁ - φ₂) * ‖z‖ := by
  have h := abs_sub_le_c1ScalarNormOn_mul_norm hR (hφ₁.sub hφ₂)
    hz (Metric.mem_closedBall_self hR.le)
  simp_rw [hφ₁0, hφ₂0, sub_self, sub_zero] at h
  exact h

/-- Vector difference-of-functions sublinear estimate
$|g_{1,m}(z) - g_{2,m}(z)| \le \|g_1 - g_2\|_{C^1(\overline{B}(0, R), \mathbb{R}^N)} \|z\|$
when $g_{1,m}(0) = g_{2,m}(0) = 0$. -/
theorem abs_sub_apply_le_c1VecNormOn_sub_mul_norm (hR : 0 < R)
    (hg₁ : ∀ m : Fin N, ContDiffOn ℝ 1 (fun z ↦ g₁ z m)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) R))
    (hg₂ : ∀ m : Fin N, ContDiffOn ℝ 1 (fun z ↦ g₂ z m)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) R))
    {m : Fin N} (hg₁0 : g₁ 0 m = 0) (hg₂0 : g₂ 0 m = 0) {z : EuclideanSpace ℝ (Fin N)}
    (hz : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) R) :
    |g₁ z m - g₂ z m| ≤
      c1VecNormOn (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) R) (g₁ - g₂) * ‖z‖ := by
  refine abs_comp_le_c1VecNormOn_mul_norm hR (fun k ↦ (hg₁ k).sub (hg₂ k)) ?_ hz
  simp [hg₁0, hg₂0]

end SegmentEstimates

end Papers.arxiv_2403_07119
