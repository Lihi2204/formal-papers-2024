module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Serry, Haocheng Chang, Jun Liu,
   "Reach-Avoid Control Synthesis for a Quadrotor UAV with Formal Safety Guarantees",
   arXiv:2405.20502 (v1), https://arxiv.org/abs/2405.20502. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_2405_20502.BezierCurves
public import Papers.arxiv_2405_20502.Hyperrectangles

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Safe-Tube RRT and Piecewise Bézier Trajectory Generation

This module formalizes Section VII and the associated Appendix proofs of Mohamed Serry, Haocheng
Chang, and Jun Liu, *"Reach-Avoid Control Synthesis for a Quadrotor UAV with Formal Safety
Guarantees"*, arXiv:2405.20502v1, under standard Lean axioms:

1. **Deflated/inflated sets and safe-tube waypoints**: $\ell_\infty$-deflated operating and target
   sets, $\ell_\infty$-inflated hyper-rectangular obstacles, exact hyper-rectangle closed forms,
   conservative $\mathbb{B}_3 \subseteq \mathbb{B}_3^\infty$ inclusion bridges, and safe-tube
   waypoint specifications.
2. **Safe inner hyper-rectangles and separating strips**: `safeInnerBox` inclusion, componentwise
   clamping `closestPoint` minimizing the $\ell_\infty$ distance to a hyper-rectangle,
   disjointness of `safeStrip` from an obstacle hyper-rectangle, and safe neighbor boxes
   `safeNeighborBox` with symmetric radius `safeNeighborRadius` and RRT construction `rrtRun`.
3. **Piecewise Bézier trajectory synthesis**: `knotTime`, `piecewiseBezier`, linear control-point
   constraints `piecewiseBezierConstraints`, $C^4$ smoothness and reach-avoid trajectory bounds
   `piecewiseBezier_soundness`, and iterative duration-scaling soundness `algorithm2_soundness`.

## Main declarations

- `deflatedSet`, `inflatedObstacle`, `inflatedUnsafeUnion`, `safeTubeWaypoints`
- `safeInnerBoxRadius`, `safeInnerBox`, `safeInnerBox_subset_hyperRect`
- `realSignum`, `closestPoint`, `closestPoint_eq_clamp`, `inftyNorm_sub_closestPoint_le`
- `safeStrip`, `safeStrip_disjoint_hyperRect`, `argMaxCoord3`, `canonicalSafeStrip`
- `safeNeighborBox`, `safeNeighborBox_subset_safe_diff`, `safeNeighborRadius`
- `rrtExtendVertex`, `rrtRun`, `safeTubeRadii`, `rrtRun_safe_path`
- `knotTime`, `segmentIndex`, `piecewiseBezier`, `piecewiseBezierConstraints`,
  `piecewiseBezier_soundness`, `scaledDurations`, `algorithm2_soundness`

## Source correspondence

- Section VII-A (lines 960–1075) & Appendix (lines 1564–1573): deflated/inflated sets, waypoint
  tube conditions (52), Lemma 15, Lemma 16,
  Corollary 5, Algorithm 1, and safe-tube
  radii (53).
- Section VII-B (lines 1078–1213): piecewise Bézier trajectory (54),
  control-point constraints (55)–(68) (`\label{eq:Constraint1}`–`\label{eq:Constraint14}`), and
  Algorithm 2.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2405_20502

open Set
open scoped Pointwise Topology

public section

/-! ### 1. Deflated/Inflated Sets and Safe-Tube Waypoints -/

section DeflatedInflatedSets

/-- Set deflated by an $\ell_\infty$ ball of radius $L_p$: $X - L_p \mathbb{B}_3^\infty$. -/
def deflatedSet (X : Set (Fin 3 → ℝ)) (Lp : ℝ) : Set (Fin 3 → ℝ) :=
  pontryaginDiff X (Lp • inftyUnitBall (Fin 3))
theorem deflatedSet_def (X : Set (Fin 3 → ℝ)) (Lp : ℝ) :
    deflatedSet X Lp = pontryaginDiff X (Lp • inftyUnitBall (Fin 3)) := by rfl
@[simp, grind =] theorem mem_deflatedSet_iff {X : Set (Fin 3 → ℝ)} {Lp : ℝ} {z : Fin 3 → ℝ} :
    z ∈ deflatedSet X Lp ↔ ∀ y ∈ Lp • inftyUnitBall (Fin 3), z + y ∈ X := by
  rw [deflatedSet_def, mem_pontryaginDiff_iff]

/-- Single hyper-rectangular obstacle inflated by $L_p \mathbb{B}_3^\infty$. -/
def inflatedObstacle (xuL xuU : Fin 3 → ℝ) (Lp : ℝ) : Set (Fin 3 → ℝ) :=
  hyperRect xuL xuU + Lp • inftyUnitBall (Fin 3)
theorem inflatedObstacle_def (xuL xuU : Fin 3 → ℝ) (Lp : ℝ) :
    inflatedObstacle xuL xuU Lp = hyperRect xuL xuU + Lp • inftyUnitBall (Fin 3) := by rfl

/-- Union of $N_u$ hyper-rectangular obstacles inflated by $L_p \mathbb{B}_3^\infty$. -/
def inflatedUnsafeUnion {Nu : ℕ} (xuL xuU : Fin Nu → Fin 3 → ℝ) (Lp : ℝ) : Set (Fin 3 → ℝ) :=
  ⋃ i, inflatedObstacle (xuL i) (xuU i) Lp
theorem inflatedUnsafeUnion_def {Nu : ℕ} (xuL xuU : Fin Nu → Fin 3 → ℝ) (Lp : ℝ) :
    inflatedUnsafeUnion xuL xuU Lp = ⋃ i, inflatedObstacle (xuL i) (xuU i) Lp := by rfl
@[simp, grind =] theorem mem_inflatedUnsafeUnion_iff {Nu : ℕ} {xuL xuU : Fin Nu → Fin 3 → ℝ}
    {Lp : ℝ} {z : Fin 3 → ℝ} :
    z ∈ inflatedUnsafeUnion xuL xuU Lp ↔ ∃ i, z ∈ inflatedObstacle (xuL i) (xuU i) Lp := by
  rw [inflatedUnsafeUnion_def, Set.mem_iUnion]

private lemma smul_inftyUnitBall_eq_hyperRect {n : Type*} [Fintype n] {Lp : ℝ} (hLp : 0 ≤ Lp) :
    Lp • inftyUnitBall n = hyperRect (-(Lp • onesVec n)) (Lp • onesVec n) := by
  ext x; rw [mem_hyperRect_iff, Pi.le_def, Pi.le_def]; refine ⟨?_, ?_⟩
  · rintro ⟨u, hu, rfl⟩
    rw [mem_inftyUnitBall_iff, inftyNorm_le_iff zero_le_one] at hu
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;>
      { have hui := abs_le.mp (hu i)
        simp only [Pi.neg_apply, Pi.smul_apply, onesVec_apply, smul_eq_mul]; nlinarith }
  · rintro ⟨hx1, hx2⟩
    by_cases h0 : Lp = 0
    · subst h0
      have hx0 : x = 0 := funext fun i ↦ le_antisymm (by simpa using hx2 i) (by simpa using hx1 i)
      exact ⟨0, by simp, by simp [hx0]⟩
    · have hpos : 0 < Lp := lt_of_le_of_ne hLp (Ne.symm h0)
      refine ⟨Lp⁻¹ • x, ?_, smul_inv_smul₀ h0 x⟩
      rw [mem_inftyUnitBall_iff, inftyNorm_le_iff zero_le_one]; intro i
      have h1 := hx1 i; have h2 := hx2 i
      simp only [Pi.neg_apply, Pi.smul_apply, onesVec_apply, smul_eq_mul] at h1 h2 ⊢
      rw [abs_mul, abs_of_pos (inv_pos.mpr hpos), inv_mul_le_one₀ hpos, abs_le]
      exact ⟨by linarith, by linarith⟩

/-- Exact closed form for deflating a hyper-rectangle by $L_p \mathbb{B}_3^\infty$. -/
theorem deflatedSet_hyperRect_eq {a b : Fin 3 → ℝ} {Lp : ℝ} (hLp : 0 ≤ Lp) :
    deflatedSet (hyperRect a b) Lp =
      hyperRect (a + Lp • onesVec (Fin 3)) (b - Lp • onesVec (Fin 3)) := by
  have hr : 0 ≤ Lp • onesVec (Fin 3) := fun _ ↦ by simp [hLp]
  rw [deflatedSet_def, smul_inftyUnitBall_eq_hyperRect hLp, pontryaginDiff_hyperRect_symm_eq hr]

/-- Exact closed form for inflating a nonempty hyper-rectangular obstacle by
$L_p \mathbb{B}_3^\infty$. -/
theorem inflatedObstacle_eq_hyperRect {a b : Fin 3 → ℝ} (hab : a ≤ b) {Lp : ℝ} (hLp : 0 ≤ Lp) :
    inflatedObstacle a b Lp =
      hyperRect (a - Lp • onesVec (Fin 3)) (b + Lp • onesVec (Fin 3)) := by
  have hr : 0 ≤ Lp • onesVec (Fin 3) := fun _ ↦ by simp [hLp]
  rw [inflatedObstacle_def, smul_inftyUnitBall_eq_hyperRect hLp, hyperRect_add_symm_eq hab hr]

private lemma smul_euclideanUnitBall_subset_smul_inftyUnitBall {Lp : ℝ} (hLp : 0 ≤ Lp) :
    Lp • euclideanUnitBall (Fin 3) ⊆ Lp • inftyUnitBall (Fin 3) := by
  intro x hx; rw [mem_smul_euclideanUnitBall_iff hLp] at hx
  rw [smul_inftyUnitBall_eq_hyperRect hLp, mem_hyperRect_iff]
  have hcoord := (inftyNorm_le_iff hLp).mp ((inftyNorm_le_euclideanNorm x).trans hx)
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩ <;>
    { have hi := abs_le.mp (hcoord i)
      simp only [Pi.neg_apply, Pi.smul_apply, onesVec_apply, smul_eq_mul]; linarith }

/-- Deflating by $L_p \mathbb{B}_3^\infty$ is contained in deflating by $L_p \mathbb{B}_3$. -/
theorem deflatedSet_subset_pontryaginDiff_euclideanBall {X : Set (Fin 3 → ℝ)} {Lp : ℝ}
    (hLp : 0 ≤ Lp) :
    deflatedSet X Lp ⊆ pontryaginDiff X (Lp • euclideanUnitBall (Fin 3)) := by
  rw [deflatedSet_def]
  exact pontryaginDiff_anti_right (smul_euclideanUnitBall_subset_smul_inftyUnitBall hLp)

/-- Euclidean inflation of the obstacle union is contained in the $\ell_\infty$-inflated union. -/
theorem euclidean_inflated_subset_inflatedUnsafeUnion {Nu : ℕ} (xuL xuU : Fin Nu → Fin 3 → ℝ)
    {Lp : ℝ} (hLp : 0 ≤ Lp) :
    (⋃ i, hyperRect (xuL i) (xuU i)) + Lp • euclideanUnitBall (Fin 3) ⊆
      inflatedUnsafeUnion xuL xuU Lp := by
  rintro _ ⟨u, hu, v, hv, rfl⟩; obtain ⟨i, hui⟩ := Set.mem_iUnion.mp hu
  exact mem_inflatedUnsafeUnion_iff.mpr
    ⟨i, u, hui, v, smul_euclideanUnitBall_subset_smul_inftyUnitBall hLp hv, rfl⟩

/-- Safety with respect to $\ell_\infty$ deflation/inflation implies safety with respect to
Euclidean deflation/inflation. -/
theorem deflated_safe_subset_euclidean_safe {Nu : ℕ} (Xo : Set (Fin 3 → ℝ))
    (xuL xuU : Fin Nu → Fin 3 → ℝ) {Lp : ℝ} (hLp : 0 ≤ Lp) :
    deflatedSet Xo Lp \ inflatedUnsafeUnion xuL xuU Lp ⊆
      pontryaginDiff Xo (Lp • euclideanUnitBall (Fin 3)) \
        ((⋃ i, hyperRect (xuL i) (xuU i)) + Lp • euclideanUnitBall (Fin 3)) :=
  fun _ ⟨hxo, hxu⟩ ↦ ⟨deflatedSet_subset_pontryaginDiff_euclideanBall hLp hxo,
    fun hbad ↦ hxu (euclidean_inflated_subset_inflatedUnsafeUnion xuL xuU hLp hbad)⟩

/-- Safe-tube waypoint and radius conditions connecting $p_0$ to a deflated target set through a
chain of safe hyper-rectangles. -/
def safeTubeWaypoints (p0 : Fin 3 → ℝ) (XtildeO XtildeU XtildeT : Set (Fin 3 → ℝ)) (Ns : ℕ)
    (wp rad : ℕ → Fin 3 → ℝ) : Prop :=
  wp 0 = p0 ∧ (∀ i ≤ Ns, 0 ≤ rad i) ∧
    (∀ i < Ns, wp (i + 1) ∈ ({wp i} : Set (Fin 3 → ℝ)) + hyperRect (-rad i) (rad i)) ∧
    (∀ i < Ns, ({wp i} : Set (Fin 3 → ℝ)) + hyperRect (-rad i) (rad i) ⊆ XtildeO \ XtildeU) ∧
    ({wp Ns} : Set (Fin 3 → ℝ)) + hyperRect (-rad Ns) (rad Ns) ⊆ XtildeT
theorem safeTubeWaypoints_def (p0 : Fin 3 → ℝ) (XtildeO XtildeU XtildeT : Set (Fin 3 → ℝ))
    (Ns : ℕ) (wp rad : ℕ → Fin 3 → ℝ) :
    safeTubeWaypoints p0 XtildeO XtildeU XtildeT Ns wp rad =
      (wp 0 = p0 ∧ (∀ i ≤ Ns, 0 ≤ rad i) ∧
        (∀ i < Ns, wp (i + 1) ∈ ({wp i} : Set (Fin 3 → ℝ)) + hyperRect (-rad i) (rad i)) ∧
        (∀ i < Ns, ({wp i} : Set (Fin 3 → ℝ)) + hyperRect (-rad i) (rad i) ⊆ XtildeO \ XtildeU) ∧
        ({wp Ns} : Set (Fin 3 → ℝ)) + hyperRect (-rad Ns) (rad Ns) ⊆ XtildeT) := by rfl
@[simp, grind =] theorem safeTubeWaypoints_iff {p0 : Fin 3 → ℝ}
    {XtildeO XtildeU XtildeT : Set (Fin 3 → ℝ)} {Ns : ℕ} {wp rad : ℕ → Fin 3 → ℝ} :
    safeTubeWaypoints p0 XtildeO XtildeU XtildeT Ns wp rad ↔
      wp 0 = p0 ∧ (∀ i ≤ Ns, 0 ≤ rad i) ∧
        (∀ i < Ns, wp (i + 1) ∈ ({wp i} : Set (Fin 3 → ℝ)) + hyperRect (-rad i) (rad i)) ∧
        (∀ i < Ns, ({wp i} : Set (Fin 3 → ℝ)) + hyperRect (-rad i) (rad i) ⊆ XtildeO \ XtildeU) ∧
        ({wp Ns} : Set (Fin 3 → ℝ)) + hyperRect (-rad Ns) (rad Ns) ⊆ XtildeT := by rfl

end DeflatedInflatedSets

/-! ### 2. Safe Inner Hyper-Rectangles -/

section SafeInnerBox

variable {n : Type*}

/-- Translation of a symmetric hyper-rectangle $\llbracket -r, r \rrbracket$ by a vector $v$
equals $\llbracket v - r, v + r \rrbracket$. -/
theorem singleton_add_symm_hyperRect_eq (v r : n → ℝ) :
    ({v} : Set (n → ℝ)) + hyperRect (-r) r = hyperRect (v - r) (v + r) := by
  ext z; simp only [Set.singleton_add, Set.mem_image, mem_hyperRect_iff]; refine ⟨?_, ?_⟩
  · rintro ⟨u, ⟨hu1, hu2⟩, rfl⟩; refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · have h := hu1 i; simp only [Pi.neg_apply, Pi.sub_apply, Pi.add_apply] at h ⊢; linarith
    · have h := hu2 i; simp only [Pi.add_apply]; linarith
  · rintro ⟨hz1, hz2⟩; refine ⟨z - v, ⟨fun i ↦ ?_, fun i ↦ ?_⟩, add_sub_cancel v z⟩
    · have h := hz1 i; simp only [Pi.sub_apply, Pi.neg_apply] at h ⊢; linarith
    · have h := hz2 i; simp only [Pi.add_apply, Pi.sub_apply] at h ⊢; linarith

/-- Radius of $\llbracket v - r, v + r \rrbracket$ equals $r$. -/
@[simp] theorem hyperRectRadius_sub_add (v r : n → ℝ) :
    hyperRectRadius (v - r) (v + r) = r := by
  ext i; rw [hyperRectRadius_apply, Pi.add_apply, Pi.sub_apply]; ring

/-- Componentwise inner-box radius of $\llbracket a, b \rrbracket$ around $v$. -/
noncomputable def safeInnerBoxRadius (v a b : n → ℝ) : n → ℝ :=
  hyperRectRadius a b - vecAbs (hyperRectCenter a b - v)
theorem safeInnerBoxRadius_def (v a b : n → ℝ) :
    safeInnerBoxRadius v a b = hyperRectRadius a b - vecAbs (hyperRectCenter a b - v) := by rfl
@[simp, grind =] theorem safeInnerBoxRadius_apply (v a b : n → ℝ) (i : n) :
    safeInnerBoxRadius v a b i = hyperRectRadius a b i - |hyperRectCenter a b i - v i| := by
  rw [safeInnerBoxRadius_def, Pi.sub_apply, vecAbs_apply, Pi.sub_apply]

/-- Safe inner hyper-rectangle $\mathcal{H}(v, \llbracket a, b \rrbracket) =
v + \llbracket -r, r \rrbracket$ centered at $v$. -/
noncomputable def safeInnerBox (v a b : n → ℝ) : Set (n → ℝ) :=
  ({v} : Set (n → ℝ)) + hyperRect (-safeInnerBoxRadius v a b) (safeInnerBoxRadius v a b)
theorem safeInnerBox_def (v a b : n → ℝ) :
    safeInnerBox v a b =
      ({v} : Set (n → ℝ)) + hyperRect (-safeInnerBoxRadius v a b) (safeInnerBoxRadius v a b) := by
  rfl
theorem safeInnerBox_eq_hyperRect (v a b : n → ℝ) :
    safeInnerBox v a b =
      hyperRect (v - safeInnerBoxRadius v a b) (v + safeInnerBoxRadius v a b) := by
  rw [safeInnerBox_def, singleton_add_symm_hyperRect_eq]

/-- Non-negativity of `safeInnerBoxRadius` when $v \in \llbracket a, b \rrbracket$. -/
theorem safeInnerBoxRadius_nonneg {v a b : n → ℝ} (hv : v ∈ hyperRect a b) :
    0 ≤ safeInnerBoxRadius v a b := fun i ↦ by
  have hi := mem_hyperRect_iff_abs_sub_center_le_radius.mp hv i
  rw [vecAbs_apply, Pi.sub_apply, abs_sub_comm] at hi
  rw [Pi.zero_apply, safeInnerBoxRadius_apply]; linarith

/-- Self-membership $v \in \mathcal{H}(v, \llbracket a, b \rrbracket)$ for
$v \in \llbracket a, b \rrbracket$. -/
theorem mem_safeInnerBox_self {v a b : n → ℝ} (hv : v ∈ hyperRect a b) :
    v ∈ safeInnerBox v a b := by
  have hr := safeInnerBoxRadius_nonneg hv
  rw [safeInnerBox_eq_hyperRect, mem_hyperRect_iff]
  exact ⟨fun i ↦ by have := hr i; simp only [Pi.sub_apply, Pi.zero_apply] at *; linarith,
    fun i ↦ by have := hr i; simp only [Pi.add_apply, Pi.zero_apply] at *; linarith⟩

/-- Any point $v \in \llbracket a, b \rrbracket$ admits a centered inner hyper-rectangle
$\mathcal{H}(v, \llbracket a, b \rrbracket) \subseteq \llbracket a, b \rrbracket$. -/
theorem safeInnerBox_subset_hyperRect {v a b : n → ℝ} (hv : v ∈ hyperRect a b) :
    safeInnerBox v a b ⊆ hyperRect a b := by
  have hr : 0 ≤ safeInnerBoxRadius v a b := safeInnerBoxRadius_nonneg hv
  have hsing : ({v} : Set (n → ℝ)) = hyperRect v v := by
    ext x; rw [Set.mem_singleton_iff, mem_hyperRect_iff]
    exact ⟨fun h ↦ h ▸ ⟨le_rfl, le_rfl⟩, fun ⟨h1, h2⟩ ↦ le_antisymm h2 h1⟩
  rw [safeInnerBox_def, hsing, hyperRect_add_symm_eq le_rfl hr]
  intro z hz; rw [mem_hyperRect_iff] at hz; rw [mem_hyperRect_iff_abs_sub_center_le_radius]
  intro i; have hz1 := hz.1 i; have hz2 := hz.2 i
  simp only [Pi.sub_apply, Pi.add_apply] at hz1 hz2
  have hzv : |z i - v i| ≤ safeInnerBoxRadius v a b i := abs_le.mpr ⟨by linarith, by linarith⟩
  have htri : |z i - hyperRectCenter a b i| ≤ |z i - v i| + |v i - hyperRectCenter a b i| := by
    simpa only [sub_add_sub_cancel] using abs_add_le (z i - v i) (v i - hyperRectCenter a b i)
  have hcomm : |hyperRectCenter a b i - v i| = |v i - hyperRectCenter a b i| := abs_sub_comm _ _
  rw [vecAbs_apply, Pi.sub_apply]; rw [safeInnerBoxRadius_apply, hcomm] at hzv; linarith

end SafeInnerBox

/-! ### 3. Closest Point and Safe Separating Strips -/

section SafeStrip

variable {n : Type*}

/-- Real signum function $\mathrm{sgn}(u) \in \{-1, 0, 1\}$. -/
noncomputable def realSignum (u : ℝ) : ℝ := if 0 < u then 1 else if u < 0 then -1 else 0
theorem realSignum_def (u : ℝ) :
    realSignum u = if 0 < u then 1 else if u < 0 then -1 else 0 := by rfl

/-- Componentwise closest point in a hyper-rectangle $\llbracket a, b \rrbracket$ under the
$\ell_\infty$ norm. -/
noncomputable def closestPoint (x a b : n → ℝ) : n → ℝ :=
  fun i ↦ if x i ∈ Set.Icc (a i) (b i) then x i
    else hyperRectCenter a b i + hyperRectRadius a b i * realSignum (x i - hyperRectCenter a b i)
theorem closestPoint_def (x a b : n → ℝ) :
    closestPoint x a b = fun i ↦ if x i ∈ Set.Icc (a i) (b i) then x i
      else hyperRectCenter a b i +
        hyperRectRadius a b i * realSignum (x i - hyperRectCenter a b i) := by rfl
@[simp, grind =] theorem closestPoint_apply (x a b : n → ℝ) (i : n) :
    closestPoint x a b i = if x i ∈ Set.Icc (a i) (b i) then x i
      else hyperRectCenter a b i +
        hyperRectRadius a b i * realSignum (x i - hyperRectCenter a b i) := by rfl

/-- For $a \le b$, `closestPoint` equals componentwise clamping $\min(\max(x_i, a_i), b_i)$. -/
theorem closestPoint_eq_clamp {a b : n → ℝ} (hab : a ≤ b) (x : n → ℝ) (i : n) :
    closestPoint x a b i = min (max (x i) (a i)) (b i) := by
  have habi : a i ≤ b i := hab i
  rw [closestPoint_apply]; split_ifs with hmem
  · rw [max_eq_left hmem.1, min_eq_left hmem.2]
  · rw [hyperRectCenter_apply, hyperRectRadius_apply, realSignum_def]
    rcases lt_or_ge (x i) (a i) with hlt | hge
    · rw [max_eq_right hlt.le, min_eq_left habi,
        ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith),
        ite_eq_left_iff.mpr fun h ↦ absurd (by linarith : x i - (a i + b i) / 2 < 0) h]; ring
    · have hgt : b i < x i := lt_of_not_ge fun hle ↦ hmem ⟨hge, hle⟩
      rw [max_eq_left hge, min_eq_right hgt.le,
        ite_eq_left_iff.mpr fun h ↦ absurd (by linarith : 0 < x i - (a i + b i) / 2) h]; ring

/-- The closest point lies in $\llbracket a, b \rrbracket$ whenever $a \le b$. -/
theorem closestPoint_mem_hyperRect {a b : n → ℝ} (hab : a ≤ b) (x : n → ℝ) :
    closestPoint x a b ∈ hyperRect a b := by
  rw [mem_hyperRect_iff]
  exact ⟨fun i ↦ by rw [closestPoint_eq_clamp hab]; exact le_min (le_max_right _ _) (hab i),
    fun i ↦ by rw [closestPoint_eq_clamp hab]; exact min_le_right _ _⟩

/-- Coordinatewise optimality of `closestPoint`: $|x_i - y^*_i| \le |x_i - y_i|$ for all
$y \in \llbracket a, b \rrbracket$. -/
theorem abs_sub_closestPoint_le {a b : n → ℝ} (hab : a ≤ b) (x : n → ℝ) {y : n → ℝ}
    (hy : y ∈ hyperRect a b) (i : n) :
    |x i - closestPoint x a b i| ≤ |x i - y i| := by
  rw [mem_hyperRect_iff] at hy; rw [closestPoint_eq_clamp hab]
  have hy1 : a i ≤ y i := hy.1 i; have hy2 : y i ≤ b i := hy.2 i; have habi : a i ≤ b i := hab i
  rcases lt_or_ge (x i) (a i) with hlt | hge
  · rw [max_eq_right hlt.le, min_eq_left habi, abs_of_neg (by linarith), abs_of_neg (by linarith)]
    linarith
  · rw [max_eq_left hge]; rcases le_or_gt (x i) (b i) with hle | hgt
    · rw [min_eq_left hle, sub_self, abs_zero]; exact abs_nonneg _
    · rw [min_eq_right hgt.le, abs_of_pos (by linarith), abs_of_pos (by linarith)]; linarith

/-- `closestPoint` minimizes the $\ell_\infty$ distance from $x$ to
$\llbracket a, b \rrbracket$. -/
theorem inftyNorm_sub_closestPoint_le [Fintype n] {a b : n → ℝ} (hab : a ≤ b) (x : n → ℝ)
    {y : n → ℝ} (hy : y ∈ hyperRect a b) :
    inftyNorm (x - closestPoint x a b) ≤ inftyNorm (x - y) :=
  (inftyNorm_le_iff (inftyNorm_nonneg _)).mpr fun i ↦
    (abs_sub_closestPoint_le hab x hy i).trans (abs_apply_le_inftyNorm (x - y) i)

/-- Safe half-space strip $\mathcal{S}(x, \llbracket a, b \rrbracket, \alpha)$ along coordinate
$\tilde{i}$. -/
noncomputable def safeStrip [Fintype n] (x a b : n → ℝ) (i_tilde : n) (α : ℝ) : Set (n → ℝ) :=
  {z : n → ℝ | |z i_tilde - x i_tilde| ≤ α * inftyNorm (x - closestPoint x a b)}
theorem safeStrip_def [Fintype n] (x a b : n → ℝ) (i_tilde : n) (α : ℝ) :
    safeStrip x a b i_tilde α =
      {z : n → ℝ | |z i_tilde - x i_tilde| ≤ α * inftyNorm (x - closestPoint x a b)} := by rfl
@[simp, grind =] theorem mem_safeStrip_iff [Fintype n] {x a b : n → ℝ} {i_tilde : n} {α : ℝ}
    {z : n → ℝ} :
    z ∈ safeStrip x a b i_tilde α ↔
      |z i_tilde - x i_tilde| ≤ α * inftyNorm (x - closestPoint x a b) := by rfl

/-- Strict positivity of $\|x - y^*\|_\infty$ for $x \notin \llbracket a, b \rrbracket$ with
$a \le b$. -/
theorem inftyNorm_sub_closestPoint_pos [Fintype n] {x a b : n → ℝ} (hab : a ≤ b)
    (hx : x ∉ hyperRect a b) : 0 < inftyNorm (x - closestPoint x a b) :=
  inftyNorm_pos_iff.mpr (sub_ne_zero.mpr fun heq ↦ hx (heq ▸ closestPoint_mem_hyperRect hab x))

/-- Disjointness of the safe strip $\mathcal{S}(x, \llbracket a, b \rrbracket, \alpha)$ from
$\llbracket a, b \rrbracket$ for $x \notin \llbracket a, b \rrbracket$ and $\alpha \in [0, 1)$. -/
theorem safeStrip_disjoint_hyperRect [Fintype n] {x a b : n → ℝ} (hab : a ≤ b)
    (hx : x ∉ hyperRect a b) {i_tilde : n}
    (hi : |x i_tilde - closestPoint x a b i_tilde| = inftyNorm (x - closestPoint x a b))
    {α : ℝ} (hα : α ∈ Set.Ico 0 1) :
    safeStrip x a b i_tilde α ∩ hyperRect a b = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]; rintro z ⟨hzs, hzr⟩
  set d := inftyNorm (x - closestPoint x a b)
  have hd_pos : 0 < d := inftyNorm_sub_closestPoint_pos hab hx
  have hzs' : |z i_tilde - x i_tilde| < d :=
    lt_of_le_of_lt hzs (by linarith [mul_lt_mul_of_pos_right hα.2 hd_pos])
  have hclamp := closestPoint_eq_clamp hab x i_tilde
  have habi : a i_tilde ≤ b i_tilde := hab i_tilde
  have hc := hyperRectCenter_apply a b i_tilde; have hr := hyperRectRadius_apply a b i_tilde
  have hz_cr := (mem_hyperRect_iff_abs_sub_center_le_radius.mp hzr) i_tilde
  rw [vecAbs_apply, Pi.sub_apply] at hz_cr
  rcases le_or_gt (hyperRectCenter a b i_tilde) (x i_tilde) with hge | hlt
  · have hxb : b i_tilde < x i_tilde := by
      by_contra hle; push Not at hle
      rw [hclamp, max_eq_left (by linarith), min_eq_left hle, sub_self, abs_zero] at hi; linarith
    rw [hclamp, max_eq_left (by linarith), min_eq_right hxb.le, abs_of_pos (by linarith)] at hi
    exact absurd (le_abs_self (z i_tilde - hyperRectCenter a b i_tilde))
      (by linarith [neg_le_abs (z i_tilde - x i_tilde)])
  · have hxa : x i_tilde < a i_tilde := by
      by_contra hge'; push Not at hge'
      rw [hclamp, max_eq_left hge', min_eq_left (by linarith), sub_self, abs_zero] at hi; linarith
    rw [hclamp, max_eq_right hxa.le, min_eq_left habi, abs_of_neg (by linarith)] at hi
    exact absurd (neg_le_abs (z i_tilde - hyperRectCenter a b i_tilde))
      (by linarith [le_abs_self (z i_tilde - x i_tilde)])

end SafeStrip

/-! ### 4. Safe Neighbor Boxes and Safe-Tube RRT Construction -/

section SafeNeighborAndRRT

/-- Canonical coordinate index in $\mathrm{Fin}\,3$ attaining $\|z\|_\infty = \max_k |z_k|$. -/
noncomputable def argMaxCoord3 (z : Fin 3 → ℝ) : Fin 3 :=
  if |z 1| ≤ |z 0| then (if |z 2| ≤ |z 0| then 0 else 2)
  else (if |z 2| ≤ |z 1| then 1 else 2)
theorem argMaxCoord3_def (z : Fin 3 → ℝ) :
    argMaxCoord3 z =
      if |z 1| ≤ |z 0| then (if |z 2| ≤ |z 0| then 0 else 2)
      else (if |z 2| ≤ |z 1| then 1 else 2) := by rfl

private lemma abs_le_abs_argMaxCoord3 (z : Fin 3 → ℝ) (k : Fin 3) :
    |z k| ≤ |z (argMaxCoord3 z)| := by
  rw [argMaxCoord3_def]
  fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> split_ifs <;> linarith

/-- The coordinate selected by `argMaxCoord3` attains the $\ell_\infty$ norm on $\mathbb{R}^3$. -/
theorem abs_argMaxCoord3_eq_inftyNorm (z : Fin 3 → ℝ) :
    |z (argMaxCoord3 z)| = inftyNorm z :=
  le_antisymm (abs_apply_le_inftyNorm z _)
    ((inftyNorm_le_iff (abs_nonneg _)).mpr (abs_le_abs_argMaxCoord3 z))

/-- Canonical safe strip $\mathcal{S}(x, \llbracket a, b \rrbracket, \alpha)$ in
$\mathbb{R}^3$. -/
noncomputable def canonicalSafeStrip (x a b : Fin 3 → ℝ) (α : ℝ) : Set (Fin 3 → ℝ) :=
  safeStrip x a b (argMaxCoord3 (x - closestPoint x a b)) α
theorem canonicalSafeStrip_def (x a b : Fin 3 → ℝ) (α : ℝ) :
    canonicalSafeStrip x a b α =
      safeStrip x a b (argMaxCoord3 (x - closestPoint x a b)) α := by rfl
@[simp, grind =] theorem mem_canonicalSafeStrip_iff {x a b : Fin 3 → ℝ} {α : ℝ}
    {z : Fin 3 → ℝ} :
    z ∈ canonicalSafeStrip x a b α ↔
      |z (argMaxCoord3 (x - closestPoint x a b)) - x (argMaxCoord3 (x - closestPoint x a b))| ≤
        α * inftyNorm (x - closestPoint x a b) := by
  rw [canonicalSafeStrip_def, mem_safeStrip_iff]

/-- Safe hyper-rectangular neighborhood
$\mathfrak{R}(y, \tilde{\mathcal{X}}_{\mathrm{o}}, \tilde{\mathcal{X}}_{\mathrm{u}}, \alpha)$
inside the deflated operating domain and outside all inflated obstacles. -/
noncomputable def safeNeighborBox {Nu : ℕ} (y xotildeL xotildeU : Fin 3 → ℝ)
    (xutildeL xutildeU : Fin Nu → Fin 3 → ℝ) (α : ℝ) : Set (Fin 3 → ℝ) :=
  safeInnerBox y xotildeL xotildeU ∩
    ⋂ i : Fin Nu, canonicalSafeStrip y (xutildeL i) (xutildeU i) α
theorem safeNeighborBox_def {Nu : ℕ} (y xotildeL xotildeU : Fin 3 → ℝ)
    (xutildeL xutildeU : Fin Nu → Fin 3 → ℝ) (α : ℝ) :
    safeNeighborBox y xotildeL xotildeU xutildeL xutildeU α =
      safeInnerBox y xotildeL xotildeU ∩
        ⋂ i : Fin Nu, canonicalSafeStrip y (xutildeL i) (xutildeU i) α := by rfl
@[simp, grind =] theorem mem_safeNeighborBox_iff {Nu : ℕ} {y xotildeL xotildeU : Fin 3 → ℝ}
    {xutildeL xutildeU : Fin Nu → Fin 3 → ℝ} {α : ℝ} {z : Fin 3 → ℝ} :
    z ∈ safeNeighborBox y xotildeL xotildeU xutildeL xutildeU α ↔
      z ∈ safeInnerBox y xotildeL xotildeU ∧
        ∀ i : Fin Nu, z ∈ canonicalSafeStrip y (xutildeL i) (xutildeU i) α := by
  rw [safeNeighborBox_def, Set.mem_inter_iff, Set.mem_iInter]

/-- Every point of `safeNeighborBox` lies in the deflated operating set and avoids all inflated
obstacle hyper-rectangles. -/
theorem safeNeighborBox_subset_safe_diff {Nu : ℕ} {y xotildeL xotildeU : Fin 3 → ℝ}
    {xutildeL xutildeU : Fin Nu → Fin 3 → ℝ} (hxu : ∀ i, xutildeL i ≤ xutildeU i)
    (hy : y ∈ hyperRect xotildeL xotildeU \ ⋃ i, hyperRect (xutildeL i) (xutildeU i))
    {α : ℝ} (hα : α ∈ Set.Ico 0 1) :
    safeNeighborBox y xotildeL xotildeU xutildeL xutildeU α ⊆
      hyperRect xotildeL xotildeU \ ⋃ i, hyperRect (xutildeL i) (xutildeU i) := by
  intro z hz; rw [mem_safeNeighborBox_iff] at hz
  refine ⟨safeInnerBox_subset_hyperRect hy.1 hz.1, ?_⟩
  rw [Set.mem_iUnion]; rintro ⟨i, hzi⟩
  have hyi : y ∉ hyperRect (xutildeL i) (xutildeU i) := fun h ↦ hy.2 (Set.mem_iUnion.mpr ⟨i, h⟩)
  have hmax : |y (argMaxCoord3 (y - closestPoint y (xutildeL i) (xutildeU i))) -
      closestPoint y (xutildeL i) (xutildeU i)
        (argMaxCoord3 (y - closestPoint y (xutildeL i) (xutildeU i)))| =
      inftyNorm (y - closestPoint y (xutildeL i) (xutildeU i)) := by
    simpa only [Pi.sub_apply] using
      abs_argMaxCoord3_eq_inftyNorm (y - closestPoint y (xutildeL i) (xutildeU i))
  have hdisj := safeStrip_disjoint_hyperRect (hxu i) hyi hmax hα
  have hmem : z ∈ safeStrip y (xutildeL i) (xutildeU i)
      (argMaxCoord3 (y - closestPoint y (xutildeL i) (xutildeU i))) α ∩
        hyperRect (xutildeL i) (xutildeU i) := ⟨hz.2 i, hzi⟩
  rwa [hdisj] at hmem

/-- Exact symmetric radius vector of `safeNeighborBox` centered at $y$. -/
noncomputable def safeNeighborRadius {Nu : ℕ} (y xotildeL xotildeU : Fin 3 → ℝ)
    (xutildeL xutildeU : Fin Nu → Fin 3 → ℝ) (α : ℝ) : Fin 3 → ℝ :=
  fun k ↦
    (insert (safeInnerBoxRadius y xotildeL xotildeU k)
      ((Finset.univ.filter fun i : Fin Nu ↦
          argMaxCoord3 (y - closestPoint y (xutildeL i) (xutildeU i)) = k).image
        fun i ↦ α * inftyNorm (y - closestPoint y (xutildeL i) (xutildeU i)))).inf'
      (Finset.insert_nonempty _ _) id
theorem safeNeighborRadius_def {Nu : ℕ} (y xotildeL xotildeU : Fin 3 → ℝ)
    (xutildeL xutildeU : Fin Nu → Fin 3 → ℝ) (α : ℝ) :
    safeNeighborRadius y xotildeL xotildeU xutildeL xutildeU α =
      fun k ↦
        (insert (safeInnerBoxRadius y xotildeL xotildeU k)
          ((Finset.univ.filter fun i : Fin Nu ↦
              argMaxCoord3 (y - closestPoint y (xutildeL i) (xutildeU i)) = k).image
            fun i ↦ α * inftyNorm (y - closestPoint y (xutildeL i) (xutildeU i)))).inf'
          (Finset.insert_nonempty _ _) id := by rfl

private lemma le_safeNeighborRadius_iff {Nu : ℕ} {y xotildeL xotildeU : Fin 3 → ℝ}
    {xutildeL xutildeU : Fin Nu → Fin 3 → ℝ} {α u : ℝ} {k : Fin 3} :
    u ≤ safeNeighborRadius y xotildeL xotildeU xutildeL xutildeU α k ↔
      u ≤ safeInnerBoxRadius y xotildeL xotildeU k ∧
        ∀ i : Fin Nu, argMaxCoord3 (y - closestPoint y (xutildeL i) (xutildeU i)) = k →
          u ≤ α * inftyNorm (y - closestPoint y (xutildeL i) (xutildeU i)) := by
  rw [safeNeighborRadius_def]
  simp only [Finset.le_inf'_iff, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and, id_eq]
  exact ⟨fun h ↦ ⟨h _ (Or.inl rfl), fun i hik ↦ h _ (Or.inr ⟨i, hik, rfl⟩)⟩,
    fun ⟨h0, hi⟩ _ h ↦ h.elim (fun hr ↦ hr ▸ h0) fun ⟨i, hik, hr⟩ ↦ hr ▸ hi i hik⟩

/-- Exact hyper-rectangle representation of `safeNeighborBox`. -/
theorem safeNeighborBox_eq_hyperRect {Nu : ℕ} (y xotildeL xotildeU : Fin 3 → ℝ)
    (xutildeL xutildeU : Fin Nu → Fin 3 → ℝ) (α : ℝ) :
    safeNeighborBox y xotildeL xotildeU xutildeL xutildeU α =
      hyperRect (y - safeNeighborRadius y xotildeL xotildeU xutildeL xutildeU α)
        (y + safeNeighborRadius y xotildeL xotildeU xutildeL xutildeU α) := by
  have hbox_iff : ∀ (r z : Fin 3 → ℝ),
      z ∈ hyperRect (y - r) (y + r) ↔ ∀ k : Fin 3, |z k - y k| ≤ r k := by
    intro r z; rw [mem_hyperRect_iff, Pi.le_def, Pi.le_def, ← forall_and]
    refine forall_congr' fun k ↦ ?_; rw [abs_le, Pi.sub_apply, Pi.add_apply]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  ext z; rw [mem_safeNeighborBox_iff, safeInnerBox_eq_hyperRect, hbox_iff, hbox_iff]
  simp only [le_safeNeighborRadius_iff, forall_and, mem_canonicalSafeStrip_iff]
  exact and_congr_right' ⟨fun h _ i hik ↦ hik ▸ h i, fun h i ↦ h _ i rfl⟩

/-- Minkowski-sum representation $y + \llbracket -r, r \rrbracket$ of `safeNeighborBox`. -/
theorem safeNeighborBox_eq_singleton_add {Nu : ℕ} (y xotildeL xotildeU : Fin 3 → ℝ)
    (xutildeL xutildeU : Fin Nu → Fin 3 → ℝ) (α : ℝ) :
    safeNeighborBox y xotildeL xotildeU xutildeL xutildeU α =
      ({y} : Set (Fin 3 → ℝ)) +
        hyperRect (-safeNeighborRadius y xotildeL xotildeU xutildeL xutildeU α)
          (safeNeighborRadius y xotildeL xotildeU xutildeL xutildeU α) := by
  rw [safeNeighborBox_eq_hyperRect, singleton_add_symm_hyperRect_eq]

/-- Non-negativity of `safeNeighborRadius` when $y \in \tilde{\mathcal{X}}_{\mathrm{o}}$ and
$\alpha \ge 0$. -/
theorem safeNeighborRadius_nonneg {Nu : ℕ} {y xotildeL xotildeU : Fin 3 → ℝ}
    (hy : y ∈ hyperRect xotildeL xotildeU) (xutildeL xutildeU : Fin Nu → Fin 3 → ℝ)
    {α : ℝ} (hα : 0 ≤ α) :
    0 ≤ safeNeighborRadius y xotildeL xotildeU xutildeL xutildeU α := fun k ↦ by
  rw [Pi.zero_apply, le_safeNeighborRadius_iff]
  exact ⟨safeInnerBoxRadius_nonneg hy k, fun _ _ ↦ mul_nonneg hα (inftyNorm_nonneg _)⟩

/-- Self-membership $y \in \mathfrak{R}(y, \tilde{\mathcal{X}}_{\mathrm{o}},
\tilde{\mathcal{X}}_{\mathrm{u}}, \alpha)$ for $y \in \tilde{\mathcal{X}}_{\mathrm{o}}$ and
$\alpha \ge 0$. -/
theorem mem_safeNeighborBox_self {Nu : ℕ} {y xotildeL xotildeU : Fin 3 → ℝ}
    (hy : y ∈ hyperRect xotildeL xotildeU) (xutildeL xutildeU : Fin Nu → Fin 3 → ℝ)
    {α : ℝ} (hα : 0 ≤ α) :
    y ∈ safeNeighborBox y xotildeL xotildeU xutildeL xutildeU α := by
  have hr := safeNeighborRadius_nonneg hy xutildeL xutildeU hα
  rw [safeNeighborBox_eq_hyperRect, mem_hyperRect_iff]
  exact ⟨fun k ↦ by have := hr k; simp only [Pi.sub_apply, Pi.zero_apply] at *; linarith,
    fun k ↦ by have := hr k; simp only [Pi.add_apply, Pi.zero_apply] at *; linarith⟩

/-- $\ell_\infty$ distance from a sample $x_s$ to `safeNeighborBox` of vertex $v$. -/
noncomputable def rrtVertexDist {Nu : ℕ} (xotildeL xotildeU : Fin 3 → ℝ)
    (xutildeL xutildeU : Fin Nu → Fin 3 → ℝ) (α : ℝ) (xs v : Fin 3 → ℝ) : ℝ :=
  let r := safeNeighborRadius v xotildeL xotildeU xutildeL xutildeU α
  inftyNorm (xs - closestPoint xs (v - r) (v + r))
theorem rrtVertexDist_def {Nu : ℕ} (xotildeL xotildeU : Fin 3 → ℝ)
    (xutildeL xutildeU : Fin Nu → Fin 3 → ℝ) (α : ℝ) (xs v : Fin 3 → ℝ) :
    rrtVertexDist xotildeL xotildeU xutildeL xutildeU α xs v =
      let r := safeNeighborRadius v xotildeL xotildeU xutildeL xutildeU α
      inftyNorm (xs - closestPoint xs (v - r) (v + r)) := by rfl

/-- Nearest-vertex selection in the RRT vertex list minimizing `rrtVertexDist`. -/
noncomputable def rrtNearestVertex {Nu : ℕ} (xotildeL xotildeU : Fin 3 → ℝ)
    (xutildeL xutildeU : Fin Nu → Fin 3 → ℝ) (α : ℝ) (p0 : Fin 3 → ℝ)
    (verts : List (Fin 3 → ℝ)) (xs : Fin 3 → ℝ) : Fin 3 → ℝ :=
  match verts with
  | [] => p0
  | v0 :: rest =>
    rest.foldl (fun best v ↦
      if rrtVertexDist xotildeL xotildeU xutildeL xutildeU α xs v <
          rrtVertexDist xotildeL xotildeU xutildeL xutildeU α xs best
      then v else best) v0
theorem rrtNearestVertex_def {Nu : ℕ} (xotildeL xotildeU : Fin 3 → ℝ)
    (xutildeL xutildeU : Fin Nu → Fin 3 → ℝ) (α : ℝ) (p0 : Fin 3 → ℝ)
    (verts : List (Fin 3 → ℝ)) (xs : Fin 3 → ℝ) :
    rrtNearestVertex xotildeL xotildeU xutildeL xutildeU α p0 verts xs =
      match verts with
      | [] => p0
      | v0 :: rest =>
        rest.foldl (fun best v ↦
          if rrtVertexDist xotildeL xotildeU xutildeL xutildeU α xs v <
              rrtVertexDist xotildeL xotildeU xutildeL xutildeU α xs best
          then v else best) v0 := by rfl

private lemma foldl_nearest_mem_and_le (d : (Fin 3 → ℝ) → ℝ) :
    ∀ (rest : List (Fin 3 → ℝ)) (acc : Fin 3 → ℝ),
      let res := rest.foldl (fun best v ↦ if d v < d best then v else best) acc
      (res = acc ∨ res ∈ rest) ∧ d res ≤ d acc ∧ ∀ v ∈ rest, d res ≤ d v
  | [], acc => ⟨Or.inl rfl, le_rfl, fun _ h ↦ absurd h List.not_mem_nil⟩
  | v :: tl, acc => by
    intro res; set next := if d v < d acc then v else acc
    have hrec := foldl_nearest_mem_and_le d tl next
    change (let r := tl.foldl (fun best u ↦ if d u < d best then u else best) next;
      (r = acc ∨ r ∈ v :: tl) ∧ d r ≤ d acc ∧ ∀ u ∈ v :: tl, d r ≤ d u)
    have hn1 : d next ≤ d acc := by dsimp [next]; split_ifs with h <;> [exact h.le; exact le_rfl]
    have hn2 : d next ≤ d v := by
      dsimp [next]; split_ifs with h <;> [exact le_rfl; exact le_of_not_gt h]
    refine ⟨?_, hrec.2.1.trans hn1, fun u hu ↦ ?_⟩
    · rcases hrec.1 with heq | hmem
      · rw [heq]; dsimp [next]; split_ifs <;> [exact Or.inr List.mem_cons_self; exact Or.inl rfl]
      · exact Or.inr (List.mem_cons_of_mem v hmem)
    · rcases List.mem_cons.mp hu with rfl | hutl
      · exact hrec.2.1.trans hn2
      · exact hrec.2.2 u hutl

/-- `rrtNearestVertex` returns a member of any nonempty vertex list and minimizes
`rrtVertexDist`. -/
theorem rrtNearestVertex_mem_and_le {Nu : ℕ} (xotildeL xotildeU : Fin 3 → ℝ)
    (xutildeL xutildeU : Fin Nu → Fin 3 → ℝ) (α : ℝ) (p0 : Fin 3 → ℝ)
    {verts : List (Fin 3 → ℝ)} (hverts : verts ≠ []) (xs : Fin 3 → ℝ) :
    let vNear := rrtNearestVertex xotildeL xotildeU xutildeL xutildeU α p0 verts xs
    vNear ∈ verts ∧
      ∀ v ∈ verts, rrtVertexDist xotildeL xotildeU xutildeL xutildeU α xs vNear ≤
        rrtVertexDist xotildeL xotildeU xutildeL xutildeU α xs v := by
  cases verts with
  | nil => exact absurd rfl hverts
  | cons v0 rest =>
    have h := foldl_nearest_mem_and_le
      (rrtVertexDist xotildeL xotildeU xutildeL xutildeU α xs) rest v0
    dsimp only; rw [rrtNearestVertex_def]; dsimp only
    refine ⟨?_, fun v hv ↦ ?_⟩
    · rcases h.1 with heq | hmem
      · rw [heq]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem v0 hmem
    · rcases List.mem_cons.mp hv with rfl | hrest
      · exact h.2.1
      · exact h.2.2 v hrest

/-- Single RRT extension step returning `(xNear, xNew)`. -/
noncomputable def rrtExtendVertex {Nu : ℕ} (xotildeL xotildeU : Fin 3 → ℝ)
    (xutildeL xutildeU : Fin Nu → Fin 3 → ℝ) (α : ℝ) (p0 : Fin 3 → ℝ)
    (verts : List (Fin 3 → ℝ)) (xs : Fin 3 → ℝ) : (Fin 3 → ℝ) × (Fin 3 → ℝ) :=
  let xNear := rrtNearestVertex xotildeL xotildeU xutildeL xutildeU α p0 verts xs
  let rNear := safeNeighborRadius xNear xotildeL xotildeU xutildeL xutildeU α
  (xNear, closestPoint xs (xNear - rNear) (xNear + rNear))
theorem rrtExtendVertex_def {Nu : ℕ} (xotildeL xotildeU : Fin 3 → ℝ)
    (xutildeL xutildeU : Fin Nu → Fin 3 → ℝ) (α : ℝ) (p0 : Fin 3 → ℝ)
    (verts : List (Fin 3 → ℝ)) (xs : Fin 3 → ℝ) :
    rrtExtendVertex xotildeL xotildeU xutildeL xutildeU α p0 verts xs =
      let xNear := rrtNearestVertex xotildeL xotildeU xutildeL xutildeU α p0 verts xs
      let rNear := safeNeighborRadius xNear xotildeL xotildeU xutildeL xutildeU α
      (xNear, closestPoint xs (xNear - rNear) (xNear + rNear)) := by rfl

/-- Safety of one RRT extension step: `xNear ∈ verts`, `xNew ∈ safeNeighborBox xNear`, and
`xNew` stays inside $\tilde{\mathcal{X}}_{\mathrm{o}} \setminus
\tilde{\mathcal{X}}_{\mathrm{u}}$. -/
theorem rrtExtendVertex_mem_safe {Nu : ℕ} {xotildeL xotildeU : Fin 3 → ℝ}
    {xutildeL xutildeU : Fin Nu → Fin 3 → ℝ} (hxu : ∀ i, xutildeL i ≤ xutildeU i)
    {α : ℝ} (hα : α ∈ Set.Ico 0 1) (p0 : Fin 3 → ℝ) {verts : List (Fin 3 → ℝ)}
    (hverts : verts ≠ [])
    (hsafe : ∀ v ∈ verts,
      v ∈ hyperRect xotildeL xotildeU \ ⋃ i, hyperRect (xutildeL i) (xutildeU i))
    (xs : Fin 3 → ℝ) :
    let step := rrtExtendVertex xotildeL xotildeU xutildeL xutildeU α p0 verts xs
    step.1 ∈ verts ∧
      step.2 ∈ safeNeighborBox step.1 xotildeL xotildeU xutildeL xutildeU α ∧
      step.2 ∈ hyperRect xotildeL xotildeU \ ⋃ i, hyperRect (xutildeL i) (xutildeU i) := by
  intro step
  have hnear_mem : step.1 ∈ verts :=
    (rrtNearestVertex_mem_and_le xotildeL xotildeU xutildeL xutildeU α p0 hverts xs).1
  have hnear_safe := hsafe step.1 hnear_mem
  set rNear := safeNeighborRadius step.1 xotildeL xotildeU xutildeL xutildeU α
  have hr : 0 ≤ rNear := safeNeighborRadius_nonneg hnear_safe.1 xutildeL xutildeU hα.1
  have hab : step.1 - rNear ≤ step.1 + rNear := fun k ↦ by
    have := hr k; simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply] at *; linarith
  have hmem_box : step.2 ∈ safeNeighborBox step.1 xotildeL xotildeU xutildeL xutildeU α := by
    rw [safeNeighborBox_eq_hyperRect]; exact closestPoint_mem_hyperRect hab xs
  exact ⟨hnear_mem, hmem_box, safeNeighborBox_subset_safe_diff hxu hnear_safe hα hmem_box⟩

/-- Tail-recursive bounded-step RRT loop with early stop upon reaching `XtildeT`. -/
noncomputable def rrtLoop {Nu : ℕ} (xotildeL xotildeU : Fin 3 → ℝ)
    (xutildeL xutildeU : Fin Nu → Fin 3 → ℝ) (XtildeT : Set (Fin 3 → ℝ)) (α : ℝ)
    (p0 : Fin 3 → ℝ) (samples : ℕ → Fin 3 → ℝ) :
    ℕ → ℕ → List (Fin 3 → ℝ) → List ((Fin 3 → ℝ) × (Fin 3 → ℝ)) →
      List (Fin 3 → ℝ) × List ((Fin 3 → ℝ) × (Fin 3 → ℝ))
  | 0, _, verts, edges => (verts, edges)
  | rem + 1, idx, verts, edges =>
    let step := rrtExtendVertex xotildeL xotildeU xutildeL xutildeU α p0 verts (samples idx)
    have := Classical.propDecidable (step.2 ∈ XtildeT)
    if step.2 ∈ XtildeT then (verts ++ [step.2], edges ++ [step])
    else rrtLoop xotildeL xotildeU xutildeL xutildeU XtildeT α p0 samples rem (idx + 1)
      (verts ++ [step.2]) (edges ++ [step])

theorem rrtLoop_succ_of_mem {Nu : ℕ} (xotildeL xotildeU : Fin 3 → ℝ)
    (xutildeL xutildeU : Fin Nu → Fin 3 → ℝ) (XtildeT : Set (Fin 3 → ℝ)) (α : ℝ)
    (p0 : Fin 3 → ℝ) (samples : ℕ → Fin 3 → ℝ)
    (rem idx : ℕ) (verts : List (Fin 3 → ℝ)) (edges : List ((Fin 3 → ℝ) × (Fin 3 → ℝ)))
    (h : (rrtExtendVertex xotildeL xotildeU xutildeL xutildeU α p0 verts
      (samples idx)).2 ∈ XtildeT) :
    rrtLoop xotildeL xotildeU xutildeL xutildeU XtildeT α p0 samples (rem + 1) idx verts edges =
      let step := rrtExtendVertex xotildeL xotildeU xutildeL xutildeU α p0 verts (samples idx)
      (verts ++ [step.2], edges ++ [step]) := by
  classical
  simp [rrtLoop, h]

theorem rrtLoop_succ_of_notMem {Nu : ℕ} (xotildeL xotildeU : Fin 3 → ℝ)
    (xutildeL xutildeU : Fin Nu → Fin 3 → ℝ) (XtildeT : Set (Fin 3 → ℝ)) (α : ℝ)
    (p0 : Fin 3 → ℝ) (samples : ℕ → Fin 3 → ℝ)
    (rem idx : ℕ) (verts : List (Fin 3 → ℝ)) (edges : List ((Fin 3 → ℝ) × (Fin 3 → ℝ)))
    (h : (rrtExtendVertex xotildeL xotildeU xutildeL xutildeU α p0 verts
      (samples idx)).2 ∉ XtildeT) :
    rrtLoop xotildeL xotildeU xutildeL xutildeU XtildeT α p0 samples (rem + 1) idx verts edges =
      let step := rrtExtendVertex xotildeL xotildeU xutildeL xutildeU α p0 verts (samples idx)
      rrtLoop xotildeL xotildeU xutildeL xutildeU XtildeT α p0 samples rem (idx + 1)
        (verts ++ [step.2]) (edges ++ [step]) := by
  classical
  simp [rrtLoop, h]

/-- Bounded-iteration RRT construction starting from `([p0], [])`. -/
noncomputable def rrtRun {Nu : ℕ} (xotildeL xotildeU : Fin 3 → ℝ)
    (xutildeL xutildeU : Fin Nu → Fin 3 → ℝ) (XtildeT : Set (Fin 3 → ℝ)) (α : ℝ)
    (p0 : Fin 3 → ℝ) (Nv : ℕ) (samples : ℕ → Fin 3 → ℝ) :
    List (Fin 3 → ℝ) × List ((Fin 3 → ℝ) × (Fin 3 → ℝ)) :=
  rrtLoop xotildeL xotildeU xutildeL xutildeU XtildeT α p0 samples Nv 0 [p0] []
theorem rrtRun_def {Nu : ℕ} (xotildeL xotildeU : Fin 3 → ℝ)
    (xutildeL xutildeU : Fin Nu → Fin 3 → ℝ) (XtildeT : Set (Fin 3 → ℝ)) (α : ℝ)
    (p0 : Fin 3 → ℝ) (Nv : ℕ) (samples : ℕ → Fin 3 → ℝ) :
    rrtRun xotildeL xotildeU xutildeL xutildeU XtildeT α p0 Nv samples =
      rrtLoop xotildeL xotildeU xutildeL xutildeU XtildeT α p0 samples Nv 0 [p0] [] := by rfl

private lemma rrtLoop_invariant {Nu : ℕ} {xotildeL xotildeU : Fin 3 → ℝ}
    {xutildeL xutildeU : Fin Nu → Fin 3 → ℝ} (hxu : ∀ i, xutildeL i ≤ xutildeU i)
    (XtildeT : Set (Fin 3 → ℝ)) {α : ℝ} (hα : α ∈ Set.Ico 0 1) (p0 : Fin 3 → ℝ)
    (samples : ℕ → Fin 3 → ℝ) :
    ∀ (rem idx : ℕ) (verts : List (Fin 3 → ℝ)) (edges : List ((Fin 3 → ℝ) × (Fin 3 → ℝ))),
      verts ≠ [] →
      (∀ v ∈ verts,
        v ∈ hyperRect xotildeL xotildeU \ ⋃ i, hyperRect (xutildeL i) (xutildeU i)) →
      (∀ e ∈ edges, e.1 ∈ verts ∧ e.2 ∈ verts ∧
        e.2 ∈ safeNeighborBox e.1 xotildeL xotildeU xutildeL xutildeU α) →
      let out := rrtLoop xotildeL xotildeU xutildeL xutildeU XtildeT α p0 samples rem idx
        verts edges
      (∀ v ∈ verts, v ∈ out.1) ∧
      (∀ v ∈ out.1,
        v ∈ hyperRect xotildeL xotildeU \ ⋃ i, hyperRect (xutildeL i) (xutildeU i)) ∧
      (∀ e ∈ out.2, e.1 ∈ out.1 ∧ e.2 ∈ out.1 ∧
        e.2 ∈ safeNeighborBox e.1 xotildeL xotildeU xutildeL xutildeU α)
  | 0, _, verts, edges, _, hsafe, hedges => ⟨fun _ hv ↦ hv, hsafe, hedges⟩
  | rem + 1, idx, verts, edges, hne, hsafe, hedges => by
    classical
    have hstep := rrtExtendVertex_mem_safe hxu hα p0 hne hsafe (samples idx)
    set step := rrtExtendVertex xotildeL xotildeU xutildeL xutildeU α p0 verts (samples idx)
    set verts' := verts ++ [step.2]; set edges' := edges ++ [step]
    have hne' : verts' ≠ [] := List.append_ne_nil_of_left_ne_nil hne [step.2]
    have hsafe' : ∀ v ∈ verts',
        v ∈ hyperRect xotildeL xotildeU \ ⋃ i, hyperRect (xutildeL i) (xutildeU i) := by
      intro v hv; rcases List.mem_append.mp hv with hv0 | hnew
      · exact hsafe v hv0
      · rw [List.mem_singleton] at hnew; exact hnew ▸ hstep.2.2
    have hedges' : ∀ e ∈ edges', e.1 ∈ verts' ∧ e.2 ∈ verts' ∧
        e.2 ∈ safeNeighborBox e.1 xotildeL xotildeU xutildeL xutildeU α := by
      intro e he; rcases List.mem_append.mp he with he0 | hnew
      · obtain ⟨h1, h2, h3⟩ := hedges e he0
        exact ⟨List.mem_append_left _ h1, List.mem_append_left _ h2, h3⟩
      · rw [List.mem_singleton] at hnew; subst hnew
        exact ⟨List.mem_append_left _ hstep.1, List.mem_append_right _ (by simp), hstep.2.1⟩
    simp only [rrtLoop]; split_ifs
    · exact ⟨fun _ hv ↦ List.mem_append_left _ hv, hsafe', hedges'⟩
    · have hrec := rrtLoop_invariant hxu XtildeT hα p0 samples rem (idx + 1)
        verts' edges' hne' hsafe' hedges'
      exact ⟨fun v hv ↦ hrec.1 v (List.mem_append_left _ hv), hrec.2.1, hrec.2.2⟩

/-- Global vertex and edge safety invariant of `rrtRun`. -/
theorem rrtRun_mem_safe {Nu : ℕ} {xotildeL xotildeU : Fin 3 → ℝ}
    {xutildeL xutildeU : Fin Nu → Fin 3 → ℝ} (hxu : ∀ i, xutildeL i ≤ xutildeU i)
    (XtildeT : Set (Fin 3 → ℝ)) {α : ℝ} (hα : α ∈ Set.Ico 0 1) {p0 : Fin 3 → ℝ}
    (hp0 : p0 ∈ hyperRect xotildeL xotildeU \ ⋃ i, hyperRect (xutildeL i) (xutildeU i))
    (Nv : ℕ) (samples : ℕ → Fin 3 → ℝ) :
    let tree := rrtRun xotildeL xotildeU xutildeL xutildeU XtildeT α p0 Nv samples
    p0 ∈ tree.1 ∧
      (∀ v ∈ tree.1,
        v ∈ hyperRect xotildeL xotildeU \ ⋃ i, hyperRect (xutildeL i) (xutildeU i)) ∧
      (∀ e ∈ tree.2, e.1 ∈ tree.1 ∧ e.2 ∈ tree.1 ∧
        e.2 ∈ safeNeighborBox e.1 xotildeL xotildeU xutildeL xutildeU α) := by
  have h := rrtLoop_invariant hxu XtildeT hα p0 samples Nv 0 [p0] []
    (List.cons_ne_nil _ _) (fun v hv ↦ (List.mem_singleton.mp hv) ▸ hp0)
    (fun _ he ↦ absurd he List.not_mem_nil)
  exact ⟨h.1 p0 (by simp), h.2.1, h.2.2⟩

/-- Safe-tube vector radii assigned to waypoints $\mathtt{p}_0, \ldots, \mathtt{p}_{N_s}$. -/
noncomputable def safeTubeRadii {Nu : ℕ} (xotildeL xotildeU : Fin 3 → ℝ)
    (xutildeL xutildeU : Fin Nu → Fin 3 → ℝ) (xttildeL xttildeU : Fin 3 → ℝ) (α : ℝ)
    (Ns : ℕ) (wp : ℕ → Fin 3 → ℝ) (i : ℕ) : Fin 3 → ℝ :=
  if i < Ns then safeNeighborRadius (wp i) xotildeL xotildeU xutildeL xutildeU α
  else safeInnerBoxRadius (wp Ns) xttildeL xttildeU
theorem safeTubeRadii_def {Nu : ℕ} (xotildeL xotildeU : Fin 3 → ℝ)
    (xutildeL xutildeU : Fin Nu → Fin 3 → ℝ) (xttildeL xttildeU : Fin 3 → ℝ) (α : ℝ)
    (Ns : ℕ) (wp : ℕ → Fin 3 → ℝ) (i : ℕ) :
    safeTubeRadii xotildeL xotildeU xutildeL xutildeU xttildeL xttildeU α Ns wp i =
      if i < Ns then safeNeighborRadius (wp i) xotildeL xotildeU xutildeL xutildeU α
      else safeInnerBoxRadius (wp Ns) xttildeL xttildeU := by rfl

/-- Any path extracted from `rrtRun` from $p_0$ to a target hyper-rectangle produces waypoints and
radii `safeTubeRadii` satisfying `safeTubeWaypoints`. -/
theorem rrtRun_safe_path {Nu : ℕ} {xotildeL xotildeU : Fin 3 → ℝ}
    {xutildeL xutildeU : Fin Nu → Fin 3 → ℝ} (hxu : ∀ i, xutildeL i ≤ xutildeU i)
    {xttildeL xttildeU : Fin 3 → ℝ} {α : ℝ} (hα : α ∈ Set.Ico 0 1) {p0 : Fin 3 → ℝ}
    (hp0 : p0 ∈ hyperRect xotildeL xotildeU \ ⋃ i, hyperRect (xutildeL i) (xutildeU i))
    (Nv Ns : ℕ) (samples : ℕ → Fin 3 → ℝ) (wp : ℕ → Fin 3 → ℝ) (hwp0 : wp 0 = p0)
    (hedges : ∀ i < Ns,
      (wp i, wp (i + 1)) ∈
        (rrtRun xotildeL xotildeU xutildeL xutildeU (hyperRect xttildeL xttildeU) α p0 Nv
          samples).2)
    (htarget : wp Ns ∈ hyperRect xttildeL xttildeU) :
    safeTubeWaypoints p0 (hyperRect xotildeL xotildeU)
      (⋃ i, hyperRect (xutildeL i) (xutildeU i)) (hyperRect xttildeL xttildeU) Ns wp
      (safeTubeRadii xotildeL xotildeU xutildeL xutildeU xttildeL xttildeU α Ns wp) := by
  have htree := rrtRun_mem_safe hxu (hyperRect xttildeL xttildeU) hα hp0 Nv samples
  have hwp_safe : ∀ i < Ns,
      wp i ∈ hyperRect xotildeL xotildeU \ ⋃ k, hyperRect (xutildeL k) (xutildeU k) :=
    fun i hi ↦ htree.2.1 (wp i) (htree.2.2 _ (hedges i hi)).1
  rw [safeTubeWaypoints_iff]; refine ⟨hwp0, ?_, ?_, ?_, ?_⟩
  · intro i hi; rw [safeTubeRadii_def]; split_ifs with hlt
    · exact safeNeighborRadius_nonneg (hwp_safe i hlt).1 xutildeL xutildeU hα.1
    · exact safeInnerBoxRadius_nonneg htarget
  · intro i hi; rw [safeTubeRadii_def, ite_eq_left_iff.mpr fun h ↦ absurd hi h,
      ← safeNeighborBox_eq_singleton_add]
    exact (htree.2.2 _ (hedges i hi)).2.2
  · intro i hi; rw [safeTubeRadii_def, ite_eq_left_iff.mpr fun h ↦ absurd hi h,
      ← safeNeighborBox_eq_singleton_add]
    exact safeNeighborBox_subset_safe_diff hxu (hwp_safe i hi) hα
  · rw [safeTubeRadii_def, ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl Ns),
      ← safeInnerBox_def]
    exact safeInnerBox_subset_hyperRect htarget

end SafeNeighborAndRRT

/-! ### 5. Piecewise Bézier Curve, Constraints, and Trajectory Synthesis -/

section PiecewiseBezier

/-- Cumulative knot times $t_k = \sum_{i=0}^{k-1} \delta_i$. -/
def knotTime (δ : ℕ → ℝ) (k : ℕ) : ℝ := ∑ i ∈ Finset.range k, δ i
theorem knotTime_def (δ : ℕ → ℝ) (k : ℕ) : knotTime δ k = ∑ i ∈ Finset.range k, δ i := by rfl
@[simp] theorem knotTime_zero (δ : ℕ → ℝ) : knotTime δ 0 = 0 := by simp [knotTime_def]
@[simp] theorem knotTime_succ (δ : ℕ → ℝ) (k : ℕ) :
    knotTime δ (k + 1) = knotTime δ k + δ k := by
  rw [knotTime_def, Finset.sum_range_succ, ← knotTime_def]

/-- Strict monotonicity of `knotTime` when segment durations are positive. -/
theorem knotTime_strictMonoOn {Ns : ℕ} {δ : ℕ → ℝ} (hδ : ∀ i < Ns, 0 < δ i)
    {i j : ℕ} (hij : i < j) (hj : j ≤ Ns) : knotTime δ i < knotTime δ j := by
  induction j with
  | zero => omega
  | succ m ih =>
    rw [knotTime_succ]; have hm : m < Ns := Nat.lt_of_succ_le hj; have hpos := hδ m hm
    rcases Nat.lt_succ_iff_lt_or_eq.mp hij with hlt | rfl <;> [linarith [ih hlt hm.le]; linarith]

/-- Monotonicity of `knotTime` when segment durations are positive. -/
theorem knotTime_monoOn {Ns : ℕ} {δ : ℕ → ℝ} (hδ : ∀ i < Ns, 0 < δ i)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ Ns) : knotTime δ i ≤ knotTime δ j :=
  (eq_or_lt_of_le hij).elim (fun h ↦ h ▸ le_rfl) fun hlt ↦ (knotTime_strictMonoOn hδ hlt hj).le

/-- Positivity of the total horizon $T = t_{N_s}$ for $N_s \ge 1$ and positive durations. -/
theorem knotTime_pos {Ns : ℕ} (hNs : 1 ≤ Ns) {δ : ℕ → ℝ} (hδ : ∀ i < Ns, 0 < δ i) :
    0 < knotTime δ Ns := by
  simpa only [knotTime_zero] using knotTime_strictMonoOn hδ hNs le_rfl

/-- Active segment index in $\{0, \ldots, N_s - 1\}$ at time $t$, counting interior knots
$t_k < t$. -/
noncomputable def segmentIndex (Ns : ℕ) (δ : ℕ → ℝ) (t : ℝ) : ℕ :=
  ((Finset.Ico 1 Ns).filter fun k ↦ knotTime δ k < t).card
theorem segmentIndex_def (Ns : ℕ) (δ : ℕ → ℝ) (t : ℝ) :
    segmentIndex Ns δ t = ((Finset.Ico 1 Ns).filter fun k ↦ knotTime δ k < t).card := by rfl

private lemma segmentIndex_eq_of_mem_Ioc {Ns : ℕ} {δ : ℕ → ℝ} (hδ : ∀ i < Ns, 0 < δ i)
    {i : ℕ} (hi : i < Ns) {t : ℝ} (ht : t ∈ Set.Ioc (knotTime δ i) (knotTime δ (i + 1))) :
    segmentIndex Ns δ t = i := by
  rw [segmentIndex_def]
  have hfilt : ((Finset.Ico 1 Ns).filter fun k ↦ knotTime δ k < t) = Finset.Ico 1 (i + 1) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_Ico]; constructor
    · rintro ⟨⟨hk1, hkNs⟩, hkt⟩; refine ⟨hk1, ?_⟩
      by_contra hge
      linarith [ht.2, knotTime_monoOn hδ (show i + 1 ≤ k by omega) hkNs.le]
    · rintro ⟨hk1, hki⟩
      exact ⟨⟨hk1, by omega⟩,
        by linarith [ht.1, knotTime_monoOn hδ (Nat.lt_succ_iff.mp hki) hi.le]⟩
  rw [hfilt, Nat.card_Ico]; omega

private lemma segmentIndex_eq_zero_of_le {Ns : ℕ} {δ : ℕ → ℝ} (hδ : ∀ i < Ns, 0 < δ i)
    {t : ℝ} (ht : t ≤ knotTime δ 1) : segmentIndex Ns δ t = 0 := by
  rw [segmentIndex_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro k hk; rw [Finset.mem_Ico] at hk; linarith [knotTime_monoOn hδ hk.1 hk.2.le]

private lemma mem_segment_of_mem_Icc {Ns : ℕ} (hNs : 1 ≤ Ns) {δ : ℕ → ℝ}
    (hδ : ∀ i < Ns, 0 < δ i) {t : ℝ} (ht : t ∈ Set.Icc 0 (knotTime δ Ns)) :
    segmentIndex Ns δ t < Ns ∧
      t ∈ Set.Icc (knotTime δ (segmentIndex Ns δ t)) (knotTime δ (segmentIndex Ns δ t + 1)) ∧
      (1 ≤ segmentIndex Ns δ t → knotTime δ (segmentIndex Ns δ t) < t) := by
  have hex : ∃ j < Ns, t ∈ Set.Icc (knotTime δ j) (knotTime δ (j + 1)) ∧
      (1 ≤ j → knotTime δ j < t) := by
    induction Ns with
    | zero => omega
    | succ m ih =>
      rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hmpos
      · exact ⟨0, by omega, ⟨by simpa using ht.1, ht.2⟩, fun _ ↦ by omega⟩
      · rcases le_or_gt t (knotTime δ m) with htle | htgt
        · obtain ⟨j, _, htj, hj1⟩ := ih hmpos (fun i hi ↦ hδ i (by omega)) ⟨ht.1, htle⟩
          exact ⟨j, by omega, htj, hj1⟩
        · exact ⟨m, by omega, ⟨htgt.le, ht.2⟩, fun _ ↦ htgt⟩
  obtain ⟨j, hjNs, htj, hj1⟩ := hex
  have heq : segmentIndex Ns δ t = j := (eq_or_lt_of_le (Nat.zero_le j)).elim
    (fun h0 ↦ h0 ▸ segmentIndex_eq_zero_of_le hδ (by simpa [← h0] using htj.2))
    (fun hjpos ↦ segmentIndex_eq_of_mem_Ioc hδ hjNs ⟨hj1 hjpos, htj.2⟩)
  rw [heq]; exact ⟨hjNs, htj, hj1⟩

/-- Piecewise degree-$N_p$ Bézier curve with $N_s$ segments of durations $\delta_i$. -/
noncomputable def piecewiseBezier (Ns Np : ℕ) (δ : ℕ → ℝ) (c : ℕ → ℕ → Fin 3 → ℝ) (t : ℝ) :
    Fin 3 → ℝ :=
  let i := segmentIndex Ns δ t; bezierCurve Np (δ i) (c i) (t - knotTime δ i)
theorem piecewiseBezier_def (Ns Np : ℕ) (δ : ℕ → ℝ) (c : ℕ → ℕ → Fin 3 → ℝ) (t : ℝ) :
    piecewiseBezier Ns Np δ c t =
      let i := segmentIndex Ns δ t; bezierCurve Np (δ i) (c i) (t - knotTime δ i) := by rfl

/-- Under $C^0$ junction continuity $c_i^{N_p} = c_{i+1}^0$, `piecewiseBezier` agrees with segment
$i$'s Bézier formula on the entire closed interval $[t_i, t_{i+1}]$, including both endpoints. -/
theorem piecewiseBezier_eq_on_segment {Ns Np : ℕ} {δ : ℕ → ℝ} {c : ℕ → ℕ → Fin 3 → ℝ}
    (hδ : ∀ i < Ns, 0 < δ i) (hcont : ∀ i, i + 1 < Ns → c i Np = c (i + 1) 0)
    {i : ℕ} (hi : i < Ns) {t : ℝ} (ht : t ∈ Set.Icc (knotTime δ i) (knotTime δ (i + 1))) :
    piecewiseBezier Ns Np δ c t = bezierCurve Np (δ i) (c i) (t - knotTime δ i) := by
  rcases eq_or_lt_of_le ht.1 with rfl | hgt
  · cases i with
    | zero =>
      rw [piecewiseBezier_def, segmentIndex_eq_zero_of_le hδ (knotTime_monoOn hδ (by omega) hi)]
    | succ m =>
      have hmNs : m < Ns := by omega
      have hidx := segmentIndex_eq_of_mem_Ioc hδ hmNs
        ⟨knotTime_strictMonoOn hδ (by omega) (by omega), le_rfl⟩
      rw [piecewiseBezier_def, hidx]; dsimp only
      rw [show knotTime δ (m + 1) - knotTime δ m = δ m by rw [knotTime_succ]; ring,
        bezierCurve_end Np (hδ m hmNs).ne' (c m), hcont m hi, sub_self, bezierCurve_zero]
  · rw [piecewiseBezier_def, segmentIndex_eq_of_mem_Ioc hδ hi ⟨hgt, ht.2⟩]

/-- First-derivative control points on each segment of a piecewise Bézier curve. -/
noncomputable def bezierVelControls (Np : ℕ) (δ : ℕ → ℝ) (c : ℕ → ℕ → Fin 3 → ℝ)
    (i j : ℕ) : Fin 3 → ℝ := ((Np : ℝ) / δ i) • (c i (j + 1) - c i j)

/-- Second-derivative control points on each segment of a piecewise Bézier curve. -/
noncomputable def bezierAccControls (Np : ℕ) (δ : ℕ → ℝ) (c : ℕ → ℕ → Fin 3 → ℝ)
    (i j : ℕ) : Fin 3 → ℝ :=
  (((Np : ℝ) * ((Np : ℝ) - 1)) / δ i ^ 2) • (c i (j + 2) - (2 : ℝ) • c i (j + 1) + c i j)

/-- Third-derivative control points on each segment of a piecewise Bézier curve. -/
noncomputable def bezierJerkControls (Np : ℕ) (δ : ℕ → ℝ) (c : ℕ → ℕ → Fin 3 → ℝ)
    (i j : ℕ) : Fin 3 → ℝ :=
  (((Np : ℝ) * ((Np : ℝ) - 1) * ((Np : ℝ) - 2)) / δ i ^ 3) •
    (c i (j + 3) - (3 : ℝ) • c i (j + 2) + (3 : ℝ) • c i (j + 1) - c i j)

/-- Fourth-derivative control points on each segment of a piecewise Bézier curve. -/
noncomputable def bezierSnapControls (Np : ℕ) (δ : ℕ → ℝ) (c : ℕ → ℕ → Fin 3 → ℝ)
    (i j : ℕ) : Fin 3 → ℝ :=
  (((Np : ℝ) * ((Np : ℝ) - 1) * ((Np : ℝ) - 2) * ((Np : ℝ) - 3)) / δ i ^ 4) •
    (c i (j + 4) - (4 : ℝ) • c i (j + 3) + (6 : ℝ) • c i (j + 2) -
      (4 : ℝ) • c i (j + 1) + c i j)

/-- Explicit piecewise first derivative $\dot{p}_d$ of `piecewiseBezier`. -/
noncomputable def piecewiseBezierDeriv1 (Ns Np : ℕ) (δ : ℕ → ℝ) (c : ℕ → ℕ → Fin 3 → ℝ) :
    ℝ → Fin 3 → ℝ := piecewiseBezier Ns (Np - 1) δ (bezierVelControls Np δ c)
theorem piecewiseBezierDeriv1_def (Ns Np : ℕ) (δ : ℕ → ℝ) (c : ℕ → ℕ → Fin 3 → ℝ) :
    piecewiseBezierDeriv1 Ns Np δ c =
      piecewiseBezier Ns (Np - 1) δ (bezierVelControls Np δ c) := by rfl

/-- Explicit piecewise second derivative $\ddot{p}_d$ of `piecewiseBezier`. -/
noncomputable def piecewiseBezierDeriv2 (Ns Np : ℕ) (δ : ℕ → ℝ) (c : ℕ → ℕ → Fin 3 → ℝ) :
    ℝ → Fin 3 → ℝ := piecewiseBezier Ns (Np - 2) δ (bezierAccControls Np δ c)
theorem piecewiseBezierDeriv2_def (Ns Np : ℕ) (δ : ℕ → ℝ) (c : ℕ → ℕ → Fin 3 → ℝ) :
    piecewiseBezierDeriv2 Ns Np δ c =
      piecewiseBezier Ns (Np - 2) δ (bezierAccControls Np δ c) := by rfl

/-- Explicit piecewise third derivative $\dddot{p}_d$ of `piecewiseBezier`. -/
noncomputable def piecewiseBezierDeriv3 (Ns Np : ℕ) (δ : ℕ → ℝ) (c : ℕ → ℕ → Fin 3 → ℝ) :
    ℝ → Fin 3 → ℝ := piecewiseBezier Ns (Np - 3) δ (bezierJerkControls Np δ c)
theorem piecewiseBezierDeriv3_def (Ns Np : ℕ) (δ : ℕ → ℝ) (c : ℕ → ℕ → Fin 3 → ℝ) :
    piecewiseBezierDeriv3 Ns Np δ c =
      piecewiseBezier Ns (Np - 3) δ (bezierJerkControls Np δ c) := by rfl

/-- Explicit piecewise fourth derivative $\ddddot{p}_d$ of `piecewiseBezier`. -/
noncomputable def piecewiseBezierDeriv4 (Ns Np : ℕ) (δ : ℕ → ℝ) (c : ℕ → ℕ → Fin 3 → ℝ) :
    ℝ → Fin 3 → ℝ := piecewiseBezier Ns (Np - 4) δ (bezierSnapControls Np δ c)
theorem piecewiseBezierDeriv4_def (Ns Np : ℕ) (δ : ℕ → ℝ) (c : ℕ → ℕ → Fin 3 → ℝ) :
    piecewiseBezierDeriv4 Ns Np δ c =
      piecewiseBezier Ns (Np - 4) δ (bezierSnapControls Np δ c) := by rfl

private lemma nhdsWithin_knot_cases {Ns : ℕ} (hNs : 1 ≤ Ns) {δ : ℕ → ℝ}
    (hδ : ∀ i < Ns, 0 < δ i) {t : ℝ} (ht : t ∈ Set.Icc 0 (knotTime δ Ns)) :
    (∃ i < Ns, t ∈ Set.Icc (knotTime δ i) (knotTime δ (i + 1)) ∧
      ∃ U ∈ 𝓝 t, Set.Icc 0 (knotTime δ Ns) ∩ U ⊆ Set.Icc (knotTime δ i) (knotTime δ (i + 1))) ∨
    (∃ i, i + 1 < Ns ∧ t = knotTime δ (i + 1) ∧
      ∃ U ∈ 𝓝 t, Set.Icc 0 (knotTime δ Ns) ∩ U ⊆
        Set.Icc (knotTime δ i) (knotTime δ (i + 1)) ∪
          Set.Icc (knotTime δ (i + 1)) (knotTime δ (i + 2))) := by
  obtain ⟨hiNs, hti, hi1⟩ := mem_segment_of_mem_Icc hNs hδ ht
  generalize hi_def : segmentIndex Ns δ t = i at hiNs hti hi1
  rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hipos
  · rcases lt_or_eq_of_le hti.2 with hlt1 | rfl
    · exact Or.inl ⟨0, hNs, hti, Set.Iio (knotTime δ 1), Iio_mem_nhds hlt1,
        fun x ⟨hx1, hx2⟩ ↦ ⟨by simpa using hx1.1, hx2.le⟩⟩
    · rcases eq_or_lt_of_le hNs with hNs1 | hNs2
      · exact Or.inl ⟨0, hNs, hti, Set.univ, Filter.univ_mem,
          fun x ⟨hx1, _⟩ ↦ ⟨by simpa using hx1.1, by simpa [← hNs1] using hx1.2⟩⟩
      · refine Or.inr ⟨0, hNs2, rfl, Set.Ioo (knotTime δ 0) (knotTime δ 2),
          Ioo_mem_nhds (knotTime_strictMonoOn hδ (by omega) hNs)
            (knotTime_strictMonoOn hδ (by omega) hNs2),
          fun x ⟨_, hx1, hx2⟩ ↦ (le_total x (knotTime δ 1)).imp
            (fun h ↦ ⟨hx1.le, h⟩) (fun h ↦ ⟨h, hx2.le⟩)⟩
  · have hlt_l : knotTime δ i < t := hi1 hipos
    rcases lt_or_eq_of_le hti.2 with hlt_r | rfl
    · exact Or.inl ⟨i, hiNs, hti, Set.Ioo (knotTime δ i) (knotTime δ (i + 1)),
        Ioo_mem_nhds hlt_l hlt_r, fun x ⟨_, hx1, hx2⟩ ↦ ⟨hx1.le, hx2.le⟩⟩
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hiNs) with hNs_eq | hi2
      · exact Or.inl ⟨i, hiNs, hti, Set.Ioi (knotTime δ i), Ioi_mem_nhds hlt_l,
          fun x ⟨hx1, hx2⟩ ↦ ⟨hx2.le, by simpa [← hNs_eq] using hx1.2⟩⟩
      · refine Or.inr ⟨i, hi2, rfl, Set.Ioo (knotTime δ i) (knotTime δ (i + 2)),
          Ioo_mem_nhds hlt_l (knotTime_strictMonoOn hδ (by omega) hi2),
          fun x ⟨_, hx1, hx2⟩ ↦ (le_total x (knotTime δ (i + 1))).imp
            (fun h ↦ ⟨hx1.le, h⟩) (fun h ↦ ⟨h, hx2.le⟩)⟩

private lemma glue_continuousOn_knots {Ns : ℕ} (hNs : 1 ≤ Ns) {δ : ℕ → ℝ}
    (hδ : ∀ i < Ns, 0 < δ i) {f : ℝ → Fin 3 → ℝ}
    (hseg : ∀ i < Ns, ContinuousOn f (Set.Icc (knotTime δ i) (knotTime δ (i + 1)))) :
    ContinuousOn f (Set.Icc 0 (knotTime δ Ns)) := by
  intro t ht
  rcases nhdsWithin_knot_cases hNs hδ ht with ⟨i, hi, hti, U, hU, hsub⟩ | ⟨i, hi2, rfl, U, hU, hs⟩
  · exact (continuousWithinAt_inter hU).mp ((hseg i hi t hti).mono hsub)
  · have h1 := hseg i (by omega) _ ⟨knotTime_monoOn hδ (by omega) (by omega), le_rfl⟩
    have h2 := hseg (i + 1) hi2 _ ⟨le_rfl, knotTime_monoOn hδ (by omega) hi2⟩
    exact (continuousWithinAt_inter hU).mp ((h1.union h2).mono hs)

private lemma glue_hasDerivWithinAt_knots {Ns : ℕ} (hNs : 1 ≤ Ns) {δ : ℕ → ℝ}
    (hδ : ∀ i < Ns, 0 < δ i) {f f' : ℝ → Fin 3 → ℝ}
    (hseg : ∀ i < Ns, ∀ t ∈ Set.Icc (knotTime δ i) (knotTime δ (i + 1)),
      HasDerivWithinAt f (f' t) (Set.Icc (knotTime δ i) (knotTime δ (i + 1))) t) :
    ∀ t ∈ Set.Icc 0 (knotTime δ Ns),
      HasDerivWithinAt f (f' t) (Set.Icc 0 (knotTime δ Ns)) t := by
  intro t ht
  rcases nhdsWithin_knot_cases hNs hδ ht with ⟨i, hi, hti, U, hU, hsub⟩ | ⟨i, hi2, rfl, U, hU, hs⟩
  · exact (hasDerivWithinAt_inter hU).mp ((hseg i hi t hti).mono hsub)
  · have h1 := hseg i (by omega) _ ⟨knotTime_monoOn hδ (by omega) (by omega), le_rfl⟩
    have h2 := hseg (i + 1) hi2 _ ⟨le_rfl, knotTime_monoOn hδ (by omega) hi2⟩
    exact (hasDerivWithinAt_inter hU).mp ((h1.union h2).mono hs)

private lemma hasDerivWithinAt_piecewiseBezier_step {Ns M : ℕ} (hNs : 1 ≤ Ns) (hM : 1 ≤ M)
    {δ : ℕ → ℝ} (hδ : ∀ i < Ns, 0 < δ i) {d d' : ℕ → ℕ → Fin 3 → ℝ}
    (hcont : ∀ i, i + 1 < Ns → d i M = d (i + 1) 0)
    (hcont' : ∀ i, i + 1 < Ns → d' i (M - 1) = d' (i + 1) 0)
    (hstep : ∀ i < Ns, ∀ j ≤ M - 1, d' i j = ((M : ℝ) / δ i) • (d i (j + 1) - d i j)) :
    ∀ t ∈ Set.Icc 0 (knotTime δ Ns),
      HasDerivWithinAt (piecewiseBezier Ns M δ d)
        (piecewiseBezier Ns (M - 1) δ d' t) (Set.Icc 0 (knotTime δ Ns)) t := by
  apply glue_hasDerivWithinAt_knots hNs hδ; intro i hiNs t hti
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hM
  have hshift : HasDerivAt (fun u : ℝ ↦ u - knotTime δ i) 1 t := by
    simpa using (hasDerivAt_id' t).sub_const (knotTime δ i)
  have houter : HasDerivAt (bezierCurve (k + 1) (δ i) (d i))
      (bezierCurve k (δ i) (fun j ↦ ((k + 1 : ℝ) / δ i) • (d i (j + 1) - d i j))
        (t - knotTime δ i)) (t - knotTime δ i) :=
    hasDerivAt_bezierCurve_succ k (δ i) (d i) (t - knotTime δ i)
  have hraw : HasDerivAt (fun u ↦ bezierCurve (k + 1) (δ i) (d i) (u - knotTime δ i))
      (bezierCurve k (δ i) (fun j ↦ ((k + 1 : ℝ) / δ i) • (d i (j + 1) - d i j))
        (t - knotTime δ i)) t := by
    simpa only [Function.comp_def, one_smul] using houter.scomp t hshift
  have hd_eq : bezierCurve k (δ i) (fun j ↦ ((k + 1 : ℝ) / δ i) • (d i (j + 1) - d i j))
      (t - knotTime δ i) = bezierCurve (k + 1 - 1) (δ i) (d' i) (t - knotTime δ i) := by
    ext coord; simp only [Nat.add_sub_cancel, bezierCurve_apply]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [hstep i hiNs j (by have := Finset.mem_range.mp hj; omega)]; push_cast; rfl
  rw [hd_eq, ← piecewiseBezier_eq_on_segment hδ hcont' hiNs hti] at hraw
  exact hraw.hasDerivWithinAt.congr
    (fun u hu ↦ piecewiseBezier_eq_on_segment hδ hcont hiNs hu)
    (piecewiseBezier_eq_on_segment hδ hcont hiNs hti)

private lemma contDiffOn_nat_succ_of_hasDerivWithinAt {k : ℕ} {f f' : ℝ → Fin 3 → ℝ} {T : ℝ}
    (hT : 0 < T) (hderiv : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt f (f' t) (Set.Icc 0 T) t)
    (hf' : ContDiffOn ℝ k f' (Set.Icc 0 T)) : ContDiffOn ℝ (k + 1 : ℕ) f (Set.Icc 0 T) := by
  have hs : UniqueDiffOn ℝ (Set.Icc 0 T) := uniqueDiffOn_Icc hT
  rw [show ((k + 1 : ℕ) : WithTop ℕ∞) = (k : WithTop ℕ∞) + 1 from Nat.cast_succ k,
    contDiffOn_succ_iff_derivWithin hs]
  exact ⟨fun t ht ↦ (hderiv t ht).differentiableWithinAt,
    fun htop ↦ absurd htop WithTop.coe_ne_top,
    hf'.congr fun t ht ↦ (hderiv t ht).derivWithin (hs t ht)⟩

private lemma convex_hyperRect {n : Type*} (a b : n → ℝ) : Convex ℝ (hyperRect a b) := by
  rintro x hx y hy u v hu hv huv; rw [mem_hyperRect_iff] at hx hy ⊢
  refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩ <;> simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  · calc a k = u * a k + v * a k := by linear_combination -a k * huv
      _ ≤ u * x k + v * y k :=
        add_le_add (mul_le_mul_of_nonneg_left (hx.1 k) hu) (mul_le_mul_of_nonneg_left (hy.1 k) hv)
  · calc u * x k + v * y k ≤ u * b k + v * b k :=
        add_le_add (mul_le_mul_of_nonneg_left (hx.2 k) hu) (mul_le_mul_of_nonneg_left (hy.2 k) hv)
      _ = b k := by linear_combination b k * huv

private lemma bezierCurve_mem_hyperRect {M : ℕ} {T : ℝ} (hT : 0 < T) {d : ℕ → Fin 3 → ℝ}
    {a b : Fin 3 → ℝ} (hd : ∀ j ≤ M, d j ∈ hyperRect a b) {s : ℝ} (hs : s ∈ Set.Icc 0 T) :
    bezierCurve M T d s ∈ hyperRect a b := by
  refine convexHull_min ?_ (convex_hyperRect a b) (bezierCurve_mem_convexHull M hT d hs)
  rintro _ ⟨j, hj, rfl⟩; exact hd j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))

/-- Linear control-point constraints on the $N_s$-segment degree-$N_p$ piecewise Bézier curve. -/
def piecewiseBezierConstraints (Ns Np : ℕ) (δ : ℕ → ℝ) (wp rad : ℕ → Fin 3 → ℝ)
    (v0 vMax aMax : Fin 3 → ℝ) (m g Lv Lf ε : ℝ) (c : ℕ → ℕ → Fin 3 → ℝ) : Prop :=
  c 0 0 = wp 0 ∧ ((Np : ℝ) / δ 0) • (c 0 1 - c 0 0) = v0 ∧
    c 0 2 - (2 : ℝ) • c 0 1 + c 0 0 = 0 ∧
    c 0 3 - (3 : ℝ) • c 0 2 + (3 : ℝ) • c 0 1 - c 0 0 = 0 ∧
    (∀ i < Ns, ∀ j ≤ Np, c i j ∈ ({wp i} : Set (Fin 3 → ℝ)) + hyperRect (-rad i) (rad i)) ∧
    (∀ i, i + 1 < Ns → c i Np = c (i + 1) 0) ∧
    (∀ i < Ns, ∀ j < Np,
      vecAbs (((Np : ℝ) / δ i) • (c i (j + 1) - c i j)) ≤ vMax - Lv • onesVec (Fin 3)) ∧
    (∀ i, i + 1 < Ns →
      (1 / δ i) • (c i Np - c i (Np - 1)) = (1 / δ (i + 1)) • (c (i + 1) 1 - c (i + 1) 0)) ∧
    (∀ i < Ns, ∀ j, j + 2 ≤ Np → vecAbs ((((Np : ℝ) * ((Np : ℝ) - 1)) / δ i ^ 2) •
      (c i j - (2 : ℝ) • c i (j + 1) + c i (j + 2)) + g • ![0, 0, 1]) ≤ aMax) ∧
    (∀ i < Ns, ∀ j, j + 2 ≤ Np → m * ((((Np : ℝ) * ((Np : ℝ) - 1)) / δ i ^ 2) *
      (c i j 2 - 2 * c i (j + 1) 2 + c i (j + 2) 2)) ≥ Lf - m * g + ε) ∧
    (∀ i, i + 1 < Ns → (1 / δ i ^ 2) • (c i Np - (2 : ℝ) • c i (Np - 1) + c i (Np - 2)) =
      (1 / δ (i + 1) ^ 2) • (c (i + 1) 2 - (2 : ℝ) • c (i + 1) 1 + c (i + 1) 0)) ∧
    (∀ i, i + 1 < Ns → (1 / δ i ^ 3) •
        (c i Np - (3 : ℝ) • c i (Np - 1) + (3 : ℝ) • c i (Np - 2) - c i (Np - 3)) =
      (1 / δ (i + 1) ^ 3) •
        (c (i + 1) 3 - (3 : ℝ) • c (i + 1) 2 + (3 : ℝ) • c (i + 1) 1 - c (i + 1) 0)) ∧
    (∀ i, i + 1 < Ns → (1 / δ i ^ 4) •
        (c i Np - (4 : ℝ) • c i (Np - 1) + (6 : ℝ) • c i (Np - 2) -
          (4 : ℝ) • c i (Np - 3) + c i (Np - 4)) =
      (1 / δ (i + 1) ^ 4) •
        (c (i + 1) 4 - (4 : ℝ) • c (i + 1) 3 + (6 : ℝ) • c (i + 1) 2 -
          (4 : ℝ) • c (i + 1) 1 + c (i + 1) 0)) ∧
    (wp Ns - rad Ns ≤ c (Ns - 1) Np ∧ c (Ns - 1) Np ≤ wp Ns + rad Ns)
theorem piecewiseBezierConstraints_def (Ns Np : ℕ) (δ : ℕ → ℝ) (wp rad : ℕ → Fin 3 → ℝ)
    (v0 vMax aMax : Fin 3 → ℝ) (m g Lv Lf ε : ℝ) (c : ℕ → ℕ → Fin 3 → ℝ) :
    piecewiseBezierConstraints Ns Np δ wp rad v0 vMax aMax m g Lv Lf ε c =
      (c 0 0 = wp 0 ∧ ((Np : ℝ) / δ 0) • (c 0 1 - c 0 0) = v0 ∧
        c 0 2 - (2 : ℝ) • c 0 1 + c 0 0 = 0 ∧
        c 0 3 - (3 : ℝ) • c 0 2 + (3 : ℝ) • c 0 1 - c 0 0 = 0 ∧
        (∀ i < Ns, ∀ j ≤ Np, c i j ∈ ({wp i} : Set (Fin 3 → ℝ)) + hyperRect (-rad i) (rad i)) ∧
        (∀ i, i + 1 < Ns → c i Np = c (i + 1) 0) ∧
        (∀ i < Ns, ∀ j < Np,
          vecAbs (((Np : ℝ) / δ i) • (c i (j + 1) - c i j)) ≤ vMax - Lv • onesVec (Fin 3)) ∧
        (∀ i, i + 1 < Ns →
          (1 / δ i) • (c i Np - c i (Np - 1)) = (1 / δ (i + 1)) • (c (i + 1) 1 - c (i + 1) 0)) ∧
        (∀ i < Ns, ∀ j, j + 2 ≤ Np → vecAbs ((((Np : ℝ) * ((Np : ℝ) - 1)) / δ i ^ 2) •
          (c i j - (2 : ℝ) • c i (j + 1) + c i (j + 2)) + g • ![0, 0, 1]) ≤ aMax) ∧
        (∀ i < Ns, ∀ j, j + 2 ≤ Np → m * ((((Np : ℝ) * ((Np : ℝ) - 1)) / δ i ^ 2) *
          (c i j 2 - 2 * c i (j + 1) 2 + c i (j + 2) 2)) ≥ Lf - m * g + ε) ∧
        (∀ i, i + 1 < Ns → (1 / δ i ^ 2) • (c i Np - (2 : ℝ) • c i (Np - 1) + c i (Np - 2)) =
          (1 / δ (i + 1) ^ 2) • (c (i + 1) 2 - (2 : ℝ) • c (i + 1) 1 + c (i + 1) 0)) ∧
        (∀ i, i + 1 < Ns → (1 / δ i ^ 3) •
            (c i Np - (3 : ℝ) • c i (Np - 1) + (3 : ℝ) • c i (Np - 2) - c i (Np - 3)) =
          (1 / δ (i + 1) ^ 3) •
            (c (i + 1) 3 - (3 : ℝ) • c (i + 1) 2 + (3 : ℝ) • c (i + 1) 1 - c (i + 1) 0)) ∧
        (∀ i, i + 1 < Ns → (1 / δ i ^ 4) •
            (c i Np - (4 : ℝ) • c i (Np - 1) + (6 : ℝ) • c i (Np - 2) -
              (4 : ℝ) • c i (Np - 3) + c i (Np - 4)) =
          (1 / δ (i + 1) ^ 4) •
            (c (i + 1) 4 - (4 : ℝ) • c (i + 1) 3 + (6 : ℝ) • c (i + 1) 2 -
              (4 : ℝ) • c (i + 1) 1 + c (i + 1) 0)) ∧
        (wp Ns - rad Ns ≤ c (Ns - 1) Np ∧ c (Ns - 1) Np ≤ wp Ns + rad Ns)) := by rfl

/-- Master soundness theorem for piecewise Bézier trajectory synthesis: under safe-tube waypoint
conditions and linear control-point constraints, `piecewiseBezier` is $C^4$ on $[0, T]$ and
satisfies all initial, acceleration, velocity, vertical-thrust, obstacle-avoidance, and target
reachability requirements. -/
theorem piecewiseBezier_soundness {Ns Np Nu : ℕ} (hNs : 1 ≤ Ns) (hNp : 4 ≤ Np)
    {δ : ℕ → ℝ} (hδ : ∀ i < Ns, 0 < δ i)
    {Xo Xt : Set (Fin 3 → ℝ)} {xuL xuU : Fin Nu → Fin 3 → ℝ} {Lp : ℝ} (hLp : 0 ≤ Lp)
    {p0 v0 vMax aMax : Fin 3 → ℝ} {m g Lv Lf ε : ℝ} {wp rad : ℕ → Fin 3 → ℝ}
    {c : ℕ → ℕ → Fin 3 → ℝ}
    (htube : safeTubeWaypoints p0 (deflatedSet Xo Lp) (inflatedUnsafeUnion xuL xuU Lp)
      (deflatedSet Xt Lp) Ns wp rad)
    (hc : piecewiseBezierConstraints Ns Np δ wp rad v0 vMax aMax m g Lv Lf ε c) :
    let T := knotTime δ Ns
    let pd := piecewiseBezier Ns Np δ c
    let pd1 := piecewiseBezierDeriv1 Ns Np δ c
    let pd2 := piecewiseBezierDeriv2 Ns Np δ c
    let pd3 := piecewiseBezierDeriv3 Ns Np δ c
    let pd4 := piecewiseBezierDeriv4 Ns Np δ c
    0 < T ∧ ContDiffOn ℝ 4 pd (Set.Icc 0 T) ∧
      (∀ t ∈ Set.Icc 0 T,
        HasDerivWithinAt pd (pd1 t) (Set.Icc 0 T) t ∧
          HasDerivWithinAt pd1 (pd2 t) (Set.Icc 0 T) t ∧
          HasDerivWithinAt pd2 (pd3 t) (Set.Icc 0 T) t ∧
          HasDerivWithinAt pd3 (pd4 t) (Set.Icc 0 T) t ∧
          iteratedDerivWithin 1 pd (Set.Icc 0 T) t = pd1 t ∧
          iteratedDerivWithin 2 pd (Set.Icc 0 T) t = pd2 t ∧
          iteratedDerivWithin 3 pd (Set.Icc 0 T) t = pd3 t ∧
          iteratedDerivWithin 4 pd (Set.Icc 0 T) t = pd4 t) ∧
      (pd 0 = p0 ∧ pd1 0 = v0 ∧ pd2 0 = 0 ∧ pd3 0 = 0) ∧
      (∀ t ∈ Set.Icc 0 T, vecAbs (g • ![0, 0, 1] + pd2 t) ≤ aMax) ∧
      (∀ t ∈ Set.Icc 0 T,
        pd t ∈ pontryaginDiff Xo (Lp • euclideanUnitBall (Fin 3)) \
          ((⋃ k, hyperRect (xuL k) (xuU k)) + Lp • euclideanUnitBall (Fin 3))) ∧
      (∀ t ∈ Set.Icc 0 T, vecAbs (pd1 t) ≤ vMax - Lv • onesVec (Fin 3)) ∧
      (∀ t ∈ Set.Icc 0 T, m * pd2 t 2 ≥ Lf - m * g + ε) ∧
      pd T ∈ pontryaginDiff Xt (Lp • euclideanUnitBall (Fin 3)) := by
  intro T pd pd1 pd2 pd3 pd4
  rw [piecewiseBezierConstraints_def] at hc
  obtain ⟨hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12, hc13, hc14⟩ := hc
  obtain ⟨hwp0, _, _, htube_safe, htube_target⟩ := safeTubeWaypoints_iff.mp htube
  have hT : 0 < T := knotTime_pos hNs hδ
  have hcont1 : ∀ i, i + 1 < Ns →
      bezierVelControls Np δ c i (Np - 1) = bezierVelControls Np δ c (i + 1) 0 := fun i hi ↦ by
    ext k; have hk := congr_fun (congr_arg ((Np : ℝ) • ·) (hc8 i hi)) k
    simp only [bezierVelControls, show Np - 1 + 1 = Np by omega, Nat.zero_add, Pi.smul_apply,
      Pi.sub_apply, smul_eq_mul, div_eq_mul_inv, one_mul] at hk ⊢; linear_combination hk
  have hcont2 : ∀ i, i + 1 < Ns →
      bezierAccControls Np δ c i (Np - 2) = bezierAccControls Np δ c (i + 1) 0 := fun i hi ↦ by
    ext k; have hk := congr_fun (congr_arg (((Np : ℝ) * ((Np : ℝ) - 1)) • ·) (hc11 i hi)) k
    simp only [bezierAccControls, show Np - 2 + 2 = Np by omega,
      show Np - 2 + 1 = Np - 1 by omega, Nat.zero_add, Pi.smul_apply, Pi.add_apply,
      Pi.sub_apply, smul_eq_mul, div_eq_mul_inv, one_mul] at hk ⊢; linear_combination hk
  have hcont3 : ∀ i, i + 1 < Ns →
      bezierJerkControls Np δ c i (Np - 3) = bezierJerkControls Np δ c (i + 1) 0 := fun i hi ↦ by
    ext k; have hk := congr_fun
      (congr_arg (((Np : ℝ) * ((Np : ℝ) - 1) * ((Np : ℝ) - 2)) • ·) (hc12 i hi)) k
    simp only [bezierJerkControls, show Np - 3 + 3 = Np by omega,
      show Np - 3 + 2 = Np - 1 by omega, show Np - 3 + 1 = Np - 2 by omega, Nat.zero_add,
      Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul, div_eq_mul_inv, one_mul] at hk ⊢
    linear_combination hk
  have hcont4 : ∀ i, i + 1 < Ns →
      bezierSnapControls Np δ c i (Np - 4) = bezierSnapControls Np δ c (i + 1) 0 := fun i hi ↦ by
    ext k; have hk := congr_fun (congr_arg
      (((Np : ℝ) * ((Np : ℝ) - 1) * ((Np : ℝ) - 2) * ((Np : ℝ) - 3)) • ·) (hc13 i hi)) k
    simp only [bezierSnapControls, show Np - 4 + 4 = Np by omega,
      show Np - 4 + 3 = Np - 1 by omega, show Np - 4 + 2 = Np - 2 by omega,
      show Np - 4 + 1 = Np - 3 by omega, Nat.zero_add, Pi.smul_apply, Pi.add_apply,
      Pi.sub_apply, smul_eq_mul, div_eq_mul_inv, one_mul] at hk ⊢; linear_combination hk
  have hd0 : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt pd (pd1 t) (Set.Icc 0 T) t :=
    hasDerivWithinAt_piecewiseBezier_step hNs (by omega) hδ hc6 hcont1 fun _ _ _ _ ↦ rfl
  have hd1 : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt pd1 (pd2 t) (Set.Icc 0 T) t := by
    have hsub : Np - 1 - 1 = Np - 2 := by omega
    have hcast : ((Np - 1 : ℕ) : ℝ) = (Np : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    dsimp only [pd1, pd2]; rw [piecewiseBezierDeriv1_def, piecewiseBezierDeriv2_def, ← hsub]
    refine hasDerivWithinAt_piecewiseBezier_step hNs (by omega) hδ hcont1 (hsub ▸ hcont2)
      fun i _ j _ ↦ ?_
    ext k; simp only [bezierAccControls, bezierVelControls, hcast, Pi.smul_apply, Pi.add_apply,
      Pi.sub_apply, smul_eq_mul, add_assoc]; ring
  have hd2 : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt pd2 (pd3 t) (Set.Icc 0 T) t := by
    have hsub : Np - 2 - 1 = Np - 3 := by omega
    have hcast : ((Np - 2 : ℕ) : ℝ) = (Np : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega)]; push_cast; rfl
    dsimp only [pd2, pd3]; rw [piecewiseBezierDeriv2_def, piecewiseBezierDeriv3_def, ← hsub]
    refine hasDerivWithinAt_piecewiseBezier_step hNs (by omega) hδ hcont2 (hsub ▸ hcont3)
      fun i _ j _ ↦ ?_
    ext k; simp only [bezierJerkControls, bezierAccControls, hcast,
      show j + 1 + 2 = j + 3 by omega, show j + 1 + 1 = j + 2 by omega, Pi.smul_apply,
      Pi.add_apply, Pi.sub_apply, smul_eq_mul]; ring
  have hd3 : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt pd3 (pd4 t) (Set.Icc 0 T) t := by
    have hsub : Np - 3 - 1 = Np - 4 := by omega
    have hcast : ((Np - 3 : ℕ) : ℝ) = (Np : ℝ) - 3 := by
      rw [Nat.cast_sub (by omega)]; push_cast; rfl
    dsimp only [pd3, pd4]; rw [piecewiseBezierDeriv3_def, piecewiseBezierDeriv4_def, ← hsub]
    refine hasDerivWithinAt_piecewiseBezier_step hNs (by omega) hδ hcont3 (hsub ▸ hcont4)
      fun i _ j _ ↦ ?_
    ext k; simp only [bezierSnapControls, bezierJerkControls, hcast,
      show j + 1 + 3 = j + 4 by omega, show j + 1 + 2 = j + 3 by omega,
      show j + 1 + 1 = j + 2 by omega, Pi.smul_apply, Pi.add_apply, Pi.sub_apply,
      smul_eq_mul]; ring
  have hcont_pd4 : ContinuousOn pd4 (Set.Icc 0 T) := by
    apply glue_continuousOn_knots hNs hδ; intro i hiNs
    exact (((contDiff_bezierCurve (Np - 4) (δ i) (bezierSnapControls Np δ c i)
      (k := 0)).continuous.comp (continuous_id.sub continuous_const)).continuousOn).congr
      fun u hu ↦ piecewiseBezier_eq_on_segment hδ hcont4 hiNs hu
  have hc4_pd : ContDiffOn ℝ 4 pd (Set.Icc 0 T) :=
    contDiffOn_nat_succ_of_hasDerivWithinAt hT hd0
      (contDiffOn_nat_succ_of_hasDerivWithinAt hT hd1
        (contDiffOn_nat_succ_of_hasDerivWithinAt hT hd2
          (contDiffOn_nat_succ_of_hasDerivWithinAt hT hd3 (contDiffOn_zero.mpr hcont_pd4))))
  have hs : UniqueDiffOn ℝ (Set.Icc 0 T) := uniqueDiffOn_Icc hT
  have hiter1 : ∀ t ∈ Set.Icc 0 T, iteratedDerivWithin 1 pd (Set.Icc 0 T) t = pd1 t :=
    fun t ht ↦ by rw [iteratedDerivWithin_one]; exact (hd0 t ht).derivWithin (hs t ht)
  have hiter2 : ∀ t ∈ Set.Icc 0 T, iteratedDerivWithin 2 pd (Set.Icc 0 T) t = pd2 t :=
    fun t ht ↦ by
      rw [iteratedDerivWithin_succ, derivWithin_congr hiter1 (hiter1 t ht)]
      exact (hd1 t ht).derivWithin (hs t ht)
  have hiter3 : ∀ t ∈ Set.Icc 0 T, iteratedDerivWithin 3 pd (Set.Icc 0 T) t = pd3 t :=
    fun t ht ↦ by
      rw [iteratedDerivWithin_succ, derivWithin_congr hiter2 (hiter2 t ht)]
      exact (hd2 t ht).derivWithin (hs t ht)
  have hiter4 : ∀ t ∈ Set.Icc 0 T, iteratedDerivWithin 4 pd (Set.Icc 0 T) t = pd4 t :=
    fun t ht ↦ by
      rw [iteratedDerivWithin_succ, derivWithin_congr hiter3 (hiter3 t ht)]
      exact (hd3 t ht).derivWithin (hs t ht)
  have h0_mem : (0 : ℝ) ∈ Set.Icc (knotTime δ 0) (knotTime δ 1) := by simp [(hδ 0 hNs).le]
  have hinit0 : pd 0 = p0 := by
    dsimp only [pd]; rw [piecewiseBezier_eq_on_segment hδ hc6 hNs h0_mem, knotTime_zero, sub_zero,
      bezierCurve_zero, hc1, hwp0]
  have hinit1 : pd1 0 = v0 := by
    dsimp only [pd1]; rw [piecewiseBezierDeriv1_def,
      piecewiseBezier_eq_on_segment hδ hcont1 hNs h0_mem, knotTime_zero, sub_zero,
      bezierCurve_zero, bezierVelControls, Nat.zero_add, hc2]
  have hinit2 : pd2 0 = 0 := by
    dsimp only [pd2]; rw [piecewiseBezierDeriv2_def,
      piecewiseBezier_eq_on_segment hδ hcont2 hNs h0_mem, knotTime_zero, sub_zero,
      bezierCurve_zero, bezierAccControls, Nat.zero_add, hc3, smul_zero]
  have hinit3 : pd3 0 = 0 := by
    dsimp only [pd3]; rw [piecewiseBezierDeriv3_def,
      piecewiseBezier_eq_on_segment hδ hcont3 hNs h0_mem, knotTime_zero, sub_zero,
      bezierCurve_zero, bezierJerkControls, Nat.zero_add, hc4, smul_zero]
  refine ⟨hT, hc4_pd, fun t ht ↦ ⟨hd0 t ht, hd1 t ht, hd2 t ht, hd3 t ht,
    hiter1 t ht, hiter2 t ht, hiter3 t ht, hiter4 t ht⟩,
    ⟨hinit0, hinit1, hinit2, hinit3⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht; obtain ⟨hiNs, hti, _⟩ := mem_segment_of_mem_Icc hNs hδ ht
    set i := segmentIndex Ns δ t; set s := t - knotTime δ i; set e3 : Fin 3 → ℝ := ![0, 0, 1]
    have hs_mem : s ∈ Set.Icc 0 (δ i) :=
      ⟨by linarith [hti.1], by have := hti.2; rw [knotTime_succ] at this; linarith⟩
    have hpd2_eq : pd2 t = bezierCurve (Np - 2) (δ i) (bezierAccControls Np δ c i) s :=
      piecewiseBezier_eq_on_segment hδ hcont2 hiNs hti
    have hshift_eq : g • e3 + pd2 t =
        bezierCurve (Np - 2) (δ i) (fun j ↦ bezierAccControls Np δ c i j + g • e3) s := by
      ext k; rw [Pi.add_apply, hpd2_eq, bezierCurve_apply, bezierCurve_apply]
      calc (g • e3) k + ∑ j ∈ Finset.range (Np - 2 + 1),
              bernsteinBasis (Np - 2) j (s / δ i) * bezierAccControls Np δ c i j k
          = (∑ j ∈ Finset.range (Np - 2 + 1), bernsteinBasis (Np - 2) j (s / δ i)) * (g • e3) k +
              ∑ j ∈ Finset.range (Np - 2 + 1),
                bernsteinBasis (Np - 2) j (s / δ i) * bezierAccControls Np δ c i j k := by
            rw [sum_bernsteinBasis, one_mul]
        _ = ∑ j ∈ Finset.range (Np - 2 + 1), bernsteinBasis (Np - 2) j (s / δ i) *
              (bezierAccControls Np δ c i j + g • e3) k := by
            rw [Finset.sum_mul, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun j _ ↦ by simp only [Pi.add_apply]; ring
    have hin : g • e3 + pd2 t ∈ hyperRect (-aMax) aMax := by
      rw [hshift_eq]; refine bezierCurve_mem_hyperRect (hδ i hiNs) (fun j hj ↦ ?_) hs_mem
      have h9 := hc9 i hiNs j (by omega)
      have hcomm : c i (j + 2) - (2 : ℝ) • c i (j + 1) + c i j =
          c i j - (2 : ℝ) • c i (j + 1) + c i (j + 2) := by
        ext k; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]; ring
      rw [bezierAccControls, hcomm, mem_hyperRect_iff]
      exact ⟨fun k ↦ (abs_le.mp (by simpa only [vecAbs_apply] using h9 k)).1,
        fun k ↦ (abs_le.mp (by simpa only [vecAbs_apply] using h9 k)).2⟩
    rw [mem_hyperRect_iff] at hin
    exact fun k ↦ by rw [vecAbs_apply, abs_le]; exact ⟨hin.1 k, hin.2 k⟩
  · intro t ht; obtain ⟨hiNs, hti, _⟩ := mem_segment_of_mem_Icc hNs hδ ht
    set i := segmentIndex Ns δ t; set s := t - knotTime δ i
    have hs_mem : s ∈ Set.Icc 0 (δ i) :=
      ⟨by linarith [hti.1], by have := hti.2; rw [knotTime_succ] at this; linarith⟩
    have hin_box : pd t ∈ ({wp i} : Set (Fin 3 → ℝ)) + hyperRect (-rad i) (rad i) := by
      rw [singleton_add_symm_hyperRect_eq]; dsimp only [pd]
      rw [piecewiseBezier_eq_on_segment hδ hc6 hiNs hti]
      exact bezierCurve_mem_hyperRect (hδ i hiNs)
        (fun j hj ↦ singleton_add_symm_hyperRect_eq (wp i) (rad i) ▸ hc5 i hiNs j hj) hs_mem
    exact deflated_safe_subset_euclidean_safe Xo xuL xuU hLp (htube_safe i hiNs hin_box)
  · intro t ht; obtain ⟨hiNs, hti, _⟩ := mem_segment_of_mem_Icc hNs hδ ht
    set i := segmentIndex Ns δ t; set s := t - knotTime δ i
    have hs_mem : s ∈ Set.Icc 0 (δ i) :=
      ⟨by linarith [hti.1], by have := hti.2; rw [knotTime_succ] at this; linarith⟩
    set B := vMax - Lv • onesVec (Fin 3)
    have hin : pd1 t ∈ hyperRect (-B) B := by
      dsimp only [pd1]
      rw [piecewiseBezierDeriv1_def, piecewiseBezier_eq_on_segment hδ hcont1 hiNs hti]
      refine bezierCurve_mem_hyperRect (hδ i hiNs) (fun j hj ↦ ?_) hs_mem
      have h7 := hc7 i hiNs j (by omega); rw [mem_hyperRect_iff]
      refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
      · have hk := abs_le.mp (by simpa only [vecAbs_apply] using h7 k)
        rw [bezierVelControls]; simp only [Pi.neg_apply]; exact hk.1
      · have hk := abs_le.mp (by simpa only [vecAbs_apply] using h7 k)
        rw [bezierVelControls]; exact hk.2
    rw [mem_hyperRect_iff] at hin
    exact fun k ↦ by rw [vecAbs_apply, abs_le]; exact ⟨hin.1 k, hin.2 k⟩
  · intro t ht; obtain ⟨hiNs, hti, _⟩ := mem_segment_of_mem_Icc hNs hδ ht
    set i := segmentIndex Ns δ t; set s := t - knotTime δ i; have hδi_pos : 0 < δ i := hδ i hiNs
    have hsbar : s / δ i ∈ Set.Icc 0 1 := ⟨div_nonneg (by linarith [hti.1]) hδi_pos.le,
      (div_le_one hδi_pos).mpr (by have := hti.2; rw [knotTime_succ] at this; linarith)⟩
    dsimp only [pd2]; rw [piecewiseBezierDeriv2_def,
      piecewiseBezier_eq_on_segment hδ hcont2 hiNs hti, bezierCurve_apply, Finset.mul_sum]
    have hlow : Lf - m * g + ε = ∑ j ∈ Finset.range (Np - 2 + 1),
        bernsteinBasis (Np - 2) j (s / δ i) * (Lf - m * g + ε) := by
      rw [← Finset.sum_mul, sum_bernsteinBasis, one_mul]
    rw [ge_iff_le, hlow]; refine Finset.sum_le_sum fun j hj ↦ ?_
    have h10 := hc10 i hiNs j (by have := Finset.mem_range.mp hj; omega)
    have hterm : m * (bernsteinBasis (Np - 2) j (s / δ i) * bezierAccControls Np δ c i j 2) =
        bernsteinBasis (Np - 2) j (s / δ i) * (m * ((((Np : ℝ) * ((Np : ℝ) - 1)) / δ i ^ 2) *
          (c i j 2 - 2 * c i (j + 1) 2 + c i (j + 2) 2))) := by
      simp only [bezierAccControls, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]; ring
    rw [hterm]; exact mul_le_mul_of_nonneg_left h10 (bernsteinBasis_nonneg hsbar)
  · have hlast_lt : Ns - 1 < Ns := by omega
    have hlast_eq : Ns - 1 + 1 = Ns := by omega
    have hT_mem : T ∈ Set.Icc (knotTime δ (Ns - 1)) (knotTime δ (Ns - 1 + 1)) := by
      rw [hlast_eq]; exact ⟨knotTime_monoOn hδ (by omega) le_rfl, le_rfl⟩
    have hT_eq : T = knotTime δ (Ns - 1) + δ (Ns - 1) := by
      dsimp only [T]; conv_lhs => rw [← hlast_eq, knotTime_succ]
    have hpdT : pd T = c (Ns - 1) Np := by
      dsimp only [pd]; rw [piecewiseBezier_eq_on_segment hδ hc6 hlast_lt hT_mem,
        show T - knotTime δ (Ns - 1) = δ (Ns - 1) by linarith,
        bezierCurve_end Np (hδ (Ns - 1) hlast_lt).ne']
    have hin_target : pd T ∈ ({wp Ns} : Set (Fin 3 → ℝ)) + hyperRect (-rad Ns) (rad Ns) := by
      rw [singleton_add_symm_hyperRect_eq, hpdT, mem_hyperRect_iff]; exact hc14
    exact deflatedSet_subset_pontryaginDiff_euclideanBall hLp (htube_target hin_target)

/-- Euclidean chord length $l_i = \|\mathtt{p}_{i+1} - \mathtt{p}_i\|$ of segment $i$. -/
noncomputable def waypointLengths (wp : ℕ → Fin 3 → ℝ) (i : ℕ) : ℝ :=
  euclideanNorm (wp (i + 1) - wp i)
theorem waypointLengths_def (wp : ℕ → Fin 3 → ℝ) (i : ℕ) :
    waypointLengths wp i = euclideanNorm (wp (i + 1) - wp i) := by rfl

/-- Total piecewise-linear path length $L = \sum_{i=0}^{N_s - 1} l_i$. -/
noncomputable def totalPathLength (Ns : ℕ) (wp : ℕ → Fin 3 → ℝ) : ℝ :=
  ∑ i ∈ Finset.range Ns, waypointLengths wp i
theorem totalPathLength_def (Ns : ℕ) (wp : ℕ → Fin 3 → ℝ) :
    totalPathLength Ns wp = ∑ i ∈ Finset.range Ns, waypointLengths wp i := by rfl

/-- Relative chord-length weights $q_i = l_i / L$. -/
noncomputable def chordWeights (Ns : ℕ) (wp : ℕ → Fin 3 → ℝ) (i : ℕ) : ℝ :=
  waypointLengths wp i / totalPathLength Ns wp
theorem chordWeights_def (Ns : ℕ) (wp : ℕ → Fin 3 → ℝ) (i : ℕ) :
    chordWeights Ns wp i = waypointLengths wp i / totalPathLength Ns wp := by rfl

/-- Iteratively scaled segment durations $\delta_i = q_i (\alpha_T^{\mathrm{iter}} T_0)$. -/
noncomputable def scaledDurations (Ns : ℕ) (wp : ℕ → Fin 3 → ℝ) (T0 αT : ℝ) (iter i : ℕ) : ℝ :=
  chordWeights Ns wp i * (αT ^ iter * T0)
theorem scaledDurations_def (Ns : ℕ) (wp : ℕ → Fin 3 → ℝ) (T0 αT : ℝ) (iter i : ℕ) :
    scaledDurations Ns wp T0 αT iter i = chordWeights Ns wp i * (αT ^ iter * T0) := by rfl

/-- Positivity and sum identity for `scaledDurations` when consecutive waypoints are distinct,
$T_0 > 0$, and $\alpha_T > 1$. -/
theorem scaledDurations_pos_and_sum {Ns : ℕ} (hNs : 1 ≤ Ns) {wp : ℕ → Fin 3 → ℝ}
    (hwp : ∀ i < Ns, wp (i + 1) ≠ wp i) {T0 αT : ℝ} (hT0 : 0 < T0) (hαT : 1 < αT) (iter : ℕ) :
    (∀ i < Ns, 0 < scaledDurations Ns wp T0 αT iter i) ∧
      knotTime (scaledDurations Ns wp T0 αT iter) Ns = αT ^ iter * T0 ∧
      knotTime (scaledDurations Ns wp T0 αT iter) Ns <
        knotTime (scaledDurations Ns wp T0 αT (iter + 1)) Ns := by
  have hlen_pos : ∀ i < Ns, 0 < waypointLengths wp i := fun i hi ↦
    euclideanNorm_pos_iff.mpr (sub_ne_zero.mpr (hwp i hi))
  have htot_pos : 0 < totalPathLength Ns wp := by
    rw [totalPathLength_def]
    exact Finset.sum_pos (fun i hi ↦ hlen_pos i (Finset.mem_range.mp hi))
      (Finset.nonempty_range_iff.mpr (by omega))
  have hsum_any : ∀ m, knotTime (scaledDurations Ns wp T0 αT m) Ns = αT ^ m * T0 := fun m ↦ by
    rw [knotTime_def]
    calc ∑ i ∈ Finset.range Ns, scaledDurations Ns wp T0 αT m i
        = (∑ i ∈ Finset.range Ns, waypointLengths wp i) / totalPathLength Ns wp *
            (αT ^ m * T0) := by
          rw [Finset.sum_div, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [scaledDurations_def, chordWeights_def]
      _ = αT ^ m * T0 := by rw [← totalPathLength_def, div_self htot_pos.ne', one_mul]
  have hscale_pos : 0 < αT ^ iter * T0 := mul_pos (pow_pos (by linarith) iter) hT0
  refine ⟨fun i hi ↦ ?_, hsum_any iter, ?_⟩
  · rw [scaledDurations_def, chordWeights_def]
    exact mul_pos (div_pos (hlen_pos i hi) htot_pos) hscale_pos
  · rw [hsum_any iter, hsum_any (iter + 1), pow_succ]
    linarith [mul_lt_mul_of_pos_right hαT hscale_pos]

/-- Soundness of iterative LP trajectory generation: any control-point matrix feasible at
iteration `iter` under `scaledDurations` produces a $C^4$ trajectory on
$[0, \alpha_T^{\mathrm{iter}} T_0]$ satisfying all reach-avoid desired-trajectory conditions. -/
theorem algorithm2_soundness {Ns Np Nu : ℕ} (hNs : 1 ≤ Ns) (hNp : 4 ≤ Np)
    {Xo Xt : Set (Fin 3 → ℝ)} {xuL xuU : Fin Nu → Fin 3 → ℝ} {Lp : ℝ} (hLp : 0 ≤ Lp)
    {p0 v0 vMax aMax : Fin 3 → ℝ} {m g Lv Lf ε T0 αT : ℝ} (hT0 : 0 < T0) (hαT : 1 < αT)
    {wp rad : ℕ → Fin 3 → ℝ} (hwp : ∀ i < Ns, wp (i + 1) ≠ wp i) (iter : ℕ)
    {c : ℕ → ℕ → Fin 3 → ℝ}
    (htube : safeTubeWaypoints p0 (deflatedSet Xo Lp) (inflatedUnsafeUnion xuL xuU Lp)
      (deflatedSet Xt Lp) Ns wp rad)
    (hc : piecewiseBezierConstraints Ns Np (scaledDurations Ns wp T0 αT iter) wp rad v0 vMax aMax
      m g Lv Lf ε c) :
    let δ := scaledDurations Ns wp T0 αT iter
    let T := αT ^ iter * T0
    let pd := piecewiseBezier Ns Np δ c
    let pd1 := piecewiseBezierDeriv1 Ns Np δ c
    let pd2 := piecewiseBezierDeriv2 Ns Np δ c
    let pd3 := piecewiseBezierDeriv3 Ns Np δ c
    0 < T ∧ knotTime δ Ns = T ∧
      knotTime δ Ns < knotTime (scaledDurations Ns wp T0 αT (iter + 1)) Ns ∧
      ContDiffOn ℝ 4 pd (Set.Icc 0 T) ∧
      (pd 0 = p0 ∧ pd1 0 = v0 ∧ pd2 0 = 0 ∧ pd3 0 = 0) ∧
      (∀ t ∈ Set.Icc 0 T, vecAbs (g • ![0, 0, 1] + pd2 t) ≤ aMax) ∧
      (∀ t ∈ Set.Icc 0 T,
        pd t ∈ pontryaginDiff Xo (Lp • euclideanUnitBall (Fin 3)) \
          ((⋃ k, hyperRect (xuL k) (xuU k)) + Lp • euclideanUnitBall (Fin 3))) ∧
      (∀ t ∈ Set.Icc 0 T, vecAbs (pd1 t) ≤ vMax - Lv • onesVec (Fin 3)) ∧
      (∀ t ∈ Set.Icc 0 T, m * pd2 t 2 ≥ Lf - m * g + ε) ∧
      pd T ∈ pontryaginDiff Xt (Lp • euclideanUnitBall (Fin 3)) := by
  obtain ⟨hδ_pos, hsum, hgrow⟩ := scaledDurations_pos_and_sum hNs hwp hT0 hαT iter
  have hmain := piecewiseBezier_soundness hNs hNp hδ_pos hLp htube hc
  rw [hsum] at hmain
  exact ⟨hmain.1, hsum, hgrow, hmain.2.1, hmain.2.2.2.1, hmain.2.2.2.2.1, hmain.2.2.2.2.2.1,
    hmain.2.2.2.2.2.2.1, hmain.2.2.2.2.2.2.2.1, hmain.2.2.2.2.2.2.2.2⟩

end PiecewiseBezier

end

end Papers.arxiv_2405_20502
