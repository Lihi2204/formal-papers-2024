module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Héctor A. Chang-Lara, "A Visual Approach to
   the Regularity Theory for Fully Nonlinear Elliptic Equations", arXiv:2401.14638 (v2),
   https://arxiv.org/abs/2401.14638. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_14638.Defs
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Dyadic Cube Decomposition and the Growing Ink-Spots Lemma

This module formalizes the covering tools in Section 3 of Héctor A. Chang-Lara, *A Visual Approach
to the Regularity Theory for Fully Nonlinear Elliptic Equations* (`arXiv:2401.14638v2`):

- Dyadic cubes inside the unit cube `[-1/2, 1/2]^n`, their parent/ancestor hierarchy, ball
  containment relations, and nestedness/disjointness properties.
- The dyadic cube decomposition of an open subset of `ℝ^n` intersected with `[-1/2, 1/2]^n`
  (Section 3.2.4), including exact countable additivity of Lebesgue measure on any intersected set.
- Lemma 3.13 (`lem:grow_ink`, Growing Ink-Spots): `growing_ink_spots` proves the measurable-set
  bound with base constant `5^{-n}`, via Lebesgue's density theorem on the closure boundary and
  Vitali's covering lemma on the open complement; `growing_ink_spots_closed` specializes this to
  closed sets `F ⊆ E` with the constant `10^{-n}` stated in `v2`.

All proofs use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2401_14638

open scoped ENNReal NNReal Topology
open Filter MeasureTheory Metric Set

/-! ### Dyadic Cubes inside the Unit Cube -/

section DyadicCubes

variable {n : ℕ}

/-- The center of the `k`-th generation dyadic cube with multi-index `m : Fin n → ℕ` inside
`[-1/2, 1/2]^n`. -/
noncomputable def dyadicCenter (k : ℕ) (m : Fin n → ℕ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i : Fin n => -1 / 2 + ((m i : ℝ) + 1 / 2) * (1 / 2 ^ k))

/-- Definitional unfolding of `dyadicCenter`. -/
theorem dyadicCenter_def (k : ℕ) (m : Fin n → ℕ) :
    dyadicCenter k m =
      WithLp.toLp 2 (fun i : Fin n => -1 / 2 + ((m i : ℝ) + 1 / 2) * (1 / 2 ^ k)) := by
  rw [dyadicCenter]

/-- Coordinate evaluation of `dyadicCenter`. -/
@[simp]
theorem dyadicCenter_ofLp (k : ℕ) (m : Fin n → ℕ) (i : Fin n) :
    (dyadicCenter k m).ofLp i = -1 / 2 + ((m i : ℝ) + 1 / 2) * (1 / 2 ^ k) := by
  rw [dyadicCenter_def]

/-- The open `k`-th generation dyadic cube with multi-index `m`. -/
noncomputable def dyadicOpenCube (k : ℕ) (m : Fin n → ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  openCube (dyadicCenter k m) (1 / 2 ^ k)

/-- The closed `k`-th generation dyadic cube with multi-index `m`. -/
noncomputable def dyadicClosedCube (k : ℕ) (m : Fin n → ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  closedCube (dyadicCenter k m) (1 / 2 ^ k)

/-- Definitional unfolding of `dyadicOpenCube`. -/
theorem dyadicOpenCube_def (k : ℕ) (m : Fin n → ℕ) :
    dyadicOpenCube k m = openCube (dyadicCenter k m) (1 / 2 ^ k) := by
  rw [dyadicOpenCube]

/-- Definitional unfolding of `dyadicClosedCube`. -/
theorem dyadicClosedCube_def (k : ℕ) (m : Fin n → ℕ) :
    dyadicClosedCube k m = closedCube (dyadicCenter k m) (1 / 2 ^ k) := by
  rw [dyadicClosedCube]

/-- Coordinate interval characterization of `dyadicOpenCube`. -/
theorem mem_dyadicOpenCube_iff {k : ℕ} {m : Fin n → ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ dyadicOpenCube k m ↔
      ∀ i : Fin n,
        -1 / 2 + (m i : ℝ) / 2 ^ k < x.ofLp i ∧
          x.ofLp i < -1 / 2 + ((m i : ℝ) + 1) / 2 ^ k := by
  rw [dyadicOpenCube_def, mem_openCube_iff]
  refine forall_congr' fun i => ?_
  rw [dyadicCenter_ofLp, abs_lt]
  have hlo :
      -1 / 2 + ((m i : ℝ) + 1 / 2) * (1 / (2 : ℝ) ^ k) - 1 / (2 : ℝ) ^ k / 2 =
        -1 / 2 + (m i : ℝ) / (2 : ℝ) ^ k := by ring
  have hhi :
      -1 / 2 + ((m i : ℝ) + 1 / 2) * (1 / (2 : ℝ) ^ k) + 1 / (2 : ℝ) ^ k / 2 =
        -1 / 2 + ((m i : ℝ) + 1) / (2 : ℝ) ^ k := by ring
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- Coordinate interval characterization of `dyadicClosedCube`. -/
theorem mem_dyadicClosedCube_iff {k : ℕ} {m : Fin n → ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ dyadicClosedCube k m ↔
      ∀ i : Fin n,
        -1 / 2 + (m i : ℝ) / 2 ^ k ≤ x.ofLp i ∧
          x.ofLp i ≤ -1 / 2 + ((m i : ℝ) + 1) / 2 ^ k := by
  rw [dyadicClosedCube_def, mem_closedCube_iff]
  refine forall_congr' fun i => ?_
  rw [dyadicCenter_ofLp, abs_le]
  have hlo :
      -1 / 2 + ((m i : ℝ) + 1 / 2) * (1 / (2 : ℝ) ^ k) - 1 / (2 : ℝ) ^ k / 2 =
        -1 / 2 + (m i : ℝ) / (2 : ℝ) ^ k := by ring
  have hhi :
      -1 / 2 + ((m i : ℝ) + 1 / 2) * (1 / (2 : ℝ) ^ k) + 1 / (2 : ℝ) ^ k / 2 =
        -1 / 2 + ((m i : ℝ) + 1) / (2 : ℝ) ^ k := by ring
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- The open dyadic cube is open. -/
theorem isOpen_dyadicOpenCube (k : ℕ) (m : Fin n → ℕ) : IsOpen (dyadicOpenCube k m) := by
  rw [dyadicOpenCube_def]
  exact isOpen_openCube _ _

/-- The closed dyadic cube is closed. -/
theorem isClosed_dyadicClosedCube (k : ℕ) (m : Fin n → ℕ) : IsClosed (dyadicClosedCube k m) := by
  rw [dyadicClosedCube_def]
  exact isClosed_closedCube _ _

/-- An open dyadic cube is contained in its closed counterpart. -/
theorem dyadicOpenCube_subset_dyadicClosedCube (k : ℕ) (m : Fin n → ℕ) :
    dyadicOpenCube k m ⊆ dyadicClosedCube k m := by
  rw [dyadicOpenCube_def, dyadicClosedCube_def]
  exact openCube_subset_closedCube _ _

/-- The zeroth-generation dyadic center is the origin. -/
theorem dyadicCenter_zero (m : Fin n → ℕ) (hm : ∀ i, m i < 2 ^ 0) :
    dyadicCenter 0 m = 0 := by
  ext i
  have hmi : m i = 0 := Nat.lt_one_iff.1 (by simpa using hm i)
  simp [hmi]
  norm_num

/-- The parent multi-index in the dyadic hierarchy, obtained by coordinatewise halving. -/
def dyadicParent (m : Fin n → ℕ) : Fin n → ℕ :=
  fun i => m i / 2

/-- Definitional unfolding of `dyadicParent`. -/
theorem dyadicParent_def (m : Fin n → ℕ) : dyadicParent m = fun i => m i / 2 := by
  funext i
  rw [dyadicParent]

/-- Coordinate evaluation of `dyadicParent`. -/
@[simp]
theorem dyadicParent_apply (m : Fin n → ℕ) (i : Fin n) : dyadicParent m i = m i / 2 := by
  rw [dyadicParent_def]

/-- The `d`-th ancestor multi-index in the dyadic hierarchy. -/
def dyadicAncestor (d : ℕ) (m : Fin n → ℕ) : Fin n → ℕ :=
  fun i => m i / 2 ^ d

/-- Definitional unfolding of `dyadicAncestor`. -/
theorem dyadicAncestor_def (d : ℕ) (m : Fin n → ℕ) :
    dyadicAncestor d m = fun i => m i / 2 ^ d := by
  funext i
  rw [dyadicAncestor]

/-- Coordinate evaluation of `dyadicAncestor`. -/
@[simp]
theorem dyadicAncestor_apply (d : ℕ) (m : Fin n → ℕ) (i : Fin n) :
    dyadicAncestor d m i = m i / 2 ^ d := by
  rw [dyadicAncestor_def]

/-- Zero steps of `dyadicAncestor` is the identity. -/
@[simp]
theorem dyadicAncestor_zero (m : Fin n → ℕ) : dyadicAncestor 0 m = m := by
  ext i
  simp

/-- Taking one step of `dyadicAncestor` coincides with `dyadicParent`. -/
@[simp]
theorem dyadicAncestor_one (m : Fin n → ℕ) : dyadicAncestor 1 m = dyadicParent m := by
  ext i
  simp

/-- Successor step for `dyadicAncestor`. -/
theorem dyadicAncestor_succ (d : ℕ) (m : Fin n → ℕ) :
    dyadicAncestor (d + 1) m = dyadicAncestor d (dyadicParent m) := by
  ext i
  simp only [dyadicAncestor_apply, dyadicParent_apply, pow_succ', Nat.div_div_eq_div_mul]

/-- The parent of a valid generation `k + 1` multi-index is a valid generation `k` multi-index. -/
theorem dyadicParent_lt {k : ℕ} {m : Fin n → ℕ} (hm : ∀ i, m i < 2 ^ (k + 1)) :
    ∀ i, dyadicParent m i < 2 ^ k := by
  intro i
  rw [dyadicParent_apply, Nat.div_lt_iff_lt_mul (by decide : 0 < 2)]
  simpa [pow_succ] using hm i

/-- Every valid closed dyadic cube is contained in the closed unit cube `[-1/2, 1/2]^n`. -/
theorem dyadicClosedCube_subset_unit {k : ℕ} {m : Fin n → ℕ} (hm : ∀ i, m i < 2 ^ k) :
    dyadicClosedCube k m ⊆ closedCube 0 1 := by
  intro x hx
  rw [mem_dyadicClosedCube_iff] at hx
  rw [mem_closedCube_iff]
  intro i
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hm1 : ((m i : ℝ) + 1) / (2 : ℝ) ^ k ≤ 1 := by
    rw [div_le_one h2pos]
    exact_mod_cast Nat.succ_le_of_lt (hm i)
  have hm0 : (0 : ℝ) ≤ (m i : ℝ) / (2 : ℝ) ^ k := by positivity
  rw [PiLp.zero_apply, sub_zero, abs_le]
  constructor <;> linarith [(hx i).1, (hx i).2]

/-- Every valid open dyadic cube is contained in the open unit cube `(-1/2, 1/2)^n`. -/
theorem dyadicOpenCube_subset_unit {k : ℕ} {m : Fin n → ℕ} (hm : ∀ i, m i < 2 ^ k) :
    dyadicOpenCube k m ⊆ openCube 0 1 := by
  intro x hx
  rw [mem_dyadicOpenCube_iff] at hx
  rw [mem_openCube_iff]
  intro i
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hm1 : ((m i : ℝ) + 1) / (2 : ℝ) ^ k ≤ 1 := by
    rw [div_le_one h2pos]
    exact_mod_cast Nat.succ_le_of_lt (hm i)
  have hm0 : (0 : ℝ) ≤ (m i : ℝ) / (2 : ℝ) ^ k := by positivity
  rw [PiLp.zero_apply, sub_zero, abs_lt]
  constructor <;> linarith [(hx i).1, (hx i).2]

/-- Every closed dyadic cube is contained in its parent closed dyadic cube. -/
theorem dyadicClosedCube_subset_parent (k : ℕ) (m : Fin n → ℕ) :
    dyadicClosedCube (k + 1) m ⊆ dyadicClosedCube k (dyadicParent m) := by
  intro x hx
  rw [mem_dyadicClosedCube_iff] at hx ⊢
  intro i
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hlo : 2 * ((m i / 2 : ℕ) : ℝ) ≤ (m i : ℝ) := by
    exact_mod_cast Nat.mul_div_le (m i) 2
  have hhi : (m i : ℝ) + 1 ≤ 2 * ((m i / 2 : ℕ) : ℝ) + 2 := by
    have hmod : m i + 1 ≤ 2 * (m i / 2) + 2 := by omega
    exact_mod_cast hmod
  have hdiv1 : ((m i / 2 : ℕ) : ℝ) / (2 : ℝ) ^ k ≤ (m i : ℝ) / (2 : ℝ) ^ (k + 1) := by
    rw [pow_succ, div_le_div_iff₀ h2pos (by positivity)]
    nlinarith
  have hdiv2 : ((m i : ℝ) + 1) / (2 : ℝ) ^ (k + 1) ≤ (((m i / 2 : ℕ) : ℝ) + 1) / (2 : ℝ) ^ k := by
    rw [pow_succ, div_le_div_iff₀ (by positivity) h2pos]
    nlinarith
  simp only [dyadicParent_apply]
  constructor <;> linarith [(hx i).1, (hx i).2]

/-- Every open dyadic cube is contained in its parent open dyadic cube. -/
theorem dyadicOpenCube_subset_parent (k : ℕ) (m : Fin n → ℕ) :
    dyadicOpenCube (k + 1) m ⊆ dyadicOpenCube k (dyadicParent m) := by
  intro x hx
  rw [mem_dyadicOpenCube_iff] at hx ⊢
  intro i
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hlo : 2 * ((m i / 2 : ℕ) : ℝ) ≤ (m i : ℝ) := by
    exact_mod_cast Nat.mul_div_le (m i) 2
  have hhi : (m i : ℝ) + 1 ≤ 2 * ((m i / 2 : ℕ) : ℝ) + 2 := by
    have hmod : m i + 1 ≤ 2 * (m i / 2) + 2 := by omega
    exact_mod_cast hmod
  have hdiv1 : ((m i / 2 : ℕ) : ℝ) / (2 : ℝ) ^ k ≤ (m i : ℝ) / (2 : ℝ) ^ (k + 1) := by
    rw [pow_succ, div_le_div_iff₀ h2pos (by positivity)]
    nlinarith
  have hdiv2 : ((m i : ℝ) + 1) / (2 : ℝ) ^ (k + 1) ≤ (((m i / 2 : ℕ) : ℝ) + 1) / (2 : ℝ) ^ k := by
    rw [pow_succ, div_le_div_iff₀ (by positivity) h2pos]
    nlinarith
  simp only [dyadicParent_apply]
  constructor <;> linarith [(hx i).1, (hx i).2]

/-- Every closed dyadic cube is contained in its `d`-th ancestor closed dyadic cube. -/
theorem dyadicClosedCube_subset_ancestor (k d : ℕ) (m : Fin n → ℕ) :
    dyadicClosedCube (k + d) m ⊆ dyadicClosedCube k (dyadicAncestor d m) := by
  induction d generalizing m with
  | zero => simp
  | succ d ih =>
    rw [dyadicAncestor_succ, ← add_assoc]
    exact (dyadicClosedCube_subset_parent (k + d) m).trans (ih (dyadicParent m))

/-- Every open dyadic cube is contained in its `d`-th ancestor open dyadic cube. -/
theorem dyadicOpenCube_subset_ancestor (k d : ℕ) (m : Fin n → ℕ) :
    dyadicOpenCube (k + d) m ⊆ dyadicOpenCube k (dyadicAncestor d m) := by
  induction d generalizing m with
  | zero => simp
  | succ d ih =>
    rw [dyadicAncestor_succ, ← add_assoc]
    exact (dyadicOpenCube_subset_parent (k + d) m).trans (ih (dyadicParent m))

private theorem dyadicCenter_child_coord_abs (k : ℕ) (m : Fin n → ℕ) (i : Fin n) :
    |(dyadicCenter (k + 1) m).ofLp i - (dyadicCenter k (dyadicParent m)).ofLp i| =
      1 / (2 : ℝ) ^ (k + 2) := by
  rw [dyadicCenter_ofLp, dyadicCenter_ofLp, dyadicParent_apply]
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (k + 2) := by positivity
  rcases Nat.even_or_odd' (m i) with ⟨q, hq | hq⟩
  · have hdiv : m i / 2 = q := by omega
    rw [hdiv, hq]
    push_cast
    have heq :
        -1 / 2 + (2 * (q : ℝ) + 1 / 2) * (1 / 2 ^ (k + 1)) -
          (-1 / 2 + ((q : ℝ) + 1 / 2) * (1 / 2 ^ k)) = -(1 / (2 : ℝ) ^ (k + 2)) := by
      have hp1 : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by ring
      have hp2 : (2 : ℝ) ^ (k + 2) = 4 * (2 : ℝ) ^ k := by ring
      rw [hp1, hp2]
      field_simp
      ring
    rw [heq, abs_neg, abs_of_pos (div_pos one_pos h2pos)]
  · have hdiv : m i / 2 = q := by omega
    rw [hdiv, hq]
    push_cast
    have heq :
        -1 / 2 + (2 * (q : ℝ) + 1 + 1 / 2) * (1 / 2 ^ (k + 1)) -
          (-1 / 2 + ((q : ℝ) + 1 / 2) * (1 / 2 ^ k)) = 1 / (2 : ℝ) ^ (k + 2) := by
      have hp1 : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by ring
      have hp2 : (2 : ℝ) ^ (k + 2) = 4 * (2 : ℝ) ^ k := by ring
      rw [hp1, hp2]
      field_simp
      ring
    rw [heq, abs_of_pos (div_pos one_pos h2pos)]

/-- The Euclidean distance between a dyadic child center and its parent center equals
`√n / 2^(k + 2)`. -/
theorem dyadicCenter_child_dist (k : ℕ) (m : Fin n → ℕ) :
    dist (dyadicCenter (k + 1) m) (dyadicCenter k (dyadicParent m)) =
      Real.sqrt n / (2 : ℝ) ^ (k + 2) := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq]
  have hsum :
      ∑ i : Fin n, ‖(dyadicCenter (k + 1) m - dyadicCenter k (dyadicParent m)).ofLp i‖ ^ 2 =
        (n : ℝ) * (1 / (2 : ℝ) ^ (k + 2)) ^ 2 := by
    have hterm :
        ∀ i : Fin n,
          ‖(dyadicCenter (k + 1) m - dyadicCenter k (dyadicParent m)).ofLp i‖ ^ 2 =
            (1 / (2 : ℝ) ^ (k + 2)) ^ 2 := by
      intro i
      rw [PiLp.sub_apply, Real.norm_eq_abs, dyadicCenter_child_coord_abs]
    simp_rw [hterm]
    simp
  rw [hsum, Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq (by positivity)]
  ring

/-- The parent closed dyadic cube is contained in the concentric triple closed cube around the
child center. -/
theorem dyadicParent_subset_closedCube (k : ℕ) (m : Fin n → ℕ) :
    dyadicClosedCube k (dyadicParent m) ⊆
      closedCube (dyadicCenter (k + 1) m) (3 * (1 / (2 : ℝ) ^ (k + 1))) := by
  intro x hx
  rw [dyadicClosedCube_def, mem_closedCube_iff] at hx
  rw [mem_closedCube_iff]
  intro i
  have h1 := hx i
  have h2 := dyadicCenter_child_coord_abs k m i
  have htri :
      |x.ofLp i - (dyadicCenter (k + 1) m).ofLp i| ≤
        |x.ofLp i - (dyadicCenter k (dyadicParent m)).ofLp i| +
          |(dyadicCenter (k + 1) m).ofLp i - (dyadicCenter k (dyadicParent m)).ofLp i| := by
    calc |x.ofLp i - (dyadicCenter (k + 1) m).ofLp i|
        = |(x.ofLp i - (dyadicCenter k (dyadicParent m)).ofLp i) -
            ((dyadicCenter (k + 1) m).ofLp i - (dyadicCenter k (dyadicParent m)).ofLp i)| := by
          congr 1; ring
      _ ≤ _ := abs_sub _ _
  have hrhs :
      1 / (2 : ℝ) ^ k / 2 + 1 / (2 : ℝ) ^ (k + 2) = 3 * (1 / (2 : ℝ) ^ (k + 1)) / 2 := by
    have hp1 : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by ring
    have hp2 : (2 : ℝ) ^ (k + 2) = 4 * (2 : ℝ) ^ k := by ring
    rw [hp1, hp2]
    field_simp
    ring
  linarith

/-- The parent closed dyadic cube is contained in the closed ball of radius
`3 * 2^{-(k+1)} * √n / 2` around the child center. -/
theorem dyadicParent_subset_closedBall (k : ℕ) (m : Fin n → ℕ) :
    dyadicClosedCube k (dyadicParent m) ⊆
      closedBall (dyadicCenter (k + 1) m) (3 * (1 / (2 : ℝ) ^ (k + 1)) * Real.sqrt n / 2) :=
  (dyadicParent_subset_closedCube k m).trans
    (closedCube_subset_closedBall _ (by positivity))

/-- The rescaled ball of radius `3 * 2^{-k} * √n` around any valid dyadic center is contained in
`B_{3 √n}(0)`. -/
theorem dyadic_ball_subset_big_ball {k : ℕ} {m : Fin n → ℕ} (hm : ∀ i, m i < 2 ^ k) :
    ball (dyadicCenter k m) (3 * (1 / (2 : ℝ) ^ k) * Real.sqrt n) ⊆
      ball (0 : EuclideanSpace ℝ (Fin n)) (3 * Real.sqrt n) := by
  cases k with
  | zero =>
    rw [dyadicCenter_zero m hm]
    simp
  | succ k' =>
    intro x hx
    rw [mem_ball, dist_eq_norm] at hx
    rw [mem_ball, dist_zero_right]
    have hctr_cube : dyadicCenter (k' + 1) m ∈ closedCube (0 : EuclideanSpace ℝ (Fin n)) 1 := by
      refine dyadicClosedCube_subset_unit hm ?_
      rw [dyadicClosedCube_def, mem_closedCube_iff]
      intro i
      simp only [sub_self, abs_zero]
      positivity
    have hctr_norm : ‖dyadicCenter (k' + 1) m‖ ≤ Real.sqrt n / 2 := by
      have hcb := closedCube_subset_closedBall (0 : EuclideanSpace ℝ (Fin n)) zero_le_one hctr_cube
      rw [mem_closedBall, dist_zero_right, one_mul] at hcb
      exact hcb
    have hpow : (1 / (2 : ℝ) ^ (k' + 1)) ≤ 1 / 2 := by
      have hge : (2 : ℝ) ≤ (2 : ℝ) ^ (k' + 1) := by
        calc (2 : ℝ) = (2 : ℝ) ^ 1 := by simp
          _ ≤ (2 : ℝ) ^ (k' + 1) := by
            exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.succ_pos k')
      exact one_div_le_one_div_of_le (by norm_num) hge
    have hrad : 3 * (1 / (2 : ℝ) ^ (k' + 1)) * Real.sqrt n ≤ 3 / 2 * Real.sqrt n := by
      have hsq : 0 ≤ Real.sqrt n := Real.sqrt_nonneg n
      nlinarith
    calc ‖x‖ = ‖(x - dyadicCenter (k' + 1) m) + dyadicCenter (k' + 1) m‖ := by abel_nf
      _ ≤ ‖x - dyadicCenter (k' + 1) m‖ + ‖dyadicCenter (k' + 1) m‖ := norm_add_le _ _
      _ < 3 * (1 / (2 : ℝ) ^ (k' + 1)) * Real.sqrt n + Real.sqrt n / 2 := by linarith
      _ ≤ 3 / 2 * Real.sqrt n + Real.sqrt n / 2 := by linarith
      _ ≤ 3 * Real.sqrt n := by linarith [Real.sqrt_nonneg n]

/-- Two distinct open dyadic cubes of the same generation are disjoint. -/
theorem dyadicOpenCube_disjoint_of_ne {k : ℕ} {m m' : Fin n → ℕ} (hne : m ≠ m') :
    Disjoint (dyadicOpenCube k m) (dyadicOpenCube k m') := by
  rw [Set.disjoint_left]
  intro x hx hx'
  apply hne
  ext i
  rw [mem_dyadicOpenCube_iff] at hx hx'
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have h1 : (m i : ℝ) < (m' i : ℝ) + 1 := by
    have : (m i : ℝ) / (2 : ℝ) ^ k < ((m' i : ℝ) + 1) / (2 : ℝ) ^ k := by
      linarith [(hx i).1, (hx' i).2]
    exact (div_lt_div_iff_of_pos_right h2pos).1 this
  have h2 : (m' i : ℝ) < (m i : ℝ) + 1 := by
    have : (m' i : ℝ) / (2 : ℝ) ^ k < ((m i : ℝ) + 1) / (2 : ℝ) ^ k := by
      linarith [(hx' i).1, (hx i).2]
    exact (div_lt_div_iff_of_pos_right h2pos).1 this
  have h1n : m i < m' i + 1 := by exact_mod_cast h1
  have h2n : m' i < m i + 1 := by exact_mod_cast h2
  omega

/-- If `k₁ ≤ k₂` and `m₁` is not the `(k₂ - k₁)`-th ancestor of `m₂`, then the open dyadic cubes
are disjoint. -/
theorem dyadicOpenCube_disjoint_of_not_ancestor {k₁ k₂ : ℕ} {m₁ m₂ : Fin n → ℕ}
    (hle : k₁ ≤ k₂) (hne : m₁ ≠ dyadicAncestor (k₂ - k₁) m₂) :
    Disjoint (dyadicOpenCube k₁ m₁) (dyadicOpenCube k₂ m₂) := by
  have hsub : dyadicOpenCube k₂ m₂ ⊆ dyadicOpenCube k₁ (dyadicAncestor (k₂ - k₁) m₂) := by
    have heq : k₁ + (k₂ - k₁) = k₂ := Nat.add_sub_of_le hle
    simpa [heq] using dyadicOpenCube_subset_ancestor k₁ (k₂ - k₁) m₂
  exact (dyadicOpenCube_disjoint_of_ne hne).mono_right hsub

/-- Dyadic dichotomy: any two dyadic cubes either have disjoint interiors or one closed cube is
contained in the other. -/
theorem dyadicOpenCube_disjoint_or_subset (k₁ k₂ : ℕ) (m₁ m₂ : Fin n → ℕ) :
    Disjoint (dyadicOpenCube k₁ m₁) (dyadicOpenCube k₂ m₂) ∨
      dyadicClosedCube k₁ m₁ ⊆ dyadicClosedCube k₂ m₂ ∨
      dyadicClosedCube k₂ m₂ ⊆ dyadicClosedCube k₁ m₁ := by
  rcases le_total k₁ k₂ with hle | hle
  · by_cases hanc : m₁ = dyadicAncestor (k₂ - k₁) m₂
    · right; right
      rw [hanc]
      have heq : k₁ + (k₂ - k₁) = k₂ := Nat.add_sub_of_le hle
      simpa [heq] using dyadicClosedCube_subset_ancestor k₁ (k₂ - k₁) m₂
    · left
      exact dyadicOpenCube_disjoint_of_not_ancestor hle hanc
  · by_cases hanc : m₂ = dyadicAncestor (k₁ - k₂) m₁
    · right; left
      rw [hanc]
      have heq : k₂ + (k₁ - k₂) = k₁ := Nat.add_sub_of_le hle
      simpa [heq] using dyadicClosedCube_subset_ancestor k₂ (k₁ - k₂) m₁
    · left
      exact (dyadicOpenCube_disjoint_of_not_ancestor hle hanc).symm

/-- The boundary of a dyadic cube has Lebesgue measure zero. -/
theorem volume_dyadicClosedCube_diff_openCube (k : ℕ) (m : Fin n → ℕ) :
    volume (dyadicClosedCube k m \ dyadicOpenCube k m) = 0 := by
  rw [dyadicClosedCube_def, dyadicOpenCube_def]
  have hℓ : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ k := by positivity
  rw [measure_sdiff (openCube_subset_closedCube _ _)
      (isOpen_openCube _ _).measurableSet.nullMeasurableSet]
  · rw [volume_closedCube _ hℓ, volume_openCube _ hℓ, tsub_self]
  · rw [volume_openCube _ hℓ]
    exact ENNReal.ofReal_ne_top

/-! ### Dyadic Decomposition of an Open Subset of `ℝ^n` -/

/-- The maximal dyadic cube decomposition of `U ∩ [-1/2, 1/2]^n`: selects every dyadic cube
contained in `U` whose parent (when `k ≥ 1`) is not contained in `U`. -/
def dyadicDecomp (U : Set (EuclideanSpace ℝ (Fin n))) :
    Set (Σ k : ℕ, {m : Fin n → ℕ // ∀ i, m i < 2 ^ k}) :=
  {p | dyadicClosedCube p.1 p.2.1 ⊆ U ∧
    ∀ k' : ℕ, p.1 = k' + 1 → ¬ dyadicClosedCube k' (dyadicParent p.2.1) ⊆ U}

/-- Membership characterization for `dyadicDecomp`. -/
@[simp]
theorem mem_dyadicDecomp_iff {U : Set (EuclideanSpace ℝ (Fin n))}
    {p : Σ k : ℕ, {m : Fin n → ℕ // ∀ i, m i < 2 ^ k}} :
    p ∈ dyadicDecomp U ↔
      dyadicClosedCube p.1 p.2.1 ⊆ U ∧
        ∀ k' : ℕ, p.1 = k' + 1 → ¬ dyadicClosedCube k' (dyadicParent p.2.1) ⊆ U :=
  Iff.rfl

/-- Every cube in `dyadicDecomp U` is contained in `U`. -/
theorem dyadicDecomp_subset_open {U : Set (EuclideanSpace ℝ (Fin n))}
    {p : Σ k : ℕ, {m : Fin n → ℕ // ∀ i, m i < 2 ^ k}} (hp : p ∈ dyadicDecomp U) :
    dyadicClosedCube p.1 p.2.1 ⊆ U :=
  hp.1

/-- The parent of every positive-generation cube in `dyadicDecomp U` is not contained in `U`. -/
theorem dyadicDecomp_parent_not_subset {U : Set (EuclideanSpace ℝ (Fin n))}
    {p : Σ k : ℕ, {m : Fin n → ℕ // ∀ i, m i < 2 ^ k}} (hp : p ∈ dyadicDecomp U)
    {k' : ℕ} (hk : p.1 = k' + 1) :
    ¬ dyadicClosedCube k' (dyadicParent p.2.1) ⊆ U :=
  hp.2 k' hk

/-- Open cubes in `dyadicDecomp U` are pairwise disjoint. -/
theorem dyadicDecomp_pairwiseDisjoint (U : Set (EuclideanSpace ℝ (Fin n))) :
    (dyadicDecomp U).PairwiseDisjoint (fun p => dyadicOpenCube p.1 p.2.1) := by
  intro p hp q hq hpq
  change Disjoint (dyadicOpenCube p.1 p.2.1) (dyadicOpenCube q.1 q.2.1)
  rcases lt_trichotomy p.1 q.1 with hlt | heq | hlt
  · refine dyadicOpenCube_disjoint_of_not_ancestor hlt.le ?_
    intro hanc
    have hq_succ : q.1 = (q.1 - 1) + 1 :=
      (Nat.sub_add_cancel (Nat.pos_of_ne_zero (by omega))).symm
    have hpar_sub :
        dyadicClosedCube (q.1 - 1) (dyadicParent q.2.1) ⊆ dyadicClosedCube p.1 p.2.1 := by
      have hd : p.1 + (q.1 - 1 - p.1) = q.1 - 1 := by omega
      have hanc' : dyadicAncestor (q.1 - 1 - p.1) (dyadicParent q.2.1) = p.2.1 := by
        rw [← dyadicAncestor_succ, show q.1 - 1 - p.1 + 1 = q.1 - p.1 by omega, ← hanc]
      rw [← hanc']
      simpa [hd] using dyadicClosedCube_subset_ancestor p.1 (q.1 - 1 - p.1) (dyadicParent q.2.1)
    exact hq.2 (q.1 - 1) hq_succ (hpar_sub.trans hp.1)
  · rcases p with ⟨kp, ⟨mp, hmp⟩⟩
    rcases q with ⟨kq, ⟨mq, hmq⟩⟩
    dsimp only at heq hpq ⊢
    subst heq
    refine dyadicOpenCube_disjoint_of_ne ?_
    intro hm
    apply hpq
    subst hm
    rfl
  · refine (dyadicOpenCube_disjoint_of_not_ancestor hlt.le ?_).symm
    intro hanc
    have hp_succ : p.1 = (p.1 - 1) + 1 :=
      (Nat.sub_add_cancel (Nat.pos_of_ne_zero (by omega))).symm
    have hpar_sub :
        dyadicClosedCube (p.1 - 1) (dyadicParent p.2.1) ⊆ dyadicClosedCube q.1 q.2.1 := by
      have hd : q.1 + (p.1 - 1 - q.1) = p.1 - 1 := by omega
      have hanc' : dyadicAncestor (p.1 - 1 - q.1) (dyadicParent p.2.1) = q.2.1 := by
        rw [← dyadicAncestor_succ, show p.1 - 1 - q.1 + 1 = p.1 - q.1 by omega, ← hanc]
      rw [← hanc']
      simpa [hd] using dyadicClosedCube_subset_ancestor q.1 (p.1 - 1 - q.1) (dyadicParent p.2.1)
    exact hp.2 (p.1 - 1) hp_succ (hpar_sub.trans hq.1)

/-- The union of open cubes in `dyadicDecomp U` is contained in `U ∩ Q₁`. -/
theorem iUnion_dyadicDecomp_openCube_subset (U : Set (EuclideanSpace ℝ (Fin n))) :
    (⋃ p ∈ dyadicDecomp U, dyadicOpenCube p.1 p.2.1) ⊆ U ∩ openCube 0 1 := by
  intro x hx
  rcases mem_iUnion₂.1 hx with ⟨p, hp, hxp⟩
  exact ⟨hp.1 (dyadicOpenCube_subset_dyadicClosedCube _ _ hxp),
    dyadicOpenCube_subset_unit p.2.2 hxp⟩

private theorem exists_dyadicClosedCube_mem {k : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ closedCube 0 1) :
    ∃ m : Fin n → ℕ, (∀ i, m i < 2 ^ k) ∧ x ∈ dyadicClosedCube k m := by
  rw [mem_closedCube_iff] at hx
  let m : Fin n → ℕ := fun i => min ⌊(x.ofLp i + 1 / 2) * (2 : ℝ) ^ k⌋₊ (2 ^ k - 1)
  refine ⟨m, fun i => ?_, ?_⟩
  · have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
    exact lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hpos one_pos)
  · rw [mem_dyadicClosedCube_iff]
    intro i
    have hxi := hx i
    rw [PiLp.zero_apply, sub_zero, abs_le] at hxi
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have ht0 : 0 ≤ (x.ofLp i + 1 / 2) * (2 : ℝ) ^ k := by nlinarith
    have ht1 : (x.ofLp i + 1 / 2) * (2 : ℝ) ^ k ≤ (2 : ℝ) ^ k := by nlinarith
    have hlo : (m i : ℝ) ≤ (x.ofLp i + 1 / 2) * (2 : ℝ) ^ k := by
      have hle : (m i : ℝ) ≤ (⌊(x.ofLp i + 1 / 2) * (2 : ℝ) ^ k⌋₊ : ℝ) :=
        Nat.cast_le.2 (min_le_left _ _)
      exact hle.trans (Nat.floor_le ht0)
    have hhi : (x.ofLp i + 1 / 2) * (2 : ℝ) ^ k ≤ (m i : ℝ) + 1 := by
      by_cases hlt : ⌊(x.ofLp i + 1 / 2) * (2 : ℝ) ^ k⌋₊ ≤ 2 ^ k - 1
      · have hm_eq : m i = ⌊(x.ofLp i + 1 / 2) * (2 : ℝ) ^ k⌋₊ := min_eq_left hlt
        rw [hm_eq]
        exact (Nat.lt_floor_add_one _).le
      · have hm_eq : m i = 2 ^ k - 1 := min_eq_right (le_of_not_ge hlt)
        rw [hm_eq]
        have hcast : ((2 ^ k - 1 : ℕ) : ℝ) + 1 = (2 : ℝ) ^ k := by
          have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
          rw [Nat.cast_sub h1]
          push_cast
          ring
        linarith
    constructor
    · have := (div_le_iff₀ h2pos).2 hlo
      linarith
    · have := (le_div_iff₀ h2pos).2 hhi
      linarith

/-- For an open set `U`, `U ∩ [-1/2, 1/2]^n` is covered by the closed cubes of `dyadicDecomp U`. -/
theorem inter_closedCube_subset_iUnion_dyadicDecomp_closedCube
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) :
    U ∩ closedCube 0 1 ⊆ ⋃ p ∈ dyadicDecomp U, dyadicClosedCube p.1 p.2.1 := by
  intro x ⟨hxU, hxQ⟩
  classical
  rcases Metric.isOpen_iff.1 hU x hxU with ⟨ε, hε, hball⟩
  have hex : ∃ k : ℕ, ∃ m : Fin n → ℕ,
      (∀ i, m i < 2 ^ k) ∧ x ∈ dyadicClosedCube k m ∧ dyadicClosedCube k m ⊆ U := by
    have hlim : Tendsto (fun k : ℕ => (1 / (2 : ℝ) ^ k) * Real.sqrt n) atTop (𝓝 0) := by
      have h0 :
          Tendsto (fun k : ℕ => ((1 / 2 : ℝ) ^ k) * Real.sqrt n) atTop (𝓝 (0 * Real.sqrt n)) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const _
      simpa [one_div_pow] using h0
    rcases (hlim.eventually (gt_mem_nhds hε)).exists with ⟨k, hk⟩
    rcases exists_dyadicClosedCube_mem (k := k) hxQ with ⟨m, hm, hxm⟩
    refine ⟨k, m, hm, hxm, fun y hym => hball ?_⟩
    rw [mem_ball, dist_eq_norm, EuclideanSpace.norm_eq]
    rw [mem_dyadicClosedCube_iff] at hxm hym
    have hsq : ∑ i : Fin n, ‖(y - x).ofLp i‖ ^ 2 ≤ ((1 / (2 : ℝ) ^ k) * Real.sqrt n) ^ 2 := by
      calc ∑ i : Fin n, ‖(y - x).ofLp i‖ ^ 2
          ≤ ∑ _i : Fin n, (1 / (2 : ℝ) ^ k) ^ 2 := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [PiLp.sub_apply, Real.norm_eq_abs]
            have habs : |y.ofLp i - x.ofLp i| ≤ 1 / (2 : ℝ) ^ k := by
              have hsplit :
                  ((m i : ℝ) + 1) / (2 : ℝ) ^ k = (m i : ℝ) / (2 : ℝ) ^ k + 1 / (2 : ℝ) ^ k :=
                add_div _ _ _
              rw [abs_le]
              constructor <;> linarith [(hxm i).1, (hxm i).2, (hym i).1, (hym i).2, hsplit]
            exact sq_le_sq' (by linarith [abs_nonneg (y.ofLp i - x.ofLp i)]) habs
        _ = (n : ℝ) * (1 / (2 : ℝ) ^ k) ^ 2 := by simp
        _ = ((1 / (2 : ℝ) ^ k) * Real.sqrt n) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
            ring
    calc Real.sqrt (∑ i : Fin n, ‖(y - x).ofLp i‖ ^ 2)
        ≤ (1 / (2 : ℝ) ^ k) * Real.sqrt n := Real.sqrt_le_iff.2 ⟨by positivity, hsq⟩
      _ < ε := hk
  let k₀ := Nat.find hex
  rcases Nat.find_spec hex with ⟨m₀, hm₀, hxm₀, hsub₀⟩
  refine mem_iUnion₂.2 ⟨⟨k₀, ⟨m₀, hm₀⟩⟩, ⟨hsub₀, fun k' hk' hpar => ?_⟩, hxm₀⟩
  have hlt : k' < k₀ := by
    dsimp only at hk'
    omega
  have hspec := Nat.find_min hex hlt
  apply hspec
  refine ⟨dyadicParent m₀, dyadicParent_lt (hk' ▸ hm₀), ?_, hpar⟩
  exact dyadicClosedCube_subset_parent k' m₀ (hk' ▸ hxm₀)

/-- Countable additivity of Lebesgue measure on any set intersected with `U ∩ Q₁` along
`dyadicDecomp U`. -/
theorem volume_inter_dyadicDecomp {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    (A : Set (EuclideanSpace ℝ (Fin n))) :
    volume (A ∩ (U ∩ openCube 0 1)) =
      ∑' p : dyadicDecomp U, volume (A ∩ dyadicOpenCube p.1.1 p.1.2.1) := by
  have hsub_open : (⋃ p : dyadicDecomp U, dyadicOpenCube p.1.1 p.1.2.1) ⊆ U ∩ openCube 0 1 := by
    rw [iUnion_coe_set]
    exact iUnion_dyadicDecomp_openCube_subset U
  have hsub_closed : U ∩ openCube 0 1 ⊆ ⋃ p : dyadicDecomp U, dyadicClosedCube p.1.1 p.1.2.1 := by
    rw [iUnion_coe_set]
    exact (inter_subset_inter_right U (openCube_subset_closedCube 0 1)).trans
      (inter_closedCube_subset_iUnion_dyadicDecomp_closedCube hU)
  have hnull_bdry :
      volume (⋃ p : dyadicDecomp U, dyadicClosedCube p.1.1 p.1.2.1 \
        dyadicOpenCube p.1.1 p.1.2.1) = 0 :=
    measure_iUnion_null fun p => volume_dyadicClosedCube_diff_openCube p.1.1 p.1.2.1
  have hdiff_sub :
      (U ∩ openCube 0 1) \ (⋃ p : dyadicDecomp U, dyadicOpenCube p.1.1 p.1.2.1) ⊆
        ⋃ p : dyadicDecomp U, dyadicClosedCube p.1.1 p.1.2.1 \ dyadicOpenCube p.1.1 p.1.2.1 := by
    intro x ⟨hx, hxnot⟩
    rcases mem_iUnion.1 (hsub_closed hx) with ⟨p, hxp⟩
    refine mem_iUnion.2 ⟨p, hxp, fun hxo => hxnot (mem_iUnion.2 ⟨p, hxo⟩)⟩
  have hmu_eq :
      (volume.restrict A) (U ∩ openCube 0 1) =
        (volume.restrict A) (⋃ p : dyadicDecomp U, dyadicOpenCube p.1.1 p.1.2.1) := by
    refine le_antisymm ?_ (measure_mono hsub_open)
    have hcov : U ∩ openCube 0 1 ⊆
        (⋃ p : dyadicDecomp U, dyadicOpenCube p.1.1 p.1.2.1) ∪
          ((U ∩ openCube 0 1) \ (⋃ p : dyadicDecomp U, dyadicOpenCube p.1.1 p.1.2.1)) :=
      fun x hx => by by_cases h : x ∈ ⋃ p : dyadicDecomp U, dyadicOpenCube p.1.1 p.1.2.1 <;>
        tauto
    have hnull_r :
        (volume.restrict A)
          ((U ∩ openCube 0 1) \ (⋃ p : dyadicDecomp U, dyadicOpenCube p.1.1 p.1.2.1)) = 0 := by
      refine measure_mono_null hdiff_sub ?_
      rw [← le_zero_iff]
      exact (Measure.restrict_le_self _).trans hnull_bdry.le
    calc (volume.restrict A) (U ∩ openCube 0 1)
        ≤ (volume.restrict A) (⋃ p : dyadicDecomp U, dyadicOpenCube p.1.1 p.1.2.1) +
            (volume.restrict A)
              ((U ∩ openCube 0 1) \ (⋃ p : dyadicDecomp U, dyadicOpenCube p.1.1 p.1.2.1)) :=
          (measure_mono hcov).trans (measure_union_le _ _)
      _ = (volume.restrict A) (⋃ p : dyadicDecomp U, dyadicOpenCube p.1.1 p.1.2.1) := by
          rw [hnull_r, add_zero]
  have hdisj :
      Pairwise
        (Function.onFun Disjoint fun p : dyadicDecomp U => dyadicOpenCube p.1.1 p.1.2.1) := by
    intro p q hpq
    exact dyadicDecomp_pairwiseDisjoint U p.2 q.2 (fun h => hpq (Subtype.ext h))
  have hsum :
      (volume.restrict A) (⋃ p : dyadicDecomp U, dyadicOpenCube p.1.1 p.1.2.1) =
        ∑' p : dyadicDecomp U, (volume.restrict A) (dyadicOpenCube p.1.1 p.1.2.1) :=
    measure_iUnion hdisj fun p => (isOpen_dyadicOpenCube _ _).measurableSet
  have hLHS :
      (volume.restrict A) (U ∩ openCube 0 1) = volume (A ∩ (U ∩ openCube 0 1)) := by
    rw [Measure.restrict_apply (hU.inter (isOpen_openCube 0 1)).measurableSet, inter_comm]
  have hRHS :
      ∀ p : dyadicDecomp U,
        (volume.restrict A) (dyadicOpenCube p.1.1 p.1.2.1) =
          volume (A ∩ dyadicOpenCube p.1.1 p.1.2.1) := fun p => by
    rw [Measure.restrict_apply (isOpen_dyadicOpenCube _ _).measurableSet, inter_comm]
  rw [← hLHS, hmu_eq, hsum]
  simp_rw [hRHS]

/-- Bundled dyadic cube decomposition of an open subset `U` intersected with the unit cube. -/
theorem dyadic_decomposition_open_subset {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) :
    ∃ s : Set (Σ k : ℕ, {m : Fin n → ℕ // ∀ i, m i < 2 ^ k}),
      (∀ p ∈ s, dyadicClosedCube p.1 p.2.1 ⊆ U) ∧
      (∀ p ∈ s, ∀ k', p.1 = k' + 1 → ¬ dyadicClosedCube k' (dyadicParent p.2.1) ⊆ U) ∧
      s.PairwiseDisjoint (fun p => dyadicOpenCube p.1 p.2.1) ∧
      (⋃ p ∈ s, dyadicOpenCube p.1 p.2.1) ⊆ U ∩ openCube 0 1 ∧
      U ∩ closedCube 0 1 ⊆ ⋃ p ∈ s, dyadicClosedCube p.1 p.2.1 ∧
      ∀ A : Set (EuclideanSpace ℝ (Fin n)),
        volume (A ∩ (U ∩ openCube 0 1)) = ∑' p : s, volume (A ∩ dyadicOpenCube p.1.1 p.1.2.1) :=
  ⟨dyadicDecomp U,
    fun _ hp => dyadicDecomp_subset_open hp,
    fun _ hp _ hk => dyadicDecomp_parent_not_subset hp hk,
    dyadicDecomp_pairwiseDisjoint U,
    iUnion_dyadicDecomp_openCube_subset U,
    inter_closedCube_subset_iUnion_dyadicDecomp_closedCube hU,
    volume_inter_dyadicDecomp hU⟩

end DyadicCubes

/-! ### Lemma 3.13 (`lem:grow_ink`): Growing Ink-Spots Covering Lemma -/

section GrowingInkSpots

variable {n : ℕ}

private theorem volume_ball_eq_volume_closedBall [Nonempty (Fin n)]
    (x : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    volume (ball x r) = volume (closedBall x r) := by
  rw [EuclideanSpace.volume_ball, EuclideanSpace.volume_closedBall]

private theorem volume_closedBall_mul [Nonempty (Fin n)] (x : EuclideanSpace ℝ (Fin n)) {c r : ℝ}
    (hc : 0 ≤ c) :
    volume (closedBall x (c * r)) = ENNReal.ofReal (c ^ n) * volume (ball x r) := by
  rw [EuclideanSpace.volume_closedBall, EuclideanSpace.volume_ball, Fintype.card_fin,
    ENNReal.ofReal_mul hc, mul_pow, ENNReal.ofReal_pow hc, mul_assoc]

private theorem volume_ball_tendsto_right [Nonempty (Fin n)]
    (x : EuclideanSpace ℝ (Fin n)) (r₀ : ℝ) :
    Tendsto (fun γ : ℝ => volume (ball x (r₀ + γ / 6))) (𝓝[>] 0) (𝓝 (volume (ball x r₀))) := by
  simp_rw [EuclideanSpace.volume_ball, Fintype.card_fin]
  have hlin : Tendsto (fun γ : ℝ => r₀ + γ / 6) (𝓝[>] 0) (𝓝 r₀) := by
    have h : Tendsto (fun γ : ℝ => γ) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using tendsto_const_nhds.add (h.div_const 6)
  have hof : Tendsto (fun γ : ℝ => ENNReal.ofReal (r₀ + γ / 6)) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal r₀)) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlin
  have hpow : Tendsto (fun γ : ℝ => ENNReal.ofReal (r₀ + γ / 6) ^ n) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal r₀ ^ n)) :=
    (ENNReal.continuous_pow n).continuousAt.tendsto.comp hof
  exact ENNReal.Tendsto.mul_const hpow (Or.inr ENNReal.ofReal_ne_top)

private theorem volume_inter_ball_of_density_limit [Nonempty (Fin n)]
    {E : Set (EuclideanSpace ℝ (Fin n))}
    {x : EuclideanSpace ℝ (Fin n)} {r₀ γ₀ η : ℝ} (hγ₀ : 0 < γ₀)
    (hbound : ∀ γ ∈ Set.Ioo 0 γ₀,
      ENNReal.ofReal η * volume (ball x (r₀ + γ / 6)) ≤ volume (E ∩ ball x (r₀ + γ / 6))) :
    ENNReal.ofReal η * volume (ball x r₀) ≤ volume (E ∩ ball x r₀) := by
  have hfin : volume (ball x r₀) ≠ ⊤ := measure_ball_lt_top.ne
  have hlim :
      Tendsto (fun γ : ℝ =>
        volume (E ∩ ball x r₀) + (volume (ball x (r₀ + γ / 6)) - volume (ball x r₀)))
        (𝓝[>] 0) (𝓝 (volume (E ∩ ball x r₀))) := by
    have hsub :
        Tendsto (fun γ : ℝ => volume (ball x (r₀ + γ / 6)) - volume (ball x r₀))
          (𝓝[>] 0) (𝓝 0) := by
      have h :=
        ENNReal.Tendsto.sub (volume_ball_tendsto_right x r₀) tendsto_const_nhds (Or.inr hfin)
      rwa [tsub_self] at h
    simpa using tendsto_const_nhds.add hsub
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT hγ₀] with γ hγ
  have hsub_ball : ball x r₀ ⊆ ball x (r₀ + γ / 6) := ball_subset_ball (by linarith [hγ.1])
  have hcov : E ∩ ball x (r₀ + γ / 6) ⊆
      (E ∩ ball x r₀) ∪ (ball x (r₀ + γ / 6) \ ball x r₀) := by
    intro y ⟨hyE, hyB⟩
    by_cases hy0 : y ∈ ball x r₀
    · exact Or.inl ⟨hyE, hy0⟩
    · exact Or.inr ⟨hyB, hy0⟩
  calc ENNReal.ofReal η * volume (ball x r₀)
      ≤ ENNReal.ofReal η * volume (ball x (r₀ + γ / 6)) := by
        gcongr
    _ ≤ volume (E ∩ ball x (r₀ + γ / 6)) := hbound γ hγ
    _ ≤ volume (E ∩ ball x r₀) + volume (ball x (r₀ + γ / 6) \ ball x r₀) :=
        (measure_mono hcov).trans (measure_union_le _ _)
    _ = volume (E ∩ ball x r₀) + (volume (ball x (r₀ + γ / 6)) - volume (ball x r₀)) := by
        rw [measure_sdiff hsub_ball measurableSet_ball.nullMeasurableSet hfin]

/-- **Growing Ink-spots Lemma** (measurable-set form of Lemma 3.13, `lem:grow_ink`, with sharp
base constant `5^{-n}`): if measurable sets `F ⊆ E` satisfy `\overline{B_{1/7}(0)} ∩ F ≠ ∅`
and every ball `B_r(x₀) ⊆ B_1(0)` whose half-ball meets `F` has `E`-density at least `η` in
`B_{r/6}(x₀)`, then `|(E \ F) ∩ B_{1/7}(0)| ≥ 5^{-n} η |B_{1/7}(0) \ F|`. -/
theorem growing_ink_spots {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    {F E : Set (EuclideanSpace ℝ (Fin n))} (hF : MeasurableSet F) (hE : MeasurableSet E)
    (hFE : F ⊆ E) (hne : (closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 7) ∩ F).Nonempty)
    (hdens : ∀ x₀ : EuclideanSpace ℝ (Fin n), ∀ r > 0, ball x₀ r ⊆ ball 0 1 →
      (closedBall x₀ (r / 2) ∩ F).Nonempty →
      ENNReal.ofReal η * volume (ball x₀ (1 / 6 * r)) ≤ volume (E ∩ ball x₀ (1 / 6 * r))) :
    ENNReal.ofReal ((5 : ℝ)⁻¹ ^ n * η) * volume (ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 7) \ F) ≤
      volume ((E \ F) ∩ ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 7)) := by
  by_cases hn : n = 0
  · subst hn
    rcases hne with ⟨y₀, _, hy₀F⟩
    have hemp : ball (0 : EuclideanSpace ℝ (Fin 0)) (1 / 7) \ F = ∅ := by
      ext x
      simp only [Set.mem_sdiff, mem_empty_iff_false, iff_false, not_and, not_not]
      intro _
      rwa [Subsingleton.elim x y₀]
    rw [hemp]
    simp
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  let B₁ : Set (EuclideanSpace ℝ (Fin n)) := ball 0 (1 / 7)
  let U₁ : Set (EuclideanSpace ℝ (Fin n)) := B₁ \ closure F
  let U₂ : Set (EuclideanSpace ℝ (Fin n)) := (B₁ \ F) ∩ closure F
  have hU₁_open : IsOpen U₁ := isOpen_ball.sdiff isClosed_closure
  have hU₁_meas : MeasurableSet U₁ := hU₁_open.measurableSet
  have hU₂_meas : MeasurableSet U₂ :=
    (measurableSet_ball.diff hF).inter isClosed_closure.measurableSet
  have hdisjU : Disjoint U₁ U₂ := by
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    exact hx₁.2 hx₂.2
  have hunionU : U₁ ∪ U₂ = B₁ \ F := by
    ext x
    constructor
    · rintro (⟨hxB, hxc⟩ | ⟨⟨hxB, hxF⟩, _⟩)
      · exact ⟨hxB, fun hxF => hxc (subset_closure hxF)⟩
      · exact ⟨hxB, hxF⟩
    · rintro ⟨hxB, hxF⟩
      by_cases hxc : x ∈ closure F
      · exact Or.inr ⟨⟨hxB, hxF⟩, hxc⟩
      · exact Or.inl ⟨hxB, hxc⟩
  have hEF_union : (E \ F) ∩ B₁ = (E ∩ U₁) ∪ (E ∩ U₂) := by
    rw [← inter_union_distrib_left, hunionU]
    ext x
    simp only [mem_inter_iff, Set.mem_sdiff]
    tauto
  have hdisjEU : Disjoint (E ∩ U₁) (E ∩ U₂) :=
    hdisjU.mono inter_subset_right inter_subset_right
  -- Part A: Lebesgue density theorem on `U₂ = (B_{1/7} \ F) ∩ closure F`.
  have hpartA : volume (E ∩ U₂) = volume U₂ := by
    let S : Set (EuclideanSpace ℝ (Fin n)) := U₂ \ E
    have hS_null : volume S = 0 := by
      have hae :=
        IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div (μ := (volume : Measure _)) S 1
      have hnone : ∀ x₀ ∈ S, ¬ Tendsto
          (fun s : ℝ => volume (S ∩ closedBall x₀ s) / volume (closedBall x₀ s))
          (𝓝[>] 0) (𝓝 1) := by
        intro x₀ hx₀ hlim
        have hxB : x₀ ∈ B₁ := hx₀.1.1.1
        have hxc : x₀ ∈ closure F := hx₀.1.2
        have hle_ev :
            ∀ᶠ s : ℝ in 𝓝[>] 0,
              volume (S ∩ closedBall x₀ s) / volume (closedBall x₀ s) ≤
                ENNReal.ofReal (1 - η) := by
          filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 7)] with s hs
          have hs0 : 0 < s := hs.1
          have hr_pos : 0 < 6 * s := by linarith
          have hball_sub : ball x₀ (6 * s) ⊆ ball 0 1 := by
            intro y hy
            rw [mem_ball, dist_zero_right]
            rw [mem_ball, dist_eq_norm] at hy
            rw [mem_ball, dist_zero_right] at hxB
            calc ‖y‖ = ‖(y - x₀) + x₀‖ := by abel_nf
              _ ≤ ‖y - x₀‖ + ‖x₀‖ := norm_add_le _ _
              _ < 6 * s + 1 / 7 := by linarith
              _ < 1 := by linarith [hs.2]
          have hmeet : (closedBall x₀ (6 * s / 2) ∩ F).Nonempty := by
            have hnhds : ball x₀ (6 * s / 2) ∈ 𝓝 x₀ :=
              Metric.ball_mem_nhds x₀ (by linarith)
            rcases mem_closure_iff_nhds.1 hxc _ hnhds with ⟨z, hzB, hzF⟩
            exact ⟨z, ball_subset_closedBall hzB, hzF⟩
          have hd := hdens x₀ (6 * s) hr_pos hball_sub hmeet
          have h16 : (1 / 6 : ℝ) * (6 * s) = s := by ring
          rw [h16] at hd
          have hvol_eq : volume (ball x₀ s) = volume (closedBall x₀ s) :=
            volume_ball_eq_volume_closedBall x₀ s
          have hvol_ne_top : volume (closedBall x₀ s) ≠ ⊤ := measure_closedBall_lt_top.ne
          have hvol_ne_zero : volume (closedBall x₀ s) ≠ 0 :=
            (measure_closedBall_pos volume x₀ hs0).ne'
          have hdisj_SE : Disjoint (S ∩ closedBall x₀ s) (E ∩ ball x₀ s) := by
            rw [Set.disjoint_left]
            intro y hyS hyE
            exact hyS.1.2 hyE.1
          have hsub_cb : (S ∩ closedBall x₀ s) ∪ (E ∩ ball x₀ s) ⊆ closedBall x₀ s :=
            union_subset inter_subset_right (inter_subset_right.trans ball_subset_closedBall)
          have hadd :
              volume (S ∩ closedBall x₀ s) + volume (E ∩ ball x₀ s) ≤
                volume (closedBall x₀ s) := by
            rw [← measure_union hdisj_SE (hE.inter measurableSet_ball)]
            exact measure_mono hsub_cb
          have hsum_one :
              ENNReal.ofReal (1 - η) * volume (closedBall x₀ s) +
                ENNReal.ofReal η * volume (closedBall x₀ s) = volume (closedBall x₀ s) := by
            rw [← add_mul, ← ENNReal.ofReal_add (by linarith) hη0.le, sub_add_cancel,
              ENNReal.ofReal_one, one_mul]
          have hle_mul :
              volume (S ∩ closedBall x₀ s) ≤
                ENNReal.ofReal (1 - η) * volume (closedBall x₀ s) := by
            have h1 :
                volume (S ∩ closedBall x₀ s) + ENNReal.ofReal η * volume (closedBall x₀ s) ≤
                  ENNReal.ofReal (1 - η) * volume (closedBall x₀ s) +
                    ENNReal.ofReal η * volume (closedBall x₀ s) := by
              rw [hsum_one]
              exact (add_le_add le_rfl (hvol_eq ▸ hd)).trans hadd
            have hfin_eta : ENNReal.ofReal η * volume (closedBall x₀ s) ≠ ⊤ :=
              ENNReal.mul_ne_top ENNReal.ofReal_ne_top hvol_ne_top
            exact (ENNReal.add_le_add_iff_right hfin_eta).1 h1
          exact (ENNReal.div_le_iff_le_mul (Or.inl hvol_ne_zero) (Or.inl hvol_ne_top)).2 hle_mul
        have h1le : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1 - η) := le_of_tendsto hlim hle_ev
        have hlt1 : ENNReal.ofReal (1 - η) < 1 := by
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.2 (by linarith)
        exact not_le_of_gt hlt1 h1le
      have hae_false : ∀ᵐ x₀ ∂volume.restrict S, False := by
        filter_upwards [hae, ae_restrict_mem (hU₂_meas.diff hE)] with x₀ hx₀ hxS
        have hlim := hx₀ (fun _ : ℝ => x₀) (fun s : ℝ => s) tendsto_id (by
          filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
          exact mem_closedBall_self (by linarith))
        exact hnone x₀ hxS hlim
      have hzero : (volume.restrict S) univ = 0 := by
        simpa [ae_iff] using hae_false
      simpa [Measure.restrict_apply_univ] using hzero
    have hU₂_split : U₂ = (E ∩ U₂) ∪ S := by
      ext x
      by_cases hxE : x ∈ E <;> simp [S, hxE]
    have hdisj_EU₂ : Disjoint (E ∩ U₂) S := by
      rw [Set.disjoint_left]
      intro x hx1 hx2
      exact hx2.2 hx1.1
    calc volume (E ∩ U₂) = volume (E ∩ U₂) + volume S := by rw [hS_null, add_zero]
      _ = volume ((E ∩ U₂) ∪ S) := (measure_union hdisj_EU₂ (hU₂_meas.diff hE)).symm
      _ = volume U₂ := by rw [← hU₂_split]
  -- Part B: Geometric Vitali covering on `U₁ = B_{1/7} \ closure F`.
  have hpartB :
      ENNReal.ofReal ((5 : ℝ)⁻¹ ^ n * η) * volume U₁ ≤ volume (E ∩ U₁) := by
    rcases hne with ⟨y₀, hy₀B, hy₀F⟩
    have hFne : F.Nonempty := ⟨y₀, hy₀F⟩
    let rad : EuclideanSpace ℝ (Fin n) → ℝ := fun x₀ => Metric.infDist x₀ F / 2
    let ctr : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun x₀ =>
      if x₀ = 0 then 0 else (1 - Metric.infDist x₀ F / (2 * ‖x₀‖)) • x₀
    have hrad_pos : ∀ x₀ ∈ U₁, 0 < rad x₀ := by
      intro x₀ hx₀
      have hd0 : 0 < Metric.infDist x₀ F :=
        (Metric.infDist_pos_iff_notMem_closure hFne).1 hx₀.2
      dsimp only [rad]
      linarith
    have hdist_le : ∀ x₀ ∈ U₁, Metric.infDist x₀ F ≤ ‖x₀‖ + 1 / 7 := by
      intro x₀ _
      rw [mem_closedBall, dist_zero_right] at hy₀B
      calc Metric.infDist x₀ F ≤ dist x₀ y₀ := Metric.infDist_le_dist_of_mem hy₀F
        _ ≤ dist x₀ 0 + dist 0 y₀ := dist_triangle x₀ 0 y₀
        _ = ‖x₀‖ + ‖y₀‖ := by rw [dist_zero_right, dist_zero_left]
        _ ≤ ‖x₀‖ + 1 / 7 := by linarith
    have hrad_le : ∀ x₀ ∈ U₁, rad x₀ ≤ 1 / 7 := by
      intro x₀ hx₀
      have hxB : ‖x₀‖ < 1 / 7 := by simpa [B₁, mem_ball, dist_zero_right] using hx₀.1
      have hd := hdist_le x₀ hx₀
      dsimp only [rad]
      linarith
    have hmem_cb : ∀ x₀ ∈ U₁, x₀ ∈ closedBall (ctr x₀) (rad x₀) := by
      intro x₀ hx₀
      rw [mem_closedBall, dist_eq_norm]
      by_cases hx0 : x₀ = 0
      · subst hx0
        simp only [ctr, ↓reduceIte, sub_self, norm_zero]
        exact (hrad_pos 0 hx₀).le
      · simp only [ctr, hx0, ↓reduceIte]
        have hnx : 0 < ‖x₀‖ := norm_pos_iff.2 hx0
        have hdiff :
            x₀ - (1 - Metric.infDist x₀ F / (2 * ‖x₀‖)) • x₀ =
              (Metric.infDist x₀ F / (2 * ‖x₀‖)) • x₀ := by
          rw [sub_smul, one_smul]
          abel
        have hcoeff_nn : 0 ≤ Metric.infDist x₀ F / (2 * ‖x₀‖) :=
          div_nonneg Metric.infDist_nonneg (by positivity)
        rw [hdiff, norm_smul, Real.norm_of_nonneg hcoeff_nn]
        have hcancel : Metric.infDist x₀ F / (2 * ‖x₀‖) * ‖x₀‖ = Metric.infDist x₀ F / 2 := by
          field_simp [hnx.ne']
        rw [hcancel]
    have hctr_plus : ∀ x₀ ∈ U₁, ‖ctr x₀‖ + rad x₀ ≤ 1 / 7 := by
      intro x₀ hx₀
      have hxB : ‖x₀‖ < 1 / 7 := by simpa [B₁, mem_ball, dist_zero_right] using hx₀.1
      have hd := hdist_le x₀ hx₀
      by_cases hx0 : x₀ = 0
      · subst hx0
        simp only [ctr, ↓reduceIte, norm_zero, zero_add]
        rw [norm_zero, zero_add] at hd
        dsimp only [rad]
        linarith
      · simp only [ctr, hx0, ↓reduceIte]
        have hnx : 0 < ‖x₀‖ := norm_pos_iff.2 hx0
        have hnorm_ctr : ‖(1 - Metric.infDist x₀ F / (2 * ‖x₀‖)) • x₀‖ =
            |‖x₀‖ - Metric.infDist x₀ F / 2| := by
          rw [norm_smul, Real.norm_eq_abs]
          calc |1 - Metric.infDist x₀ F / (2 * ‖x₀‖)| * ‖x₀‖
              = |1 - Metric.infDist x₀ F / (2 * ‖x₀‖)| * |‖x₀‖| := by rw [abs_of_pos hnx]
            _ = |(1 - Metric.infDist x₀ F / (2 * ‖x₀‖)) * ‖x₀‖| := (abs_mul _ _).symm
            _ = |‖x₀‖ - Metric.infDist x₀ F / 2| := by
                congr 1
                field_simp [hnx.ne']
        rw [hnorm_ctr]
        dsimp only [rad]
        rcases le_or_gt (Metric.infDist x₀ F / 2) ‖x₀‖ with hle | hgt
        · rw [abs_of_nonneg (by linarith)]
          linarith
        · rw [abs_of_neg (by linarith)]
          linarith
    have hball_sub_U₁ : ∀ x₀ ∈ U₁, ball (ctr x₀) (rad x₀) ⊆ U₁ := by
      intro x₀ hx₀ y hy
      have hcp := hctr_plus x₀ hx₀
      rw [mem_ball, dist_eq_norm] at hy
      have hyB : y ∈ B₁ := by
        rw [mem_ball, dist_zero_right]
        calc ‖y‖ = ‖(y - ctr x₀) + ctr x₀‖ := by abel_nf
          _ ≤ ‖y - ctr x₀‖ + ‖ctr x₀‖ := norm_add_le _ _
          _ < rad x₀ + ‖ctr x₀‖ := by linarith
          _ ≤ 1 / 7 := by linarith
      have hy_not_cl : y ∉ closure F := by
        intro hyc
        have hdist_yx₀ : dist y x₀ < Metric.infDist x₀ F := by
          have hcx : dist (ctr x₀) x₀ ≤ rad x₀ := by
            rw [dist_comm]
            exact mem_closedBall.1 (hmem_cb x₀ hx₀)
          have hyc' : dist y (ctr x₀) < rad x₀ := by rwa [dist_eq_norm]
          calc dist y x₀ ≤ dist y (ctr x₀) + dist (ctr x₀) x₀ := dist_triangle _ _ _
            _ < rad x₀ + rad x₀ := by linarith
            _ = Metric.infDist x₀ F := by dsimp only [rad]; ring
        have hge : Metric.infDist x₀ F ≤ dist x₀ y := by
          rw [← Metric.infDist_closure]
          exact Metric.infDist_le_dist_of_mem hyc
        rw [dist_comm] at hge
        linarith
      exact ⟨hyB, hy_not_cl⟩
    have hball_dens : ∀ x₀ ∈ U₁,
        ENNReal.ofReal η * volume (ball (ctr x₀) (rad x₀)) ≤
          volume (E ∩ ball (ctr x₀) (rad x₀)) := by
      intro x₀ hx₀
      have hxB : ‖x₀‖ < 1 / 7 := by simpa [B₁, mem_ball, dist_zero_right] using hx₀.1
      have hd := hdist_le x₀ hx₀
      have hrad0 : 0 < rad x₀ := hrad_pos x₀ hx₀
      have hctr_lt : ‖ctr x₀‖ < 1 / 7 := by linarith [hctr_plus x₀ hx₀]
      have hd_lt : Metric.infDist x₀ F < 2 / 7 := by linarith
      let γ₀ : ℝ := 1 - (‖ctr x₀‖ + 6 * rad x₀)
      have hγ₀ : 0 < γ₀ := by
        dsimp only [γ₀, rad]
        linarith
      refine volume_inter_ball_of_density_limit hγ₀ (fun γ hγ => ?_)
      have hrγ_pos : 0 < 6 * rad x₀ + γ := by linarith [hγ.1]
      have hball_sub1 : ball (ctr x₀) (6 * rad x₀ + γ) ⊆ ball 0 1 := by
        intro y hy
        rw [mem_ball, dist_zero_right]
        rw [mem_ball, dist_eq_norm] at hy
        calc ‖y‖ = ‖(y - ctr x₀) + ctr x₀‖ := by abel_nf
          _ ≤ ‖y - ctr x₀‖ + ‖ctr x₀‖ := norm_add_le _ _
          _ < (6 * rad x₀ + γ) + ‖ctr x₀‖ := by linarith
          _ < 1 := by dsimp only [γ₀] at hγ; linarith [hγ.2]
      have hmeet_γ : (closedBall (ctr x₀) ((6 * rad x₀ + γ) / 2) ∩ F).Nonempty := by
        have hlt_inf : Metric.infDist x₀ F < Metric.infDist x₀ F + γ / 2 := by linarith [hγ.1]
        rcases (Metric.infDist_lt_iff hFne).1 hlt_inf with ⟨z, hzF, hdz⟩
        refine ⟨z, ?_, hzF⟩
        rw [mem_closedBall]
        have hcx : dist x₀ (ctr x₀) ≤ rad x₀ := mem_closedBall.1 (hmem_cb x₀ hx₀)
        calc dist z (ctr x₀) ≤ dist z x₀ + dist x₀ (ctr x₀) := dist_triangle _ _ _
          _ = dist x₀ z + dist x₀ (ctr x₀) := by rw [dist_comm]
          _ ≤ (Metric.infDist x₀ F + γ / 2) + rad x₀ := by linarith
          _ = (6 * rad x₀ + γ) / 2 := by dsimp only [rad]; ring
      have hd_γ := hdens (ctr x₀) (6 * rad x₀ + γ) hrγ_pos hball_sub1 hmeet_γ
      have h16 : (1 / 6 : ℝ) * (6 * rad x₀ + γ) = rad x₀ + γ / 6 := by ring
      rwa [h16] at hd_γ
    rcases Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall
        U₁ ctr rad (1 / 7) hrad_le 5 (by norm_num) with ⟨u, hu_sub, hu_disj, hu_cov⟩
    have hu_ball_disj : u.PairwiseDisjoint (fun a => ball (ctr a) (rad a)) :=
      hu_disj.mono fun _ => ball_subset_closedBall
    have hu_count : u.Countable :=
      hu_ball_disj.countable_of_isOpen (fun _ _ => isOpen_ball)
        (fun a ha => Metric.nonempty_ball.2 (hrad_pos a (hu_sub ha)))
    have : Countable u := hu_count.to_subtype
    have hU₁_cov : U₁ ⊆ ⋃ b : u, closedBall (ctr b.1) (5 * rad b.1) := by
      intro x₀ hx₀
      rcases hu_cov x₀ hx₀ with ⟨b, hb, hsub⟩
      exact mem_iUnion.2 ⟨⟨b, hb⟩, hsub (hmem_cb x₀ hx₀)⟩
    have hdisj_Eu :
        Pairwise (Function.onFun Disjoint fun b : u => E ∩ ball (ctr b.1) (rad b.1)) := by
      intro a b hab
      have hne_ab : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
      exact (hu_ball_disj a.2 b.2 hne_ab).mono inter_subset_right inter_subset_right
    have hunion_sub : (⋃ b : u, E ∩ ball (ctr b.1) (rad b.1)) ⊆ E ∩ U₁ :=
      iUnion_subset fun b => inter_subset_inter_right E (hball_sub_U₁ b.1 (hu_sub b.2))
    calc ENNReal.ofReal ((5 : ℝ)⁻¹ ^ n * η) * volume U₁
        ≤ ENNReal.ofReal ((5 : ℝ)⁻¹ ^ n * η) *
            volume (⋃ b : u, closedBall (ctr b.1) (5 * rad b.1)) := by
          gcongr
      _ ≤ ENNReal.ofReal ((5 : ℝ)⁻¹ ^ n * η) *
            ∑' b : u, volume (closedBall (ctr b.1) (5 * rad b.1)) := by
          gcongr
          exact measure_iUnion_le _
      _ = ∑' b : u,
            ENNReal.ofReal ((5 : ℝ)⁻¹ ^ n * η) * volume (closedBall (ctr b.1) (5 * rad b.1)) := by
          rw [← ENNReal.tsum_mul_left]
      _ = ∑' b : u, ENNReal.ofReal η * volume (ball (ctr b.1) (rad b.1)) := by
          refine tsum_congr fun b => ?_
          rw [volume_closedBall_mul (ctr b.1) (by norm_num),
            ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          have hcanc : (5 : ℝ)⁻¹ ^ n * η * 5 ^ n = η := by
            rw [mul_right_comm, ← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow, one_mul]
          rw [hcanc]
      _ ≤ ∑' b : u, volume (E ∩ ball (ctr b.1) (rad b.1)) :=
          tsum_le_tsum fun b => hball_dens b.1 (hu_sub b.2)
      _ = volume (⋃ b : u, E ∩ ball (ctr b.1) (rad b.1)) :=
          (measure_iUnion hdisj_Eu fun _ => hE.inter measurableSet_ball).symm
      _ ≤ volume (E ∩ U₁) := measure_mono hunion_sub
  -- Combine Part A and Part B.
  have hcoeff_le_one : ENNReal.ofReal ((5 : ℝ)⁻¹ ^ n * η) ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have h5 : (5 : ℝ)⁻¹ ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    nlinarith
  calc ENNReal.ofReal ((5 : ℝ)⁻¹ ^ n * η) * volume (B₁ \ F)
      = ENNReal.ofReal ((5 : ℝ)⁻¹ ^ n * η) * (volume U₁ + volume U₂) := by
        rw [← hunionU, measure_union hdisjU hU₂_meas]
    _ = ENNReal.ofReal ((5 : ℝ)⁻¹ ^ n * η) * volume U₁ +
          ENNReal.ofReal ((5 : ℝ)⁻¹ ^ n * η) * volume U₂ := mul_add _ _ _
    _ ≤ volume (E ∩ U₁) + volume (E ∩ U₂) := by
        refine add_le_add hpartB ?_
        calc ENNReal.ofReal ((5 : ℝ)⁻¹ ^ n * η) * volume U₂
            ≤ 1 * volume U₂ := by gcongr
          _ = volume (E ∩ U₂) := by rw [one_mul, hpartA]
    _ = volume ((E \ F) ∩ B₁) := by
        rw [hEF_union, measure_union hdisjEU (hE.inter hU₂_meas)]

/-- **Lemma 3.13 (`lem:grow_ink`, Growing Ink-spots Lemma)**: for `η ∈ (0, 1)` and closed sets
`F ⊆ E ⊆ ℝ^n` such that `\overline{B_{1/7}(0)} ∩ F ≠ ∅` and every ball `B_r(x₀) ⊆ B_1(0)`
with `\overline{B_{r/2}(x₀)} ∩ F ≠ ∅` satisfies `|E ∩ B_{r/6}(x₀)| ≥ η |B_{r/6}(x₀)|`,
we have `|(E \ F) ∩ B_{1/7}(0)| ≥ 10^{-n} η |B_{1/7}(0) \ F|`. -/
theorem growing_ink_spots_closed {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    {F E : Set (EuclideanSpace ℝ (Fin n))} (hF : IsClosed F) (hE : IsClosed E)
    (hFE : F ⊆ E) (hne : (closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / 7) ∩ F).Nonempty)
    (hdens : ∀ x₀ : EuclideanSpace ℝ (Fin n), ∀ r > 0, ball x₀ r ⊆ ball 0 1 →
      (closedBall x₀ (r / 2) ∩ F).Nonempty →
      ENNReal.ofReal η * volume (ball x₀ (1 / 6 * r)) ≤ volume (E ∩ ball x₀ (1 / 6 * r))) :
    ENNReal.ofReal ((10 : ℝ)⁻¹ ^ n * η) *
        volume (ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 7) \ F) ≤
      volume ((E \ F) ∩ ball (0 : EuclideanSpace ℝ (Fin n)) (1 / 7)) := by
  have h5 := growing_ink_spots hη0 hη1 hF.measurableSet hE.measurableSet hFE hne hdens
  have hle : (10 : ℝ)⁻¹ ^ n * η ≤ (5 : ℝ)⁻¹ ^ n * η := by
    have hpow : (10 : ℝ)⁻¹ ^ n ≤ (5 : ℝ)⁻¹ ^ n :=
      pow_le_pow_left₀ (by norm_num) (by norm_num) n
    exact mul_le_mul_of_nonneg_right hpow hη0.le
  exact (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hle) zero_le).trans h5

end GrowingInkSpots

end Papers.arxiv_2401_14638
