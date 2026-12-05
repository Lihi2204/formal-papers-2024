module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Cirelli, Pablo Groisman, Ruojun
   Huang, Hernán Vivas, "Scaling Limit of the Kuramoto Model on Random Geometric Graphs",
   arXiv:2402.15311, https://arxiv.org/abs/2402.15311, DOI: https://doi.org/10.1137/24m1641518.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Topology.Covering.AddCircle
import TauCeti.Topology.Covering.Convex

/-!
# Flat Torus, Periodic Tiling, Pseudo-Periodic Functions, and Covering-Space Lifting

Formalizes $\mathbb{T}^d = (\mathbb{R}/2\pi\mathbb{Z})^d$ with its $L^2$ quotient metric,
periodic tiling by $\Lambda_d = [0, 2\pi]^d$ and $\Lambda'_d = [-1, 2\pi+1]^d$, componentwise
modulo $[y] = y \bmod 2\pi$, closest periodic copies $x^i_j$, pseudo-periodic and periodic
functions, continuous twisted states, and the lifting and descent lemmas (`lem:winding`).

## Main declarations

- `FlatTorus`, `flatTorus_dist_eq`, `torusQuot`, `isQuotientMap_torusQuot`, `torusQuot_eq_iff`:
  flat torus and open quotient map.
- `periodShift`, `basisPeriod`, `torusBox`, `torusBoxEnlarged`, `torusQuot_surjOn_torusBox`:
  lattice shifts and compact convex fundamental boxes.
- `torusMod`, `torusMod_mem_torusBox`, `torusQuot_torusMod`, `measurable_torusMod`:
  measurable componentwise reduction modulo $2\pi$.
- `closestCopy`, `norm_sub_closestCopy_eq_dist`, `closestCopy_unique_of_lt_pi`,
  `periodShift_eq_of_norm_lt_pi`: closest copies.
- `IsPseudoPeriodicWith`, `IsPseudoPeriodic`, `IsPeriodicTorus`, `linearTilt`, `twistedState`,
  `twistedStateLift`: pseudo-periodic and periodic functions, linear tilts, twisted states, and
  `[Nontrivial]` witnesses on $\mathbb{R}^1$.
- `exists_continuous_lift_flatTorus`, `existsUnique_continuous_descend_flatTorus`,
  `exists_continuous_lift_time_flatTorus`, `existsUnique_continuous_descend_time_flatTorus`:
  lifting and descent (`lem:winding`).

## Source correspondence (`main_black.tex`)

- Lines 267--280: `FlatTorus`, `flatTorus_dist_eq`, `torusQuot`,
  `torusBox`, `periodShift`, `closestCopy`, `norm_sub_closestCopy_eq_dist`,
  `closestCopy_unique_of_lt_pi`, `periodShift_eq_of_norm_lt_pi`.
- Lines 331--335: `torusMod`, `torusMod_mem_torusBox`, `torusQuot_torusMod`.
- Lines 352--355: `twistedState`, `twistedStateLift`.
- Lines 374--380: `IsPseudoPeriodicWith`, `IsPseudoPeriodic`,
  `IsPeriodicTorus`.
- Lines 382--398: `exists_continuous_lift_flatTorus`,
  `existsUnique_continuous_descend_flatTorus`, `exists_continuous_lift_time_flatTorus`,
  `existsUnique_continuous_descend_time_flatTorus`.
- Lines 415--431: `IsPseudoPeriodicWith.sub_linearTilt_isPeriodicTorus`,
  `IsPseudoPeriodicWith.fderiv_periodic`, `winding_independent_of_time`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function Metric Set Topology
open scoped BigOperators

namespace Papers.arxiv_2402_15311

/-! ### Flat torus, lattice shifts, quotient map, and fundamental boxes -/

/-- The $d$-dimensional flat torus $\mathbb{T}^d = (\mathbb{R}/2\pi\mathbb{Z})^d$ equipped with
the $L^2$ product metric of the quotient circle metric on each coordinate. -/
abbrev FlatTorus (d : ℕ) : Type := PiLp 2 (fun _ : Fin d ↦ AddCircle (2 * Real.pi))

section TorusGeometry

variable {d : ℕ}

/-- Distance on `FlatTorus d` is the $L^2$ combination of coordinatewise distances mod $2\pi$. -/
theorem flatTorus_dist_eq (x y : FlatTorus d) :
    dist x y = √(∑ i : Fin d, dist (x i) (y i) ^ 2) := PiLp.dist_eq_of_L2 x y

/-- Squared distance formula on `FlatTorus d`. -/
theorem flatTorus_dist_sq_eq (x y : FlatTorus d) :
    dist x y ^ 2 = ∑ i : Fin d, dist (x i) (y i) ^ 2 := PiLp.dist_sq_eq_of_L2 x y

private lemma addCircle_two_pi_dist_eq (a b : ℝ) :
    dist (a : AddCircle (2 * Real.pi)) (b : AddCircle (2 * Real.pi)) =
      |(a - b) - 2 * Real.pi * (round ((a - b) / (2 * Real.pi)) : ℝ)| := by
  rw [dist_eq_norm, ← AddCircle.coe_sub, AddCircle.norm_eq, inv_mul_eq_div,
    mul_comm _ (2 * Real.pi)]

private lemma addCircle_two_pi_dist_le_pi (u v : AddCircle (2 * Real.pi)) : dist u v ≤ Real.pi := by
  rw [dist_eq_norm]
  have h := AddCircle.norm_le_half_period (2 * Real.pi) Real.two_pi_pos.ne' (x := u - v)
  rwa [abs_of_pos Real.two_pi_pos, mul_div_cancel_left₀ _ two_ne_zero] at h

/-- The flat torus `FlatTorus d` is compact for every $d \in \mathbb{N}$. -/
theorem compactSpace_flatTorus (d : ℕ) : CompactSpace (FlatTorus d) := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  exact (PiLp.homeomorph 2 (fun _ : Fin d ↦ AddCircle (2 * Real.pi))).symm.compactSpace

/-- Lattice shift $2\pi m \in \mathbb{R}^d$ associated with $m : \mathrm{Fin}\,d \to \mathbb{Z}$. -/
noncomputable def periodShift (m : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ 2 * Real.pi * (m i : ℝ)
theorem periodShift_def (m : Fin d → ℤ) :
    periodShift m = WithLp.toLp 2 fun i ↦ 2 * Real.pi * (m i : ℝ) := rfl
@[simp, grind =] theorem periodShift_apply (m : Fin d → ℤ) (i : Fin d) :
    periodShift m i = 2 * Real.pi * (m i : ℝ) := rfl
@[simp] theorem periodShift_zero : periodShift (0 : Fin d → ℤ) = 0 := by ext i; simp
@[simp] theorem periodShift_add (m₁ m₂ : Fin d → ℤ) :
    periodShift (m₁ + m₂) = periodShift m₁ + periodShift m₂ := by ext i; simp [mul_add]
@[simp] theorem periodShift_neg (m : Fin d → ℤ) :
    periodShift (-m) = -periodShift m := by ext i; simp
@[simp] theorem periodShift_sub (m₁ m₂ : Fin d → ℤ) :
    periodShift (m₁ - m₂) = periodShift m₁ - periodShift m₂ := by ext i; simp [mul_sub]

/-- Canonical basis period $2\pi \vec e_\ell \in \mathbb{R}^d$. -/
noncomputable def basisPeriod (ℓ : Fin d) : EuclideanSpace ℝ (Fin d) :=
  (2 * Real.pi) • EuclideanSpace.single ℓ 1
theorem basisPeriod_def (ℓ : Fin d) :
    basisPeriod ℓ = (2 * Real.pi) • EuclideanSpace.single ℓ 1 := rfl
@[simp, grind =] theorem basisPeriod_apply (ℓ i : Fin d) :
    basisPeriod ℓ i = if i = ℓ then 2 * Real.pi else 0 := by
  classical simp [basisPeriod_def, PiLp.single_apply]

/-- Integer scaling of a lattice shift vector. -/
theorem periodShift_zsmul (c : ℤ) (m : Fin d → ℤ) :
    periodShift (c • m) = (c : ℝ) • periodShift m := by ext i; simp [mul_left_comm]
/-- A single-coordinate lattice shift is an integer multiple of `basisPeriod`. -/
theorem periodShift_single (ℓ : Fin d) (z : ℤ) :
    periodShift (Pi.single ℓ z) = (z : ℝ) • basisPeriod ℓ := by
  classical ext i; by_cases hi : i = ℓ <;> simp [hi, mul_comm]
/-- Expansion of `periodShift m` in the basis periods $2\pi \vec e_\ell$. -/
theorem periodShift_eq_sum (m : Fin d → ℤ) :
    periodShift m = ∑ ℓ : Fin d, (m ℓ : ℝ) • basisPeriod ℓ := by
  ext i; simp [Finset.sum_apply, mul_comm]
/-- The lattice shift map $m \mapsto 2\pi m$ is injective. -/
theorem periodShift_injective : Function.Injective (periodShift (d := d)) := by
  intro m₁ m₂ h; ext i
  have hi : (2 * Real.pi) * (m₁ i : ℝ) = (2 * Real.pi) * (m₂ i : ℝ) := by
    simpa [periodShift_apply] using congr_fun (congr_arg WithLp.ofLp h) i
  exact Int.cast_injective (mul_left_cancel₀ Real.two_pi_pos.ne' hi)
@[simp] theorem periodShift_inj {m₁ m₂ : Fin d → ℤ} :
    periodShift m₁ = periodShift m₂ ↔ m₁ = m₂ := periodShift_injective.eq_iff
@[simp] theorem periodShift_eq_zero_iff {m : Fin d → ℤ} :
    periodShift m = 0 ↔ m = 0 := by rw [← periodShift_zero, periodShift_inj]

/-- Canonical quotient map $q : \mathbb{R}^d \to \mathbb{T}^d$ reducing coordinates mod $2\pi$. -/
noncomputable def torusQuot (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) : FlatTorus d :=
  WithLp.toLp 2 fun i ↦ (x i : AddCircle (2 * Real.pi))
theorem torusQuot_def (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    torusQuot d x = WithLp.toLp 2 fun i ↦ (x i : AddCircle (2 * Real.pi)) := rfl
@[simp, grind =] theorem torusQuot_apply (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    torusQuot d x i = (x i : AddCircle (2 * Real.pi)) := rfl
@[simp] theorem torusQuot_zero (d : ℕ) : torusQuot d 0 = 0 := by ext i; rfl
@[simp] theorem torusQuot_add (d : ℕ) (x y : EuclideanSpace ℝ (Fin d)) :
    torusQuot d (x + y) = torusQuot d x + torusQuot d y := by
  ext i; exact AddCircle.coe_add (2 * Real.pi) (x i) (y i)
@[simp] theorem torusQuot_neg (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    torusQuot d (-x) = -torusQuot d x := by ext i; exact AddCircle.coe_neg (2 * Real.pi)
@[simp] theorem torusQuot_sub (d : ℕ) (x y : EuclideanSpace ℝ (Fin d)) :
    torusQuot d (x - y) = torusQuot d x - torusQuot d y := by
  ext i; exact AddCircle.coe_sub (2 * Real.pi) (x i) (y i)

/-- The torus quotient map $q : \mathbb{R}^d \to \mathbb{T}^d$ is continuous. -/
@[continuity, fun_prop] theorem continuous_torusQuot (d : ℕ) : Continuous (torusQuot d) :=
  (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun i ↦
    (AddCircle.continuous_mk' (2 * Real.pi)).comp (PiLp.continuous_apply 2 _ i)

/-- The torus quotient map $q : \mathbb{R}^d \to \mathbb{T}^d$ is an open quotient map. -/
theorem isOpenQuotientMap_torusQuot (d : ℕ) : IsOpenQuotientMap (torusQuot d) := by
  have hpi : IsOpenQuotientMap (Pi.map fun _ : Fin d ↦
      (QuotientAddGroup.mk : ℝ → AddCircle (2 * Real.pi))) :=
    IsOpenQuotientMap.piMap fun _ ↦ QuotientAddGroup.isOpenQuotientMap_mk
  have hcomp : torusQuot d =
      (PiLp.homeomorph 2 (fun _ : Fin d ↦ AddCircle (2 * Real.pi))).symm ∘
        (Pi.map fun _ : Fin d ↦ (QuotientAddGroup.mk : ℝ → AddCircle (2 * Real.pi))) ∘
        PiLp.homeomorph 2 (fun _ : Fin d ↦ ℝ) := by ext x i; rfl
  rw [hcomp]
  exact ((PiLp.homeomorph 2 _).symm.isOpenQuotientMap.comp hpi).comp
    (PiLp.homeomorph 2 _).isOpenQuotientMap

/-- The torus quotient map $q : \mathbb{R}^d \to \mathbb{T}^d$ is a topological quotient map. -/
theorem isQuotientMap_torusQuot (d : ℕ) : IsQuotientMap (torusQuot d) :=
  (isOpenQuotientMap_torusQuot d).isQuotientMap
/-- The torus quotient map $q : \mathbb{R}^d \to \mathbb{T}^d$ is surjective. -/
theorem torusQuot_surjective (d : ℕ) : Function.Surjective (torusQuot d) :=
  (isQuotientMap_torusQuot d).surjective

@[simp] theorem torusQuot_periodShift (d : ℕ) (m : Fin d → ℤ) :
    torusQuot d (periodShift m) = 0 := by
  ext i; rw [torusQuot_apply, PiLp.zero_apply, AddCircle.coe_eq_zero_iff]
  exact ⟨m i, by simp [zsmul_eq_mul, mul_comm]⟩
@[simp] theorem torusQuot_basisPeriod (d : ℕ) (ℓ : Fin d) :
    torusQuot d (basisPeriod ℓ) = 0 := by
  rw [← one_smul ℝ (basisPeriod ℓ), ← Int.cast_one, ← periodShift_single, torusQuot_periodShift]
/-- The torus quotient map is invariant under arbitrary lattice shifts $2\pi m$. -/
theorem torusQuot_add_period (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) (m : Fin d → ℤ) :
    torusQuot d (x + periodShift m) = torusQuot d x := by
  rw [torusQuot_add, torusQuot_periodShift, add_zero]
/-- The torus quotient map is invariant under shifting by a coordinate period $2\pi e_\ell$. -/
theorem torusQuot_add_basisPeriod (d : ℕ) (x : EuclideanSpace ℝ (Fin d)) (ℓ : Fin d) :
    torusQuot d (x + basisPeriod ℓ) = torusQuot d x := by
  rw [torusQuot_add, torusQuot_basisPeriod, add_zero]

/-- Two points in $\mathbb{R}^d$ have equal torus projections iff they differ by $2\pi m$. -/
theorem torusQuot_eq_iff (d : ℕ) (x y : EuclideanSpace ℝ (Fin d)) :
    torusQuot d x = torusQuot d y ↔
      ∃ m : Fin d → ℤ, ∀ i, y i - x i = 2 * Real.pi * (m i : ℝ) := by
  refine ⟨fun h ↦ ?_, fun ⟨m, hm⟩ ↦ ?_⟩
  · have hc : ∀ i : Fin d, ∃ k : ℤ, y i - x i = 2 * Real.pi * (k : ℝ) := fun i ↦ by
      have hi : ((y i - x i : ℝ) : AddCircle (2 * Real.pi)) = 0 := by
        rw [AddCircle.coe_sub, sub_eq_zero]
        exact (congr_fun (congr_arg WithLp.ofLp h) i).symm
      rcases (AddCircle.coe_eq_zero_iff (2 * Real.pi)).mp hi with ⟨k, hk⟩
      exact ⟨k, by rw [← hk, zsmul_eq_mul, mul_comm]⟩
    exact ⟨fun i ↦ (hc i).choose, fun i ↦ (hc i).choose_spec⟩
  · have hy : y = x + periodShift m := by
      ext i; simp only [PiLp.add_apply, periodShift_apply]; linarith [hm i]
    rw [hy, torusQuot_add_period]

/-- Vector form of `torusQuot_eq_iff`: $q(x) = q(y)$ iff $y - x = 2\pi m$. -/
theorem torusQuot_eq_iff_sub_eq_periodShift (d : ℕ) (x y : EuclideanSpace ℝ (Fin d)) :
    torusQuot d x = torusQuot d y ↔ ∃ m : Fin d → ℤ, y - x = periodShift m := by
  rw [torusQuot_eq_iff]
  exact exists_congr fun m ↦ by simp [PiLp.ext_iff, PiLp.sub_apply, periodShift_apply]

/-- Coordinatewise flat-torus distance on `torusQuot d` equals distance to the closest integer
multiple of $2\pi$. -/
theorem dist_torusQuot_coord (x y : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    dist (torusQuot d x i) (torusQuot d y i) =
      |(x i - y i) - 2 * Real.pi * (round ((x i - y i) / (2 * Real.pi)) : ℝ)| :=
  addCircle_two_pi_dist_eq (x i) (y i)

/-- Explicit flat-torus distance formula on `torusQuot d`. -/
theorem dist_torusQuot_eq (x y : EuclideanSpace ℝ (Fin d)) :
    dist (torusQuot d x) (torusQuot d y) =
      √(∑ i : Fin d,
        |(x i - y i) - 2 * Real.pi * (round ((x i - y i) / (2 * Real.pi)) : ℝ)| ^ 2) := by
  rw [flatTorus_dist_eq]
  refine congrArg Real.sqrt (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [dist_torusQuot_coord]

/-- The quotient map `torusQuot d` is $1$-Lipschitz. -/
theorem dist_torusQuot_le_norm_sub (d : ℕ) (x y : EuclideanSpace ℝ (Fin d)) :
    dist (torusQuot d x) (torusQuot d y) ≤ ‖x - y‖ := by
  rw [flatTorus_dist_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
  have hi : dist (torusQuot d x i) (torusQuot d y i) ≤ ‖(x - y) i‖ := by
    rw [torusQuot_apply, torusQuot_apply, addCircle_two_pi_dist_eq, PiLp.sub_apply,
      Real.norm_eq_abs]
    have h0 := Real.two_pi_pos
    have hmul := mul_le_mul_of_nonneg_left (round_le ((x i - y i) / (2 * Real.pi)) 0) h0.le
    rw [← abs_of_pos h0, ← abs_mul, ← abs_mul] at hmul
    simpa [mul_sub, mul_div_cancel₀ _ h0.ne'] using hmul
  have hd : 0 ≤ dist (torusQuot d x i) (torusQuot d y i) := dist_nonneg
  exact sq_le_sq' (by linarith [norm_nonneg ((x - y) i)]) hi

/-- Fundamental box $\Lambda_d = [0, 2\pi]^d \subset \mathbb{R}^d$. -/
def torusBox (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, x i ∈ Set.Icc 0 (2 * Real.pi)}
theorem torusBox_def (d : ℕ) :
    torusBox d = {x | ∀ i, x i ∈ Set.Icc 0 (2 * Real.pi)} := rfl
@[simp, grind =] theorem mem_torusBox_iff {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ torusBox d ↔ ∀ i, 0 ≤ x i ∧ x i ≤ 2 * Real.pi := Iff.rfl

/-- $1$-enlarged fundamental box $\Lambda'_d = [-1, 2\pi+1]^d \subset \mathbb{R}^d$. -/
def torusBoxEnlarged (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, x i ∈ Set.Icc (-1) (2 * Real.pi + 1)}
theorem torusBoxEnlarged_def (d : ℕ) :
    torusBoxEnlarged d = {x | ∀ i, x i ∈ Set.Icc (-1) (2 * Real.pi + 1)} := rfl
@[simp, grind =] theorem mem_torusBoxEnlarged_iff {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ torusBoxEnlarged d ↔ ∀ i, -1 ≤ x i ∧ x i ≤ 2 * Real.pi + 1 := Iff.rfl

private lemma isCompact_box_aux (a b : ℝ) :
    IsCompact {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Icc a b} := by
  have hset : {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Icc a b} =
      (PiLp.homeomorph 2 (fun _ : Fin d ↦ ℝ)).symm ''
        (Set.univ.pi fun _ : Fin d ↦ Set.Icc a b) := by
    ext x
    exact ⟨fun hx ↦ ⟨WithLp.ofLp x, fun i _ ↦ hx i, rfl⟩, fun ⟨y, hy, h⟩ i ↦ h ▸ hy i trivial⟩
  rw [hset]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
    (PiLp.homeomorph 2 (fun _ : Fin d ↦ ℝ)).symm.continuous

/-- The fundamental box $\Lambda_d = [0, 2\pi]^d$ is compact. -/
theorem isCompact_torusBox (d : ℕ) : IsCompact (torusBox d) := isCompact_box_aux 0 (2 * Real.pi)
/-- The enlarged box $\Lambda'_d = [-1, 2\pi+1]^d$ is compact. -/
theorem isCompact_torusBoxEnlarged (d : ℕ) : IsCompact (torusBoxEnlarged d) :=
  isCompact_box_aux (-1) (2 * Real.pi + 1)
/-- The fundamental box $\Lambda_d = [0, 2\pi]^d$ is convex. -/
theorem convex_torusBox (d : ℕ) : Convex ℝ (torusBox d) :=
  fun _ hx _ hy _ _ hc₁ hc₂ hsum i ↦ (convex_Icc 0 (2 * Real.pi)) (hx i) (hy i) hc₁ hc₂ hsum
/-- The enlarged box $\Lambda'_d = [-1, 2\pi+1]^d$ is convex. -/
theorem convex_torusBoxEnlarged (d : ℕ) : Convex ℝ (torusBoxEnlarged d) :=
  fun _ hx _ hy _ _ hc₁ hc₂ hsum i ↦
    (convex_Icc (-1) (2 * Real.pi + 1)) (hx i) (hy i) hc₁ hc₂ hsum
/-- $\Lambda_d \subseteq \Lambda'_d$. -/
theorem torusBox_subset_enlarged (d : ℕ) : torusBox d ⊆ torusBoxEnlarged d :=
  fun _ hx i ↦ ⟨by linarith [(hx i).1], by linarith [(hx i).2]⟩
/-- The fundamental box $\Lambda_d$ is nonempty. -/
theorem torusBox_nonempty (d : ℕ) : (torusBox d).Nonempty :=
  ⟨0, fun _ ↦ ⟨le_rfl, Real.two_pi_pos.le⟩⟩
/-- The enlarged fundamental box $\Lambda'_d$ is nonempty. -/
theorem torusBoxEnlarged_nonempty (d : ℕ) : (torusBoxEnlarged d).Nonempty :=
  (torusBox_nonempty d).mono (torusBox_subset_enlarged d)

/-- Componentwise modulo operation $[y] = y \bmod 2\pi \in [0, 2\pi)^d$. -/
noncomputable def torusMod (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ x i - 2 * Real.pi * (Int.floor (x i / (2 * Real.pi)) : ℝ)
theorem torusMod_def (x : EuclideanSpace ℝ (Fin d)) :
    torusMod x =
      WithLp.toLp 2 fun i ↦ x i - 2 * Real.pi * (Int.floor (x i / (2 * Real.pi)) : ℝ) := rfl
@[simp, grind =] theorem torusMod_apply (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    torusMod x i = x i - 2 * Real.pi * (Int.floor (x i / (2 * Real.pi)) : ℝ) := rfl

/-- Every coordinate of `torusMod x` lies in $[0, 2\pi)$. -/
theorem torusMod_coord_mem_Ico (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    torusMod x i ∈ Set.Ico 0 (2 * Real.pi) := by
  rw [torusMod_apply, Set.mem_Ico, mul_comm (2 * Real.pi)]
  exact ⟨Int.sub_floor_div_mul_nonneg (x i) Real.two_pi_pos,
    Int.sub_floor_div_mul_lt (x i) Real.two_pi_pos⟩

/-- Every componentwise modulo point `[x]` lies in $\Lambda_d = [0, 2\pi]^d$. -/
theorem torusMod_mem_torusBox (x : EuclideanSpace ℝ (Fin d)) : torusMod x ∈ torusBox d :=
  fun i ↦ Set.Ico_subset_Icc_self (torusMod_coord_mem_Ico x i)

/-- The difference $x - [x]$ is a lattice shift $2\pi m$. -/
theorem torusMod_sub_eq_period (x : EuclideanSpace ℝ (Fin d)) :
    ∃ m : Fin d → ℤ, x - torusMod x = periodShift m :=
  ⟨fun i ↦ ⌊x i / (2 * Real.pi)⌋, by ext i; simp [torusMod_apply, periodShift_apply]⟩

@[simp] theorem torusQuot_torusMod (x : EuclideanSpace ℝ (Fin d)) :
    torusQuot d (torusMod x) = torusQuot d x := by
  rcases torusMod_sub_eq_period x with ⟨m, hm⟩
  have hx : x = torusMod x + periodShift m := by rw [← hm, add_sub_cancel]
  conv_rhs => rw [hx, torusQuot_add_period]

/-- On $[0, 2\pi)^d$, `torusMod` acts as the identity. -/
theorem torusMod_eq_self_of_mem_Ico {x : EuclideanSpace ℝ (Fin d)}
    (hx : ∀ i, x i ∈ Set.Ico 0 (2 * Real.pi)) : torusMod x = x := by
  ext i
  have hfloor : ⌊x i / (2 * Real.pi)⌋ = 0 := by
    rw [Int.floor_eq_zero_iff, Set.mem_Ico]
    exact ⟨div_nonneg (hx i).1 Real.two_pi_pos.le, (div_lt_one Real.two_pi_pos).mpr (hx i).2⟩
  simp [torusMod_apply, hfloor]

@[simp] theorem torusMod_add_periodShift (x : EuclideanSpace ℝ (Fin d)) (m : Fin d → ℤ) :
    torusMod (x + periodShift m) = torusMod x := by
  ext i
  have hdiv : (x i + 2 * Real.pi * (m i : ℝ)) / (2 * Real.pi) =
      x i / (2 * Real.pi) + (m i : ℝ) := by field_simp [Real.two_pi_pos.ne']
  simp only [torusMod_apply, PiLp.add_apply, periodShift_apply, hdiv, Int.floor_add_intCast,
    Int.cast_add]; ring

@[simp] theorem torusMod_idem (x : EuclideanSpace ℝ (Fin d)) :
    torusMod (torusMod x) = torusMod x := torusMod_eq_self_of_mem_Ico (torusMod_coord_mem_Ico x)

/-- Componentwise modulo reduction `torusMod` is Borel measurable. -/
theorem measurable_torusMod : Measurable (torusMod (d := d)) := by
  refine (WithLp.measurable_toLp 2 (Fin d → ℝ)).comp (measurable_pi_iff.mpr fun i ↦ ?_)
  have hi : Measurable fun x : EuclideanSpace ℝ (Fin d) ↦ x i :=
    (PiLp.continuous_apply 2 _ i).measurable
  exact hi.sub (measurable_const.mul
    (measurable_from_top.comp (Int.measurable_floor.comp (hi.div_const _))))

/-- The torus quotient map maps $\Lambda_d = [0, 2\pi]^d$ surjectively onto $\mathbb{T}^d$. -/
theorem torusQuot_surjOn_torusBox (d : ℕ) : Set.SurjOn (torusQuot d) (torusBox d) Set.univ := by
  intro z _; rcases torusQuot_surjective d z with ⟨x, rfl⟩
  exact ⟨torusMod x, torusMod_mem_torusBox x, torusQuot_torusMod x⟩

/-! ### Closest periodic copy (`rmk:tor-dist`) -/

/-- Closest periodic copy $x^i_j$ of $y$ relative to $x$: lattice translate $y + 2\pi m$
minimizing Euclidean distance to $x$. -/
noncomputable def closestCopy (x y : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ y i + 2 * Real.pi * (round ((x i - y i) / (2 * Real.pi)) : ℝ)
theorem closestCopy_def (x y : EuclideanSpace ℝ (Fin d)) :
    closestCopy x y =
      WithLp.toLp 2 fun i ↦ y i + 2 * Real.pi * (round ((x i - y i) / (2 * Real.pi)) : ℝ) := rfl
@[simp, grind =] theorem closestCopy_apply (x y : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    closestCopy x y i = y i + 2 * Real.pi * (round ((x i - y i) / (2 * Real.pi)) : ℝ) := rfl

/-- `closestCopy x y` differs from `y` by an integer period shift. -/
theorem closestCopy_sub_eq_periodShift (x y : EuclideanSpace ℝ (Fin d)) :
    ∃ m : Fin d → ℤ, closestCopy x y - y = periodShift m :=
  ⟨fun i ↦ round ((x i - y i) / (2 * Real.pi)),
    by ext i; simp [closestCopy_apply, periodShift_apply]⟩

@[simp] theorem torusQuot_closestCopy (x y : EuclideanSpace ℝ (Fin d)) :
    torusQuot d (closestCopy x y) = torusQuot d y := by
  rcases closestCopy_sub_eq_periodShift x y with ⟨m, hm⟩
  have hcopy : closestCopy x y = y + periodShift m := by rw [← hm, add_sub_cancel]
  rw [hcopy, torusQuot_add_period]

@[simp] theorem closestCopy_self (x : EuclideanSpace ℝ (Fin d)) : closestCopy x x = x := by
  ext i; simp [closestCopy_apply]

/-- Euclidean distance `‖x - closestCopy x y‖` equals `dist (torusQuot d x) (torusQuot d y)`. -/
theorem norm_sub_closestCopy_eq_dist (x y : EuclideanSpace ℝ (Fin d)) :
    ‖x - closestCopy x y‖ = dist (torusQuot d x) (torusQuot d y) := by
  rw [EuclideanSpace.norm_eq, flatTorus_dist_eq]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs, PiLp.sub_apply, closestCopy_apply, torusQuot_apply, torusQuot_apply,
    addCircle_two_pi_dist_eq]; ring_nf

/-- Minimality of `closestCopy x y` among all lattice translates `y + periodShift m`. -/
theorem norm_sub_closestCopy_le (x y : EuclideanSpace ℝ (Fin d)) (m : Fin d → ℤ) :
    ‖x - closestCopy x y‖ ≤ ‖x - (y + periodShift m)‖ := by
  rw [norm_sub_closestCopy_eq_dist, ← torusQuot_add_period d y m]
  exact dist_torusQuot_le_norm_sub d x (y + periodShift m)

/-- Uniqueness of a copy within distance $< \pi$: $\|y + 2\pi m - x\| < \pi$ implies
$y + 2\pi m = \mathrm{closestCopy}\ x\ y$. -/
theorem closestCopy_unique_of_lt_pi {x y : EuclideanSpace ℝ (Fin d)}
    {m : Fin d → ℤ} (h : ‖y + periodShift m - x‖ < Real.pi) :
    y + periodShift m = closestCopy x y := by
  ext i
  have h1 : |(y i + 2 * Real.pi * (m i : ℝ)) - x i| < Real.pi := by
    have hc := PiLp.norm_apply_le (y + periodShift m - x) i
    rw [PiLp.sub_apply, PiLp.add_apply, periodShift_apply, Real.norm_eq_abs] at hc
    exact hc.trans_lt h
  have h2 : |x i - closestCopy x y i| ≤ Real.pi := by
    have hd : |x i - closestCopy x y i| =
        dist (x i : AddCircle (2 * Real.pi)) (y i : AddCircle (2 * Real.pi)) := by
      rw [closestCopy_apply, addCircle_two_pi_dist_eq]; ring_nf
    exact hd ▸ addCircle_two_pi_dist_le_pi _ _
  let m₀ : ℤ := round ((x i - y i) / (2 * Real.pi))
  have hdiff : |(y i + 2 * Real.pi * (m i : ℝ)) - closestCopy x y i| < 2 * Real.pi := by
    have htr : |(y i + 2 * Real.pi * (m i : ℝ)) - closestCopy x y i| ≤
        |(y i + 2 * Real.pi * (m i : ℝ)) - x i| + |x i - closestCopy x y i| := by
      simpa [sub_add_sub_cancel] using abs_add_le
        ((y i + 2 * Real.pi * (m i : ℝ)) - x i) (x i - closestCopy x y i)
    linarith
  have hmul : |(2 * Real.pi) * ((m i - m₀ : ℤ) : ℝ)| < 2 * Real.pi := by
    simpa [closestCopy_apply, m₀, Int.cast_sub, mul_sub] using hdiff
  rw [abs_mul, abs_of_pos Real.two_pi_pos, mul_lt_iff_lt_one_right Real.two_pi_pos] at hmul
  have hm_eq : m i = m₀ := by
    have hcast : |(m i - m₀ : ℤ)| < 1 := by exact_mod_cast hmul
    rw [abs_lt] at hcast; omega
  simp [closestCopy_apply, m₀, hm_eq]

/-- At most one lattice translate $y + 2\pi m$ lies within Euclidean distance $< \pi$ from $x$. -/
theorem periodShift_eq_of_norm_lt_pi {x y : EuclideanSpace ℝ (Fin d)}
    {m₁ m₂ : Fin d → ℤ} (h₁ : ‖y + periodShift m₁ - x‖ < Real.pi)
    (h₂ : ‖y + periodShift m₂ - x‖ < Real.pi) : m₁ = m₂ :=
  periodShift_injective <| add_left_cancel <|
    (closestCopy_unique_of_lt_pi h₁).trans (closestCopy_unique_of_lt_pi h₂).symm

/-- At most one lattice copy $y + 2\pi m$ belongs to `Metric.ball x ε` when $\varepsilon \le \pi$
(in particular for every $0 < \varepsilon < \pi$). -/
theorem periodShift_eq_of_mem_ball {x y : EuclideanSpace ℝ (Fin d)} {ε : ℝ}
    (hε : ε ≤ Real.pi) {m₁ m₂ : Fin d → ℤ} (h₁ : y + periodShift m₁ ∈ Metric.ball x ε)
    (h₂ : y + periodShift m₂ ∈ Metric.ball x ε) : m₁ = m₂ := by
  rw [Metric.mem_ball, dist_eq_norm] at h₁ h₂
  exact periodShift_eq_of_norm_lt_pi (h₁.trans_le hε) (h₂.trans_le hε)

end TorusGeometry

/-! ### Pseudo-periodic functions, periodic functions, linear tilts, and twisted states -/

section PseudoPeriodic

variable {d : ℕ}

/-- A function $\tilde f : \mathbb{R}^d \to \mathbb{R}$ is pseudo-periodic with winding vector
$k : \mathrm{Fin}\,d \to \mathbb{Z}$ if shifting by $2\pi \vec e_\ell$ adds $2\pi k_\ell$. -/
def IsPseudoPeriodicWith (f : EuclideanSpace ℝ (Fin d) → ℝ) (k : Fin d → ℤ) : Prop :=
  ∀ x (ℓ : Fin d),
    f (x + (2 * Real.pi) • EuclideanSpace.single ℓ 1) = f x + 2 * Real.pi * (k ℓ : ℝ)

@[simp, grind =] theorem isPseudoPeriodicWith_iff {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {k : Fin d → ℤ} : IsPseudoPeriodicWith f k ↔ ∀ x (ℓ : Fin d),
      f (x + (2 * Real.pi) • EuclideanSpace.single ℓ 1) = f x + 2 * Real.pi * (k ℓ : ℝ) := Iff.rfl

/-- A function $\tilde f : \mathbb{R}^d \to \mathbb{R}$ is pseudo-periodic if it is
pseudo-periodic with respect to some integer winding vector $k : \mathrm{Fin}\,d \to \mathbb{Z}$. -/
def IsPseudoPeriodic (f : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∃ k : Fin d → ℤ, IsPseudoPeriodicWith f k

@[simp, grind =] theorem isPseudoPeriodic_iff {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsPseudoPeriodic f ↔ ∃ k : Fin d → ℤ, ∀ x (ℓ : Fin d),
      f (x + (2 * Real.pi) • EuclideanSpace.single ℓ 1) = f x + 2 * Real.pi * (k ℓ : ℝ) := Iff.rfl

/-- A function $f : \mathbb{R}^d \to \mathbb{R}$ is $2\pi$-periodic on the torus if it is
pseudo-periodic with zero winding vector. -/
def IsPeriodicTorus (f : EuclideanSpace ℝ (Fin d) → ℝ) : Prop := IsPseudoPeriodicWith f 0
theorem isPeriodicTorus_def {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsPeriodicTorus f ↔ IsPseudoPeriodicWith f 0 := Iff.rfl
@[simp, grind =] theorem isPeriodicTorus_iff {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsPeriodicTorus f ↔
      ∀ x (ℓ : Fin d), f (x + (2 * Real.pi) • EuclideanSpace.single ℓ 1) = f x := by
  simp [isPeriodicTorus_def]

namespace IsPseudoPeriodicWith

variable {f g : EuclideanSpace ℝ (Fin d) → ℝ} {k k₁ k₂ : Fin d → ℤ}

/-- Witnessing `IsPseudoPeriodicWith f k` implies `IsPseudoPeriodic f`. -/
theorem isPseudoPeriodic (hf : IsPseudoPeriodicWith f k) : IsPseudoPeriodic f := ⟨k, hf⟩

/-- Shifting by a basis period `basisPeriod ℓ` adds $2\pi k_\ell$. -/
theorem apply_add_basisPeriod (hf : IsPseudoPeriodicWith f k)
    (x : EuclideanSpace ℝ (Fin d)) (ℓ : Fin d) :
    f (x + basisPeriod ℓ) = f x + 2 * Real.pi * (k ℓ : ℝ) := hf x ℓ

private lemma apply_add_zsmul_basisPeriod (hf : IsPseudoPeriodicWith f k)
    (x : EuclideanSpace ℝ (Fin d)) (ℓ : Fin d) (z : ℤ) :
    f (x + (z : ℝ) • basisPeriod ℓ) = f x + 2 * Real.pi * (k ℓ : ℝ) * (z : ℝ) := by
  induction z using Int.induction_on generalizing x with
  | zero => simp
  | succ n ih =>
    have heq : x + ((n + 1 : ℤ) : ℝ) • basisPeriod ℓ =
        (x + ((n : ℤ) : ℝ) • basisPeriod ℓ) + basisPeriod ℓ := by
      push_cast; rw [add_smul, one_smul, add_assoc]
    rw [heq, hf.apply_add_basisPeriod, ih]; push_cast; ring
  | pred n ih =>
    have hstep : ∀ y, f (y - basisPeriod ℓ) = f y - 2 * Real.pi * (k ℓ : ℝ) := fun y ↦ by
      have := hf.apply_add_basisPeriod (y - basisPeriod ℓ) ℓ; rw [sub_add_cancel] at this; linarith
    have heq : x + ((-n - 1 : ℤ) : ℝ) • basisPeriod ℓ =
        (x + ((-n : ℤ) : ℝ) • basisPeriod ℓ) - basisPeriod ℓ := by
      push_cast; rw [sub_smul, one_smul, add_sub_assoc]
    rw [heq, hstep, ih]; push_cast; ring

/-- Shifting by `periodShift m` adds $2\pi \sum_\ell k_\ell m_\ell$. -/
theorem apply_add_periodShift (hf : IsPseudoPeriodicWith f k)
    (x : EuclideanSpace ℝ (Fin d)) (m : Fin d → ℤ) :
    f (x + periodShift m) = f x + 2 * Real.pi * ∑ ℓ : Fin d, (k ℓ : ℝ) * (m ℓ : ℝ) := by
  have hsum : ∀ s : Finset (Fin d), f (x + ∑ ℓ ∈ s, (m ℓ : ℝ) • basisPeriod ℓ) =
      f x + 2 * Real.pi * ∑ ℓ ∈ s, (k ℓ : ℝ) * (m ℓ : ℝ) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ← add_assoc, add_right_comm x,
        hf.apply_add_zsmul_basisPeriod, ih]; ring
  rw [periodShift_eq_sum]; exact hsum Finset.univ

/-- The winding vector of a pseudo-periodic function is uniquely determined. -/
theorem unique_winding (hf₁ : IsPseudoPeriodicWith f k₁) (hf₂ : IsPseudoPeriodicWith f k₂) :
    k₁ = k₂ := by
  ext ℓ
  have hmul : (2 * Real.pi) * (k₁ ℓ : ℝ) = (2 * Real.pi) * (k₂ ℓ : ℝ) := by
    linarith [hf₁ 0 ℓ, hf₂ 0 ℓ]
  exact Int.cast_injective (mul_left_cancel₀ Real.two_pi_pos.ne' hmul)

/-- Explicit winding-number formula $k_\ell = (f(x + 2\pi \vec e_\ell) - f(x)) / (2\pi)$. -/
theorem winding_eq (hf : IsPseudoPeriodicWith f k) (x : EuclideanSpace ℝ (Fin d)) (ℓ : Fin d) :
    (f (x + (2 * Real.pi) • EuclideanSpace.single ℓ 1) - f x) / (2 * Real.pi) = (k ℓ : ℝ) := by
  rw [hf x ℓ, add_sub_cancel_left, mul_div_cancel_left₀ _ Real.two_pi_pos.ne']

/-- Winding-number formula evaluated at the origin. -/
theorem winding_eq_at_zero (hf : IsPseudoPeriodicWith f k) (ℓ : Fin d) :
    (f ((2 * Real.pi) • EuclideanSpace.single ℓ 1) - f 0) / (2 * Real.pi) = (k ℓ : ℝ) := by
  simpa using hf.winding_eq 0 ℓ

end IsPseudoPeriodicWith

/-- Linear tilt $x \mapsto \sum_{\ell=1}^d k_\ell x_\ell$ for winding vector
$k : \mathrm{Fin}\,d \to \mathbb{Z}$. -/
def linearTilt (k : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)) : ℝ := ∑ ℓ : Fin d, (k ℓ : ℝ) * x ℓ
theorem linearTilt_def (k : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)) :
    linearTilt k x = ∑ ℓ : Fin d, (k ℓ : ℝ) * x ℓ := rfl
@[grind =] theorem linearTilt_apply (k : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)) :
    linearTilt k x = ∑ ℓ : Fin d, (k ℓ : ℝ) * x ℓ := rfl
@[simp] theorem linearTilt_zero (x : EuclideanSpace ℝ (Fin d)) : linearTilt 0 x = 0 := by
  simp [linearTilt_def]
@[simp] theorem linearTilt_apply_zero (k : Fin d → ℤ) : linearTilt k 0 = 0 := by
  simp [linearTilt_def]
@[simp] theorem linearTilt_add (k : Fin d → ℤ) (x y : EuclideanSpace ℝ (Fin d)) :
    linearTilt k (x + y) = linearTilt k x + linearTilt k y := by
  simp [linearTilt_def, mul_add, Finset.sum_add_distrib]
@[simp] theorem linearTilt_sub (k : Fin d → ℤ) (x y : EuclideanSpace ℝ (Fin d)) :
    linearTilt k (x - y) = linearTilt k x - linearTilt k y := by
  simp [linearTilt_def, mul_sub, Finset.sum_sub_distrib]
@[simp] theorem linearTilt_neg (k : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)) :
    linearTilt k (-x) = -linearTilt k x := by simp [linearTilt_def]
@[simp] theorem linearTilt_smul (k : Fin d → ℤ) (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    linearTilt k (c • x) = c * linearTilt k x := by
  simp only [linearTilt_def, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- The linear tilt `linearTilt k` is pseudo-periodic with winding vector `k`. -/
theorem isPseudoPeriodicWith_linearTilt (k : Fin d → ℤ) :
    IsPseudoPeriodicWith (linearTilt k) k := by
  intro x ℓ; rw [linearTilt_add, linearTilt_smul]
  classical simp [linearTilt_def, PiLp.single_apply]

private noncomputable def linearTiltCLM (k : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  ∑ ℓ : Fin d, (k ℓ : ℝ) • EuclideanSpace.proj ℓ

private lemma coe_linearTiltCLM (k : Fin d → ℤ) : ⇑(linearTiltCLM k) = linearTilt k := by
  ext x; simp [linearTiltCLM, linearTilt_def, sum_apply]

/-- The linear tilt `linearTilt k` is smooth of arbitrary order. -/
theorem contDiff_linearTilt (k : Fin d → ℤ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (linearTilt k) := by rw [← coe_linearTiltCLM]; exact (linearTiltCLM k).contDiff

/-- The linear tilt `linearTilt k` is continuous. -/
@[continuity, fun_prop] theorem continuous_linearTilt (k : Fin d → ℤ) :
    Continuous (linearTilt k) := by rw [← coe_linearTiltCLM]; exact (linearTiltCLM k).continuous

/-- Fréchet derivative of `linearTilt k` applied to `v`. -/
theorem fderiv_linearTilt_apply (k : Fin d → ℤ) (x v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (linearTilt k) x v = linearTilt k v := by
  rw [← coe_linearTiltCLM, (linearTiltCLM k).fderiv, coe_linearTiltCLM]

/-- Fréchet derivative of `linearTilt k` equals $\sum_\ell k_\ell \mathrm{proj}_\ell$. -/
theorem fderiv_linearTilt (k : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (linearTilt k) x = ∑ ℓ : Fin d, (k ℓ : ℝ) • EuclideanSpace.proj ℓ := by
  rw [← coe_linearTiltCLM, (linearTiltCLM k).fderiv]; rfl

/-- The second Fréchet derivative of `linearTilt k` vanishes identically. -/
theorem fderiv_fderiv_linearTilt (k : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fderiv ℝ (linearTilt k)) x = 0 := by
  have hconst : fderiv ℝ (linearTilt k) = fun _ ↦ linearTiltCLM k := by
    ext y v; rw [fderiv_linearTilt_apply, coe_linearTiltCLM]
  rw [hconst, fderiv_const_apply]

/-- The Euclidean Laplacian of `linearTilt k` vanishes identically. -/
theorem laplacian_linearTilt_eq_zero (k : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin d, fderiv ℝ (fderiv ℝ (linearTilt k)) x
      (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) = 0 := by
  simp [fderiv_fderiv_linearTilt]

namespace IsPseudoPeriodicWith

variable {f g : EuclideanSpace ℝ (Fin d) → ℝ} {k : Fin d → ℤ}

/-- Subtracting `linearTilt k` from a pseudo-periodic function yields a $2\pi$-periodic one. -/
theorem sub_linearTilt_isPeriodicTorus (hf : IsPseudoPeriodicWith f k) :
    IsPeriodicTorus (f - linearTilt k) := by
  intro x ℓ; simp only [Pi.sub_apply, Pi.zero_apply, Int.cast_zero, mul_zero, add_zero]
  rw [hf x ℓ, (isPseudoPeriodicWith_linearTilt k) x ℓ]; ring

/-- The difference of two pseudo-periodic functions with the same winding vector is periodic. -/
theorem sub_isPeriodicTorus (hf : IsPseudoPeriodicWith f k) (hg : IsPseudoPeriodicWith g k) :
    IsPeriodicTorus (f - g) := by
  intro x ℓ; simp only [Pi.sub_apply, Pi.zero_apply, Int.cast_zero, mul_zero, add_zero]
  rw [hf x ℓ, hg x ℓ]; ring

/-- Adding a constant preserves pseudo-periodicity with the same winding vector. -/
theorem add_const (hf : IsPseudoPeriodicWith f k) (c : ℝ) :
    IsPseudoPeriodicWith (fun x ↦ f x + c) k := by intro x ℓ; dsimp only; rw [hf x ℓ]; ring

/-- For any fixed $z \in \mathbb{R}^d$, $x \mapsto f(x + z) - f(x)$ is $2\pi$-periodic. -/
theorem translate_sub_isPeriodicTorus (hf : IsPseudoPeriodicWith f k)
    (z : EuclideanSpace ℝ (Fin d)) : IsPeriodicTorus (fun x ↦ f (x + z) - f x) := by
  intro x ℓ; simp only [Pi.zero_apply, Int.cast_zero, mul_zero, add_zero]
  rw [add_right_comm x, hf (x + z) ℓ, hf x ℓ]; ring

private lemma sub_add_periodShift_eq (hf : IsPseudoPeriodicWith f k)
    (x y : EuclideanSpace ℝ (Fin d)) (mx my : Fin d → ℤ) :
    f (y + periodShift my) - f (x + periodShift mx) =
      (f y - f x) + ((∑ ℓ : Fin d, k ℓ * (my ℓ - mx ℓ) : ℤ) : ℝ) * (2 * Real.pi) := by
  rw [hf.apply_add_periodShift y my, hf.apply_add_periodShift x mx]
  push_cast; simp only [mul_sub, Finset.sum_sub_distrib]; ring

private lemma exists_int_sub_torusMod (hf : IsPseudoPeriodicWith f k)
    (x y : EuclideanSpace ℝ (Fin d)) :
    ∃ n : ℤ, f y - f x = (f (torusMod y) - f (torusMod x)) + (n : ℝ) * (2 * Real.pi) := by
  rcases torusMod_sub_eq_period x with ⟨mx, hmx⟩
  rcases torusMod_sub_eq_period y with ⟨my, hmy⟩
  refine ⟨∑ ℓ : Fin d, k ℓ * (my ℓ - mx ℓ), ?_⟩
  have hx : x = torusMod x + periodShift mx := by rw [← hmx, add_sub_cancel]
  have hy : y = torusMod y + periodShift my := by rw [← hmy, add_sub_cancel]
  conv_lhs => rw [hx, hy, hf.sub_add_periodShift_eq (torusMod x) (torusMod y) mx my]

private lemma exists_int_sub_closestCopy (hf : IsPseudoPeriodicWith f k)
    (x y : EuclideanSpace ℝ (Fin d)) :
    ∃ n : ℤ, f (closestCopy x y) - f x = (f y - f x) + (n : ℝ) * (2 * Real.pi) := by
  rcases closestCopy_sub_eq_periodShift x y with ⟨m, hm⟩
  refine ⟨∑ ℓ : Fin d, k ℓ * (m ℓ - 0), ?_⟩
  have hcopy : closestCopy x y = y + periodShift m := by rw [← hm, add_sub_cancel]
  have hx : x = x + periodShift 0 := by simp
  conv_lhs => rw [hcopy, hx, hf.sub_add_periodShift_eq x y 0 m]
  simp only [Pi.zero_apply, sub_zero]

/-- Sine invariance under componentwise modulo reduction for pseudo-periodic differences. -/
theorem sin_sub_torusMod (hf : IsPseudoPeriodicWith f k) (x y : EuclideanSpace ℝ (Fin d)) :
    Real.sin (f (torusMod y) - f (torusMod x)) = Real.sin (f y - f x) := by
  rcases hf.exists_int_sub_torusMod x y with ⟨n, hn⟩; rw [hn, Real.sin_add_int_mul_two_pi]

/-- Cosine invariance under componentwise modulo reduction for pseudo-periodic differences. -/
theorem cos_sub_torusMod (hf : IsPseudoPeriodicWith f k) (x y : EuclideanSpace ℝ (Fin d)) :
    Real.cos (f (torusMod y) - f (torusMod x)) = Real.cos (f y - f x) := by
  rcases hf.exists_int_sub_torusMod x y with ⟨n, hn⟩; rw [hn, Real.cos_add_int_mul_two_pi]

/-- Sine invariance when replacing $y$ by its closest periodic copy relative to $x$. -/
theorem sin_sub_closestCopy (hf : IsPseudoPeriodicWith f k) (x y : EuclideanSpace ℝ (Fin d)) :
    Real.sin (f (closestCopy x y) - f x) = Real.sin (f y - f x) := by
  rcases hf.exists_int_sub_closestCopy x y with ⟨n, hn⟩; rw [hn, Real.sin_add_int_mul_two_pi]

/-- Cosine invariance when replacing $y$ by its closest periodic copy relative to $x$. -/
theorem cos_sub_closestCopy (hf : IsPseudoPeriodicWith f k) (x y : EuclideanSpace ℝ (Fin d)) :
    Real.cos (f (closestCopy x y) - f x) = Real.cos (f y - f x) := by
  rcases hf.exists_int_sub_closestCopy x y with ⟨n, hn⟩; rw [hn, Real.cos_add_int_mul_two_pi]

/-- The Fréchet derivative of a pseudo-periodic function is periodic under lattice shifts. -/
theorem fderiv_periodic (hf : IsPseudoPeriodicWith f k) (x : EuclideanSpace ℝ (Fin d))
    (m : Fin d → ℤ) : fderiv ℝ f (x + periodShift m) = fderiv ℝ f x := by
  have heq : (fun y ↦ f (y + periodShift m)) =
      fun y ↦ f y + 2 * Real.pi * ∑ ℓ : Fin d, (k ℓ : ℝ) * (m ℓ : ℝ) :=
    funext fun y ↦ hf.apply_add_periodShift y m
  rw [← fderiv_comp_add_right (periodShift m), heq, fderiv_add_const]

/-- Evaluating `fderiv ℝ f x` along any fixed vector `v` yields a $2\pi$-periodic scalar map. -/
theorem fderiv_apply_isPeriodicTorus (hf : IsPseudoPeriodicWith f k)
    (v : EuclideanSpace ℝ (Fin d)) : IsPeriodicTorus (fun x ↦ fderiv ℝ f x v) := by
  intro x ℓ; simp only [Pi.zero_apply, Int.cast_zero, mul_zero, add_zero]
  have hper := hf.fderiv_periodic x (Pi.single ℓ 1)
  rw [periodShift_single, Int.cast_one, one_smul] at hper
  exact congr_fun (congr_arg DFunLike.coe hper) v

/-- The second Fréchet derivative of a pseudo-periodic function is periodic under lattice shifts. -/
theorem second_fderiv_periodic (hf : IsPseudoPeriodicWith f k) (x : EuclideanSpace ℝ (Fin d))
    (m : Fin d → ℤ) : fderiv ℝ (fderiv ℝ f) (x + periodShift m) = fderiv ℝ (fderiv ℝ f) x := by
  have heq : (fun y ↦ fderiv ℝ f (y + periodShift m)) = fderiv ℝ f := by
    ext y v; exact congr_fun (congr_arg DFunLike.coe (hf.fderiv_periodic y m)) v
  rw [← fderiv_comp_add_right (periodShift m), heq]

end IsPseudoPeriodicWith

namespace IsPeriodicTorus

variable {f : EuclideanSpace ℝ (Fin d) → ℝ}

/-- A $2\pi$-periodic function is pseudo-periodic (with winding vector $0$). -/
theorem isPseudoPeriodic (hf : IsPeriodicTorus f) : IsPseudoPeriodic f := ⟨0, hf⟩

/-- Adding `linearTilt k` to a $2\pi$-periodic function gives a pseudo-periodic one with winding
vector `k`. -/
theorem add_linearTilt_isPseudoPeriodicWith (hf : IsPeriodicTorus f) (k : Fin d → ℤ) :
    IsPseudoPeriodicWith (f + linearTilt k) k := by
  intro x ℓ
  have hfx : f (x + (2 * Real.pi) • EuclideanSpace.single ℓ 1) = f x := by simpa using hf x ℓ
  simp only [Pi.add_apply]; rw [hfx, (isPseudoPeriodicWith_linearTilt k) x ℓ]; ring

/-- A $2\pi$-periodic function is invariant under every lattice shift `periodShift m`. -/
theorem apply_add_periodShift (hf : IsPeriodicTorus f) (x : EuclideanSpace ℝ (Fin d))
    (m : Fin d → ℤ) : f (x + periodShift m) = f x := by
  simpa using IsPseudoPeriodicWith.apply_add_periodShift hf x m

/-- A $2\pi$-periodic function agrees with its evaluation at `torusMod x`. -/
theorem apply_torusMod (hf : IsPeriodicTorus f) (x : EuclideanSpace ℝ (Fin d)) :
    f (torusMod x) = f x := by
  rcases torusMod_sub_eq_period x with ⟨m, hm⟩
  have hx : x = torusMod x + periodShift m := by rw [← hm, add_sub_cancel]
  conv_rhs => rw [hx, hf.apply_add_periodShift]

/-- Every continuous $2\pi$-periodic function attains its global maximum on $\Lambda_d$. -/
theorem exists_isMaxOn_torusBox (hf : IsPeriodicTorus f) (hcont : Continuous f) :
    ∃ x₀ ∈ torusBox d, IsMaxOn f Set.univ x₀ := by
  rcases (isCompact_torusBox d).exists_isMaxOn (torusBox_nonempty d) hcont.continuousOn with
    ⟨x₀, hx₀, hmax⟩
  refine ⟨x₀, hx₀, fun x _ ↦ ?_⟩
  change f x ≤ f x₀; rw [← hf.apply_torusMod x]; exact hmax (torusMod_mem_torusBox x)

/-- Every continuous $2\pi$-periodic function attains its global minimum on $\Lambda_d$. -/
theorem exists_isMinOn_torusBox (hf : IsPeriodicTorus f) (hcont : Continuous f) :
    ∃ x₀ ∈ torusBox d, IsMinOn f Set.univ x₀ := by
  rcases (isCompact_torusBox d).exists_isMinOn (torusBox_nonempty d) hcont.continuousOn with
    ⟨x₀, hx₀, hmin⟩
  refine ⟨x₀, hx₀, fun x _ ↦ ?_⟩
  change f x₀ ≤ f x; rw [← hf.apply_torusMod x]; exact hmin (torusMod_mem_torusBox x)

/-- Every continuous $2\pi$-periodic function on $\mathbb{R}^d$ is globally bounded. -/
theorem bdd_of_continuous (hf : IsPeriodicTorus f) (hcont : Continuous f) :
    ∃ M : ℝ, ∀ x : EuclideanSpace ℝ (Fin d), |f x| ≤ M := by
  rcases hf.exists_isMaxOn_torusBox hcont with ⟨x_max, _, hmax⟩
  rcases hf.exists_isMinOn_torusBox hcont with ⟨x_min, _, hmin⟩
  refine ⟨max |f x_min| |f x_max|, fun x ↦ ?_⟩
  have h1 : f x_min ≤ f x := hmin trivial; have h2 : f x ≤ f x_max := hmax trivial
  exact abs_le.mpr
    ⟨by linarith [neg_le_abs (f x_min), le_max_left |f x_min| |f x_max|],
     by linarith [le_abs_self (f x_max), le_max_right |f x_min| |f x_max|]⟩

end IsPeriodicTorus

/-- Continuous twisted state $u_{k, \ell} : \mathbb{T}^d \to \mathbb{T}$,
$\theta \mapsto k \theta_\ell \pmod{2\pi}$. -/
noncomputable def twistedState (k : ℤ) (ℓ : Fin d) (θ : FlatTorus d) :
    AddCircle (2 * Real.pi) := k • θ ℓ
theorem twistedState_def (k : ℤ) (ℓ : Fin d) (θ : FlatTorus d) :
    twistedState k ℓ θ = k • θ ℓ := rfl
@[simp, grind =] theorem twistedState_apply (k : ℤ) (ℓ : Fin d) (θ : FlatTorus d) :
    twistedState k ℓ θ = k • θ ℓ := rfl

/-- Lift of the continuous twisted state $u_{k, \ell}$ to $\mathbb{R}^d$, $x \mapsto k x_\ell$. -/
def twistedStateLift (k : ℤ) (ℓ : Fin d) (x : EuclideanSpace ℝ (Fin d)) : ℝ := (k : ℝ) * x ℓ
theorem twistedStateLift_def (k : ℤ) (ℓ : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    twistedStateLift k ℓ x = (k : ℝ) * x ℓ := rfl
@[simp, grind =] theorem twistedStateLift_apply (k : ℤ) (ℓ : Fin d)
    (x : EuclideanSpace ℝ (Fin d)) : twistedStateLift k ℓ x = (k : ℝ) * x ℓ := rfl

/-- Every continuous twisted state `twistedState k ℓ` is continuous on `FlatTorus d`. -/
@[continuity, fun_prop] theorem continuous_twistedState (k : ℤ) (ℓ : Fin d) :
    Continuous (twistedState (d := d) k ℓ) :=
  (continuous_zsmul k).comp (PiLp.continuous_apply 2 _ ℓ)

/-- The lift `twistedStateLift k ℓ` is continuous on $\mathbb{R}^d$. -/
@[continuity, fun_prop] theorem continuous_twistedStateLift (k : ℤ) (ℓ : Fin d) :
    Continuous (twistedStateLift (d := d) k ℓ) := continuous_const.mul (PiLp.continuous_apply 2 _ ℓ)

/-- `twistedStateLift k ℓ` projects to `twistedState k ℓ` under `torusQuot d`. -/
theorem twistedState_torusQuot (k : ℤ) (ℓ : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    twistedState k ℓ (torusQuot d x) = (twistedStateLift k ℓ x : AddCircle (2 * Real.pi)) := by
  rw [twistedState_apply, torusQuot_apply, twistedStateLift_apply, ← zsmul_eq_mul,
    AddCircle.coe_zsmul]

/-- `twistedStateLift k ℓ` equals `linearTilt (Pi.single ℓ k)`. -/
theorem twistedStateLift_eq_linearTilt (k : ℤ) (ℓ : Fin d) :
    twistedStateLift k ℓ = linearTilt (Pi.single ℓ k) := by
  classical ext x; simp [twistedStateLift_apply, linearTilt_def, Pi.single_apply]

/-- `twistedStateLift k ℓ` is pseudo-periodic with winding vector `Pi.single ℓ k`. -/
theorem isPseudoPeriodicWith_twistedStateLift (k : ℤ) (ℓ : Fin d) :
    IsPseudoPeriodicWith (twistedStateLift k ℓ) (Pi.single ℓ k) := by
  rw [twistedStateLift_eq_linearTilt]; exact isPseudoPeriodicWith_linearTilt (Pi.single ℓ k)

/-- `twistedStateLift k ℓ` is smooth of arbitrary order. -/
theorem contDiff_twistedStateLift (k : ℤ) (ℓ : Fin d) (n : WithTop ℕ∞) :
    ContDiff ℝ n (twistedStateLift k ℓ) := by
  rw [twistedStateLift_eq_linearTilt]; exact contDiff_linearTilt (Pi.single ℓ k) n

/-- The Laplacian of `twistedStateLift k ℓ` vanishes identically. -/
theorem laplacian_twistedStateLift_eq_zero (k : ℤ) (ℓ : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    ∑ i : Fin d, fderiv ℝ (fderiv ℝ (twistedStateLift k ℓ)) x
      (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) = 0 := by
  rw [twistedStateLift_eq_linearTilt]; exact laplacian_linearTilt_eq_zero (Pi.single ℓ k) x

end PseudoPeriodic

/-! #### Non-vacuity and separation witnesses on `EuclideanSpace ℝ (Fin 1)` -/

/-- Non-vacuity witness on `[Nontrivial]` `EuclideanSpace ℝ (Fin 1)`: $x \mapsto \sin(x_0)$ is
$2\pi$-periodic. -/
theorem exists_isPeriodicTorus_fin_one :
    ∃ f : EuclideanSpace ℝ (Fin 1) → ℝ, IsPeriodicTorus f := by
  refine ⟨fun x ↦ Real.sin (x 0), ?_⟩
  rw [isPeriodicTorus_iff]; intro x ℓ; fin_cases ℓ; simp [Real.sin_add_two_pi]

/-- Separation witness on `[Nontrivial]` `EuclideanSpace ℝ (Fin 1)`: `twistedStateLift 1 0` is
pseudo-periodic with winding number $1$, hence not $2\pi$-periodic. -/
theorem exists_isPseudoPeriodic_not_isPeriodicTorus_fin_one :
    ∃ f : EuclideanSpace ℝ (Fin 1) → ℝ, IsPseudoPeriodic f ∧ ¬ IsPeriodicTorus f := by
  refine ⟨twistedStateLift 1 0, (isPseudoPeriodicWith_twistedStateLift 1 0).isPseudoPeriodic, ?_⟩
  intro hper
  have heq : (Pi.single 0 1 : Fin 1 → ℤ) = 0 :=
    (isPseudoPeriodicWith_twistedStateLift 1 0).unique_winding hper
  have h0 : (1 : ℤ) = 0 := by simpa using congr_fun heq 0
  omega

/-- Non-tautology witness on `[Nontrivial]` `EuclideanSpace ℝ (Fin 1)`:
$x \mapsto \frac{1}{2} x_0$ is not pseudo-periodic. -/
theorem exists_not_isPseudoPeriodic_fin_one :
    ∃ f : EuclideanSpace ℝ (Fin 1) → ℝ, ¬ IsPseudoPeriodic f := by
  refine ⟨fun x ↦ (1 / 2 : ℝ) * x 0, ?_⟩
  rintro ⟨k, hk⟩
  have hw := hk.winding_eq_at_zero 0
  simp only [PiLp.zero_apply, mul_zero, sub_zero, PiLp.smul_apply, smul_eq_mul,
    PiLp.single_apply, ↓reduceIte, mul_one] at hw
  have hhalf : (1 / 2 : ℝ) = (k 0 : ℝ) := by
    rwa [mul_div_cancel_right₀ _ Real.two_pi_pos.ne'] at hw
  have h1 : (1 : ℝ) = 2 * (k 0 : ℝ) := by linarith
  have h2 : (1 : ℤ) = 2 * k 0 := by exact_mod_cast h1
  omega

/-- Non-tautology witness for `IsPseudoPeriodicWith` on `[Nontrivial]`
`EuclideanSpace ℝ (Fin 1)`. -/
theorem exists_not_isPseudoPeriodicWith_fin_one :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → ℝ) (k : Fin 1 → ℤ), ¬ IsPseudoPeriodicWith f k := by
  refine ⟨0, fun _ ↦ 1, fun h ↦ ?_⟩; have hw := h.winding_eq_at_zero 0; simp at hw

/-! ### Covering-space lifting lemma (`lem:winding`) -/

section WindingLifting

variable {d : ℕ}

private lemma addCircle_coe_eq_of_const_zero {A : Type*} [TopologicalSpace A]
    [PreconnectedSpace A] {h : A → ℝ} (hh_cont : Continuous h)
    (hh_zero : ∀ a : A, (h a : AddCircle (2 * Real.pi)) = 0) (a₀ : A) :
    ∃ c : ℤ, ∀ a : A, h a = 2 * Real.pi * (c : ℝ) := by
  have hconst : ∀ a : A, h a = h a₀ := fun a ↦
    (AddCircle.isCoveringMap_coe (2 * Real.pi)).const_of_comp hh_cont
      (fun x y ↦ (hh_zero x).trans (hh_zero y).symm) a a₀
  rcases (AddCircle.coe_eq_zero_iff (2 * Real.pi)).mp (hh_zero a₀) with ⟨c, hc⟩
  exact ⟨c, fun a ↦ by rw [hconst a, ← hc, zsmul_eq_mul, mul_comm]⟩

/-- Any continuous function $\tilde f : \mathbb{R}^d \to \mathbb{R}$ whose reduction mod $2\pi$
factors through `torusQuot d` is pseudo-periodic. -/
theorem isPseudoPeriodic_of_continuous_lift {f : FlatTorus d → AddCircle (2 * Real.pi)}
    {fLift : EuclideanSpace ℝ (Fin d) → ℝ} (hfLift_cont : Continuous fLift)
    (hlift : ∀ x, (fLift x : AddCircle (2 * Real.pi)) = f (torusQuot d x)) :
    IsPseudoPeriodic fLift := by
  have hcoord : ∀ ℓ : Fin d, ∃ k : ℤ, ∀ x : EuclideanSpace ℝ (Fin d),
      fLift (x + (2 * Real.pi) • EuclideanSpace.single ℓ 1) - fLift x = 2 * Real.pi * (k : ℝ) :=
    fun ℓ ↦ addCircle_coe_eq_of_const_zero
      ((hfLift_cont.comp (continuous_id.add continuous_const)).sub hfLift_cont)
      (fun y ↦ by
        rw [AddCircle.coe_sub, ← basisPeriod_def, hlift, torusQuot_add_basisPeriod, hlift,
          sub_self]) 0
  exact ⟨fun ℓ ↦ (hcoord ℓ).choose, fun x ℓ ↦ by linarith [(hcoord ℓ).choose_spec x]⟩

/-- Any two continuous lifts of the same continuous map $f : \mathbb{T}^d \to \mathbb{T}$ differ
by a global integer multiple of $2\pi$. -/
theorem exists_int_eq_add_of_continuous_lift {f : FlatTorus d → AddCircle (2 * Real.pi)}
    {fLift gLift : EuclideanSpace ℝ (Fin d) → ℝ} (hf_cont : Continuous fLift)
    (hg_cont : Continuous gLift)
    (hf_lift : ∀ x, (fLift x : AddCircle (2 * Real.pi)) = f (torusQuot d x))
    (hg_lift : ∀ x, (gLift x : AddCircle (2 * Real.pi)) = f (torusQuot d x)) :
    ∃ c : ℤ, ∀ x, fLift x = gLift x + 2 * Real.pi * (c : ℝ) := by
  rcases addCircle_coe_eq_of_const_zero (h := fun y ↦ fLift y - gLift y)
    (hf_cont.sub hg_cont) (fun y ↦ by rw [AddCircle.coe_sub, hf_lift y, hg_lift y, sub_self])
    0 with ⟨c, hc⟩
  exact ⟨c, fun x ↦ by linarith [hc x]⟩

/-- Any two continuous lifts of the same map $f : \mathbb{T}^d \to \mathbb{T}$ share the same
winding vector. -/
theorem winding_eq_of_continuous_lift {f : FlatTorus d → AddCircle (2 * Real.pi)}
    {fLift gLift : EuclideanSpace ℝ (Fin d) → ℝ} (hf_cont : Continuous fLift)
    (hg_cont : Continuous gLift)
    (hf_lift : ∀ x, (fLift x : AddCircle (2 * Real.pi)) = f (torusQuot d x))
    (hg_lift : ∀ x, (gLift x : AddCircle (2 * Real.pi)) = f (torusQuot d x))
    {k₁ k₂ : Fin d → ℤ} (hk₁ : IsPseudoPeriodicWith fLift k₁)
    (hk₂ : IsPseudoPeriodicWith gLift k₂) : k₁ = k₂ := by
  rcases exists_int_eq_add_of_continuous_lift hf_cont hg_cont hf_lift hg_lift with ⟨c, hc⟩
  have hfeq : fLift = fun x ↦ gLift x + 2 * Real.pi * (c : ℝ) := funext hc
  rw [hfeq] at hk₁
  exact ((hk₂.add_const (2 * Real.pi * (c : ℝ))).unique_winding hk₁).symm

/-- Unique spatial lift with prescribed value at $0$. -/
theorem existsUnique_continuous_lift_flatTorus_at
    {f : FlatTorus d → AddCircle (2 * Real.pi)} (hf : Continuous f)
    {e₀ : ℝ} (he₀ : (e₀ : AddCircle (2 * Real.pi)) = f 0) :
    ∃! fLift : EuclideanSpace ℝ (Fin d) → ℝ,
      Continuous fLift ∧ fLift 0 = e₀ ∧
        ∀ x, (fLift x : AddCircle (2 * Real.pi)) = f (torusQuot d x) := by
  let g : C((Set.univ : Set (EuclideanSpace ℝ (Fin d))), AddCircle (2 * Real.pi)) :=
    ⟨fun x ↦ f (torusQuot d x.1), hf.comp ((continuous_torusQuot d).comp continuous_subtype_val)⟩
  have he : (e₀ : AddCircle (2 * Real.pi)) = g ⟨0, trivial⟩ := by
    simpa [g, torusQuot_zero] using he₀
  rcases (AddCircle.isCoveringMap_coe (2 * Real.pi)).existsUnique_continuousMap_lifts_of_convex
    convex_univ g ⟨0, trivial⟩ e₀ he with ⟨F, ⟨hF0, hFlift⟩, hFuniq⟩
  refine ⟨fun x ↦ F ⟨x, trivial⟩,
    ⟨F.continuous.comp (continuous_id.subtype_mk _), hF0, fun x ↦ congr_fun hFlift ⟨x, trivial⟩⟩,
    ?_⟩
  rintro gLift ⟨hg_cont, hg0, hg_lift⟩
  let G : C((Set.univ : Set (EuclideanSpace ℝ (Fin d))), ℝ) :=
    ⟨fun x ↦ gLift x.1, hg_cont.comp continuous_subtype_val⟩
  ext x; exact congr_fun (congr_arg DFunLike.coe (hFuniq G ⟨hg0, funext fun y ↦ hg_lift y.1⟩))
    ⟨x, trivial⟩

/-- Spatial covering-space lifting lemma (`lem:winding`): every continuous
$f : \mathbb{T}^d \to \mathbb{T}$ lifts to a continuous pseudo-periodic function
$\tilde f : \mathbb{R}^d \to \mathbb{R}$ with canonically determined winding numbers and
uniqueness up to $2\pi c$ ($c \in \mathbb{Z}$). -/
theorem exists_continuous_lift_flatTorus {f : FlatTorus d → AddCircle (2 * Real.pi)}
    (hf : Continuous f) :
    ∃ (k : Fin d → ℤ) (fLift : EuclideanSpace ℝ (Fin d) → ℝ),
      Continuous fLift ∧ IsPseudoPeriodicWith fLift k ∧
        (∀ x, (fLift x : AddCircle (2 * Real.pi)) = f (torusQuot d x)) ∧
        ∀ gLift : EuclideanSpace ℝ (Fin d) → ℝ, Continuous gLift →
          (∀ x, (gLift x : AddCircle (2 * Real.pi)) = f (torusQuot d x)) →
            IsPseudoPeriodicWith gLift k ∧
              ∃ c : ℤ, ∀ x, gLift x = fLift x + 2 * Real.pi * (c : ℝ) := by
  rcases QuotientAddGroup.mk_surjective (f 0) with ⟨e₀, he₀⟩
  rcases existsUnique_continuous_lift_flatTorus_at hf he₀ with ⟨fLift, ⟨hf_cont, _, hf_lift⟩, -⟩
  rcases isPseudoPeriodic_of_continuous_lift hf_cont hf_lift with ⟨k, hk⟩
  refine ⟨k, fLift, hf_cont, hk, hf_lift, fun gLift hg_cont hg_lift ↦ ?_⟩
  rcases exists_int_eq_add_of_continuous_lift hg_cont hf_cont hg_lift hf_lift with ⟨c, hc⟩
  have hg_eq : gLift = fun x ↦ fLift x + 2 * Real.pi * (c : ℝ) := funext hc
  exact ⟨hg_eq ▸ hk.add_const (2 * Real.pi * (c : ℝ)), c, hc⟩

/-- Spatial converse of `lem:winding`: every continuous pseudo-periodic function
$\tilde f : \mathbb{R}^d \to \mathbb{R}$ descends uniquely to a continuous map
$f : \mathbb{T}^d \to \mathbb{T}$. -/
theorem existsUnique_continuous_descend_flatTorus {fLift : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_cont : Continuous fLift) (hf_per : IsPseudoPeriodic fLift) :
    ∃! f : FlatTorus d → AddCircle (2 * Real.pi),
      Continuous f ∧ ∀ x, f (torusQuot d x) = (fLift x : AddCircle (2 * Real.pi)) := by
  rcases hf_per with ⟨k, hk⟩
  let f : FlatTorus d → AddCircle (2 * Real.pi) :=
    fun θ ↦ (fLift (Function.surjInv (torusQuot_surjective d) θ) : AddCircle (2 * Real.pi))
  have hdesc : ∀ x, f (torusQuot d x) = (fLift x : AddCircle (2 * Real.pi)) := fun x ↦ by
    have hq := (Function.surjInv_eq (torusQuot_surjective d) (torusQuot d x)).symm
    rcases (torusQuot_eq_iff_sub_eq_periodShift d _ _).mp hq with ⟨m, hm⟩
    have hx : Function.surjInv (torusQuot_surjective d) (torusQuot d x) = x + periodShift m := by
      rw [← hm, add_sub_cancel]
    change (fLift (Function.surjInv (torusQuot_surjective d) (torusQuot d x)) :
      AddCircle (2 * Real.pi)) = (fLift x : AddCircle (2 * Real.pi))
    rw [hx, hk.apply_add_periodShift]
    have hsum : (fLift x + 2 * Real.pi * ∑ ℓ : Fin d, (k ℓ : ℝ) * (m ℓ : ℝ) : ℝ) =
        fLift x + ((∑ ℓ : Fin d, k ℓ * m ℓ : ℤ) : ℝ) * (2 * Real.pi) := by
      push_cast; rw [mul_comm (2 * Real.pi)]
    rw [hsum, AddCircle.coe_add, ← zsmul_eq_mul, AddCircle.coe_zsmul, AddCircle.coe_period,
      smul_zero, add_zero]
  have hf_cont' : Continuous f := by
    rw [(isQuotientMap_torusQuot d).continuous_iff]
    have heq : f ∘ torusQuot d = fun x ↦ (fLift x : AddCircle (2 * Real.pi)) := funext hdesc
    rw [heq]; exact (AddCircle.continuous_mk' (2 * Real.pi)).comp hf_cont
  refine ⟨f, ⟨hf_cont', hdesc⟩, fun g ⟨_, hg_desc⟩ ↦ funext fun θ ↦ ?_⟩
  rcases torusQuot_surjective d θ with ⟨x, rfl⟩; rw [hg_desc x, hdesc x]

private noncomputable def iciProdHomeomorph (d : ℕ) :
    Set.Ici (0 : ℝ) × EuclideanSpace ℝ (Fin d) ≃ₜ
      ((Set.Ici (0 : ℝ) ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d))) :
        Set (ℝ × EuclideanSpace ℝ (Fin d)))) where
  toFun p := ⟨(p.1.1, p.2), ⟨p.1.2, trivial⟩⟩
  invFun p := (⟨p.1.1, p.2.1⟩, p.1.2)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun :=
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).subtype_mk _
  continuous_invFun :=
    ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
      (continuous_snd.comp continuous_subtype_val)

private lemma preconnectedSpace_ici_prod (d : ℕ) :
    PreconnectedSpace (Set.Ici (0 : ℝ) × EuclideanSpace ℝ (Fin d)) := by
  have : PreconnectedSpace (Set.Ici (0 : ℝ)) :=
    Subtype.preconnectedSpace (convex_Ici (0 : ℝ)).isPreconnected
  infer_instance

private lemma isPseudoPeriodicWith_time_of_coe_eq
    {fLift : Set.Ici (0 : ℝ) × EuclideanSpace ℝ (Fin d) → ℝ} (hf_cont : Continuous fLift)
    (hper : ∀ (tx : Set.Ici (0 : ℝ) × EuclideanSpace ℝ (Fin d)) (ℓ : Fin d),
      ((fLift (tx.1, tx.2 + basisPeriod ℓ) - fLift tx : ℝ) : AddCircle (2 * Real.pi)) = 0) :
    ∃ k : Fin d → ℤ, ∀ t : Set.Ici (0 : ℝ), IsPseudoPeriodicWith (fun x ↦ fLift (t, x)) k := by
  have : PreconnectedSpace (Set.Ici (0 : ℝ) × EuclideanSpace ℝ (Fin d)) :=
    preconnectedSpace_ici_prod d
  have hcoord : ∀ ℓ : Fin d, ∃ k : ℤ, ∀ tx : Set.Ici (0 : ℝ) × EuclideanSpace ℝ (Fin d),
      fLift (tx.1, tx.2 + (2 * Real.pi) • EuclideanSpace.single ℓ 1) - fLift tx =
        2 * Real.pi * (k : ℝ) := fun ℓ ↦
    addCircle_coe_eq_of_const_zero
      ((hf_cont.comp (continuous_fst.prodMk (continuous_snd.add continuous_const))).sub hf_cont)
      (fun a ↦ hper a ℓ) (⟨0, le_rfl⟩, 0)
  exact ⟨fun ℓ ↦ (hcoord ℓ).choose, fun t x ℓ ↦ by
    have h := (hcoord ℓ).choose_spec (t, x); dsimp only; linarith⟩

/-- Unique time-dependent lift with prescribed value at $(0, 0)$. -/
theorem existsUnique_continuous_lift_time_flatTorus_at
    {f : Set.Ici (0 : ℝ) × FlatTorus d → AddCircle (2 * Real.pi)} (hf : Continuous f)
    {e₀ : ℝ} (he₀ : (e₀ : AddCircle (2 * Real.pi)) = f (⟨0, le_rfl⟩, 0)) :
    ∃! fLift : Set.Ici (0 : ℝ) × EuclideanSpace ℝ (Fin d) → ℝ,
      Continuous fLift ∧ fLift (⟨0, le_rfl⟩, 0) = e₀ ∧
        ∀ t x, (fLift (t, x) : AddCircle (2 * Real.pi)) = f (t, torusQuot d x) := by
  let s : Set (ℝ × EuclideanSpace ℝ (Fin d)) :=
    Set.Ici (0 : ℝ) ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin d)))
  let g : C(s, AddCircle (2 * Real.pi)) :=
    ⟨fun p ↦ f ((iciProdHomeomorph d).symm p |>.1,
      torusQuot d ((iciProdHomeomorph d).symm p |>.2)),
      hf.comp ((continuous_fst.comp (iciProdHomeomorph d).symm.continuous).prodMk
        ((continuous_torusQuot d).comp
          (continuous_snd.comp (iciProdHomeomorph d).symm.continuous)))⟩
  have he : (e₀ : AddCircle (2 * Real.pi)) = g (iciProdHomeomorph d (⟨0, le_rfl⟩, 0)) := by
    simpa [g, torusQuot_zero] using he₀
  rcases (AddCircle.isCoveringMap_coe (2 * Real.pi)).existsUnique_continuousMap_lifts_of_convex
    ((convex_Ici (0 : ℝ)).prod convex_univ) g (iciProdHomeomorph d (⟨0, le_rfl⟩, 0)) e₀ he with
    ⟨F, ⟨hF0, hFlift⟩, hFuniq⟩
  let fLift : Set.Ici (0 : ℝ) × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun tx ↦ F (iciProdHomeomorph d tx)
  refine ⟨fLift, ⟨F.continuous.comp (iciProdHomeomorph d).continuous, hF0,
    fun t x ↦ congr_fun hFlift (iciProdHomeomorph d (t, x))⟩, ?_⟩
  rintro gLift ⟨hg_cont, hg0, hg_lift⟩
  let G : C(s, ℝ) := ⟨fun p ↦ gLift ((iciProdHomeomorph d).symm p),
    hg_cont.comp (iciProdHomeomorph d).symm.continuous⟩
  ext tx; simpa [G, fLift] using
    congr_fun (congr_arg DFunLike.coe (hFuniq G ⟨hg0, funext fun p ↦ hg_lift _ _⟩))
      (iciProdHomeomorph d tx)

/-- For any continuous lift $\tilde f : [0, \infty) \times \mathbb{R}^d \to \mathbb{R}$ of
$f : [0, \infty) \times \mathbb{T}^d \to \mathbb{T}$, the spatial winding vector is independent
of $t$ and determined by $f(0, \cdot)$. -/
theorem isPseudoPeriodicWith_time_lift
    {f : Set.Ici (0 : ℝ) × FlatTorus d → AddCircle (2 * Real.pi)}
    {fLift : Set.Ici (0 : ℝ) × EuclideanSpace ℝ (Fin d) → ℝ} (hf_cont : Continuous fLift)
    (hlift : ∀ t x, (fLift (t, x) : AddCircle (2 * Real.pi)) = f (t, torusQuot d x)) :
    ∃ k : Fin d → ℤ,
      (∀ t : Set.Ici (0 : ℝ), IsPseudoPeriodicWith (fun x ↦ fLift (t, x)) k) ∧
        ∀ u₀ : EuclideanSpace ℝ (Fin d) → ℝ, Continuous u₀ →
          (∀ x, (u₀ x : AddCircle (2 * Real.pi)) = f (⟨0, le_rfl⟩, torusQuot d x)) →
            IsPseudoPeriodicWith u₀ k := by
  rcases isPseudoPeriodicWith_time_of_coe_eq hf_cont
    (fun a ℓ ↦ by rw [AddCircle.coe_sub, hlift, torusQuot_add_basisPeriod, hlift, sub_self]) with
    ⟨k, hk⟩
  refine ⟨k, hk, fun u₀ hu₀_cont hu₀_lift ↦ ?_⟩
  rcases isPseudoPeriodic_of_continuous_lift (f := fun z ↦ f (⟨0, le_rfl⟩, z)) hu₀_cont
    hu₀_lift with ⟨k₀, hk₀⟩
  have h0_cont : Continuous (fun x ↦ fLift (⟨0, le_rfl⟩, x)) :=
    hf_cont.comp (continuous_const.prodMk continuous_id)
  have hk_eq : k₀ = k := winding_eq_of_continuous_lift (f := fun z ↦ f (⟨0, le_rfl⟩, z))
    hu₀_cont h0_cont hu₀_lift (fun x ↦ hlift ⟨0, le_rfl⟩ x) hk₀ (hk ⟨0, le_rfl⟩)
  rwa [hk_eq] at hk₀

/-- Any two continuous time-dependent lifts of $f : [0, \infty) \times \mathbb{T}^d \to \mathbb{T}$
differ by a global integer multiple of $2\pi$. -/
theorem exists_int_eq_add_of_continuous_time_lift
    {f : Set.Ici (0 : ℝ) × FlatTorus d → AddCircle (2 * Real.pi)}
    {fLift gLift : Set.Ici (0 : ℝ) × EuclideanSpace ℝ (Fin d) → ℝ}
    (hf_cont : Continuous fLift) (hg_cont : Continuous gLift)
    (hf_lift : ∀ t x, (fLift (t, x) : AddCircle (2 * Real.pi)) = f (t, torusQuot d x))
    (hg_lift : ∀ t x, (gLift (t, x) : AddCircle (2 * Real.pi)) = f (t, torusQuot d x)) :
    ∃ c : ℤ, ∀ t x, fLift (t, x) = gLift (t, x) + 2 * Real.pi * (c : ℝ) := by
  have : PreconnectedSpace (Set.Ici (0 : ℝ) × EuclideanSpace ℝ (Fin d)) :=
    preconnectedSpace_ici_prod d
  rcases addCircle_coe_eq_of_const_zero (h := fun a ↦ fLift a - gLift a) (hf_cont.sub hg_cont)
    (fun a ↦ by rw [AddCircle.coe_sub, hf_lift a.1 a.2, hg_lift a.1 a.2, sub_self])
    (⟨0, le_rfl⟩, 0) with ⟨c, hc⟩
  exact ⟨c, fun t x ↦ by linarith [hc (t, x)]⟩

/-- Time-dependent covering-space lifting lemma (`lem:winding`): every continuous
$f : [0, \infty) \times \mathbb{T}^d \to \mathbb{T}$ admits a continuous lift
$\tilde f : [0, \infty) \times \mathbb{R}^d \to \mathbb{R}$ with time-independent winding numbers
determined by $f(0, \cdot)$, unique up to $2\pi c$ ($c \in \mathbb{Z}$). -/
theorem exists_continuous_lift_time_flatTorus
    {f : Set.Ici (0 : ℝ) × FlatTorus d → AddCircle (2 * Real.pi)} (hf : Continuous f) :
    ∃ (k : Fin d → ℤ) (fLift : Set.Ici (0 : ℝ) × EuclideanSpace ℝ (Fin d) → ℝ),
      Continuous fLift ∧ (∀ t : Set.Ici (0 : ℝ), IsPseudoPeriodicWith (fun x ↦ fLift (t, x)) k) ∧
        (∀ t x, (fLift (t, x) : AddCircle (2 * Real.pi)) = f (t, torusQuot d x)) ∧
        (∀ u₀ : EuclideanSpace ℝ (Fin d) → ℝ, Continuous u₀ →
          (∀ x, (u₀ x : AddCircle (2 * Real.pi)) = f (⟨0, le_rfl⟩, torusQuot d x)) →
            IsPseudoPeriodicWith u₀ k) ∧
        ∀ gLift : Set.Ici (0 : ℝ) × EuclideanSpace ℝ (Fin d) → ℝ, Continuous gLift →
          (∀ t x, (gLift (t, x) : AddCircle (2 * Real.pi)) = f (t, torusQuot d x)) →
            (∀ t : Set.Ici (0 : ℝ), IsPseudoPeriodicWith (fun x ↦ gLift (t, x)) k) ∧
            ∃ c : ℤ, ∀ t x, gLift (t, x) = fLift (t, x) + 2 * Real.pi * (c : ℝ) := by
  rcases QuotientAddGroup.mk_surjective (f (⟨0, le_rfl⟩, 0)) with ⟨e₀, he₀⟩
  rcases existsUnique_continuous_lift_time_flatTorus_at hf he₀ with
    ⟨fLift, ⟨hf_cont, _, hf_lift⟩, -⟩
  rcases isPseudoPeriodicWith_time_lift hf_cont hf_lift with ⟨k, hk_per, hk_init⟩
  refine ⟨k, fLift, hf_cont, hk_per, hf_lift, hk_init, fun gLift hg_cont hg_lift ↦ ?_⟩
  rcases exists_int_eq_add_of_continuous_time_lift hg_cont hf_cont hg_lift hf_lift with ⟨c, hc⟩
  refine ⟨fun t ↦ ?_, c, hc⟩
  have hslice : (fun x ↦ gLift (t, x)) = fun x ↦ fLift (t, x) + 2 * Real.pi * (c : ℝ) :=
    funext fun x ↦ hc t x
  rw [hslice]; exact (hk_per t).add_const (2 * Real.pi * (c : ℝ))

/-- Time-independence of winding numbers for continuous time-dependent pseudo-periodic functions on
$[0, \infty) \times \mathbb{R}^d$. -/
theorem winding_independent_of_time
    {fLift : Set.Ici (0 : ℝ) × EuclideanSpace ℝ (Fin d) → ℝ} (hf_cont : Continuous fLift)
    (hf_per : ∀ t : Set.Ici (0 : ℝ), IsPseudoPeriodic (fun x ↦ fLift (t, x))) :
    ∃ k : Fin d → ℤ, ∀ t : Set.Ici (0 : ℝ), IsPseudoPeriodicWith (fun x ↦ fLift (t, x)) k :=
  isPseudoPeriodicWith_time_of_coe_eq hf_cont fun a ℓ ↦ by
    rcases hf_per a.1 with ⟨ka, hka⟩
    rw [hka.apply_add_basisPeriod, add_sub_cancel_left, mul_comm (2 * Real.pi), ← zsmul_eq_mul,
      AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero]

/-- Time-dependent converse of `lem:winding`: every continuous
$\tilde f : [0, \infty) \times \mathbb{R}^d \to \mathbb{R}$ that is pseudo-periodic in space at
every $t \ge 0$ has time-independent winding numbers and descends uniquely to a continuous map
$f : [0, \infty) \times \mathbb{T}^d \to \mathbb{T}$. -/
theorem existsUnique_continuous_descend_time_flatTorus
    {fLift : Set.Ici (0 : ℝ) × EuclideanSpace ℝ (Fin d) → ℝ} (hf_cont : Continuous fLift)
    (hf_per : ∀ t : Set.Ici (0 : ℝ), IsPseudoPeriodic (fun x ↦ fLift (t, x))) :
    (∃ k : Fin d → ℤ, ∀ t : Set.Ici (0 : ℝ), IsPseudoPeriodicWith (fun x ↦ fLift (t, x)) k) ∧
      ∃! f : Set.Ici (0 : ℝ) × FlatTorus d → AddCircle (2 * Real.pi),
        Continuous f ∧ ∀ t x, f (t, torusQuot d x) = (fLift (t, x) : AddCircle (2 * Real.pi)) := by
  refine ⟨winding_independent_of_time hf_cont hf_per, ?_⟩
  have hslice : ∀ t : Set.Ici (0 : ℝ),
      ∃! ft : FlatTorus d → AddCircle (2 * Real.pi),
        Continuous ft ∧ ∀ x, ft (torusQuot d x) = (fLift (t, x) : AddCircle (2 * Real.pi)) :=
    fun t ↦ existsUnique_continuous_descend_flatTorus
      (hf_cont.comp (continuous_const.prodMk continuous_id)) (hf_per t)
  let f : Set.Ici (0 : ℝ) × FlatTorus d → AddCircle (2 * Real.pi) :=
    fun tz ↦ (hslice tz.1).exists.choose tz.2
  have hdesc : ∀ t x, f (t, torusQuot d x) = (fLift (t, x) : AddCircle (2 * Real.pi)) :=
    fun t x ↦ (hslice t).exists.choose_spec.2 x
  have hq : IsQuotientMap (Prod.map (id : Set.Ici (0 : ℝ) → Set.Ici (0 : ℝ)) (torusQuot d)) :=
    (IsOpenQuotientMap.id.prodMap (isOpenQuotientMap_torusQuot d)).isQuotientMap
  have hf_cont' : Continuous f := by
    rw [hq.continuous_iff]
    have heq : f ∘ Prod.map (id : Set.Ici (0 : ℝ) → Set.Ici (0 : ℝ)) (torusQuot d) =
        fun tx ↦ (fLift tx : AddCircle (2 * Real.pi)) := by ext tx; exact hdesc tx.1 tx.2
    rw [heq]; exact (AddCircle.continuous_mk' (2 * Real.pi)).comp hf_cont
  refine ⟨f, ⟨hf_cont', hdesc⟩, fun g ⟨_, hg_desc⟩ ↦ funext fun ⟨t, θ⟩ ↦ ?_⟩
  rcases torusQuot_surjective d θ with ⟨x, rfl⟩; rw [hg_desc t x, hdesc t x]

end WindingLifting

end Papers.arxiv_2402_15311
