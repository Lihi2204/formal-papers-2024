module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Suk, Ethan Patrick White, "A note on
   the no-$(d+2)$-on-a-sphere problem", arXiv:2412.02866 (v1), https://arxiv.org/abs/2412.02866v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2412_02866.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.Geometry.Euclidean.Sphere.Basic
import Papers.arxiv_2412_02866.ChernoffAndQuadratic
import Papers.arxiv_2412_02866.SphereLattice

/-!
# Hyperplane-Covering Bound, Conjecture Equivalence, and Planar Sphere-Only Construction

This module formalizes the remaining elementary bounds and concluding construction from Sections 1
and 4 of Andrew Suk and Ethan Patrick White, *"A note on the no-$(d+2)$-on-a-sphere problem"*
(`arXiv:2412.02866v1`), under standard Lean axioms:

1. **Hyperplane-covering upper bound and Conjecture 1.2 equivalence**:
   - `card_le_of_noSphereOrHyperplane_latticeCube`: any subset of $[n]^d$ ($d \ge 1$) with no
     $d + 2$ points on a sphere or hyperplane has cardinality at most $(d + 1) n$.
   - `sukWhiteSphereConjectureAt_iff_eventually`: `SukWhiteSphereConjectureAt d` is equivalent to
     its asymptotic `Filter.atTop` formulation for all sufficiently large $n$.
2. **Planar subcube $[n]^2 \subset [n]^d$ and $2$-dimensional ambient plane**:
   - `intPlanarEmbed`, `planarSubcube`, and `planarAffineSubspace` embed $[n]^2$ into the
     $2$-dimensional affine subspace $\{p \in \mathbb{R}^d \mid \forall i \ge 2,\, p_i = 1\}$
     of $[n]^d$, with cardinality $n^2$ for $d \ge 2$.
3. **Counting cospherical $(d + 2)$-subsets of `planarSubcube d n`**:
   - Intersecting a sphere on a $(d + 2)$-subset of `planarSubcube d n` ($d \ge 2$) with
     `planarAffineSubspace d` gives a $1$-sphere uniquely determined by any $3$-point subset,
     bounding `cosphericalPlanarSubsets d n` by $n^{6 + (d - 1) c_1 / \log_2 \log_2 n}$ ($n \ge 3$).
4. **Probabilistic deletion and $n^{2 - 4/(d+1) - o(1)}$ sphere-only lower bound**:
   - First-moment sampling via `bernoulliSubsetMeasure` and deletion yields subsets of
     `planarSubcube d n` (`⊆ latticeCube d n`) with no $d + 2$ points on a sphere of size
     $\ge n^{2 - 4/(d+1) - c / \log_2 \log_2 n}$
     (`exists_planarSubcube_noKOnSphere_rpow_logb_bound`,
     `exists_planarSubcube_noKOnSphere_sub_o_one`).

## Main declarations

* `Papers.arxiv_2412_02866.card_le_of_noSphereOrHyperplane_latticeCube`: $(d + 1) n$ upper bound.
* `Papers.arxiv_2412_02866.sukWhiteSphereConjectureAt_iff_eventually`: Conjecture 1.2 equivalence.
* `Papers.arxiv_2412_02866.intPlanarEmbed`, `Papers.arxiv_2412_02866.planarSubcube`,
  `Papers.arxiv_2412_02866.planarAffineSubspace`: planar subcube $[n]^2 \subset [n]^d$ and plane.
* `Papers.arxiv_2412_02866.cosphericalPlanarSubsets`,
  `Papers.arxiv_2412_02866.card_cosphericalPlanarSubsets_le`: cospherical subset upper bound.
* `Papers.arxiv_2412_02866.exists_planarSubcube_noKOnSphere_rpow_logb_bound`,
  `Papers.arxiv_2412_02866.exists_planarSubcube_noKOnSphere_sub_o_one`:
  $n^{2 - 4/(d+1) - o(1)}$ sphere-only construction in $[n]^2 \subset [n]^d$.

## Source correspondence

From `main.tex` (`arXiv:2412.02866v1`):

* Section 1, line 65: `card_le_of_noSphereOrHyperplane_latticeCube`.
* Section 1, Conjecture 1.2 (`\label{mainconj}`, lines 79--81):
  `sukWhiteSphereConjectureAt_iff_eventually`.
* Section 4, Concluding remarks (line 379): `intPlanarEmbed`, `planarSubcube`,
  `planarAffineSubspace`, `cosphericalPlanarSubsets`, `card_cosphericalPlanarSubsets_le`,
  `exists_planarSubcube_noKOnSphere_rpow_logb_bound`, `exists_planarSubcube_noKOnSphere_sub_o_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_02866

open scoped Finset

/-! ### 1. Hyperplane-Covering Bound and Conjecture 1.2 Asymptotic Equivalence -/

/-- Any subset $P \subseteq [n]^d$ ($d \ge 1$) with no $d + 2$ points on a sphere or hyperplane
has cardinality at most $(d + 1) n$. -/
theorem card_le_of_noSphereOrHyperplane_latticeCube {d n : ℕ} (hd : 1 ≤ d)
    {P : Finset (EuclideanSpace ℝ (Fin d))}
    (hP : P ⊆ latticeCube d n) (hno : NoSphereOrHyperplane d (d + 2) P) :
    #P ≤ (d + 1) * n :=
  card_le_of_noKOnHyperplane_latticeCube hd hP (noSphereOrHyperplane_iff.mp hno).2

/-- For $d \ge 1$, the Suk--White sphere conjecture at dimension $d$ holds if and only if the
$\Omega(n^{d/(d+1)})$ bound holds for all sufficiently large $n$. -/
theorem sukWhiteSphereConjectureAt_iff_eventually {d : ℕ} (hd : 1 ≤ d) :
    SukWhiteSphereConjectureAt d ↔
      ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in Filter.atTop,
        ∃ P ⊆ latticeCube d n,
          c * (n : ℝ) ^ ((d : ℝ) / ((d : ℝ) + 1)) ≤ (#P : ℝ) ∧
            NoSphereOrHyperplane d (d + 2) P := by
  rw [sukWhiteSphereConjectureAt_iff]
  constructor
  · rintro ⟨c, hc_pos, hc⟩; exact ⟨c, hc_pos, Filter.eventually_atTop.mpr ⟨1, hc⟩⟩
  · rintro ⟨c₀, hc₀_pos, hev⟩
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
    let M : ℕ := max N₀ 1
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    let e : ℝ := (d : ℝ) / ((d : ℝ) + 1)
    let c : ℝ := min c₀ ((M : ℝ) ^ (-e))
    have hc_pos : 0 < c := lt_min hc₀_pos (Real.rpow_pos_of_pos hM_pos (-e))
    refine ⟨c, hc_pos, fun n hn ↦ ?_⟩
    by_cases hNn : N₀ ≤ n
    · obtain ⟨P, hP_sub, hP_card, hP_no⟩ := hN₀ n hNn
      exact ⟨P, hP_sub, (mul_le_mul_of_nonneg_right (min_le_left _ _)
        (Real.rpow_nonneg (Nat.cast_nonneg n) e)).trans hP_card, hP_no⟩
    · refine ⟨{intToEuclidean d (fun _ ↦ 1)},
        Finset.singleton_subset_iff.mpr (intToEuclidean_ones_mem hn), ?_,
        noSphereOrHyperplane_of_card_lt (by rw [Finset.card_singleton]; omega)⟩
      rw [Finset.card_singleton, Nat.cast_one]
      have hrpow_le : (n : ℝ) ^ e ≤ (M : ℝ) ^ e :=
        Real.rpow_le_rpow (Nat.cast_nonneg n) (Nat.cast_le.mpr (by omega)) (by positivity)
      have hmul_le : c * (n : ℝ) ^ e ≤ (M : ℝ) ^ (-e) * (M : ℝ) ^ e :=
        mul_le_mul (min_le_right _ _) hrpow_le (Real.rpow_nonneg (Nat.cast_nonneg n) e)
          (Real.rpow_pos_of_pos hM_pos (-e)).le
      rwa [← Real.rpow_add hM_pos, neg_add_cancel, Real.rpow_zero] at hmul_le

/-! ### 2. Planar Subcube $[n]^2 \subset [n]^d$ and $2$-Dimensional Ambient Plane -/

/-- Embedding of $\mathbb{Z}^2$ into $\mathbb{Z}^d$ fixing all coordinates beyond the first two
to $1$. -/
def intPlanarEmbed (d : ℕ) (x : Fin 2 → ℤ) : Fin d → ℤ :=
  fun i ↦ if h : i.1 < 2 then x ⟨i.1, h⟩ else 1

/-- Definitional unfolding of `intPlanarEmbed`. -/
theorem intPlanarEmbed_def (d : ℕ) (x : Fin 2 → ℤ) :
    intPlanarEmbed d x = fun i ↦ if h : i.1 < 2 then x ⟨i.1, h⟩ else 1 := by rfl

/-- Coordinate evaluation of `intPlanarEmbed`. -/
@[simp, grind =]
theorem intPlanarEmbed_apply (d : ℕ) (x : Fin 2 → ℤ) (i : Fin d) :
    intPlanarEmbed d x i = if h : i.1 < 2 then x ⟨i.1, h⟩ else 1 := by rfl

/-- On coordinates $i < 2$, `intPlanarEmbed` evaluates to the corresponding planar coordinate. -/
theorem intPlanarEmbed_apply_lt (d : ℕ) (x : Fin 2 → ℤ) {i : Fin d} (hi : i.1 < 2) :
    intPlanarEmbed d x i = x ⟨i.1, hi⟩ := by
  rw [intPlanarEmbed_apply, dite_eq_left_of_eq_true (eq_true hi)]

/-- On coordinates $i \ge 2$, `intPlanarEmbed` evaluates to $1$. -/
theorem intPlanarEmbed_apply_ge (d : ℕ) (x : Fin 2 → ℤ) {i : Fin d} (hi : 2 ≤ i.1) :
    intPlanarEmbed d x i = 1 := by
  rw [intPlanarEmbed_apply, dite_eq_right_of_eq_false (eq_false (by omega))]

/-- For $d \ge 2$, `intPlanarEmbed d` is injective. -/
theorem intPlanarEmbed_injective {d : ℕ} (hd : 2 ≤ d) : Function.Injective (intPlanarEmbed d) := by
  intro x y hxy; ext j
  have hj : (⟨j.1, by omega⟩ : Fin d).1 < 2 := j.2
  have hcoord := congr_fun hxy ⟨j.1, by omega⟩
  rwa [intPlanarEmbed_apply_lt d x hj, intPlanarEmbed_apply_lt d y hj] at hcoord

/-- For $n \ge 1$, `intPlanarEmbed d` maps $\{1, \dots, n\}^2$ into $\{1, \dots, n\}^d$. -/
theorem intPlanarEmbed_mem_intGridCube {d n : ℕ} (hn : 1 ≤ n) {x : Fin 2 → ℤ}
    (hx : x ∈ intGridCube 2 n) : intPlanarEmbed d x ∈ intGridCube d n := by
  rw [mem_intGridCube] at hx ⊢; intro i
  by_cases hi : i.1 < 2
  · rw [intPlanarEmbed_apply_lt d x hi]; exact hx ⟨i.1, hi⟩
  · rw [intPlanarEmbed_apply_ge d x (by omega)]; exact ⟨le_rfl, by exact_mod_cast hn⟩

/-- The embedded planar lattice square $[n]^2 \subset [n]^d$ inside `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def planarSubcube (d n : ℕ) : Finset (EuclideanSpace ℝ (Fin d)) :=
  ((intGridCube 2 n).image (intPlanarEmbed d)).map (intToEuclidean d)

/-- Definitional unfolding of `planarSubcube`. -/
theorem planarSubcube_def (d n : ℕ) :
    planarSubcube d n = ((intGridCube 2 n).image (intPlanarEmbed d)).map (intToEuclidean d) := by
  rfl

/-- Membership characterization for `planarSubcube d n`. -/
@[simp, grind =]
theorem mem_planarSubcube {d n : ℕ} {p : EuclideanSpace ℝ (Fin d)} :
    p ∈ planarSubcube d n ↔
      ∃ x ∈ intGridCube 2 n, intToEuclidean d (intPlanarEmbed d x) = p := by
  simp [planarSubcube_def]

/-- For $n \ge 1$, `planarSubcube d n` is contained in `latticeCube d n`. -/
theorem planarSubcube_subset_latticeCube {d n : ℕ} (hn : 1 ≤ n) :
    planarSubcube d n ⊆ latticeCube d n := by
  intro p hp
  obtain ⟨x, hx, rfl⟩ := mem_planarSubcube.mp hp
  exact intToEuclidean_mem_latticeCube.mpr (intPlanarEmbed_mem_intGridCube hn hx)

/-- For $d \ge 2$, the planar subcube $[n]^2 \subset [n]^d$ has cardinality $n^2$. -/
theorem card_planarSubcube {d n : ℕ} (hd : 2 ≤ d) : #(planarSubcube d n) = n ^ 2 := by
  rw [planarSubcube_def, Finset.card_map,
    Finset.card_image_of_injective _ (intPlanarEmbed_injective hd), card_intGridCube]

/-- For $n \ge 1$, the all-ones point $(1, \dots, 1)$ belongs to `planarSubcube d n`. -/
theorem intToEuclidean_ones_mem_planarSubcube {d n : ℕ} (hn : 1 ≤ n) :
    intToEuclidean d (fun _ ↦ 1) ∈ planarSubcube d n := by
  refine mem_planarSubcube.mpr ⟨fun _ ↦ 1, ones_mem_intGridCube hn, ?_⟩
  congr 1; ext i; rw [intPlanarEmbed_apply]; split_ifs <;> rfl

/-- Linear direction subspace $\{v \in \mathbb{R}^d \mid \forall i \ge 2,\, v_i = 0\}$ of
`planarAffineSubspace d`. -/
noncomputable def planarDirection (d : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin d)) where
  carrier := {v | ∀ i : Fin d, 2 ≤ i.1 → v.ofLp i = 0}
  zero_mem' := fun _ _ ↦ rfl
  add_mem' := fun {a b} ha hb i hi ↦ by
    change a.ofLp i + b.ofLp i = 0; rw [ha i hi, hb i hi, add_zero]
  smul_mem' := fun r {v} hv i hi ↦ by
    change r * v.ofLp i = 0; rw [hv i hi, mul_zero]

/-- Carrier unfolding of `planarDirection`. -/
theorem planarDirection_def (d : ℕ) :
    (planarDirection d : Set (EuclideanSpace ℝ (Fin d))) =
      {v : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, 2 ≤ i.1 → v.ofLp i = 0} := by rfl

/-- Membership characterization for `planarDirection d`. -/
@[simp, grind =]
theorem mem_planarDirection {d : ℕ} {v : EuclideanSpace ℝ (Fin d)} :
    v ∈ planarDirection d ↔ ∀ i : Fin d, 2 ≤ i.1 → v.ofLp i = 0 := by rfl

/-- The $2$-dimensional affine coordinate plane $\{p \in \mathbb{R}^d \mid \forall i \ge 2,\,
p_i = 1\}$ containing `planarSubcube d n`. -/
noncomputable def planarAffineSubspace (d : ℕ) : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)) :=
  AffineSubspace.mk' (intToEuclidean d (fun _ ↦ 1)) (planarDirection d)

/-- Definitional unfolding of `planarAffineSubspace`. -/
theorem planarAffineSubspace_def (d : ℕ) :
    planarAffineSubspace d =
      AffineSubspace.mk' (intToEuclidean d (fun _ ↦ 1)) (planarDirection d) := by rfl

/-- Membership characterization for `planarAffineSubspace d`. -/
@[simp, grind =]
theorem mem_planarAffineSubspace {d : ℕ} {p : EuclideanSpace ℝ (Fin d)} :
    p ∈ planarAffineSubspace d ↔ ∀ i : Fin d, 2 ≤ i.1 → p.ofLp i = 1 := by
  rw [planarAffineSubspace_def, AffineSubspace.mem_mk', mem_planarDirection]
  refine forall₂_congr fun i _ ↦ ?_
  change p.ofLp i - (intToEuclidean d (fun _ ↦ 1)).ofLp i = 0 ↔ _
  rw [intToEuclidean_ofLp, Int.cast_one, sub_eq_zero]

/-- The affine plane `planarAffineSubspace d` is always nonempty. -/
theorem planarAffineSubspace_nonempty (d : ℕ) :
    (planarAffineSubspace d : Set (EuclideanSpace ℝ (Fin d))).Nonempty :=
  ⟨intToEuclidean d (fun _ ↦ 1), mem_planarAffineSubspace.mpr fun i _ ↦ by simp⟩

/-- For $d \ge 2$, the direction of `planarAffineSubspace d` has dimension $2$. -/
theorem finrank_planarAffineSubspace_direction {d : ℕ} (hd : 2 ≤ d) :
    Module.finrank ℝ (planarAffineSubspace d).direction = 2 := by
  rw [planarAffineSubspace_def, AffineSubspace.direction_mk']
  let φ : planarDirection d →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun v j ↦ v.1.ofLp ⟨j.1, by omega⟩
      map_add' := fun _ _ ↦ by ext j; rfl
      map_smul' := fun _ _ ↦ by ext j; rfl }
  let ψ : (Fin 2 → ℝ) →ₗ[ℝ] planarDirection d :=
    { toFun := fun c ↦ ⟨WithLp.toLp 2 (fun i : Fin d ↦ if h : i.1 < 2 then c ⟨i.1, h⟩ else 0),
        mem_planarDirection.mpr fun i hi ↦ by simp [show ¬ i.1 < 2 by omega]⟩
      map_add' := fun a b ↦ Subtype.ext (PiLp.ext fun i ↦ by
        change (if h : i.1 < 2 then (a + b) ⟨i.1, h⟩ else (0 : ℝ)) =
          (if h : i.1 < 2 then a ⟨i.1, h⟩ else 0) + (if h : i.1 < 2 then b ⟨i.1, h⟩ else 0)
        split_ifs <;> simp)
      map_smul' := fun r a ↦ Subtype.ext (PiLp.ext fun i ↦ by
        change (if h : i.1 < 2 then (r • a) ⟨i.1, h⟩ else (0 : ℝ)) =
          r * (if h : i.1 < 2 then a ⟨i.1, h⟩ else 0)
        split_ifs <;> simp) }
  let e : planarDirection d ≃ₗ[ℝ] (Fin 2 → ℝ) := LinearEquiv.ofLinearMap φ ψ
    (LinearMap.ext fun c ↦ funext fun j ↦ by
      have hj : (⟨j.1, by omega⟩ : Fin d).1 < 2 := j.2
      change (if h : (⟨j.1, by omega⟩ : Fin d).1 < 2 then
        c ⟨(⟨j.1, by omega⟩ : Fin d).1, h⟩ else 0) = c j
      rw [dite_eq_left_of_eq_true (eq_true hj)])
    (LinearMap.ext fun v ↦ Subtype.ext (PiLp.ext fun i ↦ by
      change (if h : i.1 < 2 then v.1.ofLp ⟨i.1, by omega⟩ else 0) = v.1.ofLp i
      split_ifs with hi
      · congr 1
      · exact (mem_planarDirection.mp v.2 i (by omega)).symm))
  rw [e.finrank_eq, Module.finrank_fin_fun]

/-- Every point of `planarSubcube d n` lies in `planarAffineSubspace d`. -/
theorem coe_planarSubcube_subset_planarAffineSubspace (d n : ℕ) :
    (planarSubcube d n : Set (EuclideanSpace ℝ (Fin d))) ⊆
      (planarAffineSubspace d : Set (EuclideanSpace ℝ (Fin d))) := by
  intro p hp
  obtain ⟨x, _, rfl⟩ := mem_planarSubcube.mp hp
  rw [SetLike.mem_coe, mem_planarAffineSubspace]
  intro i hi; rw [intToEuclidean_ofLp, intPlanarEmbed_apply_ge d x hi, Int.cast_one]

/-! ### 3. Counting Cospherical $(d + 2)$-Subsets of the Planar Subcube -/

/-- Finite collection of all $(d + 2)$-element subsets of `planarSubcube d n` lying on a common
sphere in $\mathbb{R}^d$. -/
noncomputable def cosphericalPlanarSubsets (d n : ℕ) :
    Finset (Finset (EuclideanSpace ℝ (Fin d))) :=
  @Finset.filter _ (LiesOnSphere d) (Classical.decPred _)
    ((planarSubcube d n).powersetCard (d + 2))

/-- Definitional unfolding of `cosphericalPlanarSubsets`. -/
theorem cosphericalPlanarSubsets_def (d n : ℕ) :
    cosphericalPlanarSubsets d n =
      @Finset.filter _ (LiesOnSphere d) (Classical.decPred _)
        ((planarSubcube d n).powersetCard (d + 2)) := by rfl

/-- Membership characterization for `cosphericalPlanarSubsets d n`. -/
@[simp, grind =]
theorem mem_cosphericalPlanarSubsets {d n : ℕ} {T : Finset (EuclideanSpace ℝ (Fin d))} :
    T ∈ cosphericalPlanarSubsets d n ↔
      T ⊆ planarSubcube d n ∧ #T = d + 2 ∧ LiesOnSphere d T := by
  rw [cosphericalPlanarSubsets_def, @Finset.mem_filter _ (LiesOnSphere d) (Classical.decPred _),
    Finset.mem_powersetCard, and_assoc]

private lemma choose_le_pow : ∀ N m : ℕ, N.choose m ≤ N ^ m
  | 0, 0 => by simp
  | 0, _ + 1 => by simp
  | _, 0 => by simp
  | N + 1, m + 1 => by
    rw [Nat.choose_succ_succ]
    calc N.choose m + N.choose (m + 1) ≤ N ^ m + N ^ (m + 1) :=
        Nat.add_le_add (choose_le_pow N m) (choose_le_pow N (m + 1))
      _ = N ^ m * (N + 1) := by ring
      _ ≤ (N + 1) ^ m * (N + 1) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ N) m)
      _ = (N + 1) ^ (m + 1) := (pow_succ (N + 1) m).symm

private lemma logb_two_logb_two_pos_and_ratio_ge_one {n : ℕ} (hn : 3 ≤ n) :
    0 < Real.logb 2 (Real.logb 2 (n : ℝ)) ∧
      1 ≤ Real.logb 2 (n : ℝ) / Real.logb 2 (Real.logb 2 (n : ℝ)) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_ge_half : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  set u : ℝ := Real.logb 2 (n : ℝ)
  have hu_gt_one : 1 < u := by
    change 1 < Real.logb 2 (n : ℝ); rw [Real.logb, one_lt_div hlog2_pos]
    exact Real.log_lt_log zero_lt_two (by exact_mod_cast (by omega : 2 < n))
  have hlogu_pos : 0 < Real.log u := Real.log_pos hu_gt_one
  have hlogbu_pos : 0 < Real.logb 2 u := div_pos hlogu_pos hlog2_pos
  refine ⟨hlogbu_pos, (one_le_div hlogbu_pos).mpr ?_⟩
  have h := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < u) (Real.exp_pos 1))
  rw [Real.log_div (by linarith) (Real.exp_pos 1).ne', Real.log_exp] at h
  have hdiv : Real.log u / Real.log 2 ≤ Real.log u / (1 / 2) :=
    div_le_div_of_nonneg_left hlogu_pos.le (by norm_num) hlog2_ge_half
  have hexp_ge2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hlog_le : Real.log u ≤ u / 2 :=
    by linarith [div_le_div_of_nonneg_left (by linarith : 0 ≤ u) zero_lt_two hexp_ge2]
  change Real.log u / Real.log 2 ≤ u; linarith

private lemma two_rpow_le_rpow_div_logb_logb {n : ℕ} (hn : 3 ≤ n) {c : ℝ} (hc : 0 ≤ c) :
    (2 : ℝ) ^ c ≤ (n : ℝ) ^ (c / Real.logb 2 (Real.logb 2 (n : ℝ))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  calc (2 : ℝ) ^ c = (2 : ℝ) ^ (c * 1) := by rw [mul_one]
    _ ≤ (2 : ℝ) ^ (c * (Real.logb 2 (n : ℝ) / Real.logb 2 (Real.logb 2 (n : ℝ)))) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two
          (mul_le_mul_of_nonneg_left (logb_two_logb_two_pos_and_ratio_ge_one hn).2 hc)
    _ = (n : ℝ) ^ (c / Real.logb 2 (Real.logb 2 (n : ℝ))) := by
        rw [show c * (Real.logb 2 (n : ℝ) / Real.logb 2 (Real.logb 2 (n : ℝ))) =
          Real.logb 2 (n : ℝ) * (c / Real.logb 2 (Real.logb 2 (n : ℝ))) by ring,
          Real.rpow_mul zero_le_two, Real.rpow_logb zero_lt_two (by norm_num) hn_pos]

private lemma affineIndependent_of_card_three_subset_isSphere {d : ℕ}
    {B : Finset (EuclideanSpace ℝ (Fin d))} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hcard : #B = 3) (hS : IsSphere d S) (hBS : (B : Set (EuclideanSpace ℝ (Fin d))) ⊆ S) :
    AffineIndependent ℝ ((↑) : B → EuclideanSpace ℝ (Fin d)) := by
  obtain ⟨p₁, p₂, p₃, hp₁₂, hp₁₃, hp₂₃, rfl⟩ := Finset.card_eq_three.mp hcard
  have hnot_col := not_collinear_of_mem_isSphere hS
    (hBS (by simp)) (hBS (by simp)) (hBS (by simp)) hp₁₂ hp₁₃ hp₂₃
  have hrange3 : Set.range ![p₁, p₂, p₃] = ({p₁, p₂, p₃} : Set (EuclideanSpace ℝ (Fin d))) := by
    ext x; simp only [Set.mem_range, Matrix.cons_val_fin_one, Fin.exists_fin_succ,
      Matrix.cons_val_zero, Matrix.cons_val_succ, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have haff3 := affineIndependent_iff_not_collinear.mpr (hrange3.symm ▸ hnot_col)
  have hfr3 : Module.finrank ℝ
      (vectorSpan ℝ ({p₁, p₂, p₃} : Set (EuclideanSpace ℝ (Fin d)))) = 2 := by
    rw [← hrange3]; exact haff3.finrank_vectorSpan (by simp)
  have hset_B : Set.range ((↑) : ({p₁, p₂, p₃} : Finset (EuclideanSpace ℝ (Fin d))) →
      EuclideanSpace ℝ (Fin d)) = ({p₁, p₂, p₃} : Set (EuclideanSpace ℝ (Fin d))) := by
    ext x; simp
  exact (affineIndependent_iff_finrank_vectorSpan_eq ℝ
    ((↑) : ({p₁, p₂, p₃} : Finset (EuclideanSpace ℝ (Fin d))) → EuclideanSpace ℝ (Fin d))
    (by simpa using hcard)).mpr (by rw [hset_B, hfr3])

private lemma exists_isKSphere_one_of_subset_planarSubcube_liesOnSphere {d n : ℕ} (hd : 2 ≤ d)
    {T : Finset (EuclideanSpace ℝ (Fin d))} (hT_sub : T ⊆ planarSubcube d n)
    (hT_card : 3 ≤ #T) (hT_sph : LiesOnSphere d T) :
    ∃ (C S : Set (EuclideanSpace ℝ (Fin d))), IsSphere d S ∧ IsKSphere d 1 C ∧
        (T : Set (EuclideanSpace ℝ (Fin d))) ⊆ S ∧ (T : Set (EuclideanSpace ℝ (Fin d))) ⊆ C := by
  obtain ⟨S, hS, hTS⟩ := liesOnSphere_iff.mp hT_sph
  let C : Set (EuclideanSpace ℝ (Fin d)) :=
    (planarAffineSubspace d : Set (EuclideanSpace ℝ (Fin d))) ∩ S
  have hTC : (T : Set (EuclideanSpace ℝ (Fin d))) ⊆ C := fun x hx ↦
    ⟨coe_planarSubcube_subset_planarAffineSubspace d n
      (Finset.mem_coe.mpr (hT_sub (Finset.mem_coe.mp hx))), hTS hx⟩
  rcases affineSubspace_inter_isSphere_dichotomy (planarAffineSubspace_nonempty d)
    (by rw [finrank_planarAffineSubspace_direction hd]) hS with hemp | ⟨p, hsing⟩ | hC
  · exfalso; obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < #T)
    have hmem := hTC hx; rw [show C = ∅ from hemp] at hmem; exact hmem
  · exfalso
    have hsub_sing : T ⊆ ({p} : Finset (EuclideanSpace ℝ (Fin d))) := fun x hx ↦ by
      have hmem := hTC hx; rw [show C = {p} from hsing] at hmem; simpa using hmem
    have hle1 : #T ≤ 1 := (Finset.card_le_card hsub_sing).trans (by simp); omega
  · exact ⟨C, S, hS, hC, hTS, hTC⟩

/-- For every dimension $d \ge 2$, there exists $c_1 \ge 2$ such that for every $n \ge 3$, the
number of cospherical $(d + 2)$-element subsets of `planarSubcube d n` is at most
$n^{6 + (d - 1) c_1 / \log_2 \log_2 n}$. -/
theorem card_cosphericalPlanarSubsets_le {d : ℕ} (hd : 2 ≤ d) :
    ∃ c₁ : ℝ, 2 ≤ c₁ ∧ ∀ {n : ℕ}, 3 ≤ n →
      (#(cosphericalPlanarSubsets d n) : ℝ) ≤
        (n : ℝ) ^ (6 + ((d : ℝ) - 1) * c₁ / Real.logb 2 (Real.logb 2 (n : ℝ))) := by
  obtain ⟨c₁, hc₁_ge2, hc₁_bound⟩ := exists_isKSphere_one_latticeCube_bound hd
  refine ⟨c₁, hc₁_ge2, fun {n} hn ↦ ?_⟩
  classical
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  let ℬ₃ : Finset (Finset (EuclideanSpace ℝ (Fin d))) :=
    ((planarSubcube d n).powersetCard 3).filter fun B ↦
      AffineIndependent ℝ ((↑) : B → EuclideanSpace ℝ (Fin d)) ∧
        ∃ C : Set (EuclideanSpace ℝ (Fin d)),
          IsKSphere d 1 C ∧ (B : Set (EuclideanSpace ℝ (Fin d))) ⊆ C
  let sliceOf : Finset (EuclideanSpace ℝ (Fin d)) → Finset (EuclideanSpace ℝ (Fin d)) := fun B ↦
    if h : ∃ C : Set (EuclideanSpace ℝ (Fin d)),
        IsKSphere d 1 C ∧ (B : Set (EuclideanSpace ℝ (Fin d))) ⊆ C
    then latticeCubeSlice d n (Classical.choose h) else ∅
  have hcov : cosphericalPlanarSubsets d n ⊆
      ℬ₃.biUnion fun B ↦ ((sliceOf B).powersetCard (d - 1)).image (B ∪ ·) := by
    intro T hT
    obtain ⟨hT_sub, hT_card, hT_sph⟩ := mem_cosphericalPlanarSubsets.mp hT
    obtain ⟨C, S, hS, hC, hTS, hTC⟩ :=
      exists_isKSphere_one_of_subset_planarSubcube_liesOnSphere hd hT_sub (by omega) hT_sph
    obtain ⟨B, hBT, hB_card⟩ := Finset.exists_subset_card_eq (by omega : 3 ≤ #T)
    have hB_aff := affineIndependent_of_card_three_subset_isSphere hB_card hS
      (Set.Subset.trans (Finset.coe_subset.mpr hBT) hTS)
    have hexC : ∃ C' : Set (EuclideanSpace ℝ (Fin d)),
        IsKSphere d 1 C' ∧ (B : Set (EuclideanSpace ℝ (Fin d))) ⊆ C' :=
      ⟨C, hC, Set.Subset.trans (Finset.coe_subset.mpr hBT) hTC⟩
    have hC_eq := eq_of_isKSphere_of_affineIndependent (by omega : #B = 1 + 2) hB_aff
      (Classical.choose_spec hexC).1 hC (Classical.choose_spec hexC).2
      (Set.Subset.trans (Finset.coe_subset.mpr hBT) hTC)
    have hT_slice : T ⊆ sliceOf B := by
      dsimp only [sliceOf]; rw [dite_eq_left_of_eq_true (eq_true hexC), hC_eq]
      exact fun x hx ↦ mem_latticeCubeSlice.mpr
        ⟨planarSubcube_subset_latticeCube hn1 (hT_sub hx), hTC hx⟩
    have hcard_sdiff : #(T \ B) = d - 1 := by
      have := Finset.card_sdiff_add_card_eq_card hBT; omega
    exact Finset.mem_biUnion.mpr ⟨B, Finset.mem_filter.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨hBT.trans hT_sub, hB_card⟩, hB_aff, hexC⟩,
      Finset.mem_image.mpr ⟨T \ B, Finset.mem_powersetCard.mpr
        ⟨Finset.sdiff_subset.trans hT_slice, hcard_sdiff⟩, Finset.union_sdiff_of_subset hBT⟩⟩
  have hℬ₃_card : #ℬ₃ ≤ n ^ 6 := by
    calc #ℬ₃ ≤ #((planarSubcube d n).powersetCard 3) := Finset.card_filter_le _ _
      _ = (n ^ 2).choose 3 := by rw [Finset.card_powersetCard, card_planarSubcube hd]
      _ ≤ (n ^ 2) ^ 3 := choose_le_pow (n ^ 2) 3
      _ = n ^ 6 := by rw [← pow_mul]
  have hterm_bound : ∀ B ∈ ℬ₃, (#(((sliceOf B).powersetCard (d - 1)).image (B ∪ ·)) : ℝ) ≤
      (n : ℝ) ^ (((d : ℝ) - 1) * c₁ / Real.logb 2 (Real.logb 2 (n : ℝ))) := by
    intro B hB
    obtain ⟨_, _, hexC⟩ := Finset.mem_filter.mp hB
    have hslice_le : (#(sliceOf B) : ℝ) ≤ (n : ℝ) ^ (c₁ / Real.logb 2 (Real.logb 2 (n : ℝ))) := by
      dsimp only [sliceOf]; rw [dite_eq_left_of_eq_true (eq_true hexC)]
      exact hc₁_bound hn (Classical.choose_spec hexC).1
    calc (#(((sliceOf B).powersetCard (d - 1)).image (B ∪ ·)) : ℝ)
        ≤ (#(sliceOf B) : ℝ) ^ (d - 1) := by
          exact_mod_cast Finset.card_image_le.trans
            (by rw [Finset.card_powersetCard]; exact choose_le_pow #(sliceOf B) (d - 1))
      _ ≤ ((n : ℝ) ^ (c₁ / Real.logb 2 (Real.logb 2 (n : ℝ)))) ^ (d - 1) :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hslice_le (d - 1)
      _ = (n : ℝ) ^ (((d : ℝ) - 1) * c₁ / Real.logb 2 (Real.logb 2 (n : ℝ))) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le,
            Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]; congr 1; ring
  calc (#(cosphericalPlanarSubsets d n) : ℝ)
      ≤ ∑ B ∈ ℬ₃, (#(((sliceOf B).powersetCard (d - 1)).image (B ∪ ·)) : ℝ) := by
        exact_mod_cast (Finset.card_le_card hcov).trans Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ ℬ₃, (n : ℝ) ^ (((d : ℝ) - 1) * c₁ / Real.logb 2 (Real.logb 2 (n : ℝ))) :=
        Finset.sum_le_sum hterm_bound
    _ ≤ (n : ℝ) ^ (6 : ℝ) *
        (n : ℝ) ^ (((d : ℝ) - 1) * c₁ / Real.logb 2 (Real.logb 2 (n : ℝ))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hn_pos.le _)
        have : (#ℬ₃ : ℝ) ≤ ((n ^ 6 : ℕ) : ℝ) := by exact_mod_cast hℬ₃_card
        rwa [Nat.cast_pow, ← Real.rpow_natCast, show ((6 : ℕ) : ℝ) = (6 : ℝ) by norm_num] at this
    _ = (n : ℝ) ^ (6 + ((d : ℝ) - 1) * c₁ / Real.logb 2 (Real.logb 2 (n : ℝ))) := by
        rw [← Real.rpow_add hn_pos]

/-! ### 4. Probabilistic Deletion and $n^{2 - 4/(d+1) - o(1)}$ Sphere-Only Lower Bound -/

private lemma exists_subset_no_forbidden_of_bernoulli {α : Type*} (U : Finset α)
    (ℬ : Finset (Finset α)) {k : ℕ} (hk : 1 ≤ k) (hℬ : ∀ T ∈ ℬ, T ⊆ U ∧ #T = k)
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ∃ P ⊆ U, q * (#U : ℝ) - q ^ k * (#ℬ : ℝ) ≤ (#P : ℝ) ∧ ∀ T ∈ ℬ, ¬ (T ⊆ P) := by
  classical
  let μ := bernoulliSubsetMeasure U q hq0 hq1
  let del : Finset α → Finset α := fun T ↦ if h : T.Nonempty then {Classical.choose h} else ∅
  let bad : (U → Bool) → Finset (Finset α) := fun ω ↦ ℬ.filter fun T ↦ T ⊆ sampledFinset U ω
  let f : (U → Bool) → ℝ := fun ω ↦ (#(sampledFinset U ω) : ℝ) - (#(bad ω) : ℝ)
  let c : ℝ := q * (#U : ℝ) - q ^ k * (#ℬ : ℝ)
  have hint_sample : ∫ ω, (#(sampledFinset U ω) : ℝ) ∂μ = q * (#U : ℝ) := by
    rw [show (fun ω : U → Bool ↦ (#(sampledFinset U ω) : ℝ)) =
        fun ω ↦ (#(U ∩ sampledFinset U ω) : ℝ) by
      ext ω; rw [Finset.inter_eq_right.mpr (sampledFinset_subset U ω)]]
    exact integral_card_inter_sampledFinset Finset.Subset.rfl q hq0 hq1
  have hint : ∫ ω, f ω ∂μ = c := by
    dsimp only [f, c, bad]
    rw [MeasureTheory.integral_sub MeasureTheory.Integrable.of_finite
      MeasureTheory.Integrable.of_finite, hint_sample,
      integral_card_filter_subset_sampledFinset hℬ q hq0 hq1]
  obtain ⟨ω, hω⟩ : ∃ ω : U → Bool, c ≤ f ω := by
    by_contra! hlt
    have hint0 : ∫ ω, (c - f ω) ∂μ = 0 := by
      rw [MeasureTheory.integral_sub (MeasureTheory.integrable_const c)
        MeasureTheory.Integrable.of_finite, MeasureTheory.integral_const,
        MeasureTheory.measureReal_def, MeasureTheory.measure_univ, ENNReal.toReal_one, one_smul,
        hint, sub_self]
    obtain ⟨ω, hω⟩ := ((MeasureTheory.integral_eq_zero_iff_of_nonneg
      (fun ω ↦ sub_nonneg.mpr (hlt ω).le) MeasureTheory.Integrable.of_finite).mp hint0).exists
    change c - f ω = 0 at hω; linarith [hlt ω]
  let D : Finset α := (bad ω).biUnion del
  refine ⟨sampledFinset U ω \ D, Finset.sdiff_subset.trans (sampledFinset_subset U ω), ?_, ?_⟩
  · have hdel_card : #D ≤ #(bad ω) := Finset.card_biUnion_le.trans
      ((Finset.sum_le_sum (g := fun _ ↦ 1) fun T _ ↦ by
        dsimp only [del]; split_ifs <;> simp).trans (by simp))
    have hsub : sampledFinset U ω ⊆ (sampledFinset U ω \ D) ∪ D := fun x hx ↦ by
      by_cases hxD : x ∈ D <;> simp [hx, hxD]
    have h1 : (#(sampledFinset U ω) : ℝ) ≤ (#(sampledFinset U ω \ D) : ℝ) + (#D : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h2 : (#D : ℝ) ≤ (#(bad ω) : ℝ) := by exact_mod_cast hdel_card
    dsimp only [f] at hω; linarith
  · intro T hT hTP
    have hne : T.Nonempty := Finset.card_pos.mp (by rw [(hℬ T hT).2]; omega)
    have hx_del : Classical.choose hne ∈ del T := by
      dsimp only [del]; rw [dite_eq_left_of_eq_true (eq_true hne)]
      exact Finset.mem_singleton_self _
    exact (Finset.mem_sdiff.mp (hTP (Classical.choose_spec hne))).2
      (Finset.mem_biUnion.mpr ⟨T, Finset.mem_filter.mpr ⟨hT, hTP.trans Finset.sdiff_subset⟩,
        hx_del⟩)

/-- For every dimension $d \ge 2$, there exists a constant $c > 0$ such that for all $n \ge 3$,
the planar subcube `planarSubcube d n ⊆ latticeCube d n` contains a subset $P$ of size at least
$n^{2 - 4/(d+1) - c / \log_2 \log_2 n}$ with no $d + 2$ points on a sphere. -/
theorem exists_planarSubcube_noKOnSphere_rpow_logb_bound {d : ℕ} (hd : 2 ≤ d) :
    ∃ c > (0 : ℝ), ∀ n : ℕ, 3 ≤ n →
      ∃ P ⊆ planarSubcube d n, P ⊆ latticeCube d n ∧
        (n : ℝ) ^ ((2 : ℝ) - (4 : ℝ) / ((d : ℝ) + 1) -
          c / Real.logb 2 (Real.logb 2 (n : ℝ))) ≤ (#P : ℝ) ∧
        NoKOnSphere d (d + 2) P := by
  obtain ⟨c₁, hc₁_ge2, hc₁_bound⟩ := card_cosphericalPlanarSubsets_le hd
  have hd_add_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hd_sub_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have h2d : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  let a : ℝ := ((d : ℝ) - 1) * c₁
  let c₂ : ℝ := a / ((d : ℝ) + 1)
  let k : ℝ := 1 + 1 / ((d : ℝ) + 1)
  have hc₂_pos : 0 < c₂ := div_pos (mul_pos hd_sub_pos (by linarith)) hd_add_pos
  have hk_pos : 0 < k := by positivity
  refine ⟨c₂ + k, add_pos hc₂_pos hk_pos, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  obtain ⟨hL_pos, _⟩ := logb_two_logb_two_pos_and_ratio_ge_one hn
  set L : ℝ := Real.logb 2 (Real.logb 2 (n : ℝ))
  let q : ℝ := (2 : ℝ) ^ (-1 / ((d : ℝ) + 1)) * (n : ℝ) ^ (-(4 : ℝ) / ((d : ℝ) + 1) - c₂ / L)
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 1 := by
    have h1 : (2 : ℝ) ^ (-1 / ((d : ℝ) + 1)) ≤ 1 :=
      (Real.rpow_le_rpow_of_exponent_le one_le_two
        (div_nonpos_of_nonpos_of_nonneg (by norm_num) hd_add_pos.le)).trans_eq (Real.rpow_zero 2)
    have h2 : (n : ℝ) ^ (-(4 : ℝ) / ((d : ℝ) + 1) - c₂ / L) ≤ 1 :=
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (sub_nonpos.mpr
        ((div_nonpos_of_nonpos_of_nonneg (by norm_num) hd_add_pos.le).trans
          (by positivity)))).trans_eq (Real.rpow_zero _)
    exact (mul_le_mul h1 h2 (Real.rpow_nonneg hn_pos.le _) zero_le_one).trans_eq (mul_one 1)
  obtain ⟨P, hP_sub, hP_card, hP_avoid⟩ := exists_subset_no_forbidden_of_bernoulli
    (planarSubcube d n) (cosphericalPlanarSubsets d n) (by omega : 1 ≤ d + 2)
    (fun T hT ↦ ⟨(mem_cosphericalPlanarSubsets.mp hT).1, (mem_cosphericalPlanarSubsets.mp hT).2.1⟩)
    hq0 hq1
  refine ⟨P, hP_sub, hP_sub.trans (planarSubcube_subset_latticeCube hn1), ?_, ?_⟩
  · have hq_pow : q ^ (d + 1) = (1 / 2 : ℝ) * (n : ℝ) ^ (-4 - a / L) := by
      rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_natCast ((n : ℝ) ^ _),
        ← Real.rpow_mul zero_le_two, ← Real.rpow_mul hn_pos.le,
        show ((d + 1 : ℕ) : ℝ) = (d : ℝ) + 1 by push_cast; ring,
        show -1 / ((d : ℝ) + 1) * ((d : ℝ) + 1) = -1 by field_simp [hd_add_pos.ne'],
        show (-(4 : ℝ) / ((d : ℝ) + 1) - c₂ / L) * ((d : ℝ) + 1) = -4 - a / L by
          dsimp only [c₂]; field_simp [hd_add_pos.ne', hL_pos.ne'],
        Real.rpow_neg_one]; norm_num
    have hpow_mul : q ^ (d + 1) * (#(cosphericalPlanarSubsets d n) : ℝ) ≤
        (1 / 2 : ℝ) * (n : ℝ) ^ 2 := by
      calc q ^ (d + 1) * (#(cosphericalPlanarSubsets d n) : ℝ)
          ≤ ((1 / 2 : ℝ) * (n : ℝ) ^ (-4 - a / L)) * (n : ℝ) ^ (6 + a / L) := by
            rw [hq_pow]; exact mul_le_mul_of_nonneg_left (hc₁_bound hn) (by positivity)
        _ = (1 / 2 : ℝ) * (n : ℝ) ^ 2 := by
            rw [mul_assoc, ← Real.rpow_add hn_pos,
              show (-4 - a / L) + (6 + a / L) = (2 : ℝ) by ring, Real.rpow_two]
    have hbad_le : q ^ (d + 2) * (#(cosphericalPlanarSubsets d n) : ℝ) ≤
        (1 / 2 : ℝ) * q * (n : ℝ) ^ 2 := by rw [pow_succ']; nlinarith
    have hhalf_le_P : (1 / 2 : ℝ) * q * (n : ℝ) ^ 2 ≤ (#P : ℝ) := by
      have hU : (#(planarSubcube d n) : ℝ) = (n : ℝ) ^ 2 := by exact_mod_cast card_planarSubcube hd
      rw [hU] at hP_card; linarith
    have htwo_pow_le : (n : ℝ) ^ (-k / L) ≤ (2 : ℝ) ^ (-k) := by
      rw [neg_div, Real.rpow_neg hn_pos.le, Real.rpow_neg zero_le_two]
      exact inv_anti₀ (Real.rpow_pos_of_pos zero_lt_two k)
        (two_rpow_le_rpow_div_logb_logb hn hk_pos.le)
    have htwo_split : (2 : ℝ) ^ (-k) = (1 / 2 : ℝ) * (2 : ℝ) ^ (-1 / ((d : ℝ) + 1)) := by
      rw [show -k = (-1 : ℝ) + (-1 / ((d : ℝ) + 1)) by dsimp only [k]; ring,
        Real.rpow_add zero_lt_two, Real.rpow_neg_one]; norm_num
    calc (n : ℝ) ^ ((2 : ℝ) - (4 : ℝ) / ((d : ℝ) + 1) - (c₂ + k) / L)
        = (n : ℝ) ^ (-k / L) * (n : ℝ) ^ ((2 : ℝ) - (4 : ℝ) / ((d : ℝ) + 1) - c₂ / L) := by
          rw [← Real.rpow_add hn_pos]; congr 1; ring
      _ ≤ (2 : ℝ) ^ (-k) * (n : ℝ) ^ ((2 : ℝ) - (4 : ℝ) / ((d : ℝ) + 1) - c₂ / L) :=
          mul_le_mul_of_nonneg_right htwo_pow_le (Real.rpow_nonneg hn_pos.le _)
      _ = ((1 / 2 : ℝ) * (2 : ℝ) ^ (-1 / ((d : ℝ) + 1))) *
          ((n : ℝ) ^ (-(4 : ℝ) / ((d : ℝ) + 1) - c₂ / L) * (n : ℝ) ^ (2 : ℝ)) := by
          rw [htwo_split, ← Real.rpow_add hn_pos]; congr 2; ring
      _ = (1 / 2 : ℝ) * q * (n : ℝ) ^ 2 := by dsimp only [q]; rw [Real.rpow_two]; ring
      _ ≤ (#P : ℝ) := hhalf_le_P
  · rw [noKOnSphere_iff]
    exact fun T hT hT_card hT_sph ↦
      hP_avoid T (mem_cosphericalPlanarSubsets.mpr ⟨hT.trans hP_sub, hT_card, hT_sph⟩) hT

/-- For every dimension $d \ge 2$, there exists a function $f(n) \to 0$ such that for every
$n \ge 1$, `planarSubcube d n` ($\subseteq [n]^d$) contains a subset of size at least
$n^{2 - 4/(d+1) - f(n)}$ with no $d + 2$ points on a sphere. -/
theorem exists_planarSubcube_noKOnSphere_sub_o_one {d : ℕ} (hd : 2 ≤ d) :
    ∃ f : ℕ → ℝ, Filter.Tendsto f Filter.atTop (nhds 0) ∧
      ∀ n : ℕ, 1 ≤ n →
        ∃ P ⊆ planarSubcube d n, P ⊆ latticeCube d n ∧
          (n : ℝ) ^ ((2 : ℝ) - (4 : ℝ) / ((d : ℝ) + 1) - f n) ≤ (#P : ℝ) ∧
          NoKOnSphere d (d + 2) P := by
  obtain ⟨c, _, hc⟩ := exists_planarSubcube_noKOnSphere_rpow_logb_bound hd
  let f : ℕ → ℝ := fun n ↦ if n ≤ 2 then 2 else c / Real.logb 2 (Real.logb 2 (n : ℝ))
  refine ⟨f, ?_, fun n hn ↦ ?_⟩
  · have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have h1 : Filter.Tendsto (fun n : ℕ ↦ Real.logb 2 (n : ℝ)) Filter.atTop Filter.atTop := by
      simpa [Real.logb] using
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const hlog2_pos
    have h2 : Filter.Tendsto (fun n : ℕ ↦ Real.logb 2 (Real.logb 2 (n : ℝ)))
        Filter.atTop Filter.atTop := by
      simpa [Real.logb] using (Real.tendsto_log_atTop.comp h1).atTop_div_const hlog2_pos
    refine ((tendsto_const_nhds (x := c)).div_atTop h2).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 3] with n hn3
    simp [f, show ¬ n ≤ 2 by omega]
  · by_cases hn2 : n ≤ 2
    · refine ⟨{intToEuclidean d (fun _ ↦ 1)},
        Finset.singleton_subset_iff.mpr (intToEuclidean_ones_mem_planarSubcube hn),
        Finset.singleton_subset_iff.mpr (intToEuclidean_ones_mem hn), ?_,
        noKOnSphere_of_card_lt (by rw [Finset.card_singleton]; omega)⟩
      rw [Finset.card_singleton, Nat.cast_one, show f n = 2 by simp [f, hn2]]
      have h4pos : (0 : ℝ) ≤ (4 : ℝ) / ((d : ℝ) + 1) := by positivity
      exact (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn)
        (by linarith)).trans_eq (Real.rpow_zero _)
    · rw [show f n = c / Real.logb 2 (Real.logb 2 (n : ℝ)) by simp [f, hn2]]
      exact hc n (by omega)

end Papers.arxiv_2412_02866
