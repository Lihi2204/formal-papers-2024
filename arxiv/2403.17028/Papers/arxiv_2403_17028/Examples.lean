module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Matczak, A. Mućka, A. B. Romanowska,
   "Finitely generated dyadic convex sets", arXiv:2403.17028, https://arxiv.org/abs/2403.17028v1,
   DOI: https://doi.org/10.1142/S0218196723500273. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_17028.MainResult
public import Papers.arxiv_2403_17028.Triangles

import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Analysis.Convex.Exposed
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Wall Classification, Recursive Generation, and Quasipolytope Examples

This file formalizes the general wall and generation remarks and the triangle/quasipolytope
examples from Sections 2.3, 3, and 4 of K. Matczak, A. Mućka, and A. B. Romanowska,
*Finitely generated dyadic convex sets* (`arXiv:2403.17028v1`), under standard Lean axioms:

1. **General 1D polytope wall classification (`L:3walls`)**: every 1-dimensional dyadic polytope
   $P \subseteq \mathbb{D}^n$ is isomorphic as a `DyadicGroupoid` to $\mathbb{D}_k$ for a unique
   odd $k > 0$ and has precisely three nonempty walls (`{v₀}`, `{v₁}`, and `P`).
2. **Polytopal-hull algebraic dyadic convex sets (Section 2.3)**: shared extreme points and
   dimension, $A$-semipolytope structure in $\mathrm{aff}_{\mathbb{D}}(D)$, and characterization of
   walls of $D$ as intersections with walls of $\mathrm{conv}_{\mathbb{D}}(D)$.
3. **Recursive generation of dyadic polytopes (`R:genpol`)**: generation of an $n$-dimensional
   dyadic polytope from its facet walls and the vertices of an interior geometric simplex.
4. **Section 2.3 triangle examples**: closed dyadic triangle $T_d$ (4-generated), algebraic
   triangle $T_a \subseteq 3\mathbb{D} \times \mathbb{D}$ (non-geometric), open dyadic triangle,
   and half-closed dyadic triangle with $[A, C]$.
5. **Real semipolytopes and dyadic quasipolytopes (Section 4)**: real semipolytopes coincide with
   real polytopes, dyadic semipolytopes are quasipolytopes, and the open standard dyadic simplex is
   a quasipolytope that is not a dyadic semipolytope.

## Main declarations

- `dyadicPolytope_dim_one_equiv_unitInterval`, `dyadicPolytope_dim_one_walls` (`L:3walls`)
- `extremePoints_mem_of_polytopal_convHull`, `isDyadicSemipolytopeIn_of_polytopal_convHull`,
  `exists_minimal_wall_of_polytopal_convHull`, `isDyadicWall_iff_inter_wall_of_polytopal_convHull`
- `IsDyadicPolytope.isDyadicSemipolytope`,
  `dyadicClosure_eq_polytope_of_facets_and_simplex` (`R:genpol`)
- `tri301Polytope`, `tri301Algebraic`, `tri301Open`, `tri301HalfClosed`,
  `tri301Polytope_isMinimallyGeneratedBy_four`, `tri301Open_properties`,
  `tri301HalfClosed_properties`
- `realSemipolytope_eq_polytope`, `IsDyadicSemipolytope.closure_image_eq_realConvHull`,
  `openStdDyadicSimplex`, `openStdDyadicSimplex_properties`

## Source correspondence

Formalizes Section 2.3 (`L:3walls`, lines 299–301; polytopal-hull wall & vertex discussion, lines
349–352; triangle examples, lines 354–361), Section 3 (`R:genpol`, lines 562–564), and Section 4
(quasipolytope and real semipolytope remark, lines 666–668) of `arXiv:2403.17028v1`.

## Formalization Notes

None.
-/

public section

open Finset Function Set
open scoped BigOperators Pointwise Affine

namespace Papers.arxiv_2403_17028

/-! ### Shared arithmetic, reflection, and divisibility helpers -/

@[simp]
private lemma coe_three_rat : ((3 : DyadicRat) : ℚ) = 3 := rfl

private lemma isClosed_of_isPolytope {n : ℕ} {C : Set (Fin n → ℝ)} (hC : Convex.IsPolytope C) :
    IsClosed C :=
  hC.isCompact.isClosed

private lemma add_eq_two_mul_of_dyadicMid_eq {a b c : DyadicRat} (h : dyadicMid a b = c) :
    a + b = 2 * c := by
  have h2 := congrArg (2 * ·) h
  rwa [dyadicMid_def, smul_eq_mul, ← mul_assoc, two_mul_dyadicHalf, one_mul] at h2

private lemma wall_mem_of_reflection {n : ℕ} {G : DyadicGroupoid (Fin n → DyadicRat)}
    {W : Set (Fin n → DyadicRat)} (hW : IsDyadicWall G W) {d x : Fin n → DyadicRat}
    (hdW : d ∈ W) (hxG : x ∈ G) {k : ℕ}
    (hyk : d + dyadicHalf ^ (k + 1) • (d - x) ∈ G) : x ∈ W := by
  let m : ℕ → Fin n → DyadicRat := fun j ↦ d + dyadicHalf ^ j • (x - d)
  have hm0 : m 0 = x := by simp [m]
  have hm_succ : ∀ j : ℕ, m (j + 1) = dyadicMid d (m j) := fun j ↦ by
    funext i; simp only [m, dyadicMid_def, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rw [pow_succ]
    calc d i + (dyadicHalf ^ j * dyadicHalf) * (x i - d i)
        = dyadicHalf * (d i + (d i + dyadicHalf ^ j * (x i - d i))) -
            (2 * dyadicHalf - 1) * d i := by ring
      _ = dyadicHalf * (d i + (d i + dyadicHalf ^ j * (x i - d i))) := by
            rw [two_mul_dyadicHalf, sub_self, zero_mul, sub_zero]
  have hm_G : ∀ j : ℕ, m j ∈ G := fun j ↦ by
    induction j with
    | zero => rw [hm0]; exact hxG
    | succ j ih => rw [hm_succ]; exact G.mid_mem (hW.subset hdW) ih
  have hmid_d : dyadicMid (m (k + 1)) (d + dyadicHalf ^ (k + 1) • (d - x)) = d := by
    funext i; simp only [m, dyadicMid_def, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    calc dyadicHalf * (d i + dyadicHalf ^ (k + 1) * (x i - d i) +
            (d i + dyadicHalf ^ (k + 1) * (d i - x i)))
        = (2 * dyadicHalf) * d i := by ring
      _ = d i := by rw [two_mul_dyadicHalf, one_mul]
  have hmk1_W : m (k + 1) ∈ W := by
    have hmem : dyadicMid (m (k + 1)) (d + dyadicHalf ^ (k + 1) • (d - x)) ∈ W := by
      rw [hmid_d]; exact hdW
    exact ((hW.mid_mem_iff (hm_G (k + 1)) hyk).mp hmem).1
  have hdesc : ∀ s : ℕ, s ≤ k + 1 → m (k + 1 - s) ∈ W := fun s hs ↦ by
    induction s with
    | zero => simpa using hmk1_W
    | succ s ih =>
      have hstep := ih (by omega)
      rw [show k + 1 - s = (k + 1 - (s + 1)) + 1 by omega, hm_succ] at hstep
      exact ((hW.mid_mem_iff (hW.subset hdW) (hm_G _)).mp hstep).2
  rw [← hm0]; simpa using hdesc (k + 1) le_rfl

private lemma exists_pow_half_mul_lt {ε N : ℝ} (hε : 0 < ε) (hN : 0 < N) :
    ∃ k : ℕ, (1 / 2 : ℝ) ^ (k + 1) * N < ε := by
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (div_pos hε hN)
  refine ⟨k, ?_⟩
  have h1 : (k : ℝ) + 1 ≤ (2 : ℝ) ^ (k + 1) := by
    exact_mod_cast (Nat.lt_two_pow_self (n := k + 1)).le
  have h2 : (1 / 2 : ℝ) ^ (k + 1) ≤ 1 / ((k : ℝ) + 1) := by
    rw [one_div, inv_pow]
    simpa only [one_div] using one_div_le_one_div_of_le (by positivity) h1
  calc (1 / 2 : ℝ) ^ (k + 1) * N
      < (ε / N) * N := mul_lt_mul_of_pos_right (lt_of_le_of_lt h2 hk) hN
    _ = ε := div_mul_cancel₀ _ hN.ne'

private lemma subset_dyadicConvHull' {n : ℕ} (S : Set (Fin n → DyadicRat)) :
    S ⊆ dyadicConvHull S := fun x hx ↦
  mem_dyadicConvHull_iff.mpr (subset_convexHull ℝ _ ⟨x, hx, rfl⟩)

private lemma coord_mul_mem_dyadicClosure (m : DyadicRat) {S : Set (Fin 2 → DyadicRat)}
    (i : Fin 2) (hS : ∀ x ∈ S, ∃ d : DyadicRat, x i = m * d) {x : Fin 2 → DyadicRat}
    (hx : x ∈ dyadicClosure S) : ∃ d : DyadicRat, x i = m * d :=
  dyadicClosure_induction (S := S) (p := fun z ↦ ∃ d : DyadicRat, z i = m * d) hS
    (fun a b ⟨d₁, hd₁⟩ ⟨d₂, hd₂⟩ ↦ ⟨dyadicHalf * (d₁ + d₂), by
      rw [dyadicMid_def, Pi.smul_apply, Pi.add_apply, smul_eq_mul, hd₁, hd₂]; ring⟩) hx

private lemma not_exists_odd_mul_eq_one {m : ℕ} (hm_odd : Odd m) (hm_gt : 1 < m) :
    ¬ ∃ d : DyadicRat, (1 : DyadicRat) = (m : DyadicRat) * d := by
  rintro ⟨d, hd⟩
  obtain ⟨z, k, hz⟩ := exists_int_div_two_pow d
  have hq : (1 : ℚ) = (m : ℚ) * ((z : ℚ) / 2 ^ k) := by
    simpa [hz] using congrArg (fun x : DyadicRat ↦ (x : ℚ)) hd
  have h2k : (2 : ℚ) ^ k ≠ 0 := by positivity
  have hmul : (2 : ℚ) ^ k = (m : ℚ) * (z : ℚ) := by field_simp [h2k] at hq; linarith
  have hint : (2 : ℤ) ^ k = (m : ℤ) * z := by exact_mod_cast hmul
  have hnat : 2 ^ k = m * z.natAbs := by
    simpa [Int.natAbs_mul, Int.natAbs_pow] using congrArg Int.natAbs hint
  have hcop : Nat.Coprime m (2 ^ k) := (Nat.odd_iff.mp hm_odd |> fun h ↦
    Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mpr (by omega)).symm.pow_right k
  have hm1 : m ≤ 1 := Nat.le_of_dvd one_pos (hcop.dvd_of_dvd_mul_left ⟨z.natAbs, by omega⟩)
  omega

private lemma ne_of_coord0_rat {u v : Fin 2 → DyadicRat} (h : (u 0 : ℚ) ≠ (v 0 : ℚ)) : u ≠ v :=
  fun heq ↦ h (by rw [heq])

private lemma ne_of_coord1_rat {u v : Fin 2 → DyadicRat} (h : (u 1 : ℚ) ≠ (v 1 : ℚ)) : u ≠ v :=
  fun heq ↦ h (by rw [heq])

/-! ### 1-dimensional dyadic polytope wall classification (`L:3walls`) -/

private lemma dyadicDim_singleton {n : ℕ} (v : Fin n → DyadicRat) :
    dyadicDim ({v} : Set (Fin n → DyadicRat)) = 0 := by
  rw [dyadicDim_def, Set.image_singleton, vectorSpan_singleton, finrank_bot]

private lemma isDyadicWall_dyadicUnitInterval_zero {k : ℕ} :
    IsDyadicWall (dyadicUnitInterval k) ({0} : Set DyadicRat) := by
  refine ⟨fun x hx ↦ Set.mem_singleton_iff.mp hx ▸ ⟨le_rfl, Nat.cast_nonneg k⟩,
    fun a ha b hb ↦ ?_⟩
  simp only [Set.mem_singleton_iff]
  refine ⟨fun hmid ↦ ?_, fun ⟨ha0, hb0⟩ ↦ by rw [ha0, hb0, dyadicMid_self]⟩
  have hsum := add_eq_two_mul_of_dyadicMid_eq hmid
  exact ⟨by linarith [ha.1, hb.1], by linarith [ha.1, hb.1]⟩

private lemma isDyadicWall_dyadicUnitInterval_end {k : ℕ} :
    IsDyadicWall (dyadicUnitInterval k) ({(k : DyadicRat)} : Set DyadicRat) := by
  refine ⟨fun x hx ↦ Set.mem_singleton_iff.mp hx ▸ ⟨Nat.cast_nonneg k, le_rfl⟩,
    fun a ha b hb ↦ ?_⟩
  simp only [Set.mem_singleton_iff]
  refine ⟨fun hmid ↦ ?_, fun ⟨hak, hbk⟩ ↦ by rw [hak, hbk, dyadicMid_self]⟩
  have hsum := add_eq_two_mul_of_dyadicMid_eq hmid
  exact ⟨by linarith [ha.2, hb.2], by linarith [ha.2, hb.2]⟩

/-- Every 1-dimensional dyadic polytope $P \subseteq \mathbb{D}^n$ is isomorphic as a
`DyadicGroupoid` to `dyadicUnitInterval k` for a unique positive odd integer $k$. -/
theorem dyadicPolytope_dim_one_equiv_unitInterval {n : ℕ} {P : Set (Fin n → DyadicRat)}
    (hP : IsDyadicPolytope P) (hdim : dyadicDim P = 1) :
    ∃! k : ℕ, Odd k ∧ 0 < k ∧
      Nonempty (DyadicGroupoidEquiv hP.toDyadicGroupoid (dyadicUnitInterval k)) := by
  obtain ⟨X, hX⟩ := hP.finite_generating
  have hgrp : dyadicClosure (X : Set (Fin n → DyadicRat)) = hP.toDyadicGroupoid :=
    SetLike.coe_injective hX
  simpa [hgrp] using finset_dyadicClosure_dim_one_equiv_unitInterval X (by rwa [hX])

/-- Every 1-dimensional dyadic polytope $P \subseteq \mathbb{D}^n$ has precisely three nonempty
walls: two distinct $0$-dimensional singleton walls $\{v_0\}, \{v_1\}$ and the improper
$1$-dimensional wall $P$. -/
theorem dyadicPolytope_dim_one_walls {n : ℕ} {P : Set (Fin n → DyadicRat)}
    (hP : IsDyadicPolytope P) (hdim : dyadicDim P = 1) :
    ∃ v₀ v₁ : Fin n → DyadicRat,
      v₀ ≠ v₁ ∧
      IsDyadicWall hP.toDyadicGroupoid {v₀} ∧
      dyadicDim ({v₀} : Set (Fin n → DyadicRat)) = 0 ∧
      IsDyadicWall hP.toDyadicGroupoid {v₁} ∧
      dyadicDim ({v₁} : Set (Fin n → DyadicRat)) = 0 ∧
      IsDyadicWall hP.toDyadicGroupoid P ∧
      ∀ W : Set (Fin n → DyadicRat),
        IsDyadicWall hP.toDyadicGroupoid W ∧ W.Nonempty ↔
          W = {v₀} ∨ W = {v₁} ∨ W = P := by
  obtain ⟨k, ⟨_, hk_pos, ⟨φ⟩⟩, _⟩ := dyadicPolytope_dim_one_equiv_unitInterval hP hdim
  let ψ := φ.symm
  let z₀ : dyadicUnitInterval k := ⟨0, le_rfl, Nat.cast_nonneg k⟩
  let z₁ : dyadicUnitInterval k := ⟨(k : DyadicRat), Nat.cast_nonneg k, le_rfl⟩
  have hz_ne : z₀ ≠ z₁ := fun h ↦ by
    have hk0 : (0 : DyadicRat) = (k : DyadicRat) := congrArg Subtype.val h
    have : 0 = k := by exact_mod_cast congrArg (fun d : DyadicRat ↦ (d : ℚ)) hk0
    omega
  have hWallP : IsDyadicWall hP.toDyadicGroupoid P :=
    ⟨Set.Subset.rfl, fun a ha b hb ↦ ⟨fun _ ↦ ⟨ha, hb⟩, fun _ ↦ hP.toDyadicGroupoid.mid_mem ha hb⟩⟩
  have hWall0 : IsDyadicWall hP.toDyadicGroupoid {(ψ z₀).1} := by
    have himg : (fun x : dyadicUnitInterval k ↦ (ψ x).1) '' ({z₀} : Set _) = {(ψ z₀).1} :=
      Set.image_singleton
    rw [← himg, ψ.isDyadicWall_image_iff]
    simpa using isDyadicWall_dyadicUnitInterval_zero (k := k)
  have hWall1 : IsDyadicWall hP.toDyadicGroupoid {(ψ z₁).1} := by
    have himg : (fun x : dyadicUnitInterval k ↦ (ψ x).1) '' ({z₁} : Set _) = {(ψ z₁).1} :=
      Set.image_singleton
    rw [← himg, ψ.isDyadicWall_image_iff]
    simpa using isDyadicWall_dyadicUnitInterval_end (k := k)
  refine ⟨(ψ z₀).1, (ψ z₁).1, fun h ↦ hz_ne (ψ.injective (Subtype.ext h)),
    hWall0, dyadicDim_singleton _, hWall1, dyadicDim_singleton _, hWallP, fun W ↦ ?_⟩
  constructor
  · rintro ⟨hW, hWne⟩
    let W_sub : Set hP.toDyadicGroupoid := {x | x.1 ∈ W}
    have hval : Subtype.val '' W_sub = W := by
      ext x; exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ hy, fun hx ↦ ⟨⟨x, hW.subset hx⟩, hx, rfl⟩⟩
    let U : Set DyadicRat := (fun x : hP.toDyadicGroupoid ↦ (φ x).1) '' W_sub
    have hU_wall : IsDyadicWall (dyadicUnitInterval k) U :=
      (φ.isDyadicWall_image_iff (W := W_sub)).mpr (hval.symm ▸ hW)
    obtain ⟨w₀, hw₀⟩ := hWne
    have hUne : U.Nonempty := ⟨(φ ⟨w₀, hW.subset hw₀⟩).1, ⟨w₀, hW.subset hw₀⟩, hw₀, rfl⟩
    have hW_iff : ∀ x : Fin n → DyadicRat,
        x ∈ W ↔ ∃ hx : x ∈ hP.toDyadicGroupoid, (φ ⟨x, hx⟩).1 ∈ U := fun x ↦ by
      constructor
      · intro hxW; exact ⟨hW.subset hxW, ⟨x, hW.subset hxW⟩, hxW, rfl⟩
      · rintro ⟨hxG, y, hyW, hyφ⟩
        have hyx : y = ⟨x, hxG⟩ := φ.injective (Subtype.ext hyφ)
        subst hyx; exact hyW
    rcases dyadicUnitInterval_walls hk_pos hU_wall hUne with hU0 | hUk | hUall
    · left; ext x; rw [hW_iff, hU0]; constructor
      · rintro ⟨hxG, hx0⟩
        have h1 : ψ (φ ⟨x, hxG⟩) = ψ z₀ := congrArg ψ (Subtype.ext hx0)
        have hleft : ψ (φ ⟨x, hxG⟩) = ⟨x, hxG⟩ := φ.left_inv ⟨x, hxG⟩
        exact Set.mem_singleton_iff.mpr (congrArg Subtype.val (hleft.symm.trans h1))
      · intro hx; rw [Set.mem_singleton_iff.mp hx]
        exact ⟨(ψ z₀).2, Set.mem_singleton_iff.mpr (congrArg Subtype.val (φ.right_inv z₀))⟩
    · right; left; ext x; rw [hW_iff, hUk]; constructor
      · rintro ⟨hxG, hxk⟩
        have h1 : ψ (φ ⟨x, hxG⟩) = ψ z₁ := congrArg ψ (Subtype.ext hxk)
        have hleft : ψ (φ ⟨x, hxG⟩) = ⟨x, hxG⟩ := φ.left_inv ⟨x, hxG⟩
        exact Set.mem_singleton_iff.mpr (congrArg Subtype.val (hleft.symm.trans h1))
      · intro hx; rw [Set.mem_singleton_iff.mp hx]
        exact ⟨(ψ z₁).2, Set.mem_singleton_iff.mpr (congrArg Subtype.val (φ.right_inv z₁))⟩
    · right; right; ext x; rw [hW_iff, hUall]
      exact ⟨fun ⟨hxG, _⟩ ↦ hxG, fun hxP ↦ ⟨hxP, (φ ⟨x, hxP⟩).2⟩⟩
  · rintro (rfl | rfl | rfl)
    · exact ⟨hWall0, Set.singleton_nonempty _⟩
    · exact ⟨hWall1, Set.singleton_nonempty _⟩
    · exact ⟨hWallP, hP.1⟩

/-! ### Algebraic dyadic convex sets with polytopal convex hull (Section 2.3) -/

/-- If $D \le \mathbb{D}^n$ is an algebraic dyadic convex set whose convex $\mathbb{D}$-hull
$E = \mathrm{conv}_{\mathbb{D}}(D)$ is a dyadic polytope, then $D$, $E$, and
$\mathrm{conv}_{\mathbb{R}}(D)$ share the same extreme points and the same dimension, all extreme
points belong to the image of $D$, and every dyadic vertex belongs to every generating set of $D$.
-/
theorem extremePoints_mem_of_polytopal_convHull {n : ℕ}
    (D : DyadicGroupoid (Fin n → DyadicRat))
    (_hE : IsDyadicPolytope (dyadicConvHull (D : Set (Fin n → DyadicRat)))) :
    let D_set : Set (Fin n → DyadicRat) := D
    let E : Set (Fin n → DyadicRat) := dyadicConvHull D_set
    (realConvHull E).extremePoints ℝ = (realConvHull D_set).extremePoints ℝ ∧
    (realConvHull D_set).extremePoints ℝ ⊆ dyadicToRealVec n '' D_set ∧
    (∀ {G : Set (Fin n → DyadicRat)},
      (dyadicClosure G : Set (Fin n → DyadicRat)) = D_set →
      ∀ {v : Fin n → DyadicRat},
        dyadicToRealVec n v ∈ (realConvHull D_set).extremePoints ℝ → v ∈ G) ∧
    dyadicDim D_set = dyadicDim E ∧
    Convex.affineDim (realConvHull D_set) = dyadicDim D_set := by
  intro D_set E
  refine ⟨by rw [realConvHull_dyadicConvHull], ?_, ?_, ?_, ?_⟩
  · rw [realConvHull_def]; exact extremePoints_convexHull_subset
  · intro G hG v hv
    have hrc : realConvHull D_set = convexHull ℝ (dyadicToRealVec n '' G) := by
      rw [← hG, realConvHull_dyadicClosure, realConvHull_def]
    obtain ⟨w, hwG, hwv⟩ := extremePoints_convexHull_subset (hrc ▸ hv)
    rwa [dyadicToRealVec_injective n hwv] at hwG
  · rw [dyadicDim_def, ← direction_affineSpan, ← affineSpan_convexHull, ← realConvHull_def,
      ← realConvHull_dyadicConvHull, realConvHull_def, affineSpan_convexHull,
      direction_affineSpan, ← dyadicDim_def]
  · change Module.finrank ℝ (vectorSpan ℝ (realConvHull D_set)) = dyadicDim D_set
    rw [← direction_affineSpan, realConvHull_def, affineSpan_convexHull, direction_affineSpan,
      dyadicDim_def]

/-- If $D \le \mathbb{D}^n$ has polytopal convex $\mathbb{D}$-hull
$E = \mathrm{conv}_{\mathbb{D}}(D)$, then $D$ is an $A$-semipolytope in its affine
$\mathbb{D}$-hull $A = \mathrm{aff}_{\mathbb{D}}(D)$ (and is a semipolytope whenever
$\mathrm{aff}_{\mathbb{D}}(D) = \top$). -/
theorem isDyadicSemipolytopeIn_of_polytopal_convHull {n : ℕ}
    (D : DyadicGroupoid (Fin n → DyadicRat))
    (hE : IsDyadicPolytope (dyadicConvHull (D : Set (Fin n → DyadicRat)))) :
    IsDyadicSemipolytopeIn (dyadicAffineHull (D : Set (Fin n → DyadicRat)))
      (D : Set (Fin n → DyadicRat)) ∧
    (dyadicAffineHull (D : Set (Fin n → DyadicRat)) = ⊤ →
      IsDyadicSemipolytope (D : Set (Fin n → DyadicRat))) := by
  classical
  let A : AffineSubspace DyadicRat (Fin n → DyadicRat) :=
    dyadicAffineHull (D : Set (Fin n → DyadicRat))
  let C : Set (Fin n → DyadicRat) := subspaceConvHull A (D : Set (Fin n → DyadicRat))
  have hDne : (D : Set (Fin n → DyadicRat)).Nonempty := by
    by_contra hem; rw [Set.not_nonempty_iff_eq_empty] at hem
    obtain ⟨e, he⟩ := hE.1
    rw [mem_dyadicConvHull_iff, realConvHull_def, hem, Set.image_empty, convexHull_empty] at he
    exact he
  have hDC : (D : Set (Fin n → DyadicRat)) ⊆ C := fun x hx ↦ mem_subspaceConvHull_iff.mpr
    ⟨subset_convexHull ℝ _ ⟨x, hx, rfl⟩, subset_affineSpan DyadicRat _ hx⟩
  have hrcC : realConvHull C = realConvHull (D : Set (Fin n → DyadicRat)) := Set.Subset.antisymm
    (convexHull_min (fun _ ⟨x, hx, h⟩ ↦ h ▸ (mem_subspaceConvHull_iff.mp hx).1)
      (convex_convexHull ℝ _))
    (convexHull_mono (Set.image_mono hDC))
  have hPolyD : Convex.IsPolytope (realConvHull (D : Set (Fin n → DyadicRat))) :=
    (realConvHull_dyadicConvHull (D : Set (Fin n → DyadicRat))) ▸ hE.isPolytope_realConvHull
  have hExtSub : (realConvHull (D : Set (Fin n → DyadicRat))).extremePoints ℝ ⊆
      dyadicToRealVec n '' (D : Set (Fin n → DyadicRat)) := by
    rw [realConvHull_def]; exact extremePoints_convexHull_subset
  have hSv : ∃ S_v : Finset (Fin n → DyadicRat),
      (S_v : Set (Fin n → DyadicRat)) ⊆ C ∧
      realConvHull C = convexHull ℝ (dyadicToRealVec n '' (S_v : Set (Fin n → DyadicRat))) := by
    choose v hv_mem hv_eq using fun y : (realConvHull (D : Set (Fin n → DyadicRat))).extremePoints ℝ
      ↦ hExtSub y.2
    let _ : Fintype ((realConvHull (D : Set (Fin n → DyadicRat))).extremePoints ℝ) :=
      hPolyD.extremePoints_finite.fintype
    refine ⟨Finset.univ.image v, fun z hz ↦ ?_, ?_⟩
    · rw [Finset.mem_coe, Finset.mem_image] at hz; obtain ⟨y, _, rfl⟩ := hz; exact hDC (hv_mem y)
    · rw [hrcC]; apply Set.Subset.antisymm
      · conv_lhs => rw [hPolyD.convexHull_extremePoints]
        exact convexHull_mono fun y hy ↦
          ⟨v ⟨y, hy⟩, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
            hv_eq ⟨y, hy⟩⟩
      · refine convexHull_min ?_ (convex_convexHull ℝ _)
        rintro _ ⟨z, hz, rfl⟩
        rw [Finset.mem_coe, Finset.mem_image] at hz; obtain ⟨y, _, rfl⟩ := hz
        exact subset_convexHull ℝ _ ⟨v y, hv_mem y, rfl⟩
  have hC_polyIn : IsDyadicPolytopeIn A C := ⟨hDne.mono hDC,
    by ext x; simp only [C, mem_subspaceConvHull_iff, mem_dyadicConvHull_iff, hrcC], hSv⟩
  have haffC : dyadicAffineHull C = A := le_antisymm
    (by change affineSpan DyadicRat C ≤ A; rw [affineSpan_le]
        exact fun x hx ↦ (mem_subspaceConvHull_iff.mp hx).2)
    (affineSpan_mono DyadicRat hDC)
  have hsemiIn : IsDyadicSemipolytopeIn A (D : Set (Fin n → DyadicRat)) :=
    ⟨fun a b ha hb ↦ D.mid_mem ha hb, C, hC_polyIn, hDC, hrcC ▸ hExtSub,
      by ext x; dsimp only [A] at haffC ⊢; simp only [mem_dyadicInterior_iff, haffC, hrcC]⟩
  exact ⟨hsemiIn, fun htop ↦ isDyadicSemipolytope_iff_top.mpr (htop ▸ hsemiIn)⟩

/-- If $D \le \mathbb{D}^n$ has polytopal convex $\mathbb{D}$-hull
$E = \mathrm{conv}_{\mathbb{D}}(D)$, then for every wall $W$ of $D$ there exists a smallest wall
$W_E$ of $E$ containing $W$, and $W = D \cap W_E$. -/
theorem exists_minimal_wall_of_polytopal_convHull {n : ℕ}
    (D : DyadicGroupoid (Fin n → DyadicRat))
    (hE : IsDyadicPolytope (dyadicConvHull (D : Set (Fin n → DyadicRat))))
    {W : Set (Fin n → DyadicRat)} (hW : IsDyadicWall D W) :
    ∃ W_E : Set (Fin n → DyadicRat),
      IsDyadicWall hE.toDyadicGroupoid W_E ∧
      W = (D : Set (Fin n → DyadicRat)) ∩ W_E ∧
      ∀ U : Set (Fin n → DyadicRat), IsDyadicWall hE.toDyadicGroupoid U → W ⊆ U → W_E ⊆ U := by
  classical
  rcases W.eq_empty_or_nonempty with rfl | hWne
  · refine ⟨∅, ⟨Set.empty_subset _, fun _ _ _ _ ↦ by simp⟩, by simp,
      fun _ _ _ ↦ Set.empty_subset _⟩
  let E : Set (Fin n → DyadicRat) := dyadicConvHull (D : Set (Fin n → DyadicRat))
  have hPoly : Convex.IsPolytope (realConvHull E) := hE.isPolytope_realConvHull
  have hrcD : realConvHull E = realConvHull (D : Set (Fin n → DyadicRat)) :=
    realConvHull_dyadicConvHull _
  have hExtD : (realConvHull E).extremePoints ℝ ⊆
      dyadicToRealVec n '' (D : Set (Fin n → DyadicRat)) := by
    rw [hrcD, realConvHull_def]; exact extremePoints_convexHull_subset
  let S_faces : Set (Set (Fin n → ℝ)) :=
    {G : Set (Fin n → ℝ) | Convex.IsFace (realConvHull E) G ∧ realConvHull W ⊆ G}
  have hS_fin : S_faces.Finite := hPoly.finite_faces.subset fun _ h ↦ h.1
  let F : Set (Fin n → ℝ) := ⋂₀ S_faces
  have hF_face : Convex.IsFace (realConvHull E) F := by
    change IsExposed ℝ (realConvHull E) (⋂₀ S_faces)
    rw [← hS_fin.coe_toFinset]
    exact IsExposed.sInter ⟨realConvHull E, hS_fin.mem_toFinset.mpr
      ⟨Convex.isFace_self _, hrcD ▸ convexHull_mono (Set.image_mono hW.subset)⟩⟩
      fun _ hG ↦ (hS_fin.mem_toFinset.mp hG).1
  have hW_sub_F : realConvHull W ⊆ F := fun _ hx _ hG ↦ hG.2 hx
  have hF_poly : Convex.IsPolytope F := hPoly.of_isFace hF_face
  obtain ⟨w₀, hw₀⟩ := hWne
  have hrcW_ne : (realConvHull W).Nonempty :=
    ⟨dyadicToRealVec n w₀, subset_convexHull ℝ _ ⟨w₀, hw₀, rfl⟩⟩
  obtain ⟨p₀, hp₀int⟩ := hrcW_ne.intrinsicInterior (convex_convexHull ℝ _)
  have hp₀F : p₀ ∈ F := hW_sub_F (intrinsicInterior_subset hp₀int)
  let G : Set (Fin n → ℝ) := Convex.minimalFace F p₀
  have hG_faceF : Convex.IsFace F G := Convex.isFace_minimalFace hF_poly hp₀F
  have hG_faceE : Convex.IsFace (realConvHull E) G := hF_face.trans hPoly hG_faceF
  have hW_sub_G : realConvHull W ⊆ G := by
    intro y hyW
    by_cases hyp : y = p₀
    · rw [hyp]; exact Convex.mem_minimalFace F p₀
    · have hp₀_mem : p₀ ∈ realConvHull W := intrinsicInterior_subset hp₀int
      rw [TauCeti.mem_intrinsicInterior_iff_eventually] at hp₀int
      have hdir : ContinuousAt (fun t : ℝ ↦ p₀ + t • (p₀ - y)) 0 :=
        (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
      have hnhds : ∀ᶠ t : ℝ in nhds (0 : ℝ), p₀ + t • (p₀ - y) ∈ realConvHull W := by
        have hpre : ∀ᶠ t : ℝ in nhds (0 : ℝ),
            p₀ + t • (p₀ - y) ∈ affineSpan ℝ (realConvHull W) →
            p₀ + t • (p₀ - y) ∈ realConvHull W := by
          have h0 : p₀ + (0 : ℝ) • (p₀ - y) = p₀ := by simp
          exact hdir.tendsto.eventually (by rw [h0]; exact hp₀int.2)
        filter_upwards [hpre] with t ht
        refine ht ?_
        have hsub : p₀ - y ∈ (affineSpan ℝ (realConvHull W)).direction := by
          rw [direction_affineSpan]; exact vsub_mem_vectorSpan ℝ hp₀_mem hyW
        have hadd := AffineSubspace.vadd_mem_of_mem_direction (Submodule.smul_mem _ t hsub)
          (by simpa [realConvHull_def] using hp₀int.1)
        simpa [realConvHull_def, vadd_eq_add, add_comm] using hadd
      obtain ⟨ε, hεpos, hεsub⟩ := Metric.mem_nhds_iff.mp hnhds
      let t0 : ℝ := ε / 2; have ht0_pos : 0 < t0 := by positivity
      let z : Fin n → ℝ := p₀ + t0 • (p₀ - y)
      have hzF : z ∈ F := hW_sub_F (hεsub (by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht0_pos]; dsimp [t0]; linarith))
      have hcombo : (1 - (1 / (1 + t0))) • y + (1 / (1 + t0)) • z = p₀ := by
        simp only [z]; ext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        field_simp; ring
      have hp₀G : (1 - (1 / (1 + t0))) • y + (1 / (1 + t0)) • z ∈ G := by
        rw [hcombo]; exact Convex.mem_minimalFace F p₀
      have hden_pos : 0 < 1 + t0 := by linarith
      exact hG_faceF.mem_left_of_open_combo (hW_sub_F hyW) hzF
        ⟨by positivity, (div_lt_one hden_pos).mpr (by linarith)⟩ hp₀G
  have hGF : G = F := Set.Subset.antisymm hG_faceF.subset
    (Set.sInter_subset_of_mem ⟨hG_faceE, hW_sub_G⟩)
  have hp₀intF : p₀ ∈ intrinsicInterior ℝ F :=
    hGF ▸ Convex.mem_intrinsicInterior_minimalFace hF_poly hp₀F
  rw [TauCeti.mem_intrinsicInterior_iff_eventually] at hp₀intF
  obtain ⟨δ, hδpos, hball⟩ := Metric.mem_nhds_iff.mp hp₀intF.2
  obtain ⟨d, hdW, hdist⟩ := exists_mem_dyadicGroupoid_near_convexHull
    (W := hW.toDyadicGroupoid) (intrinsicInterior_subset hp₀int) hδpos
  have hd_intF : dyadicToRealVec n d ∈ intrinsicInterior ℝ F := by
    rw [TauCeti.mem_intrinsicInterior_iff_eventually]
    refine ⟨subset_affineSpan ℝ _ (hW_sub_F (subset_convexHull ℝ _ ⟨d, hdW, rfl⟩)), ?_⟩
    filter_upwards [Metric.isOpen_ball.mem_nhds hdist] with y hy
    exact hball hy
  let W_E : Set (Fin n → DyadicRat) := (dyadicToRealVec n) ⁻¹' F
  have hWE_wall : IsDyadicWall hE.toDyadicGroupoid W_E := isDyadicWall_inter_face hE hF_face
  refine ⟨W_E, hWE_wall, Set.Subset.antisymm ?_ ?_, ?_⟩
  · exact fun x hxW ↦ ⟨hW.subset hxW, hW_sub_F (subset_convexHull ℝ _ ⟨x, hxW, rfl⟩)⟩
  · rintro x ⟨hxD, hxWE⟩
    let G_grp : DyadicGroupoid (Fin n → DyadicRat) :=
      { carrier := (D : Set (Fin n → DyadicRat)) ∩ W_E
        mid_mem' := fun {a b} ⟨haD, haW⟩ ⟨hbD, hbW⟩ ↦
          ⟨D.mid_mem haD hbD, hWE_wall.toDyadicGroupoid.mid_mem haW hbW⟩ }
    have hrcG : realConvHull (G_grp : Set (Fin n → DyadicRat)) = F := Set.Subset.antisymm
      (convexHull_min (fun _ ⟨_, ⟨_, hxW⟩, h⟩ ↦ h ▸ hxW) hF_poly.convex)
      (by conv_lhs => rw [hF_poly.convexHull_extremePoints]
          refine convexHull_mono fun y hyF ↦ ?_
          rw [hF_face.extremePoints_eq] at hyF
          obtain ⟨z, hzD, rfl⟩ := hExtD hyF.1
          exact ⟨z, ⟨hzD, hyF.2⟩, rfl⟩)
    have hdG : d ∈ G_grp := ⟨hW.subset hdW, hW_sub_F (subset_convexHull ℝ _ ⟨d, hdW, rfl⟩)⟩
    have hxG : x ∈ G_grp := ⟨hxD, hxWE⟩
    rw [TauCeti.mem_intrinsicInterior_iff_eventually] at hd_intF
    obtain ⟨ε, hεpos, hεball⟩ := Metric.mem_nhds_iff.mp hd_intF.2
    let N_dx : ℝ := 1 + ‖dyadicToRealVec n (d - x)‖
    obtain ⟨k, hk_lt⟩ := exists_pow_half_mul_lt (half_pos hεpos) (by positivity : 0 < N_dx)
    let y_k : Fin n → DyadicRat := d + dyadicHalf ^ (k + 1) • (d - x)
    have hyk_aff : y_k ∈ dyadicAffineHull (G_grp : Set (Fin n → DyadicRat)) := by
      have hsub := AffineSubspace.vsub_mem_direction (subset_affineSpan DyadicRat _ hdG)
        (subset_affineSpan DyadicRat _ hxG)
      simpa [y_k, vadd_eq_add, vsub_eq_sub, add_comm] using
        AffineSubspace.vadd_mem_of_mem_direction
          (Submodule.smul_mem _ (dyadicHalf ^ (k + 1)) hsub) (subset_affineSpan DyadicRat _ hdG)
    have hyk_intF : dyadicToRealVec n y_k ∈ intrinsicInterior ℝ F := by
      have hdist_yk : dist (dyadicToRealVec n y_k) (dyadicToRealVec n d) < ε / 2 := by
        rw [dist_eq_norm]
        have hdiff : dyadicToRealVec n y_k - dyadicToRealVec n d =
            ((1 / 2 : ℝ) ^ (k + 1)) • dyadicToRealVec n (d - x) := by
          ext i; simp only [y_k, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            dyadicToRealVec_apply, map_add, map_sub, map_mul, map_pow, dyadicToReal_dyadicHalf]
          ring
        rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
        have hle : ‖dyadicToRealVec n (d - x)‖ ≤ N_dx := by simp [N_dx]
        calc (1 / 2 : ℝ) ^ (k + 1) * ‖dyadicToRealVec n (d - x)‖
            ≤ (1 / 2 : ℝ) ^ (k + 1) * N_dx := by gcongr
          _ < ε / 2 := hk_lt
      have hyk_span : dyadicToRealVec n y_k ∈ affineSpan ℝ F := by
        have hsub : dyadicToRealVec n d -ᵥ dyadicToRealVec n x ∈ (affineSpan ℝ F).direction := by
          rw [direction_affineSpan]; exact vsub_mem_vectorSpan ℝ hdG.2 hxWE
        have hv := AffineSubspace.vadd_mem_of_mem_direction
          (Submodule.smul_mem _ ((1 / 2 : ℝ) ^ (k + 1)) hsub) (subset_affineSpan ℝ _ hdG.2)
        have heq : ((1 / 2 : ℝ) ^ (k + 1)) • (dyadicToRealVec n d -ᵥ dyadicToRealVec n x) +ᵥ
            dyadicToRealVec n d = dyadicToRealVec n y_k := by
          ext i; simp only [y_k, vadd_eq_add, vsub_eq_sub, Pi.add_apply, Pi.smul_apply,
            Pi.sub_apply, smul_eq_mul, dyadicToRealVec_apply, map_add, map_sub, map_mul, map_pow,
            dyadicToReal_dyadicHalf]; ring
        rwa [← heq]
      rw [TauCeti.mem_intrinsicInterior_iff_eventually]
      refine ⟨hyk_span, Metric.mem_nhds_iff.mpr ⟨ε / 2, by positivity, fun z hz ↦ ?_⟩⟩
      exact hεball (Metric.mem_ball.mpr ((dist_triangle z (dyadicToRealVec n y_k)
        (dyadicToRealVec n d)).trans_lt (by linarith [Metric.mem_ball.mp hz])))
    have hyk_G : y_k ∈ G_grp := dyadicInterior_subset_of_dyadicGroupoid G_grp
      (by rw [mem_dyadicInterior_iff, hrcG]; exact ⟨hyk_aff, hyk_intF⟩)
    exact wall_mem_of_reflection hW hdW hxD hyk_G.1
  · intro U hU hWU
    obtain ⟨hU_face, hU_eq⟩ := isDyadicWall_realConvHull_isFace hE hU
    have hF_sub_U : F ⊆ realConvHull U := Set.sInter_subset_of_mem
      ⟨hU_face, convexHull_mono (Set.image_mono hWU)⟩
    rw [hU_eq]; exact fun x hx ↦ hF_sub_U hx

/-- Characterization of walls of an algebraic dyadic convex set $D \le \mathbb{D}^n$ whose convex
$\mathbb{D}$-hull $E = \mathrm{conv}_{\mathbb{D}}(D)$ is a dyadic polytope: $W$ is a wall of $D$
if and only if $W = D \cap W_E$ for some wall $W_E$ of $E$. -/
theorem isDyadicWall_iff_inter_wall_of_polytopal_convHull {n : ℕ}
    (D : DyadicGroupoid (Fin n → DyadicRat))
    (hE : IsDyadicPolytope (dyadicConvHull (D : Set (Fin n → DyadicRat))))
    (W : Set (Fin n → DyadicRat)) :
    IsDyadicWall D W ↔
      ∃ W_E : Set (Fin n → DyadicRat),
        IsDyadicWall hE.toDyadicGroupoid W_E ∧
        W = (D : Set (Fin n → DyadicRat)) ∩ W_E := by
  constructor
  · intro hW
    obtain ⟨W_E, hWE, hEq, _⟩ := exists_minimal_wall_of_polytopal_convHull D hE hW
    exact ⟨W_E, hWE, hEq⟩
  · rintro ⟨W_E, hWE, rfl⟩
    refine ⟨Set.inter_subset_left, fun a haD b hbD ↦ ?_⟩
    have haE : a ∈ dyadicConvHull (D : Set _) := subset_dyadicConvHull' _ haD
    have hbE : b ∈ dyadicConvHull (D : Set _) := subset_dyadicConvHull' _ hbD
    exact ⟨fun ⟨_, hmid⟩ ↦ ⟨⟨haD, ((hWE.mid_mem_iff haE hbE).mp hmid).1⟩,
        ⟨hbD, ((hWE.mid_mem_iff haE hbE).mp hmid).2⟩⟩,
      fun ⟨⟨_, haW⟩, ⟨_, hbW⟩⟩ ↦ ⟨D.mid_mem haD hbD,
        (hWE.mid_mem_iff haE hbE).mpr ⟨haW, hbW⟩⟩⟩

/-! ### Recursive generation of dyadic polytopes (`R:genpol`) -/

/-- Every dyadic polytope $P \subseteq \mathbb{D}^n$ is a dyadic semipolytope. -/
theorem IsDyadicPolytope.isDyadicSemipolytope {n : ℕ} {P : Set (Fin n → DyadicRat)}
    (hP : IsDyadicPolytope P) : IsDyadicSemipolytope P :=
  ⟨fun _ _ ha hb ↦ hP.2.1.mid_mem ha hb, P, hP, Set.Subset.rfl,
    by rw [realConvHull_def]; exact extremePoints_convexHull_subset, rfl⟩

/-- Recursive generation of an $n$-dimensional dyadic polytope $P \subseteq \mathbb{D}^n$ ($n > 0$):
if $G \subseteq P$ contains the $n + 1$ vertices of an $n$-dimensional geometric simplex inside $P$
and generates every maximal proper wall $P \cap (\mathrm{dyadicToRealVec}\ n)^{-1}(F)$ induced by a
facet $F$ of $\mathrm{conv}_{\mathbb{R}}(P)$, then $G$ generates $P$. -/
theorem dyadicClosure_eq_polytope_of_facets_and_simplex {n : ℕ} (hn : 0 < n)
    {P G : Set (Fin n → DyadicRat)} (hP : IsDyadicPolytope P) (hPdim : dyadicDim P = n)
    (verts : Fin (n + 1) → Fin n → DyadicRat) (hind : AffineIndependent DyadicRat verts)
    (hKgeom : IsGeometricDyadic (dyadicClosure (Set.range verts) : Set (Fin n → DyadicRat)))
    (hKP : (dyadicClosure (Set.range verts) : Set (Fin n → DyadicRat)) ⊆ P)
    (hGP : G ⊆ P) (hvG : Set.range verts ⊆ G)
    (hFacets : ∀ F : Set (Fin n → ℝ), Convex.IsFacet (realConvHull P) F →
      (dyadicToRealVec n) ⁻¹' F ⊆ (dyadicClosure G : Set (Fin n → DyadicRat))) :
    (dyadicClosure G : Set (Fin n → DyadicRat)) = P := by
  classical
  have hKne : (dyadicClosure (Set.range verts) : Set (Fin n → DyadicRat)).Nonempty :=
    ⟨verts 0, subset_dyadicClosure _ ⟨0, rfl⟩⟩
  have hK : IsDyadicPolytope (dyadicClosure (Set.range verts) : Set (Fin n → DyadicRat)) := by
    refine ⟨hKne, hKgeom, ⟨Finset.univ.image verts, ?_, ?_⟩⟩
    · intro x hx; rw [Finset.mem_coe, Finset.mem_image] at hx
      obtain ⟨j, _, rfl⟩ := hx; exact subset_dyadicClosure _ ⟨j, rfl⟩
    · have hcoe : (Finset.univ.image verts : Set (Fin n → DyadicRat)) = Set.range verts := by
        ext x; simp
      rw [hcoe, ← realConvHull_def]; exact realConvHull_dyadicClosure (Set.range verts)
  have hKdim : dyadicDim (dyadicClosure (Set.range verts) : Set (Fin n → DyadicRat)) = n := by
    have hindR : AffineIndependent ℝ (fun j : Fin (n + 1) ↦ dyadicToRealVec n (verts j)) :=
      (affineIndependent_dyadicToRealVec_iff verts).mpr hind
    have hfin := (affineIndependent_iff_finrank_vectorSpan_eq ℝ
      (fun j : Fin (n + 1) ↦ dyadicToRealVec n (verts j)) (Fintype.card_fin (n + 1))).mp hindR
    rw [dyadicDim_dyadicClosure, dyadicDim_def]
    have himg : dyadicToRealVec n '' Set.range verts =
        Set.range (fun j ↦ dyadicToRealVec n (verts j)) := by ext y; simp
    rwa [himg]
  exact dyadicClosure_eq_semipolytope_of_walls_and_subpolytope hn hP.isDyadicSemipolytope hPdim
    hK hKdim hKP hGP (dyadicClosure_mono hvG)
    fun F hF ↦ Set.inter_subset_right.trans (hFacets F hF)

/-! ### Section 2.3 triangle examples -/

/-- Vertex $A = (0, 0)$ of the right dyadic triangle with legs $3$ and $1$. -/
def tri301VertA : Fin 2 → DyadicRat := ![0, 0]

/-- Unfolding lemma for `tri301VertA`. -/
theorem tri301VertA_def : tri301VertA = ![0, 0] := by rfl

/-- Vertex $B = (3, 0)$ of the right dyadic triangle with legs $3$ and $1$. -/
def tri301VertB : Fin 2 → DyadicRat := ![3, 0]

/-- Unfolding lemma for `tri301VertB`. -/
theorem tri301VertB_def : tri301VertB = ![3, 0] := by rfl

/-- Vertex $C = (0, 1)$ of the right dyadic triangle with legs $3$ and $1$. -/
def tri301VertC : Fin 2 → DyadicRat := ![0, 1]

/-- Unfolding lemma for `tri301VertC`. -/
theorem tri301VertC_def : tri301VertC = ![0, 1] := by rfl

/-- Closed dyadic triangle $T_d = \mathrm{conv}_{\mathbb{D}}\{(0, 0), (3, 0), (0, 1)\}$. -/
noncomputable def tri301Polytope : Set (Fin 2 → DyadicRat) :=
  dyadicConvHull {tri301VertA, tri301VertB, tri301VertC}

/-- Unfolding lemma for `tri301Polytope`. -/
theorem tri301Polytope_def :
    tri301Polytope = dyadicConvHull {tri301VertA, tri301VertB, tri301VertC} := by rfl

/-- Algebraic dyadic triangle $T_a$ generated by $(0, 0), (3, 0), (0, 1)$. -/
def tri301Algebraic : DyadicGroupoid (Fin 2 → DyadicRat) :=
  dyadicClosure {tri301VertA, tri301VertB, tri301VertC}

/-- Unfolding lemma for `tri301Algebraic`. -/
theorem tri301Algebraic_def :
    tri301Algebraic = dyadicClosure {tri301VertA, tri301VertB, tri301VertC} := by rfl

private lemma det2_tri301_ne_zero :
    det2 (tri301VertB - tri301VertA) (tri301VertC - tri301VertA) ≠ 0 := by
  intro h
  have hq : (((tri301VertB - tri301VertA) 0 * (tri301VertC - tri301VertA) 1 -
      (tri301VertC - tri301VertA) 0 * (tri301VertB - tri301VertA) 1 : DyadicRat) : ℚ) = 0 :=
    congrArg (fun d : DyadicRat ↦ (d : ℚ)) h
  norm_num [tri301VertA, tri301VertB, tri301VertC] at hq

/-- Coordinate characterization of the closed dyadic triangle `tri301Polytope`. -/
theorem mem_tri301Polytope_iff {p : Fin 2 → DyadicRat} :
    p ∈ tri301Polytope ↔ 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ p 0 + 3 * p 1 ≤ 3 := by
  rw [tri301Polytope, mem_dyadicConvHull_iff, realConvHull_def, Set.image_insert_eq,
    Set.image_insert_eq, Set.image_singleton]
  let K : Set (Fin 2 → ℝ) := {y | 0 ≤ y 0 ∧ 0 ≤ y 1 ∧ y 0 + 3 * y 1 ≤ 3}
  have hKconv : Convex ℝ K := fun x hx y hy a b ha hb _ ↦
    ⟨add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1),
      add_nonneg (mul_nonneg ha hx.2.1) (mul_nonneg hb hy.2.1),
      by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; nlinarith [hx.2.2, hy.2.2]⟩
  constructor
  · intro hp
    have hsub : convexHull ℝ ({dyadicToRealVec 2 tri301VertA, dyadicToRealVec 2 tri301VertB,
        dyadicToRealVec 2 tri301VertC} : Set (Fin 2 → ℝ)) ⊆ K :=
      convexHull_min (by
        rintro z (rfl | rfl | rfl) <;>
          simp [K, tri301VertA, tri301VertB, tri301VertC, dyadicToRealVec_apply]) hKconv
    obtain ⟨h0, h1, h01⟩ := hsub hp
    refine ⟨dyadicToReal_le_iff.mp (by simpa [dyadicToRealVec_apply] using h0),
      dyadicToReal_le_iff.mp (by simpa [dyadicToRealVec_apply] using h1),
      dyadicToReal_le_iff.mp ?_⟩
    simpa [dyadicToRealVec_apply, map_add, map_mul] using h01
  · rintro ⟨hp0, hp1, hp01⟩
    have hx0 : 0 ≤ dyadicToRealVec 2 p 0 := by
      simpa [dyadicToRealVec_apply] using dyadicToReal_le_iff.mpr hp0
    have hx1 : 0 ≤ dyadicToRealVec 2 p 1 := by
      simpa [dyadicToRealVec_apply] using dyadicToReal_le_iff.mpr hp1
    have hx01 : dyadicToRealVec 2 p 0 + 3 * dyadicToRealVec 2 p 1 ≤ 3 := by
      simpa [dyadicToRealVec_apply, map_add, map_mul] using dyadicToReal_le_iff.mpr hp01
    rcases eq_or_lt_of_le (show 0 ≤ dyadicToRealVec 2 p 0 / 3 + dyadicToRealVec 2 p 1
        by positivity) with hs0 | hs_pos
    · have h0 : dyadicToRealVec 2 p 0 = 0 := by linarith
      have h1 : dyadicToRealVec 2 p 1 = 0 := by linarith
      have hxeq : dyadicToRealVec 2 p = dyadicToRealVec 2 tri301VertA := by
        ext i; fin_cases i <;> simp [h0, h1, tri301VertA, dyadicToRealVec_apply]
      rw [hxeq]; exact subset_convexHull ℝ _ (by simp)
    · let s := dyadicToRealVec 2 p 0 / 3 + dyadicToRealVec 2 p 1
      have hs_le : s ≤ 1 := by
        change dyadicToRealVec 2 p 0 / 3 + dyadicToRealVec 2 p 1 ≤ 1; linarith [hx01]
      let q : Fin 2 → ℝ := ((dyadicToRealVec 2 p 0 / 3) / s) • dyadicToRealVec 2 tri301VertB +
        (dyadicToRealVec 2 p 1 / s) • dyadicToRealVec 2 tri301VertC
      have hq : q ∈ convexHull ℝ ({dyadicToRealVec 2 tri301VertA, dyadicToRealVec 2 tri301VertB,
          dyadicToRealVec 2 tri301VertC} : Set (Fin 2 → ℝ)) :=
        (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ (by simp))
          (subset_convexHull ℝ _ (by simp))
          ⟨(dyadicToRealVec 2 p 0 / 3) / s, dyadicToRealVec 2 p 1 / s, by positivity, by positivity,
            by rw [← add_div, div_self hs_pos.ne'], rfl⟩
      have hx_eq : dyadicToRealVec 2 p = (1 - s) • dyadicToRealVec 2 tri301VertA + s • q := by
        have hsq : s • q = (dyadicToRealVec 2 p 0 / 3) • dyadicToRealVec 2 tri301VertB +
            (dyadicToRealVec 2 p 1) • dyadicToRealVec 2 tri301VertC := by
          change s • (((dyadicToRealVec 2 p 0 / 3) / s) • dyadicToRealVec 2 tri301VertB +
            (dyadicToRealVec 2 p 1 / s) • dyadicToRealVec 2 tri301VertC) = _
          rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hs_pos.ne',
            mul_div_cancel₀ _ hs_pos.ne']
        rw [hsq]; ext i; fin_cases i
        · simp [tri301VertA, tri301VertB, tri301VertC, dyadicToRealVec_apply]
        · simp [tri301VertA, tri301VertB, tri301VertC, dyadicToRealVec_apply]
      rw [hx_eq]
      exact (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ (by simp)) hq
        ⟨1 - s, s, sub_nonneg.mpr hs_le, hs_pos.le, by ring, rfl⟩

/-- `tri301Polytope` is a 2-dimensional dyadic polytope. -/
theorem isDyadicPolytope_tri301Polytope :
    IsDyadicPolytope tri301Polytope ∧ dyadicDim tri301Polytope = 2 :=
  ⟨isDyadicPolytope_triangle, dyadicDim_triangle det2_tri301_ne_zero⟩

/-- Every element of `tri301Algebraic` lies in $3\mathbb{D} \times \mathbb{D}$, whereas $(1, 0)$
belongs to `tri301Polytope` but not `tri301Algebraic`; hence `tri301Algebraic` is not geometric. -/
theorem tri301Algebraic_not_geometric :
    (∀ x ∈ tri301Algebraic, ∃ d : DyadicRat, x 0 = 3 * d) ∧
    ![1, 0] ∈ tri301Polytope ∧
    ![1, 0] ∉ tri301Algebraic ∧
    ¬ IsGeometricDyadic (tri301Algebraic : Set (Fin 2 → DyadicRat)) := by
  have hmul : ∀ x ∈ tri301Algebraic, ∃ d : DyadicRat, x 0 = 3 * d := fun x hx ↦
    coord_mul_mem_dyadicClosure 3 0 (fun z hz ↦ by
      rcases hz with rfl | rfl | rfl
      · exact ⟨0, by simp [tri301VertA]⟩
      · exact ⟨1, by simp [tri301VertB]⟩
      · exact ⟨0, by simp [tri301VertC]⟩) hx
  have h10_in : (![1, 0] : Fin 2 → DyadicRat) ∈ tri301Polytope :=
    mem_tri301Polytope_iff.mpr ⟨zero_le_one, le_rfl, by rw [← dyadicToReal_le_iff]; simp⟩
  have h10_not : (![1, 0] : Fin 2 → DyadicRat) ∉ tri301Algebraic := fun h ↦ by
    obtain ⟨d, hd⟩ := hmul ![1, 0] h
    exact not_exists_odd_mul_eq_one (m := 3) (by decide) (by omega) ⟨d, by simpa using hd⟩
  refine ⟨hmul, h10_in, h10_not, fun hgeom ↦ h10_not ?_⟩
  change (![1, 0] : Fin 2 → DyadicRat) ∈ (tri301Algebraic : Set (Fin 2 → DyadicRat))
  rw [hgeom, tri301Algebraic, dyadicConvHull_dyadicClosure]; exact h10_in

/-- The closed dyadic triangle `tri301Polytope` is generated by
$\{(0, 0), (3, 0), (0, 1), (1, 0)\}$ and is minimally generated by $4$ elements. -/
theorem tri301Polytope_isMinimallyGeneratedBy_four :
    (dyadicClosure ({tri301VertA, tri301VertB, tri301VertC, ![1, 0]} :
      Set (Fin 2 → DyadicRat)) : Set (Fin 2 → DyadicRat)) = tri301Polytope ∧
    IsMinimallyGeneratedBy isDyadicPolytope_tri301Polytope.1.toDyadicGroupoid 4 := by
  let S : Finset (Fin 2 → DyadicRat) := {tri301VertA, tri301VertB, tri301VertC, ![1, 0]}
  have hS_coe : (S : Set (Fin 2 → DyadicRat)) =
      {tri301VertA, tri301VertB, tri301VertC, ![1, 0]} := by simp [S]
  have hSP : (S : Set (Fin 2 → DyadicRat)) ⊆ tri301Polytope := by
    rw [hS_coe]; rintro x (rfl | rfl | rfl | rfl)
    · exact subset_dyadicConvHull' _ (by simp)
    · exact subset_dyadicConvHull' _ (by simp)
    · exact subset_dyadicConvHull' _ (by simp)
    · exact tri301Algebraic_not_geometric.2.1
  let u10 : Fin 2 → DyadicRat := ![1, 0]
  let K : Set (Fin 2 → DyadicRat) := dyadicConvHull {tri301VertA, u10, tri301VertC}
  have hdetK : det2 (u10 - tri301VertA) (tri301VertC - tri301VertA) ≠ 0 := by
    intro h
    have hq : (((u10 - tri301VertA) 0 * (tri301VertC - tri301VertA) 1 -
        (tri301VertC - tri301VertA) 0 * (u10 - tri301VertA) 1 : DyadicRat) : ℚ) = 0 :=
      congrArg (fun d : DyadicRat ↦ (d : ℚ)) h
    norm_num [u10, tri301VertA, tri301VertC] at hq
  have hKP : K ⊆ tri301Polytope := fun x hx ↦ by
    rw [mem_dyadicConvHull_iff, realConvHull_def] at hx
    rw [isDyadicPolytope_tri301Polytope.1.2.1, mem_dyadicConvHull_iff, realConvHull_def]
    refine convexHull_mono (Set.image_mono ?_) hx
    rintro z (rfl | rfl | rfl)
    · exact subset_dyadicConvHull' _ (by simp)
    · exact tri301Algebraic_not_geometric.2.1
    · exact subset_dyadicConvHull' _ (by simp)
  have hK_eq_std : K = (stdDyadicSimplex 2 : Set (Fin 2 → DyadicRat)) := by
    have hrange : Set.range (stdDyadicSimplexVerts 2) = {tri301VertA, ![1, 0], tri301VertC} := by
      ext x; constructor
      · rintro ⟨j, rfl⟩; fin_cases j
        · left; ext i; fin_cases i <;> rfl
        · right; left; ext i; fin_cases i <;> rfl
        · right; right; ext i; fin_cases i <;> rfl
      · rintro (rfl | rfl | rfl)
        · exact ⟨0, by ext i; fin_cases i <;> rfl⟩
        · exact ⟨1, by ext i; fin_cases i <;> rfl⟩
        · exact ⟨2, by ext i; fin_cases i <;> rfl⟩
    rw [isGeometricDyadic_stdDyadicSimplex 2, stdDyadicSimplex_def, dyadicConvHull_dyadicClosure,
      hrange]
  have hKS : K ⊆ (dyadicClosure (S : Set (Fin 2 → DyadicRat)) : Set (Fin 2 → DyadicRat)) := by
    rw [hK_eq_std, stdDyadicSimplex_def]
    refine dyadicClosure_mono ?_
    rintro x ⟨j, rfl⟩; rw [hS_coe]
    fin_cases j
    · left; ext i; fin_cases i <;> rfl
    · right; right; right; ext i; fin_cases i <;> rfl
    · right; right; left; ext i; fin_cases i <;> rfl
  have hAB : dyadicConvHull ({tri301VertA, tri301VertB} : Set (Fin 2 → DyadicRat)) ⊆
      (dyadicClosure (S : Set (Fin 2 → DyadicRat)) : Set (Fin 2 → DyadicRat)) := by
    have hseg := (dyadicConvHull_segment_int (u := tri301VertA) (v := tri301VertB) (m := 3)
      (by omega) (p := 1) (q := 0) (r := 1) (s := 0) (by omega)
      (by ext i; fin_cases i <;> simp [tri301VertA, tri301VertB])).2.2
    rw [← hseg]; refine dyadicClosure_mono ?_
    rintro x (rfl | rfl | rfl) <;> rw [hS_coe]
    · simp
    · right; right; right; ext i; fin_cases i <;> simp [tri301VertA]
    · simp
  have hAC : dyadicConvHull ({tri301VertA, tri301VertC} : Set (Fin 2 → DyadicRat)) ⊆
      (dyadicClosure (S : Set (Fin 2 → DyadicRat)) : Set (Fin 2 → DyadicRat)) := by
    rw [← dyadicClosure_pair_eq_segment_of_unit (m := 1) one_pos oddPart_one
      (p := 0) (q := 1) (r := 0) (s := 1) (by omega)
      (by ext i; fin_cases i <;> simp [tri301VertA, tri301VertC])]
    refine dyadicClosure_mono ?_; rintro x (rfl | rfl) <;> simp [hS_coe]
  have hBC : dyadicConvHull ({tri301VertB, tri301VertC} : Set (Fin 2 → DyadicRat)) ⊆
      (dyadicClosure (S : Set (Fin 2 → DyadicRat)) : Set (Fin 2 → DyadicRat)) := by
    rw [← dyadicClosure_pair_eq_segment_of_unit (m := 1) one_pos oddPart_one
      (p := -3) (q := 1) (r := 0) (s := 1) (by omega)
      (by ext i; fin_cases i <;> simp [tri301VertB, tri301VertC])]
    refine dyadicClosure_mono ?_; rintro x (rfl | rfl) <;> simp [hS_coe]
  have hgen : (dyadicClosure (S : Set (Fin 2 → DyadicRat)) : Set (Fin 2 → DyadicRat)) =
      tri301Polytope :=
    triangle_generated_of_sides_and_simplex det2_tri301_ne_zero hSP
      isDyadicPolytope_triangle (dyadicDim_triangle hdetK) hKP hKS hAB hAC hBC
  have hAB_ne : tri301VertA ≠ tri301VertB := ne_of_coord0_rat (by change (0 : ℚ) ≠ 3; norm_num)
  have hAC_ne : tri301VertA ≠ tri301VertC := ne_of_coord1_rat (by change (0 : ℚ) ≠ 1; norm_num)
  have hAD_ne : tri301VertA ≠ ![1, 0] := ne_of_coord0_rat (by change (0 : ℚ) ≠ 1; norm_num)
  have hBC_ne : tri301VertB ≠ tri301VertC := ne_of_coord0_rat (by change (3 : ℚ) ≠ 0; norm_num)
  have hBD_ne : tri301VertB ≠ ![1, 0] := ne_of_coord0_rat (by change (3 : ℚ) ≠ 1; norm_num)
  have hCD_ne : tri301VertC ≠ ![1, 0] := ne_of_coord0_rat (by change (0 : ℚ) ≠ 1; norm_num)
  have hScard : S.card = 4 := by
    dsimp [S]
    rw [Finset.card_insert_of_notMem (by simp [hAB_ne, hAC_ne, hAD_ne]),
      Finset.card_insert_of_notMem (by simp [hBC_ne, hBD_ne]),
      Finset.card_insert_of_notMem (by simp [hCD_ne]), Finset.card_singleton]
  refine ⟨by rwa [← hS_coe], ⟨⟨S, hScard, hgen⟩, fun ⟨T, hTlt, hT⟩ ↦ ?_⟩⟩
  have hTP : (dyadicClosure (T : Set (Fin 2 → DyadicRat)) : Set (Fin 2 → DyadicRat)) =
      tri301Polytope := hT
  have hext : (realConvHull tri301Polytope).extremePoints ℝ =
      {dyadicToRealVec 2 tri301VertA, dyadicToRealVec 2 tri301VertB,
        dyadicToRealVec 2 tri301VertC} := extremePoints_triangle det2_tri301_ne_zero
  have hAT : tri301VertA ∈ T := extremePoint_mem_of_dyadicClosure_eq hTP (by rw [hext]; simp)
  have hBT : tri301VertB ∈ T := extremePoint_mem_of_dyadicClosure_eq hTP (by rw [hext]; simp)
  have hCT : tri301VertC ∈ T := extremePoint_mem_of_dyadicClosure_eq hTP (by rw [hext]; simp)
  let V : Finset (Fin 2 → DyadicRat) := {tri301VertA, tri301VertB, tri301VertC}
  have hVcard : V.card = 3 := by
    dsimp [V]
    rw [Finset.card_insert_of_notMem (by simp [hAB_ne, hAC_ne]),
      Finset.card_insert_of_notMem (by simp [hBC_ne]), Finset.card_singleton]
  have hVT : V = T := Finset.eq_of_subset_of_card_le (by
    intro x hx; simp only [V, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption) (by omega)
  rw [← hVT] at hTP
  have hV_coe : (V : Set (Fin 2 → DyadicRat)) = {tri301VertA, tri301VertB, tri301VertC} := by
    simp [V]
  rw [hV_coe] at hTP
  exact tri301Algebraic_not_geometric.2.2.1
    (by change (![1, 0] : Fin 2 → DyadicRat) ∈
          (dyadicClosure ({tri301VertA, tri301VertB, tri301VertC} : Set (Fin 2 → DyadicRat)) :
            Set (Fin 2 → DyadicRat))
        rw [hTP]; exact tri301Algebraic_not_geometric.2.1)

/-- The open dyadic triangle $\{p \in \mathbb{D}^2 \mid 0 < p_0,\ 0 < p_1,\ p_0 + 3 p_1 < 3\}$. -/
def tri301Open : Set (Fin 2 → DyadicRat) :=
  {p : Fin 2 → DyadicRat | 0 < p 0 ∧ 0 < p 1 ∧ p 0 + 3 * p 1 < 3}

/-- Unfolding lemma for `tri301Open`. -/
theorem tri301Open_def :
    tri301Open = {p : Fin 2 → DyadicRat | 0 < p 0 ∧ 0 < p 1 ∧ p 0 + 3 * p 1 < 3} := by rfl

/-- Membership characterization for `tri301Open`. -/
@[simp]
theorem mem_tri301Open_iff {p : Fin 2 → DyadicRat} :
    p ∈ tri301Open ↔ 0 < p 0 ∧ 0 < p 1 ∧ p 0 + 3 * p 1 < 3 := by rfl

private lemma mem_tri301Open_real_iff {p : Fin 2 → DyadicRat} :
    p ∈ tri301Open ↔
      0 < dyadicToRealVec 2 p 0 ∧ 0 < dyadicToRealVec 2 p 1 ∧
        dyadicToRealVec 2 p 0 + 3 * dyadicToRealVec 2 p 1 < 3 := by
  rw [mem_tri301Open_iff, ← dyadicToReal_lt_iff, ← dyadicToReal_lt_iff, ← dyadicToReal_lt_iff]
  simp [dyadicToRealVec_apply, map_add, map_mul]

/-- `tri301Open` is a geometric dyadic convex set. -/
theorem isGeometricDyadic_tri301Open : IsGeometricDyadic tri301Open := by
  rw [isGeometricDyadic_iff_exists_convex]
  let K : Set (Fin 2 → ℝ) := {y | 0 < y 0 ∧ 0 < y 1 ∧ y 0 + 3 * y 1 < 3}
  refine ⟨K, fun x hx y hy a b ha hb hab ↦ ?_, Set.ext fun _ ↦ mem_tri301Open_real_iff⟩
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [zero_add] at hab; subst hab; simpa using hy
  · rcases eq_or_lt_of_le hb with rfl | hb_pos
    · rw [add_zero] at hab; subst hab; simpa using hx
    · exact ⟨by simp; nlinarith [hx.1, hy.1], by simp; nlinarith [hx.2.1, hy.2.1],
        by simp; nlinarith [hx.2.2, hy.2.2]⟩

/-- The `DyadicGroupoid` structure on `tri301Open`. -/
def tri301OpenGroupoid : DyadicGroupoid (Fin 2 → DyadicRat) where
  carrier := tri301Open
  mid_mem' {_ _} ha hb := isGeometricDyadic_tri301Open.mid_mem ha hb

/-- Carrier equality for `tri301OpenGroupoid`. -/
@[simp]
theorem coe_tri301OpenGroupoid :
    (tri301OpenGroupoid : Set (Fin 2 → DyadicRat)) = tri301Open := by rfl

private lemma tri301Open_not_extremePoint {p : Fin 2 → DyadicRat} (hp : p ∈ tri301Open)
    {S : Set (Fin 2 → DyadicRat)} (hsub : tri301Open ⊆ S) :
    dyadicToRealVec 2 p ∉ (realConvHull S).extremePoints ℝ := by
  intro hext
  let δ : DyadicRat := min (p 0) (3 - (p 0 + 3 * p 1))
  have hδR : 0 < dyadicToReal δ := by
    have h := dyadicToReal_lt_iff.mpr (lt_min hp.1 (sub_pos.mpr hp.2.2))
    simpa only [map_zero] using h
  let r := dyadicHalf * δ
  have hr_pos : 0 < r := by
    rw [← dyadicToReal_lt_iff, map_zero, map_mul, dyadicToReal_dyadicHalf]; positivity
  have hr_lt : r < δ := by
    rw [← dyadicToReal_lt_iff, map_mul, dyadicToReal_dyadicHalf]; linarith
  let q₁ : Fin 2 → DyadicRat := ![p 0 - r, p 1]
  let q₂ : Fin 2 → DyadicRat := ![p 0 + r, p 1]
  have hq₁ : q₁ ∈ tri301Open :=
    ⟨sub_pos.mpr (lt_of_lt_of_le hr_lt (min_le_left _ _)), hp.2.1,
      by simp [q₁]; linarith [lt_of_lt_of_le hr_lt (min_le_right _ _)]⟩
  have hq₂ : q₂ ∈ tri301Open :=
    ⟨add_pos hp.1 hr_pos, hp.2.1,
      by simp [q₂]; linarith [lt_of_lt_of_le hr_lt (min_le_right _ _)]⟩
  have hmid : (1 / 2 : ℝ) • dyadicToRealVec 2 q₁ + (1 / 2 : ℝ) • dyadicToRealVec 2 q₂ =
      dyadicToRealVec 2 p := by
    ext i; fin_cases i <;> simp [q₁, q₂, dyadicToRealVec_apply, map_sub, map_add] <;> ring
  rw [mem_extremePoints] at hext
  have h12 := hext.2 (dyadicToRealVec 2 q₁) (subset_convexHull ℝ _ ⟨q₁, hsub hq₁, rfl⟩)
    (dyadicToRealVec 2 q₂) (subset_convexHull ℝ _ ⟨q₂, hsub hq₂, rfl⟩)
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, hmid⟩
  have : p 0 - r = p 0 := congrFun (dyadicToRealVec_injective 2 h12.1) 0
  linarith [hr_pos]

private lemma tri301Open_wall_contains_all {G : DyadicGroupoid (Fin 2 → DyadicRat)}
    (hsub : tri301Open ⊆ (G : Set (Fin 2 → DyadicRat)))
    {W : Set (Fin 2 → DyadicRat)} (hW : IsDyadicWall G W)
    {p : Fin 2 → DyadicRat} (hpW : p ∈ W) (hpO : p ∈ tri301Open) :
    tri301Open ⊆ W := by
  intro q hqO
  let pR := dyadicToRealVec 2 p
  let U : Set (Fin 2 → ℝ) := {y | 0 < y 0 ∧ 0 < y 1 ∧ y 0 + 3 * y 1 < 3}
  have hU_open : IsOpen U := (isOpen_Ioi.preimage (continuous_apply 0)).inter
    ((isOpen_Ioi.preimage (continuous_apply 1)).inter
      (isOpen_Iio.preimage ((continuous_apply 0).add (continuous_const.mul (continuous_apply 1)))))
  obtain ⟨ε, hεpos, hball⟩ := Metric.isOpen_iff.mp hU_open pR (mem_tri301Open_real_iff.mp hpO)
  let N_pq : ℝ := 1 + ‖dyadicToRealVec 2 (p - q)‖
  obtain ⟨k, hk_lt⟩ := exists_pow_half_mul_lt hεpos (by positivity : 0 < N_pq)
  let y_k : Fin 2 → DyadicRat := p + dyadicHalf ^ (k + 1) • (p - q)
  have hyk_O : y_k ∈ tri301Open := mem_tri301Open_real_iff.mpr (hball (by
    rw [Metric.mem_ball, dist_eq_norm]
    have hdiff : dyadicToRealVec 2 y_k - pR =
        ((1 / 2 : ℝ) ^ (k + 1)) • dyadicToRealVec 2 (p - q) := by
      ext i; simp only [y_k, pR, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        dyadicToRealVec_apply, map_add, map_sub, map_mul, map_pow, dyadicToReal_dyadicHalf]; ring
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hle : ‖dyadicToRealVec 2 (p - q)‖ ≤ N_pq := by simp [N_pq]
    calc (1 / 2 : ℝ) ^ (k + 1) * ‖dyadicToRealVec 2 (p - q)‖
        ≤ (1 / 2 : ℝ) ^ (k + 1) * N_pq := by gcongr
      _ < ε := hk_lt))
  exact wall_mem_of_reflection hW hpW (hsub hqO) (hsub hyk_O)

private lemma half_half_mem_tri301Open : ![dyadicHalf, dyadicHalf] ∈ tri301Open := by
  rw [mem_tri301Open_real_iff]
  simp only [dyadicToRealVec_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    dyadicToReal_dyadicHalf]
  norm_num

/-- `tri301Open` has no extreme points, is not a dyadic polytope, and has no proper nonempty walls.
-/
theorem tri301Open_properties :
    (realConvHull tri301Open).extremePoints ℝ = ∅ ∧
    ¬ IsDyadicPolytope tri301Open ∧
    ∀ W : Set (Fin 2 → DyadicRat),
      IsDyadicWall tri301OpenGroupoid W → W.Nonempty → W = tri301Open := by
  have hext : (realConvHull tri301Open).extremePoints ℝ = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]; intro y hy
    have hy' := hy; rw [realConvHull_def] at hy'
    obtain ⟨p, hp, rfl⟩ := extremePoints_convexHull_subset hy'
    exact tri301Open_not_extremePoint hp Set.Subset.rfl hy
  refine ⟨hext, fun hP ↦ ?_, fun W hW ⟨p, hpW⟩ ↦ ?_⟩
  · have hrc := hP.isPolytope_realConvHull.convexHull_extremePoints
    rw [hext, convexHull_empty] at hrc
    exact (hrc ▸ subset_convexHull ℝ _ ⟨_, half_half_mem_tri301Open, rfl⟩ :
      dyadicToRealVec 2 ![dyadicHalf, dyadicHalf] ∈ (∅ : Set _))
  · exact Set.Subset.antisymm hW.subset
      (tri301Open_wall_contains_all (fun _ h ↦ h) hW hpW (hW.subset hpW))

/-- The open dyadic triangle `tri301Open` together with the closed vertical side $[A, C]$. -/
def tri301HalfClosed : Set (Fin 2 → DyadicRat) :=
  tri301Open ∪ {p : Fin 2 → DyadicRat | p 0 = 0 ∧ 0 ≤ p 1 ∧ p 1 ≤ 1}

/-- Unfolding lemma for `tri301HalfClosed`. -/
theorem tri301HalfClosed_def :
    tri301HalfClosed =
      tri301Open ∪ {p : Fin 2 → DyadicRat | p 0 = 0 ∧ 0 ≤ p 1 ∧ p 1 ≤ 1} := by rfl

/-- Membership characterization for `tri301HalfClosed`. -/
@[simp]
theorem mem_tri301HalfClosed_iff {p : Fin 2 → DyadicRat} :
    p ∈ tri301HalfClosed ↔
      p ∈ tri301Open ∨ (p 0 = 0 ∧ 0 ≤ p 1 ∧ p 1 ≤ 1) := by rfl

private lemma convex_tri301HalfClosed_real :
    Convex ℝ ({y : Fin 2 → ℝ | 0 < y 0 ∧ 0 < y 1 ∧ y 0 + 3 * y 1 < 3} ∪
      {y : Fin 2 → ℝ | y 0 = 0 ∧ 0 ≤ y 1 ∧ y 1 ≤ 1}) := by
  intro x hx y hy a b ha hb hab
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [zero_add] at hab; subst hab; simpa using hy
  · rcases eq_or_lt_of_le hb with rfl | hb_pos
    · rw [add_zero] at hab; subst hab; simpa using hx
    · have hxb : 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + 3 * x 1 ≤ 3 := by
        rcases hx with h | h
        · exact ⟨h.1.le, h.2.1.le, h.2.2.le⟩
        · exact ⟨h.1.ge, h.2.1, by linarith [h.1, h.2.2]⟩
      have hyb : 0 ≤ y 0 ∧ 0 ≤ y 1 ∧ y 0 + 3 * y 1 ≤ 3 := by
        rcases hy with h | h
        · exact ⟨h.1.le, h.2.1.le, h.2.2.le⟩
        · exact ⟨h.1.ge, h.2.1, by linarith [h.1, h.2.2]⟩
      rcases hx with hxO | hxS
      · left; exact ⟨by simp; nlinarith [hxO.1, hyb.1], by simp; nlinarith [hxO.2.1, hyb.2.1],
          by simp; nlinarith [hxO.2.2, hyb.2.2]⟩
      · rcases hy with hyO | hyS
        · left; exact ⟨by simp; nlinarith [hxb.1, hyO.1],
            by simp; nlinarith [hxb.2.1, hyO.2.1], by simp; nlinarith [hxb.2.2, hyO.2.2]⟩
        · right; exact ⟨by simp [hxS.1, hyS.1], by simp; nlinarith [hxS.2.1, hyS.2.1],
            by simp; nlinarith [hxS.2.2, hyS.2.2]⟩

/-- `tri301HalfClosed` is a geometric dyadic convex set. -/
theorem isGeometricDyadic_tri301HalfClosed : IsGeometricDyadic tri301HalfClosed := by
  rw [isGeometricDyadic_iff_exists_convex]
  refine ⟨_, convex_tri301HalfClosed_real, ?_⟩
  ext p
  simp only [mem_tri301HalfClosed_iff, mem_tri301Open_real_iff, Set.mem_preimage, Set.mem_union,
    Set.mem_ofPred_eq, dyadicToRealVec_apply]
  exact or_congr_right ⟨fun ⟨h0, h1, h2⟩ ↦ ⟨by rw [h0, map_zero],
      by simpa using dyadicToReal_le_iff.mpr h1, by simpa using dyadicToReal_le_iff.mpr h2⟩,
    fun ⟨h0, h1, h2⟩ ↦ ⟨dyadicToReal_injective (by rw [map_zero]; exact h0),
      dyadicToReal_le_iff.mp (by simpa using h1), dyadicToReal_le_iff.mp (by simpa using h2)⟩⟩

/-- The `DyadicGroupoid` structure on `tri301HalfClosed`. -/
def tri301HalfClosedGroupoid : DyadicGroupoid (Fin 2 → DyadicRat) where
  carrier := tri301HalfClosed
  mid_mem' {_ _} ha hb := isGeometricDyadic_tri301HalfClosed.mid_mem ha hb

/-- Carrier equality for `tri301HalfClosedGroupoid`. -/
@[simp]
theorem coe_tri301HalfClosedGroupoid :
    (tri301HalfClosedGroupoid : Set (Fin 2 → DyadicRat)) = tri301HalfClosed := by rfl

private lemma dyadicConvHull_AC_eq :
    dyadicConvHull ({tri301VertA, tri301VertC} : Set (Fin 2 → DyadicRat)) =
      {p : Fin 2 → DyadicRat | p 0 = 0 ∧ 0 ≤ p 1 ∧ p 1 ≤ 1} := by
  ext p
  rw [mem_dyadicConvHull_iff, realConvHull_def, Set.image_insert_eq, Set.image_singleton,
    convexHull_pair, segment_eq_image]
  constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, hteq⟩
    have h0 : dyadicToReal (p 0) = 0 := by
      have := congrFun hteq 0
      simpa [tri301VertA, tri301VertC, dyadicToRealVec_apply] using this.symm
    have h1 : dyadicToReal (p 1) = t := by
      have := congrFun hteq 1
      simpa [tri301VertA, tri301VertC, dyadicToRealVec_apply] using this.symm
    exact ⟨dyadicToReal_injective (by rw [map_zero]; exact h0),
      dyadicToReal_le_iff.mp (by rw [map_zero, h1]; exact ht0),
      dyadicToReal_le_iff.mp (by rw [map_one, h1]; exact ht1)⟩
  · rintro ⟨hp0, hp1_0, hp1_1⟩
    refine ⟨dyadicToReal (p 1), ⟨by simpa using dyadicToReal_le_iff.mpr hp1_0,
      by simpa using dyadicToReal_le_iff.mpr hp1_1⟩, ?_⟩
    ext i; fin_cases i <;> simp [tri301VertA, tri301VertC, dyadicToRealVec_apply, hp0]

/-- `tri301HalfClosed` has precisely two extreme points $A = (0, 0)$ and $C = (0, 1)$, is not a
dyadic polytope, and its proper nonempty walls are $\{A\}$, $\{C\}$, and $[A, C]$. -/
theorem tri301HalfClosed_properties :
    (realConvHull tri301HalfClosed).extremePoints ℝ =
      {dyadicToRealVec 2 tri301VertA, dyadicToRealVec 2 tri301VertC} ∧
    ¬ IsDyadicPolytope tri301HalfClosed ∧
    ∀ W : Set (Fin 2 → DyadicRat),
      IsDyadicWall tri301HalfClosedGroupoid W ∧ W.Nonempty ∧ W ≠ tri301HalfClosed ↔
        W = {tri301VertA} ∨ W = {tri301VertC} ∨
          W = dyadicConvHull ({tri301VertA, tri301VertC} : Set (Fin 2 → DyadicRat)) := by
  let K : Set (Fin 2 → ℝ) :=
    {y | 0 < y 0 ∧ 0 < y 1 ∧ y 0 + 3 * y 1 < 3} ∪ {y | y 0 = 0 ∧ 0 ≤ y 1 ∧ y 1 ≤ 1}
  have hrc_sub : realConvHull tri301HalfClosed ⊆ K := by
    rw [realConvHull_def]
    refine convexHull_min ?_ convex_tri301HalfClosed_real
    rintro _ ⟨p, hp | hp, rfl⟩
    · exact Or.inl (mem_tri301Open_real_iff.mp hp)
    · exact Or.inr ⟨by simp [dyadicToRealVec_apply, hp.1],
        by simpa [dyadicToRealVec_apply] using dyadicToReal_le_iff.mpr hp.2.1,
        by simpa [dyadicToRealVec_apply] using dyadicToReal_le_iff.mpr hp.2.2⟩
  have hA_in : tri301VertA ∈ tri301HalfClosed := Or.inr ⟨rfl, le_rfl, zero_le_one⟩
  have hC_in : tri301VertC ∈ tri301HalfClosed := Or.inr ⟨rfl, zero_le_one, le_rfl⟩
  have hext : (realConvHull tri301HalfClosed).extremePoints ℝ =
      {dyadicToRealVec 2 tri301VertA, dyadicToRealVec 2 tri301VertC} := by
    ext v; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; constructor
    · intro hv
      have hv' := hv; rw [realConvHull_def] at hv'
      obtain ⟨p, hp, rfl⟩ := extremePoints_convexHull_subset hv'
      rcases hp with hpO | ⟨hp0, hp1_0, hp1_1⟩
      · exact False.elim (tri301Open_not_extremePoint hpO Set.subset_union_left hv)
      · rcases eq_or_lt_of_le hp1_0 with hp1_eq0 | hp1_pos
        · left; congr 1; ext i; fin_cases i <;> simp [hp0, ← hp1_eq0, tri301VertA]
        · rcases eq_or_lt_of_le hp1_1 with hp1_eq1 | hp1_lt1
          · right; congr 1; ext i; fin_cases i <;> simp [hp0, hp1_eq1, tri301VertC]
          · exfalso
            let δ := min (p 1) (1 - p 1)
            have hδR : 0 < dyadicToReal δ := by
              have h := dyadicToReal_lt_iff.mpr (lt_min hp1_pos (sub_pos.mpr hp1_lt1))
              simpa only [map_zero] using h
            let r := dyadicHalf * δ
            have hr_pos : 0 < r := by
              rw [← dyadicToReal_lt_iff, map_zero, map_mul, dyadicToReal_dyadicHalf]; positivity
            have hr_lt : r < δ := by
              rw [← dyadicToReal_lt_iff, map_mul, dyadicToReal_dyadicHalf]; linarith
            let q₁ : Fin 2 → DyadicRat := ![0, p 1 - r]
            let q₂ : Fin 2 → DyadicRat := ![0, p 1 + r]
            have hq₁ : q₁ ∈ tri301HalfClosed := Or.inr ⟨rfl,
              sub_nonneg.mpr (hr_lt.le.trans (min_le_left _ _)),
              by simp [q₁]; linarith [hr_pos, hp1_lt1]⟩
            have hq₂ : q₂ ∈ tri301HalfClosed := Or.inr ⟨rfl, add_nonneg hp1_0 hr_pos.le,
              by simp [q₂]; linarith [hr_lt.le.trans (min_le_right _ _)]⟩
            have hmid : (1 / 2 : ℝ) • dyadicToRealVec 2 q₁ +
                (1 / 2 : ℝ) • dyadicToRealVec 2 q₂ = dyadicToRealVec 2 p := by
              ext i; fin_cases i <;> simp [q₁, q₂, hp0, dyadicToRealVec_apply, map_sub, map_add];
                ring
            rw [mem_extremePoints] at hv
            have h12 := hv.2 (dyadicToRealVec 2 q₁) (subset_convexHull ℝ _ ⟨q₁, hq₁, rfl⟩)
              (dyadicToRealVec 2 q₂) (subset_convexHull ℝ _ ⟨q₂, hq₂, rfl⟩)
              ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, hmid⟩
            have : p 1 - r = p 1 := congrFun (dyadicToRealVec_injective 2 h12.1) 1
            linarith [hr_pos]
    · rintro (rfl | rfl)
      · rw [mem_extremePoints]
        refine ⟨subset_convexHull ℝ _ ⟨_, hA_in, rfl⟩,
          fun x hx y hy ⟨c₁, c₂, hc₁, hc₂, _, hcomb⟩ ↦ ?_⟩
        have hxK := hrc_sub hx; have hyK := hrc_sub hy
        have hx0 : 0 ≤ x 0 ∧ 0 ≤ x 1 := by
          rcases hxK with h | h <;> [exact ⟨h.1.le, h.2.1.le⟩; exact ⟨h.1.ge, h.2.1⟩]
        have hy0 : 0 ≤ y 0 ∧ 0 ≤ y 1 := by
          rcases hyK with h | h <;> [exact ⟨h.1.le, h.2.1.le⟩; exact ⟨h.1.ge, h.2.1⟩]
        have h0 := congrFun hcomb 0; have h1 := congrFun hcomb 1
        simp [tri301VertA, dyadicToRealVec_apply] at h0 h1
        constructor <;> ext i <;> fin_cases i <;> simp [tri301VertA, dyadicToRealVec_apply] <;>
          nlinarith
      · rw [mem_extremePoints]
        refine ⟨subset_convexHull ℝ _ ⟨_, hC_in, rfl⟩,
          fun x hx y hy ⟨c₁, c₂, hc₁, hc₂, hc12, hcomb⟩ ↦ ?_⟩
        have hxK := hrc_sub hx; have hyK := hrc_sub hy
        have hx0 : 0 ≤ x 0 := by rcases hxK with h | h <;> [exact h.1.le; exact h.1.ge]
        have hy0 : 0 ≤ y 0 := by rcases hyK with h | h <;> [exact h.1.le; exact h.1.ge]
        have h0 := congrFun hcomb 0; have h1 := congrFun hcomb 1
        simp [tri301VertC, dyadicToRealVec_apply] at h0 h1
        have hx1_le : x 1 ≤ 1 := by rcases hxK with h | h <;> [nlinarith [h.1]; exact h.2.2]
        have hy1_le : y 1 ≤ 1 := by rcases hyK with h | h <;> [nlinarith [h.1]; exact h.2.2]
        constructor <;> ext i <;> fin_cases i <;> simp [tri301VertC, dyadicToRealVec_apply] <;>
          nlinarith
  have hb_in : ![dyadicHalf, dyadicHalf] ∈ tri301HalfClosed := Or.inl half_half_mem_tri301Open
  have hnot_poly : ¬ IsDyadicPolytope tri301HalfClosed := fun hP ↦ by
    have hrc := hP.isPolytope_realConvHull.convexHull_extremePoints
    rw [hext] at hrc
    have hmem : dyadicToRealVec 2 ![dyadicHalf, dyadicHalf] ∈
        convexHull ℝ ({dyadicToRealVec 2 tri301VertA, dyadicToRealVec 2 tri301VertC} :
          Set (Fin 2 → ℝ)) := hrc ▸ subset_convexHull ℝ _ ⟨_, hb_in, rfl⟩
    rw [convexHull_pair, segment_eq_image] at hmem
    obtain ⟨t, _, ht⟩ := hmem
    have h0 := congrFun ht 0
    simp [tri301VertA, tri301VertC, dyadicToRealVec_apply] at h0
  refine ⟨hext, hnot_poly, fun W ↦ ?_⟩
  have hnonneg : ∀ z ∈ tri301HalfClosed, 0 ≤ z 0 ∧ 0 ≤ z 1 := by
    rintro z (hz | hz) <;> [exact ⟨hz.1.le, hz.2.1.le⟩; exact ⟨hz.1.ge, hz.2.1⟩]
  have mid_coord : ∀ a b : Fin 2 → DyadicRat, ∀ i : Fin 2,
      dyadicMid (a i) (b i) = (dyadicMid a b) i := fun _ _ _ ↦ rfl
  have hWallAC : IsDyadicWall tri301HalfClosedGroupoid
      (dyadicConvHull ({tri301VertA, tri301VertC} : Set (Fin 2 → DyadicRat))) := by
    rw [dyadicConvHull_AC_eq]
    refine ⟨Set.subset_union_right, fun a ha b hb ↦ ?_⟩
    constructor
    · rintro ⟨hmid0, _, _⟩
      have hsum := add_eq_two_mul_of_dyadicMid_eq ((mid_coord a b 0).trans hmid0)
      have ha0 : a 0 = 0 := by linarith [(hnonneg a ha).1, (hnonneg b hb).1]
      have hb0 : b 0 = 0 := by linarith [(hnonneg a ha).1, (hnonneg b hb).1]
      exact ⟨by rcases ha with h | h <;> [exact absurd ha0 h.1.ne'; exact h],
        by rcases hb with h | h <;> [exact absurd hb0 h.1.ne'; exact h]⟩
    · rintro ⟨haS, hbS⟩
      rcases tri301HalfClosedGroupoid.mid_mem (Or.inr haS) (Or.inr hbS) with hmO | hmS
      · exfalso
        have hm0 : (dyadicMid a b) 0 = 0 := by
          rw [dyadicMid_def, Pi.smul_apply, Pi.add_apply, haS.1, hbS.1, add_zero, smul_zero]
        exact hmO.1.ne' hm0
      · exact hmS
  have hWallA : IsDyadicWall tri301HalfClosedGroupoid {tri301VertA} := by
    refine ⟨fun x hx ↦ Set.mem_singleton_iff.mp hx ▸ hA_in, fun a ha b hb ↦ ?_⟩
    simp only [Set.mem_singleton_iff]; constructor
    · intro hmid
      have hs0 := add_eq_two_mul_of_dyadicMid_eq ((mid_coord a b 0).trans (congrFun hmid 0))
      have hs1 := add_eq_two_mul_of_dyadicMid_eq ((mid_coord a b 1).trans (congrFun hmid 1))
      simp [tri301VertA] at hs0 hs1
      have ha0 : a 0 = 0 := by linarith [(hnonneg a ha).1, (hnonneg b hb).1]
      have hb0 : b 0 = 0 := by linarith [(hnonneg a ha).1, (hnonneg b hb).1]
      have ha1 : a 1 = 0 := by linarith [(hnonneg a ha).2, (hnonneg b hb).2]
      have hb1 : b 1 = 0 := by linarith [(hnonneg a ha).2, (hnonneg b hb).2]
      exact ⟨funext fun i ↦ by fin_cases i <;> simp [tri301VertA, ha0, ha1],
        funext fun i ↦ by fin_cases i <;> simp [tri301VertA, hb0, hb1]⟩
    · rintro ⟨rfl, rfl⟩; exact dyadicMid_self _
  have hWallC : IsDyadicWall tri301HalfClosedGroupoid {tri301VertC} := by
    refine ⟨fun x hx ↦ Set.mem_singleton_iff.mp hx ▸ hC_in, fun a ha b hb ↦ ?_⟩
    simp only [Set.mem_singleton_iff]; constructor
    · intro hmid
      have hAC_mem : dyadicMid a b ∈ dyadicConvHull ({tri301VertA, tri301VertC} : Set _) := by
        rw [hmid, dyadicConvHull_AC_eq]; exact ⟨rfl, zero_le_one, le_rfl⟩
      obtain ⟨haS, hbS⟩ := (hWallAC.mid_mem_iff ha hb).mp hAC_mem
      rw [dyadicConvHull_AC_eq] at haS hbS
      have hs1 := add_eq_two_mul_of_dyadicMid_eq ((mid_coord a b 1).trans (congrFun hmid 1))
      simp [tri301VertC] at hs1
      have ha1 : a 1 = 1 := by linarith [haS.2.2, hbS.2.2]
      have hb1 : b 1 = 1 := by linarith [haS.2.2, hbS.2.2]
      exact ⟨funext fun i ↦ by fin_cases i <;> simp [tri301VertC, haS.1, ha1],
        funext fun i ↦ by fin_cases i <;> simp [tri301VertC, hbS.1, hb1]⟩
    · rintro ⟨rfl, rfl⟩; exact dyadicMid_self _
  constructor
  · rintro ⟨hW, hWne, hWproper⟩
    by_cases hOpen : ∃ p ∈ W, p ∈ tri301Open
    · exfalso; apply hWproper
      obtain ⟨p, hpW, hpO⟩ := hOpen
      have hO_sub : tri301Open ⊆ W :=
        tri301Open_wall_contains_all Set.subset_union_left hW hpW hpO
      refine Set.Subset.antisymm hW.subset fun s hs ↦ ?_
      rcases hs with hsO | ⟨hs0, hs1_0, hs1_1⟩
      · exact hO_sub hsO
      · have hmidO : dyadicMid s ![dyadicHalf, dyadicHalf] ∈ tri301Open := by
          rw [mem_tri301Open_real_iff]
          have hs1_0R : 0 ≤ dyadicToReal (s 1) := by simpa using dyadicToReal_le_iff.mpr hs1_0
          have hs1_1R : dyadicToReal (s 1) ≤ 1 := by simpa using dyadicToReal_le_iff.mpr hs1_1
          simp only [dyadicMid_def, Pi.smul_apply, Pi.add_apply, smul_eq_mul, hs0, zero_add,
            dyadicToRealVec_apply, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_mul,
            dyadicToReal_dyadicHalf]
          exact ⟨by norm_num, by linarith, by linarith⟩
        exact ((hW.mid_mem_iff (Or.inr ⟨hs0, hs1_0, hs1_1⟩) hb_in).mp (hO_sub hmidO)).1
    · push Not at hOpen
      have hW_sub_AC : W ⊆ {p : Fin 2 → DyadicRat | p 0 = 0 ∧ 0 ≤ p 1 ∧ p 1 ≤ 1} := fun x hxW ↦
        (hW.subset hxW).resolve_left (hOpen x hxW)
      let U : Set DyadicRat := {t : DyadicRat | ![0, t] ∈ W}
      have hU_wall : IsDyadicWall (dyadicUnitInterval 1) U := by
        refine ⟨fun t ht ↦ ?_, fun a ha b hb ↦ ?_⟩
        · obtain ⟨_, h0, h1⟩ := hW_sub_AC ht; exact ⟨h0, by simpa using h1⟩
        · have haH : ![0, a] ∈ tri301HalfClosed := Or.inr ⟨rfl, ha.1, by simpa using ha.2⟩
          have hbH : ![0, b] ∈ tri301HalfClosed := Or.inr ⟨rfl, hb.1, by simpa using hb.2⟩
          have hmid_eq : ![0, dyadicMid a b] = dyadicMid ![0, a] ![0, b] := by
            ext i; fin_cases i <;> simp [dyadicMid_def]
          change ![0, dyadicMid a b] ∈ W ↔ ![0, a] ∈ W ∧ ![0, b] ∈ W
          rw [hmid_eq]; exact hW.mid_mem_iff haH hbH
      obtain ⟨w₀, hw₀⟩ := hWne
      have hw₀S := hW_sub_AC hw₀
      have hUne : U.Nonempty := ⟨w₀ 1, by
        have hw_eq : ![0, w₀ 1] = w₀ := by ext i; fin_cases i <;> simp [hw₀S.1]
        change ![0, w₀ 1] ∈ W; rwa [hw_eq]⟩
      have hWU : ∀ x : Fin 2 → DyadicRat, x ∈ W ↔ x 0 = 0 ∧ x 1 ∈ U := fun x ↦ by
        constructor
        · intro hxW; have hxS := hW_sub_AC hxW
          refine ⟨hxS.1, ?_⟩
          have hx_eq : ![0, x 1] = x := by ext i; fin_cases i <;> simp [hxS.1]
          change ![0, x 1] ∈ W; rwa [hx_eq]
        · rintro ⟨hx0, hxU⟩
          have hx_eq : x = ![0, x 1] := by ext i; fin_cases i <;> simp [hx0]
          rw [hx_eq]; exact hxU
      rcases dyadicUnitInterval_walls one_pos hU_wall hUne with hU0 | hU1 | hUall
      · left; ext x; rw [hWU, hU0]; simp only [Set.mem_singleton_iff]
        exact ⟨fun ⟨h0, h1⟩ ↦ by ext i; fin_cases i <;> simp [h0, h1, tri301VertA],
          fun hx ↦ by subst hx; exact ⟨rfl, rfl⟩⟩
      · right; left; ext x; rw [hWU, hU1]; simp only [Set.mem_singleton_iff, Nat.cast_one]
        exact ⟨fun ⟨h0, h1⟩ ↦ by ext i; fin_cases i <;> simp [h0, h1, tri301VertC],
          fun hx ↦ by subst hx; exact ⟨rfl, rfl⟩⟩
      · right; right; rw [dyadicConvHull_AC_eq]; ext x; rw [hWU, hUall]
        exact ⟨fun ⟨h0, h1⟩ ↦ ⟨h0, h1.1, by simpa using h1.2⟩,
          fun ⟨h0, h1_0, h1_1⟩ ↦ ⟨h0, h1_0, by simpa using h1_1⟩⟩
  · have hneq : ∀ U : Set (Fin 2 → DyadicRat),
        U ⊆ {p : Fin 2 → DyadicRat | p 0 = 0 ∧ 0 ≤ p 1 ∧ p 1 ≤ 1} →
        U ≠ tri301HalfClosed := fun U hU heq ↦ by
      have := hU (heq ▸ hb_in)
      have hq : ((dyadicHalf : DyadicRat) : ℚ) = 0 := congrArg (fun d : DyadicRat ↦ (d : ℚ)) this.1
      norm_num [coe_dyadicHalf] at hq
    rintro (rfl | rfl | rfl)
    · exact ⟨hWallA, Set.singleton_nonempty _,
        hneq _ fun x hx ↦ by rw [Set.mem_singleton_iff.mp hx]; exact ⟨rfl, le_rfl, zero_le_one⟩⟩
    · exact ⟨hWallC, Set.singleton_nonempty _,
        hneq _ fun x hx ↦ by rw [Set.mem_singleton_iff.mp hx]; exact ⟨rfl, zero_le_one, le_rfl⟩⟩
    · exact ⟨hWallAC, ⟨tri301VertA, subset_dyadicConvHull' _ (by simp)⟩,
        hneq _ (by rw [dyadicConvHull_AC_eq])⟩

/-! ### Real semipolytopes and dyadic quasipolytopes (Section 4) -/

/-- Every real semipolytope is a real polytope: if $C \subseteq \mathbb{R}^n$ is a real polytope
and $D \subseteq C$ is convex and contains all extreme points of $C$, then $D = C$. -/
theorem realSemipolytope_eq_polytope {n : ℕ} {C D : Set (Fin n → ℝ)}
    (hC : Convex.IsPolytope C) (hD_conv : Convex ℝ D) (hDC : D ⊆ C)
    (hExt : C.extremePoints ℝ ⊆ D) : D = C := by
  refine Set.Subset.antisymm hDC ?_
  rw [hC.convexHull_extremePoints]
  exact convexHull_min hExt hD_conv

/-- Every dyadic semipolytope $S \subseteq \mathbb{D}^n$ is a dyadic quasipolytope: the Euclidean
closure of `dyadicToRealVec n '' S` in $\mathbb{R}^n$ equals the real polytope
`realConvHull S`. -/
theorem IsDyadicSemipolytope.closure_image_eq_realConvHull {n : ℕ}
    {S : Set (Fin n → DyadicRat)} (hS : IsDyadicSemipolytope S) :
    closure (dyadicToRealVec n '' S) = realConvHull S := by
  have hClosed : IsClosed (realConvHull S) := isClosed_of_isPolytope
    (realConvHull_dyadicConvHull S ▸ hS.isDyadicPolytope_convHull.isPolytope_realConvHull)
  refine Set.Subset.antisymm
    (closure_minimal (subset_convexHull ℝ _) hClosed) fun y hy ↦ ?_
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨x, hxS, hdist⟩ := exists_mem_dyadicGroupoid_near_convexHull
    (W := hS.toDyadicGroupoid) hy hε
  exact ⟨dyadicToRealVec n x, ⟨x, hxS, rfl⟩, by rw [dist_comm]; exact hdist⟩

/-- The open standard dyadic $n$-simplex $\{x \in \mathbb{D}^n \mid (\forall i,\, 0 < x_i) \land
\sum_i x_i < 1\}$. -/
def openStdDyadicSimplex (n : ℕ) : Set (Fin n → DyadicRat) :=
  {x : Fin n → DyadicRat | (∀ i : Fin n, 0 < x i) ∧ ∑ i : Fin n, x i < 1}

/-- Unfolding lemma for `openStdDyadicSimplex`. -/
theorem openStdDyadicSimplex_def (n : ℕ) :
    openStdDyadicSimplex n =
      {x : Fin n → DyadicRat | (∀ i : Fin n, 0 < x i) ∧ ∑ i : Fin n, x i < 1} := by rfl

/-- Membership characterization for `openStdDyadicSimplex`. -/
@[simp]
theorem mem_openStdDyadicSimplex_iff {n : ℕ} {x : Fin n → DyadicRat} :
    x ∈ openStdDyadicSimplex n ↔ (∀ i : Fin n, 0 < x i) ∧ ∑ i : Fin n, x i < 1 := by rfl

/-- For $n > 0$, `openStdDyadicSimplex n` is geometric and is a dyadic quasipolytope whose
Euclidean closure in $\mathbb{R}^n$ is `realConvHull (stdDyadicSimplex n)`, yet it is not a dyadic
semipolytope because the vertex $0$ is missing. -/
theorem openStdDyadicSimplex_properties {n : ℕ} (hn : 0 < n) :
    IsGeometricDyadic (openStdDyadicSimplex n) ∧
    closure (dyadicToRealVec n '' openStdDyadicSimplex n) =
      realConvHull (stdDyadicSimplex n : Set (Fin n → DyadicRat)) ∧
    ¬ IsDyadicSemipolytope (openStdDyadicSimplex n) := by
  have hreal_iff : ∀ x : Fin n → DyadicRat, x ∈ openStdDyadicSimplex n ↔
      (∀ i : Fin n, 0 < dyadicToRealVec n x i) ∧ ∑ i : Fin n, dyadicToRealVec n x i < 1 := by
    intro x
    simp only [mem_openStdDyadicSimplex_iff, dyadicToRealVec_apply]
    constructor
    · rintro ⟨hpos, hsum⟩
      refine ⟨fun i ↦ by simpa using dyadicToReal_lt_iff.mpr (hpos i), ?_⟩
      simpa [map_sum] using dyadicToReal_lt_iff.mpr hsum
    · rintro ⟨hpos, hsum⟩
      refine ⟨fun i ↦ dyadicToReal_lt_iff.mp (by simpa using hpos i),
        dyadicToReal_lt_iff.mp (by simpa [map_sum] using hsum)⟩
  have hgeom : IsGeometricDyadic (openStdDyadicSimplex n) := by
    rw [isGeometricDyadic_iff_exists_convex]
    let K : Set (Fin n → ℝ) := {y | (∀ i, 0 < y i) ∧ ∑ i, y i < 1}
    refine ⟨K, fun x hx y hy a b ha hb hab ↦ ?_, Set.ext hreal_iff⟩
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · rw [zero_add] at hab; subst hab; simpa using hy
    · rcases eq_or_lt_of_le hb with rfl | hb_pos
      · rw [add_zero] at hab; subst hab; simpa using hx
      · refine ⟨fun i ↦ add_pos (mul_pos ha_pos (hx.1 i)) (mul_pos hb_pos (hy.1 i)), ?_⟩
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum]
        nlinarith [hx.2, hy.2]
  have hsub_std : openStdDyadicSimplex n ⊆ (stdDyadicSimplex n : Set (Fin n → DyadicRat)) := by
    intro x hx; rw [SetLike.mem_coe, mem_stdDyadicSimplex_iff]
    exact ⟨fun i ↦ (hx.1 i).le, hx.2.le⟩
  have hstd_bounds : ∀ y ∈ realConvHull (stdDyadicSimplex n : Set (Fin n → DyadicRat)),
      (∀ i, 0 ≤ y i) ∧ ∑ i, y i ≤ 1 := by
    have hKconv : Convex ℝ {y : Fin n → ℝ | (∀ i, 0 ≤ y i) ∧ ∑ i, y i ≤ 1} := by
      intro x hx y hy a b ha hb hab
      refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), ?_⟩
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
      nlinarith [hx.2, hy.2]
    refine convexHull_min ?_ hKconv
    rintro _ ⟨x, hx, rfl⟩
    rw [SetLike.mem_coe, mem_stdDyadicSimplex_iff] at hx
    exact ⟨fun i ↦ by simpa [dyadicToRealVec_apply] using dyadicToReal_le_iff.mpr (hx.1 i),
      by simpa [dyadicToRealVec_apply, map_sum] using dyadicToReal_le_iff.mpr hx.2⟩
  have hclos : closure (dyadicToRealVec n '' openStdDyadicSimplex n) =
      realConvHull (stdDyadicSimplex n : Set (Fin n → DyadicRat)) := by
    have hClosed := isClosed_of_isPolytope
      (isDyadicPolytope_stdDyadicSimplex n).isPolytope_realConvHull
    refine Set.Subset.antisymm (closure_minimal ((Set.image_mono hsub_std).trans
      (subset_convexHull ℝ _)) hClosed) fun y hy ↦ ?_
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨hy0, hysum⟩ := hstd_bounds y hy
    let δ : ℝ := min (ε / (2 * (n + 1 : ℝ))) (1 / (2 * (n + 1 : ℝ)))
    have hδ_pos : 0 < δ := by positivity
    let y' : Fin n → ℝ := fun i ↦ (1 - (n + 1 : ℝ) * δ) * y i + δ
    have hδ_bound : (n + 1 : ℝ) * δ ≤ 1 / 2 := by
      have h1 : δ ≤ 1 / (2 * (n + 1 : ℝ)) := min_le_right _ _
      have hnp : (0 : ℝ) < (n + 1 : ℝ) := by positivity
      calc (n + 1 : ℝ) * δ ≤ (n + 1 : ℝ) * (1 / (2 * (n + 1 : ℝ))) := by gcongr
        _ = 1 / 2 := by field_simp [hnp.ne']
    have h1_sub_pos : 0 < 1 - (n + 1 : ℝ) * δ := by linarith
    have hy'_pos : ∀ i, 0 < y' i := fun i ↦ by
      have : 0 ≤ (1 - (n + 1 : ℝ) * δ) * y i := mul_nonneg h1_sub_pos.le (hy0 i)
      dsimp [y']; linarith
    have hy'_sum : ∑ i, y' i < 1 := by
      simp only [y', Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_fin,
        nsmul_eq_mul]
      have h1 : (1 - (n + 1 : ℝ) * δ) * ∑ i, y i ≤ 1 - (n + 1 : ℝ) * δ :=
        mul_le_of_le_one_right h1_sub_pos.le hysum
      linarith
    let η : ℝ := min (δ / 2) ((1 - ∑ i, y' i) / (2 * (n : ℝ)))
    have hη_pos : 0 < η := lt_min (by positivity) (div_pos (sub_pos.mpr hy'_sum) (by positivity))
    have hcoord : ∀ i : Fin n, ∃ q : DyadicRat, y' i - η < dyadicToReal q ∧
        dyadicToReal q < y' i + η := fun i ↦ exists_dyadicRat_btwn (by linarith)
    choose q hq_lo hq_hi using hcoord
    have hq_open : q ∈ openStdDyadicSimplex n := by
      rw [hreal_iff]
      refine ⟨fun i ↦ ?_, ?_⟩
      · have hη_le : η ≤ δ / 2 := min_le_left _ _
        have hy'_ge : δ ≤ y' i := by
          have : 0 ≤ (1 - (n + 1 : ℝ) * δ) * y i := mul_nonneg h1_sub_pos.le (hy0 i)
          dsimp [y']; linarith
        simpa [dyadicToRealVec_apply] using (by linarith [hq_lo i] : 0 < dyadicToReal (q i))
      · have hη_le : η ≤ (1 - ∑ i, y' i) / (2 * (n : ℝ)) := min_le_right _ _
        have hsum_lt : ∑ i : Fin n, dyadicToReal (q i) < ∑ i, y' i + (n : ℝ) * η := by
          calc ∑ i : Fin n, dyadicToReal (q i)
              < ∑ i : Fin n, (y' i + η) :=
                Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩)
                  fun i _ ↦ hq_hi i
            _ = ∑ i, y' i + (n : ℝ) * η := by simp [Finset.sum_add_distrib]
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
        have hnη : (n : ℝ) * η ≤ (1 - ∑ i, y' i) / 2 := by
          calc (n : ℝ) * η ≤ (n : ℝ) * ((1 - ∑ i, y' i) / (2 * (n : ℝ))) := by gcongr
            _ = (1 - ∑ i, y' i) / 2 := by field_simp [hn_pos.ne']
        simpa [dyadicToRealVec_apply] using (by linarith : ∑ i, dyadicToReal (q i) < 1)
    refine ⟨dyadicToRealVec n q, ⟨q, hq_open, rfl⟩, ?_⟩
    rw [dist_eq_norm, pi_norm_lt_iff hε]
    intro i; rw [Real.norm_eq_abs, abs_lt]
    have hyi_le : y i ≤ 1 :=
      (Finset.single_le_sum (fun j _ ↦ hy0 j) (Finset.mem_univ i)).trans hysum
    have hδ_eps : (n + 1 : ℝ) * δ ≤ ε / 2 := by
      have h1 : δ ≤ ε / (2 * (n + 1 : ℝ)) := min_le_left _ _
      have hnp : (0 : ℝ) < (n + 1 : ℝ) := by positivity
      calc (n + 1 : ℝ) * δ ≤ (n + 1 : ℝ) * (ε / (2 * (n + 1 : ℝ))) := by gcongr
        _ = ε / 2 := by field_simp [hnp.ne']
    have hη_le : η ≤ δ / 2 := min_le_left _ _
    have hδ_le_eps : δ ≤ ε / 2 := by
      have hnp : (1 : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
      nlinarith
    have hy'_diff1 : y i - y' i ≤ (n + 1 : ℝ) * δ := by
      dsimp [y']
      have : (n + 1 : ℝ) * δ * y i ≤ (n + 1 : ℝ) * δ * 1 :=
        mul_le_mul_of_nonneg_left hyi_le (by positivity)
      linarith
    have hy'_diff2 : y' i - y i ≤ δ := by
      dsimp [y']
      have : 0 ≤ (n + 1 : ℝ) * δ * y i := mul_nonneg (by positivity) (hy0 i)
      linarith
    have hq_lo' := hq_lo i; have hq_hi' := hq_hi i
    simp only [Pi.sub_apply, dyadicToRealVec_apply]
    constructor <;> linarith
  refine ⟨hgeom, hclos, fun hsemi ↦ ?_⟩
  have hrc_eq : realConvHull (openStdDyadicSimplex n) =
      realConvHull (stdDyadicSimplex n : Set (Fin n → DyadicRat)) := by
    have hClosed := isClosed_of_isPolytope (realConvHull_dyadicConvHull _ ▸
      hsemi.isDyadicPolytope_convHull.isPolytope_realConvHull)
    exact Set.Subset.antisymm (convexHull_mono (Set.image_mono hsub_std))
      (hclos ▸ closure_minimal (subset_convexHull ℝ _) hClosed)
  have h0_ext : dyadicToRealVec n 0 ∈
      (realConvHull (stdDyadicSimplex n : Set (Fin n → DyadicRat))).extremePoints ℝ := by
    rw [mem_extremePoints]
    refine ⟨subset_convexHull ℝ _ ⟨0, mem_stdDyadicSimplex_iff.mpr ⟨fun _ ↦ le_rfl, by simp⟩, rfl⟩,
      fun x hx y hy ⟨c₁, c₂, hc₁, hc₂, _, hcomb⟩ ↦ ?_⟩
    have hx0 := (hstd_bounds x hx).1; have hy0 := (hstd_bounds y hy).1
    constructor <;> ext i <;> have hi := congrFun hcomb i <;>
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_zero, Pi.zero_apply] at hi ⊢ <;>
      nlinarith [hx0 i, hy0 i]
  obtain ⟨w, hw_open, hw0⟩ := hsemi.extremePoints_subset (hrc_eq ▸ h0_ext)
  have hw_eq : w = 0 := dyadicToRealVec_injective n hw0
  have hpos := hw_open.1 ⟨0, hn⟩
  rw [hw_eq, Pi.zero_apply] at hpos
  exact lt_irrefl 0 hpos

end Papers.arxiv_2403_17028
