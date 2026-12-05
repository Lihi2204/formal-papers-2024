module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asaf Shapira, "A Generalization of
   Varnavides's Theorem", arXiv:2405.09402, https://arxiv.org/abs/2405.09402. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.NumberTheory.Bertrand

/-!
# Affine Sampling over Prime Fields, Sphere Slices, and Base Encoding

This file develops the algebraic, finite-field, second-moment, sphere-collinearity, Cramer-fiber,
and base-encoding machinery under standard Lean axioms for Asaf Shapira's paper
*"A Generalization of Varnavides's Theorem"* (`arXiv:2405.09402`).

## Main declarations

* `exists_bertrand_prime_mul`, `zmod_linear_eq_iff_int_of_mem_Icc`, `natCast_injOn_Icc`,
  `card_image_natCast_of_subset_Icc`, `card_zmod_solutions_eq_int_solutions`: Bertrand prime
  modulus lifting and lossless reduction of bounded integer linear equations to `ZMod p`.
* `evalAffine`, `sum_mul_evalAffine_eq_zero`, `affinePreimage`, `goodAffineFinset`: random affine
  functionals `x ↦ b₀ + ∑ i, b_{i+1} x_i` over `ZMod p`, preservation of invariant linear
  equations, and the set of good affine parameters.
* `card_evalAffine_eq`, `sum_card_affinePreimage`, `card_evalAffine_pair_eq`,
  `sum_sq_card_affinePreimage_sub_le`, `card_goodAffineFinset_ge_half`: uniform marginals,
  pairwise independence, second-moment variance bound, and Chebyshev concentration over `ZMod p`.
* `boxFinset`, `sphereSlice`, `exists_large_sphereSlice`: discrete cubes `[1, t]^d` and sphere
  slices `∑ x_i^2 = r` with pigeonhole size lower bound `t^d / (d t^2)`.
* `exists_two_by_two_minor_ne_zero_of_sphereSlice`, `affineIndependent_real_of_sphereSlice`,
  `card_affine_fiber_three_eq`, `card_affine_fiber_one_eq_one`, `card_affine_fiber_one_le_one`:
  nonvanishing integer `2 × 2` difference minors on sphere slices, real affine independence, and
  `ZMod p` Cramer fiber bounds in general dimension and in dimension `1`.
* `baseEncode`, `baseEncode_mem_Icc`, `baseEncode_injOn_boxFinset`,
  `sum_mul_baseEncode_eq_zero_iff`: carry-free base-`B` digit encoding and equivalence between
  encoded scalar linear equations and coordinatewise vector linear equations.

## Source correspondence

* Section 2.1, lines 284–304: prime modulus reduction, `1`-dimensional random affine sampling,
  Chebyshev concentration, and unique recovery of `(b₀, b₁)` from two distinct points.
* Section 2.2, lines 309–376: `d`-dimensional random affine sampling, pigeonhole sphere slice
  without three collinear points, carry-free base-`a t` digit encoding, and `n^{d-2}` affine fiber
  bound over prime fields.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2405_09402

/-! ### Bertrand prime modulus lifting -/

/-- For positive integers `C` and `n`, Bertrand's postulate yields a prime `p` satisfying
`C * n < p` and `p ≤ 2 * C * n`. -/
theorem exists_bertrand_prime_mul (C n : ℕ) (hC : 1 ≤ C) (hn : 1 ≤ n) :
    ∃ p : ℕ, Nat.Prime p ∧ C * n < p ∧ p ≤ 2 * C * n := by
  obtain ⟨p, hp, hlt, hle⟩ :=
    Nat.exists_prime_lt_and_le_two_mul (C * n) (Nat.mul_ne_zero (by omega) (by omega))
  exact ⟨p, hp, hlt, by lia⟩

/-- Over `ZMod p` with `(∑ i, |a i|) * n < p`, a homogeneous linear equation with integer
coefficients `a` on inputs `x i ∈ [1, n]` holds modulo `p` if and only if it holds over `ℤ`. -/
theorem zmod_linear_eq_iff_int_of_mem_Icc {k p n : ℕ} (a : Fin k → ℤ) {x : Fin k → ℕ}
    (hx : ∀ i, x i ∈ Finset.Icc 1 n) (hp : (∑ i : Fin k, (a i).natAbs) * n < p) :
    (∑ i : Fin k, (a i : ZMod p) * (x i : ZMod p) = 0) ↔
      ∑ i : Fin k, a i * (x i : ℤ) = 0 := by
  let s : ℤ := ∑ i : Fin k, a i * (x i : ℤ)
  have hcast : (∑ i : Fin k, (a i : ZMod p) * (x i : ZMod p)) = (s : ZMod p) := by simp [s]
  rw [hcast, ZMod.intCast_zmod_eq_zero_iff_dvd]
  refine ⟨fun hdvd ↦ ?_, fun hs ↦ by simp [s, hs]⟩
  by_contra hne
  have hle : (p : ℤ) ≤ s.natAbs := Int.le_of_dvd
    (Int.natCast_pos.mpr (Int.natAbs_pos.mpr hne)) (Int.dvd_natAbs.mpr hdvd)
  have hbound : s.natAbs ≤ (∑ i : Fin k, (a i).natAbs) * n := by
    have hterm : ∑ i : Fin k, |a i * (x i : ℤ)| ≤
        ∑ i : Fin k, ((a i).natAbs : ℤ) * (n : ℤ) := Finset.sum_le_sum fun i _ ↦ by
      rw [abs_mul, Int.abs_eq_natAbs, Nat.abs_cast]
      exact mul_le_mul_of_nonneg_left
        (by exact_mod_cast (Finset.mem_Icc.mp (hx i)).2) (Nat.cast_nonneg _)
    rw [← Finset.sum_mul] at hterm
    have htot : |s| ≤ (((∑ i : Fin k, (a i).natAbs) * n : ℕ) : ℤ) := by
      simpa [Nat.cast_mul, Nat.cast_sum] using (Finset.abs_sum_le_sum_abs _ _).trans hterm
    rw [Int.abs_eq_natAbs] at htot
    exact_mod_cast htot
  omega

/-- Natural-number casting into `ZMod p` is injective on `Finset.Icc 1 n` whenever `n < p`. -/
theorem natCast_injOn_Icc {p n : ℕ} (hp : n < p) :
    Set.InjOn (Nat.cast : ℕ → ZMod p) (Finset.Icc 1 n : Set ℕ) := by
  have : NeZero p := ⟨by omega⟩
  intro x hx y hy hxy
  have hx' := Finset.mem_Icc.mp hx
  have hy' := Finset.mem_Icc.mp hy
  have h1 : x % p = x := Nat.mod_eq_of_lt (by omega)
  have h2 : y % p = y := Nat.mod_eq_of_lt (by omega)
  simpa [ZMod.val_natCast, h1, h2] using congrArg ZMod.val hxy

/-- If `S ⊆ Finset.Icc 1 n` and `n < p`, casting `S` into `ZMod p` preserves cardinality. -/
theorem card_image_natCast_of_subset_Icc {p n : ℕ} {S : Finset ℕ}
    (hS : S ⊆ Finset.Icc 1 n) (hp : n < p) :
    #(S.image (Nat.cast : ℕ → ZMod p)) = #S :=
  Finset.card_image_of_injOn ((natCast_injOn_Icc hp).mono hS)

/-- If `S ⊆ Finset.Icc 1 n` and `(∑ i, |a i|) * n < p` with `n < p`, the `k`-tuples in
`(S.image Nat.cast)^k ⊆ (ZMod p)^k` solving `∑ i, a i * y i = 0` (and those with pairwise distinct
entries) have the exact same cardinalities as the corresponding integer solutions in `S^k`. -/
theorem card_zmod_solutions_eq_int_solutions {k p n : ℕ} (a : Fin k → ℤ) {S : Finset ℕ}
    (hS : S ⊆ Finset.Icc 1 n) (hnp : n < p) (hp : (∑ i : Fin k, (a i).natAbs) * n < p) :
    #((Fintype.piFinset fun _ : Fin k ↦ S.image (Nat.cast : ℕ → ZMod p)).filter
        fun y : Fin k → ZMod p ↦ ∑ i : Fin k, (a i : ZMod p) * y i = 0) =
      #((Fintype.piFinset fun _ : Fin k ↦ S).filter
        fun x : Fin k → ℕ ↦ ∑ i : Fin k, a i * (x i : ℤ) = 0) ∧
    #((Fintype.piFinset fun _ : Fin k ↦ S.image (Nat.cast : ℕ → ZMod p)).filter
        fun y : Fin k → ZMod p ↦ Function.Injective y ∧ ∑ i : Fin k, (a i : ZMod p) * y i = 0) =
      #((Fintype.piFinset fun _ : Fin k ↦ S).filter
        fun x : Fin k → ℕ ↦ Function.Injective x ∧ ∑ i : Fin k, a i * (x i : ℤ) = 0) := by
  have hinjS : Set.InjOn (Nat.cast : ℕ → ZMod p) (S : Set ℕ) := (natCast_injOn_Icc hnp).mono hS
  constructor <;> symm <;> refine Finset.card_bij (fun x _ i ↦ (x i : ZMod p)) ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_filter, Fintype.mem_piFinset] at hx ⊢
    exact ⟨fun i ↦ Finset.mem_image_of_mem _ (hx.1 i),
      (zmod_linear_eq_iff_int_of_mem_Icc a (fun i ↦ hS (hx.1 i)) hp).mpr hx.2⟩
  · intro x₁ hx₁ x₂ hx₂ hcast
    rw [Finset.mem_filter, Fintype.mem_piFinset] at hx₁ hx₂
    exact funext fun i ↦ hinjS (hx₁.1 i) (hx₂.1 i) (congrFun hcast i)
  · intro y hy
    rw [Finset.mem_filter, Fintype.mem_piFinset] at hy
    choose x hxmem hxeq using fun i ↦ Finset.mem_image.mp (hy.1 i)
    refine ⟨x, Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr hxmem, ?_⟩, funext hxeq⟩
    exact (zmod_linear_eq_iff_int_of_mem_Icc a (fun i ↦ hS (hxmem i)) hp).mp
      (by simpa [hxeq] using hy.2)
  · intro x hx
    rw [Finset.mem_filter, Fintype.mem_piFinset] at hx ⊢
    refine ⟨fun i ↦ Finset.mem_image_of_mem _ (hx.1 i),
      fun i j hij ↦ hx.2.1 (hinjS (hx.1 i) (hx.1 j) hij),
      (zmod_linear_eq_iff_int_of_mem_Icc a (fun i ↦ hS (hx.1 i)) hp).mpr hx.2.2⟩
  · intro x₁ hx₁ x₂ hx₂ hcast
    rw [Finset.mem_filter, Fintype.mem_piFinset] at hx₁ hx₂
    exact funext fun i ↦ hinjS (hx₁.1 i) (hx₂.1 i) (congrFun hcast i)
  · intro y hy
    rw [Finset.mem_filter, Fintype.mem_piFinset] at hy
    choose x hxmem hxeq using fun i ↦ Finset.mem_image.mp (hy.1 i)
    refine ⟨x, Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr hxmem, ?_, ?_⟩, funext hxeq⟩
    · intro i j hij
      exact hy.2.1 (by rw [← hxeq i, ← hxeq j, hij])
    · exact (zmod_linear_eq_iff_int_of_mem_Icc a (fun i ↦ hS (hxmem i)) hp).mp
        (by simpa [hxeq] using hy.2.2)

/-! ### Random affine functionals and Chebyshev concentration over `ZMod p` -/

/-- Evaluation of the affine functional `f_b(x) = b 0 + ∑ i, b i.succ * x i` over `ZMod p` at an
integer-coordinate vector `x : Fin d → ℕ`. -/
def evalAffine {p d : ℕ} (b : Fin (d + 1) → ZMod p) (x : Fin d → ℕ) : ZMod p :=
  b 0 + ∑ i : Fin d, b i.succ * (x i : ZMod p)

/-- Unfolding identity for `evalAffine`. -/
theorem evalAffine_def {p d : ℕ} (b : Fin (d + 1) → ZMod p) (x : Fin d → ℕ) :
    evalAffine b x = b 0 + ∑ i : Fin d, b i.succ * (x i : ZMod p) :=
  rfl

/-- Evaluation formula for `evalAffine`. -/
@[simp, grind =]
theorem evalAffine_apply {p d : ℕ} (b : Fin (d + 1) → ZMod p) (x : Fin d → ℕ) :
    evalAffine b x = b 0 + ∑ i : Fin d, b i.succ * (x i : ZMod p) :=
  rfl

/-- Any affine functional over `ZMod p` maps a coordinatewise solution of an invariant linear
equation (`∑ j, a j = 0`) to a solution of the same linear equation in `ZMod p`. -/
theorem sum_mul_evalAffine_eq_zero {p d k : ℕ} {a : Fin k → ℤ} (ha : ∑ j : Fin k, a j = 0)
    {x : Fin k → Fin d → ℕ} (hx : ∀ i : Fin d, ∑ j : Fin k, a j * (x j i : ℤ) = 0)
    (b : Fin (d + 1) → ZMod p) :
    ∑ j : Fin k, (a j : ZMod p) * evalAffine b (x j) = 0 := by
  have ha' : ∑ j : Fin k, (a j : ZMod p) = 0 := by
    simpa using congrArg (Int.cast : ℤ → ZMod p) ha
  have hx' : ∀ i : Fin d, ∑ j : Fin k, (a j : ZMod p) * (x j i : ZMod p) = 0 := fun i ↦ by
    simpa using congrArg (Int.cast : ℤ → ZMod p) (hx i)
  calc
    ∑ j : Fin k, (a j : ZMod p) * evalAffine b (x j)
        = ∑ j : Fin k, (a j : ZMod p) * b 0 +
            ∑ j : Fin k, ∑ i : Fin d, (a j : ZMod p) * (b i.succ * (x j i : ZMod p)) := by
          simp [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
    _ = (∑ j : Fin k, (a j : ZMod p)) * b 0 +
          ∑ i : Fin d, b i.succ * ∑ j : Fin k, (a j : ZMod p) * (x j i : ZMod p) := by
          rw [← Finset.sum_mul, Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
    _ = 0 := by simp [ha', hx']

/-- The subset `{x ∈ X : f_b(x) ∈ S}` of points in `X` mapped into `S` by `evalAffine b`. -/
def affinePreimage {p d : ℕ} (S : Finset (ZMod p)) (X : Finset (Fin d → ℕ))
    (b : Fin (d + 1) → ZMod p) : Finset (Fin d → ℕ) :=
  X.filter fun x ↦ evalAffine b x ∈ S

/-- Unfolding identity for `affinePreimage`. -/
theorem affinePreimage_def {p d : ℕ} (S : Finset (ZMod p)) (X : Finset (Fin d → ℕ))
    (b : Fin (d + 1) → ZMod p) :
    affinePreimage S X b = X.filter fun x ↦ evalAffine b x ∈ S :=
  rfl

/-- Membership characterization for `affinePreimage`. -/
@[simp, grind =]
theorem mem_affinePreimage {p d : ℕ} {S : Finset (ZMod p)} {X : Finset (Fin d → ℕ)}
    {b : Fin (d + 1) → ZMod p} {x : Fin d → ℕ} :
    x ∈ affinePreimage S X b ↔ x ∈ X ∧ evalAffine b x ∈ S :=
  Finset.mem_filter

/-- The subset of good affine parameter vectors `b ∈ (ZMod p)^{d+1}` satisfying
`(ε / 2) * #X ≤ #(affinePreimage S X b)`. -/
noncomputable def goodAffineFinset {p d : ℕ} [NeZero p] (S : Finset (ZMod p))
    (X : Finset (Fin d → ℕ)) (ε : ℝ) : Finset (Fin (d + 1) → ZMod p) :=
  @Finset.filter _ (fun b ↦ (ε / 2) * (#X : ℝ) ≤ (#(affinePreimage S X b) : ℝ))
    (Classical.decPred _) Finset.univ

/-- Membership characterization for `goodAffineFinset`. -/
@[simp, grind =]
theorem mem_goodAffineFinset {p d : ℕ} [NeZero p] {S : Finset (ZMod p)}
    {X : Finset (Fin d → ℕ)} {ε : ℝ} {b : Fin (d + 1) → ZMod p} :
    b ∈ goodAffineFinset S X ε ↔ (ε / 2) * (#X : ℝ) ≤ (#(affinePreimage S X b) : ℝ) := by
  simp [goodAffineFinset]

/-- Uniform marginal distribution of `evalAffine b x`: for every `x : Fin d → ℕ` and `z : ZMod p`,
exactly `p ^ d` parameter vectors `b : Fin (d + 1) → ZMod p` satisfy `evalAffine b x = z`. -/
theorem card_evalAffine_eq {p d : ℕ} [NeZero p] (x : Fin d → ℕ) (z : ZMod p) :
    #(Finset.univ.filter fun b : Fin (d + 1) → ZMod p ↦ evalAffine b x = z) = p ^ d := by
  have hcard : #(Finset.univ : Finset (Fin d → ZMod p)) = p ^ d := by simp [ZMod.card]
  rw [← hcard]
  refine Finset.card_bij (fun b _ i ↦ b i.succ) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
  · intro b₁ hb₁ b₂ hb₂ htail
    rw [Finset.mem_filter] at hb₁ hb₂
    have hsum : ∑ i : Fin d, b₁ i.succ * (x i : ZMod p) =
        ∑ i : Fin d, b₂ i.succ * (x i : ZMod p) :=
      Finset.sum_congr rfl fun i _ ↦ by rw [congrFun htail i]
    have hb0 : b₁ 0 = b₂ 0 := by
      have h1 := hb₁.2; have h2 := hb₂.2
      rw [evalAffine_def] at h1 h2
      linear_combination h1 - h2 - hsum
    exact funext (Fin.cases hb0 (fun i ↦ congrFun htail i))
  · intro c _
    refine ⟨Fin.cases (z - ∑ i : Fin d, c i * (x i : ZMod p)) c, ?_, by ext i; simp⟩
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, by simp⟩

/-- For every `x : Fin d → ℕ` and `S : Finset (ZMod p)`, the number of `b` with
`evalAffine b x ∈ S` equals `p ^ d * #S`. -/
theorem card_evalAffine_mem {p d : ℕ} [NeZero p] (S : Finset (ZMod p)) (x : Fin d → ℕ) :
    #(Finset.univ.filter fun b : Fin (d + 1) → ZMod p ↦ evalAffine b x ∈ S) = p ^ d * #S := by
  have hdisj : (S : Set (ZMod p)).PairwiseDisjoint
      (fun z ↦ Finset.univ.filter fun b : Fin (d + 1) → ZMod p ↦ evalAffine b x = z) :=
    fun z₁ _ z₂ _ hne ↦ Finset.disjoint_left.mpr fun b hb₁ hb₂ ↦ by
      rw [Finset.mem_filter] at hb₁ hb₂
      exact hne (hb₁.2.symm.trans hb₂.2)
  have hbi : (Finset.univ.filter fun b : Fin (d + 1) → ZMod p ↦ evalAffine b x ∈ S) =
      S.biUnion fun z ↦ Finset.univ.filter fun b ↦ evalAffine b x = z := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, exists_eq_right']
  rw [hbi, Finset.card_biUnion hdisj,
    Finset.sum_congr rfl fun z _ ↦ card_evalAffine_eq x z, Finset.sum_const, smul_eq_mul, mul_comm]

/-- First-moment identity: the sum of `#(affinePreimage S X b)` over all `b ∈ (ZMod p)^{d+1}`
equals `p ^ d * #S * #X`. -/
theorem sum_card_affinePreimage {p d : ℕ} [NeZero p] (S : Finset (ZMod p))
    (X : Finset (Fin d → ℕ)) :
    ∑ b : Fin (d + 1) → ZMod p, #(affinePreimage S X b) = p ^ d * #S * #X := by
  calc
    ∑ b : Fin (d + 1) → ZMod p, #(affinePreimage S X b)
        = ∑ b : Fin (d + 1) → ZMod p, ∑ x ∈ X, if evalAffine b x ∈ S then 1 else 0 :=
          Finset.sum_congr rfl fun b _ ↦ by rw [affinePreimage_def, Finset.card_filter]
    _ = ∑ x ∈ X, ∑ b : Fin (d + 1) → ZMod p, if evalAffine b x ∈ S then 1 else 0 :=
          Finset.sum_comm
    _ = ∑ x ∈ X, #(Finset.univ.filter fun b : Fin (d + 1) → ZMod p ↦ evalAffine b x ∈ S) :=
          Finset.sum_congr rfl fun x _ ↦ by rw [Finset.card_filter]
    _ = p ^ d * #S * #X := by
          rw [Finset.sum_congr rfl fun x _ ↦ card_evalAffine_mem S x, Finset.sum_const, smul_eq_mul]
          ring

/-- Two distinct vectors `x ≠ y` in `[1, t]^d` with `t ≤ p` differ modulo `p` in at least one
coordinate. -/
theorem exists_coord_natCast_ne_of_mem_Icc {p d t : ℕ} (htp : t ≤ p) {x y : Fin d → ℕ}
    (hx : ∀ i, x i ∈ Finset.Icc 1 t) (hy : ∀ i, y i ∈ Finset.Icc 1 t) (hne : x ≠ y) :
    ∃ i₀ : Fin d, (x i₀ : ZMod p) ≠ (y i₀ : ZMod p) := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hne
  have hxi := Finset.mem_Icc.mp (hx i₀)
  have hyi := Finset.mem_Icc.mp (hy i₀)
  refine ⟨i₀, fun hcast ↦ hi₀ ?_⟩
  let diff : ℤ := (x i₀ : ℤ) - (y i₀ : ℤ)
  have hdiff : (diff : ZMod p) = 0 := by simpa [diff, sub_eq_zero] using hcast
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hdiff
  by_contra hne_coord
  have hpos : 0 < diff.natAbs := Int.natAbs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast hne_coord))
  have hle : (p : ℤ) ≤ diff.natAbs :=
    Int.le_of_dvd (Int.natCast_pos.mpr hpos) (Int.dvd_natAbs.mpr hdiff)
  omega

private lemma evalAffine_sub_evalAffine {p d : ℕ} (b : Fin (d + 1) → ZMod p) (x y : Fin d → ℕ) :
    evalAffine b x - evalAffine b y =
      ∑ i : Fin d, b i.succ * ((x i : ZMod p) - (y i : ZMod p)) := by
  rw [evalAffine_def, evalAffine_def, add_sub_add_left_eq_sub]
  simp [← Finset.sum_sub_distrib, mul_sub]

/-- Pairwise independence of `evalAffine` over a prime field `ZMod p`: for any `x, y : Fin d → ℕ`
that differ modulo `p` in at least one coordinate and any `z₁, z₂ : ZMod p`, exactly `p ^ (d - 1)`
parameter vectors `b` satisfy `evalAffine b x = z₁` and `evalAffine b y = z₂`. -/
theorem card_evalAffine_pair_eq_of_coord_ne {p d : ℕ} [Fact (Nat.Prime p)] {x y : Fin d → ℕ}
    (hxy : ∃ i₀ : Fin d, (x i₀ : ZMod p) ≠ (y i₀ : ZMod p)) (z₁ z₂ : ZMod p) :
    #(Finset.univ.filter fun b : Fin (d + 1) → ZMod p ↦
        evalAffine b x = z₁ ∧ evalAffine b y = z₂) = p ^ (d - 1) := by
  obtain ⟨i₀, hi₀⟩ := hxy
  have hdiff_ne : (x i₀ : ZMod p) - (y i₀ : ZMod p) ≠ 0 := sub_ne_zero.mpr hi₀
  let T := {i : Fin d // i ≠ i₀}
  have hcardT : Fintype.card (T → ZMod p) = p ^ (d - 1) := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_subtype_compl, Fintype.card_fin,
      Fintype.card_unique]
  rw [← hcardT, ← Finset.card_univ]
  refine Finset.card_bij (fun b _ (i : T) ↦ b i.1.succ) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
  · intro b₁ hb₁ b₂ hb₂ hrest
    rw [Finset.mem_filter] at hb₁ hb₂
    have hrest_eq : ∀ i : Fin d, i ≠ i₀ → b₁ i.succ = b₂ i.succ :=
      fun i hi ↦ congrFun hrest ⟨i, hi⟩
    have hsub₁ : ∑ i : Fin d, b₁ i.succ * ((x i : ZMod p) - (y i : ZMod p)) = z₁ - z₂ := by
      rw [← evalAffine_sub_evalAffine, hb₁.2.1, hb₁.2.2]
    have hsub₂ : ∑ i : Fin d, b₂ i.succ * ((x i : ZMod p) - (y i : ZMod p)) = z₁ - z₂ := by
      rw [← evalAffine_sub_evalAffine, hb₂.2.1, hb₂.2.2]
    have herase : ∑ i ∈ Finset.univ.erase i₀, b₁ i.succ * ((x i : ZMod p) - (y i : ZMod p)) =
        ∑ i ∈ Finset.univ.erase i₀, b₂ i.succ * ((x i : ZMod p) - (y i : ZMod p)) :=
      Finset.sum_congr rfl fun i hi ↦ by rw [hrest_eq i (Finset.ne_of_mem_erase hi)]
    have hbi₀ : b₁ i₀.succ = b₂ i₀.succ := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at hsub₁ hsub₂
      have hmul : (b₁ i₀.succ - b₂ i₀.succ) * ((x i₀ : ZMod p) - (y i₀ : ZMod p)) = 0 := by
        linear_combination hsub₁ - hsub₂ - herase
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hdiff_ne)
    have htail : ∀ i : Fin d, b₁ i.succ = b₂ i.succ := fun i ↦
      if hi : i = i₀ then hi ▸ hbi₀ else hrest_eq i hi
    have hb0 : b₁ 0 = b₂ 0 := by
      have h1 := hb₁.2.1; have h2 := hb₂.2.1
      rw [evalAffine_def] at h1 h2
      have hsum : ∑ i : Fin d, b₁ i.succ * (x i : ZMod p) =
          ∑ i : Fin d, b₂ i.succ * (x i : ZMod p) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [htail i]
      linear_combination h1 - h2 - hsum
    exact funext (Fin.cases hb0 htail)
  · intro c _
    classical
    let restSum : ZMod p :=
      ∑ i ∈ Finset.univ.erase i₀,
        (if hi : i = i₀ then 0 else c ⟨i, hi⟩) * ((x i : ZMod p) - (y i : ZMod p))
    let bi₀ : ZMod p := (z₁ - z₂ - restSum) * ((x i₀ : ZMod p) - (y i₀ : ZMod p))⁻¹
    let tail : Fin d → ZMod p := fun i ↦ if hi : i = i₀ then bi₀ else c ⟨i, hi⟩
    let b0 : ZMod p := z₁ - ∑ i : Fin d, tail i * (x i : ZMod p)
    let b : Fin (d + 1) → ZMod p := Fin.cases b0 tail
    refine ⟨b, ?_, by ext ⟨i, hi⟩; simp [b, tail, hi]⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, by simp [b, b0], ?_⟩
    have hrestSum : ∑ i ∈ Finset.univ.erase i₀,
        tail i * ((x i : ZMod p) - (y i : ZMod p)) = restSum :=
      Finset.sum_congr rfl fun i hi ↦ by simp [tail, Finset.ne_of_mem_erase hi]
    have hdiff_sum : ∑ i : Fin d, tail i * ((x i : ZMod p) - (y i : ZMod p)) = z₁ - z₂ := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hrestSum]
      have hbi₀_eq : tail i₀ = bi₀ := by simp [tail]
      rw [hbi₀_eq]
      dsimp [bi₀]
      rw [mul_assoc, inv_mul_cancel₀ hdiff_ne, mul_one]
      ring
    have hsplit : ∑ i : Fin d, tail i * (x i : ZMod p) -
        ∑ i : Fin d, tail i * (y i : ZMod p) = z₁ - z₂ := by
      simpa [← Finset.sum_sub_distrib, mul_sub] using hdiff_sum
    simp only [b, b0, evalAffine_apply, Fin.cases_zero, Fin.cases_succ]
    linear_combination -hsplit

/-- Pairwise independence of `evalAffine` on distinct points `x ≠ y` in `[1, t]^d` with `t ≤ p`. -/
theorem card_evalAffine_pair_eq {p d t : ℕ} [Fact (Nat.Prime p)] (htp : t ≤ p)
    {x y : Fin d → ℕ} (hx : ∀ i, x i ∈ Finset.Icc 1 t) (hy : ∀ i, y i ∈ Finset.Icc 1 t)
    (hne : x ≠ y) (z₁ z₂ : ZMod p) :
    #(Finset.univ.filter fun b : Fin (d + 1) → ZMod p ↦
        evalAffine b x = z₁ ∧ evalAffine b y = z₂) = p ^ (d - 1) :=
  card_evalAffine_pair_eq_of_coord_ne (exists_coord_natCast_ne_of_mem_Icc htp hx hy hne) z₁ z₂

/-- For distinct `x ≠ y` in `[1, t]^d` with `t ≤ p`, the number of `b` such that both
`evalAffine b x ∈ S` and `evalAffine b y ∈ S` equals `p ^ (d - 1) * #S ^ 2`. -/
theorem card_evalAffine_pair_mem {p d t : ℕ} [Fact (Nat.Prime p)] (htp : t ≤ p)
    (S : Finset (ZMod p)) {x y : Fin d → ℕ} (hx : ∀ i, x i ∈ Finset.Icc 1 t)
    (hy : ∀ i, y i ∈ Finset.Icc 1 t) (hne : x ≠ y) :
    #(Finset.univ.filter fun b : Fin (d + 1) → ZMod p ↦
        evalAffine b x ∈ S ∧ evalAffine b y ∈ S) = p ^ (d - 1) * #S ^ 2 := by
  have hdisj : ((S ×ˢ S : Finset (ZMod p × ZMod p)) : Set (ZMod p × ZMod p)).PairwiseDisjoint
      (fun z ↦ Finset.univ.filter fun b : Fin (d + 1) → ZMod p ↦
        evalAffine b x = z.1 ∧ evalAffine b y = z.2) :=
    fun z₁ _ z₂ _ hne_z ↦ Finset.disjoint_left.mpr fun b hb₁ hb₂ ↦ by
      rw [Finset.mem_filter] at hb₁ hb₂
      exact hne_z (Prod.ext (hb₁.2.1.symm.trans hb₂.2.1) (hb₁.2.2.symm.trans hb₂.2.2))
  have hbi : (Finset.univ.filter fun b : Fin (d + 1) → ZMod p ↦
        evalAffine b x ∈ S ∧ evalAffine b y ∈ S) =
      (S ×ˢ S).biUnion fun z ↦ Finset.univ.filter fun b ↦
        evalAffine b x = z.1 ∧ evalAffine b y = z.2 := by
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_product, Prod.exists]
    exact ⟨fun ⟨hxS, hyS⟩ ↦ ⟨_, _, ⟨hxS, hyS⟩, rfl, rfl⟩,
      fun ⟨_, _, ⟨hz₁, hz₂⟩, rfl, rfl⟩ ↦ ⟨hz₁, hz₂⟩⟩
  rw [hbi, Finset.card_biUnion hdisj,
    Finset.sum_congr rfl fun z _ ↦ card_evalAffine_pair_eq htp hx hy hne z.1 z.2,
    Finset.sum_const, Finset.card_product, smul_eq_mul]
  ring

/-- Second-moment variance inequality over `ZMod p`: for `X ⊆ [1, t]^d` with `1 ≤ d` and `t ≤ p`,
the sum of squared deviations of `#(affinePreimage S X b)` from its mean `(#S / p) * #X` is at
most `p ^ (d + 1) * (#S / p) * #X`. -/
theorem sum_sq_card_affinePreimage_sub_le {p d t : ℕ} [Fact (Nat.Prime p)] (hd : 1 ≤ d)
    (htp : t ≤ p) (S : Finset (ZMod p)) {X : Finset (Fin d → ℕ)}
    (hX : ∀ x ∈ X, ∀ i, x i ∈ Finset.Icc 1 t) :
    ∑ b : Fin (d + 1) → ZMod p,
        ((#(affinePreimage S X b) : ℝ) - ((#S : ℝ) / p) * (#X : ℝ)) ^ 2 ≤
      (p : ℝ) ^ (d + 1) * ((#S : ℝ) / p) * (#X : ℝ) := by
  have hp_ne : (p : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Fact.out : Nat.Prime p).pos).ne'
  have hsecond_nat : ∑ b : Fin (d + 1) → ZMod p, #(affinePreimage S X b) ^ 2 =
      p ^ d * #S * #X + p ^ (d - 1) * #S ^ 2 * (#X * (#X - 1)) := by
    classical
    have hsq_b : ∀ b : Fin (d + 1) → ZMod p, #(affinePreimage S X b) ^ 2 =
        ∑ x ∈ X, ∑ y ∈ X, if evalAffine b x ∈ S ∧ evalAffine b y ∈ S then 1 else 0 := fun b ↦ by
      rw [sq, ← Finset.card_product]
      have hprod : affinePreimage S X b ×ˢ affinePreimage S X b =
          (X ×ˢ X).filter fun xy ↦ evalAffine b xy.1 ∈ S ∧ evalAffine b xy.2 ∈ S := by
        ext ⟨x, y⟩; simp only [Finset.mem_product, mem_affinePreimage, Finset.mem_filter]; tauto
      rw [hprod, Finset.card_filter, Finset.sum_product]
    calc
      ∑ b : Fin (d + 1) → ZMod p, #(affinePreimage S X b) ^ 2
          = ∑ b : Fin (d + 1) → ZMod p, ∑ x ∈ X, ∑ y ∈ X,
              if evalAffine b x ∈ S ∧ evalAffine b y ∈ S then 1 else 0 :=
            Finset.sum_congr rfl fun b _ ↦ hsq_b b
      _ = ∑ x ∈ X, ∑ y ∈ X,
            #(Finset.univ.filter fun b : Fin (d + 1) → ZMod p ↦
              evalAffine b x ∈ S ∧ evalAffine b y ∈ S) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun y _ ↦ (Finset.card_filter _ _).symm
      _ = ∑ x ∈ X, (p ^ d * #S + (#X - 1) * (p ^ (d - 1) * #S ^ 2)) := by
            refine Finset.sum_congr rfl fun x hx ↦ ?_
            rw [← Finset.add_sum_erase _ _ hx]
            congr 1
            · have hdiag : (Finset.univ.filter fun b : Fin (d + 1) → ZMod p ↦
                  evalAffine b x ∈ S ∧ evalAffine b x ∈ S) =
                  Finset.univ.filter fun b ↦ evalAffine b x ∈ S := by
                ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_self]
              rw [hdiag, card_evalAffine_mem]
            · rw [Finset.sum_congr rfl fun y hy ↦ card_evalAffine_pair_mem htp S (hX x hx)
                  (hX y (Finset.mem_of_mem_erase hy)) (Finset.ne_of_mem_erase hy).symm,
                Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hx]
      _ = p ^ d * #S * #X + p ^ (d - 1) * #S ^ 2 * (#X * (#X - 1)) := by
            rw [Finset.sum_const, smul_eq_mul]; ring
  have hsecond_le_nat : ∑ b : Fin (d + 1) → ZMod p, #(affinePreimage S X b) ^ 2 ≤
      p ^ d * #S * #X + p ^ (d - 1) * #S ^ 2 * #X ^ 2 := by
    rw [hsecond_nat]
    exact Nat.add_le_add_left
      (Nat.mul_le_mul_left _ (by rw [sq]; exact Nat.mul_le_mul_left #X (Nat.sub_le #X 1))) _
  have hsecond_le : ∑ b : Fin (d + 1) → ZMod p, ((#(affinePreimage S X b) : ℝ) ^ 2) ≤
      (p : ℝ) ^ d * (#S : ℝ) * (#X : ℝ) + (p : ℝ) ^ (d - 1) * (#S : ℝ) ^ 2 * (#X : ℝ) ^ 2 := by
    exact_mod_cast hsecond_le_nat
  have hfirst : ∑ b : Fin (d + 1) → ZMod p, (#(affinePreimage S X b) : ℝ) =
      (p : ℝ) ^ d * (#S : ℝ) * (#X : ℝ) := by exact_mod_cast sum_card_affinePreimage S X
  have huniv : (#(Finset.univ : Finset (Fin (d + 1) → ZMod p)) : ℝ) = (p : ℝ) ^ (d + 1) := by
    simp [ZMod.card]
  let μ : ℝ := ((#S : ℝ) / p) * (#X : ℝ)
  have hexpand : ∑ b : Fin (d + 1) → ZMod p, ((#(affinePreimage S X b) : ℝ) - μ) ^ 2 =
      (∑ b : Fin (d + 1) → ZMod p, ((#(affinePreimage S X b) : ℝ) ^ 2)) -
        2 * μ * (∑ b : Fin (d + 1) → ZMod p, (#(affinePreimage S X b) : ℝ)) +
        (p : ℝ) ^ (d + 1) * μ ^ 2 := by
    have hlin : ∀ b : Fin (d + 1) → ZMod p, ((#(affinePreimage S X b) : ℝ) - μ) ^ 2 =
        (#(affinePreimage S X b) : ℝ) ^ 2 - 2 * μ * (#(affinePreimage S X b) : ℝ) + μ ^ 2 :=
      fun _ ↦ by ring
    simp_rw [hlin, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, nsmul_eq_mul, huniv]
  rw [hexpand, hfirst]
  have hp_pow : (p : ℝ) ^ d = (p : ℝ) ^ (d - 1) * p := by
    rw [← pow_succ, Nat.sub_add_cancel hd]
  have hp_pow1 : (p : ℝ) ^ (d + 1) = (p : ℝ) ^ d * p := pow_succ (p : ℝ) d
  have hcancel : (p : ℝ) ^ (d - 1) * (#S : ℝ) ^ 2 * (#X : ℝ) ^ 2 -
      2 * μ * ((p : ℝ) ^ d * (#S : ℝ) * (#X : ℝ)) + (p : ℝ) ^ (d + 1) * μ ^ 2 = 0 := by
    dsimp [μ]; rw [hp_pow1, hp_pow]; field_simp [hp_ne]; ring
  have hrhs : (p : ℝ) ^ (d + 1) * ((#S : ℝ) / p) * (#X : ℝ) =
      (p : ℝ) ^ d * (#S : ℝ) * (#X : ℝ) := by rw [hp_pow1]; field_simp [hp_ne]
  linarith

/-- Chebyshev concentration over `ZMod p`: if `1 ≤ d`, `X ⊆ [1, t]^d` with `t ≤ p`, `0 < ε`,
`ε * p ≤ #S`, and `8 / ε ≤ #X`, then at least half of all `b ∈ (ZMod p)^{d+1}` belong to
`goodAffineFinset S X ε`. -/
theorem card_goodAffineFinset_ge_half {p d t : ℕ} [Fact (Nat.Prime p)] (hd : 1 ≤ d)
    (htp : t ≤ p) {S : Finset (ZMod p)} {X : Finset (Fin d → ℕ)}
    (hX : ∀ x ∈ X, ∀ i, x i ∈ Finset.Icc 1 t) {ε : ℝ} (hε : 0 < ε)
    (hS : ε * (p : ℝ) ≤ (#S : ℝ)) (hXcard : 8 / ε ≤ (#X : ℝ)) :
    ((p : ℝ) ^ (d + 1)) / 2 ≤ (#(goodAffineFinset S X ε) : ℝ) ∧
      p ^ (d + 1) ≤ 2 * #(goodAffineFinset S X ε) := by
  classical
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (Fact.out : Nat.Prime p).pos
  have hX_pos : (0 : ℝ) < (#X : ℝ) := lt_of_lt_of_le (div_pos (by positivity) hε) hXcard
  have hμ_ge : ε * (#X : ℝ) ≤ ((#S : ℝ) / p) * (#X : ℝ) :=
    mul_le_mul_of_nonneg_right ((le_div_iff₀ hp_pos).mpr hS) hX_pos.le
  let μ : ℝ := ((#S : ℝ) / p) * (#X : ℝ)
  have hμ_pos : 0 < μ := mul_pos (div_pos (lt_of_lt_of_le (mul_pos hε hp_pos) hS) hp_pos) hX_pos
  let bad : Finset (Fin (d + 1) → ZMod p) := Finset.univ \ goodAffineFinset S X ε
  have hbad_term : ∀ b ∈ bad, (μ / 2) ^ 2 ≤ ((#(affinePreimage S X b) : ℝ) - μ) ^ 2 := by
    intro b hb
    rw [Finset.mem_sdiff, mem_goodAffineFinset, not_le] at hb
    have hdiff : μ / 2 ≤ μ - (#(affinePreimage S X b) : ℝ) := by linarith [hb.2, hμ_ge]
    have hsq : (μ / 2) ^ 2 ≤ (μ - (#(affinePreimage S X b) : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hdiff 2
    have hsymm : (μ - (#(affinePreimage S X b) : ℝ)) ^ 2 =
        ((#(affinePreimage S X b) : ℝ) - μ) ^ 2 := by ring
    exact hsymm ▸ hsq
  have hsum_bad : (#bad : ℝ) * (μ / 2) ^ 2 ≤
      ∑ b : Fin (d + 1) → ZMod p, ((#(affinePreimage S X b) : ℝ) - μ) ^ 2 := by
    calc
      (#bad : ℝ) * (μ / 2) ^ 2 = ∑ _b ∈ bad, (μ / 2) ^ 2 := by simp
      _ ≤ ∑ b ∈ bad, ((#(affinePreimage S X b) : ℝ) - μ) ^ 2 := Finset.sum_le_sum hbad_term
      _ ≤ ∑ b : Fin (d + 1) → ZMod p, ((#(affinePreimage S X b) : ℝ) - μ) ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
  have hvar : ∑ b : Fin (d + 1) → ZMod p, ((#(affinePreimage S X b) : ℝ) - μ) ^ 2 ≤
      (p : ℝ) ^ (d + 1) * μ := by
    simpa only [μ, mul_assoc] using sum_sq_card_affinePreimage_sub_le hd htp S hX
  have h8 : 8 ≤ μ := by linarith [(div_le_iff₀' hε).mp hXcard, hμ_ge]
  have hbad_le : (#bad : ℝ) ≤ ((p : ℝ) ^ (d + 1)) / 2 := by
    have h1 : (#bad : ℝ) * (μ ^ 2 / 4) ≤ (p : ℝ) ^ (d + 1) * μ := by
      have heq : (μ / 2) ^ 2 = μ ^ 2 / 4 := by ring
      exact (heq ▸ hsum_bad).trans hvar
    have h2 : (#bad : ℝ) * μ ≤ 4 * (p : ℝ) ^ (d + 1) := by nlinarith [hμ_pos]
    have h3 : (#bad : ℝ) * 8 ≤ (#bad : ℝ) * μ :=
      mul_le_mul_of_nonneg_left h8 (Nat.cast_nonneg _)
    linarith
  have hpart : (#bad : ℝ) + (#(goodAffineFinset S X ε) : ℝ) = (p : ℝ) ^ (d + 1) := by
    have hcard_add : #bad + #(goodAffineFinset S X ε) = p ^ (d + 1) := by
      dsimp [bad]
      rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _)]
      simp [ZMod.card]
    exact_mod_cast hcard_add
  have hhalf_real : ((p : ℝ) ^ (d + 1)) / 2 ≤ (#(goodAffineFinset S X ε) : ℝ) := by linarith
  refine ⟨hhalf_real, ?_⟩
  have htwo_real : ((p ^ (d + 1) : ℕ) : ℝ) ≤ ((2 * #(goodAffineFinset S X ε) : ℕ) : ℝ) := by
    push_cast; linarith
  exact_mod_cast htwo_real

/-! ### Sphere slices without three collinear points and Cramer fiber bounds -/

/-- The discrete cube `[1, t]^d` represented as a finite set of `Fin d → ℕ` tuples. -/
def boxFinset (d t : ℕ) : Finset (Fin d → ℕ) :=
  Fintype.piFinset fun _ : Fin d ↦ Finset.Icc 1 t

/-- Unfolding identity for `boxFinset`. -/
theorem boxFinset_def (d t : ℕ) :
    boxFinset d t = Fintype.piFinset fun _ : Fin d ↦ Finset.Icc 1 t :=
  rfl

/-- Membership characterization for `boxFinset`. -/
@[simp, grind =]
theorem mem_boxFinset {d t : ℕ} {x : Fin d → ℕ} :
    x ∈ boxFinset d t ↔ ∀ i : Fin d, x i ∈ Finset.Icc 1 t :=
  Fintype.mem_piFinset

/-- The discrete cube `boxFinset d t` has cardinality `t ^ d`. -/
@[simp]
theorem card_boxFinset (d t : ℕ) : #(boxFinset d t) = t ^ d := by
  simp [boxFinset_def]

/-- The discrete sphere slice `{x ∈ [1, t]^d : ∑ i, (x i)^2 = r}`. -/
def sphereSlice (d t r : ℕ) : Finset (Fin d → ℕ) :=
  (boxFinset d t).filter fun x ↦ ∑ i : Fin d, (x i) ^ 2 = r

/-- Unfolding identity for `sphereSlice`. -/
theorem sphereSlice_def (d t r : ℕ) :
    sphereSlice d t r = (boxFinset d t).filter fun x ↦ ∑ i : Fin d, (x i) ^ 2 = r :=
  rfl

/-- Membership characterization for `sphereSlice`. -/
@[simp, grind =]
theorem mem_sphereSlice {d t r : ℕ} {x : Fin d → ℕ} :
    x ∈ sphereSlice d t r ↔ x ∈ boxFinset d t ∧ ∑ i : Fin d, (x i) ^ 2 = r :=
  Finset.mem_filter

/-- Every `sphereSlice d t r` is contained in `boxFinset d t`. -/
theorem sphereSlice_subset_boxFinset (d t r : ℕ) : sphereSlice d t r ⊆ boxFinset d t :=
  Finset.filter_subset _ _

/-- For `1 ≤ d` and `x ∈ boxFinset d t`, the squared norm `∑ i, (x i)^2` lies in
`Finset.Icc 1 (d * t ^ 2)`. -/
theorem sum_sq_mem_Icc_of_mem_boxFinset {d t : ℕ} (hd : 1 ≤ d) {x : Fin d → ℕ}
    (hx : x ∈ boxFinset d t) :
    ∑ i : Fin d, (x i) ^ 2 ∈ Finset.Icc 1 (d * t ^ 2) := by
  rw [mem_boxFinset] at hx
  rw [Finset.mem_Icc]
  refine ⟨?_, ?_⟩
  · let i₀ : Fin d := ⟨0, hd⟩
    have h1 : 1 ≤ (x i₀) ^ 2 := by have := (Finset.mem_Icc.mp (hx i₀)).1; nlinarith
    exact h1.trans (Finset.single_le_sum (f := fun i : Fin d ↦ (x i) ^ 2)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₀))
  · calc
      ∑ i : Fin d, (x i) ^ 2 ≤ ∑ _i : Fin d, t ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ Nat.pow_le_pow_left (Finset.mem_Icc.mp (hx i)).2 2
      _ = d * t ^ 2 := by simp

/-- Pigeonhole sphere-slice lower bound: for `1 ≤ d` and `1 ≤ t`, there exists a radius
`r ∈ Finset.Icc 1 (d * t ^ 2)` such that `#(sphereSlice d t r) ≥ t ^ d / (d * t ^ 2)`. -/
theorem exists_large_sphereSlice {d t : ℕ} (hd : 1 ≤ d) (ht : 1 ≤ t) :
    ∃ r ∈ Finset.Icc 1 (d * t ^ 2),
      (t : ℝ) ^ d / ((d : ℝ) * (t : ℝ) ^ 2) ≤ (#(sphereSlice d t r) : ℝ) := by
  let R := Finset.Icc 1 (d * t ^ 2)
  have hR_nonempty : R.Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, Nat.mul_pos hd (pow_pos ht 2)⟩⟩
  have hdisj : (R : Set ℕ).PairwiseDisjoint (sphereSlice d t) :=
    fun r₁ _ r₂ _ hne ↦ Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ by
      rw [mem_sphereSlice] at hx₁ hx₂
      exact hne (hx₁.2.symm.trans hx₂.2)
  have hbi : boxFinset d t = R.biUnion (sphereSlice d t) := by
    ext x
    simp only [Finset.mem_biUnion, mem_sphereSlice]
    exact ⟨fun hx ↦ ⟨_, sum_sq_mem_Icc_of_mem_boxFinset hd hx, hx, rfl⟩,
      fun ⟨_, _, hx, _⟩ ↦ hx⟩
  have hsum_real : ∑ r ∈ R, (#(sphereSlice d t r) : ℝ) = (t : ℝ) ^ d := by
    have hsum_nat : ∑ r ∈ R, #(sphereSlice d t r) = t ^ d := by
      rw [← Finset.card_biUnion hdisj, ← hbi, card_boxFinset]
    exact_mod_cast hsum_nat
  by_contra! hlt
  have hsum_lt := Finset.sum_lt_sum_of_nonempty hR_nonempty hlt
  have hR_card : (#R : ℝ) = (d : ℝ) * (t : ℝ) ^ 2 := by
    have hc : #R = d * t ^ 2 := by simp [R]
    exact_mod_cast hc
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have ht_pos : (0 : ℝ) < t := by exact_mod_cast ht
  have hdenom_ne : (d : ℝ) * (t : ℝ) ^ 2 ≠ 0 := by positivity
  rw [hsum_real, Finset.sum_const, nsmul_eq_mul, hR_card, mul_div_cancel₀ _ hdenom_ne] at hsum_lt
  exact lt_irrefl _ hsum_lt

private lemma two_mul_sum_mul_sub_add_sum_sq {d r : ℕ} {x y : Fin d → ℕ}
    (hx : ∑ i : Fin d, (x i) ^ 2 = r) (hy : ∑ i : Fin d, (y i) ^ 2 = r) :
    2 * (∑ i : Fin d, (x i : ℤ) * ((y i : ℤ) - x i)) +
      ∑ i : Fin d, ((y i : ℤ) - x i) ^ 2 = 0 := by
  have hx' : ∑ i : Fin d, (x i : ℤ) ^ 2 = (r : ℤ) := by exact_mod_cast hx
  have hy' : ∑ i : Fin d, (y i : ℤ) ^ 2 = (r : ℤ) := by exact_mod_cast hy
  calc
    2 * (∑ i : Fin d, (x i : ℤ) * ((y i : ℤ) - x i)) + ∑ i : Fin d, ((y i : ℤ) - x i) ^ 2
        = ∑ i : Fin d, (2 * ((x i : ℤ) * ((y i : ℤ) - x i)) + ((y i : ℤ) - x i) ^ 2) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    _ = ∑ i : Fin d, ((y i : ℤ) ^ 2 - (x i : ℤ) ^ 2) :=
          Finset.sum_congr rfl fun i _ ↦ by ring
    _ = (∑ i : Fin d, (y i : ℤ) ^ 2) - ∑ i : Fin d, (x i : ℤ) ^ 2 := Finset.sum_sub_distrib _ _
    _ = 0 := by rw [hy', hx', sub_self]

/-- Any three pairwise distinct points on the discrete sphere slice `sphereSlice d t r` have a
nonvanishing integer `2 × 2` difference minor. -/
theorem exists_two_by_two_minor_ne_zero_of_sphereSlice {d t r : ℕ}
    {x₁ x₂ x₃ : Fin d → ℕ}
    (hx₁ : x₁ ∈ sphereSlice d t r) (hx₂ : x₂ ∈ sphereSlice d t r)
    (hx₃ : x₃ ∈ sphereSlice d t r)
    (h₁₂ : x₁ ≠ x₂) (h₁₃ : x₁ ≠ x₃) (h₂₃ : x₂ ≠ x₃) :
    ∃ i j : Fin d,
      ((x₂ i : ℤ) - x₁ i) * ((x₃ j : ℤ) - x₁ j) -
        ((x₂ j : ℤ) - x₁ j) * ((x₃ i : ℤ) - x₁ i) ≠ 0 := by
  let u : Fin d → ℤ := fun i ↦ (x₂ i : ℤ) - (x₁ i : ℤ)
  let v : Fin d → ℤ := fun i ↦ (x₃ i : ℤ) - (x₁ i : ℤ)
  by_contra! hzero
  have hc : ∀ i j : Fin d, u i * v j = u j * v i := fun i j ↦ sub_eq_zero.mp (hzero i j)
  obtain ⟨i₀, hi₀_nat⟩ := Function.ne_iff.mp h₁₂
  have hu₀ : u i₀ ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hi₀_nat.symm)
  obtain ⟨j₁, hj₁_nat⟩ := Function.ne_iff.mp h₁₃
  have hv_j₁ : v j₁ ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hj₁_nat.symm)
  have hv₀ : v i₀ ≠ 0 := fun hv₀_eq ↦
    mul_ne_zero hu₀ hv_j₁ (by rw [hc i₀ j₁, hv₀_eq, mul_zero])
  have hvu₀ : v i₀ - u i₀ ≠ 0 := by
    intro hdiff
    have heq₀ : v i₀ = u i₀ := sub_eq_zero.mp hdiff
    apply h₂₃
    funext i
    have hmul : u i * u i₀ = v i * u i₀ := by linear_combination hc i i₀ - u i * heq₀
    have huv_i : u i = v i := mul_right_cancel₀ hu₀ hmul
    dsimp [u, v] at huv_i
    omega
  have hu_orth := two_mul_sum_mul_sub_add_sum_sq (mem_sphereSlice.mp hx₁).2
    (mem_sphereSlice.mp hx₂).2
  have hv_orth := two_mul_sum_mul_sub_add_sum_sq (mem_sphereSlice.mp hx₁).2
    (mem_sphereSlice.mp hx₃).2
  change 2 * (∑ i : Fin d, (x₁ i : ℤ) * u i) + ∑ i : Fin d, (u i) ^ 2 = 0 at hu_orth
  change 2 * (∑ i : Fin d, (x₁ i : ℤ) * v i) + ∑ i : Fin d, (v i) ^ 2 = 0 at hv_orth
  have hlin_rel : u i₀ * (∑ i : Fin d, (x₁ i : ℤ) * v i) =
      v i₀ * (∑ i : Fin d, (x₁ i : ℤ) * u i) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    linear_combination (x₁ i : ℤ) * hc i₀ i
  have hsq_rel : u i₀ ^ 2 * ∑ i : Fin d, (v i) ^ 2 = v i₀ ^ 2 * ∑ i : Fin d, (u i) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    linear_combination (u i₀ * v i + u i * v i₀) * hc i₀ i
  have hprod_zero : v i₀ * (v i₀ - u i₀) * (∑ i : Fin d, (u i) ^ 2) = 0 := by
    linear_combination u i₀ ^ 2 * hv_orth - u i₀ * v i₀ * hu_orth -
      2 * u i₀ * hlin_rel - hsq_rel
  have hu_norm_pos : 0 < ∑ i : Fin d, (u i) ^ 2 :=
    lt_of_lt_of_le (sq_pos_of_ne_zero hu₀)
      (Finset.single_le_sum (fun i _ ↦ sq_nonneg (u i)) (Finset.mem_univ i₀))
  exact mul_ne_zero (mul_ne_zero hv₀ hvu₀) hu_norm_pos.ne' hprod_zero

/-- Any three pairwise distinct points on `sphereSlice d t r` are affinely independent over `ℝ`
(no three points on a sphere slice lie on a common line). -/
theorem affineIndependent_real_of_sphereSlice {d t r : ℕ} {x₁ x₂ x₃ : Fin d → ℕ}
    (hx₁ : x₁ ∈ sphereSlice d t r) (hx₂ : x₂ ∈ sphereSlice d t r)
    (hx₃ : x₃ ∈ sphereSlice d t r)
    (h₁₂ : x₁ ≠ x₂) (h₁₃ : x₁ ≠ x₃) (h₂₃ : x₂ ≠ x₃) :
    AffineIndependent ℝ
      (![(fun i ↦ (x₁ i : ℝ)), (fun i ↦ (x₂ i : ℝ)), (fun i ↦ (x₃ i : ℝ))] :
        Fin 3 → (Fin d → ℝ)) := by
  let p : Fin 3 → (Fin d → ℝ) :=
    ![(fun i ↦ (x₁ i : ℝ)), (fun i ↦ (x₂ i : ℝ)), (fun i ↦ (x₃ i : ℝ))]
  rw [affineIndependent_iff_of_fintype]
  intro w hw hs
  rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero Finset.univ w p hw (p 0),
    Finset.weightedVSubOfPoint_apply] at hs
  obtain ⟨i, j, hminor_int⟩ :=
    exists_two_by_two_minor_ne_zero_of_sphereSlice hx₁ hx₂ hx₃ h₁₂ h₁₃ h₂₃
  have hdet : ((x₂ i : ℝ) - x₁ i) * ((x₃ j : ℝ) - x₁ j) -
      ((x₂ j : ℝ) - x₁ j) * ((x₃ i : ℝ) - x₁ i) ≠ 0 := by exact_mod_cast hminor_int
  have hcoord : ∀ k : Fin d,
      w 1 * ((x₂ k : ℝ) - x₁ k) + w 2 * ((x₃ k : ℝ) - x₁ k) = 0 := fun k ↦ by
    have hk := congrFun hs k
    rw [Finset.sum_apply, Fin.sum_univ_three] at hk
    simpa [p] using hk
  have hi := hcoord i; have hj := hcoord j
  have hw1_det : w 1 * (((x₂ i : ℝ) - x₁ i) * ((x₃ j : ℝ) - x₁ j) -
      ((x₂ j : ℝ) - x₁ j) * ((x₃ i : ℝ) - x₁ i)) = 0 := by
    linear_combination ((x₃ j : ℝ) - x₁ j) * hi - ((x₃ i : ℝ) - x₁ i) * hj
  have hw2_det : w 2 * (((x₂ i : ℝ) - x₁ i) * ((x₃ j : ℝ) - x₁ j) -
      ((x₂ j : ℝ) - x₁ j) * ((x₃ i : ℝ) - x₁ i)) = 0 := by
    linear_combination ((x₂ i : ℝ) - x₁ i) * hj - ((x₂ j : ℝ) - x₁ j) * hi
  have hw1 : w 1 = 0 := (mul_eq_zero.mp hw1_det).resolve_right hdet
  have hw2 : w 2 = 0 := (mul_eq_zero.mp hw2_det).resolve_right hdet
  rw [Fin.sum_univ_three] at hw
  have hw0 : w 0 = 0 := by linarith
  intro m; fin_cases m <;> assumption

private lemma sum_eq_add_add_erase_erase {α : Type*} [AddCommMonoid α] {d : ℕ} {i j : Fin d}
    (hij : i ≠ j) (f : Fin d → α) :
    ∑ k : Fin d, f k = f i + f j + ∑ k ∈ (Finset.univ.erase i).erase j, f k := by
  have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _ hj_mem, add_assoc]

private lemma abs_mul_sub_lt_sq_of_mem_Icc {t a₁ a₂ b₁ b₂ : ℕ}
    (ha₁ : a₁ ∈ Finset.Icc 1 t) (ha₂ : a₂ ∈ Finset.Icc 1 t)
    (hb₁ : b₁ ∈ Finset.Icc 1 t) (hb₂ : b₂ ∈ Finset.Icc 1 t) :
    |((a₂ : ℤ) - a₁) * ((b₂ : ℤ) - b₁)| < (t : ℤ) ^ 2 := by
  rw [Finset.mem_Icc] at ha₁ ha₂ hb₁ hb₂
  have ht_pos : 1 ≤ t := ha₁.1.trans ha₁.2
  rw [abs_mul]
  have ha : |(a₂ : ℤ) - a₁| ≤ (t : ℤ) - 1 := abs_le.mpr ⟨by omega, by omega⟩
  have hb : |(b₂ : ℤ) - b₁| ≤ (t : ℤ) - 1 := abs_le.mpr ⟨by omega, by omega⟩
  have hmul : |(a₂ : ℤ) - a₁| * |(b₂ : ℤ) - b₁| ≤ ((t : ℤ) - 1) ^ 2 := by
    rw [sq]; exact mul_le_mul ha hb (abs_nonneg _) (by omega)
  exact lt_of_le_of_lt hmul (by nlinarith)

/-- Cramer fiber identity over `ZMod p`: for `2 ≤ d`, pairwise distinct `x₁, x₂, x₃` on
`sphereSlice d t r`, prime `p > 2 * t ^ 2`, and targets `s₁, s₂, s₃ : ZMod p`, exactly
`p ^ (d - 2)` parameter vectors `b : Fin (d + 1) → ZMod p` satisfy `evalAffine b x_m = s_m` for
`m = 1, 2, 3`. -/
theorem card_affine_fiber_three_eq {p d t r : ℕ} [Fact (Nat.Prime p)] (hd : 2 ≤ d)
    {x₁ x₂ x₃ : Fin d → ℕ}
    (hx₁ : x₁ ∈ sphereSlice d t r) (hx₂ : x₂ ∈ sphereSlice d t r)
    (hx₃ : x₃ ∈ sphereSlice d t r)
    (h₁₂ : x₁ ≠ x₂) (h₁₃ : x₁ ≠ x₃) (h₂₃ : x₂ ≠ x₃)
    (hp : 2 * t ^ 2 < p) (s₁ s₂ s₃ : ZMod p) :
    #(Finset.univ.filter fun b : Fin (d + 1) → ZMod p ↦
        evalAffine b x₁ = s₁ ∧ evalAffine b x₂ = s₂ ∧ evalAffine b x₃ = s₃) =
      p ^ (d - 2) := by
  obtain ⟨i, j, hminor_int⟩ :=
    exists_two_by_two_minor_ne_zero_of_sphereSlice hx₁ hx₂ hx₃ h₁₂ h₁₃ h₂₃
  have hij : i ≠ j := fun heq ↦ hminor_int (by subst heq; ring)
  let Δ : ℤ := ((x₂ i : ℤ) - x₁ i) * ((x₃ j : ℤ) - x₁ j) -
    ((x₂ j : ℤ) - x₁ j) * ((x₃ i : ℤ) - x₁ i)
  have hΔ_lt_p : Δ.natAbs < p := by
    have hterm₁ := abs_mul_sub_lt_sq_of_mem_Icc
      (mem_boxFinset.mp (mem_sphereSlice.mp hx₁).1 i)
      (mem_boxFinset.mp (mem_sphereSlice.mp hx₂).1 i)
      (mem_boxFinset.mp (mem_sphereSlice.mp hx₁).1 j)
      (mem_boxFinset.mp (mem_sphereSlice.mp hx₃).1 j)
    have hterm₂ := abs_mul_sub_lt_sq_of_mem_Icc
      (mem_boxFinset.mp (mem_sphereSlice.mp hx₁).1 j)
      (mem_boxFinset.mp (mem_sphereSlice.mp hx₂).1 j)
      (mem_boxFinset.mp (mem_sphereSlice.mp hx₁).1 i)
      (mem_boxFinset.mp (mem_sphereSlice.mp hx₃).1 i)
    have habs_lt : |Δ| < 2 * (t : ℤ) ^ 2 := by
      have htri := abs_sub (((x₂ i : ℤ) - x₁ i) * ((x₃ j : ℤ) - x₁ j))
        (((x₂ j : ℤ) - x₁ j) * ((x₃ i : ℤ) - x₁ i))
      linarith
    rw [Int.abs_eq_natAbs] at habs_lt
    exact (by exact_mod_cast habs_lt : Δ.natAbs < 2 * t ^ 2).trans hp
  let u : Fin d → ZMod p := fun k ↦ (x₂ k : ZMod p) - (x₁ k : ZMod p)
  let v : Fin d → ZMod p := fun k ↦ (x₃ k : ZMod p) - (x₁ k : ZMod p)
  let det : ZMod p := u i * v j - u j * v i
  have hdet : det ≠ 0 := by
    have hcast : det = (Δ : ZMod p) := by simp [det, u, v, Δ]
    rw [hcast, Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    intro hdvd
    have hle : (p : ℤ) ≤ Δ.natAbs := Int.le_of_dvd
      (Int.natCast_pos.mpr (Int.natAbs_pos.mpr hminor_int)) (Int.dvd_natAbs.mpr hdvd)
    omega
  let R : Finset (Fin d) := (Finset.univ.erase i).erase j
  have hcardR : Fintype.card (R → ZMod p) = p ^ (d - 2) := by
    have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    have hcR : #R = d - 2 := by
      dsimp [R]
      rw [Finset.card_erase_of_mem hj_mem, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_fin]
      omega
    rw [Fintype.card_fun, ZMod.card, Fintype.card_coe, hcR]
  rw [← hcardR, ← Finset.card_univ]
  refine Finset.card_bij (fun b _ (k : R) ↦ b k.1.succ) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
  · intro b₁ hb₁ b₂ hb₂ hrest
    rw [Finset.mem_filter] at hb₁ hb₂
    have hrest_eq : ∀ k ∈ R, b₁ k.succ = b₂ k.succ := fun k hk ↦ congrFun hrest ⟨k, hk⟩
    have hu₁ : ∑ k : Fin d, b₁ k.succ * u k = s₂ - s₁ := by
      simpa [u] using (evalAffine_sub_evalAffine b₁ x₂ x₁).symm.trans
        (by rw [hb₁.2.2.1, hb₁.2.1])
    have hu₂ : ∑ k : Fin d, b₂ k.succ * u k = s₂ - s₁ := by
      simpa [u] using (evalAffine_sub_evalAffine b₂ x₂ x₁).symm.trans
        (by rw [hb₂.2.2.1, hb₂.2.1])
    have hv₁ : ∑ k : Fin d, b₁ k.succ * v k = s₃ - s₁ := by
      simpa [v] using (evalAffine_sub_evalAffine b₁ x₃ x₁).symm.trans
        (by rw [hb₁.2.2.2, hb₁.2.1])
    have hv₂ : ∑ k : Fin d, b₂ k.succ * v k = s₃ - s₁ := by
      simpa [v] using (evalAffine_sub_evalAffine b₂ x₃ x₁).symm.trans
        (by rw [hb₂.2.2.2, hb₂.2.1])
    rw [sum_eq_add_add_erase_erase hij] at hu₁ hu₂ hv₁ hv₂
    have hRu : ∑ k ∈ R, b₁ k.succ * u k = ∑ k ∈ R, b₂ k.succ * u k :=
      Finset.sum_congr rfl fun k hk ↦ by rw [hrest_eq k hk]
    have hRv : ∑ k ∈ R, b₁ k.succ * v k = ∑ k ∈ R, b₂ k.succ * v k :=
      Finset.sum_congr rfl fun k hk ↦ by rw [hrest_eq k hk]
    let δi : ZMod p := b₁ i.succ - b₂ i.succ
    let δj : ZMod p := b₁ j.succ - b₂ j.succ
    have heq_u : δi * u i + δj * u j = 0 := by
      dsimp [δi, δj, R] at hRu ⊢; linear_combination hu₁ - hu₂ - hRu
    have heq_v : δi * v i + δj * v j = 0 := by
      dsimp [δi, δj, R] at hRv ⊢; linear_combination hv₁ - hv₂ - hRv
    have hδi_det : δi * det = 0 := by
      dsimp [det]; linear_combination v j * heq_u - u j * heq_v
    have hδj_det : δj * det = 0 := by
      dsimp [det]; linear_combination u i * heq_v - v i * heq_u
    have hbi : b₁ i.succ = b₂ i.succ :=
      sub_eq_zero.mp ((mul_eq_zero.mp hδi_det).resolve_right hdet)
    have hbj : b₁ j.succ = b₂ j.succ :=
      sub_eq_zero.mp ((mul_eq_zero.mp hδj_det).resolve_right hdet)
    have htail : ∀ k : Fin d, b₁ k.succ = b₂ k.succ := fun k ↦
      if hki : k = i then hki ▸ hbi
      else if hkj : k = j then hkj ▸ hbj
      else hrest_eq k (Finset.mem_erase.mpr ⟨hkj, Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩⟩)
    have hb0 : b₁ 0 = b₂ 0 := by
      have h1 := hb₁.2.1; have h2 := hb₂.2.1
      rw [evalAffine_def] at h1 h2
      have hsum : ∑ k : Fin d, b₁ k.succ * (x₁ k : ZMod p) =
          ∑ k : Fin d, b₂ k.succ * (x₁ k : ZMod p) :=
        Finset.sum_congr rfl fun k _ ↦ by rw [htail k]
      linear_combination h1 - h2 - hsum
    exact funext (Fin.cases hb0 htail)
  · intro c _
    classical
    let c₀ : Fin d → ZMod p := fun k ↦ if hk : k ∈ R then c ⟨k, hk⟩ else 0
    let ru : ZMod p := (s₂ - s₁) - ∑ k ∈ R, c₀ k * u k
    let rv : ZMod p := (s₃ - s₁) - ∑ k ∈ R, c₀ k * v k
    let bi : ZMod p := (ru * v j - rv * u j) * det⁻¹
    let bj : ZMod p := (u i * rv - v i * ru) * det⁻¹
    let tail : Fin d → ZMod p := fun k ↦ if k = i then bi else if k = j then bj else c₀ k
    let b0 : ZMod p := s₁ - ∑ k : Fin d, tail k * (x₁ k : ZMod p)
    let b : Fin (d + 1) → ZMod p := Fin.cases b0 tail
    have htail_i : tail i = bi := by simp [tail]
    have htail_j : tail j = bj := by simp [tail, hij.symm]
    have htail_R : ∀ k ∈ R, tail k = c₀ k := fun k hk ↦ by
      simp [tail, Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk), Finset.ne_of_mem_erase hk]
    have hcramer_u : bi * u i + bj * u j = ru := by
      have hnum : bi * u i + bj * u j = ru * (det * det⁻¹) := by dsimp [bi, bj, det]; ring
      rw [hnum, mul_inv_cancel₀ hdet, mul_one]
    have hcramer_v : bi * v i + bj * v j = rv := by
      have hnum : bi * v i + bj * v j = rv * (det * det⁻¹) := by dsimp [bi, bj, det]; ring
      rw [hnum, mul_inv_cancel₀ hdet, mul_one]
    have hsum_u : ∑ k : Fin d, tail k * u k = s₂ - s₁ := by
      rw [sum_eq_add_add_erase_erase hij, htail_i, htail_j, hcramer_u]
      have hR_eq : ∑ k ∈ R, tail k * u k = ∑ k ∈ R, c₀ k * u k :=
        Finset.sum_congr rfl fun k hk ↦ by rw [htail_R k hk]
      dsimp [R] at hR_eq; rw [hR_eq]; dsimp [ru]; ring
    have hsum_v : ∑ k : Fin d, tail k * v k = s₃ - s₁ := by
      rw [sum_eq_add_add_erase_erase hij, htail_i, htail_j, hcramer_v]
      have hR_eq : ∑ k ∈ R, tail k * v k = ∑ k ∈ R, c₀ k * v k :=
        Finset.sum_congr rfl fun k hk ↦ by rw [htail_R k hk]
      dsimp [R] at hR_eq; rw [hR_eq]; dsimp [rv]; ring
    refine ⟨b, ?_, by ext ⟨k, hk⟩; simp [b, htail_R k hk, c₀, hk]⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, by simp [b, b0], ?_, ?_⟩
    · simp only [b, b0, evalAffine_apply, Fin.cases_zero, Fin.cases_succ]
      linear_combination (by simpa [u, ← Finset.sum_sub_distrib, mul_sub] using hsum_u :
        ∑ k : Fin d, tail k * (x₂ k : ZMod p) - ∑ k : Fin d, tail k * (x₁ k : ZMod p) = s₂ - s₁)
    · simp only [b, b0, evalAffine_apply, Fin.cases_zero, Fin.cases_succ]
      linear_combination (by simpa [v, ← Finset.sum_sub_distrib, mul_sub] using hsum_v :
        ∑ k : Fin d, tail k * (x₃ k : ZMod p) - ∑ k : Fin d, tail k * (x₁ k : ZMod p) = s₃ - s₁)

/-- Upper-bound corollary of `card_affine_fiber_three_eq`: at most `p ^ (d - 2)` parameter vectors
`b : Fin (d + 1) → ZMod p` map three pairwise distinct points of `sphereSlice d t r` to prescribed
values `s₁, s₂, s₃` when `2 ≤ d` and `2 * t ^ 2 < p`. -/
theorem card_affine_fiber_three_le {p d t r : ℕ} [Fact (Nat.Prime p)] (hd : 2 ≤ d)
    {x₁ x₂ x₃ : Fin d → ℕ}
    (hx₁ : x₁ ∈ sphereSlice d t r) (hx₂ : x₂ ∈ sphereSlice d t r)
    (hx₃ : x₃ ∈ sphereSlice d t r)
    (h₁₂ : x₁ ≠ x₂) (h₁₃ : x₁ ≠ x₃) (h₂₃ : x₂ ≠ x₃)
    (hp : 2 * t ^ 2 < p) (s₁ s₂ s₃ : ZMod p) :
    #(Finset.univ.filter fun b : Fin (d + 1) → ZMod p ↦
        evalAffine b x₁ = s₁ ∧ evalAffine b x₂ = s₂ ∧ evalAffine b x₃ = s₃) ≤
      p ^ (d - 2) :=
  (card_affine_fiber_three_eq hd hx₁ hx₂ hx₃ h₁₂ h₁₃ h₂₃ hp s₁ s₂ s₃).le

/-- One-dimensional affine fiber identity: for distinct `x₁, x₂ : Fin 1 → ℕ` with coordinates in
`[1, R]` and `R < p`, there is a unique `b : Fin 2 → ZMod p` with `evalAffine b x₁ = s₁` and
`evalAffine b x₂ = s₂`. -/
theorem card_affine_fiber_one_eq_one {p R : ℕ} [Fact (Nat.Prime p)] {x₁ x₂ : Fin 1 → ℕ}
    (hx₁ : x₁ 0 ∈ Finset.Icc 1 R) (hx₂ : x₂ 0 ∈ Finset.Icc 1 R) (hne : x₁ ≠ x₂)
    (hRp : R < p) (s₁ s₂ : ZMod p) :
    #(Finset.univ.filter fun b : Fin 2 → ZMod p ↦
        evalAffine b x₁ = s₁ ∧ evalAffine b x₂ = s₂) = 1 := by
  simpa using card_evalAffine_pair_eq (d := 1) hRp.le
    (fun i ↦ by fin_cases i; exact hx₁) (fun i ↦ by fin_cases i; exact hx₂) hne s₁ s₂

/-- One-dimensional three-point affine fiber bound: for `x₁, x₂, x₃ : Fin 1 → ℕ` with `x₁ ≠ x₂`,
`x₁ 0, x₂ 0 ∈ [1, R]`, and `R < p`, at most one `b : Fin 2 → ZMod p` satisfies
`evalAffine b x₁ = s₁`, `evalAffine b x₂ = s₂`, and `evalAffine b x₃ = s₃`. -/
theorem card_affine_fiber_one_le_one {p R : ℕ} [Fact (Nat.Prime p)] {x₁ x₂ x₃ : Fin 1 → ℕ}
    (hx₁ : x₁ 0 ∈ Finset.Icc 1 R) (hx₂ : x₂ 0 ∈ Finset.Icc 1 R) (hne : x₁ ≠ x₂)
    (hRp : R < p) (s₁ s₂ s₃ : ZMod p) :
    #(Finset.univ.filter fun b : Fin 2 → ZMod p ↦
        evalAffine b x₁ = s₁ ∧ evalAffine b x₂ = s₂ ∧ evalAffine b x₃ = s₃) ≤ 1 := by
  refine (Finset.card_le_card fun b hb ↦ ?_).trans
    (card_affine_fiber_one_eq_one hx₁ hx₂ hne hRp s₁ s₂).le
  rw [Finset.mem_filter] at hb ⊢
  exact ⟨hb.1, hb.2.1, hb.2.2.1⟩

/-! ### Carry-free base-`B` digit encoding -/

/-- Base-`B` 1-indexed digit encoding of a `d`-tuple `x : Fin d → ℕ`:
`baseEncode B x = 1 + ∑ i : Fin d, (x i - 1) * B ^ (i : ℕ)`. -/
def baseEncode {d : ℕ} (B : ℕ) (x : Fin d → ℕ) : ℕ :=
  1 + ∑ i : Fin d, (x i - 1) * B ^ (i : ℕ)

/-- Unfolding identity for `baseEncode`. -/
theorem baseEncode_def {d : ℕ} (B : ℕ) (x : Fin d → ℕ) :
    baseEncode B x = 1 + ∑ i : Fin d, (x i - 1) * B ^ (i : ℕ) :=
  rfl

/-- Evaluation formula for `baseEncode`. -/
@[simp, grind =]
theorem baseEncode_apply {d : ℕ} (B : ℕ) (x : Fin d → ℕ) :
    baseEncode B x = 1 + ∑ i : Fin d, (x i - 1) * B ^ (i : ℕ) :=
  rfl

private lemma one_add_sum_pred_mul_pow {B : ℕ} (hB : 1 ≤ B) (d : ℕ) :
    1 + ∑ i : Fin d, (B - 1) * B ^ (i : ℕ) = B ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    calc
      1 + (∑ i : Fin d, (B - 1) * B ^ (i : ℕ) + (B - 1) * B ^ d)
          = 1 * B ^ d + (B - 1) * B ^ d := by rw [← add_assoc, ih, one_mul]
      _ = B ^ (d + 1) := by rw [← Nat.add_mul, Nat.add_sub_of_le hB, pow_succ']

/-- If `1 ≤ t`, `t ≤ B`, and `x ∈ boxFinset d t`, then `baseEncode B x ∈ Finset.Icc 1 (B ^ d)`. -/
theorem baseEncode_mem_Icc {d B t : ℕ} (ht : 1 ≤ t) (htB : t ≤ B) {x : Fin d → ℕ}
    (hx : x ∈ boxFinset d t) :
    baseEncode B x ∈ Finset.Icc 1 (B ^ d) := by
  rw [Finset.mem_Icc, baseEncode_def]
  refine ⟨Nat.le_add_right 1 _, ?_⟩
  have hsum : ∑ i : Fin d, (x i - 1) * B ^ (i : ℕ) ≤ ∑ i : Fin d, (B - 1) * B ^ (i : ℕ) :=
    Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_right _
      (Nat.sub_le_sub_right ((Finset.mem_Icc.mp (mem_boxFinset.mp hx i)).2.trans htB) 1)
  exact (Nat.add_le_add_left hsum 1).trans (one_add_sum_pred_mul_pow (ht.trans htB) d).le

private lemma baseEncode_intCast {d t : ℕ} (B : ℕ) {x : Fin d → ℕ} (hx : x ∈ boxFinset d t) :
    (baseEncode B x : ℤ) = 1 + ∑ i : Fin d, ((x i : ℤ) - 1) * (B : ℤ) ^ (i : ℕ) := by
  rw [baseEncode_def, Nat.cast_add, Nat.cast_one, Nat.cast_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Nat.cast_mul, Nat.cast_sub (Finset.mem_Icc.mp (mem_boxFinset.mp hx i)).1,
    Nat.cast_one, Nat.cast_pow]

private lemma sum_mul_pow_eq_zero_iff {d : ℕ} {B : ℤ} (hB : 1 ≤ B) (c : Fin d → ℤ)
    (hc : ∀ i : Fin d, |c i| < B) :
    (∑ i : Fin d, c i * B ^ (i : ℕ) = 0) ↔ ∀ i : Fin d, c i = 0 := by
  refine ⟨?_, fun hzero ↦ by simp [hzero]⟩
  induction d with
  | zero => exact fun _ i ↦ Fin.elim0 i
  | succ d ih =>
    intro hsum
    rw [Fin.sum_univ_succ] at hsum
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ'] at hsum
    have hfactor : ∑ j : Fin d, c j.succ * (B * B ^ (j : ℕ)) =
        B * ∑ j : Fin d, c j.succ * B ^ (j : ℕ) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hfactor] at hsum
    have hc0 : c 0 = 0 := by
      by_contra hne0
      have hdvd : B ∣ c 0 := ⟨-(∑ j : Fin d, c j.succ * B ^ (j : ℕ)), by linarith⟩
      have hle : B ≤ |c 0| := by
        rw [Int.abs_eq_natAbs]
        exact Int.le_of_dvd (Int.natCast_pos.mpr (Int.natAbs_pos.mpr hne0))
          (Int.dvd_natAbs.mpr hdvd)
      exact (hc 0).not_ge hle
    rw [hc0, zero_add] at hsum
    have htail_zero : ∑ j : Fin d, c j.succ * B ^ (j : ℕ) = 0 :=
      (mul_eq_zero.mp hsum).resolve_left (by omega)
    exact Fin.cases hc0 (ih (fun j ↦ c j.succ) (fun j ↦ hc j.succ) htail_zero)

/-- For `1 ≤ t` and `t ≤ B`, `baseEncode B` is injective on `boxFinset d t`. -/
theorem baseEncode_injOn_boxFinset {d B t : ℕ} (ht : 1 ≤ t) (htB : t ≤ B) :
    Set.InjOn (baseEncode B) (boxFinset d t : Set (Fin d → ℕ)) := by
  have hB : 1 ≤ (B : ℤ) := by exact_mod_cast ht.trans htB
  intro x hx y hy hxy
  have hxy_int : (baseEncode B x : ℤ) = (baseEncode B y : ℤ) := by exact_mod_cast hxy
  have hx_cast := baseEncode_intCast B hx
  have hy_cast := baseEncode_intCast B hy
  have hdiff : ∑ i : Fin d, ((x i : ℤ) - (y i : ℤ)) * (B : ℤ) ^ (i : ℕ) = 0 := by
    have hsub : (∑ i : Fin d, ((x i : ℤ) - 1) * (B : ℤ) ^ (i : ℕ)) -
        ∑ i : Fin d, ((y i : ℤ) - 1) * (B : ℤ) ^ (i : ℕ) = 0 := by
      linarith [hxy_int, hx_cast, hy_cast]
    rw [← Finset.sum_sub_distrib] at hsub
    convert hsub using 2 with i; ring
  have hbound : ∀ i : Fin d, |(x i : ℤ) - (y i : ℤ)| < (B : ℤ) := fun i ↦ by
    have hxi := Finset.mem_Icc.mp (mem_boxFinset.mp hx i)
    have hyi := Finset.mem_Icc.mp (mem_boxFinset.mp hy i)
    exact abs_lt.mpr ⟨by omega, by omega⟩
  have hall := (sum_mul_pow_eq_zero_iff hB _ hbound).mp hdiff
  exact funext fun i ↦ by have := hall i; omega

/-- General carry-free base-`B` linear equation lift: for an invariant integer vector `a`
(`∑ j, a j = 0`) with `1 ≤ ∑ j, |a j|`, `1 ≤ t`, `(∑ j, |a j|) * t ≤ B`, and tuples
`x j ∈ boxFinset d t`, the scalar encoded linear equation `∑ j, a j * baseEncode B (x j) = 0` holds
if and only if `∑ j, a j * x j i = 0` holds in every coordinate `i : Fin d`. -/
theorem sum_mul_baseEncode_eq_zero_iff_of_le {k d t B : ℕ} {a : Fin k → ℤ}
    (ha : ∑ j : Fin k, a j = 0) (hA : 1 ≤ ∑ j : Fin k, (a j).natAbs) (ht : 1 ≤ t)
    (hB : (∑ j : Fin k, (a j).natAbs) * t ≤ B) {x : Fin k → Fin d → ℕ}
    (hx : ∀ j, x j ∈ boxFinset d t) :
    ∑ j : Fin k, a j * (baseEncode B (x j) : ℤ) = 0 ↔
      ∀ i : Fin d, ∑ j : Fin k, a j * (x j i : ℤ) = 0 := by
  have hB_one : 1 ≤ (B : ℤ) := by exact_mod_cast le_trans (Nat.mul_pos hA ht) hB
  have henc_cast : ∀ j : Fin k, (baseEncode B (x j) : ℤ) =
      1 + ∑ i : Fin d, ((x j i : ℤ) - 1) * (B : ℤ) ^ (i : ℕ) :=
    fun j ↦ baseEncode_intCast B (hx j)
  have hshift : ∀ i : Fin d,
      ∑ j : Fin k, a j * ((x j i : ℤ) - 1) = ∑ j : Fin k, a j * (x j i : ℤ) := fun i ↦ by
    simp [mul_sub, Finset.sum_sub_distrib, ha]
  have hrewrite : ∑ j : Fin k, a j * (baseEncode B (x j) : ℤ) =
      ∑ i : Fin d, (∑ j : Fin k, a j * (x j i : ℤ)) * (B : ℤ) ^ (i : ℕ) := by
    calc
      ∑ j : Fin k, a j * (baseEncode B (x j) : ℤ)
          = ∑ j : Fin k, a j +
              ∑ j : Fin k, ∑ i : Fin d, a j * (((x j i : ℤ) - 1) * (B : ℤ) ^ (i : ℕ)) := by
            simp_rw [henc_cast, mul_add, mul_one, Finset.mul_sum, Finset.sum_add_distrib]
      _ = ∑ i : Fin d, (∑ j : Fin k, a j * ((x j i : ℤ) - 1)) * (B : ℤ) ^ (i : ℕ) := by
            rw [ha, zero_add, Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ∑ i : Fin d, (∑ j : Fin k, a j * (x j i : ℤ)) * (B : ℤ) ^ (i : ℕ) :=
            Finset.sum_congr rfl fun i _ ↦ by rw [hshift i]
  have hbound : ∀ i : Fin d, |∑ j : Fin k, a j * (x j i : ℤ)| < (B : ℤ) := fun i ↦ by
    rw [← hshift i]
    have htri := Finset.abs_sum_le_sum_abs (fun j : Fin k ↦ a j * ((x j i : ℤ) - 1)) Finset.univ
    have hterm : ∑ j : Fin k, |a j * ((x j i : ℤ) - 1)| ≤
        ∑ j : Fin k, ((a j).natAbs : ℤ) * ((t : ℤ) - 1) := Finset.sum_le_sum fun j _ ↦ by
      have hxji := Finset.mem_Icc.mp (mem_boxFinset.mp (hx j) i)
      rw [abs_mul, Int.abs_eq_natAbs]
      exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by omega, by omega⟩) (Nat.cast_nonneg _)
    rw [← Finset.sum_mul, ← Nat.cast_sum] at hterm
    have hA_int : (1 : ℤ) ≤ ((∑ j : Fin k, (a j).natAbs : ℕ) : ℤ) := by exact_mod_cast hA
    have hB_int : (((∑ j : Fin k, (a j).natAbs) * t : ℕ) : ℤ) ≤ (B : ℤ) := by exact_mod_cast hB
    rw [Nat.cast_mul] at hB_int
    linarith
  rw [hrewrite]
  exact sum_mul_pow_eq_zero_iff hB_one _ hbound

/-- Carry-free base-`A * t` linear equation lift: for `a : Fin k → ℤ` with `∑ j, a j = 0`,
`1 ≤ ∑ j, |a j|`, `1 ≤ t`, and `x j ∈ boxFinset d t`, the encoded equation in base
`(∑ j, |a j|) * t` is equivalent to the coordinatewise equations over `Fin d`. -/
theorem sum_mul_baseEncode_eq_zero_iff {k d t : ℕ} {a : Fin k → ℤ}
    (ha : ∑ j : Fin k, a j = 0) (hA : 1 ≤ ∑ j : Fin k, (a j).natAbs) (ht : 1 ≤ t)
    {x : Fin k → Fin d → ℕ} (hx : ∀ j, x j ∈ boxFinset d t) :
    ∑ j : Fin k, a j * (baseEncode ((∑ j : Fin k, (a j).natAbs) * t) (x j) : ℤ) = 0 ↔
      ∀ i : Fin d, ∑ j : Fin k, a j * (x j i : ℤ) = 0 :=
  sum_mul_baseEncode_eq_zero_iff_of_le ha hA ht le_rfl hx

end Papers.arxiv_2405_09402
