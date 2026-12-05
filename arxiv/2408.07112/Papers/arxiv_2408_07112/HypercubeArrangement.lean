module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Kristian Haugland, "A generalization of
   the hexastix arrangement to higher dimensions", arXiv:2408.07112 (v1),
   https://arxiv.org/abs/2408.07112. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.PermutohedralLattice.Basic
public import PaperLib.Geometry.Euclidean.PermutohedralLattice.Voronoi

/-!
# Hypercube Directions and Lattice Skew-Line Arrangements

Formalization of the $2^{n-1}$-direction skew-line arrangement in $\mathbb{R}^n$ and its exact
pairwise minimal distance formula via orthogonal coordinate splitting, proved under standard Lean
axioms:

* The $2^{n-1}$ hypercube directions $v^{(i)} \in \{\pm 1\}^{n-1} \times \{1\}$ and integer
  lattice line families $L_i = u^{(i)} + \mathbb{Z}^n + \mathbb{R} v^{(i)}$.
* Exact minimal distance between distinct line families $L_i$ and $L_j$ ($i \neq j$) via
  orthogonal splitting into agreement coordinates $\{k \mid v^{(i)}_k = v^{(j)}_k\}$ and
  disagreement coordinates $\{k \mid v^{(i)}_k \neq v^{(j)}_k\}$ in terms of
  `Euclidean.permutohedralLatticeDist` and `Euclidean.meanCenterProj`.

## Main declarations

* `Papers.«arxiv-2408.07112».hypercubeDirection`,
  `Papers.«arxiv-2408.07112».hypercubeDirection_injective`,
  `Papers.«arxiv-2408.07112».hypercubeLine`,
  `Papers.«arxiv-2408.07112».hypercubeLineFamily`.
* `Papers.«arxiv-2408.07112».hypercubeSameIndices`,
  `Papers.«arxiv-2408.07112».hypercubeDiffIndices`,
  `Papers.«arxiv-2408.07112».hypercubeSameVec`,
  `Papers.«arxiv-2408.07112».hypercubeDiffVec`,
  `Papers.«arxiv-2408.07112».hypercubePairMinDist`,
  `Papers.«arxiv-2408.07112».hypercubePairMinDist_sq_eq_of_eq`,
  `Papers.«arxiv-2408.07112».exists_mem_hypercubeLineFamily_norm_sub_eq`,
  `Papers.«arxiv-2408.07112».hypercubePairMinDist_eq_sInf`.

## Source correspondence

* `main.tex` (`arXiv:2408.07112v1`, Section 5,
  *Another possible generalization*).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2408_07112

open Finset Module Submodule
open scoped EuclideanSpace RealInnerProductSpace

/-! ### 1. Hypercube directions and lattice line families -/

section DirectionsAndLines

/-- The `i`-th hypercube direction `v^{(i)} ∈ {±1}^{n-1} × {1}` in `ℝ^n`, whose first `n - 1`
coordinates encode the binary digits of `i` (`1` for bit `1`, `-1` for bit `0`) and whose last
coordinate is `1`. -/
noncomputable def hypercubeDirection (n : ℕ) (i : Fin (2 ^ (n - 1))) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun k : Fin n ↦
    if k.val = n - 1 then 1 else if Nat.testBit i.val k.val then 1 else -1

/-- Definitional unfolding of `hypercubeDirection`. -/
theorem hypercubeDirection_def (n : ℕ) (i : Fin (2 ^ (n - 1))) :
    hypercubeDirection n i = WithLp.toLp 2 fun k : Fin n ↦
      if k.val = n - 1 then 1 else if Nat.testBit i.val k.val then 1 else -1 := by rfl

/-- Coordinate formula for `hypercubeDirection n i`. -/
@[simp, grind =]
theorem hypercubeDirection_apply (n : ℕ) (i : Fin (2 ^ (n - 1))) (k : Fin n) :
    hypercubeDirection n i k =
      if k.val = n - 1 then 1 else if Nat.testBit i.val k.val then 1 else -1 := by rfl

/-- The last coordinate of `hypercubeDirection n i` is always `1`. -/
theorem hypercubeDirection_last_eq_one (n : ℕ) [NeZero n] (i : Fin (2 ^ (n - 1))) :
    hypercubeDirection n i
      ((Fin.last (n - 1)).cast (Nat.sub_add_cancel (NeZero.pos n))) = 1 := by simp

/-- Coordinate formula for `hypercubeDirection n i` on the first `n - 1` indices. -/
theorem hypercubeDirection_castSucc (n : ℕ) [NeZero n] (i : Fin (2 ^ (n - 1)))
    (k : Fin (n - 1)) :
    hypercubeDirection n i (k.castSucc.cast (Nat.sub_add_cancel (NeZero.pos n))) =
      if Nat.testBit i.val k.val then 1 else -1 := by
  have hne : k.val ≠ n - 1 := by omega
  simp only [hypercubeDirection_apply, Fin.val_cast, Fin.val_castSucc, hne, ↓reduceIte]

/-- Every coordinate of `hypercubeDirection n i` squares to `1`. -/
theorem hypercubeDirection_apply_sq_eq_one (n : ℕ) (i : Fin (2 ^ (n - 1)))
    (k : Fin n) : hypercubeDirection n i k ^ 2 = 1 := by
  rw [hypercubeDirection_apply]; split_ifs <;> norm_num

/-- Every coordinate of `hypercubeDirection n i` multiplies with itself to `1`. -/
theorem hypercubeDirection_mul_self (n : ℕ) (i : Fin (2 ^ (n - 1))) (k : Fin n) :
    hypercubeDirection n i k * hypercubeDirection n i k = 1 := by
  rw [← sq, hypercubeDirection_apply_sq_eq_one]

/-- Distinct indices `i ≠ j` in `Fin (2 ^ (n - 1))` produce distinct direction vectors
`hypercubeDirection n i ≠ hypercubeDirection n j`. -/
theorem hypercubeDirection_injective (n : ℕ) [NeZero n] :
    Function.Injective (hypercubeDirection n) := by
  intro i j hij; ext; refine Nat.eq_of_testBit_eq fun m ↦ ?_
  have hn : 0 < n := NeZero.pos n
  by_cases hm : m < n - 1
  · have hk := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v ⟨m, by omega⟩) hij
    have hne : (⟨m, by omega⟩ : Fin n).val ≠ n - 1 := by simp; omega
    simp only [hypercubeDirection_apply, hne, ↓reduceIte] at hk
    by_cases hi : Nat.testBit i.val m = true <;> by_cases hj : Nat.testBit j.val m = true
    · simp [hi, hj]
    · simp only [hi, hj, ↓reduceIte, Bool.false_eq_true] at hk; norm_num at hk
    · simp only [hi, hj, ↓reduceIte, Bool.false_eq_true] at hk; norm_num at hk
    · simp [hi, hj]
  · have hi : Nat.testBit i.val m = false := Nat.testBit_lt_two_pow
      (lt_of_lt_of_le i.isLt (Nat.pow_le_pow_right (by norm_num) (by omega)))
    have hj : Nat.testBit j.val m = false := Nat.testBit_lt_two_pow
      (lt_of_lt_of_le j.isLt (Nat.pow_le_pow_right (by norm_num) (by omega)))
    rw [hi, hj]

/-- The affine line `u + z + ℝ • hypercubeDirection n i` through `u + z` (`z : Fin n → ℤ`)
oriented along `hypercubeDirection n i`. -/
def hypercubeLine (n : ℕ) (u : EuclideanSpace ℝ (Fin n)) (i : Fin (2 ^ (n - 1)))
    (z : Fin n → ℤ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {y | ∃ t : ℝ, y = u + (WithLp.toLp 2 fun k ↦ (z k : ℝ)) + t • hypercubeDirection n i}

/-- Definitional unfolding of `hypercubeLine`. -/
theorem hypercubeLine_def (n : ℕ) (u : EuclideanSpace ℝ (Fin n))
    (i : Fin (2 ^ (n - 1))) (z : Fin n → ℤ) : hypercubeLine n u i z = {y | ∃ t : ℝ,
      y = u + (WithLp.toLp 2 fun k ↦ (z k : ℝ)) + t • hypercubeDirection n i} := by rfl

/-- Membership characterization for `hypercubeLine`. -/
@[simp, grind =]
theorem mem_hypercubeLine_iff (n : ℕ) (u : EuclideanSpace ℝ (Fin n))
    (i : Fin (2 ^ (n - 1))) (z : Fin n → ℤ) (y : EuclideanSpace ℝ (Fin n)) :
    y ∈ hypercubeLine n u i z ↔
      ∃ t : ℝ, y = u + (WithLp.toLp 2 fun k ↦ (z k : ℝ)) + t • hypercubeDirection n i := by rfl

/-- The `i`-th `ℤ^n`-lattice family of parallel lines
`L_i = u i + ℤ^n + ℝ • hypercubeDirection n i`. -/
def hypercubeLineFamily (n : ℕ) (u : Fin (2 ^ (n - 1)) → EuclideanSpace ℝ (Fin n))
    (i : Fin (2 ^ (n - 1))) : Set (EuclideanSpace ℝ (Fin n)) :=
  ⋃ z : Fin n → ℤ, hypercubeLine n (u i) i z

/-- Definitional unfolding of `hypercubeLineFamily`. -/
theorem hypercubeLineFamily_def (n : ℕ)
    (u : Fin (2 ^ (n - 1)) → EuclideanSpace ℝ (Fin n)) (i : Fin (2 ^ (n - 1))) :
    hypercubeLineFamily n u i = ⋃ z : Fin n → ℤ, hypercubeLine n (u i) i z := by rfl

/-- Membership characterization for `hypercubeLineFamily`. -/
@[simp, grind =]
theorem mem_hypercubeLineFamily_iff (n : ℕ)
    (u : Fin (2 ^ (n - 1)) → EuclideanSpace ℝ (Fin n)) (i : Fin (2 ^ (n - 1)))
    (y : EuclideanSpace ℝ (Fin n)) :
    y ∈ hypercubeLineFamily n u i ↔ ∃ (z : Fin n → ℤ) (t : ℝ),
      y = u i + (WithLp.toLp 2 fun k ↦ (z k : ℝ)) + t • hypercubeDirection n i := by
  simp only [hypercubeLineFamily, Set.mem_iUnion, mem_hypercubeLine_iff]

end DirectionsAndLines

/-! ### 2. Minimal distance between distinct skew-line families -/

section SkewLineDistance

/-- The `Finset` of coordinate indices `k : Fin n` on which `hypercubeDirection n i` and
`hypercubeDirection n j` agree. -/
def hypercubeSameIndices (n : ℕ) (i j : Fin (2 ^ (n - 1))) : Finset (Fin n) :=
  Finset.univ.filter fun k : Fin n ↦
    k.val = n - 1 ∨ Nat.testBit i.val k.val = Nat.testBit j.val k.val

/-- Definitional unfolding of `hypercubeSameIndices`. -/
theorem hypercubeSameIndices_def (n : ℕ) (i j : Fin (2 ^ (n - 1))) :
    hypercubeSameIndices n i j = Finset.univ.filter fun k : Fin n ↦
      k.val = n - 1 ∨ Nat.testBit i.val k.val = Nat.testBit j.val k.val := by rfl

/-- Membership in `hypercubeSameIndices n i j` characterizes coordinates where
`hypercubeDirection n i k = hypercubeDirection n j k`. -/
@[simp, grind =]
theorem mem_hypercubeSameIndices_iff (n : ℕ) (i j : Fin (2 ^ (n - 1))) (k : Fin n) :
    k ∈ hypercubeSameIndices n i j ↔ hypercubeDirection n i k = hypercubeDirection n j k := by
  simp only [hypercubeSameIndices_def, Finset.mem_filter, Finset.mem_univ, true_and,
    hypercubeDirection_apply]
  by_cases hk : k.val = n - 1
  · simp [hk]
  · simp only [hk, false_or, ↓reduceIte]
    by_cases hi : Nat.testBit i.val k.val = true <;>
      by_cases hj : Nat.testBit j.val k.val = true <;> simp [hi, hj] <;> norm_num

/-- The `Finset` of coordinate indices `k : Fin n` on which `hypercubeDirection n i` and
`hypercubeDirection n j` disagree. -/
def hypercubeDiffIndices (n : ℕ) (i j : Fin (2 ^ (n - 1))) : Finset (Fin n) :=
  Finset.univ.filter fun k : Fin n ↦
    k.val ≠ n - 1 ∧ Nat.testBit i.val k.val ≠ Nat.testBit j.val k.val

/-- Definitional unfolding of `hypercubeDiffIndices`. -/
theorem hypercubeDiffIndices_def (n : ℕ) (i j : Fin (2 ^ (n - 1))) :
    hypercubeDiffIndices n i j = Finset.univ.filter fun k : Fin n ↦
      k.val ≠ n - 1 ∧ Nat.testBit i.val k.val ≠ Nat.testBit j.val k.val := by rfl

/-- Membership in `hypercubeDiffIndices n i j` characterizes coordinates where
`hypercubeDirection n i k ≠ hypercubeDirection n j k`. -/
@[simp, grind =]
theorem mem_hypercubeDiffIndices_iff (n : ℕ) (i j : Fin (2 ^ (n - 1))) (k : Fin n) :
    k ∈ hypercubeDiffIndices n i j ↔ hypercubeDirection n i k ≠ hypercubeDirection n j k := by
  have hiff := not_congr (mem_hypercubeSameIndices_iff n i j k)
  simp only [hypercubeSameIndices_def, hypercubeDiffIndices_def, Finset.mem_filter,
    Finset.mem_univ, true_and] at hiff ⊢
  push Not at hiff; exact hiff

private theorem hypercubeDirection_mul_of_mem_diff {n : ℕ}
    {i j : Fin (2 ^ (n - 1))} {k : Fin n} (hk : k ∈ hypercubeDiffIndices n i j) :
    hypercubeDirection n i k * hypercubeDirection n j k = -1 := by
  rw [mem_hypercubeDiffIndices_iff, hypercubeDirection_apply, hypercubeDirection_apply] at hk
  rw [hypercubeDirection_apply, hypercubeDirection_apply]
  by_cases hkn : k.val = n - 1
  · simp [hkn] at hk
  · simp only [hkn, ↓reduceIte] at hk ⊢
    cases hi : Nat.testBit i.val k.val <;> cases hj : Nat.testBit j.val k.val <;>
      simp [hi, hj] at hk ⊢

private theorem hypercubeDirection_mul_of_mem_same {n : ℕ}
    {i j : Fin (2 ^ (n - 1))} {k : Fin n} (hk : k ∈ hypercubeSameIndices n i j) :
    hypercubeDirection n i k * hypercubeDirection n j k = 1 := by
  rw [mem_hypercubeSameIndices_iff] at hk; rw [← hk, hypercubeDirection_mul_self]

/-- The agreement index set `hypercubeSameIndices n i j` always has positive cardinality. -/
theorem card_hypercubeSameIndices_pos (n : ℕ) [NeZero n] (i j : Fin (2 ^ (n - 1))) :
    0 < (hypercubeSameIndices n i j).card := by
  refine Finset.card_pos.2 ⟨(Fin.last (n - 1)).cast (Nat.sub_add_cancel (NeZero.pos n)), ?_⟩
  rw [mem_hypercubeSameIndices_iff, hypercubeDirection_last_eq_one,
    hypercubeDirection_last_eq_one]

/-- For distinct `i ≠ j`, the disagreement index set `hypercubeDiffIndices n i j` has positive
cardinality. -/
theorem card_hypercubeDiffIndices_pos (n : ℕ) [NeZero n] {i j : Fin (2 ^ (n - 1))}
    (hij : i ≠ j) : 0 < (hypercubeDiffIndices n i j).card := by
  have hne : hypercubeDirection n i ≠ hypercubeDirection n j :=
    fun h ↦ hij (hypercubeDirection_injective n h)
  obtain ⟨k, hk⟩ : ∃ k : Fin n, hypercubeDirection n i k ≠ hypercubeDirection n j k := by
    by_contra! hall; exact hne (PiLp.ext hall)
  exact Finset.card_pos.2 ⟨k, (mem_hypercubeDiffIndices_iff n i j k).2 hk⟩

/-- Restriction of the signed offset vector `k ↦ v^{(i)}_k (u^{(i)}_k - u^{(j)}_k)` to the
agreement coordinates `hypercubeSameIndices n i j` in increasing order. -/
noncomputable def hypercubeSameVec (n : ℕ)
    (u : Fin (2 ^ (n - 1)) → EuclideanSpace ℝ (Fin n)) (i j : Fin (2 ^ (n - 1))) :
    EuclideanSpace ℝ (Fin (hypercubeSameIndices n i j).card) :=
  WithLp.toLp 2 fun r ↦
    let k := (hypercubeSameIndices n i j).orderEmbOfFin rfl r
    hypercubeDirection n i k * (u i k - u j k)

/-- Definitional unfolding of `hypercubeSameVec`. -/
theorem hypercubeSameVec_def (n : ℕ)
    (u : Fin (2 ^ (n - 1)) → EuclideanSpace ℝ (Fin n)) (i j : Fin (2 ^ (n - 1))) :
    hypercubeSameVec n u i j = WithLp.toLp 2 fun r ↦
      let k := (hypercubeSameIndices n i j).orderEmbOfFin rfl r
      hypercubeDirection n i k * (u i k - u j k) := by rfl

/-- Coordinate formula for `hypercubeSameVec`. -/
@[simp, grind =]
theorem hypercubeSameVec_apply (n : ℕ)
    (u : Fin (2 ^ (n - 1)) → EuclideanSpace ℝ (Fin n)) (i j : Fin (2 ^ (n - 1)))
    (r : Fin (hypercubeSameIndices n i j).card) : hypercubeSameVec n u i j r =
      let k := (hypercubeSameIndices n i j).orderEmbOfFin rfl r
      hypercubeDirection n i k * (u i k - u j k) := by rfl

/-- Restriction of the signed offset vector `k ↦ v^{(i)}_k (u^{(i)}_k - u^{(j)}_k)` to the
disagreement coordinates `hypercubeDiffIndices n i j` in increasing order. -/
noncomputable def hypercubeDiffVec (n : ℕ)
    (u : Fin (2 ^ (n - 1)) → EuclideanSpace ℝ (Fin n)) (i j : Fin (2 ^ (n - 1))) :
    EuclideanSpace ℝ (Fin (hypercubeDiffIndices n i j).card) :=
  WithLp.toLp 2 fun r ↦
    let k := (hypercubeDiffIndices n i j).orderEmbOfFin rfl r
    hypercubeDirection n i k * (u i k - u j k)

/-- Definitional unfolding of `hypercubeDiffVec`. -/
theorem hypercubeDiffVec_def (n : ℕ)
    (u : Fin (2 ^ (n - 1)) → EuclideanSpace ℝ (Fin n)) (i j : Fin (2 ^ (n - 1))) :
    hypercubeDiffVec n u i j = WithLp.toLp 2 fun r ↦
      let k := (hypercubeDiffIndices n i j).orderEmbOfFin rfl r
      hypercubeDirection n i k * (u i k - u j k) := by rfl

/-- Coordinate formula for `hypercubeDiffVec`. -/
@[simp, grind =]
theorem hypercubeDiffVec_apply (n : ℕ)
    (u : Fin (2 ^ (n - 1)) → EuclideanSpace ℝ (Fin n)) (i j : Fin (2 ^ (n - 1)))
    (r : Fin (hypercubeDiffIndices n i j).card) : hypercubeDiffVec n u i j r =
      let k := (hypercubeDiffIndices n i j).orderEmbOfFin rfl r
      hypercubeDirection n i k * (u i k - u j k) := by rfl

/-- Minimal Euclidean distance between lines in `hypercubeLineFamily n u i` and
`hypercubeLineFamily n u j` for `i ≠ j`, expressed via the orthogonal splitting into
`hypercubeSameIndices n i j` and `hypercubeDiffIndices n i j`. -/
noncomputable def hypercubePairMinDist (n : ℕ) [NeZero n]
    (u : Fin (2 ^ (n - 1)) → EuclideanSpace ℝ (Fin n)) (i j : Fin (2 ^ (n - 1))) (hij : i ≠ j) :
    ℝ :=
  let n₁ := (hypercubeSameIndices n i j).card
  let n₂ := (hypercubeDiffIndices n i j).card
  let hn₁ : (n₁ - 1) + 1 = n₁ := Nat.sub_add_cancel (card_hypercubeSameIndices_pos n i j)
  let hn₂ : (n₂ - 1) + 1 = n₂ := Nat.sub_add_cancel (card_hypercubeDiffIndices_pos n hij)
  let w₁ : EuclideanSpace ℝ (Fin ((n₁ - 1) + 1)) :=
    WithLp.toLp 2 fun r ↦ hypercubeSameVec n u i j (r.cast hn₁)
  let w₂ : EuclideanSpace ℝ (Fin ((n₂ - 1) + 1)) :=
    WithLp.toLp 2 fun r ↦ hypercubeDiffVec n u i j (r.cast hn₂)
  Real.sqrt
    (Euclidean.permutohedralLatticeDist (n₁ - 1) (Euclidean.meanCenterProj (n₁ - 1) w₁) ^ 2 +
      Euclidean.permutohedralLatticeDist (n₂ - 1) (Euclidean.meanCenterProj (n₂ - 1) w₂) ^ 2)

/-- Definitional unfolding of `hypercubePairMinDist`. -/
theorem hypercubePairMinDist_def (n : ℕ) [NeZero n]
    (u : Fin (2 ^ (n - 1)) → EuclideanSpace ℝ (Fin n)) (i j : Fin (2 ^ (n - 1))) (hij : i ≠ j) :
    hypercubePairMinDist n u i j hij =
      let n₁ := (hypercubeSameIndices n i j).card
      let n₂ := (hypercubeDiffIndices n i j).card
      let hn₁ : (n₁ - 1) + 1 = n₁ := Nat.sub_add_cancel (card_hypercubeSameIndices_pos n i j)
      let hn₂ : (n₂ - 1) + 1 = n₂ := Nat.sub_add_cancel (card_hypercubeDiffIndices_pos n hij)
      let w₁ : EuclideanSpace ℝ (Fin ((n₁ - 1) + 1)) :=
        WithLp.toLp 2 fun r ↦ hypercubeSameVec n u i j (r.cast hn₁)
      let w₂ : EuclideanSpace ℝ (Fin ((n₂ - 1) + 1)) :=
        WithLp.toLp 2 fun r ↦ hypercubeDiffVec n u i j (r.cast hn₂)
      Real.sqrt
        (Euclidean.permutohedralLatticeDist (n₁ - 1) (Euclidean.meanCenterProj (n₁ - 1) w₁) ^ 2 +
          Euclidean.permutohedralLatticeDist (n₂ - 1)
            (Euclidean.meanCenterProj (n₂ - 1) w₂) ^ 2) := by rfl

/-- Nonnegativity of `hypercubePairMinDist`. -/
theorem hypercubePairMinDist_nonneg (n : ℕ) [NeZero n]
    (u : Fin (2 ^ (n - 1)) → EuclideanSpace ℝ (Fin n)) (i j : Fin (2 ^ (n - 1))) (hij : i ≠ j) :
    0 ≤ hypercubePairMinDist n u i j hij := by
  rw [hypercubePairMinDist_def]; exact Real.sqrt_nonneg _

/-- Squared-distance formula for `hypercubePairMinDist`. -/
theorem hypercubePairMinDist_sq (n : ℕ) [NeZero n]
    (u : Fin (2 ^ (n - 1)) → EuclideanSpace ℝ (Fin n)) (i j : Fin (2 ^ (n - 1))) (hij : i ≠ j) :
    hypercubePairMinDist n u i j hij ^ 2 =
      let n₁ := (hypercubeSameIndices n i j).card
      let n₂ := (hypercubeDiffIndices n i j).card
      let hn₁ : (n₁ - 1) + 1 = n₁ := Nat.sub_add_cancel (card_hypercubeSameIndices_pos n i j)
      let hn₂ : (n₂ - 1) + 1 = n₂ := Nat.sub_add_cancel (card_hypercubeDiffIndices_pos n hij)
      let w₁ : EuclideanSpace ℝ (Fin ((n₁ - 1) + 1)) :=
        WithLp.toLp 2 fun r ↦ hypercubeSameVec n u i j (r.cast hn₁)
      let w₂ : EuclideanSpace ℝ (Fin ((n₂ - 1) + 1)) :=
        WithLp.toLp 2 fun r ↦ hypercubeDiffVec n u i j (r.cast hn₂)
      Euclidean.permutohedralLatticeDist (n₁ - 1) (Euclidean.meanCenterProj (n₁ - 1) w₁) ^ 2 +
        Euclidean.permutohedralLatticeDist (n₂ - 1)
          (Euclidean.meanCenterProj (n₂ - 1) w₂) ^ 2 := by
  rw [hypercubePairMinDist_def]; exact Real.sq_sqrt (by positivity)

/-- Explicit index-set reduction of `hypercubePairMinDist n u i j hij ^ 2` when
`hypercubeSameIndices n i j = S₁` and `hypercubeDiffIndices n i j = S₂` have cardinalities
`m₁ + 1` and `m₂ + 1`. -/
theorem hypercubePairMinDist_sq_eq_of_eq {n : ℕ} [NeZero n]
    (u : Fin (2 ^ (n - 1)) → EuclideanSpace ℝ (Fin n)) {i j : Fin (2 ^ (n - 1))}
    (hij : i ≠ j) (S₁ S₂ : Finset (Fin n)) (m₁ m₂ : ℕ)
    (hS₁ : hypercubeSameIndices n i j = S₁) (hS₂ : hypercubeDiffIndices n i j = S₂)
    (hc₁ : S₁.card = m₁ + 1) (hc₂ : S₂.card = m₂ + 1) :
    hypercubePairMinDist n u i j hij ^ 2 =
      Euclidean.permutohedralLatticeDist m₁
          (Euclidean.meanCenterProj m₁
            (WithLp.toLp 2 fun r : Fin (m₁ + 1) ↦
              let k := S₁.orderEmbOfFin hc₁ r
              hypercubeDirection n i k * (u i k - u j k))) ^ 2 +
        Euclidean.permutohedralLatticeDist m₂
          (Euclidean.meanCenterProj m₂
            (WithLp.toLp 2 fun r : Fin (m₂ + 1) ↦
              let k := S₂.orderEmbOfFin hc₂ r
              hypercubeDirection n i k * (u i k - u j k))) ^ 2 := by
  subst hS₁ hS₂
  have hm₁ : (hypercubeSameIndices n i j).card - 1 = m₁ := by omega
  have hm₂ : (hypercubeDiffIndices n i j).card - 1 = m₂ := by omega
  subst hm₁ hm₂
  rw [hypercubePairMinDist_sq]; congr 2

private noncomputable def allOnesVec (d : ℕ) : EuclideanSpace ℝ (Fin (d + 1)) :=
  WithLp.toLp 2 fun _ ↦ (1 : ℝ)

@[simp]
private theorem allOnesVec_apply (d : ℕ) (r : Fin (d + 1)) : allOnesVec d r = 1 := rfl

private theorem norm_add_smul_allOnesVec_sq (d : ℕ) (x : EuclideanSpace ℝ (Fin (d + 1))) (c : ℝ) :
    ‖x + c • allOnesVec d‖ ^ 2 = ‖Euclidean.meanCenterProj d x‖ ^ 2 +
      ‖(x - (Euclidean.meanCenterProj d x : EuclideanSpace ℝ (Fin (d + 1)))) +
        c • allOnesVec d‖ ^ 2 := by
  let p : EuclideanSpace ℝ (Fin (d + 1)) := Euclidean.meanCenterProj d x
  let q : EuclideanSpace ℝ (Fin (d + 1)) := (x - p) + c • allOnesVec d
  have hpq : x + c • allOnesVec d = p + q := by
    ext r; simp only [p, q, PiLp.add_apply, PiLp.sub_apply]; ring
  have horth : ⟪p, q⟫ = 0 := by
    have h1 := Euclidean.inner_meanCenterProj_sub_right d (Euclidean.meanCenterProj d x) x
    have h2 : ⟪p, allOnesVec d⟫ = 0 := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, allOnesVec_apply, one_mul]
      exact Euclidean.sum_coe_zeroSumHyperplane (Euclidean.meanCenterProj d x)
    rw [inner_add_right, inner_smul_right, h1, h2, mul_zero, add_zero]
  rw [hpq]; change ‖p + q‖ ^ 2 = ‖p‖ ^ 2 + ‖q‖ ^ 2; rw [norm_add_sq_real, horth]; ring

private theorem norm_add_neg_mean_allOnesVec_sq (d : ℕ) (x : EuclideanSpace ℝ (Fin (d + 1))) :
    ‖x + (-(∑ j, x j) / ((d : ℝ) + 1)) • allOnesVec d‖ ^ 2 =
      ‖Euclidean.meanCenterProj d x‖ ^ 2 := by
  rw [norm_add_smul_allOnesVec_sq]
  have hzero : (x - (Euclidean.meanCenterProj d x : EuclideanSpace ℝ (Fin (d + 1)))) +
      (-(∑ j, x j) / ((d : ℝ) + 1)) • allOnesVec d = 0 := by
    ext r
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, allOnesVec_apply,
      mul_one, Euclidean.coe_meanCenterProj_apply, PiLp.zero_apply]
    ring
  rw [hzero, norm_zero]; norm_num

private theorem dist_sq_le_norm_add_intCast_smul (d : ℕ)
    (w : EuclideanSpace ℝ (Fin (d + 1))) (m : Fin (d + 1) → ℤ) (c : ℝ) :
    Euclidean.permutohedralLatticeDist d (Euclidean.meanCenterProj d w) ^ 2 ≤
      ‖w + (WithLp.toLp 2 fun r ↦ (m r : ℝ)) + c • allOnesVec d‖ ^ 2 := by
  let mVec : EuclideanSpace ℝ (Fin (d + 1)) := WithLp.toLp 2 fun r ↦ (m r : ℝ)
  have hy_mem : -Euclidean.meanCenterProj d mVec ∈ Euclidean.permutohedralLattice d :=
    (Euclidean.permutohedralLattice d).neg_mem
      (Euclidean.meanCenterProj_intCast_mem_permutohedralLattice d m)
  have hsub : (Euclidean.meanCenterProj d (w + mVec) : EuclideanSpace ℝ (Fin (d + 1))) =
      ((Euclidean.meanCenterProj d w - (-Euclidean.meanCenterProj d mVec) :
        Euclidean.zeroSumHyperplane d) : EuclideanSpace ℝ (Fin (d + 1))) := by
    rw [map_add, sub_neg_eq_add, Submodule.coe_add]
  have hdist : Euclidean.permutohedralLatticeDist d (Euclidean.meanCenterProj d w) ≤
      ‖Euclidean.meanCenterProj d (w + mVec)‖ := by
    change Euclidean.permutohedralLatticeDist d (Euclidean.meanCenterProj d w) ≤
      ‖(Euclidean.meanCenterProj d (w + mVec) : EuclideanSpace ℝ (Fin (d + 1)))‖
    rw [hsub]
    exact Euclidean.permutohedralLatticeDist_le_norm_sub d (Euclidean.meanCenterProj d w)
      ⟨-Euclidean.meanCenterProj d mVec, hy_mem⟩
  have hge : ‖Euclidean.meanCenterProj d (w + mVec)‖ ^ 2 ≤
      ‖w + mVec + c • allOnesVec d‖ ^ 2 := by
    rw [norm_add_smul_allOnesVec_sq]
    linarith [sq_nonneg ‖(w + mVec - (Euclidean.meanCenterProj d (w + mVec) :
      EuclideanSpace ℝ (Fin (d + 1)))) + c • allOnesVec d‖]
  exact ((sq_le_sq₀ (Euclidean.permutohedralLatticeDist_nonneg _ _)
    (norm_nonneg _)).2 hdist).trans hge

private def signInt (n : ℕ) (i : Fin (2 ^ (n - 1))) (k : Fin n) : ℤ :=
  if k.val = n - 1 then 1 else if Nat.testBit i.val k.val then 1 else -1

private theorem coe_signInt (n : ℕ) (i : Fin (2 ^ (n - 1))) (k : Fin n) :
    (signInt n i k : ℝ) = hypercubeDirection n i k := by
  rw [signInt, hypercubeDirection_apply]; split_ifs <;> norm_num

private theorem signInt_mul_self (n : ℕ) (i : Fin (2 ^ (n - 1))) (k : Fin n) :
    signInt n i k * signInt n i k = 1 := by rw [signInt]; split_ifs <;> norm_num

private theorem sum_filter_eq_sum_orderEmb {n m : ℕ} (S : Finset (Fin n)) (hc : S.card = m + 1)
    (g : Fin n → ℝ) : ∑ k ∈ S, g k = ∑ r : Fin (m + 1), g (S.orderEmbOfFin hc r) :=
  (Finset.sum_coe_sort S g).symm.trans
    (Equiv.sum_comp (S.orderIsoOfFin hc).toEquiv fun x : S ↦ g x.1).symm

private abbrev sameDim (n : ℕ) (i j : Fin (2 ^ (n - 1))) : ℕ :=
  (hypercubeSameIndices n i j).card - 1

private abbrev diffDim (n : ℕ) (i j : Fin (2 ^ (n - 1))) : ℕ :=
  (hypercubeDiffIndices n i j).card - 1

private theorem sameDim_add_one (n : ℕ) [NeZero n] (i j : Fin (2 ^ (n - 1))) :
    sameDim n i j + 1 = (hypercubeSameIndices n i j).card :=
  Nat.sub_add_cancel (card_hypercubeSameIndices_pos n i j)

private theorem diffDim_add_one (n : ℕ) [NeZero n] {i j : Fin (2 ^ (n - 1))} (hij : i ≠ j) :
    diffDim n i j + 1 = (hypercubeDiffIndices n i j).card :=
  Nat.sub_add_cancel (card_hypercubeDiffIndices_pos n hij)

private noncomputable def sameComponentVec (n : ℕ) [NeZero n]
    (u : Fin (2 ^ (n - 1)) → EuclideanSpace ℝ (Fin n)) (i j : Fin (2 ^ (n - 1))) :
    EuclideanSpace ℝ (Fin (sameDim n i j + 1)) :=
  WithLp.toLp 2 fun r ↦ hypercubeSameVec n u i j (r.cast (sameDim_add_one n i j))

private noncomputable def diffComponentVec (n : ℕ) [NeZero n]
    (u : Fin (2 ^ (n - 1)) → EuclideanSpace ℝ (Fin n)) {i j : Fin (2 ^ (n - 1))} (hij : i ≠ j) :
    EuclideanSpace ℝ (Fin (diffDim n i j + 1)) :=
  WithLp.toLp 2 fun r ↦ hypercubeDiffVec n u i j (r.cast (diffDim_add_one n hij))

private theorem hypercubePairMinDist_sq_components (n : ℕ) [NeZero n]
    (u : Fin (2 ^ (n - 1)) → EuclideanSpace ℝ (Fin n)) {i j : Fin (2 ^ (n - 1))} (hij : i ≠ j) :
    hypercubePairMinDist n u i j hij ^ 2 =
      Euclidean.permutohedralLatticeDist (sameDim n i j)
          (Euclidean.meanCenterProj (sameDim n i j) (sameComponentVec n u i j)) ^ 2 +
        Euclidean.permutohedralLatticeDist (diffDim n i j)
          (Euclidean.meanCenterProj (diffDim n i j) (diffComponentVec n u hij)) ^ 2 :=
  hypercubePairMinDist_sq n u i j hij

private theorem norm_sub_lines_sq_decomp (n : ℕ) [NeZero n]
    (u : Fin (2 ^ (n - 1)) → EuclideanSpace ℝ (Fin n))
    {i j : Fin (2 ^ (n - 1))} (hij : i ≠ j) (z₁ z₂ : Fin n → ℤ) (t₁ t₂ : ℝ) :
    let m : Fin n → ℤ := fun k ↦ signInt n i k * (z₁ k - z₂ k)
    let m₁ : EuclideanSpace ℝ (Fin (sameDim n i j + 1)) :=
      WithLp.toLp 2 fun r ↦
        (m ((hypercubeSameIndices n i j).orderEmbOfFin (sameDim_add_one n i j).symm r) : ℝ)
    let m₂ : EuclideanSpace ℝ (Fin (diffDim n i j + 1)) :=
      WithLp.toLp 2 fun r ↦
        (m ((hypercubeDiffIndices n i j).orderEmbOfFin (diffDim_add_one n hij).symm r) : ℝ)
    let p := u i + (WithLp.toLp 2 fun k ↦ (z₁ k : ℝ)) + t₁ • hypercubeDirection n i
    let q := u j + (WithLp.toLp 2 fun k ↦ (z₂ k : ℝ)) + t₂ • hypercubeDirection n j
    ‖p - q‖ ^ 2 = ‖sameComponentVec n u i j + m₁ + (t₁ - t₂) • allOnesVec (sameDim n i j)‖ ^ 2 +
      ‖diffComponentVec n u hij + m₂ + (t₁ + t₂) • allOnesVec (diffDim n i j)‖ ^ 2 := by
  intro m m₁ m₂ p q
  have hpart : (∑ k : Fin n, (p k - q k) ^ 2) =
      (∑ k ∈ hypercubeSameIndices n i j, (p k - q k) ^ 2) +
        (∑ k ∈ hypercubeDiffIndices n i j, (p k - q k) ^ 2) := by
    have hdiff_eq : hypercubeDiffIndices n i j =
        Finset.univ.filter (fun k : Fin n ↦ ¬ (k ∈ hypercubeSameIndices n i j)) := by
      ext k; simp only [mem_hypercubeDiffIndices_iff, Finset.mem_filter, Finset.mem_univ,
        true_and, mem_hypercubeSameIndices_iff]
    rw [hypercubeSameIndices_def, hdiff_eq]
    simpa [hypercubeSameIndices_def] using
      (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
        (fun k ↦ k.val = n - 1 ∨ Nat.testBit i.val k.val = Nat.testBit j.val k.val)
        (fun k ↦ (p k - q k) ^ 2)).symm
  have hcoord : ∀ (k : Fin n) (s : ℝ), hypercubeDirection n i k * hypercubeDirection n j k = s →
      (p k - q k) ^ 2 =
        (hypercubeDirection n i k * (u i k - u j k) + (m k : ℝ) + (t₁ - s * t₂)) ^ 2 := by
    intro k s hs
    rw [show (p k - q k) ^ 2 = (hypercubeDirection n i k * (p k - q k)) ^ 2 by
      rw [mul_pow, hypercubeDirection_apply_sq_eq_one, one_mul]]
    congr 1
    have hmul1 := hypercubeDirection_mul_self n i k
    have hm_coe : (m k : ℝ) = hypercubeDirection n i k * ((z₁ k : ℝ) - (z₂ k : ℝ)) := by
      simp only [m, Int.cast_mul, Int.cast_sub, coe_signInt]
    simp only [p, q, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hm_coe]
    linear_combination t₁ * hmul1 - t₂ * hs
  have hs1 : (∑ k ∈ hypercubeSameIndices n i j, (p k - q k) ^ 2) =
      ∑ k ∈ hypercubeSameIndices n i j,
        (hypercubeDirection n i k * (u i k - u j k) + (m k : ℝ) + (t₁ - t₂)) ^ 2 :=
    Finset.sum_congr rfl fun k hk ↦ by
      simpa using hcoord k 1 (hypercubeDirection_mul_of_mem_same hk)
  have hs2 : (∑ k ∈ hypercubeDiffIndices n i j, (p k - q k) ^ 2) =
      ∑ k ∈ hypercubeDiffIndices n i j,
        (hypercubeDirection n i k * (u i k - u j k) + (m k : ℝ) + (t₁ + t₂)) ^ 2 :=
    Finset.sum_congr rfl fun k hk ↦ by
      simpa [sub_neg_eq_add] using hcoord k (-1) (hypercubeDirection_mul_of_mem_diff hk)
  rw [EuclideanSpace.real_norm_sq_eq]; simp_rw [PiLp.sub_apply]
  rw [hpart, hs1, hs2,
    sum_filter_eq_sum_orderEmb (hypercubeSameIndices n i j) (sameDim_add_one n i j).symm,
    sum_filter_eq_sum_orderEmb (hypercubeDiffIndices n i j) (diffDim_add_one n hij).symm,
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  congr 1 <;> refine Finset.sum_congr rfl fun r _ ↦ ?_
  · have hemb : (hypercubeSameIndices n i j).orderEmbOfFin rfl
        (r.cast (sameDim_add_one n i j)) =
        (hypercubeSameIndices n i j).orderEmbOfFin (sameDim_add_one n i j).symm r := by simp
    simp only [sameComponentVec, m₁, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      allOnesVec_apply, mul_one, hypercubeSameVec_apply, hemb]
  · have hemb : (hypercubeDiffIndices n i j).orderEmbOfFin rfl
        (r.cast (diffDim_add_one n hij)) =
        (hypercubeDiffIndices n i j).orderEmbOfFin (diffDim_add_one n hij).symm r := by simp
    simp only [diffComponentVec, m₂, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      allOnesVec_apply, mul_one, hypercubeDiffVec_apply, hemb]

/-- Every pair of points `p ∈ hypercubeLineFamily n u i` and `q ∈ hypercubeLineFamily n u j`
(`i ≠ j`) has Euclidean distance at least `hypercubePairMinDist n u i j hij`. -/
theorem hypercubePairMinDist_le_norm_sub {n : ℕ} [NeZero n]
    {u : Fin (2 ^ (n - 1)) → EuclideanSpace ℝ (Fin n)} {i j : Fin (2 ^ (n - 1))} (hij : i ≠ j)
    {p q : EuclideanSpace ℝ (Fin n)}
    (hp : p ∈ hypercubeLineFamily n u i) (hq : q ∈ hypercubeLineFamily n u j) :
    hypercubePairMinDist n u i j hij ≤ ‖p - q‖ := by
  rw [mem_hypercubeLineFamily_iff] at hp hq
  obtain ⟨z₁, t₁, rfl⟩ := hp; obtain ⟨z₂, t₂, rfl⟩ := hq
  let m : Fin n → ℤ := fun k ↦ signInt n i k * (z₁ k - z₂ k)
  let m₁Vec : Fin (sameDim n i j + 1) → ℤ :=
    fun r ↦ m ((hypercubeSameIndices n i j).orderEmbOfFin (sameDim_add_one n i j).symm r)
  let m₂Vec : Fin (diffDim n i j + 1) → ℤ :=
    fun r ↦ m ((hypercubeDiffIndices n i j).orderEmbOfFin (diffDim_add_one n hij).symm r)
  have hdecomp := norm_sub_lines_sq_decomp n u hij z₁ z₂ t₁ t₂
  dsimp only at hdecomp
  have hsq : hypercubePairMinDist n u i j hij ^ 2 ≤
      ‖u i + (WithLp.toLp 2 fun k ↦ (z₁ k : ℝ)) + t₁ • hypercubeDirection n i -
        (u j + (WithLp.toLp 2 fun k ↦ (z₂ k : ℝ)) + t₂ • hypercubeDirection n j)‖ ^ 2 := by
    rw [hypercubePairMinDist_sq_components, hdecomp]
    exact add_le_add
      (dist_sq_le_norm_add_intCast_smul (sameDim n i j)
        (sameComponentVec n u i j) m₁Vec (t₁ - t₂))
      (dist_sq_le_norm_add_intCast_smul (diffDim n i j)
        (diffComponentVec n u hij) m₂Vec (t₁ + t₂))
  exact (sq_le_sq₀ (hypercubePairMinDist_nonneg n u i j hij) (norm_nonneg _)).1 hsq

/-- Attainment of `hypercubePairMinDist`: there exist points `p ∈ hypercubeLineFamily n u i` and
`q ∈ hypercubeLineFamily n u j` achieving `‖p - q‖ = hypercubePairMinDist n u i j hij`. -/
theorem exists_mem_hypercubeLineFamily_norm_sub_eq (n : ℕ) [NeZero n]
    (u : Fin (2 ^ (n - 1)) → EuclideanSpace ℝ (Fin n)) (i j : Fin (2 ^ (n - 1))) (hij : i ≠ j) :
    ∃ p ∈ hypercubeLineFamily n u i, ∃ q ∈ hypercubeLineFamily n u j,
      ‖p - q‖ = hypercubePairMinDist n u i j hij := by
  let w₁ := sameComponentVec n u i j
  let w₂ := diffComponentVec n u hij
  obtain ⟨y₁, hy₁⟩ := Euclidean.exists_mem_permutohedralLattice_norm_sub_eq (sameDim n i j)
    (Euclidean.meanCenterProj (sameDim n i j) w₁)
  obtain ⟨y₂, hy₂⟩ := Euclidean.exists_mem_permutohedralLattice_norm_sub_eq (diffDim n i j)
    (Euclidean.meanCenterProj (diffDim n i j) w₂)
  obtain ⟨m₁Vec, hm₁⟩ := Euclidean.exists_mem_permutohedralLattice_coords_eq
    ((Euclidean.permutohedralLattice (sameDim n i j)).neg_mem y₁.2)
  obtain ⟨m₂Vec, hm₂⟩ := Euclidean.exists_mem_permutohedralLattice_coords_eq
    ((Euclidean.permutohedralLattice (diffDim n i j)).neg_mem y₂.2)
  let e₁ : Fin (sameDim n i j + 1) ≃ hypercubeSameIndices n i j :=
    (Fin.castOrderIso (sameDim_add_one n i j)).toEquiv.trans
      ((hypercubeSameIndices n i j).orderIsoOfFin rfl).toEquiv
  let e₂ : Fin (diffDim n i j + 1) ≃ hypercubeDiffIndices n i j :=
    (Fin.castOrderIso (diffDim_add_one n hij)).toEquiv.trans
      ((hypercubeDiffIndices n i j).orderIsoOfFin rfl).toEquiv
  let m : Fin n → ℤ := fun k ↦
    if hk : k ∈ hypercubeSameIndices n i j then m₁Vec (e₁.symm ⟨k, hk⟩)
    else m₂Vec (e₂.symm ⟨k, by
      rw [mem_hypercubeDiffIndices_iff]; intro heq
      exact hk ((mem_hypercubeSameIndices_iff n i j k).2 heq)⟩)
  let z₁ : Fin n → ℤ := fun k ↦ signInt n i k * m k
  let z₂ : Fin n → ℤ := fun _ ↦ 0
  let m₁ : EuclideanSpace ℝ (Fin (sameDim n i j + 1)) := WithLp.toLp 2 fun r ↦ (m₁Vec r : ℝ)
  let m₂ : EuclideanSpace ℝ (Fin (diffDim n i j + 1)) := WithLp.toLp 2 fun r ↦ (m₂Vec r : ℝ)
  let α : ℝ := -(∑ r, (w₁ + m₁) r) / ((sameDim n i j : ℝ) + 1)
  let β : ℝ := -(∑ r, (w₂ + m₂) r) / ((diffDim n i j : ℝ) + 1)
  let t₁ : ℝ := (α + β) / 2
  let t₂ : ℝ := (β - α) / 2
  let pPt := u i + (WithLp.toLp 2 fun k ↦ (z₁ k : ℝ)) + t₁ • hypercubeDirection n i
  let qPt := u j + (WithLp.toLp 2 fun k ↦ (z₂ k : ℝ)) + t₂ • hypercubeDirection n j
  refine ⟨pPt, (mem_hypercubeLineFamily_iff n u i _).2 ⟨z₁, t₁, rfl⟩,
    qPt, (mem_hypercubeLineFamily_iff n u j _).2 ⟨z₂, t₂, rfl⟩, ?_⟩
  have hm_eq : ∀ k : Fin n, signInt n i k * (z₁ k - z₂ k) = m k := fun k ↦ by
    simp only [z₁, z₂, sub_zero, ← mul_assoc, signInt_mul_self, one_mul]
  have hm₁_eq : (WithLp.toLp 2 fun r ↦
      ((signInt n i ((hypercubeSameIndices n i j).orderEmbOfFin (sameDim_add_one n i j).symm r) *
        (z₁ ((hypercubeSameIndices n i j).orderEmbOfFin (sameDim_add_one n i j).symm r) -
          z₂ ((hypercubeSameIndices n i j).orderEmbOfFin
            (sameDim_add_one n i j).symm r)) : ℤ) : ℝ)) = m₁ := by
    ext r; simp only [hm_eq]
    have hemb : (hypercubeSameIndices n i j).orderEmbOfFin (sameDim_add_one n i j).symm r =
        (e₁ r : Fin n) := by
      change (hypercubeSameIndices n i j).orderEmbOfFin (sameDim_add_one n i j).symm r =
        (hypercubeSameIndices n i j).orderEmbOfFin rfl (r.cast (sameDim_add_one n i j))
      simp
    simp only [m, hemb, (e₁ r).2, ↓reduceDIte, m₁]
    exact congrArg (fun t ↦ (m₁Vec t : ℝ)) (Equiv.symm_apply_apply e₁ r)
  have hm₂_eq : (WithLp.toLp 2 fun r ↦
      ((signInt n i ((hypercubeDiffIndices n i j).orderEmbOfFin (diffDim_add_one n hij).symm r) *
        (z₁ ((hypercubeDiffIndices n i j).orderEmbOfFin (diffDim_add_one n hij).symm r) -
          z₂ ((hypercubeDiffIndices n i j).orderEmbOfFin
            (diffDim_add_one n hij).symm r)) : ℤ) : ℝ)) = m₂ := by
    ext r; simp only [hm_eq]
    have hemb : (hypercubeDiffIndices n i j).orderEmbOfFin (diffDim_add_one n hij).symm r =
        (e₂ r : Fin n) := by
      change (hypercubeDiffIndices n i j).orderEmbOfFin (diffDim_add_one n hij).symm r =
        (hypercubeDiffIndices n i j).orderEmbOfFin rfl (r.cast (diffDim_add_one n hij))
      simp
    have hnot : (e₂ r : Fin n) ∉ hypercubeSameIndices n i j := fun hmem ↦
      absurd ((mem_hypercubeSameIndices_iff n i j _).1 hmem)
        ((mem_hypercubeDiffIndices_iff n i j _).1 (e₂ r).2)
    simp only [m, hemb, hnot, ↓reduceDIte, m₂]
    exact congrArg (fun t ↦ (m₂Vec t : ℝ)) (Equiv.symm_apply_apply e₂ r)
  have hy₁_eq : Euclidean.meanCenterProj (sameDim n i j) m₁ = -y₁ := by
    ext r; rw [Euclidean.coe_meanCenterProj_apply, Submodule.coe_neg, PiLp.neg_apply]
    simpa [m₁] using (hm₁ r).symm
  have hy₂_eq : Euclidean.meanCenterProj (diffDim n i j) m₂ = -y₂ := by
    ext r; rw [Euclidean.coe_meanCenterProj_apply, Submodule.coe_neg, PiLp.neg_apply]
    simpa [m₂] using (hm₂ r).symm
  have h1 : ‖w₁ + m₁ + (t₁ - t₂) • allOnesVec (sameDim n i j)‖ ^ 2 =
      Euclidean.permutohedralLatticeDist (sameDim n i j)
        (Euclidean.meanCenterProj (sameDim n i j) w₁) ^ 2 := by
    rw [show t₁ - t₂ = α by dsimp [t₁, t₂]; ring, norm_add_neg_mean_allOnesVec_sq, ← hy₁]
    congr 2; ext r
    rw [map_add, hy₁_eq, Submodule.coe_add, Submodule.coe_neg, Submodule.coe_sub, PiLp.add_apply,
      PiLp.neg_apply, PiLp.sub_apply, sub_eq_add_neg]
  have h2 : ‖w₂ + m₂ + (t₁ + t₂) • allOnesVec (diffDim n i j)‖ ^ 2 =
      Euclidean.permutohedralLatticeDist (diffDim n i j)
        (Euclidean.meanCenterProj (diffDim n i j) w₂) ^ 2 := by
    rw [show t₁ + t₂ = β by dsimp [t₁, t₂]; ring, norm_add_neg_mean_allOnesVec_sq, ← hy₂]
    congr 2; ext r
    rw [map_add, hy₂_eq, Submodule.coe_add, Submodule.coe_neg, Submodule.coe_sub, PiLp.add_apply,
      PiLp.neg_apply, PiLp.sub_apply, sub_eq_add_neg]
  have hsq : ‖pPt - qPt‖ ^ 2 = hypercubePairMinDist n u i j hij ^ 2 := by
    have hdecomp := norm_sub_lines_sq_decomp n u hij z₁ z₂ t₁ t₂
    change ‖pPt - qPt‖ ^ 2 = _ at hdecomp
    rw [hdecomp, hm₁_eq, hm₂_eq, h1, h2, hypercubePairMinDist_sq_components]
  exact (sq_eq_sq₀ (norm_nonneg _) (hypercubePairMinDist_nonneg n u i j hij)).1 hsq

/-- Characterization of `hypercubePairMinDist n u i j hij` as the infimum of Euclidean distances
between points of `hypercubeLineFamily n u i` and `hypercubeLineFamily n u j`. -/
theorem hypercubePairMinDist_eq_sInf (n : ℕ) [NeZero n]
    (u : Fin (2 ^ (n - 1)) → EuclideanSpace ℝ (Fin n)) (i j : Fin (2 ^ (n - 1))) (hij : i ≠ j) :
    hypercubePairMinDist n u i j hij =
      sInf {‖p - q‖ | (p ∈ hypercubeLineFamily n u i) (q ∈ hypercubeLineFamily n u j)} := by
  obtain ⟨p₀, hp₀, q₀, hq₀, hpq₀⟩ := exists_mem_hypercubeLineFamily_norm_sub_eq n u i j hij
  refine le_antisymm ?_ ?_
  · refine le_csInf ⟨‖p₀ - q₀‖, p₀, hp₀, q₀, hq₀, rfl⟩ ?_
    rintro _ ⟨p, hp, q, hq, rfl⟩; exact hypercubePairMinDist_le_norm_sub hij hp hq
  · rw [← hpq₀]
    exact csInf_le ⟨0, fun _ ⟨_, _, _, _, hr⟩ ↦ hr ▸ norm_nonneg _⟩ ⟨p₀, hp₀, q₀, hq₀, rfl⟩

end SkewLineDistance

end Papers.arxiv_2408_07112

end
