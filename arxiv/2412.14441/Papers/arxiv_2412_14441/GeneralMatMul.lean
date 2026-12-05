module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quentin F. Stout, "Fine-Grained Computation
   in 3-Space: Matrix Multiplication and Graph Problems", arXiv:2412.14441,
   https://arxiv.org/abs/2412.14441. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2412_14441.MeshModel
public import Papers.arxiv_2412_14441.LowerBounds
public import Papers.arxiv_2412_14441.Routing
public import Papers.arxiv_2412_14441.Sim2DTo3D
public import Papers.arxiv_2412_14441.LeafMatMul
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3.2 (Theorem 1): General `(⊕, ⊗)` Matrix Multiplication in 3-Space (Algorithm A)

This module formalizes **Algorithm A** and **Theorem 1** (`thm:3dgenmult`) from Quentin F. Stout,
"Fine-Grained Computation in 3-Space: Matrix Multiplication and Graph Problems"
(`arXiv:2412.14441`):

* For any `α ∈ [2, 9/4]` and any `n × n` matrices over any carrier `β` with associative `⊕` and
  arbitrary `⊗`, Algorithm A runs on a 3-D mesh of size `Θ(n^α)` (side length `L(n)` with
  `L(n)^3 = Θ(n^α)`) and computes their general `(⊕, ⊗)` matrix product in `Θ(n^(3 - α))` steps.
* At `α = 9/4`, the running time is `Θ(n^(3/4))`, which is optimal over 3-D meshes of arbitrary
  size by `generalMatMul_universal_lower_bound_3D_rpow`.

## Main definitions

* `Papers.arxiv_2412_14441.slabCoord`: recursive octant-slab embedding of a `2^h * b^3` square
  matrix into a `2^h * b^2` 3-D mesh.
* `Papers.arxiv_2412_14441.algAMatMul`: recursive Algorithm A on `AlgebraicMesh3D (2^h * b^2)`.
* `Papers.arxiv_2412_14441.algAH`, `Papers.arxiv_2412_14441.algAB`,
  `Papers.arxiv_2412_14441.algASide`, `Papers.arxiv_2412_14441.algAPos`,
  `Papers.arxiv_2412_14441.algAMatMulForN`: parameterized Algorithm A for arbitrary `n` and
  `α ∈ [2, 9/4]`.

## Main results

* `Papers.arxiv_2412_14441.steps_algAMatMul_le` and `Papers.arxiv_2412_14441.run_algAMatMul`:
  exactness and `≤ 517 * b^3 + 148 * (2^h * b^2)` step bound for recursive Algorithm A.
* `Papers.arxiv_2412_14441.theorem_1_general_matmul_3d`: Theorem 1 (`thm:3dgenmult`) — exact
  general `(⊕, ⊗)` matrix multiplication on a `Θ(n^α)` 3-D mesh in `Θ(n^(3 - α))` time for every
  `2 ≤ α ≤ 9/4`.
* `Papers.arxiv_2412_14441.theorem_1_optimal_three_fourths`: optimality of `Θ(n^(3/4))` at
  `α = 9/4` over 3-D meshes of any size.
-/

public section

namespace Papers.arxiv_2412_14441

/-! ### `foldOpt` Splitting and Padding Lemmas -/

private theorem foldOpt_append {α : Type*} (opAdd : α → α → α)
    (hassoc : ∀ a b c, opAdd (opAdd a b) c = opAdd a (opAdd b c))
    {m₁ m₂ : ℕ} (f : Fin (m₁ + m₂) → Option α) :
    foldOpt opAdd f =
      optAdd opAdd
        (foldOpt opAdd (fun k : Fin m₁ => f ⟨k.val, by omega⟩))
        (foldOpt opAdd (fun k : Fin m₂ => f ⟨m₁ + k.val, by omega⟩)) := by
  rw [foldOpt_add hassoc f]
  rfl

private theorem foldOpt_pad_none {α : Type*} (opAdd : α → α → α) :
    ∀ {n M : ℕ} (hn : n ≤ M) (f : Fin M → Option α),
      (∀ k : Fin M, n ≤ k.val → f k = none) →
      foldOpt opAdd f = foldOpt opAdd (fun k : Fin n => f ⟨k.val, lt_of_lt_of_le k.isLt hn⟩)
  | n, 0, hn, f, _ => by
    have hn0 : n = 0 := by omega
    subst hn0; rfl
  | n, M + 1, hn, f, hzero => by
    by_cases hlt : n ≤ M
    · rw [foldOpt_succ, hzero (Fin.last M) (by simp; omega), optAdd_none_right]
      exact foldOpt_pad_none opAdd hlt (fun k => f k.castSucc)
        (fun k hk => hzero k.castSucc (by simpa using hk))
    · have heq : n = M + 1 := by omega
      subst heq
      exact foldOpt_congr opAdd (fun _ => rfl)

/-- Pad an `n × n` matrix with `none` entries up to `M × M` (`n ≤ M`). -/
@[expose] def padOptMat {n M : ℕ} (_hn : n ≤ M) {α : Type*}
    (A : Matrix (Fin n) (Fin n) α) : Matrix (Fin M) (Fin M) (Option α) :=
  fun i j =>
    if hi : i.val < n then
      if hj : j.val < n then some (A ⟨i.val, hi⟩ ⟨j.val, hj⟩) else none
    else none

/-- Multiplication of `none`-padded matrices agrees on the top-left `n × n` block with
`generalMatMulOpt`. -/
theorem generalMatMulOptMat_padOptMat {n M : ℕ} (hn : n ≤ M) {α : Type*}
    (opAdd opMul : α → α → α) (A B : Matrix (Fin n) (Fin n) α) (i j : Fin n) :
    generalMatMulOptMat opAdd opMul (padOptMat hn A) (padOptMat hn B)
        ⟨i.val, lt_of_lt_of_le i.isLt hn⟩ ⟨j.val, lt_of_lt_of_le j.isLt hn⟩ =
      generalMatMulOpt opAdd opMul A B i j := by
  rw [generalMatMulOptMat_apply, generalMatMulOpt_apply, foldOpt_pad_none opAdd hn]
  · refine foldOpt_congr opAdd fun k => ?_
    simp [padOptMat, i.isLt, j.isLt, k.isLt]
  · intro k hk
    have hnot : ¬ k.val < n := by omega
    simp [padOptMat, hnot]

/-! ### Recursive Octant-Slab Layout and Explicit Octant Permutations -/

/-- Recursive slab layout embedding a `(2^h * b^3) × (2^h * b^3)` matrix into a
`(2^h * b^2) × (2^h * b^2) × (2^h * b^2)` 3-D mesh. At `h = 0` it uses `embed2DTo3D`; at `h + 1`
quadrant `(bi, bj)` is placed in octant `(bi, bj, 0)`. -/
def slabCoord : (h b : ℕ) → (0 < b) →
    Fin (2 ^ h * b ^ 3) → Fin (2 ^ h * b ^ 3) → Coord3D (2 ^ h * b ^ 2)
  | 0, b, hb, i, j =>
    let p := embed2DTo3D b hb (⟨i.val, by simpa using i.isLt⟩, ⟨j.val, by simpa using j.isLt⟩)
    (⟨p.1.val, by simp⟩,
     ⟨p.2.1.val, by simp⟩,
     ⟨p.2.2.val, by simp⟩)
  | h + 1, b, hb, i, j =>
    let M := 2 ^ h * b ^ 3
    let S := 2 ^ h * b ^ 2
    have hM : 0 < M := by positivity
    let bi : Fin 2 := ⟨i.val / M, Nat.div_lt_of_lt_mul (by
      calc i.val < 2 ^ (h + 1) * b ^ 3 := i.isLt
        _ = M * 2 := by dsimp [M]; ring)⟩
    let bj : Fin 2 := ⟨j.val / M, Nat.div_lt_of_lt_mul (by
      calc j.val < 2 ^ (h + 1) * b ^ 3 := j.isLt
        _ = M * 2 := by dsimp [M]; ring)⟩
    let lp := slabCoord h b hb ⟨i.val % M, Nat.mod_lt _ hM⟩ ⟨j.val % M, Nat.mod_lt _ hM⟩
    have h2S : 0 + 2 * S ≤ 2 ^ (h + 1) * b ^ 2 := by
      have : 2 * S = 2 ^ (h + 1) * b ^ 2 := by dsimp [S]; ring
      omega
    gridCoord3D 0 0 0 ⟨h2S, h2S, h2S⟩ (bi, bj, 0) lp

/-- `slabCoord h b hb` is injective as a matrix-entry placement into `Coord3D (2^h * b^2)`. -/
theorem slabCoord_injective : ∀ (h b : ℕ) (hb : 0 < b),
    Function.Injective (fun ij : Fin (2 ^ h * b ^ 3) × Fin (2 ^ h * b ^ 3) =>
      slabCoord h b hb ij.1 ij.2)
  | 0, b, hb => by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hEq
    have hp : embed2DTo3D b hb
        (⟨i₁.val, by simpa using i₁.isLt⟩, ⟨j₁.val, by simpa using j₁.isLt⟩) =
        embed2DTo3D b hb
        (⟨i₂.val, by simpa using i₂.isLt⟩, ⟨j₂.val, by simpa using j₂.isLt⟩) := by
      dsimp only [slabCoord] at hEq
      refine Prod.ext (Fin.ext (congrArg (fun x : Coord3D (2 ^ 0 * b ^ 2) => x.1.val) hEq))
        (Prod.ext (Fin.ext (congrArg (fun x : Coord3D (2 ^ 0 * b ^ 2) => x.2.1.val) hEq))
          (Fin.ext (congrArg (fun x : Coord3D (2 ^ 0 * b ^ 2) => x.2.2.val) hEq)))
    have hc := (embed2DTo3D b hb).injective hp
    exact Prod.ext (Fin.ext (congrArg (fun x : Coord2D (b ^ 3) => x.1.val) hc))
      (Fin.ext (congrArg (fun x : Coord2D (b ^ 3) => x.2.val) hc))
  | h + 1, b, hb => by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hEq
    let M := 2 ^ h * b ^ 3
    let S := 2 ^ h * b ^ 2
    have hM : 0 < M := by positivity
    have hS : 0 < S := by positivity
    dsimp only [slabCoord] at hEq
    have hx := congrArg (fun p : Coord3D (2 ^ (h + 1) * b ^ 2) => p.1.val) hEq
    have hy := congrArg (fun p : Coord3D (2 ^ (h + 1) * b ^ 2) => p.2.1.val) hEq
    have hz := congrArg (fun p : Coord3D (2 ^ (h + 1) * b ^ 2) => p.2.2.val) hEq
    simp only [gridCoord3D_fst_val, gridCoord3D_snd_fst_val, gridCoord3D_snd_snd_val,
      zero_add] at hx hy hz
    set lp₁ := slabCoord h b hb ⟨i₁.val % M, Nat.mod_lt _ hM⟩ ⟨j₁.val % M, Nat.mod_lt _ hM⟩
    set lp₂ := slabCoord h b hb ⟨i₂.val % M, Nat.mod_lt _ hM⟩ ⟨j₂.val % M, Nat.mod_lt _ hM⟩
    have hbi : i₁.val / M = i₂.val / M := by
      have hdiv := congrArg (· / S) hx
      rw [Nat.add_comm _ lp₁.1.val, Nat.add_mul_div_right _ _ hS, Nat.div_eq_of_lt lp₁.1.isLt,
        zero_add, Nat.add_comm _ lp₂.1.val, Nat.add_mul_div_right _ _ hS,
        Nat.div_eq_of_lt lp₂.1.isLt, zero_add] at hdiv
      exact hdiv
    have hbj : j₁.val / M = j₂.val / M := by
      have hdiv := congrArg (· / S) hy
      rw [Nat.add_comm _ lp₁.2.1.val, Nat.add_mul_div_right _ _ hS, Nat.div_eq_of_lt lp₁.2.1.isLt,
        zero_add, Nat.add_comm _ lp₂.2.1.val, Nat.add_mul_div_right _ _ hS,
        Nat.div_eq_of_lt lp₂.2.1.isLt, zero_add] at hdiv
      exact hdiv
    have hlp : lp₁ = lp₂ := by
      have hlx : lp₁.1.val = lp₂.1.val := by
        have hmod := congrArg (· % S) hx
        rw [Nat.add_comm _ lp₁.1.val, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt lp₁.1.isLt,
          Nat.add_comm _ lp₂.1.val, Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt lp₂.1.isLt] at hmod
        exact hmod
      have hly : lp₁.2.1.val = lp₂.2.1.val := by
        have hmod := congrArg (· % S) hy
        rw [Nat.add_comm _ lp₁.2.1.val, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt lp₁.2.1.isLt,
          Nat.add_comm _ lp₂.2.1.val, Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt lp₂.2.1.isLt] at hmod
        exact hmod
      have hlz : lp₁.2.2.val = lp₂.2.2.val := by simpa using hz
      exact Prod.ext (Fin.ext hlx) (Prod.ext (Fin.ext hly) (Fin.ext hlz))
    have hrem := slabCoord_injective h b hb
      (a₁ := (⟨i₁.val % M, Nat.mod_lt _ hM⟩, ⟨j₁.val % M, Nat.mod_lt _ hM⟩))
      (a₂ := (⟨i₂.val % M, Nat.mod_lt _ hM⟩, ⟨j₂.val % M, Nat.mod_lt _ hM⟩)) hlp
    have hri : i₁.val % M = i₂.val % M := congrArg (fun x => x.1.val) hrem
    have hrj : j₁.val % M = j₂.val % M := congrArg (fun x => x.2.val) hrem
    exact Prod.ext
      (Fin.ext (by rw [← Nat.div_add_mod i₁.val M, ← Nat.div_add_mod i₂.val M, hbi, hri]))
      (Fin.ext (by rw [← Nat.div_add_mod j₁.val M, ← Nat.div_add_mod j₂.val M, hbj, hrj]))

/-- Component-wise injectivity of `slabCoord h b hb`. -/
theorem slabCoord_inj {h b : ℕ} {hb : 0 < b}
    {i₁ j₁ i₂ j₂ : Fin (2 ^ h * b ^ 3)}
    (hEq : slabCoord h b hb i₁ j₁ = slabCoord h b hb i₂ j₂) : i₁ = i₂ ∧ j₁ = j₂ :=
  Prod.mk.inj (slabCoord_injective h b hb (a₁ := (i₁, j₁)) (a₂ := (i₂, j₂)) hEq)

private def octantBlock {S : ℕ} (p : Coord3D (2 * S)) : Coord3D 2 :=
  (⟨p.1.val / S, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq p.1.isLt (Nat.mul_comm 2 S))⟩,
   ⟨p.2.1.val / S, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq p.2.1.isLt (Nat.mul_comm 2 S))⟩,
   ⟨p.2.2.val / S, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq p.2.2.isLt (Nat.mul_comm 2 S))⟩)

private def octantLocal {S : ℕ} (hS : 0 < S) (p : Coord3D (2 * S)) : Coord3D S :=
  (⟨p.1.val % S, Nat.mod_lt _ hS⟩, ⟨p.2.1.val % S, Nat.mod_lt _ hS⟩,
   ⟨p.2.2.val % S, Nat.mod_lt _ hS⟩)

private theorem octantBlock_gridCoord3D {S : ℕ} (hS : 0 < S) (b : Coord3D 2) (lp : Coord3D S) :
    octantBlock (gridCoord3D (L := 2 * S) 0 0 0 ⟨by omega, by omega, by omega⟩ b lp) = b := by
  have hdiv : ∀ (u : Fin 2) (v : Fin S), (0 + u.val * S + v.val) / S = u.val := fun u v => by
    rw [Nat.zero_add, Nat.add_comm, Nat.add_mul_div_right _ _ hS, Nat.div_eq_of_lt v.isLt,
      zero_add]
  refine Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Fin.ext ?_))
  · simpa only [octantBlock, gridCoord3D_fst_val] using hdiv b.1 lp.1
  · simpa only [octantBlock, gridCoord3D_snd_fst_val] using hdiv b.2.1 lp.2.1
  · simpa only [octantBlock, gridCoord3D_snd_snd_val] using hdiv b.2.2 lp.2.2

private theorem octantLocal_gridCoord3D {S : ℕ} (hS : 0 < S) (b : Coord3D 2) (lp : Coord3D S) :
    octantLocal hS (gridCoord3D (L := 2 * S) 0 0 0 ⟨by omega, by omega, by omega⟩ b lp) = lp := by
  have hmod : ∀ (u : Fin 2) (v : Fin S), (0 + u.val * S + v.val) % S = v.val := fun u v => by
    rw [Nat.zero_add, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt v.isLt]
  refine Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Fin.ext ?_))
  · simpa only [octantLocal, gridCoord3D_fst_val] using hmod b.1 lp.1
  · simpa only [octantLocal, gridCoord3D_snd_fst_val] using hmod b.2.1 lp.2.1
  · simpa only [octantLocal, gridCoord3D_snd_snd_val] using hmod b.2.2 lp.2.2

private theorem gridCoord3D_octantBlock_octantLocal {S : ℕ} (hS : 0 < S) (p : Coord3D (2 * S)) :
    gridCoord3D 0 0 0 ⟨by omega, by omega, by omega⟩ (octantBlock p) (octantLocal hS p) = p := by
  refine Prod.ext (Fin.ext ?_) (Prod.ext (Fin.ext ?_) (Fin.ext ?_))
  · simp only [gridCoord3D_fst_val, octantBlock, octantLocal, Nat.zero_add, Nat.mul_comm _ S,
      Nat.div_add_mod]
  · simp only [gridCoord3D_snd_fst_val, octantBlock, octantLocal, Nat.zero_add, Nat.mul_comm _ S,
      Nat.div_add_mod]
  · simp only [gridCoord3D_snd_snd_val, octantBlock, octantLocal, Nat.zero_add, Nat.mul_comm _ S,
      Nat.div_add_mod]

/-- Lift any permutation `π` of the 8 octants `Coord3D 2` to a permutation of `Coord3D (2 * S)`
preserving local coordinates inside each octant. -/
private def octantPerm (S : ℕ) (hS : 0 < S) (π : Equiv.Perm (Coord3D 2)) :
    Equiv.Perm (Coord3D (2 * S)) where
  toFun p :=
    gridCoord3D 0 0 0 ⟨by omega, by omega, by omega⟩ (π (octantBlock p)) (octantLocal hS p)
  invFun p :=
    gridCoord3D 0 0 0 ⟨by omega, by omega, by omega⟩ (π.symm (octantBlock p)) (octantLocal hS p)
  left_inv p := by
    dsimp only
    rw [octantBlock_gridCoord3D hS, octantLocal_gridCoord3D hS, Equiv.symm_apply_apply]
    exact gridCoord3D_octantBlock_octantLocal hS p
  right_inv p := by
    dsimp only
    rw [octantBlock_gridCoord3D hS, octantLocal_gridCoord3D hS, Equiv.apply_symm_apply]
    exact gridCoord3D_octantBlock_octantLocal hS p

private theorem octantPerm_symm_gridCoord3D {S : ℕ} (hS : 0 < S) (π : Equiv.Perm (Coord3D 2))
    (b : Coord3D 2) (lp : Coord3D S) :
    (octantPerm S hS π).symm (gridCoord3D 0 0 0 ⟨by omega, by omega, by omega⟩ b lp) =
      gridCoord3D 0 0 0 ⟨by omega, by omega, by omega⟩ (π.symm b) lp := by
  rw [Equiv.symm_apply_eq]
  dsimp only [octantPerm, Equiv.coe_fn_mk]
  rw [octantBlock_gridCoord3D hS, octantLocal_gridCoord3D hS, Equiv.apply_symm_apply]

private def flipBit (x : Fin 2) : Fin 2 := ⟨1 - x.val, by omega⟩

private theorem flipBit_invol (x : Fin 2) : flipBit (flipBit x) = x :=
  Fin.ext (by dsimp [flipBit]; omega)

private def permOctA0 : Equiv.Perm (Coord3D 2) where
  toFun p := (p.1, p.2.2, p.2.1)
  invFun p := (p.1, p.2.2, p.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

private def permOctA1 : Equiv.Perm (Coord3D 2) where
  toFun p := (p.1, flipBit p.2.2, p.2.1)
  invFun p := (p.1, p.2.2, flipBit p.2.1)
  left_inv p := Prod.ext rfl (Prod.ext rfl (flipBit_invol p.2.2))
  right_inv p := Prod.ext rfl (Prod.ext (flipBit_invol p.2.1) rfl)

private def permOctB0 : Equiv.Perm (Coord3D 2) where
  toFun p := (p.2.2, p.2.1, p.1)
  invFun p := (p.2.2, p.2.1, p.1)
  left_inv _ := rfl
  right_inv _ := rfl

private def permOctB1 : Equiv.Perm (Coord3D 2) where
  toFun p := (flipBit p.2.2, p.2.1, p.1)
  invFun p := (p.2.2, p.2.1, flipBit p.1)
  left_inv p := Prod.ext rfl (Prod.ext rfl (flipBit_invol p.2.2))
  right_inv p := Prod.ext (flipBit_invol p.1) (Prod.ext rfl rfl)

private def permOctSwapZ : Equiv.Perm (Coord3D 2) where
  toFun p := (p.1, p.2.1, flipBit p.2.2)
  invFun p := (p.1, p.2.1, flipBit p.2.2)
  left_inv p := Prod.ext rfl (Prod.ext rfl (flipBit_invol p.2.2))
  right_inv p := Prod.ext rfl (Prod.ext rfl (flipBit_invol p.2.2))

/-- Cast the side length of an `AlgebraicMesh3D` along an equality `L₁ = L₂`. -/
private def castAlg3D {L₁ L₂ R opBudget : ℕ} (h : L₁ = L₂) (P : AlgebraicMesh3D L₁ R opBudget) :
    AlgebraicMesh3D L₂ R opBudget :=
  h ▸ P

/-! ### Recursive Algorithm A -/

/-- Construct a 1-step purely local `AlgebraicMesh3D` with zero multiplications. -/
private def localAlg3D {L R opBudget : ℕ} (f : Coord3D L → Fin R → AlgOp Dir3D R)
    (hnomul : ∀ p r, (f p r).isMul = false) : AlgebraicMesh3D L R opBudget where
  steps := 1
  prog := fun _ p r => f p r
  mul_budget := fun _ p => by
    refine (Finset.card_le_card (t := ∅) ?_).trans (Nat.zero_le _)
    intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hnomul p r, Bool.false_eq_true] at hr

private theorem run_localAlg3D {L R opBudget : ℕ} (f : Coord3D L → Fin R → AlgOp Dir3D R)
    (hnomul : ∀ p r, (f p r).isMul = false) {α : Type*} (opAdd opMul : α → α → α)
    (cfg : Coord3D L → Fin R → Option α) (p : Coord3D L) (r : Fin R) :
    ((localAlg3D (opBudget := opBudget) f hnomul).toMesh3D opAdd opMul).run cfg p r =
      evalAlgOp opAdd opMul (cfg p) (fun d => (neighbor3D p d).map cfg) (f p r) := by
  rw [Mesh3D.run_eq_runSteps, AlgebraicMesh3D.steps_toMesh3D,
    show (localAlg3D (opBudget := opBudget) f hnomul).steps = 1 by rfl,
    Mesh3D.runSteps_succ, Mesh3D.runSteps_zero, Mesh3D.step_apply, AlgebraicMesh3D.trans_toMesh3D]
  rfl

/-- Algorithm A (Section 3.2, Figure "Algorithm A"): recursive 3-D general `(⊕, ⊗)` matrix
multiplication of `(2^h * b^3) × (2^h * b^3)` matrices on a `(2^h * b^2)`-sided 3-D mesh
(60 registers, multiplication budget 9). Inputs `A` and `B` reside in registers `0` and `1` at
`slabCoord h b hb i j`; output `A × B` is written to register `2` at `slabCoord h b hb i j`. -/
noncomputable def algAMatMul : (h b : ℕ) → (0 < b) → AlgebraicMesh3D (2 ^ h * b ^ 2) 60 9
  | 0, b, hb => castAlg3D (by ring) (leafMatMul3D b hb)
  | h + 1, b, hb =>
    let S := 2 ^ h * b ^ 2
    have hS : 0 < S := by positivity
    have hL : 2 * S = 2 ^ (h + 1) * b ^ 2 := by dsimp [S]; ring
    let dupAB : AlgebraicMesh3D (2 * S) 60 9 :=
      localAlg3D (fun _ r =>
        if r = 3 then .load (.self 0) else if r = 4 then .load (.self 1) else .load (.self r))
        (fun _ r => by split_ifs <;> rfl)
    let rA0 : AlgebraicMesh3D (2 * S) 60 9 :=
      AlgebraicMesh3D.routePermRegs (octantPerm S hS permOctA0) (fun r => decide (r = 0))
    let rA1 : AlgebraicMesh3D (2 * S) 60 9 :=
      AlgebraicMesh3D.routePermRegs (octantPerm S hS permOctA1) (fun r => decide (r = 3))
    let rB0 : AlgebraicMesh3D (2 * S) 60 9 :=
      AlgebraicMesh3D.routePermRegs (octantPerm S hS permOctB0) (fun r => decide (r = 1))
    let rB1 : AlgebraicMesh3D (2 * S) 60 9 :=
      AlgebraicMesh3D.routePermRegs (octantPerm S hS permOctB1) (fun r => decide (r = 4))
    let mergeAB : AlgebraicMesh3D (2 * S) 60 9 :=
      localAlg3D (fun p r =>
        if r = 0 then (if p.2.1.val / S = 0 then .load (.self 0) else .load (.self 3))
        else if r = 1 then (if p.1.val / S = 0 then .load (.self 1) else .load (.self 4))
        else .load (.self r))
        (fun p r => by split_ifs <;> rfl)
    let sub := algAMatMul h b hb
    let parSub : AlgebraicMesh3D (2 * S) 60 9 :=
      AlgebraicMesh3D.parallelGrid 0 0 0 sub.steps (fun _ : Coord3D 2 => sub)
    let copyC : AlgebraicMesh3D (2 * S) 60 9 :=
      localAlg3D (fun _ r => if r = 3 then .load (.self 2) else .load (.self r))
        (fun _ r => by split_ifs <;> rfl)
    let rC : AlgebraicMesh3D (2 * S) 60 9 :=
      AlgebraicMesh3D.routePermRegs (octantPerm S hS permOctSwapZ) (fun r => decide (r = 3))
    let addC : AlgebraicMesh3D (2 * S) 60 9 :=
      localAlg3D (fun _ r => if r = 2 then .add (.self 2) (.self 3) else .load (.self r))
        (fun _ r => by split_ifs <;> rfl)
    let combined :=
      ((((((((dupAB.seq rA0).seq rA1).seq rB0).seq rB1).seq mergeAB).seq parSub).seq copyC).seq
        rC).seq addC
    castAlg3D hL combined

private theorem steps_castAlg3D {L₁ L₂ R opBudget : ℕ} (h : L₁ = L₂)
    (P : AlgebraicMesh3D L₁ R opBudget) : (castAlg3D h P).steps = P.steps := by
  subst h; rfl

/-- Step count bound for Algorithm A: `≤ 517 * b^3 + 148 * (2^h * b^2)`. -/
theorem steps_algAMatMul_le : ∀ (h b : ℕ) (hb : 0 < b),
    (algAMatMul h b hb).steps ≤ 517 * b ^ 3 + 148 * (2 ^ h * b ^ 2)
  | 0, b, hb => by
    dsimp only [algAMatMul]
    rw [steps_castAlg3D]
    exact (steps_leafMatMul3D_le b hb).trans (Nat.le_add_right _ _)
  | h + 1, b, hb => by
    dsimp only [algAMatMul]
    rw [steps_castAlg3D]
    simp only [AlgebraicMesh3D.steps_seq, AlgebraicMesh3D.steps_routePermRegs,
      AlgebraicMesh3D.steps_parallelGrid]
    have hloc : ∀ {L R opBudget : ℕ} (f : Coord3D L → Fin R → AlgOp Dir3D R)
        (hn : ∀ p r, (f p r).isMul = false),
        (localAlg3D (opBudget := opBudget) f hn).steps = 1 := fun _ _ => rfl
    simp only [hloc]
    have ih := steps_algAMatMul_le h b hb
    have hS1 : 1 ≤ 2 ^ h * b ^ 2 :=
      Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos hb)
    have hpow : 2 ^ (h + 1) * b ^ 2 = 2 * (2 ^ h * b ^ 2) := by ring
    omega

/-- Exactness of recursive Algorithm A on `Option α`-valued matrices for any associative `opAdd`
and arbitrary `opMul`. -/
theorem run_algAMatMul_opt : ∀ (h b : ℕ) (hb : 0 < b) {α : Type*} (opAdd opMul : α → α → α),
    (∀ x y z, opAdd (opAdd x y) z = opAdd x (opAdd y z)) →
    ∀ (A B : Matrix (Fin (2 ^ h * b ^ 3)) (Fin (2 ^ h * b ^ 3)) (Option α))
      (cfg : Coord3D (2 ^ h * b ^ 2) → Fin 60 → Option α),
      (∀ i j, cfg (slabCoord h b hb i j) 0 = A i j) →
      (∀ i j, cfg (slabCoord h b hb i j) 1 = B i j) →
      ∀ i j,
        ((algAMatMul h b hb).toMesh3D opAdd opMul).run cfg (slabCoord h b hb i j) 2 =
          generalMatMulOptMat opAdd opMul A B i j
  | 0, b, hb, α, opAdd, opMul, _, A, B, cfg, hA, hB, i, j => by
    have h1 : b ^ 2 = 2 ^ 0 * b ^ 2 := by ring
    have h3 : b ^ 3 = 2 ^ 0 * b ^ 3 := by ring
    dsimp only [algAMatMul, castAlg3D]
    let e2 : Coord3D (b ^ 2) ≃ Coord3D (2 ^ 0 * b ^ 2) :=
      Equiv.prodCongr (finCongr h1) (Equiv.prodCongr (finCongr h1) (finCongr h1))
    have hcast : ∀ {L₁ L₂ : ℕ} (hl : L₁ = L₂) (P : AlgebraicMesh3D L₁ 60 9)
        (c : Coord3D L₂ → Fin 60 → Option α) (p : Coord3D L₁),
        ((hl ▸ P : AlgebraicMesh3D L₂ 60 9).toMesh3D opAdd opMul).run c (hl ▸ p) 2 =
          (P.toMesh3D opAdd opMul).run (fun q => c (hl ▸ q)) p 2 := by
      intro L₁ L₂ hl; subst hl; intro _ _ _; rfl
    have hpt : (h1 ▸ embed2DTo3D b hb (⟨i.val, by simpa using i.isLt⟩,
        ⟨j.val, by simpa using j.isLt⟩) : Coord3D (2 ^ 0 * b ^ 2)) = slabCoord 0 b hb i j := by
      have hcoord : ∀ {L₁ L₂ : ℕ} (hl : L₁ = L₂) (q : Coord3D L₁),
          (hl ▸ q : Coord3D L₂) =
            (⟨q.1.val, hl ▸ q.1.isLt⟩, ⟨q.2.1.val, hl ▸ q.2.1.isLt⟩,
             ⟨q.2.2.val, hl ▸ q.2.2.isLt⟩) := by
        intro L₁ L₂ hl; subst hl; intro _; rfl
      rw [hcoord h1]; rfl
    rw [← hpt, hcast h1]
    let A' : Matrix (Fin (b ^ 3)) (Fin (b ^ 3)) (Option α) :=
      fun r c => A ⟨r.val, by simp⟩ ⟨c.val, by simp⟩
    let B' : Matrix (Fin (b ^ 3)) (Fin (b ^ 3)) (Option α) :=
      fun r c => B ⟨r.val, by simp⟩ ⟨c.val, by simp⟩
    have hA' : ∀ r c : Fin (b ^ 3), cfg (h1 ▸ embed2DTo3D b hb (r, c)) 0 = A' r c := by
      intro r c
      have heq : (h1 ▸ embed2DTo3D b hb (r, c) : Coord3D (2 ^ 0 * b ^ 2)) =
          slabCoord 0 b hb ⟨r.val, by simp⟩ ⟨c.val, by simp⟩ := by
        have hcoord : ∀ {L₁ L₂ : ℕ} (hl : L₁ = L₂) (q : Coord3D L₁),
            (hl ▸ q : Coord3D L₂) =
              (⟨q.1.val, hl ▸ q.1.isLt⟩, ⟨q.2.1.val, hl ▸ q.2.1.isLt⟩,
               ⟨q.2.2.val, hl ▸ q.2.2.isLt⟩) := by
          intro L₁ L₂ hl; subst hl; intro _; rfl
        rw [hcoord h1]; rfl
      rw [heq]; exact hA _ _
    have hB' : ∀ r c : Fin (b ^ 3), cfg (h1 ▸ embed2DTo3D b hb (r, c)) 1 = B' r c := by
      intro r c
      have heq : (h1 ▸ embed2DTo3D b hb (r, c) : Coord3D (2 ^ 0 * b ^ 2)) =
          slabCoord 0 b hb ⟨r.val, by simp⟩ ⟨c.val, by simp⟩ := by
        have hcoord : ∀ {L₁ L₂ : ℕ} (hl : L₁ = L₂) (q : Coord3D L₁),
            (hl ▸ q : Coord3D L₂) =
              (⟨q.1.val, hl ▸ q.1.isLt⟩, ⟨q.2.1.val, hl ▸ q.2.1.isLt⟩,
               ⟨q.2.2.val, hl ▸ q.2.2.isLt⟩) := by
          intro L₁ L₂ hl; subst hl; intro _; rfl
        rw [hcoord h1]; rfl
      rw [heq]; exact hB _ _
    rw [run_leafMatMul3D_opt hb opAdd opMul A' B' _ hA' hB']
    have hfc : ∀ {a c : ℕ} (hac : a = c) (f : Fin a → Option α) (g : Fin c → Option α),
        (∀ k : Fin a, f k = g (finCongr hac k)) → foldOpt opAdd f = foldOpt opAdd g := by
      intro a c hac; subst hac; intro f g hfg; exact foldOpt_congr opAdd hfg
    exact hfc h3 _ _ (fun _ => rfl)
  | h + 1, b, hb, α, opAdd, opMul, hassoc, A, B, cfg, hA, hB, i, j => by
    let M := 2 ^ h * b ^ 3
    let S := 2 ^ h * b ^ 2
    have hM : 0 < M := by positivity
    have hS : 0 < S := by positivity
    have hL : 2 * S = 2 ^ (h + 1) * b ^ 2 := by dsimp [S]; ring
    have hcast : ∀ {L₁ L₂ : ℕ} (hl : L₁ = L₂) (P : AlgebraicMesh3D L₁ 60 9)
        (c : Coord3D L₂ → Fin 60 → Option α) (p : Coord3D L₁),
        ((hl ▸ P : AlgebraicMesh3D L₂ 60 9).toMesh3D opAdd opMul).run c (hl ▸ p) 2 =
          (P.toMesh3D opAdd opMul).run (fun q => c (hl ▸ q)) p 2 := by
      intro L₁ L₂ hl; subst hl; intro _ _ _; rfl
    have hcoord : ∀ {L₁ L₂ : ℕ} (hl : L₁ = L₂) (q : Coord3D L₁),
        (hl ▸ q : Coord3D L₂) =
          (⟨q.1.val, hl ▸ q.1.isLt⟩, ⟨q.2.1.val, hl ▸ q.2.1.isLt⟩,
           ⟨q.2.2.val, hl ▸ q.2.2.isLt⟩) := by
      intro L₁ L₂ hl; subst hl; intro _; rfl
    let bi : Fin 2 := ⟨i.val / M, Nat.div_lt_of_lt_mul (by
      calc i.val < 2 ^ (h + 1) * b ^ 3 := i.isLt
        _ = M * 2 := by dsimp [M]; ring)⟩
    let bj : Fin 2 := ⟨j.val / M, Nat.div_lt_of_lt_mul (by
      calc j.val < 2 ^ (h + 1) * b ^ 3 := j.isLt
        _ = M * 2 := by dsimp [M]; ring)⟩
    let li : Fin M := ⟨i.val % M, Nat.mod_lt _ hM⟩
    let lj : Fin M := ⟨j.val % M, Nat.mod_lt _ hM⟩
    let gPt : Coord3D 2 → Coord3D S → Coord3D (2 * S) :=
      fun oct lp => gridCoord3D 0 0 0 ⟨by omega, by omega, by omega⟩ oct lp
    have h2S : 0 + 2 * S ≤ 2 ^ (h + 1) * b ^ 2 := by omega
    have hptEq : ∀ (oct : Coord3D 2) (lp : Coord3D S),
        (hL ▸ gPt oct lp : Coord3D (2 ^ (h + 1) * b ^ 2)) =
          gridCoord3D 0 0 0 ⟨h2S, h2S, h2S⟩ oct lp := by
      intro oct lp; rw [hcoord hL]; rfl
    have hslabEq : ∀ (qi qj : Fin 2) (ri rj : Fin M),
        (hL ▸ gPt (qi, qj, 0) (slabCoord h b hb ri rj) : Coord3D (2 ^ (h + 1) * b ^ 2)) =
          slabCoord (h + 1) b hb
            ⟨qi.val * M + ri.val, by
              calc qi.val * M + ri.val < qi.val * M + M := by omega
                _ = (qi.val + 1) * M := by ring
                _ ≤ 2 * M := Nat.mul_le_mul_right M qi.isLt
                _ = 2 ^ (h + 1) * b ^ 3 := by dsimp [M]; ring⟩
            ⟨qj.val * M + rj.val, by
              calc qj.val * M + rj.val < qj.val * M + M := by omega
                _ = (qj.val + 1) * M := by ring
                _ ≤ 2 * M := Nat.mul_le_mul_right M qj.isLt
                _ = 2 ^ (h + 1) * b ^ 3 := by dsimp [M]; ring⟩ := by
      intro qi qj ri rj
      rw [hptEq]
      dsimp only [slabCoord]
      have hdi : (qi.val * M + ri.val) / M = qi.val := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hM, Nat.div_eq_of_lt ri.isLt, zero_add]
      have hmi : (qi.val * M + ri.val) % M = ri.val := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ri.isLt]
      have hdj : (qj.val * M + rj.val) / M = qj.val := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hM, Nat.div_eq_of_lt rj.isLt, zero_add]
      have hmj : (qj.val * M + rj.val) % M = rj.val := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt rj.isLt]
      have hqi' : (⟨(qi.val * M + ri.val) / M, by omega⟩ : Fin 2) = qi := Fin.ext hdi
      have hqj' : (⟨(qj.val * M + rj.val) / M, by omega⟩ : Fin 2) = qj := Fin.ext hdj
      have hri' : (⟨(qi.val * M + ri.val) % M, Nat.mod_lt _ hM⟩ : Fin M) = ri := Fin.ext hmi
      have hrj' : (⟨(qj.val * M + rj.val) % M, Nat.mod_lt _ hM⟩ : Fin M) = rj := Fin.ext hmj
      exact congrArg₂ (gridCoord3D 0 0 0 _)
        (Prod.ext hqi'.symm (Prod.ext hqj'.symm rfl))
        (congrArg₂ (slabCoord h b hb) hri'.symm hrj'.symm)
    have htarget : (hL ▸ gPt (bi, bj, 0) (slabCoord h b hb li lj) :
        Coord3D (2 ^ (h + 1) * b ^ 2)) = slabCoord (h + 1) b hb i j := by
      rw [hptEq]; rfl
    rw [← htarget]
    dsimp only [algAMatMul, castAlg3D]
    rw [hcast hL]
    set cfg0 : Coord3D (2 * S) → Fin 60 → Option α := fun q => cfg (hL ▸ q)
    simp only [AlgebraicMesh3D.toMesh3D_seq, Mesh3D.run_seq]
    -- Trace the 5 routing phases and local steps cleanly.
    set c1 := ((localAlg3D (L := 2 * S) (R := 60) (opBudget := 9)
      (fun _ r => if r = 3 then .load (.self 0) else if r = 4 then .load (.self 1) else
        .load (.self r)) (fun _ r => by split_ifs <;> rfl)).toMesh3D opAdd opMul).run cfg0
    have hc1 : ∀ q, c1 q 0 = cfg0 q 0 ∧ c1 q 3 = cfg0 q 0 ∧
        c1 q 1 = cfg0 q 1 ∧ c1 q 4 = cfg0 q 1 := fun q => by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> (dsimp only [c1]; rw [run_localAlg3D]; simp)
    set c2 := ((AlgebraicMesh3D.routePermRegs (opBudget := 9) (octantPerm S hS permOctA0)
      (fun r => decide (r = 0))).toMesh3D opAdd opMul).run c1
    set c3 := ((AlgebraicMesh3D.routePermRegs (opBudget := 9) (octantPerm S hS permOctA1)
      (fun r => decide (r = 3))).toMesh3D opAdd opMul).run c2
    set c4 := ((AlgebraicMesh3D.routePermRegs (opBudget := 9) (octantPerm S hS permOctB0)
      (fun r => decide (r = 1))).toMesh3D opAdd opMul).run c3
    set c5 := ((AlgebraicMesh3D.routePermRegs (opBudget := 9) (octantPerm S hS permOctB1)
      (fun r => decide (r = 4))).toMesh3D opAdd opMul).run c4
    have hc5_0 : ∀ oct lp, c5 (gPt oct lp) 0 = cfg0 (gPt (oct.1, oct.2.2, oct.2.1) lp) 0 := by
      intro oct lp
      simp only [c5, c4, c3, c2, AlgebraicMesh3D.run_routePermRegs, decide_false, decide_true,
        Bool.false_eq_true, ite_false, ite_true, Fin.reduceEq]
      rw [octantPerm_symm_gridCoord3D hS permOctA0 oct lp]
      exact (hc1 _).1
    have hc5_3 : ∀ oct lp, c5 (gPt oct lp) 3 =
        cfg0 (gPt (oct.1, oct.2.2, flipBit oct.2.1) lp) 0 := by
      intro oct lp
      simp only [c5, c4, c3, c2, AlgebraicMesh3D.run_routePermRegs, decide_false, decide_true,
        Bool.false_eq_true, ite_false, ite_true, Fin.reduceEq]
      rw [octantPerm_symm_gridCoord3D hS permOctA1 oct lp]
      exact (hc1 _).2.1
    have hc5_1 : ∀ oct lp, c5 (gPt oct lp) 1 = cfg0 (gPt (oct.2.2, oct.2.1, oct.1) lp) 1 := by
      intro oct lp
      simp only [c5, c4, c3, c2, AlgebraicMesh3D.run_routePermRegs, decide_false, decide_true,
        Bool.false_eq_true, ite_false, ite_true, Fin.reduceEq]
      rw [octantPerm_symm_gridCoord3D hS permOctB0 oct lp]
      exact (hc1 _).2.2.1
    have hc5_4 : ∀ oct lp, c5 (gPt oct lp) 4 =
        cfg0 (gPt (oct.2.2, oct.2.1, flipBit oct.1) lp) 1 := by
      intro oct lp
      simp only [c5, c4, c3, c2, AlgebraicMesh3D.run_routePermRegs, decide_false, decide_true,
        Bool.false_eq_true, ite_false, ite_true, Fin.reduceEq]
      rw [octantPerm_symm_gridCoord3D hS permOctB1 oct lp]
      exact (hc1 _).2.2.2
    set c6 := ((localAlg3D (L := 2 * S) (R := 60) (opBudget := 9)
      (fun p r =>
        if r = 0 then (if p.2.1.val / S = 0 then .load (.self 0) else .load (.self 3))
        else if r = 1 then (if p.1.val / S = 0 then .load (.self 1) else .load (.self 4))
        else .load (.self r))
      (fun p r => by split_ifs <;> rfl)).toMesh3D opAdd opMul).run c5
    have hdivS : ∀ (u : Fin 2) (v : Fin S), (0 + u.val * S + v.val) / S = u.val := fun u v => by
      rw [Nat.zero_add, Nat.add_comm, Nat.add_mul_div_right _ _ hS, Nat.div_eq_of_lt v.isLt,
        zero_add]
    have hc6_0 : ∀ (oa ob oc : Fin 2) (lp : Coord3D S),
        c6 (gPt (oa, ob, oc) lp) 0 = cfg0 (gPt (oa, oc, 0) lp) 0 := by
      intro oa ob oc lp
      dsimp only [c6]
      rw [run_localAlg3D]
      have hby : (gPt (oa, ob, oc) lp).2.1.val / S = ob.val := hdivS ob lp.2.1
      rw [hby]
      fin_cases ob
      · simp only [Fin.zero_eta, ite_true, evalAlgOp_load, evalSrc_self]
        exact hc5_0 (oa, 0, oc) lp
      · simp only [Fin.mk_one, Nat.one_ne_zero, ite_true, ite_false, evalAlgOp_load, evalSrc_self]
        have hf : flipBit 1 = 0 := Fin.ext (by decide)
        simpa [hf] using hc5_3 (oa, 1, oc) lp
    have hc6_1 : ∀ (oa ob oc : Fin 2) (lp : Coord3D S),
        c6 (gPt (oa, ob, oc) lp) 1 = cfg0 (gPt (oc, ob, 0) lp) 1 := by
      intro oa ob oc lp
      dsimp only [c6]
      rw [run_localAlg3D]
      have hbx : (gPt (oa, ob, oc) lp).1.val / S = oa.val := hdivS oa lp.1
      rw [hbx]
      fin_cases oa
      · simp only [Fin.zero_eta, Fin.reduceEq, ite_false, ite_true, evalAlgOp_load, evalSrc_self]
        exact hc5_1 (0, ob, oc) lp
      · simp only [Fin.mk_one, Fin.reduceEq, Nat.one_ne_zero, ite_false, ite_true,
          evalAlgOp_load, evalSrc_self]
        have hf : flipBit 1 = 0 := Fin.ext (by decide)
        simpa [hf] using hc5_4 (1, ob, oc) lp
    -- Submatrix slices `subA oa oc` and `subB oc ob`.
    let mkIdx : Fin 2 → Fin M → Fin (2 ^ (h + 1) * b ^ 3) := fun q r =>
      ⟨q.val * M + r.val, by
        calc q.val * M + r.val < q.val * M + M := by omega
          _ = (q.val + 1) * M := by ring
          _ ≤ 2 * M := Nat.mul_le_mul_right M q.isLt
          _ = 2 ^ (h + 1) * b ^ 3 := by dsimp [M]; ring⟩
    let subA : Fin 2 → Fin 2 → Matrix (Fin M) (Fin M) (Option α) :=
      fun oa oc ri rk => A (mkIdx oa ri) (mkIdx oc rk)
    let subB : Fin 2 → Fin 2 → Matrix (Fin M) (Fin M) (Option α) :=
      fun oc ob rk rj => B (mkIdx oc rk) (mkIdx ob rj)
    -- Apply `parallelGrid` + inductive hypothesis on every octant `(oa, ob, oc)`.
    set c7 := ((AlgebraicMesh3D.parallelGrid (L := 2 * S) 0 0 0 (algAMatMul h b hb).steps
      (fun _ : Coord3D 2 => algAMatMul h b hb)).toMesh3D opAdd opMul).run c6
    have hc7 : ∀ (oa ob oc : Fin 2) (ri rj : Fin M),
        c7 (gPt (oa, ob, oc) (slabCoord h b hb ri rj)) 2 =
          generalMatMulOptMat opAdd opMul (subA oa oc) (subB oc ob) ri rj := by
      intro oa ob oc ri rj
      dsimp only [c7]
      rw [Mesh3D.run_eq_runSteps, AlgebraicMesh3D.steps_toMesh3D,
        AlgebraicMesh3D.steps_parallelGrid, AlgebraicMesh3D.toMesh3D_parallelGrid]
      have hpg := (Mesh3D.runSteps_parallelGrid (L := 2 * S) (M := 2) (S := S) 0 0 0
        ⟨by omega, by omega, by omega⟩ (algAMatMul h b hb).steps
        (fun _ : Coord3D 2 => (algAMatMul h b hb).toMesh3D opAdd opMul)
        (algAMatMul h b hb).steps c6).1 (oa, ob, oc) (slabCoord h b hb ri rj)
      rw [hpg, ← AlgebraicMesh3D.steps_toMesh3D (P := algAMatMul h b hb) (opAdd := opAdd)
        (opMul := opMul), ← Mesh3D.run_eq_runSteps]
      change ((algAMatMul h b hb).toMesh3D opAdd opMul).run
        (fun lp => c6 (gPt (oa, ob, oc) lp)) (slabCoord h b hb ri rj) 2 = _
      refine run_algAMatMul_opt h b hb opAdd opMul hassoc (subA oa oc) (subB oc ob)
        (fun lp => c6 (gPt (oa, ob, oc) lp)) ?_ ?_ ri rj
      · intro r c
        rw [hc6_0 oa ob oc (slabCoord h b hb r c)]
        dsimp only [cfg0]
        rw [hslabEq oa oc r c]
        exact hA (mkIdx oa r) (mkIdx oc c)
      · intro r c
        rw [hc6_1 oa ob oc (slabCoord h b hb r c)]
        dsimp only [cfg0]
        rw [hslabEq oc ob r c]
        exact hB (mkIdx oc r) (mkIdx ob c)
    -- Trace `copyC`, `rC` (`permOctSwapZ`), and `addC`.
    set c8 := ((localAlg3D (L := 2 * S) (R := 60) (opBudget := 9)
      (fun _ r => if r = 3 then .load (.self 2) else .load (.self r))
      (fun _ r => by split_ifs <;> rfl)).toMesh3D opAdd opMul).run c7
    have hc8_2 : ∀ q, c8 q 2 = c7 q 2 := fun q => by
      dsimp only [c8]; rw [run_localAlg3D]; simp
    have hc8_3 : ∀ q, c8 q 3 = c7 q 2 := fun q => by
      dsimp only [c8]; rw [run_localAlg3D]; simp
    set c9 := ((AlgebraicMesh3D.routePermRegs (opBudget := 9) (octantPerm S hS permOctSwapZ)
      (fun r => decide (r = 3))).toMesh3D opAdd opMul).run c8
    have hc9_2 : c9 (gPt (bi, bj, 0) (slabCoord h b hb li lj)) 2 =
        generalMatMulOptMat opAdd opMul (subA bi 0) (subB 0 bj) li lj := by
      simp only [c9, AlgebraicMesh3D.run_routePermRegs, Fin.reduceEq, decide_false,
        Bool.false_eq_true, ite_false]
      rw [hc8_2, hc7 bi bj 0 li lj]
    have hc9_3 : c9 (gPt (bi, bj, 0) (slabCoord h b hb li lj)) 3 =
        generalMatMulOptMat opAdd opMul (subA bi 1) (subB 1 bj) li lj := by
      simp only [c9, AlgebraicMesh3D.run_routePermRegs, decide_true, ite_true]
      rw [octantPerm_symm_gridCoord3D hS permOctSwapZ (bi, bj, 0) (slabCoord h b hb li lj),
        hc8_3]
      have hf0 : flipBit 0 = 1 := Fin.ext (by decide)
      simpa [permOctSwapZ, hf0] using hc7 bi bj 1 li lj
    rw [run_localAlg3D]
    have heval : ∀ (s : Fin 60 → Option α) (nbr : Dir3D → Option (Fin 60 → Option α))
        (s₁ s₂ : SrcLoc Dir3D 60),
        evalAlgOp opAdd opMul s nbr (.add s₁ s₂) =
          optAdd opAdd (evalSrc s nbr s₁) (evalSrc s nbr s₂) := fun s nbr s₁ s₂ => by
      simp only [evalAlgOp_add]
      cases evalSrc s nbr s₁ <;> cases evalSrc s nbr s₂ <;> rfl
    simp only [ite_true, heval, evalSrc_self, hc9_2, hc9_3]
    -- Combine `bk = 0` and `bk = 1` via `foldOpt_append`.
    have hiEq : mkIdx bi li = i := Fin.ext (by
      dsimp only [mkIdx, bi, li]; rw [Nat.mul_comm, Nat.div_add_mod])
    have hjEq : mkIdx bj lj = j := Fin.ext (by
      dsimp only [mkIdx, bj, lj]; rw [Nat.mul_comm, Nat.div_add_mod])
    have h2M : 2 ^ (h + 1) * b ^ 3 = M + M := by dsimp [M]; ring
    have hfc : ∀ {a c : ℕ} (hac : a = c) (f : Fin a → Option α) (g : Fin c → Option α),
        (∀ k : Fin a, f k = g (finCongr hac k)) → foldOpt opAdd f = foldOpt opAdd g := by
      intro a c hac; subst hac; intro f g hfg; exact foldOpt_congr opAdd hfg
    rw [generalMatMulOptMat_apply, generalMatMulOptMat_apply, generalMatMulOptMat_apply]
    rw [hfc h2M (fun k => optMul opMul (A i k) (B k j))
      (fun k : Fin (M + M) => optMul opMul (A i ⟨k.val, by have := k.isLt; omega⟩)
        (B ⟨k.val, by have := k.isLt; omega⟩ j)) (fun _ => rfl),
      foldOpt_append opAdd hassoc]
    congr 1
    · refine foldOpt_congr opAdd fun k => ?_
      dsimp only [subA, subB]
      rw [hiEq, hjEq]
      have hk : mkIdx 0 k = ⟨k.val, by have := k.isLt; omega⟩ := Fin.ext (by simp [mkIdx])
      rw [hk]
    · refine foldOpt_congr opAdd fun k => ?_
      dsimp only [subA, subB]
      rw [hiEq, hjEq]
      have hk : mkIdx 1 k = ⟨M + k.val, by have := k.isLt; omega⟩ := Fin.ext (by simp [mkIdx])
      rw [hk]

/-! ### Parameterization for Arbitrary `n` and `α ∈ [2, 9/4]` (Theorem 1) -/

private theorem exists_algAB (h n : ℕ) : ∃ b : ℕ, 0 < b ∧ n ≤ 2 ^ h * b ^ 3 := by
  refine ⟨max n 1, by omega, ?_⟩
  have h1 : 1 ≤ 2 ^ h := Nat.one_le_pow h 2 (by omega)
  have h2 : n ≤ max n 1 := le_max_left n 1
  have h3 : max n 1 ≤ (max n 1) ^ 3 := by
    have hm : 1 ≤ max n 1 := le_max_right n 1
    calc max n 1 = max n 1 * 1 * 1 := by ring
      _ ≤ max n 1 * max n 1 * max n 1 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hm) hm
      _ = (max n 1) ^ 3 := by ring
  calc n ≤ 1 * (max n 1) ^ 3 := by omega
    _ ≤ 2 ^ h * (max n 1) ^ 3 := Nat.mul_le_mul_right _ h1

/-- Recursion depth `h(α, n) = ⌊(α - 2) log₂ n⌋` for Algorithm A. -/
noncomputable def algAH (α : ℝ) (n : ℕ) : ℕ :=
  if n ≤ 1 then 0 else Nat.floor ((α - 2) * Real.logb 2 (n : ℝ))

/-- Leaf tile parameter `b(α, n)`: minimal `b ≥ 1` with `n ≤ 2^(algAH α n) * b^3`. -/
noncomputable def algAB (α : ℝ) (n : ℕ) : ℕ :=
  Nat.find (exists_algAB (algAH α n) n)

private theorem algAB_pos (α : ℝ) (n : ℕ) : 0 < algAB α n :=
  (Nat.find_spec (exists_algAB (algAH α n) n)).1

private theorem le_algAM (α : ℝ) (n : ℕ) : n ≤ 2 ^ algAH α n * (algAB α n) ^ 3 :=
  (Nat.find_spec (exists_algAB (algAH α n) n)).2

/-- Side length `L(α, n) = 2^(algAH α n) * (algAB α n)^2` of the 3-D mesh for Algorithm A. -/
noncomputable abbrev algASide (α : ℝ) (n : ℕ) : ℕ :=
  2 ^ algAH α n * (algAB α n) ^ 2

/-- Input/output processor coordinate for matrix entry `(i, j)` in Algorithm A. -/
noncomputable def algAPos (α : ℝ) (n : ℕ) (ij : Fin n × Fin n) : Coord3D (algASide α n) :=
  slabCoord (algAH α n) (algAB α n) (algAB_pos α n)
    ⟨ij.1.val, lt_of_lt_of_le ij.1.isLt (le_algAM α n)⟩
    ⟨ij.2.val, lt_of_lt_of_le ij.2.isLt (le_algAM α n)⟩

/-- `algAPos α n` is injective on `Fin n × Fin n`. -/
theorem algAPos_injective (α : ℝ) (n : ℕ) : Function.Injective (algAPos α n) := by
  intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hEq
  have ⟨hi, hj⟩ := slabCoord_inj hEq
  exact Prod.ext
    (Fin.ext (congrArg (fun x : Fin (2 ^ algAH α n * (algAB α n) ^ 3) => x.val) hi))
    (Fin.ext (congrArg (fun x : Fin (2 ^ algAH α n * (algAB α n) ^ 3) => x.val) hj))

/-- Full Algorithm A for arbitrary `n × n` matrices on a 3-D mesh of side `algASide α n`:
prepends a single 1-step input-masking step so that initial values at processors outside the
`n × n` input layout are completely irrelevant. -/
noncomputable def algAMatMulForN (α : ℝ) (n : ℕ) : AlgebraicMesh3D (algASide α n) 60 9 :=
  let maskStep : AlgebraicMesh3D (algASide α n) 60 9 :=
    localAlg3D (fun p r =>
      if r = 0 ∨ r = 1 then
        if ∃ ij : Fin n × Fin n, algAPos α n ij = p then .load (.self r) else .load .none
      else .load .none)
      (fun p r => by split_ifs <;> rfl)
  maskStep.seq (algAMatMul (algAH α n) (algAB α n) (algAB_pos α n) :
    AlgebraicMesh3D (algASide α n) 60 9)

/-- Exactness of `algAMatMulForN` for arbitrary `n × n` matrices over any carrier `β` with
associative `opAdd` and arbitrary `opMul`, requiring no assumptions on initial register contents
outside `algAPos α n`. -/
theorem run_algAMatMulForN (α : ℝ) (n : ℕ) {β : Type*} (opAdd opMul : β → β → β)
    (hassoc : ∀ x y z, opAdd (opAdd x y) z = opAdd x (opAdd y z))
    (A B : Matrix (Fin n) (Fin n) β)
    (cfg : Coord3D (algASide α n) → Fin 60 → Option β)
    (hA : ∀ i j, cfg (algAPos α n (i, j)) 0 = some (A i j))
    (hB : ∀ i j, cfg (algAPos α n (i, j)) 1 = some (B i j))
    (i j : Fin n) :
    ((algAMatMulForN α n).toMesh3D opAdd opMul).run cfg (algAPos α n (i, j)) 2 =
      generalMatMulOpt opAdd opMul A B i j := by
  dsimp only [algAMatMulForN]
  rw [AlgebraicMesh3D.toMesh3D_seq, Mesh3D.run_seq]
  set cfgM := ((localAlg3D (L := algASide α n) (R := 60) (opBudget := 9)
    (fun p r =>
      if r = 0 ∨ r = 1 then
        if ∃ ij : Fin n × Fin n, algAPos α n ij = p then .load (.self r) else .load .none
      else .load .none) (fun p r => by split_ifs <;> rfl)).toMesh3D opAdd opMul).run cfg
  have hM : n ≤ 2 ^ algAH α n * (algAB α n) ^ 3 := le_algAM α n
  have hcfgM0 : ∀ r c, cfgM (slabCoord (algAH α n) (algAB α n) (algAB_pos α n) r c) 0 =
      padOptMat hM A r c := by
    intro r c
    dsimp only [cfgM]
    rw [run_localAlg3D]
    by_cases hr : r.val < n
    · by_cases hc : c.val < n
      · have hex : ∃ ij : Fin n × Fin n,
            algAPos α n ij = slabCoord (algAH α n) (algAB α n) (algAB_pos α n) r c :=
          ⟨(⟨r.val, hr⟩, ⟨c.val, hc⟩), rfl⟩
        simp only [true_or, ite_true, hex, evalAlgOp_load, evalSrc_self, padOptMat, hr, hc,
          dite_true]
        exact hA ⟨r.val, hr⟩ ⟨c.val, hc⟩
      · have hnex : ¬ ∃ ij : Fin n × Fin n,
            algAPos α n ij = slabCoord (algAH α n) (algAB α n) (algAB_pos α n) r c := by
          rintro ⟨⟨i', j'⟩, hEq⟩
          have hjval : j'.val = c.val := congrArg Fin.val (slabCoord_inj hEq).2
          exact hc (hjval ▸ j'.isLt)
        simp only [true_or, ite_true, hnex, ite_false, evalAlgOp_load, evalSrc_none, padOptMat, hr,
          hc, dite_true, dite_false]
    · have hnex : ¬ ∃ ij : Fin n × Fin n,
          algAPos α n ij = slabCoord (algAH α n) (algAB α n) (algAB_pos α n) r c := by
        rintro ⟨⟨i', j'⟩, hEq⟩
        have hival : i'.val = r.val := congrArg Fin.val (slabCoord_inj hEq).1
        exact hr (hival ▸ i'.isLt)
      simp only [true_or, ite_true, hnex, ite_false, evalAlgOp_load, evalSrc_none, padOptMat, hr,
        dite_false]
  have hcfgM1 : ∀ r c, cfgM (slabCoord (algAH α n) (algAB α n) (algAB_pos α n) r c) 1 =
      padOptMat hM B r c := by
    intro r c
    dsimp only [cfgM]
    rw [run_localAlg3D]
    by_cases hr : r.val < n
    · by_cases hc : c.val < n
      · have hex : ∃ ij : Fin n × Fin n,
            algAPos α n ij = slabCoord (algAH α n) (algAB α n) (algAB_pos α n) r c :=
          ⟨(⟨r.val, hr⟩, ⟨c.val, hc⟩), rfl⟩
        simp only [or_true, ite_true, hex, evalAlgOp_load, evalSrc_self, padOptMat, hr, hc,
          dite_true]
        exact hB ⟨r.val, hr⟩ ⟨c.val, hc⟩
      · have hnex : ¬ ∃ ij : Fin n × Fin n,
            algAPos α n ij = slabCoord (algAH α n) (algAB α n) (algAB_pos α n) r c := by
          rintro ⟨⟨i', j'⟩, hEq⟩
          have hjval : j'.val = c.val := congrArg Fin.val (slabCoord_inj hEq).2
          exact hc (hjval ▸ j'.isLt)
        simp only [or_true, ite_true, hnex, ite_false, evalAlgOp_load, evalSrc_none, padOptMat, hr,
          hc, dite_true, dite_false]
    · have hnex : ¬ ∃ ij : Fin n × Fin n,
          algAPos α n ij = slabCoord (algAH α n) (algAB α n) (algAB_pos α n) r c := by
        rintro ⟨⟨i', j'⟩, hEq⟩
        have hival : i'.val = r.val := congrArg Fin.val (slabCoord_inj hEq).1
        exact hr (hival ▸ i'.isLt)
      simp only [or_true, ite_true, hnex, ite_false, evalAlgOp_load, evalSrc_none, padOptMat, hr,
        dite_false]
  rw [algAPos, run_algAMatMul_opt (algAH α n) (algAB α n) (algAB_pos α n) opAdd opMul hassoc
    (padOptMat hM A) (padOptMat hM B) cfgM hcfgM0 hcfgM1]
  exact generalMatMulOptMat_padOptMat hM opAdd opMul A B i j

/-! ### Asymptotic Size and Time Bounds (Theorem 1) -/

private theorem two_pow_algAH_bounds {α : ℝ} (hα2 : 2 ≤ α) {n : ℕ} (hn : 1 ≤ n) :
    (1 / 2 : ℝ) * (n : ℝ) ^ (α - 2) ≤ (2 : ℝ) ^ (algAH α n) ∧
      (2 : ℝ) ^ (algAH α n) ≤ (n : ℝ) ^ (α - 2) := by
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnPos : (0 : ℝ) < (n : ℝ) := by linarith
  by_cases h1 : n ≤ 1
  · have hn1 : n = 1 := by omega
    subst hn1
    simp [algAH]
    norm_num
  · have hlog_nonneg : 0 ≤ Real.logb 2 (n : ℝ) := Real.logb_nonneg (by norm_num) hnR
    have hprod_nonneg : 0 ≤ (α - 2) * Real.logb 2 (n : ℝ) :=
      mul_nonneg (by linarith) hlog_nonneg
    have hH : algAH α n = Nat.floor ((α - 2) * Real.logb 2 (n : ℝ)) := by
      simp [algAH, h1]
    have hfl_le : ((algAH α n : ℕ) : ℝ) ≤ (α - 2) * Real.logb 2 (n : ℝ) := by
      rw [hH]; exact Nat.floor_le hprod_nonneg
    have hfl_gt : (α - 2) * Real.logb 2 (n : ℝ) - 1 < ((algAH α n : ℕ) : ℝ) := by
      rw [hH]; linarith [Nat.lt_floor_add_one ((α - 2) * Real.logb 2 (n : ℝ))]
    have hrpow_eq : (2 : ℝ) ^ ((α - 2) * Real.logb 2 (n : ℝ)) = (n : ℝ) ^ (α - 2) := by
      rw [mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        Real.rpow_logb (by norm_num) (by norm_num) hnPos]
    constructor
    · calc (1 / 2 : ℝ) * (n : ℝ) ^ (α - 2)
          = (2 : ℝ) ^ ((α - 2) * Real.logb 2 (n : ℝ) - 1) := by
            rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), hrpow_eq, Real.rpow_one]; ring
        _ ≤ (2 : ℝ) ^ ((algAH α n : ℕ) : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_of_lt hfl_gt)
        _ = (2 : ℝ) ^ (algAH α n) := Real.rpow_natCast 2 (algAH α n)
    · calc (2 : ℝ) ^ (algAH α n)
          = (2 : ℝ) ^ ((algAH α n : ℕ) : ℝ) := (Real.rpow_natCast 2 (algAH α n)).symm
        _ ≤ (2 : ℝ) ^ ((α - 2) * Real.logb 2 (n : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hfl_le
        _ = (n : ℝ) ^ (α - 2) := hrpow_eq

private theorem algAB_bounds {α : ℝ} (hα2 : 2 ≤ α) (hα94 : α ≤ 9 / 4) {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) ^ (1 - α / 3) ≤ (algAB α n : ℝ) ∧
      (algAB α n : ℝ) ≤ 3 * (n : ℝ) ^ (1 - α / 3) := by
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnPos : (0 : ℝ) < (n : ℝ) := by linarith
  have ⟨hHlo, hHhi⟩ := two_pow_algAH_bounds hα2 hn
  have h1le_rpow : (1 : ℝ) ≤ (n : ℝ) ^ (1 - α / 3) :=
    Real.one_le_rpow hnR (by linarith)
  constructor
  · have hmul : (n : ℝ) ≤ (2 : ℝ) ^ (algAH α n) * (algAB α n : ℝ) ^ 3 := by
      exact_mod_cast le_algAM α n
    have h3 : (n : ℝ) ^ (3 - α) ≤ (algAB α n : ℝ) ^ 3 := by
      have hposH : (0 : ℝ) < (n : ℝ) ^ (α - 2) := Real.rpow_pos_of_pos hnPos _
      have hle' : (n : ℝ) ≤ (n : ℝ) ^ (α - 2) * (algAB α n : ℝ) ^ 3 :=
        hmul.trans (mul_le_mul_of_nonneg_right hHhi (by positivity))
      have hmul_eq : (n : ℝ) ^ (α - 2) * (n : ℝ) ^ (3 - α) = (n : ℝ) := by
        rw [← Real.rpow_add hnPos, show (α - 2) + (3 - α) = 1 by ring, Real.rpow_one]
      nlinarith
    have hpow3 : ((n : ℝ) ^ (1 - α / 3)) ^ 3 = (n : ℝ) ^ (3 - α) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hnPos)]
      congr 1; norm_num; ring
    have hb_nonneg : (0 : ℝ) ≤ (algAB α n : ℝ) := Nat.cast_nonneg _
    by_contra hlt
    push Not at hlt
    have hcube : (algAB α n : ℝ) ^ 3 < ((n : ℝ) ^ (1 - α / 3)) ^ 3 :=
      pow_lt_pow_left₀ hlt hb_nonneg (by decide)
    linarith
  · by_cases hb1 : algAB α n ≤ 1
    · have hbR : (algAB α n : ℝ) ≤ 1 := by exact_mod_cast hb1
      linarith
    · have hbm1_pos : 0 < algAB α n - 1 := by omega
      have hmin := Nat.find_min (exists_algAB (algAH α n) n) (show algAB α n - 1 < algAB α n by
        omega)
      have hltNat : 2 ^ algAH α n * (algAB α n - 1) ^ 3 < n := by
        by_contra hge
        exact hmin ⟨hbm1_pos, Nat.le_of_not_lt hge⟩
      have hltR : (2 : ℝ) ^ (algAH α n) * ((algAB α n - 1 : ℕ) : ℝ) ^ 3 < (n : ℝ) := by
        exact_mod_cast hltNat
      have hbm1_cast : ((algAB α n - 1 : ℕ) : ℝ) = (algAB α n : ℝ) - 1 := by
        rw [Nat.cast_sub (algAB_pos α n), Nat.cast_one]
      rw [hbm1_cast] at hltR
      have hcube : ((algAB α n : ℝ) - 1) ^ 3 ≤ 2 * (n : ℝ) ^ (3 - α) := by
        have hposH : (0 : ℝ) < (n : ℝ) ^ (α - 2) := Real.rpow_pos_of_pos hnPos _
        have hbm1_nn : (0 : ℝ) ≤ (algAB α n : ℝ) - 1 := by
          have : (1 : ℝ) ≤ (algAB α n : ℝ) := by exact_mod_cast algAB_pos α n
          linarith
        have h1 : (1 / 2 : ℝ) * (n : ℝ) ^ (α - 2) * ((algAB α n : ℝ) - 1) ^ 3 ≤ (n : ℝ) :=
          (mul_le_mul_of_nonneg_right hHlo (pow_nonneg hbm1_nn 3)).trans (le_of_lt hltR)
        have hmul_eq : (n : ℝ) ^ (α - 2) * (n : ℝ) ^ (3 - α) = (n : ℝ) := by
          rw [← Real.rpow_add hnPos, show (α - 2) + (3 - α) = 1 by ring, Real.rpow_one]
        nlinarith
      have hbm1_le : (algAB α n : ℝ) - 1 ≤ 2 * (n : ℝ) ^ (1 - α / 3) := by
        have hpow3 : (2 * (n : ℝ) ^ (1 - α / 3)) ^ 3 = 8 * (n : ℝ) ^ (3 - α) := by
          rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (1 - α / 3)),
            ← Real.rpow_mul (le_of_lt hnPos)]
          norm_num; congr 1; ring
        have hpos_rpow : (0 : ℝ) < (n : ℝ) ^ (3 - α) := Real.rpow_pos_of_pos hnPos _
        by_contra hgt
        push Not at hgt
        have h2 : (2 * (n : ℝ) ^ (1 - α / 3)) ^ 3 < ((algAB α n : ℝ) - 1) ^ 3 :=
          pow_lt_pow_left₀ hgt (by positivity) (by decide)
        linarith
      linarith

/-- Explicit volume bounds `(1/8) * n^α ≤ (algASide α n)^3 ≤ 729 * n^α` for `2 ≤ α ≤ 9/4`
and `1 ≤ n`. -/
theorem algASide_vol_bounds {α : ℝ} (hα2 : 2 ≤ α) (hα94 : α ≤ 9 / 4)
    {n : ℕ} (hn : 1 ≤ n) :
    (1 / 8 : ℝ) * (n : ℝ) ^ α ≤ ((algASide α n : ℝ) ^ 3) ∧
      ((algASide α n : ℝ) ^ 3) ≤ 729 * (n : ℝ) ^ α := by
  have hnPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have ⟨hHlo, hHhi⟩ := two_pow_algAH_bounds hα2 hn
  have ⟨hblo, hbhi⟩ := algAB_bounds hα2 hα94 hn
  have hcast : ((algASide α n : ℝ) ^ 3) =
      ((2 : ℝ) ^ (algAH α n)) ^ 3 * (algAB α n : ℝ) ^ 6 := by
    simp only [algASide, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    ring
  rw [hcast]
  have hexp : ((n : ℝ) ^ (α - 2)) ^ 3 * ((n : ℝ) ^ (1 - α / 3)) ^ 6 = (n : ℝ) ^ α := by
    rw [← Real.rpow_natCast ((n : ℝ) ^ (α - 2)), ← Real.rpow_natCast ((n : ℝ) ^ (1 - α / 3)),
      ← Real.rpow_mul (le_of_lt hnPos), ← Real.rpow_mul (le_of_lt hnPos),
      ← Real.rpow_add hnPos]
    congr 1; norm_num; ring
  constructor
  · have h1 : ((1 / 2 : ℝ) * (n : ℝ) ^ (α - 2)) ^ 3 ≤ ((2 : ℝ) ^ (algAH α n)) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hHlo 3
    have h2 : ((n : ℝ) ^ (1 - α / 3)) ^ 6 ≤ (algAB α n : ℝ) ^ 6 :=
      pow_le_pow_left₀ (by positivity) hblo 6
    calc (1 / 8 : ℝ) * (n : ℝ) ^ α
        = ((1 / 2 : ℝ) * (n : ℝ) ^ (α - 2)) ^ 3 * ((n : ℝ) ^ (1 - α / 3)) ^ 6 := by
          rw [mul_pow, ← hexp]; ring
      _ ≤ ((2 : ℝ) ^ (algAH α n)) ^ 3 * (algAB α n : ℝ) ^ 6 :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
  · have h1 : ((2 : ℝ) ^ (algAH α n)) ^ 3 ≤ ((n : ℝ) ^ (α - 2)) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hHhi 3
    have h2 : (algAB α n : ℝ) ^ 6 ≤ (3 * (n : ℝ) ^ (1 - α / 3)) ^ 6 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hbhi 6
    calc ((2 : ℝ) ^ (algAH α n)) ^ 3 * (algAB α n : ℝ) ^ 6
        ≤ ((n : ℝ) ^ (α - 2)) ^ 3 * (3 * (n : ℝ) ^ (1 - α / 3)) ^ 6 :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = 729 * (n : ℝ) ^ α := by
          rw [mul_pow, ← hexp]; ring

/-- Explicit step-count bounds `(1/6561) * n^(3-α) ≤ (algAMatMulForN α n).steps ≤ 15300 * n^(3-α)`
for `2 ≤ α ≤ 9/4` and `1 ≤ n`. -/
theorem steps_algAMatMulForN_bounds {α : ℝ} (hα2 : 2 ≤ α) (hα94 : α ≤ 9 / 4)
    {n : ℕ} (hn : 1 ≤ n) :
    (1 / 6561 : ℝ) * (n : ℝ) ^ (3 - α) ≤ ((algAMatMulForN α n).steps : ℝ) ∧
      ((algAMatMulForN α n).steps : ℝ) ≤ 15300 * (n : ℝ) ^ (3 - α) := by
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnPos : (0 : ℝ) < (n : ℝ) := by linarith
  have ⟨hHlo, hHhi⟩ := two_pow_algAH_bounds hα2 hn
  have ⟨hblo, hbhi⟩ := algAB_bounds hα2 hα94 hn
  have ⟨_, hvolHi⟩ := algASide_vol_bounds hα2 hα94 hn
  constructor
  · have hlb := generalMatMul_linear_speedup_lower_bound_3D (algAMatMulForN α n)
      (algAPos α n) (algAPos α n) (algAPos α n) 2
      (fun A B => initAlgMat (algAPos α n) (algAPos α n) 0 1 A B)
      (isSingleCopyInit_initAlgMat (algAPos α n) (algAPos α n) 0 1)
      (fun β opAdd opMul hassoc A B i j => by
        refine run_algAMatMulForN α n opAdd opMul hassoc A B _ ?_ ?_ i j
        · intro r c
          exact initAlgMat_regA (algAPos_injective α n) 0 1 A B r c
        · intro r c
          exact initAlgMat_regB (algAPos_injective α n) (by decide) A B r c)
    have hlbR : ((n : ℝ) ^ 3) ≤
        ((algAMatMulForN α n).steps : ℝ) * ((algASide α n : ℝ) ^ 3) * 9 := by
      exact_mod_cast hlb
    have hle1 : ((n : ℝ) ^ 3) ≤ 9 * (729 * (n : ℝ) ^ α) * ((algAMatMulForN α n).steps : ℝ) := by
      have h1 : ((algAMatMulForN α n).steps : ℝ) * ((algASide α n : ℝ) ^ 3) * 9 =
          9 * ((algASide α n : ℝ) ^ 3) * ((algAMatMulForN α n).steps : ℝ) := by ring
      rw [h1] at hlbR
      calc (n : ℝ) ^ 3 ≤ 9 * ((algASide α n : ℝ) ^ 3) * ((algAMatMulForN α n).steps : ℝ) := hlbR
        _ ≤ 9 * (729 * (n : ℝ) ^ α) * ((algAMatMulForN α n).steps : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hvolHi (by norm_num))
              (Nat.cast_nonneg _)
    have hsplit : (n : ℝ) ^ α * (n : ℝ) ^ (3 - α) = (n : ℝ) ^ 3 := by
      rw [← Real.rpow_add hnPos, show α + (3 - α) = (3 : ℕ) by norm_num, Real.rpow_natCast]
    have hposA : (0 : ℝ) < (n : ℝ) ^ α := Real.rpow_pos_of_pos hnPos _
    nlinarith
  · have hsteps : (algAMatMulForN α n).steps ≤
        1 + (517 * (algAB α n) ^ 3 + 148 * algASide α n) := by
      dsimp only [algAMatMulForN, algASide]
      rw [AlgebraicMesh3D.steps_seq]
      exact Nat.add_le_add_left (steps_algAMatMul_le (algAH α n) (algAB α n) (algAB_pos α n)) 1
    have hstepsR : ((algAMatMulForN α n).steps : ℝ) ≤
        1 + 517 * (algAB α n : ℝ) ^ 3 + 148 * (algASide α n : ℝ) := by
      have : ((algAMatMulForN α n).steps : ℝ) ≤
          (1 + (517 * (algAB α n) ^ 3 + 148 * algASide α n) : ℕ) := by
        exact_mod_cast hsteps
      push_cast at this ⊢
      linarith
    have hb3 : (algAB α n : ℝ) ^ 3 ≤ 27 * (n : ℝ) ^ (3 - α) := by
      calc (algAB α n : ℝ) ^ 3 ≤ (3 * (n : ℝ) ^ (1 - α / 3)) ^ 3 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hbhi 3
        _ = 27 * (n : ℝ) ^ (3 - α) := by
            rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (1 - α / 3)),
              ← Real.rpow_mul (le_of_lt hnPos)]
            norm_num; congr 1; ring
    have hLhi : (algASide α n : ℝ) ≤ 9 * (n : ℝ) ^ (3 - α) := by
      have hL1 : (algASide α n : ℝ) = (2 : ℝ) ^ (algAH α n) * (algAB α n : ℝ) ^ 2 := by
        simp [algASide]
      have hb2 : (algAB α n : ℝ) ^ 2 ≤ 9 * (n : ℝ) ^ (2 - 2 * α / 3) := by
        calc (algAB α n : ℝ) ^ 2 ≤ (3 * (n : ℝ) ^ (1 - α / 3)) ^ 2 :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) hbhi 2
          _ = 9 * (n : ℝ) ^ (2 - 2 * α / 3) := by
              rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (1 - α / 3)),
                ← Real.rpow_mul (le_of_lt hnPos)]
              norm_num; congr 1; ring
      calc (algASide α n : ℝ) = (2 : ℝ) ^ (algAH α n) * (algAB α n : ℝ) ^ 2 := hL1
        _ ≤ (n : ℝ) ^ (α - 2) * (9 * (n : ℝ) ^ (2 - 2 * α / 3)) :=
            mul_le_mul hHhi hb2 (by positivity) (by positivity)
        _ = 9 * (n : ℝ) ^ (α / 3) := by
            rw [mul_left_comm, ← Real.rpow_add hnPos]
            congr 2; ring
        _ ≤ 9 * (n : ℝ) ^ (3 - α) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hnR (by linarith))
              (by norm_num)
    have h1rpow : (1 : ℝ) ≤ (n : ℝ) ^ (3 - α) := Real.one_le_rpow hnR (by linarith)
    linarith

/-- **Theorem 1 (`thm:3dgenmult`)**: For any `2 ≤ α ≤ 9 / 4`, Algorithm A (`algAMatMulForN α`)
multiplies arbitrary `n × n` matrices over any carrier `β` with associative `⊕` and arbitrary `⊗`
on a 3-D mesh of volume `L(n)^3 = Θ(n^α)` in `Θ(n^(3 - α))` steps (with `9` multiplications per
processor per step and `60` registers per processor). -/
theorem theorem_1_general_matmul_3d {α : ℝ} (hα2 : 2 ≤ α) (hα94 : α ≤ 9 / 4) :
    (∀ n, Function.Injective (algAPos α n)) ∧
    (∀ n {β : Type*} (opAdd opMul : β → β → β),
      (∀ x y z, opAdd (opAdd x y) z = opAdd x (opAdd y z)) →
      ∀ (A B : Matrix (Fin n) (Fin n) β) (cfg : Coord3D (algASide α n) → Fin 60 → Option β),
        (∀ i j, cfg (algAPos α n (i, j)) 0 = some (A i j)) →
        (∀ i j, cfg (algAPos α n (i, j)) 1 = some (B i j)) →
        ∀ i j, ((algAMatMulForN α n).toMesh3D opAdd opMul).run cfg (algAPos α n (i, j)) 2 =
          generalMatMulOpt opAdd opMul A B i j) ∧
    (fun n : ℕ => ((algASide α n : ℝ) ^ 3)) =Θ[Filter.atTop] (fun n : ℕ => (n : ℝ) ^ α) ∧
    (fun n : ℕ => ((algAMatMulForN α n).steps : ℝ)) =Θ[Filter.atTop]
      (fun n : ℕ => (n : ℝ) ^ (3 - α)) := by
  refine ⟨fun n => algAPos_injective α n,
    fun n {_β} opAdd opMul hassoc A B cfg hA hB i j =>
      run_algAMatMulForN α n opAdd opMul hassoc A B cfg hA hB i j, ?_, ?_⟩
  · constructor
    · rw [Asymptotics.isBigO_iff]
      refine ⟨729, Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩⟩
      have hpos : (0 : ℝ) ≤ (n : ℝ) ^ α := Real.rpow_nonneg (Nat.cast_nonneg n) α
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hpos]
      exact (algASide_vol_bounds hα2 hα94 hn).2
    · rw [Asymptotics.isBigO_iff]
      refine ⟨8, Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩⟩
      have hpos : (0 : ℝ) ≤ (n : ℝ) ^ α := Real.rpow_nonneg (Nat.cast_nonneg n) α
      rw [Real.norm_of_nonneg hpos, Real.norm_of_nonneg (by positivity)]
      linarith [(algASide_vol_bounds hα2 hα94 hn).1]
  · constructor
    · rw [Asymptotics.isBigO_iff]
      refine ⟨15300, Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩⟩
      have hpos : (0 : ℝ) ≤ (n : ℝ) ^ (3 - α) := Real.rpow_nonneg (Nat.cast_nonneg n) _
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hpos]
      exact (steps_algAMatMulForN_bounds hα2 hα94 hn).2
    · rw [Asymptotics.isBigO_iff]
      refine ⟨6561, Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩⟩
      have hpos : (0 : ℝ) ≤ (n : ℝ) ^ (3 - α) := Real.rpow_nonneg (Nat.cast_nonneg n) _
      rw [Real.norm_of_nonneg hpos, Real.norm_of_nonneg (Nat.cast_nonneg _)]
      linarith [(steps_algAMatMulForN_bounds hα2 hα94 hn).1]

/-- **Theorem 1 (second part, optimality at `α = 9/4`)**: At `α = 9/4`, Algorithm A runs in
`Θ(n^(3/4))` time on a `Θ(n^(9/4))` 3-D mesh, and every polymorphic 3-D algebraic mesh family of
arbitrary side length `L(n)` with fixed multiplication budget `opBudget` requires `Ω(n^(3/4))`
steps. -/
theorem theorem_1_optimal_three_fourths :
    (fun n : ℕ => ((algASide (9 / 4) n : ℝ) ^ 3)) =Θ[Filter.atTop]
      (fun n : ℕ => (n : ℝ) ^ ((9 : ℝ) / 4)) ∧
    (fun n : ℕ => ((algAMatMulForN (9 / 4) n).steps : ℝ)) =Θ[Filter.atTop]
      (fun n : ℕ => (n : ℝ) ^ ((3 : ℝ) / 4)) ∧
    (∀ (L R : ℕ → ℕ) (opBudget : ℕ) (P : ∀ n, AlgebraicMesh3D (L n) (R n) opBudget)
      (posA posB posC : ∀ n, Fin n × Fin n → Coord3D (L n))
      (regOut : ∀ n, Fin (R n))
      (init : ∀ n {β : Type}, Matrix (Fin n) (Fin n) β → Matrix (Fin n) (Fin n) β →
        Coord3D (L n) → Fin (R n) → Option β),
      (∀ n, 1 ≤ n → IsSingleCopyInit (posA n) (posB n) (init n)) →
      (∀ n, 1 ≤ n → ∀ (β : Type) (opAdd opMul : β → β → β),
        (∀ a b c, opAdd (opAdd a b) c = opAdd a (opAdd b c)) →
        ∀ (A B : Matrix (Fin n) (Fin n) β) (i j : Fin n),
          ((P n).toMesh3D opAdd opMul).run (init n A B) (posC n (i, j)) (regOut n) =
            generalMatMulOpt opAdd opMul A B i j) →
      (fun n : ℕ => (n : ℝ) ^ ((3 : ℝ) / 4)) =O[Filter.atTop]
        (fun n : ℕ => ((P n).steps : ℝ))) := by
  have h1 := theorem_1_general_matmul_3d.{0} (α := (9 : ℝ) / 4) (by norm_num) (by norm_num)
  refine ⟨h1.2.2.1, ?_, ?_⟩
  · have h34 : (3 : ℝ) - (9 : ℝ) / 4 = (3 : ℝ) / 4 := by norm_num
    simpa only [h34] using h1.2.2.2
  · intro L R opBudget P posA posB posC regOut init hinit hcorr
    have hop : 1 ≤ opBudget := by
      have h1lb := generalMatMul_universal_lower_bound_3D (P 1) (posA 1) (posB 1) (posC 1)
        (regOut 1) (init 1) (hinit 1 le_rfl) (hcorr 1 le_rfl)
      by_contra h0
      have hz : opBudget = 0 := by omega
      subst hz
      simp at h1lb
    rw [Asymptotics.isBigO_iff]
    refine ⟨(729 * (opBudget : ℝ)) ^ ((1 : ℝ) / 4),
      Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩⟩
    have hpos : (0 : ℝ) ≤ (n : ℝ) ^ ((3 : ℝ) / 4) := Real.rpow_nonneg (Nat.cast_nonneg n) _
    have hcpos : (0 : ℝ) < 729 * (opBudget : ℝ) := by positivity
    rw [Real.norm_of_nonneg hpos, Real.norm_of_nonneg (Nat.cast_nonneg _)]
    have hlb := generalMatMul_universal_lower_bound_3D (P n) (posA n) (posB n) (posC n)
      (regOut n) (init n) (hinit n hn) (hcorr n hn)
    have hrpow := generalMatMul_universal_lower_bound_3D_rpow hn hop hlb
    have hinv : (729 * (opBudget : ℝ)) ^ ((1 : ℝ) / 4) *
        (729 * (opBudget : ℝ)) ^ (-(1 : ℝ) / 4) = 1 := by
      rw [← Real.rpow_add hcpos]
      norm_num
    calc (n : ℝ) ^ ((3 : ℝ) / 4)
        = (729 * (opBudget : ℝ)) ^ ((1 : ℝ) / 4) *
            ((729 * (opBudget : ℝ)) ^ (-(1 : ℝ) / 4) * (n : ℝ) ^ ((3 : ℝ) / 4)) := by
          rw [← mul_assoc, hinv, one_mul]
      _ ≤ (729 * (opBudget : ℝ)) ^ ((1 : ℝ) / 4) * ((P n).steps : ℝ) :=
          mul_le_mul_of_nonneg_left hrpow (by positivity)

end Papers.arxiv_2412_14441
