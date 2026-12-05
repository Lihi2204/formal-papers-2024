module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayan Goswami, "Restricted van der Waerden
   Theorem for Nilprogressions", arXiv:2408.13974, https://arxiv.org/abs/2408.13974, DOI:
   https://doi.org/10.37236/13512. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2408_13974.PolyShiftRankTwo

import PaperLib.Combinatorics.Ramsey.BergelsonLeibman
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring

/-!
# Step-Three Obstructions and Polynomial Ramsey Theory for Shift-Translation Groups

This module formalizes the universal step-three nilprogression obstruction, scaled rank-two
polynomial word injectivity, Newton forward-difference integer-polynomial decompositions, and the
complete Ramsey theory of the rank-two polynomial permutation groups $\langle R, S \rangle$ for
Sayan Goswami, *"Restricted van der Waerden theorem for nilprogressions"* (`arXiv:2408.13974`), in
standard Lean axioms:

1. **Universal step-$3$ nilprogression obstruction**: Every nilpotent group $G$ of nilpotency class
   at most $3$ satisfies the $7$-letter semigroup law $uv^3u^2v = vu^2v^3u$
   (`mul_cube_sq_mul_eq_of_nilpotencyClass_le_three`). Consequently, no $3$-step nilpotent group
   admits a non-degenerate nilprogression of length $4$ and rank $d \ge 2$
   (`not_isNondegNilprogression_step_three`), so `RestrictedNilprogressionVdW 3 4 d` is false for
   every $d \ge 2$ (`not_restrictedNilprogressionVdW_three_four`), while every subset of a $3$-step
   nilpotent group automatically avoids non-degenerate length-$4$ nilprogressions.
2. **Shifted polynomial word evaluation and scaled word injectivity**: Introducing the scaled and
   shifted generator pairs `shiftedPolyPair`, we compute closed-form word evaluations
   (`evalWord_shiftedPolyPair`), establish conjugation cross-term cancellation
   (`polyTrans_mul_polyShift_mul_evalWord_shiftedPolyPair`), and prove scaled word injectivity on
   `boundedWords 2 (k + 1)` for all $1 \le k$ (`eq_of_count_and_scaled_sum_X_add_C_pow_eq`) and on
   `boundedWords 2 4` at $k = 2$ (`eq_of_count_and_scaled_sum_sq_eq_four`).
3. **Newton forward-difference integer-polynomial decomposition**: Defining iterated forward
   differences (`iterFwdDiff`) and zero-constant integer-valued factorial binomial polynomials
   (`scaledBinomPoly`), we prove over `ℚ` that every integer polynomial combination of degree at
   most $D$ in an additive commutative group decomposes along multiples of $D!$ as a linear
   combination of iterated forward differences at $0$ weighted by `scaledBinomPoly`
   (`int_pow_mul_factorial_eq_sum_scaledBinomPoly`, `zpow_sum_eq_sum_scaledBinomPoly_smul`).
4. **Unrestricted rank-$2$ Ramsey theorems and unconditional `RestrictedNilprogressionVdW 3 3 2`**:
   Combining the Newton decomposition with the multidimensional Bergelson--Leibman polynomial van
   der Waerden theorem in additive commutative groups
   (`Combinatorics.exists_mono_poly_addCommGroup`),
   we prove that every finite coloring or partition of `polyShiftSubgroup k` ($1 \le k$) contains a
   monochromatic non-degenerate nilprogression of step $k + 1$, length $k$, and rank $2$, and at
   $k = 2$ also one of step $3$, length $3$, and rank $2$. Together with the universal step-$3$
   length-$4$ obstruction on $V = \top$, this establishes `RestrictedNilprogressionVdW 3 3 2`
   unconditionally (`restrictedNilprogressionVdW_three_three_rank_two`).

## Main declarations

- `Papers.«arxiv-2408.13974».mul_cube_sq_mul_eq_of_nilpotencyClass_le_three`,
  `Papers.«arxiv-2408.13974».not_injOn_evalWord_step_three`,
  `Papers.«arxiv-2408.13974».not_isNondegNilprogression_step_three`,
  `Papers.«arxiv-2408.13974».not_restrictedNilprogressionVdW_three_four`.
- `Papers.«arxiv-2408.13974».shiftedPolyPair`,
  `Papers.«arxiv-2408.13974».evalWord_shiftedPolyPair`,
  `Papers.«arxiv-2408.13974».polyTrans_mul_polyShift_mul_evalWord_shiftedPolyPair`,
  `Papers.«arxiv-2408.13974».eq_of_count_and_scaled_sum_X_add_C_pow_eq`,
  `Papers.«arxiv-2408.13974».eq_of_count_and_scaled_sum_sq_eq_four`.
- `Papers.«arxiv-2408.13974».iterFwdDiff`,
  `Papers.«arxiv-2408.13974».scaledBinomPoly`,
  `Papers.«arxiv-2408.13974».eval_zero_scaledBinomPoly`,
  `Papers.«arxiv-2408.13974».int_pow_mul_factorial_eq_sum_scaledBinomPoly`,
  `Papers.«arxiv-2408.13974».zpow_sum_eq_sum_scaledBinomPoly_smul`.
- `Papers.«arxiv-2408.13974».exists_mono_nondegNilprogression_polyShiftSubgroup_coloring`,
  `Papers.«arxiv-2408.13974».exists_mono_nondegNilprogression_polyShiftSubgroup_partition`,
  `exists_mono_nondegNilprogression_polyShiftSubgroup_two_three_coloring`,
  `exists_mono_nondegNilprogression_polyShiftSubgroup_two_three_partition`,
  `Papers.«arxiv-2408.13974».restrictedNilprogressionVdW_three_three_rank_two`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2408.13974`, Sections 1--2):
- Conjecture 1.2 (`\label{c}`, lines 130--132) and Section 1, line 134 (rank-$2$ restricted van der
  Waerden theorem for nilprogressions via polynomial Ramsey theory):
  `exists_mono_nondegNilprogression_polyShiftSubgroup_partition`,
  `restrictedNilprogressionVdW_three_three_rank_two`.
- Section 2, lines 148, 161, 164 (polynomial Ramsey proof on $\langle R, S \rangle$ and
  length-obstruction analysis): `shiftedPolyPair`, `evalWord_shiftedPolyPair`,
  `zpow_sum_eq_sum_scaledBinomPoly_smul`, `not_isNondegNilprogression_step_three`.
-/

public section

open scoped commutatorElement

namespace Papers.arxiv_2408_13974

/-! ### 1. Universal step-`3` nilprogression obstruction -/

section StepThreeObstruction

private lemma mem_center_commutator_commutator_of_lowerCentralSeries_three_eq_bot
    {G : Type*} [Group G]
    (hlcs3 : Subgroup.lowerCentralSeries (⊤ : Subgroup G) 3 = ⊥) (z u v : G) :
    ⁅z, ⁅u, v⁆⁆ ∈ Subgroup.center G := by
  have hc1 : ⁅u, v⁆ ∈ Subgroup.lowerCentralSeries (⊤ : Subgroup G) 1 := by
    change ⁅u, v⁆ ∈ ⁅(⊤ : Subgroup G), ⊤⁆
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top u) (Subgroup.mem_top v)
  have hinv : ⁅z, ⁅u, v⁆⁆ = ⁅⁅u, v⁆, z⁆⁻¹ := by
    simp [commutatorElement_def, mul_assoc]
  have hzc2 : ⁅z, ⁅u, v⁆⁆ ∈ Subgroup.lowerCentralSeries (⊤ : Subgroup G) 2 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, Subgroup.lowerCentralSeries_succ, hinv]
    exact Subgroup.inv_mem _ (Subgroup.commutator_mem_commutator hc1 (Subgroup.mem_top z))
  rw [Subgroup.mem_center_iff]
  intro g
  have hg3 : ⁅⁅z, ⁅u, v⁆⁆, g⁆ ∈ Subgroup.lowerCentralSeries (⊤ : Subgroup G) 3 := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, Subgroup.lowerCentralSeries_succ]
    exact Subgroup.commutator_mem_commutator hzc2 (Subgroup.mem_top g)
  rw [hlcs3, Subgroup.mem_bot] at hg3
  calc
    g * ⁅z, ⁅u, v⁆⁆
        = ⁅⁅z, ⁅u, v⁆⁆, g⁆⁻¹ * (⁅z, ⁅u, v⁆⁆ * g) := by
          simp [commutatorElement_def, mul_assoc]
    _ = ⁅z, ⁅u, v⁆⁆ * g := by simp [hg3]

/-- **Universal Step-`3` Semigroup Identity**: every nilpotent group `G` of nilpotency class at
most `3` satisfies `u * v ^ 3 * u ^ 2 * v = v * u ^ 2 * v ^ 3 * u` (written right-associated as
`u * (v * (v * (v * (u * (u * v))))) = v * (u * (u * (v * (v * (v * u)))))`) for all `u, v : G`. -/
theorem mul_cube_sq_mul_eq_of_nilpotencyClass_le_three {G : Type*} [Group G]
    (hNil : Group.IsNilpotent G) (hClass : Group.nilpotencyClass G ≤ 3) (u v : G) :
    u * (v * (v * (v * (u * (u * v))))) = v * (u * (u * (v * (v * (v * u))))) := by
  have : Group.IsNilpotent G := hNil
  have hlcs3 : Subgroup.lowerCentralSeries (⊤ : Subgroup G) 3 = ⊥ :=
    Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mpr hClass
  let c : G := ⁅u, v⁆
  let cu : G := ⁅u, c⁆
  let cv : G := ⁅v, c⁆
  have hcu_mem : cu ∈ Subgroup.center G :=
    mem_center_commutator_commutator_of_lowerCentralSeries_three_eq_bot hlcs3 u u v
  have hcv_mem : cv ∈ Subgroup.center G :=
    mem_center_commutator_commutator_of_lowerCentralSeries_three_eq_bot hlcs3 v u v
  have hcu_comm : ∀ x y : G, x * (cu * y) = cu * (x * y) := fun x y ↦ by
    rw [← mul_assoc, Subgroup.mem_center_iff.mp hcu_mem x, mul_assoc]
  have hcv_comm : ∀ x y : G, x * (cv * y) = cv * (x * y) := fun x y ↦ by
    rw [← mul_assoc, Subgroup.mem_center_iff.mp hcv_mem x, mul_assoc]
  have huv : ∀ y : G, u * (v * y) = c * (v * (u * y)) := fun y ↦ by
    simp [c, commutatorElement_def, mul_assoc]
  have huc : ∀ y : G, u * (c * y) = cu * (c * (u * y)) := fun y ↦ by
    simp [cu, commutatorElement_def, mul_assoc]
  have hvc : ∀ y : G, v * (c * y) = cv * (c * (v * y)) := fun y ↦ by
    simp [cv, commutatorElement_def, mul_assoc]
  have h1 := hcu_comm u
  have h2 := hcu_comm v
  have h3 := hcu_comm c
  have h4 := hcu_comm cv
  have h5 := hcv_comm u
  have h6 := hcv_comm v
  have h7 := hcv_comm c
  have heq :
      u * (v * (v * (v * (u * (u * (v * 1)))))) =
        v * (u * (u * (v * (v * (v * (u * 1)))))) := by
    simp only [huv, huc, hvc, h1, h2, h3, h4, h5, h6, h7]
  simpa only [mul_one] using heq

/-- In any nilpotent group `G` of nilpotency class at most `3`, `evalWord x` is never injective on
`boundedWords d 5` ($\Sigma_{< 5}$) when `2 ≤ d`, witnessed by the `7`-letter words
`[i₀, i₁, i₁, i₁, i₀, i₀, i₁]` and `[i₁, i₀, i₀, i₁, i₁, i₁, i₀]`. -/
theorem not_injOn_evalWord_step_three {G : Type*} [Group G]
    (hNil : Group.IsNilpotent G) (hClass : Group.nilpotencyClass G ≤ 3) {d : ℕ} (hd : 2 ≤ d)
    (x : Fin d → G) :
    ¬ Set.InjOn (evalWord x) (boundedWords d 5) := by
  intro hinj
  let i₀ : Fin d := ⟨0, by omega⟩
  let i₁ : Fin d := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  have hw₁ : [i₀, i₁, i₁, i₁, i₀, i₀, i₁] ∈ boundedWords d 5 := by
    rw [mem_boundedWords]
    intro i
    by_cases h0 : i₀ = i
    · subst h0
      simp [hne.symm]
    · by_cases h1 : i₁ = i
      · subst h1
        simp [h0]
      · simp [h0, h1]
  have hw₂ : [i₁, i₀, i₀, i₁, i₁, i₁, i₀] ∈ boundedWords d 5 := by
    rw [mem_boundedWords]
    intro i
    by_cases h0 : i₀ = i
    · subst h0
      simp [hne.symm]
    · by_cases h1 : i₁ = i
      · subst h1
        simp [h0]
      · simp [h0, h1]
  have heval : evalWord x [i₀, i₁, i₁, i₁, i₀, i₀, i₁] =
      evalWord x [i₁, i₀, i₀, i₁, i₁, i₁, i₀] := by
    simpa using mul_cube_sq_mul_eq_of_nilpotencyClass_le_three hNil hClass (x i₀) (x i₁)
  exact hne (List.cons.inj (hinj hw₁ hw₂ heval)).1

/-- No group `G` admits a non-degenerate nilprogression of step `3`, length `4`, and rank
`2 ≤ d`. -/
theorem not_isNondegNilprogression_step_three {G : Type*} [Group G] {d : ℕ} (hd : 2 ≤ d)
    (A : Finset G) :
    ¬ IsNondegNilprogression 3 4 d G A := by
  intro hA
  obtain ⟨hNil, hClass, x, _, _, hinj⟩ := isNondegNilprogression_iff_exists_injOn.mp hA
  exact not_injOn_evalWord_step_three hNil hClass hd x hinj

/-- **Disproof of step-`3`, length-`4` restricted van der Waerden**: for every rank `2 ≤ d`,
`RestrictedNilprogressionVdW 3 4 d` is false. -/
theorem not_restrictedNilprogressionVdW_three_four {d : ℕ} (hd : 2 ≤ d) :
    ¬ RestrictedNilprogressionVdW 3 4 d := by
  intro h
  rcases restrictedNilprogressionVdW_iff.mp h with ⟨G, _, _, _, _, V, _, hPart⟩
  obtain ⟨_, _, A, _, hA⟩ := hPart {V} (isFinitePartition_singleton V)
  exact not_isNondegNilprogression_step_three hd A hA

end StepThreeObstruction

/-! ### 2. Shifted rank-`2` polynomial word evaluation and scaled word injectivity -/

section ShiftedPolyPair

private lemma fin2_eq_zero_or_one (a : Fin 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> simp

/-- Scaled and shifted rank-`2` polynomial permutation pair
`![polyTrans (n • (X - C μ) ^ k), polyShift n]` on `Polynomial ℤ`, corresponding to the conjugated
step pair `(a * R ^ n * a⁻¹, a * S ^ n * a⁻¹)` when `a = polyTrans Q * polyShift μ`. -/
noncomputable def shiftedPolyPair (k : ℕ) (μ n : ℤ) : Fin 2 → Equiv.Perm (Polynomial ℤ) :=
  ![polyTrans (n • (Polynomial.X - Polynomial.C μ) ^ k), polyShift n]

/-- Definitional equality for `shiftedPolyPair`. -/
theorem shiftedPolyPair_def (k : ℕ) (μ n : ℤ) :
    shiftedPolyPair k μ n =
      ![polyTrans (n • (Polynomial.X - Polynomial.C μ) ^ k), polyShift n] := by rfl

@[simp, grind =]
theorem shiftedPolyPair_zero (k : ℕ) (μ n : ℤ) :
    shiftedPolyPair k μ n 0 = polyTrans (n • (Polynomial.X - Polynomial.C μ) ^ k) := by rfl

@[simp, grind =]
theorem shiftedPolyPair_one (k : ℕ) (μ n : ℤ) :
    shiftedPolyPair k μ n 1 = polyShift n := by rfl

private lemma list_sum_scaled_comp_X_add_C (k : ℕ) (n m : ℤ) (μ : ℤ) (L : List ℕ) :
    (((L.map (fun s : ℕ ↦
        n • (Polynomial.X + Polynomial.C ((s : ℤ) * n - μ)) ^ k)).sum).comp
      (Polynomial.X + Polynomial.C m)) =
      (L.map (fun s : ℕ ↦
        n • (Polynomial.X + Polynomial.C ((s : ℤ) * n - μ + m)) ^ k)).sum := by
  induction L with
  | nil => simp [Polynomial.zero_comp]
  | cons s u ih =>
    rw [List.map_cons, List.sum_cons, Polynomial.add_comp, ih, List.map_cons, List.sum_cons]
    congr 1
    rw [zsmul_eq_mul, zsmul_eq_mul, Polynomial.mul_comp, Polynomial.intCast_comp,
      Polynomial.pow_comp, Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp]
    congr 2
    rw [add_assoc, ← Polynomial.C_add, add_comm m]

/-- **Closed-Form Shifted Word Evaluation**: evaluating any word `u : List (Fin 2)` at
`shiftedPolyPair k μ n` factors into a polynomial translation over `rShiftList u` followed by
`polyShift ((u.count 1 : ℤ) * n)`. -/
theorem evalWord_shiftedPolyPair (k : ℕ) (μ n : ℤ) (u : List (Fin 2)) :
    evalWord (shiftedPolyPair k μ n) u =
      polyTrans (((rShiftList u).map (fun s : ℕ ↦
        n • (Polynomial.X + Polynomial.C ((s : ℤ) * n - μ)) ^ k)).sum) *
        polyShift ((u.count 1 : ℤ) * n) := by
  induction u with
  | nil =>
    simp
  | cons a w ih =>
    rcases fin2_eq_zero_or_one a with rfl | rfl
    · have h01 : (0 : Fin 2) ≠ 1 := by decide
      rw [evalWord_cons, shiftedPolyPair_zero, ih, ← mul_assoc, ← polyTrans_add,
        rShiftList_cons_zero, List.map_cons, List.sum_cons, List.count_cons_of_ne h01]
      congr 2
      simp [sub_eq_add_neg]
    · have hconj : polyShift n *
          polyTrans (((rShiftList w).map (fun s : ℕ ↦
            n • (Polynomial.X + Polynomial.C ((s : ℤ) * n - μ)) ^ k)).sum) =
          polyTrans (((((rShiftList w).map (fun s : ℕ ↦
            n • (Polynomial.X + Polynomial.C ((s : ℤ) * n - μ)) ^ k)).sum)).comp
              (Polynomial.X + Polynomial.C n)) * polyShift n := by
        rw [← polyShift_mul_polyTrans_mul_inv]
        simp [mul_assoc]
      rw [evalWord_cons, shiftedPolyPair_one, ih, ← mul_assoc, hconj, mul_assoc,
        ← polyShift_add, list_sum_scaled_comp_X_add_C, rShiftList_cons_one, List.map_map,
        List.count_cons_self]
      congr 1
      · congr 1
        refine congrArg List.sum (List.map_congr_left fun s _ ↦ ?_)
        dsimp only [Function.comp_apply]
        have hs : (s : ℤ) * n - μ + n = ((s + 1 : ℕ) : ℤ) * n - μ := by
          push_cast
          ring
        rw [hs]
      · congr 1
        push_cast
        ring

/-- **Cross-Term Cancellation Identity**: left-multiplying `evalWord (shiftedPolyPair k μ n) u` by
`polyTrans Q * polyShift μ` cancels `-μ` inside every `(X + C (s * n - μ)) ^ k` summand. -/
theorem polyTrans_mul_polyShift_mul_evalWord_shiftedPolyPair (k : ℕ) (Q : Polynomial ℤ)
    (μ n : ℤ) (u : List (Fin 2)) :
    (polyTrans Q * polyShift μ) * evalWord (shiftedPolyPair k μ n) u =
      polyTrans (Q + ((rShiftList u).map (fun s : ℕ ↦
        n • (Polynomial.X + Polynomial.C ((s : ℤ) * n)) ^ k)).sum) *
        polyShift (μ + (u.count 1 : ℤ) * n) := by
  rw [evalWord_shiftedPolyPair]
  have hconj : polyShift μ *
      polyTrans (((rShiftList u).map (fun s : ℕ ↦
        n • (Polynomial.X + Polynomial.C ((s : ℤ) * n - μ)) ^ k)).sum) =
      polyTrans (((((rShiftList u).map (fun s : ℕ ↦
        n • (Polynomial.X + Polynomial.C ((s : ℤ) * n - μ)) ^ k)).sum)).comp
          (Polynomial.X + Polynomial.C μ)) * polyShift μ := by
    rw [← polyShift_mul_polyTrans_mul_inv]
    simp [mul_assoc]
  calc
    (polyTrans Q * polyShift μ) *
        (polyTrans (((rShiftList u).map (fun s : ℕ ↦
          n • (Polynomial.X + Polynomial.C ((s : ℤ) * n - μ)) ^ k)).sum) *
          polyShift ((u.count 1 : ℤ) * n))
        = polyTrans Q * (polyShift μ *
            polyTrans (((rShiftList u).map (fun s : ℕ ↦
              n • (Polynomial.X + Polynomial.C ((s : ℤ) * n - μ)) ^ k)).sum)) *
            polyShift ((u.count 1 : ℤ) * n) := by simp [mul_assoc]
    _ = polyTrans Q *
          polyTrans (((((rShiftList u).map (fun s : ℕ ↦
            n • (Polynomial.X + Polynomial.C ((s : ℤ) * n - μ)) ^ k)).sum)).comp
              (Polynomial.X + Polynomial.C μ)) *
          (polyShift μ * polyShift ((u.count 1 : ℤ) * n)) := by
          rw [hconj]; simp [mul_assoc]
    _ = polyTrans (Q + ((rShiftList u).map (fun s : ℕ ↦
          n • (Polynomial.X + Polynomial.C ((s : ℤ) * n)) ^ k)).sum) *
          polyShift (μ + (u.count 1 : ℤ) * n) := by
          rw [← polyTrans_add, ← polyShift_add, list_sum_scaled_comp_X_add_C]
          refine congrArg
            (fun p ↦ polyTrans (Q + p) * polyShift (μ + (u.count 1 : ℤ) * n))
            (congrArg List.sum (List.map_congr_left fun s _ ↦ ?_))
          rw [sub_add_cancel]

/-- Every integer shift `polyShift m` belongs to `polyShiftSubgroup k`. -/
theorem polyShift_mem_polyShiftSubgroup (k : ℕ) (m : ℤ) :
    polyShift m ∈ polyShiftSubgroup k := by
  have heq : polyShift m = polyShiftOne ^ m := by
    rw [polyShiftOne_def, polyShift_zpow_eq, mul_one]
  rw [heq]
  exact Subgroup.zpow_mem _ (polyShiftOne_mem_polyShiftSubgroup k) m

/-- Both generators of `shiftedPolyPair k μ n` belong to `polyShiftSubgroup k`. -/
theorem shiftedPolyPair_mem_polyShiftSubgroup (k : ℕ) (μ n : ℤ) (i : Fin 2) :
    shiftedPolyPair k μ n i ∈ polyShiftSubgroup k := by
  fin_cases i
  · change polyTrans (n • (Polynomial.X - Polynomial.C μ) ^ k) ∈ polyShiftSubgroup k
    have hconj : polyShift (-μ) * polyAddXPow k * (polyShift (-μ))⁻¹ =
        polyTrans ((Polynomial.X - Polynomial.C μ) ^ k) := by
      rw [polyAddXPow_def, polyShift_mul_polyTrans_mul_inv]
      congr 1
      rw [Polynomial.pow_comp, Polynomial.X_comp, Polynomial.C_neg, ← sub_eq_add_neg]
    have hzpow : (polyShift (-μ) * polyAddXPow k * (polyShift (-μ))⁻¹) ^ n =
        polyTrans (n • (Polynomial.X - Polynomial.C μ) ^ k) := by
      rw [hconj, polyTrans_zpow_eq]
    rw [← hzpow]
    exact Subgroup.zpow_mem _
      ((polyShiftSubgroup k).mul_mem
        ((polyShiftSubgroup k).mul_mem (polyShift_mem_polyShiftSubgroup k (-μ))
          (polyAddXPow_mem_polyShiftSubgroup k))
        ((polyShiftSubgroup k).inv_mem (polyShift_mem_polyShiftSubgroup k (-μ)))) n
  · exact polyShift_mem_polyShiftSubgroup k n

private lemma coeff_list_sum_scaled_X_add_C_pow (L : List ℕ) (n : ℤ) (k i : ℕ) :
    (((L.map (fun s : ℕ ↦
        n • (Polynomial.X + Polynomial.C ((s : ℤ) * n)) ^ k)).sum).coeff i) =
      n ^ (k - i + 1) *
        (((L.map (fun s : ℕ ↦ (Polynomial.X + Polynomial.C (s : ℤ)) ^ k)).sum).coeff i) := by
  induction L with
  | nil => simp
  | cons s u ih =>
    rw [List.map_cons, List.sum_cons, Polynomial.coeff_add, ih, List.map_cons, List.sum_cons,
      Polynomial.coeff_add, mul_add]
    congr 1
    rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, Polynomial.coeff_X_add_C_pow,
      Polynomial.coeff_X_add_C_pow]
    ring

private lemma list_sum_X_add_C_pow_eq_of_scaled_eq {k : ℕ} {n : ℤ} (hn : n ≠ 0)
    {L₁ L₂ : List ℕ}
    (hsum : (L₁.map (fun s : ℕ ↦ n • (Polynomial.X + Polynomial.C ((s : ℤ) * n)) ^ k)).sum =
      (L₂.map (fun s : ℕ ↦ n • (Polynomial.X + Polynomial.C ((s : ℤ) * n)) ^ k)).sum) :
    (L₁.map (fun s : ℕ ↦ (Polynomial.X + Polynomial.C (s : ℤ)) ^ k)).sum =
      (L₂.map (fun s : ℕ ↦ (Polynomial.X + Polynomial.C (s : ℤ)) ^ k)).sum := by
  ext i
  have hci := congrArg (fun p : Polynomial ℤ ↦ p.coeff i) hsum
  rw [coeff_list_sum_scaled_X_add_C_pow, coeff_list_sum_scaled_X_add_C_pow] at hci
  exact mul_left_cancel₀ (pow_ne_zero (k - i + 1) hn) hci

/-- **Scaled Word Injectivity for All `1 ≤ k`**: for any `1 ≤ k`, nonzero step `n : ℤ`, and words
`u₁, u₂ ∈ boundedWords 2 (k + 1)`, equality of `(u.count 1 : ℤ) * n` and of the scaled translation
sums `∑ s ∈ rShiftList u, n • (X + C (s * n)) ^ k` forces `u₁ = u₂`. -/
theorem eq_of_count_and_scaled_sum_X_add_C_pow_eq {k : ℕ} (hk : 1 ≤ k) {n : ℤ} (hn : n ≠ 0)
    {u₁ u₂ : List (Fin 2)} (hu₁ : u₁ ∈ boundedWords 2 (k + 1))
    (hu₂ : u₂ ∈ boundedWords 2 (k + 1))
    (hcnt : (u₁.count 1 : ℤ) * n = (u₂.count 1 : ℤ) * n)
    (hsum : ((rShiftList u₁).map (fun s : ℕ ↦
        n • (Polynomial.X + Polynomial.C ((s : ℤ) * n)) ^ k)).sum =
      ((rShiftList u₂).map (fun s : ℕ ↦
        n • (Polynomial.X + Polynomial.C ((s : ℤ) * n)) ^ k)).sum) :
    u₁ = u₂ := by
  have hc1 : (u₁.count 1 : ℤ) = (u₂.count 1 : ℤ) := mul_right_cancel₀ hn hcnt
  have hunscaled := list_sum_X_add_C_pow_eq_of_scaled_eq hn hsum
  have heval : evalWord (polyShiftGen k) u₁ (Polynomial.X ^ k) =
      evalWord (polyShiftGen k) u₂ (Polynomial.X ^ k) := by
    rw [evalWord_polyShiftGen_apply, evalWord_polyShiftGen_apply, hc1, hunscaled]
  exact injOn_evalWord_polyShiftGen_X_pow hk hu₁ hu₂ heval

/-- **Scaled Word Injectivity at `k = 2` on `boundedWords 2 4`**: for any nonzero step `n : ℤ` and
words `u₁, u₂ ∈ boundedWords 2 4`, equality of `(u.count 1 : ℤ) * n` and of the scaled quadratic
translation sums `∑ s ∈ rShiftList u, n • (X + C (s * n)) ^ 2` forces `u₁ = u₂`. -/
theorem eq_of_count_and_scaled_sum_sq_eq_four {n : ℤ} (hn : n ≠ 0)
    {u₁ u₂ : List (Fin 2)} (hu₁ : u₁ ∈ boundedWords 2 4) (hu₂ : u₂ ∈ boundedWords 2 4)
    (hcnt : (u₁.count 1 : ℤ) * n = (u₂.count 1 : ℤ) * n)
    (hsum : ((rShiftList u₁).map (fun s : ℕ ↦
        n • (Polynomial.X + Polynomial.C ((s : ℤ) * n)) ^ 2)).sum =
      ((rShiftList u₂).map (fun s : ℕ ↦
        n • (Polynomial.X + Polynomial.C ((s : ℤ) * n)) ^ 2)).sum) :
    u₁ = u₂ := by
  have hc1 : (u₁.count 1 : ℤ) = (u₂.count 1 : ℤ) := mul_right_cancel₀ hn hcnt
  have hunscaled := list_sum_X_add_C_pow_eq_of_scaled_eq hn hsum
  have heval : evalWord (polyShiftGen 2) u₁ = evalWord (polyShiftGen 2) u₂ := by
    ext P : 1
    rw [evalWord_polyShiftGen_apply, evalWord_polyShiftGen_apply, hc1, hunscaled]
  exact injOn_evalWord_polyShiftGen_two_four hu₁ hu₂ heval

end ShiftedPolyPair

/-! ### 3. Newton forward-difference integer-polynomial decomposition -/

section NewtonForwardDifferences

/-- The `j`-th iterated forward difference $\Delta^j f(z)$ of a function `f : ℤ → M` into an
additive commutative group `M`, defined by $\Delta^0 f = f$ and
$\Delta^{j+1} f(z) = \Delta^j f(z + 1) - \Delta^j f(z)$. -/
def iterFwdDiff {M : Type*} [AddCommGroup M] : ℕ → (ℤ → M) → ℤ → M
  | 0, f, z => f z
  | j + 1, f, z => iterFwdDiff j f (z + 1) - iterFwdDiff j f z

@[simp, grind =]
theorem iterFwdDiff_zero {M : Type*} [AddCommGroup M] (f : ℤ → M) (z : ℤ) :
    iterFwdDiff 0 f z = f z := by rfl

@[simp, grind =]
theorem iterFwdDiff_succ {M : Type*} [AddCommGroup M] (j : ℕ) (f : ℤ → M) (z : ℤ) :
    iterFwdDiff (j + 1) f z = iterFwdDiff j f (z + 1) - iterFwdDiff j f z := by rfl

/-- Shift step identity $\Delta^j f(z + 1) = \Delta^j f(z) + \Delta^{j + 1} f(z)$. -/
theorem iterFwdDiff_add_one {M : Type*} [AddCommGroup M] (j : ℕ) (f : ℤ → M) (z : ℤ) :
    iterFwdDiff j f (z + 1) = iterFwdDiff j f z + iterFwdDiff (j + 1) f z := by
  rw [iterFwdDiff_succ, add_sub_cancel]

/-- Iterated forward differences commute with integer scalar multiplication `zsmul`. -/
theorem iterFwdDiff_zsmul {M : Type*} [AddCommGroup M] (j : ℕ) (g : ℤ → ℤ) (a : M) (z : ℤ) :
    iterFwdDiff j (fun x ↦ g x • a) z = iterFwdDiff j g z • a := by
  induction j generalizing z with
  | zero => rfl
  | succ j ih =>
    rw [iterFwdDiff_succ, ih, ih, ← sub_smul, ← iterFwdDiff_succ]

/-- Iterated forward differences commute with finite sums. -/
theorem iterFwdDiff_finset_sum {M ι : Type*} [AddCommGroup M] (s : Finset ι) (j : ℕ)
    (g : ι → ℤ → M) (z : ℤ) :
    iterFwdDiff j (fun x ↦ ∑ i ∈ s, g i x) z = ∑ i ∈ s, iterFwdDiff j (g i) z := by
  induction j generalizing z with
  | zero => rfl
  | succ j ih =>
    rw [iterFwdDiff_succ, ih, ih, ← Finset.sum_sub_distrib]
    rfl

/-- Additive subgroups are closed under `iterFwdDiff`. -/
theorem iterFwdDiff_mem {M : Type*} [AddCommGroup M] (H : AddSubgroup M) {f : ℤ → M}
    (hf : ∀ z : ℤ, f z ∈ H) (j : ℕ) (z : ℤ) :
    iterFwdDiff j f z ∈ H := by
  induction j generalizing z with
  | zero => exact hf z
  | succ j ih => exact H.sub_mem (ih (z + 1)) (ih z)

/-- The scaled integer binomial polynomial
$(D! / j!) X \prod_{r = 1}^{j - 1} (D! X - r) \in \mathbb{Z}[X]$, which vanishes at $0$ and agrees
with $\binom{D! X}{j}$ whenever $1 \le j \le D$. -/
noncomputable def scaledBinomPoly (D j : ℕ) : Polynomial ℤ :=
  Polynomial.C ((D.factorial / j.factorial : ℕ) : ℤ) * Polynomial.X *
    ∏ r ∈ Finset.Ico 1 j,
      (Polynomial.C (D.factorial : ℤ) * Polynomial.X - Polynomial.C (r : ℤ))

/-- Definitional equality for `scaledBinomPoly`. -/
theorem scaledBinomPoly_def (D j : ℕ) :
    scaledBinomPoly D j =
      Polynomial.C ((D.factorial / j.factorial : ℕ) : ℤ) * Polynomial.X *
        ∏ r ∈ Finset.Ico 1 j,
          (Polynomial.C (D.factorial : ℤ) * Polynomial.X - Polynomial.C (r : ℤ)) := by rfl

@[simp, grind =]
theorem eval_zero_scaledBinomPoly (D j : ℕ) :
    (scaledBinomPoly D j).eval 0 = 0 := by
  simp [scaledBinomPoly]

private noncomputable def ratBinomPoly (j : ℕ) : Polynomial ℚ :=
  Polynomial.C (j.factorial : ℚ)⁻¹ *
    ∏ r ∈ Finset.range j, (Polynomial.X - Polynomial.C (r : ℚ))

private lemma natDegree_prod_X_sub_C_le (j : ℕ) :
    (∏ r ∈ Finset.range j, (Polynomial.X - Polynomial.C (r : ℚ))).natDegree ≤ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.prod_range_succ]
    refine (Polynomial.natDegree_mul_le).trans ?_
    have hdeg1 : (Polynomial.X - Polynomial.C (j : ℚ)).natDegree ≤ 1 := by
      rw [Polynomial.natDegree_X_sub_C]
    omega

private lemma natDegree_ratBinomPoly_le (j : ℕ) :
    (ratBinomPoly j).natDegree ≤ j :=
  Polynomial.natDegree_mul_le.trans (by
    rw [Polynomial.natDegree_C, zero_add]
    exact natDegree_prod_X_sub_C_le j)

private lemma prod_range_sub_eq_descFactorial (N j : ℕ) :
    ∏ r ∈ Finset.range j, ((N : ℚ) - (r : ℚ)) = (N.descFactorial j : ℚ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    by_cases hlt : N < j + 1
    · rw [Finset.prod_eq_zero (Finset.mem_range.mpr hlt) (sub_self _),
        Nat.descFactorial_eq_zero_iff_lt.mpr hlt, Nat.cast_zero]
    · have hle : j ≤ N := by omega
      rw [Finset.prod_range_succ, ih, Nat.descFactorial_succ, Nat.cast_mul,
        Nat.cast_sub hle, mul_comm]

private lemma eval_ratBinomPoly_natCast (N j : ℕ) :
    (ratBinomPoly j).eval (N : ℚ) = (N.choose j : ℚ) := by
  have hfac : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  rw [ratBinomPoly, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  rw [prod_range_sub_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.cast_mul, inv_mul_cancel_left₀ hfac]

private lemma map_rat_scaledBinomPoly {D j : ℕ} (hj1 : 1 ≤ j) (hjD : j ≤ D) :
    (scaledBinomPoly D j).map (Int.castRingHom ℚ) =
      (ratBinomPoly j).comp (Polynomial.C (D.factorial : ℚ) * Polynomial.X) := by
  have hdvd : j.factorial ∣ D.factorial := Nat.factorial_dvd_factorial hjD
  have hfac : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hdiv : ((D.factorial / j.factorial : ℕ) : ℚ) =
      (j.factorial : ℚ)⁻¹ * (D.factorial : ℚ) := by
    refine (eq_inv_mul_iff_mul_eq₀ hfac).mpr ?_
    exact_mod_cast Nat.mul_div_cancel' hdvd
  have hrange : Finset.range j = insert 0 (Finset.Ico 1 j) := by
    ext r
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  rw [scaledBinomPoly, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_X, Polynomial.map_prod]
  simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
    Int.coe_castRingHom, Int.cast_natCast]
  rw [ratBinomPoly, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.prod_comp, hrange,
    Finset.prod_insert (by simp)]
  simp only [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, Nat.cast_zero,
    map_zero, sub_zero]
  rw [hdiv, Polynomial.C_mul]
  simp only [mul_assoc]

private lemma newton_sum_range_eq (g : ℤ → ℚ) (N : ℕ) (z : ℤ) :
    ∑ j ∈ Finset.range (N + 1), (N.choose j : ℚ) * iterFwdDiff j g z = g (z + (N : ℤ)) := by
  induction N generalizing z with
  | zero =>
    simp
  | succ N ih =>
    have hstep := ih (z + 1)
    have hshift : z + 1 + (N : ℤ) = z + ((N + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hshift] at hstep
    rw [← hstep]
    simp_rw [iterFwdDiff_add_one, mul_add, Finset.sum_add_distrib]
    rw [Finset.sum_range_succ' _ (N + 1)]
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, iterFwdDiff_zero]
    have hpascal :
        ∑ k ∈ Finset.range (N + 1), ((N + 1).choose (k + 1) : ℚ) * iterFwdDiff (k + 1) g z =
          (∑ k ∈ Finset.range (N + 1), (N.choose k : ℚ) * iterFwdDiff (k + 1) g z) +
            ∑ k ∈ Finset.range (N + 1), (N.choose (k + 1) : ℚ) * iterFwdDiff (k + 1) g z := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Nat.choose_succ_succ, Nat.cast_add, add_mul]
    rw [hpascal]
    have htail :
        (∑ k ∈ Finset.range (N + 1), (N.choose (k + 1) : ℚ) * iterFwdDiff (k + 1) g z) + g z =
          ∑ j ∈ Finset.range (N + 1), (N.choose j : ℚ) * iterFwdDiff j g z := by
      rw [Finset.sum_range_succ _ N, Nat.choose_succ_self, Nat.cast_zero, zero_mul, add_zero,
        Finset.sum_range_succ' _ N]
      simp
    linarith

private lemma eval_finset_sum_poly {R ι : Type*} [CommSemiring R] (s : Finset ι)
    (p : ι → Polynomial R) (x : R) :
    (∑ j ∈ s, p j).eval x = ∑ j ∈ s, (p j).eval x :=
  map_sum (Polynomial.evalRingHom x) p s

private lemma poly_rat_eq_of_eval_range_eq {D : ℕ} {P Q : Polynomial ℚ}
    (hP : P.natDegree ≤ D) (hQ : Q.natDegree ≤ D)
    (heval : ∀ N ∈ Finset.range (D + 1), P.eval (N : ℚ) = Q.eval (N : ℚ)) :
    P = Q := by
  by_contra hne
  have hsub_ne : P - Q ≠ 0 := sub_ne_zero.mpr hne
  let S : Finset ℚ := (Finset.range (D + 1)).map ⟨Nat.cast, Nat.cast_injective⟩
  have hsub_roots : S.val ≤ (P - Q).roots := by
    rw [Multiset.le_iff_count]
    intro x
    by_cases hx : x ∈ S
    · have hle1 : S.val.count x ≤ 1 := Multiset.nodup_iff_count_le_one.mp S.nodup x
      rcases Finset.mem_map.mp hx with ⟨N, hN, rfl⟩
      have hroot : Polynomial.IsRoot (P - Q) (N : ℚ) := by
        rw [Polynomial.IsRoot.def, Polynomial.eval_sub, heval N hN, sub_self]
      have hpos : 1 ≤ (P - Q).roots.count (N : ℚ) :=
        Multiset.count_pos.mpr ((Polynomial.mem_roots hsub_ne).mpr hroot)
      exact hle1.trans hpos
    · rw [Multiset.count_eq_zero.mpr hx]
      exact Nat.zero_le _
  have hcard1 : D + 1 ≤ (P - Q).roots.card := by
    have hS : S.card = D + 1 := by simp [S]
    rw [← hS]
    exact Multiset.card_le_card hsub_roots
  have hcard2 : (P - Q).roots.card ≤ D :=
    (Polynomial.card_roots' (P - Q)).trans
      ((Polynomial.natDegree_sub_le P Q).trans (max_le hP hQ))
  omega

/-- **Integer Factorial-Power Newton Identity**: for every degree bound `D : ℕ`, exponent `m` with
`1 ≤ m ≤ D`, and `t : ℤ`,
`((D! : ℤ) * t) ^ m = ∑ j ∈ Finset.Icc 1 D, (scaledBinomPoly D j).eval t * Δ^j (z ↦ z ^ m)(0)`. -/
theorem int_pow_mul_factorial_eq_sum_scaledBinomPoly {D m : ℕ} (hm1 : 1 ≤ m) (hmD : m ≤ D)
    (t : ℤ) :
    ((D.factorial : ℤ) * t) ^ m =
      ∑ j ∈ Finset.Icc 1 D,
        (scaledBinomPoly D j).eval t * iterFwdDiff j (fun z : ℤ ↦ z ^ m) 0 := by
  let gZ : ℤ → ℤ := fun z ↦ z ^ m
  let gQ : ℤ → ℚ := fun z ↦ (z : ℚ) ^ m
  have hcast_diff : ∀ j : ℕ, ∀ z : ℤ, ((iterFwdDiff j gZ z : ℤ) : ℚ) = iterFwdDiff j gQ z := by
    intro j
    induction j with
    | zero => intro z; simp [gZ, gQ]
    | succ j ih =>
      intro z
      rw [iterFwdDiff_succ, Int.cast_sub, ih, ih, iterFwdDiff_succ]
  let P : Polynomial ℚ := Polynomial.X ^ m
  let Q : Polynomial ℚ :=
    ∑ j ∈ Finset.Icc 1 D, ratBinomPoly j * Polynomial.C (iterFwdDiff j gQ 0)
  have hP_deg : P.natDegree ≤ D := by simpa [P] using hmD
  have hQ_deg : Q.natDegree ≤ D := by
    refine (Polynomial.natDegree_sum_le (Finset.Icc 1 D) _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le D, fun j hj ↦ ?_⟩
    rw [Finset.mem_Icc] at hj
    refine Polynomial.natDegree_mul_le.trans ?_
    rw [Polynomial.natDegree_C, add_zero]
    exact (natDegree_ratBinomPoly_le j).trans hj.2
  have hPQ : P = Q := by
    refine poly_rat_eq_of_eval_range_eq hP_deg hQ_deg fun N hN ↦ ?_
    rw [Finset.mem_range] at hN
    have hN_le : N ≤ D := by omega
    have hnewton := newton_sum_range_eq gQ N 0
    rw [zero_add] at hnewton
    have hextend :
        ∑ j ∈ Finset.range (D + 1), (N.choose j : ℚ) * iterFwdDiff j gQ 0 = gQ (N : ℤ) := by
      rw [← hnewton]
      symm
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hj ↦ ?_
      rw [Finset.mem_range] at hj
      rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]
    have hrange_split : Finset.range (D + 1) = insert 0 (Finset.Icc 1 D) := by
      ext j
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    have hgQ0 : iterFwdDiff 0 gQ 0 = 0 := by
      simp [gQ, zero_pow (Nat.ne_of_gt hm1)]
    rw [hrange_split, Finset.sum_insert (by simp), hgQ0, mul_zero, zero_add] at hextend
    simp only [P, Q, Polynomial.eval_pow, Polynomial.eval_X, eval_finset_sum_poly,
      Polynomial.eval_mul, Polynomial.eval_C, eval_ratBinomPoly_natCast]
    simpa [gQ] using hextend.symm
  have hevalQ :=
    congrArg (fun R : Polynomial ℚ ↦ R.eval ((D.factorial : ℚ) * (t : ℚ))) hPQ
  simp only [P, Q, Polynomial.eval_pow, Polynomial.eval_X, eval_finset_sum_poly,
    Polynomial.eval_mul, Polynomial.eval_C] at hevalQ
  have hterm : ∀ j ∈ Finset.Icc 1 D,
      (ratBinomPoly j).eval ((D.factorial : ℚ) * (t : ℚ)) * iterFwdDiff j gQ 0 =
        (((scaledBinomPoly D j).eval t * iterFwdDiff j gZ 0 : ℤ) : ℚ) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hmap := congrArg (fun R : Polynomial ℚ ↦ R.eval (t : ℚ))
      (map_rat_scaledBinomPoly hj.1 hj.2)
    rw [Polynomial.eval_map, Polynomial.eval₂_at_intCast, Int.coe_castRingHom,
      Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at hmap
    change (((scaledBinomPoly D j).eval t : ℤ) : ℚ) =
      (ratBinomPoly j).eval ((D.factorial : ℚ) * (t : ℚ)) at hmap
    rw [← hmap, ← hcast_diff j 0, Int.cast_mul]
  refine Int.cast_injective (α := ℚ) ?_
  calc
    ((((D.factorial : ℤ) * t) ^ m : ℤ) : ℚ)
        = ((D.factorial : ℚ) * (t : ℚ)) ^ m := by push_cast; rfl
    _ = ∑ j ∈ Finset.Icc 1 D,
          (ratBinomPoly j).eval ((D.factorial : ℚ) * (t : ℚ)) * iterFwdDiff j gQ 0 := hevalQ
    _ = ∑ j ∈ Finset.Icc 1 D,
          (((scaledBinomPoly D j).eval t * iterFwdDiff j gZ 0 : ℤ) : ℚ) :=
          Finset.sum_congr rfl hterm
    _ = ((∑ j ∈ Finset.Icc 1 D,
          (scaledBinomPoly D j).eval t * iterFwdDiff j (fun z : ℤ ↦ z ^ m) 0 : ℤ) : ℚ) := by
          simp [gZ]

/-- **Newton Forward-Difference Decomposition in Additive Commutative Groups**: for any `D : ℕ`,
coefficients `c : ℕ → A` in an additive commutative group `A`, and integer polynomial map
`f n = ∑ m ∈ Finset.Icc 1 D, n ^ m • c m`, evaluating `f` at `(D! : ℤ) * t` decomposes as
`∑ j ∈ Finset.Icc 1 D, (scaledBinomPoly D j).eval t • iterFwdDiff j f 0`. -/
theorem zpow_sum_eq_sum_scaledBinomPoly_smul {A : Type*} [AddCommGroup A] (D : ℕ) (c : ℕ → A)
    (t : ℤ) :
    (∑ m ∈ Finset.Icc 1 D, ((D.factorial : ℤ) * t) ^ m • c m) =
      ∑ j ∈ Finset.Icc 1 D,
        (scaledBinomPoly D j).eval t •
          iterFwdDiff j (fun n : ℤ ↦ ∑ m ∈ Finset.Icc 1 D, n ^ m • c m) 0 := by
  have hlhs :
      (∑ m ∈ Finset.Icc 1 D, ((D.factorial : ℤ) * t) ^ m • c m) =
        ∑ m ∈ Finset.Icc 1 D,
          ∑ j ∈ Finset.Icc 1 D,
            ((scaledBinomPoly D j).eval t *
              iterFwdDiff j (fun z : ℤ ↦ z ^ m) 0) • c m := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_Icc] at hm
    rw [int_pow_mul_factorial_eq_sum_scaledBinomPoly hm.1 hm.2 t, Finset.sum_smul]
  rw [hlhs, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [iterFwdDiff_finset_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [iterFwdDiff_zsmul, mul_smul]

/-- Subgroup-lifted variant of `zpow_sum_eq_sum_scaledBinomPoly_smul`: when `H : AddSubgroup A`
contains every value of `f n = ∑ m ∈ Finset.Icc 1 D, n ^ m • c m`, all iterated forward differences
at `0` lie in `H` and the Newton decomposition holds inside `H`. -/
theorem zpow_sum_eq_sum_scaledBinomPoly_smul_addSubgroup {A : Type*} [AddCommGroup A]
    (H : AddSubgroup A) (D : ℕ) (c : ℕ → A)
    (hfH : ∀ n : ℤ, (∑ m ∈ Finset.Icc 1 D, n ^ m • c m) ∈ H) (t : ℤ) :
    (⟨∑ m ∈ Finset.Icc 1 D, ((D.factorial : ℤ) * t) ^ m • c m, hfH ((D.factorial : ℤ) * t)⟩ : H) =
      ∑ j ∈ Finset.Icc 1 D,
        (scaledBinomPoly D j).eval t •
          (⟨iterFwdDiff j (fun n : ℤ ↦ ∑ m ∈ Finset.Icc 1 D, n ^ m • c m) 0,
            iterFwdDiff_mem H hfH j 0⟩ : H) := by
  apply Subtype.ext
  change (∑ m ∈ Finset.Icc 1 D, ((D.factorial : ℤ) * t) ^ m • c m) =
    H.subtype (∑ j ∈ Finset.Icc 1 D,
      (scaledBinomPoly D j).eval t •
        (⟨iterFwdDiff j (fun n : ℤ ↦ ∑ m ∈ Finset.Icc 1 D, n ^ m • c m) 0,
          iterFwdDiff_mem H hfH j 0⟩ : H))
  rw [map_sum]
  simp only [AddSubgroup.coe_subtype]
  exact zpow_sum_eq_sum_scaledBinomPoly_smul D c t

end NewtonForwardDifferences

/-! ### 4. Rank-`2` polynomial Ramsey theorems and `RestrictedNilprogressionVdW 3 3 2` -/

section RankTwoRamsey

private noncomputable def polyTransAddSubgroup (k : ℕ) : AddSubgroup (Polynomial ℤ) where
  carrier := {q : Polynomial ℤ | polyTrans q ∈ polyShiftSubgroup k}
  zero_mem' := by simp
  add_mem' := fun {q₁ q₂} h₁ h₂ ↦ by
    rw [Set.mem_ofPred_eq, polyTrans_add]
    exact (polyShiftSubgroup k).mul_mem h₁ h₂
  neg_mem' := fun {q} h ↦ by
    rw [Set.mem_ofPred_eq, polyTrans_neg]
    exact (polyShiftSubgroup k).inv_mem h

private noncomputable def polyShiftParam (k : ℕ) (x : polyTransAddSubgroup k × ℤ) :
    polyShiftSubgroup k :=
  ⟨polyTrans x.1.1, x.1.2⟩ * (polyShiftSubgroupGen k 1) ^ x.2

private lemma coe_polyShiftParam (k : ℕ) (x : polyTransAddSubgroup k × ℤ) :
    ((polyShiftParam k x : polyShiftSubgroup k) : Equiv.Perm (Polynomial ℤ)) =
      polyTrans x.1.1 * polyShift x.2 := by
  rw [polyShiftParam, Subgroup.coe_mul, Subgroup.coe_zpow, coe_polyShiftSubgroupGen,
    polyShiftGen_one, polyShiftOne_def, polyShift_zpow_eq, mul_one]

private lemma eq_and_eq_of_polyTrans_mul_polyShift_eq {q₁ q₂ : Polynomial ℤ} {m₁ m₂ : ℤ}
    (h : polyTrans q₁ * polyShift m₁ = polyTrans q₂ * polyShift m₂) :
    q₁ = q₂ ∧ m₁ = m₂ := by
  have h0 := congrArg (fun f : Equiv.Perm (Polynomial ℤ) ↦ f 0) h
  simp only [Equiv.Perm.coe_mul, Function.comp_apply, polyShift_apply, Polynomial.zero_comp,
    polyTrans_apply, zero_add] at h0
  subst h0
  have hm_perm : polyShift m₁ = polyShift m₂ := mul_left_cancel h
  have hX := congrArg (fun f : Equiv.Perm (Polynomial ℤ) ↦ (f Polynomial.X).coeff 0) hm_perm
  simpa [polyShift_apply, Polynomial.X_comp] using hX

private noncomputable def scaledWordTransPoly (k : ℕ) (u : List (Fin 2)) (n : ℤ) :
    Polynomial ℤ :=
  ((rShiftList u).map (fun s : ℕ ↦
    n • (Polynomial.X + Polynomial.C ((s : ℤ) * n)) ^ k)).sum

private lemma evalWord_shiftedPolyPair_mem (k : ℕ) (μ n : ℤ) (u : List (Fin 2)) :
    evalWord (shiftedPolyPair k μ n) u ∈ polyShiftSubgroup k := by
  induction u with
  | nil => simp
  | cons a w ih =>
    rw [evalWord_cons]
    exact (polyShiftSubgroup k).mul_mem (shiftedPolyPair_mem_polyShiftSubgroup k μ n a) ih

private lemma scaledWordTransPoly_mem (k : ℕ) (u : List (Fin 2)) (n : ℤ) :
    scaledWordTransPoly k u n ∈ polyTransAddSubgroup k := by
  change polyTrans (scaledWordTransPoly k u n) ∈ polyShiftSubgroup k
  have heval := evalWord_shiftedPolyPair k 0 n u
  simp only [sub_zero] at heval
  have heq : polyTrans (scaledWordTransPoly k u n) =
      evalWord (shiftedPolyPair k 0 n) u * (polyShift ((u.count 1 : ℤ) * n))⁻¹ := by
    rw [heval]
    simp [scaledWordTransPoly, mul_assoc]
  rw [heq]
  exact (polyShiftSubgroup k).mul_mem (evalWord_shiftedPolyPair_mem k 0 n u)
    ((polyShiftSubgroup k).inv_mem (polyShift_mem_polyShiftSubgroup k ((u.count 1 : ℤ) * n)))

private lemma coeff_list_sum_X_add_C_pow_eq_zero_of_lt (L : List ℕ) {k j : ℕ} (hkj : k < j) :
    (((L.map (fun s : ℕ ↦ (Polynomial.X + Polynomial.C (s : ℤ)) ^ k)).sum).coeff j) = 0 := by
  induction L with
  | nil => simp
  | cons s u ih =>
    rw [List.map_cons, List.sum_cons, Polynomial.coeff_add, ih, add_zero,
      Polynomial.coeff_X_add_C_pow, Nat.choose_eq_zero_of_lt hkj, Nat.cast_zero, mul_zero]

private noncomputable def wordPowerCoeff (k : ℕ) (u : List (Fin 2)) (m : ℕ) : Polynomial ℤ :=
  Polynomial.monomial (k + 1 - m)
    ((((rShiftList u).map (fun s : ℕ ↦
      (Polynomial.X + Polynomial.C (s : ℤ)) ^ k)).sum).coeff (k + 1 - m))

private lemma scaledWordTransPoly_eq_sum_zpow (k : ℕ) (u : List (Fin 2)) (n : ℤ) :
    scaledWordTransPoly k u n =
      ∑ m ∈ Finset.Icc 1 (k + 1), n ^ m • wordPowerCoeff k u m := by
  let P_u : Polynomial ℤ :=
    ((rShiftList u).map (fun s : ℕ ↦ (Polynomial.X + Polynomial.C (s : ℤ)) ^ k)).sum
  ext j
  rw [scaledWordTransPoly, coeff_list_sum_scaled_X_add_C_pow, Polynomial.finsetSum_coeff]
  change n ^ (k - j + 1) * P_u.coeff j =
    ∑ m ∈ Finset.Icc 1 (k + 1),
      (n ^ m • Polynomial.monomial (k + 1 - m) (P_u.coeff (k + 1 - m))).coeff j
  by_cases hjk : j ≤ k
  · have hmem : k + 1 - j ∈ Finset.Icc 1 (k + 1) := by
      rw [Finset.mem_Icc]
      omega
    rw [Finset.sum_eq_single (k + 1 - j)]
    · have hsub : k + 1 - (k + 1 - j) = j := by omega
      have hexp : k + 1 - j = k - j + 1 := by omega
      rw [AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_monomial, hsub,
        Finsupp.single_eq_same, smul_eq_mul, hexp]
    · intro m hm hm_ne
      rw [Finset.mem_Icc] at hm
      rw [AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_monomial, Finsupp.single_apply,
        ite_eq_right (by omega), smul_zero]
    · intro hnot
      exact absurd hmem hnot
  · have hkj : k < j := by omega
    rw [show P_u.coeff j = 0 from coeff_list_sum_X_add_C_pow_eq_zero_of_lt (rShiftList u) hkj,
      mul_zero]
    symm
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    rw [Finset.mem_Icc] at hm
    rw [AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_monomial, Finsupp.single_apply,
      ite_eq_right (by omega), smul_zero]

private lemma evalWord_conj_mul {G : Type*} [Group G] {d : ℕ} (a : G) (y : Fin d → G)
    (w : List (Fin d)) :
    evalWord (fun i ↦ a * y i * a⁻¹) w * a = a * evalWord y w := by
  induction w with
  | nil => simp
  | cons i u ih =>
    calc
      evalWord (fun r ↦ a * y r * a⁻¹) (i :: u) * a
          = (a * y i * a⁻¹) * (evalWord (fun r ↦ a * y r * a⁻¹) u * a) := by
            rw [evalWord_cons, mul_assoc]
      _ = (a * y i * a⁻¹) * (a * evalWord y u) := by rw [ih]
      _ = a * (y i * evalWord y u) := by simp [mul_assoc]
      _ = a * evalWord y (i :: u) := by rw [evalWord_cons]

private lemma exists_mono_nondegNilprogression_polyShiftSubgroup_of_scaled_inj {k ℓ : ℕ}
    (hinj_scaled : ∀ {n : ℤ}, n ≠ 0 →
      ∀ {u₁ u₂ : List (Fin 2)},
        u₁ ∈ boundedWords 2 (ℓ + 1) → u₂ ∈ boundedWords 2 (ℓ + 1) →
        (u₁.count 1 : ℤ) * n = (u₂.count 1 : ℤ) * n →
        scaledWordTransPoly k u₁ n = scaledWordTransPoly k u₂ n → u₁ = u₂)
    {κ : Type*} [Finite κ] (c : polyShiftSubgroup k → κ) :
    ∃ (col : κ) (A : Finset (polyShiftSubgroup k)),
      IsNondegNilprogression (k + 1) ℓ 2 (polyShiftSubgroup k) A ∧
        ∀ g ∈ A, c g = col := by
  classical
  let W : Finset (List (Fin 2)) := boundedWords 2 (ℓ + 1)
  let J : Finset ℕ := Finset.Icc 1 (k + 1)
  let ι : Type := (↥W × ↥J) ⊕ Unit
  let M : Type := polyTransAddSubgroup k × ℤ
  have hfH : ∀ (w : List (Fin 2)) (n : ℤ),
      (∑ m ∈ J, n ^ m • wordPowerCoeff k w m) ∈ polyTransAddSubgroup k := fun w n ↦ by
    rw [← scaledWordTransPoly_eq_sum_zpow]
    exact scaledWordTransPoly_mem k w n
  let deltaElem : List (Fin 2) → ℕ → polyTransAddSubgroup k := fun w j ↦
    ⟨iterFwdDiff j (fun n : ℤ ↦ ∑ m ∈ J, n ^ m • wordPowerCoeff k w m) 0,
      iterFwdDiff_mem (polyTransAddSubgroup k) (hfH w) j 0⟩
  let v : ι → M := fun
    | Sum.inl (w, j) => (deltaElem w.1 j.1, 0)
    | Sum.inr () => (0, ((k + 1).factorial : ℤ))
  let p : ↥W → ι → Polynomial ℤ := fun w i ↦
    match i with
    | Sum.inl (w', j) => if w' = w then scaledBinomPoly (k + 1) j.1 else 0
    | Sum.inr () => Polynomial.C (w.1.count 1 : ℤ) * Polynomial.X
  let F : Finset (ι → Polynomial ℤ) := Finset.univ.image p
  have hF : ∀ q ∈ F, ∀ i : ι, (q i).eval 0 = 0 := by
    intro q hq i
    rcases Finset.mem_image.mp hq with ⟨w, _, rfl⟩
    rcases i with ⟨w', j⟩ | ⟨⟩
    · dsimp only [p]
      split_ifs <;> simp
    · simp [p]
  obtain ⟨_, _, _, hRamsey⟩ := Combinatorics.exists_mono_poly_addCommGroup (κ := κ) F hF
  obtain ⟨u, d, col, _, hd1, _, _, hmono⟩ :=
    hRamsey (0 : M) v (fun m ↦ c (polyShiftParam k m))
  let base : M := ∑ i : ι, u i • v i
  let n : ℤ := ((k + 1).factorial : ℤ) * (d : ℤ)
  have hn_pos : 0 < n := by
    refine mul_pos (Int.natCast_pos.mpr (Nat.factorial_pos (k + 1))) ?_
    omega
  have hn : n ≠ 0 := ne_of_gt hn_pos
  have hzsmul : ∀ (z : ℤ) (q : polyTransAddSubgroup k) (m : ℤ),
      z • (q, m) = (z • q, z • m) := fun z q m ↦
    Prod.ext ((AddMonoidHom.fst (polyTransAddSubgroup k) ℤ).map_zsmul z (q, m))
      ((AddMonoidHom.snd (polyTransAddSubgroup k) ℤ).map_zsmul z (q, m))
  have hsum_eval : ∀ w : ↥W,
      ∑ i : ι, (p w i).eval (d : ℤ) • v i =
        (⟨scaledWordTransPoly k w.1 n, scaledWordTransPoly_mem k w.1 n⟩,
          (w.1.count 1 : ℤ) * n) := by
    intro w
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    have hinl :
        (∑ w' : ↥W, ∑ j : ↥J, (p w (Sum.inl (w', j))).eval (d : ℤ) • v (Sum.inl (w', j))) =
          (⟨scaledWordTransPoly k w.1 n, scaledWordTransPoly_mem k w.1 n⟩, 0) := by
      rw [Finset.sum_eq_single w]
      · have hterm : ∀ j : ↥J,
            (p w (Sum.inl (w, j))).eval (d : ℤ) • v (Sum.inl (w, j)) =
              ((scaledBinomPoly (k + 1) j.1).eval (d : ℤ) • deltaElem w.1 j.1, (0 : ℤ)) :=
          fun j ↦ by simp [p, v, hzsmul]
        simp_rw [hterm]
        have hj_sum :
            (∑ j : ↥J,
              ((scaledBinomPoly (k + 1) j.1).eval (d : ℤ) • deltaElem w.1 j.1, (0 : ℤ))) =
              (∑ j ∈ J, (scaledBinomPoly (k + 1) j).eval (d : ℤ) • deltaElem w.1 j, 0) := by
          ext : 1
          · rw [Prod.fst_sum, Finset.univ_eq_attach]
            exact Finset.sum_attach J (fun j ↦
              (scaledBinomPoly (k + 1) j).eval (d : ℤ) • deltaElem w.1 j)
          · rw [Prod.snd_sum]
            simp
        rw [hj_sum]
        congr 1
        have hdecomp := zpow_sum_eq_sum_scaledBinomPoly_smul_addSubgroup
          (polyTransAddSubgroup k) (k + 1) (wordPowerCoeff k w.1) (hfH w.1) (d : ℤ)
        refine hdecomp.symm.trans ?_
        apply Subtype.ext
        exact (scaledWordTransPoly_eq_sum_zpow k w.1 n).symm
      · intro w' _ hw'
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        simp [p, hw']
      · intro hnot
        exact absurd (Finset.mem_univ w) hnot
    have hinr : (∑ u : Unit, (p w (Sum.inr u)).eval (d : ℤ) • v (Sum.inr u)) =
        (0, (w.1.count 1 : ℤ) * n) := by
      rw [Finset.univ_unique, Finset.sum_singleton]
      simp only [p, v, hzsmul, smul_zero, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, smul_eq_mul]
      dsimp only [n]
      congr 1
      ring
    rw [hinl, hinr, Prod.mk_add_mk, add_zero, zero_add]
  let a : polyShiftSubgroup k := polyShiftParam k base
  let y : Fin 2 → polyShiftSubgroup k := fun i ↦
    ⟨shiftedPolyPair k base.2 n i, shiftedPolyPair_mem_polyShiftSubgroup k base.2 n i⟩
  let x : Fin 2 → polyShiftSubgroup k := fun i ↦ a * y i * a⁻¹
  have coe_eval_y : ∀ w : List (Fin 2),
      ((evalWord y w : polyShiftSubgroup k) : Equiv.Perm (Polynomial ℤ)) =
        evalWord (shiftedPolyPair k base.2 n) w := fun w ↦ by
    simpa [Function.comp_def, y] using map_evalWord (polyShiftSubgroup k).subtype y w
  have hword_eq_param : ∀ w : ↥W,
      evalWord x w.1 * a =
        polyShiftParam k (base + ∑ i : ι, (p w i).eval (d : ℤ) • v i) := by
    intro w
    apply Subtype.ext
    rw [evalWord_conj_mul, Subgroup.coe_mul, coe_polyShiftParam, coe_eval_y,
      polyTrans_mul_polyShift_mul_evalWord_shiftedPolyPair, hsum_eval w,
      coe_polyShiftParam]
    rfl
  have hinj_x : Set.InjOn (evalWord x) (boundedWords 2 (ℓ + 1)) := by
    intro w₁ hw₁ w₂ hw₂ heq
    have hmul : evalWord x w₁ * a = evalWord x w₂ * a := congrArg (· * a) heq
    have hcoe := congrArg (Subtype.val : polyShiftSubgroup k → Equiv.Perm (Polynomial ℤ)) hmul
    rw [evalWord_conj_mul, evalWord_conj_mul, Subgroup.coe_mul, Subgroup.coe_mul,
      coe_polyShiftParam, coe_eval_y, coe_eval_y,
      polyTrans_mul_polyShift_mul_evalWord_shiftedPolyPair,
      polyTrans_mul_polyShift_mul_evalWord_shiftedPolyPair] at hcoe
    obtain ⟨htrans, hshift⟩ := eq_and_eq_of_polyTrans_mul_polyShift_eq hcoe
    exact hinj_scaled hn hw₁ hw₂ (add_left_cancel hshift) (add_left_cancel htrans)
  refine ⟨col, nilprogression x a ℓ,
    isNondegNilprogression_of_injOn (isNilpotent_polyShiftSubgroup k)
      (nilpotencyClass_polyShiftSubgroup k).le a hinj_x, ?_⟩
  intro g hg
  rcases mem_nilprogression.mp hg with ⟨w, hw, rfl⟩
  let wSub : ↥W := ⟨w, hw⟩
  have hp_mem : p wSub ∈ F := Finset.mem_image.mpr ⟨wSub, Finset.mem_univ wSub, rfl⟩
  have hcol := hmono (p wSub) hp_mem
  have hsplit : (0 : M) + ∑ i : ι, (u i + (p wSub i).eval (d : ℤ)) • v i =
      base + ∑ i : ι, (p wSub i).eval (d : ℤ) • v i := by
    rw [zero_add]
    simp_rw [add_smul]
    rw [Finset.sum_add_distrib]
  rw [hword_eq_param wSub, ← hsplit]
  exact hcol

/-- **Rank-`2` Unrestricted Polynomial Nilprogression Theorem (Coloring Form)**: for every
`1 ≤ k` and finite color type `κ`, every coloring `c : polyShiftSubgroup k → κ` admits a
monochromatic non-degenerate nilprogression of step `k + 1`, length `k`, and rank `2`. -/
theorem exists_mono_nondegNilprogression_polyShiftSubgroup_coloring {k : ℕ} (hk : 1 ≤ k)
    {κ : Type*} [Finite κ] (c : polyShiftSubgroup k → κ) :
    ∃ (col : κ) (A : Finset (polyShiftSubgroup k)),
      IsNondegNilprogression (k + 1) k 2 (polyShiftSubgroup k) A ∧
        ∀ g ∈ A, c g = col :=
  exists_mono_nondegNilprogression_polyShiftSubgroup_of_scaled_inj
    (fun {_} hn {_ _} hw₁ hw₂ hcnt hsum ↦
      eq_of_count_and_scaled_sum_X_add_C_pow_eq hk hn hw₁ hw₂ hcnt hsum) c

/-- **Rank-`2` Unrestricted Polynomial Nilprogression Theorem (Partition Form)**: for every
`1 ≤ k`, every finite disjoint partition `P` of `polyShiftSubgroup k` contains a non-degenerate
nilprogression of step `k + 1`, length `k`, and rank `2` in one of its classes. -/
theorem exists_mono_nondegNilprogression_polyShiftSubgroup_partition {k : ℕ} (hk : 1 ≤ k)
    {P : Finset (Set (polyShiftSubgroup k))}
    (hP : IsFinitePartition (Set.univ : Set (polyShiftSubgroup k)) P) :
    ∃ C ∈ P, ∃ A : Finset (polyShiftSubgroup k),
      (A : Set (polyShiftSubgroup k)) ⊆ C ∧
        IsNondegNilprogression (k + 1) k 2 (polyShiftSubgroup k) A := by
  have huniv : (Set.univ : Set (polyShiftSubgroup k)).Nonempty := ⟨1, trivial⟩
  refine (exists_finset_mono_of_isFinitePartition_iff_forall_coloring huniv
    (IsNondegNilprogression (k + 1) k 2 (polyShiftSubgroup k))).mpr (fun r _ c ↦ ?_) P hP
  obtain ⟨col, A, hA, hmono⟩ :=
    exists_mono_nondegNilprogression_polyShiftSubgroup_coloring hk c
  exact ⟨col, A, Set.subset_univ _, hA, hmono⟩

/-- **Length-`3` Rank-`2` Nilprogression Theorem on `polyShiftSubgroup 2` (Coloring Form)**: for
every finite color type `κ`, every coloring `c : polyShiftSubgroup 2 → κ` admits a monochromatic
non-degenerate nilprogression of step `3`, length `3`, and rank `2`. -/
theorem exists_mono_nondegNilprogression_polyShiftSubgroup_two_three_coloring
    {κ : Type*} [Finite κ] (c : polyShiftSubgroup 2 → κ) :
    ∃ (col : κ) (A : Finset (polyShiftSubgroup 2)),
      IsNondegNilprogression 3 3 2 (polyShiftSubgroup 2) A ∧
        ∀ g ∈ A, c g = col :=
  exists_mono_nondegNilprogression_polyShiftSubgroup_of_scaled_inj
    (fun {_} hn {_ _} hw₁ hw₂ hcnt hsum ↦
      eq_of_count_and_scaled_sum_sq_eq_four hn hw₁ hw₂ hcnt hsum) c

/-- **Length-`3` Rank-`2` Nilprogression Theorem on `polyShiftSubgroup 2` (Partition Form)**: every
finite disjoint partition `P` of `polyShiftSubgroup 2` contains a non-degenerate nilprogression of
step `3`, length `3`, and rank `2` in one of its classes. -/
theorem exists_mono_nondegNilprogression_polyShiftSubgroup_two_three_partition
    {P : Finset (Set (polyShiftSubgroup 2))}
    (hP : IsFinitePartition (Set.univ : Set (polyShiftSubgroup 2)) P) :
    ∃ C ∈ P, ∃ A : Finset (polyShiftSubgroup 2),
      (A : Set (polyShiftSubgroup 2)) ⊆ C ∧
        IsNondegNilprogression 3 3 2 (polyShiftSubgroup 2) A := by
  have huniv : (Set.univ : Set (polyShiftSubgroup 2)).Nonempty := ⟨1, trivial⟩
  refine (exists_finset_mono_of_isFinitePartition_iff_forall_coloring huniv
    (IsNondegNilprogression 3 3 2 (polyShiftSubgroup 2))).mpr (fun r _ c ↦ ?_) P hP
  obtain ⟨col, A, hA, hmono⟩ :=
    exists_mono_nondegNilprogression_polyShiftSubgroup_two_three_coloring c
  exact ⟨col, A, Set.subset_univ _, hA, hmono⟩

/-- **Unconditional Step-`3`, Length-`3`, Rank-`2` Restricted van der Waerden Theorem**:
`RestrictedNilprogressionVdW 3 3 2` holds unconditionally under standard Lean axioms, witnessed by
`G = polyShiftSubgroup 2` and `V = Set.univ`. -/
theorem restrictedNilprogressionVdW_three_three_rank_two :
    RestrictedNilprogressionVdW 3 3 2 := by
  rw [restrictedNilprogressionVdW_iff]
  refine ⟨polyShiftSubgroup 2, inferInstance, isNilpotent_polyShiftSubgroup 2,
    (nilpotencyClass_polyShiftSubgroup 2).le, hasExactGenerators_polyShiftSubgroup 2,
    Set.univ, ?_, ?_⟩
  · intro A _
    exact not_isNondegNilprogression_step_three (by decide : 2 ≤ 2) A
  · intro P hP
    exact exists_mono_nondegNilprogression_polyShiftSubgroup_two_three_partition hP

end RankTwoRamsey

end Papers.arxiv_2408_13974
