module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Egorov, "Virtual Braids and Cluster
   Algebras", arXiv:2408.12684v1 (https://arxiv.org/abs/2408.12684). Copyright © 2024 Andrey
   Egorov, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Braid.VirtualBraid.Basic
public import Papers.arxiv_2408_12684.CrossSectionBridges

import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Second Forbidden Relation and Erratum 3 Counterexample

This module formalizes Section 4(b) and its Section 1 corollary from Andrey Egorov, *"Virtual
braids and cluster algebras"* (`arXiv:2408.12684v1`), including the explicit rational counterexample
refuting the printed line-550 formula for Lemma 4.1(b), the repaired Lemma 4.1(b) and Theorem
4.1(b) over arbitrary fields, and failure of the second forbidden relation in
`Braid.VirtualBraidGroup` under standard Lean axioms.

## Main declarations

- **Coordinate & specialization formulas**: `opT_opS_opS_b_coord`, `opS_opS_opT_b_coord`,
  `opS_opS_opT_b_printed_coord`, `mapsPoint_opT_opS_opS_b`, `mapsPoint_opS_opS_opT_b`.
- **Erratum 3 counterexample**: `erratum3Point`, `erratum3_counterexample`.
- **Lemma 4.1(b) & Theorem 4.1(b)**: `lemma_four_one_b_iff`, `lemma_four_one_b_cases`,
  `opT_opS_opS_ne_b`, `theta_opT_opS_opS_ne_b`, `opT_opS_opS_ne_b_printed`,
  `vb_forbidden_rel9_ne`.

## Source correspondence

- Section 4 (`arXiv:2408.12684v1`, lines 548–553, 605–663): Lemma 4.1(b) (`\label{lemma2}`,
  eq. `\label{f2}`) and Theorem 4.1(b).
- Section 1 (`arXiv:2408.12684v1`, line 115): second forbidden relation `\label{rel9}`.

## Formalization Notes

- **Erratum 3 (`arXiv:2408.12684v1`, lines 550 & 660)**: Lemma 4.1(b) and Theorem 4.1(b) print
  the RHS as $S_i S_{i+1} T_{i+1}$ instead of $S_i S_{i+1} T_i$. Refuted at `erratum3Point`
  (`erratum3_counterexample`); repaired in `opS_opS_opT_b_coord`, `lemma_four_one_b_iff`, and
  `opT_opS_opS_ne_b` (and `lemma_four_one_b_cases` also repairs $z_3 \to z_1$ at line 645).
-/

public section

namespace Papers.arxiv_2408_12684

section ForbiddenRelationB

/-- Explicit 6-coordinate formulas for `opT K n j * opS K n i * opS K n j` (`Lemma 4.1(b)` LHS)
when `i.1 + 1 = j.1`. -/
theorem opT_opS_opS_b_coord (K : Type*) [Field K] {n : ℕ} {i j : Fin (n - 1)}
    (hij : i.1 + 1 = j.1) :
    let z := fun a : Fin 6 ↦ rfX K (2 * n) (blockSixEmb hij a)
    (opT K n j * opS K n i * opS K n j).coord (blockSixEmb hij 0) =
      (z 0 * z 2 * z 4 * z 5) / (1 - z 0 * z 2 + z 5) ∧
    (opT K n j * opS K n i * opS K n j).coord (blockSixEmb hij 1) =
      (1 - z 0 * z 2 + z 5) / (z 0 * z 2) ∧
    (opT K n j * opS K n i * opS K n j).coord (blockSixEmb hij 2) =
      -(1 + z 2 + z 5) / z 5 ∧
    (opT K n j * opS K n i * opS K n j).coord (blockSixEmb hij 3) =
      -(z 2 * z 3 * z 5) / (1 + z 2 + z 5) ∧
    (opT K n j * opS K n i * opS K n j).coord (blockSixEmb hij 4) =
      -(1 - z 0 * z 2 + z 5) / (1 + z 2 + z 5) ∧
    (opT K n j * opS K n i * opS K n j).coord (blockSixEmb hij 5) =
      -(z 0 * z 1 * (1 + z 2 + z 5)) / (1 - z 0 * z 2 + z 5) ∧
    (∀ k : Fin (2 * n), k.1 < 2 * i.1 ∨ 2 * i.1 + 5 < k.1 →
      (opT K n j * opS K n i * opS K n j).coord k = rfX K (2 * n) k) := by
  rcases blockSixEmb_eq_blockFourEmb_j hij with ⟨e2, e3, e4, e5⟩
  rcases opT_mul_left_coord_active j (opS K n i * opS K n j) with ⟨l2, l3, l4, l5⟩
  rcases opS_mul_opS_adj_coord K hij with ⟨s0, s1, s2, s3, s4, s5, sO⟩
  rw [mul_assoc]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun k hk ↦ ?_⟩
  · rw [opT_mul_left_coord_other j _ (Or.inl (by rw [blockSixEmb_val]; dsimp; omega)), s0]
  · rw [opT_mul_left_coord_other j _ (Or.inl (by rw [blockSixEmb_val]; dsimp; omega)), s1]
  · rw [e2, l2, ← e4, s4]
  · rw [e3, l3, ← e5, s5]
  · rw [e4, l4, ← e2, s2]
  · rw [e5, l5, ← e3, s3]
  · rw [opT_mul_left_coord_other j _ (by rcases hk with hk | hk <;> [left; right] <;> omega),
      sO k hk]

/-- Explicit 6-coordinate formulas for the repaired RHS `opS K n i * opS K n j * opT K n i`
(`Lemma 4.1(b)` RHS) when `i.1 + 1 = j.1`. -/
theorem opS_opS_opT_b_coord (K : Type*) [Field K] {n : ℕ} {i j : Fin (n - 1)}
    (hij : i.1 + 1 = j.1) :
    let z := fun a : Fin 6 ↦ rfX K (2 * n) (blockSixEmb hij a)
    (opS K n i * opS K n j * opT K n i).coord (blockSixEmb hij 0) =
      (z 0 * z 2 * z 4 * z 5) / (1 - z 0 * z 2 + z 5) ∧
    (opS K n i * opS K n j * opT K n i).coord (blockSixEmb hij 1) =
      (1 - z 0 * z 2 + z 5) / (z 0 * z 2) ∧
    (opS K n i * opS K n j * opT K n i).coord (blockSixEmb hij 2) =
      -(1 - z 0 * z 2 + z 5) / (1 + z 0 + z 5) ∧
    (opS K n i * opS K n j * opT K n i).coord (blockSixEmb hij 3) =
      -(z 2 * z 3 * (1 + z 0 + z 5)) / (1 - z 0 * z 2 + z 5) ∧
    (opS K n i * opS K n j * opT K n i).coord (blockSixEmb hij 4) =
      -(1 + z 0 + z 5) / z 5 ∧
    (opS K n i * opS K n j * opT K n i).coord (blockSixEmb hij 5) =
      -(z 0 * z 1 * z 5) / (1 + z 0 + z 5) ∧
    (∀ k : Fin (2 * n), k.1 < 2 * i.1 ∨ 2 * i.1 + 5 < k.1 →
      (opS K n i * opS K n j * opT K n i).coord k = rfX K (2 * n) k) := by
  rcases blockSixEmb_eq_blockFourEmb_i hij with ⟨e0, e1, e2, e3⟩
  rcases opT_coord K i with ⟨t0, t1, t2, t3⟩
  simp only [← e0, ← e1, ← e2, ← e3] at t0 t1 t2 t3
  have hz0 : (opT K n i).toEquiv (rfX K (2 * n) (blockSixEmb hij 0)) =
      rfX K (2 * n) (blockSixEmb hij 2) := (opT_toEquiv_rfX i _).trans t0
  have hz1 : (opT K n i).toEquiv (rfX K (2 * n) (blockSixEmb hij 1)) =
      rfX K (2 * n) (blockSixEmb hij 3) := (opT_toEquiv_rfX i _).trans t1
  have hz2 : (opT K n i).toEquiv (rfX K (2 * n) (blockSixEmb hij 2)) =
      rfX K (2 * n) (blockSixEmb hij 0) := (opT_toEquiv_rfX i _).trans t2
  have hz3 : (opT K n i).toEquiv (rfX K (2 * n) (blockSixEmb hij 3)) =
      rfX K (2 * n) (blockSixEmb hij 1) := (opT_toEquiv_rfX i _).trans t3
  have hz4 : (opT K n i).toEquiv (rfX K (2 * n) (blockSixEmb hij 4)) =
      rfX K (2 * n) (blockSixEmb hij 4) := by
    rw [opT_toEquiv_rfX, opT_coord_of_other K i
      (Or.inr (by rw [blockSixEmb_val]; dsimp; omega))]
  have hz5 : (opT K n i).toEquiv (rfX K (2 * n) (blockSixEmb hij 5)) =
      rfX K (2 * n) (blockSixEmb hij 5) := by
    rw [opT_toEquiv_rfX, opT_coord_of_other K i
      (Or.inr (by rw [blockSixEmb_val]; dsimp; omega))]
  rcases opS_mul_opS_adj_coord K hij with ⟨s0, s1, s2, s3, s4, s5, sO⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun k hk ↦ ?_⟩
  · rw [BirationalOp.coord_mul, s0]; simp only [map_div₀, map_sub, map_add, map_mul, map_one,
      hz0, hz2, hz4, hz5]; ring
  · rw [BirationalOp.coord_mul, s1]; simp only [map_div₀, map_sub, map_add, map_mul, map_one,
      hz0, hz2, hz5]; ring
  · rw [BirationalOp.coord_mul, s2]; simp only [map_div₀, map_neg, map_sub, map_add, map_mul,
      map_one, hz0, hz2, hz5]; ring
  · rw [BirationalOp.coord_mul, s3]; simp only [map_div₀, map_neg, map_sub, map_add, map_mul,
      map_one, hz0, hz1, hz2, hz5]; ring
  · rw [BirationalOp.coord_mul, s4]; simp only [map_div₀, map_neg, map_add, map_one, hz2, hz5]
  · rw [BirationalOp.coord_mul, s5]; simp only [map_div₀, map_neg, map_add, map_mul, map_one,
      hz2, hz3, hz5]
  · rw [BirationalOp.coord_mul, sO k hk, opT_toEquiv_rfX,
      opT_coord_of_other K i (by rcases hk with hk | hk <;> [left; right] <;> omega)]

/-- Explicit 6-coordinate formulas for the printed line-550 RHS `opS K n i * opS K n j * opT K n j`
when `i.1 + 1 = j.1`. -/
theorem opS_opS_opT_b_printed_coord (K : Type*) [Field K] {n : ℕ} {i j : Fin (n - 1)}
    (hij : i.1 + 1 = j.1) :
    let z := fun a : Fin 6 ↦ rfX K (2 * n) (blockSixEmb hij a)
    (opS K n i * opS K n j * opT K n j).coord (blockSixEmb hij 0) =
      (z 0 * z 4 * z 2 * z 3) / (1 - z 0 * z 4 + z 3) ∧
    (opS K n i * opS K n j * opT K n j).coord (blockSixEmb hij 1) =
      (1 - z 0 * z 4 + z 3) / (z 0 * z 4) ∧
    (opS K n i * opS K n j * opT K n j).coord (blockSixEmb hij 2) =
      -(1 - z 0 * z 4 + z 3) / (1 + z 4 + z 3) ∧
    (opS K n i * opS K n j * opT K n j).coord (blockSixEmb hij 3) =
      -(z 0 * z 1 * (1 + z 4 + z 3)) / (1 - z 0 * z 4 + z 3) ∧
    (opS K n i * opS K n j * opT K n j).coord (blockSixEmb hij 4) =
      -(1 + z 4 + z 3) / z 3 ∧
    (opS K n i * opS K n j * opT K n j).coord (blockSixEmb hij 5) =
      -(z 4 * z 5 * z 3) / (1 + z 4 + z 3) ∧
    (∀ k : Fin (2 * n), k.1 < 2 * i.1 ∨ 2 * i.1 + 5 < k.1 →
      (opS K n i * opS K n j * opT K n j).coord k = rfX K (2 * n) k) := by
  rcases blockSixEmb_eq_blockFourEmb_j hij with ⟨e2, e3, e4, e5⟩
  rcases opT_coord K j with ⟨t2, t3, t4, t5⟩
  simp only [← e2, ← e3, ← e4, ← e5] at t2 t3 t4 t5
  have hz0 : (opT K n j).toEquiv (rfX K (2 * n) (blockSixEmb hij 0)) =
      rfX K (2 * n) (blockSixEmb hij 0) := by
    rw [opT_toEquiv_rfX, opT_coord_of_other K j
      (Or.inl (by rw [blockSixEmb_val]; dsimp; omega))]
  have hz1 : (opT K n j).toEquiv (rfX K (2 * n) (blockSixEmb hij 1)) =
      rfX K (2 * n) (blockSixEmb hij 1) := by
    rw [opT_toEquiv_rfX, opT_coord_of_other K j
      (Or.inl (by rw [blockSixEmb_val]; dsimp; omega))]
  have hz2 : (opT K n j).toEquiv (rfX K (2 * n) (blockSixEmb hij 2)) =
      rfX K (2 * n) (blockSixEmb hij 4) := (opT_toEquiv_rfX j _).trans t2
  have hz3 : (opT K n j).toEquiv (rfX K (2 * n) (blockSixEmb hij 3)) =
      rfX K (2 * n) (blockSixEmb hij 5) := (opT_toEquiv_rfX j _).trans t3
  have hz4 : (opT K n j).toEquiv (rfX K (2 * n) (blockSixEmb hij 4)) =
      rfX K (2 * n) (blockSixEmb hij 2) := (opT_toEquiv_rfX j _).trans t4
  have hz5 : (opT K n j).toEquiv (rfX K (2 * n) (blockSixEmb hij 5)) =
      rfX K (2 * n) (blockSixEmb hij 3) := (opT_toEquiv_rfX j _).trans t5
  rcases opS_mul_opS_adj_coord K hij with ⟨s0, s1, s2, s3, s4, s5, sO⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun k hk ↦ ?_⟩
  · rw [BirationalOp.coord_mul, s0]; simp only [map_div₀, map_sub, map_add, map_mul, map_one,
      hz0, hz2, hz4, hz5]
  · rw [BirationalOp.coord_mul, s1]; simp only [map_div₀, map_sub, map_add, map_mul, map_one,
      hz0, hz2, hz5]
  · rw [BirationalOp.coord_mul, s2]; simp only [map_div₀, map_neg, map_sub, map_add, map_mul,
      map_one, hz0, hz2, hz5]
  · rw [BirationalOp.coord_mul, s3]; simp only [map_div₀, map_neg, map_sub, map_add, map_mul,
      map_one, hz0, hz1, hz2, hz5]
  · rw [BirationalOp.coord_mul, s4]; simp only [map_div₀, map_neg, map_add, map_one, hz2, hz5]
  · rw [BirationalOp.coord_mul, s5]; simp only [map_div₀, map_neg, map_add, map_mul, map_one,
      hz2, hz3, hz5]
  · rw [BirationalOp.coord_mul, sO k hk, opT_toEquiv_rfX,
      opT_coord_of_other K j (by rcases hk with hk | hk <;> [left; right] <;> omega)]

/-- Direct specialization of `opT K n j * opS K n i * opS K n j` (`Lemma 4.1(b)` LHS) on any
regular tuple `u : Fin (2 * n) → L`. -/
theorem mapsPoint_opT_opS_opS_b {K L : Type*} [Field K] [Field L] [Algebra K L] {n : ℕ}
    {i j : Fin (n - 1)} (hij : i.1 + 1 = j.1) {u : Fin (2 * n) → L}
    (hu0 : u (blockSixEmb hij 0) ≠ 0) (hu2 : u (blockSixEmb hij 2) ≠ 0)
    (hu5 : u (blockSixEmb hij 5) ≠ 0)
    (hA : 1 + u (blockSixEmb hij 2) + u (blockSixEmb hij 5) ≠ 0)
    (hC : 1 - u (blockSixEmb hij 0) * u (blockSixEmb hij 2) + u (blockSixEmb hij 5) ≠ 0) :
    let e := blockSixEmb hij
    let z := fun a : Fin 6 ↦ u (e a)
    MapsPoint (opT K n j * opS K n i * opS K n j) u fun k : Fin (2 * n) ↦
      if k = e 0 then (z 0 * z 2 * z 4 * z 5) / (1 - z 0 * z 2 + z 5)
      else if k = e 1 then (1 - z 0 * z 2 + z 5) / (z 0 * z 2)
      else if k = e 2 then -(1 + z 2 + z 5) / z 5
      else if k = e 3 then -(z 2 * z 3 * z 5) / (1 + z 2 + z 5)
      else if k = e 4 then -(1 - z 0 * z 2 + z 5) / (1 + z 2 + z 5)
      else if k = e 5 then -(z 0 * z 1 * (1 + z 2 + z 5)) / (1 - z 0 * z 2 + z 5)
      else u k := by
  intro e z
  have h1 := evalAt_one_rf (K := K) u
  have hx (a : Fin 6) : EvalAt u (rfX K (2 * n) (e a)) (z a) := evalAt_rfX u (e a)
  have hAe : EvalAt u (1 + rfX K (2 * n) (e 2) + rfX K (2 * n) (e 5)) (1 + z 2 + z 5) :=
    (h1.add (hx 2)).add (hx 5)
  have hCe : EvalAt u (1 - rfX K (2 * n) (e 0) * rfX K (2 * n) (e 2) +
      rfX K (2 * n) (e 5)) (1 - z 0 * z 2 + z 5) :=
    (h1.sub ((hx 0).mul (hx 2))).add (hx 5)
  rcases opT_opS_opS_b_coord K hij with ⟨c0, c1, c2, c3, c4, c5, cO⟩
  rw [mapsPoint_def]; intro k
  by_cases h0 : k = e 0
  · subst h0; simp only [↓reduceIte]
    change EvalAt u ((opT K n j * opS K n i * opS K n j).coord (blockSixEmb hij 0)) _
    rw [c0]; dsimp only
    exact ((((hx 0).mul (hx 2)).mul (hx 4)).mul (hx 5)).div hCe hC
  by_cases h1k : k = e 1
  · subst h1k; simp only [h0, ↓reduceIte]
    change EvalAt u ((opT K n j * opS K n i * opS K n j).coord (blockSixEmb hij 1)) _
    rw [c1]; dsimp only
    exact hCe.div ((hx 0).mul (hx 2)) (mul_ne_zero hu0 hu2)
  by_cases h2k : k = e 2
  · subst h2k; simp only [h0, h1k, ↓reduceIte]
    change EvalAt u ((opT K n j * opS K n i * opS K n j).coord (blockSixEmb hij 2)) _
    rw [c2]; dsimp only
    exact hAe.neg.div (hx 5) hu5
  by_cases h3k : k = e 3
  · subst h3k; simp only [h0, h1k, h2k, ↓reduceIte]
    change EvalAt u ((opT K n j * opS K n i * opS K n j).coord (blockSixEmb hij 3)) _
    rw [c3]; dsimp only
    exact ((((hx 2).mul (hx 3)).mul (hx 5)).neg).div hAe hA
  by_cases h4k : k = e 4
  · subst h4k; simp only [h0, h1k, h2k, h3k, ↓reduceIte]
    change EvalAt u ((opT K n j * opS K n i * opS K n j).coord (blockSixEmb hij 4)) _
    rw [c4]; dsimp only
    exact hCe.neg.div hAe hA
  by_cases h5k : k = e 5
  · subst h5k; simp only [h0, h1k, h2k, h3k, h4k, ↓reduceIte]
    change EvalAt u ((opT K n j * opS K n i * opS K n j).coord (blockSixEmb hij 5)) _
    rw [c5]; dsimp only
    exact ((((hx 0).mul (hx 1)).mul hAe).neg).div hCe hC
  · simp only [h0, h1k, h2k, h3k, h4k, h5k, ↓reduceIte]
    rw [cO k (lt_or_gt_of_ne_blockSixEmb hij h0 h1k h2k h3k h4k h5k)]
    exact evalAt_rfX u k

/-- Direct specialization of repaired `opS K n i * opS K n j * opT K n i` (`Lemma 4.1(b)` RHS) on
any regular tuple `u : Fin (2 * n) → L`. -/
theorem mapsPoint_opS_opS_opT_b {K L : Type*} [Field K] [Field L] [Algebra K L] {n : ℕ}
    {i j : Fin (n - 1)} (hij : i.1 + 1 = j.1) {u : Fin (2 * n) → L}
    (hu0 : u (blockSixEmb hij 0) ≠ 0) (hu2 : u (blockSixEmb hij 2) ≠ 0)
    (hu5 : u (blockSixEmb hij 5) ≠ 0)
    (hB : 1 + u (blockSixEmb hij 0) + u (blockSixEmb hij 5) ≠ 0)
    (hC : 1 - u (blockSixEmb hij 0) * u (blockSixEmb hij 2) + u (blockSixEmb hij 5) ≠ 0) :
    let e := blockSixEmb hij
    let z := fun a : Fin 6 ↦ u (e a)
    MapsPoint (opS K n i * opS K n j * opT K n i) u fun k : Fin (2 * n) ↦
      if k = e 0 then (z 0 * z 2 * z 4 * z 5) / (1 - z 0 * z 2 + z 5)
      else if k = e 1 then (1 - z 0 * z 2 + z 5) / (z 0 * z 2)
      else if k = e 2 then -(1 - z 0 * z 2 + z 5) / (1 + z 0 + z 5)
      else if k = e 3 then -(z 2 * z 3 * (1 + z 0 + z 5)) / (1 - z 0 * z 2 + z 5)
      else if k = e 4 then -(1 + z 0 + z 5) / z 5
      else if k = e 5 then -(z 0 * z 1 * z 5) / (1 + z 0 + z 5)
      else u k := by
  intro e z
  have h1 := evalAt_one_rf (K := K) u
  have hx (a : Fin 6) : EvalAt u (rfX K (2 * n) (e a)) (z a) := evalAt_rfX u (e a)
  have hBe : EvalAt u (1 + rfX K (2 * n) (e 0) + rfX K (2 * n) (e 5)) (1 + z 0 + z 5) :=
    (h1.add (hx 0)).add (hx 5)
  have hCe : EvalAt u (1 - rfX K (2 * n) (e 0) * rfX K (2 * n) (e 2) +
      rfX K (2 * n) (e 5)) (1 - z 0 * z 2 + z 5) :=
    (h1.sub ((hx 0).mul (hx 2))).add (hx 5)
  rcases opS_opS_opT_b_coord K hij with ⟨c0, c1, c2, c3, c4, c5, cO⟩
  rw [mapsPoint_def]; intro k
  by_cases h0 : k = e 0
  · subst h0; simp only [↓reduceIte]
    change EvalAt u ((opS K n i * opS K n j * opT K n i).coord (blockSixEmb hij 0)) _
    rw [c0]; dsimp only
    exact ((((hx 0).mul (hx 2)).mul (hx 4)).mul (hx 5)).div hCe hC
  by_cases h1k : k = e 1
  · subst h1k; simp only [h0, ↓reduceIte]
    change EvalAt u ((opS K n i * opS K n j * opT K n i).coord (blockSixEmb hij 1)) _
    rw [c1]; dsimp only
    exact hCe.div ((hx 0).mul (hx 2)) (mul_ne_zero hu0 hu2)
  by_cases h2k : k = e 2
  · subst h2k; simp only [h0, h1k, ↓reduceIte]
    change EvalAt u ((opS K n i * opS K n j * opT K n i).coord (blockSixEmb hij 2)) _
    rw [c2]; dsimp only
    exact hCe.neg.div hBe hB
  by_cases h3k : k = e 3
  · subst h3k; simp only [h0, h1k, h2k, ↓reduceIte]
    change EvalAt u ((opS K n i * opS K n j * opT K n i).coord (blockSixEmb hij 3)) _
    rw [c3]; dsimp only
    exact ((((hx 2).mul (hx 3)).mul hBe).neg).div hCe hC
  by_cases h4k : k = e 4
  · subst h4k; simp only [h0, h1k, h2k, h3k, ↓reduceIte]
    change EvalAt u ((opS K n i * opS K n j * opT K n i).coord (blockSixEmb hij 4)) _
    rw [c4]; dsimp only
    exact hBe.neg.div (hx 5) hu5
  by_cases h5k : k = e 5
  · subst h5k; simp only [h0, h1k, h2k, h3k, h4k, ↓reduceIte]
    change EvalAt u ((opS K n i * opS K n j * opT K n i).coord (blockSixEmb hij 5)) _
    rw [c5]; dsimp only
    exact ((((hx 0).mul (hx 1)).mul (hx 5)).neg).div hBe hB
  · simp only [h0, h1k, h2k, h3k, h4k, h5k, ↓reduceIte]
    rw [cO k (lt_or_gt_of_ne_blockSixEmb hij h0 h1k h2k h3k h4k h5k)]
    exact evalAt_rfX u k

/-- Rational test point `(-1, 1, -1, 2, 3, -1)` in `Fin (2 * 3) → ℚ` for Erratum 3, where all
three conditions $z_1 = -1$, $z_3 = -1$, and $z_6 = -1$ hold simultaneously. -/
def erratum3Point : Fin (2 * 3) → ℚ := ![-1, 1, -1, 2, 3, -1]

/-- Refutation of printed `Lemma 4.1(b)` (`arXiv:2408.12684v1`, line 550): at `erratum3Point`,
all three conditions $z_1 = z_3 = z_6 = -1$ hold and both `opT ℚ 3 1 * opS ℚ 3 0 * opS ℚ 3 1` and
the printed RHS `opS ℚ 3 0 * opS ℚ 3 1 * opT ℚ 3 1` are regular, yet evaluate to `![3, -1, -1, 2,
-1, 1]` and `![1, -2, -1, 1, -3, 1]` (differing at coordinate `0`: `3 ≠ 1`), whereas the repaired
RHS `opS ℚ 3 0 * opS ℚ 3 1 * opT ℚ 3 0` maps `erratum3Point` to `![3, -1, -1, 2, -1, 1]`. -/
theorem erratum3_counterexample :
    (erratum3Point 0 = -1 ∧ erratum3Point 2 = -1 ∧ erratum3Point 5 = -1) ∧
    MapsPoint (opT ℚ 3 1 * opS ℚ 3 0 * opS ℚ 3 1) erratum3Point ![3, -1, -1, 2, -1, 1] ∧
    MapsPoint (opS ℚ 3 0 * opS ℚ 3 1 * opT ℚ 3 1) erratum3Point ![1, -2, -1, 1, -3, 1] ∧
    ¬ MapsPoint (opS ℚ 3 0 * opS ℚ 3 1 * opT ℚ 3 1) erratum3Point ![3, -1, -1, 2, -1, 1] ∧
    MapsPoint (opS ℚ 3 0 * opS ℚ 3 1 * opT ℚ 3 0) erratum3Point ![3, -1, -1, 2, -1, 1] := by
  have hij : (0 : Fin (3 - 1)).1 + 1 = (1 : Fin (3 - 1)).1 := rfl
  have he0 : blockSixEmb hij 0 = 0 := Fin.ext (by rw [blockSixEmb_val]; rfl)
  have he1 : blockSixEmb hij 1 = 1 := Fin.ext (by rw [blockSixEmb_val]; rfl)
  have he2 : blockSixEmb hij 2 = 2 := Fin.ext (by rw [blockSixEmb_val]; rfl)
  have he3 : blockSixEmb hij 3 = 3 := Fin.ext (by rw [blockSixEmb_val]; rfl)
  have he4 : blockSixEmb hij 4 = 4 := Fin.ext (by rw [blockSixEmb_val]; rfl)
  have he5 : blockSixEmb hij 5 = 5 := Fin.ext (by rw [blockSixEmb_val]; rfl)
  have hneg : erratum3Point 0 = -1 ∧ erratum3Point 2 = -1 ∧ erratum3Point 5 = -1 := by
    simp [erratum3Point]
  have hLHS : MapsPoint (opT ℚ 3 1 * opS ℚ 3 0 * opS ℚ 3 1) erratum3Point
      ![3, -1, -1, 2, -1, 1] := by
    convert mapsPoint_opT_opS_opS_b (K := ℚ) hij (u := erratum3Point)
      (by rw [he0]; norm_num [erratum3Point])
      (by rw [he2]; norm_num [erratum3Point])
      (by rw [he5]; norm_num [erratum3Point])
      (by rw [he2, he5]; norm_num [erratum3Point])
      (by rw [he0, he2, he5]; norm_num [erratum3Point]) using 1
    ext k; fin_cases k <;>
      (dsimp only; simp only [he0, he1, he2, he3, he4, he5]; norm_num [erratum3Point])
  have hRep : MapsPoint (opS ℚ 3 0 * opS ℚ 3 1 * opT ℚ 3 0) erratum3Point
      ![3, -1, -1, 2, -1, 1] := by
    convert mapsPoint_opS_opS_opT_b (K := ℚ) hij (u := erratum3Point)
      (by rw [he0]; norm_num [erratum3Point])
      (by rw [he2]; norm_num [erratum3Point])
      (by rw [he5]; norm_num [erratum3Point])
      (by rw [he0, he5]; norm_num [erratum3Point])
      (by rw [he0, he2, he5]; norm_num [erratum3Point]) using 1
    ext k; fin_cases k <;>
      (dsimp only; simp only [he0, he1, he2, he3, he4, he5]; norm_num [erratum3Point])
  have hPrint : MapsPoint (opS ℚ 3 0 * opS ℚ 3 1 * opT ℚ 3 1) erratum3Point
      ![1, -2, -1, 1, -3, 1] := by
    let e := blockSixEmb hij
    let u := erratum3Point
    have h1 := evalAt_one_rf (K := ℚ) u
    have hx (a : Fin 6) : EvalAt u (rfX ℚ 6 (e a)) (u (e a)) := evalAt_rfX u (e a)
    have hB : EvalAt u (1 + rfX ℚ 6 (e 4) + rfX ℚ 6 (e 3)) (6 : ℚ) := by
      have hev := (h1.add (hx 4)).add (hx 3)
      convert hev using 1; dsimp only [u, e]; rw [he3, he4]; norm_num [erratum3Point]
    have hC : EvalAt u (1 - rfX ℚ 6 (e 0) * rfX ℚ 6 (e 4) + rfX ℚ 6 (e 3)) (6 : ℚ) := by
      have hev := (h1.sub ((hx 0).mul (hx 4))).add (hx 3)
      convert hev using 1; dsimp only [u, e]; rw [he0, he3, he4]; norm_num [erratum3Point]
    rcases opS_opS_opT_b_printed_coord ℚ hij with ⟨p0, p1, p2, p3, p4, p5, _⟩
    rw [mapsPoint_def]; intro k; fin_cases k
    · change EvalAt u ((opS ℚ 3 0 * opS ℚ 3 1 * opT ℚ 3 1).coord 0)
        (![1, -2, -1, 1, -3, 1] 0)
      rw [← he0, p0]; dsimp only
      convert (((((hx 0).mul (hx 4)).mul (hx 2)).mul (hx 3)).div hC
        (by norm_num)) using 1
      dsimp only [u, e]; rw [he0, he2, he3, he4]; norm_num [erratum3Point]
    · change EvalAt u ((opS ℚ 3 0 * opS ℚ 3 1 * opT ℚ 3 1).coord 1)
        (![1, -2, -1, 1, -3, 1] 1)
      rw [← he1, p1]; dsimp only
      convert (hC.div ((hx 0).mul (hx 4))
        (by dsimp only [u, e]; rw [he0, he4]; norm_num [erratum3Point])) using 1
      dsimp only [u, e]; rw [he0, he1, he4]; norm_num [erratum3Point]
    · change EvalAt u ((opS ℚ 3 0 * opS ℚ 3 1 * opT ℚ 3 1).coord 2)
        (![1, -2, -1, 1, -3, 1] 2)
      rw [← he2, p2]; dsimp only
      convert (hC.neg.div hB (by norm_num)) using 1
      rw [he2]; norm_num
    · change EvalAt u ((opS ℚ 3 0 * opS ℚ 3 1 * opT ℚ 3 1).coord 3)
        (![1, -2, -1, 1, -3, 1] 3)
      rw [← he3, p3]; dsimp only
      convert (((((hx 0).mul (hx 1)).mul hB).neg).div hC (by norm_num)) using 1
      dsimp only [u, e]; rw [he0, he1, he3]; norm_num [erratum3Point]
    · change EvalAt u ((opS ℚ 3 0 * opS ℚ 3 1 * opT ℚ 3 1).coord 4)
        (![1, -2, -1, 1, -3, 1] 4)
      rw [← he4, p4]; dsimp only
      convert (hB.neg.div (hx 3)
        (by dsimp only [u, e]; rw [he3]; norm_num [erratum3Point])) using 1
      dsimp only [u, e]; rw [he3, he4]; norm_num [erratum3Point]
    · change EvalAt u ((opS ℚ 3 0 * opS ℚ 3 1 * opT ℚ 3 1).coord 5)
        (![1, -2, -1, 1, -3, 1] 5)
      rw [← he5, p5]; dsimp only
      convert (((((hx 4).mul (hx 5)).mul (hx 3)).neg).div hB (by norm_num)) using 1
      dsimp only [u, e]; rw [he3, he4, he5]; norm_num [erratum3Point]
  refine ⟨hneg, hLHS, hPrint, fun hbad ↦ ?_, hRep⟩
  have heq := congr_fun (hPrint.unique hbad) 0
  norm_num at heq

private lemma lemma_four_one_b_denoms {K L : Type*} [Field K] [Field L] [Algebra K L] {n : ℕ}
    {i j : Fin (n - 1)} (hij : i.1 + 1 = j.1) {u v₁ v₂ : Fin (2 * n) → L}
    (hv₁ : MapsPoint (opT K n j * opS K n i * opS K n j) u v₁)
    (hv₂ : MapsPoint (opS K n i * opS K n j * opT K n i) u v₂) :
    let e := blockSixEmb hij
    u (e 0) ≠ 0 ∧ u (e 2) ≠ 0 ∧ u (e 5) ≠ 0 ∧
    1 + u (e 2) + u (e 5) ≠ 0 ∧ 1 + u (e 0) + u (e 5) ≠ 0 ∧
    1 - u (e 0) * u (e 2) + u (e 5) ≠ 0 := by
  intro e
  rw [mapsPoint_def] at hv₁ hv₂
  rcases opT_opS_opS_b_coord K hij with ⟨_, c1, c2, c3, _, c5, _⟩
  rcases opS_opS_opT_b_coord K hij with ⟨_, _, _, _, _, d5, _⟩
  have h02 : e 0 ≠ e 2 := fun h ↦ absurd (e.injective h) (by decide)
  have h05 : e 0 ≠ e 5 := fun h ↦ absurd (e.injective h) (by decide)
  have h25 : e 2 ≠ e 5 := fun h ↦ absurd (e.injective h) (by decide)
  have h32 : e 3 ≠ e 2 := fun h ↦ absurd (e.injective h) (by decide)
  have h35 : e 3 ≠ e 5 := fun h ↦ absurd (e.injective h) (by decide)
  have h10 : e 1 ≠ e 0 := fun h ↦ absurd (e.injective h) (by decide)
  have h15 : e 1 ≠ e 5 := fun h ↦ absurd (e.injective h) (by decide)
  let t := Polynomial.X (R := K)
  have hev1 := hv₁ (e 1)
  have hu0 : u (e 0) ≠ 0 := by
    let P : MvPolynomial (Fin (2 * n)) K :=
      1 - MvPolynomial.X (e 0) * MvPolynomial.X (e 2) + MvPolynomial.X (e 5)
    have hmul := hev1.mul (evalAt_rfX u (e 2))
    have h0_eq : ((1 - rfX K (2 * n) (e 0) * rfX K (2 * n) (e 2) + rfX K (2 * n) (e 5)) /
        (rfX K (2 * n) (e 0) * rfX K (2 * n) (e 2))) * rfX K (2 * n) (e 2) =
        (1 - rfX K (2 * n) (e 0) * rfX K (2 * n) (e 2) + rfX K (2 * n) (e 5)) /
          rfX K (2 * n) (e 0) := by
      field_simp [rfX_ne_zero]
    have hev' : EvalAt u
        (algebraMap (MvPolynomial (Fin (2 * n)) K) (RatFun K (2 * n)) P /
          algebraMap (MvPolynomial (Fin (2 * n)) K) (RatFun K (2 * n)) (MvPolynomial.X (e 0)))
        (v₁ (e 1) * u (e 2)) := by
      convert hmul using 1
      dsimp only [P]
      simp only [show e = blockSixEmb hij from rfl] at h0_eq ⊢
      rw [c1, h0_eq]
      simp only [map_add, map_sub, map_mul, map_one, algebraMap_X_eq_rfX]
    simpa using hev'.aeval_X_add_ne_zero (a := e 0) 0 P (MvPolynomial.X (e 0))
      (by simp) (0 : Fin (2 * n) → K) (by simp) (by simp [P])
  have hu2 : u (e 2) ≠ 0 := by
    let P : MvPolynomial (Fin (2 * n)) K :=
      1 - MvPolynomial.X (e 0) * MvPolynomial.X (e 2) + MvPolynomial.X (e 5)
    have hmul := hev1.mul (evalAt_rfX u (e 0))
    have h2_eq : ((1 - rfX K (2 * n) (e 0) * rfX K (2 * n) (e 2) + rfX K (2 * n) (e 5)) /
        (rfX K (2 * n) (e 0) * rfX K (2 * n) (e 2))) * rfX K (2 * n) (e 0) =
        (1 - rfX K (2 * n) (e 0) * rfX K (2 * n) (e 2) + rfX K (2 * n) (e 5)) /
          rfX K (2 * n) (e 2) := by
      field_simp [rfX_ne_zero]
    have hev' : EvalAt u
        (algebraMap (MvPolynomial (Fin (2 * n)) K) (RatFun K (2 * n)) P /
          algebraMap (MvPolynomial (Fin (2 * n)) K) (RatFun K (2 * n)) (MvPolynomial.X (e 2)))
        (v₁ (e 1) * u (e 0)) := by
      convert hmul using 1
      dsimp only [P]
      simp only [show e = blockSixEmb hij from rfl] at h2_eq ⊢
      rw [c1, h2_eq]
      simp only [map_add, map_sub, map_mul, map_one, algebraMap_X_eq_rfX]
    simpa using hev'.aeval_X_add_ne_zero (a := e 2) 0 P (MvPolynomial.X (e 2))
      (by simp) (0 : Fin (2 * n) → K) (by simp) (by simp [P])
  have hu5 : u (e 5) ≠ 0 := by
    have hev := hv₁ (e 2)
    let P : MvPolynomial (Fin (2 * n)) K := -(1 + MvPolynomial.X (e 2) + MvPolynomial.X (e 5))
    have hev' : EvalAt u
        (algebraMap (MvPolynomial (Fin (2 * n)) K) (RatFun K (2 * n)) P /
          algebraMap (MvPolynomial (Fin (2 * n)) K) (RatFun K (2 * n)) (MvPolynomial.X (e 5)))
        (v₁ (e 2)) := by
      convert hev using 1
      dsimp only [P, e]; rw [c2]
      simp only [map_neg, map_add, map_one, algebraMap_X_eq_rfX]
    simpa using hev'.aeval_X_add_ne_zero (a := e 5) 0 P (MvPolynomial.X (e 5))
      (by simp) (0 : Fin (2 * n) → K) (by simp) (by simp [P])
  have hA : 1 + u (e 2) + u (e 5) ≠ 0 := by
    have hev := hv₁ (e 3)
    let Q : MvPolynomial (Fin (2 * n)) K := 1 + MvPolynomial.X (e 2) + MvPolynomial.X (e 5)
    let P : MvPolynomial (Fin (2 * n)) K :=
      -(MvPolynomial.X (e 2) * MvPolynomial.X (e 3) * MvPolynomial.X (e 5))
    have hev' : EvalAt u
        (algebraMap (MvPolynomial (Fin (2 * n)) K) (RatFun K (2 * n)) P /
          algebraMap (MvPolynomial (Fin (2 * n)) K) (RatFun K (2 * n)) Q)
        (v₁ (e 3)) := by
      convert hev using 1
      dsimp only [P, Q, e]; rw [c3]
      simp only [map_neg, map_mul, map_add, map_one, algebraMap_X_eq_rfX]
    let w : Fin (2 * n) → Polynomial K := fun k ↦
      if k = e 2 then t else if k = e 5 then -1 - t else 1
    have hPw : MvPolynomial.aeval w P ≠ 0 := by
      simp only [P, map_neg, map_mul, MvPolynomial.aeval_X, w, h32, h35, h25.symm, ↓reduceIte]
      have hne1 : -(-1 - t) ≠ 0 := by
        simpa [show -(-1 - t) = t + 1 by ring] using Polynomial.X_add_C_ne_zero (1 : K)
      rw [show -(t * 1 * (-1 - t)) = t * -(-1 - t) by ring]
      exact mul_ne_zero Polynomial.X_ne_zero hne1
    have hden' := hev'.aeval_X_add_ne_zero (1 + MvPolynomial.X ⟨e 5, h25.symm⟩) P Q
      (by simp only [Q, map_add, map_one, MvPolynomial.rename_X]; ring)
      w (by simp [Q, w]) hPw
    simpa [Q] using hden'
  have hC : 1 - u (e 0) * u (e 2) + u (e 5) ≠ 0 := by
    have hev := hv₁ (e 5)
    let Q : MvPolynomial (Fin (2 * n)) K :=
      1 - MvPolynomial.X (e 0) * MvPolynomial.X (e 2) + MvPolynomial.X (e 5)
    let P : MvPolynomial (Fin (2 * n)) K :=
      -(MvPolynomial.X (e 0) * MvPolynomial.X (e 1) *
        (1 + MvPolynomial.X (e 2) + MvPolynomial.X (e 5)))
    have hev' : EvalAt u
        (algebraMap (MvPolynomial (Fin (2 * n)) K) (RatFun K (2 * n)) P /
          algebraMap (MvPolynomial (Fin (2 * n)) K) (RatFun K (2 * n)) Q)
        (v₁ (e 5)) := by
      convert hev using 1
      dsimp only [P, Q, e]; rw [c5]
      simp only [map_neg, map_mul, map_add, map_sub, map_one, algebraMap_X_eq_rfX]
    let w : Fin (2 * n) → Polynomial K := fun k ↦
      if k = e 0 then t else if k = e 5 then t - 1 else 1
    have hPw : MvPolynomial.aeval w P ≠ 0 := by
      simp only [P, map_neg, map_mul, map_add, map_one, MvPolynomial.aeval_X, w,
        h10, h15, h02.symm, h25, h05.symm, ↓reduceIte]
      rw [show -(t * 1 * (1 + 1 + (t - 1))) = -(t * (t + 1)) by ring]
      exact neg_ne_zero.mpr (mul_ne_zero Polynomial.X_ne_zero (Polynomial.X_add_C_ne_zero 1))
    have hden' := hev'.aeval_X_add_ne_zero
      (1 - MvPolynomial.X ⟨e 0, h05⟩ * MvPolynomial.X ⟨e 2, h25⟩) P Q
      (by simp only [Q, map_sub, map_one, map_mul, MvPolynomial.rename_X]; ring)
      w (by simp [Q, w, h02.symm, h25]) hPw
    simpa [Q] using hden'
  have hB : 1 + u (e 0) + u (e 5) ≠ 0 := by
    have hev := hv₂ (e 5)
    let Q : MvPolynomial (Fin (2 * n)) K := 1 + MvPolynomial.X (e 0) + MvPolynomial.X (e 5)
    let P : MvPolynomial (Fin (2 * n)) K :=
      -(MvPolynomial.X (e 0) * MvPolynomial.X (e 1) * MvPolynomial.X (e 5))
    have hev' : EvalAt u
        (algebraMap (MvPolynomial (Fin (2 * n)) K) (RatFun K (2 * n)) P /
          algebraMap (MvPolynomial (Fin (2 * n)) K) (RatFun K (2 * n)) Q)
        (v₂ (e 5)) := by
      convert hev using 1
      dsimp only [P, Q, e]; rw [d5]
      simp only [map_neg, map_mul, map_add, map_one, algebraMap_X_eq_rfX]
    let w : Fin (2 * n) → Polynomial K := fun k ↦
      if k = e 0 then t else if k = e 5 then -1 - t else 1
    have hPw : MvPolynomial.aeval w P ≠ 0 := by
      simp only [P, map_neg, map_mul, MvPolynomial.aeval_X, w, h10, h15, h05.symm, ↓reduceIte]
      have hne1 : -(-1 - t) ≠ 0 := by
        simpa [show -(-1 - t) = t + 1 by ring] using Polynomial.X_add_C_ne_zero (1 : K)
      rw [show -(t * 1 * (-1 - t)) = t * -(-1 - t) by ring]
      exact mul_ne_zero Polynomial.X_ne_zero hne1
    have hden' := hev'.aeval_X_add_ne_zero (1 + MvPolynomial.X ⟨e 5, h05.symm⟩) P Q
      (by simp only [Q, map_add, map_one, MvPolynomial.rename_X]; ring)
      w (by simp [Q, w]) hPw
    simpa [Q] using hden'
  exact ⟨hu0, hu2, hu5, hA, hB, hC⟩

/-- Necessary and sufficient characterization of repaired `Lemma 4.1(b)`: whenever
`opT K n j * opS K n i * opS K n j` and `opS K n i * opS K n j * opT K n i`
specialize at `u` to `v₁` and `v₂`, all six active denominators are nonzero and
`v₁ ≠ v₂ ↔ u (e 0) ≠ -1 ∧ u (e 2) ≠ -1 ∧ u (e 5) ≠ -1`. -/
theorem lemma_four_one_b_iff {K L : Type*} [Field K] [Field L] [Algebra K L] {n : ℕ}
    {i j : Fin (n - 1)} (hij : i.1 + 1 = j.1) {u v₁ v₂ : Fin (2 * n) → L}
    (hv₁ : MapsPoint (opT K n j * opS K n i * opS K n j) u v₁)
    (hv₂ : MapsPoint (opS K n i * opS K n j * opT K n i) u v₂) :
    let e := blockSixEmb hij
    v₁ ≠ v₂ ↔ u (e 0) ≠ -1 ∧ u (e 2) ≠ -1 ∧ u (e 5) ≠ -1 := by
  intro e
  rcases lemma_four_one_b_denoms hij hv₁ hv₂ with ⟨hu0, hu2, hu5, hA, hB, hC⟩
  have heq₁ := hv₁.unique (mapsPoint_opT_opS_opS_b hij hu0 hu2 hu5 hA hC)
  have heq₂ := hv₂.unique (mapsPoint_opS_opS_opT_b hij hu0 hu2 hu5 hB hC)
  have hprod_iff : (1 + u (e 2) + u (e 5)) * (1 + u (e 0) + u (e 5)) =
      u (e 5) * (1 - u (e 0) * u (e 2) + u (e 5)) ↔
      u (e 0) = -1 ∨ u (e 2) = -1 ∨ u (e 5) = -1 := by
    have hfac : (1 + u (e 2) + u (e 5)) * (1 + u (e 0) + u (e 5)) -
        u (e 5) * (1 - u (e 0) * u (e 2) + u (e 5)) =
        (u (e 0) + 1) * (u (e 2) + 1) * (u (e 5) + 1) := by ring
    rw [← sub_eq_zero, hfac, mul_eq_zero, mul_eq_zero, add_eq_zero_iff_eq_neg,
      add_eq_zero_iff_eq_neg, add_eq_zero_iff_eq_neg, or_assoc]
  have heq_iff : v₁ = v₂ ↔ u (e 0) = -1 ∨ u (e 2) = -1 ∨ u (e 5) = -1 := by
    constructor
    · intro h12
      have hc2 := congr_fun h12 (e 2)
      rw [heq₁, heq₂] at hc2
      have he20 : e 2 ≠ e 0 := fun h ↦ absurd (e.injective h) (by decide)
      have he21 : e 2 ≠ e 1 := fun h ↦ absurd (e.injective h) (by decide)
      dsimp only [e] at he20 he21 hc2
      simp only [he20, he21, ↓reduceIte] at hc2
      have hcross : (1 + u (e 2) + u (e 5)) * (1 + u (e 0) + u (e 5)) =
          u (e 5) * (1 - u (e 0) * u (e 2) + u (e 5)) := by
        dsimp only [e] at ⊢
        have hu5' : u (blockSixEmb hij 5) ≠ 0 := hu5
        have hB' : 1 + u (blockSixEmb hij 0) + u (blockSixEmb hij 5) ≠ 0 := hB
        have hmul := congrArg (fun x ↦ -(x * (u (blockSixEmb hij 5) *
          (1 + u (blockSixEmb hij 0) + u (blockSixEmb hij 5))))) hc2
        field_simp [hu5', hB'] at hmul
        linear_combination hmul
      exact hprod_iff.mp hcross
    · intro hneg
      have hcross := hprod_iff.mpr hneg
      rw [heq₁, heq₂]; ext k
      have hu5' : u (e 5) ≠ 0 := hu5
      have hA' : 1 + u (e 2) + u (e 5) ≠ 0 := hA
      have hB' : 1 + u (e 0) + u (e 5) ≠ 0 := hB
      have hC' : 1 - u (e 0) * u (e 2) + u (e 5) ≠ 0 := hC
      suffices ∀ a b c : L, a ≠ 0 → b ≠ 0 → c ≠ 0 →
          a = 1 + u (e 2) + u (e 5) → b = 1 + u (e 0) + u (e 5) →
          c = 1 - u (e 0) * u (e 2) + u (e 5) →
          a * b = u (e 5) * c →
          (if k = e 0 then u (e 0) * u (e 2) * u (e 4) * u (e 5) / c
          else if k = e 1 then c / (u (e 0) * u (e 2))
          else if k = e 2 then -a / u (e 5)
          else if k = e 3 then -(u (e 2) * u (e 3) * u (e 5)) / a
          else if k = e 4 then -c / a
          else if k = e 5 then -(u (e 0) * u (e 1) * a) / c
          else u k) =
          (if k = e 0 then u (e 0) * u (e 2) * u (e 4) * u (e 5) / c
          else if k = e 1 then c / (u (e 0) * u (e 2))
          else if k = e 2 then -c / b
          else if k = e 3 then -(u (e 2) * u (e 3) * b) / c
          else if k = e 4 then -b / u (e 5)
          else if k = e 5 then -(u (e 0) * u (e 1) * u (e 5)) / b
          else u k) by
        dsimp only [e] at this ⊢
        exact this _ _ _ hA' hB' hC' rfl rfl rfl hcross
      intro a b c ha hb hc _ _ _ habc
      by_cases h0 : k = e 0
      · subst h0; simp only [↓reduceIte]
      by_cases h1 : k = e 1
      · subst h1; simp only [h0, ↓reduceIte]
      by_cases h2 : k = e 2
      · subst h2; simp only [h0, h1, ↓reduceIte]; field_simp [hu5', hb]; linear_combination -habc
      by_cases h3 : k = e 3
      · subst h3; simp only [h0, h1, h2, ↓reduceIte]
        field_simp [ha, hc]; linear_combination u (e 2) * u (e 3) * habc
      by_cases h4 : k = e 4
      · subst h4; simp only [h0, h1, h2, h3, ↓reduceIte]
        field_simp [ha, hu5']; linear_combination habc
      by_cases h5 : k = e 5
      · subst h5; simp only [h0, h1, h2, h3, h4, ↓reduceIte]
        field_simp [hb, hc]; linear_combination -u (e 0) * u (e 1) * habc
      · simp only [h0, h1, h2, h3, h4, h5, ↓reduceIte]
  rw [ne_eq, heq_iff]; tauto

/-- Explicit coincidence formulas for the three boundary cases $u(2i) = -1$, $u(2i+2) = -1$, and
$u(2i+5) = -1$ in repaired `Lemma 4.1(b)` (paper lines 638, 645, 650, repairing $S_1 S_2 T_1$ and
$z_3 \to z_1$). -/
theorem lemma_four_one_b_cases {K L : Type*} [Field K] [Field L] [Algebra K L] {n : ℕ}
    {i j : Fin (n - 1)} (hij : i.1 + 1 = j.1) {u : Fin (2 * n) → L} :
    let e := blockSixEmb hij
    let z := fun a : Fin 6 ↦ u (e a)
    (z 0 = -1 → z 2 ≠ 0 → z 5 ≠ 0 → 1 + z 2 + z 5 ≠ 0 →
      MapsPoint (opT K n j * opS K n i * opS K n j) u (fun k ↦
        if k = e 0 then -(z 2 * z 4 * z 5) / (1 + z 2 + z 5)
        else if k = e 1 then -(1 + z 2 + z 5) / z 2
        else if k = e 2 then -(1 + z 2 + z 5) / z 5
        else if k = e 3 then -(z 2 * z 3 * z 5) / (1 + z 2 + z 5)
        else if k = e 4 then -1 else if k = e 5 then z 1 else u k) ∧
      MapsPoint (opS K n i * opS K n j * opT K n i) u (fun k ↦
        if k = e 0 then -(z 2 * z 4 * z 5) / (1 + z 2 + z 5)
        else if k = e 1 then -(1 + z 2 + z 5) / z 2
        else if k = e 2 then -(1 + z 2 + z 5) / z 5
        else if k = e 3 then -(z 2 * z 3 * z 5) / (1 + z 2 + z 5)
        else if k = e 4 then -1 else if k = e 5 then z 1 else u k)) ∧
    (z 2 = -1 → z 0 ≠ 0 → z 5 ≠ 0 → 1 + z 0 + z 5 ≠ 0 →
      MapsPoint (opT K n j * opS K n i * opS K n j) u (fun k ↦
        if k = e 0 then -(z 0 * z 4 * z 5) / (1 + z 0 + z 5)
        else if k = e 1 then -(1 + z 0 + z 5) / z 0 else if k = e 2 then -1
        else if k = e 3 then z 3 else if k = e 4 then -(1 + z 0 + z 5) / z 5
        else if k = e 5 then -(z 0 * z 1 * z 5) / (1 + z 0 + z 5) else u k) ∧
      MapsPoint (opS K n i * opS K n j * opT K n i) u (fun k ↦
        if k = e 0 then -(z 0 * z 4 * z 5) / (1 + z 0 + z 5)
        else if k = e 1 then -(1 + z 0 + z 5) / z 0 else if k = e 2 then -1
        else if k = e 3 then z 3 else if k = e 4 then -(1 + z 0 + z 5) / z 5
        else if k = e 5 then -(z 0 * z 1 * z 5) / (1 + z 0 + z 5) else u k)) ∧
    (z 5 = -1 → z 0 ≠ 0 → z 2 ≠ 0 →
      MapsPoint (opT K n j * opS K n i * opS K n j) u (fun k ↦
        if k = e 0 then z 4 else if k = e 1 then -1 else if k = e 2 then z 2
        else if k = e 3 then z 3 else if k = e 4 then z 0 else if k = e 5 then z 1 else u k) ∧
      MapsPoint (opS K n i * opS K n j * opT K n i) u (fun k ↦
        if k = e 0 then z 4 else if k = e 1 then -1 else if k = e 2 then z 2
        else if k = e 3 then z 3 else if k = e 4 then z 0 else if k = e 5 then z 1 else u k)) := by
  intro e z
  refine ⟨fun h0 hz2 hz5 hA ↦ ?_, fun h2 hz0 hz5 hB ↦ ?_, fun h5 hz0 hz2 ↦ ?_⟩
  · have h0' : u (blockSixEmb hij 0) = -1 := h0
    have hz2' : u (blockSixEmb hij 2) ≠ 0 := hz2
    have hz5' : u (blockSixEmb hij 5) ≠ 0 := hz5
    have hA' : 1 + u (blockSixEmb hij 2) + u (blockSixEmb hij 5) ≠ 0 := hA
    have hz0 : z 0 ≠ 0 := by rw [h0]; exact neg_ne_zero.mpr one_ne_zero
    have hB : 1 + z 0 + z 5 ≠ 0 := by rw [h0]; simpa using hz5
    have hC : 1 - z 0 * z 2 + z 5 ≠ 0 := by
      rwa [show 1 - z 0 * z 2 + z 5 = 1 + z 2 + z 5 by rw [h0]; ring]
    refine ⟨?_, ?_⟩
    · convert mapsPoint_opT_opS_opS_b hij hz0 hz2 hz5 hA hC using 1
      ext k; dsimp only [z, e]; split_ifs <;> (try rfl) <;>
        (rw [h0']; field_simp [hz2', hz5', hA']; ring)
    · convert mapsPoint_opS_opS_opT_b hij hz0 hz2 hz5 hB hC using 1
      ext k; dsimp only [z, e]; split_ifs <;> (try rfl) <;>
        (rw [h0']; field_simp [hz2', hz5', hA']; ring)
  · have h2' : u (blockSixEmb hij 2) = -1 := h2
    have hz0' : u (blockSixEmb hij 0) ≠ 0 := hz0
    have hz5' : u (blockSixEmb hij 5) ≠ 0 := hz5
    have hB' : 1 + u (blockSixEmb hij 0) + u (blockSixEmb hij 5) ≠ 0 := hB
    have hz2 : z 2 ≠ 0 := by rw [h2]; exact neg_ne_zero.mpr one_ne_zero
    have hA : 1 + z 2 + z 5 ≠ 0 := by rw [h2]; simpa using hz5
    have hC : 1 - z 0 * z 2 + z 5 ≠ 0 := by
      rwa [show 1 - z 0 * z 2 + z 5 = 1 + z 0 + z 5 by rw [h2]; ring]
    refine ⟨?_, ?_⟩
    · convert mapsPoint_opT_opS_opS_b hij hz0 hz2 hz5 hA hC using 1
      ext k; dsimp only [z, e]; split_ifs <;> (try rfl) <;>
        (rw [h2']; field_simp [hz0', hz5', hB']; ring)
    · convert mapsPoint_opS_opS_opT_b hij hz0 hz2 hz5 hB hC using 1
      ext k; dsimp only [z, e]; split_ifs <;> (try rfl) <;>
        (rw [h2']; field_simp [hz0', hz5', hB']; ring)
  · have h5' : u (blockSixEmb hij 5) = -1 := h5
    have hz0' : u (blockSixEmb hij 0) ≠ 0 := hz0
    have hz2' : u (blockSixEmb hij 2) ≠ 0 := hz2
    have hz5 : z 5 ≠ 0 := by rw [h5]; exact neg_ne_zero.mpr one_ne_zero
    have hA : 1 + z 2 + z 5 ≠ 0 := by rw [h5]; simpa using hz2
    have hB : 1 + z 0 + z 5 ≠ 0 := by rw [h5]; simpa using hz0
    have hC : 1 - z 0 * z 2 + z 5 ≠ 0 := by
      rw [show 1 - z 0 * z 2 + z 5 = -(z 0 * z 2) by rw [h5]; ring]
      exact neg_ne_zero.mpr (mul_ne_zero hz0 hz2)
    have hA_eq : (1 : L) + u (blockSixEmb hij 2) + u (blockSixEmb hij 5) =
        u (blockSixEmb hij 2) := by rw [h5']; ring
    have hB_eq : (1 : L) + u (blockSixEmb hij 0) + u (blockSixEmb hij 5) =
        u (blockSixEmb hij 0) := by rw [h5']; ring
    have hC_eq : (1 : L) - u (blockSixEmb hij 0) * u (blockSixEmb hij 2) +
        u (blockSixEmb hij 5) = -(u (blockSixEmb hij 0) * u (blockSixEmb hij 2)) := by
      rw [h5']; ring
    refine ⟨?_, ?_⟩
    · convert mapsPoint_opT_opS_opS_b hij hz0 hz2 hz5 hA hC using 1
      ext k; dsimp only [z, e]; split_ifs <;> (try rfl) <;>
        ((try rw [hA_eq]); (try rw [hC_eq]); (try rw [h5']); field_simp [hz0', hz2'])
    · convert mapsPoint_opS_opS_opT_b hij hz0 hz2 hz5 hB hC using 1
      ext k; dsimp only [z, e]; split_ifs <;> (try rfl) <;>
        ((try rw [hB_eq]); (try rw [hC_eq]); (try rw [h5']); field_simp [hz0', hz2'])

/-- Repaired Theorem 4.1(b) (`arXiv:2408.12684v1`, line 660, matching `\label{rel9}`) over an
arbitrary field `K`: $T_{i+1} S_i S_{i+1} \neq S_i S_{i+1} T_i$ in `BirationalOp K (2 * n)`. -/
theorem opT_opS_opS_ne_b (K : Type*) [Field K] {n : ℕ} {i j : Fin (n - 1)}
    (hij : i.1 + 1 = j.1) :
    opT K n j * opS K n i * opS K n j ≠ opS K n i * opS K n j * opT K n i := by
  intro heq
  let e := blockSixEmb hij
  have hc4 := congrArg (fun Φ : BirationalOp K (2 * n) ↦ Φ.coord (e 4)) heq
  rcases opT_opS_opS_b_coord K hij with ⟨_, _, _, _, l4, _, _⟩
  rcases opS_opS_opT_b_coord K hij with ⟨_, _, _, _, r4, _, _⟩
  dsimp only [e] at hc4
  rw [l4, r4] at hc4; dsimp only at hc4
  have hz5 : rfX K (2 * n) (e 5) ≠ 0 := rfX_ne_zero K (2 * n) (e 5)
  have hA : 1 + rfX K (2 * n) (e 2) + rfX K (2 * n) (e 5) ≠ 0 :=
    (rfX_denom_ne_zero K (e 2) (e 5) (e 0)).1
  have hprod : (rfX K (2 * n) (e 0) + 1) * (rfX K (2 * n) (e 2) + 1) *
      (rfX K (2 * n) (e 5) + 1) = 0 := by
    dsimp only [e] at hz5 hA ⊢
    have hmul := congrArg (fun x ↦ -(x * (rfX K (2 * n) (blockSixEmb hij 5) *
        (1 + rfX K (2 * n) (blockSixEmb hij 2) + rfX K (2 * n) (blockSixEmb hij 5))))) hc4
    field_simp [hz5, hA] at hmul
    linear_combination -hmul
  exact mul_ne_zero (mul_ne_zero (rfX_add_one_ne_zero K (e 0)) (rfX_add_one_ne_zero K (e 2)))
    (rfX_add_one_ne_zero K (e 5)) hprod

/-- Repaired Theorem 4.1(b) inside `ThetaGroup K n` over an arbitrary field `K`. -/
theorem theta_opT_opS_opS_ne_b (K : Type*) [Field K] {n : ℕ} {i j : Fin (n - 1)}
    (hij : i.1 + 1 = j.1) :
    (⟨opT K n j * opS K n i * opS K n j,
        Subgroup.mul_mem _ (Subgroup.mul_mem _ (opT_mem_thetaGroup K n j)
          (opS_mem_thetaGroup K n i)) (opS_mem_thetaGroup K n j)⟩ : ThetaGroup K n) ≠
      ⟨opS K n i * opS K n j * opT K n i,
        Subgroup.mul_mem _ (Subgroup.mul_mem _ (opS_mem_thetaGroup K n i)
          (opS_mem_thetaGroup K n j)) (opT_mem_thetaGroup K n i)⟩ :=
  fun h ↦ opT_opS_opS_ne_b K hij (congrArg Subtype.val h)

/-- The printed line-660 comparison $T_{i+1} S_i S_{i+1} \neq S_i S_{i+1} T_{i+1}$ also holds in
`BirationalOp K (2 * n)` over an arbitrary field `K` (even though `S_i S_{i+1} T_{i+1}` is not
the second forbidden relation). -/
theorem opT_opS_opS_ne_b_printed (K : Type*) [Field K] {n : ℕ} {i j : Fin (n - 1)}
    (hij : i.1 + 1 = j.1) :
    opT K n j * opS K n i * opS K n j ≠ opS K n i * opS K n j * opT K n j := by
  intro heq
  let e := blockSixEmb hij
  have hc4 := congrArg (fun Φ : BirationalOp K (2 * n) ↦ Φ.coord (e 4)) heq
  rcases opT_opS_opS_b_coord K hij with ⟨_, _, _, _, l4, _, _⟩
  rcases opS_opS_opT_b_printed_coord K hij with ⟨_, _, _, _, r4, _, _⟩
  dsimp only [e] at hc4
  rw [l4, r4] at hc4; dsimp only at hc4
  have hz3 : rfX K (2 * n) (e 3) ≠ 0 := rfX_ne_zero K (2 * n) (e 3)
  have hA : 1 + rfX K (2 * n) (e 2) + rfX K (2 * n) (e 5) ≠ 0 :=
    (rfX_denom_ne_zero K (e 2) (e 5) (e 0)).1
  have hdiff : (1 - rfX K (2 * n) (e 0) * rfX K (2 * n) (e 2) + rfX K (2 * n) (e 5)) *
      rfX K (2 * n) (e 3) - (1 + rfX K (2 * n) (e 4) + rfX K (2 * n) (e 3)) *
      (1 + rfX K (2 * n) (e 2) + rfX K (2 * n) (e 5)) = 0 := by
    dsimp only [e] at hz3 hA ⊢
    have hmul := congrArg (fun x ↦ -(x * (rfX K (2 * n) (blockSixEmb hij 3) *
        (1 + rfX K (2 * n) (blockSixEmb hij 2) + rfX K (2 * n) (blockSixEmb hij 5))))) hc4
    field_simp [hz3, hA] at hmul
    linear_combination hmul
  have hev0 : EvalAt (0 : Fin (2 * n) → K)
      ((1 - rfX K (2 * n) (e 0) * rfX K (2 * n) (e 2) + rfX K (2 * n) (e 5)) *
        rfX K (2 * n) (e 3) - (1 + rfX K (2 * n) (e 4) + rfX K (2 * n) (e 3)) *
        (1 + rfX K (2 * n) (e 2) + rfX K (2 * n) (e 5))) (-1 : K) := by
    have h1 := evalAt_one_rf (K := K) (0 : Fin (2 * n) → K)
    have hx (a : Fin 6) : EvalAt (0 : Fin (2 * n) → K) (rfX K (2 * n) (e a)) (0 : K) :=
      evalAt_rfX 0 (e a)
    convert (((h1.sub ((hx 0).mul (hx 2))).add (hx 5)).mul (hx 3)).sub
      (((h1.add (hx 4)).add (hx 3)).mul ((h1.add (hx 2)).add (hx 5))) using 1
    norm_num
  exact ne_zero_of_evalAt_ne_zero hev0 (neg_ne_zero.mpr one_ne_zero) hdiff

/-- The second forbidden relation (`\label{rel9}`: $\rho_{i+1} \sigma_i \sigma_{i+1} =
\sigma_i \sigma_{i+1} \rho_i$) does not hold in `Braid.VirtualBraidGroup n` when
`i.1 + 1 = j.1`. -/
theorem vb_forbidden_rel9_ne {n : ℕ} {i j : Fin (n - 1)} (hij : i.1 + 1 = j.1) :
    Braid.VirtualBraidGroup.rho j * Braid.VirtualBraidGroup.sigma i *
        Braid.VirtualBraidGroup.sigma j ≠
      Braid.VirtualBraidGroup.sigma i * Braid.VirtualBraidGroup.sigma j *
        Braid.VirtualBraidGroup.rho i := by
  intro heq
  have hrep := congrArg (vbRepHom ℚ n) heq
  simp only [map_mul, vbRepHom_rho, vbRepHom_sigma] at hrep
  exact opT_opS_opS_ne_b ℚ hij hrep

end ForbiddenRelationB

end Papers.arxiv_2408_12684
