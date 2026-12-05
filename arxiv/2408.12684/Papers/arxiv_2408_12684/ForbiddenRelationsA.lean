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
import Mathlib.Tactic.Ring

/-!
# First Forbidden Relation in Virtual Braid Groups

This module formalizes Section 4(a) and its Section 1 corollary from Andrey Egorov, *"Virtual
braids and cluster algebras"* (`arXiv:2408.12684v1`), proving Lemma 4.1(a), Theorem 4.1(a), and
failure of the first forbidden relation in `Braid.VirtualBraidGroup` under
standard Lean axioms.

## Main declarations

- **Coordinate & specialization formulas**: `opT_opS_opS_a_coord`, `opS_opS_opT_a_coord`,
  `mapsPoint_opT_opS_opS_a`, `mapsPoint_opS_opS_opT_a`.
- **Lemma 4.1(a)**: `lemma_four_one_a_iff`, `lemma_four_one_a_cases`.
- **Theorem 4.1(a) & Section 1 corollary**: `opT_opS_opS_ne_a`, `theta_opT_opS_opS_ne_a`,
  `vb_forbidden_rel8_ne`.

## Source correspondence

- Section 4 (`arXiv:2408.12684v1`, lines 540–603, 656–659): Lemma 4.1(a) (`\label{lemma2}`,
  eq. `\label{f1}`) and Theorem 4.1(a).
- Section 1 (`arXiv:2408.12684v1`, lines 112–117): failure of the first forbidden relation
  `\label{rel8}` in $VB_n$.

## Formalization Notes

None for part (a) statements (`lemma_four_one_a_cases` repairs the $z_2 \to z_1$ coordinate
typo in the paper's display at lines 587 and 600).
-/

public section

namespace Papers.arxiv_2408_12684

section ForbiddenRelationA

/-- Explicit 6-coordinate formulas for `opT K n i * opS K n j * opS K n i` (`Lemma 4.1(a)` LHS)
when `i.1 + 1 = j.1`. -/
theorem opT_opS_opS_a_coord (K : Type*) [Field K] {n : ℕ} {i j : Fin (n - 1)}
    (hij : i.1 + 1 = j.1) :
    let z := fun a : Fin 6 ↦ rfX K (2 * n) (blockSixEmb hij a)
    (opT K n i * opS K n j * opS K n i).coord (blockSixEmb hij 0) =
      -((1 + z 0 + z 3) * z 4 * z 5) / (1 + z 0 - z 3 * z 5) ∧
    (opT K n i * opS K n j * opS K n i).coord (blockSixEmb hij 1) =
      -(1 + z 0 - z 3 * z 5) / (1 + z 0 + z 3) ∧
    (opT K n i * opS K n j * opS K n i).coord (blockSixEmb hij 2) =
      -(z 0 * z 2 * z 3) / (1 + z 0 + z 3) ∧
    (opT K n i * opS K n j * opS K n i).coord (blockSixEmb hij 3) =
      -(1 + z 0 + z 3) / z 0 ∧
    (opT K n i * opS K n j * opS K n i).coord (blockSixEmb hij 4) =
      (1 + z 0 - z 3 * z 5) / (z 3 * z 5) ∧
    (opT K n i * opS K n j * opS K n i).coord (blockSixEmb hij 5) =
      (z 0 * z 1 * z 3 * z 5) / (1 + z 0 - z 3 * z 5) ∧
    (∀ k : Fin (2 * n), k.1 < 2 * i.1 ∨ 2 * i.1 + 5 < k.1 →
      (opT K n i * opS K n j * opS K n i).coord k = rfX K (2 * n) k) := by
  rcases blockSixEmb_eq_blockFourEmb_i hij with ⟨h0, h1, h2, h3⟩
  rcases opT_mul_left_coord_active i (opS K n j * opS K n i) with ⟨l0, l1, l2, l3⟩
  rcases opS_adj_mul_opS_coord K hij with ⟨s0, s1, s2, s3, s4, s5, sO⟩
  rw [mul_assoc]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun k hk ↦ ?_⟩
  · rw [h0, l0, ← h2, s2]
  · rw [h1, l1, ← h3, s3]
  · rw [h2, l2, ← h0, s0]
  · rw [h3, l3, ← h1, s1]
  · rw [opT_mul_left_coord_other i _ (Or.inr (by rw [blockSixEmb_val]; dsimp; omega)), s4]
  · rw [opT_mul_left_coord_other i _ (Or.inr (by rw [blockSixEmb_val]; dsimp; omega)), s5]
  · rw [opT_mul_left_coord_other i _ (by rcases hk with hk | hk <;> [left; right] <;> omega),
      sO k hk]

/-- Explicit 6-coordinate formulas for `opS K n j * opS K n i * opT K n j` (`Lemma 4.1(a)` RHS)
when `i.1 + 1 = j.1`. -/
theorem opS_opS_opT_a_coord (K : Type*) [Field K] {n : ℕ} {i j : Fin (n - 1)}
    (hij : i.1 + 1 = j.1) :
    let z := fun a : Fin 6 ↦ rfX K (2 * n) (blockSixEmb hij a)
    (opS K n j * opS K n i * opT K n j).coord (blockSixEmb hij 0) =
      -(z 0 * z 4 * z 5) / (1 + z 0 + z 5) ∧
    (opS K n j * opS K n i * opT K n j).coord (blockSixEmb hij 1) =
      -(1 + z 0 + z 5) / z 0 ∧
    (opS K n j * opS K n i * opT K n j).coord (blockSixEmb hij 2) =
      -((1 + z 0 + z 5) * z 2 * z 3) / (1 + z 0 - z 3 * z 5) ∧
    (opS K n j * opS K n i * opT K n j).coord (blockSixEmb hij 3) =
      -(1 + z 0 - z 3 * z 5) / (1 + z 0 + z 5) ∧
    (opS K n j * opS K n i * opT K n j).coord (blockSixEmb hij 4) =
      (1 + z 0 - z 3 * z 5) / (z 3 * z 5) ∧
    (opS K n j * opS K n i * opT K n j).coord (blockSixEmb hij 5) =
      (z 0 * z 1 * z 3 * z 5) / (1 + z 0 - z 3 * z 5) ∧
    (∀ k : Fin (2 * n), k.1 < 2 * i.1 ∨ 2 * i.1 + 5 < k.1 →
      (opS K n j * opS K n i * opT K n j).coord k = rfX K (2 * n) k) := by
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
  rcases opS_adj_mul_opS_coord K hij with ⟨s0, s1, s2, s3, s4, s5, sO⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun k hk ↦ ?_⟩
  · rw [BirationalOp.coord_mul, s0]; simp only [map_div₀, map_neg, map_add, map_mul, map_one,
      hz0, hz2, hz3]
  · rw [BirationalOp.coord_mul, s1]; simp only [map_div₀, map_neg, map_add, map_one, hz0, hz3]
  · rw [BirationalOp.coord_mul, s2]; simp only [map_div₀, map_neg, map_sub, map_add, map_mul,
      map_one, hz0, hz3, hz4, hz5]; ring
  · rw [BirationalOp.coord_mul, s3]; simp only [map_div₀, map_neg, map_sub, map_add, map_mul,
      map_one, hz0, hz3, hz5]; ring
  · rw [BirationalOp.coord_mul, s4]; simp only [map_div₀, map_sub, map_add, map_mul, map_one,
      hz0, hz3, hz5]; ring
  · rw [BirationalOp.coord_mul, s5]; simp only [map_div₀, map_sub, map_add, map_mul, map_one,
      hz0, hz1, hz3, hz5]; ring
  · rw [BirationalOp.coord_mul, sO k hk, opT_toEquiv_rfX,
      opT_coord_of_other K j (by rcases hk with hk | hk <;> [left; right] <;> omega)]

/-- Direct specialization of `opT K n i * opS K n j * opS K n i` (`Lemma 4.1(a)` LHS) on any
regular tuple `u : Fin (2 * n) → L`. -/
theorem mapsPoint_opT_opS_opS_a {K L : Type*} [Field K] [Field L] [Algebra K L] {n : ℕ}
    {i j : Fin (n - 1)} (hij : i.1 + 1 = j.1) {u : Fin (2 * n) → L}
    (hu0 : u (blockSixEmb hij 0) ≠ 0) (hu3 : u (blockSixEmb hij 3) ≠ 0)
    (hu5 : u (blockSixEmb hij 5) ≠ 0) (hA : 1 + u (blockSixEmb hij 0) + u (blockSixEmb hij 3) ≠ 0)
    (hC : 1 + u (blockSixEmb hij 0) - u (blockSixEmb hij 3) * u (blockSixEmb hij 5) ≠ 0) :
    let e := blockSixEmb hij
    let z := fun a : Fin 6 ↦ u (e a)
    MapsPoint (opT K n i * opS K n j * opS K n i) u fun k : Fin (2 * n) ↦
      if k = e 0 then -((1 + z 0 + z 3) * z 4 * z 5) / (1 + z 0 - z 3 * z 5)
      else if k = e 1 then -(1 + z 0 - z 3 * z 5) / (1 + z 0 + z 3)
      else if k = e 2 then -(z 0 * z 2 * z 3) / (1 + z 0 + z 3)
      else if k = e 3 then -(1 + z 0 + z 3) / z 0
      else if k = e 4 then (1 + z 0 - z 3 * z 5) / (z 3 * z 5)
      else if k = e 5 then (z 0 * z 1 * z 3 * z 5) / (1 + z 0 - z 3 * z 5)
      else u k := by
  intro e z
  have h1 := evalAt_one_rf (K := K) u
  have hx (a : Fin 6) : EvalAt u (rfX K (2 * n) (e a)) (z a) := evalAt_rfX u (e a)
  have hAe : EvalAt u (1 + rfX K (2 * n) (e 0) + rfX K (2 * n) (e 3)) (1 + z 0 + z 3) :=
    (h1.add (hx 0)).add (hx 3)
  have hCe : EvalAt u (1 + rfX K (2 * n) (e 0) -
      rfX K (2 * n) (e 3) * rfX K (2 * n) (e 5)) (1 + z 0 - z 3 * z 5) :=
    (h1.add (hx 0)).sub ((hx 3).mul (hx 5))
  rcases opT_opS_opS_a_coord K hij with ⟨c0, c1, c2, c3, c4, c5, cO⟩
  rw [mapsPoint_def]; intro k
  by_cases h0 : k = e 0
  · subst h0; simp only [↓reduceIte]
    change EvalAt u ((opT K n i * opS K n j * opS K n i).coord (blockSixEmb hij 0)) _
    rw [c0]; dsimp only
    exact (((hAe.mul (hx 4)).mul (hx 5)).neg).div hCe hC
  by_cases h1k : k = e 1
  · subst h1k; simp only [h0, ↓reduceIte]
    change EvalAt u ((opT K n i * opS K n j * opS K n i).coord (blockSixEmb hij 1)) _
    rw [c1]; dsimp only
    exact hCe.neg.div hAe hA
  by_cases h2k : k = e 2
  · subst h2k; simp only [h0, h1k, ↓reduceIte]
    change EvalAt u ((opT K n i * opS K n j * opS K n i).coord (blockSixEmb hij 2)) _
    rw [c2]; dsimp only
    exact ((((hx 0).mul (hx 2)).mul (hx 3)).neg).div hAe hA
  by_cases h3k : k = e 3
  · subst h3k; simp only [h0, h1k, h2k, ↓reduceIte]
    change EvalAt u ((opT K n i * opS K n j * opS K n i).coord (blockSixEmb hij 3)) _
    rw [c3]; dsimp only
    exact hAe.neg.div (hx 0) hu0
  by_cases h4k : k = e 4
  · subst h4k; simp only [h0, h1k, h2k, h3k, ↓reduceIte]
    change EvalAt u ((opT K n i * opS K n j * opS K n i).coord (blockSixEmb hij 4)) _
    rw [c4]; dsimp only
    exact hCe.div ((hx 3).mul (hx 5)) (mul_ne_zero hu3 hu5)
  by_cases h5k : k = e 5
  · subst h5k; simp only [h0, h1k, h2k, h3k, h4k, ↓reduceIte]
    change EvalAt u ((opT K n i * opS K n j * opS K n i).coord (blockSixEmb hij 5)) _
    rw [c5]; dsimp only
    exact ((((hx 0).mul (hx 1)).mul (hx 3)).mul (hx 5)).div hCe hC
  · simp only [h0, h1k, h2k, h3k, h4k, h5k, ↓reduceIte]
    rw [cO k (lt_or_gt_of_ne_blockSixEmb hij h0 h1k h2k h3k h4k h5k)]
    exact evalAt_rfX u k

/-- Direct specialization of `opS K n j * opS K n i * opT K n j` (`Lemma 4.1(a)` RHS) on any
regular tuple `u : Fin (2 * n) → L`. -/
theorem mapsPoint_opS_opS_opT_a {K L : Type*} [Field K] [Field L] [Algebra K L] {n : ℕ}
    {i j : Fin (n - 1)} (hij : i.1 + 1 = j.1) {u : Fin (2 * n) → L}
    (hu0 : u (blockSixEmb hij 0) ≠ 0) (hu3 : u (blockSixEmb hij 3) ≠ 0)
    (hu5 : u (blockSixEmb hij 5) ≠ 0) (hB : 1 + u (blockSixEmb hij 0) + u (blockSixEmb hij 5) ≠ 0)
    (hC : 1 + u (blockSixEmb hij 0) - u (blockSixEmb hij 3) * u (blockSixEmb hij 5) ≠ 0) :
    let e := blockSixEmb hij
    let z := fun a : Fin 6 ↦ u (e a)
    MapsPoint (opS K n j * opS K n i * opT K n j) u fun k : Fin (2 * n) ↦
      if k = e 0 then -(z 0 * z 4 * z 5) / (1 + z 0 + z 5)
      else if k = e 1 then -(1 + z 0 + z 5) / z 0
      else if k = e 2 then -((1 + z 0 + z 5) * z 2 * z 3) / (1 + z 0 - z 3 * z 5)
      else if k = e 3 then -(1 + z 0 - z 3 * z 5) / (1 + z 0 + z 5)
      else if k = e 4 then (1 + z 0 - z 3 * z 5) / (z 3 * z 5)
      else if k = e 5 then (z 0 * z 1 * z 3 * z 5) / (1 + z 0 - z 3 * z 5)
      else u k := by
  intro e z
  have h1 := evalAt_one_rf (K := K) u
  have hx (a : Fin 6) : EvalAt u (rfX K (2 * n) (e a)) (z a) := evalAt_rfX u (e a)
  have hBe : EvalAt u (1 + rfX K (2 * n) (e 0) + rfX K (2 * n) (e 5)) (1 + z 0 + z 5) :=
    (h1.add (hx 0)).add (hx 5)
  have hCe : EvalAt u (1 + rfX K (2 * n) (e 0) -
      rfX K (2 * n) (e 3) * rfX K (2 * n) (e 5)) (1 + z 0 - z 3 * z 5) :=
    (h1.add (hx 0)).sub ((hx 3).mul (hx 5))
  rcases opS_opS_opT_a_coord K hij with ⟨c0, c1, c2, c3, c4, c5, cO⟩
  rw [mapsPoint_def]; intro k
  by_cases h0 : k = e 0
  · subst h0; simp only [↓reduceIte]
    change EvalAt u ((opS K n j * opS K n i * opT K n j).coord (blockSixEmb hij 0)) _
    rw [c0]; dsimp only
    exact ((((hx 0).mul (hx 4)).mul (hx 5)).neg).div hBe hB
  by_cases h1k : k = e 1
  · subst h1k; simp only [h0, ↓reduceIte]
    change EvalAt u ((opS K n j * opS K n i * opT K n j).coord (blockSixEmb hij 1)) _
    rw [c1]; dsimp only
    exact hBe.neg.div (hx 0) hu0
  by_cases h2k : k = e 2
  · subst h2k; simp only [h0, h1k, ↓reduceIte]
    change EvalAt u ((opS K n j * opS K n i * opT K n j).coord (blockSixEmb hij 2)) _
    rw [c2]; dsimp only
    exact (((hBe.mul (hx 2)).mul (hx 3)).neg).div hCe hC
  by_cases h3k : k = e 3
  · subst h3k; simp only [h0, h1k, h2k, ↓reduceIte]
    change EvalAt u ((opS K n j * opS K n i * opT K n j).coord (blockSixEmb hij 3)) _
    rw [c3]; dsimp only
    exact hCe.neg.div hBe hB
  by_cases h4k : k = e 4
  · subst h4k; simp only [h0, h1k, h2k, h3k, ↓reduceIte]
    change EvalAt u ((opS K n j * opS K n i * opT K n j).coord (blockSixEmb hij 4)) _
    rw [c4]; dsimp only
    exact hCe.div ((hx 3).mul (hx 5)) (mul_ne_zero hu3 hu5)
  by_cases h5k : k = e 5
  · subst h5k; simp only [h0, h1k, h2k, h3k, h4k, ↓reduceIte]
    change EvalAt u ((opS K n j * opS K n i * opT K n j).coord (blockSixEmb hij 5)) _
    rw [c5]; dsimp only
    exact ((((hx 0).mul (hx 1)).mul (hx 3)).mul (hx 5)).div hCe hC
  · simp only [h0, h1k, h2k, h3k, h4k, h5k, ↓reduceIte]
    rw [cO k (lt_or_gt_of_ne_blockSixEmb hij h0 h1k h2k h3k h4k h5k)]
    exact evalAt_rfX u k

private lemma lemma_four_one_a_denoms {K L : Type*} [Field K] [Field L] [Algebra K L] {n : ℕ}
    {i j : Fin (n - 1)} (hij : i.1 + 1 = j.1) {u v₁ v₂ : Fin (2 * n) → L}
    (hv₁ : MapsPoint (opT K n i * opS K n j * opS K n i) u v₁)
    (hv₂ : MapsPoint (opS K n j * opS K n i * opT K n j) u v₂) :
    let e := blockSixEmb hij
    u (e 0) ≠ 0 ∧ u (e 3) ≠ 0 ∧ u (e 5) ≠ 0 ∧
    1 + u (e 0) + u (e 3) ≠ 0 ∧ 1 + u (e 0) + u (e 5) ≠ 0 ∧
    1 + u (e 0) - u (e 3) * u (e 5) ≠ 0 := by
  intro e
  rw [mapsPoint_def] at hv₁ hv₂
  rcases opT_opS_opS_a_coord K hij with ⟨_, _, c2, c3, c4, c5, _⟩
  rcases opS_opS_opT_a_coord K hij with ⟨_, _, _, d3, _, _, _⟩
  have h03 : e 0 ≠ e 3 := fun h ↦ absurd (e.injective h) (by decide)
  have h05 : e 0 ≠ e 5 := fun h ↦ absurd (e.injective h) (by decide)
  have h35 : e 3 ≠ e 5 := fun h ↦ absurd (e.injective h) (by decide)
  have h20 : e 2 ≠ e 0 := fun h ↦ absurd (e.injective h) (by decide)
  have h23 : e 2 ≠ e 3 := fun h ↦ absurd (e.injective h) (by decide)
  have h10 : e 1 ≠ e 0 := fun h ↦ absurd (e.injective h) (by decide)
  have h15 : e 1 ≠ e 5 := fun h ↦ absurd (e.injective h) (by decide)
  let t := Polynomial.X (R := K)
  have hu0 : u (e 0) ≠ 0 := by
    have hev := hv₁ (e 3)
    let P : MvPolynomial (Fin (2 * n)) K := -(1 + MvPolynomial.X (e 0) + MvPolynomial.X (e 3))
    have hev' : EvalAt u
        (algebraMap (MvPolynomial (Fin (2 * n)) K) (RatFun K (2 * n)) P /
          algebraMap (MvPolynomial (Fin (2 * n)) K) (RatFun K (2 * n)) (MvPolynomial.X (e 0)))
        (v₁ (e 3)) := by
      convert hev using 1
      dsimp only [P, e]; rw [c3]
      simp only [map_neg, map_add, map_one, algebraMap_X_eq_rfX]
    simpa using hev'.aeval_X_add_ne_zero (a := e 0) 0 P (MvPolynomial.X (e 0))
      (by simp) (0 : Fin (2 * n) → K) (by simp) (by simp [P])
  have hev4 := hv₁ (e 4)
  have hu3 : u (e 3) ≠ 0 := by
    let P : MvPolynomial (Fin (2 * n)) K :=
      1 + MvPolynomial.X (e 0) - MvPolynomial.X (e 3) * MvPolynomial.X (e 5)
    have hmul := hev4.mul (evalAt_rfX u (e 5))
    have h3_eq : ((1 + rfX K (2 * n) (e 0) - rfX K (2 * n) (e 3) * rfX K (2 * n) (e 5)) /
        (rfX K (2 * n) (e 3) * rfX K (2 * n) (e 5))) * rfX K (2 * n) (e 5) =
        (1 + rfX K (2 * n) (e 0) - rfX K (2 * n) (e 3) * rfX K (2 * n) (e 5)) /
          rfX K (2 * n) (e 3) := by
      field_simp [rfX_ne_zero]
    have hev' : EvalAt u
        (algebraMap (MvPolynomial (Fin (2 * n)) K) (RatFun K (2 * n)) P /
          algebraMap (MvPolynomial (Fin (2 * n)) K) (RatFun K (2 * n)) (MvPolynomial.X (e 3)))
        (v₁ (e 4) * u (e 5)) := by
      convert hmul using 1
      dsimp only [P]
      simp only [show e = blockSixEmb hij from rfl] at h3_eq ⊢
      rw [c4, h3_eq]
      simp only [map_sub, map_add, map_mul, map_one, algebraMap_X_eq_rfX]
    simpa using hev'.aeval_X_add_ne_zero (a := e 3) 0 P (MvPolynomial.X (e 3))
      (by simp) (0 : Fin (2 * n) → K) (by simp) (by simp [P])
  have hu5 : u (e 5) ≠ 0 := by
    let P : MvPolynomial (Fin (2 * n)) K :=
      1 + MvPolynomial.X (e 0) - MvPolynomial.X (e 3) * MvPolynomial.X (e 5)
    have hmul := hev4.mul (evalAt_rfX u (e 3))
    have h5_eq : ((1 + rfX K (2 * n) (e 0) - rfX K (2 * n) (e 3) * rfX K (2 * n) (e 5)) /
        (rfX K (2 * n) (e 3) * rfX K (2 * n) (e 5))) * rfX K (2 * n) (e 3) =
        (1 + rfX K (2 * n) (e 0) - rfX K (2 * n) (e 3) * rfX K (2 * n) (e 5)) /
          rfX K (2 * n) (e 5) := by
      field_simp [rfX_ne_zero]
    have hev' : EvalAt u
        (algebraMap (MvPolynomial (Fin (2 * n)) K) (RatFun K (2 * n)) P /
          algebraMap (MvPolynomial (Fin (2 * n)) K) (RatFun K (2 * n)) (MvPolynomial.X (e 5)))
        (v₁ (e 4) * u (e 3)) := by
      convert hmul using 1
      dsimp only [P]
      simp only [show e = blockSixEmb hij from rfl] at h5_eq ⊢
      rw [c4, h5_eq]
      simp only [map_sub, map_add, map_mul, map_one, algebraMap_X_eq_rfX]
    simpa using hev'.aeval_X_add_ne_zero (a := e 5) 0 P (MvPolynomial.X (e 5))
      (by simp) (0 : Fin (2 * n) → K) (by simp) (by simp [P])
  have hA : 1 + u (e 0) + u (e 3) ≠ 0 := by
    have hev := hv₁ (e 2)
    let Q : MvPolynomial (Fin (2 * n)) K := 1 + MvPolynomial.X (e 0) + MvPolynomial.X (e 3)
    let P : MvPolynomial (Fin (2 * n)) K :=
      -(MvPolynomial.X (e 0) * MvPolynomial.X (e 2) * MvPolynomial.X (e 3))
    have hev' : EvalAt u
        (algebraMap (MvPolynomial (Fin (2 * n)) K) (RatFun K (2 * n)) P /
          algebraMap (MvPolynomial (Fin (2 * n)) K) (RatFun K (2 * n)) Q)
        (v₁ (e 2)) := by
      convert hev using 1
      dsimp only [P, Q, e]; rw [c2]
      simp only [map_neg, map_mul, map_add, map_one, algebraMap_X_eq_rfX]
    let w : Fin (2 * n) → Polynomial K := fun k ↦
      if k = e 0 then -1 - t else if k = e 3 then t else 1
    have hPw : MvPolynomial.aeval w P ≠ 0 := by
      simp only [P, map_neg, map_mul, MvPolynomial.aeval_X, w, h20, h23, h03.symm, ↓reduceIte]
      have hne1 : -(-1 - t) ≠ 0 := by
        simpa [show -(-1 - t) = t + 1 by ring] using Polynomial.X_add_C_ne_zero (1 : K)
      rw [show -((-1 - t) * 1 * t) = -(-1 - t) * t by ring]
      exact mul_ne_zero hne1 Polynomial.X_ne_zero
    have hden' := hev'.aeval_X_add_ne_zero (1 + MvPolynomial.X ⟨e 3, h03.symm⟩) P Q
      (by simp only [Q, map_add, map_one, MvPolynomial.rename_X]; ring)
      w (by simp [Q, w]; ring) hPw
    simpa [Q] using hden'
  have hC : 1 + u (e 0) - u (e 3) * u (e 5) ≠ 0 := by
    have hev := hv₁ (e 5)
    let Q : MvPolynomial (Fin (2 * n)) K :=
      1 + MvPolynomial.X (e 0) - MvPolynomial.X (e 3) * MvPolynomial.X (e 5)
    let P : MvPolynomial (Fin (2 * n)) K :=
      MvPolynomial.X (e 0) * MvPolynomial.X (e 1) * MvPolynomial.X (e 3) * MvPolynomial.X (e 5)
    have hev' : EvalAt u
        (algebraMap (MvPolynomial (Fin (2 * n)) K) (RatFun K (2 * n)) P /
          algebraMap (MvPolynomial (Fin (2 * n)) K) (RatFun K (2 * n)) Q)
        (v₁ (e 5)) := by
      convert hev using 1
      dsimp only [P, Q, e]; rw [c5]
      simp only [map_sub, map_add, map_mul, map_one, algebraMap_X_eq_rfX]
    let w : Fin (2 * n) → Polynomial K := fun k ↦
      if k = e 0 then t - 1 else if k = e 5 then t else 1
    have hPw : MvPolynomial.aeval w P ≠ 0 := by
      simp only [P, map_mul, MvPolynomial.aeval_X, w, h10, h15, h03.symm, h35, h05.symm, ↓reduceIte]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (Polynomial.X_sub_C_ne_zero 1)
        one_ne_zero) one_ne_zero) Polynomial.X_ne_zero
    have hden' := hev'.aeval_X_add_ne_zero
      (1 - MvPolynomial.X ⟨e 3, h03.symm⟩ * MvPolynomial.X ⟨e 5, h05.symm⟩) P Q
      (by simp only [Q, map_sub, map_one, map_mul, MvPolynomial.rename_X]; ring)
      w (by simp [Q, w, h03.symm, h35]) hPw
    simpa [Q] using hden'
  have hB : 1 + u (e 0) + u (e 5) ≠ 0 := by
    have hev := hv₂ (e 3)
    let Q : MvPolynomial (Fin (2 * n)) K := 1 + MvPolynomial.X (e 0) + MvPolynomial.X (e 5)
    let P : MvPolynomial (Fin (2 * n)) K :=
      -(1 + MvPolynomial.X (e 0) - MvPolynomial.X (e 3) * MvPolynomial.X (e 5))
    have hev' : EvalAt u
        (algebraMap (MvPolynomial (Fin (2 * n)) K) (RatFun K (2 * n)) P /
          algebraMap (MvPolynomial (Fin (2 * n)) K) (RatFun K (2 * n)) Q)
        (v₂ (e 3)) := by
      convert hev using 1
      dsimp only [P, Q, e]; rw [d3]
      simp only [map_neg, map_sub, map_add, map_mul, map_one, algebraMap_X_eq_rfX]
    let w : Fin (2 * n) → Polynomial K := fun k ↦
      if k = e 0 then -1 - t else if k = e 3 then t else if k = e 5 then t else 1
    have hPw : MvPolynomial.aeval w P ≠ 0 := by
      have hval : MvPolynomial.aeval w P = t * (t + 1) := by
        simp [P, w]; ring
      rw [hval]
      exact mul_ne_zero Polynomial.X_ne_zero (Polynomial.X_add_C_ne_zero 1)
    have hden' := hev'.aeval_X_add_ne_zero (1 + MvPolynomial.X ⟨e 5, h05.symm⟩) P Q
      (by simp only [Q, map_add, map_one, MvPolynomial.rename_X]; ring)
      w (by simp [Q, w, h05.symm, h35.symm]; ring) hPw
    simpa [Q] using hden'
  exact ⟨hu0, hu3, hu5, hA, hB, hC⟩

/-- Necessary and sufficient characterization of `Lemma 4.1(a)`:
whenever `opT K n i * opS K n j * opS K n i` and `opS K n j * opS K n i * opT K n j` specialize at
`u` to `v₁` and `v₂`, all six active denominators are nonzero and
`v₁ ≠ v₂ ↔ u (e 0) ≠ -1 ∧ u (e 3) ≠ -1 ∧ u (e 5) ≠ -1`. -/
theorem lemma_four_one_a_iff {K L : Type*} [Field K] [Field L] [Algebra K L] {n : ℕ}
    {i j : Fin (n - 1)} (hij : i.1 + 1 = j.1) {u v₁ v₂ : Fin (2 * n) → L}
    (hv₁ : MapsPoint (opT K n i * opS K n j * opS K n i) u v₁)
    (hv₂ : MapsPoint (opS K n j * opS K n i * opT K n j) u v₂) :
    let e := blockSixEmb hij
    v₁ ≠ v₂ ↔ u (e 0) ≠ -1 ∧ u (e 3) ≠ -1 ∧ u (e 5) ≠ -1 := by
  intro e
  rcases lemma_four_one_a_denoms hij hv₁ hv₂ with ⟨hu0, hu3, hu5, hA, hB, hC⟩
  have heq₁ := hv₁.unique (mapsPoint_opT_opS_opS_a hij hu0 hu3 hu5 hA hC)
  have heq₂ := hv₂.unique (mapsPoint_opS_opS_opT_a hij hu0 hu3 hu5 hB hC)
  have hprod_iff : (1 + u (e 0) + u (e 3)) * (1 + u (e 0) + u (e 5)) =
      u (e 0) * (1 + u (e 0) - u (e 3) * u (e 5)) ↔
      u (e 0) = -1 ∨ u (e 3) = -1 ∨ u (e 5) = -1 := by
    have hfac : (1 + u (e 0) + u (e 3)) * (1 + u (e 0) + u (e 5)) -
        u (e 0) * (1 + u (e 0) - u (e 3) * u (e 5)) =
        (u (e 0) + 1) * (u (e 3) + 1) * (u (e 5) + 1) := by ring
    rw [← sub_eq_zero, hfac, mul_eq_zero, mul_eq_zero, add_eq_zero_iff_eq_neg,
      add_eq_zero_iff_eq_neg, add_eq_zero_iff_eq_neg, or_assoc]
  have heq_iff : v₁ = v₂ ↔ u (e 0) = -1 ∨ u (e 3) = -1 ∨ u (e 5) = -1 := by
    constructor
    · intro h12
      have hc3 := congr_fun h12 (e 3)
      rw [heq₁, heq₂] at hc3
      have he30 : e 3 ≠ e 0 := fun h ↦ absurd (e.injective h) (by decide)
      have he31 : e 3 ≠ e 1 := fun h ↦ absurd (e.injective h) (by decide)
      have he32 : e 3 ≠ e 2 := fun h ↦ absurd (e.injective h) (by decide)
      dsimp only [e] at he30 he31 he32 hc3
      simp only [he30, he31, he32, ↓reduceIte] at hc3
      have hcross : (1 + u (e 0) + u (e 3)) * (1 + u (e 0) + u (e 5)) =
          u (e 0) * (1 + u (e 0) - u (e 3) * u (e 5)) := by
        dsimp only [e] at ⊢
        have hu0' : u (blockSixEmb hij 0) ≠ 0 := hu0
        have hB' : 1 + u (blockSixEmb hij 0) + u (blockSixEmb hij 5) ≠ 0 := hB
        have hmul := congrArg (fun x ↦ -(x * (u (blockSixEmb hij 0) *
          (1 + u (blockSixEmb hij 0) + u (blockSixEmb hij 5))))) hc3
        field_simp [hu0', hB'] at hmul
        linear_combination hmul
      exact hprod_iff.mp hcross
    · intro hneg
      have hcross := hprod_iff.mpr hneg
      rw [heq₁, heq₂]; ext k
      have hu0' : u (e 0) ≠ 0 := hu0
      have hA' : 1 + u (e 0) + u (e 3) ≠ 0 := hA
      have hB' : 1 + u (e 0) + u (e 5) ≠ 0 := hB
      have hC' : 1 + u (e 0) - u (e 3) * u (e 5) ≠ 0 := hC
      suffices ∀ a b c : L, a ≠ 0 → b ≠ 0 → c ≠ 0 →
          a = 1 + u (e 0) + u (e 3) → b = 1 + u (e 0) + u (e 5) →
          c = 1 + u (e 0) - u (e 3) * u (e 5) →
          a * b = u (e 0) * c →
          (if k = e 0 then -(a * u (e 4) * u (e 5)) / c
          else if k = e 1 then -c / a
          else if k = e 2 then -(u (e 0) * u (e 2) * u (e 3)) / a
          else if k = e 3 then -a / u (e 0)
          else if k = e 4 then c / (u (e 3) * u (e 5))
          else if k = e 5 then u (e 0) * u (e 1) * u (e 3) * u (e 5) / c
          else u k) =
          (if k = e 0 then -(u (e 0) * u (e 4) * u (e 5)) / b
          else if k = e 1 then -b / u (e 0)
          else if k = e 2 then -(b * u (e 2) * u (e 3)) / c
          else if k = e 3 then -c / b
          else if k = e 4 then c / (u (e 3) * u (e 5))
          else if k = e 5 then u (e 0) * u (e 1) * u (e 3) * u (e 5) / c
          else u k) by
        dsimp only [e] at this ⊢
        exact this _ _ _ hA' hB' hC' rfl rfl rfl hcross
      intro a b c ha hb hc _ _ _ habc
      by_cases h0 : k = e 0
      · subst h0; simp only [↓reduceIte]; field_simp [hb, hc]
        linear_combination -u (e 4) * u (e 5) * habc
      by_cases h1 : k = e 1
      · subst h1; simp only [h0, ↓reduceIte]; field_simp [ha, hu0']; linear_combination habc
      by_cases h2 : k = e 2
      · subst h2; simp only [h0, h1, ↓reduceIte]; field_simp [ha, hc]
        linear_combination u (e 2) * u (e 3) * habc
      by_cases h3 : k = e 3
      · subst h3; simp only [h0, h1, h2, ↓reduceIte]
        field_simp [hu0', hb]; linear_combination -habc
      by_cases h4 : k = e 4
      · subst h4; simp only [h0, h1, h2, h3, ↓reduceIte]
      by_cases h5 : k = e 5
      · subst h5; simp only [h0, h1, h2, h3, h4, ↓reduceIte]
      · simp only [h0, h1, h2, h3, h4, h5, ↓reduceIte]
  rw [ne_eq, heq_iff]; tauto

/-- Explicit coincidence formulas for the three boundary cases $u(2i) = -1$, $u(2i+3) = -1$, and
$u(2i+5) = -1$ in `Lemma 4.1(a)` (paper lines 587, 593, 600, repairing $z_2 \to z_1$). -/
theorem lemma_four_one_a_cases {K L : Type*} [Field K] [Field L] [Algebra K L] {n : ℕ}
    {i j : Fin (n - 1)} (hij : i.1 + 1 = j.1) {u : Fin (2 * n) → L} :
    let e := blockSixEmb hij
    let z := fun a : Fin 6 ↦ u (e a)
    (z 0 = -1 → z 3 ≠ 0 → z 5 ≠ 0 →
      MapsPoint (opT K n i * opS K n j * opS K n i) u (fun k ↦
        if k = e 0 then z 4 else if k = e 1 then z 5 else if k = e 2 then z 2
        else if k = e 3 then z 3 else if k = e 4 then -1 else if k = e 5 then z 1 else u k) ∧
      MapsPoint (opS K n j * opS K n i * opT K n j) u (fun k ↦
        if k = e 0 then z 4 else if k = e 1 then z 5 else if k = e 2 then z 2
        else if k = e 3 then z 3 else if k = e 4 then -1 else if k = e 5 then z 1 else u k)) ∧
    (z 3 = -1 → z 0 ≠ 0 → z 5 ≠ 0 → 1 + z 0 + z 5 ≠ 0 →
      MapsPoint (opT K n i * opS K n j * opS K n i) u (fun k ↦
        if k = e 0 then -(z 0 * z 4 * z 5) / (1 + z 0 + z 5)
        else if k = e 1 then -(1 + z 0 + z 5) / z 0 else if k = e 2 then z 2
        else if k = e 3 then -1 else if k = e 4 then -(1 + z 0 + z 5) / z 5
        else if k = e 5 then -(z 0 * z 1 * z 5) / (1 + z 0 + z 5) else u k) ∧
      MapsPoint (opS K n j * opS K n i * opT K n j) u (fun k ↦
        if k = e 0 then -(z 0 * z 4 * z 5) / (1 + z 0 + z 5)
        else if k = e 1 then -(1 + z 0 + z 5) / z 0 else if k = e 2 then z 2
        else if k = e 3 then -1 else if k = e 4 then -(1 + z 0 + z 5) / z 5
        else if k = e 5 then -(z 0 * z 1 * z 5) / (1 + z 0 + z 5) else u k)) ∧
    (z 5 = -1 → z 0 ≠ 0 → z 3 ≠ 0 → 1 + z 0 + z 3 ≠ 0 →
      MapsPoint (opT K n i * opS K n j * opS K n i) u (fun k ↦
        if k = e 0 then z 4 else if k = e 1 then -1
        else if k = e 2 then -(z 0 * z 2 * z 3) / (1 + z 0 + z 3)
        else if k = e 3 then -(1 + z 0 + z 3) / z 0 else if k = e 4 then -(1 + z 0 + z 3) / z 3
        else if k = e 5 then -(z 0 * z 1 * z 3) / (1 + z 0 + z 3) else u k) ∧
      MapsPoint (opS K n j * opS K n i * opT K n j) u (fun k ↦
        if k = e 0 then z 4 else if k = e 1 then -1
        else if k = e 2 then -(z 0 * z 2 * z 3) / (1 + z 0 + z 3)
        else if k = e 3 then -(1 + z 0 + z 3) / z 0 else if k = e 4 then -(1 + z 0 + z 3) / z 3
        else if k = e 5 then -(z 0 * z 1 * z 3) / (1 + z 0 + z 3) else u k)) := by
  intro e z
  refine ⟨fun h0 hz3 hz5 ↦ ?_, fun h3 hz0 hz5 hB ↦ ?_, fun h5 hz0 hz3 hA ↦ ?_⟩
  · have h0' : u (blockSixEmb hij 0) = -1 := h0
    have hz3' : u (blockSixEmb hij 3) ≠ 0 := hz3
    have hz5' : u (blockSixEmb hij 5) ≠ 0 := hz5
    have hz0 : z 0 ≠ 0 := by rw [h0]; exact neg_ne_zero.mpr one_ne_zero
    have hA : 1 + z 0 + z 3 ≠ 0 := by rw [h0]; simpa using hz3
    have hB : 1 + z 0 + z 5 ≠ 0 := by rw [h0]; simpa using hz5
    have hC : 1 + z 0 - z 3 * z 5 ≠ 0 := by
      rw [show 1 + z 0 - z 3 * z 5 = -(z 3 * z 5) by rw [h0]; ring]
      exact neg_ne_zero.mpr (mul_ne_zero hz3 hz5)
    refine ⟨?_, ?_⟩
    · convert mapsPoint_opT_opS_opS_a hij hz0 hz3 hz5 hA hC using 1
      ext k; dsimp only [z, e]; split_ifs <;> (try rfl) <;>
        (rw [h0']; field_simp [hz3', hz5']; ring)
    · convert mapsPoint_opS_opS_opT_a hij hz0 hz3 hz5 hB hC using 1
      ext k; dsimp only [z, e]; split_ifs <;> (try rfl) <;>
        (rw [h0']; field_simp [hz3', hz5']; ring)
  · have h3' : u (blockSixEmb hij 3) = -1 := h3
    have hz0' : u (blockSixEmb hij 0) ≠ 0 := hz0
    have hz5' : u (blockSixEmb hij 5) ≠ 0 := hz5
    have hB' : 1 + u (blockSixEmb hij 0) + u (blockSixEmb hij 5) ≠ 0 := hB
    have hz3 : z 3 ≠ 0 := by rw [h3]; exact neg_ne_zero.mpr one_ne_zero
    have hA : 1 + z 0 + z 3 ≠ 0 := by rw [h3]; simpa using hz0
    have hC : 1 + z 0 - z 3 * z 5 ≠ 0 := by
      rwa [show 1 + z 0 - z 3 * z 5 = 1 + z 0 + z 5 by rw [h3]; ring]
    refine ⟨?_, ?_⟩
    · convert mapsPoint_opT_opS_opS_a hij hz0 hz3 hz5 hA hC using 1
      ext k; dsimp only [z, e]; split_ifs <;> (try rfl) <;>
        (rw [h3']; field_simp [hz0', hz5', hB']; ring)
    · convert mapsPoint_opS_opS_opT_a hij hz0 hz3 hz5 hB hC using 1
      ext k; dsimp only [z, e]; split_ifs <;> (try rfl) <;>
        (rw [h3']; field_simp [hz0', hz5', hB']; ring)
  · have h5' : u (blockSixEmb hij 5) = -1 := h5
    have hz0' : u (blockSixEmb hij 0) ≠ 0 := hz0
    have hz3' : u (blockSixEmb hij 3) ≠ 0 := hz3
    have hA' : 1 + u (blockSixEmb hij 0) + u (blockSixEmb hij 3) ≠ 0 := hA
    have hz5 : z 5 ≠ 0 := by rw [h5]; exact neg_ne_zero.mpr one_ne_zero
    have hB : 1 + z 0 + z 5 ≠ 0 := by rw [h5]; simpa using hz0
    have hC : 1 + z 0 - z 3 * z 5 ≠ 0 := by
      rwa [show 1 + z 0 - z 3 * z 5 = 1 + z 0 + z 3 by rw [h5]; ring]
    refine ⟨?_, ?_⟩
    · convert mapsPoint_opT_opS_opS_a hij hz0 hz3 hz5 hA hC using 1
      ext k; dsimp only [z, e]; split_ifs <;> (try rfl) <;>
        (rw [h5']; field_simp [hz0', hz3', hA']; ring)
    · convert mapsPoint_opS_opS_opT_a hij hz0 hz3 hz5 hB hC using 1
      ext k; dsimp only [z, e]; split_ifs <;> (try rfl) <;>
        (rw [h5']; field_simp [hz0', hz3', hA']; ring)

/-- Theorem 4.1(a) (`arXiv:2408.12684v1`, line 659) over an arbitrary field `K`:
$T_i S_{i+1} S_i \neq S_{i+1} S_i T_{i+1}$ in `BirationalOp K (2 * n)` when `i.1 + 1 = j.1`. -/
theorem opT_opS_opS_ne_a (K : Type*) [Field K] {n : ℕ} {i j : Fin (n - 1)}
    (hij : i.1 + 1 = j.1) :
    opT K n i * opS K n j * opS K n i ≠ opS K n j * opS K n i * opT K n j := by
  intro heq
  let e := blockSixEmb hij
  have hc3 := congrArg (fun Φ : BirationalOp K (2 * n) ↦ Φ.coord (e 3)) heq
  rcases opT_opS_opS_a_coord K hij with ⟨_, _, _, l3, _, _, _⟩
  rcases opS_opS_opT_a_coord K hij with ⟨_, _, _, r3, _, _, _⟩
  dsimp only [e] at hc3
  rw [l3, r3] at hc3; dsimp only at hc3
  have hz0 : rfX K (2 * n) (e 0) ≠ 0 := rfX_ne_zero K (2 * n) (e 0)
  have hB : 1 + rfX K (2 * n) (e 0) + rfX K (2 * n) (e 5) ≠ 0 :=
    (rfX_denom_ne_zero K (e 0) (e 5) (e 0)).1
  have hprod : (rfX K (2 * n) (e 0) + 1) * (rfX K (2 * n) (e 3) + 1) *
      (rfX K (2 * n) (e 5) + 1) = 0 := by
    dsimp only [e] at hz0 hB ⊢
    have hmul := congrArg (fun x ↦ -(x * (rfX K (2 * n) (blockSixEmb hij 0) *
        (1 + rfX K (2 * n) (blockSixEmb hij 0) + rfX K (2 * n) (blockSixEmb hij 5))))) hc3
    field_simp [hz0, hB] at hmul
    linear_combination hmul
  exact mul_ne_zero (mul_ne_zero (rfX_add_one_ne_zero K (e 0)) (rfX_add_one_ne_zero K (e 3)))
    (rfX_add_one_ne_zero K (e 5)) hprod

/-- Theorem 4.1(a) inside `ThetaGroup K n` over an arbitrary field `K`. -/
theorem theta_opT_opS_opS_ne_a (K : Type*) [Field K] {n : ℕ} {i j : Fin (n - 1)}
    (hij : i.1 + 1 = j.1) :
    (⟨opT K n i * opS K n j * opS K n i,
        Subgroup.mul_mem _ (Subgroup.mul_mem _ (opT_mem_thetaGroup K n i)
          (opS_mem_thetaGroup K n j)) (opS_mem_thetaGroup K n i)⟩ : ThetaGroup K n) ≠
      ⟨opS K n j * opS K n i * opT K n j,
        Subgroup.mul_mem _ (Subgroup.mul_mem _ (opS_mem_thetaGroup K n j)
          (opS_mem_thetaGroup K n i)) (opT_mem_thetaGroup K n j)⟩ :=
  fun h ↦ opT_opS_opS_ne_a K hij (congrArg Subtype.val h)

/-- The first forbidden relation (`\label{rel8}`: $\rho_i \sigma_{i+1} \sigma_i =
\sigma_{i+1} \sigma_i \rho_{i+1}$) does not hold in `Braid.VirtualBraidGroup n` when
`i.1 + 1 = j.1`. -/
theorem vb_forbidden_rel8_ne {n : ℕ} {i j : Fin (n - 1)} (hij : i.1 + 1 = j.1) :
    Braid.VirtualBraidGroup.rho i * Braid.VirtualBraidGroup.sigma j *
        Braid.VirtualBraidGroup.sigma i ≠
      Braid.VirtualBraidGroup.sigma j * Braid.VirtualBraidGroup.sigma i *
        Braid.VirtualBraidGroup.rho j := by
  intro heq
  have hrep := congrArg (vbRepHom ℚ n) heq
  simp only [map_mul, vbRepHom_rho, vbRepHom_sigma] at hrep
  exact opT_opS_opS_ne_a ℚ hij hrep

end ForbiddenRelationA

end Papers.arxiv_2408_12684
