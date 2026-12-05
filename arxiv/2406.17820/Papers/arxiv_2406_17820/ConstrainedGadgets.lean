module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leyou Xu, Bo Zhou, "Spectral conditions
   implying the existence of doubly chorded cycles without or with constraints",
   arXiv:2406.17820, https://arxiv.org/abs/2406.17820. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_17820.ConstrainedPrelim
public import Papers.arxiv_2406_17820.CoalescenceSpectrum
public import PaperLib.LinearAlgebra.Matrix.EquitablePartition

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4 Spectral Comparison Gadgets (`K_{2,3}+e`, `H^+_{n,r}`, `F_0`, `F_2`, `H_{321}`)

This module constructs the finite and parametric comparison gadgets used in Cases 2(a), 2(c), and
3.2.1 of the proof of Theorem 1.2 in Xu and Zhou (`arXiv:2406.17820`),
establishes their exact adjacency characteristic polynomials and vertex-deleted characteristic
polynomials via `Matrix.charpoly_shiftedBlockEquitableMatrix`, and proves both standalone spectral
radius upper bounds and coalescence replacement inequalities.

## Main declarations

* **Case 2(a) gadgets (`K_{2,3}+e` and `H^+_{n,r}`)**: `graphK23PlusEdge`,
  `adjSpectralRadius_graphK23PlusEdge_lt_three`, `adjSpectralRadius_graphK23PlusEdge_lt_graphF1`,
  `adjSpectralRadius_graphK23PlusEdge_lt_dcc1SpectralBound_five`, `graphHPlus`,
  `card_graphHPlus_vertex`, `connected_graphHPlus`, `not_hasDCC1_graphHPlus`, and
  `adjSpectralRadius_graphHPlus_lt_graphK3`.
* **`K_{1,1,n-2}` characteristic polynomials**: `charpoly_graphK11`,
  `charpoly_graphK11_induce_ne`.
* **Case 2(c) gadget `F_0(y)` (`y = 1, 2`)**: `graphF0`, `charpoly_graphF0`,
  `charpoly_graphF0_induce_ne`, `adjSpectralRadius_graphF0_lt_graphK11`, and
  `adjSpectralRadius_coalesce_graphF0_lt_graphK11`.
* **Case 3.2.1 gadget `F_2(k)` (`k = 1, 2, 3`)**: `graphF2`, `charpoly_graphF2`,
  `charpoly_graphF2_induce_ne`, `adjSpectralRadius_graphF2_lt_graphK11`, and
  `adjSpectralRadius_coalesce_graphF2_lt_graphK11`.
* **Case 3.2.1 `(1, 2)` gadget `graphH321`**: `graphH321`, `charpoly_graphH321`,
  `charpoly_graphH321_induce_ne`, `adjSpectralRadius_graphH321_lt_graphK11`, and
  `adjSpectralRadius_coalesce_graphH321_lt_graphK11`.
* **Case 2(c) `(X_0' = \emptyset, |Y_1| = 2)` gadget `graphH2c`**: `graphH2c`,
  `charpoly_graphH2c`, `charpoly_graphH2c_induce_ne`, `adjSpectralRadius_graphH2c_lt_graphK11`,
  and `adjSpectralRadius_coalesce_graphH2c_lt_graphK11`.

## Source correspondence

* Section 4, Case 2(a) (`main.tex:839`), Case 2(c) (`main.tex:854–886`), and Case 3.2.1
  (`main.tex:1016–1065`) of `arXiv:2406.17820`.
-/

public section

namespace Papers.arxiv_2406_17820

open SimpleGraph Polynomial
open scoped Matrix

/-! ### 1. Private Block-Partition, Determinant, and Triangle-Lower-Bound Helpers -/

private lemma adjSpectralRadius_congr_graph {V : Type*} [Fintype V] {G₁ G₂ : SimpleGraph V}
    [d₁ : DecidableRel G₁.Adj] [d₂ : DecidableRel G₂.Adj] (h : G₁ = G₂) :
    G₁.adjSpectralRadius = G₂.adjSpectralRadius := by
  cases h; exact SimpleGraph.adjSpectralRadius_congr d₁ d₂

private lemma fin3_ne :
    (0 : Fin 3) ≠ 1 ∧ (0 : Fin 3) ≠ 2 ∧ (1 : Fin 3) ≠ 0 ∧ (1 : Fin 3) ≠ 2 ∧
    (2 : Fin 3) ≠ 0 ∧ (2 : Fin 3) ≠ 1 := by decide

private lemma fin4_ne :
    (0 : Fin 4) ≠ 1 ∧ (0 : Fin 4) ≠ 2 ∧ (0 : Fin 4) ≠ 3 ∧ (1 : Fin 4) ≠ 0 ∧
    (1 : Fin 4) ≠ 2 ∧ (1 : Fin 4) ≠ 3 ∧ (2 : Fin 4) ≠ 0 ∧ (2 : Fin 4) ≠ 1 ∧
    (2 : Fin 4) ≠ 3 ∧ (3 : Fin 4) ≠ 0 ∧ (3 : Fin 4) ≠ 1 ∧ (3 : Fin 4) ≠ 2 := by decide

private lemma fin5_ne :
    (0 : Fin 5) ≠ 1 ∧ (0 : Fin 5) ≠ 2 ∧ (0 : Fin 5) ≠ 3 ∧ (0 : Fin 5) ≠ 4 ∧
    (1 : Fin 5) ≠ 0 ∧ (1 : Fin 5) ≠ 2 ∧ (1 : Fin 5) ≠ 3 ∧ (1 : Fin 5) ≠ 4 ∧
    (2 : Fin 5) ≠ 0 ∧ (2 : Fin 5) ≠ 1 ∧ (2 : Fin 5) ≠ 3 ∧ (2 : Fin 5) ≠ 4 ∧
    (3 : Fin 5) ≠ 0 ∧ (3 : Fin 5) ≠ 1 ∧ (3 : Fin 5) ≠ 2 ∧ (3 : Fin 5) ≠ 4 ∧
    (4 : Fin 5) ≠ 0 ∧ (4 : Fin 5) ≠ 1 ∧ (4 : Fin 5) ≠ 2 ∧ (4 : Fin 5) ≠ 3 := by decide

private lemma charpoly_fin_three_eq (M : Matrix (Fin 3) (Fin 3) ℝ) :
    M.charpoly =
      (X - C (M 0 0)) * ((X - C (M 1 1)) * (X - C (M 2 2)) - C (M 1 2) * C (M 2 1)) -
      C (M 0 1) * (C (M 1 0) * (X - C (M 2 2)) + C (M 1 2) * C (M 2 0)) -
      C (M 0 2) * (C (M 1 0) * C (M 2 1) + (X - C (M 1 1)) * C (M 2 0)) := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp only [Matrix.charmatrix, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
    RingHom.mapMatrix_apply, Matrix.map_apply, Fin.isValue, ↓reduceIte, fin3_ne, zero_sub]
  ring

private lemma det_fin_four (A : Matrix (Fin 4) (Fin 4) ℝ[X]) :
    A.det =
      A 0 0 * (A.submatrix Fin.succ (0 : Fin 4).succAbove).det -
      A 0 1 * (A.submatrix Fin.succ (1 : Fin 4).succAbove).det +
      A 0 2 * (A.submatrix Fin.succ (2 : Fin 4).succAbove).det -
      A 0 3 * (A.submatrix Fin.succ (3 : Fin 4).succAbove).det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, neg_mul, Fin.val_two,
    even_two.neg_one_pow, show (3 : Fin 4).1 = 3 from rfl,
    show (-1 : ℝ[X]) ^ (3 : ℕ) = -1 by norm_num]
  ring

private lemma charpoly_fin_four_eq (M : Matrix (Fin 4) (Fin 4) ℝ) :
    let e (i j : Fin 4) : ℝ[X] := if i = j then X - C (M i j) else -C (M i j)
    let d3 (r₀ r₁ r₂ c₀ c₁ c₂ : Fin 4) : ℝ[X] :=
      e r₀ c₀ * (e r₁ c₁ * e r₂ c₂ - e r₁ c₂ * e r₂ c₁) -
      e r₀ c₁ * (e r₁ c₀ * e r₂ c₂ - e r₁ c₂ * e r₂ c₀) +
      e r₀ c₂ * (e r₁ c₀ * e r₂ c₁ - e r₁ c₁ * e r₂ c₀)
    M.charpoly =
      e 0 0 * d3 1 2 3 1 2 3 - e 0 1 * d3 1 2 3 0 2 3 +
      e 0 2 * d3 1 2 3 0 1 3 - e 0 3 * d3 1 2 3 0 1 2 := by
  intro e d3
  have he : ∀ i j : Fin 4, M.charmatrix i j = e i j := fun i j ↦ by
    by_cases h : i = j
    · subst h; simp [Matrix.charmatrix, e]
    · simp [Matrix.charmatrix, e, h]
  rw [Matrix.charpoly, det_fin_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, show Fin.succ (2 : Fin 3) = 3 from rfl, Fin.succAbove_zero,
    show (1 : Fin 4).succAbove 0 = 0 from rfl, show (1 : Fin 4).succAbove 1 = 2 from rfl,
    show (1 : Fin 4).succAbove 2 = 3 from rfl, show (2 : Fin 4).succAbove 0 = 0 from rfl,
    show (2 : Fin 4).succAbove 1 = 1 from rfl, show (2 : Fin 4).succAbove 2 = 3 from rfl,
    show (3 : Fin 4).succAbove 0 = 0 from rfl, show (3 : Fin 4).succAbove 1 = 1 from rfl,
    show (3 : Fin 4).succAbove 2 = 2 from rfl, he]
  dsimp only [d3]
  ring

private lemma det_fin_five (A : Matrix (Fin 5) (Fin 5) ℝ[X]) :
    A.det =
      A 0 0 * (A.submatrix Fin.succ (0 : Fin 5).succAbove).det -
      A 0 1 * (A.submatrix Fin.succ (1 : Fin 5).succAbove).det +
      A 0 2 * (A.submatrix Fin.succ (2 : Fin 5).succAbove).det -
      A 0 3 * (A.submatrix Fin.succ (3 : Fin 5).succAbove).det +
      A 0 4 * (A.submatrix Fin.succ (4 : Fin 5).succAbove).det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_five]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, neg_mul, Fin.val_two,
    even_two.neg_one_pow, show (3 : Fin 5).1 = 3 from rfl, show (4 : Fin 5).1 = 4 from rfl,
    show (-1 : ℝ[X]) ^ (3 : ℕ) = -1 by norm_num, show (-1 : ℝ[X]) ^ (4 : ℕ) = 1 by norm_num]
  ring

private lemma charpoly_fin_five_eq (M : Matrix (Fin 5) (Fin 5) ℝ) :
    let e (i j : Fin 5) : ℝ[X] := if i = j then X - C (M i j) else -C (M i j)
    let d3 (r₀ r₁ r₂ c₀ c₁ c₂ : Fin 5) : ℝ[X] :=
      e r₀ c₀ * (e r₁ c₁ * e r₂ c₂ - e r₁ c₂ * e r₂ c₁) -
      e r₀ c₁ * (e r₁ c₀ * e r₂ c₂ - e r₁ c₂ * e r₂ c₀) +
      e r₀ c₂ * (e r₁ c₀ * e r₂ c₁ - e r₁ c₁ * e r₂ c₀)
    let d4 (c₀ c₁ c₂ c₃ : Fin 5) : ℝ[X] :=
      e 1 c₀ * d3 2 3 4 c₁ c₂ c₃ - e 1 c₁ * d3 2 3 4 c₀ c₂ c₃ +
      e 1 c₂ * d3 2 3 4 c₀ c₁ c₃ - e 1 c₃ * d3 2 3 4 c₀ c₁ c₂
    M.charpoly =
      e 0 0 * d4 1 2 3 4 - e 0 1 * d4 0 2 3 4 +
      e 0 2 * d4 0 1 3 4 - e 0 3 * d4 0 1 2 4 + e 0 4 * d4 0 1 2 3 := by
  intro e d3 d4
  have he : ∀ i j : Fin 5, M.charmatrix i j = e i j := fun i j ↦ by
    by_cases h : i = j
    · subst h; simp [Matrix.charmatrix, e]
    · simp [Matrix.charmatrix, e, h]
  rw [Matrix.charpoly, det_fin_five]
  simp only [det_fin_four, Matrix.det_fin_three, Matrix.submatrix_apply,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, show Fin.succ (2 : Fin 3) = 3 from rfl,
    show Fin.succ (2 : Fin 4) = 3 from rfl, show Fin.succ (3 : Fin 4) = 4 from rfl,
    Fin.succAbove_zero,
    show (1 : Fin 4).succAbove 0 = 0 from rfl, show (1 : Fin 4).succAbove 1 = 2 from rfl,
    show (1 : Fin 4).succAbove 2 = 3 from rfl, show (2 : Fin 4).succAbove 0 = 0 from rfl,
    show (2 : Fin 4).succAbove 1 = 1 from rfl, show (2 : Fin 4).succAbove 2 = 3 from rfl,
    show (3 : Fin 4).succAbove 0 = 0 from rfl, show (3 : Fin 4).succAbove 1 = 1 from rfl,
    show (3 : Fin 4).succAbove 2 = 2 from rfl,
    show (1 : Fin 5).succAbove 0 = 0 from rfl, show (1 : Fin 5).succAbove 1 = 2 from rfl,
    show (1 : Fin 5).succAbove 2 = 3 from rfl, show (1 : Fin 5).succAbove 3 = 4 from rfl,
    show (2 : Fin 5).succAbove 0 = 0 from rfl, show (2 : Fin 5).succAbove 1 = 1 from rfl,
    show (2 : Fin 5).succAbove 2 = 3 from rfl, show (2 : Fin 5).succAbove 3 = 4 from rfl,
    show (3 : Fin 5).succAbove 0 = 0 from rfl, show (3 : Fin 5).succAbove 1 = 1 from rfl,
    show (3 : Fin 5).succAbove 2 = 2 from rfl, show (3 : Fin 5).succAbove 3 = 4 from rfl,
    show (4 : Fin 5).succAbove 0 = 0 from rfl, show (4 : Fin 5).succAbove 1 = 1 from rfl,
    show (4 : Fin 5).succAbove 2 = 2 from rfl, show (4 : Fin 5).succAbove 3 = 3 from rfl, he]
  dsimp only [d4, d3]
  ring

private lemma eval_deriv_cubic (a b c d x : ℝ) :
    (X ^ 3 + C a * X ^ 2 + C b * X + C c + C d).derivative.eval x =
      3 * x ^ 2 + 2 * a * x + b := by
  simp only [derivative_add, derivative_mul, derivative_X_pow, derivative_X, derivative_C,
    mul_one, zero_mul, zero_add, add_zero, eval_add, eval_mul, eval_pow, eval_X, eval_C,
    Nat.cast_ofNat]
  ring

private lemma eval_deriv_quartic (a b c d e x : ℝ) :
    (X ^ 4 + C a * X ^ 3 + C b * X ^ 2 + C c * X + C d + C e).derivative.eval x =
      4 * x ^ 3 + 3 * a * x ^ 2 + 2 * b * x + c := by
  simp only [derivative_add, derivative_mul, derivative_X_pow, derivative_X, derivative_C,
    mul_one, zero_mul, zero_add, add_zero, eval_add, eval_mul, eval_pow, eval_X, eval_C,
    Nat.cast_ofNat]
  ring

private lemma sum_filter_tri_card {r : ℕ} (k₀ : Fin r) (c₀ : Fin 3) (k : Fin r) :
    ((Finset.univ.filter fun c : Fin 3 ↦ k₀ = k ∧ ¬ c₀ = c).card : ℝ) =
      if k = k₀ then 2 else 0 := by
  by_cases hk : k = k₀
  · subst hk
    rw [Finset.card_filter, Nat.cast_sum, Fin.sum_univ_three]
    fin_cases c₀ <;> simp <;> norm_num
  · simp [hk, Ne.symm hk]

private noncomputable def induceSuccAboveIso {n : ℕ} (G : SimpleGraph (Fin (n + 1)))
    (v₀ : Fin (n + 1)) : G.induce {y : Fin (n + 1) | y ≠ v₀} ≃g G.comap v₀.succAbove :=
  ({ toEquiv := Equiv.ofBijective
       (fun i : Fin n ↦ (⟨v₀.succAbove i, v₀.succAbove_ne i⟩ : {y : Fin (n + 1) | y ≠ v₀}))
       ⟨fun _ _ h ↦ Fin.succAbove_right_injective (Subtype.ext_iff.mp h),
         fun ⟨_, hy⟩ ↦ let ⟨i, hi⟩ := Fin.exists_succAbove_eq hy; ⟨i, Subtype.ext hi⟩⟩
     map_rel_iff' := Iff.rfl } :
    G.comap v₀.succAbove ≃g G.induce {y : Fin (n + 1) | y ≠ v₀}).symm

private lemma charpoly_of_block_partition {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (H : SimpleGraph V) [DecidableRel H.Adj] (π : V → Fin k) (p : Fin k → ℕ) (hp : ∀ i, 1 ≤ p i)
    (hcard : ∀ i, (Finset.univ.filter (fun u : V ↦ π u = i)).card = p i)
    (c : Fin k → ℕ) (b : Fin k → Fin k → ℕ) (hc : ∀ i, c i = 0 ∨ c i = 1)
    (hb : ∀ i j, b i j = 0 ∨ b i j = 1)
    (cR : Fin k → ℝ) (bR : Matrix (Fin k) (Fin k) ℝ)
    (hcR : ∀ i, cR i = (c i : ℝ)) (hbR : ∀ i j, bR i j = (b i j : ℝ))
    (hadj : ∀ u v : V, u ≠ v →
      (H.Adj u v ↔ (if π u = π v then c (π u) = 1 else b (π u) (π v) = 1))) :
    (H.adjMatrix ℝ).charpoly =
      (Matrix.shiftedBlockEquitableQuotient p 0 cR bR).charpoly *
        ∏ i : Fin k, (X + C (cR i)) ^ (p i - 1) := by
  let efib : V ≃ Σ i : Fin k, {u : V // π u = i} :=
    ⟨fun u ↦ ⟨π u, ⟨u, rfl⟩⟩, fun ⟨_, u, _⟩ ↦ u, fun _ ↦ rfl, fun ⟨_, _, h⟩ ↦ by subst h; rfl⟩
  let e : V ≃ Σ i : Fin k, Fin (p i) := efib.trans (Equiv.sigmaCongrRight fun i ↦
    Fintype.equivOfCardEq ((Fintype.card_subtype _).trans
      ((hcard i).trans (Fintype.card_fin _).symm)))
  have hπ_symm : ∀ u : Σ i : Fin k, Fin (p i), π (e.symm u) = u.1 := fun u ↦ by
    have he : (e (e.symm u)).1 = π (e.symm u) := rfl
    simpa only [Equiv.apply_symm_apply] using he.symm
  have hmat : Matrix.reindex e e (H.adjMatrix ℝ) =
      Matrix.shiftedBlockEquitableMatrix p 0 cR bR := by
    ext u v
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, adjMatrix_apply,
      Matrix.shiftedBlockEquitableMatrix_apply, Pi.zero_apply]
    by_cases huv : u = v
    · subst huv; simp
    · have hiff := hadj (e.symm u) (e.symm v) (fun h ↦ huv (e.symm.injective h))
      rw [hπ_symm u, hπ_symm v] at hiff
      simp only [huv, ↓reduceIte]
      by_cases hfst : u.1 = v.1
      · simp only [hfst, ↓reduceIte] at hiff ⊢; rcases hc v.1 with h0 | h1 <;> simp [*]
      · simp only [hfst, ↓reduceIte] at hiff ⊢; rcases hb u.1 v.1 with h0 | h1 <;> simp [*]
  rw [← Matrix.charpoly_reindex e (H.adjMatrix ℝ), hmat,
    Matrix.charpoly_shiftedBlockEquitableMatrix p hp 0 cR bR]
  congr 1
  exact Finset.prod_congr rfl fun i _ ↦ by simp

private lemma two_lt_adjSpectralRadius_of_triangle {N : ℕ} (hN : 4 ≤ N)
    {H : SimpleGraph (Fin N)} [DecidableRel H.Adj] (hH : H.Connected)
    {a b c : Fin N} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h1 : H.Adj a b) (h2 : H.Adj a c) (h3 : H.Adj b c) :
    2 < H.adjSpectralRadius := by
  let S : Finset (Fin N) := {a, b, c}
  have hScard : S.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
  have hSlt : S.card < Fintype.card (Fin N) := by rw [hScard, Fintype.card_fin]; omega
  have hcl : H.IsClique (S : Set (Fin N)) := by
    intro x hx y hy hxy
    simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      first | exact absurd rfl hxy | exact h1 | exact h1.symm | exact h2 | exact h2.symm |
        exact h3 | exact h3.symm
  have hlt := hH.card_sub_one_lt_adjSpectralRadius_of_isClique
    ⟨a, Finset.mem_insert_self a _⟩ hSlt hcl
  rw [hScard] at hlt
  norm_num at hlt
  exact hlt

private lemma fin_mk_ne_zero {n m : ℕ} [NeZero n] (hm : m < n) (hm0 : 0 < m) :
    (⟨m, hm⟩ : Fin n) ≠ 0 := fun h ↦ by
  have hv := congrArg Fin.val h
  rw [Fin.val_zero] at hv
  dsimp at hv
  omega

private lemma two_lt_adjSpectralRadius_coalesce_of_triangle {V₀ : Type*} [Fintype V₀]
    [DecidableEq V₀] {G₀ : SimpleGraph V₀} [DecidableRel G₀.Adj] {u₀ : V₀}
    (hG₀ : G₀.Connected) (hdeg : 1 ≤ G₀.degree u₀) {N : ℕ} (hN : 5 ≤ N)
    {H : SimpleGraph (Fin N)} [DecidableRel H.Adj] (hH : H.Connected)
    {v₀ a b : Fin N} (ha0 : a ≠ v₀) (hb0 : b ≠ v₀) (hab : a ≠ b)
    (h0a : H.Adj v₀ a) (h0b : H.Adj v₀ b) (hab_adj : H.Adj a b) :
    2 < (coalesce G₀ H u₀ v₀).adjSpectralRadius := by
  classical
  have hconn : (coalesce G₀ H u₀ v₀).Connected :=
    (connected_coalesce_iff G₀ H u₀ v₀).mpr ⟨hG₀, hH⟩
  let a' : {y : Fin N // y ≠ v₀} := ⟨a, ha0⟩
  let b' : {y : Fin N // y ≠ v₀} := ⟨b, hb0⟩
  let S : Finset (V₀ ⊕ {y : Fin N // y ≠ v₀}) := {Sum.inl u₀, Sum.inr a', Sum.inr b'}
  have hS_card : S.card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp),
      Finset.card_pair (fun h ↦ hab (congrArg Subtype.val (Sum.inr.inj h)))]
  have hV₀_ge2 : 2 ≤ Fintype.card V₀ := by
    obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp
      (show 0 < (G₀.neighborFinset u₀).card by rw [card_neighborFinset_eq_degree]; omega)
    have hne : u₀ ≠ w₀ := ((G₀.mem_neighborFinset u₀ w₀).mp hw₀).ne
    exact Fintype.one_lt_card_iff.mpr ⟨u₀, w₀, hne⟩
  have hcard_tot : S.card < Fintype.card (V₀ ⊕ {y : Fin N // y ≠ v₀}) := by
    rw [hS_card, card_coalesce_vertex, Fintype.card_fin]
    omega
  have hcl : (coalesce G₀ H u₀ v₀).IsClique (S : Set (V₀ ⊕ {y : Fin N // y ≠ v₀})) := by
    intro x hx y hy hxy
    simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact absurd rfl hxy
    · exact (coalesce_adj_inl_inr G₀ H u₀ v₀).mpr ⟨rfl, h0a⟩
    · exact (coalesce_adj_inl_inr G₀ H u₀ v₀).mpr ⟨rfl, h0b⟩
    · exact (coalesce_adj_inr_inl G₀ H u₀ v₀).mpr ⟨rfl, h0a.symm⟩
    · exact absurd rfl hxy
    · exact (coalesce_adj_inr_inr G₀ H u₀ v₀).mpr hab_adj
    · exact (coalesce_adj_inr_inl G₀ H u₀ v₀).mpr ⟨rfl, h0b.symm⟩
    · exact (coalesce_adj_inr_inr G₀ H u₀ v₀).mpr hab_adj.symm
    · exact absurd rfl hxy
  have hlt := hconn.card_sub_one_lt_adjSpectralRadius_of_isClique
    ⟨Sum.inl u₀, Finset.mem_insert_self _ _⟩ hcard_tot hcl
  rw [hS_card] at hlt
  norm_num at hlt
  exact hlt

/-! ### 2. Case 2(a) Gadgets: `K_{2,3} + e` and `H^+_{n,r}` -/

/-- The 5-vertex graph $K_{2,3} + e$ on `Fin 5` (`{0} = u`, `{1, 2} = X_0^*`, `{3, 4} = Y_0`
with extra edge `3-4`). -/
def graphK23PlusEdge : SimpleGraph (Fin 5) where
  Adj a b :=
    (a = 0 ∧ (b = 1 ∨ b = 2)) ∨ (b = 0 ∧ (a = 1 ∨ a = 2)) ∨
    ((a = 1 ∨ a = 2) ∧ (b = 3 ∨ b = 4)) ∨ ((b = 1 ∨ b = 2) ∧ (a = 3 ∨ a = 4)) ∨
    (a = 3 ∧ b = 4) ∨ (a = 4 ∧ b = 3)
  symm := ⟨fun _ _ h ↦ by tauto⟩
  loopless := ⟨fun a h ↦ by rcases h with h | h | h | h | h | h <;> omega⟩

/-- Definitional unfolding of `graphK23PlusEdge`. -/
lemma graphK23PlusEdge_def :
    graphK23PlusEdge.Adj = fun a b : Fin 5 ↦
      (a = 0 ∧ (b = 1 ∨ b = 2)) ∨ (b = 0 ∧ (a = 1 ∨ a = 2)) ∨
      ((a = 1 ∨ a = 2) ∧ (b = 3 ∨ b = 4)) ∨ ((b = 1 ∨ b = 2) ∧ (a = 3 ∨ a = 4)) ∨
      (a = 3 ∧ b = 4) ∨ (a = 4 ∧ b = 3) := by rfl

/-- Adjacency characterization for `graphK23PlusEdge`. -/
@[simp, grind =]
lemma graphK23PlusEdge_adj (a b : Fin 5) :
    graphK23PlusEdge.Adj a b ↔
      (a = 0 ∧ (b = 1 ∨ b = 2)) ∨ (b = 0 ∧ (a = 1 ∨ a = 2)) ∨
      ((a = 1 ∨ a = 2) ∧ (b = 3 ∨ b = 4)) ∨ ((b = 1 ∨ b = 2) ∧ (a = 3 ∨ a = 4)) ∨
      (a = 3 ∧ b = 4) ∨ (a = 4 ∧ b = 3) := by
  rw [graphK23PlusEdge_def]

/-- Decidable adjacency on `graphK23PlusEdge`. -/
instance instDecidableRelGraphK23PlusEdgeAdj : DecidableRel graphK23PlusEdge.Adj :=
  fun a b ↦ decidable_of_iff
    ((a = 0 ∧ (b = 1 ∨ b = 2)) ∨ (b = 0 ∧ (a = 1 ∨ a = 2)) ∨
      ((a = 1 ∨ a = 2) ∧ (b = 3 ∨ b = 4)) ∨ ((b = 1 ∨ b = 2) ∧ (a = 3 ∨ a = 4)) ∨
      (a = 3 ∧ b = 4) ∨ (a = 4 ∧ b = 3))
    (graphK23PlusEdge_adj a b).symm

/-- `graphK23PlusEdge` is connected. -/
theorem connected_graphK23PlusEdge : graphK23PlusEdge.Connected := by
  have h0 : ∀ x : Fin 5, graphK23PlusEdge.Reachable 0 x := fun x ↦ by
    fin_cases x
    · exact Reachable.refl 0
    · exact Adj.reachable (by simp)
    · exact Adj.reachable (by simp)
    · exact (Adj.reachable (by simp : graphK23PlusEdge.Adj 0 1)).trans
        (Adj.reachable (by simp : graphK23PlusEdge.Adj 1 3))
    · exact (Adj.reachable (by simp : graphK23PlusEdge.Adj 0 1)).trans
        (Adj.reachable (by simp : graphK23PlusEdge.Adj 1 4))
  exact ⟨fun a b ↦ (h0 a).symm.trans (h0 b)⟩

/-- `graphK23PlusEdge` contains no `DCC₁` (every vertex has degree at most `3`). -/
theorem not_hasDCC1_graphK23PlusEdge : ¬ HasDCC1 graphK23PlusEdge := by
  intro h
  obtain ⟨u, c, hc⟩ := hasDCC1_iff.mp h
  obtain ⟨v, hv⟩ := isDCC1_iff.mp hc
  obtain ⟨hcyc, _⟩ := isDCC1At_iff.mp hv
  obtain ⟨s, hs4, hs⟩ := (isDCC1At_iff_exists_finset_four_neighbors hcyc hv.mem_support).mp hv
  have hsub : s ⊆ graphK23PlusEdge.neighborFinset v := fun w hw ↦
    (mem_neighborFinset _ _ _).mpr (hs w hw).2
  have hdeg : graphK23PlusEdge.degree v ≤ 3 := by
    rw [← card_neighborFinset_eq_degree]
    fin_cases v <;> decide
  have hle : s.card ≤ (graphK23PlusEdge.neighborFinset v).card := Finset.card_le_card hsub
  rw [card_neighborFinset_eq_degree] at hle
  omega

/-- Strict rational bound `(graphK23PlusEdge).adjSpectralRadius < 3`. -/
theorem adjSpectralRadius_graphK23PlusEdge_lt_three :
    graphK23PlusEdge.adjSpectralRadius < 3 := by
  let π : Fin 5 → Fin 3 := fun i ↦ if i = 0 then 0 else if i.1 ≤ 2 then 1 else 2
  let B : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![0, 2, 0], ![1, 0, 2], ![0, 2, 1]]
  have hπ : Function.Surjective π := fun b ↦ by
    fin_cases b
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨3, rfl⟩
  have hnat : ∀ (z : Fin 5) (b : Fin 3),
      ((Finset.univ.filter fun j ↦ π j = b).filter (graphK23PlusEdge.Adj z)).card =
        (![![0, 2, 0], ![1, 0, 2], ![0, 2, 1]] : Matrix (Fin 3) (Fin 3) ℕ) (π z) b := by
    decide
  have hEq : Matrix.IsEquitablePartition π B (graphK23PlusEdge.adjMatrix ℝ) := by
    intro z b
    simp only [SimpleGraph.adjMatrix_apply, Finset.sum_boole, hnat z b]
    generalize π z = a
    fin_cases a <;> fin_cases b <;> simp [B]
  have hcp : B.charpoly = X ^ 3 + C (-1 : ℝ) * X ^ 2 + C (-6 : ℝ) * X + C 2 + C 0 := by
    rw [charpoly_fin_three_eq]
    simp [B, map_ofNat]
    ring
  refine adjSpectralRadius_lt_of_equitableQuotient_eval_pos_of_deriv hπ hEq ?_ ?_
  · rw [hcp]; norm_num
  · intro x hx
    rw [hcp, eval_deriv_cubic]
    have ht : 0 ≤ x - 3 := sub_nonneg.mpr hx
    nlinarith [sq_nonneg (x - 3)]

/-- Strict rational comparison:
`graphK23PlusEdge.adjSpectralRadius < graphF1.adjSpectralRadius`. -/
theorem adjSpectralRadius_graphK23PlusEdge_lt_graphF1 :
    graphK23PlusEdge.adjSpectralRadius < graphF1.adjSpectralRadius :=
  adjSpectralRadius_graphK23PlusEdge_lt_three.trans
    (lt_trans (by norm_num) graphF1_adjSpectralRadius_bounds.1)

/-- `graphK23PlusEdge.adjSpectralRadius < dcc1SpectralBound 5`. -/
theorem adjSpectralRadius_graphK23PlusEdge_lt_dcc1SpectralBound_five :
    graphK23PlusEdge.adjSpectralRadius < dcc1SpectralBound 5 := by
  rw [dcc1SpectralBound_five]
  exact adjSpectralRadius_graphK23PlusEdge_lt_graphF1

/-- The `5 + 3 * r`-vertex graph $H^+_{n,r} = (K_1 \vee rK_3) u v_0 (K_{2,3} + e)$ obtained by
coalescing `windmillGraph r` at its apex with `graphK23PlusEdge` at `0`. -/
def graphHPlus (r : ℕ) :
    SimpleGraph ((Unit ⊕ (Fin r × Fin 3)) ⊕ {y : Fin 5 // y ≠ 0}) :=
  coalesce (windmillGraph r) graphK23PlusEdge (Sum.inl ()) 0

/-- Definitional unfolding of `graphHPlus`. -/
lemma graphHPlus_def (r : ℕ) :
    graphHPlus r = coalesce (windmillGraph r) graphK23PlusEdge (Sum.inl ()) 0 := by rfl

/-- Decidable adjacency on `graphHPlus r`. -/
instance instDecidableRelGraphHPlusAdj (r : ℕ) : DecidableRel (graphHPlus r).Adj :=
  fun a b ↦ decidable_of_iff
    ((coalesce (windmillGraph r) graphK23PlusEdge (Sum.inl ()) 0).Adj a b)
    (by rw [graphHPlus_def])

/-- `graphHPlus r` has `5 + 3 * r` vertices. -/
theorem card_graphHPlus_vertex (r : ℕ) :
    Fintype.card ((Unit ⊕ (Fin r × Fin 3)) ⊕ {y : Fin 5 // y ≠ 0}) = 5 + 3 * r := by
  rw [card_coalesce_vertex, card_windmillGraph_vertex, Fintype.card_fin]
  omega

/-- `graphHPlus r` is connected for every `r`. -/
theorem connected_graphHPlus (r : ℕ) : (graphHPlus r).Connected := by
  rw [graphHPlus_def, connected_coalesce_iff]
  exact ⟨connected_windmillGraph r, connected_graphK23PlusEdge⟩

/-- `graphHPlus r` contains no `DCC₁` for every `r`. -/
theorem not_hasDCC1_graphHPlus (r : ℕ) : ¬ HasDCC1 (graphHPlus r) := by
  rw [graphHPlus_def, hasDCC1_coalesce_iff]
  exact not_or.mpr ⟨not_hasDCC1_windmillGraph r, not_hasDCC1_graphK23PlusEdge⟩

private def graphHPlusPartition (r : ℕ) :
    (Unit ⊕ (Fin r × Fin 3)) ⊕ {y : Fin 5 // y ≠ 0} → Fin 4
  | .inl (.inl ()) => 0
  | .inl (.inr _) => 1
  | .inr ⟨y, _⟩ => if y.1 ≤ 2 then 2 else 3

private def succZeroEquiv (n : ℕ) : Fin n ≃ {y : Fin (n + 1) // y ≠ 0} where
  toFun i := ⟨⟨i.1 + 1, by omega⟩, fin_mk_ne_zero (by omega) (by omega)⟩
  invFun y := ⟨y.1.1 - 1, by
    have h0 : y.1.1 ≠ 0 := fun h ↦ y.2 (Fin.ext h)
    have hlt := y.1.isLt
    omega⟩
  left_inv i := Fin.ext rfl
  right_inv y := by
    rcases y with ⟨y, hy⟩
    have h0 : y.1 ≠ 0 := fun h ↦ hy (Fin.ext h)
    exact Subtype.ext (Fin.ext (by dsimp; omega))

private lemma isEquitablePartition_graphHPlus (r : ℕ) :
    let B : Matrix (Fin 4) (Fin 4) ℝ :=
      Matrix.of ![![0, 3 * (r : ℝ), 2, 0], ![1, 2, 0, 0], ![1, 0, 0, 2], ![0, 0, 2, 1]]
    Matrix.IsEquitablePartition (graphHPlusPartition r) B
      ((coalesce (windmillGraph r) graphK23PlusEdge (Sum.inl ()) 0).adjMatrix ℝ) := by
  classical
  intro B u b
  let G := coalesce (windmillGraph r) graphK23PlusEdge (Sum.inl ()) 0
  let e : (Unit ⊕ (Fin r × Fin 3)) ⊕ Fin 4 ≃
      (Unit ⊕ (Fin r × Fin 3)) ⊕ {y : Fin 5 // y ≠ 0} :=
    Equiv.sumCongr (Equiv.refl _) (succZeroEquiv 4)
  have hpart : ∀ x : (Unit ⊕ (Fin r × Fin 3)) ⊕ Fin 4,
      graphHPlusPartition r (e x) = match x with
        | .inl (.inl ()) => 0
        | .inl (.inr _) => 1
        | .inr i => if i.1 ≤ 1 then 2 else 3 := by
    rintro ((⟨⟩ | p) | i)
    · rfl
    · rfl
    · fin_cases i <;> rfl
  rw [Finset.sum_filter, ← Fintype.sum_equiv e _ (fun j ↦ if graphHPlusPartition r j = b then
      G.adjMatrix ℝ u j else 0) (fun _ ↦ rfl)]
  simp only [hpart, Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_prod_type,
    Fin.sum_univ_four]
  rcases u with (⟨⟩ | ⟨k₀, c₀⟩) | ⟨y₀, hy₀⟩
  · fin_cases b <;> simp [G, e, succZeroEquiv, graphHPlusPartition, SimpleGraph.adjMatrix_apply,
      windmillGraph_def, B] <;> ring
  · fin_cases b <;> simp [G, e, succZeroEquiv, graphHPlusPartition, SimpleGraph.adjMatrix_apply,
      windmillGraph_def, sum_filter_tri_card, B]
  · fin_cases y₀
    · exact absurd rfl hy₀
    all_goals
      fin_cases b <;>
        simp [G, e, succZeroEquiv, graphHPlusPartition, SimpleGraph.adjMatrix_apply, B];
      norm_num

/-- **Case 2(a) spectral bound (`H^+_{n,r}` vs `K_{3, n-3}`)**: for `1 ≤ r`,
`(graphHPlus r).adjSpectralRadius < (graphK3 (5 + 3 * r)).adjSpectralRadius`. -/
theorem adjSpectralRadius_graphHPlus_lt_graphK3 {r : ℕ} (hr : 1 ≤ r) :
    (graphHPlus r).adjSpectralRadius < (graphK3 (5 + 3 * r)).adjSpectralRadius := by
  classical
  rw [adjSpectralRadius_congr_graph (graphHPlus_def r),
    adjSpectralRadius_graphK3_of_three_le (by omega)]
  have : Nonempty ((Unit ⊕ (Fin r × Fin 3)) ⊕ {y : Fin 5 // y ≠ 0}) := ⟨Sum.inl (Sum.inl ())⟩
  let B : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of ![![0, 3 * (r : ℝ), 2, 0], ![1, 2, 0, 0], ![1, 0, 0, 2], ![0, 0, 2, 1]]
  have hπ : Function.Surjective (graphHPlusPartition r) := fun b ↦ by
    fin_cases b
    · exact ⟨.inl (.inl ()), rfl⟩
    · exact ⟨.inl (.inr (⟨0, hr⟩, 0)), rfl⟩
    · exact ⟨.inr ⟨1, by decide⟩, rfl⟩
    · exact ⟨.inr ⟨3, by decide⟩, rfl⟩
  have hcp : B.charpoly =
      X ^ 4 + C (-3 : ℝ) * X ^ 3 + C (-(3 * (r : ℝ) + 4)) * X ^ 2 +
        C (3 * (r : ℝ) + 14) * X + C (12 * (r : ℝ) - 4) + C 0 := by
    rw [charpoly_fin_four_eq]
    dsimp only
    simp only [Fin.isValue, ↓reduceIte, fin4_ne, B, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons, map_zero, map_one, map_ofNat, map_neg, map_add, map_sub, map_mul]
    ring
  set b := Real.sqrt (3 * (((5 + 3 * r : ℕ) : ℝ) - 3))
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hb_sq : b ^ 2 = 9 * (r : ℝ) + 6 := by
    rw [Real.sq_sqrt (by push_cast; linarith)]; push_cast; ring
  have hb_gt3 : 3 < b := by
    have hsq : (3 : ℝ) ^ 2 < b ^ 2 := by rw [hb_sq]; linarith
    by_contra! hle; nlinarith [Real.sqrt_nonneg (3 * (((5 + 3 * r : ℕ) : ℝ) - 3))]
  refine adjSpectralRadius_lt_of_equitableQuotient_eval_pos_of_deriv
    hπ (isEquitablePartition_graphHPlus r) ?_ ?_
  · rw [hcp]
    simp only [eval_add, eval_pow, eval_X, eval_mul, eval_C]
    have heq : b ^ 4 + (-3) * b ^ 3 + (-(3 * (r : ℝ) + 4)) * b ^ 2 +
        (3 * (r : ℝ) + 14) * b + (12 * (r : ℝ) - 4) + 0 =
        54 * (r : ℝ) ^ 2 + 66 * r + 8 - (24 * r + 4) * b := by
      linear_combination (b ^ 2 - 3 * b + 6 * (r : ℝ) + 2) * hb_sq
    rw [heq]
    have hsq_diff : ((24 * (r : ℝ) + 4) * b) ^ 2 < (54 * (r : ℝ) ^ 2 + 66 * r + 8) ^ 2 := by
      rw [mul_pow, hb_sq]
      set t : ℝ := (r : ℝ) - 1
      have ht : 0 ≤ t := sub_nonneg.mpr hr1
      have hdiff : (54 * (r : ℝ) ^ 2 + 66 * r + 8) ^ 2 -
          (24 * (r : ℝ) + 4) ^ 2 * (9 * (r : ℝ) + 6) =
          4624 + 17328 * t + 23364 * t ^ 2 + 13608 * t ^ 3 + 2916 * t ^ 4 := by
        dsimp [t]; ring
      have hpos_t : 0 < 4624 + 17328 * t + 23364 * t ^ 2 + 13608 * t ^ 3 + 2916 * t ^ 4 := by
        positivity
      linarith
    by_contra! hle
    nlinarith [Real.sqrt_nonneg (3 * (((5 + 3 * r : ℕ) : ℝ) - 3))]
  · intro x hx
    rw [hcp, eval_deriv_quartic]
    set s := b - 3
    set t := x - b
    have hs : 0 < s := sub_pos.mpr hb_gt3
    have ht : 0 ≤ t := sub_nonneg.mpr hx
    have hstep1 :
        3 * (4 * x ^ 3 + 3 * (-3) * x ^ 2 + 2 * (-(3 * (r : ℝ) + 4)) * x + (3 * (r : ℝ) + 14)) =
          12 * x ^ 3 - 27 * x ^ 2 - 12 * x + 36 + (1 - 2 * x) * b ^ 2 := by
      linear_combination (2 * x - 1) * hb_sq
    have hx_eq : x = b + t := by dsimp [t]; ring
    have hb_eq : b = s + 3 := by dsimp [s]; ring
    have hstep2 :
        12 * x ^ 3 - 27 * x ^ 2 - 12 * x + 36 + (1 - 2 * x) * b ^ 2 =
          (36 + 102 * s + 64 * s ^ 2 + 10 * s ^ 3) +
            (132 + 150 * s + 34 * s ^ 2) * t + (81 + 36 * s) * t ^ 2 + 12 * t ^ 3 := by
      conv_lhs => rw [hx_eq, hb_eq]
      ring
    have hpos_rhs :
        0 < 3 * (4 * x ^ 3 + 3 * (-3) * x ^ 2 + 2 * (-(3 * (r : ℝ) + 4)) * x +
          (3 * (r : ℝ) + 14)) := by
      rw [hstep1, hstep2]
      positivity
    linarith

/-! ### 3. Exact Characteristic Polynomials for `K_{1,1,n-2}` and Its Deletion -/

/-- Exact characteristic polynomial of `graphK11 n` ($K_{1, 1, n-2}$) for `3 ≤ n`:
$\varphi(K_{1, 1, n-2}, X) = X^{n-3} (X + 1) (X^2 - X - 2(n - 2))$. -/
theorem charpoly_graphK11 {n : ℕ} (hn : 3 ≤ n) :
    ((graphK11 n).adjMatrix ℝ).charpoly =
      X ^ (n - 3) * (X + 1) * (X ^ 2 - X - C (2 * ((n : ℝ) - 2))) := by
  have hmat : (graphK11 n).adjMatrix ℝ =
      (SimpleGraph.completeMultipartiteGraphFin ![1, 1, n - 2]).adjMatrix ℝ := by
    ext u v; simp [SimpleGraph.adjMatrix_apply]
  rw [hmat, charpoly_adjMatrix_completeMultipartiteGraphFin_three
    (by omega) (by omega) (by omega)]
  have hn_cast : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := Nat.cast_sub (by omega)
  rw [show 1 + 1 + (n - 2) - 3 = n - 3 by omega, hn_cast]
  simp only [Nat.cast_one, one_mul, mul_one, map_add, map_sub, map_mul, map_one, map_ofNat]
  ring

/-- Characteristic polynomial of `graphK11 n` with the part-0 vertex deleted ($K_{1, n-2}$) for
`3 ≤ n`: $\varphi(K_{1, n-2}, X) = X^{n-3} (X^2 - (n - 2))$. -/
theorem charpoly_graphK11_induce_ne {n : ℕ} (hn : 3 ≤ n) :
    (((graphK11 n).induce
        {y : Σ i : Fin 3, Fin (![1, 1, n - 2] i) | y ≠ ⟨0, ⟨0, by simp⟩⟩}).adjMatrix ℝ).charpoly =
      X ^ (n - 3) * (X ^ 2 - C ((n : ℝ) - 2)) := by
  classical
  let W := {y : Σ i : Fin 3, Fin (![1, 1, n - 2] i) | y ≠ ⟨0, ⟨0, by simp⟩⟩}
  let hiso : (graphK11 n).induce W ≃g completeBipartiteGraph (Fin 1) (Fin (n - 2)) :=
    { toFun := fun ⟨y, hy⟩ ↦ match y with
        | ⟨0, x⟩ => False.elim (hy (Sigma.ext rfl (heq_of_eq (Fin.eq_zero x))))
        | ⟨1, _⟩ => .inl 0
        | ⟨2, j⟩ => .inr j
      invFun := fun
        | .inl _ => ⟨⟨1, ⟨0, by simp⟩⟩, by intro h; cases h⟩
        | .inr j => ⟨⟨2, j⟩, by intro h; cases h⟩
      left_inv := by
        rintro ⟨⟨i, x⟩, hy⟩
        fin_cases i
        · exact False.elim (hy (Sigma.ext rfl (heq_of_eq (Fin.eq_zero x))))
        · exact Subtype.ext (Sigma.ext rfl (heq_of_eq (Fin.eq_zero x).symm))
        · rfl
      right_inv := by
        rintro (a | b)
        · exact congrArg Sum.inl (Fin.eq_zero a).symm
        · rfl
      map_rel_iff' := by
        rintro ⟨⟨i₁, x₁⟩, h₁⟩ ⟨⟨i₂, x₂⟩, h₂⟩
        fin_cases i₁ <;> fin_cases i₂
        · exact False.elim (h₁ (Sigma.ext rfl (heq_of_eq (Fin.eq_zero x₁))))
        · exact False.elim (h₁ (Sigma.ext rfl (heq_of_eq (Fin.eq_zero x₁))))
        · exact False.elim (h₁ (Sigma.ext rfl (heq_of_eq (Fin.eq_zero x₁))))
        · exact False.elim (h₂ (Sigma.ext rfl (heq_of_eq (Fin.eq_zero x₂))))
        · simp [graphK11_adj]
        · simp [graphK11_adj, Sum.isLeft, Sum.isRight]
        · exact False.elim (h₂ (Sigma.ext rfl (heq_of_eq (Fin.eq_zero x₂))))
        · simp [graphK11_adj, Sum.isLeft, Sum.isRight]
        · simp [graphK11_adj, Sum.isLeft, Sum.isRight] }
  rw [iso_charpoly_adjMatrix_eq hiso, charpoly_completeBipartiteGraph_fin (by omega) (by omega)]
  have hn_cast : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := Nat.cast_sub (by omega)
  rw [show 1 + (n - 2) - 2 = n - 3 by omega, hn_cast]
  simp

/-! ### 4. Case 2(c) Gadget `F₀(y)` (`y = 1, 2`) vs `K_{1,1,y+3}` -/

/-- Case 2(c) gadget $F_0(y)$ on `Fin (5 + y)`: `{0} = u`, `{1} = x_0`, `{2} = c`,
`{3, 4} = X_2^*`, `{5 .. 4+y} = Y_2`. -/
def graphF0 (y : ℕ) : SimpleGraph (Fin (5 + y)) where
  Adj a b :=
    (a.1 = 0 ∧ 1 ≤ b.1 ∧ b.1 ≤ 4) ∨ (b.1 = 0 ∧ 1 ≤ a.1 ∧ a.1 ≤ 4) ∨
    ((a.1 = 2 ∨ 5 ≤ a.1) ∧ (b.1 = 3 ∨ b.1 = 4)) ∨
    ((b.1 = 2 ∨ 5 ≤ b.1) ∧ (a.1 = 3 ∨ a.1 = 4))
  symm := ⟨fun _ _ h ↦ by tauto⟩
  loopless := ⟨fun a h ↦ by rcases h with h | h | h | h <;> omega⟩

/-- Definitional unfolding of `graphF0`. -/
lemma graphF0_def (y : ℕ) :
    (graphF0 y).Adj = fun a b : Fin (5 + y) ↦
      (a.1 = 0 ∧ 1 ≤ b.1 ∧ b.1 ≤ 4) ∨ (b.1 = 0 ∧ 1 ≤ a.1 ∧ a.1 ≤ 4) ∨
      ((a.1 = 2 ∨ 5 ≤ a.1) ∧ (b.1 = 3 ∨ b.1 = 4)) ∨
      ((b.1 = 2 ∨ 5 ≤ b.1) ∧ (a.1 = 3 ∨ a.1 = 4)) := by rfl

/-- Adjacency characterization for `graphF0`. -/
@[simp, grind =]
lemma graphF0_adj {y : ℕ} (a b : Fin (5 + y)) :
    (graphF0 y).Adj a b ↔
      (a.1 = 0 ∧ 1 ≤ b.1 ∧ b.1 ≤ 4) ∨ (b.1 = 0 ∧ 1 ≤ a.1 ∧ a.1 ≤ 4) ∨
      ((a.1 = 2 ∨ 5 ≤ a.1) ∧ (b.1 = 3 ∨ b.1 = 4)) ∨
      ((b.1 = 2 ∨ 5 ≤ b.1) ∧ (a.1 = 3 ∨ a.1 = 4)) := by
  rw [graphF0_def]

/-- Decidable adjacency on `graphF0 y`. -/
instance instDecidableRelGraphF0Adj (y : ℕ) : DecidableRel (graphF0 y).Adj :=
  fun a b ↦ decidable_of_iff
    ((a.1 = 0 ∧ 1 ≤ b.1 ∧ b.1 ≤ 4) ∨ (b.1 = 0 ∧ 1 ≤ a.1 ∧ a.1 ≤ 4) ∨
      ((a.1 = 2 ∨ 5 ≤ a.1) ∧ (b.1 = 3 ∨ b.1 = 4)) ∨
      ((b.1 = 2 ∨ 5 ≤ b.1) ∧ (a.1 = 3 ∨ a.1 = 4)))
    (graphF0_adj a b).symm

/-- `graphF0 y` is connected for every `y`. -/
theorem connected_graphF0 (y : ℕ) : (graphF0 y).Connected := by
  have h0 : ∀ x : Fin (5 + y), (graphF0 y).Reachable 0 x := fun x ↦ by
    by_cases hx0 : x.1 = 0
    · have hx_eq : x = 0 := Fin.ext (hx0.trans (Fin.val_zero _).symm)
      rw [hx_eq]
    · by_cases hx4 : x.1 ≤ 4
      · exact Adj.reachable ((graphF0_adj 0 x).mpr (Or.inl ⟨Fin.val_zero _, by omega, hx4⟩))
      · have h03 : (graphF0 y).Adj 0 ⟨3, by omega⟩ :=
          (graphF0_adj _ _).mpr (Or.inl ⟨Fin.val_zero _, by simp, by simp⟩)
        have h3x : (graphF0 y).Adj ⟨3, by omega⟩ x :=
          (graphF0_adj _ _).mpr (Or.inr (Or.inr (Or.inr ⟨Or.inr (by omega), Or.inl rfl⟩)))
        exact h03.reachable.trans h3x.reachable
  exact ⟨fun a b ↦ (h0 a).symm.trans (h0 b)⟩

private lemma charpoly_graphF0Quotient (y : ℕ) :
    (Matrix.shiftedBlockEquitableQuotient ![1, 1, 1, 2, y] 0 0
      (Matrix.of ![![0, 1, 1, 1, 0], ![1, 0, 0, 0, 0], ![1, 0, 0, 1, 0],
        ![1, 0, 1, 0, 1], ![0, 0, 0, 1, 0]] : Matrix (Fin 5) (Fin 5) ℝ)).charpoly =
      X * (X ^ 4 - C (6 + 2 * (y : ℝ)) * X ^ 2 - 4 * X + C (4 * (y : ℝ) + 2)) := by
  rw [charpoly_fin_five_eq]
  dsimp only
  simp only [Fin.isValue, ↓reduceIte, fin5_ne,
    Matrix.shiftedBlockEquitableQuotient_apply, Matrix.of_apply, Pi.zero_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, Nat.cast_one, Nat.cast_ofNat,
    mul_zero, add_zero, mul_one, map_zero, map_one, map_add, map_mul, map_ofNat]
  ring

/-- Exact characteristic polynomial of `graphF0 y` for `1 ≤ y ≤ 2`:
$\varphi(F_0(y), X) = X^{y+1} (X^4 - (6 + 2y) X^2 - 4 X + (4y + 2))$. -/
theorem charpoly_graphF0 {y : ℕ} (hy1 : 1 ≤ y) (hy2 : y ≤ 2) :
    ((graphF0 y).adjMatrix ℝ).charpoly =
      X ^ (y + 1) * (X ^ 4 - C (6 + 2 * (y : ℝ)) * X ^ 2 - 4 * X + C (4 * (y : ℝ) + 2)) := by
  let b : Fin 5 → Fin 5 → ℕ :=
    ![![0, 1, 1, 1, 0], ![1, 0, 0, 0, 0], ![1, 0, 0, 1, 0],
      ![1, 0, 1, 0, 1], ![0, 0, 0, 1, 0]]
  let bR : Matrix (Fin 5) (Fin 5) ℝ :=
    Matrix.of ![![0, 1, 1, 1, 0], ![1, 0, 0, 0, 0], ![1, 0, 0, 1, 0],
      ![1, 0, 1, 0, 1], ![0, 0, 0, 1, 0]]
  have hbR : ∀ i j, bR i j = (b i j : ℝ) := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [b, bR]
  interval_cases y
  · rw [charpoly_of_block_partition (graphF0 1) ![0, 1, 2, 3, 3, 4] ![1, 1, 1, 2, 1]
        (by decide) (by decide) 0 b (by decide) (by decide) 0 bR (fun _ ↦ by simp) hbR
        (by decide),
      charpoly_graphF0Quotient 1, Fin.prod_univ_five]
    simp only [Fin.isValue, Pi.zero_apply, map_zero, add_zero, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons, Nat.cast_one, map_one, map_add, map_mul, map_ofNat]
    ring
  · rw [charpoly_of_block_partition (graphF0 2) ![0, 1, 2, 3, 3, 4, 4] ![1, 1, 1, 2, 2]
        (by decide) (by decide) 0 b (by decide) (by decide) 0 bR (fun _ ↦ by simp) hbR
        (by decide),
      charpoly_graphF0Quotient 2, Fin.prod_univ_five]
    simp only [Fin.isValue, Pi.zero_apply, map_zero, add_zero, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.head_cons, Matrix.tail_cons, Nat.cast_ofNat, map_add, map_mul, map_ofNat]
    ring

/-- Exact characteristic polynomial of `graphF0 y - 0` ($K_1 \cup K_{2, 1+y}$):
$\varphi(F_0(y) - u, X) = X^{y+2} (X^2 - 2(y + 1))$. -/
theorem charpoly_graphF0_induce_ne (y : ℕ) :
    (((graphF0 y).induce {x : Fin (5 + y) | x ≠ 0}).adjMatrix ℝ).charpoly =
      X ^ (y + 2) * (X ^ 2 - C (2 * ((y : ℝ) + 1))) := by
  classical
  let W := {x : Fin (5 + y) | x ≠ 0}
  let toF (z : W) : Unit ⊕ (Fin 2 ⊕ Fin (1 + y)) :=
    if z.1.1 = 1 then .inl ()
    else if z.1.1 = 3 then .inr (.inl 0)
    else if z.1.1 = 4 then .inr (.inl 1)
    else if z.1.1 = 2 then .inr (.inr 0)
    else .inr (.inr ⟨z.1.1 - 4, by have := z.1.isLt; omega⟩)
  let invF : Unit ⊕ (Fin 2 ⊕ Fin (1 + y)) → W
    | .inl () => ⟨⟨1, by omega⟩, fin_mk_ne_zero (by omega) (by omega)⟩
    | .inr (.inl 0) => ⟨⟨3, by omega⟩, fin_mk_ne_zero (by omega) (by omega)⟩
    | .inr (.inl 1) => ⟨⟨4, by omega⟩, fin_mk_ne_zero (by omega) (by omega)⟩
    | .inr (.inr j) => if hj : j.1 = 0 then
        ⟨⟨2, by omega⟩, fin_mk_ne_zero (by omega) (by omega)⟩
      else ⟨⟨j.1 + 4, by omega⟩, fin_mk_ne_zero (by omega) (by omega)⟩
  have hleft : Function.LeftInverse invF toF := fun ⟨z, hz⟩ ↦ by
    have hz0 : z.1 ≠ 0 := fun h ↦ hz (Fin.ext (by rw [h, Fin.val_zero]))
    dsimp [toF]
    split_ifs with h1 h3 h4 h2
    · exact Subtype.ext (Fin.ext h1.symm)
    · exact Subtype.ext (Fin.ext h3.symm)
    · exact Subtype.ext (Fin.ext h4.symm)
    · exact Subtype.ext (Fin.ext h2.symm)
    · have hz5 : 5 ≤ z.1 := by omega
      refine Subtype.ext (Fin.ext ?_)
      dsimp [invF]
      split_ifs
      · omega
      · dsimp; omega
  have hright : Function.RightInverse invF toF := fun w ↦ by
    rcases w with ⟨⟩ | (a | j)
    · rfl
    · fin_cases a <;> rfl
    · dsimp [invF]
      split_ifs with hj0
      · have hj_eq : j = 0 := Fin.ext (by rw [hj0, Fin.val_zero])
        subst hj_eq; rfl
      · simp only [toF, show j.1 + 4 ≠ 1 by omega, ↓reduceIte,
          show j.1 + 4 ≠ 3 by omega, show j.1 + 4 ≠ 4 by omega, show j.1 + 4 ≠ 2 by omega]
        exact congrArg (Sum.inr ∘ Sum.inr) (Fin.ext (by dsimp; omega))
  have hsum_adj : ∀ u v : Unit ⊕ (Fin 2 ⊕ Fin (1 + y)),
      ((⊥ : SimpleGraph Unit) ⊕g completeBipartiteGraph (Fin 2) (Fin (1 + y))).Adj u v ↔
        ((∃ i, u = .inr (.inl i)) ∧ (∃ j, v = .inr (.inr j))) ∨
        ((∃ i, v = .inr (.inl i)) ∧ (∃ j, u = .inr (.inr j))) := by
    rintro (⟨⟩ | (i | j)) (⟨⟩ | (i' | j')) <;> simp [Sum.isLeft, Sum.isRight]
  have hL : ∀ z : W, (∃ i, toF z = .inr (.inl i)) ↔ z.1.1 = 3 ∨ z.1.1 = 4 := by
    rintro ⟨z, hz⟩
    dsimp [toF]
    split_ifs with h1 h3 h4 h2
    · simp [h1]
    · simp [h3]
    · simp [h4]
    · simp [h2]
    · simp [h3, h4]
  have hR : ∀ z : W, (∃ j, toF z = .inr (.inr j)) ↔ z.1.1 = 2 ∨ 5 ≤ z.1.1 := by
    rintro ⟨z, hz⟩
    have hz0 : z.1 ≠ 0 := fun h ↦ hz (Fin.ext (by rw [h, Fin.val_zero]))
    dsimp [toF]
    split_ifs with h1 h3 h4 h2
    · simp [h1]
    · simp [h3]
    · simp [h4]
    · simp [h2]
    · simp; omega
  let hiso : (graphF0 y).induce W ≃g
      (⊥ : SimpleGraph Unit) ⊕g completeBipartiteGraph (Fin 2) (Fin (1 + y)) :=
    { toFun := toF
      invFun := invF
      left_inv := hleft
      right_inv := hright
      map_rel_iff' := fun {a b} ↦ by
        have ha0 : a.1.1 ≠ 0 := fun h ↦ a.2 (Fin.ext (by rw [h, Fin.val_zero]))
        have hb0 : b.1.1 ≠ 0 := fun h ↦ b.2 (Fin.ext (by rw [h, Fin.val_zero]))
        change ((⊥ : SimpleGraph Unit) ⊕g completeBipartiteGraph (Fin 2) (Fin (1 + y))).Adj
          (toF a) (toF b) ↔ (graphF0 y).Adj a.1 b.1
        rw [hsum_adj, hL a, hR b, hL b, hR a]
        simp only [graphF0_adj, ha0, hb0, false_and, false_or]
        tauto }
  rw [iso_charpoly_adjMatrix_eq hiso, charpoly_adjMatrix_sum, charpoly_adjMatrix_of_unique,
    charpoly_completeBipartiteGraph_fin (by omega) (by omega),
    show 2 + (1 + y) - 2 = y + 1 by omega]
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  rw [add_comm (1 : ℝ) (y : ℝ), ← mul_assoc, ← pow_succ']

/-- Polynomial difference identity for `graphF0 y` vs `graphK11 (5 + y)` (`y = 1, 2`). -/
theorem charpoly_graphF0_sub_graphK11 {y : ℕ} (hy1 : 1 ≤ y) (hy2 : y ≤ 2) :
    ((graphF0 y).adjMatrix ℝ).charpoly - ((graphK11 (5 + y)).adjMatrix ℝ).charpoly =
      if y = 1 then X ^ 4 + 4 * X ^ 3 + 6 * X ^ 2 else X ^ 5 + 6 * X ^ 4 + 10 * X ^ 3 := by
  rw [charpoly_graphF0 hy1 hy2, charpoly_graphK11 (by omega)]
  interval_cases y
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]; norm_num; simp only [map_ofNat]; ring
  · rw [ite_eq_right_iff.mpr (by decide)]; norm_num; simp only [map_ofNat]; ring

/-- Evaluation inequality `(graphK11 (5 + y)).charpoly.eval x < (graphF0 y).charpoly.eval x`
for `1 ≤ y ≤ 2` and `0 < x`. -/
theorem eval_charpoly_graphK11_lt_graphF0 {y : ℕ} (hy1 : 1 ≤ y) (hy2 : y ≤ 2) {x : ℝ}
    (hx : 0 < x) :
    ((graphK11 (5 + y)).adjMatrix ℝ).charpoly.eval x <
      ((graphF0 y).adjMatrix ℝ).charpoly.eval x := by
  have hsub := congrArg (Polynomial.eval x) (charpoly_graphF0_sub_graphK11 hy1 hy2)
  rw [eval_sub] at hsub
  interval_cases y <;>
    simp only [↓reduceIte, show 2 ≠ 1 by decide, eval_add, eval_pow, eval_X, eval_mul,
      eval_ofNat] at hsub
  · have : 0 < x ^ 4 + 4 * x ^ 3 + 6 * x ^ 2 := by positivity
    linarith
  · have : 0 < x ^ 5 + 6 * x ^ 4 + 10 * x ^ 3 := by positivity
    linarith

/-- Evaluation inequality on deleted gadgets for `graphF0 y` (`1 ≤ y ≤ 2`, all `x : ℝ`). -/
theorem eval_charpoly_graphF0_induce_le_graphK11 {y : ℕ} (hy1 : 1 ≤ y) (hy2 : y ≤ 2) (x : ℝ) :
    (((graphF0 y).induce {z : Fin (5 + y) | z ≠ 0}).adjMatrix ℝ).charpoly.eval x ≤
      (((graphK11 (5 + y)).induce
        {z : Σ i : Fin 3, Fin (![1, 1, (5 + y) - 2] i) |
          z ≠ ⟨0, ⟨0, by simp⟩⟩}).adjMatrix ℝ).charpoly.eval x := by
  rw [charpoly_graphF0_induce_ne y, charpoly_graphK11_induce_ne (by omega)]
  interval_cases y <;> simp only [eval_mul, eval_pow, eval_X, eval_sub, eval_C] <;> push_cast
  · linarith
  · nlinarith [sq_nonneg (x ^ 2)]

/-- Standalone spectral comparison:
`(graphF0 y).adjSpectralRadius < (graphK11 (5 + y)).adjSpectralRadius` for `y = 1, 2`. -/
theorem adjSpectralRadius_graphF0_lt_graphK11 {y : ℕ} (hy1 : 1 ≤ y) (hy2 : y ≤ 2) :
    (graphF0 y).adjSpectralRadius < (graphK11 (5 + y)).adjSpectralRadius := by
  have hpos : 0 < (graphF0 y).adjSpectralRadius := by
    have h2 := two_lt_adjSpectralRadius_of_triangle (by omega) (connected_graphF0 y)
      (a := 0) (b := ⟨2, by omega⟩) (c := ⟨3, by omega⟩)
      (fin_mk_ne_zero (by omega) (by omega)).symm
      (fin_mk_ne_zero (by omega) (by omega)).symm
      (Fin.ne_of_val_ne (by dsimp; omega)) (by simp) (by simp) (by simp)
    linarith
  have hev := eval_charpoly_graphK11_lt_graphF0 hy1 hy2 hpos
  rw [(adjSpectralRadius_isRoot_charpoly (graphF0 y)).eq_zero] at hev
  exact lt_adjSpectralRadius_of_charpoly_eval_neg hev

/-- Coalescence replacement for `graphF0 y` (`y = 1, 2`) against `graphK11 (5 + y)`. -/
theorem adjSpectralRadius_coalesce_graphF0_lt_graphK11 {V₀ : Type*} [Fintype V₀] [DecidableEq V₀]
    {G₀ : SimpleGraph V₀} [DecidableRel G₀.Adj] {u₀ : V₀} (hG₀ : G₀.Connected)
    (hdeg : 1 ≤ G₀.degree u₀) {y : ℕ} (hy1 : 1 ≤ y) (hy2 : y ≤ 2) :
    (coalesce G₀ (graphF0 y) u₀ 0).adjSpectralRadius <
      (coalesce G₀ (graphK11 (5 + y)) u₀ ⟨0, ⟨0, by simp⟩⟩).adjSpectralRadius := by
  have hρ_gt2 := two_lt_adjSpectralRadius_coalesce_of_triangle hG₀ hdeg (by omega)
    (connected_graphF0 y) (v₀ := 0) (a := ⟨2, by omega⟩) (b := ⟨3, by omega⟩)
    (fin_mk_ne_zero (by omega) (by omega)) (fin_mk_ne_zero (by omega) (by omega))
    (Fin.ne_of_val_ne (by dsimp; omega)) (by simp) (by simp) (by simp)
  exact adjSpectralRadius_coalesce_lt_of_charpoly_lt_of_induce_le hG₀ hdeg
    (connected_graphF0 y) (eval_charpoly_graphK11_lt_graphF0 hy1 hy2 (by linarith))
    (eval_charpoly_graphF0_induce_le_graphK11 hy1 hy2 _)

/-! ### 5. Case 3.2.1 Gadget `F₂(k)` (`k = 1, 2, 3`) vs `K_{1,1,k+2}` -/

/-- Case 3.2.1 gadget $F_2(k)$ on `Fin (4 + k)`: `{0} = u`, `{1} = w`, `{2, 3} = X_1'`,
`{4 .. 3+k} = X_0''`. -/
def graphF2 (k : ℕ) : SimpleGraph (Fin (4 + k)) where
  Adj a b :=
    (a.1 ≤ 1 ∧ 2 ≤ b.1) ∨ (b.1 ≤ 1 ∧ 2 ≤ a.1) ∨
    (a.1 = 2 ∧ b.1 = 3) ∨ (a.1 = 3 ∧ b.1 = 2)
  symm := ⟨fun _ _ h ↦ by tauto⟩
  loopless := ⟨fun a h ↦ by rcases h with h | h | h | h <;> omega⟩

/-- Definitional unfolding of `graphF2`. -/
lemma graphF2_def (k : ℕ) :
    (graphF2 k).Adj = fun a b : Fin (4 + k) ↦
      (a.1 ≤ 1 ∧ 2 ≤ b.1) ∨ (b.1 ≤ 1 ∧ 2 ≤ a.1) ∨
      (a.1 = 2 ∧ b.1 = 3) ∨ (a.1 = 3 ∧ b.1 = 2) := by rfl

/-- Adjacency characterization for `graphF2`. -/
@[simp, grind =]
lemma graphF2_adj {k : ℕ} (a b : Fin (4 + k)) :
    (graphF2 k).Adj a b ↔
      (a.1 ≤ 1 ∧ 2 ≤ b.1) ∨ (b.1 ≤ 1 ∧ 2 ≤ a.1) ∨
      (a.1 = 2 ∧ b.1 = 3) ∨ (a.1 = 3 ∧ b.1 = 2) := by
  rw [graphF2_def]

/-- Decidable adjacency on `graphF2 k`. -/
instance instDecidableRelGraphF2Adj (k : ℕ) : DecidableRel (graphF2 k).Adj :=
  fun a b ↦ decidable_of_iff
    ((a.1 ≤ 1 ∧ 2 ≤ b.1) ∨ (b.1 ≤ 1 ∧ 2 ≤ a.1) ∨
      (a.1 = 2 ∧ b.1 = 3) ∨ (a.1 = 3 ∧ b.1 = 2))
    (graphF2_adj a b).symm

/-- `graphF2 k` is connected for every `k`. -/
theorem connected_graphF2 (k : ℕ) : (graphF2 k).Connected := by
  have h0 : ∀ x : Fin (4 + k), (graphF2 k).Reachable 0 x := fun x ↦ by
    by_cases hx0 : x.1 = 0
    · have hx_eq : x = 0 := Fin.ext (hx0.trans (Fin.val_zero _).symm)
      rw [hx_eq]
    · by_cases hx1 : x.1 = 1
      · have h02 : (graphF2 k).Adj 0 ⟨2, by omega⟩ :=
          (graphF2_adj _ _).mpr (Or.inl ⟨by simp, by simp⟩)
        have h2x : (graphF2 k).Adj ⟨2, by omega⟩ x :=
          (graphF2_adj _ _).mpr (Or.inr (Or.inl ⟨by omega, by simp⟩))
        exact h02.reachable.trans h2x.reachable
      · exact Adj.reachable ((graphF2_adj 0 x).mpr (Or.inl ⟨by simp, by omega⟩))
  exact ⟨fun a b ↦ (h0 a).symm.trans (h0 b)⟩

private lemma charpoly_graphF2Quotient (k : ℕ) :
    (Matrix.shiftedBlockEquitableQuotient ![1, 1, 2, k] 0 ![0, 0, 1, 0]
      (Matrix.of ![![0, 0, 1, 1], ![0, 0, 1, 1], ![1, 1, 0, 0], ![1, 1, 0, 0]] :
        Matrix (Fin 4) (Fin 4) ℝ)).charpoly =
      X * (X ^ 3 - X ^ 2 - C (2 * (k : ℝ) + 4) * X + C (2 * (k : ℝ))) := by
  rw [charpoly_fin_four_eq]
  dsimp only
  simp only [Fin.isValue, ↓reduceIte, fin4_ne,
    Matrix.shiftedBlockEquitableQuotient_apply, Matrix.of_apply, Pi.zero_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, Nat.cast_one, Nat.cast_ofNat,
    add_zero, mul_zero, mul_one, map_zero, map_one, map_add, map_mul, map_ofNat]
  norm_num
  ring

private lemma charpoly_graphF2SubQuotient (k : ℕ) :
    (Matrix.shiftedBlockEquitableQuotient ![1, 2, k] 0 ![0, 1, 0]
      (Matrix.of ![![0, 1, 1], ![1, 0, 0], ![1, 0, 0]] : Matrix (Fin 3) (Fin 3) ℝ)).charpoly =
      X ^ 3 - X ^ 2 - C ((k : ℝ) + 2) * X + C (k : ℝ) := by
  rw [charpoly_fin_three_eq]
  simp only [Fin.isValue, ↓reduceIte, fin3_ne,
    Matrix.shiftedBlockEquitableQuotient_apply, Matrix.of_apply, Pi.zero_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Nat.cast_one, Nat.cast_ofNat,
    zero_add, add_zero, mul_zero, mul_one, one_mul, map_zero, map_one, map_add, map_ofNat]
  norm_num
  ring

/-- Exact characteristic polynomial of `graphF2 k` for `1 ≤ k ≤ 3`:
$\varphi(F_2(k), X) = X^k (X + 1) (X^3 - X^2 - (2k + 4) X + 2k)$. -/
theorem charpoly_graphF2 {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 3) :
    ((graphF2 k).adjMatrix ℝ).charpoly =
      X ^ k * (X + 1) * (X ^ 3 - X ^ 2 - C (2 * (k : ℝ) + 4) * X + C (2 * (k : ℝ))) := by
  let b : Fin 4 → Fin 4 → ℕ :=
    ![![0, 0, 1, 1], ![0, 0, 1, 1], ![1, 1, 0, 0], ![1, 1, 0, 0]]
  let bR : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of ![![0, 0, 1, 1], ![0, 0, 1, 1], ![1, 1, 0, 0], ![1, 1, 0, 0]]
  have hcR : ∀ i, (![0, 0, 1, 0] : Fin 4 → ℝ) i = ((![0, 0, 1, 0] : Fin 4 → ℕ) i : ℝ) :=
    fun i ↦ by fin_cases i <;> simp
  have hbR : ∀ i j, bR i j = (b i j : ℝ) := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [b, bR]
  interval_cases k
  · rw [charpoly_of_block_partition (graphF2 1) ![0, 1, 2, 2, 3] ![1, 1, 2, 1]
        (by decide) (by decide) ![0, 0, 1, 0] b (by decide) (by decide) ![0, 0, 1, 0] bR
        hcR hbR (by decide),
      charpoly_graphF2Quotient 1, Fin.prod_univ_four]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, add_zero, map_zero, map_one,
      map_add, map_mul, map_ofNat, Nat.cast_one]
    ring
  · rw [charpoly_of_block_partition (graphF2 2) ![0, 1, 2, 2, 3, 3] ![1, 1, 2, 2]
        (by decide) (by decide) ![0, 0, 1, 0] b (by decide) (by decide) ![0, 0, 1, 0] bR
        hcR hbR (by decide),
      charpoly_graphF2Quotient 2, Fin.prod_univ_four]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, add_zero, map_zero, map_one,
      map_add, map_mul, map_ofNat, Nat.cast_ofNat]
    ring
  · rw [charpoly_of_block_partition (graphF2 3) ![0, 1, 2, 2, 3, 3, 3] ![1, 1, 2, 3]
        (by decide) (by decide) ![0, 0, 1, 0] b (by decide) (by decide) ![0, 0, 1, 0] bR
        hcR hbR (by decide),
      charpoly_graphF2Quotient 3, Fin.prod_univ_four]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, add_zero, map_zero, map_one,
      map_add, map_mul, map_ofNat, Nat.cast_ofNat]
    ring

/-- Exact characteristic polynomial of `graphF2 k - 0` for `1 ≤ k ≤ 3`:
$\varphi(F_2(k) - u, X) = X^{k-1} (X + 1) (X^3 - X^2 - (k + 2) X + k)$. -/
theorem charpoly_graphF2_induce_ne {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 3) :
    (((graphF2 k).induce {x : Fin (4 + k) | x ≠ 0}).adjMatrix ℝ).charpoly =
      X ^ (k - 1) * (X + 1) * (X ^ 3 - X ^ 2 - C ((k : ℝ) + 2) * X + C (k : ℝ)) := by
  let b : Fin 3 → Fin 3 → ℕ := ![![0, 1, 1], ![1, 0, 0], ![1, 0, 0]]
  let bR : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![0, 1, 1], ![1, 0, 0], ![1, 0, 0]]
  have hcR : ∀ i, (![0, 1, 0] : Fin 3 → ℝ) i = ((![0, 1, 0] : Fin 3 → ℕ) i : ℝ) :=
    fun i ↦ by fin_cases i <;> simp
  have hbR : ∀ i j, bR i j = (b i j : ℝ) := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [b, bR]
  interval_cases k
  · rw [iso_charpoly_adjMatrix_eq (induceSuccAboveIso (graphF2 1) 0),
      charpoly_of_block_partition ((graphF2 1).comap (0 : Fin 5).succAbove)
        ![0, 1, 1, 2] ![1, 2, 1] (by decide) (by decide) ![0, 1, 0] b
        (by decide) (by decide) ![0, 1, 0] bR hcR hbR (by decide),
      charpoly_graphF2SubQuotient 1, Fin.prod_univ_three]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, add_zero, map_zero, map_one, map_add, Nat.cast_one]
    ring
  · rw [iso_charpoly_adjMatrix_eq (induceSuccAboveIso (graphF2 2) 0),
      charpoly_of_block_partition ((graphF2 2).comap (0 : Fin 6).succAbove)
        ![0, 1, 1, 2, 2] ![1, 2, 2] (by decide) (by decide) ![0, 1, 0] b
        (by decide) (by decide) ![0, 1, 0] bR hcR hbR (by decide),
      charpoly_graphF2SubQuotient 2, Fin.prod_univ_three]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, add_zero, map_zero, map_one, map_add, map_ofNat,
      Nat.cast_ofNat]
    ring
  · rw [iso_charpoly_adjMatrix_eq (induceSuccAboveIso (graphF2 3) 0),
      charpoly_of_block_partition ((graphF2 3).comap (0 : Fin 7).succAbove)
        ![0, 1, 1, 2, 2, 2] ![1, 2, 3] (by decide) (by decide) ![0, 1, 0] b
        (by decide) (by decide) ![0, 1, 0] bR hcR hbR (by decide),
      charpoly_graphF2SubQuotient 3, Fin.prod_univ_three]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, add_zero, map_zero, map_one, map_add, map_ofNat,
      Nat.cast_ofNat]
    ring

/-- Exact polynomial difference `φ(F_2(k), X) - φ(K_{1,1,k+2}, X) = 2k X^k (X + 1)`. -/
theorem charpoly_graphF2_sub_graphK11 {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 3) :
    ((graphF2 k).adjMatrix ℝ).charpoly - ((graphK11 (4 + k)).adjMatrix ℝ).charpoly =
      C (2 * (k : ℝ)) * X ^ k * (X + 1) := by
  rw [charpoly_graphF2 hk1 hk2, charpoly_graphK11 (by omega)]
  rw [show 4 + k - 3 = k + 1 by omega, show ((4 + k : ℕ) : ℝ) = 4 + k by push_cast; rfl]
  simp only [map_add, map_sub, map_mul, map_ofNat]
  rw [pow_succ]
  ring

/-- Exact polynomial difference `φ(K_{1,k+2}, X) - φ(F_2(k) - u, X) = X^{k-1} (X^2 + 2X - k)`. -/
theorem charpoly_graphK11_induce_sub_graphF2_induce {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 3) :
    (((graphK11 (4 + k)).induce
        {z : Σ i : Fin 3, Fin (![1, 1, (4 + k) - 2] i) |
          z ≠ ⟨0, ⟨0, by simp⟩⟩}).adjMatrix ℝ).charpoly -
      (((graphF2 k).induce {x : Fin (4 + k) | x ≠ 0}).adjMatrix ℝ).charpoly =
      X ^ (k - 1) * (X ^ 2 + 2 * X - C (k : ℝ)) := by
  rw [charpoly_graphK11_induce_ne (by omega), charpoly_graphF2_induce_ne hk1 hk2]
  rw [show 4 + k - 3 = (k - 1) + 2 by omega, show ((4 + k : ℕ) : ℝ) = 4 + k by push_cast; rfl]
  simp only [map_add, map_sub, map_ofNat]
  rw [pow_add]
  ring

/-- Evaluation inequality `(graphK11 (4 + k)).charpoly.eval x < (graphF2 k).charpoly.eval x`
for `1 ≤ k ≤ 3` and `0 < x`. -/
theorem eval_charpoly_graphK11_lt_graphF2 {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 3) {x : ℝ}
    (hx : 0 < x) :
    ((graphK11 (4 + k)).adjMatrix ℝ).charpoly.eval x <
      ((graphF2 k).adjMatrix ℝ).charpoly.eval x := by
  have hsub := congrArg (Polynomial.eval x) (charpoly_graphF2_sub_graphK11 hk1 hk2)
  simp only [eval_sub, eval_mul, eval_C, eval_pow, eval_X, eval_add, eval_one] at hsub
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk1
  have hpos : 0 < 2 * (k : ℝ) * x ^ k * (x + 1) := by positivity
  linarith

/-- Evaluation inequality on deleted gadgets for `graphF2 k` (`1 ≤ k ≤ 3`, `1 ≤ x`). -/
theorem eval_charpoly_graphF2_induce_le_graphK11 {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 3) {x : ℝ}
    (hx : 1 ≤ x) :
    (((graphF2 k).induce {z : Fin (4 + k) | z ≠ 0}).adjMatrix ℝ).charpoly.eval x ≤
      (((graphK11 (4 + k)).induce
        {z : Σ i : Fin 3, Fin (![1, 1, (4 + k) - 2] i) |
          z ≠ ⟨0, ⟨0, by simp⟩⟩}).adjMatrix ℝ).charpoly.eval x := by
  have hsub := congrArg (Polynomial.eval x)
    (charpoly_graphK11_induce_sub_graphF2_induce hk1 hk2)
  simp only [eval_sub, eval_mul, eval_pow, eval_X, eval_add, eval_ofNat, eval_C] at hsub
  have hk_le : (k : ℝ) ≤ 3 := by exact_mod_cast hk2
  have hpow_nn : 0 ≤ x ^ (k - 1) := pow_nonneg (by linarith) _
  have hquad_nn : 0 ≤ x ^ 2 + 2 * x - (k : ℝ) := by
    have : (x - 1) ^ 2 + 4 * (x - 1) + (3 - (k : ℝ)) = x ^ 2 + 2 * x - (k : ℝ) := by ring
    nlinarith [sq_nonneg (x - 1)]
  linarith [mul_nonneg hpow_nn hquad_nn]

/-- Standalone spectral comparison:
`(graphF2 k).adjSpectralRadius < (graphK11 (4 + k)).adjSpectralRadius` for `1 ≤ k ≤ 3`. -/
theorem adjSpectralRadius_graphF2_lt_graphK11 {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 3) :
    (graphF2 k).adjSpectralRadius < (graphK11 (4 + k)).adjSpectralRadius := by
  have hpos : 0 < (graphF2 k).adjSpectralRadius := by
    have h2 := two_lt_adjSpectralRadius_of_triangle (by omega) (connected_graphF2 k)
      (a := 0) (b := ⟨2, by omega⟩) (c := ⟨3, by omega⟩)
      (fin_mk_ne_zero (by omega) (by omega)).symm
      (fin_mk_ne_zero (by omega) (by omega)).symm
      (Fin.ne_of_val_ne (by dsimp; omega)) (by simp) (by simp) (by simp)
    linarith
  have hev := eval_charpoly_graphK11_lt_graphF2 hk1 hk2 hpos
  rw [(adjSpectralRadius_isRoot_charpoly (graphF2 k)).eq_zero] at hev
  exact lt_adjSpectralRadius_of_charpoly_eval_neg hev

/-- Coalescence replacement for `graphF2 k` (`1 ≤ k ≤ 3`) against `graphK11 (4 + k)`. -/
theorem adjSpectralRadius_coalesce_graphF2_lt_graphK11 {V₀ : Type*} [Fintype V₀] [DecidableEq V₀]
    {G₀ : SimpleGraph V₀} [DecidableRel G₀.Adj] {u₀ : V₀} (hG₀ : G₀.Connected)
    (hdeg : 1 ≤ G₀.degree u₀) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ 3) :
    (coalesce G₀ (graphF2 k) u₀ 0).adjSpectralRadius <
      (coalesce G₀ (graphK11 (4 + k)) u₀ ⟨0, ⟨0, by simp⟩⟩).adjSpectralRadius := by
  have hρ_gt2 := two_lt_adjSpectralRadius_coalesce_of_triangle hG₀ hdeg (by omega)
    (connected_graphF2 k) (v₀ := 0) (a := ⟨2, by omega⟩) (b := ⟨3, by omega⟩)
    (fin_mk_ne_zero (by omega) (by omega)) (fin_mk_ne_zero (by omega) (by omega))
    (Fin.ne_of_val_ne (by dsimp; omega)) (by simp) (by simp) (by simp)
  exact adjSpectralRadius_coalesce_lt_of_charpoly_lt_of_induce_le hG₀ hdeg
    (connected_graphF2 k) (eval_charpoly_graphK11_lt_graphF2 hk1 hk2 (by linarith))
    (eval_charpoly_graphF2_induce_le_graphK11 hk1 hk2 (by linarith))

/-! ### 6. Case 3.2.1 `(1, 2)` Gadget `graphH321` vs `K_{1,1,4}` -/

/-- Case 3.2.1 `(1, 2)` gadget on `Fin 6` (`{0=u, 1=v_1, 2=v_2, 3=x_1, 4=w_1, 5=w_2}`) with edges
`{01, 02, 03, 12, 14, 15, 34, 35}`. -/
def graphH321 : SimpleGraph (Fin 6) where
  Adj a b :=
    (a = 0 ∧ (b = 1 ∨ b = 2 ∨ b = 3)) ∨ (b = 0 ∧ (a = 1 ∨ a = 2 ∨ a = 3)) ∨
    (a = 1 ∧ b = 2) ∨ (b = 1 ∧ a = 2) ∨
    ((a = 1 ∨ a = 3) ∧ (b = 4 ∨ b = 5)) ∨ ((b = 1 ∨ b = 3) ∧ (a = 4 ∨ a = 5))
  symm := ⟨fun _ _ h ↦ by tauto⟩
  loopless := ⟨fun a h ↦ by rcases h with h | h | h | h | h | h <;> omega⟩

/-- Definitional unfolding of `graphH321`. -/
lemma graphH321_def :
    graphH321.Adj = fun a b : Fin 6 ↦
      (a = 0 ∧ (b = 1 ∨ b = 2 ∨ b = 3)) ∨ (b = 0 ∧ (a = 1 ∨ a = 2 ∨ a = 3)) ∨
      (a = 1 ∧ b = 2) ∨ (b = 1 ∧ a = 2) ∨
      ((a = 1 ∨ a = 3) ∧ (b = 4 ∨ b = 5)) ∨ ((b = 1 ∨ b = 3) ∧ (a = 4 ∨ a = 5)) := by rfl

/-- Adjacency characterization for `graphH321`. -/
@[simp, grind =]
lemma graphH321_adj (a b : Fin 6) :
    graphH321.Adj a b ↔
      (a = 0 ∧ (b = 1 ∨ b = 2 ∨ b = 3)) ∨ (b = 0 ∧ (a = 1 ∨ a = 2 ∨ a = 3)) ∨
      (a = 1 ∧ b = 2) ∨ (b = 1 ∧ a = 2) ∨
      ((a = 1 ∨ a = 3) ∧ (b = 4 ∨ b = 5)) ∨ ((b = 1 ∨ b = 3) ∧ (a = 4 ∨ a = 5)) := by
  rw [graphH321_def]

/-- Decidable adjacency on `graphH321`. -/
instance instDecidableRelGraphH321Adj : DecidableRel graphH321.Adj :=
  fun a b ↦ decidable_of_iff
    ((a = 0 ∧ (b = 1 ∨ b = 2 ∨ b = 3)) ∨ (b = 0 ∧ (a = 1 ∨ a = 2 ∨ a = 3)) ∨
      (a = 1 ∧ b = 2) ∨ (b = 1 ∧ a = 2) ∨
      ((a = 1 ∨ a = 3) ∧ (b = 4 ∨ b = 5)) ∨ ((b = 1 ∨ b = 3) ∧ (a = 4 ∨ a = 5)))
    (graphH321_adj a b).symm

/-- `graphH321` is connected. -/
theorem connected_graphH321 : graphH321.Connected := by
  have h0 : ∀ x : Fin 6, graphH321.Reachable 0 x := fun x ↦ by
    fin_cases x
    · exact Reachable.refl 0
    · exact Adj.reachable (by simp)
    · exact Adj.reachable (by simp)
    · exact Adj.reachable (by simp)
    · exact (Adj.reachable (by simp : graphH321.Adj 0 1)).trans
        (Adj.reachable (by simp : graphH321.Adj 1 4))
    · exact (Adj.reachable (by simp : graphH321.Adj 0 1)).trans
        (Adj.reachable (by simp : graphH321.Adj 1 5))
  exact ⟨fun a b ↦ (h0 a).symm.trans (h0 b)⟩

/-- Exact characteristic polynomial of `graphH321`:
$\varphi(H_{321}, X) = X^6 - 8 X^4 - 2 X^3 + 7 X^2$. -/
theorem charpoly_graphH321 :
    (graphH321.adjMatrix ℝ).charpoly = X ^ 6 - 8 * X ^ 4 - 2 * X ^ 3 + 7 * X ^ 2 := by
  let b : Fin 5 → Fin 5 → ℕ :=
    ![![0, 1, 1, 1, 0], ![1, 0, 1, 0, 1], ![1, 1, 0, 0, 0],
      ![1, 0, 0, 0, 1], ![0, 1, 0, 1, 0]]
  let bR : Matrix (Fin 5) (Fin 5) ℝ :=
    Matrix.of ![![0, 1, 1, 1, 0], ![1, 0, 1, 0, 1], ![1, 1, 0, 0, 0],
      ![1, 0, 0, 0, 1], ![0, 1, 0, 1, 0]]
  have hbR : ∀ i j, bR i j = (b i j : ℝ) := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [b, bR]
  rw [charpoly_of_block_partition graphH321 ![0, 1, 2, 3, 4, 4] ![1, 1, 1, 1, 2]
      (by decide) (by decide) 0 b (by decide) (by decide) 0 bR (fun _ ↦ by simp) hbR (by decide),
    charpoly_fin_five_eq, Fin.prod_univ_five]
  dsimp only
  simp only [Fin.isValue, ↓reduceIte, fin5_ne,
    Matrix.shiftedBlockEquitableQuotient_apply, bR, Matrix.of_apply, Pi.zero_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  norm_num
  simp only [map_ofNat]
  ring

/-- Exact characteristic polynomial of `graphH321 - 0`:
$\varphi(H_{321} - u, X) = X^5 - 5 X^3 + 2 X$. -/
theorem charpoly_graphH321_induce_ne :
    ((graphH321.induce {x : Fin 6 | x ≠ 0}).adjMatrix ℝ).charpoly =
      X ^ 5 - 5 * X ^ 3 + 2 * X := by
  let b : Fin 4 → Fin 4 → ℕ := ![![0, 1, 0, 1], ![1, 0, 0, 0], ![0, 0, 0, 1], ![1, 0, 1, 0]]
  let bR : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of ![![0, 1, 0, 1], ![1, 0, 0, 0], ![0, 0, 0, 1], ![1, 0, 1, 0]]
  have hbR : ∀ i j, bR i j = (b i j : ℝ) := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [b, bR]
  rw [iso_charpoly_adjMatrix_eq (induceSuccAboveIso graphH321 0),
    charpoly_of_block_partition (graphH321.comap (0 : Fin 6).succAbove)
      ![0, 1, 2, 3, 3] ![1, 1, 1, 2] (by decide) (by decide) 0 b
      (by decide) (by decide) 0 bR (fun _ ↦ by simp) hbR (by decide),
    charpoly_fin_four_eq, Fin.prod_univ_four]
  dsimp only
  simp only [Fin.isValue, ↓reduceIte, fin4_ne,
    Matrix.shiftedBlockEquitableQuotient_apply, bR, Matrix.of_apply, Pi.zero_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]
  norm_num
  simp only [map_ofNat]
  ring

/-- Exact polynomial difference `φ(H_{321}, X) - φ(K_{1,1,4}, X) = X^4 + 6 X^3 + 7 X^2`. -/
theorem charpoly_graphH321_sub_graphK11 :
    (graphH321.adjMatrix ℝ).charpoly - ((graphK11 6).adjMatrix ℝ).charpoly =
      X ^ 4 + 6 * X ^ 3 + 7 * X ^ 2 := by
  rw [charpoly_graphH321, charpoly_graphK11 (by omega)]
  simp only [Nat.cast_ofNat, map_sub, map_mul, map_ofNat]
  ring

/-- Exact polynomial difference `φ(K_{1,4}, X) - φ(H_{321} - u, X) = X^3 - 2 X`. -/
theorem charpoly_graphK11_induce_sub_graphH321_induce :
    (((graphK11 6).induce
        {z : Σ i : Fin 3, Fin (![1, 1, 6 - 2] i) |
          z ≠ ⟨0, ⟨0, by simp⟩⟩}).adjMatrix ℝ).charpoly -
      ((graphH321.induce {x : Fin 6 | x ≠ 0}).adjMatrix ℝ).charpoly = X ^ 3 - 2 * X := by
  rw [charpoly_graphK11_induce_ne (by omega), charpoly_graphH321_induce_ne]
  simp only [Nat.cast_ofNat, map_sub, map_ofNat]
  ring

private lemma eval_charpoly_graphK11_lt_graphH321 {x : ℝ} (hx : 0 < x) :
    ((graphK11 6).adjMatrix ℝ).charpoly.eval x < (graphH321.adjMatrix ℝ).charpoly.eval x := by
  have hsub := congrArg (Polynomial.eval x) charpoly_graphH321_sub_graphK11
  simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_ofNat] at hsub
  have hpos : 0 < x ^ 4 + 6 * x ^ 3 + 7 * x ^ 2 := by positivity
  linarith

/-- Evaluation inequality on deleted gadgets for `graphH321` (`2 ≤ x`). -/
theorem eval_charpoly_graphH321_induce_le_graphK11 {x : ℝ} (hx : 2 ≤ x) :
    ((graphH321.induce {z : Fin 6 | z ≠ 0}).adjMatrix ℝ).charpoly.eval x ≤
      (((graphK11 6).induce
        {z : Σ i : Fin 3, Fin (![1, 1, 6 - 2] i) |
          z ≠ ⟨0, ⟨0, by simp⟩⟩}).adjMatrix ℝ).charpoly.eval x := by
  have hsub := congrArg (Polynomial.eval x) charpoly_graphK11_induce_sub_graphH321_induce
  simp only [eval_sub, eval_mul, eval_pow, eval_X, eval_ofNat] at hsub
  have hx2 : 2 ≤ x ^ 2 := by nlinarith
  have hnn : 0 ≤ x * (x ^ 2 - 2) := mul_nonneg (by linarith) (by linarith)
  linarith

/-- Standalone spectral comparison:
`graphH321.adjSpectralRadius < (graphK11 6).adjSpectralRadius`. -/
theorem adjSpectralRadius_graphH321_lt_graphK11 :
    graphH321.adjSpectralRadius < (graphK11 6).adjSpectralRadius := by
  have hpos : 0 < graphH321.adjSpectralRadius := by
    have h2 := two_lt_adjSpectralRadius_of_triangle (by omega) connected_graphH321
      (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide)
      (by simp) (by simp) (by simp)
    linarith
  have hev := eval_charpoly_graphK11_lt_graphH321 hpos
  rw [(adjSpectralRadius_isRoot_charpoly graphH321).eq_zero] at hev
  exact lt_adjSpectralRadius_of_charpoly_eval_neg hev

/-- Coalescence replacement for `graphH321` against `graphK11 6`. -/
theorem adjSpectralRadius_coalesce_graphH321_lt_graphK11 {V₀ : Type*} [Fintype V₀]
    [DecidableEq V₀] {G₀ : SimpleGraph V₀} [DecidableRel G₀.Adj] {u₀ : V₀}
    (hG₀ : G₀.Connected) (hdeg : 1 ≤ G₀.degree u₀) :
    (coalesce G₀ graphH321 u₀ 0).adjSpectralRadius <
      (coalesce G₀ (graphK11 6) u₀ ⟨0, ⟨0, by simp⟩⟩).adjSpectralRadius := by
  have hρ_gt2 := two_lt_adjSpectralRadius_coalesce_of_triangle hG₀ hdeg (by omega)
    connected_graphH321 (v₀ := 0) (a := 1) (b := 2) (by decide) (by decide) (by decide)
    (by simp) (by simp) (by simp)
  exact adjSpectralRadius_coalesce_lt_of_charpoly_lt_of_induce_le hG₀ hdeg
    connected_graphH321 (eval_charpoly_graphK11_lt_graphH321 (by linarith))
    (eval_charpoly_graphH321_induce_le_graphK11 hρ_gt2.le)

/-! ### 7. Case 2(c) `(X_0' = \emptyset, |Y_1| = 2)` Gadget `graphH2c` vs `K_{1,1,4}` -/

/-- Case 2(c) `X_0' = \emptyset, |Y_1| = 2` gadget on `Fin 6`
(`{0=u, 1=x_0, 2=v_1, 3=v_2, 4=w_1, 5=w_2}`) with edges `{01, 02, 03, 23, 24, 25, 34, 35}`. -/
def graphH2c : SimpleGraph (Fin 6) where
  Adj a b :=
    (a = 0 ∧ (b = 1 ∨ b = 2 ∨ b = 3)) ∨ (b = 0 ∧ (a = 1 ∨ a = 2 ∨ a = 3)) ∨
    (a = 2 ∧ b = 3) ∨ (b = 2 ∧ a = 3) ∨
    ((a = 2 ∨ a = 3) ∧ (b = 4 ∨ b = 5)) ∨ ((b = 2 ∨ b = 3) ∧ (a = 4 ∨ a = 5))
  symm := ⟨fun _ _ h ↦ by tauto⟩
  loopless := ⟨fun a h ↦ by rcases h with h | h | h | h | h | h <;> omega⟩

/-- Definitional unfolding of `graphH2c`. -/
lemma graphH2c_def :
    graphH2c.Adj = fun a b : Fin 6 ↦
      (a = 0 ∧ (b = 1 ∨ b = 2 ∨ b = 3)) ∨ (b = 0 ∧ (a = 1 ∨ a = 2 ∨ a = 3)) ∨
      (a = 2 ∧ b = 3) ∨ (b = 2 ∧ a = 3) ∨
      ((a = 2 ∨ a = 3) ∧ (b = 4 ∨ b = 5)) ∨ ((b = 2 ∨ b = 3) ∧ (a = 4 ∨ a = 5)) := by rfl

/-- Adjacency characterization for `graphH2c`. -/
@[simp, grind =]
lemma graphH2c_adj (a b : Fin 6) :
    graphH2c.Adj a b ↔
      (a = 0 ∧ (b = 1 ∨ b = 2 ∨ b = 3)) ∨ (b = 0 ∧ (a = 1 ∨ a = 2 ∨ a = 3)) ∨
      (a = 2 ∧ b = 3) ∨ (b = 2 ∧ a = 3) ∨
      ((a = 2 ∨ a = 3) ∧ (b = 4 ∨ b = 5)) ∨ ((b = 2 ∨ b = 3) ∧ (a = 4 ∨ a = 5)) := by
  rw [graphH2c_def]

/-- Decidable adjacency on `graphH2c`. -/
instance instDecidableRelGraphH2cAdj : DecidableRel graphH2c.Adj :=
  fun a b ↦ decidable_of_iff
    ((a = 0 ∧ (b = 1 ∨ b = 2 ∨ b = 3)) ∨ (b = 0 ∧ (a = 1 ∨ a = 2 ∨ a = 3)) ∨
      (a = 2 ∧ b = 3) ∨ (b = 2 ∧ a = 3) ∨
      ((a = 2 ∨ a = 3) ∧ (b = 4 ∨ b = 5)) ∨ ((b = 2 ∨ b = 3) ∧ (a = 4 ∨ a = 5)))
    (graphH2c_adj a b).symm

/-- `graphH2c` is connected. -/
theorem connected_graphH2c : graphH2c.Connected := by
  have h0 : ∀ x : Fin 6, graphH2c.Reachable 0 x := fun x ↦ by
    fin_cases x
    · exact Reachable.refl 0
    · exact Adj.reachable (by simp)
    · exact Adj.reachable (by simp)
    · exact Adj.reachable (by simp)
    · exact (Adj.reachable (by simp : graphH2c.Adj 0 2)).trans
        (Adj.reachable (by simp : graphH2c.Adj 2 4))
    · exact (Adj.reachable (by simp : graphH2c.Adj 0 2)).trans
        (Adj.reachable (by simp : graphH2c.Adj 2 5))
  exact ⟨fun a b ↦ (h0 a).symm.trans (h0 b)⟩

/-- Exact characteristic polynomial of `graphH2c`:
$\varphi(H_{2c}, X) = X^6 - 8 X^4 - 6 X^3 + 5 X^2 + 4 X$. -/
theorem charpoly_graphH2c :
    (graphH2c.adjMatrix ℝ).charpoly =
      X ^ 6 - 8 * X ^ 4 - 6 * X ^ 3 + 5 * X ^ 2 + 4 * X := by
  let b : Fin 4 → Fin 4 → ℕ :=
    ![![0, 1, 1, 0], ![1, 0, 0, 0], ![1, 0, 0, 1], ![0, 0, 1, 0]]
  let bR : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of ![![0, 1, 1, 0], ![1, 0, 0, 0], ![1, 0, 0, 1], ![0, 0, 1, 0]]
  have hcR : ∀ i, (![0, 0, 1, 0] : Fin 4 → ℝ) i = ((![0, 0, 1, 0] : Fin 4 → ℕ) i : ℝ) :=
    fun i ↦ by fin_cases i <;> simp
  have hbR : ∀ i j, bR i j = (b i j : ℝ) := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [b, bR]
  rw [charpoly_of_block_partition graphH2c ![0, 1, 2, 2, 3, 3] ![1, 1, 2, 2]
      (by decide) (by decide) ![0, 0, 1, 0] b (by decide) (by decide) ![0, 0, 1, 0] bR
      hcR hbR (by decide),
    charpoly_fin_four_eq, Fin.prod_univ_four]
  dsimp only
  simp only [Fin.isValue, ↓reduceIte, fin4_ne,
    Matrix.shiftedBlockEquitableQuotient_apply, bR, Matrix.of_apply, Pi.zero_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons]
  norm_num
  simp only [map_ofNat]
  ring

/-- Exact characteristic polynomial of `graphH2c - 0`:
$\varphi(H_{2c} - u, X) = X^5 - 5 X^3 - 4 X^2$. -/
theorem charpoly_graphH2c_induce_ne :
    ((graphH2c.induce {x : Fin 6 | x ≠ 0}).adjMatrix ℝ).charpoly =
      X ^ 5 - 5 * X ^ 3 - 4 * X ^ 2 := by
  let b : Fin 3 → Fin 3 → ℕ := ![![0, 0, 0], ![0, 0, 1], ![0, 1, 0]]
  let bR : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![0, 0, 0], ![0, 0, 1], ![0, 1, 0]]
  have hcR : ∀ i, (![0, 1, 0] : Fin 3 → ℝ) i = ((![0, 1, 0] : Fin 3 → ℕ) i : ℝ) :=
    fun i ↦ by fin_cases i <;> simp
  have hbR : ∀ i j, bR i j = (b i j : ℝ) := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [b, bR]
  rw [iso_charpoly_adjMatrix_eq (induceSuccAboveIso graphH2c 0),
    charpoly_of_block_partition (graphH2c.comap (0 : Fin 6).succAbove)
      ![0, 1, 1, 2, 2] ![1, 2, 2] (by decide) (by decide) ![0, 1, 0] b
      (by decide) (by decide) ![0, 1, 0] bR hcR hbR (by decide),
    charpoly_fin_three_eq, Fin.prod_univ_three]
  simp only [Fin.isValue, ↓reduceIte, fin3_ne,
    Matrix.shiftedBlockEquitableQuotient_apply, bR, Matrix.of_apply, Pi.zero_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  norm_num
  simp only [map_ofNat]
  ring

/-- Exact polynomial difference `φ(H_{2c}, X) - φ(K_{1,1,4}, X) = X^4 + 2 X^3 + 5 X^2 + 4 X`. -/
theorem charpoly_graphH2c_sub_graphK11 :
    (graphH2c.adjMatrix ℝ).charpoly - ((graphK11 6).adjMatrix ℝ).charpoly =
      X ^ 4 + 2 * X ^ 3 + 5 * X ^ 2 + 4 * X := by
  rw [charpoly_graphH2c, charpoly_graphK11 (by omega)]
  simp only [Nat.cast_ofNat, map_sub, map_mul, map_ofNat]
  ring

/-- Exact polynomial difference `φ(K_{1,4}, X) - φ(H_{2c} - u, X) = X^3 + 4 X^2`. -/
theorem charpoly_graphK11_induce_sub_graphH2c_induce :
    (((graphK11 6).induce
        {z : Σ i : Fin 3, Fin (![1, 1, 6 - 2] i) |
          z ≠ ⟨0, ⟨0, by simp⟩⟩}).adjMatrix ℝ).charpoly -
      ((graphH2c.induce {x : Fin 6 | x ≠ 0}).adjMatrix ℝ).charpoly = X ^ 3 + 4 * X ^ 2 := by
  rw [charpoly_graphK11_induce_ne (by omega), charpoly_graphH2c_induce_ne]
  simp only [Nat.cast_ofNat, map_sub, map_ofNat]
  ring

private lemma eval_charpoly_graphK11_lt_graphH2c {x : ℝ} (hx : 0 < x) :
    ((graphK11 6).adjMatrix ℝ).charpoly.eval x < (graphH2c.adjMatrix ℝ).charpoly.eval x := by
  have hsub := congrArg (Polynomial.eval x) charpoly_graphH2c_sub_graphK11
  simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_ofNat] at hsub
  have hpos : 0 < x ^ 4 + 2 * x ^ 3 + 5 * x ^ 2 + 4 * x := by positivity
  linarith

/-- Evaluation inequality on deleted gadgets for `graphH2c` (`0 < x`). -/
theorem eval_charpoly_graphH2c_induce_le_graphK11 {x : ℝ} (hx : 0 < x) :
    ((graphH2c.induce {z : Fin 6 | z ≠ 0}).adjMatrix ℝ).charpoly.eval x ≤
      (((graphK11 6).induce
        {z : Σ i : Fin 3, Fin (![1, 1, 6 - 2] i) |
          z ≠ ⟨0, ⟨0, by simp⟩⟩}).adjMatrix ℝ).charpoly.eval x := by
  have hsub := congrArg (Polynomial.eval x) charpoly_graphK11_induce_sub_graphH2c_induce
  simp only [eval_sub, eval_add, eval_mul, eval_pow, eval_X, eval_ofNat] at hsub
  have hpos : 0 < x ^ 3 + 4 * x ^ 2 := by positivity
  linarith

/-- Standalone spectral comparison:
`graphH2c.adjSpectralRadius < (graphK11 6).adjSpectralRadius`. -/
theorem adjSpectralRadius_graphH2c_lt_graphK11 :
    graphH2c.adjSpectralRadius < (graphK11 6).adjSpectralRadius := by
  have hpos : 0 < graphH2c.adjSpectralRadius := by
    have h2 := two_lt_adjSpectralRadius_of_triangle (by omega) connected_graphH2c
      (a := 0) (b := 2) (c := 3) (by decide) (by decide) (by decide)
      (by simp) (by simp) (by simp)
    linarith
  have hev := eval_charpoly_graphK11_lt_graphH2c hpos
  rw [(adjSpectralRadius_isRoot_charpoly graphH2c).eq_zero] at hev
  exact lt_adjSpectralRadius_of_charpoly_eval_neg hev

/-- Coalescence replacement for `graphH2c` against `graphK11 6`. -/
theorem adjSpectralRadius_coalesce_graphH2c_lt_graphK11 {V₀ : Type*} [Fintype V₀]
    [DecidableEq V₀] {G₀ : SimpleGraph V₀} [DecidableRel G₀.Adj] {u₀ : V₀}
    (hG₀ : G₀.Connected) (hdeg : 1 ≤ G₀.degree u₀) :
    (coalesce G₀ graphH2c u₀ 0).adjSpectralRadius <
      (coalesce G₀ (graphK11 6) u₀ ⟨0, ⟨0, by simp⟩⟩).adjSpectralRadius := by
  have hρ_gt2 := two_lt_adjSpectralRadius_coalesce_of_triangle hG₀ hdeg (by omega)
    connected_graphH2c (v₀ := 0) (a := 2) (b := 3) (by decide) (by decide) (by decide)
    (by simp) (by simp) (by simp)
  exact adjSpectralRadius_coalesce_lt_of_charpoly_lt_of_induce_le hG₀ hdeg
    connected_graphH2c (eval_charpoly_graphK11_lt_graphH2c (by linarith))
    (eval_charpoly_graphH2c_induce_le_graphK11 (by linarith))

end Papers.arxiv_2406_17820

end
