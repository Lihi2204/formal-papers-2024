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

public import PaperLib.Combinatorics.SpectralGraph.BipartiteExtremal
public import PaperLib.LinearAlgebra.Matrix.EquitablePartition
public import Papers.arxiv_2406_17820.CoalescenceSpectrum
public import Papers.arxiv_2406_17820.Preliminaries

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4 Spectral Comparison Preliminaries (`H_{n,r}`, `H'_{n,r}`, and Windmill Variants)

This module formalizes the characteristic-polynomial and equitable-quotient spectral bounds in
Section 4 of Xu and Zhou (`arXiv:2406.17820`, lines 478–609):

1. Characteristic polynomials of `completeBipartiteGraph (Fin a) (Fin b)` and vertex-deleted
   isomorphisms for `K_{3,m}`.
2. **Lemma 4.2**: $\rho(H'_{n,r}) \le \rho(H_{n,r})$ for $r \ge 1$ and
   $n \ge 3r + 6$, with equality if and only if $n = 3r + 6$.
3. **Lemma 4.3**: $\rho(H_{n,r}) < \rho(K_{3, n-3})$ for $r \ge 1$ and
   $n \ge 3r + 4$, together with **Corollary 4.1**.
4. **Lemma 4.4**: exact spectral radius of `windmillGraph r` ($K_1 \vee rK_3$,
   `card_windmillGraph_vertex`), the `n = 7` counterexample `windmillGraph_two_gt_graphK3_seven`
   ($\sqrt{12} < 1 + \sqrt{7}$), the repaired inequality for $n \ge 10$,
   $n \equiv 1 \pmod{3}$, and parts (ii)–(iii) for $K_1 \vee (K_2 \cup rK_3)$
   (`windmillPlusK2Graph`, `card_windmillPlusK2Graph_vertex`) and $K_1 \vee (K_1 \cup rK_3)$
   (`windmillPlusK1Graph`, `card_windmillPlusK1Graph_vertex`).
5. **Lemma 4.5**: $\rho(K_1 \vee (K_{1,t} \cup rK_3)) < \rho(K_{1,1,n-2})$
   (`windmillPlusStarGraph`, `card_windmillPlusStarGraph_vertex`) for all $t \ge 2$ and
   $r \ge 1$, proved via the $4 \times 4$ equitable quotient polynomial
   $(x-2)(x+1)(x^2-x-2t) - 3r(x^2-t)$.

## Formalization Notes

* Section 4, Lemma 4.4(i): the printed lower bound $n \ge 7$ fails at $n = 7$,
  where $K_1 \vee 2K_3$ is a connected `DCC₁`-free $7$-vertex graph with
  $\rho(K_{3,4}) = \sqrt{12} < 1 + \sqrt{7} = \rho(K_1 \vee 2K_3)$
  (`windmillGraph_two_gt_graphK3_seven`); the bound holds for $n \ge 10$ with $n \equiv 1 \pmod 3$
  (`adjSpectralRadius_windmillGraph_lt_graphK3`).
* Section 4, Lemma 4.5: the printed eigenvector comparison
  $\frac{1}{\rho - 2} < \frac{\rho + t}{\rho^2 - t}$ fails when $t = 2$ (where the difference is
  $\frac{-2}{(\rho-2)(\rho^2-2)} < 0$); Lemma 4.5 holds for all $t \ge 2, r \ge 1$ via the
  $4 \times 4$ equitable quotient polynomial
  (`adjSpectralRadius_windmillPlusStarGraph_lt_graphK11`).
-/

public section

namespace Papers.arxiv_2406_17820

open SimpleGraph Polynomial
open scoped Matrix

private lemma adjSpectralRadius_congr_graph {V : Type*} [Fintype V] {G₁ G₂ : SimpleGraph V}
    [d₁ : DecidableRel G₁.Adj] [d₂ : DecidableRel G₂.Adj] (h : G₁ = G₂) :
    G₁.adjSpectralRadius = G₂.adjSpectralRadius := by
  cases h; exact SimpleGraph.adjSpectralRadius_congr d₁ d₂

private lemma charpoly_fin_three_eq (M : Matrix (Fin 3) (Fin 3) ℝ) :
    M.charpoly =
      (X - C (M 0 0)) * ((X - C (M 1 1)) * (X - C (M 2 2)) - C (M 1 2) * C (M 2 1)) -
      C (M 0 1) * (C (M 1 0) * (X - C (M 2 2)) + C (M 1 2) * C (M 2 0)) -
      C (M 0 2) * (C (M 1 0) * C (M 2 1) + (X - C (M 1 1)) * C (M 2 0)) := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp only [Matrix.charmatrix, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
    RingHom.mapMatrix_apply, Matrix.map_apply, Fin.isValue, ↓reduceIte,
    show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
    show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
    show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, zero_sub]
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

/-! ### 1. Characteristic Polynomial of Complete Bipartite Graphs and Vertex Deletions -/

/-- Graph isomorphisms preserve the characteristic polynomial of the real adjacency matrix. -/
theorem iso_charpoly_adjMatrix_eq {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W]
    [DecidableEq W] {G : SimpleGraph V} [DecidableRel G.Adj] {H : SimpleGraph W}
    [DecidableRel H.Adj] (e : G ≃g H) :
    (G.adjMatrix ℝ).charpoly = (H.adjMatrix ℝ).charpoly := by
  have hmat : Matrix.reindex e.toEquiv e.toEquiv (G.adjMatrix ℝ) = H.adjMatrix ℝ := by
    ext i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, SimpleGraph.adjMatrix_apply]
    exact if_congr e.symm.map_adj_iff rfl rfl
  rw [← hmat, Matrix.charpoly_reindex]

/-- Characteristic polynomial of `completeBipartiteGraph (Fin a) (Fin b)` for `1 ≤ a, 1 ≤ b`:
$\varphi(K_{a,b}, X) = X^{a + b - 2} (X^2 - ab)$. -/
theorem charpoly_completeBipartiteGraph_fin {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    [DecidableRel (completeBipartiteGraph (Fin a) (Fin b)).Adj] :
    ((completeBipartiteGraph (Fin a) (Fin b)).adjMatrix ℝ).charpoly =
      X ^ (a + b - 2) * (X ^ 2 - C ((a : ℝ) * b)) := by
  let p : Fin 2 → ℕ := ![a, b]
  have hp : ∀ i : Fin 2, 1 ≤ p i := fun i ↦ by fin_cases i <;> assumption
  let bMat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 0]]
  let e : Fin a ⊕ Fin b ≃ Σ i : Fin 2, Fin (p i) :=
    { toFun := fun | .inl x => ⟨0, x⟩ | .inr y => ⟨1, y⟩
      invFun := fun
        | ⟨0, x⟩ => .inl x
        | ⟨1, y⟩ => .inr y
      left_inv := fun | .inl _ => rfl | .inr _ => rfl
      right_inv := fun | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl }
  have hmat :
      Matrix.reindex e e ((completeBipartiteGraph (Fin a) (Fin b)).adjMatrix ℝ) =
        Matrix.shiftedBlockEquitableMatrix p 0 0 bMat := by
    ext u v
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, SimpleGraph.adjMatrix_apply,
      Matrix.shiftedBlockEquitableMatrix_apply, Pi.zero_apply]
    by_cases hsame : u = v
    · subst hsame; simp
    · rcases u with ⟨i₁, x₁⟩; rcases v with ⟨i₂, x₂⟩
      simp only [hsame, ↓reduceIte]
      fin_cases i₁ <;> fin_cases i₂ <;> simp [e, bMat, Sum.isLeft, Sum.isRight]
  rw [← Matrix.charpoly_reindex e ((completeBipartiteGraph (Fin a) (Fin b)).adjMatrix ℝ), hmat,
    Matrix.charpoly_shiftedBlockEquitableMatrix p hp 0 0 bMat]
  have hq : (Matrix.shiftedBlockEquitableQuotient p 0 0 bMat).charpoly =
      X ^ 2 - C ((a : ℝ) * b) := by
    rw [Matrix.charpoly, Matrix.det_fin_two]
    simp [Matrix.charmatrix, Matrix.shiftedBlockEquitableQuotient_apply, bMat, p]
    ring
  have hprod : (∏ i : Fin 2, (X - C ((0 : Fin 2 → ℝ) i - (0 : Fin 2 → ℝ) i)) ^ (p i - 1)) =
      X ^ (a + b - 2) := by
    rw [Fin.prod_univ_two]
    simp only [Pi.zero_apply, sub_zero, map_zero, p, Matrix.cons_val_zero, Matrix.cons_val_one,
      ← pow_add]
    congr 1; omega
  rw [hq, hprod, mul_comm]

/-- Deleting `Sum.inl ⟨0, ha⟩` from `completeBipartiteGraph (Fin a) (Fin b)` yields
`completeBipartiteGraph (Fin (a - 1)) (Fin b)`. -/
def completeBipartiteGraphInduceNeInlIso (a b : ℕ) (ha : 1 ≤ a) :
    (completeBipartiteGraph (Fin a) (Fin b)).induce
        {y : Fin a ⊕ Fin b | y ≠ Sum.inl (⟨0, ha⟩ : Fin a)} ≃g
      completeBipartiteGraph (Fin (a - 1)) (Fin b) where
  toFun
    | ⟨.inl i, hi⟩ => .inl ⟨i.1 - 1, by
        have h0 : i.1 ≠ 0 := fun h ↦ hi (congrArg Sum.inl (Fin.ext h))
        omega⟩
    | ⟨.inr j, _⟩ => .inr j
  invFun
    | .inl i => ⟨.inl ⟨i.1 + 1, by omega⟩, by simp [Fin.ext_iff]⟩
    | .inr j => ⟨.inr j, by simp⟩
  left_inv := by
    rintro ⟨i | j, h⟩
    · refine Subtype.ext (congrArg Sum.inl (Fin.ext ?_))
      have h0 : i.1 ≠ 0 := fun h0 ↦ h (congrArg Sum.inl (Fin.ext h0))
      dsimp; omega
    · rfl
  right_inv := by
    rintro (i | j)
    · exact congrArg Sum.inl (Fin.ext rfl)
    · rfl
  map_rel_iff' := by
    rintro ⟨x₁ | y₁, h₁⟩ ⟨x₂ | y₂, h₂⟩ <;> simp

/-- Deleting `Sum.inr ⟨0, hb⟩` from `completeBipartiteGraph (Fin a) (Fin b)` yields
`completeBipartiteGraph (Fin a) (Fin (b - 1))`. -/
def completeBipartiteGraphInduceNeInrIso (a b : ℕ) (hb : 1 ≤ b) :
    (completeBipartiteGraph (Fin a) (Fin b)).induce
        {y : Fin a ⊕ Fin b | y ≠ Sum.inr (⟨0, hb⟩ : Fin b)} ≃g
      completeBipartiteGraph (Fin a) (Fin (b - 1)) where
  toFun
    | ⟨.inl i, _⟩ => .inl i
    | ⟨.inr j, hj⟩ => .inr ⟨j.1 - 1, by
        have h0 : j.1 ≠ 0 := fun h ↦ hj (congrArg Sum.inr (Fin.ext h))
        omega⟩
  invFun
    | .inl i => ⟨.inl i, by simp⟩
    | .inr j => ⟨.inr ⟨j.1 + 1, by omega⟩, by simp [Fin.ext_iff]⟩
  left_inv := by
    rintro ⟨i | j, h⟩
    · rfl
    · refine Subtype.ext (congrArg Sum.inr (Fin.ext ?_))
      have h0 : j.1 ≠ 0 := fun h0 ↦ h (congrArg Sum.inr (Fin.ext h0))
      dsimp; omega
  right_inv := by
    rintro (i | j)
    · rfl
    · exact congrArg Sum.inr (Fin.ext rfl)
  map_rel_iff' := by
    rintro ⟨x₁ | y₁, h₁⟩ ⟨x₂ | y₂, h₂⟩ <;> simp

/-- Characteristic polynomial of `K_{3,m}` with a degree-`m` vertex (`Sum.inl 0`) deleted. -/
theorem charpoly_completeBipartiteGraph_fin_three_sub_inl {m : ℕ} (hm : 1 ≤ m)
    [DecidableRel (completeBipartiteGraph (Fin 3) (Fin m)).Adj] :
    (((completeBipartiteGraph (Fin 3) (Fin m)).induce
        {y : Fin 3 ⊕ Fin m | y ≠ Sum.inl 0}).adjMatrix ℝ).charpoly =
      X ^ m * (X ^ 2 - C (2 * (m : ℝ))) := by
  classical
  have hiso := completeBipartiteGraphInduceNeInlIso 3 m (by omega)
  rw [show (0 : Fin 3) = ⟨0, by omega⟩ from rfl, iso_charpoly_adjMatrix_eq hiso,
    charpoly_completeBipartiteGraph_fin (by omega) hm]
  norm_num [show 3 - 1 = 2 by rfl, show 2 + m - 2 = m by omega]

/-- Characteristic polynomial of `K_{3,m}` with a degree-`3` vertex (`Sum.inr 0`) deleted. -/
theorem charpoly_completeBipartiteGraph_fin_three_sub_inr {m : ℕ} (hm : 2 ≤ m)
    [DecidableRel (completeBipartiteGraph (Fin 3) (Fin m)).Adj] :
    (((completeBipartiteGraph (Fin 3) (Fin m)).induce
        {y : Fin 3 ⊕ Fin m | y ≠ Sum.inr (⟨0, by omega⟩ : Fin m)}).adjMatrix ℝ).charpoly =
      X ^ m * (X ^ 2 - C (3 * ((m : ℝ) - 1))) := by
  classical
  have hiso := completeBipartiteGraphInduceNeInrIso 3 m (by omega)
  rw [iso_charpoly_adjMatrix_eq hiso, charpoly_completeBipartiteGraph_fin (by omega) (by omega)]
  have hm_cast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - (1 : ℕ) := Nat.cast_sub (by omega)
  rw [show 3 + (m - 1) - 2 = m by omega, hm_cast]
  norm_num

/-! ### 2. Lemmas 4.2, 4.3, and Corollary 4.1 (`H_{n,r}`, `H'_{n,r}`, and `K_{3,n-3}`) -/

private lemma connected_completeBipartiteGraph_fin {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (completeBipartiteGraph (Fin a) (Fin b)).Connected := by
  let a0 : Fin a := ⟨0, ha⟩
  let b0 : Fin b := ⟨0, hb⟩
  have : Nonempty (Fin a ⊕ Fin b) := ⟨.inl a0⟩
  have hreach : ∀ z : Fin a ⊕ Fin b,
      (completeBipartiteGraph (Fin a) (Fin b)).Reachable z (.inl a0) :=
    fun z ↦ by
      rcases z with x | y
      · exact (Adj.reachable (by simp : (completeBipartiteGraph (Fin a) (Fin b)).Adj (.inl x)
          (.inr b0))).trans (Adj.reachable (by simp))
      · exact Adj.reachable (by simp)
  exact ⟨fun u v ↦ (hreach u).trans (hreach v).symm⟩

private lemma one_le_degree_windmill_apex {r : ℕ} (hr : 1 ≤ r) :
    1 ≤ (windmillGraph r).degree (Sum.inl ()) := by
  classical
  rw [← card_neighborFinset_eq_degree, Nat.one_le_iff_ne_zero, Finset.card_ne_zero]
  refine ⟨Sum.inr (⟨0, hr⟩, 0), (mem_neighborFinset _ _ _).mpr ?_⟩
  rw [windmillGraph_def]; trivial

/-- **Lemma 4.2**: for `1 ≤ r` and `3 * r + 6 ≤ n`,
$\rho(H'_{n,r}) \le \rho(H_{n,r})$ with equality if and only if $n = 3r + 6$. -/
theorem adjSpectralRadius_graphHPrime_le_graphH {n r : ℕ} (hr : 1 ≤ r) (hn : 3 * r + 6 ≤ n) :
    (graphHPrime n r (by omega)).adjSpectralRadius ≤ (graphH n r).adjSpectralRadius ∧
      ((graphHPrime n r (by omega)).adjSpectralRadius = (graphH n r).adjSpectralRadius ↔
        n = 3 * r + 6) := by
  classical
  by_cases heq : n = 3 * r + 6
  · have hiso :=
      (graphH_iso_graphHPrime_of_eq (n := n) (r := r) (by omega) heq).adjSpectralRadius_eq
    exact ⟨hiso.symm.le, ⟨fun _ ↦ heq, fun _ ↦ hiso.symm⟩⟩
  · have hm : 4 ≤ n - 3 * r - 3 := by omega
    let m := n - 3 * r - 3
    let K := completeBipartiteGraph (Fin 3) (Fin m)
    let w : Fin 3 ⊕ Fin m := Sum.inr ⟨0, by omega⟩
    let v : Fin 3 ⊕ Fin m := Sum.inl 0
    have hK_conn : K.Connected := connected_completeBipartiteGraph_fin (by omega) (by omega)
    have hconnP : (coalesce (windmillGraph r) K (Sum.inl ()) w).Connected :=
      (connected_coalesce_iff (windmillGraph r) K (Sum.inl ()) w).mpr
        ⟨connected_windmillGraph r, hK_conn⟩
    have hpos : 0 < (coalesce (windmillGraph r) K (Sum.inl ()) w).adjSpectralRadius := by
      have hcard :
          1 < Fintype.card ((Unit ⊕ (Fin r × Fin 3)) ⊕ {y : Fin 3 ⊕ Fin m // y ≠ w}) := by
        rw [card_coalesce_vertex, Fintype.card_sum, Fintype.card_sum, Fintype.card_prod]
        simp only [Fintype.card_unit, Fintype.card_fin]; omega
      have hcliq := hconnP.card_sub_one_lt_adjSpectralRadius_of_isClique
        (S := {Sum.inl (Sum.inl ())}) (Finset.singleton_nonempty _) (by simpa using hcard)
        (fun a ha b hb hab ↦ by
          simp only [Finset.coe_singleton, Set.mem_singleton_iff] at ha hb
          exact absurd (ha.trans hb.symm) hab)
      simpa using hcliq
    have hlt :
        (coalesce (windmillGraph r) K (Sum.inl ()) w).adjSpectralRadius <
          (coalesce (windmillGraph r) K (Sum.inl ()) v).adjSpectralRadius := by
      refine adjSpectralRadius_coalesce_lt_of_charpoly_induce_lt
        (connected_windmillGraph r) (one_le_degree_windmill_apex hr) hK_conn ?_
      rw [charpoly_completeBipartiteGraph_fin_three_sub_inr (by omega),
        charpoly_completeBipartiteGraph_fin_three_sub_inl (by omega)]
      simp only [eval_mul, eval_pow, eval_X, eval_sub, eval_C]
      have hm_real : (4 : ℝ) ≤ m := by exact_mod_cast hm
      have hpow_pos : 0 < (coalesce (windmillGraph r) K (Sum.inl ()) w).adjSpectralRadius ^ m :=
        pow_pos hpos m
      nlinarith
    rw [← adjSpectralRadius_congr_graph (graphHPrime_def n r (by omega)),
      ← adjSpectralRadius_congr_graph (graphH_def n r)] at hlt
    exact ⟨hlt.le, ⟨fun he ↦ absurd he hlt.ne, fun h ↦ absurd h heq⟩⟩

private def graphHPartition (n r : ℕ) :
    (Unit ⊕ (Fin r × Fin 3)) ⊕ {y : Fin 3 ⊕ Fin (n - 3 * r - 3) // y ≠ Sum.inl 0} → Fin 4
  | .inl (.inl ()) => 0
  | .inl (.inr _) => 1
  | .inr ⟨.inr _, _⟩ => 2
  | .inr ⟨.inl _, _⟩ => 3

private lemma surjective_graphHPartition {n r : ℕ} (hr : 1 ≤ r) (hn : 3 * r + 4 ≤ n) :
    Function.Surjective (graphHPartition n r) := fun b ↦ by
  fin_cases b
  · exact ⟨Sum.inl (Sum.inl ()), rfl⟩
  · exact ⟨Sum.inl (Sum.inr (⟨0, hr⟩, 0)), rfl⟩
  · exact ⟨Sum.inr ⟨Sum.inr ⟨0, by omega⟩, by simp⟩, rfl⟩
  · exact ⟨Sum.inr ⟨Sum.inl 1, by simp⟩, rfl⟩

private def subtypeNeInlEquiv (m : ℕ) :
    Fin 2 ⊕ Fin m ≃ {y : Fin 3 ⊕ Fin m // y ≠ Sum.inl 0} where
  toFun
    | .inl i => ⟨.inl ⟨i.1 + 1, by omega⟩, fun h ↦ by
        have h0 := Fin.ext_iff.mp (Sum.inl.inj h)
        dsimp at h0; omega⟩
    | .inr j => ⟨.inr j, by simp⟩
  invFun
    | ⟨.inl i, hi⟩ => .inl ⟨i.1 - 1, by
        have h0 : i.1 ≠ 0 := fun h ↦ hi (congrArg Sum.inl (Fin.ext h))
        omega⟩
    | ⟨.inr j, _⟩ => .inr j
  left_inv := by
    rintro (i | j)
    · exact congrArg Sum.inl (Fin.ext rfl)
    · rfl
  right_inv := by
    rintro ⟨i | j, h⟩
    · refine Subtype.ext (congrArg Sum.inl (Fin.ext ?_))
      have h0 : i.1 ≠ 0 := fun h0 ↦ h (congrArg Sum.inl (Fin.ext h0))
      dsimp; omega
    · rfl

private lemma isEquitablePartition_graphH {n r : ℕ}
    [DecidableRel (coalesce (windmillGraph r)
      (completeBipartiteGraph (Fin 3) (Fin (n - 3 * r - 3))) (Sum.inl ()) (Sum.inl 0)).Adj] :
    let m : ℝ := ((n - 3 * r - 3 : ℕ) : ℝ)
    let B : Matrix (Fin 4) (Fin 4) ℝ :=
      Matrix.of ![![0, 3 * (r : ℝ), m, 0], ![1, 2, 0, 0], ![1, 0, 0, 2], ![0, 0, m, 0]]
    Matrix.IsEquitablePartition (graphHPartition n r) B
      ((coalesce (windmillGraph r) (completeBipartiteGraph (Fin 3) (Fin (n - 3 * r - 3)))
        (Sum.inl ()) (Sum.inl 0)).adjMatrix ℝ) := by
  classical
  intro m B u b
  let G := coalesce (windmillGraph r) (completeBipartiteGraph (Fin 3) (Fin (n - 3 * r - 3)))
    (Sum.inl ()) (Sum.inl 0)
  let e : (Unit ⊕ (Fin r × Fin 3)) ⊕ (Fin 2 ⊕ Fin (n - 3 * r - 3)) ≃
      (Unit ⊕ (Fin r × Fin 3)) ⊕ {y : Fin 3 ⊕ Fin (n - 3 * r - 3) // y ≠ Sum.inl 0} :=
    Equiv.sumCongr (Equiv.refl _) (subtypeNeInlEquiv (n - 3 * r - 3))
  have hpart : ∀ x : (Unit ⊕ (Fin r × Fin 3)) ⊕ (Fin 2 ⊕ Fin (n - 3 * r - 3)),
      graphHPartition n r (e x) = match x with
        | .inl (.inl ()) => 0
        | .inl (.inr _) => 1
        | .inr (.inr _) => 2
        | .inr (.inl _) => 3 := by
    rintro ((⟨⟩ | p) | (i | j)) <;> rfl
  have he_inl0 : ∀ x, e (.inl x) = .inl x := fun _ ↦ rfl
  have he_inr0 : ∀ y,
      e (.inr y) = .inr (subtypeNeInlEquiv (n - 3 * r - 3) y) := fun _ ↦ rfl
  have he_inl : ∀ i : Fin 2,
      (subtypeNeInlEquiv (n - 3 * r - 3) (.inl i)).1 = .inl ⟨i.1 + 1, by omega⟩ := fun _ ↦ rfl
  have he_inr : ∀ j : Fin (n - 3 * r - 3),
      (subtypeNeInlEquiv (n - 3 * r - 3) (.inr j)).1 = .inr j := fun _ ↦ rfl
  rw [Finset.sum_filter, ← Fintype.sum_equiv e _ (fun j ↦ if graphHPartition n r j = b then
      G.adjMatrix ℝ u j else 0) (fun _ ↦ rfl)]
  simp only [hpart, he_inl0, he_inr0, Fintype.sum_sum_type, Fintype.sum_unique,
    Fintype.sum_prod_type]
  rcases u with (⟨⟩ | ⟨k₀, c₀⟩) | ⟨i₀ | j₀, hy₀⟩
  · fin_cases b
    · simp [G, graphHPartition, SimpleGraph.adjMatrix_apply, windmillGraph_def, B]
    · simp [G, graphHPartition, SimpleGraph.adjMatrix_apply, windmillGraph_def, B, mul_comm]
    · simp [G, graphHPartition, SimpleGraph.adjMatrix_apply, he_inr, Sum.isLeft,
        Sum.isRight, B, m]
    · simp [G, graphHPartition, SimpleGraph.adjMatrix_apply, he_inl, Sum.isLeft,
        Sum.isRight, B]
  · fin_cases b
    · simp [G, graphHPartition, SimpleGraph.adjMatrix_apply, windmillGraph_def, B]
    · simp [G, graphHPartition, SimpleGraph.adjMatrix_apply, windmillGraph_def,
        sum_filter_tri_card, B]
    · simp [G, graphHPartition, SimpleGraph.adjMatrix_apply, B]
    · simp [G, graphHPartition, SimpleGraph.adjMatrix_apply, B]
  · fin_cases b
    · simp [G, graphHPartition, SimpleGraph.adjMatrix_apply, Sum.isLeft, Sum.isRight, B]
    · simp [G, graphHPartition, SimpleGraph.adjMatrix_apply, B]
    · simp [G, graphHPartition, SimpleGraph.adjMatrix_apply, he_inr, Sum.isLeft,
        Sum.isRight, B, m]
    · simp [G, graphHPartition, SimpleGraph.adjMatrix_apply, he_inl, Sum.isLeft,
        Sum.isRight, B]
  · fin_cases b
    · simp [G, graphHPartition, SimpleGraph.adjMatrix_apply, Sum.isLeft, Sum.isRight, B]
    · simp [G, graphHPartition, SimpleGraph.adjMatrix_apply, B]
    · simp [G, graphHPartition, SimpleGraph.adjMatrix_apply, he_inr, Sum.isLeft,
        Sum.isRight, B]
    · simp [G, graphHPartition, SimpleGraph.adjMatrix_apply, he_inl, Sum.isLeft,
        Sum.isRight, B]

private noncomputable def graphHPoly (n r : ℕ) : ℝ[X] :=
  X ^ 4 + C (-2 : ℝ) * X ^ 3 + C (6 * (r : ℝ) - 3 * n + 9) * X ^ 2 +
    C (6 * (n : ℝ) - 18 * r - 18) * X + C (6 * (n : ℝ) * r - 18 * r - 18 * r ^ 2) + C 0

private lemma eval_graphHPoly (n r : ℕ) (x : ℝ) :
    (graphHPoly n r).eval x =
      x ^ 4 - 2 * x ^ 3 + (6 * (r : ℝ) - 3 * n + 9) * x ^ 2 +
        (6 * (n : ℝ) - 18 * r - 18) * x + (6 * (n : ℝ) * r - 18 * r - 18 * r ^ 2) := by
  simp [graphHPoly]; ring

private lemma charpoly_graphHQuotient {n r : ℕ} (hn : 3 * r + 4 ≤ n) :
    (Matrix.of ![![0, 3 * (r : ℝ), ((n - 3 * r - 3 : ℕ) : ℝ), 0],
        ![1, 2, 0, 0], ![1, 0, 0, 2], ![0, 0, ((n - 3 * r - 3 : ℕ) : ℝ), 0]] :
        Matrix (Fin 4) (Fin 4) ℝ).charpoly = graphHPoly n r := by
  have hm_cast : ((n - 3 * r - 3 : ℕ) : ℝ) = (n : ℝ) - 3 * r - 3 := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  rw [charpoly_fin_four_eq]
  dsimp only
  simp only [Fin.isValue, ↓reduceIte, show (0 : Fin 4) ≠ 1 by decide,
    show (0 : Fin 4) ≠ 2 by decide, show (0 : Fin 4) ≠ 3 by decide,
    show (1 : Fin 4) ≠ 0 by decide, show (1 : Fin 4) ≠ 2 by decide,
    show (1 : Fin 4) ≠ 3 by decide, show (2 : Fin 4) ≠ 0 by decide,
    show (2 : Fin 4) ≠ 1 by decide, show (2 : Fin 4) ≠ 3 by decide,
    show (3 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 1 by decide,
    show (3 : Fin 4) ≠ 2 by decide, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
    Matrix.tail_cons, hm_cast, map_zero, map_one, map_ofNat, map_add, map_sub, map_mul, map_neg,
    map_pow, graphHPoly]
  ring

/-- **Lemma 4.3**: for `1 ≤ r` and `3 * r + 4 ≤ n`,
$\rho(H_{n,r}) < \rho(K_{3, n-3})$. -/
theorem adjSpectralRadius_graphH_lt_graphK3 {n r : ℕ} (hr : 1 ≤ r) (hn : 3 * r + 4 ≤ n) :
    (graphH n r).adjSpectralRadius < (graphK3 n).adjSpectralRadius := by
  classical
  rw [adjSpectralRadius_congr_graph (graphH_def n r),
    adjSpectralRadius_graphK3_of_three_le (by omega)]
  have : Nonempty ((Unit ⊕ (Fin r × Fin 3)) ⊕
      {y : Fin 3 ⊕ Fin (n - 3 * r - 3) // y ≠ Sum.inl 0}) := ⟨Sum.inl (Sum.inl ())⟩
  set b := Real.sqrt (3 * ((n : ℝ) - 3))
  have hr_real : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hn_real : 3 * (r : ℝ) + 4 ≤ n := by exact_mod_cast hn
  have hb_sq : b ^ 2 = 3 * ((n : ℝ) - 3) := Real.sq_sqrt (by linarith)
  have hb_gt3 : 3 < b := by
    have hsq : (3 : ℝ) ^ 2 < b ^ 2 := by rw [hb_sq]; linarith
    by_contra! hle; nlinarith [Real.sqrt_nonneg (3 * ((n : ℝ) - 3))]
  refine adjSpectralRadius_lt_of_equitableQuotient_eval_pos_of_deriv
    (surjective_graphHPartition hr hn) isEquitablePartition_graphH ?_ ?_
  · rw [charpoly_graphHQuotient hn, eval_graphHPoly]
    have heq : b ^ 4 - 2 * b ^ 3 + (6 * (r : ℝ) - 3 * n + 9) * b ^ 2 +
        (6 * (n : ℝ) - 18 * r - 18) * b + (6 * (n : ℝ) * r - 18 * r - 18 * r ^ 2) =
        6 * (r : ℝ) * (4 * (n : ℝ) - 12 - 3 * r - 3 * b) := by
      linear_combination (b ^ 2 - 2 * b + 6 * (r : ℝ)) * hb_sq
    rw [heq]
    have hlin : 0 < 4 * (n : ℝ) - 12 - 3 * r := by linarith
    have hsq_diff : (3 * b) ^ 2 < (4 * (n : ℝ) - 12 - 3 * r) ^ 2 := by
      rw [mul_pow, hb_sq]
      nlinarith [sq_nonneg ((r : ℝ) - 1), sq_nonneg ((n : ℝ) - 3 * r - 4),
        mul_nonneg (show 0 ≤ (r : ℝ) - 1 by linarith) (show 0 ≤ (n : ℝ) - 3 * r - 4 by linarith)]
    have hpos_factor : 0 < 4 * (n : ℝ) - 12 - 3 * r - 3 * b := by
      by_contra! hle; nlinarith [Real.sqrt_nonneg (3 * ((n : ℝ) - 3))]
    positivity
  · intro x hx
    rw [charpoly_graphHQuotient hn, graphHPoly, eval_deriv_quartic]
    set t := x - b
    have ht : 0 ≤ t := sub_nonneg.mpr hx
    rw [show x = b + t by ring]
    have hid : 4 * (b + t) ^ 3 + 3 * (-2) * (b + t) ^ 2 +
        2 * (6 * (r : ℝ) - 3 * n + 9) * (b + t) + (6 * (n : ℝ) - 18 * r - 18) =
        (2 * b ^ 3 - 4 * b ^ 2) + (10 * b ^ 2 - 12 * b) * t + (12 * b - 6) * t ^ 2 +
          4 * t ^ 3 + 6 * (r : ℝ) * (2 * b - 3 + 2 * t) := by
      linear_combination (2 * (b + t) - 2) * hb_sq
    rw [hid]
    nlinarith [sq_nonneg b, sq_nonneg t, mul_nonneg ht (sq_nonneg b)]

/-- **Corollary 4.1**: for `1 ≤ r` and `3 * r + 6 ≤ n`,
$\rho(H'_{n,r}) < \rho(K_{3, n-3})$. -/
theorem adjSpectralRadius_graphHPrime_lt_graphK3 {n r : ℕ} (hr : 1 ≤ r) (hn : 3 * r + 6 ≤ n) :
    (graphHPrime n r (by omega)).adjSpectralRadius < (graphK3 n).adjSpectralRadius :=
  (adjSpectralRadius_graphHPrime_le_graphH hr hn).1.trans_lt
    (adjSpectralRadius_graphH_lt_graphK3 hr (by omega))

/-! ### 3. Lemma 4.4: Windmill, $n=7$ Erratum, and Windmill Variants -/

/-- The windmill graph `windmillGraph r` ($K_1 \vee rK_3$) has `3 * r + 1` vertices. -/
theorem card_windmillGraph_vertex (r : ℕ) :
    Fintype.card (Unit ⊕ (Fin r × Fin 3)) = 3 * r + 1 := by
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_unit, Fintype.card_fin, Fintype.card_fin]
  omega

/-- Exact spectral radius of the windmill graph `windmillGraph r` ($K_1 \vee rK_3$) for `1 ≤ r`:
$\rho(K_1 \vee rK_3) = 1 + \sqrt{3r + 1}$. -/
theorem adjSpectralRadius_windmillGraph {r : ℕ} (hr : 1 ≤ r) :
    (windmillGraph r).adjSpectralRadius = 1 + Real.sqrt (3 * (r : ℝ) + 1) := by
  let π : Unit ⊕ (Fin r × Fin 3) → Fin 2 := fun | .inl () => 0 | .inr _ => 1
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 3 * (r : ℝ)], ![1, 2]]
  have hπ : Function.Surjective π := fun b ↦ by
    fin_cases b
    · exact ⟨Sum.inl (), rfl⟩
    · exact ⟨Sum.inr (⟨0, hr⟩, 0), rfl⟩
  have hEq : Matrix.IsEquitablePartition π B ((windmillGraph r).adjMatrix ℝ) := fun u b ↦ by
    rw [Finset.sum_filter, Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_prod_type]
    have hr3 : (∑ _k : Fin r, ∑ _c : Fin 3, (1 : ℝ)) = 3 * (r : ℝ) := by
      simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
    rcases u with ⟨⟩ | ⟨k₀, c₀⟩ <;> fin_cases b
    · simp [π, SimpleGraph.adjMatrix_apply, windmillGraph_def, B]
    · simp [π, SimpleGraph.adjMatrix_apply, windmillGraph_def, B, mul_comm]
    · simp [π, SimpleGraph.adjMatrix_apply, windmillGraph_def, B]
    · have hinner : ∀ k : Fin r, (∑ c : Fin 3,
          if (windmillGraph r).Adj (Sum.inr (k₀, c₀)) (Sum.inr (k, c)) then (1 : ℝ) else 0) =
          if k = k₀ then 2 else 0 := fun k ↦ by
        by_cases hk : k = k₀
        · subst hk
          have hc : (∑ c : Fin 3, if c₀ ≠ c then (1 : ℝ) else 0) = 2 := by
            fin_cases c₀ <;> norm_num [Fin.sum_univ_three]
          simpa [windmillGraph_def, disjointCopies_adj, eq_comm] using hc
        · simp [windmillGraph_def, disjointCopies_adj, hk, Ne.symm hk]
      simp_rw [π, SimpleGraph.adjMatrix_apply]
      simp [hinner, B]
  have hcp : B.charpoly = X ^ 2 - 2 * X - C (3 * (r : ℝ)) := by
    rw [Matrix.charpoly, Matrix.det_fin_two]
    simp [Matrix.charmatrix, B, map_ofNat]; ring
  have hgreat := (equitableQuotient_isRoot_and_adjSpectralRadius hπ hEq).2.1
  let s := Real.sqrt (3 * (r : ℝ) + 1)
  have hs_sq : s ^ 2 = 3 * (r : ℝ) + 1 := Real.sq_sqrt (by positivity)
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have hgreat2 : IsGreatest {μ : ℝ | B.charpoly.IsRoot μ} (1 + s) := by
    refine ⟨?_, fun μ hμ ↦ ?_⟩
    · rw [Set.mem_ofPred_eq, Polynomial.IsRoot.def, hcp]
      simp only [eval_sub, eval_pow, eval_X, eval_mul, eval_ofNat, eval_C]
      nlinarith [hs_sq]
    · rw [Set.mem_ofPred_eq, Polynomial.IsRoot.def, hcp] at hμ
      simp only [eval_sub, eval_pow, eval_X, eval_mul, eval_ofNat, eval_C] at hμ
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show (μ - 1) ^ 2 = s ^ 2 by nlinarith [hs_sq]) with
        hp | hn <;> linarith
  exact hgreat.unique hgreat2

/-- **Erratum counterexample for Lemma 4.4(i) at `n = 7`**: `windmillGraph 2` ($K_1 \vee 2K_3$)
is a connected 7-vertex `DCC₁`-free graph with
$\rho(K_{3,4}) = \sqrt{12} < 1 + \sqrt{7} = \rho(K_1 \vee 2K_3)$. -/
theorem windmillGraph_two_gt_graphK3_seven :
    (graphK3 7).adjSpectralRadius < (windmillGraph 2).adjSpectralRadius := by
  rw [adjSpectralRadius_graphK3_of_three_le (by omega),
    adjSpectralRadius_windmillGraph (by omega)]
  norm_num
  have h2_lt_s7 : (2 : ℝ) < Real.sqrt 7 := by
    have hs : (2 : ℝ) ^ 2 < (Real.sqrt 7) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    by_contra! hle; nlinarith [Real.sqrt_nonneg 7]
  have hs12 : (Real.sqrt 12) ^ 2 = 12 := Real.sq_sqrt (by norm_num)
  have hs7 : (Real.sqrt 7) ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  by_contra! hle
  nlinarith [Real.sqrt_nonneg 12]

/-- **Repaired Lemma 4.4(i)**: for `10 ≤ n` with `n % 3 = 1`,
$\rho(K_1 \vee \frac{n-1}{3} K_3) < \rho(K_{3, n-3}) = \sqrt{3(n-3)}$. -/
theorem adjSpectralRadius_windmillGraph_lt_graphK3 {n : ℕ} (hn : 10 ≤ n) (hmod : n % 3 = 1) :
    (windmillGraph ((n - 1) / 3)).adjSpectralRadius < (graphK3 n).adjSpectralRadius := by
  have hr : 1 ≤ (n - 1) / 3 := by omega
  have hn_eq : 3 * ((n - 1) / 3) + 1 = n := by omega
  rw [adjSpectralRadius_windmillGraph hr, adjSpectralRadius_graphK3_of_three_le (by omega)]
  have hcast : 3 * (((n - 1) / 3 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hn_eq
  rw [hcast]
  have hn10 : (10 : ℝ) ≤ n := by exact_mod_cast hn
  have hsn : (Real.sqrt n) ^ 2 = n := Real.sq_sqrt (by linarith)
  have hsb : (Real.sqrt (3 * ((n : ℝ) - 3))) ^ 2 = 3 * ((n : ℝ) - 3) := Real.sq_sqrt (by linarith)
  have hlt_n : Real.sqrt n < (n : ℝ) - 5 := by
    have hsq : (Real.sqrt n) ^ 2 < ((n : ℝ) - 5) ^ 2 := by rw [hsn]; nlinarith
    by_contra! hle; nlinarith [Real.sqrt_nonneg n]
  by_contra! hle
  nlinarith [Real.sqrt_nonneg (3 * ((n : ℝ) - 3))]

private lemma not_hasDCC1_join_unit_windmill (r : ℕ) :
    ¬ HasDCC1 (SimpleGraph.join (⊤ : SimpleGraph Unit)
      (disjointCopies r (⊤ : SimpleGraph (Fin 3)))) := by
  have heq : SimpleGraph.join (⊤ : SimpleGraph Unit)
      (disjointCopies r (⊤ : SimpleGraph (Fin 3))) = windmillGraph r := by
    rw [windmillGraph_def]
    congr 1
    ext x y
    simp [Subsingleton.elim x y]
  rw [heq]
  exact not_hasDCC1_windmillGraph r

private lemma not_hasDCC1_join_unit_sum {V₁ V₂ : Type*} (H₁ : SimpleGraph V₁)
    (H₂ : SimpleGraph V₂) (h1 : ¬ HasDCC1 (SimpleGraph.join (⊤ : SimpleGraph Unit) H₁))
    (h2 : ¬ HasDCC1 (SimpleGraph.join (⊤ : SimpleGraph Unit) H₂)) :
    ¬ HasDCC1 (SimpleGraph.join (⊤ : SimpleGraph Unit) (H₁ ⊕g H₂)) := by
  let G := SimpleGraph.join (⊤ : SimpleGraph Unit) (H₁ ⊕g H₂)
  let A : Set (Unit ⊕ (V₁ ⊕ V₂)) :=
    {z | match z with | .inl _ => True | .inr (.inl _) => True | .inr (.inr _) => False}
  let B : Set (Unit ⊕ (V₁ ⊕ V₂)) :=
    {z | match z with | .inl _ => True | .inr (.inl _) => False | .inr (.inr _) => True}
  have hinter : (A ∩ B).Subsingleton := by
    rintro (⟨⟩ | (x₁ | y₁)) ⟨h1A, h1B⟩ (⟨⟩ | (x₂ | y₂)) ⟨h2A, h2B⟩ <;>
      first | rfl | exact False.elim h1A | exact False.elim h1B |
        exact False.elim h2A | exact False.elim h2B
  have hsep : ∀ ⦃x y : Unit ⊕ (V₁ ⊕ V₂)⦄, G.Adj x y →
      (x ∈ A ∧ y ∈ A) ∨ (x ∈ B ∧ y ∈ B) := by
    rintro (⟨⟩ | (x₁ | y₁)) (⟨⟩ | (x₂ | y₂)) hadj
    · exact absurd hadj (by simp [G])
    · exact Or.inl ⟨trivial, trivial⟩
    · exact Or.inr ⟨trivial, trivial⟩
    · exact Or.inl ⟨trivial, trivial⟩
    · exact Or.inl ⟨trivial, trivial⟩
    · exact absurd hadj (by simp [G, SimpleGraph.join_adj_inr])
    · exact Or.inr ⟨trivial, trivial⟩
    · exact absurd hadj (by simp [G, SimpleGraph.join_adj_inr])
    · exact Or.inr ⟨trivial, trivial⟩
  let eA : G.induce A ≃g SimpleGraph.join (⊤ : SimpleGraph Unit) H₁ :=
    { toFun := fun ⟨z, hz⟩ ↦ match z, hz with
        | .inl u, _ => .inl u
        | .inr (.inl x), _ => .inr x
        | .inr (.inr _), hz => False.elim hz
      invFun := fun
        | .inl u => ⟨.inl u, trivial⟩
        | .inr x => ⟨.inr (.inl x), trivial⟩
      left_inv := by rintro ⟨u | (x | y), h⟩ <;> [rfl; rfl; exact False.elim h]
      right_inv := by rintro (u | x) <;> rfl
      map_rel_iff' := by
        rintro ⟨u₁ | (x₁ | y₁), h₁⟩ ⟨u₂ | (x₂ | y₂), h₂⟩ <;>
          first | exact False.elim h₁ | exact False.elim h₂ |
            simp [G, SimpleGraph.join_adj_inr] }
  let eB : G.induce B ≃g SimpleGraph.join (⊤ : SimpleGraph Unit) H₂ :=
    { toFun := fun ⟨z, hz⟩ ↦ match z, hz with
        | .inl u, _ => .inl u
        | .inr (.inl _), hz => False.elim hz
        | .inr (.inr y), _ => .inr y
      invFun := fun
        | .inl u => ⟨.inl u, trivial⟩
        | .inr y => ⟨.inr (.inr y), trivial⟩
      left_inv := by rintro ⟨u | (x | y), h⟩ <;> [rfl; exact False.elim h; rfl]
      right_inv := by rintro (u | y) <;> rfl
      map_rel_iff' := by
        rintro ⟨u₁ | (x₁ | y₁), h₁⟩ ⟨u₂ | (x₂ | y₂), h₂⟩ <;>
          first | exact False.elim h₁ | exact False.elim h₂ |
            simp [G, SimpleGraph.join_adj_inr] }
  rw [hasDCC1_iff_of_subsingleton_inter hinter hsep, Iso.hasDCC1_iff eA, Iso.hasDCC1_iff eB]
  exact not_or.mpr ⟨h1, h2⟩

private lemma connected_join_unit {W : Type*} (H : SimpleGraph W) :
    (SimpleGraph.join (⊤ : SimpleGraph Unit) H).Connected := by
  refine ⟨fun a b ↦ ?_⟩
  have hreach : ∀ z : Unit ⊕ W,
      (SimpleGraph.join (⊤ : SimpleGraph Unit) H).Reachable z (Sum.inl ()) := by
    rintro (⟨⟩ | w)
    · exact Reachable.refl _
    · exact Adj.reachable (SimpleGraph.join_adj_inr_inl w ())
  exact (hreach a).trans (hreach b).symm

/-- The graph $K_1 \vee (K_2 \cup rK_3)$ on `3 * r + 3` vertices (Lemma 4.4(ii)). -/
def windmillPlusK2Graph (r : ℕ) : SimpleGraph (Unit ⊕ (Fin 2 ⊕ (Fin r × Fin 3))) :=
  SimpleGraph.join (⊤ : SimpleGraph Unit)
    ((⊤ : SimpleGraph (Fin 2)) ⊕g disjointCopies r (⊤ : SimpleGraph (Fin 3)))

/-- Definitional unfolding of `windmillPlusK2Graph`. -/
lemma windmillPlusK2Graph_def (r : ℕ) :
    windmillPlusK2Graph r = SimpleGraph.join (⊤ : SimpleGraph Unit)
      ((⊤ : SimpleGraph (Fin 2)) ⊕g disjointCopies r (⊤ : SimpleGraph (Fin 3))) := by rfl

/-- Decidable adjacency on `windmillPlusK2Graph r`. -/
instance instDecidableRelWindmillPlusK2GraphAdj (r : ℕ) :
    DecidableRel (windmillPlusK2Graph r).Adj :=
  fun x y ↦ decidable_of_iff
    ((SimpleGraph.join (⊤ : SimpleGraph Unit)
      ((⊤ : SimpleGraph (Fin 2)) ⊕g disjointCopies r (⊤ : SimpleGraph (Fin 3)))).Adj x y)
    (by rw [windmillPlusK2Graph_def])

/-- Two copies of the `Unit` apex are non-adjacent in `windmillPlusK2Graph r`. -/
lemma windmillPlusK2Graph_adj_inl_inl {r : ℕ} (u v : Unit) :
    ¬ (windmillPlusK2Graph r).Adj (Sum.inl u) (Sum.inl v) := by
  rw [windmillPlusK2Graph_def, SimpleGraph.join_adj_inl]; simp [Subsingleton.elim u v]

@[simp]
lemma windmillPlusK2Graph_adj_inl_inr {r : ℕ} (u : Unit) (y : Fin 2 ⊕ (Fin r × Fin 3)) :
    (windmillPlusK2Graph r).Adj (Sum.inl u) (Sum.inr y) := by
  rw [windmillPlusK2Graph_def]; exact SimpleGraph.join_adj_inl_inr u y

@[simp]
lemma windmillPlusK2Graph_adj_inr_inl {r : ℕ} (y : Fin 2 ⊕ (Fin r × Fin 3)) (u : Unit) :
    (windmillPlusK2Graph r).Adj (Sum.inr y) (Sum.inl u) := by
  rw [windmillPlusK2Graph_def]; exact SimpleGraph.join_adj_inr_inl y u

@[simp, grind =]
lemma windmillPlusK2Graph_adj_inr_inr {r : ℕ} (y₁ y₂ : Fin 2 ⊕ (Fin r × Fin 3)) :
    (windmillPlusK2Graph r).Adj (Sum.inr y₁) (Sum.inr y₂) ↔
      ((⊤ : SimpleGraph (Fin 2)) ⊕g disjointCopies r (⊤ : SimpleGraph (Fin 3))).Adj y₁ y₂ := by
  rw [windmillPlusK2Graph_def, SimpleGraph.join_adj_inr]

/-- `windmillPlusK2Graph r` has `3 * r + 3` vertices. -/
theorem card_windmillPlusK2Graph_vertex (r : ℕ) :
    Fintype.card (Unit ⊕ (Fin 2 ⊕ (Fin r × Fin 3))) = 3 * r + 3 := by
  simp [Fintype.card_sum, Fintype.card_prod]; omega

/-- `windmillPlusK2Graph r` is connected for every `r`. -/
theorem connected_windmillPlusK2Graph (r : ℕ) : (windmillPlusK2Graph r).Connected := by
  rw [windmillPlusK2Graph_def]; exact connected_join_unit _

/-- `windmillPlusK2Graph r` contains no `DCC₁` for every `r`. -/
theorem not_hasDCC1_windmillPlusK2Graph (r : ℕ) : ¬ HasDCC1 (windmillPlusK2Graph r) := by
  rw [windmillPlusK2Graph_def]
  exact not_hasDCC1_join_unit_sum _ _
    (not_hasDCC1_of_card_le_four (by simp)) (not_hasDCC1_join_unit_windmill r)

private lemma isEquitablePartition_windmillPlusK2Graph {r : ℕ} (hr : 1 ≤ r) :
    let π : Unit ⊕ (Fin 2 ⊕ (Fin r × Fin 3)) → Fin 3 :=
      fun | .inl () => 0 | .inr (.inl _) => 1 | .inr (.inr _) => 2
    let B : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of ![![0, 2, 3 * (r : ℝ)], ![1, 1, 0], ![1, 0, 2]]
    Function.Surjective π ∧
      Matrix.IsEquitablePartition π B ((windmillPlusK2Graph r).adjMatrix ℝ) ∧
      B.charpoly = X ^ 3 + C (-3 : ℝ) * X ^ 2 + C (-3 * (r : ℝ)) * X + C (3 * (r : ℝ) + 4) +
        C 0 := by
  intro π B
  refine ⟨fun b ↦ ?_, fun u b ↦ ?_, ?_⟩
  · fin_cases b
    · exact ⟨.inl (), rfl⟩
    · exact ⟨.inr (.inl 0), rfl⟩
    · exact ⟨.inr (.inr (⟨0, hr⟩, 0)), rfl⟩
  · rw [Finset.sum_filter, Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_sum_type,
      Fintype.sum_prod_type]
    rcases u with ⟨⟩ | (a₀ | ⟨k₀, c₀⟩) <;> fin_cases b
    · simp [π, SimpleGraph.adjMatrix_apply, B]
    · simp [π, SimpleGraph.adjMatrix_apply, B]
    · simp [π, SimpleGraph.adjMatrix_apply, B, mul_comm]
    · simp [π, SimpleGraph.adjMatrix_apply, B]
    · have ha : (∑ a : Fin 2, if a₀ ≠ a then (1 : ℝ) else 0) = 1 := by
        fin_cases a₀ <;> norm_num [Fin.sum_univ_two]
      simpa [π, SimpleGraph.adjMatrix_apply, B, eq_comm] using ha
    · simp [π, SimpleGraph.adjMatrix_apply, B]
    · simp [π, SimpleGraph.adjMatrix_apply, B]
    · simp [π, SimpleGraph.adjMatrix_apply, B]
    · simp [π, SimpleGraph.adjMatrix_apply, B, sum_filter_tri_card]
  · rw [charpoly_fin_three_eq]
    simp [B, map_ofNat, map_neg, map_add, map_mul]
    ring

/-- **Lemma 4.4(ii), `n = 6`**:
$\rho(K_1 \vee (K_2 \cup K_3)) < \frac{1}{2} + \sqrt{\frac{33}{4}} = \rho(K_{1,1,4})$. -/
theorem adjSpectralRadius_windmillPlusK2Graph_lt_dccSpectralBound_six :
    (windmillPlusK2Graph 1).adjSpectralRadius < dccSpectralBound 6 := by
  obtain ⟨hπ, hEq, hcp⟩ := isEquitablePartition_windmillPlusK2Graph (r := 1) (by omega)
  have : Nonempty (Unit ⊕ (Fin 2 ⊕ (Fin 1 × Fin 3))) := ⟨Sum.inl ()⟩
  rw [dccSpectralBound_def]
  set b : ℝ := 1 / 2 + Real.sqrt (2 * ((6 : ℕ) : ℝ) - 15 / 4)
  have hb_gt3 : 3 < b := by
    have hs : (5 / 2 : ℝ) < Real.sqrt (2 * ((6 : ℕ) : ℝ) - 15 / 4) := by
      have hsq : (5 / 2 : ℝ) ^ 2 < (Real.sqrt (2 * ((6 : ℕ) : ℝ) - 15 / 4)) ^ 2 := by
        rw [Real.sq_sqrt (by norm_num)]; norm_num
      by_contra! hle; nlinarith [Real.sqrt_nonneg (2 * ((6 : ℕ) : ℝ) - 15 / 4)]
    dsimp [b]; linarith
  have hb_sq : b ^ 2 = b + 8 := by
    have hs : (Real.sqrt (2 * ((6 : ℕ) : ℝ) - 15 / 4)) ^ 2 = 33 / 4 := by
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    dsimp [b]; nlinarith
  refine adjSpectralRadius_lt_of_equitableQuotient_eval_pos_of_deriv hπ hEq ?_ ?_
  · rw [hcp]
    simp only [Nat.cast_one, mul_one, eval_add, eval_pow, eval_X, eval_mul, eval_C]
    have heval : b ^ 3 + (-3) * b ^ 2 + (-3) * b + (3 + 4) + 0 = 3 * (b - 3) := by
      linear_combination (b - 2) * hb_sq
    rw [heval]; linarith
  · intro x hx
    rw [hcp, eval_deriv_cubic]
    have hgt3 : 3 < x := lt_of_lt_of_le hb_gt3 hx
    norm_num
    nlinarith [sq_nonneg (x - 3)]

/-- **Lemma 4.4(ii), `n = 3r + 3 ≥ 9`**: for `2 ≤ r`,
$\rho(K_1 \vee (K_2 \cup rK_3)) < \rho(K_{3, 3r}) = 3\sqrt{r}$. -/
theorem adjSpectralRadius_windmillPlusK2Graph_lt_graphK3 {r : ℕ} (hr : 2 ≤ r) :
    (windmillPlusK2Graph r).adjSpectralRadius < (graphK3 (3 * r + 3)).adjSpectralRadius := by
  obtain ⟨hπ, hEq, hcp⟩ := isEquitablePartition_windmillPlusK2Graph (r := r) (by omega)
  have : Nonempty (Unit ⊕ (Fin 2 ⊕ (Fin r × Fin 3))) := ⟨Sum.inl ()⟩
  rw [adjSpectralRadius_graphK3_of_three_le (by omega)]
  set b := Real.sqrt (3 * (((3 * r + 3 : ℕ) : ℝ) - 3))
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hb_sq : b ^ 2 = 9 * (r : ℝ) := by
    rw [Real.sq_sqrt (by push_cast; linarith)]; push_cast; ring
  have hb_gt4 : 4 < b := by
    have hsq : (4 : ℝ) ^ 2 < b ^ 2 := by rw [hb_sq]; linarith
    by_contra! hle; nlinarith [Real.sqrt_nonneg (3 * (((3 * r + 3 : ℕ) : ℝ) - 3))]
  refine adjSpectralRadius_lt_of_equitableQuotient_eval_pos_of_deriv hπ hEq ?_ ?_
  · rw [hcp]
    simp only [eval_add, eval_pow, eval_X, eval_mul, eval_C]
    have heq : b ^ 3 + (-3) * b ^ 2 + (-3 * (r : ℝ)) * b + (3 * (r : ℝ) + 4) + 0 =
        6 * (r : ℝ) * (b - 4) + 4 := by
      linear_combination (b - 3) * hb_sq
    rw [heq]; nlinarith
  · intro x hx
    rw [hcp, eval_deriv_cubic]
    set t := x - b
    have ht : 0 ≤ t := sub_nonneg.mpr hx
    rw [show x = b + t by ring]
    have hid : 3 * (b + t) ^ 2 + 2 * (-3) * (b + t) + (-3 * (r : ℝ)) =
        (8 / 3 * b ^ 2 - 6 * b) + (6 * b - 6) * t + 3 * t ^ 2 := by
      linear_combination (1 / 3 : ℝ) * hb_sq
    rw [hid]
    nlinarith [sq_nonneg t]

/-- The graph $K_1 \vee (K_1 \cup rK_3)$ on `3 * r + 2` vertices (Lemma 4.4(iii)). -/
def windmillPlusK1Graph (r : ℕ) : SimpleGraph (Unit ⊕ (Unit ⊕ (Fin r × Fin 3))) :=
  SimpleGraph.join (⊤ : SimpleGraph Unit)
    ((⊥ : SimpleGraph Unit) ⊕g disjointCopies r (⊤ : SimpleGraph (Fin 3)))

/-- Definitional unfolding of `windmillPlusK1Graph`. -/
lemma windmillPlusK1Graph_def (r : ℕ) :
    windmillPlusK1Graph r = SimpleGraph.join (⊤ : SimpleGraph Unit)
      ((⊥ : SimpleGraph Unit) ⊕g disjointCopies r (⊤ : SimpleGraph (Fin 3))) := by rfl

/-- Decidable adjacency on `windmillPlusK1Graph r`. -/
instance instDecidableRelWindmillPlusK1GraphAdj (r : ℕ) :
    DecidableRel (windmillPlusK1Graph r).Adj :=
  fun x y ↦ decidable_of_iff
    ((SimpleGraph.join (⊤ : SimpleGraph Unit)
      ((⊥ : SimpleGraph Unit) ⊕g disjointCopies r (⊤ : SimpleGraph (Fin 3)))).Adj x y)
    (by rw [windmillPlusK1Graph_def])

/-- Two copies of the `Unit` apex are non-adjacent in `windmillPlusK1Graph r`. -/
lemma windmillPlusK1Graph_adj_inl_inl {r : ℕ} (u v : Unit) :
    ¬ (windmillPlusK1Graph r).Adj (Sum.inl u) (Sum.inl v) := by
  rw [windmillPlusK1Graph_def, SimpleGraph.join_adj_inl]; simp [Subsingleton.elim u v]

@[simp]
lemma windmillPlusK1Graph_adj_inl_inr {r : ℕ} (u : Unit) (y : Unit ⊕ (Fin r × Fin 3)) :
    (windmillPlusK1Graph r).Adj (Sum.inl u) (Sum.inr y) := by
  rw [windmillPlusK1Graph_def]; exact SimpleGraph.join_adj_inl_inr u y

@[simp]
lemma windmillPlusK1Graph_adj_inr_inl {r : ℕ} (y : Unit ⊕ (Fin r × Fin 3)) (u : Unit) :
    (windmillPlusK1Graph r).Adj (Sum.inr y) (Sum.inl u) := by
  rw [windmillPlusK1Graph_def]; exact SimpleGraph.join_adj_inr_inl y u

@[simp, grind =]
lemma windmillPlusK1Graph_adj_inr_inr {r : ℕ} (y₁ y₂ : Unit ⊕ (Fin r × Fin 3)) :
    (windmillPlusK1Graph r).Adj (Sum.inr y₁) (Sum.inr y₂) ↔
      ((⊥ : SimpleGraph Unit) ⊕g disjointCopies r (⊤ : SimpleGraph (Fin 3))).Adj y₁ y₂ := by
  rw [windmillPlusK1Graph_def, SimpleGraph.join_adj_inr]

/-- `windmillPlusK1Graph r` has `3 * r + 2` vertices. -/
theorem card_windmillPlusK1Graph_vertex (r : ℕ) :
    Fintype.card (Unit ⊕ (Unit ⊕ (Fin r × Fin 3))) = 3 * r + 2 := by
  simp [Fintype.card_sum, Fintype.card_prod]; omega

/-- `windmillPlusK1Graph r` is connected for every `r`. -/
theorem connected_windmillPlusK1Graph (r : ℕ) : (windmillPlusK1Graph r).Connected := by
  rw [windmillPlusK1Graph_def]; exact connected_join_unit _

/-- `windmillPlusK1Graph r` contains no `DCC₁` for every `r`. -/
theorem not_hasDCC1_windmillPlusK1Graph (r : ℕ) : ¬ HasDCC1 (windmillPlusK1Graph r) := by
  rw [windmillPlusK1Graph_def]
  exact not_hasDCC1_join_unit_sum _ _
    (not_hasDCC1_of_card_le_four (by simp)) (not_hasDCC1_join_unit_windmill r)

/-- **Lemma 4.4(iii)**: for `2 ≤ r` (`n = 3r + 2 ≥ 8`),
$\rho(K_1 \vee (K_1 \cup rK_3)) < \rho(K_{3, 3r-1}) = \sqrt{9r - 3}$. -/
theorem adjSpectralRadius_windmillPlusK1Graph_lt_graphK3 {r : ℕ} (hr : 2 ≤ r) :
    (windmillPlusK1Graph r).adjSpectralRadius < (graphK3 (3 * r + 2)).adjSpectralRadius := by
  let π : Unit ⊕ (Unit ⊕ (Fin r × Fin 3)) → Fin 3 :=
    fun | .inl () => 0 | .inr (.inl ()) => 1 | .inr (.inr _) => 2
  let B : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![![0, 1, 3 * (r : ℝ)], ![1, 0, 0], ![1, 0, 2]]
  have hπ : Function.Surjective π := fun b ↦ by
    fin_cases b
    · exact ⟨.inl (), rfl⟩
    · exact ⟨.inr (.inl ()), rfl⟩
    · exact ⟨.inr (.inr (⟨0, by omega⟩, 0)), rfl⟩
  have hEq : Matrix.IsEquitablePartition π B ((windmillPlusK1Graph r).adjMatrix ℝ) := fun u b ↦ by
    rw [Finset.sum_filter, Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_sum_type,
      Fintype.sum_unique, Fintype.sum_prod_type]
    rcases u with ⟨⟩ | (⟨⟩ | ⟨k₀, c₀⟩) <;> fin_cases b
    · simp [π, SimpleGraph.adjMatrix_apply, B]
    · simp [π, SimpleGraph.adjMatrix_apply, B]
    · simp [π, SimpleGraph.adjMatrix_apply, B, mul_comm]
    · simp [π, SimpleGraph.adjMatrix_apply, B]
    · simp [π, SimpleGraph.adjMatrix_apply, B]
    · simp [π, SimpleGraph.adjMatrix_apply, B]
    · simp [π, SimpleGraph.adjMatrix_apply, B]
    · simp [π, SimpleGraph.adjMatrix_apply, B]
    · simp [π, SimpleGraph.adjMatrix_apply, B, sum_filter_tri_card]
  have hcp : B.charpoly =
      X ^ 3 + C (-2 : ℝ) * X ^ 2 + C (-(3 * (r : ℝ) + 1)) * X + C 2 + C 0 := by
    rw [charpoly_fin_three_eq]
    simp [B, map_ofNat, map_neg, map_add, map_mul]
    ring
  have : Nonempty (Unit ⊕ (Unit ⊕ (Fin r × Fin 3))) := ⟨Sum.inl ()⟩
  rw [adjSpectralRadius_graphK3_of_three_le (by omega)]
  set b := Real.sqrt (3 * (((3 * r + 2 : ℕ) : ℝ) - 3))
  have hr2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hb_sq : b ^ 2 = 9 * (r : ℝ) - 3 := by
    rw [Real.sq_sqrt (by push_cast; linarith)]; push_cast; ring
  have hb_gt3 : 3 < b := by
    have hsq : (3 : ℝ) ^ 2 < b ^ 2 := by rw [hb_sq]; linarith
    by_contra! hle; nlinarith [Real.sqrt_nonneg (3 * (((3 * r + 2 : ℕ) : ℝ) - 3))]
  refine adjSpectralRadius_lt_of_equitableQuotient_eval_pos_of_deriv hπ hEq ?_ ?_
  · rw [hcp]
    simp only [eval_add, eval_pow, eval_X, eval_mul, eval_C]
    have heq : b ^ 3 + (-2) * b ^ 2 + (-(3 * (r : ℝ) + 1)) * b + 2 + 0 =
        (6 * (r : ℝ) - 4) * b - (18 * (r : ℝ) - 8) := by
      linear_combination (b - 2) * hb_sq
    rw [heq]
    have hsq_diff : (18 * (r : ℝ) - 8) ^ 2 < ((6 * (r : ℝ) - 4) * b) ^ 2 := by
      rw [mul_pow, hb_sq]
      nlinarith [sq_nonneg ((r : ℝ) - 2), mul_nonneg (show 0 ≤ (r : ℝ) - 2 by linarith)
        (sq_nonneg ((r : ℝ) - 2))]
    by_contra! hle
    nlinarith [Real.sqrt_nonneg (3 * (((3 * r + 2 : ℕ) : ℝ) - 3))]
  · intro x hx
    rw [hcp, eval_deriv_cubic]
    set t := x - b
    have ht : 0 ≤ t := sub_nonneg.mpr hx
    rw [show x = b + t by ring]
    have hid : 3 * (b + t) ^ 2 + 2 * (-2) * (b + t) + (-(3 * (r : ℝ) + 1)) =
        (8 / 3 * b ^ 2 - 4 * b - 2) + (6 * b - 4) * t + 3 * t ^ 2 := by
      linear_combination (1 / 3 : ℝ) * hb_sq
    rw [hid]
    have hconst : 0 < 8 / 3 * b ^ 2 - 4 * b - 2 := by
      have hb2_ge : 15 ≤ b ^ 2 := by linarith
      nlinarith [sq_nonneg (b - 3)]
    nlinarith [sq_nonneg t]

/-! ### 4. Lemma 4.5: $K_1 \vee (K_{1,t} \cup rK_3)$ vs $K_{1,1,n-2}$ -/

/-- The graph $K_1 \vee (K_{1,t} \cup rK_3)$ on `2 + t + 3 * r` vertices (Lemma 4.5). -/
def windmillPlusStarGraph (t r : ℕ) :
    SimpleGraph (Unit ⊕ ((Fin 1 ⊕ Fin t) ⊕ (Fin r × Fin 3))) :=
  SimpleGraph.join (⊤ : SimpleGraph Unit)
    (completeBipartiteGraph (Fin 1) (Fin t) ⊕g disjointCopies r (⊤ : SimpleGraph (Fin 3)))

/-- Definitional unfolding of `windmillPlusStarGraph`. -/
lemma windmillPlusStarGraph_def (t r : ℕ) :
    windmillPlusStarGraph t r = SimpleGraph.join (⊤ : SimpleGraph Unit)
      (completeBipartiteGraph (Fin 1) (Fin t) ⊕g
        disjointCopies r (⊤ : SimpleGraph (Fin 3))) := by rfl

/-- Decidable adjacency on `windmillPlusStarGraph t r`. -/
instance instDecidableRelWindmillPlusStarGraphAdj (t r : ℕ) :
    DecidableRel (windmillPlusStarGraph t r).Adj :=
  let _ : DecidableRel (completeBipartiteGraph (Fin 1) (Fin t)).Adj :=
    fun u v ↦ decidable_of_iff ((u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft))
      (by rw [completeBipartiteGraph_adj])
  fun x y ↦ decidable_of_iff
    ((SimpleGraph.join (⊤ : SimpleGraph Unit)
      (completeBipartiteGraph (Fin 1) (Fin t) ⊕g
        disjointCopies r (⊤ : SimpleGraph (Fin 3)))).Adj x y)
    (by rw [windmillPlusStarGraph_def])

/-- Two copies of the `Unit` apex are non-adjacent in `windmillPlusStarGraph t r`. -/
lemma windmillPlusStarGraph_adj_inl_inl {t r : ℕ} (u v : Unit) :
    ¬ (windmillPlusStarGraph t r).Adj (Sum.inl u) (Sum.inl v) := by
  rw [windmillPlusStarGraph_def, SimpleGraph.join_adj_inl]; simp [Subsingleton.elim u v]

@[simp]
lemma windmillPlusStarGraph_adj_inl_inr {t r : ℕ} (u : Unit)
    (y : (Fin 1 ⊕ Fin t) ⊕ (Fin r × Fin 3)) :
    (windmillPlusStarGraph t r).Adj (Sum.inl u) (Sum.inr y) := by
  rw [windmillPlusStarGraph_def]; exact SimpleGraph.join_adj_inl_inr u y

@[simp]
lemma windmillPlusStarGraph_adj_inr_inl {t r : ℕ}
    (y : (Fin 1 ⊕ Fin t) ⊕ (Fin r × Fin 3)) (u : Unit) :
    (windmillPlusStarGraph t r).Adj (Sum.inr y) (Sum.inl u) := by
  rw [windmillPlusStarGraph_def]; exact SimpleGraph.join_adj_inr_inl y u

@[simp, grind =]
lemma windmillPlusStarGraph_adj_inr_inr {t r : ℕ}
    (y₁ y₂ : (Fin 1 ⊕ Fin t) ⊕ (Fin r × Fin 3)) :
    (windmillPlusStarGraph t r).Adj (Sum.inr y₁) (Sum.inr y₂) ↔
      (completeBipartiteGraph (Fin 1) (Fin t) ⊕g
        disjointCopies r (⊤ : SimpleGraph (Fin 3))).Adj y₁ y₂ := by
  rw [windmillPlusStarGraph_def, SimpleGraph.join_adj_inr]

/-- `windmillPlusStarGraph t r` has `2 + t + 3 * r` vertices. -/
theorem card_windmillPlusStarGraph_vertex (t r : ℕ) :
    Fintype.card (Unit ⊕ ((Fin 1 ⊕ Fin t) ⊕ (Fin r × Fin 3))) = 2 + t + 3 * r := by
  simp [Fintype.card_sum, Fintype.card_prod]; omega

/-- `windmillPlusStarGraph t r` is connected for all `t, r`. -/
theorem connected_windmillPlusStarGraph (t r : ℕ) : (windmillPlusStarGraph t r).Connected := by
  rw [windmillPlusStarGraph_def]; exact connected_join_unit _

private def joinUnitStarIsoGraphK11 (t : ℕ) :
    SimpleGraph.join (⊤ : SimpleGraph Unit) (completeBipartiteGraph (Fin 1) (Fin t)) ≃g
      graphK11 (t + 2) := by
  let e : Unit ⊕ (Fin 1 ⊕ Fin t) ≃ Σ i : Fin 3, Fin (![1, 1, (t + 2) - 2] i) :=
    { toFun := fun
        | .inl () => ⟨0, ⟨0, by simp⟩⟩
        | .inr (.inl _) => ⟨1, ⟨0, by simp⟩⟩
        | .inr (.inr j) => ⟨2, ⟨j.1, by dsimp; omega⟩⟩
      invFun := fun ⟨i, x⟩ ↦ match i with
        | 0 => .inl ()
        | 1 => .inr (.inl 0)
        | 2 => .inr (.inr ⟨x.1, by have hx := x.2; dsimp at hx; omega⟩)
      left_inv := by
        rintro (⟨⟩ | (a | b))
        · rfl
        · simp [Fin.eq_zero a]
        · rfl
      right_inv := by
        rintro ⟨i, x⟩
        fin_cases i
        · exact Sigma.ext rfl (heq_of_eq (Fin.ext (by simp [Fin.eq_zero x])))
        · exact Sigma.ext rfl (heq_of_eq (Fin.ext (by simp [Fin.eq_zero x])))
        · rfl }
  refine { e with map_rel_iff' := ?_ }
  rintro (⟨⟩ | (a₁ | b₁)) (⟨⟩ | (a₂ | b₂)) <;>
    simp [e, graphK11_adj, SimpleGraph.join_adj_inr, Fin.eq_zero]

/-- `windmillPlusStarGraph t r` contains no `DCC₁` for all `t, r`. -/
theorem not_hasDCC1_windmillPlusStarGraph (t r : ℕ) :
    ¬ HasDCC1 (windmillPlusStarGraph t r) := by
  rw [windmillPlusStarGraph_def]
  refine not_hasDCC1_join_unit_sum _ _ ?_ (not_hasDCC1_join_unit_windmill r)
  rw [Iso.hasDCC1_iff (joinUnitStarIsoGraphK11 t)]
  exact not_hasDCC1_graphK11 (t + 2)

private lemma isEquitablePartition_windmillPlusStarGraph {t r : ℕ} (ht : 1 ≤ t) (hr : 1 ≤ r) :
    let π : Unit ⊕ ((Fin 1 ⊕ Fin t) ⊕ (Fin r × Fin 3)) → Fin 4 := fun
      | .inl () => 0
      | .inr (.inl (.inl _)) => 1
      | .inr (.inl (.inr _)) => 2
      | .inr (.inr _) => 3
    let B : Matrix (Fin 4) (Fin 4) ℝ :=
      Matrix.of ![![0, 1, (t : ℝ), 3 * (r : ℝ)], ![1, 0, (t : ℝ), 0],
        ![1, 1, 0, 0], ![1, 0, 0, 2]]
    Function.Surjective π ∧
      Matrix.IsEquitablePartition π B ((windmillPlusStarGraph t r).adjMatrix ℝ) ∧
      B.charpoly = X ^ 4 + C (-2 : ℝ) * X ^ 3 + C (-(2 * (t : ℝ) + 3 * r + 1)) * X ^ 2 +
        C (2 * (t : ℝ) + 2) * X + C (4 * (t : ℝ) + 3 * r * t) + C 0 := by
  classical
  intro π B
  refine ⟨fun b ↦ ?_, fun u b ↦ ?_, ?_⟩
  · fin_cases b
    · exact ⟨.inl (), rfl⟩
    · exact ⟨.inr (.inl (.inl 0)), rfl⟩
    · exact ⟨.inr (.inl (.inr ⟨0, ht⟩)), rfl⟩
    · exact ⟨.inr (.inr (⟨0, hr⟩, 0)), rfl⟩
  · rw [Finset.sum_filter, Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_sum_type,
      Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_prod_type]
    rcases u with ⟨⟩ | ((⟨⟩ | j₀) | ⟨k₀, c₀⟩) <;> fin_cases b
    · simp [π, SimpleGraph.adjMatrix_apply, B]
    · simp [π, SimpleGraph.adjMatrix_apply, B]
    · simp [π, SimpleGraph.adjMatrix_apply, B]
    · simp [π, SimpleGraph.adjMatrix_apply, B, mul_comm]
    · simp [π, SimpleGraph.adjMatrix_apply, B]
    · simp [π, SimpleGraph.adjMatrix_apply, B]
    · simp [π, SimpleGraph.adjMatrix_apply, B]
    · simp [π, SimpleGraph.adjMatrix_apply, B]
    · simp [π, SimpleGraph.adjMatrix_apply, B]
    · simp [π, SimpleGraph.adjMatrix_apply, B]
    · simp [π, SimpleGraph.adjMatrix_apply, B]
    · simp [π, SimpleGraph.adjMatrix_apply, B]
    · simp [π, SimpleGraph.adjMatrix_apply, B]
    · simp [π, SimpleGraph.adjMatrix_apply, B]
    · simp [π, SimpleGraph.adjMatrix_apply, B]
    · simp [π, SimpleGraph.adjMatrix_apply, B, sum_filter_tri_card]
  · rw [charpoly_fin_four_eq]
    dsimp only
    simp only [Fin.isValue, ↓reduceIte, show (0 : Fin 4) ≠ 1 by decide,
      show (0 : Fin 4) ≠ 2 by decide, show (0 : Fin 4) ≠ 3 by decide,
      show (1 : Fin 4) ≠ 0 by decide, show (1 : Fin 4) ≠ 2 by decide,
      show (1 : Fin 4) ≠ 3 by decide, show (2 : Fin 4) ≠ 0 by decide,
      show (2 : Fin 4) ≠ 1 by decide, show (2 : Fin 4) ≠ 3 by decide,
      show (3 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 1 by decide,
      show (3 : Fin 4) ≠ 2 by decide, B, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons, map_zero, map_ofNat, map_one, map_mul, map_add, map_neg]
    ring

/-- **Lemma 4.5**: for all `2 ≤ t` and `1 ≤ r`,
$\rho(K_1 \vee (K_{1,t} \cup rK_3)) < \rho(K_{1,1, t + 3r})$. -/
theorem adjSpectralRadius_windmillPlusStarGraph_lt_graphK11 {t r : ℕ} (ht : 2 ≤ t) (hr : 1 ≤ r) :
    (windmillPlusStarGraph t r).adjSpectralRadius <
      (graphK11 (2 + t + 3 * r)).adjSpectralRadius := by
  obtain ⟨hπ, hEq, hcp⟩ := isEquitablePartition_windmillPlusStarGraph (t := t) (r := r)
    (by omega) hr
  have : Nonempty (Unit ⊕ ((Fin 1 ⊕ Fin t) ⊕ (Fin r × Fin 3))) := ⟨Sum.inl ()⟩
  rw [adjSpectralRadius_graphK11 (by omega), dccSpectralBound_def]
  set n : ℕ := 2 + t + 3 * r
  set x₀ : ℝ := 1 / 2 + Real.sqrt (2 * (n : ℝ) - 15 / 4)
  have ht_real : (2 : ℝ) ≤ t := by exact_mod_cast ht
  have hr_real : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hn_cast : (n : ℝ) = 2 + (t : ℝ) + 3 * r := by push_cast [n]; rfl
  have hrad : (Real.sqrt (2 * (n : ℝ) - 15 / 4)) ^ 2 = 2 * (t : ℝ) + 6 * r + 1 / 4 := by
    rw [Real.sq_sqrt (by linarith), hn_cast]; ring
  have hx₀_sq : x₀ ^ 2 = x₀ + 2 * (t : ℝ) + 6 * r := by dsimp [x₀]; nlinarith
  have hx₀_gt3 : 3 < x₀ := by
    have hs : (5 / 2 : ℝ) < Real.sqrt (2 * (n : ℝ) - 15 / 4) := by
      have hsq : (5 / 2 : ℝ) ^ 2 < (Real.sqrt (2 * (n : ℝ) - 15 / 4)) ^ 2 := by
        rw [hrad]; linarith
      by_contra! hle; nlinarith [Real.sqrt_nonneg (2 * (n : ℝ) - 15 / 4)]
    dsimp [x₀]; linarith
  refine adjSpectralRadius_lt_of_equitableQuotient_eval_pos_of_deriv hπ hEq ?_ ?_
  · rw [hcp]
    simp only [eval_add, eval_pow, eval_X, eval_mul, eval_C]
    have heq : x₀ ^ 4 + (-2) * x₀ ^ 3 + (-(2 * (t : ℝ) + 3 * r + 1)) * x₀ ^ 2 +
        (2 * (t : ℝ) + 2) * x₀ + (4 * (t : ℝ) + 3 * r * t) + 0 =
        3 * (r : ℝ) * (3 * (t : ℝ) + 6 * r - 4 - x₀) := by
      linear_combination (x₀ ^ 2 - x₀ + 3 * (r : ℝ) - 2) * hx₀_sq
    rw [heq]
    have hlin : 0 < 3 * (t : ℝ) + 6 * r - 9 / 2 := by linarith
    have hsq_diff : (Real.sqrt (2 * (n : ℝ) - 15 / 4)) ^ 2 <
        (3 * (t : ℝ) + 6 * r - 9 / 2) ^ 2 := by
      rw [hrad]
      nlinarith [sq_nonneg ((t : ℝ) - 2), sq_nonneg ((r : ℝ) - 1),
        mul_nonneg (show 0 ≤ (t : ℝ) - 2 by linarith) (show 0 ≤ (r : ℝ) - 1 by linarith)]
    have hpos_fac : 0 < 3 * (t : ℝ) + 6 * r - 4 - x₀ := by
      have hs : Real.sqrt (2 * (n : ℝ) - 15 / 4) < 3 * (t : ℝ) + 6 * r - 9 / 2 := by
        by_contra! hle; nlinarith [Real.sqrt_nonneg (2 * (n : ℝ) - 15 / 4)]
      dsimp [x₀]; linarith
    positivity
  · intro x hx
    rw [hcp, eval_deriv_quartic]
    set s := x - x₀
    have hs : 0 ≤ s := sub_nonneg.mpr hx
    rw [show x = x₀ + s by ring]
    have hid : 4 * (x₀ + s) ^ 3 + 3 * (-2) * (x₀ + s) ^ 2 +
        2 * (-(2 * (t : ℝ) + 3 * r + 1)) * (x₀ + s) + (2 * (t : ℝ) + 2) =
        ((4 * (t : ℝ) + 18 * r - 4) * x₀ - 2 * (t : ℝ) - 12 * r + 2) +
          (20 * (t : ℝ) + 66 * r - 2) * s + (12 * x₀ - 6) * s ^ 2 + 4 * s ^ 3 := by
      linear_combination (4 * x₀ + 12 * s - 2) * hx₀_sq
    rw [hid]
    nlinarith [sq_nonneg s, mul_nonneg hs (sq_nonneg x₀)]

/-- Quotient-form restatement of Lemma 4.5 in terms of `n` and `t`. -/
theorem adjSpectralRadius_windmillPlusStarGraph_lt_graphK11_of_mod {n t : ℕ} (ht : 2 ≤ t)
    (hn : 5 + t ≤ n) (hmod : (n - t) % 3 = 2) :
    (windmillPlusStarGraph t ((n - t - 2) / 3)).adjSpectralRadius <
      (graphK11 n).adjSpectralRadius := by
  have hr : 1 ≤ (n - t - 2) / 3 := by omega
  have heq : 2 + t + 3 * ((n - t - 2) / 3) = n := by omega
  have h := adjSpectralRadius_windmillPlusStarGraph_lt_graphK11 ht hr
  rwa [heq] at h

end Papers.arxiv_2406_17820

end
