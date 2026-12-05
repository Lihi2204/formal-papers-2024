module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Dubinsky, Kun-Mao Chao, César
   Massri, Gabriel Taubin, "Lower Bounds for the Minimum Spanning Tree Cycle Intersection
   Problem", arXiv:2404.17428, https://arxiv.org/abs/2404.17428. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_17428.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Papers.arxiv_2404_17428.Bonds
import Papers.arxiv_2404_17428.UniversalVertex
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Convex Quadratic Optimization and the Main Lower Bound

This module formalizes the convex optimization lemmas of Section 2.2 and the main lower bound
and regular-subgraph evaluation of Section 3 of Dubinsky, Chao, Massri, and Taubin
(`arXiv:2404.17428`) under standard Lean axioms.

## Main results

* `Papers.arxiv_2404_17428.quadratic_strictConvexOn_iff_posDef`: Lemma 8
  (`lemma:strictly_convex`, `main.tex:355-361`, Boyd & Vandenberghe §3.1.4).
* `Papers.arxiv_2404_17428.one_add_allOnes_posDef`: Lemma 9
  (`lemma:matrix_is_strictly_convex`, `main.tex:363-374`).
* `Papers.arxiv_2404_17428.reducedObj_strictConvexOn` and
  `Papers.arxiv_2404_17428.reducedObj_global_min`: strict convexity and unique global minimum
  of the reduced quadratic objective $\hat f$ (`main.tex:418-451`).
* `Papers.arxiv_2404_17428.lowerBound_le_intersectionNumber`: Theorem 10 (`teo:main`,
  `main.tex:385-458`).
* `Papers.arxiv_2404_17428.lowerBound_ratio_regular_subgraph`: Lemma 11
  (`lemma:bound_regular_graph`, `main.tex:528-558`).
-/

public section

namespace Papers.arxiv_2404_17428

open SimpleGraph Matrix

section ConvexQuadratic

/-- The matrix $M_n = I + \mathbf{1}$ of size $n \times n$, where $I$ is the identity matrix
and $\mathbf{1}$ is the all-ones matrix (`main.tex:364-370`). -/
def idAddAllOnes (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  (1 : Matrix (Fin n) (Fin n) ℝ) + Matrix.of (fun _ _ ↦ (1 : ℝ))

/-- Exact quadratic form evaluation for `idAddAllOnes n`:
`x ⬝ᵥ ((I + 1) *ᵥ x) = ∑ i, (x i) ^ 2 + (∑ i, x i) ^ 2`. -/
theorem dotProduct_idAddAllOnes_mulVec (n : ℕ) (x : Fin n → ℝ) :
    dotProduct x ((idAddAllOnes n).mulVec x) =
      (∑ i : Fin n, (x i) ^ 2) + (∑ i : Fin n, x i) ^ 2 := by
  rw [idAddAllOnes, add_mulVec, dotProduct_add, one_mulVec]
  congr 1
  · simp [dotProduct, sq]
  · simp only [dotProduct, mulVec, Matrix.of_apply, one_mul, sq, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm

/-- Algebraic midpoint-excess identity for any real quadratic function
`f x = x ⬝ᵥ (Q *ᵥ x) + c ⬝ᵥ x + d`: when `a + b = 1`,
`a * f x + b * f y - f (a • x + b • y) = a * b * ((x - y) ⬝ᵥ (Q *ᵥ (x - y)))`. -/
private lemma quadratic_convex_excess {ι : Type*} [Fintype ι]
    (Q : Matrix ι ι ℝ) (c : ι → ℝ) (d : ℝ) (x y : ι → ℝ) {a b : ℝ} (hab : a + b = 1) :
    a * (dotProduct x (Q.mulVec x) + dotProduct c x + d) +
      b * (dotProduct y (Q.mulVec y) + dotProduct c y + d) -
      (dotProduct (a • x + b • y) (Q.mulVec (a • x + b • y)) +
        dotProduct c (a • x + b • y) + d) =
      a * b * dotProduct (x - y) (Q.mulVec (x - y)) := by
  have h1 : dotProduct (a • x + b • y) (Q.mulVec (a • x + b • y)) =
      a * a * dotProduct x (Q.mulVec x) + a * b * dotProduct x (Q.mulVec y) +
      b * a * dotProduct y (Q.mulVec x) + b * b * dotProduct y (Q.mulVec y) := by
    simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, smul_eq_mul]
    ring
  have h2 : dotProduct c (a • x + b • y) = a * dotProduct c x + b * dotProduct c y := by
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]
  have h3 : dotProduct (x - y) (Q.mulVec (x - y)) =
      dotProduct x (Q.mulVec x) - dotProduct x (Q.mulVec y) -
      dotProduct y (Q.mulVec x) + dotProduct y (Q.mulVec y) := by
    simp only [mulVec_sub, sub_dotProduct, dotProduct_sub]
    ring
  rw [h1, h2, h3]
  have hb_eq : b = 1 - a := by linarith
  have ha : a - a * a = a * b := by rw [hb_eq]; ring
  have hb : b - b * b = a * b := by rw [hb_eq]; ring
  linear_combination
    (dotProduct x (Q.mulVec x)) * ha +
    (dotProduct y (Q.mulVec y)) * hb +
    d * hab

/-- General strict convexity criterion for a real quadratic function without symmetry:
`x ↦ x ⬝ᵥ (Q *ᵥ x) + c ⬝ᵥ x + d` is strictly convex on `ℝ^ι` iff `x ⬝ᵥ (Q *ᵥ x) > 0` for all
nonzero `x`. -/
theorem quadratic_strictConvexOn_iff_forall_pos {ι : Type*} [Fintype ι]
    (Q : Matrix ι ι ℝ) (c : ι → ℝ) (d : ℝ) :
    StrictConvexOn ℝ Set.univ (fun x : ι → ℝ ↦ dotProduct x (Q.mulVec x) + dotProduct c x + d) ↔
      ∀ x : ι → ℝ, x ≠ 0 → 0 < dotProduct x (Q.mulVec x) := by
  constructor
  · intro hsc x hx
    have hlt := hsc.2 (Set.mem_univ x) (Set.mem_univ (0 : ι → ℝ)) hx
      (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
    have hex := quadratic_convex_excess Q c d x 0 (a := 1 / 2) (b := 1 / 2) (by norm_num)
    simp only [sub_zero, smul_eq_mul] at hex hlt
    linarith
  · intro hpos
    refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
    have hsub_ne : x - y ≠ 0 := sub_ne_zero.mpr hxy
    have hq : 0 < dotProduct (x - y) (Q.mulVec (x - y)) := hpos (x - y) hsub_ne
    have hex := quadratic_convex_excess Q c d x y hab
    have hprod : 0 < a * b * dotProduct (x - y) (Q.mulVec (x - y)) :=
      mul_pos (mul_pos ha hb) hq
    simp only [smul_eq_mul]
    linarith

/-- Lemma 8 (`lemma:strictly_convex`, `main.tex:355-361`, Boyd & Vandenberghe §3.1.4): for a
symmetric real matrix `Q`, the quadratic function `f x = x ⬝ᵥ (Q *ᵥ x) + c ⬝ᵥ x + d` is
strictly convex on `ℝ^n` if and only if `Q` is positive definite. -/
theorem quadratic_strictConvexOn_iff_posDef {ι : Type*} [Fintype ι]
    {Q : Matrix ι ι ℝ} (hQ : Q.IsHermitian) (c : ι → ℝ) (d : ℝ) :
    StrictConvexOn ℝ Set.univ (fun x : ι → ℝ ↦ dotProduct x (Q.mulVec x) + dotProduct c x + d) ↔
      Q.PosDef := by
  rw [quadratic_strictConvexOn_iff_forall_pos, Matrix.posDef_iff_dotProduct_mulVec]
  simp only [hQ, true_and, star_trivial]

/-- Lemma 9 (`lemma:matrix_is_strictly_convex`, `main.tex:363-374`): the matrix `M_n = I + 1`
is positive definite for every `n : ℕ`. -/
theorem one_add_allOnes_posDef (n : ℕ) : (idAddAllOnes n).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · ext i j
    simp [idAddAllOnes, Matrix.conjTranspose_apply, Matrix.one_apply, eq_comm]
  · intro x hx
    simp only [star_trivial, dotProduct_idAddAllOnes_mulVec]
    have hex : ∃ i : Fin n, x i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hx (funext hall)
    rcases hex with ⟨i, hi⟩
    have hpos_i : 0 < (x i) ^ 2 := sq_pos_of_ne_zero hi
    have hle_sum : (x i) ^ 2 ≤ ∑ j : Fin n, (x j) ^ 2 :=
      Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ i)
    have hsq_nonneg : 0 ≤ (∑ j : Fin n, x j) ^ 2 := sq_nonneg _
    linarith

/-- The reduced quadratic objective function $\hat f : \mathbb{R}^{n-2} \to \mathbb{R}$
obtained by eliminating the last coordinate via $x_{n-1} = \nu - \sum_{i=1}^{n-2} x_i$
(`main.tex:418-419`). -/
noncomputable def reducedObj (n : ℕ) (ν : ℝ) (x : Fin (n - 2) → ℝ) : ℝ :=
  (∑ i : Fin (n - 2), x i * (x i - 1) / 2) +
    (ν - ∑ i : Fin (n - 2), x i) * ((ν - ∑ i : Fin (n - 2), x i) - 1) / 2

/-- Matrix representation of the reduced objective (`main.tex:426-430`):
`reducedObj n ν x = (1/2) * (x ⬝ᵥ ((I + 1) *ᵥ x) - 2 * ν * (x ⬝ᵥ 1) + ν^2 - ν)`. -/
theorem reducedObj_eq_quadratic (n : ℕ) (ν : ℝ) (x : Fin (n - 2) → ℝ) :
    reducedObj n ν x =
      dotProduct x ((((1 / 2 : ℝ) • idAddAllOnes (n - 2))).mulVec x) +
        dotProduct (fun _ : Fin (n - 2) ↦ -ν) x + (ν ^ 2 - ν) / 2 := by
  unfold reducedObj
  have hsmul : dotProduct x ((((1 / 2 : ℝ) • idAddAllOnes (n - 2))).mulVec x) =
      (1 / 2 : ℝ) * ((∑ i : Fin (n - 2), (x i) ^ 2) + (∑ i : Fin (n - 2), x i) ^ 2) := by
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_idAddAllOnes_mulVec]
  have hlin : dotProduct (fun _ : Fin (n - 2) ↦ -ν) x = -ν * ∑ i : Fin (n - 2), x i := by
    simp [dotProduct, Finset.mul_sum]
  have hsum : ∑ i : Fin (n - 2), x i * (x i - 1) / 2 =
      ((∑ i : Fin (n - 2), (x i) ^ 2) - ∑ i : Fin (n - 2), x i) / 2 := by
    rw [div_eq_mul_inv, sub_mul, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hsmul, hlin, hsum]
  ring

/-- The reduced objective `reducedObj n ν` is strictly convex on `ℝ^{n-2}` (`main.tex:437-439`). -/
theorem reducedObj_strictConvexOn (n : ℕ) (ν : ℝ) :
    StrictConvexOn ℝ Set.univ (reducedObj n ν) := by
  have hfun : reducedObj n ν = fun x : Fin (n - 2) → ℝ ↦
      dotProduct x ((((1 / 2 : ℝ) • idAddAllOnes (n - 2))).mulVec x) +
        dotProduct (fun _ : Fin (n - 2) ↦ -ν) x + (ν ^ 2 - ν) / 2 :=
    funext (reducedObj_eq_quadratic n ν)
  rw [hfun]
  have hM := one_add_allOnes_posDef (n - 2)
  have hpos : ((1 / 2 : ℝ) • idAddAllOnes (n - 2)).PosDef := by
    apply Matrix.PosDef.of_dotProduct_mulVec_pos
    · ext i j
      simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, star_trivial]
      have hsym := congrFun (congrFun hM.isHermitian i) j
      simp only [Matrix.conjTranspose_apply, star_trivial] at hsym
      rw [hsym]
    · intro x hx
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      have hq : 0 < star x ⬝ᵥ (idAddAllOnes (n - 2)).mulVec x := hM.dotProduct_mulVec_pos hx
      linarith
  exact (quadratic_strictConvexOn_iff_posDef hpos.isHermitian _ _).mpr hpos

/-- Completing-the-square identity for `reducedObj n ν` around the critical point
`xStar i = ν / (n - 1)` (`main.tex:442-451`). -/
theorem reducedObj_sub_min (n : ℕ) (hn : 2 ≤ n) (ν : ℝ) (x : Fin (n - 2) → ℝ) :
    let xStar : Fin (n - 2) → ℝ := fun _ ↦ ν / ((n - 1 : ℕ) : ℝ)
    reducedObj n ν x =
      (1 / 2 : ℝ) * dotProduct (x - xStar) ((idAddAllOnes (n - 2)).mulVec (x - xStar)) +
        (1 / 2 : ℝ) * (ν ^ 2 / ((n - 1 : ℕ) : ℝ) - ν) := by
  intro xStar
  have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by
    have : 0 < n - 1 := by omega
    exact Nat.cast_pos.mpr this
  have hn1_ne : ((n - 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hn1_pos
  have hcast : ((n - 2 : ℕ) : ℝ) = ((n - 1 : ℕ) : ℝ) - 1 := by
    have : n - 2 + 1 = n - 1 := by omega
    have h1 : ((n - 2 : ℕ) : ℝ) + 1 = ((n - 1 : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  rw [reducedObj_eq_quadratic, dotProduct_idAddAllOnes_mulVec]
  have hsmul : dotProduct x ((((1 / 2 : ℝ) • idAddAllOnes (n - 2))).mulVec x) =
      (1 / 2 : ℝ) * ((∑ i : Fin (n - 2), (x i) ^ 2) + (∑ i : Fin (n - 2), x i) ^ 2) := by
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_idAddAllOnes_mulVec]
  have hlin : dotProduct (fun _ : Fin (n - 2) ↦ -ν) x = -ν * ∑ i : Fin (n - 2), x i := by
    simp [dotProduct, Finset.mul_sum]
  rw [hsmul, hlin]
  have hsum_sq : ∑ i : Fin (n - 2), ((x - xStar) i) ^ 2 =
      (∑ i : Fin (n - 2), (x i) ^ 2) -
        2 * (ν / ((n - 1 : ℕ) : ℝ)) * (∑ i : Fin (n - 2), x i) +
        ((n - 2 : ℕ) : ℝ) * (ν / ((n - 1 : ℕ) : ℝ)) ^ 2 := by
    have hpt : ∀ i : Fin (n - 2), ((x - xStar) i) ^ 2 =
        (x i) ^ 2 - 2 * (ν / ((n - 1 : ℕ) : ℝ)) * x i + (ν / ((n - 1 : ℕ) : ℝ)) ^ 2 := by
      intro i
      simp only [Pi.sub_apply, xStar]
      ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsum_lin : ∑ i : Fin (n - 2), (x - xStar) i =
      (∑ i : Fin (n - 2), x i) - ((n - 2 : ℕ) : ℝ) * (ν / ((n - 1 : ℕ) : ℝ)) := by
    simp only [Pi.sub_apply, xStar, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  rw [hsum_sq, hsum_lin, hcast]
  field_simp [hn1_ne]
  ring

/-- Global optimality and uniqueness of the minimizer `x_i = ν / (n - 1)` of `reducedObj n ν`
(`main.tex:443-451`). -/
theorem reducedObj_global_min (n : ℕ) (hn : 2 ≤ n) (ν : ℝ) :
    let xStar : Fin (n - 2) → ℝ := fun _ ↦ ν / ((n - 1 : ℕ) : ℝ)
    reducedObj n ν xStar = (1 / 2 : ℝ) * (ν ^ 2 / ((n - 1 : ℕ) : ℝ) - ν) ∧
      (∀ x : Fin (n - 2) → ℝ, (1 / 2 : ℝ) * (ν ^ 2 / ((n - 1 : ℕ) : ℝ) - ν) ≤ reducedObj n ν x) ∧
      (∀ x : Fin (n - 2) → ℝ, IsMinOn (reducedObj n ν) Set.univ x → x = xStar) := by
  intro xStar
  have hval : reducedObj n ν xStar = (1 / 2 : ℝ) * (ν ^ 2 / ((n - 1 : ℕ) : ℝ) - ν) := by
    rw [reducedObj_sub_min n hn ν xStar]
    simp [xStar]
  have hle : ∀ x : Fin (n - 2) → ℝ,
      (1 / 2 : ℝ) * (ν ^ 2 / ((n - 1 : ℕ) : ℝ) - ν) ≤ reducedObj n ν x := by
    intro x
    rw [reducedObj_sub_min n hn ν x, dotProduct_idAddAllOnes_mulVec]
    have h1 : 0 ≤ ∑ i : Fin (n - 2), ((x - xStar) i) ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    have h2 : 0 ≤ (∑ i : Fin (n - 2), (x - xStar) i) ^ 2 := sq_nonneg _
    linarith
  have hmin : IsMinOn (reducedObj n ν) Set.univ xStar := fun x _ ↦ hval.symm ▸ hle x
  refine ⟨hval, hle, fun x hx ↦ ?_⟩
  exact (reducedObj_strictConvexOn n ν).eq_of_isMinOn hx hmin (Set.mem_univ x) (Set.mem_univ xStar)

/-- Constrained quadratic lower bound on `ℝ^{n-1}` (`main.tex:412-454`): for `2 ≤ n` and any
`y : Fin (n - 1) → ℝ` with `∑ i, y i = ν`,
`(1 / 2) * (ν ^ 2 / (n - 1) - ν) ≤ ∑ i, y i * (y i - 1) / 2`. -/
theorem sum_choose_two_real_ge (n : ℕ) (hn : 2 ≤ n) (ν : ℝ) (y : Fin (n - 1) → ℝ)
    (hsum : ∑ i : Fin (n - 1), y i = ν) :
    (1 / 2 : ℝ) * (ν ^ 2 / ((n - 1 : ℕ) : ℝ) - ν) ≤
      ∑ i : Fin (n - 1), y i * (y i - 1) / 2 := by
  have heq_n : n - 2 + 1 = n - 1 := by omega
  let e : Fin (n - 2 + 1) ≃ Fin (n - 1) := finCongr heq_n
  let y' : Fin (n - 2 + 1) → ℝ := y ∘ e
  let x : Fin (n - 2) → ℝ := fun i ↦ y' i.castSucc
  have hsum' : ∑ i : Fin (n - 2 + 1), y' i = ν := by
    rw [← hsum]
    exact Fintype.sum_equiv e y' y (fun i ↦ rfl)
  have hlast : y' (Fin.last (n - 2)) = ν - ∑ i : Fin (n - 2), x i := by
    rw [Fin.sum_univ_castSucc] at hsum'
    linarith
  have hobj : ∑ i : Fin (n - 1), y i * (y i - 1) / 2 = reducedObj n ν x := by
    rw [← Fintype.sum_equiv e (fun i ↦ y' i * (y' i - 1) / 2) (fun i ↦ y i * (y i - 1) / 2)
      (fun i ↦ rfl), Fin.sum_univ_castSucc, hlast]
    rfl
  rw [hobj]
  exact (reducedObj_global_min n hn ν).2.1 x

end ConvexQuadratic

section MainLowerBound

/-- Casting `k.choose 2` to `ℝ` equals `k * (k - 1) / 2`. -/
private lemma cast_choose_two (k : ℕ) : ((k.choose 2 : ℕ) : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
  rw [Nat.choose_two_right]
  cases k with
  | zero => simp
  | succ m =>
    have heven : 2 ∣ (m + 1) * m := by
      rcases Nat.even_or_odd m with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · exact ⟨(t + t + 1) * t, by ring⟩
      · exact ⟨(t + 1) * (2 * t + 1), by ring⟩
    rw [Nat.add_sub_cancel, Nat.cast_div heven (by norm_num : (2 : ℝ) ≠ 0)]
    push_cast
    ring

/-- Theorem 10 (`teo:main`, `main.tex:385-458`): for every finite connected graph `G` with at
least two vertices (`n = |V| ≥ 2`),
`(1 / 2) * (ν^2 / (n - 1) - ν) ≤ intersectionNumber G`. -/
theorem lowerBound_le_intersectionNumber {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) (hn : 1 < Nat.card V) :
    graphLowerBound G ≤ (intersectionNumber G : ℝ) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨T, hT, hSol⟩ := exists_isMSTCISolution hG
  obtain ⟨bHat, hbHat⟩ := exists_isNonRedundantBondSet hSol.le hT
  obtain ⟨hbound_nat, hsum_nat⟩ :=
    sum_choose_two_le_intersectionNumber_and_cyclomaticNumber_eq hSol hbHat
  have hcard_T : T.edgeFinset.card = Nat.card V - 1 := by
    have h1 := hT.card_edgeFinset
    have h2 : Fintype.card V = Nat.card V := (Nat.card_eq_fintype_card).symm
    omega
  let eEquiv : T.edgeFinset ≃ Fin (Nat.card V - 1) := T.edgeFinset.equivFinOfCardEq hcard_T
  let y : Fin (Nat.card V - 1) → ℝ := fun i ↦ (((bHat (eEquiv.symm i).1).ncard - 1 : ℕ) : ℝ)
  have hsum_y : ∑ i : Fin (Nat.card V - 1), y i = (cyclomaticNumber G : ℝ) := by
    have hnat_cast : (cyclomaticNumber G : ℝ) =
        ∑ e ∈ T.edgeFinset, (((bHat e).ncard - 1 : ℕ) : ℝ) := by
      rw [hsum_nat, Nat.cast_sum]
    rw [hnat_cast, ← Finset.sum_attach T.edgeFinset]
    exact Fintype.sum_equiv eEquiv.symm y
      (fun e : T.edgeFinset ↦ (((bHat e.1).ncard - 1 : ℕ) : ℝ)) (fun _ ↦ rfl)
  have hsum_choose : ∑ i : Fin (Nat.card V - 1), y i * (y i - 1) / 2 =
      ((∑ e ∈ T.edgeFinset, ((bHat e).ncard - 1).choose 2 : ℕ) : ℝ) := by
    rw [Nat.cast_sum, ← Finset.sum_attach T.edgeFinset]
    calc
      ∑ i : Fin (Nat.card V - 1), y i * (y i - 1) / 2
          = ∑ i : Fin (Nat.card V - 1),
              ((((bHat (eEquiv.symm i).1).ncard - 1).choose 2 : ℕ) : ℝ) := by
            refine Finset.sum_congr rfl fun i _ ↦ (cast_choose_two _).symm
      _ = ∑ e : T.edgeFinset, ((((bHat e.1).ncard - 1).choose 2 : ℕ) : ℝ) :=
            Fintype.sum_equiv eEquiv.symm _ _ (fun _ ↦ rfl)
  rw [graphLowerBound_eq]
  calc
    (1 / 2 : ℝ) * (((cyclomaticNumber G : ℝ) ^ 2) / ((Nat.card V - 1 : ℕ) : ℝ) -
        (cyclomaticNumber G : ℝ))
        ≤ ∑ i : Fin (Nat.card V - 1), y i * (y i - 1) / 2 :=
          sum_choose_two_real_ge (Nat.card V) hn (cyclomaticNumber G : ℝ) y hsum_y
    _ = ((∑ e ∈ T.edgeFinset, ((bHat e).ncard - 1).choose 2 : ℕ) : ℝ) := hsum_choose
    _ ≤ (intersectionNumber G : ℝ) := Nat.cast_le.mpr hbound_nat

/-- Exact ratio for Lemma 11 (`lemma:bound_regular_graph`, `main.tex:528-558`): if `G` has a
universal vertex `u` and `G - {u}` is a nonempty `k`-regular graph with `k ≥ 2`, then
`graphLowerBound G / intersectionNumber G = (k - 2) / (4 * (k - 1))`. -/
theorem lowerBound_ratio_regular_subgraph_eq {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u : V} {k : ℕ}
    (hu : G.IsUniversal u) (hn : 1 < Fintype.card V)
    (hreg : (G.induce {v : V | v ≠ u}).IsRegularOfDegree k) (hk : 2 ≤ k) :
    graphLowerBound G / (intersectionNumber G : ℝ) = ((k : ℝ) - 2) / (4 * ((k : ℝ) - 1)) := by
  let G' := G.induce {v : V | v ≠ u}
  have hcardV : Nat.card V = Fintype.card V := Nat.card_eq_fintype_card
  have hcardU : Fintype.card ↑{v : V | v ≠ u} = Fintype.card V - 1 := by
    change Fintype.card {v : V // v ≠ u} = Fintype.card V - 1
    simp
  have hdeg_v : ∀ v : V, v ≠ u → (G.neighborSet v).ncard = k + 1 := by
    intro v hvu
    have himg : Subtype.val '' G'.neighborSet ⟨v, hvu⟩ = G.neighborSet v \ {u} := by
      ext w
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨hz, z.2⟩
      · rintro ⟨hw, hwu⟩
        exact ⟨⟨w, hwu⟩, hw, rfl⟩
    have hcard' : (G'.neighborSet ⟨v, hvu⟩).ncard = k := by
      rw [ncard_neighborSet]
      exact hreg.degree_eq ⟨v, hvu⟩
    have hdiff : (G.neighborSet v \ {u}).ncard = k := by
      rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective, hcard']
    have humem : u ∈ G.neighborSet v := (hu hvu.symm).symm
    have hpos : 0 < (G.neighborSet v).ncard :=
      (Set.ncard_pos (Set.toFinite _)).mpr ⟨u, humem⟩
    rw [Set.ncard_sdiff_singleton_of_mem humem] at hdiff
    omega
  have hcap : intersectionNumber G = (Fintype.card V - 1) * k.choose 2 := by
    rw [intersectionNumber_eq_star_formula_ncard hu]
    have hconst :
        ∀ v ∈ Finset.univ.erase u, ((G.neighborSet v).ncard - 1).choose 2 = k.choose 2 := by
      intro v hv
      rw [hdeg_v v (Finset.mem_erase.mp hv).1, Nat.add_sub_cancel]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ u),
      Finset.card_univ, smul_eq_mul]
  have htwo_nu : 2 * cyclomaticNumber G = (Fintype.card V - 1) * k := by
    have hhand : ∑ x : ↑{v : V | v ≠ u}, G'.degree x = 2 * G'.edgeSet.ncard := by
      rw [G'.sum_degrees_eq_twice_card_edges, ← Set.ncard_coe_finset, coe_edgeFinset]
    have hsum_reg : ∑ x : ↑{v : V | v ≠ u}, G'.degree x = (Fintype.card V - 1) * k := by
      have : ∀ x : ↑{v : V | v ≠ u}, G'.degree x = k := fun x ↦ hreg.degree_eq x
      simp [this, hcardU]
    have hedge_eq : G'.edgeSet.ncard = cyclomaticNumber G := by
      rw [cyclomaticNumber_eq_ncard_sdiff (starGraph_le_iff.mpr hu) (isTree_starGraph u)]
      have himg : Sym2.map (Subtype.val : ↑{v : V | v ≠ u} → V) '' G'.edgeSet =
          G.edgeSet \ (starGraph u).edgeSet := by
        ext f
        constructor
        · rintro ⟨f', hf', rfl⟩
          induction f' using Sym2.ind with
          | _ a b =>
            refine ⟨hf', ?_⟩
            intro h
            rcases (starGraph_adj.mp h).2 with ha | hb
            · exact a.2 ha
            · exact b.2 hb
        · rintro ⟨hfG, hfS⟩
          induction f using Sym2.ind with
          | _ a b =>
            have ha : a ≠ u := by
              rintro rfl
              exact hfS (starGraph_center_adj (G.ne_of_adj hfG))
            have hb : b ≠ u := by
              rintro rfl
              exact hfS (starGraph_center_adj' (G.ne_of_adj hfG).symm)
            exact ⟨s(⟨a, ha⟩, ⟨b, hb⟩), hfG, rfl⟩
      rw [← himg, Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)]
    omega
  have hn1_pos : (0 : ℝ) < ((Fintype.card V - 1 : ℕ) : ℝ) := by
    have : 0 < Fintype.card V - 1 := by omega
    exact Nat.cast_pos.mpr this
  have hn1_ne : ((Fintype.card V - 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hn1_pos
  have hk_ne : (k : ℝ) ≠ 0 := by
    have : 0 < k := by omega
    exact Nat.cast_ne_zero.mpr (ne_of_gt this)
  have hk1_ne : (k : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk
    linarith
  have hnu_real : (cyclomaticNumber G : ℝ) = ((Fintype.card V - 1 : ℕ) : ℝ) * (k : ℝ) / 2 := by
    have h2 : (2 : ℝ) * (cyclomaticNumber G : ℝ) = ((Fintype.card V - 1 : ℕ) : ℝ) * (k : ℝ) := by
      exact_mod_cast htwo_nu
    linarith
  have hcap_real : (intersectionNumber G : ℝ) =
      ((Fintype.card V - 1 : ℕ) : ℝ) * (k : ℝ) * ((k : ℝ) - 1) / 2 := by
    rw [hcap, Nat.cast_mul, cast_choose_two]
    ring
  rw [graphLowerBound_eq, hcardV, hnu_real, hcap_real]
  field_simp [hn1_ne, hk_ne, hk1_ne]
  ring

/-- Lemma 11 (`lemma:bound_regular_graph`, `main.tex:528-558`): if `G` contains a universal
vertex `u` such that the nonempty subgraph `G - {u}` is `k`-regular with `k ≥ 4`, then
`1 / 8 ≤ graphLowerBound G / intersectionNumber G ≤ 1 / 4`. -/
theorem lowerBound_ratio_regular_subgraph {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u : V} {k : ℕ}
    (hu : G.IsUniversal u) (hn : 1 < Fintype.card V)
    (hreg : (G.induce {v : V | v ≠ u}).IsRegularOfDegree k) (hk : 4 ≤ k) :
    (1 / 8 : ℝ) ≤ graphLowerBound G / (intersectionNumber G : ℝ) ∧
      graphLowerBound G / (intersectionNumber G : ℝ) ≤ (1 / 4 : ℝ) := by
  rw [lowerBound_ratio_regular_subgraph_eq hu hn hreg (by omega)]
  have hk_real : (4 : ℝ) ≤ (k : ℝ) := Nat.ofNat_le_cast.mpr hk
  have hden : 0 < 4 * ((k : ℝ) - 1) := by linarith
  constructor
  · rw [le_div_iff₀ hden]
    linarith
  · rw [div_le_iff₀ hden]
    linarith

end MainLowerBound

end Papers.arxiv_2404_17428

end
