module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Sowa, Anand Srivastav, "A
   Constructive Winning Maker Strategy in the Maker-Breaker $C_4$-Game", arXiv:2405.04462,
   https://arxiv.org/abs/2405.04462, DOI: https://doi.org/10.37236/13003. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_04462.Defs
import Papers.arxiv_2405_04462.PrimeFieldGraphs
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asymptotic Counterexample to the Literal Breaker Bound

Formal asymptotic counterexample demonstrating that the literal form of part (i) of Lemma 2.7 in
Sowa and Srivastav, *A Constructive Winning Maker Strategy
in the Maker-Breaker $C_4$-Game* (`arXiv:2405.04462`), fails under all standing and
stopping-state hypotheses when non-integer degree-ceiling slack is present, proved under standard
Lean axioms.

## Main results

- `lemma_dangerous_edges_i_counterexample`: for all parameters `c > 0`, `δ > 1`,
  `c * δ < 0.16`, and `β < 1 - √(cδ)` (covering all `β ∈ (0.6, 1 - √(cδ))`), there exist
  arbitrarily large valid stopping states `(n, q, M, B)` with `1 ≤ q ≤ c n^(2/3)`, `|B| = q |M|`,
  `M ∈ partialMinDegFamily`, and `M` $C_4$-free where `|B| > (c δ / 2) n^2`.

## Source correspondence

- `lemma_dangerous_edges_i_counterexample`: Lemma 2.7(i) (`C_4-Maker.tex:201,213-214`,
  `arXiv:2405.04462`).

## Formalization Notes

In `C_4-Maker.tex:213-214`, applying Theorem 2.2 yields `|M| ≤ (n / 2) ⌈δ n^(1/3)⌉` rather than
`(δ / 2) n^(4/3)`. A single Erdős–Rényi/Sidon prime-field $C_4$-free block `primeFieldGraph` on
`(D + 1) × ZMod P` of exact degree `D = ⌈δ n^(1/3)⌉ ≥ δ n^(1/3) + 1/5` produces `|B| = q |M|`
exceeding `(c δ / 2) n^2` by `Θ(c n^(5/3))` for arbitrarily large `n`.
-/

public section

namespace Papers.arxiv_2405_04462

open SimpleGraph

/-! ### 1. Cube-Root Arithmetic Helpers -/

private theorem rpow_one_third_cube {a : ℝ} (ha : 0 ≤ a) :
    (a ^ ((1 : ℝ) / 3)) ^ 3 = a := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha]
  rw [show ((1 : ℝ) / 3) * ((3 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]

private theorem lt_rpow_one_third_iff {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    b < a ^ ((1 : ℝ) / 3) ↔ b ^ 3 < a := by
  have h1 : 0 ≤ a ^ ((1 : ℝ) / 3) := Real.rpow_nonneg ha _
  rw [← pow_lt_pow_iff_left₀ hb h1 (by decide : 3 ≠ 0), rpow_one_third_cube ha]

private theorem rpow_two_thirds_eq_sq {a : ℝ} (ha : 0 ≤ a) :
    a ^ ((2 : ℝ) / 3) = (a ^ ((1 : ℝ) / 3)) ^ 2 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha]
  congr 1
  norm_num

private theorem cube_sub_cube (u v : ℝ) :
    u ^ 3 - v ^ 3 = (u - v) * (u ^ 2 + u * v + v ^ 2) := by ring

/-! ### 2. Asymptotic Counterexample to the Literal Breaker Edge Bound -/

/-- For all parameters `c > 0`, `δ > 1`, `c * δ < 0.16`, and `β < 1 - √(cδ)` (covering every
`β ∈ (0.6, 1 - √(cδ))`), there exist arbitrarily large $C_4$-free stopping states `(n, q, M, B)`
with `1 ≤ q ≤ c n^(2/3)`, `|B| = q |M|`, `deg_M(v) ≤ ⌈δ n^(1/3)⌉`, and
`M ∈ partialMinDegFamily`, where Breaker's edge count strictly exceeds `(c * δ / 2) * n ^ 2`. -/
theorem lemma_dangerous_edges_i_counterexample {c δ β : ℝ} (hc0 : 0 < c) (hδ : 1 < δ)
    (hcδ : c * δ < (16 : ℝ) / 100) (hβ1 : β < 1 - Real.sqrt (c * δ)) :
    ∀ N : ℕ, ∃ (n q : ℕ) (M B : Finset (Sym2 (Fin n))),
      N ≤ n ∧
      1 ≤ q ∧
      (q : ℝ) ≤ c * (n : ℝ) ^ ((2 : ℝ) / 3) ∧
      M ⊆ completeEdgeFinset n ∧
      B ⊆ completeEdgeFinset n ∧
      Disjoint M B ∧
      (∀ v : Fin n, (edgeSetToGraph M).degree v ≤ ⌈δ * (n : ℝ) ^ ((1 : ℝ) / 3)⌉₊) ∧
      B.card = q * M.card ∧
      (∀ e ∈ completeEdgeFinset n \ (M ∪ B),
        ¬ IsDegStrategyMove n (δ * (n : ℝ) ^ ((1 : ℝ) / 3)) M B e) ∧
      M ∉ c4WinningFamily n ∧
      M ∈ partialMinDegFamily n β (δ * (n : ℝ) ^ ((1 : ℝ) / 3)) ∧
      (c * δ / 2) * (n : ℝ) ^ 2 < (B.card : ℝ) := by
  intro N
  have hcδ_pos : 0 < c * δ := mul_pos hc0 (by linarith)
  have hSqrtPos : 0 < Real.sqrt (c * δ) := Real.sqrt_pos.mpr hcδ_pos
  have hβ_lt1 : β < 1 := by linarith only [hβ1, hSqrtPos]
  let T : ℝ := max 10000 (max (2 * δ ^ 3) (max (1 / c ^ 2 + 1)
    (max (((5 * δ + 1) / c) ^ 3 + 1) ((2 * (c + δ + 2)) ^ 3 + 1))))
  let P₀ : ℕ := max N ⌈T⌉₊
  obtain ⟨P, hPge, hPprime⟩ := Nat.exists_infinite_primes P₀
  let _ : Fact P.Prime := ⟨hPprime⟩
  let _ : NeZero P := ⟨hPprime.ne_zero⟩
  have hPN : N ≤ P := le_trans (le_max_left _ _) hPge
  have hPT : T ≤ (P : ℝ) :=
    (Nat.le_ceil T).trans (Nat.cast_le.mpr (le_trans (le_max_right _ _) hPge))
  have hP10000 : (10000 : ℝ) ≤ (P : ℝ) := (le_max_left _ _).trans hPT
  have hP2δ3 : 2 * δ ^ 3 ≤ (P : ℝ) := ((le_max_left _ _).trans (le_max_right _ _)).trans hPT
  have hPc2 : 1 / c ^ 2 + 1 ≤ (P : ℝ) :=
    ((le_max_left _ _).trans (le_max_right _ _ |> le_trans (le_max_right _ _))).trans hPT
  have hPcδ1 : ((5 * δ + 1) / c) ^ 3 + 1 ≤ (P : ℝ) :=
    ((le_max_left _ _).trans (le_max_right _ _ |> le_trans (le_max_right _ _ |>
      le_trans (le_max_right _ _)))).trans hPT
  have hPcδ2 : (2 * (c + δ + 2)) ^ 3 + 1 ≤ (P : ℝ) :=
    ((le_max_right _ _).trans (le_max_right _ _ |> le_trans (le_max_right _ _ |>
      le_trans (le_max_right _ _)))).trans hPT
  let M₀ : ℝ := Real.sqrt (δ ^ 3 * (P : ℝ))
  have hM₀sq : M₀ ^ 2 = δ ^ 3 * (P : ℝ) := Real.sq_sqrt (by positivity)
  have hM₀100 : (100 : ℝ) ≤ M₀ := by
    have h100sq : (100 : ℝ) ^ 2 ≤ M₀ ^ 2 := by
      rw [hM₀sq]
      have hδ3 : (1 : ℝ) ≤ δ ^ 3 := one_le_pow₀ hδ.le
      nlinarith only [hδ3, hP10000]
    nlinarith only [h100sq, show (0 : ℝ) ≤ M₀ from Real.sqrt_nonneg _]
  let D₁ : ℕ := ⌊(3 : ℝ) / 4 * M₀⌋₊
  let D₂ : ℕ := ⌈(5 : ℝ) / 4 * M₀⌉₊
  let a : ℕ → ℝ := fun k ↦ δ * (((k + 1) * P : ℕ) : ℝ) ^ ((1 : ℝ) / 3)
  let f : ℕ → ℝ := fun k ↦ (k : ℝ) - a k
  have haNonneg : ∀ k : ℕ, 0 ≤ a k := fun k ↦ by dsimp [a]; positivity
  have haCube : ∀ k : ℕ, (a k) ^ 3 = M₀ ^ 2 * ((k : ℝ) + 1) := by
    intro k
    dsimp [a]
    rw [mul_pow, rpow_one_third_cube (Nat.cast_nonneg _), hM₀sq]
    push_cast
    ring
  have haStrictMono : StrictMono a := by
    intro i j hij
    have hlt : (a i) ^ 3 < (a j) ^ 3 := by
      rw [haCube i, haCube j]
      have hMpos : 0 < M₀ ^ 2 := by positivity
      have hijr : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
      nlinarith only [hMpos, hijr]
    exact (pow_lt_pow_iff_left₀ (haNonneg i) (haNonneg j) (by decide : 3 ≠ 0)).mp hlt
  have hD₁le : (D₁ : ℝ) ≤ (3 : ℝ) / 4 * M₀ := Nat.floor_le (by positivity)
  have hD₁gt : (3 : ℝ) / 4 * M₀ - 1 < (D₁ : ℝ) := by
    linarith [Nat.lt_floor_add_one ((3 : ℝ) / 4 * M₀)]
  have hD₂ge : (5 : ℝ) / 4 * M₀ ≤ (D₂ : ℝ) := Nat.le_ceil ((5 : ℝ) / 4 * M₀)
  have hD₂lt : (D₂ : ℝ) < (5 : ℝ) / 4 * M₀ + 1 := Nat.ceil_lt_add_one (by positivity)
  have hD₁ltD₂ : D₁ < D₂ := by
    have hr : (D₁ : ℝ) < (D₂ : ℝ) := by linarith only [hD₁le, hD₂ge, hM₀100]
    exact Nat.cast_lt.mp hr
  have hfD₁ : f D₁ < 0 := by
    have hCube : (D₁ : ℝ) ^ 3 < (a D₁) ^ 3 := by
      rw [haCube D₁]
      have hL : (D₁ : ℝ) ^ 3 ≤ ((27 : ℝ) / 64) * M₀ ^ 3 := by
        have h1 : (D₁ : ℝ) ^ 3 ≤ ((3 : ℝ) / 4 * M₀) ^ 3 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hD₁le 3
        linarith only [h1]
      have hR : ((3 : ℝ) / 4) * M₀ ^ 3 < M₀ ^ 2 * ((D₁ : ℝ) + 1) := by
        have hMpos : 0 < M₀ ^ 2 := by positivity
        nlinarith only [hMpos, hD₁gt]
      have hM3 : 0 < M₀ ^ 3 := by positivity
      linarith only [hL, hR, hM3]
    have hlt : (D₁ : ℝ) < a D₁ :=
      (pow_lt_pow_iff_left₀ (Nat.cast_nonneg _) (haNonneg D₁) (by decide : 3 ≠ 0)).mp hCube
    dsimp [f]; linarith only [hlt]
  have haD₂ : a D₂ < (11 : ℝ) / 10 * M₀ := by
    have hCube : (a D₂) ^ 3 < ((11 : ℝ) / 10 * M₀) ^ 3 := by
      rw [haCube D₂]
      have h1 : (D₂ : ℝ) + 1 < (13 : ℝ) / 10 * M₀ := by linarith only [hD₂lt, hM₀100]
      have hMpos : 0 < M₀ ^ 2 := by positivity
      have h2 : M₀ ^ 2 * ((D₂ : ℝ) + 1) < (13 : ℝ) / 10 * M₀ ^ 3 := by nlinarith only [hMpos, h1]
      have hM3 : 0 < M₀ ^ 3 := by positivity
      linarith only [h2, hM3]
    exact (pow_lt_pow_iff_left₀ (haNonneg D₂) (by positivity) (by decide : 3 ≠ 0)).mp hCube
  have hfD₂ : (1 : ℝ) ≤ f D₂ := by
    dsimp [f]; linarith only [hD₂ge, haD₂, hM₀100]
  classical
  have hEx : ∃ k : ℕ, D₁ ≤ k ∧ (1 : ℝ) / 5 ≤ f k := ⟨D₂, le_of_lt hD₁ltD₂, by linarith only [hfD₂]⟩
  let D : ℕ := Nat.find hEx
  have hDspec : D₁ ≤ D ∧ (1 : ℝ) / 5 ≤ f D := Nat.find_spec hEx
  have hDleD₂ : D ≤ D₂ := Nat.find_min' hEx ⟨le_of_lt hD₁ltD₂, by linarith only [hfD₂]⟩
  have hDgtD₁ : D₁ < D := by
    rcases Nat.eq_or_lt_of_le hDspec.1 with hEq | hLt
    · exfalso; rw [← hEq] at hDspec; linarith only [hfD₁, hDspec.2]
    · exact hLt
  have hDpos : 1 ≤ D := by omega
  let k := D - 1
  have hkEq : k + 1 = D := Nat.sub_add_cancel hDpos
  have hkGeD₁ : D₁ ≤ k := by omega
  have hfPrev : f k < (1 : ℝ) / 5 := by
    have hnot := Nat.find_min hEx (show k < D by omega)
    push Not at hnot
    exact hnot hkGeD₁
  have hakGt : (9 : ℝ) / 10 * M₀ < a k := by
    have hCube : ((9 : ℝ) / 10 * M₀) ^ 3 < (a k) ^ 3 := by
      rw [haCube k]
      have hk1 : (74 : ℝ) / 100 * M₀ < (k : ℝ) + 1 := by
        have hkr : (D₁ : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hkGeD₁
        linarith only [hkr, hD₁gt, hM₀100]
      have hMpos : 0 < M₀ ^ 2 := by positivity
      have h2 : (74 : ℝ) / 100 * M₀ ^ 3 < M₀ ^ 2 * ((k : ℝ) + 1) := by nlinarith only [hMpos, hk1]
      have hM3 : 0 < M₀ ^ 3 := by positivity
      linarith only [h2, hM3]
    exact (pow_lt_pow_iff_left₀ (by positivity) (haNonneg k) (by decide : 3 ≠ 0)).mp hCube
  have hak1Lt : a (k + 1) < (11 : ℝ) / 10 * M₀ := by
    rw [hkEq]
    exact (haStrictMono.le_iff_le.mpr hDleD₂).trans_lt haD₂
  have hakLt : a k < (11 : ℝ) / 10 * M₀ := (haStrictMono (Nat.lt_succ_self k)).trans hak1Lt
  have haDiffCube : (a (k + 1) - a k) * (a (k + 1) ^ 2 + a (k + 1) * a k + a k ^ 2) = M₀ ^ 2 := by
    rw [← cube_sub_cube, haCube (k + 1), haCube k]
    push_cast
    ring
  have hDenomLt : a (k + 1) ^ 2 + a (k + 1) * a k + a k ^ 2 < 4 * M₀ ^ 2 := by
    have h1 : a (k + 1) ^ 2 < ((11 : ℝ) / 10 * M₀) ^ 2 :=
      pow_lt_pow_left₀ hak1Lt (haNonneg _) (by decide : 2 ≠ 0)
    have h2 : a k ^ 2 < ((11 : ℝ) / 10 * M₀) ^ 2 :=
      pow_lt_pow_left₀ hakLt (haNonneg _) (by decide : 2 ≠ 0)
    have h3 : a (k + 1) * a k < ((11 : ℝ) / 10 * M₀) ^ 2 := by
      rw [sq]
      exact mul_lt_mul hak1Lt (le_of_lt hakLt) (by linarith only [hakGt, hM₀100]) (by positivity)
    have hB : 3 * ((11 / 10 : ℝ) * M₀) ^ 2 < 4 * M₀ ^ 2 := by
      have : 0 < M₀ ^ 2 := by positivity
      nlinarith only [this]
    linarith only [h1, h2, h3, hB]
  have haDiffGt : (1 : ℝ) / 4 < a (k + 1) - a k := by
    have hDiffPos : 0 < a (k + 1) - a k := sub_pos.mpr (haStrictMono (Nat.lt_succ_self k))
    nlinarith only [haDiffCube, hDenomLt, hDiffPos]
  have hfDlt : f D < 1 := by
    have hEq : f D - f k = 1 - (a (k + 1) - a k) := by
      dsimp [f]; rw [← hkEq]; push_cast; ring
    linarith only [hfPrev, haDiffGt, hEq]
  have hCeilEq : ⌈a D⌉₊ = D := by
    rw [Nat.ceil_eq_iff (by omega : D ≠ 0)]
    dsimp [f] at hDspec hfDlt
    refine ⟨?_, by linarith only [hDspec.2]⟩
    rw [Nat.cast_sub hDpos, Nat.cast_one]
    linarith only [hfDlt]
  have hD1leP : D + 1 ≤ P := by
    have hPsq : ((13 : ℝ) / 10 * M₀) ^ 2 < (P : ℝ) ^ 2 := by
      have hM2 : ((13 : ℝ) / 10) ^ 2 * M₀ ^ 2 = ((169 : ℝ) / 100) * (δ ^ 3 * (P : ℝ)) := by
        rw [hM₀sq]; ring
      have hPpos : (0 : ℝ) < (P : ℝ) := by positivity
      nlinarith only [hM2, hP2δ3, hPpos]
    have hLt : (13 : ℝ) / 10 * M₀ < (P : ℝ) :=
      (pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by decide : 2 ≠ 0)).mp hPsq
    have hDR : (D : ℝ) + 1 < (P : ℝ) := by
      have hD2 : (D : ℝ) ≤ (D₂ : ℝ) := Nat.cast_le.mpr hDleD₂
      linarith only [hD2, hD₂lt, hM₀100, hLt]
    exact le_of_lt (by exact_mod_cast hDR)
  let n : ℕ := (D + 1) * P
  have hnGeP : P ≤ n := Nat.le_mul_of_pos_left P (Nat.succ_pos D)
  have hNn : N ≤ n := le_trans hPN hnGeP
  have hnPos : (0 : ℝ) < (n : ℝ) := by
    have hnPosNat : 0 < n := Nat.mul_pos (Nat.succ_pos D) hPprime.pos
    exact_mod_cast hnPosNat
  have hCardEq : Fintype.card (Fin (D + 1) × ZMod P) = n := by
    rw [Fintype.card_prod, Fintype.card_fin, ZMod.card]
  let e : Fin (D + 1) × ZMod P ≃ Fin n := Fintype.equivFinOfCardEq hCardEq
  let G := primeFieldGraph (D + 1) P
  let M : Finset (Sym2 (Fin n)) := embedEdges G e
  have hMsub : M ⊆ completeEdgeFinset n := embedEdges_subset G e
  have hMfree : M ∉ c4WinningFamily n :=
    embedEdges_not_mem_c4 G e (primeFieldGraph_no_common2 hD1leP)
  have hDegEq : ∀ v : Fin n, (edgeSetToGraph M).degree v = D := by
    intro v
    obtain ⟨u, rfl⟩ := e.surjective v
    rw [embedEdges_degree, primeFieldGraph_degree hD1leP u]
    omega
  have hDegLe : ∀ v : Fin n, (edgeSetToGraph M).degree v ≤ ⌈δ * (n : ℝ) ^ ((1 : ℝ) / 3)⌉₊ := by
    intro v
    rw [hDegEq v, show δ * (n : ℝ) ^ ((1 : ℝ) / 3) = a D by rfl, hCeilEq]
  have hMcardNat : 2 * M.card = n * D := by
    rw [embedEdges_twice_card G e]
    calc ∑ u : Fin (D + 1) × ZMod P, G.degree u
        = ∑ _u : Fin (D + 1) × ZMod P, D := by
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            rw [primeFieldGraph_degree hD1leP u]; omega
      _ = n * D := by rw [Finset.sum_const, Finset.card_univ, hCardEq, smul_eq_mul]
  have hMcardReal : (M.card : ℝ) = (n : ℝ) * (D : ℝ) / 2 := by
    have hR : (2 : ℝ) * (M.card : ℝ) = (n : ℝ) * (D : ℝ) := by exact_mod_cast hMcardNat
    linarith only [hR]
  let q : ℕ := ⌊c * (n : ℝ) ^ ((2 : ℝ) / 3)⌋₊
  have hqLe : (q : ℝ) ≤ c * (n : ℝ) ^ ((2 : ℝ) / 3) := Nat.floor_le (by positivity)
  have hqGt : c * (n : ℝ) ^ ((2 : ℝ) / 3) - 1 < (q : ℝ) := by
    linarith [Nat.lt_floor_add_one (c * (n : ℝ) ^ ((2 : ℝ) / 3))]
  have hq1 : 1 ≤ q := by
    rw [Nat.le_floor_iff (by positivity), Nat.cast_one]
    have hnGePR : (P : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hnGeP
    have hCube : (1 : ℝ) ≤ c ^ 3 * (n : ℝ) ^ 2 := by
      have hcLt1 : c < 1 := by nlinarith only [hcδ, hδ]
      have hP2 : 1 / c ^ 4 ≤ (P : ℝ) ^ 2 := by
        have h1 : 1 / c ^ 2 ≤ (P : ℝ) := by linarith only [hPc2]
        have h2 := pow_le_pow_left₀ (by positivity) h1 2
        simpa [div_pow, ← pow_mul] using h2
      have hn2 : 1 / c ^ 4 ≤ (n : ℝ) ^ 2 := hP2.trans (pow_le_pow_left₀ (by positivity) hnGePR 2)
      have hMul : c ^ 3 * (1 / c ^ 4) ≤ c ^ 3 * (n : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left hn2 (by positivity)
      have hId : c ^ 3 * (1 / c ^ 4) = 1 / c := by field_simp [hc0.ne']
      have h1c : 1 < 1 / c := (one_lt_div hc0).mpr hcLt1
      linarith only [hMul, hId, h1c]
    have hSq : (1 : ℝ) / c ≤ (n : ℝ) ^ ((2 : ℝ) / 3) := by
      rw [rpow_two_thirds_eq_sq (le_of_lt hnPos)]
      have hCube13 : ((1 / c) ^ 3 : ℝ) ≤ ((n : ℝ) ^ ((1 : ℝ) / 3)) ^ 6 := by
        have h1 := pow_le_pow_left₀ (by positivity)
          (show (1 / c ^ 3 : ℝ) ≤ (n : ℝ) ^ 2 by
            have : (1 / c ^ 3) * c ^ 3 ≤ (n : ℝ) ^ 2 * c ^ 3 := by
              rw [div_mul_cancel₀ _ (pow_ne_zero 3 hc0.ne')]; linarith only [hCube]
            exact le_of_mul_le_mul_right this (by positivity)) 1
        have h2 : (((n : ℝ) ^ ((1 : ℝ) / 3)) ^ 3) ^ 2 = ((n : ℝ) ^ ((1 : ℝ) / 3)) ^ 6 := by ring
        rw [rpow_one_third_cube (le_of_lt hnPos)] at h2
        calc ((1 / c) ^ 3 : ℝ) = 1 / c ^ 3 := by ring
          _ ≤ (n : ℝ) ^ 2 := by simpa using h1
          _ = ((n : ℝ) ^ ((1 : ℝ) / 3)) ^ 6 := h2
      have hPow23 : (1 / c) ^ 3 ≤ (((n : ℝ) ^ ((1 : ℝ) / 3)) ^ 2) ^ 3 := by
        calc (1 / c) ^ 3 ≤ ((n : ℝ) ^ ((1 : ℝ) / 3)) ^ 6 := hCube13
          _ = (((n : ℝ) ^ ((1 : ℝ) / 3)) ^ 2) ^ 3 := by ring
      exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3 ≠ 0)).mp hPow23
    calc (1 : ℝ) = c * (1 / c) := (mul_div_cancel₀ 1 hc0.ne').symm
      _ ≤ c * (n : ℝ) ^ ((2 : ℝ) / 3) := mul_le_mul_of_nonneg_left hSq (le_of_lt hc0)
  have hn13_1 : (5 * δ + 1) / c < (n : ℝ) ^ ((1 : ℝ) / 3) := by
    rw [lt_rpow_one_third_iff (le_of_lt hnPos) (by positivity)]
    have hnGePR : (P : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hnGeP
    linarith only [hPcδ1, hnGePR]
  have hn13_2 : 2 * (c + δ + 2) < (n : ℝ) ^ ((1 : ℝ) / 3) := by
    rw [lt_rpow_one_third_iff (le_of_lt hnPos) (by positivity)]
    have hnGePR : (P : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hnGeP
    linarith only [hPcδ2, hnGePR]
  let r₁ := (n : ℝ) ^ ((1 : ℝ) / 3)
  have hr₁pos : 0 < r₁ := Real.rpow_pos_of_pos hnPos _
  have hr₁sq : r₁ ^ 2 = (n : ℝ) ^ ((2 : ℝ) / 3) := (rpow_two_thirds_eq_sq (le_of_lt hnPos)).symm
  have hr₁cube : r₁ ^ 3 = (n : ℝ) := rpow_one_third_cube (le_of_lt hnPos)
  have h1r₁ : 1 ≤ r₁ := by
    have : 1 < 2 * (c + δ + 2) := by linarith only [hc0, hδ]
    linarith only [this, hn13_2]
  have hQMgt : (c * δ / 2) * (n : ℝ) ^ 2 < ((q * M.card : ℕ) : ℝ) := by
    have hDLb : δ * r₁ + 1 / 5 ≤ (D : ℝ) := by
      dsimp [f] at hDspec
      linarith only [hDspec.2]
    have hQLb : c * r₁ ^ 2 - 1 < (q : ℝ) := by rwa [hr₁sq]
    have hQpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq1
    have hMul : (c * r₁ ^ 2 - 1) * (r₁ ^ 3 * (δ * r₁ + 1 / 5) / 2) <
        (q : ℝ) * ((n : ℝ) * (D : ℝ) / 2) := by
      have h2 : (q : ℝ) * (r₁ ^ 3 * (δ * r₁ + 1 / 5) / 2) ≤ (q : ℝ) * ((n : ℝ) * (D : ℝ) / 2) := by
        rw [hr₁cube]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hDLb (le_of_lt hnPos)) (by norm_num)) (le_of_lt hQpos)
      have hStrict : (c * r₁ ^ 2 - 1) * (r₁ ^ 3 * (δ * r₁ + 1 / 5) / 2) <
          (q : ℝ) * (r₁ ^ 3 * (δ * r₁ + 1 / 5) / 2) := by
        rw [hr₁cube]
        exact mul_lt_mul_of_pos_right hQLb (by positivity)
      exact lt_of_lt_of_le hStrict h2
    have hDiff : 0 < (c * r₁ ^ 2 - 1) * (r₁ ^ 3 * (δ * r₁ + 1 / 5) / 2) -
        (c * δ / 2) * (r₁ ^ 3) ^ 2 := by
      have hId : (c * r₁ ^ 2 - 1) * (r₁ ^ 3 * (δ * r₁ + 1 / 5) / 2) -
          (c * δ / 2) * (r₁ ^ 3) ^ 2 =
          r₁ ^ 3 * (r₁ * (c / 10 * r₁ - δ / 2) - 1 / 10) := by ring
      rw [hId]
      have hIn1 : δ / 2 + 1 / 10 < c / 10 * r₁ := by
        have hMulc := mul_lt_mul_of_pos_left hn13_1 hc0
        rw [mul_div_cancel₀ _ hc0.ne'] at hMulc
        linarith only [hMulc]
      have hIn2 : 1 / 10 < r₁ * (c / 10 * r₁ - δ / 2) := by
        have h2a : 1 / 10 < c / 10 * r₁ - δ / 2 := by linarith only [hIn1]
        have h2b := mul_le_mul_of_nonneg_right h1r₁
          (le_of_lt (by positivity : 0 < c / 10 * r₁ - δ / 2))
        linarith only [h2a, h2b]
      exact mul_pos (pow_pos hr₁pos 3) (by linarith only [hIn2])
    have hCast : ((q * M.card : ℕ) : ℝ) = (q : ℝ) * ((n : ℝ) * (D : ℝ) / 2) := by
      rw [Nat.cast_mul, hMcardReal]
    rw [hCast]
    calc (c * δ / 2) * (n : ℝ) ^ 2
        = (c * δ / 2) * (r₁ ^ 3) ^ 2 := by rw [hr₁cube]
      _ < (c * r₁ ^ 2 - 1) * (r₁ ^ 3 * (δ * r₁ + 1 / 5) / 2) := by linarith only [hDiff]
      _ < (q : ℝ) * ((n : ℝ) * (D : ℝ) / 2) := hMul
  have hQ1Mlt : (q + 1) * M.card < n.choose 2 := by
    have hRealLt : (((q + 1) * M.card : ℕ) : ℝ) < ((n.choose 2 : ℕ) : ℝ) := by
      have hDlt : (D : ℝ) < δ * r₁ + 1 := by
        dsimp [f] at hfDlt
        linarith only [hfDlt]
      have hLHS : (((q + 1) * M.card : ℕ) : ℝ) ≤
          (c * r₁ ^ 2 + 1) * (r₁ ^ 3 * (δ * r₁ + 1) / 2) := by
        rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, hMcardReal, hr₁sq, hr₁cube]
        exact mul_le_mul (by linarith only [hqLe])
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_of_lt hDlt) (by positivity))
            (by norm_num)) (by positivity) (by positivity)
      have hn1 : 1 ≤ n := Nat.mul_pos (Nat.succ_pos D) hPprime.pos
      have hChoose : ((n.choose 2 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
        have hnat : 2 * n.choose 2 = n * (n - 1) := by
          rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd]
        have hsub : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) hn1
        have hreal : (2 : ℝ) * (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
          rw [← hsub]; exact_mod_cast hnat
        linarith only [hreal]
      have hGap : 0 < (r₁ ^ 3 * (r₁ ^ 3 - 1) / 2) -
          (c * r₁ ^ 2 + 1) * (r₁ ^ 3 * (δ * r₁ + 1) / 2) := by
        have hId : (r₁ ^ 3 * (r₁ ^ 3 - 1) / 2) -
            (c * r₁ ^ 2 + 1) * (r₁ ^ 3 * (δ * r₁ + 1) / 2) =
            r₁ ^ 3 * (((1 - c * δ) * r₁ - (c + δ + 2)) * r₁ ^ 2 +
              δ * r₁ * (r₁ - 1) + 2 * (r₁ ^ 2 - 1)) / 2 := by ring
        rw [hId]
        have hPosCoef : 0 < (1 - c * δ) * r₁ - (c + δ + 2) := by
          have h1 : (84 : ℝ) / 100 < 1 - c * δ := by linarith only [hcδ]
          have h2 : c + δ + 2 < (84 : ℝ) / 100 * (2 * (c + δ + 2)) := by
            linarith only [hc0, hδ]
          have h3 : (84 : ℝ) / 100 * (2 * (c + δ + 2)) < (1 - c * δ) * r₁ :=
            mul_lt_mul h1 (le_of_lt hn13_2) (by positivity) (by positivity)
          linarith only [h2, h3]
        have hR1 : 0 ≤ r₁ - 1 := sub_nonneg.mpr h1r₁
        have hSq1 : 0 ≤ r₁ ^ 2 - 1 := by nlinarith only [h1r₁]
        positivity
      rw [hChoose, ← hr₁cube]
      linarith only [hLHS, hGap]
    exact_mod_cast hRealLt
  have hSdiffCard : q * M.card ≤ (completeEdgeFinset n \ M).card := by
    have hQ1le : q * M.card + M.card ≤ n.choose 2 := by
      have hMul : (q + 1) * M.card = q * M.card + M.card := by ring
      omega
    rw [Finset.card_sdiff_of_subset hMsub, card_completeEdgeFinset]
    omega
  obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq hSdiffCard
  have hBcomp : B ⊆ completeEdgeFinset n := hBsub.trans Finset.sdiff_subset
  have hDisj : Disjoint M B := by
    rw [Finset.disjoint_left]
    intro x hxM hxB
    exact (Finset.mem_sdiff.mp (hBsub hxB)).2 hxM
  have hStop : ∀ e' ∈ completeEdgeFinset n \ (M ∪ B),
      ¬ IsDegStrategyMove n (δ * (n : ℝ) ^ ((1 : ℝ) / 3)) M B e' := by
    intro e' _ heMove
    rcases (isDegStrategyMove_iff.mp heMove) with ⟨_, hDegEnd⟩
    induction e' using Sym2.ind with
    | _ u v =>
      have hu := hDegEnd u (Sym2.mem_mk_left u v)
      rw [hDegEq u] at hu
      dsimp [f] at hDspec
      linarith only [hu, hDspec.2]
  have hPMD : M ∈ partialMinDegFamily n β (δ * (n : ℝ) ^ ((1 : ℝ) / 3)) := by
    refine mem_partialMinDegFamily.mpr ⟨Finset.univ, ?_, fun x _ ↦ ?_⟩
    · rw [Finset.card_univ, Fintype.card_fin]
      exact mul_le_of_le_one_left (Nat.cast_nonneg n) (le_of_lt hβ_lt1)
    · rw [hDegEq x]
      dsimp [f] at hDspec
      linarith only [hDspec.2]
  refine ⟨n, q, M, B, hNn, hq1, hqLe, hMsub, hBcomp, hDisj, hDegLe, hBcard, hStop, hMfree,
    hPMD, ?_⟩
  rw [hBcard]
  exact hQMgt

end Papers.arxiv_2405_04462
