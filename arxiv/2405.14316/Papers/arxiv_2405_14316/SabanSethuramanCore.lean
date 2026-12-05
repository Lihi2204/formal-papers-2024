module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ioannis Caragiannis, Sebastian
   Homrighausen, "Estimating the Expected Social Welfare and Cost of Random Serial
   Dictatorship", arXiv:2405.14316, https://arxiv.org/abs/2405.14316. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_14316.Section3BitPacking
public import CslibFrontier.Computability.Complexity.Problems.Permanent.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Saban–Sethuraman (2015) Core: Finite Differences, Line Graph, and Strict RSD Gadget

This module provides the combinatorial foundations for our unconditional `#P`-hardness reduction
from `ZeroOnePermanent` to exact Random Serial Dictatorship (`rsdLotteryEntry`), implementing
the reduction of Saban and Sethuraman (2015) cited in Section 3 of Caragiannis and Homrighausen
(arXiv:2405.14316, `main.tex:222-227`):

1. **Exact forward differences** (`finDiff`, `finDiff_factorial_poly_recovery`) recovering the
   leading coefficient of a factorial-weighted sum `∑ r ≤ D, a r * (r + M₀ + j)!` via pure
   natural-number arithmetic.
2. **Line graph reduction** (`lineGraphVerts`, `lineGraphEdges`, `cardIndepSets`,
   `cardIndepSets_lineGraph_eq_zeroOnePermanent`) showing `#IS_n(L(G)) = ZeroOnePermanent A`
   with maximum degree bounded by `2 * (n - 1)`.
3. **Strict RSD gadget** (`padOwners`, `completeRow`, `isRsdProfileTable`) encoding `#IS_k(G)`
   into an `(A_cnt + M₀ + M)`-agent strict RSD instance whose active-agent preference prefixes
   up to `o*` are independent of the dummy-agent parameter `M`.
-/

public section

namespace Papers.arxiv_2405_14316

open Cslib.Complexity Cslib.GameTheory.RandomAssignment Finset

/-! ### Part 1: Exact Forward Differences on Rising Factorials -/

/-- Rising factorial `∏ t ∈ range r, (x + c + t)` as an integer. -/
def risingProd (c r x : ℕ) : ℤ :=
  ∏ t ∈ Finset.range r, ((x + c + t : ℕ) : ℤ)

/-- `D`-th forward difference of `g : ℕ → ℤ` evaluated at `x`. -/
def finDiff : ℕ → (ℕ → ℤ) → ℕ → ℤ
  | 0, g, x => g x
  | D + 1, g, x => finDiff D g (x + 1) - finDiff D g x

private lemma finDiff_succ_shift (D : ℕ) (g : ℕ → ℤ) (x : ℕ) :
    finDiff (D + 1) g x = finDiff D (fun y ↦ g (y + 1) - g y) x := by
  induction D generalizing x with
  | zero => rfl
  | succ D ih =>
    change finDiff (D + 1) g (x + 1) - finDiff (D + 1) g x =
      finDiff D (fun y ↦ g (y + 1) - g y) (x + 1) - finDiff D (fun y ↦ g (y + 1) - g y) x
    rw [ih (x + 1), ih x]

private lemma finDiff_zero_fun (D x : ℕ) : finDiff D (fun _ ↦ 0) x = 0 := by
  induction D generalizing x with
  | zero => rfl
  | succ D ih => simp [finDiff, ih]

private lemma finDiff_const_mul (D : ℕ) (a : ℤ) (g : ℕ → ℤ) (x : ℕ) :
    finDiff D (fun y ↦ a * g y) x = a * finDiff D g x := by
  induction D generalizing x with
  | zero => rfl
  | succ D ih =>
    simp only [finDiff, ih]
    ring

private lemma finDiff_add (D : ℕ) (g h : ℕ → ℤ) (x : ℕ) :
    finDiff D (fun y ↦ g y + h y) x = finDiff D g x + finDiff D h x := by
  induction D generalizing x with
  | zero => rfl
  | succ D ih =>
    simp only [finDiff, ih]
    ring

private lemma finDiff_sum {ι : Type*} (s : Finset ι) (D : ℕ) (f : ι → ℕ → ℤ) (x : ℕ) :
    finDiff D (fun y ↦ ∑ r ∈ s, f r y) x = ∑ r ∈ s, finDiff D (f r) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using finDiff_zero_fun D x
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [finDiff_add, ih]

private lemma risingProd_diff (c r x : ℕ) :
    risingProd c (r + 1) (x + 1) - risingProd c (r + 1) x =
      ((r + 1 : ℕ) : ℤ) * risingProd (c + 1) r x := by
  have h1 : risingProd c (r + 1) x =
      ((x + c : ℕ) : ℤ) * risingProd (c + 1) r x := by
    unfold risingProd
    rw [Finset.prod_range_succ']
    simp only [add_zero, mul_comm ((x + c : ℕ) : ℤ)]
    congr 1
    refine Finset.prod_congr rfl fun t _ ↦ ?_
    push_cast
    ring
  have h2 : risingProd c (r + 1) (x + 1) =
      risingProd (c + 1) r x * ((x + c + r + 1 : ℕ) : ℤ) := by
    unfold risingProd
    rw [Finset.prod_range_succ]
    congr 1
    · refine Finset.prod_congr rfl fun t _ ↦ ?_
      push_cast
      ring
    · push_cast
      ring
  rw [h1, h2]
  push_cast
  ring

private lemma finDiff_risingProd_of_lt {D c r : ℕ} (hr : r < D) (x : ℕ) :
    finDiff D (risingProd c r) x = 0 := by
  induction D generalizing c r x with
  | zero => omega
  | succ D ih =>
    rw [finDiff_succ_shift]
    cases r with
    | zero =>
      have h0 : (fun y ↦ risingProd c 0 (y + 1) - risingProd c 0 y) = fun _ ↦ 0 := by
        funext y; simp [risingProd]
      rw [h0, finDiff_zero_fun]
    | succ r =>
      have hdiff : (fun y ↦ risingProd c (r + 1) (y + 1) - risingProd c (r + 1) y) =
          fun y ↦ ((r + 1 : ℕ) : ℤ) * risingProd (c + 1) r y := by
        funext y; exact risingProd_diff c r y
      rw [hdiff, finDiff_const_mul, ih (by omega), mul_zero]

private lemma finDiff_risingProd_eq (D c x : ℕ) :
    finDiff D (risingProd c D) x = (Nat.factorial D : ℤ) := by
  induction D generalizing c x with
  | zero => simp [finDiff, risingProd]
  | succ D ih =>
    rw [finDiff_succ_shift]
    have hdiff : (fun y ↦ risingProd c (D + 1) (y + 1) - risingProd c (D + 1) y) =
        fun y ↦ ((D + 1 : ℕ) : ℤ) * risingProd (c + 1) D y := by
      funext y; exact risingProd_diff c D y
    rw [hdiff, finDiff_const_mul, ih, Nat.factorial_succ]
    push_cast
    ring

private lemma finDiff_eq_binom_sum (D : ℕ) (g : ℕ → ℤ) (x : ℕ) :
    finDiff D g x =
      ∑ j ∈ Finset.range (D + 1), (-1 : ℤ) ^ (D - j) * (D.choose j : ℤ) * g (x + j) := by
  induction D generalizing x with
  | zero => simp [finDiff]
  | succ D ih =>
    rw [finDiff, ih (x + 1), ih x]
    have h1 : ∑ j ∈ Finset.range (D + 1),
          (-1 : ℤ) ^ (D - j) * (D.choose j : ℤ) * g (x + 1 + j) =
        ∑ k ∈ Finset.range (D + 1),
          (-1 : ℤ) ^ (D + 1 - (k + 1)) * (D.choose k : ℤ) * g (x + (k + 1)) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have : x + 1 + k = x + (k + 1) := by omega
      rw [Nat.succ_sub_succ, this]
    rw [h1]
    have h2 : ∑ j ∈ Finset.range (D + 2),
          (-1 : ℤ) ^ (D + 1 - j) * ((D + 1).choose j : ℤ) * g (x + j) =
        (-1 : ℤ) ^ (D + 1) * g x +
          (∑ k ∈ Finset.range D,
            (-1 : ℤ) ^ (D - k) * ((D.choose k : ℤ) + (D.choose (k + 1) : ℤ)) * g (x + (k + 1))) +
          g (x + (D + 1)) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, add_zero]
      rw [Finset.sum_range_succ]
      simp only [Nat.succ_sub_succ, Nat.sub_self, pow_zero, one_mul, Nat.choose_self, Nat.cast_one]
      have hmid : ∑ k ∈ Finset.range D,
            (-1 : ℤ) ^ (D - k) * ((D + 1).choose (k + 1) : ℤ) * g (x + (k + 1)) =
          ∑ k ∈ Finset.range D,
            (-1 : ℤ) ^ (D - k) * ((D.choose k : ℤ) + (D.choose (k + 1) : ℤ)) *
              g (x + (k + 1)) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Nat.choose_succ_succ, Nat.cast_add]
      rw [hmid]
      ring
    rw [h2]
    have hl : ∑ k ∈ Finset.range (D + 1),
          (-1 : ℤ) ^ (D + 1 - (k + 1)) * (D.choose k : ℤ) * g (x + (k + 1)) =
        (∑ k ∈ Finset.range D,
          (-1 : ℤ) ^ (D - k) * (D.choose k : ℤ) * g (x + (k + 1))) + g (x + (D + 1)) := by
      rw [Finset.sum_range_succ]
      simp only [Nat.succ_sub_succ, Nat.sub_self, pow_zero, one_mul, Nat.choose_self, Nat.cast_one]
    have hr : ∑ j ∈ Finset.range (D + 1),
          (-1 : ℤ) ^ (D - j) * (D.choose j : ℤ) * g (x + j) =
        (-1 : ℤ) ^ D * g x +
          ∑ k ∈ Finset.range D,
            (-1 : ℤ) ^ (D - (k + 1)) * (D.choose (k + 1) : ℤ) * g (x + (k + 1)) := by
      rw [Finset.sum_range_succ']
      simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, add_zero]
      ring
    rw [hl, hr]
    have hsplit : ∑ k ∈ Finset.range D,
          (-1 : ℤ) ^ (D - k) * ((D.choose k : ℤ) + (D.choose (k + 1) : ℤ)) * g (x + (k + 1)) =
        (∑ k ∈ Finset.range D, (-1 : ℤ) ^ (D - k) * (D.choose k : ℤ) * g (x + (k + 1))) +
        ∑ k ∈ Finset.range D, (-1 : ℤ) ^ (D - k) * (D.choose (k + 1) : ℤ) * g (x + (k + 1)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hsplit]
    have hneg : ∑ k ∈ Finset.range D,
          (-1 : ℤ) ^ (D - k) * (D.choose (k + 1) : ℤ) * g (x + (k + 1)) =
        -(∑ k ∈ Finset.range D,
          (-1 : ℤ) ^ (D - (k + 1)) * (D.choose (k + 1) : ℤ) * g (x + (k + 1))) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_lt : k < D := Finset.mem_range.mp hk
      have hexp : D - k = (D - (k + 1)) + 1 := by omega
      rw [hexp, pow_succ]
      ring
    rw [hneg, pow_succ]
    ring

private lemma factorial_add_eq_mul_risingProd (m r : ℕ) :
    Nat.factorial (m + r) = Nat.factorial m * ∏ t ∈ Finset.range r, (m + 1 + t) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [← add_assoc, Nat.factorial_succ, ih, Finset.prod_range_succ]
    ring

/-- Pure natural-number recovery of the leading coefficient `a D` from the `D + 1` evaluations
`L j = ∑ r ∈ range (D + 1), a r * (r + M₀ + j)!` for `j = 0, …, D`. -/
theorem finDiff_factorial_poly_recovery (D M₀ : ℕ) (a L : ℕ → ℕ)
    (hL : ∀ j ≤ D, L j = ∑ r ∈ Finset.range (D + 1), a r * Nat.factorial (r + M₀ + j)) :
    (∑ j ∈ (Finset.range (D + 1)).filter (fun j ↦ (D - j) % 2 = 0),
        D.choose j * (L j / Nat.factorial (M₀ + j))) -
      (∑ j ∈ (Finset.range (D + 1)).filter (fun j ↦ (D - j) % 2 = 1),
        D.choose j * (L j / Nat.factorial (M₀ + j))) =
      Nat.factorial D * a D := by
  let f : ℕ → ℕ := fun j ↦ L j / Nat.factorial (M₀ + j)
  have hf : ∀ j ≤ D,
      (f j : ℤ) = ∑ r ∈ Finset.range (D + 1), (a r : ℤ) * risingProd (M₀ + 1) r j := by
    intro j hj
    have hdiv : L j =
        (∑ r ∈ Finset.range (D + 1), a r * ∏ t ∈ Finset.range r, (M₀ + j + 1 + t)) *
          Nat.factorial (M₀ + j) := by
      rw [hL j hj, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      have heq : r + M₀ + j = (M₀ + j) + r := by omega
      rw [heq, factorial_add_eq_mul_risingProd]
      ring
    have hfj : f j = ∑ r ∈ Finset.range (D + 1), a r * ∏ t ∈ Finset.range r, (M₀ + j + 1 + t) := by
      dsimp only [f]
      rw [hdiv, Nat.mul_div_cancel _ (Nat.factorial_pos _)]
    rw [hfj]
    push_cast
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    congr 1
    unfold risingProd
    refine Finset.prod_congr rfl fun t _ ↦ ?_
    push_cast
    ring
  let g : ℕ → ℤ := fun j ↦ ∑ r ∈ Finset.range (D + 1), (a r : ℤ) * risingProd (M₀ + 1) r j
  have hfd_g : finDiff D g 0 = (Nat.factorial D : ℤ) * (a D : ℤ) := by
    dsimp only [g]
    rw [finDiff_sum, Finset.sum_eq_single D]
    · rw [finDiff_const_mul, finDiff_risingProd_eq]
      ring
    · intro r hr hne
      have hr_lt : r < D := by
        have := Finset.mem_range.mp hr
        omega
      rw [finDiff_const_mul, finDiff_risingProd_of_lt hr_lt, mul_zero]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self D)) h
  have hfd_binom : finDiff D g 0 =
      ∑ j ∈ Finset.range (D + 1), (-1 : ℤ) ^ (D - j) * (D.choose j : ℤ) * (f j : ℤ) := by
    rw [finDiff_eq_binom_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [zero_add]
    dsimp only [g]
    rw [← hf j hj_le]
  let S_pos := ∑ j ∈ (Finset.range (D + 1)).filter (fun j ↦ (D - j) % 2 = 0),
    D.choose j * f j
  let S_neg := ∑ j ∈ (Finset.range (D + 1)).filter (fun j ↦ (D - j) % 2 = 1),
    D.choose j * f j
  have hsplit_int : (S_pos : ℤ) - (S_neg : ℤ) =
      ∑ j ∈ Finset.range (D + 1), (-1 : ℤ) ^ (D - j) * (D.choose j : ℤ) * (f j : ℤ) := by
    have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.range (D + 1))
      (fun j ↦ (D - j) % 2 = 0)
      (fun j ↦ (-1 : ℤ) ^ (D - j) * (D.choose j : ℤ) * (f j : ℤ))).symm
    rw [hpart]
    have hnot_eq : (Finset.range (D + 1)).filter (fun j ↦ ¬(D - j) % 2 = 0) =
        (Finset.range (D + 1)).filter (fun j ↦ (D - j) % 2 = 1) := by
      ext j
      simp only [Finset.mem_filter]
      constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
    rw [hnot_eq]
    have hpos : ∑ j ∈ (Finset.range (D + 1)).filter (fun j ↦ (D - j) % 2 = 0),
          (-1 : ℤ) ^ (D - j) * (D.choose j : ℤ) * (f j : ℤ) = (S_pos : ℤ) := by
      dsimp only [S_pos]
      push_cast
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hev : Even (D - j) := Nat.even_iff.mpr (Finset.mem_filter.mp hj).2
      rw [hev.neg_one_pow, one_mul]
    have hneg : ∑ j ∈ (Finset.range (D + 1)).filter (fun j ↦ (D - j) % 2 = 1),
          (-1 : ℤ) ^ (D - j) * (D.choose j : ℤ) * (f j : ℤ) = -(S_neg : ℤ) := by
      dsimp only [S_neg]
      push_cast
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hodd : Odd (D - j) := Nat.odd_iff.mpr (Finset.mem_filter.mp hj).2
      rw [hodd.neg_one_pow]
      ring
    rw [hpos, hneg]
    ring
  have hint : (S_pos : ℤ) - (S_neg : ℤ) = ((Nat.factorial D * a D : ℕ) : ℤ) := by
    rw [hsplit_int, ← hfd_binom, hfd_g]
    push_cast
    rfl
  change S_pos - S_neg = Nat.factorial D * a D
  omega

/-! ### Part 2: Line Graph Reduction `#BPM → #IS_n(L(G))` -/

/-- Vertex list of the line graph of the bipartite graph encoded by `A : List (List Bool)`:
all pairs `(r, c) ∈ Fin n × Fin n` with `A[r][c] = true`. -/
@[expose] def lineGraphVerts (A : List (List Bool)) : List (ℕ × ℕ) :=
  (List.range A.length).flatMap fun r ↦
    ((List.range A.length).filter fun c ↦ (A.getD r []).getD c false).map fun c ↦ (r, c)

/-- Edge list of the line graph on vertex list `V : List (ℕ × ℕ)`: pairs `(u, v)` with `u < v`
sharing either row (`V[u].1 = V[v].1`) or column (`V[u].2 = V[v].2`). -/
@[expose] def lineGraphEdges (V : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (List.range V.length).flatMap fun u ↦
    ((List.range V.length).filter fun v ↦
      decide (u < v) &&
        ((V.getD u (0, 0)).1 == (V.getD v (0, 0)).1 ||
         (V.getD u (0, 0)).2 == (V.getD v (0, 0)).2)).map fun v ↦ (u, v)

/-- Degree of vertex `v` in an undirected edge list `E`. -/
@[expose] def vertexDeg (E : List (ℕ × ℕ)) (v : ℕ) : ℕ :=
  (E.filter fun e ↦ e.1 == v || e.2 == v).length

/-- Predicate asserting that `S : Finset (Fin m)` is an independent set of `(Fin m, E)`. -/
@[expose] def IsIndepSet (m : ℕ) (E : List (ℕ × ℕ)) (S : Finset (Fin m)) : Prop :=
  ∀ e ∈ E, ¬(∃ hu : e.1 < m, ∃ hv : e.2 < m, ⟨e.1, hu⟩ ∈ S ∧ ⟨e.2, hv⟩ ∈ S)

/-- Number of independent sets of size `k` in `(Fin m, E)`. -/
@[expose] noncomputable def cardIndepSets (m : ℕ) (E : List (ℕ × ℕ)) (k : ℕ) : ℕ :=
  (@Finset.filter (Finset (Fin m)) (fun S ↦ S.card = k ∧ IsIndepSet m E S)
    (Classical.decPred _) Finset.univ).card

lemma cardIndepSets_eq_card_filter (m : ℕ) (E : List (ℕ × ℕ)) (k : ℕ)
    [DecidablePred fun S : Finset (Fin m) ↦ S.card = k ∧ IsIndepSet m E S] :
    cardIndepSets m E k =
      (Finset.univ.filter fun S : Finset (Fin m) ↦ S.card = k ∧ IsIndepSet m E S).card := by
  unfold cardIndepSets
  congr 1
  exact Finset.filter_congr_decidable _ _ _

/-- Structural validity of a simple graph edge list `E` on `m` vertices with max degree `≤ d`. -/
structure ValidGraph (m : ℕ) (E : List (ℕ × ℕ)) (d : ℕ) : Prop where
  nodup : E.Nodup
  bounds : ∀ e ∈ E, e.1 < e.2 ∧ e.2 < m
  deg_le : ∀ v < m, vertexDeg E v ≤ d

lemma mem_lineGraphVerts_iff (A : List (List Bool)) (p : ℕ × ℕ) :
    p ∈ lineGraphVerts A ↔
      p.1 < A.length ∧ p.2 < A.length ∧ (A.getD p.1 []).getD p.2 false = true := by
  simp only [lineGraphVerts, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨r, hr, c, ⟨hc, htrue⟩, rfl⟩
    exact ⟨hr, hc, htrue⟩
  · rintro ⟨hr, hc, htrue⟩
    exact ⟨p.1, hr, p.2, ⟨hc, htrue⟩, rfl⟩

lemma lineGraphVerts_nodup (A : List (List Bool)) : (lineGraphVerts A).Nodup := by
  unfold lineGraphVerts
  rw [List.nodup_flatMap]
  refine ⟨fun r _ ↦ ?_, ?_⟩
  · exact (List.nodup_range.filter _).map fun c₁ c₂ h ↦ (Prod.mk.inj h).2
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj hij x hxi hxj
    simp only [List.getElem_range, List.mem_map, List.mem_filter, List.mem_range] at hxi hxj
    rcases hxi with ⟨c₁, _, rfl⟩
    rcases hxj with ⟨c₂, _, hEq⟩
    have := (Prod.mk.inj hEq).1
    omega

lemma mem_lineGraphEdges_iff (V : List (ℕ × ℕ)) (e : ℕ × ℕ) :
    e ∈ lineGraphEdges V ↔
      e.1 < e.2 ∧ e.2 < V.length ∧
        ((V.getD e.1 (0, 0)).1 = (V.getD e.2 (0, 0)).1 ∨
         (V.getD e.1 (0, 0)).2 = (V.getD e.2 (0, 0)).2) := by
  simp only [lineGraphEdges, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨u, _, v, ⟨hv, huv, hrc⟩, rfl⟩
    exact ⟨huv, hv, hrc⟩
  · rintro ⟨huv, hv, hrc⟩
    exact ⟨e.1, by omega, e.2, ⟨hv, huv, hrc⟩, rfl⟩

lemma lineGraphEdges_nodup (V : List (ℕ × ℕ)) : (lineGraphEdges V).Nodup := by
  unfold lineGraphEdges
  rw [List.nodup_flatMap]
  refine ⟨fun u _ ↦ ?_, ?_⟩
  · exact (List.nodup_range.filter _).map fun v₁ v₂ h ↦ (Prod.mk.inj h).2
  · rw [List.pairwise_iff_getElem]
    intro i j hi hj hij x hxi hxj
    simp only [List.getElem_range, List.mem_map, List.mem_filter, List.mem_range] at hxi hxj
    rcases hxi with ⟨v₁, _, rfl⟩
    rcases hxj with ⟨v₂, _, hEq⟩
    have := (Prod.mk.inj hEq).1
    omega

lemma lineGraph_valid (A : List (List Bool)) :
    ValidGraph (lineGraphVerts A).length (lineGraphEdges (lineGraphVerts A))
      (2 * (A.length - 1)) := by
  let V := lineGraphVerts A
  let E := lineGraphEdges V
  refine ⟨lineGraphEdges_nodup V, fun e he ↦ ?_, fun v hv ↦ ?_⟩
  · have h := (mem_lineGraphEdges_iff V e).mp he
    exact ⟨h.1, h.2.1⟩
  · -- Bound `vertexDeg E v` by counting row-neighbors + col-neighbors
    have hV_nd : V.Nodup := lineGraphVerts_nodup A
    let rowNb : Finset ℕ := (Finset.range A.length).erase (V[v]'hv).2
    let colNb : Finset ℕ := (Finset.range A.length).erase (V[v]'hv).1
    have hV_mem : V[v]'hv ∈ V := List.getElem_mem hv
    have hV_prop := (mem_lineGraphVerts_iff A (V[v]'hv)).mp hV_mem
    have hrow_card : rowNb.card = A.length - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hV_prop.2.1), Finset.card_range]
    have hcol_card : colNb.card = A.length - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hV_prop.1), Finset.card_range]
    -- Map each incident edge `e` to `Sum.inl c` (same row, different col) or `Sum.inr r`
    let incList := E.filter fun e ↦ e.1 == v || e.2 == v
    have hinc_nd : incList.Nodup := (lineGraphEdges_nodup V).filter _
    have hlen_eq : vertexDeg E v = incList.toFinset.card := by
      dsimp only [vertexDeg, incList]
      rw [List.toFinset_card_of_nodup hinc_nd]
    rw [hlen_eq]
    let f : ℕ × ℕ → ℕ ⊕ ℕ := fun e ↦
      let w := if e.1 = v then e.2 else e.1
      if (V.getD w (0, 0)).1 = (V.getD v (0, 0)).1 then
        Sum.inl (V.getD w (0, 0)).2
      else
        Sum.inr (V.getD w (0, 0)).1
    have hmaps : ∀ e ∈ incList.toFinset, f e ∈ rowNb.disjSum colNb := by
      intro e he
      rw [List.mem_toFinset] at he
      obtain ⟨heE, hinc⟩ := List.mem_filter.mp he
      obtain ⟨he12, he2lt, hrc⟩ := (mem_lineGraphEdges_iff V e).mp heE
      have hv_eq : e.1 = v ∨ e.2 = v := by simpa [Bool.or_eq_true, beq_iff_eq] using hinc
      let w := if e.1 = v then e.2 else e.1
      have hw_lt : w < V.length := by dsimp only [w]; split_ifs <;> omega
      have hw_ne : w ≠ v := by
        dsimp only [w]
        rcases hv_eq with h1 | h2
        · simp only [h1, ↓reduceIte]; omega
        · have hne1 : e.1 ≠ v := by omega
          simp only [hne1, ↓reduceIte]; omega
      have hVw_mem : V[w]'hw_lt ∈ V := List.getElem_mem hw_lt
      have hVw_prop := (mem_lineGraphVerts_iff A (V[w]'hw_lt)).mp hVw_mem
      have hV_ne : V[w]'hw_lt ≠ V[v]'hv := fun h ↦
        hw_ne ((List.Nodup.getElem_inj_iff hV_nd).mp h)
      have hv' : v < V.length := hv
      have hget_w : V.getD w (0, 0) = V[w]'hw_lt := by simp [List.getD_eq_getElem?_getD, hw_lt]
      have hget_v : V.getD v (0, 0) = V[v]'hv' := by simp [List.getD_eq_getElem?_getD, hv']
      have hrc_w : (V[w]'hw_lt).1 = (V[v]'hv').1 ∨ (V[w]'hw_lt).2 = (V[v]'hv').2 := by
        rw [← hget_w, ← hget_v]
        dsimp only [w]
        rcases hv_eq with h1 | h2
        · simp only [h1, ↓reduceIte]
          rw [h1] at hrc
          exact hrc.imp Eq.symm Eq.symm
        · have hne1 : e.1 ≠ v := by omega
          simp only [hne1, ↓reduceIte]
          rw [h2] at hrc
          exact hrc
      dsimp only [f]
      change (if (V.getD w (0, 0)).1 = (V.getD v (0, 0)).1 then Sum.inl (V.getD w (0, 0)).2
        else Sum.inr (V.getD w (0, 0)).1) ∈ rowNb.disjSum colNb
      rw [hget_w, hget_v]
      split_ifs with hr
      · rw [Finset.inl_mem_disjSum]
        refine Finset.mem_erase.mpr ⟨fun hc ↦ hV_ne (Prod.ext hr hc),
          Finset.mem_range.mpr hVw_prop.2.1⟩
      · rw [Finset.inr_mem_disjSum]
        refine Finset.mem_erase.mpr ⟨hr, Finset.mem_range.mpr hVw_prop.1⟩
    have hinj : Set.InjOn f incList.toFinset := by
      intro e₁ he₁ e₂ he₂ hfeq
      rw [Finset.mem_coe, List.mem_toFinset] at he₁ he₂
      obtain ⟨he₁E, hinc₁⟩ := List.mem_filter.mp he₁
      obtain ⟨he₂E, hinc₂⟩ := List.mem_filter.mp he₂
      obtain ⟨he₁12, he₁2lt, hrc₁⟩ := (mem_lineGraphEdges_iff V e₁).mp he₁E
      obtain ⟨he₂12, he₂2lt, hrc₂⟩ := (mem_lineGraphEdges_iff V e₂).mp he₂E
      have hv₁ : e₁.1 = v ∨ e₁.2 = v := by simpa [Bool.or_eq_true, beq_iff_eq] using hinc₁
      have hv₂ : e₂.1 = v ∨ e₂.2 = v := by simpa [Bool.or_eq_true, beq_iff_eq] using hinc₂
      let w₁ := if e₁.1 = v then e₁.2 else e₁.1
      let w₂ := if e₂.1 = v then e₂.2 else e₂.1
      have hw₁_lt : w₁ < V.length := by dsimp only [w₁]; split_ifs <;> omega
      have hw₂_lt : w₂ < V.length := by dsimp only [w₂]; split_ifs <;> omega
      have hv' : v < V.length := hv
      have hget_v : V.getD v (0, 0) = V[v]'hv' := by simp [List.getD_eq_getElem?_getD, hv']
      have hget_w₁ : V.getD w₁ (0, 0) = V[w₁]'hw₁_lt := by
        simp [List.getD_eq_getElem?_getD, hw₁_lt]
      have hget_w₂ : V.getD w₂ (0, 0) = V[w₂]'hw₂_lt := by
        simp [List.getD_eq_getElem?_getD, hw₂_lt]
      have hrc_w : ∀ (e : ℕ × ℕ) (he : e ∈ E) (hv_e : e.1 = v ∨ e.2 = v),
          let w := if e.1 = v then e.2 else e.1
          (V.getD w (0, 0)).1 = (V.getD v (0, 0)).1 ∨
            (V.getD w (0, 0)).2 = (V.getD v (0, 0)).2 := by
        intro e he hv_e
        obtain ⟨he12, _, hrc⟩ := (mem_lineGraphEdges_iff V e).mp he
        dsimp only
        rcases hv_e with h1 | h2
        · simp only [h1, ↓reduceIte]
          rw [h1] at hrc; exact hrc.imp Eq.symm Eq.symm
        · have hne1 : e.1 ≠ v := by omega
          simp only [hne1, ↓reduceIte]
          rw [h2] at hrc; exact hrc
      have hrc₁' := hrc_w e₁ he₁E hv₁
      have hrc₂' := hrc_w e₂ he₂E hv₂
      have hw_eq : w₁ = w₂ := by
        have hV_eq : V[w₁]'hw₁_lt = V[w₂]'hw₂_lt := by
          dsimp only [f] at hfeq
          change (if (V.getD w₁ (0, 0)).1 = (V.getD v (0, 0)).1 then Sum.inl (V.getD w₁ (0, 0)).2
            else Sum.inr (V.getD w₁ (0, 0)).1) =
            (if (V.getD w₂ (0, 0)).1 = (V.getD v (0, 0)).1 then Sum.inl (V.getD w₂ (0, 0)).2
            else Sum.inr (V.getD w₂ (0, 0)).1) at hfeq
          by_cases h1 : (V.getD w₁ (0, 0)).1 = (V.getD v (0, 0)).1 <;>
            by_cases h2 : (V.getD w₂ (0, 0)).1 = (V.getD v (0, 0)).1 <;>
            simp only [h1, h2, ↓reduceIte] at hfeq
          · have hc := Sum.inl.inj hfeq
            rw [← hget_w₁, ← hget_w₂]
            exact Prod.ext (h1.trans h2.symm) hc
          · simp at hfeq
          · simp at hfeq
          · have hr := Sum.inr.inj hfeq
            have hc1 : (V.getD w₁ (0, 0)).2 = (V.getD v (0, 0)).2 := hrc₁'.resolve_left h1
            have hc2 : (V.getD w₂ (0, 0)).2 = (V.getD v (0, 0)).2 := hrc₂'.resolve_left h2
            rw [← hget_w₁, ← hget_w₂]
            exact Prod.ext hr (hc1.trans hc2.symm)
        exact (List.Nodup.getElem_inj_iff hV_nd).mp hV_eq
      dsimp only [w₁, w₂] at hw_eq
      rcases hv₁ with h1 | h1 <;> rcases hv₂ with h2 | h2
      · simp only [h1, h2, ↓reduceIte] at hw_eq
        exact Prod.ext (h1.trans h2.symm) hw_eq
      · have hne2 : e₂.1 ≠ v := by omega
        simp only [h1, hne2, ↓reduceIte] at hw_eq
        omega
      · have hne1 : e₁.1 ≠ v := by omega
        simp only [hne1, h2, ↓reduceIte] at hw_eq
        omega
      · have hne1 : e₁.1 ≠ v := by omega
        have hne2 : e₂.1 ≠ v := by omega
        simp only [hne1, hne2, ↓reduceIte] at hw_eq
        exact Prod.ext hw_eq (h1.trans h2.symm)
    calc incList.toFinset.card
        ≤ (rowNb.disjSum colNb).card := Finset.card_le_card_of_injOn f hmaps hinj
      _ = rowNb.card + colNb.card := Finset.card_disjSum _ _
      _ = 2 * (A.length - 1) := by omega

/-- Exact bijection between valid permutations of `A` (`ZeroOnePermanent A`) and independent sets
of size `n = A.length` in the line graph `(lineGraphVerts A, lineGraphEdges (lineGraphVerts A))`. -/
theorem cardIndepSets_lineGraph_eq_zeroOnePermanent (A : List (List Bool)) :
    cardIndepSets (lineGraphVerts A).length (lineGraphEdges (lineGraphVerts A)) A.length =
      ZeroOnePermanent A := by
  rw [zeroOnePermanent_eq_card]
  classical
  let n := A.length
  let V := lineGraphVerts A
  let E := lineGraphEdges V
  have hV_nd : V.Nodup := lineGraphVerts_nodup A
  rw [cardIndepSets_eq_card_filter]
  symm
  -- Forward map `σ ↦ {u : Fin V.length | V[u] = (r, σ r) for some r}`
  let toIS : Equiv.Perm (Fin n) → Finset (Fin V.length) := fun σ ↦
    Finset.univ.filter fun u : Fin V.length ↦
      ∃ r : Fin n, V[u.val] = (r.val, (σ r).val)
  refine Finset.card_bij (fun σ _ ↦ toIS σ) ?_ ?_ ?_
  · intro σ hσ
    have hσ' : ∀ r : Fin n, A[r.val].getD (σ r).val false = true := (Finset.mem_filter.mp hσ).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · -- Cardinality = `n` via bijection `r ↦ idxOf (r, σ r)`
      have hcard : (toIS σ).card = (Finset.univ : Finset (Fin n)).card := by
        symm
        refine Finset.card_bij
          (fun r _ ↦ ⟨V.idxOf (r.val, (σ r).val),
            List.idxOf_lt_length_of_mem ((mem_lineGraphVerts_iff A _).mpr
              ⟨r.isLt, (σ r).isLt, by
                have := hσ' r
                simpa [List.getD_eq_getElem?_getD, show r.val < A.length from r.isLt] using this⟩)⟩)
          ?_ ?_ ?_
        · intro r _
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, r, ?_⟩
          exact List.getElem_idxOf _
        · intro r₁ _ r₂ _ heq
          have hval : V.idxOf (r₁.val, (σ r₁).val) = V.idxOf (r₂.val, (σ r₂).val) :=
            congrArg Fin.val heq
          have hmem₁ : (r₁.val, (σ r₁).val) ∈ V := (mem_lineGraphVerts_iff A _).mpr
            ⟨r₁.isLt, (σ r₁).isLt, by
              simpa [List.getD_eq_getElem?_getD, show r₁.val < A.length from r₁.isLt] using hσ' r₁⟩
          have hmem₂ : (r₂.val, (σ r₂).val) ∈ V := (mem_lineGraphVerts_iff A _).mpr
            ⟨r₂.isLt, (σ r₂).isLt, by
              simpa [List.getD_eq_getElem?_getD, show r₂.val < A.length from r₂.isLt] using hσ' r₂⟩
          have hpair : (r₁.val, (σ r₁).val) = (r₂.val, (σ r₂).val) := by
            rw [← List.getElem_idxOf (List.idxOf_lt_length_of_mem hmem₁),
              ← List.getElem_idxOf (List.idxOf_lt_length_of_mem hmem₂)]
            simp [hval]
          exact Fin.ext (Prod.mk.inj hpair).1
        · intro u hu
          obtain ⟨r, hr⟩ := (Finset.mem_filter.mp hu).2
          refine ⟨r, Finset.mem_univ _, Fin.ext ?_⟩
          have hlt : V.idxOf (r.val, (σ r).val) < V.length :=
            List.idxOf_lt_length_of_mem (hr ▸ List.getElem_mem u.isLt)
          exact (List.Nodup.getElem_inj_iff hV_nd).mp ((List.getElem_idxOf hlt).trans hr.symm)
      simpa using hcard
    · -- Independent set
      intro e he
      rintro ⟨hu, hv, huS, hvS⟩
      obtain ⟨huv, _, hrc⟩ := (mem_lineGraphEdges_iff V e).mp he
      obtain ⟨r₁, hr₁⟩ := (Finset.mem_filter.mp huS).2
      obtain ⟨r₂, hr₂⟩ := (Finset.mem_filter.mp hvS).2
      have hne : r₁ ≠ r₂ := by
        intro hEq
        subst hEq
        have heq_idx : e.1 = e.2 :=
          (List.Nodup.getElem_inj_iff hV_nd).mp (hr₁.trans hr₂.symm)
        omega
      have hu' : e.1 < V.length := hu
      have hv' : e.2 < V.length := hv
      have hget₁ : V.getD e.1 (0, 0) = (r₁.val, (σ r₁).val) := by
        simpa [List.getD_eq_getElem?_getD, hu'] using hr₁
      have hget₂ : V.getD e.2 (0, 0) = (r₂.val, (σ r₂).val) := by
        simpa [List.getD_eq_getElem?_getD, hv'] using hr₂
      rw [hget₁, hget₂] at hrc
      rcases hrc with hr | hc
      · exact hne (Fin.ext hr)
      · exact hne (σ.injective (Fin.ext hc))
  · -- Injectivity of `toIS`
    intro σ₁ hσ₁ σ₂ hσ₂ heq
    have hσ₁' := (Finset.mem_filter.mp hσ₁).2
    ext r
    have hmem : (r.val, (σ₁ r).val) ∈ V := (mem_lineGraphVerts_iff A _).mpr
      ⟨r.isLt, (σ₁ r).isLt, by simpa [List.getD_eq_getElem?_getD, r.isLt] using hσ₁' r⟩
    let u : Fin V.length := ⟨V.idxOf (r.val, (σ₁ r).val), List.idxOf_lt_length_of_mem hmem⟩
    have hu1 : u ∈ toIS σ₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, r, List.getElem_idxOf _⟩
    have hu2 : u ∈ toIS σ₂ := heq ▸ hu1
    obtain ⟨r', hr'⟩ := (Finset.mem_filter.mp hu2).2
    have hpair : (r.val, (σ₁ r).val) = (r'.val, (σ₂ r').val) :=
      (List.getElem_idxOf (List.idxOf_lt_length_of_mem hmem)).symm.trans hr'
    have hrr' : r = r' := Fin.ext (Prod.mk.inj hpair).1
    subst hrr'
    exact (Prod.mk.inj hpair).2
  · -- Surjectivity of `toIS`
    intro S hS
    obtain ⟨_, hcard, hind⟩ := Finset.mem_filter.mp hS
    have hrow_lt : ∀ u : Fin V.length, (V[u.val]).1 < n := fun u ↦
      ((mem_lineGraphVerts_iff A _).mp (List.getElem_mem u.isLt)).1
    have hcol_lt : ∀ u : Fin V.length, (V[u.val]).2 < n := fun u ↦
      ((mem_lineGraphVerts_iff A _).mp (List.getElem_mem u.isLt)).2.1
    have hno_shared : ∀ u₁ ∈ S, ∀ u₂ ∈ S, u₁ ≠ u₂ →
        (V[u₁.val]).1 ≠ (V[u₂.val]).1 ∧ (V[u₁.val]).2 ≠ (V[u₂.val]).2 := by
      intro u₁ hu₁ u₂ hu₂ hne
      have hrc_ne : ∀ (a b : Fin V.length), a ∈ S → b ∈ S → a.val < b.val →
          (V[a.val]).1 ≠ (V[b.val]).1 ∧ (V[a.val]).2 ≠ (V[b.val]).2 := by
        intro a b ha hb hab
        constructor <;> intro hEq
        · have he : (a.val, b.val) ∈ E := (mem_lineGraphEdges_iff V (a.val, b.val)).mpr
            ⟨hab, b.isLt, Or.inl (by simpa [List.getD_eq_getElem?_getD, a.isLt, b.isLt] using hEq)⟩
          exact hind (a.val, b.val) he ⟨a.isLt, b.isLt, ha, hb⟩
        · have he : (a.val, b.val) ∈ E := (mem_lineGraphEdges_iff V (a.val, b.val)).mpr
            ⟨hab, b.isLt, Or.inr (by simpa [List.getD_eq_getElem?_getD, a.isLt, b.isLt] using hEq)⟩
          exact hind (a.val, b.val) he ⟨a.isLt, b.isLt, ha, hb⟩
      rcases Nat.lt_or_gt_of_ne (fun h ↦ hne (Fin.ext h)) with hlt | hgt
      · exact hrc_ne u₁ u₂ hu₁ hu₂ hlt
      · have h := hrc_ne u₂ u₁ hu₂ hu₁ hgt
        exact ⟨h.1.symm, h.2.symm⟩
    -- Row projection `S → Fin n` and column projection `S → Fin n` are both bijective
    let rowFn : S → Fin n := fun u ↦ ⟨(V[u.1.val]).1, hrow_lt u.1⟩
    let colFn : S → Fin n := fun u ↦ ⟨(V[u.1.val]).2, hcol_lt u.1⟩
    have hrow_inj : Function.Injective rowFn := by
      intro u₁ u₂ heq
      by_contra hne
      have hne' : u₁.1 ≠ u₂.1 := fun h ↦ hne (Subtype.ext h)
      exact (hno_shared u₁.1 u₁.2 u₂.1 u₂.2 hne').1 (congrArg Fin.val heq)
    have hcol_inj : Function.Injective colFn := by
      intro u₁ u₂ heq
      by_contra hne
      have hne' : u₁.1 ≠ u₂.1 := fun h ↦ hne (Subtype.ext h)
      exact (hno_shared u₁.1 u₁.2 u₂.1 u₂.2 hne').2 (congrArg Fin.val heq)
    have hcard_eq : Fintype.card S = Fintype.card (Fin n) := by simp [hcard, n]
    let eRow : S ≃ Fin n := Equiv.ofBijective rowFn
      ((Fintype.bijective_iff_injective_and_card rowFn).mpr ⟨hrow_inj, hcard_eq⟩)
    let eCol : S ≃ Fin n := Equiv.ofBijective colFn
      ((Fintype.bijective_iff_injective_and_card colFn).mpr ⟨hcol_inj, hcard_eq⟩)
    let σ : Equiv.Perm (Fin n) := eRow.symm.trans eCol
    refine ⟨σ, ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r ↦ ?_⟩
      let u : S := eRow.symm r
      have hu_prop := (mem_lineGraphVerts_iff A (V[u.1.val])).mp (List.getElem_mem u.1.isLt)
      have hr_eq : (V[u.1.val]).1 = r.val := by
        have := eRow.apply_symm_apply r
        exact congrArg Fin.val this
      have hc_eq : (V[u.1.val]).2 = (σ r).val := rfl
      have htrue := hu_prop.2.2
      rw [hr_eq, hc_eq] at htrue
      simpa [List.getD_eq_getElem?_getD, r.isLt] using htrue
    · ext u
      simp only [toIS, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨r, hr⟩
        let w : S := eRow.symm r
        have hw1 : (V[w.1.val]).1 = r.val := congrArg Fin.val (eRow.apply_symm_apply r)
        have hw2 : (V[w.1.val]).2 = (σ r).val := rfl
        have hpair : V[u.val] = V[w.1.val] := hr.trans (Prod.ext hw1.symm hw2.symm)
        have huw : u = w.1 := Fin.ext ((List.Nodup.getElem_inj_iff hV_nd).mp hpair)
        exact huw ▸ w.2
      · intro huS
        refine ⟨eRow ⟨u, huS⟩, ?_⟩
        apply Prod.ext
        · rfl
        · change (V[u.val]).2 = (eCol (eRow.symm (eRow ⟨u, huS⟩))).val
          rw [Equiv.symm_apply_apply]
          rfl

/-! ### Part 3: Strict RSD Gadget for `#IS_k(G)` (Saban–Sethuraman 2015) -/

/-- Owner list of the pad edges needed to regularize every vertex `v < m` to degree `d`. -/
@[expose] def padOwners (m : ℕ) (E : List (ℕ × ℕ)) (d : ℕ) : List ℕ :=
  (List.range m).flatMap fun v ↦ (List.range (d - vertexDeg E v)).map fun _ ↦ v

/-- Number of active agents in the Saban–Sethuraman gadget. -/
@[expose] def ssActiveCount (m : ℕ) (E : List (ℕ × ℕ)) (d : ℕ) : ℕ :=
  1 + m + 2 * E.length + 2 * (padOwners m E d).length

lemma ssActiveCount_eq (m : ℕ) (E : List (ℕ × ℕ)) (d : ℕ) :
    ssActiveCount m E d = 1 + m + 2 * E.length + 2 * (padOwners m E d).length :=
  rfl

/-- Base dummy-agent offset `M₀ = k + |E|` ensuring total agents `≥` core items for every `M`. -/
@[expose] def ssBaseDummy (E : List (ℕ × ℕ)) (k : ℕ) : ℕ :=
  k + E.length

/-- Number of core items (`o*`, `q_0..q_{k-1}`, `3|E|` real-edge items, `2P` pad-edge items). -/
@[expose] def ssCoreItemCount (m : ℕ) (E : List (ℕ × ℕ)) (d k : ℕ) : ℕ :=
  1 + k + 3 * E.length + 2 * (padOwners m E d).length

lemma ssCoreItemCount_eq (m : ℕ) (E : List (ℕ × ℕ)) (d k : ℕ) :
    ssCoreItemCount m E d k = 1 + k + 3 * E.length + 2 * (padOwners m E d).length :=
  rfl

/-- Total number of agents (and items) in the `M`-th Saban–Sethuraman RSD query. -/
@[expose] def ssTotalSize (m : ℕ) (E : List (ℕ × ℕ)) (d k M : ℕ) : ℕ :=
  ssActiveCount m E d + ssBaseDummy E k + M

lemma ssTotalSize_eq (m : ℕ) (E : List (ℕ × ℕ)) (d k M : ℕ) :
    ssTotalSize m E d k M = ssActiveCount m E d + ssBaseDummy E k + M :=
  rfl

/-- Minimum prefix length `s_min = k * (2 * d + 1)` for `a*` to receive `o*`. -/
@[expose] def ssMinPrefix (d k : ℕ) : ℕ :=
  k * (2 * d + 1)

lemma ssMinPrefix_eq (d k : ℕ) : ssMinPrefix d k = k * (2 * d + 1) :=
  rfl

/-- Item index `t_e` for real edge `e`. -/
@[expose] def itemRealTop (k e : ℕ) : ℕ := 1 + k + 3 * e

lemma itemRealTop_eq (k e : ℕ) : itemRealTop k e = 1 + k + 3 * e :=
  rfl

/-- Item index `h_{e, side}` for real edge `e` and side `side ∈ {0, 1}`. -/
@[expose] def itemRealHalf (k e side : ℕ) : ℕ := 1 + k + 3 * e + 1 + side

lemma itemRealHalf_eq (k e side : ℕ) : itemRealHalf k e side = 1 + k + 3 * e + 1 + side :=
  rfl

/-- Item index `t_p` for pad edge `p`. -/
@[expose] def itemPadTop (k eLen p : ℕ) : ℕ := 1 + k + 3 * eLen + 2 * p

lemma itemPadTop_eq (k eLen p : ℕ) : itemPadTop k eLen p = 1 + k + 3 * eLen + 2 * p :=
  rfl

/-- Item index `h_p` for pad edge `p`. -/
@[expose] def itemPadHalf (k eLen p : ℕ) : ℕ := 1 + k + 3 * eLen + 2 * p + 1

lemma itemPadHalf_eq (k eLen p : ℕ) : itemPadHalf k eLen p = 1 + k + 3 * eLen + 2 * p + 1 :=
  rfl

/-- Complete a duplicate-free prefix `pref` of items in `0, …, N - 1` into a full permutation row
by appending all remaining items in ascending order. -/
@[expose] def completeRow (N : ℕ) (pref : List ℕ) : List ℕ :=
  pref ++ (List.range N).filter fun x ↦ !(pref.contains x)

/-- The list of `d` incident half-edge item indices (real then pad) for vertex `v`. -/
@[expose] def vertexHalfEdges (m : ℕ) (E : List (ℕ × ℕ)) (d k v : ℕ) : List ℕ :=
  let owners := padOwners m E d
  let realH := ((List.range E.length).filter fun e ↦
      (E.getD e (0, 0)).1 == v || (E.getD e (0, 0)).2 == v).map fun e ↦
    if (E.getD e (0, 0)).1 == v then itemRealHalf k e 0 else itemRealHalf k e 1
  let padH := ((List.range owners.length).filter fun p ↦
      owners.getD p 0 == v).map fun p ↦ itemPadHalf k E.length p
  realH ++ padH

/-- The strict preference prefix up to and including `o* = 0` for active agent `a`. -/
@[expose] def ssActivePrefix (m : ℕ) (E : List (ℕ × ℕ)) (d k a : ℕ) : List ℕ :=
  let eLen := E.length
  let pLen := (padOwners m E d).length
  if a = 0 then
    (List.range k).map (1 + ·) ++ [0]
  else if a < 1 + m then
    let v := a - 1
    vertexHalfEdges m E d k v ++ (List.range k).map (1 + ·) ++ [0]
  else if a < 1 + m + 2 * eLen then
    let off := a - (1 + m)
    let e := off / 2
    let side := off % 2
    [itemRealTop k e, itemRealHalf k e side, 0]
  else if a < 1 + m + 2 * eLen + 2 * pLen then
    let off := a - (1 + m + 2 * eLen)
    let p := off / 2
    let side := off % 2
    if side = 0 then [itemPadTop k eLen p, 0]
    else [itemPadTop k eLen p, itemPadHalf k eLen p, 0]
  else [0]

/-- The strict RSD `ProfileTable` of size `ssTotalSize m E d k M` encoding `#IS_k(G)`. -/
@[expose] def isRsdProfileTable (m : ℕ) (E : List (ℕ × ℕ)) (d k M : ℕ) : ProfileTable :=
  let N := ssTotalSize m E d k M
  (List.range N).map fun a ↦ completeRow N (ssActivePrefix m E d k a)

lemma ssCoreItemCount_le_ssTotalSize (m : ℕ) (E : List (ℕ × ℕ)) (d k M : ℕ) :
    ssCoreItemCount m E d k ≤ ssTotalSize m E d k M := by
  simp only [ssCoreItemCount, ssTotalSize, ssActiveCount, ssBaseDummy]
  omega

lemma isRsdProfileTable_length (m : ℕ) (E : List (ℕ × ℕ)) (d k M : ℕ) :
    (isRsdProfileTable m E d k M).length = ssTotalSize m E d k M := by
  simp [isRsdProfileTable]

lemma isRsdProfileTable_getElem (m : ℕ) (E : List (ℕ × ℕ)) (d k M a : ℕ)
    (ha : a < (isRsdProfileTable m E d k M).length) :
    (isRsdProfileTable m E d k M)[a] =
      completeRow (ssTotalSize m E d k M) (ssActivePrefix m E d k a) := by
  simp [isRsdProfileTable]

lemma vertexHalfEdges_eq (m : ℕ) (E : List (ℕ × ℕ)) (d k v : ℕ) :
    vertexHalfEdges m E d k v =
      (((List.range E.length).filter fun e ↦
          (E.getD e (0, 0)).1 == v || (E.getD e (0, 0)).2 == v).map fun e ↦
        if (E.getD e (0, 0)).1 == v then itemRealHalf k e 0 else itemRealHalf k e 1) ++
      (((List.range (padOwners m E d).length).filter fun p ↦
          (padOwners m E d).getD p 0 == v).map fun p ↦ itemPadHalf k E.length p) :=
  rfl

lemma ssActivePrefix_eq (m : ℕ) (E : List (ℕ × ℕ)) (d k a : ℕ) :
    ssActivePrefix m E d k a =
      if a = 0 then
        (List.range k).map (1 + ·) ++ [0]
      else if a < 1 + m then
        vertexHalfEdges m E d k (a - 1) ++ (List.range k).map (1 + ·) ++ [0]
      else if a < 1 + m + 2 * E.length then
        [itemRealTop k ((a - (1 + m)) / 2),
          itemRealHalf k ((a - (1 + m)) / 2) ((a - (1 + m)) % 2), 0]
      else if a < 1 + m + 2 * E.length + 2 * (padOwners m E d).length then
        if (a - (1 + m + 2 * E.length)) % 2 = 0 then
          [itemPadTop k E.length ((a - (1 + m + 2 * E.length)) / 2), 0]
        else
          [itemPadTop k E.length ((a - (1 + m + 2 * E.length)) / 2),
            itemPadHalf k E.length ((a - (1 + m + 2 * E.length)) / 2), 0]
      else [0] :=
  rfl

lemma completeRow_isPermRow {N : ℕ} {pref : List ℕ} (hnd : pref.Nodup)
    (hlt : ∀ x ∈ pref, x < N) : isPermRow N (completeRow N pref) = true := by
  apply isPermRow_of_perm_range
  unfold completeRow
  have hnd_filt : ((List.range N).filter fun x ↦ !(pref.contains x)).Nodup :=
    List.nodup_range.filter _
  have hdisj : ∀ a ∈ pref, ∀ b ∈ (List.range N).filter fun x ↦ !(pref.contains x), a ≠ b := by
    intro a ha b hb hEq
    subst hEq
    have := (List.mem_filter.mp hb).2
    simp [ha] at this
  have hnd_all : (pref ++ (List.range N).filter fun x ↦ !(pref.contains x)).Nodup :=
    List.nodup_append.mpr ⟨hnd, hnd_filt, hdisj⟩
  refine (List.perm_ext_iff_of_nodup hnd_all List.nodup_range).mpr fun x ↦ ?_
  simp only [List.mem_append, List.mem_filter, List.mem_range, Bool.not_eq_true']
  constructor
  · rintro (hx | ⟨hx, _⟩)
    · exact hlt x hx
    · exact hx
  · intro hx
    by_cases hmem : x ∈ pref
    · exact Or.inl hmem
    · refine Or.inr ⟨hx, ?_⟩
      simpa [List.contains_iff_mem] using hmem

lemma completeRow_idxOf_of_mem {N : ℕ} {pref : List ℕ} {x : ℕ} (hx : x ∈ pref) :
    (completeRow N pref).idxOf x = pref.idxOf x := by
  unfold completeRow
  exact List.idxOf_append_of_mem hx

lemma completeRow_idxOf_lt_of_mem_not_mem {N : ℕ} {pref : List ℕ} {x y : ℕ}
    (hx : x ∈ pref) (hy : y ∉ pref) :
    (completeRow N pref).idxOf x < (completeRow N pref).idxOf y := by
  rw [completeRow_idxOf_of_mem hx]
  have hx_lt : pref.idxOf x < pref.length := List.idxOf_lt_length_of_mem hx
  have hy_ge : pref.length ≤ (completeRow N pref).idxOf y := by
    by_contra hlt_y
    have hlt_y' : (completeRow N pref).idxOf y < pref.length := by omega
    have hplen : pref.length ≤ (completeRow N pref).length := by simp [completeRow]
    by_cases hymem : y ∈ completeRow N pref
    · have hidx_lt : (completeRow N pref).idxOf y < (completeRow N pref).length :=
        List.idxOf_lt_length_of_mem hymem
      have hget : (completeRow N pref)[(completeRow N pref).idxOf y]'hidx_lt = y :=
        List.getElem_idxOf hidx_lt
      have hpref_get : (completeRow N pref)[(completeRow N pref).idxOf y]'hidx_lt =
          pref[(completeRow N pref).idxOf y]'hlt_y' := by
        unfold completeRow
        exact List.getElem_append_left hlt_y'
      rw [hpref_get] at hget
      exact hy (hget ▸ List.getElem_mem hlt_y')
    · have hge_len : (completeRow N pref).length ≤ (completeRow N pref).idxOf y := by
        by_contra hlt_c
        exact hymem (List.idxOf_lt_length_iff.mp (by omega))
      omega
  omega

lemma padOwners_length (m : ℕ) (E : List (ℕ × ℕ)) (d : ℕ) :
    (padOwners m E d).length = ∑ v ∈ Finset.range m, (d - vertexDeg E v) := by
  unfold padOwners
  rw [List.length_flatMap, ← List.sum_toFinset _ List.nodup_range]
  simp only [List.toFinset_range, List.length_map, List.length_range]

lemma padOwners_mem_lt {m : ℕ} {E : List (ℕ × ℕ)} {d p : ℕ}
    (hp : p < (padOwners m E d).length) : (padOwners m E d).getD p 0 < m := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp, Option.getD_some]
  have hmem : (padOwners m E d)[p]'hp ∈ padOwners m E d := List.getElem_mem hp
  generalize (padOwners m E d)[p]'hp = x at hmem ⊢
  rw [padOwners, List.mem_flatMap] at hmem
  rcases hmem with ⟨v, hv, hmem2⟩
  rw [List.mem_range] at hv
  rw [List.mem_map] at hmem2
  rcases hmem2 with ⟨_, _, hEq⟩
  exact hEq ▸ hv

lemma count_padOwners_eq {m : ℕ} {E : List (ℕ × ℕ)} {d v : ℕ} (hv : v < m) :
    ((List.range (padOwners m E d).length).filter fun p ↦
      (padOwners m E d).getD p 0 == v).length = d - vertexDeg E v := by
  have hfilter : ∀ (l : List ℕ),
      ((List.range l.length).filter fun p ↦ l.getD p 0 == v).length = l.count v := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.getD_eq_getElem?_getD] at ih ⊢
      rw [List.length_cons, List.range_succ_eq_map, List.filter_cons, List.filter_map]
      simp only [List.getElem?_cons_zero, Option.getD_some, Function.comp_def,
        List.getElem?_cons_succ, List.count_cons]
      cases h : (a == v) <;> simp [ih]
  rw [hfilter]
  unfold padOwners
  rw [List.count_flatMap]
  simp only [Function.comp_def]
  have hsum : ((List.range m).map fun u ↦
        ((List.range (d - vertexDeg E u)).map fun _ ↦ u).count v).sum =
      ∑ u ∈ Finset.range m, ((List.range (d - vertexDeg E u)).map fun _ ↦ u).count v := by
    rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  rw [hsum, Finset.sum_eq_single v]
  · rw [List.map_const', List.count_replicate]
    simp
  · intro u _ hne
    have hnot : v ∉ (List.range (d - vertexDeg E u)).map (fun _ ↦ u) := by
      simp [hne.symm]
    exact List.count_eq_zero.mpr hnot
  · intro h; exact absurd (Finset.mem_range.mpr hv) h

lemma vertexHalfEdges_length {m : ℕ} {E : List (ℕ × ℕ)} {d k v : ℕ}
    (hG : ValidGraph m E d) (hv : v < m) :
    (vertexHalfEdges m E d k v).length = d := by
  unfold vertexHalfEdges
  rw [List.length_append, List.length_map, List.length_map, count_padOwners_eq hv]
  have hreal : ((List.range E.length).filter fun e ↦
      (E.getD e (0, 0)).1 == v || (E.getD e (0, 0)).2 == v).length = vertexDeg E v := by
    have haux : ∀ (l : List (ℕ × ℕ)),
        ((List.range l.length).filter fun e ↦
          (l.getD e (0, 0)).1 == v || (l.getD e (0, 0)).2 == v).length =
        (l.filter fun x ↦ x.1 == v || x.2 == v).length := by
      intro l
      induction l with
      | nil => simp
      | cons a l ih =>
        simp only [List.getD_eq_getElem?_getD] at ih ⊢
        rw [List.length_cons, List.range_succ_eq_map, List.filter_cons, List.filter_cons,
          List.filter_map]
        simp only [List.getElem?_cons_zero, Option.getD_some, Function.comp_def,
          List.getElem?_cons_succ]
        cases a.1 == v || a.2 == v <;> simp [ih]
    exact haux E
  rw [hreal]
  have hle := hG.deg_le v hv
  omega

lemma vertexHalfEdges_nodup_and_bounds {m : ℕ} {E : List (ℕ × ℕ)} {d k v : ℕ} :
    (vertexHalfEdges m E d k v).Nodup ∧
      ∀ x ∈ vertexHalfEdges m E d k v,
        1 + k ≤ x ∧ x < ssCoreItemCount m E d k := by
  unfold vertexHalfEdges
  let owners := padOwners m E d
  let realH := ((List.range E.length).filter fun e ↦
      (E.getD e (0, 0)).1 == v || (E.getD e (0, 0)).2 == v).map fun e ↦
    if (E.getD e (0, 0)).1 == v then itemRealHalf k e 0 else itemRealHalf k e 1
  let padH := ((List.range owners.length).filter fun p ↦
      owners.getD p 0 == v).map fun p ↦ itemPadHalf k E.length p
  have hreal_bnd : ∀ x ∈ realH, 1 + k ≤ x ∧ x < 1 + k + 3 * E.length := by
    intro x hx
    simp only [realH, List.mem_map, List.mem_filter, List.mem_range] at hx
    rcases hx with ⟨e, ⟨he, _⟩, rfl⟩
    split_ifs <;> simp only [itemRealHalf] <;> omega
  have hpad_bnd : ∀ x ∈ padH, 1 + k + 3 * E.length ≤ x ∧ x < ssCoreItemCount m E d k := by
    intro x hx
    simp only [padH, List.mem_map, List.mem_filter, List.mem_range] at hx
    rcases hx with ⟨p, ⟨hp, _⟩, rfl⟩
    simp only [itemPadHalf, ssCoreItemCount]
    dsimp only [owners] at hp
    omega
  have hreal_nd : realH.Nodup := by
    refine (List.nodup_range.filter _).map_on ?_
    intro e₁ _ e₂ _ heq
    split_ifs at heq <;> simp only [itemRealHalf] at heq <;> omega
  have hpad_nd : padH.Nodup := by
    refine (List.nodup_range.filter _).map_on ?_
    intro p₁ _ p₂ _ heq
    simp only [itemPadHalf] at heq
    omega
  have hdisj : ∀ a ∈ realH, ∀ b ∈ padH, a ≠ b := by
    intro a ha b hb hEq
    subst hEq
    have h1 := (hreal_bnd a ha).2
    have h2 := (hpad_bnd a hb).1
    omega
  refine ⟨List.nodup_append.mpr ⟨hreal_nd, hpad_nd, hdisj⟩, fun x hx ↦ ?_⟩
  rcases List.mem_append.mp hx with hxr | hxp
  · have h1 := hreal_bnd x hxr
    simp only [ssCoreItemCount]
    omega
  · have h2 := hpad_bnd x hxp
    omega

lemma ssActivePrefix_nodup_and_bounds {m : ℕ} {E : List (ℕ × ℕ)} {d k a : ℕ} :
    (ssActivePrefix m E d k a).Nodup ∧
      ∀ x ∈ ssActivePrefix m E d k a, x < ssCoreItemCount m E d k := by
  dsimp only [ssActivePrefix]
  split_ifs with h0 h1 h2 h3 hs
  · -- `a = 0` (`a*`)
    have hq_nd : ((List.range k).map (1 + ·)).Nodup :=
      List.nodup_range.map (fun _ _ h ↦ by omega)
    have h0not : 0 ∉ (List.range k).map (1 + ·) := by simp
    refine ⟨List.nodup_append.mpr ⟨hq_nd, List.nodup_singleton 0, by
      intro x hx y hy hEq; subst hEq; rw [List.mem_singleton.mp hy] at hx; exact h0not hx⟩,
      fun x hx ↦ ?_⟩
    simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hx
    rcases hx with ⟨j, hj, rfl⟩ | rfl <;> simp only [ssCoreItemCount] <;> omega
  · -- Vertex agent `u_v`
    obtain ⟨hvh_nd, hvh_bnd⟩ := vertexHalfEdges_nodup_and_bounds (m := m) (E := E) (d := d)
      (k := k) (v := a - 1)
    have hq_nd : ((List.range k).map (1 + ·)).Nodup :=
      List.nodup_range.map (fun _ _ h ↦ by omega)
    have hdisj1 : ∀ x ∈ vertexHalfEdges m E d k (a - 1),
        ∀ y ∈ (List.range k).map (1 + ·), x ≠ y := by
      intro x hxv y hyq hEq
      subst hEq
      have hlo := (hvh_bnd x hxv).1
      simp only [List.mem_map, List.mem_range] at hyq
      rcases hyq with ⟨j, hj, rfl⟩
      omega
    have hnd12 : (vertexHalfEdges m E d k (a - 1) ++ (List.range k).map (1 + ·)).Nodup :=
      List.nodup_append.mpr ⟨hvh_nd, hq_nd, hdisj1⟩
    have h0not : 0 ∉ vertexHalfEdges m E d k (a - 1) ++ (List.range k).map (1 + ·) := by
      intro hmem
      rcases List.mem_append.mp hmem with hv | hq
      · have := (hvh_bnd 0 hv).1; omega
      · simp at hq
    refine ⟨List.nodup_append.mpr ⟨hnd12, List.nodup_singleton 0, by
      intro x hx y hy hEq; subst hEq; rw [List.mem_singleton.mp hy] at hx; exact h0not hx⟩,
      fun x hx ↦ ?_⟩
    rcases List.mem_append.mp hx with h12 | h0x
    · rcases List.mem_append.mp h12 with hv | hq
      · exact (hvh_bnd x hv).2
      · simp only [List.mem_map, List.mem_range] at hq
        rcases hq with ⟨j, hj, rfl⟩
        simp only [ssCoreItemCount]; omega
    · rw [List.mem_singleton.mp h0x]
      simp only [ssCoreItemCount]; omega
  · -- Real edge agent `w_{e, side}`
    have he : (a - (1 + m)) / 2 < E.length := by omega
    have hside : (a - (1 + m)) % 2 < 2 := Nat.mod_lt _ (by omega)
    refine ⟨by simp [itemRealTop, itemRealHalf]; omega, fun x hx ↦ ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> simp only [itemRealTop, itemRealHalf, ssCoreItemCount] <;>
      omega
  · -- Pad edge agent `pw_{p, 0}`
    have hp : (a - (1 + m + 2 * E.length)) / 2 < (padOwners m E d).length := by omega
    refine ⟨by simp [itemPadTop], fun x hx ↦ ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> simp only [itemPadTop, ssCoreItemCount] <;> omega
  · -- Pad edge agent `pw_{p, 1}`
    have hp : (a - (1 + m + 2 * E.length)) / 2 < (padOwners m E d).length := by omega
    refine ⟨by simp [itemPadTop, itemPadHalf], fun x hx ↦ ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> simp only [itemPadTop, itemPadHalf, ssCoreItemCount] <;>
      omega
  · -- Dummy agent
    refine ⟨List.nodup_singleton 0, fun x hx ↦ ?_⟩
    rw [List.mem_singleton.mp hx]
    simp only [ssCoreItemCount]; omega

lemma zero_mem_ssActivePrefix (m : ℕ) (E : List (ℕ × ℕ)) (d k a : ℕ) :
    0 ∈ ssActivePrefix m E d k a := by
  dsimp only [ssActivePrefix]
  split_ifs <;> simp

/-- Every `isRsdProfileTable m E d k M` is a valid permutation profile table. -/
theorem isRsdProfileTable_valid (m : ℕ) (E : List (ℕ × ℕ)) (d k M : ℕ) :
    isValidProfileTable (isRsdProfileTable m E d k M) = true := by
  rw [isValidProfileTable_eq_true_iff]
  unfold isRsdProfileTable
  intro row hrow
  simp only [List.length_map, List.length_range, List.mem_map, List.mem_range] at hrow ⊢
  rcases hrow with ⟨a, _, rfl⟩
  obtain ⟨hnd, hlt⟩ := ssActivePrefix_nodup_and_bounds (m := m) (E := E) (d := d) (k := k) (a := a)
  exact completeRow_isPermRow hnd fun x hx ↦
    (hlt x hx).trans_le (ssCoreItemCount_le_ssTotalSize m E d k M)

/-- Item `0` (`o*`) is the last element of `ssActivePrefix`, so an item `x` is strictly preferred
to `o*` by agent `a` iff `x ∈ ssActivePrefix m E d k a` and `x ≠ 0`. -/
lemma ssActivePrefix_rank_lt_zero_iff (m : ℕ) (E : List (ℕ × ℕ)) (d k M : ℕ)
    (a x : Fin (ssTotalSize m E d k M)) :
    let P := isRsdProfileTable m E d k M
    let hlen : P.length = ssTotalSize m E d k M := isRsdProfileTable_length m E d k M
    let oStar : Fin P.length := ⟨0, by rw [hlen]; simp [ssTotalSize, ssActiveCount]⟩
    ((profileOfTable P ⟨a.val, hlen.symm ▸ a.isLt⟩).symm ⟨x.val, hlen.symm ▸ x.isLt⟩).val <
        ((profileOfTable P ⟨a.val, hlen.symm ▸ a.isLt⟩).symm oStar).val ↔
      x.val ∈ ssActivePrefix m E d k a.val ∧ x.val ≠ 0 := by
  intro P hlen oStar
  have hP := isRsdProfileTable_valid m E d k M
  rw [profileOfTable_symm_apply_val hP, profileOfTable_symm_apply_val hP]
  have hrow : P[a.val]'(hlen.symm ▸ a.isLt) =
      completeRow (ssTotalSize m E d k M) (ssActivePrefix m E d k a.val) := by
    simp [P, isRsdProfileTable]
  rw [hrow]
  obtain ⟨hnd, _⟩ := ssActivePrefix_nodup_and_bounds (m := m) (E := E) (d := d) (k := k)
    (a := a.val)
  have h0_mem : 0 ∈ ssActivePrefix m E d k a.val := zero_mem_ssActivePrefix m E d k a.val
  have h0_last : (ssActivePrefix m E d k a.val).idxOf 0 =
      (ssActivePrefix m E d k a.val).length - 1 := by
    have hlast_eq : ∀ (l : List ℕ), l.Nodup → (hmem_l : 0 ∈ l) →
        l.getLast (List.ne_nil_of_mem hmem_l) = 0 → l.idxOf 0 = l.length - 1 := by
      intro l hnd_l hmem_l hgl
      have hpos : 0 < l.length := List.length_pos_of_mem hmem_l
      have hidx_lt : l.idxOf 0 < l.length := List.idxOf_lt_length_of_mem hmem_l
      have hget1 : l[l.idxOf 0]'hidx_lt = 0 := List.getElem_idxOf hidx_lt
      have hget2 : l[l.length - 1]'(by omega) = 0 := by
        simpa [List.getLast_eq_getElem] using hgl
      exact (List.Nodup.getElem_inj_iff hnd_l).mp (hget1.trans hget2.symm)
    refine hlast_eq _ hnd h0_mem ?_
    dsimp only [ssActivePrefix]
    split_ifs <;> simp
  dsimp only [oStar]
  rw [completeRow_idxOf_of_mem h0_mem]
  constructor
  · intro hlt_idx
    have hx_mem : x.val ∈ ssActivePrefix m E d k a.val := by
      by_contra hnot
      have hgt := completeRow_idxOf_lt_of_mem_not_mem (N := ssTotalSize m E d k M) h0_mem hnot
      rw [completeRow_idxOf_of_mem h0_mem] at hgt
      omega
    refine ⟨hx_mem, fun hx0 ↦ ?_⟩
    rw [hx0, completeRow_idxOf_of_mem h0_mem] at hlt_idx
    omega
  · rintro ⟨hx_mem, hx0⟩
    rw [completeRow_idxOf_of_mem hx_mem]
    have hx_lt : (ssActivePrefix m E d k a.val).idxOf x.val <
        (ssActivePrefix m E d k a.val).length := List.idxOf_lt_length_of_mem hx_mem
    have hne_idx : (ssActivePrefix m E d k a.val).idxOf x.val ≠
        (ssActivePrefix m E d k a.val).idxOf 0 := fun hEq ↦ by
      have h1 := List.getElem_idxOf hx_lt
      have h2 := List.getElem_idxOf (List.idxOf_lt_length_of_mem h0_mem)
      simp only [hEq] at h1
      exact hx0 (h1.symm.trans h2)
    omega

/-- Dummy agents (`a ≥ ssActiveCount m E d`) rank `o* = 0` at rank `0` (their top choice). -/
lemma ssDummy_top_eq_zero (m : ℕ) (E : List (ℕ × ℕ)) (d k M : ℕ)
    (a : Fin (ssTotalSize m E d k M)) (ha : ssActiveCount m E d ≤ a.val) :
    let P := isRsdProfileTable m E d k M
    let hlen : P.length = ssTotalSize m E d k M := isRsdProfileTable_length m E d k M
    let oStar : Fin P.length := ⟨0, by rw [hlen]; simp [ssTotalSize, ssActiveCount]⟩
    ((profileOfTable P ⟨a.val, hlen.symm ▸ a.isLt⟩).symm oStar).val = 0 := by
  intro P hlen oStar
  have hP := isRsdProfileTable_valid m E d k M
  rw [profileOfTable_symm_apply_val hP]
  have hpref : ssActivePrefix m E d k a.val = [0] := by
    dsimp only [ssActivePrefix]
    simp only [ssActiveCount] at ha
    split_ifs <;> first | rfl | omega
  simp [isRsdProfileTable, hpref, completeRow, oStar]

/-! ### Part 4: Exact Item-Membership Characterizations in `ssActivePrefix` -/

lemma mem_ssActivePrefix_itemQ_of_ne_zero {m : ℕ} {E : List (ℕ × ℕ)} {d k a j : ℕ}
    (hj : j < k) (ha0 : a ≠ 0) (hmem : 1 + j ∈ ssActivePrefix m E d k a) :
    a < 1 + m := by
  by_contra hge
  dsimp only [ssActivePrefix] at hmem
  simp only [ha0, hge, ↓reduceIte] at hmem
  by_cases h2 : a < 1 + m + 2 * E.length
  · simp only [h2, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false,
      itemRealTop, itemRealHalf] at hmem
    rcases hmem with h | h | h <;> omega
  · simp only [h2, ↓reduceIte] at hmem
    by_cases h3 : a < 1 + m + 2 * E.length + 2 * (padOwners m E d).length
    · simp only [h3, ↓reduceIte] at hmem
      split_ifs at hmem
      · simp only [List.mem_cons, List.not_mem_nil, or_false, itemPadTop] at hmem
        rcases hmem with h | h <;> omega
      · simp only [List.mem_cons, List.not_mem_nil, or_false, itemPadTop, itemPadHalf] at hmem
        rcases hmem with h | h | h <;> omega
    · simp only [h3, ↓reduceIte, List.mem_singleton] at hmem
      omega

lemma mem_ssActivePrefix_itemRealTop {m : ℕ} {E : List (ℕ × ℕ)} {d k a e : ℕ}
    (he : e < E.length) (hmem : itemRealTop k e ∈ ssActivePrefix m E d k a) :
    a = 1 + m + 2 * e ∨ a = 1 + m + 2 * e + 1 := by
  dsimp only [ssActivePrefix] at hmem
  split_ifs at hmem with h0 h1 h2 h3 hs
  · simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_singleton,
      itemRealTop] at hmem
    rcases hmem with ⟨j, hj, hEq⟩ | hEq <;> omega
  · simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hmem
    rcases hmem with (hvh | ⟨j, hj, hEq⟩) | hEq
    · unfold vertexHalfEdges at hvh
      simp only [List.mem_append, List.mem_map, List.mem_filter, List.mem_range] at hvh
      rcases hvh with ⟨e', _, hEq⟩ | ⟨q', _, hEq⟩
      · split_ifs at hEq <;> simp only [itemRealHalf, itemRealTop] at hEq <;> omega
      · simp only [itemPadHalf, itemRealTop] at hEq; omega
    · simp only [itemRealTop] at hEq; omega
    · simp only [itemRealTop] at hEq; omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false, itemRealTop, itemRealHalf] at hmem
    have hmod : (a - (1 + m)) % 2 < 2 := Nat.mod_lt _ (by omega)
    rcases hmem with hEq | hEq | hEq <;> omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false, itemPadTop, itemRealTop] at hmem
    rcases hmem with hEq | hEq <;> omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false, itemPadTop, itemPadHalf,
      itemRealTop] at hmem
    rcases hmem with hEq | hEq | hEq <;> omega
  · simp only [List.mem_singleton, itemRealTop] at hmem; omega

lemma mem_ssActivePrefix_itemRealHalf {m : ℕ} {E : List (ℕ × ℕ)} {d k a e side : ℕ}
    (he : e < E.length) (hside : side < 2)
    (hmem : itemRealHalf k e side ∈ ssActivePrefix m E d k a) :
    a = 1 + m + 2 * e + side ∨
      (1 ≤ a ∧ a < 1 + m ∧
        ((side = 0 ∧ (E.getD e (0, 0)).1 = a - 1) ∨
         (side = 1 ∧ (E.getD e (0, 0)).1 ≠ a - 1 ∧ (E.getD e (0, 0)).2 = a - 1))) := by
  dsimp only [ssActivePrefix] at hmem
  split_ifs at hmem with h0 h1 h2 h3 hs
  · simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_singleton,
      itemRealHalf] at hmem
    rcases hmem with ⟨j, hj, hEq⟩ | hEq <;> omega
  · right
    refine ⟨by omega, h1, ?_⟩
    simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hmem
    rcases hmem with (hvh | ⟨j, hj, hEq⟩) | hEq
    · unfold vertexHalfEdges at hvh
      simp only [List.mem_append, List.mem_map, List.mem_filter, List.mem_range,
        Bool.or_eq_true, beq_iff_eq] at hvh
      rcases hvh with ⟨e', ⟨_, hinc'⟩, hEq⟩ | ⟨q', _, hEq⟩
      · by_cases h1v : (E.getD e' (0, 0)).1 = a - 1
        · simp only [h1v, ↓reduceIte, itemRealHalf] at hEq
          have hee' : e' = e := by omega
          subst hee'
          exact Or.inl ⟨by omega, h1v⟩
        · simp only [h1v, ↓reduceIte, itemRealHalf] at hEq
          have hee' : e' = e := by omega
          subst hee'
          exact Or.inr ⟨by omega, h1v, hinc'.resolve_left h1v⟩
      · simp only [itemPadHalf, itemRealHalf] at hEq; omega
    · simp only [itemRealHalf] at hEq; omega
    · simp only [itemRealHalf] at hEq; omega
  · left
    simp only [List.mem_cons, List.not_mem_nil, or_false, itemRealTop, itemRealHalf] at hmem
    have hmod : (a - (1 + m)) % 2 < 2 := Nat.mod_lt _ (by omega)
    rcases hmem with hEq | hEq | hEq <;> omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false, itemPadTop, itemRealHalf] at hmem
    rcases hmem with hEq | hEq <;> omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false, itemPadTop, itemPadHalf,
      itemRealHalf] at hmem
    rcases hmem with hEq | hEq | hEq <;> omega
  · simp only [List.mem_singleton, itemRealHalf] at hmem; omega

lemma mem_ssActivePrefix_itemPadTop {m : ℕ} {E : List (ℕ × ℕ)} {d k a q : ℕ}
    (hmem : itemPadTop k E.length q ∈ ssActivePrefix m E d k a) :
    a = 1 + m + 2 * E.length + 2 * q ∨ a = 1 + m + 2 * E.length + 2 * q + 1 := by
  dsimp only [ssActivePrefix] at hmem
  split_ifs at hmem with h0 h1 h2 h3 hs
  · simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_singleton,
      itemPadTop] at hmem
    rcases hmem with ⟨j, hj, hEq⟩ | hEq <;> omega
  · simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hmem
    rcases hmem with (hvh | ⟨j, hj, hEq⟩) | hEq
    · unfold vertexHalfEdges at hvh
      simp only [List.mem_append, List.mem_map, List.mem_filter, List.mem_range] at hvh
      rcases hvh with ⟨e', ⟨he', _⟩, hEq⟩ | ⟨q', _, hEq⟩
      · split_ifs at hEq <;> simp only [itemRealHalf, itemPadTop] at hEq <;> omega
      · simp only [itemPadHalf, itemPadTop] at hEq; omega
    · simp only [itemPadTop] at hEq; omega
    · simp only [itemPadTop] at hEq; omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false, itemRealTop, itemRealHalf,
      itemPadTop] at hmem
    have he : (a - (1 + m)) / 2 < E.length := by omega
    have hmod : (a - (1 + m)) % 2 < 2 := Nat.mod_lt _ (by omega)
    rcases hmem with hEq | hEq | hEq <;> omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false, itemPadTop] at hmem
    rcases hmem with hEq | hEq
    · left; omega
    · omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false, itemPadTop, itemPadHalf] at hmem
    have hmod : (a - (1 + m + 2 * E.length)) % 2 < 2 := Nat.mod_lt _ (by omega)
    rcases hmem with hEq | hEq | hEq
    · right; omega
    · omega
    · omega
  · simp only [List.mem_singleton, itemPadTop] at hmem; omega

lemma mem_ssActivePrefix_itemPadHalf {m : ℕ} {E : List (ℕ × ℕ)} {d k a q : ℕ}
    (hmem : itemPadHalf k E.length q ∈ ssActivePrefix m E d k a) :
    a = 1 + m + 2 * E.length + 2 * q + 1 ∨
      (1 ≤ a ∧ a < 1 + m ∧ (padOwners m E d).getD q 0 = a - 1) := by
  dsimp only [ssActivePrefix] at hmem
  split_ifs at hmem with h0 h1 h2 h3 hs
  · simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_singleton,
      itemPadHalf] at hmem
    rcases hmem with ⟨j, hj, hEq⟩ | hEq <;> omega
  · right
    refine ⟨by omega, h1, ?_⟩
    simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_singleton] at hmem
    rcases hmem with (hvh | ⟨j, hj, hEq⟩) | hEq
    · unfold vertexHalfEdges at hvh
      simp only [List.mem_append, List.mem_map, List.mem_filter, List.mem_range,
        beq_iff_eq] at hvh
      rcases hvh with ⟨e', ⟨he', _⟩, hEq⟩ | ⟨q', ⟨_, hown'⟩, hEq⟩
      · split_ifs at hEq <;> simp only [itemRealHalf, itemPadHalf] at hEq <;> omega
      · simp only [itemPadHalf] at hEq
        have hqq' : q' = q := by omega
        exact hqq' ▸ hown'
    · simp only [itemPadHalf] at hEq; omega
    · simp only [itemPadHalf] at hEq; omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false, itemRealTop, itemRealHalf,
      itemPadHalf] at hmem
    have he : (a - (1 + m)) / 2 < E.length := by omega
    have hmod : (a - (1 + m)) % 2 < 2 := Nat.mod_lt _ (by omega)
    rcases hmem with hEq | hEq | hEq <;> omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false, itemPadTop, itemPadHalf] at hmem
    rcases hmem with hEq | hEq <;> omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false, itemPadTop, itemPadHalf] at hmem
    have hmod : (a - (1 + m + 2 * E.length)) % 2 < 2 := Nat.mod_lt _ (by omega)
    rcases hmem with hEq | hEq | hEq
    · omega
    · left; omega
    · omega
  · simp only [List.mem_singleton, itemPadHalf] at hmem; omega

end Papers.arxiv_2405_14316
