module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José L. Ramírez, Diego Villamizar,
   "Counting Colored Tilings on Grids and Graphs", arXiv:2406.16415 (v1),
   https://arxiv.org/abs/2406.16415v1 (EPTCS 403, 2024, pp. 164–168,
   doi:10.4204/EPTCS.403.33). Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_16415.PrismDecomposition

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Bicolored Tilings of $2 \times n$ Grids

This module formalizes the generating-function identity, series expansion, and specific tiling
counts from Section 1 (Introduction) of José L. Ramírez and Diego Villamizar, *Counting Colored
Tilings on Grids and Graphs* (`arXiv:2406.16415v1`), for $2$-colored tilings of $2 \times n$ grids
$L_{2,n} = P_2 \mathbin{\square} P_n$:

$$
  C_2^{(2)}(x, y) = \sum_{n, i \ge 1} c_{2,2}(n, i) x^n y^i
    = \frac{2 x y \bigl(1 + y - x (1 - y) (1 - 2 y)\bigr)}
           {1 - x (2 + y + y^2) + x^2 (1 - y) \bigl(1 - 5 y^2 - 2 y (1 - 2 y)\bigr)}.
$$

Using `SimpleGraph.pathGraph_two_eq_top` ($P_2 = K_2$), this follows directly from the general
prism slice decomposition in `Papers.arxiv_2406_16415.PrismDecomposition`.

## Main declarations

- `isMonoLastSlice`: predicate for a prism coloring to have a monochromatic final slice.
- `grid2MonoPoly`, `grid2BiPoly`: slice polynomials $U_n(y)$ and $V_n(y)$
  for $2 \times n$ bicolored grids with monochromatic / bichromatic final column.
- `Papers.arxiv_2406_16415.grid2GenFunDenom`, `Papers.arxiv_2406_16415.grid2GenFunNumer`,
  `Papers.arxiv_2406_16415.isUnit_grid2GenFunDenom`: numerator and unit denominator of the Section 1
  generating function.
- `grid2GenFun_mul_denom`, `grid2GenFun_eq_mul_inv`: closed-form rational
  generating function for $C_2^{(2)}(x, y)$ in `PowerSeries (Polynomial ℤ)`.
- `grid2GenFun_coeff_one` .. `grid2GenFun_coeff_four`: explicit series
  expansion of $C_2^{(2)}(x, y)$ through $O(x^5)$.
- `Papers.arxiv_2406_16415.grid2Count_three_four`, `Papers.arxiv_2406_16415.grid2Count_four_four`,
  `grid2Count_four_four_ne_twelve`: exact counts $c_{2,2}(3, 4) = 12$ (Figure 1) and
  $c_{2,2}(4, 4) = 56 \ne 12$.

## Source correspondence

- `example.tex` (`arXiv:2406.16415v1`), Section 1 (lines 57–74):
  `Papers.arxiv_2406_16415.grid2GenFun_mul_denom`, `Papers.arxiv_2406_16415.grid2GenFun_eq_mul_inv`,
  `Papers.arxiv_2406_16415.grid2GenFun_coeff_one`–`Papers.arxiv_2406_16415.grid2GenFun_coeff_four`,
  `Papers.arxiv_2406_16415.grid2Count_three_four`, `Papers.arxiv_2406_16415.grid2Count_four_four`.

## Formalization notes

Section 1 prose (line 57) writes $n = 4$ where Figure 1 (`\label{Fig2}`) and the bold series term
$12 y^4 x^3$ refer to $n = 3$; documented in `README.md#formalization-notes` and witnessed by
`grid2Count_three_four` and `grid2Count_four_four_ne_twelve`.
-/

@[expose] public section

namespace Papers.arxiv_2406_16415

open SimpleGraph

section LastSlicePredicate

/-- Predicate indicating that a coloring of `Fin m × Fin (n + 1)` has a monochromatic final slice.
-/
def isMonoLastSlice {m k n : ℕ} (c : (Fin m × Fin (n + 1)) → Fin k) : Prop :=
  (sliceColors (lastSliceColoring c)).card = 1

/-- Definitional unfolding of `SimpleGraph.isMonoLastSlice`. -/
lemma isMonoLastSlice_def {m k n : ℕ} (c : (Fin m × Fin (n + 1)) → Fin k) :
    isMonoLastSlice c ↔ (sliceColors (lastSliceColoring c)).card = 1 := Iff.rfl

/-- Decidability of `SimpleGraph.isMonoLastSlice`. -/
instance instDecidablePredIsMonoLastSlice {m k n : ℕ} :
    DecidablePred (@isMonoLastSlice m k n) :=
  fun _ ↦ inferInstanceAs (Decidable (_ = 1))

/-- Helper: two polynomials of degree at most $2$ in `Polynomial ℤ` are equal if their coefficients
at $0, 1, 2$ agree and both vanish in degree $\ge 3$. -/
lemma poly_eq_of_deg_le_two {p q : Polynomial ℤ}
    (h0 : p.coeff 0 = q.coeff 0) (h1 : p.coeff 1 = q.coeff 1) (h2 : p.coeff 2 = q.coeff 2)
    (hp : ∀ d, 3 ≤ d → p.coeff d = 0) (hq : ∀ d, 3 ≤ d → q.coeff d = 0) : p = q := by
  ext d
  rcases d with _ | _ | _ | d
  · exact h0
  · exact h1
  · exact h2
  · rw [hp (d + 3) (by omega), hq (d + 3) (by omega)]

/-- Helper: construct a coupled linear power-series identity
$F = c \cdot X \cdot y^r + a_1 \cdot X \cdot G + a_2 \cdot X \cdot H$ from base value $F_1 = c y^r$
and step $F_{n+2} = a_1 G_{n+1} + a_2 H_{n+1}$. -/
lemma powerSeries_mk_linear_eq {F G H : ℕ → Polynomial ℤ} (hF0 : F 0 = 0) (hG0 : G 0 = 0)
    (hH0 : H 0 = 0) (b a₁ a₂ : Polynomial ℤ) (hF1 : F 1 = b)
    (hFstep : ∀ n, F (n + 2) = a₁ * G (n + 1) + a₂ * H (n + 1)) :
    PowerSeries.mk F =
      PowerSeries.C b * PowerSeries.X +
        PowerSeries.C a₁ * PowerSeries.X * PowerSeries.mk G +
        PowerSeries.C a₂ * PowerSeries.X * PowerSeries.mk H := by
  ext n
  cases n with
  | zero =>
    simp [hF0]
  | succ n =>
    cases n with
    | zero =>
      simp [hF1, hG0, hH0, mul_assoc]
    | succ n =>
      simp [hFstep n, mul_assoc]

end LastSlicePredicate

section GridTwoByN

/-- Slice polynomial $U_n(y)$ for $2$-colored tilings of $L_{2, n} = P_2 \mathbin{\square} P_n$
with a monochromatic last column (defined for $n \ge 1$). -/
noncomputable def grid2MonoPoly : ℕ → Polynomial ℤ
  | 0 => 0
  | n + 1 =>
    ∑ c ∈ Finset.univ.filter fun c : (Fin 2 × Fin (n + 1)) → Fin 2 ↦ isMonoLastSlice c,
      Polynomial.X ^ Nat.card
        (monoSubgraph (completeGraph (Fin 2) □ pathGraph (n + 1)) c).ConnectedComponent

/-- Slice polynomial $V_n(y)$ for $2$-colored tilings of $L_{2, n} = P_2 \mathbin{\square} P_n$
with a bichromatic last column (defined for $n \ge 1$). -/
noncomputable def grid2BiPoly : ℕ → Polynomial ℤ
  | 0 => 0
  | n + 1 =>
    ∑ c ∈ Finset.univ.filter fun c : (Fin 2 × Fin (n + 1)) → Fin 2 ↦ ¬isMonoLastSlice c,
      Polynomial.X ^ Nat.card
        (monoSubgraph (completeGraph (Fin 2) □ pathGraph (n + 1)) c).ConnectedComponent

/-- At $n = 0$, `grid2MonoPoly 0 = 0`. -/
@[simp, grind =] lemma grid2MonoPoly_zero : grid2MonoPoly 0 = 0 := rfl

/-- At $n = 0$, `grid2BiPoly 0 = 0`. -/
@[simp, grind =] lemma grid2BiPoly_zero : grid2BiPoly 0 = 0 := rfl

/-- For every $n \ge 1$, the slice polynomial of $P_2 \mathbin{\square} P_n$ splits as
$U_n(y) + V_n(y)$, using `pathGraph 2 = completeGraph (Fin 2)`. -/
theorem coloredTilingPoly_grid2_eq_add (n : ℕ) :
    coloredTilingPoly (pathGraph 2) 2 (n + 1) =
      grid2MonoPoly (n + 1) + grid2BiPoly (n + 1) := by
  rw [pathGraph_two_eq_top, ← completeGraph_eq_top, coloredTilingPoly_eq_sum_colorings,
    grid2MonoPoly, grid2BiPoly]
  exact (Finset.sum_filter_add_sum_filter_not Finset.univ isMonoLastSlice _).symm

/-- Explicit transfer polynomial for $P_2 = K_2$ to monochromatic next columns. -/
private lemma grid2_mono_transfer_exact (g : Fin 2 → Fin 2) :
    ∑ f ∈ Finset.univ.filter fun f : Fin 2 → Fin 2 ↦ (sliceColors f).card = 1,
        (Polynomial.X : Polynomial ℤ) ^ newSliceComponents g f =
      if (sliceColors g).card = 1 then 1 + Polynomial.X else 2 := by
  have hg : g = ![g 0, g 1] := by funext i; fin_cases i <;> rfl
  rw [hg]
  generalize g 0 = a; generalize g 1 = b
  have hle : ∀ (x y : Fin 2) (f : Fin 2 → Fin 2),
      newSliceComponents (![x, y] : Fin 2 → Fin 2) f ≤ 2 := by decide
  have hrhs0 : ∀ p : Prop, [Decidable p] →
      (if p then (1 + Polynomial.X : Polynomial ℤ) else 2).coeff 0 = if p then 1 else 2 := by
    intro p _; split_ifs <;> simp [Polynomial.coeff_X]
  have hrhs1 : ∀ p : Prop, [Decidable p] →
      (if p then (1 + Polynomial.X : Polynomial ℤ) else 2).coeff 1 = if p then 1 else 0 := by
    intro p _; split_ifs <;> simp [Polynomial.coeff_one, Polynomial.coeff_X]
  have hrhs2 : ∀ p : Prop, [Decidable p] →
      (if p then (1 + Polynomial.X : Polynomial ℤ) else 2).coeff 2 = 0 := by
    intro p _; split_ifs <;> simp [Polynomial.coeff_one, Polynomial.coeff_X]
  apply poly_eq_of_deg_le_two
  · rw [hrhs0, ← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_X_pow, eq_comm (a := (0 : ℕ))]
    fin_cases a <;> fin_cases b <;> decide
  · rw [hrhs1, ← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_X_pow, eq_comm (a := (1 : ℕ))]
    fin_cases a <;> fin_cases b <;> decide
  · rw [hrhs2, ← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_X_pow, eq_comm (a := (2 : ℕ))]
    fin_cases a <;> fin_cases b <;> decide
  · intro d hd
    rw [← Polynomial.lcoeff_apply, map_sum]
    refine Finset.sum_eq_zero fun f _ ↦ ?_
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_X_pow, ite_eq_right_iff, one_ne_zero]
    have := hle a b f; omega
  · intro d hd
    rcases d with _ | _ | _ | d
    · omega
    · omega
    · omega
    · split_ifs <;> simp [Polynomial.coeff_one, Polynomial.coeff_X]

/-- Explicit transfer polynomial for $P_2 = K_2$ to bichromatic next columns. -/
private lemma grid2_bi_transfer_exact (g : Fin 2 → Fin 2) :
    ∑ f ∈ Finset.univ.filter fun f : Fin 2 → Fin 2 ↦ ¬((sliceColors f).card = 1),
        (Polynomial.X : Polynomial ℤ) ^ newSliceComponents g f =
      if (sliceColors g).card = 1 then 2 * Polynomial.X else 1 + Polynomial.X ^ 2 := by
  have hg : g = ![g 0, g 1] := by funext i; fin_cases i <;> rfl
  rw [hg]
  generalize g 0 = a; generalize g 1 = b
  have hle : ∀ (x y : Fin 2) (f : Fin 2 → Fin 2),
      newSliceComponents (![x, y] : Fin 2 → Fin 2) f ≤ 2 := by decide
  have hrhs0 : ∀ p : Prop, [Decidable p] →
      (if p then (2 * Polynomial.X : Polynomial ℤ) else 1 + Polynomial.X ^ 2).coeff 0 =
        if p then 0 else 1 := by
    intro p _; split_ifs <;> simp [Polynomial.coeff_X]
  have hrhs1 : ∀ p : Prop, [Decidable p] →
      (if p then (2 * Polynomial.X : Polynomial ℤ) else 1 + Polynomial.X ^ 2).coeff 1 =
        if p then 2 else 0 := by
    intro p _; split_ifs <;> simp [Polynomial.coeff_one, Polynomial.coeff_X]
  have hrhs2 : ∀ p : Prop, [Decidable p] →
      (if p then (2 * Polynomial.X : Polynomial ℤ) else 1 + Polynomial.X ^ 2).coeff 2 =
        if p then 0 else 1 := by
    intro p _; split_ifs <;> simp [Polynomial.coeff_one, Polynomial.coeff_X]
  apply poly_eq_of_deg_le_two
  · rw [hrhs0, ← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_X_pow, eq_comm (a := (0 : ℕ))]
    fin_cases a <;> fin_cases b <;> decide
  · rw [hrhs1, ← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_X_pow, eq_comm (a := (1 : ℕ))]
    fin_cases a <;> fin_cases b <;> decide
  · rw [hrhs2, ← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_X_pow, eq_comm (a := (2 : ℕ))]
    fin_cases a <;> fin_cases b <;> decide
  · intro d hd
    rw [← Polynomial.lcoeff_apply, map_sum]
    refine Finset.sum_eq_zero fun f _ ↦ ?_
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_X_pow, ite_eq_right_iff, one_ne_zero]
    have := hle a b f; omega
  · intro d hd
    rcases d with _ | _ | _ | d
    · omega
    · omega
    · omega
    · split_ifs <;> simp [Polynomial.coeff_one, Polynomial.coeff_X]

/-- Base case $U_1(y) = 2 y$. -/
theorem grid2MonoPoly_one : grid2MonoPoly 1 = 2 * Polynomial.X := by
  rw [grid2MonoPoly, Finset.sum_filter]
  let e : (Fin 2 → Fin 2) ≃ ((Fin 2 × Fin 1) → Fin 2) :=
    { toFun := fun f p ↦ f p.1
      invFun := fun c v ↦ c (v, 0)
      left_inv := fun _ ↦ rfl
      right_inv := fun c ↦ by funext ⟨v, j⟩; rw [Subsingleton.elim j 0] }
  rw [← Fintype.sum_equiv e (fun f ↦
      if isMonoLastSlice (e f) then
        Polynomial.X ^ Nat.card
          (monoSubgraph (completeGraph (Fin 2) □ pathGraph 1) (e f)).ConnectedComponent
      else 0) _ (fun _ ↦ rfl)]
  have hterm : ∀ f : Fin 2 → Fin 2,
      (if isMonoLastSlice (e f) then
        (Polynomial.X : Polynomial ℤ) ^ Nat.card
          (monoSubgraph (completeGraph (Fin 2) □ pathGraph 1) (e f)).ConnectedComponent
      else 0) =
      if (sliceColors f).card = 1 then Polynomial.X else 0 := by
    intro f
    rw [card_monoComponents_completeGraph_boxProd_one]
    change (if (sliceColors f).card = 1 then (Polynomial.X : Polynomial ℤ) ^ (sliceColors f).card
      else 0) = _
    split_ifs with h
    · rw [h, pow_one]
    · rfl
  simp_rw [hterm]
  rw [← Finset.sum_filter, Finset.sum_const]
  have hcard : (Finset.univ.filter fun f : Fin 2 → Fin 2 ↦ (sliceColors f).card = 1).card = 2 := by
    decide
  rw [hcard]
  simp [two_mul]

/-- Base case $V_1(y) = 2 y^2$. -/
theorem grid2BiPoly_one : grid2BiPoly 1 = 2 * Polynomial.X ^ 2 := by
  rw [grid2BiPoly, Finset.sum_filter]
  let e : (Fin 2 → Fin 2) ≃ ((Fin 2 × Fin 1) → Fin 2) :=
    { toFun := fun f p ↦ f p.1
      invFun := fun c v ↦ c (v, 0)
      left_inv := fun _ ↦ rfl
      right_inv := fun c ↦ by funext ⟨v, j⟩; rw [Subsingleton.elim j 0] }
  rw [← Fintype.sum_equiv e (fun f ↦
      if ¬isMonoLastSlice (e f) then
        Polynomial.X ^ Nat.card
          (monoSubgraph (completeGraph (Fin 2) □ pathGraph 1) (e f)).ConnectedComponent
      else 0) _ (fun _ ↦ rfl)]
  have hterm : ∀ f : Fin 2 → Fin 2,
      (if ¬isMonoLastSlice (e f) then
        (Polynomial.X : Polynomial ℤ) ^ Nat.card
          (monoSubgraph (completeGraph (Fin 2) □ pathGraph 1) (e f)).ConnectedComponent
      else 0) =
      if ¬((sliceColors f).card = 1) then Polynomial.X ^ 2 else 0 := by
    intro f
    rw [card_monoComponents_completeGraph_boxProd_one]
    change (if ¬((sliceColors f).card = 1) then (Polynomial.X : Polynomial ℤ) ^ (sliceColors f).card
      else 0) = _
    by_cases h : (sliceColors f).card = 1
    · simp [h]
    · have h2 : (sliceColors f).card = 2 := by
        have h1 : 1 ≤ (sliceColors f).card :=
          Finset.one_le_card.mpr ⟨f 0, mem_sliceColors_iff.mpr ⟨0, rfl⟩⟩
        have hle : (sliceColors f).card ≤ (Finset.univ : Finset (Fin 2)).card :=
          Finset.card_le_card (Finset.subset_univ _)
        have hu : (Finset.univ : Finset (Fin 2)).card = 2 := by decide
        omega
      simp [h2]
  simp_rw [hterm]
  rw [← Finset.sum_filter, Finset.sum_const]
  have hcard :
      (Finset.univ.filter fun f : Fin 2 → Fin 2 ↦ ¬((sliceColors f).card = 1)).card = 2 := by
    decide
  rw [hcard]
  simp [two_mul]

/-- Recurrence $U_{n+2}(y) = (1 + y) U_{n+1}(y) + 2 V_{n+1}(y)$. -/
theorem grid2MonoPoly_succ_succ (n : ℕ) :
    grid2MonoPoly (n + 2) =
      (1 + Polynomial.X) * grid2MonoPoly (n + 1) + 2 * grid2BiPoly (n + 1) := by
  rw [grid2MonoPoly, Finset.sum_filter]
  rw [Fintype.sum_equiv (prismColoringSuccEquiv 2 2 (n + 1)) _
    (fun p : (((Fin 2 × Fin (n + 1)) → Fin 2) × (Fin 2 → Fin 2)) ↦
      if (sliceColors p.2).card = 1 then
        (Polynomial.X : Polynomial ℤ) ^
          (Nat.card
              (monoSubgraph (completeGraph (Fin 2) □ pathGraph (n + 1)) p.1).ConnectedComponent +
            newSliceComponents (lastSliceColoring p.1) p.2)
      else 0)]
  · rw [Fintype.sum_prod_type]
    have hinner : ∀ c : (Fin 2 × Fin (n + 1)) → Fin 2,
        ∑ f : Fin 2 → Fin 2,
          (if (sliceColors f).card = 1 then
            (Polynomial.X : Polynomial ℤ) ^
              (Nat.card (monoSubgraph (completeGraph (Fin 2) □ pathGraph (n + 1))
                  c).ConnectedComponent +
                newSliceComponents (lastSliceColoring c) f)
          else 0) =
        (Polynomial.X : Polynomial ℤ) ^
            Nat.card
              (monoSubgraph (completeGraph (Fin 2) □ pathGraph (n + 1)) c).ConnectedComponent *
          (if isMonoLastSlice c then 1 + Polynomial.X else 2) := by
      intro c
      simp only [isMonoLastSlice_def]
      rw [← grid2_mono_transfer_exact (lastSliceColoring c), Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      split_ifs <;> simp [pow_add]
    simp_rw [hinner]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun c : (Fin 2 × Fin (n + 1)) → Fin 2 ↦ isMonoLastSlice c)]
    have h1 :
        ∑ c ∈ Finset.univ.filter (fun c : (Fin 2 × Fin (n + 1)) → Fin 2 ↦ isMonoLastSlice c),
            (Polynomial.X : Polynomial ℤ) ^
              Nat.card
                (monoSubgraph (completeGraph (Fin 2) □ pathGraph (n + 1)) c).ConnectedComponent *
              (if isMonoLastSlice c then 1 + Polynomial.X else 2) =
          (1 + Polynomial.X) * grid2MonoPoly (n + 1) := by
      rw [grid2MonoPoly, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c hc ↦ ?_
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_filter.mp hc).2 h, mul_comm]
    have h2 :
        ∑ c ∈ Finset.univ.filter (fun c : (Fin 2 × Fin (n + 1)) → Fin 2 ↦ ¬isMonoLastSlice c),
            (Polynomial.X : Polynomial ℤ) ^
              Nat.card
                (monoSubgraph (completeGraph (Fin 2) □ pathGraph (n + 1)) c).ConnectedComponent *
              (if isMonoLastSlice c then 1 + Polynomial.X else 2) =
          2 * grid2BiPoly (n + 1) := by
      rw [grid2BiPoly, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c hc ↦ ?_
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_filter.mp hc).2, mul_comm]
    rw [h1, h2]
  · intro c
    have hrec := card_monoComponents_completeGraph_boxProd_snoc
      (initPrismColoring c) (lastSliceColoring c)
    have hsnoc : snocPrismColoring (initPrismColoring c) (lastSliceColoring c) = c :=
      (prismColoringSuccEquiv 2 2 (n + 1)).left_inv c
    rw [hsnoc] at hrec
    simp only [prismColoringSuccEquiv_apply, isMonoLastSlice_def, hrec]
    rfl

/-- Recurrence $V_{n+2}(y) = 2 y U_{n+1}(y) + (1 + y^2) V_{n+1}(y)$. -/
theorem grid2BiPoly_succ_succ (n : ℕ) :
    grid2BiPoly (n + 2) =
      2 * Polynomial.X * grid2MonoPoly (n + 1) + (1 + Polynomial.X ^ 2) * grid2BiPoly (n + 1) := by
  rw [grid2BiPoly, Finset.sum_filter]
  rw [Fintype.sum_equiv (prismColoringSuccEquiv 2 2 (n + 1)) _
    (fun p : (((Fin 2 × Fin (n + 1)) → Fin 2) × (Fin 2 → Fin 2)) ↦
      if ¬((sliceColors p.2).card = 1) then
        (Polynomial.X : Polynomial ℤ) ^
          (Nat.card
              (monoSubgraph (completeGraph (Fin 2) □ pathGraph (n + 1)) p.1).ConnectedComponent +
            newSliceComponents (lastSliceColoring p.1) p.2)
      else 0)]
  · rw [Fintype.sum_prod_type]
    have hinner : ∀ c : (Fin 2 × Fin (n + 1)) → Fin 2,
        ∑ f : Fin 2 → Fin 2,
          (if ¬((sliceColors f).card = 1) then
            (Polynomial.X : Polynomial ℤ) ^
              (Nat.card (monoSubgraph (completeGraph (Fin 2) □ pathGraph (n + 1))
                  c).ConnectedComponent +
                newSliceComponents (lastSliceColoring c) f)
          else 0) =
        (Polynomial.X : Polynomial ℤ) ^
            Nat.card
              (monoSubgraph (completeGraph (Fin 2) □ pathGraph (n + 1)) c).ConnectedComponent *
          (if isMonoLastSlice c then 2 * Polynomial.X else 1 + Polynomial.X ^ 2) := by
      intro c
      simp only [isMonoLastSlice_def]
      rw [← grid2_bi_transfer_exact (lastSliceColoring c), Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      split_ifs <;> simp [pow_add]
    simp_rw [hinner]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun c : (Fin 2 × Fin (n + 1)) → Fin 2 ↦ isMonoLastSlice c)]
    have h1 :
        ∑ c ∈ Finset.univ.filter (fun c : (Fin 2 × Fin (n + 1)) → Fin 2 ↦ isMonoLastSlice c),
            (Polynomial.X : Polynomial ℤ) ^
              Nat.card
                (monoSubgraph (completeGraph (Fin 2) □ pathGraph (n + 1)) c).ConnectedComponent *
              (if isMonoLastSlice c then 2 * Polynomial.X else 1 + Polynomial.X ^ 2) =
          2 * Polynomial.X * grid2MonoPoly (n + 1) := by
      rw [grid2MonoPoly, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c hc ↦ ?_
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_filter.mp hc).2 h, mul_comm]
    have h2 :
        ∑ c ∈ Finset.univ.filter (fun c : (Fin 2 × Fin (n + 1)) → Fin 2 ↦ ¬isMonoLastSlice c),
            (Polynomial.X : Polynomial ℤ) ^
              Nat.card
                (monoSubgraph (completeGraph (Fin 2) □ pathGraph (n + 1)) c).ConnectedComponent *
              (if isMonoLastSlice c then 2 * Polynomial.X else 1 + Polynomial.X ^ 2) =
          (1 + Polynomial.X ^ 2) * grid2BiPoly (n + 1) := by
      rw [grid2BiPoly, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c hc ↦ ?_
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_filter.mp hc).2, mul_comm]
    rw [h1, h2]
  · intro c
    have hrec := card_monoComponents_completeGraph_boxProd_snoc
      (initPrismColoring c) (lastSliceColoring c)
    have hsnoc : snocPrismColoring (initPrismColoring c) (lastSliceColoring c) = c :=
      (prismColoringSuccEquiv 2 2 (n + 1)).left_inv c
    rw [hsnoc] at hrec
    simp only [prismColoringSuccEquiv_apply, isMonoLastSlice_def, hrec]
    rfl

/-- The denominator series of the generating function for $2$-colored tilings of $2 \times n$
grids: $1 - x(2 + y + y^2) + x^2(1 - y)(1 - 5y^2 - 2y(1 - 2y))$. -/
noncomputable def grid2GenFunDenom : PowerSeries (Polynomial ℤ) :=
  let x : PowerSeries (Polynomial ℤ) := PowerSeries.X
  let y : PowerSeries (Polynomial ℤ) := PowerSeries.C Polynomial.X
  1 - x * (2 + y + y ^ 2) + x ^ 2 * (1 - y) * (1 - 5 * y ^ 2 - 2 * y * (1 - 2 * y))

/-- The numerator series of the generating function for $2$-colored tilings of $2 \times n$ grids:
$2 x y (1 + y - x (1 - y) (1 - 2 y))$. -/
noncomputable def grid2GenFunNumer : PowerSeries (Polynomial ℤ) :=
  let x : PowerSeries (Polynomial ℤ) := PowerSeries.X
  let y : PowerSeries (Polynomial ℤ) := PowerSeries.C Polynomial.X
  2 * x * y * (1 + y - x * (1 - y) * (1 - 2 * y))

/-- Definitional unfolding of `SimpleGraph.grid2GenFunDenom`. -/
lemma grid2GenFunDenom_def :
    grid2GenFunDenom =
      1 - PowerSeries.X * (2 + PowerSeries.C Polynomial.X + (PowerSeries.C Polynomial.X) ^ 2) +
        PowerSeries.X ^ 2 * (1 - PowerSeries.C Polynomial.X) *
          (1 - 5 * (PowerSeries.C Polynomial.X) ^ 2 -
            2 * PowerSeries.C Polynomial.X * (1 - 2 * PowerSeries.C Polynomial.X)) := rfl

/-- Definitional unfolding of `SimpleGraph.grid2GenFunNumer`. -/
lemma grid2GenFunNumer_def :
    grid2GenFunNumer =
      2 * PowerSeries.X * PowerSeries.C Polynomial.X *
        (1 + PowerSeries.C Polynomial.X -
          PowerSeries.X * (1 - PowerSeries.C Polynomial.X) *
            (1 - 2 * PowerSeries.C Polynomial.X)) := rfl

/-- The denominator `SimpleGraph.grid2GenFunDenom` has constant term $1$, hence is a unit in
`PowerSeries (Polynomial ℤ)`. -/
theorem isUnit_grid2GenFunDenom : IsUnit grid2GenFunDenom := by
  rw [PowerSeries.isUnit_iff_constantCoeff]
  have h0 : PowerSeries.constantCoeff grid2GenFunDenom = 1 := by
    simp [grid2GenFunDenom_def]
  rw [h0]
  exact isUnit_one

/-- Rational generating-function identity (cleared-denominator form) for $2$-colored tilings of
$2 \times n$ grids:
$C_2^{(2)}(x, y) \cdot (1 - x(2 + y + y^2) + x^2(1 - y)(1 - 5y^2 - 2y(1 - 2y))) =
  2xy(1 + y - x(1 - y)(1 - 2y))$. -/
theorem grid2GenFun_mul_denom :
    gridColoredTilingGenFun 2 2 * grid2GenFunDenom = grid2GenFunNumer := by
  let U : PowerSeries (Polynomial ℤ) := PowerSeries.mk grid2MonoPoly
  let V : PowerSeries (Polynomial ℤ) := PowerSeries.mk grid2BiPoly
  have hsum : gridColoredTilingGenFun 2 2 = U + V := by
    rw [gridColoredTilingGenFun_eq]
    ext n
    cases n with
    | zero => simp [U, V]
    | succ n => simp [U, V, coloredTilingPoly_grid2_eq_add]
  set x : PowerSeries (Polynomial ℤ) := PowerSeries.X
  set y : PowerSeries (Polynomial ℤ) := PowerSeries.C Polynomial.X
  have hU_raw := powerSeries_mk_linear_eq grid2MonoPoly_zero grid2MonoPoly_zero grid2BiPoly_zero
    (2 * Polynomial.X) (1 + Polynomial.X) 2 grid2MonoPoly_one grid2MonoPoly_succ_succ
  have hV_raw := powerSeries_mk_linear_eq grid2BiPoly_zero grid2MonoPoly_zero grid2BiPoly_zero
    (2 * Polynomial.X ^ 2) (2 * Polynomial.X) (1 + Polynomial.X ^ 2)
    grid2BiPoly_one grid2BiPoly_succ_succ
  simp only [map_add, map_mul, map_pow, map_one, map_ofNat] at hU_raw hV_raw
  change U = (2 * y) * x + (1 + y) * x * U + 2 * x * V at hU_raw
  change V = (2 * y ^ 2) * x + (2 * y) * x * U + (1 + y ^ 2) * x * V at hV_raw
  rw [hsum, grid2GenFunDenom_def, grid2GenFunNumer_def]
  change (U + V) * (1 - x * (2 + y + y ^ 2) + x ^ 2 * (1 - y) *
    (1 - 5 * y ^ 2 - 2 * y * (1 - 2 * y))) =
    2 * x * y * (1 + y - x * (1 - y) * (1 - 2 * y))
  have e1 : (1 - x - x * y) * U - 2 * x * V = 2 * x * y := by linear_combination hU_raw
  have e2 : -(2 * x * y) * U + (1 - x - x * y ^ 2) * V = 2 * x * y ^ 2 := by
    linear_combination hV_raw
  linear_combination (1 - x + 2 * x * y - x * y ^ 2) * e1 + (1 + x - x * y) * e2

/-- Explicit rational generating function for $2$-colored tilings of $2 \times n$ grids in
`PowerSeries (Polynomial ℤ)`, using the multiplicative inverse of the unit denominator
`SimpleGraph.grid2GenFunDenom`. -/
theorem grid2GenFun_eq_mul_inv :
    gridColoredTilingGenFun 2 2 =
      grid2GenFunNumer * ↑isUnit_grid2GenFunDenom.unit⁻¹ := by
  have h := congrArg (· * (↑isUnit_grid2GenFunDenom.unit⁻¹ : PowerSeries (Polynomial ℤ)))
    grid2GenFun_mul_denom
  have hcancel : grid2GenFunDenom * ↑isUnit_grid2GenFunDenom.unit⁻¹ = 1 :=
    isUnit_grid2GenFunDenom.mul_val_inv
  rwa [mul_assoc, hcancel, mul_one] at h

/-- Explicit recurrence on slice polynomials for $2 \times n$ bicolored grids ($n \ge 3$). -/
theorem coloredTilingPoly_grid2_rec (n : ℕ) :
    coloredTilingPoly (pathGraph 2) 2 (n + 3) =
      (2 + Polynomial.X + Polynomial.X ^ 2) * coloredTilingPoly (pathGraph 2) 2 (n + 2) -
        (1 - 3 * Polynomial.X + Polynomial.X ^ 2 + Polynomial.X ^ 3) *
          coloredTilingPoly (pathGraph 2) 2 (n + 1) := by
  rw [coloredTilingPoly_grid2_eq_add, coloredTilingPoly_grid2_eq_add,
    coloredTilingPoly_grid2_eq_add]
  rw [grid2MonoPoly_succ_succ (n + 1), grid2BiPoly_succ_succ (n + 1),
    grid2MonoPoly_succ_succ n, grid2BiPoly_succ_succ n]
  ring

/-- Coefficient of $x^1$ in $C_2^{(2)}(x, y)$: $2 y + 2 y^2$. -/
theorem grid2GenFun_coeff_one :
    PowerSeries.coeff 1 (gridColoredTilingGenFun 2 2) =
      2 * Polynomial.X + 2 * Polynomial.X ^ 2 := by
  rw [gridColoredTilingGenFun_eq, coeff_succ_coloredTilingGenFun, coloredTilingPoly_grid2_eq_add,
    grid2MonoPoly_one, grid2BiPoly_one]

/-- Coefficient of $x^2$ in $C_2^{(2)}(x, y)$: $2 y + 12 y^2 + 2 y^4$. -/
theorem grid2GenFun_coeff_two :
    PowerSeries.coeff 2 (gridColoredTilingGenFun 2 2) =
      2 * Polynomial.X + 12 * Polynomial.X ^ 2 + 2 * Polynomial.X ^ 4 := by
  rw [gridColoredTilingGenFun_eq, coeff_succ_coloredTilingGenFun, coloredTilingPoly_grid2_eq_add,
    grid2MonoPoly_succ_succ 0, grid2BiPoly_succ_succ 0, grid2MonoPoly_one, grid2BiPoly_one]
  ring

/-- Coefficient of $x^3$ in $C_2^{(2)}(x, y)$:
$2 y + 30 y^2 + 18 y^3 + 12 y^4 + 2 y^6$. -/
theorem grid2GenFun_coeff_three :
    PowerSeries.coeff 3 (gridColoredTilingGenFun 2 2) =
      2 * Polynomial.X + 30 * Polynomial.X ^ 2 + 18 * Polynomial.X ^ 3 +
        12 * Polynomial.X ^ 4 + 2 * Polynomial.X ^ 6 := by
  rw [gridColoredTilingGenFun_eq, coeff_succ_coloredTilingGenFun, coloredTilingPoly_grid2_rec 0]
  have h1 := grid2GenFun_coeff_one
  have h2 := grid2GenFun_coeff_two
  simp only [gridColoredTilingGenFun_eq, coeff_succ_coloredTilingGenFun] at h1 h2
  rw [h1, h2]
  ring

/-- Coefficient of $x^4$ in $C_2^{(2)}(x, y)$:
$2 y + 56 y^2 + 102 y^3 + 56 y^4 + 24 y^5 + 14 y^6 + 2 y^8$. -/
theorem grid2GenFun_coeff_four :
    PowerSeries.coeff 4 (gridColoredTilingGenFun 2 2) =
      2 * Polynomial.X + 56 * Polynomial.X ^ 2 + 102 * Polynomial.X ^ 3 +
        56 * Polynomial.X ^ 4 + 24 * Polynomial.X ^ 5 + 14 * Polynomial.X ^ 6 +
        2 * Polynomial.X ^ 8 := by
  rw [gridColoredTilingGenFun_eq, coeff_succ_coloredTilingGenFun, coloredTilingPoly_grid2_rec 1]
  have h2 := grid2GenFun_coeff_two
  have h3 := grid2GenFun_coeff_three
  simp only [gridColoredTilingGenFun_eq, coeff_succ_coloredTilingGenFun] at h2 h3
  rw [h2, h3]
  ring

/-- There are exactly $12$ two-colored tilings of a $2 \times 3$ grid with $4$ polyominoes. -/
theorem grid2Count_three_four : coloredTilingCount (pathGraph 2) 2 3 4 = 12 := by
  have h := congrArg (fun p : Polynomial ℤ ↦ p.coeff 4) grid2GenFun_coeff_three
  rw [gridColoredTilingGenFun_eq, coeff_succ_coloredTilingGenFun, coeff_coloredTilingPoly] at h
  have hrhs :
      (2 * Polynomial.X + 30 * Polynomial.X ^ 2 + 18 * Polynomial.X ^ 3 +
        12 * Polynomial.X ^ 4 + 2 * Polynomial.X ^ 6 : Polynomial ℤ).coeff 4 = 12 := by
    simp [Polynomial.coeff_X]
  rw [hrhs] at h
  exact_mod_cast h

/-- A $2 \times 4$ grid has $56$ two-colored tilings with $4$ polyominoes. -/
theorem grid2Count_four_four : coloredTilingCount (pathGraph 2) 2 4 4 = 56 := by
  have h := congrArg (fun p : Polynomial ℤ ↦ p.coeff 4) grid2GenFun_coeff_four
  rw [gridColoredTilingGenFun_eq, coeff_succ_coloredTilingGenFun, coeff_coloredTilingPoly] at h
  have hrhs :
      (2 * Polynomial.X + 56 * Polynomial.X ^ 2 + 102 * Polynomial.X ^ 3 +
        56 * Polynomial.X ^ 4 + 24 * Polynomial.X ^ 5 + 14 * Polynomial.X ^ 6 +
        2 * Polynomial.X ^ 8 : Polynomial ℤ).coeff 4 = 56 := by
    simp [Polynomial.coeff_X]
  rw [hrhs] at h
  exact_mod_cast h

/-- Explicit non-equality witness at $n = 4$: $c_{2,2}(4, 4) \ne 12$. -/
theorem grid2Count_four_four_ne_twelve : coloredTilingCount (pathGraph 2) 2 4 4 ≠ 12 := by
  rw [grid2Count_four_four]
  decide

end GridTwoByN

end Papers.arxiv_2406_16415
