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

public import Papers.arxiv_2406_16415.GridTwoByN

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Two-Colored Partitions of $K_3 \mathbin{\square} P_n$

This module formalizes Section 3.1 (Theorem `\label{teo2col}`, Tables `\label{deco1}` and
`\label{deco2}`, the series expansion through $O(x^5)$, and Corollary `\label{expval1}`) of
José L. Ramírez and Diego Villamizar, *Counting Colored Tilings on Grids and Graphs*
(`arXiv:2406.16415v1`):

- Partitioning $\mathcal{T}_n^{(2)}(K_3)$ into $\mathcal{A}_n$ (monochromatic last triangle) and
  $\mathcal{B}_n$ (bichromatic last triangle) with bivariate generating functions $T_1(x, y)$ and
  $T_2(x, y)$ satisfying $T = T_1 + T_2$.
- The coupled functional equations from Tables `\label{deco1}` and `\label{deco2}`:
  $$
    T_1 = 2xy + x T_1 + xy T_1 + 2x T_2, \qquad
    T_2 = 6xy^2 + 6xy T_1 + (3x + 2xy + xy^2) T_2.
  $$
- Theorem `\label{teo2col}`:
  $$
    T(x, y) = C_{K_3}^{(2)}(x, y)
      = \frac{2xy\bigl(1 + 3y - x(3 - 7y + 4y^2)\bigr)}
             {1 - x(4 + 3y + y^2) + x^2(3 - 7y + 3y^2 + y^3)},
    \qquad [x^n]T(x, 1) = 8^n.
  $$
- Explicit initial series coefficients of $x^1, x^2, x^3, x^4$ in $T(x, y)$ and the Figure 4 count
  $c_{K_3, 2}(3, 6) = 6$.
- Corollary `\label{expval1}`: for every $n \ge 1$, the expected size $\mathbb{E}[\rho(T)]$ of a
  uniformly chosen $2$-colored partition in $\mathcal{T}_n^{(2)}(K_3)$ is
  $$
    \mathbb{E}[\rho] = \frac{2^{3n - 5}(37 + 19 n)}{2^{3n}} = \frac{37 + 19 n}{32}.
  $$

## Main declarations

- `k3MonoPoly`, `k3BiPoly`, `k3MonoPoly_eq_sum_partitions`,
  `k3BiPoly_eq_sum_partitions`, `k3MonoGenFun`, `k3BiGenFun`:
  slice polynomials and generating functions $T_1(x, y)$ and $T_2(x, y)$.
- `k3GenFun_eq_add`, `k3MonoGenFun_eq`, `k3BiGenFun_eq`:
  the three coupled linear functional equations in `PowerSeries (Polynomial ℤ)`.
- `Papers.arxiv_2406_16415.k3GenFun_mul_denom`, `Papers.arxiv_2406_16415.k3GenFun_eq_mul_inv`,
  `Papers.arxiv_2406_16415.k3GenFun_eval_one_coeff`: Theorem `\label{teo2col}`.
- `Papers.arxiv_2406_16415.k3GenFun_coeff_one` .. `Papers.arxiv_2406_16415.k3GenFun_coeff_four`,
  `k3Count_three_six`: explicit coefficients of $x^1, x^2, x^3, x^4$ in $T(x, y)$.
- `k3ExpectedSize`, `k3ExpectedSize_eq_coloring_avg`,
  `Papers.arxiv_2406_16415.k3ExpectedSize_eq_zpow`, `Papers.arxiv_2406_16415.k3ExpectedSize_eq`,
  `k3ExpectedSize_three_ne_formula_at_one`: Corollary `\label{expval1}` and its
  literal-subscript discrepancy witness.

## Source correspondence

- `example.tex` (`arXiv:2406.16415v1`), Section 3.1:
  - Theorem `\label{teo2col}` and Tables `\label{deco1}`, `\label{deco2}`:
    `Papers.arxiv_2406_16415.k3MonoGenFun_eq`, `Papers.arxiv_2406_16415.k3BiGenFun_eq`,
    `Papers.arxiv_2406_16415.k3GenFun_mul_denom`, `Papers.arxiv_2406_16415.k3GenFun_eq_mul_inv`,
    `Papers.arxiv_2406_16415.k3GenFun_eval_one_coeff`,
    `Papers.arxiv_2406_16415.k3GenFun_coeff_one`–`Papers.arxiv_2406_16415.k3GenFun_coeff_four`,
    `Papers.arxiv_2406_16415.k3Count_three_six`.
  - Corollary `\label{expval1}`:
    `Papers.arxiv_2406_16415.k3ExpectedSize`, `Papers.arxiv_2406_16415.k3ExpectedSize_eq_zpow`,
    `Papers.arxiv_2406_16415.k3ExpectedSize_eq`.

## Formalization notes

Corollary `\label{expval1}` prose writes $\mathcal{T}_3^{(2)}(K_3)$ for $\mathcal{T}_n^{(2)}(K_3)$;
documented in `README.md#formalization-notes` and witnessed by
`Papers.arxiv_2406_16415.k3ExpectedSize_three_ne_formula_at_one`.
-/

@[expose] public section

namespace Papers.arxiv_2406_16415

open SimpleGraph

section K3Prism

/-- Slice polynomial $A_n(y) = \sum_{T \in \mathcal{A}_n} y^{\rho(T)}$ for $2$-colored partitions
of $K_3 \mathbin{\square} P_n$ with a monochromatic last triangle (defined for $n \ge 1$). -/
noncomputable def k3MonoPoly : ℕ → Polynomial ℤ
  | 0 => 0
  | n + 1 =>
    ∑ c ∈ Finset.univ.filter fun c : (Fin 3 × Fin (n + 1)) → Fin 2 ↦ isMonoLastSlice c,
      Polynomial.X ^ Nat.card
        (monoSubgraph (completeGraph (Fin 3) □ pathGraph (n + 1)) c).ConnectedComponent

/-- Slice polynomial $B_n(y) = \sum_{T \in \mathcal{B}_n} y^{\rho(T)}$ for $2$-colored partitions
of $K_3 \mathbin{\square} P_n$ with a bichromatic last triangle (defined for $n \ge 1$). -/
noncomputable def k3BiPoly : ℕ → Polynomial ℤ
  | 0 => 0
  | n + 1 =>
    ∑ c ∈ Finset.univ.filter fun c : (Fin 3 × Fin (n + 1)) → Fin 2 ↦ ¬isMonoLastSlice c,
      Polynomial.X ^ Nat.card
        (monoSubgraph (completeGraph (Fin 3) □ pathGraph (n + 1)) c).ConnectedComponent

/-- At $n = 0$, `k3MonoPoly 0 = 0`. -/
@[simp, grind =] lemma k3MonoPoly_zero : k3MonoPoly 0 = 0 := rfl

/-- At $n = 0$, `k3BiPoly 0 = 0`. -/
@[simp, grind =] lemma k3BiPoly_zero : k3BiPoly 0 = 0 := rfl

/-- For every $n \ge 1$, the slice polynomial of $K_3 \mathbin{\square} P_n$ splits as
$A_n(y) + B_n(y)$. -/
theorem coloredTilingPoly_k3_eq_add (n : ℕ) :
    coloredTilingPoly (completeGraph (Fin 3)) 2 (n + 1) =
      k3MonoPoly (n + 1) + k3BiPoly (n + 1) := by
  rw [coloredTilingPoly_eq_sum_colorings, k3MonoPoly, k3BiPoly]
  exact (Finset.sum_filter_add_sum_filter_not Finset.univ isMonoLastSlice _).symm

/-- Explicit transfer polynomial from a previous slice `g : Fin 3 → Fin 2` to monochromatic next
slices. -/
private lemma k3_mono_transfer_exact (g : Fin 3 → Fin 2) :
    ∑ f ∈ Finset.univ.filter fun f : Fin 3 → Fin 2 ↦ (sliceColors f).card = 1,
        (Polynomial.X : Polynomial ℤ) ^ newSliceComponents g f =
      if (sliceColors g).card = 1 then 1 + Polynomial.X else 2 := by
  have hg : g = ![g 0, g 1, g 2] := by funext i; fin_cases i <;> rfl
  rw [hg]
  generalize g 0 = a; generalize g 1 = b; generalize g 2 = c
  have hle : ∀ (x y z : Fin 2) (f : Fin 3 → Fin 2),
      newSliceComponents (![x, y, z] : Fin 3 → Fin 2) f ≤ 2 := by decide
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
    fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
  · rw [hrhs1, ← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_X_pow, eq_comm (a := (1 : ℕ))]
    fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
  · rw [hrhs2, ← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_X_pow, eq_comm (a := (2 : ℕ))]
    fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
  · intro d hd
    rw [← Polynomial.lcoeff_apply, map_sum]
    refine Finset.sum_eq_zero fun f _ ↦ ?_
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_X_pow, ite_eq_right_iff, one_ne_zero]
    have := hle a b c f; omega
  · intro d hd
    rcases d with _ | _ | _ | d
    · omega
    · omega
    · omega
    · split_ifs <;> simp [Polynomial.coeff_one, Polynomial.coeff_X]

/-- Explicit transfer polynomial from a previous slice `g : Fin 3 → Fin 2` to bichromatic next
slices. -/
private lemma k3_bi_transfer_exact (g : Fin 3 → Fin 2) :
    ∑ f ∈ Finset.univ.filter fun f : Fin 3 → Fin 2 ↦ ¬((sliceColors f).card = 1),
        (Polynomial.X : Polynomial ℤ) ^ newSliceComponents g f =
      if (sliceColors g).card = 1 then 6 * Polynomial.X
      else 3 + 2 * Polynomial.X + Polynomial.X ^ 2 := by
  have hg : g = ![g 0, g 1, g 2] := by funext i; fin_cases i <;> rfl
  rw [hg]
  generalize g 0 = a; generalize g 1 = b; generalize g 2 = c
  have hle : ∀ (x y z : Fin 2) (f : Fin 3 → Fin 2),
      newSliceComponents (![x, y, z] : Fin 3 → Fin 2) f ≤ 2 := by decide
  have hrhs0 : ∀ p : Prop, [Decidable p] →
      (if p then (6 * Polynomial.X : Polynomial ℤ) else
        3 + 2 * Polynomial.X + Polynomial.X ^ 2).coeff 0 = if p then 0 else 3 := by
    intro p _; split_ifs <;> simp [Polynomial.coeff_X]
  have hrhs1 : ∀ p : Prop, [Decidable p] →
      (if p then (6 * Polynomial.X : Polynomial ℤ) else
        3 + 2 * Polynomial.X + Polynomial.X ^ 2).coeff 1 = if p then 6 else 2 := by
    intro p _; split_ifs <;> simp [Polynomial.coeff_X]
  have hrhs2 : ∀ p : Prop, [Decidable p] →
      (if p then (6 * Polynomial.X : Polynomial ℤ) else
        3 + 2 * Polynomial.X + Polynomial.X ^ 2).coeff 2 = if p then 0 else 1 := by
    intro p _; split_ifs <;> simp [Polynomial.coeff_X]
  apply poly_eq_of_deg_le_two
  · rw [hrhs0, ← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_X_pow, eq_comm (a := (0 : ℕ))]
    fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
  · rw [hrhs1, ← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_X_pow, eq_comm (a := (1 : ℕ))]
    fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
  · rw [hrhs2, ← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_X_pow, eq_comm (a := (2 : ℕ))]
    fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
  · intro d hd
    rw [← Polynomial.lcoeff_apply, map_sum]
    refine Finset.sum_eq_zero fun f _ ↦ ?_
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_X_pow, ite_eq_right_iff, one_ne_zero]
    have := hle a b c f; omega
  · intro d hd
    rcases d with _ | _ | _ | d
    · omega
    · omega
    · omega
    · split_ifs <;> simp [Polynomial.coeff_X]

/-- Base case $A_1(y) = 2 y$. -/
theorem k3MonoPoly_one : k3MonoPoly 1 = 2 * Polynomial.X := by
  rw [k3MonoPoly, Finset.sum_filter]
  let e : (Fin 3 → Fin 2) ≃ ((Fin 3 × Fin 1) → Fin 2) :=
    { toFun := fun f p ↦ f p.1
      invFun := fun c v ↦ c (v, 0)
      left_inv := fun _ ↦ rfl
      right_inv := fun c ↦ by funext ⟨v, j⟩; rw [Subsingleton.elim j 0] }
  rw [← Fintype.sum_equiv e (fun f ↦
      if isMonoLastSlice (e f) then
        Polynomial.X ^ Nat.card
          (monoSubgraph (completeGraph (Fin 3) □ pathGraph 1) (e f)).ConnectedComponent
      else 0) _ (fun _ ↦ rfl)]
  have hterm : ∀ f : Fin 3 → Fin 2,
      (if isMonoLastSlice (e f) then
        (Polynomial.X : Polynomial ℤ) ^ Nat.card
          (monoSubgraph (completeGraph (Fin 3) □ pathGraph 1) (e f)).ConnectedComponent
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
  have hcard : (Finset.univ.filter fun f : Fin 3 → Fin 2 ↦ (sliceColors f).card = 1).card = 2 := by
    decide
  rw [hcard]
  simp [two_mul]

/-- Base case $B_1(y) = 6 y^2$. -/
theorem k3BiPoly_one : k3BiPoly 1 = 6 * Polynomial.X ^ 2 := by
  rw [k3BiPoly, Finset.sum_filter]
  let e : (Fin 3 → Fin 2) ≃ ((Fin 3 × Fin 1) → Fin 2) :=
    { toFun := fun f p ↦ f p.1
      invFun := fun c v ↦ c (v, 0)
      left_inv := fun _ ↦ rfl
      right_inv := fun c ↦ by funext ⟨v, j⟩; rw [Subsingleton.elim j 0] }
  rw [← Fintype.sum_equiv e (fun f ↦
      if ¬isMonoLastSlice (e f) then
        Polynomial.X ^ Nat.card
          (monoSubgraph (completeGraph (Fin 3) □ pathGraph 1) (e f)).ConnectedComponent
      else 0) _ (fun _ ↦ rfl)]
  have hterm : ∀ f : Fin 3 → Fin 2,
      (if ¬isMonoLastSlice (e f) then
        (Polynomial.X : Polynomial ℤ) ^ Nat.card
          (monoSubgraph (completeGraph (Fin 3) □ pathGraph 1) (e f)).ConnectedComponent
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
      (Finset.univ.filter fun f : Fin 3 → Fin 2 ↦ ¬((sliceColors f).card = 1)).card = 6 := by
    decide
  rw [hcard, nsmul_eq_mul]
  norm_num

/-- Recurrence $A_{n+2}(y) = (1 + y) A_{n+1}(y) + 2 B_{n+1}(y)$ for monochromatic-last-triangle
slice polynomials on $K_3 \mathbin{\square} P_n$. -/
theorem k3MonoPoly_succ_succ (n : ℕ) :
    k3MonoPoly (n + 2) = (1 + Polynomial.X) * k3MonoPoly (n + 1) + 2 * k3BiPoly (n + 1) := by
  rw [k3MonoPoly, Finset.sum_filter]
  rw [Fintype.sum_equiv (prismColoringSuccEquiv 3 2 (n + 1)) _
    (fun p : (((Fin 3 × Fin (n + 1)) → Fin 2) × (Fin 3 → Fin 2)) ↦
      if (sliceColors p.2).card = 1 then
        (Polynomial.X : Polynomial ℤ) ^
          (Nat.card
              (monoSubgraph (completeGraph (Fin 3) □ pathGraph (n + 1)) p.1).ConnectedComponent +
            newSliceComponents (lastSliceColoring p.1) p.2)
      else 0)]
  · rw [Fintype.sum_prod_type]
    have hinner : ∀ c : (Fin 3 × Fin (n + 1)) → Fin 2,
        ∑ f : Fin 3 → Fin 2,
          (if (sliceColors f).card = 1 then
            (Polynomial.X : Polynomial ℤ) ^
              (Nat.card (monoSubgraph (completeGraph (Fin 3) □ pathGraph (n + 1))
                  c).ConnectedComponent +
                newSliceComponents (lastSliceColoring c) f)
          else 0) =
        (Polynomial.X : Polynomial ℤ) ^
            Nat.card
              (monoSubgraph (completeGraph (Fin 3) □ pathGraph (n + 1)) c).ConnectedComponent *
          (if isMonoLastSlice c then 1 + Polynomial.X else 2) := by
      intro c
      simp only [isMonoLastSlice_def]
      rw [← k3_mono_transfer_exact (lastSliceColoring c), Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      split_ifs <;> simp [pow_add]
    simp_rw [hinner]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun c : (Fin 3 × Fin (n + 1)) → Fin 2 ↦ isMonoLastSlice c)]
    have h1 :
        ∑ c ∈ Finset.univ.filter (fun c : (Fin 3 × Fin (n + 1)) → Fin 2 ↦ isMonoLastSlice c),
            (Polynomial.X : Polynomial ℤ) ^
              Nat.card
                (monoSubgraph (completeGraph (Fin 3) □ pathGraph (n + 1)) c).ConnectedComponent *
              (if isMonoLastSlice c then 1 + Polynomial.X else 2) =
          (1 + Polynomial.X) * k3MonoPoly (n + 1) := by
      rw [k3MonoPoly, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c hc ↦ ?_
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_filter.mp hc).2 h, mul_comm]
    have h2 :
        ∑ c ∈ Finset.univ.filter (fun c : (Fin 3 × Fin (n + 1)) → Fin 2 ↦ ¬isMonoLastSlice c),
            (Polynomial.X : Polynomial ℤ) ^
              Nat.card
                (monoSubgraph (completeGraph (Fin 3) □ pathGraph (n + 1)) c).ConnectedComponent *
              (if isMonoLastSlice c then 1 + Polynomial.X else 2) =
          2 * k3BiPoly (n + 1) := by
      rw [k3BiPoly, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c hc ↦ ?_
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_filter.mp hc).2, mul_comm]
    rw [h1, h2]
  · intro c
    have hrec := card_monoComponents_completeGraph_boxProd_snoc
      (initPrismColoring c) (lastSliceColoring c)
    have hsnoc : snocPrismColoring (initPrismColoring c) (lastSliceColoring c) = c :=
      (prismColoringSuccEquiv 3 2 (n + 1)).left_inv c
    rw [hsnoc] at hrec
    simp only [prismColoringSuccEquiv_apply, isMonoLastSlice_def, hrec]
    rfl

/-- Recurrence $B_{n+2}(y) = 6 y A_{n+1}(y) + (3 + 2 y + y^2) B_{n+1}(y)$ for
bichromatic-last-triangle slice polynomials on $K_3 \mathbin{\square} P_n$. -/
theorem k3BiPoly_succ_succ (n : ℕ) :
    k3BiPoly (n + 2) =
      6 * Polynomial.X * k3MonoPoly (n + 1) +
        (3 + 2 * Polynomial.X + Polynomial.X ^ 2) * k3BiPoly (n + 1) := by
  rw [k3BiPoly, Finset.sum_filter]
  rw [Fintype.sum_equiv (prismColoringSuccEquiv 3 2 (n + 1)) _
    (fun p : (((Fin 3 × Fin (n + 1)) → Fin 2) × (Fin 3 → Fin 2)) ↦
      if ¬((sliceColors p.2).card = 1) then
        (Polynomial.X : Polynomial ℤ) ^
          (Nat.card
              (monoSubgraph (completeGraph (Fin 3) □ pathGraph (n + 1)) p.1).ConnectedComponent +
            newSliceComponents (lastSliceColoring p.1) p.2)
      else 0)]
  · rw [Fintype.sum_prod_type]
    have hinner : ∀ c : (Fin 3 × Fin (n + 1)) → Fin 2,
        ∑ f : Fin 3 → Fin 2,
          (if ¬((sliceColors f).card = 1) then
            (Polynomial.X : Polynomial ℤ) ^
              (Nat.card (monoSubgraph (completeGraph (Fin 3) □ pathGraph (n + 1))
                  c).ConnectedComponent +
                newSliceComponents (lastSliceColoring c) f)
          else 0) =
        (Polynomial.X : Polynomial ℤ) ^
            Nat.card
              (monoSubgraph (completeGraph (Fin 3) □ pathGraph (n + 1)) c).ConnectedComponent *
          (if isMonoLastSlice c then 6 * Polynomial.X
            else 3 + 2 * Polynomial.X + Polynomial.X ^ 2) := by
      intro c
      simp only [isMonoLastSlice_def]
      rw [← k3_bi_transfer_exact (lastSliceColoring c), Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      split_ifs <;> simp [pow_add]
    simp_rw [hinner]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun c : (Fin 3 × Fin (n + 1)) → Fin 2 ↦ isMonoLastSlice c)]
    have h1 :
        ∑ c ∈ Finset.univ.filter (fun c : (Fin 3 × Fin (n + 1)) → Fin 2 ↦ isMonoLastSlice c),
            (Polynomial.X : Polynomial ℤ) ^
              Nat.card
                (monoSubgraph (completeGraph (Fin 3) □ pathGraph (n + 1)) c).ConnectedComponent *
              (if isMonoLastSlice c then 6 * Polynomial.X
                else 3 + 2 * Polynomial.X + Polynomial.X ^ 2) =
          6 * Polynomial.X * k3MonoPoly (n + 1) := by
      rw [k3MonoPoly, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c hc ↦ ?_
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_filter.mp hc).2 h, mul_comm]
    have h2 :
        ∑ c ∈ Finset.univ.filter (fun c : (Fin 3 × Fin (n + 1)) → Fin 2 ↦ ¬isMonoLastSlice c),
            (Polynomial.X : Polynomial ℤ) ^
              Nat.card
                (monoSubgraph (completeGraph (Fin 3) □ pathGraph (n + 1)) c).ConnectedComponent *
              (if isMonoLastSlice c then 6 * Polynomial.X
                else 3 + 2 * Polynomial.X + Polynomial.X ^ 2) =
          (3 + 2 * Polynomial.X + Polynomial.X ^ 2) * k3BiPoly (n + 1) := by
      rw [k3BiPoly, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c hc ↦ ?_
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_filter.mp hc).2, mul_comm]
    rw [h1, h2]
  · intro c
    have hrec := card_monoComponents_completeGraph_boxProd_snoc
      (initPrismColoring c) (lastSliceColoring c)
    have hsnoc : snocPrismColoring (initPrismColoring c) (lastSliceColoring c) = c :=
      (prismColoringSuccEquiv 3 2 (n + 1)).left_inv c
    rw [hsnoc] at hrec
    simp only [prismColoringSuccEquiv_apply, isMonoLastSlice_def, hrec]
    rfl

/-- Partition-sum representation of `SimpleGraph.k3MonoPoly`: $A_{n+1}(y)$ equals
$\sum_{T \in \mathcal{A}_{n+1}} y^{\rho(T)}$ over $2$-colored partitions whose last triangle is
monochromatic. -/
theorem k3MonoPoly_eq_sum_partitions (n : ℕ) :
    k3MonoPoly (n + 1) =
      ∑ T ∈ Finset.univ.filter
          (fun T : ColoredPartition (completeGraph (Fin 3) □ pathGraph (n + 1)) 2 ↦
            isMonoLastSlice T.toColoring),
        Polynomial.X ^ T.size := by
  classical
  rw [k3MonoPoly, Finset.sum_filter, Finset.sum_filter]
  refine (Fintype.sum_equiv
    (coloredPartitionEquivColoring (completeGraph (Fin 3) □ pathGraph (n + 1)) 2) _ _ ?_).symm
  intro T
  rw [coloredPartitionEquivColoring_apply, T.size_eq_card_monoComponents]

/-- Partition-sum representation of `Papers.arxiv_2406_16415.k3BiPoly`: $B_{n+1}(y)$ equals
$\sum_{T \in \mathcal{B}_{n+1}} y^{\rho(T)}$ over $2$-colored partitions whose last triangle uses
both colors. -/
theorem k3BiPoly_eq_sum_partitions (n : ℕ) :
    k3BiPoly (n + 1) =
      ∑ T ∈ Finset.univ.filter
          (fun T : ColoredPartition (completeGraph (Fin 3) □ pathGraph (n + 1)) 2 ↦
            ¬isMonoLastSlice T.toColoring),
        Polynomial.X ^ T.size := by
  classical
  rw [k3BiPoly, Finset.sum_filter, Finset.sum_filter]
  refine (Fintype.sum_equiv
    (coloredPartitionEquivColoring (completeGraph (Fin 3) □ pathGraph (n + 1)) 2) _ _ ?_).symm
  intro T
  rw [coloredPartitionEquivColoring_apply, T.size_eq_card_monoComponents]

/-- The generating function $T_1(x, y) = \sum_{n \ge 1} A_n(y) x^n$ for class $\mathcal{A}_n$. -/
noncomputable def k3MonoGenFun : PowerSeries (Polynomial ℤ) :=
  PowerSeries.mk k3MonoPoly

/-- Definitional unfolding of `SimpleGraph.k3MonoGenFun`. -/
lemma k3MonoGenFun_def : k3MonoGenFun = PowerSeries.mk k3MonoPoly := rfl

/-- The generating function $T_2(x, y) = \sum_{n \ge 1} B_n(y) x^n$ for class $\mathcal{B}_n$. -/
noncomputable def k3BiGenFun : PowerSeries (Polynomial ℤ) :=
  PowerSeries.mk k3BiPoly

/-- Definitional unfolding of `SimpleGraph.k3BiGenFun`. -/
lemma k3BiGenFun_def : k3BiGenFun = PowerSeries.mk k3BiPoly := rfl

/-- Coefficient evaluation for `SimpleGraph.k3MonoGenFun`. -/
@[simp, grind =] lemma coeff_k3MonoGenFun (n : ℕ) :
    PowerSeries.coeff n k3MonoGenFun = k3MonoPoly n := by
  simp [k3MonoGenFun_def]

/-- Coefficient evaluation for `SimpleGraph.k3BiGenFun`. -/
@[simp, grind =] lemma coeff_k3BiGenFun (n : ℕ) :
    PowerSeries.coeff n k3BiGenFun = k3BiPoly n := by
  simp [k3BiGenFun_def]

/-- Decomposition $T(x, y) = T_1(x, y) + T_2(x, y)$ in `PowerSeries (Polynomial ℤ)`. -/
theorem k3GenFun_eq_add :
    coloredTilingGenFun (completeGraph (Fin 3)) 2 = k3MonoGenFun + k3BiGenFun := by
  refine PowerSeries.ext fun n ↦ ?_
  cases n with
  | zero =>
    rw [coeff_zero_coloredTilingGenFun, map_add, coeff_k3MonoGenFun, coeff_k3BiGenFun,
      k3MonoPoly_zero, k3BiPoly_zero, add_zero]
  | succ n =>
    simp [coloredTilingPoly_k3_eq_add]

/-- First coupled functional equation for $T_1(x, y)$:
$T_1 = 2 x y + x T_1 + x y T_1 + x T_2 + x T_2$. -/
theorem k3MonoGenFun_eq :
    let x : PowerSeries (Polynomial ℤ) := PowerSeries.X
    let y : PowerSeries (Polynomial ℤ) := PowerSeries.C Polynomial.X
    k3MonoGenFun =
      2 * x * y + x * k3MonoGenFun + x * y * k3MonoGenFun + x * k3BiGenFun + x * k3BiGenFun := by
  dsimp only
  have h := powerSeries_mk_linear_eq k3MonoPoly_zero k3MonoPoly_zero k3BiPoly_zero
    (2 * Polynomial.X) (1 + Polynomial.X) 2 k3MonoPoly_one k3MonoPoly_succ_succ
  simp only [map_add, map_mul, map_one, map_ofNat] at h
  rw [k3MonoGenFun_def, k3BiGenFun_def]
  linear_combination h

/-- Second coupled functional equation for $T_2(x, y)$:
$T_2 = 6 x y^2 + 3 x y T_1 + 3 x y T_1 + 3 x T_2 + x y^2 T_2 + 2 x y T_2$. -/
theorem k3BiGenFun_eq :
    let x : PowerSeries (Polynomial ℤ) := PowerSeries.X
    let y : PowerSeries (Polynomial ℤ) := PowerSeries.C Polynomial.X
    k3BiGenFun =
      6 * x * y ^ 2 + 3 * x * y * k3MonoGenFun + 3 * x * y * k3MonoGenFun +
        3 * x * k3BiGenFun + x * y ^ 2 * k3BiGenFun + 2 * x * y * k3BiGenFun := by
  dsimp only
  have h := powerSeries_mk_linear_eq k3BiPoly_zero k3MonoPoly_zero k3BiPoly_zero
    (6 * Polynomial.X ^ 2) (6 * Polynomial.X) (3 + 2 * Polynomial.X + Polynomial.X ^ 2)
    k3BiPoly_one k3BiPoly_succ_succ
  simp only [map_add, map_mul, map_pow, map_ofNat] at h
  rw [k3MonoGenFun_def, k3BiGenFun_def]
  linear_combination h

/-- The denominator series $D_{K_3}(x, y) = 1 - x(4 + 3y + y^2) + x^2(3 - 7y + 3y^2 + y^3)$ of
the $K_3 \mathbin{\square} P_n$ bicolored generating function. -/
noncomputable def k3GenFunDenom : PowerSeries (Polynomial ℤ) :=
  let x : PowerSeries (Polynomial ℤ) := PowerSeries.X
  let y : PowerSeries (Polynomial ℤ) := PowerSeries.C Polynomial.X
  1 - x * (4 + 3 * y + y ^ 2) + x ^ 2 * (3 - 7 * y + 3 * y ^ 2 + y ^ 3)

/-- The numerator series $N_{K_3}(x, y) = 2 x y (1 + 3 y - x (3 - 7 y + 4 y^2))$ of the
$K_3 \mathbin{\square} P_n$ bicolored generating function. -/
noncomputable def k3GenFunNumer : PowerSeries (Polynomial ℤ) :=
  let x : PowerSeries (Polynomial ℤ) := PowerSeries.X
  let y : PowerSeries (Polynomial ℤ) := PowerSeries.C Polynomial.X
  2 * x * y * (1 + 3 * y - x * (3 - 7 * y + 4 * y ^ 2))

/-- Definitional unfolding of `SimpleGraph.k3GenFunDenom`. -/
lemma k3GenFunDenom_def :
    k3GenFunDenom =
      1 - PowerSeries.X * (4 + 3 * PowerSeries.C Polynomial.X +
          (PowerSeries.C Polynomial.X) ^ 2) +
        PowerSeries.X ^ 2 * (3 - 7 * PowerSeries.C Polynomial.X +
          3 * (PowerSeries.C Polynomial.X) ^ 2 + (PowerSeries.C Polynomial.X) ^ 3) := rfl

/-- Definitional unfolding of `SimpleGraph.k3GenFunNumer`. -/
lemma k3GenFunNumer_def :
    k3GenFunNumer =
      2 * PowerSeries.X * PowerSeries.C Polynomial.X *
        (1 + 3 * PowerSeries.C Polynomial.X -
          PowerSeries.X * (3 - 7 * PowerSeries.C Polynomial.X +
            4 * (PowerSeries.C Polynomial.X) ^ 2)) := rfl

/-- The denominator `SimpleGraph.k3GenFunDenom` has constant term $1$, hence is a unit in
`PowerSeries (Polynomial ℤ)`. -/
theorem isUnit_k3GenFunDenom : IsUnit k3GenFunDenom := by
  rw [PowerSeries.isUnit_iff_constantCoeff]
  have h0 : PowerSeries.constantCoeff k3GenFunDenom = 1 := by
    simp [k3GenFunDenom_def]
  rw [h0]
  exact isUnit_one

/-- Cleared-denominator rational generating function for $T(x, y) = C_{K_3}^{(2)}(x, y)$:
$(1 - x(4 + 3y + y^2) + x^2(3 - 7y + 3y^2 + y^3)) T(x, y) = 2xy(1 + 3y - x(3 - 7y + 4y^2))$. -/
theorem k3GenFun_mul_denom :
    coloredTilingGenFun (completeGraph (Fin 3)) 2 * k3GenFunDenom = k3GenFunNumer := by
  have hT := k3GenFun_eq_add
  have h1 := k3MonoGenFun_eq
  have h2 := k3BiGenFun_eq
  dsimp only at h1 h2
  rw [hT, k3GenFunDenom_def, k3GenFunNumer_def]
  set x : PowerSeries (Polynomial ℤ) := PowerSeries.X
  set y : PowerSeries (Polynomial ℤ) := PowerSeries.C Polynomial.X
  set T₁ := k3MonoGenFun
  set T₂ := k3BiGenFun
  have e1 : (1 - x - x * y) * T₁ - 2 * x * T₂ = 2 * x * y := by
    linear_combination h1
  have e2 : -(6 * x * y) * T₁ + (1 - 3 * x - 2 * x * y - x * y ^ 2) * T₂ = 6 * x * y ^ 2 := by
    linear_combination h2
  linear_combination
    (1 - 3 * x + 4 * x * y - x * y ^ 2) * e1 + (1 + x - x * y) * e2

/-- Explicit rational form of the bivariate generating function $C_{K_3}^{(2)}(x, y)$ in
`PowerSeries (Polynomial ℤ)` using the multiplicative inverse of the unit denominator
`SimpleGraph.k3GenFunDenom`. -/
theorem k3GenFun_eq_mul_inv :
    coloredTilingGenFun (completeGraph (Fin 3)) 2 =
      k3GenFunNumer * ↑isUnit_k3GenFunDenom.unit⁻¹ := by
  have h := congrArg (· * (↑isUnit_k3GenFunDenom.unit⁻¹ : PowerSeries (Polynomial ℤ)))
    k3GenFun_mul_denom
  have hcancel : k3GenFunDenom * ↑isUnit_k3GenFunDenom.unit⁻¹ = 1 :=
    isUnit_k3GenFunDenom.mul_val_inv
  rwa [mul_assoc, hcancel, mul_one] at h

/-- Total count at $y = 1$: for every $n \ge 1$, $[x^n] C_{K_3}^{(2)}(x, 1) = 8^n$. -/
theorem k3GenFun_eval_one_coeff {n : ℕ} (hn : 1 ≤ n) :
    (PowerSeries.coeff n (coloredTilingGenFun (completeGraph (Fin 3)) 2)).eval 1 =
      (8 : ℤ) ^ n := by
  have hn0 : n ≠ 0 := by omega
  rw [coeff_coloredTilingGenFun_of_ne_zero _ _ hn0, coloredTilingPoly_eval_one, Fintype.card_fin]
  rw [pow_mul]
  norm_num

/-- Explicit recurrence on slice polynomials $T_n(y) = [x^n] T(x, y)$ for $n \ge 3$. -/
theorem coloredTilingPoly_k3_rec (n : ℕ) :
    coloredTilingPoly (completeGraph (Fin 3)) 2 (n + 3) =
      (4 + 3 * Polynomial.X + Polynomial.X ^ 2) *
          coloredTilingPoly (completeGraph (Fin 3)) 2 (n + 2) -
        (3 - 7 * Polynomial.X + 3 * Polynomial.X ^ 2 + Polynomial.X ^ 3) *
          coloredTilingPoly (completeGraph (Fin 3)) 2 (n + 1) := by
  rw [coloredTilingPoly_k3_eq_add, coloredTilingPoly_k3_eq_add, coloredTilingPoly_k3_eq_add]
  rw [k3MonoPoly_succ_succ (n + 1), k3BiPoly_succ_succ (n + 1),
    k3MonoPoly_succ_succ n, k3BiPoly_succ_succ n]
  ring

/-- Coefficient of $x^1$ in $T(x, y)$: $2 y + 6 y^2$. -/
theorem k3GenFun_coeff_one :
    PowerSeries.coeff 1 (coloredTilingGenFun (completeGraph (Fin 3)) 2) =
      2 * Polynomial.X + 6 * Polynomial.X ^ 2 := by
  rw [coeff_succ_coloredTilingGenFun, coloredTilingPoly_k3_eq_add, k3MonoPoly_one, k3BiPoly_one]

/-- Coefficient of $x^2$ in $T(x, y)$: $2 y + 44 y^2 + 12 y^3 + 6 y^4$. -/
theorem k3GenFun_coeff_two :
    PowerSeries.coeff 2 (coloredTilingGenFun (completeGraph (Fin 3)) 2) =
      2 * Polynomial.X + 44 * Polynomial.X ^ 2 + 12 * Polynomial.X ^ 3 + 6 * Polynomial.X ^ 4 := by
  rw [coeff_succ_coloredTilingGenFun, coloredTilingPoly_k3_eq_add,
    k3MonoPoly_succ_succ 0, k3BiPoly_succ_succ 0, k3MonoPoly_one, k3BiPoly_one]
  ring

/-- Coefficient of $x^3$ in $T(x, y)$:
$2 y + 178 y^2 + 218 y^3 + 84 y^4 + 24 y^5 + 6 y^6$. -/
theorem k3GenFun_coeff_three :
    PowerSeries.coeff 3 (coloredTilingGenFun (completeGraph (Fin 3)) 2) =
      2 * Polynomial.X + 178 * Polynomial.X ^ 2 + 218 * Polynomial.X ^ 3 +
        84 * Polynomial.X ^ 4 + 24 * Polynomial.X ^ 5 + 6 * Polynomial.X ^ 6 := by
  rw [coeff_succ_coloredTilingGenFun, coloredTilingPoly_k3_rec 0]
  have h1 := k3GenFun_coeff_one
  have h2 := k3GenFun_coeff_two
  simp only [coeff_succ_coloredTilingGenFun] at h1 h2
  rw [h1, h2]
  ring

/-- Coefficient of $x^4$ in $T(x, y)$:
$2 y + 600 y^2 + 1674 y^3 + 1100 y^4 + 528 y^5 + 150 y^6 + 36 y^7 + 6 y^8$. -/
theorem k3GenFun_coeff_four :
    PowerSeries.coeff 4 (coloredTilingGenFun (completeGraph (Fin 3)) 2) =
      2 * Polynomial.X + 600 * Polynomial.X ^ 2 + 1674 * Polynomial.X ^ 3 +
        1100 * Polynomial.X ^ 4 + 528 * Polynomial.X ^ 5 + 150 * Polynomial.X ^ 6 +
        36 * Polynomial.X ^ 7 + 6 * Polynomial.X ^ 8 := by
  rw [coeff_succ_coloredTilingGenFun, coloredTilingPoly_k3_rec 1]
  have h2 := k3GenFun_coeff_two
  have h3 := k3GenFun_coeff_three
  simp only [coeff_succ_coloredTilingGenFun] at h2 h3
  rw [h2, h3]
  ring

/-- There are exactly $6$ two-colored partitions of $K_3 \mathbin{\square} P_3$ of size $6$. -/
theorem k3Count_three_six : coloredTilingCount (completeGraph (Fin 3)) 2 3 6 = 6 := by
  have h := congrArg (fun p : Polynomial ℤ ↦ p.coeff 6) k3GenFun_coeff_three
  rw [coeff_succ_coloredTilingGenFun, coeff_coloredTilingPoly] at h
  have hrhs :
      (2 * Polynomial.X + 178 * Polynomial.X ^ 2 + 218 * Polynomial.X ^ 3 +
        84 * Polynomial.X ^ 4 + 24 * Polynomial.X ^ 5 + 6 * Polynomial.X ^ 6 :
          Polynomial ℤ).coeff 6 = 6 := by
    simp [Polynomial.coeff_X]
  rw [hrhs] at h
  exact_mod_cast h

/-- Exact sum of partition sizes $\sum_{T \in \mathcal{T}_n^{(2)}(K_3)} \rho(T)$ for $n \ge 1$,
computed via the derivative of $A_n(y)$ and $B_n(y)$ at $y = 1$. -/
theorem k3TotalSize_eq (n : ℕ) :
    (∑ T : ColoredPartition (completeGraph (Fin 3) □ pathGraph (n + 1)) 2, (T.size : ℚ)) =
      (2 : ℚ) ^ (3 * (n + 1) - 5 : ℤ) * (37 + 19 * ((n + 1) : ℚ)) := by
  have hderiv_sum :
      (((Polynomial.derivative
          (coloredTilingPoly (completeGraph (Fin 3)) 2 (n + 1))).eval (1 : ℤ) : ℤ) : ℚ) =
        ∑ T : ColoredPartition (completeGraph (Fin 3) □ pathGraph (n + 1)) 2, (T.size : ℚ) := by
    rw [coloredTilingPoly_def, map_sum]
    change ((Polynomial.evalRingHom (1 : ℤ))
        (∑ T : ColoredPartition (completeGraph (Fin 3) □ pathGraph (n + 1)) 2,
          Polynomial.derivative ((Polynomial.X : Polynomial ℤ) ^ T.size)) : ℚ) = _
    rw [map_sum]
    push_cast
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    simp [Polynomial.derivative_X_pow]
  rw [← hderiv_sum]
  have hAB_val : ∀ m : ℕ,
      (k3MonoPoly (m + 1)).eval 1 = 2 * 8 ^ m ∧
      (k3BiPoly (m + 1)).eval 1 = 6 * 8 ^ m := by
    intro m
    induction m with
    | zero =>
      simp [k3MonoPoly_one, k3BiPoly_one]
    | succ m ih =>
      rcases ih with ⟨hA, hB⟩
      rw [k3MonoPoly_succ_succ, k3BiPoly_succ_succ]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat, hA, hB]
      constructor <;> ring
  have hT_deriv : ∀ m : ℕ,
      (((Polynomial.derivative
          (coloredTilingPoly (completeGraph (Fin 3)) 2 (m + 1))).eval (1 : ℤ) : ℤ) : ℚ) =
        (2 : ℚ) ^ (3 * (m + 1) - 5 : ℤ) * (37 + 19 * ((m + 1) : ℚ)) := by
    intro m
    induction m with
    | zero =>
      have h1 : coloredTilingPoly (completeGraph (Fin 3)) 2 1 =
          2 * Polynomial.X + 6 * Polynomial.X ^ 2 := by
        simpa [coeff_succ_coloredTilingGenFun] using k3GenFun_coeff_one
      rw [h1]
      simp only [Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_X,
        Polynomial.derivative_X_pow, Polynomial.derivative_ofNat, zero_mul, zero_add, mul_one,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_ofNat]
      norm_num
    | succ m ih =>
      rw [coloredTilingPoly_k3_eq_add (m + 1), k3MonoPoly_succ_succ, k3BiPoly_succ_succ]
      simp only [Polynomial.derivative_add, Polynomial.derivative_mul, Polynomial.derivative_X,
        Polynomial.derivative_X_pow, Polynomial.derivative_one, Polynomial.derivative_ofNat,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_one, Polynomial.eval_ofNat, Polynomial.eval_zero, Polynomial.eval_C]
      have hAB := hAB_val m
      have hT_eq :
          (Polynomial.derivative (k3MonoPoly (m + 1))).eval (1 : ℤ) +
              (Polynomial.derivative (k3BiPoly (m + 1))).eval (1 : ℤ) =
            (Polynomial.derivative
              (coloredTilingPoly (completeGraph (Fin 3)) 2 (m + 1))).eval (1 : ℤ) := by
        rw [coloredTilingPoly_k3_eq_add m, Polynomial.derivative_add, Polynomial.eval_add]
      have hcast :
          (((Polynomial.derivative (k3MonoPoly (m + 1))).eval (1 : ℤ) : ℤ) : ℚ) +
              (((Polynomial.derivative (k3BiPoly (m + 1))).eval (1 : ℤ) : ℤ) : ℚ) =
            (2 : ℚ) ^ (3 * (m + 1) - 5 : ℤ) * (37 + 19 * ((m + 1) : ℚ)) := by
        rw [← Int.cast_add, hT_eq]
        exact ih
      have hA_q : (((k3MonoPoly (m + 1)).eval (1 : ℤ) : ℤ) : ℚ) = 2 * (8 : ℚ) ^ m := by
        exact_mod_cast hAB.1
      have hB_q : (((k3BiPoly (m + 1)).eval (1 : ℤ) : ℤ) : ℚ) = 6 * (8 : ℚ) ^ m := by
        exact_mod_cast hAB.2
      have hpow_step : (2 : ℚ) ^ (3 * (m + 1 + 1) - 5 : ℤ) =
          8 * (2 : ℚ) ^ (3 * (m + 1) - 5 : ℤ) := by
        have hexp : (3 * (m + 1 + 1) - 5 : ℤ) = (3 : ℤ) + (3 * (m + 1) - 5 : ℤ) := by omega
        rw [hexp, zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
        norm_num
      have h8pow : (8 : ℚ) ^ m = 4 * (2 : ℚ) ^ (3 * (m + 1) - 5 : ℤ) := by
        have h1 : (8 : ℚ) ^ m = (2 : ℚ) ^ (3 * m : ℤ) := by
          rw [show (3 * m : ℤ) = ((3 * m : ℕ) : ℤ) by push_cast; rfl, zpow_natCast, pow_mul]
          norm_num
        rw [h1]
        have hexp : (3 * m : ℤ) = (2 : ℤ) + (3 * (m + 1) - 5 : ℤ) := by omega
        rw [hexp, zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
        norm_num
      push_cast
      rw [hA_q, hB_q, hpow_step, h8pow]
      linear_combination 8 * hcast
  exact hT_deriv n

/-- Expected number of parts $\mathbb{E}[\rho(T)]$ when a $2$-colored partition is selected
uniformly from $\mathcal{T}_n^{(2)}(K_3)$ (for $n \ge 1$). -/
noncomputable def k3ExpectedSize (n : ℕ) : ℚ :=
  (∑ T : ColoredPartition (completeGraph (Fin 3) □ pathGraph n) 2, (T.size : ℚ)) /
    (Fintype.card (ColoredPartition (completeGraph (Fin 3) □ pathGraph n) 2) : ℚ)

/-- Definitional unfolding of `Papers.arxiv_2406_16415.k3ExpectedSize`. -/
lemma k3ExpectedSize_def (n : ℕ) :
    k3ExpectedSize n =
      (∑ T : ColoredPartition (completeGraph (Fin 3) □ pathGraph n) 2, (T.size : ℚ)) /
        (Fintype.card (ColoredPartition (completeGraph (Fin 3) □ pathGraph n) 2) : ℚ) := rfl

/-- Uniform expectation of partition size over $\mathcal{T}_n^{(2)}(K_3)$ agrees with the
uniform expectation of monochromatic component count over vertex colorings
`(Fin 3 × Fin n) → Fin 2`. -/
theorem k3ExpectedSize_eq_coloring_avg (n : ℕ) :
    k3ExpectedSize n =
      (∑ c : (Fin 3 × Fin n) → Fin 2,
        (Nat.card (monoSubgraph (completeGraph (Fin 3) □ pathGraph n) c).ConnectedComponent : ℚ)) /
        (2 : ℚ) ^ (3 * n) := by
  rw [k3ExpectedSize_def, card_coloredPartition, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin]
  congr 1
  · refine Fintype.sum_equiv
      (coloredPartitionEquivColoring (completeGraph (Fin 3) □ pathGraph n) 2) _ _ ?_
    intro T
    rw [coloredPartitionEquivColoring_apply, T.size_eq_card_monoComponents]
  · push_cast
    rfl

/-- For every $n \ge 1$, the expected size of a uniformly random $2$-colored partition in
$\mathcal{T}_n^{(2)}(K_3)$ (equivalently, under uniform vertex coloring) is
$\frac{2^{3n - 5}(37 + 19 n)}{2^{3n}}$. -/
theorem k3ExpectedSize_eq_zpow {n : ℕ} (hn : 1 ≤ n) :
    k3ExpectedSize n =
      ((2 : ℚ) ^ (3 * (n : ℤ) - 5) * (37 + 19 * (n : ℚ))) / (2 : ℚ) ^ (3 * n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [k3ExpectedSize_def, k3TotalSize_eq m, card_coloredPartition, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin]
  push_cast
  rfl

/-- Simplified closed form of the expected partition size on $\mathcal{T}_n^{(2)}(K_3)$: for every
$n \ge 1$, $\mathbb{E}[\rho(T)] = \frac{37 + 19 n}{32}$. -/
theorem k3ExpectedSize_eq {n : ℕ} (hn : 1 ≤ n) :
    k3ExpectedSize n = (37 + 19 * (n : ℚ)) / 32 := by
  rw [k3ExpectedSize_eq_zpow hn]
  have hpow : (2 : ℚ) ^ (3 * n) = (2 : ℚ) ^ (3 * (n : ℤ)) := by
    rw [show (3 * (n : ℤ)) = ((3 * n : ℕ) : ℤ) by push_cast; rfl, zpow_natCast]
  rw [hpow, show (3 * (n : ℤ) - 5) = (3 * (n : ℤ)) + (-5 : ℤ) by omega,
    zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
  have hne : (2 : ℚ) ^ (3 * (n : ℤ)) ≠ 0 := zpow_ne_zero _ (by norm_num)
  field_simp [hne]
  norm_num

/-- Discrepancy witness for the literal $\mathcal{T}_3^{(2)}(K_3)$ reading: on
$\mathcal{T}_3^{(2)}(K_3)$, the expected partition size is $\frac{47}{16}$, which differs from
the general formula $\frac{2^{3n-5}(37 + 19 n)}{2^{3n}}$ evaluated at $n = 1$ ($\frac{7}{4}$). -/
theorem k3ExpectedSize_three_ne_formula_at_one :
    k3ExpectedSize 3 = 47 / 16 ∧
      k3ExpectedSize 3 ≠
        ((2 : ℚ) ^ (3 * (1 : ℤ) - 5) * (37 + 19 * (1 : ℚ))) / (2 : ℚ) ^ (3 * 1) := by
  have h3 : k3ExpectedSize 3 = 47 / 16 := by
    rw [k3ExpectedSize_eq (by omega)]
    norm_num
  refine ⟨h3, ?_⟩
  rw [h3]
  norm_num

end K3Prism

end Papers.arxiv_2406_16415
