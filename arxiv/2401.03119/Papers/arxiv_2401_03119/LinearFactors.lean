module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seunghwan Oh, John R. Schmitt, Xianzhi
   Wang, "Repeatedly applying the Combinatorial Nullstellensatz for Zero-sum Grids to Martin
   Gardner’s minimum no-3-in-a-line problem", arXiv:2401.03119,
   https://arxiv.org/abs/2401.03119v1, DOI: https://doi.org/10.1016/j.ejc.2024.104095. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_03119.Defs
public import Mathlib.Algebra.MvPolynomial.Coeff
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Nat.Choose.Sum

/-!
# Linear Factors and Binomial Coefficient Expansions (`arXiv:2401.03119v1`, Sections 3–4)

Polynomial linear-factor representations for lattice queen lines and binomial-coefficient
expansions used in the Combinatorial Nullstellensatz arguments of Sections 1, 3, and 4 of Oh,
Schmitt, and Wang (*Repeatedly applying the Combinatorial Nullstellensatz for Zero-sum Grids to
Martin Gardner's minimum no-3-in-a-line problem*, `arXiv:2401.03119v1`).

## Main declarations

- **Coordinate embeddings and line polynomials**: `boardCoord`, `boardCoord_def`,
  `boardCoord_zero`, `boardCoord_one`, `QueenSlope.homogPoly`, `QueenSlope.eval_homogPoly`,
  `QueenSlope.isHomogeneous_homogPoly`, `QueenSlope.totalDegree_homogPoly_le`,
  `QueenLine.poly`, `QueenLine.poly_def`, `QueenLine.isHomogeneous_homogPoly_of_poly`,
  `QueenLine.totalDegree_poly_le`, `QueenLine.eval_boardCoord_poly_eq_zero_of_covers`,
  `QueenLine.eval_boardCoord_poly_eq_zero_iff`, `prod_queenLine_poly_eval_eq_zero_of_covers`,
  `prod_queenLine_homogPoly_eq`, `card_filter_slope_erase`,
  `card_filter_slope_erase_add_one`, `card_filter_slope_erase_of_ne`.
- **Top-degree and subleading coefficient extraction**: `totalDegree_prod_sub_C_le`,
  `coeff_prod_sub_C_of_card_le`, `coeff_prod_sub_C_of_degree_add_one`.
- **Binomial coefficient expansions and evaluations**: `coeff_X_pow_mul_sq_sub_sq_pow`,
  `coeff_X_pow_mul_sq_sub_sq_pow_eq_zero`, `coeff_balanced_queenHomog`,
  `coeff_odd_balanced_queenHomog_eq_zero`, `coeff_even_four_mul_queenHomog`, `coeff_f1_alpha`,
  `coeff_f1_beta`, `coeff_f1_gamma`, `coeff_f1_delta`, `coeff_f2_alpha`, `coeff_f2_beta`,
  `coeff_f2_gamma`, `coeff_f2_delta`, `coeff_f3_alpha`, `coeff_f3_beta`, `coeff_f3_gamma`,
  `coeff_f3_delta`, `coeff_f4_alpha`, `coeff_f4_beta`, `coeff_f4_gamma`, `coeff_f4_delta`,
  `two_mul_choose_two_mul_sub_one`, `choose_two_mul_pos`, `choose_two_mul_sub_one_pos`.

## Source correspondence

`No3_1mod4Case.tex` (`arXiv:2401.03119v1`):
- Section 1 (`\label{theorem:CPSW14}`, lines 171–176) and Section 3, Case 1 (`\label{eq:factor}`,
  lines 269–284): `boardCoord`, `QueenSlope.homogPoly`, `QueenLine.poly`,
  `prod_queenLine_poly_eval_eq_zero_of_covers`, `prod_queenLine_homogPoly_eq`,
  `coeff_prod_sub_C_of_card_le`, `coeff_balanced_queenHomog`, and `coeff_even_four_mul_queenHomog`.
- Section 3, Case 2 (`\label{eq:f1factor}`–`\label{f4coefficient}`, lines 301–482):
  `coeff_prod_sub_C_of_degree_add_one`, `card_filter_slope_erase`,
  `coeff_X_pow_mul_sq_sub_sq_pow`, `coeff_f1_alpha` through `coeff_f4_delta`,
  `two_mul_choose_two_mul_sub_one`, and `choose_two_mul_pos`.
- Section 4.2 (`\label{eq:factorfor4k+3}`, lines 651–666):
  `coeff_balanced_queenHomog` (for $g(x,y)$ at $x^{4k+2}y^{4k+2}$) and
  `coeff_odd_balanced_queenHomog_eq_zero` (vanishing of $h(x,y)$ at $x^{4k+2}y^{4k+2}$).

## Formalization Notes

In `No3_1mod4Case.tex` (`arXiv:2401.03119v1`, Section 3, Case 2, eq.
`\label{f2coefficient}` at lines 377–380 and row 2 of matrix $A$ at line 544), the authors apply
$(x, y) \mapsto (y, x)$ symmetry from $f_1$ to $f_2$ without negating the $\gamma_j$ intercepts
arising from $(x - y - \gamma_j) \mapsto (y - x - \gamma_j) = -(x - y + \gamma_j)$, giving the wrong
sign on the $\gamma$-sum in $f_2$. The true coefficient contribution from each $\gamma_j$ factor in
$f_2$ at $x^{4k}y^{4k}$ is $-(-1)^k \binom{2k - 1}{k - 1} = (-1)^{k - 1} \binom{2k - 1}{k - 1}$, as
formalized in `coeff_f2_gamma`.
-/

public section

namespace Papers.arxiv_2401_03119

open MvPolynomial

/-! ### 1. Board Coordinates and Queen-Line Linear Polynomials -/

section LinearPolynomials

/-- Embeds a lattice square `p : ℤ × ℤ` as a bivariate evaluation point `Fin 2 → R`. -/
def boardCoord (R : Type*) [Ring R] (p : ℤ × ℤ) : Fin 2 → R := ![(p.1 : R), (p.2 : R)]

lemma boardCoord_def (R : Type*) [Ring R] (p : ℤ × ℤ) :
    boardCoord R p = ![(p.1 : R), (p.2 : R)] := by rfl

@[simp] lemma boardCoord_zero (R : Type*) [Ring R] (p : ℤ × ℤ) :
    boardCoord R p 0 = (p.1 : R) := by rfl

@[simp] lemma boardCoord_one (R : Type*) [Ring R] (p : ℤ × ℤ) :
    boardCoord R p 1 = (p.2 : R) := by rfl

/-- The homogeneous linear part in `MvPolynomial (Fin 2) R` associated to a `QueenSlope`. -/
noncomputable def QueenSlope.homogPoly (R : Type*) [CommRing R] :
    QueenSlope → MvPolynomial (Fin 2) R
  | .vertical => X 0
  | .horizontal => X 1
  | .diagPos => X 0 - X 1
  | .diagNeg => X 0 + X 1

@[simp] lemma QueenSlope.homogPoly_vertical (R : Type*) [CommRing R] :
    QueenSlope.homogPoly R .vertical = X 0 := by rfl

@[simp] lemma QueenSlope.homogPoly_horizontal (R : Type*) [CommRing R] :
    QueenSlope.homogPoly R .horizontal = X 1 := by rfl

@[simp] lemma QueenSlope.homogPoly_diagPos (R : Type*) [CommRing R] :
    QueenSlope.homogPoly R .diagPos = X 0 - X 1 := by rfl

@[simp] lemma QueenSlope.homogPoly_diagNeg (R : Type*) [CommRing R] :
    QueenSlope.homogPoly R .diagNeg = X 0 + X 1 := by rfl

@[simp] theorem QueenSlope.eval_homogPoly (R : Type*) [CommRing R]
    (s : QueenSlope) (v : Fin 2 → R) :
    eval v (s.homogPoly R) = match s with
      | .vertical => v 0
      | .horizontal => v 1
      | .diagPos => v 0 - v 1
      | .diagNeg => v 0 + v 1 := by
  cases s <;> simp

/-- Every `QueenSlope.homogPoly R s` is homogeneous of degree `1`. -/
theorem QueenSlope.isHomogeneous_homogPoly (R : Type*) [CommRing R] (s : QueenSlope) :
    (s.homogPoly R).IsHomogeneous 1 := by
  cases s
  · exact isHomogeneous_X R 0
  · exact isHomogeneous_X R 1
  · exact (isHomogeneous_X R 0).sub (isHomogeneous_X R 1)
  · exact (isHomogeneous_X R 0).add (isHomogeneous_X R 1)

/-- Every `QueenSlope.homogPoly R s` has total degree at most `1`. -/
theorem QueenSlope.totalDegree_homogPoly_le (R : Type*) [CommRing R] (s : QueenSlope) :
    (s.homogPoly R).totalDegree ≤ 1 :=
  (s.isHomogeneous_homogPoly R).totalDegree_le

/-- The inhomogeneous linear polynomial in `MvPolynomial (Fin 2) R` cutting out a `QueenLine`. -/
noncomputable def QueenLine.poly (R : Type*) [CommRing R] (L : QueenLine) :
    MvPolynomial (Fin 2) R :=
  L.slope.homogPoly R - C (L.intercept : R)

lemma QueenLine.poly_def (R : Type*) [CommRing R] (L : QueenLine) :
    L.poly R = L.slope.homogPoly R - C (L.intercept : R) := by rfl

@[simp] lemma QueenLine.poly_vertical (R : Type*) [CommRing R] (c : ℤ) :
    (⟨.vertical, c⟩ : QueenLine).poly R = X 0 - C (c : R) := by rfl

@[simp] lemma QueenLine.poly_horizontal (R : Type*) [CommRing R] (c : ℤ) :
    (⟨.horizontal, c⟩ : QueenLine).poly R = X 1 - C (c : R) := by rfl

@[simp] lemma QueenLine.poly_diagPos (R : Type*) [CommRing R] (c : ℤ) :
    (⟨.diagPos, c⟩ : QueenLine).poly R = X 0 - X 1 - C (c : R) := by rfl

@[simp] lemma QueenLine.poly_diagNeg (R : Type*) [CommRing R] (c : ℤ) :
    (⟨.diagNeg, c⟩ : QueenLine).poly R = X 0 + X 1 - C (c : R) := by rfl

/-- Adding back the constant term `C (L.intercept : R)` to `L.poly R` recovers a degree-`1`
homogeneous polynomial. -/
theorem QueenLine.isHomogeneous_homogPoly_of_poly (R : Type*) [CommRing R] (L : QueenLine) :
    (L.poly R + C (L.intercept : R)).IsHomogeneous 1 := by
  rw [poly_def, sub_add_cancel]
  exact L.slope.isHomogeneous_homogPoly R

/-- Every `L.poly R` has total degree at most `1`. -/
theorem QueenLine.totalDegree_poly_le (R : Type*) [CommRing R] (L : QueenLine) :
    (L.poly R).totalDegree ≤ 1 := by
  rw [poly_def]
  exact (totalDegree_sub_C_le _ _).trans (L.slope.totalDegree_homogPoly_le R)

/-- If `L` covers `p : ℤ × ℤ`, then `L.poly R` vanishes at `boardCoord R p` over any
`CommRing R`. -/
theorem QueenLine.eval_boardCoord_poly_eq_zero_of_covers (R : Type*) [CommRing R]
    {L : QueenLine} {p : ℤ × ℤ} (h : L.Covers p) :
    eval (boardCoord R p) (L.poly R) = 0 := by
  rcases L with ⟨s, c⟩
  cases s <;> simp only [covers_vertical_iff, covers_horizontal_iff,
    covers_diagPos_iff, covers_diagNeg_iff] at h <;>
    simp only [poly_def, QueenSlope.homogPoly_vertical, QueenSlope.homogPoly_horizontal,
      QueenSlope.homogPoly_diagPos, QueenSlope.homogPoly_diagNeg, map_sub, map_add,
      eval_X, eval_C, boardCoord_zero, boardCoord_one] <;>
    rw [← h] <;>
    push_cast <;>
    ring

/-- Over a characteristic-zero commutative ring `R`, `L.poly R` vanishes at `boardCoord R p`
if and only if `L` covers `p`. -/
theorem QueenLine.eval_boardCoord_poly_eq_zero_iff (R : Type*) [CommRing R] [CharZero R]
    (L : QueenLine) (p : ℤ × ℤ) :
    eval (boardCoord R p) (L.poly R) = 0 ↔ L.Covers p := by
  refine ⟨fun h ↦ ?_, eval_boardCoord_poly_eq_zero_of_covers R⟩
  rcases L with ⟨s, c⟩
  cases s <;>
    simp only [poly_vertical, poly_horizontal, poly_diagPos, poly_diagNeg,
      map_sub, map_add, eval_X, eval_C, boardCoord_zero, boardCoord_one,
      covers_vertical_iff, covers_horizontal_iff, covers_diagPos_iff,
      covers_diagNeg_iff, sub_eq_zero] at h ⊢ <;>
    exact Int.cast_injective (α := R) (by push_cast; exact h)

/-- A product of queen-line polynomials over `S : Finset QueenLine` vanishes at `boardCoord R p`
whenever `p` is covered by some `L ∈ S`. -/
theorem prod_queenLine_poly_eval_eq_zero_of_covers (R : Type*) [CommRing R]
    {S : Finset QueenLine} {L : QueenLine} {p : ℤ × ℤ} (hL : L ∈ S) (hcov : L.Covers p) :
    eval (boardCoord R p) (∏ M ∈ S, M.poly R) = 0 := by
  rw [map_prod]
  exact Finset.prod_eq_zero hL (L.eval_boardCoord_poly_eq_zero_of_covers R hcov)

/-- Groups the product `∏ L ∈ S, L.slope.homogPoly R` into powers of the four slope linear
forms indexed by the slope counts `(S.filter (fun L ↦ L.slope = s)).card`. -/
theorem prod_queenLine_homogPoly_eq (R : Type*) [CommRing R] (S : Finset QueenLine) :
    ∏ L ∈ S, L.slope.homogPoly R =
      X 0 ^ (S.filter (fun L ↦ L.slope = .vertical)).card *
      X 1 ^ (S.filter (fun L ↦ L.slope = .horizontal)).card *
      (X 0 - X 1) ^ (S.filter (fun L ↦ L.slope = .diagPos)).card *
      (X 0 + X 1) ^ (S.filter (fun L ↦ L.slope = .diagNeg)).card := by
  rw [← Finset.prod_fiberwise S QueenLine.slope (fun L ↦ L.slope.homogPoly R)]
  have hfiber : ∀ s : QueenSlope,
      ∏ L ∈ S.filter (fun L ↦ L.slope = s), L.slope.homogPoly R =
        s.homogPoly R ^ (S.filter (fun L ↦ L.slope = s)).card := by
    intro s
    calc
      ∏ L ∈ S.filter (fun L ↦ L.slope = s), L.slope.homogPoly R
        = ∏ _L ∈ S.filter (fun L ↦ L.slope = s), s.homogPoly R :=
            Finset.prod_congr rfl fun L hL ↦ by rw [(Finset.mem_filter.mp hL).2]
      _ = s.homogPoly R ^ (S.filter (fun L ↦ L.slope = s)).card := Finset.prod_const _
  simp_rw [hfiber]
  have huniv : (Finset.univ : Finset QueenSlope) =
      {.vertical, .horizontal, .diagPos, .diagNeg} := by
    ext s
    cases s <;> simp
  rw [huniv, Finset.prod_insert (by simp), Finset.prod_insert (by simp),
    Finset.prod_insert (by simp), Finset.prod_singleton]
  simp only [QueenSlope.homogPoly_vertical, QueenSlope.homogPoly_horizontal,
    QueenSlope.homogPoly_diagPos, QueenSlope.homogPoly_diagNeg]
  ring

/-- Slope-count recurrence when erasing an element `r ∈ S` from `S : Finset QueenLine`. -/
theorem card_filter_slope_erase (S : Finset QueenLine) (r : QueenLine) (hr : r ∈ S)
    (s : QueenSlope) :
    ((S.erase r).filter (fun L ↦ L.slope = s)).card =
      if r.slope = s then (S.filter (fun L ↦ L.slope = s)).card - 1
      else (S.filter (fun L ↦ L.slope = s)).card := by
  have hfilt : (S.erase r).filter (fun L ↦ L.slope = s) =
      (S.filter (fun L ↦ L.slope = s)).erase r := by
    ext L
    simp only [Finset.mem_filter, Finset.mem_erase]
    tauto
  rw [hfilt]
  split_ifs with hrs
  · exact Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hr, hrs⟩)
  · rw [Finset.erase_eq_of_notMem (a := r) (fun h ↦ hrs (Finset.mem_filter.mp h).2)]

/-- Subtraction-free slope-count recurrence when erasing `r ∈ S` with `r.slope = s`. -/
theorem card_filter_slope_erase_add_one {S : Finset QueenLine} {r : QueenLine} (hr : r ∈ S)
    {s : QueenSlope} (hs : r.slope = s) :
    ((S.erase r).filter (fun L ↦ L.slope = s)).card + 1 =
      (S.filter (fun L ↦ L.slope = s)).card := by
  have hmem : r ∈ S.filter (fun L ↦ L.slope = s) := Finset.mem_filter.mpr ⟨hr, hs⟩
  rw [card_filter_slope_erase S r hr s]
  simp [hs, Nat.sub_add_cancel (Finset.card_pos.mpr ⟨r, hmem⟩)]

/-- Slope-count invariance when erasing `r` whose slope differs from `s`. -/
theorem card_filter_slope_erase_of_ne {S : Finset QueenLine} {r : QueenLine}
    {s : QueenSlope} (hs : r.slope ≠ s) :
    ((S.erase r).filter (fun L ↦ L.slope = s)).card =
      (S.filter (fun L ↦ L.slope = s)).card := by
  congr 1
  ext L
  simp only [Finset.mem_filter, Finset.mem_erase]
  exact ⟨fun ⟨⟨_, hL⟩, hLs⟩ ↦ ⟨hL, hLs⟩, fun ⟨hL, hLs⟩ ↦ ⟨⟨fun h ↦ hs (h ▸ hLs), hL⟩, hLs⟩⟩

end LinearPolynomials

/-! ### 2. Top-Degree and Subleading Coefficient Extraction -/

section SubleadingExtraction

/-- A product of `s.card` polynomials of total degree at most `1` has total degree at most
`s.card`. -/
theorem totalDegree_prod_sub_C_le {ι σ R : Type*} [CommRing R]
    (s : Finset ι) (L : ι → MvPolynomial σ R) (c : ι → R)
    (hL : ∀ i ∈ s, (L i).totalDegree ≤ 1) :
    (∏ i ∈ s, (L i - C (c i))).totalDegree ≤ s.card := by
  have h1 : (∏ i ∈ s, (L i - C (c i))).totalDegree ≤
      ∑ i ∈ s, (L i - C (c i)).totalDegree :=
    totalDegree_finsetProd s (fun i ↦ L i - C (c i))
  have h2 : ∑ i ∈ s, (L i - C (c i)).totalDegree ≤ ∑ _i ∈ s, (1 : ℕ) :=
    Finset.sum_le_sum fun i hi ↦ (totalDegree_sub_C_le (L i) (c i)).trans (hL i hi)
  have h3 : ∑ _i ∈ s, (1 : ℕ) = s.card := by simp
  exact h1.trans (h2.trans_eq h3)

private lemma coeff_mul_eq_zero_of_totalDegree_le_one {σ R : Type*} [CommRing R]
    {f g : MvPolynomial σ R} {d : σ →₀ ℕ} (hf : f.totalDegree ≤ 1)
    (hg : ∀ v : σ →₀ ℕ, d.degree ≤ v.degree + 1 → g.coeff v = 0) :
    (f * g).coeff d = 0 := by
  classical
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun uv huv ↦ ?_
  rcases uv with ⟨u, v⟩
  rw [Finset.mem_antidiagonal] at huv
  by_cases hu : f.coeff u = 0
  · simp [hu]
  · have hdu : u.degree ≤ 1 := by
      have hmem : u ∈ f.support := mem_support_iff.mpr hu
      calc
        u.degree = u.sum fun _ e ↦ e := by rw [Finsupp.degree_apply]; rfl
        _ ≤ f.totalDegree := le_totalDegree hmem
        _ ≤ 1 := hf
    have hdv : d.degree ≤ v.degree + 1 := by
      have hadd : d.degree = u.degree + v.degree := by rw [← huv, map_add]
      omega
    rw [hg v hdv, mul_zero]

private lemma coeff_prod_sub_C_sub_prod_eq_zero {ι σ R : Type*} [CommRing R]
    (s : Finset ι) (L : ι → MvPolynomial σ R) (c : ι → R)
    (hL : ∀ i ∈ s, (L i).totalDegree ≤ 1) :
    ∀ d : σ →₀ ℕ, s.card ≤ d.degree →
      (∏ i ∈ s, (L i - C (c i)) - ∏ i ∈ s, L i).coeff d = 0 := by
  induction s using Finset.cons_induction with
  | empty =>
    intro d _
    simp
  | cons a s has ih =>
    intro d hd
    have hLa : (L a).totalDegree ≤ 1 := hL a (Finset.mem_cons_self _ _)
    have hLs : ∀ i ∈ s, (L i).totalDegree ≤ 1 := fun i hi ↦ hL i (Finset.mem_cons_of_mem hi)
    have ih' := ih hLs
    rw [Finset.card_cons] at hd
    have halg : ∏ i ∈ Finset.cons a s has, (L i - C (c i)) -
        ∏ i ∈ Finset.cons a s has, L i =
        L a * (∏ i ∈ s, (L i - C (c i)) - ∏ i ∈ s, L i) -
          C (c a) * ∏ i ∈ s, (L i - C (c i)) := by
      rw [Finset.prod_cons, Finset.prod_cons]
      ring
    rw [halg, coeff_sub, sub_eq_zero]
    have h1 : (L a * (∏ i ∈ s, (L i - C (c i)) - ∏ i ∈ s, L i)).coeff d = 0 :=
      coeff_mul_eq_zero_of_totalDegree_le_one hLa fun v hdv ↦ ih' v (by omega)
    have h2 : (C (c a) * ∏ i ∈ s, (L i - C (c i))).coeff d = 0 := by
      rw [coeff_C_mul]
      have hlt : (∏ i ∈ s, (L i - C (c i))).totalDegree < ∑ i ∈ d.support, d i := by
        have hdeg : (∏ i ∈ s, (L i - C (c i))).totalDegree ≤ s.card :=
          totalDegree_prod_sub_C_le s L c hLs
        rw [← Finsupp.degree_apply]
        omega
      rw [coeff_eq_zero_of_totalDegree_lt hlt, mul_zero]
    rw [h1, h2]

/-- Top-degree coefficient extraction: when `s.card ≤ d.degree` and each `L i` has total degree
at most `1`, shifting each factor by a constant `C (c i)` does not change the `d`-coefficient of
the product. -/
theorem coeff_prod_sub_C_of_card_le {ι σ R : Type*} [CommRing R]
    (s : Finset ι) (L : ι → MvPolynomial σ R) (c : ι → R)
    (hL : ∀ i ∈ s, (L i).totalDegree ≤ 1) {d : σ →₀ ℕ} (hd : s.card ≤ d.degree) :
    (∏ i ∈ s, (L i - C (c i))).coeff d = (∏ i ∈ s, L i).coeff d := by
  rw [← sub_eq_zero, ← coeff_sub]
  exact coeff_prod_sub_C_sub_prod_eq_zero s L c hL d hd

private lemma coeff_prod_sub_C_subleading_diff_eq_zero {ι σ R : Type*}
    [CommRing R] [DecidableEq ι]
    (s : Finset ι) (L : ι → MvPolynomial σ R) (c : ι → R)
    (hL : ∀ i ∈ s, (L i).totalDegree ≤ 1) :
    ∀ d : σ →₀ ℕ, s.card ≤ d.degree + 1 →
      (∏ i ∈ s, (L i - C (c i)) -
        (∏ i ∈ s, L i - ∑ r ∈ s, C (c r) * ∏ i ∈ s.erase r, L i)).coeff d = 0 := by
  induction s using Finset.induction_on with
  | empty =>
    intro d _
    simp
  | insert a s has ih =>
    intro d hd
    have hLa : (L a).totalDegree ≤ 1 := hL a (Finset.mem_insert_self _ _)
    have hLs : ∀ i ∈ s, (L i).totalDegree ≤ 1 := fun i hi ↦ hL i (Finset.mem_insert_of_mem hi)
    have ih' := ih hLs
    rw [Finset.card_insert_of_notMem has] at hd
    have hsum : ∑ r ∈ insert a s, C (c r) * ∏ i ∈ (insert a s).erase r, L i =
        C (c a) * ∏ i ∈ s, L i +
          L a * ∑ r ∈ s, C (c r) * ∏ i ∈ s.erase r, L i := by
      rw [Finset.sum_insert has, Finset.erase_insert has, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hra : r ≠ a := fun h ↦ has (h ▸ hr)
      have herase : (insert a s).erase r = insert a (s.erase r) := by
        ext x
        simp only [Finset.mem_erase, Finset.mem_insert]
        constructor
        · rintro ⟨hxr, rfl | hx⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hxr, hx⟩
        · rintro (rfl | ⟨hxr, hx⟩)
          · exact ⟨hra.symm, Or.inl rfl⟩
          · exact ⟨hxr, Or.inr hx⟩
      rw [herase, Finset.prod_insert (fun h ↦ has (Finset.mem_erase.mp h).2)]
      ring
    have halg : ∏ i ∈ insert a s, (L i - C (c i)) -
        (∏ i ∈ insert a s, L i -
          ∑ r ∈ insert a s, C (c r) * ∏ i ∈ (insert a s).erase r, L i) =
        L a * (∏ i ∈ s, (L i - C (c i)) -
          (∏ i ∈ s, L i - ∑ r ∈ s, C (c r) * ∏ i ∈ s.erase r, L i)) -
          C (c a) * (∏ i ∈ s, (L i - C (c i)) - ∏ i ∈ s, L i) := by
      rw [Finset.prod_insert has, Finset.prod_insert has, hsum]
      ring
    rw [halg, coeff_sub, sub_eq_zero]
    have h1 : (L a * (∏ i ∈ s, (L i - C (c i)) -
        (∏ i ∈ s, L i - ∑ r ∈ s, C (c r) * ∏ i ∈ s.erase r, L i))).coeff d = 0 :=
      coeff_mul_eq_zero_of_totalDegree_le_one hLa fun v hdv ↦ ih' v (by omega)
    have h2 : (C (c a) * (∏ i ∈ s, (L i - C (c i)) - ∏ i ∈ s, L i)).coeff d = 0 := by
      rw [coeff_C_mul, coeff_prod_sub_C_sub_prod_eq_zero s L c hLs d (by omega), mul_zero]
    rw [h1, h2]

/-- Subleading coefficient extraction: when each `L i` is homogeneous of degree `1` and
`d.degree + 1 = s.card`, the `d`-coefficient of `∏ i ∈ s, (L i - C (c i))` is
`- ∑ r ∈ s, c r * (∏ i ∈ s.erase r, L i).coeff d`. -/
theorem coeff_prod_sub_C_of_degree_add_one {ι σ R : Type*} [CommRing R] [DecidableEq ι]
    (s : Finset ι) (L : ι → MvPolynomial σ R) (c : ι → R)
    (hL : ∀ i ∈ s, (L i).IsHomogeneous 1) {d : σ →₀ ℕ} (hd : d.degree + 1 = s.card) :
    (∏ i ∈ s, (L i - C (c i))).coeff d = - ∑ r ∈ s, c r * (∏ i ∈ s.erase r, L i).coeff d := by
  have hdeg : ∀ i ∈ s, (L i).totalDegree ≤ 1 := fun i hi ↦ (hL i hi).totalDegree_le
  have hdiff := coeff_prod_sub_C_subleading_diff_eq_zero s L c hdeg d (by omega)
  rw [coeff_sub, coeff_sub, sub_eq_zero] at hdiff
  have hP_hom : (∏ i ∈ s, L i).IsHomogeneous s.card := by
    simpa using IsHomogeneous.prod s L (fun _ ↦ 1) hL
  have hP_zero : (∏ i ∈ s, L i).coeff d = 0 := hP_hom.coeff_eq_zero (by omega)
  rw [hdiff, hP_zero, zero_sub, coeff_sum]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [coeff_C_mul]

end SubleadingExtraction

/-! ### 3. Binomial Coefficient Identities and Monomial Evaluations -/

section BinomialCoefficients

private lemma coeff_X_pow_mul_sq_sub_sq_pow_sum (R : Type*) [CommRing R]
    (a b m r s : ℕ) :
    (X 0 ^ a * X 1 ^ b * (X 0 ^ 2 - X 1 ^ 2) ^ m : MvPolynomial (Fin 2) R).coeff
      (Finsupp.single 0 r + Finsupp.single 1 s) =
      ∑ j ∈ Finset.range (m + 1),
        if a + 2 * j = r ∧ b + 2 * (m - j) = s
        then (-1 : R) ^ (j + m) * (m.choose j : R) else 0 := by
  rw [sub_pow, Finset.mul_sum, coeff_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hterm : X 0 ^ a * X 1 ^ b *
      ((-1 : MvPolynomial (Fin 2) R) ^ (j + m) * (X 0 ^ 2) ^ j * (X 1 ^ 2) ^ (m - j) *
        (m.choose j : MvPolynomial (Fin 2) R)) =
      monomial (Finsupp.single (0 : Fin 2) (a + 2 * j) +
        Finsupp.single (1 : Fin 2) (b + 2 * (m - j)))
        ((-1 : R) ^ (j + m) * (m.choose j : R)) := by
    let d : Fin 2 →₀ ℕ :=
      Finsupp.single (0 : Fin 2) (a + 2 * j) + Finsupp.single (1 : Fin 2) (b + 2 * (m - j))
    change _ = monomial d ((-1 : R) ^ (j + m) * (m.choose j : R))
    rw [monomial_fin_two]
    have h0 : d 0 = a + 2 * j := by simp [d]
    have h1 : d 1 = b + 2 * (m - j) := by simp [d]
    rw [h0, h1, C_mul, map_pow C (-1) (j + m), map_neg, map_one, map_natCast,
      ← pow_mul, ← pow_mul]
    ring
  rw [hterm]
  classical
  rw [coeff_monomial]
  have heq : (Finsupp.single (0 : Fin 2) (a + 2 * j) +
      Finsupp.single (1 : Fin 2) (b + 2 * (m - j)) =
      Finsupp.single 0 r + Finsupp.single 1 s) ↔ a + 2 * j = r ∧ b + 2 * (m - j) = s := by
    rw [Finsupp.ext_iff, Fin.forall_fin_two]
    simp
  rw [if_congr heq rfl rfl]

/-- Master binomial coefficient evaluation for `X 0 ^ a * X 1 ^ b * (X 0 ^ 2 - X 1 ^ 2) ^ m`
when a unique `l ≤ m` hits `(r, s)`. -/
theorem coeff_X_pow_mul_sq_sub_sq_pow (R : Type*) [CommRing R]
    {a b m r s l : ℕ} (hl : l ≤ m) (hr : a + 2 * l = r) (hs : b + 2 * (m - l) = s) :
    (X 0 ^ a * X 1 ^ b * (X 0 ^ 2 - X 1 ^ 2) ^ m : MvPolynomial (Fin 2) R).coeff
      (Finsupp.single 0 r + Finsupp.single 1 s) = (-1 : R) ^ (l + m) * (m.choose l : R) := by
  rw [coeff_X_pow_mul_sq_sub_sq_pow_sum, Finset.sum_eq_single l]
  · simp [hr, hs]
  · intro j _ hj
    rw [ite_eq_right_iff.mpr fun ⟨h1, _⟩ ↦ False.elim (hj (by omega))]
  · intro hl_mem
    exact False.elim (hl_mem (Finset.mem_range.mpr (by omega)))

/-- Vanishing criterion for `X 0 ^ a * X 1 ^ b * (X 0 ^ 2 - X 1 ^ 2) ^ m` when no `l ≤ m`
satisfies `a + 2 * l = r ∧ b + 2 * (m - l) = s`. -/
theorem coeff_X_pow_mul_sq_sub_sq_pow_eq_zero (R : Type*) [CommRing R]
    {a b m r s : ℕ} (hno : ∀ l ≤ m, ¬ (a + 2 * l = r ∧ b + 2 * (m - l) = s)) :
    (X 0 ^ a * X 1 ^ b * (X 0 ^ 2 - X 1 ^ 2) ^ m : MvPolynomial (Fin 2) R).coeff
      (Finsupp.single 0 r + Finsupp.single 1 s) = 0 := by
  rw [coeff_X_pow_mul_sq_sub_sq_pow_sum]
  refine Finset.sum_eq_zero fun l hl ↦ ?_
  rw [ite_eq_right_iff.mpr fun h ↦
    False.elim (hno l (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)) h)]

private lemma sub_mul_add_pow (R : Type*) [CommRing R] (m : ℕ) :
    (X 0 - X 1 : MvPolynomial (Fin 2) R) ^ m * (X 0 + X 1) ^ m = (X 0 ^ 2 - X 1 ^ 2) ^ m := by
  rw [← mul_pow]
  congr 1
  ring

private lemma neg_one_pow_add_two_mul (R : Type*) [Ring R] (a b : ℕ) :
    (-1 : R) ^ (a + 2 * b) = (-1 : R) ^ a := by
  rw [pow_add, pow_mul, neg_one_sq, one_pow, mul_one]

/-- Balanced queen-line leading coefficient: `[x^(u+2m) y^(u+2m)] x^u y^u (x-y)^(2m) (x+y)^(2m)`
equals `(-1)^m * (2m).choose m` over any `CommRing R`. -/
theorem coeff_balanced_queenHomog (R : Type*) [CommRing R] (u m : ℕ) :
    (X 0 ^ u * X 1 ^ u * (X 0 - X 1) ^ (2 * m) * (X 0 + X 1) ^ (2 * m) :
      MvPolynomial (Fin 2) R).coeff
      (Finsupp.single 0 (u + 2 * m) + Finsupp.single 1 (u + 2 * m)) =
      (-1 : R) ^ m * ((2 * m).choose m : R) := by
  rw [mul_assoc (X 0 ^ u * X 1 ^ u), sub_mul_add_pow,
    coeff_X_pow_mul_sq_sub_sq_pow R (l := m) (by omega) rfl (by omega),
    neg_one_pow_add_two_mul]

/-- Odd-exponent barrier (`4k + 3` subcase with `2m + 1` lines of each slope): the central
monomial `(4m + 2, 4m + 2)` has coefficient `0` in
`x^(2m+1) y^(2m+1) (x-y)^(2m+1) (x+y)^(2m+1)`. -/
theorem coeff_odd_balanced_queenHomog_eq_zero (R : Type*) [CommRing R] (m : ℕ) :
    (X 0 ^ (2 * m + 1) * X 1 ^ (2 * m + 1) *
      (X 0 - X 1) ^ (2 * m + 1) * (X 0 + X 1) ^ (2 * m + 1) : MvPolynomial (Fin 2) R).coeff
      (Finsupp.single 0 (4 * m + 2) + Finsupp.single 1 (4 * m + 2)) = 0 := by
  rw [mul_assoc (X 0 ^ (2 * m + 1) * X 1 ^ (2 * m + 1)), sub_mul_add_pow]
  exact coeff_X_pow_mul_sq_sub_sq_pow_eq_zero R (fun l _ h ↦ by omega)

private lemma coeff_add_eq {σ R : Type*} [CommSemiring R]
    (p q : MvPolynomial σ R) (d : σ →₀ ℕ) :
    (p + q).coeff d = p.coeff d + q.coeff d := by
  simp

private lemma coeff_mul_add_sq_sub_sq (R : Type*) [CommRing R]
    {a b c d r s : ℕ} (hd : d = c + 1) :
    (X 0 ^ a * X 1 ^ b * (X 0 - X 1) ^ c * (X 0 + X 1) ^ d :
      MvPolynomial (Fin 2) R).coeff (Finsupp.single 0 r + Finsupp.single 1 s) =
      (X 0 ^ (a + 1) * X 1 ^ b * (X 0 ^ 2 - X 1 ^ 2) ^ c : MvPolynomial (Fin 2) R).coeff
        (Finsupp.single 0 r + Finsupp.single 1 s) +
      (X 0 ^ a * X 1 ^ (b + 1) * (X 0 ^ 2 - X 1 ^ 2) ^ c : MvPolynomial (Fin 2) R).coeff
        (Finsupp.single 0 r + Finsupp.single 1 s) := by
  subst hd
  have heq : (X 0 ^ a * X 1 ^ b * (X 0 - X 1) ^ c * (X 0 + X 1) ^ (c + 1 : ℕ) :
      MvPolynomial (Fin 2) R) =
      X 0 ^ (a + 1) * X 1 ^ b * (X 0 ^ 2 - X 1 ^ 2) ^ c +
        X 0 ^ a * X 1 ^ (b + 1) * (X 0 ^ 2 - X 1 ^ 2) ^ c := by
    calc
      (X 0 ^ a * X 1 ^ b * (X 0 - X 1) ^ c * (X 0 + X 1) ^ (c + 1 : ℕ) :
          MvPolynomial (Fin 2) R)
        = X 0 ^ a * X 1 ^ b * (X 0 + X 1) * ((X 0 - X 1) ^ c * (X 0 + X 1) ^ c) := by
            rw [pow_succ]; ring
      _ = X 0 ^ (a + 1) * X 1 ^ b * (X 0 ^ 2 - X 1 ^ 2) ^ c +
            X 0 ^ a * X 1 ^ (b + 1) * (X 0 ^ 2 - X 1 ^ 2) ^ c := by
            rw [sub_mul_add_pow, pow_succ (X 0), pow_succ (X 1)]; ring
  rw [heq, coeff_add_eq]

private lemma coeff_mul_sub_sq_sub_sq (R : Type*) [CommRing R]
    {a b c d r s : ℕ} (hc : c = d + 1) :
    (X 0 ^ a * X 1 ^ b * (X 0 - X 1) ^ c * (X 0 + X 1) ^ d :
      MvPolynomial (Fin 2) R).coeff (Finsupp.single 0 r + Finsupp.single 1 s) =
      (X 0 ^ (a + 1) * X 1 ^ b * (X 0 ^ 2 - X 1 ^ 2) ^ d : MvPolynomial (Fin 2) R).coeff
        (Finsupp.single 0 r + Finsupp.single 1 s) -
      (X 0 ^ a * X 1 ^ (b + 1) * (X 0 ^ 2 - X 1 ^ 2) ^ d : MvPolynomial (Fin 2) R).coeff
        (Finsupp.single 0 r + Finsupp.single 1 s) := by
  subst hc
  have heq : (X 0 ^ a * X 1 ^ b * (X 0 - X 1) ^ (d + 1 : ℕ) * (X 0 + X 1) ^ d :
      MvPolynomial (Fin 2) R) =
      X 0 ^ (a + 1) * X 1 ^ b * (X 0 ^ 2 - X 1 ^ 2) ^ d -
        X 0 ^ a * X 1 ^ (b + 1) * (X 0 ^ 2 - X 1 ^ 2) ^ d := by
    calc
      (X 0 ^ a * X 1 ^ b * (X 0 - X 1) ^ (d + 1 : ℕ) * (X 0 + X 1) ^ d :
          MvPolynomial (Fin 2) R)
        = X 0 ^ a * X 1 ^ b * (X 0 - X 1) * ((X 0 - X 1) ^ d * (X 0 + X 1) ^ d) := by
            rw [pow_succ]; ring
      _ = X 0 ^ (a + 1) * X 1 ^ b * (X 0 ^ 2 - X 1 ^ 2) ^ d -
            X 0 ^ a * X 1 ^ (b + 1) * (X 0 ^ 2 - X 1 ^ 2) ^ d := by
            rw [sub_mul_add_pow, pow_succ (X 0), pow_succ (X 1)]; ring
  rw [heq, coeff_sub]

private lemma choose_two_mul_sub_one_eq {k : ℕ} (hk : 1 ≤ k) :
    (2 * k - 1).choose k = (2 * k - 1).choose (k - 1) := by
  rw [← Nat.choose_symm (by omega : k ≤ 2 * k - 1), show 2 * k - 1 - k = k - 1 by omega]

private lemma coeff_outer_cancel (R : Type*) [CommRing R] {k : ℕ} (hk : 1 ≤ k) (s : R) :
    (X 0 ^ (2 * k) * X 1 ^ (2 * k) * (X 0 ^ 2 + C s * X 0 * X 1 + X 1 ^ 2) *
      (X 0 ^ 2 - X 1 ^ 2) ^ (2 * k - 1) : MvPolynomial (Fin 2) R).coeff
      (Finsupp.single 0 (4 * k) + Finsupp.single 1 (4 * k)) = 0 := by
  have heq : (X 0 ^ (2 * k) * X 1 ^ (2 * k) * (X 0 ^ 2 + C s * X 0 * X 1 + X 1 ^ 2) *
      (X 0 ^ 2 - X 1 ^ 2) ^ (2 * k - 1) : MvPolynomial (Fin 2) R) =
      X 0 ^ (2 * k + 2) * X 1 ^ (2 * k) * (X 0 ^ 2 - X 1 ^ 2) ^ (2 * k - 1) +
        C s * (X 0 ^ (2 * k + 1) * X 1 ^ (2 * k + 1) * (X 0 ^ 2 - X 1 ^ 2) ^ (2 * k - 1)) +
        X 0 ^ (2 * k) * X 1 ^ (2 * k + 2) * (X 0 ^ 2 - X 1 ^ 2) ^ (2 * k - 1) := by
    rw [pow_add (X 0) (2 * k) 2, pow_add (X 1) (2 * k) 2,
      pow_succ (X 0) (2 * k), pow_succ (X 1) (2 * k)]
    ring
  rw [heq, coeff_add_eq, coeff_add_eq]
  have h1 : (X 0 ^ (2 * k + 2) * X 1 ^ (2 * k) * (X 0 ^ 2 - X 1 ^ 2) ^ (2 * k - 1) :
      MvPolynomial (Fin 2) R).coeff (Finsupp.single 0 (4 * k) + Finsupp.single 1 (4 * k)) =
      (-1 : R) ^ k * ((2 * k - 1).choose (k - 1) : R) := by
    rw [coeff_X_pow_mul_sq_sub_sq_pow R (l := k - 1) (by omega) (by omega) (by omega),
      show (k - 1) + (2 * k - 1) = k + 2 * (k - 1) by omega, neg_one_pow_add_two_mul]
  have h2 : (C s * (X 0 ^ (2 * k + 1) * X 1 ^ (2 * k + 1) *
      (X 0 ^ 2 - X 1 ^ 2) ^ (2 * k - 1)) : MvPolynomial (Fin 2) R).coeff
      (Finsupp.single 0 (4 * k) + Finsupp.single 1 (4 * k)) = 0 := by
    rw [coeff_C_mul, coeff_X_pow_mul_sq_sub_sq_pow_eq_zero R (fun l _ h ↦ by omega), mul_zero]
  have h3 : (X 0 ^ (2 * k) * X 1 ^ (2 * k + 2) * (X 0 ^ 2 - X 1 ^ 2) ^ (2 * k - 1) :
      MvPolynomial (Fin 2) R).coeff (Finsupp.single 0 (4 * k) + Finsupp.single 1 (4 * k)) =
      -((-1 : R) ^ k * ((2 * k - 1).choose (k - 1) : R)) := by
    rw [coeff_X_pow_mul_sq_sub_sq_pow R (l := k) (by omega) (by omega) (by omega),
      choose_two_mul_sub_one_eq hk, show k + (2 * k - 1) = (k - 1) + 2 * k by omega,
      neg_one_pow_add_two_mul, show k = (k - 1) + 1 by omega, pow_succ, mul_neg_one, neg_mul]
    simp
  rw [h1, h2, h3]
  ring

/-- Coefficient of $x^{4k} y^{4k}$ in the $\alpha$-erased homogeneous factor of $f_1$. -/
theorem coeff_f1_alpha (R : Type*) [CommRing R] (k : ℕ) :
    (X 0 ^ (2 * k) * X 1 ^ (2 * k) * (X 0 - X 1) ^ (2 * k) * (X 0 + X 1) ^ (2 * k) :
      MvPolynomial (Fin 2) R).coeff (Finsupp.single 0 (4 * k) + Finsupp.single 1 (4 * k)) =
      (-1 : R) ^ k * ((2 * k).choose k : R) := by
  simpa [show 2 * k + 2 * k = 4 * k by omega] using coeff_balanced_queenHomog R (2 * k) k

/-- Coefficient of $x^{4k} y^{4k}$ in the $\beta$-erased homogeneous factor of $f_1$. -/
theorem coeff_f1_beta (R : Type*) [CommRing R] (k : ℕ) :
    (X 0 ^ (2 * k + 1) * X 1 ^ (2 * k - 1) * (X 0 - X 1) ^ (2 * k) * (X 0 + X 1) ^ (2 * k) :
      MvPolynomial (Fin 2) R).coeff (Finsupp.single 0 (4 * k) + Finsupp.single 1 (4 * k)) = 0 := by
  rw [mul_assoc (X 0 ^ (2 * k + 1) * X 1 ^ (2 * k - 1)), sub_mul_add_pow]
  exact coeff_X_pow_mul_sq_sub_sq_pow_eq_zero R (fun l _ h ↦ by omega)

/-- Coefficient of $x^{4k} y^{4k}$ in the $\gamma$-erased homogeneous factor of $f_1$. -/
theorem coeff_f1_gamma (R : Type*) [CommRing R] (k : ℕ) (hk : 1 ≤ k) :
    (X 0 ^ (2 * k + 1) * X 1 ^ (2 * k) * (X 0 - X 1) ^ (2 * k - 1) * (X 0 + X 1) ^ (2 * k) :
      MvPolynomial (Fin 2) R).coeff (Finsupp.single 0 (4 * k) + Finsupp.single 1 (4 * k)) =
      (-1 : R) ^ k * ((2 * k - 1).choose (k - 1) : R) := by
  rw [coeff_mul_add_sq_sub_sq R (by omega : 2 * k = (2 * k - 1) + 1),
    coeff_X_pow_mul_sq_sub_sq_pow R (l := k - 1) (by omega) (by omega) (by omega),
    coeff_X_pow_mul_sq_sub_sq_pow_eq_zero R (fun l _ h ↦ by omega), add_zero,
    show (k - 1) + (2 * k - 1) = k + 2 * (k - 1) by omega, neg_one_pow_add_two_mul]

/-- Coefficient of $x^{4k} y^{4k}$ in the $\delta$-erased homogeneous factor of $f_1$. -/
theorem coeff_f1_delta (R : Type*) [CommRing R] (k : ℕ) (hk : 1 ≤ k) :
    (X 0 ^ (2 * k + 1) * X 1 ^ (2 * k) * (X 0 - X 1) ^ (2 * k) * (X 0 + X 1) ^ (2 * k - 1) :
      MvPolynomial (Fin 2) R).coeff (Finsupp.single 0 (4 * k) + Finsupp.single 1 (4 * k)) =
      (-1 : R) ^ k * ((2 * k - 1).choose (k - 1) : R) := by
  rw [coeff_mul_sub_sq_sub_sq R (by omega : 2 * k = (2 * k - 1) + 1),
    coeff_X_pow_mul_sq_sub_sq_pow R (l := k - 1) (by omega) (by omega) (by omega),
    coeff_X_pow_mul_sq_sub_sq_pow_eq_zero R (fun l _ h ↦ by omega), sub_zero,
    show (k - 1) + (2 * k - 1) = k + 2 * (k - 1) by omega, neg_one_pow_add_two_mul]

/-- Coefficient of $x^{4k} y^{4k}$ in the $\alpha$-erased homogeneous factor of $f_2$. -/
theorem coeff_f2_alpha (R : Type*) [CommRing R] (k : ℕ) :
    (X 0 ^ (2 * k - 1) * X 1 ^ (2 * k + 1) * (X 0 - X 1) ^ (2 * k) * (X 0 + X 1) ^ (2 * k) :
      MvPolynomial (Fin 2) R).coeff (Finsupp.single 0 (4 * k) + Finsupp.single 1 (4 * k)) = 0 := by
  rw [mul_assoc (X 0 ^ (2 * k - 1) * X 1 ^ (2 * k + 1)), sub_mul_add_pow]
  exact coeff_X_pow_mul_sq_sub_sq_pow_eq_zero R (fun l _ h ↦ by omega)

/-- Coefficient of $x^{4k} y^{4k}$ in the $\beta$-erased homogeneous factor of $f_2$. -/
theorem coeff_f2_beta (R : Type*) [CommRing R] (k : ℕ) :
    (X 0 ^ (2 * k) * X 1 ^ (2 * k) * (X 0 - X 1) ^ (2 * k) * (X 0 + X 1) ^ (2 * k) :
      MvPolynomial (Fin 2) R).coeff (Finsupp.single 0 (4 * k) + Finsupp.single 1 (4 * k)) =
      (-1 : R) ^ k * ((2 * k).choose k : R) :=
  coeff_f1_alpha R k

/-- Coefficient of $x^{4k} y^{4k}$ in the $\gamma$-erased homogeneous factor of $f_2$:
equals $-(-1)^k \binom{2k - 1}{k - 1}$ for `1 ≤ k`. -/
theorem coeff_f2_gamma (R : Type*) [CommRing R] (k : ℕ) (hk : 1 ≤ k) :
    (X 0 ^ (2 * k) * X 1 ^ (2 * k + 1) * (X 0 - X 1) ^ (2 * k - 1) * (X 0 + X 1) ^ (2 * k) :
      MvPolynomial (Fin 2) R).coeff (Finsupp.single 0 (4 * k) + Finsupp.single 1 (4 * k)) =
      -((-1 : R) ^ k * ((2 * k - 1).choose (k - 1) : R)) := by
  rw [coeff_mul_add_sq_sub_sq R (by omega : 2 * k = (2 * k - 1) + 1),
    coeff_X_pow_mul_sq_sub_sq_pow_eq_zero R (fun l _ h ↦ by omega), zero_add,
    coeff_X_pow_mul_sq_sub_sq_pow R (l := k) (by omega) (by omega) (by omega),
    choose_two_mul_sub_one_eq hk, show k + (2 * k - 1) = (k - 1) + 2 * k by omega,
    neg_one_pow_add_two_mul, show k = (k - 1) + 1 by omega, pow_succ, mul_neg_one, neg_mul]
  simp

/-- Coefficient of $x^{4k} y^{4k}$ in the $\delta$-erased homogeneous factor of $f_2$. -/
theorem coeff_f2_delta (R : Type*) [CommRing R] (k : ℕ) (hk : 1 ≤ k) :
    (X 0 ^ (2 * k) * X 1 ^ (2 * k + 1) * (X 0 - X 1) ^ (2 * k) * (X 0 + X 1) ^ (2 * k - 1) :
      MvPolynomial (Fin 2) R).coeff (Finsupp.single 0 (4 * k) + Finsupp.single 1 (4 * k)) =
      (-1 : R) ^ k * ((2 * k - 1).choose (k - 1) : R) := by
  rw [coeff_mul_sub_sq_sub_sq R (by omega : 2 * k = (2 * k - 1) + 1),
    coeff_X_pow_mul_sq_sub_sq_pow_eq_zero R (fun l _ h ↦ by omega), zero_sub,
    coeff_X_pow_mul_sq_sub_sq_pow R (l := k) (by omega) (by omega) (by omega),
    choose_two_mul_sub_one_eq hk, show k + (2 * k - 1) = (k - 1) + 2 * k by omega,
    neg_one_pow_add_two_mul, show k = (k - 1) + 1 by omega, pow_succ, mul_neg_one, neg_mul]
  simp

/-- Coefficient of $x^{4k} y^{4k}$ in the $\alpha$-erased homogeneous factor of $f_3$. -/
theorem coeff_f3_alpha (R : Type*) [CommRing R] (k : ℕ) (hk : 1 ≤ k) :
    (X 0 ^ (2 * k - 1) * X 1 ^ (2 * k) * (X 0 - X 1) ^ (2 * k + 1) * (X 0 + X 1) ^ (2 * k) :
      MvPolynomial (Fin 2) R).coeff (Finsupp.single 0 (4 * k) + Finsupp.single 1 (4 * k)) =
      (-1 : R) ^ k * ((2 * k).choose k : R) := by
  rw [coeff_mul_sub_sq_sub_sq R (rfl : 2 * k + 1 = 2 * k + 1),
    coeff_X_pow_mul_sq_sub_sq_pow R (l := k) (by omega) (by omega) (by omega),
    coeff_X_pow_mul_sq_sub_sq_pow_eq_zero R (fun l _ h ↦ by omega), sub_zero,
    neg_one_pow_add_two_mul]

/-- Coefficient of $x^{4k} y^{4k}$ in the $\beta$-erased homogeneous factor of $f_3$. -/
theorem coeff_f3_beta (R : Type*) [CommRing R] (k : ℕ) (hk : 1 ≤ k) :
    (X 0 ^ (2 * k) * X 1 ^ (2 * k - 1) * (X 0 - X 1) ^ (2 * k + 1) * (X 0 + X 1) ^ (2 * k) :
      MvPolynomial (Fin 2) R).coeff (Finsupp.single 0 (4 * k) + Finsupp.single 1 (4 * k)) =
      -((-1 : R) ^ k * ((2 * k).choose k : R)) := by
  rw [coeff_mul_sub_sq_sub_sq R (rfl : 2 * k + 1 = 2 * k + 1),
    coeff_X_pow_mul_sq_sub_sq_pow_eq_zero R (fun l _ h ↦ by omega), zero_sub,
    coeff_X_pow_mul_sq_sub_sq_pow R (l := k) (by omega) (by omega) (by omega),
    neg_one_pow_add_two_mul]

/-- Coefficient of $x^{4k} y^{4k}$ in the $\gamma$-erased homogeneous factor of $f_3$. -/
theorem coeff_f3_gamma (R : Type*) [CommRing R] (k : ℕ) :
    (X 0 ^ (2 * k) * X 1 ^ (2 * k) * (X 0 - X 1) ^ (2 * k) * (X 0 + X 1) ^ (2 * k) :
      MvPolynomial (Fin 2) R).coeff (Finsupp.single 0 (4 * k) + Finsupp.single 1 (4 * k)) =
      (-1 : R) ^ k * ((2 * k).choose k : R) :=
  coeff_f1_alpha R k

/-- Coefficient of $x^{4k} y^{4k}$ in the $\delta$-erased homogeneous factor of $f_3$. -/
theorem coeff_f3_delta (R : Type*) [CommRing R] (k : ℕ) (hk : 1 ≤ k) :
    (X 0 ^ (2 * k) * X 1 ^ (2 * k) * (X 0 - X 1) ^ (2 * k + 1) * (X 0 + X 1) ^ (2 * k - 1) :
      MvPolynomial (Fin 2) R).coeff (Finsupp.single 0 (4 * k) + Finsupp.single 1 (4 * k)) = 0 := by
  have hk1 : 2 * k + 1 = (2 * k - 1) + 2 := by omega
  have heq : (X 0 ^ (2 * k) * X 1 ^ (2 * k) * (X 0 - X 1) ^ (2 * k + 1) *
      (X 0 + X 1) ^ (2 * k - 1) : MvPolynomial (Fin 2) R) =
      X 0 ^ (2 * k) * X 1 ^ (2 * k) * (X 0 ^ 2 + C (-2 : R) * X 0 * X 1 + X 1 ^ 2) *
        (X 0 ^ 2 - X 1 ^ 2) ^ (2 * k - 1) := by
    calc
      (X 0 ^ (2 * k) * X 1 ^ (2 * k) * (X 0 - X 1) ^ (2 * k + 1) *
          (X 0 + X 1) ^ (2 * k - 1) : MvPolynomial (Fin 2) R)
        = X 0 ^ (2 * k) * X 1 ^ (2 * k) * (X 0 - X 1) ^ 2 *
            ((X 0 - X 1) ^ (2 * k - 1) * (X 0 + X 1) ^ (2 * k - 1)) := by
            rw [hk1, pow_add _ (2 * k - 1) 2]; ring
      _ = X 0 ^ (2 * k) * X 1 ^ (2 * k) * (X 0 ^ 2 + C (-2 : R) * X 0 * X 1 + X 1 ^ 2) *
            (X 0 ^ 2 - X 1 ^ 2) ^ (2 * k - 1) := by
            have hc2 : C (2 : R) = (2 : MvPolynomial (Fin 2) R) := by
              rw [show (2 : R) = 1 + 1 by norm_num, map_add, map_one]; norm_num
            rw [sub_mul_add_pow, map_neg, hc2]; ring
  rw [heq]
  exact coeff_outer_cancel R hk (-2)

/-- Coefficient of $x^{4k} y^{4k}$ in the $\alpha$-erased homogeneous factor of $f_4$. -/
theorem coeff_f4_alpha (R : Type*) [CommRing R] (k : ℕ) (hk : 1 ≤ k) :
    (X 0 ^ (2 * k - 1) * X 1 ^ (2 * k) * (X 0 - X 1) ^ (2 * k) * (X 0 + X 1) ^ (2 * k + 1) :
      MvPolynomial (Fin 2) R).coeff (Finsupp.single 0 (4 * k) + Finsupp.single 1 (4 * k)) =
      (-1 : R) ^ k * ((2 * k).choose k : R) := by
  rw [coeff_mul_add_sq_sub_sq R (rfl : 2 * k + 1 = 2 * k + 1),
    coeff_X_pow_mul_sq_sub_sq_pow R (l := k) (by omega) (by omega) (by omega),
    coeff_X_pow_mul_sq_sub_sq_pow_eq_zero R (fun l _ h ↦ by omega), add_zero,
    neg_one_pow_add_two_mul]

/-- Coefficient of $x^{4k} y^{4k}$ in the $\beta$-erased homogeneous factor of $f_4$. -/
theorem coeff_f4_beta (R : Type*) [CommRing R] (k : ℕ) (hk : 1 ≤ k) :
    (X 0 ^ (2 * k) * X 1 ^ (2 * k - 1) * (X 0 - X 1) ^ (2 * k) * (X 0 + X 1) ^ (2 * k + 1) :
      MvPolynomial (Fin 2) R).coeff (Finsupp.single 0 (4 * k) + Finsupp.single 1 (4 * k)) =
      (-1 : R) ^ k * ((2 * k).choose k : R) := by
  rw [coeff_mul_add_sq_sub_sq R (rfl : 2 * k + 1 = 2 * k + 1),
    coeff_X_pow_mul_sq_sub_sq_pow_eq_zero R (fun l _ h ↦ by omega), zero_add,
    coeff_X_pow_mul_sq_sub_sq_pow R (l := k) (by omega) (by omega) (by omega),
    neg_one_pow_add_two_mul]

/-- Coefficient of $x^{4k} y^{4k}$ in the $\gamma$-erased homogeneous factor of $f_4$. -/
theorem coeff_f4_gamma (R : Type*) [CommRing R] (k : ℕ) (hk : 1 ≤ k) :
    (X 0 ^ (2 * k) * X 1 ^ (2 * k) * (X 0 - X 1) ^ (2 * k - 1) * (X 0 + X 1) ^ (2 * k + 1) :
      MvPolynomial (Fin 2) R).coeff (Finsupp.single 0 (4 * k) + Finsupp.single 1 (4 * k)) = 0 := by
  have hk1 : 2 * k + 1 = (2 * k - 1) + 2 := by omega
  have heq : (X 0 ^ (2 * k) * X 1 ^ (2 * k) * (X 0 - X 1) ^ (2 * k - 1) *
      (X 0 + X 1) ^ (2 * k + 1) : MvPolynomial (Fin 2) R) =
      X 0 ^ (2 * k) * X 1 ^ (2 * k) * (X 0 ^ 2 + C (2 : R) * X 0 * X 1 + X 1 ^ 2) *
        (X 0 ^ 2 - X 1 ^ 2) ^ (2 * k - 1) := by
    calc
      (X 0 ^ (2 * k) * X 1 ^ (2 * k) * (X 0 - X 1) ^ (2 * k - 1) *
          (X 0 + X 1) ^ (2 * k + 1) : MvPolynomial (Fin 2) R)
        = X 0 ^ (2 * k) * X 1 ^ (2 * k) * (X 0 + X 1) ^ 2 *
            ((X 0 - X 1) ^ (2 * k - 1) * (X 0 + X 1) ^ (2 * k - 1)) := by
            rw [hk1, pow_add _ (2 * k - 1) 2]; ring
      _ = X 0 ^ (2 * k) * X 1 ^ (2 * k) * (X 0 ^ 2 + C (2 : R) * X 0 * X 1 + X 1 ^ 2) *
            (X 0 ^ 2 - X 1 ^ 2) ^ (2 * k - 1) := by
            have hc2 : C (2 : R) = (2 : MvPolynomial (Fin 2) R) := by
              rw [show (2 : R) = 1 + 1 by norm_num, map_add, map_one]; norm_num
            rw [sub_mul_add_pow, hc2]; ring
  rw [heq]
  exact coeff_outer_cancel R hk 2

/-- Coefficient of $x^{4k} y^{4k}$ in the $\delta$-erased homogeneous factor of $f_4$. -/
theorem coeff_f4_delta (R : Type*) [CommRing R] (k : ℕ) :
    (X 0 ^ (2 * k) * X 1 ^ (2 * k) * (X 0 - X 1) ^ (2 * k) * (X 0 + X 1) ^ (2 * k) :
      MvPolynomial (Fin 2) R).coeff (Finsupp.single 0 (4 * k) + Finsupp.single 1 (4 * k)) =
      (-1 : R) ^ k * ((2 * k).choose k : R) :=
  coeff_f1_alpha R k

/-- Leading coefficient for the balanced $n = 4k$ homogeneous product:
`[x^(4k-1) y^(4k-1)] x^(2k) y^(2k-1) (x-y)^(2k) (x+y)^(2k-1) = (-1)^k (2k-1).choose (k-1)`
for `1 ≤ k`. -/
theorem coeff_even_four_mul_queenHomog (R : Type*) [CommRing R] (k : ℕ) (hk : 1 ≤ k) :
    (X 0 ^ (2 * k) * X 1 ^ (2 * k - 1) * (X 0 - X 1) ^ (2 * k) * (X 0 + X 1) ^ (2 * k - 1) :
      MvPolynomial (Fin 2) R).coeff
      (Finsupp.single 0 (4 * k - 1) + Finsupp.single 1 (4 * k - 1)) =
      (-1 : R) ^ k * ((2 * k - 1).choose (k - 1) : R) := by
  rw [coeff_mul_sub_sq_sub_sq R (by omega : 2 * k = (2 * k - 1) + 1),
    coeff_X_pow_mul_sq_sub_sq_pow R (l := k - 1) (by omega) (by omega) (by omega),
    coeff_X_pow_mul_sq_sub_sq_pow_eq_zero R (fun l _ h ↦ by omega), sub_zero,
    show (k - 1) + (2 * k - 1) = k + 2 * (k - 1) by omega, neg_one_pow_add_two_mul]

/-- Central binomial relation `(2 * k).choose k = 2 * (2 * k - 1).choose (k - 1)` for `1 ≤ k`. -/
theorem two_mul_choose_two_mul_sub_one (k : ℕ) (hk : 1 ≤ k) :
    (2 * k).choose k = 2 * (2 * k - 1).choose (k - 1) := by
  simpa [two_mul] using Nat.choose_mul_add (m := 1) (n := k) (by omega)

/-- Strict positivity of every central binomial coefficient `(2 * k).choose k`. -/
theorem choose_two_mul_pos (k : ℕ) : 0 < (2 * k).choose k :=
  Nat.choose_pos (by omega)

/-- Strict positivity of `(2 * k - 1).choose (k - 1)` for `1 ≤ k`. -/
theorem choose_two_mul_sub_one_pos (k : ℕ) (hk : 1 ≤ k) : 0 < (2 * k - 1).choose (k - 1) :=
  Nat.choose_pos (by omega)

end BinomialCoefficients

end Papers.arxiv_2401_03119
