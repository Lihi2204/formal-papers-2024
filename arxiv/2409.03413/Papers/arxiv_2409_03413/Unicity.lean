module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ádám Markó, "New bound on small range sum
   polynomials of degree (p-1)/2", arXiv:2409.03413, https://arxiv.org/abs/2409.03413.
   Original paper copyright (c) 2024 Ádám Markó, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/, legalcode:
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2409_03413.LeadingCoeff

/-!
# Uniqueness Classification for Minimal-Degree Small Range Sum Polynomials

Formalization of Subsection 3.2 (`Unicity`) of Ádám Markó,
*New bound on small range sum polynomials of degree $\frac{p-1}{2}$* (`arXiv:2409.03413`,
`main.tex`, lines 504–527), proved completely in Lean with standard
axioms:

1. **Four canonical polynomial families**: for any odd prime $p$ and $\gamma \in \mathbb{F}_p$,
   defines `polyFamilyOne`, `polyFamilyNegOne`, `polyFamilyHalfSubOne`, and `polyFamilyHalfAddOne`
   and proves that each has degree $\frac{p-1}{2}$, range sum $p$, and its corresponding leading
   coefficient $1, -1, \frac{p-1}{2}, \frac{p+1}{2}$.
2. **Leading-coefficient uniqueness (`Subsection 3.2`)**: proves that any polynomial
   $f \in \mathbb{F}_p[x]$ of degree $\frac{p-1}{2}$ with `polyRangeSum f = p` is uniquely
   determined up to translation by its leading coefficient:
   - `eq_polyFamilyOne_of_leadingCoeff_eq_one` (for any odd prime $p \neq 2$),
   - `eq_polyFamilyNegOne_of_leadingCoeff_eq_neg_one` (for any odd prime $p \neq 2$),
   - `eq_polyFamilyHalfSubOne_of_leadingCoeff_eq` (for primes $p \ge 23$),
   - `eq_polyFamilyHalfAddOne_of_leadingCoeff_eq` (for primes $p \ge 23$).
3. **Complete classification (`classification_of_natDegree_eq_half_sub_one`)**: for every prime
   $p \ge 23$, any polynomial $f \in \mathbb{F}_p[x]$ of degree $\frac{p-1}{2}$ with
   `polyRangeSum f = p` belongs to one of the four explicit one-parameter families.

## Main declarations

- `polyFamilyOne`, `polyFamilyNegOne`, `polyFamilyHalfSubOne`, `polyFamilyHalfAddOne`: the four
  canonical minimal-degree polynomial families of range sum `p`.
- `natDegree_polyFamilyOne`, `leadingCoeff_polyFamilyOne`, `polyRangeSum_polyFamilyOne`,
  `natDegree_polyFamilyNegOne`, `leadingCoeff_polyFamilyNegOne`, `polyRangeSum_polyFamilyNegOne`,
  `natDegree_polyFamilyHalfSubOne`, `leadingCoeff_polyFamilyHalfSubOne`,
  `polyRangeSum_polyFamilyHalfSubOne`, `natDegree_polyFamilyHalfAddOne`,
  `leadingCoeff_polyFamilyHalfAddOne`, `polyRangeSum_polyFamilyHalfAddOne`: degree, leading
  coefficient, and range sum of each family for every odd prime `p ≠ 2`.
- `eq_polyFamilyOne_of_leadingCoeff_eq_one`, `eq_polyFamilyNegOne_of_leadingCoeff_eq_neg_one`,
  `eq_polyFamilyHalfSubOne_of_leadingCoeff_eq`, `eq_polyFamilyHalfAddOne_of_leadingCoeff_eq`:
  uniqueness up to translation for each of the four possible leading coefficients.
- `classification_of_natDegree_eq_half_sub_one`: complete classification of polynomials of degree
  `(p - 1) / 2` and range sum `p` for primes `23 ≤ p`.

## Source correspondence

- `main.tex` (Section 1, line 143 and Subsection 3.2,
  lines 504–527): `polyFamilyOne`, `polyFamilyNegOne`, `polyFamilyHalfSubOne`,
  `polyFamilyHalfAddOne`, `eq_polyFamilyOne_of_leadingCoeff_eq_one`,
  `eq_polyFamilyNegOne_of_leadingCoeff_eq_neg_one`,
  `eq_polyFamilyHalfSubOne_of_leadingCoeff_eq`, `eq_polyFamilyHalfAddOne_of_leadingCoeff_eq`,
  and `classification_of_natDegree_eq_half_sub_one`.

## Formalization Notes

- **Line 513 (`main.tex:513`)**: the displayed product over $(\frac{\alpha - \gamma}{p}) = -1$
  equals $(x - \gamma)^{\frac{p-1}{2}} + 1$ rather than $(x + \gamma)^{\frac{p-1}{2}} + 1$ (the
  two expressions agree upon replacing $\gamma$ by $-\gamma$).
- **Lines 520 and 524 (`main.tex:520, 524`)**: for leading coefficient $c = \frac{p-1}{2}$ and
  high-multiplicity excess element $\beta'$, the root sum satisfies $\sum_{\alpha \in A}
  (\frac{\alpha - \beta'}{p}) \ge \frac{p-3}{2}$ (rather than $\le -\frac{p-5}{2}$), and the
  corresponding minimal-degree polynomial of range sum $p$ is $\frac{p-1}{2}((x - \beta')^{
  \frac{p-1}{2}} - 1)$ (equivalently $\frac{p+1}{2}(1 - (x - \beta')^{\frac{p-1}{2}})$) rather
  than $\frac{p-1}{2}(x^{\frac{p-1}{2}} + 1)$.
-/

@[expose] public section

open Polynomial Finset

namespace Papers.arxiv_2409_03413

section Definitions

variable {p : ℕ} [Fact p.Prime]

/-- Canonical monic family `(X - C γ) ^ ((p - 1) / 2) + 1` of degree `(p - 1) / 2` and range sum
`p` (`c = 1`). -/
noncomputable def polyFamilyOne (γ : ZMod p) : Polynomial (ZMod p) :=
  (X - C γ) ^ ((p - 1) / 2) + 1

/-- Canonical family `-((X - C γ) ^ ((p - 1) / 2)) + 1` of degree `(p - 1) / 2`, leading
coefficient `-1`, and range sum `p` (`c = p - 1`). -/
noncomputable def polyFamilyNegOne (γ : ZMod p) : Polynomial (ZMod p) :=
  -((X - C γ) ^ ((p - 1) / 2)) + 1

/-- Canonical family `C (((p - 1) / 2 : ℕ) : ZMod p) * ((X - C γ) ^ ((p - 1) / 2) - 1)` of
degree `(p - 1) / 2`, leading coefficient `(p - 1) / 2`, and range sum `p`. -/
noncomputable def polyFamilyHalfSubOne (γ : ZMod p) : Polynomial (ZMod p) :=
  C (((p - 1) / 2 : ℕ) : ZMod p) * ((X - C γ) ^ ((p - 1) / 2) - 1)

/-- Canonical family `C (((p + 1) / 2 : ℕ) : ZMod p) * ((X - C γ) ^ ((p - 1) / 2) + 1)` of
degree `(p - 1) / 2`, leading coefficient `(p + 1) / 2`, and range sum `p`. -/
noncomputable def polyFamilyHalfAddOne (γ : ZMod p) : Polynomial (ZMod p) :=
  C (((p + 1) / 2 : ℕ) : ZMod p) * ((X - C γ) ^ ((p - 1) / 2) + 1)

/-- Definitional unfolding of `polyFamilyOne`. -/
theorem polyFamilyOne_def (γ : ZMod p) :
    polyFamilyOne γ = (X - C γ) ^ ((p - 1) / 2) + 1 := rfl

/-- Definitional unfolding of `polyFamilyNegOne`. -/
theorem polyFamilyNegOne_def (γ : ZMod p) :
    polyFamilyNegOne γ = -((X - C γ) ^ ((p - 1) / 2)) + 1 := rfl

/-- Definitional unfolding of `polyFamilyHalfSubOne`. -/
theorem polyFamilyHalfSubOne_def (γ : ZMod p) :
    polyFamilyHalfSubOne γ =
      C (((p - 1) / 2 : ℕ) : ZMod p) * ((X - C γ) ^ ((p - 1) / 2) - 1) := rfl

/-- Definitional unfolding of `polyFamilyHalfAddOne`. -/
theorem polyFamilyHalfAddOne_def (γ : ZMod p) :
    polyFamilyHalfAddOne γ =
      C (((p + 1) / 2 : ℕ) : ZMod p) * ((X - C γ) ^ ((p - 1) / 2) + 1) := rfl

end Definitions

section Helpers

variable {p : ℕ} [Fact p.Prime]

private lemma exists_legendreSym_val_eq_neg_one (hp : p ≠ 2) :
    ∃ a : ZMod p, legendreSym p (a.val : ℤ) = -1 := by
  have hp_odd : p % 2 = 1 := (Fact.out : p.Prime).eq_two_or_odd.resolve_left hp
  have hp3 : 3 ≤ p := by
    have h2 := (Fact.out : p.Prime).two_le
    omega
  have hcard := card_filter_legendreSym_sub_eq_neg_one hp (0 : ZMod p)
  have hpos : 0 < (Finset.univ.filter fun γ : ZMod p ↦
      legendreSym p ((0 - γ : ZMod p).val : ℤ) = -1).card := by
    omega
  obtain ⟨γ, hγ⟩ := Finset.card_pos.mp hpos
  exact ⟨-γ, by simpa only [zero_sub] using (Finset.mem_filter.mp hγ).2⟩

private lemma ne_zero_of_legendreSym_val_eq_neg_one {a : ZMod p}
    (hleg : legendreSym p (a.val : ℤ) = -1) : a ≠ 0 := by
  rintro rfl
  simp at hleg

private lemma pow_half_sub_one_of_legendreSym_eq_one (hp : p ≠ 2) {a : ZMod p}
    (hleg : legendreSym p (a.val : ℤ) = 1) :
    a ^ ((p - 1) / 2) = 1 := by
  have hp_odd : p % 2 = 1 := (Fact.out : p.Prime).eq_two_or_odd.resolve_left hp
  have hp_div : p / 2 = (p - 1) / 2 := by omega
  have hpow : (legendreSym p (a.val : ℤ) : ZMod p) = (((a.val : ℤ) : ZMod p)) ^ (p / 2) :=
    legendreSym.eq_pow p (a.val : ℤ)
  rw [hleg, Int.cast_one, Int.cast_natCast, ZMod.natCast_zmod_val, hp_div] at hpow
  exact hpow.symm

private lemma pow_half_sub_one_of_legendreSym_eq_neg_one (hp : p ≠ 2) {a : ZMod p}
    (hleg : legendreSym p (a.val : ℤ) = -1) :
    a ^ ((p - 1) / 2) = -1 := by
  have hp_odd : p % 2 = 1 := (Fact.out : p.Prime).eq_two_or_odd.resolve_left hp
  have hp_div : p / 2 = (p - 1) / 2 := by omega
  have hpow : (legendreSym p (a.val : ℤ) : ZMod p) = (((a.val : ℤ) : ZMod p)) ^ (p / 2) :=
    legendreSym.eq_pow p (a.val : ℤ)
  rw [hleg, Int.cast_neg, Int.cast_one, Int.cast_natCast, ZMod.natCast_zmod_val, hp_div] at hpow
  exact hpow.symm

private lemma legendreSym_inv_val_eq_neg_one (hp : p ≠ 2) {a : ZMod p}
    (hleg : legendreSym p (a.val : ℤ) = -1) :
    legendreSym p ((a⁻¹ : ZMod p).val : ℤ) = -1 := by
  have hp_odd : p % 2 = 1 := (Fact.out : p.Prime).eq_two_or_odd.resolve_left hp
  have hp3 : 3 ≤ p := by
    have h2 := (Fact.out : p.Prime).two_le
    omega
  have ha : a ≠ 0 := ne_zero_of_legendreSym_val_eq_neg_one hleg
  have ha_pow := pow_half_sub_one_of_legendreSym_eq_neg_one hp hleg
  have hp_div : p / 2 = (p - 1) / 2 := by omega
  have hpow1 : (legendreSym p ((a⁻¹ : ZMod p).val : ℤ) : ZMod p) =
      (((a⁻¹ : ZMod p).val : ℤ) : ZMod p) ^ (p / 2) :=
    legendreSym.eq_pow p ((a⁻¹ : ZMod p).val : ℤ)
  rw [Int.cast_natCast, ZMod.natCast_zmod_val, hp_div, inv_pow, ha_pow, inv_neg, inv_one]
    at hpow1
  have h0 : (((a⁻¹ : ZMod p).val : ℤ) : ZMod p) ≠ 0 := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    exact inv_ne_zero ha
  rcases legendreSym.eq_one_or_neg_one p h0 with h1 | hm1
  · rw [h1, Int.cast_one] at hpow1
    have htwo : ((2 : ℕ) : ZMod p) = 0 := by
      push_cast
      linear_combination hpow1
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp htwo
    have hp2_le := Nat.le_of_dvd (by decide) hdvd
    omega
  · exact hm1

private lemma eq_of_natDegree_le_of_card_eq_gt {g h : Polynomial (ZMod p)} {d : ℕ}
    (hg : g.natDegree ≤ d) (hh : h.natDegree ≤ d)
    (hcard : d < (Finset.univ.filter fun x : ZMod p ↦ g.eval x = h.eval x).card) :
    g = h := by
  by_contra hne
  have hq0 : g - h ≠ 0 := sub_ne_zero.mpr hne
  have hqdeg : (g - h).natDegree ≤ d :=
    (natDegree_sub_le g h).trans (max_le hg hh)
  have hsub : (Finset.univ.filter fun x : ZMod p ↦ g.eval x = h.eval x) ⊆
      (g - h).roots.toFinset := by
    intro x hx
    rw [roots_toFinset_eq_filter_eval_eq_zero hq0, Finset.mem_filter]
    refine ⟨Finset.mem_univ x, ?_⟩
    rw [eval_sub, sub_eq_zero]
    exact (Finset.mem_filter.mp hx).2
  have hle1 : (Finset.univ.filter fun x : ZMod p ↦ g.eval x = h.eval x).card ≤
      (g - h).roots.toFinset.card := Finset.card_le_card hsub
  have hle2 : (g - h).roots.toFinset.card ≤ (g - h).roots.card := Multiset.toFinset_card_le _
  have hle3 : (g - h).roots.card ≤ (g - h).natDegree := card_roots' (g - h)
  omega

private lemma monic_X_sub_C_pow_half (γ : ZMod p) :
    ((X - C γ : Polynomial (ZMod p)) ^ ((p - 1) / 2)).Monic :=
  (monic_X_sub_C γ).pow ((p - 1) / 2)

private lemma natDegree_X_sub_C_pow_half (γ : ZMod p) :
    ((X - C γ : Polynomial (ZMod p)) ^ ((p - 1) / 2)).natDegree = (p - 1) / 2 := by
  rw [natDegree_pow, natDegree_X_sub_C, mul_one]

private lemma card_filter_legendreSym_sub_first_eq_one (hp : p ≠ 2) (γ : ZMod p) :
    (Finset.univ.filter fun x : ZMod p ↦
      legendreSym p ((x - γ : ZMod p).val : ℤ) = 1).card = (p - 1) / 2 := by
  have hbij : (Finset.univ.filter fun x : ZMod p ↦
        legendreSym p ((x - γ : ZMod p).val : ℤ) = 1).card =
      (Finset.univ.filter fun y : ZMod p ↦
        legendreSym p (((-γ) - y : ZMod p).val : ℤ) = 1).card := by
    refine Finset.card_bij (fun x _ ↦ -x) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter] at hx ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have heq : (-γ) - (-x) = x - γ := by ring
      rw [heq]
      exact hx.2
    · intro x₁ _ x₂ _ h
      exact neg_injective h
    · intro y hy
      refine ⟨-y, ?_, neg_neg y⟩
      rw [Finset.mem_filter] at hy ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have heq : (-y) - γ = (-γ) - y := by ring
      rw [heq]
      exact hy.2
  rw [hbij, card_filter_legendreSym_sub_eq_one hp (-γ)]

private lemma card_filter_legendreSym_sub_first_eq_neg_one (hp : p ≠ 2) (γ : ZMod p) :
    (Finset.univ.filter fun x : ZMod p ↦
      legendreSym p ((x - γ : ZMod p).val : ℤ) = -1).card = (p - 1) / 2 := by
  have hbij : (Finset.univ.filter fun x : ZMod p ↦
        legendreSym p ((x - γ : ZMod p).val : ℤ) = -1).card =
      (Finset.univ.filter fun y : ZMod p ↦
        legendreSym p (((-γ) - y : ZMod p).val : ℤ) = -1).card := by
    refine Finset.card_bij (fun x _ ↦ -x) ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_filter] at hx ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have heq : (-γ) - (-x) = x - γ := by ring
      rw [heq]
      exact hx.2
    · intro x₁ _ x₂ _ h
      exact neg_injective h
    · intro y hy
      refine ⟨-y, ?_, neg_neg y⟩
      rw [Finset.mem_filter] at hy ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have heq : (-y) - γ = (-γ) - y := by ring
      rw [heq]
      exact hy.2
  rw [hbij, card_filter_legendreSym_sub_eq_neg_one hp (-γ)]

private lemma polyFamilyOne_comp_C_mul_X (hp : p ≠ 2) {a : ZMod p}
    (hleg : legendreSym p (a.val : ℤ) = -1) (γ : ZMod p) :
    (polyFamilyOne γ).comp (C a * X) = polyFamilyNegOne (a⁻¹ * γ) := by
  have ha : a ≠ 0 := ne_zero_of_legendreSym_val_eq_neg_one hleg
  have ha_pow := pow_half_sub_one_of_legendreSym_eq_neg_one hp hleg
  have hlin : C a * X - C γ = C a * (X - C (a⁻¹ * γ)) := by
    rw [mul_sub, ← map_mul, mul_inv_cancel_left₀ ha]
  rw [polyFamilyOne_def, polyFamilyNegOne_def, add_comp, pow_comp, sub_comp, X_comp, C_comp,
    one_comp, hlin, mul_pow, ← C_pow, ha_pow, map_neg, map_one, neg_one_mul]

private lemma polyFamilyHalfSubOne_comp_C_mul_X (hp : p ≠ 2) {a : ZMod p}
    (hleg : legendreSym p (a.val : ℤ) = -1) (γ : ZMod p) :
    (polyFamilyHalfSubOne γ).comp (C a * X) = polyFamilyHalfAddOne (a⁻¹ * γ) := by
  have hp_odd : p % 2 = 1 := (Fact.out : p.Prime).eq_two_or_odd.resolve_left hp
  have ha : a ≠ 0 := ne_zero_of_legendreSym_val_eq_neg_one hleg
  have ha_pow := pow_half_sub_one_of_legendreSym_eq_neg_one hp hleg
  have hlin : C a * X - C γ = C a * (X - C (a⁻¹ * γ)) := by
    rw [mul_sub, ← map_mul, mul_inv_cancel_left₀ ha]
  have hsum_p : (((p - 1) / 2 : ℕ) : ZMod p) + (((p + 1) / 2 : ℕ) : ZMod p) = 0 := by
    rw [← Nat.cast_add, show (p - 1) / 2 + (p + 1) / 2 = p by omega, ZMod.natCast_self]
  have hneg_half : -(((p - 1) / 2 : ℕ) : ZMod p) = (((p + 1) / 2 : ℕ) : ZMod p) :=
    neg_eq_of_add_eq_zero_right hsum_p
  rw [polyFamilyHalfSubOne_def, polyFamilyHalfAddOne_def, mul_comp, C_comp, sub_comp, pow_comp,
    sub_comp, X_comp, C_comp, one_comp, hlin, mul_pow, ← C_pow, ha_pow, map_neg, map_one,
    neg_one_mul]
  have halg : C (((p - 1) / 2 : ℕ) : ZMod p) * (-((X - C (a⁻¹ * γ)) ^ ((p - 1) / 2)) - 1) =
      C (-(((p - 1) / 2 : ℕ) : ZMod p)) * ((X - C (a⁻¹ * γ)) ^ ((p - 1) / 2) + 1) := by
    rw [map_neg]
    ring
  rw [halg, hneg_half]

end Helpers

section ForwardProperties

variable {p : ℕ} [Fact p.Prime]

/-- Degree of `polyFamilyOne γ` is `(p - 1) / 2` for every odd prime `p ≠ 2`. -/
theorem natDegree_polyFamilyOne (hp : p ≠ 2) (γ : ZMod p) :
    (polyFamilyOne γ).natDegree = (p - 1) / 2 := by
  have hp_odd : p % 2 = 1 := (Fact.out : p.Prime).eq_two_or_odd.resolve_left hp
  have hp3 : 3 ≤ p := by
    have h2 := (Fact.out : p.Prime).two_le
    omega
  rw [polyFamilyOne_def, natDegree_add_eq_left_of_natDegree_lt, natDegree_X_sub_C_pow_half]
  rw [natDegree_one, natDegree_X_sub_C_pow_half]
  omega

/-- Leading coefficient of `polyFamilyOne γ` is `1` for every odd prime `p ≠ 2`. -/
theorem leadingCoeff_polyFamilyOne (hp : p ≠ 2) (γ : ZMod p) :
    (polyFamilyOne γ).leadingCoeff = 1 := by
  have hp_odd : p % 2 = 1 := (Fact.out : p.Prime).eq_two_or_odd.resolve_left hp
  have hp3 : 3 ≤ p := by
    have h2 := (Fact.out : p.Prime).two_le
    omega
  rw [polyFamilyOne_def, leadingCoeff_add_of_degree_lt']
  · exact (monic_X_sub_C_pow_half γ).leadingCoeff
  · rw [degree_one, ← Nat.cast_zero,
      degree_eq_natDegree (monic_X_sub_C_pow_half γ).ne_zero, natDegree_X_sub_C_pow_half]
    exact Nat.cast_lt.mpr (by omega)

/-- Range sum of `polyFamilyOne γ` is `p` for every odd prime `p ≠ 2`. -/
theorem polyRangeSum_polyFamilyOne (hp : p ≠ 2) (γ : ZMod p) :
    polyRangeSum (polyFamilyOne γ) = p := by
  have hp_odd : p % 2 = 1 := (Fact.out : p.Prime).eq_two_or_odd.resolve_left hp
  have hp3 : 3 ≤ p := by
    have h2 := (Fact.out : p.Prime).two_le
    omega
  rw [polyRangeSum_def]
  have hterm : ∀ x : ZMod p, ((polyFamilyOne γ).eval x).val =
      (if x = γ then 1 else 0) +
        (if legendreSym p ((x - γ : ZMod p).val : ℤ) = 1 then 2 else 0) := fun x ↦ by
    simp only [polyFamilyOne_def, eval_add, eval_pow, eval_sub, eval_X, eval_C, eval_one]
    by_cases hx : x = γ
    · subst hx
      simp [zero_pow (by omega : (p - 1) / 2 ≠ 0), ZMod.val_one]
    · have hne : (((x - γ : ZMod p).val : ℤ) : ZMod p) ≠ 0 := by
        simpa [sub_eq_zero] using hx
      rcases legendreSym.eq_one_or_neg_one p hne with h1 | hm1
      · have hpow := pow_half_sub_one_of_legendreSym_eq_one hp h1
        rw [hpow, ite_eq_right_iff.mpr fun h ↦ (hx h).elim,
          ite_eq_left_iff.mpr fun h ↦ (h h1).elim, zero_add]
        have h2 : (1 + 1 : ZMod p) = ((2 : ℕ) : ZMod p) := by norm_num
        rw [h2, ZMod.val_natCast_of_lt (by omega : 2 < p)]
      · have hpow := pow_half_sub_one_of_legendreSym_eq_neg_one hp hm1
        rw [hpow, neg_add_cancel, ZMod.val_zero, ite_eq_right_iff.mpr fun h ↦ (hx h).elim,
          ite_eq_right_iff.mpr fun h ↦ by omega, add_zero]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_ite, Finset.sum_const, smul_zero, add_zero,
    card_filter_legendreSym_sub_first_eq_one hp γ, smul_eq_mul]
  omega

/-- Degree of `polyFamilyNegOne γ` is `(p - 1) / 2` for every odd prime `p ≠ 2`. -/
theorem natDegree_polyFamilyNegOne (hp : p ≠ 2) (γ : ZMod p) :
    (polyFamilyNegOne γ).natDegree = (p - 1) / 2 := by
  have hp_odd : p % 2 = 1 := (Fact.out : p.Prime).eq_two_or_odd.resolve_left hp
  have hp3 : 3 ≤ p := by
    have h2 := (Fact.out : p.Prime).two_le
    omega
  rw [polyFamilyNegOne_def, natDegree_add_eq_left_of_natDegree_lt, natDegree_neg,
    natDegree_X_sub_C_pow_half]
  rw [natDegree_one, natDegree_neg, natDegree_X_sub_C_pow_half]
  omega

/-- Leading coefficient of `polyFamilyNegOne γ` is `-1` for every odd prime `p ≠ 2`. -/
theorem leadingCoeff_polyFamilyNegOne (hp : p ≠ 2) (γ : ZMod p) :
    (polyFamilyNegOne γ).leadingCoeff = -1 := by
  have hp_odd : p % 2 = 1 := (Fact.out : p.Prime).eq_two_or_odd.resolve_left hp
  have hp3 : 3 ≤ p := by
    have h2 := (Fact.out : p.Prime).two_le
    omega
  rw [polyFamilyNegOne_def, leadingCoeff_add_of_degree_lt']
  · rw [leadingCoeff_neg, (monic_X_sub_C_pow_half γ).leadingCoeff]
  · rw [degree_one, ← Nat.cast_zero, degree_neg,
      degree_eq_natDegree (monic_X_sub_C_pow_half γ).ne_zero, natDegree_X_sub_C_pow_half]
    exact Nat.cast_lt.mpr (by omega)

/-- Range sum of `polyFamilyNegOne γ` is `p` for every odd prime `p ≠ 2`. -/
theorem polyRangeSum_polyFamilyNegOne (hp : p ≠ 2) (γ : ZMod p) :
    polyRangeSum (polyFamilyNegOne γ) = p := by
  obtain ⟨a, hleg⟩ := exists_legendreSym_val_eq_neg_one hp
  have ha : a ≠ 0 := ne_zero_of_legendreSym_val_eq_neg_one hleg
  have heq : (polyFamilyOne (a * γ)).comp (C a * X) = polyFamilyNegOne γ := by
    rw [polyFamilyOne_comp_C_mul_X hp hleg (a * γ), inv_mul_cancel_left₀ ha]
  have hcomp : (polyFamilyOne (a * γ)).comp (C a * X) =
      (polyFamilyOne (a * γ)).comp (C a * X + C 0) := by simp
  rw [← heq, hcomp, polyRangeSum_comp_affine _ ha 0, polyRangeSum_polyFamilyOne hp (a * γ)]

/-- Degree of `polyFamilyHalfSubOne γ` is `(p - 1) / 2` for every odd prime `p ≠ 2`. -/
theorem natDegree_polyFamilyHalfSubOne (hp : p ≠ 2) (γ : ZMod p) :
    (polyFamilyHalfSubOne γ).natDegree = (p - 1) / 2 := by
  have hp_odd : p % 2 = 1 := (Fact.out : p.Prime).eq_two_or_odd.resolve_left hp
  have hp3 : 3 ≤ p := by
    have h2 := (Fact.out : p.Prime).two_le
    omega
  have hc_ne : (((p - 1) / 2 : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have hsub_eq : (X - C γ : Polynomial (ZMod p)) ^ ((p - 1) / 2) - 1 =
      (X - C γ) ^ ((p - 1) / 2) + C (-1 : ZMod p) := by
    simp [sub_eq_add_neg]
  rw [polyFamilyHalfSubOne_def, natDegree_C_mul hc_ne, hsub_eq,
    natDegree_add_eq_left_of_natDegree_lt, natDegree_X_sub_C_pow_half]
  rw [natDegree_C, natDegree_X_sub_C_pow_half]
  omega

/-- Leading coefficient of `polyFamilyHalfSubOne γ` is `((p - 1) / 2 : ZMod p)` for every odd
prime `p ≠ 2`. -/
theorem leadingCoeff_polyFamilyHalfSubOne (hp : p ≠ 2) (γ : ZMod p) :
    (polyFamilyHalfSubOne γ).leadingCoeff = (((p - 1) / 2 : ℕ) : ZMod p) := by
  have hp_odd : p % 2 = 1 := (Fact.out : p.Prime).eq_two_or_odd.resolve_left hp
  have hp3 : 3 ≤ p := by
    have h2 := (Fact.out : p.Prime).two_le
    omega
  have hsub_eq : (X - C γ : Polynomial (ZMod p)) ^ ((p - 1) / 2) - 1 =
      (X - C γ) ^ ((p - 1) / 2) + C (-1 : ZMod p) := by
    simp [sub_eq_add_neg]
  rw [polyFamilyHalfSubOne_def, leadingCoeff_mul, leadingCoeff_C, hsub_eq,
    leadingCoeff_add_of_degree_lt', (monic_X_sub_C_pow_half γ).leadingCoeff, mul_one]
  rw [degree_C (by norm_num : (-1 : ZMod p) ≠ 0), ← Nat.cast_zero,
    degree_eq_natDegree (monic_X_sub_C_pow_half γ).ne_zero, natDegree_X_sub_C_pow_half]
  exact Nat.cast_lt.mpr (by omega)

/-- Range sum of `polyFamilyHalfSubOne γ` is `p` for every odd prime `p ≠ 2`. -/
theorem polyRangeSum_polyFamilyHalfSubOne (hp : p ≠ 2) (γ : ZMod p) :
    polyRangeSum (polyFamilyHalfSubOne γ) = p := by
  have hp_odd : p % 2 = 1 := (Fact.out : p.Prime).eq_two_or_odd.resolve_left hp
  have hp3 : 3 ≤ p := by
    have h2 := (Fact.out : p.Prime).two_le
    omega
  have hsum_p : (((p - 1) / 2 : ℕ) : ZMod p) + (((p + 1) / 2 : ℕ) : ZMod p) = 0 := by
    rw [← Nat.cast_add, show (p - 1) / 2 + (p + 1) / 2 = p by omega, ZMod.natCast_self]
  have hneg_half : -(((p - 1) / 2 : ℕ) : ZMod p) = (((p + 1) / 2 : ℕ) : ZMod p) :=
    neg_eq_of_add_eq_zero_right hsum_p
  have htwice : (((p - 1) / 2 : ℕ) : ZMod p) * (-2 : ZMod p) = 1 := by
    have h1 : (((p - 1) / 2 : ℕ) : ZMod p) * (-2 : ZMod p) =
        -((2 : ZMod p) * (((p - 1) / 2 : ℕ) : ZMod p)) := by ring
    rw [h1, ← Nat.cast_ofNat, ← Nat.cast_mul, show 2 * ((p - 1) / 2) = p - 1 by omega,
      Nat.cast_sub (by omega : 1 ≤ p), ZMod.natCast_self, Nat.cast_one, zero_sub, neg_neg]
  rw [polyRangeSum_def]
  have hterm : ∀ x : ZMod p, ((polyFamilyHalfSubOne γ).eval x).val =
      (if x = γ then (p + 1) / 2 else 0) +
        (if legendreSym p ((x - γ : ZMod p).val : ℤ) = -1 then 1 else 0) := fun x ↦ by
    simp only [polyFamilyHalfSubOne_def, eval_mul, eval_C, eval_sub, eval_pow, eval_X, eval_one]
    by_cases hx : x = γ
    · subst hx
      simp [zero_pow (by omega : (p - 1) / 2 ≠ 0), hneg_half,
        ZMod.val_natCast_of_lt (by omega : (p + 1) / 2 < p)]
    · have hne : (((x - γ : ZMod p).val : ℤ) : ZMod p) ≠ 0 := by
        simpa [sub_eq_zero] using hx
      rcases legendreSym.eq_one_or_neg_one p hne with h1 | hm1
      · have hpow := pow_half_sub_one_of_legendreSym_eq_one hp h1
        rw [hpow, sub_self, mul_zero, ZMod.val_zero, ite_eq_right_iff.mpr fun h ↦ (hx h).elim,
          ite_eq_right_iff.mpr fun h ↦ by omega, add_zero]
      · have hpow := pow_half_sub_one_of_legendreSym_eq_neg_one hp hm1
        have hm2 : (-1 - 1 : ZMod p) = -2 := by ring
        rw [hpow, hm2, htwice, ZMod.val_one, ite_eq_right_iff.mpr fun h ↦ (hx h).elim,
          ite_eq_left_iff.mpr fun h ↦ (h hm1).elim, zero_add]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_ite, Finset.sum_const, smul_zero, add_zero,
    card_filter_legendreSym_sub_first_eq_neg_one hp γ, smul_eq_mul, mul_one]
  omega

/-- Degree of `polyFamilyHalfAddOne γ` is `(p - 1) / 2` for every odd prime `p ≠ 2`. -/
theorem natDegree_polyFamilyHalfAddOne (hp : p ≠ 2) (γ : ZMod p) :
    (polyFamilyHalfAddOne γ).natDegree = (p - 1) / 2 := by
  have hp_odd : p % 2 = 1 := (Fact.out : p.Prime).eq_two_or_odd.resolve_left hp
  have hp3 : 3 ≤ p := by
    have h2 := (Fact.out : p.Prime).two_le
    omega
  have hc_ne : (((p + 1) / 2 : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  rw [polyFamilyHalfAddOne_def, natDegree_C_mul hc_ne,
    natDegree_add_eq_left_of_natDegree_lt, natDegree_X_sub_C_pow_half]
  rw [natDegree_one, natDegree_X_sub_C_pow_half]
  omega

/-- Leading coefficient of `polyFamilyHalfAddOne γ` is `((p + 1) / 2 : ZMod p)` for every odd
prime `p ≠ 2`. -/
theorem leadingCoeff_polyFamilyHalfAddOne (hp : p ≠ 2) (γ : ZMod p) :
    (polyFamilyHalfAddOne γ).leadingCoeff = (((p + 1) / 2 : ℕ) : ZMod p) := by
  have hp_odd : p % 2 = 1 := (Fact.out : p.Prime).eq_two_or_odd.resolve_left hp
  have hp3 : 3 ≤ p := by
    have h2 := (Fact.out : p.Prime).two_le
    omega
  rw [polyFamilyHalfAddOne_def, leadingCoeff_mul, leadingCoeff_C,
    leadingCoeff_add_of_degree_lt', (monic_X_sub_C_pow_half γ).leadingCoeff, mul_one]
  rw [degree_one, ← Nat.cast_zero,
    degree_eq_natDegree (monic_X_sub_C_pow_half γ).ne_zero, natDegree_X_sub_C_pow_half]
  exact Nat.cast_lt.mpr (by omega)

/-- Range sum of `polyFamilyHalfAddOne γ` is `p` for every odd prime `p ≠ 2`. -/
theorem polyRangeSum_polyFamilyHalfAddOne (hp : p ≠ 2) (γ : ZMod p) :
    polyRangeSum (polyFamilyHalfAddOne γ) = p := by
  obtain ⟨a, hleg⟩ := exists_legendreSym_val_eq_neg_one hp
  have ha : a ≠ 0 := ne_zero_of_legendreSym_val_eq_neg_one hleg
  have heq : (polyFamilyHalfSubOne (a * γ)).comp (C a * X) = polyFamilyHalfAddOne γ := by
    rw [polyFamilyHalfSubOne_comp_C_mul_X hp hleg (a * γ), inv_mul_cancel_left₀ ha]
  have hcomp : (polyFamilyHalfSubOne (a * γ)).comp (C a * X) =
      (polyFamilyHalfSubOne (a * γ)).comp (C a * X + C 0) := by simp
  rw [← heq, hcomp, polyRangeSum_comp_affine _ ha 0,
    polyRangeSum_polyFamilyHalfSubOne hp (a * γ)]

end ForwardProperties

section UnicityClassification

variable {p : ℕ} [Fact p.Prime]

/-- Uniqueness for leading coefficient `1`: for every odd prime `p ≠ 2`, any polynomial
`f : Polynomial (ZMod p)` of degree `(p - 1) / 2` with `polyRangeSum f = p` and
`f.leadingCoeff = 1` equals `polyFamilyOne γ = (X - C γ) ^ ((p - 1) / 2) + 1` for some
`γ : ZMod p`. -/
theorem eq_polyFamilyOne_of_leadingCoeff_eq_one (hp : p ≠ 2) {f : Polynomial (ZMod p)}
    (hdeg : f.natDegree = (p - 1) / 2) (hsum : polyRangeSum f = p) (hlc : f.leadingCoeff = 1) :
    ∃ γ : ZMod p, f = polyFamilyOne γ := by
  have hp_odd : p % 2 = 1 := (Fact.out : p.Prime).eq_two_or_odd.resolve_left hp
  have hp3 : 3 ≤ p := by
    have h2 := (Fact.out : p.Prime).two_le
    omega
  set A : Finset (ZMod p) := Finset.univ.filter fun x : ZMod p ↦ f.eval x = 0
  have hA_card : A.card = (p - 1) / 2 := (splits_of_natDegree_eq_half_sub_one hdeg hsum).2.2
  have hB_card : (excessMultiset f).card = (p - 1) / 2 := by
    rw [card_excessMultiset_eq_card_roots hsum]
    exact hA_card
  have hcard_gamma := card_gamma_eq_leadingCoeff_val hp hdeg hsum
  have hlc_val : f.leadingCoeff.val = 1 := by rw [hlc, ZMod.val_one]
  rw [hlc_val] at hcard_gamma
  have hpos : 0 < (Finset.univ.filter fun γ : ZMod p ↦
      (∑ α ∈ A, legendreSym p ((α - γ : ZMod p).val : ℤ)) -
        ((excessMultiset f).map fun β ↦ legendreSym p ((β - γ : ZMod p).val : ℤ)).sum =
          (1 : ℤ) - p).card := by
    simpa only [Nat.cast_one] using (show _ = 1 from hcard_gamma) ▸ zero_lt_one
  obtain ⟨γ', hγ'⟩ := Finset.card_pos.mp hpos
  have hγ'_eq : (∑ α ∈ A, legendreSym p ((α - γ' : ZMod p).val : ℤ)) -
      ((excessMultiset f).map fun β ↦ legendreSym p ((β - γ' : ZMod p).val : ℤ)).sum =
        (1 : ℤ) - p :=
    (Finset.mem_filter.mp hγ').2
  have hA_ge : -(((p - 1) / 2 : ℕ) : ℤ) ≤
      ∑ α ∈ A, legendreSym p ((α - γ' : ZMod p).val : ℤ) := by
    have hsum_le : ∑ _α ∈ A, (-1 : ℤ) ≤ ∑ α ∈ A, legendreSym p ((α - γ' : ZMod p).val : ℤ) := by
      refine Finset.sum_le_sum fun α _ ↦ ?_
      by_cases h0 : (((α - γ' : ZMod p).val : ℤ) : ZMod p) = 0
      · rw [(legendreSym.eq_zero_iff p _).mpr h0]
        norm_num
      · rcases legendreSym.eq_one_or_neg_one p h0 with hleg1 | hm1
        · rw [hleg1]
          norm_num
        · rw [hm1]
    simpa [hA_card] using hsum_le
  have hB_le : ((excessMultiset f).map fun β ↦ legendreSym p ((β - γ' : ZMod p).val : ℤ)).sum ≤
      (((p - 1) / 2 : ℕ) : ℤ) := by
    have hsum_le : ((excessMultiset f).map fun β ↦ legendreSym p ((β - γ' : ZMod p).val : ℤ)).sum ≤
        ((excessMultiset f).map fun _β ↦ (1 : ℤ)).sum := by
      refine Multiset.sum_map_le_sum_map _ _ fun β _ ↦ ?_
      by_cases h0 : (((β - γ' : ZMod p).val : ℤ) : ZMod p) = 0
      · rw [(legendreSym.eq_zero_iff p _).mpr h0]
        norm_num
      · rcases legendreSym.eq_one_or_neg_one p h0 with hleg1 | hm1
        · rw [hleg1]
        · rw [hm1]
          norm_num
    simpa [hB_card] using hsum_le
  have hp_cast : ((1 : ℤ) - p) = -(((p - 1) / 2 : ℕ) : ℤ) - (((p - 1) / 2 : ℕ) : ℤ) := by
    omega
  have hA_sum_eq : ∑ α ∈ A, legendreSym p ((α - γ' : ZMod p).val : ℤ) =
      -(((p - 1) / 2 : ℕ) : ℤ) := by
    omega
  have hA_all_neg : ∀ α ∈ A, legendreSym p ((α - γ' : ZMod p).val : ℤ) = -1 := by
    by_contra hnot
    push Not at hnot
    obtain ⟨α₀, hα₀A, hα₀_ne⟩ := hnot
    have hα₀_ge : (0 : ℤ) ≤ legendreSym p ((α₀ - γ' : ZMod p).val : ℤ) := by
      by_cases h0 : (((α₀ - γ' : ZMod p).val : ℤ) : ZMod p) = 0
      · rw [(legendreSym.eq_zero_iff p _).mpr h0]
      · rcases legendreSym.eq_one_or_neg_one p h0 with hleg1 | hm1
        · rw [hleg1]; norm_num
        · exact absurd hm1 hα₀_ne
    have hrest : ∑ α ∈ A.erase α₀, (-1 : ℤ) ≤
        ∑ α ∈ A.erase α₀, legendreSym p ((α - γ' : ZMod p).val : ℤ) := by
      refine Finset.sum_le_sum fun α _ ↦ ?_
      by_cases h0 : (((α - γ' : ZMod p).val : ℤ) : ZMod p) = 0
      · rw [(legendreSym.eq_zero_iff p _).mpr h0]
        norm_num
      · rcases legendreSym.eq_one_or_neg_one p h0 with hleg1 | hm1
        · rw [hleg1]
          norm_num
        · rw [hm1]
    have hsplit_sum := Finset.add_sum_erase A
      (fun α ↦ legendreSym p ((α - γ' : ZMod p).val : ℤ)) hα₀A
    have herase_card : (A.erase α₀).card = (p - 1) / 2 - 1 := by
      rw [Finset.card_erase_of_mem hα₀A, hA_card]
    simp only [Finset.sum_const, herase_card, nsmul_eq_mul, mul_neg_one] at hrest
    omega
  refine ⟨γ', ?_⟩
  have hagree : A ⊆ Finset.univ.filter fun x : ZMod p ↦
      f.eval x = (polyFamilyOne γ').eval x := by
    intro α hα
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ α, ?_⟩
    have hf0 : f.eval α = 0 := (Finset.mem_filter.mp hα).2
    have hg0 : (polyFamilyOne γ').eval α = 0 := by
      simp only [polyFamilyOne_def, eval_add, eval_pow, eval_sub, eval_X, eval_C, eval_one]
      rw [pow_half_sub_one_of_legendreSym_eq_neg_one hp (hA_all_neg α hα), neg_add_cancel]
    rw [hf0, hg0]
  by_contra hne
  have hq0 : f - polyFamilyOne γ' ≠ 0 := sub_ne_zero.mpr hne
  have hf0 : f ≠ 0 := by
    rintro rfl
    simp at hdeg
    omega
  have hg0 : polyFamilyOne γ' ≠ 0 := by
    intro hg_zero
    have hdeg_g := natDegree_polyFamilyOne hp γ'
    rw [hg_zero, natDegree_zero] at hdeg_g
    omega
  have hf_d : f.degree = ((p - 1) / 2 : ℕ) := by rw [degree_eq_natDegree hf0, hdeg]
  have hg_d : (polyFamilyOne γ').degree = ((p - 1) / 2 : ℕ) := by
    rw [degree_eq_natDegree hg0, natDegree_polyFamilyOne hp γ']
  have hq_deg_lt : (f - polyFamilyOne γ').degree < f.degree :=
    degree_sub_lt_left (hf_d.trans hg_d.symm) hf0 (by rw [hlc, leadingCoeff_polyFamilyOne hp γ'])
  rw [degree_eq_natDegree hq0, hf_d] at hq_deg_lt
  have hq_nat_lt : (f - polyFamilyOne γ').natDegree < (p - 1) / 2 :=
    WithBot.coe_lt_coe.mp hq_deg_lt
  have hsub : A ⊆ (f - polyFamilyOne γ').roots.toFinset := by
    intro α hα
    rw [roots_toFinset_eq_filter_eval_eq_zero hq0, Finset.mem_filter]
    refine ⟨Finset.mem_univ α, ?_⟩
    rw [eval_sub, sub_eq_zero]
    exact (Finset.mem_filter.mp (hagree hα)).2
  have hle1 : A.card ≤ (f - polyFamilyOne γ').roots.toFinset.card := Finset.card_le_card hsub
  have hle2 : (f - polyFamilyOne γ').roots.toFinset.card ≤ (f - polyFamilyOne γ').roots.card :=
    Multiset.toFinset_card_le _
  have hle3 : (f - polyFamilyOne γ').roots.card ≤ (f - polyFamilyOne γ').natDegree :=
    card_roots' _
  omega

/-- Uniqueness for leading coefficient `-1`: for every odd prime `p ≠ 2`, any polynomial
`f : Polynomial (ZMod p)` of degree `(p - 1) / 2` with `polyRangeSum f = p` and
`f.leadingCoeff = -1` equals `polyFamilyNegOne γ = -((X - C γ) ^ ((p - 1) / 2)) + 1` for some
`γ : ZMod p`. -/
theorem eq_polyFamilyNegOne_of_leadingCoeff_eq_neg_one (hp : p ≠ 2) {f : Polynomial (ZMod p)}
    (hdeg : f.natDegree = (p - 1) / 2) (hsum : polyRangeSum f = p) (hlc : f.leadingCoeff = -1) :
    ∃ γ : ZMod p, f = polyFamilyNegOne γ := by
  obtain ⟨a, hleg⟩ := exists_legendreSym_val_eq_neg_one hp
  have ha : a ≠ 0 := ne_zero_of_legendreSym_val_eq_neg_one hleg
  obtain ⟨hg_deg, hg_sum, hg_lc⟩ := comp_C_mul_X_of_legendreSym_eq_neg_one hp hdeg hsum hleg
  rw [hlc, neg_neg] at hg_lc
  obtain ⟨γ', hg_eq⟩ := eq_polyFamilyOne_of_leadingCoeff_eq_one hp hg_deg hg_sum hg_lc
  refine ⟨a * γ', ?_⟩
  have hcomp_id : (f.comp (C a * X)).comp (C a⁻¹ * X) = f := by
    rw [comp_assoc, mul_comp, C_comp, X_comp, ← mul_assoc, ← map_mul, mul_inv_cancel₀ ha,
      map_one, one_mul, comp_X]
  rw [← hcomp_id, hg_eq, polyFamilyOne_comp_C_mul_X hp (legendreSym_inv_val_eq_neg_one hp hleg),
    inv_inv]

/-- Uniqueness for leading coefficient `((p - 1) / 2 : ZMod p)`: for primes `23 ≤ p`, any
polynomial `f : Polynomial (ZMod p)` of degree `(p - 1) / 2` with `polyRangeSum f = p` and
`f.leadingCoeff = ((p - 1) / 2 : ZMod p)` equals
`polyFamilyHalfSubOne γ = C (((p - 1) / 2 : ℕ) : ZMod p) * ((X - C γ) ^ ((p - 1) / 2) - 1)` for
some `γ : ZMod p`. -/
theorem eq_polyFamilyHalfSubOne_of_leadingCoeff_eq (hp : 23 ≤ p) {f : Polynomial (ZMod p)}
    (hdeg : f.natDegree = (p - 1) / 2) (hsum : polyRangeSum f = p)
    (hlc : f.leadingCoeff = (((p - 1) / 2 : ℕ) : ZMod p)) :
    ∃ γ : ZMod p, f = polyFamilyHalfSubOne γ := by
  have hp2 : p ≠ 2 := by omega
  have hp_odd : p % 2 = 1 := (Fact.out : p.Prime).eq_two_or_odd.resolve_left hp2
  obtain ⟨β', hcount_ge, hbranch⟩ :=
    exists_excess_high_mult_of_leadingCoeff_eq_half_sub_one hp hdeg hsum hlc
  have hc_val : f.leadingCoeff.val = (p - 1) / 2 := by
    rw [hlc, ZMod.val_natCast_of_lt (by omega : (p - 1) / 2 < p)]
  rw [hc_val] at hbranch
  set A : Finset (ZMod p) := Finset.univ.filter fun x : ZMod p ↦ f.eval x = 0
  have hA_card : A.card = (p - 1) / 2 := (splits_of_natDegree_eq_half_sub_one hdeg hsum).2.2
  have hB_card : (excessMultiset f).card = (p - 1) / 2 := by
    rw [card_excessMultiset_eq_card_roots hsum]
    exact hA_card
  let B' : Multiset (ZMod p) :=
    (excessMultiset f) - Multiset.replicate ((excessMultiset f).count β') β'
  have hB_split : excessMultiset f =
      Multiset.replicate ((excessMultiset f).count β') β' + B' := by
    rw [add_comm]
    exact (Multiset.sub_add_cancel (Multiset.le_count_iff_replicate_le.mp (le_refl _))).symm
  have hB'_card : B'.card ≤ 1 := by
    have hsub_card : B'.card = (excessMultiset f).card - (excessMultiset f).count β' := by
      rw [Multiset.card_sub (Multiset.le_count_iff_replicate_le.mp (le_refl _)),
        Multiset.card_replicate]
    omega
  have hB_sum_eq : ((excessMultiset f).map fun β ↦ legendreSym p ((β - β' : ZMod p).val : ℤ)).sum =
      (B'.map fun β ↦ legendreSym p ((β - β' : ZMod p).val : ℤ)).sum := by
    conv_lhs => rw [hB_split]
    rw [Multiset.map_add, Multiset.sum_add, Multiset.map_replicate, Multiset.sum_replicate,
      sub_self, ZMod.val_zero, Nat.cast_zero, legendreSym.at_zero, smul_zero, zero_add]
  have hB'_sum_le : (B'.map fun β ↦ legendreSym p ((β - β' : ZMod p).val : ℤ)).sum ≤ 1 := by
    have hsum_le : (B'.map fun β ↦ legendreSym p ((β - β' : ZMod p).val : ℤ)).sum ≤
        (B'.map fun _β ↦ (1 : ℤ)).sum := by
      refine Multiset.sum_map_le_sum_map _ _ fun β _ ↦ ?_
      by_cases h0 : (((β - β' : ZMod p).val : ℤ) : ZMod p) = 0
      · rw [(legendreSym.eq_zero_iff p _).mpr h0]
        norm_num
      · rcases legendreSym.eq_one_or_neg_one p h0 with hleg1 | hm1
        · rw [hleg1]
        · rw [hm1]
          norm_num
    simp only [Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul, mul_one] at hsum_le
    omega
  have hB'_sum_ge : (-1 : ℤ) ≤
      (B'.map fun β ↦ legendreSym p ((β - β' : ZMod p).val : ℤ)).sum := by
    have hsum_le : (B'.map fun _β ↦ (-1 : ℤ)).sum ≤
        (B'.map fun β ↦ legendreSym p ((β - β' : ZMod p).val : ℤ)).sum := by
      refine Multiset.sum_map_le_sum_map _ _ fun β _ ↦ ?_
      by_cases h0 : (((β - β' : ZMod p).val : ℤ) : ZMod p) = 0
      · rw [(legendreSym.eq_zero_iff p _).mpr h0]
        norm_num
      · rcases legendreSym.eq_one_or_neg_one p h0 with hleg1 | hm1
        · rw [hleg1]
          norm_num
        · rw [hm1]
    simp only [Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul, mul_neg_one] at hsum_le
    omega
  have hA_sum_ge : (((p - 3) / 2 : ℕ) : ℤ) ≤
      ∑ α ∈ A, legendreSym p ((α - β' : ZMod p).val : ℤ) := by
    rw [hB_sum_eq] at hbranch
    omega
  set A_pos : Finset (ZMod p) :=
    A.filter fun α : ZMod p ↦ legendreSym p ((α - β' : ZMod p).val : ℤ) = 1
  have hA_pos_card : (p - 3) / 2 ≤ A_pos.card := by
    have hsplit_A : ∑ α ∈ A, legendreSym p ((α - β' : ZMod p).val : ℤ) =
        (∑ α ∈ A_pos, legendreSym p ((α - β' : ZMod p).val : ℤ)) +
          ∑ α ∈ A \ A_pos, legendreSym p ((α - β' : ZMod p).val : ℤ) := by
      rw [add_comm]
      exact (Finset.sum_sdiff (Finset.filter_subset _ A)).symm
    have hpos_sum : ∑ α ∈ A_pos, legendreSym p ((α - β' : ZMod p).val : ℤ) =
        (A_pos.card : ℤ) := by
      have h1 : ∀ α ∈ A_pos, legendreSym p ((α - β' : ZMod p).val : ℤ) = 1 :=
        fun α hα ↦ (Finset.mem_filter.mp hα).2
      rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hnonpos_sum : ∑ α ∈ A \ A_pos, legendreSym p ((α - β' : ZMod p).val : ℤ) ≤ 0 := by
      refine Finset.sum_nonpos fun α hα ↦ ?_
      have hnot1 : legendreSym p ((α - β' : ZMod p).val : ℤ) ≠ 1 := by
        intro h1
        exact (Finset.mem_sdiff.mp hα).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hα).1, h1⟩)
      by_cases h0 : (((α - β' : ZMod p).val : ℤ) : ZMod p) = 0
      · rw [(legendreSym.eq_zero_iff p _).mpr h0]
      · rcases legendreSym.eq_one_or_neg_one p h0 with h1 | hm1
        · exact absurd h1 hnot1
        · rw [hm1]; norm_num
    omega
  set N_neg : Finset (ZMod p) :=
    Finset.univ.filter fun x : ZMod p ↦ legendreSym p ((x - β' : ZMod p).val : ℤ) = -1
  have hN_neg_card : N_neg.card = (p - 1) / 2 :=
    card_filter_legendreSym_sub_first_eq_neg_one hp2 β'
  set N_agree : Finset (ZMod p) :=
    N_neg.filter fun x : ZMod p ↦ f.eval x = (polyFamilyHalfSubOne β').eval x
  have htwice : (((p - 1) / 2 : ℕ) : ZMod p) * (-2 : ZMod p) = 1 := by
    have h1 : (((p - 1) / 2 : ℕ) : ZMod p) * (-2 : ZMod p) =
        -((2 : ZMod p) * (((p - 1) / 2 : ℕ) : ZMod p)) := by ring
    rw [h1, ← Nat.cast_ofNat, ← Nat.cast_mul, show 2 * ((p - 1) / 2) = p - 1 by omega,
      Nat.cast_sub (by omega : 1 ≤ p), ZMod.natCast_self, Nat.cast_one, zero_sub, neg_neg]
  have hN_sub : N_neg \ N_agree ⊆ (A \ A_pos) ∪ B'.toFinset := by
    intro x hx
    obtain ⟨hxN, hx_not_agree⟩ := Finset.mem_sdiff.mp hx
    have hx_leg : legendreSym p ((x - β' : ZMod p).val : ℤ) = -1 :=
      (Finset.mem_filter.mp hxN).2
    have hx_ne_β' : x ≠ β' := by
      rintro rfl
      simp at hx_leg
    have hg_eval : (polyFamilyHalfSubOne β').eval x = 1 := by
      simp only [polyFamilyHalfSubOne_def, eval_mul, eval_C, eval_sub, eval_pow, eval_X, eval_one]
      rw [pow_half_sub_one_of_legendreSym_eq_neg_one hp2 hx_leg]
      have hm2 : (-1 - 1 : ZMod p) = -2 := by ring
      rw [hm2, htwice]
    have hf_ne_one : f.eval x ≠ 1 := by
      intro h1
      exact hx_not_agree (Finset.mem_filter.mpr ⟨hxN, h1.trans hg_eval.symm⟩)
    rw [Finset.mem_union]
    by_cases hf0 : f.eval x = 0
    · left
      rw [Finset.mem_sdiff]
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ x, hf0⟩, ?_⟩
      intro hpos
      have h1 := (Finset.mem_filter.mp hpos).2
      omega
    · right
      rw [Multiset.mem_toFinset]
      have hval_ne0 : (f.eval x).val ≠ 0 := by
        intro h0
        exact hf0 (by rw [← ZMod.natCast_zmod_val (f.eval x), h0, Nat.cast_zero])
      have hval_ne1 : (f.eval x).val ≠ 1 := by
        intro h1
        exact hf_ne_one (by rw [← ZMod.natCast_zmod_val (f.eval x), h1, Nat.cast_one])
      have hmemB : x ∈ excessMultiset f := by
        rw [mem_excessMultiset]
        omega
      rw [hB_split, Multiset.mem_add] at hmemB
      rcases hmemB with hrep | hB'
      · exact absurd (Multiset.eq_of_mem_replicate hrep) hx_ne_β'
      · exact hB'
  have hN_agree_card : (p - 5) / 2 ≤ N_agree.card := by
    have hdiff_le : (N_neg \ N_agree).card ≤ (A \ A_pos).card + B'.toFinset.card :=
      (Finset.card_le_card hN_sub).trans (Finset.card_union_le _ _)
    have hdiff_eq : (N_neg \ N_agree).card = N_neg.card - N_agree.card :=
      Finset.card_sdiff_of_subset (Finset.filter_subset _ N_neg)
    have hA_diff_eq : (A \ A_pos).card = A.card - A_pos.card :=
      Finset.card_sdiff_of_subset (Finset.filter_subset _ A)
    have hB'_toFinset_le : B'.toFinset.card ≤ B'.card := Multiset.toFinset_card_le B'
    omega
  have hdisj : Disjoint A_pos N_agree := by
    rw [Finset.disjoint_left]
    intro x hxA hxN
    have h1 := (Finset.mem_filter.mp hxA).2
    have hm1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hxN).1).2
    omega
  have hunion_sub : A_pos ∪ N_agree ⊆
      Finset.univ.filter fun x : ZMod p ↦ f.eval x = (polyFamilyHalfSubOne β').eval x := by
    intro x hx
    rw [Finset.mem_union] at hx
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ x, ?_⟩
    rcases hx with hxA | hxN
    · obtain ⟨hx_root, hx_leg⟩ := Finset.mem_filter.mp hxA
      have hf0 : f.eval x = 0 := (Finset.mem_filter.mp hx_root).2
      have hg0 : (polyFamilyHalfSubOne β').eval x = 0 := by
        simp only [polyFamilyHalfSubOne_def, eval_mul, eval_C, eval_sub, eval_pow, eval_X, eval_one]
        rw [pow_half_sub_one_of_legendreSym_eq_one hp2 hx_leg, sub_self, mul_zero]
      rw [hf0, hg0]
    · exact (Finset.mem_filter.mp hxN).2
  have hagree_gt : (p - 1) / 2 <
      (Finset.univ.filter fun x : ZMod p ↦
        f.eval x = (polyFamilyHalfSubOne β').eval x).card := by
    have hcard_union : (A_pos ∪ N_agree).card = A_pos.card + N_agree.card :=
      Finset.card_union_of_disjoint hdisj
    have hle := Finset.card_le_card hunion_sub
    omega
  refine ⟨β', eq_of_natDegree_le_of_card_eq_gt (by omega) ?_ hagree_gt⟩
  rw [natDegree_polyFamilyHalfSubOne hp2 β']

/-- Uniqueness for leading coefficient `((p + 1) / 2 : ZMod p)`: for primes `23 ≤ p`, any
polynomial `f : Polynomial (ZMod p)` of degree `(p - 1) / 2` with `polyRangeSum f = p` and
`f.leadingCoeff = ((p + 1) / 2 : ZMod p)` equals
`polyFamilyHalfAddOne γ = C (((p + 1) / 2 : ℕ) : ZMod p) * ((X - C γ) ^ ((p - 1) / 2) + 1)` for
some `γ : ZMod p`. -/
theorem eq_polyFamilyHalfAddOne_of_leadingCoeff_eq (hp : 23 ≤ p) {f : Polynomial (ZMod p)}
    (hdeg : f.natDegree = (p - 1) / 2) (hsum : polyRangeSum f = p)
    (hlc : f.leadingCoeff = (((p + 1) / 2 : ℕ) : ZMod p)) :
    ∃ γ : ZMod p, f = polyFamilyHalfAddOne γ := by
  have hp2 : p ≠ 2 := by omega
  have hp_odd : p % 2 = 1 := (Fact.out : p.Prime).eq_two_or_odd.resolve_left hp2
  obtain ⟨a, hleg⟩ := exists_legendreSym_val_eq_neg_one hp2
  have ha : a ≠ 0 := ne_zero_of_legendreSym_val_eq_neg_one hleg
  obtain ⟨hg_deg, hg_sum, hg_lc⟩ := comp_C_mul_X_of_legendreSym_eq_neg_one hp2 hdeg hsum hleg
  have hsum_p : (((p - 1) / 2 : ℕ) : ZMod p) + (((p + 1) / 2 : ℕ) : ZMod p) = 0 := by
    rw [← Nat.cast_add, show (p - 1) / 2 + (p + 1) / 2 = p by omega, ZMod.natCast_self]
  have hneg_half : -(((p + 1) / 2 : ℕ) : ZMod p) = (((p - 1) / 2 : ℕ) : ZMod p) :=
    neg_eq_of_add_eq_zero_left hsum_p
  rw [hlc, hneg_half] at hg_lc
  obtain ⟨γ', hg_eq⟩ := eq_polyFamilyHalfSubOne_of_leadingCoeff_eq hp hg_deg hg_sum hg_lc
  refine ⟨a * γ', ?_⟩
  have hcomp_id : (f.comp (C a * X)).comp (C a⁻¹ * X) = f := by
    rw [comp_assoc, mul_comp, C_comp, X_comp, ← mul_assoc, ← map_mul, mul_inv_cancel₀ ha,
      map_one, one_mul, comp_X]
  rw [← hcomp_id, hg_eq,
    polyFamilyHalfSubOne_comp_C_mul_X hp2 (legendreSym_inv_val_eq_neg_one hp2 hleg), inv_inv]

/-- Complete classification of minimal-degree small range sum polynomials: for any prime `23 ≤ p`,
every polynomial `f : Polynomial (ZMod p)` of degree `(p - 1) / 2` with `polyRangeSum f = p`
equals `polyFamilyOne γ`, `polyFamilyNegOne γ`, `polyFamilyHalfSubOne γ`, or
`polyFamilyHalfAddOne γ` for some `γ : ZMod p`. -/
theorem classification_of_natDegree_eq_half_sub_one (hp : 23 ≤ p) {f : Polynomial (ZMod p)}
    (hdeg : f.natDegree = (p - 1) / 2) (hsum : polyRangeSum f = p) :
    ∃ γ : ZMod p,
      f = polyFamilyOne γ ∨
      f = polyFamilyNegOne γ ∨
      f = polyFamilyHalfSubOne γ ∨
      f = polyFamilyHalfAddOne γ := by
  have hp2 : p ≠ 2 := by omega
  rcases leadingCoeff_mem_of_natDegree_eq_half_sub_one hp hdeg hsum with
    hlc1 | hlc_half_sub | hlc_half_add | hlc_neg1
  · obtain ⟨γ, rfl⟩ := eq_polyFamilyOne_of_leadingCoeff_eq_one hp2 hdeg hsum hlc1
    exact ⟨γ, Or.inl rfl⟩
  · obtain ⟨γ, rfl⟩ := eq_polyFamilyHalfSubOne_of_leadingCoeff_eq hp hdeg hsum hlc_half_sub
    exact ⟨γ, Or.inr (Or.inr (Or.inl rfl))⟩
  · obtain ⟨γ, rfl⟩ := eq_polyFamilyHalfAddOne_of_leadingCoeff_eq hp hdeg hsum hlc_half_add
    exact ⟨γ, Or.inr (Or.inr (Or.inr rfl))⟩
  · obtain ⟨γ, rfl⟩ := eq_polyFamilyNegOne_of_leadingCoeff_eq_neg_one hp2 hdeg hsum hlc_neg1
    exact ⟨γ, Or.inr (Or.inl rfl)⟩

end UnicityClassification

section Benchmarks

/-- Joint intended-domain non-vacuity witness: for any prime `p` with `23 ≤ p`, all four canonical
families satisfy `f.natDegree = (p - 1) / 2` and `polyRangeSum f = p`, inhabiting
`half_sub_one_le_natDegree_of_polyRangeSum_eq`, `splits_of_natDegree_eq_half_sub_one`,
`leadingCoeff_mem_of_natDegree_eq_half_sub_one`, and `classification_of_natDegree_eq_half_sub_one`.
-/
theorem four_families_joint_witness {p : ℕ} [Fact p.Prime] (hp : 23 ≤ p) (γ : ZMod p) :
    (polyFamilyOne γ).natDegree = (p - 1) / 2 ∧
      polyRangeSum (polyFamilyOne γ) = p ∧
      (polyFamilyNegOne γ).natDegree = (p - 1) / 2 ∧
      polyRangeSum (polyFamilyNegOne γ) = p ∧
      (polyFamilyHalfSubOne γ).natDegree = (p - 1) / 2 ∧
      polyRangeSum (polyFamilyHalfSubOne γ) = p ∧
      (polyFamilyHalfAddOne γ).natDegree = (p - 1) / 2 ∧
      polyRangeSum (polyFamilyHalfAddOne γ) = p := by
  have hp2 : p ≠ 2 := by omega
  exact ⟨natDegree_polyFamilyOne hp2 γ, polyRangeSum_polyFamilyOne hp2 γ,
    natDegree_polyFamilyNegOne hp2 γ, polyRangeSum_polyFamilyNegOne hp2 γ,
    natDegree_polyFamilyHalfSubOne hp2 γ, polyRangeSum_polyFamilyHalfSubOne hp2 γ,
    natDegree_polyFamilyHalfAddOne hp2 γ, polyRangeSum_polyFamilyHalfAddOne hp2 γ⟩

end Benchmarks

end Papers.arxiv_2409_03413
