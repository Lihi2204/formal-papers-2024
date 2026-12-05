module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bidushi Sharma, Dhiren Kumar Basnet,
   "Construction of Permutation Polynomials over Finite Fields with the help of SCR
   polynomials", arXiv:2404.00927, https://arxiv.org/abs/2404.00927. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_00927.LowDegreeSCR

/-!
# Permutation Polynomials via Cubic and Reciprocal SCR Polynomials

This module formalizes Section 3 results `\label{3.13}` through `\label{3.15}` of
`arXiv:2404.00927v1`, including:
- even-characteristic degree-three SCR permutation polynomials (`\label{3.13}`);
- odd-characteristic degree-`q + 1` reciprocal SCR permutation polynomials with base-field
  (`a ∈ F*`, `\label{3.14}`, repaired to require `a ^ 2 - b ^ 2` to be a nonzero square in `F`)
  and extension-field (`a ∉ F`, `\label{3.15}` part (1), repaired to require
  `(Algebra.trace F E a) ^ 2 - (2 * b) ^ 2` to be a nonzero square in `F`) coefficients;
- even-characteristic degree-`q + 1` reciprocal SCR permutation polynomials (`\label{3.15}`
  part (2)).

## Main declarations

- `Papers.«arxiv-2404.00927».permutes_mul_cubic_even_iff`: even-char degree-3 SCR (`\label{3.13}`).
- `Papers.«arxiv-2404.00927».permutes_mul_recip_quad_base_odd_iff`: odd-char degree-`q + 1`
  with `a ∈ F*` (`\label{3.14}`, repaired).
- `Papers.«arxiv-2404.00927».permutes_mul_recip_quad_ext_odd_iff`: odd-char degree-`q + 1`
  with `a ∉ F` (`\label{3.15}`(1), repaired).
- `Papers.«arxiv-2404.00927».permutes_mul_recip_quad_ext_even_iff`: even-char degree-`q + 1`
  with `a ∉ F` (`\label{3.15}`(2)).

## Source correspondence

- `main.tex` (`arXiv:2404.00927v1`), Section 3:
  `\label{3.13}`–`\label{3.15}`.

## Formalization notes

- Theorems 3.14 (`\label{3.14}`) and 3.15(1) (`\label{3.15}`) inherit the sign flip of
  Lemma 3.8 (`\label{3.8}`) and require `a ^ 2 - b ^ 2` (respectively
  `(Algebra.trace F E a) ^ 2 - (2 * b) ^ 2`) to be a nonzero square in `F` rather than a
  nonzero non-square.
- Theorem 3.16 (`\label{3.16}`) contains a typographical variable slip `s ∈ F_{q^2} \ F_q` for
  `δ ∈ F_{q^2} \ F_q` in its statement.
- Theorem 3.17 (`\label{3.17}`) requires `2 ≤ f.natDegree` and `f.eval₂ (algebraMap F E) δ ≠ 0`
  so that `C(x)` does not vanish on `mu F E` (when `deg f = 1`) and has exact degree `f.natDegree`
  (when `deg f = 2` and `f(δ) = 0`).
-/

@[expose] public section

namespace Papers.arxiv_2404_00927

open Polynomial Finset

section CubicEven

variable (F E : Type*) [Field F] [Fintype F] [CharP F 2] [Algebra (ZMod 2) F]
  [Field E] [Finite E] [Algebra F E]

omit [CharP F 2] [Algebra (ZMod 2) F] in
/-- Helper: in characteristic `2` with `[E : F] = 2`, `algebraMap F E (Algebra.trace F E x)`
equals `x + frobq F E x`. -/
private theorem algebraMap_trace_quad_even (hdeg : Module.finrank F E = 2) (x : E) :
    algebraMap F E (Algebra.trace F E x) = x + frobq F E x := by
  have : Fintype E := Fintype.ofFinite E
  have hq_pos : 0 < qCard F := Fintype.card_pos
  have htr := FiniteField.algebraMap_trace_eq_sum_pow F E x
  rw [hdeg, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at htr
  simpa [pow_zero, pow_one, frobq_apply] using htr

omit [CharP F 2] [Algebra (ZMod 2) F] in
/-- Helper: in characteristic `2` with `[E : F] = 2`, `algebraMap F E (Algebra.norm F x)`
equals `x * frobq F E x`. -/
private theorem algebraMap_norm_quad_even (hdeg : Module.finrank F E = 2) (x : E) :
    algebraMap F E (Algebra.norm F x) = x * frobq F E x := by
  have : Fintype E := Fintype.ofFinite E
  have hnorm := FiniteField.algebraMap_norm_eq_pow_sum F E x
  rw [hdeg, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hnorm
  simpa [pow_zero, pow_one, pow_add, frobq_apply] using hnorm

/-- Theorem 3.13 (`\label{3.13}`): for `q = 2 ^ m`, admissible `B` of index `r`, `a ∉ F`,
`b ∈ F*`, `Algebra.norm F a + b ^ 2 ≠ 0`, and `s ≡ r + 3 [MOD q + 1]`,
`x ^ s * B(x ^ (q - 1)) * (a ^ q + b * x ^ (q - 1) + b * x ^ (2 * (q - 1)) + a * x ^ (3 * (q - 1)))`
permutes `E` if and only if `Nat.Coprime s (q - 1)`, the trace condition
`Algebra.trace (ZMod 2) F ((Algebra.norm F a + b * Algebra.trace F E a + b ^ 2) ^ 3 /`
`((Algebra.trace F E a) ^ 2 * (Algebra.norm F a + b ^ 2) ^ 2)) = Algebra.trace (ZMod 2) F 1`
holds, and for every `δ ∉ F` the roots of the companion quadratic are not cubes in `F` (`m` even)
or in `E` (`m` odd). -/
theorem permutes_mul_cubic_even_iff (hdeg : Module.finrank F E = 2)
    {r s : ℕ} (hs0 : 0 < s) {B : E[X]} (hB : IsAdmissibleB F E r B)
    (hs : s ≡ r + 3 [MOD qCard F + 1])
    {a : E} (ha : a ∉ Set.range (algebraMap F E)) {b : F} (hb : b ≠ 0)
    (hab : Algebra.norm F a + b ^ 2 ≠ 0) :
    Function.Bijective
        (fun x : E ↦ x ^ s * B.eval (x ^ (qCard F - 1)) *
          (frobq F E a + algebraMap F E b * x ^ (qCard F - 1) +
            algebraMap F E b * (x ^ (qCard F - 1)) ^ 2 +
            a * (x ^ (qCard F - 1)) ^ 3)) ↔
      Nat.Coprime s (qCard F - 1) ∧
        Algebra.trace (ZMod 2) F
            ((Algebra.norm F a + b * Algebra.trace F E a + b ^ 2) ^ 3 /
              ((Algebra.trace F E a) ^ 2 * (Algebra.norm F a + b ^ 2) ^ 2)) =
          Algebra.trace (ZMod 2) F 1 ∧
        ∀ δ : E, δ ∉ Set.range (algebraMap F E) →
          (Even (Module.finrank (ZMod 2) F) →
            ∀ t : F,
              algebraMap F E (t ^ 2) +
                ((frobq F E δ + δ) ^ 3 * (a * frobq F E a + (algebraMap F E b) ^ 2) /
                  (a + frobq F E a) ^ 2) * algebraMap F E t +
                ((δ + frobq F E δ) ^ 6 * (frobq F E a + algebraMap F E b) ^ 3 *
                  (a + algebraMap F E b) ^ 3 / (a + frobq F E a) ^ 6) = 0 →
              ∀ u : F, u ^ 3 ≠ t) ∧
          (Odd (Module.finrank (ZMod 2) F) →
            ∀ t : E,
              t ^ 2 +
                ((frobq F E δ + δ) ^ 3 * (a * frobq F E a + (algebraMap F E b) ^ 2) /
                  (a + frobq F E a) ^ 2) * t +
                ((δ + frobq F E δ) ^ 6 * (frobq F E a + algebraMap F E b) ^ 3 *
                  (a + algebraMap F E b) ^ 3 / (a + frobq F E a) ^ 6) = 0 →
              ∀ u : E, u ^ 3 ≠ t) := by
  have : Fintype E := Fintype.ofFinite E
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : CharP E 2 := charP_of_injective_algebraMap' F 2
  have h2F : (2 : F) = 0 := CharP.cast_eq_zero F 2
  have h2E : (2 : E) = 0 := CharP.cast_eq_zero E 2
  have ha0 : a ≠ 0 := fun h0 ↦ ha ⟨0, by simp [h0]⟩
  let C : E[X] :=
    Polynomial.C a * X ^ 3 + Polynomial.C (algebraMap F E b) * X ^ 2 +
      Polynomial.C (algebraMap F E b) * X + Polynomial.C (frobq F E a)
  have hdegC : C.natDegree = 3 := by
    dsimp only [C]
    compute_degree!
  have hC0 : C ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at hdegC
    omega
  have hscr : IsSCR F E C := by
    refine ⟨hC0, 1, ?_⟩
    rw [hdegC, Polynomial.C_1, one_mul]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have hc0 : C.coeff 0 = frobq F E a := by
      dsimp only [C]
      simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
      norm_num
    have hc1 : C.coeff 1 = algebraMap F E b := by
      dsimp only [C]
      simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
      norm_num
    have hc2 : C.coeff 2 = algebraMap F E b := by
      dsimp only [C]
      simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
      norm_num
    have hc3 : C.coeff 3 = a := by
      dsimp only [C]
      simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
      norm_num
    rw [hc0, hc1, hc2, hc3]
    have haqq : (frobq F E a) ^ qCard F = a := by
      simpa [frobq_apply] using frobq_frobq F E hdeg a
    have hbq : (algebraMap F E b) ^ qCard F = algebraMap F E b := by
      simpa [frobq_apply] using frobq_algebraMap F E b
    rw [haqq, hbq, ← frobq_apply]
    dsimp only [C]
    simp only [Nat.reduceSubDiff, tsub_zero, tsub_self, pow_zero, pow_one, Algebra.smul_def,
      Polynomial.C_eq_algebraMap]
    ring
  have hev : ∀ y : E, C.eval y =
      frobq F E a + algebraMap F E b * y + algebraMap F E b * y ^ 2 + a * y ^ 3 := by
    intro y
    simp only [C, eval_add, eval_mul, eval_C, eval_pow, eval_X]
    ring
  have heq_fn :
      (fun x : E ↦ x ^ s * B.eval (x ^ (qCard F - 1)) *
        (frobq F E a + algebraMap F E b * x ^ (qCard F - 1) +
          algebraMap F E b * (x ^ (qCard F - 1)) ^ 2 +
          a * (x ^ (qCard F - 1)) ^ 3)) =
        (fun x : E ↦ x ^ s * B.eval (x ^ (qCard F - 1)) * C.eval (x ^ (qCard F - 1))) := by
    ext x
    rw [hev]
  rw [heq_fn, permutes_mul_scr_iff F E hdeg hs0 hB hscr (by rwa [hdegC])]
  have htr_a_map : algebraMap F E (Algebra.trace F E a) = a + frobq F E a :=
    algebraMap_trace_quad_even F E hdeg a
  have hnorm_a_map : algebraMap F E (Algebra.norm F a) = a * frobq F E a :=
    algebraMap_norm_quad_even F E hdeg a
  have hda_ne : Algebra.trace F E a ≠ 0 := by
    intro h0
    apply ha
    rw [← frobq_eq_self_iff F E]
    have hsum0 : a + frobq F E a = 0 := by
      rw [← htr_a_map, h0, map_zero]
    linear_combination -hsum0 + frobq F E a * h2E
  have hdaE_ne : a + frobq F E a ≠ 0 := by
    rw [← htr_a_map]
    exact fun h0 ↦ hda_ne ((algebraMap F E).injective (by simpa using h0))
  have hC1_ne : C.eval 1 ≠ 0 := by
    rw [hev]
    have h1 : frobq F E a + algebraMap F E b * 1 + algebraMap F E b * 1 ^ 2 + a * 1 ^ 3 =
        a + frobq F E a := by
      linear_combination (algebraMap F E b) * h2E
    rwa [h1]
  let c₁ : F := (Algebra.norm F a + b * Algebra.trace F E a + b ^ 2) / (Algebra.trace F E a) ^ 2
  let c₂ : F := (Algebra.norm F a + b ^ 2) / (Algebra.trace F E a) ^ 2
  have hc₁_ne : c₁ ≠ 0 := by
    dsimp only [c₁]
    refine div_ne_zero ?_ (pow_ne_zero 2 hda_ne)
    intro h0
    have hprod0 : (a + algebraMap F E b) * (frobq F E a + algebraMap F E b) = 0 := by
      have hid : (a + algebraMap F E b) * (frobq F E a + algebraMap F E b) =
          algebraMap F E (Algebra.norm F a + b * Algebra.trace F E a + b ^ 2) := by
        simp only [map_add, map_mul, map_pow, hnorm_a_map, htr_a_map]
        ring
      rw [hid, h0, map_zero]
    rcases mul_eq_zero.mp hprod0 with h1 | h2
    · apply ha
      refine ⟨b, ?_⟩
      linear_combination -h1 + algebraMap F E b * h2E
    · apply ha
      refine ⟨b, ?_⟩
      have h2' : frobq F E (frobq F E a + algebraMap F E b) = 0 := by rw [h2, map_zero]
      rw [map_add, frobq_frobq F E hdeg a, frobq_algebraMap] at h2'
      linear_combination -h2' + algebraMap F E b * h2E
  have hc₂_ne : c₂ ≠ 0 := div_ne_zero hab (pow_ne_zero 2 hda_ne)
  have hc₁₂_ne : c₁ + c₂ ≠ 0 := by
    have hsum : c₁ + c₂ = (b * Algebra.trace F E a) / (Algebra.trace F E a) ^ 2 := by
      dsimp only [c₁, c₂]
      rw [← add_div]
      congr 1
      linear_combination (Algebra.norm F a + b ^ 2) * h2F
    rw [hsum]
    exact div_ne_zero (mul_ne_zero hb hda_ne) (pow_ne_zero 2 hda_ne)
  -- For any `δ ∉ F`, `C` has no root in `mu F E` iff `y ^ 3 + c₁ * y + c₂` has no root in `F`:
  have hno_root_for_delta : ∀ {δ : E}, δ ∉ Set.range (algebraMap F E) →
      ((∀ ζ ∈ mu F E, C.eval ζ ≠ 0) ↔ ∀ y : F, y ^ 3 + c₁ * y + c₂ ≠ 0) := by
    intro δ hδ
    have hbij := bijOn_mobiusMuToBase F E hdeg (one_mem_mu F E) hδ
    let τ : F := Algebra.trace F E δ
    have hτ_map : algebraMap F E τ = δ + frobq F E δ :=
      algebraMap_trace_quad_even F E hdeg δ
    have hτ_ne : τ ≠ 0 := by
      intro h0
      apply hδ
      rw [← frobq_eq_self_iff F E]
      have hsum0 : δ + frobq F E δ = 0 := by rw [← hτ_map, h0, map_zero]
      linear_combination -hsum0 + frobq F E δ * h2E
    have hτE_ne : δ + frobq F E δ ≠ 0 := by
      rw [← hτ_map]
      exact fun h0 ↦ hτ_ne ((algebraMap F E).injective (by simpa using h0))
    let σ₁ : E :=
      (frobq F E a * δ + algebraMap F E b * frobq F E δ + algebraMap F E b * δ + a * frobq F E δ) /
        (a + frobq F E a)
    have hσ₁_mem : σ₁ ∈ Set.range (algebraMap F E) := by
      rw [← frobq_eq_self_iff F E]
      dsimp only [σ₁]
      rw [map_div₀, map_add, map_add, map_add, map_add,
        map_mul, map_mul, map_mul, map_mul,
        frobq_frobq F E hdeg a, frobq_frobq F E hdeg δ, frobq_algebraMap]
      congr 1 <;> ring
    obtain ⟨s₁, hs₁⟩ := hσ₁_mem
    have hmob_eval : ∀ y : F,
        C.eval (mobiusBaseToMu F E 1 δ y) =
          ((a + frobq F E a) / (δ - algebraMap F E y) ^ 3) *
            algebraMap F E ((y + s₁) ^ 3 + (τ ^ 2 * c₁) * (y + s₁) + τ ^ 3 * c₂) := by
      intro y
      have hden : δ - algebraMap F E y ≠ 0 :=
        sub_ne_zero.mpr fun h ↦ hδ ⟨y, h.symm⟩
      have hs₁_eq : algebraMap F E s₁ = σ₁ := hs₁
      have hc₁_eq : algebraMap F E c₁ =
          (a * frobq F E a + algebraMap F E b * (a + frobq F E a) + (algebraMap F E b) ^ 2) /
            (a + frobq F E a) ^ 2 := by
        dsimp only [c₁]
        simp only [map_div₀, map_add, map_mul, map_pow, hnorm_a_map, htr_a_map]
      have hc₂_eq : algebraMap F E c₂ =
          (a * frobq F E a + (algebraMap F E b) ^ 2) / (a + frobq F E a) ^ 2 := by
        dsimp only [c₂]
        simp only [map_div₀, map_add, map_pow, hnorm_a_map, htr_a_map]
      simp only [mobiusBaseToMu_apply]
      rw [hev]
      simp only [one_mul, map_add, map_pow, map_mul, hs₁_eq, hc₁_eq, hc₂_eq, hτ_map]
      dsimp only [σ₁]
      let D : E := a + frobq F E a
      let N : E := frobq F E a * δ + algebraMap F E b * frobq F E δ +
        algebraMap F E b * δ + a * frobq F E δ
      let Y : E := algebraMap F E y
      let U : E := frobq F E δ - Y
      let V : E := δ - Y
      have hD_ne : D ≠ 0 := hdaE_ne
      have hV_ne : V ≠ 0 := hden
      have hpoly :
          (frobq F E a * V ^ 3 + algebraMap F E b * U * V ^ 2 +
            algebraMap F E b * U ^ 2 * V + a * U ^ 3) * D ^ 2 =
          (Y * D + N) ^ 3 +
            ((δ + frobq F E δ) ^ 2 *
              (a * frobq F E a + algebraMap F E b * D + algebraMap F E b ^ 2)) * (Y * D + N) +
            ((δ + frobq F E δ) ^ 3 * (a * frobq F E a + algebraMap F E b ^ 2)) * D := by
        dsimp only [D, N, Y, U, V]
        have h3 : (3 : E) = 1 := by linear_combination h2E
        have h4 : (4 : E) = 0 := by linear_combination (2 : E) * h2E
        have h5 : (5 : E) = 1 := by linear_combination (2 : E) * h2E
        have h6 : (6 : E) = 0 := by linear_combination (3 : E) * h2E
        have h7 : (7 : E) = 1 := by linear_combination (3 : E) * h2E
        have h8 : (8 : E) = 0 := by linear_combination (4 : E) * h2E
        have h10 : (10 : E) = 0 := by linear_combination (5 : E) * h2E
        have h12 : (12 : E) = 0 := by linear_combination (6 : E) * h2E
        have h14 : (14 : E) = 0 := by linear_combination (7 : E) * h2E
        have h16 : (16 : E) = 0 := by linear_combination (8 : E) * h2E
        have hneg : ∀ z : E, -z = z := fun z ↦ by
          calc -z = -z + z * (2 : E) := by rw [h2E, mul_zero, add_zero]
            _ = z := by ring
        ring_nf
        simp only [sub_eq_add_neg, h2E, h3, h4, h5, h6, h7, h8, h10, h12, h14, h16, hneg,
          mul_zero, add_zero, mul_one]
      change frobq F E a + algebraMap F E b * (U / V) +
          algebraMap F E b * (U / V) ^ 2 + a * (U / V) ^ 3 =
        (D / V ^ 3) * ((Y + N / D) ^ 3 +
          ((δ + frobq F E δ) ^ 2 *
            ((a * frobq F E a + algebraMap F E b * D + algebraMap F E b ^ 2) / D ^ 2)) *
            (Y + N / D) +
          (δ + frobq F E δ) ^ 3 * ((a * frobq F E a + algebraMap F E b ^ 2) / D ^ 2))
      have hYN : Y + N / D = (Y * D + N) / D := by field_simp [hD_ne]
      have hYN3 : (Y + N / D) ^ 3 = (Y * D + N) ^ 3 / D ^ 3 := by rw [hYN, div_pow]
      have hstep3 :
          ((Y * D + N) ^ 3 +
            ((δ + frobq F E δ) ^ 2 *
              (a * frobq F E a + algebraMap F E b * D + algebraMap F E b ^ 2)) * (Y * D + N) +
            ((δ + frobq F E δ) ^ 3 * (a * frobq F E a + algebraMap F E b ^ 2)) * D) /
              (V ^ 3 * D ^ 2) =
          (D / V ^ 3) * ((Y * D + N) ^ 3 / D ^ 3 +
            ((δ + frobq F E δ) ^ 2 *
              ((a * frobq F E a + algebraMap F E b * D + algebraMap F E b ^ 2) / D ^ 2)) *
              ((Y * D + N) / D) +
            (δ + frobq F E δ) ^ 3 * ((a * frobq F E a + algebraMap F E b ^ 2) / D ^ 2)) := by
        field_simp [hV_ne, hD_ne]
      calc frobq F E a + algebraMap F E b * (U / V) +
            algebraMap F E b * (U / V) ^ 2 + a * (U / V) ^ 3
          = ((frobq F E a * V ^ 3 + algebraMap F E b * U * V ^ 2 +
              algebraMap F E b * U ^ 2 * V + a * U ^ 3) * D ^ 2) / (V ^ 3 * D ^ 2) := by
            field_simp [hV_ne, hD_ne]
        _ = ((Y * D + N) ^ 3 +
              ((δ + frobq F E δ) ^ 2 *
                (a * frobq F E a + algebraMap F E b * D + algebraMap F E b ^ 2)) * (Y * D + N) +
              ((δ + frobq F E δ) ^ 3 * (a * frobq F E a + algebraMap F E b ^ 2)) * D) /
                (V ^ 3 * D ^ 2) := by
            rw [hpoly]
        _ = (D / V ^ 3) * ((Y * D + N) ^ 3 / D ^ 3 +
              ((δ + frobq F E δ) ^ 2 *
                ((a * frobq F E a + algebraMap F E b * D + algebraMap F E b ^ 2) / D ^ 2)) *
                ((Y * D + N) / D) +
              (δ + frobq F E δ) ^ 3 * ((a * frobq F E a + algebraMap F E b ^ 2) / D ^ 2)) := hstep3
        _ = (D / V ^ 3) * ((Y + N / D) ^ 3 +
              ((δ + frobq F E δ) ^ 2 *
                ((a * frobq F E a + algebraMap F E b * D + algebraMap F E b ^ 2) / D ^ 2)) *
                (Y + N / D) +
              (δ + frobq F E δ) ^ 3 * ((a * frobq F E a + algebraMap F E b ^ 2) / D ^ 2)) := by
            rw [← hYN3, ← hYN]
    constructor
    · intro hno y hy0
      obtain ⟨ζ, ⟨hζ, hζ1⟩, hmob⟩ := hbij.surjOn ⟨τ * y - s₁, rfl⟩
      obtain ⟨y₀, hy₀_eq, hy₀_inv⟩ :=
        mobiusBaseToMu_mobiusMuToBase F E hdeg (one_mem_mu F E) hδ hζ hζ1
      have hyy0 : τ * y - s₁ = y₀ := (algebraMap F E).injective (hmob.symm.trans hy₀_eq)
      have hy_eq : mobiusBaseToMu F E 1 δ (τ * y - s₁) = ζ := hyy0 ▸ hy₀_inv
      apply hno ζ hζ
      rw [← hy_eq, hmob_eval (τ * y - s₁)]
      have hsub_add : (τ * y - s₁) + s₁ = τ * y := sub_add_cancel (τ * y) s₁
      have hscaled0 : (τ * y) ^ 3 + τ ^ 2 * c₁ * (τ * y) + τ ^ 3 * c₂ = 0 := by
        calc (τ * y) ^ 3 + τ ^ 2 * c₁ * (τ * y) + τ ^ 3 * c₂
            = τ ^ 3 * (y ^ 3 + c₁ * y + c₂) := by ring
          _ = τ ^ 3 * 0 := by rw [hy0]
          _ = 0 := mul_zero _
      rw [hsub_add, hscaled0, map_zero, mul_zero]
    · intro hno ζ hζ hCζ
      by_cases hζ1 : ζ = 1
      · exact hC1_ne (hζ1 ▸ hCζ)
      · obtain ⟨y, hy⟩ := hbij.mapsTo ⟨hζ, hζ1⟩
        obtain ⟨y₀, hy₀_eq, hy₀_inv⟩ :=
          mobiusBaseToMu_mobiusMuToBase F E hdeg (one_mem_mu F E) hδ hζ hζ1
        have hyy0 : y = y₀ := (algebraMap F E).injective (hy.trans hy₀_eq)
        have hy_eq : mobiusBaseToMu F E 1 δ y = ζ := hyy0 ▸ hy₀_inv
        have hden : δ - algebraMap F E y ≠ 0 :=
          sub_ne_zero.mpr fun h ↦ hδ ⟨y, h.symm⟩
        have hfac_ne : (a + frobq F E a) / (δ - algebraMap F E y) ^ 3 ≠ 0 :=
          div_ne_zero hdaE_ne (pow_ne_zero 3 hden)
        rw [← hy_eq, hmob_eval y] at hCζ
        have hmap0 : (y + s₁) ^ 3 + τ ^ 2 * c₁ * (y + s₁) + τ ^ 3 * c₂ = 0 :=
          (algebraMap F E).injective (by simpa using (mul_eq_zero.mp hCζ).resolve_left hfac_ne)
        have hτ3_ne : τ ^ 3 ≠ 0 := pow_ne_zero 3 hτ_ne
        apply hno ((y + s₁) / τ)
        field_simp [hτ3_ne]
        calc _ = (y + s₁) ^ 3 + τ ^ 2 * c₁ * (y + s₁) + τ ^ 3 * c₂ := by ring
          _ = 0 := hmap0
          _ = _ := by ring
  obtain ⟨δ₀, hδ₀⟩ := exists_not_mem_range (F := F) (E := E) hdeg
  rw [hno_root_for_delta hδ₀, no_root_depressed_cubic_even_iff F E hdeg hc₁_ne hc₂_ne]
  have htr_id : c₁ ^ 3 / c₂ ^ 2 =
      (Algebra.norm F a + b * Algebra.trace F E a + b ^ 2) ^ 3 /
        ((Algebra.trace F E a) ^ 2 * (Algebra.norm F a + b ^ 2) ^ 2) := by
    dsimp only [c₁, c₂]
    field_simp [hda_ne, hab]
  -- Connect the unscaled quadratic in `F`/`E` with the `(δ^q + δ)`-scaled quadratic in the theorem:
  have hquad_delta : ∀ (δ : E), δ ∉ Set.range (algebraMap F E) →
      (((Even (Module.finrank (ZMod 2) F) →
          ∀ t₀ : F, t₀ ^ 2 + c₂ * t₀ + c₁ ^ 3 = 0 → ∀ u₀ : F, u₀ ^ 3 ≠ t₀) ∧
        (Odd (Module.finrank (ZMod 2) F) →
          ∀ t₀ : E, t₀ ^ 2 + algebraMap F E c₂ * t₀ + algebraMap F E (c₁ ^ 3) = 0 →
            ∀ u₀ : E, u₀ ^ 3 ≠ t₀)) ↔
      ((Even (Module.finrank (ZMod 2) F) →
          ∀ t : F,
            algebraMap F E (t ^ 2) +
              ((frobq F E δ + δ) ^ 3 * (a * frobq F E a + (algebraMap F E b) ^ 2) /
                (a + frobq F E a) ^ 2) * algebraMap F E t +
              ((δ + frobq F E δ) ^ 6 * (frobq F E a + algebraMap F E b) ^ 3 *
                (a + algebraMap F E b) ^ 3 / (a + frobq F E a) ^ 6) = 0 →
            ∀ u : F, u ^ 3 ≠ t) ∧
        (Odd (Module.finrank (ZMod 2) F) →
          ∀ t : E,
            t ^ 2 +
              ((frobq F E δ + δ) ^ 3 * (a * frobq F E a + (algebraMap F E b) ^ 2) /
                (a + frobq F E a) ^ 2) * t +
              ((δ + frobq F E δ) ^ 6 * (frobq F E a + algebraMap F E b) ^ 3 *
                (a + algebraMap F E b) ^ 3 / (a + frobq F E a) ^ 6) = 0 →
            ∀ u : E, u ^ 3 ≠ t))) := by
    intro δ hδ
    let τ : F := Algebra.trace F E δ
    have hτ_map : algebraMap F E τ = δ + frobq F E δ :=
      algebraMap_trace_quad_even F E hdeg δ
    have hτ_ne : τ ≠ 0 := by
      intro h0
      apply hδ
      rw [← frobq_eq_self_iff F E]
      have hsum0 : δ + frobq F E δ = 0 := by rw [← hτ_map, h0, map_zero]
      linear_combination -hsum0 + frobq F E δ * h2E
    have hτ3_ne : τ ^ 3 ≠ 0 := pow_ne_zero 3 hτ_ne
    have hτE_ne : algebraMap F E τ ≠ 0 :=
      fun h0 ↦ hτ_ne ((algebraMap F E).injective (by simpa using h0))
    have hτE3_ne : (algebraMap F E τ) ^ 3 ≠ 0 := pow_ne_zero 3 hτE_ne
    have hcoeff1 :
        ((frobq F E δ + δ) ^ 3 * (a * frobq F E a + (algebraMap F E b) ^ 2) /
          (a + frobq F E a) ^ 2) = algebraMap F E (τ ^ 3 * c₂) := by
      dsimp only [c₂]
      simp only [map_mul, map_div₀, map_add, map_pow, hτ_map, hnorm_a_map, htr_a_map]
      ring
    have hcoeff0 :
        ((δ + frobq F E δ) ^ 6 * (frobq F E a + algebraMap F E b) ^ 3 *
          (a + algebraMap F E b) ^ 3 / (a + frobq F E a) ^ 6) =
          algebraMap F E (τ ^ 6 * c₁ ^ 3) := by
      dsimp only [c₁]
      simp only [map_mul, map_div₀, map_add, map_pow, hτ_map, hnorm_a_map, htr_a_map]
      have hprod_eq : (frobq F E a + algebraMap F E b) * (a + algebraMap F E b) =
          a * frobq F E a + algebraMap F E b * (a + frobq F E a) + (algebraMap F E b) ^ 2 := by
        ring
      have hpow_eq : (frobq F E a + algebraMap F E b) ^ 3 * (a + algebraMap F E b) ^ 3 =
          (a * frobq F E a + algebraMap F E b * (a + frobq F E a) +
            (algebraMap F E b) ^ 2) ^ 3 := by
        rw [← mul_pow, hprod_eq]
      rw [mul_assoc ((δ + frobq F E δ) ^ 6), hpow_eq, div_pow, ← pow_mul]
      ring
    have hscaled_F : ∀ t : F,
        (algebraMap F E (t ^ 2) +
          ((frobq F E δ + δ) ^ 3 * (a * frobq F E a + (algebraMap F E b) ^ 2) /
            (a + frobq F E a) ^ 2) * algebraMap F E t +
          ((δ + frobq F E δ) ^ 6 * (frobq F E a + algebraMap F E b) ^ 3 *
            (a + algebraMap F E b) ^ 3 / (a + frobq F E a) ^ 6) = 0) ↔
          (t / τ ^ 3) ^ 2 + c₂ * (t / τ ^ 3) + c₁ ^ 3 = 0 := by
      intro t
      rw [hcoeff1, hcoeff0, ← map_mul, ← map_add, ← map_add]
      constructor
      · intro h0
        have ht0 : t ^ 2 + τ ^ 3 * c₂ * t + τ ^ 6 * c₁ ^ 3 = 0 :=
          (algebraMap F E).injective (by simpa using h0)
        field_simp [hτ3_ne]
        calc _ = t ^ 2 + τ ^ 3 * c₂ * t + τ ^ 6 * c₁ ^ 3 := by ring
          _ = _ := by rw [ht0]; ring
      · intro h0
        have ht0 : t ^ 2 + τ ^ 3 * c₂ * t + τ ^ 6 * c₁ ^ 3 = 0 := by
          calc t ^ 2 + τ ^ 3 * c₂ * t + τ ^ 6 * c₁ ^ 3
              = ((t / τ ^ 3) ^ 2 + c₂ * (t / τ ^ 3) + c₁ ^ 3) * τ ^ 6 := by
                field_simp [hτ3_ne]
            _ = 0 * τ ^ 6 := by rw [h0]
            _ = 0 := zero_mul _
        rw [ht0, map_zero]
    have hscaled_E : ∀ t : E,
        (t ^ 2 +
          ((frobq F E δ + δ) ^ 3 * (a * frobq F E a + (algebraMap F E b) ^ 2) /
            (a + frobq F E a) ^ 2) * t +
          ((δ + frobq F E δ) ^ 6 * (frobq F E a + algebraMap F E b) ^ 3 *
            (a + algebraMap F E b) ^ 3 / (a + frobq F E a) ^ 6) = 0) ↔
          (t / (algebraMap F E τ) ^ 3) ^ 2 +
            algebraMap F E c₂ * (t / (algebraMap F E τ) ^ 3) +
            algebraMap F E (c₁ ^ 3) = 0 := by
      intro t
      rw [hcoeff1, hcoeff0]
      simp only [map_mul, map_pow]
      constructor
      · intro ht0
        field_simp [hτE3_ne]
        calc _ = t ^ 2 + (algebraMap F E τ) ^ 3 * algebraMap F E c₂ * t +
              (algebraMap F E τ) ^ 6 * (algebraMap F E c₁) ^ 3 := by ring
          _ = _ := by rw [ht0]; ring
      · intro ht0
        calc t ^ 2 + (algebraMap F E τ) ^ 3 * algebraMap F E c₂ * t +
              (algebraMap F E τ) ^ 6 * (algebraMap F E c₁) ^ 3
            = ((t / (algebraMap F E τ) ^ 3) ^ 2 +
                algebraMap F E c₂ * (t / (algebraMap F E τ) ^ 3) +
                (algebraMap F E c₁) ^ 3) * (algebraMap F E τ) ^ 6 := by
              field_simp [hτE3_ne]
          _ = 0 * (algebraMap F E τ) ^ 6 := by rw [ht0]
          _ = 0 := zero_mul _
    constructor
    · rintro ⟨heven, hodd⟩
      refine ⟨fun hm t ht u hu ↦ ?_, fun hm t ht u hu ↦ ?_⟩
      · apply heven hm (t / τ ^ 3) ((hscaled_F t).mp ht) (u / τ)
        rw [div_pow, hu]
      · apply hodd hm (t / (algebraMap F E τ) ^ 3) ((hscaled_E t).mp ht)
          (u / algebraMap F E τ)
        rw [div_pow, hu]
    · rintro ⟨heven, hodd⟩
      refine ⟨fun hm t₀ ht₀ u₀ hu₀ ↦ ?_, fun hm t₀ ht₀ u₀ hu₀ ↦ ?_⟩
      · have hdiv : (t₀ * τ ^ 3) / τ ^ 3 = t₀ := mul_div_cancel_right₀ t₀ hτ3_ne
        apply heven hm (t₀ * τ ^ 3) ((hscaled_F (t₀ * τ ^ 3)).mpr (by rwa [hdiv])) (u₀ * τ)
        rw [mul_pow, ← hu₀]
      · have hdiv : (t₀ * (algebraMap F E τ) ^ 3) / (algebraMap F E τ) ^ 3 = t₀ :=
          mul_div_cancel_right₀ t₀ hτE3_ne
        apply hodd hm (t₀ * (algebraMap F E τ) ^ 3)
          ((hscaled_E (t₀ * (algebraMap F E τ) ^ 3)).mpr (by rwa [hdiv]))
          (u₀ * algebraMap F E τ)
        rw [mul_pow, ← hu₀]
  rw [htr_id]
  constructor
  · rintro ⟨hcop, htr, hquad⟩
    exact ⟨hcop, htr, fun δ hδ ↦ (hquad_delta δ hδ).mp hquad⟩
  · rintro ⟨hcop, htr, hquad⟩
    exact ⟨hcop, htr, (hquad_delta δ₀ hδ₀).mpr (hquad δ₀ hδ₀)⟩

end CubicEven

section ReciprocalQuadDegreeQPlusOne

variable (F E : Type*) [Field F] [Fintype F] [Field E] [Finite E] [Algebra F E]

/-- Helper for odd characteristic: for `t b : F` with `(t + 2 * b) * (t - 2 * b) ≠ 0`,
`b * ζ ^ 2 + t * ζ + b` has no root in `mu F E` if and only if `t ^ 2 - (2 * b) ^ 2` is a
nonzero square in `F`. -/
private theorem no_root_mu_palindromic_quad_odd_iff (hdeg : Module.finrank F E = 2)
    (hchar : ringChar F ≠ 2) {t b : F} (_hb : b ≠ 0)
    (hne : (t + 2 * b) * (t - 2 * b) ≠ 0) :
    (∀ ζ ∈ mu F E, algebraMap F E b * ζ ^ 2 + algebraMap F E t * ζ + algebraMap F E b ≠ 0) ↔
      (t ^ 2 - (2 * b) ^ 2 ≠ 0 ∧ IsSquare (t ^ 2 - (2 * b) ^ 2)) := by
  have h2F : (2 : F) ≠ 0 := by
    intro h0
    have hdvd : ringChar F ∣ 2 := (CharP.cast_eq_zero_iff F (ringChar F) 2).mp h0
    have hle : ringChar F ≤ 2 := Nat.le_of_dvd (by omega) hdvd
    have hprime : Nat.Prime (ringChar F) := CharP.char_is_prime F (ringChar F)
    have h2le : 2 ≤ ringChar F := hprime.two_le
    omega
  have h4F : (4 : F) ≠ 0 := by
    have : (4 : F) = 2 * 2 := by norm_num
    rw [this]
    exact mul_ne_zero h2F h2F
  have hdisc_ne : t ^ 2 - (2 * b) ^ 2 ≠ 0 := by
    have hid : t ^ 2 - (2 * b) ^ 2 = (t + 2 * b) * (t - 2 * b) := by ring
    rwa [hid]
  obtain ⟨δ, hδ⟩ := exists_not_mem_range (F := F) (E := E) hdeg
  have hbij := bijOn_mobiusMuToBase F E hdeg (one_mem_mu F E) hδ
  have hτ2_mem : (frobq F E δ - δ) ^ 2 ∈ Set.range (algebraMap F E) := by
    rw [← frobq_eq_self_iff F E]
    rw [map_pow, map_sub, frobq_frobq F E hdeg δ]
    ring
  obtain ⟨d, hd⟩ := hτ2_mem
  have hd_ne : d ≠ 0 := by
    intro h0
    apply hδ
    rw [← frobq_eq_self_iff F E]
    have hsq0 : (frobq F E δ - δ) ^ 2 = 0 := by rw [← hd, h0, map_zero]
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  have h2E_ne : (2 : E) ≠ 0 :=
    fun h0 ↦ h2F ((algebraMap F E).injective (by rw [map_ofNat, map_zero]; exact h0))
  have hd_nonsq : ¬ IsSquare d := by
    rintro ⟨u, hu⟩
    have hu_sq : (algebraMap F E u) ^ 2 = (frobq F E δ - δ) ^ 2 := by
      rw [← map_pow, sq, ← hu, hd]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hu_sq with hpos | hneg
    · have hfix : frobq F E (frobq F E δ - δ) = frobq F E δ - δ := by
        rw [← hpos, frobq_algebraMap]
      rw [map_sub, frobq_frobq F E hdeg δ] at hfix
      apply hδ
      rw [← frobq_eq_self_iff F E]
      have h2δ : (2 : E) * (frobq F E δ - δ) = 0 := by linear_combination -hfix
      exact sub_eq_zero.mp ((mul_eq_zero.mp h2δ).resolve_left h2E_ne)
    · have hfix : frobq F E (frobq F E δ - δ) = frobq F E δ - δ := by
        calc frobq F E (frobq F E δ - δ)
            = frobq F E (-algebraMap F E u) := by rw [← neg_eq_iff_eq_neg.mpr hneg]
          _ = -algebraMap F E u := by rw [map_neg, frobq_algebraMap]
          _ = frobq F E δ - δ := neg_eq_iff_eq_neg.mpr hneg
      rw [map_sub, frobq_frobq F E hdeg δ] at hfix
      apply hδ
      rw [← frobq_eq_self_iff F E]
      have h2δ : (2 : E) * (frobq F E δ - δ) = 0 := by linear_combination -hfix
      exact sub_eq_zero.mp ((mul_eq_zero.mp h2δ).resolve_left h2E_ne)
  let A : F := t + 2 * b
  have hA_ne : A ≠ 0 := left_ne_zero_of_mul hne
  have hAtm_ne : t - 2 * b ≠ 0 := right_ne_zero_of_mul hne
  have h1_ne : algebraMap F E b * 1 ^ 2 + algebraMap F E t * 1 + algebraMap F E b ≠ 0 := by
    have hid : algebraMap F E b * 1 ^ 2 + algebraMap F E t * 1 + algebraMap F E b =
        algebraMap F E A := by
      dsimp only [A]
      simp only [map_add, map_mul, map_ofNat]
      ring
    rw [hid]
    exact fun h0 ↦ hA_ne ((algebraMap F E).injective (by simpa using h0))
  -- Identify the numerator of `b * mobius(y)^2 + t * mobius(y) + b` in `F`:
  let sδ : E := frobq F E δ + δ
  have hsδ_mem : sδ ∈ Set.range (algebraMap F E) := by
    rw [← frobq_eq_self_iff F E]
    dsimp only [sδ]
    rw [map_add, frobq_frobq F E hdeg δ, add_comm]
  obtain ⟨s₀, hs₀⟩ := hsδ_mem
  let pδ : E := frobq F E δ * δ
  have hpδ_mem : pδ ∈ Set.range (algebraMap F E) := by
    rw [← frobq_eq_self_iff F E]
    dsimp only [pδ]
    rw [map_mul, frobq_frobq F E hdeg δ, mul_comm]
  obtain ⟨p₀, hp₀⟩ := hpδ_mem
  let B₁ : F := -A * s₀
  let C₁ : F := b * (s₀ ^ 2 - 2 * p₀) + t * p₀
  have hquad_eval : ∀ y : F,
      algebraMap F E b * (mobiusBaseToMu F E 1 δ y) ^ 2 +
        algebraMap F E t * mobiusBaseToMu F E 1 δ y + algebraMap F E b =
        algebraMap F E (A * y ^ 2 + B₁ * y + C₁) / (δ - algebraMap F E y) ^ 2 := by
    intro y
    have hden : δ - algebraMap F E y ≠ 0 :=
      sub_ne_zero.mpr fun h ↦ hδ ⟨y, h.symm⟩
    have hden2 : (δ - algebraMap F E y) ^ 2 ≠ 0 := pow_ne_zero 2 hden
    have hs₀_eq : algebraMap F E s₀ = frobq F E δ + δ := hs₀
    have hp₀_eq : algebraMap F E p₀ = frobq F E δ * δ := hp₀
    dsimp only [A, B₁, C₁]
    simp only [mobiusBaseToMu_apply, one_mul, map_add, map_sub, map_mul, map_neg, map_pow,
      map_ofNat, hs₀_eq, hp₀_eq]
    field_simp [hden, hden2]
    ring
  have hdisc_id : B₁ ^ 2 - 4 * A * C₁ = (t ^ 2 - (2 * b) ^ 2) * d := by
    apply (algebraMap F E).injective
    have hs₀_eq : algebraMap F E s₀ = frobq F E δ + δ := hs₀
    have hp₀_eq : algebraMap F E p₀ = frobq F E δ * δ := hp₀
    have hd_eq : algebraMap F E d = (frobq F E δ - δ) ^ 2 := hd
    dsimp only [A, B₁, C₁]
    simp only [map_sub, map_add, map_mul, map_neg, map_pow, map_ofNat, hs₀_eq, hp₀_eq, hd_eq]
    ring
  have hno_iff_quad :
      (∀ ζ ∈ mu F E, algebraMap F E b * ζ ^ 2 + algebraMap F E t * ζ + algebraMap F E b ≠ 0) ↔
        ∀ y : F, A * y ^ 2 + B₁ * y + C₁ ≠ 0 := by
    constructor
    · intro hno y hy0
      obtain ⟨ζ, ⟨hζ, hζ1⟩, hmob⟩ := hbij.surjOn ⟨y, rfl⟩
      obtain ⟨y₀, hy₀_eq, hy₀_inv⟩ :=
        mobiusBaseToMu_mobiusMuToBase F E hdeg (one_mem_mu F E) hδ hζ hζ1
      have hyy0 : y = y₀ := (algebraMap F E).injective (hmob.symm.trans hy₀_eq)
      have hy_eq : mobiusBaseToMu F E 1 δ y = ζ := hyy0 ▸ hy₀_inv
      apply hno ζ hζ
      rw [← hy_eq, hquad_eval y, hy0, map_zero, zero_div]
    · intro hno ζ hζ hCζ
      by_cases hζ1 : ζ = 1
      · exact h1_ne (hζ1 ▸ hCζ)
      · obtain ⟨y, hy⟩ := hbij.mapsTo ⟨hζ, hζ1⟩
        obtain ⟨y₀, hy₀_eq, hy₀_inv⟩ :=
          mobiusBaseToMu_mobiusMuToBase F E hdeg (one_mem_mu F E) hδ hζ hζ1
        have hyy0 : y = y₀ := (algebraMap F E).injective (hy.trans hy₀_eq)
        have hy_eq : mobiusBaseToMu F E 1 δ y = ζ := hyy0 ▸ hy₀_inv
        have hden : δ - algebraMap F E y ≠ 0 :=
          sub_ne_zero.mpr fun h ↦ hδ ⟨y, h.symm⟩
        rw [← hy_eq, hquad_eval y, div_eq_zero_iff] at hCζ
        rcases hCζ with hnum0 | hden0
        · exact hno y ((algebraMap F E).injective (by simpa using hnum0))
        · exact pow_ne_zero 2 hden hden0
  rw [hno_iff_quad]
  have hquad_disc :
      (∀ y : F, A * y ^ 2 + B₁ * y + C₁ ≠ 0) ↔ ¬ IsSquare (B₁ ^ 2 - 4 * A * C₁) := by
    constructor
    · intro hno ⟨w, hw⟩
      apply hno ((-B₁ + w) / (2 * A))
      have h2A : 2 * A ≠ 0 := mul_ne_zero h2F hA_ne
      field_simp [h2A]
      calc _ = w * w - (B₁ ^ 2 - 4 * A * C₁) := by ring
        _ = w * w - w * w := by rw [hw]
        _ = _ := by ring
    · intro hnonsq y hy0
      apply hnonsq
      refine ⟨2 * A * y + B₁, ?_⟩
      calc B₁ ^ 2 - 4 * A * C₁
          = (2 * A * y + B₁) * (2 * A * y + B₁) - 4 * A * (A * y ^ 2 + B₁ * y + C₁) := by ring
        _ = (2 * A * y + B₁) * (2 * A * y + B₁) - 4 * A * 0 := by rw [hy0]
        _ = (2 * A * y + B₁) * (2 * A * y + B₁) := by ring
  rw [hquad_disc, hdisc_id]
  refine ⟨fun hnonsq ↦ ⟨hdisc_ne, ?_⟩, fun ⟨_, hsq⟩ hprod_sq ↦ ?_⟩
  · by_contra hnot_sq
    have hq_odd : Odd (qCard F) :=
      Nat.odd_iff.mpr (FiniteField.odd_card_of_char_ne_two hchar)
    have hcard2 : 2 ≤ qCard F := Fintype.one_lt_card (α := F)
    have hev_q1 : Even (qCard F - 1) := by
      rcases hq_odd with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      omega
    have hpow_neg1 : ∀ x : F, x ≠ 0 → ¬ IsSquare x → x ^ ((qCard F - 1) / 2) = -1 := by
      intro x hx0 hx_nsq
      have hsq1 : (x ^ ((qCard F - 1) / 2)) ^ 2 = 1 := by
        rw [← pow_mul, Nat.div_mul_cancel (even_iff_two_dvd.mp hev_q1)]
        exact FiniteField.pow_card_sub_one_eq_one x hx0
      rcases sq_eq_one_iff.mp hsq1 with hpos | hneg
      · exfalso
        apply hx_nsq
        obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
        obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (hg (Units.mk0 x hx0))
        have hm_pow : (g ^ ((qCard F - 1) / 2)) ^ m = 1 := by
          rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hm]
          ext
          exact hpos
        have hord_g : orderOf g = qCard F - 1 := by
          rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_units, Nat.card_eq_fintype_card]
        have hord_half : orderOf (g ^ ((qCard F - 1) / 2)) = 2 := by
          rw [orderOf_pow, hord_g]
          rcases even_iff_two_dvd.mp hev_q1 with ⟨c, hc⟩
          have hc_pos : 0 < c := by omega
          rw [hc, Nat.mul_div_cancel_left c (by omega), Nat.gcd_eq_right (dvd_mul_left c 2)]
          exact Nat.mul_div_cancel 2 hc_pos
        have h2_dvd : (2 : ℤ) ∣ m := by
          have := orderOf_dvd_iff_zpow_eq_one.mpr hm_pow
          rwa [hord_half] at this
        rcases h2_dvd with ⟨k, rfl⟩
        refine ⟨((g ^ k : Fˣ) : F), ?_⟩
        have hgk : (g ^ k) ^ 2 = Units.mk0 x hx0 := by
          rw [← hm, mul_comm, zpow_mul, ← zpow_natCast]
          rfl
        have hval := congr_arg Units.val hgk
        dsimp only [Units.val_pow_eq_pow_val, Units.val_mk0] at hval
        rw [sq] at hval
        exact hval.symm
      · exact hneg
    have h1 := hpow_neg1 (t ^ 2 - (2 * b) ^ 2) hdisc_ne hnot_sq
    have h2 := hpow_neg1 d hd_ne hd_nonsq
    have hprod_ne : (t ^ 2 - (2 * b) ^ 2) * d ≠ 0 := mul_ne_zero hdisc_ne hd_ne
    have hprod_pow : ((t ^ 2 - (2 * b) ^ 2) * d) ^ ((qCard F - 1) / 2) = 1 := by
      rw [mul_pow, h1, h2]
      ring
    exact hnonsq (by
      obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
      obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (hg (Units.mk0 _ hprod_ne))
      have hm_pow : (g ^ ((qCard F - 1) / 2)) ^ m = 1 := by
        rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hm]
        ext
        exact hprod_pow
      have hord_g : orderOf g = qCard F - 1 := by
        rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_units, Nat.card_eq_fintype_card]
      have hord_half : orderOf (g ^ ((qCard F - 1) / 2)) = 2 := by
        rw [orderOf_pow, hord_g]
        rcases even_iff_two_dvd.mp hev_q1 with ⟨c, hc⟩
        have hc_pos : 0 < c := by omega
        rw [hc, Nat.mul_div_cancel_left c (by omega), Nat.gcd_eq_right (dvd_mul_left c 2)]
        exact Nat.mul_div_cancel 2 hc_pos
      have h2_dvd : (2 : ℤ) ∣ m := by
        have := orderOf_dvd_iff_zpow_eq_one.mpr hm_pow
        rwa [hord_half] at this
      rcases h2_dvd with ⟨k, rfl⟩
      refine ⟨((g ^ k : Fˣ) : F), ?_⟩
      have hgk : (g ^ k) ^ 2 = Units.mk0 _ hprod_ne := by
        rw [← hm, mul_comm, zpow_mul, ← zpow_natCast]
        rfl
      have hval := congr_arg Units.val hgk
      dsimp only [Units.val_pow_eq_pow_val, Units.val_mk0] at hval
      rw [sq] at hval
      exact hval.symm)
  · rcases hsq with ⟨u, hu⟩
    rcases hprod_sq with ⟨v, hv⟩
    have hu0 : u ≠ 0 := by
      intro h0
      rw [hu, h0, mul_zero] at hdisc_ne
      exact hdisc_ne rfl
    apply hd_nonsq
    refine ⟨v / u, ?_⟩
    have hdisc_ne2 : t ^ 2 - 2 ^ 2 * b ^ 2 ≠ 0 := by
      convert hdisc_ne using 1
      ring
    have hid : d = (v * v) / (u * u) := by
      rw [← hv, ← hu]
      field_simp [hu0, hdisc_ne2]
    rw [hid]
    ring

/-- Helper reducing `x ^ s * B(x^{q - 1}) * (t + b * (x^{q - 1})^q + b * x^{q - 1})`
(with `t b : F`, `s ≡ r + (q + 1) [MOD q + 1]`) to the degree-2 SCR product
`x ^ (s + q * (q - 1)) * B(x^{q - 1}) * (b * (x^{q - 1})^2 + t * x^{q - 1} + b)`. -/
private theorem recip_quad_q_plus_one_eq_deg_two (hdeg : Module.finrank F E = 2)
    {s : ℕ} (hs0 : 0 < s) (B : E[X]) (t b : F) :
    (fun x : E ↦ x ^ s * B.eval (x ^ (qCard F - 1)) *
      (algebraMap F E t + algebraMap F E b * (x ^ (qCard F - 1)) ^ qCard F +
        algebraMap F E b * x ^ (qCard F - 1))) =
      (fun x : E ↦ x ^ (s + qCard F * (qCard F - 1)) * B.eval (x ^ (qCard F - 1)) *
        (algebraMap F E b * (x ^ (qCard F - 1)) ^ 2 +
          algebraMap F E t * x ^ (qCard F - 1) + algebraMap F E b)) := by
  have : Fintype E := Fintype.ofFinite E
  ext x
  rcases eq_or_ne x 0 with rfl | hx0
  · simp [zero_pow hs0.ne', zero_pow (Nat.add_pos_left hs0 _).ne']
  · have hq_pos : 1 ≤ qCard F := Fintype.card_pos
    have hx_q2 : x ^ (qCard F * qCard F - 1) = 1 := by
      have hcard : Fintype.card E = qCard F ^ 2 := card_ext_eq_sq F E hdeg
      rw [← sq, ← hcard]
      exact FiniteField.pow_card_sub_one_eq_one x hx0
    have hsplit : qCard F * qCard F - 1 = qCard F * (qCard F - 1) + (qCard F - 1) := by
      zify [hq_pos, Nat.one_le_of_lt (show 0 < qCard F * qCard F by positivity)]
      ring
    rw [hsplit, pow_add] at hx_q2
    have hζ : x ^ (qCard F - 1) ∈ mu F E := pow_sub_one_mem_mu F E hdeg hx0
    have hζq : (x ^ (qCard F - 1)) ^ qCard F * x ^ (qCard F - 1) = 1 := by
      simpa [pow_succ] using hζ
    calc x ^ s * B.eval (x ^ (qCard F - 1)) *
          (algebraMap F E t + algebraMap F E b * (x ^ (qCard F - 1)) ^ qCard F +
            algebraMap F E b * x ^ (qCard F - 1))
        = (x ^ s * (x ^ (qCard F * (qCard F - 1)) * x ^ (qCard F - 1))) *
            B.eval (x ^ (qCard F - 1)) *
            (algebraMap F E t + algebraMap F E b * (x ^ (qCard F - 1)) ^ qCard F +
              algebraMap F E b * x ^ (qCard F - 1)) := by
          rw [hx_q2, mul_one]
      _ = x ^ (s + qCard F * (qCard F - 1)) * B.eval (x ^ (qCard F - 1)) *
            (algebraMap F E b * ((x ^ (qCard F - 1)) ^ qCard F * x ^ (qCard F - 1)) +
              algebraMap F E t * x ^ (qCard F - 1) +
              algebraMap F E b * (x ^ (qCard F - 1)) ^ 2) := by
          rw [pow_add]
          ring
      _ = x ^ (s + qCard F * (qCard F - 1)) * B.eval (x ^ (qCard F - 1)) *
            (algebraMap F E b * (x ^ (qCard F - 1)) ^ 2 +
              algebraMap F E t * x ^ (qCard F - 1) + algebraMap F E b) := by
          rw [hζq]
          ring

omit [Finite E] in
/-- Helper: `C(x) = b * x ^ 2 + t * x + b` (`t b : F`, `b ≠ 0`) is an SCR polynomial
of degree `2`. -/
private theorem isSCR_palindromic_quad
    {t b : F} (hb : b ≠ 0) :
    IsSCR F E (Polynomial.C (algebraMap F E b) * X ^ 2 +
      Polynomial.C (algebraMap F E t) * X + Polynomial.C (algebraMap F E b)) := by
  let C : E[X] := Polynomial.C (algebraMap F E b) * X ^ 2 +
    Polynomial.C (algebraMap F E t) * X + Polynomial.C (algebraMap F E b)
  have hbE : algebraMap F E b ≠ 0 :=
    fun h0 ↦ hb ((algebraMap F E).injective (by simpa using h0))
  have hdegC : C.natDegree = 2 := by
    dsimp only [C]
    compute_degree!
  have hC0 : C ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at hdegC
    omega
  refine ⟨hC0, 1, ?_⟩
  rw [hdegC, Polynomial.C_1, one_mul]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero, zero_add]
  have hc0 : C.coeff 0 = algebraMap F E b := by simp [C]
  have hc1 : C.coeff 1 = algebraMap F E t := by simp [C]
  have hc2 : C.coeff 2 = algebraMap F E b := by simp [C]
  rw [hc0, hc1, hc2]
  have hbq : (algebraMap F E b) ^ qCard F = algebraMap F E b := by
    simpa [frobq_apply] using frobq_algebraMap F E b
  have htq : (algebraMap F E t) ^ qCard F = algebraMap F E t := by
    simpa [frobq_apply] using frobq_algebraMap F E t
  rw [hbq, htq]
  simp only [Nat.reduceSubDiff, tsub_zero, tsub_self, pow_zero, pow_one,
    Algebra.smul_def, algebraMap_eq]
  ring

/-- Helper: `s + q * (q - 1) ≡ r + 2 [MOD q + 1]` when `s ≡ r + (q + 1) [MOD q + 1]`,
and `Nat.Coprime (s + q * (q - 1)) (q - 1) ↔ Nat.Coprime s (q - 1)`. -/
private theorem shift_modEq_and_coprime {q r s : ℕ} (hq : 2 ≤ q)
    (hs : s ≡ r + (q + 1) [MOD q + 1]) :
    s + q * (q - 1) ≡ r + 2 [MOD q + 1] ∧
      (Nat.Coprime (s + q * (q - 1)) (q - 1) ↔ Nat.Coprime s (q - 1)) := by
  refine ⟨?_, ?_⟩
  · have hshift : (r + (q + 1)) + q * (q - 1) ≡ r + 2 [MOD q + 1] := by
      rw [Nat.modEq_iff_dvd]
      refine ⟨-((q - 1 : ℕ) : ℤ), ?_⟩
      have hq1 : 1 ≤ q := by omega
      zify [hq1]
      ring
    exact (hs.add_right _).trans hshift
  · rw [Nat.coprime_iff_gcd_eq_one, Nat.coprime_iff_gcd_eq_one, Nat.gcd_add_mul_right_left]

private lemma permutes_mul_palindromic_quad_iff (hdeg : Module.finrank F E = 2)
    {r s : ℕ} (hs0 : 0 < s) {B : E[X]} (hB : IsAdmissibleB F E r B)
    (hs : s ≡ r + (qCard F + 1) [MOD qCard F + 1])
    (t b : F) (hb : b ≠ 0) :
    Function.Bijective
        (fun x : E ↦ x ^ (s + qCard F * (qCard F - 1)) * B.eval (x ^ (qCard F - 1)) *
          (algebraMap F E b * (x ^ (qCard F - 1)) ^ 2 +
            algebraMap F E t * x ^ (qCard F - 1) + algebraMap F E b)) ↔
      Nat.Coprime s (qCard F - 1) ∧
        ∀ ζ ∈ mu F E,
          algebraMap F E b * ζ ^ 2 + algebraMap F E t * ζ + algebraMap F E b ≠ 0 := by
  let C : E[X] := Polynomial.C (algebraMap F E b) * X ^ 2 +
    Polynomial.C (algebraMap F E t) * X + Polynomial.C (algebraMap F E b)
  have hscr : IsSCR F E C := isSCR_palindromic_quad F E hb
  have hdegC : C.natDegree = 2 := by
    dsimp only [C]
    compute_degree!
  have hev : ∀ y : E, C.eval y =
      algebraMap F E b * y ^ 2 + algebraMap F E t * y + algebraMap F E b := by
    intro y
    simp only [C, eval_add, eval_mul, eval_C, eval_pow, eval_X]
  have heq_fn :
      (fun x : E ↦ x ^ (s + qCard F * (qCard F - 1)) * B.eval (x ^ (qCard F - 1)) *
        (algebraMap F E b * (x ^ (qCard F - 1)) ^ 2 +
          algebraMap F E t * x ^ (qCard F - 1) + algebraMap F E b)) =
        (fun x : E ↦ x ^ (s + qCard F * (qCard F - 1)) * B.eval (x ^ (qCard F - 1)) *
          C.eval (x ^ (qCard F - 1))) := by
    ext x
    rw [hev]
  obtain ⟨hs', hcop_iff⟩ := shift_modEq_and_coprime Fintype.one_lt_card hs
  rw [qCard_def]
  rw [heq_fn, permutes_mul_scr_iff F E hdeg (Nat.add_pos_left hs0 _) hB hscr (by rwa [hdegC]),
    hcop_iff]
  simp only [hev]

/-- Theorem 3.14 (`\label{3.14}`, repaired): in odd characteristic, for admissible `B` of index
`r`, `a, b ∈ F*`, `(a + b) * (a - b) ≠ 0`, and `s ≡ r + (q + 1) [MOD q + 1]`,
`x ^ s * B(x ^ (q - 1)) * (2 * a + b * x ^ (q * (q - 1)) + b * x ^ (q - 1))` permutes `E` if and
only if `Nat.Coprime s (q - 1)` and `a ^ 2 - b ^ 2` is a nonzero square in `F`. -/
theorem permutes_mul_recip_quad_base_odd_iff (hdeg : Module.finrank F E = 2)
    (hchar : ringChar F ≠ 2)
    {r s : ℕ} (hs0 : 0 < s) {B : E[X]} (hB : IsAdmissibleB F E r B)
    (hs : s ≡ r + (qCard F + 1) [MOD qCard F + 1])
    {a b : F} (hb : b ≠ 0) (hne : (a + b) * (a - b) ≠ 0) :
    Function.Bijective
        (fun x : E ↦ x ^ s * B.eval (x ^ (qCard F - 1)) *
          (2 * algebraMap F E a + algebraMap F E b * (x ^ (qCard F - 1)) ^ qCard F +
            algebraMap F E b * x ^ (qCard F - 1))) ↔
      Nat.Coprime s (qCard F - 1) ∧
        (a ^ 2 - b ^ 2 ≠ 0 ∧ IsSquare (a ^ 2 - b ^ 2)) := by
  have h2a : 2 * algebraMap F E a = algebraMap F E (2 * a) := by
    simp only [map_mul, map_ofNat]
  rw [h2a, recip_quad_q_plus_one_eq_deg_two F E hdeg hs0 B (2 * a) b,
    permutes_mul_palindromic_quad_iff F E hdeg hs0 hB hs (2 * a) b hb]
  have hne' : (2 * a + 2 * b) * (2 * a - 2 * b) ≠ 0 := by
    have hid : (2 * a + 2 * b) * (2 * a - 2 * b) = 4 * ((a + b) * (a - b)) := by ring
    rw [hid]
    refine mul_ne_zero ?_ hne
    have h2F : (2 : F) ≠ 0 := by
      intro h0
      have hdvd : ringChar F ∣ 2 := (CharP.cast_eq_zero_iff F (ringChar F) 2).mp h0
      have hle : ringChar F ≤ 2 := Nat.le_of_dvd (by omega) hdvd
      have h2le : 2 ≤ ringChar F := (CharP.char_is_prime F (ringChar F)).two_le
      omega
    have : (4 : F) = 2 * 2 := by norm_num
    rw [this]
    exact mul_ne_zero h2F h2F
  rw [no_root_mu_palindromic_quad_odd_iff F E hdeg hchar hb hne']
  have h2F : (2 : F) ≠ 0 := by
    intro h0
    have hdvd : ringChar F ∣ 2 := (CharP.cast_eq_zero_iff F (ringChar F) 2).mp h0
    have hle : ringChar F ≤ 2 := Nat.le_of_dvd (by omega) hdvd
    have h2le : 2 ≤ ringChar F := (CharP.char_is_prime F (ringChar F)).two_le
    omega
  have hsq_id : (2 * a) ^ 2 - (2 * b) ^ 2 = 2 ^ 2 * (a ^ 2 - b ^ 2) := by ring
  rw [hsq_id]
  exact and_congr_right fun _ ↦
    and_congr (mul_ne_zero_iff_left (pow_ne_zero 2 h2F))
      ⟨fun ⟨u, hu⟩ ↦ ⟨u / 2, by
        field_simp [h2F]
        calc (a ^ 2 - b ^ 2) * 2 ^ 2 = 2 ^ 2 * (a ^ 2 - b ^ 2) := by ring
          _ = u * u := hu
          _ = u ^ 2 := by ring⟩,
       fun ⟨u, hu⟩ ↦ ⟨2 * u, by
        calc 2 ^ 2 * (a ^ 2 - b ^ 2) = 4 * (a ^ 2 - b ^ 2) := by ring
          _ = 4 * (u * u) := by rw [hu]
          _ = (2 * u) * (2 * u) := by ring⟩⟩

/-- Theorem 3.15(1) (`\label{3.15}`, repaired): in odd characteristic, for admissible `B` of
index `r`, `a ∉ F`, `b ∈ F*`, `(a + a ^ q + 2 * b) * (a + a ^ q - 2 * b) ≠ 0`, and
`s ≡ r + (q + 1) [MOD q + 1]`,
`x ^ s * B(x ^ (q - 1)) * (a + a ^ q + b * x ^ (q * (q - 1)) + b * x ^ (q - 1))` permutes `E` if
and only if `Nat.Coprime s (q - 1)` and `(Algebra.trace F E a) ^ 2 - (2 * b) ^ 2` is a nonzero
square in `F`. -/
theorem permutes_mul_recip_quad_ext_odd_iff (hdeg : Module.finrank F E = 2)
    (hchar : ringChar F ≠ 2)
    {r s : ℕ} (hs0 : 0 < s) {B : E[X]} (hB : IsAdmissibleB F E r B)
    (hs : s ≡ r + (qCard F + 1) [MOD qCard F + 1])
    {a : E} (_ha : a ∉ Set.range (algebraMap F E)) {b : F} (hb : b ≠ 0)
    (hne : (a + a ^ qCard F + 2 * algebraMap F E b) *
      (a + a ^ qCard F - 2 * algebraMap F E b) ≠ 0) :
    Function.Bijective
        (fun x : E ↦ x ^ s * B.eval (x ^ (qCard F - 1)) *
          (a + a ^ qCard F + algebraMap F E b * (x ^ (qCard F - 1)) ^ qCard F +
            algebraMap F E b * x ^ (qCard F - 1))) ↔
      Nat.Coprime s (qCard F - 1) ∧
        ((Algebra.trace F E a) ^ 2 - (2 * b) ^ 2 ≠ 0 ∧
          IsSquare ((Algebra.trace F E a) ^ 2 - (2 * b) ^ 2)) := by
  have : Fintype E := Fintype.ofFinite E
  have htr_map : algebraMap F E (Algebra.trace F E a) = a + a ^ qCard F := by
    have htr := FiniteField.algebraMap_trace_eq_sum_pow F E a
    rw [hdeg, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at htr
    simpa [pow_zero, pow_one] using htr
  rw [← htr_map, recip_quad_q_plus_one_eq_deg_two F E hdeg hs0 B (Algebra.trace F E a) b,
    permutes_mul_palindromic_quad_iff F E hdeg hs0 hB hs (Algebra.trace F E a) b hb]
  have hne' : (Algebra.trace F E a + 2 * b) * (Algebra.trace F E a - 2 * b) ≠ 0 := by
    intro h0
    apply hne
    have hmap0 : algebraMap F E
        ((Algebra.trace F E a + 2 * b) * (Algebra.trace F E a - 2 * b)) = 0 := by
      rw [h0, map_zero]
    simpa [map_mul, map_add, map_sub, map_ofNat, htr_map] using hmap0
  exact and_congr_right fun _ ↦ no_root_mu_palindromic_quad_odd_iff F E hdeg hchar hb hne'

/-- Theorem 3.15(2) (`\label{3.15}`): in characteristic `2`, for admissible `B` of index `r`,
`a ∉ F`, `b ∈ F*`, and `s ≡ r + (q + 1) [MOD q + 1]`,
`x ^ s * B(x ^ (q - 1)) * (a + a ^ q + b * x ^ (q * (q - 1)) + b * x ^ (q - 1))` permutes `E` if
and only if `Nat.Coprime s (q - 1)` and
`Algebra.trace (ZMod 2) F (b ^ 2 / (Algebra.trace F E a) ^ 2) ≠ 1`. -/
theorem permutes_mul_recip_quad_ext_even_iff (hdeg : Module.finrank F E = 2)
    (hchar : ringChar F = 2) [Algebra (ZMod 2) F]
    {r s : ℕ} (hs0 : 0 < s) {B : E[X]} (hB : IsAdmissibleB F E r B)
    (hs : s ≡ r + (qCard F + 1) [MOD qCard F + 1])
    {a : E} (ha : a ∉ Set.range (algebraMap F E)) {b : F} (hb : b ≠ 0) :
    Function.Bijective
        (fun x : E ↦ x ^ s * B.eval (x ^ (qCard F - 1)) *
          (a + a ^ qCard F + algebraMap F E b * (x ^ (qCard F - 1)) ^ qCard F +
            algebraMap F E b * x ^ (qCard F - 1))) ↔
      Nat.Coprime s (qCard F - 1) ∧
        Algebra.trace (ZMod 2) F (b ^ 2 / (Algebra.trace F E a) ^ 2) ≠ 1 := by
  have : Fintype E := Fintype.ofFinite E
  have : CharP F 2 := by rw [← hchar]; exact ringChar.charP F
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : CharP E 2 := charP_of_injective_algebraMap' F 2
  have : Algebra (ZMod 2) E := ZMod.algebra E 2
  have : Module.Finite F E := Module.Finite.of_finite
  have h2F : (2 : F) = 0 := CharP.cast_eq_zero F 2
  have h2E : (2 : E) = 0 := CharP.cast_eq_zero E 2
  have htr_map : algebraMap F E (Algebra.trace F E a) = a + frobq F E a := by
    have htr := FiniteField.algebraMap_trace_eq_sum_pow F E a
    rw [hdeg, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at htr
    simpa [pow_zero, pow_one, frobq_apply] using htr
  have htr_eq_pow : a + a ^ qCard F = algebraMap F E (Algebra.trace F E a) := by
    rw [htr_map, frobq_apply]
  rw [htr_eq_pow, recip_quad_q_plus_one_eq_deg_two F E hdeg hs0 B (Algebra.trace F E a) b,
    permutes_mul_palindromic_quad_iff F E hdeg hs0 hB hs (Algebra.trace F E a) b hb]
  let ta : F := Algebra.trace F E a
  have hta_ne : ta ≠ 0 := by
    intro h0
    apply ha
    rw [← frobq_eq_self_iff F E]
    have hsum0 : a + frobq F E a = 0 := by
      rw [← htr_map]
      change algebraMap F E ta = 0
      rw [h0, map_zero]
    linear_combination -hsum0 + frobq F E a * h2E
  let c : F := b / ta
  have hc_ne : c ≠ 0 := div_ne_zero hb hta_ne
  have hcE_ne : algebraMap F E c ≠ 0 :=
    fun h0 ↦ hc_ne ((algebraMap F E).injective (by simpa using h0))
  have htaE_ne : algebraMap F E ta ≠ 0 :=
    fun h0 ↦ hta_ne ((algebraMap F E).injective (by simpa using h0))
  have htaE2_ne : algebraMap F E ta ^ 2 ≠ 0 := pow_ne_zero 2 htaE_ne
  have hroot_iff :
      (∃ ζ ∈ mu F E, algebraMap F E b * ζ ^ 2 + algebraMap F E ta * ζ + algebraMap F E b = 0) ↔
        Algebra.trace (ZMod 2) F (b ^ 2 / ta ^ 2) = 1 := by
    constructor
    · rintro ⟨ζ, hζ, hCζ⟩
      let w : E := algebraMap F E c * ζ
      have hw_eq : w ^ 2 + w = algebraMap F E (b ^ 2 / ta ^ 2) := by
        dsimp only [w, c]
        simp only [map_div₀, map_pow]
        field_simp [htaE_ne, htaE2_ne]
        linear_combination (algebraMap F E b) * hCζ - (algebraMap F E b ^ 2) * h2E
      have hw_norm : w * frobq F E w = algebraMap F E (b ^ 2 / ta ^ 2) := by
        dsimp only [w]
        rw [map_mul, frobq_algebraMap, ← inv_eq_frobq_of_mem_mu F E hζ]
        have hζ0 : ζ ≠ 0 := ne_zero_of_mem_mu F E hζ
        have hid : algebraMap F E c * ζ * (algebraMap F E c * ζ⁻¹) =
            algebraMap F E (c ^ 2) := by
          rw [map_pow]
          field_simp [hζ0]
        rw [hid]
        congr 1
        dsimp only [c]
        ring
      have hfq_w : frobq F E w = w + 1 := by
        have hw0 : w ≠ 0 := mul_ne_zero hcE_ne (ne_zero_of_mem_mu F E hζ)
        apply mul_left_cancel₀ hw0
        calc w * frobq F E w = algebraMap F E (b ^ 2 / ta ^ 2) := hw_norm
          _ = w ^ 2 + w := hw_eq.symm
          _ = w * (w + 1) := by ring
      have htrE : Algebra.trace (ZMod 2) E (algebraMap F E (b ^ 2 / ta ^ 2)) = 0 :=
        (exists_sq_add_self_eq_iff E (algebraMap F E (b ^ 2 / ta ^ 2))).mp ⟨w, hw_eq⟩
      by_contra htr_ne1
      have htr0 : Algebra.trace (ZMod 2) F (b ^ 2 / ta ^ 2) = 0 := by
        generalize h : Algebra.trace (ZMod 2) F (b ^ 2 / ta ^ 2) = z
        fin_cases z
        · rfl
        · exact absurd h htr_ne1
      obtain ⟨wf, hwf⟩ := (exists_sq_add_self_eq_iff F (b ^ 2 / ta ^ 2)).mpr htr0
      have hw_diff : (w + algebraMap F E wf) ^ 2 + (w + algebraMap F E wf) = 0 := by
        rw [add_pow_char]
        calc w ^ 2 + (algebraMap F E wf) ^ 2 + (w + algebraMap F E wf)
            = (w ^ 2 + w) + algebraMap F E (wf ^ 2 + wf) := by
              simp only [map_add, map_pow]
              ring
          _ = algebraMap F E (b ^ 2 / ta ^ 2) + algebraMap F E (b ^ 2 / ta ^ 2) := by
              rw [hw_eq, hwf]
          _ = algebraMap F E (b ^ 2 / ta ^ 2) * 2 := by ring
          _ = 0 := by rw [h2E, mul_zero]
      have hmemF : w ∈ Set.range (algebraMap F E) := by
        have hfac : (w + algebraMap F E wf) * (w + algebraMap F E wf + 1) = 0 := by
          linear_combination hw_diff
        rcases mul_eq_zero.mp hfac with h0 | h1
        · refine ⟨wf, ?_⟩
          linear_combination -h0 + algebraMap F E wf * h2E
        · refine ⟨wf + 1, ?_⟩
          rw [map_add, map_one]
          linear_combination -h1 + (algebraMap F E wf + 1) * h2E
      have hfix : frobq F E w = w := (frobq_eq_self_iff F E w).mpr hmemF
      rw [hfq_w] at hfix
      exact one_ne_zero (by linear_combination hfix)
    · intro htr1
      have htrE : Algebra.trace (ZMod 2) E (algebraMap F E (b ^ 2 / ta ^ 2)) = 0 := by
        rw [← Algebra.trace_trace (R := ZMod 2) (S := F) (T := E)]
        have htrFE : Algebra.trace F E (algebraMap F E (b ^ 2 / ta ^ 2)) = 0 := by
          rw [Algebra.trace_algebraMap, hdeg, nsmul_eq_mul, Nat.cast_ofNat, h2F, zero_mul]
        rw [htrFE, map_zero]
      obtain ⟨w, hw⟩ := (exists_sq_add_self_eq_iff E (algebraMap F E (b ^ 2 / ta ^ 2))).mpr htrE
      have hw_not_F : w ∉ Set.range (algebraMap F E) := by
        rintro ⟨wf, rfl⟩
        have htr0 : Algebra.trace (ZMod 2) F (b ^ 2 / ta ^ 2) = 0 := by
          refine (exists_sq_add_self_eq_iff F (b ^ 2 / ta ^ 2)).mp ⟨wf, ?_⟩
          exact (algebraMap F E).injective (by simpa [map_add, map_pow] using hw)
        rw [htr0] at htr1
        exact zero_ne_one htr1
      have hfq_w : frobq F E w = w + 1 := by
        have hfq_sol : (frobq F E w) ^ 2 + frobq F E w = algebraMap F E (b ^ 2 / ta ^ 2) := by
          rw [← map_pow, ← map_add, hw, frobq_algebraMap]
        have hfac : (frobq F E w + w) * (frobq F E w + w + 1) = 0 := by
          have hsq : (frobq F E w + w) ^ 2 + (frobq F E w + w) = 0 := by
            rw [add_pow_char]
            calc (frobq F E w) ^ 2 + w ^ 2 + (frobq F E w + w)
                = ((frobq F E w) ^ 2 + frobq F E w) + (w ^ 2 + w) := by ring
              _ = algebraMap F E (b ^ 2 / ta ^ 2) + algebraMap F E (b ^ 2 / ta ^ 2) := by
                  rw [hfq_sol, hw]
              _ = algebraMap F E (b ^ 2 / ta ^ 2) * 2 := by ring
              _ = 0 := by rw [h2E, mul_zero]
          linear_combination hsq
        rcases mul_eq_zero.mp hfac with h0 | h1
        · exfalso
          apply hw_not_F
          rw [← frobq_eq_self_iff F E w]
          calc frobq F E w = (frobq F E w + w) - w := by ring
            _ = 0 - w := by rw [h0]
            _ = w - w * 2 := by ring
            _ = w := by rw [h2E, mul_zero, sub_zero]
        · calc frobq F E w = (frobq F E w + w + 1) - (w + 1) := by ring
            _ = 0 - (w + 1) := by rw [h1]
            _ = (w + 1) - (w + 1) * 2 := by ring
            _ = w + 1 := by rw [h2E, mul_zero, sub_zero]
      let ζ : E := w / algebraMap F E c
      have hbE2_ne : algebraMap F E b ^ 2 ≠ 0 :=
        pow_ne_zero 2 (fun h0 ↦ hb ((algebraMap F E).injective (by simpa using h0)))
      refine ⟨ζ, ?_, ?_⟩
      · rw [mem_mu_iff, pow_succ', ← frobq_apply]
        dsimp only [ζ, c]
        simp only [map_div₀, frobq_algebraMap, hfq_w]
        field_simp [hcE_ne, htaE_ne]
        calc w * algebraMap F E ta ^ 2 * (w + 1) / algebraMap F E b ^ 2
            = (w ^ 2 + w) * algebraMap F E ta ^ 2 / algebraMap F E b ^ 2 := by ring
          _ = algebraMap F E (b ^ 2 / ta ^ 2) * algebraMap F E ta ^ 2 /
                algebraMap F E b ^ 2 := by
              rw [hw]
          _ = (algebraMap F E b ^ 2 / algebraMap F E ta ^ 2) * algebraMap F E ta ^ 2 /
                algebraMap F E b ^ 2 := by
              simp only [map_div₀, map_pow]
          _ = 1 := by
              field_simp [htaE2_ne, hbE2_ne]
              exact div_self (fun h0 ↦ hb ((algebraMap F E).injective (by simpa using h0)))
      · dsimp only [ζ, c]
        simp only [map_div₀]
        field_simp [hcE_ne, htaE_ne]
        have hw_num : w * algebraMap F E ta ^ 2 * (w + 1) + algebraMap F E b ^ 2 =
            algebraMap F E ta ^ 2 * (w ^ 2 + w - algebraMap F E (b ^ 2 / ta ^ 2)) := by
          simp only [map_div₀, map_pow]
          calc w * algebraMap F E ta ^ 2 * (w + 1) + algebraMap F E b ^ 2
              = algebraMap F E ta ^ 2 * (w ^ 2 + w - algebraMap F E b ^ 2 / algebraMap F E ta ^ 2) +
                  algebraMap F E b ^ 2 * 2 := by
                field_simp [htaE2_ne]
                ring
            _ = algebraMap F E ta ^ 2 *
                  (w ^ 2 + w - algebraMap F E b ^ 2 / algebraMap F E ta ^ 2) := by
                rw [h2E, mul_zero, add_zero]
        rw [hw_num, hw, sub_self, mul_zero, zero_div]
  constructor
  · rintro ⟨hcop, hno⟩
    refine ⟨hcop, fun htr1 ↦ ?_⟩
    obtain ⟨ζ, hζ, hCζ⟩ := hroot_iff.mpr htr1
    exact hno ζ hζ hCζ
  · rintro ⟨hcop, htr_ne1⟩
    refine ⟨hcop, fun ζ hζ hCζ ↦ htr_ne1 (hroot_iff.mp ⟨ζ, hζ, hCζ⟩)⟩

end ReciprocalQuadDegreeQPlusOne

end Papers.arxiv_2404_00927
