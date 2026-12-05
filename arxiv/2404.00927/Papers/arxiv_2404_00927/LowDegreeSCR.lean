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

public import Papers.arxiv_2404_00927.FieldEquations

/-!
# Permutation Polynomials via Low-Degree SCR Polynomials

This module formalizes Section 3 results `\label{3.1}` through `\label{3.12}` of
`arXiv:2404.00927v1`, including:
- the general SCR product permutation criterion (`\label{3.1}`, `\label{3.2}`, `\label{3.3}`);
- non-permutation for degree-one SCR factors (`\label{3.4}`, `\label{3.5}`);
- even-characteristic degree-two SCR permutation polynomials (`\label{3.6}`);
- base-field descent of the Möbius numerator (`\label{3.7}`);
- odd-characteristic degree-two SCR rootlessness (`\label{3.8}`, repaired to require that
  `b ^ 2 - 4 * Algebra.norm F a` is a nonzero square in `F`) and its permutation polynomial
  corollaries (`\label{3.9}`, `\label{3.10}`);
- even-characteristic `2 * q`-degree SCR polynomials (`\label{3.11}`) and binomial degree-three
  SCR polynomials (`\label{3.12}`).

## Main declarations

- `Papers.«arxiv-2404.00927».IsAdmissibleB`: admissibility predicate (`\label{3.3}`).
- `Papers.«arxiv-2404.00927».bijOn_mu_mul_scr_iff`: bijection on `mu F E` (`\label{3.1}`).
- `Papers.«arxiv-2404.00927».permutes_mul_scr_iff`: permutation criterion (`\label{3.2}`).
- `Papers.«arxiv-2404.00927».exists_root_mu_scr_deg_one`: degree-one SCR roots (`\label{3.4}`).
- `Papers.«arxiv-2404.00927».not_permutes_mul_scr_deg_one`: non-permutation (`\label{3.5}`).
- `Papers.«arxiv-2404.00927».permutes_mul_quad_even_iff`: even-char degree-2 (`\label{3.6}`).
- `Papers.«arxiv-2404.00927».scrMobiusNumer_coeff_mem_range`: base-field descent (`\label{3.7}`).
- `Papers.«arxiv-2404.00927».no_root_mu_quad_odd_iff`: odd-char degree-2 criterion (`\label{3.8}`).
- `Papers.«arxiv-2404.00927».permutes_mul_quad_odd_iff`: odd-char degree-2 (`\label{3.9}`).
- `Papers.«arxiv-2404.00927».permutes_mul_frob_quad_odd_iff`: odd-char degree-`2q` (`\label{3.10}`).
- `Papers.«arxiv-2404.00927».permutes_mul_frob_quad_even_iff`: even-char degree-`2q`
  (`\label{3.11}`).
- `Papers.«arxiv-2404.00927».permutes_mul_binom_deg_three_iff`: degree-3 binomial (`\label{3.12}`).

## Source correspondence

- `main.tex` (`arXiv:2404.00927v1`), Section 3:
  `\label{3.1}`–`\label{3.12}`.

## Formalization notes

- Lemma 3.8 (`\label{3.8}`) and downstream Theorems 3.9 (`\label{3.9}`) and 3.10 (`\label{3.10}`)
  require `b ^ 2 - 4 * Algebra.norm F a` to be a nonzero square in `F` rather than a nonzero
  non-square, because `(frobq F E δ - δ) ^ 2` is a non-square in `Fˣ` for `δ ∉ F`.
-/

@[expose] public section

namespace Papers.arxiv_2404_00927

open Polynomial Finset

section GeneralSCR

variable (F E : Type*) [Field F] [Fintype F] [Field E] [Algebra F E]

/-- Admissibility condition on `B : E[X]` from Remark 3.3 (`\label{3.3}`): `B` has no roots in
`mu F E`, and `x ↦ x ^ r * B^{(q)}(1 / x) / B(x)` permutes `mu F E`. -/
def IsAdmissibleB (r : ℕ) (B : E[X]) : Prop :=
  (∀ ζ ∈ mu F E, B.eval ζ ≠ 0) ∧
    Set.BijOn (fun x : E ↦ x ^ r * (B.map (frobq F E)).eval x⁻¹ / B.eval x)
      (mu F E) (mu F E)

/-- Helper: if `s ≡ r [MOD n]` and `x ^ n = 1`, then `x ^ s = x ^ r`. -/
private theorem pow_eq_of_modEq' {K : Type*} [Field K] {x : K} {n r s : ℕ}
    (hsr : s ≡ r [MOD n]) (hxn : x ^ n = 1) : x ^ s = x ^ r := by
  obtain hk | hk := le_total s r
  · have hdvd : n ∣ r - s := (Nat.modEq_iff_dvd' hk).mp hsr
    rcases hdvd with ⟨c, hc⟩
    have hr : r = s + n * c := by omega
    rw [hr, pow_add, pow_mul, hxn, one_pow, mul_one]
  · have hdvd : n ∣ s - r := (Nat.modEq_iff_dvd' hk).mp hsr.symm
    rcases hdvd with ⟨c, hc⟩
    have hs : s = r + n * c := by omega
    rw [hs, pow_add, pow_mul, hxn, one_pow, mul_one]

/-- Lemma 3.1 (`\label{3.1}`): for `C` an SCR polynomial and `B` admissible of index `r`,
`x ^ s * B(x) ^ (q - 1) * C(x) ^ (q - 1)` permutes `mu F E` if and only if `C` has no root in
`mu F E`, where `s ≡ r + C.natDegree [MOD q + 1]`. -/
theorem bijOn_mu_mul_scr_iff [Finite E] (hdeg : Module.finrank F E = 2)
    {r s : ℕ} {B C : E[X]} (hB : IsAdmissibleB F E r B) (hC : IsSCR F E C)
    (hs : s ≡ r + C.natDegree [MOD qCard F + 1]) :
    Set.BijOn (fun x : E ↦ x ^ s * (B.eval x) ^ (qCard F - 1) * (C.eval x) ^ (qCard F - 1))
      (mu F E) (mu F E) ↔ ∀ ζ ∈ mu F E, C.eval ζ ≠ 0 := by
  have heq_fn :
      (fun x : E ↦ x ^ s * (B.eval x) ^ (qCard F - 1) * (C.eval x) ^ (qCard F - 1)) =
        (fun x : E ↦ x ^ s * ((B * C).eval x) ^ (qCard F - 1)) := by
    ext x
    rw [eval_mul, mul_pow, mul_assoc]
  have hcongr :
      Set.BijOn (fun x : E ↦ x ^ s * ((B * C).eval x) ^ (qCard F - 1)) (mu F E) (mu F E) ↔
        Set.BijOn (fun x : E ↦ x ^ (r + C.natDegree) * ((B * C).eval x) ^ (qCard F - 1))
          (mu F E) (mu F E) :=
    ⟨fun h ↦ h.congr fun x hx ↦ by dsimp only; rw [pow_eq_of_modEq' hs hx],
      fun h ↦ h.congr fun x hx ↦ by dsimp only; rw [← pow_eq_of_modEq' hs hx]⟩
  rw [heq_fn, hcongr,
    bijOn_mu_iff_no_root_and_recip F E (r := r + C.natDegree) (s := r + C.natDegree)
      (Nat.ModEq.refl _) (B * C)]
  constructor
  · rintro ⟨hnoBC, _⟩ ζ hζ
    have hBC := hnoBC ζ hζ
    rw [eval_mul] at hBC
    exact right_ne_zero_of_mul hBC
  · intro hnoC
    refine ⟨?_, ?_⟩
    · intro ζ hζ
      rw [eval_mul]
      exact mul_ne_zero (hB.1 ζ hζ) (hnoC ζ hζ)
    · obtain ⟨hC0, β, hrel⟩ := hC
      have hβ : β ∈ mu F E := IsSCR.beta_mem_mu F E hdeg hC0 hrel
      have hβ0 : β ≠ 0 := ne_zero_of_mem_mu F E hβ
      let gB : E → E := fun x ↦ x ^ r * (B.map (frobq F E)).eval x⁻¹ / B.eval x
      let mulβ : E → E := fun z ↦ z * β
      have hmulβ_bij : Set.BijOn mulβ (mu F E) (mu F E) := by
        refine ⟨fun z hz ↦ mul_mem_mu F E hz hβ,
          fun z₁ _ z₂ _ h ↦ mul_right_cancel₀ hβ0 h,
          fun y hy ↦ ⟨y * β⁻¹, mul_mem_mu F E hy (inv_mem_mu F E hβ), ?_⟩⟩
        dsimp only [mulβ]
        rw [mul_assoc, inv_mul_cancel₀ hβ0, mul_one]
      have hcomp := hmulβ_bij.comp hB.2
      refine hcomp.congr fun x hx ↦ ?_
      have hx0 : x ≠ 0 := ne_zero_of_mem_mu F E hx
      have hBx0 : B.eval x ≠ 0 := hB.1 x hx
      have hCx0 : C.eval x ≠ 0 := hnoC x hx
      have hevalC := IsSCR.eval_inv F E hrel hx0
      dsimp only [Function.comp_apply, mulβ, gB]
      rw [Polynomial.map_mul, eval_mul, eval_mul]
      calc (x ^ r * (B.map (frobq F E)).eval x⁻¹ / B.eval x) * β
          = (x ^ r * (B.map (frobq F E)).eval x⁻¹ / B.eval x) *
              ((x ^ C.natDegree * (C.map (frobq F E)).eval x⁻¹) / C.eval x) := by
            rw [hevalC, mul_div_cancel_right₀ _ hCx0]
        _ = x ^ (r + C.natDegree) *
              ((B.map (frobq F E)).eval x⁻¹ * (C.map (frobq F E)).eval x⁻¹) /
              (B.eval x * C.eval x) := by
            rw [pow_add]
            field_simp [hBx0, hCx0]

/-- Theorem 3.2 (`\label{3.2}`): for `C` an SCR polynomial and `B` admissible of index `r`,
`x ^ s * B(x ^ (q - 1)) * C(x ^ (q - 1))` permutes `E` if and only if `Nat.Coprime s (q - 1)`
and `C` has no root in `mu F E`, where `s ≡ r + C.natDegree [MOD q + 1]`. -/
theorem permutes_mul_scr_iff [Finite E] (hdeg : Module.finrank F E = 2)
    {r s : ℕ} (hs0 : 0 < s) {B C : E[X]} (hB : IsAdmissibleB F E r B) (hC : IsSCR F E C)
    (hs : s ≡ r + C.natDegree [MOD qCard F + 1]) :
    Function.Bijective
        (fun x : E ↦ x ^ s * B.eval (x ^ (qCard F - 1)) * C.eval (x ^ (qCard F - 1))) ↔
      Nat.Coprime s (qCard F - 1) ∧ ∀ ζ ∈ mu F E, C.eval ζ ≠ 0 := by
  have heq_fn :
      (fun x : E ↦ x ^ s * B.eval (x ^ (qCard F - 1)) * C.eval (x ^ (qCard F - 1))) =
        (fun x : E ↦ x ^ s * (B * C).eval (x ^ (qCard F - 1))) := by
    ext x
    rw [eval_mul, mul_assoc]
  have heq_mu :
      (fun x : E ↦ x ^ s * (B * C).eval x ^ (qCard F - 1)) =
        (fun x : E ↦ x ^ s * B.eval x ^ (qCard F - 1) * C.eval x ^ (qCard F - 1)) := by
    ext x
    rw [eval_mul, mul_pow, mul_assoc]
  rw [heq_fn, permutes_mul_pow_comp_iff F E hdeg hs0 (B * C), heq_mu,
    bijOn_mu_mul_scr_iff F E hdeg hB hC hs]

/-- Lemma 3.4 (`\label{3.4}`): every degree-one SCR polynomial has a root in `mu F E`. -/
theorem exists_root_mu_scr_deg_one {C : E[X]} (hC : IsSCR F E C) (hdeg1 : C.natDegree = 1) :
    ∃ ζ ∈ mu F E, C.eval ζ = 0 := by
  obtain ⟨hC0, β, hrel⟩ := hC
  have hc1 : C.coeff 1 ≠ 0 := by
    rw [← hdeg1]
    exact leadingCoeff_ne_zero.mpr hC0
  have hC_eq : C = Polynomial.C (C.coeff 0) + Polynomial.C (C.coeff 1) * X := by
    rw [add_comm]
    exact eq_X_add_C_of_natDegree_le_one hdeg1.le
  have h0 : (C.coeff 0) ^ qCard F = β * C.coeff 1 := by
    have h := congr_arg (fun P : E[X] ↦ P.coeff 1) hrel
    rw [hdeg1, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
      zero_add] at h
    simpa [smul_eq_mul, coeff_C_mul, coeff_one] using h
  have h1 : (C.coeff 1) ^ qCard F = β * C.coeff 0 := by
    have h := congr_arg (fun P : E[X] ↦ P.coeff 0) hrel
    rw [hdeg1, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
      zero_add] at h
    simpa [smul_eq_mul, coeff_C_mul, coeff_one] using h
  let ζ : E := -(C.coeff 0) / C.coeff 1
  refine ⟨ζ, ?_, ?_⟩
  · rw [mem_mu_iff]
    have hneg1 : (-1 : E) ^ (qCard F + 1) = 1 := neg_one_mem_mu F E
    have hpow_eq : (C.coeff 0) ^ (qCard F + 1) = (C.coeff 1) ^ (qCard F + 1) := by
      calc (C.coeff 0) ^ (qCard F + 1)
          = C.coeff 0 * (C.coeff 0) ^ qCard F := pow_succ' _ _
        _ = C.coeff 0 * (β * C.coeff 1) := by rw [h0]
        _ = (β * C.coeff 0) * C.coeff 1 := by ring
        _ = (C.coeff 1) ^ qCard F * C.coeff 1 := by rw [← h1]
        _ = (C.coeff 1) ^ (qCard F + 1) := (pow_succ _ _).symm
    calc ζ ^ (qCard F + 1)
        = ((-1 : E) * C.coeff 0 / C.coeff 1) ^ (qCard F + 1) := by
          dsimp only [ζ]
          ring
      _ = (-1 : E) ^ (qCard F + 1) * (C.coeff 0) ^ (qCard F + 1) /
            (C.coeff 1) ^ (qCard F + 1) := by
          rw [div_pow, mul_pow]
      _ = 1 * (C.coeff 1) ^ (qCard F + 1) / (C.coeff 1) ^ (qCard F + 1) := by
          rw [hneg1, hpow_eq]
      _ = 1 := by simp [hc1]
  · conv_lhs => rw [hC_eq]
    simp only [ζ, eval_add, eval_mul, eval_C, eval_X]
    field_simp [hc1]
    ring

/-- Theorem 3.5 (`\label{3.5}`): for admissible `B`, `β ∈ mu F E`, and `a₁ : E`,
`x ^ s * B(x ^ (q - 1)) * ((β * a₁) ^ q + a₁ * x ^ (q - 1))` never permutes `E`. -/
theorem not_permutes_mul_scr_deg_one [Finite E] (hdeg : Module.finrank F E = 2)
    {s : ℕ} (hs0 : 0 < s) {β : E} (hβ : β ∈ mu F E) (B : E[X]) (a₁ : E) :
    ¬ Function.Bijective
      (fun x : E ↦ x ^ s * B.eval (x ^ (qCard F - 1)) *
        ((β * a₁) ^ qCard F + a₁ * x ^ (qCard F - 1))) := by
  intro hbij
  rcases eq_or_ne a₁ 0 with rfl | ha₁
  · have hzero : (fun x : E ↦ x ^ s * B.eval (x ^ (qCard F - 1)) *
        ((β * 0) ^ qCard F + 0 * x ^ (qCard F - 1))) = fun _ ↦ 0 := by
      ext x
      simp [zero_pow Fintype.card_pos.ne']
    rw [hzero] at hbij
    exact one_ne_zero (hbij.injective rfl)
  · let C : E[X] := Polynomial.C ((β * a₁) ^ qCard F) + Polynomial.C a₁ * X
    have hdeg1 : C.natDegree = 1 := by
      dsimp only [C]
      compute_degree!
    have hC0 : C ≠ 0 := by
      intro h0
      rw [h0, natDegree_zero] at hdeg1
      omega
    have hscr : IsSCR F E C := by
      refine ⟨hC0, β, ?_⟩
      rw [hdeg1, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      have hc0 : C.coeff 0 = (β * a₁) ^ qCard F := by
        simp only [C, coeff_add, coeff_C_mul, coeff_X, coeff_C, Nat.one_ne_zero,
          ↓reduceIte, mul_zero, add_zero]
      have hc1 : C.coeff 1 = a₁ := by
        simp only [C, coeff_add, coeff_C_mul, coeff_X, coeff_C, Nat.one_ne_zero,
          ↓reduceIte, zero_add, mul_one]
      rw [hc0, hc1]
      have hβqq : (β ^ qCard F) ^ qCard F = β := by
        simpa [frobq_apply] using frobq_frobq F E hdeg β
      have haqq : (a₁ ^ qCard F) ^ qCard F = a₁ := by
        simpa [frobq_apply] using frobq_frobq F E hdeg a₁
      have hbaqq : ((β * a₁) ^ qCard F) ^ qCard F = β * a₁ := by
        rw [mul_pow, mul_pow, hβqq, haqq]
      have hβ_mul : β * β ^ qCard F = 1 := by
        rw [← pow_succ', hβ]
      rw [hbaqq]
      simp only [C, Nat.sub_zero, pow_one, Nat.sub_self, pow_zero, Algebra.smul_def,
        Polynomial.algebraMap_eq, mul_one]
      have hC_rhs :
          Polynomial.C β * (Polynomial.C ((β * a₁) ^ qCard F) + Polynomial.C a₁ * X) =
            Polynomial.C (β * a₁) * X + Polynomial.C (a₁ ^ qCard F) := by
        rw [mul_add, ← mul_assoc, ← map_mul, ← map_mul, mul_pow, ← mul_assoc, hβ_mul, one_mul]
        ring
      exact hC_rhs.symm
    obtain ⟨ζ, hζ_mu, hζ_root⟩ := exists_root_mu_scr_deg_one F E hscr hdeg1
    obtain ⟨x, hx0, hxq⟩ := surjOn_pow_sub_one_mu F E hdeg hζ_mu
    dsimp only at hxq
    have hevC : (β * a₁) ^ qCard F + a₁ * ζ = 0 := by
      dsimp only [C] at hζ_root
      simp only [eval_add, eval_mul, eval_C, eval_X] at hζ_root
      linear_combination hζ_root
    have hfx : x ^ s * B.eval (x ^ (qCard F - 1)) *
        ((β * a₁) ^ qCard F + a₁ * x ^ (qCard F - 1)) = 0 := by
      rw [hxq, hevC, mul_zero]
    have hf0 : (0 : E) ^ s * B.eval ((0 : E) ^ (qCard F - 1)) *
        ((β * a₁) ^ qCard F + a₁ * (0 : E) ^ (qCard F - 1)) = 0 := by
      simp [zero_pow hs0.ne']
    exact hx0 (hbij.injective (hfx.trans hf0.symm))

private lemma ne_zero_of_natDegree_pos {P : E[X]} (hdeg : 0 < P.natDegree) : P ≠ 0 := by
  intro h0
  rw [h0, natDegree_zero] at hdeg
  omega

/-- Theorem 3.6 (`\label{3.6}`): in characteristic `2`, for admissible `B` of index `r`,
`a ∉ F`, `b ∈ F*`, and `s ≡ r + 2 [MOD q + 1]`,
`x ^ s * B(x ^ (q - 1)) * (a * x ^ (2 * (q - 1)) + b * x ^ (q - 1) + a ^ q)` permutes `E`
if and only if `Nat.Coprime s (q - 1)` and
`Algebra.trace (ZMod 2) F (Algebra.norm F a / b ^ 2) ≠ 1`. -/
theorem permutes_mul_quad_even_iff [Finite E] (hdeg : Module.finrank F E = 2)
    (hchar : ringChar F = 2) [Algebra (ZMod 2) F]
    {r s : ℕ} (hs0 : 0 < s) {B : E[X]} (hB : IsAdmissibleB F E r B)
    (hs : s ≡ r + 2 [MOD qCard F + 1])
    {a : E} (ha : a ∉ Set.range (algebraMap F E)) {b : F} (hb : b ≠ 0) :
    Function.Bijective
        (fun x : E ↦ x ^ s * B.eval (x ^ (qCard F - 1)) *
          (a * (x ^ (qCard F - 1)) ^ 2 + algebraMap F E b * x ^ (qCard F - 1) + a ^ qCard F)) ↔
      Nat.Coprime s (qCard F - 1) ∧
        Algebra.trace (ZMod 2) F (Algebra.norm F a / b ^ 2) ≠ 1 := by
  have ha0 : a ≠ 0 := fun h0 ↦ ha ⟨0, by simp [h0]⟩
  let C : E[X] :=
    Polynomial.C a * X ^ 2 + Polynomial.C (algebraMap F E b) * X + Polynomial.C (a ^ qCard F)
  have hdegC : C.natDegree = 2 := by
    dsimp only [C]
    compute_degree!
  have hC0 : C ≠ 0 := ne_zero_of_natDegree_pos E (by rw [hdegC]; omega)
  have hscr : IsSCR F E C := by
    refine ⟨hC0, 1, ?_⟩
    rw [hdegC, Polynomial.C_1, one_mul]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add]
    have hc0 : C.coeff 0 = a ^ qCard F := by
      simp only [C, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
      norm_num
    have hc1 : C.coeff 1 = algebraMap F E b := by
      simp only [C, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
      norm_num
    have hc2 : C.coeff 2 = a := by
      simp only [C, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
      norm_num
    rw [hc0, hc1, hc2]
    have haqq : (a ^ qCard F) ^ qCard F = a := by
      simpa [frobq_apply] using frobq_frobq F E hdeg a
    have hbq : (algebraMap F E b) ^ qCard F = algebraMap F E b := by
      simpa [frobq_apply] using frobq_algebraMap F E b
    rw [haqq, hbq]
    simp only [C, Nat.reduceSubDiff, tsub_zero, tsub_self, pow_zero, pow_one,
      Algebra.smul_def, algebraMap_eq]
    ring
  have hev : ∀ y : E, C.eval y = a * y ^ 2 + algebraMap F E b * y + a ^ qCard F := by
    intro y
    simp only [C, eval_add, eval_mul, eval_C, eval_pow, eval_X]
  have heq_fn :
      (fun x : E ↦ x ^ s * B.eval (x ^ (qCard F - 1)) *
        (a * (x ^ (qCard F - 1)) ^ 2 + algebraMap F E b * x ^ (qCard F - 1) + a ^ qCard F)) =
        (fun x : E ↦ x ^ s * B.eval (x ^ (qCard F - 1)) * C.eval (x ^ (qCard F - 1))) := by
    ext x
    rw [hev]
  rw [heq_fn, permutes_mul_scr_iff F E hdeg hs0 hB hscr (by rwa [hdegC])]
  have hquad_iff := has_root_mu_quad_even_iff F E hdeg hchar a hb
  rw [← not_iff_not] at hquad_iff
  push Not at hquad_iff
  simp only [hev, frobq_apply] at hquad_iff ⊢
  rw [hquad_iff]

end GeneralSCR

section MobiusNumeratorAndOddQuad

variable (F E : Type*) [Field F] [Fintype F] [Field E] [Algebra F E]

/-- Cleared-denominator polynomial numerator of `C ∘ ℓ⁻¹` for `ℓ(x) = (δ * x - δ ^ q) / (x - 1)`:
`∑ i ∈ range (n + 1), C (C.coeff i) * (C (frobq F E δ) - X) ^ i * (C δ - X) ^ (n - i)`. -/
noncomputable def scrMobiusNumer (C : E[X]) (δ : E) : E[X] :=
  ∑ i ∈ Finset.range (C.natDegree + 1),
    Polynomial.C (C.coeff i) * (Polynomial.C (frobq F E δ) - X) ^ i *
      (Polynomial.C δ - X) ^ (C.natDegree - i)

/-- Evaluation of `scrMobiusNumer F E C δ` at `algebraMap F E y` relates to `C` evaluated at
`mobiusBaseToMu F E 1 δ y`. -/
theorem eval_scrMobiusNumer_algebraMap (C : E[X]) {δ : E}
    (hδ : δ ∉ Set.range (algebraMap F E)) (y : F) :
    (scrMobiusNumer F E C δ).eval (algebraMap F E y) =
      (δ - algebraMap F E y) ^ C.natDegree * C.eval (mobiusBaseToMu F E 1 δ y) := by
  have hden : δ - algebraMap F E y ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ hδ ⟨y, h.symm⟩
  dsimp only [scrMobiusNumer]
  conv_rhs => rw [eval_eq_sum_range' (Nat.lt_succ_self _), Finset.mul_sum]
  rw [← Polynomial.coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_le : i ≤ C.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  simp only [Polynomial.coe_evalRingHom, eval_mul, eval_pow, eval_sub, eval_C, eval_X,
    mobiusBaseToMu_apply, one_mul, div_pow]
  have hpow_split : (δ - algebraMap F E y) ^ C.natDegree =
      (δ - algebraMap F E y) ^ i * (δ - algebraMap F E y) ^ (C.natDegree - i) := by
    rw [← pow_add, Nat.add_sub_of_le hi_le]
  rw [hpow_split]
  have hden_i : (δ - algebraMap F E y) ^ i ≠ 0 := pow_ne_zero i hden
  field_simp [hden_i]

/-- Remark 3.7 (`\label{3.7}`): if `C : E[X]` satisfies `x ^ n * C^{(q)}(1 / x) = C(x)`, then
every coefficient of `scrMobiusNumer F E C δ` lies in `Set.range (algebraMap F E)`. -/
theorem scrMobiusNumer_coeff_mem_range [Finite E] (hdeg : Module.finrank F E = 2)
    {C : E[X]}
    (hrel : ∑ i ∈ Finset.range (C.natDegree + 1),
      (C.coeff i) ^ qCard F • X ^ (C.natDegree - i) = C)
    (δ : E) (k : ℕ) :
    (scrMobiusNumer F E C δ).coeff k ∈ Set.range (algebraMap F E) := by
  rw [← frobq_eq_self_iff F E]
  let n := C.natDegree
  have hcoeff_symm : ∀ i ≤ n, (C.coeff i) ^ qCard F = C.coeff (n - i) := by
    intro i hi
    have h := congr_arg (Polynomial.lcoeff E (n - i)) hrel
    simp only [map_sum, map_smul, lcoeff_apply, smul_eq_mul] at h
    rw [Finset.sum_eq_single i] at h
    · simpa [n, coeff_X_pow] using h
    · intro j hj hji
      have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hne : n - i ≠ n - j := by omega
      simp [n, coeff_X_pow, hne]
    · intro hi_not
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)) hi_not
  have hmap : (scrMobiusNumer F E C δ).map (frobq F E) = scrMobiusNumer F E C δ := by
    dsimp only [scrMobiusNumer]
    rw [Polynomial.map_sum]
    have hterm :
        (∑ i ∈ Finset.range (C.natDegree + 1),
          (Polynomial.C (C.coeff i) * (Polynomial.C (frobq F E δ) - X) ^ i *
            (Polynomial.C δ - X) ^ (C.natDegree - i)).map (frobq F E)) =
          ∑ i ∈ Finset.range (C.natDegree + 1),
            Polynomial.C (C.coeff (C.natDegree - i)) *
              (Polynomial.C (frobq F E δ) - X) ^ (C.natDegree - i) *
              (Polynomial.C δ - X) ^ i := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_le : i ≤ C.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, map_C, map_X,
        frobq_frobq F E hdeg δ]
      rw [frobq_apply, hcoeff_symm i hi_le]
      ring
    rw [hterm]
    conv_rhs => rw [← Finset.sum_range_reflect (fun i ↦
      Polynomial.C (C.coeff i) * (Polynomial.C (frobq F E δ) - X) ^ i *
        (Polynomial.C δ - X) ^ (C.natDegree - i)) (C.natDegree + 1)]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi_le : i ≤ C.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hsub : C.natDegree + 1 - 1 - i = C.natDegree - i := by omega
    have hsub2 : C.natDegree - (C.natDegree - i) = i := by omega
    rw [hsub, hsub2]
  have hck := congr_arg (fun P : E[X] ↦ P.coeff k) hmap
  simpa [coeff_map] using hck

/-- Lemma 3.8 (`\label{3.8}`, repaired): in odd characteristic, for `a ∉ F`, `b ∈ F*`, and
`(a ^ q + b + a) * (a ^ q - b + a) ≠ 0`, `C(x) = a ^ q + b * x + a * x ^ 2` has no root in
`mu F E` if and only if `b ^ 2 - 4 * Algebra.norm F a` is a nonzero square in `F`. -/
theorem no_root_mu_quad_odd_iff [Finite E] (hdeg : Module.finrank F E = 2)
    (hchar : ringChar F ≠ 2) {a : E} {b : F}
    (hne1 : (a ^ qCard F + algebraMap F E b + a) * (a ^ qCard F - algebraMap F E b + a) ≠ 0) :
    (∀ ζ ∈ mu F E, a ^ qCard F + algebraMap F E b * ζ + a * ζ ^ 2 ≠ 0) ↔
      b ^ 2 - 4 * Algebra.norm F a ≠ 0 ∧ IsSquare (b ^ 2 - 4 * Algebra.norm F a) := by
  have : Fintype E := Fintype.ofFinite E
  have h2F : (2 : F) ≠ 0 := by
    intro h0
    have hdvd : ringChar F ∣ 2 := (CharP.cast_eq_zero_iff F (ringChar F) 2).mp h0
    have hle : ringChar F ≤ 2 := Nat.le_of_dvd (by omega) hdvd
    have h2le : 2 ≤ ringChar F := (CharP.char_is_prime F (ringChar F)).two_le
    omega
  have h2E : (2 : E) ≠ 0 := by
    intro h0
    apply h2F
    apply (algebraMap F E).injective
    rw [map_ofNat, map_zero]
    exact h0
  have h4F : (4 : F) ≠ 0 := by
    have : (4 : F) = 2 * 2 := by ring
    rw [this]
    exact mul_ne_zero h2F h2F
  have hc1 : a ^ qCard F + algebraMap F E b + a ≠ 0 := left_ne_zero_of_mul hne1
  have hc_neg1 : a ^ qCard F - algebraMap F E b + a ≠ 0 := right_ne_zero_of_mul hne1
  obtain ⟨δ, hδ⟩ := exists_not_mem_range (F := F) (E := E) hdeg
  let w : E := frobq F E δ - δ
  have hw0 : w ≠ 0 := sub_ne_zero.mpr fun h ↦ hδ ((frobq_eq_self_iff F E δ).mp h)
  have hfq_w : frobq F E w = -w := by
    dsimp only [w]
    rw [map_sub, frobq_frobq F E hdeg δ]
    ring
  have hw2_mem : w ^ 2 ∈ Set.range (algebraMap F E) := by
    rw [← frobq_eq_self_iff F E, map_pow, hfq_w, neg_sq]
  obtain ⟨v, hv⟩ := hw2_mem
  have hv0 : v ≠ 0 := fun h0 ↦ pow_ne_zero 2 hw0 (by rw [← hv, h0, map_zero])
  have hv_nonsq : ¬ IsSquare v := by
    rintro ⟨s, hs⟩
    have hsq : w ^ 2 = (algebraMap F E s) ^ 2 := by
      rw [← hv, hs, map_mul, sq]
    have hfac : (w - algebraMap F E s) * (w + algebraMap F E s) = 0 := by linear_combination hsq
    rcases mul_eq_zero.mp hfac with hsub | hadd
    · apply hδ
      have hw_mem : w ∈ Set.range (algebraMap F E) := ⟨s, (sub_eq_zero.mp hsub).symm⟩
      have hfq_eq := (frobq_eq_self_iff F E w).mpr hw_mem
      rw [hfq_w] at hfq_eq
      have hw0' : w = 0 := by
        apply mul_left_cancel₀ h2E
        linear_combination -hfq_eq
      exact absurd hw0' hw0
    · apply hδ
      have hw_mem : w ∈ Set.range (algebraMap F E) := ⟨-s, by
        rw [map_neg]
        linear_combination -hadd⟩
      have hfq_eq := (frobq_eq_self_iff F E w).mpr hw_mem
      rw [hfq_w] at hfq_eq
      have hw0' : w = 0 := by
        apply mul_left_cancel₀ h2E
        linear_combination -hfq_eq
      exact absurd hw0' hw0
  let β : E := algebraMap F E b
  let A_E : E := a + a ^ qCard F + β
  let B_E : E := -2 * a ^ qCard F * δ - β * frobq F E δ - β * δ - 2 * a * frobq F E δ
  let D_E : E := β * δ * frobq F E δ + a ^ qCard F * δ ^ 2 + a * (frobq F E δ) ^ 2
  have haqq : (a ^ qCard F) ^ qCard F = a := by
    simpa [frobq_apply] using frobq_frobq F E hdeg a
  have hA_mem : A_E ∈ Set.range (algebraMap F E) := by
    rw [← frobq_eq_self_iff F E]
    dsimp only [A_E, β]
    rw [map_add, map_add, frobq_algebraMap]
    simp only [frobq_apply, haqq]
    ring
  have hB_mem : B_E ∈ Set.range (algebraMap F E) := by
    rw [← frobq_eq_self_iff F E]
    dsimp only [B_E, β]
    simp only [map_sub, map_mul, map_neg, map_ofNat, frobq_algebraMap, frobq_frobq F E hdeg δ]
    simp only [frobq_apply, haqq]
    ring
  have hD_mem : D_E ∈ Set.range (algebraMap F E) := by
    rw [← frobq_eq_self_iff F E]
    dsimp only [D_E, β]
    simp only [map_add, map_mul, map_pow, frobq_algebraMap, frobq_frobq F E hdeg δ]
    simp only [frobq_apply, haqq]
    ring
  obtain ⟨A, hA⟩ := hA_mem
  obtain ⟨B, hB⟩ := hB_mem
  obtain ⟨D, hD⟩ := hD_mem
  have hA0 : A ≠ 0 := by
    intro h0
    apply hc1
    have hAE0 : A_E = 0 := by rw [← hA, h0, map_zero]
    dsimp only [A_E, β] at hAE0
    linear_combination hAE0
  have hnorm : algebraMap F E (Algebra.norm F a) = a * a ^ qCard F := by
    rw [FiniteField.algebraMap_norm_eq_pow_sum, hdeg]
    simp [Finset.sum_range_succ, pow_add, pow_one]
  let u : F := b ^ 2 - 4 * Algebra.norm F a
  have hdisc_eq : B ^ 2 - 4 * A * D = u * v := by
    apply (algebraMap F E).injective
    simp only [map_sub, map_mul, map_pow, map_ofNat, hA, hB, hD, hv, u, hnorm]
    dsimp only [A_E, B_E, D_E, β, w]
    ring
  have hquad_equiv :
      (∀ ζ ∈ mu F E, a ^ qCard F + algebraMap F E b * ζ + a * ζ ^ 2 ≠ 0) ↔
        ∀ y : F, A * y ^ 2 + B * y + D ≠ 0 := by
    have hbij := bijOn_mobiusMuToBase F E hdeg (one_mem_mu F E) hδ
    constructor
    · intro hno y
      obtain ⟨hx_mu, hx1⟩ := mobiusBaseToMu_mem_mu_and_ne F E hdeg (one_mem_mu F E) hδ y
      have hCx := hno (mobiusBaseToMu F E 1 δ y) hx_mu
      have hden : δ - algebraMap F E y ≠ 0 :=
        sub_ne_zero.mpr fun h ↦ hδ ⟨y, h.symm⟩
      intro hy0
      apply hCx
      have hnum_eq :
          algebraMap F E (A * y ^ 2 + B * y + D) =
            (δ - algebraMap F E y) ^ 2 *
              (a ^ qCard F + algebraMap F E b * mobiusBaseToMu F E 1 δ y +
                a * (mobiusBaseToMu F E 1 δ y) ^ 2) := by
        simp only [map_add, map_mul, map_pow, hA, hB, hD, mobiusBaseToMu_apply, one_mul, div_pow]
        dsimp only [A_E, B_E, D_E, β]
        field_simp [hden]
        ring
      rw [hy0, map_zero] at hnum_eq
      exact (mul_eq_zero.mp hnum_eq.symm).resolve_left (pow_ne_zero 2 hden)
    · intro hno_y ζ hζ
      by_cases hζ1 : ζ = 1
      · rw [hζ1]
        simpa using hc1
      · obtain ⟨y, hy⟩ := hbij.mapsTo ⟨hζ, hζ1⟩
        have hinv := mobiusBaseToMu_mobiusMuToBase F E hdeg (one_mem_mu F E) hδ hζ hζ1
        obtain ⟨y', hy', hback⟩ := hinv
        have hden : δ - algebraMap F E y' ≠ 0 :=
          sub_ne_zero.mpr fun h ↦ hδ ⟨y', h.symm⟩
        have hy'_ne := hno_y y'
        have hnum_eq :
            algebraMap F E (A * y' ^ 2 + B * y' + D) =
              (δ - algebraMap F E y') ^ 2 *
                (a ^ qCard F + algebraMap F E b * ζ + a * ζ ^ 2) := by
          conv_rhs => rw [← hback]
          simp only [map_add, map_mul, map_pow, hA, hB, hD, mobiusBaseToMu_apply, one_mul, div_pow]
          dsimp only [A_E, B_E, D_E, β]
          field_simp [hden]
          ring
        intro hCζ
        apply hy'_ne
        apply (algebraMap F E).injective
        rw [hnum_eq, hCζ, mul_zero, map_zero]
  have hno_y_iff : (∀ y : F, A * y ^ 2 + B * y + D ≠ 0) ↔ ¬ IsSquare (B ^ 2 - 4 * A * D) := by
    constructor
    · intro hno ⟨r, hr⟩
      let y0 : F := (r - B) / (2 * A)
      apply hno y0
      have h2A : 2 * A ≠ 0 := mul_ne_zero h2F hA0
      have h4A : 4 * A ≠ 0 := mul_ne_zero h4F hA0
      apply mul_left_cancel₀ h4A
      rw [mul_zero]
      calc 4 * A * (A * y0 ^ 2 + B * y0 + D)
          = (2 * A * y0 + B) ^ 2 - (B ^ 2 - 4 * A * D) := by ring
        _ = r ^ 2 - r * r := by
            dsimp only [y0]
            rw [mul_div_cancel₀ _ h2A, hr]
            ring
        _ = 0 := by ring
    · intro hnsq y hy
      apply hnsq
      refine ⟨2 * A * y + B, ?_⟩
      calc B ^ 2 - 4 * A * D
          = (2 * A * y + B) ^ 2 - 4 * A * (A * y ^ 2 + B * y + D) := by ring
        _ = (2 * A * y + B) ^ 2 - 4 * A * 0 := by rw [hy]
        _ = (2 * A * y + B) * (2 * A * y + B) := by rw [mul_zero, sub_zero, sq]
  rw [hquad_equiv, hno_y_iff, hdisc_eq]
  constructor
  · intro hnsq
    have hu0 : u ≠ 0 := by
      intro h0
      apply hnsq
      rw [h0, zero_mul]
      exact ⟨0, by ring⟩
    refine ⟨hu0, ?_⟩
    by_contra hu_nsq
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
    let uU : Fˣ := Units.mk0 u hu0
    let vU : Fˣ := Units.mk0 v hv0
    obtain ⟨iu, hiu⟩ := Subgroup.mem_zpowers_iff.mp (hg uU)
    obtain ⟨iv, hiv⟩ := Subgroup.mem_zpowers_iff.mp (hg vU)
    have hiu_odd : Odd iu := by
      rw [Int.not_even_iff_odd.symm]
      rintro ⟨k, hk⟩
      apply hu_nsq
      refine ⟨((g ^ k : Fˣ) : F), ?_⟩
      have hunit : uU = (g ^ k) ^ 2 := by
        rw [← hiu, hk, zpow_add, sq]
      simpa [u, uU, sq] using congr_arg Units.val hunit
    have hiv_odd : Odd iv := by
      rw [Int.not_even_iff_odd.symm]
      rintro ⟨k, hk⟩
      apply hv_nonsq
      refine ⟨((g ^ k : Fˣ) : F), ?_⟩
      have hunit : vU = (g ^ k) ^ 2 := by
        rw [← hiv, hk, zpow_add, sq]
      simpa [vU, sq] using congr_arg Units.val hunit
    obtain ⟨k, hk⟩ := Odd.add_odd hiu_odd hiv_odd
    apply hnsq
    refine ⟨((g ^ k : Fˣ) : F), ?_⟩
    have hunit : uU * vU = (g ^ k) ^ 2 := by
      rw [← hiu, ← hiv, ← zpow_add, hk, zpow_add, sq]
    simpa [uU, vU, sq] using congr_arg Units.val hunit
  · rintro ⟨hu0, ⟨r, hr⟩⟩ ⟨t, ht⟩
    have hr0 : r ≠ 0 := fun h0 ↦ hu0 (by rw [hr, h0, mul_zero])
    apply hv_nonsq
    refine ⟨t / r, ?_⟩
    have hmul : v * r ^ 2 = t ^ 2 := by
      calc v * r ^ 2 = (r * r) * v := by ring
        _ = u * v := by rw [← hr]
        _ = t * t := ht
        _ = t ^ 2 := (sq t).symm
    field_simp [hr0]
    exact hmul

/-- Theorem 3.9 (`\label{3.9}`, repaired): in odd characteristic, for admissible `B` of index
`r`, `a ∉ F`, `b ∈ F*`, `(a ^ q + b + a) * (a ^ q - b + a) ≠ 0`, and `s ≡ r + 2 [MOD q + 1]`,
`x ^ s * B(x ^ (q - 1)) * (a ^ q + b * x ^ (q - 1) + a * x ^ (2 * (q - 1)))` permutes `E`
if and only if `Nat.Coprime s (q - 1)` and
`b ^ 2 - 4 * Algebra.norm F a` is a nonzero square in `F`. -/
theorem permutes_mul_quad_odd_iff [Finite E] (hdeg : Module.finrank F E = 2)
    (hchar : ringChar F ≠ 2)
    {r s : ℕ} (hs0 : 0 < s) {B : E[X]} (hB : IsAdmissibleB F E r B)
    (hs : s ≡ r + 2 [MOD qCard F + 1])
    {a : E} (ha : a ∉ Set.range (algebraMap F E)) {b : F} (hb : b ≠ 0)
    (hne1 : (a ^ qCard F + algebraMap F E b + a) * (a ^ qCard F - algebraMap F E b + a) ≠ 0) :
    Function.Bijective
        (fun x : E ↦ x ^ s * B.eval (x ^ (qCard F - 1)) *
          (a ^ qCard F + algebraMap F E b * x ^ (qCard F - 1) +
            a * (x ^ (qCard F - 1)) ^ 2)) ↔
      Nat.Coprime s (qCard F - 1) ∧
        (b ^ 2 - 4 * Algebra.norm F a ≠ 0 ∧ IsSquare (b ^ 2 - 4 * Algebra.norm F a)) := by
  have ha0 : a ≠ 0 := fun h0 ↦ ha ⟨0, by simp [h0]⟩
  let C : E[X] :=
    Polynomial.C a * X ^ 2 + Polynomial.C (algebraMap F E b) * X + Polynomial.C (a ^ qCard F)
  have hdegC : C.natDegree = 2 := by
    dsimp only [C]
    compute_degree!
  have hC0 : C ≠ 0 := by
    intro h0
    have hc1 := congr_arg (fun P : E[X] ↦ P.coeff 1) h0
    simp only [C, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at hc1
    norm_num at hc1
    exact hb hc1
  have hscr : IsSCR F E C := by
    refine ⟨hC0, 1, ?_⟩
    rw [hdegC, Polynomial.C_1, one_mul]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add]
    have hc0 : C.coeff 0 = a ^ qCard F := by
      simp only [C, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
      norm_num
    have hc1 : C.coeff 1 = algebraMap F E b := by
      simp only [C, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
      norm_num
    have hc2 : C.coeff 2 = a := by
      simp only [C, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
      norm_num
    rw [hc0, hc1, hc2]
    have haqq : (a ^ qCard F) ^ qCard F = a := by
      simpa [frobq_apply] using frobq_frobq F E hdeg a
    have hbq : (algebraMap F E b) ^ qCard F = algebraMap F E b := by
      simpa [frobq_apply] using frobq_algebraMap F E b
    rw [haqq, hbq]
    simp only [C, Nat.reduceSubDiff, tsub_zero, tsub_self, pow_zero, pow_one,
      Algebra.smul_def, algebraMap_eq]
    ring
  have hev : ∀ y : E, C.eval y = a ^ qCard F + algebraMap F E b * y + a * y ^ 2 := by
    intro y
    simp only [C, eval_add, eval_mul, eval_C, eval_pow, eval_X]
    ring
  have heq_fn :
      (fun x : E ↦ x ^ s * B.eval (x ^ (qCard F - 1)) *
        (a ^ qCard F + algebraMap F E b * x ^ (qCard F - 1) +
          a * (x ^ (qCard F - 1)) ^ 2)) =
        (fun x : E ↦ x ^ s * B.eval (x ^ (qCard F - 1)) * C.eval (x ^ (qCard F - 1))) := by
    ext x
    rw [hev]
  rw [heq_fn, permutes_mul_scr_iff F E hdeg hs0 hB hscr (by rwa [hdegC])]
  simp only [hev]
  rw [no_root_mu_quad_odd_iff F E hdeg hchar hne1]

private lemma permutes_mul_frob_quad_iff [Finite E] (hdeg : Module.finrank F E = 2)
    {r s : ℕ} (hs0 : 0 < s) {B : E[X]} (hB : IsAdmissibleB F E r B)
    (hs : s ≡ r + 2 * qCard F [MOD qCard F + 1])
    {a : E} (ha : a ∉ Set.range (algebraMap F E)) {b : F} :
    Function.Bijective
        (fun x : E ↦ x ^ s * B.eval (x ^ (qCard F - 1)) *
          (a ^ qCard F * (x ^ (qCard F - 1)) ^ (2 * qCard F) +
            algebraMap F E b * (x ^ (qCard F - 1)) ^ qCard F + a)) ↔
      Nat.Coprime s (qCard F - 1) ∧
        ∀ ζ ∈ mu F E,
          a ^ qCard F * ζ ^ (2 * qCard F) + algebraMap F E b * ζ ^ qCard F + a ≠ 0 := by
  have ha0 : a ≠ 0 := fun h0 ↦ ha ⟨0, by simp [h0]⟩
  have hq_pos : 0 < qCard F := Fintype.card_pos
  let C : E[X] :=
    Polynomial.C (a ^ qCard F) * X ^ (2 * qCard F) +
      Polynomial.C (algebraMap F E b) * X ^ qCard F + Polynomial.C a
  have hdegC : C.natDegree = 2 * qCard F := by
    dsimp only [C]
    compute_degree! <;> omega
  have hC0 : C ≠ 0 := ne_zero_of_natDegree_pos E (by rw [hdegC]; omega)
  have hscr : IsSCR F E C := by
    refine ⟨hC0, 1, ?_⟩
    rw [hdegC, Polynomial.C_1, one_mul]
    have haqq : (a ^ qCard F) ^ qCard F = a := by
      simpa [frobq_apply] using frobq_frobq F E hdeg a
    have hbq : (algebraMap F E b) ^ qCard F = algebraMap F E b := by
      simpa [frobq_apply] using frobq_algebraMap F E b
    have hcoeff : ∀ j : ℕ, C.coeff j =
        (if j = 2 * qCard F then a ^ qCard F else 0) +
          (if j = qCard F then algebraMap F E b else 0) +
          (if j = 0 then a else 0) := by
      intro j
      simp only [C, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C, mul_ite, mul_one, mul_zero]
    let S : Finset ℕ := {0, qCard F, 2 * qCard F}
    have hS_sub : S ⊆ Finset.range (2 * qCard F + 1) := by
      intro j hj
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hj
      rw [Finset.mem_range]
      omega
    have hS_eq :
        ∑ j ∈ Finset.range (2 * qCard F + 1), C.coeff j ^ qCard F • (X : E[X]) ^ (2 * qCard F - j) =
          ∑ j ∈ S, C.coeff j ^ qCard F • (X : E[X]) ^ (2 * qCard F - j) := by
      symm
      refine Finset.sum_subset hS_sub fun j _ hjS ↦ ?_
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hjS
      push Not at hjS
      have hcj : C.coeff j = 0 := by
        simp [hcoeff, hjS.2.2, hjS.2.1, hjS.1]
      rw [hcj, zero_pow hq_pos.ne']
      exact zero_smul E ((X : E[X]) ^ (2 * qCard F - j))
    rw [hS_eq]
    have h0q : (0 : ℕ) ∉ ({qCard F, 2 * qCard F} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    have hq2q : qCard F ∉ ({2 * qCard F} : Finset ℕ) := by
      rw [Finset.mem_singleton]
      omega
    dsimp only [S]
    rw [Finset.sum_insert h0q, Finset.sum_insert hq2q, Finset.sum_singleton]
    have hc0 : C.coeff 0 = a := by
      simp [hcoeff, hq_pos.ne', hq_pos.ne]
    have hcq : C.coeff (qCard F) = algebraMap F E b := by
      simp [hcoeff, hq_pos.ne']
    have hc2q : C.coeff (2 * qCard F) = a ^ qCard F := by
      simp [hcoeff, hq_pos.ne']
    rw [hc0, hcq, hc2q, haqq, hbq]
    have hsubq : 2 * qCard F - qCard F = qCard F := by omega
    simp only [C, tsub_zero, hsubq, tsub_self, pow_zero, Algebra.smul_def, algebraMap_eq,
      mul_one]
    ring
  have hev : ∀ y : E, C.eval y =
      a ^ qCard F * y ^ (2 * qCard F) + algebraMap F E b * y ^ qCard F + a := by
    intro y
    simp only [C, eval_add, eval_mul, eval_C, eval_pow, eval_X]
  have heq_fn :
      (fun x : E ↦ x ^ s * B.eval (x ^ (qCard F - 1)) *
        (a ^ qCard F * (x ^ (qCard F - 1)) ^ (2 * qCard F) +
          algebraMap F E b * (x ^ (qCard F - 1)) ^ qCard F + a)) =
        (fun x : E ↦ x ^ s * B.eval (x ^ (qCard F - 1)) * C.eval (x ^ (qCard F - 1))) := by
    ext x
    rw [hev]
  rw [heq_fn, permutes_mul_scr_iff F E hdeg hs0 hB hscr (by rwa [hdegC])]
  simp only [hev]

/-- Theorem 3.10 (`\label{3.10}`, repaired): in odd characteristic, for admissible `B` of index
`r`, `a ∉ F`, `b ∈ F*`, `(a ^ q + b + a) * (a ^ q - b + a) ≠ 0`, and `s ≡ r + 2 * q [MOD q + 1]`,
`x ^ s * B(x ^ (q - 1)) * (a ^ q * x ^ (2 * q * (q - 1)) + b * x ^ (q * (q - 1)) + a)`
permutes `E` if and only if `Nat.Coprime s (q - 1)` and `b ^ 2 - 4 * Algebra.norm F a` is a
nonzero square in `F`. -/
theorem permutes_mul_frob_quad_odd_iff [Finite E] (hdeg : Module.finrank F E = 2)
    (hchar : ringChar F ≠ 2)
    {r s : ℕ} (hs0 : 0 < s) {B : E[X]} (hB : IsAdmissibleB F E r B)
    (hs : s ≡ r + 2 * qCard F [MOD qCard F + 1])
    {a : E} (ha : a ∉ Set.range (algebraMap F E)) {b : F} (_hb : b ≠ 0)
    (hne1 : (a ^ qCard F + algebraMap F E b + a) * (a ^ qCard F - algebraMap F E b + a) ≠ 0) :
    Function.Bijective
        (fun x : E ↦ x ^ s * B.eval (x ^ (qCard F - 1)) *
          (a ^ qCard F * (x ^ (qCard F - 1)) ^ (2 * qCard F) +
            algebraMap F E b * (x ^ (qCard F - 1)) ^ qCard F + a)) ↔
      Nat.Coprime s (qCard F - 1) ∧
        (b ^ 2 - 4 * Algebra.norm F a ≠ 0 ∧ IsSquare (b ^ 2 - 4 * Algebra.norm F a)) := by
  rw [permutes_mul_frob_quad_iff F E hdeg hs0 hB hs ha]
  have hroot_iff :
      (∀ ζ ∈ mu F E,
        a ^ qCard F * ζ ^ (2 * qCard F) + algebraMap F E b * ζ ^ qCard F + a ≠ 0) ↔
        ∀ ζ ∈ mu F E, a ^ qCard F + algebraMap F E b * ζ + a * ζ ^ 2 ≠ 0 := by
    refine forall₂_congr fun ζ hζ ↦ ?_
    have hζ0 : ζ ≠ 0 := ne_zero_of_mem_mu F E hζ
    have hζq : ζ ^ qCard F = ζ⁻¹ := by
      rw [← frobq_apply, ← inv_eq_frobq_of_mem_mu F E hζ]
    rw [pow_mul', hζq, inv_pow]
    constructor
    · intro hne h0
      apply hne
      calc a ^ qCard F * (ζ ^ 2)⁻¹ + algebraMap F E b * ζ⁻¹ + a
          = (a ^ qCard F + algebraMap F E b * ζ + a * ζ ^ 2) / ζ ^ 2 := by
            field_simp [hζ0]
        _ = 0 / ζ ^ 2 := by rw [h0]
        _ = 0 := zero_div _
    · intro hne h0
      apply hne
      calc a ^ qCard F + algebraMap F E b * ζ + a * ζ ^ 2
          = (a ^ qCard F * (ζ ^ 2)⁻¹ + algebraMap F E b * ζ⁻¹ + a) * ζ ^ 2 := by
            field_simp [hζ0]
        _ = 0 * ζ ^ 2 := by rw [h0]
        _ = 0 := zero_mul _
  rw [hroot_iff, no_root_mu_quad_odd_iff F E hdeg hchar hne1]

/-- Theorem 3.11 (`\label{3.11}`): in characteristic `2`, for admissible `B` of index `r`,
`a ∉ F`, `b ∈ F*`, and `s ≡ r + 2 * q [MOD q + 1]`,
`x ^ s * B(x ^ (q - 1)) * (a ^ q * x ^ (2 * q * (q - 1)) + b * x ^ (q * (q - 1)) + a)`
permutes `E` if and only if `Nat.Coprime s (q - 1)` and
`Algebra.trace (ZMod 2) F (Algebra.norm F a / b ^ 2) ≠ 1`. -/
theorem permutes_mul_frob_quad_even_iff [Finite E] (hdeg : Module.finrank F E = 2)
    (hchar : ringChar F = 2) [Algebra (ZMod 2) F]
    {r s : ℕ} (hs0 : 0 < s) {B : E[X]} (hB : IsAdmissibleB F E r B)
    (hs : s ≡ r + 2 * qCard F [MOD qCard F + 1])
    {a : E} (ha : a ∉ Set.range (algebraMap F E)) {b : F} (hb : b ≠ 0) :
    Function.Bijective
        (fun x : E ↦ x ^ s * B.eval (x ^ (qCard F - 1)) *
          (a ^ qCard F * (x ^ (qCard F - 1)) ^ (2 * qCard F) +
            algebraMap F E b * (x ^ (qCard F - 1)) ^ qCard F + a)) ↔
      Nat.Coprime s (qCard F - 1) ∧
        Algebra.trace (ZMod 2) F (Algebra.norm F a / b ^ 2) ≠ 1 := by
  rw [permutes_mul_frob_quad_iff F E hdeg hs0 hB hs ha]
  have hroot_iff :
      (∀ ζ ∈ mu F E,
        a ^ qCard F * ζ ^ (2 * qCard F) + algebraMap F E b * ζ ^ qCard F + a ≠ 0) ↔
        ∀ ζ ∈ mu F E, a * ζ ^ 2 + algebraMap F E b * ζ + a ^ qCard F ≠ 0 := by
    refine forall₂_congr fun ζ hζ ↦ ?_
    have hζ0 : ζ ≠ 0 := ne_zero_of_mem_mu F E hζ
    have hζq : ζ ^ qCard F = ζ⁻¹ := by
      rw [← frobq_apply, ← inv_eq_frobq_of_mem_mu F E hζ]
    rw [pow_mul', hζq, inv_pow]
    constructor
    · intro hne h0
      apply hne
      calc a ^ qCard F * (ζ ^ 2)⁻¹ + algebraMap F E b * ζ⁻¹ + a
          = (a * ζ ^ 2 + algebraMap F E b * ζ + a ^ qCard F) / ζ ^ 2 := by
            field_simp [hζ0]
            ring
        _ = 0 / ζ ^ 2 := by rw [h0]
        _ = 0 := zero_div _
    · intro hne h0
      apply hne
      calc a * ζ ^ 2 + algebraMap F E b * ζ + a ^ qCard F
          = (a ^ qCard F * (ζ ^ 2)⁻¹ + algebraMap F E b * ζ⁻¹ + a) * ζ ^ 2 := by
            field_simp [hζ0]
            ring
        _ = 0 * ζ ^ 2 := by rw [h0]
        _ = 0 := zero_mul _
  rw [hroot_iff]
  have hquad_iff := has_root_mu_quad_even_iff F E hdeg hchar a hb
  rw [← not_iff_not] at hquad_iff
  push Not at hquad_iff
  simp only [frobq_apply] at hquad_iff
  rw [hquad_iff]

/-- Theorem 3.12 (`\label{3.12}`): for admissible `B` of index `r`, `a ∉ F`, and
`s ≡ r + 3 [MOD q + 1]`, `x ^ s * B(x ^ (q - 1)) * (a * x ^ (3 * (q - 1)) + a ^ q)` permutes
`E` if and only if `Nat.Coprime s (q - 1)` and `-a ^ (q - 1)` is not a
`((q + 1) / gcd(q + 1, 3))`-th root of unity (equivalently, not a cube in `mu F E`). -/
theorem permutes_mul_binom_deg_three_iff [Finite E] (hdeg : Module.finrank F E = 2)
    {r s : ℕ} (hs0 : 0 < s) {B : E[X]} (hB : IsAdmissibleB F E r B)
    (hs : s ≡ r + 3 [MOD qCard F + 1])
    {a : E} (ha : a ∉ Set.range (algebraMap F E)) :
    Function.Bijective
        (fun x : E ↦ x ^ s * B.eval (x ^ (qCard F - 1)) *
          (a * (x ^ (qCard F - 1)) ^ 3 + a ^ qCard F)) ↔
      Nat.Coprime s (qCard F - 1) ∧
        (-a ^ (qCard F - 1)) ^ ((qCard F + 1) / Nat.gcd (qCard F + 1) 3) ≠ 1 := by
  have ha0 : a ≠ 0 := fun h0 ↦ ha ⟨0, by simp [h0]⟩
  have hq_pos : 0 < qCard F := Fintype.card_pos
  let C : E[X] := Polynomial.C a * X ^ 3 + Polynomial.C (a ^ qCard F)
  have hdegC : C.natDegree = 3 := by
    dsimp only [C]
    compute_degree!
  have hC0 : C ≠ 0 := ne_zero_of_natDegree_pos E (by rw [hdegC]; omega)
  have hscr : IsSCR F E C := by
    refine ⟨hC0, 1, ?_⟩
    rw [hdegC, Polynomial.C_1, one_mul]
    have haqq : (a ^ qCard F) ^ qCard F = a := by
      simpa [frobq_apply] using frobq_frobq F E hdeg a
    have hcoeff : ∀ j : ℕ, C.coeff j =
        (if j = 3 then a else 0) + (if j = 0 then a ^ qCard F else 0) := by
      intro j
      simp only [C, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C, mul_ite, mul_one, mul_zero]
    let S : Finset ℕ := {0, 3}
    have hS_sub : S ⊆ Finset.range 4 := by
      intro j hj
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hj
      rw [Finset.mem_range]
      omega
    have hS_eq :
        ∑ j ∈ Finset.range (3 + 1), C.coeff j ^ qCard F • (X : E[X]) ^ (3 - j) =
          ∑ j ∈ S, C.coeff j ^ qCard F • (X : E[X]) ^ (3 - j) := by
      symm
      refine Finset.sum_subset hS_sub fun j _ hjS ↦ ?_
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hjS
      push Not at hjS
      have hcj : C.coeff j = 0 := by
        simp [hcoeff, hjS.2, hjS.1]
      rw [hcj, zero_pow hq_pos.ne']
      exact zero_smul E ((X : E[X]) ^ (3 - j))
    rw [hS_eq]
    have h03 : (0 : ℕ) ∉ ({3} : Finset ℕ) := by simp
    dsimp only [S]
    rw [Finset.sum_insert h03, Finset.sum_singleton]
    have hc0 : C.coeff 0 = a ^ qCard F := by
      simp [hcoeff]
    have hc3 : C.coeff 3 = a := by
      simp [hcoeff]
    rw [hc0, hc3, haqq]
    simp only [C, Nat.sub_zero, Nat.sub_self, pow_zero, Algebra.smul_def, algebraMap_eq,
      mul_one]
  have hev : ∀ y : E, C.eval y = a * y ^ 3 + a ^ qCard F := by
    intro y
    simp only [C, eval_add, eval_mul, eval_C, eval_pow, eval_X]
  have heq_fn :
      (fun x : E ↦ x ^ s * B.eval (x ^ (qCard F - 1)) *
        (a * (x ^ (qCard F - 1)) ^ 3 + a ^ qCard F)) =
        (fun x : E ↦ x ^ s * B.eval (x ^ (qCard F - 1)) * C.eval (x ^ (qCard F - 1))) := by
    ext x
    rw [hev]
  rw [heq_fn, permutes_mul_scr_iff F E hdeg hs0 hB hscr (by rwa [hdegC])]
  have hw_mem : -a ^ (qCard F - 1) ∈ mu F E := by
    have h1 := neg_one_mem_mu F E
    have h2 := pow_sub_one_mem_mu F E hdeg ha0
    simpa [neg_one_mul] using mul_mem_mu F E h1 h2
  have haq_eq : a ^ qCard F = a ^ (qCard F - 1) * a := by
    rw [← pow_succ, show qCard F - 1 + 1 = qCard F by omega]
  have hroot_iff :
      (∀ ζ ∈ mu F E, C.eval ζ ≠ 0) ↔
        (-a ^ (qCard F - 1)) ^ ((qCard F + 1) / Nat.gcd (qCard F + 1) 3) ≠ 1 := by
    have hcube_iff :
        (∃ ζ ∈ mu F E, ζ ^ 3 = -a ^ (qCard F - 1)) ↔
          (-a ^ (qCard F - 1)) ^ ((qCard F + 1) / Nat.gcd (qCard F + 1) 3) = 1 := by
      let N := qCard F + 1
      let d := Nat.gcd N 3
      have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left _ (Nat.succ_pos _)
      have hd_dvd_N : d ∣ N := Nat.gcd_dvd_left N 3
      have hd_dvd_3 : d ∣ 3 := Nat.gcd_dvd_right N 3
      constructor
      · rintro ⟨ζ, hζ, hζ3⟩
        rw [← hζ3, ← pow_mul]
        have hmul : 3 * (N / d) = N * (3 / d) := by
          rcases hd_dvd_N with ⟨a1, ha1⟩
          rcases hd_dvd_3 with ⟨a2, ha2⟩
          have ha1' : N / d = a1 := by
            rw [ha1]
            exact Nat.mul_div_cancel_left a1 hd_pos
          have ha2' : 3 / d = a2 := by
            rw [ha2]
            exact Nat.mul_div_cancel_left a2 hd_pos
          rw [ha1', ha2', ha1, ha2]
          ring
        rw [hmul, pow_mul, hζ, one_pow]
      · intro hpow1
        classical
        have : Fintype E := Fintype.ofFinite E
        let w : E := -a ^ (qCard F - 1)
        have hw0 : w ≠ 0 := ne_zero_of_mem_mu F E hw_mem
        have hd_le : d ≤ 3 := Nat.le_of_dvd (by omega) hd_dvd_3
        interval_cases hd_val : d
        · have hcop : Nat.Coprime 3 N := by
            rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm]
            exact hd_val
          let c : ℤ := Nat.gcdA 3 N
          let e : ℤ := Nat.gcdB 3 N
          have hbez : (3 : ℤ) * c + (N : ℤ) * e = 1 := by
            have := Nat.gcd_eq_gcd_ab 3 N
            rw [Nat.coprime_iff_gcd_eq_one.mp hcop] at this
            exact this.symm
          let ζ : E := ((Units.mk0 w hw0) ^ c : Eˣ)
          have hwN : (Units.mk0 w hw0) ^ (N : ℤ) = 1 := by
            ext
            simp only [zpow_natCast, Units.val_one]
            exact hw_mem
          have hζ_mu : ζ ∈ mu F E := by
            rw [mem_mu_iff]
            have hu : ((Units.mk0 w hw0) ^ c) ^ N = 1 := by
              calc ((Units.mk0 w hw0) ^ c) ^ N
                  = ((Units.mk0 w hw0) ^ (N : ℤ)) ^ c := by
                    rw [← zpow_natCast, ← zpow_mul, mul_comm c (N : ℤ), zpow_mul]
                _ = 1 ^ c := by rw [hwN]
                _ = 1 := one_zpow c
            simpa [ζ] using congr_arg Units.val hu
          refine ⟨ζ, hζ_mu, ?_⟩
          have hζ3 : ((Units.mk0 w hw0) ^ c) ^ (3 : ℕ) = Units.mk0 w hw0 := by
            calc ((Units.mk0 w hw0) ^ c) ^ (3 : ℕ)
                = ((Units.mk0 w hw0) ^ c) ^ (3 : ℤ) := (zpow_natCast _ 3).symm
              _ = ((Units.mk0 w hw0) ^ c) ^ (3 : ℤ) * ((Units.mk0 w hw0) ^ (N : ℤ)) ^ e := by
                  rw [hwN, one_zpow, mul_one]
              _ = (Units.mk0 w hw0) ^ ((3 : ℤ) * c + (N : ℤ) * e) := by
                  rw [← zpow_mul, ← zpow_mul, mul_comm c (3 : ℤ), ← zpow_add]
              _ = (Units.mk0 w hw0) ^ (1 : ℤ) := by rw [hbez]
              _ = Units.mk0 w hw0 := zpow_one _
          simpa [ζ] using congr_arg Units.val hζ3
        · exfalso
          rcases hd_dvd_3 with ⟨k, hk⟩
          omega
        · have h3_dvd_N : 3 ∣ N := hd_val ▸ hd_dvd_N
          have hN_eq : 3 * (N / 3) = N := Nat.mul_div_cancel' h3_dvd_N
          have hN3 : 3 ≤ N := Nat.le_of_dvd (Nat.succ_pos _) h3_dvd_N
          have hNd3_pos : 0 < N / 3 := Nat.div_pos hN3 (by omega)
          have hw_Nd3 : w ^ (N / 3) = 1 := by
            simpa [w, N, d, hd_val] using hpow1
          let M : Finset E := Finset.univ.filter (fun x : E ↦ x ∈ mu F E)
          let M₃ : Finset E := M.filter (fun y : E ↦ y ^ (N / 3) = 1)
          have hM_card : M.card = N := card_mu F E hdeg
          have himg_sub : M.image (fun x : E ↦ x ^ 3) ⊆ M₃ := by
            intro y hy
            rcases Finset.mem_image.mp hy with ⟨x, hxM, rfl⟩
            have hx_mu : x ∈ mu F E := (Finset.mem_filter.mp hxM).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
            · rw [mem_mu_iff, ← pow_mul, mul_comm 3 _, pow_mul, hx_mu, one_pow]
            · rw [← pow_mul, hN_eq]
              exact hx_mu
          have hM₃_card : M₃.card ≤ N / 3 := by
            have hne : (X ^ (N / 3) - 1 : E[X]) ≠ 0 := X_pow_sub_C_ne_zero hNd3_pos 1
            have hsub : M₃ ⊆ (X ^ (N / 3) - 1 : E[X]).roots.toFinset := by
              intro y hy
              rw [Multiset.mem_toFinset, mem_roots hne, IsRoot, eval_sub, eval_pow, eval_X,
                eval_one, sub_eq_zero]
              exact (Finset.mem_filter.mp hy).2
            have hdegX : (X ^ (N / 3) - 1 : E[X]).natDegree = N / 3 := natDegree_X_pow_sub_C 1
            exact (Finset.card_le_card hsub).trans
              ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans (by omega)))
          have hfib : ∀ y ∈ M.image (fun x : E ↦ x ^ 3),
              (M.filter (fun x : E ↦ x ^ 3 = y)).card ≤ 3 := by
            intro y _
            have hne : (X ^ 3 - Polynomial.C y : E[X]) ≠ 0 := X_pow_sub_C_ne_zero (by omega) y
            have hsub : M.filter (fun x : E ↦ x ^ 3 = y) ⊆
                (X ^ 3 - Polynomial.C y : E[X]).roots.toFinset := by
              intro x hx
              rw [Multiset.mem_toFinset, mem_roots hne, IsRoot, eval_sub, eval_pow, eval_X,
                eval_C, sub_eq_zero]
              exact (Finset.mem_filter.mp hx).2
            have hdegX : (X ^ 3 - Polynomial.C y : E[X]).natDegree = 3 := natDegree_X_pow_sub_C y
            exact (Finset.card_le_card hsub).trans
              ((Multiset.toFinset_card_le _).trans ((card_roots' _).trans (by omega)))
          have hle_mul : M.card ≤ (M.image (fun x : E ↦ x ^ 3)).card * 3 := by
            rw [mul_comm]
            exact Finset.card_le_mul_card_image_of_maps_to
              (fun x hx ↦ Finset.mem_image_of_mem _ hx) 3 hfib
          have himg_ge : N / 3 ≤ (M.image (fun x : E ↦ x ^ 3)).card := by
            rw [hM_card, ← hN_eq, mul_comm] at hle_mul
            exact Nat.le_of_mul_le_mul_right hle_mul (by omega)
          have himg_eq : M.image (fun x : E ↦ x ^ 3) = M₃ :=
            Finset.eq_of_subset_of_card_le himg_sub (hM₃_card.trans himg_ge)
          have hwM₃ : w ∈ M₃ :=
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_mem⟩, hw_Nd3⟩
          rw [← himg_eq] at hwM₃
          rcases Finset.mem_image.mp hwM₃ with ⟨ζ, hζM, hζ3⟩
          exact ⟨ζ, (Finset.mem_filter.mp hζM).2, hζ3⟩
    -- Connect `C.eval ζ = 0` to `ζ ^ 3 = -a ^ (q - 1)`:
    have hev_iff : (∀ ζ ∈ mu F E, C.eval ζ ≠ 0) ↔ ¬ ∃ ζ ∈ mu F E, ζ ^ 3 = -a ^ (qCard F - 1) := by
      constructor
      · rintro hno ⟨ζ, hζ, hζ3⟩
        apply hno ζ hζ
        rw [hev, hζ3, haq_eq]
        ring
      · intro hno ζ hζ hCζ
        apply hno
        refine ⟨ζ, hζ, ?_⟩
        rw [hev, haq_eq] at hCζ
        apply mul_left_cancel₀ ha0
        linear_combination hCζ
    rw [hev_iff, hcube_iff]
  rw [hroot_iff]

end MobiusNumeratorAndOddQuad

end Papers.arxiv_2404_00927
