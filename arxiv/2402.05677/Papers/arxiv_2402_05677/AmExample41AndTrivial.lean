module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Nurdagül Anbar, Sadmir Kudin, Wilfried Meidl,
Enes Pasalic, and Alexandr Polujan, "Vectorial Negabent Concepts: Similarities, Differences, and
Generalizations", arXiv:2402.05677 (v1), https://arxiv.org/abs/2402.05677. Original paper copyright
(c) 2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2402_05677.AmConstructions

/-!
# Example `\label{4.1}`, Construction `\label{con: hi trivial}`, and Errata 3a–3b

This module formalizes the AKM22 non-vacuity witness on `GaloisField 2 3`, Example
`\label{4.1}` (and Erratum 3a), and Construction `\label{con: hi trivial}` (and Erratum 3b)
from Section 4.1 (lines 1068–1120) of Anbar, Kudin, Meidl, Pasalic, and Polujan
(`arXiv:2402.05677v1`).

## Main declarations

* `exists_akm22_example_galoisField_two_three`: non-vacuity witness for `\label{CEx}` on
  `GaloisField 2 3` (`e = 3`).
* `example41_corrected_isBivariateZ2kBent`: Example `\label{4.1}` (`y^6` monomials, both
  `a₀ + 2a₁ + 4a₂` and `a₂ + 2a₀ + 4a₁` digit orders, lines 1068–1090).
* `exists_not_isBivariateGbent_example41_linear_typo`: Erratum 3a disproving the linear
  expression without `y^6` (lines 1083–1088).
* `construction_hi_trivial`: Construction `\label{con: hi trivial}` for `[E : 𝔽₂] ≥ 3`
  (lines 1095–1120).
* `not_construction_hi_trivial_finrank_two`, `not_construction_hi_trivial_finrank_one`: Erratum 3b
  counterexamples for `[E : 𝔽₂] = 2` and `[E : 𝔽₂] = 1` (line 1095).

## Source correspondence

* Section 4 (`\label{CEx}`, lines 1025–1035): `exists_akm22_example_galoisField_two_three`.
* Section 4.1, Example `\label{4.1}` (lines 1068–1090): `example41_corrected_isBivariateZ2kBent`,
  `exists_not_isBivariateGbent_example41_linear_typo`.
* Section 4.1, Construction `\label{con: hi trivial}` (lines 1095–1120): `construction_hi_trivial`,
  `not_construction_hi_trivial_finrank_two`, `not_construction_hi_trivial_finrank_one`.

## Formalization Notes

* **Erratum 3a** (Example `\label{4.1}`, lines 1083–1088): the displayed formulas omit `y^6`,
  yielding linear components that fail gbentness under both digit orders
  (`exists_not_isBivariateGbent_example41_linear_typo`).
* **Erratum 3b** (Construction `\label{con: hi trivial}`, line 1095): `m ∈ ℕ` omits `m ≥ 3`;
  for `m = 2`, `1 + a + a^2 = 0` (`not_construction_hi_trivial_finrank_two`), and for `m = 1`,
  coefficients collide (`not_construction_hi_trivial_finrank_one`).
-/

public section

namespace Papers.arxiv_2402_05677

private lemma charP_two_e41 {E : Type*} [Field E] [Algebra (ZMod 2) E] : CharP E 2 :=
  charP_of_injective_algebraMap' (ZMod 2) 2

/-! ### 1. AKM22 Witness and Example `\label{4.1}` with Erratum 3a -/

/-- Non-vacuity witness for `\label{CEx}` (`isBivariateZ2kBent_akm22_example`) on `𝔽₈` (`e = 3`). -/
theorem exists_akm22_example_galoisField_two_three :
    ∃ (e : ℕ) (c₁ c₂ c₃ : GaloisField 2 3),
      Nat.Coprime (2 ^ Module.finrank (ZMod 2) (GaloisField 2 3) - 1) e ∧
        c₁ ≠ 0 ∧ c₂ ≠ 0 ∧ c₃ ≠ 0 ∧ c₁ + c₂ + c₃ ≠ 0 ∧
        c₁ ≠ c₂ ∧ c₁ ≠ c₃ ∧ c₂ ≠ c₃ ∧
        (c₁⁻¹) ^ e + (c₂⁻¹) ^ e + (c₃⁻¹) ^ e = ((c₁ + c₂ + c₃)⁻¹) ^ e := by
  have : CharP (GaloisField 2 3) 2 := charP_two_e41
  obtain ⟨u, hu, _⟩ := exists_primitive_root_galoisField_two_three
  set a : GaloisField 2 3 := (u : GaloisField 2 3)
  obtain ⟨ha0, ha1, ha7, _, _, _, _⟩ := gf8_cubic_identities hu
  obtain ⟨_, _, ha5, _, _⟩ := gf8_cubic_powers hu
  have h12 : (1 : GaloisField 2 3) ≠ a := ha1.symm
  have h13 : (1 : GaloisField 2 3) ≠ a ^ 2 := by
    intro h
    have ha3 : a ^ 3 = a := by rw [pow_succ, ← h, one_mul]
    have hsum : a ^ 3 + a + 1 = 1 := by rw [ha3, CharTwo.add_self_eq_zero, zero_add]
    rw [hsum] at hu; exact one_ne_zero hu
  have h23 : a ≠ a ^ 2 := fun h ↦ ha1 (mul_left_cancel₀ ha0 (by linear_combination -h))
  have ha4_ne : 1 + a + a ^ 2 ≠ 0 := by
    have h : (1 : GaloisField 2 3) + a + a ^ 2 = a ^ 5 := by rw [ha5]; ring
    rw [h]; exact pow_ne_zero 5 ha0
  have hinv3 : ∀ x : GaloisField 2 3, (x⁻¹) ^ 3 = x ^ 4 := fun x ↦ by
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · have hx7 : x ^ 7 = 1 := by
        let _ := Fintype.ofFinite (GaloisField 2 3)
        have hc : Fintype.card (GaloisField 2 3) - 1 = 7 := by
          rw [← Nat.card_eq_fintype_card, GaloisField.card 2 3 (by decide)]
          norm_num
        simpa [hc] using FiniteField.pow_card_sub_one_eq_one x hx
      have hinv : x⁻¹ = x ^ 6 := inv_eq_of_mul_eq_one_right (by rw [← pow_succ', hx7])
      rw [hinv, ← pow_mul, show 6 * 3 = 7 * 2 + 4 by decide, pow_add, pow_mul, hx7, one_pow,
        one_mul]
  have hpow4 : ∀ x y : GaloisField 2 3, (x + y) ^ 4 = x ^ 4 + y ^ 4 := fun x y ↦ by
    have h2 : (2 : GaloisField 2 3) = 0 := CharP.cast_eq_zero _ 2
    linear_combination (2 * x ^ 3 * y + 3 * x ^ 2 * y ^ 2 + 2 * x * y ^ 3) * h2
  refine ⟨3, 1, a, a ^ 2, ?_, one_ne_zero, ha0, pow_ne_zero 2 ha0, ha4_ne, h12, h13, h23, ?_⟩
  · rw [GaloisField.finrank 2 (by decide)]; decide
  · simp only [hinv3, hpow4]

/-- **Example `\label{4.1}` (lines 1068–1090, corrected with `y^6` monomials)**: for any
`a : GaloisField 2 3` with `a ^ 3 + a + 1 = 0`, setting `α₁ = a`, `α₂ = a^4`, `α₃ = a^6`,
`fᵢ(x, y) = Tr(x * αᵢ y^6)`, and `a₀ = f₂ + f₁`, `a₁ = f₃ + f₁`, `a₂ = f₁`, both
`a₀ + 2a₁ + 4a₂` and `a₂ + 2a₀ + 4a₁` are bivariate gbent and bivariate `ℤ₈`-bent. -/
theorem example41_corrected_isBivariateZ2kBent
    {a : GaloisField 2 3} (ha : a ^ 3 + a + 1 = 0) :
    let f₁ : GaloisField 2 3 × GaloisField 2 3 → ZMod 2 :=
      fun q ↦ Algebra.trace (ZMod 2) (GaloisField 2 3) (q.1 * (a * q.2 ^ 6))
    let f₂ : GaloisField 2 3 × GaloisField 2 3 → ZMod 2 :=
      fun q ↦ Algebra.trace (ZMod 2) (GaloisField 2 3) (q.1 * (a ^ 4 * q.2 ^ 6))
    let f₃ : GaloisField 2 3 × GaloisField 2 3 → ZMod 2 :=
      fun q ↦ Algebra.trace (ZMod 2) (GaloisField 2 3) (q.1 * (a ^ 6 * q.2 ^ 6))
    (f₂ + f₁ = fun q ↦ Algebra.trace (ZMod 2) (GaloisField 2 3) (q.1 * (a ^ 2 * q.2 ^ 6))) ∧
      (f₃ + f₁ = fun q ↦ Algebra.trace (ZMod 2) (GaloisField 2 3) (q.1 * (a ^ 5 * q.2 ^ 6))) ∧
      IsBivariateGbent (genBoolBitsEquiv ![f₂ + f₁, f₃ + f₁, f₁]) ∧
      IsBivariateZ2kBent (genBoolBitsEquiv ![f₂ + f₁, f₃ + f₁, f₁]) ∧
      IsBivariateGbent (genBoolBitsEquiv ![f₁, f₂ + f₁, f₃ + f₁]) ∧
      IsBivariateZ2kBent (genBoolBitsEquiv ![f₁, f₂ + f₁, f₃ + f₁]) := by
  have : CharP (GaloisField 2 3) 2 := charP_two_e41
  obtain ⟨ha0, _, ha7, hsum1, h24, h56, h36⟩ := gf8_cubic_identities ha
  obtain ⟨ha3, ha4, ha5, ha6, _⟩ := gf8_cubic_powers ha
  have hm : 3 ≤ Module.finrank (ZMod 2) (GaloisField 2 3) := by
    rw [GaloisField.finrank 2 (by decide)]
  have hd : 6 ^ 2 ≡ 1 [MOD (2 ^ Module.finrank (ZMod 2) (GaloisField 2 3) - 1)] := by
    rw [GaloisField.finrank 2 (by decide)]; decide
  have hpow7 : ∀ {x : GaloisField 2 3}, x ≠ 0 → x ^ (6 + 1) = 1 := fun {x} hx ↦ by
    let _ := Fintype.ofFinite (GaloisField 2 3)
    have hc : Fintype.card (GaloisField 2 3) - 1 = 7 := by
      rw [← Nat.card_eq_fintype_card, GaloisField.card 2 3 (by decide)]
      norm_num
    simpa [hc] using FiniteField.pow_card_sub_one_eq_one x hx
  have hα₁ : a ^ (6 + 1) = 1 := ha7
  have hα₂ : (a ^ 4) ^ (6 + 1) = 1 := hpow7 (pow_ne_zero 4 ha0)
  have hα₃ : (a ^ 6) ^ (6 + 1) = 1 := hpow7 (pow_ne_zero 6 ha0)
  have hα₄ : (a + a ^ 4 + a ^ 6) ^ (6 + 1) = 1 := by rw [hsum1, one_pow]
  let π₁ := monomialInvolutionPerm hm hd hα₁
  let π₂ := monomialInvolutionPerm hm hd hα₂
  let π₃ := monomialInvolutionPerm hm hd hα₃
  let π₄ := monomialInvolutionPerm hm hd hα₄
  have hAm := satisfiesPropertyAm_monomialInvolutionPerm hm hd hα₁ hα₂ hα₃ hα₄
  have hπ₄ : ∀ y, π₄ y = π₁ y + π₂ y + π₃ y := fun y ↦ by
    simp only [π₁, π₂, π₃, π₄, monomialInvolutionPerm_apply]; ring
  let f₁ : GaloisField 2 3 × GaloisField 2 3 → ZMod 2 :=
    fun q ↦ Algebra.trace (ZMod 2) (GaloisField 2 3) (q.1 * (a * q.2 ^ 6))
  let f₂ : GaloisField 2 3 × GaloisField 2 3 → ZMod 2 :=
    fun q ↦ Algebra.trace (ZMod 2) (GaloisField 2 3) (q.1 * (a ^ 4 * q.2 ^ 6))
  let f₃ : GaloisField 2 3 × GaloisField 2 3 → ZMod 2 :=
    fun q ↦ Algebra.trace (ZMod 2) (GaloisField 2 3) (q.1 * (a ^ 6 * q.2 ^ 6))
  have h12_eq : f₂ + f₁ =
      fun q ↦ Algebra.trace (ZMod 2) (GaloisField 2 3) (q.1 * (a ^ 2 * q.2 ^ 6)) := by
    funext q; dsimp only [f₁, f₂, Pi.add_apply]; rw [← map_add]; congr 1
    linear_combination q.1 * q.2 ^ 6 * h24
  have h13_eq : f₃ + f₁ =
      fun q ↦ Algebra.trace (ZMod 2) (GaloisField 2 3) (q.1 * (a ^ 5 * q.2 ^ 6)) := by
    funext q; dsimp only [f₁, f₃, Pi.add_apply]; rw [← map_add]; congr 1
    linear_combination q.1 * q.2 ^ 6 * h56
  have h23_eq : f₃ + f₂ =
      fun q ↦ Algebra.trace (ZMod 2) (GaloisField 2 3) (q.1 * (a ^ 3 * q.2 ^ 6)) := by
    funext q; dsimp only [f₂, f₃, Pi.add_apply]; rw [← map_add]; congr 1
    linear_combination q.1 * q.2 ^ 6 * h36
  have hb1 : IsBivariateBent f₁ := by
    have heq : f₁ = fun q ↦ Algebra.trace (ZMod 2) (GaloisField 2 3) (q.1 * π₁ q.2) + 0 := by
      funext q; simp [f₁, π₁, monomialInvolutionPerm_apply]
    rw [heq]; exact isBivariateBent_maioranaMcFarland π₁ 0
  have hb2 : IsBivariateBent f₂ := by
    have heq : f₂ = fun q ↦ Algebra.trace (ZMod 2) (GaloisField 2 3) (q.1 * π₂ q.2) + 0 := by
      funext q; simp [f₂, π₂, monomialInvolutionPerm_apply]
    rw [heq]; exact isBivariateBent_maioranaMcFarland π₂ 0
  have hb12 : IsBivariateBent (f₂ + f₁) := by
    rw [h12_eq]
    simpa only [monomialInvolutionPerm_apply, Pi.zero_apply, add_zero] using
      isBivariateBent_maioranaMcFarland
        (monomialInvolutionPerm hm hd (hpow7 (pow_ne_zero 2 ha0))) 0
  have hb13 : IsBivariateBent (f₃ + f₁) := by
    rw [h13_eq]
    simpa only [monomialInvolutionPerm_apply, Pi.zero_apply, add_zero] using
      isBivariateBent_maioranaMcFarland
        (monomialInvolutionPerm hm hd (hpow7 (pow_ne_zero 5 ha0))) 0
  have hb23 : IsBivariateBent (f₃ + f₂) := by
    rw [h23_eq]
    simpa only [monomialInvolutionPerm_apply, Pi.zero_apply, add_zero] using
      isBivariateBent_maioranaMcFarland
        (monomialInvolutionPerm hm hd (hpow7 (pow_ne_zero 3 ha0))) 0
  have hgb_std : IsBivariateGbent (genBoolBitsEquiv ![f₂ + f₁, f₃ + f₁, f₁]) := by
    have h := isBivariateGbent_of_satisfiesPropertyAm hAm hπ₄ 0 0 0 0
      (fun _ ↦ by simp) (fun _ ↦ by simp)
    dsimp only at h
    have hf1 : (fun q ↦ Algebra.trace (ZMod 2) (GaloisField 2 3) (q.1 * π₁ q.2) + 0) = f₁ := by
      funext q; simp [f₁, π₁, monomialInvolutionPerm_apply]
    have hf2 : (fun q ↦ Algebra.trace (ZMod 2) (GaloisField 2 3) (q.1 * π₂ q.2) + 0) = f₂ := by
      funext q; simp [f₂, π₂, monomialInvolutionPerm_apply]
    have hf3 : (fun q ↦ Algebra.trace (ZMod 2) (GaloisField 2 3) (q.1 * π₃ q.2) + 0) = f₃ := by
      funext q; simp [f₃, π₃, monomialInvolutionPerm_apply]
    dsimp only [π₁, π₂, π₃] at hf1 hf2 hf3
    simpa only [Pi.zero_apply, hf1, hf2, hf3] using h
  have hz8_std : IsBivariateZ2kBent (genBoolBitsEquiv ![f₂ + f₁, f₃ + f₁, f₁]) :=
    isBivariateZ2kBent_three_bits (f₂ + f₁) (f₃ + f₁) f₁ hgb_std hb12 hb13 (by
      have h : (f₂ + f₁) + (f₃ + f₁) = f₃ + f₂ := funext fun q ↦ by
        simp only [Pi.add_apply]; rw [add_assoc, add_left_comm (f₁ q), CharTwo.add_self_eq_zero,
          add_zero, add_comm]
      rw [h]; exact hb23)
  have h2 : (2 : GaloisField 2 3) = 0 := CharP.cast_eq_zero _ 2
  have hgb_lit : IsBivariateGbent (genBoolBitsEquiv ![f₁, f₂ + f₁, f₃ + f₁]) := by
    let σ₁ := monomialInvolutionPerm hm hd (hpow7 (pow_ne_zero 5 ha0))
    let σ₂ := monomialInvolutionPerm hm hd hα₃
    let σ₃ := monomialInvolutionPerm hm hd (hpow7 (pow_ne_zero 3 ha0))
    have hsum563 : a ^ 5 + a ^ 6 + a ^ 3 = 1 := by
      linear_combination ha5 + ha6 + ha3 + (a ^ 2 + a + 1) * h2
    let σ₄ := monomialInvolutionPerm hm hd (by rw [hsum563, one_pow] :
      (a ^ 5 + a ^ 6 + a ^ 3) ^ (6 + 1) = 1)
    have hAm' := satisfiesPropertyAm_monomialInvolutionPerm hm hd
      (hpow7 (pow_ne_zero 5 ha0)) hα₃ (hpow7 (pow_ne_zero 3 ha0))
      (by rw [hsum563, one_pow])
    have hσ₄ : ∀ y, σ₄ y = σ₁ y + σ₂ y + σ₃ y := fun y ↦ by
      simp only [σ₁, σ₂, σ₃, σ₄, monomialInvolutionPerm_apply]; ring
    have hmain := isBivariateGbent_of_satisfiesPropertyAm hAm' hσ₄ 0 0 0 0
      (fun _ ↦ by simp) (fun _ ↦ by simp)
    dsimp only at hmain
    have h13_swap : (fun q : GaloisField 2 3 × GaloisField 2 3 ↦
        Algebra.trace (ZMod 2) (GaloisField 2 3) (q.1 * σ₂ q.2) +
          (0 : GaloisField 2 3 → ZMod 2) q.2) +
        (fun q : GaloisField 2 3 × GaloisField 2 3 ↦
          Algebra.trace (ZMod 2) (GaloisField 2 3) (q.1 * σ₁ q.2) +
            (0 : GaloisField 2 3 → ZMod 2) q.2) = f₁ := by
      funext q
      simp only [σ₁, σ₂, monomialInvolutionPerm_apply, Pi.add_apply, Pi.zero_apply, add_zero, f₁]
      rw [← map_add]; congr 1
      linear_combination q.1 * q.2 ^ 6 * h56 + q.1 * q.2 ^ 6 * (a ^ 5 - a) * h2
    have h12_swap : (fun q : GaloisField 2 3 × GaloisField 2 3 ↦
        Algebra.trace (ZMod 2) (GaloisField 2 3) (q.1 * σ₃ q.2) +
          (0 : GaloisField 2 3 → ZMod 2) q.2) +
        (fun q : GaloisField 2 3 × GaloisField 2 3 ↦
          Algebra.trace (ZMod 2) (GaloisField 2 3) (q.1 * σ₁ q.2) +
            (0 : GaloisField 2 3 → ZMod 2) q.2) = f₂ + f₁ := by
      funext q
      simp only [σ₁, σ₃, monomialInvolutionPerm_apply, Pi.add_apply, Pi.zero_apply, add_zero]
      rw [show f₂ q + f₁ q = (f₂ + f₁) q from rfl, h12_eq, ← map_add]; congr 1
      have hcoef : a ^ 3 + a ^ 5 = a ^ 2 := by
        linear_combination ha3 + ha5 + (a + 1) * h2
      linear_combination q.1 * q.2 ^ 6 * hcoef
    have h1_swap : (fun q : GaloisField 2 3 × GaloisField 2 3 ↦
        Algebra.trace (ZMod 2) (GaloisField 2 3) (q.1 * σ₁ q.2) +
          (0 : GaloisField 2 3 → ZMod 2) q.2) = f₃ + f₁ := by
      funext q
      simp only [σ₁, monomialInvolutionPerm_apply, Pi.zero_apply, add_zero]
      exact (congrFun h13_eq q).symm
    dsimp only [σ₁, σ₂, σ₃] at h13_swap h12_swap h1_swap
    rw [h13_swap, h12_swap, h1_swap] at hmain
    exact hmain
  have hz8_lit : IsBivariateZ2kBent (genBoolBitsEquiv ![f₁, f₂ + f₁, f₃ + f₁]) :=
    isBivariateZ2kBent_three_bits f₁ (f₂ + f₁) (f₃ + f₁) hgb_lit hb1 hb12 (by
      have h : f₁ + (f₂ + f₁) = f₂ := funext fun q ↦ by
        simp only [Pi.add_apply, add_comm (f₂ q), ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
      rw [h]; exact hb2)
  exact ⟨h12_eq, h13_eq, hgb_std, hz8_std, hgb_lit, hz8_lit⟩

/-- **Erratum 3a (`Example \label{4.1}`, lines 1083–1088)**: the literal displayed formulas
without `y^6` (`a₂ = Tr(x a y)`, `a₀ = Tr(x a² y)`, `a₁ = Tr(x a⁵ y)`) fail gbentness over
`𝔽₈` under both the paper's `a₂ + 2a₀ + 4a₁` order and the standard `a₀ + 2a₁ + 4a₂` order. -/
theorem exists_not_isBivariateGbent_example41_linear_typo :
    ∃ a : GaloisField 2 3, a ^ 3 + a + 1 = 0 ∧
      let a₂ : GaloisField 2 3 × GaloisField 2 3 → ZMod 2 :=
        fun q ↦ Algebra.trace (ZMod 2) (GaloisField 2 3) (q.1 * (a * q.2))
      let a₀ : GaloisField 2 3 × GaloisField 2 3 → ZMod 2 :=
        fun q ↦ Algebra.trace (ZMod 2) (GaloisField 2 3) (q.1 * (a ^ 2 * q.2))
      let a₁ : GaloisField 2 3 × GaloisField 2 3 → ZMod 2 :=
        fun q ↦ Algebra.trace (ZMod 2) (GaloisField 2 3) (q.1 * (a ^ 5 * q.2))
      ¬ IsBivariateGbent (genBoolBitsEquiv ![a₂, a₀, a₁]) ∧
        ¬ IsBivariateGbent (genBoolBitsEquiv ![a₀, a₁, a₂]) := by
  have : CharP (GaloisField 2 3) 2 := charP_two_e41
  obtain ⟨u, hu, _⟩ := exists_primitive_root_galoisField_two_three
  set a : GaloisField 2 3 := (u : GaloisField 2 3)
  obtain ⟨ha0, _, ha7, hsum1, h24, h56, h36⟩ := gf8_cubic_identities hu
  obtain ⟨ha3, ha4, ha5, ha6, _⟩ := gf8_cubic_powers hu
  refine ⟨a, hu, ?_⟩
  dsimp only
  let mulPerm : ∀ c : GaloisField 2 3, c ≠ 0 → Equiv.Perm (GaloisField 2 3) := fun c hc ↦
    { toFun := fun y ↦ c * y
      invFun := fun y ↦ c⁻¹ * y
      left_inv := fun y ↦ by dsimp only; rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
      right_inv := fun y ↦ by dsimp only; rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul] }
  have hinv_sum1 : (a ^ 5)⁻¹ + (a ^ 6)⁻¹ + (a ^ 3)⁻¹ + (1 : GaloisField 2 3)⁻¹ ≠ 0 := by
    have hi5 : (a ^ 5)⁻¹ = a ^ 2 := inv_eq_of_mul_eq_one_right (by linear_combination ha7)
    have hi6 : (a ^ 6)⁻¹ = a := inv_eq_of_mul_eq_one_right (by linear_combination ha7)
    have hi3 : (a ^ 3)⁻¹ = a ^ 4 := inv_eq_of_mul_eq_one_right (by linear_combination ha7)
    rw [hi5, hi6, hi3, inv_one, ha4]
    have h2 : (2 : GaloisField 2 3) = 0 := CharP.cast_eq_zero _ 2
    have heq : a ^ 2 + a + (a ^ 2 + a) + 1 = 1 := by linear_combination (a ^ 2 + a) * h2
    rw [heq]; exact one_ne_zero
  have hinv_sum2 : a⁻¹ + (a ^ 4)⁻¹ + (a ^ 6)⁻¹ + (1 : GaloisField 2 3)⁻¹ ≠ 0 := by
    have hi1 : a⁻¹ = a ^ 6 := inv_eq_of_mul_eq_one_right (by linear_combination ha7)
    have hi4 : (a ^ 4)⁻¹ = a ^ 3 := inv_eq_of_mul_eq_one_right (by linear_combination ha7)
    have hi6 : (a ^ 6)⁻¹ = a := inv_eq_of_mul_eq_one_right (by linear_combination ha7)
    rw [hi1, hi4, hi6, inv_one, ha6, ha3]
    have h2 : (2 : GaloisField 2 3) = 0 := CharP.cast_eq_zero _ 2
    have heq : (a ^ 2 + 1) + (a + 1) + a + 1 = a ^ 2 + 1 := by
      linear_combination (a + 1) * h2
    rw [heq, ← ha6]; exact pow_ne_zero 6 ha0
  have h2 : (2 : GaloisField 2 3) = 0 := CharP.cast_eq_zero _ 2
  have hnot1 : ¬ IsBivariateGbent (genBoolBitsEquiv ![
      (fun q ↦ Algebra.trace (ZMod 2) (GaloisField 2 3) (q.1 * (a * q.2))),
      (fun q ↦ Algebra.trace (ZMod 2) (GaloisField 2 3) (q.1 * (a ^ 2 * q.2))),
      (fun q ↦ Algebra.trace (ZMod 2) (GaloisField 2 3) (q.1 * (a ^ 5 * q.2)))]) := by
    refine not_isBivariateGbent_of_dual_add_ne
      (mulPerm (a ^ 5) (pow_ne_zero 5 ha0))
      (mulPerm (a ^ 6) (pow_ne_zero 6 ha0))
      (mulPerm (a ^ 3) (pow_ne_zero 3 ha0))
      (mulPerm 1 one_ne_zero) 0 0 0 0 ?_ ?_ ?_ ?_ (by simpa [mulPerm] using hinv_sum1)
    · funext q; simp [mulPerm]
    · funext q; simp only [Pi.add_apply, mulPerm, Equiv.coe_fn_mk, Pi.zero_apply, add_zero]
      rw [← map_add]; congr 1
      linear_combination -q.1 * q.2 * h56 + q.1 * q.2 * a * h2
    · funext q; simp only [Pi.add_apply, mulPerm, Equiv.coe_fn_mk, Pi.zero_apply, add_zero]
      rw [← map_add]; congr 1
      have h523 : a ^ 5 + a ^ 2 = a ^ 3 := by linear_combination ha5 - ha3 + a ^ 2 * h2
      linear_combination q.1 * q.2 * h523
    · funext q; simp only [Pi.add_apply, mulPerm, Equiv.coe_fn_mk, Pi.zero_apply, add_zero]
      rw [← map_add, ← map_add]; congr 1
      have h512 : a ^ 5 + a + a ^ 2 = 1 := by linear_combination ha5 + (a + a ^ 2) * h2
      linear_combination q.1 * q.2 * h512
  have hnot2 : ¬ IsBivariateGbent (genBoolBitsEquiv ![
      (fun q ↦ Algebra.trace (ZMod 2) (GaloisField 2 3) (q.1 * (a ^ 2 * q.2))),
      (fun q ↦ Algebra.trace (ZMod 2) (GaloisField 2 3) (q.1 * (a ^ 5 * q.2))),
      (fun q ↦ Algebra.trace (ZMod 2) (GaloisField 2 3) (q.1 * (a * q.2)))]) := by
    refine not_isBivariateGbent_of_dual_add_ne
      (mulPerm a ha0)
      (mulPerm (a ^ 4) (pow_ne_zero 4 ha0))
      (mulPerm (a ^ 6) (pow_ne_zero 6 ha0))
      (mulPerm 1 one_ne_zero) 0 0 0 0 ?_ ?_ ?_ ?_ (by simpa [mulPerm] using hinv_sum2)
    · funext q; simp [mulPerm]
    · funext q; simp only [Pi.add_apply, mulPerm, Equiv.coe_fn_mk, Pi.zero_apply, add_zero]
      rw [← map_add]; congr 1
      linear_combination -q.1 * q.2 * h24 + q.1 * q.2 * a * h2
    · funext q; simp only [Pi.add_apply, mulPerm, Equiv.coe_fn_mk, Pi.zero_apply, add_zero]
      rw [← map_add]; congr 1
      linear_combination -q.1 * q.2 * h56 + q.1 * q.2 * a * h2
    · funext q; simp only [Pi.add_apply, mulPerm, Equiv.coe_fn_mk, Pi.zero_apply, add_zero]
      rw [← map_add, ← map_add]; congr 1
      have h125 : a + a ^ 2 + a ^ 5 = 1 := by linear_combination ha5 + (a + a ^ 2) * h2
      linear_combination q.1 * q.2 * h125
  exact ⟨hnot1, hnot2⟩

/-! ### 2. Construction `\label{con: hi trivial}` and Erratum 3b -/

/-- **Construction `\label{con: hi trivial}` (lines 1095–1120)**: for `[E : 𝔽₂] ≥ 3`, primitive
`a : Eˣ`, and `d = 2 ^ [E : 𝔽₂] - 2`, setting `α₁ = 1`, `α₂ = a`, `α₃ = a^d`, and
`α₄ = 1 + a + a^d`, the four coefficients are nonzero and pairwise distinct, satisfy `αᵢ^(d+1) = 1`,
and the resulting functions `f₁, f₂, f₃` yield both a bivariate gbent and a bivariate `ℤ₈`-bent
function `(f₂ + f₁) + 2(f₃ + f₁) + 4f₁` (as well as `f₁ + 2(f₂ + f₁) + 4(f₃ + f₁)`). -/
theorem construction_hi_trivial {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E]
    (hm : 3 ≤ Module.finrank (ZMod 2) E) {a : Eˣ} (ha : Subgroup.zpowers a = ⊤) :
    let m := Module.finrank (ZMod 2) E
    let d := 2 ^ m - 2
    let α₁ : E := 1
    let α₂ : E := (a : E)
    let α₃ : E := (a : E) ^ d
    let α₄ : E := α₁ + α₂ + α₃
    let f₁ : E × E → ZMod 2 := fun q ↦ Algebra.trace (ZMod 2) E (q.1 * (α₁ * q.2 ^ d))
    let f₂ : E × E → ZMod 2 := fun q ↦ Algebra.trace (ZMod 2) E (q.1 * (α₂ * q.2 ^ d))
    let f₃ : E × E → ZMod 2 := fun q ↦ Algebra.trace (ZMod 2) E (q.1 * (α₃ * q.2 ^ d))
    α₁ ≠ 0 ∧ α₂ ≠ 0 ∧ α₃ ≠ 0 ∧ α₄ ≠ 0 ∧
      List.Pairwise (· ≠ ·) [α₁, α₂, α₃, α₄] ∧
      IsBivariateGbent (genBoolBitsEquiv ![f₂ + f₁, f₃ + f₁, f₁]) ∧
      IsBivariateZ2kBent (genBoolBitsEquiv ![f₂ + f₁, f₃ + f₁, f₁]) ∧
      IsBivariateGbent (genBoolBitsEquiv ![f₁, f₂ + f₁, f₃ + f₁]) ∧
      IsBivariateZ2kBent (genBoolBitsEquiv ![f₁, f₂ + f₁, f₃ + f₁]) := by
  let _ := Fintype.ofFinite E
  have : CharP E 2 := charP_two_e41
  have h2 : (2 : E) = 0 := CharP.cast_eq_zero E 2
  set m := Module.finrank (ZMod 2) E
  set d := 2 ^ m - 2
  set M := 2 ^ m - 1
  have hpow8 : 8 ≤ 2 ^ m :=
    Nat.le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) hm)
  have hd_succ : d + 1 = M := by omega
  have hd_sq : d ^ 2 ≡ 1 [MOD M] := by
    have hsq : (2 ^ m - 2) ^ 2 = 1 + (2 ^ m - 1) * (2 ^ m - 3) := by
      zify [show 1 ≤ 2 ^ m by omega, show 2 ≤ 2 ^ m by omega, show 3 ≤ 2 ^ m by omega]; ring
    change (2 ^ m - 2) ^ 2 % M = 1 % M
    rw [hsq, Nat.add_mul_mod_self_left]
  have hord : orderOf a = M := by
    rw [← Nat.card_zpowers a, ha, Subgroup.card_top, Nat.card_units,
      Nat.card_eq_fintype_card, card_eq_two_pow_finrank (E := E)]
  have hord7 : 7 ≤ orderOf a := by omega
  have haM : a ^ M = 1 := hord ▸ pow_orderOf_eq_one a
  have had_inv : a ^ d = a⁻¹ := by
    refine (inv_eq_of_mul_eq_one_right ?_).symm
    rw [← pow_succ', hd_succ, haM]
  have hpowM : ∀ {x : E}, x ≠ 0 → x ^ (d + 1) = 1 := fun {x} hx ↦ by
    rw [hd_succ]; dsimp only [M]; rw [← card_eq_two_pow_finrank (E := E)]
    exact FiniteField.pow_card_sub_one_eq_one x hx
  let α₁ : E := 1
  let α₂ : E := (a : E)
  let α₃ : E := (a : E) ^ d
  let α₄ : E := α₁ + α₂ + α₃
  have hα₁0 : α₁ ≠ 0 := one_ne_zero
  have hα₂0 : α₂ ≠ 0 := a.ne_zero
  have hα₃0 : α₃ ≠ 0 := pow_ne_zero d a.ne_zero
  have h12 : α₁ ≠ α₂ := fun h ↦ by
    have : a = 1 := Units.ext h.symm
    rw [this, orderOf_one] at hord7; omega
  have h13 : α₁ ≠ α₃ := fun h ↦ by
    have : a⁻¹ = 1 := Units.ext (by rw [← had_inv, Units.val_pow_eq_pow_val]; exact h.symm)
    have ha1 : a = 1 := inv_eq_one.mp this
    rw [ha1, orderOf_one] at hord7; omega
  have h23 : α₂ ≠ α₃ := fun h ↦ by
    have hinv : a = a⁻¹ := Units.ext (by rw [← had_inv, Units.val_pow_eq_pow_val]; exact h)
    have ha2 : a ^ 2 = 1 := by rw [sq]; nth_rw 2 [hinv]; exact mul_inv_cancel a
    have hle := Nat.le_of_dvd (by decide) (orderOf_dvd_of_pow_eq_one ha2)
    omega
  have hα₄0 : α₄ ≠ 0 := fun hsum ↦ by
    have hinv_val : α₃ = ((a⁻¹ : Eˣ) : E) := by
      dsimp only [α₃]; rw [← Units.val_pow_eq_pow_val, had_inv]
    have hquad : 1 + (a : E) + (a : E) ^ 2 = 0 := by
      have hm1 := congrArg (fun z : E ↦ z * (a : E)) hsum
      dsimp only [α₄, α₁, α₂] at hm1
      rw [hinv_val, Units.val_inv_eq_inv_val, zero_mul, add_mul, add_mul, one_mul,
        inv_mul_cancel₀ a.ne_zero, ← sq] at hm1
      linear_combination hm1
    have hcube : (1 : E) + (a : E) ^ 3 = 0 := by
      calc (1 : E) + (a : E) ^ 3 =
          ((1 + (a : E)) * (1 + (a : E) + (a : E) ^ 2)) - (a + (a : E) ^ 2) * 2 := by ring
        _ = 0 := by rw [hquad, h2]; ring
    have ha3 : a ^ 3 = 1 := Units.ext (by
      rw [Units.val_pow_eq_pow_val, Units.val_one]; exact (CharTwo.add_eq_zero.mp hcube).symm)
    have hle := Nat.le_of_dvd (by decide) (orderOf_dvd_of_pow_eq_one ha3)
    omega
  have h14 : α₁ ≠ α₄ := fun h ↦ h23 (CharTwo.add_eq_zero.mp (by linear_combination -h))
  have h24 : α₂ ≠ α₄ := fun h ↦ h13 (CharTwo.add_eq_zero.mp (by linear_combination -h))
  have h34 : α₃ ≠ α₄ := fun h ↦ h12 (CharTwo.add_eq_zero.mp (by linear_combination -h))
  have hpair : List.Pairwise (· ≠ ·) [α₁, α₂, α₃, α₄] := by
    refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_,
      List.pairwise_cons.mpr ⟨by simp, List.Pairwise.nil⟩⟩⟩⟩
    · simp [h12, h13, h14]
    · simp [h23, h24]
    · simp [h34]
  have hα₁ : α₁ ^ (d + 1) = 1 := hpowM hα₁0
  have hα₂ : α₂ ^ (d + 1) = 1 := hpowM hα₂0
  have hα₃ : α₃ ^ (d + 1) = 1 := hpowM hα₃0
  have hα₄ : α₄ ^ (d + 1) = 1 := hpowM hα₄0
  let π₁ := monomialInvolutionPerm hm hd_sq hα₁
  let π₂ := monomialInvolutionPerm hm hd_sq hα₂
  let π₃ := monomialInvolutionPerm hm hd_sq hα₃
  let π₄ := monomialInvolutionPerm hm hd_sq hα₄
  have hAm := satisfiesPropertyAm_monomialInvolutionPerm hm hd_sq hα₁ hα₂ hα₃ hα₄
  have hπ₄ : ∀ y, π₄ y = π₁ y + π₂ y + π₃ y := fun y ↦ by
    simp only [π₁, π₂, π₃, π₄, monomialInvolutionPerm_apply]; ring
  let f₁ : E × E → ZMod 2 := fun q ↦ Algebra.trace (ZMod 2) E (q.1 * (α₁ * q.2 ^ d))
  let f₂ : E × E → ZMod 2 := fun q ↦ Algebra.trace (ZMod 2) E (q.1 * (α₂ * q.2 ^ d))
  let f₃ : E × E → ZMod 2 := fun q ↦ Algebra.trace (ZMod 2) E (q.1 * (α₃ * q.2 ^ d))
  have hb_add : ∀ {β₁ β₂ : E}, β₁ ≠ β₂ →
      IsBivariateBent (fun q : E × E ↦
        Algebra.trace (ZMod 2) E (q.1 * (β₁ * q.2 ^ d)) +
          Algebra.trace (ZMod 2) E (q.1 * (β₂ * q.2 ^ d))) := by
    intro β₁ β₂ hne
    have hsum_ne : β₁ + β₂ ≠ 0 := fun h0 ↦ hne (CharTwo.add_eq_zero.mp h0)
    have hrew : (fun q : E × E ↦
        Algebra.trace (ZMod 2) E (q.1 * (β₁ * q.2 ^ d)) +
          Algebra.trace (ZMod 2) E (q.1 * (β₂ * q.2 ^ d))) =
        fun q ↦
          Algebra.trace (ZMod 2) E (q.1 * monomialInvolutionPerm hm hd_sq (hpowM hsum_ne) q.2) +
            (0 : E → ZMod 2) q.2 := by
      funext q; simp only [monomialInvolutionPerm_apply, Pi.zero_apply, add_zero, ← map_add]
      congr 1; ring
    rw [hrew]
    exact isBivariateBent_maioranaMcFarland (monomialInvolutionPerm hm hd_sq (hpowM hsum_ne)) 0
  have hb1 : IsBivariateBent f₁ := by
    have heq : f₁ = fun q ↦ Algebra.trace (ZMod 2) E (q.1 * π₁ q.2) + (0 : E → ZMod 2) q.2 := by
      funext q; simp [f₁, π₁, monomialInvolutionPerm_apply]
    rw [heq]; exact isBivariateBent_maioranaMcFarland π₁ 0
  have hb2 : IsBivariateBent f₂ := by
    have heq : f₂ = fun q ↦ Algebra.trace (ZMod 2) E (q.1 * π₂ q.2) + (0 : E → ZMod 2) q.2 := by
      funext q; simp [f₂, π₂, monomialInvolutionPerm_apply]
    rw [heq]; exact isBivariateBent_maioranaMcFarland π₂ 0
  have hb12 : IsBivariateBent (f₂ + f₁) := hb_add h12.symm
  have hb13 : IsBivariateBent (f₃ + f₁) := hb_add h13.symm
  have hb23 : IsBivariateBent (f₃ + f₂) := hb_add h23.symm
  have hgb_std : IsBivariateGbent (genBoolBitsEquiv ![f₂ + f₁, f₃ + f₁, f₁]) := by
    have h := isBivariateGbent_of_satisfiesPropertyAm hAm hπ₄ 0 0 0 0
      (fun _ ↦ by simp) (fun _ ↦ by simp)
    dsimp only at h
    have hf1 : (fun q ↦ Algebra.trace (ZMod 2) E (q.1 * π₁ q.2) + (0 : E → ZMod 2) q.2) = f₁ := by
      funext q; simp [f₁, π₁, monomialInvolutionPerm_apply]
    have hf2 : (fun q ↦ Algebra.trace (ZMod 2) E (q.1 * π₂ q.2) + (0 : E → ZMod 2) q.2) = f₂ := by
      funext q; simp [f₂, π₂, monomialInvolutionPerm_apply]
    have hf3 : (fun q ↦ Algebra.trace (ZMod 2) E (q.1 * π₃ q.2) + (0 : E → ZMod 2) q.2) = f₃ := by
      funext q; simp [f₃, π₃, monomialInvolutionPerm_apply]
    rwa [hf1, hf2, hf3] at h
  have hz8_std : IsBivariateZ2kBent (genBoolBitsEquiv ![f₂ + f₁, f₃ + f₁, f₁]) :=
    isBivariateZ2kBent_three_bits (f₂ + f₁) (f₃ + f₁) f₁ hgb_std hb12 hb13 (by
      have h : (f₂ + f₁) + (f₃ + f₁) = f₃ + f₂ := funext fun q ↦ by
        simp only [Pi.add_apply]; rw [add_assoc, add_left_comm (f₁ q), CharTwo.add_self_eq_zero,
          add_zero, add_comm]
      rw [h]; exact hb23)
  have hgb_lit : IsBivariateGbent (genBoolBitsEquiv ![f₁, f₂ + f₁, f₃ + f₁]) := by
    have h13_ne : α₃ + α₁ ≠ 0 := fun h0 ↦ h13 (CharTwo.add_eq_zero.mp h0).symm
    have h23_ne : α₃ + α₂ ≠ 0 := fun h0 ↦ h23 (CharTwo.add_eq_zero.mp h0).symm
    have hsum_eq : (α₃ + α₁) + α₃ + (α₃ + α₂) = α₄ := by
      dsimp only [α₄]
      rw [add_assoc (α₃ + α₁) α₃ (α₃ + α₂), ← add_assoc α₃ α₃ α₂,
        CharTwo.add_self_eq_zero, zero_add]; ring
    let σ₁ := monomialInvolutionPerm hm hd_sq (hpowM h13_ne)
    let σ₂ := monomialInvolutionPerm hm hd_sq hα₃
    let σ₃ := monomialInvolutionPerm hm hd_sq (hpowM h23_ne)
    let σ₄ := monomialInvolutionPerm hm hd_sq (by rw [hsum_eq]; exact hα₄ :
      ((α₃ + α₁) + α₃ + (α₃ + α₂)) ^ (d + 1) = 1)
    have hAm' := satisfiesPropertyAm_monomialInvolutionPerm hm hd_sq
      (hpowM h13_ne) hα₃ (hpowM h23_ne) (by rw [hsum_eq]; exact hα₄)
    have hσ₄ : ∀ y, σ₄ y = σ₁ y + σ₂ y + σ₃ y := fun y ↦ by
      simp only [σ₁, σ₂, σ₃, σ₄, monomialInvolutionPerm_apply]; ring
    have hmain := isBivariateGbent_of_satisfiesPropertyAm hAm' hσ₄ 0 0 0 0
      (fun _ ↦ by simp) (fun _ ↦ by simp)
    dsimp only at hmain
    have h_a0 : (fun q : E × E ↦
        Algebra.trace (ZMod 2) E (q.1 * σ₂ q.2) + (0 : E → ZMod 2) q.2) +
        (fun q : E × E ↦
          Algebra.trace (ZMod 2) E (q.1 * σ₁ q.2) + (0 : E → ZMod 2) q.2) = f₁ := by
      funext q
      simp only [σ₁, σ₂, monomialInvolutionPerm_apply, Pi.add_apply, Pi.zero_apply, add_zero, f₁]
      rw [← map_add]; congr 1
      linear_combination q.1 * q.2 ^ d * α₃ * h2
    have h_a1 : (fun q : E × E ↦
        Algebra.trace (ZMod 2) E (q.1 * σ₃ q.2) + (0 : E → ZMod 2) q.2) +
        (fun q : E × E ↦
          Algebra.trace (ZMod 2) E (q.1 * σ₁ q.2) + (0 : E → ZMod 2) q.2) = f₂ + f₁ := by
      funext q
      simp only [σ₁, σ₃, monomialInvolutionPerm_apply, Pi.add_apply, Pi.zero_apply, add_zero, f₁,
        f₂]
      rw [← map_add, ← map_add]; congr 1
      linear_combination q.1 * q.2 ^ d * α₃ * h2
    have h_a2 : (fun q : E × E ↦
        Algebra.trace (ZMod 2) E (q.1 * σ₁ q.2) + (0 : E → ZMod 2) q.2) = f₃ + f₁ := by
      funext q
      simp only [σ₁, monomialInvolutionPerm_apply, Pi.zero_apply, add_zero, f₁, f₃, Pi.add_apply]
      rw [← map_add]; congr 1; ring
    dsimp only [σ₁, σ₂, σ₃] at h_a0 h_a1 h_a2
    rwa [h_a0, h_a1, h_a2] at hmain
  have hz8_lit : IsBivariateZ2kBent (genBoolBitsEquiv ![f₁, f₂ + f₁, f₃ + f₁]) :=
    isBivariateZ2kBent_three_bits f₁ (f₂ + f₁) (f₃ + f₁) hgb_lit hb1 hb12 (by
      have h : f₁ + (f₂ + f₁) = f₂ := funext fun q ↦ by
        simp only [Pi.add_apply, add_comm (f₂ q), ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
      rw [h]; exact hb2)
  exact ⟨hα₁0, hα₂0, hα₃0, hα₄0, hpair, hgb_std, hz8_std, hgb_lit, hz8_lit⟩

/-- **Erratum 3b (`Construction \label{con: hi trivial}`, line 1095, `m = 2`)**: for every
primitive element `a` of `𝔽₄ = GaloisField 2 2` (`d = 2^2 - 2 = 2`), `1 + a + a^2 = 0`, so
`α₄ = 0`, `π₄ = 0` is not bijective, and the constructed function is not gbent. -/
theorem not_construction_hi_trivial_finrank_two :
    ∀ a : (GaloisField 2 2)ˣ, Subgroup.zpowers a = ⊤ →
      let E := GaloisField 2 2
      let d := 2 ^ Module.finrank (ZMod 2) E - 2
      let α₁ : E := 1
      let α₂ : E := (a : E)
      let α₃ : E := (a : E) ^ d
      let α₄ : E := α₁ + α₂ + α₃
      let f₁ : E × E → ZMod 2 := fun q ↦ Algebra.trace (ZMod 2) E (q.1 * (α₁ * q.2 ^ d))
      let f₂ : E × E → ZMod 2 := fun q ↦ Algebra.trace (ZMod 2) E (q.1 * (α₂ * q.2 ^ d))
      let f₃ : E × E → ZMod 2 := fun q ↦ Algebra.trace (ZMod 2) E (q.1 * (α₃ * q.2 ^ d))
      d = 2 ∧ α₄ = 0 ∧ ¬ Function.Bijective (fun y : E ↦ α₄ * y ^ d) ∧
        ¬ IsBivariateGbent (genBoolBitsEquiv ![f₂ + f₁, f₃ + f₁, f₁]) := by
  intro a ha
  classical
  let _ := Fintype.ofFinite (GaloisField 2 2)
  have : CharP (GaloisField 2 2) 2 := charP_two_e41
  have hm : Module.finrank (ZMod 2) (GaloisField 2 2) = 2 :=
    GaloisField.finrank 2 (by decide)
  have hd : 2 ^ Module.finrank (ZMod 2) (GaloisField 2 2) - 2 = 2 := by rw [hm]; norm_num
  have hcard : Fintype.card (GaloisField 2 2) = 4 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 2 (by decide)]
    norm_num
  have hord : orderOf a = 3 := by
    rw [← Nat.card_zpowers a, ha, Subgroup.card_top, Nat.card_eq_fintype_card,
      Fintype.card_units, hcard]
  have ha3 : (a : GaloisField 2 2) ^ 3 = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← hord, pow_orderOf_eq_one, Units.val_one]
  have ha_ne1 : (a : GaloisField 2 2) ≠ 1 := fun h1 ↦ by
    have : a = 1 := Units.ext h1
    rw [this, orderOf_one] at hord; omega
  have hfac :
      ((a : GaloisField 2 2) - 1) * (1 + (a : GaloisField 2 2) + (a : GaloisField 2 2) ^ 2) =
        0 := by
    calc ((a : GaloisField 2 2) - 1) * (1 + (a : GaloisField 2 2) + (a : GaloisField 2 2) ^ 2) =
        (a : GaloisField 2 2) ^ 3 - 1 := by ring
      _ = 0 := by rw [ha3, sub_self]
  have hα4 : (1 : GaloisField 2 2) + (a : GaloisField 2 2) + (a : GaloisField 2 2) ^ 2 = 0 :=
    (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr ha_ne1)
  refine ⟨hd, by simp [hd, hα4], ?_, ?_⟩
  · intro hbij
    exact zero_ne_one (hbij.injective (by simp [hd, hα4]))
  · intro hgb
    have hbent := ((isBivariateGbent_iff_dual_add (by decide : 1 ≤ 3) _).mp hgb).1
    simp only [hd] at hbent
    let f₁ : GaloisField 2 2 × GaloisField 2 2 → ZMod 2 :=
      fun q ↦ Algebra.trace (ZMod 2) (GaloisField 2 2) (q.1 * (1 * q.2 ^ 2))
    let f₂ : GaloisField 2 2 × GaloisField 2 2 → ZMod 2 :=
      fun q ↦ Algebra.trace (ZMod 2) (GaloisField 2 2) (q.1 * ((a : GaloisField 2 2) * q.2 ^ 2))
    let f₃ : GaloisField 2 2 × GaloisField 2 2 → ZMod 2 :=
      fun q ↦ Algebra.trace (ZMod 2) (GaloisField 2 2)
        (q.1 * ((a : GaloisField 2 2) ^ 2 * q.2 ^ 2))
    have h0mem : (0 : GaloisField 2 2 × GaloisField 2 2 → ZMod 2) ∈
        bitAffineSpace ![f₂ + f₁, f₃ + f₁, f₁] := by
      rw [bitAffineSpace_three_eq]
      refine ⟨1, 1, funext fun q ↦ ?_⟩
      simp only [f₁, f₂, f₃, Pi.add_apply, one_mul, Pi.zero_apply]
      have hz : q.1 * q.2 ^ 2 + q.1 * ((a : GaloisField 2 2) * q.2 ^ 2) +
          q.1 * ((a : GaloisField 2 2) ^ 2 * q.2 ^ 2) = 0 := by
        linear_combination q.1 * q.2 ^ 2 * hα4
      have hz2 : ∀ x y z : ZMod 2, x + (y + x) + (z + x) = x + y + z := by decide
      symm
      rw [hz2, ← map_add, ← map_add, hz, map_zero]
    have hb0 := (isBivariateBent_iff.mp (hbent 0 h0mem)) 0
    have hnat : Nat.card (GaloisField 2 2) = 4 := by
      rw [GaloisField.card 2 2 (by decide)]
      norm_num
    have hw0 : bivariateWalsh (0 : GaloisField 2 2 × GaloisField 2 2 → ZMod 2) 0 =
        (16 : ℂ) := by
      rw [bivariateWalsh_eq_sum]
      have hterm : ∀ x : GaloisField 2 2 × GaloisField 2 2,
          (-1 : ℂ) ^ ((0 : GaloisField 2 2 × GaloisField 2 2 → ZMod 2) x +
            Algebra.trace (ZMod 2) (GaloisField 2 2)
              ((0 : GaloisField 2 2 × GaloisField 2 2).1 * x.1 +
                (0 : GaloisField 2 2 × GaloisField 2 2).2 * x.2)).val = 1 := fun x ↦ by
        simp
      simp_rw [hterm, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ]
      rw [← Nat.card_eq_fintype_card, Nat.card_prod, hnat]
      norm_num
    rw [hw0, hm] at hb0
    norm_num at hb0

/-- **Erratum 3b (`Construction \label{con: hi trivial}`, line 1095, `m = 1`)**: over
`𝔽₂ = GaloisField 2 1`, `α₁ = α₂ = α₃ = α₄ = 1` coincide and the constructed function is not
gbent. -/
theorem not_construction_hi_trivial_finrank_one :
    ∀ a : (GaloisField 2 1)ˣ,
      let E := GaloisField 2 1
      let d := 2 ^ Module.finrank (ZMod 2) E - 2
      let α₁ : E := 1
      let α₂ : E := (a : E)
      let α₃ : E := (a : E) ^ d
      let f₁ : E × E → ZMod 2 := fun q ↦ Algebra.trace (ZMod 2) E (q.1 * (α₁ * q.2 ^ d))
      let f₂ : E × E → ZMod 2 := fun q ↦ Algebra.trace (ZMod 2) E (q.1 * (α₂ * q.2 ^ d))
      let f₃ : E × E → ZMod 2 := fun q ↦ Algebra.trace (ZMod 2) E (q.1 * (α₃ * q.2 ^ d))
      α₁ = α₂ ∧ ¬ IsBivariateGbent (genBoolBitsEquiv ![f₂ + f₁, f₃ + f₁, f₁]) := by
  intro a
  classical
  let _ := Fintype.ofFinite (GaloisField 2 1)
  have : CharP (GaloisField 2 1) 2 := charP_two_e41
  have hm : Module.finrank (ZMod 2) (GaloisField 2 1) = 1 :=
    GaloisField.finrank 2 (by decide)
  have hd0 : 2 ^ Module.finrank (ZMod 2) (GaloisField 2 1) - 2 = 0 := by rw [hm]; norm_num
  have hcard : Fintype.card (GaloisField 2 1) = 2 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 1 (by decide)]
    norm_num
  have ha1 : (a : GaloisField 2 1) = 1 := by
    have hpow := FiniteField.pow_card_sub_one_eq_one (a : GaloisField 2 1) a.ne_zero
    rw [hcard] at hpow; simpa using hpow
  refine ⟨ha1.symm, fun hgb ↦ ?_⟩
  have hbent := ((isBivariateGbent_iff_dual_add (by decide : 1 ≤ 3) _).mp hgb).1
  simp only [hd0, ha1, mul_one, pow_zero] at hbent
  let g : GaloisField 2 1 × GaloisField 2 1 → ZMod 2 :=
    fun q ↦ Algebra.trace (ZMod 2) (GaloisField 2 1) q.1
  have hgmem : g ∈ bitAffineSpace ![g + g, g + g, g] := by
    rw [bitAffineSpace_three_eq]
    refine ⟨0, 0, funext fun q ↦ ?_⟩
    simp only [g, zero_mul, add_zero]
  have hb0 := (isBivariateBent_iff.mp (hbent g hgmem)) (1, 0)
  have hw0 : bivariateWalsh g (1, 0) = (4 : ℂ) := by
    rw [bivariateWalsh_eq_sum]
    have hterm : ∀ x : GaloisField 2 1 × GaloisField 2 1,
        (-1 : ℂ) ^ (g x + Algebra.trace (ZMod 2) (GaloisField 2 1)
          ((1 : GaloisField 2 1) * x.1 + 0 * x.2)).val = 1 := fun x ↦ by
      simp only [g, one_mul, zero_mul, add_zero, CharTwo.add_self_eq_zero, ZMod.val_zero, pow_zero]
    simp only [hterm, Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, Fintype.card_prod,
      hcard]
    norm_num
  rw [hw0, hm] at hb0
  norm_num at hb0

end Papers.arxiv_2402_05677
