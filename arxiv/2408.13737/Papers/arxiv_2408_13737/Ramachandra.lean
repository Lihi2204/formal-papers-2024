module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tapas Chatterjee, Sonika Dhillon, "Special
   values of derivatives of certain $L$-functions", arXiv:2408.13737,
   https://arxiv.org/abs/2408.13737. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.IsPrimePow
public import Mathlib.Data.Nat.ModEq
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import Papers.arxiv_2408_13737.Defs

import PaperLib.NumberTheory.Cyclotomic.SineProduct
import Mathlib.Data.Nat.Totient
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.ZMod.UnitsCyclic

/-!
# Ramachandra's Theorem, the `q = 155` Example, and Infinite Vanishing Families

This module formalizes Ramachandra's cyclotomic-unit dependence theorem, the `q = 155` example,
and the resulting infinite family of non-constant vanishing `L`-function derivatives from Section 1
of Chatterjee and Dhillon (`arXiv:2408.13737`). All declarations lie inside
`namespace Papers.arxiv_2408_13737` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `not_isCyclic_units_zmod_of_two_odd_primes`, `not_isPrimitiveRootMod_of_two_odd_primes`,
  `not_isCyclic_units_zmod_155`, `not_isPrimitiveRootMod_155`: non-existence of integer primitive
  roots modulo integers with at least two distinct odd prime divisors (and `q = 155`).
- `ramachandra_thm`, `ramachandra_thm_primitiveRoot`: multiplicative dependence of cyclotomic
  units `(1 - ζ^s)/(1 - ζ)` for `1 < s < q/2`, `gcd(s, q) = 1`.
- `orderOf_five_mod_31`, `not_satisfiesPeiFengProp3_155`, `chi0Mod5`, `chi155`,
  `card_quotient_units_155`, `chi155_quotientHom`, `deriv_LFunction_zero_chi155`,
  `sum_chi155_openHalfCoprimeSet`: explicit character and order calculations at `q = 155`.
- `eq_8eq11`, `eq_8eq11_155`, `eq_8eq13_155`, `eq_8eq12_155`, `eq_8eq12_155_cpow`,
  `eq_8eq10_155`, `eq_8eq10_155_cpow`: cyclotomic sine product, log-sine linear relation, and
  norm-one unit-product identities in integer-exponent and complex-power forms.
- `exists_infinitely_many_non_const_deriv_LFunction_zero_155`: infinite family of non-constant
  even Dirichlet-type algebraic-valued functions modulo `155` with `L'(0, f k) = 0`.

## Source correspondence

- **Remark 1.6 (`main.tex:279-341`)**: overview of non-prime-power moduli outside the Pei–Feng
  conditions and construction of vanishing non-constant functions at `q = 155`.
- **Theorem 1.7 (`\label{RAMA1}`, `main.tex:283-291`)**: Ramachandra's cyclotomic-unit dependence
  criterion, formalized via primitive `q`-th roots of unity in `ramachandra_thm` and
  `ramachandra_thm_primitiveRoot`.
- **`q = 155` example (`main.tex:295-340`)**: `orderOf_five_mod_31`, `chi0Mod5`, `chi155`,
  `card_quotient_units_155`, `sum_chi155_openHalfCoprimeSet`, `deriv_LFunction_zero_chi155`, and
  `exists_infinitely_many_non_const_deriv_LFunction_zero_155`.
- **Identities `\eqref{8eq10}`–`\eqref{8eq13}` (`main.tex:308-329`) and `\eqref{8eq11}`
  (`main.tex:312-315`)**: `eq_8eq10_155`, `eq_8eq10_155_cpow`, `eq_8eq11`, `eq_8eq11_155`,
  `eq_8eq12_155`, `eq_8eq12_155_cpow`, and `eq_8eq13_155`.

## Formalization Notes

- **Non-existence of integer primitive roots modulo `q` (Theorem 1.7,
  `main.tex:290`)**: the statement writes `"where a is any primitive root modulo q"`, whereas
  `(ZMod q)ˣ` is never cyclic when `q` has at least two distinct odd prime divisors
  (`not_isCyclic_units_zmod_of_two_odd_primes`, `not_isPrimitiveRootMod_of_two_odd_primes`,
  `not_isPrimitiveRootMod_155`). At `main.tex:307`, the text switches to a primitive `q`-th root
  of unity `ζ_q ∈ ℂ`, which is the mathematically valid formulation formalized here.
-/

public section

namespace Papers.arxiv_2408_13737

/-! ### 1. Non-Existence of Integer Primitive Roots Modulo `q` -/

/-- When `q > 1` has at least two distinct odd prime divisors, the unit group `(ZMod q)ˣ` is not
cyclic, so no integer primitive root modulo `q` exists. -/
theorem not_isCyclic_units_zmod_of_two_odd_primes {q p₁ p₂ : ℕ} (hq : 1 < q)
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hp₁2 : p₁ ≠ 2) (hp₂2 : p₂ ≠ 2) (hneq : p₁ ≠ p₂)
    (hd₁ : p₁ ∣ q) (hd₂ : p₂ ∣ q) : ¬ IsCyclic (ZMod q)ˣ := by
  intro hcyc; rw [ZMod.isCyclic_units_iff] at hcyc
  rcases hcyc with rfl | rfl | rfl | rfl | ⟨p, m, hp, _, _, hq_eq⟩
  · omega
  · omega
  · have := Nat.le_of_dvd (by decide) hd₁; have := hp₁.two_le; omega
  · exact hp₁2 ((Nat.prime_dvd_prime_iff_eq hp₁ Nat.prime_two).mp
      (hp₁.dvd_of_dvd_pow (show p₁ ∣ 2 ^ 2 by simpa using hd₁)))
  · have hdvd : ∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ q → r = p := fun r hr hr2 hrq ↦ by
      have hrpow : r ∣ p ^ m := hq_eq.elim (fun h ↦ h ▸ hrq) fun h ↦
        (hr.dvd_mul.mp (h ▸ hrq)).resolve_left fun h2 ↦
          hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h2)
      exact (Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow hrpow)
    exact hneq ((hdvd p₁ hp₁ hp₁2 hd₁).trans (hdvd p₂ hp₂ hp₂2 hd₂).symm)

/-- When `q > 1` has at least two distinct odd prime divisors, no integer `a` is a primitive root
modulo `q`. -/
theorem not_isPrimitiveRootMod_of_two_odd_primes {q p₁ p₂ : ℕ} (hq : 1 < q)
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hp₁2 : p₁ ≠ 2) (hp₂2 : p₂ ≠ 2) (hneq : p₁ ≠ p₂)
    (hd₁ : p₁ ∣ q) (hd₂ : p₂ ∣ q) (a : ℕ) : ¬ IsPrimitiveRootMod a q := by
  have : NeZero q := ⟨by omega⟩; rw [isPrimitiveRootMod_iff]; rintro ⟨hcop, hord⟩
  have hcard : Nat.card (ZMod q)ˣ = q.totient := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  exact not_isCyclic_units_zmod_of_two_odd_primes hq hp₁ hp₂ hp₁2 hp₂2 hneq hd₁ hd₂
    (isCyclic_of_orderOf_eq_card (ZMod.unitOfCoprime a hcop) (hord.trans hcard.symm))

/-- Specialization to `q = 155`: `(ZMod 155)ˣ` is not cyclic. -/
theorem not_isCyclic_units_zmod_155 : ¬ IsCyclic (ZMod 155)ˣ :=
  not_isCyclic_units_zmod_of_two_odd_primes (p₁ := 5) (p₂ := 31) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Specialization to `q = 155`: no natural number is a primitive root modulo `155`. -/
theorem not_isPrimitiveRootMod_155 (a : ℕ) : ¬ IsPrimitiveRootMod a 155 :=
  not_isPrimitiveRootMod_of_two_odd_primes (p₁ := 5) (p₂ := 31) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) a

/-! ### 2. Multiplicative Dependence of Cyclotomic Units (Ramachandra's Theorem) -/

private lemma coprime_sub_iff {q a : ℕ} (ha : a ≤ q) : (q - a).Coprime q ↔ a.Coprime q := by
  have h : (((q - a : ℕ) : ZMod q)) = -(a : ZMod q) := eq_neg_of_add_eq_zero_left <| by
    rw [← Nat.cast_add, Nat.sub_add_cancel ha, ZMod.natCast_self]
  rw [← ZMod.isUnit_iff_coprime, h, IsUnit.neg_iff, ZMod.isUnit_iff_coprime]

private lemma sum_halfCoprimeSet_eq_zero_of_even_ne_one {q : ℕ} [NeZero q] (hq : 3 ≤ q)
    {ψ : DirichletCharacter ℂ q} (hψ1 : ψ ≠ 1) (hψeven : ψ.Even) :
    ∑ s ∈ halfCoprimeSet q, ψ s = 0 := by
  have hsum0 := MulChar.sum_eq_zero_of_ne_one hψ1
  have hrange : ∑ x : ZMod q, ψ x = ∑ a ∈ Finset.range q, ψ a :=
    (Finset.sum_nbij' (Nat.cast : ℕ → ZMod q) ZMod.val (fun _ _ ↦ Finset.mem_univ _)
      (fun x _ ↦ Finset.mem_range.mpr (ZMod.val_lt x))
      (fun _ ha ↦ ZMod.val_natCast_of_lt (Finset.mem_range.mp ha))
      (fun x _ ↦ ZMod.natCast_zmod_val x) fun _ _ ↦ rfl).symm
  have hsub : (Finset.Ioo 0 q).filter (Nat.Coprime · q) ⊆ Finset.range q := fun _ h ↦
    Finset.mem_range.mpr (Finset.mem_Ioo.mp (Finset.mem_filter.mp h).1).2
  have hfilt : ∑ a ∈ Finset.range q, ψ a =
      ∑ a ∈ (Finset.Ioo 0 q).filter (Nat.Coprime · q), ψ a := by
    refine (Finset.sum_subset hsub fun a ha hna ↦ ?_).symm
    rw [Finset.mem_range] at ha; rw [Finset.mem_filter, Finset.mem_Ioo, not_and] at hna
    rcases Nat.eq_zero_or_pos a with rfl | ha0
    · simpa using ψ.map_zero' (by omega)
    · exact ψ.map_nonunit (mt (ZMod.isUnit_iff_coprime a q).mp fun hc ↦ hna ⟨ha0, ha⟩ hc)
  have hunion : (Finset.Ioo 0 q).filter (Nat.Coprime · q) =
      halfCoprimeSet q ∪ (halfCoprimeSet q).image (fun a ↦ q - a) := by
    ext x; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_Ioo,
      mem_halfCoprimeSet]
    refine ⟨fun ⟨⟨hx0, hxq⟩, hcop⟩ ↦ ?_, fun h ↦ ?_⟩
    · by_cases hxle : x ≤ q / 2
      · exact Or.inl ⟨hx0, hxle, hcop⟩
      · exact Or.inr ⟨q - x, ⟨by omega, by omega, (coprime_sub_iff hxq.le).mpr hcop⟩, by omega⟩
    · rcases h with ⟨hx1, hx2, hcop⟩ | ⟨a, ⟨ha1, ha2, hcop⟩, rfl⟩
      · exact ⟨⟨hx1, by omega⟩, hcop⟩
      · exact ⟨⟨by omega, by omega⟩, (coprime_sub_iff (by omega)).mpr hcop⟩
  have hdisj : Disjoint (halfCoprimeSet q) ((halfCoprimeSet q).image (fun a ↦ q - a)) := by
    rw [Finset.disjoint_left]; intro x hx him
    rcases Finset.mem_image.mp him with ⟨a, ha, hxa⟩; rw [mem_halfCoprimeSet] at hx ha
    by_cases hxa_eq : x = a
    · have : a = 1 := Nat.eq_one_of_dvd_coprimes ha.2.2 dvd_rfl ⟨2, by omega⟩; omega
    · omega
  rw [hrange, hfilt, hunion, Finset.sum_union hdisj, Finset.sum_image fun a ha b hb hab ↦ by
    rw [Finset.mem_coe, mem_halfCoprimeSet] at ha hb; omega] at hsum0
  have him : ∑ a ∈ halfCoprimeSet q, ψ ((q - a : ℕ)) = ∑ a ∈ halfCoprimeSet q, ψ a :=
    Finset.sum_congr rfl fun a ha ↦ by
      rw [mem_halfCoprimeSet] at ha
      rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub, hψeven.eval_neg]
  rw [him, ← two_mul] at hsum0; exact (mul_eq_zero.mp hsum0).resolve_left two_ne_zero

private lemma insert_one_openHalfCoprimeSet {q : ℕ} (hq : 3 ≤ q) :
    insert 1 (openHalfCoprimeSet q) = halfCoprimeSet q := by
  rw [halfCoprimeSet_eq_Ico hq, openHalfCoprimeSet_def]; ext a
  simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_Ioo, Finset.mem_Ico]
  refine ⟨fun h ↦ ?_, fun ⟨⟨ha1, _⟩, h⟩ ↦ ?_⟩
  · rcases h with rfl | ⟨⟨_, _⟩, h⟩
    · exact ⟨⟨le_rfl, by omega⟩, Nat.coprime_one_left q⟩
    · exact ⟨⟨by omega, by omega⟩, h⟩
  · rcases eq_or_lt_of_le ha1 with rfl | _
    · exact Or.inl rfl
    · exact Or.inr ⟨⟨by omega, by omega⟩, h⟩

private lemma one_not_mem_openHalfCoprimeSet (q : ℕ) : 1 ∉ openHalfCoprimeSet q := by
  rw [mem_openHalfCoprimeSet]; omega

private lemma lt_of_mem_openHalf {q s : ℕ} (hs : s ∈ openHalfCoprimeSet q) :
    1 < s ∧ s < q := by
  have h := mem_openHalfCoprimeSet.mp hs
  have := natCast_lt_half_iff.mp h.2.1; exact ⟨h.1, by omega⟩

private lemma orderOf_dirichletChar_ge_two {p₁ : ℕ} (hp₁ : p₁.Prime)
    {χ : DirichletCharacter ℂ p₁} (hχ1 : χ ≠ 1) : 2 ≤ orderOf χ := by
  have : NeZero p₁ := ⟨hp₁.ne_zero⟩
  have hpow : χ ^ p₁.totient = 1 := by
    ext u
    have hu : u ^ p₁.totient = 1 := by
      rw [← ZMod.card_units_eq_totient p₁]; exact pow_card_eq_one
    rw [MulChar.pow_apply' χ (Nat.totient_pos.mpr hp₁.pos).ne', ← map_pow,
      ← Units.val_pow_eq_pow_val, hu, Units.val_one, χ.map_one, MulChar.one_apply u.isUnit]
  have hpos := orderOf_pos_iff.mpr
    (isOfFinOrder_iff_pow_eq_one.mpr ⟨p₁.totient, Nat.totient_pos.mpr hp₁.pos, hpow⟩)
  have hne1 : orderOf χ ≠ 1 := fun h ↦ hχ1 (orderOf_eq_one_iff.mp h)
  omega

private lemma exists_mem_openHalfCoprimeSet_char_ne_one {q p₁ : ℕ} [NeZero q] (hq : 3 ≤ q)
    (hd₁ : p₁ ∣ q) {χ : DirichletCharacter ℂ p₁} (hχ1 : χ ≠ 1) (hχeven : χ.Even) :
    ∃ a₀ ∈ openHalfCoprimeSet q, χ a₀ ≠ 1 := by
  obtain ⟨u, hu⟩ : ∃ u : (ZMod p₁)ˣ, χ u ≠ 1 := by
    by_contra h; push Not at h
    exact hχ1 <| MulChar.ext fun u ↦ (h u).trans (MulChar.one_apply u.isUnit).symm
  obtain ⟨v, hv⟩ := ZMod.unitsMap_surjective hd₁ u
  let n := (v : ZMod q).val
  have hn_cast : (n : ZMod q) = v := ZMod.natCast_zmod_val _
  have hn_cop : n.Coprime q := (ZMod.isUnit_iff_coprime n q).mp (hn_cast ▸ v.isUnit)
  have hn_lt : n < q := ZMod.val_lt _
  have hn_pos : 1 ≤ n :=
    Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, Nat.coprime_zero_left] at hn_cop; omega
  have hn_mod : (n : ZMod p₁) = u := by
    have hval := ZMod.unitsMap_val hd₁ v; rw [hv] at hval
    rw [← hn_cast, ZMod.cast_natCast hd₁] at hval
    exact hval.symm
  let a₀ := if n ≤ q / 2 then n else q - n
  have ha_half : a₀ ∈ halfCoprimeSet q := by
    dsimp only [a₀]; split_ifs with hnle
    · exact mem_halfCoprimeSet.mpr ⟨hn_pos, hnle, hn_cop⟩
    · exact mem_halfCoprimeSet.mpr ⟨by omega, by omega, (coprime_sub_iff hn_lt.le).mpr hn_cop⟩
  have ha_mod : χ a₀ = χ u := by
    dsimp only [a₀]; split_ifs
    · rw [hn_mod]
    · rw [Nat.cast_sub hn_lt.le, (ZMod.natCast_eq_zero_iff q p₁).mpr hd₁, zero_sub,
        hn_mod, hχeven.eval_neg]
  have ha_ne1 : a₀ ≠ 1 := fun h1 ↦ hu <| by
    rw [h1, Nat.cast_one, χ.map_one] at ha_mod; exact ha_mod.symm
  rw [← insert_one_openHalfCoprimeSet hq, Finset.mem_insert] at ha_half
  exact ⟨a₀, ha_half.resolve_left ha_ne1, by rwa [ha_mod]⟩

private lemma star_cyclotomicUnitRatio {q s : ℕ} (hq : 1 < q) :
    let ζ₀ := Complex.exp (2 * Real.pi * Complex.I / q)
    star (cyclotomicUnitRatio q s) = ζ₀ ^ (1 - (s : ℤ)) * cyclotomicUnitRatio q s := by
  intro ζ₀; have hζ₀_ne : ζ₀ ≠ 0 := Complex.exp_ne_zero _
  have hnorm : ‖ζ₀‖ = 1 := by
    rw [show ζ₀ = Complex.exp (((2 * Real.pi / q : ℝ) : ℂ) * Complex.I) by
      dsimp only [ζ₀]; congr 1; push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hstar_eq : star ζ₀ = ζ₀⁻¹ :=
    eq_inv_of_mul_eq_one_right (by simpa [hnorm] using Complex.mul_conj' ζ₀)
  have h1_ne : (1 - ζ₀) ≠ 0 :=
    sub_ne_zero.mpr ((Complex.isPrimitiveRoot_exp q (by omega)).ne_one (by omega)).symm
  rw [cyclotomicUnitRatio_def]
  change star ((1 - ζ₀ ^ s) / (1 - ζ₀)) = ζ₀ ^ (1 - (s : ℤ)) * ((1 - ζ₀ ^ s) / (1 - ζ₀))
  rw [star_div₀]; simp_rw [star_sub, star_one, star_pow, hstar_eq, inv_pow]
  rw [show 1 - ζ₀⁻¹ = -(1 - ζ₀) / ζ₀ by field_simp [hζ₀_ne]; ring,
    show ζ₀ ^ (1 - (s : ℤ)) = ζ₀ / ζ₀ ^ s by rw [zpow_sub₀ hζ₀_ne, zpow_one, zpow_natCast]]
  field_simp [hζ₀_ne, pow_ne_zero s hζ₀_ne, h1_ne]; ring

private lemma norm_cyclotomicUnitRatio {q s : ℕ} (hq : 3 ≤ q) (hs : s ∈ openHalfCoprimeSet q) :
    ‖cyclotomicUnitRatio q s‖ =
      2 * Real.sin (s * Real.pi / q) / (2 * Real.sin (Real.pi / q)) ∧
      0 < ‖cyclotomicUnitRatio q s‖ := by
  have ⟨_, hsq⟩ := lt_of_mem_openHalf hs
  have heq : ‖cyclotomicUnitRatio q s‖ =
      2 * Real.sin (s * Real.pi / q) / (2 * Real.sin (Real.pi / q)) := by
    rw [cyclotomicUnitRatio_def, norm_div,
      show Complex.exp (2 * Real.pi * Complex.I / q) ^ s =
          Complex.exp (2 * Real.pi * Complex.I * s / q) by
        rw [← Complex.exp_nat_mul]; congr 1; ring,
      Complex.norm_one_sub_exp_two_pi_mul_I_div (by omega) (by omega) hsq,
      show (2 * (Real.pi : ℂ) * Complex.I / q : ℂ) =
        2 * Real.pi * Complex.I * ((1 : ℕ) : ℂ) / q by simp,
      Complex.norm_one_sub_exp_two_pi_mul_I_div (by omega) zero_lt_one (by omega)]
    simp only [Nat.cast_one, one_mul]
  exact ⟨heq, heq ▸ div_pos (Real.two_mul_sin_mul_pi_div_pos (by omega : 0 < s) hsq)
    (by simpa using Real.two_mul_sin_mul_pi_div_pos (q := q) zero_lt_one (by omega))⟩

private lemma prod_zpow_eq_one_of_sum_log {ι : Type*} (S : Finset ι) {f : ι → ℝ} {w : ι → ℤ}
    (hf : ∀ i ∈ S, 0 < f i) (hsum : ∑ i ∈ S, (w i : ℝ) * Real.log (f i) = 0) :
    ∏ i ∈ S, f i ^ w i = 1 := by
  have hexp := congr_arg Real.exp <| show ∑ i ∈ S, Real.log (f i ^ w i) = 0 by
    rw [← hsum]; exact Finset.sum_congr rfl fun i _ ↦ Real.log_zpow (f i) (w i)
  rw [Real.exp_zero, Real.exp_sum] at hexp
  rwa [Finset.prod_congr rfl fun i hi ↦ Real.exp_log (zpow_pos (hf i hi) _)] at hexp

private lemma exists_relation_cyclotomicUnitRatio {q p₁ p₂ : ℕ} (hq : 1 < q)
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hp₁2 : p₁ ≠ 2) (hp₂2 : p₂ ≠ 2) (hneq : p₁ ≠ p₂)
    (hd₁ : p₁ ∣ q) (hd₂ : p₂ ∣ q) (hmod : p₂ ≡ 1 [MOD p₁])
    {χ : DirichletCharacter ℂ p₁} (hχ1 : χ ≠ 1) (hχeven : χ.Even) :
    ∃ e : openHalfCoprimeSet q → ℤ,
      (∏ s : openHalfCoprimeSet q, cyclotomicUnitRatio q s.1 ^ e s = 1) ∧ ∃ s, e s ≠ 0 := by
  classical
  have : NeZero q := ⟨by omega⟩; have : NeZero p₁ := ⟨hp₁.ne_zero⟩
  have hp₁3 : 3 ≤ p₁ := by have := hp₁.two_le; omega
  have hp₂3 : 3 ≤ p₂ := by have := hp₂.two_le; omega
  have hmul_dvd := ((Nat.coprime_primes hp₁ hp₂).mpr hneq).mul_dvd_of_dvd_of_dvd hd₁ hd₂
  have hq3 : 3 ≤ q := le_trans (by nlinarith) (Nat.le_of_dvd (by omega) hmul_dvd)
  let d := orderOf χ; have hd2 : 2 ≤ d := orderOf_dirichletChar_ge_two hp₁ hχ1
  obtain ⟨a₀, ha₀_mem, ha₀_ne⟩ := exists_mem_openHalfCoprimeSet_char_ne_one hq3 hd₁ hχ1 hχeven
  let w : ℕ → ℤ := fun s ↦ (if χ s = χ a₀ then (d : ℤ) else 0) - 1
  have hw1 : w 1 = -1 := by
    have hne1 : χ (1 : ℕ) ≠ χ a₀ := by simpa [Nat.cast_one, χ.map_one] using ha₀_ne.symm
    dsimp only [w]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne1]
    norm_num
  have hpow_d : ∀ n : ℕ, n.Coprime q → (χ n) ^ d = 1 := fun n hn ↦ by
    rw [← MulChar.pow_apply' χ (by omega : d ≠ 0), pow_orderOf_eq_one χ,
      MulChar.one_apply ((ZMod.isUnit_iff_coprime n p₁).mpr (hn.coprime_dvd_right hd₁))]
  have ha₀_cop : a₀.Coprime q := (mem_openHalfCoprimeSet.mp ha₀_mem).2.2
  have hχa₀_ne0 : χ a₀ ≠ 0 := fun h0 ↦ by
    have hp0 := hpow_d a₀ ha₀_cop; rw [h0, zero_pow (by omega)] at hp0; exact zero_ne_one hp0
  have hw_char : ∀ s : ℕ, s.Coprime q →
      (w s : ℂ) = ∑ k ∈ Finset.Ico 1 d, ((χ a₀)⁻¹) ^ k * (χ ^ k) s := fun s hs ↦ by
    let z : ℂ := (χ a₀)⁻¹ * χ s
    have hzd : z ^ d = 1 := by
      dsimp only [z]; rw [mul_pow, inv_pow, hpow_d a₀ ha₀_cop, hpow_d s hs, inv_one, one_mul]
    have hsum_range : ∑ k ∈ Finset.range d, z ^ k = if χ s = χ a₀ then (d : ℂ) else 0 := by
      split_ifs with heq
      · simp [z, heq, inv_mul_cancel₀ hχa₀_ne0]
      · have hz_ne1 : z ≠ 1 := fun h1 ↦ heq <| by
          simpa [z, ← mul_assoc, mul_inv_cancel₀ hχa₀_ne0] using congr_arg (χ a₀ * ·) h1
        exact (mul_eq_zero.mp (by rw [geom_sum_mul, hzd, sub_self])).resolve_right
          (sub_ne_zero.mpr hz_ne1)
    have hsplit : ∑ k ∈ Finset.range d, z ^ k =
        1 + ∑ k ∈ Finset.Ico 1 d, ((χ a₀)⁻¹) ^ k * (χ ^ k) s := by
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < d), pow_zero]
      exact congrArg (1 + ·) <| Finset.sum_congr rfl fun k hk ↦ by
        rw [Finset.mem_Ico] at hk; dsimp only [z]; rw [mul_pow, MulChar.pow_apply' χ (by omega)]
    dsimp only [w]; push_cast; rw [← hsum_range, hsplit]; ring
  have hψ_props : ∀ k ∈ Finset.Ico 1 d,
      let ψ := DirichletCharacter.changeLevel hd₁ (χ ^ k)
      χ ^ k ≠ 1 ∧ (χ ^ k).Even ∧ ψ ≠ 1 ∧ ψ.Even ∧
        ∀ s ∈ halfCoprimeSet q, (χ ^ k) s = ψ s := fun k hk ↦ by
    rw [Finset.mem_Ico] at hk
    have hχk_ne : χ ^ k ≠ 1 := fun h1 ↦
      Nat.not_lt.mpr (Nat.le_of_dvd hk.1 (orderOf_dvd_of_pow_eq_one h1)) hk.2
    have hχk_even : (χ ^ k).Even := by
      rw [DirichletCharacter.Even, MulChar.pow_apply' χ (by omega), hχeven, one_pow]
    refine ⟨hχk_ne, hχk_even, mt (DirichletCharacter.changeLevel_eq_one_iff hd₁).mp hχk_ne,
      ?_, fun s hs ↦ ?_⟩
    · rw [DirichletCharacter.Even, ← Int.cast_one, ← Int.cast_neg,
        DirichletCharacter.changeLevel_eq_cast_of_dvd' (χ ^ k) hd₁ isCoprime_one_left.neg_left,
        Int.cast_neg, Int.cast_one]; exact hχk_even
    · rw [← Int.cast_natCast (R := ZMod q) s, DirichletCharacter.changeLevel_eq_cast_of_dvd'
        (χ ^ k) hd₁ (Nat.isCoprime_iff_coprime.mpr (mem_halfCoprimeSet.mp hs).2.2),
        Int.cast_natCast]
  have hsum_f : ∀ f : ℕ → ℂ,
      (∀ k ∈ Finset.Ico 1 d, ∑ s ∈ halfCoprimeSet q, (χ ^ k) s * f s = 0) →
      ∑ s ∈ halfCoprimeSet q, (w s : ℂ) * f s = 0 := fun f hf ↦ by
    rw [Finset.sum_congr rfl fun s hs ↦ by
      rw [hw_char s (mem_halfCoprimeSet.mp hs).2.2, Finset.sum_mul]]
    simp_rw [mul_assoc]; rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun k hk ↦ by rw [← Finset.mul_sum, hf k hk, mul_zero]
  have hsum_w : ∑ s ∈ halfCoprimeSet q, (w s : ℝ) = 0 := by
    apply Complex.ofReal_injective; push_cast
    simpa only [mul_one] using hsum_f (fun _ ↦ 1) fun k hk ↦ by
      obtain ⟨_, _, hψ_ne, hψ_even, hcong⟩ := hψ_props k hk
      simpa only [mul_one] using (Finset.sum_congr rfl hcong).trans
        (sum_halfCoprimeSet_eq_zero_of_even_ne_one hq3 hψ_ne hψ_even)
  have hsum_w_log : ∑ s ∈ halfCoprimeSet q,
      (w s : ℝ) * Real.log (2 * Real.sin (s * Real.pi / q)) = 0 := by
    apply Complex.ofReal_injective; push_cast; refine hsum_f _ fun k hk ↦ ?_
    obtain ⟨hχk_ne, hχk_even, _, hψ_even, hcong⟩ := hψ_props k hk
    let ψ := DirichletCharacter.changeLevel hd₁ (χ ^ k)
    have hL : deriv (ZMod.LFunction ψ) 0 = 0 := by
      change deriv (DirichletCharacter.LFunction ψ) 0 = 0
      rw [DirichletCharacter.deriv_LFunction_zero_changeLevel hd₁ hχk_ne hχk_even]
      have hp₂_mem : p₂ ∈ q.primeFactors := Nat.mem_primeFactors.mpr ⟨hp₂, hd₂, by omega⟩
      have hp₂_eq : (p₂ : ZMod p₁) = 1 := by
        simpa using (ZMod.natCast_eq_natCast_iff p₂ 1 p₁).mpr hmod
      rw [Finset.prod_eq_zero hp₂_mem (by rw [hp₂_eq, MulChar.map_one, sub_self]), mul_zero]
    rw [eq_8eq9_q_ge_three hq3 hψ_even.to_fun (IsDirichletType.of_dirichletCharacter ψ),
      neg_eq_zero] at hL
    rw [Finset.sum_congr rfl fun s hs ↦ by rw [hcong s hs], hL]
  have hsum_open_w : ∑ s ∈ openHalfCoprimeSet q, (w s : ℝ) = 1 := by
    rw [← insert_one_openHalfCoprimeSet hq3, Finset.sum_insert (one_not_mem_openHalfCoprimeSet q),
      hw1] at hsum_w; push_cast at hsum_w; linarith
  have hsum_open_log : ∑ s ∈ openHalfCoprimeSet q,
      (w s : ℝ) * Real.log (2 * Real.sin (s * Real.pi / q)) =
      Real.log (2 * Real.sin (Real.pi / q)) := by
    rw [← insert_one_openHalfCoprimeSet hq3, Finset.sum_insert (one_not_mem_openHalfCoprimeSet q),
      hw1] at hsum_w_log
    simp only [Int.cast_neg, Int.cast_one, Nat.cast_one, one_mul, neg_one_mul] at hsum_w_log
    linarith
  have hsum_norm_log : ∑ s ∈ openHalfCoprimeSet q,
      (w s : ℝ) * Real.log ‖cyclotomicUnitRatio q s‖ = 0 := by
    have hpos2 : 0 < 2 * Real.sin (Real.pi / q) := by
      simpa using Real.two_mul_sin_mul_pi_div_pos (q := q) zero_lt_one (by omega)
    rw [Finset.sum_congr rfl fun s hs ↦ by
      have ⟨hs1, hsq⟩ := lt_of_mem_openHalf hs
      rw [(norm_cyclotomicUnitRatio hq3 hs).1, Real.log_div
        (Real.two_mul_sin_mul_pi_div_pos (by omega : 0 < s) hsq).ne' hpos2.ne', mul_sub]]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_open_log, hsum_open_w, one_mul, sub_self]
  have hprod_norm :=
    prod_zpow_eq_one_of_sum_log _ (fun s hs ↦ (norm_cyclotomicUnitRatio hq3 hs).2) hsum_norm_log
  let e : openHalfCoprimeSet q → ℤ := fun s ↦ 2 * (q : ℤ) * w s.1
  refine ⟨e, ?_, ⟨⟨a₀, ha₀_mem⟩, by dsimp only [e, w]; simp only [↓reduceIte]; nlinarith⟩⟩
  have hζ₀_pow : Complex.exp (2 * Real.pi * Complex.I / q) ^ (q : ℤ) = 1 := by
    rw [zpow_natCast]; exact (Complex.isPrimitiveRoot_exp q (by omega)).pow_eq_one
  have hpow_eq : ∀ s ∈ openHalfCoprimeSet q, cyclotomicUnitRatio q s ^ (2 * (q : ℤ) * w s) =
      ((‖cyclotomicUnitRatio q s‖ ^ w s : ℝ) : ℂ) ^ (2 * (q : ℤ)) := fun s _ ↦ by
    have hstar := star_cyclotomicUnitRatio hq (s := s); dsimp only at hstar
    have hzq : (Complex.exp (2 * Real.pi * Complex.I / q) ^ (1 - (s : ℤ))) ^ (q : ℤ) = 1 := by
      rw [← zpow_mul, mul_comm (1 - (s : ℤ)) (q : ℤ), zpow_mul, hζ₀_pow, one_zpow]
    have h2q : cyclotomicUnitRatio q s ^ (2 * (q : ℤ)) =
        ((‖cyclotomicUnitRatio q s‖ : ℂ)) ^ (2 * (q : ℤ)) := by
      rw [show cyclotomicUnitRatio q s ^ (2 * (q : ℤ)) =
          (Complex.exp (2 * Real.pi * Complex.I / q) ^ (1 - (s : ℤ))) ^ (q : ℤ) *
            (cyclotomicUnitRatio q s ^ 2) ^ (q : ℤ) by
          rw [hzq, one_mul, ← zpow_natCast, ← zpow_mul]; rfl,
        ← mul_zpow, show Complex.exp (2 * Real.pi * Complex.I / q) ^ (1 - (s : ℤ)) *
            cyclotomicUnitRatio q s ^ 2 = cyclotomicUnitRatio q s * star (cyclotomicUnitRatio q s)
          by rw [hstar]; ring, Complex.star_def, Complex.mul_conj', ← zpow_natCast, ← zpow_mul]
      norm_cast
    rw [zpow_mul, h2q, ← zpow_mul, mul_comm (2 * (q : ℤ)) (w s), zpow_mul, ← Complex.ofReal_zpow]
  rw [Finset.prod_coe_sort (openHalfCoprimeSet q) (fun s ↦
    cyclotomicUnitRatio q s ^ (2 * (q : ℤ) * w s)), Finset.prod_congr rfl hpow_eq,
    Finset.prod_zpow, ← Complex.ofReal_prod, hprod_norm, Complex.ofReal_one, one_zpow]

/-- Ramachandra's theorem: if `q > 1` has at least two distinct odd prime divisors `p₁, p₂` with
`p₂ ≡ 1 [MOD p₁]` and `p₁` admits a nontrivial even Dirichlet character `χ`, then the cyclotomic
units `(1 - ζ_q^s)/(1 - ζ_q)` for `1 < s < q/2`, `gcd(s, q) = 1` are multiplicatively
dependent. -/
theorem ramachandra_thm {q p₁ p₂ : ℕ} (hq : 1 < q) (hp₁ : p₁.Prime) (hp₂ : p₂.Prime)
    (hp₁2 : p₁ ≠ 2) (hp₂2 : p₂ ≠ 2) (hneq : p₁ ≠ p₂) (hd₁ : p₁ ∣ q) (hd₂ : p₂ ∣ q)
    (hmod : p₂ ≡ 1 [MOD p₁]) {χ : DirichletCharacter ℂ p₁} (hχ1 : χ ≠ 1) (hχeven : χ.Even) :
    ¬ Prop3CyclotomicUnitsIndependent q := by
  rw [prop3CyclotomicUnitsIndependent_iff]; intro hInd
  obtain ⟨e, he_prod, s, hs⟩ :=
    exists_relation_cyclotomicUnitRatio hq hp₁ hp₂ hp₁2 hp₂2 hneq hd₁ hd₂ hmod hχ1 hχeven
  exact hs (hInd e he_prod s)

/-- General primitive `q`-th root of unity formulation of Ramachandra's theorem: for any `ζ : ℂ`
with `IsPrimitiveRoot ζ q`, the units `(ζ^s - 1)/(ζ - 1)` for `s ∈ openHalfCoprimeSet q` are
multiplicatively dependent. -/
theorem ramachandra_thm_primitiveRoot {q p₁ p₂ : ℕ} (hq : 1 < q) (hp₁ : p₁.Prime)
    (hp₂ : p₂.Prime) (hp₁2 : p₁ ≠ 2) (hp₂2 : p₂ ≠ 2) (hneq : p₁ ≠ p₂) (hd₁ : p₁ ∣ q)
    (hd₂ : p₂ ∣ q) (hmod : p₂ ≡ 1 [MOD p₁]) {χ : DirichletCharacter ℂ p₁} (hχ1 : χ ≠ 1)
    (hχeven : χ.Even) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ q) :
    ∃ e : openHalfCoprimeSet q → ℤ,
      (∏ s : openHalfCoprimeSet q, ((ζ ^ s.1 - 1) / (ζ - 1)) ^ e s = 1) ∧ ∃ s, e s ≠ 0 := by
  classical
  have : NeZero q := ⟨by omega⟩
  obtain ⟨e, he_prod, hs_ex⟩ :=
    exists_relation_cyclotomicUnitRatio hq hp₁ hp₂ hp₁2 hp₂2 hneq hd₁ hd₂ hmod hχ1 hχeven
  refine ⟨e, ?_, hs_ex⟩
  let ζ₀ := Complex.exp (2 * Real.pi * Complex.I / q)
  have hζ₀ : IsPrimitiveRoot ζ₀ q := Complex.isPrimitiveRoot_exp q (by omega)
  let S : Finset (openHalfCoprimeSet q) := Finset.univ
  let Spos := S.filter (fun s ↦ 0 ≤ e s); let Sneg := S.filter (fun s ↦ e s < 0)
  let geomPoly : ℕ → Polynomial ℚ := fun s ↦ ∑ j ∈ Finset.range s, Polynomial.X ^ j
  let P : Polynomial ℚ :=
    (∏ s ∈ Spos, geomPoly s.1 ^ (e s).natAbs) - (∏ s ∈ Sneg, geomPoly s.1 ^ (e s).natAbs)
  have hchar : ∀ w : ℂ, IsPrimitiveRoot w q →
      (∏ s : openHalfCoprimeSet q, ((w ^ s.1 - 1) / (w - 1)) ^ e s = 1 ↔
        Polynomial.aeval w P = 0) := fun w hw ↦ by
    have hunit : ∀ s : openHalfCoprimeSet q, (w ^ s.1 - 1) / (w - 1) =
        Polynomial.aeval w (geomPoly s.1) ∧ (w ^ s.1 - 1) / (w - 1) ≠ 0 := fun s ↦ by
      have ⟨hs1, hsq⟩ := lt_of_mem_openHalf s.2
      have hw1 : w - 1 ≠ 0 := sub_ne_zero.mpr (hw.ne_one hq)
      refine ⟨?_, div_ne_zero (sub_ne_zero.mpr (hw.pow_ne_one_of_pos_of_lt (by omega) hsq)) hw1⟩
      simp only [geomPoly, map_sum, map_pow, Polynomial.aeval_X, ← geom_sum_mul,
        mul_div_cancel_right₀ _ hw1]
    have hprod : ∏ s : openHalfCoprimeSet q, ((w ^ s.1 - 1) / (w - 1)) ^ e s =
        (∏ s ∈ Spos, ((w ^ s.1 - 1) / (w - 1)) ^ (e s).natAbs) *
          (∏ s ∈ Sneg, ((w ^ s.1 - 1) / (w - 1)) ^ (e s).natAbs)⁻¹ := by
      rw [← Finset.prod_filter_mul_prod_filter_not S (fun s ↦ 0 ≤ e s),
        show S.filter (fun s ↦ ¬ 0 ≤ e s) = Sneg by ext s; simp [Sneg, not_le],
        ← Finset.prod_inv_distrib]
      congr 1 <;> refine Finset.prod_congr rfl fun s hs ↦ ?_ <;> rw [Finset.mem_filter] at hs
      · conv_lhs => rw [← Int.natAbs_of_nonneg hs.2, zpow_natCast]
      · conv_lhs => rw [Int.eq_neg_natAbs_of_nonpos hs.2.le, zpow_neg, zpow_natCast]
    have hcongr : ∀ T : Finset (openHalfCoprimeSet q), ∏ s ∈ T, Polynomial.aeval w
        (geomPoly s.1 ^ (e s).natAbs) = ∏ s ∈ T, ((w ^ s.1 - 1) / (w - 1)) ^ (e s).natAbs :=
      fun T ↦ Finset.prod_congr rfl fun s _ ↦ by rw [map_pow, ← (hunit s).1]
    rw [hprod, mul_inv_eq_one₀ (Finset.prod_ne_zero_iff.mpr fun s _ ↦ pow_ne_zero _ (hunit s).2)]
    dsimp only [P]; rw [map_sub, map_prod, map_prod, sub_eq_zero, hcongr Spos, hcongr Sneg]
  have h0_eq : ∏ s : openHalfCoprimeSet q, ((ζ₀ ^ s.1 - 1) / (ζ₀ - 1)) ^ e s = 1 :=
    (Finset.prod_congr rfl fun s _ ↦ by
      rw [cyclotomicUnitRatio_def]; congr 1
      change (ζ₀ ^ s.1 - 1) / (ζ₀ - 1) = (1 - ζ₀ ^ s.1) / (1 - ζ₀)
      rw [← neg_sub (1 : ℂ) (ζ₀ ^ s.1), ← neg_sub (1 : ℂ) ζ₀, neg_div_neg_eq]).trans he_prod
  have hirr := Polynomial.cyclotomic.irreducible_rat (by omega : 0 < q)
  obtain ⟨Q, hPQ⟩ : minpoly ℚ ζ ∣ P := by
    rw [← hζ.minpoly_eq_cyclotomic_of_irreducible hirr,
      hζ₀.minpoly_eq_cyclotomic_of_irreducible hirr]
    exact minpoly.dvd ℚ ζ₀ ((hchar ζ₀ hζ₀).mp h0_eq)
  exact (hchar ζ hζ).mpr (by rw [hPQ, map_mul, minpoly.aeval ℚ ζ, zero_mul])

/-! ### 3. The `q = 155` Example, Norm-One Sine Identities, and Infinite Vanishing Family -/

/-- The multiplicative order of `5` modulo `31` is `3`, distinct from `φ(31) = 30`. -/
theorem orderOf_five_mod_31 :
    orderOf (ZMod.unitOfCoprime 5 (by decide : Nat.Coprime 5 31)) = 3 := by
  rw [orderOf_eq_iff (by decide : 0 < 3)]
  refine ⟨by decide, fun m hm3 hm0 ↦ ?_⟩; interval_cases m <;> decide

/-- `q = 155` does not satisfy any of the five Pei–Feng arithmetic conditions
(`¬ SatisfiesPeiFengProp3 155`). -/
theorem not_satisfiesPeiFengProp3_155 : ¬ SatisfiesPeiFengProp3 155 := by
  rw [satisfiesPeiFengProp3_iff, peiFengCondI_iff, peiFengCondII_iff, peiFengCondIII_iff,
    peiFengCondIV_iff, peiFengCondV_iff]
  have hp_mem : ∀ r : ℕ, r.Prime → r ∣ 155 → r = 5 ∨ r = 31 := fun r hr hrd ↦
    (hr.dvd_mul.mp (by simpa using hrd)).elim
      (fun h ↦ Or.inl ((Nat.prime_dvd_prime_iff_eq hr (by decide)).mp h))
      (fun h ↦ Or.inr ((Nat.prime_dvd_prime_iff_eq hr (by decide)).mp h))
  have hpow31 : ∀ a b : ℕ, 1 ≤ a → 155 = 5 ^ a * 31 ^ b → b = 1 := fun a b ha hm ↦ by
    by_contra h; rcases (by omega : b = 0 ∨ 2 ≤ b) with rfl | hb2
    · rw [pow_zero, mul_one] at hm
      exact absurd ((by decide : Nat.Prime 31).dvd_of_dvd_pow
          (by simpa using hm ▸ (by decide : 31 ∣ 155)))
        fun h31 ↦ absurd ((Nat.prime_dvd_prime_iff_eq (by decide) (by decide)).mp h31) (by decide)
    · have := Nat.pow_le_pow_right (by decide : 0 < 5) ha
      have := Nat.pow_le_pow_right (by decide : 0 < 31) hb2; nlinarith
  rintro (⟨_, _, _, _, _, hm, _⟩ | ⟨α₀, _, _, hα₀, _, _, _, hm, _⟩ |
    ⟨p₁, p₂, α₁, α₂, hp₁, _, hp₂, _, hneq, hα₁, hα₂, hm, hcond⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, hm, _⟩ |
    ⟨p₁, p₂, p₃, α₁, α₂, α₃, hp₁, _, hp₂, _, hp₃, _, _, _, _, _, _, _, hm, _⟩)
  · omega
  · have h8 : 8 ∣ 155 := hm ▸ dvd_mul_of_dvd_left (by simpa using Nat.pow_dvd_pow 2 hα₀) _; omega
  · have hd₁ : p₁ ∣ 155 := hm ▸ dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
    have hd₂ : p₂ ∣ 155 := hm ▸ dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
    have hpr : IsPrimitiveRootMod 5 31 := by
      rcases hp_mem p₁ hp₁ hd₁ with rfl | rfl <;> rcases hp_mem p₂ hp₂ hd₂ with rfl | rfl
      · exact absurd rfl hneq
      · obtain rfl := hpow31 α₁ α₂ hα₁ hm
        exact hcond.elim (fun h ↦ absurd h.1 (by decide)) fun h ↦ by simpa using h.2.1
      · obtain rfl := hpow31 α₂ α₁ hα₂ (hm.trans (mul_comm _ _))
        exact hcond.elim (fun h ↦ absurd h.2.1 (by decide)) fun h ↦ by simpa using h.2.2
      · exact absurd rfl hneq
    rw [isPrimitiveRootMod_iff] at hpr; rcases hpr with ⟨_, hord⟩
    rw [orderOf_five_mod_31, show (31 : ℕ).totient = 30 by decide] at hord; omega
  · have h4 : 4 ∣ 155 := hm ▸ dvd_mul_of_dvd_left (dvd_mul_right 4 _) _; omega
  · have h1 := hp_mem p₁ hp₁
      (hm ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _) _)
    have h2 := hp_mem p₂ hp₂
      (hm ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _) _)
    have h3 := hp_mem p₃ hp₃ (hm ▸ dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _)
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl <;> simp_all

private def chi0Mod5UnitHom : (ZMod 5)ˣ →* ℤˣ where
  toFun u := if (u : ZMod 5) = 1 ∨ (u : ZMod 5) = 4 then 1 else -1
  map_one' := by decide
  map_mul' u v := by fin_cases u <;> fin_cases v <;> decide

/-- Quadratic even Dirichlet character `χ₀` modulo `5`, taking `1` at `1, 4` and `-1` at `2, 3`.
-/
noncomputable def chi0Mod5 : DirichletCharacter ℂ 5 :=
  (MulChar.ofUnitHom chi0Mod5UnitHom).ringHomComp (Int.castRingHom ℂ)

/-- Pointwise evaluation formula for `chi0Mod5`. -/
@[simp]
lemma chi0Mod5_apply (x : ZMod 5) :
    chi0Mod5 x = if IsUnit x then (if x = 1 ∨ x = 4 then (1 : ℂ) else -1) else 0 := by
  by_cases hx : IsUnit x
  · rcases hx with ⟨u, rfl⟩
    change ((MulChar.ofUnitHom chi0Mod5UnitHom).ringHomComp (Int.castRingHom ℂ)) ↑u = _
    rw [MulChar.ringHomComp_apply, MulChar.ofUnitHom_coe]
    dsimp only [chi0Mod5UnitHom, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd u.isUnit h]; split_ifs <;> simp
  · rw [chi0Mod5.map_nonunit hx, ite_eq_right_iff.mpr fun h ↦ absurd h hx]

/-- Function-level definitional characterization of `chi0Mod5`. -/
lemma chi0Mod5_def : (chi0Mod5 : ZMod 5 → ℂ) =
    fun x ↦ if IsUnit x then (if x = 1 ∨ x = 4 then (1 : ℂ) else -1) else 0 :=
  funext chi0Mod5_apply

private lemma chi0Mod5_eval {x : ZMod 5} (hx : IsUnit x) :
    chi0Mod5 x = if x = 1 ∨ x = 4 then (1 : ℂ) else -1 := by
  rw [chi0Mod5_apply, ite_eq_left_iff.mpr fun h ↦ absurd hx h]

/-- Evaluation `χ₀(0) = 0`. -/
lemma chi0Mod5_apply_zero : chi0Mod5 0 = 0 := chi0Mod5.map_zero' (by decide)

/-- Evaluation `χ₀(1) = 1`. -/
lemma chi0Mod5_apply_one : chi0Mod5 1 = 1 := by simp

/-- Evaluation `χ₀(2) = -1`. -/
lemma chi0Mod5_apply_two : chi0Mod5 2 = -1 := by
  rw [chi0Mod5_eval (by decide), ite_eq_right_iff.mpr (by decide)]

/-- Evaluation `χ₀(3) = -1`. -/
lemma chi0Mod5_apply_three : chi0Mod5 3 = -1 := by
  rw [chi0Mod5_eval (by decide), ite_eq_right_iff.mpr (by decide)]

/-- Evaluation `χ₀(4) = 1`. -/
lemma chi0Mod5_apply_four : chi0Mod5 4 = 1 := by
  rw [chi0Mod5_eval (by decide), ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr rfl) h]

/-- `chi0Mod5` is an even Dirichlet character modulo `5`. -/
lemma chi0Mod5_even : chi0Mod5.Even := by
  rw [DirichletCharacter.Even, show (-1 : ZMod 5) = 4 by decide]; exact chi0Mod5_apply_four

/-- `chi0Mod5` is non-principal. -/
lemma chi0Mod5_ne_one : chi0Mod5 ≠ 1 := fun h ↦ by
  have h2 := congr_arg (fun χ : DirichletCharacter ℂ 5 ↦ χ 2) h
  rw [chi0Mod5_apply_two, MulChar.one_apply (by decide : IsUnit (2 : ZMod 5))] at h2
  norm_num at h2

/-- Extension of `chi0Mod5` to an even Dirichlet character modulo `155`. -/
noncomputable def chi155 : DirichletCharacter ℂ 155 :=
  DirichletCharacter.changeLevel (by decide : 5 ∣ 155) chi0Mod5

/-- Definitional equality for `chi155`. -/
lemma chi155_def :
    chi155 = DirichletCharacter.changeLevel (by decide : 5 ∣ 155) chi0Mod5 := by
  rfl

/-- Pointwise evaluation formula for `chi155`. -/
lemma chi155_apply (x : ZMod 155) :
    chi155 x = if IsUnit x then chi0Mod5 x.cast else 0 := by
  by_cases hx : IsUnit x
  · rcases hx with ⟨u, rfl⟩
    rw [chi155_def, DirichletCharacter.changeLevel_eq_cast_of_dvd chi0Mod5 (by decide) u,
      ite_eq_left_iff.mpr fun h ↦ absurd u.isUnit h]
  · rw [chi155.map_nonunit hx, ite_eq_right_iff.mpr fun h ↦ absurd h hx]

/-- Evaluation of `chi155` on natural numbers coprime to `155`. -/
lemma chi155_apply_nat_of_coprime {a : ℕ} (ha : a.Coprime 155) : chi155 a = chi0Mod5 a := by
  rw [chi155_apply,
    ite_eq_left_iff.mpr (fun h ↦ absurd ((ZMod.isUnit_iff_coprime a 155).mpr ha) h),
    ZMod.cast_natCast (by decide : 5 ∣ 155)]

/-- For `a` coprime to `155`, `chi155 a` equals `1` or `-1`. -/
lemma chi155_eq_one_or_neg_one_of_coprime {a : ℕ} (ha : a.Coprime 155) :
    chi155 a = 1 ∨ chi155 a = -1 := by
  rw [chi155_apply_nat_of_coprime ha,
    chi0Mod5_eval ((ZMod.isUnit_iff_coprime a 5).mpr (ha.coprime_dvd_right (by decide)))]
  split_ifs <;> simp

/-- `chi155` is an even Dirichlet character modulo `155`. -/
lemma chi155_even : chi155.Even := by
  rw [DirichletCharacter.Even, chi155_apply, ite_eq_left_iff.mpr fun h ↦ absurd isUnit_one.neg h,
    ZMod.cast_neg (by decide : 5 ∣ 155), ZMod.cast_one (by decide : 5 ∣ 155)]
  exact chi0Mod5_even

/-- `chi155` is non-principal. -/
lemma chi155_ne_one : chi155 ≠ 1 := fun h ↦ by
  have h2 := congr_arg (fun χ : DirichletCharacter ℂ 155 ↦ χ (2 : ℕ)) h
  rw [chi155_apply_nat_of_coprime (by decide)] at h2; simp_rw [Nat.cast_two] at h2
  have h2u : IsUnit (2 : ZMod 155) := (ZMod.isUnit_iff_coprime 2 155).mpr (by decide)
  rw [chi0Mod5_apply_two, MulChar.one_apply h2u] at h2; norm_num at h2

/-- The quotient group `(ZMod 155)ˣ / {±1}` has order `60`. -/
theorem card_quotient_units_155 :
    Fintype.card ((ZMod 155)ˣ ⧸ Subgroup.zpowers (-1 : (ZMod 155)ˣ)) = 60 := by
  let H := Subgroup.zpowers (-1 : (ZMod 155)ˣ)
  have hne1 : (-1 : (ZMod 155)ˣ) ≠ 1 := fun h ↦ by
    have hv : ((-1 : (ZMod 155)ˣ) : ZMod 155) = 1 := congr_arg Units.val h; revert hv; decide
  have hord : orderOf (-1 : (ZMod 155)ˣ) = 2 := by
    rw [orderOf_eq_iff (by decide : 0 < 2)]
    refine ⟨by simp, fun m hm2 hm0 ↦ ?_⟩
    interval_cases m
    simpa using hne1
  have hcardH : Nat.card H = 2 := by rw [Nat.card_zpowers, hord]
  have hcardG : Nat.card (ZMod 155)ˣ = 120 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]; decide
  have hmul := Subgroup.card_mul_index H; dsimp only [H] at hmul
  rw [hcardH, hcardG, Subgroup.index_eq_card, Nat.card_eq_fintype_card] at hmul; omega

/-- Descent of `chi155` to a character of the quotient group `(ZMod 155)ˣ / {±1}`. -/
noncomputable def chi155_quotientHom :
    ((ZMod 155)ˣ ⧸ Subgroup.zpowers (-1 : (ZMod 155)ˣ)) →* ℂˣ :=
  QuotientGroup.lift (Subgroup.zpowers (-1 : (ZMod 155)ˣ)) chi155.toUnitHom fun u hu ↦ by
    rcases Subgroup.mem_zpowers_iff.mp hu with ⟨k, rfl⟩
    have hneg : chi155.toUnitHom (-1) = 1 := Units.ext <| by
      rw [MulChar.coe_toUnitHom, Units.val_neg, Units.val_one, Units.val_one]; exact chi155_even
    rw [MonoidHom.mem_ker, map_zpow, hneg, one_zpow]

/-- Evaluation of `chi155_quotientHom` on a coset representative. -/
@[simp]
lemma chi155_quotientHom_mk (u : (ZMod 155)ˣ) :
    chi155_quotientHom (QuotientGroup.mk u) = chi155.toUnitHom u := by
  rfl

/-- Vanishing of `L'(0, chi155)`, since `chi0Mod5 (31 : ZMod 5) = chi0Mod5 1 = 1`. -/
theorem deriv_LFunction_zero_chi155 :
    deriv (ZMod.LFunction (chi155 : ZMod 155 → ℂ)) 0 = 0 := by
  change deriv (DirichletCharacter.LFunction chi155) 0 = 0
  rw [chi155_def, DirichletCharacter.deriv_LFunction_zero_changeLevel (by decide : 5 ∣ 155)
    chi0Mod5_ne_one chi0Mod5_even]
  have h31_mem : (31 : ℕ) ∈ (155 : ℕ).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by decide, by decide, by decide⟩
  rw [Finset.prod_eq_zero h31_mem
    (by rw [show ((31 : ℕ) : ZMod 5) = 1 by decide, chi0Mod5_apply_one, sub_self]), mul_zero]

/-- Character sum evaluation `∑_{b ∈ openHalfCoprimeSet 155} chi155 b = -1`. -/
theorem sum_chi155_openHalfCoprimeSet :
    ∑ b ∈ openHalfCoprimeSet 155, chi155 b = -1 := by
  have h0 := sum_halfCoprimeSet_eq_zero_of_even_ne_one (by decide : 3 ≤ 155)
    chi155_ne_one chi155_even
  rw [← insert_one_openHalfCoprimeSet (by decide : 3 ≤ 155),
    Finset.sum_insert (one_not_mem_openHalfCoprimeSet 155), Nat.cast_one, chi155.map_one] at h0
  exact eq_neg_of_add_eq_zero_right h0

private lemma not_isPrimePow_155 : ¬ IsPrimePow 155 := by
  rw [isPrimePow_nat_iff]; rintro ⟨p, k, hp, _, hpk⟩
  have h5 : p = 5 := ((Nat.prime_dvd_prime_iff_eq (by decide) hp).mp
    ((by decide : Nat.Prime 5).dvd_of_dvd_pow (hpk ▸ (by decide : 5 ∣ 155)))).symm
  have h31 : p = 31 := ((Nat.prime_dvd_prime_iff_eq (by decide) hp).mp
    ((by decide : Nat.Prime 31).dvd_of_dvd_pow (hpk ▸ (by decide : 31 ∣ 155)))).symm
  omega

/-- Cyclotomic sine product identity: `2^{φ(q)} ∏_{1 ≤ k < q, gcd(k,q)=1} sin(kπ/q) = 1`
whenever `q ≥ 2` is not a prime power. -/
theorem eq_8eq11 {q : ℕ} (hq : 2 ≤ q) (hnp : ¬ IsPrimePow q) :
    (2 : ℝ) ^ q.totient *
      ∏ k ∈ (Finset.Ioo 0 q).filter (Nat.Coprime · q), Real.sin (k * Real.pi / q) = 1 :=
  Real.two_pow_totient_mul_prod_sin_coprime_eq_one hq hnp

/-- Specialization of the cyclotomic sine product identity to `q = 155`. -/
theorem eq_8eq11_155 :
    (2 : ℝ) ^ (155 : ℕ).totient *
      ∏ k ∈ (Finset.Ioo 0 155).filter (Nat.Coprime · 155), Real.sin (k * Real.pi / 155) = 1 :=
  eq_8eq11 (by decide) not_isPrimePow_155

private lemma sum_log_two_sin_half_155 :
    ∑ s ∈ halfCoprimeSet 155, Real.log (2 * Real.sin (s * Real.pi / (155 : ℕ))) = 0 := by
  have hr := Real.sum_log_two_mul_sin_coprime_Ico (by decide : 3 ≤ 155) not_isPrimePow_155
  rwa [← halfCoprimeSet_eq_Ico (by decide : 3 ≤ 155)] at hr

/-- Vanishing log-sine linear relation `∑_{s ∈ openHalfCoprimeSet 155} (chi155 s - 1) *
log(2 sin(sπ / 155)) = 0`. -/
theorem eq_8eq13_155 :
    ∑ s ∈ openHalfCoprimeSet 155,
      (chi155 s - 1) * Real.log (2 * Real.sin (s * Real.pi / 155)) = 0 := by
  have hL := deriv_LFunction_zero_chi155
  rw [eq_8eq9_q_ge_three (by decide : 3 ≤ 155) chi155_even.to_fun
    (IsDirichletType.of_dirichletCharacter chi155), neg_eq_zero] at hL
  have hsum_sin : ∑ s ∈ halfCoprimeSet 155,
      (Real.log (2 * Real.sin (s * Real.pi / (155 : ℕ))) : ℂ) = 0 := by
    exact_mod_cast sum_log_two_sin_half_155
  simp only [Nat.cast_ofNat] at hL hsum_sin
  have hhalf : ∑ s ∈ halfCoprimeSet 155,
      (chi155 s - 1) * (Real.log (2 * Real.sin (s * Real.pi / 155)) : ℂ) = 0 := by
    simp_rw [sub_mul, one_mul, Finset.sum_sub_distrib, hL, hsum_sin, sub_zero]
  rw [← insert_one_openHalfCoprimeSet (by decide : 3 ≤ 155),
    Finset.sum_insert (one_not_mem_openHalfCoprimeSet 155), Nat.cast_one, chi155.map_one,
    sub_self, zero_mul, zero_add] at hhalf
  exact hhalf

private lemma chi155_re_eq_sign {s : ℕ} (hs : s.Coprime 155) :
    (chi155 s).re = ((if chi155 s = 1 then (1 : ℤ) else -1 : ℤ) : ℝ) := by
  rcases chi155_eq_one_or_neg_one_of_coprime hs with h | h
  · simp [h]
  · rw [h, Complex.neg_re, Complex.one_re, ite_eq_right_iff.mpr (by norm_num)]; norm_num

private lemma sum_sign_sub_one_mul_log_sin_155 :
    ∑ s ∈ openHalfCoprimeSet 155,
      (((if chi155 s = 1 then (1 : ℤ) else -1 : ℤ) : ℝ) - 1) *
        Real.log (2 * Real.sin (s * Real.pi / (155 : ℕ))) = 0 := by
  have hre := congr_arg Complex.re eq_8eq13_155
  simp only [Complex.zero_re, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, Complex.sub_re, Complex.one_re, Nat.cast_ofNat]
    at hre ⊢
  rw [← hre]; exact Finset.sum_congr rfl fun s hs ↦ by
    rw [chi155_re_eq_sign (mem_openHalfCoprimeSet.mp hs).2.2]

/-- Norm-one relation for the product of `(1 - exp(2πi/155)^s)` weighted by `(chi155 s - 1)` in
integer-exponent form over `s ∈ openHalfCoprimeSet 155`. -/
theorem eq_8eq12_155 :
    ‖∏ s ∈ openHalfCoprimeSet 155,
      (1 - Complex.exp (2 * Real.pi * Complex.I / 155) ^ s) ^
        ((if chi155 s = 1 then (1 : ℤ) else -1) - 1)‖ = 1 := by
  have hnorm_s : ∀ s ∈ openHalfCoprimeSet 155,
      ‖1 - Complex.exp (2 * Real.pi * Complex.I / 155) ^ s‖ =
        2 * Real.sin (s * Real.pi / (155 : ℕ)) := fun s hs ↦ by
    have ⟨hs1, hs155⟩ := lt_of_mem_openHalf hs
    rw [show Complex.exp (2 * Real.pi * Complex.I / 155) ^ s =
        Complex.exp (2 * Real.pi * Complex.I * s / 155) by
      rw [← Complex.exp_nat_mul]; congr 1; ring]
    simpa only [Nat.cast_ofNat] using
      Complex.norm_one_sub_exp_two_pi_mul_I_div (by decide) (by omega) hs155
  have hlog : ∑ s ∈ openHalfCoprimeSet 155,
      (((if chi155 s = 1 then (1 : ℤ) else -1) - 1 : ℤ) : ℝ) *
        Real.log ‖1 - Complex.exp (2 * Real.pi * Complex.I / 155) ^ s‖ = 0 := by
    rw [← sum_sign_sub_one_mul_log_sin_155]
    exact Finset.sum_congr rfl fun s hs ↦ by rw [hnorm_s s hs, Int.cast_sub, Int.cast_one]
  rw [norm_prod]; simp_rw [norm_zpow]
  exact prod_zpow_eq_one_of_sum_log (openHalfCoprimeSet 155) (fun s hs ↦ by
    have ⟨_, hs155⟩ := lt_of_mem_openHalf hs; rw [hnorm_s s hs]
    simpa using Real.two_mul_sin_mul_pi_div_pos (by omega : 0 < s) hs155) hlog

/-- Norm-one relation for the product of `(1 - exp(2πi/155)^s)` weighted by `chi155 s + ∑ b,
chi155 b` in complex-power form over `openHalfCoprimeSet 155`. -/
theorem eq_8eq12_155_cpow :
    ‖∏ s ∈ openHalfCoprimeSet 155,
      (1 - Complex.exp (2 * Real.pi * Complex.I / 155) ^ s) ^
        (chi155 s + ∑ b ∈ openHalfCoprimeSet 155, chi155 b)‖ = 1 := by
  have heq : ∏ s ∈ openHalfCoprimeSet 155,
      (1 - Complex.exp (2 * Real.pi * Complex.I / 155) ^ s) ^
        (chi155 s + ∑ b ∈ openHalfCoprimeSet 155, chi155 b) =
      ∏ s ∈ openHalfCoprimeSet 155,
        (1 - Complex.exp (2 * Real.pi * Complex.I / 155) ^ s) ^
          ((if chi155 s = 1 then (1 : ℤ) else -1) - 1) :=
    Finset.prod_congr rfl fun s hs ↦ by
      rw [sum_chi155_openHalfCoprimeSet]
      rcases chi155_eq_one_or_neg_one_of_coprime (mem_openHalfCoprimeSet.mp hs).2.2 with h | h
      · simp [h]
      · rw [h, ite_eq_right_iff.mpr (by norm_num),
          show ((-1 : ℂ) + -1) = (((-1 - 1 : ℤ) : ℂ)) by norm_num, Complex.cpow_intCast]
  rw [heq]; exact eq_8eq12_155

/-- Norm-one relation for the product of cyclotomic unit ratios `cyclotomicUnitRatio 155 s`
weighted by `chi155 s = ±1` in integer-exponent form over `s ∈ openHalfCoprimeSet 155`. -/
theorem eq_8eq10_155 :
    ‖∏ s ∈ openHalfCoprimeSet 155,
      cyclotomicUnitRatio 155 s ^ (if chi155 s = 1 then (1 : ℤ) else -1)‖ = 1 := by
  let e : ℕ → ℤ := fun s ↦ if chi155 s = 1 then 1 else -1
  have hpos1 : 0 < 2 * Real.sin (Real.pi / (155 : ℕ)) := by
    simpa using Real.two_mul_sin_mul_pi_div_pos (q := 155) zero_lt_one (by decide)
  have hsum_e : ∑ s ∈ openHalfCoprimeSet 155, (e s : ℝ) = -1 := by
    have hre := congr_arg Complex.re sum_chi155_openHalfCoprimeSet
    simp only [Complex.re_sum, Complex.neg_re, Complex.one_re] at hre
    exact (Finset.sum_congr rfl fun s hs ↦
      chi155_re_eq_sign (mem_openHalfCoprimeSet.mp hs).2.2).symm.trans hre
  have hsum_sin_open : ∑ s ∈ openHalfCoprimeSet 155,
      Real.log (2 * Real.sin (s * Real.pi / (155 : ℕ))) =
      -Real.log (2 * Real.sin (Real.pi / (155 : ℕ))) := by
    have hr := sum_log_two_sin_half_155
    rw [← insert_one_openHalfCoprimeSet (by decide : 3 ≤ 155),
      Finset.sum_insert (one_not_mem_openHalfCoprimeSet 155), Nat.cast_one, one_mul] at hr
    linarith
  have hlog : ∑ s ∈ openHalfCoprimeSet 155, (e s : ℝ) * Real.log ‖cyclotomicUnitRatio 155 s‖ =
      0 := by
    rw [Finset.sum_congr rfl fun s hs ↦ by
      have ⟨_, hs155⟩ := lt_of_mem_openHalf hs
      rw [(norm_cyclotomicUnitRatio (by decide : 3 ≤ 155) hs).1, Real.log_div
        (Real.two_mul_sin_mul_pi_div_pos (by omega : 0 < s) hs155).ne' hpos1.ne', mul_sub,
        show (e s : ℝ) * Real.log (2 * Real.sin (s * Real.pi / (155 : ℕ))) =
          ((e s : ℝ) - 1) * Real.log (2 * Real.sin (s * Real.pi / (155 : ℕ))) +
            Real.log (2 * Real.sin (s * Real.pi / (155 : ℕ))) by ring]]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul]
    rw [sum_sign_sub_one_mul_log_sin_155, hsum_sin_open, hsum_e]; ring
  rw [norm_prod]; simp_rw [norm_zpow]
  exact prod_zpow_eq_one_of_sum_log (openHalfCoprimeSet 155)
    (fun s hs ↦ (norm_cyclotomicUnitRatio (by decide : 3 ≤ 155) hs).2) hlog

/-- Norm-one relation for the product of cyclotomic unit ratios `cyclotomicUnitRatio 155 s`
raised to `chi155 s` in complex-power form over `s ∈ openHalfCoprimeSet 155`. -/
theorem eq_8eq10_155_cpow :
    ‖∏ s ∈ openHalfCoprimeSet 155, cyclotomicUnitRatio 155 s ^ chi155 s‖ = 1 := by
  have heq : ∏ s ∈ openHalfCoprimeSet 155, cyclotomicUnitRatio 155 s ^ chi155 s =
      ∏ s ∈ openHalfCoprimeSet 155,
        cyclotomicUnitRatio 155 s ^ (if chi155 s = 1 then (1 : ℤ) else -1) :=
    Finset.prod_congr rfl fun s hs ↦ by
      rcases chi155_eq_one_or_neg_one_of_coprime (mem_openHalfCoprimeSet.mp hs).2.2 with h | h
      · simp [h]
      · rw [h, ite_eq_right_iff.mpr (by norm_num), ← Int.cast_one, ← Int.cast_neg,
          Complex.cpow_intCast]
  rw [heq]; exact eq_8eq10_155

/-- Infinite family of non-constant even Dirichlet-type algebraic-valued functions modulo `155`
with `L'(0, f k) = 0`. -/
theorem exists_infinitely_many_non_const_deriv_LFunction_zero_155 :
    ∃ f : ℕ → (ZMod 155 → ℂ), Function.Injective f ∧
      ∀ k : ℕ, (f k).Even ∧ IsDirichletType (f k) ∧ IsAlgebraicValued (f k) ∧
        ¬ IsConstOnUnits (f k) ∧ deriv (ZMod.LFunction (f k)) 0 = 0 := by
  let f : ℕ → ZMod 155 → ℂ := fun k x ↦ if IsUnit x then (k : ℂ) - 1 + chi155 x else 0
  refine ⟨f, fun k₁ k₂ h ↦ ?_, fun k ↦ ?_⟩
  · have h1 := congr_fun h (1 : ZMod 155)
    simp only [f, isUnit_one, ↓reduceIte] at h1
    exact Nat.cast_injective (by linear_combination h1 : (k₁ : ℂ) = k₂)
  · have heven : (f k).Even := fun x ↦ by
      dsimp only [f]; simp only [IsUnit.neg_iff, chi155_even.eval_neg]
    have hdir : IsDirichletType (f k) := by
      rw [isDirichletType_iff]; intro x hx; exact ite_eq_right_iff.mpr fun h ↦ absurd h hx
    refine ⟨heven, hdir, ?_, ?_, ?_⟩
    · rw [isAlgebraicValued_iff]; intro x; dsimp only [f]; split_ifs with hx
      · have hcop : x.val.Coprime 155 :=
          (ZMod.isUnit_iff_coprime x.val 155).mp ((ZMod.natCast_zmod_val x).symm ▸ hx)
        rw [← ZMod.natCast_zmod_val x]
        rcases chi155_eq_one_or_neg_one_of_coprime hcop with hc | hc <;> rw [hc]
        · simpa using isAlgebraic_natCast (R := ℚ) (A := ℂ) k
        · exact ((isAlgebraic_natCast (R := ℚ) (A := ℂ) k).sub isAlgebraic_one).add
            isAlgebraic_one.neg
      · exact isAlgebraic_zero
    · rw [isConstOnUnits_iff]; rintro ⟨c, hc⟩
      have h1 := hc 1 isUnit_one
      have h2u : IsUnit (2 : ZMod 155) := (ZMod.isUnit_iff_coprime 2 155).mpr (by decide)
      have h2 := hc 2 h2u
      have hchi2 : chi155 (2 : ZMod 155) = -1 := by
        simpa [Nat.cast_two] using
          (chi155_apply_nat_of_coprime (a := 2) (by decide)).trans
            (by simpa [Nat.cast_two] using chi0Mod5_apply_two)
      simp only [f, isUnit_one, h2u, ↓reduceIte, chi155.map_one, hchi2] at h1 h2
      have h2eq : (2 : ℂ) = 0 := by linear_combination h1 - h2
      norm_num at h2eq
    · rw [eq_8eq9_q_ge_three (by decide : 3 ≤ 155) heven hdir, neg_eq_zero]
      have hL := deriv_LFunction_zero_chi155
      rw [eq_8eq9_q_ge_three (by decide : 3 ≤ 155) chi155_even.to_fun
        (IsDirichletType.of_dirichletCharacter chi155), neg_eq_zero] at hL
      have hsum_sin : ∑ s ∈ halfCoprimeSet 155,
          (Real.log (2 * Real.sin (s * Real.pi / (155 : ℕ))) : ℂ) = 0 := by
        exact_mod_cast sum_log_two_sin_half_155
      have hsplit : ∑ s ∈ halfCoprimeSet 155,
            f k s * (Real.log (2 * Real.sin (s * Real.pi / (155 : ℕ))) : ℂ) =
          ∑ s ∈ halfCoprimeSet 155,
            (((k : ℂ) - 1) * (Real.log (2 * Real.sin (s * Real.pi / (155 : ℕ))) : ℂ) +
              chi155 s * (Real.log (2 * Real.sin (s * Real.pi / (155 : ℕ))) : ℂ)) :=
        Finset.sum_congr rfl fun s hs ↦ by
          have hsu : IsUnit (s : ZMod 155) :=
            (ZMod.isUnit_iff_coprime s 155).mpr (mem_halfCoprimeSet.mp hs).2.2
          simp only [f, hsu, ↓reduceIte, add_mul]
      rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_sin, hL, mul_zero, zero_add]

end Papers.arxiv_2408_13737
