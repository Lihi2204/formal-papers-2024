module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Nurdagül Anbar, Sadmir Kudin, Wilfried Meidl,
Enes Pasalic, and Alexandr Polujan, "Vectorial Negabent Concepts: Similarities, Differences, and
Generalizations", arXiv:2402.05677 (v1), https://arxiv.org/abs/2402.05677. Original paper copyright
(c) 2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2402_05677.BalancedRDS

import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# `2`-Power Cyclotomic Basis, Balancedness over `ℤ_{2^k}`, and Norm-`2^m` Rigidity

This module develops the `2`-power cyclotomic basis, the character criterion for balancedness
over `ZMod (2 ^ k)`, Galois norm invariance under odd multipliers, and norm-`2^m` rigidity in
`ℤ[ζ_{2^k}]` used in Sections 3 and 4 of `arXiv:2402.05677v1`:

1. **`2`-power roots of unity and `ℚ`-linear independence**: `zetaTwoPow k = exp(2πi / 2^k)`,
   its primitive root property `isPrimitiveRoot_zetaTwoPow`, power relations, evaluation against
   `ZMod.stdAddChar`, and `ℚ`-linear independence of `{1, ζ_{2^k}, …, ζ_{2^k}^{2^{k-1}-1}}`.
2. **Character criterion for balancedness over `ℤ_{2^k}`**:
   `isBalanced_iff_sum_stdAddChar_eq_zero` and `isBalanced_iff_sum_zetaTwoPow_pow_eq_zero`.
3. **Galois odd-multiplier invariance and norm-`2^m` cyclotomic rigidity**:
   `norm_sq_sum_neg_one_pow_mul_stdAddChar_mul_unit_iff`,
   `exists_eq_two_pow_mul_stdAddChar_of_norm_eq`, and
   `exists_sum_neg_one_pow_mul_stdAddChar_eq_two_pow_mul`.

## Main declarations

* `zetaTwoPow`, `zetaTwoPow_def`, `isPrimitiveRoot_zetaTwoPow`, `zetaTwoPow_pow_two_pow`,
  `zetaTwoPow_zero`, `zetaTwoPow_one`, `zetaTwoPow_two`, `zetaTwoPow_pow_half`,
  `zetaTwoPow_pow_quarter`, `zetaTwoPow_pow_val_eq_stdAddChar`,
  `zetaTwoPow_pow_val_mul_val_eq_stdAddChar`, `stdAddChar_two_apply`,
  `linearIndependent_zetaTwoPow_pow`: `2`-power roots of unity and cyclotomic power basis.
* `isBalanced_iff_sum_stdAddChar_eq_zero`, `isBalanced_iff_sum_zetaTwoPow_pow_eq_zero`:
  character criterion for balanced maps into `ZMod (2 ^ k)`.
* `norm_sq_sum_neg_one_pow_mul_stdAddChar_mul_unit_iff`,
  `exists_eq_two_pow_mul_stdAddChar_of_norm_eq`,
  `exists_sum_neg_one_pow_mul_stdAddChar_eq_two_pow_mul`: Galois multiplier invariance and
  norm-`2^m` rigidity in `ℤ[ζ_{2^k}]`.

## Source correspondence

* Section 3 (`\label{sec3}`, lines 385–391): `zetaTwoPow`,
  `zetaTwoPow_pow_val_eq_stdAddChar`, `zetaTwoPow_pow_val_mul_val_eq_stdAddChar`,
  `stdAddChar_two_apply`.
* Section 3.1, `\label{balanced}` (lines 742–791): `linearIndependent_zetaTwoPow_pow`,
  `isBalanced_iff_sum_stdAddChar_eq_zero`, `isBalanced_iff_sum_zetaTwoPow_pow_eq_zero`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2402_05677

open Finset

/-! ### 4. `2`-Power Cyclotomic Basis, Balancedness over `ℤ_{2^k}`, and Norm-`2^m` Rigidity -/


/-- The canonical complex `2^k`-th root of unity `ζ_{2^k} = exp(2πi / 2^k)`. -/
noncomputable def zetaTwoPow (k : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (2 ^ k : ℂ))

theorem zetaTwoPow_def (k : ℕ) :
    zetaTwoPow k = Complex.exp (2 * Real.pi * Complex.I / (2 ^ k : ℂ)) := rfl

/-- `zetaTwoPow k` is a primitive `2^k`-th root of unity in `ℂ`. -/
theorem isPrimitiveRoot_zetaTwoPow (k : ℕ) : IsPrimitiveRoot (zetaTwoPow k) (2 ^ k) := by
  simpa only [zetaTwoPow, Nat.cast_pow, Nat.cast_ofNat] using
    Complex.isPrimitiveRoot_exp (2 ^ k) (by positivity)

/-- Raising `zetaTwoPow k` to `2 ^ j` for `j ≤ k` yields `zetaTwoPow (k - j)`. -/
theorem zetaTwoPow_pow_two_pow {j k : ℕ} (hjk : j ≤ k) :
    zetaTwoPow k ^ (2 ^ j) = zetaTwoPow (k - j) := by
  rw [zetaTwoPow, ← Complex.exp_nat_mul, zetaTwoPow]
  congr 1
  have hpow : (2 : ℂ) ^ k = (2 : ℂ) ^ j * (2 : ℂ) ^ (k - j) := by
    rw [← pow_add, Nat.add_sub_of_le hjk]
  have hj0 : (2 : ℂ) ^ j ≠ 0 := pow_ne_zero j two_ne_zero
  rw [hpow, Nat.cast_pow, Nat.cast_ofNat, ← mul_div_assoc, mul_div_mul_left _ _ hj0]

@[simp]
theorem zetaTwoPow_zero : zetaTwoPow 0 = 1 := by
  simpa using (isPrimitiveRoot_zetaTwoPow 0).pow_eq_one

@[simp]
theorem zetaTwoPow_one : zetaTwoPow 1 = -1 := by
  rw [zetaTwoPow, show 2 * (Real.pi : ℂ) * Complex.I / (2 ^ 1 : ℂ) = Real.pi * Complex.I by ring,
    Complex.exp_pi_mul_I]

@[simp]
theorem zetaTwoPow_two : zetaTwoPow 2 = Complex.I := by
  rw [zetaTwoPow, show 2 * (Real.pi : ℂ) * Complex.I / (2 ^ 2 : ℂ) = Real.pi / 2 * Complex.I by
    ring, Complex.exp_pi_div_two_mul_I]

/-- For `1 ≤ k`, `(zetaTwoPow k) ^ (2 ^ (k - 1)) = -1`. -/
theorem zetaTwoPow_pow_half {k : ℕ} (hk : 1 ≤ k) :
    zetaTwoPow k ^ (2 ^ (k - 1)) = -1 := by
  rw [zetaTwoPow_pow_two_pow (Nat.sub_le k 1), Nat.sub_sub_self hk, zetaTwoPow_one]

/-- For `2 ≤ k`, `(zetaTwoPow k) ^ (2 ^ (k - 2)) = Complex.I`. -/
theorem zetaTwoPow_pow_quarter {k : ℕ} (hk : 2 ≤ k) :
    zetaTwoPow k ^ (2 ^ (k - 2)) = Complex.I := by
  rw [zetaTwoPow_pow_two_pow (Nat.sub_le k 2), Nat.sub_sub_self hk, zetaTwoPow_two]

/-- Natural-number powers of `zetaTwoPow k` agree with `ZMod.stdAddChar` on `ZMod (2 ^ k)`. -/
theorem zetaTwoPow_pow_eq_stdAddChar_natCast (k n : ℕ) :
    zetaTwoPow k ^ n = ZMod.stdAddChar (n : ZMod (2 ^ k)) := by
  have h := ZMod.stdAddChar_coe (N := 2 ^ k) (n : ℤ)
  rw [Int.cast_natCast] at h
  rw [h, zetaTwoPow, ← Complex.exp_nat_mul]; congr 1; push_cast; ring

/-- Evaluating `zetaTwoPow k` at `t.val` recovers `ZMod.stdAddChar t`. -/
theorem zetaTwoPow_pow_val_eq_stdAddChar {k : ℕ} (t : ZMod (2 ^ k)) :
    zetaTwoPow k ^ t.val = ZMod.stdAddChar t := by
  rw [zetaTwoPow_pow_eq_stdAddChar_natCast, ZMod.natCast_zmod_val]

/-- Evaluating `zetaTwoPow k` at `c.val * x.val` recovers `ZMod.stdAddChar (c * x)`. -/
theorem zetaTwoPow_pow_val_mul_val_eq_stdAddChar {k : ℕ} (c x : ZMod (2 ^ k)) :
    zetaTwoPow k ^ (c.val * x.val) = ZMod.stdAddChar (c * x) := by
  rw [zetaTwoPow_pow_eq_stdAddChar_natCast, Nat.cast_mul, ZMod.natCast_zmod_val,
    ZMod.natCast_zmod_val]

/-- On `ZMod 2`, the canonical additive character evaluates to `(-1) ^ z.val`. -/
theorem stdAddChar_two_apply (z : ZMod 2) : ZMod.stdAddChar z = (-1 : ℂ) ^ z.val := by
  simpa only [zetaTwoPow_one] using (zetaTwoPow_pow_val_eq_stdAddChar (k := 1) z).symm

/-- For `1 ≤ k`, the powers `1, ζ_{2^k}, …, ζ_{2^k}^{2^{k-1} - 1}` are `ℚ`-linearly independent in
`ℂ`. -/
theorem linearIndependent_zetaTwoPow_pow {k : ℕ} (hk : 1 ≤ k) :
    LinearIndependent ℚ (fun i : Fin (2 ^ (k - 1)) ↦ (zetaTwoPow k) ^ i.val) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let d : ℕ := 2 ^ (k - 1)
  have hd : 0 < d := by positivity
  let P : Polynomial ℚ := ∑ i : Fin d, Polynomial.C (c i) * Polynomial.X ^ i.val
  have hcoeff : ∀ i : Fin d, P.coeff i.val = c i := fun i ↦ by simp [P, ← Fin.ext_iff]
  have haeval : Polynomial.aeval (zetaTwoPow k) P = 0 := by simpa [P, d, Algebra.smul_def] using hc
  have hdvd : Polynomial.cyclotomic (2 ^ k) ℚ ∣ P := by
    rw [Polynomial.cyclotomic_eq_minpoly_rat (isPrimitiveRoot_zetaTwoPow k) (by positivity)]
    exact minpoly.dvd ℚ (zetaTwoPow k) haeval
  have hdeg_cyc : (Polynomial.cyclotomic (2 ^ k) ℚ).natDegree = d := by
    rw [Polynomial.natDegree_cyclotomic, Nat.totient_prime_pow Nat.prime_two hk]; simp [d]
  have hP0 : P = 0 := by
    by_contra hne
    have hle : d ≤ P.natDegree := hdeg_cyc ▸ Polynomial.natDegree_le_of_dvd hdvd hne
    have hlt : P.natDegree ≤ d - 1 := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ by
      rw [show P.coeff m = ∑ i : Fin d, (if m = i.val then c i else 0) by simp [P]]
      exact Finset.sum_eq_zero fun i _ ↦ by simp [show m ≠ i.val by omega]
    omega
  exact fun i ↦ by rw [← hcoeff i, hP0, Polynomial.coeff_zero]



/-- **Character criterion for balancedness over `ℤ_{2^k}`**: a map
`g : α → ZMod (2 ^ k)` on a finite type `α` is balanced if and only if
`∑ y : α, ZMod.stdAddChar (c * g y) = 0` for every nonzero `c : ZMod (2 ^ k)`. -/
theorem isBalanced_iff_sum_stdAddChar_eq_zero {α : Type*} [Fintype α] {k : ℕ}
    (g : α → ZMod (2 ^ k)) :
    IsBalanced g ↔ ∀ c : ZMod (2 ^ k), c ≠ 0 → ∑ y : α, ZMod.stdAddChar (c * g y) = 0 := by
  rw [isBalanced_iff_sum_addChar_eq_zero]
  have hbij : Function.Bijective (ZMod.stdAddChar (N := 2 ^ k)).mulShift :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨AddChar.to_mulShift_inj_of_isPrimitive (ZMod.isPrimitive_stdAddChar (2 ^ k)),
        AddChar.card_eq.symm⟩
  rw [hbij.surjective.forall]
  refine forall_congr' fun c ↦ ?_
  have hc_iff : (ZMod.stdAddChar (N := 2 ^ k)).mulShift c ≠ 1 ↔ c ≠ 0 :=
    ⟨fun h hc0 ↦ h (hc0 ▸ AddChar.mulShift_zero _),
      fun hc ↦ ZMod.isPrimitive_stdAddChar (2 ^ k) hc⟩
  rw [hc_iff]
  rfl

/-- `zetaTwoPow` power formulation of `\label{balanced}`. -/
theorem isBalanced_iff_sum_zetaTwoPow_pow_eq_zero {α : Type*} [Fintype α] {k : ℕ}
    (g : α → ZMod (2 ^ k)) :
    IsBalanced g ↔
      ∀ c : ZMod (2 ^ k), c ≠ 0 → ∑ y : α, zetaTwoPow k ^ (c.val * (g y).val) = 0 := by
  simp_rw [zetaTwoPow_pow_val_mul_val_eq_stdAddChar]
  exact isBalanced_iff_sum_stdAddChar_eq_zero g



private lemma star_stdAddChar_twoPow {k : ℕ} (t : ZMod (2 ^ k)) :
    star (ZMod.stdAddChar t) = ZMod.stdAddChar (-t) := by
  have hnorm : ‖ZMod.stdAddChar t‖ = 1 := by
    rw [← zetaTwoPow_pow_val_eq_stdAddChar, norm_pow,
      Complex.norm_eq_one_of_pow_eq_one (isPrimitiveRoot_zetaTwoPow k).pow_eq_one (by positivity),
      one_pow]
  have h1 : ZMod.stdAddChar t * star (ZMod.stdAddChar t) = 1 := by
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm, one_pow,
      Complex.ofReal_one]
  have h2 : ZMod.stdAddChar t * ZMod.stdAddChar (-t) = 1 := by
    rw [← ZMod.stdAddChar.map_add_eq_mul, add_neg_cancel, ZMod.stdAddChar.map_zero_eq_one]
  have hne : ZMod.stdAddChar t ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hnorm; norm_num at hnorm
  exact mul_left_cancel₀ hne (h1.trans h2.symm)

/-- **Galois odd-multiplier norm-square invariance**: for any `φ : α → ZMod 2`,
`g : α → ZMod (2 ^ k)`, unit `c : ZMod (2 ^ k)`, and `N : ℕ`, multiplying `g` by `c` preserves the
condition `‖∑ x : α, (-1) ^ (φ x).val * ZMod.stdAddChar (g x)‖ ^ 2 = N`. -/
theorem norm_sq_sum_neg_one_pow_mul_stdAddChar_mul_unit_iff
    {α : Type*} [Fintype α] {k : ℕ} (φ : α → ZMod 2) (g : α → ZMod (2 ^ k))
    {c : ZMod (2 ^ k)} (hc : IsUnit c) {N : ℕ} :
    ‖∑ x : α, (-1 : ℂ) ^ (φ x).val * ZMod.stdAddChar (c * g x)‖ ^ 2 = (N : ℝ) ↔
      ‖∑ x : α, (-1 : ℂ) ^ (φ x).val * ZMod.stdAddChar (g x)‖ ^ 2 = (N : ℝ) := by
  let ζ : ℂ := zetaTwoPow k
  let ζ' : ℂ := ζ ^ c.val
  have hζ : IsPrimitiveRoot ζ (2 ^ k) := isPrimitiveRoot_zetaTwoPow k
  have hζ' : IsPrimitiveRoot ζ' (2 ^ k) :=
    hζ.pow_of_coprime c.val (hc.unit_spec ▸ ZMod.val_coe_unit_coprime hc.unit)
  have hmin : minpoly ℚ ζ' = minpoly ℚ ζ := by
    rw [← Polynomial.cyclotomic_eq_minpoly_rat hζ' (by positivity),
      ← Polynomial.cyclotomic_eq_minpoly_rat hζ (by positivity)]
  let P : Polynomial ℚ := ∑ x : α, (-1 : Polynomial ℚ) ^ (φ x).val * Polynomial.X ^ (g x).val
  let Q : Polynomial ℚ := ∑ x : α, (-1 : Polynomial ℚ) ^ (φ x).val * Polynomial.X ^ (-g x).val
  let R : Polynomial ℚ := P * Q - Polynomial.C (N : ℚ)
  let S₁ : ℂ := ∑ x : α, (-1 : ℂ) ^ (φ x).val * ZMod.stdAddChar (g x)
  let Sc : ℂ := ∑ x : α, (-1 : ℂ) ^ (φ x).val * ZMod.stdAddChar (c * g x)
  have haevalP₁ : Polynomial.aeval ζ P = S₁ := by
    simp [P, S₁, ζ, zetaTwoPow_pow_val_eq_stdAddChar]
  have haevalQ₁ : Polynomial.aeval ζ Q = star S₁ := by
    dsimp only [S₁]; rw [star_sum]
    simp only [Q, map_sum, map_mul, map_pow, map_neg, map_one, Polynomial.aeval_X]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [star_mul, star_pow, star_neg, star_one, star_stdAddChar_twoPow,
      ← zetaTwoPow_pow_val_eq_stdAddChar, mul_comm]
  have haevalPc : Polynomial.aeval ζ' P = Sc := by
    simp only [P, Sc, ζ', ζ, map_sum, map_mul, map_pow, map_neg, map_one, Polynomial.aeval_X,
      ← pow_mul, zetaTwoPow_pow_val_mul_val_eq_stdAddChar]
  have haevalQc : Polynomial.aeval ζ' Q = star Sc := by
    dsimp only [Sc]; rw [star_sum]
    simp only [Q, ζ', ζ, map_sum, map_mul, map_pow, map_neg, map_one, Polynomial.aeval_X,
      ← pow_mul, zetaTwoPow_pow_val_mul_val_eq_stdAddChar]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [star_mul, star_pow, star_neg, star_one, star_stdAddChar_twoPow, mul_neg, mul_comm]
  have hnorm_iff : ∀ z : ℂ, ‖z‖ ^ 2 = (N : ℝ) ↔ z * star z = (N : ℂ) := fun z ↦ by
    rw [← Complex.ofReal_inj, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.ofReal_natCast]
  calc
    ‖Sc‖ ^ 2 = (N : ℝ) ↔ Sc * star Sc = (N : ℂ) := hnorm_iff Sc
    _ ↔ Polynomial.aeval ζ' R = 0 := by simp [R, haevalPc, haevalQc, sub_eq_zero]
    _ ↔ minpoly ℚ ζ' ∣ R := minpoly.dvd_iff.symm
    _ ↔ minpoly ℚ ζ ∣ R := by rw [hmin]
    _ ↔ Polynomial.aeval ζ R = 0 := minpoly.dvd_iff
    _ ↔ S₁ * star S₁ = (N : ℂ) := by simp [R, haevalP₁, haevalQ₁, sub_eq_zero]
    _ ↔ ‖S₁‖ ^ 2 = (N : ℝ) := (hnorm_iff S₁).symm

section CyclotomicRigidity

private lemma mem_adjoin_int_zetaTwoPow_iff {k : ℕ} (hk : 1 ≤ k) (x : ℂ) :
    x ∈ Algebra.adjoin ℤ ({zetaTwoPow k} : Set ℂ) ↔
      ∃ A : Fin (2 ^ (k - 1)) → ℤ,
        x = ∑ i : Fin (2 ^ (k - 1)), (A i : ℂ) * zetaTwoPow k ^ i.val := by
  let d : ℕ := 2 ^ (k - 1)
  have hd : 0 < d := by positivity
  let ζ : ℂ := zetaTwoPow k
  constructor
  · intro hx
    let M : Submodule ℤ ℂ := Submodule.span ℤ (Set.range fun i : Fin d ↦ ζ ^ i.val)
    have h1M : (1 : ℂ) ∈ M :=
      (pow_zero ζ : ζ ^ (⟨0, hd⟩ : Fin d).val = 1) ▸ Submodule.subset_span ⟨⟨0, hd⟩, rfl⟩
    have hmul_ζ : ∀ y ∈ M, ζ * y ∈ M := fun y hy ↦ by
      refine Submodule.span_induction ?_ (by simp)
        (fun a b _ _ ha hb ↦ by rw [mul_add]; exact M.add_mem ha hb)
        (fun n a _ ha ↦ by rw [mul_smul_comm]; exact M.smul_mem n ha) hy
      rintro _ ⟨i, rfl⟩
      rw [← pow_succ']
      by_cases hi : i.val + 1 < d
      · exact Submodule.subset_span ⟨⟨i.val + 1, hi⟩, rfl⟩
      · rw [show i.val + 1 = d by omega, zetaTwoPow_pow_half hk]
        exact M.neg_mem h1M
    have hpow_mul : ∀ (n : ℕ) {y : ℂ}, y ∈ M → ζ ^ n * y ∈ M := by
      intro n
      induction n with
      | zero => intro y hy; simpa using hy
      | succ n ih => intro y hy; rw [pow_succ', mul_assoc]; exact hmul_ζ _ (ih hy)
    have hmulM : ∀ {u v : ℂ}, u ∈ M → v ∈ M → u * v ∈ M := fun hu hv ↦ by
      refine Submodule.span_induction ?_ (by simp)
        (fun a b _ _ ha hb ↦ by rw [add_mul]; exact M.add_mem ha hb)
        (fun n a _ ha ↦ by rw [smul_mul_assoc]; exact M.smul_mem n ha) hu
      rintro _ ⟨i, rfl⟩
      exact hpow_mul i.val hv
    have hxM : x ∈ M := by
      refine Algebra.adjoin_induction ?_
        (fun r ↦ by simpa [Algebra.algebraMap_eq_smul_one] using M.smul_mem r h1M)
        (fun _ _ _ _ ha hb ↦ M.add_mem ha hb) (fun _ _ _ _ ha hb ↦ hmulM ha hb) hx
      rintro _ rfl
      simpa using hmul_ζ 1 h1M
    rcases Finsupp.mem_span_range_iff_exists_finsupp.mp hxM with ⟨f, rfl⟩
    refine ⟨fun i ↦ f i, ?_⟩
    rw [Finsupp.sum_fintype]
    · simp only [zsmul_eq_mul]; rfl
    · exact fun _ ↦ zero_smul ℤ _
  · rintro ⟨A, rfl⟩
    exact Subalgebra.sum_mem _ fun i _ ↦ Subalgebra.mul_mem _ (algebraMap_mem _ (A i))
      (Subalgebra.pow_mem _ (Algebra.self_mem_adjoin_singleton ℤ ζ) i.val)

private lemma int_coeff_zetaTwoPow_unique {k : ℕ} (hk : 1 ≤ k)
    {A B : Fin (2 ^ (k - 1)) → ℤ}
    (hAB : ∑ i : Fin (2 ^ (k - 1)), (A i : ℂ) * zetaTwoPow k ^ i.val =
      ∑ i : Fin (2 ^ (k - 1)), (B i : ℂ) * zetaTwoPow k ^ i.val) :
    A = B := by
  have hli := Fintype.linearIndependent_iff.mp (linearIndependent_zetaTwoPow_pow hk)
  have hterm : ∀ i : Fin (2 ^ (k - 1)),
      (((A i - B i : ℤ) : ℚ) • zetaTwoPow k ^ i.val : ℂ) =
        (A i : ℂ) * zetaTwoPow k ^ i.val - (B i : ℂ) * zetaTwoPow k ^ i.val := fun i ↦ by
    simp [Algebra.smul_def, sub_mul]
  have h0 : ∑ i : Fin (2 ^ (k - 1)), ((A i - B i : ℤ) : ℚ) • zetaTwoPow k ^ i.val = 0 := by
    simp_rw [hterm, Finset.sum_sub_distrib, hAB, sub_self]
  ext i
  have hi : A i - B i = 0 := Int.cast_eq_zero.mp (hli _ h0 i)
  omega

private lemma intCast_eq_sum_zetaTwoPow (k : ℕ) (m : ℤ) :
    ∃ E : Fin (2 ^ (k - 1)) → ℤ,
      (∑ i : Fin (2 ^ (k - 1)), (E i : ℂ) * zetaTwoPow k ^ i.val = (m : ℂ)) ∧
        (∑ i : Fin (2 ^ (k - 1)), E i = m) := by
  have hd : 0 < 2 ^ (k - 1) := by positivity
  let i₀ : Fin (2 ^ (k - 1)) := ⟨0, hd⟩
  refine ⟨fun i ↦ if i = i₀ then m else 0, ?_, by simp⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
    Finset.sum_eq_zero fun i hi ↦ by
      dsimp only; rw [ite_eq_right_iff.mpr fun h ↦ ((Finset.mem_erase.mp hi).1 h).elim]; simp]
  simp [i₀]

private lemma one_sub_zetaTwoPow_telescoping {k : ℕ} (hk : 1 ≤ k) (s : ℕ → ℤ)
    (hs : s (2 ^ (k - 1)) = -s 0) :
    (1 - zetaTwoPow k) *
        (∑ i : Fin (2 ^ (k - 1)), (s (i.val + 1) : ℂ) * zetaTwoPow k ^ i.val) =
      ∑ i : Fin (2 ^ (k - 1)), ((s (i.val + 1) - s i.val : ℤ) : ℂ) * zetaTwoPow k ^ i.val := by
  have hd : 0 < 2 ^ (k - 1) := by positivity
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ (s (j + 1) : ℂ) * zetaTwoPow k ^ j),
    Fin.sum_univ_eq_sum_range (fun j ↦ ((s (j + 1) - s j : ℤ) : ℂ) * zetaTwoPow k ^ j),
    sub_mul, one_mul, Finset.mul_sum]
  have hpow : ∀ j : ℕ, zetaTwoPow k * ((s (j + 1) : ℂ) * zetaTwoPow k ^ j) =
      (s (j + 1) : ℂ) * zetaTwoPow k ^ (j + 1) :=
    fun j ↦ by rw [mul_left_comm, ← pow_succ']
  simp_rw [hpow, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]
  congr 1
  have hdm1 : 2 ^ (k - 1) - 1 + 1 = 2 ^ (k - 1) := Nat.sub_add_cancel hd
  rw [← hdm1, Finset.sum_range_succ (fun j ↦ (s (j + 1) : ℂ) * zetaTwoPow k ^ (j + 1)) _,
    Finset.sum_range_succ' (fun j ↦ (s j : ℂ) * zetaTwoPow k ^ j) _, hdm1]
  have hend : (s (2 ^ (k - 1)) : ℂ) * zetaTwoPow k ^ (2 ^ (k - 1)) =
      (s 0 : ℂ) * zetaTwoPow k ^ 0 := by
    rw [hs, zetaTwoPow_pow_half hk, pow_zero]; push_cast; ring
  linear_combination hend

private lemma exists_one_sub_zetaTwoPow_mul_iff {k : ℕ} (hk : 1 ≤ k)
    (A : Fin (2 ^ (k - 1)) → ℤ) :
    (∃ w ∈ Algebra.adjoin ℤ ({zetaTwoPow k} : Set ℂ),
        ∑ i : Fin (2 ^ (k - 1)), (A i : ℂ) * zetaTwoPow k ^ i.val =
          (1 - zetaTwoPow k) * w) ↔
      2 ∣ ∑ i : Fin (2 ^ (k - 1)), A i := by
  let d : ℕ := 2 ^ (k - 1)
  have hd : 0 < d := by positivity
  constructor
  · rintro ⟨w, hw, hw_eq⟩
    rcases (mem_adjoin_int_zetaTwoPow_iff hk w).mp hw with ⟨B, rfl⟩
    let lastIdx : Fin d := ⟨d - 1, Nat.sub_lt hd zero_lt_one⟩
    let s : ℕ → ℤ := fun j ↦
      if j = 0 then -B lastIdx else if h : j - 1 < d then B ⟨j - 1, h⟩ else 0
    have hs0 : s 0 = -B lastIdx := by simp [s]
    have hsd : s d = B lastIdx := by simp [s, hd.ne', Nat.sub_lt hd zero_lt_one, lastIdx]
    have hs_end : s d = -s 0 := by rw [hsd, hs0, neg_neg]
    have hs_succ : ∀ i : Fin d, s (i.val + 1) = B i := fun i ↦ by simp [s, i.isLt]
    have htele := one_sub_zetaTwoPow_telescoping hk s hs_end
    have hLHS : ∑ i : Fin d, (s (i.val + 1) : ℂ) * zetaTwoPow k ^ i.val =
        ∑ i : Fin d, (B i : ℂ) * zetaTwoPow k ^ i.val := by simp_rw [hs_succ]
    rw [hLHS] at htele; rw [htele] at hw_eq
    have hAeq := int_coeff_zetaTwoPow_unique hk hw_eq
    refine ⟨B lastIdx, ?_⟩
    rw [hAeq, Fin.sum_univ_eq_sum_range (fun j ↦ s (j + 1) - s j),
      Finset.sum_range_sub (fun j ↦ s j) d, hsd, hs0]; ring
  · rintro ⟨c, hc⟩
    let A' : ℕ → ℤ := fun j ↦ if h : j < d then A ⟨j, h⟩ else 0
    let s : ℕ → ℤ := fun j ↦ (∑ r ∈ Finset.range j, A' r) - c
    have hs0 : s 0 = -c := by simp [s]
    have hsd : s d = c := by
      have hrange : ∑ r ∈ Finset.range d, A' r = ∑ i : Fin d, A i := by
        rw [← Fin.sum_univ_eq_sum_range A']
        exact Finset.sum_congr rfl fun i _ ↦ by simp [A', i.isLt]
      dsimp only [s]; rw [hrange, hc]; ring
    have hs_end : s d = -s 0 := by rw [hsd, hs0, neg_neg]
    have hdiff : ∀ i : Fin d, s (i.val + 1) - s i.val = A i := fun i ↦ by
      simp [s, Finset.sum_range_succ, A', i.isLt]
    let w : ℂ := ∑ i : Fin d, (s (i.val + 1) : ℂ) * zetaTwoPow k ^ i.val
    refine ⟨w, (mem_adjoin_int_zetaTwoPow_iff hk w).mpr ⟨fun i ↦ s (i.val + 1), rfl⟩, ?_⟩
    have htele := (one_sub_zetaTwoPow_telescoping hk s hs_end).symm
    simp_rw [hdiff] at htele; exact htele

private lemma pi_dvd_mul_or {k : ℕ} (hk : 1 ≤ k) {x y : ℂ}
    (hx : x ∈ Algebra.adjoin ℤ ({zetaTwoPow k} : Set ℂ))
    (hy : y ∈ Algebra.adjoin ℤ ({zetaTwoPow k} : Set ℂ))
    (hxy : ∃ u ∈ Algebra.adjoin ℤ ({zetaTwoPow k} : Set ℂ), x * y = (1 - zetaTwoPow k) * u) :
    (∃ u ∈ Algebra.adjoin ℤ ({zetaTwoPow k} : Set ℂ), x = (1 - zetaTwoPow k) * u) ∨
      (∃ u ∈ Algebra.adjoin ℤ ({zetaTwoPow k} : Set ℂ), y = (1 - zetaTwoPow k) * u) := by
  let R := Algebra.adjoin ℤ ({zetaTwoPow k} : Set ℂ)
  have hζR : zetaTwoPow k ∈ R := Algebra.self_mem_adjoin_singleton ℤ _
  rcases (mem_adjoin_int_zetaTwoPow_iff hk x).mp hx with ⟨A, rfl⟩
  rcases (mem_adjoin_int_zetaTwoPow_iff hk y).mp hy with ⟨B, rfl⟩
  have hcong : ∀ C : Fin (2 ^ (k - 1)) → ℤ,
      ∃ q ∈ R, ∑ i : Fin (2 ^ (k - 1)), (C i : ℂ) * zetaTwoPow k ^ i.val =
        (∑ i : Fin (2 ^ (k - 1)), C i : ℤ) + (1 - zetaTwoPow k) * q := fun C ↦ by
    have hpow : ∀ n : ℕ, ∃ g ∈ R, 1 - zetaTwoPow k ^ n = (1 - zetaTwoPow k) * g := fun n ↦
      ⟨∑ r ∈ Finset.range n, zetaTwoPow k ^ r, R.sum_mem fun r _ ↦ R.pow_mem hζR r, by
        have hgeom := mul_geom_sum (zetaTwoPow k) n; linear_combination hgeom⟩
    choose g hgR hg_eq using hpow
    refine ⟨-∑ i : Fin (2 ^ (k - 1)), (C i : ℂ) * g i.val,
      R.neg_mem (R.sum_mem fun i _ ↦ R.mul_mem (algebraMap_mem _ (C i)) (hgR i.val)), ?_⟩
    rw [Int.cast_sum, mul_neg, Finset.mul_sum]
    have hpt : ∀ i : Fin (2 ^ (k - 1)), (C i : ℂ) * zetaTwoPow k ^ i.val =
        (C i : ℂ) - (1 - zetaTwoPow k) * ((C i : ℂ) * g i.val) :=
      fun i ↦ by linear_combination -(C i : ℂ) * hg_eq i.val
    simp_rw [hpt, Finset.sum_sub_distrib]; ring
  rcases hcong A with ⟨qx, hqxR, hqx⟩
  rcases hcong B with ⟨qy, hqyR, hqy⟩
  rcases hxy with ⟨u, huR, hxy_eq⟩
  let SA : ℤ := ∑ i : Fin (2 ^ (k - 1)), A i
  let SB : ℤ := ∑ i : Fin (2 ^ (k - 1)), B i
  have hπR : 1 - zetaTwoPow k ∈ R := R.sub_mem R.one_mem hζR
  have hprod_div : ∃ v ∈ R, ((SA * SB : ℤ) : ℂ) = (1 - zetaTwoPow k) * v := by
    refine ⟨u - ((SA : ℂ) * qy + (SB : ℂ) * qx + (1 - zetaTwoPow k) * qx * qy),
      R.sub_mem huR (R.add_mem (R.add_mem (R.mul_mem (algebraMap_mem _ SA) hqyR)
        (R.mul_mem (algebraMap_mem _ SB) hqxR)) (R.mul_mem (R.mul_mem hπR hqxR) hqyR)), ?_⟩
    rw [hqx, hqy] at hxy_eq
    rw [Int.cast_mul]; dsimp only [SA, SB]; linear_combination hxy_eq
  rcases intCast_eq_sum_zetaTwoPow k (SA * SB) with ⟨M, hM_sum, hM_int⟩
  have hdvd_prod : 2 ∣ SA * SB := by
    rw [← hM_int, ← exists_one_sub_zetaTwoPow_mul_iff hk M, hM_sum]; exact hprod_div
  rcases Int.Prime.dvd_mul' Nat.prime_two hdvd_prod with hdvdA | hdvdB
  · exact Or.inl ((exists_one_sub_zetaTwoPow_mul_iff hk A).mpr hdvdA)
  · exact Or.inr ((exists_one_sub_zetaTwoPow_mul_iff hk B).mpr hdvdB)

private lemma not_pi_dvd_zetaTwoPow_pow {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    ¬ ∃ u ∈ Algebra.adjoin ℤ ({zetaTwoPow k} : Set ℂ),
        zetaTwoPow k ^ n = (1 - zetaTwoPow k) * u := by
  have hζR : zetaTwoPow k ∈ Algebra.adjoin ℤ ({zetaTwoPow k} : Set ℂ) :=
    Algebra.self_mem_adjoin_singleton ℤ _
  have hnot1 : ¬ ∃ u ∈ Algebra.adjoin ℤ ({zetaTwoPow k} : Set ℂ),
      (1 : ℂ) = (1 - zetaTwoPow k) * u := by
    rintro ⟨u, huR, h1⟩
    rcases intCast_eq_sum_zetaTwoPow k 1 with ⟨E0, hE0_sum, hE0_int⟩
    have hdvd1 : (2 : ℤ) ∣ 1 := by
      rw [← hE0_int, ← exists_one_sub_zetaTwoPow_mul_iff hk E0, hE0_sum]
      exact ⟨u, huR, by simpa using h1⟩
    omega
  induction n with
  | zero => simpa using hnot1
  | succ n ih =>
    intro hsucc
    rw [pow_succ] at hsucc
    rcases pi_dvd_mul_or hk (Subalgebra.pow_mem _ hζR n) hζR hsucc with h | ⟨u, huR, hζ⟩
    · exact ih h
    · exact hnot1 ⟨1 + u, Subalgebra.add_mem _ (Subalgebra.one_mem _) huR,
        by linear_combination hζ⟩

private lemma star_zetaTwoPow_eq {k : ℕ} (hk : 1 ≤ k) :
    star (zetaTwoPow k) = -zetaTwoPow k ^ (2 ^ (k - 1) - 1) := by
  have hd : 0 < 2 ^ (k - 1) := by positivity
  have h1 : zetaTwoPow k * (-zetaTwoPow k ^ (2 ^ (k - 1) - 1)) = 1 := by
    rw [mul_neg, ← pow_succ', Nat.sub_add_cancel hd, zetaTwoPow_pow_half hk, neg_neg]
  have hnorm : ‖zetaTwoPow k‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one (isPrimitiveRoot_zetaTwoPow k).pow_eq_one (by positivity)
  have hconj : zetaTwoPow k * star (zetaTwoPow k) = 1 := by
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm, one_pow,
      Complex.ofReal_one]
  have hne : zetaTwoPow k ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hnorm; norm_num at hnorm
  exact mul_left_cancel₀ hne (hconj.trans h1.symm)

private lemma star_mem_adjoin_int_zetaTwoPow {k : ℕ} (hk : 1 ≤ k) {x : ℂ}
    (hx : x ∈ Algebra.adjoin ℤ ({zetaTwoPow k} : Set ℂ)) :
    star x ∈ Algebra.adjoin ℤ ({zetaTwoPow k} : Set ℂ) := by
  have hζR : zetaTwoPow k ∈ Algebra.adjoin ℤ ({zetaTwoPow k} : Set ℂ) :=
    Algebra.self_mem_adjoin_singleton ℤ _
  rcases (mem_adjoin_int_zetaTwoPow_iff hk x).mp hx with ⟨A, rfl⟩
  rw [star_sum]
  refine Subalgebra.sum_mem _ fun i _ ↦ ?_
  rw [star_mul, star_intCast, star_pow, star_zetaTwoPow_eq hk]
  exact Subalgebra.mul_mem _
    (Subalgebra.pow_mem _ (Subalgebra.neg_mem _ (Subalgebra.pow_mem _ hζR _)) i.val)
    (algebraMap_mem _ (A i))

private lemma star_one_sub_zetaTwoPow {k : ℕ} (hk : 1 ≤ k) :
    star (1 - zetaTwoPow k) = zetaTwoPow k ^ (2 ^ (k - 1) - 1) * (1 - zetaTwoPow k) := by
  have hd : 0 < 2 ^ (k - 1) := by positivity
  rw [star_sub, star_one, star_zetaTwoPow_eq hk, sub_neg_eq_add, mul_sub, mul_one,
    ← pow_succ, Nat.sub_add_cancel hd, zetaTwoPow_pow_half hk, sub_neg_eq_add, add_comm]

private lemma pi_pow_half_mem_two_mul {k : ℕ} (hk : 1 ≤ k) :
    ∃ y ∈ Algebra.adjoin ℤ ({zetaTwoPow k} : Set ℂ),
      (1 - zetaTwoPow k) ^ (2 ^ (k - 1)) = 2 * y := by
  let R := Algebra.adjoin ℤ ({zetaTwoPow k} : Set ℂ)
  let ζ : ℂ := zetaTwoPow k
  have hζR : ζ ∈ R := Algebra.self_mem_adjoin_singleton ℤ ζ
  have hstep : ∀ r : ℕ, ∃ y ∈ R, (1 - ζ) ^ (2 ^ r) = 1 + ζ ^ (2 ^ r) + 2 * y := fun r ↦ by
    induction r with
    | zero => exact ⟨-ζ, R.neg_mem hζR, by simp only [pow_zero, pow_one]; ring⟩
    | succ r ih =>
      rcases ih with ⟨y, hyR, hy⟩
      refine ⟨ζ ^ (2 ^ r) + 2 * (1 + ζ ^ (2 ^ r)) * y + 2 * y ^ 2,
        R.add_mem (R.add_mem (R.pow_mem hζR _)
          (R.mul_mem (R.mul_mem (algebraMap_mem _ (2 : ℤ))
            (R.add_mem R.one_mem (R.pow_mem hζR _))) hyR))
          (R.mul_mem (algebraMap_mem _ (2 : ℤ)) (R.pow_mem hyR 2)), ?_⟩
      rw [pow_succ, pow_mul, hy, pow_mul ζ]; ring
  rcases hstep (k - 1) with ⟨y, hyR, hy⟩
  rw [zetaTwoPow_pow_half hk] at hy
  exact ⟨y, hyR, by linear_combination hy⟩

private lemma two_mem_pi_pow_half_mul :
    ∀ {k : ℕ}, 1 ≤ k →
      ∃ y ∈ Algebra.adjoin ℤ ({zetaTwoPow k} : Set ℂ),
        (2 : ℂ) = (1 - zetaTwoPow k) ^ (2 ^ (k - 1)) * y := by
  intro k hk
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, k = t + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
  induction t with
  | zero => exact ⟨1, Subalgebra.one_mem _, by simp [zetaTwoPow_one]; ring⟩
  | succ t ih =>
    rcases ih (Nat.succ_pos t) with ⟨y₀, hy₀, h2⟩
    let ζ : ℂ := zetaTwoPow (t + 2)
    let R := Algebra.adjoin ℤ ({ζ} : Set ℂ)
    have hζR : ζ ∈ R := Algebra.self_mem_adjoin_singleton ℤ ζ
    have hsq : zetaTwoPow (t + 1) = ζ ^ 2 := by
      simpa [ζ] using (zetaTwoPow_pow_two_pow (j := 1) (k := t + 2) (by omega)).symm
    have hsub : Algebra.adjoin ℤ ({zetaTwoPow (t + 1)} : Set ℂ) ≤ R := by
      rw [Algebra.adjoin_le_iff, Set.singleton_subset_iff, hsq]; exact R.pow_mem hζR 2
    let g : ℂ := ζ * ∑ j ∈ Finset.range (2 ^ (t + 1) - 1), ζ ^ j
    have hgR : g ∈ R := R.mul_mem hζR (R.sum_mem fun j _ ↦ R.pow_mem hζR j)
    have h1sub : 1 - zetaTwoPow (t + 1) = (1 - ζ) ^ 2 * g := by
      have hd : 0 < 2 ^ (t + 1) := by positivity
      have hgeom := mul_geom_sum ζ (2 ^ (t + 1) - 1)
      have hpow : ζ * ζ ^ (2 ^ (t + 1) - 1) = -1 := by
        rw [← pow_succ', Nat.sub_add_cancel hd]
        exact zetaTwoPow_pow_half (k := t + 2) (by omega)
      have hplus : 1 + ζ = (1 - ζ) * g := by
        dsimp only [g]; linear_combination hpow + ζ * hgeom
      rw [hsq]; linear_combination (1 - ζ) * hplus
    refine ⟨g ^ (2 ^ t) * y₀, R.mul_mem (R.pow_mem hgR _) (hsub hy₀), ?_⟩
    simp only [Nat.add_sub_cancel] at h2 ⊢
    change (2 : ℂ) = (1 - ζ) ^ (2 ^ (t + 1)) * (g ^ (2 ^ t) * y₀)
    rw [h2, h1sub, mul_pow, ← pow_mul, show 2 * 2 ^ t = 2 ^ (t + 1) from (pow_succ' 2 t).symm,
      mul_assoc]

private lemma even_coeff_of_norm_sq_eq_four_mul {k : ℕ} (hk : 1 ≤ k)
    {A : Fin (2 ^ (k - 1)) → ℤ} {M : ℕ}
    (hnorm : (∑ i : Fin (2 ^ (k - 1)), (A i : ℂ) * zetaTwoPow k ^ i.val) *
      star (∑ i : Fin (2 ^ (k - 1)), (A i : ℂ) * zetaTwoPow k ^ i.val) = 4 * (M : ℂ)) :
    ∃ B : Fin (2 ^ (k - 1)) → ℤ, ∀ i, A i = 2 * B i := by
  let d : ℕ := 2 ^ (k - 1)
  let ζ : ℂ := zetaTwoPow k
  let π : ℂ := 1 - ζ
  let R := Algebra.adjoin ℤ ({ζ} : Set ℂ)
  have hζR : ζ ∈ R := Algebra.self_mem_adjoin_singleton ℤ ζ
  let z : ℂ := ∑ i : Fin d, (A i : ℂ) * ζ ^ i.val
  have hzR : z ∈ R := (mem_adjoin_int_zetaTwoPow_iff hk z).mpr ⟨A, rfl⟩
  have hπ_ne : π ≠ 0 := fun h0 ↦ by
    have hhalf : ζ ^ d = -1 := zetaTwoPow_pow_half hk
    rw [(sub_eq_zero.mp h0).symm, one_pow] at hhalf; norm_num at hhalf
  rcases two_mem_pi_pow_half_mul hk with ⟨y₀, hy₀R, h2⟩
  have h4M : 4 * (M : ℂ) = π ^ (2 * d) * (y₀ ^ 2 * (M : ℂ)) := by
    rw [show (4 : ℂ) = (2 : ℂ) ^ 2 by norm_num, h2]; ring
  have hyM_R : y₀ ^ 2 * (M : ℂ) ∈ R := R.mul_mem (R.pow_mem hy₀R 2) (algebraMap_mem _ (M : ℤ))
  have hpeel : ∀ n : ℕ, n ≤ d → ∃ w ∈ R, z = π ^ n * w := fun n ↦ by
    induction n with
    | zero => exact fun _ ↦ ⟨z, hzR, by simp⟩
    | succ n ih =>
      intro hnd
      rcases ih (by omega) with ⟨w, hwR, hzw⟩
      have hstar_z : star z = ζ ^ ((d - 1) * n) * π ^ n * star w := by
        rw [hzw, star_mul, star_pow, star_one_sub_zetaTwoPow hk, mul_pow, ← pow_mul]; ring
      have hexp : 2 * n + 1 + (2 * d - 2 * n - 1) = 2 * d := by omega
      have hprod : π ^ (2 * n) * (ζ ^ ((d - 1) * n) * (w * star w)) =
          π ^ (2 * n) * (π * (π ^ (2 * d - 2 * n - 1) * (y₀ ^ 2 * (M : ℂ)))) := by
        calc π ^ (2 * n) * (ζ ^ ((d - 1) * n) * (w * star w))
            = (π ^ n * w) * (ζ ^ ((d - 1) * n) * π ^ n * star w) := by rw [two_mul, pow_add]; ring
          _ = z * star z := by rw [← hzw, ← hstar_z]
          _ = π ^ (2 * n + 1 + (2 * d - 2 * n - 1)) * (y₀ ^ 2 * (M : ℂ)) := by rw [hnorm, h4M, hexp]
          _ = π ^ (2 * n) * (π * (π ^ (2 * d - 2 * n - 1) * (y₀ ^ 2 * (M : ℂ)))) := by
                rw [pow_add, pow_succ]; ring
      have hcancel := mul_left_cancel₀ (pow_ne_zero (2 * n) hπ_ne) hprod
      have hrhsR : π ^ (2 * d - 2 * n - 1) * (y₀ ^ 2 * (M : ℂ)) ∈ R :=
        R.mul_mem (R.pow_mem (R.sub_mem R.one_mem hζR) _) hyM_R
      have hdvd_ww : ∃ u ∈ R, w * star w = π * u :=
        (pi_dvd_mul_or hk (R.pow_mem hζR _)
          (R.mul_mem hwR (star_mem_adjoin_int_zetaTwoPow hk hwR))
          ⟨_, hrhsR, hcancel⟩).resolve_left (not_pi_dvd_zetaTwoPow_pow hk _)
      have hdvd_w : ∃ u ∈ R, w = π * u := by
        rcases pi_dvd_mul_or hk hwR (star_mem_adjoin_int_zetaTwoPow hk hwR) hdvd_ww with
          hw_dvd | ⟨u, huR, hsw⟩
        · exact hw_dvd
        · refine ⟨ζ ^ (d - 1) * star u,
            R.mul_mem (R.pow_mem hζR _) (star_mem_adjoin_int_zetaTwoPow hk huR), ?_⟩
          rw [← star_star w, hsw, star_mul, star_one_sub_zetaTwoPow hk]; ring
      rcases hdvd_w with ⟨w', hw'R, rfl⟩
      exact ⟨w', hw'R, by rw [hzw, pow_succ]; ring⟩
  rcases hpeel d le_rfl with ⟨w, hwR, hzd⟩
  rcases pi_pow_half_mem_two_mul hk with ⟨y₁, hy₁R, hπd⟩
  have hz2 : z = 2 * (y₁ * w) := by rw [hzd, hπd]; ring
  rcases (mem_adjoin_int_zetaTwoPow_iff hk (y₁ * w)).mp (R.mul_mem hy₁R hwR) with ⟨B, hB⟩
  rw [hB, Finset.mul_sum] at hz2
  have hz2' : ∑ i : Fin d, (A i : ℂ) * ζ ^ i.val =
      ∑ i : Fin d, ((2 * B i : ℤ) : ℂ) * ζ ^ i.val := by
    simpa [z, Int.cast_mul, mul_assoc] using hz2
  exact ⟨B, fun i ↦ congrFun (int_coeff_zetaTwoPow_unique hk hz2') i⟩

private lemma exists_eq_stdAddChar_of_norm_eq_one {k : ℕ} (hk : 1 ≤ k)
    (A : Fin (2 ^ (k - 1)) → ℤ)
    (hnorm1 : (∑ i : Fin (2 ^ (k - 1)), (A i : ℂ) * zetaTwoPow k ^ i.val) *
      star (∑ i : Fin (2 ^ (k - 1)), (A i : ℂ) * zetaTwoPow k ^ i.val) = 1) :
    ∃ r : ZMod (2 ^ k),
      ∑ i : Fin (2 ^ (k - 1)), (A i : ℂ) * zetaTwoPow k ^ i.val = ZMod.stdAddChar r := by
  classical
  let d : ℕ := 2 ^ (k - 1)
  have hd : 0 < d := by positivity
  let ζ : ℂ := zetaTwoPow k
  have hnorm_ζ : ‖ζ‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one (isPrimitiveRoot_zetaTwoPow k).pow_eq_one (by positivity)
  have hconj_pow : ∀ n : ℕ, ζ ^ n * star (ζ ^ n) = 1 := fun n ↦ by
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow, hnorm_ζ, one_pow,
      one_pow, Complex.ofReal_one]
  have hζ_ne : ∀ n : ℕ, ζ ^ n ≠ 0 := fun n h0 ↦ by
    have hn := norm_pow ζ n; rw [h0, norm_zero, hnorm_ζ, one_pow] at hn; norm_num at hn
  let idx : Fin d × Fin d → Fin d := fun p ↦
    if h1 : p.1.val = p.2.val then ⟨0, hd⟩
    else if h2 : p.2.val < p.1.val then ⟨p.1.val - p.2.val, by have := p.1.isLt; omega⟩
    else ⟨d + p.1.val - p.2.val, by
      have hp1 : p.1.val < d := p.1.isLt; have hp2 : p.2.val < d := p.2.isLt; omega⟩
  let sgn : Fin d × Fin d → ℤ := fun p ↦
    if p.1.val = p.2.val then A p.1 * A p.2
    else if p.2.val < p.1.val then A p.1 * A p.2 else -(A p.1 * A p.2)
  have hpair : ∀ p : Fin d × Fin d,
      ((A p.1 : ℂ) * ζ ^ p.1.val) * star ((A p.2 : ℂ) * ζ ^ p.2.val) =
        (sgn p : ℂ) * ζ ^ (idx p).val := by
    rintro ⟨i, j⟩
    rw [star_mul, star_intCast]
    by_cases hij : i.val = j.val
    · have hfin : i = j := Fin.ext hij; subst hfin
      simp only [idx, sgn, ↓reduceDIte, ↓reduceIte, pow_zero, mul_one, Int.cast_mul]
      linear_combination (A i : ℂ) * (A i : ℂ) * hconj_pow i.val
    · by_cases hlt : j.val < i.val
      · simp only [idx, sgn, hij, ↓reduceDIte, ↓reduceIte, hlt, Int.cast_mul]
        have hpow_eq : ζ ^ i.val * star (ζ ^ j.val) = ζ ^ (i.val - j.val) := by
          apply mul_right_cancel₀ (hζ_ne j.val)
          rw [mul_assoc, mul_comm (star _), hconj_pow, mul_one, ← pow_add,
            Nat.sub_add_cancel (le_of_lt hlt)]
        linear_combination (A i : ℂ) * (A j : ℂ) * hpow_eq
      · simp only [idx, sgn, hij, ↓reduceDIte, ↓reduceIte, hlt, Int.cast_neg, Int.cast_mul]
        have hpow_eq : ζ ^ i.val * star (ζ ^ j.val) = -ζ ^ (d + i.val - j.val) := by
          apply mul_right_cancel₀ (hζ_ne j.val)
          rw [mul_assoc, mul_comm (star _), hconj_pow, mul_one, neg_mul, ← pow_add,
            show d + i.val - j.val + j.val = d + i.val by omega, pow_add, zetaTwoPow_pow_half hk]
          ring
        linear_combination (A i : ℂ) * (A j : ℂ) * hpow_eq
  let C : Fin d → ℤ := fun r ↦ ∑ p ∈ Finset.univ.filter (fun p ↦ idx p = r), sgn p
  have hexpand : ∑ r : Fin d, (C r : ℂ) * ζ ^ r.val = 1 := by
    have hnorm1' : (∑ i : Fin d, (A i : ℂ) * ζ ^ i.val) *
        star (∑ i : Fin d, (A i : ℂ) * ζ ^ i.val) = 1 := hnorm1
    rw [← hnorm1', star_sum, Finset.sum_mul_sum, ← Finset.sum_product']
    symm; rw [Finset.univ_product_univ]; simp_rw [hpair]
    rw [← Finset.sum_fiberwise_of_maps_to (g := idx) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [C, Int.cast_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]
  have hC0 : C ⟨0, hd⟩ = 1 := by
    let E1 : Fin d → ℤ := fun r ↦ if r = ⟨0, hd⟩ then 1 else 0
    have hE1 : ∑ r : Fin d, (E1 r : ℂ) * ζ ^ r.val = 1 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, hd⟩ : Fin d)),
        Finset.sum_eq_zero fun r hr ↦ by
          dsimp only [E1]; rw [ite_eq_right_iff.mpr fun h ↦ ((Finset.mem_erase.mp hr).1 h).elim]
          simp]
      simp [E1]
    simpa [E1] using congrFun (int_coeff_zetaTwoPow_unique hk (hexpand.trans hE1.symm)) ⟨0, hd⟩
  have hidx0 : ∀ p : Fin d × Fin d, idx p = ⟨0, hd⟩ ↔ p.1 = p.2 := by
    rintro ⟨i, j⟩
    refine ⟨fun h0 ↦ ?_, fun hij ↦ ?_⟩
    · by_contra hij
      have hne_val : i.val ≠ j.val := fun hv ↦ hij (Fin.ext hv)
      by_cases hlt : j.val < i.val <;>
        · simp only [idx, hne_val, ↓reduceDIte, hlt, Fin.ext_iff] at h0; omega
    · change i = j at hij; subst hij; simp [idx]
  have hsum_sq : ∑ i : Fin d, A i ^ 2 = 1 := by
    rw [← hC0]; simp only [C, hidx0]
    refine Finset.sum_bij (fun i _ ↦ (i, i)) (fun i _ ↦ by simp)
      (fun _ _ _ _ h ↦ congrArg Prod.fst h)
      (fun ⟨i, j⟩ hp ↦ ?_) (fun i _ ↦ by simp [sgn, sq])
    have hij : i = j := (Finset.mem_filter.mp hp).2; subst hij; exact ⟨i, Finset.mem_univ _, rfl⟩
  have hex_ne : ∃ i₀ : Fin d, A i₀ ≠ 0 := by
    by_contra hall; push Not at hall; simp [hall] at hsum_sq
  rcases hex_ne with ⟨i₀, hi₀⟩
  have hsq_pos : 1 ≤ A i₀ ^ 2 := by
    have hpos : 0 < A i₀ * A i₀ := mul_self_pos.mpr hi₀; linarith [sq (A i₀)]
  have hall_zero : ∀ j : Fin d, j ≠ i₀ → A j = 0 := fun j hj ↦ by
    have hpair_le : A i₀ ^ 2 + A j ^ 2 ≤ ∑ i : Fin d, A i ^ 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      have hj_le := Finset.single_le_sum (fun i _ ↦ sq_nonneg (A i))
        (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
      linarith
    exact sq_eq_zero_iff.mp (by linarith [sq_nonneg (A j)])
  have hi₀_sq : A i₀ ^ 2 = 1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
      Finset.sum_eq_zero fun j hj ↦ by
        rw [hall_zero j (Finset.mem_erase.mp hj).1, zero_pow two_ne_zero]] at hsum_sq
    linarith
  have hz_single : ∑ i : Fin d, (A i : ℂ) * ζ ^ i.val = (A i₀ : ℂ) * ζ ^ i₀.val := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
      Finset.sum_eq_zero fun j hj ↦ by rw [hall_zero j (Finset.mem_erase.mp hj).1]; simp, add_zero]
  rw [hz_single]
  rcases sq_eq_one_iff.mp hi₀_sq with h1 | hm1
  · exact ⟨(i₀.val : ZMod (2 ^ k)),
      by rw [h1, Int.cast_one, one_mul, ← zetaTwoPow_pow_eq_stdAddChar_natCast]⟩
  · exact ⟨((d + i₀.val : ℕ) : ZMod (2 ^ k)),
      by rw [hm1, Int.cast_neg, Int.cast_one, neg_one_mul,
        ← zetaTwoPow_pow_eq_stdAddChar_natCast, pow_add, zetaTwoPow_pow_half hk, neg_one_mul]⟩

/-- **Norm-`2^m` cyclotomic rigidity**: if `1 ≤ k` and an integer linear combination
`∑ i : Fin (2 ^ (k - 1)), A i * ζ_{2^k}^i` has Euclidean norm `2 ^ m`, then it equals
`2 ^ m * ZMod.stdAddChar r` for some `r : ZMod (2 ^ k)`. -/
theorem exists_eq_two_pow_mul_stdAddChar_of_norm_eq {k m : ℕ} (hk : 1 ≤ k)
    (A : Fin (2 ^ (k - 1)) → ℤ)
    (hnorm : ‖∑ i : Fin (2 ^ (k - 1)), (A i : ℂ) * (zetaTwoPow k) ^ i.val‖ = (2 : ℝ) ^ m) :
    ∃ r : ZMod (2 ^ k),
      ∑ i : Fin (2 ^ (k - 1)), (A i : ℂ) * (zetaTwoPow k) ^ i.val =
        (2 : ℂ) ^ m * ZMod.stdAddChar r := by
  induction m generalizing A with
  | zero =>
    have h1 : (∑ i : Fin (2 ^ (k - 1)), (A i : ℂ) * zetaTwoPow k ^ i.val) *
        star (∑ i : Fin (2 ^ (k - 1)), (A i : ℂ) * zetaTwoPow k ^ i.val) = 1 := by
      rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]; simp
    rcases exists_eq_stdAddChar_of_norm_eq_one hk A h1 with ⟨r, hr⟩
    exact ⟨r, by simpa using hr⟩
  | succ m ih =>
    have h4 : (∑ i : Fin (2 ^ (k - 1)), (A i : ℂ) * zetaTwoPow k ^ i.val) *
        star (∑ i : Fin (2 ^ (k - 1)), (A i : ℂ) * zetaTwoPow k ^ i.val) =
        4 * ((4 ^ m : ℕ) : ℂ) := by
      rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]
      have h4eq : ((4 ^ m : ℕ) : ℂ) = ((2 : ℂ) ^ m) ^ 2 := by
        rw [Nat.cast_pow, Nat.cast_ofNat, show (4 : ℂ) = 2 ^ 2 by norm_num,
          ← pow_mul, mul_comm 2 m, pow_mul]
      rw [h4eq]; push_cast; ring
    rcases even_coeff_of_norm_sq_eq_four_mul hk h4 with ⟨B, hB⟩
    have hsum2 : ∑ i : Fin (2 ^ (k - 1)), (A i : ℂ) * zetaTwoPow k ^ i.val =
        2 * ∑ i : Fin (2 ^ (k - 1)), (B i : ℂ) * zetaTwoPow k ^ i.val := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [hB i]; push_cast; ring
    have hnormB : ‖∑ i : Fin (2 ^ (k - 1)), (B i : ℂ) * zetaTwoPow k ^ i.val‖ = (2 : ℝ) ^ m := by
      rw [hsum2, norm_mul, Complex.norm_ofNat, pow_succ'] at hnorm; linarith
    rcases ih B hnormB with ⟨r, hr⟩
    exact ⟨r, by rw [hsum2, hr, pow_succ', mul_assoc]⟩

/-- **Norm-`2^m` rigidity for signed `ℤ_{2^k}` character sums**: if `1 ≤ k` and
`‖∑ x : α, (-1) ^ (φ x).val * ZMod.stdAddChar (g x)‖ = 2 ^ m`, then the character sum equals
`2 ^ m * ZMod.stdAddChar r` for some `r : ZMod (2 ^ k)`. -/
theorem exists_sum_neg_one_pow_mul_stdAddChar_eq_two_pow_mul
    {α : Type*} [Fintype α] {k m : ℕ} (hk : 1 ≤ k)
    (φ : α → ZMod 2) (g : α → ZMod (2 ^ k))
    (hnorm : ‖∑ x : α, (-1 : ℂ) ^ (φ x).val * ZMod.stdAddChar (g x)‖ = (2 : ℝ) ^ m) :
    ∃ r : ZMod (2 ^ k),
      ∑ x : α, (-1 : ℂ) ^ (φ x).val * ZMod.stdAddChar (g x) =
        (2 : ℂ) ^ m * ZMod.stdAddChar r := by
  let S : ℂ := ∑ x : α, (-1 : ℂ) ^ (φ x).val * ZMod.stdAddChar (g x)
  have hmem : S ∈ Algebra.adjoin ℤ ({zetaTwoPow k} : Set ℂ) := by
    refine Subalgebra.sum_mem _ fun x _ ↦ Subalgebra.mul_mem _ ?_ ?_
    · exact Subalgebra.pow_mem _ (Subalgebra.neg_mem _ (Subalgebra.one_mem _)) (φ x).val
    · rw [← zetaTwoPow_pow_val_eq_stdAddChar]
      exact Subalgebra.pow_mem _ (Algebra.self_mem_adjoin_singleton ℤ _) (g x).val
  rcases (mem_adjoin_int_zetaTwoPow_iff hk S).mp hmem with ⟨A, hA⟩
  change ‖S‖ = (2 : ℝ) ^ m at hnorm
  change ∃ r : ZMod (2 ^ k), S = (2 : ℂ) ^ m * ZMod.stdAddChar r
  rw [hA] at hnorm ⊢
  exact exists_eq_two_pow_mul_stdAddChar_of_norm_eq hk A hnorm

end CyclotomicRigidity


end Papers.arxiv_2402_05677
