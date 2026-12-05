module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Nurdagül Anbar, Sadmir Kudin, Wilfried Meidl,
Enes Pasalic, and Alexandr Polujan, "Vectorial Negabent Concepts: Similarities, Differences, and
Generalizations", arXiv:2402.05677 (v1), https://arxiv.org/abs/2402.05677. Original paper copyright
(c) 2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.BooleanFunction.BentFunction
public import Papers.arxiv_2402_05677.BalancedRDS
public import Papers.arxiv_2402_05677.TraceSigma

/-!
# Multivariate and Univariate Walsh–Hadamard Transforms, `c`-Bent₄ Functions, and Fact 1.1

This module formalizes the Boolean Walsh–Hadamard transforms, multivariate and univariate
`c`-bent₄ and negabent transforms, and the even-dimension shift equivalence (Fact 1.1) from
Section 1 of Anbar, Kudin, Meidl, Pasalic, and Polujan (`arXiv:2402.05677v1`).

## Main declarations

* `multivariateWalshReal`, `multivariateWalsh`, `IsMultivariateBent`,
  `isMultivariateBent_iff_isAbelianBent`, `isMultivariateBent_iff_isBentFunction`,
  `IsMultivariateBent.even`, `IsMultivariateBent.comp_affine`: multivariate Walsh transform,
  bentness, canonical `IsAbelianBent` and `BooleanFunction.IsBentFunction` bridges, evenness of
  dimension, and extended affine invariance.
* `multivariateNegaTransform`, `multivariateNegaTransform_zero`, `IsMultivariateBent4`,
  `IsMultivariateNegabent`, `isMultivariateBent4_iff_isMultivariateBent_add_s2Form`,
  `isMultivariateNegabent_zero`: multivariate unitary `c`-bent₄ transform,
  negabentness, Fact 1.1, and existence for arbitrary (even or odd) dimension.
* `univariateWalshReal`, `univariateWalsh`, `IsUnivariateBent`, `IsUnivariateBent.even`,
  `univariateNegaTransform`, `IsUnivariateBent4`,
  `isUnivariateBent4_iff_isUnivariateBent_add_sigmaBool`: univariate Walsh and `c`-bent₄
  transforms, evenness of `[E : 𝔽₂]`, and univariate Fact 1.1.

## Source correspondence

* Section 1 (`\label{Walsh1}`, lines 129–207):
  `multivariateWalsh`, `IsMultivariateBent`, `multivariateNegaTransform`, `IsMultivariateBent4`,
  `IsMultivariateNegabent`, `univariateWalsh`, `IsUnivariateBent`, `univariateNegaTransform`,
  `IsUnivariateBent4`, `isMultivariateBent4_iff_isMultivariateBent_add_s2Form`,
  `isUnivariateBent4_iff_isUnivariateBent_add_sigmaBool`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2402_05677

open Finset

private lemma zmod2_eq_zero_or_one : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide

private lemma neg_one_pow_zmod2_add (a b : ZMod 2) :
    (-1 : ℂ) ^ (a + b).val = (-1 : ℂ) ^ a.val * (-1 : ℂ) ^ b.val := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
    simp [CharTwo.add_self_eq_zero, ZMod.val_zero, ZMod.val_one]

private lemma two_rpow_half_sq (n : ℕ) : ((2 : ℝ) ^ ((n : ℝ) / 2)) ^ 2 = (2 : ℝ) ^ n := by
  rw [← Real.rpow_natCast ((2 : ℝ) ^ ((n : ℝ) / 2)) 2,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hexp : (n : ℝ) / 2 * ((2 : ℕ) : ℝ) = (n : ℝ) := by push_cast; ring
  rw [hexp, Real.rpow_natCast]

private lemma norm_eq_two_rpow_half_iff_sq (z : ℂ) (n : ℕ) :
    ‖z‖ = (2 : ℝ) ^ ((n : ℝ) / 2) ↔ ‖z‖ ^ 2 = (2 : ℝ) ^ n := by
  have hpos : 0 ≤ (2 : ℝ) ^ ((n : ℝ) / 2) := by positivity
  refine ⟨fun h ↦ by rw [h, two_rpow_half_sq], fun h ↦ ?_⟩
  have h1 : ‖z‖ ^ 2 = ((2 : ℝ) ^ ((n : ℝ) / 2)) ^ 2 := h.trans (two_rpow_half_sq n).symm
  nlinarith [norm_nonneg z]

/-- Real-valued unnormalized Walsh–Hadamard transform
`𝒲_f(b) = ∑_{x ∈ 𝔽₂ⁿ} (-1)^{f(x) + b · x}` of a Boolean function `f : (Fin n → ZMod 2) → ZMod 2`. -/
def multivariateWalshReal {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2)
    (b : Fin n → ZMod 2) : ℝ :=
  ∑ x : Fin n → ZMod 2, (-1 : ℝ) ^ (f x + b ⬝ᵥ x).val

theorem multivariateWalshReal_def {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2)
    (b : Fin n → ZMod 2) :
    multivariateWalshReal f b = ∑ x : Fin n → ZMod 2, (-1 : ℝ) ^ (f x + b ⬝ᵥ x).val := rfl

/-- Complex-valued unnormalized Walsh–Hadamard transform
`𝒲_f(b) = ∑_{x ∈ 𝔽₂ⁿ} (-1)^{f(x) + b · x}` of a Boolean function `f : (Fin n → ZMod 2) → ZMod 2`. -/
noncomputable def multivariateWalsh {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2)
    (b : Fin n → ZMod 2) : ℂ :=
  ∑ x : Fin n → ZMod 2, (-1 : ℂ) ^ (f x + b ⬝ᵥ x).val

theorem multivariateWalsh_def {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2)
    (b : Fin n → ZMod 2) :
    multivariateWalsh f b = ∑ x : Fin n → ZMod 2, (-1 : ℂ) ^ (f x + b ⬝ᵥ x).val := rfl

@[simp]
lemma ofReal_multivariateWalshReal {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2)
    (b : Fin n → ZMod 2) :
    (multivariateWalshReal f b : ℂ) = multivariateWalsh f b := by
  simp [multivariateWalshReal, multivariateWalsh]

/-- A Boolean function `f : (Fin n → ZMod 2) → ZMod 2` is *bent* if `|𝒲_f(b)| = 2^{n/2}` for all
`b : Fin n → ZMod 2`. -/
def IsMultivariateBent {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) : Prop :=
  ∀ b : Fin n → ZMod 2, ‖multivariateWalsh f b‖ = (2 : ℝ) ^ ((n : ℝ) / 2)

theorem isMultivariateBent_def {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) :
    IsMultivariateBent f =
      ∀ b : Fin n → ZMod 2, ‖multivariateWalsh f b‖ = (2 : ℝ) ^ ((n : ℝ) / 2) := rfl

@[simp, grind =]
theorem isMultivariateBent_iff {n : ℕ} {f : (Fin n → ZMod 2) → ZMod 2} :
    IsMultivariateBent f ↔
      ∀ b : Fin n → ZMod 2, ‖multivariateWalsh f b‖ = (2 : ℝ) ^ ((n : ℝ) / 2) := Iff.rfl

/-- `IsMultivariateBent` agrees with `IsAbelianBent` on `(Fin n → ZMod 2) → ZMod 2`. -/
theorem isMultivariateBent_iff_isAbelianBent {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) :
    IsMultivariateBent f ↔ IsAbelianBent f := by
  have hcard : Fintype.card (Fin n → ZMod 2) = 2 ^ n := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have hsqrt : Real.sqrt (Fintype.card (Fin n → ZMod 2)) = (2 : ℝ) ^ ((n : ℝ) / 2) := by
    rw [hcard, Nat.cast_pow, Nat.cast_ofNat, Real.sqrt_eq_rpow,
      ← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    ring_nf
  rw [isMultivariateBent_iff, isAbelianBent_iff]
  refine ⟨fun hb χ ⟨y, hy⟩ ↦ ?_, fun ha b ↦ ?_⟩
  · let ψ : AddChar (Fin n → ZMod 2) ℂ := χ.compAddMonoidHom (.inl _ _)
    let φ : AddChar (ZMod 2) ℂ := χ.compAddMonoidHom (.inr _ _)
    have hφ : φ ≠ 1 := AddChar.ne_one_iff.mpr ⟨y, hy⟩
    have hφ1 : φ 1 = -1 := by
      have h2 : φ 1 * φ 1 = 1 := by
        rw [← φ.map_add_eq_mul, show (1 : ZMod 2) + 1 = 0 by decide, φ.map_zero_eq_one]
      rcases mul_self_eq_one_iff.mp h2 with h1 | hm1
      · exfalso; apply hφ; ext z
        rcases zmod2_eq_zero_or_one z with rfl | rfl
        · exact φ.map_zero_eq_one
        · exact h1
      · exact hm1
    have hφ_val : ∀ z : ZMod 2, φ z = (-1 : ℂ) ^ z.val := fun z ↦ by
      rcases zmod2_eq_zero_or_one z with rfl | rfl
      · simp [φ.map_zero_eq_one, ZMod.val_zero]
      · simp [hφ1, ZMod.val_one]
    let b : Fin n → ZMod 2 := fun i ↦ if ψ (Pi.single i 1) = 1 then 0 else 1
    have hψ_single : ∀ i : Fin n, ψ (Pi.single i 1) = (-1 : ℂ) ^ (b i).val := fun i ↦ by
      have h2 : ψ (Pi.single i 1) * ψ (Pi.single i 1) = 1 := by
        rw [← ψ.map_add_eq_mul, ← Pi.single_add, show (1 : ZMod 2) + 1 = 0 by decide,
          Pi.single_zero, ψ.map_zero_eq_one]
      rcases mul_self_eq_one_iff.mp h2 with h1 | hm1
      · simp [b, h1, ZMod.val_zero]
      · dsimp only [b]; rw [hm1]; norm_num [ZMod.val_one]
    have hψ_val : ∀ x : Fin n → ZMod 2, ψ x = (-1 : ℂ) ^ (b ⬝ᵥ x).val := fun x ↦ by
      have hx : x = ∑ i : Fin n, x i • Pi.single i 1 := pi_eq_sum_univ' x
      conv_lhs => rw [hx]
      simp only [dotProduct]
      have hsum_rec : ∀ s : Finset (Fin n),
          ψ (∑ i ∈ s, x i • Pi.single i 1) = (-1 : ℂ) ^ (∑ i ∈ s, b i * x i).val := fun s ↦ by
        induction s using Finset.induction with
        | empty => simp [ψ.map_zero_eq_one]
        | @insert i s hi ih =>
          rw [Finset.sum_insert hi, ψ.map_add_eq_mul, Finset.sum_insert hi,
            neg_one_pow_zmod2_add, ih]
          congr 1
          rcases zmod2_eq_zero_or_one (x i) with hxi | hxi
          · simp [hxi, ψ.map_zero_eq_one]
          · simp [hxi, hψ_single i]
      exact hsum_rec Finset.univ
    have hsum : (∑ x : Fin n → ZMod 2, χ (x, f x)) = multivariateWalsh f b := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hsplit : χ (x, f x) = ψ x * φ (f x) := by
        rw [show (x, f x) = (x, (0 : ZMod 2)) + ((0 : Fin n → ZMod 2), f x) by simp,
          χ.map_add_eq_mul]; rfl
      rw [hsplit, hψ_val, hφ_val, ← neg_one_pow_zmod2_add, add_comm (b ⬝ᵥ x)]
    rw [hsum, hsqrt]
    exact hb b
  · let χ : AddChar ((Fin n → ZMod 2) × ZMod 2) ℂ :=
      { toFun := fun p ↦ (-1 : ℂ) ^ (p.2 + b ⬝ᵥ p.1).val
        map_zero_eq_one' := by simp [dotProduct]
        map_add_eq_mul' := fun p q ↦ by
          simp only [Prod.snd_add, Prod.fst_add, dotProduct_add]
          rw [show p.2 + q.2 + (b ⬝ᵥ p.1 + b ⬝ᵥ q.1) = (p.2 + b ⬝ᵥ p.1) + (q.2 + b ⬝ᵥ q.1) by
            ring, neg_one_pow_zmod2_add] }
    have hχ1 : χ (0, 1) ≠ 1 := by
      change (-1 : ℂ) ^ ((1 : ZMod 2) + b ⬝ᵥ 0).val ≠ 1
      simp only [dotProduct_zero, add_zero, ZMod.val_one, pow_one]
      norm_num
    have hsum : multivariateWalsh f b = ∑ x : Fin n → ZMod 2, χ (x, f x) := rfl
    rw [hsum, ← hsqrt]
    exact ha χ ⟨1, hχ1⟩

/-- Extended affine equivalence preserves `IsMultivariateBent`. -/
theorem IsMultivariateBent.comp_affine {n : ℕ} {f : (Fin n → ZMod 2) → ZMod 2}
    (hf : IsMultivariateBent f)
    (A : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2))
    (b u : Fin n → ZMod 2) (e : ZMod 2) :
    IsMultivariateBent (fun x ↦ f (A x + b) + u ⬝ᵥ x + e) := by
  rw [isMultivariateBent_iff] at hf ⊢
  intro w
  let y₀ : Fin n → ZMod 2 := A.symm b
  let v : Fin n → ZMod 2 := fun i ↦ (u + w) ⬝ᵥ A.symm (Pi.single i 1)
  have hdot : ∀ y : Fin n → ZMod 2, (u + w) ⬝ᵥ A.symm y = v ⬝ᵥ y := fun y ↦ by
    have hy : y = ∑ i : Fin n, y i • Pi.single i 1 := pi_eq_sum_univ' y
    conv_lhs => rw [hy, map_sum]
    simp only [dotProduct, v, Finset.sum_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hsmul : A.symm (y i • Pi.single i 1) j = y i * A.symm (Pi.single i 1) j := by
      rw [map_smul, Pi.smul_apply, smul_eq_mul]
    rw [hsmul]; ring
  let equiv : (Fin n → ZMod 2) ≃ (Fin n → ZMod 2) :=
    A.toEquiv.trans (Equiv.addRight b)
  have hsum : multivariateWalsh (fun x ↦ f (A x + b) + u ⬝ᵥ x + e) w =
      (-1 : ℂ) ^ (e + (u + w) ⬝ᵥ y₀).val * multivariateWalsh f v := by
    rw [multivariateWalsh, multivariateWalsh]
    conv_rhs => rw [← equiv.sum_comp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have heq : equiv x = A x + b := rfl
    have hAinv : A.symm (A x + b) = x + y₀ := by
      rw [map_add, A.symm_apply_apply]
    have hphase : (f (A x + b) + u ⬝ᵥ x + e) + w ⬝ᵥ x =
        (e + (u + w) ⬝ᵥ y₀) + (f (equiv x) + v ⬝ᵥ equiv x) := by
      have hz2 : ∀ z : ZMod 2, z * 2 = 0 := by decide
      rw [heq, ← hdot (A x + b), hAinv, dotProduct_add, add_dotProduct, add_dotProduct]
      ring_nf
      simp only [hz2, add_zero]
    rw [hphase, neg_one_pow_zmod2_add]
  rw [hsum, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  exact hf v

/-- Multivariate unitary `c`-bent₄ transform:
`𝒰_f^c(b) = ∑_{x ∈ 𝔽₂ⁿ} (-1)^{f(x) + s₂^c(x)} I^{c · x} (-1)^{b · x}`. -/
noncomputable def multivariateNegaTransform {n : ℕ} (c : Fin n → ZMod 2)
    (f : (Fin n → ZMod 2) → ZMod 2) (b : Fin n → ZMod 2) : ℂ :=
  ∑ x : Fin n → ZMod 2,
    (-1 : ℂ) ^ (f x + s2Form c x + b ⬝ᵥ x).val * Complex.I ^ (c ⬝ᵥ x).val

theorem multivariateNegaTransform_def {n : ℕ} (c : Fin n → ZMod 2)
    (f : (Fin n → ZMod 2) → ZMod 2) (b : Fin n → ZMod 2) :
    multivariateNegaTransform c f b =
      ∑ x : Fin n → ZMod 2,
        (-1 : ℂ) ^ (f x + s2Form c x + b ⬝ᵥ x).val * Complex.I ^ (c ⬝ᵥ x).val := rfl

@[simp]
theorem multivariateNegaTransform_zero {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2)
    (b : Fin n → ZMod 2) :
    multivariateNegaTransform 0 f b = multivariateWalsh f b := by
  simp [multivariateNegaTransform, multivariateWalsh]

/-- A Boolean function `f : (Fin n → ZMod 2) → ZMod 2` is *`c`-bent₄* if
`|𝒰_f^c(b)| = 2^{n/2}` for all `b : Fin n → ZMod 2`. -/
def IsMultivariateBent4 {n : ℕ} (c : Fin n → ZMod 2)
    (f : (Fin n → ZMod 2) → ZMod 2) : Prop :=
  ∀ b : Fin n → ZMod 2, ‖multivariateNegaTransform c f b‖ = (2 : ℝ) ^ ((n : ℝ) / 2)

theorem isMultivariateBent4_def {n : ℕ} (c : Fin n → ZMod 2)
    (f : (Fin n → ZMod 2) → ZMod 2) :
    IsMultivariateBent4 c f =
      ∀ b : Fin n → ZMod 2, ‖multivariateNegaTransform c f b‖ = (2 : ℝ) ^ ((n : ℝ) / 2) := rfl

@[simp, grind =]
theorem isMultivariateBent4_iff {n : ℕ} {c : Fin n → ZMod 2}
    {f : (Fin n → ZMod 2) → ZMod 2} :
    IsMultivariateBent4 c f ↔
      ∀ b : Fin n → ZMod 2, ‖multivariateNegaTransform c f b‖ = (2 : ℝ) ^ ((n : ℝ) / 2) := Iff.rfl

/-- A Boolean function `f : (Fin n → ZMod 2) → ZMod 2` is *negabent* if it is `1`-bent₄. -/
def IsMultivariateNegabent {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) : Prop :=
  IsMultivariateBent4 (fun _ ↦ 1) f

theorem isMultivariateNegabent_def {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) :
    IsMultivariateNegabent f = IsMultivariateBent4 (fun _ ↦ 1) f := rfl

@[simp, grind =]
theorem isMultivariateNegabent_iff {n : ℕ} {f : (Fin n → ZMod 2) → ZMod 2} :
    IsMultivariateNegabent f ↔ IsMultivariateBent4 (fun _ ↦ 1) f := Iff.rfl

private lemma I_pow_zmod2_val (t : ZMod 2) :
    Complex.I ^ t.val = (1 + Complex.I) / 2 + (1 - Complex.I) / 2 * (-1 : ℂ) ^ t.val := by
  rcases zmod2_eq_zero_or_one t with rfl | rfl
  · rw [ZMod.val_zero]; simp; ring
  · rw [ZMod.val_one]; simp; ring

private lemma norm_sq_quadrature_comb (u v : ℝ) :
    ‖((1 + Complex.I) / 2 * (u : ℂ) + (1 - Complex.I) / 2 * (v : ℂ))‖ ^ 2 =
      (u ^ 2 + v ^ 2) / 2 := by
  have heq : (1 + Complex.I) / 2 * (u : ℂ) + (1 - Complex.I) / 2 * (v : ℂ) =
      (((u + v) / 2 : ℝ) : ℂ) + (((u - v) / 2 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [heq, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
  ring

private lemma int_sq_add_sq_eq_two_pow_odd {m : ℕ} {A B : ℤ}
    (h : A ^ 2 + B ^ 2 = (2 : ℤ) ^ (2 * m + 1)) :
    A ^ 2 = (2 : ℤ) ^ (2 * m) ∧ B ^ 2 = (2 : ℤ) ^ (2 * m) := by
  induction m generalizing A B with
  | zero =>
    simp only [mul_zero, zero_add, pow_one, pow_zero] at h ⊢
    have hA_lo : -1 ≤ A := by nlinarith [sq_nonneg B, sq_nonneg (A + 1)]
    have hA_hi : A ≤ 1 := by nlinarith [sq_nonneg B, sq_nonneg (A - 1)]
    have hB_lo : -1 ≤ B := by nlinarith [sq_nonneg A, sq_nonneg (B + 1)]
    have hB_hi : B ≤ 1 := by nlinarith [sq_nonneg A, sq_nonneg (B - 1)]
    interval_cases A <;> interval_cases B <;> norm_num at h <;> norm_num
  | succ m ih =>
    have h4 : (4 : ℤ) ∣ A ^ 2 + B ^ 2 := by
      rw [h, show 2 * (m + 1) + 1 = 2 + (2 * m + 1) by omega, pow_add]
      exact dvd_mul_right _ _
    have hA_even : Even A := by
      by_contra hodd
      rw [Int.not_even_iff_odd] at hodd
      rcases hodd with ⟨a, rfl⟩
      rcases Int.even_or_odd B with ⟨b, rfl⟩ | ⟨b, rfl⟩
      · have hmod : (4 : ℤ) ∣ 4 * (a ^ 2 + a + b ^ 2) + 1 := by convert h4 using 1; ring
        omega
      · have hmod : (4 : ℤ) ∣ 4 * (a ^ 2 + a + b ^ 2 + b) + 2 := by convert h4 using 1; ring
        omega
    have hB_even : Even B := by
      by_contra hodd
      rw [Int.not_even_iff_odd] at hodd
      rcases hodd with ⟨b, rfl⟩
      rcases Int.even_or_odd A with ⟨a, rfl⟩ | ⟨a, rfl⟩
      · have hmod : (4 : ℤ) ∣ 4 * (b ^ 2 + b + a ^ 2) + 1 := by convert h4 using 1; ring
        omega
      · have hmod : (4 : ℤ) ∣ 4 * (b ^ 2 + b + a ^ 2 + a) + 2 := by convert h4 using 1; ring
        omega
    rcases hA_even with ⟨a, rfl⟩
    rcases hB_even with ⟨b, rfl⟩
    have hsub : a ^ 2 + b ^ 2 = (2 : ℤ) ^ (2 * m + 1) := by
      have hexp : (2 : ℤ) ^ (2 * (m + 1) + 1) = 4 * (2 : ℤ) ^ (2 * m + 1) := by
        rw [show 2 * (m + 1) + 1 = 2 + (2 * m + 1) by omega, pow_add]; ring
      rw [hexp] at h
      linarith
    obtain ⟨ha, hb⟩ := ih hsub
    have hexp2 : (2 : ℤ) ^ (2 * (m + 1)) = 4 * (2 : ℤ) ^ (2 * m) := by
      rw [show 2 * (m + 1) = 2 + 2 * m by omega, pow_add]; ring
    rw [hexp2]
    exact ⟨by linear_combination 4 * ha, by linear_combination 4 * hb⟩

private lemma real_sq_add_sq_eq_two_pow_odd_of_int {m : ℕ} {u v : ℝ}
    (hu : ∃ A : ℤ, u = (A : ℝ)) (hv : ∃ B : ℤ, v = (B : ℝ))
    (h : u ^ 2 + v ^ 2 = (2 : ℝ) ^ (2 * m + 1)) :
    u ^ 2 = (2 : ℝ) ^ (2 * m) ∧ v ^ 2 = (2 : ℝ) ^ (2 * m) := by
  rcases hu with ⟨A, rfl⟩
  rcases hv with ⟨B, rfl⟩
  have hz : A ^ 2 + B ^ 2 = (2 : ℤ) ^ (2 * m + 1) := by exact_mod_cast h
  obtain ⟨hA, hB⟩ := int_sq_add_sq_eq_two_pow_odd hz
  exact ⟨by exact_mod_cast hA, by exact_mod_cast hB⟩

/-- **Fact 1.1 (Multivariate)**: for even `n`, `f : (Fin n → ZMod 2) → ZMod 2` is
`c`-bent₄ if and only if `x ↦ f x + s₂^c(x)` is a Boolean bent function. -/
theorem isMultivariateBent4_iff_isMultivariateBent_add_s2Form {n : ℕ} (hn : Even n)
    (c : Fin n → ZMod 2) (f : (Fin n → ZMod 2) → ZMod 2) :
    IsMultivariateBent4 c f ↔ IsMultivariateBent (fun x ↦ f x + s2Form c x) := by
  let g : (Fin n → ZMod 2) → ZMod 2 := fun x ↦ f x + s2Form c x
  have hdecomp : ∀ b : Fin n → ZMod 2,
      multivariateNegaTransform c f b =
        (1 + Complex.I) / 2 * (multivariateWalshReal g b : ℂ) +
          (1 - Complex.I) / 2 * (multivariateWalshReal g (b + c) : ℂ) := fun b ↦ by
    rw [multivariateNegaTransform, ofReal_multivariateWalshReal, ofReal_multivariateWalshReal,
      multivariateWalsh, multivariateWalsh, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [I_pow_zmod2_val, mul_add, mul_left_comm, ← neg_one_pow_zmod2_add]
    have hadd : (f x + s2Form c x + b ⬝ᵥ x) + c ⬝ᵥ x = g x + (b + c) ⬝ᵥ x := by
      simp only [g, add_dotProduct]; ring
    rw [hadd]; dsimp only [g]; ring
  have hnorm_sq : ∀ b : Fin n → ZMod 2,
      ‖multivariateNegaTransform c f b‖ ^ 2 =
        ((multivariateWalshReal g b) ^ 2 + (multivariateWalshReal g (b + c)) ^ 2) / 2 := fun b ↦ by
    rw [hdecomp b, norm_sq_quadrature_comb]
  have hreal_sq : ∀ w : Fin n → ZMod 2,
      ‖multivariateWalsh g w‖ ^ 2 = (2 : ℝ) ^ n ↔
        (multivariateWalshReal g w) ^ 2 = (2 : ℝ) ^ n := fun w ↦ by
    rw [← ofReal_multivariateWalshReal, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp only [IsMultivariateBent4, IsMultivariateBent, norm_eq_two_rpow_half_iff_sq, hnorm_sq]
  change (∀ b, ((multivariateWalshReal g b) ^ 2 + (multivariateWalshReal g (b + c)) ^ 2) / 2 =
      (2 : ℝ) ^ n) ↔ ∀ b, ‖multivariateWalsh g b‖ ^ 2 = (2 : ℝ) ^ n
  simp_rw [hreal_sq]
  refine ⟨fun h b ↦ ?_, fun h b ↦ by rw [h b, h (b + c)]; ring⟩
  rcases hn with ⟨m, rfl⟩
  have hm2 : (2 : ℝ) ^ (m + m) = (2 : ℝ) ^ (2 * m) := by rw [show m + m = 2 * m by omega]
  rw [hm2]
  have hsum : (multivariateWalshReal g b) ^ 2 + (multivariateWalshReal g (b + c)) ^ 2 =
      (2 : ℝ) ^ (2 * m + 1) := by
    have hb := h b
    rw [hm2] at hb
    rw [pow_succ']
    ring_nf at hb ⊢
    linarith
  have hint : ∀ w : Fin (m + m) → ZMod 2, ∃ A : ℤ, multivariateWalshReal g w = (A : ℝ) := fun w ↦ by
    refine ⟨∑ x : Fin (m + m) → ZMod 2, (-1 : ℤ) ^ (g x + w ⬝ᵥ x).val, ?_⟩
    simp [multivariateWalshReal]
  exact (real_sq_add_sq_eq_two_pow_odd_of_int (hint b) (hint (b + c)) hsum).1

/-- Real-valued univariate Walsh–Hadamard transform. -/
noncomputable def univariateWalshReal {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E]
    (f : E → ZMod 2) (b : E) : ℝ :=
  let _ := Fintype.ofFinite E
  ∑ x : E, (-1 : ℝ) ^ (f x + Algebra.trace (ZMod 2) E (b * x)).val

theorem univariateWalshReal_def {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E]
    (f : E → ZMod 2) (b : E) :
    univariateWalshReal f b =
      let _ := Fintype.ofFinite E
      ∑ x : E, (-1 : ℝ) ^ (f x + Algebra.trace (ZMod 2) E (b * x)).val := rfl

theorem univariateWalshReal_eq_sum {E : Type*} [Field E] [Fintype E] [Algebra (ZMod 2) E]
    (f : E → ZMod 2) (b : E) :
    univariateWalshReal f b =
      ∑ x : E, (-1 : ℝ) ^ (f x + Algebra.trace (ZMod 2) E (b * x)).val := by
  rw [univariateWalshReal_def]
  dsimp only
  congr!

/-- Complex-valued univariate Walsh–Hadamard transform
`𝒲_f(b) = ∑_{x ∈ E} (-1)^{f(x) + Tr(b x)}`. -/
noncomputable def univariateWalsh {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E]
    (f : E → ZMod 2) (b : E) : ℂ :=
  let _ := Fintype.ofFinite E
  ∑ x : E, (-1 : ℂ) ^ (f x + Algebra.trace (ZMod 2) E (b * x)).val

theorem univariateWalsh_def {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E]
    (f : E → ZMod 2) (b : E) :
    univariateWalsh f b =
      let _ := Fintype.ofFinite E
      ∑ x : E, (-1 : ℂ) ^ (f x + Algebra.trace (ZMod 2) E (b * x)).val := rfl

theorem univariateWalsh_eq_sum {E : Type*} [Field E] [Fintype E] [Algebra (ZMod 2) E]
    (f : E → ZMod 2) (b : E) :
    univariateWalsh f b =
      ∑ x : E, (-1 : ℂ) ^ (f x + Algebra.trace (ZMod 2) E (b * x)).val := by
  rw [univariateWalsh_def]
  dsimp only
  congr!

@[simp]
lemma ofReal_univariateWalshReal {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E]
    (f : E → ZMod 2) (b : E) :
    (univariateWalshReal f b : ℂ) = univariateWalsh f b := by
  simp [univariateWalshReal, univariateWalsh]

/-- A Boolean function `f : E → ZMod 2` is *bent* if `|𝒲_f(b)| = 2^{[E : 𝔽₂]/2}` for all `b : E`. -/
def IsUnivariateBent {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E]
    (f : E → ZMod 2) : Prop :=
  ∀ b : E, ‖univariateWalsh f b‖ = (2 : ℝ) ^ ((Module.finrank (ZMod 2) E : ℝ) / 2)

theorem isUnivariateBent_def {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E]
    (f : E → ZMod 2) :
    IsUnivariateBent f =
      ∀ b : E, ‖univariateWalsh f b‖ = (2 : ℝ) ^ ((Module.finrank (ZMod 2) E : ℝ) / 2) := rfl

@[simp, grind =]
theorem isUnivariateBent_iff {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E]
    {f : E → ZMod 2} :
    IsUnivariateBent f ↔
      ∀ b : E, ‖univariateWalsh f b‖ = (2 : ℝ) ^ ((Module.finrank (ZMod 2) E : ℝ) / 2) := Iff.rfl

/-- Univariate `c`-bent₄ unitary transform:
`𝒱_f^c(b) = ∑_{x ∈ E} (-1)^{f(x) + σ(c, x) + Tr(b x)} I^{Tr(c x)}`. -/
noncomputable def univariateNegaTransform {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E]
    (c : E) (f : E → ZMod 2) (b : E) : ℂ :=
  let _ := Fintype.ofFinite E
  ∑ x : E,
    (-1 : ℂ) ^ (f x + sigmaBool c x + Algebra.trace (ZMod 2) E (b * x)).val *
      Complex.I ^ (Algebra.trace (ZMod 2) E (c * x)).val

theorem univariateNegaTransform_def {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E]
    (c : E) (f : E → ZMod 2) (b : E) :
    univariateNegaTransform c f b =
      let _ := Fintype.ofFinite E
      ∑ x : E,
        (-1 : ℂ) ^ (f x + sigmaBool c x + Algebra.trace (ZMod 2) E (b * x)).val *
          Complex.I ^ (Algebra.trace (ZMod 2) E (c * x)).val := rfl

theorem univariateNegaTransform_eq_sum {E : Type*} [Field E] [Fintype E] [Algebra (ZMod 2) E]
    (c : E) (f : E → ZMod 2) (b : E) :
    univariateNegaTransform c f b =
      ∑ x : E,
        (-1 : ℂ) ^ (f x + sigmaBool c x + Algebra.trace (ZMod 2) E (b * x)).val *
          Complex.I ^ (Algebra.trace (ZMod 2) E (c * x)).val := by
  rw [univariateNegaTransform_def]
  dsimp only
  congr!

/-- A Boolean function `f : E → ZMod 2` is *univariate `c`-bent₄* if `|𝒱_f^c(b)| = 2^{[E : 𝔽₂]/2}`
for all `b : E`. -/
def IsUnivariateBent4 {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E]
    (c : E) (f : E → ZMod 2) : Prop :=
  ∀ b : E, ‖univariateNegaTransform c f b‖ = (2 : ℝ) ^ ((Module.finrank (ZMod 2) E : ℝ) / 2)

theorem isUnivariateBent4_def {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E]
    (c : E) (f : E → ZMod 2) :
    IsUnivariateBent4 c f =
      ∀ b : E, ‖univariateNegaTransform c f b‖ = (2 : ℝ) ^ ((Module.finrank (ZMod 2) E : ℝ) / 2) :=
  rfl

@[simp, grind =]
theorem isUnivariateBent4_iff {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E]
    {c : E} {f : E → ZMod 2} :
    IsUnivariateBent4 c f ↔
      ∀ b : E, ‖univariateNegaTransform c f b‖ = (2 : ℝ) ^ ((Module.finrank (ZMod 2) E : ℝ) / 2) :=
  Iff.rfl

/-- **Fact 1.1 (Univariate)**: when `[E : 𝔽₂]` is even, `f : E → ZMod 2` is
univariate `c`-bent₄ if and only if `x ↦ f x + σ(c, x)` is a univariate Boolean bent function. -/
theorem isUnivariateBent4_iff_isUnivariateBent_add_sigmaBool
    {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E]
    (hn : Even (Module.finrank (ZMod 2) E)) (c : E) (f : E → ZMod 2) :
    IsUnivariateBent4 c f ↔ IsUnivariateBent (fun x ↦ f x + sigmaBool c x) := by
  classical
  let _ := Fintype.ofFinite E
  let g : E → ZMod 2 := fun x ↦ f x + sigmaBool c x
  have hdecomp : ∀ b : E,
      univariateNegaTransform c f b =
        (1 + Complex.I) / 2 * (univariateWalshReal g b : ℂ) +
          (1 - Complex.I) / 2 * (univariateWalshReal g (b + c) : ℂ) := fun b ↦ by
    have h1 : (univariateWalshReal g b : ℂ) =
        ∑ x : E, (-1 : ℂ) ^ (g x + Algebra.trace (ZMod 2) E (b * x)).val := by
      rw [ofReal_univariateWalshReal, univariateWalsh]
    have h2 : (univariateWalshReal g (b + c) : ℂ) =
        ∑ x : E, (-1 : ℂ) ^ (g x + Algebra.trace (ZMod 2) E ((b + c) * x)).val := by
      rw [ofReal_univariateWalshReal, univariateWalsh]
    rw [univariateNegaTransform, h1, h2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [I_pow_zmod2_val, mul_add, mul_left_comm, ← neg_one_pow_zmod2_add]
    have hadd :
        (f x + sigmaBool c x + Algebra.trace (ZMod 2) E (b * x)) +
          Algebra.trace (ZMod 2) E (c * x) =
        g x + Algebra.trace (ZMod 2) E ((b + c) * x) := by
      simp only [g, add_mul, map_add]; ring
    rw [hadd]; dsimp only [g]; ring
  have hnorm_sq : ∀ b : E,
      ‖univariateNegaTransform c f b‖ ^ 2 =
        ((univariateWalshReal g b) ^ 2 + (univariateWalshReal g (b + c)) ^ 2) / 2 := fun b ↦ by
    rw [hdecomp b, norm_sq_quadrature_comb]
  have hreal_sq : ∀ w : E,
      ‖univariateWalsh g w‖ ^ 2 = (2 : ℝ) ^ Module.finrank (ZMod 2) E ↔
        (univariateWalshReal g w) ^ 2 = (2 : ℝ) ^ Module.finrank (ZMod 2) E := fun w ↦ by
    rw [← ofReal_univariateWalshReal, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp only [IsUnivariateBent4, IsUnivariateBent, norm_eq_two_rpow_half_iff_sq, hnorm_sq]
  change (∀ b, ((univariateWalshReal g b) ^ 2 + (univariateWalshReal g (b + c)) ^ 2) / 2 =
      (2 : ℝ) ^ Module.finrank (ZMod 2) E) ↔
    ∀ b, ‖univariateWalsh g b‖ ^ 2 = (2 : ℝ) ^ Module.finrank (ZMod 2) E
  simp_rw [hreal_sq]
  refine ⟨fun h b ↦ ?_, fun h b ↦ by rw [h b, h (b + c)]; ring⟩
  rcases hn with ⟨m, hm⟩
  rw [hm, show m + m = 2 * m by omega]
  have hsum : (univariateWalshReal g b) ^ 2 + (univariateWalshReal g (b + c)) ^ 2 =
      (2 : ℝ) ^ (2 * m + 1) := by
    have hb := h b
    rw [hm, show m + m = 2 * m by omega] at hb
    rw [pow_succ']
    ring_nf at hb ⊢
    linarith
  have hint : ∀ w : E, ∃ A : ℤ, univariateWalshReal g w = (A : ℝ) := fun w ↦ by
    refine ⟨∑ x : E, (-1 : ℤ) ^ (g x + Algebra.trace (ZMod 2) E (w * x)).val, ?_⟩
    simp [univariateWalshReal]
  exact (real_sq_add_sq_eq_two_pow_odd_of_int (hint b) (hint (b + c)) hsum).1

private lemma even_of_int_sq_eq_two_pow {n : ℕ} {A : ℤ} (h : A ^ 2 = (2 : ℤ) ^ n) : Even n := by
  by_contra hodd
  rw [Nat.not_even_iff_odd] at hodd
  rcases hodd with ⟨m, rfl⟩
  have h0 : A ^ 2 + (0 : ℤ) ^ 2 = (2 : ℤ) ^ (2 * m + 1) := by linarith
  have h2 := (int_sq_add_sq_eq_two_pow_odd h0).2
  have hpos : (0 : ℤ) < (2 : ℤ) ^ (2 * m) := by positivity
  linarith

/-- Any multivariate Boolean bent function `f : (Fin n → ZMod 2) → ZMod 2` forces `n` to be even
(Section 1, line 140). -/
theorem IsMultivariateBent.even {n : ℕ} {f : (Fin n → ZMod 2) → ZMod 2}
    (hf : IsMultivariateBent f) : Even n := by
  have hb := (norm_eq_two_rpow_half_iff_sq _ _).mp (hf 0)
  rw [← ofReal_multivariateWalshReal, Complex.norm_real, Real.norm_eq_abs, sq_abs] at hb
  let A : ℤ := ∑ x : Fin n → ZMod 2, (-1 : ℤ) ^ (f x + (0 : Fin n → ZMod 2) ⬝ᵥ x).val
  have hcast : multivariateWalshReal f 0 = (A : ℝ) := by simp [multivariateWalshReal, A]
  rw [hcast] at hb
  exact even_of_int_sq_eq_two_pow (by exact_mod_cast hb)

/-- Any univariate Boolean bent function `f : E → ZMod 2` forces `[E : 𝔽₂]` to be even
(Section 1, line 140). -/
theorem IsUnivariateBent.even {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E]
    {f : E → ZMod 2} (hf : IsUnivariateBent f) : Even (Module.finrank (ZMod 2) E) := by
  let _ := Fintype.ofFinite E
  have hb := (norm_eq_two_rpow_half_iff_sq _ _).mp (hf 0)
  rw [← ofReal_univariateWalshReal, Complex.norm_real, Real.norm_eq_abs, sq_abs] at hb
  let A : ℤ := ∑ x : E, (-1 : ℤ) ^ (f x + Algebra.trace (ZMod 2) E ((0 : E) * x)).val
  have hcast : univariateWalshReal f 0 = (A : ℝ) := by simp [univariateWalshReal, A]
  rw [hcast] at hb
  exact even_of_int_sq_eq_two_pow (by exact_mod_cast hb)

/-- Canonical bridge between `IsMultivariateBent` on `(Fin n → ZMod 2) → ZMod 2` and
`BooleanFunction.IsBentFunction` via `BooleanFunction.boolVecEquivZMod2`. -/
theorem isMultivariateBent_iff_isBentFunction {n : ℕ} (f : (Fin n → ZMod 2) → ZMod 2) :
    IsMultivariateBent f ↔
      BooleanFunction.IsBentFunction
        (fun x : Fin n → Bool ↦ f (BooleanFunction.boolVecEquivZMod2 n x) == 1) := by
  rw [isMultivariateBent_iff, BooleanFunction.isBentFunction_iff]
  have h0_false : ((0 : ZMod 2) == 1) = false := by decide
  have h1_true : ((1 : ZMod 2) == 1) = true := by decide
  have hsign : ∀ z : ZMod 2, CommunicationComplexity.boolSign (z == 1) = (-1 : ℝ) ^ z.val :=
    fun z ↦ by
      rcases zmod2_eq_zero_or_one z with rfl | rfl
      · rw [h0_false, CommunicationComplexity.boolSign_false, ZMod.val_zero, pow_zero]
      · rw [h1_true, CommunicationComplexity.boolSign_true, ZMod.val_one, pow_one]
  have hval : ∀ ω : Fin n → Bool,
      BooleanFunction.walshHadamardTransform
          (fun x : Fin n → Bool ↦ f (BooleanFunction.boolVecEquivZMod2 n x) == 1) ω =
        (2 : ℝ) ^ (-(n : ℝ) / 2) *
          multivariateWalshReal f (BooleanFunction.boolVecEquivZMod2 n ω) :=
    fun ω ↦ by
    rw [BooleanFunction.walshHadamardTransform_def, multivariateWalshReal_def,
      ← (BooleanFunction.boolVecEquivZMod2 n).sum_comp]
    congr 1
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [BooleanFunction.walshChar_boolSupport_eq_prod, hsign]
    have hprod : ∀ s : Finset (Fin n),
        (∏ i ∈ s, CommunicationComplexity.boolSign (x i && ω i)) =
          (-1 : ℝ) ^
            (∑ i ∈ s, BooleanFunction.boolVecEquivZMod2 n ω i *
              BooleanFunction.boolVecEquivZMod2 n x i).val := fun s ↦ by
      induction s using Finset.induction with
      | empty => simp
      | @insert i s hi ih =>
        rw [Finset.prod_insert hi, Finset.sum_insert hi, ih]
        have h1 : CommunicationComplexity.boolSign (x i && ω i) =
            (-1 : ℝ) ^
              (BooleanFunction.boolVecEquivZMod2 n ω i *
                BooleanFunction.boolVecEquivZMod2 n x i).val := by
          cases hx : x i <;> cases hω : ω i <;>
            simp [BooleanFunction.boolVecEquivZMod2_apply, hx, hω,
              CommunicationComplexity.boolSign_false, CommunicationComplexity.boolSign_true,
              ZMod.val_zero, ZMod.val_one]
        rw [h1]
        generalize BooleanFunction.boolVecEquivZMod2 n ω i *
          BooleanFunction.boolVecEquivZMod2 n x i = a
        generalize ∑ j ∈ s, BooleanFunction.boolVecEquivZMod2 n ω j *
          BooleanFunction.boolVecEquivZMod2 n x j = b
        rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
          rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
          simp [CharTwo.add_self_eq_zero, ZMod.val_zero, ZMod.val_one]
    rw [hprod Finset.univ]
    change (-1 : ℝ) ^ (f (BooleanFunction.boolVecEquivZMod2 n x)).val *
        (-1 : ℝ) ^ (BooleanFunction.boolVecEquivZMod2 n ω ⬝ᵥ
          BooleanFunction.boolVecEquivZMod2 n x).val = _
    generalize f (BooleanFunction.boolVecEquivZMod2 n x) = a
    generalize BooleanFunction.boolVecEquivZMod2 n ω ⬝ᵥ BooleanFunction.boolVecEquivZMod2 n x = b
    rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
      simp [CharTwo.add_self_eq_zero, ZMod.val_zero, ZMod.val_one]
  refine ⟨fun hf ω ↦ ?_, fun hb b ↦ ?_⟩
  · rw [hval ω, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (-(n : ℝ) / 2))]
    have hnorm := hf (BooleanFunction.boolVecEquivZMod2 n ω)
    rw [← ofReal_multivariateWalshReal, Complex.norm_real, Real.norm_eq_abs] at hnorm
    rw [hnorm, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    have hexp : -(n : ℝ) / 2 + (n : ℝ) / 2 = 0 := by ring
    rw [hexp, Real.rpow_zero]
  · let ω := (BooleanFunction.boolVecEquivZMod2 n).symm b
    have hω := hb ω
    rw [hval ω, (BooleanFunction.boolVecEquivZMod2 n).apply_symm_apply b, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (-(n : ℝ) / 2))] at hω
    rw [← ofReal_multivariateWalshReal, Complex.norm_real, Real.norm_eq_abs]
    have hmul : (2 : ℝ) ^ ((n : ℝ) / 2) *
        ((2 : ℝ) ^ (-(n : ℝ) / 2) * |multivariateWalshReal f b|) = (2 : ℝ) ^ ((n : ℝ) / 2) := by
      rw [hω, mul_one]
    rw [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)] at hmul
    have hexp : (n : ℝ) / 2 + -(n : ℝ) / 2 = 0 := by ring
    rw [hexp, Real.rpow_zero, one_mul] at hmul
    exact hmul

/-- The zero Boolean function `0 : (Fin n → ZMod 2) → ZMod 2` is negabent for every `n : ℕ`
(both even and odd `n`, cf. Section 3.2 line 1012). -/
theorem isMultivariateNegabent_zero (n : ℕ) :
    IsMultivariateNegabent (0 : (Fin n → ZMod 2) → ZMod 2) := by
  rw [isMultivariateNegabent_iff, isMultivariateBent4_iff]
  intro b
  have hfact : multivariateNegaTransform (fun _ ↦ 1) 0 b =
      ∏ i : Fin n, ((1 : ℂ) + (-1 : ℂ) ^ (b i).val * Complex.I) := by
    rw [multivariateNegaTransform_def]
    have hterm : ∀ x : Fin n → ZMod 2,
        (-1 : ℂ) ^ ((0 : (Fin n → ZMod 2) → ZMod 2) x + s2Form (fun _ ↦ 1) x + b ⬝ᵥ x).val *
            Complex.I ^ ((fun _ : Fin n ↦ (1 : ZMod 2)) ⬝ᵥ x).val =
          ∏ i : Fin n, ((-1 : ℂ) ^ (b i * x i).val * Complex.I ^ (x i).val) := fun x ↦ by
      rw [Pi.zero_apply, zero_add, add_comm (s2Form _ x), neg_one_pow_zmod2_add, mul_assoc,
        neg_one_pow_s2Form_mul_I_pow_dotProduct]
      simp only [one_mul]
      have hb_prod : ∀ s : Finset (Fin n),
          (-1 : ℂ) ^ (∑ i ∈ s, b i * x i).val =
            ∏ i ∈ s, (-1 : ℂ) ^ (b i * x i).val := fun s ↦ by
        induction s using Finset.induction with
        | empty => simp
        | @insert i s hi ih =>
          rw [Finset.sum_insert hi, Finset.prod_insert hi, neg_one_pow_zmod2_add, ih]
      have hI_prod : ∀ s : Finset (Fin n),
          Complex.I ^ (∑ i ∈ s, (x i).val) = ∏ i ∈ s, Complex.I ^ (x i).val := fun s ↦ by
        induction s using Finset.induction with
        | empty => simp
        | @insert i s hi ih =>
          rw [Finset.sum_insert hi, Finset.prod_insert hi, pow_add, ih]
      rw [dotProduct, hb_prod Finset.univ, hI_prod Finset.univ, ← Finset.prod_mul_distrib]
    simp_rw [hterm]
    have hps :=
      (Fintype.prod_sum fun (i : Fin n) (z : ZMod 2) ↦
        (-1 : ℂ) ^ (b i * z).val * Complex.I ^ z.val).symm
    rw [hps]
    have huniv2 : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [huniv2, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
    simp [ZMod.val_zero, ZMod.val_one]
  rw [hfact, norm_prod]
  have hnorm_each : ∀ i : Fin n,
      ‖(1 : ℂ) + (-1 : ℂ) ^ (b i).val * Complex.I‖ = Real.sqrt 2 := fun i ↦ by
    rcases zmod2_eq_zero_or_one (b i) with h0 | h1
    · rw [h0]
      simp only [ZMod.val_zero, pow_zero, one_mul, Complex.norm_def]
      have hn : Complex.normSq ((1 : ℝ) + (1 : ℝ) * Complex.I) = 2 := by
        rw [Complex.normSq_add_mul_I (1 : ℝ) 1]; norm_num
      have heq : (1 : ℂ) + Complex.I = (1 : ℝ) + (1 : ℝ) * Complex.I := by push_cast; ring
      rw [heq, hn]
    · rw [h1]
      simp only [ZMod.val_one, pow_one, neg_one_mul, ← sub_eq_add_neg, Complex.norm_def]
      have hn : Complex.normSq ((1 : ℝ) + (-1 : ℝ) * Complex.I) = 2 := by
        rw [Complex.normSq_add_mul_I (1 : ℝ) (-1)]; norm_num
      have heq : (1 : ℂ) - Complex.I = (1 : ℝ) + (-1 : ℝ) * Complex.I := by push_cast; ring
      rw [heq, hn]
  simp_rw [hnorm_each]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Real.sqrt_eq_rpow,
    ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1; ring

end Papers.arxiv_2402_05677
