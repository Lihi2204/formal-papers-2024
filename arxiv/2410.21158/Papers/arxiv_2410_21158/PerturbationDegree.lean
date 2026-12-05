module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jinwoo Choi and Dohyeong Kim, "On a weak form of Ennola's conjecture about certain cubic number
fields", arXiv:2410.21158 (published in Research in Number Theory, 2025, DOI:
10.1007/s40993-025-00627-9), https://arxiv.org/abs/2410.21158. Original paper copyright (c)
2024-2025 Jinwoo Choi and Dohyeong Kim, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5,
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2410_21158.NewtonPolynomials

/-!
# Laurent Polynomial Degree API and Perturbation Bounds for Louboutin Polynomials

Formalization under standard Lean axioms of degree/coefficient inequalities on `ℚ[T;T⁻¹]`,
inductive first-order perturbation bounds for the Louboutin polynomials `Ennola.louboutinPoly`,
and three-term signed Laurent polynomial evaluations supporting the proof of Conjecture 2 and
negative-index identities for Jinwoo Choi and Dohyeong Kim, *On a weak form of Ennola's conjecture
about certain cubic number fields* (`arXiv:2410.21158`, *Research in Number Theory*, 2025, DOI
`10.1007/s40993-025-00627-9`).

## Main declarations

- **Laurent polynomial degree and top-coefficient API**:
  - `Ennola.laurent_degree_le_iff`, `Ennola.laurent_degree_lt_iff`,
    `Ennola.laurent_coeff_eq_zero_of_degree_lt`,
    `Ennola.laurent_degree_eq_of_le_of_coeff_ne_zero`.
  - `Ennola.laurent_degree_add_le`, `Ennola.laurent_degree_add_lt`,
    `Ennola.laurent_degree_neg`, `Ennola.laurent_degree_sub_le`,
    `Ennola.laurent_degree_sub_lt`, `Ennola.laurent_degree_mul_le`,
    `Ennola.laurent_degree_mul_lt_left`, `Ennola.laurent_degree_mul_lt_right`,
    `Ennola.laurent_degree_pow_le`, `Ennola.laurent_degree_C_mul_le`,
    `Ennola.laurent_degree_natCast_mul_le`.
  - `Ennola.laurent_coeff_mul_of_degree_le`, `Ennola.laurent_coeff_pow_of_degree_le`,
    `Ennola.laurent_degree_add_eq_left_of_lt`, `Ennola.laurent_degree_pow_add_sub_pow_le`.
- **Inductive perturbation bounds for `louboutinPoly`**:
  - `Ennola.aeval_louboutinPoly_degree_le`, `Ennola.aeval_louboutinPoly_add_pow_degree_lt`,
    `Ennola.aeval_louboutinPoly_sub_degree_le`,
    `Ennola.aeval_louboutinPoly_perturbation_degree_lt`,
    `Ennola.aeval_louboutinPoly_perturbation_coeff`,
    `Ennola.aeval_louboutinPoly_neg_sub_degree_le`,
    `Ennola.aeval_louboutinPoly_neg_perturbation_coeff`.
- **Signed three-term Laurent evaluation**:
  - `Ennola.aeval_louboutinPoly_three_terms`.
-/

public section

namespace Papers.arxiv_2410_21158

open MvPolynomial
open scoped LaurentPolynomial

namespace Ennola

section LaurentDegree

private lemma withBot_lt_coe_iff_le_sub_one {x : WithBot ℤ} {n : ℤ} :
    x < (n : WithBot ℤ) ↔ x ≤ ((n - 1 : ℤ) : WithBot ℤ) := by
  cases x with
  | bot => simp
  | coe m => simp only [WithBot.coe_lt_coe, WithBot.coe_le_coe]; omega

private lemma withBot_coe_le_of_eq {x : WithBot ℤ} {a b : ℤ} (hx : x ≤ (a : WithBot ℤ))
    (hab : a = b) : x ≤ (b : WithBot ℤ) := hab ▸ hx

private lemma withBot_coe_lt_of_eq {x : WithBot ℤ} {a b : ℤ} (hx : x < (a : WithBot ℤ))
    (hab : a = b) : x < (b : WithBot ℤ) := hab ▸ hx

/-- A Laurent polynomial has degree at most `n` if and only if all coefficients above degree `n`
vanish. -/
theorem laurent_degree_le_iff {f : ℚ[T;T⁻¹]} {n : ℤ} :
    f.degree ≤ n ↔ ∀ k : ℤ, n < k → f.coeff k = 0 := by
  rw [LaurentPolynomial.degree, Finset.max_le_iff]
  constructor
  · intro h k hk
    by_contra hne
    have hle : k ≤ n := WithBot.coe_le_coe.mp (h k (Finsupp.mem_support_iff.mpr hne))
    omega
  · intro h k hmem
    apply WithBot.coe_le_coe.mpr
    by_contra hgt
    exact (Finsupp.mem_support_iff.mp hmem) (h k (not_le.mp hgt))

/-- A Laurent polynomial has degree strictly less than `n` if and only if all coefficients at
degree `n` and above vanish. -/
theorem laurent_degree_lt_iff {f : ℚ[T;T⁻¹]} {n : ℤ} :
    f.degree < n ↔ ∀ k : ℤ, n ≤ k → f.coeff k = 0 := by
  rw [withBot_lt_coe_iff_le_sub_one, laurent_degree_le_iff]
  exact ⟨fun h k hk ↦ h k (by omega), fun h k hk ↦ h k (by omega)⟩

/-- If a Laurent polynomial has degree strictly less than `n`, its `n`-th coefficient is zero. -/
theorem laurent_coeff_eq_zero_of_degree_lt {f : ℚ[T;T⁻¹]} {n : ℤ} (h : f.degree < n) :
    f.coeff n = 0 :=
  laurent_degree_lt_iff.mp h n le_rfl

/-- If `f.degree ≤ n` and the `n`-th coefficient of `f` is nonzero, then `f.degree = n`. -/
theorem laurent_degree_eq_of_le_of_coeff_ne_zero {f : ℚ[T;T⁻¹]} {n : ℤ}
    (hle : f.degree ≤ n) (hne : f.coeff n ≠ 0) : f.degree = n :=
  le_antisymm hle (le_of_not_gt fun hlt ↦ hne (laurent_coeff_eq_zero_of_degree_lt hlt))

/-- Degree of a sum of Laurent polynomials is bounded above by a common degree bound. -/
theorem laurent_degree_add_le {f g : ℚ[T;T⁻¹]} {n : ℤ}
    (hf : f.degree ≤ n) (hg : g.degree ≤ n) : (f + g).degree ≤ n := by
  rw [laurent_degree_le_iff] at hf hg ⊢
  intro k hk; simp [hf k hk, hg k hk]

/-- Degree of a sum of Laurent polynomials is strictly below a common strict degree bound. -/
theorem laurent_degree_add_lt {f g : ℚ[T;T⁻¹]} {n : ℤ}
    (hf : f.degree < n) (hg : g.degree < n) : (f + g).degree < n := by
  rw [laurent_degree_lt_iff] at hf hg ⊢
  intro k hk; simp [hf k hk, hg k hk]

/-- Negation preserves the degree of a Laurent polynomial. -/
theorem laurent_degree_neg (f : ℚ[T;T⁻¹]) : (-f).degree = f.degree := by
  rw [LaurentPolynomial.degree, LaurentPolynomial.degree]
  congr 1; ext k; simp

/-- Degree of a difference of Laurent polynomials is bounded above by a common degree bound. -/
theorem laurent_degree_sub_le {f g : ℚ[T;T⁻¹]} {n : ℤ}
    (hf : f.degree ≤ n) (hg : g.degree ≤ n) : (f - g).degree ≤ n := by
  rw [sub_eq_add_neg]; exact laurent_degree_add_le hf (by rwa [laurent_degree_neg])

/-- Degree of a difference of Laurent polynomials is strictly below a common strict bound. -/
theorem laurent_degree_sub_lt {f g : ℚ[T;T⁻¹]} {n : ℤ}
    (hf : f.degree < n) (hg : g.degree < n) : (f - g).degree < n := by
  rw [sub_eq_add_neg]; exact laurent_degree_add_lt hf (by rwa [laurent_degree_neg])

/-- Subadditivity of Laurent polynomial degree under multiplication. -/
theorem laurent_degree_mul_le {f g : ℚ[T;T⁻¹]} {m n : ℤ}
    (hf : f.degree ≤ m) (hg : g.degree ≤ n) : (f * g).degree ≤ ((m + n : ℤ) : WithBot ℤ) := by
  rw [laurent_degree_le_iff] at hf hg ⊢
  intro k hk
  rw [AddMonoidAlgebra.coeff_mul_apply_left, Finsupp.sum]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  have hxm : x ≤ m := by_contra fun hgt ↦ (Finsupp.mem_support_iff.mp hx) (hf x (not_le.mp hgt))
  rw [hg (-x + k) (by omega), mul_zero]

/-- Strict degree bound for a product when the left factor has strict degree bound. -/
theorem laurent_degree_mul_lt_left {f g : ℚ[T;T⁻¹]} {m n : ℤ}
    (hf : f.degree < m) (hg : g.degree ≤ n) : (f * g).degree < ((m + n : ℤ) : WithBot ℤ) := by
  rw [withBot_lt_coe_iff_le_sub_one] at hf ⊢
  exact withBot_coe_le_of_eq (laurent_degree_mul_le hf hg) (by ring)

/-- Strict degree bound for a product when the right factor has strict degree bound. -/
theorem laurent_degree_mul_lt_right {f g : ℚ[T;T⁻¹]} {m n : ℤ}
    (hf : f.degree ≤ m) (hg : g.degree < n) : (f * g).degree < ((m + n : ℤ) : WithBot ℤ) := by
  rw [mul_comm]
  exact withBot_coe_lt_of_eq (laurent_degree_mul_lt_left hg hf) (by ring)

/-- Degree bound for natural-number powers of a Laurent polynomial. -/
theorem laurent_degree_pow_le {f : ℚ[T;T⁻¹]} {d : ℤ} (hf : f.degree ≤ d) (k : ℕ) :
    (f ^ k).degree ≤ (((k : ℤ) * d : ℤ) : WithBot ℤ) := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact (by simp : (1 : ℚ[T;T⁻¹]) = LaurentPolynomial.C 1) ▸ LaurentPolynomial.degree_C_le 1
  | succ k ih =>
    rw [pow_succ]
    exact withBot_coe_le_of_eq (laurent_degree_mul_le ih hf) (by push_cast; ring)

/-- Multiplying a Laurent polynomial by a constant does not increase a degree upper bound. -/
theorem laurent_degree_C_mul_le (q : ℚ) {f : ℚ[T;T⁻¹]} {n : ℤ} (hf : f.degree ≤ n) :
    (LaurentPolynomial.C q * f).degree ≤ n :=
  withBot_coe_le_of_eq (laurent_degree_mul_le (LaurentPolynomial.degree_C_le q) hf) (zero_add n)

/-- Multiplying a Laurent polynomial by a natural scalar preserves any degree upper bound. -/
theorem laurent_degree_natCast_mul_le (k : ℕ) {f : ℚ[T;T⁻¹]} {n : ℤ} (hf : f.degree ≤ n) :
    ((k : ℚ[T;T⁻¹]) * f).degree ≤ n := by
  rw [show (k : ℚ[T;T⁻¹]) = LaurentPolynomial.C (k : ℚ) from
    (map_natCast (LaurentPolynomial.C : ℚ →+* ℚ[T;T⁻¹]) k).symm]
  exact laurent_degree_C_mul_le (k : ℚ) hf

/-- Top-degree coefficient of a product of Laurent polynomials with prescribed degree bounds. -/
theorem laurent_coeff_mul_of_degree_le {f g : ℚ[T;T⁻¹]} {m n : ℤ}
    (hf : f.degree ≤ m) (hg : g.degree ≤ n) : (f * g).coeff (m + n) = f.coeff m * g.coeff n := by
  rw [laurent_degree_le_iff] at hf hg
  rw [AddMonoidAlgebra.coeff_mul_apply_left, Finsupp.sum]
  by_cases hm : m ∈ f.coeff.support
  · rw [Finset.sum_eq_single_of_mem m hm]
    · rw [neg_add_cancel_left]
    · intro x hx hne
      have hxm : x ≤ m :=
        by_contra fun hgt ↦ (Finsupp.mem_support_iff.mp hx) (hf x (not_le.mp hgt))
      rw [hg (-x + (m + n)) (by omega), mul_zero]
  · rw [Finsupp.notMem_support_iff.mp hm, zero_mul]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    have hxm : x ≤ m :=
      by_contra fun hgt ↦ (Finsupp.mem_support_iff.mp hx) (hf x (not_le.mp hgt))
    have hne : x ≠ m := fun heq ↦ hm (heq ▸ hx)
    rw [hg (-x + (m + n)) (by omega), mul_zero]

/-- Top-degree coefficient of a natural-number power of a Laurent polynomial. -/
theorem laurent_coeff_pow_of_degree_le {f : ℚ[T;T⁻¹]} {d : ℤ} (hf : f.degree ≤ d) (k : ℕ) :
    (f ^ k).coeff ((k : ℤ) * d) = (f.coeff d) ^ k := by
  induction k with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    rw [show (1 : ℚ[T;T⁻¹]) = LaurentPolynomial.C 1 by simp, LaurentPolynomial.C_apply]; simp
  | succ k ih =>
    rw [pow_succ, pow_succ, show ((k + 1 : ℕ) : ℤ) * d = (k : ℤ) * d + d by push_cast; ring,
      laurent_coeff_mul_of_degree_le (laurent_degree_pow_le hf k) hf, ih]

/-- Adding a lower-degree Laurent polynomial preserves the exact degree of the dominant term. -/
theorem laurent_degree_add_eq_left_of_lt {f g : ℚ[T;T⁻¹]} {n : ℤ}
    (hf : f.degree = n) (hg : g.degree < n) : (f + g).degree = n := by
  refine laurent_degree_eq_of_le_of_coeff_ne_zero (laurent_degree_add_le hf.le hg.le) ?_
  have hgn : g.coeff n = 0 := laurent_coeff_eq_zero_of_degree_lt hg
  have hfn : f.coeff n ≠ 0 := by
    intro hzero
    have hlt : f.degree < n := laurent_degree_lt_iff.mpr fun k hk ↦
      (eq_or_lt_of_le hk).elim (fun h ↦ h ▸ hzero) (laurent_degree_le_iff.mp hf.le k)
    exact (ne_of_lt hlt) hf
  simpa [hgn] using hfn

/-- Degree bound for the binomial difference `(Y₀ + δY)^k - Y₀^k` under a degree-drop
perturbation `δY`. -/
theorem laurent_degree_pow_add_sub_pow_le {Y₀ δY : ℚ[T;T⁻¹]} {d₂ m : ℤ}
    (hY₀ : Y₀.degree ≤ d₂) (hδY : δY.degree ≤ d₂ - m) (hm : 0 ≤ m) (k : ℕ) :
    ((Y₀ + δY) ^ k - Y₀ ^ k).degree ≤ ((k : ℤ) * d₂ - m : ℤ) := by
  have hY : (Y₀ + δY).degree ≤ d₂ :=
    laurent_degree_add_le hY₀ (hδY.trans (WithBot.coe_le_coe.mpr (by omega)))
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show (Y₀ + δY) ^ (k + 1) - Y₀ ^ (k + 1) =
        Y₀ * ((Y₀ + δY) ^ k - Y₀ ^ k) + δY * (Y₀ + δY) ^ k by ring]
    exact laurent_degree_add_le
      (withBot_coe_le_of_eq (laurent_degree_mul_le hY₀ ih) (by push_cast; ring))
      (withBot_coe_le_of_eq (laurent_degree_mul_le hδY (laurent_degree_pow_le hY k))
        (by push_cast; ring))

end LaurentDegree

section LouboutinPerturbation

private lemma aeval_louboutinPoly_zero (X Y : ℚ[T;T⁻¹]) :
    aeval ![X, Y] (louboutinPoly 0) = -3 := by simp [louboutinPoly_zero]

private lemma aeval_louboutinPoly_one (X Y : ℚ[T;T⁻¹]) :
    aeval ![X, Y] (louboutinPoly 1) = -Y := by simp [louboutinPoly_one]

private lemma aeval_louboutinPoly_two (X Y : ℚ[T;T⁻¹]) :
    aeval ![X, Y] (louboutinPoly 2) = -Y ^ 2 + 2 * X := by simp [louboutinPoly_two]

private lemma aeval_louboutinPoly_three (X Y : ℚ[T;T⁻¹]) :
    aeval ![X, Y] (louboutinPoly 3) = -Y ^ 3 + 3 * X * Y - 3 := by simp [louboutinPoly_three]

private lemma aeval_louboutinPoly_add_three (X Y : ℚ[T;T⁻¹]) (d : ℕ) :
    aeval ![X, Y] (louboutinPoly (d + 3)) =
      Y * aeval ![X, Y] (louboutinPoly (d + 2)) -
        X * aeval ![X, Y] (louboutinPoly (d + 1)) +
        aeval ![X, Y] (louboutinPoly d) := by simp [louboutinPoly_add_three]

private lemma laurent_degree_neg_ofNat_le (n : ℕ) : (-(n : ℚ[T;T⁻¹])).degree ≤ (0 : ℤ) := by
  rw [laurent_degree_neg,
    show (n : ℚ[T;T⁻¹]) = LaurentPolynomial.C (n : ℚ) from
      (map_natCast (LaurentPolynomial.C : ℚ →+* ℚ[T;T⁻¹]) n).symm]
  exact LaurentPolynomial.degree_C_le (n : ℚ)

private lemma laurent_coeff_C_mul (q : ℚ) (f : ℚ[T;T⁻¹]) (k : ℤ) :
    (LaurentPolynomial.C q * f).coeff k = q * f.coeff k := by
  rw [← LaurentPolynomial.smul_eq_C_mul]; rfl

/-- Degree upper bound `(P_d(X, Y)).degree ≤ d * d₂` whenever `X.degree ≤ d₁ ≤ 2 * d₂` and
`Y.degree ≤ d₂` with `0 < d₂`. -/
theorem aeval_louboutinPoly_degree_le {X Y : ℚ[T;T⁻¹]} {d₁ d₂ : ℤ}
    (hd₂ : 0 < d₂) (h2 : d₁ ≤ 2 * d₂) (hX : X.degree ≤ d₁) (hY : Y.degree ≤ d₂) (d : ℕ) :
    (MvPolynomial.aeval ![X, Y] (louboutinPoly d)).degree ≤ (((d : ℤ) * d₂ : ℤ) : WithBot ℤ) := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    match d with
    | 0 =>
      rw [aeval_louboutinPoly_zero, Nat.cast_zero, zero_mul]
      exact laurent_degree_neg_ofNat_le 3
    | 1 =>
      rw [aeval_louboutinPoly_one, laurent_degree_neg, Nat.cast_one, one_mul]
      exact hY
    | 2 =>
      rw [aeval_louboutinPoly_two]
      refine laurent_degree_add_le ?_ ?_
      · rw [laurent_degree_neg]; exact laurent_degree_pow_le hY 2
      · exact (laurent_degree_natCast_mul_le 2 hX).trans
          (WithBot.coe_le_coe.mpr (by push_cast; omega))
    | n + 3 =>
      rw [aeval_louboutinPoly_add_three]
      refine laurent_degree_add_le (laurent_degree_sub_le ?_ ?_) ?_
      · exact withBot_coe_le_of_eq (laurent_degree_mul_le hY (ih (n + 2) (by omega)))
          (by push_cast; ring)
      · exact (laurent_degree_mul_le hX (ih (n + 1) (by omega))).trans
          (WithBot.coe_le_coe.mpr (by push_cast; nlinarith))
      · exact (ih n (by omega)).trans (WithBot.coe_le_coe.mpr (by push_cast; nlinarith))

/-- Leading-term cancellation: when `d₁ < 2 * d₂` and `d ≥ 1`, `P_d(X, Y) + Y ^ d` has degree
strictly less than `d * d₂`. -/
theorem aeval_louboutinPoly_add_pow_degree_lt {X Y : ℚ[T;T⁻¹]} {d₁ d₂ : ℤ}
    (hd₂ : 0 < d₂) (h2 : d₁ < 2 * d₂) (hX : X.degree ≤ d₁) (hY : Y.degree ≤ d₂)
    {d : ℕ} (hd : 1 ≤ d) :
    (MvPolynomial.aeval ![X, Y] (louboutinPoly d) + Y ^ d).degree <
      (((d : ℤ) * d₂ : ℤ) : WithBot ℤ) := by
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    match d with
    | 0 => omega
    | 1 =>
      rw [aeval_louboutinPoly_one, pow_one, neg_add_cancel, LaurentPolynomial.degree_zero]
      exact WithBot.bot_lt_coe _
    | 2 =>
      rw [aeval_louboutinPoly_two, show -Y ^ 2 + 2 * X + Y ^ 2 = 2 * X by ring]
      exact (laurent_degree_natCast_mul_le 2 hX).trans_lt
        (WithBot.coe_lt_coe.mpr (by push_cast; omega))
    | 3 =>
      rw [aeval_louboutinPoly_three,
        show -Y ^ 3 + 3 * X * Y - 3 + Y ^ 3 = 3 * (X * Y) + (-3) by ring]
      refine laurent_degree_add_lt ?_ ?_
      · exact (laurent_degree_natCast_mul_le 3 (laurent_degree_mul_le hX hY)).trans_lt
          (WithBot.coe_lt_coe.mpr (by push_cast; omega))
      · exact (laurent_degree_neg_ofNat_le 3).trans_lt
          (WithBot.coe_lt_coe.mpr (by push_cast; omega))
    | n + 4 =>
      have hrew : aeval ![X, Y] (louboutinPoly (n + 4)) + Y ^ (n + 4) =
          Y * (aeval ![X, Y] (louboutinPoly (n + 3)) + Y ^ (n + 3)) -
            X * aeval ![X, Y] (louboutinPoly (n + 2)) +
            aeval ![X, Y] (louboutinPoly (n + 1)) := by
        rw [aeval_louboutinPoly_add_three X Y (n + 1), pow_succ']; ring
      rw [hrew]
      refine laurent_degree_add_lt (laurent_degree_sub_lt ?_ ?_) ?_
      · exact withBot_coe_lt_of_eq
          (laurent_degree_mul_lt_right hY (ih (n + 3) (by omega) (by omega)))
          (by push_cast; ring)
      · exact (laurent_degree_mul_le hX
          (aeval_louboutinPoly_degree_le hd₂ h2.le hX hY (n + 2))).trans_lt
          (WithBot.coe_lt_coe.mpr (by push_cast; nlinarith))
      · exact (aeval_louboutinPoly_degree_le hd₂ h2.le hX hY (n + 1)).trans_lt
          (WithBot.coe_lt_coe.mpr (by push_cast; nlinarith))

/-- Crude perturbation bound: perturbing `(X₀, Y₀)` by `(δX, δY)` of degree drops at least `m ≥ 0`
changes `P_d` by a Laurent polynomial of degree at most `d * d₂ - m`. -/
theorem aeval_louboutinPoly_sub_degree_le {X₀ Y₀ δX δY : ℚ[T;T⁻¹]} {d₁ d₂ m : ℤ}
    (hd₂ : 0 < d₂) (h2 : d₁ ≤ 2 * d₂) (hm : 0 ≤ m)
    (hX₀ : X₀.degree ≤ d₁) (hY₀ : Y₀.degree ≤ d₂)
    (hδX : δX.degree ≤ d₁ - m) (hδY : δY.degree ≤ d₂ - m) (d : ℕ) :
    (MvPolynomial.aeval ![X₀ + δX, Y₀ + δY] (louboutinPoly d) -
      MvPolynomial.aeval ![X₀, Y₀] (louboutinPoly d)).degree ≤
      (((d : ℤ) * d₂ - m : ℤ) : WithBot ℤ) := by
  have hX : (X₀ + δX).degree ≤ d₁ :=
    laurent_degree_add_le hX₀ (hδX.trans (WithBot.coe_le_coe.mpr (by omega)))
  have hY : (Y₀ + δY).degree ≤ d₂ :=
    laurent_degree_add_le hY₀ (hδY.trans (WithBot.coe_le_coe.mpr (by omega)))
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    match d with
    | 0 =>
      rw [aeval_louboutinPoly_zero, aeval_louboutinPoly_zero, sub_self,
        LaurentPolynomial.degree_zero]
      exact bot_le
    | 1 =>
      rw [aeval_louboutinPoly_one, aeval_louboutinPoly_one,
        show -(Y₀ + δY) - -Y₀ = -δY by ring, laurent_degree_neg, Nat.cast_one, one_mul]
      exact hδY
    | 2 =>
      rw [aeval_louboutinPoly_two, aeval_louboutinPoly_two,
        show (-(Y₀ + δY) ^ 2 + 2 * (X₀ + δX)) - (-Y₀ ^ 2 + 2 * X₀) =
          -((Y₀ + δY) ^ 2 - Y₀ ^ 2) + 2 * δX by ring]
      refine laurent_degree_add_le ?_ ?_
      · rw [laurent_degree_neg]; exact laurent_degree_pow_add_sub_pow_le hY₀ hδY hm 2
      · exact (laurent_degree_natCast_mul_le 2 hδX).trans
          (WithBot.coe_le_coe.mpr (by push_cast; omega))
    | n + 3 =>
      let P := fun k ↦ aeval ![X₀ + δX, Y₀ + δY] (louboutinPoly k)
      let P₀ := fun k ↦ aeval ![X₀, Y₀] (louboutinPoly k)
      have hrew : P (n + 3) - P₀ (n + 3) =
          Y₀ * (P (n + 2) - P₀ (n + 2)) + δY * P (n + 2) -
            X₀ * (P (n + 1) - P₀ (n + 1)) - δX * P (n + 1) + (P n - P₀ n) := by
        simp only [P, P₀, aeval_louboutinPoly_add_three]; ring
      change (P (n + 3) - P₀ (n + 3)).degree ≤ ((((n + 3 : ℕ) : ℤ) * d₂ - m : ℤ) : WithBot ℤ)
      rw [hrew]
      refine laurent_degree_add_le
        (laurent_degree_sub_le (laurent_degree_sub_le (laurent_degree_add_le ?_ ?_) ?_) ?_) ?_
      · exact withBot_coe_le_of_eq (laurent_degree_mul_le hY₀ (ih (n + 2) (by omega)))
          (by push_cast; ring)
      · exact withBot_coe_le_of_eq
          (laurent_degree_mul_le hδY (aeval_louboutinPoly_degree_le hd₂ h2 hX hY (n + 2)))
          (by push_cast; ring)
      · exact (laurent_degree_mul_le hX₀ (ih (n + 1) (by omega))).trans
          (WithBot.coe_le_coe.mpr (by push_cast; nlinarith))
      · exact (laurent_degree_mul_le hδX
          (aeval_louboutinPoly_degree_le hd₂ h2 hX hY (n + 1))).trans
          (WithBot.coe_le_coe.mpr (by push_cast; nlinarith))
      · exact (ih n (by omega)).trans (WithBot.coe_le_coe.mpr (by push_cast; nlinarith))

/-- Sharp first-order perturbation bound: when `d₁ < 2 * d₂`, `0 < m`, and `d ≥ 1`, the difference
`P_d(X₀ + δX, Y₀ + δY) - P_d(X₀, Y₀)` agrees with `-d * Y₀^(d - 1) * δY` up to strictly lower
degree `< d * d₂ - m`. -/
theorem aeval_louboutinPoly_perturbation_degree_lt {X₀ Y₀ δX δY : ℚ[T;T⁻¹]} {d₁ d₂ m : ℤ}
    (hd₂ : 0 < d₂) (h2 : d₁ < 2 * d₂) (hm : 0 < m)
    (hX₀ : X₀.degree ≤ d₁) (hY₀ : Y₀.degree ≤ d₂)
    (hδX : δX.degree ≤ d₁ - m) (hδY : δY.degree ≤ d₂ - m) {d : ℕ} (hd : 1 ≤ d) :
    (MvPolynomial.aeval ![X₀ + δX, Y₀ + δY] (louboutinPoly d) -
      MvPolynomial.aeval ![X₀, Y₀] (louboutinPoly d) +
      (d : ℚ[T;T⁻¹]) * Y₀ ^ (d - 1) * δY).degree < (((d : ℤ) * d₂ - m : ℤ) : WithBot ℤ) := by
  have hX : (X₀ + δX).degree ≤ d₁ :=
    laurent_degree_add_le hX₀ (hδX.trans (WithBot.coe_le_coe.mpr (by omega)))
  have hY : (Y₀ + δY).degree ≤ d₂ :=
    laurent_degree_add_le hY₀ (hδY.trans (WithBot.coe_le_coe.mpr (by omega)))
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    match d with
    | 0 => omega
    | 1 =>
      rw [aeval_louboutinPoly_one, aeval_louboutinPoly_one]
      have h0 : -(Y₀ + δY) - -Y₀ + ((1 : ℕ) : ℚ[T;T⁻¹]) * Y₀ ^ (1 - 1) * δY = 0 := by
        simp only [Nat.cast_one, Nat.sub_self, pow_zero, one_mul]; ring
      rw [h0, LaurentPolynomial.degree_zero]
      exact WithBot.bot_lt_coe _
    | 2 =>
      rw [aeval_louboutinPoly_two, aeval_louboutinPoly_two,
        show (-(Y₀ + δY) ^ 2 + 2 * (X₀ + δX)) - (-Y₀ ^ 2 + 2 * X₀) +
          ((2 : ℕ) : ℚ[T;T⁻¹]) * Y₀ ^ (2 - 1) * δY = -δY ^ 2 + 2 * δX by push_cast; ring]
      refine laurent_degree_add_lt ?_ ?_
      · rw [laurent_degree_neg]
        exact (laurent_degree_pow_le hδY 2).trans_lt
          (WithBot.coe_lt_coe.mpr (by push_cast; omega))
      · exact (laurent_degree_natCast_mul_le 2 hδX).trans_lt
          (WithBot.coe_lt_coe.mpr (by push_cast; omega))
    | 3 =>
      rw [aeval_louboutinPoly_three, aeval_louboutinPoly_three,
        show (-(Y₀ + δY) ^ 3 + 3 * (X₀ + δX) * (Y₀ + δY) - 3) -
          (-Y₀ ^ 3 + 3 * X₀ * Y₀ - 3) + ((3 : ℕ) : ℚ[T;T⁻¹]) * Y₀ ^ (3 - 1) * δY =
          -(3 * (Y₀ * δY ^ 2)) - δY ^ 3 + 3 * (X₀ * δY) + 3 * (δX * Y₀) + 3 * (δX * δY) by
          push_cast; ring]
      refine laurent_degree_add_lt
        (laurent_degree_add_lt (laurent_degree_add_lt (laurent_degree_sub_lt ?_ ?_) ?_) ?_) ?_
      · rw [laurent_degree_neg]
        exact (laurent_degree_natCast_mul_le 3
          (laurent_degree_mul_le hY₀ (laurent_degree_pow_le hδY 2))).trans_lt
          (WithBot.coe_lt_coe.mpr (by push_cast; omega))
      · exact (laurent_degree_pow_le hδY 3).trans_lt
          (WithBot.coe_lt_coe.mpr (by push_cast; omega))
      · exact (laurent_degree_natCast_mul_le 3 (laurent_degree_mul_le hX₀ hδY)).trans_lt
          (WithBot.coe_lt_coe.mpr (by push_cast; omega))
      · exact (laurent_degree_natCast_mul_le 3 (laurent_degree_mul_le hδX hY₀)).trans_lt
          (WithBot.coe_lt_coe.mpr (by push_cast; omega))
      · exact (laurent_degree_natCast_mul_le 3 (laurent_degree_mul_le hδX hδY)).trans_lt
          (WithBot.coe_lt_coe.mpr (by push_cast; omega))
    | n + 4 =>
      let k := n + 1
      let P := fun j ↦ aeval ![X₀ + δX, Y₀ + δY] (louboutinPoly j)
      let P₀ := fun j ↦ aeval ![X₀, Y₀] (louboutinPoly j)
      let δP := fun j ↦ P j - P₀ j
      let Δ := fun j ↦ δP j + (j : ℚ[T;T⁻¹]) * Y₀ ^ (j - 1) * δY
      have hrew : Δ (k + 3) =
          Y₀ * Δ (k + 2) + δY * (P (k + 2) + (Y₀ + δY) ^ (k + 2)) -
            δY * ((Y₀ + δY) ^ (k + 2) - Y₀ ^ (k + 2)) -
            X₀ * δP (k + 1) - δX * P (k + 1) + δP k := by
        simp only [Δ, δP, P, P₀, aeval_louboutinPoly_add_three]
        rw [show k + 3 - 1 = (k + 2 - 1) + 1 by omega, pow_succ']; push_cast; ring
      change (Δ (k + 3)).degree < ((((k + 3 : ℕ) : ℤ) * d₂ - m : ℤ) : WithBot ℤ)
      rw [hrew]
      refine laurent_degree_add_lt
        (laurent_degree_sub_lt
          (laurent_degree_sub_lt
            (laurent_degree_sub_lt (laurent_degree_add_lt ?_ ?_) ?_) ?_) ?_) ?_
      · exact withBot_coe_lt_of_eq
          (laurent_degree_mul_lt_right hY₀ (ih (k + 2) (by omega) (by omega)))
          (by push_cast; ring)
      · exact withBot_coe_lt_of_eq
          (laurent_degree_mul_lt_right hδY
            (aeval_louboutinPoly_add_pow_degree_lt hd₂ h2 hX hY (d := k + 2) (by omega)))
          (by push_cast; ring)
      · exact (laurent_degree_mul_le hδY
          (laurent_degree_pow_add_sub_pow_le hY₀ hδY hm.le (k + 2))).trans_lt
          (WithBot.coe_lt_coe.mpr (by push_cast; nlinarith))
      · exact (laurent_degree_mul_le hX₀
          (aeval_louboutinPoly_sub_degree_le hd₂ h2.le hm.le hX₀ hY₀ hδX hδY (k + 1))).trans_lt
          (WithBot.coe_lt_coe.mpr (by push_cast; nlinarith))
      · exact (laurent_degree_mul_le hδX
          (aeval_louboutinPoly_degree_le hd₂ h2.le hX hY (k + 1))).trans_lt
          (WithBot.coe_lt_coe.mpr (by push_cast; nlinarith))
      · exact (aeval_louboutinPoly_sub_degree_le hd₂ h2.le hm.le hX₀ hY₀ hδX hδY k).trans_lt
          (WithBot.coe_lt_coe.mpr (by push_cast; nlinarith))

/-- Top-degree coefficient of `P_d(X₀ + δX, Y₀ + δY) - P_d(X₀, Y₀)` at degree `d * d₂ - m`. -/
theorem aeval_louboutinPoly_perturbation_coeff {X₀ Y₀ δX δY : ℚ[T;T⁻¹]} {d₁ d₂ m : ℤ}
    (hd₂ : 0 < d₂) (h2 : d₁ < 2 * d₂) (hm : 0 < m)
    (hX₀ : X₀.degree ≤ d₁) (hY₀ : Y₀.degree ≤ d₂)
    (hδX : δX.degree ≤ d₁ - m) (hδY : δY.degree ≤ d₂ - m) {d : ℕ} (hd : 1 ≤ d) :
    (MvPolynomial.aeval ![X₀ + δX, Y₀ + δY] (louboutinPoly d) -
      MvPolynomial.aeval ![X₀, Y₀] (louboutinPoly d)).coeff ((d : ℤ) * d₂ - m) =
      -(d : ℚ) * (Y₀.coeff d₂) ^ (d - 1) * δY.coeff (d₂ - m) := by
  have hzero := laurent_coeff_eq_zero_of_degree_lt
    (aeval_louboutinPoly_perturbation_degree_lt hd₂ h2 hm hX₀ hY₀ hδX hδY hd)
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at hzero
  have hdeg : ((d - 1 : ℕ) : ℤ) * d₂ + (d₂ - m) = (d : ℤ) * d₂ - m := by
    rw [Nat.cast_sub hd, Nat.cast_one]; ring
  have hterm : ((d : ℚ[T;T⁻¹]) * Y₀ ^ (d - 1) * δY).coeff ((d : ℤ) * d₂ - m) =
      (d : ℚ) * (Y₀.coeff d₂) ^ (d - 1) * δY.coeff (d₂ - m) := by
    rw [mul_assoc,
      show (d : ℚ[T;T⁻¹]) = LaurentPolynomial.C (d : ℚ) from
        (map_natCast (LaurentPolynomial.C : ℚ →+* ℚ[T;T⁻¹]) d).symm,
      laurent_coeff_C_mul, ← hdeg,
      laurent_coeff_mul_of_degree_le (laurent_degree_pow_le hY₀ (d - 1)) hδY,
      laurent_coeff_pow_of_degree_le hY₀ (d - 1)]
    ring
  rw [hterm] at hzero
  linarith

/-- Negated-argument crude perturbation bound for `P_d(-(X₀ + δX), -(Y₀ + δY)) - P_d(-X₀, -Y₀)`.
-/
theorem aeval_louboutinPoly_neg_sub_degree_le {X₀ Y₀ δX δY : ℚ[T;T⁻¹]} {d₁ d₂ m : ℤ}
    (hd₂ : 0 < d₂) (h2 : d₁ ≤ 2 * d₂) (hm : 0 ≤ m)
    (hX₀ : X₀.degree ≤ d₁) (hY₀ : Y₀.degree ≤ d₂)
    (hδX : δX.degree ≤ d₁ - m) (hδY : δY.degree ≤ d₂ - m) (d : ℕ) :
    (MvPolynomial.aeval ![-(X₀ + δX), -(Y₀ + δY)] (louboutinPoly d) -
      MvPolynomial.aeval ![-X₀, -Y₀] (louboutinPoly d)).degree ≤
      (((d : ℤ) * d₂ - m : ℤ) : WithBot ℤ) := by
  rw [neg_add X₀ δX, neg_add Y₀ δY]
  exact aeval_louboutinPoly_sub_degree_le hd₂ h2 hm
    (by rwa [laurent_degree_neg]) (by rwa [laurent_degree_neg])
    (by rwa [laurent_degree_neg]) (by rwa [laurent_degree_neg]) d

/-- Negated-argument top-degree coefficient extraction for
`P_d(-(X₀ + δX), -(Y₀ + δY)) - P_d(-X₀, -Y₀)` at degree `d * d₂ - m`. -/
theorem aeval_louboutinPoly_neg_perturbation_coeff {X₀ Y₀ δX δY : ℚ[T;T⁻¹]} {d₁ d₂ m : ℤ}
    (hd₂ : 0 < d₂) (h2 : d₁ < 2 * d₂) (hm : 0 < m)
    (hX₀ : X₀.degree ≤ d₁) (hY₀ : Y₀.degree ≤ d₂)
    (hδX : δX.degree ≤ d₁ - m) (hδY : δY.degree ≤ d₂ - m) {d : ℕ} (hd : 1 ≤ d) :
    (MvPolynomial.aeval ![-(X₀ + δX), -(Y₀ + δY)] (louboutinPoly d) -
      MvPolynomial.aeval ![-X₀, -Y₀] (louboutinPoly d)).coeff ((d : ℤ) * d₂ - m) =
      -((-1 : ℚ) ^ d) * (d : ℚ) * (Y₀.coeff d₂) ^ (d - 1) * δY.coeff (d₂ - m) := by
  rw [neg_add X₀ δX, neg_add Y₀ δY]
  have h := aeval_louboutinPoly_perturbation_coeff hd₂ h2 hm
    (by rwa [laurent_degree_neg]) (by rwa [laurent_degree_neg])
    (by rwa [laurent_degree_neg]) (by rwa [laurent_degree_neg]) hd
  rw [h, AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply,
    AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply, neg_pow]
  have hpow : (-1 : ℚ) ^ d = -((-1 : ℚ) ^ (d - 1)) := by
    conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ]
    ring
  rw [hpow]; ring

end LouboutinPerturbation

section SignedThreeTermEval

private noncomputable def signedTUnit (s : ℚ) (hs : s ^ 2 = 1) (e : ℤ) : ℚ[T;T⁻¹]ˣ where
  val := LaurentPolynomial.C s * LaurentPolynomial.T e
  inv := LaurentPolynomial.C s * LaurentPolynomial.T (-e)
  val_inv := by
    calc (LaurentPolynomial.C s * LaurentPolynomial.T e) *
          (LaurentPolynomial.C s * LaurentPolynomial.T (-e))
      _ = (LaurentPolynomial.C s * LaurentPolynomial.C s) *
          (LaurentPolynomial.T e * LaurentPolynomial.T (-e)) := by ring
      _ = LaurentPolynomial.C (s ^ 2) * LaurentPolynomial.T (e + -e) := by
        rw [← map_mul, ← sq, ← LaurentPolynomial.T_add]
      _ = 1 := by rw [hs, add_neg_cancel, map_one, LaurentPolynomial.T_zero, mul_one]
  inv_val := by
    calc (LaurentPolynomial.C s * LaurentPolynomial.T (-e)) *
          (LaurentPolynomial.C s * LaurentPolynomial.T e)
      _ = (LaurentPolynomial.C s * LaurentPolynomial.C s) *
          (LaurentPolynomial.T (-e) * LaurentPolynomial.T e) := by ring
      _ = LaurentPolynomial.C (s ^ 2) * LaurentPolynomial.T (-e + e) := by
        rw [← map_mul, ← sq, ← LaurentPolynomial.T_add]
      _ = 1 := by rw [hs, neg_add_cancel, map_one, LaurentPolynomial.T_zero, mul_one]

private lemma aeval_int_eq_eval₂ {R : Type*} [CommRing R] [Algebra ℤ R]
    (v : Fin 2 → R) (p : MvPolynomial (Fin 2) ℤ) :
    aeval v p = eval₂ (Int.castRingHom R) v p := by
  rw [aeval_def]; congr 1; exact RingHom.ext_int _ _

/-- General three-term signed Laurent evaluation of `louboutinPoly d`: for exponents summing to
zero and signs `s₁, s₂, s₃ ∈ {-1, 1}` with `s₁ * s₂ * s₃ = 1`, evaluating `P_d` at the pair
`(∑ sᵢ T^{eᵢ}, ∑ sᵢ T^{-eᵢ})` yields `-∑ sᵢ^d T^{-d eᵢ}`. -/
theorem aeval_louboutinPoly_three_terms {e₁ e₂ e₃ : ℤ} (he : e₁ + e₂ + e₃ = 0)
    {s₁ s₂ s₃ : ℚ} (hs₁ : s₁ ^ 2 = 1) (hs₂ : s₂ ^ 2 = 1) (hs₃ : s₃ ^ 2 = 1)
    (hprod : s₁ * s₂ * s₃ = 1) {d : ℕ} (hd : 1 ≤ d) :
    MvPolynomial.aeval
      ![LaurentPolynomial.C s₁ * LaurentPolynomial.T e₁ +
          LaurentPolynomial.C s₂ * LaurentPolynomial.T e₂ +
          LaurentPolynomial.C s₃ * LaurentPolynomial.T e₃,
        LaurentPolynomial.C s₁ * LaurentPolynomial.T (-e₁) +
          LaurentPolynomial.C s₂ * LaurentPolynomial.T (-e₂) +
          LaurentPolynomial.C s₃ * LaurentPolynomial.T (-e₃)]
      (louboutinPoly d) =
      -(LaurentPolynomial.C (s₁ ^ d) * LaurentPolynomial.T (-(d : ℤ) * e₁) +
        LaurentPolynomial.C (s₂ ^ d) * LaurentPolynomial.T (-(d : ℤ) * e₂) +
        LaurentPolynomial.C (s₃ ^ d) * LaurentPolynomial.T (-(d : ℤ) * e₃)) := by
  let x₁ : ℚ[T;T⁻¹]ˣ := signedTUnit s₁ hs₁ e₁
  let x₂ : ℚ[T;T⁻¹]ˣ := signedTUnit s₂ hs₂ e₂
  let x₃ : ℚ[T;T⁻¹]ˣ := signedTUnit s₃ hs₃ e₃
  have hu : x₁ * x₂ * x₃ = 1 := Units.ext <| by
    change (LaurentPolynomial.C s₁ * LaurentPolynomial.T e₁) *
        (LaurentPolynomial.C s₂ * LaurentPolynomial.T e₂) *
        (LaurentPolynomial.C s₃ * LaurentPolynomial.T e₃) = 1
    calc (LaurentPolynomial.C s₁ * LaurentPolynomial.T e₁) *
          (LaurentPolynomial.C s₂ * LaurentPolynomial.T e₂) *
          (LaurentPolynomial.C s₃ * LaurentPolynomial.T e₃)
      _ = (LaurentPolynomial.C s₁ * LaurentPolynomial.C s₂ * LaurentPolynomial.C s₃) *
          (LaurentPolynomial.T e₁ * LaurentPolynomial.T e₂ * LaurentPolynomial.T e₃) := by ring
      _ = LaurentPolynomial.C (s₁ * s₂ * s₃) * LaurentPolynomial.T (e₁ + e₂ + e₃) := by
        rw [← map_mul, ← map_mul, ← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add]
      _ = 1 := by rw [hprod, he, map_one, LaurentPolynomial.T_zero, mul_one]
  have hcor := aeval_louboutinPoly_eq_neg_sum_inv_pow hu hd
  have hpow (s : ℚ) (hs : s ^ 2 = 1) (e : ℤ) :
      ((((signedTUnit s hs e)⁻¹ : ℚ[T;T⁻¹]ˣ) : ℚ[T;T⁻¹]) ^ d) =
        LaurentPolynomial.C (s ^ d) * LaurentPolynomial.T (-(d : ℤ) * e) := by
    change (LaurentPolynomial.C s * LaurentPolynomial.T (-e)) ^ d = _
    rw [mul_pow, ← map_pow, LaurentPolynomial.T_pow, mul_neg, neg_mul]
  rw [aeval_int_eq_eval₂] at hcor
  rw [aeval_int_eq_eval₂]
  have heq : eval₂ (Int.castRingHom ℚ[T;T⁻¹])
        ![LaurentPolynomial.C s₁ * LaurentPolynomial.T e₁ +
            LaurentPolynomial.C s₂ * LaurentPolynomial.T e₂ +
            LaurentPolynomial.C s₃ * LaurentPolynomial.T e₃,
          LaurentPolynomial.C s₁ * LaurentPolynomial.T (-e₁) +
            LaurentPolynomial.C s₂ * LaurentPolynomial.T (-e₂) +
            LaurentPolynomial.C s₃ * LaurentPolynomial.T (-e₃)] (louboutinPoly d) =
      eval₂ (Int.castRingHom ℚ[T;T⁻¹])
        ![(x₁ : ℚ[T;T⁻¹]) + x₂ + x₃,
          ((x₁⁻¹ : ℚ[T;T⁻¹]ˣ) : ℚ[T;T⁻¹]) + ((x₂⁻¹ : ℚ[T;T⁻¹]ˣ) : ℚ[T;T⁻¹]) +
            ((x₃⁻¹ : ℚ[T;T⁻¹]ˣ) : ℚ[T;T⁻¹])] (louboutinPoly d) := rfl
  rw [heq, ← hcor, hpow s₁ hs₁ e₁, hpow s₂ hs₂ e₂, hpow s₃ hs₃ e₃]

end SignedThreeTermEval

end Ennola

end Papers.arxiv_2410_21158
