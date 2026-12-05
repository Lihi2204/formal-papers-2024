module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Abderrahman Baza, Mohamed Rossafi, "On the stability of radical functional equation in modular
space", arXiv:2408.10225 (v1), https://arxiv.org/abs/2408.10225v1. Original paper copyright (c)
2024 Abderrahman Baza, Mohamed Rossafi, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Real Odd Roots and the Radical Functional Equation

This module constructs the genuine odd $s$-th root $\sqrt[s]{x}$ on the entire real line (`Real`)
and develops the algebraic and scaling theory of the radical functional equation
$$\phi(x) + \phi(y) + \phi(z) = q\,\phi\!\left(\sqrt[s]{\frac{x^s + y^s + z^s}{q}}\right)$$
studied in Abderrahman Baza and Mohamed Rossafi, *On the stability of radical functional equation
in modular space* (`arXiv:2408.10225v1`).

Mathlib's real power `Real.rpow` defines $x^y = |x|^y \cos(\pi y)$ for $x < 0$, which does not
agree with the real odd root $\sqrt[s]{x} = -(-x)^{1/s}$ on negative arguments. We therefore
define `Real.oddRoot` by odd extension of $x \mapsto x^{1/s}$ from $[0, \infty)$ to $\mathbb{R}$,
prove its two-sided inverse, multiplicative, order-isomorphism, and homeomorphism laws for `Odd s`,
and establish the oddness, radical-additivity, dyadic scaling, linear closure, and canonical
solution family properties of solutions to the radical functional equation.

## Main declarations

* `Real.oddRoot`: the real odd $s$-th root $\sqrt[s]{x}$, equal to $x^{1/s}$ for $0 \le x$ and
  $-(-x)^{1/s}$ for $x < 0$.
* `Real.oddRoot_def`, `Real.oddRoot_of_nonneg`, `Real.oddRoot_of_neg`, `Real.oddRoot_of_nonpos`,
  `Real.oddRoot_zero`, `Real.oddRoot_one`, `Real.oddRoot_neg`, `Real.oddRoot_nonneg`: evaluation,
  sign, and parity laws.
* `Real.pow_oddRoot`, `Real.oddRoot_pow`, `Real.oddRoot_injective`, `Real.oddRoot_bijective`,
  `Real.oddRoot_eq_zero_iff`, `Real.oddRoot_mul`, `Real.oddRoot_inv`, `Real.oddRoot_div`: inverse
  power, bijectivity, and multiplicative/divisive laws for odd $s$.
* `Real.oddRoot_mul_pow_add_div`, `Real.oddRoot_div_pow_add_div`, `Real.oddRoot_two_pow`,
  `Real.oddRoot_two_rpow_inv_cancel`: homogeneity and dyadic cancellation identities.
* `Real.strictMono_oddRoot`, `Real.oddPowOrderIso`, `Real.oddPowHomeomorph`,
  `Real.continuous_oddRoot`, `Real.oddRoot_three_neg_eight`: strict monotonicity, bundled order
  isomorphism `ℝ ≃o ℝ`, bundled homeomorphism `ℝ ≃ₜ ℝ`, continuity, and $\sqrt[3]{-8} = -2$.
* `RadicalFunctionalEquation.IsRadicalMapping`: predicate that $\phi : \mathbb{R} \to Y$ satisfies
  $\phi(x) + \phi(y) + \phi(z) = q \cdot \phi(\sqrt[s]{(x^s + y^s + z^s)/q})$.
* `RadicalFunctionalEquation.IsRadicalMapping.map_zero`,
  `RadicalFunctionalEquation.IsRadicalMapping.map_neg`,
  `RadicalFunctionalEquation.IsRadicalMapping.map_oddRoot_pow_add_pow`: vanishing at $0$, oddness,
  and $\phi(\sqrt[s]{x^s + y^s}) = \phi(x) + \phi(y)$ for $|q| \le 1$ and odd $s$.
* `RadicalFunctionalEquation.IsRadicalMapping.map_two_rpow_inv_mul`,
  `RadicalFunctionalEquation.IsRadicalMapping.map_two_rpow_inv_mul_nsmul`,
  `RadicalFunctionalEquation.IsRadicalMapping.map_two_rpow_nat_div_mul`,
  `RadicalFunctionalEquation.IsRadicalMapping.two_pow_smul_map_div`,
  `RadicalFunctionalEquation.IsRadicalMapping.inv_two_pow_smul_map_mul`: dyadic scaling laws.
* `RadicalFunctionalEquation.isRadicalMapping_pow_smul`,
  `RadicalFunctionalEquation.isRadicalMapping_pow_smul_iff`,
  `RadicalFunctionalEquation.pow_smul_ne_zero`,
  `RadicalFunctionalEquation.exists_isRadicalMapping_ne_zero`: canonical solution family
  $x \mapsto x^s \cdot v_0$ for $q \ne 0$ and non-triviality when $v_0 \ne 0$.

## Source correspondence

* Abstract (, lines 59–65) and Section 1 (lines 131–135) of `arXiv:2408.10225v1`
  ↔ `Real.oddRoot`, `RadicalFunctionalEquation.IsRadicalMapping`.
* Section 1, Proposition 1.5 and its proof (lines 136–154) of `arXiv:2408.10225v1`
  ↔ `RadicalFunctionalEquation.IsRadicalMapping.map_zero`,
  `RadicalFunctionalEquation.IsRadicalMapping.map_neg`,
  `RadicalFunctionalEquation.IsRadicalMapping.map_oddRoot_pow_add_pow`.

## Formalization Notes

* Statement and proof notes on Section 1 of `arXiv:2408.10225v1`:
  1. Equation `(1.1)` divides by $q$ inside the radical; non-trivial solutions require $q \ne 0$
     (characterized on $x \mapsto x^s \cdot v_0$ by
     `RadicalFunctionalEquation.isRadicalMapping_pow_smul_iff`), whereas Proposition 1.5 only
     evaluates `(1.1)` at triples with $x^s + y^s + z^s = 0$ and holds for all $|q| \le 1$.
  2. Although the abstract states $s \ge 3$ odd, Proposition 1.5 and all dyadic scaling laws hold
     more generally for every odd natural number $s$ (`Odd s`, including $s = 1$).
  3. In the proof of Proposition 1.5 (line 150), the text writes "Letting $y = x$ and
     $z = -\sqrt[s]{x^s + y^s}$" while keeping $x, y \in \mathbb{R}$ independent on line 152; the
     formal proof substitutes $z = -\sqrt[s]{x^s + y^s}$ with arbitrary $x, y \in \mathbb{R}$.
-/

@[expose] public section

namespace Real

/-- The genuine real $s$-th root extended to negative arguments by oddness:
$\mathrm{oddRoot}(s, x) = x^{1/s}$ for $0 \le x$ and $-(-x)^{1/s}$ for $x < 0$. -/
noncomputable def oddRoot (s : ℕ) (x : ℝ) : ℝ :=
  if 0 ≤ x then x ^ ((s : ℝ)⁻¹) else -((-x) ^ ((s : ℝ)⁻¹))

/-- Definitional unfolding of `Real.oddRoot`. -/
theorem oddRoot_def (s : ℕ) (x : ℝ) :
    oddRoot s x = if 0 ≤ x then x ^ ((s : ℝ)⁻¹) else -((-x) ^ ((s : ℝ)⁻¹)) := rfl

/-- On nonnegative reals, `Real.oddRoot s x` agrees with `x ^ ((s : ℝ)⁻¹)`. -/
theorem oddRoot_of_nonneg {s : ℕ} {x : ℝ} (hx : 0 ≤ x) : oddRoot s x = x ^ ((s : ℝ)⁻¹) := by
  simp [oddRoot, hx]

/-- On negative reals, `Real.oddRoot s x` equals `-((-x) ^ ((s : ℝ)⁻¹))`. -/
theorem oddRoot_of_neg {s : ℕ} {x : ℝ} (hx : x < 0) : oddRoot s x = -((-x) ^ ((s : ℝ)⁻¹)) := by
  simp [oddRoot, not_le.mpr hx]

/-- At `0`, `Real.oddRoot s 0 = 0` for every nonzero index `s`. -/
@[simp, grind =]
theorem oddRoot_zero {s : ℕ} (hs : s ≠ 0) : oddRoot s 0 = 0 := by
  rw [oddRoot_of_nonneg le_rfl]
  exact zero_rpow (inv_ne_zero (Nat.cast_ne_zero.mpr hs))

/-- On nonpositive reals, `Real.oddRoot s x` equals `-((-x) ^ ((s : ℝ)⁻¹))` when `s ≠ 0`. -/
theorem oddRoot_of_nonpos {s : ℕ} (hs : s ≠ 0) {x : ℝ} (hx : x ≤ 0) :
    oddRoot s x = -((-x) ^ ((s : ℝ)⁻¹)) := by
  rcases hx.lt_or_eq with hlt | rfl
  · exact oddRoot_of_neg hlt
  · simp [oddRoot_zero hs, zero_rpow (inv_ne_zero (Nat.cast_ne_zero.mpr hs))]

/-- At `1`, `Real.oddRoot s 1 = 1` for every natural number `s`. -/
@[simp, grind =]
theorem oddRoot_one (s : ℕ) : oddRoot s 1 = 1 := by
  rw [oddRoot_of_nonneg zero_le_one, one_rpow]

/-- For nonzero `s`, `Real.oddRoot s` is an odd function on `ℝ`. -/
@[simp, grind =]
theorem oddRoot_neg {s : ℕ} (hs : s ≠ 0) (x : ℝ) : oddRoot s (-x) = -oddRoot s x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [oddRoot_of_neg hx, oddRoot_of_nonneg (neg_nonneg.mpr hx.le), neg_neg]
  · simp [oddRoot_zero hs]
  · rw [oddRoot_of_nonneg hx.le, oddRoot_of_neg (neg_lt_zero.mpr hx), neg_neg]

/-- `Real.oddRoot s x` is nonnegative whenever `0 ≤ x`. -/
theorem oddRoot_nonneg {s : ℕ} {x : ℝ} (hx : 0 ≤ x) : 0 ≤ oddRoot s x := by
  rw [oddRoot_of_nonneg hx]; positivity

/-- Raising `Real.oddRoot s x` to an odd power `s` recovers `x` for all `x : ℝ`. -/
@[simp, grind =]
theorem pow_oddRoot {s : ℕ} (hs : Odd s) (x : ℝ) : (oddRoot s x) ^ s = x := by
  have hs0 : s ≠ 0 := hs.pos.ne'
  rcases le_or_gt 0 x with hx | hx
  · rw [oddRoot_of_nonneg hx]
    exact rpow_inv_natCast_pow hx hs0
  · rw [oddRoot_of_neg hx, hs.neg_pow, rpow_inv_natCast_pow (neg_nonneg.mpr hx.le) hs0, neg_neg]

/-- Taking the odd `s`-th root of `x ^ s` recovers `x` for all `x : ℝ`. -/
@[simp, grind =]
theorem oddRoot_pow {s : ℕ} (hs : Odd s) (x : ℝ) : oddRoot s (x ^ s) = x :=
  hs.strictMono_pow.injective (pow_oddRoot hs (x ^ s))

/-- For odd `s`, `Real.oddRoot s` is injective on `ℝ`. -/
theorem oddRoot_injective {s : ℕ} (hs : Odd s) : Function.Injective (oddRoot s) :=
  Function.LeftInverse.injective (pow_oddRoot hs)

/-- For odd `s`, `Real.oddRoot s` is bijective on `ℝ`. -/
theorem oddRoot_bijective {s : ℕ} (hs : Odd s) : Function.Bijective (oddRoot s) :=
  ⟨oddRoot_injective hs, Function.RightInverse.surjective (oddRoot_pow hs)⟩

/-- For odd `s`, `Real.oddRoot s x = 0` if and only if `x = 0`. -/
@[simp, grind =]
theorem oddRoot_eq_zero_iff {s : ℕ} (hs : Odd s) {x : ℝ} : oddRoot s x = 0 ↔ x = 0 :=
  ⟨fun h ↦ oddRoot_injective hs (h.trans (oddRoot_zero hs.pos.ne').symm),
    fun h ↦ h ▸ oddRoot_zero hs.pos.ne'⟩

/-- For odd `s`, `Real.oddRoot s` distributes over multiplication on all of `ℝ`. -/
theorem oddRoot_mul {s : ℕ} (hs : Odd s) (x y : ℝ) :
    oddRoot s (x * y) = oddRoot s x * oddRoot s y :=
  hs.strictMono_pow.injective <| by rw [pow_oddRoot hs, mul_pow, pow_oddRoot hs, pow_oddRoot hs]

/-- For odd `s`, `Real.oddRoot s` commutes with inversion on all of `ℝ`. -/
@[simp, grind =]
theorem oddRoot_inv {s : ℕ} (hs : Odd s) (x : ℝ) : oddRoot s x⁻¹ = (oddRoot s x)⁻¹ :=
  hs.strictMono_pow.injective <| by rw [pow_oddRoot hs, inv_pow, pow_oddRoot hs]

/-- For odd `s`, `Real.oddRoot s` distributes over division on all of `ℝ`. -/
theorem oddRoot_div {s : ℕ} (hs : Odd s) (x y : ℝ) :
    oddRoot s (x / y) = oddRoot s x / oddRoot s y := by
  rw [div_eq_mul_inv, oddRoot_mul hs, oddRoot_inv hs, ← div_eq_mul_inv]

/-- Multiplicative homogeneity of `Real.oddRoot s (((c * x)^s + (c * y)^s + (c * z)^s) / q)`. -/
theorem oddRoot_mul_pow_add_div {s : ℕ} (hs : Odd s) (c x y z q : ℝ) :
    oddRoot s (((c * x) ^ s + (c * y) ^ s + (c * z) ^ s) / q) =
      c * oddRoot s ((x ^ s + y ^ s + z ^ s) / q) := by
  have hsum : (c * x) ^ s + (c * y) ^ s + (c * z) ^ s = c ^ s * (x ^ s + y ^ s + z ^ s) := by
    simp only [mul_pow]; ring
  rw [hsum, mul_div_assoc, oddRoot_mul hs, oddRoot_pow hs]

/-- Divisive homogeneity of `Real.oddRoot s (((x / c)^s + (y / c)^s + (z / c)^s) / q)`. -/
theorem oddRoot_div_pow_add_div {s : ℕ} (hs : Odd s) (c x y z q : ℝ) :
    oddRoot s (((x / c) ^ s + (y / c) ^ s + (z / c) ^ s) / q) =
      oddRoot s ((x ^ s + y ^ s + z ^ s) / q) / c := by
  have hsum : (x / c) ^ s + (y / c) ^ s + (z / c) ^ s = (x ^ s + y ^ s + z ^ s) / c ^ s := by
    simp only [div_pow]; ring
  rw [hsum, div_right_comm, oddRoot_div hs, oddRoot_pow hs]

/-- Evaluation of `Real.oddRoot s ((2 : ℝ) ^ n)` as `(2 : ℝ) ^ ((n : ℝ) / (s : ℝ))`. -/
theorem oddRoot_two_pow (s n : ℕ) :
    oddRoot s ((2 : ℝ) ^ n) = (2 : ℝ) ^ ((n : ℝ) / (s : ℝ)) := by
  rw [oddRoot_of_nonneg (by positivity), ← rpow_natCast, ← rpow_mul zero_le_two, div_eq_mul_inv]

/-- Dyadic radical cancellation at `(x, x, -2^{1/s} x)` for odd `s`. -/
theorem oddRoot_two_rpow_inv_cancel {s : ℕ} (hs : Odd s) (x q : ℝ) :
    oddRoot s ((x ^ s + x ^ s + (-(2 : ℝ) ^ ((s : ℝ)⁻¹) * x) ^ s) / q) = 0 := by
  have htwo : ((2 : ℝ) ^ ((s : ℝ)⁻¹)) ^ s = 2 := rpow_inv_natCast_pow zero_le_two hs.pos.ne'
  have hneg : (-(2 : ℝ) ^ ((s : ℝ)⁻¹) * x) ^ s = -(2 * x ^ s) := by
    rw [neg_mul, hs.neg_pow, mul_pow, htwo]
  have hzero : (x ^ s + x ^ s + -(2 * x ^ s)) / q = 0 := by ring
  rw [hneg, hzero, oddRoot_zero hs.pos.ne']

/-- For odd `s`, `Real.oddRoot s` is strictly increasing on `ℝ`. -/
theorem strictMono_oddRoot {s : ℕ} (hs : Odd s) : StrictMono (oddRoot s) := fun x y hxy ↦ by
  rwa [← hs.strictMono_pow.lt_iff_lt, pow_oddRoot hs, pow_oddRoot hs]

/-- Order-reflection equivalence for `Real.oddRoot s` with `≤` when `s` is odd. -/
@[simp, grind =]
theorem oddRoot_le_oddRoot_iff {s : ℕ} (hs : Odd s) {x y : ℝ} :
    oddRoot s x ≤ oddRoot s y ↔ x ≤ y :=
  (strictMono_oddRoot hs).le_iff_le

/-- Order-reflection equivalence for `Real.oddRoot s` with `<` when `s` is odd. -/
@[simp, grind =]
theorem oddRoot_lt_oddRoot_iff {s : ℕ} (hs : Odd s) {x y : ℝ} :
    oddRoot s x < oddRoot s y ↔ x < y :=
  (strictMono_oddRoot hs).lt_iff_lt

/-- Bundled order isomorphism `ℝ ≃o ℝ` given by `x ↦ x ^ s` with inverse `Real.oddRoot s`. -/
noncomputable def oddPowOrderIso {s : ℕ} (hs : Odd s) : ℝ ≃o ℝ where
  toFun x := x ^ s
  invFun := oddRoot s
  left_inv := oddRoot_pow hs
  right_inv := pow_oddRoot hs
  map_rel_iff' := hs.strictMono_pow.le_iff_le

@[simp, grind =]
theorem oddPowOrderIso_apply {s : ℕ} (hs : Odd s) (x : ℝ) : oddPowOrderIso hs x = x ^ s := rfl

@[simp, grind =]
theorem oddPowOrderIso_symm_apply {s : ℕ} (hs : Odd s) (x : ℝ) :
    (oddPowOrderIso hs).symm x = oddRoot s x := rfl

/-- Bundled homeomorphism `ℝ ≃ₜ ℝ` given by `x ↦ x ^ s` with inverse `Real.oddRoot s`. -/
noncomputable def oddPowHomeomorph {s : ℕ} (hs : Odd s) : ℝ ≃ₜ ℝ :=
  (oddPowOrderIso hs).toHomeomorph

@[simp, grind =]
theorem oddPowHomeomorph_apply {s : ℕ} (hs : Odd s) (x : ℝ) : oddPowHomeomorph hs x = x ^ s := rfl

@[simp, grind =]
theorem oddPowHomeomorph_symm_apply {s : ℕ} (hs : Odd s) (x : ℝ) :
    (oddPowHomeomorph hs).symm x = oddRoot s x := rfl

/-- For odd `s`, `Real.oddRoot s : ℝ → ℝ` is continuous everywhere on `ℝ`. -/
@[fun_prop]
theorem continuous_oddRoot {s : ℕ} (hs : Odd s) : Continuous (oddRoot s) :=
  (oddPowHomeomorph hs).continuous_symm

/-- Sanity benchmark: the real cube root of `-8` is `-2`. -/
theorem oddRoot_three_neg_eight : oddRoot 3 (-8) = -2 := by
  rw [show (-8 : ℝ) = (-2 : ℝ) ^ 3 by norm_num]
  exact oddRoot_pow ⟨1, rfl⟩ (-2)

end Real

namespace RadicalFunctionalEquation

section General

variable {Y : Type*} [AddCommGroup Y] [Module ℝ Y]

/-- A mapping `ϕ : ℝ → Y` into a real vector space `Y` is a `(s, q)`-radical mapping if
`ϕ x + ϕ y + ϕ z = q • ϕ (Real.oddRoot s ((x ^ s + y ^ s + z ^ s) / q))` for all `x, y, z : ℝ`. -/
def IsRadicalMapping (s : ℕ) (q : ℝ) (ϕ : ℝ → Y) : Prop :=
  ∀ x y z : ℝ, ϕ x + ϕ y + ϕ z = q • ϕ (Real.oddRoot s ((x ^ s + y ^ s + z ^ s) / q))

/-- Definitional unfolding of `IsRadicalMapping`. -/
theorem isRadicalMapping_def (s : ℕ) (q : ℝ) (ϕ : ℝ → Y) :
    IsRadicalMapping s q ϕ =
      ∀ x y z : ℝ, ϕ x + ϕ y + ϕ z = q • ϕ (Real.oddRoot s ((x ^ s + y ^ s + z ^ s) / q)) := rfl

/-- Pointwise characterization of `IsRadicalMapping`. -/
@[simp, grind =]
theorem isRadicalMapping_iff {s : ℕ} {q : ℝ} {ϕ : ℝ → Y} :
    IsRadicalMapping s q ϕ ↔
      ∀ x y z : ℝ, ϕ x + ϕ y + ϕ z = q • ϕ (Real.oddRoot s ((x ^ s + y ^ s + z ^ s) / q)) :=
  Iff.rfl

/-- The zero map `0 : ℝ → Y` satisfies `IsRadicalMapping s q`. -/
theorem isRadicalMapping_zero (s : ℕ) (q : ℝ) : IsRadicalMapping s q (0 : ℝ → Y) := by simp

/-- Solutions of `IsRadicalMapping s q` are closed under pointwise addition. -/
theorem IsRadicalMapping.add {s : ℕ} {q : ℝ} {ϕ ψ : ℝ → Y}
    (hϕ : IsRadicalMapping s q ϕ) (hψ : IsRadicalMapping s q ψ) :
    IsRadicalMapping s q (ϕ + ψ) := fun x y z ↦ by
  simp only [Pi.add_apply, smul_add, ← hϕ x y z, ← hψ x y z]; abel

/-- Solutions of `IsRadicalMapping s q` are closed under pointwise negation. -/
theorem IsRadicalMapping.neg {s : ℕ} {q : ℝ} {ϕ : ℝ → Y}
    (hϕ : IsRadicalMapping s q ϕ) : IsRadicalMapping s q (-ϕ) := fun x y z ↦ by
  simp only [Pi.neg_apply, smul_neg, ← hϕ x y z]; abel

/-- Solutions of `IsRadicalMapping s q` are closed under pointwise subtraction. -/
theorem IsRadicalMapping.sub {s : ℕ} {q : ℝ} {ϕ ψ : ℝ → Y}
    (hϕ : IsRadicalMapping s q ϕ) (hψ : IsRadicalMapping s q ψ) :
    IsRadicalMapping s q (ϕ - ψ) := by
  simpa only [sub_eq_add_neg] using hϕ.add hψ.neg

/-- Solutions of `IsRadicalMapping s q` are closed under real scalar multiplication. -/
theorem IsRadicalMapping.smul {s : ℕ} {q : ℝ} {ϕ : ℝ → Y}
    (hϕ : IsRadicalMapping s q ϕ) (c : ℝ) : IsRadicalMapping s q (c • ϕ) := fun x y z ↦ by
  simp only [Pi.smul_apply, ← smul_add, hϕ x y z, smul_comm c q]

/-- Post-composition with an `ℝ`-linear map preserves `IsRadicalMapping`. -/
theorem IsRadicalMapping.comp_linearMap {Z : Type*} [AddCommGroup Z] [Module ℝ Z]
    {s : ℕ} {q : ℝ} {ϕ : ℝ → Y} (hϕ : IsRadicalMapping s q ϕ) (L : Y →ₗ[ℝ] Z) :
    IsRadicalMapping s q (L ∘ ϕ) := fun x y z ↦ by
  simp only [Function.comp_apply, ← map_add, hϕ x y z, map_smul]

/-- Post-composition with an `ℝ`-linear equivalence preserves and reflects `IsRadicalMapping`. -/
theorem isRadicalMapping_comp_linearEquiv_iff {Z : Type*} [AddCommGroup Z] [Module ℝ Z]
    {s : ℕ} {q : ℝ} {ϕ : ℝ → Y} (e : Y ≃ₗ[ℝ] Z) :
    IsRadicalMapping s q (e ∘ ϕ) ↔ IsRadicalMapping s q ϕ :=
  ⟨fun h ↦ by simpa [Function.comp_def] using h.comp_linearMap e.symm.toLinearMap,
    fun h ↦ h.comp_linearMap e.toLinearMap⟩

/-- Every `(s, q)`-radical mapping with `|q| ≤ 1` maps `0` to `0`. -/
theorem IsRadicalMapping.map_zero {s : ℕ} {q : ℝ} {ϕ : ℝ → Y}
    (hϕ : IsRadicalMapping s q ϕ) (hq1 : |q| ≤ 1) : ϕ 0 = 0 := by
  have hq_le : q ≤ 1 := (abs_le.mp hq1).2
  have h3q : (3 : ℝ) - q ≠ 0 := by linarith
  have h3_eq : ∀ v : Y, (3 : ℝ) • v = v + v + v := fun v ↦ by
    rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num, add_smul, add_smul, one_smul]
  have cancel_three_sub_q : ∀ v : Y, v + v + v = q • v → v = 0 := fun v hv ↦ by
    have hsmul : ((3 : ℝ) - q) • v = 0 := by rw [sub_smul, h3_eq, hv, sub_self]
    exact (smul_eq_zero.mp hsmul).resolve_left h3q
  rcases eq_or_ne s 0 with rfl | hs0
  · let c : ℝ := Real.oddRoot 0 (3 / q)
    have h111 : (1 : ℝ) + 1 + 1 = 3 := by norm_num
    have hc_eq : ϕ c + ϕ c + ϕ c = q • ϕ c := by
      have hstep := hϕ c c c; rwa [pow_zero, h111] at hstep
    have hc : ϕ c = 0 := cancel_three_sub_q (ϕ c) hc_eq
    have h0_eq : ϕ 0 + ϕ 0 + ϕ 0 = 0 := by
      have hstep := hϕ 0 0 0
      rwa [pow_zero, h111, show Real.oddRoot 0 (3 / q) = c from rfl, hc, smul_zero] at hstep
    exact (smul_eq_zero.mp ((h3_eq (ϕ 0)).trans h0_eq)).resolve_left (by norm_num)
  · have h0_eq : ϕ 0 + ϕ 0 + ϕ 0 = q • ϕ 0 := by
      have hstep := hϕ 0 0 0
      rwa [zero_pow hs0, add_zero, add_zero, zero_div, Real.oddRoot_zero hs0] at hstep
    exact cancel_three_sub_q (ϕ 0) h0_eq

/-- Every `(s, q)`-radical mapping with `Odd s` and `|q| ≤ 1` is odd: `ϕ (-x) = -ϕ x`. -/
theorem IsRadicalMapping.map_neg {s : ℕ} {q : ℝ} {ϕ : ℝ → Y}
    (hϕ : IsRadicalMapping s q ϕ) (hs : Odd s) (hq1 : |q| ≤ 1) (x : ℝ) :
    ϕ (-x) = -ϕ x := by
  have hs0 : s ≠ 0 := hs.pos.ne'
  have hstep := hϕ x (-x) 0
  rw [hs.neg_pow, add_neg_cancel, zero_pow hs0, add_zero, zero_div, Real.oddRoot_zero hs0,
    hϕ.map_zero hq1, add_zero, smul_zero] at hstep
  exact eq_neg_of_add_eq_zero_right hstep

/-- Radical additivity of `(s, q)`-radical mappings: for `Odd s` and `|q| ≤ 1`,
`ϕ (Real.oddRoot s (x ^ s + y ^ s)) = ϕ x + ϕ y` for all `x, y : ℝ`. -/
theorem IsRadicalMapping.map_oddRoot_pow_add_pow {s : ℕ} {q : ℝ} {ϕ : ℝ → Y}
    (hϕ : IsRadicalMapping s q ϕ) (hs : Odd s) (hq1 : |q| ≤ 1) (x y : ℝ) :
    ϕ (Real.oddRoot s (x ^ s + y ^ s)) = ϕ x + ϕ y := by
  have hs0 : s ≠ 0 := hs.pos.ne'
  let r : ℝ := Real.oddRoot s (x ^ s + y ^ s)
  have hstep := hϕ x y (-r)
  rw [hϕ.map_neg hs hq1 r, hs.neg_pow, Real.pow_oddRoot hs, add_neg_cancel, zero_div,
    Real.oddRoot_zero hs0, hϕ.map_zero hq1, smul_zero] at hstep
  exact (eq_of_sub_eq_zero (by rwa [← sub_eq_add_neg] at hstep)).symm

/-- Single-step dyadic scaling with `ℝ`-scalar action: for `Odd s` and `|q| ≤ 1`,
`ϕ ((2 : ℝ) ^ ((s : ℝ)⁻¹) * x) = (2 : ℝ) • ϕ x`. -/
theorem IsRadicalMapping.map_two_rpow_inv_mul {s : ℕ} {q : ℝ} {ϕ : ℝ → Y}
    (hϕ : IsRadicalMapping s q ϕ) (hs : Odd s) (hq1 : |q| ≤ 1) (x : ℝ) :
    ϕ ((2 : ℝ) ^ ((s : ℝ)⁻¹) * x) = (2 : ℝ) • ϕ x := by
  have hrad : Real.oddRoot s (x ^ s + x ^ s) = (2 : ℝ) ^ ((s : ℝ)⁻¹) * x := by
    rw [← two_mul, Real.oddRoot_mul hs, Real.oddRoot_of_nonneg zero_le_two, Real.oddRoot_pow hs]
  rw [← hrad, hϕ.map_oddRoot_pow_add_pow hs hq1 x x, two_smul]

/-- Single-step dyadic scaling with `ℕ`-scalar action: for `Odd s` and `|q| ≤ 1`,
`ϕ ((2 : ℝ) ^ ((s : ℝ)⁻¹) * x) = 2 • ϕ x`. -/
theorem IsRadicalMapping.map_two_rpow_inv_mul_nsmul {s : ℕ} {q : ℝ} {ϕ : ℝ → Y}
    (hϕ : IsRadicalMapping s q ϕ) (hs : Odd s) (hq1 : |q| ≤ 1) (x : ℝ) :
    ϕ ((2 : ℝ) ^ ((s : ℝ)⁻¹) * x) = 2 • ϕ x := by
  rw [hϕ.map_two_rpow_inv_mul hs hq1 x, two_smul, two_nsmul]

/-- Iterated dyadic multiplication scaling: for `Odd s`, `|q| ≤ 1`, and `n : ℕ`,
`ϕ ((2 : ℝ) ^ ((n : ℝ) / (s : ℝ)) * x) = ((2 : ℝ) ^ n) • ϕ x`. -/
theorem IsRadicalMapping.map_two_rpow_nat_div_mul {s : ℕ} {q : ℝ} {ϕ : ℝ → Y}
    (hϕ : IsRadicalMapping s q ϕ) (hs : Odd s) (hq1 : |q| ≤ 1) (n : ℕ) (x : ℝ) :
    ϕ ((2 : ℝ) ^ ((n : ℝ) / (s : ℝ)) * x) = ((2 : ℝ) ^ n) • ϕ x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have hexp : ((n + 1 : ℕ) : ℝ) / (s : ℝ) = (s : ℝ)⁻¹ + (n : ℝ) / (s : ℝ) := by push_cast; ring
    rw [hexp, Real.rpow_add zero_lt_two, mul_assoc, hϕ.map_two_rpow_inv_mul hs hq1, ih,
      smul_smul, pow_succ']

/-- Iterated dyadic division scaling: for `Odd s`, `|q| ≤ 1`, and `n : ℕ`,
`((2 : ℝ) ^ n) • ϕ (x / (2 : ℝ) ^ ((n : ℝ) / (s : ℝ))) = ϕ x`. -/
theorem IsRadicalMapping.two_pow_smul_map_div {s : ℕ} {q : ℝ} {ϕ : ℝ → Y}
    (hϕ : IsRadicalMapping s q ϕ) (hs : Odd s) (hq1 : |q| ≤ 1) (n : ℕ) (x : ℝ) :
    ((2 : ℝ) ^ n) • ϕ (x / (2 : ℝ) ^ ((n : ℝ) / (s : ℝ))) = ϕ x := by
  have hpos : (2 : ℝ) ^ ((n : ℝ) / (s : ℝ)) ≠ 0 := by positivity
  have hmul := hϕ.map_two_rpow_nat_div_mul hs hq1 n (x / (2 : ℝ) ^ ((n : ℝ) / (s : ℝ)))
  rwa [mul_div_cancel₀ x hpos, eq_comm] at hmul

/-- Inverse dyadic multiplication scaling: for `Odd s`, `|q| ≤ 1`, and `n : ℕ`,
`((2 : ℝ) ^ n)⁻¹ • ϕ ((2 : ℝ) ^ ((n : ℝ) / (s : ℝ)) * x) = ϕ x`. -/
theorem IsRadicalMapping.inv_two_pow_smul_map_mul {s : ℕ} {q : ℝ} {ϕ : ℝ → Y}
    (hϕ : IsRadicalMapping s q ϕ) (hs : Odd s) (hq1 : |q| ≤ 1) (n : ℕ) (x : ℝ) :
    ((2 : ℝ) ^ n)⁻¹ • ϕ ((2 : ℝ) ^ ((n : ℝ) / (s : ℝ)) * x) = ϕ x := by
  have hpow : (2 : ℝ) ^ n ≠ 0 := by positivity
  rw [hϕ.map_two_rpow_nat_div_mul hs hq1 n x, inv_smul_smul₀ hpow]

/-- Canonical homogeneous solution family: for any vector `v₀ : Y`, odd `s`, and `q ≠ 0`,
`fun x : ℝ ↦ (x ^ s) • v₀` satisfies `IsRadicalMapping s q`. -/
theorem isRadicalMapping_pow_smul {s : ℕ} (hs : Odd s) {q : ℝ} (hq0 : q ≠ 0) (v₀ : Y) :
    IsRadicalMapping s q (fun x : ℝ ↦ (x ^ s) • v₀) := fun x y z ↦ by
  dsimp only
  rw [Real.pow_oddRoot hs, smul_smul, mul_div_cancel₀ _ hq0, add_smul, add_smul]

/-- Exact characterization of when `fun x : ℝ ↦ (x ^ s) • v₀` satisfies `IsRadicalMapping s q`
for odd `s`: either `q ≠ 0` or `v₀ = 0`. -/
theorem isRadicalMapping_pow_smul_iff {s : ℕ} (hs : Odd s) {q : ℝ} (v₀ : Y) :
    IsRadicalMapping s q (fun x : ℝ ↦ (x ^ s) • v₀) ↔ q ≠ 0 ∨ v₀ = 0 := by
  constructor
  · intro h
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨rfl, hv₀⟩
    have h1 := h 1 1 1
    simp only [one_pow, one_smul, zero_smul] at h1
    have h3 : (3 : ℝ) • v₀ = 0 := by
      rwa [show (3 : ℝ) = 1 + 1 + 1 by norm_num, add_smul, add_smul, one_smul]
    exact hv₀ ((smul_eq_zero.mp h3).resolve_left (by norm_num))
  · rintro (hq0 | rfl)
    · exact isRadicalMapping_pow_smul hs hq0 v₀
    · simp

/-- For any nonzero vector `v₀ : Y`, the canonical mapping `fun x : ℝ ↦ (x ^ s) • v₀` is nonzero. -/
theorem pow_smul_ne_zero (s : ℕ) {v₀ : Y} (hv₀ : v₀ ≠ 0) : (fun x : ℝ ↦ (x ^ s) • v₀) ≠ 0 := by
  intro h
  have h1 := congr_fun h 1
  simp only [one_pow, one_smul, Pi.zero_apply] at h1
  exact hv₀ h1

/-- In any nontrivial real vector space `Y`, there exists a nonzero `(s, q)`-radical mapping for
every odd `s` and `q ≠ 0`. -/
theorem exists_isRadicalMapping_ne_zero [Nontrivial Y] {s : ℕ} (hs : Odd s) {q : ℝ}
    (hq0 : q ≠ 0) : ∃ ϕ : ℝ → Y, IsRadicalMapping s q ϕ ∧ ϕ ≠ 0 := by
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : Y)
  exact ⟨fun x ↦ (x ^ s) • v₀, isRadicalMapping_pow_smul hs hq0 v₀, pow_smul_ne_zero s hv₀⟩

end General

end RadicalFunctionalEquation
