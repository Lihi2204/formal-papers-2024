module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eszter Gselmann, Mehak Iqbal, "Quadratic
   functions as solutions of polynomial equations", arXiv:2403.00518 (v1),
   https://arxiv.org/abs/2403.00518v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_00518.AdditiveFunctions
public import Papers.arxiv_2403_00518.MomentSequences

import PaperLib.FieldTheory.RatFunc.PolarConstantTerm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Quadratic Functions as Solutions of Polynomial Equations

This module formalizes the multivariate Bell-polynomial representation for families of quadratic
functions `q : (Fin r → ℕ) → F → K` satisfying the multiplicative generalized moment equation with
generating function `q 0 x = x ^ 2`, the exact characterization of when a multiplicative-additive
component `a α : Fˣ → K` is represented by a second-order derivation `d ∈ 𝒟₂(F, K)`, the automatic
`𝒟₂(F, K)` representation for weight-1 multi-indices, the converse construction, and an explicit
characteristic-zero counterexample over `RatFunc ℚ` for every rank `r > 0` showing that higher-order
components `a α` (specifically at `|α| = 3`) need not admit a `𝒟₂(F, K)` representation, all under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2403_00518.mulSqMul`:
  zero-extension `x ↦ x ^ 2 * a x` of a function `a : Fˣ → K` to `F`, with API lemmas
  `mulSqMul_zero`, `mulSqMul_of_ne_zero`, `mulSqMul_coe`, `mulSqMul_mul`, and
  `mulSqMul_eq_four_mul_sub_sq_iff`.
- `Papers.arxiv_2403_00518.exists_higherDerivation_two_mulAdditive_iff_isQuadraticFun`:
  exact equivalence characterizing when a multiplicative-additive map `f : Fˣ → K` admits
  `d ∈ 𝒟₂(F, K)` with `f x = 4 * d x / x - d (x ^ 2) / x ^ 2` on `Fˣ` in terms of
  `IsQuadraticFun (mulSqMul f)`.
- `Papers.arxiv_2403_00518.multiIndexSize_eq_one_iff`:
  characterization of weight-1 multi-indices as coordinate vectors `Pi.single i 1`.
- `Papers.arxiv_2403_00518.isMulGenMomentSeq_of_quadratic_momentSeq`,
  `Papers.arxiv_2403_00518.existsUnique_mulAdditive_bellPoly_of_isQuadraticFun_momentSeq`,
  `Papers.arxiv_2403_00518.bellPoly_mul_sq_eq_of_isQuadraticFun`:
  unconditional existence and uniqueness of the multiplicative-additive Bell representation
  `q α x = B_α(a(x)) x ^ 2` on `Fˣ` and its extension to all of `F`.
- `Papers.arxiv_2403_00518.exists_higherDerivation_two_of_single_momentSeq`,
  `Papers.arxiv_2403_00518.exists_higherDerivation_two_of_multiIndexSize_eq_one`,
  `Papers.arxiv_2403_00518.quadratic_momentSeq_bellPoly_and_higherDerivation_characterization`:
  automatic `𝒟₂(F, K)` representation for weight-1 multi-indices and the complete repaired
  characterization combining the unique Bell representation with the `IsQuadraticFun (mulSqMul _)`
  criterion for arbitrary multi-indices.
- `Papers.arxiv_2403_00518.satisfiesMulMomentEq_bellPoly_mulSq`,
  `Papers.arxiv_2403_00518.quadratic_momentSeq_of_bellPoly`:
  converse construction of solutions from multiplicative-additive families via Bell polynomials.
- `Papers.arxiv_2403_00518.exists_counterexample_thm_polyEq`,
  `Papers.arxiv_2403_00518.exists_counterexample_thm_polyEq_field`:
  explicit counterexamples on `K = RatFunc ℚ`, `F = ⊤` for every `r > 0` demonstrating that the
  unrestricted `𝒟₂(F, K)` representation fails at weight `3`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2403.00518v1`, Section 2,
subsection "Quadratic functions as solutions of polynomial equations", lines 1389–1450):
- Theorem 8 (`main.tex:1392–1450`):
  `existsUnique_mulAdditive_bellPoly_of_isQuadraticFun_momentSeq`,
  `exists_higherDerivation_two_mulAdditive_iff_isQuadraticFun`,
  `exists_higherDerivation_two_of_multiIndexSize_eq_one`,
  `quadratic_momentSeq_bellPoly_and_higherDerivation_characterization`,
  `quadratic_momentSeq_of_bellPoly`,
  `exists_counterexample_thm_polyEq`,
  `exists_counterexample_thm_polyEq_field`.

## Formalization Notes

In `main.tex:1392–1450` (Theorem 8), the proof applies Theorem 5 to obtain
multiplicative-additive functions `a α : Fˣ → K` with `q α x = B_α(a(x)) x²`, and then invokes
Theorem 7 to assert that every `a α` has the form
`a α x = 4 d_α(x)/x - d_α(x²)/x²` with `d_α ∈ 𝒟₂(F, K)`. However, Theorem 7 applies to `a α` if and
only if the zero-extended product `x ↦ x² a_α(x)` is quadratic on `F`. While this holds
automatically when `|α| = 1` (since `B_{e_i}(a(x)) = a_{e_i}(x)`, so `x² a_{e_i}(x) = q_{e_i}(x)`),
it need not hold for `|α| ≥ 3`: on `K = RatFunc ℚ`, `F = ⊤`, the family
`q_α(x) = (d/dX)^{α₀}(x²)` (when `α_i = 0` for `i ≠ 0`, and `0` otherwise) satisfies all
hypotheses of Theorem 8 for every `r > 0`, yet `x² a_{3 e₀}(x)` fails the parallelogram identity
at `(X, 1)`, so no `d_{3 e₀} ∈ 𝒟₂(⊤, RatFunc ℚ)` exists.
-/

public section

namespace Papers.arxiv_2403_00518

/-! ### 1. Zero-extension and exact `𝒟₂(F, K)` characterization -/

section MulSqExtension

variable {K : Type*} [Field K]

/-- Zero-extension of `x ↦ x ^ 2 * a x` from the multiplicative group `Fˣ` to the subfield `F`. -/
noncomputable def mulSqMul {F : Subfield K} (a : Fˣ → K) (x : F) : K := by
  classical
  exact if hx : x = 0 then 0 else (x : K) ^ 2 * a (Units.mk0 x hx)

@[simp, grind =]
theorem mulSqMul_zero {F : Subfield K} (a : Fˣ → K) : mulSqMul a 0 = 0 := by
  classical
  simp [mulSqMul]

theorem mulSqMul_of_ne_zero {F : Subfield K} (a : Fˣ → K) {x : F} (hx : x ≠ 0) :
    mulSqMul a x = (x : K) ^ 2 * a (Units.mk0 x hx) := by
  classical
  simp [mulSqMul, hx]

@[simp, grind =]
theorem mulSqMul_coe {F : Subfield K} (a : Fˣ → K) (x : Fˣ) :
    mulSqMul a (x : F) = ((x : F) : K) ^ 2 * a x := by
  rw [mulSqMul_of_ne_zero a x.ne_zero]
  simp

/-- If `a : Fˣ → K` is multiplicative-additive, then `mulSqMul a` satisfies the quadratic
multiplicative-additivity equation on `Fˣ`. -/
theorem mulSqMul_mul {F : Subfield K} (a : Fˣ → K)
    (ha : ∀ x y : Fˣ, a (x * y) = a x + a y) (x y : Fˣ) :
    mulSqMul a ((x * y : Fˣ) : F) =
      mulSqMul a (x : F) * ((y : F) : K) ^ 2 + ((x : F) : K) ^ 2 * mulSqMul a (y : F) := by
  have hcoe : (((x * y : Fˣ) : F) : K) = ((x : F) : K) * ((y : F) : K) := by
    change (((x : F) * (y : F) : F) : K) = _
    exact Subfield.coe_mul F (x : F) (y : F)
  rw [mulSqMul_coe, mulSqMul_coe, mulSqMul_coe, ha x y, hcoe, mul_pow]
  ring

/-- For a second-order derivation `d ∈ 𝒟₂(F, K)` and any `f : Fˣ → K`, the quotient formula
`f x = 4 * d x / x - d (x ^ 2) / x ^ 2` on `Fˣ` is equivalent to the polynomial identity
`mulSqMul f x = 4 * x * d x - d (x ^ 2)` on all of `F`. -/
theorem mulSqMul_eq_four_mul_sub_sq_iff {F : Subfield K} {f : Fˣ → K} {d : F → K}
    (hd : IsHigherDerivation F 2 d) :
    (∀ x : Fˣ,
      f x = 4 * d (x : F) / ((x : F) : K) - d ((x : F) ^ 2) / ((x : F) : K) ^ 2) ↔
    ∀ x : F, mulSqMul f x = 4 * (x : K) * d x - d (x ^ 2) := by
  constructor
  · intro h x
    by_cases hx : x = 0
    · subst hx
      simp [hd.map_zero]
    · have hxK : (x : K) ≠ 0 := by exact_mod_cast hx
      have hu := h (Units.mk0 x hx)
      rw [mulSqMul_of_ne_zero f hx, hu]
      simp only [Units.val_mk0]
      field_simp [hxK]
  · intro h x
    have hxK : ((x : F) : K) ≠ 0 := by exact_mod_cast x.ne_zero
    have hx := h (x : F)
    rw [mulSqMul_coe] at hx
    field_simp [hxK]
    linear_combination hx

/-- Exact characterization of when a multiplicative-additive map `f : Fˣ → K` in characteristic
zero admits a second-order derivation representation
`f x = 4 * d x / x - d (x ^ 2) / x ^ 2` with `d ∈ 𝒟₂(F, K)`: this holds if and only if the
zero-extended product `mulSqMul f` is a quadratic function on `F`. -/
theorem exists_higherDerivation_two_mulAdditive_iff_isQuadraticFun [CharZero K]
    {F : Subfield K} {f : Fˣ → K} (hf : ∀ x y : Fˣ, f (x * y) = f x + f y) :
    (∃ d : F → K, IsHigherDerivation F 2 d ∧
      ∀ x : Fˣ,
        f x = 4 * d (x : F) / ((x : F) : K) - d ((x : F) ^ 2) / ((x : F) : K) ^ 2) ↔
    IsQuadraticFun (mulSqMul f) := by
  constructor
  · rintro ⟨d, hd, hfd⟩
    have hfun : mulSqMul f = fun x : F ↦ 4 * (x : K) * d x - d (x ^ 2) :=
      funext ((mulSqMul_eq_four_mul_sub_sq_iff hd).mp hfd)
    rw [hfun]
    exact isQuadraticFun_four_mul_sub_sq hd
  · intro hq
    obtain ⟨d, hd, hqd⟩ :=
      exists_higherDerivation_two_of_isQuadraticFun_mulAdditive hq (mulSqMul_mul f hf)
    exact ⟨d, hd, (mulSqMul_eq_four_mul_sub_sq_iff hd).mpr hqd⟩

end MulSqExtension

/-! ### 2. Bell representation and repaired Theorem 8 -/

section BellRepresentation

variable {K : Type*} [Field K]

/-- A multi-index `α : Fin r → ℕ` has total weight `1` if and only if it is a coordinate basis
vector `Pi.single i 1`. -/
theorem multiIndexSize_eq_one_iff {r : ℕ} {α : Fin r → ℕ} :
    multiIndexSize α = 1 ↔ ∃ i : Fin r, α = Pi.single i 1 := by
  constructor
  · intro h
    have hex : ∃ i : Fin r, α i ≠ 0 := by
      by_contra! h0
      have hzero : multiIndexSize α = 0 := by
        rw [multiIndexSize_def]
        exact Finset.sum_eq_zero fun i _ ↦ h0 i
      omega
    obtain ⟨i, hi⟩ := hex
    have hsplit : α i + ∑ j ∈ Finset.univ.erase i, α j = 1 := by
      rw [← h, multiIndexSize_def, Finset.add_sum_erase Finset.univ α (Finset.mem_univ i)]
    have hai : α i = 1 := by omega
    have hrest : ∑ j ∈ Finset.univ.erase i, α j = 0 := by omega
    refine ⟨i, funext fun j ↦ ?_⟩
    rcases eq_or_ne j i with rfl | hne
    · simp [hai]
    · have hj : α j = 0 :=
        (Finset.sum_eq_zero_iff.mp hrest) j (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩)
      simp [Pi.single_eq_of_ne hne, hj]
  · rintro ⟨i, rfl⟩
    exact multiIndexSize_single i 1

/-- Restricting a solution family `q : (Fin r → ℕ) → F → K` with `q 0 x = x ^ 2` to `Fˣ` yields a
multiplicative generalized moment sequence of rank `r`. -/
theorem isMulGenMomentSeq_of_quadratic_momentSeq {F : Subfield K} {r : ℕ}
    {q : (Fin r → ℕ) → F → K} (hq0 : ∀ x : F, q 0 x = (x : K) ^ 2)
    (hmom : ∀ (α : Fin r → ℕ) (x y : Fˣ),
      q α ((x * y : Fˣ) : F) =
        ∑ β ∈ Finset.Iic α, (multiIndexChoose α β : K) * q β (x : F) * q (α - β) (y : F)) :
    IsMulGenMomentSeq r (fun α (x : Fˣ) ↦ q α (x : F)) := by
  rw [isMulGenMomentSeq_iff]
  refine ⟨fun h0 ↦ ?_, hmom⟩
  have h1 : q 0 (1 : F) = 0 := congrFun h0 1
  rw [hq0 1, OneMemClass.coe_one, one_pow] at h1
  exact one_ne_zero h1

/-- Unconditional Bell-polynomial representation for solutions of the multiplicative moment
equation with `q 0 x = x ^ 2` in characteristic zero: there exists a unique family
`a : (Fin r → ℕ) → Fˣ → K` with `a 0 = 0` such that each `a α` is multiplicative-additive and
`q α x = B_α(a(x)) x ^ 2` on `Fˣ`. -/
theorem existsUnique_mulAdditive_bellPoly_of_isQuadraticFun_momentSeq [CharZero K]
    {F : Subfield K} {r : ℕ} {q : (Fin r → ℕ) → F → K}
    (hq0 : ∀ x : F, q 0 x = (x : K) ^ 2)
    (hmom : ∀ (α : Fin r → ℕ) (x y : Fˣ),
      q α ((x * y : Fˣ) : F) =
        ∑ β ∈ Finset.Iic α, (multiIndexChoose α β : K) * q β (x : F) * q (α - β) (y : F)) :
    ∃! a : (Fin r → ℕ) → Fˣ → K,
      a 0 = 0 ∧
      (∀ (α : Fin r → ℕ) (x y : Fˣ), a α (x * y) = a α x + a α y) ∧
      (∀ (α : Fin r → ℕ) (x : Fˣ),
        q α (x : F) = evalMvBellPoly (fun β ↦ a β x) α * ((x : F) : K) ^ 2) := by
  have hgen := isMulGenMomentSeq_of_quadratic_momentSeq hq0 hmom
  obtain ⟨a, ha0, hamul, harep, huniq⟩ := exists_mulAdditive_bellPoly_of_isMulGenMomentSeq hgen
  refine ⟨a, ⟨ha0, hamul, fun α x ↦ by simpa [hq0 (x : F)] using harep α x⟩, ?_⟩
  rintro a' ⟨ha'0, _, ha'rep⟩
  exact huniq a' ha'0 fun α x ↦ by simpa [hq0 (x : F)] using ha'rep α x

/-- For a quadratic family `q` satisfying `q α x = B_α(a(x)) x ^ 2` on `Fˣ`, the same identity
holds on all of `F` for any extension `aExt : (Fin r → ℕ) → F → K` agreeing with `a` on `Fˣ`
(since `q α 0 = 0`). -/
theorem bellPoly_mul_sq_eq_of_isQuadraticFun [CharZero K] {F : Subfield K} {r : ℕ}
    {q : (Fin r → ℕ) → F → K} {a : (Fin r → ℕ) → Fˣ → K} {aExt : (Fin r → ℕ) → F → K}
    (hq : ∀ α : Fin r → ℕ, IsQuadraticFun (q α))
    (hrep : ∀ (α : Fin r → ℕ) (x : Fˣ),
      q α (x : F) = evalMvBellPoly (fun β ↦ a β x) α * ((x : F) : K) ^ 2)
    (hext : ∀ (β : Fin r → ℕ) (x : Fˣ), aExt β (x : F) = a β x)
    (α : Fin r → ℕ) (x : F) :
    q α x = evalMvBellPoly (fun β ↦ aExt β x) α * (x : K) ^ 2 := by
  by_cases hx : x = 0
  · subst hx
    simp [(hq α).map_zero]
  · let u : Fˣ := Units.mk0 x hx
    have hfun : (fun β ↦ aExt β x) = fun β ↦ a β u := funext fun β ↦ hext β u
    rw [hfun]
    simpa [u] using hrep α u

/-- For every coordinate multi-index `Pi.single i 1`, the Bell component `a (Pi.single i 1)` and
the quadratic function `q (Pi.single i 1)` unconditionally admit a second-order derivation
representation `d ∈ 𝒟₂(F, K)`. -/
theorem exists_higherDerivation_two_of_single_momentSeq [CharZero K] {F : Subfield K} {r : ℕ}
    {q : (Fin r → ℕ) → F → K} {a : (Fin r → ℕ) → Fˣ → K}
    (hq : ∀ α : Fin r → ℕ, IsQuadraticFun (q α))
    (hamul : ∀ (α : Fin r → ℕ) (x y : Fˣ), a α (x * y) = a α x + a α y)
    (hrep : ∀ (α : Fin r → ℕ) (x : Fˣ),
      q α (x : F) = evalMvBellPoly (fun β ↦ a β x) α * ((x : F) : K) ^ 2)
    (i : Fin r) :
    ∃ d : F → K, IsHigherDerivation F 2 d ∧
      (∀ x : Fˣ,
        a (Pi.single i 1) x =
          4 * d (x : F) / ((x : F) : K) - d ((x : F) ^ 2) / ((x : F) : K) ^ 2) ∧
      ∀ x : F, q (Pi.single i 1) x = 4 * (x : K) * d x - d (x ^ 2) := by
  have heq : q (Pi.single i 1) = mulSqMul (a (Pi.single i 1)) := by
    funext x
    by_cases hx : x = 0
    · subst hx
      simp [(hq (Pi.single i 1)).map_zero]
    · let u : Fˣ := Units.mk0 x hx
      have hxu := hrep (Pi.single i 1) u
      rw [evalMvBellPoly_single] at hxu
      rw [mulSqMul_of_ne_zero _ hx]
      simpa [u, mul_comm] using hxu
  have hq_mul : IsQuadraticFun (mulSqMul (a (Pi.single i 1))) := heq ▸ hq (Pi.single i 1)
  obtain ⟨d, hd, had⟩ :=
    (exists_higherDerivation_two_mulAdditive_iff_isQuadraticFun (hamul (Pi.single i 1))).mpr hq_mul
  refine ⟨d, hd, had, fun x ↦ ?_⟩
  rw [heq]
  exact (mulSqMul_eq_four_mul_sub_sq_iff hd).mp had x

/-- For every weight-1 multi-index `α` (`multiIndexSize α = 1`), both `a α` and `q α`
unconditionally admit a second-order derivation `d ∈ 𝒟₂(F, K)`. -/
theorem exists_higherDerivation_two_of_multiIndexSize_eq_one [CharZero K] {F : Subfield K}
    {r : ℕ} {q : (Fin r → ℕ) → F → K} {a : (Fin r → ℕ) → Fˣ → K}
    (hq : ∀ α : Fin r → ℕ, IsQuadraticFun (q α))
    (hamul : ∀ (α : Fin r → ℕ) (x y : Fˣ), a α (x * y) = a α x + a α y)
    (hrep : ∀ (α : Fin r → ℕ) (x : Fˣ),
      q α (x : F) = evalMvBellPoly (fun β ↦ a β x) α * ((x : F) : K) ^ 2)
    {α : Fin r → ℕ} (hα : multiIndexSize α = 1) :
    ∃ d : F → K, IsHigherDerivation F 2 d ∧
      (∀ x : Fˣ,
        a α x = 4 * d (x : F) / ((x : F) : K) - d ((x : F) ^ 2) / ((x : F) : K) ^ 2) ∧
      ∀ x : F, q α x = 4 * (x : K) * d x - d (x ^ 2) := by
  obtain ⟨i, rfl⟩ := multiIndexSize_eq_one_iff.mp hα
  exact exists_higherDerivation_two_of_single_momentSeq hq hamul hrep i

/-- Complete repaired characterization for quadratic families satisfying the multiplicative moment
equation with `q 0 x = x ^ 2` in characteristic zero:
1. there exists a unique multiplicative-additive sequence `a : (Fin r → ℕ) → Fˣ → K` with
   `a 0 = 0` such that `q α x = B_α(a(x)) x ^ 2` on `Fˣ` (and on all of `F` upon arbitrary
   extension at `0`);
2. every weight-1 component (`multiIndexSize α = 1`) unconditionally admits `d ∈ 𝒟₂(F, K)`;
3. an arbitrary component `a α` admits `d ∈ 𝒟₂(F, K)` with
   `a α x = 4 * d x / x - d (x ^ 2) / x ^ 2` if and only if `mulSqMul (a α)` is quadratic. -/
theorem quadratic_momentSeq_bellPoly_and_higherDerivation_characterization [CharZero K]
    {F : Subfield K} {r : ℕ} {q : (Fin r → ℕ) → F → K}
    (hq : ∀ α : Fin r → ℕ, IsQuadraticFun (q α))
    (hq0 : ∀ x : F, q 0 x = (x : K) ^ 2)
    (hmom : ∀ (α : Fin r → ℕ) (x y : Fˣ),
      q α ((x * y : Fˣ) : F) =
        ∑ β ∈ Finset.Iic α, (multiIndexChoose α β : K) * q β (x : F) * q (α - β) (y : F)) :
    ∃! a : (Fin r → ℕ) → Fˣ → K,
      a 0 = 0 ∧
      (∀ (α : Fin r → ℕ) (x y : Fˣ), a α (x * y) = a α x + a α y) ∧
      (∀ (α : Fin r → ℕ) (x : Fˣ),
        q α (x : F) = evalMvBellPoly (fun β ↦ a β x) α * ((x : F) : K) ^ 2) ∧
      (∀ α : Fin r → ℕ, multiIndexSize α = 1 →
        ∃ d : F → K, IsHigherDerivation F 2 d ∧
          (∀ x : Fˣ,
            a α x = 4 * d (x : F) / ((x : F) : K) - d ((x : F) ^ 2) / ((x : F) : K) ^ 2) ∧
          ∀ x : F, q α x = 4 * (x : K) * d x - d (x ^ 2)) ∧
      ∀ α : Fin r → ℕ,
        (∃ d : F → K, IsHigherDerivation F 2 d ∧
          ∀ x : Fˣ,
            a α x = 4 * d (x : F) / ((x : F) : K) - d ((x : F) ^ 2) / ((x : F) : K) ^ 2) ↔
        IsQuadraticFun (mulSqMul (a α)) := by
  obtain ⟨a, ⟨ha0, hamul, hrep⟩, huniq⟩ :=
    existsUnique_mulAdditive_bellPoly_of_isQuadraticFun_momentSeq hq0 hmom
  refine ⟨a, ⟨ha0, hamul, hrep,
    fun α hα ↦ exists_higherDerivation_two_of_multiIndexSize_eq_one hq hamul hrep hα,
    fun α ↦ exists_higherDerivation_two_mulAdditive_iff_isQuadraticFun (hamul α)⟩, ?_⟩
  rintro a' ⟨ha'0, ha'mul, ha'rep, _, _⟩
  exact huniq a' ⟨ha'0, ha'mul, ha'rep⟩

/-- Converse moment equation for Bell-polynomial families: given any multiplicative-additive
sequence `a : (Fin r → ℕ) → Fˣ → K` in characteristic zero, the zero-extended family
`q α := mulSqMul (fun x ↦ B_α(a(x)))` satisfies `q 0 x = x ^ 2` for all `x : F` and the
multiplicative moment equation on `Fˣ`. -/
theorem satisfiesMulMomentEq_bellPoly_mulSq [CharZero K] {F : Subfield K} {r : ℕ}
    (a : (Fin r → ℕ) → Fˣ → K)
    (ha : ∀ (β : Fin r → ℕ) (x y : Fˣ), a β (x * y) = a β x + a β y) :
    let q : (Fin r → ℕ) → F → K := fun α ↦ mulSqMul (fun x : Fˣ ↦ evalMvBellPoly (fun β ↦ a β x) α)
    (∀ x : F, q 0 x = (x : K) ^ 2) ∧
      ∀ (α : Fin r → ℕ) (x y : Fˣ),
        q α ((x * y : Fˣ) : F) =
          ∑ β ∈ Finset.Iic α, (multiIndexChoose α β : K) * q β (x : F) * q (α - β) (y : F) := by
  dsimp only
  constructor
  · intro x
    by_cases hx : x = 0
    · subst hx; simp
    · rw [mulSqMul_of_ne_zero _ hx, evalMvBellPoly_zero, mul_one]
  · let m : Fˣ → K := fun x ↦ ((x : F) : K) ^ 2
    have hm : IsMulExponential m := by
      rw [isMulExponential_iff]
      refine ⟨fun hm0 ↦ ?_, fun x y ↦ ?_⟩
      · have h1 : m 1 = 0 := congrFun hm0 1
        simp [m] at h1
      · have hcoe : (((x * y : Fˣ) : F) : K) = ((x : F) : K) * ((y : F) : K) := by
          change (((x : F) * (y : F) : F) : K) = _
          exact Subfield.coe_mul F (x : F) (y : F)
        simp only [m, hcoe, mul_pow]
    obtain ⟨hgen, _⟩ := isMulGenMomentSeq_of_bellPoly hm a ha
    have hmom := (isMulGenMomentSeq_iff.mp hgen).2
    intro α x y
    rw [mulSqMul_coe]
    simpa [mulSqMul_coe, m, mul_comm] using hmom α x y

/-- If `a : (Fin r → ℕ) → Fˣ → K` is multiplicative-additive and each zero-extended Bell function
`q α := mulSqMul (fun x ↦ B_α(a(x)))` is quadratic on `F`, then `q` is a family of quadratic
functions with `q 0 x = x ^ 2` satisfying the multiplicative generalized moment equation on
`Fˣ`. -/
theorem quadratic_momentSeq_of_bellPoly [CharZero K] {F : Subfield K} {r : ℕ}
    (a : (Fin r → ℕ) → Fˣ → K)
    (ha : ∀ (β : Fin r → ℕ) (x y : Fˣ), a β (x * y) = a β x + a β y)
    (hq : ∀ α : Fin r → ℕ,
      IsQuadraticFun (mulSqMul (fun x : Fˣ ↦ evalMvBellPoly (fun β ↦ a β x) α))) :
    let q : (Fin r → ℕ) → F → K := fun α ↦ mulSqMul (fun x : Fˣ ↦ evalMvBellPoly (fun β ↦ a β x) α)
    (∀ α : Fin r → ℕ, IsQuadraticFun (q α)) ∧
      (∀ x : F, q 0 x = (x : K) ^ 2) ∧
      ∀ (α : Fin r → ℕ) (x y : Fˣ),
        q α ((x * y : Fˣ) : F) =
          ∑ β ∈ Finset.Iic α, (multiIndexChoose α β : K) * q β (x : F) * q (α - β) (y : F) :=
  ⟨hq, satisfiesMulMomentEq_bellPoly_mulSq a ha⟩

end BellRepresentation

/-! ### 3. Explicit counterexample to the unrestricted `𝒟₂(F, K)` claim for every `r > 0` -/

section Counterexample

private theorem ratFunc_derivation_mul {L : Type*} [Field L] (f g : RatFunc L) :
    RatFunc.derivation L (f * g) = f * RatFunc.derivation L g + RatFunc.derivation L f * g := by
  rw [(RatFunc.derivation L).leibniz f g, smul_eq_mul, smul_eq_mul, mul_comm g]

private theorem ratFunc_derivation_natCast (n : ℕ) :
    RatFunc.derivation ℚ (n : RatFunc ℚ) = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, map_add, ih, zero_add]
    have h1 : (1 : RatFunc ℚ) = RatFunc.C 1 := by simp
    rw [h1, RatFunc.derivation_C]

private theorem ratFunc_derivation_natCast_mul (n : ℕ) (f : RatFunc ℚ) :
    RatFunc.derivation ℚ ((n : RatFunc ℚ) * f) = (n : RatFunc ℚ) * RatFunc.derivation ℚ f := by
  rw [ratFunc_derivation_mul, ratFunc_derivation_natCast, zero_mul, add_zero]

private theorem ne_zero_of_derivation_eq_one {u : RatFunc ℚ}
    (hu : RatFunc.derivation ℚ u = 1) : u ≠ 0 := by
  intro h0
  rw [h0, map_zero] at hu
  exact zero_ne_one hu

private noncomputable def iterDeriv (n : ℕ) (f : RatFunc ℚ) : RatFunc ℚ :=
  (RatFunc.derivation ℚ)^[n] f

private theorem iterDeriv_zero (f : RatFunc ℚ) : iterDeriv 0 f = f := rfl

private theorem iterDeriv_succ (n : ℕ) (f : RatFunc ℚ) :
    iterDeriv (n + 1) f = RatFunc.derivation ℚ (iterDeriv n f) :=
  Function.iterate_succ_apply' (RatFunc.derivation ℚ) n f

private theorem iterDeriv_add (n : ℕ) (f g : RatFunc ℚ) :
    iterDeriv n (f + g) = iterDeriv n f + iterDeriv n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterDeriv_succ, iterDeriv_succ, iterDeriv_succ, ih, map_add]

private theorem iterDeriv_leibniz (n : ℕ) (f g : RatFunc ℚ) :
    iterDeriv n (f * g) =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : RatFunc ℚ) * iterDeriv k f * iterDeriv (n - k) g := by
  induction n with
  | zero => simp [iterDeriv_zero]
  | succ n ih =>
    rw [iterDeriv_succ, ih, map_sum]
    have hterm :
        ∀ k ∈ Finset.range (n + 1),
          RatFunc.derivation ℚ
              ((n.choose k : RatFunc ℚ) * iterDeriv k f * iterDeriv (n - k) g) =
            (n.choose k : RatFunc ℚ) * iterDeriv k f * iterDeriv (n + 1 - k) g +
              (n.choose k : RatFunc ℚ) * iterDeriv (k + 1) f * iterDeriv (n - k) g := by
      intro k hk
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [mul_assoc, ratFunc_derivation_natCast_mul, ratFunc_derivation_mul,
        ← iterDeriv_succ, ← iterDeriv_succ, Nat.sub_add_comm hkn]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    rw [Finset.sum_range_succ', Finset.sum_range_succ]
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero,
      Nat.choose_self, Nat.sub_self]
    have hmid :
        (∑ k ∈ Finset.range n,
            (n.choose (k + 1) : RatFunc ℚ) * iterDeriv (k + 1) f *
              iterDeriv (n + 1 - (k + 1)) g) +
          (∑ k ∈ Finset.range n,
            (n.choose k : RatFunc ℚ) * iterDeriv (k + 1) f * iterDeriv (n - k) g) =
        ∑ k ∈ Finset.range n,
          (((n + 1).choose (k + 1) : RatFunc ℚ) * iterDeriv (k + 1) f *
            iterDeriv (n - k) g) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Nat.succ_sub_succ_eq_sub, Nat.choose_succ_succ, Nat.cast_add]
      ring
    have hrhs :
        ∑ k ∈ Finset.range (n + 2),
            (((n + 1).choose k : RatFunc ℚ) * iterDeriv k f * iterDeriv (n + 1 - k) g) =
          iterDeriv 0 f * iterDeriv (n + 1) g +
            (∑ k ∈ Finset.range n,
              (((n + 1).choose (k + 1) : RatFunc ℚ) * iterDeriv (k + 1) f *
                iterDeriv (n - k) g)) +
            iterDeriv (n + 1) f * iterDeriv 0 g := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero,
        Nat.choose_self, Nat.sub_self, Nat.succ_sub_succ_eq_sub]
      ring
    rw [hrhs]
    linear_combination hmid

private noncomputable def counterexampleQ {r : ℕ} (hr : 0 < r) (α : Fin r → ℕ)
    (x : (⊤ : Subfield (RatFunc ℚ))) : RatFunc ℚ :=
  if ∀ i : Fin r, i ≠ ⟨0, hr⟩ → α i = 0 then
    iterDeriv (α ⟨0, hr⟩) ((x : RatFunc ℚ) ^ 2)
  else
    0

private theorem counterexampleQ_of_cond {r : ℕ} (hr : 0 < r) {α : Fin r → ℕ}
    (hα : ∀ i : Fin r, i ≠ ⟨0, hr⟩ → α i = 0) (x : (⊤ : Subfield (RatFunc ℚ))) :
    counterexampleQ hr α x = iterDeriv (α ⟨0, hr⟩) ((x : RatFunc ℚ) ^ 2) := by
  unfold counterexampleQ
  split_ifs
  rfl

private theorem counterexampleQ_of_not_cond {r : ℕ} (hr : 0 < r) {α : Fin r → ℕ}
    (hα : ¬ ∀ i : Fin r, i ≠ ⟨0, hr⟩ → α i = 0) (x : (⊤ : Subfield (RatFunc ℚ))) :
    counterexampleQ hr α x = 0 := by
  unfold counterexampleQ
  split_ifs
  rfl

private theorem counterexampleQ_single {r : ℕ} (hr : 0 < r) (n : ℕ)
    (x : (⊤ : Subfield (RatFunc ℚ))) :
    counterexampleQ hr (Pi.single ⟨0, hr⟩ n) x = iterDeriv n ((x : RatFunc ℚ) ^ 2) := by
  have hcond : ∀ i : Fin r, i ≠ ⟨0, hr⟩ → (Pi.single (⟨0, hr⟩ : Fin r) n : Fin r → ℕ) i = 0 :=
    fun i hi ↦ Pi.single_eq_of_ne (M := fun _ ↦ ℕ) hi n
  rw [counterexampleQ_of_cond hr hcond, Pi.single_eq_same]

private theorem counterexampleQ_isQuadraticFun {r : ℕ} (hr : 0 < r) (α : Fin r → ℕ) :
    IsQuadraticFun (counterexampleQ hr α) := by
  rw [isQuadraticFun_iff_exists_biadditive]
  by_cases hα : ∀ i : Fin r, i ≠ ⟨0, hr⟩ → α i = 0
  · refine ⟨fun x y ↦ iterDeriv (α ⟨0, hr⟩) ((x : RatFunc ℚ) * (y : RatFunc ℚ)),
      fun x y ↦ by dsimp only; rw [mul_comm],
      fun x y z ↦ by dsimp only; rw [Subfield.coe_add, add_mul, iterDeriv_add],
      fun x y z ↦ by dsimp only; rw [Subfield.coe_add, mul_add, iterDeriv_add],
      fun x ↦ by rw [counterexampleQ_of_cond hr hα, sq]⟩
  · refine ⟨fun _ _ ↦ 0, fun _ _ ↦ rfl, fun _ _ _ ↦ (add_zero 0).symm,
      fun _ _ _ ↦ (add_zero 0).symm, fun x ↦ counterexampleQ_of_not_cond hr hα x⟩

private theorem counterexampleQ_zero {r : ℕ} (hr : 0 < r) (x : (⊤ : Subfield (RatFunc ℚ))) :
    counterexampleQ hr 0 x = (x : RatFunc ℚ) ^ 2 := by
  rw [counterexampleQ_of_cond hr (α := 0) (fun _ _ ↦ rfl)]
  exact iterDeriv_zero _

private theorem counterexampleQ_momentEq {r : ℕ} (hr : 0 < r) (α : Fin r → ℕ)
    (x y : (⊤ : Subfield (RatFunc ℚ))ˣ) :
    counterexampleQ hr α
        ((x * y : (⊤ : Subfield (RatFunc ℚ))ˣ) : (⊤ : Subfield (RatFunc ℚ))) =
      ∑ β ∈ Finset.Iic α,
        (multiIndexChoose α β : RatFunc ℚ) *
          counterexampleQ hr β (x : (⊤ : Subfield (RatFunc ℚ))) *
          counterexampleQ hr (α - β) (y : (⊤ : Subfield (RatFunc ℚ))) := by
  let i₀ : Fin r := ⟨0, hr⟩
  by_cases hα : ∀ i : Fin r, i ≠ i₀ → α i = 0
  · have hα_eq : α = Pi.single i₀ (α i₀) := by
      funext j
      rcases eq_or_ne j i₀ with rfl | hne
      · simp
      · simp [Pi.single_eq_of_ne hne, hα j hne]
    have hsub : ∀ k : ℕ,
        (Pi.single i₀ (α i₀) : Fin r → ℕ) - Pi.single i₀ k = Pi.single i₀ (α i₀ - k) := by
      intro k
      funext j
      rcases eq_or_ne j i₀ with rfl | hne
      · simp
      · simp [Pi.single_eq_of_ne hne]
    have hcoe :
        (((x * y : (⊤ : Subfield (RatFunc ℚ))ˣ) : (⊤ : Subfield (RatFunc ℚ))) : RatFunc ℚ) ^ 2 =
          ((x : (⊤ : Subfield (RatFunc ℚ))) : RatFunc ℚ) ^ 2 *
            ((y : (⊤ : Subfield (RatFunc ℚ))) : RatFunc ℚ) ^ 2 := by
      change (((x : (⊤ : Subfield (RatFunc ℚ))) * (y : (⊤ : Subfield (RatFunc ℚ))) :
        (⊤ : Subfield (RatFunc ℚ))) : RatFunc ℚ) ^ 2 = _
      rw [Subfield.coe_mul, mul_pow]
    rw [hα_eq, counterexampleQ_single hr (α i₀), hcoe, iterDeriv_leibniz,
      Iic_single_eq_map, Finset.sum_map]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change ((α i₀).choose k : RatFunc ℚ) * iterDeriv k _ * iterDeriv (α i₀ - k) _ =
      (multiIndexChoose (Pi.single i₀ (α i₀)) (Pi.single i₀ k) : RatFunc ℚ) *
        counterexampleQ hr (Pi.single i₀ k) (x : (⊤ : Subfield (RatFunc ℚ))) *
        counterexampleQ hr ((Pi.single i₀ (α i₀) : Fin r → ℕ) - Pi.single i₀ k)
          (y : (⊤ : Subfield (RatFunc ℚ)))
    rw [multiIndexChoose_single, hsub k, counterexampleQ_single hr k,
      counterexampleQ_single hr (α i₀ - k)]
  · rw [counterexampleQ_of_not_cond hr hα]
    symm
    refine Finset.sum_eq_zero fun β hβ ↦ ?_
    push Not at hα
    obtain ⟨j, hji, hαj⟩ := hα
    have hle : β j ≤ α j := (Finset.mem_Iic.mp hβ) j
    by_cases hβj : β j = 0
    · have hsub_ne : (α - β) j ≠ 0 := by
        change α j - β j ≠ 0
        omega
      have hnot : ¬ ∀ i : Fin r, i ≠ i₀ → (α - β) i = 0 := fun h ↦ hsub_ne (h j hji)
      rw [counterexampleQ_of_not_cond hr hnot, mul_zero]
    · have hnot : ¬ ∀ i : Fin r, i ≠ i₀ → β i = 0 := fun h ↦ hβj (h j hji)
      rw [counterexampleQ_of_not_cond hr hnot, mul_zero, zero_mul]

private theorem iterDeriv_sq_of_deriv_one {u : RatFunc ℚ} (hu : RatFunc.derivation ℚ u = 1) :
    iterDeriv 1 (u ^ 2) = 2 * u ∧
      iterDeriv 2 (u ^ 2) = 2 ∧
      iterDeriv 3 (u ^ 2) = 0 := by
  have h1 : iterDeriv 1 (u ^ 2) = 2 * u := by
    rw [iterDeriv_succ, iterDeriv_zero, sq, ratFunc_derivation_mul, hu]
    ring
  have h2 : iterDeriv 2 (u ^ 2) = 2 := by
    rw [iterDeriv_succ, h1]
    have h2nat : (2 : RatFunc ℚ) * u = ((2 : ℕ) : RatFunc ℚ) * u := by norm_num
    rw [h2nat, ratFunc_derivation_natCast_mul, hu, mul_one]
    norm_num
  have h3 : iterDeriv 3 (u ^ 2) = 0 := by
    rw [iterDeriv_succ, h2]
    have h2nat : (2 : RatFunc ℚ) = ((2 : ℕ) : RatFunc ℚ) := by norm_num
    rw [h2nat, ratFunc_derivation_natCast]
  exact ⟨h1, h2, h3⟩

private theorem counterexample_a3_of_deriv_one {r : ℕ} (hr : 0 < r)
    {a : (Fin r → ℕ) → (⊤ : Subfield (RatFunc ℚ))ˣ → RatFunc ℚ}
    (hrep : ∀ (α : Fin r → ℕ) (x : (⊤ : Subfield (RatFunc ℚ))ˣ),
      counterexampleQ hr α (x : (⊤ : Subfield (RatFunc ℚ))) =
        evalMvBellPoly (fun β ↦ a β x) α *
          ((x : (⊤ : Subfield (RatFunc ℚ))) : RatFunc ℚ) ^ 2)
    (u : (⊤ : Subfield (RatFunc ℚ))ˣ)
    (hu : RatFunc.derivation ℚ ((u : (⊤ : Subfield (RatFunc ℚ))) : RatFunc ℚ) = 1) :
    ((u : (⊤ : Subfield (RatFunc ℚ))) : RatFunc ℚ) ^ 2 * a (Pi.single ⟨0, hr⟩ 3) u =
      4 / ((u : (⊤ : Subfield (RatFunc ℚ))) : RatFunc ℚ) := by
  set z : RatFunc ℚ := ((u : (⊤ : Subfield (RatFunc ℚ))) : RatFunc ℚ)
  have hz : z ≠ 0 := ne_zero_of_derivation_eq_one hu
  obtain ⟨h1, h2, h3⟩ := iterDeriv_sq_of_deriv_one hu
  have hq1 := hrep (Pi.single ⟨0, hr⟩ 1) u
  have hq2 := hrep (Pi.single ⟨0, hr⟩ 2) u
  have hq3 := hrep (Pi.single ⟨0, hr⟩ 3) u
  rw [counterexampleQ_single, evalMvBellPoly_single] at hq1
  rw [counterexampleQ_single, evalMvBellPoly_two_single] at hq2
  rw [counterexampleQ_single, evalMvBellPoly_three_single] at hq3
  change iterDeriv 1 (z ^ 2) = a (Pi.single ⟨0, hr⟩ 1) u * z ^ 2 at hq1
  change iterDeriv 2 (z ^ 2) =
    (a (Pi.single ⟨0, hr⟩ 2) u + a (Pi.single ⟨0, hr⟩ 1) u ^ 2) * z ^ 2 at hq2
  change iterDeriv 3 (z ^ 2) =
    (a (Pi.single ⟨0, hr⟩ 3) u +
      3 * a (Pi.single ⟨0, hr⟩ 1) u * a (Pi.single ⟨0, hr⟩ 2) u +
      a (Pi.single ⟨0, hr⟩ 1) u ^ 3) * z ^ 2 at hq3
  rw [h1] at hq1
  rw [h2] at hq2
  rw [h3] at hq3
  have ha1 : a (Pi.single ⟨0, hr⟩ 1) u = 2 / z := by
    have hq1' : a (Pi.single ⟨0, hr⟩ 1) u * z = 2 :=
      mul_right_cancel₀ hz (by linear_combination -hq1)
    field_simp [hz]
    linear_combination hq1'
  have ha2 : a (Pi.single ⟨0, hr⟩ 2) u = -2 / z ^ 2 := by
    rw [ha1] at hq2
    field_simp [hz] at hq2 ⊢
    linear_combination -hq2
  rw [ha1, ha2] at hq3
  field_simp [hz] at hq3 ⊢
  linear_combination -hq3

private theorem counterexample_a3_one {r : ℕ} (hr : 0 < r)
    {a : (Fin r → ℕ) → (⊤ : Subfield (RatFunc ℚ))ˣ → RatFunc ℚ}
    (hrep : ∀ (α : Fin r → ℕ) (x : (⊤ : Subfield (RatFunc ℚ))ˣ),
      counterexampleQ hr α (x : (⊤ : Subfield (RatFunc ℚ))) =
        evalMvBellPoly (fun β ↦ a β x) α *
          ((x : (⊤ : Subfield (RatFunc ℚ))) : RatFunc ℚ) ^ 2) :
    a (Pi.single ⟨0, hr⟩ 3) 1 = 0 := by
  have hd1 : iterDeriv 1 (1 : RatFunc ℚ) = 0 := by
    rw [iterDeriv_succ, iterDeriv_zero]
    have h1 : (1 : RatFunc ℚ) = ((1 : ℕ) : RatFunc ℚ) := by norm_num
    rw [h1, ratFunc_derivation_natCast]
  have hd2 : iterDeriv 2 (1 : RatFunc ℚ) = 0 := by
    rw [iterDeriv_succ, hd1, map_zero]
  have hd3 : iterDeriv 3 (1 : RatFunc ℚ) = 0 := by
    rw [iterDeriv_succ, hd2, map_zero]
  have hq1 := hrep (Pi.single ⟨0, hr⟩ 1) 1
  have hq2 := hrep (Pi.single ⟨0, hr⟩ 2) 1
  have hq3 := hrep (Pi.single ⟨0, hr⟩ 3) 1
  rw [counterexampleQ_single, evalMvBellPoly_single] at hq1
  rw [counterexampleQ_single, evalMvBellPoly_two_single] at hq2
  rw [counterexampleQ_single, evalMvBellPoly_three_single] at hq3
  simp only [Units.val_one, OneMemClass.coe_one, one_pow, mul_one, hd1, hd2, hd3] at hq1 hq2 hq3
  have ha1 : a (Pi.single ⟨0, hr⟩ 1) 1 = 0 := hq1.symm
  have ha2 : a (Pi.single ⟨0, hr⟩ 2) 1 = 0 := by rw [ha1] at hq2; linear_combination -hq2
  rw [ha1, ha2] at hq3
  linear_combination -hq3

/-- Explicit counterexample on `K = RatFunc ℚ`, `F = ⊤` for every rank `r > 0`: the family
`q α x = (d/dX)^{α₀}(x ^ 2)` (for `α_i = 0`, `i ≠ 0`, and `0` otherwise) consists of quadratic
functions with `q 0 x = x ^ 2` satisfying the multiplicative generalized moment equation on `Fˣ`,
yet no Bell representation `a` of `q` can have every component `a α` represented by a
second-order derivation `d ∈ 𝒟₂(⊤, RatFunc ℚ)` (failure occurs at `α = 3 e₀`). -/
theorem exists_counterexample_thm_polyEq (r : ℕ) (hr : 0 < r) :
    ∃ q : (Fin r → ℕ) → (⊤ : Subfield (RatFunc ℚ)) → RatFunc ℚ,
      (∀ α : Fin r → ℕ, IsQuadraticFun (q α)) ∧
      (∀ x : (⊤ : Subfield (RatFunc ℚ)), q 0 x = (x : RatFunc ℚ) ^ 2) ∧
      (∀ (α : Fin r → ℕ) (x y : (⊤ : Subfield (RatFunc ℚ))ˣ),
        q α ((x * y : (⊤ : Subfield (RatFunc ℚ))ˣ) : (⊤ : Subfield (RatFunc ℚ))) =
          ∑ β ∈ Finset.Iic α,
            (multiIndexChoose α β : RatFunc ℚ) * q β (x : (⊤ : Subfield (RatFunc ℚ))) *
              q (α - β) (y : (⊤ : Subfield (RatFunc ℚ)))) ∧
      ∀ a : (Fin r → ℕ) → (⊤ : Subfield (RatFunc ℚ))ˣ → RatFunc ℚ,
        (∀ (α : Fin r → ℕ) (x : (⊤ : Subfield (RatFunc ℚ))ˣ),
          q α (x : (⊤ : Subfield (RatFunc ℚ))) =
            evalMvBellPoly (fun β ↦ a β x) α *
              ((x : (⊤ : Subfield (RatFunc ℚ))) : RatFunc ℚ) ^ 2) →
        ¬ ∀ α : Fin r → ℕ,
          ∃ d : (⊤ : Subfield (RatFunc ℚ)) → RatFunc ℚ,
            IsHigherDerivation (⊤ : Subfield (RatFunc ℚ)) 2 d ∧
            ∀ x : (⊤ : Subfield (RatFunc ℚ))ˣ,
              a α x =
                4 * d (x : (⊤ : Subfield (RatFunc ℚ))) /
                    ((x : (⊤ : Subfield (RatFunc ℚ))) : RatFunc ℚ) -
                  d ((x : (⊤ : Subfield (RatFunc ℚ))) ^ 2) /
                    ((x : (⊤ : Subfield (RatFunc ℚ))) : RatFunc ℚ) ^ 2 := by
  refine ⟨counterexampleQ hr, counterexampleQ_isQuadraticFun hr, counterexampleQ_zero hr,
    counterexampleQ_momentEq hr, fun a hrep hall ↦ ?_⟩
  obtain ⟨d, hd, had⟩ := hall (Pi.single ⟨0, hr⟩ 3)
  let f : (⊤ : Subfield (RatFunc ℚ)) → RatFunc ℚ :=
    fun x ↦ 4 * (x : RatFunc ℚ) * d x - d (x ^ 2)
  have hf_quad : IsQuadraticFun f := isQuadraticFun_four_mul_sub_sq hd
  have hf_eq : ∀ u : (⊤ : Subfield (RatFunc ℚ))ˣ,
      f (u : (⊤ : Subfield (RatFunc ℚ))) =
        ((u : (⊤ : Subfield (RatFunc ℚ))) : RatFunc ℚ) ^ 2 * a (Pi.single ⟨0, hr⟩ 3) u := by
    intro u
    rw [← mulSqMul_coe (a (Pi.single ⟨0, hr⟩ 3)) u]
    exact ((mulSqMul_eq_four_mul_sub_sq_iff hd).mp had (u : (⊤ : Subfield (RatFunc ℚ)))).symm
  have hdX : RatFunc.derivation ℚ (RatFunc.X : RatFunc ℚ) = 1 := RatFunc.derivation_X
  have hd1 : RatFunc.derivation ℚ (1 : RatFunc ℚ) = 0 := by
    have h1 : (1 : RatFunc ℚ) = ((1 : ℕ) : RatFunc ℚ) := by norm_num
    rw [h1, ratFunc_derivation_natCast]
  have hdXp : RatFunc.derivation ℚ ((RatFunc.X : RatFunc ℚ) + 1) = 1 := by
    rw [map_add, hdX, hd1, add_zero]
  have hdXm : RatFunc.derivation ℚ ((RatFunc.X : RatFunc ℚ) - 1) = 1 := by
    rw [map_sub, hdX, hd1, sub_zero]
  have hX_ne : (RatFunc.X : RatFunc ℚ) ≠ 0 := ne_zero_of_derivation_eq_one hdX
  have hXp_ne : (RatFunc.X : RatFunc ℚ) + 1 ≠ 0 := ne_zero_of_derivation_eq_one hdXp
  have hXm_ne : (RatFunc.X : RatFunc ℚ) - 1 ≠ 0 := ne_zero_of_derivation_eq_one hdXm
  let xX : (⊤ : Subfield (RatFunc ℚ)) := ⟨RatFunc.X, trivial⟩
  let uX : (⊤ : Subfield (RatFunc ℚ))ˣ :=
    Units.mk0 xX (fun h0 ↦ hX_ne (congrArg Subtype.val h0))
  let uXp : (⊤ : Subfield (RatFunc ℚ))ˣ :=
    Units.mk0 (xX + 1) (fun h0 ↦ hXp_ne (congrArg Subtype.val h0))
  let uXm : (⊤ : Subfield (RatFunc ℚ))ˣ :=
    Units.mk0 (xX - 1) (fun h0 ↦ hXm_ne (congrArg Subtype.val h0))
  have hfX : f xX = 4 / (RatFunc.X : RatFunc ℚ) := by
    have h := hf_eq uX
    rw [counterexample_a3_of_deriv_one hr hrep uX hdX] at h
    exact h
  have hfXp : f (xX + 1) = 4 / ((RatFunc.X : RatFunc ℚ) + 1) := by
    have h := hf_eq uXp
    rw [counterexample_a3_of_deriv_one hr hrep uXp hdXp] at h
    exact h
  have hfXm : f (xX - 1) = 4 / ((RatFunc.X : RatFunc ℚ) - 1) := by
    have h := hf_eq uXm
    rw [counterexample_a3_of_deriv_one hr hrep uXm hdXm] at h
    exact h
  have hf1 : f 1 = 0 := by
    have h := hf_eq 1
    rw [counterexample_a3_one hr hrep, mul_zero] at h
    exact h
  have hpar := hf_quad.parallelogram xX 1
  rw [hfXp, hfXm, hfX, hf1, two_nsmul, two_nsmul, add_zero] at hpar
  field_simp [hX_ne, hXp_ne, hXm_ne] at hpar
  have h8 : (8 : RatFunc ℚ) = 0 := by linear_combination hpar
  exact (by norm_num : (8 : RatFunc ℚ) ≠ 0) h8

/-- Existential counterexample over characteristic-zero fields showing that for every rank
`r > 0`, a quadratic generalized moment sequence with `q 0 x = x ^ 2` need not admit a Bell
representation whose every component `a α` comes from a second-order derivation in `𝒟₂(F, K)`. -/
theorem exists_counterexample_thm_polyEq_field (r : ℕ) (hr : 0 < r) :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (F : Subfield K)
      (q : (Fin r → ℕ) → F → K),
      (∀ α : Fin r → ℕ, IsQuadraticFun (q α)) ∧
      (∀ x : F, q 0 x = (x : K) ^ 2) ∧
      (∀ (α : Fin r → ℕ) (x y : Fˣ),
        q α ((x * y : Fˣ) : F) =
          ∑ β ∈ Finset.Iic α,
            (multiIndexChoose α β : K) * q β (x : F) * q (α - β) (y : F)) ∧
      ¬ ∃ a : (Fin r → ℕ) → Fˣ → K,
        (∀ (α : Fin r → ℕ) (x : Fˣ),
          q α (x : F) = evalMvBellPoly (fun β ↦ a β x) α * ((x : F) : K) ^ 2) ∧
        ∀ α : Fin r → ℕ,
          ∃ d : F → K, IsHigherDerivation F 2 d ∧
            ∀ x : Fˣ,
              a α x = 4 * d (x : F) / ((x : F) : K) - d ((x : F) ^ 2) / ((x : F) : K) ^ 2 := by
  obtain ⟨q, hq, hq0, hmom, hno⟩ := exists_counterexample_thm_polyEq r hr
  refine ⟨RatFunc ℚ, inferInstance, inferInstance, ⊤, q, hq, hq0, hmom, ?_⟩
  rintro ⟨a, hrep, hall⟩
  exact hno a hrep hall

end Counterexample

end Papers.arxiv_2403_00518
