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

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.ContinuousMap.Algebra
public import Papers.arxiv_2403_00518.MultiAdditive

import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Variety of Quadratic Functions and Multiplicative Quadratic Functions

This module formalizes the variety of restrictions of quadratic functions on the multiplicative
group of a subfield, the canonical examples arising from ring homomorphisms and derivations, the
characterization of multiplicative quadratic functions via pairs of ring homomorphisms (over
quadratically closed or algebraically closed fields, and into the algebraic closure in general),
and the counterexample establishing the necessity of quadratic closure for codomain-valued
homomorphisms, all under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2403_00518.mulTranslate`, `Papers.arxiv_2403_00518.quadraticVariety`,
  `Papers.arxiv_2403_00518.mulTranslate_mem_quadraticVariety`,
  `Papers.arxiv_2403_00518.isClosed_quadraticVariety`:
  multiplicative translation operators and the closed, translation-invariant linear subspace
  (variety) of restrictions of quadratic functions `F → K` to `Fˣ`.
- `Papers.arxiv_2403_00518.isQuadraticFun_mul_ringHom`,
  `Papers.arxiv_2403_00518.mul_ringHom_isMultiplicative`,
  `Papers.arxiv_2403_00518.polarForm_mul_ringHom`,
  `Papers.arxiv_2403_00518.isQuadraticFun_mul_nonUnitalRingHom`,
  `Papers.arxiv_2403_00518.mul_nonUnitalRingHom_isMultiplicative`:
  products of two ring homomorphisms are multiplicative quadratic functions.
- `Papers.arxiv_2403_00518.isQuadraticFun_derivation_sq`,
  `Papers.arxiv_2403_00518.derivation_sq_polarForm`,
  `Papers.arxiv_2403_00518.derivation_sq_mul`,
  `Papers.arxiv_2403_00518.derivation_sq_div_sq_add`:
  `x ↦ d (x ^ 2)` is quadratic with polar form `d (x * y)` and satisfies the logarithmic-type
  additivity identity on `Fˣ`.
- `Papers.arxiv_2403_00518.isGenMonomial_derivation_pow`,
  `Papers.arxiv_2403_00518.derivation_pow_unique_multiAdditive`,
  `Papers.arxiv_2403_00518.derivation_pow_div_pow_add`:
  `x ↦ d (x ^ n)` is a generalized monomial of degree `n` with unique symmetric `n`-additive map
  `v ↦ d (∏ i, v i)` and additive ratio `x ↦ d (x ^ n) / x ^ n` on `Fˣ`.
- `Papers.arxiv_2403_00518.exists_ringHom_mul_of_isQuadraticFun_multiplicative_of_exists_sq`,
  `Papers.arxiv_2403_00518.exists_ringHom_mul_of_isQuadraticFun_multiplicative_of_quadClosed`,
  `Papers.arxiv_2403_00518.exists_ringHom_mul_of_isQuadraticFun_multiplicative_algClosure`,
  `Papers.arxiv_2403_00518.exists_ringHom_mul_of_isQuadraticFun_multiplicative`,
  `Papers.arxiv_2403_00518.exists_nonUnitalRingHom_mul_of_isQuadraticFun_multiplicative`,
  `Papers.arxiv_2403_00518.isQuadraticFun_and_multiplicative_iff`,
  `Papers.arxiv_2403_00518.isQuadraticFun_and_multiplicative_iff_algClosure`:
  characterization of multiplicative quadratic functions `q : F → K` as `c * φ₁ * φ₂` with
  `c ∈ {0, 1}`.
- `Papers.arxiv_2403_00518.exists_counterexample_thm_mult`:
  explicit characteristic-zero counterexample (`K = ℚ(∛2)`, `F = ⊤`) showing that codomain-valued
  homomorphisms `φ₁, φ₂ : F → K` need not exist without quadratic/algebraic closure of `K`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2403.00518v1`, Section 2,
lines 578–952):
- Lemma 2 (`\label{lem_variety}`, `main.tex:583–594`): `mulTranslate`, `quadraticVariety`,
  `mulTranslate_mem_quadraticVariety`, `isClosed_quadraticVariety`.
- Example 1 (`\label{Ex1}`, `main.tex:599–626`): `isQuadraticFun_mul_ringHom`,
  `polarForm_mul_ringHom`, `mul_ringHom_isMultiplicative`,
  `isQuadraticFun_mul_nonUnitalRingHom`, `mul_nonUnitalRingHom_isMultiplicative`.
- Example 2 (`\label{Ex2}`, `main.tex:628–652`): `isQuadraticFun_derivation_sq`,
  `derivation_sq_polarForm`, `derivation_sq_mul`, `derivation_sq_div_sq_add`.
- Example 3 (`main.tex:655–698`): `isGenMonomial_derivation_pow`,
  `derivation_pow_unique_multiAdditive`, `derivation_pow_div_pow_add`.
- Theorem 6 (`\label{thm_mult}`, `main.tex:721–951`):
  `exists_ringHom_mul_of_isQuadraticFun_multiplicative_algClosure`,
  `exists_ringHom_mul_of_isQuadraticFun_multiplicative_of_quadClosed`,
  `exists_ringHom_mul_of_isQuadraticFun_multiplicative`,
  `exists_nonUnitalRingHom_mul_of_isQuadraticFun_multiplicative`,
  `isQuadraticFun_and_multiplicative_iff`,
  `isQuadraticFun_and_multiplicative_iff_algClosure`.

## Formalization Notes

In `main.tex:721–734` (Theorem 6), the stated conclusion asserting the existence of `K`-valued
homomorphisms `φ₁, φ₂ : F → K` requires quadratic closure of `K` (for example `[IsAlgClosed K]`);
without it, the homomorphisms generally take values in `AlgebraicClosure K` (or a quadratic
extension of `K`). This is demonstrated by `exists_counterexample_thm_mult` on `K = ℚ(∛2)` with
`F = ⊤`.
-/

public section

open scoped Polynomial

namespace Papers.arxiv_2403_00518

/-! ### 1. The variety of restrictions of quadratic functions -/

section QuadraticVariety

variable {K : Type*} [Field K]

/-- Right multiplicative translation operator `(τ_y f)(x) = f (x * y)` on continuous functions
`C(Fˣ, K)` when `Fˣ` carries the discrete topology. -/
def mulTranslate {F : Subfield K} [TopologicalSpace Fˣ] [DiscreteTopology Fˣ]
    [TopologicalSpace K] (y : Fˣ) (f : C(Fˣ, K)) : C(Fˣ, K) :=
  ⟨fun x ↦ f (x * y), continuous_of_discreteTopology⟩

theorem mulTranslate_def {F : Subfield K} [TopologicalSpace Fˣ] [DiscreteTopology Fˣ]
    [TopologicalSpace K] (y : Fˣ) (f : C(Fˣ, K)) :
    mulTranslate y f = ⟨fun x ↦ f (x * y), continuous_of_discreteTopology⟩ := by
  rfl

@[simp, grind =]
theorem mulTranslate_apply {F : Subfield K} [TopologicalSpace Fˣ] [DiscreteTopology Fˣ]
    [TopologicalSpace K] (y : Fˣ) (f : C(Fˣ, K)) (x : Fˣ) :
    mulTranslate y f x = f (x * y) := by
  rfl

@[simp]
theorem mulTranslate_one {F : Subfield K} [TopologicalSpace Fˣ] [DiscreteTopology Fˣ]
    [TopologicalSpace K] (f : C(Fˣ, K)) :
    mulTranslate (1 : Fˣ) f = f := by
  ext x; simp

theorem mulTranslate_mul {F : Subfield K} [TopologicalSpace Fˣ] [DiscreteTopology Fˣ]
    [TopologicalSpace K] (y z : Fˣ) (f : C(Fˣ, K)) :
    mulTranslate y (mulTranslate z f) = mulTranslate (y * z) f := by
  ext x; simp [mul_assoc]

/-- The `K`-linear subspace of `C(Fˣ, K)` consisting of restrictions `q|_{Fˣ}` of quadratic
functions `q : F → K`. -/
def quadraticVariety (F : Subfield K)
    [TopologicalSpace Fˣ]
    [TopologicalSpace K] [DiscreteTopology K] :
    Submodule K C(Fˣ, K) where
  carrier := { f : C(Fˣ, K) | ∃ q : F → K, IsQuadraticFun q ∧ ∀ x : Fˣ, f x = q (x : F) }
  zero_mem' := ⟨0, IsGenMonomial.zero 2, fun _ ↦ rfl⟩
  add_mem' := by
    rintro f g ⟨qf, hqf, hfeq⟩ ⟨qg, hqg, hgeq⟩
    refine ⟨qf + qg, hqf.add hqg, fun x ↦ ?_⟩
    simp [hfeq x, hgeq x]
  smul_mem' := by
    rintro c f ⟨qf, hqf, hfeq⟩
    refine ⟨c • qf, hqf.smul c, fun x ↦ ?_⟩
    simp [hfeq x]

@[simp, grind =]
theorem mem_quadraticVariety_iff {F : Subfield K}
    [TopologicalSpace Fˣ]
    [TopologicalSpace K] [DiscreteTopology K] {f : C(Fˣ, K)} :
    f ∈ quadraticVariety F ↔
      ∃ q : F → K, IsQuadraticFun q ∧ ∀ x : Fˣ, f x = q (x : F) := by
  rfl

/-- The linear subspace `quadraticVariety F` is invariant under every multiplicative translation
`mulTranslate y`. -/
theorem mulTranslate_mem_quadraticVariety {F : Subfield K}
    [TopologicalSpace Fˣ] [DiscreteTopology Fˣ]
    [TopologicalSpace K] [DiscreteTopology K] {f : C(Fˣ, K)}
    (hf : f ∈ quadraticVariety F) (y : Fˣ) :
    mulTranslate y f ∈ quadraticVariety F := by
  obtain ⟨q, hq, hfeq⟩ := mem_quadraticVariety_iff.mp hf
  refine mem_quadraticVariety_iff.mpr
    ⟨q ∘ AddMonoidHom.mulRight (y : F), hq.comp_addMonoidHom (AddMonoidHom.mulRight (y : F)), ?_⟩
  intro x
  simp [mulTranslate_apply, hfeq (x * y)]

private noncomputable def zeroExtFun {F : Subfield K} (f : Fˣ → K) (x : F) : K :=
  by
    classical
    exact if hx : x = 0 then 0 else f (Units.mk0 x hx)

private theorem zeroExtFun_zero {F : Subfield K} (f : Fˣ → K) :
    zeroExtFun f 0 = 0 := by
  classical
  simp [zeroExtFun]

private theorem zeroExtFun_coe_units {F : Subfield K} (f : Fˣ → K) (u : Fˣ) :
    zeroExtFun f (u : F) = f u := by
  classical
  simp [zeroExtFun, u.ne_zero]

private theorem zeroExtFun_eq_of_isQuadraticFun {F : Subfield K} {f : Fˣ → K} {q : F → K}
    (hq : IsQuadraticFun q) (heq : ∀ u : Fˣ, f u = q (u : F)) :
    zeroExtFun f = q := by
  classical
  ext x
  by_cases hx : x = 0
  · subst hx; rw [zeroExtFun_zero, hq.map_zero]
  · simp [zeroExtFun, hx, heq (Units.mk0 x hx)]

private theorem continuous_eval_zeroExtFun {F : Subfield K}
    [TopologicalSpace Fˣ] [TopologicalSpace K] (x : F) :
    Continuous (fun f : C(Fˣ, K) ↦ zeroExtFun (fun u ↦ f u) x) := by
  classical
  by_cases hx : x = 0
  · subst hx
    have hconst : (fun f : C(Fˣ, K) ↦ zeroExtFun (fun u ↦ f u) 0) = fun _ ↦ 0 :=
      funext fun f ↦ zeroExtFun_zero _
    rw [hconst]
    exact continuous_const
  · have hev : (fun f : C(Fˣ, K) ↦ zeroExtFun (fun u ↦ f u) x) =
        fun f : C(Fˣ, K) ↦ f (Units.mk0 x hx) := by
      funext f; simp [zeroExtFun, hx]
    rw [hev]
    exact continuous_eval_const (Units.mk0 x hx)

/-- The linear subspace `quadraticVariety F` is closed in `C(Fˣ, K)` with the compact-open
(equivalently, pointwise convergence) topology when `K` is discrete and `CharZero K`. -/
theorem isClosed_quadraticVariety [CharZero K] (F : Subfield K)
    [TopologicalSpace Fˣ]
    [TopologicalSpace K] [DiscreteTopology K] :
    IsClosed (quadraticVariety F : Set C(Fˣ, K)) := by
  have hchar : (quadraticVariety F : Set C(Fˣ, K)) =
      ⋂ (x : F) (y : F),
        { f : C(Fˣ, K) |
          zeroExtFun (fun u ↦ f u) (x + y) + zeroExtFun (fun u ↦ f u) (x - y) =
            2 * zeroExtFun (fun u ↦ f u) x + 2 * zeroExtFun (fun u ↦ f u) y } := by
    ext f
    simp only [SetLike.mem_coe, mem_quadraticVariety_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨q, hq, hfeq⟩ x y
      rw [zeroExtFun_eq_of_isQuadraticFun hq hfeq]
      exact (isQuadraticFun_iff_parallelogram.mp hq) x y
    · intro hpar
      refine ⟨zeroExtFun (fun u ↦ f u), isQuadraticFun_iff_parallelogram.mpr hpar, fun u ↦ ?_⟩
      exact (zeroExtFun_coe_units (fun u ↦ f u) u).symm
  rw [hchar]
  refine isClosed_iInter fun x ↦ isClosed_iInter fun y ↦ ?_
  have hL : Continuous (fun f : C(Fˣ, K) ↦
      zeroExtFun (fun u ↦ f u) (x + y) + zeroExtFun (fun u ↦ f u) (x - y)) :=
    (continuous_eval_zeroExtFun (x + y)).add (continuous_eval_zeroExtFun (x - y))
  have hR : Continuous (fun f : C(Fˣ, K) ↦
      (2 : K) * zeroExtFun (fun u ↦ f u) x + (2 : K) * zeroExtFun (fun u ↦ f u) y) :=
    (continuous_const.mul (continuous_eval_zeroExtFun x)).add
      (continuous_const.mul (continuous_eval_zeroExtFun y))
  exact isClosed_eq hL hR

end QuadraticVariety

/-! ### 2. Examples from ring homomorphisms and derivations -/

section Examples

variable {K : Type*} [Field K]

/-- The pointwise product `x ↦ φ₁ x * φ₂ x` of two unital ring homomorphisms `F →+* K` is a
quadratic function when `CharZero K`. -/
theorem isQuadraticFun_mul_ringHom [CharZero K] {F : Subfield K} (φ₁ φ₂ : F →+* K) :
    IsQuadraticFun (fun x : F ↦ φ₁ x * φ₂ x) :=
  IsQuadraticFun.mul_addMonoidHom φ₁.toAddMonoidHom φ₂.toAddMonoidHom

/-- The polar form of `x ↦ φ₁ x * φ₂ x` is `(φ₁ x * φ₂ y + φ₁ y * φ₂ x) / 2`. -/
theorem polarForm_mul_ringHom [CharZero K] {F : Subfield K} (φ₁ φ₂ : F →+* K) (x y : F) :
    polarForm (fun z : F ↦ φ₁ z * φ₂ z) x y = (φ₁ x * φ₂ y + φ₁ y * φ₂ x) / 2 := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  simp only [polarForm_apply, map_add]
  field_simp [h2]
  ring

/-- The pointwise product `x ↦ φ₁ x * φ₂ x` of two unital ring homomorphisms is multiplicative on
`F`. -/
theorem mul_ringHom_isMultiplicative {F : Subfield K} (φ₁ φ₂ : F →+* K) (x y : F) :
    φ₁ (x * y) * φ₂ (x * y) = (φ₁ x * φ₂ x) * (φ₁ y * φ₂ y) := by
  simp only [map_mul]; ring

/-- The pointwise product `x ↦ φ₁ x * φ₂ x` of two non-unital ring homomorphisms `F →ₙ+* K` is a
quadratic function when `CharZero K`. -/
theorem isQuadraticFun_mul_nonUnitalRingHom [CharZero K] {F : Subfield K} (φ₁ φ₂ : F →ₙ+* K) :
    IsQuadraticFun (fun x : F ↦ φ₁ x * φ₂ x) :=
  IsQuadraticFun.mul_addMonoidHom φ₁.toAddMonoidHom φ₂.toAddMonoidHom

/-- The pointwise product `x ↦ φ₁ x * φ₂ x` of two non-unital ring homomorphisms is multiplicative
on `F`. -/
theorem mul_nonUnitalRingHom_isMultiplicative {F : Subfield K} (φ₁ φ₂ : F →ₙ+* K) (x y : F) :
    φ₁ (x * y) * φ₂ (x * y) = (φ₁ x * φ₂ x) * (φ₁ y * φ₂ y) := by
  simp only [map_mul]; ring

/-- The restriction of `x ↦ φ₁ x * φ₂ x` to `Fˣ` belongs to `quadraticVariety F`. -/
theorem mul_ringHom_mem_quadraticVariety [CharZero K] {F : Subfield K}
    [TopologicalSpace Fˣ] [DiscreteTopology Fˣ]
    [TopologicalSpace K] [DiscreteTopology K] (φ₁ φ₂ : F →+* K) :
    (⟨fun x : Fˣ ↦ φ₁ (x : F) * φ₂ (x : F), continuous_of_discreteTopology⟩ : C(Fˣ, K)) ∈
      quadraticVariety F :=
  mem_quadraticVariety_iff.mpr ⟨fun x ↦ φ₁ x * φ₂ x, isQuadraticFun_mul_ringHom φ₁ φ₂, fun _ ↦ rfl⟩

/-- For any derivation `d : Derivation ℤ F K`, the mapping `x ↦ d (x ^ 2)` is quadratic. -/
theorem isQuadraticFun_derivation_sq {F : Subfield K} (d : Derivation ℤ F K) :
    IsQuadraticFun (fun x : F ↦ d (x ^ 2)) := by
  rw [isQuadraticFun_iff_exists_biadditive]
  refine ⟨fun x y ↦ d (x * y), fun x y ↦ by dsimp only; rw [mul_comm],
    fun x y z ↦ by dsimp only; rw [add_mul, map_add],
    fun x y z ↦ by dsimp only; rw [mul_add, map_add],
    fun x ↦ by dsimp only; rw [sq]⟩

/-- The unique symmetric bi-additive polar form of `x ↦ d (x ^ 2)` is `(x, y) ↦ d (x * y)`. -/
theorem derivation_sq_polarForm [CharZero K] {F : Subfield K} (d : Derivation ℤ F K) (x y : F) :
    polarForm (fun z : F ↦ d (z ^ 2)) x y = d (x * y) :=
  polarForm_eq_of_biadditive (B := fun a b ↦ d (a * b))
    (fun a b ↦ by rw [mul_comm])
    (fun a b c ↦ by rw [add_mul, map_add])
    (fun a b c ↦ by rw [mul_add, map_add])
    (fun a ↦ by rw [sq]) x y

/-- Multiplicative Leibniz identity for `x ↦ d (x ^ 2)`. -/
theorem derivation_sq_mul {F : Subfield K} (d : Derivation ℤ F K) (x y : F) :
    d ((x * y) ^ 2) = (x : K) ^ 2 * d (y ^ 2) + (y : K) ^ 2 * d (x ^ 2) := by
  rw [mul_pow, d.leibniz (x ^ 2) (y ^ 2)]
  change (x ^ 2 : F) • d (y ^ 2) + (y ^ 2 : F) • d (x ^ 2) = _
  simp [Subfield.smul_def]

/-- For a derivation `d : Derivation ℤ F K`, the normalized function `x ↦ d (x ^ 2) / x ^ 2` is
additive on the multiplicative group `Fˣ`. -/
theorem derivation_sq_div_sq_add {F : Subfield K} (d : Derivation ℤ F K) (x y : Fˣ) :
    d (((x * y : Fˣ) : F) ^ 2) / ((x : K) ^ 2 * (y : K) ^ 2) =
      d ((x : F) ^ 2) / (x : K) ^ 2 + d ((y : F) ^ 2) / (y : K) ^ 2 := by
  have hx : ((x : F) : K) ≠ 0 := by exact_mod_cast x.ne_zero
  have hy : ((y : F) : K) ≠ 0 := by exact_mod_cast y.ne_zero
  have hxy : ((x * y : Fˣ) : F) = (x : F) * (y : F) := rfl
  rw [hxy, derivation_sq_mul d (x : F) (y : F)]
  field_simp [hx, hy]
  ring

/-- The restriction of `x ↦ d (x ^ 2)` to `Fˣ` belongs to `quadraticVariety F`. -/
theorem derivation_sq_mem_quadraticVariety {F : Subfield K}
    [TopologicalSpace Fˣ] [DiscreteTopology Fˣ]
    [TopologicalSpace K] [DiscreteTopology K] (d : Derivation ℤ F K) :
    (⟨fun x : Fˣ ↦ d ((x : F) ^ 2), continuous_of_discreteTopology⟩ : C(Fˣ, K)) ∈
      quadraticVariety F :=
  mem_quadraticVariety_iff.mpr ⟨fun x ↦ d (x ^ 2), isQuadraticFun_derivation_sq d, fun _ ↦ rfl⟩

/-- For any `n : ℕ` and derivation `d : Derivation ℤ F K`, the function `x ↦ d (x ^ n)` is a
generalized monomial of degree `n`, realized as the diagonalization of `v ↦ d (∏ i, v i)`. -/
theorem isGenMonomial_derivation_pow {F : Subfield K} (d : Derivation ℤ F K) (n : ℕ) :
    IsGenMonomial n (fun x : F ↦ d (x ^ n)) := by
  refine ⟨fun v ↦ d (∏ i : Fin n, v i), fun σ v ↦ ?_, fun v i u w ↦ ?_, ?_⟩
  · dsimp only [Function.comp_apply]
    rw [Equiv.prod_comp σ v]
  · dsimp only
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hrest : ∀ z : F,
        ∏ j ∈ Finset.univ.erase i, Function.update v i z j =
          ∏ j ∈ Finset.univ.erase i, v j := fun z ↦
      Finset.prod_congr rfl fun j hj ↦ Function.update_of_ne (Finset.mem_erase.mp hj).1 z v
    rw [Function.update_self, Function.update_self, Function.update_self,
      hrest (u + w), hrest u, hrest w, add_mul, map_add]
  · ext x
    simp [diag_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Uniqueness of the symmetric `n`-additive map `v ↦ d (∏ i, v i)` representing `x ↦ d (x ^ n)`
in characteristic zero. -/
theorem derivation_pow_unique_multiAdditive [CharZero K] {F : Subfield K} (d : Derivation ℤ F K)
    {n : ℕ} {A : (Fin n → F) → K} (hS : IsSymmetric n A) (hA : IsMultiAdditive n A)
    (hdiag : ∀ x : F, A (fun _ ↦ x) = d (x ^ n)) :
    A = fun v ↦ d (∏ i : Fin n, v i) := by
  let B : (Fin n → F) → K := fun v ↦ d (∏ i : Fin n, v i)
  have hSB : IsSymmetric n B := fun σ v ↦ by
    dsimp only [B, Function.comp_apply]; rw [Equiv.prod_comp σ v]
  have hAB : IsMultiAdditive n B := fun v i u w ↦ by
    dsimp only [B]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hrest : ∀ z : F,
        ∏ j ∈ Finset.univ.erase i, Function.update v i z j =
          ∏ j ∈ Finset.univ.erase i, v j := fun z ↦
      Finset.prod_congr rfl fun j hj ↦ Function.update_of_ne (Finset.mem_erase.mp hj).1 z v
    rw [Function.update_self, Function.update_self, Function.update_self,
      hrest (u + w), hrest u, hrest w, add_mul, map_add]
  have hdiffS : IsSymmetric n (A - B) := fun σ v ↦ by
    simp only [Pi.sub_apply, hS σ v, hSB σ v]
  have hdiffA : IsMultiAdditive n (A - B) := fun v i u w ↦ by
    simp only [Pi.sub_apply, hA v i u w, hAB v i u w]; abel
  have hdiffDiag : diag (A - B) = 0 := by
    ext x
    simp only [diag_apply, Pi.sub_apply, Pi.zero_apply, hdiag x, B, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, sub_self]
  have hdiv : Function.Surjective
      (pnatSMul (⟨n.factorial, Nat.factorial_pos n⟩ : ℕ+) : F → F) ∨
      Function.Injective (fun s : K ↦ n.factorial • s) := by
    refine Or.inr fun s₁ s₂ hs ↦ ?_
    have hfac : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos n).ne'
    simp only [nsmul_eq_mul] at hs
    exact mul_left_cancel₀ hfac hs
  have hzero : A - B = 0 := eq_zero_of_diag_eq_zero hdiv hdiffS hdiffA hdiffDiag
  exact sub_eq_zero.mp hzero

/-- Multiplicative Leibniz identity for `x ↦ d (x ^ n)`. -/
theorem derivation_pow_mul {F : Subfield K} (d : Derivation ℤ F K) (n : ℕ) (x y : F) :
    d ((x * y) ^ n) = (x : K) ^ n * d (y ^ n) + (y : K) ^ n * d (x ^ n) := by
  rw [mul_pow, d.leibniz (x ^ n) (y ^ n)]
  change (x ^ n : F) • d (y ^ n) + (y ^ n : F) • d (x ^ n) = _
  simp [Subfield.smul_def]

/-- For any `n : ℕ` and derivation `d : Derivation ℤ F K`, the normalized function
`x ↦ d (x ^ n) / x ^ n` is additive on the multiplicative group `Fˣ`. -/
theorem derivation_pow_div_pow_add {F : Subfield K} (d : Derivation ℤ F K) (n : ℕ) (x y : Fˣ) :
    d (((x * y : Fˣ) : F) ^ n) / (((x * y : Fˣ) : F) : K) ^ n =
      d ((x : F) ^ n) / (x : K) ^ n + d ((y : F) ^ n) / (y : K) ^ n := by
  have hx : ((x : F) : K) ≠ 0 := by exact_mod_cast x.ne_zero
  have hy : ((y : F) : K) ≠ 0 := by exact_mod_cast y.ne_zero
  have hxy : ((x * y : Fˣ) : F) = (x : F) * (y : F) := rfl
  rw [hxy, derivation_pow_mul d n (x : F) (y : F), Subfield.coe_mul, mul_pow]
  field_simp [hx, hy]
  ring

end Examples

/-! ### 3. Multiplicative quadratic functions -/

section MultiplicativeQuadratic

private theorem isSymmetric_of_swap {G S : Type*} {n : ℕ} {A : (Fin n → G) → S}
    (hswap : ∀ (i j : Fin n) (x : Fin n → G), A (x ∘ Equiv.swap i j) = A x) :
    IsSymmetric n A := by
  intro σ
  induction σ using Equiv.Perm.swap_induction_on with
  | one => intro x; rfl
  | swap_mul f i j _ ih =>
    intro x
    have hcomp : x ∘ (Equiv.swap i j * f) = (x ∘ Equiv.swap i j) ∘ f := rfl
    rw [hcomp, ih (x ∘ Equiv.swap i j), hswap i j x]

private theorem mul_all_of_isQuadraticFun_units {K : Type*} [Field K] {F : Subfield K}
    {q : F → K} (hq : IsQuadraticFun q)
    (hmul : ∀ x y : Fˣ, q ((x * y : Fˣ) : F) = q (x : F) * q (y : F)) :
    ∀ x y : F, q (x * y) = q x * q y := by
  intro x y
  by_cases hx : x = 0
  · subst hx; simp [hq.map_zero]
  · by_cases hy : y = 0
    · subst hy; simp [hq.map_zero]
    · exact hmul (Units.mk0 x hx) (Units.mk0 y hy)

private theorem polar_quartic_eq_zero {K : Type*} [Field K] [CharZero K] {F : Subfield K}
    {q : F → K} (hq : IsQuadraticFun q)
    (hmul : ∀ x y : F, q (x * y) = q x * q y) :
    ∀ v : Fin 4 → F,
      polarForm q (v 0 * v 3) (v 1 * v 2) + polarForm q (v 0 * v 2) (v 1 * v 3) +
        polarForm q (v 0 * v 1) (v 2 * v 3) -
      polarForm q (v 0) (v 1) * polarForm q (v 2) (v 3) -
      polarForm q (v 0) (v 2) * polarForm q (v 1) (v 3) -
      polarForm q (v 0) (v 3) * polarForm q (v 1) (v 2) = 0 := by
  let B := polarForm q
  let B4 : (Fin 4 → F) → K := fun v ↦
    B (v 0 * v 3) (v 1 * v 2) + B (v 0 * v 2) (v 1 * v 3) + B (v 0 * v 1) (v 2 * v 3) -
    B (v 0) (v 1) * B (v 2) (v 3) - B (v 0) (v 2) * B (v 1) (v 3) -
    B (v 0) (v 3) * B (v 1) (v 2)
  have hS : IsSymmetric 4 B4 := by
    refine isSymmetric_of_swap fun i j v ↦ ?_
    have hcomm : ∀ a b : F, B a b = B b a := polarForm_comm q
    have h01 := hcomm (v 1) (v 0)
    have h02 := hcomm (v 2) (v 0)
    have h03 := hcomm (v 3) (v 0)
    have h12 := hcomm (v 2) (v 1)
    have h13 := hcomm (v 3) (v 1)
    have h23 := hcomm (v 3) (v 2)
    have hp1 := hcomm (v 1 * v 2) (v 0 * v 3)
    have hp2 := hcomm (v 1 * v 3) (v 0 * v 2)
    have hp3 := hcomm (v 2 * v 3) (v 0 * v 1)
    fin_cases i <;> fin_cases j <;>
      simp [B4, Equiv.swap_apply_def, mul_comm (v 1) (v 0), mul_comm (v 2) (v 0),
        mul_comm (v 3) (v 0), mul_comm (v 2) (v 1), mul_comm (v 3) (v 1), mul_comm (v 3) (v 2),
        h01, h02, h03, h12, h13, h23, hp1, hp2, hp3] <;>
      ring
  have hA : IsMultiAdditive 4 B4 := by
    intro v i u w
    have hl := hq.polarForm_add_left
    have hr := hq.polarForm_add_right
    fin_cases i <;>
      simp [B4, B, add_mul, mul_add, hl, hr] <;>
      ring
  have hdiag : diag B4 = 0 := by
    ext x
    simp only [diag_apply, Pi.zero_apply, B4, B, hq.polarForm_self, hmul x x]
    ring
  have hdiv : Function.Surjective
      (pnatSMul (⟨(4 : ℕ).factorial, Nat.factorial_pos 4⟩ : ℕ+) : F → F) ∨
      Function.Injective (fun s : K ↦ (4 : ℕ).factorial • s) := by
    refine Or.inr fun s₁ s₂ hs ↦ ?_
    have hfac : ((4 : ℕ).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos 4).ne'
    simp only [nsmul_eq_mul] at hs
    exact mul_left_cancel₀ hfac hs
  have hzero : B4 = 0 := eq_zero_of_diag_eq_zero hdiv hS hA hdiag
  intro v
  exact congr_fun hzero v

/-- Master extension theorem for multiplicative quadratic functions: given a characteristic-zero
field `K`, a subfield `F : Subfield K`, a field embedding `ι : K →+* L` such that every element in
the image of `ι` has a square root in `L`, and a quadratic function `q : F → K` that is
multiplicative on `Fˣ`, there exist `c ∈ {0, 1}` and unital ring homomorphisms `φ₁, φ₂ : F →+* L`
such that `ι (q x) = ι c * φ₁ x * φ₂ x` for all `x : F`. -/
theorem exists_ringHom_mul_of_isQuadraticFun_multiplicative_of_exists_sq
    {K L : Type*} [Field K] [CharZero K] [Field L] (ι : K →+* L)
    (hsq : ∀ y : K, ∃ s : L, s ^ 2 = ι y)
    {F : Subfield K} {q : F → K} (hq : IsQuadraticFun q)
    (hmul : ∀ x y : Fˣ, q ((x * y : Fˣ) : F) = q (x : F) * q (y : F)) :
    ∃ (c : K) (φ₁ φ₂ : F →+* L), (c = 0 ∨ c = 1) ∧
      ∀ x : F, ι (q x) = ι c * φ₁ x * φ₂ x := by
  have hmul_all : ∀ x y : F, q (x * y) = q x * q y :=
    mul_all_of_isQuadraticFun_units hq hmul
  have hq1_sq : q 1 * q 1 = q 1 := by
    simpa [mul_one] using (hmul_all 1 1).symm
  have hq1_cases : q 1 = 0 ∨ q 1 = 1 := by
    have hfac : q 1 * (q 1 - 1) = 0 := by linear_combination hq1_sq
    rcases mul_eq_zero.mp hfac with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  rcases hq1_cases with hq1_0 | hq1_1
  · refine ⟨0, ι.comp F.subtype, ι.comp F.subtype, Or.inl rfl, fun x ↦ ?_⟩
    have hqx : q x = 0 := by
      have := hmul_all x 1
      rw [mul_one, hq1_0, mul_zero] at this
      exact this
    simp [hqx]
  · have hB4 := polar_quartic_eq_zero hq hmul_all
    let B := polarForm q
    let a : F →+ K := hq.polarAddMonoidHomLeft 1
    have ha_def : ∀ x : F, a x = B x 1 := fun _ ↦ rfl
    have ha1 : a 1 = 1 := by
      rw [ha_def]
      exact (hq.polarForm_self 1).trans hq1_1
    have hq_eq : ∀ x : F, q x = 2 * a x ^ 2 - a (x * x) := by
      intro x
      have h := hB4 ![x, x, 1, 1]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        mul_one, hq.polarForm_self, hq1_1] at h
      change q x + q x + a (x * x) - q x - a x * a x - a x * a x = 0 at h
      linear_combination h
    have hB_eq : ∀ x y : F, B x y = 2 * a x * a y - a (x * y) := by
      intro x y
      have h2 : (2 : K) ≠ 0 := two_ne_zero
      have hxy := hq_eq (x + y)
      have hx := hq_eq x
      have hy := hq_eq y
      have hadd : (x + y) * (x + y) = x * x + x * y + x * y + y * y := by ring
      rw [hadd, map_add, map_add, map_add, map_add] at hxy
      change (q (x + y) - q x - q y) / 2 = 2 * a x * a y - a (x * y)
      rw [hxy, hx, hy]
      field_simp [h2]
      ring
    have htriple : ∀ x y z : F,
        a (x * y * z) = a x * a (y * z) + a y * a (x * z) +
          (a (x * y) - 2 * a x * a y) * a z := by
      intro x y z
      have h := hB4 ![x, y, z, 1]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_one] at h
      change B x (y * z) + B (x * z) y + B (x * y) z -
        B x y * B z 1 - B x z * B y 1 - B x 1 * B y z = 0 at h
      rw [hB_eq x (y * z), hB_eq (x * z) y, hB_eq (x * y) z, hB_eq x y, hB_eq x z, hB_eq y z,
        ← ha_def x, ← ha_def y, ← ha_def z] at h
      have hmul1 : x * (y * z) = x * y * z := (mul_assoc x y z).symm
      have hmul2 : x * z * y = x * y * z := by ring
      rw [hmul1, hmul2] at h
      have h3 : (3 : K) ≠ 0 := by norm_num
      have h3eq : (3 : K) * (a (x * y * z) - (a x * a (y * z) + a y * a (x * z) +
          (a (x * y) - 2 * a x * a y) * a z)) = 0 := by linear_combination -h
      exact sub_eq_zero.mp ((mul_eq_zero.mp h3eq).resolve_left h3)
    let D : F → F → K := fun x y ↦ a (x * y) - a x * a y
    have hD_symm : ∀ x y : F, D x y = D y x := fun x y ↦ by
      simp only [D, mul_comm x y, mul_comm (a x) (a y)]
    have hD_add_left : ∀ x₁ x₂ y : F, D (x₁ + x₂) y = D x₁ y + D x₂ y := fun x₁ x₂ y ↦ by
      simp only [D, add_mul, map_add]; ring
    have hD_add_right : ∀ x y₁ y₂ : F, D x (y₁ + y₂) = D x y₁ + D x y₂ := fun x y₁ y₂ ↦ by
      simp only [D, mul_add, map_add]; ring
    have hD_one_left : ∀ y : F, D 1 y = 0 := fun y ↦ by
      simp only [D, one_mul, ha1, one_mul, sub_self]
    have hD_leib : ∀ x y z : F, D (x * y) z = a x * D y z + a y * D x z := fun x y z ↦ by
      simp only [D]
      linear_combination htriple x y z
    have hq_D : ∀ x : F, q x = a x ^ 2 - D x x := fun x ↦ by
      simp only [D]; linear_combination hq_eq x
    have hD_sq : ∀ x y : F, D x y ^ 2 = D x x * D y y := by
      intro x y
      have hDxy : D (x * y) (x * y) =
          a x ^ 2 * D y y + 2 * a x * a y * D x y + a y ^ 2 * D x x := by
        rw [hD_leib x y (x * y), hD_symm y (x * y), hD_symm x (x * y),
          hD_leib x y y, hD_leib x y x, hD_symm y x]
        ring
      have hqxy := hmul_all x y
      rw [hq_D (x * y), hq_D x, hq_D y, hDxy] at hqxy
      have haxy : a (x * y) = a x * a y + D x y := by simp only [D]; ring
      rw [haxy] at hqxy
      linear_combination hqxy
    by_cases hD0 : ∀ z : F, D z z = 0
    · have hD_all : ∀ x y : F, D x y = 0 := fun x y ↦ by
        have h := hD_sq x y
        rw [hD0 x, hD0 y, mul_zero] at h
        exact sq_eq_zero_iff.mp h
      let φ : F →+* K :=
        { toFun := a
          map_one' := ha1
          map_mul' := fun x y ↦ sub_eq_zero.mp (hD_all x y)
          map_zero' := map_zero a
          map_add' := map_add a }
      refine ⟨1, ι.comp φ, ι.comp φ, Or.inr rfl, fun x ↦ ?_⟩
      simp only [map_one, one_mul, RingHom.comp_apply]
      rw [← map_mul, hq_D x, hD0 x, sub_zero, sq]
      rfl
    · push Not at hD0
      obtain ⟨z₀, hz₀⟩ := hD0
      let c₀ : K := D z₀ z₀
      let h : F → K := fun x ↦ D x z₀
      have hpol : ∀ x y z : F, D x y * D x z = D x x * D y z := by
        intro x y z
        have h1 := hD_sq x (y + z)
        have h2 := hD_sq x y
        have h3 := hD_sq x z
        rw [hD_add_right x y z, hD_add_left y z (y + z), hD_add_right y y z,
          hD_add_right z y z, hD_symm z y] at h1
        have h2k : (2 : K) ≠ 0 := two_ne_zero
        have h2eq : (2 : K) * (D x y * D x z - D x x * D y z) = 0 := by
          linear_combination h1 - h2 - h3
        exact sub_eq_zero.mp ((mul_eq_zero.mp h2eq).resolve_left h2k)
      have hrank1 : ∀ x y : F, h x * h y = c₀ * D x y := fun x y ↦ by
        simp only [h, c₀]
        rw [hD_symm x z₀, hD_symm y z₀]
        exact hpol z₀ x y
      obtain ⟨s, hs⟩ := hsq c₀
      have hic0 : ι c₀ ≠ 0 := by
        intro hzero
        exact hz₀ (ι.injective (by simpa using hzero))
      let mkHom : ∀ t : L, t ^ 2 = ι c₀ → F →+* L := fun t ht ↦
        { toFun := fun x ↦ ι (a x) + t⁻¹ * ι (h x)
          map_one' := by simp [ha1, h, hD_one_left z₀]
          map_zero' := by
            have hh0 : h 0 = 0 := by simp [h, D]
            simp [hh0]
          map_add' := fun x y ↦ by
            have hhadd : h (x + y) = h x + h y := hD_add_left x y z₀
            rw [map_add, hhadd, map_add, map_add, mul_add]
            ring
          map_mul' := fun x y ↦ by
            have hhxy : h (x * y) = a x * h y + a y * h x := hD_leib x y z₀
            have hinv : t⁻¹ * t⁻¹ * ι (h x * h y) = ι (D x y) := by
              rw [hrank1 x y, map_mul, ← mul_inv, ← sq, ht, ← mul_assoc,
                inv_mul_cancel₀ hic0, one_mul]
            have haxy : a (x * y) = a x * a y + D x y := by simp only [D]; ring
            calc
              ι (a (x * y)) + t⁻¹ * ι (h (x * y))
                = ι (a x) * ι (a y) + ι (D x y) +
                    t⁻¹ * (ι (a x) * ι (h y) + ι (a y) * ι (h x)) := by
                  rw [haxy, hhxy, map_add, map_mul, map_add, map_mul, map_mul]
              _ = ι (a x) * ι (a y) + t⁻¹ * t⁻¹ * (ι (h x) * ι (h y)) +
                    t⁻¹ * (ι (a x) * ι (h y) + ι (a y) * ι (h x)) := by
                  rw [← map_mul ι (h x) (h y), hinv]
              _ = (ι (a x) + t⁻¹ * ι (h x)) * (ι (a y) + t⁻¹ * ι (h y)) := by ring }
      let φ₁ : F →+* L := mkHom s hs
      let φ₂ : F →+* L := mkHom (-s) (by rw [neg_sq]; exact hs)
      refine ⟨1, φ₁, φ₂, Or.inr rfl, fun x ↦ ?_⟩
      simp only [map_one, one_mul]
      change ι (q x) = (ι (a x) + s⁻¹ * ι (h x)) * (ι (a x) + (-s)⁻¹ * ι (h x))
      rw [inv_neg, neg_mul, hq_D x, map_sub, map_pow]
      have hsqterm : s⁻¹ * ι (h x) * (s⁻¹ * ι (h x)) = ι (D x x) := by
        calc
          s⁻¹ * ι (h x) * (s⁻¹ * ι (h x))
            = (s ^ 2)⁻¹ * ι (h x * h x) := by rw [map_mul, sq, mul_inv]; ring
          _ = (ι c₀)⁻¹ * (ι c₀ * ι (D x x)) := by rw [hs, hrank1 x x, map_mul]
          _ = ι (D x x) := by rw [← mul_assoc, inv_mul_cancel₀ hic0, one_mul]
      linear_combination hsqterm

/-- Sharp codomain-valued form of the characterization of multiplicative quadratic functions over a
quadratically closed characteristic-zero field (`∀ y : K, ∃ s : K, s ^ 2 = y`). -/
theorem exists_ringHom_mul_of_isQuadraticFun_multiplicative_of_quadClosed
    {K : Type*} [Field K] [CharZero K]
    (hquad : ∀ y : K, ∃ s : K, s ^ 2 = y)
    {F : Subfield K} {q : F → K} (hq : IsQuadraticFun q)
    (hmul : ∀ x y : Fˣ, q ((x * y : Fˣ) : F) = q (x : F) * q (y : F)) :
    ∃ (c : K) (φ₁ φ₂ : F →+* K), (c = 0 ∨ c = 1) ∧ ∀ x : F, q x = c * φ₁ x * φ₂ x :=
  exists_ringHom_mul_of_isQuadraticFun_multiplicative_of_exists_sq (RingHom.id K) hquad hq hmul

/-- Unconditional form of the characterization of multiplicative quadratic functions for any
characteristic-zero field `K`, with homomorphisms taking values in `AlgebraicClosure K`. -/
theorem exists_ringHom_mul_of_isQuadraticFun_multiplicative_algClosure
    {K : Type*} [Field K] [CharZero K] {F : Subfield K} {q : F → K} (hq : IsQuadraticFun q)
    (hmul : ∀ x y : Fˣ, q ((x * y : Fˣ) : F) = q (x : F) * q (y : F)) :
    ∃ (c : K) (φ₁ φ₂ : F →+* AlgebraicClosure K), (c = 0 ∨ c = 1) ∧
      ∀ x : F,
        algebraMap K (AlgebraicClosure K) (q x) =
          algebraMap K (AlgebraicClosure K) c * φ₁ x * φ₂ x :=
  exists_ringHom_mul_of_isQuadraticFun_multiplicative_of_exists_sq
    (algebraMap K (AlgebraicClosure K))
    (fun y ↦ IsAlgClosed.exists_pow_nat_eq (algebraMap K (AlgebraicClosure K) y) (by norm_num))
    hq hmul

/-- Characterization of multiplicative quadratic functions over an algebraically closed
characteristic-zero field `K`: every quadratic `q : F → K` that is multiplicative on `Fˣ` has the
form `q x = c * φ₁ x * φ₂ x` for `c ∈ {0, 1}` and unital ring homomorphisms `φ₁, φ₂ : F →+* K`. -/
theorem exists_ringHom_mul_of_isQuadraticFun_multiplicative
    {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {F : Subfield K} {q : F → K}
    (hq : IsQuadraticFun q)
    (hmul : ∀ x y : Fˣ, q ((x * y : Fˣ) : F) = q (x : F) * q (y : F)) :
    ∃ (c : K) (φ₁ φ₂ : F →+* K), (c = 0 ∨ c = 1) ∧ ∀ x : F, q x = c * φ₁ x * φ₂ x :=
  exists_ringHom_mul_of_isQuadraticFun_multiplicative_of_quadClosed
    (fun y ↦ IsAlgClosed.exists_pow_nat_eq y (by norm_num)) hq hmul

/-- Non-unital ring homomorphism corollary over an algebraically closed characteristic-zero field
`K`: the scalar `c ∈ {0, 1}` is absorbed into the non-unital ring homomorphisms `φ₁, φ₂ : F →ₙ+* K`.
-/
theorem exists_nonUnitalRingHom_mul_of_isQuadraticFun_multiplicative
    {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {F : Subfield K} {q : F → K}
    (hq : IsQuadraticFun q)
    (hmul : ∀ x y : Fˣ, q ((x * y : Fˣ) : F) = q (x : F) * q (y : F)) :
    ∃ (φ₁ φ₂ : F →ₙ+* K), ∀ x : F, q x = φ₁ x * φ₂ x := by
  obtain ⟨c, φ₁, φ₂, hc, hqeq⟩ :=
    exists_ringHom_mul_of_isQuadraticFun_multiplicative hq hmul
  rcases hc with rfl | rfl
  · refine ⟨0, 0, fun x ↦ ?_⟩
    simpa using hqeq x
  · refine ⟨φ₁.toNonUnitalRingHom, φ₂.toNonUnitalRingHom, fun x ↦ ?_⟩
    change q x = φ₁ x * φ₂ x
    simpa only [one_mul] using hqeq x

/-- Converse direction: for any `c ∈ {0, 1}` and unital ring homomorphisms `φ₁, φ₂ : F →+* K`, the
function `x ↦ c * φ₁ x * φ₂ x` is quadratic and multiplicative on `Fˣ`. -/
theorem isQuadraticFun_and_multiplicative_of_const_mul_ringHom
    {K : Type*} [Field K] [CharZero K] {F : Subfield K} {c : K} (hc : c = 0 ∨ c = 1)
    (φ₁ φ₂ : F →+* K) :
    IsQuadraticFun (fun x : F ↦ c * φ₁ x * φ₂ x) ∧
      ∀ x y : Fˣ,
        c * φ₁ ((x * y : Fˣ) : F) * φ₂ ((x * y : Fˣ) : F) =
          (c * φ₁ (x : F) * φ₂ (x : F)) * (c * φ₁ (y : F) * φ₂ (y : F)) := by
  refine ⟨?_, fun x y ↦ ?_⟩
  · have hfun : (fun x : F ↦ c * φ₁ x * φ₂ x) = c • (fun x : F ↦ φ₁ x * φ₂ x) := by
      ext x; simp [mul_assoc]
    rw [hfun]
    exact (isQuadraticFun_mul_ringHom φ₁ φ₂).smul c
  · rcases hc with rfl | rfl
    · simp
    · simp only [one_mul, Units.val_mul, map_mul]; ring

/-- Full equivalence characterizing multiplicative quadratic functions over an algebraically closed
characteristic-zero field `K`. -/
theorem isQuadraticFun_and_multiplicative_iff
    {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] {F : Subfield K} {q : F → K} :
    (IsQuadraticFun q ∧ ∀ x y : Fˣ, q ((x * y : Fˣ) : F) = q (x : F) * q (y : F)) ↔
      ∃ (c : K) (φ₁ φ₂ : F →+* K), (c = 0 ∨ c = 1) ∧ ∀ x : F, q x = c * φ₁ x * φ₂ x := by
  constructor
  · rintro ⟨hq, hmul⟩
    exact exists_ringHom_mul_of_isQuadraticFun_multiplicative hq hmul
  · rintro ⟨c, φ₁, φ₂, hc, hqeq⟩
    have hfun : q = fun x : F ↦ c * φ₁ x * φ₂ x := funext hqeq
    rw [hfun]
    exact isQuadraticFun_and_multiplicative_of_const_mul_ringHom hc φ₁ φ₂

/-- Unconditional equivalence characterizing multiplicative quadratic functions `q : F → K` over
any characteristic-zero field `K` via homomorphisms `F →+* AlgebraicClosure K`. -/
theorem isQuadraticFun_and_multiplicative_iff_algClosure
    {K : Type*} [Field K] [CharZero K] {F : Subfield K} {q : F → K} :
    (IsQuadraticFun q ∧ ∀ x y : Fˣ, q ((x * y : Fˣ) : F) = q (x : F) * q (y : F)) ↔
      ∃ (c : K) (φ₁ φ₂ : F →+* AlgebraicClosure K), (c = 0 ∨ c = 1) ∧
        ∀ x : F,
          algebraMap K (AlgebraicClosure K) (q x) =
            algebraMap K (AlgebraicClosure K) c * φ₁ x * φ₂ x := by
  constructor
  · rintro ⟨hq, hmul⟩
    exact exists_ringHom_mul_of_isQuadraticFun_multiplicative_algClosure hq hmul
  · rintro ⟨c, φ₁, φ₂, hc, hqeq⟩
    let ι : K →+* AlgebraicClosure K := algebraMap K (AlgebraicClosure K)
    have hinj : Function.Injective ι := ι.injective
    refine ⟨isQuadraticFun_iff_parallelogram.mpr fun x y ↦ hinj ?_, fun x y ↦ hinj ?_⟩
    · simp only [map_add, map_mul, map_ofNat, ι, hqeq (x + y), hqeq (x - y), hqeq x, hqeq y,
        map_sub]
      ring
    · rcases hc with rfl | rfl
      · simp [ι, hqeq]
      · simp only [map_mul, ι, hqeq, map_one, one_mul, Units.val_mul]
        ring

end MultiplicativeQuadratic

/-! ### 4. Counterexample without quadratic closure -/

section Counterexample

private noncomputable abbrev cubeTwoPoly : ℚ[X] := Polynomial.X ^ 3 - Polynomial.C 2

private theorem rat_cube_ne_two (r : ℚ) : r ^ 3 ≠ 2 := by
  intro hr
  have hden : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_pos.ne'
  have hrat : ((r.num : ℚ) / (r.den : ℚ)) ^ 3 = 2 := by
    rwa [Rat.num_div_den]
  have hq : (r.num : ℚ) ^ 3 = 2 * (r.den : ℚ) ^ 3 := by
    rw [div_pow, div_eq_iff (pow_ne_zero 3 hden)] at hrat
    linarith
  have hint : r.num ^ 3 = 2 * (r.den : ℤ) ^ 3 := by
    exact_mod_cast hq
  have hnat : r.num.natAbs ^ 3 = 2 * r.den ^ 3 := by
    have habs := congr_arg Int.natAbs hint
    simpa [Int.natAbs_pow, Int.natAbs_mul] using habs
  have hdvd_num : 2 ∣ r.num.natAbs :=
    Nat.Prime.dvd_of_dvd_pow Nat.prime_two (n := 3) ⟨r.den ^ 3, hnat⟩
  obtain ⟨k, hk⟩ := hdvd_num
  have hden_eq : r.den ^ 3 = 4 * k ^ 3 := by
    rw [hk] at hnat
    linarith
  have hdvd_den : 2 ∣ r.den :=
    Nat.Prime.dvd_of_dvd_pow Nat.prime_two (n := 3) ⟨2 * k ^ 3, by linarith⟩
  have hgcd : 2 ∣ Nat.gcd r.num.natAbs r.den := Nat.dvd_gcd ⟨k, hk⟩ hdvd_den
  rw [r.reduced] at hgcd
  omega

private theorem cubeTwoPoly_monic : cubeTwoPoly.Monic :=
  Polynomial.monic_X_pow_sub_C 2 (by decide)

private theorem cubeTwoPoly_natDegree : cubeTwoPoly.natDegree = 3 :=
  Polynomial.natDegree_X_pow_sub_C (n := 3) (a := (2 : ℚ))

private theorem cubeTwoPoly_irreducible : Irreducible cubeTwoPoly := by
  rw [cubeTwoPoly_monic.irreducible_iff_roots_eq_zero_of_degree_le_three
    (by rw [cubeTwoPoly_natDegree]; decide) (by rw [cubeTwoPoly_natDegree])]
  rw [Multiset.eq_zero_iff_forall_notMem]
  intro r hr
  rw [Polynomial.mem_roots cubeTwoPoly_monic.ne_zero, Polynomial.IsRoot.def] at hr
  simp only [cubeTwoPoly, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C, sub_eq_zero] at hr
  exact rat_cube_ne_two r hr

/-- Counterexample showing that codomain-valued homomorphisms `φ₁, φ₂ : F → K` in the
characterization of multiplicative quadratic functions need not exist when `K` is not quadratically
closed: on `K = ℚ(∛2)` and `F = ⊤`, the norm-cofactor map `q(x) = N_{K/ℚ}(x) / x` (extended by
`q(0) = 0`) is quadratic and multiplicative on `Fˣ`, yet cannot be expressed as `c * φ₁ x * φ₂ x`
with `c ∈ {0, 1}` and non-unital (or unital) ring homomorphisms `φ₁, φ₂ : F →ₙ+* K`. -/
theorem exists_counterexample_thm_mult :
    ∃ (K : Type) (_ : Field K) (_ : CharZero K) (F : Subfield K) (q : F → K),
      IsQuadraticFun q ∧
      (∀ x y : Fˣ, q ((x * y : Fˣ) : F) = q (x : F) * q (y : F)) ∧
      ¬ ∃ (c : K) (φ₁ φ₂ : F →ₙ+* K), (c = 0 ∨ c = 1) ∧ ∀ x : F, q x = c * φ₁ x * φ₂ x := by
  let _ : Fact (Irreducible cubeTwoPoly) := ⟨cubeTwoPoly_irreducible⟩
  let K := AdjoinRoot cubeTwoPoly
  let α : K := AdjoinRoot.root cubeTwoPoly
  have hα3 : α ^ 3 = 2 := by
    have hroot : Polynomial.eval₂ (algebraMap ℚ K) α cubeTwoPoly = 0 :=
      AdjoinRoot.eval₂_root cubeTwoPoly
    simp only [cubeTwoPoly, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, sub_eq_zero] at hroot
    rw [Polynomial.eval₂_C] at hroot
    simpa using hroot
  let pb : PowerBasis ℚ K := AdjoinRoot.powerBasis cubeTwoPoly_monic.ne_zero
  have hdim : pb.dim = 3 := by
    change cubeTwoPoly.natDegree = 3
    exact cubeTwoPoly_natDegree
  have hgen : pb.gen = α := rfl
  let coord : Fin 3 → K →ₗ[ℚ] ℚ := fun i ↦
    (Finsupp.lapply (i.cast hdim.symm)).comp pb.basis.repr.toLinearMap
  have hbasis_pow : ∀ i : Fin 3, pb.basis (i.cast hdim.symm) = α ^ (i : ℕ) := fun i ↦ by
    simp [hgen]
  have hrepr_eq : ∀ x : K,
      x = ((coord 0 x : ℚ) : K) + ((coord 1 x : ℚ) : K) * α +
        ((coord 2 x : ℚ) : K) * α ^ 2 := by
    intro x
    have hsum := (pb.basis.sum_repr x).symm
    have hreindex :
        ∑ j : Fin pb.dim, pb.basis.repr x j • pb.basis j =
          ∑ i : Fin 3, coord i x • α ^ (i : ℕ) := by
      refine Fintype.sum_equiv (finCongr hdim) _ _ fun j ↦ ?_
      have hj : (finCongr hdim j).cast hdim.symm = j := Fin.ext rfl
      simp only [coord, LinearMap.comp_apply, LinearEquiv.coe_coe, Finsupp.lapply_apply, hj]
      rw [← hbasis_pow (finCongr hdim j), hj]
    rw [hreindex, Fin.sum_univ_three] at hsum
    simpa [Algebra.smul_def, map_ratCast, pow_zero, pow_one, mul_one] using hsum
  have hcoord_lin : ∀ a₀ a₁ a₂ : ℚ,
      coord 0 (((a₀ : ℚ) : K) + ((a₁ : ℚ) : K) * α + ((a₂ : ℚ) : K) * α ^ 2) = a₀ ∧
      coord 1 (((a₀ : ℚ) : K) + ((a₁ : ℚ) : K) * α + ((a₂ : ℚ) : K) * α ^ 2) = a₁ ∧
      coord 2 (((a₀ : ℚ) : K) + ((a₁ : ℚ) : K) * α + ((a₂ : ℚ) : K) * α ^ 2) = a₂ := by
    intro a₀ a₁ a₂
    have h1 : ((a₀ : ℚ) : K) = a₀ • pb.basis ((0 : Fin 3).cast hdim.symm) := by
      rw [hbasis_pow 0]; simp [Algebra.smul_def]
    have h2 : ((a₁ : ℚ) : K) * α = a₁ • pb.basis ((1 : Fin 3).cast hdim.symm) := by
      rw [hbasis_pow 1]; simp [Algebra.smul_def]
    have h3 : ((a₂ : ℚ) : K) * α ^ 2 = a₂ • pb.basis ((2 : Fin 3).cast hdim.symm) := by
      rw [hbasis_pow 2]; simp [Algebra.smul_def]
    have hci : ∀ i j : Fin 3,
        coord i (pb.basis (j.cast hdim.symm)) = if i = j then 1 else 0 := fun i j ↦ by
      simp only [coord, LinearMap.comp_apply, LinearEquiv.coe_coe, Finsupp.lapply_apply,
        pb.basis.repr_self, Finsupp.single_apply]
      have hiff : j.cast hdim.symm = i.cast hdim.symm ↔ i = j := by
        constructor
        · intro heq
          have hval : (j.cast hdim.symm).val = (i.cast hdim.symm).val :=
            congr_arg (Fin.val (n := pb.dim)) heq
          simp only [Fin.val_cast] at hval
          exact (Fin.ext hval).symm
        · rintro rfl; rfl
      simp [hiff]
    rw [h1, h2, h3]
    refine ⟨?_, ?_, ?_⟩ <;>
      simp only [map_add, map_smul, hci, smul_eq_mul] <;>
      norm_num
  have hcoord_mul : ∀ x y : K,
      coord 0 (x * y) =
        coord 0 x * coord 0 y + 2 * coord 1 x * coord 2 y + 2 * coord 2 x * coord 1 y ∧
      coord 1 (x * y) =
        coord 0 x * coord 1 y + coord 1 x * coord 0 y + 2 * coord 2 x * coord 2 y ∧
      coord 2 (x * y) =
        coord 0 x * coord 2 y + coord 1 x * coord 1 y + coord 2 x * coord 0 y := by
    intro x y
    have hxy : x * y =
        ((coord 0 x * coord 0 y + 2 * coord 1 x * coord 2 y + 2 * coord 2 x * coord 1 y : ℚ) : K) +
        ((coord 0 x * coord 1 y + coord 1 x * coord 0 y + 2 * coord 2 x * coord 2 y : ℚ) : K) * α +
        ((coord 0 x * coord 2 y + coord 1 x * coord 1 y + coord 2 x * coord 0 y : ℚ) : K) *
          α ^ 2 := by
      conv_lhs => rw [hrepr_eq x, hrepr_eq y]
      push_cast
      linear_combination
        (((coord 1 x : K) * (coord 2 y : K) + (coord 2 x : K) * (coord 1 y : K)) +
          (coord 2 x : K) * (coord 2 y : K) * α) * hα3
    rw [hxy]
    exact hcoord_lin _ _ _
  let qK : K → K := fun x ↦
    ((coord 0 x ^ 2 - 2 * coord 1 x * coord 2 x : ℚ) : K) +
    ((2 * coord 2 x ^ 2 - coord 0 x * coord 1 x : ℚ) : K) * α +
    ((coord 1 x ^ 2 - coord 0 x * coord 2 x : ℚ) : K) * α ^ 2
  have hqK_quad : IsQuadraticFun qK := by
    rw [isQuadraticFun_iff_parallelogram]
    intro x y
    simp only [qK, map_add, map_sub]
    push_cast
    ring
  have hqK_mul : ∀ x y : K, qK (x * y) = qK x * qK y := by
    intro x y
    obtain ⟨hm0, hm1, hm2⟩ := hcoord_mul x y
    simp only [qK, hm0, hm1, hm2]
    push_cast
    set a₀ : K := ((coord 0 x : ℚ) : K)
    set a₁ : K := ((coord 1 x : ℚ) : K)
    set a₂ : K := ((coord 2 x : ℚ) : K)
    set b₀ : K := ((coord 0 y : ℚ) : K)
    set b₁ : K := ((coord 1 y : ℚ) : K)
    set b₂ : K := ((coord 2 y : ℚ) : K)
    linear_combination
      -((2 * a₂ ^ 2 - a₀ * a₁) * (b₁ ^ 2 - b₀ * b₂) +
        (a₁ ^ 2 - a₀ * a₂) * (2 * b₂ ^ 2 - b₀ * b₁) +
        (a₁ ^ 2 - a₀ * a₂) * (b₁ ^ 2 - b₀ * b₂) * α) * hα3
  have hqK_one : qK 1 = 1 := by
    have hc1 : coord 0 (1 : K) = 1 ∧ coord 1 (1 : K) = 0 ∧ coord 2 (1 : K) = 0 := by
      have h1eq : (1 : K) = (((1 : ℚ) : K) + ((0 : ℚ) : K) * α + ((0 : ℚ) : K) * α ^ 2) := by
        simp
      rw [h1eq]
      exact hcoord_lin 1 0 0
    simp [qK, hc1.1, hc1.2.1, hc1.2.2]
  have hqK_ne_sq : qK (1 + α) ≠ (1 + α) * (1 + α) := by
    have hc : coord 0 (1 + α) = 1 ∧ coord 1 (1 + α) = 1 ∧ coord 2 (1 + α) = 0 := by
      have heq : (1 + α : K) = (((1 : ℚ) : K) + ((1 : ℚ) : K) * α + ((0 : ℚ) : K) * α ^ 2) := by
        simp
      rw [heq]
      exact hcoord_lin 1 1 0
    have hLHS : qK (1 + α) = (((1 : ℚ) : K) + ((-1 : ℚ) : K) * α + ((1 : ℚ) : K) * α ^ 2) := by
      simp only [qK, hc.1, hc.2.1, hc.2.2]
      norm_num
    have hRHS : (1 + α) * (1 + α) =
        (((1 : ℚ) : K) + ((2 : ℚ) : K) * α + ((1 : ℚ) : K) * α ^ 2) := by
      push_cast; ring
    intro heq
    rw [hLHS, hRHS] at heq
    have hc1 := congr_arg (coord 1) heq
    rw [(hcoord_lin 1 (-1) 1).2.1, (hcoord_lin 1 2 1).2.1] at hc1
    norm_num at hc1
  have hhom_id : ∀ ψ : K →+* K, ψ = RingHom.id K := by
    intro ψ
    have hψα3 : ψ α ^ 3 = 2 := by
      calc
        ψ α ^ 3 = ψ (α ^ 3) := (map_pow ψ α 3).symm
        _ = ψ 2 := by rw [hα3]
        _ = 2 := map_ofNat ψ 2
    have hψα : ψ α = α := by
      by_contra hne
      have hα_ne : α ≠ 0 := fun h0 ↦ by rw [h0] at hα3; norm_num at hα3
      let ω : K := ψ α / α
      have hω_ne : ω ≠ 1 := fun h1 ↦ hne ((div_eq_one_iff_eq hα_ne).mp h1)
      have hω3 : ω ^ 3 = 1 := by
        simp only [ω, div_pow, hψα3, hα3, div_self (by norm_num : (2 : K) ≠ 0)]
      have hω_quad : ω ^ 2 + ω + 1 = 0 := by
        have hfac : (ω - 1) * (ω ^ 2 + ω + 1) = 0 := by linear_combination hω3
        exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hω_ne)
      set a : ℚ := coord 0 ω
      set b : ℚ := coord 1 ω
      set c : ℚ := coord 2 ω
      have hexp : (((a ^ 2 + 4 * b * c + a + 1 : ℚ) : K) +
          ((2 * a * b + 2 * c ^ 2 + b : ℚ) : K) * α +
          ((b ^ 2 + 2 * a * c + c : ℚ) : K) * α ^ 2) = 0 := by
        have hωeq := hrepr_eq ω
        have hlin : (((a ^ 2 + 4 * b * c + a + 1 : ℚ) : K) +
            ((2 * a * b + 2 * c ^ 2 + b : ℚ) : K) * α +
            ((b ^ 2 + 2 * a * c + c : ℚ) : K) * α ^ 2) =
            ω ^ 2 + ω + 1 - (2 * (b : K) * (c : K) + (c : K) ^ 2 * α) * (α ^ 3 - 2) := by
          rw [hωeq]; push_cast; ring
        rw [hlin, hω_quad, hα3, sub_self, mul_zero, sub_zero]
      have h0 : a ^ 2 + 4 * b * c + a + 1 = 0 := by
        have := congr_arg (coord 0) hexp
        rw [(hcoord_lin _ _ _).1, map_zero] at this
        exact this
      have h1 : 2 * a * b + 2 * c ^ 2 + b = 0 := by
        have := congr_arg (coord 1) hexp
        rw [(hcoord_lin _ _ _).2.1, map_zero] at this
        exact this
      have h2 : b ^ 2 + 2 * a * c + c = 0 := by
        have := congr_arg (coord 2) hexp
        rw [(hcoord_lin _ _ _).2.2, map_zero] at this
        exact this
      by_cases hc0 : c = 0
      · rw [hc0] at h0 h2
        have hb0 : b = 0 := by nlinarith
        rw [hb0] at h0
        nlinarith
      · have hcube : b ^ 3 = 2 * c ^ 3 := by
          linear_combination b * h2 - c * h1
        have hrat : (b / c) ^ 3 = 2 := by
          rw [div_pow, div_eq_iff (pow_ne_zero 3 hc0)]
          exact hcube
        exact rat_cube_ne_two (b / c) hrat
    apply RingHom.ext
    intro x
    conv_lhs => rw [hrepr_eq x]
    conv_rhs => simp only [RingHom.id_apply]; rw [hrepr_eq x]
    simp [map_add, map_mul, map_pow, map_ratCast, hψα]
  let F : Subfield K := ⊤
  let qF : F → K := fun x ↦ qK (x : K)
  refine ⟨K, inferInstance, inferInstance, F, qF, ?_, ?_, ?_⟩
  · exact hqK_quad.comp_addMonoidHom F.subtype.toAddMonoidHom
  · intro x y
    exact hqK_mul (x : K) (y : K)
  · rintro ⟨c, φ₁, φ₂, hc, hqeq⟩
    rcases hc with rfl | rfl
    · have h1 := hqeq 1
      simp only [qF, Subfield.coe_one, hqK_one, zero_mul] at h1
      exact one_ne_zero h1
    · have hφ_id : ∀ φ : F →ₙ+* K, φ ≠ 0 → ∀ x : F, φ x = (x : K) := by
        intro φ hφ x
        let φu : F →+* K := NonUnitalRingHom.toRingHomOfNeZero φ hφ
        let e : K ≃+* F := (Subfield.topEquiv (K := K)).symm
        have hid : φu.comp e.toRingHom = RingHom.id K := hhom_id (φu.comp e.toRingHom)
        have hx := RingHom.congr_fun hid (x : K)
        have hex : e (x : K) = x := Subtype.ext rfl
        simpa [φu, hex] using hx
      by_cases h1 : φ₁ = 0
      · have hone := hqeq 1
        simp [qF, hqK_one, h1] at hone
      · by_cases h2 : φ₂ = 0
        · have hone := hqeq 1
          simp [qF, hqK_one, h2] at hone
        · have hbad := hqeq ⟨1 + α, trivial⟩
          simp only [qF, one_mul, hφ_id φ₁ h1, hφ_id φ₂ h2] at hbad
          exact hqK_ne_sq hbad

end Counterexample

end Papers.arxiv_2403_00518
