module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Keqin Liu, Zhi-Wei Sun, and Li-Yuan Wang, "On a determinant involving linear combinations of
Legendre symbols", arXiv:2408.07034, https://arxiv.org/abs/2408.07034. Original paper copyright
(c) 2026 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
public import TauCeti.NumberTheory.NumberField.QuadraticAlgebra

import PaperLib.NumberTheory.DirichletCharacter.RealPrimitive
import PaperLib.NumberTheory.QuadraticOrder.RealClassNumber
import Mathlib.NumberTheory.Wilson
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Cotangent
import TauCeti.NumberTheory.DirichletCharacter.LValues
import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Values
import TauCeti.NumberTheory.Multiquadratic.Quadratic.AmbiguousClassNumber
import TauCeti.NumberTheory.NumberField.Quadratic.Conjugation.NarrowClassGroup
import TauCeti.NumberTheory.NumberField.Quadratic.Model
import TauCeti.NumberTheory.NumberField.Quadratic.Units
import TauCeti.NumberTheory.NumberField.Units.Regulator.Basic
import TauCeti.NumberTheory.NumberField.Units.Torsion

/-!
# Quadratic Field Parameters and Half-Interval Legendre Symbol Arithmetic

This module develops the canonical real and imaginary quadratic field invariants and half-interval
Legendre symbol identities underlying the determinant evaluations of Liu, Sun, and Wang
(arXiv:2408.07034):

1. **Quadratic field carriers and class numbers**: for every prime $p$, the model fields
   $\mathbb{Q}(\sqrt{p}) = \mathrm{QuadraticAlgebra}\,\mathbb{Q}\,p\,0$ (with canonical positive
   real embedding `posRealSqrtHom` sending $\omega \mapsto \sqrt{p}$) and
   $\mathbb{Q}(\sqrt{-p}) = \mathrm{QuadraticAlgebra}\,\mathbb{Q}\,(-p)\,0$, together with their
   class numbers `realQuadClassNumber` ($h_p$) and `imagQuadClassNumber` ($h(-p)$).
2. **Unique fundamental unit and real class number formula**: characterization and unique existence
   of the fundamental unit $\varepsilon_p > 1$ (`realQuadFundUnit`) of $\mathbb{Q}(\sqrt{p})$, and
   Dirichlet's analytic class number formula
   $2 h_p \log \varepsilon_p = \sqrt{p}\,L(1, (\frac{\cdot}{p}))$ for $p \equiv 1 \pmod{4}$.
3. **Parameters $a_p, b_p, a_p', b_p'$ and $p \equiv 1 \pmod{4}$ arithmetic**: definitions of
   $a_p, b_p, a_p', b_p' \in \mathbb{Q}$ from $\varepsilon_p^{h_p}$ and
   $\varepsilon_p^{(2 - (2/p)) h_p}$, oddness of $h_p$, negative norm $N(\varepsilon_p) = -1$,
   negative Pell identity $p {b_p'}^2 - {a_p'}^2 = 1$, positivity and rational-integer integrality
   (`realQuadAPrimeInt`, `realQuadBPrimeInt`), and the half-factorial Legendre product
   $\prod_{j=1}^{(p-1)/2} (j/p) = (-1)^{(p-1)/4}$.
4. **Imaginary quadratic arithmetic for $p \equiv 3 \pmod{4}$**: oddness of $h(-p)$, Dirichlet's
   half-interval formula $(2 - (2/p)) h(-p) = \sum_{j=1}^{(p-1)/2} (j/p)$ for $p > 3$, and
   Mordell's sign formula $-\prod_{j=1}^{(p-1)/2} (j/p) = (-1)^{(h(-p)-1)/2}$ for $p > 3$.

## Main declarations

* `Papers.arxiv_2408_07034.instNeZeroOfFactPrime`,
  `Papers.arxiv_2408_07034.instFactNotIsSquarePrimeNat`,
  `Papers.arxiv_2408_07034.instFactNotIsSquareNatCastRat`
* `Papers.arxiv_2408_07034.posRealSqrtHom`,
  `Papers.arxiv_2408_07034.realQuadClassNumber`,
  `Papers.arxiv_2408_07034.imagQuadClassNumber`
* `Papers.arxiv_2408_07034.IsRealQuadFundUnit`,
  `Papers.arxiv_2408_07034.existsUnique_isRealQuadFundUnit`,
  `Papers.arxiv_2408_07034.realQuadFundUnit`,
  `Papers.arxiv_2408_07034.two_mul_realQuadClassNumber_mul_log_fundUnit`
* `Papers.arxiv_2408_07034.realQuadAP`, `Papers.arxiv_2408_07034.realQuadBP`,
  `Papers.arxiv_2408_07034.realQuadAPrime`, `Papers.arxiv_2408_07034.realQuadBPrime`,
  `Papers.arxiv_2408_07034.realQuadAPrimeInt`, `Papers.arxiv_2408_07034.realQuadBPrimeInt`
* `Papers.arxiv_2408_07034.odd_realQuadClassNumber_and_norm_fundUnit_eq_neg_one`,
  `Papers.arxiv_2408_07034.realQuadAPrime_sq_sub_mul_bPrime_sq`,
  `Papers.arxiv_2408_07034.realQuadAPrime_pos`, `Papers.arxiv_2408_07034.realQuadBPrime_pos`,
  `Papers.arxiv_2408_07034.intCast_realQuadAPrimeInt`,
  `Papers.arxiv_2408_07034.intCast_realQuadBPrimeInt`,
  `Papers.arxiv_2408_07034.realQuadAPrimeInt_pos`,
  `Papers.arxiv_2408_07034.realQuadBPrimeInt_pos`,
  `Papers.arxiv_2408_07034.mul_realQuadBPrimeInt_sq_sub_sq`,
  `Papers.arxiv_2408_07034.prod_legendreSym_Icc_mod_four_eq_one`
* `Papers.arxiv_2408_07034.odd_imagQuadClassNumber`,
  `Papers.arxiv_2408_07034.imagQuadClassNumber_mul_sub_eq_sum_legendreSym`,
  `Papers.arxiv_2408_07034.neg_prod_legendreSym_eq_neg_one_pow_imagQuadClassNumber`

## Source correspondence

* Section 1, equations `\eqref{abp}` and `\eqref{ab'p}`: `realQuadClassNumber`,
  `realQuadFundUnit`, `realQuadAP`, `realQuadBP`, `realQuadAPrime`, `realQuadBPrime`,
  `realQuadAPrimeInt`, `realQuadBPrimeInt`.
* Section 1, equation `\eqref{Mp}` and Section 3 (`p ≡ 3 (mod 4)` class number parity and
  half-interval product): `imagQuadClassNumber`, `odd_imagQuadClassNumber`,
  `imagQuadClassNumber_mul_sub_eq_sum_legendreSym`,
  `neg_prod_legendreSym_eq_neg_one_pow_imagQuadClassNumber`.
* Section 4, Lemma 4.3 (`\label{a+-b}` prerequisite quadratic unit, class-number formula, Pell, and
  half-interval Legendre product inputs for `p ≡ 1 (mod 4)`):
  `two_mul_realQuadClassNumber_mul_log_fundUnit`,
  `odd_realQuadClassNumber_and_norm_fundUnit_eq_neg_one`,
  `realQuadAPrime_sq_sub_mul_bPrime_sq`, `prod_legendreSym_Icc_mod_four_eq_one`.
-/

public section

open scoped NumberField

namespace Papers.arxiv_2408_07034

/-! ### 1. Canonical Quadratic Field Carriers & Real Embedding -/

/-- Any prime natural number is nonzero. -/
scoped instance instNeZeroOfFactPrime (p : ℕ) [Fact p.Prime] : NeZero p :=
  ⟨(Fact.out : p.Prime).ne_zero⟩

/-- A prime natural number cast to `ℤ` is not a square in `ℤ`. -/
scoped instance instFactNotIsSquarePrimeNat (p : ℕ) [Fact p.Prime] : Fact (¬ IsSquare (p : ℤ)) :=
  ⟨fun ⟨k, hk⟩ ↦ by
    have hp : p.Prime := Fact.out
    have habs : p = k.natAbs * k.natAbs := by
      have := congrArg Int.natAbs hk
      simpa only [Int.natAbs_natCast, Int.natAbs_mul] using this
    rcases (Nat.dvd_prime hp).mp ⟨k.natAbs, habs⟩ with h1 | hp'
    · rw [h1, mul_one] at habs
      exact hp.ne_one habs
    · rw [hp'] at habs
      have hp2 : 2 ≤ p := hp.two_le
      nlinarith⟩

/-- A natural number whose integer cast is nonsquare remains nonsquare when cast to `ℚ`. -/
scoped instance instFactNotIsSquareNatCastRat (n : ℕ) [Fact (¬ IsSquare (n : ℤ))] :
    Fact (¬ IsSquare (n : ℚ)) :=
  ⟨by
    rw [show (n : ℚ) = ((n : ℤ) : ℚ) from (Int.cast_natCast n).symm]
    exact (Rat.instFactNotIsSquareIntCast (n : ℤ)).out⟩

/-- The negative of a nonzero natural number cast to `ℚ` is not a square in `ℚ`. -/
scoped instance instFactNotIsSquareNegNatCastRat (n : ℕ) [NeZero n] :
    Fact (¬ IsSquare (-(n : ℤ) : ℚ)) :=
  ⟨fun ⟨r, hr⟩ ↦ by
    have hneg : (-(n : ℤ) : ℚ) < 0 := by
      have : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr (NeZero.pos n)
      simpa using neg_lt_zero.mpr this
    linarith [mul_self_nonneg r]⟩

/-- The canonical positive real `ℚ`-algebra embedding of `QuadraticAlgebra ℚ (p : ℚ) 0` sending
the generator `ω` to `Real.sqrt p`. -/
noncomputable def posRealSqrtHom (p : ℕ) : QuadraticAlgebra ℚ (p : ℚ) 0 →ₐ[ℚ] ℝ :=
  QuadraticAlgebra.lift ⟨Real.sqrt (p : ℝ), by
    rw [Real.mul_self_sqrt (Nat.cast_nonneg p)]
    simp [Algebra.smul_def]⟩

/-- Definitional unfolding of `posRealSqrtHom`. -/
theorem posRealSqrtHom_def (p : ℕ) :
    posRealSqrtHom p = QuadraticAlgebra.lift ⟨Real.sqrt (p : ℝ), by
      rw [Real.mul_self_sqrt (Nat.cast_nonneg p)]
      simp [Algebra.smul_def]⟩ := by
  rfl

/-- Evaluation formula for `posRealSqrtHom` on `z = z.re + z.im ω`. -/
@[simp, grind =]
theorem posRealSqrtHom_apply (p : ℕ) (z : QuadraticAlgebra ℚ (p : ℚ) 0) :
    posRealSqrtHom p z = (z.re : ℝ) + (z.im : ℝ) * Real.sqrt (p : ℝ) := by
  simp [posRealSqrtHom_def, QuadraticAlgebra.lift_apply_apply, Algebra.smul_def]

/-- The class number `h_p` of the real quadratic field `ℚ(√p)`. -/
noncomputable def realQuadClassNumber (p : ℕ) [Fact p.Prime] : ℕ :=
  NumberField.classNumber (QuadraticAlgebra ℚ (p : ℚ) 0)

/-- Definitional unfolding of `realQuadClassNumber`. -/
theorem realQuadClassNumber_def (p : ℕ) [Fact p.Prime] :
    realQuadClassNumber p = NumberField.classNumber (QuadraticAlgebra ℚ (p : ℚ) 0) := by
  rfl

/-- The class number `h_p` of `ℚ(√p)` is strictly positive. -/
theorem realQuadClassNumber_pos (p : ℕ) [Fact p.Prime] : 0 < realQuadClassNumber p := by
  rw [realQuadClassNumber_def]
  exact NumberField.classNumber_pos (QuadraticAlgebra ℚ (p : ℚ) 0)

/-- The class number `h(-p)` of the imaginary quadratic field `ℚ(√(-p))`. -/
noncomputable def imagQuadClassNumber (p : ℕ) [Fact p.Prime] : ℕ :=
  NumberField.classNumber (QuadraticAlgebra ℚ (-(p : ℤ) : ℚ) 0)

/-- Definitional unfolding of `imagQuadClassNumber`. -/
theorem imagQuadClassNumber_def (p : ℕ) [Fact p.Prime] :
    imagQuadClassNumber p = NumberField.classNumber (QuadraticAlgebra ℚ (-(p : ℤ) : ℚ) 0) := by
  rfl

/-- The class number `h(-p)` of `ℚ(√(-p))` is strictly positive. -/
theorem imagQuadClassNumber_pos (p : ℕ) [Fact p.Prime] : 0 < imagQuadClassNumber p := by
  rw [imagQuadClassNumber_def]
  exact NumberField.classNumber_pos (QuadraticAlgebra ℚ (-(p : ℤ) : ℚ) 0)

/-! ### 2. Unique Fundamental Unit `ε_p > 1` of `ℚ(√p)` -/

/-- Predicate characterizing the fundamental unit `ε_p > 1` of `ℚ(√p)`: a unit of the ring of
integers generating all units modulo torsion whose image under `posRealSqrtHom p` exceeds `1`. -/
def IsRealQuadFundUnit (p : ℕ) [Fact p.Prime]
    (u : (𝓞 (QuadraticAlgebra ℚ (p : ℚ) 0))ˣ) : Prop :=
  Subgroup.closure {u} ⊔ NumberField.Units.torsion (QuadraticAlgebra ℚ (p : ℚ) 0) = ⊤ ∧
    1 < posRealSqrtHom p (u : QuadraticAlgebra ℚ (p : ℚ) 0)

/-- Definitional unfolding of `IsRealQuadFundUnit`. -/
theorem isRealQuadFundUnit_def (p : ℕ) [Fact p.Prime]
    (u : (𝓞 (QuadraticAlgebra ℚ (p : ℚ) 0))ˣ) :
    IsRealQuadFundUnit p u =
      (Subgroup.closure {u} ⊔ NumberField.Units.torsion (QuadraticAlgebra ℚ (p : ℚ) 0) = ⊤ ∧
        1 < posRealSqrtHom p (u : QuadraticAlgebra ℚ (p : ℚ) 0)) := by
  rfl

/-- Characterization of `IsRealQuadFundUnit`. -/
@[simp, grind =]
theorem isRealQuadFundUnit_iff {p : ℕ} [Fact p.Prime]
    {u : (𝓞 (QuadraticAlgebra ℚ (p : ℚ) 0))ˣ} :
    IsRealQuadFundUnit p u ↔
      Subgroup.closure {u} ⊔ NumberField.Units.torsion (QuadraticAlgebra ℚ (p : ℚ) 0) = ⊤ ∧
        1 < posRealSqrtHom p (u : QuadraticAlgebra ℚ (p : ℚ) 0) := by
  rfl

private noncomputable def posRealInfinitePlace (p : ℕ) [Fact p.Prime] :
    NumberField.InfinitePlace (QuadraticAlgebra ℚ (p : ℚ) 0) :=
  NumberField.InfinitePlace.mk (Complex.ofRealHom.comp (posRealSqrtHom p).toRingHom)

private lemma isReal_posRealInfinitePlace (p : ℕ) [Fact p.Prime] :
    (posRealInfinitePlace p).IsReal := by
  rw [posRealInfinitePlace, NumberField.InfinitePlace.isReal_mk_iff,
    NumberField.ComplexEmbedding.isReal_iff]
  ext x
  simp

private lemma posRealInfinitePlace_apply (p : ℕ) [Fact p.Prime]
    (z : QuadraticAlgebra ℚ (p : ℚ) 0) :
    posRealInfinitePlace p z = |posRealSqrtHom p z| := by
  rw [posRealInfinitePlace, NumberField.InfinitePlace.apply]
  change ‖(posRealSqrtHom p z : ℂ)‖ = |posRealSqrtHom p z|
  rw [Complex.norm_real, Real.norm_eq_abs]

private lemma rank_realQuad_eq_one (p : ℕ) [Fact p.Prime] :
    NumberField.Units.rank (QuadraticAlgebra ℚ (p : ℚ) 0) = 1 :=
  NumberField.Units.rank_eq_one_of_finrank_eq_two_of_isReal
    (QuadraticAlgebra.finrank_eq_two (p : ℚ) 0) (isReal_posRealInfinitePlace p)

private lemma neg_one_mem_torsion_realQuad (p : ℕ) [Fact p.Prime] :
    (-1 : (𝓞 (QuadraticAlgebra ℚ (p : ℚ) 0))ˣ) ∈
      NumberField.Units.torsion (QuadraticAlgebra ℚ (p : ℚ) 0) :=
  isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by decide, by norm_num⟩

/-- For every prime `p`, there exists a unique fundamental unit `ε_p > 1` of `ℚ(√p)`. -/
theorem existsUnique_isRealQuadFundUnit (p : ℕ) [Fact p.Prime] :
    ∃! u, IsRealQuadFundUnit p u := by
  set K := QuadraticAlgebra ℚ (p : ℚ) 0
  have hr : NumberField.Units.rank K = 1 := rank_realQuad_eq_one p
  have hw : (posRealInfinitePlace p).IsReal := isReal_posRealInfinitePlace p
  obtain ⟨g, hg⟩ := NumberField.Units.exists_closure_sup_torsion_eq_top_of_rank_eq_one hr
  have hg_ne_zero : posRealSqrtHom p (g : K) ≠ 0 :=
    (map_ne_zero_iff (posRealSqrtHom p) (posRealSqrtHom p).injective).mpr
      (NumberField.RingOfIntegers.coe_ne_zero_iff.mpr g.ne_zero)
  have hneg_sup : Subgroup.closure {-g} ⊔ NumberField.Units.torsion K = ⊤ := by
    rw [← hg]
    have hmem1 : (-g : (𝓞 K)ˣ) ∈ Subgroup.closure {g} ⊔ NumberField.Units.torsion K := by
      rw [show (-g : (𝓞 K)ˣ) = (-1) * g by simp]
      exact Subgroup.mul_mem _ (Subgroup.mem_sup_right (neg_one_mem_torsion_realQuad p))
        (Subgroup.mem_sup_left (Subgroup.subset_closure (Set.mem_singleton g)))
    have hmem2 : g ∈ Subgroup.closure {-g} ⊔ NumberField.Units.torsion K := by
      simpa using Subgroup.mul_mem _ (Subgroup.mem_sup_right (neg_one_mem_torsion_realQuad p))
        (Subgroup.mem_sup_left (Subgroup.subset_closure (Set.mem_singleton (-g))))
    refine le_antisymm ?_ ?_
    · exact sup_le ((Subgroup.closure_le _).mpr (Set.singleton_subset_iff.mpr hmem1))
        le_sup_right
    · exact sup_le ((Subgroup.closure_le _).mpr (Set.singleton_subset_iff.mpr hmem2))
        le_sup_right
  obtain ⟨g₁, hg₁_sup, hg₁_pos⟩ :
      ∃ g₁ : (𝓞 K)ˣ, Subgroup.closure {g₁} ⊔ NumberField.Units.torsion K = ⊤ ∧
        0 < posRealSqrtHom p (g₁ : K) := by
    rcases hg_ne_zero.lt_or_gt with hlt | hgt
    · refine ⟨-g, hneg_sup, ?_⟩
      have hcoe : ((-g : (𝓞 K)ˣ) : K) = -(g : K) := by simp
      rw [hcoe, map_neg]
      linarith
    · exact ⟨g, hg, hgt⟩
  have hg₁_ne_one : posRealSqrtHom p (g₁ : K) ≠ 1 := by
    intro h1
    have hg₁_eq : g₁ = 1 := by
      apply Units.ext
      apply NumberField.RingOfIntegers.coe_injective
      exact (posRealSqrtHom p).injective (by
        change posRealSqrtHom p (g₁ : K) = posRealSqrtHom p (1 : K)
        rw [h1, map_one])
    rw [hg₁_eq, Subgroup.closure_singleton_one, bot_sup_eq] at hg₁_sup
    exact NumberField.Units.fundSystem_notMem_torsion ⟨0, by omega⟩
      (hg₁_sup ▸ Subgroup.mem_top _)
  have hex : ∃ u : (𝓞 K)ˣ, IsRealQuadFundUnit p u := by
    rcases hg₁_ne_one.lt_or_gt with hlt | hgt
    · refine ⟨g₁⁻¹, ?_, ?_⟩
      · rwa [Subgroup.closure_singleton_inv]
      · have hcoe : ((g₁⁻¹ : (𝓞 K)ˣ) : K) = (g₁ : K)⁻¹ := by simp
        rw [hcoe, map_inv₀]
        exact (one_lt_inv₀ hg₁_pos).mpr hlt
    · exact ⟨g₁, hg₁_sup, hgt⟩
  obtain ⟨u, hu⟩ := hex
  refine ⟨u, hu, fun v hv ↦ ?_⟩
  have hlog : ∀ w : (𝓞 K)ˣ, IsRealQuadFundUnit p w →
      NumberField.Units.regulator K = Real.log (posRealSqrtHom p (w : K)) := by
    intro w hw'
    have hgt : 1 < posRealInfinitePlace p (w : K) := by
      rw [posRealInfinitePlace_apply, abs_of_pos (lt_trans zero_lt_one hw'.2)]
      exact hw'.2
    have hreg := TauCeti.NumberField.Units.regulator_eq_mult_log_of_rank_eq_one hr w hw'.1
      (posRealInfinitePlace p) hgt
    rw [hw.mult_eq_one, Nat.cast_one, one_mul, posRealInfinitePlace_apply,
      abs_of_pos (lt_trans zero_lt_one hw'.2)] at hreg
    exact hreg
  have heq_log : Real.log (posRealSqrtHom p (v : K)) = Real.log (posRealSqrtHom p (u : K)) :=
    (hlog v hv).symm.trans (hlog u hu)
  have heq_real : posRealSqrtHom p (v : K) = posRealSqrtHom p (u : K) :=
    Real.log_injOn_pos (lt_trans zero_lt_one hv.2) (lt_trans zero_lt_one hu.2) heq_log
  exact Units.ext (NumberField.RingOfIntegers.coe_injective ((posRealSqrtHom p).injective heq_real))

/-- The unique fundamental unit `ε_p > 1` of the real quadratic field `ℚ(√p)`. -/
noncomputable def realQuadFundUnit (p : ℕ) [Fact p.Prime] :
    (𝓞 (QuadraticAlgebra ℚ (p : ℚ) 0))ˣ :=
  Classical.choose (existsUnique_isRealQuadFundUnit p).exists

/-- Definitional unfolding of `realQuadFundUnit`. -/
theorem realQuadFundUnit_def (p : ℕ) [Fact p.Prime] :
    realQuadFundUnit p = Classical.choose (existsUnique_isRealQuadFundUnit p).exists := by
  rfl

/-- `realQuadFundUnit p` satisfies `IsRealQuadFundUnit p`. -/
theorem realQuadFundUnit_spec (p : ℕ) [Fact p.Prime] :
    IsRealQuadFundUnit p (realQuadFundUnit p) :=
  Classical.choose_spec (existsUnique_isRealQuadFundUnit p).exists

/-- Uniqueness of `realQuadFundUnit p`: any unit satisfying `IsRealQuadFundUnit p` equals
`realQuadFundUnit p`. -/
theorem realQuadFundUnit_unique {p : ℕ} [Fact p.Prime]
    {u : (𝓞 (QuadraticAlgebra ℚ (p : ℚ) 0))ˣ} (hu : IsRealQuadFundUnit p u) :
    u = realQuadFundUnit p :=
  (existsUnique_isRealQuadFundUnit p).unique hu (realQuadFundUnit_spec p)

/-- The canonical real image of `realQuadFundUnit p` is strictly greater than `1`. -/
theorem one_lt_posRealSqrtHom_realQuadFundUnit (p : ℕ) [Fact p.Prime] :
    1 < posRealSqrtHom p (realQuadFundUnit p : QuadraticAlgebra ℚ (p : ℚ) 0) :=
  (realQuadFundUnit_spec p).2

/-- `realQuadFundUnit p` generates the full unit group of `𝓞 ℚ(√p)` together with torsion. -/
theorem closure_realQuadFundUnit_sup_torsion_eq_top (p : ℕ) [Fact p.Prime] :
    Subgroup.closure {realQuadFundUnit p} ⊔
      NumberField.Units.torsion (QuadraticAlgebra ℚ (p : ℚ) 0) = ⊤ :=
  (realQuadFundUnit_spec p).1

private lemma LFunction_fundamentalDiscriminantChar_eq_quadraticChar
    {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {D : ℤ} [NeZero D.natAbs]
    (hD : D.IsFundamentalDiscr)
    (hDp : D = TauCeti.Multiquadratic.oddPrimeDiscriminant p) (s : ℂ) :
    DirichletCharacter.LFunction
        ((TauCeti.Multiquadratic.fundamentalDiscriminantChar D hD).ringHomComp
          (Int.castRingHom ℂ)) s =
      DirichletCharacter.LFunction
        ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)) s := by
  have hp_odd : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp2
  have hm : D.natAbs = p := by
    rw [hDp, TauCeti.Multiquadratic.oddPrimeDiscriminant_natAbs]
  have hval : ∀ n : ℤ,
      ((TauCeti.Multiquadratic.fundamentalDiscriminantChar D hD).ringHomComp
        (Int.castRingHom ℂ)) n = (legendreSym p n : ℂ) := by
    intro n
    subst hDp
    rw [MulChar.ringHomComp_apply, Int.coe_castRingHom,
      TauCeti.Multiquadratic.fundamentalDiscriminantChar_oddPrimeDiscriminant hp_odd n]
  have haux : ∀ (m : ℕ) [NeZero m] (_ : m = p) (χ : DirichletCharacter ℂ m),
      (∀ n : ℤ, χ n = (legendreSym p n : ℂ)) →
      χ.LFunction s =
        DirichletCharacter.LFunction
          ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)) s := by
    rintro m _ rfl χ hχ
    congr 1
    refine MulChar.ext' fun x ↦ ?_
    obtain ⟨n, rfl⟩ := ZMod.intCast_surjective x
    rw [hχ n, MulChar.ringHomComp_apply, Int.coe_castRingHom]
    rfl
  exact haux D.natAbs hm _ hval

private lemma squarefree_prime_int (p : ℕ) [Fact p.Prime] : Squarefree (p : ℤ) :=
  (Nat.prime_iff_prime_int.mp Fact.out).squarefree

private lemma realQuad_minpoly_and_adjoin (p : ℕ) [Fact p.Prime] :
    ∃ θ : 𝓞 (QuadraticAlgebra ℚ (p : ℚ) 0),
      minpoly ℤ θ = Polynomial.X ^ 2 - Polynomial.C (p : ℤ) ∧
        Algebra.adjoin ℚ {(θ : QuadraticAlgebra ℚ (p : ℚ) 0)} = ⊤ := by
  have aux : ∀ (q : ℚ) (_ : q = ((p : ℤ) : ℚ)) [Fact (¬ IsSquare q)],
      ∃ θ : 𝓞 (QuadraticAlgebra ℚ q 0),
        minpoly ℤ θ = Polynomial.X ^ 2 - Polynomial.C (p : ℤ) ∧
          Algebra.adjoin ℚ {(θ : QuadraticAlgebra ℚ q 0)} = ⊤ := by
    rintro q rfl _
    exact ⟨_, QuadraticAlgebra.minpoly_integralSqrt_omega,
      QuadraticAlgebra.adjoin_integralSqrt_omega⟩
  exact aux (p : ℚ) (Int.cast_natCast p).symm

private lemma realQuad_discr_eq (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) :
    NumberField.discr (QuadraticAlgebra ℚ (p : ℚ) 0) = (p : ℤ) := by
  have aux : ∀ (q : ℚ) (_ : q = ((p : ℤ) : ℚ)) [Fact (¬ IsSquare q)],
      NumberField.discr (QuadraticAlgebra ℚ q 0) = (p : ℤ) := by
    rintro q rfl _
    exact QuadraticAlgebra.discr_eq_of_mod_four_eq_one (squarefree_prime_int p) (by omega)
  exact aux (p : ℚ) (Int.cast_natCast p).symm

/-- **Dirichlet's analytic class number formula for `ℚ(√p)` with `p ≡ 1 (mod 4)`**:
`2 h_p log ε_p = √p L(1, (· / p))`. -/
theorem two_mul_realQuadClassNumber_mul_log_fundUnit {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1) :
    2 * (realQuadClassNumber p : ℂ) *
        (Real.log (posRealSqrtHom p
          (realQuadFundUnit p : QuadraticAlgebra ℚ (p : ℚ) 0)) : ℂ) =
      (Real.sqrt (p : ℝ) : ℂ) *
        DirichletCharacter.LFunction
          ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)) 1 := by
  let K := QuadraticAlgebra ℚ (p : ℚ) 0
  have hK : Module.finrank ℚ K = 2 := QuadraticAlgebra.finrank_eq_two (p : ℚ) 0
  have hdisc : NumberField.discr K = (p : ℤ) := realQuad_discr_eq p hp
  have hp_pos : (0 : ℤ) < (p : ℤ) := Int.natCast_pos.mpr (Fact.out : p.Prime).pos
  have hdisc_pos : 0 < NumberField.discr K := hdisc.symm ▸ hp_pos
  have hgt : 1 < posRealInfinitePlace p (realQuadFundUnit p : K) := by
    rw [posRealInfinitePlace_apply,
      abs_of_pos (lt_trans zero_lt_one (one_lt_posRealSqrtHom_realQuadFundUnit p))]
    exact one_lt_posRealSqrtHom_realQuadFundUnit p
  have hreg : NumberField.Units.regulator K =
      Real.log (posRealSqrtHom p (realQuadFundUnit p : K)) := by
    have hr := TauCeti.NumberField.Units.regulator_eq_mult_log_of_rank_eq_one
      (rank_realQuad_eq_one p) (realQuadFundUnit p)
      (closure_realQuadFundUnit_sup_torsion_eq_top p) (posRealInfinitePlace p) hgt
    rw [(isReal_posRealInfinitePlace p).mult_eq_one, Nat.cast_one, one_mul,
      posRealInfinitePlace_apply,
      abs_of_pos (lt_trans zero_lt_one (one_lt_posRealSqrtHom_realQuadFundUnit p))] at hr
    exact hr
  have hformula := TauCeti.NumberField.real_quadratic_classNumber_formula hK hdisc_pos
  have hp2 : p ≠ 2 := by omega
  have hDp : NumberField.discr K = TauCeti.Multiquadratic.oddPrimeDiscriminant p := by
    rw [hdisc, TauCeti.Multiquadratic.oddPrimeDiscriminant_of_mod_four_eq_one hp]
  have hfd : (NumberField.discr K).IsFundamentalDiscr :=
    TauCeti.Multiquadratic.isFundamentalDiscr_discr hK
  have : NeZero (NumberField.discr K).natAbs := hfd.neZero_natAbs
  rw [realQuadClassNumber_def, ← hreg]
  change 2 * (NumberField.classNumber K : ℂ) * (NumberField.Units.regulator K : ℂ) = _
  rw [hformula, LFunction_fundamentalDiscriminantChar_eq_quadraticChar hp2 hfd hDp 1,
    hdisc, Int.cast_natCast]

/-! ### 3. Parameters `a_p, b_p, a_p', b_p'` and `p ≡ 1 (mod 4)` Arithmetic -/

/-- The rational coordinate `a_p ∈ ℚ` in `ε_p^{h_p} = a_p + b_p √p`. -/
noncomputable def realQuadAP (p : ℕ) [Fact p.Prime] : ℚ :=
  (((realQuadFundUnit p ^ realQuadClassNumber p :
    (𝓞 (QuadraticAlgebra ℚ (p : ℚ) 0))ˣ) : 𝓞 (QuadraticAlgebra ℚ (p : ℚ) 0)) :
      QuadraticAlgebra ℚ (p : ℚ) 0).re

/-- Definitional unfolding of `realQuadAP`. -/
theorem realQuadAP_def (p : ℕ) [Fact p.Prime] :
    realQuadAP p =
      (((realQuadFundUnit p ^ realQuadClassNumber p :
        (𝓞 (QuadraticAlgebra ℚ (p : ℚ) 0))ˣ) : 𝓞 (QuadraticAlgebra ℚ (p : ℚ) 0)) :
          QuadraticAlgebra ℚ (p : ℚ) 0).re := by
  rfl

/-- The `√p`-coordinate `b_p ∈ ℚ` in `ε_p^{h_p} = a_p + b_p √p`. -/
noncomputable def realQuadBP (p : ℕ) [Fact p.Prime] : ℚ :=
  (((realQuadFundUnit p ^ realQuadClassNumber p :
    (𝓞 (QuadraticAlgebra ℚ (p : ℚ) 0))ˣ) : 𝓞 (QuadraticAlgebra ℚ (p : ℚ) 0)) :
      QuadraticAlgebra ℚ (p : ℚ) 0).im

/-- Definitional unfolding of `realQuadBP`. -/
theorem realQuadBP_def (p : ℕ) [Fact p.Prime] :
    realQuadBP p =
      (((realQuadFundUnit p ^ realQuadClassNumber p :
        (𝓞 (QuadraticAlgebra ℚ (p : ℚ) 0))ˣ) : 𝓞 (QuadraticAlgebra ℚ (p : ℚ) 0)) :
          QuadraticAlgebra ℚ (p : ℚ) 0).im := by
  rfl

/-- Real evaluation of `ε_p^{h_p}` in terms of `realQuadAP p` and `realQuadBP p`. -/
theorem posRealSqrtHom_realQuadFundUnit_pow_classNumber (p : ℕ) [Fact p.Prime] :
    posRealSqrtHom p (realQuadFundUnit p : QuadraticAlgebra ℚ (p : ℚ) 0) ^
        realQuadClassNumber p =
      (realQuadAP p : ℝ) + (realQuadBP p : ℝ) * Real.sqrt (p : ℝ) := by
  rw [← map_pow]
  have hcoe : (realQuadFundUnit p : QuadraticAlgebra ℚ (p : ℚ) 0) ^ realQuadClassNumber p =
      (((realQuadFundUnit p ^ realQuadClassNumber p :
        (𝓞 (QuadraticAlgebra ℚ (p : ℚ) 0))ˣ) : 𝓞 (QuadraticAlgebra ℚ (p : ℚ) 0)) :
          QuadraticAlgebra ℚ (p : ℚ) 0) := by
    simp
  rw [hcoe, posRealSqrtHom_apply, realQuadAP_def, realQuadBP_def]

/-- The rational coordinate `a_p' ∈ ℚ` in `ε_p^{(2 - (2/p)) h_p} = a_p' + b_p' √p`. -/
noncomputable def realQuadAPrime (p : ℕ) [Fact p.Prime] : ℚ :=
  (((realQuadFundUnit p ^ ((2 - legendreSym p 2).toNat * realQuadClassNumber p) :
    (𝓞 (QuadraticAlgebra ℚ (p : ℚ) 0))ˣ) : 𝓞 (QuadraticAlgebra ℚ (p : ℚ) 0)) :
      QuadraticAlgebra ℚ (p : ℚ) 0).re

/-- Definitional unfolding of `realQuadAPrime`. -/
theorem realQuadAPrime_def (p : ℕ) [Fact p.Prime] :
    realQuadAPrime p =
      (((realQuadFundUnit p ^ ((2 - legendreSym p 2).toNat * realQuadClassNumber p) :
        (𝓞 (QuadraticAlgebra ℚ (p : ℚ) 0))ˣ) : 𝓞 (QuadraticAlgebra ℚ (p : ℚ) 0)) :
          QuadraticAlgebra ℚ (p : ℚ) 0).re := by
  rfl

/-- The `√p`-coordinate `b_p' ∈ ℚ` in `ε_p^{(2 - (2/p)) h_p} = a_p' + b_p' √p`. -/
noncomputable def realQuadBPrime (p : ℕ) [Fact p.Prime] : ℚ :=
  (((realQuadFundUnit p ^ ((2 - legendreSym p 2).toNat * realQuadClassNumber p) :
    (𝓞 (QuadraticAlgebra ℚ (p : ℚ) 0))ˣ) : 𝓞 (QuadraticAlgebra ℚ (p : ℚ) 0)) :
      QuadraticAlgebra ℚ (p : ℚ) 0).im

/-- Definitional unfolding of `realQuadBPrime`. -/
theorem realQuadBPrime_def (p : ℕ) [Fact p.Prime] :
    realQuadBPrime p =
      (((realQuadFundUnit p ^ ((2 - legendreSym p 2).toNat * realQuadClassNumber p) :
        (𝓞 (QuadraticAlgebra ℚ (p : ℚ) 0))ˣ) : 𝓞 (QuadraticAlgebra ℚ (p : ℚ) 0)) :
          QuadraticAlgebra ℚ (p : ℚ) 0).im := by
  rfl

/-- Real evaluation of `ε_p^{(2 - (2/p)) h_p}` in terms of `realQuadAPrime p` and
`realQuadBPrime p`. -/
theorem posRealSqrtHom_realQuadFundUnit_pow_prime (p : ℕ) [Fact p.Prime] :
    posRealSqrtHom p (realQuadFundUnit p : QuadraticAlgebra ℚ (p : ℚ) 0) ^
        ((2 - legendreSym p 2).toNat * realQuadClassNumber p) =
      (realQuadAPrime p : ℝ) + (realQuadBPrime p : ℝ) * Real.sqrt (p : ℝ) := by
  rw [← map_pow]
  have hcoe : (realQuadFundUnit p : QuadraticAlgebra ℚ (p : ℚ) 0) ^
      ((2 - legendreSym p 2).toNat * realQuadClassNumber p) =
      (((realQuadFundUnit p ^ ((2 - legendreSym p 2).toNat * realQuadClassNumber p) :
        (𝓞 (QuadraticAlgebra ℚ (p : ℚ) 0))ˣ) : 𝓞 (QuadraticAlgebra ℚ (p : ℚ) 0)) :
          QuadraticAlgebra ℚ (p : ℚ) 0) := by
    simp
  rw [hcoe, posRealSqrtHom_apply, realQuadAPrime_def, realQuadBPrime_def]

private lemma odd_natCard_of_twoRank_eq_zero {G : Type*} [CommGroup G] [Finite G]
    (h : TauCeti.twoRank G = 0) : Odd (Nat.card G) := by
  by_contra hnot
  have heven : Even (Nat.card G) := Nat.not_odd_iff_even.mp hnot
  have hdvd : 2 ∣ Nat.card G := even_iff_two_dvd.mp heven
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' 2 hdvd
  have hg2 : g ^ 2 = 1 := hg ▸ pow_orderOf_eq_one g
  have hg_ne : g ≠ 1 := by
    intro h1
    rw [h1, orderOf_one] at hg
    omega
  have hcard1 : Nat.card {x : G // x ^ 2 = 1} = 1 := by
    rw [← TauCeti.card_elementaryTwoQuotient_eq_card_twoTorsion,
      TauCeti.card_elementaryTwoQuotient_eq_two_pow_twoRank, h, pow_zero]
  have hle2 : 2 ≤ Nat.card {x : G // x ^ 2 = 1} := by
    let f : Fin 2 → {x : G // x ^ 2 = 1} := fun i ↦ if i = 0 then ⟨1, one_pow 2⟩ else ⟨g, hg2⟩
    have hf : Function.Injective f := by
      intro i j hij
      fin_cases i <;> fin_cases j
      · rfl
      · exact absurd (congrArg Subtype.val hij).symm hg_ne
      · exact absurd (congrArg Subtype.val hij) hg_ne
      · rfl
    simpa using Nat.card_le_card_of_injective f hf
  omega

/-- For any prime `p ≡ 1 (mod 4)`, the class number `h_p` of `ℚ(√p)` is odd and the fundamental
unit `ε_p` has norm `-1` over `ℚ`. -/
theorem odd_realQuadClassNumber_and_norm_fundUnit_eq_neg_one {p : ℕ} [Fact p.Prime]
    (hp : p % 4 = 1) :
    Odd (realQuadClassNumber p) ∧
      Algebra.norm ℚ
        ((realQuadFundUnit p : 𝓞 (QuadraticAlgebra ℚ (p : ℚ) 0)) :
          QuadraticAlgebra ℚ (p : ℚ) 0) = -1 := by
  let K := QuadraticAlgebra ℚ (p : ℚ) 0
  obtain ⟨θ, hmin, hgen⟩ := realQuad_minpoly_and_adjoin p
  have hp_odd : Odd p := Nat.odd_iff.mpr (Nat.odd_of_mod_four_eq_one hp)
  have hsf : Squarefree (p : ℤ) := squarefree_prime_int p
  have hd4 : (p : ℤ) % 4 = 1 := by omega
  have hP : TauCeti.Multiquadratic.IsPrimeDiscriminant (p : ℤ) := by
    have h := TauCeti.Multiquadratic.isPrimeDiscriminant_oddPrimeDiscriminant Fact.out hp_odd
    rwa [TauCeti.Multiquadratic.oddPrimeDiscriminant_of_mod_four_eq_one hp] at h
  have hram : (NumberField.ramifiedPrimes K).ncard = 1 := by
    have h := TauCeti.Multiquadratic.ncard_ramifiedPrimes_eq_card (s := {(p : ℤ)}) hmin hgen hsf
      (by simpa using hP)
      (by simp [TauCeti.Multiquadratic.fundamentalDiscriminant_of_mod_four_eq_one hd4])
    simpa using h
  have htr : TauCeti.twoRank (NumberField.NarrowClassGroup K) = 0 := by
    have h := TauCeti.Multiquadratic.narrowTwoRank_eq_ncard_ramifiedPrimes_sub_one hmin hgen hsf
    rw [hram, NumberField.NarrowClassGroup.twoRank_def, ← TauCeti.twoRank_def] at h
    simpa using h
  have hodd_narrow : Odd (Nat.card (NumberField.NarrowClassGroup K)) :=
    odd_natCard_of_twoRank_eq_zero htr
  have hp_pos : (0 : ℤ) < (p : ℤ) := Int.natCast_pos.mpr (Fact.out : p.Prime).pos
  have hex_neg : ∃ u : (𝓞 K)ˣ, Algebra.norm ℚ ((u : 𝓞 K) : K) = -1 := by
    by_contra! hall
    have h2 : Nat.card (NumberField.NarrowClassGroup K) =
        2 * Nat.card (ClassGroup (𝓞 K)) :=
      TauCeti.NumberField.NarrowClassGroup.card_eq_two_mul_card_classGroup_of_forall_norm_ne_neg_one
        hmin hgen hp_pos hall
    obtain ⟨k, hk⟩ := hodd_narrow
    omega
  have hcard_eq : Nat.card (NumberField.NarrowClassGroup K) = Nat.card (ClassGroup (𝓞 K)) :=
    (NumberField.NarrowClassGroup.card_eq_card_classGroup_iff_exists_norm_eq_neg_one
      hmin hgen hp_pos).mpr hex_neg
  have hodd_h : Odd (realQuadClassNumber p) := by
    rw [realQuadClassNumber_def]
    change Odd (Fintype.card (ClassGroup (𝓞 K)))
    rw [← Nat.card_eq_fintype_card, ← hcard_eq]
    exact hodd_narrow
  refine ⟨hodd_h, ?_⟩
  let N1 : Subgroup (𝓞 K)ˣ :=
    { carrier := {v : (𝓞 K)ˣ | Algebra.norm ℚ ((v : 𝓞 K) : K) = 1}
      one_mem' := by simp
      mul_mem' := fun {a b} ha hb ↦ by
        change Algebra.norm ℚ (((a * b : (𝓞 K)ˣ) : 𝓞 K) : K) = 1
        have ha' : Algebra.norm ℚ ((a : 𝓞 K) : K) = 1 := ha
        have hb' : Algebra.norm ℚ ((b : 𝓞 K) : K) = 1 := hb
        rw [Units.val_mul, NumberField.RingOfIntegers.coe_eq_algebraMap, map_mul,
          ← NumberField.RingOfIntegers.coe_eq_algebraMap,
          ← NumberField.RingOfIntegers.coe_eq_algebraMap, map_mul, ha', hb', mul_one]
      inv_mem' := fun {a} ha ↦ by
        change Algebra.norm ℚ (((a⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) = 1
        have ha' : Algebra.norm ℚ ((a : 𝓞 K) : K) = 1 := ha
        have hmul : Algebra.norm ℚ (((a⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) *
            Algebra.norm ℚ ((a : 𝓞 K) : K) = 1 := by
          rw [← map_mul, NumberField.RingOfIntegers.coe_eq_algebraMap,
            NumberField.RingOfIntegers.coe_eq_algebraMap, ← map_mul, ← Units.val_mul,
            inv_mul_cancel]
          simp
        rw [ha', mul_one] at hmul
        exact hmul }
  rcases Int.isUnit_iff.mp
      ((realQuadFundUnit p).isUnit.map (Algebra.norm ℤ : 𝓞 K →* ℤ)) with h1 | hneg1
  · exfalso
    have hε_mem : realQuadFundUnit p ∈ N1 := by
      change Algebra.norm ℚ ((realQuadFundUnit p : 𝓞 K) : K) = 1
      rw [← Algebra.coe_norm_int, h1, Int.cast_one]
    have htor_le : NumberField.Units.torsion K ≤ N1 := by
      intro x hx
      rcases TauCeti.NumberField.Units.torsion_eq_one_or_neg_one_of_isReal
          (isReal_posRealInfinitePlace p) ⟨x, hx⟩ with hx1 | hx1
      · change x = 1 at hx1
        rw [hx1]
        exact N1.one_mem
      · change x = -1 at hx1
        rw [hx1]
        change Algebra.norm ℚ (((-1 : (𝓞 K)ˣ) : 𝓞 K) : K) = 1
        have hcoe : (((-1 : (𝓞 K)ˣ) : 𝓞 K) : K) = algebraMap ℚ K (-1) := by simp
        rw [hcoe, Algebra.norm_algebraMap, QuadraticAlgebra.finrank_eq_two]
        norm_num
    have htop : (⊤ : Subgroup (𝓞 K)ˣ) ≤ N1 := by
      rw [← closure_realQuadFundUnit_sup_torsion_eq_top p]
      exact sup_le ((Subgroup.closure_le _).mpr (Set.singleton_subset_iff.mpr hε_mem)) htor_le
    obtain ⟨u, hu⟩ := hex_neg
    have hu1 : Algebra.norm ℚ ((u : 𝓞 K) : K) = 1 := htop (Subgroup.mem_top u)
    linarith
  · rw [← Algebra.coe_norm_int, hneg1, Int.cast_neg, Int.cast_one]

private lemma two_ne_zero_zmod {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    ((2 : ℤ) : ZMod p) ≠ 0 := by
  rw [show ((2 : ℤ) : ZMod p) = (2 : ℕ) by norm_cast, Ne, ZMod.natCast_eq_zero_iff]
  exact fun hdvd ↦ hp2 (((Nat.dvd_prime Nat.prime_two).mp hdvd).resolve_left
    (Fact.out : p.Prime).ne_one)

private lemma odd_two_sub_legendreSym_two_toNat {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    Odd (2 - legendreSym p 2).toNat := by
  rcases legendreSym.eq_one_or_neg_one p (two_ne_zero_zmod hp2) with h1 | h1
  · rw [h1]; decide
  · rw [h1]; decide

/-- For any prime `p ≡ 1 (mod 4)`, `(a_p', b_p')` satisfies the negative Pell equation
`p * (b_p')^2 - (a_p')^2 = 1`. -/
theorem realQuadAPrime_sq_sub_mul_bPrime_sq {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1) :
    (p : ℚ) * realQuadBPrime p ^ 2 - realQuadAPrime p ^ 2 = 1 := by
  let K := QuadraticAlgebra ℚ (p : ℚ) 0
  obtain ⟨hodd_h, hnorm_ε⟩ := odd_realQuadClassNumber_and_norm_fundUnit_eq_neg_one hp
  set m := (2 - legendreSym p 2).toNat * realQuadClassNumber p
  have hodd_m : Odd m := (odd_two_sub_legendreSym_two_toNat (by omega)).mul hodd_h
  set z : K :=
    (((realQuadFundUnit p ^ m : (𝓞 K)ˣ) : 𝓞 K) : K)
  have hz_pow : z = ((realQuadFundUnit p : 𝓞 K) : K) ^ m := by simp [z]
  have hnorm_z : Algebra.norm ℚ z = -1 := by
    rw [hz_pow, map_pow, hnorm_ε, hodd_m.neg_one_pow]
  rw [Algebra.norm_quadraticAlgebra_apply, QuadraticAlgebra.norm_def] at hnorm_z
  rw [realQuadAPrime_def, realQuadBPrime_def]
  change (p : ℚ) * z.im ^ 2 - z.re ^ 2 = 1
  linear_combination -hnorm_z

/-- For any prime `p ≡ 1 (mod 4)`, `0 < realQuadAPrime p`. -/
theorem realQuadAPrime_pos {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1) :
    0 < realQuadAPrime p := by
  have hpell := realQuadAPrime_sq_sub_mul_bPrime_sq hp
  have hpell_r : (p : ℝ) * (realQuadBPrime p : ℝ) ^ 2 - (realQuadAPrime p : ℝ) ^ 2 = 1 := by
    exact_mod_cast hpell
  have hm_pos : 0 < (2 - legendreSym p 2).toNat * realQuadClassNumber p := by
    obtain ⟨k, hk⟩ := odd_two_sub_legendreSym_two_toNat (p := p) (by omega)
    exact Nat.mul_pos (by omega) (realQuadClassNumber_pos p)
  have hgt : 1 < (realQuadAPrime p : ℝ) + (realQuadBPrime p : ℝ) * Real.sqrt (p : ℝ) := by
    rw [← posRealSqrtHom_realQuadFundUnit_pow_prime p]
    exact one_lt_pow₀ (one_lt_posRealSqrtHom_realQuadFundUnit p) hm_pos.ne'
  have hprod : ((realQuadAPrime p : ℝ) + (realQuadBPrime p : ℝ) * Real.sqrt (p : ℝ)) *
      ((realQuadBPrime p : ℝ) * Real.sqrt (p : ℝ) - (realQuadAPrime p : ℝ)) = 1 := by
    have hsq : Real.sqrt (p : ℝ) ^ 2 = (p : ℝ) := Real.sq_sqrt (Nat.cast_nonneg p)
    linear_combination hpell_r + (realQuadBPrime p : ℝ) ^ 2 * hsq
  have hconj_lt : (realQuadBPrime p : ℝ) * Real.sqrt (p : ℝ) - (realQuadAPrime p : ℝ) < 1 := by
    have heq : (realQuadBPrime p : ℝ) * Real.sqrt (p : ℝ) - (realQuadAPrime p : ℝ) =
        ((realQuadAPrime p : ℝ) + (realQuadBPrime p : ℝ) * Real.sqrt (p : ℝ))⁻¹ :=
      eq_inv_of_mul_eq_one_right hprod
    rw [heq]
    exact inv_lt_one_of_one_lt₀ hgt
  have ha_r : (0 : ℝ) < (realQuadAPrime p : ℝ) := by linarith
  exact_mod_cast ha_r

/-- For any prime `p ≡ 1 (mod 4)`, `0 < realQuadBPrime p`. -/
theorem realQuadBPrime_pos {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1) :
    0 < realQuadBPrime p := by
  have hpell := realQuadAPrime_sq_sub_mul_bPrime_sq hp
  have hpell_r : (p : ℝ) * (realQuadBPrime p : ℝ) ^ 2 - (realQuadAPrime p : ℝ) ^ 2 = 1 := by
    exact_mod_cast hpell
  have hm_pos : 0 < (2 - legendreSym p 2).toNat * realQuadClassNumber p := by
    obtain ⟨k, hk⟩ := odd_two_sub_legendreSym_two_toNat (p := p) (by omega)
    exact Nat.mul_pos (by omega) (realQuadClassNumber_pos p)
  have hgt : 1 < (realQuadAPrime p : ℝ) + (realQuadBPrime p : ℝ) * Real.sqrt (p : ℝ) := by
    rw [← posRealSqrtHom_realQuadFundUnit_pow_prime p]
    exact one_lt_pow₀ (one_lt_posRealSqrtHom_realQuadFundUnit p) hm_pos.ne'
  have hprod : ((realQuadAPrime p : ℝ) + (realQuadBPrime p : ℝ) * Real.sqrt (p : ℝ)) *
      ((realQuadBPrime p : ℝ) * Real.sqrt (p : ℝ) - (realQuadAPrime p : ℝ)) = 1 := by
    have hsq : Real.sqrt (p : ℝ) ^ 2 = (p : ℝ) := Real.sq_sqrt (Nat.cast_nonneg p)
    linear_combination hpell_r + (realQuadBPrime p : ℝ) ^ 2 * hsq
  have hconj_pos : 0 < (realQuadBPrime p : ℝ) * Real.sqrt (p : ℝ) - (realQuadAPrime p : ℝ) := by
    have heq : (realQuadBPrime p : ℝ) * Real.sqrt (p : ℝ) - (realQuadAPrime p : ℝ) =
        ((realQuadAPrime p : ℝ) + (realQuadBPrime p : ℝ) * Real.sqrt (p : ℝ))⁻¹ :=
      eq_inv_of_mul_eq_one_right hprod
    rw [heq]
    exact inv_pos.mpr (lt_trans zero_lt_one hgt)
  have hb_mul : 0 < (realQuadBPrime p : ℝ) * Real.sqrt (p : ℝ) := by linarith
  have hb_r : (0 : ℝ) < (realQuadBPrime p : ℝ) :=
    pos_of_mul_pos_left hb_mul (Real.sqrt_nonneg _)
  exact_mod_cast hb_r

/-- The integer `a_p' ∈ ℤ` (defined as the numerator of `realQuadAPrime p`, which equals
`realQuadAPrime p` when `p ≡ 1 (mod 4)`). -/
noncomputable def realQuadAPrimeInt (p : ℕ) [Fact p.Prime] : ℤ :=
  (realQuadAPrime p).num

/-- Definitional unfolding of `realQuadAPrimeInt`. -/
theorem realQuadAPrimeInt_def (p : ℕ) [Fact p.Prime] :
    realQuadAPrimeInt p = (realQuadAPrime p).num := by
  rfl

/-- The integer `b_p' ∈ ℤ` (defined as the numerator of `realQuadBPrime p`, which equals
`realQuadBPrime p` when `p ≡ 1 (mod 4)`). -/
noncomputable def realQuadBPrimeInt (p : ℕ) [Fact p.Prime] : ℤ :=
  (realQuadBPrime p).num

/-- Definitional unfolding of `realQuadBPrimeInt`. -/
theorem realQuadBPrimeInt_def (p : ℕ) [Fact p.Prime] :
    realQuadBPrimeInt p = (realQuadBPrime p).num := by
  rfl

private lemma exists_int_realQuadPrime_coords {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1) :
    (∃ A : ℤ, realQuadAPrime p = (A : ℚ)) ∧ ∃ B : ℤ, realQuadBPrime p = (B : ℚ) := by
  let K := QuadraticAlgebra ℚ (p : ℚ) 0
  set h := realQuadClassNumber p
  set u : (𝓞 K)ˣ := realQuadFundUnit p ^ h
  set x : K := ((u : 𝓞 K) : K)
  have hsf : Squarefree (p : ℤ) := squarefree_prime_int p
  have hd4 : (p : ℤ) % 4 = 1 := by omega
  obtain ⟨⟨m, hm⟩, ⟨v, hv⟩⟩ :=
    (QuadraticAlgebra.isIntegral_iff_of_mod_four_eq_one hsf hd4 x).mp
      (NumberField.RingOfIntegers.isIntegral_coe (u : 𝓞 K))
  set t : ℤ := 2 * m + v
  have hx_re : x.re = (t : ℚ) / 2 := by
    have : 2 * x.re = (t : ℚ) := by push_cast [t]; linarith
    linarith
  have hx_im : x.im = (v : ℚ) / 2 := by linarith
  obtain ⟨hodd_h, hnorm_ε⟩ := odd_realQuadClassNumber_and_norm_fundUnit_eq_neg_one hp
  have hx_pow : x = ((realQuadFundUnit p : 𝓞 K) : K) ^ h := by
    change (((realQuadFundUnit p ^ h : (𝓞 K)ˣ) : 𝓞 K) : K) = _
    simp
  have hnorm_x : Algebra.norm ℚ x = -1 := by
    rw [hx_pow, map_pow, hnorm_ε, hodd_h.neg_one_pow]
  rw [Algebra.norm_quadraticAlgebra_apply, QuadraticAlgebra.norm_def, hx_re, hx_im] at hnorm_x
  have hpell4 : t ^ 2 - (p : ℤ) * v ^ 2 = -4 := by
    have hq : (t : ℚ) ^ 2 - (p : ℚ) * (v : ℚ) ^ 2 = -4 := by linear_combination 4 * hnorm_x
    exact_mod_cast hq
  have hp2 : p ≠ 2 := by omega
  have hleg2 : legendreSym p 2 = if p % 8 = 1 then 1 else -1 := by
    rw [legendreSym.at_two hp2, ZMod.χ₈_nat_eq_if_mod_eight]
    split_ifs <;> omega
  set z : K :=
    (((realQuadFundUnit p ^ ((2 - legendreSym p 2).toNat * h) : (𝓞 K)ˣ) : 𝓞 K) : K)
  have hz_pow : z = x ^ (2 - legendreSym p 2).toNat := by
    have h1 : z = ((realQuadFundUnit p : 𝓞 K) : K) ^ ((2 - legendreSym p 2).toNat * h) := by
      change (((realQuadFundUnit p ^ ((2 - legendreSym p 2).toNat * h) : (𝓞 K)ˣ) : 𝓞 K) : K) = _
      simp
    rw [h1, hx_pow, mul_comm, pow_mul]
  rcases (by omega : p % 8 = 1 ∨ p % 8 = 5) with hp8 | hp8
  · have hk : (2 - legendreSym p 2).toNat = 1 := by simp [hleg2, hp8]
    rw [hk, pow_one] at hz_pow
    have hmod_check : ∀ a b : ZMod 8, a ^ 2 + 4 = b ^ 2 →
        ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2) a = 0 ∧
          ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2) b = 0 := by decide
    have hz8 : (t : ZMod 8) ^ 2 + 4 = (v : ZMod 8) ^ 2 := by
      have hp8z : (p : ZMod 8) = 1 := by
        rw [← ZMod.natCast_mod p 8, hp8]
        rfl
      have hcast := congrArg (fun n : ℤ ↦ (n : ZMod 8)) hpell4
      push_cast at hcast
      rw [hp8z, one_mul] at hcast
      linear_combination hcast
    obtain ⟨ha2, hb2⟩ := hmod_check (t : ZMod 8) (v : ZMod 8) hz8
    rw [map_intCast] at ha2 hb2
    have ht_even : (2 : ℤ) ∣ t := (ZMod.intCast_zmod_eq_zero_iff_dvd t 2).mp ha2
    have hv_even : (2 : ℤ) ∣ v := (ZMod.intCast_zmod_eq_zero_iff_dvd v 2).mp hb2
    obtain ⟨A, htA⟩ := ht_even
    obtain ⟨B, hvB⟩ := hv_even
    refine ⟨⟨A, ?_⟩, ⟨B, ?_⟩⟩
    · rw [realQuadAPrime_def]
      change z.re = (A : ℚ)
      rw [hz_pow, hx_re, htA]
      push_cast
      ring
    · rw [realQuadBPrime_def]
      change z.im = (B : ℚ)
      rw [hz_pow, hx_im, hvB]
      push_cast
      ring
  · have hk : (2 - legendreSym p 2).toNat = 3 := by
      have h5 : p % 8 ≠ 1 := by omega
      simp [hleg2, h5]
    rw [hk] at hz_pow
    have hx_mk : x = (⟨(t : ℚ) / 2, (v : ℚ) / 2⟩ : QuadraticAlgebra ℚ (p : ℚ) 0) :=
      QuadraticAlgebra.ext hx_re hx_im
    have hx2 : x * x =
        (⟨((t : ℚ) ^ 2 + (p : ℚ) * (v : ℚ) ^ 2) / 4, ((t : ℚ) * (v : ℚ)) / 2⟩ :
          QuadraticAlgebra ℚ (p : ℚ) 0) := by
      rw [hx_mk]
      apply QuadraticAlgebra.ext
      · rw [QuadraticAlgebra.re_mul]; dsimp only; ring
      · rw [QuadraticAlgebra.im_mul]; dsimp only; ring
    have hx3 : x ^ 3 =
        (⟨((t ^ 3 + 3 * (p : ℤ) * t * v ^ 2 : ℤ) : ℚ) / 8,
          ((3 * t ^ 2 * v + (p : ℤ) * v ^ 3 : ℤ) : ℚ) / 8⟩ :
            QuadraticAlgebra ℚ (p : ℚ) 0) := by
      rw [show x ^ 3 = (x * x) * x by ring, hx2, hx_mk]
      apply QuadraticAlgebra.ext
      · rw [QuadraticAlgebra.re_mul]; dsimp only; push_cast; ring
      · rw [QuadraticAlgebra.im_mul]; dsimp only; push_cast; ring
    have hz_re : z.re = ((t ^ 3 + 3 * (p : ℤ) * t * v ^ 2 : ℤ) : ℚ) / 8 := by
      rw [hz_pow, hx3]
    have hz_im : z.im = ((3 * t ^ 2 * v + (p : ℤ) * v ^ 3 : ℤ) : ℚ) / 8 := by
      rw [hz_pow, hx3]
    have hmod_check : ∀ a b : ZMod 8,
        ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2) a =
          ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2) b →
        a ^ 3 + 3 * 5 * a * b ^ 2 = 0 ∧ 3 * a ^ 2 * b + 5 * b ^ 3 = 0 := by decide
    have hpar : ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2) (t : ZMod 8) =
        ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2) (v : ZMod 8) := by
      rw [map_intCast, map_intCast]
      have htv : (t : ZMod 2) ^ 2 = (v : ZMod 2) ^ 2 := by
        have hp2z : (p : ZMod 2) = 1 := by
          rw [← ZMod.natCast_mod p 2, show p % 2 = 1 by omega]
          rfl
        have hcast := congrArg (fun n : ℤ ↦ (n : ZMod 2)) hpell4
        push_cast at hcast
        rw [hp2z, one_mul] at hcast
        have h4 : (4 : ZMod 2) = 0 := by decide
        rw [h4, neg_zero] at hcast
        exact sub_eq_zero.mp hcast
      have hsq2 : ∀ a b : ZMod 2, a ^ 2 = b ^ 2 → a = b := by decide
      exact hsq2 _ _ htv
    obtain ⟨hc1, hc2⟩ := hmod_check (t : ZMod 8) (v : ZMod 8) hpar
    have hp8z : (p : ZMod 8) = 5 := by
      rw [← ZMod.natCast_mod p 8, hp8]
      rfl
    have hdvd1 : (8 : ℤ) ∣ t ^ 3 + 3 * (p : ℤ) * t * v ^ 2 := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mp
      push_cast
      rw [hp8z]
      exact hc1
    have hdvd2 : (8 : ℤ) ∣ 3 * t ^ 2 * v + (p : ℤ) * v ^ 3 := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 8).mp
      push_cast
      rw [hp8z]
      exact hc2
    obtain ⟨A, hA⟩ := hdvd1
    obtain ⟨B, hB⟩ := hdvd2
    refine ⟨⟨A, ?_⟩, ⟨B, ?_⟩⟩
    · rw [realQuadAPrime_def]
      change z.re = (A : ℚ)
      rw [hz_re, hA]
      push_cast
      ring
    · rw [realQuadBPrime_def]
      change z.im = (B : ℚ)
      rw [hz_im, hB]
      push_cast
      ring

/-- For any prime `p ≡ 1 (mod 4)`, `realQuadAPrime p` is an integer equal to
`(realQuadAPrimeInt p : ℚ)`. -/
theorem intCast_realQuadAPrimeInt {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1) :
    (realQuadAPrimeInt p : ℚ) = realQuadAPrime p := by
  obtain ⟨⟨A, hA⟩, _⟩ := exists_int_realQuadPrime_coords hp
  rw [realQuadAPrimeInt_def, hA, Rat.num_intCast]

/-- For any prime `p ≡ 1 (mod 4)`, `realQuadBPrime p` is an integer equal to
`(realQuadBPrimeInt p : ℚ)`. -/
theorem intCast_realQuadBPrimeInt {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1) :
    (realQuadBPrimeInt p : ℚ) = realQuadBPrime p := by
  obtain ⟨_, ⟨B, hB⟩⟩ := exists_int_realQuadPrime_coords hp
  rw [realQuadBPrimeInt_def, hB, Rat.num_intCast]

/-- For any prime `p ≡ 1 (mod 4)`, `0 < realQuadAPrimeInt p`. -/
theorem realQuadAPrimeInt_pos {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1) :
    0 < realQuadAPrimeInt p := by
  have hq : (0 : ℚ) < (realQuadAPrimeInt p : ℚ) := by
    rw [intCast_realQuadAPrimeInt hp]
    exact realQuadAPrime_pos hp
  exact_mod_cast hq

/-- For any prime `p ≡ 1 (mod 4)`, `0 < realQuadBPrimeInt p`. -/
theorem realQuadBPrimeInt_pos {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1) :
    0 < realQuadBPrimeInt p := by
  have hq : (0 : ℚ) < (realQuadBPrimeInt p : ℚ) := by
    rw [intCast_realQuadBPrimeInt hp]
    exact realQuadBPrime_pos hp
  exact_mod_cast hq

/-- For any prime `p ≡ 1 (mod 4)`, the integer coordinates `(realQuadAPrimeInt p,
realQuadBPrimeInt p)` satisfy `p * b_p'^2 - a_p'^2 = 1`. -/
theorem mul_realQuadBPrimeInt_sq_sub_sq {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1) :
    (p : ℤ) * realQuadBPrimeInt p ^ 2 - realQuadAPrimeInt p ^ 2 = 1 := by
  have hq : (((p : ℤ) * realQuadBPrimeInt p ^ 2 - realQuadAPrimeInt p ^ 2 : ℤ) : ℚ) = 1 := by
    push_cast
    rw [intCast_realQuadAPrimeInt hp, intCast_realQuadBPrimeInt hp]
    exact realQuadAPrime_sq_sub_mul_bPrime_sq hp
  exact_mod_cast hq

/-- **Half-interval Legendre symbol product for `p ≡ 1 (mod 4)`**:
`∏ j ∈ Icc 1 ((p - 1) / 2), (j / p) = (-1) ^ ((p - 1) / 4)`. -/
theorem prod_legendreSym_Icc_mod_four_eq_one {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1) :
    ∏ j ∈ Finset.Icc 1 ((p - 1) / 2), (legendreSym p j : ℤ) = (-1 : ℤ) ^ ((p - 1) / 4) := by
  have hprod_eq : ∏ j ∈ Finset.Icc 1 ((p - 1) / 2), legendreSym p j =
      legendreSym p (∏ j ∈ Finset.Icc 1 ((p - 1) / 2), (j : ℤ)) := by
    simp only [legendreSym, ← map_prod, Int.cast_prod]
  have hfac : ∏ j ∈ Finset.Icc 1 ((p - 1) / 2), (j : ℤ) =
      (Nat.factorial ((p - 1) / 2) : ℤ) := by
    rw [← Nat.cast_prod, ← Finset.Ico_succ_right_eq_Icc, Order.succ_eq_add_one,
      Finset.prod_Ico_id_eq_factorial]
  rw [hprod_eq, hfac]
  set f : ℤ := (Nat.factorial ((p - 1) / 2) : ℤ)
  have hsq : (f : ZMod p) ^ 2 = -1 := by
    simpa [f] using ZMod.half_factorial_sq_eq_neg_one (p := p) (by omega)
  have hf_ne : (f : ZMod p) ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero] at hsq
    exact one_ne_zero (neg_eq_zero.mp hsq.symm)
  have hzmod : ((legendreSym p f : ℤ) : ZMod p) =
      (((-1 : ℤ) ^ ((p - 1) / 4) : ℤ) : ZMod p) := by
    rw [legendreSym.eq_pow, show p / 2 = 2 * ((p - 1) / 4) by omega, pow_mul, hsq]
    simp
  have hp5 : 5 ≤ p := by
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    omega
  have hdvd : (p : ℤ) ∣ legendreSym p f - (-1 : ℤ) ^ ((p - 1) / 4) :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).mp hzmod.symm
  rcases legendreSym.eq_one_or_neg_one p hf_ne with h1 | h1 <;>
    rcases neg_one_pow_eq_or ℤ ((p - 1) / 4) with h2 | h2 <;>
    rw [h1, h2] at hdvd ⊢
  · exfalso
    have : (p : ℤ) ≤ 2 := Int.le_of_dvd (by decide) (by simpa using hdvd)
    omega
  · exfalso
    have : (p : ℤ) ≤ 2 := Int.le_of_dvd (by decide) (by simpa using hdvd.neg_right)
    omega

/-! ### 4. Arithmetic of `p ≡ 3 (mod 4)` (`h(-p)`) -/

private lemma imagQuad_minpoly_and_adjoin (p : ℕ) [Fact p.Prime] :
    ∃ θ : 𝓞 (QuadraticAlgebra ℚ (-(p : ℤ) : ℚ) 0),
      minpoly ℤ θ = Polynomial.X ^ 2 - Polynomial.C (-(p : ℤ)) ∧
        Algebra.adjoin ℚ {(θ : QuadraticAlgebra ℚ (-(p : ℤ) : ℚ) 0)} = ⊤ := by
  have aux : ∀ (q : ℚ) (_ : q = (((-(p : ℤ) : ℤ) : ℚ))) [Fact (¬ IsSquare q)],
      ∃ θ : 𝓞 (QuadraticAlgebra ℚ q 0),
        minpoly ℤ θ = Polynomial.X ^ 2 - Polynomial.C (-(p : ℤ)) ∧
          Algebra.adjoin ℚ {(θ : QuadraticAlgebra ℚ q 0)} = ⊤ := by
    rintro q rfl _
    exact ⟨_, QuadraticAlgebra.minpoly_integralSqrt_omega,
      QuadraticAlgebra.adjoin_integralSqrt_omega⟩
  exact aux (-(p : ℤ) : ℚ) (Int.cast_neg (p : ℤ)).symm

private lemma imagQuad_discr_eq (p : ℕ) [Fact p.Prime] (hp : p % 4 = 3) :
    NumberField.discr (QuadraticAlgebra ℚ (-(p : ℤ) : ℚ) 0) = -(p : ℤ) := by
  have aux : ∀ (q : ℚ) (_ : q = (((-(p : ℤ) : ℤ) : ℚ))) [Fact (¬ IsSquare q)],
      NumberField.discr (QuadraticAlgebra ℚ q 0) = -(p : ℤ) := by
    rintro q rfl _
    exact QuadraticAlgebra.discr_eq_of_mod_four_eq_one (squarefree_prime_int p).neg (by omega)
  exact aux (-(p : ℤ) : ℚ) (Int.cast_neg (p : ℤ)).symm

/-- For any prime `p ≡ 3 (mod 4)`, the class number `h(-p)` of `ℚ(√(-p))` is odd. -/
theorem odd_imagQuadClassNumber {p : ℕ} [Fact p.Prime] (hp : p % 4 = 3) :
    Odd (imagQuadClassNumber p) := by
  let L := QuadraticAlgebra ℚ (-(p : ℤ) : ℚ) 0
  obtain ⟨θ, hmin, hgen⟩ := imagQuad_minpoly_and_adjoin p
  have hp_odd : Odd p := Nat.odd_iff.mpr (Nat.odd_of_mod_four_eq_three hp)
  have hsf : Squarefree (-(p : ℤ)) := (squarefree_prime_int p).neg
  have hd4 : (-(p : ℤ)) % 4 = 1 := by omega
  have hP : TauCeti.Multiquadratic.IsPrimeDiscriminant (-(p : ℤ)) := by
    have h := TauCeti.Multiquadratic.isPrimeDiscriminant_oddPrimeDiscriminant Fact.out hp_odd
    rwa [TauCeti.Multiquadratic.oddPrimeDiscriminant_of_mod_four_eq_three hp] at h
  have hram : (NumberField.ramifiedPrimes L).ncard = 1 := by
    have h := TauCeti.Multiquadratic.ncard_ramifiedPrimes_eq_card (s := {-(p : ℤ)}) hmin hgen hsf
      (by simpa using hP)
      (by simp [TauCeti.Multiquadratic.fundamentalDiscriminant_of_mod_four_eq_one hd4])
    simpa using h
  have hneg : (-(p : ℤ)) < 0 := neg_lt_zero.mpr (Int.natCast_pos.mpr (Fact.out : p.Prime).pos)
  have htr : TauCeti.twoRank (ClassGroup (𝓞 L)) = 0 := by
    have h := TauCeti.Multiquadratic.twoRank_eq_ncard_ramifiedPrimes_sub_one hmin hgen hsf hneg
    rw [hram, ClassGroup.twoRank_def, ← TauCeti.twoRank_def] at h
    simpa using h
  rw [imagQuadClassNumber_def]
  change Odd (Fintype.card (ClassGroup (𝓞 L)))
  rw [← Nat.card_eq_fintype_card]
  exact odd_natCard_of_twoRank_eq_zero htr

private lemma sum_legendreSym_mul_Icc_eq_neg_mul_imagQuadClassNumber
    {p : ℕ} [Fact p.Prime] (hp3 : 3 < p) (hp : p % 4 = 3) :
    ∑ j ∈ Finset.Icc 1 (p - 1), legendreSym p j * (j : ℤ) =
      -(p : ℤ) * (imagQuadClassNumber p : ℤ) := by
  let L := QuadraticAlgebra ℚ (-(p : ℤ) : ℚ) 0
  obtain ⟨θ, hmin, hgen⟩ := imagQuad_minpoly_and_adjoin p
  have hp2 : p ≠ 2 := by omega
  have hp_odd : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp2
  have hL : Module.finrank ℚ L = 2 := QuadraticAlgebra.finrank_eq_two (-(p : ℤ) : ℚ) 0
  have hdisc : NumberField.discr L = -(p : ℤ) := imagQuad_discr_eq p hp
  have hneg : (-(p : ℤ)) < 0 := by omega
  let _ : NumberField.IsTotallyComplex L :=
    NumberField.isTotallyComplex_of_minpoly_eq_X_sq_sub_C_of_neg hmin hneg
  have hcn := TauCeti.NumberField.classNumber_eq_LFunction_one_of_discr_ne hL
    (by omega) (by omega)
  have hDp : NumberField.discr L = TauCeti.Multiquadratic.oddPrimeDiscriminant p := by
    rw [hdisc, TauCeti.Multiquadratic.oddPrimeDiscriminant_of_mod_four_eq_three hp]
  have hfd : (NumberField.discr L).IsFundamentalDiscr :=
    TauCeti.Multiquadratic.isFundamentalDiscr_discr hL
  have : NeZero (NumberField.discr L).natAbs := hfd.neZero_natAbs
  rw [LFunction_fundamentalDiscriminantChar_eq_quadraticChar hp2 hfd hDp 1, hdisc] at hcn
  set ψ : DirichletCharacter ℂ p := (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)
  have hψ_quad : ψ.IsQuadratic := fun a ↦ by
    rcases quadraticChar_isQuadratic (ZMod p) a with h | h | h <;>
      simp [ψ, MulChar.ringHomComp_apply, h]
  have hψ_inv : ψ⁻¹ = ψ := (DirichletCharacter.isQuadratic_iff_inv_eq_self ψ).mp hψ_quad
  have hψ_odd : ψ.Odd := by
    rw [DirichletCharacter.Odd, MulChar.ringHomComp_apply, Int.coe_castRingHom,
      quadraticChar_neg_one (by rwa [ZMod.ringChar_zmod_n]), ZMod.card p,
      ZMod.χ₄_nat_three_mod_four hp]
    norm_num
  have hψ1 : ψ ≠ 1 := by
    intro h
    rw [h, DirichletCharacter.Odd, MulChar.one_apply isUnit_neg_one] at hψ_odd
    norm_num at hψ_odd
  have hψ_prim : ψ.IsPrimitive := by
    rw [DirichletCharacter.isPrimitive_def]
    rcases (Nat.dvd_prime Fact.out).mp ψ.conductor_dvd_level with hc1 | hcp
    · exact absurd (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr hc1) hψ1
    · exact hcp
  have hcot := ψ.two_mul_LFunction_one_eq_sum_mul_cot hψ_odd
  have hsum := hψ_prim.sum_inv_mul_pi_mul_cot (dvd_refl p) hψ1
  simp only [ZMod.natCast_zmod_val, hψ_inv] at hsum
  simp_rw [div_mul_eq_mul_div] at hcot
  rw [← Finset.sum_div, hsum] at hcot
  have hgauss : gaussSum ψ ZMod.stdAddChar = Complex.I * (Real.sqrt (p : ℝ) : ℂ) := by
    rw [ZMod.gaussSum_quadraticChar_stdAddChar_eq_quadGaussSum hp2,
      ZMod.quadGaussSum_one_of_odd_eq_I_pow hp_odd,
      show (p - 1) / 2 % 2 = 1 by omega, pow_one]
  rw [hgauss] at hcot
  have hp_c : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpi_c : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hsqrt_sq : (Real.sqrt (p : ℝ) : ℂ) ^ 2 = (p : ℂ) := by
    rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg p), Complex.ofReal_natCast]
  have habs_p : |((-(p : ℤ) : ℤ) : ℝ)| = (p : ℝ) := by
    rw [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg p)]
  rw [habs_p] at hcn
  have hB1 := DirichletCharacter.natCast_mul_generalizedBernoulli_one_of_ne_one hψ1
  have hsum_range : ∑ a : ZMod p, ψ a * (a.val : ℂ) =
      ∑ j ∈ Finset.range p, ψ j * (j : ℂ) := by
    refine Finset.sum_bij (fun a _ ↦ a.val) (fun a _ ↦ Finset.mem_range.mpr a.val_lt)
      (fun a b _ _ hab ↦ ZMod.val_injective p hab)
      (fun j hj ↦ ⟨(j : ZMod p), Finset.mem_univ _,
        ZMod.val_natCast_of_lt (Finset.mem_range.mp hj)⟩)
      (fun a _ ↦ by simp only [ZMod.natCast_zmod_val])
  have hB1_Icc : (p : ℂ) * ψ.generalizedBernoulli 1 =
      ∑ j ∈ Finset.Icc 1 (p - 1), (legendreSym p j : ℂ) * (j : ℂ) := by
    rw [hB1, hsum_range]
    have hrange : Finset.range p = insert 0 (Finset.Icc 1 (p - 1)) := by
      ext j
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [hrange, Finset.sum_insert (by simp)]
    simp only [Nat.cast_zero, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [MulChar.ringHomComp_apply, Int.coe_castRingHom]
    dsimp only
    rw [legendreSym]
    norm_cast
  apply Int.cast_injective (α := ℂ)
  push_cast
  rw [← hB1_Icc, imagQuadClassNumber_def]
  change (p : ℂ) * ψ.generalizedBernoulli 1 = -(p : ℂ) * (NumberField.classNumber L : ℂ)
  rw [hcn]
  have hL1 : ψ.LFunction 1 =
      -(Real.pi : ℂ) * (Real.sqrt (p : ℝ) : ℂ) / (p : ℂ) * ψ.generalizedBernoulli 1 := by
    have hcot' : 2 * ψ.LFunction 1 =
        2 * (Real.pi : ℂ) * Complex.I ^ 2 * (Real.sqrt (p : ℝ) : ℂ) / (p : ℂ) *
          ψ.generalizedBernoulli 1 := by
      field_simp [hp_c] at hcot ⊢
      linear_combination hcot
    rw [Complex.I_sq] at hcot'
    linear_combination hcot' / 2
  rw [hL1]
  field_simp [hp_c, hpi_c]
  rw [hsqrt_sq]
  ring

/-- **Dirichlet's half-interval class number formula for `p > 3`, `p ≡ 3 (mod 4)`**:
`(2 - (2 / p)) h(-p) = ∑ j ∈ Icc 1 ((p - 1) / 2), (j / p)`. -/
theorem imagQuadClassNumber_mul_sub_eq_sum_legendreSym {p : ℕ} [Fact p.Prime]
    (hp3 : 3 < p) (hp : p % 4 = 3) :
    (2 - legendreSym p 2) * (imagQuadClassNumber p : ℤ) =
      ∑ j ∈ Finset.Icc 1 ((p - 1) / 2), legendreSym p j := by
  have hp2 : p ≠ 2 := by omega
  have hneg1 : legendreSym p (-1) = -1 := by
    rw [legendreSym.at_neg_one hp2, ZMod.χ₄_nat_three_mod_four hp]
  have hsub_leg : ∀ k : ℕ, k ≤ p → legendreSym p ((p - k : ℕ) : ℤ) = -legendreSym p k := by
    intro k hk
    rw [Nat.cast_sub hk]
    have hmod : ((p : ℤ) - k) ≡ -(k : ℤ) [ZMOD p] := by
      rw [Int.modEq_iff_dvd]
      exact ⟨-1, by ring⟩
    rw [legendreSym.mod, Int.ModEq.eq hmod, ← legendreSym.mod,
      show -(k : ℤ) = (-1) * (k : ℤ) by ring, legendreSym.mul, hneg1, neg_one_mul]
  set m := (p - 1) / 2
  have hm_eq : 2 * m + 1 = p := by omega
  set A := ∑ j ∈ Finset.Icc 1 (p - 1), legendreSym p j * (j : ℤ)
  set S₁ := ∑ j ∈ Finset.Icc 1 m, legendreSym p j
  set T₁ := ∑ j ∈ Finset.Icc 1 m, legendreSym p j * (j : ℤ)
  have hA1 : A = 2 * T₁ - (p : ℤ) * S₁ := by
    have hunion : Finset.Icc 1 (p - 1) =
        Finset.Icc 1 m ∪ (Finset.Icc 1 m).image (fun j ↦ p - j) := by
      ext a
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_image]
      refine ⟨fun ha ↦ ?_, fun ha ↦ ?_⟩
      · by_cases hle : a ≤ m
        · exact Or.inl ⟨ha.1, hle⟩
        · exact Or.inr ⟨p - a, ⟨by omega, by omega⟩, by omega⟩
      · rcases ha with ha | ⟨j, hj, rfl⟩ <;> omega
    have hdisj : Disjoint (Finset.Icc 1 m) ((Finset.Icc 1 m).image (fun j ↦ p - j)) := by
      rw [Finset.disjoint_left]
      rintro a ha
      simp only [Finset.mem_Icc, Finset.mem_image] at ha ⊢
      rintro ⟨j, hj, rfl⟩
      omega
    have hinj : Set.InjOn (fun j ↦ p - j) (Finset.Icc 1 m : Set ℕ) := by
      intro j₁ hj₁ j₂ hj₂ h
      simp only [Finset.mem_coe, Finset.mem_Icc] at hj₁ hj₂
      dsimp only at h
      omega
    have hsum_comp : ∑ j ∈ Finset.Icc 1 m, legendreSym p (p - j : ℕ) * ((p - j : ℕ) : ℤ) =
        T₁ - (p : ℤ) * S₁ := by
      calc ∑ j ∈ Finset.Icc 1 m, legendreSym p (p - j : ℕ) * ((p - j : ℕ) : ℤ)
        _ = ∑ j ∈ Finset.Icc 1 m, (-legendreSym p j) * ((p : ℤ) - (j : ℤ)) := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [Finset.mem_Icc] at hj
          rw [hsub_leg j (by omega), Nat.cast_sub (by omega)]
        _ = ∑ j ∈ Finset.Icc 1 m, (legendreSym p j * (j : ℤ) - (p : ℤ) * legendreSym p j) :=
          Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = T₁ - (p : ℤ) * S₁ := by rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    dsimp only [A]
    rw [hunion, Finset.sum_union hdisj, Finset.sum_image hinj, hsum_comp]
    ring
  have hA2 : A = legendreSym p 2 * (4 * T₁ - (p : ℤ) * S₁) := by
    have hunion : Finset.Icc 1 (p - 1) =
        (Finset.Icc 1 m).image (fun j ↦ 2 * j) ∪
          (Finset.Icc 1 m).image (fun j ↦ p - 2 * j) := by
      ext a
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_image]
      refine ⟨fun ha ↦ ?_, fun ha ↦ ?_⟩
      · rcases Nat.mod_two_eq_zero_or_one a with ha2 | ha2
        · exact Or.inl ⟨a / 2, ⟨by omega, by omega⟩, by omega⟩
        · exact Or.inr ⟨(p - a) / 2, ⟨by omega, by omega⟩, by omega⟩
      · rcases ha with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ <;> omega
    have hdisj : Disjoint ((Finset.Icc 1 m).image (fun j ↦ 2 * j))
        ((Finset.Icc 1 m).image (fun j ↦ p - 2 * j)) := by
      rw [Finset.disjoint_left]
      rintro a ha₁ ha₂
      simp only [Finset.mem_image, Finset.mem_Icc] at ha₁ ha₂
      obtain ⟨j₁, hj₁, rfl⟩ := ha₁
      obtain ⟨j₂, hj₂, heq⟩ := ha₂
      omega
    have hinj1 : Set.InjOn (fun j ↦ 2 * j) (Finset.Icc 1 m : Set ℕ) := by
      intro _ _ _ _ h
      dsimp only at h
      omega
    have hinj2 : Set.InjOn (fun j ↦ p - 2 * j) (Finset.Icc 1 m : Set ℕ) := by
      intro j₁ hj₁ j₂ hj₂ h
      simp only [Finset.mem_coe, Finset.mem_Icc] at hj₁ hj₂
      dsimp only at h
      omega
    have hsum1 : ∑ j ∈ Finset.Icc 1 m, legendreSym p (2 * j : ℕ) * ((2 * j : ℕ) : ℤ) =
        legendreSym p 2 * (2 * T₁) := by
      calc ∑ j ∈ Finset.Icc 1 m, legendreSym p (2 * j : ℕ) * ((2 * j : ℕ) : ℤ)
        _ = ∑ j ∈ Finset.Icc 1 m, legendreSym p 2 * (2 * (legendreSym p j * (j : ℤ))) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Nat.cast_mul, Nat.cast_ofNat, legendreSym.mul]
          ring
        _ = legendreSym p 2 * (2 * T₁) := by rw [← Finset.mul_sum, ← Finset.mul_sum]
    have hsum2 : ∑ j ∈ Finset.Icc 1 m,
        legendreSym p (p - 2 * j : ℕ) * ((p - 2 * j : ℕ) : ℤ) =
        legendreSym p 2 * (2 * T₁ - (p : ℤ) * S₁) := by
      calc ∑ j ∈ Finset.Icc 1 m, legendreSym p (p - 2 * j : ℕ) * ((p - 2 * j : ℕ) : ℤ)
        _ = ∑ j ∈ Finset.Icc 1 m,
            (-legendreSym p 2 * legendreSym p j) * ((p : ℤ) - 2 * (j : ℤ)) := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [Finset.mem_Icc] at hj
          rw [hsub_leg (2 * j) (by omega), Nat.cast_sub (by omega), Nat.cast_mul,
            Nat.cast_ofNat, legendreSym.mul]
          ring
        _ = ∑ j ∈ Finset.Icc 1 m,
            legendreSym p 2 * (2 * (legendreSym p j * (j : ℤ)) - (p : ℤ) * legendreSym p j) :=
          Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = legendreSym p 2 * (2 * T₁ - (p : ℤ) * S₁) := by
          rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    dsimp only [A]
    rw [hunion, Finset.sum_union hdisj, Finset.sum_image hinj1, Finset.sum_image hinj2,
      hsum1, hsum2]
    ring
  have hsq2 : legendreSym p 2 ^ 2 = 1 :=
    legendreSym.sq_one p (two_ne_zero_zmod hp2)
  have hA_val : A = -(p : ℤ) * (imagQuadClassNumber p : ℤ) :=
    sum_legendreSym_mul_Icc_eq_neg_mul_imagQuadClassNumber hp3 hp
  have hkey : (p : ℤ) * ((2 - legendreSym p 2) * (imagQuadClassNumber p : ℤ) - S₁) = 0 := by
    linear_combination
      -2 * hA1 + legendreSym p 2 * hA2 + (2 - legendreSym p 2) * hA_val +
        (4 * T₁ - (p : ℤ) * S₁) * hsq2
  have hp_ne : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (by omega)
  exact sub_eq_zero.mp ((mul_eq_zero.mp hkey).resolve_left hp_ne)

/-- **Mordell's half-interval Legendre product sign formula for `p > 3`, `p ≡ 3 (mod 4)`**:
`-(∏ j ∈ Icc 1 ((p - 1) / 2), (j / p)) = (-1) ^ ((h(-p) - 1) / 2)`. -/
theorem neg_prod_legendreSym_eq_neg_one_pow_imagQuadClassNumber {p : ℕ} [Fact p.Prime]
    (hp3 : 3 < p) (hp : p % 4 = 3) :
    -(∏ j ∈ Finset.Icc 1 ((p - 1) / 2), legendreSym p j) =
      (-1 : ℤ) ^ ((imagQuadClassNumber p - 1) / 2) := by
  set S : Finset ℕ := Finset.Icc 1 ((p - 1) / 2)
  have hdich : ∀ j ∈ S, legendreSym p (j : ℤ) = 1 ∨ legendreSym p (j : ℤ) = -1 := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    refine legendreSym.eq_one_or_neg_one p ?_
    rw [Int.cast_natCast, Ne, ZMod.natCast_eq_zero_iff]
    intro hdvd
    have := Nat.le_of_dvd (by omega) hdvd
    omega
  set N : Finset ℕ := S.filter (fun j ↦ legendreSym p (j : ℤ) = -1)
  set R : Finset ℕ := S.filter (fun j ↦ legendreSym p (j : ℤ) = 1)
  have hunion : S = R ∪ N := by
    ext j
    simp only [R, N, Finset.mem_union, Finset.mem_filter]
    refine ⟨fun hj ↦ (hdich j hj).imp (fun h ↦ ⟨hj, h⟩) (fun h ↦ ⟨hj, h⟩),
      fun h ↦ h.elim And.left And.left⟩
  have hdisj : Disjoint R N := by
    rw [Finset.disjoint_left]
    intro j hjR hjN
    simp only [R, N, Finset.mem_filter] at hjR hjN
    omega
  have hcard : R.card + N.card = (p - 1) / 2 := by
    have := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj, Nat.card_Icc] at this
    omega
  have hR_sum : ∑ j ∈ R, legendreSym p (j : ℤ) = (R.card : ℤ) := by
    have hcongr : ∑ j ∈ R, legendreSym p (j : ℤ) = ∑ _j ∈ R, (1 : ℤ) :=
      Finset.sum_congr rfl (fun j hj ↦ (Finset.mem_filter.mp hj).2)
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hN_sum : ∑ j ∈ N, legendreSym p (j : ℤ) = -(N.card : ℤ) := by
    have hcongr : ∑ j ∈ N, legendreSym p (j : ℤ) = ∑ _j ∈ N, (-1 : ℤ) :=
      Finset.sum_congr rfl (fun j hj ↦ (Finset.mem_filter.mp hj).2)
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_neg_one]
  have hsum : ∑ j ∈ S, legendreSym p (j : ℤ) = (R.card : ℤ) - (N.card : ℤ) := by
    conv_lhs => rw [hunion]
    rw [Finset.sum_union hdisj, hR_sum, hN_sum, sub_eq_add_neg]
  have hR_prod : ∏ j ∈ R, legendreSym p (j : ℤ) = 1 := by
    have hcongr : ∏ j ∈ R, legendreSym p (j : ℤ) = ∏ _j ∈ R, (1 : ℤ) :=
      Finset.prod_congr rfl (fun j hj ↦ (Finset.mem_filter.mp hj).2)
    rw [hcongr, Finset.prod_const_one]
  have hN_prod : ∏ j ∈ N, legendreSym p (j : ℤ) = (-1 : ℤ) ^ N.card := by
    have hcongr : ∏ j ∈ N, legendreSym p (j : ℤ) = ∏ _j ∈ N, (-1 : ℤ) :=
      Finset.prod_congr rfl (fun j hj ↦ (Finset.mem_filter.mp hj).2)
    rw [hcongr, Finset.prod_const]
  have hprod : ∏ j ∈ S, legendreSym p (j : ℤ) = (-1 : ℤ) ^ N.card := by
    conv_lhs => rw [hunion]
    rw [Finset.prod_union hdisj, hR_prod, hN_prod, one_mul]
  have hformula := imagQuadClassNumber_mul_sub_eq_sum_legendreSym hp3 hp
  change (2 - legendreSym p 2) * (imagQuadClassNumber p : ℤ) = ∑ j ∈ S, legendreSym p j at hformula
  rw [hsum] at hformula
  have h2N : 2 * (N.card : ℤ) =
      (((p - 1) / 2 : ℕ) : ℤ) - (2 - legendreSym p 2) * (imagQuadClassNumber p : ℤ) := by
    have hcard_z : (R.card : ℤ) + (N.card : ℤ) = (((p - 1) / 2 : ℕ) : ℤ) := by
      exact_mod_cast hcard
    linarith
  have hodd_h : Odd (imagQuadClassNumber p) := odd_imagQuadClassNumber hp
  set k := (imagQuadClassNumber p - 1) / 2
  have hk_eq : imagQuadClassNumber p = 2 * k + 1 := by
    obtain ⟨r, hr⟩ := hodd_h
    omega
  have hp2 : p ≠ 2 := by omega
  have hleg2 : legendreSym p 2 = if p % 8 = 7 then 1 else -1 := by
    rw [legendreSym.at_two hp2, ZMod.χ₈_nat_eq_if_mod_eight]
    split_ifs <;> omega
  have hpar : N.card % 2 ≠ k % 2 := by
    rcases (by omega : p % 8 = 3 ∨ p % 8 = 7) with hp8 | hp8
    · have hl : legendreSym p 2 = -1 := by simp [hleg2, hp8]
      rw [hl, hk_eq] at h2N
      push_cast at h2N
      omega
    · have hl : legendreSym p 2 = 1 := by simp [hleg2, hp8]
      rw [hl, hk_eq] at h2N
      push_cast at h2N
      omega
  rw [hprod]
  rcases Nat.mod_two_eq_zero_or_one N.card with hN2 | hN2 <;>
    rcases Nat.mod_two_eq_zero_or_one k with hk2 | hk2
  · exact absurd (hN2.trans hk2.symm) hpar
  · rw [(Nat.even_iff.mpr hN2).neg_one_pow, (Nat.odd_iff.mpr hk2).neg_one_pow]
  · rw [(Nat.odd_iff.mpr hN2).neg_one_pow, (Nat.even_iff.mpr hk2).neg_one_pow, neg_neg]
  · exact absurd (hN2.trans hk2.symm) hpar

end Papers.arxiv_2408_07034
