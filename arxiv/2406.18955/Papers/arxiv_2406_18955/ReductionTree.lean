module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feihu Liu, Guoce Xin, "A Fast Algorithm for
   Denumerants with Three Variables", arXiv:2406.18955 (v1), https://arxiv.org/abs/2406.18955v1,
   DOI: https://doi.org/10.1016/j.jsc.2024.102414. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Denumerant.KeyTransformation
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-!
# Multivariate Constant-Term States and Reduction Trees

This module defines the `k`-variable constant-term states `CTState`, rational-function leaves
`RatFuncTerm`, and reduction trees `ReductionTree` with their inductive validity invariant
`ReductionTree.Valid`, formalizing the `f^h(\ci s; a_1, ..., a_k)` strategy framework of Section 5
in *A Fast Algorithm for Denumerants with Three Variables* (`arXiv:2406.18955v1`) by Feihu Liu and
Guoce Xin.

## Main declarations

- `Papers.arxiv_2406_18955.zPowG`: evaluation of `d`-dimensional rational-exponent monomials
  via a character `χ : Multiplicative (Fin d → ℚ) →* Kˣ`.
- `Papers.arxiv_2406_18955.remMod`, `Papers.arxiv_2406_18955.sremMod`: positive and signed
  Euclidean remainders `rem*` and `srem*` modulo `a`.
- `Papers.arxiv_2406_18955.RatFuncTerm`, `Papers.arxiv_2406_18955.RatFuncTerm.eval`: symbolic
  rational function leaf in `K` and its character evaluation.
- `Papers.arxiv_2406_18955.CTState`, `Papers.arxiv_2406_18955.CTState.generalCT`:
  `m`-factor underlined constant-term state, its `K⟮X⟯` underlined constant term, and single-step
  `reduceZeroState`, `reduceChild`, and `keyChild` transitions.
- `Papers.arxiv_2406_18955.ReductionTree`,
  `Papers.arxiv_2406_18955.ReductionTree.UnitMultiplier`,
  `Papers.arxiv_2406_18955.ReductionTree.Valid`: concrete tree of `rem*`/`srem*`
  partial-fraction reductions (`reduceStep`) and key transformations (`keyStep`) with term counts,
  unit-multiplier discipline, leaf sums, and structural invariants.

## Source correspondence

- `main.tex` (`arXiv:2406.18955v1`):
  - Section 3.4 (`rem*`, `srem*`): `remMod`, `sremMod`.
  - Section 5 (`Concluding Remark`, `f^h(\ci s; a_1, ..., a_k)`): `RatFuncTerm`, `CTState`,
    `ReductionTree`, `ReductionTree.UnitMultiplier`, `ReductionTree.Valid`.

## Formalization Notes

None.
-/

public section

open Polynomial
open scoped RatFunc

namespace Papers.arxiv_2406_18955

section CharactersAndRemainders

section ZPowG

variable {K : Type*} [Field K] {d : ℕ}

/-- Evaluation of `d`-dimensional rational-exponent monomials via a multiplicative character
`χ : Multiplicative (Fin d → ℚ) →* Kˣ`. -/
noncomputable def zPowG (χ : Multiplicative (Fin d → ℚ) →* Kˣ) (m : Fin d → ℚ) : K :=
  (χ (Multiplicative.ofAdd m) : K)

/-- Definitional expansion of `zPowG`. -/
theorem zPowG_def (χ : Multiplicative (Fin d → ℚ) →* Kˣ) (m : Fin d → ℚ) :
    zPowG χ m = (χ (Multiplicative.ofAdd m) : K) := by
  dsimp only [zPowG]

@[simp]
theorem zPowG_zero (χ : Multiplicative (Fin d → ℚ) →* Kˣ) : zPowG χ 0 = 1 := by
  simp [zPowG]

@[simp]
theorem zPowG_add (χ : Multiplicative (Fin d → ℚ) →* Kˣ) (m₁ m₂ : Fin d → ℚ) :
    zPowG χ (m₁ + m₂) = zPowG χ m₁ * zPowG χ m₂ := by
  simp [zPowG, ofAdd_add]

@[simp]
theorem zPowG_neg (χ : Multiplicative (Fin d → ℚ) →* Kˣ) (m : Fin d → ℚ) :
    zPowG χ (-m) = (zPowG χ m)⁻¹ := by
  simp [zPowG, ofAdd_neg]

@[simp]
theorem zPowG_sub (χ : Multiplicative (Fin d → ℚ) →* Kˣ) (m₁ m₂ : Fin d → ℚ) :
    zPowG χ (m₁ - m₂) = zPowG χ m₁ / zPowG χ m₂ := by
  rw [sub_eq_add_neg, zPowG_add, zPowG_neg, div_eq_mul_inv]

/-- Every value of `zPowG χ m` is nonzero because `χ` lands in `Kˣ`. -/
theorem zPowG_ne_zero (χ : Multiplicative (Fin d → ℚ) →* Kˣ) (m : Fin d → ℚ) : zPowG χ m ≠ 0 :=
  Units.ne_zero _

/-- Natural-number scalar multiplication in `Fin d → ℚ` corresponds to `^ k` under `zPowG`. -/
theorem zPowG_nsmul (χ : Multiplicative (Fin d → ℚ) →* Kˣ) (k : ℕ) (m : Fin d → ℚ) :
    zPowG χ (k • m) = zPowG χ m ^ k := by
  dsimp only [zPowG]; rw [ofAdd_nsmul, map_pow]; simp

/-- Integer scalar multiplication in `Fin d → ℚ` corresponds to `^ k` under `zPowG`. -/
theorem zPowG_zsmul (χ : Multiplicative (Fin d → ℚ) →* Kˣ) (k : ℤ) (m : Fin d → ℚ) :
    zPowG χ (k • m) = zPowG χ m ^ k := by
  dsimp only [zPowG]; rw [ofAdd_zsmul, map_zpow]; simp

/-- Rational cast of an integer scalar corresponds to `^ k` under `zPowG`. -/
theorem zPowG_qsmul_int (χ : Multiplicative (Fin d → ℚ) →* Kˣ) (k : ℤ) (m : Fin d → ℚ) :
    zPowG χ ((k : ℚ) • m) = zPowG χ m ^ k := by
  rw [show (k : ℚ) • m = k • m by ext r; simp, zPowG_zsmul]

/-- Rational cast of a natural scalar corresponds to `^ k` under `zPowG`. -/
theorem zPowG_qsmul_nat (χ : Multiplicative (Fin d → ℚ) →* Kˣ) (k : ℕ) (m : Fin d → ℚ) :
    zPowG χ ((k : ℚ) • m) = zPowG χ m ^ k := by
  rw [show (k : ℚ) • m = k • m by ext r; simp [nsmul_eq_mul], zPowG_nsmul]

/-- Finite sums of exponent vectors map to products under `zPowG`. -/
theorem zPowG_sum {ι : Type*} (s : Finset ι) (χ : Multiplicative (Fin d → ℚ) →* Kˣ)
    (f : ι → (Fin d → ℚ)) : zPowG χ (∑ i ∈ s, f i) = ∏ i ∈ s, zPowG χ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, zPowG_add, ih]

end ZPowG

/-- Remainder pair `(ℓ, rem)` for `rem*` satisfying `r = ℓ * a + rem` with `1 ≤ rem ≤ a` when
`0 < a`. -/
def remMod (r : ℤ) (a : ℕ) : ℤ × ℤ := ((r - 1) / (a : ℤ), (r - 1) % (a : ℤ) + 1)

/-- Definitional expansion of `remMod`. -/
theorem remMod_def (r : ℤ) (a : ℕ) :
    remMod r a = ((r - 1) / (a : ℤ), (r - 1) % (a : ℤ) + 1) := by
  dsimp only [remMod]

/-- Division-with-remainder specification for `remMod` (`1 ≤ rem ≤ a` when `0 < a`). -/
theorem remMod_spec {r : ℤ} {a : ℕ} (ha : 0 < a) :
    r = (remMod r a).1 * (a : ℤ) + (remMod r a).2 ∧
      1 ≤ (remMod r a).2 ∧ (remMod r a).2 ≤ (a : ℤ) := by
  have haz : (0 : ℤ) < a := Int.natCast_pos.mpr ha
  have := Int.mul_ediv_add_emod (r - 1) (a : ℤ)
  have := Int.emod_nonneg (r - 1) haz.ne'
  have := Int.emod_lt_of_pos (r - 1) haz
  dsimp only [remMod]
  exact ⟨by linarith, by omega, by omega⟩

/-- Signed remainder pair `(ℓ, rem)` for `srem*` satisfying `r = ℓ * a + rem` with
`-a < 2 * rem ≤ a` when `0 < a`. -/
def sremMod (r : ℤ) (a : ℕ) : ℤ × ℤ :=
  let q := r / (a : ℤ)
  let m := r % (a : ℤ)
  if 2 * m ≤ (a : ℤ) then (q, m) else (q + 1, m - (a : ℤ))

/-- Definitional expansion of `sremMod`. -/
theorem sremMod_def (r : ℤ) (a : ℕ) :
    sremMod r a =
      let q := r / (a : ℤ)
      let m := r % (a : ℤ)
      if 2 * m ≤ (a : ℤ) then (q, m) else (q + 1, m - (a : ℤ)) := by
  dsimp only [sremMod]

/-- Division-with-remainder specification for `sremMod` (`-a < 2 * rem ≤ a` when `0 < a`). -/
theorem sremMod_spec {r : ℤ} {a : ℕ} (ha : 0 < a) :
    r = (sremMod r a).1 * (a : ℤ) + (sremMod r a).2 ∧
      -(a : ℤ) < 2 * (sremMod r a).2 ∧ 2 * (sremMod r a).2 ≤ (a : ℤ) := by
  have haz : (0 : ℤ) < a := Int.natCast_pos.mpr ha
  have := Int.mul_ediv_add_emod r (a : ℤ)
  have := Int.emod_nonneg r haz.ne'
  have := Int.emod_lt_of_pos r haz
  dsimp only [sremMod]
  split_ifs <;> exact ⟨by linarith, by omega, by omega⟩

/-- Absolute value bound `(sremMod r a).2.natAbs ≤ a / 2` for `0 < a`. -/
theorem sremMod_natAbs_le_half {r : ℤ} {a : ℕ} (ha : 0 < a) :
    (sremMod r a).2.natAbs ≤ a / 2 := by
  obtain ⟨_, hlo, hhi⟩ := sremMod_spec (r := r) ha
  omega

/-- Optimality of `sremMod`: its remainder has minimal absolute value among all shifts by `ℓ * a`.
-/
theorem sremMod_natAbs_le_shift (x : ℤ) {a : ℕ} (ha : 0 < a) (ℓ : ℤ) :
    (sremMod x a).2.natAbs ≤ (x - ℓ * (a : ℤ)).natAbs := by
  obtain ⟨hx, hlo, hhi⟩ := sremMod_spec (r := x) ha
  set q := (sremMod x a).1
  set rem := (sremMod x a).2
  rw [show x - ℓ * (a : ℤ) = (q - ℓ) * (a : ℤ) + rem by rw [hx]; ring]
  by_cases hq : q - ℓ = 0
  · simp [hq]
  · have : (a : ℤ) ≤ ((q - ℓ) * (a : ℤ)).natAbs := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      exact_mod_cast Nat.le_mul_of_pos_left a (Int.natAbs_pos.mpr hq)
    omega

/-- Lipschitz bound for the signed-remainder modulus: `||srem(x)| - |srem(y)|| ≤ |x - y|`. -/
theorem sremMod_natAbs_sub_le (x y : ℤ) {a : ℕ} (ha : 0 < a) :
    |((sremMod x a).2.natAbs : ℤ) - ((sremMod y a).2.natAbs : ℤ)| ≤ |x - y| := by
  obtain ⟨hx, _, _⟩ := sremMod_spec (r := x) ha
  obtain ⟨hy, _, _⟩ := sremMod_spec (r := y) ha
  have h1 : (sremMod x a).2.natAbs ≤ (x - y).natAbs + (sremMod y a).2.natAbs := by
    have hs := sremMod_natAbs_le_shift x ha (sremMod y a).1
    rw [show x - (sremMod y a).1 * (a : ℤ) = (x - y) + (sremMod y a).2 by linarith] at hs
    exact hs.trans (Int.natAbs_add_le _ _)
  have h2 : (sremMod y a).2.natAbs ≤ (x - y).natAbs + (sremMod x a).2.natAbs := by
    have hs := sremMod_natAbs_le_shift y ha (sremMod x a).1
    rw [show y - (sremMod x a).1 * (a : ℤ) = -(x - y) + (sremMod x a).2 by linarith] at hs
    exact hs.trans ((Int.natAbs_add_le _ _).trans_eq (by rw [Int.natAbs_neg]))
  rw [← Int.natCast_natAbs (x - y)]
  exact abs_sub_le_iff.mpr ⟨by omega, by omega⟩

end CharactersAndRemainders

section StateDefs

/-- A single symbolic rational function in `z`, representing
`coeff * (∑ (v, c) ∈ num, c * z^v) / ∏ u ∈ den, (1 - z^u)`. -/
@[ext]
structure RatFuncTerm (K : Type*) (d : ℕ) where
  /-- Overall scalar factor multiplying the fraction. -/
  coeff : K
  /-- List of numerator monomials `(v, c)` representing `∑ c * z^v`. -/
  num : List ((Fin d → ℚ) × K)
  /-- List of denominator exponent vectors `u` representing `∏ (1 - z^u)`. -/
  den : List (Fin d → ℚ)

/-- Evaluates a `RatFuncTerm` in the target field `K` via character `χ`. -/
noncomputable def RatFuncTerm.eval {K : Type*} [Field K] {d : ℕ}
    (χ : Multiplicative (Fin d → ℚ) →* Kˣ) (t : RatFuncTerm K d) : K :=
  t.coeff *
    ((t.num.map fun p ↦ p.2 * zPowG χ p.1).sum / (t.den.map fun u ↦ 1 - zPowG χ u).prod)

/-- Definitional expansion of `RatFuncTerm.eval`. -/
theorem RatFuncTerm.eval_def {K : Type*} [Field K] {d : ℕ}
    (χ : Multiplicative (Fin d → ℚ) →* Kˣ) (t : RatFuncTerm K d) :
    t.eval χ = t.coeff *
      ((t.num.map fun p ↦ p.2 * zPowG χ p.1).sum / (t.den.map fun u ↦ 1 - zPowG χ u).prod) := by
  dsimp only [RatFuncTerm.eval]

/-- State for a `k`-variable underlined constant term problem with `m ≥ 1` active denominator
factors, underlined index `s : Fin m`, positive degrees `deg`, exponents `exp`, scalar multiplier
`coeff`, and Laurent-polynomial numerator `num` (`∑ (r, v, c), c * X^r * C (z^v)`). -/
@[ext]
structure CTState (K : Type*) (d : ℕ) where
  /-- Number of denominator factors in the state (`m ≥ 1` for valid states). -/
  m : ℕ
  /-- Index of the underlined denominator factor `1 - z^{exp s} λ^{deg s}`. -/
  s : Fin m
  /-- Positive integer degrees `deg j` of the denominator factors. -/
  deg : Fin m → ℕ
  /-- Rational exponent vectors `exp j : Fin d → ℚ` of the slack variables. -/
  exp : Fin m → (Fin d → ℚ)
  /-- Scalar prefactor in `K` accumulated from dropped constant factors. -/
  coeff : K
  /-- Numerator Laurent polynomial as a list of triples `(λ_exp, z_exp, scalar)`. -/
  num : List (ℤ × (Fin d → ℚ) × K)

namespace CTState

/-- Numerator Laurent polynomial evaluated in `K⟮X⟯`. -/
noncomputable def numRatFunc {K : Type*} [Field K] {d : ℕ}
    (χ : Multiplicative (Fin d → ℚ) →* Kˣ) (st : CTState K d) : K⟮X⟯ :=
  (st.num.map fun p ↦ RatFunc.C (p.2.2 * zPowG χ p.2.1) * (RatFunc.X : K⟮X⟯) ^ p.1).sum

/-- Definitional expansion of `CTState.numRatFunc`. -/
theorem numRatFunc_def {K : Type*} [Field K] {d : ℕ}
    (χ : Multiplicative (Fin d → ℚ) →* Kˣ) (st : CTState K d) :
    st.numRatFunc χ =
      (st.num.map fun p ↦ RatFunc.C (p.2.2 * zPowG χ p.2.1) * (RatFunc.X : K⟮X⟯) ^ p.1).sum := by
  dsimp only [numRatFunc]

/-- Non-underlined denominator product in `K⟮X⟯`. -/
noncomputable def denRatFunc {K : Type*} [Field K] {d : ℕ}
    (χ : Multiplicative (Fin d → ℚ) →* Kˣ) (st : CTState K d) : K⟮X⟯ :=
  ∏ j ∈ Finset.univ.erase st.s,
    (1 - RatFunc.C (zPowG χ (st.exp j)) * (RatFunc.X : K⟮X⟯) ^ (st.deg j))

/-- Definitional expansion of `CTState.denRatFunc`. -/
theorem denRatFunc_def {K : Type*} [Field K] {d : ℕ}
    (χ : Multiplicative (Fin d → ℚ) →* Kˣ) (st : CTState K d) :
    st.denRatFunc χ =
      ∏ j ∈ Finset.univ.erase st.s,
        (1 - RatFunc.C (zPowG χ (st.exp j)) * (RatFunc.X : K⟮X⟯) ^ (st.deg j)) := by
  dsimp only [denRatFunc]

/-- Evaluates `st : CTState K d` as `coeff * underlinedConstTerm (deg s) (z^{exp s}) (num / den)`
over `K`. -/
noncomputable def generalCT {K : Type*} [Field K] {d : ℕ}
    (χ : Multiplicative (Fin d → ℚ) →* Kˣ) (st : CTState K d) : K :=
  st.coeff * RatFunc.underlinedConstTerm (st.deg st.s) (zPowG χ (st.exp st.s))
    (st.numRatFunc χ / st.denRatFunc χ)

/-- Definitional expansion of `CTState.generalCT`. -/
theorem generalCT_def {K : Type*} [Field K] {d : ℕ}
    (χ : Multiplicative (Fin d → ℚ) →* Kˣ) (st : CTState K d) :
    st.generalCT χ = st.coeff * RatFunc.underlinedConstTerm (st.deg st.s) (zPowG χ (st.exp st.s))
      (st.numRatFunc χ / st.denRatFunc χ) := by
  dsimp only [generalCT]

/-- Base-case single rational function leaf when `deg s = 1` or `m = 1`. -/
def baseLeaf {K : Type*} {d : ℕ} (st : CTState K d) : RatFuncTerm K d :=
  if st.deg st.s = 1 then
    { coeff := st.coeff
      num := st.num.map fun p ↦ (p.2.1 - (p.1 : ℚ) • st.exp st.s, p.2.2)
      den := ((List.finRange st.m).filter (· ≠ st.s)).map fun j ↦
        st.exp j - (st.deg j : ℚ) • st.exp st.s }
  else
    { coeff := st.coeff
      num := (st.num.filter fun p ↦ (st.deg st.s : ℤ) ∣ p.1).map fun p ↦
        (p.2.1 - ((p.1 / (st.deg st.s : ℤ) : ℤ) : ℚ) • st.exp st.s, p.2.2)
      den := [] }

/-- Definitional expansion of `CTState.baseLeaf`. -/
theorem baseLeaf_def {K : Type*} {d : ℕ} (st : CTState K d) :
    st.baseLeaf =
      if st.deg st.s = 1 then
        { coeff := st.coeff
          num := st.num.map fun p ↦ (p.2.1 - (p.1 : ℚ) • st.exp st.s, p.2.2)
          den := ((List.finRange st.m).filter (· ≠ st.s)).map fun j ↦
            st.exp j - (st.deg j : ℚ) • st.exp st.s }
      else
        { coeff := st.coeff
          num := (st.num.filter fun p ↦ (st.deg st.s : ℤ) ∣ p.1).map fun p ↦
            (p.2.1 - ((p.1 / (st.deg st.s : ℤ) : ℤ) : ℚ) • st.exp st.s, p.2.2)
          den := [] } := by
  dsimp only [baseLeaf]

/-- Active non-underlined indices `j ≠ s` whose signed remainder mod `deg s` is nonzero. -/
def reduceActiveList {K : Type*} {d : ℕ} (st : CTState K d) : List (Fin st.m) :=
  (List.finRange st.m).filter fun j ↦ j ≠ st.s ∧ (sremMod (st.deg j : ℤ) (st.deg st.s)).2 ≠ 0

/-- Definitional expansion of `CTState.reduceActiveList`. -/
theorem reduceActiveList_def {K : Type*} {d : ℕ} (st : CTState K d) :
    st.reduceActiveList = (List.finRange st.m).filter
      fun j ↦ j ≠ st.s ∧ (sremMod (st.deg j : ℤ) (st.deg st.s)).2 ≠ 0 := by
  dsimp only [reduceActiveList]

/-- Non-underlined indices `j ≠ s` whose signed remainder mod `deg s` is zero. -/
def reduceZeroList {K : Type*} {d : ℕ} (st : CTState K d) : List (Fin st.m) :=
  (List.finRange st.m).filter fun j ↦ j ≠ st.s ∧ (sremMod (st.deg j : ℤ) (st.deg st.s)).2 = 0

/-- Definitional expansion of `CTState.reduceZeroList`. -/
theorem reduceZeroList_def {K : Type*} {d : ℕ} (st : CTState K d) :
    st.reduceZeroList = (List.finRange st.m).filter
      fun j ↦ j ≠ st.s ∧ (sremMod (st.deg j : ℤ) (st.deg st.s)).2 = 0 := by
  dsimp only [reduceZeroList]

/-- Updated scalar multiplier incorporating dropped `(1 - z^{α'_j})⁻¹` factors with `c_j = 0`. -/
noncomputable def reduceCoeff {K : Type*} [Field K] {d : ℕ}
    (χ : Multiplicative (Fin d → ℚ) →* Kˣ) (st : CTState K d) : K :=
  st.coeff * (st.reduceZeroList.map fun j ↦ (1 - zPowG χ (st.exp j -
    ((sremMod (st.deg j : ℤ) (st.deg st.s)).1 : ℚ) • st.exp st.s))⁻¹).prod

/-- Definitional expansion of `CTState.reduceCoeff`. -/
theorem reduceCoeff_def {K : Type*} [Field K] {d : ℕ}
    (χ : Multiplicative (Fin d → ℚ) →* Kˣ) (st : CTState K d) :
    st.reduceCoeff χ =
      st.coeff * (st.reduceZeroList.map fun j ↦ (1 - zPowG χ (st.exp j -
        ((sremMod (st.deg j : ℤ) (st.deg st.s)).1 : ℚ) • st.exp st.s))⁻¹).prod := by
  dsimp only [reduceCoeff]

/-- Reduced 1-factor state when all non-underlined factors drop (`reduceActiveList = []`). -/
@[expose]
noncomputable def reduceZeroState {K : Type*} [Field K] {d : ℕ}
    (χ : Multiplicative (Fin d → ℚ) →* Kˣ) (st : CTState K d) : CTState K d where
  m := 1
  s := 0
  deg := fun _ ↦ st.deg st.s
  exp := fun _ ↦ st.exp st.s
  coeff := st.reduceCoeff χ
  num := st.num

@[simp]
theorem reduceZeroState_m {K : Type*} [Field K] {d : ℕ}
    (χ : Multiplicative (Fin d → ℚ) →* Kˣ) (st : CTState K d) :
    (st.reduceZeroState χ).m = 1 := rfl

@[simp]
theorem reduceZeroState_s {K : Type*} [Field K] {d : ℕ}
    (χ : Multiplicative (Fin d → ℚ) →* Kˣ) (st : CTState K d) :
    (st.reduceZeroState χ).s = (0 : Fin 1) := rfl

@[simp]
theorem reduceZeroState_deg {K : Type*} [Field K] {d : ℕ}
    (χ : Multiplicative (Fin d → ℚ) →* Kˣ) (st : CTState K d) (x : Fin 1) :
    (st.reduceZeroState χ).deg x = st.deg st.s := rfl

@[simp]
theorem reduceZeroState_exp {K : Type*} [Field K] {d : ℕ}
    (χ : Multiplicative (Fin d → ℚ) →* Kˣ) (st : CTState K d) (x : Fin 1) :
    (st.reduceZeroState χ).exp x = st.exp st.s := rfl

@[simp]
theorem reduceZeroState_coeff {K : Type*} [Field K] {d : ℕ}
    (χ : Multiplicative (Fin d → ℚ) →* Kˣ) (st : CTState K d) :
    (st.reduceZeroState χ).coeff = st.reduceCoeff χ := rfl

@[simp]
theorem reduceZeroState_num {K : Type*} [Field K] {d : ℕ}
    (χ : Multiplicative (Fin d → ℚ) →* Kˣ) (st : CTState K d) :
    (st.reduceZeroState χ).num = st.num := rfl

/-- Active degree for the `k`-th element of `reduceActiveList`. -/
def reduceActiveDeg {K : Type*} {d : ℕ} (st : CTState K d)
    (k : Fin st.reduceActiveList.length) : ℕ :=
  (sremMod (st.deg st.reduceActiveList[k] : ℤ) (st.deg st.s)).2.natAbs

/-- Definitional expansion of `CTState.reduceActiveDeg`. -/
theorem reduceActiveDeg_def {K : Type*} {d : ℕ} (st : CTState K d)
    (k : Fin st.reduceActiveList.length) :
    st.reduceActiveDeg k =
      (sremMod (st.deg st.reduceActiveList[k] : ℤ) (st.deg st.s)).2.natAbs := by
  dsimp only [reduceActiveDeg]

/-- Active exponent for the `k`-th element of `reduceActiveList` (flipped if `c_j < 0`). -/
def reduceActiveExp {K : Type*} {d : ℕ} (st : CTState K d)
    (k : Fin st.reduceActiveList.length) : Fin d → ℚ :=
  let j := st.reduceActiveList[k]
  let p := sremMod (st.deg j : ℤ) (st.deg st.s)
  let β := st.exp j - (p.1 : ℚ) • st.exp st.s
  if p.2 < 0 then -β else β

/-- Definitional expansion of `CTState.reduceActiveExp`. -/
theorem reduceActiveExp_def {K : Type*} {d : ℕ} (st : CTState K d)
    (k : Fin st.reduceActiveList.length) :
    st.reduceActiveExp k =
      let j := st.reduceActiveList[k]
      let p := sremMod (st.deg j : ℤ) (st.deg st.s)
      let β := st.exp j - (p.1 : ℚ) • st.exp st.s
      if p.2 < 0 then -β else β := by
  dsimp only [reduceActiveExp]

/-- Total `X`-exponent shift from flipping negative `c_j < 0` denominator factors. -/
def reduceShiftR {K : Type*} {d : ℕ} (st : CTState K d) : ℤ :=
  ∑ k : Fin st.reduceActiveList.length,
    let c := (sremMod (st.deg st.reduceActiveList[k] : ℤ) (st.deg st.s)).2
    if c < 0 then -c else 0

/-- Definitional expansion of `CTState.reduceShiftR`. -/
theorem reduceShiftR_def {K : Type*} {d : ℕ} (st : CTState K d) :
    st.reduceShiftR = ∑ k : Fin st.reduceActiveList.length,
      let c := (sremMod (st.deg st.reduceActiveList[k] : ℤ) (st.deg st.s)).2
      if c < 0 then -c else 0 := by
  dsimp only [reduceShiftR]

/-- Total `z`-exponent shift from flipping negative `c_j < 0` denominator factors. -/
def reduceShiftM {K : Type*} {d : ℕ} (st : CTState K d) : Fin d → ℚ :=
  ∑ k : Fin st.reduceActiveList.length,
    let j := st.reduceActiveList[k]
    let p := sremMod (st.deg j : ℤ) (st.deg st.s)
    if p.2 < 0 then -(st.exp j - (p.1 : ℚ) • st.exp st.s) else 0

/-- Definitional expansion of `CTState.reduceShiftM`. -/
theorem reduceShiftM_def {K : Type*} {d : ℕ} (st : CTState K d) :
    st.reduceShiftM = ∑ k : Fin st.reduceActiveList.length,
      let j := st.reduceActiveList[k]
      let p := sremMod (st.deg j : ℤ) (st.deg st.s)
      if p.2 < 0 then -(st.exp j - (p.1 : ℚ) • st.exp st.s) else 0 := by
  dsimp only [reduceShiftM]

/-- Total sign factor from flipping negative `c_j < 0` denominator factors. -/
def reduceShiftSgn {K : Type*} [CommRing K] {d : ℕ} (st : CTState K d) : K :=
  ∏ k : Fin st.reduceActiveList.length,
    if (sremMod (st.deg st.reduceActiveList[k] : ℤ) (st.deg st.s)).2 < 0 then (-1 : K) else 1

/-- Definitional expansion of `CTState.reduceShiftSgn`. -/
theorem reduceShiftSgn_def {K : Type*} [CommRing K] {d : ℕ} (st : CTState K d) :
    st.reduceShiftSgn = ∏ k : Fin st.reduceActiveList.length,
      if (sremMod (st.deg st.reduceActiveList[k] : ℤ) (st.deg st.s)).2 < 0 then
        (-1 : K) else 1 := by
  dsimp only [reduceShiftSgn]

/-- Reduced and negated numerator polynomial (with `1 ≤ r' ≤ deg s`) for `reduceStep`
children. -/
def reduceNum {K : Type*} [CommRing K] {d : ℕ} (st : CTState K d) :
    List (ℤ × (Fin d → ℚ) × K) :=
  st.num.map fun p ↦
    let q := remMod (p.1 + st.reduceShiftR) (st.deg st.s)
    (q.2, p.2.1 + st.reduceShiftM - (q.1 : ℚ) • st.exp st.s, -(p.2.2 * st.reduceShiftSgn))

/-- Definitional expansion of `CTState.reduceNum`. -/
theorem reduceNum_def {K : Type*} [CommRing K] {d : ℕ} (st : CTState K d) :
    st.reduceNum = st.num.map fun p ↦
      let q := remMod (p.1 + st.reduceShiftR) (st.deg st.s)
      (q.2, p.2.1 + st.reduceShiftM - (q.1 : ℚ) • st.exp st.s, -(p.2.2 * st.reduceShiftSgn)) := by
  dsimp only [reduceNum]

/-- `i`-th child state produced by `reduceStep` when `reduceActiveList` is nonempty. -/
@[expose]
noncomputable def reduceChild {K : Type*} [Field K] {d : ℕ}
    (χ : Multiplicative (Fin d → ℚ) →* Kˣ) (st : CTState K d)
    (i : Fin st.reduceActiveList.length) : CTState K d where
  m := st.reduceActiveList.length + 1
  s := i.succ
  deg := Fin.cons (st.deg st.s) st.reduceActiveDeg
  exp := Fin.cons (st.exp st.s) st.reduceActiveExp
  coeff := st.reduceCoeff χ
  num := st.reduceNum

@[simp]
theorem reduceChild_m {K : Type*} [Field K] {d : ℕ}
    (χ : Multiplicative (Fin d → ℚ) →* Kˣ) (st : CTState K d)
    (i : Fin st.reduceActiveList.length) :
    (st.reduceChild χ i).m = st.reduceActiveList.length + 1 := rfl

@[simp]
theorem reduceChild_s {K : Type*} [Field K] {d : ℕ}
    (χ : Multiplicative (Fin d → ℚ) →* Kˣ) (st : CTState K d)
    (i : Fin st.reduceActiveList.length) :
    (st.reduceChild χ i).s = i.succ := rfl

@[simp]
theorem reduceChild_deg {K : Type*} [Field K] {d : ℕ}
    (χ : Multiplicative (Fin d → ℚ) →* Kˣ) (st : CTState K d)
    (i : Fin st.reduceActiveList.length) :
    (st.reduceChild χ i).deg = Fin.cons (st.deg st.s) st.reduceActiveDeg := rfl

@[simp]
theorem reduceChild_exp {K : Type*} [Field K] {d : ℕ}
    (χ : Multiplicative (Fin d → ℚ) →* Kˣ) (st : CTState K d)
    (i : Fin st.reduceActiveList.length) :
    (st.reduceChild χ i).exp = Fin.cons (st.exp st.s) st.reduceActiveExp := rfl

@[simp]
theorem reduceChild_coeff {K : Type*} [Field K] {d : ℕ}
    (χ : Multiplicative (Fin d → ℚ) →* Kˣ) (st : CTState K d)
    (i : Fin st.reduceActiveList.length) :
    (st.reduceChild χ i).coeff = st.reduceCoeff χ := rfl

/-- Numerator list of `CTState.reduceChild`. -/
theorem reduceChild_num {K : Type*} [Field K] {d : ℕ}
    (χ : Multiplicative (Fin d → ℚ) →* Kˣ) (st : CTState K d)
    (i : Fin st.reduceActiveList.length) :
    (st.reduceChild χ i).num = st.reduceNum := rfl

/-- Child state produced by Xin–Zhang key transformation with nonzero multiplier `u`. -/
@[expose]
def keyChild {K : Type*} [Ring K] {d : ℕ} (st : CTState K d) (u : ℤ) : CTState K d where
  m := st.m
  s := st.s
  deg := fun j ↦ if j = st.s then st.deg j else st.deg j * u.natAbs
  exp := fun j ↦
    if j = st.s then (u : ℚ)⁻¹ • st.exp j else if u < 0 then -st.exp j else st.exp j
  coeff := st.coeff
  num :=
    if u < 0 then
      let sr : ℤ := ∑ j ∈ Finset.univ.erase st.s, (st.deg j * u.natAbs : ℤ)
      let sm : Fin d → ℚ := -∑ j ∈ Finset.univ.erase st.s, st.exp j
      let sgn : K := (-1 : K) ^ (Finset.univ.erase st.s).card
      st.num.map fun p ↦ (p.1 * u + sr, p.2.1 + sm, p.2.2 * sgn)
    else st.num.map fun p ↦ (p.1 * u, p.2.1, p.2.2)

@[simp]
theorem keyChild_m {K : Type*} [Ring K] {d : ℕ} (st : CTState K d) (u : ℤ) :
    (st.keyChild u).m = st.m := rfl

@[simp]
theorem keyChild_s {K : Type*} [Ring K] {d : ℕ} (st : CTState K d) (u : ℤ) :
    (st.keyChild u).s = st.s := rfl

@[simp]
theorem keyChild_deg {K : Type*} [Ring K] {d : ℕ} (st : CTState K d) (u : ℤ) (j : Fin st.m) :
    (st.keyChild u).deg j = if j = st.s then st.deg j else st.deg j * u.natAbs := rfl

@[simp]
theorem keyChild_exp {K : Type*} [Ring K] {d : ℕ} (st : CTState K d) (u : ℤ) (j : Fin st.m) :
    (st.keyChild u).exp j =
      if j = st.s then (u : ℚ)⁻¹ • st.exp j else if u < 0 then -st.exp j else st.exp j := rfl

@[simp]
theorem keyChild_coeff {K : Type*} [Ring K] {d : ℕ} (st : CTState K d) (u : ℤ) :
    (st.keyChild u).coeff = st.coeff := rfl

/-- Numerator list of `CTState.keyChild`. -/
theorem keyChild_num {K : Type*} [Ring K] {d : ℕ} (st : CTState K d) (u : ℤ) :
    (st.keyChild u).num =
      if u < 0 then
        let sr : ℤ := ∑ j ∈ Finset.univ.erase st.s, (st.deg j * u.natAbs : ℤ)
        let sm : Fin d → ℚ := -∑ j ∈ Finset.univ.erase st.s, st.exp j
        let sgn : K := (-1 : K) ^ (Finset.univ.erase st.s).card
        st.num.map fun p ↦ (p.1 * u + sr, p.2.1 + sm, p.2.2 * sgn)
      else st.num.map fun p ↦ (p.1 * u, p.2.1, p.2.2) := rfl

end CTState

section StructuralLemmas

private lemma list_map_prod {α M : Type*} [CommMonoid M] (L : List α) (f : α → M) :
    (L.map f).prod = ∏ k : Fin L.length, f L[k] := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.prod_cons, ih]
    exact (Fin.prod_univ_succ fun k : Fin (xs.length + 1) ↦ f (x :: xs)[k]).symm

namespace CTState

/-- `CTState.reduceActiveList` contains no duplicate indices. -/
theorem reduceActiveList_nodup {K : Type*} {d : ℕ} (st : CTState K d) :
    st.reduceActiveList.Nodup := (List.nodup_finRange st.m).filter _

/-- `CTState.reduceZeroList` contains no duplicate indices. -/
theorem reduceZeroList_nodup {K : Type*} {d : ℕ} (st : CTState K d) :
    st.reduceZeroList.Nodup := (List.nodup_finRange st.m).filter _

@[simp]
theorem mem_reduceActiveList_iff {K : Type*} {d : ℕ} {st : CTState K d} {j : Fin st.m} :
    j ∈ st.reduceActiveList ↔ j ≠ st.s ∧ (sremMod (st.deg j : ℤ) (st.deg st.s)).2 ≠ 0 := by
  simp [reduceActiveList]

@[simp]
theorem mem_reduceZeroList_iff {K : Type*} {d : ℕ} {st : CTState K d} {j : Fin st.m} :
    j ∈ st.reduceZeroList ↔ j ≠ st.s ∧ (sremMod (st.deg j : ℤ) (st.deg st.s)).2 = 0 := by
  simp [reduceZeroList]

/-- At most `st.m - 1` indices remain active after reducing modulo `deg st.s`. -/
theorem reduceActiveList_length_le {K : Type*} {d : ℕ} (st : CTState K d) :
    st.reduceActiveList.length ≤ st.m - 1 := by
  classical
  rw [← List.toFinset_card_of_nodup st.reduceActiveList_nodup]
  exact (Finset.card_le_card fun j hj ↦ Finset.mem_erase.mpr
    ⟨(mem_reduceActiveList_iff.mp (List.mem_toFinset.mp hj)).1, Finset.mem_univ j⟩).trans (by simp)

/-- Product over `Finset.univ.erase st.s` splits into `reduceZeroList` and `reduceActiveList`. -/
theorem prod_erase_eq_zeroList_mul_activeList {K : Type*} {d : ℕ} {M : Type*}
    [CommMonoid M] (st : CTState K d) (f : Fin st.m → M) :
    ∏ j ∈ Finset.univ.erase st.s, f j = (st.reduceZeroList.map f).prod *
      ∏ k : Fin st.reduceActiveList.length, f st.reduceActiveList[k] := by
  classical
  have hpart :
      Finset.univ.erase st.s = st.reduceZeroList.toFinset ∪ st.reduceActiveList.toFinset := by
    ext j
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
      List.mem_toFinset, mem_reduceZeroList_iff, mem_reduceActiveList_iff]
    tauto
  have hdisj : Disjoint st.reduceZeroList.toFinset st.reduceActiveList.toFinset := by
    rw [Finset.disjoint_left]
    intro j hj1 hj2
    exact (mem_reduceActiveList_iff.mp (List.mem_toFinset.mp hj2)).2
      (mem_reduceZeroList_iff.mp (List.mem_toFinset.mp hj1)).2
  rw [hpart, Finset.prod_union hdisj, List.prod_toFinset f st.reduceZeroList_nodup,
    List.prod_toFinset f st.reduceActiveList_nodup, list_map_prod st.reduceActiveList]

/-- Positivity of degrees is preserved by `CTState.reduceZeroState`. -/
theorem reduceZeroState_deg_pos {K : Type*} [Field K] {d : ℕ}
    (χ : Multiplicative (Fin d → ℚ) →* Kˣ) {st : CTState K d} (hdeg : ∀ j, 0 < st.deg j) :
    ∀ x, 0 < (st.reduceZeroState χ).deg x := fun _ ↦ hdeg st.s

/-- Positivity of degrees is preserved by `CTState.reduceChild`. -/
theorem reduceChild_deg_pos {K : Type*} [Field K] {d : ℕ}
    (χ : Multiplicative (Fin d → ℚ) →* Kˣ) {st : CTState K d} (hdeg : ∀ j, 0 < st.deg j)
    (i : Fin st.reduceActiveList.length) : ∀ x, 0 < (st.reduceChild χ i).deg x := fun x ↦ by
  cases x using Fin.cases with
  | zero => exact hdeg st.s
  | succ k => exact Int.natAbs_pos.mpr (mem_reduceActiveList_iff.mp (List.getElem_mem k.2)).2

/-- Positivity of degrees is preserved by `CTState.keyChild` for nonzero `u`. -/
theorem keyChild_deg_pos {K : Type*} [Ring K] {d : ℕ} {st : CTState K d}
    (hdeg : ∀ j, 0 < st.deg j) {u : ℤ} (hu : u ≠ 0) :
    ∀ j, 0 < (st.keyChild u).deg j := fun j ↦ by
  dsimp [keyChild]
  split_ifs <;> [exact hdeg j; exact Nat.mul_pos (hdeg j) (Int.natAbs_pos.mpr hu)]

/-- `ℚ`-linear independence of exponents is preserved by `CTState.reduceZeroState`. -/
theorem linearIndependent_reduceZeroState {K : Type*} [Field K] {d : ℕ}
    (χ : Multiplicative (Fin d → ℚ) →* Kˣ) {st : CTState K d}
    (hlin : LinearIndependent ℚ st.exp) : LinearIndependent ℚ (st.reduceZeroState χ).exp := by
  change LinearIndependent ℚ (fun _ : Fin 1 ↦ st.exp st.s)
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  rw [Fin.sum_univ_one] at hg
  simpa [Fin.eq_zero i] using (smul_eq_zero.mp hg).resolve_right (hlin.ne_zero st.s)

/-- `ℚ`-linear independence of exponents is preserved by `CTState.reduceChild`. -/
theorem linearIndependent_reduceChild {K : Type*} [Field K] {d : ℕ}
    (χ : Multiplicative (Fin d → ℚ) →* Kˣ) {st : CTState K d}
    (hlin : LinearIndependent ℚ st.exp) (i : Fin st.reduceActiveList.length) :
    LinearIndependent ℚ (st.reduceChild χ i).exp := by
  let A := st.reduceActiveList
  let e : Fin (A.length + 1) → Fin st.m := Fin.cons st.s (A[·])
  have he : Function.Injective e := fun x y hxy ↦ by
    cases x using Fin.cases <;> cases y using Fin.cases
    · rfl
    · rename_i k
      exact ((mem_reduceActiveList_iff.mp (List.getElem_mem k.2)).1
        (by simpa [e] using hxy.symm)).elim
    · rename_i k
      exact ((mem_reduceActiveList_iff.mp (List.getElem_mem k.2)).1
        (by simpa [e] using hxy)).elim
    · exact congrArg Fin.succ (Fin.ext (st.reduceActiveList_nodup.getElem_inj_iff.mp
        (by simpa [e] using hxy)))
  have hcomp := hlin.comp e he
  change LinearIndependent ℚ (Fin.cons (st.exp st.s) st.reduceActiveExp :
    Fin (A.length + 1) → Fin d → ℚ)
  rw [Fintype.linearIndependent_iff] at hcomp ⊢
  intro g hg
  rw [Fin.sum_univ_succ] at hg
  let ε : Fin A.length → ℚ := fun k ↦
    if (sremMod (st.deg A[k] : ℤ) (st.deg st.s)).2 < 0 then -1 else 1
  let ℓ : Fin A.length → ℚ := fun k ↦ ((sremMod (st.deg A[k] : ℤ) (st.deg st.s)).1 : ℚ)
  have hexp_k : ∀ k : Fin A.length,
      (Fin.cons (st.exp st.s) st.reduceActiveExp : Fin (A.length + 1) → Fin d → ℚ) k.succ =
        ε k • (st.exp A[k] - ℓ k • st.exp st.s) := fun k ↦ by
    rw [Fin.cons_succ]
    dsimp [reduceActiveExp, ε, ℓ, A]
    split_ifs <;> [rw [neg_one_smul, sub_eq_add_neg, neg_add, neg_neg, add_comm]; rw [one_smul]]
  let g' : Fin (A.length + 1) → ℚ :=
    Fin.cons (g 0 - ∑ k : Fin A.length, g k.succ * ε k * ℓ k) (fun k ↦ g k.succ * ε k)
  have hzero := hcomp g' (by
    rw [Fin.sum_univ_succ, ← hg, Fin.cons_zero]
    simp only [g', hexp_k, smul_sub, smul_smul, Finset.sum_sub_distrib, ← Finset.sum_smul, sub_smul,
      mul_assoc, e, Fin.cons_zero, Fin.cons_succ, Function.comp_apply]
    abel)
  have hk0 : ∀ k : Fin A.length, g k.succ = 0 := fun k ↦
    (mul_eq_zero.mp (by simpa [g'] using hzero k.succ)).resolve_right
      (by dsimp [ε]; split_ifs <;> norm_num)
  intro x
  cases x using Fin.cases with
  | zero => simpa [g', hk0] using hzero 0
  | succ k => exact hk0 k

/-- `ℚ`-linear independence of exponents is preserved by `CTState.keyChild` for nonzero `u`. -/
theorem linearIndependent_keyChild {K : Type*} [Ring K] {d : ℕ} {st : CTState K d}
    (hlin : LinearIndependent ℚ st.exp) {u : ℤ} (hu : u ≠ 0) :
    LinearIndependent ℚ (st.keyChild u).exp := by
  let sc : Fin st.m → ℚ := fun j ↦ if j = st.s then (u : ℚ)⁻¹ else if u < 0 then -1 else 1
  have hsc : ∀ j, sc j ≠ 0 := fun j ↦ by
    dsimp [sc]
    split_ifs <;> [exact inv_ne_zero (Int.cast_ne_zero.mpr hu); norm_num; norm_num]
  rw [Fintype.linearIndependent_iff] at hlin ⊢
  intro g hg j
  have hexp : ∀ r, (st.keyChild u).exp r = sc r • st.exp r := fun r ↦ by
    dsimp [keyChild, sc]
    split_ifs <;> simp
  simp_rw [hexp, smul_smul] at hg
  exact (mul_eq_zero.mp (hlin (fun r ↦ g r * sc r) hg j)).resolve_right (hsc j)

end CTState
end StructuralLemmas
end StateDefs

section Trees

/-- Concrete tree of `rem*`/`srem*` partial-fraction reductions (`reduceStep`), Xin–Zhang key
transformations (`keyStep`), and base rational-function leaves (`leafBase`). -/
inductive ReductionTree (K : Type*) (d : ℕ) where
  | leafBase (term : RatFuncTerm K d)
  | reduceStep (children : List (ReductionTree K d))
  | keyStep (u : ℤ) (child : ReductionTree K d)

namespace ReductionTree

/-- Number of rational-function leaves produced by a `ReductionTree`. -/
def termCount {K : Type*} {d : ℕ} : ReductionTree K d → ℕ
  | .leafBase _ => 1
  | .reduceStep children => (children.map termCount).sum
  | .keyStep _ child => child.termCount

@[simp]
theorem termCount_leafBase {K : Type*} {d : ℕ} (t : RatFuncTerm K d) :
    (leafBase t).termCount = 1 := by simp [termCount]

@[simp]
theorem termCount_reduceStep {K : Type*} {d : ℕ} (cs : List (ReductionTree K d)) :
    (reduceStep cs).termCount = (cs.map termCount).sum := by simp [termCount]

@[simp]
theorem termCount_keyStep {K : Type*} {d : ℕ} (u : ℤ) (c : ReductionTree K d) :
    (keyStep u c).termCount = c.termCount := by simp [termCount]

/-- Predicate confirming that a `ReductionTree` uses only unit multipliers (`u = 1` on every
`keyStep`), corresponding to strategy `h = 1` (`f^1`) in `main.tex` line 601. -/
def UnitMultiplier {K : Type*} {d : ℕ} : ReductionTree K d → Prop
  | .leafBase _ => True
  | .reduceStep children => ∀ c ∈ children, c.UnitMultiplier
  | .keyStep u child => u = 1 ∧ child.UnitMultiplier

@[simp]
theorem unitMultiplier_leafBase {K : Type*} {d : ℕ} (t : RatFuncTerm K d) :
    (leafBase t).UnitMultiplier := by simp [UnitMultiplier]

@[simp]
theorem unitMultiplier_reduceStep {K : Type*} {d : ℕ} (cs : List (ReductionTree K d)) :
    (reduceStep cs).UnitMultiplier ↔ ∀ c ∈ cs, c.UnitMultiplier := by simp [UnitMultiplier]

@[simp]
theorem unitMultiplier_keyStep {K : Type*} {d : ℕ} (u : ℤ) (c : ReductionTree K d) :
    (keyStep u c).UnitMultiplier ↔ u = 1 ∧ c.UnitMultiplier := by simp [UnitMultiplier]

/-- Evaluates the sum of all leaf rational functions in `K` via character `χ`. -/
noncomputable def evalLeaves {K : Type*} [Field K] {d : ℕ}
    (χ : Multiplicative (Fin d → ℚ) →* Kˣ) : ReductionTree K d → K
  | .leafBase t => t.eval χ
  | .reduceStep children => (children.map (evalLeaves χ)).sum
  | .keyStep _ child => child.evalLeaves χ

@[simp]
theorem evalLeaves_leafBase {K : Type*} [Field K] {d : ℕ}
    (χ : Multiplicative (Fin d → ℚ) →* Kˣ) (t : RatFuncTerm K d) :
    (leafBase t).evalLeaves χ = t.eval χ := by simp [evalLeaves]

@[simp]
theorem evalLeaves_reduceStep {K : Type*} [Field K] {d : ℕ}
    (χ : Multiplicative (Fin d → ℚ) →* Kˣ) (cs : List (ReductionTree K d)) :
    (reduceStep cs).evalLeaves χ = (cs.map (evalLeaves χ)).sum := by simp [evalLeaves]

@[simp]
theorem evalLeaves_keyStep {K : Type*} [Field K] {d : ℕ}
    (χ : Multiplicative (Fin d → ℚ) →* Kˣ) (u : ℤ) (c : ReductionTree K d) :
    (keyStep u c).evalLeaves χ = c.evalLeaves χ := by simp [evalLeaves]

/-- Inductive validity predicate verifying that every node of a `ReductionTree` matches the
exact `CTState` transitions under `χ`, positive degrees, and `ℚ`-linear independence. -/
inductive Valid {K : Type*} [Field K] {d : ℕ} (χ : Multiplicative (Fin d → ℚ) →* Kˣ) :
    CTState K d → ReductionTree K d → Prop where
  | leafBase {st : CTState K d} (hdeg : ∀ j, 0 < st.deg j) (hlin : LinearIndependent ℚ st.exp)
      (h : st.deg st.s = 1 ∨ st.m = 1) : Valid χ st (.leafBase st.baseLeaf)
  | reduceStepZero {st : CTState K d} (hm : 2 ≤ st.m) (hdeg : ∀ j, 0 < st.deg j)
      (hlin : LinearIndependent ℚ st.exp) (hactive : st.reduceActiveList = [])
      {child : ReductionTree K d} (hchild : Valid χ (st.reduceZeroState χ) child) :
      Valid χ st (.reduceStep [child])
  | reduceStepBranch {st : CTState K d} (hm : 2 ≤ st.m) (hdeg : ∀ j, 0 < st.deg j)
      (hlin : LinearIndependent ℚ st.exp) (hactive : st.reduceActiveList ≠ [])
      {children : List (ReductionTree K d)} (hlen : children.length = st.reduceActiveList.length)
      (hchildren : ∀ i : Fin st.reduceActiveList.length,
        Valid χ (st.reduceChild χ i) (children[i.1]'(hlen.symm ▸ i.2))) :
      Valid χ st (.reduceStep children)
  | keyStep {st : CTState K d} (hdeg : ∀ j, 0 < st.deg j) (hlin : LinearIndependent ℚ st.exp)
      {u : ℤ} (hu : u ≠ 0) (hcop : Nat.Coprime u.natAbs (st.deg st.s))
      {child : ReductionTree K d} (hchild : Valid χ (st.keyChild u) child) :
      Valid χ st (.keyStep u child)

/-- Every valid `ReductionTree` state has strictly positive denominator degrees. -/
theorem Valid.deg_pos {K : Type*} [Field K] {d : ℕ} {χ : Multiplicative (Fin d → ℚ) →* Kˣ}
    {st : CTState K d} {t : ReductionTree K d} (h : Valid χ st t) : ∀ j, 0 < st.deg j := by
  cases h <;> assumption

/-- Every valid `ReductionTree` state has `ℚ`-linearly independent denominator exponent vectors. -/
theorem Valid.linearIndependent {K : Type*} [Field K] {d : ℕ}
    {χ : Multiplicative (Fin d → ℚ) →* Kˣ} {st : CTState K d} {t : ReductionTree K d}
    (h : Valid χ st t) : LinearIndependent ℚ st.exp := by
  cases h <;> assumption

end ReductionTree

end Trees

end Papers.arxiv_2406_18955
