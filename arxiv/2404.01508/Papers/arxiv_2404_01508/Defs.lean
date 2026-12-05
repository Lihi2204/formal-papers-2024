module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miguel Angel Lopez, "A Complete Congruence
   System for the Erdos-Straus Conjecture", arXiv:2404.01508, https://arxiv.org/abs/2404.01508.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Diophantine.ErdosStraus.Defs
public import PaperLib.NumberTheory.Diophantine.ErdosStraus.JacobiObstruction
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Definitions, Solution Types, Polynomials, and Mod-24 Squares for arXiv:2404.01508

Foundational predicates, algebraic normal forms, polynomial families, modular congruence
conjectures, and modulo-$24$ square congruences formalizing the definitions and opening structural
results of Miguel Ángel López, *A Complete Congruence System for the Erdős–Straus Conjecture*
(`arXiv:2404.01508`). All declarations in this module are proved under standard Lean axioms.

## Main declarations

- `IsTypeATriple`, `HasTypeA`, `IsTypeBTriple`, `HasTypeB`, `IsTypeCTriple`, `HasTypeC`:
  solution-type predicates `(du, dv, duv)`, `(duv, dua, dva)`, and `(uv, uwn, vwn)` together with
  `_def` / `@[simp, grind =] _iff` APIs, projections, `swap_uv` symmetries, and cleared-equation
  equivalences (`isTypeATriple_iff_eq`, `isTypeBTriple_iff_eq`, `isTypeCTriple_iff_eq`).
- `IsTypeATriple.mul_left`, `HasTypeA.mul_left`, `not_isErdosStrausTypeIISol_mul_of_one_lt`:
  positive-multiple closure of Type A solutions and failure of the Type II coprimality condition
  when `1 < m`.
- `PaperConjectureOne`, `PaperConjectureTwo`, `paperConjectureOne_iff_intModEq`,
  `paperConjectureTwo_iff_intModEq`: the two modular congruence system conjectures as explicit
  `Prop` predicates with divisibility and integer-congruence equivalences.
- `polyP`, `polyQ`, `polyR`, `polyS`, `polyS_eq`, `polyR_one_right`, `polyR_one_left`,
  `polyQ_sub_polyP`, `polyP_eq_polyQ_iff`, `polyP_eq_polyQ_iff_of_nonneg`, `polyS_sub_polyP`,
  `polyP_emod_four`, `polyQ_emod_four`, `polyR_emod_four`, `polyS_emod_four`, `pos_of_polyP_pos`,
  `pos_of_polyQ_pos`, `pos_of_polyR_pos`, `pos_of_polyS_pos`: the paper's four polynomial
  families, specialization identities, difference factorizations, residue modulo $4$, and
  positivity-forcing lemmas.
- `sq_modEq_eight_of_odd`, `sq_modEq_twenty_four_of_odd_not_dvd_three`,
  `prime_sq_modEq_twenty_four`: odd squares modulo $8$ and squares modulo $24$ for odd integers
  $n \ge 5$ with $3 \nmid n$ and primes $p > 3$.
- `isTypeATriple_five`, `isTypeBTriple_five`, `isTypeCTriple_five`: joint non-vacuity checks at
  `n = 5`.

## Source correspondence

- `main.tex`:
  - Definition 3 (lines 87–89) & line 104: `IsTypeATriple`, `HasTypeA`, `IsTypeATriple.mul_left`,
    `HasTypeA.mul_left`, `not_isErdosStrausTypeIISol_mul_of_one_lt`.
  - Theorem 3 (`\label{T3}`, lines 93–96) & Conway–Guy remark (line 102):
    `sq_modEq_eight_of_odd`, `sq_modEq_twenty_four_of_odd_not_dvd_three`,
    `prime_sq_modEq_twenty_four`.
  - Definition 4 (lines 110–112): `IsTypeBTriple`, `HasTypeB`.
  - Conjecture 1 (lines 176–178): `PaperConjectureOne`.
  - Theorem 8 (`\label{T8}`, lines 194–202) & Remarks 1–2 (lines 220–232): `polyP`, `polyQ`,
    `polyR`, `polyR_one_right`, `polyR_one_left`, `polyQ_sub_polyP`, `polyP_eq_polyQ_iff`,
    `polyP_eq_polyQ_iff_of_nonneg`.
  - Appendix I (`\label{T9}`, lines 300–313, 331–335): `IsTypeCTriple`, `HasTypeC`,
    `PaperConjectureTwo`, `polyS`, `polyS_eq`, `polyS_sub_polyP`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_01508

open Nat PaperLib

/-! ### 1. Solution Type Predicates (Types A, B, C) and Scaling -/

/-- A triple `(d, u, v)` of positive natural numbers is a **Type A triple** for `a` when
`(d * u, d * v, d * u * v)` is an Erdős–Straus solution for `a`. -/
def IsTypeATriple (a d u v : ℕ) : Prop :=
  0 < d ∧ 0 < u ∧ 0 < v ∧ Nat.IsErdosStrausSol a (d * u) (d * v) (d * u * v)

theorem isTypeATriple_def (a d u v : ℕ) :
    IsTypeATriple a d u v =
      (0 < d ∧ 0 < u ∧ 0 < v ∧ Nat.IsErdosStrausSol a (d * u) (d * v) (d * u * v)) :=
  propext Iff.rfl

@[simp, grind =]
theorem isTypeATriple_iff {a d u v : ℕ} :
    IsTypeATriple a d u v ↔
      0 < d ∧ 0 < u ∧ 0 < v ∧ Nat.IsErdosStrausSol a (d * u) (d * v) (d * u * v) := Iff.rfl

theorem IsTypeATriple.pos_d {a d u v : ℕ} (h : IsTypeATriple a d u v) : 0 < d := h.1
theorem IsTypeATriple.pos_u {a d u v : ℕ} (h : IsTypeATriple a d u v) : 0 < u := h.2.1
theorem IsTypeATriple.pos_v {a d u v : ℕ} (h : IsTypeATriple a d u v) : 0 < v := h.2.2.1
theorem IsTypeATriple.sol {a d u v : ℕ} (h : IsTypeATriple a d u v) :
    Nat.IsErdosStrausSol a (d * u) (d * v) (d * u * v) := h.2.2.2
theorem IsTypeATriple.pos_a {a d u v : ℕ} (h : IsTypeATriple a d u v) : 0 < a := h.sol.pos_n
theorem IsTypeATriple.hasThreeTermEgyptianRep {a d u v : ℕ} (h : IsTypeATriple a d u v) :
    Nat.HasThreeTermEgyptianRep 4 a := h.sol.hasThreeTermEgyptianRep

/-- Existence of a Type A Erdős–Straus solution for `a`. -/
def HasTypeA (a : ℕ) : Prop := ∃ d u v : ℕ, IsTypeATriple a d u v

theorem hasTypeA_def (a : ℕ) :
    HasTypeA a = (∃ d u v : ℕ, IsTypeATriple a d u v) := propext Iff.rfl

@[simp, grind =]
theorem hasTypeA_iff {a : ℕ} : HasTypeA a ↔ ∃ d u v : ℕ, IsTypeATriple a d u v := Iff.rfl

theorem IsTypeATriple.hasTypeA {a d u v : ℕ} (h : IsTypeATriple a d u v) : HasTypeA a :=
  ⟨d, u, v, h⟩
theorem HasTypeA.hasThreeTermEgyptianRep {a : ℕ} : HasTypeA a → Nat.HasThreeTermEgyptianRep 4 a :=
  fun ⟨_, _, _, h⟩ ↦ h.hasThreeTermEgyptianRep
theorem HasTypeA.pos {a : ℕ} : HasTypeA a → 0 < a := fun ⟨_, _, _, h⟩ ↦ h.pos_a

/-- Swapping `u` and `v` preserves `IsTypeATriple`. -/
theorem IsTypeATriple.swap_uv {a d u v : ℕ} (h : IsTypeATriple a d u v) : IsTypeATriple a d v u :=
  ⟨h.pos_d, h.pos_v, h.pos_u, by simpa only [Nat.mul_right_comm d u v] using h.sol.swap_xy⟩

/-- Cleared-equation characterization `4 * d * u * v = a * (1 + u + v)` for `IsTypeATriple`. -/
theorem isTypeATriple_iff_eq {a d u v : ℕ} :
    IsTypeATriple a d u v ↔ 0 < a ∧ 0 < d ∧ 0 < u ∧ 0 < v ∧ 4 * d * u * v = a * (1 + u + v) := by
  rw [isTypeATriple_iff, Nat.isErdosStrausSol_iff]
  refine ⟨fun ⟨hd, hu, hv, ha, _, _, _, heq⟩ ↦ ⟨ha, hd, hu, hv,
      Nat.eq_of_mul_eq_mul_left (by positivity : 0 < d * d * u * v) ?_⟩,
    fun ⟨ha, hd, hu, hv, heq⟩ ↦ ⟨hd, hu, hv, ha, Nat.mul_pos hd hu, Nat.mul_pos hd hv,
      Nat.mul_pos (Nat.mul_pos hd hu) hv, ?_⟩⟩
  · calc d * d * u * v * (4 * d * u * v) = 4 * (d * u) * (d * v) * (d * u * v) := by ring
      _ = a * ((d * u) * (d * v) + (d * u) * (d * u * v) + (d * v) * (d * u * v)) := heq
      _ = d * d * u * v * (a * (1 + u + v)) := by ring
  · calc 4 * (d * u) * (d * v) * (d * u * v) = d * d * u * v * (4 * d * u * v) := by ring
      _ = d * d * u * v * (a * (1 + u + v)) := by rw [heq]
      _ = a * ((d * u) * (d * v) + (d * u) * (d * u * v) + (d * v) * (d * u * v)) := by ring

/-- A triple `(d, u, v)` of positive natural numbers is a **Type B triple** for `a` when
`(d * u * v, d * u * a, d * v * a)` is an Erdős–Straus solution for `a`. -/
def IsTypeBTriple (a d u v : ℕ) : Prop :=
  0 < d ∧ 0 < u ∧ 0 < v ∧ Nat.IsErdosStrausSol a (d * u * v) (d * u * a) (d * v * a)

theorem isTypeBTriple_def (a d u v : ℕ) :
    IsTypeBTriple a d u v =
      (0 < d ∧ 0 < u ∧ 0 < v ∧ Nat.IsErdosStrausSol a (d * u * v) (d * u * a) (d * v * a)) :=
  propext Iff.rfl

@[simp, grind =]
theorem isTypeBTriple_iff {a d u v : ℕ} :
    IsTypeBTriple a d u v ↔
      0 < d ∧ 0 < u ∧ 0 < v ∧ Nat.IsErdosStrausSol a (d * u * v) (d * u * a) (d * v * a) := Iff.rfl

theorem IsTypeBTriple.pos_d {a d u v : ℕ} (h : IsTypeBTriple a d u v) : 0 < d := h.1
theorem IsTypeBTriple.pos_u {a d u v : ℕ} (h : IsTypeBTriple a d u v) : 0 < u := h.2.1
theorem IsTypeBTriple.pos_v {a d u v : ℕ} (h : IsTypeBTriple a d u v) : 0 < v := h.2.2.1
theorem IsTypeBTriple.sol {a d u v : ℕ} (h : IsTypeBTriple a d u v) :
    Nat.IsErdosStrausSol a (d * u * v) (d * u * a) (d * v * a) := h.2.2.2
theorem IsTypeBTriple.pos_a {a d u v : ℕ} (h : IsTypeBTriple a d u v) : 0 < a := h.sol.pos_n
theorem IsTypeBTriple.hasThreeTermEgyptianRep {a d u v : ℕ} (h : IsTypeBTriple a d u v) :
    Nat.HasThreeTermEgyptianRep 4 a := h.sol.hasThreeTermEgyptianRep

/-- Existence of a Type B Erdős–Straus solution for `a`. -/
def HasTypeB (a : ℕ) : Prop := ∃ d u v : ℕ, IsTypeBTriple a d u v

theorem hasTypeB_def (a : ℕ) :
    HasTypeB a = (∃ d u v : ℕ, IsTypeBTriple a d u v) := propext Iff.rfl

@[simp, grind =]
theorem hasTypeB_iff {a : ℕ} : HasTypeB a ↔ ∃ d u v : ℕ, IsTypeBTriple a d u v := Iff.rfl

theorem IsTypeBTriple.hasTypeB {a d u v : ℕ} (h : IsTypeBTriple a d u v) : HasTypeB a :=
  ⟨d, u, v, h⟩
theorem HasTypeB.hasThreeTermEgyptianRep {a : ℕ} : HasTypeB a → Nat.HasThreeTermEgyptianRep 4 a :=
  fun ⟨_, _, _, h⟩ ↦ h.hasThreeTermEgyptianRep
theorem HasTypeB.pos {a : ℕ} : HasTypeB a → 0 < a := fun ⟨_, _, _, h⟩ ↦ h.pos_a

/-- Swapping `u` and `v` preserves `IsTypeBTriple`. -/
theorem IsTypeBTriple.swap_uv {a d u v : ℕ} (h : IsTypeBTriple a d u v) : IsTypeBTriple a d v u :=
  ⟨h.pos_d, h.pos_v, h.pos_u, by simpa only [Nat.mul_right_comm d u v] using h.sol.swap_yz⟩

/-- Cleared-equation characterization `4 * d * u * v = a + u + v` for `IsTypeBTriple`. -/
theorem isTypeBTriple_iff_eq {a d u v : ℕ} :
    IsTypeBTriple a d u v ↔ 0 < a ∧ 0 < d ∧ 0 < u ∧ 0 < v ∧ 4 * d * u * v = a + u + v := by
  rw [isTypeBTriple_iff, Nat.isErdosStrausSol_iff]
  refine ⟨fun ⟨hd, hu, hv, ha, _, _, _, heq⟩ ↦ ⟨ha, hd, hu, hv,
      Nat.eq_of_mul_eq_mul_left (by positivity : 0 < d * d * u * v * a * a) ?_⟩,
    fun ⟨ha, hd, hu, hv, heq⟩ ↦ ⟨hd, hu, hv, ha, Nat.mul_pos (Nat.mul_pos hd hu) hv,
      Nat.mul_pos (Nat.mul_pos hd hu) ha, Nat.mul_pos (Nat.mul_pos hd hv) ha, ?_⟩⟩
  · calc d * d * u * v * a * a * (4 * d * u * v)
        = 4 * (d * u * v) * (d * u * a) * (d * v * a) := by ring
      _ = a * ((d * u * v) * (d * u * a) + (d * u * v) * (d * v * a) +
            (d * u * a) * (d * v * a)) := heq
      _ = d * d * u * v * a * a * (a + u + v) := by ring
  · calc 4 * (d * u * v) * (d * u * a) * (d * v * a)
        = d * d * u * v * a * a * (4 * d * u * v) := by ring
      _ = d * d * u * v * a * a * (a + u + v) := by rw [heq]
      _ = a * ((d * u * v) * (d * u * a) + (d * u * v) * (d * v * a) +
            (d * u * a) * (d * v * a)) := by ring

/-- A triple `(u, v, w)` of positive natural numbers is a **Type C triple** for `n` when
`(u * v, u * w * n, v * w * n)` is an Erdős–Straus solution for `n`. -/
def IsTypeCTriple (n u v w : ℕ) : Prop :=
  0 < u ∧ 0 < v ∧ 0 < w ∧ Nat.IsErdosStrausSol n (u * v) (u * w * n) (v * w * n)

theorem isTypeCTriple_def (n u v w : ℕ) :
    IsTypeCTriple n u v w =
      (0 < u ∧ 0 < v ∧ 0 < w ∧ Nat.IsErdosStrausSol n (u * v) (u * w * n) (v * w * n)) :=
  propext Iff.rfl

@[simp, grind =]
theorem isTypeCTriple_iff {n u v w : ℕ} :
    IsTypeCTriple n u v w ↔
      0 < u ∧ 0 < v ∧ 0 < w ∧ Nat.IsErdosStrausSol n (u * v) (u * w * n) (v * w * n) := Iff.rfl

theorem IsTypeCTriple.pos_u {n u v w : ℕ} (h : IsTypeCTriple n u v w) : 0 < u := h.1
theorem IsTypeCTriple.pos_v {n u v w : ℕ} (h : IsTypeCTriple n u v w) : 0 < v := h.2.1
theorem IsTypeCTriple.pos_w {n u v w : ℕ} (h : IsTypeCTriple n u v w) : 0 < w := h.2.2.1
theorem IsTypeCTriple.sol {n u v w : ℕ} (h : IsTypeCTriple n u v w) :
    Nat.IsErdosStrausSol n (u * v) (u * w * n) (v * w * n) := h.2.2.2
theorem IsTypeCTriple.pos_n {n u v w : ℕ} (h : IsTypeCTriple n u v w) : 0 < n := h.sol.pos_n
theorem IsTypeCTriple.hasThreeTermEgyptianRep {n u v w : ℕ} (h : IsTypeCTriple n u v w) :
    Nat.HasThreeTermEgyptianRep 4 n := h.sol.hasThreeTermEgyptianRep

/-- Existence of a Type C Erdős–Straus solution for `n`. -/
def HasTypeC (n : ℕ) : Prop := ∃ u v w : ℕ, IsTypeCTriple n u v w

theorem hasTypeC_def (n : ℕ) :
    HasTypeC n = (∃ u v w : ℕ, IsTypeCTriple n u v w) := propext Iff.rfl

@[simp, grind =]
theorem hasTypeC_iff {n : ℕ} : HasTypeC n ↔ ∃ u v w : ℕ, IsTypeCTriple n u v w := Iff.rfl

theorem IsTypeCTriple.hasTypeC {n u v w : ℕ} (h : IsTypeCTriple n u v w) : HasTypeC n :=
  ⟨u, v, w, h⟩
theorem HasTypeC.hasThreeTermEgyptianRep {n : ℕ} : HasTypeC n → Nat.HasThreeTermEgyptianRep 4 n :=
  fun ⟨_, _, _, h⟩ ↦ h.hasThreeTermEgyptianRep
theorem HasTypeC.pos {n : ℕ} : HasTypeC n → 0 < n := fun ⟨_, _, _, h⟩ ↦ h.pos_n

/-- Swapping `u` and `v` preserves `IsTypeCTriple`. -/
theorem IsTypeCTriple.swap_uv {n u v w : ℕ} (h : IsTypeCTriple n u v w) : IsTypeCTriple n v u w :=
  ⟨h.pos_v, h.pos_u, h.pos_w, by simpa only [Nat.mul_comm u v] using h.sol.swap_yz⟩

/-- Cleared-equation characterization `4 * u * v * w = u + v + n * w` for `IsTypeCTriple`. -/
theorem isTypeCTriple_iff_eq {n u v w : ℕ} :
    IsTypeCTriple n u v w ↔
      0 < n ∧ 0 < u ∧ 0 < v ∧ 0 < w ∧ 4 * u * v * w = u + v + n * w := by
  rw [isTypeCTriple_iff, Nat.isErdosStrausSol_iff]
  refine ⟨fun ⟨hu, hv, hw, hn, _, _, _, heq⟩ ↦ ⟨hn, hu, hv, hw,
      Nat.eq_of_mul_eq_mul_left (by positivity : 0 < u * v * w * n * n) ?_⟩,
    fun ⟨hn, hu, hv, hw, heq⟩ ↦ ⟨hu, hv, hw, hn, Nat.mul_pos hu hv,
      Nat.mul_pos (Nat.mul_pos hu hw) hn, Nat.mul_pos (Nat.mul_pos hv hw) hn, ?_⟩⟩
  · calc u * v * w * n * n * (4 * u * v * w) = 4 * (u * v) * (u * w * n) * (v * w * n) := by ring
      _ = n * ((u * v) * (u * w * n) + (u * v) * (v * w * n) +
            (u * w * n) * (v * w * n)) := heq
      _ = u * v * w * n * n * (u + v + n * w) := by ring
  · calc 4 * (u * v) * (u * w * n) * (v * w * n) = u * v * w * n * n * (4 * u * v * w) := by ring
      _ = u * v * w * n * n * (u + v + n * w) := by rw [heq]
      _ = n * ((u * v) * (u * w * n) + (u * v) * (v * w * n) +
            (u * w * n) * (v * w * n)) := by ring

/-- Positive multiple scaling preserves `IsTypeATriple`: scaling `(a, d)` by `m > 0` yields a
Type A triple for `m * a`. -/
theorem IsTypeATriple.mul_left {m a d u v : ℕ} (hm : 0 < m) (h : IsTypeATriple a d u v) :
    IsTypeATriple (m * a) (m * d) u v :=
  ⟨Nat.mul_pos hm h.pos_d, h.pos_u, h.pos_v,
    by simpa only [← Nat.mul_assoc] using h.sol.mul_left hm⟩

/-- Positive multiple scaling preserves `HasTypeA`. -/
theorem HasTypeA.mul_left {m a : ℕ} (hm : 0 < m) (h : HasTypeA a) : HasTypeA (m * a) :=
  let ⟨d, u, v, ht⟩ := h
  ⟨m * d, u, v, ht.mul_left hm⟩

/-- Scaling a Type A triple `(a, d, u, v)` by `m > 1` never produces a Type II solution for
`m * a`, because `m` divides `(m * a).gcd (m * d * u)`. -/
theorem not_isErdosStrausTypeIISol_mul_of_one_lt {m a d u v : ℕ} (hm : 1 < m)
    (h : IsTypeATriple a d u v) :
    ¬ Nat.IsErdosStrausTypeIISol (m * a) (m * d * u) (m * d * v) (m * d * u * v) := by
  intro hII
  have hgcd_pos : 0 < (m * a).gcd (m * d * u) :=
    Nat.gcd_pos_of_pos_left (m * d * u) (Nat.mul_pos (by omega) h.pos_a)
  have hdvd : m ∣ (m * a).gcd (m * d * u) :=
    Nat.dvd_gcd (dvd_mul_right m a) ⟨d * u, by ring⟩
  have hle : m ≤ (m * a).gcd (m * d * u) := Nat.le_of_dvd hgcd_pos hdvd
  have h1 : (m * a).gcd (m * d * u) = 1 := hII.gcd_x
  omega

/-! ### 2. Modular Congruence System Conjectures -/

private lemma dvd_add_iff_intModEq (M p k : ℕ) :
    M ∣ p + k ↔ (p : ℤ) ≡ -(k : ℤ) [ZMOD (M : ℤ)] := by
  rw [← Int.natCast_dvd_natCast, Int.modEq_iff_dvd]
  have heq : -(k : ℤ) - (p : ℤ) = -((p + k : ℕ) : ℤ) := by push_cast; ring
  rw [heq, dvd_neg]

/-- **First congruence-system conjecture**: every prime `p` admits `d, n > 0` such that
`4 * d * n - 1` divides `p + 4 * d` or `p + n`. -/
def PaperConjectureOne : Prop :=
  ∀ p : ℕ, p.Prime → ∃ d n : ℕ, 0 < d ∧ 0 < n ∧
    (4 * d * n - 1 ∣ p + 4 * d ∨ 4 * d * n - 1 ∣ p + n)

theorem paperConjectureOne_def :
    PaperConjectureOne =
      (∀ p : ℕ, p.Prime → ∃ d n : ℕ, 0 < d ∧ 0 < n ∧
        (4 * d * n - 1 ∣ p + 4 * d ∨ 4 * d * n - 1 ∣ p + n)) := propext Iff.rfl

@[simp, grind =]
theorem paperConjectureOne_iff :
    PaperConjectureOne ↔
      ∀ p : ℕ, p.Prime → ∃ d n : ℕ, 0 < d ∧ 0 < n ∧
        (4 * d * n - 1 ∣ p + 4 * d ∨ 4 * d * n - 1 ∣ p + n) := Iff.rfl

/-- Equivalence of `PaperConjectureOne` with its integer-congruence formulation modulo
`4 * d * n - 1`. -/
theorem paperConjectureOne_iff_intModEq :
    PaperConjectureOne ↔
      ∀ p : ℕ, p.Prime → ∃ d n : ℕ, 0 < d ∧ 0 < n ∧
        ((p : ℤ) ≡ -(4 * d : ℤ) [ZMOD ((4 * d * n - 1 : ℕ) : ℤ)] ∨
          (p : ℤ) ≡ -(n : ℤ) [ZMOD ((4 * d * n - 1 : ℕ) : ℤ)]) := by
  rw [paperConjectureOne_iff]
  refine forall₂_congr fun p _ ↦ exists₂_congr fun d n ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ or_congr ?_ ?_
  · have h := dvd_add_iff_intModEq (4 * d * n - 1) p (4 * d)
    push_cast at h
    exact h
  · exact dvd_add_iff_intModEq (4 * d * n - 1) p n

/-- **Extended congruence-system conjecture**: every prime `p` admits `d, n > 0` such that
`4 * d * n - 1` divides `p + 4 * d`, `p + n`, or `p + 4 * d ^ 2`. -/
def PaperConjectureTwo : Prop :=
  ∀ p : ℕ, p.Prime → ∃ d n : ℕ, 0 < d ∧ 0 < n ∧
    (4 * d * n - 1 ∣ p + 4 * d ∨ 4 * d * n - 1 ∣ p + n ∨ 4 * d * n - 1 ∣ p + 4 * d ^ 2)

theorem paperConjectureTwo_def :
    PaperConjectureTwo =
      (∀ p : ℕ, p.Prime → ∃ d n : ℕ, 0 < d ∧ 0 < n ∧
        (4 * d * n - 1 ∣ p + 4 * d ∨ 4 * d * n - 1 ∣ p + n ∨
          4 * d * n - 1 ∣ p + 4 * d ^ 2)) := propext Iff.rfl

@[simp, grind =]
theorem paperConjectureTwo_iff :
    PaperConjectureTwo ↔
      ∀ p : ℕ, p.Prime → ∃ d n : ℕ, 0 < d ∧ 0 < n ∧
        (4 * d * n - 1 ∣ p + 4 * d ∨ 4 * d * n - 1 ∣ p + n ∨
          4 * d * n - 1 ∣ p + 4 * d ^ 2) := Iff.rfl

/-- Equivalence of `PaperConjectureTwo` with its integer-congruence formulation modulo
`4 * d * n - 1`. -/
theorem paperConjectureTwo_iff_intModEq :
    PaperConjectureTwo ↔
      ∀ p : ℕ, p.Prime → ∃ d n : ℕ, 0 < d ∧ 0 < n ∧
        ((p : ℤ) ≡ -(4 * d : ℤ) [ZMOD ((4 * d * n - 1 : ℕ) : ℤ)] ∨
          (p : ℤ) ≡ -(n : ℤ) [ZMOD ((4 * d * n - 1 : ℕ) : ℤ)] ∨
          (p : ℤ) ≡ -(4 * d ^ 2 : ℤ) [ZMOD ((4 * d * n - 1 : ℕ) : ℤ)]) := by
  rw [paperConjectureTwo_iff]
  refine forall₂_congr fun p _ ↦ exists₂_congr fun d n ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ or_congr ?_ (or_congr ?_ ?_)
  · have h := dvd_add_iff_intModEq (4 * d * n - 1) p (4 * d)
    push_cast at h
    exact h
  · exact dvd_add_iff_intModEq (4 * d * n - 1) p n
  · have h := dvd_add_iff_intModEq (4 * d * n - 1) p (4 * d ^ 2)
    push_cast at h
    exact h

/-- `PaperConjectureOne` implies `PaperConjectureTwo`. -/
theorem PaperConjectureOne.paperConjectureTwo (h : PaperConjectureOne) : PaperConjectureTwo :=
  fun p hp ↦
    let ⟨d, n, hd, hn, hor⟩ := h p hp
    ⟨d, n, hd, hn, hor.elim Or.inl (fun h2 ↦ Or.inr (Or.inl h2))⟩

/-! ### 3. Polynomial Families P, Q, R, and S -/

/-- Polynomial `P(x, y, t) = (4xy - 1)(3 + 4t) - 4x^2 y` parametrizing Type B values `4k + 1`. -/
def polyP (x y t : ℤ) : ℤ := (4 * x * y - 1) * (3 + 4 * t) - 4 * x ^ 2 * y

theorem polyP_def (x y t : ℤ) :
    polyP x y t = (4 * x * y - 1) * (3 + 4 * t) - 4 * x ^ 2 * y := by rfl

/-- Polynomial `Q(x, y, t) = (4xy - 1)(3 + 4t) - 4y` parametrizing Type A values `4k + 1`. -/
def polyQ (x y t : ℤ) : ℤ := (4 * x * y - 1) * (3 + 4 * t) - 4 * y

theorem polyQ_def (x y t : ℤ) :
    polyQ x y t = (4 * x * y - 1) * (3 + 4 * t) - 4 * y := by rfl

/-- Polynomial `R(x, y, t, z) = (4xyz - 1)(3 + 4t) - 4x^2 y` parametrizing Type II values. -/
def polyR (x y t z : ℤ) : ℤ := (4 * x * y * z - 1) * (3 + 4 * t) - 4 * x ^ 2 * y

theorem polyR_def (x y t z : ℤ) :
    polyR x y t z = (4 * x * y * z - 1) * (3 + 4 * t) - 4 * x ^ 2 * y := by rfl

/-- Polynomial `S(x, y, t) = R(x, 1, t, y)` parametrizing Type C values `4k + 1`. -/
def polyS (x y t : ℤ) : ℤ := polyR x 1 t y

theorem polyS_def (x y t : ℤ) : polyS x y t = polyR x 1 t y := by rfl

/-- Expanded formula `S(x, y, t) = (4xy - 1)(3 + 4t) - 4x^2`. -/
theorem polyS_eq (x y t : ℤ) : polyS x y t = (4 * x * y - 1) * (3 + 4 * t) - 4 * x ^ 2 := by
  rw [polyS_def, polyR_def]; ring

/-- Specialization identity `R(x, y, t, 1) = P(x, y, t)`. -/
theorem polyR_one_right (x y t : ℤ) : polyR x y t 1 = polyP x y t := by
  rw [polyR_def, polyP_def]; ring

/-- Specialization identity `R(1, y, t, x) = Q(x, y, t)`. -/
theorem polyR_one_left (x y t : ℤ) : polyR 1 y t x = polyQ x y t := by
  rw [polyR_def, polyQ_def]; ring

/-- Difference factorization `Q(x, y, t) - P(x, y, t) = 4 y (x + 1)(x - 1)`. -/
theorem polyQ_sub_polyP (x y t : ℤ) :
    polyQ x y t - polyP x y t = 4 * y * (x + 1) * (x - 1) := by
  rw [polyQ_def, polyP_def]; ring

/-- For `1 ≤ y`, `P(x, y, t) = Q(x, y, t)` holds if and only if `x = 1` or `x = -1`. -/
theorem polyP_eq_polyQ_iff {x y t : ℤ} (hy : 1 ≤ y) :
    polyP x y t = polyQ x y t ↔ x = 1 ∨ x = -1 := by
  rw [eq_comm, ← sub_eq_zero, polyQ_sub_polyP]
  have hy0 : y ≠ 0 := by omega
  simp [hy0]
  omega

/-- For `0 ≤ x` and `1 ≤ y`, `P(x, y, t) = Q(x, y, t)` holds if and only if `x = 1`. -/
theorem polyP_eq_polyQ_iff_of_nonneg {x y t : ℤ} (hx : 0 ≤ x) (hy : 1 ≤ y) :
    polyP x y t = polyQ x y t ↔ x = 1 := by
  rw [polyP_eq_polyQ_iff hy]
  omega

/-- Difference factorization `S(x, y, t) - P(x, y, t) = 4 x^2 (y - 1)`. -/
theorem polyS_sub_polyP (x y t : ℤ) :
    polyS x y t - polyP x y t = 4 * x ^ 2 * (y - 1) := by
  rw [polyS_eq, polyP_def]; ring

/-- Every value of `polyP` is congruent to `1` modulo `4`. -/
theorem polyP_emod_four (x y t : ℤ) : polyP x y t % 4 = 1 := by
  have h : polyP x y t = 4 * (x * y * (3 + 4 * t) - t - x ^ 2 * y - 1) + 1 := by
    rw [polyP_def]; ring
  omega

/-- Every value of `polyQ` is congruent to `1` modulo `4`. -/
theorem polyQ_emod_four (x y t : ℤ) : polyQ x y t % 4 = 1 := by
  have h : polyQ x y t = 4 * (x * y * (3 + 4 * t) - t - y - 1) + 1 := by
    rw [polyQ_def]; ring
  omega

/-- Every value of `polyR` is congruent to `1` modulo `4`. -/
theorem polyR_emod_four (x y t z : ℤ) : polyR x y t z % 4 = 1 := by
  have h : polyR x y t z = 4 * (x * y * z * (3 + 4 * t) - t - x ^ 2 * y - 1) + 1 := by
    rw [polyR_def]; ring
  omega

/-- Every value of `polyS` is congruent to `1` modulo `4`. -/
theorem polyS_emod_four (x y t : ℤ) : polyS x y t % 4 = 1 := by
  rw [polyS_def]; exact polyR_emod_four x 1 t y

/-- Positivity of `polyP x y t` with nonnegative parameters forces `0 < x` and `0 < y`. -/
theorem pos_of_polyP_pos {x y t : ℤ} (hpos : 0 < polyP x y t)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 ≤ t) : 0 < x ∧ 0 < y := by
  rw [polyP_def] at hpos
  refine ⟨?_, ?_⟩
  · by_contra hx0; obtain rfl : x = 0 := by omega
    simp at hpos; linarith
  · by_contra hy0; obtain rfl : y = 0 := by omega
    simp at hpos; linarith

/-- Positivity of `polyQ x y t` with nonnegative parameters forces `0 < x` and `0 < y`. -/
theorem pos_of_polyQ_pos {x y t : ℤ} (hpos : 0 < polyQ x y t)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 ≤ t) : 0 < x ∧ 0 < y := by
  rw [polyQ_def] at hpos
  refine ⟨?_, ?_⟩
  · by_contra hx0; obtain rfl : x = 0 := by omega
    simp at hpos; linarith
  · by_contra hy0; obtain rfl : y = 0 := by omega
    simp at hpos; linarith

/-- Positivity of `polyR x y t z` with nonnegative parameters forces `0 < x`, `0 < y`, and
`0 < z`. -/
theorem pos_of_polyR_pos {x y t z : ℤ} (hpos : 0 < polyR x y t z)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 ≤ t) (hz : 0 ≤ z) : 0 < x ∧ 0 < y ∧ 0 < z := by
  rw [polyR_def] at hpos
  refine ⟨?_, ?_, ?_⟩
  · by_contra hx0; obtain rfl : x = 0 := by omega
    simp at hpos; linarith
  · by_contra hy0; obtain rfl : y = 0 := by omega
    simp at hpos; linarith
  · by_contra hz0; obtain rfl : z = 0 := by omega
    have hsq : 0 ≤ 4 * x ^ 2 * y := by positivity
    simp at hpos; linarith

/-- Positivity of `polyS x y t` with nonnegative parameters forces `0 < x` and `0 < y`. -/
theorem pos_of_polyS_pos {x y t : ℤ} (hpos : 0 < polyS x y t)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (ht : 0 ≤ t) : 0 < x ∧ 0 < y := by
  rw [polyS_def] at hpos
  have h := pos_of_polyR_pos hpos hx zero_le_one ht hy
  exact ⟨h.1, h.2.2⟩

/-! ### 4. Squares Modulo 8 and Modulo 24 -/

/-- The square of every odd natural number is congruent to `1` modulo `8`. -/
theorem sq_modEq_eight_of_odd {n : ℕ} (hodd : Odd n) : n ^ 2 ≡ 1 [MOD 8] := by
  rw [Nat.ModEq, Nat.sq_mod_eight_of_odd hodd]

/-- Every odd integer `n ≥ 5` not divisible by `3` satisfies `n ^ 2 ≡ 1 [MOD 24]`. -/
theorem sq_modEq_twenty_four_of_odd_not_dvd_three {n : ℕ} (hodd : Odd n) (hn : 5 ≤ n)
    (h3 : ¬ 3 ∣ n) : n ^ 2 ≡ 1 [MOD 24] := by
  have h24 : 24 ∣ n ^ 2 - 1 := Nat.twenty_four_dvd_sq_sub_one_of_odd hodd h3
  exact ((Nat.modEq_iff_dvd' (Nat.one_le_pow 2 n (by omega))).mpr h24).symm

/-- The square of every prime `p > 3` is congruent to `1` modulo `24`. -/
theorem prime_sq_modEq_twenty_four {p : ℕ} (hp : p.Prime) (hp3 : 3 < p) :
    p ^ 2 ≡ 1 [MOD 24] := by
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  have hp5 : 5 ≤ p := by
    have h4 : p ≠ 4 := fun h ↦ by subst h; exact absurd hp (by decide)
    omega
  have h3 : ¬ 3 ∣ p := fun hdvd ↦ by rcases (Nat.dvd_prime hp).mp hdvd with h | h <;> omega
  exact sq_modEq_twenty_four_of_odd_not_dvd_three hodd hp5 h3

/-! ### 5. Sanity Checks for Joint Non-Vacuity -/

/-- Witness `IsTypeATriple 5 1 2 5` (`4 / 5 = 1 / 2 + 1 / 5 + 1 / 10`). -/
theorem isTypeATriple_five : IsTypeATriple 5 1 2 5 := by rw [isTypeATriple_iff_eq]; decide

/-- Witness `HasTypeA 5`. -/
theorem hasTypeA_five : HasTypeA 5 := isTypeATriple_five.hasTypeA

/-- Witness `IsTypeBTriple 5 1 1 2` (`4 / 5 = 1 / 2 + 1 / 5 + 1 / 10`). -/
theorem isTypeBTriple_five : IsTypeBTriple 5 1 1 2 := by rw [isTypeBTriple_iff_eq]; decide

/-- Witness `HasTypeB 5`. -/
theorem hasTypeB_five : HasTypeB 5 := isTypeBTriple_five.hasTypeB

/-- Witness `IsTypeCTriple 5 1 2 1` (`4 / 5 = 1 / 2 + 1 / 5 + 1 / 10`). -/
theorem isTypeCTriple_five : IsTypeCTriple 5 1 2 1 := by rw [isTypeCTriple_iff_eq]; decide

/-- Witness `HasTypeC 5`. -/
theorem hasTypeC_five : HasTypeC 5 := isTypeCTriple_five.hasTypeC

end Papers.arxiv_2404_01508
