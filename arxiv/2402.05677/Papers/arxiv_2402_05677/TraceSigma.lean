module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Nurdagül Anbar, Sadmir Kudin, Wilfried Meidl,
Enes Pasalic, and Alexandr Polujan, "Vectorial Negabent Concepts: Similarities, Differences, and
Generalizations", arXiv:2402.05677 (v1), https://arxiv.org/abs/2402.05677. Original paper copyright
(c) 2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.RingTheory.Trace.Basic

import PaperLib.Combinatorics.BooleanFunction.BentFunction
import PaperLib.FieldTheory.Finite.SubfieldLattice
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Univariate Frobenius Trace, Quadratic Shift Forms, and Trace-Dual Coordinates

This module formalizes the finite-field trace, quadratic Boolean shift forms, multivariate
elementary symmetric quadratic forms, and trace-dual basis coordinates from
Anbar, Kudin, Meidl, Pasalic, and Polujan (`arXiv:2402.05677v1`):

1. **Univariate Frobenius trace, `σ(c, x)`, polarization, and transform vanishing**:
   `algebraMap_trace_eq_sum_pow_two`, `trace_pow_two`, `card_eq_two_pow_finrank`, `sigmaElem`,
   `sigmaBool`, `sigmaBool_add`, `sigmaZMod`, `sigmaZMod_add`,
   `forall_sum_sigmaBool_eq_apply_zero_iff`, and `forall_sum_sigmaZMod_eq_apply_zero_iff`.
2. **Multivariate `s₂^c`, hyperbolic quadratic form `μ`, and trace-dual coordinates**:
   `s2Form`, `neg_one_pow_s2Form_mul_I_pow_dotProduct`, `s2Form_add`, `hyperbolicForm`,
   `exists_linearEquiv_s2Form_ones_eq_hyperbolicForm`, `traceDualPairEquiv`, and
   `trace_traceDualPairEquiv`.

## Main declarations

* `algebraMap_trace_eq_sum_pow_two`, `trace_pow_two`, `card_eq_two_pow_finrank`: Frobenius-power
  trace expansion, squaring invariance, and cardinality over `ZMod 2`.
* `sigmaElem`, `sigmaBool`, `sigmaBool_add`, `sigmaZMod`, `sigmaZMod_add`: univariate quadratic
  shift `σ(c, x)` and its polarization laws.
* `forall_sum_sigmaBool_eq_apply_zero_iff`, `forall_sum_sigmaZMod_eq_apply_zero_iff`: vanishing
  criteria for complex functions under the twisted trace transform.
* `s2Form`, `neg_one_pow_s2Form_mul_I_pow_dotProduct`, `s2Form_add`, `hyperbolicForm`,
  `exists_linearEquiv_s2Form_ones_eq_hyperbolicForm`, `traceDualPairEquiv`,
  `trace_traceDualPairEquiv`: multivariate `s₂^c`, hyperbolic form `μ`, `GL(2m, 𝔽₂)` reduction of
  `s₂^1`, and trace-dual basis coordinates.

## Source correspondence

* Section 1 (`akmpp_vectorial_negabent_concepts_f4.tex`, lines 147–176): `s2Form`,
  `neg_one_pow_s2Form_mul_I_pow_dotProduct`, `s2Form_add`, `algebraMap_trace_eq_sum_pow_two`,
  `sigmaElem`, `sigmaElem_sq_eq_self`, `sigmaBool`.
* Section 2, `\label{kpppprop}` (lines 250–255): `hyperbolicForm`,
  `exists_linearEquiv_s2Form_ones_eq_hyperbolicForm`, `traceDualPairEquiv`,
  `trace_traceDualPairEquiv`, `hyperbolicForm_traceDualPairEquiv_symm`.
* Section 3.1, `\label{lem:sigma}` & `\label{lem:h}` (lines 590–608, 731–740): `sigmaBool_add`,
  `sigmaZMod`, `sigmaZMod_add`, `forall_sum_sigmaBool_eq_apply_zero_iff`,
  `forall_sum_sigmaZMod_eq_apply_zero_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2402_05677

open BooleanFunction

/-! ### Shared Characteristic-2 Upper-Triangular Bilinear Expansion -/

private lemma strictUpperSum_add {R : Type*} [CommRing R] [CharP R 2] {n : ℕ}
    (A B : Fin n → R) :
    (∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 < p.2),
        (A p.1 + B p.1) * (A p.2 + B p.2)) =
      (∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 < p.2), A p.1 * A p.2) +
        (∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 < p.2), B p.1 * B p.2) +
        (∑ i : Fin n, A i) * (∑ j : Fin n, B j) +
        (∑ i : Fin n, A i * B i) := by
  let S : Finset (Fin n × Fin n) := Finset.univ.filter (fun p ↦ p.1 < p.2)
  have hexpand :
      (∑ p ∈ S, (A p.1 + B p.1) * (A p.2 + B p.2)) =
        (∑ p ∈ S, A p.1 * A p.2) + (∑ p ∈ S, B p.1 * B p.2) +
          ((∑ p ∈ S, A p.1 * B p.2) + (∑ p ∈ S, A p.2 * B p.1)) := by
    simp_rw [show ∀ p : Fin n × Fin n,
        (A p.1 + B p.1) * (A p.2 + B p.2) =
          (A p.1 * A p.2 + B p.1 * B p.2) + (A p.1 * B p.2 + A p.2 * B p.1)
      from fun _ ↦ by ring]
    simp only [Finset.sum_add_distrib]
  have hprod :
      (∑ i : Fin n, A i) * (∑ j : Fin n, B j) =
        (∑ i : Fin n, A i * B i) + ((∑ p ∈ S, A p.1 * B p.2) + (∑ p ∈ S, A p.2 * B p.1)) := by
    rw [Finset.sum_mul_sum, ← Finset.sum_product', Finset.univ_product_univ]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : Fin n × Fin n ↦ p.1 = p.2)]
    have hdiag :
        (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 = p.2), A p.1 * B p.2) =
          ∑ i : Fin n, A i * B i := by
      refine (Finset.sum_bij (fun (i : Fin n) _ ↦ (i, i))
        (fun i _ ↦ by simp)
        (fun _ _ _ _ h ↦ (Prod.mk.inj h).1)
        (fun p hp ↦ ?_)
        (fun i _ ↦ rfl)).symm
      rw [Finset.mem_filter] at hp
      exact ⟨p.1, Finset.mem_univ _, Prod.ext rfl hp.2⟩
    have hoff :
        (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ ¬ p.1 = p.2), A p.1 * B p.2) =
          (∑ p ∈ S, A p.1 * B p.2) + (∑ p ∈ S, A p.2 * B p.1) := by
      rw [← Finset.sum_filter_add_sum_filter_not
        (Finset.univ.filter (fun p : Fin n × Fin n ↦ ¬ p.1 = p.2))
        (fun p ↦ p.1 < p.2)]
      have hlt :
          (Finset.univ.filter (fun p : Fin n × Fin n ↦ ¬ p.1 = p.2)).filter
              (fun p ↦ p.1 < p.2) = S := by
        ext p
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
        exact ne_of_lt
      have hgt :
          (∑ p ∈ (Finset.univ.filter (fun p : Fin n × Fin n ↦ ¬ p.1 = p.2)).filter
              (fun p ↦ ¬ p.1 < p.2), A p.1 * B p.2) =
            ∑ p ∈ S, A p.2 * B p.1 := by
        refine Finset.sum_bij (fun p _ ↦ p.swap)
          (fun p hp ↦ ?_)
          (fun p₁ _ p₂ _ h ↦ Prod.swap_injective h)
          (fun p hp ↦ ⟨p.swap, ?_, Prod.swap_swap p⟩)
          (fun _ _ ↦ rfl)
        · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          exact lt_of_le_of_ne (not_lt.mp hp.2) (Ne.symm hp.1)
        · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          exact ⟨ne_of_gt hp, not_lt.mpr (le_of_lt hp)⟩
      rw [hlt, hgt]
    rw [hdiag, hoff]
  change (∑ p ∈ S, (A p.1 + B p.1) * (A p.2 + B p.2)) =
    (∑ p ∈ S, A p.1 * A p.2) + (∑ p ∈ S, B p.1 * B p.2) +
      (∑ i : Fin n, A i) * (∑ j : Fin n, B j) + (∑ i : Fin n, A i * B i)
  rw [hexpand, hprod]
  generalize ∑ p ∈ S, A p.1 * A p.2 = sA,
    ∑ p ∈ S, B p.1 * B p.2 = sB,
    ∑ i : Fin n, A i * B i = d,
    (∑ p ∈ S, A p.1 * B p.2) + (∑ p ∈ S, A p.2 * B p.1) = m
  have hd2 : d + d = 0 := CharTwo.add_self_eq_zero d
  linear_combination -hd2

/-! ### 1. Univariate Frobenius Trace, `σ(c, x)`, Polarization, and Transform Vanishing -/


section SigmaDefs

variable {E : Type*} [Field E] [Algebra (ZMod 2) E]

private lemma charP_two : CharP E 2 :=
  charP_of_injective_algebraMap' (ZMod 2) 2

private lemma sq_add_char_two (x y : E) : (x + y) ^ 2 = x ^ 2 + y ^ 2 := by
  have : CharP E 2 := charP_two
  have h2 : (2 : E) = 0 := CharP.cast_eq_zero E 2
  linear_combination x * y * h2

private lemma pow_two_pow_add (x y : E) : ∀ i : ℕ, (x + y) ^ (2 ^ i) = x ^ (2 ^ i) + y ^ (2 ^ i)
  | 0 => by simp
  | i + 1 => by
    rw [pow_succ, pow_mul, pow_two_pow_add x y i, sq_add_char_two, ← pow_mul, ← pow_mul]

private lemma sum_pow_two {ι : Type*} (s : Finset ι) (f : ι → E) :
    (∑ i ∈ s, f i) ^ 2 = ∑ i ∈ s, (f i) ^ 2 := by
  have : CharP E 2 := charP_two
  exact map_sum (frobenius E 2) f s

/-- For `c, x` in a field `E` over `𝔽₂` of degree `n = [E : 𝔽₂]`, `sigmaElem c x` is
the degree-2 Frobenius symmetric sum `∑_{0 ≤ i < j < n} (c x)^{2^i} (c x)^{2^j}` in `E`. -/
noncomputable def sigmaElem (c x : E) : E :=
  ∑ p ∈ (Finset.univ :
      Finset (Fin (Module.finrank (ZMod 2) E) × Fin (Module.finrank (ZMod 2) E))).filter
        (fun p ↦ p.1 < p.2),
    (c * x) ^ (2 ^ p.1.val) * (c * x) ^ (2 ^ p.2.val)

/-- Definitional unfolding of `sigmaElem`. -/
theorem sigmaElem_def (c x : E) :
    sigmaElem c x =
      ∑ p ∈ (Finset.univ :
          Finset (Fin (Module.finrank (ZMod 2) E) × Fin (Module.finrank (ZMod 2) E))).filter
            (fun p ↦ p.1 < p.2),
        (c * x) ^ (2 ^ p.1.val) * (c * x) ^ (2 ^ p.2.val) := by
  rfl

@[simp, grind =]
theorem sigmaElem_zero_left (x : E) : sigmaElem (0 : E) x = 0 := by
  rw [sigmaElem_def]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  rw [zero_mul, zero_pow (by positivity), zero_mul]

@[simp, grind =]
theorem sigmaElem_zero_right (c : E) : sigmaElem c (0 : E) = 0 := by
  rw [sigmaElem_def]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  rw [mul_zero, zero_pow (by positivity), zero_mul]

/-- Scaling symmetry `σ(c, x) = σ(1, c x)` of `sigmaElem`. -/
theorem sigmaElem_eq_one_mul (c x : E) : sigmaElem c x = sigmaElem 1 (c * x) := by
  simp [sigmaElem_def]

/-- Boolean-valued quadratic shift `σ(c, x) ∈ 𝔽₂` associated to `sigmaElem c x`. -/
noncomputable def sigmaBool (c x : E) : ZMod 2 :=
  let _ := Classical.decEq E
  if sigmaElem c x = 0 then 0 else 1

/-- Definitional unfolding of `sigmaBool`. -/
theorem sigmaBool_def (c x : E) :
    sigmaBool c x =
      let _ := Classical.decEq E
      if sigmaElem c x = 0 then 0 else 1 := by
  rfl

/-- `if`-expression characterization of `sigmaBool` under any `DecidableEq E`
instance. -/
theorem sigmaBool_eq_ite [DecidableEq E] (c x : E) :
    sigmaBool c x = if sigmaElem c x = 0 then 0 else 1 := by
  rw [sigmaBool_def]
  dsimp only
  congr

@[simp, grind =]
theorem sigmaBool_zero_left (x : E) : sigmaBool (0 : E) x = 0 := by
  simp [sigmaBool_def]

@[simp, grind =]
theorem sigmaBool_zero_right (c : E) : sigmaBool c (0 : E) = 0 := by
  simp [sigmaBool_def]

/-- Parity-reduced Boolean shift `σ(c, x) ∈ 𝔽₂` for `c ∈ ℤ / 2^k ℤ` and `x ∈ E`, equal to
`sigmaBool 1 x` when `c.val` is odd and `0` when `c.val` is even. -/
noncomputable def sigmaZMod {k : ℕ} (c : ZMod (2 ^ k)) (x : E) : ZMod 2 :=
  if c.val % 2 = 1 then sigmaBool 1 x else 0

/-- Definitional unfolding of `sigmaZMod`. -/
theorem sigmaZMod_def {k : ℕ} (c : ZMod (2 ^ k)) (x : E) :
    sigmaZMod c x = if c.val % 2 = 1 then sigmaBool 1 x else 0 := by
  rfl

@[simp, grind =]
theorem sigmaZMod_zero {k : ℕ} (x : E) : sigmaZMod (0 : ZMod (2 ^ k)) x = 0 := by
  simp [sigmaZMod_def]

@[simp, grind =]
theorem sigmaZMod_zero_right {k : ℕ} (c : ZMod (2 ^ k)) : sigmaZMod c (0 : E) = 0 := by
  simp [sigmaZMod_def]

/-- When `c : ZMod (2 ^ k)` has odd canonical representative, `sigmaZMod c x = sigmaBool 1 x`. -/
theorem sigmaZMod_of_odd {k : ℕ} {c : ZMod (2 ^ k)} (hc : c.val % 2 = 1) (x : E) :
    sigmaZMod c x = sigmaBool 1 x := by
  simp [sigmaZMod_def, hc]

/-- When `c : ZMod (2 ^ k)` has even canonical representative, `sigmaZMod c x = 0`. -/
theorem sigmaZMod_of_even {k : ℕ} {c : ZMod (2 ^ k)} (hc : c.val % 2 = 0) (x : E) :
    sigmaZMod c x = 0 := by
  simp [sigmaZMod_def, hc]

/-- `sigmaZMod c x` coincides with `sigmaBool` evaluated at the modulo-2
lift `((c.val % 2 : ℕ) : E)`. -/
theorem sigmaZMod_eq_sigmaBool {k : ℕ} (c : ZMod (2 ^ k)) (x : E) :
    sigmaZMod c x = sigmaBool ((c.val % 2 : ℕ) : E) x := by
  rcases Nat.mod_two_eq_zero_or_one c.val with hc | hc
  · rw [sigmaZMod_of_even hc, hc, Nat.cast_zero, sigmaBool_zero_left]
  · rw [sigmaZMod_of_odd hc, hc, Nat.cast_one]

end SigmaDefs

section TraceAndSigmaFinite

variable {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E]

/-- Embedding the absolute trace `Algebra.trace (ZMod 2) E x` back into `E` yields the Frobenius
sum `∑_{i=0}^{n-1} x^{2^i}` over `n = Module.finrank (ZMod 2) E`. -/
theorem algebraMap_trace_eq_sum_pow_two (x : E) :
    algebraMap (ZMod 2) E (Algebra.trace (ZMod 2) E x) =
      ∑ i : Fin (Module.finrank (ZMod 2) E), x ^ (2 ^ i.val) := by
  rw [FiniteField.algebraMap_trace_eq_sum_pow (ZMod 2) E x, Nat.card_zmod,
    ← Fin.sum_univ_eq_sum_range]

/-- Absolute trace to `ZMod 2` is invariant under squaring: `Tr(x ^ 2) = Tr(x)`. -/
theorem trace_pow_two (x : E) :
    Algebra.trace (ZMod 2) E (x ^ 2) = Algebra.trace (ZMod 2) E x := by
  apply FaithfulSMul.algebraMap_injective (ZMod 2) E
  have hz : ∀ z : ZMod 2, z ^ 2 = z := by decide
  conv_rhs => rw [← hz (Algebra.trace (ZMod 2) E x), map_pow]
  rw [algebraMap_trace_eq_sum_pow_two, algebraMap_trace_eq_sum_pow_two, sum_pow_two]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← pow_mul, mul_comm, pow_mul]

/-- Every value `sigmaElem c x` over a finite field `E` satisfies
`sigmaElem c x ^ 2 = sigmaElem c x` and therefore lies in the prime subfield `𝔽₂ ⊆ E`. -/
theorem sigmaElem_sq_eq_self (c x : E) : (sigmaElem c x) ^ 2 = sigmaElem c x := by
  let _ := Fintype.ofFinite E
  set n := Module.finrank (ZMod 2) E
  set y := c * x
  let S : Finset (Fin n × Fin n) := Finset.univ.filter (fun p ↦ p.1 < p.2)
  change (∑ p ∈ S, y ^ (2 ^ p.1.val) * y ^ (2 ^ p.2.val)) ^ 2 =
    ∑ q ∈ S, y ^ (2 ^ q.1.val) * y ^ (2 ^ q.2.val)
  rw [sum_pow_two]
  have hy_card : y ^ (2 ^ n) = y := by
    have hcard : Fintype.card E = 2 ^ n := by
      rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := ZMod 2) (V := E),
        Nat.card_zmod]
    rw [← hcard]
    exact FiniteField.pow_card y
  refine Finset.sum_bij
    (fun p hp ↦
      have hp' : p.1.val < p.2.val := (Finset.mem_filter.mp hp).2
      if hlast : p.2.val + 1 < n then
        (⟨p.1.val + 1, by omega⟩, ⟨p.2.val + 1, hlast⟩)
      else
        (⟨0, by omega⟩, ⟨p.1.val + 1, by omega⟩))
    (fun p hp ↦ ?_)
    (fun p₁ hp₁ p₂ hp₂ heq ↦ ?_)
    (fun q hq ↦ ?_)
    (fun p hp ↦ ?_)
  · have hp' : p.1.val < p.2.val := (Finset.mem_filter.mp hp).2
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs
    · dsimp only
      change p.1.val + 1 < p.2.val + 1
      omega
    · dsimp only
      change 0 < p.1.val + 1
      omega
  · have hp₁' : p₁.1.val < p₁.2.val := (Finset.mem_filter.mp hp₁).2
    have hp₂' : p₂.1.val < p₂.2.val := (Finset.mem_filter.mp hp₂).2
    dsimp only at heq
    split_ifs at heq with h1 h2 h2
    · rcases Prod.mk.inj heq with ⟨h11, h12⟩
      ext <;> simp only [Fin.mk.injEq] at h11 h12 <;> omega
    · rcases Prod.mk.inj heq with ⟨h11, _⟩
      simp only [Fin.mk.injEq] at h11
      omega
    · rcases Prod.mk.inj heq with ⟨h11, _⟩
      simp only [Fin.mk.injEq] at h11
      omega
    · rcases Prod.mk.inj heq with ⟨_, h12⟩
      ext <;> simp only [Fin.mk.injEq] at h12 <;> omega
  · have hq' : q.1.val < q.2.val := (Finset.mem_filter.mp hq).2
    by_cases hq0 : q.1.val = 0
    · refine ⟨(⟨q.2.val - 1, by omega⟩, ⟨n - 1, by omega⟩), ?_, ?_⟩
      · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        change q.2.val - 1 < n - 1
        omega
      · dsimp only
        split_ifs with hlast
        · omega
        · ext <;> simp <;> omega
    · refine ⟨(⟨q.1.val - 1, by omega⟩, ⟨q.2.val - 1, by omega⟩), ?_, ?_⟩
      · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        change q.1.val - 1 < q.2.val - 1
        omega
      · dsimp only
        split_ifs with hlast
        · ext <;> simp <;> omega
        · omega
  · have hp' : p.1.val < p.2.val := (Finset.mem_filter.mp hp).2
    dsimp only
    rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_succ, ← pow_succ]
    split_ifs with hlast
    · rfl
    · have hp2 : p.2.val + 1 = n := by omega
      rw [hp2, hy_card, pow_zero, pow_one, mul_comm]

/-- Over a finite field `E`, `sigmaElem c x` takes values only in `{0, 1} ⊆ E`. -/
theorem sigmaElem_eq_zero_or_one (c x : E) : sigmaElem c x = 0 ∨ sigmaElem c x = 1 :=
  eq_zero_or_one_of_sq_eq_self (sigmaElem_sq_eq_self c x)

/-- Mapping `sigmaBool c x` into `E` via `algebraMap (ZMod 2) E` recovers
`sigmaElem c x`. -/
@[simp, grind =]
theorem algebraMap_sigmaBool (c x : E) :
    algebraMap (ZMod 2) E (sigmaBool c x) = sigmaElem c x := by
  classical
  rcases sigmaElem_eq_zero_or_one c x with h0 | h1
  · simp [sigmaBool_def, h0]
  · simp [sigmaBool_def, h1, one_ne_zero]

@[simp, grind =]
theorem sigmaBool_eq_zero_iff {c x : E} : sigmaBool c x = 0 ↔ sigmaElem c x = 0 := by
  rw [← algebraMap_sigmaBool c x, map_eq_zero]

@[simp, grind =]
theorem sigmaBool_eq_one_iff {c x : E} : sigmaBool c x = 1 ↔ sigmaElem c x = 1 := by
  rw [← (FaithfulSMul.algebraMap_injective (ZMod 2) E).eq_iff, algebraMap_sigmaBool, map_one]

/-- Scaling symmetry `σ(c, x) = σ(1, c x)` of `sigmaBool`. -/
theorem sigmaBool_eq_one_mul (c x : E) : sigmaBool c x = sigmaBool 1 (c * x) := by
  apply FaithfulSMul.algebraMap_injective (ZMod 2) E
  rw [algebraMap_sigmaBool, algebraMap_sigmaBool, sigmaElem_eq_one_mul]

/-- Polarization identity for `sigmaBool`:
`σ(c, x₁ + x₂) = σ(c, x₁) + σ(c, x₂) + Tr(c x₁) Tr(c x₂) + Tr(c² x₁ x₂)`. -/
theorem sigmaBool_add (c x₁ x₂ : E) :
    sigmaBool c (x₁ + x₂) =
      sigmaBool c x₁ + sigmaBool c x₂ +
        Algebra.trace (ZMod 2) E (c * x₁) * Algebra.trace (ZMod 2) E (c * x₂) +
        Algebra.trace (ZMod 2) E (c ^ 2 * x₁ * x₂) := by
  have : CharP E 2 := charP_two
  apply FaithfulSMul.algebraMap_injective (ZMod 2) E
  simp only [map_add, map_mul, algebraMap_sigmaBool, algebraMap_trace_eq_sum_pow_two]
  rw [sigmaElem_def, sigmaElem_def, sigmaElem_def]
  have hsum :
      (∑ p ∈ (Finset.univ :
          Finset (Fin (Module.finrank (ZMod 2) E) × Fin (Module.finrank (ZMod 2) E))).filter
            (fun p ↦ p.1 < p.2),
          (c * (x₁ + x₂)) ^ (2 ^ p.1.val) * (c * (x₁ + x₂)) ^ (2 ^ p.2.val)) =
        ∑ p ∈ (Finset.univ :
          Finset (Fin (Module.finrank (ZMod 2) E) × Fin (Module.finrank (ZMod 2) E))).filter
            (fun p ↦ p.1 < p.2),
          ((c * x₁) ^ (2 ^ p.1.val) + (c * x₂) ^ (2 ^ p.1.val)) *
            ((c * x₁) ^ (2 ^ p.2.val) + (c * x₂) ^ (2 ^ p.2.val)) := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [mul_add, pow_two_pow_add, pow_two_pow_add]
  rw [hsum, strictUpperSum_add (fun i ↦ (c * x₁) ^ (2 ^ i.val)) (fun i ↦ (c * x₂) ^ (2 ^ i.val))]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← mul_pow]
  ring_nf

/-- Polarization identity for `sigmaZMod`. -/
theorem sigmaZMod_add {k : ℕ} (c : ZMod (2 ^ k)) (x₁ x₂ : E) :
    sigmaZMod c (x₁ + x₂) =
      sigmaZMod c x₁ + sigmaZMod c x₂ +
        Algebra.trace (ZMod 2) E (((c.val % 2 : ℕ) : E) * x₁) *
          Algebra.trace (ZMod 2) E (((c.val % 2 : ℕ) : E) * x₂) +
        Algebra.trace (ZMod 2) E (((c.val % 2 : ℕ) : E) * x₁ * x₂) := by
  have hc_sq : (((c.val % 2 : ℕ) : E)) ^ 2 = ((c.val % 2 : ℕ) : E) := by
    rcases Nat.mod_two_eq_zero_or_one c.val with hc | hc <;> simp [hc]
  simp_rw [sigmaZMod_eq_sigmaBool]
  rw [sigmaBool_add, hc_sq]

end TraceAndSigmaFinite

section TraceAndSigmaFintype

variable {E : Type*} [Field E] [Fintype E] [Algebra (ZMod 2) E]

/-- The cardinality of a finite field `E` over `𝔽₂` equals `2 ^ [E : 𝔽₂]`. -/
theorem card_eq_two_pow_finrank :
    Fintype.card E = 2 ^ Module.finrank (ZMod 2) E := by
  rw [← Nat.card_eq_fintype_card, Module.natCard_eq_pow_finrank (K := ZMod 2) (V := E),
    Nat.card_zmod]

private lemma neg_one_pow_zmod_two_add (a b : ZMod 2) :
    (-1 : ℂ) ^ (a + b).val = (-1 : ℂ) ^ a.val * (-1 : ℂ) ^ b.val := by
  have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases hz2 a with rfl | rfl <;> rcases hz2 b with rfl | rfl
  · simp
  · simp
  · simp
  · change (-1 : ℂ) ^ (0 : ZMod 2).val = (-1 : ℂ) ^ (1 : ZMod 2).val * (-1 : ℂ) ^ (1 : ZMod 2).val
    rw [ZMod.val_zero, ZMod.val_one]
    norm_num

private lemma sum_neg_one_pow_trace_mul_eq_zero_of_ne_zero {w : E} (hw : w ≠ 0) :
    (∑ u : E, (-1 : ℂ) ^ (Algebra.trace (ZMod 2) E (u * w)).val) = 0 := by
  obtain ⟨a, ha⟩ := FiniteField.trace_surjective (K := ZMod 2) (L := E) 1
  let u₁ : E := a * w⁻¹
  have hu₁ : Algebra.trace (ZMod 2) E (u₁ * w) = 1 := by
    dsimp only [u₁]
    rw [mul_assoc, inv_mul_cancel₀ hw, mul_one, ha]
  set S : ℂ := ∑ u : E, (-1 : ℂ) ^ (Algebra.trace (ZMod 2) E (u * w)).val
  have hshift : S = -S := by
    calc
      S = ∑ u : E, (-1 : ℂ) ^ (Algebra.trace (ZMod 2) E ((u + u₁) * w)).val := by
        symm
        exact Equiv.sum_comp (Equiv.addRight u₁)
          (fun u ↦ (-1 : ℂ) ^ (Algebra.trace (ZMod 2) E (u * w)).val)
      _ = ∑ u : E, (-1 : ℂ) ^ (Algebra.trace (ZMod 2) E (u * w)).val * (-1 : ℂ) := by
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [add_mul, map_add, neg_one_pow_zmod_two_add, hu₁, ZMod.val_one, pow_one]
      _ = -S := by
        rw [← Finset.sum_mul, mul_neg_one]
  have htwo : (2 : ℂ) * S = 0 := by linear_combination hshift
  exact (mul_eq_zero.mp htwo).resolve_left two_ne_zero

/-- Twisted complex trace-transform vanishing criterion over a finite field `E` of characteristic
`2`: for any `h : E → ℂ` and `c : E`, the twisted transform
`u ↦ ∑ z, h z * (-1)^(Tr(u z) + σ(c, z)) * I^(Tr(c z))` equals `h 0` at every `u : E` if and only
if `h z = 0` for all `z ≠ 0`. -/
theorem forall_sum_sigmaBool_eq_apply_zero_iff (h : E → ℂ) (c : E) :
    (∀ u : E,
      ∑ z : E, h z *
        (-1 : ℂ) ^ (Algebra.trace (ZMod 2) E (u * z) + sigmaBool c z).val *
        Complex.I ^ (Algebra.trace (ZMod 2) E (c * z)).val = h 0) ↔
      ∀ z : E, z ≠ 0 → h z = 0 := by
  classical
  have : CharP E 2 := charP_two
  constructor
  · intro hall z₀ hz₀
    let g : E → ℂ := fun z ↦
      h z * (-1 : ℂ) ^ (sigmaBool c z).val *
        Complex.I ^ (Algebra.trace (ZMod 2) E (c * z)).val
    have hterm (u z : E) :
        h z * (-1 : ℂ) ^ (Algebra.trace (ZMod 2) E (u * z) + sigmaBool c z).val *
            Complex.I ^ (Algebra.trace (ZMod 2) E (c * z)).val =
          g z * (-1 : ℂ) ^ (Algebra.trace (ZMod 2) E (u * z)).val := by
      rw [neg_one_pow_zmod_two_add]
      dsimp only [g]
      ring
    have hrhs :
        (∑ u : E, h 0 * (-1 : ℂ) ^ (Algebra.trace (ZMod 2) E (u * z₀)).val) = 0 := by
      rw [← Finset.mul_sum, sum_neg_one_pow_trace_mul_eq_zero_of_ne_zero hz₀, mul_zero]
    have hlhs :
        (∑ u : E,
          (∑ z : E, g z * (-1 : ℂ) ^ (Algebra.trace (ZMod 2) E (u * z)).val) *
            (-1 : ℂ) ^ (Algebra.trace (ZMod 2) E (u * z₀)).val) =
          g z₀ * (Fintype.card E : ℂ) := by
      simp_rw [Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, ← neg_one_pow_zmod_two_add, ← map_add, ← mul_add]
      rw [Finset.sum_eq_single z₀]
      · rw [CharTwo.add_self_eq_zero]
        simp
      · intro z _ hzz₀
        have hsum_ne : z + z₀ ≠ 0 := fun h0 ↦ hzz₀ (CharTwo.add_eq_zero.mp h0)
        rw [sum_neg_one_pow_trace_mul_eq_zero_of_ne_zero hsum_ne, mul_zero]
      · intro hnot
        exact False.elim (hnot (Finset.mem_univ z₀))
    have heq : g z₀ * (Fintype.card E : ℂ) = 0 := by
      rw [← hlhs, ← hrhs]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      congr 1
      simpa only [hterm] using hall u
    have hcard_ne : (Fintype.card E : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hg0 : g z₀ = 0 := (mul_eq_zero.mp heq).resolve_right hcard_ne
    dsimp only [g] at hg0
    have hI_ne : Complex.I ^ (Algebra.trace (ZMod 2) E (c * z₀)).val ≠ 0 :=
      pow_ne_zero _ Complex.I_ne_zero
    have hneg_ne : (-1 : ℂ) ^ (sigmaBool c z₀).val ≠ 0 :=
      pow_ne_zero _ (by norm_num)
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hg0).resolve_right hI_ne)).resolve_right hneg_ne
  · intro hz u
    rw [Finset.sum_eq_single 0]
    · simp
    · intro z _ hz0
      rw [hz z hz0, zero_mul, zero_mul]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ 0))

/-- Twisted complex trace-transform vanishing criterion with `ZMod (2 ^ k)` parameter `c`:
`u ↦ ∑ z, h z * (-1)^(Tr(u z) + σ(c, z)) * I^(Tr(c₀ z))` equals `h 0` for all `u : E` if and only
if `h z = 0` for all `z ≠ 0`. -/
theorem forall_sum_sigmaZMod_eq_apply_zero_iff {k : ℕ} (h : E → ℂ) (c : ZMod (2 ^ k)) :
    (∀ u : E,
      ∑ z : E, h z *
        (-1 : ℂ) ^ (Algebra.trace (ZMod 2) E (u * z) + sigmaZMod c z).val *
        Complex.I ^ (Algebra.trace (ZMod 2) E (((c.val % 2 : ℕ) : E) * z)).val = h 0) ↔
      ∀ z : E, z ≠ 0 → h z = 0 := by
  simp_rw [sigmaZMod_eq_sigmaBool]
  exact forall_sum_sigmaBool_eq_apply_zero_iff h ((c.val % 2 : ℕ) : E)

end TraceAndSigmaFintype


/-! ### 2. Multivariate `s_2^c`, Hyperbolic Form `μ`, and Trace-Dual Coordinates -/


section S2AndHyperbolic

/-- For `c, x ∈ 𝔽₂ⁿ`, `s2Form c x` is the degree-2 elementary symmetric Boolean
form `s₂^c(x) = ∑_{0 ≤ i < j < n} (cᵢ xᵢ)(cⱼ xⱼ)`. -/
def s2Form {n : ℕ} (c x : Fin n → ZMod 2) : ZMod 2 :=
  ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 < p.2),
    (c p.1 * x p.1) * (c p.2 * x p.2)

/-- Definitional unfolding of `s2Form`. -/
theorem s2Form_def {n : ℕ} (c x : Fin n → ZMod 2) :
    s2Form c x =
      ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 < p.2),
        (c p.1 * x p.1) * (c p.2 * x p.2) := by
  rfl

@[simp, grind =]
theorem s2Form_zero_left {n : ℕ} (x : Fin n → ZMod 2) : s2Form 0 x = 0 := by
  simp [s2Form_def]

@[simp, grind =]
theorem s2Form_zero_right {n : ℕ} (c : Fin n → ZMod 2) : s2Form c 0 = 0 := by
  simp [s2Form_def]

/-- Scaling identity `s₂^c(x) = s₂^1(c ⊙ x)` for `s2Form`. -/
theorem s2Form_eq_ones_mul {n : ℕ} (c x : Fin n → ZMod 2) :
    s2Form c x = s2Form (fun _ ↦ 1) (c * x) := by
  simp [s2Form_def]

private lemma s2Form_eq_quadUpperForm {n : ℕ} (c x : Fin n → ZMod 2) :
    s2Form c x = quadUpperForm (c * x) := by
  rw [s2Form_def, quadUpperForm_def, Finset.sum_filter, ← Finset.sum_product',
    Finset.univ_product_univ]
  rfl

/-- Complex phase bridge between `s2Form c x`, `c ⬝ᵥ x`, and the integer Hamming
weight of `c * x`: `(-1)^(s₂^c(x)) * I^(c · x) = I^(∑ᵢ (cᵢ xᵢ).val)`. -/
theorem neg_one_pow_s2Form_mul_I_pow_dotProduct {n : ℕ} (c x : Fin n → ZMod 2) :
    (-1 : ℂ) ^ (s2Form c x).val * Complex.I ^ (c ⬝ᵥ x).val =
      Complex.I ^ (∑ i : Fin n, (c i * x i).val) := by
  rw [s2Form_eq_quadUpperForm]
  have hdot : c ⬝ᵥ x = allOnesForm (c * x) := by
    simp [dotProduct, allOnesForm_def]
  rw [hdot]
  suffices hgen : ∀ {m : ℕ} (y : Fin m → ZMod 2),
      (-1 : ℂ) ^ (quadUpperForm y).val * Complex.I ^ (allOnesForm y).val =
        Complex.I ^ (∑ i : Fin m, (y i).val) from hgen (c * x)
  intro m
  induction m with
  | zero =>
    intro y
    rw [Subsingleton.elim y 0, quadUpperForm_zero, allOnesForm_zero]
    simp
  | succ m ih =>
    intro y
    have ih' := ih (y ∘ Fin.castSucc)
    simp only [Function.comp_apply] at ih'
    rw [quadUpperForm_snoc, allOnesForm_snoc, Fin.sum_univ_castSucc, pow_add, ← ih']
    have hstep : ∀ q a b : ZMod 2,
        (-1 : ℂ) ^ (q + a * b).val * Complex.I ^ (a + b).val =
          (-1 : ℂ) ^ q.val * Complex.I ^ a.val * Complex.I ^ b.val := by
      have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
      intro q a b
      rcases hz2 b with rfl | rfl
      · simp
      · rcases hz2 a with rfl | rfl
        · simp
        · rcases hz2 q with rfl | rfl
          · change (-1 : ℂ) ^ (1 : ZMod 2).val * Complex.I ^ (0 : ZMod 2).val =
              (-1 : ℂ) ^ (0 : ZMod 2).val * Complex.I ^ (1 : ZMod 2).val *
                Complex.I ^ (1 : ZMod 2).val
            rw [ZMod.val_zero, ZMod.val_one]
            norm_num [Complex.I_sq]
          · change (-1 : ℂ) ^ (0 : ZMod 2).val * Complex.I ^ (0 : ZMod 2).val =
              (-1 : ℂ) ^ (1 : ZMod 2).val * Complex.I ^ (1 : ZMod 2).val *
                Complex.I ^ (1 : ZMod 2).val
            rw [ZMod.val_zero, ZMod.val_one]
            norm_num [Complex.I_sq]
    exact hstep (quadUpperForm (y ∘ Fin.castSucc)) (allOnesForm (y ∘ Fin.castSucc)) (y (Fin.last m))

/-- Polarization identity for `s2Form`:
`s₂^c(x + y) = s₂^c(x) + s₂^c(y) + (c · x)(c · y) + c · (x ⊙ y)`. -/
theorem s2Form_add {n : ℕ} (c x y : Fin n → ZMod 2) :
    s2Form c (x + y) = s2Form c x + s2Form c y + (c ⬝ᵥ x) * (c ⬝ᵥ y) + c ⬝ᵥ (x * y) := by
  rw [s2Form_def, s2Form_def, s2Form_def]
  have hmul_add :
      (∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 < p.2),
          (c p.1 * (x + y) p.1) * (c p.2 * (x + y) p.2)) =
        ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p ↦ p.1 < p.2),
          (c p.1 * x p.1 + c p.1 * y p.1) * (c p.2 * x p.2 + c p.2 * y p.2) := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp [mul_add]
  rw [hmul_add, strictUpperSum_add (fun i ↦ c i * x i) (fun i ↦ c i * y i)]
  have hdiag : (∑ i : Fin n, (c i * x i) * (c i * y i)) = c ⬝ᵥ (x * y) := by
    simp only [dotProduct, Pi.mul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hci : c i * c i = c i := by
      generalize c i = a
      fin_cases a <;> rfl
    calc
      (c i * x i) * (c i * y i) = (c i * c i) * (x i * y i) := by ring
      _ = c i * (x i * y i) := by rw [hci]
  rw [hdiag]
  rfl

/-- Standard hyperbolic quadratic Boolean form `μ(x) = ∑_{i=0}^{m-1} xᵢ x_{m+i}` on `𝔽₂^{2m}`. -/
def hyperbolicForm {m : ℕ} (x : Fin (2 * m) → ZMod 2) : ZMod 2 :=
  ∑ i : Fin m, x ⟨i.val, by omega⟩ * x ⟨m + i.val, by omega⟩

/-- Definitional unfolding of `hyperbolicForm`. -/
theorem hyperbolicForm_def {m : ℕ} (x : Fin (2 * m) → ZMod 2) :
    hyperbolicForm x = ∑ i : Fin m, x ⟨i.val, by omega⟩ * x ⟨m + i.val, by omega⟩ := by
  rfl

@[simp, grind =]
theorem hyperbolicForm_zero {m : ℕ} : hyperbolicForm (0 : Fin (2 * m) → ZMod 2) = 0 := by
  simp [hyperbolicForm_def]

/-- Polarization identity for `hyperbolicForm`:
`μ(x + y) = μ(x) + μ(y) + ∑_{i=0}^{m-1} (xᵢ y_{m+i} + yᵢ x_{m+i})`. -/
theorem hyperbolicForm_add {m : ℕ} (x y : Fin (2 * m) → ZMod 2) :
    hyperbolicForm (x + y) =
      hyperbolicForm x + hyperbolicForm y +
        ∑ i : Fin m,
          (x ⟨i.val, by omega⟩ * y ⟨m + i.val, by omega⟩ +
            y ⟨i.val, by omega⟩ * x ⟨m + i.val, by omega⟩) := by
  simp only [hyperbolicForm_def, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

end S2AndHyperbolic


/-- Coordinate split `(Fin (2 * m) → ZMod 2) ≃ₗ[ZMod 2] (Fin m → ZMod 2) × (Fin m → ZMod 2)`
separating the first `m` and last `m` entries. -/
def splitTwoMulEquiv (m : ℕ) :
    (Fin (2 * m) → ZMod 2) ≃ₗ[ZMod 2] (Fin m → ZMod 2) × (Fin m → ZMod 2) where
  toFun z := (fun i ↦ z ⟨i.val, by omega⟩, fun i ↦ z ⟨m + i.val, by omega⟩)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun p k := if hk : k.val < m then p.1 ⟨k.val, hk⟩ else p.2 ⟨k.val - m, by omega⟩
  left_inv z := by
    ext k
    dsimp only
    split_ifs with hk
    · rfl
    · congr 1
      simp only [Fin.ext_iff]
      omega
  right_inv p := by
    rcases p with ⟨u, v⟩
    refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
    · have hi : i.val < m := i.isLt
      dsimp only
      split_ifs
      rfl
    · dsimp only
      split_ifs with hlt
      · omega
      · congr 1
        simp only [Fin.ext_iff]
        omega


section HyperbolicEquiv

private def snocPairEquiv (m : ℕ) :
    (((Fin m → ZMod 2) × (Fin m → ZMod 2)) × (Fin 2 → ZMod 2)) ≃ₗ[ZMod 2]
      (Fin (m + 1) → ZMod 2) × (Fin (m + 1) → ZMod 2) where
  toFun p := (Fin.snoc p.1.1 (p.2 0), Fin.snoc p.1.2 (p.2 1))
  map_add' p q := by
    refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) <;>
      refine Fin.lastCases (by simp) (fun j ↦ by simp) i
  map_smul' c p := by
    refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_) <;>
      refine Fin.lastCases (by simp) (fun j ↦ by simp) i
  invFun q := ((q.1 ∘ Fin.castSucc, q.2 ∘ Fin.castSucc),
    fun t ↦ if t = 0 then q.1 (Fin.last m) else q.2 (Fin.last m))
  left_inv p := by
    rcases p with ⟨⟨u, v⟩, y⟩
    refine Prod.ext (Prod.ext (funext fun i ↦ by simp) (funext fun i ↦ by simp))
      (funext fun t ↦ ?_)
    have ht2 : ∀ s : Fin 2, s = 0 ∨ s = 1 := by decide
    rcases ht2 t with rfl | rfl
    · dsimp only
      simp
    · have h10 : (1 : Fin 2) ≠ 0 := by decide
      dsimp only
      simp [h10]
  right_inv q := by
    rcases q with ⟨U, V⟩
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    refine Prod.ext (funext fun i ↦ ?_) (funext fun i ↦ ?_)
    · refine Fin.lastCases (by simp) (fun j ↦ by simp) i
    · refine Fin.lastCases (by simp [h10]) (fun j ↦ by simp) i

private def interleaveHyperbolic (m : ℕ) :
    ((Fin (2 * m) → ZMod 2) × (Fin 2 → ZMod 2)) ≃ₗ[ZMod 2] (Fin (2 * (m + 1)) → ZMod 2) :=
  (((splitTwoMulEquiv m).prodCongr (LinearEquiv.refl (ZMod 2) (Fin 2 → ZMod 2))).trans
    (snocPairEquiv m)).trans (splitTwoMulEquiv (m + 1)).symm

private lemma hyperbolicForm_splitTwoMulEquiv_symm (m : ℕ) (u v : Fin m → ZMod 2) :
    hyperbolicForm ((splitTwoMulEquiv m).symm (u, v)) = u ⬝ᵥ v := by
  rw [hyperbolicForm_def, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hleft : (splitTwoMulEquiv m).symm (u, v) ⟨i.val, by omega⟩ = u i := by
    have hi : i.val < m := i.isLt
    change (if hk : i.val < m then u ⟨i.val, hk⟩ else v ⟨i.val - m, _⟩) = u i
    split_ifs
    rfl
  have hright : (splitTwoMulEquiv m).symm (u, v) ⟨m + i.val, by omega⟩ = v i := by
    change (if hk : m + i.val < m then u ⟨m + i.val, hk⟩ else v ⟨m + i.val - m, _⟩) = v i
    split_ifs with hk
    · omega
    · congr 1
      simp only [Fin.ext_iff]
      omega
  rw [hleft, hright]

private lemma hyperbolicForm_interleaveHyperbolic (m : ℕ)
    (w : Fin (2 * m) → ZMod 2) (y : Fin 2 → ZMod 2) :
    hyperbolicForm (interleaveHyperbolic m (w, y)) = hyperbolicForm w + y 0 * y 1 := by
  have hw : w = (splitTwoMulEquiv m).symm (splitTwoMulEquiv m w) :=
    ((splitTwoMulEquiv m).symm_apply_apply w).symm
  conv_rhs => rw [hw, hyperbolicForm_splitTwoMulEquiv_symm]
  change hyperbolicForm ((splitTwoMulEquiv (m + 1)).symm
    (Fin.snoc (splitTwoMulEquiv m w).1 (y 0), Fin.snoc (splitTwoMulEquiv m w).2 (y 1))) = _
  rw [hyperbolicForm_splitTwoMulEquiv_symm, dotProduct, Fin.sum_univ_castSucc]
  simp [dotProduct]

/-- Every even-variable all-ones quadratic Boolean form `s₂^1` on `𝔽₂^{2m}` reduces via an
invertible `𝔽₂`-linear transformation `A ∈ GL(2m, 𝔽₂)` and a linear form `u ⬝ᵥ x` to the standard
hyperbolic form `hyperbolicForm`:
`s₂^1(x) = μ(A x) + u · x`. -/
theorem exists_linearEquiv_s2Form_ones_eq_hyperbolicForm (m : ℕ) :
    ∃ (A : (Fin (2 * m) → ZMod 2) ≃ₗ[ZMod 2] (Fin (2 * m) → ZMod 2))
      (u : Fin (2 * m) → ZMod 2),
      ∀ x : Fin (2 * m) → ZMod 2, s2Form (fun _ ↦ 1) x = hyperbolicForm (A x) + u ⬝ᵥ x := by
  induction m with
  | zero =>
    refine ⟨LinearEquiv.refl (ZMod 2) (Fin 0 → ZMod 2), 0, fun x ↦ ?_⟩
    have hx : x = 0 := funext fun i ↦ Fin.elim0 i
    rw [hx, s2Form_zero_right]
    simp
  | succ m ih =>
    rcases ih with ⟨Am, um, hAm⟩
    let A' : (Fin (2 * (m + 1)) → ZMod 2) ≃ₗ[ZMod 2] (Fin (2 * (m + 1)) → ZMod 2) :=
      (symplecticBlockSplit (2 * m)).trans
        ((Am.prodCongr (LinearEquiv.refl (ZMod 2) (Fin 2 → ZMod 2))).trans
          (interleaveHyperbolic m))
    let u' : Fin (2 * (m + 1)) → ZMod 2 := Fin.addCases (um + fun _ ↦ 1) 0
    refine ⟨A', u', fun z ↦ ?_⟩
    have hsplit : z = (symplecticBlockSplit (2 * m)).symm (symplecticBlockSplit (2 * m) z) :=
      ((symplecticBlockSplit (2 * m)).symm_apply_apply z).symm
    have hones : ∀ {k : ℕ}, (fun _ : Fin k ↦ (1 : ZMod 2)) = 1 := rfl
    have hquad :
        s2Form (fun _ ↦ 1) z =
          s2Form (fun _ ↦ 1) (symplecticBlockSplit (2 * m) z).1 +
            allOnesForm (symplecticBlockSplit (2 * m) z).1 +
            (symplecticBlockSplit (2 * m) z).2 0 * (symplecticBlockSplit (2 * m) z).2 1 := by
      have hql := quadLinearForm_symplecticBlockSplit_symm (n := 2 * m) 0
        (symplecticBlockSplit (2 * m) z).1 (symplecticBlockSplit (2 * m) z).2
      rw [← hsplit] at hql
      rw [s2Form_eq_quadUpperForm, hones, one_mul, s2Form_eq_quadUpperForm, hones, one_mul]
      simpa [quadLinearForm_apply] using hql
    have hdot :
        u' ⬝ᵥ z =
          um ⬝ᵥ (symplecticBlockSplit (2 * m) z).1 +
            allOnesForm (symplecticBlockSplit (2 * m) z).1 := by
      change Fin.addCases (um + fun _ ↦ 1) (0 : Fin 2 → ZMod 2) ⬝ᵥ z = _
      simp only [dotProduct, Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right,
        Pi.add_apply, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
        symplecticBlockSplit_apply, allOnesForm_def, add_mul, Finset.sum_add_distrib, one_mul]
      rfl
    have hhyp :
        hyperbolicForm (A' z) =
          hyperbolicForm (Am (symplecticBlockSplit (2 * m) z).1) +
            (symplecticBlockSplit (2 * m) z).2 0 * (symplecticBlockSplit (2 * m) z).2 1 :=
      hyperbolicForm_interleaveHyperbolic m
        (Am (symplecticBlockSplit (2 * m) z).1) (symplecticBlockSplit (2 * m) z).2
    rw [hquad, hAm (symplecticBlockSplit (2 * m) z).1, hhyp, hdot]
    ring

end HyperbolicEquiv



section TraceDualCoordinates

variable {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E]

/-- Given a finite field `E` over `𝔽₂` with `Module.finrank (ZMod 2) E = m`,
`traceDualPairEquiv hm` is an `𝔽₂`-linear isomorphism
`(Fin (2 * m) → ZMod 2) ≃ₗ[ZMod 2] E × E` pairing the first `m` coordinates against an `𝔽₂`-basis
of `E` and the last `m` coordinates against its `Algebra.traceForm (ZMod 2) E`-dual basis. -/
noncomputable def traceDualPairEquiv {m : ℕ} (hm : Module.finrank (ZMod 2) E = m) :
    (Fin (2 * m) → ZMod 2) ≃ₗ[ZMod 2] E × E :=
  let b : Module.Basis (Fin m) (ZMod 2) E := Module.finBasisOfFinrankEq (ZMod 2) E hm
  let b' : Module.Basis (Fin m) (ZMod 2) E :=
    (Algebra.traceForm (ZMod 2) E).dualBasis (_root_.traceForm_nondegenerate (ZMod 2) E) b
  (splitTwoMulEquiv m).trans (b.equivFun.symm.prodCongr b'.equivFun.symm)

/-- Definitional unfolding of `traceDualPairEquiv` in terms of
`Module.finBasisOfFinrankEq` and its `Algebra.traceForm` dual basis. -/
theorem traceDualPairEquiv_def {m : ℕ} (hm : Module.finrank (ZMod 2) E = m)
    (z : Fin (2 * m) → ZMod 2) :
    traceDualPairEquiv hm z =
      let b : Module.Basis (Fin m) (ZMod 2) E := Module.finBasisOfFinrankEq (ZMod 2) E hm
      let b' : Module.Basis (Fin m) (ZMod 2) E :=
        (Algebra.traceForm (ZMod 2) E).dualBasis (_root_.traceForm_nondegenerate (ZMod 2) E) b
      (∑ i : Fin m, z ⟨i.val, by omega⟩ • b i, ∑ i : Fin m, z ⟨m + i.val, by omega⟩ • b' i) := by
  simp only [traceDualPairEquiv, splitTwoMulEquiv, LinearEquiv.trans_apply, LinearEquiv.coe_mk,
    LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.prodCongr_apply,
    Module.Basis.equivFun_symm_apply]

/-- Under `traceDualPairEquiv hm`, the absolute trace of the product of the two `E`
components equals `hyperbolicForm`:
`Tr((traceDualPairEquiv hm z).1 * (traceDualPairEquiv hm z).2) = μ(z)`. -/
@[simp, grind =]
theorem trace_traceDualPairEquiv {m : ℕ} (hm : Module.finrank (ZMod 2) E = m)
    (z : Fin (2 * m) → ZMod 2) :
    Algebra.trace (ZMod 2) E ((traceDualPairEquiv hm z).1 * (traceDualPairEquiv hm z).2) =
      hyperbolicForm z := by
  rw [traceDualPairEquiv_def, hyperbolicForm_def]
  dsimp only
  set b : Module.Basis (Fin m) (ZMod 2) E := Module.finBasisOfFinrankEq (ZMod 2) E hm
  set b' : Module.Basis (Fin m) (ZMod 2) E :=
    (Algebra.traceForm (ZMod 2) E).dualBasis (_root_.traceForm_nondegenerate (ZMod 2) E) b
  rw [Finset.sum_mul_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum]
  have hpair (j : Fin m) :
      Algebra.trace (ZMod 2) E
          ((z ⟨i.val, by omega⟩ • b i) * (z ⟨m + j.val, by omega⟩ • b' j)) =
        if i = j then z ⟨i.val, by omega⟩ * z ⟨m + j.val, by omega⟩ else 0 := by
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, LinearMap.map_smul, LinearMap.map_smul,
      smul_eq_mul, smul_eq_mul, ← Algebra.traceForm_apply (ZMod 2),
      LinearMap.BilinForm.apply_dualBasis_right (_root_.traceForm_nondegenerate (ZMod 2) E)
        (Algebra.traceForm_isSymm (ZMod 2)) b i j]
    split_ifs <;> ring
  simp_rw [hpair]
  simp

/-- Evaluating `hyperbolicForm` on `(traceDualPairEquiv hm).symm p` recovers the
absolute trace `Algebra.trace (ZMod 2) E (p.1 * p.2)`. -/
@[simp, grind =]
theorem hyperbolicForm_traceDualPairEquiv_symm {m : ℕ} (hm : Module.finrank (ZMod 2) E = m)
    (p : E × E) :
    hyperbolicForm ((traceDualPairEquiv hm).symm p) =
      Algebra.trace (ZMod 2) E (p.1 * p.2) := by
  simpa using (trace_traceDualPairEquiv hm ((traceDualPairEquiv hm).symm p)).symm

end TraceDualCoordinates


end Papers.arxiv_2402_05677
