module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peng Han, Keli Pu, "The characterization of
   hyper-bent function with multiple trace terms in the extension field", arXiv:2407.01946 (v1),
   https://arxiv.org/abs/2407.01946. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.Finite.SubfieldLattice
public import Mathlib.FieldTheory.Finite.Trace
public import Mathlib.RingTheory.Polynomial.Dickson
public import Mathlib.RingTheory.RootsOfUnity.Basic
public import TauCeti.FieldTheory.Finite.RootsOfUnity

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Foundations for Hyper-Bent Functions over $\mathbb{F}_{2^{2m}}$

This module establishes the finite-field tower $\mathbb{F}_2 \subset \mathbb{F}_{2^m} \subset
\mathbb{F}_{2^{2m}}$ ($m$ odd), trace functions, sign characters, Walsh--Hadamard and extended
Walsh--Hadamard transforms, bent and hyper-bent Boolean functions, the cyclic group $U_{2^m + 1}$
of $(2^m + 1)$-st roots of unity, the Dillon--Charpin--Gong exponential sum $\Lambda(f)$, and
binary Dickson polynomial evaluations.

## Main declarations

* `Papers.arxiv_2407_01946.subFieldM`, `Papers.arxiv_2407_01946.subFieldFour`: canonical
  intermediate fields $\mathbb{F}_{2^m}$ and $\mathbb{F}_4$ inside $\mathbb{F}_{2^{2m}}$.
* `Papers.arxiv_2407_01946.absTrace`, `Papers.arxiv_2407_01946.subTrace`,
  `Papers.arxiv_2407_01946.fourTrace`, `Papers.arxiv_2407_01946.relTraceM`: absolute and
  relative trace maps and transitivity identities.
* `Papers.arxiv_2407_01946.signChar`, `Papers.arxiv_2407_01946.hammingWeight`,
  `Papers.arxiv_2407_01946.walshTransform`, `Papers.arxiv_2407_01946.extendedWalshTransform`,
  `Papers.arxiv_2407_01946.IsBent`, `Papers.arxiv_2407_01946.IsHyperBent`,
  `Papers.arxiv_2407_01946.hyperBentSum`: Walsh--Hadamard transforms, Parseval's identity, and
  the $\Lambda(f) = 1$ characterization of hyper-bent functions.
* `Papers.arxiv_2407_01946.dicksonEval`, `Papers.arxiv_2407_01946.dicksonCoeff`,
  `Papers.arxiv_2407_01946.dicksonEval_eq_sum_charTwo`: evaluation and explicit binomial
  expansion of binary Dickson polynomials $D_r(X) \in \mathbb{F}_2[X]$.

## Source correspondence

Corresponds to `cas-sc-template.tex` Sections 1--2:
* Walsh--Hadamard transform, Parseval's relation, bent and extended Walsh--Hadamard transform
  (Section 1, lines 204--212).
* Trace functions, transitivity, Hamming weight, and $\Lambda(f)$ criterion (Section 2.1,
  lines 278--292).
* Dickson polynomials $D_r(X)$ and composition/evaluation laws (Section 2.3, lines 309--317).

## Formalization Notes

In Section 2.1 (line 292), the equivalence between hyper-bentness and $\Lambda(f) = 1$ requires
$m \ge 3$ (for $m = 1$, $n = 2$, the indicator of $\mathbb{F}_4^\times$ is hyper-bent with
$\Lambda(f) = -3 \ne 1$). Both the sufficiency for all odd $m \ge 1$ and the full equivalence
for odd $m \ge 3$ are proved below.
-/

public section

namespace Papers.arxiv_2407_01946

open Polynomial

/-! ### 1. Subfields $\mathbb{F}_{2^m}$ and $\mathbb{F}_4$ of $\mathbb{F}_{2^{2m}}$ -/

section Subfields

variable (F : Type*) [Field F] [Algebra (ZMod 2) F]

/-- The intermediate field $\mathbb{F}_{2^m} = \{x \in F \mid x^{2^m} = x\}$ over $\mathbb{F}_2$. -/
noncomputable def subFieldM (m : ℕ) : IntermediateField (ZMod 2) F :=
  IntermediateField.frobeniusPow (ZMod 2) F m

/-- The intermediate field $\mathbb{F}_4 = \{x \in F \mid x^4 = x\}$ over $\mathbb{F}_2$. -/
noncomputable def subFieldFour : IntermediateField (ZMod 2) F :=
  IntermediateField.frobeniusPow (ZMod 2) F 2

variable {F}

/-- Definitional unfolding of `subFieldM`. -/
lemma subFieldM_def (m : ℕ) :
    subFieldM F m = IntermediateField.frobeniusPow (ZMod 2) F m := by
  unfold subFieldM
  rfl

/-- Definitional unfolding of `subFieldFour`. -/
lemma subFieldFour_def :
    subFieldFour F = IntermediateField.frobeniusPow (ZMod 2) F 2 := by
  unfold subFieldFour
  rfl

/-- Membership in `subFieldM F m` holds iff `x ^ (2 ^ m) = x`. -/
@[simp, grind =]
lemma mem_subFieldM_iff {m : ℕ} {x : F} :
    x ∈ subFieldM F m ↔ x ^ (2 ^ m) = x := by
  rw [subFieldM_def, IntermediateField.mem_frobeniusPow, Nat.card_zmod]

/-- Membership in `subFieldFour F` holds iff `x ^ 4 = x`. -/
@[simp, grind =]
lemma mem_subFieldFour_iff {x : F} :
    x ∈ subFieldFour F ↔ x ^ 4 = x := by
  rw [subFieldFour_def, IntermediateField.mem_frobeniusPow, Nat.card_zmod]
  norm_num

/-- In a field of cardinality $2^{2m}$, `subFieldM F m` has degree $m$ over $\mathbb{F}_2$. -/
lemma finrank_subFieldM [Finite F] {m : ℕ} (hcard : Nat.card F = 2 ^ (2 * m)) :
    Module.finrank (ZMod 2) (subFieldM F m) = m := by
  have hfin : Module.finrank (ZMod 2) F = 2 * m := by
    have hc := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := F)
    rw [hcard, Nat.card_zmod] at hc
    exact (Nat.pow_right_injective (by decide : 1 < 2) hc).symm
  rw [subFieldM_def,
    IntermediateField.finrank_frobeniusPow_of_dvd (by rw [hfin]; exact dvd_mul_left m 2)]

/-- In a field of cardinality $2^{2m}$, `subFieldM F m` has cardinality $2^m$. -/
lemma card_subFieldM [Finite F] {m : ℕ} (hcard : Nat.card F = 2 ^ (2 * m)) :
    Nat.card (subFieldM F m) = 2 ^ m := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod, finrank_subFieldM hcard]

/-- In a field of cardinality $2^{2m}$, `F` has degree $2$ over `subFieldM F m`. -/
lemma finrank_over_subFieldM [Finite F] {m : ℕ} (hcard : Nat.card F = 2 ^ (2 * m)) :
    Module.finrank (subFieldM F m) F = 2 := by
  have hfin : Module.finrank (ZMod 2) F = 2 * m := by
    have hc := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := F)
    rw [hcard, Nat.card_zmod] at hc
    exact (Nat.pow_right_injective (by decide : 1 < 2) hc).symm
  have hmul := Module.finrank_mul_finrank (ZMod 2) (subFieldM F m) F
  rw [finrank_subFieldM hcard, hfin] at hmul
  have hm : 0 < m := by
    by_contra h0
    simp only [not_lt, nonpos_iff_eq_zero] at h0
    subst h0
    simp only [mul_zero, pow_zero] at hcard
    have := Finite.one_lt_card (α := F)
    omega
  exact mul_left_cancel₀ hm.ne' (hmul.trans (mul_comm 2 m))

/-- In a field of cardinality $2^{2m}$ with $m \ge 1$, `subFieldFour F` has degree $2$ over
$\mathbb{F}_2$. -/
lemma finrank_subFieldFour [Finite F] {m : ℕ} (hcard : Nat.card F = 2 ^ (2 * m)) :
    Module.finrank (ZMod 2) (subFieldFour F) = 2 := by
  have hfin : Module.finrank (ZMod 2) F = 2 * m := by
    have hc := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := F)
    rw [hcard, Nat.card_zmod] at hc
    exact (Nat.pow_right_injective (by decide : 1 < 2) hc).symm
  rw [subFieldFour_def,
    IntermediateField.finrank_frobeniusPow_of_dvd (by rw [hfin]; exact dvd_mul_right 2 m)]

/-- In a field of cardinality $2^{2m}$ with $m \ge 1$, `subFieldFour F` has cardinality $4$. -/
lemma card_subFieldFour [Finite F] {m : ℕ} (hcard : Nat.card F = 2 ^ (2 * m)) :
    Nat.card (subFieldFour F) = 4 := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod, finrank_subFieldFour hcard]
  norm_num

end Subfields

/-! ### 2. Trace Functions and Transitivity -/

section Traces

variable {F : Type*} [Field F]

/-- The relative trace $\mathrm{Tr}^{2m}_m(x) = x + x^{2^m}$ into $\mathbb{F}_{2^m}$. -/
def relTraceM (m : ℕ) (x : F) : F :=
  x + x ^ (2 ^ m)

/-- Definitional unfolding of `relTraceM`. -/
lemma relTraceM_def (m : ℕ) (x : F) : relTraceM m x = x + x ^ (2 ^ m) := by
  unfold relTraceM
  rfl

variable [Algebra (ZMod 2) F]

/-- The absolute trace $\mathrm{Tr}^n_1 : F \to \mathbb{F}_2$. -/
noncomputable def absTrace (x : F) : ZMod 2 :=
  Algebra.trace (ZMod 2) F x

/-- The subfield trace $\mathrm{Tr}^m_1 : \mathbb{F}_{2^m} \to \mathbb{F}_2$. -/
noncomputable def subTrace (m : ℕ) (x : subFieldM F m) : ZMod 2 :=
  Algebra.trace (ZMod 2) (subFieldM F m) x

/-- The quadratic subfield trace $\mathrm{Tr}^2_1 : \mathbb{F}_4 \to \mathbb{F}_2$. -/
noncomputable def fourTrace (x : subFieldFour F) : ZMod 2 :=
  Algebra.trace (ZMod 2) (subFieldFour F) x

/-- Definitional unfolding of `absTrace`. -/
lemma absTrace_def (x : F) : absTrace x = Algebra.trace (ZMod 2) F x := by
  unfold absTrace
  rfl

/-- Definitional unfolding of `subTrace`. -/
lemma subTrace_def (m : ℕ) (x : subFieldM F m) :
    subTrace m x = Algebra.trace (ZMod 2) (subFieldM F m) x := by
  unfold subTrace
  rfl

/-- Definitional unfolding of `fourTrace`. -/
lemma fourTrace_def (x : subFieldFour F) :
    fourTrace x = Algebra.trace (ZMod 2) (subFieldFour F) x := by
  unfold fourTrace
  rfl

@[simp] lemma absTrace_zero : absTrace (0 : F) = 0 := by rw [absTrace_def, map_zero]
@[simp] lemma absTrace_add (x y : F) : absTrace (x + y) = absTrace x + absTrace y := by
  rw [absTrace_def, map_add, absTrace_def, absTrace_def]
@[simp] lemma subTrace_zero (m : ℕ) : subTrace m (0 : subFieldM F m) = 0 := by
  rw [subTrace_def, map_zero]
@[simp] lemma subTrace_add (m : ℕ) (x y : subFieldM F m) :
    subTrace m (x + y) = subTrace m x + subTrace m y := by
  rw [subTrace_def, map_add, subTrace_def, subTrace_def]
@[simp] lemma fourTrace_zero : fourTrace (0 : subFieldFour F) = 0 := by
  rw [fourTrace_def, map_zero]
@[simp] lemma fourTrace_add (x y : subFieldFour F) :
    fourTrace (x + y) = fourTrace x + fourTrace y := by
  rw [fourTrace_def, map_add, fourTrace_def, fourTrace_def]

private lemma trace_sq_eq_trace {K : Type*} [Field K] [Finite K] [Algebra (ZMod 2) K] [CharP K 2]
    (x : K) : Algebra.trace (ZMod 2) K (x ^ 2) = Algebra.trace (ZMod 2) K x := by
  let _ := Fintype.ofFinite K
  have _ : PerfectRing K 2 := inferInstance
  let φ : K ≃ₐ[ZMod 2] K := FiniteField.frobeniusAlgEquiv (K := ZMod 2) (R := K) 2
  have h : x ^ 2 = φ x := by
    change x ^ 2 = x ^ Fintype.card (ZMod 2)
    rw [ZMod.card]
  rw [h, Algebra.trace_apply, Algebra.trace_apply,
    show Algebra.lmul (ZMod 2) K (φ x) = φ.toLinearEquiv.conj (Algebra.lmul (ZMod 2) K x) from by
      ext v
      change φ x * v = φ (x * φ.symm v)
      rw [map_mul, AlgEquiv.apply_symm_apply],
    LinearMap.trace_conj']

/-- In characteristic $2$, $\mathrm{Tr}^n_1(x^2) = \mathrm{Tr}^n_1(x)$. -/
@[simp]
lemma absTrace_sq [Finite F] [CharP F 2] (x : F) : absTrace (x ^ 2) = absTrace x := by
  rw [absTrace_def, absTrace_def, trace_sq_eq_trace]

/-- In characteristic $2$, $\mathrm{Tr}^m_1(x^2) = \mathrm{Tr}^m_1(x)$. -/
@[simp]
lemma subTrace_sq [Finite F] [CharP F 2] (m : ℕ) (x : subFieldM F m) :
    subTrace m (x ^ 2) = subTrace m x := by
  have _ : Finite (subFieldM F m) := Subtype.finite
  rw [subTrace_def, subTrace_def, trace_sq_eq_trace]

/-- In characteristic $2$, $\mathrm{Tr}^2_1(x^2) = \mathrm{Tr}^2_1(x)$. -/
@[simp]
lemma fourTrace_sq [Finite F] [CharP F 2] (x : subFieldFour F) :
    fourTrace (x ^ 2) = fourTrace x := by
  have _ : Finite (subFieldFour F) := Subtype.finite
  rw [fourTrace_def, fourTrace_def, trace_sq_eq_trace]

/-- Explicit polynomial formula for `subTrace`:
`(subTrace m x : F) = ∑ i ∈ range m, x ^ (2 ^ i)`. -/
lemma algebraMap_subTrace_eq_sum_pow [Finite F] {m : ℕ} (hcard : Nat.card F = 2 ^ (2 * m))
    (x : subFieldM F m) :
    (algebraMap (ZMod 2) F) (subTrace m x) = ∑ i ∈ Finset.range m, (x : F) ^ (2 ^ i) := by
  have _ : Finite (subFieldM F m) := Subtype.finite
  have h1 := FiniteField.algebraMap_trace_eq_sum_pow (ZMod 2) (subFieldM F m) x
  rw [finrank_subFieldM hcard, Nat.card_zmod] at h1
  have h2 := congrArg (algebraMap (subFieldM F m) F) h1
  rw [← IsScalarTower.algebraMap_apply (ZMod 2) (subFieldM F m) F, map_sum] at h2
  simpa [subTrace_def] using h2

/-- Explicit formula for `fourTrace`: `(fourTrace x : F) = x + x ^ 2`. -/
lemma algebraMap_fourTrace_eq_add_sq [Finite F] {m : ℕ}
    (hcard : Nat.card F = 2 ^ (2 * m)) (x : subFieldFour F) :
    (algebraMap (ZMod 2) F) (fourTrace x) = (x : F) + (x : F) ^ 2 := by
  have _ : Finite (subFieldFour F) := Subtype.finite
  have h1 := FiniteField.algebraMap_trace_eq_sum_pow (ZMod 2) (subFieldFour F) x
  rw [finrank_subFieldFour hcard, Nat.card_zmod] at h1
  have h2 := congrArg (algebraMap (subFieldFour F) F) h1
  rw [← IsScalarTower.algebraMap_apply (ZMod 2) (subFieldFour F) F, map_sum,
    Finset.sum_range_succ, Finset.sum_range_one] at h2
  simpa [fourTrace_def] using h2

/-- `relTraceM m x` lies in `subFieldM F m` when `Nat.card F = 2 ^ (2 * m)`. -/
lemma relTraceM_mem_subFieldM [Finite F] [CharP F 2] {m : ℕ} (hcard : Nat.card F = 2 ^ (2 * m))
    (x : F) :
    relTraceM m x ∈ subFieldM F m := by
  let _ := Fintype.ofFinite F
  rw [mem_subFieldM_iff, relTraceM_def, add_pow_char_pow, ← pow_mul, ← pow_add,
    show m + m = 2 * m by omega, ← hcard, Nat.card_eq_fintype_card, FiniteField.pow_card, add_comm]

/-- Over a field of cardinality $2^{2m}$, the relative algebraic trace
$\mathrm{Tr}^{2m}_m(x)$ coincides with `relTraceM m x`. -/
theorem coe_algebra_trace_subFieldM_eq_relTraceM [Finite F] {m : ℕ}
    (hcard : Nat.card F = 2 ^ (2 * m)) (x : F) :
    ((Algebra.trace (subFieldM F m) F x : subFieldM F m) : F) = relTraceM m x := by
  have _ : Finite (subFieldM F m) := Subtype.finite
  have h1 := FiniteField.algebraMap_trace_eq_sum_pow (subFieldM F m) F x
  rw [finrank_over_subFieldM hcard, card_subFieldM hcard,
    Finset.sum_range_succ, Finset.sum_range_one] at h1
  simpa [relTraceM_def] using h1

/-- Transitivity of trace $\mathrm{Tr}^{2m}_1(x) = \mathrm{Tr}^m_1(x + x^{2^m})$. -/
theorem absTrace_eq_subTrace_relTraceM [Finite F] [CharP F 2] {m : ℕ}
    (hcard : Nat.card F = 2 ^ (2 * m)) (x : F) :
    absTrace x = subTrace m ⟨relTraceM m x, relTraceM_mem_subFieldM hcard x⟩ := by
  have _ : Finite (subFieldM F m) := Subtype.finite
  rw [absTrace_def, ← Algebra.trace_trace (R := ZMod 2) (S := subFieldM F m) (T := F) x,
    ← subTrace_def]
  congr 1
  exact Subtype.ext (coe_algebra_trace_subFieldM_eq_relTraceM hcard x)

/-- For $x \in \mathbb{F}_{2^m}$, $\mathrm{Tr}^{2m}_1(x) = 0$. -/
lemma absTrace_of_mem_subFieldM [Finite F] [CharP F 2] {m : ℕ}
    (hcard : Nat.card F = 2 ^ (2 * m)) {x : F} (hx : x ∈ subFieldM F m) :
    absTrace x = 0 := by
  rw [absTrace_eq_subTrace_relTraceM hcard]
  have h0 : (⟨relTraceM m x, relTraceM_mem_subFieldM hcard x⟩ : subFieldM F m) = 0 := by
    apply Subtype.ext
    change relTraceM m x = 0
    rw [relTraceM_def, mem_subFieldM_iff.mp hx, CharTwo.add_self_eq_zero]
  rw [h0, subTrace_zero]

/-- For $m$ odd and $z \in \mathbb{F}_4$, $\mathrm{Tr}^{2m}_1(z) = \mathrm{Tr}^2_1(z)$. -/
theorem absTrace_of_mem_subFieldFour [Finite F] [CharP F 2] {m : ℕ} (hm : Odd m)
    (hcard : Nat.card F = 2 ^ (2 * m)) (z : subFieldFour F) :
    absTrace (z : F) = fourTrace z := by
  have _ : Finite (subFieldFour F) := Subtype.finite
  have hmpos : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hm)
  have hfin : Module.finrank (ZMod 2) F = 2 * m := by
    have hc := Module.natCard_eq_pow_finrank (K := ZMod 2) (V := F)
    rw [hcard, Nat.card_zmod] at hc
    exact (Nat.pow_right_injective (by decide : 1 < 2) hc).symm
  have hfin4 : Module.finrank (subFieldFour F) F = m := by
    have hmul := Module.finrank_mul_finrank (ZMod 2) (subFieldFour F) F
    rw [finrank_subFieldFour hcard, hfin] at hmul
    omega
  rw [absTrace_def, ← Algebra.trace_trace (R := ZMod 2) (S := subFieldFour F) (T := F) (z : F),
    ← fourTrace_def]
  congr 1
  apply Subtype.ext
  have h1 := FiniteField.algebraMap_trace_eq_sum_pow (subFieldFour F) F (z : F)
  rw [hfin4, card_subFieldFour hcard] at h1
  have hpow : ∀ i : ℕ, (z : F) ^ (4 ^ i) = (z : F) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ, pow_mul, ih, mem_subFieldFour_iff.mp z.2]
  simp_rw [hpow, Finset.sum_const, Finset.card_range] at h1
  rcases hm with ⟨k, rfl⟩
  rw [show (2 * k + 1) • (z : F) = k • ((2 : ℕ) • (z : F)) + (z : F) by
    rw [add_smul, one_smul, mul_comm 2 k, mul_smul], CharTwo.two_nsmul, smul_zero, zero_add] at h1
  exact h1

/-- In $\mathbb{F}_{2^m}$ with $m$ odd, $\mathrm{Tr}^m_1(1) = 1$. -/
lemma subTrace_one_of_odd [Finite F] [CharP F 2] {m : ℕ} (hm : Odd m)
    (hcard : Nat.card F = 2 ^ (2 * m)) :
    subTrace m (1 : subFieldM F m) = 1 := by
  apply (algebraMap (ZMod 2) F).injective
  rw [algebraMap_subTrace_eq_sum_pow hcard, map_one]
  simp only [OneMemClass.coe_one, one_pow, Finset.sum_const, Finset.card_range]
  rcases hm with ⟨k, rfl⟩
  rw [show (2 * k + 1) • (1 : F) = k • ((2 : ℕ) • (1 : F)) + (1 : F) by
    rw [add_smul, one_smul, mul_comm 2 k, mul_smul], CharTwo.two_nsmul, smul_zero, zero_add]

/-- For $x \in \mathbb{F}_{2^m}$, $\mathrm{Tr}^m_1(x^2 + x) = 0$. -/
lemma subTrace_sq_add_self [Finite F] [CharP F 2] (m : ℕ) (x : subFieldM F m) :
    subTrace m (x ^ 2 + x) = 0 := by
  rw [subTrace_add, subTrace_sq, CharTwo.add_self_eq_zero]

/-- For $x \in \mathbb{F}_{2^m}$ and $c \in \mathbb{F}_{2^m}$ with $\mathrm{Tr}^m_1(c) = 1$,
$x^2 + x + c \ne 0$. -/
lemma sq_add_self_add_ne_zero [Finite F] [CharP F 2] {m : ℕ} {c : subFieldM F m}
    (hc : subTrace m c = 1) (x : subFieldM F m) :
    x ^ 2 + x + c ≠ 0 := by
  intro h
  have htr : subTrace m (x ^ 2 + x + c) = subTrace m 0 := congrArg (subTrace m) h
  rw [subTrace_add, subTrace_sq_add_self, zero_add, hc, subTrace_zero] at htr
  exact one_ne_zero htr

end Traces

/-! ### 3. Subgroup $U_{2^m + 1}$ of $(2^m + 1)$-st Roots of Unity -/

section UnitSubgroup

variable (F : Type*) [Field F]

/-- The cyclic subgroup $U_{2^m + 1} = \{u \in F^\times \mid u^{2^m + 1} = 1\}$. -/
def unitSubgroup (m : ℕ) : Subgroup Fˣ :=
  rootsOfUnity (2 ^ m + 1) F

variable {F}

/-- Membership in `unitSubgroup F m` holds iff `u ^ (2 ^ m + 1) = 1`. -/
@[simp, grind =]
lemma mem_unitSubgroup_iff {m : ℕ} {u : Fˣ} :
    u ∈ unitSubgroup F m ↔ u ^ (2 ^ m + 1) = 1 :=
  mem_rootsOfUnity (2 ^ m + 1) u

/-- For $u \in U_{2^m + 1}$, $(u : F)^{2^m} = (u : F)^{-1}$. -/
lemma coe_pow_two_pow_eq_inv {m : ℕ} {u : Fˣ} (hu : u ∈ unitSubgroup F m) :
    (u : F) ^ (2 ^ m) = (u : F)⁻¹ := by
  have h1 : (u : F) ^ (2 ^ m + 1) = 1 := by
    have hu' := congrArg Units.val (mem_unitSubgroup_iff.mp hu)
    simpa [Units.val_pow_eq_pow_val] using hu'
  rw [pow_succ] at h1
  exact eq_inv_of_mul_eq_one_left h1

/-- For $u \in F^\times$, $(u : F)^{2^m + 1} = 1$ implies $u \in U_{2^m + 1}$. -/
lemma mem_unitSubgroup_of_coe_pow {m : ℕ} {u : Fˣ} (hu : (u : F) ^ (2 ^ m + 1) = 1) :
    u ∈ unitSubgroup F m := by
  rw [mem_unitSubgroup_iff]
  exact Units.ext hu

/-- In a field of cardinality $2^{2m}$, `unitSubgroup F m` has cardinality $2^m + 1$. -/
lemma card_unitSubgroup [Finite F] {m : ℕ} (hcard : Nat.card F = 2 ^ (2 * m)) :
    Nat.card (unitSubgroup F m) = 2 ^ m + 1 := by
  have hdvd : 2 ^ m + 1 ∣ Nat.card F - 1 := by
    rw [hcard, show 2 * m = m + m by omega, pow_add]
    have hpos : 1 ≤ 2 ^ m * 2 ^ m :=
      Nat.succ_le_of_lt (mul_pos Nat.one_le_two_pow Nat.one_le_two_pow)
    refine ⟨2 ^ m - 1, ?_⟩
    zify [Nat.one_le_two_pow (n := m), hpos]
    ring
  have _ : NeZero (2 ^ m + 1) := ⟨Nat.succ_ne_zero _⟩
  have _ : HasEnoughRootsOfUnity F (2 ^ m + 1) :=
    TauCeti.hasEnoughRootsOfUnity_of_dvd_natCard_sub_one hdvd
  exact HasEnoughRootsOfUnity.natCard_rootsOfUnity F (2 ^ m + 1)

end UnitSubgroup

/-! ### 4. Sign Character, Walsh--Hadamard Transforms, Bent and Hyper-Bent Functions -/

section BooleanWalsh

/-- The Boolean sign character $\chi(y) = (-1)^y \in \{1, -1\} \subset \mathbb{Z}$. -/
def signChar (y : ZMod 2) : ℤ :=
  if y = 0 then 1 else -1

@[simp] lemma signChar_zero : signChar 0 = 1 := by unfold signChar; rfl
@[simp] lemma signChar_one : signChar 1 = -1 := by unfold signChar; rfl

/-- Multiplicativity $\chi(a + b) = \chi(a)\chi(b)$ of the sign character on $\mathbb{F}_2$. -/
lemma signChar_add (a b : ZMod 2) : signChar (a + b) = signChar a * signChar b := by
  fin_cases a <;> fin_cases b <;> decide

/-- $\chi(a)^2 = 1$ for every $a \in \mathbb{F}_2$. -/
@[simp]
lemma signChar_sq (a : ZMod 2) : signChar a ^ 2 = 1 := by
  fin_cases a <;> decide

/-- Helper: every element of `ZMod 2` is `0` or `1`. -/
private lemma zmod_two_eq_zero_or_one (y : ZMod 2) : y = 0 ∨ y = 1 := by
  fin_cases y
  · left; rfl
  · right; rfl

/-- Hamming weight $\mathrm{wt}(f) = \#\{x \in F \mid f(x) = 1\}$. -/
def hammingWeight {F : Type*} [Fintype F] (f : F → ZMod 2) : ℕ :=
  Finset.card (Finset.univ.filter fun x ↦ f x = 1)

/-- Definitional unfolding of `hammingWeight`. -/
lemma hammingWeight_def {F : Type*} [Fintype F] (f : F → ZMod 2) :
    hammingWeight f = Finset.card (Finset.univ.filter fun x ↦ f x = 1) := by
  unfold hammingWeight
  rfl

/-- Relation between exponential sum $\sum_x \chi(f(x))$ and Hamming weight $\mathrm{wt}(f)$. -/
theorem sum_signChar_eq_card_sub_two_mul_hammingWeight {F : Type*} [Fintype F]
    (f : F → ZMod 2) :
    ∑ x : F, signChar (f x) = (Fintype.card F : ℤ) - 2 * (hammingWeight f : ℤ) := by
  classical
  have hpart : ∑ x : F, signChar (f x) =
      (∑ x ∈ Finset.univ.filter (fun x ↦ f x = 0), signChar (f x)) +
      (∑ x ∈ Finset.univ.filter (fun x ↦ f x ≠ 0), signChar (f x)) :=
    (Finset.sum_filter_add_sum_filter_not Finset.univ (fun x ↦ f x = 0) _).symm
  have h0 : ∑ x ∈ Finset.univ.filter (fun x ↦ f x = 0), signChar (f x) =
      (Finset.card (Finset.univ.filter fun x ↦ f x = 0) : ℤ) := by
    rw [Finset.sum_congr rfl fun x hx ↦ by
      rw [(Finset.mem_filter.mp hx).2, signChar_zero],
      Finset.sum_const, nsmul_eq_mul, mul_one]
  have hne : (Finset.univ.filter fun x ↦ f x ≠ 0) = (Finset.univ.filter fun x ↦ f x = 1) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases zmod_two_eq_zero_or_one (f x) with hfx | hfx <;> simp [hfx]
  have h1 : ∑ x ∈ Finset.univ.filter (fun x ↦ f x ≠ 0), signChar (f x) =
      -(hammingWeight f : ℤ) := by
    rw [hne, Finset.sum_congr rfl fun x hx ↦ by
      rw [(Finset.mem_filter.mp hx).2, signChar_one],
      Finset.sum_const, nsmul_eq_mul, mul_neg_one, hammingWeight]
  have hcard : Finset.card (Finset.univ.filter fun x ↦ f x = 0) + hammingWeight f =
      Fintype.card F := by
    rw [hammingWeight, ← hne]
    simpa [Finset.card_univ] using
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset F)) (fun x ↦ f x = 0)
  rw [hpart, h0, h1]
  omega

variable {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]

/-- The Walsh--Hadamard transform $\widehat{\chi}_f(\omega) = \sum_{x \in F} (-1)^{f(x) +
\mathrm{Tr}^n_1(\omega x)}$. -/
noncomputable def walshTransform (f : F → ZMod 2) (ω : F) : ℤ :=
  ∑ x : F, signChar (f x + absTrace (ω * x))

/-- The extended Walsh--Hadamard transform $\widehat{\chi}_f(\omega, k) = \sum_{x \in F}
(-1)^{f(x) + \mathrm{Tr}^n_1(\omega x^k)}$. -/
noncomputable def extendedWalshTransform (f : F → ZMod 2) (ω : F) (k : ℕ) : ℤ :=
  ∑ x : F, signChar (f x + absTrace (ω * x ^ k))

/-- Definitional unfolding of `walshTransform`. -/
lemma walshTransform_def (f : F → ZMod 2) (ω : F) :
    walshTransform f ω = ∑ x : F, signChar (f x + absTrace (ω * x)) := by
  unfold walshTransform
  rfl

/-- Definitional unfolding of `extendedWalshTransform`. -/
lemma extendedWalshTransform_def (f : F → ZMod 2) (ω : F) (k : ℕ) :
    extendedWalshTransform f ω k = ∑ x : F, signChar (f x + absTrace (ω * x ^ k)) := by
  unfold extendedWalshTransform
  rfl

/-- At $k = 1$, `extendedWalshTransform f ω 1` equals `walshTransform f ω`. -/
@[simp]
lemma extendedWalshTransform_one (f : F → ZMod 2) (ω : F) :
    extendedWalshTransform f ω 1 = walshTransform f ω := by
  simp [extendedWalshTransform_def, walshTransform_def]

/-- A Boolean function $f$ on $\mathbb{F}_{2^{2m}}$ is bent iff $|\widehat{\chi}_f(\omega)| = 2^m$
for all $\omega$. -/
def IsBent (m : ℕ) (f : F → ZMod 2) : Prop :=
  ∀ ω : F, |walshTransform f ω| = (2 : ℤ) ^ m

/-- Characterization of `IsBent`. -/
lemma isBent_iff {m : ℕ} {f : F → ZMod 2} :
    IsBent m f ↔ ∀ ω : F, |walshTransform f ω| = (2 : ℤ) ^ m :=
  Iff.rfl

/-- A Boolean function $f$ on $\mathbb{F}_{2^{2m}}$ is hyper-bent iff
$|\widehat{\chi}_f(\omega, k)| = 2^m$ for all $\omega$ and all $k$ coprime to $2^{2m} - 1$. -/
def IsHyperBent (m : ℕ) (f : F → ZMod 2) : Prop :=
  ∀ (ω : F) (k : ℕ), Nat.Coprime k (2 ^ (2 * m) - 1) → |extendedWalshTransform f ω k| = (2 : ℤ) ^ m

/-- Characterization of `IsHyperBent`. -/
lemma isHyperBent_iff {m : ℕ} {f : F → ZMod 2} :
    IsHyperBent m f ↔
      ∀ (ω : F) (k : ℕ), Nat.Coprime k (2 ^ (2 * m) - 1) →
        |extendedWalshTransform f ω k| = (2 : ℤ) ^ m :=
  Iff.rfl

/-- Every hyper-bent function is bent. -/
lemma IsHyperBent.isBent {m : ℕ} {f : F → ZMod 2} (hf : IsHyperBent m f) : IsBent m f := by
  intro ω
  rw [← extendedWalshTransform_one]
  exact hf ω 1 (Nat.coprime_one_left _)

/-- The Dillon--Charpin--Gong exponential sum
$\Lambda(f) = \sum_{u \in U_{2^m + 1}} (-1)^{f(u)}$. -/
noncomputable def hyperBentSum (m : ℕ) (f : F → ZMod 2) : ℤ :=
  let _ := Fintype.ofFinite (unitSubgroup F m)
  ∑ u : unitSubgroup F m, signChar (f ((u : Fˣ) : F))

end BooleanWalsh

section BooleanWalshNoAlg

variable {F : Type*} [Field F] [Fintype F]

/-- Definitional unfolding of `hyperBentSum`. -/
lemma hyperBentSum_def (m : ℕ) (f : F → ZMod 2) [inst : Fintype (unitSubgroup F m)] :
    hyperBentSum m f = ∑ u : unitSubgroup F m, signChar (f ((u : Fˣ) : F)) := by
  unfold hyperBentSum
  rw [Subsingleton.elim (Fintype.ofFinite (unitSubgroup F m)) inst]

end BooleanWalshNoAlg

section BooleanWalsh

variable {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]

/-- The trace map `Algebra.trace (ZMod 2) K` is surjective / hits `1` after scaling. -/
private lemma trace_zmod_two_nondegenerate (K : Type*) [Field K] [Finite K] [Algebra (ZMod 2) K]
    {z : K} (hz : z ≠ 0) :
    ∃ y : K, Algebra.trace (ZMod 2) K (z * y) = 1 := by
  obtain ⟨w, hw⟩ := FiniteField.trace_surjective (K := ZMod 2) (L := K) 1
  refine ⟨z⁻¹ * w, ?_⟩
  rw [← mul_assoc, mul_inv_cancel₀ hz, one_mul, hw]

/-- Orthogonal sum of absolute trace characters over a finite field of characteristic $2$. -/
lemma sum_signChar_absTrace_mul (z : F) :
    ∑ x : F, signChar (absTrace (z * x)) =
      let _ := Classical.decEq F
      if z = 0 then (Fintype.card F : ℤ) else 0 := by
  classical
  split_ifs with hz
  · subst hz
    simp [absTrace_zero, signChar_zero]
  · obtain ⟨y₀, hy₀⟩ := trace_zmod_two_nondegenerate F hz
    have hy₀1 : absTrace (z * y₀) = 1 := by
      rw [absTrace_def]
      exact hy₀
    have hshift : ∑ x : F, signChar (absTrace (z * x)) =
        ∑ x : F, signChar (absTrace (z * (x + y₀))) :=
      (Equiv.sum_comp (Equiv.addRight y₀) (fun x ↦ signChar (absTrace (z * x)))).symm
    have hneg : ∑ x : F, signChar (absTrace (z * (x + y₀))) =
        -∑ x : F, signChar (absTrace (z * x)) := by
      rw [Finset.sum_congr rfl fun x _ ↦ by
        rw [mul_add, absTrace_add, hy₀1, signChar_add, signChar_one, mul_neg_one]]
      rw [Finset.sum_neg_distrib]
    have h0 : ∑ x : F, signChar (absTrace (z * x)) = 0 := by linarith
    simpa [hz] using h0

/-- **Parseval's relation** (Section 1, line 209): $\sum_{\omega \in \mathbb{F}_{2^n}}
\widehat{\chi}_f(\omega)^2 = 2^{2n}$. -/
theorem parseval_walshTransform [CharP F 2] {n : ℕ} (hcard : Fintype.card F = 2 ^ n)
    (f : F → ZMod 2) :
    ∑ ω : F, (walshTransform f ω) ^ 2 = (2 : ℤ) ^ (2 * n) := by
  classical
  have hsq : ∀ ω : F, (walshTransform f ω) ^ 2 =
      ∑ x : F, ∑ y : F, signChar (f x + f y) * signChar (absTrace (ω * (x + y))) := by
    intro ω
    rw [sq, walshTransform_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [← signChar_add, ← signChar_add]
    congr 1
    rw [mul_add, absTrace_add]
    ring
  simp_rw [hsq]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun ω y ↦ signChar (f _ + f y) * signChar (absTrace (ω * (_ + y))))]
  have hinner : ∀ x y : F,
      (∑ ω : F, signChar (f x + f y) * signChar (absTrace (ω * (x + y)))) =
      if x = y then (Fintype.card F : ℤ) else 0 := by
    intro x y
    rw [← Finset.mul_sum]
    have hcomm : ∑ ω : F, signChar (absTrace (ω * (x + y))) =
        ∑ ω : F, signChar (absTrace ((x + y) * ω)) :=
      Finset.sum_congr rfl fun ω _ ↦ by rw [mul_comm]
    rw [hcomm, sum_signChar_absTrace_mul]
    have hxy : x + y = 0 ↔ x = y := CharTwo.add_eq_zero
    by_cases h : x = y
    · subst h
      simp [CharTwo.add_self_eq_zero]
    · have hne : x + y ≠ 0 := mt hxy.mp h
      simp [h, hne]
  simp_rw [hinner]
  have hdiag : ∀ x : F, (∑ y : F, if x = y then (Fintype.card F : ℤ) else 0) =
      (Fintype.card F : ℤ) := fun x ↦ by
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hyx; simp [Ne.symm hyx]
    · intro hx; exact absurd (Finset.mem_univ x) hx
  simp_rw [hdiag, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
  push_cast
  rw [← pow_two, ← pow_mul, mul_comm n 2]

/-- Polar decomposition $F^\times \simeq U_{2^m + 1} \times (\mathbb{F}_{2^m})^\times$ for
$|F| = 2^{2m}$ with $m \ge 1$. -/
private noncomputable def unitsEquivProd {m : ℕ} (hm : 0 < m)
    (hcard : Nat.card F = 2 ^ (2 * m)) :
    unitSubgroup F m × (subFieldM F m)ˣ ≃ Fˣ where
  toFun p := p.1.1 * Units.map (subFieldM F m).subtype.toMonoidHom p.2
  invFun x :=
    ⟨⟨(x ^ (2 ^ m - 1))⁻¹ ^ (2 ^ (m - 1) + 1), by
      rw [mem_unitSubgroup_iff]
      simp_rw [inv_pow, ← pow_mul]
      have hmul : (2 ^ m - 1) * (2 ^ (m - 1) + 1) * (2 ^ m + 1) =
          Nat.card Fˣ * (2 ^ (m - 1) + 1) := by
        rw [Nat.card_units, hcard, show 2 * m = m + m by omega, pow_add]
        have hpos2 : 1 ≤ 2 ^ m * 2 ^ m :=
          Nat.succ_le_of_lt (mul_pos Nat.one_le_two_pow Nat.one_le_two_pow)
        zify [Nat.one_le_two_pow (n := m), hpos2]
        ring
      let _ := Fintype.ofFinite Fˣ
      rw [hmul, pow_mul, Nat.card_eq_fintype_card, pow_card_eq_one, one_pow, inv_one]⟩,
     Units.mk0 ⟨((x : F) ^ (2 ^ m + 1)) ^ (2 ^ (m - 1)), by
       rw [mem_subFieldM_iff, ← pow_mul, ← pow_mul]
       have hmul : (2 ^ m + 1) * (2 ^ (m - 1) * 2 ^ m) =
           Nat.card Fˣ * 2 ^ (m - 1) + (2 ^ m + 1) * 2 ^ (m - 1) := by
         rw [Nat.card_units, hcard, show 2 * m = m + m by omega, pow_add]
         have hpos2 : 1 ≤ 2 ^ m * 2 ^ m :=
           Nat.succ_le_of_lt (mul_pos Nat.one_le_two_pow Nat.one_le_two_pow)
         zify [Nat.one_le_two_pow (n := m), hpos2]
         ring
       let _ := Fintype.ofFinite Fˣ
       rw [hmul, pow_add, pow_mul, ← Units.val_pow_eq_pow_val, Nat.card_eq_fintype_card,
         pow_card_eq_one, Units.val_one, one_pow, one_mul, pow_mul]⟩
       (Subtype.coe_ne_coe.mp (pow_ne_zero _ (pow_ne_zero _ x.ne_zero)))⟩
  left_inv p := by
    rcases p with ⟨⟨u, hu⟩, y⟩
    have hu1 : u ^ (2 ^ m + 1) = 1 := mem_unitSubgroup_iff.mp hu
    have hu1_val : (u : F) ^ (2 ^ m + 1) = 1 := by
      have h := congrArg Units.val hu1
      simpa [Units.val_pow_eq_pow_val] using h
    have hy2m : ((y : subFieldM F m) : F) ^ (2 ^ m) = ((y : subFieldM F m) : F) :=
      mem_subFieldM_iff.mp y.1.2
    have hy1 : ((y : subFieldM F m) : F) ^ (2 ^ m - 1) = 1 := by
      let _ := Fintype.ofFinite (subFieldM F m)ˣ
      have h' : (y : (subFieldM F m)ˣ) ^ (Nat.card (subFieldM F m)ˣ) = 1 := by
        rw [Nat.card_eq_fintype_card]
        exact pow_card_eq_one
      rw [Nat.card_units, card_subFieldM hcard] at h'
      have h'' := congrArg (fun z : (subFieldM F m)ˣ ↦ ((z : subFieldM F m) : F)) h'
      simpa using h''
    ext
    · simp only [Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, Units.val_mul, Units.coe_map]
      change (((u : F) * ((y : subFieldM F m) : F)) ^ (2 ^ m - 1))⁻¹ ^ (2 ^ (m - 1) + 1) =
        (u : F)
      rw [mul_pow, hy1, mul_one]
      have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
      have hpow_u : (u : F) ^ (2 ^ m - 1) = ((u : F)⁻¹) ^ 2 := by
        apply mul_left_cancel₀ (pow_ne_zero 2 u.ne_zero)
        have hl : (u : F) ^ 2 * (u : F) ^ (2 ^ m - 1) = 1 := by
          rw [← pow_add, show 2 + (2 ^ m - 1) = 2 ^ m + 1 by omega, hu1_val]
        have hr : (u : F) ^ 2 * ((u : F)⁻¹) ^ 2 = 1 := by
          rw [← mul_pow, mul_inv_cancel₀ u.ne_zero, one_pow]
        exact hl.trans hr.symm
      rw [hpow_u, ← inv_pow, inv_inv, ← pow_mul,
        show 2 * (2 ^ (m - 1) + 1) = (2 ^ m + 1) + 1 by
          have : 2 * 2 ^ (m - 1) = 2 ^ m := by rw [← pow_succ', Nat.sub_add_cancel hm]
          omega,
        pow_succ, hu1_val, one_mul]
    · simp only [Units.val_mk0, Units.val_mul, Units.coe_map]
      change (((u : F) * ((y : subFieldM F m) : F)) ^ (2 ^ m + 1)) ^ (2 ^ (m - 1)) =
        ((y : subFieldM F m) : F)
      rw [mul_pow, hu1_val, one_mul]
      have hy2 : ((y : subFieldM F m) : F) ^ (2 ^ m + 1) = ((y : subFieldM F m) : F) ^ 2 := by
        rw [pow_succ, hy2m, sq]
      rw [hy2, ← pow_mul, show 2 * 2 ^ (m - 1) = 2 ^ m by
        rw [← pow_succ', Nat.sub_add_cancel hm], hy2m]
  right_inv x := by
    ext
    simp only [Units.val_mk0, Units.coe_map, Units.val_mul, Units.val_pow_eq_pow_val,
      Units.val_inv_eq_inv_val]
    change (((x : F) ^ (2 ^ m - 1))⁻¹ ^ (2 ^ (m - 1) + 1)) *
      (((x : F) ^ (2 ^ m + 1)) ^ (2 ^ (m - 1))) = (x : F)
    have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have h2 : 2 * 2 ^ (m - 1) = 2 ^ m := by rw [← pow_succ', Nat.sub_add_cancel hm]
    apply mul_left_cancel₀ (pow_ne_zero (2 ^ (m - 1) + 1) (pow_ne_zero (2 ^ m - 1) x.ne_zero))
    rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ (pow_ne_zero _ x.ne_zero), one_pow, one_mul,
      ← pow_mul, ← pow_mul, ← pow_succ]
    congr 1
    zify [hpos]
    calc
      (2 ^ m + 1 : ℤ) * 2 ^ (m - 1)
          = (2 ^ m - 1) * (2 ^ (m - 1) + 1) + 1 + 2 * 2 ^ (m - 1) - 2 ^ m := by ring
      _ = (2 ^ m - 1) * (2 ^ (m - 1) + 1) + 1 := by
          rw [show (2 : ℤ) * 2 ^ (m - 1) = 2 ^ m by exact_mod_cast h2]
          ring

/-- Extended Walsh--Hadamard transform at $\omega = 0$ for a subfield-invariant Boolean function
with $f(0) = 0$. -/
theorem extendedWalshTransform_zero_eq {m : ℕ} (hm : 0 < m)
    (hcard : Fintype.card F = 2 ^ (2 * m)) {f : F → ZMod 2} (hf0 : f 0 = 0)
    (hfinv : ∀ (y : (subFieldM F m)ˣ) (x : F), f ((y : F) * x) = f x) (k : ℕ) :
    extendedWalshTransform f 0 k = 1 + ((2 : ℤ) ^ m - 1) * hyperBentSum m f := by
  classical
  have hcard' : Nat.card F = 2 ^ (2 * m) := by rwa [Nat.card_eq_fintype_card]
  rw [extendedWalshTransform_def]
  simp only [zero_mul, absTrace_zero, add_zero]
  have hsplit : ∑ x : F, signChar (f x) =
      signChar (f 0) + ∑ x : Fˣ, signChar (f (x : F)) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : F)), add_right_inj]
    refine Finset.sum_bij (fun x hx ↦ Units.mk0 x (Finset.ne_of_mem_erase hx)) ?_ ?_ ?_ ?_
    · intro x _; exact Finset.mem_univ _
    · intro x₁ _ x₂ _ h; exact congrArg Units.val h
    · intro u _
      refine ⟨(u : F), Finset.mem_erase.mpr ⟨u.ne_zero, Finset.mem_univ _⟩, by ext; rfl⟩
    · intro x _; rfl
  rw [hsplit, hf0, signChar_zero, ← (unitsEquivProd hm hcard').sum_comp]
  simp only [unitsEquivProd, Equiv.coe_fn_mk, Units.val_mul, Units.coe_map]
  rw [Fintype.sum_prod_type]
  have hinner : ∀ u : unitSubgroup F m,
      (∑ y : (subFieldM F m)ˣ,
        signChar (f (((u : Fˣ) : F) *
          (subFieldM F m).subtype.toMonoidHom (y : subFieldM F m)))) =
      ((2 : ℤ) ^ m - 1) * signChar (f ((u : Fˣ) : F)) := by
    intro u
    have hsub : ∀ y : (subFieldM F m)ˣ,
        f (((u : Fˣ) : F) * (subFieldM F m).subtype.toMonoidHom (y : subFieldM F m)) =
          f ((u : Fˣ) : F) := by
      intro y
      have hcoe : (subFieldM F m).subtype.toMonoidHom (y : subFieldM F m) =
          ((y : subFieldM F m) : F) := rfl
      rw [hcoe, mul_comm]
      exact hfinv y ((u : Fˣ) : F)
    simp_rw [hsub, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
      Nat.card_units, card_subFieldM hcard', nsmul_eq_mul]
    push_cast [Nat.one_le_two_pow (n := m)]
    rfl
  simp_rw [hinner]
  rw [← Finset.mul_sum, ← hyperBentSum_def]

end BooleanWalsh

section BooleanWalshFinite

variable {F : Type*} [Field F] [Finite F]

/-- Power map $g \mapsto g^e$ is a bijection on any finite commutative group $G$ when
$\gcd(e, |G|) = 1$. -/
private lemma pow_bijective_of_coprime {G : Type*} [CommGroup G] [Finite G] {e : ℕ}
    (he : Nat.Coprime e (Nat.card G)) :
    Function.Bijective (fun g : G ↦ g ^ e) := by
  refine Finite.injective_iff_bijective.mp fun g₁ g₂ h ↦ ?_
  have hquot : (g₁ * g₂⁻¹) ^ e = 1 := by
    rw [mul_pow, inv_pow, h, mul_inv_cancel]
  have hord1 : orderOf (g₁ * g₂⁻¹) ∣ e := orderOf_dvd_of_pow_eq_one hquot
  have hord2 : orderOf (g₁ * g₂⁻¹) ∣ Nat.card G := orderOf_dvd_natCard (g₁ * g₂⁻¹)
  have h1 : orderOf (g₁ * g₂⁻¹) ∣ 1 :=
    (Nat.dvd_gcd hord1 hord2).trans (by rw [Nat.coprime_iff_gcd_eq_one.mp he])
  exact mul_inv_eq_one.mp (orderOf_eq_one_iff.mp (Nat.dvd_one.mp h1))

/-- Power map $u \mapsto u^{2k}$ is a bijection on $U_{2^m + 1}$ when $\gcd(k, 2^{2m} - 1) = 1$. -/
private lemma pow_two_mul_bijective_unitSubgroup {m : ℕ}
    (hcard : Nat.card F = 2 ^ (2 * m)) {k : ℕ} (hk : Nat.Coprime k (2 ^ (2 * m) - 1)) :
    Function.Bijective (fun u : unitSubgroup F m ↦ u ^ (2 * k)) := by
  refine pow_bijective_of_coprime ?_
  rw [card_unitSubgroup hcard]
  have hdvd : 2 ^ m + 1 ∣ 2 ^ (2 * m) - 1 := by
    rw [show 2 * m = m + m by omega, pow_add]
    have hpos2 : 1 ≤ 2 ^ m * 2 ^ m :=
      Nat.succ_le_of_lt (mul_pos Nat.one_le_two_pow Nat.one_le_two_pow)
    exact ⟨2 ^ m - 1, by zify [Nat.one_le_two_pow (n := m), hpos2]; ring⟩
  have hk1 : Nat.Coprime k (2 ^ m + 1) := hk.coprime_dvd_right hdvd
  have h2 : Nat.Coprime 2 (2 ^ m + 1) := by
    rcases eq_or_ne m 0 with rfl | hm0
    · exfalso
      simp only [mul_zero, pow_zero] at hcard
      have := Finite.one_lt_card (α := F)
      omega
    · have heven : Even (2 ^ m) := Even.pow_of_ne_zero even_two hm0
      rcases heven with ⟨t, ht⟩
      rw [Nat.coprime_two_left]
      exact ⟨t, by omega⟩
  exact h2.mul_left hk1

/-- For $\omega \ne 0$ and $\gcd(k, 2^{2m} - 1) = 1$, there is a unique $u_1 \in U_{2^m + 1}$ with
$\mathrm{Tr}^{2m}_m(\omega u_1^k) = 0$. -/
private lemma existsUnique_relTraceM_eq_zero [CharP F 2] {m : ℕ}
    (hcard : Nat.card F = 2 ^ (2 * m)) {ω : F} (hω : ω ≠ 0) {k : ℕ}
    (hk : Nat.Coprime k (2 ^ (2 * m) - 1)) :
    ∃! u₁ : unitSubgroup F m, relTraceM m (ω * ((u₁ : Fˣ) : F) ^ k) = 0 := by
  let ωu : Fˣ := Units.mk0 ω hω
  let w : unitSubgroup F m := ⟨ωu ^ (2 ^ m - 1), by
    rw [mem_unitSubgroup_iff, ← pow_mul]
    have hmul : (2 ^ m - 1) * (2 ^ m + 1) = Nat.card Fˣ := by
      rw [Nat.card_units, hcard, show 2 * m = m + m by omega, pow_add]
      have hpos2 : 1 ≤ 2 ^ m * 2 ^ m :=
        Nat.succ_le_of_lt (mul_pos Nat.one_le_two_pow Nat.one_le_two_pow)
      zify [Nat.one_le_two_pow (n := m), hpos2]
      ring
    let _ := Fintype.ofFinite Fˣ
    rw [hmul, Nat.card_eq_fintype_card, pow_card_eq_one]⟩
  obtain ⟨u₁, hu₁, hu₁_uniq⟩ :=
    (pow_two_mul_bijective_unitSubgroup hcard hk).existsUnique w
  have hiff : ∀ u : unitSubgroup F m,
      relTraceM m (ω * ((u : Fˣ) : F) ^ k) = 0 ↔ u ^ (2 * k) = w := by
    intro u
    rw [relTraceM_def, CharTwo.add_eq_zero, mul_pow, ← pow_mul, mul_comm k (2 ^ m), pow_mul]
    have hu2m : ((u : Fˣ) : F) ^ (2 ^ m) = ((u : Fˣ) : F)⁻¹ := coe_pow_two_pow_eq_inv u.2
    rw [hu2m, inv_pow, eq_mul_inv_iff_mul_eq₀ (pow_ne_zero _ u.1.ne_zero),
      mul_assoc, ← pow_add, ← two_mul]
    have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have hsub : ω ^ (2 ^ m) = ω * ω ^ (2 ^ m - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hpos]
    rw [hsub]
    have hcancel : ∀ a b : F, ω * a = ω * b ↔ a = b :=
      fun a b ↦ ⟨fun h ↦ mul_left_cancel₀ hω h, fun h ↦ congrArg (ω * ·) h⟩
    rw [hcancel]
    constructor
    · intro h
      ext
      simp only [w, Units.val_pow_eq_pow_val, ωu, Units.val_mk0]
      exact h
    · intro h
      have hval := congrArg (fun z : unitSubgroup F m ↦ ((z : Fˣ) : F)) h
      simp only [w, Units.val_pow_eq_pow_val, ωu, Units.val_mk0] at hval
      exact hval
  refine ⟨u₁, (hiff u₁).mpr hu₁, fun u hu ↦ hu₁_uniq u ((hiff u).mp hu)⟩

variable [Algebra (ZMod 2) F]

/-- Orthogonal sum of `signChar (subTrace m (y * c))` over $y \in (\mathbb{F}_{2^m})^\times$. -/
private lemma sum_units_subFieldM_subTrace {m : ℕ}
    (hcard : Nat.card F = 2 ^ (2 * m)) (c : subFieldM F m)
    [Fintype (subFieldM F m)ˣ] [DecidableEq (subFieldM F m)] :
    ∑ y : (subFieldM F m)ˣ, signChar (subTrace m ((y : subFieldM F m) * c)) =
      if c = 0 then (2 : ℤ) ^ m - 1 else -1 := by
  classical
  let _ := Fintype.ofFinite (subFieldM F m)
  have hsplit : ∑ y : subFieldM F m, signChar (subTrace m (y * c)) =
      signChar (subTrace m (0 * c)) +
      ∑ y : (subFieldM F m)ˣ, signChar (subTrace m ((y : subFieldM F m) * c)) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : subFieldM F m)), add_right_inj]
    refine Finset.sum_bij (fun y hy ↦ Units.mk0 y (Finset.ne_of_mem_erase hy)) ?_ ?_ ?_ ?_
    · intro y _; exact Finset.mem_univ _
    · intro y₁ _ y₂ _ h; exact congrArg Units.val h
    · intro u _
      refine ⟨(u : subFieldM F m), Finset.mem_erase.mpr ⟨u.ne_zero, Finset.mem_univ _⟩, by ext; rfl⟩
    · intro y _; rfl
  have htot : ∑ y : subFieldM F m, signChar (subTrace m (y * c)) =
      if c = 0 then (2 : ℤ) ^ m else 0 := by
    have hcomm : ∑ y : subFieldM F m, signChar (subTrace m (y * c)) =
        ∑ y : subFieldM F m, signChar (subTrace m (c * y)) :=
      Finset.sum_congr rfl fun y _ ↦ by rw [mul_comm]
    rw [hcomm]
    split_ifs with hc
    · subst hc
      simp only [zero_mul, subTrace_zero, signChar_zero, Finset.sum_const, Finset.card_univ,
        ← Nat.card_eq_fintype_card, nsmul_eq_mul, mul_one]
      rw [card_subFieldM hcard]
      push_cast
      rfl
    · obtain ⟨y₀, hy₀⟩ := trace_zmod_two_nondegenerate (subFieldM F m) hc
      have hy₀1 : subTrace m (c * y₀) = 1 := by
        rw [subTrace_def]
        exact hy₀
      have hshift : ∑ y : subFieldM F m, signChar (subTrace m (c * y)) =
          ∑ y : subFieldM F m, signChar (subTrace m (c * (y + y₀))) :=
        (Equiv.sum_comp (Equiv.addRight y₀) (fun y ↦ signChar (subTrace m (c * y)))).symm
      have hneg : ∑ y : subFieldM F m, signChar (subTrace m (c * (y + y₀))) =
          -∑ y : subFieldM F m, signChar (subTrace m (c * y)) := by
        rw [Finset.sum_congr rfl fun y _ ↦ by
          rw [mul_add, subTrace_add, hy₀1, signChar_add, signChar_one, mul_neg_one]]
        rw [Finset.sum_neg_distrib]
      have h0 : ∑ y : subFieldM F m, signChar (subTrace m (c * y)) = 0 := by linarith
      simpa [hc] using h0
  rw [zero_mul, subTrace_zero, signChar_zero] at hsplit
  by_cases hc : c = 0
  · subst hc
    simp only [↓reduceIte]
    have hlhs : ∑ y : subFieldM F m, signChar (subTrace m (y * 0)) = (2 : ℤ) ^ m := by
      simp only [mul_zero, subTrace_zero, signChar_zero, Finset.sum_const, Finset.card_univ,
        ← Nat.card_eq_fintype_card, nsmul_eq_mul, mul_one]
      rw [card_subFieldM hcard]
      push_cast
      rfl
    rw [hlhs] at hsplit
    omega
  · simp only [hc, ↓reduceIte] at htot ⊢
    rw [htot] at hsplit
    omega

/-- Reindexing `sum_units_subFieldM_subTrace` by $y \mapsto y^k$ when $\gcd(k, q-1) = 1$. -/
private lemma sum_units_subFieldM_pow_subTrace {m : ℕ}
    (hcard : Nat.card F = 2 ^ (2 * m)) (c : subFieldM F m)
    {k : ℕ} (hk : Nat.Coprime k (Nat.card (subFieldM F m)ˣ))
    [Fintype (subFieldM F m)ˣ] [DecidableEq (subFieldM F m)] :
    ∑ y : (subFieldM F m)ˣ,
        signChar (subTrace m (((y ^ k : (subFieldM F m)ˣ) : subFieldM F m) * c)) =
      if c = 0 then (2 : ℤ) ^ m - 1 else -1 := by
  rw [← sum_units_subFieldM_subTrace hcard c]
  exact Fintype.sum_bijective (fun y : (subFieldM F m)ˣ ↦ y ^ k)
    (pow_bijective_of_coprime hk) _ _ fun _ ↦ rfl

end BooleanWalshFinite

section BooleanWalshMain

variable {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]

/-- Extended Walsh--Hadamard transform at $\omega \ne 0$ for a subfield-invariant Boolean function
with $f(0) = 0$. -/
theorem extendedWalshTransform_eq_of_ne_zero [CharP F 2] {m : ℕ} (hm : 0 < m)
    (hcard : Fintype.card F = 2 ^ (2 * m)) {f : F → ZMod 2} (hf0 : f 0 = 0)
    (hfinv : ∀ (y : (subFieldM F m)ˣ) (x : F), f ((y : F) * x) = f x)
    {ω : F} (hω : ω ≠ 0) {k : ℕ} (hk : Nat.Coprime k (2 ^ (2 * m) - 1)) :
    ∃ u₁ : unitSubgroup F m,
      extendedWalshTransform f ω k =
        1 + (2 : ℤ) ^ m * signChar (f ((u₁ : Fˣ) : F)) - hyperBentSum m f := by
  classical
  have hcard' : Nat.card F = 2 ^ (2 * m) := by rwa [Nat.card_eq_fintype_card]
  obtain ⟨u₁, hu₁, hu₁_uniq⟩ := existsUnique_relTraceM_eq_zero hcard' hω hk
  refine ⟨u₁, ?_⟩
  rw [extendedWalshTransform_def]
  have hsplit : ∑ x : F, signChar (f x + absTrace (ω * x ^ k)) =
      signChar (f 0 + absTrace (ω * (0 : F) ^ k)) +
      ∑ x : Fˣ, signChar (f (x : F) + absTrace (ω * (x : F) ^ k)) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : F)), add_right_inj]
    refine Finset.sum_bij (fun x hx ↦ Units.mk0 x (Finset.ne_of_mem_erase hx)) ?_ ?_ ?_ ?_
    · intro x _; exact Finset.mem_univ _
    · intro x₁ _ x₂ _ h; exact congrArg Units.val h
    · intro u _
      refine ⟨(u : F), Finset.mem_erase.mpr ⟨u.ne_zero, Finset.mem_univ _⟩, by ext; rfl⟩
    · intro x _; rfl
  have hk0 : k ≠ 0 := by
    rintro rfl
    rw [Nat.coprime_zero_left] at hk
    have hm1 : 2 ≤ 2 * m := by omega
    have hpow : 4 ≤ 2 ^ (2 * m) := by
      calc (4 : ℕ) = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (2 * m) := Nat.pow_le_pow_right (by decide) hm1
    omega
  rw [hsplit, zero_pow hk0, mul_zero, absTrace_zero, add_zero, hf0, signChar_zero,
    ← (unitsEquivProd hm hcard').sum_comp]
  simp only [unitsEquivProd, Equiv.coe_fn_mk, Units.val_mul, Units.coe_map]
  rw [Fintype.sum_prod_type]
  have hk_cop_m : Nat.Coprime k (Nat.card (subFieldM F m)ˣ) := by
    rw [Nat.card_units, card_subFieldM hcard']
    refine hk.coprime_dvd_right ?_
    rw [show 2 * m = m + m by omega, pow_add]
    have hpos2 : 1 ≤ 2 ^ m * 2 ^ m :=
      Nat.succ_le_of_lt (mul_pos Nat.one_le_two_pow Nat.one_le_two_pow)
    exact ⟨2 ^ m + 1, by zify [Nat.one_le_two_pow (n := m), hpos2]; ring⟩
  have hinner : ∀ u : unitSubgroup F m,
      (∑ y : (subFieldM F m)ˣ,
        signChar (f (((u : Fˣ) : F) *
          (subFieldM F m).subtype.toMonoidHom (y : subFieldM F m)) +
          absTrace (ω * (((u : Fˣ) : F) *
            (subFieldM F m).subtype.toMonoidHom (y : subFieldM F m)) ^ k))) =
      signChar (f ((u : Fˣ) : F)) *
        (if u = u₁ then (2 : ℤ) ^ m - 1 else -1) := by
    intro u
    have hterm : ∀ y : (subFieldM F m)ˣ,
        signChar (f (((u : Fˣ) : F) *
          (subFieldM F m).subtype.toMonoidHom (y : subFieldM F m)) +
          absTrace (ω * (((u : Fˣ) : F) *
            (subFieldM F m).subtype.toMonoidHom (y : subFieldM F m)) ^ k)) =
        signChar (f ((u : Fˣ) : F)) *
          signChar (subTrace m (((y ^ k : (subFieldM F m)ˣ) : subFieldM F m) *
            ⟨relTraceM m (ω * ((u : Fˣ) : F) ^ k), relTraceM_mem_subFieldM hcard' _⟩)) := by
      intro y
      have hsub : (subFieldM F m).subtype.toMonoidHom (y : subFieldM F m) =
          ((y : subFieldM F m) : F) := rfl
      rw [hsub, mul_comm ((u : Fˣ) : F) ((y : subFieldM F m) : F), hfinv, signChar_add]
      congr 2
      have hmul_eq : ω * (((y : subFieldM F m) : F) * ((u : Fˣ) : F)) ^ k =
          ((y : subFieldM F m) : F) ^ k * (ω * ((u : Fˣ) : F) ^ k) := by
        rw [mul_pow]
        ring
      rw [hmul_eq, absTrace_eq_subTrace_relTraceM hcard']
      congr 1
      apply Subtype.ext
      simp only [Units.val_pow_eq_pow_val, relTraceM_def]
      have hy2m : (((y : subFieldM F m) : F) ^ k) ^ (2 ^ m) = ((y : subFieldM F m) : F) ^ k := by
        rw [← pow_mul, mul_comm k (2 ^ m), pow_mul, mem_subFieldM_iff.mp y.1.2]
      rw [mul_pow, hy2m]
      change ((y : subFieldM F m) : F) ^ k * (ω * ((u : Fˣ) : F) ^ k) +
          ((y : subFieldM F m) : F) ^ k * (ω * ((u : Fˣ) : F) ^ k) ^ (2 ^ m) =
        ((y : subFieldM F m) : F) ^ k *
          (ω * ((u : Fˣ) : F) ^ k + (ω * ((u : Fˣ) : F) ^ k) ^ (2 ^ m))
      ring
    simp_rw [hterm]
    rw [← Finset.mul_sum, sum_units_subFieldM_pow_subTrace hcard'
      ⟨relTraceM m (ω * ((u : Fˣ) : F) ^ k), relTraceM_mem_subFieldM hcard' _⟩ hk_cop_m]
    congr 1
    have hc0 : (⟨relTraceM m (ω * ((u : Fˣ) : F) ^ k), relTraceM_mem_subFieldM hcard' _⟩ :
        subFieldM F m) = 0 ↔ u = u₁ := by
      rw [Subtype.ext_iff, ZeroMemClass.coe_zero]
      exact ⟨fun h ↦ hu₁_uniq u h, fun h ↦ h ▸ hu₁⟩
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (hc0.mp h1) h2
    · exact absurd (hc0.mpr h2) h1
    · rfl
  simp_rw [hinner]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u₁)]
  simp only [↓reduceIte]
  have herase : ∑ u ∈ Finset.univ.erase u₁,
      signChar (f ((u : Fˣ) : F)) * (if u = u₁ then (2 : ℤ) ^ m - 1 else -1) =
      -(∑ u ∈ Finset.univ.erase u₁, signChar (f ((u : Fˣ) : F))) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    simp only [(Finset.mem_erase.mp hu).1, ↓reduceIte, mul_neg_one]
  rw [herase, hyperBentSum_def]
  have hpart := Finset.add_sum_erase (Finset.univ : Finset (unitSubgroup F m))
    (fun u : unitSubgroup F m ↦ signChar (f ((u : Fˣ) : F))) (Finset.mem_univ u₁)
  linarith

/-- **Dillon--Charpin--Gong sufficiency** (Section 2.1, Eq. (1)): if $m \ge 1$ is odd and a
subfield-invariant Boolean function $f$ with $f(0) = 0$ satisfies $\Lambda(f) = 1$, then $f$ is
hyper-bent. -/
theorem isHyperBent_of_hyperBentSum_eq_one [CharP F 2] {m : ℕ} (hm : 0 < m)
    (hcard : Fintype.card F = 2 ^ (2 * m)) {f : F → ZMod 2} (hf0 : f 0 = 0)
    (hfinv : ∀ (y : (subFieldM F m)ˣ) (x : F), f ((y : F) * x) = f x)
    (hsum : hyperBentSum m f = 1) :
    IsHyperBent m f := by
  intro ω k hk
  by_cases hω : ω = 0
  · subst hω
    rw [extendedWalshTransform_zero_eq hm hcard hf0 hfinv k, hsum]
    have hpos : (0 : ℤ) ≤ (2 : ℤ) ^ m := by positivity
    rw [mul_one, add_sub_cancel, abs_of_nonneg hpos]
  · obtain ⟨u₁, hu₁⟩ := extendedWalshTransform_eq_of_ne_zero hm hcard hf0 hfinv hω hk
    rw [hu₁, hsum, add_sub_cancel_left, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ 2 ^ m)]
    have hsign : |signChar (f ((u₁ : Fˣ) : F))| = 1 := by
      rcases zmod_two_eq_zero_or_one (f ((u₁ : Fˣ) : F)) with hfu | hfu <;> simp [hfu]
    rw [hsign, mul_one]

/-- **Dillon--Charpin--Gong equivalence** (Section 2.1, Eq. (1)): for odd $m \ge 3$ and any
subfield-invariant Boolean function $f$ on $\mathbb{F}_{2^{2m}}$ with $f(0) = 0$, $f$ is
hyper-bent if and only if $\Lambda(f) = 1$. -/
theorem isHyperBent_iff_hyperBentSum_eq_one [CharP F 2] {m : ℕ} (hm : 3 ≤ m)
    (hcard : Fintype.card F = 2 ^ (2 * m)) {f : F → ZMod 2} (hf0 : f 0 = 0)
    (hfinv : ∀ (y : (subFieldM F m)ˣ) (x : F), f ((y : F) * x) = f x) :
    IsHyperBent m f ↔ hyperBentSum m f = 1 := by
  refine ⟨fun hhb ↦ ?_, isHyperBent_of_hyperBentSum_eq_one (by omega) hcard hf0 hfinv⟩
  have h0 := hhb 0 1 (Nat.coprime_one_left _)
  rw [extendedWalshTransform_zero_eq (by omega) hcard hf0 hfinv 1] at h0
  rcases abs_eq (by positivity : (0 : ℤ) ≤ (2 : ℤ) ^ m) |>.mp h0 with hpos | hneg
  · have hmul : ((2 : ℤ) ^ m - 1) * (hyperBentSum m f - 1) = 0 := by linarith
    have hne : (2 : ℤ) ^ m - 1 ≠ 0 := by
      have : (2 : ℤ) ^ 3 ≤ (2 : ℤ) ^ m := pow_le_pow_right₀ (by decide) hm
      omega
    rcases mul_eq_zero.mp hmul with h1 | h2
    · exact absurd h1 hne
    · omega
  · exfalso
    have hmul : ((2 : ℤ) ^ m - 1) * (-hyperBentSum m f) = (2 : ℤ) ^ m + 1 := by linarith
    have hm3 : (2 : ℤ) ^ 3 ≤ (2 : ℤ) ^ m := pow_le_pow_right₀ (by decide) hm
    have hpos : (0 : ℤ) < (2 : ℤ) ^ m - 1 := by omega
    rcases le_or_gt (-hyperBentSum m f) 1 with hle | hge
    · nlinarith
    · have h2 : (2 : ℤ) ≤ -hyperBentSum m f := by omega
      nlinarith

end BooleanWalshMain

/-! ### 5. Binary Dickson Polynomials -/

section Dickson

variable {R : Type*} [CommRing R]

/-- Evaluation $D_r(x)$ of the $r$-th Dickson polynomial of the first kind `dickson 1 1 r`. -/
noncomputable def dicksonEval (r : ℕ) (x : R) : R :=
  (Polynomial.dickson 1 (1 : R) r).eval x

/-- Definitional unfolding of `dicksonEval`. -/
lemma dicksonEval_def (r : ℕ) (x : R) :
    dicksonEval r x = (Polynomial.dickson 1 (1 : R) r).eval x := by
  unfold dicksonEval
  rfl

/-- In characteristic $2$, $D_0(x) = 0$. -/
@[simp]
lemma dicksonEval_zero [CharP R 2] (x : R) : dicksonEval 0 x = 0 := by
  rw [dicksonEval_def, Polynomial.dickson_zero, eval_sub, eval_ofNat, eval_natCast,
    Nat.cast_one]
  norm_num
  exact CharTwo.two_eq_zero

/-- $D_1(x) = x$. -/
@[simp]
lemma dicksonEval_one (x : R) : dicksonEval 1 x = x := by
  rw [dicksonEval_def, Polynomial.dickson_one, eval_X]

/-- In characteristic $2$, $D_{i + 2}(x) = x D_{i + 1}(x) + D_i(x)$. -/
lemma dicksonEval_add_two [CharP R 2] (i : ℕ) (x : R) :
    dicksonEval (i + 2) x = x * dicksonEval (i + 1) x + dicksonEval i x := by
  rw [dicksonEval_def, Polynomial.dickson_add_two, eval_sub, eval_mul, eval_X, eval_mul, eval_C,
    one_mul, sub_eq_add_neg, CharTwo.neg_eq]
  rfl

/-- Composition identity $D_{rp}(x) = D_r(D_p(x))$ (Section 2.3, line 315). -/
theorem dicksonEval_mul (r p : ℕ) (x : R) :
    dicksonEval (r * p) x = dicksonEval r (dicksonEval p x) := by
  rw [dicksonEval_def, Polynomial.dickson_one_one_mul, eval_comp, ← dicksonEval_def,
    ← dicksonEval_def]

/-- Functional identity $D_r(u + u^{-1}) = u^r + (u^{-1})^r$ for units $u \in R^\times$
(Section 2.3, line 317). -/
theorem dicksonEval_units_add_inv (r : ℕ) (u : Rˣ) :
    dicksonEval r ((u : R) + ((u⁻¹ : Rˣ) : R)) = (u : R) ^ r + ((u⁻¹ : Rˣ) : R) ^ r := by
  rw [dicksonEval_def]
  exact Polynomial.dickson_one_one_eval_add_inv (u : R) ((u⁻¹ : Rˣ) : R)
    (by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]) r

/-- Field version of $D_r(u + u^{-1}) = u^r + u^{-r}$ for $u \ne 0$. -/
theorem dicksonEval_add_inv {F : Type*} [Field F] (r : ℕ) {u : F} (hu : u ≠ 0) :
    dicksonEval r (u + u⁻¹) = u ^ r + u⁻¹ ^ r := by
  rw [dicksonEval_def]
  exact Polynomial.dickson_one_one_eval_add_inv u u⁻¹ (mul_inv_cancel₀ hu) r

/-- In characteristic $2$, $D_r(0) = 0$ for every $r \in \mathbb{N}$. -/
@[simp]
lemma dicksonEval_zero_arg [CharP R 2] (r : ℕ) : dicksonEval r (0 : R) = 0 := by
  have h0 : (0 : R) = ((1 : Rˣ) : R) + (((1⁻¹ : Rˣ) : R)) := by
    simp [CharTwo.add_self_eq_zero]
  rw [h0, dicksonEval_units_add_inv r 1, Units.val_one, inv_one, Units.val_one, one_pow,
    CharTwo.add_self_eq_zero]

/-- Explicit integer coefficient $\frac{r}{r - i}\binom{r - i}{i}$ of the $r$-th Dickson
polynomial of the first kind (`0` when $2i > r$). -/
def dicksonCoeff (r i : ℕ) : ℕ :=
  if i = 0 then 1
  else if 2 * i ≤ r then Nat.choose (r - i) i + Nat.choose (r - i - 1) (i - 1)
  else 0

/-- Definitional unfolding of `dicksonCoeff`. -/
lemma dicksonCoeff_def (r i : ℕ) :
    dicksonCoeff r i =
      if i = 0 then 1
      else if 2 * i ≤ r then Nat.choose (r - i) i + Nat.choose (r - i - 1) (i - 1)
      else 0 := by
  unfold dicksonCoeff
  rfl

/-- The coefficient identity $(r - i) \cdot \mathrm{dicksonCoeff}\ r\ i = r \binom{r - i}{i}$
for $2i \le r$. -/
lemma mul_dicksonCoeff {r i : ℕ} (hi : 2 * i ≤ r) :
    (r - i) * dicksonCoeff r i = r * Nat.choose (r - i) i := by
  rcases i with _ | j
  · simp [dicksonCoeff]
  · simp only [dicksonCoeff, Nat.succ_ne_zero, ↓reduceIte, hi, Nat.add_one_sub_one]
    have hmul : (r - (j + 1)) * Nat.choose (r - (j + 1) - 1) j =
        (j + 1) * Nat.choose (r - (j + 1)) (j + 1) := by
      have hpos : 1 ≤ r - (j + 1) := by omega
      have h := Nat.add_one_mul_choose_eq (r - (j + 1) - 1) j
      rw [Nat.sub_add_cancel hpos, mul_comm _ (j + 1)] at h
      exact h
    rw [mul_add, hmul, ← add_mul, show r - (j + 1) + (j + 1) = r by omega]

private lemma dicksonCoeff_eq_zero_of_lt {r i : ℕ} (hi : r / 2 + 1 ≤ i) :
    dicksonCoeff r i = 0 := by
  have hi0 : i ≠ 0 := by omega
  have hnot : ¬ 2 * i ≤ r := by omega
  simp [dicksonCoeff, hi0, hnot]

private lemma dicksonCoeff_add_two {r i : ℕ} (hr : 1 ≤ r) (hi : 1 ≤ i) (hle : 2 * i ≤ r + 2) :
    dicksonCoeff (r + 2) i = dicksonCoeff (r + 1) i + dicksonCoeff r (i - 1) := by
  rcases i with _ | _ | j
  · omega
  · have h1 : 2 * 1 ≤ r + 2 := by omega
    have h2 : 2 * 1 ≤ r + 1 := by omega
    simp [dicksonCoeff, h1, h2]
  · by_cases hle1 : 2 * (j + 2) ≤ r + 1
    · have hle0 : 2 * (j + 1) ≤ r := by omega
      simp only [dicksonCoeff, Nat.succ_ne_zero, ↓reduceIte, hle, hle1, hle0,
        Nat.add_one_sub_one]
      have hs1 : r + 2 - (j + 2) - 1 = (r - (j + 2)) + 1 := by omega
      have hs2 : r + 1 - (j + 2) - 1 = r - (j + 2) := by omega
      have hs3 : r - (j + 1) - 1 = r - (j + 2) := by omega
      have hs4 : r + 2 - (j + 2) = (r - (j + 2)) + 2 := by omega
      have hs5 : r + 1 - (j + 2) = (r - (j + 2)) + 1 := by omega
      have hs6 : r - (j + 1) = (r - (j + 2)) + 1 := by omega
      rw [hs1, hs2, hs3, hs4, hs5, hs6]
      have hp1 : Nat.choose ((r - (j + 2)) + 2) (j + 2) =
          Nat.choose ((r - (j + 2)) + 1) (j + 1) + Nat.choose ((r - (j + 2)) + 1) (j + 2) :=
        Nat.choose_succ_succ _ _
      have hp2 : Nat.choose ((r - (j + 2)) + 1) (j + 1) =
          Nat.choose (r - (j + 2)) j + Nat.choose (r - (j + 2)) (j + 1) :=
        Nat.choose_succ_succ _ _
      rw [show j + 1 + 1 = j + 2 from rfl] at hp1 ⊢
      omega
    · have hlt : r + 2 = 2 * (j + 2) := by omega
      have hle0 : 2 * (j + 1) ≤ r := by omega
      simp only [dicksonCoeff, Nat.succ_ne_zero, ↓reduceIte, hle, hle1, hle0,
        Nat.add_one_sub_one]
      rw [show r + 2 - (j + 2) - 1 = j + 1 by omega, show r + 2 - (j + 2) = j + 2 by omega,
        show r - (j + 1) - 1 = j by omega, show r - (j + 1) = j + 1 by omega,
        zero_add, Nat.choose_self, Nat.choose_self, Nat.choose_self]

/-- Explicit binomial sum representation of the binary Dickson polynomial
$D_r(x) = \sum_{i = 0}^{\lfloor r / 2 \rfloor} \frac{r}{r - i} \binom{r - i}{i} x^{r - 2i}$
in characteristic $2$ for $r \ge 1$ (Section 2.3, line 311). -/
theorem dicksonEval_eq_sum_charTwo [CharP R 2] {r : ℕ} (hr : 1 ≤ r) (x : R) :
    dicksonEval r x =
      ∑ i ∈ Finset.range (r / 2 + 1), (dicksonCoeff r i : R) * x ^ (r - 2 * i) := by
  induction r using Nat.strong_induction_on with
  | _ k ih =>
      rcases k with _ | _ | _ | n
      · omega
      · simp [dicksonCoeff]
      · rw [show (2 : ℕ) = 0 + 2 from rfl, dicksonEval_add_two, dicksonEval_one, dicksonEval_zero,
          add_zero, show (0 + 2 : ℕ) / 2 + 1 = 2 by decide, Finset.sum_range_succ,
          Finset.sum_range_one]
        have hc0 : dicksonCoeff 2 0 = 1 := by decide
        have hc1 : dicksonCoeff 2 1 = 2 := by decide
        change x * x = (dicksonCoeff 2 0 : R) * x ^ (2 - 2 * 0) +
          (dicksonCoeff 2 1 : R) * x ^ (2 - 2 * 1)
        rw [hc0, hc1]
        have h2 : ((2 : ℕ) : R) = 0 := CharTwo.two_eq_zero
        rw [Nat.cast_one, one_mul, h2, zero_mul, add_zero, ← sq]
      · rw [show n + 3 = (n + 1) + 2 by omega, dicksonEval_add_two]
        rw [ih (n + 2) (by omega) (by omega), ih (n + 1) (by omega) (by omega)]
        have hext1 : ∑ i ∈ Finset.range ((n + 2) / 2 + 1),
            (dicksonCoeff (n + 2) i : R) * x ^ (n + 2 - 2 * i) =
            ∑ i ∈ Finset.range ((n + 3) / 2 + 1),
              (dicksonCoeff (n + 2) i : R) * x ^ (n + 2 - 2 * i) := by
          refine Finset.sum_subset (Finset.range_mono (by omega)) fun i _ hi ↦ ?_
          rw [Finset.mem_range, not_lt] at hi
          rw [dicksonCoeff_eq_zero_of_lt hi, Nat.cast_zero, zero_mul]
        have hext2 : ∑ i ∈ Finset.range ((n + 1) / 2 + 1),
            (dicksonCoeff (n + 1) i : R) * x ^ (n + 1 - 2 * i) =
            ∑ i ∈ Finset.range ((n + 3) / 2),
              (dicksonCoeff (n + 1) i : R) * x ^ (n + 1 - 2 * i) := by
          rw [show (n + 3) / 2 = (n + 1) / 2 + 1 by omega]
        rw [hext1, hext2, Finset.mul_sum]
        have hmul : ∑ i ∈ Finset.range ((n + 3) / 2 + 1),
            x * ((dicksonCoeff (n + 2) i : R) * x ^ (n + 2 - 2 * i)) =
            ∑ i ∈ Finset.range ((n + 3) / 2 + 1),
              (dicksonCoeff (n + 2) i : R) * x ^ (n + 3 - 2 * i) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [Finset.mem_range] at hi
          by_cases hle : 2 * i ≤ n + 2
          · rw [mul_left_comm, ← pow_succ', show n + 2 - 2 * i + 1 = n + 3 - 2 * i by omega]
          · rw [dicksonCoeff_eq_zero_of_lt (by omega)]
            simp
        have hshift : (∑ i ∈ Finset.range ((n + 3) / 2),
            (dicksonCoeff (n + 1) i : R) * x ^ (n + 1 - 2 * i)) =
            ∑ i ∈ Finset.range ((n + 3) / 2 + 1),
              (if i = 0 then (0 : R)
              else (dicksonCoeff (n + 1) (i - 1) : R) * x ^ (n + 3 - 2 * i)) := by
          rw [Finset.sum_range_succ']
          simp only [↓reduceIte, add_zero]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_one_sub_one]
          congr 2
          omega
        rw [hmul, hshift, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Finset.mem_range] at hi
        rcases i with _ | j
        · simp [dicksonCoeff]
        · simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_one_sub_one, ← add_mul, ← Nat.cast_add]
          have hc := dicksonCoeff_add_two (r := n + 1) (i := j + 1)
            (by omega) (by omega) (by omega)
          simp only [Nat.add_one_sub_one] at hc
          rw [show n + 1 + 2 = n + 3 by omega, show n + 1 + 1 = n + 2 by omega] at hc
          rw [← hc, show n + 1 + 2 = n + 3 by omega]

end Dickson

end Papers.arxiv_2407_01946
