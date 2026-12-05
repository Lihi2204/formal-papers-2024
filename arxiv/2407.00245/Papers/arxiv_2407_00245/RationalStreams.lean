module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ekaterina Piotrovskaya, Leo Lobski, Fabio
   Zanasi, "Learning Closed Signal Flow Graphs", arXiv:2407.00245,
   https://arxiv.org/abs/2407.00245. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.LinearRecurrence
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.PowerSeries.Inverse

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rational Streams and Linear Independence of Stream Derivatives

Formalizes Section 2.1 of *Learning Closed Signal Flow Graphs* (`arXiv:2407.00245`,
`main.tex:74-84`): streams over a field `k`, stream derivatives, polynomial streams, rational
streams via convolution quotients in `PowerSeries k`, equivalence with Mathlib's
`LinearRecurrence`, and the linear-independence lemma (`\label{Linear independence}`,
`main.tex:79-82`).

## Main definitions

* `Papers.arxiv_2407_00245.streamDeriv` and `iterDeriv`: stream derivative `σ'` and iterated
  stream derivatives `σ⁽ᵐ⁾`.
* `Papers.arxiv_2407_00245.IsPolynomialStream`: streams represented by a polynomial in `k[X]`.
* `Papers.arxiv_2407_00245.IsRationalStream`: streams represented as a ratio `p * q⁻¹` of
  polynomial streams in `PowerSeries k` with `q.coeff 0 ≠ 0`.
* `Papers.arxiv_2407_00245.derivSubspace` and `rationalOrder`: the `k`-subspace spanned by all
  iterated stream derivatives and its dimension.

## Main results

* `isRationalStream_iff_exists_linearRecurrence`: a stream is rational iff it satisfies a finite
  linear recurrence.
* `isRationalStream_iff_finite_derivSubspace`: a stream is rational iff its derivative subspace is
  finite-dimensional.
* `zero_stream_rational_no_pos_linIndep`: counterexample showing the zero stream is rational but
  admits no `n ≥ 1` with linearly independent `{σ⁽⁰⁾, ..., σ⁽ⁿ⁻¹⁾}`.
* `rational_stream_linear_independence`: for every nonzero rational stream `σ`, there is a unique
  `n ≥ 1` (`rationalOrder σ`) such that `σ⁽⁰⁾, ..., σ⁽ⁿ⁻¹⁾` are linearly independent both in
  `ℕ → k` and as length-`n` prefix vectors in `Fin n → k`, and `σ⁽ⁿ⁾` is a unique `k`-linear
  combination of `σ⁽⁰⁾, ..., σ⁽ⁿ⁻¹⁾`.
-/

public section

namespace Papers.arxiv_2407_00245

universe u

section BasicDefs

variable {k : Type u}

/-- The stream derivative `σ' = (σ₁, σ₂, σ₃, ...)` of a stream `σ : ℕ → k` (`main.tex:76`). -/
def streamDeriv (σ : ℕ → k) : ℕ → k :=
  fun n ↦ σ (n + 1)

/-- The `m`-th iterated stream derivative `σ⁽ᵐ⁾ = (σₘ, σₘ₊₁, ...)` (`main.tex:81`). -/
def iterDeriv (σ : ℕ → k) (m : ℕ) : ℕ → k :=
  fun n ↦ σ (m + n)

@[simp]
theorem streamDeriv_apply (σ : ℕ → k) (n : ℕ) : streamDeriv σ n = σ (n + 1) := by
  rfl

@[simp]
theorem iterDeriv_apply (σ : ℕ → k) (m n : ℕ) : iterDeriv σ m n = σ (m + n) := by
  rfl

@[simp]
theorem iterDeriv_zero (σ : ℕ → k) : iterDeriv σ 0 = σ := by
  funext n
  simp

theorem iterDeriv_succ (σ : ℕ → k) (m : ℕ) :
    iterDeriv σ (m + 1) = streamDeriv (iterDeriv σ m) := by
  funext n
  simp only [iterDeriv_apply, streamDeriv_apply]
  congr 1
  omega

theorem iterDeriv_add (σ : ℕ → k) (m r : ℕ) :
    iterDeriv (iterDeriv σ m) r = iterDeriv σ (m + r) := by
  funext n
  simp [add_assoc]

@[simp]
theorem iterDeriv_zero_stream [Zero k] (m : ℕ) : iterDeriv (0 : ℕ → k) m = 0 := by
  funext n
  rfl

theorem iterDeriv_linear_comb [Semiring k] {ι : Type*} (s : Finset ι) (c : ι → k)
    (σ : ι → ℕ → k) (m : ℕ) :
    iterDeriv (∑ i ∈ s, c i • σ i) m = ∑ i ∈ s, c i • iterDeriv (σ i) m := by
  funext n
  simp [Finset.sum_apply]

end BasicDefs

section RationalStreams

variable {k : Type u} [Field k]

/-- A stream `σ : ℕ → k` is polynomial if it equals a polynomial in `PowerSeries k`
(`main.tex:78`). -/
def IsPolynomialStream (σ : ℕ → k) : Prop :=
  ∃ p : Polynomial k, PowerSeries.mk σ = (p : PowerSeries k)

/-- A stream `σ : ℕ → k` is rational if it is the convolution product `p * q⁻¹` of a polynomial
stream `p` with the inverse of a polynomial stream `q` having nonzero constant term
(`main.tex:78`). -/
def IsRationalStream (σ : ℕ → k) : Prop :=
  ∃ p q : Polynomial k, q.coeff 0 ≠ 0 ∧
    PowerSeries.mk σ = (p : PowerSeries k) * (q : PowerSeries k)⁻¹

/-- The `k`-linear subspace of `ℕ → k` spanned by all iterated stream derivatives of `σ`. -/
def derivSubspace (σ : ℕ → k) : Submodule k (ℕ → k) :=
  Submodule.span k (Set.range (iterDeriv σ))

/-- The minimal linear-recurrence order of `σ`, defined as the `k`-dimension of its derivative
subspace `derivSubspace σ`. -/
noncomputable def rationalOrder (σ : ℕ → k) : ℕ :=
  Module.finrank k (derivSubspace σ)

theorem isPolynomialStream_iff_eventually_zero {σ : ℕ → k} :
    IsPolynomialStream σ ↔ ∃ N : ℕ, ∀ n ≥ N, σ n = 0 := by
  constructor
  · rintro ⟨p, hp⟩
    refine ⟨p.natDegree + 1, fun n hn ↦ ?_⟩
    have hcoeff := congrArg (PowerSeries.coeff n) hp
    simp only [PowerSeries.coeff_mk, Polynomial.coeff_coe] at hcoeff
    rw [hcoeff]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  · rintro ⟨N, hN⟩
    refine ⟨PowerSeries.trunc N (PowerSeries.mk σ), ?_⟩
    ext n
    simp only [PowerSeries.coeff_mk, Polynomial.coeff_coe, PowerSeries.coeff_trunc]
    split_ifs with h
    · simp
    · exact hN n (by omega)

private theorem toPowerSeries_mul_inv {q : Polynomial k} (hq : q.coeff 0 ≠ 0) :
    (q : PowerSeries k) * (q : PowerSeries k)⁻¹ = 1 := by
  refine PowerSeries.mul_inv_cancel (q : PowerSeries k) ?_
  simpa using hq

/-- A stream `σ` is rational iff there exist polynomials `p, q` with `q.coeff 0 ≠ 0` such that
`q * PowerSeries.mk σ = p`. -/
theorem isRationalStream_iff_mul_eq {σ : ℕ → k} :
    IsRationalStream σ ↔
      ∃ p q : Polynomial k, q.coeff 0 ≠ 0 ∧
        (q : PowerSeries k) * PowerSeries.mk σ = (p : PowerSeries k) := by
  constructor
  · rintro ⟨p, q, hq, hσ⟩
    refine ⟨p, q, hq, ?_⟩
    rw [hσ, ← mul_assoc, mul_comm (q : PowerSeries k) (p : PowerSeries k), mul_assoc,
      toPowerSeries_mul_inv hq, mul_one]
  · rintro ⟨p, q, hq, hmul⟩
    refine ⟨p, q, hq, ?_⟩
    have h1 := congrArg (· * (q : PowerSeries k)⁻¹) hmul
    rw [mul_comm (q : PowerSeries k) (PowerSeries.mk σ), mul_assoc,
      toPowerSeries_mul_inv hq, mul_one] at h1
    exact h1

/-- The zero stream is rational (`0 / 1`). -/
theorem isRationalStream_zero : IsRationalStream (0 : ℕ → k) := by
  rw [isRationalStream_iff_mul_eq]
  refine ⟨0, 1, by simp, ?_⟩
  ext n
  simp

/-- Every polynomial stream is rational. -/
theorem isRationalStream_of_isPolynomialStream {σ : ℕ → k} (hσ : IsPolynomialStream σ) :
    IsRationalStream σ := by
  rw [isRationalStream_iff_mul_eq]
  rcases hσ with ⟨p, hp⟩
  exact ⟨p, 1, by simp, by simp [hp]⟩

/-- The alternating stream `(1, 0, 1, 0, ...)` from `main.tex:78` is rational with `p = 1` and
`q = 1 - X ^ 2`. -/
theorem isRationalStream_alternating :
    IsRationalStream (fun n : ℕ ↦ if Even n then (1 : k) else 0) := by
  rw [isRationalStream_iff_mul_eq]
  refine ⟨1, 1 - Polynomial.X ^ 2, by simp, ?_⟩
  ext n
  have hsub : ((1 - Polynomial.X ^ 2 : Polynomial k) : PowerSeries k) =
      1 - PowerSeries.X ^ 2 := by
    simp
  rw [hsub, sub_mul, one_mul, map_sub, PowerSeries.coeff_mk, mul_comm (PowerSeries.X ^ 2),
    PowerSeries.coeff_mul_X_pow', Polynomial.coeff_coe, Polynomial.coeff_one]
  cases n with
  | zero => simp
  | succ m =>
    cases m with
    | zero => simp
    | succ r =>
      have hge : 2 ≤ r + 2 := by omega
      have hne : r + 2 ≠ 0 := by omega
      simp only [hge, ↓reduceIte, hne, PowerSeries.coeff_mk]
      have hsub2 : r + 2 - 2 = r := by omega
      rw [hsub2]
      have hev : Even (r + 2) ↔ Even r := by
        simp [Nat.even_add]
      by_cases hr : Even r
      · simp [hev.mpr hr, hr]
      · simp [hev.not.mpr hr, hr]

/-- A stream satisfying a `LinearRecurrence` has all iterated derivatives in the span of the
first `E.order` derivatives. -/
theorem iterDeriv_mem_span_of_isSolution {E : LinearRecurrence k} {σ : ℕ → k}
    (hsol : E.IsSolution σ) (m : ℕ) :
    iterDeriv σ m ∈
      Submodule.span k (Set.range fun i : Fin E.order ↦ iterDeriv σ i.1) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hm : m < E.order
    · exact Submodule.subset_span ⟨⟨m, hm⟩, rfl⟩
    · have hge : E.order ≤ m := Nat.le_of_not_lt hm
      have heq : iterDeriv σ m =
          ∑ i : Fin E.order, E.coeffs i • iterDeriv σ ((m - E.order) + i.1) := by
        funext n
        rw [Finset.sum_apply]
        simp only [iterDeriv_apply, Pi.smul_apply, smul_eq_mul]
        have hstep := hsol ((m - E.order) + n)
        have hidx : (m - E.order) + n + E.order = m + n := by omega
        rw [hidx] at hstep
        rw [hstep]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hidx2 : (m - E.order) + n + i.1 = (m - E.order) + i.1 + n := by omega
        rw [hidx2]
      rw [heq]
      refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
      exact ih ((m - E.order) + i.1) (by omega)

/-- Every solution of a `LinearRecurrence` is a rational stream. -/
theorem isRationalStream_of_linearRecurrence {E : LinearRecurrence k} {σ : ℕ → k}
    (hsol : E.IsSolution σ) : IsRationalStream σ := by
  rw [isRationalStream_iff_mul_eq]
  set d := E.order
  let q : Polynomial k :=
    1 - ∑ i : Fin d, Polynomial.C (E.coeffs i) * Polynomial.X ^ (d - i.1)
  have hq0 : q.coeff 0 ≠ 0 := by
    have hsum0 : (∑ i : Fin d, Polynomial.C (E.coeffs i) * Polynomial.X ^ (d - i.1)).coeff 0 =
        0 := by
      change Polynomial.lcoeff k 0 (∑ i : Fin d, Polynomial.C (E.coeffs i) *
        Polynomial.X ^ (d - i.1)) = 0
      rw [map_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      change (Polynomial.C (E.coeffs i) * Polynomial.X ^ (d - i.1)).coeff 0 = 0
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      have hi : i.1 < d := i.2
      have hne : 0 ≠ d - i.1 := by omega
      simp [hne]
    rw [show q.coeff 0 = (1 : Polynomial k).coeff 0 -
        (∑ i : Fin d, Polynomial.C (E.coeffs i) * Polynomial.X ^ (d - i.1)).coeff 0 from
      Polynomial.coeff_sub _ _ 0]
    rw [hsum0]
    simp
  have hzero : ∀ m ≥ d,
      PowerSeries.coeff m ((q : PowerSeries k) * PowerSeries.mk σ) = 0 := by
    intro m hm
    have hqps : (q : PowerSeries k) =
        1 - ∑ i : Fin d, PowerSeries.C (E.coeffs i) * PowerSeries.X ^ (d - i.1) := by
      change Polynomial.coeToPowerSeries.ringHom q = _
      simp only [q, map_sub, map_one, map_sum, map_mul, map_pow,
        Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C, Polynomial.coe_X]
    rw [hqps, sub_mul, one_mul, Finset.sum_mul, map_sub, map_sum, PowerSeries.coeff_mk]
    have hterm : ∀ i : Fin d,
        PowerSeries.coeff m
          (PowerSeries.C (E.coeffs i) * PowerSeries.X ^ (d - i.1) * PowerSeries.mk σ) =
          E.coeffs i * σ ((m - d) + i.1) := by
      intro i
      have hi : i.1 < d := i.2
      have hdm : d ≤ m := hm
      rw [mul_assoc, PowerSeries.coeff_C_mul, mul_comm (PowerSeries.X ^ (d - i.1)),
        PowerSeries.coeff_mul_X_pow']
      have hle : d - i.1 ≤ m := by omega
      simp only [hle, ↓reduceIte, PowerSeries.coeff_mk]
      congr 2
      omega
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i]
    have hstep := hsol (m - d)
    have hm' : m - d + d = m := by omega
    rw [hm'] at hstep
    rw [hstep, sub_self]
  refine ⟨PowerSeries.trunc d ((q : PowerSeries k) * PowerSeries.mk σ), q, hq0, ?_⟩
  ext m
  rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc]
  split_ifs with hm
  · rfl
  · exact hzero m (by omega)

/-- Every rational stream satisfies a finite `LinearRecurrence`. -/
theorem exists_linearRecurrence_of_isRationalStream {σ : ℕ → k} (hσ : IsRationalStream σ) :
    ∃ E : LinearRecurrence k, E.IsSolution σ := by
  rw [isRationalStream_iff_mul_eq] at hσ
  rcases hσ with ⟨p, q, hq0, hmul⟩
  set d := q.natDegree
  set M := max (p.natDegree + 1) d
  have hMp : p.natDegree + 1 ≤ M := le_max_left _ _
  have hMd : d ≤ M := le_max_right _ _
  let coeffs : Fin M → k := fun i ↦
    if M - i.1 ≤ d then -(q.coeff (M - i.1) / q.coeff 0) else 0
  refine ⟨⟨M, coeffs⟩, fun n ↦ ?_⟩
  have hcoeff := congrArg (PowerSeries.coeff (n + M)) hmul
  rw [Polynomial.coeff_coe,
    Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < n + M)] at hcoeff
  rw [PowerSeries.coeff_mul] at hcoeff
  have hsum_range :
      ∑ x ∈ Finset.antidiagonal (n + M),
        PowerSeries.coeff x.1 (q : PowerSeries k) * PowerSeries.coeff x.2 (PowerSeries.mk σ) =
      ∑ j ∈ Finset.range (d + 1), q.coeff j * σ (n + M - j) := by
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ PowerSeries.coeff a (q : PowerSeries k) * PowerSeries.coeff b (PowerSeries.mk σ))]
    simp only [Polynomial.coeff_coe, PowerSeries.coeff_mk]
    symm
    refine Finset.sum_subset (Finset.range_mono (by omega : d + 1 ≤ n + M + 1)) ?_
    intro j hj hjnot
    rw [Finset.mem_range] at hj hjnot
    have hgt : d < j := by omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, zero_mul]
  rw [hsum_range] at hcoeff
  have hsplit :
      ∑ j ∈ Finset.range (d + 1), q.coeff j * σ (n + M - j) =
        q.coeff 0 * σ (n + M) +
          ∑ j ∈ Finset.Ico 1 (d + 1), q.coeff j * σ (n + M - j) := by
    rw [Finset.sum_range_eq_add_Ico _ (by omega : 0 < d + 1)]
    simp
  rw [hsplit] at hcoeff
  have hmain : σ (n + M) =
      ∑ j ∈ Finset.Ico 1 (d + 1), (-(q.coeff j / q.coeff 0)) * σ (n + M - j) := by
    have h1 : q.coeff 0 * σ (n + M) =
        -(∑ j ∈ Finset.Ico 1 (d + 1), q.coeff j * σ (n + M - j)) := by
      exact eq_neg_of_add_eq_zero_left hcoeff
    calc
      σ (n + M) = (q.coeff 0)⁻¹ * (q.coeff 0 * σ (n + M)) := by
        rw [inv_mul_cancel_left₀ hq0]
      _ = (q.coeff 0)⁻¹ * (-(∑ j ∈ Finset.Ico 1 (d + 1), q.coeff j * σ (n + M - j))) := by
        rw [h1]
      _ = ∑ j ∈ Finset.Ico 1 (d + 1), (-(q.coeff j / q.coeff 0)) * σ (n + M - j) := by
        rw [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        field_simp [hq0]
  rw [hmain]
  symm
  let S : Finset (Fin M) := Finset.univ.filter (fun i : Fin M ↦ M - i.1 ≤ d)
  calc
    ∑ i : Fin M, coeffs i * σ (n + i.1)
        = ∑ i ∈ S, (-(q.coeff (M - i.1) / q.coeff 0)) * σ (n + i.1) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin M ↦ M - i.1 ≤ d)]
      have hzero2 : ∑ i ∈ Finset.univ.filter (fun i : Fin M ↦ ¬ M - i.1 ≤ d),
          coeffs i * σ (n + i.1) = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        rw [Finset.mem_filter] at hi
        simp only [coeffs, hi.2, ↓reduceIte, zero_mul]
      rw [hzero2, add_zero]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_filter] at hi
      simp only [coeffs, hi.2, ↓reduceIte]
    _ = ∑ j ∈ Finset.Ico 1 (d + 1), (-(q.coeff j / q.coeff 0)) * σ (n + M - j) := by
      refine Finset.sum_bij (fun i _ ↦ M - i.1) ?_ ?_ ?_ ?_
      · intro i hi
        rw [Finset.mem_filter] at hi
        have hi2 : i.1 < M := i.2
        have hle : M - i.1 ≤ d := hi.2
        rw [Finset.mem_Ico]
        omega
      · intro i₁ _ i₂ _ h
        have h1 : i₁.1 < M := i₁.2
        have h2 : i₂.1 < M := i₂.2
        ext
        omega
      · intro j hj
        rw [Finset.mem_Ico] at hj
        refine ⟨⟨M - j, by omega⟩, ?_, ?_⟩
        · rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          change M - (M - j) ≤ d
          omega
        · dsimp only
          omega
      · intro i hi
        have hi2 : i.1 < M := i.2
        congr 2
        omega

/-- A stream is rational iff it satisfies a finite `LinearRecurrence`. -/
theorem isRationalStream_iff_exists_linearRecurrence {σ : ℕ → k} :
    IsRationalStream σ ↔ ∃ E : LinearRecurrence k, E.IsSolution σ :=
  ⟨exists_linearRecurrence_of_isRationalStream, fun ⟨_, h⟩ ↦
    isRationalStream_of_linearRecurrence h⟩

/-- If `E.IsSolution σ`, then `derivSubspace σ` equals the span of the first `E.order` derivatives
and is therefore finite-dimensional of rank at most `E.order`. -/
theorem derivSubspace_eq_span_of_isSolution {E : LinearRecurrence k} {σ : ℕ → k}
    (hsol : E.IsSolution σ) :
    derivSubspace σ = Submodule.span k (Set.range fun i : Fin E.order ↦ iterDeriv σ i.1) := by
  apply le_antisymm
  · rw [derivSubspace, Submodule.span_le]
    rintro _ ⟨m, rfl⟩
    exact iterDeriv_mem_span_of_isSolution hsol m
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨i.1, rfl⟩

/-- Every rational stream has a finite-dimensional derivative subspace. -/
theorem finite_derivSubspace_of_isRationalStream {σ : ℕ → k} (hσ : IsRationalStream σ) :
    Module.Finite k (derivSubspace σ) := by
  rcases exists_linearRecurrence_of_isRationalStream hσ with ⟨E, hsol⟩
  rw [derivSubspace_eq_span_of_isSolution hsol]
  exact Module.Finite.span_of_finite k (Set.finite_range _)

/-- Any `m` linearly independent initial derivatives yield the lower bound `m ≤ rationalOrder σ`. -/
theorem le_rationalOrder_of_linearIndependent {σ : ℕ → k} (hσ : IsRationalStream σ) {m : ℕ}
    (hli : LinearIndependent k (fun i : Fin m ↦ iterDeriv σ i.1)) :
    m ≤ rationalOrder σ := by
  have hfin : Module.Finite k (derivSubspace σ) := finite_derivSubspace_of_isRationalStream hσ
  let f : Fin m → derivSubspace σ :=
    fun i ↦ ⟨iterDeriv σ i.1, Submodule.subset_span ⟨i.1, rfl⟩⟩
  have hli' : LinearIndependent k f := hli.of_comp (derivSubspace σ).subtype
  have hcard := LinearIndependent.fintype_card_le_finrank hli'
  simpa [rationalOrder] using hcard

/-- If `E.IsSolution σ`, then `rationalOrder σ ≤ E.order`. -/
theorem rationalOrder_le_of_isSolution {E : LinearRecurrence k} {σ : ℕ → k}
    (hsol : E.IsSolution σ) : rationalOrder σ ≤ E.order := by
  classical
  unfold rationalOrder
  rw [derivSubspace_eq_span_of_isSolution hsol]
  let s : Set (ℕ → k) := Set.range fun i : Fin E.order ↦ iterDeriv σ i.1
  have : Fintype s := Set.fintypeRange _
  calc
    Module.finrank k (Submodule.span k s) ≤ s.toFinset.card := finrank_span_le_card s
    _ ≤ Fintype.card (Fin E.order) := by
      rw [Set.toFinset_range]
      exact Finset.card_image_le
    _ = E.order := Fintype.card_fin E.order

private theorem linearIndependent_fin_of_not_mem_span {V : Type*} [AddCommGroup V] [Module k V]
    {v : ℕ → V} {m : ℕ}
    (h : ∀ j < m, v j ∉ Submodule.span k (Set.range fun i : Fin j ↦ v i.1)) :
    LinearIndependent k (fun i : Fin m ↦ v i.1) := by
  induction m with
  | zero => exact linearIndependent_empty_type
  | succ m ih =>
    have hprev : LinearIndependent k (fun i : Fin m ↦ v i.1) :=
      ih fun j hj ↦ h j (Nat.lt_succ_of_lt hj)
    have hlast : v m ∉ Submodule.span k (Set.range fun i : Fin m ↦ v i.1) :=
      h m (Nat.lt_succ_self m)
    rw [Fintype.linearIndependent_iff] at hprev ⊢
    intro g hg
    rw [Fin.sum_univ_castSucc] at hg
    have hgm : g (Fin.last m) = 0 := by
      by_contra hne
      apply hlast
      have hvm : v m = -(g (Fin.last m))⁻¹ •
          ∑ i : Fin m, g i.castSucc • v i.1 := by
        have h1 : g (Fin.last m) • v m = -(∑ i : Fin m, g i.castSucc • v i.1) :=
          eq_neg_of_add_eq_zero_right hg
        calc
          v m = (g (Fin.last m))⁻¹ • (g (Fin.last m) • v m) := by
            rw [inv_smul_smul₀ hne]
          _ = (g (Fin.last m))⁻¹ • -(∑ i : Fin m, g i.castSucc • v i.1) := by
            rw [h1]
          _ = -(g (Fin.last m))⁻¹ • ∑ i : Fin m, g i.castSucc • v i.1 := by
            rw [smul_neg, neg_smul]
      rw [hvm]
      exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
    rw [hgm, zero_smul, add_zero] at hg
    have hrest := hprev (fun i : Fin m ↦ g i.castSucc) hg
    intro i
    refine Fin.lastCases hgm (fun j ↦ hrest j) i

private theorem exists_dep_index_of_finite_derivSubspace {σ : ℕ → k}
    (hfin : Module.Finite k (derivSubspace σ)) :
    ∃ m : ℕ, iterDeriv σ m ∈
      Submodule.span k (Set.range fun i : Fin m ↦ iterDeriv σ i.1) := by
  by_contra hno
  push Not at hno
  set N := Module.finrank k (derivSubspace σ) + 1
  have hli : LinearIndependent k (fun i : Fin N ↦ iterDeriv σ i.1) :=
    linearIndependent_fin_of_not_mem_span (fun j _ ↦ hno j)
  let f : Fin N → derivSubspace σ :=
    fun i ↦ ⟨iterDeriv σ i.1, Submodule.subset_span ⟨i.1, rfl⟩⟩
  have hli' : LinearIndependent k f :=
    hli.of_comp (derivSubspace σ).subtype
  have hcard : Fintype.card (Fin N) ≤ Module.finrank k (derivSubspace σ) :=
    LinearIndependent.fintype_card_le_finrank hli'
  rw [Fintype.card_fin] at hcard
  omega

/-- A stream is rational iff its derivative subspace is finite-dimensional. -/
theorem isRationalStream_iff_finite_derivSubspace {σ : ℕ → k} :
    IsRationalStream σ ↔ Module.Finite k (derivSubspace σ) := by
  constructor
  · exact finite_derivSubspace_of_isRationalStream
  · intro hfin
    classical
    rcases exists_dep_index_of_finite_derivSubspace hfin with ⟨m, hm⟩
    rw [Submodule.mem_span_range_iff_exists_fun] at hm
    rcases hm with ⟨c, hc⟩
    refine isRationalStream_of_linearRecurrence (E := ⟨m, c⟩) (fun n ↦ ?_)
    have hval := congrFun hc n
    rw [Finset.sum_apply] at hval
    simpa [iterDeriv_apply, add_comm] using hval.symm

/-- Core structural theorem for any rational stream `σ` with `n = rationalOrder σ`:
the first `n` derivatives are linearly independent in `ℕ → k`, their length-`n` prefixes are
linearly independent in `Fin n → k`, and `σ⁽ⁿ⁾` is a unique `k`-linear combination of
`σ⁽⁰⁾, ..., σ⁽ⁿ⁻¹⁾`. -/
theorem rationalOrder_spec {σ : ℕ → k} (hσ : IsRationalStream σ) :
    let n := rationalOrder σ
    LinearIndependent k (fun i : Fin n ↦ iterDeriv σ i.1) ∧
    LinearIndependent k (fun i : Fin n ↦ fun j : Fin n ↦ σ (i.1 + j.1)) ∧
    ∃! c : Fin n → k, iterDeriv σ n = ∑ i : Fin n, c i • iterDeriv σ i.1 := by
  classical
  have hfin : Module.Finite k (derivSubspace σ) := finite_derivSubspace_of_isRationalStream hσ
  have hex := exists_dep_index_of_finite_derivSubspace hfin
  have hm_mem : iterDeriv σ (Nat.find hex) ∈
      Submodule.span k (Set.range fun i : Fin (Nat.find hex) ↦ iterDeriv σ i.1) :=
    Nat.find_spec hex
  have hm_min : ∀ j < Nat.find hex, iterDeriv σ j ∉
      Submodule.span k (Set.range fun i : Fin j ↦ iterDeriv σ i.1) :=
    fun j hj ↦ Nat.find_min hex hj
  generalize Nat.find hex = m at hm_mem hm_min
  have hli_m : LinearIndependent k (fun i : Fin m ↦ iterDeriv σ i.1) :=
    linearIndependent_fin_of_not_mem_span hm_min
  rw [Submodule.mem_span_range_iff_exists_fun] at hm_mem
  rcases hm_mem with ⟨c, hc⟩
  have hsol : (⟨m, c⟩ : LinearRecurrence k).IsSolution σ := by
    intro r
    have hval := congrFun hc r
    rw [Finset.sum_apply] at hval
    simpa [iterDeriv_apply, add_comm] using hval.symm
  have hsub_eq : derivSubspace σ =
      Submodule.span k (Set.range fun i : Fin m ↦ iterDeriv σ i.1) :=
    derivSubspace_eq_span_of_isSolution hsol
  have hm_eq : rationalOrder σ = m := by
    unfold rationalOrder
    rw [hsub_eq, finrank_span_eq_card hli_m, Fintype.card_fin]
  dsimp only
  rw [hm_eq]
  refine ⟨hli_m, ?_, ⟨c, hc.symm, fun c' hc' ↦ ?_⟩⟩
  · rw [Fintype.linearIndependent_iff]
    intro a ha
    let E : LinearRecurrence k := ⟨m, c⟩
    let τ : ℕ → k := ∑ i : Fin m, a i • iterDeriv σ i.1
    have hτ_sol : E.IsSolution τ := by
      rw [E.is_sol_iff_mem_solSpace]
      refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
      rw [← E.is_sol_iff_mem_solSpace]
      intro r
      have hstep := hsol (i.1 + r)
      have hidx : i.1 + r + m = i.1 + (r + m) := by omega
      simp only [iterDeriv_apply, E] at hstep ⊢
      rw [← hidx, hstep]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 2
      omega
    have h0_sol : E.IsSolution (0 : ℕ → k) := by
      rw [E.is_sol_iff_mem_solSpace]
      exact Submodule.zero_mem _
    have hτ_eq0 : τ = 0 := by
      rw [E.eq_iff_eqOn_range_order τ 0 hτ_sol h0_sol]
      intro j hj
      rw [Finset.mem_coe, Finset.mem_range] at hj
      have hj' := congrFun ha ⟨j, hj⟩
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj' ⊢
      simpa [τ, iterDeriv_apply] using hj'
    rw [Fintype.linearIndependent_iff] at hli_m
    exact hli_m a hτ_eq0
  · rw [Fintype.linearIndependent_iff] at hli_m
    have hdiff : ∑ i : Fin m, (c' i - c i) • iterDeriv σ i.1 = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib, ← hc', hc, sub_self]
    funext i
    exact sub_eq_zero.mp (hli_m (fun i ↦ c' i - c i) hdiff i)

/-- A rational stream has `rationalOrder σ = 0` iff `σ = 0`. -/
theorem rationalOrder_eq_zero_iff {σ : ℕ → k} (hσ : IsRationalStream σ) :
    rationalOrder σ = 0 ↔ σ = 0 := by
  have hfin : Module.Finite k (derivSubspace σ) := finite_derivSubspace_of_isRationalStream hσ
  constructor
  · intro h0
    by_contra hne
    have hmem : σ ∈ derivSubspace σ := by
      have h0mem : iterDeriv σ 0 ∈ derivSubspace σ := Submodule.subset_span ⟨0, rfl⟩
      simpa using h0mem
    let f : Fin 1 → derivSubspace σ := fun _ ↦ ⟨σ, hmem⟩
    have hli : LinearIndependent k f := by
      rw [Fintype.linearIndependent_iff]
      intro a ha i
      have hval := congrArg Subtype.val ha
      simp only [Fin.sum_univ_one, Submodule.coe_smul, Submodule.coe_zero, f] at hval
      have ha0 : a 0 = 0 := (smul_eq_zero.mp hval).resolve_right hne
      have hi0 : i = 0 := Subsingleton.elim i 0
      rw [hi0, ha0]
    have hle : 1 ≤ Module.finrank k (derivSubspace σ) := by
      simpa using LinearIndependent.fintype_card_le_finrank hli
    unfold rationalOrder at h0
    omega
  · rintro rfl
    have hbot : derivSubspace (0 : ℕ → k) = ⊥ := by
      rw [derivSubspace, Submodule.span_eq_bot]
      rintro _ ⟨m, rfl⟩
      exact iterDeriv_zero_stream m
    unfold rationalOrder
    rw [hbot]
    exact finrank_bot k (ℕ → k)

/-- For a rational stream, `1 ≤ rationalOrder σ` iff `σ ≠ 0`. -/
theorem one_le_rationalOrder_iff {σ : ℕ → k} (hσ : IsRationalStream σ) :
    1 ≤ rationalOrder σ ↔ σ ≠ 0 := by
  rw [Nat.one_le_iff_ne_zero, ne_eq, rationalOrder_eq_zero_iff hσ]

/-- **Counterexample to the literal `n ≥ 1` hypothesis-free statement of Lemma (`Linear
independence`, `main.tex:79-82`)**: the zero stream `0 : ℕ → k` is rational, yet there is no
`n ≥ 1` for which `{σ⁽⁰⁾, ..., σ⁽ⁿ⁻¹⁾}` is linearly independent in `ℕ → k`. -/
theorem zero_stream_rational_no_pos_linIndep :
    IsRationalStream (0 : ℕ → k) ∧
      ¬ ∃ n : ℕ, 1 ≤ n ∧ LinearIndependent k (fun i : Fin n ↦ iterDeriv (0 : ℕ → k) i.1) := by
  refine ⟨isRationalStream_zero, ?_⟩
  rintro ⟨n, hn, hli⟩
  have hne : iterDeriv (0 : ℕ → k) (⟨0, hn⟩ : Fin n).1 ≠ 0 := hli.ne_zero ⟨0, hn⟩
  exact hne (iterDeriv_zero_stream 0)

/-- Companion counterexample directly ruling out length-`n` prefix linear independence in `k^n` for
the zero stream with `n ≥ 1`. -/
theorem zero_stream_no_pos_prefix_linIndep :
    ¬ ∃ n : ℕ, 1 ≤ n ∧
      LinearIndependent k (fun i : Fin n ↦ fun j : Fin n ↦ (0 : ℕ → k) (i.1 + j.1)) := by
  rintro ⟨n, hn, hli⟩
  have hne := hli.ne_zero ⟨0, hn⟩
  exact hne rfl

/-- **Lemma (`\label{Linear independence}`, `main.tex:79-82`, sharpened with `σ ≠ 0`)**:
for any nonzero rational stream `σ`, there exists a unique `n ≥ 1` (equal to `rationalOrder σ`)
such that `{σ⁽⁰⁾, ..., σ⁽ⁿ⁻¹⁾}` are linearly independent both in `ℕ → k` and as length-`n` prefix
vectors in `Fin n → k`, and `σ⁽ⁿ⁾ = ∑ i, c i • σ⁽ⁱ⁾` for unique `c₀, ..., cₙ₋₁ ∈ k`. -/
theorem rational_stream_linear_independence {σ : ℕ → k} (hσ : IsRationalStream σ)
    (hne : σ ≠ 0) :
    ∃! n : ℕ, 1 ≤ n ∧
      LinearIndependent k (fun i : Fin n ↦ iterDeriv σ i.1) ∧
      LinearIndependent k (fun i : Fin n ↦ fun j : Fin n ↦ σ (i.1 + j.1)) ∧
      ∃! c : Fin n → k, iterDeriv σ n = ∑ i : Fin n, c i • iterDeriv σ i.1 := by
  have hspec := rationalOrder_spec hσ
  have hpos : 1 ≤ rationalOrder σ := (one_le_rationalOrder_iff hσ).mpr hne
  refine ⟨rationalOrder σ, ⟨hpos, hspec.1, hspec.2.1, hspec.2.2⟩, ?_⟩
  rintro m ⟨_, hli, _, ⟨c, hc, _⟩⟩
  have hsol : (⟨m, c⟩ : LinearRecurrence k).IsSolution σ := by
    intro r
    have hval := congrFun hc r
    rw [Finset.sum_apply] at hval
    simpa [iterDeriv_apply, add_comm] using hval
  have hsub := derivSubspace_eq_span_of_isSolution hsol
  unfold rationalOrder
  rw [hsub, finrank_span_eq_card hli, Fintype.card_fin]

/-- Uniqueness of the recurrence order: if `σ` is rational with `n = rationalOrder σ`, then any
solution of the same canonical recurrence agreeing with `0` on `{0, ..., n - 1}` is identically `0`.
In particular, if `m ≥ n` and `c : Fin m → k` matches `σ (m + e) = ∑ s, c s * σ (s + e)` for all
`e < m`, then `iterDeriv σ m = ∑ s, c s • iterDeriv σ s` holds on all of `ℕ`. -/
theorem iterDeriv_eq_of_prefix_match {σ : ℕ → k} (hσ : IsRationalStream σ) {m : ℕ}
    (hm : rationalOrder σ ≤ m) {c : Fin m → k}
    (hmatch : ∀ e : Fin m, σ (m + e.1) = ∑ s : Fin m, c s * σ (s.1 + e.1)) :
    iterDeriv σ m = ∑ s : Fin m, c s • iterDeriv σ s.1 := by
  have hspec := rationalOrder_spec hσ
  rcases hspec.2.2 with ⟨c₀, hc₀, _⟩
  let n := rationalOrder σ
  let E : LinearRecurrence k := ⟨n, c₀⟩
  have hσ_sol : E.IsSolution σ := by
    intro r
    have hval := congrFun hc₀ r
    rw [Finset.sum_apply] at hval
    simpa [iterDeriv_apply, add_comm] using hval
  have hshift_sol : ∀ j : ℕ, E.IsSolution (iterDeriv σ j) := by
    intro j r
    have hstep := hσ_sol (j + r)
    have hidx : j + r + n = j + (r + n) := by omega
    simp only [iterDeriv_apply, E] at hstep ⊢
    rw [← hidx, hstep]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 2
    omega
  let δ : ℕ → k := iterDeriv σ m - ∑ s : Fin m, c s • iterDeriv σ s.1
  have hδ_sol : E.IsSolution δ := by
    rw [E.is_sol_iff_mem_solSpace]
    refine Submodule.sub_mem _ ((E.is_sol_iff_mem_solSpace _).mp (hshift_sol m)) ?_
    refine Submodule.sum_mem _ fun s _ ↦ Submodule.smul_mem _ _ ?_
    exact (E.is_sol_iff_mem_solSpace _).mp (hshift_sol s.1)
  have h0_sol : E.IsSolution (0 : ℕ → k) := by
    rw [E.is_sol_iff_mem_solSpace]
    exact Submodule.zero_mem _
  have hδ0 : δ = 0 := by
    rw [E.eq_iff_eqOn_range_order δ 0 hδ_sol h0_sol]
    intro e he
    rw [Finset.mem_coe, Finset.mem_range] at he
    have hem : e < m := lt_of_lt_of_le he hm
    have hme := hmatch ⟨e, hem⟩
    simp only [δ, Pi.sub_apply, iterDeriv_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply]
    rw [hme, sub_self]
  exact sub_eq_zero.mp hδ0

/-- If `σ` is rational with `n = rationalOrder σ`, `m ≥ n`, and `r : Fin m → k` satisfies
`∑ j, r j * σ (j + e) = σ e` for all `e < m`, then `∑ j, r j • iterDeriv σ j = σ` on all of `ℕ`. -/
theorem sum_smul_iterDeriv_eq_of_prefix_match {σ : ℕ → k} (hσ : IsRationalStream σ) {m : ℕ}
    (hm : rationalOrder σ ≤ m) {r : Fin m → k}
    (hmatch : ∀ e : Fin m, ∑ j : Fin m, r j * σ (j.1 + e.1) = σ e.1) :
    ∑ j : Fin m, r j • iterDeriv σ j.1 = σ := by
  have hspec := rationalOrder_spec hσ
  rcases hspec.2.2 with ⟨c₀, hc₀, _⟩
  let n := rationalOrder σ
  let E : LinearRecurrence k := ⟨n, c₀⟩
  have hσ_sol : E.IsSolution σ := by
    intro t
    have hval := congrFun hc₀ t
    rw [Finset.sum_apply] at hval
    simpa [iterDeriv_apply, add_comm] using hval
  have hshift_sol : ∀ j : ℕ, E.IsSolution (iterDeriv σ j) := by
    intro j t
    have hstep := hσ_sol (j + t)
    have hidx : j + t + n = j + (t + n) := by omega
    simp only [iterDeriv_apply, E] at hstep ⊢
    rw [← hidx, hstep]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 2
    omega
  let δ : ℕ → k := (∑ j : Fin m, r j • iterDeriv σ j.1) - σ
  have hδ_sol : E.IsSolution δ := by
    rw [E.is_sol_iff_mem_solSpace]
    refine Submodule.sub_mem _ ?_ ((E.is_sol_iff_mem_solSpace _).mp hσ_sol)
    refine Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ ?_
    exact (E.is_sol_iff_mem_solSpace _).mp (hshift_sol j.1)
  have h0_sol : E.IsSolution (0 : ℕ → k) := by
    rw [E.is_sol_iff_mem_solSpace]
    exact Submodule.zero_mem _
  have hδ0 : δ = 0 := by
    rw [E.eq_iff_eqOn_range_order δ 0 hδ_sol h0_sol]
    intro e he
    rw [Finset.mem_coe, Finset.mem_range] at he
    have hem : e < m := lt_of_lt_of_le he hm
    have hme := hmatch ⟨e, hem⟩
    simp only [δ, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, iterDeriv_apply,
      Pi.zero_apply]
    rw [hme, sub_self]
  exact sub_eq_zero.mp hδ0

end RationalStreams

end Papers.arxiv_2407_00245
