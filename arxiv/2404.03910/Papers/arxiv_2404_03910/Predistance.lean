module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giusy Monzillo, Safet Penić, "On
   combinatorial structure and algebraic characterizations of distance-regular digraphs",
   arXiv:2404.03910, https://arxiv.org/abs/2404.03910. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_03910.SpectralInner

import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Predistance Polynomials, Hoffman Sum Identity, and Lagrange Top-Degree Formula

This module develops the existence and uniqueness of predistance polynomial sequences via
Gram--Schmidt orthogonalization and Fejér's spectral nonvanishing argument, proves the Hoffman
sum identity $\sum_{i=0}^d p_i(A) = J_X$ for loopless strongly connected normal regular
digraphs, and establishes the Lagrange product formula for the top predistance polynomial at the
principal eigenvalue, all proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2404_03910.IsPredistancePolySeq`, `Papers.arxiv_2404_03910.monicOrthoPoly`,
  `Papers.arxiv_2404_03910.existsUnique_predistancePolySeq_of_re_lt`,
  `Papers.arxiv_2404_03910.existsUnique_predistancePolySeq_digraph`: predistance polynomial
  sequences, Gram--Schmidt monic orthogonal polynomials, Fejér nonvanishing, and unconditional
  existence and uniqueness.
- `Papers.arxiv_2404_03910.sum_aeval_predistancePolySeq_eq_allOnes`: Hoffman sum identity
  $\sum_{i=0}^d p_i(A) = J_X$ for normal strongly connected regular digraphs.
- `Papers.arxiv_2404_03910.specProd`, `Papers.arxiv_2404_03910.predistancePoly_top_eval_eq`:
  spectral root-difference product $\pi_\mu$ and closed-form Lagrange formula for $p_d(\mu_0)$.

## Source correspondence

`directed-distance-regular-graphs_v41.tex`:
- `\label{oe}`, `\label{of}`: `IsPredistancePolySeq`, `IsPredistancePolySeq.unique`,
  `monicOrthoPoly`, `existsUnique_predistancePolySeq_of_re_lt`,
  `existsUnique_predistancePolySeq_digraph`.
- `\label{oi}`: `sum_aeval_predistancePolySeq_eq_allOnes`.
- `\label{qe}`: `specProd`, `predistancePoly_top_eval_re_eq`, `predistancePoly_top_eval_eq`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Function Polynomial
open scoped Matrix Polynomial

namespace Papers.arxiv_2404_03910

/-! ### Part 1: Predistance Polynomials, Gram–Schmidt & Fejér Nonvanishing -/

section PredistancePolynomials
variable {X : Type*} [Fintype X] [DecidableEq X]

/-- A sequence `p : Fin (d + 1) → ℂ[X]` is the predistance polynomial sequence of a matrix `A`
with respect to a reference eigenvalue `μ₀ ∈ ℂ` if `A` has `d + 1` distinct roots in `ℂ`, each
`p i` has degree `i`, the polynomials are pairwise orthogonal under `polyTraceInner A`, and each
`p i` is normalized by `polyTraceInner A (p i) (p i) = (p i).eval μ₀` with `(p i).eval μ₀` real
and strictly positive. -/
def IsPredistancePolySeq (A : Matrix X X ℂ) (μ₀ : ℂ) (d : ℕ) (p : Fin (d + 1) → ℂ[X]) : Prop :=
  A.charpoly.roots.toFinset.card = d + 1 ∧
  (∀ i : Fin (d + 1), (p i).degree = (i.1 : WithBot ℕ)) ∧
  (∀ i j : Fin (d + 1), i ≠ j → polyTraceInner A (p i) (p j) = 0) ∧
  (∀ i : Fin (d + 1),
    polyTraceInner A (p i) (p i) = (p i).eval μ₀ ∧
    0 < ((p i).eval μ₀).re ∧
    ((p i).eval μ₀).im = 0)

lemma isPredistancePolySeq_def (A : Matrix X X ℂ) (μ₀ : ℂ) (d : ℕ) (p : Fin (d + 1) → ℂ[X]) :
    IsPredistancePolySeq A μ₀ d p =
      (A.charpoly.roots.toFinset.card = d + 1 ∧
        (∀ i : Fin (d + 1), (p i).degree = (i.1 : WithBot ℕ)) ∧
        (∀ i j : Fin (d + 1), i ≠ j → polyTraceInner A (p i) (p j) = 0) ∧
        (∀ i : Fin (d + 1),
          polyTraceInner A (p i) (p i) = (p i).eval μ₀ ∧
          0 < ((p i).eval μ₀).re ∧
          ((p i).eval μ₀).im = 0)) := rfl

namespace IsPredistancePolySeq

/-- A predistance polynomial sequence of top index `d` requires `A` to have `d + 1` distinct roots.
-/
theorem card_roots_eq {A : Matrix X X ℂ} {μ₀ : ℂ} {d : ℕ} {p : Fin (d + 1) → ℂ[X]}
    (hp : IsPredistancePolySeq A μ₀ d p) : A.charpoly.roots.toFinset.card = d + 1 := hp.1

/-- The `i`-th predistance polynomial has exact degree `i`. -/
theorem degree_eq {A : Matrix X X ℂ} {μ₀ : ℂ} {d : ℕ} {p : Fin (d + 1) → ℂ[X]}
    (hp : IsPredistancePolySeq A μ₀ d p) (i : Fin (d + 1)) :
    (p i).degree = (i.1 : WithBot ℕ) := hp.2.1 i

/-- Every polynomial in a predistance polynomial sequence is nonzero. -/
theorem ne_zero {A : Matrix X X ℂ} {μ₀ : ℂ} {d : ℕ} {p : Fin (d + 1) → ℂ[X]}
    (hp : IsPredistancePolySeq A μ₀ d p) (i : Fin (d + 1)) : p i ≠ 0 := by
  intro h0; have hd := hp.degree_eq i; rw [h0, Polynomial.degree_zero] at hd
  exact WithBot.bot_ne_coe hd

/-- The `i`-th predistance polynomial has `natDegree` equal to `i`. -/
theorem natDegree_eq {A : Matrix X X ℂ} {μ₀ : ℂ} {d : ℕ} {p : Fin (d + 1) → ℂ[X]}
    (hp : IsPredistancePolySeq A μ₀ d p) (i : Fin (d + 1)) :
    (p i).natDegree = i.1 := Polynomial.natDegree_eq_of_degree_eq_some (hp.degree_eq i)

/-- Distinct predistance polynomials are orthogonal with respect to `polyTraceInner A`. -/
theorem ortho {A : Matrix X X ℂ} {μ₀ : ℂ} {d : ℕ} {p : Fin (d + 1) → ℂ[X]}
    (hp : IsPredistancePolySeq A μ₀ d p) {i j : Fin (d + 1)} (hij : i ≠ j) :
    polyTraceInner A (p i) (p j) = 0 := hp.2.2.1 i j hij

/-- Normalization identity `polyTraceInner A (p i) (p i) = (p i).eval μ₀`. -/
theorem norm_eq_eval {A : Matrix X X ℂ} {μ₀ : ℂ} {d : ℕ} {p : Fin (d + 1) → ℂ[X]}
    (hp : IsPredistancePolySeq A μ₀ d p) (i : Fin (d + 1)) :
    polyTraceInner A (p i) (p i) = (p i).eval μ₀ := (hp.2.2.2 i).1

/-- Each predistance polynomial takes a strictly positive real part at `μ₀`. -/
theorem eval_re_pos {A : Matrix X X ℂ} {μ₀ : ℂ} {d : ℕ} {p : Fin (d + 1) → ℂ[X]}
    (hp : IsPredistancePolySeq A μ₀ d p) (i : Fin (d + 1)) :
    0 < ((p i).eval μ₀).re := (hp.2.2.2 i).2.1

/-- Each predistance polynomial has vanishing imaginary part at `μ₀`. -/
theorem eval_im_eq_zero {A : Matrix X X ℂ} {μ₀ : ℂ} {d : ℕ} {p : Fin (d + 1) → ℂ[X]}
    (hp : IsPredistancePolySeq A μ₀ d p) (i : Fin (d + 1)) :
    ((p i).eval μ₀).im = 0 := (hp.2.2.2 i).2.2

/-- `(p i).eval μ₀` equals the coercion of its real part to `ℂ`. -/
theorem eval_eq_ofReal_re {A : Matrix X X ℂ} {μ₀ : ℂ} {d : ℕ} {p : Fin (d + 1) → ℂ[X]}
    (hp : IsPredistancePolySeq A μ₀ d p) (i : Fin (d + 1)) :
    (p i).eval μ₀ = (((p i).eval μ₀).re : ℂ) := by
  apply Complex.ext <;> simp [hp.eval_im_eq_zero i]

/-- Each predistance polynomial is nonvanishing at `μ₀`. -/
theorem eval_ne_zero {A : Matrix X X ℂ} {μ₀ : ℂ} {d : ℕ} {p : Fin (d + 1) → ℂ[X]}
    (hp : IsPredistancePolySeq A μ₀ d p) (i : Fin (d + 1)) :
    (p i).eval μ₀ ≠ 0 := fun h0 ↦ (hp.eval_re_pos i).ne' (by simp [h0])

/-- Every polynomial of degree at most `m ≤ d` is a `ℂ`-linear combination of `p 0, ..., p m`. -/
lemma eq_sum_le_of_degree_le {A : Matrix X X ℂ} {μ₀ : ℂ} {d : ℕ} {p : Fin (d + 1) → ℂ[X]}
    (hp : IsPredistancePolySeq A μ₀ d p) :
    ∀ (m : ℕ), m ≤ d → ∀ (r : ℂ[X]), r.degree ≤ (m : WithBot ℕ) →
      ∃ c : ℕ → ℂ, r = ∑ j ∈ Finset.range (m + 1),
        if hj : j < d + 1 then C (c j) * p ⟨j, hj⟩ else 0
  | 0, _, r, hr => by
    let i0 : Fin (d + 1) := ⟨0, Nat.zero_lt_succ d⟩
    set a0 : ℂ := (p i0).coeff 0
    have hp0_eq : p i0 = C a0 := Polynomial.eq_C_of_natDegree_eq_zero (hp.natDegree_eq i0)
    have hp0_ne : a0 ≠ 0 := fun h0 ↦ hp.ne_zero i0 (by rw [hp0_eq, h0, map_zero])
    have hr_eq : r = C (r.coeff 0) := Polynomial.eq_C_of_degree_le_zero (by simpa using hr)
    refine ⟨fun _ ↦ r.coeff 0 / a0, ?_⟩
    rw [Finset.range_one, Finset.sum_singleton, dite_eq_left (Nat.zero_lt_succ d)]
    change r = C (r.coeff 0 / a0) * p i0
    rw [hp0_eq, ← map_mul, div_mul_cancel₀ _ hp0_ne, ← hr_eq]
  | m + 1, hm, r, hr => by
    have hm1 : m + 1 < d + 1 := Nat.succ_lt_succ hm
    let im1 : Fin (d + 1) := ⟨m + 1, hm1⟩
    have hpm_deg : (p im1).natDegree = m + 1 := hp.natDegree_eq im1
    have hpm_lc : (p im1).coeff (m + 1) ≠ 0 := by
      rw [← hpm_deg]; exact Polynomial.leadingCoeff_ne_zero.mpr (hp.ne_zero im1)
    let α : ℂ := r.coeff (m + 1) / (p im1).coeff (m + 1)
    let r' : ℂ[X] := r - C α * p im1
    have hr'_deg : r'.degree ≤ (m : WithBot ℕ) := by
      rw [Polynomial.degree_le_iff_coeff_zero]
      intro k hk
      have hk_ge : m + 1 ≤ k := WithBot.coe_lt_coe.mp hk
      rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      rcases eq_or_lt_of_le hk_ge with rfl | hk_gt
      · simp [α, div_mul_cancel₀ _ hpm_lc]
      · have hrk := (Polynomial.degree_le_iff_coeff_zero _ _).mp hr k (WithBot.coe_lt_coe.mpr hk_gt)
        have hpk : (p im1).coeff k = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hpm_deg]; exact hk_gt)
        simp [hrk, hpk]
    obtain ⟨c₀, hc₀⟩ := eq_sum_le_of_degree_le hp m (Nat.le_of_succ_le hm) r' hr'_deg
    let c : ℕ → ℂ := fun j ↦ if j = m + 1 then α else c₀ j
    refine ⟨c, ?_⟩
    rw [Finset.sum_range_succ, dite_eq_left hm1]
    have hcm : c (m + 1) = α := by simp [c]
    rw [hcm]
    have hsum_eq : (∑ j ∈ Finset.range (m + 1),
        if hj : j < d + 1 then C (c j) * p ⟨j, hj⟩ else 0) = r' := by
      rw [hc₀]
      exact Finset.sum_congr rfl fun j hj ↦ by simp [c, (Finset.mem_range.mp hj).ne]
    rw [hsum_eq]; simp [r', im1]

/-- Each `p i` in a predistance polynomial sequence is orthogonal to all polynomials of degree
strictly less than `i`. -/
theorem ortho_of_degree_lt {A : Matrix X X ℂ} {μ₀ : ℂ} {d : ℕ} {p : Fin (d + 1) → ℂ[X]}
    (hp : IsPredistancePolySeq A μ₀ d p) (i : Fin (d + 1)) {r : ℂ[X]}
    (hr : r.degree < (i.1 : WithBot ℕ)) :
    polyTraceInner A (p i) r = 0 := by
  rcases i with ⟨i_val, hi⟩
  rcases i_val with _ | m
  · have hr0 : r = 0 := by
      ext k; exact (Polynomial.degree_lt_iff_coeff_zero _ _).mp hr k (Nat.zero_le k)
    simp [hr0]
  · have hr_le : r.degree ≤ (m : WithBot ℕ) := by
      rcases eq_or_ne r 0 with rfl | hr0
      · simp
      · rw [Polynomial.degree_eq_natDegree hr0] at hr ⊢
        exact WithBot.coe_le_coe.mpr (Nat.lt_succ_iff.mp (WithBot.coe_lt_coe.mp hr))
    obtain ⟨c, rfl⟩ := hp.eq_sum_le_of_degree_le m (by omega) r hr_le
    rw [polyTraceInner_def, map_sum, matTraceInner_sum_right]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hj_lt : j < d + 1 := lt_trans (Finset.mem_range.mp hj) hi
    rw [dite_eq_left hj_lt, ← polyTraceInner_def, polyTraceInner_C_mul_right]
    have hne : (⟨m + 1, hi⟩ : Fin (d + 1)) ≠ ⟨j, hj_lt⟩ := fun heq ↦ by
      have := Finset.mem_range.mp hj; have hval := congr_arg Fin.val heq; dsimp at hval; omega
    rw [hp.ortho hne, mul_zero]

/-- **Uniqueness of predistance polynomials**: any square complex matrix `A` admits at most one
predistance polynomial sequence with respect to `μ₀`. -/
theorem unique {A : Matrix X X ℂ} {μ₀ : ℂ} {d : ℕ} {p p' : Fin (d + 1) → ℂ[X]}
    (hp : IsPredistancePolySeq A μ₀ d p) (hp' : IsPredistancePolySeq A μ₀ d p') :
    p = p' := by
  funext i
  obtain ⟨c_all, hc_all⟩ := hp.eq_sum_le_of_degree_le i.1 (Nat.lt_succ_iff.mp i.2) (p' i)
    (by rw [hp'.degree_eq i])
  have hc_zero : ∀ j ∈ Finset.range i.1, c_all j = 0 := by
    intro j hj
    have hj_lt_i : j < i.1 := Finset.mem_range.mp hj
    have hj_lt : j < d + 1 := lt_trans hj_lt_i i.2
    let j_fin : Fin (d + 1) := ⟨j, hj_lt⟩
    have hin : polyTraceInner A (p' i) (p j_fin) = 0 :=
      hp'.ortho_of_degree_lt i (by rw [hp.degree_eq j_fin]; exact WithBot.coe_lt_coe.mpr hj_lt_i)
    rw [hc_all, polyTraceInner_def, map_sum, matTraceInner_sum_left, Finset.sum_eq_single j] at hin
    · rw [dite_eq_left hj_lt, ← polyTraceInner_def, polyTraceInner_C_mul_left, hp.norm_eq_eval]
        at hin
      exact (mul_eq_zero.mp hin).resolve_right (hp.eval_ne_zero j_fin)
    · intro k hk hkj
      have hk_lt : k < d + 1 := lt_of_lt_of_le (Finset.mem_range.mp hk) i.2
      rw [dite_eq_left hk_lt, ← polyTraceInner_def, polyTraceInner_C_mul_left]
      rw [hp.ortho (fun h ↦ hkj (congr_arg Fin.val h)), mul_zero]
    · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_lt hj_lt_i)) hnot
  have hp'_eq : p' i = C (c_all i.1) * p i := by
    rw [hc_all, Finset.sum_range_succ, dite_eq_left i.2]
    have hlow : (∑ j ∈ Finset.range i.1,
        if hj : j < d + 1 then C (c_all j) * p ⟨j, hj⟩ else 0) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by rw [hc_zero j hj]; simp
    rw [hlow, zero_add]
  set c := c_all i.1
  have hc_ne : c ≠ 0 := fun hc0 ↦ hp'.ne_zero i (by rw [hp'_eq, hc0, map_zero, zero_mul])
  have hnorm : polyTraceInner A (p' i) (p' i) = (c * star c) * (p i).eval μ₀ := by
    rw [hp'_eq, polyTraceInner_C_mul_left, polyTraceInner_C_mul_right, hp.norm_eq_eval]; ring
  have heq : (c * star c) * (p i).eval μ₀ = c * (p i).eval μ₀ := by
    rw [← hnorm, hp'.norm_eq_eval, hp'_eq, Polynomial.eval_mul, Polynomial.eval_C]
  have hcc : c * star c = c := mul_right_cancel₀ (hp.eval_ne_zero i) heq
  have hstar_one : star c = 1 := mul_left_cancel₀ hc_ne (by rw [hcc, mul_one])
  have hc_one : c = 1 := by simpa using congr_arg star hstar_one
  rw [hp'_eq, hc_one, map_one, one_mul]

end IsPredistancePolySeq

/-- Auxiliary Gram–Schmidt prefix list `[q₀, ..., q_{n-1}]` wrt `polyTraceInner A`. -/
noncomputable def monicOrthoList (A : Matrix X X ℂ) : ℕ → List ℂ[X]
  | 0 => []
  | n + 1 =>
    let prev := monicOrthoList A n
    let qn := Polynomial.X ^ n -
      (prev.map fun r ↦ C (polyTraceInner A (Polynomial.X ^ n) r / polyTraceInner A r r) * r).sum
    prev ++ [qn]

/-- Monic orthogonal polynomials constructed recursively by Gram–Schmidt orthogonalization of
`{1, X, X^2, ...}` with respect to `polyTraceInner A`. -/
noncomputable def monicOrthoPoly (A : Matrix X X ℂ) (i : ℕ) : ℂ[X] :=
  Polynomial.X ^ i -
    ((monicOrthoList A i).map fun r ↦
      C (polyTraceInner A (Polynomial.X ^ i) r / polyTraceInner A r r) * r).sum

private lemma monicOrthoList_eq_map_range (A : Matrix X X ℂ) (n : ℕ) :
    monicOrthoList A n = (List.range n).map (monicOrthoPoly A) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [monicOrthoList, List.range_succ, List.map_append, List.map_singleton]
    rw [← ih]; rfl

/-- The `0`-th monic orthogonal polynomial `monicOrthoPoly A 0` equals `1`. -/
lemma monicOrthoPoly_zero (A : Matrix X X ℂ) : monicOrthoPoly A 0 = 1 := by
  simp [monicOrthoPoly, monicOrthoList]

/-- Gram--Schmidt recurrence expansion for `monicOrthoPoly A n`. -/
lemma monicOrthoPoly_eq_sub_sum (A : Matrix X X ℂ) (n : ℕ) :
    monicOrthoPoly A n =
      Polynomial.X ^ n -
        ∑ j ∈ Finset.range n,
          C (polyTraceInner A (Polynomial.X ^ n) (monicOrthoPoly A j) /
              polyTraceInner A (monicOrthoPoly A j) (monicOrthoPoly A j)) *
            monicOrthoPoly A j := by
  rw [monicOrthoPoly, monicOrthoList_eq_map_range, List.map_map]; rfl

/-- Each `monicOrthoPoly A i` is monic of degree `i`. -/
theorem monicOrthoPoly_monic_and_degree (A : Matrix X X ℂ) (i : ℕ) :
    (monicOrthoPoly A i).Monic ∧ (monicOrthoPoly A i).degree = (i : WithBot ℕ) := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    rcases i with _ | n
    · rw [monicOrthoPoly_zero]; exact ⟨Polynomial.monic_one, by simp⟩
    · rw [monicOrthoPoly_eq_sub_sum]
      set s : ℂ[X] := ∑ j ∈ Finset.range (n + 1),
        C (polyTraceInner A (Polynomial.X ^ (n + 1)) (monicOrthoPoly A j) /
            polyTraceInner A (monicOrthoPoly A j) (monicOrthoPoly A j)) *
          monicOrthoPoly A j
      have hs_lt : s.degree < ((n + 1 : ℕ) : WithBot ℕ) := by
        refine (Polynomial.degree_sum_le _ _).trans_lt ?_
        refine (Finset.sup_lt_iff (WithBot.bot_lt_coe (n + 1))).mpr fun j hj ↦ ?_
        have hj_lt : j < n + 1 := Finset.mem_range.mp hj
        refine (Polynomial.degree_mul_le _ _).trans_lt ?_
        calc _ ≤ 0 + (j : WithBot ℕ) := add_le_add Polynomial.degree_C_le (ih j hj_lt).2.le
          _ = (j : WithBot ℕ) := zero_add _
          _ < ((n + 1 : ℕ) : WithBot ℕ) := WithBot.coe_lt_coe.mpr hj_lt
      have hXdeg : (Polynomial.X ^ (n + 1) : ℂ[X]).degree = ((n + 1 : ℕ) : WithBot ℕ) :=
        Polynomial.degree_X_pow (n + 1)
      have hs_lt' : s.degree < (Polynomial.X ^ (n + 1) : ℂ[X]).degree := by rwa [hXdeg]
      exact ⟨(Polynomial.monic_X_pow (n + 1)).sub_of_left hs_lt',
        by rw [Polynomial.degree_sub_eq_left_of_degree_lt hs_lt', hXdeg]⟩

/-- Every `monicOrthoPoly A i` is monic. -/
theorem monicOrthoPoly_monic (A : Matrix X X ℂ) (i : ℕ) : (monicOrthoPoly A i).Monic :=
  (monicOrthoPoly_monic_and_degree A i).1

/-- `monicOrthoPoly A i` has degree `i`. -/
theorem monicOrthoPoly_degree (A : Matrix X X ℂ) (i : ℕ) :
    (monicOrthoPoly A i).degree = (i : WithBot ℕ) :=
  (monicOrthoPoly_monic_and_degree A i).2

/-- `monicOrthoPoly A i` has `natDegree` equal to `i`. -/
theorem monicOrthoPoly_natDegree (A : Matrix X X ℂ) (i : ℕ) :
    (monicOrthoPoly A i).natDegree = i :=
  Polynomial.natDegree_eq_of_degree_eq_some (monicOrthoPoly_degree A i)

/-- Every `monicOrthoPoly A i` is nonzero. -/
theorem monicOrthoPoly_ne_zero (A : Matrix X X ℂ) (i : ℕ) :
    monicOrthoPoly A i ≠ 0 := (monicOrthoPoly_monic A i).ne_zero

private lemma eq_sum_monicOrthoPoly_of_degree_le (A : Matrix X X ℂ) :
    ∀ (m : ℕ) (r : ℂ[X]), r.degree ≤ (m : WithBot ℕ) →
      ∃ c : ℕ → ℂ, r = ∑ j ∈ Finset.range (m + 1), C (c j) * monicOrthoPoly A j
  | 0, r, hr => by
    have hr_eq : r = C (r.coeff 0) := Polynomial.eq_C_of_degree_le_zero (by simpa using hr)
    exact ⟨fun _ ↦ r.coeff 0, by simp [monicOrthoPoly_zero, ← hr_eq]⟩
  | m + 1, r, hr => by
    let α : ℂ := r.coeff (m + 1)
    let r' : ℂ[X] := r - C α * monicOrthoPoly A (m + 1)
    have hr'_deg : r'.degree ≤ (m : WithBot ℕ) := by
      rw [Polynomial.degree_le_iff_coeff_zero]
      intro k hk
      have hk_ge : m + 1 ≤ k := WithBot.coe_lt_coe.mp hk
      rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      rcases eq_or_lt_of_le hk_ge with rfl | hk_gt
      · have hlc : (monicOrthoPoly A (m + 1)).coeff (m + 1) = 1 := by
          simpa [monicOrthoPoly_natDegree] using (monicOrthoPoly_monic A (m + 1)).coeff_natDegree
        simp [α, hlc]
      · have hrk := (Polynomial.degree_le_iff_coeff_zero _ _).mp hr k (WithBot.coe_lt_coe.mpr hk_gt)
        have hqk : (monicOrthoPoly A (m + 1)).coeff k = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [monicOrthoPoly_natDegree]; exact hk_gt)
        simp [hrk, hqk]
    obtain ⟨c₀, hc₀⟩ := eq_sum_monicOrthoPoly_of_degree_le A m r' hr'_deg
    let c : ℕ → ℂ := fun j ↦ if j = m + 1 then α else c₀ j
    refine ⟨c, ?_⟩
    rw [Finset.sum_range_succ]
    have hcm : c (m + 1) = α := by simp [c]
    rw [hcm]
    have hsum : (∑ j ∈ Finset.range (m + 1), C (c j) * monicOrthoPoly A j) = r' := by
      rw [hc₀]
      exact Finset.sum_congr rfl fun j hj ↦ by simp [c, (Finset.mem_range.mp hj).ne]
    rw [hsum]; simp [r']

/-- Pairwise orthogonality of `monicOrthoPoly A` for indices below `#A.charpoly.roots.toFinset`. -/
theorem monicOrthoPoly_ortho [Nonempty X] (A : Matrix X X ℂ) [IsStarNormal A] {i j : ℕ}
    (hi : i < A.charpoly.roots.toFinset.card) (hj : j < i) :
    polyTraceInner A (monicOrthoPoly A i) (monicOrthoPoly A j) = 0 := by
  induction i using Nat.strongRecOn generalizing j with
  | ind i ih =>
    rcases i with _ | n
    · exact absurd hj (Nat.not_lt_zero j)
    · rw [monicOrthoPoly_eq_sub_sum, polyTraceInner_sub_left]
      have hsum : polyTraceInner A
          (∑ k ∈ Finset.range (n + 1),
            C (polyTraceInner A (Polynomial.X ^ (n + 1)) (monicOrthoPoly A k) /
                polyTraceInner A (monicOrthoPoly A k) (monicOrthoPoly A k)) *
              monicOrthoPoly A k)
          (monicOrthoPoly A j) =
          polyTraceInner A (Polynomial.X ^ (n + 1)) (monicOrthoPoly A j) := by
        rw [polyTraceInner_def, map_sum, matTraceInner_sum_left, Finset.sum_eq_single j]
        · rw [← polyTraceInner_def, polyTraceInner_C_mul_left]
          have hpos : 0 < (polyTraceInner A (monicOrthoPoly A j) (monicOrthoPoly A j)).re :=
            polyTraceInner_self_re_pos A
              (by rw [monicOrthoPoly_natDegree]; exact lt_trans hj hi)
              (monicOrthoPoly_ne_zero A j)
          exact div_mul_cancel₀ _ (fun h0 ↦ hpos.ne' (by simp [h0]))
        · intro k hk hkj
          rw [← polyTraceInner_def, polyTraceInner_C_mul_left]
          have hk_lt : k < n + 1 := Finset.mem_range.mp hk
          rcases lt_or_gt_of_ne hkj with hkl | hjl
          · have h0 := ih j hj (lt_trans hj hi) hkl
            have h0' : polyTraceInner A (monicOrthoPoly A k) (monicOrthoPoly A j) = 0 := by
              rw [← star_polyTraceInner, h0, star_zero]
            rw [h0', mul_zero]
          · rw [ih k hk_lt (lt_trans hk_lt hi) hjl, mul_zero]
        · intro hnot; exact absurd (Finset.mem_range.mpr hj) hnot
      rw [hsum, sub_self]

/-- Each `monicOrthoPoly A i` (`i < #A.charpoly.roots.toFinset`) is orthogonal to all polynomials
of degree strictly less than `i`. -/
theorem monicOrthoPoly_ortho_of_natDegree_lt [Nonempty X] (A : Matrix X X ℂ) [IsStarNormal A]
    {i : ℕ} (hi : i < A.charpoly.roots.toFinset.card) {r : ℂ[X]} (hr : r.natDegree < i) :
    polyTraceInner A (monicOrthoPoly A i) r = 0 := by
  rcases i with _ | m
  · exact absurd hr (Nat.not_lt_zero _)
  · have hr_deg : r.degree ≤ (m : WithBot ℕ) := by
      rcases eq_or_ne r 0 with rfl | hr0
      · simp
      · rw [Polynomial.degree_eq_natDegree hr0]
        exact WithBot.coe_le_coe.mpr (Nat.lt_succ_iff.mp hr)
    obtain ⟨c, rfl⟩ := eq_sum_monicOrthoPoly_of_degree_le A m r hr_deg
    rw [polyTraceInner_def, map_sum, matTraceInner_sum_right]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [← polyTraceInner_def, polyTraceInner_C_mul_right,
      monicOrthoPoly_ortho A hi (Finset.mem_range.mp hj), mul_zero]

/-- **Fejér's spectral nonvanishing lemma**: if `μ₀` is an eigenvalue of a normal matrix `A`
whose real part strictly exceeds the real part of every other eigenvalue of `A`, then
`(monicOrthoPoly A i).eval μ₀ ≠ 0` for all `i < #A.charpoly.roots.toFinset`. -/
theorem monicOrthoPoly_eval_ne_zero_of_re_lt [Nonempty X] (A : Matrix X X ℂ) [IsStarNormal A]
    {μ₀ : ℂ} (hμ₀ : μ₀ ∈ A.charpoly.roots.toFinset)
    (hre : ∀ μ ∈ A.charpoly.roots.toFinset, μ ≠ μ₀ → μ.re < μ₀.re)
    {i : ℕ} (hi : i < A.charpoly.roots.toFinset.card) :
    (monicOrthoPoly A i).eval μ₀ ≠ 0 := by
  rcases i with _ | m
  · rw [monicOrthoPoly_zero, Polynomial.eval_one]; exact one_ne_zero
  · intro heval0
    obtain ⟨r, hr_eq⟩ := Polynomial.dvd_iff_isRoot.mpr heval0
    have hr_ne : r ≠ 0 := fun hr0 ↦
      monicOrthoPoly_ne_zero A (m + 1) (by rw [hr_eq, hr0, mul_zero])
    have hr_deg : r.natDegree = m := by
      have hdeg := congr_arg Polynomial.natDegree hr_eq
      rw [monicOrthoPoly_natDegree,
        Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero μ₀) hr_ne,
        Polynomial.natDegree_X_sub_C] at hdeg
      omega
    have hortho : polyTraceInner A (monicOrthoPoly A (m + 1)) r = 0 :=
      monicOrthoPoly_ortho_of_natDegree_lt A hi (by omega)
    have hre0 : (polyTraceInner A (monicOrthoPoly A (m + 1)) r).re = 0 := by
      rw [hortho, Complex.zero_re]
    rw [polyTraceInner_eq_sum_spectrum] at hre0
    have hterm : ∀ μ : ℂ,
        ((A.charpoly.rootMultiplicity μ : ℂ) *
          (monicOrthoPoly A (m + 1)).eval μ * star (r.eval μ)).re =
          (A.charpoly.rootMultiplicity μ : ℝ) * (μ.re - μ₀.re) * ‖r.eval μ‖ ^ 2 := fun μ ↦ by
      rw [hr_eq, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      have hrr : r.eval μ * star (r.eval μ) = ((‖r.eval μ‖ ^ 2 : ℝ) : ℂ) := by
        simpa [Complex.normSq_eq_norm_sq] using Complex.mul_conj (r.eval μ)
      have hcalc : (A.charpoly.rootMultiplicity μ : ℂ) * ((μ - μ₀) * r.eval μ) * star (r.eval μ) =
          (((A.charpoly.rootMultiplicity μ : ℝ) : ℂ) * (μ - μ₀)) *
            ((‖r.eval μ‖ ^ 2 : ℝ) : ℂ) := by
        rw [← hrr]; push_cast; ring
      rw [hcalc]
      simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.sub_re, Complex.sub_im]
      ring
    have hre_inv : (((Fintype.card X : ℂ)⁻¹) *
        ∑ μ ∈ A.charpoly.roots.toFinset, (A.charpoly.rootMultiplicity μ : ℂ) *
          (monicOrthoPoly A (m + 1)).eval μ * star (r.eval μ)).re =
        (Fintype.card X : ℝ)⁻¹ *
          ∑ μ ∈ A.charpoly.roots.toFinset.erase μ₀,
            (A.charpoly.rootMultiplicity μ : ℝ) * (μ.re - μ₀.re) * ‖r.eval μ‖ ^ 2 := by
      have hcast : ((Fintype.card X : ℂ)⁻¹) = (((Fintype.card X : ℝ)⁻¹ : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hcast, Complex.re_ofReal_mul, Complex.re_sum]
      congr 1; simp_rw [hterm]
      rw [← Finset.add_sum_erase _ _ hμ₀]; simp
    rw [hre_inv] at hre0
    have hcard_pos : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
    have hsum0 : ∑ μ ∈ A.charpoly.roots.toFinset.erase μ₀,
        (A.charpoly.rootMultiplicity μ : ℝ) * (μ.re - μ₀.re) * ‖r.eval μ‖ ^ 2 = 0 :=
      (mul_eq_zero.mp hre0).resolve_left (inv_ne_zero hcard_pos.ne')
    have hsum_neg : ∑ μ ∈ A.charpoly.roots.toFinset.erase μ₀,
        (A.charpoly.rootMultiplicity μ : ℝ) * (μ₀.re - μ.re) * ‖r.eval μ‖ ^ 2 = 0 := by
      have hneg : -(∑ μ ∈ A.charpoly.roots.toFinset.erase μ₀,
          (A.charpoly.rootMultiplicity μ : ℝ) * (μ.re - μ₀.re) * ‖r.eval μ‖ ^ 2) =
          ∑ μ ∈ A.charpoly.roots.toFinset.erase μ₀,
            (A.charpoly.rootMultiplicity μ : ℝ) * (μ₀.re - μ.re) * ‖r.eval μ‖ ^ 2 := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun μ _ ↦ by ring
      linarith
    have hr_vanish : ∀ μ ∈ A.charpoly.roots.toFinset.erase μ₀, r.eval μ = 0 := by
      intro μ hμ
      have hμ_mem := Finset.mem_of_mem_erase hμ
      have hμ_ne := (Finset.mem_erase.mp hμ).1
      have hm_pos : (0 : ℝ) < A.charpoly.rootMultiplicity μ := by
        exact_mod_cast (Polynomial.rootMultiplicity_pos A.charpoly_monic.ne_zero).mpr
          ((Polynomial.mem_roots A.charpoly_monic.ne_zero).mp (Multiset.mem_toFinset.mp hμ_mem))
      have hdiff_pos : 0 < μ₀.re - μ.re := sub_pos.mpr (hre μ hμ_mem hμ_ne)
      have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun ν hν ↦ by
        have h1 : (0 : ℝ) ≤ A.charpoly.rootMultiplicity ν := Nat.cast_nonneg _
        have h2 : 0 ≤ μ₀.re - ν.re :=
          (sub_pos.mpr (hre ν (Finset.mem_of_mem_erase hν) (Finset.mem_erase.mp hν).1)).le
        positivity).mp hsum_neg μ hμ
      have hsq0 : ‖r.eval μ‖ ^ 2 = 0 :=
        (mul_eq_zero.mp hterm0).resolve_left (mul_pos hm_pos hdiff_pos).ne'
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    have hr_deg_lt : r.degree < #(A.charpoly.roots.toFinset.erase μ₀) := by
      rw [Finset.card_erase_of_mem hμ₀, Polynomial.degree_eq_natDegree hr_ne, hr_deg, Nat.cast_lt]
      omega
    exact hr_ne (Polynomial.eq_zero_of_degree_lt_of_eval_finset_eq_zero _ hr_deg_lt hr_vanish)

/-- **Existence and uniqueness of predistance polynomials**: for any normal matrix `A` on a
nonempty finite set `X` with `d + 1` distinct eigenvalues and an eigenvalue `μ₀` whose real part
strictly dominates the real part of all other eigenvalues, there exists a unique predistance
polynomial sequence `IsPredistancePolySeq A μ₀ d p`. -/
theorem existsUnique_predistancePolySeq_of_re_lt [Nonempty X] (A : Matrix X X ℂ) [IsStarNormal A]
    {μ₀ : ℂ} {d : ℕ} (hd : A.charpoly.roots.toFinset.card = d + 1)
    (hμ₀ : μ₀ ∈ A.charpoly.roots.toFinset)
    (hre : ∀ μ ∈ A.charpoly.roots.toFinset, μ ≠ μ₀ → μ.re < μ₀.re) :
    ∃! p : Fin (d + 1) → ℂ[X], IsPredistancePolySeq A μ₀ d p := by
  let q : Fin (d + 1) → ℂ[X] := fun i ↦ monicOrthoPoly A i.1
  let c : Fin (d + 1) → ℂ := fun i ↦ star ((q i).eval μ₀) / polyTraceInner A (q i) (q i)
  let p : Fin (d + 1) → ℂ[X] := fun i ↦ C (c i) * q i
  have hq_pos : ∀ i : Fin (d + 1), 0 < (polyTraceInner A (q i) (q i)).re := fun i ↦
    polyTraceInner_self_re_pos A (by rw [monicOrthoPoly_natDegree, hd]; exact i.2)
      (monicOrthoPoly_ne_zero A i.1)
  have hq_inner_ne : ∀ i : Fin (d + 1), polyTraceInner A (q i) (q i) ≠ 0 :=
    fun i h0 ↦ (hq_pos i).ne' (by simp [h0])
  have hq_eval_ne : ∀ i : Fin (d + 1), (q i).eval μ₀ ≠ 0 := fun i ↦
    monicOrthoPoly_eval_ne_zero_of_re_lt A hμ₀ hre (by rw [hd]; exact i.2)
  have hc_ne : ∀ i : Fin (d + 1), c i ≠ 0 := fun i ↦
    div_ne_zero (star_ne_zero.mpr (hq_eval_ne i)) (hq_inner_ne i)
  have hp : IsPredistancePolySeq A μ₀ d p := by
    refine ⟨hd, fun i ↦ ?_, fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · rw [Polynomial.degree_C_mul (hc_ne i), monicOrthoPoly_degree]
    · simp only [p, polyTraceInner_C_mul_left, polyTraceInner_C_mul_right]
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hij_lt | hji_lt
      · have h0 := monicOrthoPoly_ortho A (by rw [hd]; exact j.2) hij_lt
        have h0' : polyTraceInner A (q i) (q j) = 0 := by
          rw [← star_polyTraceInner, h0, star_zero]
        simp [h0']
      · have h0 : polyTraceInner A (q i) (q j) = 0 :=
          monicOrthoPoly_ortho A (by rw [hd]; exact i.2) hji_lt
        simp [h0]
    · have hinner_real : star (polyTraceInner A (q i) (q i)) = polyTraceInner A (q i) (q i) :=
        star_polyTraceInner A (q i) (q i)
      have heval_p : (p i).eval μ₀ =
          (((‖(q i).eval μ₀‖ ^ 2 / (polyTraceInner A (q i) (q i)).re : ℝ)) : ℂ) := by
        simp only [p, c, Polynomial.eval_mul, Polynomial.eval_C]
        rw [div_mul_eq_mul_div, Complex.star_def, mul_comm, Complex.mul_conj,
          Complex.normSq_eq_norm_sq, polyTraceInner_self_eq_ofReal_re A (q i)]
        push_cast; rfl
      have hstar_c : star (c i) = (q i).eval μ₀ / polyTraceInner A (q i) (q i) := by
        change star (star ((q i).eval μ₀) / polyTraceInner A (q i) (q i)) =
          (q i).eval μ₀ / polyTraceInner A (q i) (q i)
        rw [star_div₀, star_star, hinner_real]
      have hnorm_p : polyTraceInner A (p i) (p i) = (p i).eval μ₀ := by
        simp only [p, polyTraceInner_C_mul_left, polyTraceInner_C_mul_right,
          Polynomial.eval_mul, Polynomial.eval_C]
        rw [hstar_c]; dsimp [c]
        field_simp [hq_inner_ne i]
      refine ⟨hnorm_p, ?_, ?_⟩
      · rw [heval_p, Complex.ofReal_re]
        exact div_pos (sq_pos_of_pos (norm_pos_iff.mpr (hq_eval_ne i))) (hq_pos i)
      · rw [heval_p, Complex.ofReal_im]
  exact ⟨p, hp, fun p' hp' ↦ (hp.unique hp').symm⟩

end PredistancePolynomials

/-! ### Part 2: Regular Strongly Connected Normal Digraphs & Hoffman Sum Identity -/

section DigraphConstEigenvector
variable {X : Type*} [Fintype X]

/-- If `v : X → ℂ` satisfies `G.adjMatrix ℂ *ᵥ v = (k : ℂ) • v` for a strongly connected
`k`-regular digraph `G`, then `v` is constant on `X`. -/
theorem const_of_adjMatrix_mulVec_eq_deg [Nonempty X] {G : Digraph X}
    (hconn : G.IsStronglyConnected) {k : ℕ} (hreg : G.IsRegularOfDegree k)
    {v : X → ℂ} (hv : G.adjMatrix ℂ *ᵥ v = (k : ℂ) • v) (x y : X) :
    v x = v y := by
  classical
  have hreal_const : ∀ f : X → ℝ,
      (∀ u : X, ∑ w : X, G.adjMatrix ℝ u w * f w = (k : ℝ) * f u) → ∀ a b : X, f a = f b := by
    intro f hf a b
    obtain ⟨x₀, _, hx₀_max⟩ := Finset.exists_max_image univ f univ_nonempty
    have hstep : ∀ u w : X, f u = f x₀ → G.Adj u w → f w = f x₀ := by
      intro u w hfu hadj
      by_contra hfw_ne
      have hfw_lt : f w < f x₀ := lt_of_le_of_ne (hx₀_max w (mem_univ w)) hfw_ne
      have hsum_lt : ∑ z : X, G.adjMatrix ℝ u z * f z < ∑ z : X, G.adjMatrix ℝ u z * f x₀ := by
        refine Finset.sum_lt_sum (fun z _ ↦ ?_) ⟨w, mem_univ w, ?_⟩
        · have hnonneg : 0 ≤ G.adjMatrix ℝ u z := by
            rw [Digraph.adjMatrix_apply]; split_ifs <;> positivity
          exact mul_le_mul_of_nonneg_left (hx₀_max z (mem_univ z)) hnonneg
        · rw [Digraph.adjMatrix_apply_of_adj hadj, one_mul, one_mul]; exact hfw_lt
      rw [hf u, ← Finset.sum_mul, hreg.sum_adjMatrix_row ℝ u, hfu] at hsum_lt
      exact lt_irrefl _ hsum_lt
    have hreach : ∀ z : X, Relation.ReflTransGen G.Adj x₀ z → f z = f x₀ := fun z hz ↦ by
      induction hz with
      | refl => rfl
      | tail _ h_adj ih => exact hstep _ _ ih h_adj
    rw [hreach a (hconn x₀ a), hreach b (hconn x₀ b)]
  have hre_eq : ∀ u : X, ∑ w : X, G.adjMatrix ℝ u w * (v w).re = (k : ℝ) * (v u).re := fun u ↦ by
    have hu := congr_arg Complex.re (congr_fun hv u)
    have hku : (((k : ℂ) • v) u).re = (k : ℝ) * (v u).re := by
      change ((k : ℂ) * v u).re = (k : ℝ) * (v u).re
      have hcast : (k : ℂ) = ((k : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, Complex.re_ofReal_mul]
    rw [← hku, ← hu]; simp only [Matrix.mulVec, dotProduct, Complex.re_sum]
    exact Finset.sum_congr rfl fun w _ ↦ by
      rw [← G.ofReal_adjMatrix_apply u w, Complex.re_ofReal_mul]
  have him_eq : ∀ u : X, ∑ w : X, G.adjMatrix ℝ u w * (v w).im = (k : ℝ) * (v u).im := fun u ↦ by
    have hu := congr_arg Complex.im (congr_fun hv u)
    have hku : (((k : ℂ) • v) u).im = (k : ℝ) * (v u).im := by
      change ((k : ℂ) * v u).im = (k : ℝ) * (v u).im
      have hcast : (k : ℂ) = ((k : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, Complex.im_ofReal_mul]
    rw [← hku, ← hu]; simp only [Matrix.mulVec, dotProduct, Complex.im_sum]
    exact Finset.sum_congr rfl fun w _ ↦ by
      rw [← G.ofReal_adjMatrix_apply u w, Complex.im_ofReal_mul]
  exact Complex.ext (hreal_const _ hre_eq x y) (hreal_const _ him_eq x y)

end DigraphConstEigenvector

section DigraphPredistance
variable {X : Type*} [Fintype X] [DecidableEq X]

private lemma exists_eigenvector_of_mem_roots_charpoly {A : Matrix X X ℂ} {μ : ℂ}
    (hμ : μ ∈ A.charpoly.roots.toFinset) :
    ∃ v : X → ℂ, v ≠ 0 ∧ A *ᵥ v = μ • v := by
  have hroot : A.charpoly.eval μ = 0 :=
    (Polynomial.mem_roots A.charpoly_monic.ne_zero).mp (Multiset.mem_toFinset.mp hμ)
  rw [Matrix.eval_charpoly] at hroot
  have hdet0 : (A - Matrix.scalar X μ).det = 0 := by
    have hneg : A - Matrix.scalar X μ = -(Matrix.scalar X μ - A) := by abel
    rw [hneg, Matrix.det_neg, hroot, mul_zero]
  obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  refine ⟨v, hv_ne, ?_⟩
  rw [Matrix.sub_mulVec, sub_eq_zero] at hv0; ext x; simpa using congr_fun hv0 x

/-- Every eigenvalue `μ` of a `k`-regular digraph `G` satisfies `‖μ‖ ≤ k`. -/
theorem norm_le_deg_of_mem_roots_adjMatrix {G : Digraph X} {k : ℕ} (hreg : G.IsRegularOfDegree k)
    {μ : ℂ} (hμ : μ ∈ (G.adjMatrix ℂ).charpoly.roots.toFinset) :
    ‖μ‖ ≤ (k : ℝ) := by
  classical
  obtain ⟨v, hv_ne, hv_eq⟩ := exists_eigenvector_of_mem_roots_charpoly hμ
  have _ : Nonempty X := by
    by_contra hempty; rw [not_nonempty_iff] at hempty; exact hv_ne (Subsingleton.elim _ _)
  obtain ⟨x₀, _, hx₀_max⟩ := Finset.exists_max_image univ (fun x ↦ ‖v x‖) univ_nonempty
  have hx₀_pos : 0 < ‖v x₀‖ := by
    obtain ⟨y, hy⟩ := Function.ne_iff.mp hv_ne
    exact lt_of_lt_of_le (norm_pos_iff.mpr hy) (hx₀_max y (mem_univ y))
  have hrow := congr_arg (‖·‖) (congr_fun hv_eq x₀)
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, norm_mul] at hrow
  have hbound : ‖μ‖ * ‖v x₀‖ ≤ (k : ℝ) * ‖v x₀‖ := by
    rw [← hrow]
    calc ‖∑ y : X, G.adjMatrix ℂ x₀ y * v y‖
        ≤ ∑ y : X, ‖G.adjMatrix ℂ x₀ y * v y‖ := norm_sum_le _ _
      _ = ∑ y : X, G.adjMatrix ℝ x₀ y * ‖v y‖ :=
          Finset.sum_congr rfl fun y _ ↦ by
            rw [norm_mul, ← G.ofReal_adjMatrix_apply x₀ y, Complex.norm_of_nonneg]
            rw [Digraph.adjMatrix_apply]; split_ifs <;> positivity
      _ ≤ ∑ y : X, G.adjMatrix ℝ x₀ y * ‖v x₀‖ :=
          Finset.sum_le_sum fun y _ ↦ by
            have hnonneg : 0 ≤ G.adjMatrix ℝ x₀ y := by
              rw [Digraph.adjMatrix_apply]; split_ifs <;> positivity
            exact mul_le_mul_of_nonneg_left (hx₀_max y (mem_univ y)) hnonneg
      _ = (k : ℝ) * ‖v x₀‖ := by rw [← Finset.sum_mul, hreg.sum_adjMatrix_row ℝ x₀]
  exact le_of_mul_le_mul_right hbound hx₀_pos

/-- For any `k`-regular digraph `G` on a nonempty finite vertex set `X`, `(k : ℂ)` is a root of
`(G.adjMatrix ℂ).charpoly`. -/
theorem deg_mem_roots_adjMatrix [Nonempty X] {G : Digraph X} {k : ℕ}
    (hreg : G.IsRegularOfDegree k) :
    (k : ℂ) ∈ (G.adjMatrix ℂ).charpoly.roots.toFinset := by
  have hones_ne : (const X (1 : ℂ)) ≠ 0 := fun h ↦
    one_ne_zero (congr_fun h (Classical.arbitrary X))
  have hmul : G.adjMatrix ℂ *ᵥ const X (1 : ℂ) = (k : ℂ) • const X (1 : ℂ) := by
    rw [hreg.adjMatrix_mulVec_const, mul_one]; ext x; simp
  have hsub : (Matrix.scalar X (k : ℂ) - G.adjMatrix ℂ) *ᵥ const X (1 : ℂ) = 0 := by
    rw [Matrix.sub_mulVec, hmul]; ext x; simp
  have hdet0 : (Matrix.scalar X (k : ℂ) - G.adjMatrix ℂ).det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mp ⟨const X (1 : ℂ), hones_ne, hsub⟩
  rw [Multiset.mem_toFinset, Polynomial.mem_roots (G.adjMatrix ℂ).charpoly_monic.ne_zero,
    Polynomial.IsRoot.def, Matrix.eval_charpoly]
  exact hdet0

/-- For a strongly connected `k`-regular digraph `G` on a nonempty finite set `X` with normal
adjacency matrix, the spectral projection `eigenProj (G.adjMatrix ℂ) k` equals
`|X|⁻¹ • AssociationScheme.allOnes X ℂ`. -/
theorem eigenProj_deg_eq_inv_card_smul_allOnes [Nonempty X] {G : Digraph X}
    (hconn : G.IsStronglyConnected) {k : ℕ} (hreg : G.IsRegularOfDegree k)
    [IsStarNormal (G.adjMatrix ℂ)] :
    eigenProj (G.adjMatrix ℂ) (k : ℂ) =
      ((Fintype.card X : ℂ)⁻¹) • AssociationScheme.allOnes X ℂ := by
  let A := G.adjMatrix ℂ
  have hk_mem : (k : ℂ) ∈ A.charpoly.roots.toFinset := deg_mem_roots_adjMatrix hreg
  have hA_mul_E : A * eigenProj A (k : ℂ) = (k : ℂ) • eigenProj A (k : ℂ) := by
    have hsum : aeval A (Polynomial.X : ℂ[X]) * eigenProj A (k : ℂ) =
        (∑ μ ∈ A.charpoly.roots.toFinset,
          (Polynomial.X : ℂ[X]).eval μ • eigenProj A μ) * eigenProj A (k : ℂ) := by
      rw [← aeval_eq_sum_eigenProj A Polynomial.X]
    rw [aeval_X] at hsum
    rw [hsum, Finset.sum_mul, Finset.sum_eq_single (k : ℂ)]
    · rw [Polynomial.eval_X, Matrix.smul_mul, eigenProj_mul_self]
    · intro μ _ hμk; rw [Matrix.smul_mul, eigenProj_mul_of_ne A hμk, smul_zero]
    · intro hnot; exact absurd hk_mem hnot
  have hcol_const : ∀ x y z : X, eigenProj A (k : ℂ) x z = eigenProj A (k : ℂ) y z := by
    intro x y z
    let v : X → ℂ := fun u ↦ eigenProj A (k : ℂ) u z
    have hv : A *ᵥ v = (k : ℂ) • v := by
      ext u; simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, v] using
        congr_fun (congr_fun hA_mul_E u) z
    exact const_of_adjMatrix_mulVec_eq_deg hconn hreg hv x y
  have hrow_const : ∀ x y z : X, eigenProj A (k : ℂ) x y = eigenProj A (k : ℂ) x z := by
    intro x y z
    have hherm := eigenProj_conjTranspose A (k : ℂ)
    have h1 := congr_fun (congr_fun hherm x) y
    have h2 := congr_fun (congr_fun hherm x) z
    simp only [Matrix.conjTranspose_apply] at h1 h2
    rw [← h1, ← h2, hcol_const y z x]
  let x₀ : X := Classical.arbitrary X
  let α : ℂ := eigenProj A (k : ℂ) x₀ x₀
  have hE_eq : eigenProj A (k : ℂ) = α • AssociationScheme.allOnes X ℂ := by
    ext x y
    rw [Matrix.smul_apply, AssociationScheme.allOnes_apply, smul_eq_mul, mul_one]
    exact (hrow_const x y x₀).trans (hcol_const x x₀ x₀)
  have hJJ : AssociationScheme.allOnes X ℂ * AssociationScheme.allOnes X ℂ =
      (Fintype.card X : ℂ) • AssociationScheme.allOnes X ℂ := by ext x y; simp [Matrix.mul_apply]
  have hidem : (α • AssociationScheme.allOnes X ℂ) * (α • AssociationScheme.allOnes X ℂ) =
      α • AssociationScheme.allOnes X ℂ := by rw [← hE_eq, eigenProj_mul_self]
  rw [Matrix.smul_mul, Matrix.mul_smul, hJJ, smul_smul, smul_smul] at hidem
  have hα_ne : α ≠ 0 := fun h0 ↦
    (eigenProj_ne_zero_iff A).mpr hk_mem (by rw [hE_eq, h0, zero_smul])
  have hJ_ne : AssociationScheme.allOnes X ℂ ≠ 0 := fun h0 ↦ by
    have h00 := congr_fun (congr_fun h0 x₀) x₀
    simp only [AssociationScheme.allOnes_apply, Matrix.zero_apply] at h00
    exact one_ne_zero h00
  have hcoeff : α * α * (Fintype.card X : ℂ) = α := by
    have hsub : (α * α * (Fintype.card X : ℂ) - α) • AssociationScheme.allOnes X ℂ = 0 := by
      rw [sub_smul, hidem, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hJ_ne)
  have hα_val : α = (Fintype.card X : ℂ)⁻¹ :=
    eq_inv_of_mul_eq_one_left
      (mul_left_cancel₀ hα_ne (by rw [← mul_assoc, hcoeff, mul_one]))
  rw [hE_eq, hα_val]

/-- For a strongly connected `k`-regular digraph `G` on a nonempty finite set `X` with normal
adjacency matrix, the algebraic multiplicity of `(k : ℂ)` in `(G.adjMatrix ℂ).charpoly` is `1`. -/
theorem rootMultiplicity_deg_adjMatrix_eq_one [Nonempty X] {G : Digraph X}
    (hconn : G.IsStronglyConnected) {k : ℕ} (hreg : G.IsRegularOfDegree k)
    [IsStarNormal (G.adjMatrix ℂ)] :
    (G.adjMatrix ℂ).charpoly.rootMultiplicity (k : ℂ) = 1 := by
  have hcard_ne : (Fintype.card X : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have htr := trace_eigenProj (G.adjMatrix ℂ) (k : ℂ)
  rw [eigenProj_deg_eq_inv_card_smul_allOnes hconn hreg, Matrix.trace_smul, smul_eq_mul] at htr
  have htr_J : (AssociationScheme.allOnes X ℂ).trace = (Fintype.card X : ℂ) := by
    simp [Matrix.trace]
  rw [htr_J, inv_mul_cancel₀ hcard_ne, eq_comm] at htr
  exact Nat.cast_eq_one.mp htr

/-- For a `k`-regular digraph `G`, every eigenvalue `μ ≠ k` has real part strictly less than `k`. -/
theorem re_lt_deg_of_mem_roots_adjMatrix_of_ne {G : Digraph X} {k : ℕ}
    (hreg : G.IsRegularOfDegree k)
    {μ : ℂ} (hμ : μ ∈ (G.adjMatrix ℂ).charpoly.roots.toFinset) (hne : μ ≠ (k : ℂ)) :
    μ.re < (k : ℝ) := by
  have hnorm : ‖μ‖ ≤ (k : ℝ) := norm_le_deg_of_mem_roots_adjMatrix hreg hμ
  have hre_le : μ.re ≤ (k : ℝ) := (Complex.re_le_norm μ).trans hnorm
  refine lt_of_le_of_ne hre_le fun hre_eq ↦ hne ?_
  have him0 : μ.im = 0 := by
    have hsq : μ.re ^ 2 + μ.im ^ 2 ≤ (k : ℝ) ^ 2 := by
      have h1 : Complex.normSq μ ≤ (k : ℝ) ^ 2 := by
        rw [Complex.normSq_eq_norm_sq]
        exact pow_le_pow_left₀ (norm_nonneg μ) hnorm 2
      rwa [Complex.normSq_apply, ← sq, ← sq] at h1
    rw [hre_eq] at hsq
    exact sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg μ.im))
  apply Complex.ext <;> simp [hre_eq, him0]

/-- **Existence and uniqueness of predistance polynomials for normal regular digraphs**: for any
`k`-regular digraph `G` on a nonempty finite set `X` whose complex adjacency matrix is normal with
`d + 1` distinct eigenvalues, there exists a unique predistance polynomial sequence
`IsPredistancePolySeq (G.adjMatrix ℂ) (k : ℂ) d p`. -/
theorem existsUnique_predistancePolySeq_digraph [Nonempty X] {G : Digraph X} {k d : ℕ}
    (hreg : G.IsRegularOfDegree k) [IsStarNormal (G.adjMatrix ℂ)]
    (hd : (G.adjMatrix ℂ).charpoly.roots.toFinset.card = d + 1) :
    ∃! p : Fin (d + 1) → ℂ[X], IsPredistancePolySeq (G.adjMatrix ℂ) (k : ℂ) d p :=
  existsUnique_predistancePolySeq_of_re_lt (G.adjMatrix ℂ) hd
    (deg_mem_roots_adjMatrix hreg) fun _ hμ hne ↦
      by simpa using re_lt_deg_of_mem_roots_adjMatrix_of_ne hreg hμ hne

/-- **Hoffman sum identity for predistance polynomials**: for any strongly connected `k`-regular
digraph `G` on a nonempty finite set `X` with normal adjacency matrix `A` and predistance
polynomial sequence `p`, `∑ i : Fin (d + 1), aeval A (p i) = allOnes X ℂ`. -/
theorem sum_aeval_predistancePolySeq_eq_allOnes [Nonempty X] {G : Digraph X}
    (hconn : G.IsStronglyConnected) {k d : ℕ}
    (hreg : G.IsRegularOfDegree k) [IsStarNormal (G.adjMatrix ℂ)]
    {p : Fin (d + 1) → ℂ[X]} (hp : IsPredistancePolySeq (G.adjMatrix ℂ) (k : ℂ) d p) :
    ∑ i : Fin (d + 1), aeval (G.adjMatrix ℂ) (p i) = AssociationScheme.allOnes X ℂ := by
  have hcard_ne : (Fintype.card X : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hEJ : eigenProj (G.adjMatrix ℂ) (k : ℂ) =
      ((Fintype.card X : ℂ)⁻¹) • AssociationScheme.allOnes X ℂ :=
    eigenProj_deg_eq_inv_card_smul_allOnes hconn hreg
  have hJ_eq : AssociationScheme.allOnes X ℂ =
      (Fintype.card X : ℂ) • eigenProj (G.adjMatrix ℂ) (k : ℂ) := by
    rw [hEJ, smul_smul, mul_inv_cancel₀ hcard_ne, one_smul]
  have hJ_mem : AssociationScheme.allOnes X ℂ ∈
      Algebra.adjoin ℂ ({G.adjMatrix ℂ} : Set (Matrix X X ℂ)) := by
    rw [hJ_eq]; exact Subalgebra.smul_mem _ (eigenProj_mem_adjoin (G.adjMatrix ℂ) (k : ℂ)) _
  obtain ⟨qJ, hqJ⟩ := Algebra.adjoin_singleton_eq_range_aeval ℂ (G.adjMatrix ℂ) ▸ hJ_mem
  have hhqJ : aeval (G.adjMatrix ℂ) qJ = AssociationScheme.allOnes X ℂ := hqJ
  let q_interp : ℂ[X] :=
    Lagrange.interpolate (G.adjMatrix ℂ).charpoly.roots.toFinset id (fun μ ↦ qJ.eval μ)
  have hq_deg : q_interp.degree ≤ (d : WithBot ℕ) := by
    have hlt : q_interp.degree < #((G.adjMatrix ℂ).charpoly.roots.toFinset) :=
      Lagrange.degree_interpolate_lt _ injective_id.injOn
    rw [hp.card_roots_eq] at hlt
    rcases eq_or_ne q_interp 0 with h0 | h0
    · simp [h0]
    · rw [Polynomial.degree_eq_natDegree h0] at hlt ⊢
      exact WithBot.coe_le_coe.mpr (Nat.lt_succ_iff.mp (WithBot.coe_lt_coe.mp hlt))
  have hq_aeval : aeval (G.adjMatrix ℂ) q_interp = AssociationScheme.allOnes X ℂ := by
    rw [← hhqJ, aeval_eq_sum_eigenProj (G.adjMatrix ℂ) q_interp,
      aeval_eq_sum_eigenProj (G.adjMatrix ℂ) qJ]
    exact Finset.sum_congr rfl fun μ hμ ↦ by
      have hev := Lagrange.eval_interpolate_at_node (fun ν ↦ qJ.eval ν) injective_id.injOn hμ
      dsimp [q_interp] at hev ⊢; rw [hev]
  obtain ⟨c, hq_sum⟩ := hp.eq_sum_le_of_degree_le d le_rfl q_interp hq_deg
  have hJ_sum : AssociationScheme.allOnes X ℂ =
      ∑ i : Fin (d + 1), c i.1 • aeval (G.adjMatrix ℂ) (p i) := by
    rw [← hq_aeval, hq_sum, map_sum, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [dite_eq_left i.2, map_mul, aeval_C, Algebra.algebraMap_eq_smul_one,
      Matrix.smul_mul, Matrix.one_mul]
  have hinner_J : ∀ r : ℂ[X],
      matTraceInner (AssociationScheme.allOnes X ℂ) (aeval (G.adjMatrix ℂ) r) =
        star (r.eval (k : ℂ)) := by
    intro r
    have hk_mem : (k : ℂ) ∈ (G.adjMatrix ℂ).charpoly.roots.toFinset := deg_mem_roots_adjMatrix hreg
    rw [hJ_eq, matTraceInner_smul_left, aeval_eq_sum_eigenProj (G.adjMatrix ℂ) r,
      matTraceInner_sum_right, Finset.sum_eq_single (k : ℂ)]
    · rw [matTraceInner_smul_right, matTraceInner_def, eigenProj_conjTranspose,
        eigenProj_mul_self, trace_eigenProj, rootMultiplicity_deg_adjMatrix_eq_one hconn hreg,
        Nat.cast_one, mul_one]
      field_simp [hcard_ne]
    · intro μ _ hμk
      rw [matTraceInner_smul_right, matTraceInner_def, eigenProj_conjTranspose,
        eigenProj_mul_of_ne (G.adjMatrix ℂ) hμk.symm, Matrix.trace_zero, mul_zero, mul_zero]
    · intro hnot; exact absurd hk_mem hnot
  have hc_one : ∀ i : Fin (d + 1), c i.1 = 1 := by
    intro i
    have hlhs : matTraceInner (AssociationScheme.allOnes X ℂ) (aeval (G.adjMatrix ℂ) (p i)) =
        c i.1 * (p i).eval (k : ℂ) := by
      rw [hJ_sum, matTraceInner_sum_left, Finset.sum_eq_single i]
      · rw [matTraceInner_smul_left, ← polyTraceInner_def, hp.norm_eq_eval]
      · intro j _ hji
        rw [matTraceInner_smul_left, ← polyTraceInner_def, hp.ortho hji, mul_zero]
      · intro hnot; exact absurd (mem_univ i) hnot
    have hrhs : matTraceInner (AssociationScheme.allOnes X ℂ) (aeval (G.adjMatrix ℂ) (p i)) =
        (p i).eval (k : ℂ) := by
      rw [hinner_J (p i), hp.eval_eq_ofReal_re i, Complex.star_def, Complex.conj_ofReal]
    exact mul_right_cancel₀ (hp.eval_ne_zero i) (by rw [one_mul, ← hlhs, hrhs])
  rw [hJ_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hc_one i, one_smul]

end DigraphPredistance

/-! ### Part 3: Lagrange Product Formula for the Top Predistance Polynomial -/

section TopPredistanceFormula
variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The spectral root-difference product `π_μ = ∏_{ν ∈ S \ {μ}} (μ - ν)` at `μ ∈ ℂ`, where `S` is
the set of distinct eigenvalues `A.charpoly.roots.toFinset`. -/
noncomputable def specProd (A : Matrix X X ℂ) (μ : ℂ) : ℂ :=
  ∏ ν ∈ A.charpoly.roots.toFinset.erase μ, (μ - ν)

lemma specProd_def (A : Matrix X X ℂ) (μ : ℂ) :
    specProd A μ = ∏ ν ∈ A.charpoly.roots.toFinset.erase μ, (μ - ν) := rfl

/-- The spectral root-difference product `specProd A μ` is nonzero for every `μ ∈ ℂ`. -/
theorem specProd_ne_zero (A : Matrix X X ℂ) (μ : ℂ) : specProd A μ ≠ 0 := by
  rw [specProd_def]
  exact Finset.prod_ne_zero_iff.mpr fun ν hν ↦ sub_ne_zero.mpr (Finset.mem_erase.mp hν).1.symm

/-- **Lagrange product formula for `p_d(μ₀)` (real form)**: for any normal matrix `A` on a
nonempty finite set `X` with `A *ᵥ 1 = μ₀ • 1` and predistance polynomial sequence `p` of top
degree `d`, `p_d(μ₀)` equals
`(|X| / (‖π_{μ₀}‖² * m(μ₀)²)) * (∑_{μ ∈ S} 1 / (m(μ) * ‖π_μ‖²))⁻¹`. -/
theorem predistancePoly_top_eval_re_eq [Nonempty X] (A : Matrix X X ℂ) [IsStarNormal A]
    {μ₀ : ℂ} (hones : A *ᵥ (fun _ ↦ (1 : ℂ)) = μ₀ • (fun _ ↦ (1 : ℂ)))
    {d : ℕ} {p : Fin (d + 1) → ℂ[X]} (hp : IsPredistancePolySeq A μ₀ d p) :
    ((p ⟨d, Nat.lt_succ_self d⟩).eval μ₀).re =
      ((Fintype.card X : ℝ) /
        (‖specProd A μ₀‖ ^ 2 * (A.charpoly.rootMultiplicity μ₀ : ℝ) ^ 2)) *
        (∑ μ ∈ A.charpoly.roots.toFinset,
          1 / ((A.charpoly.rootMultiplicity μ : ℝ) * ‖specProd A μ‖ ^ 2))⁻¹ := by
  have hμ₀ : μ₀ ∈ A.charpoly.roots.toFinset := by
    have hones_ne : (fun _ : X ↦ (1 : ℂ)) ≠ 0 := fun h ↦
      one_ne_zero (congr_fun h (Classical.arbitrary X))
    have hsub : (Matrix.scalar X μ₀ - A) *ᵥ (fun _ ↦ (1 : ℂ)) = 0 := by
      rw [Matrix.sub_mulVec, hones]; ext x; simp
    have hdet0 : (Matrix.scalar X μ₀ - A).det = 0 :=
      Matrix.exists_mulVec_eq_zero_iff.mp ⟨_, hones_ne, hsub⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots A.charpoly_monic.ne_zero,
      Polynomial.IsRoot.def, Matrix.eval_charpoly]
    exact hdet0
  have hcard_ne : (Fintype.card X : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hm_pos : ∀ μ ∈ A.charpoly.roots.toFinset, 0 < A.charpoly.rootMultiplicity μ := fun μ hμ ↦
    (Polynomial.rootMultiplicity_pos A.charpoly_monic.ne_zero).mpr
      ((Polynomial.mem_roots A.charpoly_monic.ne_zero).mp (Multiset.mem_toFinset.mp hμ))
  let id_top : Fin (d + 1) := ⟨d, Nat.lt_succ_self d⟩
  have hrel : ∀ μ ∈ A.charpoly.roots.toFinset,
      (A.charpoly.rootMultiplicity μ : ℂ) * (p id_top).eval μ * star (specProd A μ) =
        (A.charpoly.rootMultiplicity μ₀ : ℂ) * (p id_top).eval μ₀ * star (specProd A μ₀) := by
    intro μ hμ
    rcases eq_or_ne μ μ₀ with rfl | hμ_ne
    · rfl
    · let Z : ℂ[X] := ∏ ν ∈ (A.charpoly.roots.toFinset.erase μ₀).erase μ, (Polynomial.X - C ν)
      have hμ_er : μ ∈ A.charpoly.roots.toFinset.erase μ₀ := Finset.mem_erase.mpr ⟨hμ_ne, hμ⟩
      have hZ_deg : Z.degree < (d : WithBot ℕ) := by
        have hmonic : Z.Monic := Polynomial.monic_prod_of_monic _ _ fun ν _ ↦
          Polynomial.monic_X_sub_C ν
        have hnd : Z.natDegree = #((A.charpoly.roots.toFinset.erase μ₀).erase μ) := by
          rw [Polynomial.natDegree_prod _ _ fun ν _ ↦ Polynomial.X_sub_C_ne_zero ν]; simp
        have hcard2 : 2 ≤ #(A.charpoly.roots.toFinset) :=
          Finset.one_lt_card.mpr ⟨μ, hμ, μ₀, hμ₀, hμ_ne⟩
        have hnat_lt : Z.natDegree < d := by
          rw [hnd, Finset.card_erase_of_mem hμ_er, Finset.card_erase_of_mem hμ₀, hp.card_roots_eq]
          rw [hp.card_roots_eq] at hcard2; omega
        rw [Polynomial.degree_eq_natDegree hmonic.ne_zero, Nat.cast_lt]
        exact hnat_lt
      have hortho : polyTraceInner A (p id_top) Z = 0 := hp.ortho_of_degree_lt id_top hZ_deg
      rw [polyTraceInner_eq_sum_spectrum] at hortho
      have hsum0 : ∑ ξ ∈ A.charpoly.roots.toFinset,
          (A.charpoly.rootMultiplicity ξ : ℂ) * (p id_top).eval ξ * star (Z.eval ξ) = 0 :=
        (mul_eq_zero.mp hortho).resolve_left (inv_ne_zero hcard_ne)
      rw [← Finset.add_sum_erase _ _ hμ₀, ← Finset.add_sum_erase _ _ hμ_er] at hsum0
      have hrest : ∑ ξ ∈ (A.charpoly.roots.toFinset.erase μ₀).erase μ,
          (A.charpoly.rootMultiplicity ξ : ℂ) * (p id_top).eval ξ * star (Z.eval ξ) = 0 :=
        Finset.sum_eq_zero fun ξ hξ ↦ by
          have hz0 : Z.eval ξ = 0 := by
            rw [Polynomial.eval_prod]; exact Finset.prod_eq_zero hξ (by simp)
          rw [hz0, star_zero, mul_zero]
      rw [hrest, add_zero] at hsum0
      have hZ_μ₀ : (μ₀ - μ) * Z.eval μ₀ = specProd A μ₀ := by
        rw [specProd_def]
        have hprod := Finset.mul_prod_erase
          (A.charpoly.roots.toFinset.erase μ₀) (fun ν ↦ μ₀ - ν) hμ_er
        have hev : Z.eval μ₀ = ∏ ν ∈ (A.charpoly.roots.toFinset.erase μ₀).erase μ, (μ₀ - ν) := by
          simp [Z, Polynomial.eval_prod]
        rw [hev, hprod]
      have hZ_μ : (μ - μ₀) * Z.eval μ = specProd A μ := by
        rw [specProd_def]
        have hμ₀_er : μ₀ ∈ A.charpoly.roots.toFinset.erase μ :=
          Finset.mem_erase.mpr ⟨hμ_ne.symm, hμ₀⟩
        have hprod := Finset.mul_prod_erase
          (A.charpoly.roots.toFinset.erase μ) (fun ν ↦ μ - ν) hμ₀_er
        rw [Finset.erase_right_comm] at hprod
        have hev : Z.eval μ = ∏ ν ∈ (A.charpoly.roots.toFinset.erase μ₀).erase μ, (μ - ν) := by
          simp [Z, Polynomial.eval_prod]
        rw [hev, hprod]
      have hmul := congr_arg (· * star (μ - μ₀)) hsum0
      simp only [add_mul, zero_mul] at hmul
      have ht1 : star (Z.eval μ₀) * star (μ - μ₀) = -star (specProd A μ₀) := by
        have h1 : (μ₀ - μ) = -(μ - μ₀) := by ring
        have h2 := congr_arg star hZ_μ₀
        rw [h1, neg_mul, star_neg, star_mul'] at h2; linear_combination -h2
      have ht2 : star (Z.eval μ) * star (μ - μ₀) = star (specProd A μ) := by
        have h2 := congr_arg star hZ_μ; rw [star_mul'] at h2; simpa [mul_comm] using h2
      have hmul' : (A.charpoly.rootMultiplicity μ₀ : ℂ) * (p id_top).eval μ₀ *
            (star (Z.eval μ₀) * star (μ - μ₀)) +
          (A.charpoly.rootMultiplicity μ : ℂ) * (p id_top).eval μ *
            (star (Z.eval μ) * star (μ - μ₀)) = 0 := by linear_combination hmul
      rw [ht1, ht2] at hmul'; linear_combination hmul'
  have hnorm_term : ∀ μ ∈ A.charpoly.roots.toFinset,
      (A.charpoly.rootMultiplicity μ : ℝ) * ‖(p id_top).eval μ‖ ^ 2 =
        ((A.charpoly.rootMultiplicity μ₀ : ℝ) ^ 2 *
            ‖(p id_top).eval μ₀‖ ^ 2 * ‖specProd A μ₀‖ ^ 2) /
          ((A.charpoly.rootMultiplicity μ : ℝ) * ‖specProd A μ‖ ^ 2) := by
    intro μ hμ
    have hnorm_eq := congr_arg (fun z : ℂ ↦ ‖z‖ ^ 2) (hrel μ hμ)
    simp only [norm_mul, Complex.norm_natCast, norm_star, mul_pow] at hnorm_eq
    have hm_ne : (A.charpoly.rootMultiplicity μ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hm_pos μ hμ).ne'
    have hpi_ne : ‖specProd A μ‖ ^ 2 ≠ 0 :=
      pow_ne_zero 2 (norm_ne_zero_iff.mpr (specProd_ne_zero A μ))
    rw [eq_div_iff (mul_ne_zero hm_ne hpi_ne)]; linear_combination hnorm_eq
  have hpd_pos : 0 < ((p id_top).eval μ₀).re := hp.eval_re_pos id_top
  have hpd_norm_sq : ‖(p id_top).eval μ₀‖ ^ 2 = (((p id_top).eval μ₀).re) ^ 2 := by
    conv_lhs => rw [hp.eval_eq_ofReal_re id_top]
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hnorm_eval := congr_arg Complex.re (hp.norm_eq_eval id_top)
  rw [polyTraceInner_eq_sum_spectrum] at hnorm_eval
  have hre_rhs : (((Fintype.card X : ℂ)⁻¹) *
      ∑ μ ∈ A.charpoly.roots.toFinset,
        (A.charpoly.rootMultiplicity μ : ℂ) * (p id_top).eval μ * star ((p id_top).eval μ)).re =
      (Fintype.card X : ℝ)⁻¹ *
        ∑ μ ∈ A.charpoly.roots.toFinset,
          (A.charpoly.rootMultiplicity μ : ℝ) * ‖(p id_top).eval μ‖ ^ 2 := by
    have hcast : ((Fintype.card X : ℂ)⁻¹) = (((Fintype.card X : ℝ)⁻¹ : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast, Complex.re_ofReal_mul, Complex.re_sum]
    congr 1; refine Finset.sum_congr rfl fun μ _ ↦ ?_
    have hcc : (p id_top).eval μ * star ((p id_top).eval μ) =
        ((‖(p id_top).eval μ‖ ^ 2 : ℝ) : ℂ) := by
      simpa [Complex.normSq_eq_norm_sq] using Complex.mul_conj ((p id_top).eval μ)
    have hm_cast : (A.charpoly.rootMultiplicity μ : ℂ) =
        (((A.charpoly.rootMultiplicity μ : ℝ)) : ℂ) := by push_cast; rfl
    rw [mul_assoc, hcc, hm_cast, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hre_rhs] at hnorm_eval
  have hsum_rw : ∑ μ ∈ A.charpoly.roots.toFinset,
      (A.charpoly.rootMultiplicity μ : ℝ) * ‖(p id_top).eval μ‖ ^ 2 =
      ((A.charpoly.rootMultiplicity μ₀ : ℝ) ^ 2 *
          (((p id_top).eval μ₀).re) ^ 2 * ‖specProd A μ₀‖ ^ 2) *
        ∑ μ ∈ A.charpoly.roots.toFinset,
          1 / ((A.charpoly.rootMultiplicity μ : ℝ) * ‖specProd A μ‖ ^ 2) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun μ hμ ↦ by rw [hnorm_term μ hμ, hpd_norm_sq, mul_one_div]
  rw [hsum_rw] at hnorm_eval
  set M_sum : ℝ := ∑ μ ∈ A.charpoly.roots.toFinset,
    1 / ((A.charpoly.rootMultiplicity μ : ℝ) * ‖specProd A μ‖ ^ 2)
  have hM_pos : 0 < M_sum :=
    Finset.sum_pos (fun μ hμ ↦ div_pos one_pos
      (mul_pos (Nat.cast_pos.mpr (hm_pos μ hμ))
        (sq_pos_of_pos (norm_pos_iff.mpr (specProd_ne_zero A μ))))) ⟨μ₀, hμ₀⟩
  have hm0_pos : (0 : ℝ) < A.charpoly.rootMultiplicity μ₀ := Nat.cast_pos.mpr (hm_pos μ₀ hμ₀)
  have hpi0_pos : 0 < ‖specProd A μ₀‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (specProd_ne_zero A μ₀))
  have hcard_pos : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  have hcancel : ((p id_top).eval μ₀).re *
      ((‖specProd A μ₀‖ ^ 2 * (A.charpoly.rootMultiplicity μ₀ : ℝ) ^ 2) * M_sum) =
      (Fintype.card X : ℝ) := by
    apply mul_left_cancel₀ hpd_pos.ne'
    have hmul_card := congr_arg ((Fintype.card X : ℝ) * ·) hnorm_eval
    rw [← mul_assoc, mul_inv_cancel₀ hcard_pos.ne', one_mul] at hmul_card
    linear_combination hmul_card
  have hdenom_ne : ‖specProd A μ₀‖ ^ 2 * (A.charpoly.rootMultiplicity μ₀ : ℝ) ^ 2 ≠ 0 :=
    mul_ne_zero hpi0_pos.ne' (pow_ne_zero 2 hm0_pos.ne')
  have hprod_ne : (‖specProd A μ₀‖ ^ 2 * (A.charpoly.rootMultiplicity μ₀ : ℝ) ^ 2) * M_sum ≠ 0 :=
    mul_ne_zero hdenom_ne hM_pos.ne'
  calc ((p id_top).eval μ₀).re
      = (Fintype.card X : ℝ) /
          ((‖specProd A μ₀‖ ^ 2 * (A.charpoly.rootMultiplicity μ₀ : ℝ) ^ 2) * M_sum) :=
          (eq_div_iff hprod_ne).mpr hcancel
    _ = ((Fintype.card X : ℝ) /
          (‖specProd A μ₀‖ ^ 2 * (A.charpoly.rootMultiplicity μ₀ : ℝ) ^ 2)) * M_sum⁻¹ := by
          rw [div_mul_eq_div_div, div_eq_mul_inv]

/-- **Lagrange product formula for `p_d(μ₀)` (`ℂ`-valued form)**: for any normal matrix `A` on a
nonempty finite set `X` with `A *ᵥ 1 = μ₀ • 1` and predistance polynomial sequence `p` of top
degree `d`, `p_d(μ₀)` equals the real Lagrange spectral quotient coerced to `ℂ`. -/
theorem predistancePoly_top_eval_eq [Nonempty X] (A : Matrix X X ℂ) [IsStarNormal A]
    {μ₀ : ℂ} (hones : A *ᵥ (fun _ ↦ (1 : ℂ)) = μ₀ • (fun _ ↦ (1 : ℂ)))
    {d : ℕ} {p : Fin (d + 1) → ℂ[X]} (hp : IsPredistancePolySeq A μ₀ d p) :
    (p ⟨d, Nat.lt_succ_self d⟩).eval μ₀ =
      ((((Fintype.card X : ℝ) /
        (‖specProd A μ₀‖ ^ 2 * (A.charpoly.rootMultiplicity μ₀ : ℝ) ^ 2)) *
        (∑ μ ∈ A.charpoly.roots.toFinset,
          1 / ((A.charpoly.rootMultiplicity μ : ℝ) * ‖specProd A μ‖ ^ 2))⁻¹ : ℝ) : ℂ) := by
  rw [hp.eval_eq_ofReal_re ⟨d, Nat.lt_succ_self d⟩,
    predistancePoly_top_eval_re_eq A hones hp]

end TopPredistanceFormula

end Papers.arxiv_2404_03910
