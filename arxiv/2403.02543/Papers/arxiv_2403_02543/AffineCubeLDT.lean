module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott Aaronson, Sabee Grewal, Vishnu Iyer,
   Simon C. Marshall, Ronak Ramachandran, "PDQMA = DQMA = NEXP: QMA With Hidden Variables and
   Non-collapsing Measurements", arXiv:2403.02543, https://arxiv.org/abs/2403.02543. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Papers.arxiv_2403_02543.FiniteFieldInterp
public import Papers.arxiv_2403_02543.LowDegreeTest

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Affine-Cube Low-Degree Soundness, Self-Correction, and Coupon-Collector Bounds

This module provides the probabilistic soundness and completeness theorems used by both
`NEXP ⊆ PDQMA` and `NEXP ⊆ DQMA`:

1. **Double-Chebyshev Soundness Theorem**: if a function `f : (Fin N → ZMod p) → ZMod p` passes
   the 3D affine-cube degree-`≤ d` test with probability `> 2 / 1000` (with `p ≥ 10^7` and
   `30000 * d < p`), then `multivariate_ldt` yields a global degree-`≤ d` polynomial `h` with
   `pointError f h ≤ 8 / 1000`.
2. **Markov Self-Correction**: on a random line through `w` (or `w'`), `f` and `h` disagree on
   at most `(p - 1) / 4` nonzero points with probability `≥ 1 - 4 * η`, forcing `u_B(w) = h(w)`.
3. **`c₀`-Block Coupon-Collector Tail Bound**: drawing `c₀ * B` i.i.d. uniform samples from
   `Fin M` misses `c₀` hits on some element with probability at most `c₀ * M * (1 - 1 / M)^B`.

## Main results

* `Papers.arxiv_2403_02543.pairwise_chebyshev_zero_hit`: Chebyshev bound for pairwise-independent
  indicators.
* `Papers.arxiv_2403_02543.exists_global_poly_of_cube_pass_gt`: Double-Chebyshev soundness.
* `Papers.arxiv_2403_02543.selfCorrect_line_prob_bound`: Markov self-correction on lines.
* `Papers.arxiv_2403_02543.eval_eq_at_origin_of_line_agree`: agreement at the origin from
  `d + 1` shared nonzero points.
* `Papers.arxiv_2403_02543.coupon_collector_blocks_le`: `c₀`-block coupon-collector tail bound.
* `Papers.arxiv_2403_02543.one_sub_inv_pow_mul_le`: `(1 - 1 / M) ^ (M * k) ≤ (1 / 2) ^ k`.
-/

public section

namespace Papers.arxiv_2403_02543

open Finset Real
open scoped BigOperators

private theorem card_filter_add_not {α : Type*} (s : Finset α) (P : α → Prop)
    [DecidablePred P] :
    (s.filter P).card + (s.filter fun x => ¬ P x).card = s.card := by
  simp_rw [Finset.card_filter, ← Finset.sum_add_distrib]
  have h1 : ∀ x ∈ s, (if P x then 1 else 0) + (if ¬ P x then 1 else 0) = 1 := fun x _ => by
    by_cases hx : P x <;> simp [hx]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]

/-! ### Part 1: Double-Chebyshev Soundness for the 3D Affine-Cube Test -/

/-- Pairwise-independent Chebyshev zero-hit bound: if `X : Fin p → Ω → Prop` has uniform marginal
probability `μ > 0` and pairwise independence, then `Pr[∀ s, ¬ X s] ≤ 1 / (p * μ)`. -/
theorem pairwise_chebyshev_zero_hit {Ω : Type*} [Fintype Ω] [Nonempty Ω] {p : ℕ} (hp : 0 < p)
    (X : Fin p → Ω → Prop) [∀ s, DecidablePred (X s)] {μ : ℝ} (hμ : 0 < μ)
    (hmarg : ∀ s : Fin p, ((Finset.univ.filter (X s)).card : ℝ) = μ * (Fintype.card Ω : ℝ))
    (hpair : ∀ s t : Fin p, s ≠ t →
      ((Finset.univ.filter fun ω => X s ω ∧ X t ω).card : ℝ) = μ ^ 2 * (Fintype.card Ω : ℝ)) :
    ((Finset.univ.filter fun ω : Ω => ∀ s : Fin p, ¬ X s ω).card : ℝ) / (Fintype.card Ω : ℝ) ≤
      1 / ((p : ℝ) * μ) := by
  have hΩ : (0 : ℝ) < (Fintype.card Ω : ℝ) := by exact_mod_cast Fintype.card_pos (α := Ω)
  have hpμ : (0 : ℝ) < (p : ℝ) * μ := mul_pos (by exact_mod_cast hp) hμ
  let Y : Ω → ℝ := fun ω => ∑ s : Fin p, if X s ω then (1 : ℝ) else 0
  have hEY : (∑ ω : Ω, Y ω) = (p : ℝ) * μ * (Fintype.card Ω : ℝ) := by
    dsimp only [Y]
    rw [Finset.sum_comm]
    have hterm (s : Fin p) : (∑ ω : Ω, if X s ω then (1 : ℝ) else 0) =
      μ * (Fintype.card Ω : ℝ) := by
      rw [Finset.sum_boole]; exact hmarg s
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hEY2 : (∑ ω : Ω, Y ω ^ 2) ≤ ((p : ℝ) * μ + ((p : ℝ) * μ) ^ 2) * (Fintype.card Ω : ℝ) := by
    have hexp (ω : Ω) : Y ω ^ 2 =
        ∑ s : Fin p, ∑ t : Fin p, if X s ω ∧ X t ω then (1 : ℝ) else 0 := by
      dsimp only [Y]
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      split_ifs <;> simp_all
    simp_rw [hexp]
    rw [Finset.sum_comm]
    have hswap : (∑ s : Fin p, ∑ ω : Ω, ∑ t : Fin p, if X s ω ∧ X t ω then (1 : ℝ) else 0) =
        ∑ s : Fin p, ∑ t : Fin p, ∑ ω : Ω, if X s ω ∧ X t ω then (1 : ℝ) else 0 :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hswap]
    have hdiag (s : Fin p) :
        (∑ t : Fin p, ∑ ω : Ω, if X s ω ∧ X t ω then (1 : ℝ) else 0) =
          μ * (Fintype.card Ω : ℝ) + ((p : ℝ) - 1) * (μ ^ 2 * (Fintype.card Ω : ℝ)) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s)]
      have hself : (∑ ω : Ω, if X s ω ∧ X s ω then (1 : ℝ) else 0) = μ * (Fintype.card Ω : ℝ) := by
        simp_rw [and_self, Finset.sum_boole]; exact hmarg s
      have hoff : (∑ t ∈ Finset.univ.erase s, ∑ ω : Ω, if X s ω ∧ X t ω then (1 : ℝ) else 0) =
          ((p : ℝ) - 1) * (μ ^ 2 * (Fintype.card Ω : ℝ)) := by
        have h1 : ∀ t ∈ Finset.univ.erase s,
            (∑ ω : Ω, if X s ω ∧ X t ω then (1 : ℝ) else 0) = μ ^ 2 * (Fintype.card Ω : ℝ) :=
          fun t ht => by
            rw [Finset.sum_boole]
            exact hpair s t (Ne.symm (Finset.mem_erase.mp ht).1)
        rw [Finset.sum_congr rfl h1, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ s), Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
      rw [hself, hoff]
    simp_rw [hdiag, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hdiff : ((p : ℝ) * μ + ((p : ℝ) * μ) ^ 2) * (Fintype.card Ω : ℝ) -
        (p : ℝ) * (μ * (Fintype.card Ω : ℝ) + ((p : ℝ) - 1) * (μ ^ 2 * (Fintype.card Ω : ℝ))) =
        (p : ℝ) * μ ^ 2 * (Fintype.card Ω : ℝ) := by ring
    have hnn : 0 ≤ (p : ℝ) * μ ^ 2 * (Fintype.card Ω : ℝ) := by positivity
    linarith
  have hvar : (∑ ω : Ω, (Y ω - (p : ℝ) * μ) ^ 2) ≤ (p : ℝ) * μ * (Fintype.card Ω : ℝ) := by
    have hexp : (∑ ω : Ω, (Y ω - (p : ℝ) * μ) ^ 2) =
        (∑ ω : Ω, Y ω ^ 2) - 2 * ((p : ℝ) * μ) * (∑ ω : Ω, Y ω) +
          ((p : ℝ) * μ) ^ 2 * (Fintype.card Ω : ℝ) := by
      have h1 : ∀ ω : Ω, (Y ω - (p : ℝ) * μ) ^ 2 =
          Y ω ^ 2 - 2 * ((p : ℝ) * μ) * Y ω + ((p : ℝ) * μ) ^ 2 := fun _ => by ring
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring
    rw [hexp, hEY]
    linarith
  have hzero_lb :
      ((Finset.univ.filter fun ω : Ω => ∀ s : Fin p, ¬ X s ω).card : ℝ) * ((p : ℝ) * μ) ^ 2 ≤
        ∑ ω : Ω, (Y ω - (p : ℝ) * μ) ^ 2 := by
    calc ((Finset.univ.filter fun ω : Ω => ∀ s : Fin p, ¬ X s ω).card : ℝ) * ((p : ℝ) * μ) ^ 2
        = ∑ _ω ∈ Finset.univ.filter (fun ω : Ω => ∀ s : Fin p, ¬ X s ω), ((p : ℝ) * μ) ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ ω ∈ Finset.univ.filter (fun ω : Ω => ∀ s : Fin p, ¬ X s ω), (Y ω -
        (p : ℝ) * μ) ^ 2 := by
            refine Finset.sum_congr rfl fun ω hω => ?_
            have hY0 : Y ω = 0 := Finset.sum_eq_zero fun s _ => by
              simp [(Finset.mem_filter.mp hω).2 s]
            rw [hY0]; ring
      _ ≤ ∑ ω : Ω, (Y ω - (p : ℝ) * μ) ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
  rw [div_le_div_iff₀ hΩ hpμ, one_mul]
  nlinarith

/-- Pairwise-independent affine sampling over `(Fin N → F) × (Fin N → F)`:
for any subset `S ⊆ Fin N → F` and `s ≠ t`, `(v₁ + s • v₂, v₁ + t • v₂)` is uniformly
distributed over `(Fin N → F)²`. -/
private theorem affine_pair_card {N : ℕ} {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (S : Finset (Fin N → F)) {s t : F} (hst : s ≠ t) :
    ((Finset.univ.filter fun p : (Fin N → F) × (Fin N → F) =>
      p.1 + s • p.2 ∈ S ∧ p.1 + t • p.2 ∈ S).card : ℝ) =
      ((S.card : ℝ) / (Fintype.card F ^ N : ℝ)) ^ 2 *
        (Fintype.card ((Fin N → F) × (Fin N → F)) : ℝ) := by
  have hne : t - s ≠ 0 := sub_ne_zero.mpr hst.symm
  let eqv : (Fin N → F) × (Fin N → F) ≃ (Fin N → F) × (Fin N → F) :=
    { toFun := fun p => (p.1 + s • p.2, p.1 + t • p.2)
      invFun := fun q => (q.1 - s • ((t - s)⁻¹ • (q.2 - q.1)), (t - s)⁻¹ • (q.2 - q.1))
      left_inv := fun ⟨v₁, v₂⟩ => by
        apply Prod.ext
        · have hsub : v₁ + t • v₂ - (v₁ + s • v₂) = (t - s) • v₂ := by
            rw [sub_smul]; abel
          simp [hsub, smul_smul, inv_mul_cancel₀ hne]
        · have hsub : v₁ + t • v₂ - (v₁ + s • v₂) = (t - s) • v₂ := by
            rw [sub_smul]; abel
          simp [hsub, smul_smul, inv_mul_cancel₀ hne]
      right_inv := fun ⟨y₁, y₂⟩ => by
        apply Prod.ext
        · exact sub_add_cancel _ _
        · dsimp only
          have h1 : y₁ - s • ((t - s)⁻¹ • (y₂ - y₁)) + t • ((t - s)⁻¹ • (y₂ - y₁)) =
              y₁ + (t - s) • ((t - s)⁻¹ • (y₂ - y₁)) := by
            rw [sub_smul]; abel
          rw [h1, smul_smul, mul_inv_cancel₀ hne, one_smul]
          abel }
  have hcard : (Finset.univ.filter fun p : (Fin N → F) × (Fin N → F) =>
      p.1 + s • p.2 ∈ S ∧ p.1 + t • p.2 ∈ S).card = S.card * S.card := by
    rw [← Finset.card_product]
    refine Finset.card_bij (fun p _ => eqv p)
      (fun p hp => Finset.mem_product.mpr (Finset.mem_filter.mp hp).2)
      (fun _ _ _ _ h => eqv.injective h)
      (fun q hq => ⟨eqv.symm q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have h1 : eqv (eqv.symm q) = q := eqv.apply_symm_apply q
        have hq' := Finset.mem_product.mp hq
        exact ⟨by
          change (eqv (eqv.symm q)).1 ∈ S
          rw [h1]; exact hq'.1,
        by
          change (eqv (eqv.symm q)).2 ∈ S
          rw [h1]; exact hq'.2⟩⟩, eqv.apply_symm_apply q⟩)
  rw [hcard]
  have hdom : (Fintype.card ((Fin N → F) × (Fin N → F)) : ℝ) = (Fintype.card F ^ N : ℝ) ^ 2 := by
    simp [Fintype.card_prod, sq]
  have hpos : (Fintype.card F ^ N : ℝ) ≠ 0 := by
    have : 0 < Fintype.card F := Fintype.card_pos
    positivity
  rw [hdom, Nat.cast_mul, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hpos), sq]

private theorem affine_marg_card {N : ℕ} {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (S : Finset (Fin N → F)) (s : F) :
    ((Finset.univ.filter fun p : (Fin N → F) × (Fin N → F) => p.1 + s • p.2 ∈ S).card : ℝ) =
      ((S.card : ℝ) / (Fintype.card F ^ N : ℝ)) *
        (Fintype.card ((Fin N → F) × (Fin N → F)) : ℝ) := by
  let eqv : (Fin N → F) × (Fin N → F) ≃ (Fin N → F) × (Fin N → F) :=
    { toFun := fun p => (p.1 + s • p.2, p.2)
      invFun := fun q => (q.1 - s • q.2, q.2)
      left_inv := fun ⟨v₁, v₂⟩ => by simp
      right_inv := fun ⟨y₁, y₂⟩ => by simp }
  have hcard : (Finset.univ.filter fun p : (Fin N → F) × (Fin N → F) =>
      p.1 + s • p.2 ∈ S).card = S.card * Fintype.card (Fin N → F) := by
    rw [← Finset.card_univ, ← Finset.card_product]
    refine Finset.card_bij (fun p _ => eqv p)
      (fun p hp => Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hp).2, Finset.mem_univ _⟩)
      (fun _ _ _ _ h => eqv.injective h)
      (fun q hq => ⟨eqv.symm q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have h1 : (eqv (eqv.symm q)).1 = q.1 := congrArg Prod.fst (eqv.apply_symm_apply q)
        change (eqv (eqv.symm q)).1 ∈ S
        rw [h1]; exact (Finset.mem_product.mp hq).1⟩, eqv.apply_symm_apply q⟩)
  rw [hcard]
  have hdom : (Fintype.card ((Fin N → F) × (Fin N → F)) : ℝ) =
      (Fintype.card F ^ N : ℝ) * (Fintype.card F ^ N : ℝ) := by
    simp [Fintype.card_prod]
  have hpos : (Fintype.card F ^ N : ℝ) ≠ 0 := by
    have : 0 < Fintype.card F := Fintype.card_pos
    positivity
  rw [hdom, Nat.cast_mul, Fintype.card_fun, Fintype.card_fin]
  push_cast
  field_simp

/-- Predicate that `f : F^N → F` restricts to a total-degree-`≤ d` polynomial on the 3D affine cube
`u + span(v₁, v₂, v₃)`. -/
@[expose] def HasLowDegOn3DCube {N : ℕ} {F : Type*} [Field F] (d : ℕ) (f : (Fin N → F) → F)
    (u v₁ v₂ v₃ : Fin N → F) : Prop :=
  ∃ Q : MvPolynomial (Fin 3) F, Q.totalDegree ≤ d ∧
    ∀ a b c : F, f (u + a • v₁ + b • v₂ + c • v₃) = MvPolynomial.eval ![a, b, c] Q

/-- Predicate that `f : F^N → F` restricts to a degree-`≤ d` univariate polynomial on line
`t ↦ u + t • v`. -/
@[expose] def LineGood {N : ℕ} {F : Type*} [Field F] (d : ℕ) (f : (Fin N → F) → F)
    (u v : Fin N → F) : Prop :=
  ∃ P : Polynomial F, P.natDegree ≤ d ∧ ∀ t : F, f (u + t • v) = P.eval t

private theorem lineGood_of_hasLowDegOn3DCube {N : ℕ} {F : Type*} [Field F] {d : ℕ}
    {f : (Fin N → F) → F} {u v₁ v₂ v₃ : Fin N → F}
    (h : HasLowDegOn3DCube d f u v₁ v₂ v₃) (s t : F) :
    LineGood d f (u + t • v₃) (v₁ + s • v₂) := by
  obtain ⟨Q, hQdeg, hQev⟩ := h
  let φ : Fin 3 → Polynomial F := fun i =>
    match i with
    | ⟨0, _⟩ => Polynomial.X
    | ⟨1, _⟩ => Polynomial.C s * Polynomial.X
    | ⟨2, _⟩ => Polynomial.C t
  let P : Polynomial F := MvPolynomial.eval₂Hom Polynomial.C φ Q
  refine ⟨P, ?_, ?_⟩
  · dsimp only [P]
    rw [MvPolynomial.as_sum Q, map_sum]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
    rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.eval₂Hom_C, Finsupp.prod, map_prod]
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    have hterm (i : Fin 3) : (φ i ^ m i).natDegree ≤ m i := by
      refine Polynomial.natDegree_pow_le.trans ?_
      fin_cases i
      · simp [φ]
      · have h1 : (Polynomial.C s * Polynomial.X).natDegree ≤ 1 :=
          (Polynomial.natDegree_C_mul_le s Polynomial.X).trans (by simp)
        dsimp only [φ]; nlinarith
      · simp [φ]
    calc ∑ i ∈ m.support,
          (MvPolynomial.eval₂Hom Polynomial.C φ (MvPolynomial.X i ^ m i)).natDegree
        ≤ ∑ i ∈ m.support, m i := Finset.sum_le_sum fun i _ => by
          simp only [map_pow, MvPolynomial.eval₂Hom_X']; exact hterm i
      _ = m.sum fun _ e => e := rfl
      _ ≤ Q.totalDegree := MvPolynomial.le_totalDegree hm
      _ ≤ d := hQdeg
  · intro a
    have hpt : u + t • v₃ + a • (v₁ + s • v₂) = u + a • v₁ + (s * a) • v₂ + t • v₃ := by
      rw [smul_add, smul_smul, mul_comm a s]; abel
    rw [hpt, hQev a (s * a) t]
    dsimp only [P]
    clear hQdeg hQev
    induction Q using MvPolynomial.induction_on with
    | C c => simp
    | add p₁ p₂ ih₁ ih₂ => rw [map_add, map_add, Polynomial.eval_add, ih₁, ih₂]
    | mul_X q i ih =>
      rw [map_mul, map_mul, Polynomial.eval_mul, ih, MvPolynomial.eval₂Hom_X', MvPolynomial.eval_X]
      congr 1
      fin_cases i <;> simp [φ]

/-- **Double-Chebyshev Soundness Theorem**: if a function `f : (Fin N → ZMod p) → ZMod p`
(with `p.Prime`, `10^7 ≤ p`, `30000 * d < p`, `1 ≤ N`) passes the 3D affine-cube degree-`≤ d` test
with probability strictly greater than `2 / 1000`, then there exists a global `N`-variate
polynomial `h` of total degree `≤ d` with `pointError f h ≤ 8 / 1000`. -/
theorem exists_global_poly_of_cube_pass_gt {N d p : ℕ} [Fact p.Prime]
    (hN : 1 ≤ N) (hp_large : 10 ^ 7 ≤ p) (hq : 30000 * d < p)
    (f : (Fin N → ZMod p) → ZMod p)
    (hpass : (2 / 1000 : ℝ) <
      ((@Finset.filter _ (fun quad :
          ((Fin N → ZMod p) × (Fin N → ZMod p)) × ((Fin N → ZMod p) × (Fin N → ZMod p)) =>
          HasLowDegOn3DCube d f quad.1.1 quad.2.1 quad.2.2 quad.1.2)
          (Classical.decPred _) Finset.univ).card : ℝ) /
        ((p : ℝ) ^ (4 * N))) :
    ∃ h : MvPolynomial (Fin N) (ZMod p),
      h.totalDegree ≤ d ∧
      pointError f (fun z => MvPolynomial.eval z h) ≤ 8 / 1000 := by
  classical
  have hp : p.Prime := Fact.out
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hpN_pos : (0 : ℝ) < (p : ℝ) ^ N := pow_pos hp_pos N
  have hpN_ge : (10 ^ 7 : ℝ) ≤ (p : ℝ) ^ N := by
    calc (10 ^ 7 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_large
      _ = (p : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (p : ℝ) ^ N := pow_le_pow_right₀ (by exact_mod_cast hp.one_lt.le) hN
  let goodBase (v : Fin N → ZMod p) : Finset (Fin N → ZMod p) :=
    Finset.univ.filter fun u => LineGood d f u v
  let α (v : Fin N → ZMod p) : ℝ := ((goodBase v).card : ℝ) / ((p : ℝ) ^ N)
  let BadDir : Finset (Fin N → ZMod p) :=
    (nonzeroDirs N (ZMod p)).filter fun v => α v ≤ 1 - 1 / 1000
  have hbad_small : ((BadDir.card : ℝ) / ((nonzeroDirs N (ZMod p)).card : ℝ)) < 1 / 1000 := by
    by_contra hge
    push Not at hge
    have hnd_card : ((nonzeroDirs N (ZMod p)).card : ℝ) = (p : ℝ) ^ N - 1 := by
      rw [card_nonzeroDirs, ZMod.card, Nat.cast_sub (Nat.one_le_pow _ _ hp.pos)]
      push_cast; rfl
    have hμ_lb : (999 / 1000000 : ℝ) ≤ (BadDir.card : ℝ) / (p : ℝ) ^ N := by
      have h1 : (1 / 1000 : ℝ) * ((p : ℝ) ^ N - 1) ≤ (BadDir.card : ℝ) := by
        rw [← hnd_card]
        exact (le_div_iff₀ (by rw [hnd_card]; linarith)).mp hge
      rw [le_div_iff₀ hpN_pos]
      linarith
    set μ : ℝ := (BadDir.card : ℝ) / (p : ℝ) ^ N
    have hμ_pos : 0 < μ := by linarith
    let Ω2 := (Fin N → ZMod p) × (Fin N → ZMod p)
    have hΩ2_card : (Fintype.card Ω2 : ℝ) = (p : ℝ) ^ (2 * N) := by
      simp [Ω2, Fintype.card_prod, ZMod.card, two_mul, pow_add]
    have hΩ2_pos : (0 : ℝ) < (Fintype.card Ω2 : ℝ) := by rw [hΩ2_card]; positivity
    -- Step 1: Chebyshev on (v₁, v₂) for hitting BadDir
    let X1 : Fin p → Ω2 → Prop := fun s p12 => p12.1 + (s.val : ZMod p) • p12.2 ∈ BadDir
    have hX1_marg (s : Fin p) :
        ((Finset.univ.filter (X1 s)).card : ℝ) = μ * (Fintype.card Ω2 : ℝ) := by
      simpa [X1, Ω2, μ, ZMod.card] using affine_marg_card BadDir (s.val : ZMod p)
    have hX1_pair (s t : Fin p) (hst : s ≠ t) :
        ((Finset.univ.filter fun p12 => X1 s p12 ∧ X1 t p12).card : ℝ) =
          μ ^ 2 * (Fintype.card Ω2 : ℝ) := by
      have hne : (s.val : ZMod p) ≠ (t.val : ZMod p) := fun heq => hst (Fin.ext (by
        have := congrArg ZMod.val heq
        rwa [ZMod.val_natCast_of_lt s.isLt, ZMod.val_natCast_of_lt t.isLt] at this))
      simpa [X1, Ω2, μ, ZMod.card] using affine_pair_card BadDir hne
    have hstep1 : ((Finset.univ.filter fun p12 : Ω2 => ∀ s : Fin p, ¬ X1 s p12).card : ℝ) /
        (Fintype.card Ω2 : ℝ) ≤ 1 / 2000 := by
      have hc := pairwise_chebyshev_zero_hit hp.pos X1 hμ_pos hX1_marg hX1_pair
      have hbound : 1 / ((p : ℝ) * μ) ≤ 1 / 2000 := by
        rw [one_div_le_one_div (mul_pos hp_pos hμ_pos) (by norm_num)]
        have hp10 : (10 ^ 7 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_large
        nlinarith
      exact hc.trans hbound
    -- Step 2: For any (v₁, v₂) hitting BadDir at some s*, Chebyshev on (u, v₃)
    have hstep2 (p12 : Ω2) (hhit : ∃ s : Fin p, X1 s p12) :
        ((Finset.univ.filter fun uv3 : Ω2 =>
          HasLowDegOn3DCube d f uv3.1 p12.1 p12.2 uv3.2).card : ℝ) /
          (Fintype.card Ω2 : ℝ) ≤ 1 / 2000 := by
      obtain ⟨s, hs⟩ := hhit
      set vstar : Fin N → ZMod p := p12.1 + (s.val : ZMod p) • p12.2
      have hv_bad : α vstar ≤ 1 - 1 / 1000 := (Finset.mem_filter.mp hs).2
      let BadBase : Finset (Fin N → ZMod p) := Finset.univ.filter fun u => ¬ LineGood d f u vstar
      have hBadBase_card : (BadBase.card : ℝ) / (p : ℝ) ^ N = 1 - α vstar := by
        have hcomp : (goodBase vstar).card + BadBase.card = p ^ N := by
          have := card_filter_add_not (Finset.univ : Finset (Fin N → ZMod p))
            (fun u => LineGood d f u vstar)
          simpa [goodBase, BadBase, Fintype.card_fun, Fintype.card_fin, ZMod.card] using this
        have hcr : ((goodBase vstar).card : ℝ) + (BadBase.card : ℝ) = (p : ℝ) ^ N := by
          exact_mod_cast hcomp
        dsimp only [α]
        rw [div_eq_iff (ne_of_gt hpN_pos), sub_mul, one_mul, div_mul_cancel₀ _ (ne_of_gt hpN_pos)]
        linarith
      set ν : ℝ := (BadBase.card : ℝ) / (p : ℝ) ^ N
      have hν_lb : (1 / 1000 : ℝ) ≤ ν := by rw [hBadBase_card]; linarith
      have hν_pos : 0 < ν := by linarith
      let X2 : Fin p → Ω2 → Prop := fun t uv3 => uv3.1 + (t.val : ZMod p) • uv3.2 ∈ BadBase
      have hX2_marg (t : Fin p) :
          ((Finset.univ.filter (X2 t)).card : ℝ) = ν * (Fintype.card Ω2 : ℝ) := by
        simpa [X2, Ω2, ν, ZMod.card] using affine_marg_card BadBase (t.val : ZMod p)
      have hX2_pair (t₁ t₂ : Fin p) (ht : t₁ ≠ t₂) :
          ((Finset.univ.filter fun uv3 => X2 t₁ uv3 ∧ X2 t₂ uv3).card : ℝ) =
            ν ^ 2 * (Fintype.card Ω2 : ℝ) := by
        have hne : (t₁.val : ZMod p) ≠ (t₂.val : ZMod p) := fun heq => ht (Fin.ext (by
          have := congrArg ZMod.val heq
          rwa [ZMod.val_natCast_of_lt t₁.isLt, ZMod.val_natCast_of_lt t₂.isLt] at this))
        simpa [X2, Ω2, ν, ZMod.card] using affine_pair_card BadBase hne
      have hsub : (Finset.univ.filter fun uv3 : Ω2 =>
            HasLowDegOn3DCube d f uv3.1 p12.1 p12.2 uv3.2) ⊆
          (Finset.univ.filter fun uv3 : Ω2 => ∀ t : Fin p, ¬ X2 t uv3) := by
        intro uv3 huv3
        rw [Finset.mem_filter] at huv3 ⊢
        refine ⟨Finset.mem_univ _, fun t ht => ?_⟩
        have hlg := lineGood_of_hasLowDegOn3DCube huv3.2 (s.val : ZMod p) (t.val : ZMod p)
        exact (Finset.mem_filter.mp ht).2 hlg
      have hcheb := pairwise_chebyshev_zero_hit hp.pos X2 hν_pos hX2_marg hX2_pair
      have hbound : 1 / ((p : ℝ) * ν) ≤ 1 / 2000 := by
        rw [one_div_le_one_div (mul_pos hp_pos hν_pos) (by norm_num)]
        have hp10 : (10 ^ 7 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_large
        nlinarith
      calc ((Finset.univ.filter fun uv3 : Ω2 =>
              HasLowDegOn3DCube d f uv3.1 p12.1 p12.2 uv3.2).card : ℝ) / (Fintype.card Ω2 : ℝ)
          ≤ ((Finset.univ.filter fun uv3 : Ω2 => ∀ t : Fin p, ¬ X2 t uv3).card : ℝ) /
              (Fintype.card Ω2 : ℝ) :=
            div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub)) hΩ2_pos.le
        _ ≤ 1 / ((p : ℝ) * ν) := hcheb
        _ ≤ 1 / 2000 := hbound
    -- Combine Step 1 and Step 2 over all quadruples
    have hquad_card :
        ((Finset.univ.filter fun quad : Ω2 × Ω2 =>
          HasLowDegOn3DCube d f quad.1.1 quad.2.1 quad.2.2 quad.1.2).card : ℝ) =
        ∑ p12 : Ω2, ((Finset.univ.filter fun uv3 : Ω2 =>
          HasLowDegOn3DCube d f uv3.1 p12.1 p12.2 uv3.2).card : ℝ) := by
      have hnat : (Finset.univ.filter fun quad : Ω2 × Ω2 =>
          HasLowDegOn3DCube d f quad.1.1 quad.2.1 quad.2.2 quad.1.2).card =
          ∑ p12 : Ω2, (Finset.univ.filter fun uv3 : Ω2 =>
            HasLowDegOn3DCube d f uv3.1 p12.1 p12.2 uv3.2).card := by
        simp_rw [Finset.card_filter]
        rw [Fintype.sum_prod_type, Finset.sum_comm]
      exact_mod_cast hnat
    have htotal_le :
        ((Finset.univ.filter fun quad : Ω2 × Ω2 =>
          HasLowDegOn3DCube d f quad.1.1 quad.2.1 quad.2.2 quad.1.2).card : ℝ) ≤
        (1 / 1000 : ℝ) * ((Fintype.card Ω2 : ℝ) * (Fintype.card Ω2 : ℝ)) := by
      rw [hquad_card]
      have hterm (p12 : Ω2) :
          ((Finset.univ.filter fun uv3 : Ω2 =>
            HasLowDegOn3DCube d f uv3.1 p12.1 p12.2 uv3.2).card : ℝ) ≤
          (if ∀ s : Fin p, ¬ X1 s p12 then (Fintype.card Ω2 : ℝ) else 0) +
            (1 / 2000 : ℝ) * (Fintype.card Ω2 : ℝ) := by
        by_cases hall : ∀ s : Fin p, ¬ X1 s p12
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hall)]
          have hle : ((Finset.univ.filter fun uv3 : Ω2 =>
              HasLowDegOn3DCube d f uv3.1 p12.1 p12.2 uv3.2).card : ℝ) ≤ (Fintype.card Ω2 : ℝ) := by
            exact_mod_cast Finset.card_le_univ _
          linarith
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hall), zero_add]
          push Not at hall
          have h2 := hstep2 p12 hall
          exact (div_le_iff₀ hΩ2_pos).mp h2
      calc (∑ p12 : Ω2, ((Finset.univ.filter fun uv3 : Ω2 =>
              HasLowDegOn3DCube d f uv3.1 p12.1 p12.2 uv3.2).card : ℝ))
          ≤ ∑ p12 : Ω2, ((if ∀ s : Fin p, ¬ X1 s p12 then (Fintype.card Ω2 : ℝ) else 0) +
              (1 / 2000 : ℝ) * (Fintype.card Ω2 : ℝ)) := Finset.sum_le_sum fun p12 _ => hterm p12
        _ = ((Finset.univ.filter fun p12 : Ω2 => ∀ s : Fin p, ¬ X1 s p12).card : ℝ) *
              (Fintype.card Ω2 : ℝ) +
              (Fintype.card Ω2 : ℝ) * ((1 / 2000 : ℝ) * (Fintype.card Ω2 : ℝ)) := by
            rw [Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
              Finset.sum_const, nsmul_eq_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ ((1 / 2000 : ℝ) * (Fintype.card Ω2 : ℝ)) * (Fintype.card Ω2 : ℝ) +
              (Fintype.card Ω2 : ℝ) * ((1 / 2000 : ℝ) * (Fintype.card Ω2 : ℝ)) := by
            have h1 := (div_le_iff₀ hΩ2_pos).mp hstep1
            nlinarith
        _ = (1 / 1000 : ℝ) * ((Fintype.card Ω2 : ℝ) * (Fintype.card Ω2 : ℝ)) := by ring
    have h4N : (Fintype.card Ω2 : ℝ) * (Fintype.card Ω2 : ℝ) = (p : ℝ) ^ (4 * N) := by
      rw [hΩ2_card, ← pow_add, show 2 * N + 2 * N = 4 * N by omega]
    rw [h4N] at htotal_le
    have hle : ((Finset.univ.filter fun quad : Ω2 × Ω2 =>
        HasLowDegOn3DCube d f quad.1.1 quad.2.1 quad.2.2 quad.1.2).card : ℝ) /
        ((p : ℝ) ^ (4 * N)) ≤ 1 / 1000 :=
      (div_le_iff₀ (by positivity)).mpr htotal_le
    dsimp only [Ω2] at hle
    linarith
  -- Construct line table G from good lines and apply multivariate_ldt
  let G : (Fin N → ZMod p) → (Fin N → ZMod p) → Polynomial (ZMod p) := fun u v =>
    if h : LineGood d f u v then Classical.choose h else 0
  have hG_deg : ∀ u v, (G u v).natDegree ≤ d := fun u v => by
    dsimp only [G]
    split_ifs with h
    · exact (Classical.choose_spec h).1
    · simp
  have hlpe_le : linePointError f G ≤ 2 / 1000 := by
    rw [linePointError_eq_sum_div]
    have hnd_pos : (0 : ℝ) < ((nonzeroDirs N (ZMod p)).card : ℝ) := by
      rw [card_nonzeroDirs, ZMod.card]
      have h1 : 1 < p ^ N := by
        calc 1 < p := hp.one_lt
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ N := Nat.pow_le_pow_right hp.pos hN
      exact_mod_cast Nat.sub_pos_of_lt h1
    have hterm (u : Fin N → ZMod p) (v : Fin N → ZMod p) :
        ((Finset.univ.filter fun t : ZMod p => f (u + t • v) ≠ (G u v).eval t).card : ℝ) ≤
          if LineGood d f u v then 0 else (p : ℝ) := by
      by_cases hlg : LineGood d f u v
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hlg)]
        have heq : ∀ t : ZMod p, f (u + t • v) = (G u v).eval t := by
          dsimp only [G]; rw [dite_eq_left_of_eq_true (eq_true hlg)]
          exact (Classical.choose_spec hlg).2
        have hempty : (Finset.univ.filter fun t : ZMod p => f (u + t • v) ≠ (G u v).eval t) =
          ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro t _; simp [heq t]
        rw [hempty]; simp
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hlg)]
        have : (Finset.univ.filter fun t : ZMod p => f (u + t • v) ≠ (G u v).eval t).card ≤ p := by
          simpa [ZMod.card] using Finset.card_le_univ
            (Finset.univ.filter fun t : ZMod p => f (u + t • v) ≠ (G u v).eval t)
        exact_mod_cast this
    have hsum_v (v : Fin N → ZMod p) :
        (∑ u : Fin N → ZMod p,
          ((Finset.univ.filter fun t : ZMod p => f (u + t • v) ≠ (G u v).eval t).card : ℝ)) ≤
          (1 - α v) * ((p : ℝ) ^ N * (p : ℝ)) := by
      calc (∑ u : Fin N → ZMod p,
              ((Finset.univ.filter fun t : ZMod p => f (u + t • v) ≠ (G u v).eval t).card : ℝ))
          ≤ ∑ u : Fin N → ZMod p, (if LineGood d f u v then (0 : ℝ) else (p : ℝ)) :=
            Finset.sum_le_sum fun u _ => hterm u v
        _ = ((Finset.univ.filter fun u : Fin N →
          ZMod p => ¬ LineGood d f u v).card : ℝ) * (p : ℝ) := by
            rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]
        _ = (1 - α v) * ((p : ℝ) ^ N * (p : ℝ)) := by
            have hcomp : (goodBase v).card +
                (Finset.univ.filter fun u : Fin N → ZMod p => ¬ LineGood d f u v).card = p ^ N := by
              simpa [goodBase, Fintype.card_fun, Fintype.card_fin, ZMod.card] using
                card_filter_add_not (Finset.univ : Finset (Fin N → ZMod p))
                  (fun u => LineGood d f u v)
            have hcr : ((goodBase v).card : ℝ) +
                ((Finset.univ.filter fun u : Fin N → ZMod p => ¬ LineGood d f u v).card : ℝ) =
                (p : ℝ) ^ N := by exact_mod_cast hcomp
            dsimp only [α]
            field_simp [ne_of_gt hpN_pos]
            linarith
    have hsum_all :
        (∑ u : Fin N → ZMod p, ∑ v ∈ nonzeroDirs N (ZMod p),
          ((Finset.univ.filter fun t : ZMod p => f (u + t • v) ≠ (G u v).eval t).card : ℝ)) ≤
        (2 / 1000 : ℝ) * (((p : ℝ) ^ N * ((nonzeroDirs N (ZMod p)).card : ℝ)) * (p : ℝ)) := by
      rw [Finset.sum_comm]
      calc (∑ v ∈ nonzeroDirs N (ZMod p), ∑ u : Fin N → ZMod p,
              ((Finset.univ.filter fun t : ZMod p => f (u + t • v) ≠ (G u v).eval t).card : ℝ))
          ≤ ∑ v ∈ nonzeroDirs N (ZMod p), (1 - α v) * ((p : ℝ) ^ N * (p : ℝ)) :=
            Finset.sum_le_sum fun v _ => hsum_v v
        _ = (∑ v ∈ nonzeroDirs N (ZMod p), (1 - α v)) * ((p : ℝ) ^ N * (p : ℝ)) := by
            rw [← Finset.sum_mul]
        _ ≤ ((BadDir.card : ℝ) + (1 / 1000 : ℝ) * ((nonzeroDirs N (ZMod p)).card : ℝ)) *
              ((p : ℝ) ^ N * (p : ℝ)) := by
            gcongr
            have hterm_v (v : Fin N → ZMod p) (hv : v ∈ nonzeroDirs N (ZMod p)) :
                1 - α v ≤ (if v ∈ BadDir then (1 : ℝ) else 0) + 1 / 1000 := by
              by_cases hvb : v ∈ BadDir
              · rw [ite_eq_left_of_eq_true _ _ (eq_true hvb)]
                have : 0 ≤ α v := by dsimp only [α]; positivity
                linarith
              · rw [ite_eq_right_of_eq_false _ _ (eq_false hvb), zero_add]
                simp only [BadDir, Finset.mem_filter, hv, true_and, not_le] at hvb
                linarith
            calc (∑ v ∈ nonzeroDirs N (ZMod p), (1 - α v))
                ≤ ∑ v ∈ nonzeroDirs N (ZMod p), ((if v ∈ BadDir then (1 : ℝ) else 0) + 1 / 1000) :=
                  Finset.sum_le_sum hterm_v
              _ = ((nonzeroDirs N (ZMod p)).filter (· ∈ BadDir)).card +
                    ((nonzeroDirs N (ZMod p)).card : ℝ) * (1 / 1000) := by
                  rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_const, nsmul_eq_mul]
              _ = (BadDir.card : ℝ) + (1 / 1000 : ℝ) * ((nonzeroDirs N (ZMod p)).card : ℝ) := by
                  have hsub : (nonzeroDirs N (ZMod p)).filter (· ∈ BadDir) = BadDir := by
                    ext v; simp [BadDir]
                  rw [hsub]; ring
        _ ≤ (2 / 1000 : ℝ) * (((p : ℝ) ^ N * ((nonzeroDirs N (ZMod p)).card : ℝ)) * (p : ℝ)) := by
            have hbad_le : (BadDir.card : ℝ) ≤
              (1 / 1000 : ℝ) * ((nonzeroDirs N (ZMod p)).card : ℝ) :=
              le_of_lt ((div_lt_iff₀ hnd_pos).mp hbad_small)
            nlinarith [mul_pos hpN_pos hp_pos]
    simp only [ZMod.card]
    rw [div_le_iff₀ (by positivity)]
    exact hsum_all
  have hq' : 30000 * d < Fintype.card (ZMod p) := by simpa [ZMod.card] using hq
  obtain ⟨h, hdeg, herr⟩ := multivariate_ldt f G hG_deg (by linarith) hq'
  exact ⟨h, hdeg, herr.trans (by linarith)⟩

/-! ### Part 2: Markov Self-Correction on Lines Through `w` and `w'` -/

/-- For any fixed `w, z ∈ F^N` and any `f, h : F^N → F` with `pointError f h ≤ η`:
over uniformly random `v₀ ∈ F^N`, the probability that the line `L(t) = w + t • (z + v₀ - w)`
disagrees between `f` and `h` on strictly more than `(p - 1) / 4` nonzero points `t ∈ F*` is at
most `4 * η`. -/
theorem selfCorrect_line_prob_bound {N p : ℕ} [Fact p.Prime]
    (w z : Fin N → ZMod p) (f h : (Fin N → ZMod p) → ZMod p) {η : ℝ}
    (hη : pointError f h ≤ η) :
    ((@Finset.filter _ (fun v0 : Fin N → ZMod p =>
        ((p - 1 : ℕ) : ℝ) / 4 <
          (((Finset.univ.erase (0 : ZMod p)).filter fun t : ZMod p =>
            f (w + t • (z + v0 - w)) ≠ h (w + t • (z + v0 - w))).card : ℝ))
        (Classical.decPred _) Finset.univ).card : ℝ) /
      ((p : ℝ) ^ N) ≤ 4 * η := by
  classical
  have hp : p.Prime := Fact.out
  have hp1_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hp.one_lt
  have hpN_pos : (0 : ℝ) < (p : ℝ) ^ N := by exact_mod_cast pow_pos hp.pos N
  let dis (v0 : Fin N → ZMod p) : ℝ :=
    (((Finset.univ.erase (0 : ZMod p)).filter fun t : ZMod p =>
      f (w + t • (z + v0 - w)) ≠ h (w + t • (z + v0 - w))).card : ℝ)
  have hsum_dis : (∑ v0 : Fin N → ZMod p, dis v0) =
      ((p - 1 : ℕ) : ℝ) * ((Finset.univ.filter fun y : Fin N → ZMod p => f y ≠ h y).card : ℝ) := by
    dsimp only [dis]
    simp_rw [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [Finset.sum_comm]
    have hterm (t : ZMod p) (ht : t ∈ Finset.univ.erase (0 : ZMod p)) :
        (∑ v0 : Fin N → ZMod p,
          (if f (w + t • (z + v0 - w)) ≠ h (w + t • (z + v0 - w)) then (1 : ℝ) else 0)) =
        ((Finset.univ.filter fun y : Fin N → ZMod p => f y ≠ h y).card : ℝ) := by
      have ht0 : t ≠ 0 := (Finset.mem_erase.mp ht).1
      let eqv : (Fin N → ZMod p) ≃ (Fin N → ZMod p) :=
        { toFun := fun v0 => w + t • (z + v0 - w)
          invFun := fun y => t⁻¹ • (y - w) - (z - w)
          left_inv := fun v0 => by
            dsimp only
            have : w + t • (z + v0 - w) - w = t • (z + v0 - w) := by abel
            rw [this, smul_smul, inv_mul_cancel₀ ht0, one_smul]; abel
          right_inv := fun y => by
            dsimp only
            have : z + (t⁻¹ • (y - w) - (z - w)) - w = t⁻¹ • (y - w) := by abel
            rw [this, smul_smul, mul_inv_cancel₀ ht0, one_smul]; abel }
      have h1 : (∑ v0 : Fin N → ZMod p,
          (if f (eqv v0) ≠ h (eqv v0) then (1 : ℝ) else 0)) =
          ∑ y : Fin N → ZMod p, (if f y ≠ h y then (1 : ℝ) else 0) :=
        Fintype.sum_equiv eqv _ (fun y => if f y ≠ h y then (1 : ℝ) else 0) (fun _ => rfl)
      rw [show (∑ v0 : Fin N → ZMod p,
        (if f (w + t • (z + v0 - w)) ≠ h (w + t • (z + v0 - w)) then (1 : ℝ) else 0)) =
        ∑ v0 : Fin N → ZMod p, (if f (eqv v0) ≠ h (eqv v0) then (1 : ℝ) else 0) from rfl,
        h1, Finset.sum_boole]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card, nsmul_eq_mul,
      Finset.card_filter, Nat.cast_sum]
    simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  have hmarkov :
      ((Finset.univ.filter fun v0 : Fin N → ZMod p => ((p - 1 : ℕ) : ℝ) / 4 < dis v0).card : ℝ) *
        (((p - 1 : ℕ) : ℝ) / 4) ≤ ∑ v0 : Fin N → ZMod p, dis v0 := by
    calc ((Finset.univ.filter fun v0 => ((p - 1 : ℕ) : ℝ) / 4 < dis v0).card : ℝ) *
            (((p - 1 : ℕ) : ℝ) / 4)
        = ∑ _v0 ∈ Finset.univ.filter (fun v0 => ((p - 1 : ℕ) : ℝ) / 4 < dis v0),
            (((p - 1 : ℕ) : ℝ) / 4) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ v0 ∈ Finset.univ.filter (fun v0 => ((p - 1 : ℕ) : ℝ) / 4 < dis v0), dis v0 :=
          Finset.sum_le_sum fun v0 hv0 => le_of_lt (Finset.mem_filter.mp hv0).2
      _ ≤ ∑ v0 : Fin N → ZMod p, dis v0 :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.cast_nonneg _
  rw [hsum_dis] at hmarkov
  have hpe : ((Finset.univ.filter fun y : Fin N → ZMod p => f y ≠ h y).card : ℝ) ≤
      η * (p : ℝ) ^ N := by
    have h1 := hη
    rw [pointError_eq_card_div] at h1
    simp only [ZMod.card] at h1
    exact (div_le_iff₀ hpN_pos).mp h1
  rw [div_le_iff₀ hpN_pos]
  nlinarith

/-- If two degree-`≤ d` polynomials `P₁` and `P₂` agree on at least `d + 1` nonzero points,
then `P₁.eval 0 = P₂.eval 0`. -/
theorem eval_eq_at_origin_of_line_agree {d p : ℕ} [Fact p.Prime]
    (P₁ P₂ : Polynomial (ZMod p))
    (hP₁ : P₁.natDegree ≤ d) (hP₂ : P₂.natDegree ≤ d)
    (hcard : d < ((Finset.univ.erase (0 : ZMod p)).filter fun t : ZMod p =>
      P₁.eval t = P₂.eval t).card) :
    P₁.eval 0 = P₂.eval 0 := by
  by_contra hne
  have hdiff_ne : P₁ - P₂ ≠ 0 := fun h0 => hne (by
    have := congrArg (Polynomial.eval 0) h0
    simpa [sub_eq_zero] using this)
  have hdeg : (P₁ - P₂).natDegree ≤ d := (Polynomial.natDegree_sub_le P₁ P₂).trans (max_le hP₁ hP₂)
  have hroots : ((Finset.univ.erase (0 : ZMod p)).filter fun t : ZMod p =>
      P₁.eval t = P₂.eval t).val ⊆ (P₁ - P₂).roots := by
    intro t ht
    rw [Finset.mem_val, Finset.mem_filter] at ht
    rw [Polynomial.mem_roots hdiff_ne, Polynomial.IsRoot, Polynomial.eval_sub, ht.2, sub_self]
  have hle_roots : ((Finset.univ.erase (0 : ZMod p)).filter fun t : ZMod p =>
      P₁.eval t = P₂.eval t).card ≤ (P₁ - P₂).roots.card := by
    have hnd : ((Finset.univ.erase (0 : ZMod p)).filter fun t : ZMod p =>
        P₁.eval t = P₂.eval t).val.Nodup := Finset.nodup _
    exact Multiset.card_le_card (Multiset.le_iff_subset hnd |>.mpr hroots)
  have hcard_roots := Polynomial.card_roots' (P₁ - P₂)
  omega

/-! ### Part 3: `c₀`-Block Coupon-Collector Tail Bound -/

/-- Elementary `c₀`-block coupon-collector tail bound: drawing `c₀ * B` i.i.d. uniform samples
from `Fin M` (`M ≥ 1`), the fraction of sample tuples in which some `x : Fin M` occurs fewer than
`c₀` times is at most `(c₀ : ℝ) * (M : ℝ) * (1 - 1 / (M : ℝ)) ^ B`. -/
theorem coupon_collector_blocks_le {M c₀ B : ℕ} (hM : 1 ≤ M) :
    ((Finset.univ.filter fun s : Fin (c₀ * B) → Fin M =>
        ∃ x : Fin M, (Finset.univ.filter fun j : Fin (c₀ * B) => s j = x).card < c₀).card : ℝ) /
      ((M : ℝ) ^ (c₀ * B)) ≤
      (c₀ : ℝ) * (M : ℝ) * (1 - 1 / (M : ℝ)) ^ B := by
  have hMr : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hpow_pos : (0 : ℝ) < (M : ℝ) ^ (c₀ * B) := pow_pos hMr _
  have hidx_lt (k : Fin c₀) (r : Fin B) : k.val * B + r.val < c₀ * B := by
    have hk := k.isLt; have hr := r.isLt
    calc k.val * B + r.val < k.val * B + B := Nat.add_lt_add_left hr _
      _ = (k.val + 1) * B := by ring
      _ ≤ c₀ * B := Nat.mul_le_mul_right B hk
  let blockMiss (k : Fin c₀) (x : Fin M) : Finset (Fin (c₀ * B) → Fin M) :=
    Finset.univ.filter fun s => ∀ r : Fin B, s ⟨k.val * B + r.val, hidx_lt k r⟩ ≠ x
  have hsub : (Finset.univ.filter fun s : Fin (c₀ * B) → Fin M =>
        ∃ x : Fin M, (Finset.univ.filter fun j : Fin (c₀ * B) => s j = x).card < c₀) ⊆
      Finset.univ.biUnion fun p : Fin c₀ × Fin M => blockMiss p.1 p.2 := by
    intro s hs
    obtain ⟨x, hxlt⟩ := (Finset.mem_filter.mp hs).2
    by_contra hnot
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, blockMiss, Finset.mem_filter,
      Prod.exists, not_exists, not_forall, not_not] at hnot
    have hhit : ∀ k : Fin c₀, ∃ r : Fin B, s ⟨k.val * B + r.val, hidx_lt k r⟩ = x :=
      fun k => hnot k x
    choose r hr using hhit
    let inj : Fin c₀ → Fin (c₀ * B) := fun k => ⟨k.val * B + (r k).val, hidx_lt k (r k)⟩
    have hinj_inj : Function.Injective inj := fun k₁ k₂ heq => by
      have hval := congrArg Fin.val heq
      dsimp only [inj] at hval
      have h1 := (r k₁).isLt; have h2 := (r k₂).isLt
      have hB : 0 < B := Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 (r k₁))
      have hdiv : k₁.val = k₂.val := by
        have hd1 : (k₁.val * B + (r k₁).val) / B = k₁.val := by
          rw [Nat.mul_comm, Nat.mul_add_div hB, Nat.div_eq_of_lt h1, add_zero]
        have hd2 : (k₂.val * B + (r k₂).val) / B = k₂.val := by
          rw [Nat.mul_comm, Nat.mul_add_div hB, Nat.div_eq_of_lt h2, add_zero]
        rw [← hd1, hval, hd2]
      exact Fin.ext hdiv
    have hge : c₀ ≤ (Finset.univ.filter fun j : Fin (c₀ * B) => s j = x).card := by
      have h1 : (Finset.univ.image inj) ⊆ Finset.univ.filter fun j : Fin (c₀ * B) => s j = x := by
        intro j hj
        obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hj
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr k⟩
      calc c₀ = (Finset.univ : Finset (Fin c₀)).card := by simp
        _ = (Finset.univ.image inj).card := (Finset.card_image_of_injective _ hinj_inj).symm
        _ ≤ (Finset.univ.filter fun j : Fin (c₀ * B) => s j = x).card := Finset.card_le_card h1
    omega
  have hmiss_card (k : Fin c₀) (x : Fin M) :
      ((blockMiss k x).card : ℝ) / ((M : ℝ) ^ (c₀ * B)) = (1 - 1 / (M : ℝ)) ^ B := by
    let inBlock (j : Fin (c₀ * B)) : Prop := k.val * B ≤ j.val ∧ j.val < (k.val + 1) * B
    have hblock_card : (Finset.univ.filter inBlock).card = B := by
      refine Eq.trans ?_ (by simp : (Finset.univ : Finset (Fin B)).card = B)
      refine Finset.card_bij
        (fun (j : Fin (c₀ * B)) hj => (⟨j.val - k.val * B, by
          have h := (Finset.mem_filter.mp hj).2; dsimp only [inBlock] at h
          rw [Nat.add_mul, Nat.one_mul] at h; omega⟩ : Fin B))
        (fun _ _ => Finset.mem_univ _)
        (fun j₁ hj₁ j₂ hj₂ h => by
          have h1 := (Finset.mem_filter.mp hj₁).2
          have h2 := (Finset.mem_filter.mp hj₂).2
          have hv := congrArg Fin.val h; dsimp only at hv
          exact Fin.ext (by omega))
        (fun (r : Fin B) _ => ⟨⟨k.val * B + r.val, hidx_lt k r⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            dsimp only [inBlock]; rw [Nat.add_mul, Nat.one_mul]; have := r.isLt; omega⟩,
          Fin.ext (by simp)⟩)
    have hcard_nat : (blockMiss k x).card = (M - 1) ^ B * M ^ (c₀ * B - B) := by
      have hset : blockMiss k x =
          Fintype.piFinset fun j : Fin (c₀ * B) =>
            if inBlock j then Finset.univ.erase x else Finset.univ := by
        ext s
        simp only [blockMiss, Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
        constructor
        · intro hall j
          split_ifs with hjb
          · refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
            have hjr : j.val - k.val * B < B := by
              dsimp only [inBlock] at hjb; rw [Nat.add_mul, Nat.one_mul] at hjb; omega
            have hjeq : (⟨k.val * B + (j.val - k.val * B), hidx_lt k ⟨j.val - k.val * B, hjr⟩⟩ :
                Fin (c₀ * B)) = j :=
              Fin.ext (by dsimp only [inBlock] at hjb; dsimp only; omega)
            simpa [hjeq] using hall ⟨j.val - k.val * B, hjr⟩
          · exact Finset.mem_univ _
        · intro hall r
          have hjb : inBlock ⟨k.val * B + r.val, hidx_lt k r⟩ := by
            dsimp only [inBlock]; rw [Nat.add_mul, Nat.one_mul]; have := r.isLt; omega
          have hmem := hall ⟨k.val * B + r.val, hidx_lt k r⟩
          rw [ite_eq_left_of_eq_true _ _ (eq_true hjb)] at hmem
          exact (Finset.mem_erase.mp hmem).1
      rw [hset, Fintype.card_piFinset]
      have hprod : (∏ j : Fin (c₀ * B),
          (if inBlock j then (Finset.univ.erase x).card else (Finset.univ : Finset (Fin M)).card)) =
          (M - 1) ^ (Finset.univ.filter inBlock).card *
            M ^ (Finset.univ.filter fun j => ¬ inBlock j).card := by
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ inBlock]
        congr 1
        · calc ∏ j ∈ Finset.univ.filter inBlock, _
              = ∏ _j ∈ Finset.univ.filter inBlock, (M - 1) :=
                Finset.prod_congr rfl fun j hj => by
                  rw [ite_eq_left_of_eq_true _ _ (eq_true (Finset.mem_filter.mp hj).2),
                    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
                      Fintype.card_fin]
            _ = (M - 1) ^ (Finset.univ.filter inBlock).card := by rw [Finset.prod_const]
        · calc ∏ j ∈ Finset.univ.filter (fun j => ¬ inBlock j), _
              = ∏ _j ∈ Finset.univ.filter (fun j => ¬ inBlock j), M :=
                Finset.prod_congr rfl fun j hj => by
                  rw [ite_eq_right_of_eq_false _ _ (eq_false (Finset.mem_filter.mp hj).2),
                    Finset.card_univ, Fintype.card_fin]
            _ = M ^ (Finset.univ.filter fun j => ¬ inBlock j).card := by rw [Finset.prod_const]
      have hcomp : (Finset.univ.filter fun j => ¬ inBlock j).card = c₀ * B - B := by
        have hsum := card_filter_add_not (Finset.univ : Finset (Fin (c₀ * B))) inBlock
        rw [hblock_card, Finset.card_univ, Fintype.card_fin] at hsum
        omega
      have hite (j : Fin (c₀ * B)) :
          (if inBlock j then Finset.univ.erase x else Finset.univ).card =
            if inBlock j then (Finset.univ.erase x).card
            else (Finset.univ : Finset (Fin M)).card := by
        split_ifs <;> rfl
      simp_rw [hite]
      rw [hprod, hblock_card, hcomp]
    rw [hcard_nat]
    have hBle : B ≤ c₀ * B := by
      have hc0 : 1 ≤ c₀ := Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 k)
      calc B = 1 * B := (one_mul B).symm
        _ ≤ c₀ * B := Nat.mul_le_mul_right B hc0
    have hpow_split : (M : ℝ) ^ (c₀ * B) = (M : ℝ) ^ B * (M : ℝ) ^ (c₀ * B - B) := by
      rw [← pow_add, Nat.add_sub_of_le hBle]
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_sub hM, Nat.cast_one, hpow_split,
      mul_div_mul_right _ _ (ne_of_gt (pow_pos hMr _)), ← div_pow, sub_div,
      div_self (ne_of_gt hMr)]
  calc ((Finset.univ.filter fun s : Fin (c₀ * B) → Fin M =>
          ∃ x : Fin M, (Finset.univ.filter fun j : Fin (c₀ * B) => s j = x).card < c₀).card : ℝ) /
        ((M : ℝ) ^ (c₀ * B))
      ≤ ((Finset.univ.biUnion fun p : Fin c₀ × Fin M => blockMiss p.1 p.2).card : ℝ) /
          ((M : ℝ) ^ (c₀ * B)) :=
        div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub)) hpow_pos.le
    _ ≤ (∑ p : Fin c₀ × Fin M, ((blockMiss p.1 p.2).card : ℝ)) / ((M : ℝ) ^ (c₀ * B)) :=
        div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_biUnion_le) hpow_pos.le
    _ = ∑ p : Fin c₀ × Fin M, ((blockMiss p.1 p.2).card : ℝ) / ((M : ℝ) ^ (c₀ * B)) := by
        simp_rw [div_eq_mul_inv, Finset.sum_mul]
    _ = (c₀ : ℝ) * (M : ℝ) * (1 - 1 / (M : ℝ)) ^ B := by
        simp_rw [hmiss_card, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
          Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]

/-- Exponential decay bound `(1 - 1 / M) ^ (M * k) ≤ (1 / 2) ^ k` for `M ≥ 1`, via
`1 - x ≤ exp (-x)` and `exp (-1) ≤ 1 / 2` (using `e ≥ 2`). -/
theorem one_sub_inv_pow_mul_le {M k : ℕ} (hM : 1 ≤ M) :
    (1 - 1 / (M : ℝ)) ^ (M * k) ≤ (1 / 2 : ℝ) ^ k := by
  have hMr : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have h1 : 0 ≤ 1 - 1 / (M : ℝ) := by
    rw [sub_nonneg, div_le_one hMr]; exact_mod_cast hM
  have h2 : 1 - 1 / (M : ℝ) ≤ Real.exp (-(1 / (M : ℝ))) := by
    have := Real.add_one_le_exp (-(1 / (M : ℝ)))
    linarith
  have hMpow : (1 - 1 / (M : ℝ)) ^ M ≤ 1 / 2 := by
    calc (1 - 1 / (M : ℝ)) ^ M
        ≤ (Real.exp (-(1 / (M : ℝ)))) ^ M := pow_le_pow_left₀ h1 h2 M
      _ = Real.exp ((M : ℝ) * (-(1 / (M : ℝ)))) := by rw [← Real.exp_nat_mul]
      _ = Real.exp (-1) := by congr 1; field_simp
      _ ≤ 1 / 2 := by
          rw [Real.exp_neg, inv_eq_one_div]
          have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          exact one_div_le_one_div_of_le (by norm_num) he2
  rw [pow_mul]
  exact pow_le_pow_left₀ (pow_nonneg h1 M) hMpow k

end Papers.arxiv_2403_02543
