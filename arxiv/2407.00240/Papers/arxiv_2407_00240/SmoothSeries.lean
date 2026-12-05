module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Rebecca Morrison and Estelle Basor, "Exact mean and covariance formulas after diagonal
   transformations of a multivariate normal", arXiv:2407.00240 (v1),
   https://arxiv.org/abs/2407.00240v1. Original paper copyright (c) 2024 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement
   by the original authors is implied. See README.md. -/

public import Papers.arxiv_2407_00240.Defs
public import Papers.arxiv_2407_00240.SmoothMoments

import PaperLib.Order.Partition.Pairing
import PaperLib.Probability.Moments.Isserlis
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Tactic.LinearCombination
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Section 3 (Part II): Wick's Formula, Main Series Theorem, and Smooth Examples

This module formalizes the second half of Section 3 of *Exact mean and covariance formulas after
diagonal transformations of a multivariate normal*:

1. **Wick / Isserlis bivariate mixed moments** `(\ref{eq:wicks})`: two-term recurrence via
   `PaperLib.Probability.Moments.Isserlis` and exact finite sum closed form.
2. **Theorem `\ref{main.th}`**: power series expansion
   `τ_{ij} = ∑_{k ≥ 1} G_{kij}(1/2) σ_{ij}^k / k!` for all `i, j` (including `i = j`
   and singular `S.PosSemidef`), together with `HasLaw` transport.
3. **Section 3 examples**: `\ref{ex:cos-mean}`, `\ref{ex:cos}`, and `f(x) = x^3 + x^2 + x`.

## Main declarations

* `integral_pow_mul_pow_multivariateGaussian_recurrence`,
  `integral_pow_mul_pow_multivariateGaussian_eq_triple`,
  `integral_pow_mul_pow_multivariateGaussian_eq_wicks`:
  Isserlis recurrence and Eq. `(\ref{eq:wicks})`.
* `summable_smoothG_mul_pow_div_factorial`, `transformedCovPair_eq_tsum_smoothG`,
  `HasLaw.cov_comp_eq_tsum_smoothG`: Theorem `\ref{main.th}`.
* `smoothF_cos`, `transformedMean_cos`, `transformedCovPair_cos_eq`:
  Examples `\ref{ex:cos-mean}` and `\ref{ex:cos}`.
* `hasSmoothTaylor_cubicFn`, `smoothF_cubicFn`, `transformedMean_cubicFn`,
  `transformedCovPair_cubicFn`, `transformedCovPair_cubicFn_self`:
  Section 3 polynomial example `f(x) = x^3 + x^2 + x`.

## Source correspondence (`paper.tex`)

* Section 3 (Eq. `(\ref{eq:wicks})`, Theorem `\ref{main.th}`, Examples `\ref{ex:cos-mean}`,
  `\ref{ex:cos}`, `x^3 + x^2 + x`): all main declarations above.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators Nat NNReal Topology

namespace Papers.arxiv_2407_00240

/-! ### 1. Wick / Isserlis Formula `(\ref{eq:wicks})` for `E[X_i^p X_j^q]` -/

private lemma sum_isPairing_map_union_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (i j : ι) {p₁ q₁ p₂ q₂ : ℕ}
    {sL : Finset (Fin p₁)} {sR : Finset (Fin q₁)} (hsL : sL.card = p₂) (hsR : sR.card = q₂) :
    (∑ Q ∈ Finset.univ.filter (fun Q :
        Finpartition (sL.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
          sR.map ⟨Sum.inr, Sum.inr_injective⟩) ↦ Q.IsPairing),
      ∏ C ∈ Q.parts, pairBlockWeight (fun u v : Fin p₁ ⊕ Fin q₁ ↦
        S (Sum.elim (fun _ ↦ i) (fun _ ↦ j) u)
          (Sum.elim (fun _ ↦ i) (fun _ ↦ j) v)) C) =
      ∫ x : EuclideanSpace ℝ ι, x i ^ p₂ * x j ^ q₂ ∂(multivariateGaussian 0 S) := by
  have hsymm : ∀ u v : ι, S u v = S v u := fun u v ↦ by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hS.isHermitian v) u
  let eL : sL ≃ Fin p₂ := sL.equivFin.trans (finCongr hsL)
  let eR : sR ≃ Fin q₂ := sR.equivFin.trans (finCongr hsR)
  let s : Finset (Fin p₁ ⊕ Fin q₁) :=
    sL.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ sR.map ⟨Sum.inr, Sum.inr_injective⟩
  let e : s ≃ (Finset.univ : Finset (Fin p₂ ⊕ Fin q₂)) :=
    { toFun u := match h : u.1 with
        | Sum.inl x =>
          ⟨Sum.inl (eL ⟨x, by
            have hu := u.2
            simpa [s, h] using hu⟩), Finset.mem_univ _⟩
        | Sum.inr y =>
          ⟨Sum.inr (eR ⟨y, by
            have hu := u.2
            simpa [s, h] using hu⟩), Finset.mem_univ _⟩
      invFun v := match h : v.1 with
        | Sum.inl x => ⟨Sum.inl (eL.symm x).1, by simp [s, (eL.symm x).2]⟩
        | Sum.inr y => ⟨Sum.inr (eR.symm y).1, by simp [s, (eR.symm y).2]⟩
      left_inv u := by obtain ⟨u, hu⟩ := u; cases u <;> simp
      right_inv v := by obtain ⟨v, hv⟩ := v; cases v <;> simp }
  let idx₁ : Fin p₁ ⊕ Fin q₁ → ι := Sum.elim (fun _ ↦ i) (fun _ ↦ j)
  let idx₂ : Fin p₂ ⊕ Fin q₂ → ι := Sum.elim (fun _ ↦ i) (fun _ ↦ j)
  have htr := sum_isPairing_pairBlockWeight_equiv e
    (K₁ := fun u v ↦ S (idx₁ u) (idx₁ v)) (K₂ := fun u v ↦ S (idx₂ u) (idx₂ v))
    (fun u v ↦ hsymm _ _) (fun u v ↦ hsymm _ _) fun u v _ ↦ by
      obtain ⟨u, hu⟩ := u; obtain ⟨v, hv⟩ := v; cases u <;> cases v <;> rfl
  rw [htr, ← integral_prod_eval_multivariateGaussian_zero hS
    (Finset.univ : Finset (Fin p₂ ⊕ Fin q₂)) idx₂]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [Fintype.prod_sum_type]
  simp only [idx₂, Sum.elim_inl, Sum.elim_inr, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

private lemma sum_isPairing_erase_inl_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (i j : ι) (p q : ℕ)
    (a : Fin (p + 2)) (ha : a ≠ 0) :
    (∑ Q ∈ Finset.univ.filter (fun Q :
        Finpartition (((Finset.univ : Finset (Fin (p + 2) ⊕ Fin q)).erase (Sum.inl 0)).erase
          (Sum.inl a)) ↦ Q.IsPairing),
      ∏ C ∈ Q.parts, pairBlockWeight (fun u v : Fin (p + 2) ⊕ Fin q ↦
        S (Sum.elim (fun _ ↦ i) (fun _ ↦ j) u)
          (Sum.elim (fun _ ↦ i) (fun _ ↦ j) v)) C) =
      ∫ x : EuclideanSpace ℝ ι, x i ^ p * x j ^ q ∂(multivariateGaussian 0 S) := by
  have hsL : ((Finset.univ.erase (0 : Fin (p + 2))).erase a).card = p := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨ha, Finset.mem_univ a⟩),
      Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_fin]; omega
  have heq : (((Finset.univ : Finset (Fin (p + 2) ⊕ Fin q)).erase (Sum.inl 0)).erase (Sum.inl a)) =
      ((Finset.univ.erase (0 : Fin (p + 2))).erase a).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
        (Finset.univ : Finset (Fin q)).map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext u; cases u with
    | inl x => simp [Finset.mem_erase, eq_comm]
    | inr y => simp
  have h := sum_isPairing_map_union_eq hS i j hsL (Finset.card_fin q)
  rw [← heq] at h
  exact h

private lemma sum_isPairing_erase_inr_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (i j : ι) (p q : ℕ) (b : Fin (q + 1)) :
    (∑ Q ∈ Finset.univ.filter (fun Q :
        Finpartition (((Finset.univ : Finset (Fin (p + 1) ⊕ Fin (q + 1))).erase (Sum.inl 0)).erase
          (Sum.inr b)) ↦ Q.IsPairing),
      ∏ C ∈ Q.parts, pairBlockWeight (fun u v : Fin (p + 1) ⊕ Fin (q + 1) ↦
        S (Sum.elim (fun _ ↦ i) (fun _ ↦ j) u)
          (Sum.elim (fun _ ↦ i) (fun _ ↦ j) v)) C) =
      ∫ x : EuclideanSpace ℝ ι, x i ^ p * x j ^ q ∂(multivariateGaussian 0 S) := by
  have hsL : (Finset.univ.erase (0 : Fin (p + 1))).card = p := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_fin]; omega
  have hsR : (Finset.univ.erase b).card = q := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_fin]; omega
  have heq : (((Finset.univ : Finset (Fin (p + 1) ⊕ Fin (q + 1))).erase (Sum.inl 0)).erase
        (Sum.inr b)) =
      (Finset.univ.erase (0 : Fin (p + 1))).map ⟨Sum.inl, Sum.inl_injective⟩ ∪
        (Finset.univ.erase b).map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext u; cases u with
    | inl x => simp [Finset.mem_erase]
    | inr y => simp [Finset.mem_erase, eq_comm]
  have h := sum_isPairing_map_union_eq hS i j hsL hsR
  rw [← heq] at h
  exact h

private lemma recurrence_left_sum_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (i j : ι) (p q : ℕ) :
    let K := fun u v : Fin (p + 1) ⊕ Fin q ↦
      S (Sum.elim (fun _ ↦ i) (fun _ ↦ j) u) (Sum.elim (fun _ ↦ i) (fun _ ↦ j) v)
    (∑ y ∈ (Finset.univ.erase (0 : Fin (p + 1))).map ⟨Sum.inl, Sum.inl_injective⟩,
        pairBlockWeight K {Sum.inl 0, y} *
          ∑ Q ∈ Finset.univ.filter (fun Q : Finpartition
              (((Finset.univ : Finset (Fin (p + 1) ⊕ Fin q)).erase (Sum.inl 0)).erase y) ↦
                Q.IsPairing), ∏ C ∈ Q.parts, pairBlockWeight K C) =
      (p : ℝ) * S i i *
        ∫ x : EuclideanSpace ℝ ι, x i ^ (p - 1) * x j ^ q ∂(multivariateGaussian 0 S) := by
  have hsymm : ∀ u v : ι, S u v = S v u := fun u v ↦ by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hS.isHermitian v) u
  dsimp only
  cases p with
  | zero =>
    have h0 : (Finset.univ.erase (0 : Fin 1)).map ⟨Sum.inl, Sum.inl_injective⟩ =
        (∅ : Finset (Fin 1 ⊕ Fin q)) := by ext y; cases y <;> simp
    rw [h0, Finset.sum_empty]; simp
  | succ p' =>
    rw [Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk]
    have hterm : ∀ a ∈ (Finset.univ.erase (0 : Fin (p' + 2))),
        pairBlockWeight (fun u v : Fin (p' + 2) ⊕ Fin q ↦
            S (Sum.elim (fun _ ↦ i) (fun _ ↦ j) u) (Sum.elim (fun _ ↦ i) (fun _ ↦ j) v))
            {Sum.inl 0, Sum.inl a} *
          (∑ Q ∈ Finset.univ.filter (fun Q : Finpartition
              (((Finset.univ : Finset (Fin (p' + 2) ⊕ Fin q)).erase (Sum.inl 0)).erase
                (Sum.inl a)) ↦ Q.IsPairing),
            ∏ C ∈ Q.parts, pairBlockWeight (fun u v : Fin (p' + 2) ⊕ Fin q ↦
              S (Sum.elim (fun _ ↦ i) (fun _ ↦ j) u) (Sum.elim (fun _ ↦ i) (fun _ ↦ j) v)) C) =
          S i i * ∫ x : EuclideanSpace ℝ ι, x i ^ p' * x j ^ q ∂(multivariateGaussian 0 S) := by
      intro a ha
      have hne : (Sum.inl (0 : Fin (p' + 2)) : Fin (p' + 2) ⊕ Fin q) ≠ Sum.inl a := by
        intro h; exact (Finset.mem_erase.mp ha).1 (Sum.inl.inj h).symm
      rw [pairBlockWeight_pair hne (hsymm _ _),
        sum_isPairing_erase_inl_eq hS i j p' q a (Finset.mem_erase.mp ha).1]
      simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_fin, nsmul_eq_mul]
    simp [mul_assoc]

private lemma recurrence_right_sum_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (i j : ι) (p q : ℕ) :
    let K := fun u v : Fin (p + 1) ⊕ Fin q ↦
      S (Sum.elim (fun _ ↦ i) (fun _ ↦ j) u) (Sum.elim (fun _ ↦ i) (fun _ ↦ j) v)
    (∑ y ∈ (Finset.univ : Finset (Fin q)).map ⟨Sum.inr, Sum.inr_injective⟩,
        pairBlockWeight K {Sum.inl 0, y} *
          ∑ Q ∈ Finset.univ.filter (fun Q : Finpartition
              (((Finset.univ : Finset (Fin (p + 1) ⊕ Fin q)).erase (Sum.inl 0)).erase y) ↦
                Q.IsPairing), ∏ C ∈ Q.parts, pairBlockWeight K C) =
      (q : ℝ) * S i j *
        ∫ x : EuclideanSpace ℝ ι, x i ^ p * x j ^ (q - 1) ∂(multivariateGaussian 0 S) := by
  have hsymm : ∀ u v : ι, S u v = S v u := fun u v ↦ by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hS.isHermitian v) u
  dsimp only
  cases q with
  | zero =>
    have h0 : (Finset.univ : Finset (Fin 0)).map ⟨Sum.inr, Sum.inr_injective⟩ =
        (∅ : Finset (Fin (p + 1) ⊕ Fin 0)) := by ext y; simp
    rw [h0, Finset.sum_empty]; simp
  | succ q' =>
    rw [Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk]
    have hterm : ∀ b ∈ (Finset.univ : Finset (Fin (q' + 1))),
        pairBlockWeight (fun u v : Fin (p + 1) ⊕ Fin (q' + 1) ↦
            S (Sum.elim (fun _ ↦ i) (fun _ ↦ j) u) (Sum.elim (fun _ ↦ i) (fun _ ↦ j) v))
            {Sum.inl 0, Sum.inr b} *
          (∑ Q ∈ Finset.univ.filter (fun Q : Finpartition
              (((Finset.univ : Finset (Fin (p + 1) ⊕ Fin (q' + 1))).erase (Sum.inl 0)).erase
                (Sum.inr b)) ↦ Q.IsPairing),
            ∏ C ∈ Q.parts, pairBlockWeight (fun u v : Fin (p + 1) ⊕ Fin (q' + 1) ↦
              S (Sum.elim (fun _ ↦ i) (fun _ ↦ j) u) (Sum.elim (fun _ ↦ i) (fun _ ↦ j) v)) C) =
          S i j * ∫ x : EuclideanSpace ℝ ι, x i ^ p * x j ^ q' ∂(multivariateGaussian 0 S) := by
      intro b _
      have hne : (Sum.inl (0 : Fin (p + 1)) : Fin (p + 1) ⊕ Fin (q' + 1)) ≠ Sum.inr b := by
        intro h; cases h
      rw [pairBlockWeight_pair hne (hsymm _ _),
        sum_isPairing_erase_inr_eq hS i j p q' b]
      simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    simp [mul_assoc]

/-- **Isserlis two-term recurrence** for bivariate Gaussian moments:
`E[X_i^{p+1} X_j^q] = p σ_{ii} E[X_i^{p-1} X_j^q] + q σ_{ij} E[X_i^p X_j^{q-1}]`. -/
theorem integral_pow_mul_pow_multivariateGaussian_recurrence {ι : Type*} [Fintype ι]
    [DecidableEq ι] {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (i j : ι) (p q : ℕ) :
    (∫ x : EuclideanSpace ℝ ι, x i ^ (p + 1) * x j ^ q ∂(multivariateGaussian 0 S)) =
      (p : ℝ) * S i i *
          (∫ x : EuclideanSpace ℝ ι, x i ^ (p - 1) * x j ^ q ∂(multivariateGaussian 0 S)) +
        (q : ℝ) * S i j *
          (∫ x : EuclideanSpace ℝ ι, x i ^ p * x j ^ (q - 1) ∂(multivariateGaussian 0 S)) := by
  have hlhs_int : (∫ x : EuclideanSpace ℝ ι, x i ^ (p + 1) * x j ^ q ∂(multivariateGaussian 0 S)) =
      ∫ x : EuclideanSpace ℝ ι,
        (∏ u : Fin (p + 1) ⊕ Fin q, x (Sum.elim (fun _ ↦ i) (fun _ ↦ j) u))
        ∂(multivariateGaussian 0 S) := by
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [Fintype.prod_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hlhs_int, integral_prod_eval_multivariateGaussian_zero hS
      (Finset.univ : Finset (Fin (p + 1) ⊕ Fin q)) (Sum.elim (fun _ ↦ i) (fun _ ↦ j)),
    Finpartition.sum_filter_isPairing_eq_sum_erase (Finset.mem_univ (Sum.inl (0 : Fin (p + 1))))]
  let sL : Finset (Fin (p + 1) ⊕ Fin q) :=
    (Finset.univ.erase (0 : Fin (p + 1))).map ⟨Sum.inl, Sum.inl_injective⟩
  let sR : Finset (Fin (p + 1) ⊕ Fin q) :=
    (Finset.univ : Finset (Fin q)).map ⟨Sum.inr, Sum.inr_injective⟩
  have hdisj : Disjoint sL sR := by
    rw [Finset.disjoint_left]
    intro y hyL hyR
    simp only [sL, sR, Finset.mem_map, Function.Embedding.coeFn_mk] at hyL hyR
    obtain ⟨_, _, rfl⟩ := hyL; obtain ⟨_, _, h⟩ := hyR; cases h
  have hunion : (Finset.univ : Finset (Fin (p + 1) ⊕ Fin q)).erase (Sum.inl 0) = sL ∪ sR := by
    ext y; cases y with
    | inl a => simp [sL, sR, Finset.mem_erase]
    | inr b => simp [sL, sR]
  conv_lhs => arg 1; rw [hunion]
  rw [Finset.sum_union hdisj, recurrence_left_sum_eq hS i j p q,
    recurrence_right_sum_eq hS i j p q]

private def wickTerm (p q k : ℕ) (v₁ c v₂ : ℝ) : ℝ :=
  if k ≤ p ∧ k ≤ q ∧ Even (p - k) ∧ Even (q - k) then
    ((p.factorial : ℝ) * (q.factorial : ℝ)) /
      ((k.factorial : ℝ) * (2 : ℝ) ^ ((p - k) / 2) * (((p - k) / 2).factorial : ℝ) *
        (2 : ℝ) ^ ((q - k) / 2) * (((q - k) / 2).factorial : ℝ)) *
      v₁ ^ ((p - k) / 2) * c ^ k * v₂ ^ ((q - k) / 2)
  else 0

private lemma wickTerm_of_pos {p q k : ℕ}
    (h : k ≤ p ∧ k ≤ q ∧ Even (p - k) ∧ Even (q - k)) (v₁ c v₂ : ℝ) :
    wickTerm p q k v₁ c v₂ =
      ((p.factorial : ℝ) * (q.factorial : ℝ)) /
        ((k.factorial : ℝ) * (2 : ℝ) ^ ((p - k) / 2) * (((p - k) / 2).factorial : ℝ) *
          (2 : ℝ) ^ ((q - k) / 2) * (((q - k) / 2).factorial : ℝ)) *
        v₁ ^ ((p - k) / 2) * c ^ k * v₂ ^ ((q - k) / 2) :=
  ite_eq_left_iff.mpr fun hn ↦ False.elim (hn h)

private lemma wickTerm_of_neg {p q k : ℕ}
    (h : ¬ (k ≤ p ∧ k ≤ q ∧ Even (p - k) ∧ Even (q - k))) (v₁ c v₂ : ℝ) :
    wickTerm p q k v₁ c v₂ = 0 :=
  ite_eq_right_iff.mpr fun hp ↦ False.elim (h hp)

private lemma wickTerm_step {p q k : ℕ} (v₁ c v₂ : ℝ) :
    wickTerm (p + 1) q k v₁ c v₂ =
      (p : ℝ) * v₁ * wickTerm (p - 1) q k v₁ c v₂ +
        if k = 0 then 0 else (q : ℝ) * c * wickTerm p (q - 1) (k - 1) v₁ c v₂ := by
  by_cases hcond : k ≤ p + 1 ∧ k ≤ q ∧ Even (p + 1 - k) ∧ Even (q - k)
  · obtain ⟨hkp, hkq, hevp, hevq⟩ := hcond
    have hsplit_nat : ((p + 1 : ℕ) : ℝ) = (2 * (((p + 1 - k) / 2 : ℕ) : ℝ)) + (k : ℝ) := by
      obtain ⟨m, hm⟩ := hevp
      exact_mod_cast (by omega : p + 1 = 2 * ((p + 1 - k) / 2) + k)
    have hfirst : (2 * (((p + 1 - k) / 2 : ℕ) : ℝ) * (p.factorial : ℝ) * (q.factorial : ℝ)) /
        ((k.factorial : ℝ) * (2 : ℝ) ^ ((p + 1 - k) / 2) * (((p + 1 - k) / 2).factorial : ℝ) *
          (2 : ℝ) ^ ((q - k) / 2) * (((q - k) / 2).factorial : ℝ)) *
        v₁ ^ ((p + 1 - k) / 2) * c ^ k * v₂ ^ ((q - k) / 2) =
        (p : ℝ) * v₁ * wickTerm (p - 1) q k v₁ c v₂ := by
      by_cases hm0 : (p + 1 - k) / 2 = 0
      · have hk_eq : k = p + 1 := by obtain ⟨m, hm⟩ := hevp; omega
        have hk_not : ¬ (k ≤ p - 1 ∧ k ≤ q ∧ Even (p - 1 - k) ∧ Even (q - k)) := by omega
        rw [hm0, wickTerm_of_neg hk_not]
        simp
      · have hkp_prev : k ≤ p - 1 := by obtain ⟨m, hm⟩ := hevp; omega
        have hevp_prev : Even (p - 1 - k) := by obtain ⟨m, hm⟩ := hevp; exact ⟨m - 1, by omega⟩
        have hsub : (p + 1 - k) / 2 = (p - 1 - k) / 2 + 1 := by omega
        have hfacp : (p.factorial : ℝ) = (p : ℝ) * ((p - 1).factorial : ℝ) := by
          exact_mod_cast (Nat.mul_factorial_pred (by omega : p ≠ 0)).symm
        have hfacm : (((p - 1 - k) / 2 + 1).factorial : ℝ) =
            ((((p - 1 - k) / 2 : ℕ) : ℝ) + 1) * (((p - 1 - k) / 2).factorial : ℝ) := by
          rw [Nat.factorial_succ]; push_cast; ring
        have hden : (k.factorial : ℝ) * (2 : ℝ) ^ ((p - 1 - k) / 2) *
            (((p - 1 - k) / 2).factorial : ℝ) * (2 : ℝ) ^ ((q - k) / 2) *
            (((q - k) / 2).factorial : ℝ) ≠ 0 := by positivity
        have hdenm : (((p - 1 - k) / 2 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
        rw [wickTerm_of_pos ⟨hkp_prev, hkq, hevp_prev, hevq⟩]
        simp only [hsub, Nat.cast_add, Nat.cast_one, pow_succ, hfacp, hfacm]
        field_simp [hden, hdenm]
    have hsecond : ((k : ℝ) * (p.factorial : ℝ) * (q.factorial : ℝ)) /
        ((k.factorial : ℝ) * (2 : ℝ) ^ ((p + 1 - k) / 2) * (((p + 1 - k) / 2).factorial : ℝ) *
          (2 : ℝ) ^ ((q - k) / 2) * (((q - k) / 2).factorial : ℝ)) *
        v₁ ^ ((p + 1 - k) / 2) * c ^ k * v₂ ^ ((q - k) / 2) =
        if k = 0 then 0 else (q : ℝ) * c * wickTerm p (q - 1) (k - 1) v₁ c v₂ := by
      cases k with
      | zero => simp
      | succ r =>
        have hrp : r ≤ p := by omega
        have hrq : r ≤ q - 1 := by omega
        have hevp_r : Even (p - r) := by rwa [← show p + 1 - (r + 1) = p - r by omega]
        have hevq_r : Even (q - 1 - r) := by rwa [← show q - (r + 1) = q - 1 - r by omega]
        have hsubp : (p + 1 - (r + 1)) / 2 = (p - r) / 2 := by congr 1; omega
        have hsubq : (q - (r + 1)) / 2 = (q - 1 - r) / 2 := by congr 1; omega
        have hfacq : (q.factorial : ℝ) = (q : ℝ) * ((q - 1).factorial : ℝ) := by
          exact_mod_cast (Nat.mul_factorial_pred (by omega : q ≠ 0)).symm
        have hfacr : (((r + 1).factorial : ℕ) : ℝ) = ((r : ℝ) + 1) * (r.factorial : ℝ) := by
          rw [Nat.factorial_succ]; push_cast; ring
        have hden : (r.factorial : ℝ) * (2 : ℝ) ^ ((p - r) / 2) *
            (((p - r) / 2).factorial : ℝ) * (2 : ℝ) ^ ((q - 1 - r) / 2) *
            (((q - 1 - r) / 2).factorial : ℝ) ≠ 0 := by positivity
        have hr1 : (r : ℝ) + 1 ≠ 0 := by positivity
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        rw [wickTerm_of_pos ⟨hrp, hrq, hevp_r, hevq_r⟩]
        simp only [hsubp, hsubq, hfacq, hfacr, pow_succ]
        push_cast
        field_simp [hden, hr1]
    rw [wickTerm_of_pos ⟨hkp, hkq, hevp, hevq⟩, Nat.factorial_succ, Nat.cast_mul, hsplit_nat]
    calc ((2 * (((p + 1 - k) / 2 : ℕ) : ℝ) + (k : ℝ)) * (p.factorial : ℝ) * (q.factorial : ℝ)) /
          ((k.factorial : ℝ) * (2 : ℝ) ^ ((p + 1 - k) / 2) * (((p + 1 - k) / 2).factorial : ℝ) *
            (2 : ℝ) ^ ((q - k) / 2) * (((q - k) / 2).factorial : ℝ)) *
          v₁ ^ ((p + 1 - k) / 2) * c ^ k * v₂ ^ ((q - k) / 2)
        = (2 * (((p + 1 - k) / 2 : ℕ) : ℝ) * (p.factorial : ℝ) * (q.factorial : ℝ)) /
            ((k.factorial : ℝ) * (2 : ℝ) ^ ((p + 1 - k) / 2) * (((p + 1 - k) / 2).factorial : ℝ) *
              (2 : ℝ) ^ ((q - k) / 2) * (((q - k) / 2).factorial : ℝ)) *
            v₁ ^ ((p + 1 - k) / 2) * c ^ k * v₂ ^ ((q - k) / 2) +
          ((k : ℝ) * (p.factorial : ℝ) * (q.factorial : ℝ)) /
            ((k.factorial : ℝ) * (2 : ℝ) ^ ((p + 1 - k) / 2) * (((p + 1 - k) / 2).factorial : ℝ) *
              (2 : ℝ) ^ ((q - k) / 2) * (((q - k) / 2).factorial : ℝ)) *
            v₁ ^ ((p + 1 - k) / 2) * c ^ k * v₂ ^ ((q - k) / 2) := by ring
      _ = _ := by rw [hfirst, hsecond]
  · cases p with
    | zero =>
      rw [wickTerm_of_neg hcond]
      simp only [Nat.cast_zero, zero_mul, zero_add]
      split_ifs with hk0
      · rfl
      · cases q with
        | zero => simp
        | succ q' =>
          have hk2 : ¬ (k - 1 ≤ 0 ∧ k - 1 ≤ q' ∧ Even (0 - (k - 1)) ∧ Even (q' - (k - 1))) := by
            intro h
            have hk1 : k = 1 := by omega
            apply hcond
            refine ⟨by omega, by omega, ?_, ?_⟩
            · rw [hk1]; exact Even.zero
            · have : q' + 1 - k = q' - (k - 1) := by omega
              rw [this]; exact h.2.2.2
          rw [Nat.add_sub_cancel, wickTerm_of_neg hk2, mul_zero]
    | succ p' =>
      have hleft_zero : wickTerm (p' + 1 - 1) q k v₁ c v₂ = 0 := by
        refine wickTerm_of_neg (v₁ := v₁) (c := c) (v₂ := v₂) fun hk1 ↦ hcond ?_
        obtain ⟨m, hm⟩ := hk1.2.2.1
        exact ⟨by omega, hk1.2.1, ⟨m + 1, by omega⟩, hk1.2.2.2⟩
      have hright_zero :
          (if k = 0 then 0 else (q : ℝ) * c * wickTerm (p' + 1) (q - 1) (k - 1) v₁ c v₂) = 0 := by
        split_ifs with hk0
        · rfl
        · cases q with
          | zero => simp
          | succ q' =>
            have hk2 : ¬ (k - 1 ≤ p' + 1 ∧ k - 1 ≤ q' ∧
                Even (p' + 1 - (k - 1)) ∧ Even (q' - (k - 1))) := by
              intro h
              apply hcond
              refine ⟨by omega, by omega, ?_, ?_⟩
              · have : p' + 1 + 1 - k = p' + 1 - (k - 1) := by omega
                rw [this]; exact h.2.2.1
              · have : q' + 1 - k = q' - (k - 1) := by omega
                rw [this]; exact h.2.2.2
            rw [Nat.add_sub_cancel, wickTerm_of_neg hk2, mul_zero]
      rw [wickTerm_of_neg hcond, hleft_zero, hright_zero]
      simp

private lemma integral_pow_mul_pow_eq_sum_wickTerm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (i j : ι) :
    ∀ p q : ℕ,
      ∫ x : EuclideanSpace ℝ ι, x i ^ p * x j ^ q ∂(multivariateGaussian 0 S) =
        ∑ k ∈ Finset.range (min p q + 1), wickTerm p q k (S i i) (S i j) (S j j) := by
  intro p
  induction p using Nat.strong_induction_on with
  | ind p ih =>
    intro q
    cases p with
    | zero =>
      simp only [pow_zero, one_mul, Nat.zero_min, zero_add, Finset.range_one,
        Finset.sum_singleton, integral_eval_pow_multivariateGaussian hS j q, wickTerm, le_refl,
        Nat.zero_le, tsub_zero, Even.zero, true_and, Nat.factorial_zero, Nat.cast_one,
        Nat.zero_div, mul_one, one_mul]
      by_cases hq : Even q
      · simp only [hq, ↓reduceIte]
        obtain ⟨n, rfl⟩ := hq
        rw [← two_mul n, Nat.mul_div_right n two_pos]
        have hdf := doubleFactorial_two_mul_sub_one_div_factorial n
        have hfac_ne : ((2 * n).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (2 * n).factorial_ne_zero
        rw [div_eq_iff hfac_ne] at hdf
        rw [hdf, div_eq_inv_mul]
        ring
      · simp only [hq, ↓reduceIte]
    | succ p' =>
      rw [integral_pow_mul_pow_multivariateGaussian_recurrence hS i j p' q,
        ih (p' - 1) (by omega) q, ih p' (by omega) (q - 1)]
      have hpad₁ : ∑ k ∈ Finset.range (min (p' + 1) q + 1),
            wickTerm (p' + 1) q k (S i i) (S i j) (S j j) =
          ∑ k ∈ Finset.range (p' + 2), wickTerm (p' + 1) q k (S i i) (S i j) (S j j) := by
        refine Finset.sum_subset (Finset.range_mono (by omega)) fun k hk hnot ↦ ?_
        rw [Finset.mem_range] at hk hnot
        exact wickTerm_of_neg (fun h ↦ by omega) _ _ _
      have hpad₂ : ∑ k ∈ Finset.range (min (p' - 1) q + 1),
            wickTerm (p' - 1) q k (S i i) (S i j) (S j j) =
          ∑ k ∈ Finset.range (p' + 2), wickTerm (p' - 1) q k (S i i) (S i j) (S j j) := by
        refine Finset.sum_subset (Finset.range_mono (by omega)) fun k hk hnot ↦ ?_
        rw [Finset.mem_range] at hk hnot
        exact wickTerm_of_neg (fun h ↦ by omega) _ _ _
      have hpad₃ : ∑ k ∈ Finset.range (min p' (q - 1) + 1),
            wickTerm p' (q - 1) k (S i i) (S i j) (S j j) =
          ∑ k ∈ Finset.range (p' + 1), wickTerm p' (q - 1) k (S i i) (S i j) (S j j) := by
        refine Finset.sum_subset (Finset.range_mono (by omega)) fun k hk hnot ↦ ?_
        rw [Finset.mem_range] at hk hnot
        exact wickTerm_of_neg (fun h ↦ by omega) _ _ _
      rw [hpad₁, hpad₂, hpad₃]
      have hrew : ∑ k ∈ Finset.range (p' + 2), wickTerm (p' + 1) q k (S i i) (S i j) (S j j) =
          ∑ k ∈ Finset.range (p' + 2),
            ((p' : ℝ) * S i i * wickTerm (p' - 1) q k (S i i) (S i j) (S j j) +
              if k = 0 then 0
              else (q : ℝ) * S i j * wickTerm p' (q - 1) (k - 1) (S i i) (S i j) (S j j)) :=
        Finset.sum_congr rfl fun k _ ↦ wickTerm_step (S i i) (S i j) (S j j)
      have hshift : (∑ k ∈ Finset.range (p' + 2),
            if k = 0 then 0
            else (q : ℝ) * S i j * wickTerm p' (q - 1) (k - 1) (S i i) (S i j) (S j j)) =
          (q : ℝ) * S i j * ∑ k ∈ Finset.range (p' + 1),
            wickTerm p' (q - 1) k (S i i) (S i j) (S j j) := by
        rw [Finset.sum_range_succ']
        simp [← Finset.mul_sum]
      rw [hrew, Finset.sum_add_distrib, ← Finset.mul_sum, hshift]

/-- Triple-index `(k, m, n)` expansion of `E[X_i^p X_j^q]` used in Theorem `\ref{main.th}`. -/
theorem integral_pow_mul_pow_multivariateGaussian_eq_triple {ι : Type*} [Fintype ι]
    [DecidableEq ι] {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (i j : ι) (p q : ℕ) :
    ∫ x : EuclideanSpace ℝ ι, x i ^ p * x j ^ q ∂(multivariateGaussian 0 S) =
      ∑ k ∈ (Finset.range (min p q + 1)).filter (fun k ↦ Even (p - k) ∧ Even (q - k)),
        ((p.factorial : ℝ) * (q.factorial : ℝ)) /
          ((k.factorial : ℝ) * (2 : ℝ) ^ ((p - k) / 2) * (((p - k) / 2).factorial : ℝ) *
            (2 : ℝ) ^ ((q - k) / 2) * (((q - k) / 2).factorial : ℝ)) *
          S i i ^ ((p - k) / 2) * S i j ^ k * S j j ^ ((q - k) / 2) := by
  rw [integral_pow_mul_pow_eq_sum_wickTerm hS i j p q, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Finset.mem_range] at hk
  have hle : k ≤ p ∧ k ≤ q := ⟨by omega, by omega⟩
  simp only [wickTerm, hle.1, hle.2, true_and]

/-- **Section 3 Equation `(\ref{eq:wicks})`** (Wick's / Isserlis's formula for bivariate Gaussian
mixed moments `E[X_i^p X_j^q]`): zero when `p + q` is odd, and the exact alternating double-
factorial / binomial sum when `p + q` is even. -/
theorem integral_pow_mul_pow_multivariateGaussian_eq_wicks {ι : Type*} [Fintype ι]
    [DecidableEq ι] {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (i j : ι) (p q : ℕ) :
    ∫ x : EuclideanSpace ℝ ι, x i ^ p * x j ^ q ∂(multivariateGaussian 0 S) =
      if Even (p + q) then
        ∑ k ∈ (Finset.range (p + 1)).filter (fun k ↦ Even (p - k)),
          ((p - k - 1 : ℕ)‼ : ℝ) * (p.choose k : ℝ) * (q.choose k : ℝ) * (k.factorial : ℝ) *
            ((q - k - 1 : ℕ)‼ : ℝ) *
            S i i ^ ((p - k) / 2) * S i j ^ k * S j j ^ ((q - k) / 2)
      else 0 := by
  rw [integral_pow_mul_pow_multivariateGaussian_eq_triple hS i j p q]
  by_cases hpq : Even (p + q)
  · simp only [hpq, ↓reduceIte]
    have hsub : (Finset.range (min p q + 1)).filter (fun k ↦ Even (p - k) ∧ Even (q - k)) ⊆
        (Finset.range (p + 1)).filter (fun k ↦ Even (p - k)) := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
      exact ⟨by omega, hk.2.1⟩
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_range] at hk
      have hkp : k ≤ p := by omega
      have hkq : k ≤ q := by omega
      obtain ⟨m, hm⟩ := hk.2.1
      obtain ⟨n, hn⟩ := hk.2.2
      have hm_div : (p - k) / 2 = m := by omega
      have hn_div : (q - k) / 2 = n := by omega
      have hp_eq : p - k = 2 * m := by omega
      have hq_eq : q - k = 2 * n := by omega
      have hchp : (p.choose k : ℝ) =
          (p.factorial : ℝ) / ((k.factorial : ℝ) * ((2 * m).factorial : ℝ)) := by
        have hnat : p.choose k * (k.factorial * (2 * m).factorial) = p.factorial := by
          rw [← hp_eq, ← mul_assoc]; exact Nat.choose_mul_factorial_mul_factorial hkp
        have hden : (k.factorial : ℝ) * ((2 * m).factorial : ℝ) ≠ 0 := by positivity
        rw [eq_div_iff hden]; exact_mod_cast hnat
      have hchq : (q.choose k : ℝ) =
          (q.factorial : ℝ) / ((k.factorial : ℝ) * ((2 * n).factorial : ℝ)) := by
        have hnat : q.choose k * (k.factorial * (2 * n).factorial) = q.factorial := by
          rw [← hq_eq, ← mul_assoc]; exact Nat.choose_mul_factorial_mul_factorial hkq
        have hden : (k.factorial : ℝ) * ((2 * n).factorial : ℝ) ≠ 0 := by positivity
        rw [eq_div_iff hden]; exact_mod_cast hnat
      have hdfa := doubleFactorial_two_mul_sub_one_div_factorial m
      have hdf_b := doubleFactorial_two_mul_sub_one_div_factorial n
      have hden_k : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
      have hden_2m : ((2 * m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (2 * m).factorial_ne_zero
      have hden_2n : ((2 * n).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (2 * n).factorial_ne_zero
      rw [hm_div, hn_div, hp_eq, hq_eq, hchp, hchq]
      have hcoeff : ((p.factorial : ℝ) * (q.factorial : ℝ)) /
            ((k.factorial : ℝ) * (2 : ℝ) ^ m * (m.factorial : ℝ) *
              (2 : ℝ) ^ n * (n.factorial : ℝ)) =
          ((2 * m - 1 : ℕ)‼ : ℝ) *
            ((p.factorial : ℝ) / ((k.factorial : ℝ) * ((2 * m).factorial : ℝ))) *
            ((q.factorial : ℝ) / ((k.factorial : ℝ) * ((2 * n).factorial : ℝ))) *
            (k.factorial : ℝ) * ((2 * n - 1 : ℕ)‼ : ℝ) := by
        calc ((p.factorial : ℝ) * (q.factorial : ℝ)) /
              ((k.factorial : ℝ) * (2 : ℝ) ^ m * (m.factorial : ℝ) *
                (2 : ℝ) ^ n * (n.factorial : ℝ))
            = (p.factorial : ℝ) * (q.factorial : ℝ) * (k.factorial : ℝ)⁻¹ *
                ((2 : ℝ) ^ m * (m.factorial : ℝ))⁻¹ * ((2 : ℝ) ^ n * (n.factorial : ℝ))⁻¹ := by
              ring
          _ = (p.factorial : ℝ) * (q.factorial : ℝ) * (k.factorial : ℝ)⁻¹ *
                (((2 * m - 1 : ℕ)‼ : ℝ) / ((2 * m).factorial : ℝ)) *
                (((2 * n - 1 : ℕ)‼ : ℝ) / ((2 * n).factorial : ℝ)) := by rw [← hdfa, ← hdf_b]
          _ = _ := by field_simp [hden_k, hden_2m, hden_2n]
      rw [hcoeff]
    · intro k hk hnot
      simp only [Finset.mem_filter, Finset.mem_range] at hk hnot
      have hgt : q < k := by
        by_contra hle
        have hle' : k ≤ q := not_lt.mp hle
        apply hnot
        refine ⟨by omega, hk.2, ?_⟩
        obtain ⟨r, hr⟩ := hpq
        obtain ⟨m, hm⟩ := hk.2
        exact ⟨r - k - m, by omega⟩
      rw [Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero]
      simp
  · simp only [hpq, ↓reduceIte]
    rw [Finset.sum_eq_zero]
    intro k hk
    rw [Finset.mem_filter, Finset.mem_range] at hk
    exfalso; apply hpq
    obtain ⟨m, hm⟩ := hk.2.1
    obtain ⟨n, hn⟩ := hk.2.2
    exact ⟨m + n + k, by omega⟩

/-! ### 2. Main Theorem `\ref{main.th}` -/

/-- Absolute summability of the Section 3 covariance power series
`∑' k, G_{kij}(1/2) σ_{ij}^k / k!` for all `i, j` and every `S` under `HasDerivativeGrowth`. -/
theorem summable_smoothG_mul_pow_div_factorial {ι : Type*}
    (S : Matrix ι ι ℝ) (i j : ι) {f g : ℝ → ℝ} {Cf Kf Cg Kg : ℝ}
    (hf : HasDerivativeGrowth f Cf Kf) (hg : HasDerivativeGrowth g Cg Kg) :
    Summable fun k : ℕ ↦ smoothG k f g (S i i) (S j j) (1 / 2) * S i j ^ k / (k.factorial : ℝ) := by
  have hCf : 0 ≤ Cf := hf.nonneg_const
  have hCg : 0 ≤ Cg := hg.nonneg_const
  let E : ℝ := Real.exp ((max Kf 0 ^ 2 * |S i i| + max Kg 0 ^ 2 * |S j j|) * |(1 / 2 : ℝ)|)
  have hexp : Summable fun k : ℕ ↦
      Cf * Cg * E * ((max Kf 0 * max Kg 0 * |S i j|) ^ k / (k.factorial : ℝ)) :=
    (Real.summable_pow_div_factorial (max Kf 0 * max Kg 0 * |S i j|)).mul_left (Cf * Cg * E)
  refine hexp.of_norm_bounded fun k ↦ ?_
  rw [Real.norm_eq_abs, abs_div, Nat.abs_cast, abs_mul, abs_pow]
  have hG := abs_smoothG_le hf hg k (S i i) (S j j) (1 / 2)
  calc |smoothG k f g (S i i) (S j j) (1 / 2)| * |S i j| ^ k / (k.factorial : ℝ)
      ≤ (Cf * Cg * (max Kf 0 * max Kg 0) ^ k * E) * |S i j| ^ k / (k.factorial : ℝ) := by gcongr
    _ = Cf * Cg * E * ((max Kf 0 * max Kg 0 * |S i j|) ^ k / (k.factorial : ℝ)) := by
        rw [mul_pow]; ring

private def tripleToSigmaWickEquiv :
    ℕ × ℕ × ℕ ≃
      Σ pq : ℕ × ℕ, ↥((Finset.range (min pq.1 pq.2 + 1)).filter
        (fun k ↦ Even (pq.1 - k) ∧ Even (pq.2 - k))) where
  toFun t :=
    ⟨(2 * t.2.1 + t.1, 2 * t.2.2 + t.1),
      ⟨t.1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
        ⟨t.2.1, by omega⟩, ⟨t.2.2, by omega⟩⟩⟩⟩
  invFun s := (s.2.1, (s.1.1 - s.2.1) / 2, (s.1.2 - s.2.1) / 2)
  left_inv t := by ext <;> dsimp <;> omega
  right_inv s := by
    rcases s with ⟨⟨p, q⟩, ⟨k, hk⟩⟩
    simp only [Finset.mem_filter, Finset.mem_range] at hk
    obtain ⟨m, hm⟩ := hk.2.1
    obtain ⟨n, hn⟩ := hk.2.2
    have h1 : 2 * ((p - k) / 2) + k = p := by omega
    have h2 : 2 * ((q - k) / 2) + k = q := by omega
    ext <;> simp [h1, h2]

private def smoothTripleTerm (f g : ℝ → ℝ) (v₁ v₂ c : ℝ) (t : ℕ × ℕ × ℕ) : ℝ :=
  (iteratedDeriv (2 * t.2.1 + t.1) f 0 / (t.2.1.factorial : ℝ) * (v₁ / 2) ^ t.2.1) *
    (iteratedDeriv (2 * t.2.2 + t.1) g 0 / (t.2.2.factorial : ℝ) * (v₂ / 2) ^ t.2.2) *
    (c ^ t.1 / (t.1.factorial : ℝ))

private lemma summable_smoothTripleTerm_abs {f g : ℝ → ℝ} {Cf Kf Cg Kg : ℝ}
    (hf : HasDerivativeGrowth f Cf Kf) (hg : HasDerivativeGrowth g Cg Kg) (v₁ v₂ c : ℝ) :
    Summable fun t : ℕ × ℕ × ℕ ↦ |smoothTripleTerm f g v₁ v₂ c t| := by
  have hCf : 0 ≤ Cf := hf.nonneg_const
  have hCg : 0 ≤ Cg := hg.nonneg_const
  let af : ℝ := max Kf 0 ^ 2 * |v₁ / 2|
  let ag : ℝ := max Kg 0 ^ 2 * |v₂ / 2|
  let ac : ℝ := max Kf 0 * max Kg 0 * |c|
  let g₁ : ℕ → ℝ := fun k ↦ Cf * Cg * (ac ^ k / (k.factorial : ℝ))
  let g₂ : ℕ × ℕ → ℝ := fun mn ↦ (af ^ mn.1 / (mn.1.factorial : ℝ)) *
    (ag ^ mn.2 / (mn.2.factorial : ℝ))
  have hg₁ : Summable g₁ := (Real.summable_pow_div_factorial ac).mul_left (Cf * Cg)
  have haf : Summable fun m : ℕ ↦ af ^ m / (m.factorial : ℝ) := Real.summable_pow_div_factorial af
  have hag : Summable fun n : ℕ ↦ ag ^ n / (n.factorial : ℝ) := Real.summable_pow_div_factorial ag
  have hg₂ : Summable g₂ := haf.mul_of_nonneg hag (fun _ ↦ by positivity) (fun _ ↦ by positivity)
  have hgprod : Summable fun t : ℕ × ℕ × ℕ ↦ g₁ t.1 * g₂ t.2 :=
    hg₁.mul_of_nonneg hg₂ (fun _ ↦ by dsimp only [g₁]; positivity)
      (fun _ ↦ by dsimp only [g₂]; positivity)
  refine hgprod.of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun t ↦ ?_
  have hbf := hf.bound_max (2 * t.2.1 + t.1)
  have hbg := hg.bound_max (2 * t.2.2 + t.1)
  have hpf : (max Kf 0) ^ (2 * t.2.1 + t.1) = (max Kf 0) ^ t.1 * ((max Kf 0) ^ 2) ^ t.2.1 := by
    rw [pow_add, pow_mul, mul_comm]
  have hpg : (max Kg 0) ^ (2 * t.2.2 + t.1) = (max Kg 0) ^ t.1 * ((max Kg 0) ^ 2) ^ t.2.2 := by
    rw [pow_add, pow_mul, mul_comm]
  dsimp only [smoothTripleTerm]
  rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_div, abs_div, abs_div,
    Nat.abs_cast, Nat.abs_cast, Nat.abs_cast, abs_pow, abs_pow, abs_pow]
  calc (|iteratedDeriv (2 * t.2.1 + t.1) f 0| / (t.2.1.factorial : ℝ) * |v₁ / 2| ^ t.2.1) *
        (|iteratedDeriv (2 * t.2.2 + t.1) g 0| / (t.2.2.factorial : ℝ) * |v₂ / 2| ^ t.2.2) *
        (|c| ^ t.1 / (t.1.factorial : ℝ))
      ≤ (Cf * (max Kf 0) ^ (2 * t.2.1 + t.1) / (t.2.1.factorial : ℝ) * |v₁ / 2| ^ t.2.1) *
          (Cg * (max Kg 0) ^ (2 * t.2.2 + t.1) / (t.2.2.factorial : ℝ) * |v₂ / 2| ^ t.2.2) *
          (|c| ^ t.1 / (t.1.factorial : ℝ)) := by gcongr
    _ = g₁ t.1 * g₂ t.2 := by
        dsimp only [g₁, g₂, ac, af, ag]
        rw [hpf, hpg, mul_pow, mul_pow, mul_pow, mul_pow]
        ring

private lemma tsum_smoothTripleTerm_eq_lhs {f g : ℝ → ℝ} {Cf Kf Cg Kg : ℝ}
    (hf : HasDerivativeGrowth f Cf Kf) (hg : HasDerivativeGrowth g Cg Kg) (v₁ v₂ c : ℝ) :
    (∑' t : ℕ × ℕ × ℕ, smoothTripleTerm f g v₁ v₂ c t) =
      ∑' k : ℕ, smoothG k f g v₁ v₂ (1 / 2) * c ^ k / (k.factorial : ℝ) := by
  have hT_sum : Summable (smoothTripleTerm f g v₁ v₂ c) :=
    (summable_smoothTripleTerm_abs hf hg v₁ v₂ c).of_abs
  have hT_inner : ∀ k : ℕ, Summable fun mn : ℕ × ℕ ↦ smoothTripleTerm f g v₁ v₂ c (k, mn) :=
    fun k ↦ hT_sum.comp_injective fun _ _ h ↦ Prod.ext_iff.mp h |>.2
  rw [hT_sum.tsum_prod' hT_inner]
  refine tsum_congr fun k ↦ ?_
  have hsf_abs : Summable fun m : ℕ ↦
      ‖iteratedDeriv (2 * m + k) f 0 / (m.factorial : ℝ) * (v₁ / 2) ^ m‖ := by
    simpa only [Real.norm_eq_abs] using summable_smoothF_abs hf k (v₁ / 2)
  have hsg_abs : Summable fun n : ℕ ↦
      ‖iteratedDeriv (2 * n + k) g 0 / (n.factorial : ℝ) * (v₂ / 2) ^ n‖ := by
    simpa only [Real.norm_eq_abs] using summable_smoothF_abs hg k (v₂ / 2)
  have hts_mn := (tsum_mul_tsum_of_summable_norm hsf_abs hsg_abs).symm
  have hrew : (∑' mn : ℕ × ℕ, smoothTripleTerm f g v₁ v₂ c (k, mn)) =
      (∑' mn : ℕ × ℕ, (iteratedDeriv (2 * mn.1 + k) f 0 / (mn.1.factorial : ℝ) * (v₁ / 2) ^ mn.1) *
        (iteratedDeriv (2 * mn.2 + k) g 0 / (mn.2.factorial : ℝ) * (v₂ / 2) ^ mn.2)) *
      (c ^ k / (k.factorial : ℝ)) := by
    rw [← tsum_mul_right]
    exact tsum_congr fun _ ↦ rfl
  rw [hrew, hts_mn, smoothG_def, smoothF_def, smoothF_def,
    show v₁ * (1 / 2) = v₁ / 2 by ring, show v₂ * (1 / 2) = v₂ / 2 by ring]
  ring

private lemma tsum_smoothTripleTerm_eq_rhs {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (i j : ι)
    {f g : ℝ → ℝ} {Cf Kf Cg Kg : ℝ}
    (hf : HasDerivativeGrowth f Cf Kf) (hg : HasDerivativeGrowth g Cg Kg) :
    (∑' t : ℕ × ℕ × ℕ, smoothTripleTerm f g (S i i) (S j j) (S i j) t) =
      ∑' pq : ℕ × ℕ, (iteratedDeriv pq.1 f 0 * iteratedDeriv pq.2 g 0 /
        ((pq.1.factorial : ℝ) * (pq.2.factorial : ℝ))) *
        ∫ x : EuclideanSpace ℝ ι, x i ^ pq.1 * x j ^ pq.2 ∂(multivariateGaussian 0 S) := by
  have hT_sum : Summable (smoothTripleTerm f g (S i i) (S j j) (S i j)) :=
    (summable_smoothTripleTerm_abs hf hg (S i i) (S j j) (S i j)).of_abs
  rw [← tripleToSigmaWickEquiv.symm.tsum_eq (smoothTripleTerm f g (S i i) (S j j) (S i j))]
  have hcomp_sum : Summable (fun c ↦ smoothTripleTerm f g (S i i) (S j j) (S i j)
      (tripleToSigmaWickEquiv.symm c)) :=
    (tripleToSigmaWickEquiv.symm.summable_iff).mpr hT_sum
  rw [hcomp_sum.tsum_sigma' (fun _ ↦ (hasSum_fintype _).summable)]
  refine tsum_congr fun pq ↦ ?_
  rw [tsum_fintype (L := .unconditional _),
    integral_pow_mul_pow_multivariateGaussian_eq_triple hS i j pq.1 pq.2, Finset.mul_sum,
    ← Finset.sum_coe_sort ((Finset.range (min pq.1 pq.2 + 1)).filter
      (fun k ↦ Even (pq.1 - k) ∧ Even (pq.2 - k)))]
  refine Finset.sum_congr rfl fun (k : {x ∈ Finset.range (min pq.1 pq.2 + 1) |
      Even (pq.1 - x) ∧ Even (pq.2 - x)}) _ ↦ ?_
  have hk := k.2
  simp only [Finset.mem_filter, Finset.mem_range] at hk
  obtain ⟨m, hm⟩ := hk.2.1
  obtain ⟨n, hn⟩ := hk.2.2
  have hdiv1 : (pq.1 - k.1) / 2 = m := by omega
  have hdiv2 : (pq.2 - k.1) / 2 = n := by omega
  have hadd1 : 2 * m + k.1 = pq.1 := by omega
  have hadd2 : 2 * n + k.1 = pq.2 := by omega
  have hp1 : (pq.1.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr pq.1.factorial_ne_zero
  have hp2 : (pq.2.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr pq.2.factorial_ne_zero
  simp only [tripleToSigmaWickEquiv, Equiv.coe_fn_symm_mk, smoothTripleTerm]
  rw [hdiv1, hdiv2, hadd1, hadd2, div_pow, div_pow]
  field_simp [hp1, hp2]

/-- **Theorem `\ref{main.th}`** (Section 3, lines 418–427): for any centered multivariate
Gaussian `X ~ N(0, S)` (`S.PosSemidef`), any `i, j` (including `i = j` and singular `S`), and any
smooth functions `f, g` satisfying `(\ref{der.est})` and Maclaurin series convergence,
`τ_{ij} = ∑' k : ℕ, G_{kij}(1/2) σ_{ij}^{k+1} / (k+1)!`. -/
theorem transformedCovPair_eq_tsum_smoothG {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (i j : ι)
    {f g : ℝ → ℝ} {Cf Kf Cg Kg : ℝ}
    (hf : HasSmoothTaylor f Cf Kf) (hg : HasSmoothTaylor g Cg Kg) :
    transformedCovPair S i j f g =
      ∑' k : ℕ, smoothG (k + 1) f g (S i i) (S j j) (1 / 2) *
        S i j ^ (k + 1) / ((k + 1).factorial : ℝ) := by
  have hcov := transformedCovPair_eq_tsum_double_taylor_sub hS i j hf hg
  have hdouble0 := summable_double_taylor_moment hS i j hf.derivativeGrowth hg.derivativeGrowth
  have htriple_rhs := tsum_smoothTripleTerm_eq_rhs hS i j hf.derivativeGrowth hg.derivativeGrowth
  generalize hterm : (fun (p q : ℕ) ↦
    (iteratedDeriv p f 0 * iteratedDeriv q g 0 /
      ((p.factorial : ℝ) * (q.factorial : ℝ))) *
      ∫ x : EuclideanSpace ℝ ι, x i ^ p * x j ^ q ∂(multivariateGaussian 0 S)) = term
  have hdouble : Summable (fun pq : ℕ × ℕ ↦ term pq.1 pq.2) := by
    rw [← hterm]; exact hdouble0
  have hinner : ∀ p : ℕ, Summable (fun q : ℕ ↦ term p q) := fun p ↦ by
    have hcomp : Summable ((fun pq : ℕ × ℕ ↦ term pq.1 pq.2) ∘ fun q : ℕ ↦ (p, q)) :=
      hdouble.comp_injective fun _ _ h ↦ (Prod.ext_iff.mp h).2
    exact hcomp
  have htsum_eq : (∑' pq : ℕ × ℕ, term pq.1 pq.2) = ∑' p : ℕ, ∑' q : ℕ, term p q :=
    hdouble.tsum_prod' hinner
  have hseries : (∑' p : ℕ, ∑' q : ℕ, term p q) =
      smoothG 0 f g (S i i) (S j j) (1 / 2) +
        ∑' k : ℕ, smoothG (k + 1) f g (S i i) (S j j) (1 / 2) *
          S i j ^ (k + 1) / ((k + 1).factorial : ℝ) := by
    rw [← htsum_eq, ← hterm, ← htriple_rhs,
      tsum_smoothTripleTerm_eq_lhs hf.derivativeGrowth hg.derivativeGrowth
        (S i i) (S j j) (S i j),
      (summable_smoothG_mul_pow_div_factorial S i j
        hf.derivativeGrowth hg.derivativeGrowth).tsum_eq_zero_add]
    simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one]
  have hterm_pt : ∀ p q : ℕ, term p q =
      (iteratedDeriv p f 0 * iteratedDeriv q g 0 /
        ((p.factorial : ℝ) * (q.factorial : ℝ))) *
        ∫ x : EuclideanSpace ℝ ι, x i ^ p * x j ^ q ∂(multivariateGaussian 0 S) :=
    fun p q ↦ congrFun (congrFun hterm.symm p) q
  simp_rw [hterm_pt] at hseries
  rw [hcov, hseries,
    transformedMean_mul_eq_smoothG_zero hf hg hS.diag_nonneg hS.diag_nonneg,
    add_sub_cancel_left]

/-- `HasLaw` transport of Theorem `\ref{main.th}` for any random vector `X ~ N(0, S)`. -/
theorem HasLaw.cov_comp_eq_tsum_smoothG {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Fintype ι] [DecidableEq ι] {X : Ω → EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ}
    (hX : HasLaw X (multivariateGaussian 0 S) P) (hS : S.PosSemidef) (i j : ι)
    {f g : ℝ → ℝ} {Cf Kf Cg Kg : ℝ}
    (hf : HasSmoothTaylor f Cf Kf) (hg : HasSmoothTaylor g Cg Kg) :
    cov[fun ω ↦ f (X ω i), fun ω ↦ g (X ω j); P] =
      ∑' k : ℕ, smoothG (k + 1) f g (S i i) (S j j) (1 / 2) *
        S i j ^ (k + 1) / ((k + 1).factorial : ℝ) := by
  rw [HasLaw.cov_comp_eq_transformedCovPair hX i j
      hf.derivativeGrowth.contDiff.continuous.measurable
      hg.derivativeGrowth.contDiff.continuous.measurable,
    transformedCovPair_eq_tsum_smoothG hS i j hf hg]

/-! ### 3. Section 3 Examples: `\ref{ex:cos-mean}`, `\ref{ex:cos}`, and `x^3 + x^2 + x` -/

/-- Formula for `smoothF k Real.cos x` in Example `\ref{ex:cos-mean}` and `\ref{ex:cos}`:
`smoothF k Real.cos x = if Even k then (-1)^(k/2) * exp (-x) else 0`. -/
theorem smoothF_cos (k : ℕ) (x : ℝ) :
    smoothF k Real.cos x = if Even k then (-1 : ℝ) ^ (k / 2) * Real.exp (-x) else 0 := by
  rw [smoothF_def]
  have hexp_hasSum : HasSum (fun u : ℕ ↦ (-x) ^ u / (u.factorial : ℝ)) (Real.exp (-x)) := by
    have hs := (Real.summable_pow_div_factorial (-x)).hasSum
    rwa [show (∑' u : ℕ, (-x) ^ u / (u.factorial : ℝ)) = Real.exp (-x) by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]] at hs
  have hcos_deriv : ∀ n : ℕ, iteratedDeriv n Real.cos 0 =
      if Even n then (-1 : ℝ) ^ (n / 2) else 0 := fun n ↦ by
    rw [iteratedDeriv_cos_eq n]
    rcases Nat.mod_lt n (by decide : 0 < 4) with _
    interval_cases h : n % 4
    · have hev : Even n := ⟨n / 4 * 2, by omega⟩
      have hm2 : Even (n / 2) := ⟨n / 4, by omega⟩
      simp [hev, hm2.neg_one_pow]
    · have hodd : ¬ Even n := by rw [Nat.not_even_iff_odd]; exact ⟨2 * (n / 4), by omega⟩
      simp [hodd]
    · have hev : Even n := ⟨n / 4 * 2 + 1, by omega⟩
      have hm2 : Odd (n / 2) := ⟨n / 4, by omega⟩
      simp [hev, hm2.neg_one_pow]
    · have hodd : ¬ Even n := by rw [Nat.not_even_iff_odd]; exact ⟨2 * (n / 4) + 1, by omega⟩
      simp [hodd]
  split_ifs with hk
  · obtain ⟨r, rfl⟩ := hk
    rw [← two_mul r, Nat.mul_div_right r two_pos]
    have hmul := hexp_hasSum.mul_left ((-1 : ℝ) ^ r)
    refine hmul.tsum_eq.symm.trans (tsum_congr fun u ↦ ?_) |>.symm
    have hev : Even (2 * u + 2 * r) := ⟨u + r, by ring⟩
    simp only [hcos_deriv (2 * u + 2 * r), hev, ↓reduceIte,
      show (2 * u + 2 * r) / 2 = u + r by omega, pow_add, ← neg_one_mul x, mul_pow]
    ring
  · have hzero : (fun u : ℕ ↦ iteratedDeriv (2 * u + k) Real.cos 0 / (u.factorial : ℝ) * x ^ u) =
        fun _ ↦ 0 := by
      ext u
      have hodd : ¬ Even (2 * u + k) := fun hev ↦ hk (by
        obtain ⟨t, ht⟩ := hev; exact ⟨t - u, by omega⟩)
      simp [hcos_deriv, hodd]
    rw [hzero, tsum_zero]

/-- **Example `\ref{ex:cos-mean}`**: for `0 ≤ v`, `transformedMean v Real.cos = exp (-(v / 2))`. -/
theorem transformedMean_cos {v : ℝ} (hv : 0 ≤ v) :
    transformedMean v Real.cos = Real.exp (-(v / 2)) := by
  rw [transformedMean_eq_smoothF_zero hasSmoothTaylor_cos hv, smoothF_cos]
  simp

/-- **Example `\ref{ex:cos}`**: for `S.PosSemidef`,
`transformedCovPair S i j Real.cos Real.cos = exp (-((S i i + S j j) / 2)) * (cosh (S i j) - 1)`. -/
theorem transformedCovPair_cos_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (i j : ι) :
    transformedCovPair S i j Real.cos Real.cos =
      Real.exp (-((S i i + S j j) / 2)) * (Real.cosh (S i j) - 1) := by
  rw [transformedCovPair_eq_tsum_smoothG hS i j hasSmoothTaylor_cos hasSmoothTaylor_cos]
  have hG : ∀ k : ℕ, smoothG k Real.cos Real.cos (S i i) (S j j) (1 / 2) =
      if Even k then Real.exp (-((S i i + S j j) / 2)) else 0 := fun k ↦ by
    rw [smoothG_def, smoothF_cos, smoothF_cos]
    split_ifs with hk
    · have hneg1 : ((-1 : ℝ) ^ (k / 2)) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm (k / 2) 2, pow_mul, neg_one_sq, one_pow]
      calc ((-1 : ℝ) ^ (k / 2) * Real.exp (-(S i i * (1 / 2)))) *
            ((-1 : ℝ) ^ (k / 2) * Real.exp (-(S j j * (1 / 2))))
          = ((-1 : ℝ) ^ (k / 2)) ^ 2 *
              (Real.exp (-(S i i * (1 / 2))) * Real.exp (-(S j j * (1 / 2)))) := by ring
        _ = Real.exp (-((S i i + S j j) / 2)) := by
            rw [hneg1, one_mul, ← Real.exp_add]; congr 1; ring
    · simp
  have hterm : (fun k : ℕ ↦ smoothG (k + 1) Real.cos Real.cos (S i i) (S j j) (1 / 2) *
        S i j ^ (k + 1) / ((k + 1).factorial : ℝ)) =
      fun k : ℕ ↦ Real.exp (-((S i i + S j j) / 2)) *
        (if Even (k + 1) then S i j ^ (k + 1) / ((k + 1).factorial : ℝ) else 0) := by
    ext k; rw [hG (k + 1)]; split_ifs <;> ring
  rw [hterm, tsum_mul_left]
  congr 1
  have htail := (hasSum_nat_add_iff' 1).mpr (Real.hasSum_cosh (S i j))
  have hhead : ∑ m ∈ Finset.range 1, S i j ^ (2 * m) / ((2 * m).factorial : ℝ) = 1 := by simp
  rw [hhead] at htail
  have hinj : Function.Injective (fun m : ℕ ↦ 2 * m + 1) := fun m n h ↦ by
    dsimp only at h; omega
  have hiff := (hinj.hasSum_iff (a := Real.cosh (S i j) - 1) (f := fun k : ℕ ↦
      if Even (k + 1) then S i j ^ (k + 1) / ((k + 1).factorial : ℝ) else 0) ?_).mp ?_
  · exact hiff.tsum_eq
  · intro k hk
    have hnot : ¬ Even (k + 1) := by
      rintro ⟨t, ht⟩
      cases t with
      | zero => omega
      | succ m => exact hk ⟨m, by dsimp only; omega⟩
    simp [hnot]
  · refine htail.congr_fun fun m ↦ ?_
    dsimp only [Function.comp_def]
    have heq : 2 * m + 1 + 1 = 2 * (m + 1) := by ring
    simp only [heq, even_two_mul, ↓reduceIte]

private lemma iteratedDeriv_cubicFn (n : ℕ) :
    iteratedDeriv n (fun x : ℝ ↦ x ^ 3 + x ^ 2 + x) =
      match n with
      | 0 => fun x : ℝ ↦ x ^ 3 + x ^ 2 + x
      | 1 => fun x : ℝ ↦ 3 * x ^ 2 + 2 * x + 1
      | 2 => fun x : ℝ ↦ 6 * x + 2
      | 3 => fun _ : ℝ ↦ 6
      | _ + 4 => fun _ : ℝ ↦ 0 := by
  have hd1 : deriv (fun x : ℝ ↦ x ^ 3 + x ^ 2 + x) = fun x : ℝ ↦ 3 * x ^ 2 + 2 * x + 1 :=
    funext fun x ↦
      (((hasDerivAt_pow 3 x).fun_add (hasDerivAt_pow 2 x)).fun_add (hasDerivAt_id x)).deriv.trans
        (by norm_num)
  have hd2 : deriv (fun x : ℝ ↦ 3 * x ^ 2 + 2 * x + 1) = fun x : ℝ ↦ 6 * x + 2 :=
    funext fun x ↦
      ((((hasDerivAt_pow 2 x).const_mul 3).fun_add ((hasDerivAt_id x).const_mul 2)).fun_add
        (hasDerivAt_const x 1)).deriv.trans (by norm_num; ring)
  have hd3 : deriv (fun x : ℝ ↦ 6 * x + 2) = fun _ : ℝ ↦ 6 := funext fun x ↦ by
    exact (((hasDerivAt_id x).const_mul 6).fun_add (hasDerivAt_const x 2)).deriv.trans (by norm_num)
  match n with
  | 0 => rfl
  | 1 => rw [iteratedDeriv_succ, iteratedDeriv_zero, hd1]
  | 2 => rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero, hd1, hd2]
  | 3 =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero,
      hd1, hd2, hd3]
  | k + 4 =>
    induction k with
    | zero =>
      rw [show (0 : ℕ) + 4 = 3 + 1 by rfl, iteratedDeriv_succ,
        iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero,
        hd1, hd2, hd3]
      ext x; exact deriv_const x 6
    | succ k ih =>
      rw [show k + 1 + 4 = (k + 4) + 1 by omega, iteratedDeriv_succ, ih]
      ext x; exact deriv_const x 0

/-- Derivative values at `0` and smoothness condition `HasSmoothTaylor` for `x ↦ x^3 + x^2 + x`
(Section 3 example, lines 494–497). -/
theorem hasSmoothTaylor_cubicFn :
    HasSmoothTaylor (fun x : ℝ ↦ x ^ 3 + x ^ 2 + x) 6 1 := by
  refine ⟨⟨by fun_prop, fun a ↦ ?_⟩, fun x ↦ ?_⟩
  · rw [iteratedDeriv_cubicFn a, one_pow, mul_one]
    rcases a with _ | _ | _ | _ | _ <;> norm_num
  · have hs : HasSum (fun a : ℕ ↦
        iteratedDeriv a (fun t : ℝ ↦ t ^ 3 + t ^ 2 + t) 0 / (a.factorial : ℝ) * x ^ a)
        (∑ b ∈ Finset.range 4,
          iteratedDeriv b (fun t : ℝ ↦ t ^ 3 + t ^ 2 + t) 0 / (b.factorial : ℝ) * x ^ b) :=
      hasSum_sum_of_ne_finset_zero (L := .unconditional ℕ) fun b hb ↦ by
        rw [Finset.mem_range, not_lt] at hb
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hb
        rw [iteratedDeriv_cubicFn (k + 4)]; simp
    have hval : (∑ b ∈ Finset.range 4,
        iteratedDeriv b (fun t : ℝ ↦ t ^ 3 + t ^ 2 + t) 0 / (b.factorial : ℝ) * x ^ b) =
        x ^ 3 + x ^ 2 + x := by
      simp only [Finset.sum_range_succ, iteratedDeriv_cubicFn]
      norm_num [Nat.factorial]; ring
    rwa [hval] at hs

/-- Exact `smoothF` evaluations for `f(x) = x^3 + x^2 + x` (Section 3, lines 536–539). -/
theorem smoothF_cubicFn (k : ℕ) (x : ℝ) :
    smoothF k (fun t : ℝ ↦ t ^ 3 + t ^ 2 + t) x =
      match k with
      | 0 => 2 * x
      | 1 => 1 + 6 * x
      | 2 => 2
      | 3 => 6
      | _ + 4 => 0 := by
  rw [smoothF_def]
  have hfin : ∀ u : ℕ, u ∉ Finset.range 2 →
      iteratedDeriv (2 * u + k) (fun t : ℝ ↦ t ^ 3 + t ^ 2 + t) 0 / (u.factorial : ℝ) * x ^ u =
        0 := by
    intro u hu
    rw [Finset.mem_range, not_lt] at hu
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (by omega : 4 ≤ 2 * u + k)
    rw [hm, iteratedDeriv_cubicFn (m + 4)]; simp
  rw [tsum_eq_sum hfin, Finset.sum_range_succ, Finset.sum_range_one]
  match k with
  | 0 | 1 | 2 | 3 =>
    simp only [iteratedDeriv_cubicFn, Nat.factorial_zero, Nat.factorial_one]
    norm_num
  | k + 4 =>
    have ha1 : 2 * 0 + (k + 4) = k + 4 := by ring
    have ha2 : 2 * 1 + (k + 4) = (k + 2) + 4 := by ring
    rw [ha1, ha2, iteratedDeriv_cubicFn (k + 4), iteratedDeriv_cubicFn ((k + 2) + 4)]
    simp

/-- Mean formula for `f(x) = x^3 + x^2 + x` (Section 3, line 503): `ν_i = σ_{ii}`. -/
theorem transformedMean_cubicFn {v : ℝ} (hv : 0 ≤ v) :
    transformedMean v (fun x : ℝ ↦ x ^ 3 + x ^ 2 + x) = v := by
  rw [transformedMean_eq_smoothF_zero hasSmoothTaylor_cubicFn hv, smoothF_cubicFn]
  ring

/-- Off-diagonal and diagonal covariance formulas for `f(x) = x^3 + x^2 + x` (Section 3, lines
515 and 530–552):
`τ_{ij} = (1 + 3 σ_{ii} + 3 σ_{jj} + 9 σ_{ii} σ_{jj}) σ_{ij} + 2 σ_{ij}^2 + 6 σ_{ij}^3`. -/
theorem transformedCovPair_cubicFn {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (i j : ι) :
    transformedCovPair S i j (fun x : ℝ ↦ x ^ 3 + x ^ 2 + x) (fun x : ℝ ↦ x ^ 3 + x ^ 2 + x) =
      (1 + 3 * S i i + 3 * S j j + 9 * S i i * S j j) * S i j +
        2 * S i j ^ 2 + 6 * S i j ^ 3 := by
  rw [transformedCovPair_eq_tsum_smoothG hS i j hasSmoothTaylor_cubicFn hasSmoothTaylor_cubicFn]
  have hfin : ∀ k : ℕ, k ∉ Finset.range 3 →
      smoothG (k + 1) (fun x : ℝ ↦ x ^ 3 + x ^ 2 + x) (fun x : ℝ ↦ x ^ 3 + x ^ 2 + x)
          (S i i) (S j j) (1 / 2) * S i j ^ (k + 1) / ((k + 1).factorial : ℝ) = 0 := by
    intro k hk
    rw [Finset.mem_range, not_lt] at hk
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hk
    rw [smoothG_def, show k + 1 = m + 4 by omega, smoothF_cubicFn (m + 4), zero_mul, zero_mul,
      zero_div]
  rw [tsum_eq_sum hfin, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [smoothG_def, smoothF_cubicFn, Nat.factorial_succ]
  norm_num; ring

/-- Diagonal variance formula for `f(x) = x^3 + x^2 + x` (Section 3, line 515):
`τ_{ii} = σ_{ii} + 8 σ_{ii}^2 + 15 σ_{ii}^3`. -/
theorem transformedCovPair_cubicFn_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (i : ι) :
    transformedCovPair S i i (fun x : ℝ ↦ x ^ 3 + x ^ 2 + x) (fun x : ℝ ↦ x ^ 3 + x ^ 2 + x) =
      S i i + 8 * S i i ^ 2 + 15 * S i i ^ 3 := by
  rw [transformedCovPair_cubicFn hS i i]
  ring

end Papers.arxiv_2407_00240
