module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Frieden, Florian Schreier-Aigner,
   "$qt$RSK${}^*$: A probabilistic dual RSK correspondence for Macdonald polynomials",
   arXiv:2403.16243, https://arxiv.org/abs/2403.16243. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Algebra.Ring.Real
public import Papers.arxiv_2403_16243.ProbDefs

import PaperLib.Combinatorics.SymmetricFunction.Interpolation
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Topology.Algebra.Order.Field

/-!
# Sum-to-One Identities for Local Transition Probabilities

This module formalizes Section 5.1 and Theorem 4.3 (`thm:sum to 1`) of Frieden and
Schreier-Aigner (`arXiv:2403.16243`) over arbitrary fields, under standard Lean axioms:

- Pre-probabilities `preProb` (`p'_{R, S}(a, b)`) and the master sum-to-one identities
  `sum_preProb_right` (Lemma 5.2, eq. (5.1)) and `sum_preProb_left` (eq. (5.2)), proved via the
  Chen--Louck symmetric polynomial Lagrange interpolation identity without characteristic
  assumptions.
- Limit probabilities `limitProb`, their algebraic `b_0 → ∞` sum-to-one identities
  `sum_limitProb_right` and `sum_limitProb_left` over any field `K` (via leading-coefficient
  extraction in `FractionRing (Polynomial K)`), and the real analytic limit
  `tendsto_preProb_atTop` (eq. (5.3)).
- Theorem 4.3 (`thm:sum to 1`) in both index-set form (`sum_fwdProbIdx_eq_one`,
  `sum_bwdProbIdx_eq_one`) and partition-set form (`sum_fwdProb_USet_eq_one`,
  `sum_bwdProb_DSetUnion_eq_one`) for generic parameters `(q, t)`.
-/

public section

namespace Papers.arxiv_2403_16243

open scoped BigOperators
open YoungDiagram

/-! ### 1. Pre-Probabilities and the Master Interpolation Identity -/

/-- Pre-probability `p'_{R, S}(a, b)` associated to two `(d + 1)`-tuples of field elements and
two subsets `R, S ⊆ Fin (d + 1)`. -/
def preProb {K : Type*} [Field K] {d : ℕ} (a b : Fin (d + 1) → K)
    (R S : Finset (Fin (d + 1))) : K :=
  (∏ i ∈ Rᶜ, (∏ j ∈ S, (a j - b i)) / (∏ j ∈ R, (b j - b i))) *
  (∏ i ∈ Sᶜ, (∏ j ∈ R, (b j - a i)) / (∏ j ∈ S, (a j - a i)))

/-- Definitional unfolding lemma for `preProb`. -/
theorem preProb_def {K : Type*} [Field K] {d : ℕ} (a b : Fin (d + 1) → K)
    (R S : Finset (Fin (d + 1))) :
    preProb a b R S =
      (∏ i ∈ Rᶜ, (∏ j ∈ S, (a j - b i)) / (∏ j ∈ R, (b j - b i))) *
      (∏ i ∈ Sᶜ, (∏ j ∈ R, (b j - a i)) / (∏ j ∈ S, (a j - a i))) := by
  rfl

/-- Symmetry of `preProb` under simultaneously swapping `(a, R)` with `(b, S)`. -/
theorem preProb_symm {K : Type*} [Field K] {d : ℕ} (a b : Fin (d + 1) → K)
    (R S : Finset (Fin (d + 1))) :
    preProb a b R S = preProb b a S R := by
  rw [preProb_def, preProb_def, mul_comm]

private theorem prod_orderEmbOfFin {α M : Type*} [LinearOrder α] [CommMonoid M]
    {k : ℕ} (R : Finset α) (hR : R.card = k) (f : α → M) :
    ∏ j : Fin k, f (R.orderEmbOfFin hR j) = ∏ r ∈ R, f r := by
  refine Finset.prod_bij (fun j _ => R.orderEmbOfFin hR j)
    (fun j _ => R.orderEmbOfFin_mem hR j)
    (fun _ _ _ _ h => (R.orderEmbOfFin hR).injective h)
    (fun r hr => ?_) (fun _ _ => rfl)
  have hmem : r ∈ Set.range (R.orderEmbOfFin hR) := by
    rw [Finset.range_orderEmbOfFin]; exact hr
  rcases hmem with ⟨j, rfl⟩
  exact ⟨j, Finset.mem_univ j, rfl⟩

private theorem prod_sdiff_map_equiv {α β M : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [CommMonoid M] (e : α ≃ β) (S : Finset α)
    {f : α → M} {g : β → M} (hfg : ∀ x, f x = g (e x)) :
    ∏ i ∈ Finset.univ \ S, f i = ∏ j ∈ (S.map e.toEmbedding)ᶜ, g j := by
  refine Finset.prod_bij (fun x _ => e x) (fun x hx => ?_) (fun _ _ _ _ h => e.injective h)
    (fun y hy => ⟨e.symm y, ?_, e.apply_symm_apply y⟩) (fun x _ => hfg x)
  · simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_compl, Finset.mem_map,
      Equiv.coe_toEmbedding] at hx ⊢
    rintro ⟨x', hx', he⟩; exact hx (e.injective he ▸ hx')
  · simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_compl, Finset.mem_map,
      Equiv.coe_toEmbedding] at hy ⊢
    intro hm; exact hy ⟨e.symm y, hm, e.apply_symm_apply y⟩

private theorem degreeOf_X_sub_C_le {σ K : Type*} [Field K] [DecidableEq σ]
    (l j : σ) (c : K) :
    (MvPolynomial.X j - MvPolynomial.C c : MvPolynomial σ K).degreeOf l ≤
      if l = j then 1 else 0 := by
  have hsub : (MvPolynomial.X j - MvPolynomial.C c : MvPolynomial σ K) =
      MvPolynomial.X j + MvPolynomial.C (-c) := by rw [sub_eq_add_neg, map_neg]
  rw [hsub]
  refine (MvPolynomial.degreeOf_add_le l _ _).trans ?_
  rw [MvPolynomial.degreeOf_C, MvPolynomial.degreeOf_X]
  simp

/-- Master right sum-to-one identity for pre-probabilities over an arbitrary field: for fixed `R`
of cardinality `k`, the sum of `preProb a b R S` over all `k`-element subsets `S` equals `1`. -/
theorem sum_preProb_right {K : Type*} [Field K] {d k : ℕ} {a b : Fin (d + 1) → K}
    (ha : Function.Injective a) (hb : Function.Injective b)
    {R : Finset (Fin (d + 1))} (hR : R.card = k) :
    ∑ S ∈ (Finset.univ : Finset (Fin (d + 1))).powersetCard k, preProb a b R S = 1 := by
  have hk_le : k ≤ d + 1 := by have := R.card_le_univ; rw [Fintype.card_fin] at this; omega
  set m : ℕ := d + 1 - k
  have hm : k + m = d + 1 := by omega
  let e : Fin (k + m) ≃ Fin (d + 1) := finCongr hm
  let a' : Fin (k + m) → K := a ∘ e
  let f : MvPolynomial (Fin k) K :=
    ∏ j : Fin k, ∏ i ∈ Rᶜ, (MvPolynomial.X j - MvPolynomial.C (b i))
  have hf_sym : f.IsSymmetric := fun σ => by
    simp only [f, map_prod, map_sub, MvPolynomial.rename_X, MvPolynomial.rename_C]
    exact Equiv.prod_comp σ fun j : Fin k => ∏ i ∈ Rᶜ, (MvPolynomial.X j - MvPolynomial.C (b i))
  have hf_deg : ∀ l : Fin k, f.degreeOf l ≤ m := by
    intro l
    refine (MvPolynomial.degreeOf_prod_le l Finset.univ _).trans ?_
    have h1 :
        ∑ j : Fin k, (∏ i ∈ Rᶜ, (MvPolynomial.X j - MvPolynomial.C (b i))).degreeOf l ≤
          ∑ j : Fin k, ∑ i ∈ Rᶜ, (MvPolynomial.X j - MvPolynomial.C (b i)).degreeOf l :=
      Finset.sum_le_sum fun j _ => MvPolynomial.degreeOf_prod_le l Rᶜ _
    have h2 :
        ∑ j : Fin k, ∑ i ∈ Rᶜ, (MvPolynomial.X j - MvPolynomial.C (b i)).degreeOf l ≤
          ∑ j : Fin k, ∑ _i ∈ Rᶜ, (if l = j then 1 else 0) :=
      Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => degreeOf_X_sub_C_le l j (b i)
    have h3 : (∑ j : Fin k, ∑ _i ∈ Rᶜ, (if l = j then 1 else 0)) = m := by
      have hc : (∑ j : Fin k, ∑ _i ∈ Rᶜ, (if l = j then 1 else 0)) =
          ∑ j : Fin k, if l = j then Rᶜ.card else 0 :=
        Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
      rw [hc]
      simp [Finset.card_compl, hR, m]
    exact (h1.trans h2).trans_eq h3
  let x : Fin k → K := fun j => b (R.orderEmbOfFin hR j)
  have hinterp :=
    MvPolynomial.eval_eq_sum_symmetric_lagrange_interpolation hf_sym hf_deg
      (ha.comp e.injective) x
  have hlhs : MvPolynomial.eval x f = ∏ i ∈ Rᶜ, ∏ r ∈ R, (b r - b i) := by
    simp only [f, x, map_prod, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C]
    rw [prod_orderEmbOfFin R hR (fun r => ∏ i ∈ Rᶜ, (b r - b i)), Finset.prod_comm]
  have hD_ne : (∏ i ∈ Rᶜ, ∏ r ∈ R, (b r - b i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i hi => Finset.prod_ne_zero_iff.mpr fun r hr =>
      sub_ne_zero.mpr fun heq => (Finset.mem_compl.mp hi) (hb heq ▸ hr)
  have hrhs :
      (∑ S' ∈ (Finset.univ : Finset (Fin (k + m))).powersetCard k,
          MvPolynomial.evalOnSortedFinset f a' S' *
            ∏ i' ∈ Finset.univ \ S', (∏ j : Fin k, (x j - a' i')) /
              (∏ s' ∈ S', (a' s' - a' i'))) =
      ∑ S ∈ (Finset.univ : Finset (Fin (d + 1))).powersetCard k,
        (∏ i ∈ Rᶜ, ∏ s ∈ S, (a s - b i)) *
          ∏ i ∈ Sᶜ, (∏ r ∈ R, (b r - a i)) / (∏ s ∈ S, (a s - a i)) := by
    refine Finset.sum_bij (fun S' _ => S'.map e.toEmbedding)
      (fun S' hS' => Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, by simp [(Finset.mem_powersetCard.mp hS').2]⟩)
      (fun S₁ _ S₂ _ h => by ext u; simpa using Finset.ext_iff.mp h (e u))
      (fun S hS => ⟨S.map e.symm.toEmbedding,
        Finset.mem_powersetCard.mpr
          ⟨Finset.subset_univ _, by simp [(Finset.mem_powersetCard.mp hS).2]⟩,
        by ext u; simp⟩)
      (fun S' hS' => ?_)
    have hcard : S'.card = k := (Finset.mem_powersetCard.mp hS').2
    congr 1
    · rw [MvPolynomial.evalOnSortedFinset_of_card_eq _ _ hcard]
      simp only [f, a', map_prod, map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C,
        Function.comp_apply]
      rw [prod_orderEmbOfFin S' hcard (fun s' => ∏ i ∈ Rᶜ, (a (e s') - b i)), Finset.prod_comm]
      exact Finset.prod_congr rfl fun i _ => by rw [Finset.prod_map]; rfl
    · refine prod_sdiff_map_equiv e S' fun i' => ?_
      congr 1
      · exact prod_orderEmbOfFin R hR (fun r => b r - a (e i'))
      · rw [Finset.prod_map]; rfl
  rw [hlhs, hrhs] at hinterp
  have hdiv := congrArg (· / (∏ i ∈ Rᶜ, ∏ r ∈ R, (b r - b i))) hinterp
  rw [div_self hD_ne, Finset.sum_div] at hdiv
  rw [hdiv]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [preProb_def, mul_div_right_comm, Finset.prod_div_distrib]

/-- Master left sum-to-one identity for pre-probabilities over an arbitrary field: for fixed `S`
of cardinality `k`, the sum of `preProb a b R S` over all `k`-element subsets `R` equals `1`. -/
theorem sum_preProb_left {K : Type*} [Field K] {d k : ℕ} {a b : Fin (d + 1) → K}
    (ha : Function.Injective a) (hb : Function.Injective b)
    {S : Finset (Fin (d + 1))} (hS : S.card = k) :
    ∑ R ∈ (Finset.univ : Finset (Fin (d + 1))).powersetCard k, preProb a b R S = 1 :=
  (Finset.sum_congr rfl fun R _ => preProb_symm a b R S).trans (sum_preProb_right hb ha hS)

/-! ### 2. Limit Probabilities, Algebraic `b_0 → ∞` Identities, and Real Limit -/

/-- Limit probability obtained from `preProb` upon sending the distinguished parameter `b_0 → ∞`,
indexed by `R ⊆ Fin d` and `S ⊆ Fin (d + 1)`. -/
def limitProb {K : Type*} [Field K] {d : ℕ} (a : Fin (d + 1) → K) (b : Fin d → K)
    (R : Finset (Fin d)) (S : Finset (Fin (d + 1))) : K :=
  (∏ s ∈ S, (∏ i ∈ Rᶜ, (a s - b i)) / (∏ j ∈ Sᶜ, (a s - a j))) *
  (∏ r ∈ R, (∏ j ∈ Sᶜ, (b r - a j)) / (∏ i ∈ Rᶜ, (b r - b i)))

/-- Definitional unfolding lemma for `limitProb`. -/
theorem limitProb_def {K : Type*} [Field K] {d : ℕ} (a : Fin (d + 1) → K) (b : Fin d → K)
    (R : Finset (Fin d)) (S : Finset (Fin (d + 1))) :
    limitProb a b R S =
      (∏ s ∈ S, (∏ i ∈ Rᶜ, (a s - b i)) / (∏ j ∈ Sᶜ, (a s - a j))) *
      (∏ r ∈ R, (∏ j ∈ Sᶜ, (b r - a j)) / (∏ i ∈ Rᶜ, (b r - b i))) := by
  rfl

/-- Complement-indexed form of `limitProb`, matching the outer product structure of `preProb`. -/
theorem limitProb_eq_compl_prod {K : Type*} [Field K] {d : ℕ}
    (a : Fin (d + 1) → K) (b : Fin d → K) (R : Finset (Fin d)) (S : Finset (Fin (d + 1))) :
    limitProb a b R S =
      (∏ i ∈ Rᶜ, (∏ s ∈ S, (a s - b i)) / (∏ r ∈ R, (b r - b i))) *
      (∏ j ∈ Sᶜ, (∏ r ∈ R, (b r - a j)) / (∏ s ∈ S, (a s - a j))) := by
  rw [limitProb_def]
  simp only [Finset.prod_div_distrib, div_mul_div_comm]
  rw [Finset.prod_comm (s := S) (t := Rᶜ), Finset.prod_comm (s := S) (t := Sᶜ),
    Finset.prod_comm (s := R) (t := Sᶜ), Finset.prod_comm (s := R) (t := Rᶜ)]
  congr 1; exact mul_comm _ _

/-- Functoriality of `limitProb` under field homomorphisms. -/
theorem map_limitProb {K L : Type*} [Field K] [Field L] (f : K →+* L) {d : ℕ}
    (a : Fin (d + 1) → K) (b : Fin d → K) (R : Finset (Fin d)) (S : Finset (Fin (d + 1))) :
    limitProb (f ∘ a) (f ∘ b) R S = f (limitProb a b R S) := by
  simp only [limitProb_def, map_mul, map_prod, map_div₀, map_sub, Function.comp_apply]

private theorem preimage_succ_map {d : ℕ} (R : Finset (Fin d)) :
    (R.map (Fin.succEmb d)).preimage Fin.succ (Fin.succ_injective d).injOn = R := by
  ext i; simp

private theorem preimage_succ_insert_zero {d : ℕ} (R : Finset (Fin d)) :
    (insert (0 : Fin (d + 1)) (R.map (Fin.succEmb d))).preimage Fin.succ
      (Fin.succ_injective d).injOn = R := by
  ext i; simp

private theorem map_succEmb_preimage_of_notMem {d : ℕ} {R₀ : Finset (Fin (d + 1))}
    (h0 : (0 : Fin (d + 1)) ∉ R₀) :
    (R₀.preimage Fin.succ (Fin.succ_injective d).injOn).map (Fin.succEmb d) = R₀ := by
  ext x; cases x using Fin.cases with | zero => simp [h0] | succ i => simp

private theorem insert_zero_map_succEmb_preimage_of_mem {d : ℕ} {R₀ : Finset (Fin (d + 1))}
    (h0 : (0 : Fin (d + 1)) ∈ R₀) :
    insert 0 ((R₀.preimage Fin.succ (Fin.succ_injective d).injOn).map (Fin.succEmb d)) = R₀ := by
  ext x; cases x using Fin.cases with | zero => simp [h0] | succ i => simp

private theorem compl_map_succEmb {d : ℕ} (R : Finset (Fin d)) :
    (R.map (Fin.succEmb d))ᶜ = insert (0 : Fin (d + 1)) (Rᶜ.map (Fin.succEmb d)) := by
  ext x; cases x using Fin.cases with | zero => simp | succ i => simp

private theorem compl_insert_zero_map_succEmb {d : ℕ} (R : Finset (Fin d)) :
    (insert (0 : Fin (d + 1)) (R.map (Fin.succEmb d)))ᶜ = Rᶜ.map (Fin.succEmb d) := by
  ext x; cases x using Fin.cases with | zero => simp | succ i => simp

private theorem prod_sub_comm_pow {α K : Type*} [CommRing K] (T : Finset α) (c : α → K) (x : K) :
    ∏ t ∈ T, (c t - x) = (-1 : K) ^ T.card * ∏ t ∈ T, (x - c t) := by
  have h : ∏ t ∈ T, (c t - x) = ∏ t ∈ T, ((-1 : K) * (x - c t)) :=
    Finset.prod_congr rfl fun t _ => by ring
  rw [h, Finset.prod_mul_distrib, Finset.prod_const]

/-- Exact factorization of `preProb` with prepended parameter `x = b_0` when `0 ∉ R₀` and
`R.card = S.card`. -/
theorem preProb_finCons_of_notMem {K : Type*} [Field K] {d : ℕ}
    (a : Fin (d + 1) → K) (b : Fin d → K) (x : K)
    {R : Finset (Fin d)} {S : Finset (Fin (d + 1))} (hRS : R.card = S.card) :
    preProb a (Fin.cons x b) (R.map (Fin.succEmb d)) S =
      ((∏ s ∈ S, (x - a s)) / (∏ r ∈ R, (x - b r))) * limitProb a b R S := by
  rw [preProb_def, compl_map_succEmb, Finset.prod_insert (by simp)]
  simp only [Finset.prod_map, Fin.coe_succEmb, Fin.cons_zero, Fin.cons_succ]
  rw [limitProb_eq_compl_prod, mul_assoc]
  congr 1
  rw [prod_sub_comm_pow S a x, prod_sub_comm_pow R b x, hRS,
    mul_div_mul_left _ _ (pow_ne_zero S.card (neg_ne_zero.mpr one_ne_zero))]

/-- Exact factorization of `preProb` with prepended parameter `x = b_0` when `0 ∈ R₀`. -/
theorem preProb_finCons_of_mem {K : Type*} [Field K] {d : ℕ}
    (a : Fin (d + 1) → K) (b : Fin d → K) (x : K)
    (R : Finset (Fin d)) (S : Finset (Fin (d + 1))) :
    preProb a (Fin.cons x b) (insert 0 (R.map (Fin.succEmb d))) S =
      ((∏ j ∈ Sᶜ, (x - a j)) / (∏ i ∈ Rᶜ, (x - b i))) * limitProb a b R S := by
  let bExt : Fin (d + 1) → K := Fin.cons x b
  change preProb a bExt (insert 0 (R.map (Fin.succEmb d))) S = _
  rw [preProb_def, compl_insert_zero_map_succEmb, Finset.prod_map, limitProb_eq_compl_prod]
  have h1 :
      (∏ i ∈ Rᶜ, (∏ s ∈ S, (a s - bExt ((Fin.succEmb d) i))) /
        (∏ r₀ ∈ insert (0 : Fin (d + 1)) (R.map (Fin.succEmb d)),
          (bExt r₀ - bExt ((Fin.succEmb d) i)))) =
      (1 / (∏ i ∈ Rᶜ, (x - b i))) *
        ∏ i ∈ Rᶜ, (∏ s ∈ S, (a s - b i)) / (∏ r ∈ R, (b r - b i)) := by
    have hs : ∀ i ∈ Rᶜ,
        (∏ s ∈ S, (a s - bExt ((Fin.succEmb d) i))) /
          (∏ r₀ ∈ insert (0 : Fin (d + 1)) (R.map (Fin.succEmb d)),
            (bExt r₀ - bExt ((Fin.succEmb d) i))) =
        (1 / (x - b i)) * ((∏ s ∈ S, (a s - b i)) / (∏ r ∈ R, (b r - b i))) := fun i _ => by
      rw [Finset.prod_insert (by simp), Finset.prod_map]
      simp only [bExt, Fin.coe_succEmb, Fin.cons_zero, Fin.cons_succ]
      simp only [div_eq_mul_inv, mul_inv]; ring
    rw [Finset.prod_congr rfl hs, Finset.prod_mul_distrib, Finset.prod_div_distrib,
      Finset.prod_const_one]
  have h2 :
      (∏ j ∈ Sᶜ, (∏ r₀ ∈ insert (0 : Fin (d + 1)) (R.map (Fin.succEmb d)),
          (bExt r₀ - a j)) / (∏ s ∈ S, (a s - a j))) =
      (∏ j ∈ Sᶜ, (x - a j)) *
        ∏ j ∈ Sᶜ, (∏ r ∈ R, (b r - a j)) / (∏ s ∈ S, (a s - a j)) := by
    have hs : ∀ j ∈ Sᶜ,
        (∏ r₀ ∈ insert (0 : Fin (d + 1)) (R.map (Fin.succEmb d)),
            (bExt r₀ - a j)) / (∏ s ∈ S, (a s - a j)) =
        (x - a j) * ((∏ r ∈ R, (b r - a j)) / (∏ s ∈ S, (a s - a j))) := fun j _ => by
      rw [Finset.prod_insert (by simp), Finset.prod_map]
      simp only [bExt, Fin.coe_succEmb, Fin.cons_zero, Fin.cons_succ, mul_div_assoc]
    rw [Finset.prod_congr rfl hs, Finset.prod_mul_distrib]
  rw [h1, h2]
  have hr : ∀ (u v p q : K), ((1 / u) * p) * (v * q) = (v / u) * (p * q) := fun u v p q => by
    simp only [div_eq_mul_inv]; ring
  exact hr _ _ _ _

section PolynomialLimitHelpers

private noncomputable def linProd {α K : Type*} [CommRing K] (T : Finset α) (c : α → K) :
    Polynomial K :=
  ∏ t ∈ T, (Polynomial.X - Polynomial.C (c t))

private theorem linProd_monic {α K : Type*} [CommRing K] (T : Finset α) (c : α → K) :
    (linProd T c).Monic :=
  Polynomial.monic_prod_of_monic T _ fun t _ => Polynomial.monic_X_sub_C (c t)

private theorem linProd_natDegree {α K : Type*} [Field K] (T : Finset α) (c : α → K) :
    (linProd T c).natDegree = T.card := by
  rw [linProd, Polynomial.natDegree_prod_of_monic _ _ (fun t _ => Polynomial.monic_X_sub_C (c t))]
  simp

private theorem linProd_coeff_card {α K : Type*} [Field K] (T : Finset α) (c : α → K) :
    (linProd T c).coeff T.card = 1 := by
  rw [← linProd_natDegree T c, Polynomial.coeff_natDegree]
  exact (linProd_monic T c).leadingCoeff

private theorem linProd_mul_coeff {α β K : Type*} [Field K] (T₁ : Finset α) (c₁ : α → K)
    (T₂ : Finset β) (c₂ : β → K) {n : ℕ} (hn : T₁.card + T₂.card = n) :
    (linProd T₁ c₁ * linProd T₂ c₂).coeff n = 1 := by
  have hm1 := linProd_monic T₁ c₁
  have hm2 := linProd_monic T₂ c₂
  have hdeg : (linProd T₁ c₁ * linProd T₂ c₂).natDegree = n := by
    rw [hm1.natDegree_mul hm2, linProd_natDegree, linProd_natDegree, hn]
  rw [← hdeg, Polynomial.coeff_natDegree]
  exact (hm1.mul hm2).leadingCoeff

private theorem poly_finset_sum_coeff {α K : Type*} [Semiring K] (s : Finset α)
    (f : α → Polynomial K) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  rw [← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply]

private theorem map_linProd {α K : Type*} [Field K] (T : Finset α) (c : α → K) :
    algebraMap (Polynomial K) (FractionRing (Polynomial K)) (linProd T c) =
      ∏ t ∈ T, (algebraMap (Polynomial K) (FractionRing (Polynomial K)) Polynomial.X -
        algebraMap (Polynomial K) (FractionRing (Polynomial K)) (Polynomial.C (c t))) := by
  simp only [linProd, map_prod, map_sub]

private theorem map_linProd_ne_zero {α K : Type*} [Field K] (T : Finset α) (c : α → K) :
    algebraMap (Polynomial K) (FractionRing (Polynomial K)) (linProd T c) ≠ 0 := by
  intro h0
  exact (linProd_monic T c).ne_zero
    (IsFractionRing.injective (Polynomial K) (FractionRing (Polynomial K)) (by simpa using h0))

private theorem frac_X_ne_C {K : Type*} [Field K] (c : K) :
    algebraMap (Polynomial K) (FractionRing (Polynomial K)) Polynomial.X ≠
      algebraMap (Polynomial K) (FractionRing (Polynomial K)) (Polynomial.C c) := fun h => by
  have hdeg := congrArg Polynomial.natDegree
    (IsFractionRing.injective (Polynomial K) (FractionRing (Polynomial K)) h)
  simp at hdeg

private theorem injective_liftA {K : Type*} [Field K] {d : ℕ} {a : Fin (d + 1) → K}
    (ha : Function.Injective a) :
    Function.Injective (fun j : Fin (d + 1) =>
      algebraMap (Polynomial K) (FractionRing (Polynomial K)) (Polynomial.C (a j))) :=
  fun _ _ hij => ha (Polynomial.C_injective
    (IsFractionRing.injective (Polynomial K) (FractionRing (Polynomial K)) hij))

private theorem injective_liftB {K : Type*} [Field K] {d : ℕ} {b : Fin d → K}
    (hb : Function.Injective b) :
    Function.Injective (Fin.cons
      (algebraMap (Polynomial K) (FractionRing (Polynomial K)) Polynomial.X)
      (fun i : Fin d =>
        algebraMap (Polynomial K) (FractionRing (Polynomial K)) (Polynomial.C (b i)))) := by
  intro i j hij
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => rfl
    | succ j => exact absurd (by simpa using hij) (frac_X_ne_C (b j))
  | succ i =>
    cases j using Fin.cases with
    | zero => exact absurd (by simpa using hij.symm) (frac_X_ne_C (b i))
    | succ j =>
      simp only [Fin.cons_succ] at hij
      exact congrArg Fin.succ (hb (Polynomial.C_injective
        (IsFractionRing.injective (Polynomial K) (FractionRing (Polynomial K)) hij)))

private theorem preProb_lift_mul_notMem {K : Type*} [Field K] {d : ℕ}
    (a : Fin (d + 1) → K) (b : Fin d → K) {R : Finset (Fin d)}
    {S : Finset (Fin (d + 1))} (hRS : R.card = S.card) :
    let ι := algebraMap (Polynomial K) (FractionRing (Polynomial K))
    preProb (ι.comp Polynomial.C ∘ a) (Fin.cons (ι Polynomial.X) (ι.comp Polynomial.C ∘ b))
        (R.map (Fin.succEmb d)) S * ι (linProd R b) =
      ι (Polynomial.C (limitProb a b R S) * linProd S a) := by
  intro ι
  rw [preProb_finCons_of_notMem _ _ _ hRS, map_limitProb (ι.comp Polynomial.C) a b R S, map_mul]
  change ((∏ s ∈ S, (ι Polynomial.X - ι (Polynomial.C (a s)))) /
    (∏ r ∈ R, (ι Polynomial.X - ι (Polynomial.C (b r))))) *
      ι (Polynomial.C (limitProb a b R S)) * ι (linProd R b) = _
  rw [← map_linProd S a, ← map_linProd R b, mul_right_comm,
    div_mul_cancel₀ _ (map_linProd_ne_zero R b), mul_comm]

private theorem preProb_lift_mul_mem {K : Type*} [Field K] {d : ℕ}
    (a : Fin (d + 1) → K) (b : Fin d → K) (R : Finset (Fin d))
    (S : Finset (Fin (d + 1))) :
    let ι := algebraMap (Polynomial K) (FractionRing (Polynomial K))
    preProb (ι.comp Polynomial.C ∘ a) (Fin.cons (ι Polynomial.X) (ι.comp Polynomial.C ∘ b))
        (insert 0 (R.map (Fin.succEmb d))) S * ι (linProd Rᶜ b) =
      ι (Polynomial.C (limitProb a b R S) * linProd Sᶜ a) := by
  intro ι
  rw [preProb_finCons_of_mem, map_limitProb (ι.comp Polynomial.C) a b R S, map_mul]
  change ((∏ j ∈ Sᶜ, (ι Polynomial.X - ι (Polynomial.C (a j)))) /
    (∏ i ∈ Rᶜ, (ι Polynomial.X - ι (Polynomial.C (b i))))) *
      ι (Polynomial.C (limitProb a b R S)) * ι (linProd Rᶜ b) = _
  rw [← map_linProd Sᶜ a, ← map_linProd Rᶜ b, mul_right_comm,
    div_mul_cancel₀ _ (map_linProd_ne_zero Rᶜ b), mul_comm]

end PolynomialLimitHelpers

/-- Algebraic right sum-to-one identity for `limitProb` over an arbitrary field `K`: for fixed
`R ⊆ Fin d` of size `k` or `k - 1`, the sum of `limitProb a b R S` over all `k`-element subsets
`S ⊆ Fin (d + 1)` equals `1`. -/
theorem sum_limitProb_right {K : Type*} [Field K] {d k : ℕ} {a : Fin (d + 1) → K}
    {b : Fin d → K} (ha : Function.Injective a) (hb : Function.Injective b)
    {R : Finset (Fin d)} (hR : R.card = k ∨ (k ≠ 0 ∧ R.card = k - 1)) :
    ∑ S ∈ (Finset.univ : Finset (Fin (d + 1))).powersetCard k, limitProb a b R S = 1 := by
  let ι := algebraMap (Polynomial K) (FractionRing (Polynomial K))
  let aX : Fin (d + 1) → FractionRing (Polynomial K) := ι.comp Polynomial.C ∘ a
  let bX : Fin (d + 1) → FractionRing (Polynomial K) :=
    Fin.cons (ι Polynomial.X) (ι.comp Polynomial.C ∘ b)
  have haX : Function.Injective aX := injective_liftA ha
  have hbX : Function.Injective bX := injective_liftB hb
  rcases hR with hRk | ⟨hk0, hRk1⟩
  · have hR₀ : (R.map (Fin.succEmb d)).card = k := by simp [hRk]
    have hmul := congrArg (· * ι (linProd R b)) (sum_preProb_right haX hbX hR₀)
    rw [one_mul, Finset.sum_mul] at hmul
    have hpoly :
        (∑ S ∈ (Finset.univ : Finset (Fin (d + 1))).powersetCard k,
          Polynomial.C (limitProb a b R S) * linProd S a) = linProd R b := by
      apply IsFractionRing.injective (Polynomial K) (FractionRing (Polynomial K))
      rw [← hmul, map_sum]
      exact Finset.sum_congr rfl fun S hS =>
        (preProb_lift_mul_notMem a b (hRk.trans (Finset.mem_powersetCard.mp hS).2.symm)).symm
    have hRk_c : (linProd R b).coeff k = 1 := by rw [← hRk]; exact linProd_coeff_card R b
    have hcoeff := congrArg (fun p : Polynomial K => p.coeff k) hpoly
    rw [poly_finset_sum_coeff, hRk_c] at hcoeff
    rw [← hcoeff]
    refine Finset.sum_congr rfl fun S hS => ?_
    have hSc_c : (linProd S a).coeff k = 1 := by
      rw [← (Finset.mem_powersetCard.mp hS).2]; exact linProd_coeff_card S a
    rw [Polynomial.coeff_C_mul, hSc_c, mul_one]
  · have hR₀ : (insert (0 : Fin (d + 1)) (R.map (Fin.succEmb d))).card = k := by
      rw [Finset.card_insert_of_notMem (by simp), Finset.card_map, hRk1]; omega
    have hmul := congrArg (· * ι (linProd Rᶜ b)) (sum_preProb_right haX hbX hR₀)
    rw [one_mul, Finset.sum_mul] at hmul
    have hpoly :
        (∑ S ∈ (Finset.univ : Finset (Fin (d + 1))).powersetCard k,
          Polynomial.C (limitProb a b R S) * linProd Sᶜ a) = linProd Rᶜ b := by
      apply IsFractionRing.injective (Polynomial K) (FractionRing (Polynomial K))
      rw [← hmul, map_sum]
      exact Finset.sum_congr rfl fun S _ => (preProb_lift_mul_mem a b R S).symm
    have hRc : Rᶜ.card = d + 1 - k := by rw [Finset.card_compl, Fintype.card_fin, hRk1]; omega
    have hRc_c : (linProd Rᶜ b).coeff (d + 1 - k) = 1 := by
      rw [← hRc]; exact linProd_coeff_card Rᶜ b
    have hcoeff := congrArg (fun p : Polynomial K => p.coeff (d + 1 - k)) hpoly
    rw [poly_finset_sum_coeff, hRc_c] at hcoeff
    rw [← hcoeff]
    refine Finset.sum_congr rfl fun S hS => ?_
    have hSc : Sᶜ.card = d + 1 - k := by
      rw [Finset.card_compl, Fintype.card_fin, (Finset.mem_powersetCard.mp hS).2]
    have hSc_c : (linProd Sᶜ a).coeff (d + 1 - k) = 1 := by
      rw [← hSc]; exact linProd_coeff_card Sᶜ a
    rw [Polynomial.coeff_C_mul, hSc_c, mul_one]

/-- Algebraic left sum-to-one identity for `limitProb` over an arbitrary field `K`: for fixed
`S ⊆ Fin (d + 1)` of size `k`, the sum of `limitProb a b R S` over all subsets `R ⊆ Fin d` of
size `k` or `k - 1` equals `1`. -/
theorem sum_limitProb_left {K : Type*} [Field K] {d k : ℕ} {a : Fin (d + 1) → K}
    {b : Fin d → K} (ha : Function.Injective a) (hb : Function.Injective b)
    {S : Finset (Fin (d + 1))} (hS : S.card = k) :
    ∑ R ∈ (Finset.univ : Finset (Fin d)).powersetCard k ∪
      (if k = 0 then ∅ else (Finset.univ : Finset (Fin d)).powersetCard (k - 1)),
      limitProb a b R S = 1 := by
  let ι := algebraMap (Polynomial K) (FractionRing (Polynomial K))
  let aX : Fin (d + 1) → FractionRing (Polynomial K) := ι.comp Polynomial.C ∘ a
  let bX : Fin (d + 1) → FractionRing (Polynomial K) :=
    Fin.cons (ι Polynomial.X) (ι.comp Polynomial.C ∘ b)
  have haX : Function.Injective aX := injective_liftA ha
  have hbX : Function.Injective bX := injective_liftB hb
  have hsum := sum_preProb_left haX hbX hS
  rw [← Finset.sum_filter_add_sum_filter_not _
    (fun R₀ : Finset (Fin (d + 1)) => (0 : Fin _) ∈ R₀)] at hsum
  have hsum_not :
      (∑ R₀ ∈ ((Finset.univ : Finset (Fin (d + 1))).powersetCard k).filter
          (fun R₀ => (0 : Fin _) ∉ R₀), preProb aX bX R₀ S) =
      ∑ R ∈ (Finset.univ : Finset (Fin d)).powersetCard k,
        preProb aX bX (R.map (Fin.succEmb d)) S := by
    symm
    refine Finset.sum_bij (fun R _ => R.map (Fin.succEmb d))
      (fun R hR => Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, by simp [(Finset.mem_powersetCard.mp hR).2]⟩, by simp⟩)
      (fun R₁ _ R₂ _ h => by rw [← preimage_succ_map R₁, ← preimage_succ_map R₂, h])
      (fun R₀ hR₀ => ?_) (fun _ _ => rfl)
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hR₀
    have hmap := map_succEmb_preimage_of_notMem hR₀.2
    refine ⟨R₀.preimage Fin.succ (Fin.succ_injective d).injOn,
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, hmap⟩
    rw [← Finset.card_map (Fin.succEmb d), hmap, hR₀.1.2]
  have hsum_mem :
      (∑ R₀ ∈ ((Finset.univ : Finset (Fin (d + 1))).powersetCard k).filter
          (fun R₀ => (0 : Fin _) ∈ R₀), preProb aX bX R₀ S) =
      if k = 0 then 0
      else ∑ R ∈ (Finset.univ : Finset (Fin d)).powersetCard (k - 1),
        preProb aX bX (insert 0 (R.map (Fin.succEmb d))) S := by
    split_ifs with hk0
    · subst hk0
      refine Finset.sum_eq_zero fun R₀ hR₀ => ?_
      rw [Finset.mem_filter, Finset.mem_powersetCard] at hR₀
      exact absurd (Finset.card_eq_zero.mp hR₀.1.2 ▸ hR₀.2) (Finset.notMem_empty 0)
    · symm
      refine Finset.sum_bij (fun R _ => insert 0 (R.map (Fin.succEmb d)))
        (fun R hR => Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
          rw [Finset.card_insert_of_notMem (by simp), Finset.card_map,
            (Finset.mem_powersetCard.mp hR).2]; omega⟩, Finset.mem_insert_self 0 _⟩)
        (fun R₁ _ R₂ _ h => by
          rw [← preimage_succ_insert_zero R₁, ← preimage_succ_insert_zero R₂, h])
        (fun R₀ hR₀ => ?_) (fun _ _ => rfl)
      rw [Finset.mem_filter, Finset.mem_powersetCard] at hR₀
      have hmap := insert_zero_map_succEmb_preimage_of_mem hR₀.2
      refine ⟨R₀.preimage Fin.succ (Fin.succ_injective d).injOn,
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, hmap⟩
      have hcard := congrArg Finset.card hmap
      rw [Finset.card_insert_of_notMem (by simp), Finset.card_map, hR₀.1.2] at hcard; omega
  rw [hsum_mem, hsum_not] at hsum
  have hmul := congrArg (· * ι (linProd (Finset.univ : Finset (Fin d)) b)) hsum
  rw [one_mul, add_mul] at hmul
  have huniv_split : ∀ R : Finset (Fin d),
      linProd (Finset.univ : Finset (Fin d)) b = linProd R b * linProd Rᶜ b := fun R => by
    rw [linProd, linProd, linProd, Finset.prod_mul_prod_compl]
  have hpoly :
      (if k = 0 then (0 : Polynomial K)
        else ∑ R ∈ (Finset.univ : Finset (Fin d)).powersetCard (k - 1),
          Polynomial.C (limitProb a b R S) * (linProd R b * linProd Sᶜ a)) +
      (∑ R ∈ (Finset.univ : Finset (Fin d)).powersetCard k,
        Polynomial.C (limitProb a b R S) * (linProd Rᶜ b * linProd S a)) =
      linProd (Finset.univ : Finset (Fin d)) b := by
    apply IsFractionRing.injective (Polynomial K) (FractionRing (Polynomial K))
    rw [← hmul, map_add]
    congr 1
    · split_ifs with hk0
      · simp
      · rw [map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun R _ => ?_
        symm
        rw [huniv_split R, map_mul ι, mul_comm (ι (linProd R b)), ← mul_assoc,
          preProb_lift_mul_mem a b R S, ← map_mul]
        congr 1; ring
    · rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun R hR => ?_
      symm
      rw [huniv_split R, map_mul ι, ← mul_assoc,
        preProb_lift_mul_notMem a b ((Finset.mem_powersetCard.mp hR).2.trans hS.symm), ← map_mul]
      congr 1; ring
  have hcoeff := congrArg (fun p : Polynomial K => p.coeff d) hpoly
  have hrhs_c : (linProd (Finset.univ : Finset (Fin d)) b).coeff d = 1 := by
    simpa using linProd_coeff_card (Finset.univ : Finset (Fin d)) b
  rw [Polynomial.coeff_add, hrhs_c] at hcoeff
  have hterm2 :
      (∑ R ∈ (Finset.univ : Finset (Fin d)).powersetCard k,
          Polynomial.C (limitProb a b R S) * (linProd Rᶜ b * linProd S a)).coeff d =
      ∑ R ∈ (Finset.univ : Finset (Fin d)).powersetCard k, limitProb a b R S := by
    rw [poly_finset_sum_coeff]
    refine Finset.sum_congr rfl fun R hR => ?_
    have hRc := (Finset.mem_powersetCard.mp hR).2
    have hk_le : k ≤ d := by have := R.card_le_univ; rw [Fintype.card_fin] at this; omega
    have hdeg : Rᶜ.card + S.card = d := by
      rw [Finset.card_compl, Fintype.card_fin, hRc, hS]; omega
    rw [Polynomial.coeff_C_mul, linProd_mul_coeff _ _ _ _ hdeg, mul_one]
  have hterm1 :
      (if k = 0 then (0 : Polynomial K)
        else ∑ R ∈ (Finset.univ : Finset (Fin d)).powersetCard (k - 1),
          Polynomial.C (limitProb a b R S) * (linProd R b * linProd Sᶜ a)).coeff d =
      if k = 0 then 0
      else ∑ R ∈ (Finset.univ : Finset (Fin d)).powersetCard (k - 1), limitProb a b R S := by
    split_ifs with hk0
    · simp
    · rw [poly_finset_sum_coeff]
      refine Finset.sum_congr rfl fun R hR => ?_
      have hRc := (Finset.mem_powersetCard.mp hR).2
      have hk_le : k ≤ d + 1 := by have := S.card_le_univ; rw [Fintype.card_fin] at this; omega
      have hdeg : R.card + Sᶜ.card = d := by
        rw [Finset.card_compl, Fintype.card_fin, hRc, hS]; omega
      rw [Polynomial.coeff_C_mul, linProd_mul_coeff _ _ _ _ hdeg, mul_one]
  rw [hterm1, hterm2] at hcoeff
  split_ifs with hk0
  · subst hk0; simpa using hcoeff
  · have hdisj : Disjoint ((Finset.univ : Finset (Fin d)).powersetCard k)
        ((Finset.univ : Finset (Fin d)).powersetCard (k - 1)) :=
      Finset.disjoint_left.mpr fun R h1 h2 => by
        have h1' := (Finset.mem_powersetCard.mp h1).2
        have h2' := (Finset.mem_powersetCard.mp h2).2
        omega
    rw [Finset.sum_union hdisj, add_comm]
    simpa [hk0] using hcoeff

private theorem tendsto_finset_prod_one {α : Type*} (T : Finset α) (f : α → ℝ → ℝ)
    (hf : ∀ i ∈ T, Filter.Tendsto (f i) Filter.atTop (nhds 1)) :
    Filter.Tendsto (fun x : ℝ => ∏ i ∈ T, f i x) Filter.atTop (nhds 1) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hmul := (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
    rw [mul_one] at hmul
    exact hmul.congr fun x => (Finset.prod_insert ha).symm

private theorem tendsto_prod_one_sub_div {γ : Type*} (T : Finset γ) (w : γ → ℝ) :
    Filter.Tendsto (fun x : ℝ => ∏ i ∈ T, (1 - w i / x)) Filter.atTop (nhds 1) :=
  tendsto_finset_prod_one T _ fun i _ => by
    simpa [sub_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub (Filter.tendsto_id.const_div_atTop (w i))

private theorem prod_sub_eq_pow_mul {γ : Type*} (T : Finset γ) (w : γ → ℝ)
    {x : ℝ} (hx0 : x ≠ 0) :
    ∏ i ∈ T, (x - w i) = x ^ T.card * ∏ i ∈ T, (1 - w i / x) := by
  have hc : ∏ i ∈ T, (x - w i) = ∏ i ∈ T, (x * (1 - w i / x)) :=
    Finset.prod_congr rfl fun i _ => by rw [mul_sub, mul_one, mul_div_cancel₀ _ hx0]
  rw [hc, Finset.prod_mul_distrib, Finset.prod_const]

private theorem tendsto_prod_sub_div_prod_sub {α β : Type*} {A : Finset α} {B : Finset β}
    (hcard : A.card = B.card) (u : α → ℝ) (v : β → ℝ) :
    Filter.Tendsto (fun x : ℝ => (∏ i ∈ A, (x - u i)) / (∏ j ∈ B, (x - v j)))
      Filter.atTop (nhds 1) := by
  have hdiv := (tendsto_prod_one_sub_div A u).div (tendsto_prod_one_sub_div B v) one_ne_zero
  rw [div_one] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
  have hx0 : x ≠ 0 := ne_of_gt hx
  change (∏ i ∈ A, (1 - u i / x)) / (∏ j ∈ B, (1 - v j / x)) = _
  rw [prod_sub_eq_pow_mul A u hx0, prod_sub_eq_pow_mul B v hx0, hcard,
    mul_div_mul_left _ _ (pow_ne_zero B.card hx0)]

/-- Real analytic limit of `preProb` as the distinguished variable `b_0 → +∞`, yielding
`limitProb` on the preimage of `R₀` under `Fin.succ`. -/
theorem tendsto_preProb_atTop {d : ℕ} (a : Fin (d + 1) → ℝ) (b : Fin d → ℝ)
    {R₀ S : Finset (Fin (d + 1))} (hRS : R₀.card = S.card) :
    Filter.Tendsto (fun x : ℝ => preProb a (Fin.cons x b) R₀ S) Filter.atTop
      (nhds (limitProb a b (R₀.preimage Fin.succ (Fin.succ_injective d).injOn) S)) := by
  set R : Finset (Fin d) := R₀.preimage Fin.succ (Fin.succ_injective d).injOn
  by_cases h0 : (0 : Fin (d + 1)) ∈ R₀
  · have hR₀ : R₀ = insert 0 (R.map (Fin.succEmb d)) :=
      (insert_zero_map_succEmb_preimage_of_mem h0).symm
    have hcard : Sᶜ.card = Rᶜ.card := by
      have h1 := congrArg Finset.card hR₀
      rw [Finset.card_insert_of_notMem (by simp), Finset.card_map] at h1
      rw [Finset.card_compl, Finset.card_compl, Fintype.card_fin, Fintype.card_fin]; omega
    have hlim := (tendsto_prod_sub_div_prod_sub hcard a b).mul_const (limitProb a b R S)
    rw [one_mul] at hlim
    exact hlim.congr fun x => by rw [hR₀, preProb_finCons_of_mem]
  · have hR₀ : R₀ = R.map (Fin.succEmb d) := (map_succEmb_preimage_of_notMem h0).symm
    have hcard : S.card = R.card := by
      have h1 := congrArg Finset.card hR₀; rw [Finset.card_map] at h1; omega
    have hlim := (tendsto_prod_sub_div_prod_sub hcard a b).mul_const (limitProb a b R S)
    rw [one_mul] at hlim
    exact hlim.congr fun x => by rw [hR₀, preProb_finCons_of_notMem _ _ _ hcard.symm]

/-! ### 3. Sum-to-One Identities for Local Forward and Backward Probabilities -/

/-- Realization of `fwdProbIdx` as a specialization of `limitProb` at the Quebecois corner
monomials `O_j`, `R_i` (`i ∈ R`), and `I_i` (`i ∉ R`). -/
theorem fwdProbIdx_eq_limitProb {K : Type*} [Field K] (q t : K)
    (lam rho : YoungDiagram) (hcompat : IsCompatiblePair lam rho)
    (R : Finset (Fin (remCount lam rho))) (S : Finset (Fin (remCount lam rho + 1))) :
    fwdProbIdx q t lam rho hcompat R S =
      limitProb (fun j => ptVal q t (ptO lam rho hcompat j))
        (fun i => if i ∈ R then ptVal q t (ptR lam rho i) else ptVal q t (ptI lam rho i))
        R S := by
  rw [fwdProbIdx_def, limitProb_def]
  congr 1
  · refine Finset.prod_congr rfl fun s _ => ?_
    congr 1
    exact Finset.prod_congr rfl fun i hi => by simp [Finset.mem_compl.mp hi]
  · refine Finset.prod_congr rfl fun r hr => ?_
    congr 1
    · exact Finset.prod_congr rfl fun j _ => by simp [hr]
    · exact Finset.prod_congr rfl fun i hi => by simp [hr, Finset.mem_compl.mp hi]

/-- Realization of `bwdProbIdx` as a specialization of `limitProb` at the Quebecois corner
monomials `S̄_j` (`j ∈ S`), `O_j` (`j ∉ S`), and `I_i`. -/
theorem bwdProbIdx_eq_limitProb {K : Type*} [Field K] (q t : K)
    (lam rho : YoungDiagram) (hcompat : IsCompatiblePair lam rho)
    (R : Finset (Fin (remCount lam rho))) (S : Finset (Fin (remCount lam rho + 1))) :
    bwdProbIdx q t lam rho hcompat R S =
      limitProb
        (fun j => if j ∈ S then ptVal q t (ptSbar lam rho hcompat j)
          else ptVal q t (ptO lam rho hcompat j))
        (fun i => ptVal q t (ptI lam rho i)) R S := by
  rw [bwdProbIdx_def, limitProb_def]
  congr 1
  · refine Finset.prod_congr rfl fun s hs => ?_
    congr 1
    · exact Finset.prod_congr rfl fun i _ => by simp [hs]
    · exact Finset.prod_congr rfl fun j hj => by simp [hs, Finset.mem_compl.mp hj]
  · refine Finset.prod_congr rfl fun r _ => ?_
    congr 1
    exact Finset.prod_congr rfl fun j hj => by simp [Finset.mem_compl.mp hj]

private theorem injective_ptVal_ptO {K : Type*} [Field K] {q t : K} (hqt : IsGenericQT q t)
    (lam rho : YoungDiagram) (hcompat : IsCompatiblePair lam rho) :
    Function.Injective (fun j => ptVal q t (ptO lam rho hcompat j)) := by
  intro j₁ j₂ heq
  simp only [ptO_def] at heq
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ptVal_sub_ne_zero_of_ptLt hqt (ptLt_O_O hcompat hlt) (sub_eq_zero.mpr heq)
  · exact ptVal_sub_ne_zero_of_ptLt_symm hqt (ptLt_O_O hcompat hgt) (sub_eq_zero.mpr heq)

private theorem injective_ptVal_ptI {K : Type*} [Field K] {q t : K} (hqt : IsGenericQT q t)
    (lam rho : YoungDiagram) :
    Function.Injective (fun i => ptVal q t (ptI lam rho i)) := by
  intro i₁ i₂ heq
  simp only [ptI_def] at heq
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ptVal_sub_ne_zero_of_ptLt hqt (ptLt_I_I hlt) (sub_eq_zero.mpr heq)
  · exact ptVal_sub_ne_zero_of_ptLt_symm hqt (ptLt_I_I hgt) (sub_eq_zero.mpr heq)

private theorem injective_ptVal_fwdB {K : Type*} [Field K] {q t : K} (hqt : IsGenericQT q t)
    (lam rho : YoungDiagram) (R : Finset (Fin (remCount lam rho))) :
    Function.Injective (fun i =>
      if i ∈ R then ptVal q t (ptR lam rho i) else ptVal q t (ptI lam rho i)) := by
  intro i₁ i₂ heq
  by_contra hne
  have hlt_case : ∀ a b : Fin (remCount lam rho), a < b →
      (if a ∈ R then ptVal q t (ptR lam rho a) else ptVal q t (ptI lam rho a)) ≠
      (if b ∈ R then ptVal q t (ptR lam rho b) else ptVal q t (ptI lam rho b)) := by
    intro a b hab
    simp only [ptR_def, ptI_def]
    split_ifs
    · exact sub_ne_zero.mp (ptVal_sub_ne_zero_of_ptLt hqt (ptLt_R_R hab))
    · exact sub_ne_zero.mp (ptVal_sub_ne_zero_of_ptLt hqt (ptLt_R_I hab))
    · exact sub_ne_zero.mp (ptVal_sub_ne_zero_of_ptLt hqt (ptLt_I_R hab))
    · exact sub_ne_zero.mp (ptVal_sub_ne_zero_of_ptLt hqt (ptLt_I_I hab))
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hlt_case i₁ i₂ hlt heq
  · exact hlt_case i₂ i₁ hgt heq.symm

private theorem injective_ptVal_bwdA {K : Type*} [Field K] {q t : K} (hqt : IsGenericQT q t)
    (lam rho : YoungDiagram) (hcompat : IsCompatiblePair lam rho)
    (S : Finset (Fin (remCount lam rho + 1))) :
    Function.Injective (fun j =>
      if j ∈ S then ptVal q t (ptSbar lam rho hcompat j)
      else ptVal q t (ptO lam rho hcompat j)) := by
  intro j₁ j₂ heq
  by_contra hne
  have hlt_case : ∀ a b : Fin (remCount lam rho + 1), a < b →
      (if a ∈ S then ptVal q t (ptSbar lam rho hcompat a)
        else ptVal q t (ptO lam rho hcompat a)) ≠
      (if b ∈ S then ptVal q t (ptSbar lam rho hcompat b)
        else ptVal q t (ptO lam rho hcompat b)) := by
    intro a b hab
    simp only [ptSbar_def, ptO_def]
    split_ifs
    · exact sub_ne_zero.mp (ptVal_sub_ne_zero_of_ptLt hqt (ptLt_Sbar_Sbar hcompat hab))
    · exact sub_ne_zero.mp (ptVal_sub_ne_zero_of_ptLt hqt (ptLt_Sbar_O hcompat hab))
    · exact sub_ne_zero.mp (ptVal_sub_ne_zero_of_ptLt hqt (ptLt_O_Sbar hcompat hab))
    · exact sub_ne_zero.mp (ptVal_sub_ne_zero_of_ptLt hqt (ptLt_O_O hcompat hab))
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hlt_case j₁ j₂ hlt heq
  · exact hlt_case j₂ j₁ hgt heq.symm

/-- Index-level forward sum-to-one identity: under generic `(q, t)`, for each subset `R` of
removable corners of cardinality `k` or `k - 1`, the forward probabilities `fwdProbIdx` summed
over all `k`-element subsets `S` of addable corners equal `1`. -/
theorem sum_fwdProbIdx_eq_one {K : Type*} [Field K] {q t : K} (hqt : IsGenericQT q t)
    (lam rho : YoungDiagram) (hcompat : IsCompatiblePair lam rho) {k : ℕ}
    {R : Finset (Fin (remCount lam rho))} (hR : R.card = k ∨ (k ≠ 0 ∧ R.card = k - 1)) :
    ∑ S ∈ (Finset.univ : Finset (Fin (remCount lam rho + 1))).powersetCard k,
      fwdProbIdx q t lam rho hcompat R S = 1 :=
  (Finset.sum_congr rfl fun S _ => fwdProbIdx_eq_limitProb q t lam rho hcompat R S).trans
    (sum_limitProb_right (injective_ptVal_ptO hqt lam rho hcompat)
      (injective_ptVal_fwdB hqt lam rho R) hR)

/-- Index-level backward sum-to-one identity: under generic `(q, t)`, for each `k`-element subset
`S` of addable corners, the backward probabilities `bwdProbIdx` summed over all subsets `R` of
removable corners of cardinality `k` or `k - 1` equal `1`. -/
theorem sum_bwdProbIdx_eq_one {K : Type*} [Field K] {q t : K} (hqt : IsGenericQT q t)
    (lam rho : YoungDiagram) (hcompat : IsCompatiblePair lam rho) {k : ℕ}
    {S : Finset (Fin (remCount lam rho + 1))} (hS : S.card = k) :
    ∑ R ∈ (Finset.univ : Finset (Fin (remCount lam rho))).powersetCard k ∪
      (if k = 0 then ∅
        else (Finset.univ : Finset (Fin (remCount lam rho))).powersetCard (k - 1)),
      bwdProbIdx q t lam rho hcompat R S = 1 :=
  (Finset.sum_congr rfl fun R _ => bwdProbIdx_eq_limitProb q t lam rho hcompat R S).trans
    (sum_limitProb_left (injective_ptVal_bwdA hqt lam rho hcompat S)
      (injective_ptVal_ptI hqt lam rho) hS)

/-- Partition-level forward sum-to-one identity: under generic `(q, t)`, for every partition
`mu ∈ DSetUnion lam rho k`, the forward local transition probabilities summed over
`nu ∈ USet lam rho k` equal `1`. -/
theorem sum_fwdProb_USet_eq_one {K : Type*} [Field K] {q t : K} (hqt : IsGenericQT q t)
    {lam rho mu : YoungDiagram} {k : ℕ} (hmu : mu ∈ DSetUnion lam rho k) :
    ∑ nu ∈ USet lam rho k, fwdProb q t lam rho mu nu = 1 := by
  have hcompat : IsCompatiblePair lam rho := isCompatiblePair_of_mem_DSetUnion hmu
  obtain ⟨⟨R, hR⟩, hmu_eq⟩ := (muOfIdxUnionEquiv lam rho hcompat k).surjective ⟨mu, hmu⟩
  have hmu_val : muOfIdx lam rho R = mu := by
    simpa only [muOfIdxUnionEquiv_apply] using congrArg Subtype.val hmu_eq
  rw [← hmu_val]
  have hsum :
      ∑ nu ∈ USet lam rho k, fwdProb q t lam rho (muOfIdx lam rho R) nu =
      ∑ S ∈ (Finset.univ : Finset (Fin (remCount lam rho + 1))).powersetCard k,
        fwdProbIdx q t lam rho hcompat R S := by
    symm
    refine Finset.sum_bij (fun S _ => nuOfIdx lam rho hcompat S)
      (fun S hS => nuOfIdx_mem_USet_of_card hcompat (Finset.mem_powersetCard.mp hS).2)
      (fun S₁ _ S₂ _ h => by
        rw [← addIdxOf_nuOfIdx lam rho hcompat S₁, ← addIdxOf_nuOfIdx lam rho hcompat S₂, h])
      (fun nu hnu => ?_)
      (fun S _ => (fwdProb_muOfIdx_nuOfIdx q t hcompat R S).symm)
    obtain ⟨⟨S, hS⟩, hnu_eq⟩ := (nuOfIdxEquiv lam rho hcompat k).surjective ⟨nu, hnu⟩
    exact ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS⟩, by
      simpa only [nuOfIdxEquiv_apply] using congrArg Subtype.val hnu_eq⟩
  rw [hsum]
  exact sum_fwdProbIdx_eq_one hqt lam rho hcompat hR

/-- Partition-level backward sum-to-one identity: under generic `(q, t)`, for every partition
`nu ∈ USet lam rho k`, the backward local transition probabilities summed over
`mu ∈ DSetUnion lam rho k` equal `1`. -/
theorem sum_bwdProb_DSetUnion_eq_one {K : Type*} [Field K] {q t : K} (hqt : IsGenericQT q t)
    {lam rho nu : YoungDiagram} {k : ℕ} (hnu : nu ∈ USet lam rho k) :
    ∑ mu ∈ DSetUnion lam rho k, bwdProb q t lam rho mu nu = 1 := by
  have hcompat : IsCompatiblePair lam rho := isCompatiblePair_of_mem_USet hnu
  obtain ⟨⟨S, hS⟩, hnu_eq⟩ := (nuOfIdxEquiv lam rho hcompat k).surjective ⟨nu, hnu⟩
  have hnu_val : nuOfIdx lam rho hcompat S = nu := by
    simpa only [nuOfIdxEquiv_apply] using congrArg Subtype.val hnu_eq
  rw [← hnu_val]
  have hsum :
      ∑ mu ∈ DSetUnion lam rho k, bwdProb q t lam rho mu (nuOfIdx lam rho hcompat S) =
      ∑ R ∈ (Finset.univ : Finset (Fin (remCount lam rho))).powersetCard k ∪
        (if k = 0 then ∅
          else (Finset.univ : Finset (Fin (remCount lam rho))).powersetCard (k - 1)),
        bwdProbIdx q t lam rho hcompat R S := by
    symm
    refine Finset.sum_bij (fun R _ => muOfIdx lam rho R)
      (fun R hR => ?_)
      (fun R₁ _ R₂ _ h => by
        rw [← remIdxOf_muOfIdx lam rho R₁, ← remIdxOf_muOfIdx lam rho R₂, h])
      (fun mu hmu => ?_)
      (fun R _ => (bwdProb_muOfIdx_nuOfIdx q t hcompat R S).symm)
    · rw [Finset.mem_union] at hR
      refine muOfIdx_mem_DSetUnion hcompat ?_
      rcases hR with h1 | h2
      · exact Or.inl (Finset.mem_powersetCard.mp h1).2
      · by_cases hk0 : k = 0
        · simp [hk0] at h2
        · simp only [hk0, ↓reduceIte, Finset.mem_powersetCard] at h2
          exact Or.inr ⟨hk0, h2.2⟩
    · obtain ⟨⟨R, hR⟩, hmu_eq⟩ := (muOfIdxUnionEquiv lam rho hcompat k).surjective ⟨mu, hmu⟩
      refine ⟨R, ?_, by simpa only [muOfIdxUnionEquiv_apply] using congrArg Subtype.val hmu_eq⟩
      rw [Finset.mem_union]
      rcases hR with h1 | ⟨hk0, h2⟩
      · exact Or.inl (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, h1⟩)
      · exact Or.inr (by simp [hk0, Finset.mem_powersetCard, h2])
  rw [hsum]
  exact sum_bwdProbIdx_eq_one hqt lam rho hcompat hS

end Papers.arxiv_2403_16243
