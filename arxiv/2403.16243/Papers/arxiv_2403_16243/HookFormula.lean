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

public import Papers.arxiv_2403_16243.CellWeights
public import Papers.arxiv_2403_16243.ProbDefs
import Papers.arxiv_2403_16243.HookPieces

import all Papers.arxiv_2403_16243.CellWeights
import all Papers.arxiv_2403_16243.ProbDefs
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hook-Length Formula for Local Probabilities and Detailed Balance

This module proves the monomial equality `τ̄_{R, S} = τ_{R, S}` for valid cardinality pairs,
expresses the rational probability factors `ζ_{R, S}` and `ζ̄_{R, S}` in terms of `(q, t)`-hook
lengths via `α`, `β`, `γ`, `ᾱ`, `β̄`, establishes the hook-length formulas for forward and
backward local transition probabilities, and deduces the local detailed-balance ratio
`ω_{λ, ρ}(μ) / ω̄_{λ, ρ}(ν) = p̄_{R, S} / p_{R, S}` together with its partition-level form.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2403_16243

open scoped BigOperators
open YoungDiagram

/-! ### 1. Equality of Monomial Factors `τ̄_{R, S} = τ_{R, S}` -/

private theorem card_fin_ge {n : ℕ} (k : ℕ) :
    (Finset.univ.filter fun j : Fin n => k ≤ j.1).card = n - k := by
  rw [← Nat.card_Ico k n]
  exact Finset.card_bij (fun j _ => j.1)
    (fun j hj => Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hj).2, j.2⟩)
    (fun _ _ _ _ h => Fin.ext h) (fun m hm => let ⟨h1, h2⟩ := Finset.mem_Ico.mp hm
      ⟨⟨m, h2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, rfl⟩)

private theorem card_compl_filter {α : Type*} [Fintype α] [DecidableEq α]
    (A : Finset α) (P : α → Prop) [DecidablePred P] :
    ((Aᶜ.filter P).card : ℤ) = ((Finset.univ.filter P).card : ℤ) - ((A.filter P).card : ℤ) := by
  have hd : Disjoint (A.filter P) (Aᶜ.filter P) := Finset.disjoint_left.mpr fun _ h1 h2 =>
    (Finset.mem_compl.mp (Finset.mem_filter.mp h2).1) (Finset.mem_filter.mp h1).1
  have hu : A.filter P ∪ Aᶜ.filter P = Finset.univ.filter P := by
    ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_compl, Finset.mem_univ,
      true_and]; tauto
  have := Finset.card_union_of_disjoint hd; rw [hu] at this; omega

private theorem two_mul_sum_card_lt {n : ℕ} (A : Finset (Fin n)) :
    2 * ∑ x ∈ A, ((A.filter fun y => x.1 < y.1).card : ℤ) =
      (A.card : ℤ) * ((A.card : ℤ) - 1) := by
  have h1 : ∑ x ∈ A, (A.filter fun y => x.1 < y.1).card =
      ∑ x ∈ A, ∑ y ∈ A, if x.1 < y.1 then 1 else 0 :=
    Finset.sum_congr rfl fun _ _ => Finset.card_filter _ _
  have h2 : ∑ x ∈ A, (A.filter fun y => x.1 < y.1).card =
      ∑ x ∈ A, ∑ y ∈ A, if y.1 < x.1 then 1 else 0 := by rw [h1, Finset.sum_comm]
  have hd : A.card = ∑ x ∈ A, ∑ y ∈ A, if x.1 = y.1 then 1 else 0 :=
    (by simp : A.card = ∑ _x ∈ A, 1).trans (Finset.sum_congr rfl fun x hx => by
      rw [Finset.sum_congr rfl fun y _ =>
        if_congr ⟨fun h => Fin.ext h.symm, fun h => by rw [h]⟩ rfl rfl,
        Finset.sum_ite_eq' A x]; simp [hx])
  have hnat : 2 * ∑ x ∈ A, (A.filter fun y => x.1 < y.1).card + A.card = A.card * A.card := by
    calc _ = ((∑ x ∈ A, ∑ y ∈ A, if x.1 < y.1 then 1 else 0) +
              ∑ x ∈ A, ∑ y ∈ A, if y.1 < x.1 then 1 else 0) +
              ∑ x ∈ A, ∑ y ∈ A, if x.1 = y.1 then 1 else 0 := by
            rw [two_mul]; exact congrArg₂ (· + ·) (congrArg₂ (· + ·) h1 h2) hd
      _ = ∑ _x ∈ A, ∑ _y ∈ A, 1 := by
            simp only [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by
              split_ifs <;> omega
      _ = A.card * A.card := by simp [smul_eq_mul]
  have : (2 * ∑ x ∈ A, ((A.filter fun y => x.1 < y.1).card : ℤ)) + (A.card : ℤ) =
      (A.card : ℤ) * (A.card : ℤ) := by exact_mod_cast hnat
  linarith

private theorem sum_le_add_sum_gt {d : ℕ} (R : Finset (Fin d)) (S : Finset (Fin (d + 1))) :
    (∑ s ∈ S, ((R.filter fun r => s.1 ≤ r.1).card : ℤ)) +
      (∑ r ∈ R, ((S.filter fun s => r.1 < s.1).card : ℤ)) = (S.card : ℤ) * (R.card : ℤ) := by
  have hnat : (∑ s ∈ S, (R.filter fun r => s.1 ≤ r.1).card) +
      (∑ r ∈ R, (S.filter fun s => r.1 < s.1).card) = S.card * R.card := by
    rw [Finset.sum_congr rfl fun _ _ => Finset.card_filter _ _,
      Finset.sum_congr rfl fun _ _ => Finset.card_filter _ _,
      Finset.sum_comm (s := R), ← Finset.sum_add_distrib]
    calc _ = ∑ _s ∈ S, ∑ _r ∈ R, 1 := Finset.sum_congr rfl fun _ _ => by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> omega
      _ = S.card * R.card := by simp [smul_eq_mul]
  exact_mod_cast hnat

private theorem sum_expS_add_sum_expR_eq_zero {d : ℕ} (R : Finset (Fin d))
    (S : Finset (Fin (d + 1))) (hcard : S.card = R.card ∨ S.card = R.card + 1) :
    (∑ s ∈ S, expS R S s) + (∑ r ∈ R, expR R S r) = 0 := by
  have hS : ∑ s ∈ S, expS R S s = (∑ s ∈ S, ((S.filter fun j => s.1 < j.1).card : ℤ)) -
      (∑ s ∈ S, ((R.filter fun i => s.1 ≤ i.1).card : ℤ)) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun s _ => ?_
    have hgt : (Finset.univ.filter fun j : Fin (d + 1) => s.1 < j.1).card = d - s.1 := by
      simpa only [Nat.succ_le_iff, Nat.add_sub_add_right] using card_fin_ge (n := d + 1) (s.1 + 1)
    change ((Rᶜ.filter fun i => s.1 ≤ i.1).card : ℤ) -
      ((Sᶜ.filter fun j => s.1 < j.1).card : ℤ) = _
    rw [card_compl_filter R, card_compl_filter S, card_fin_ge, hgt]; ring
  have hR : ∑ r ∈ R, expR R S r = (R.card : ℤ) +
      (∑ r ∈ R, ((R.filter fun i => r.1 < i.1).card : ℤ)) -
        (∑ r ∈ R, ((S.filter fun j => r.1 < j.1).card : ℤ)) := by
    rw [show (R.card : ℤ) = ∑ _r ∈ R, (1 : ℤ) by simp, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun r _ => ?_
    have h1 : (Finset.univ.filter fun j : Fin (d + 1) => r.1 < j.1).card = d - r.1 := by
      simpa only [Nat.succ_le_iff, Nat.add_sub_add_right] using card_fin_ge (n := d + 1) (r.1 + 1)
    have h2 : (Finset.univ.filter fun i : Fin d => r.1 < i.1).card = d - (r.1 + 1) := by
      simpa only [Nat.succ_le_iff] using card_fin_ge (n := d) (r.1 + 1)
    change ((Sᶜ.filter fun j => r.1 < j.1).card : ℤ) -
      ((Rᶜ.filter fun i => r.1 < i.1).card : ℤ) = _
    rw [card_compl_filter S, card_compl_filter R, h1, h2]
    have := r.2; have : ((d - r.1 : ℕ) : ℤ) = ((d - (r.1 + 1) : ℕ) : ℤ) + 1 := by omega
    linarith
  have := two_mul_sum_card_lt S; have := two_mul_sum_card_lt R; have := sum_le_add_sum_gt R S
  have hmul : 2 * ((∑ s ∈ S, expS R S s) + (∑ r ∈ R, expR R S r)) =
      ((S.card : ℤ) - (R.card : ℤ)) * ((S.card : ℤ) - (R.card : ℤ) - 1) := by linarith
  rcases hcard with h | h
  · have h' : (S.card : ℤ) = (R.card : ℤ) := by exact_mod_cast h
    rw [h'] at hmul; linarith
  · have h' : (S.card : ℤ) = (R.card : ℤ) + 1 := by exact_mod_cast h
    rw [h'] at hmul; linarith

private theorem prod_const_zpow {α K : Type*} [Field K] (A : Finset α) {c : K} (hc : c ≠ 0)
    (f : α → ℤ) : ∏ a ∈ A, c ^ f a = c ^ (∑ a ∈ A, f a) := by
  classical induction A using Finset.induction with
  | empty => simp
  | insert _ _ ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ hc]

/-- When `|S| = |R|` or `|S| = |R| + 1`, the companion monomial factor `τ̄_{R, S}` equals
`τ_{R, S}`. -/
theorem tauBarIdx_eq_tauIdx {K : Type*} [Field K] {q t : K} (hq : q ≠ 0) (ht : t ≠ 0)
    (lam rho : YoungDiagram) (hcompat : IsCompatiblePair lam rho)
    (R : Finset (Fin (remCount lam rho))) (S : Finset (Fin (remCount lam rho + 1)))
    (hcard : S.card = R.card ∨ S.card = R.card + 1) :
    tauBarIdx q t lam rho hcompat R S = tauIdx q t lam rho hcompat R S := by
  have hc : q⁻¹ * t ≠ 0 := mul_ne_zero (inv_ne_zero hq) ht
  have hS : ∏ s ∈ S, (ptVal q t (ptSbar lam rho hcompat s)) ^ expS R S s =
      (q⁻¹ * t) ^ (∑ s ∈ S, expS R S s) *
        ∏ s ∈ S, (ptVal q t (ptO lam rho hcompat s)) ^ expS R S s := by
    rw [← prod_const_zpow S hc, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun s _ => by rw [ptVal_ptSbar_eq hq ht, mul_zpow]
  have hR : ∏ r ∈ R, (ptVal q t (ptI lam rho r)) ^ expR R S r =
      (q⁻¹ * t) ^ (∑ r ∈ R, expR R S r) *
        ∏ r ∈ R, (ptVal q t (ptR lam rho r)) ^ expR R S r := by
    rw [← prod_const_zpow R hc, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun r _ => by rw [ptVal_ptI_eq hq ht, mul_zpow]
  have hpow : (q⁻¹ * t) ^ (∑ s ∈ S, expS R S s) * (q⁻¹ * t) ^ (∑ r ∈ R, expR R S r) = 1 := by
    rw [← zpow_add₀ hc, sum_expS_add_sum_expR_eq_zero R S hcard, zpow_zero]
  change (∏ s ∈ S, _) * (∏ r ∈ R, _) * _ * _ = (∏ s ∈ S, _) * (∏ r ∈ R, _) * _ * _
  rw [hS, hR]
  have hr : ∀ a b c d e f : K, a * b = 1 → (a * c) * (b * d) * e * f = c * d * e * f :=
    fun a b c d e f h => by calc _ = (a * b) * (c * d * e * f) := by ring
      _ = _ := by rw [h, one_mul]
  exact hr _ _ _ _ _ _ hpow

/-! ### 2. Hook-Length Weight Factors `α`, `β`, `γ`, `ᾱ`, `β̄` -/

section HookWeightDefs

variable {K : Type*} [Field K]

/-- The outer hook-length factor `α_{λ, ρ, ν}` built from `ν / (λ ⊔ ρ)`. -/
def alphaWeight (q t : K) (lam rho nu : YoungDiagram) : K :=
  (∏ c ∈ rowCells nu (lam ⊔ rho) \ colCells (lam ⊔ rho) rho, hl q t lam c / hl q t nu c) *
  (∏ c ∈ colCells nu (lam ⊔ rho) \ rowCells (lam ⊔ rho) lam, ha q t rho c / ha q t nu c)

/-- The inner hook-length factor `β_{μ, λ, ρ}` built from `(λ ⊓ ρ) / μ`. -/
def betaWeight (q t : K) (mu lam rho : YoungDiagram) : K :=
  (∏ c ∈ rowCells (lam ⊓ rho) mu \ colCells lam (lam ⊓ rho), hl q t rho c / hl q t mu c) *
  (∏ c ∈ colCells (lam ⊓ rho) mu \ rowCells rho (lam ⊓ rho), ha q t lam c / ha q t mu c)

/-- The intersection hook-length factor `γ_{μ, λ, ρ, ν}`. -/
def gammaWeight (q t : K) (mu lam rho nu : YoungDiagram) : K :=
  ((∏ c ∈ rowCells nu (lam ⊔ rho) ∩ colCells (lam ⊓ rho) mu, hl q t lam c * ha q t lam c) *
   (∏ c ∈ colCells nu (lam ⊔ rho) ∩ rowCells (lam ⊓ rho) mu, hl q t rho c * ha q t rho c)) /
  ((∏ c ∈ rowCells nu (lam ⊔ rho) ∩ colCells nu (lam ⊔ rho), hl q t nu c * ha q t nu c) *
   (∏ c ∈ rowCells (lam ⊓ rho) mu ∩ colCells (lam ⊓ rho) mu, hl q t mu c * ha q t mu c))

/-- The companion outer hook-length factor `ᾱ_{λ, ρ, ν}` with `h^ℓ` and `h^a` interchanged. -/
def alphaBarWeight (q t : K) (lam rho nu : YoungDiagram) : K :=
  (∏ c ∈ rowCells nu (lam ⊔ rho) \ colCells (lam ⊔ rho) rho, ha q t lam c / ha q t nu c) *
  (∏ c ∈ colCells nu (lam ⊔ rho) \ rowCells (lam ⊔ rho) lam, hl q t rho c / hl q t nu c)

/-- The companion inner hook-length factor `β̄_{μ, λ, ρ}` with `h^ℓ` and `h^a` interchanged. -/
def betaBarWeight (q t : K) (mu lam rho : YoungDiagram) : K :=
  (∏ c ∈ rowCells (lam ⊓ rho) mu \ colCells lam (lam ⊓ rho), ha q t rho c / ha q t mu c) *
  (∏ c ∈ colCells (lam ⊓ rho) mu \ rowCells rho (lam ⊓ rho), hl q t lam c / hl q t mu c)

/-- Defining formula for `alphaWeight`. -/
theorem alphaWeight_def (q t : K) (lam rho nu : YoungDiagram) : alphaWeight q t lam rho nu =
    (∏ c ∈ rowCells nu (lam ⊔ rho) \ colCells (lam ⊔ rho) rho, hl q t lam c / hl q t nu c) *
    (∏ c ∈ colCells nu (lam ⊔ rho) \ rowCells (lam ⊔ rho) lam, ha q t rho c / ha q t nu c) := by
  rfl

/-- Defining formula for `betaWeight`. -/
theorem betaWeight_def (q t : K) (mu lam rho : YoungDiagram) : betaWeight q t mu lam rho =
    (∏ c ∈ rowCells (lam ⊓ rho) mu \ colCells lam (lam ⊓ rho), hl q t rho c / hl q t mu c) *
    (∏ c ∈ colCells (lam ⊓ rho) mu \ rowCells rho (lam ⊓ rho), ha q t lam c / ha q t mu c) := by
  rfl

/-- Defining formula for `gammaWeight`. -/
theorem gammaWeight_def (q t : K) (mu lam rho nu : YoungDiagram) : gammaWeight q t mu lam rho nu =
    ((∏ c ∈ rowCells nu (lam ⊔ rho) ∩ colCells (lam ⊓ rho) mu, hl q t lam c * ha q t lam c) *
     (∏ c ∈ colCells nu (lam ⊔ rho) ∩ rowCells (lam ⊓ rho) mu, hl q t rho c * ha q t rho c)) /
    ((∏ c ∈ rowCells nu (lam ⊔ rho) ∩ colCells nu (lam ⊔ rho), hl q t nu c * ha q t nu c) *
     (∏ c ∈ rowCells (lam ⊓ rho) mu ∩ colCells (lam ⊓ rho) mu, hl q t mu c * ha q t mu c)) := by
  rfl

/-- Defining formula for `alphaBarWeight`. -/
theorem alphaBarWeight_def (q t : K) (lam rho nu : YoungDiagram) : alphaBarWeight q t lam rho nu =
    (∏ c ∈ rowCells nu (lam ⊔ rho) \ colCells (lam ⊔ rho) rho, ha q t lam c / ha q t nu c) *
    (∏ c ∈ colCells nu (lam ⊔ rho) \ rowCells (lam ⊔ rho) lam, hl q t rho c / hl q t nu c) := by
  rfl

/-- Defining formula for `betaBarWeight`. -/
theorem betaBarWeight_def (q t : K) (mu lam rho : YoungDiagram) : betaBarWeight q t mu lam rho =
    (∏ c ∈ rowCells (lam ⊓ rho) mu \ colCells lam (lam ⊓ rho), ha q t rho c / ha q t mu c) *
    (∏ c ∈ colCells (lam ⊓ rho) mu \ rowCells rho (lam ⊓ rho), hl q t lam c / hl q t mu c) := by
  rfl

private theorem prod_div_ne_zero {S : Finset (ℕ × ℕ)} {f g : ℕ × ℕ → K}
    (hf : ∀ c, f c ≠ 0) (hg : ∀ c, g c ≠ 0) : ∏ c ∈ S, f c / g c ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun c _ => div_ne_zero (hf c) (hg c)

private theorem prod_mul_ne_zero {S : Finset (ℕ × ℕ)} {f g : ℕ × ℕ → K}
    (hf : ∀ c, f c ≠ 0) (hg : ∀ c, g c ≠ 0) : ∏ c ∈ S, f c * g c ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun c _ => mul_ne_zero (hf c) (hg c)

/-- Under generic `(q, t)`, `alphaWeight` is nonzero. -/
theorem alphaWeight_ne_zero {q t : K} (hqt : IsGenericQT q t) (lam rho nu : YoungDiagram) :
    alphaWeight q t lam rho nu ≠ 0 :=
  mul_ne_zero (prod_div_ne_zero (hl_ne_zero hqt lam) (hl_ne_zero hqt nu))
    (prod_div_ne_zero (ha_ne_zero hqt rho) (ha_ne_zero hqt nu))

/-- Under generic `(q, t)`, `betaWeight` is nonzero. -/
theorem betaWeight_ne_zero {q t : K} (hqt : IsGenericQT q t) (mu lam rho : YoungDiagram) :
    betaWeight q t mu lam rho ≠ 0 :=
  mul_ne_zero (prod_div_ne_zero (hl_ne_zero hqt rho) (hl_ne_zero hqt mu))
    (prod_div_ne_zero (ha_ne_zero hqt lam) (ha_ne_zero hqt mu))

/-- Under generic `(q, t)`, `gammaWeight` is nonzero. -/
theorem gammaWeight_ne_zero {q t : K} (hqt : IsGenericQT q t) (mu lam rho nu : YoungDiagram) :
    gammaWeight q t mu lam rho nu ≠ 0 :=
  div_ne_zero (mul_ne_zero (prod_mul_ne_zero (hl_ne_zero hqt lam) (ha_ne_zero hqt lam))
      (prod_mul_ne_zero (hl_ne_zero hqt rho) (ha_ne_zero hqt rho)))
    (mul_ne_zero (prod_mul_ne_zero (hl_ne_zero hqt nu) (ha_ne_zero hqt nu))
      (prod_mul_ne_zero (hl_ne_zero hqt mu) (ha_ne_zero hqt mu)))

/-- Under generic `(q, t)`, `alphaBarWeight` is nonzero. -/
theorem alphaBarWeight_ne_zero {q t : K} (hqt : IsGenericQT q t) (lam rho nu : YoungDiagram) :
    alphaBarWeight q t lam rho nu ≠ 0 :=
  mul_ne_zero (prod_div_ne_zero (ha_ne_zero hqt lam) (ha_ne_zero hqt nu))
    (prod_div_ne_zero (hl_ne_zero hqt rho) (hl_ne_zero hqt nu))

/-- Under generic `(q, t)`, `betaBarWeight` is nonzero. -/
theorem betaBarWeight_ne_zero {q t : K} (hqt : IsGenericQT q t) (mu lam rho : YoungDiagram) :
    betaBarWeight q t mu lam rho ≠ 0 :=
  mul_ne_zero (prod_div_ne_zero (ha_ne_zero hqt rho) (ha_ne_zero hqt mu))
    (prod_div_ne_zero (hl_ne_zero hqt lam) (hl_ne_zero hqt mu))

/-- The ratio `(ᾱ · β̄) / (α · β)` equals the local Macdonald weight ratio `ω / ω̄`. -/
theorem alphaBar_mul_betaBar_div_alpha_mul_beta_eq_omegaLocal_div {q t : K}
    (hqt : IsGenericQT q t) {lam rho mu nu : YoungDiagram}
    (hlam_mu : lam.InterlacedBy mu) (hrho_mu : rho.IsVerticalStrip mu)
    (hnu_lam : nu.IsVerticalStrip lam) (hnu_rho : nu.InterlacedBy rho) :
    (alphaBarWeight q t lam rho nu * betaBarWeight q t mu lam rho) /
      (alphaWeight q t lam rho nu * betaWeight q t mu lam rho) =
      omegaLocal q t lam rho mu / omegaBarLocal q t lam rho nu := by
  rw [omegaLocal_div_omegaBarLocal_eq hqt hlam_mu hrho_mu hnu_lam hnu_rho,
    alphaBarWeight_def, betaBarWeight_def, alphaWeight_def, betaWeight_def]
  have h1 : ∀ A : Finset (ℕ × ℕ), ∀ X Y : YoungDiagram,
      (∏ c ∈ A, ha q t X c / ha q t Y c) / (∏ c ∈ A, hl q t X c / hl q t Y c) =
        ∏ c ∈ A, bWeight q t Y c / bWeight q t X c := fun A X Y => by
    rw [← Finset.prod_div_distrib]; refine Finset.prod_congr rfl fun c _ => ?_
    have := hl_ne_zero hqt X c; have := hl_ne_zero hqt Y c
    have := ha_ne_zero hqt X c; have := ha_ne_zero hqt Y c
    rw [bWeight_def, bWeight_def]; field_simp
  have h2 : ∀ A : Finset (ℕ × ℕ), ∀ X Y : YoungDiagram,
      (∏ c ∈ A, hl q t X c / hl q t Y c) / (∏ c ∈ A, ha q t X c / ha q t Y c) =
        ∏ c ∈ A, bWeight q t X c / bWeight q t Y c := fun A X Y => by
    rw [← inv_div, h1, ← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun _ _ => inv_div _ _
  rw [mul_div_mul_comm, mul_div_mul_comm, mul_div_mul_comm, h1, h2, h1, h2]; ring

end HookWeightDefs


private def ptAddOf (lam rho : YoungDiagram) (hcompat : IsCompatiblePair lam rho) :
    ℕ → Fin (remCount lam rho + 1) → ℤ × ℤ
  | 0 => ptO lam rho hcompat
  | _ + 1 => ptSbar lam rho hcompat

private def ptRemOf (lam rho : YoungDiagram) : ℕ → Fin (remCount lam rho) → ℤ × ℤ
  | 0 => ptR lam rho
  | _ + 1 => ptI lam rho

private theorem prod_equiv_eq {α β M : Type*} [CommMonoid M] (e : α ≃ β)
    (A : Finset α) (B : Finset β) (hmem : ∀ a, a ∈ A ↔ e a ∈ B)
    {f : α → M} {g : β → M} (hfg : ∀ a ∈ A, f a = g (e a)) :
    ∏ a ∈ A, f a = ∏ b ∈ B, g b :=
  Finset.prod_bij (fun a _ => e a) (fun a ha => (hmem a).mp ha) (fun _ _ _ _ h => e.injective h)
    (fun b hb => ⟨e.symm b, (hmem _).mpr (by simpa using hb), e.apply_symm_apply b⟩) hfg

/-! ### 5. Hook-Length Formulas for `ζ`, `ζ̄`, `p`, `p̄`, and Detailed Balance -/

private def zetaGen {K : Type*} [Field K] (q t : K) (lam rho : YoungDiagram)
    (hcompat : IsCompatiblePair lam rho) (R : Finset (Fin (remCount lam rho)))
    (S : Finset (Fin (remCount lam rho + 1))) (da : ℕ) : K :=
  ((∏ s ∈ S, ∏ i ∈ Rᶜ.filter (fun i => s.1 ≤ i.1),
      (1 - ptVal q t (ptI lam rho i) / ptVal q t (ptAddOf lam rho hcompat da s))) *
   (∏ s ∈ S, ∏ i ∈ Rᶜ.filter (fun i => i.1 < s.1),
      (1 - ptVal q t (ptAddOf lam rho hcompat da s) / ptVal q t (ptI lam rho i))) *
   (∏ r ∈ R, ∏ j ∈ Sᶜ.filter (fun j => r.1 < j.1),
      (1 - ptVal q t (ptO lam rho hcompat j) / ptVal q t (ptRemOf lam rho da r))) *
   (∏ r ∈ R, ∏ j ∈ Sᶜ.filter (fun j => j.1 ≤ r.1),
      (1 - ptVal q t (ptRemOf lam rho da r) / ptVal q t (ptO lam rho hcompat j)))) /
  ((∏ s ∈ S, ∏ j ∈ Sᶜ.filter (fun j => s.1 < j.1),
      (1 - ptVal q t (ptO lam rho hcompat j) / ptVal q t (ptAddOf lam rho hcompat da s))) *
   (∏ s ∈ S, ∏ j ∈ Sᶜ.filter (fun j => j.1 < s.1),
      (1 - ptVal q t (ptAddOf lam rho hcompat da s) / ptVal q t (ptO lam rho hcompat j))) *
   (∏ r ∈ R, ∏ i ∈ Rᶜ.filter (fun i => r.1 < i.1),
      (1 - ptVal q t (ptI lam rho i) / ptVal q t (ptRemOf lam rho da r))) *
   (∏ r ∈ R, ∏ i ∈ Rᶜ.filter (fun i => i.1 < r.1),
      (1 - ptVal q t (ptRemOf lam rho da r) / ptVal q t (ptI lam rho i))))

private theorem prod_split_univ {α β M : Type*} [Fintype β] [DecidableEq β] [CommMonoid M]
    (A : Finset α) (B : Finset β) (P : α → β → Prop) [∀ a b, Decidable (P a b)] (f : α → β → M) :
    (∏ a ∈ A, ∏ b ∈ Finset.univ.filter (P a), f a b) =
      (∏ a ∈ A, ∏ b ∈ Bᶜ.filter (P a), f a b) * (∏ a ∈ A, ∏ b ∈ B.filter (P a), f a b) := by
  rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun a _ => ?_
  have hd : Disjoint (Bᶜ.filter (P a)) (B.filter (P a)) := Finset.disjoint_left.mpr fun _ h1 h2 =>
    (Finset.mem_compl.mp (Finset.mem_filter.mp h1).1) (Finset.mem_filter.mp h2).1
  rw [← Finset.prod_union hd]; congr 1
  ext b; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_compl, Finset.mem_univ,
    true_and]; tauto

private theorem prod_pair_fst {α β M : Type*} [CommMonoid M] (A : Finset α) (B : Finset β)
    (P : α → β → Prop) [∀ a b, Decidable (P a b)] {f g : α → β → M} (hfg : ∀ a b, f a b = g a b) :
    (∏ a ∈ A, ∏ b ∈ B.filter (fun b => P a b), f a b) =
      ∏ p ∈ (A ×ˢ B).filter (fun p => P p.1 p.2), g p.1 p.2 := by
  rw [Finset.prod_sigma']
  exact Finset.prod_bij (fun x _ => (x.1, x.2)) (fun _ hx => by
      simp only [Finset.mem_sigma, Finset.mem_filter] at hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx.1, hx.2.1⟩, hx.2.2⟩)
    (fun ⟨_, _⟩ _ ⟨_, _⟩ _ he => by cases he; rfl) (fun p hp => by
      simp only [Finset.mem_filter, Finset.mem_product] at hp
      exact ⟨⟨p.1, p.2⟩, Finset.mem_sigma.mpr ⟨hp.1.1, Finset.mem_filter.mpr ⟨hp.1.2, hp.2⟩⟩, rfl⟩)
    (fun x _ => hfg x.1 x.2)

private theorem prod_pair_snd {α β M : Type*} [CommMonoid M] (A : Finset α) (B : Finset β)
    (P : α → β → Prop) [∀ a b, Decidable (P a b)] {f g : α → β → M} (hfg : ∀ a b, f a b = g a b) :
    (∏ b ∈ B, ∏ a ∈ A.filter (fun a => P a b), f a b) =
      ∏ p ∈ (A ×ˢ B).filter (fun p => P p.1 p.2), g p.1 p.2 :=
  (prod_pair_fst B A (fun b a => P a b) (f := fun b a => f a b) (g := fun b a => g a b)
    fun b a => hfg a b).trans (prod_equiv_eq (Equiv.prodComm β α) _ _
      (fun _ => by simp [and_comm]) fun _ _ => rfl)

section MainIndexTheorems

variable {K : Type*} [Field K] {q t : K} (hqt : IsGenericQT q t) (lam rho : YoungDiagram)
  (hcompat : IsCompatiblePair lam rho) (R : Finset (Fin (remCount lam rho)))
  (S : Finset (Fin (remCount lam rho + 1)))
include hqt

/-- Hook-length expression `ζ_{R, S} = α · β / γ` for the rational factor of `p_{R, S}`. -/
theorem zetaIdx_eq_alpha_mul_beta_div_gamma :
    let mu := muOfIdx lam rho R; let nu := nuOfIdx lam rho hcompat S
    zetaIdx q t lam rho hcompat R S =
      alphaWeight q t lam rho nu * betaWeight q t mu lam rho /
        gammaWeight q t mu lam rho nu := by
  intro mu nu
  have hqt' := isGenericQT_iff.mp hqt; have hq := hqt'.1; have ht := hqt'.2.1
  have hab : alphaWeight q t lam rho nu * betaWeight q t mu lam rho =
      zetaIdx q t lam rho hcompat R S * gammaWeight q t mu lam rho nu := by
    change _ = zetaGen q t lam rho hcompat R S 0 * _
    rw [alphaWeight_def, betaWeight_def, gammaWeight_def, zetaGen,
      prod_row_add_hl hqt lam rho hcompat S, prod_col_add_ha hqt lam rho hcompat S,
      prod_row_rem_hl hqt lam rho hcompat R, prod_col_rem_ha hqt lam rho hcompat R,
      prod_add_rem_hook hq ht lam rho hcompat R S, prod_rem_add_hook hq ht lam rho hcompat R S,
      prod_add_add_hook hq ht lam rho hcompat S, prod_rem_rem_hook hq ht lam rho R]
    dsimp only [ptAddOf, ptRemOf]; simp only [Finset.prod_div_distrib, Finset.prod_mul_distrib]
    rw [prod_split_univ S R (fun s i => s.1 ≤ i.1), prod_split_univ S R (fun s i => i.1 < s.1),
      prod_split_univ R S (fun r j => r.1 < j.1), prod_split_univ R S (fun r j => j.1 ≤ r.1),
      prod_pair_fst S R (fun s r => s.1 ≤ r.1) (fun _ _ => rfl),
      prod_pair_snd R S (fun r s => r.1 < s.1) (fun _ _ => rfl),
      prod_pair_fst R S (fun r s => r.1 < s.1) (fun _ _ => rfl),
      prod_pair_snd S R (fun s r => s.1 ≤ r.1) (fun _ _ => rfl),
      prod_pair_fst S S (fun i j => i.1 ≤ j.1) (fun _ _ => rfl),
      prod_pair_snd S S (fun i j => i.1 ≤ j.1) (fun _ _ => rfl),
      prod_pair_fst R R (fun i j => i.1 < j.1) (fun _ _ => rfl),
      prod_pair_snd R R (fun i j => i.1 < j.1) (fun _ _ => rfl)]
    simp only [div_mul_div_comm]; congr 1 <;> ring
  rw [hab, mul_div_cancel_right₀ _ (gammaWeight_ne_zero hqt mu lam rho nu)]

/-- Hook-length expression `ζ̄_{R, S} = ᾱ · β̄ / γ` for the rational factor of `p̄_{R, S}`. -/
theorem zetaBarIdx_eq_alphaBar_mul_betaBar_div_gamma :
    let mu := muOfIdx lam rho R; let nu := nuOfIdx lam rho hcompat S
    zetaBarIdx q t lam rho hcompat R S =
      alphaBarWeight q t lam rho nu * betaBarWeight q t mu lam rho /
        gammaWeight q t mu lam rho nu := by
  intro mu nu
  have hqt' := isGenericQT_iff.mp hqt; have hq := hqt'.1; have ht := hqt'.2.1
  let O := fun j => ptVal q t (ptO lam rho hcompat j)
  let Sb := fun j => ptVal q t (ptSbar lam rho hcompat j)
  let R0 := fun i => ptVal q t (ptR lam rho i); let I0 := fun i => ptVal q t (ptI lam rho i)
  have hIS : ∀ s r, 1 - I0 r / Sb s = 1 - R0 r / O s := fun s r => by
    dsimp only [I0, Sb, R0, O]; rw [ptVal_ptI_eq hq ht, ptVal_ptSbar_eq hq ht]
    have := ptVal_ne_zero hq ht (ptO lam rho hcompat s); field_simp
  have hSI : ∀ r s, 1 - Sb s / I0 r = 1 - O s / R0 r := fun r s => by
    dsimp only [I0, Sb, R0, O]; rw [ptVal_ptSbar_eq hq ht, ptVal_ptI_eq hq ht]
    have := ptVal_ne_zero hq ht (ptR lam rho r); field_simp
  have htOS : ∀ i j, 1 - t * (O j / Sb i) = 1 - q * (O j / O i) := fun i j => by
    dsimp only [Sb, O]; rw [ptVal_ptSbar_eq hq ht]
    have := ptVal_ne_zero hq ht (ptO lam rho hcompat i); field_simp
  have hqSO : ∀ i j, 1 - q * (Sb j / O i) = 1 - t * (O j / O i) := fun i j => by
    dsimp only [Sb, O]; rw [ptVal_ptSbar_eq hq ht]
    have := ptVal_ne_zero hq ht (ptO lam rho hcompat i); field_simp
  have htII : ∀ i j, 1 - t⁻¹ * (I0 j / I0 i) = 1 - q⁻¹ * (R0 j / I0 i) := fun i j => by
    dsimp only [I0, R0]; conv_lhs => rw [ptVal_ptI_eq hq ht lam rho j]
    have := ptVal_ne_zero hq ht (ptI lam rho i); field_simp
  have hqII : ∀ i j, 1 - q⁻¹ * (I0 j / I0 i) = 1 - t⁻¹ * (I0 j / R0 i) := fun i j => by
    dsimp only [I0, R0]; conv_lhs => rw [ptVal_ptI_eq hq ht lam rho i]
    have := ptVal_ne_zero hq ht (ptR lam rho i); field_simp
  have hab : alphaBarWeight q t lam rho nu * betaBarWeight q t mu lam rho =
      zetaBarIdx q t lam rho hcompat R S * gammaWeight q t mu lam rho nu := by
    change _ = zetaGen q t lam rho hcompat R S 1 * _
    rw [alphaBarWeight_def, betaBarWeight_def, gammaWeight_def, zetaGen,
      prod_row_add_ha hqt lam rho hcompat S, prod_col_add_hl hqt lam rho hcompat S,
      prod_row_rem_ha hqt lam rho hcompat R, prod_col_rem_hl hqt lam rho hcompat R,
      prod_add_rem_hook hq ht lam rho hcompat R S, prod_rem_add_hook hq ht lam rho hcompat R S,
      prod_add_add_hook hq ht lam rho hcompat S, prod_rem_rem_hook hq ht lam rho R]
    dsimp only [ptAddOf, ptRemOf]; simp only [Finset.prod_div_distrib, Finset.prod_mul_distrib]
    rw [prod_split_univ S R (fun s i => s.1 ≤ i.1), prod_split_univ S R (fun s i => i.1 < s.1),
      prod_split_univ R S (fun r j => r.1 < j.1), prod_split_univ R S (fun r j => j.1 ≤ r.1),
      prod_pair_fst S R (fun s r => s.1 ≤ r.1) hIS, prod_pair_snd R S (fun r s => r.1 < s.1) hSI,
      prod_pair_fst R S (fun r s => r.1 < s.1) (fun _ _ => rfl),
      prod_pair_snd S R (fun s r => s.1 ≤ r.1) (fun _ _ => rfl),
      prod_pair_fst S S (fun i j => i.1 ≤ j.1) htOS, prod_pair_snd S S (fun i j => i.1 ≤ j.1) hqSO,
      prod_pair_fst R R (fun i j => i.1 < j.1) htII, prod_pair_snd R R (fun i j => i.1 < j.1) hqII]
    simp only [div_mul_div_comm]; congr 1 <;> ring
  rw [hab, mul_div_cancel_right₀ _ (gammaWeight_ne_zero hqt mu lam rho nu)]

/-- Hook-length formula `p_{R, S} = τ_{R, S} · (α · β / γ)` for forward local probabilities. -/
theorem fwdProbIdx_eq_hook_formula :
    let mu := muOfIdx lam rho R; let nu := nuOfIdx lam rho hcompat S
    fwdProbIdx q t lam rho hcompat R S = tauIdx q t lam rho hcompat R S *
      (alphaWeight q t lam rho nu * betaWeight q t mu lam rho /
        gammaWeight q t mu lam rho nu) := by
  have hqt' := isGenericQT_iff.mp hqt
  rw [fwdProbIdx_eq_tauIdx_mul_zetaIdx hqt'.1 hqt'.2.1,
    zetaIdx_eq_alpha_mul_beta_div_gamma hqt lam rho hcompat R S]

/-- Hook-length formula `p̄_{R, S} = τ_{R, S} · (ᾱ · β̄ / γ)` for backward local probabilities
when `|S| = |R|` or `|S| = |R| + 1`. -/
theorem bwdProbIdx_eq_hook_formula (hcard : S.card = R.card ∨ S.card = R.card + 1) :
    let mu := muOfIdx lam rho R; let nu := nuOfIdx lam rho hcompat S
    bwdProbIdx q t lam rho hcompat R S = tauIdx q t lam rho hcompat R S *
      (alphaBarWeight q t lam rho nu * betaBarWeight q t mu lam rho /
        gammaWeight q t mu lam rho nu) := by
  have hqt' := isGenericQT_iff.mp hqt
  rw [bwdProbIdx_eq_tauBarIdx_mul_zetaBarIdx hqt'.1 hqt'.2.1,
    tauBarIdx_eq_tauIdx hqt'.1 hqt'.2.1 lam rho hcompat R S hcard,
    zetaBarIdx_eq_alphaBar_mul_betaBar_div_gamma hqt lam rho hcompat R S]

/-- Ratio of backward to forward local probabilities `p̄_{R, S} / p_{R, S} = (ᾱ · β̄) / (α · β)`
when `|S| = |R|` or `|S| = |R| + 1`. -/
theorem bwdProbIdx_div_fwdProbIdx_eq (hcard : S.card = R.card ∨ S.card = R.card + 1) :
    let mu := muOfIdx lam rho R; let nu := nuOfIdx lam rho hcompat S
    bwdProbIdx q t lam rho hcompat R S / fwdProbIdx q t lam rho hcompat R S =
      (alphaBarWeight q t lam rho nu * betaBarWeight q t mu lam rho) /
        (alphaWeight q t lam rho nu * betaWeight q t mu lam rho) := by
  intro mu nu; have hqt' := isGenericQT_iff.mp hqt
  have htau : tauIdx q t lam rho hcompat R S ≠ 0 := left_ne_zero_of_mul
    (by rw [← fwdProbIdx_eq_tauIdx_mul_zetaIdx hqt'.1 hqt'.2.1]
        exact fwdProbIdx_ne_zero hqt lam rho hcompat R S)
  have hgam := gammaWeight_ne_zero hqt mu lam rho nu
  rw [bwdProbIdx_eq_hook_formula hqt lam rho hcompat R S hcard,
    fwdProbIdx_eq_hook_formula hqt lam rho hcompat R S]
  dsimp only [mu, nu] at hgam ⊢; field_simp

/-- Local detailed-balance ratio `ω_{λ, ρ}(μ^{(R)}) / ω̄_{λ, ρ}(ν^{(S)}) = p̄_{R, S} / p_{R, S}`
for every valid index pair `(R, S)` with `|S| ∈ {|R|, |R| + 1}`. -/
theorem omegaLocal_div_omegaBarLocal_eq_bwdProbIdx_div_fwdProbIdx
    (hcard : S.card = R.card ∨ S.card = R.card + 1) :
    omegaLocal q t lam rho (muOfIdx lam rho R) /
        omegaBarLocal q t lam rho (nuOfIdx lam rho hcompat S) =
      bwdProbIdx q t lam rho hcompat R S / fwdProbIdx q t lam rho hcompat R S := by
  have hm := mem_DSet.mp (muOfIdx_mem_DSet hcompat R)
  have hn := mem_USet.mp (nuOfIdx_mem_USet hcompat S)
  rw [bwdProbIdx_div_fwdProbIdx_eq hqt lam rho hcompat R S hcard,
    alphaBar_mul_betaBar_div_alpha_mul_beta_eq_omegaLocal_div hqt hm.1 hm.2.1 hn.1 hn.2.1]

end MainIndexTheorems

/-- Partition-level local detailed balance
`ω_{λ, ρ}(μ) · 𝒫_{λ, ρ}(μ → ν) = 𝒫̄_{λ, ρ}(μ ← ν) · ω̄_{λ, ρ}(ν)`
for every `μ ∈ 𝒟^k(λ, ρ) ∪ 𝒟^{k-1}(λ, ρ)` and `ν ∈ 𝒰^k(λ, ρ)`. -/
theorem omegaLocal_mul_fwdProb_eq_bwdProb_mul_omegaBarLocal {K : Type*} [Field K] {q t : K}
    (hqt : IsGenericQT q t) {lam rho mu nu : YoungDiagram} {k : ℕ}
    (hmu : mu ∈ DSetUnion lam rho k) (hnu : nu ∈ USet lam rho k) :
    omegaLocal q t lam rho mu * fwdProb q t lam rho mu nu =
      bwdProb q t lam rho mu nu * omegaBarLocal q t lam rho nu := by
  have hmu_st : lam.InterlacedBy mu ∧ rho.IsVerticalStrip mu ∧
      (((lam ⊓ rho).cells \ mu.cells).card = k ∨
        (k ≠ 0 ∧ ((lam ⊓ rho).cells \ mu.cells).card = k - 1)) := by
    rcases mem_DSetUnion.mp hmu with h1 | ⟨hk, h2⟩
    · rcases mem_DSet.mp h1 with ⟨a, b, c⟩; exact ⟨a, b, Or.inl c⟩
    · rcases mem_DSet.mp h2 with ⟨a, b, c⟩; exact ⟨a, b, Or.inr ⟨hk, c⟩⟩
  rcases mem_USet.mp hnu with ⟨hnu_lam, hnu_rho, hnu_c⟩
  have hv : IsValidLocalQuad lam rho mu nu := ⟨hmu_st.1, hmu_st.2.1, hnu_lam, hnu_rho⟩
  have hcompat := hv.isCompatiblePair
  set R := remIdxOf lam rho mu; set S := addIdxOf lam rho nu hcompat
  have hR_eq : muOfIdx lam rho R = mu := muOfIdx_remIdxOf hmu_st.1 hmu_st.2.1
  have hS_eq : nuOfIdx lam rho hcompat S = nu := nuOfIdx_addIdxOf hnu_lam hnu_rho
  have hRc : R.card = ((lam ⊓ rho).cells \ mu.cells).card := card_remIdxOf hmu_st.1 hmu_st.2.1
  have hSc : S.card = (nu.cells \ (lam ⊔ rho).cells).card := card_addIdxOf hnu_lam hnu_rho
  have hcard : S.card = R.card ∨ S.card = R.card + 1 := by
    rcases hmu_st.2.2 with h1 | ⟨hk, h2⟩ <;> [left; right] <;> omega
  have hrat := omegaLocal_div_omegaBarLocal_eq_bwdProbIdx_div_fwdProbIdx hqt lam rho hcompat R S
    hcard
  rw [hR_eq, hS_eq] at hrat; simp only [fwdProb_def, bwdProb_def, hv, ↓reduceDIte]
  exact (div_eq_div_iff (omegaBarLocal_ne_zero hqt lam rho nu)
    (fwdProbIdx_ne_zero hqt lam rho hcompat R S)).mp hrat

end Papers.arxiv_2403_16243
