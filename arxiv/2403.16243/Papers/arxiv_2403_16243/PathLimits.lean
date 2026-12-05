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

public import Mathlib.Topology.Algebra.Ring.Real
public import Papers.arxiv_2403_16243.ProbDefs

import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field
import Papers.arxiv_2403_16243.SumToOne
import all Papers.arxiv_2403_16243.ProbDefs

/-!
# Lattice-Path Factorization, Degeneration Limits, and Nonnegativity

This module formalizes the complementary lattice-path interpretation of the exponents in
`τ_{R, S}` and `τ̄_{R, S}`, proves `τ_{R, S} = τ̄_{R, S} = q ^ x * t ^ y` with nonnegative
exponents vanishing simultaneously iff `S` lies in the dual row-insertion image of `R`, and
establishes the `q, t → 0` and `q, t → ∞` degeneration limits together with nonnegativity and
`[0, 1]` bounds for the forward and backward local transition probabilities.

All definitions and theorems are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2403_16243

open scoped BigOperators Topology
open YoungDiagram Filter Set

/-- Local decidable equality on `YoungDiagram` derived from `decidableEqYD`. -/
local instance instDecidableEqYDPathLimits : DecidableEq YoungDiagram := decidableEqYD

/-! ### 1. Complementary Lattice-Path Heights and Exponent Identities -/

section Heights
variable {d : ℕ} (R : Finset (Fin d)) (S : Finset (Fin (d + 1)))

private def cntGt {n : ℕ} (X : Finset (Fin n)) (k : ℕ) : ℤ := (X.filter fun j => k < j.1).card
private def cntGe {n : ℕ} (X : Finset (Fin n)) (k : ℕ) : ℤ := (X.filter fun j => k ≤ j.1).card

/-- Height `d_j` of the ending point of down step `D_j` in its complementary lattice path. -/
def dHeight (j : Fin (d + 1)) : ℤ :=
  if j ∈ S then cntGt S j.1 - cntGe R j.1 else cntGt Sᶜ j.1 - cntGe Rᶜ j.1

/-- Height `u_i` of the starting point of up step `U_i` in its complementary lattice path. -/
def uHeight (i : Fin d) : ℤ :=
  if i ∈ R then cntGt S i.1 - cntGt R i.1 - 1 else cntGt Sᶜ i.1 - cntGt Rᶜ i.1 - 1

private theorem card_filter_add_compl {α : Type*} [Fintype α] [DecidableEq α]
    (A : Finset α) (P : α → Prop) [DecidablePred P] :
    (A.filter P).card + (Aᶜ.filter P).card = (Finset.univ.filter P).card := by
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun _ h1 h2 =>
    (Finset.mem_compl.mp (Finset.mem_filter.mp h2).1) (Finset.mem_filter.mp h1).1)]
  congr 1; ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_compl,
    Finset.mem_univ, true_and]; tauto

private theorem card_fin_succ_gt (k : ℕ) :
    (Finset.univ.filter fun j : Fin (d + 1) => k < j.1).card =
      (Finset.univ.filter fun i : Fin d => k ≤ i.1).card := by
  rw [← Finset.card_map (Fin.succEmb d)]; congr 1; ext j
  exact Fin.cases (by simp) (fun i => by simp [Fin.val_succ]) j

private theorem card_compl_d (k : ℕ) : cntGt S k - cntGe R k = cntGe Rᶜ k - cntGt Sᶜ k := by
  unfold cntGt cntGe; have := card_filter_add_compl S (fun j : Fin (d + 1) => k < j.1)
  have := card_filter_add_compl R (fun i : Fin d => k ≤ i.1)
  have := card_fin_succ_gt (d := d) k; omega

private theorem card_compl_u (i : Fin d) :
    cntGt S i.1 - cntGt R i.1 - 1 = cntGt Rᶜ i.1 - cntGt Sᶜ i.1 := by
  unfold cntGt
  have hge : (Finset.univ.filter fun i' : Fin d => i.1 ≤ i'.1).card =
      (Finset.univ.filter fun i' : Fin d => i.1 < i'.1).card + 1 := by
    rw [show (Finset.univ.filter fun i' : Fin d => i.1 ≤ i'.1) =
        insert i (Finset.univ.filter fun i' : Fin d => i.1 < i'.1) by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; omega, Finset.card_insert_of_notMem (by simp)]
  have := card_filter_add_compl S (fun j : Fin (d + 1) => i.1 < j.1)
  have := card_filter_add_compl R (fun i' : Fin d => i.1 < i'.1)
  have := (card_fin_succ_gt (d := d) i.1).trans hge; omega

/-- Exponent of `S_s` (and `S̄_s`) in `τ_{R, S}` equals the down-step height `d_s`. -/
theorem expS_eq_dHeight {s : Fin (d + 1)} (hs : s ∈ S) : expS R S s = dHeight R S s := by
  change cntGe Rᶜ s.1 - cntGt Sᶜ s.1 = _
  simp only [dHeight, hs, ↓reduceIte]; exact (card_compl_d R S s.1).symm

/-- Exponent of `-O_j` in `τ_{R, S}` equals the down-step height `d_j`. -/
theorem expO_eq_dHeight {j : Fin (d + 1)} (hj : j ∉ S) : expO R S j = dHeight R S j := by
  change cntGe R j.1 - cntGt S j.1 = _
  simp only [dHeight, hj, ↓reduceIte]; have := card_compl_d R S j.1; omega

/-- Exponent of `R_r` (and `R̄_r`) in `τ_{R, S}` equals `-u_r`. -/
theorem expR_eq_neg_uHeight {r : Fin d} (hr : r ∈ R) : expR R S r = -uHeight R S r := by
  change cntGt Sᶜ r.1 - cntGt Rᶜ r.1 = _
  simp only [uHeight, hr, ↓reduceIte]; have := card_compl_u R S r; omega

/-- Exponent of `-I_i` in `τ_{R, S}` equals `-u_i`. -/
theorem expI_eq_neg_uHeight {i : Fin d} (hi : i ∉ R) : expI R S i = -uHeight R S i := by
  change cntGt S i.1 - cntGt R i.1 = _
  simp only [uHeight, hi, ↓reduceIte]; have := card_compl_u R S i; omega

private theorem tauGen_eq_path_prod {K : Type*} [Field K]
    (fS fO : Fin (d + 1) → K) (fR fI : Fin d → K) :
    (∏ s ∈ S, fS s ^ expS R S s) * (∏ r ∈ R, fR r ^ expR R S r) *
      (∏ j ∈ Sᶜ, fO j ^ expO R S j) * (∏ i ∈ Rᶜ, fI i ^ expI R S i) =
    (∏ s ∈ S, fS s ^ dHeight R S s) * (∏ r ∈ R, fR r ^ (-uHeight R S r)) *
      (∏ j ∈ Sᶜ, fO j ^ dHeight R S j) * (∏ i ∈ Rᶜ, fI i ^ (-uHeight R S i)) :=
  congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·)
    (Finset.prod_congr rfl fun _ hs => by rw [expS_eq_dHeight R S hs])
    (Finset.prod_congr rfl fun _ hr => by rw [expR_eq_neg_uHeight R S hr]))
    (Finset.prod_congr rfl fun _ hj => by rw [expO_eq_dHeight R S (Finset.mem_compl.mp hj)]))
    (Finset.prod_congr rfl fun _ hi => by rw [expI_eq_neg_uHeight R S (Finset.mem_compl.mp hi)])
end Heights

/-- Lattice-path height product representation of `τ_{R, S}`. -/
theorem tauIdx_eq_path_prod {K : Type*} [Field K] (q t : K) (lam rho : YoungDiagram)
    (hcompat : IsCompatiblePair lam rho) (R : Finset (Fin (remCount lam rho)))
    (S : Finset (Fin (remCount lam rho + 1))) :
    tauIdx q t lam rho hcompat R S =
      (∏ s ∈ S, (ptVal q t (ptO lam rho hcompat s)) ^ dHeight R S s) *
      (∏ r ∈ R, (ptVal q t (ptR lam rho r)) ^ (-uHeight R S r)) *
      (∏ j ∈ Sᶜ, (-ptVal q t (ptO lam rho hcompat j)) ^ dHeight R S j) *
      (∏ i ∈ Rᶜ, (-ptVal q t (ptI lam rho i)) ^ (-uHeight R S i)) :=
  tauGen_eq_path_prod R S _ _ _ _

/-- Lattice-path height product representation of `τ̄_{R, S}`. -/
theorem tauBarIdx_eq_path_prod {K : Type*} [Field K] (q t : K) (lam rho : YoungDiagram)
    (hcompat : IsCompatiblePair lam rho) (R : Finset (Fin (remCount lam rho)))
    (S : Finset (Fin (remCount lam rho + 1))) :
    tauBarIdx q t lam rho hcompat R S =
      (∏ s ∈ S, (ptVal q t (ptSbar lam rho hcompat s)) ^ dHeight R S s) *
      (∏ r ∈ R, (ptVal q t (ptI lam rho r)) ^ (-uHeight R S r)) *
      (∏ j ∈ Sᶜ, (-ptVal q t (ptO lam rho hcompat j)) ^ dHeight R S j) *
      (∏ i ∈ Rᶜ, (-ptVal q t (ptI lam rho i)) ^ (-uHeight R S i)) :=
  tauGen_eq_path_prod R S _ _ _ _

/-! ### 2. Labeled Lattice-Path Pairing and Monomial Factorization of `τ` and `τ̄` -/

private def pathDrop : List (Bool × (ℤ × ℤ)) → ℤ
  | [] => 0 | (true, _) :: tl => pathDrop tl - 1 | (false, _) :: tl => pathDrop tl + 1
private def pathExpSum : List (Bool × (ℤ × ℤ)) → ℤ
  | [] => 0 | (true, _) :: tl => -(pathDrop tl - 1) + pathExpSum tl
  | (false, _) :: tl => pathDrop tl + pathExpSum tl
private def pathVec : List (Bool × (ℤ × ℤ)) → ℤ × ℤ
  | [] => (0, 0)
  | (true, p) :: tl =>
      let e := -(pathDrop tl - 1); let v := pathVec tl; (e * p.1 + v.1, e * p.2 + v.2)
  | (false, p) :: tl =>
      let e := pathDrop tl; let v := pathVec tl; (e * p.1 + v.1, e * p.2 + v.2)
private def pathAllZero : List (Bool × (ℤ × ℤ)) → Prop
  | [] => True | (true, _) :: tl => pathDrop tl - 1 = 0 ∧ pathAllZero tl
  | (false, _) :: tl => pathDrop tl = 0 ∧ pathAllZero tl
private def stepMultiset : List (Bool × (ℤ × ℤ)) → Multiset ((ℤ × ℤ) × ℤ)
  | [] => 0 | (true, p) :: tl => (p, -(pathDrop tl - 1)) ::ₘ stepMultiset tl
  | (false, p) :: tl => (p, pathDrop tl) ::ₘ stepMultiset tl
private def pathProd {K : Type*} [Field K] (q t c : K) (w : List (Bool × (ℤ × ℤ))) : K :=
  ((stepMultiset w).map fun x => (c * ptVal q t x.1) ^ x.2).prod

private theorem pathDrop_append (w₁ w₂ : List (Bool × (ℤ × ℤ))) :
    pathDrop (w₁ ++ w₂) = pathDrop w₁ + pathDrop w₂ := by
  induction w₁ with
  | nil => simp [pathDrop]
  | cons a tl ih => rcases a with ⟨_ | _, _⟩ <;> simp [pathDrop, ih] <;> ring

private theorem pathExpSum_eq_zero {w : List (Bool × (ℤ × ℤ))}
    (h : pathDrop w = 0 ∨ pathDrop w = 1) : pathExpSum w = 0 := by
  have h2 : ∀ u, 2 * pathExpSum u = pathDrop u * (pathDrop u - 1) := fun u => by
    induction u with
    | nil => simp [pathExpSum, pathDrop]
    | cons a tl ih => rcases a with ⟨_ | _, _⟩ <;> simp only [pathExpSum, pathDrop] <;> linarith
  have hw := h2 w; rcases h with h | h <;> rw [h] at hw <;> omega

private theorem pathProd_eq_zpow {K : Type*} [Field K] {q t c : K}
    (hq : q ≠ 0) (ht : t ≠ 0) (hc : c ≠ 0) (w : List (Bool × (ℤ × ℤ))) :
    pathProd q t c w = c ^ pathExpSum w * q ^ (pathVec w).1 * t ^ (pathVec w).2 := by
  induction w with
  | nil => simp [pathProd, stepMultiset, pathExpSum, pathVec]
  | cons a tl ih =>
    rcases a with ⟨_ | _, p⟩ <;>
    · simp only [pathProd, stepMultiset, Multiset.map_cons, Multiset.prod_cons, pathExpSum,
        pathVec, ptVal_def, mul_zpow, ← zpow_mul, mul_comm p.1, mul_comm p.2, zpow_add₀ hc,
        zpow_add₀ hq, zpow_add₀ ht] at ih ⊢; rw [ih]; ring

private theorem pathAllZero_iff_multiset (w : List (Bool × (ℤ × ℤ))) :
    pathAllZero w ↔ ∀ x ∈ stepMultiset w, x.2 = 0 := by
  induction w with
  | nil => simp [pathAllZero, stepMultiset]
  | cons a tl ih =>
    rcases a with ⟨_ | _, _⟩
    · simp [pathAllZero, stepMultiset, ih]
    · simp only [pathAllZero, stepMultiset, Multiset.mem_cons, forall_eq_or_imp, ih]
      exact ⟨fun ⟨h1, h2⟩ => ⟨by omega, h2⟩, fun ⟨h1, h2⟩ => ⟨by omega, h2⟩⟩

private theorem mem_stepMultiset_of_mem {w : List (Bool × (ℤ × ℤ))} {a : Bool × (ℤ × ℤ)}
    (ha : a ∈ w) : ∃ e, (a.2, e) ∈ stepMultiset w := by
  induction w with
  | nil => cases ha
  | cons hd tl ih =>
    rcases List.mem_cons.mp ha with rfl | htl
    · rcases a with ⟨_ | _, _⟩
      · exact ⟨pathDrop tl, by simp [stepMultiset]⟩
      · exact ⟨-(pathDrop tl - 1), by simp [stepMultiset]⟩
    · obtain ⟨e, he⟩ := ih htl
      rcases hd with ⟨_ | _, _⟩ <;> exact ⟨e, by simp [stepMultiset, he]⟩

private theorem pathVec_and_allZero_append_pair (l₁ l₂ : List (Bool × (ℤ × ℤ))) (b : Bool)
    (p₁ p₂ : ℤ × ℤ) :
    (pathVec (l₁ ++ [(b, p₁), (!b, p₂)] ++ l₂)).1 =
      (pathVec (l₁ ++ l₂)).1 + (if b then pathDrop l₂ else 1 - pathDrop l₂) * (p₂.1 - p₁.1) ∧
    (pathVec (l₁ ++ [(b, p₁), (!b, p₂)] ++ l₂)).2 =
      (pathVec (l₁ ++ l₂)).2 + (if b then pathDrop l₂ else 1 - pathDrop l₂) * (p₂.2 - p₁.2) ∧
    (pathAllZero (l₁ ++ [(b, p₁), (!b, p₂)] ++ l₂) ↔
      (if b then pathDrop l₂ = 0 else pathDrop l₂ - 1 = 0) ∧ pathAllZero (l₁ ++ l₂)) := by
  have hdm : pathDrop [(b, p₁), (!b, p₂)] = 0 := by cases b <;> simp [pathDrop]
  induction l₁ with
  | nil =>
    cases b <;> simp only [List.nil_append, List.cons_append, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, ↓reduceIte, pathVec, pathAllZero, pathDrop]
    · exact ⟨by ring, by ring, ⟨fun ⟨_, h2, h3⟩ => ⟨h2, h3⟩, fun ⟨h1, h2⟩ => ⟨h1, h1, h2⟩⟩⟩
    · exact ⟨by ring, by ring, ⟨fun ⟨_, h2, h3⟩ => ⟨h2, h3⟩, fun ⟨h1, h2⟩ => ⟨by omega, h1, h2⟩⟩⟩
  | cons a tl ih =>
    have hdrop : pathDrop (tl ++ [(b, p₁), (!b, p₂)] ++ l₂) = pathDrop (tl ++ l₂) := by
      rw [pathDrop_append, pathDrop_append, hdm, add_zero, pathDrop_append]
    rcases a with ⟨_ | _, _⟩ <;>
    · simp only [List.cons_append, pathVec, pathAllZero, hdrop, ih.2.2]
      exact ⟨by linarith [ih.1], by linarith [ih.2.1], by tauto⟩

private theorem path_decomp (w : List (Bool × (ℤ × ℤ))) (hne : w ≠ [])
    (hdrop : pathDrop w = 0 ∨ pathDrop w = 1) :
    (∃ p tl, w = (false, p) :: tl ∧ pathDrop tl = 0) ∨
    (∃ b l₁ l₂ p₁ p₂, w = l₁ ++ [(b, p₁), (!b, p₂)] ++ l₂ ∧
      (if b then 0 ≤ pathDrop l₂ else pathDrop l₂ ≤ 0)) := by
  set n := w.length; have hn : 0 < n := List.length_pos_iff.mpr hne
  let H : ℕ → ℤ := fun k => pathDrop (w.drop k)
  have hH0 : H 0 = pathDrop w := by simp [H]
  have hHn : H n = 0 := by simp [H, n, pathDrop]
  have hstep : ∀ k (hk : k < n), H k = if w[k].1 then H (k + 1) - 1 else H (k + 1) + 1 := by
    intro k hk; dsimp only [H]; rw [List.drop_eq_getElem_cons hk]
    rcases w[k] with ⟨_ | _, _⟩ <;> simp [pathDrop]
  have hturn : ∀ (b : Bool) (k : ℕ) (hk0 : 0 < k) (hkn : k < n),
      (if b then H (k - 1) ≤ H k ∧ H (k + 1) ≤ H k ∧ 1 ≤ H k
        else H k ≤ H (k - 1) ∧ H k ≤ H (k + 1) ∧ H k ≤ -1) →
      ∃ l₁ l₂ p₁ p₂, w = l₁ ++ [(b, p₁), (!b, p₂)] ++ l₂ ∧
        (if b then 0 ≤ pathDrop l₂ else pathDrop l₂ ≤ 0) := by
    intro b k hk0 hkn hcond
    have hs1 := hstep (k - 1) (by omega); rw [show k - 1 + 1 = k by omega] at hs1
    have hs2 := hstep k hkn
    have hb1 : w[k - 1].1 = b := by
      cases b <;> cases hb : w[k - 1].1 <;> rw [hb] at hs1 <;> simp at hs1 hcond ⊢ <;> omega
    have hb2 : w[k].1 = !b := by
      cases b <;> cases hb : w[k].1 <;> rw [hb] at hs2 <;> simp at hs2 hcond ⊢ <;> omega
    have hsp : w = w.take (k - 1) ++ [(b, w[k - 1].2), (!b, w[k].2)] ++ w.drop (k + 1) := by
      have h1 := (List.take_append_drop (k - 1) w).symm
      rw [List.drop_eq_getElem_cons (by omega), show k - 1 + 1 = k by omega,
        List.drop_eq_getElem_cons hkn, show w[k - 1] = (b, w[k - 1].2) from Prod.ext hb1 rfl,
        show w[k] = (!b, w[k].2) from Prod.ext hb2 rfl] at h1; simpa using h1
    refine ⟨w.take (k - 1), w.drop (k + 1), w[k - 1].2, w[k].2, hsp, ?_⟩
    change if b then 0 ≤ H (k + 1) else H (k + 1) ≤ 0
    cases b <;> rw [hb2] at hs2 <;> simp at hs2 hcond ⊢ <;> omega
  have hs0 := hstep 0 hn; simp only [zero_add] at hs0
  cases hb0 : w[0].1
  · rw [hb0] at hs0; simp only [Bool.false_eq_true, ↓reduceIte] at hs0
    rcases hdrop with hd0 | hd1
    · obtain ⟨k, _, hk⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin (n + 1)))
        (fun j => H j.1) Finset.univ_nonempty
      have hle1 : H k.1 ≤ H 1 := hk ⟨1, by omega⟩ (Finset.mem_univ _)
      have hkle : H k.1 ≤ -1 := by omega
      have hk0 : 0 < k.1 := by
        by_contra h0; have e : k.1 = 0 := by omega
        rw [e, hH0] at hkle; omega
      have hkn : k.1 < n := by
        by_contra hg; have e : k.1 = n := by omega
        rw [e, hHn] at hkle; omega
      exact Or.inr ⟨false, hturn false k.1 hk0 hkn
        ⟨hk ⟨k.1 - 1, by omega⟩ (Finset.mem_univ _),
         hk ⟨k.1 + 1, by omega⟩ (Finset.mem_univ _), hkle⟩⟩
    · have hcons : w = w[0] :: w.drop 1 := by simpa using List.drop_eq_getElem_cons hn
      exact Or.inl ⟨w[0].2, w.drop 1,
        hcons.trans (congrArg (· :: w.drop 1) (Prod.ext hb0 rfl)), by change H 1 = 0; omega⟩
  · rw [hb0] at hs0; simp only [↓reduceIte] at hs0
    obtain ⟨k, _, hk⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (n + 1)))
      (fun j => H j.1) Finset.univ_nonempty
    have hge1 : H 1 ≤ H k.1 := hk ⟨1, by omega⟩ (Finset.mem_univ _)
    have hkge : H 0 + 1 ≤ H k.1 := by omega
    have hk0 : 0 < k.1 := by
      by_contra h0; have e : k.1 = 0 := by omega
      rw [e] at hkge; omega
    have hkn : k.1 < n := by
      by_contra hg; have e : k.1 = n := by omega
      rw [e, hHn] at hkge; omega
    exact Or.inr ⟨true, hturn true k.1 hk0 hkn
      ⟨hk ⟨k.1 - 1, by omega⟩ (Finset.mem_univ _),
       hk ⟨k.1 + 1, by omega⟩ (Finset.mem_univ _), by omega⟩⟩

private theorem pathVec_nonneg_and_zero_iff (w : List (Bool × (ℤ × ℤ)))
    (hstrict : w.Pairwise fun a b => ptLt a.2 b.2) (hdrop : pathDrop w = 0 ∨ pathDrop w = 1) :
    0 ≤ (pathVec w).1 ∧ 0 ≤ (pathVec w).2 ∧
      ((pathVec w).1 = 0 ∧ (pathVec w).2 = 0 ↔ pathAllZero w) := by
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | ind m ih =>
    cases w with
    | nil => simp [pathVec, pathAllZero]
    | cons hd tl =>
      rcases path_decomp (hd :: tl) (List.cons_ne_nil _ _) hdrop with
        ⟨p, tl', heq, hdtl⟩ | ⟨b, l₁, l₂, p₁, p₂, heq, hdl₂⟩
      · cases heq; simpa [pathVec, pathAllZero, hdtl] using
          ih tl.length (by simp [← hn]) tl (List.pairwise_cons.mp hstrict).2 (Or.inl hdtl) rfl
      · have hsub : List.Sublist (l₁ ++ l₂) (hd :: tl) :=
          heq ▸ List.append_assoc l₁ _ l₂ ▸
            List.Sublist.append_left (List.sublist_append_right _ l₂) l₁
        have hdrop' : pathDrop (l₁ ++ l₂) = 0 ∨ pathDrop (l₁ ++ l₂) = 1 := by
          have hdm : pathDrop [(b, p₁), (!b, p₂)] = 0 := by cases b <;> simp [pathDrop]
          rwa [heq, pathDrop_append, pathDrop_append, hdm, add_zero, ← pathDrop_append] at hdrop
        have hih := ih _ (by rw [← hn, heq]; simp) (l₁ ++ l₂) (hstrict.sublist hsub) hdrop' rfl
        have hpt : ptLt p₁ p₂ := by
          have hp := hstrict.sublist (heq ▸ (List.sublist_append_right l₁ _).trans
            (List.sublist_append_left _ l₂))
          simp only [List.pairwise_cons, List.mem_singleton, forall_eq] at hp; exact hp.1
        rw [ptLt_def] at hpt; have hpa := pathVec_and_allZero_append_pair l₁ l₂ b p₁ p₂
        rw [heq, hpa.1, hpa.2.1, hpa.2.2]
        set c := if b then pathDrop l₂ else 1 - pathDrop l₂
        have hc_nn : 0 ≤ c := by
          cases b <;> simp only [c, ↓reduceIte, Bool.false_eq_true] at hdl₂ ⊢ <;> omega
        have hc_z : c = 0 ↔ (if b then pathDrop l₂ = 0 else pathDrop l₂ - 1 = 0) := by
          cases b
          · simp only [c, Bool.false_eq_true, ↓reduceIte]; omega
          · simp only [c, ↓reduceIte]
        have hm1 : 0 ≤ c * (p₂.1 - p₁.1) := mul_nonneg hc_nn (by omega)
        have hm2 : 0 ≤ c * (p₂.2 - p₁.2) := mul_nonneg hc_nn (by omega)
        refine ⟨by linarith [hih.1], by linarith [hih.2.1],
          ⟨fun ⟨hz1, hz2⟩ => ?_, fun ⟨hc, haz'⟩ => ?_⟩⟩
        · have hc0 : c = 0 := by
            have hne : 0 < p₂.1 - p₁.1 ∨ 0 < p₂.2 - p₁.2 := by
              by_contra h0; push Not at h0; exact hpt.2.2 (Prod.ext (by omega) (by omega))
            rcases hne with h1 | h2
            · exact (mul_eq_zero.mp (by linarith [hih.1] : c * (p₂.1 - p₁.1) = 0)).resolve_right
                (by omega)
            · exact (mul_eq_zero.mp (by linarith [hih.2.1] : c * (p₂.2 - p₁.2) = 0)).resolve_right
                (by omega)
          exact ⟨hc_z.mp hc0, hih.2.2.mp ⟨by linarith [hih.1], by linarith [hih.2.1]⟩⟩
        · rcases hih.2.2.mpr haz' with ⟨h1, h2⟩; rw [hc_z.mpr hc, h1, h2]; simp

private def shiftFinset {n : ℕ} (X : Finset (Fin (n + 1))) : Finset (Fin n) :=
  Finset.univ.filter fun i => i.succ ∈ X

private theorem val_eq_shift {n : ℕ} (X : Finset (Fin (n + 1))) :
    X.val = (if (0 : Fin (n + 1)) ∈ X then {0} else 0) + (shiftFinset X).val.map Fin.succ := by
  have hd : Disjoint (if (0 : Fin (n + 1)) ∈ X then ({0} : Finset (Fin (n + 1))) else ∅)
      ((shiftFinset X).map (Fin.succEmb n)) := by
    by_cases h : (0 : Fin (n + 1)) ∈ X <;> simp [h, Fin.succ_ne_zero]
  have hu : X = Finset.disjUnion _ _ hd := by
    ext j; refine Fin.cases ?_ (fun i => ?_) j <;>
      by_cases h : (0 : Fin (n + 1)) ∈ X <;> simp [h, shiftFinset, Fin.succ_ne_zero]
  have hv := congrArg Finset.val hu
  by_cases h : (0 : Fin (n + 1)) ∈ X <;> simpa [Finset.disjUnion, h] using hv

private theorem card_eq_shift {n : ℕ} (X : Finset (Fin (n + 1))) :
    X.card = (if (0 : Fin (n + 1)) ∈ X then 1 else 0) + (shiftFinset X).card := by
  have h := congrArg Multiset.card (val_eq_shift X)
  by_cases h0 : (0 : Fin (n + 1)) ∈ X <;> simpa [h0, add_comm] using h

private theorem card_filter_shift {n : ℕ} (X : Finset (Fin (n + 1))) (P : ℕ → Prop)
    [DecidablePred P] (h0 : ¬ P 0) :
    (X.filter fun j => P j.1).card = ((shiftFinset X).filter fun j => P (j.1 + 1)).card := by
  rw [← Finset.card_map (Fin.succEmb n)]; congr 1; ext j
  exact Fin.cases (by simp [h0]) (fun i => by simp [shiftFinset, Fin.val_succ]) j

private theorem cntGt_shift {n : ℕ} (X : Finset (Fin (n + 1))) (k : ℕ) :
    cntGt X (k + 1) = cntGt (shiftFinset X) k := by
  unfold cntGt; congr 1
  simpa only [Nat.add_lt_add_iff_right] using card_filter_shift X (k + 1 < ·) (by omega)
private theorem cntGe_shift {n : ℕ} (X : Finset (Fin (n + 1))) (k : ℕ) :
    cntGe X (k + 1) = cntGe (shiftFinset X) k := by
  unfold cntGe; congr 1
  simpa only [Nat.add_le_add_iff_right] using card_filter_shift X (k + 1 ≤ ·) (by omega)
private theorem cntGt_zero {n : ℕ} (X : Finset (Fin (n + 1))) :
    cntGt X 0 = (shiftFinset X).card := by
  unfold cntGt; congr 1; simpa using card_filter_shift X (0 < ·) (by simp)
private theorem cntGe_zero {n : ℕ} (X : Finset (Fin n)) : cntGe X 0 = X.card := by simp [cntGe]

private def latticePath : ∀ {d : ℕ}, Finset (Fin d) → Finset (Fin (d + 1)) →
    (Fin d → ℤ × ℤ) → (Fin (d + 1) → ℤ × ℤ) → List (Bool × (ℤ × ℤ))
  | 0, _, B, _, pD => if (0 : Fin 1) ∈ B then [(false, pD 0)] else []
  | d + 1, A, B, pU, pD =>
      (if (0 : Fin (d + 2)) ∈ B then [(false, pD 0)] else []) ++
      (if (0 : Fin (d + 1)) ∈ A then [(true, pU 0)] else []) ++
      latticePath (shiftFinset A) (shiftFinset B) (pU ∘ Fin.succ) (pD ∘ Fin.succ)

private theorem pathDrop_latticePath : ∀ {d : ℕ} (A : Finset (Fin d)) (B : Finset (Fin (d + 1)))
    (pU : Fin d → ℤ × ℤ) (pD : Fin (d + 1) → ℤ × ℤ),
    pathDrop (latticePath A B pU pD) = (B.card : ℤ) - (A.card : ℤ)
  | 0, A, B, _, _ => by
    have hA : A.card = 0 := by simp [Finset.eq_empty_of_isEmpty A]
    have hB := card_eq_shift B; simp [Finset.eq_empty_of_isEmpty (shiftFinset B)] at hB
    by_cases h0 : (0 : Fin 1) ∈ B <;> simp [latticePath, pathDrop, h0, hA, hB]
  | d + 1, A, B, pU, pD => by
    have ih := pathDrop_latticePath (shiftFinset A) (shiftFinset B)
      (pU ∘ Fin.succ) (pD ∘ Fin.succ)
    have hA := card_eq_shift A; have hB := card_eq_shift B
    rw [latticePath, pathDrop_append, pathDrop_append, ih]
    by_cases h0B : (0 : Fin (d + 2)) ∈ B <;> by_cases h0A : (0 : Fin (d + 1)) ∈ A <;>
      simp [pathDrop, h0B, h0A] at hA hB ⊢ <;> omega

private theorem stepMultiset_latticePath :
    ∀ {d : ℕ} (A : Finset (Fin d)) (B : Finset (Fin (d + 1)))
      (pU : Fin d → ℤ × ℤ) (pD : Fin (d + 1) → ℤ × ℤ),
      stepMultiset (latticePath A B pU pD) =
        B.val.map (fun j => (pD j, cntGt B j.1 - cntGe A j.1)) +
        A.val.map (fun i => (pU i, -(cntGt B i.1 - cntGt A i.1 - 1)))
  | 0, A, B, _, pD => by
    have hA : A = ∅ := Finset.eq_empty_of_isEmpty A
    have hSB : shiftFinset B = ∅ := Finset.eq_empty_of_isEmpty _
    have hB := val_eq_shift B; rw [hSB] at hB
    by_cases h0 : (0 : Fin 1) ∈ B <;>
      simp [latticePath, stepMultiset, pathDrop, h0, hA, hB, hSB, cntGt_zero, cntGe_zero]
  | d + 1, A, B, pU, pD => by
    have ih := stepMultiset_latticePath (shiftFinset A) (shiftFinset B)
      (pU ∘ Fin.succ) (pD ∘ Fin.succ)
    have hAc := card_eq_shift A
    rw [val_eq_shift B, val_eq_shift A, latticePath]
    simp only [Multiset.map_add, Multiset.map_map, Function.comp_def, Fin.val_succ,
      cntGt_shift, cntGe_shift] at ih ⊢
    by_cases h0B : (0 : Fin (d + 2)) ∈ B <;> by_cases h0A : (0 : Fin (d + 1)) ∈ A <;>
      simp only [h0B, h0A, ↓reduceIte, List.cons_append, List.nil_append, stepMultiset, pathDrop,
        pathDrop_latticePath, ih, Multiset.map_singleton, Multiset.map_zero, zero_add,
        Fin.val_zero, cntGt_zero, cntGe_zero] at hAc ⊢
    · rw [show ((shiftFinset B).card : ℤ) - (shiftFinset A).card - 1 =
        ((shiftFinset B).card : ℤ) - A.card by omega]
      simp only [← Multiset.singleton_add]; ac_rfl
    · rw [show ((shiftFinset A).card : ℤ) = A.card by omega]
      simp only [← Multiset.singleton_add]; ac_rfl
    · simp only [← Multiset.singleton_add]; ac_rfl

private theorem pathProd_latticePath {K : Type*} [Field K] (q t c : K) {d : ℕ}
    (A : Finset (Fin d)) (B : Finset (Fin (d + 1))) (pU : Fin d → ℤ × ℤ)
    (pD : Fin (d + 1) → ℤ × ℤ) :
    pathProd q t c (latticePath A B pU pD) =
      (∏ j ∈ B, (c * ptVal q t (pD j)) ^ (cntGt B j.1 - cntGe A j.1)) *
      (∏ i ∈ A, (c * ptVal q t (pU i)) ^ (-(cntGt B i.1 - cntGt A i.1 - 1))) := by
  rw [pathProd, stepMultiset_latticePath, Multiset.map_add, Multiset.prod_add]
  simp only [Multiset.map_map, Function.comp_def]; rfl

private theorem pathAllZero_latticePath {d : ℕ} (A : Finset (Fin d)) (B : Finset (Fin (d + 1)))
    (pU : Fin d → ℤ × ℤ) (pD : Fin (d + 1) → ℤ × ℤ) :
    pathAllZero (latticePath A B pU pD) ↔
      (∀ j ∈ B, cntGt B j.1 - cntGe A j.1 = 0) ∧
      (∀ i ∈ A, cntGt B i.1 - cntGt A i.1 - 1 = 0) := by
  rw [pathAllZero_iff_multiset, stepMultiset_latticePath]
  simp only [Multiset.mem_add, Multiset.mem_map, or_imp, forall_and, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, Finset.mem_val, neg_eq_zero]

private theorem mem_latticePath {d : ℕ} {A : Finset (Fin d)} {B : Finset (Fin (d + 1))}
    {pU : Fin d → ℤ × ℤ} {pD : Fin (d + 1) → ℤ × ℤ} {x : Bool × (ℤ × ℤ)}
    (hx : x ∈ latticePath A B pU pD) : (∃ j, x.2 = pD j) ∨ (∃ i, x.2 = pU i) := by
  obtain ⟨e, he⟩ := mem_stepMultiset_of_mem hx
  rw [stepMultiset_latticePath, Multiset.mem_add, Multiset.mem_map, Multiset.mem_map] at he
  exact he.elim (fun ⟨j, _, hj⟩ => Or.inl ⟨j, (congrArg Prod.fst hj).symm⟩)
    (fun ⟨i, _, hi⟩ => Or.inr ⟨i, (congrArg Prod.fst hi).symm⟩)

private theorem pairwise_ptLt_latticePath :
    ∀ {d : ℕ} (A : Finset (Fin d)) (B : Finset (Fin (d + 1)))
      (pU : Fin d → ℤ × ℤ) (pD : Fin (d + 1) → ℤ × ℤ),
      (∀ j₁ j₂, j₁ < j₂ → ptLt (pD j₁) (pD j₂)) → (∀ j i, j.1 ≤ i.1 → ptLt (pD j) (pU i)) →
      (∀ i j, i.1 < j.1 → ptLt (pU i) (pD j)) → (∀ i₁ i₂, i₁ < i₂ → ptLt (pU i₁) (pU i₂)) →
      (latticePath A B pU pD).Pairwise fun a b => ptLt a.2 b.2
  | 0, _, B, _, _, _, _, _, _ => by by_cases h0 : (0 : Fin 1) ∈ B <;> simp [latticePath, h0]
  | d + 1, A, B, pU, pD, hDD, hDU, hUD, hUU => by
    have ih := pairwise_ptLt_latticePath (shiftFinset A) (shiftFinset B)
      (pU ∘ Fin.succ) (pD ∘ Fin.succ)
      (fun _ _ h => hDD _ _ (Fin.succ_lt_succ_iff.mpr h))
      (fun _ _ h => hDU _ _ (by simp [Fin.val_succ]; omega))
      (fun _ _ h => hUD _ _ (by simp [Fin.val_succ]; omega))
      (fun _ _ h => hUU _ _ (Fin.succ_lt_succ_iff.mpr h))
    have hD0 : ∀ y ∈ latticePath (shiftFinset A) (shiftFinset B) (pU ∘ Fin.succ) (pD ∘ Fin.succ),
        ptLt (pD 0) y.2 := fun y hy => (mem_latticePath hy).elim
      (fun ⟨j, e⟩ => e ▸ hDD 0 j.succ (Fin.succ_pos j))
      (fun ⟨i, e⟩ => e ▸ hDU 0 i.succ (Nat.zero_le _))
    have hU0 : ∀ y ∈ latticePath (shiftFinset A) (shiftFinset B) (pU ∘ Fin.succ) (pD ∘ Fin.succ),
        ptLt (pU 0) y.2 := fun y hy => (mem_latticePath hy).elim
      (fun ⟨j, e⟩ => e ▸ hUD 0 j.succ (Fin.succ_pos j))
      (fun ⟨i, e⟩ => e ▸ hUU 0 i.succ (Fin.succ_pos i))
    rw [latticePath]
    by_cases h0B : (0 : Fin (d + 2)) ∈ B <;> by_cases h0A : (0 : Fin (d + 1)) ∈ A <;>
      simp only [h0B, h0A, ↓reduceIte, List.cons_append, List.nil_append]
    · exact List.pairwise_cons.mpr ⟨fun y hy => (List.mem_cons.mp hy).elim
        (fun h => h ▸ hDU 0 0 le_rfl) (hD0 y), List.pairwise_cons.mpr ⟨hU0, ih⟩⟩
    · exact List.pairwise_cons.mpr ⟨hD0, ih⟩
    · exact List.pairwise_cons.mpr ⟨hU0, ih⟩
    · exact ih

private theorem all_heights_zero_iff_row {d : ℕ} (R : Finset (Fin d))
    (S : Finset (Fin (d + 1))) :
    ((∀ j : Fin (d + 1), dHeight R S j = 0) ∧ (∀ i : Fin d, uHeight R S i = 0)) ↔
      S = R.map (Fin.succEmb d) ∨ S = insert 0 (R.map (Fin.succEmb d)) := by
  have hS_split : ∀ (T : Finset (Fin (d + 1))) (i : Fin d),
      cntGt T i.1 = (if i.succ ∈ T then (1 : ℤ) else 0) + cntGt T i.succ.1 := fun T i => by
    unfold cntGt
    have hsub : T.filter (fun j => i.1 < j.1) =
        (if i.succ ∈ T then {i.succ} else ∅) ∪ T.filter (fun j => i.succ.1 < j.1) := by
      ext j; by_cases hm : i.succ ∈ T <;> simp only [hm, ↓reduceIte, Finset.mem_union,
        Finset.mem_singleton, Finset.notMem_empty, false_or, Finset.mem_filter, Fin.ext_iff,
        Fin.val_succ]
      · exact ⟨fun ⟨hj, h⟩ => if e : j.1 = i.1 + 1 then Or.inl e else Or.inr ⟨hj, by omega⟩,
          fun h => h.elim (fun e => ⟨(Fin.ext e : j = i.succ) ▸ hm, by omega⟩)
            fun ⟨hj, h⟩ => ⟨hj, by omega⟩⟩
      · exact ⟨fun ⟨hj, h⟩ => ⟨hj, by
          have : j.1 ≠ i.1 + 1 := fun e => hm ((Fin.ext e : j = i.succ) ▸ hj); omega⟩,
          fun ⟨hj, h⟩ => ⟨hj, by omega⟩⟩
    rw [hsub, Finset.card_union_of_disjoint (by split_ifs <;> simp)]; split_ifs <;> simp
  have hR_eq : ∀ (U : Finset (Fin d)) (i : Fin d), cntGt U i.1 = cntGe U i.succ.1 := fun U i => by
    unfold cntGt cntGe; congr 2
  constructor
  · rintro ⟨hd0, hu0⟩
    have hiff : ∀ i : Fin d, i.succ ∈ S ↔ i ∈ R := fun i => by
      have hd := hd0 i.succ; have hu := hu0 i; have := card_compl_d R S i.succ.1
      have hbal :
          cntGt S i.succ.1 = cntGe R i.succ.1 ∧ cntGt Sᶜ i.succ.1 = cntGe Rᶜ i.succ.1 := by
        by_cases hm : i.succ ∈ S <;> simp only [dHeight, hm, ↓reduceIte] at hd <;> omega
      by_cases hr : i ∈ R
      · simp only [uHeight, hr, ↓reduceIte, hS_split S i, hR_eq R i] at hu
        exact ⟨fun _ => hr, fun _ => by
          by_contra hn; simp only [hn, ↓reduceIte, zero_add] at hu; omega⟩
      · simp only [uHeight, hr, ↓reduceIte, hS_split Sᶜ i, hR_eq Rᶜ i] at hu
        have hs : i.succ ∈ Sᶜ := by
          by_contra hn; simp only [hn, ↓reduceIte, zero_add] at hu; omega
        exact ⟨fun hm => absurd hm (Finset.mem_compl.mp hs), fun h => absurd h hr⟩
    by_cases h0 : (0 : Fin (d + 1)) ∈ S
    · right; ext j; exact Fin.cases (by simp [h0]) (fun i => by simp [Fin.succ_ne_zero, hiff i]) j
    · left; ext j; exact Fin.cases (by simp [h0]) (fun i => by simp [hiff i]) j
  · intro hS
    have hiff : ∀ i : Fin d, i.succ ∈ S ↔ i ∈ R := fun i => by
      rcases hS with rfl | rfl <;> simp [Fin.succ_ne_zero]
    have hbal : ∀ j : Fin (d + 1), cntGt S j.1 = cntGe R j.1 := fun j => by
      unfold cntGt cntGe; congr 1; rw [← Finset.card_map (Fin.succEmb d)]; congr 1; ext x
      simp only [Finset.mem_filter, Finset.mem_map, Fin.coe_succEmb]
      exact Fin.cases (by simp) (fun i => by simp [Fin.val_succ, hiff i]) x
    refine ⟨fun j => ?_, fun i => ?_⟩
    · have := card_compl_d R S j.1; have := hbal j
      by_cases hm : j ∈ S <;> simp only [dHeight, hm, ↓reduceIte] <;> omega
    · have := hbal i.succ; have := card_compl_d R S i.succ.1
      by_cases hr : i ∈ R
      · simp only [uHeight, hr, ↓reduceIte, hS_split S i, hR_eq R i, (hiff i).mpr hr]; omega
      · have hs : i.succ ∈ Sᶜ := Finset.mem_compl.mpr fun hm => hr ((hiff i).mp hm)
        simp only [uHeight, hr, ↓reduceIte, hS_split Sᶜ i, hR_eq Rᶜ i, hs]; omega

section TauMonomial
variable (lam rho : YoungDiagram) (hcompat : IsCompatiblePair lam rho)

/-- Nonnegative integer exponent of `q` in the monomial factor `τ_{R, S} = τ̄_{R, S}`. -/
def tauExpQ (R : Finset (Fin (remCount lam rho))) (S : Finset (Fin (remCount lam rho + 1))) : ℕ :=
  ((pathVec (latticePath R S (ptR lam rho) (ptO lam rho hcompat))).1 +
    (pathVec (latticePath Rᶜ Sᶜ (ptI lam rho) (ptO lam rho hcompat))).1).toNat

/-- Nonnegative integer exponent of `t` in the monomial factor `τ_{R, S} = τ̄_{R, S}`. -/
def tauExpT (R : Finset (Fin (remCount lam rho))) (S : Finset (Fin (remCount lam rho + 1))) : ℕ :=
  ((pathVec (latticePath R S (ptR lam rho) (ptO lam rho hcompat))).2 +
    (pathVec (latticePath Rᶜ Sᶜ (ptI lam rho) (ptO lam rho hcompat))).2).toNat

private theorem pathDrop_compl_cases {d : ℕ} {R : Finset (Fin d)} {S : Finset (Fin (d + 1))}
    (hcard : S.card = R.card ∨ S.card = R.card + 1) :
    ((S.card : ℤ) - (R.card : ℤ) = 0 ∨ (S.card : ℤ) - (R.card : ℤ) = 1) ∧
    ((Sᶜ.card : ℤ) - (Rᶜ.card : ℤ) = 0 ∨ (Sᶜ.card : ℤ) - (Rᶜ.card : ℤ) = 1) := by
  have : Sᶜ.card = d + 1 - S.card := by simp [Finset.card_compl]
  have : Rᶜ.card = d - R.card := by simp [Finset.card_compl]
  have : S.card ≤ d + 1 := by simpa using Finset.card_le_univ S
  have : R.card ≤ d := by simpa using Finset.card_le_univ R
  rcases hcard with h | h <;> constructor <;> omega

private theorem tauGen_eq_pathProd_mul {K : Type*} [Field K] (q t c : K)
    (R : Finset (Fin (remCount lam rho))) (S : Finset (Fin (remCount lam rho + 1)))
    (pS : Fin (remCount lam rho + 1) → ℤ × ℤ) (pR : Fin (remCount lam rho) → ℤ × ℤ)
    (hS : ∀ s, ptVal q t (pS s) = c * ptVal q t (ptO lam rho hcompat s))
    (hR : ∀ r, ptVal q t (pR r) = c * ptVal q t (ptR lam rho r)) :
    (∏ s ∈ S, (ptVal q t (pS s)) ^ dHeight R S s) *
      (∏ r ∈ R, (ptVal q t (pR r)) ^ (-uHeight R S r)) *
      (∏ j ∈ Sᶜ, (-ptVal q t (ptO lam rho hcompat j)) ^ dHeight R S j) *
      (∏ i ∈ Rᶜ, (-ptVal q t (ptI lam rho i)) ^ (-uHeight R S i)) =
    pathProd q t c (latticePath R S (ptR lam rho) (ptO lam rho hcompat)) *
      pathProd q t (-1) (latticePath Rᶜ Sᶜ (ptI lam rho) (ptO lam rho hcompat)) := by
  rw [pathProd_latticePath, pathProd_latticePath, ← mul_assoc]
  exact congrArg₂ (· * ·) (congrArg₂ (· * ·) (congrArg₂ (· * ·)
    (Finset.prod_congr rfl fun s hs => by rw [hS s]; simp only [dHeight, hs, ↓reduceIte])
    (Finset.prod_congr rfl fun r hr => by rw [hR r]; simp only [uHeight, hr, ↓reduceIte]))
    (Finset.prod_congr rfl fun j hj => by
      rw [← neg_one_mul]; simp only [dHeight, Finset.mem_compl.mp hj, ↓reduceIte]))
    (Finset.prod_congr rfl fun i hi => by
      rw [← neg_one_mul]; simp only [uHeight, Finset.mem_compl.mp hi, ↓reduceIte])

/-- Equality `τ_{R, S} = τ̄_{R, S}` whenever `|S| = |R|` or `|S| = |R| + 1`. -/
theorem tauIdx_eq_tauBarIdx {K : Type*} [Field K] {q t : K} (hq : q ≠ 0) (ht : t ≠ 0)
    {R : Finset (Fin (remCount lam rho))} {S : Finset (Fin (remCount lam rho + 1))}
    (hcard : S.card = R.card ∨ S.card = R.card + 1) :
    tauIdx q t lam rho hcompat R S = tauBarIdx q t lam rho hcompat R S := by
  rw [tauIdx_eq_path_prod, tauGen_eq_pathProd_mul lam rho hcompat q t 1 R S _ _
      (fun _ => (one_mul _).symm) (fun _ => (one_mul _).symm),
    tauBarIdx_eq_path_prod, tauGen_eq_pathProd_mul lam rho hcompat q t (q⁻¹ * t) R S _ _
      (ptVal_ptSbar_eq hq ht lam rho hcompat) (ptVal_ptI_eq hq ht lam rho)]
  congr 1; rw [pathProd_eq_zpow hq ht one_ne_zero,
    pathProd_eq_zpow hq ht (mul_ne_zero (inv_ne_zero hq) ht),
    pathExpSum_eq_zero (by rw [pathDrop_latticePath]; exact (pathDrop_compl_cases hcard).1),
    zpow_zero, zpow_zero]

private theorem pathVec_pair_props {R : Finset (Fin (remCount lam rho))}
    {S : Finset (Fin (remCount lam rho + 1))} (hcard : S.card = R.card ∨ S.card = R.card + 1) :
    let w₁ := latticePath R S (ptR lam rho) (ptO lam rho hcompat)
    let w₂ := latticePath Rᶜ Sᶜ (ptI lam rho) (ptO lam rho hcompat)
    0 ≤ (pathVec w₁).1 ∧ 0 ≤ (pathVec w₁).2 ∧ 0 ≤ (pathVec w₂).1 ∧ 0 ≤ (pathVec w₂).2 ∧
    ((pathVec w₁).1 + (pathVec w₂).1 = 0 ∧ (pathVec w₁).2 + (pathVec w₂).2 = 0 ↔
      S = R.map (Fin.succEmb _) ∨ S = insert 0 (R.map (Fin.succEmb _))) := by
  set w₁ := latticePath R S (ptR lam rho) (ptO lam rho hcompat)
  set w₂ := latticePath Rᶜ Sᶜ (ptI lam rho) (ptO lam rho hcompat)
  have hd := pathDrop_compl_cases hcard
  have hp1 := pathVec_nonneg_and_zero_iff w₁
    (pairwise_ptLt_latticePath R S _ _ (fun _ _ => ptLt_O_O hcompat)
      (fun _ _ => ptLt_O_R hcompat) (fun _ _ => ptLt_R_O hcompat) (fun _ _ => ptLt_R_R))
    (by rw [pathDrop_latticePath]; exact hd.1)
  have hp2 := pathVec_nonneg_and_zero_iff w₂
    (pairwise_ptLt_latticePath Rᶜ Sᶜ _ _ (fun _ _ => ptLt_O_O hcompat)
      (fun _ _ => ptLt_O_I hcompat) (fun _ _ => ptLt_I_O hcompat) (fun _ _ => ptLt_I_I))
    (by rw [pathDrop_latticePath]; exact hd.2)
  refine ⟨hp1.1, hp1.2.1, hp2.1, hp2.2.1, ?_⟩
  have hz : ((pathVec w₁).1 + (pathVec w₂).1 = 0 ∧ (pathVec w₁).2 + (pathVec w₂).2 = 0) ↔
      pathAllZero w₁ ∧ pathAllZero w₂ := by
    rw [← hp1.2.2, ← hp2.2.2]
    exact ⟨fun ⟨h1, h2⟩ => ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩,
      fun ⟨⟨a, b⟩, ⟨c, e⟩⟩ => ⟨by omega, by omega⟩⟩
  rw [hz, pathAllZero_latticePath, pathAllZero_latticePath, ← all_heights_zero_iff_row R S]
  refine ⟨fun ⟨⟨hS, hR⟩, ⟨hSc, hRc⟩⟩ => ⟨fun j => ?_, fun i => ?_⟩, fun ⟨hd0, hu0⟩ =>
    ⟨⟨fun s hs => by simpa [dHeight, hs] using hd0 s,
      fun r hr => by simpa [uHeight, hr] using hu0 r⟩,
     ⟨fun j hj => by simpa [dHeight, Finset.mem_compl.mp hj] using hd0 j,
      fun i hi => by simpa [uHeight, Finset.mem_compl.mp hi] using hu0 i⟩⟩⟩
  · by_cases hj : j ∈ S <;> simp only [dHeight, hj, ↓reduceIte]
    · exact hS j hj
    · exact hSc j (Finset.mem_compl.mpr hj)
  · by_cases hi : i ∈ R <;> simp only [uHeight, hi, ↓reduceIte]
    · exact hR i hi
    · exact hRc i (Finset.mem_compl.mpr hi)

/-- Explicit monomial evaluation `τ_{R, S} = q ^ (tauExpQ ...) * t ^ (tauExpT ...)`. -/
theorem tauIdx_eq_pow {K : Type*} [Field K] {q t : K} (hq : q ≠ 0) (ht : t ≠ 0)
    {R : Finset (Fin (remCount lam rho))} {S : Finset (Fin (remCount lam rho + 1))}
    (hcard : S.card = R.card ∨ S.card = R.card + 1) :
    tauIdx q t lam rho hcompat R S =
      q ^ tauExpQ lam rho hcompat R S * t ^ tauExpT lam rho hcompat R S := by
  have hp := pathVec_pair_props lam rho hcompat hcard; have hd := pathDrop_compl_cases hcard
  rw [tauIdx_eq_path_prod, tauGen_eq_pathProd_mul lam rho hcompat q t 1 R S _ _
      (fun _ => (one_mul _).symm) (fun _ => (one_mul _).symm),
    pathProd_eq_zpow hq ht one_ne_zero, pathProd_eq_zpow hq ht (neg_ne_zero.mpr one_ne_zero),
    pathExpSum_eq_zero (by rw [pathDrop_latticePath]; exact hd.1),
    pathExpSum_eq_zero (by rw [pathDrop_latticePath]; exact hd.2),
    zpow_zero, zpow_zero, one_mul, one_mul, tauExpQ, tauExpT, ← zpow_natCast, ← zpow_natCast,
    Int.toNat_of_nonneg (by linarith [hp.1, hp.2.2.1]),
    Int.toNat_of_nonneg (by linarith [hp.2.1, hp.2.2.2.1]), zpow_add₀ hq, zpow_add₀ ht]; ring

/-- Explicit monomial evaluation `τ̄_{R, S} = q ^ (tauExpQ ...) * t ^ (tauExpT ...)`. -/
theorem tauBarIdx_eq_pow {K : Type*} [Field K] {q t : K} (hq : q ≠ 0) (ht : t ≠ 0)
    {R : Finset (Fin (remCount lam rho))} {S : Finset (Fin (remCount lam rho + 1))}
    (hcard : S.card = R.card ∨ S.card = R.card + 1) :
    tauBarIdx q t lam rho hcompat R S =
      q ^ tauExpQ lam rho hcompat R S * t ^ tauExpT lam rho hcompat R S :=
  (tauIdx_eq_tauBarIdx lam rho hcompat hq ht hcard).symm.trans
    (tauIdx_eq_pow lam rho hcompat hq ht hcard)

/-- Characterization of when both exponents `tauExpQ` and `tauExpT` vanish simultaneously. -/
theorem tauExpQ_eq_zero_and_tauExpT_eq_zero_iff {R : Finset (Fin (remCount lam rho))}
    {S : Finset (Fin (remCount lam rho + 1))} (hcard : S.card = R.card ∨ S.card = R.card + 1) :
    tauExpQ lam rho hcompat R S = 0 ∧ tauExpT lam rho hcompat R S = 0 ↔
      S = R.map (Fin.succEmb _) ∨ S = insert 0 (R.map (Fin.succEmb _)) := by
  have hp := pathVec_pair_props lam rho hcompat hcard; rw [tauExpQ, tauExpT, ← hp.2.2.2.2]; omega

/-- Nonnegative monomial theorem for `τ_{R, S}` and `τ̄_{R, S}`. -/
theorem tauIdx_eq_monomial {K : Type*} [Field K] {q t : K} (hq : q ≠ 0) (ht : t ≠ 0)
    {R : Finset (Fin (remCount lam rho))} {S : Finset (Fin (remCount lam rho + 1))}
    (hcard : S.card = R.card ∨ S.card = R.card + 1) :
    ∃ x y : ℕ, tauIdx q t lam rho hcompat R S = q ^ x * t ^ y ∧
      tauBarIdx q t lam rho hcompat R S = q ^ x * t ^ y ∧
      (x = 0 ∧ y = 0 ↔ S = R.map (Fin.succEmb _) ∨ S = insert 0 (R.map (Fin.succEmb _))) :=
  ⟨tauExpQ lam rho hcompat R S, tauExpT lam rho hcompat R S,
    tauIdx_eq_pow lam rho hcompat hq ht hcard, tauBarIdx_eq_pow lam rho hcompat hq ht hcard,
    tauExpQ_eq_zero_and_tauExpT_eq_zero_iff lam rho hcompat hcard⟩

private theorem card_or_of_valid {d k : ℕ} {R : Finset (Fin d)} {S : Finset (Fin (d + 1))}
    (hR : R.card = k ∨ (k ≠ 0 ∧ R.card = k - 1)) (hS : S.card = k) :
    S.card = R.card ∨ S.card = R.card + 1 := by
  rcases hR with h | ⟨_, h⟩ <;> [exact Or.inl (by omega); exact Or.inr (by omega)]

private theorem eq_rowIdxFun_iff {d k : ℕ} {R : Finset (Fin d)} {S : Finset (Fin (d + 1))}
    (hS : S.card = k) :
    (S = R.map (Fin.succEmb d) ∨ S = insert 0 (R.map (Fin.succEmb d))) ↔ S = rowIdxFun d k R := by
  have h0not : (0 : Fin (d + 1)) ∉ R.map (Fin.succEmb d) := by simp [Fin.succ_ne_zero]
  rw [rowIdxFun_def]; split_ifs with hk
  · refine ⟨fun h => h.elim id fun h' => ?_, Or.inl⟩
    have hc := congrArg Finset.card h'
    rw [hS, Finset.card_insert_of_notMem h0not, Finset.card_map, hk] at hc; omega
  · refine ⟨fun h => h.elim (fun h' => ?_) id, Or.inr⟩
    have hc := congrArg Finset.card h'; rw [hS, Finset.card_map] at hc; exact absurd hc.symm hk

/-- On the dual row-insertion image `S = rowIdxFun d k R`, the factor `τ_{R, S}` equals `1`. -/
theorem tauIdx_rowIdxFun_eq_one {K : Type*} [Field K] {q t : K} (hq : q ≠ 0) (ht : t ≠ 0) {k : ℕ}
    {R : Finset (Fin (remCount lam rho))} (hR : R.card = k ∨ (k ≠ 0 ∧ R.card = k - 1)) :
    tauIdx q t lam rho hcompat R (rowIdxFun (remCount lam rho) k R) = 1 := by
  have hS : (rowIdxFun (remCount lam rho) k R).card = k := by
    have h0not : (0 : Fin (remCount lam rho + 1)) ∉ R.map (Fin.succEmb _) := by
      simp [Fin.succ_ne_zero]
    rw [rowIdxFun_def]; split_ifs with h
    · rw [Finset.card_map, h]
    · rw [Finset.card_insert_of_notMem h0not, Finset.card_map]
      rcases hR with h1 | ⟨_, h2⟩ <;> omega
  have hc := card_or_of_valid hR hS
  have hz := (tauExpQ_eq_zero_and_tauExpT_eq_zero_iff lam rho hcompat hc).mpr
    ((eq_rowIdxFun_iff hS).mpr rfl)
  rw [tauIdx_eq_pow lam rho hcompat hq ht hc, hz.1, hz.2, pow_zero, pow_zero, mul_one]
end TauMonomial

/-! ### 3. Reduced Rational Forms, Limits at `0` and `∞`, and Nonnegativity -/

/-- Reduced binomial factor `1 - q ^ (p₂.1 - p₁.1).toNat * t ^ (p₂.2 - p₁.2).toNat`. -/
def ptBinom {K : Type*} [Ring K] (q t : K) (p₁ p₂ : ℤ × ℤ) : K :=
  1 - q ^ (p₂.1 - p₁.1).toNat * t ^ (p₂.2 - p₁.2).toNat

private theorem ptLt_toNat_ne_zero {p₁ p₂ : ℤ × ℤ} (h : ptLt p₁ p₂) :
    (p₂.1 - p₁.1).toNat ≠ 0 ∨ (p₂.2 - p₁.2).toNat ≠ 0 := by
  rw [ptLt_def] at h; by_contra h0; push Not at h0
  exact h.2.2 (Prod.ext (by omega) (by omega))

private def zetaProd {M : Type*} [CommMonoid M] [Div M] {d : ℕ} (f : ℤ × ℤ → ℤ × ℤ → M)
    (pS pO : Fin (d + 1) → ℤ × ℤ) (pR pI : Fin d → ℤ × ℤ)
    (R : Finset (Fin d)) (S : Finset (Fin (d + 1))) : M :=
  ((∏ s ∈ S, ∏ i ∈ Rᶜ.filter (fun i => s.1 ≤ i.1), f (pS s) (pI i)) *
   (∏ s ∈ S, ∏ i ∈ Rᶜ.filter (fun i => i.1 < s.1), f (pI i) (pS s)) *
   (∏ r ∈ R, ∏ j ∈ Sᶜ.filter (fun j => r.1 < j.1), f (pR r) (pO j)) *
   (∏ r ∈ R, ∏ j ∈ Sᶜ.filter (fun j => j.1 ≤ r.1), f (pO j) (pR r))) /
  ((∏ s ∈ S, ∏ j ∈ Sᶜ.filter (fun j => s.1 < j.1), f (pS s) (pO j)) *
   (∏ s ∈ S, ∏ j ∈ Sᶜ.filter (fun j => j.1 < s.1), f (pO j) (pS s)) *
   (∏ r ∈ R, ∏ i ∈ Rᶜ.filter (fun i => r.1 < i.1), f (pR r) (pI i)) *
   (∏ r ∈ R, ∏ i ∈ Rᶜ.filter (fun i => i.1 < r.1), f (pI i) (pR r)))

section ReducedAndLimits
variable (lam rho : YoungDiagram) (hcompat : IsCompatiblePair lam rho)

private def IsInterlacedPtPair (pS : Fin (remCount lam rho + 1) → ℤ × ℤ)
    (pR : Fin (remCount lam rho) → ℤ × ℤ) : Prop :=
  (∀ s i, s.1 ≤ i.1 → ptLt (pS s) (ptI lam rho i)) ∧
  (∀ s i, i.1 < s.1 → ptLt (ptI lam rho i) (pS s)) ∧
  (∀ r j, r.1 < j.1 → ptLt (pR r) (ptO lam rho hcompat j)) ∧
  (∀ r j, j.1 ≤ r.1 → ptLt (ptO lam rho hcompat j) (pR r)) ∧
  (∀ s j, s.1 < j.1 → ptLt (pS s) (ptO lam rho hcompat j)) ∧
  (∀ s j, j.1 < s.1 → ptLt (ptO lam rho hcompat j) (pS s)) ∧
  (∀ r i, r.1 < i.1 → ptLt (pR r) (ptI lam rho i)) ∧
  (∀ r i, i.1 < r.1 → ptLt (ptI lam rho i) (pR r))

private theorem isInterlacedPtPair_fwd :
    IsInterlacedPtPair lam rho hcompat (ptO lam rho hcompat) (ptR lam rho) :=
  ⟨fun _ _ => ptLt_O_I hcompat, fun _ _ => ptLt_I_O hcompat, fun _ _ => ptLt_R_O hcompat,
   fun _ _ => ptLt_O_R hcompat, fun _ _ => ptLt_O_O hcompat, fun _ _ => ptLt_O_O hcompat,
   fun _ _ => ptLt_R_I, fun _ _ => ptLt_I_R⟩
private theorem isInterlacedPtPair_bwd :
    IsInterlacedPtPair lam rho hcompat (ptSbar lam rho hcompat) (ptI lam rho) :=
  ⟨fun _ _ => ptLt_Sbar_I hcompat, fun _ _ => ptLt_I_Sbar hcompat, fun _ _ => ptLt_I_O hcompat,
   fun _ _ => ptLt_O_I hcompat, fun _ _ => ptLt_Sbar_O hcompat, fun _ _ => ptLt_O_Sbar hcompat,
   fun _ _ => ptLt_I_I, fun _ _ => ptLt_I_I⟩

private theorem zetaProd_prop {M : Type*} [CommMonoid M] [Div M] (P : M → Prop)
    (h1 : P 1) (hmul : ∀ a b, P a → P b → P (a * b)) (hdiv : ∀ a b, P a → P b → P (a / b))
    (pS : Fin (remCount lam rho + 1) → ℤ × ℤ) (pR : Fin (remCount lam rho) → ℤ × ℤ)
    (R : Finset (Fin (remCount lam rho))) (S : Finset (Fin (remCount lam rho + 1)))
    (hp : IsInterlacedPtPair lam rho hcompat pS pR) (f : ℤ × ℤ → ℤ × ℤ → M)
    (hf : ∀ {p₁ p₂}, ptLt p₁ p₂ → P (f p₁ p₂)) :
    P (zetaProd f pS (ptO lam rho hcompat) pR (ptI lam rho) R S) := by
  have h2 : ∀ {α β : Type} (A : Finset α) (B : α → Finset β) (u v : α → β → ℤ × ℤ),
      (∀ a ∈ A, ∀ b ∈ B a, ptLt (u a b) (v a b)) → P (∏ a ∈ A, ∏ b ∈ B a, f (u a b) (v a b)) :=
    fun A B _ _ h => Finset.prod_induction _ P hmul h1 fun a ha =>
      Finset.prod_induction _ P hmul h1 fun b hb => hf (h a ha b hb)
  rcases hp with ⟨h1', h2', h3, h4, h5, h6, h7, h8⟩
  exact hdiv _ _
    (hmul _ _ (hmul _ _ (hmul _ _
      (h2 S _ _ _ fun s _ i hi => h1' s i (Finset.mem_filter.mp hi).2)
      (h2 S _ _ _ fun s _ i hi => h2' s i (Finset.mem_filter.mp hi).2))
      (h2 R _ _ _ fun r _ j hj => h3 r j (Finset.mem_filter.mp hj).2))
      (h2 R _ _ _ fun r _ j hj => h4 r j (Finset.mem_filter.mp hj).2))
    (hmul _ _ (hmul _ _ (hmul _ _
      (h2 S _ _ _ fun s _ j hj => h5 s j (Finset.mem_filter.mp hj).2)
      (h2 S _ _ _ fun s _ j hj => h6 s j (Finset.mem_filter.mp hj).2))
      (h2 R _ _ _ fun r _ i hi => h7 r i (Finset.mem_filter.mp hi).2))
      (h2 R _ _ _ fun r _ i hi => h8 r i (Finset.mem_filter.mp hi).2))

private theorem zetaProd_congr {K : Type*} [Field K] (pS : Fin (remCount lam rho + 1) → ℤ × ℤ)
    (pR : Fin (remCount lam rho) → ℤ × ℤ) (R : Finset (Fin (remCount lam rho)))
    (S : Finset (Fin (remCount lam rho + 1))) (hp : IsInterlacedPtPair lam rho hcompat pS pR)
    (f g : ℤ × ℤ → ℤ × ℤ → K) (hfg : ∀ {p₁ p₂}, ptLt p₁ p₂ → f p₁ p₂ = g p₁ p₂) :
    zetaProd f pS (ptO lam rho hcompat) pR (ptI lam rho) R S =
      zetaProd g pS (ptO lam rho hcompat) pR (ptI lam rho) R S := by
  simpa [zetaProd, Prod.fst_prod, Prod.snd_prod] using
    zetaProd_prop lam rho hcompat (M := K × K) (fun x => x.1 = x.2) rfl
      (fun _ _ => congrArg₂ (· * ·)) (fun _ _ => congrArg₂ (· / ·)) pS pR R S hp
      (fun p₁ p₂ => (f p₁ p₂, g p₁ p₂)) fun h => hfg h

section ExplicitRS
variable (R : Finset (Fin (remCount lam rho))) (S : Finset (Fin (remCount lam rho + 1)))

/-- Reduced rational form of `ζ_{R, S}` via `ptBinom`, well-defined on `[0, 1)`. -/
def zetaReducedIdx {K : Type*} [Field K] (q t : K) : K :=
  zetaProd (ptBinom q t) (ptO lam rho hcompat) (ptO lam rho hcompat) (ptR lam rho) (ptI lam rho) R S

/-- Reduced rational form of `ζ̄_{R, S}` via `ptBinom`, well-defined on `[0, 1)`. -/
def zetaBarReducedIdx {K : Type*} [Field K] (q t : K) : K :=
  zetaProd (ptBinom q t) (ptSbar lam rho hcompat) (ptO lam rho hcompat)
    (ptI lam rho) (ptI lam rho) R S

/-- Reduced rational form `q ^ tauExpQ * t ^ tauExpT * zetaReducedIdx` of `fwdProbIdx`. -/
def fwdProbReducedIdx {K : Type*} [Field K] (q t : K) : K :=
  q ^ tauExpQ lam rho hcompat R S * t ^ tauExpT lam rho hcompat R S *
    zetaReducedIdx lam rho hcompat R S q t

/-- Reduced rational form `q ^ tauExpQ * t ^ tauExpT * zetaBarReducedIdx` of `bwdProbIdx`. -/
def bwdProbReducedIdx {K : Type*} [Field K] (q t : K) : K :=
  q ^ tauExpQ lam rho hcompat R S * t ^ tauExpT lam rho hcompat R S *
    zetaBarReducedIdx lam rho hcompat R S q t

/-- Agreement of `zetaIdx` with `zetaReducedIdx` for nonzero `q, t`. -/
theorem zetaIdx_eq_zetaReducedIdx {K : Type*} [Field K] {q t : K} (hq : q ≠ 0) (ht : t ≠ 0) :
    zetaIdx q t lam rho hcompat R S = zetaReducedIdx lam rho hcompat R S q t :=
  zetaProd_congr lam rho hcompat (ptO lam rho hcompat) (ptR lam rho) R S
    (isInterlacedPtPair_fwd lam rho hcompat) (fun p₁ p₂ => 1 - ptVal q t p₂ / ptVal q t p₁)
    (ptBinom q t) fun h => by rw [ptVal_div_eq_pow_of_ptLt hq ht h, ptBinom]

/-- Agreement of `zetaBarIdx` with `zetaBarReducedIdx` for nonzero `q, t`. -/
theorem zetaBarIdx_eq_zetaBarReducedIdx {K : Type*} [Field K] {q t : K}
    (hq : q ≠ 0) (ht : t ≠ 0) :
    zetaBarIdx q t lam rho hcompat R S = zetaBarReducedIdx lam rho hcompat R S q t :=
  zetaProd_congr lam rho hcompat (ptSbar lam rho hcompat) (ptI lam rho) R S
    (isInterlacedPtPair_bwd lam rho hcompat) (fun p₁ p₂ => 1 - ptVal q t p₂ / ptVal q t p₁)
    (ptBinom q t) fun h => by rw [ptVal_div_eq_pow_of_ptLt hq ht h, ptBinom]

private theorem tendsto_zetaReduced_zero_aux (pS : Fin (remCount lam rho + 1) → ℤ × ℤ)
    (pR : Fin (remCount lam rho) → ℤ × ℤ) (hp : IsInterlacedPtPair lam rho hcompat pS pR) :
    Tendsto (fun p : ℝ × ℝ => zetaProd (ptBinom p.1 p.2) pS (ptO lam rho hcompat)
      pR (ptI lam rho) R S) (𝓝 (0, 0)) (𝓝 1) := by
  have h := zetaProd_prop lam rho hcompat (M := ℝ × ℝ → ℝ) (fun F => Tendsto F (𝓝 (0, 0)) (𝓝 1))
    tendsto_const_nhds (fun _ _ ha hb => by simpa [Pi.mul_def] using ha.mul hb)
    (fun _ _ ha hb => by simpa [Pi.div_def] using ha.div hb one_ne_zero)
    pS pR R S hp (fun p₁ p₂ p => ptBinom p.1 p.2 p₁ p₂) fun {p₁ p₂} hpt => by
      have h0 : (0 : ℝ) ^ (p₂.1 - p₁.1).toNat * (0 : ℝ) ^ (p₂.2 - p₁.2).toNat = 0 := by
        rcases ptLt_toNat_ne_zero hpt with h | h <;> simp [zero_pow h]
      have hc : Continuous (fun p : ℝ × ℝ => ptBinom p.1 p.2 p₁ p₂) :=
        continuous_const.sub ((continuous_fst.pow _).mul (continuous_snd.pow _))
      simpa [ptBinom, h0] using hc.tendsto (0, 0)
  rwa [show zetaProd (fun p₁ p₂ (p : ℝ × ℝ) => ptBinom p.1 p.2 p₁ p₂) pS (ptO lam rho hcompat)
      pR (ptI lam rho) R S = fun p => zetaProd (ptBinom p.1 p.2) pS (ptO lam rho hcompat)
        pR (ptI lam rho) R S by funext p; simp [zetaProd]] at h

/-- Limit of `ζ_{R, S}` as `(q, t) → (0, 0)` within `(0, 1) × (0, 1)`. -/
theorem tendsto_zetaIdx_zero :
    Tendsto (fun p : ℝ × ℝ => zetaIdx p.1 p.2 lam rho hcompat R S)
      (𝓝[Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1] (0, 0)) (𝓝 1) :=
  ((tendsto_zetaReduced_zero_aux lam rho hcompat R S _ _
    (isInterlacedPtPair_fwd lam rho hcompat)).mono_left nhdsWithin_le_nhds).congr' <| by
    filter_upwards [self_mem_nhdsWithin] with p hp
    exact (zetaIdx_eq_zetaReducedIdx lam rho hcompat R S (ne_of_gt hp.1.1) (ne_of_gt hp.2.1)).symm

/-- Limit of `ζ̄_{R, S}` as `(q, t) → (0, 0)` within `(0, 1) × (0, 1)`. -/
theorem tendsto_zetaBarIdx_zero :
    Tendsto (fun p : ℝ × ℝ => zetaBarIdx p.1 p.2 lam rho hcompat R S)
      (𝓝[Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1] (0, 0)) (𝓝 1) :=
  ((tendsto_zetaReduced_zero_aux lam rho hcompat R S _ _
    (isInterlacedPtPair_bwd lam rho hcompat)).mono_left nhdsWithin_le_nhds).congr' <| by
    filter_upwards [self_mem_nhdsWithin] with p hp
    exact (zetaBarIdx_eq_zetaBarReducedIdx lam rho hcompat R S
      (ne_of_gt hp.1.1) (ne_of_gt hp.2.1)).symm

private theorem ptBinom_pos_of_Ico {q t : ℝ} (hq : q ∈ Ico (0 : ℝ) 1) (ht : t ∈ Ico (0 : ℝ) 1)
    {p₁ p₂ : ℤ × ℤ} (h : ptLt p₁ p₂) : 0 < ptBinom q t p₁ p₂ := by
  rw [ptBinom, sub_pos]; rcases ptLt_toNat_ne_zero h with ha | hb
  · have := pow_lt_one₀ hq.1 hq.2 ha; have := pow_nonneg hq.1 (p₂.1 - p₁.1).toNat
    have := pow_le_one₀ (n := (p₂.2 - p₁.2).toNat) ht.1 (le_of_lt ht.2); nlinarith
  · have := pow_le_one₀ (n := (p₂.1 - p₁.1).toNat) hq.1 (le_of_lt hq.2)
    have := pow_lt_one₀ ht.1 ht.2 hb; have := pow_nonneg ht.1 (p₂.2 - p₁.2).toNat; nlinarith

/-- Strict positivity of `zetaReducedIdx` for real parameters `q, t ∈ [0, 1)`. -/
theorem zetaReducedIdx_pos_of_Ico {q t : ℝ} (hq : q ∈ Ico (0 : ℝ) 1) (ht : t ∈ Ico (0 : ℝ) 1) :
    0 < zetaReducedIdx lam rho hcompat R S q t :=
  zetaProd_prop lam rho hcompat (· > 0) zero_lt_one (fun _ _ => mul_pos) (fun _ _ => div_pos)
    _ _ R S (isInterlacedPtPair_fwd lam rho hcompat) (ptBinom q t) (ptBinom_pos_of_Ico hq ht)

/-- Strict positivity of `zetaBarReducedIdx` for real parameters `q, t ∈ [0, 1)`. -/
theorem zetaBarReducedIdx_pos_of_Ico {q t : ℝ} (hq : q ∈ Ico (0 : ℝ) 1) (ht : t ∈ Ico (0 : ℝ) 1) :
    0 < zetaBarReducedIdx lam rho hcompat R S q t :=
  zetaProd_prop lam rho hcompat (· > 0) zero_lt_one (fun _ _ => mul_pos) (fun _ _ => div_pos)
    _ _ R S (isInterlacedPtPair_bwd lam rho hcompat) (ptBinom q t) (ptBinom_pos_of_Ico hq ht)

/-- Nonnegativity of `fwdProbReducedIdx` for `q, t ∈ [0, 1)`. -/
theorem fwdProbReducedIdx_nonneg_of_Ico {q t : ℝ} (hq : q ∈ Ico (0 : ℝ) 1)
    (ht : t ∈ Ico (0 : ℝ) 1) : 0 ≤ fwdProbReducedIdx lam rho hcompat R S q t :=
  mul_nonneg (mul_nonneg (pow_nonneg hq.1 _) (pow_nonneg ht.1 _))
    (le_of_lt (zetaReducedIdx_pos_of_Ico lam rho hcompat R S hq ht))

/-- Nonnegativity of `bwdProbReducedIdx` for `q, t ∈ [0, 1)`. -/
theorem bwdProbReducedIdx_nonneg_of_Ico {q t : ℝ} (hq : q ∈ Ico (0 : ℝ) 1)
    (ht : t ∈ Ico (0 : ℝ) 1) : 0 ≤ bwdProbReducedIdx lam rho hcompat R S q t :=
  mul_nonneg (mul_nonneg (pow_nonneg hq.1 _) (pow_nonneg ht.1 _))
    (le_of_lt (zetaBarReducedIdx_pos_of_Ico lam rho hcompat R S hq ht))
end ExplicitRS

section ImplicitRS
variable {R : Finset (Fin (remCount lam rho))} {S : Finset (Fin (remCount lam rho + 1))}

/-- Agreement of `fwdProbIdx` with `fwdProbReducedIdx` for nonzero `q, t`. -/
theorem fwdProbIdx_eq_fwdProbReducedIdx {K : Type*} [Field K] {q t : K} (hq : q ≠ 0) (ht : t ≠ 0)
    (hcard : S.card = R.card ∨ S.card = R.card + 1) :
    fwdProbIdx q t lam rho hcompat R S = fwdProbReducedIdx lam rho hcompat R S q t := by
  rw [fwdProbIdx_eq_tauIdx_mul_zetaIdx hq ht, tauIdx_eq_pow lam rho hcompat hq ht hcard,
    zetaIdx_eq_zetaReducedIdx lam rho hcompat R S hq ht, fwdProbReducedIdx]

/-- Agreement of `bwdProbIdx` with `bwdProbReducedIdx` for nonzero `q, t`. -/
theorem bwdProbIdx_eq_bwdProbReducedIdx {K : Type*} [Field K] {q t : K} (hq : q ≠ 0) (ht : t ≠ 0)
    (hcard : S.card = R.card ∨ S.card = R.card + 1) :
    bwdProbIdx q t lam rho hcompat R S = bwdProbReducedIdx lam rho hcompat R S q t := by
  rw [bwdProbIdx_eq_tauBarIdx_mul_zetaBarIdx hq ht, tauBarIdx_eq_pow lam rho hcompat hq ht hcard,
    zetaBarIdx_eq_zetaBarReducedIdx lam rho hcompat R S hq ht, bwdProbReducedIdx]

private theorem tendsto_probIdx_zero_aux {f g : ℝ → ℝ → ℝ} {k : ℕ}
    (hR : R.card = k ∨ (k ≠ 0 ∧ R.card = k - 1)) (hS : S.card = k)
    (hfg : ∀ q t : ℝ, q ≠ 0 → t ≠ 0 →
      f q t = q ^ tauExpQ lam rho hcompat R S * t ^ tauExpT lam rho hcompat R S * g q t)
    (hg : Tendsto (fun p : ℝ × ℝ => g p.1 p.2) (𝓝 (0, 0)) (𝓝 1)) :
    Tendsto (fun p : ℝ × ℝ => f p.1 p.2) (𝓝[Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1] (0, 0))
      (𝓝 (if S = rowIdxFun (remCount lam rho) k R then (1 : ℝ) else 0)) := by
  have hiff := (tauExpQ_eq_zero_and_tauExpT_eq_zero_iff lam rho hcompat
    (card_or_of_valid hR hS)).trans (eq_rowIdxFun_iff hS)
  have hval : (0 : ℝ) ^ tauExpQ lam rho hcompat R S * (0 : ℝ) ^ tauExpT lam rho hcompat R S =
      if S = rowIdxFun (remCount lam rho) k R then 1 else 0 := by
    simp only [← hiff]
    cases tauExpQ lam rho hcompat R S <;> cases tauExpT lam rho hcompat R S <;> simp
  have hc : Continuous (fun p : ℝ × ℝ =>
      p.1 ^ tauExpQ lam rho hcompat R S * p.2 ^ tauExpT lam rho hcompat R S) :=
    (continuous_fst.pow _).mul (continuous_snd.pow _)
  have hm : Tendsto (fun p : ℝ × ℝ =>
        p.1 ^ tauExpQ lam rho hcompat R S * p.2 ^ tauExpT lam rho hcompat R S * g p.1 p.2)
      (𝓝 (0, 0)) (𝓝 (if S = rowIdxFun (remCount lam rho) k R then (1 : ℝ) else 0)) := by
    simpa [hval] using (hc.tendsto (0, 0)).mul hg
  refine (hm.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with p hp
  exact (hfg p.1 p.2 (ne_of_gt hp.1.1) (ne_of_gt hp.2.1)).symm

/-- Index-level limit of `fwdProbIdx` as `(q, t) → (0, 0)` within `(0, 1) × (0, 1)`. -/
theorem tendsto_fwdProbIdx_zero {k : ℕ} (hR : R.card = k ∨ (k ≠ 0 ∧ R.card = k - 1))
    (hS : S.card = k) :
    Tendsto (fun p : ℝ × ℝ => fwdProbIdx p.1 p.2 lam rho hcompat R S)
      (𝓝[Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1] (0, 0))
      (𝓝 (if S = rowIdxFun (remCount lam rho) k R then (1 : ℝ) else 0)) :=
  tendsto_probIdx_zero_aux lam rho hcompat hR hS
    (fun _ _ hq ht => fwdProbIdx_eq_fwdProbReducedIdx lam rho hcompat hq ht
      (card_or_of_valid hR hS))
    (tendsto_zetaReduced_zero_aux lam rho hcompat R S _ _ (isInterlacedPtPair_fwd lam rho hcompat))

/-- Index-level limit of `bwdProbIdx` as `(q, t) → (0, 0)` within `(0, 1) × (0, 1)`. -/
theorem tendsto_bwdProbIdx_zero {k : ℕ} (hR : R.card = k ∨ (k ≠ 0 ∧ R.card = k - 1))
    (hS : S.card = k) :
    Tendsto (fun p : ℝ × ℝ => bwdProbIdx p.1 p.2 lam rho hcompat R S)
      (𝓝[Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1] (0, 0))
      (𝓝 (if S = rowIdxFun (remCount lam rho) k R then (1 : ℝ) else 0)) :=
  tendsto_probIdx_zero_aux lam rho hcompat hR hS
    (fun _ _ hq ht => bwdProbIdx_eq_bwdProbReducedIdx lam rho hcompat hq ht
      (card_or_of_valid hR hS))
    (tendsto_zetaReduced_zero_aux lam rho hcompat R S _ _ (isInterlacedPtPair_bwd lam rho hcompat))

/-- Nonnegativity of `fwdProbIdx` for `q, t ∈ (0, 1)`. -/
theorem fwdProbIdx_nonneg_of_Ioo {q t : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1)
    (hcard : S.card = R.card ∨ S.card = R.card + 1) : 0 ≤ fwdProbIdx q t lam rho hcompat R S := by
  rw [fwdProbIdx_eq_fwdProbReducedIdx lam rho hcompat (ne_of_gt hq.1) (ne_of_gt ht.1) hcard]
  exact fwdProbReducedIdx_nonneg_of_Ico lam rho hcompat R S ⟨hq.1.le, hq.2⟩ ⟨ht.1.le, ht.2⟩

/-- Nonnegativity of `bwdProbIdx` for `q, t ∈ (0, 1)`. -/
theorem bwdProbIdx_nonneg_of_Ioo {q t : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1)
    (hcard : S.card = R.card ∨ S.card = R.card + 1) : 0 ≤ bwdProbIdx q t lam rho hcompat R S := by
  rw [bwdProbIdx_eq_bwdProbReducedIdx lam rho hcompat (ne_of_gt hq.1) (ne_of_gt ht.1) hcard]
  exact bwdProbReducedIdx_nonneg_of_Ico lam rho hcompat R S ⟨hq.1.le, hq.2⟩ ⟨ht.1.le, ht.2⟩

private theorem inv_mem_Ioo_of_Ioi {x : ℝ} (hx : x ∈ Ioi (1 : ℝ)) : x⁻¹ ∈ Ioo (0 : ℝ) 1 :=
  ⟨inv_pos.mpr (lt_trans zero_lt_one hx), inv_lt_one_of_one_lt₀ hx⟩

/-- Nonnegativity of `fwdProbIdx` for `q, t ∈ (1, ∞)`. -/
theorem fwdProbIdx_nonneg_of_Ioi {q t : ℝ} (hq : q ∈ Ioi (1 : ℝ)) (ht : t ∈ Ioi (1 : ℝ))
    (hcard : S.card = R.card ∨ S.card = R.card + 1) : 0 ≤ fwdProbIdx q t lam rho hcompat R S := by
  rw [show fwdProbIdx q t lam rho hcompat R S = _ by
    simpa [inv_inv] using fwdProbIdx_inv_eq_transpose q⁻¹ t⁻¹ lam rho hcompat R S]
  exact fwdProbIdx_nonneg_of_Ioo rho.transpose lam.transpose (isCompatiblePair_transpose hcompat)
    (inv_mem_Ioo_of_Ioi ht) (inv_mem_Ioo_of_Ioi hq) (by simpa [Finset.card_map] using hcard)

/-- Nonnegativity of `bwdProbIdx` for `q, t ∈ (1, ∞)`. -/
theorem bwdProbIdx_nonneg_of_Ioi {q t : ℝ} (hq : q ∈ Ioi (1 : ℝ)) (ht : t ∈ Ioi (1 : ℝ))
    (hcard : S.card = R.card ∨ S.card = R.card + 1) : 0 ≤ bwdProbIdx q t lam rho hcompat R S := by
  rw [show bwdProbIdx q t lam rho hcompat R S = _ by
    simpa [inv_inv] using bwdProbIdx_inv_eq_transpose q⁻¹ t⁻¹ lam rho hcompat R S]
  exact bwdProbIdx_nonneg_of_Ioo rho.transpose lam.transpose (isCompatiblePair_transpose hcompat)
    (inv_mem_Ioo_of_Ioi ht) (inv_mem_Ioo_of_Ioi hq) (by simpa [Finset.card_map] using hcard)

private theorem mem_bwdIdxSet_iff {d k : ℕ} {R : Finset (Fin d)} :
    R ∈ (Finset.univ : Finset (Fin d)).powersetCard k ∪
      (if k = 0 then ∅ else (Finset.univ : Finset (Fin d)).powersetCard (k - 1)) ↔
      R.card = k ∨ (k ≠ 0 ∧ R.card = k - 1) := by
  rw [Finset.mem_union, Finset.mem_powersetCard]; split_ifs with hk <;> simp [hk]

/-- Upper bound `fwdProbIdx ≤ 1` on `(0, 1)` or `(1, ∞)` assuming the forward sum is `1`. -/
theorem fwdProbIdx_le_one_of_sum_eq_one {q t : ℝ}
    (hqt : (q ∈ Ioo (0 : ℝ) 1 ∧ t ∈ Ioo (0 : ℝ) 1) ∨ (q ∈ Ioi (1 : ℝ) ∧ t ∈ Ioi (1 : ℝ))) {k : ℕ}
    (hR : R.card = k ∨ (k ≠ 0 ∧ R.card = k - 1)) (hS : S.card = k)
    (hsum : ∑ S' ∈ (Finset.univ : Finset (Fin (remCount lam rho + 1))).powersetCard k,
      fwdProbIdx q t lam rho hcompat R S' = 1) : fwdProbIdx q t lam rho hcompat R S ≤ 1 :=
  hsum ▸ Finset.single_le_sum (f := fun S' => fwdProbIdx q t lam rho hcompat R S') (fun _ hS' =>
    hqt.elim (fun ⟨hq, ht⟩ => fwdProbIdx_nonneg_of_Ioo lam rho hcompat hq ht
        (card_or_of_valid hR (Finset.mem_powersetCard.mp hS').2))
      (fun ⟨hq, ht⟩ => fwdProbIdx_nonneg_of_Ioi lam rho hcompat hq ht
        (card_or_of_valid hR (Finset.mem_powersetCard.mp hS').2)))
    (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hS⟩)

/-- Upper bound `bwdProbIdx ≤ 1` on `(0, 1)` or `(1, ∞)` assuming the backward sum is `1`. -/
theorem bwdProbIdx_le_one_of_sum_eq_one {q t : ℝ}
    (hqt : (q ∈ Ioo (0 : ℝ) 1 ∧ t ∈ Ioo (0 : ℝ) 1) ∨ (q ∈ Ioi (1 : ℝ) ∧ t ∈ Ioi (1 : ℝ))) {k : ℕ}
    (hR : R.card = k ∨ (k ≠ 0 ∧ R.card = k - 1)) (hS : S.card = k)
    (hsum : ∑ R' ∈ (Finset.univ : Finset (Fin (remCount lam rho))).powersetCard k ∪
        (if k = 0 then ∅ else (Finset.univ : Finset (Fin (remCount lam rho))).powersetCard (k - 1)),
      bwdProbIdx q t lam rho hcompat R' S = 1) : bwdProbIdx q t lam rho hcompat R S ≤ 1 :=
  hsum ▸ Finset.single_le_sum (f := fun R' => bwdProbIdx q t lam rho hcompat R' S) (fun _ hR' =>
    hqt.elim (fun ⟨hq, ht⟩ => bwdProbIdx_nonneg_of_Ioo lam rho hcompat hq ht
        (card_or_of_valid (mem_bwdIdxSet_iff.mp hR') hS))
      (fun ⟨hq, ht⟩ => bwdProbIdx_nonneg_of_Ioi lam rho hcompat hq ht
        (card_or_of_valid (mem_bwdIdxSet_iff.mp hR') hS)))
    (mem_bwdIdxSet_iff.mpr hR)

/-- Upper bound `fwdProbReducedIdx ≤ 1` on `[0, 1)` assuming the reduced forward sum is `1`. -/
theorem fwdProbReducedIdx_le_one_of_sum_eq_one {q t : ℝ} (hq : q ∈ Ico (0 : ℝ) 1)
    (ht : t ∈ Ico (0 : ℝ) 1) {k : ℕ} (hS : S.card = k)
    (hsum : ∑ S' ∈ (Finset.univ : Finset (Fin (remCount lam rho + 1))).powersetCard k,
      fwdProbReducedIdx lam rho hcompat R S' q t = 1) :
    fwdProbReducedIdx lam rho hcompat R S q t ≤ 1 :=
  hsum ▸ Finset.single_le_sum (f := fun S' => fwdProbReducedIdx lam rho hcompat R S' q t)
    (fun S' _ => fwdProbReducedIdx_nonneg_of_Ico lam rho hcompat R S' hq ht)
    (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hS⟩)

/-- Upper bound `bwdProbReducedIdx ≤ 1` on `[0, 1)` assuming the reduced backward sum is `1`. -/
theorem bwdProbReducedIdx_le_one_of_sum_eq_one {q t : ℝ} (hq : q ∈ Ico (0 : ℝ) 1)
    (ht : t ∈ Ico (0 : ℝ) 1) {k : ℕ} (hR : R.card = k ∨ (k ≠ 0 ∧ R.card = k - 1))
    (hsum : ∑ R' ∈ (Finset.univ : Finset (Fin (remCount lam rho))).powersetCard k ∪
        (if k = 0 then ∅ else (Finset.univ : Finset (Fin (remCount lam rho))).powersetCard (k - 1)),
      bwdProbReducedIdx lam rho hcompat R' S q t = 1) :
    bwdProbReducedIdx lam rho hcompat R S q t ≤ 1 :=
  hsum ▸ Finset.single_le_sum (f := fun R' => bwdProbReducedIdx lam rho hcompat R' S q t)
    (fun R' _ => bwdProbReducedIdx_nonneg_of_Ico lam rho hcompat R' S hq ht)
    (mem_bwdIdxSet_iff.mpr hR)
end ImplicitRS
end ReducedAndLimits

section PartitionLimits
variable (lam rho : YoungDiagram) {k : ℕ} {mu nu : YoungDiagram}

private theorem exists_idx_of_mem (hmu : mu ∈ DSetUnion lam rho k) (hnu : nu ∈ USet lam rho k) :
    ∃ (hcompat : IsCompatiblePair lam rho) (R : Finset (Fin (remCount lam rho)))
      (S : Finset (Fin (remCount lam rho + 1))),
      (R.card = k ∨ (k ≠ 0 ∧ R.card = k - 1)) ∧ S.card = k ∧
      mu = muOfIdx lam rho R ∧ nu = nuOfIdx lam rho hcompat S := by
  have hcompat := isCompatiblePair_of_mem_DSetUnion hmu
  obtain ⟨⟨R, hR⟩, hmuEq⟩ := (muOfIdxUnionEquiv lam rho hcompat k).surjective ⟨mu, hmu⟩
  obtain ⟨⟨S, hS⟩, hnuEq⟩ := (nuOfIdxEquiv lam rho hcompat k).surjective ⟨nu, hnu⟩
  exact ⟨hcompat, R, S, hR, hS, by simpa using (congrArg Subtype.val hmuEq).symm,
    by simpa using (congrArg Subtype.val hnuEq).symm⟩

private theorem tendsto_prob_zero_aux {P : ℝ → ℝ → YoungDiagram → YoungDiagram → ℝ}
    {PIdx : IsCompatiblePair lam rho → ℝ → ℝ → Finset (Fin (remCount lam rho)) →
      Finset (Fin (remCount lam rho + 1)) → ℝ}
    (hmu : mu ∈ DSetUnion lam rho k) (hnu : nu ∈ USet lam rho k)
    (heq : ∀ h q t R S, P q t (muOfIdx lam rho R) (nuOfIdx lam rho h S) = PIdx h q t R S)
    (hlim : ∀ h R S, (R.card = k ∨ (k ≠ 0 ∧ R.card = k - 1)) → S.card = k →
      Tendsto (fun p : ℝ × ℝ => PIdx h p.1 p.2 R S) (𝓝[Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1] (0, 0))
        (𝓝 (if S = rowIdxFun (remCount lam rho) k R then (1 : ℝ) else 0))) :
    Tendsto (fun p : ℝ × ℝ => P p.1 p.2 mu nu) (𝓝[Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1] (0, 0))
      (𝓝 (if nu = (rowRule lam rho k ⟨mu, hmu⟩).1 then (1 : ℝ) else 0)) := by
  obtain ⟨hcompat, R, S, hR, hS, hmu', hnu'⟩ := exists_idx_of_mem lam rho hmu hnu
  have hrow : (rowRule lam rho k ⟨mu, hmu⟩).1 =
      nuOfIdx lam rho hcompat (rowIdxFun (remCount lam rho) k R) := by
    rw [show (⟨mu, hmu⟩ : {m // m ∈ DSetUnion lam rho k}) =
        ⟨muOfIdx lam rho R, muOfIdx_mem_DSetUnion hcompat hR⟩ from Subtype.ext hmu',
      rowRule_muOfIdx hcompat k R hR]
  have hiff : (nu = (rowRule lam rho k ⟨mu, hmu⟩).1) ↔ S = rowIdxFun (remCount lam rho) k R := by
    rw [hnu', hrow]; exact ⟨fun h => by
      simpa [addIdxOf_nuOfIdx] using congrArg (fun d => addIdxOf lam rho d hcompat) h,
      fun h => h ▸ rfl⟩
  rw [show (fun p : ℝ × ℝ => P p.1 p.2 mu nu) = fun p => PIdx hcompat p.1 p.2 R S by
      funext p; rw [hmu', hnu', heq],
    show (if nu = (rowRule lam rho k ⟨mu, hmu⟩).1 then (1 : ℝ) else 0) =
      (if S = rowIdxFun (remCount lam rho) k R then (1 : ℝ) else 0) by simp [hiff]]
  exact hlim hcompat R S hR hS

/-- Partition-level limit of `fwdProb` as `(q, t) → (0, 0)` within `(0, 1) × (0, 1)`. -/
theorem tendsto_fwdProb_zero (hmu : mu ∈ DSetUnion lam rho k) (hnu : nu ∈ USet lam rho k) :
    Tendsto (fun p : ℝ × ℝ => fwdProb p.1 p.2 lam rho mu nu)
      (𝓝[Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1] (0, 0))
      (𝓝 (if nu = (rowRule lam rho k ⟨mu, hmu⟩).1 then (1 : ℝ) else 0)) :=
  tendsto_prob_zero_aux lam rho hmu hnu (fun h q t R S => fwdProb_muOfIdx_nuOfIdx q t h R S)
    (fun h _ _ hR hS => tendsto_fwdProbIdx_zero lam rho h hR hS)

/-- Partition-level limit of `bwdProb` as `(q, t) → (0, 0)` within `(0, 1) × (0, 1)`. -/
theorem tendsto_bwdProb_zero (hmu : mu ∈ DSetUnion lam rho k) (hnu : nu ∈ USet lam rho k) :
    Tendsto (fun p : ℝ × ℝ => bwdProb p.1 p.2 lam rho mu nu)
      (𝓝[Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1] (0, 0))
      (𝓝 (if nu = (rowRule lam rho k ⟨mu, hmu⟩).1 then (1 : ℝ) else 0)) :=
  tendsto_prob_zero_aux lam rho hmu hnu (fun h q t R S => bwdProb_muOfIdx_nuOfIdx q t h R S)
    (fun h _ _ hR hS => tendsto_bwdProbIdx_zero lam rho h hR hS)

private theorem tendsto_prob_atTop_aux
    {P : ℝ → ℝ → YoungDiagram → YoungDiagram → YoungDiagram → YoungDiagram → ℝ}
    (hmu : mu ∈ DSetUnion lam rho k)
    (hinv : ∀ q t : ℝ, P q⁻¹ t⁻¹ lam rho mu nu =
      P t q rho.transpose lam.transpose mu.transpose nu.transpose)
    (h0 : Tendsto (fun p : ℝ × ℝ =>
        P p.1 p.2 rho.transpose lam.transpose mu.transpose nu.transpose)
      (𝓝[Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1] (0, 0))
      (𝓝 (if nu.transpose = (rowRule rho.transpose lam.transpose k
        ⟨mu.transpose, mem_DSetUnion_transpose.mpr hmu⟩).1 then (1 : ℝ) else 0))) :
    Tendsto (fun p : ℝ × ℝ => P p.1 p.2 lam rho mu nu) (atTop ×ˢ atTop)
      (𝓝 (if nu = (colRule lam rho k ⟨mu, hmu⟩).1 then (1 : ℝ) else 0)) := by
  have h1 : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝[Ioo (0 : ℝ) 1] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero, by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx; exact inv_mem_Ioo_of_Ioi hx⟩
  have hswap : Tendsto (fun p : ℝ × ℝ => (p.2⁻¹, p.1⁻¹)) (atTop ×ˢ atTop)
      (𝓝[Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1] (0, 0)) := by
    rw [nhdsWithin_prod_eq]; exact (h1.comp tendsto_snd).prodMk (h1.comp tendsto_fst)
  have hiff : (nu.transpose = (rowRule rho.transpose lam.transpose k
      ⟨mu.transpose, mem_DSetUnion_transpose.mpr hmu⟩).1) ↔
      nu = (colRule lam rho k ⟨mu, hmu⟩).1 := by
    rw [← colRule_transpose_eq_rowRule lam rho k ⟨mu, hmu⟩]
    exact ⟨fun h => by simpa [transpose_transpose] using congrArg YoungDiagram.transpose h,
      congrArg YoungDiagram.transpose⟩
  rw [show (fun p : ℝ × ℝ => P p.1 p.2 lam rho mu nu) = fun p =>
      P p.2⁻¹ p.1⁻¹ rho.transpose lam.transpose mu.transpose nu.transpose by
    funext p; simpa [inv_inv] using hinv p.1⁻¹ p.2⁻¹]
  simpa [Function.comp_def, hiff] using h0.comp hswap

/-- Partition-level limit of `fwdProb` as `(q, t) → (∞, ∞)`, recovering `colRule`. -/
theorem tendsto_fwdProb_atTop (hmu : mu ∈ DSetUnion lam rho k) (hnu : nu ∈ USet lam rho k) :
    Tendsto (fun p : ℝ × ℝ => fwdProb p.1 p.2 lam rho mu nu) (atTop ×ˢ atTop)
      (𝓝 (if nu = (colRule lam rho k ⟨mu, hmu⟩).1 then (1 : ℝ) else 0)) :=
  tendsto_prob_atTop_aux lam rho hmu (fun q t => fwdProb_inv_eq_transpose q t lam rho mu nu)
    (tendsto_fwdProb_zero rho.transpose lam.transpose
      (mem_DSetUnion_transpose.mpr hmu) (mem_USet_transpose.mpr hnu))

/-- Partition-level limit of `bwdProb` as `(q, t) → (∞, ∞)`, recovering `colRule`. -/
theorem tendsto_bwdProb_atTop (hmu : mu ∈ DSetUnion lam rho k) (hnu : nu ∈ USet lam rho k) :
    Tendsto (fun p : ℝ × ℝ => bwdProb p.1 p.2 lam rho mu nu) (atTop ×ˢ atTop)
      (𝓝 (if nu = (colRule lam rho k ⟨mu, hmu⟩).1 then (1 : ℝ) else 0)) :=
  tendsto_prob_atTop_aux lam rho hmu (fun q t => bwdProb_inv_eq_transpose q t lam rho mu nu)
    (tendsto_bwdProb_zero rho.transpose lam.transpose
      (mem_DSetUnion_transpose.mpr hmu) (mem_USet_transpose.mpr hnu))

/-- Partition-level nonnegativity of `fwdProb` for `q, t ∈ (0, 1)` or `q, t ∈ (1, ∞)`. -/
theorem fwdProb_nonneg {q t : ℝ}
    (hqt : (q ∈ Ioo (0 : ℝ) 1 ∧ t ∈ Ioo (0 : ℝ) 1) ∨ (q ∈ Ioi (1 : ℝ) ∧ t ∈ Ioi (1 : ℝ)))
    (hmu : mu ∈ DSetUnion lam rho k) (hnu : nu ∈ USet lam rho k) :
    0 ≤ fwdProb q t lam rho mu nu := by
  obtain ⟨hcompat, R, S, hR, hS, rfl, rfl⟩ := exists_idx_of_mem lam rho hmu hnu
  rw [fwdProb_muOfIdx_nuOfIdx]
  exact hqt.elim
    (fun ⟨hq, ht⟩ => fwdProbIdx_nonneg_of_Ioo lam rho hcompat hq ht (card_or_of_valid hR hS))
    (fun ⟨hq, ht⟩ => fwdProbIdx_nonneg_of_Ioi lam rho hcompat hq ht (card_or_of_valid hR hS))

/-- Partition-level nonnegativity of `bwdProb` for `q, t ∈ (0, 1)` or `q, t ∈ (1, ∞)`. -/
theorem bwdProb_nonneg {q t : ℝ}
    (hqt : (q ∈ Ioo (0 : ℝ) 1 ∧ t ∈ Ioo (0 : ℝ) 1) ∨ (q ∈ Ioi (1 : ℝ) ∧ t ∈ Ioi (1 : ℝ)))
    (hmu : mu ∈ DSetUnion lam rho k) (hnu : nu ∈ USet lam rho k) :
    0 ≤ bwdProb q t lam rho mu nu := by
  obtain ⟨hcompat, R, S, hR, hS, rfl, rfl⟩ := exists_idx_of_mem lam rho hmu hnu
  rw [bwdProb_muOfIdx_nuOfIdx]
  exact hqt.elim
    (fun ⟨hq, ht⟩ => bwdProbIdx_nonneg_of_Ioo lam rho hcompat hq ht (card_or_of_valid hR hS))
    (fun ⟨hq, ht⟩ => bwdProbIdx_nonneg_of_Ioi lam rho hcompat hq ht (card_or_of_valid hR hS))
end PartitionLimits

section UnconditionalLocalBounds
variable (lam rho : YoungDiagram)

private theorem isGenericQT_of_Ioo_or_Ioi {q t : ℝ}
    (hqt : (q ∈ Ioo (0 : ℝ) 1 ∧ t ∈ Ioo (0 : ℝ) 1) ∨ (q ∈ Ioi (1 : ℝ) ∧ t ∈ Ioi (1 : ℝ))) :
    IsGenericQT q t :=
  hqt.elim
    (fun ⟨hq, ht⟩ => isGenericQT_real_Ioo hq.1 hq.2 ht.1 ht.2)
    (fun ⟨hq, ht⟩ => isGenericQT_real_Ioi hq ht)

private theorem continuousAt_zetaProd_of_Ico_local {q t : ℝ}
    (hq : q ∈ Ico (0 : ℝ) 1) (ht : t ∈ Ico (0 : ℝ) 1)
    (hcompat : IsCompatiblePair lam rho)
    (pS : Fin (remCount lam rho + 1) → ℤ × ℤ) (pR : Fin (remCount lam rho) → ℤ × ℤ)
    (R : Finset (Fin (remCount lam rho))) (S : Finset (Fin (remCount lam rho + 1)))
    (hp : IsInterlacedPtPair lam rho hcompat pS pR) :
    ContinuousAt (fun p : ℝ × ℝ =>
      zetaProd (ptBinom p.1 p.2) pS (ptO lam rho hcompat) pR (ptI lam rho) R S) (q, t) := by
  have h := zetaProd_prop lam rho hcompat (M := ℝ × ℝ → ℝ)
    (fun F => ContinuousAt F (q, t) ∧ 0 < F (q, t))
    ⟨continuousAt_const, zero_lt_one⟩
    (fun _ _ ha hb => ⟨ha.1.mul hb.1, mul_pos ha.2 hb.2⟩)
    (fun _ _ ha hb => ⟨ha.1.div hb.1 hb.2.ne', div_pos ha.2 hb.2⟩)
    pS pR R S hp (fun p₁ p₂ p => ptBinom p.1 p.2 p₁ p₂) fun {p₁ p₂} hpt =>
      ⟨(continuous_const.sub ((continuous_fst.pow _).mul (continuous_snd.pow _))).continuousAt,
        ptBinom_pos_of_Ico hq ht hpt⟩
  have heq : zetaProd (fun p₁ p₂ (p : ℝ × ℝ) => ptBinom p.1 p.2 p₁ p₂) pS (ptO lam rho hcompat)
      pR (ptI lam rho) R S =
      fun p => zetaProd (ptBinom p.1 p.2) pS (ptO lam rho hcompat) pR (ptI lam rho) R S := by
    funext p; simp [zetaProd]
  exact (heq ▸ h).1

private theorem eq_one_of_continuousAt_Ico_local {q t : ℝ}
    (hq : q ∈ Ico (0 : ℝ) 1) (ht : t ∈ Ico (0 : ℝ) 1) {f : ℝ × ℝ → ℝ}
    (hcont : ContinuousAt f (q, t))
    (hIoo : ∀ p : ℝ × ℝ, p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 → f p = 1) : f (q, t) = 1 := by
  have : (𝓝[Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1] (q, t)).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_prod_eq, closure_Ioo (zero_ne_one' ℝ)]
    exact ⟨⟨hq.1, hq.2.le⟩, ⟨ht.1, ht.2.le⟩⟩
  refine tendsto_nhds_unique (l := 𝓝[Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1] (q, t))
    (hcont.tendsto.mono_left nhdsWithin_le_nhds) (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with p hp using (hIoo p hp).symm

/-- **Corollary 4.7(3) (index-level, forward)**: `fwdProbIdx q t lam rho hcompat R S ∈ [0, 1]`
unconditionally for `(q, t) ∈ (0, 1)²` or `(q, t) ∈ (1, ∞)²`. -/
theorem fwdProbIdx_mem_Icc (hcompat : IsCompatiblePair lam rho) {q t : ℝ}
    (hqt : (q ∈ Ioo (0 : ℝ) 1 ∧ t ∈ Ioo (0 : ℝ) 1) ∨ (q ∈ Ioi (1 : ℝ) ∧ t ∈ Ioi (1 : ℝ)))
    {k : ℕ} {R : Finset (Fin (remCount lam rho))} {S : Finset (Fin (remCount lam rho + 1))}
    (hR : R.card = k ∨ (k ≠ 0 ∧ R.card = k - 1)) (hS : S.card = k) :
    fwdProbIdx q t lam rho hcompat R S ∈ Icc (0 : ℝ) 1 :=
  ⟨hqt.elim
      (fun ⟨hq, ht⟩ => fwdProbIdx_nonneg_of_Ioo lam rho hcompat hq ht (card_or_of_valid hR hS))
      (fun ⟨hq, ht⟩ => fwdProbIdx_nonneg_of_Ioi lam rho hcompat hq ht (card_or_of_valid hR hS)),
    fwdProbIdx_le_one_of_sum_eq_one lam rho hcompat hqt hR hS
      (sum_fwdProbIdx_eq_one (isGenericQT_of_Ioo_or_Ioi hqt) lam rho hcompat hR)⟩

/-- **Corollary 4.7(3) (index-level, backward)**: `bwdProbIdx q t lam rho hcompat R S ∈ [0, 1]`
unconditionally for `(q, t) ∈ (0, 1)²` or `(q, t) ∈ (1, ∞)²`. -/
theorem bwdProbIdx_mem_Icc (hcompat : IsCompatiblePair lam rho) {q t : ℝ}
    (hqt : (q ∈ Ioo (0 : ℝ) 1 ∧ t ∈ Ioo (0 : ℝ) 1) ∨ (q ∈ Ioi (1 : ℝ) ∧ t ∈ Ioi (1 : ℝ)))
    {k : ℕ} {R : Finset (Fin (remCount lam rho))} {S : Finset (Fin (remCount lam rho + 1))}
    (hR : R.card = k ∨ (k ≠ 0 ∧ R.card = k - 1)) (hS : S.card = k) :
    bwdProbIdx q t lam rho hcompat R S ∈ Icc (0 : ℝ) 1 :=
  ⟨hqt.elim
      (fun ⟨hq, ht⟩ => bwdProbIdx_nonneg_of_Ioo lam rho hcompat hq ht (card_or_of_valid hR hS))
      (fun ⟨hq, ht⟩ => bwdProbIdx_nonneg_of_Ioi lam rho hcompat hq ht (card_or_of_valid hR hS)),
    bwdProbIdx_le_one_of_sum_eq_one lam rho hcompat hqt hR hS
      (sum_bwdProbIdx_eq_one (isGenericQT_of_Ioo_or_Ioi hqt) lam rho hcompat hS)⟩

private theorem continuousAt_sum_local {ι : Type*} (s : Finset ι) {f : ι → ℝ × ℝ → ℝ}
    {x : ℝ × ℝ} (hf : ∀ i ∈ s, ContinuousAt (f i) x) :
    ContinuousAt (fun p => ∑ i ∈ s, f i p) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | insert a s ha ih =>
    have heq : (fun p => ∑ i ∈ insert a s, f i p) = fun p => f a p + ∑ i ∈ s, f i p := by
      funext p; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Local forward sum-to-one identity for the continuous extension `fwdProbReducedIdx` on
`[0, 1)²`. -/
theorem sum_fwdProbReducedIdx_eq_one (hcompat : IsCompatiblePair lam rho) {q t : ℝ}
    (hq : q ∈ Ico (0 : ℝ) 1) (ht : t ∈ Ico (0 : ℝ) 1) {k : ℕ}
    {R : Finset (Fin (remCount lam rho))} (hR : R.card = k ∨ (k ≠ 0 ∧ R.card = k - 1)) :
    ∑ S ∈ (Finset.univ : Finset (Fin (remCount lam rho + 1))).powersetCard k,
      fwdProbReducedIdx lam rho hcompat R S q t = 1 := by
  refine eq_one_of_continuousAt_Ico_local hq ht
    (continuousAt_sum_local _ fun S _ =>
      (((continuous_fst.pow _).mul (continuous_snd.pow _)).continuousAt).mul
        (continuousAt_zetaProd_of_Ico_local lam rho hq ht hcompat _ _ R S
          (isInterlacedPtPair_fwd lam rho hcompat)))
    fun p hp => ?_
  rw [← sum_fwdProbIdx_eq_one (isGenericQT_real_Ioo hp.1.1 hp.1.2 hp.2.1 hp.2.2) lam rho hcompat hR]
  exact Finset.sum_congr rfl fun S hS =>
    (fwdProbIdx_eq_fwdProbReducedIdx lam rho hcompat hp.1.1.ne' hp.2.1.ne'
      (card_or_of_valid hR (Finset.mem_powersetCard.mp hS).2)).symm

/-- Local backward sum-to-one identity for the continuous extension `bwdProbReducedIdx` on
`[0, 1)²`. -/
theorem sum_bwdProbReducedIdx_eq_one (hcompat : IsCompatiblePair lam rho) {q t : ℝ}
    (hq : q ∈ Ico (0 : ℝ) 1) (ht : t ∈ Ico (0 : ℝ) 1) {k : ℕ}
    {S : Finset (Fin (remCount lam rho + 1))} (hS : S.card = k) :
    ∑ R ∈ (Finset.univ : Finset (Fin (remCount lam rho))).powersetCard k ∪
        (if k = 0 then ∅
          else (Finset.univ : Finset (Fin (remCount lam rho))).powersetCard (k - 1)),
      bwdProbReducedIdx lam rho hcompat R S q t = 1 := by
  refine eq_one_of_continuousAt_Ico_local hq ht
    (continuousAt_sum_local _ fun R _ =>
      (((continuous_fst.pow _).mul (continuous_snd.pow _)).continuousAt).mul
        (continuousAt_zetaProd_of_Ico_local lam rho hq ht hcompat _ _ R S
          (isInterlacedPtPair_bwd lam rho hcompat)))
    fun p hp => ?_
  rw [← sum_bwdProbIdx_eq_one (isGenericQT_real_Ioo hp.1.1 hp.1.2 hp.2.1 hp.2.2) lam rho hcompat hS]
  exact Finset.sum_congr rfl fun R hR =>
    (bwdProbIdx_eq_bwdProbReducedIdx lam rho hcompat hp.1.1.ne' hp.2.1.ne'
      (card_or_of_valid (mem_bwdIdxSet_iff.mp hR) hS)).symm

/-- **Corollary 4.7(3) (index-level, forward on `[0, 1)²`)**:
`fwdProbReducedIdx lam rho hcompat R S q t ∈ [0, 1]` unconditionally for `q, t ∈ [0, 1)`. -/
theorem fwdProbReducedIdx_mem_Icc (hcompat : IsCompatiblePair lam rho) {q t : ℝ}
    (hq : q ∈ Ico (0 : ℝ) 1) (ht : t ∈ Ico (0 : ℝ) 1) {k : ℕ}
    {R : Finset (Fin (remCount lam rho))} {S : Finset (Fin (remCount lam rho + 1))}
    (hR : R.card = k ∨ (k ≠ 0 ∧ R.card = k - 1)) (hS : S.card = k) :
    fwdProbReducedIdx lam rho hcompat R S q t ∈ Icc (0 : ℝ) 1 :=
  ⟨fwdProbReducedIdx_nonneg_of_Ico lam rho hcompat R S hq ht,
    fwdProbReducedIdx_le_one_of_sum_eq_one lam rho hcompat hq ht hS
      (sum_fwdProbReducedIdx_eq_one lam rho hcompat hq ht hR)⟩

/-- **Corollary 4.7(3) (index-level, backward on `[0, 1)²`)**:
`bwdProbReducedIdx lam rho hcompat R S q t ∈ [0, 1]` unconditionally for `q, t ∈ [0, 1)`. -/
theorem bwdProbReducedIdx_mem_Icc (hcompat : IsCompatiblePair lam rho) {q t : ℝ}
    (hq : q ∈ Ico (0 : ℝ) 1) (ht : t ∈ Ico (0 : ℝ) 1) {k : ℕ}
    {R : Finset (Fin (remCount lam rho))} {S : Finset (Fin (remCount lam rho + 1))}
    (hR : R.card = k ∨ (k ≠ 0 ∧ R.card = k - 1)) (hS : S.card = k) :
    bwdProbReducedIdx lam rho hcompat R S q t ∈ Icc (0 : ℝ) 1 :=
  ⟨bwdProbReducedIdx_nonneg_of_Ico lam rho hcompat R S hq ht,
    bwdProbReducedIdx_le_one_of_sum_eq_one lam rho hcompat hq ht hR
      (sum_bwdProbReducedIdx_eq_one lam rho hcompat hq ht hS)⟩

/-- **Corollary 4.7(3) (partition-level, forward)**: `fwdProb q t lam rho mu nu ∈ [0, 1]`
unconditionally for `(q, t) ∈ (0, 1)²` or `(q, t) ∈ (1, ∞)²`. -/
theorem fwdProb_mem_Icc {q t : ℝ}
    (hqt : (q ∈ Ioo (0 : ℝ) 1 ∧ t ∈ Ioo (0 : ℝ) 1) ∨ (q ∈ Ioi (1 : ℝ) ∧ t ∈ Ioi (1 : ℝ)))
    {k : ℕ} {mu nu : YoungDiagram}
    (hmu : mu ∈ DSetUnion lam rho k) (hnu : nu ∈ USet lam rho k) :
    fwdProb q t lam rho mu nu ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨hcompat, R, S, hR, hS, rfl, rfl⟩ := exists_idx_of_mem lam rho hmu hnu
  rw [fwdProb_muOfIdx_nuOfIdx]
  exact fwdProbIdx_mem_Icc lam rho hcompat hqt hR hS

/-- **Corollary 4.7(3) (partition-level, backward)**: `bwdProb q t lam rho mu nu ∈ [0, 1]`
unconditionally for `(q, t) ∈ (0, 1)²` or `(q, t) ∈ (1, ∞)²`. -/
theorem bwdProb_mem_Icc {q t : ℝ}
    (hqt : (q ∈ Ioo (0 : ℝ) 1 ∧ t ∈ Ioo (0 : ℝ) 1) ∨ (q ∈ Ioi (1 : ℝ) ∧ t ∈ Ioi (1 : ℝ)))
    {k : ℕ} {mu nu : YoungDiagram}
    (hmu : mu ∈ DSetUnion lam rho k) (hnu : nu ∈ USet lam rho k) :
    bwdProb q t lam rho mu nu ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨hcompat, R, S, hR, hS, rfl, rfl⟩ := exists_idx_of_mem lam rho hmu hnu
  rw [bwdProb_muOfIdx_nuOfIdx]
  exact bwdProbIdx_mem_Icc lam rho hcompat hqt hR hS
end UnconditionalLocalBounds

end Papers.arxiv_2403_16243
