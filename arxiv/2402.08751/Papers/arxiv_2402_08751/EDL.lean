module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kordag Mehmet Kilic, Jin Sima, Jehoshua
   Bruck, "Nearest Neighbor Representations of Neural Circuits", arXiv:2402.08751,
   https://arxiv.org/abs/2402.08751. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_08751.Basic
import Papers.arxiv_2402_08751.SymELT
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Section 4 (Part 3): Exact Decision Lists — Theorem 6 (`th:edl`) and Corollary 6.1 (`cor:edl`)

This module formalizes:
- `theorem_edl` (Theorem 6 / `th:edl`): Exact Decision Lists under regularity conditions admit
  NN representations of size `≤ (m + 1) 2^m` and resolution `O(log m + RES(diag(W Wᵀ)))`.
- `corollary_omb_eq` and `corollary_omb_eq_of_le_pow` (Corollary 6.1 / `cor:edl`):
  `OMB_m ∘ EQ_{2n}` admits an NN representation of size `≤ (m + 1) 2^m` and resolution
  `O(log m + n)` unconditionally, and `O(n)` whenever `m ≤ 2^n`.
-/

public section

namespace Papers.arxiv_2402_08751

open Cslib Finset

private def edlSignInt (b : Bool) : ℤ := if b then 1 else -1

/-- Core EDL anchor construction shared by Theorem 6 and Corollary 6.1. -/
private lemma edl_construct {m n : ℕ} (hm : 0 < m) (L : ExactDecisionList m n)
    (hreg : RegularityConditions L.weights L.biases)
    (S : ℤ) (hS_pos : 0 < S) (hnorm : ∀ i : Fin m, ∑ r : Fin n, (L.weights i r) ^ 2 = S) :
    ∃ (xStar : BitString n), (∀ i : Fin m, dotBit (L.weights i) xStar = L.biases i) ∧
    ∃ r : RationalNNRep L.eval,
      r.size ≤ (m + 1) * 2 ^ m ∧
      ∀ a ∈ r.pos ∪ r.neg, ∃ (k : Fin (m + 1)) (σ : BitString m),
        a = fun j => bitVal (R := ℚ) (xStar j) +
          ∑ i : Fin m, (edlSignInt (σ i) : ℚ) *
            (if i.val = k.val then
              ((k.val + 1 : ℕ) : ℚ) / (((m + 1 : ℕ) : ℚ) * (S : ℚ))
            else 1 / (S : ℚ)) * (L.weights i j : ℚ) := by
  classical
  obtain ⟨xStar, hxStar⟩ := hreg.feasible
  have hSq_pos : (0 : ℚ) < (S : ℚ) := by exact_mod_cast hS_pos
  have hSq_ne : (S : ℚ) ≠ 0 := ne_of_gt hSq_pos
  have hm1_pos : (0 : ℚ) < ((m + 1 : ℕ) : ℚ) := by exact_mod_cast Nat.succ_pos m
  have hm1_ne : ((m + 1 : ℕ) : ℚ) ≠ 0 := ne_of_gt hm1_pos
  let d : ℚ := 1 / (S : ℚ)
  let c : Fin (m + 1) → ℚ := fun k => ((k.val + 1 : ℕ) : ℚ) / (((m + 1 : ℕ) : ℚ) * (S : ℚ))
  let coef : Fin (m + 1) → Fin m → ℚ := fun k i => if i.val = k.val then c k else d
  let ι := Fin (m + 1) × BitString m
  let anchor : ι → Fin n → ℚ := fun p r =>
    bitVal (R := ℚ) (xStar r) +
      ∑ i : Fin m, (edlSignInt (p.2 i) : ℚ) * coef p.1 i * (L.weights i r : ℚ)
  let label : ι → Bool := fun p =>
    if h : p.1.val < m then L.labels ⟨p.1.val, h⟩ else L.defaultLabel
  have hc_pos : ∀ k : Fin (m + 1), 0 < c k := fun k => by dsimp only [c]; positivity
  have hd_pos : 0 < d := by dsimp only [d]; positivity
  have hcoef_pos : ∀ k i, 0 < coef k i := fun k i => by
    dsimp only [coef]; split_ifs <;> [exact hc_pos k; exact hd_pos]
  have hc_lt_d : ∀ k : Fin (m + 1), k.val < m → c k < d := by
    intro k hk
    dsimp only [c, d]
    rw [div_lt_div_iff₀ (mul_pos hm1_pos hSq_pos) hSq_pos]
    have hlt : ((k.val + 1 : ℕ) : ℚ) < ((m + 1 : ℕ) : ℚ) := by
      exact_mod_cast (show k.val + 1 < m + 1 by omega)
    nlinarith
  have hdisj : ∀ p q : ι, label p = true → label q = false → anchor p ≠ anchor q := by
    intro p q hp hq hEq
    have hk_ne : p.1 ≠ q.1 := by
      intro h
      have hlab : label p = label q := by simp [label, h]
      rw [hp, hq] at hlab; exact Bool.noConfusion hlab
    have hval_ne : p.1.val ≠ q.1.val := fun h => hk_ne (Fin.ext h)
    have hdot_anc : ∀ (u : ι) (i : Fin m),
        ∑ r : Fin n, (L.weights i r : ℚ) * (anchor u r - bitVal (R := ℚ) (xStar r)) =
          (edlSignInt (u.2 i) : ℚ) * coef u.1 i * (S : ℚ) := by
      intro u i
      simp only [anchor, add_sub_cancel_left, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hterm : ∀ j : Fin m,
          (∑ r : Fin n, (L.weights i r : ℚ) *
            ((edlSignInt (u.2 j) : ℚ) * coef u.1 j * (L.weights j r : ℚ))) =
            if j = i then (edlSignInt (u.2 i) : ℚ) * coef u.1 i * (S : ℚ) else 0 := by
        intro j
        calc
          _ = (edlSignInt (u.2 j) : ℚ) * coef u.1 j *
              ∑ r : Fin n, (L.weights i r : ℚ) * (L.weights j r : ℚ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
          _ = if j = i then (edlSignInt (u.2 i) : ℚ) * coef u.1 i * (S : ℚ) else 0 := by
            by_cases hji : j = i
            · subst hji; simp only [↓reduceIte, ← hnorm j]; push_cast
              congr 1; refine Finset.sum_congr rfl fun r _ => by ring
            · simp only [hji, ↓reduceIte]
              have : (∑ r : Fin n, (L.weights i r : ℚ) * (L.weights j r : ℚ)) = 0 := by
                exact_mod_cast hreg.orthogonal i j (Ne.symm hji)
              rw [this, mul_zero]
      rw [Finset.sum_congr rfl (fun j _ => hterm j), Finset.sum_ite_eq']
      simp
    rcases lt_or_gt_of_ne hval_ne with hlt | hgt
    · let i : Fin m := ⟨p.1.val, by omega⟩
      have h1 := hdot_anc p i
      have h2 := hdot_anc q i
      rw [hEq] at h1
      have heq_s : (edlSignInt (p.2 i) : ℚ) * coef p.1 i * (S : ℚ) =
          (edlSignInt (q.2 i) : ℚ) * coef q.1 i * (S : ℚ) := h1.symm.trans h2
      have hcoef_p : coef p.1 i = c p.1 := by simp [coef, i]
      have hcoef_q : coef q.1 i = d := by simp [coef, i, hval_ne]
      rw [hcoef_p, hcoef_q] at heq_s
      have habs := congrArg abs heq_s
      have hsp : |(edlSignInt (p.2 i) : ℚ)| = 1 := by cases p.2 i <;> simp [edlSignInt]
      have hsq : |(edlSignInt (q.2 i) : ℚ)| = 1 := by cases q.2 i <;> simp [edlSignInt]
      simp only [abs_mul, hsp, hsq, one_mul, abs_of_pos (hc_pos p.1), abs_of_pos hd_pos,
        abs_of_pos hSq_pos] at habs
      have := hc_lt_d p.1 (by omega)
      nlinarith
    · let i : Fin m := ⟨q.1.val, by omega⟩
      have h1 := hdot_anc p i
      have h2 := hdot_anc q i
      rw [hEq] at h1
      have heq_s : (edlSignInt (p.2 i) : ℚ) * coef p.1 i * (S : ℚ) =
          (edlSignInt (q.2 i) : ℚ) * coef q.1 i * (S : ℚ) := h1.symm.trans h2
      have hcoef_p : coef p.1 i = d := by simp [coef, i, Ne.symm hval_ne]
      have hcoef_q : coef q.1 i = c q.1 := by simp [coef, i]
      rw [hcoef_p, hcoef_q] at heq_s
      have habs := congrArg abs heq_s
      have hsp : |(edlSignInt (p.2 i) : ℚ)| = 1 := by cases p.2 i <;> simp [edlSignInt]
      have hsq : |(edlSignInt (q.2 i) : ℚ)| = 1 := by cases q.2 i <;> simp [edlSignInt]
      simp only [abs_mul, hsp, hsq, one_mul, abs_of_pos (hc_pos q.1), abs_of_pos hd_pos,
        abs_of_pos hSq_pos] at habs
      have := hc_lt_d q.1 (by omega)
      nlinarith
  have hdist : ∀ (x : BitString n) (p : ι),
      sqDist (fun r => bitVal (R := ℚ) (x r)) (anchor p) -
        sqDist (fun r => bitVal (R := ℚ) (x r)) (fun r => bitVal (R := ℚ) (xStar r)) =
        ∑ i : Fin m,
          (-2 * (edlSignInt (p.2 i) : ℚ) * coef p.1 i *
            ((dotBit (L.weights i) x - L.biases i : ℤ) : ℚ) +
            (coef p.1 i) ^ 2 * (S : ℚ)) := by
    intro x p
    let δ : Fin n → ℚ := fun r =>
      ∑ i : Fin m, (edlSignInt (p.2 i) : ℚ) * coef p.1 i * (L.weights i r : ℚ)
    have hsq_exp : sqDist (fun r => bitVal (R := ℚ) (x r)) (anchor p) -
        sqDist (fun r => bitVal (R := ℚ) (x r)) (fun r => bitVal (R := ℚ) (xStar r)) =
        -2 * (∑ r : Fin n, (bitVal (R := ℚ) (x r) - bitVal (R := ℚ) (xStar r)) * δ r) +
          ∑ r : Fin n, (δ r) ^ 2 := by
      simp only [sqDist_eq]
      rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => by simp only [anchor, δ]; ring
    have hlin : (∑ r : Fin n, (bitVal (R := ℚ) (x r) - bitVal (R := ℚ) (xStar r)) * δ r) =
        ∑ i : Fin m, (edlSignInt (p.2 i) : ℚ) * coef p.1 i *
          ((dotBit (L.weights i) x - L.biases i : ℤ) : ℚ) := by
      simp only [δ, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hdot : (∑ r : Fin n, (L.weights i r : ℚ) *
          (bitVal (R := ℚ) (x r) - bitVal (R := ℚ) (xStar r))) =
          ((dotBit (L.weights i) x - L.biases i : ℤ) : ℚ) := by
        rw [← hxStar i]; simp only [dotBit_eq]; push_cast
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun r _ => by
          cases x r <;> cases xStar r <;> simp [bitVal_eq]
      rw [← hdot, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => by ring
    have hquad : (∑ r : Fin n, (δ r) ^ 2) = ∑ i : Fin m, (coef p.1 i) ^ 2 * (S : ℚ) := by
      have h1 : ∀ r : Fin n, (δ r) ^ 2 =
          ∑ i : Fin m, ∑ j : Fin m,
            ((edlSignInt (p.2 i) : ℚ) * coef p.1 i) * ((edlSignInt (p.2 j) : ℚ) * coef p.1 j) *
              ((L.weights i r : ℚ) * (L.weights j r : ℚ)) := by
        intro r; simp only [δ, sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      have hinner : ∀ j : Fin m,
          (∑ r : Fin n, ((edlSignInt (p.2 i) : ℚ) * coef p.1 i) *
            ((edlSignInt (p.2 j) : ℚ) * coef p.1 j) *
            ((L.weights i r : ℚ) * (L.weights j r : ℚ))) =
            if j = i then (coef p.1 i) ^ 2 * (S : ℚ) else 0 := by
        intro j
        rw [← Finset.mul_sum]
        by_cases hji : j = i
        · subst hji; simp only [↓reduceIte, ← hnorm j]
          have hs : ((edlSignInt (p.2 j) : ℚ)) ^ 2 = 1 := by
            cases p.2 j <;> norm_num [edlSignInt]
          have hsum_sq : (∑ r : Fin n, (L.weights j r : ℚ) * (L.weights j r : ℚ)) =
              ((∑ r : Fin n, (L.weights j r) ^ 2 : ℤ) : ℚ) := by
            push_cast; refine Finset.sum_congr rfl fun r _ => by ring
          rw [hsum_sq]
          calc
            _ = (edlSignInt (p.2 j) : ℚ) ^ 2 * (coef p.1 j) ^ 2 *
                ((∑ r : Fin n, (L.weights j r) ^ 2 : ℤ) : ℚ) := by ring
            _ = (coef p.1 j) ^ 2 * ((∑ r : Fin n, (L.weights j r) ^ 2 : ℤ) : ℚ) := by
              rw [hs, one_mul]
        · simp only [hji, ↓reduceIte]
          have h0 : (∑ r : Fin n, (L.weights i r : ℚ) * (L.weights j r : ℚ)) = 0 := by
            exact_mod_cast hreg.orthogonal i j (Ne.symm hji)
          rw [h0, mul_zero]
      rw [Finset.sum_congr rfl (fun j _ => hinner j), Finset.sum_ite_eq']
      simp
    rw [hsq_exp, hlin, hquad, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hsep : ∀ x : BitString n, ∃ p : ι, label p = L.eval x ∧
      ∀ q : ι, label q ≠ L.eval x →
        sqDist (fun r => bitVal (R := ℚ) (x r)) (anchor p) <
          sqDist (fun r => bitVal (R := ℚ) (x r)) (anchor q) := by
    intro x
    let σStar : BitString m := fun i => decide (0 ≤ dotBit (L.weights i) x - L.biases i)
    have hσStar_eq : ∀ i : Fin m,
        (edlSignInt (σStar i) : ℚ) * ((dotBit (L.weights i) x - L.biases i : ℤ) : ℚ) =
          |((dotBit (L.weights i) x - L.biases i : ℤ) : ℚ)| := by
      intro i
      by_cases h0 : 0 ≤ dotBit (L.weights i) x - L.biases i
      · have hq : (0 : ℚ) ≤ ((dotBit (L.weights i) x - L.biases i : ℤ) : ℚ) := by
          exact_mod_cast h0
        simp only [σStar, edlSignInt, h0, decide_true, ↓reduceIte, Int.cast_one, one_mul,
          abs_of_nonneg hq]
      · have hq : ((dotBit (L.weights i) x - L.biases i : ℤ) : ℚ) < 0 := by
          have : dotBit (L.weights i) x - L.biases i < 0 := lt_of_not_ge h0
          exact_mod_cast this
        simp only [σStar, edlSignInt, h0, decide_false, Bool.false_eq_true, ↓reduceIte,
          Int.cast_neg, Int.cast_one, neg_one_mul, abs_of_neg hq]
    have hopt_sign : ∀ (k : Fin (m + 1)) (σ : BitString m),
        sqDist (fun r => bitVal (R := ℚ) (x r)) (anchor (k, σStar)) ≤
          sqDist (fun r => bitVal (R := ℚ) (x r)) (anchor (k, σ)) := by
      intro k σ
      have h1 := hdist x (k, σStar)
      have h2 := hdist x (k, σ)
      have hsum_le : (∑ i : Fin m,
          (-2 * (edlSignInt (σStar i) : ℚ) * coef k i *
            ((dotBit (L.weights i) x - L.biases i : ℤ) : ℚ) +
            (coef k i) ^ 2 * (S : ℚ))) ≤
          ∑ i : Fin m,
          (-2 * (edlSignInt (σ i) : ℚ) * coef k i *
            ((dotBit (L.weights i) x - L.biases i : ℤ) : ℚ) +
            (coef k i) ^ 2 * (S : ℚ)) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [show -2 * (edlSignInt (σStar i) : ℚ) * coef k i *
            ((dotBit (L.weights i) x - L.biases i : ℤ) : ℚ) =
            -2 * coef k i * ((edlSignInt (σStar i) : ℚ) *
              ((dotBit (L.weights i) x - L.biases i : ℤ) : ℚ)) by ring,
          hσStar_eq i]
        have hle : (edlSignInt (σ i) : ℚ) * ((dotBit (L.weights i) x - L.biases i : ℤ) : ℚ) ≤
            |((dotBit (L.weights i) x - L.biases i : ℤ) : ℚ)| := by
          cases σ i
          · simp only [edlSignInt, Bool.false_eq_true, ↓reduceIte, Int.cast_neg, Int.cast_one,
              neg_one_mul]
            exact neg_le_abs _
          · simp only [edlSignInt, ↓reduceIte, Int.cast_one, one_mul]
            exact le_abs_self _
        have hcp := hcoef_pos k i
        nlinarith
      linarith
    have hkey_lt : ∀ (k : Fin (m + 1)), k.val < m →
        -2 * (d - c k) + (d ^ 2 - (c k) ^ 2) * (S : ℚ) < 0 := by
      intro k hk
      let α : ℚ := ((k.val + 1 : ℕ) : ℚ) / ((m + 1 : ℕ) : ℚ)
      have hα_lt : α < 1 := by
        dsimp only [α]
        rw [div_lt_one hm1_pos]
        exact_mod_cast (show k.val + 1 < m + 1 by omega)
      have hc_α : c k = α / (S : ℚ) := by dsimp only [c, α]; field_simp [hm1_ne, hSq_ne]
      have hcalc : -2 * (d - c k) + (d ^ 2 - (c k) ^ 2) * (S : ℚ) = -(1 - α) ^ 2 / (S : ℚ) := by
        rw [hc_α]; dsimp only [d]; field_simp [hSq_ne]; ring
      rw [hcalc]
      have hpos : 0 < (1 - α) ^ 2 := sq_pos_of_pos (by linarith)
      exact div_neg_of_neg_of_pos (by linarith) hSq_pos
    have hscore_diff : ∀ (k₁ k₂ : Fin (m + 1)),
        sqDist (fun r => bitVal (R := ℚ) (x r)) (anchor (k₁, σStar)) -
          sqDist (fun r => bitVal (R := ℚ) (x r)) (anchor (k₂, σStar)) =
        ∑ i : Fin m,
          (-2 * (coef k₁ i - coef k₂ i) * |((dotBit (L.weights i) x - L.biases i : ℤ) : ℚ)| +
            ((coef k₁ i) ^ 2 - (coef k₂ i) ^ 2) * (S : ℚ)) := by
      intro k₁ k₂
      have h1 := hdist x (k₁, σStar)
      have h2 := hdist x (k₂, σStar)
      have hsub : sqDist (fun r => bitVal (R := ℚ) (x r)) (anchor (k₁, σStar)) -
          sqDist (fun r => bitVal (R := ℚ) (x r)) (anchor (k₂, σStar)) =
          (∑ i : Fin m, (-2 * (edlSignInt (σStar i) : ℚ) * coef k₁ i *
            ((dotBit (L.weights i) x - L.biases i : ℤ) : ℚ) + (coef k₁ i) ^ 2 * (S : ℚ))) -
          (∑ i : Fin m, (-2 * (edlSignInt (σStar i) : ℚ) * coef k₂ i *
            ((dotBit (L.weights i) x - L.biases i : ℤ) : ℚ) + (coef k₂ i) ^ 2 * (S : ℚ))) := by
        linarith
      rw [hsub, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hst := hσStar_eq i
      calc
        _ = -2 * (coef k₁ i - coef k₂ i) *
              ((edlSignInt (σStar i) : ℚ) * ((dotBit (L.weights i) x - L.biases i : ℤ) : ℚ)) +
              ((coef k₁ i) ^ 2 - (coef k₂ i) ^ 2) * (S : ℚ) := by ring
        _ = _ := by rw [hst]
    rcases evalDecisionListAux_spec
        (fun i => exactThresholdFn (L.weights i) (L.biases i) x) L.labels L.defaultLabel with
      ⟨k, hprev, hk, heval⟩ | ⟨hall, heval⟩
    · let kStar : Fin (m + 1) := ⟨k.val, by omega⟩
      refine ⟨(kStar, σStar), ?_, fun q hq => ?_⟩
      · change (if h : k.val < m then L.labels ⟨k.val, h⟩ else L.defaultLabel) = _
        simp only [k.isLt, ↓reduceDIte]; exact heval.symm
      · have hne : q.1.val ≠ k.val := by
          intro hEq; apply hq
          have hqk : q.1 = kStar := Fin.ext hEq
          dsimp only [label]
          rw [hqk]
          change (if h : k.val < m then L.labels ⟨k.val, h⟩ else L.defaultLabel) = _
          simp only [k.isLt, ↓reduceDIte]; exact heval.symm
        have hDk0 : dotBit (L.weights k) x - L.biases k = 0 := by
          have : dotBit (L.weights k) x = L.biases k := by simpa [exactThresholdFn_eq] using hk
          omega
        refine lt_of_lt_of_le ?_ (hopt_sign q.1 q.2)
        have hsd := hscore_diff kStar q.1
        suffices hneg : ∑ i : Fin m,
            (-2 * (coef kStar i - coef q.1 i) *
              |((dotBit (L.weights i) x - L.biases i : ℤ) : ℚ)| +
              ((coef kStar i) ^ 2 - (coef q.1 i) ^ 2) * (S : ℚ)) < 0 by linarith
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · let iq : Fin m := ⟨q.1.val, by omega⟩
          have hDiq : (1 : ℚ) ≤ |((dotBit (L.weights iq) x - L.biases iq : ℤ) : ℚ)| := by
            have hne0 : dotBit (L.weights iq) x ≠ L.biases iq := by
              have hf := hprev iq (Fin.mk_lt_mk.mpr hlt)
              simpa [exactThresholdFn_eq] using hf
            exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hne0)
          have hpt : ∀ i : Fin m,
              -2 * (coef kStar i - coef q.1 i) *
                |((dotBit (L.weights i) x - L.biases i : ℤ) : ℚ)| +
                ((coef kStar i) ^ 2 - (coef q.1 i) ^ 2) * (S : ℚ) ≤
              if i = iq then -2 * (d - c q.1) + (d ^ 2 - (c q.1) ^ 2) * (S : ℚ) else 0 := by
            intro i
            by_cases hiq : i = iq
            · subst hiq
              have hcp : coef kStar iq = d := by simp [coef, kStar, iq, hne]
              have hcq : coef q.1 iq = c q.1 := by simp [coef, iq]
              simp only [↓reduceIte, hcp, hcq]
              have hdc : 0 < d - c q.1 := sub_pos.mpr (hc_lt_d q.1 (by omega))
              nlinarith
            · simp only [hiq, ↓reduceIte]
              by_cases hik : i = k
              · subst hik
                have hcp : coef kStar i = c kStar := by simp [coef, kStar]
                have hcq : coef q.1 i = d := by simp [coef, Ne.symm hne]
                rw [hcp, hcq, hDk0]; simp only [Int.cast_zero, abs_zero, mul_zero, zero_add]
                have hlt_d := hc_lt_d kStar i.isLt
                have hsq_neg : (c kStar) ^ 2 - d ^ 2 < 0 := by nlinarith [hc_pos kStar]
                exact le_of_lt (mul_neg_of_neg_of_pos hsq_neg hSq_pos)
              · have hi1 : i.val ≠ kStar.val := fun h => hik (Fin.ext h)
                have hi2 : i.val ≠ q.1.val := fun h => hiq (Fin.ext h)
                simp [coef, hi1, hi2]
          calc
            _ ≤ ∑ i : Fin m,
                if i = iq then -2 * (d - c q.1) + (d ^ 2 - (c q.1) ^ 2) * (S : ℚ) else 0 :=
              Finset.sum_le_sum fun i _ => hpt i
            _ = -2 * (d - c q.1) + (d ^ 2 - (c q.1) ^ 2) * (S : ℚ) := by
              rw [Finset.sum_ite_eq']; simp
            _ < 0 := hkey_lt q.1 (by omega)
        · have hpt : ∀ i : Fin m,
              -2 * (coef kStar i - coef q.1 i) *
                |((dotBit (L.weights i) x - L.biases i : ℤ) : ℚ)| +
                ((coef kStar i) ^ 2 - (coef q.1 i) ^ 2) * (S : ℚ) ≤
              if i = k then ((c kStar) ^ 2 - d ^ 2) * (S : ℚ)
              else if i.val = q.1.val then (d ^ 2 - (c q.1) ^ 2) * (S : ℚ) else 0 := by
            intro i
            by_cases hik : i = k
            · subst hik
              have hcp : coef kStar i = c kStar := by simp [coef, kStar]
              have hcq : coef q.1 i = d := by simp [coef, Ne.symm hne]
              simp only [↓reduceIte, hcp, hcq, hDk0, Int.cast_zero, abs_zero, mul_zero, zero_add,
                le_refl]
            · simp only [hik, ↓reduceIte]
              by_cases hiq : i.val = q.1.val
              · have hcp : coef kStar i = d := by
                  simp [coef, kStar, show i.val ≠ k.val from fun h => hik (Fin.ext h)]
                have hcq : coef q.1 i = c q.1 := by simp [coef, hiq]
                simp only [hiq, ↓reduceIte, hcp, hcq]
                have hdc : 0 < d - c q.1 := sub_pos.mpr (hc_lt_d q.1 (by omega))
                nlinarith [abs_nonneg ((dotBit (L.weights i) x - L.biases i : ℤ) : ℚ)]
              · simp only [hiq, ↓reduceIte]
                have hi1 : i.val ≠ kStar.val := fun h => hik (Fin.ext h)
                simp [coef, hi1, hiq]
          have hsum_le := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hpt i
          by_cases hqm : q.1.val < m
          · let iq : Fin m := ⟨q.1.val, hqm⟩
            have hkiq : iq ≠ k := fun h => hne (by simpa [iq] using congrArg Fin.val h)
            have hsum_val : (∑ i : Fin m,
                if i = k then ((c kStar) ^ 2 - d ^ 2) * (S : ℚ)
                else if i.val = q.1.val then (d ^ 2 - (c q.1) ^ 2) * (S : ℚ) else 0) =
                ((c kStar) ^ 2 - (c q.1) ^ 2) * (S : ℚ) := by
              have hsub : (∑ i : Fin m,
                  if i = k then ((c kStar) ^ 2 - d ^ 2) * (S : ℚ)
                  else if i.val = q.1.val then (d ^ 2 - (c q.1) ^ 2) * (S : ℚ) else 0) =
                  ∑ i ∈ ({k, iq} : Finset (Fin m)),
                    if i = k then ((c kStar) ^ 2 - d ^ 2) * (S : ℚ)
                    else if i.val = q.1.val then (d ^ 2 - (c q.1) ^ 2) * (S : ℚ) else 0 := by
                symm
                refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
                have h2 : i.val ≠ q.1.val := fun h => hi.2 (Fin.ext h)
                simp [hi.1, h2]
              rw [hsub, Finset.sum_pair (Ne.symm hkiq)]
              simp only [↓reduceIte, hkiq, iq]
              ring
            rw [hsum_val] at hsum_le
            have hclt : c kStar < c q.1 := by
              dsimp only [c]
              rw [div_lt_div_iff_of_pos_right (mul_pos hm1_pos hSq_pos)]
              exact_mod_cast (show k.val + 1 < q.1.val + 1 by omega)
            have hsq_neg : (c kStar) ^ 2 - (c q.1) ^ 2 < 0 := by
              nlinarith [hc_pos kStar, hc_pos q.1]
            have hneg : ((c kStar) ^ 2 - (c q.1) ^ 2) * (S : ℚ) < 0 :=
              mul_neg_of_neg_of_pos hsq_neg hSq_pos
            linarith
          · have hsum_val : (∑ i : Fin m,
                if i = k then ((c kStar) ^ 2 - d ^ 2) * (S : ℚ)
                else if i.val = q.1.val then (d ^ 2 - (c q.1) ^ 2) * (S : ℚ) else 0) =
                ((c kStar) ^ 2 - d ^ 2) * (S : ℚ) := by
              rw [Finset.sum_eq_single k
                (fun i _ hik => by
                  have h2 : i.val ≠ q.1.val := by omega
                  simp [hik, h2])
                (fun h => absurd (Finset.mem_univ k) h)]
              simp
            rw [hsum_val] at hsum_le
            have hlt_d := hc_lt_d kStar k.isLt
            have hsq_neg : (c kStar) ^ 2 - d ^ 2 < 0 := by nlinarith [hc_pos kStar]
            have hneg : ((c kStar) ^ 2 - d ^ 2) * (S : ℚ) < 0 :=
              mul_neg_of_neg_of_pos hsq_neg hSq_pos
            linarith
    · refine ⟨(Fin.last m, σStar), ?_, fun q hq => ?_⟩
      · change (if h : m < m then L.labels ⟨m, h⟩ else L.defaultLabel) = _
        simp only [Nat.lt_irrefl, ↓reduceDIte]; exact heval.symm
      · have hqm : q.1.val < m := by
          by_contra hge
          apply hq
          have hql : q.1 = Fin.last m := Fin.ext (by simp; omega)
          dsimp only [label]
          rw [hql]
          change (if h : m < m then L.labels ⟨m, h⟩ else L.defaultLabel) = _
          simp only [Nat.lt_irrefl, ↓reduceDIte]; exact heval.symm
        refine lt_of_lt_of_le ?_ (hopt_sign q.1 q.2)
        have hsd := hscore_diff (Fin.last m) q.1
        let iq : Fin m := ⟨q.1.val, hqm⟩
        have hDiq : (1 : ℚ) ≤ |((dotBit (L.weights iq) x - L.biases iq : ℤ) : ℚ)| := by
          have hne0 : dotBit (L.weights iq) x ≠ L.biases iq := by
            have hf := hall iq; simpa [exactThresholdFn_eq] using hf
          exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hne0)
        have hsum_eq : (∑ i : Fin m,
            (-2 * (coef (Fin.last m) i - coef q.1 i) *
              |((dotBit (L.weights i) x - L.biases i : ℤ) : ℚ)| +
              ((coef (Fin.last m) i) ^ 2 - (coef q.1 i) ^ 2) * (S : ℚ))) =
            -2 * (d - c q.1) * |((dotBit (L.weights iq) x - L.biases iq : ℤ) : ℚ)| +
              (d ^ 2 - (c q.1) ^ 2) * (S : ℚ) := by
          rw [Finset.sum_eq_single iq
            (fun i _ hiq => by
              have h1 : i.val ≠ m := by omega
              have h2 : i.val ≠ q.1.val := fun h => hiq (Fin.ext h)
              simp [coef, h1, h2])
            (fun h => absurd (Finset.mem_univ iq) h)]
          have h1 : q.1.val ≠ m := by omega
          simp [coef, h1, iq]
        rw [hsum_eq] at hsd
        have hdc : 0 < d - c q.1 := sub_pos.mpr (hc_lt_d q.1 hqm)
        have hlt0 := hkey_lt q.1 hqm
        nlinarith
  let r := RationalNNRep.ofIndexed anchor label hdisj hsep
  refine ⟨xStar, hxStar, r, ?_, ?_⟩
  · have hsize := RationalNNRep.size_ofIndexed_le anchor label hdisj hsep
    simpa [ι, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using hsize
  · intro a ha
    obtain ⟨⟨k, σ⟩, rfl⟩ := RationalNNRep.mem_pos_union_neg_ofIndexed anchor label hdisj hsep ha
    exact ⟨k, σ, rfl⟩

/-- **Theorem 6 (`th:edl`)**: Any `n`-input Exact Decision List of depth `m` under regularity
conditions admits a rational NN representation of size at most `(m + 1) 2^m` and resolution
`O(log m + RES(diag(W Wᵀ)))`. -/
theorem theorem_edl {m n : ℕ} (L : ExactDecisionList m n)
    (hreg : RegularityConditions L.weights L.biases) :
    ∃ r : RationalNNRep L.eval,
      r.size ≤ (m + 1) * 2 ^ m ∧
      r.resolution ≤ 2 * Nat.clog 2 (m + 2) + vecResolution (diagGram L.weights) + 4 := by
  by_cases hm0 : m = 0
  · subst hm0
    have hconst : ∀ x : BitString n, L.eval x = L.defaultLabel := fun _ => rfl
    refine ⟨(RationalNNRep.const L.defaultLabel).congr (fun x => (hconst x).symm), ?_, ?_⟩
    · simp [RationalNNRep.size_const]
    · simp only [RationalNNRep.resolution_congr]
      exact le_trans (RationalNNRep.resolution_const_le _) (by omega)
  · have hm : 0 < m := Nat.pos_of_ne_zero hm0
    let i0 : Fin m := ⟨0, hm⟩
    let S : ℤ := ∑ r : Fin n, (L.weights i0 r) ^ 2
    have hnorm : ∀ i : Fin m, ∑ r : Fin n, (L.weights i r) ^ 2 = S := fun i => hreg.same_norm i i0
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
    by_cases hS0 : S = 0
    · obtain ⟨xStar, hxStar⟩ := hreg.feasible
      have hW0 : ∀ i : Fin m, ∀ r : Fin n, L.weights i r = 0 := by
        intro i r
        have hsq : (L.weights i r) ^ 2 ≤ S := by
          rw [← hnorm i]
          exact Finset.single_le_sum (fun k _ => sq_nonneg _) (Finset.mem_univ r)
        nlinarith
      have hb0 : ∀ i : Fin m, L.biases i = 0 := by
        intro i; rw [← hxStar i]; simp [dotBit_eq, hW0]
      have hconst : ∀ x : BitString n, L.eval x = L.labels i0 := by
        intro x
        cases m with
        | zero => exact absurd hm (Nat.lt_irrefl 0)
        | succ k =>
          simp only [ExactDecisionList.eval_eq, evalDecisionListAux_succ]
          have h0 : exactThresholdFn (L.weights 0) (L.biases 0) x = true := by
            simp [exactThresholdFn_eq, dotBit_eq, hW0, hb0]
          simp [h0, i0]
      refine ⟨(RationalNNRep.const (L.labels i0)).congr (fun x => (hconst x).symm), ?_, ?_⟩
      · simp only [RationalNNRep.size_congr, RationalNNRep.size_const]
        have : 1 ≤ 2 ^ m := Nat.one_le_two_pow; nlinarith
      · simp only [RationalNNRep.resolution_congr]
        exact le_trans (RationalNNRep.resolution_const_le _) (by omega)
    · have hS_pos : 0 < S := lt_of_le_of_ne hS_nn (Ne.symm hS0)
      have hS_nat_pos : 0 < S.natAbs := by omega
      have hS_eq_nat : (S.natAbs : ℤ) = S := Int.natAbs_of_nonneg (le_of_lt hS_pos)
      obtain ⟨xStar, _, r, hsize, hform⟩ := edl_construct hm L hreg S hS_pos hnorm
      refine ⟨r, hsize, ?_⟩
      have hS_pow : S.natAbs + 1 ≤ 2 ^ vecResolution (diagGram L.weights) := by
        have h := row_sqNorm_add_one_le_two_pow_vecResolution L.weights i0
        have heq : S.natAbs = ∑ j : Fin n, (L.weights i0 j).natAbs ^ 2 := by
          have hcast : ((∑ j : Fin n, (L.weights i0 j).natAbs ^ 2 : ℕ) : ℤ) = S := by
            push_cast; refine Finset.sum_congr rfl fun j _ => sq_abs (L.weights i0 j)
          exact_mod_cast hS_eq_nat.trans hcast.symm
        rw [heq]; exact h
      have hm_pow : m + 2 ≤ 2 ^ Nat.clog 2 (m + 2) := Nat.le_pow_clog (by norm_num : 1 < 2) (m + 2)
      have hbound_entry : ∀ a ∈ r.pos ∪ r.neg, ∀ j : Fin n,
          ratResolution (a j) ≤
            2 * Nat.clog 2 (m + 2) + vecResolution (diagGram L.weights) + 4 := by
        intro a ha j
        obtain ⟨k, σ, rfl⟩ := hform a ha
        let den : ℕ := (m + 1) * S.natAbs
        have hden_pos : 0 < den := Nat.mul_pos (Nat.succ_pos m) hS_nat_pos
        let coefNum : Fin m → ℤ := fun i =>
          if i.val = k.val then ((k.val + 1 : ℕ) : ℤ) else ((m + 1 : ℕ) : ℤ)
        let num : ℤ := ((m + 1 : ℕ) : ℤ) * S * bitVal (xStar j) +
          ∑ i : Fin m, edlSignInt (σ i) * coefNum i * L.weights i j
        have ha_eq : bitVal (R := ℚ) (xStar j) +
            ∑ i : Fin m, (edlSignInt (σ i) : ℚ) *
              (if i.val = k.val then ((k.val + 1 : ℕ) : ℚ) / (((m + 1 : ℕ) : ℚ) * (S : ℚ))
              else 1 / (S : ℚ)) * (L.weights i j : ℚ) = (num : ℚ) / (den : ℚ) := by
          have hS_q : (S.natAbs : ℚ) = (S : ℚ) := by
            calc
              (S.natAbs : ℚ) = ((S.natAbs : ℤ) : ℚ) := by simp
              _ = (S : ℚ) := by rw [hS_eq_nat]
          have hSq_ne : (S : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt hS_pos
          have hm1_ne : ((m + 1 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
          have hden_q : (den : ℚ) = ((m + 1 : ℕ) : ℚ) * (S : ℚ) := by
            simp only [den, Nat.cast_mul, hS_q]
          rw [hden_q, eq_div_iff (mul_ne_zero hm1_ne hSq_ne), add_mul, Finset.sum_mul]
          simp only [num, Int.cast_add, Int.cast_sum, Int.cast_mul, Int.cast_natCast]
          congr 1
          · cases xStar j <;> simp [bitVal_eq]
          · refine Finset.sum_congr rfl fun i _ => ?_
            simp only [coefNum]
            split_ifs <;> push_cast <;> field_simp [hm1_ne, hSq_ne]
        dsimp only
        rw [ha_eq]
        have hW_le : ∀ i : Fin m, |L.weights i j| ≤ S := by
          intro i
          have hsq : (L.weights i j) ^ 2 ≤ S := by
            rw [← hnorm i]
            exact Finset.single_le_sum (fun r _ => sq_nonneg _) (Finset.mem_univ j)
          rcases eq_or_ne (L.weights i j) 0 with h0 | h0
          · simp [h0, le_of_lt hS_pos]
          · have := Int.one_le_abs h0
            have : |L.weights i j| ≤ |L.weights i j| * |L.weights i j| := by nlinarith
            exact le_trans (by simpa [sq_abs, sq] using this) hsq
        have hsum_le : |∑ i : Fin m, edlSignInt (σ i) * coefNum i * L.weights i j| ≤
            (m : ℤ) * ((m + 1 : ℕ) : ℤ) * S := by
          calc
            _ ≤ ∑ i : Fin m, |edlSignInt (σ i) * coefNum i * L.weights i j| :=
              Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _i : Fin m, ((m + 1 : ℕ) : ℤ) * S := by
              refine Finset.sum_le_sum fun i _ => ?_
              rw [abs_mul, abs_mul]
              have hs : |edlSignInt (σ i)| = 1 := by cases σ i <;> simp [edlSignInt]
              have hc : |coefNum i| ≤ ((m + 1 : ℕ) : ℤ) := by
                dsimp only [coefNum]
                split_ifs
                · rw [abs_of_nonneg (Nat.cast_nonneg _)]
                  exact_mod_cast (show k.val + 1 ≤ m + 1 by omega)
                · rw [abs_of_nonneg (Nat.cast_nonneg _)]
              rw [hs, one_mul]
              exact mul_le_mul hc (hW_le i) (abs_nonneg _) (Nat.cast_nonneg _)
            _ = (m : ℤ) * (((m + 1 : ℕ) : ℤ) * S) := by simp
            _ = (m : ℤ) * ((m + 1 : ℕ) : ℤ) * S := by ring
        have h1 : |((m + 1 : ℕ) : ℤ) * S * bitVal (xStar j)| ≤ ((m + 1 : ℕ) : ℤ) * S := by
          cases xStar j
          · simp only [bitVal_eq, Bool.false_eq_true, ↓reduceIte, mul_zero, abs_zero]
            exact mul_nonneg (Nat.cast_nonneg _) (le_of_lt hS_pos)
          · simp only [bitVal_eq, ↓reduceIte, mul_one, abs_mul,
              abs_of_nonneg (Nat.cast_nonneg (α := ℤ) (m + 1)), abs_of_pos hS_pos, le_refl]
        have habs : |num| ≤ ((m + 1 : ℕ) : ℤ) * ((m + 1 : ℕ) : ℤ) * S := by
          have htri := abs_add_le (((m + 1 : ℕ) : ℤ) * S * bitVal (xStar j))
            (∑ i : Fin m, edlSignInt (σ i) * coefNum i * L.weights i j)
          dsimp only [num]; push_cast at htri h1 hsum_le ⊢; linarith
        have hnum_nat : num.natAbs ≤ (m + 1) * (m + 1) * S.natAbs := by
          have hcast : (num.natAbs : ℤ) ≤ (((m + 1) * (m + 1) * S.natAbs : ℕ) : ℤ) := by
            zify; rw [abs_of_pos hS_pos]; exact habs
          exact_mod_cast hcast
        apply ratResolution_div_le num den hden_pos
        · calc
            num.natAbs + 1 ≤ (m + 1) * (m + 1) * S.natAbs + 1 := by omega
            _ ≤ (m + 2) * (m + 2) * (S.natAbs + 1) := by nlinarith
            _ ≤ 2 ^ Nat.clog 2 (m + 2) * 2 ^ Nat.clog 2 (m + 2) *
                2 ^ vecResolution (diagGram L.weights) :=
              Nat.mul_le_mul (Nat.mul_le_mul hm_pow hm_pow) hS_pow
            _ = 2 ^ (2 * Nat.clog 2 (m + 2) + vecResolution (diagGram L.weights)) := by
              rw [← pow_add, ← pow_add]; ring_nf
            _ ≤ 2 ^ (2 * Nat.clog 2 (m + 2) + vecResolution (diagGram L.weights) + 4) :=
              Nat.pow_le_pow_right (by norm_num) (by omega)
        · calc
            den + 1 = (m + 1) * S.natAbs + 1 := rfl
            _ ≤ (m + 2) * (S.natAbs + 1) := by nlinarith
            _ ≤ 2 ^ Nat.clog 2 (m + 2) * 2 ^ vecResolution (diagGram L.weights) :=
              Nat.mul_le_mul hm_pow hS_pow
            _ = 2 ^ (Nat.clog 2 (m + 2) + vecResolution (diagGram L.weights)) := by rw [← pow_add]
            _ ≤ 2 ^ (2 * Nat.clog 2 (m + 2) + vecResolution (diagGram L.weights) + 4) :=
              Nat.pow_le_pow_right (by norm_num) (by omega)
      exact RationalNNRep.resolution_le r
        (fun p hp j => hbound_entry p (Finset.mem_union_left _ hp) j)
        (fun q hq j => hbound_entry q (Finset.mem_union_right _ hq) j)

/-- **Corollary 6.1 (`cor:edl`, unconditional form)**: `OMB_m ∘ EQ_{2n}` admits a rational NN
representation of size at most `(m + 1) 2^m` and resolution `≤ ⌈log₂(m + 2)⌉ + 2n + 4`
(`O(log m + n)`). -/
theorem corollary_omb_eq (m n : ℕ) :
    ∃ r : RationalNNRep (composeDisjoint (ombFn m) (fun _ => eqFn n)),
      r.size ≤ (m + 1) * 2 ^ m ∧ r.resolution ≤ Nat.clog 2 (m + 2) + 2 * n + 4 := by
  by_cases hm0 : m = 0
  · subst hm0
    have hconst : ∀ x : BitString (0 * (2 * n)),
        composeDisjoint (ombFn 0) (fun _ => eqFn n) x = false := fun _ => rfl
    refine ⟨(RationalNNRep.const false).congr (fun x => (hconst x).symm), ?_, ?_⟩
    · simp [RationalNNRep.size_const]
    · simp only [RationalNNRep.resolution_congr]
      exact le_trans (RationalNNRep.resolution_const_le _) (by omega)
  · have hm : 0 < m := Nat.pos_of_ne_zero hm0
    by_cases hn0 : n = 0
    · subst hn0
      have hconst : ∀ x : BitString (m * (2 * 0)),
          composeDisjoint (ombFn m) (fun _ => eqFn 0) x = ombFn m (fun _ => true) := by
        intro x; simp only [composeDisjoint_eq]
        exact congrArg (ombFn m) (funext fun i => by simp [eqFn_eq])
      refine ⟨(RationalNNRep.const (ombFn m (fun _ => true))).congr
        (fun x => (hconst x).symm), ?_, ?_⟩
      · simp only [RationalNNRep.size_congr, RationalNNRep.size_const]
        have : 1 ≤ 2 ^ m := Nat.one_le_two_pow; nlinarith
      · simp only [RationalNNRep.resolution_congr]
        exact le_trans (RationalNNRep.resolution_const_le _) (by omega)
    · have hn : 0 < n := Nat.pos_of_ne_zero hn0
      let L : ExactDecisionList m (m * (2 * n)) :=
        { weights := disjointBinaryMatrix m n
          biases := fun _ => 0
          labels := fun i => decide (i.val % 2 = 0)
          defaultLabel := false }
      have hcongr : ∀ x : BitString (m * (2 * n)),
          L.eval x = composeDisjoint (ombFn m) (fun _ => eqFn n) x := by
        intro x
        simp only [ExactDecisionList.eval_eq, composeDisjoint_eq, ombFn_eq]
        congr 1; funext i
        dsimp only [L]
        rw [eqFn_eq_exactThreshold, exactThresholdFn_eq, exactThresholdFn_eq,
          dotBit_disjointBinaryMatrix]
      let S : ℤ := ∑ k : Fin (2 * n), (binaryWeight n k) ^ 2
      have hS_pos : 0 < S := by
        have h0 : (0 : ℤ) < (binaryWeight n ⟨0, by omega⟩) ^ 2 := by simp [binaryWeight_eq, hn]
        have hle := Finset.single_le_sum (fun k _ => sq_nonneg (binaryWeight n k))
          (Finset.mem_univ (⟨0, by omega⟩ : Fin (2 * n)))
        linarith
      have hS_nat_pos : 0 < S.natAbs := by omega
      have hS_eq_nat : (S.natAbs : ℤ) = S := Int.natAbs_of_nonneg (le_of_lt hS_pos)
      have hS_nat_le : S.natAbs ≤ 2 ^ (2 * n) := by
        have : (S.natAbs : ℤ) ≤ (2 : ℤ) ^ (2 * n) := by
          rw [hS_eq_nat]
          exact le_trans (sqNorm_binaryWeight_le n) (by rw [pow_mul]; norm_num)
        exact_mod_cast this
      obtain ⟨xStar, _, r, hsize, hform⟩ :=
        edl_construct hm L (regularity_disjointBinaryMatrix m n) S hS_pos
          (sqNorm_disjointBinaryMatrix m n)
      refine ⟨r.congr hcongr, by rw [RationalNNRep.size_congr]; exact hsize, ?_⟩
      rw [RationalNNRep.resolution_congr]
      have hm_pow : m + 2 ≤ 2 ^ Nat.clog 2 (m + 2) := Nat.le_pow_clog (by norm_num : 1 < 2) (m + 2)
      have hbound_entry : ∀ a ∈ r.pos ∪ r.neg, ∀ j : Fin (m * (2 * n)),
          ratResolution (a j) ≤ Nat.clog 2 (m + 2) + 2 * n + 4 := by
        intro a ha j
        obtain ⟨k, σ, rfl⟩ := hform a ha
        let q_idx : ℕ := j.val / (2 * n)
        have hq_lt : q_idx < m := Nat.div_lt_of_lt_mul (lt_of_lt_of_eq j.isLt (mul_comm _ _))
        let i₀ : Fin m := ⟨q_idx, hq_lt⟩
        have hW_zero : ∀ i : Fin m, i ≠ i₀ → disjointBinaryMatrix m n i j = 0 := by
          intro i hi
          simp only [disjointBinaryMatrix_eq]
          have hnot : ¬ (i.val * (2 * n) ≤ j.val ∧ j.val < (i.val + 1) * (2 * n)) := by
            intro h
            have hdiv : j.val / (2 * n) = i.val := by
              have h2n : 0 < 2 * n := by omega
              apply le_antisymm
              · exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul h2n).mpr h.2)
              · exact (Nat.le_div_iff_mul_le h2n).mpr h.1
            exact hi (Fin.ext hdiv.symm)
          simp [hnot]
        let den : ℕ := (m + 1) * S.natAbs
        have hden_pos : 0 < den := Nat.mul_pos (Nat.succ_pos m) hS_nat_pos
        let coefNum : ℤ := if i₀.val = k.val then ((k.val + 1 : ℕ) : ℤ) else ((m + 1 : ℕ) : ℤ)
        let num : ℤ := ((m + 1 : ℕ) : ℤ) * S * bitVal (xStar j) +
          edlSignInt (σ i₀) * coefNum * disjointBinaryMatrix m n i₀ j
        have ha_eq : bitVal (R := ℚ) (xStar j) +
            ∑ i : Fin m, (edlSignInt (σ i) : ℚ) *
              (if i.val = k.val then ((k.val + 1 : ℕ) : ℚ) / (((m + 1 : ℕ) : ℚ) * (S : ℚ))
              else 1 / (S : ℚ)) * (L.weights i j : ℚ) = (num : ℚ) / (den : ℚ) := by
          have hsum_single : (∑ i : Fin m, (edlSignInt (σ i) : ℚ) *
              (if i.val = k.val then ((k.val + 1 : ℕ) : ℚ) / (((m + 1 : ℕ) : ℚ) * (S : ℚ))
              else 1 / (S : ℚ)) * (L.weights i j : ℚ)) =
              (edlSignInt (σ i₀) : ℚ) *
                (if i₀.val = k.val then ((k.val + 1 : ℕ) : ℚ) / (((m + 1 : ℕ) : ℚ) * (S : ℚ))
                else 1 / (S : ℚ)) * (disjointBinaryMatrix m n i₀ j : ℚ) :=
            Finset.sum_eq_single i₀ (fun i _ hi => by simp [L, hW_zero i hi])
              (fun h => absurd (Finset.mem_univ i₀) h)
          rw [hsum_single]
          have hS_q : (S.natAbs : ℚ) = (S : ℚ) := by
            calc
              (S.natAbs : ℚ) = ((S.natAbs : ℤ) : ℚ) := by simp
              _ = (S : ℚ) := by rw [hS_eq_nat]
          have hSq_ne : (S : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt hS_pos
          have hm1_ne : ((m + 1 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
          have hden_q : (den : ℚ) = ((m + 1 : ℕ) : ℚ) * (S : ℚ) := by
            simp only [den, Nat.cast_mul, hS_q]
          rw [hden_q, eq_div_iff (mul_ne_zero hm1_ne hSq_ne)]
          simp only [num, coefNum]
          by_cases hik : i₀.val = k.val <;> cases xStar j <;>
            simp only [hik, ↓reduceIte, bitVal_eq, Bool.false_eq_true, mul_zero, mul_one,
              zero_add] <;>
            push_cast <;> field_simp [hm1_ne, hSq_ne]
        dsimp only
        rw [ha_eq]
        have hW_le : |disjointBinaryMatrix m n i₀ j| ≤ S := by
          have hsq : (disjointBinaryMatrix m n i₀ j) ^ 2 ≤ S := by
            rw [show S = ∑ r : Fin (m * (2 * n)), (disjointBinaryMatrix m n i₀ r) ^ 2 from
              (sqNorm_disjointBinaryMatrix m n i₀).symm]
            exact Finset.single_le_sum (fun r _ => sq_nonneg _) (Finset.mem_univ j)
          rcases eq_or_ne (disjointBinaryMatrix m n i₀ j) 0 with h0 | h0
          · simp [h0, le_of_lt hS_pos]
          · have := Int.one_le_abs h0
            have : |disjointBinaryMatrix m n i₀ j| ≤
                |disjointBinaryMatrix m n i₀ j| * |disjointBinaryMatrix m n i₀ j| := by nlinarith
            exact le_trans (by simpa [sq_abs, sq] using this) hsq
        have hterm2 : |edlSignInt (σ i₀) * coefNum * disjointBinaryMatrix m n i₀ j| ≤
            ((m + 1 : ℕ) : ℤ) * S := by
          rw [abs_mul, abs_mul]
          have hs : |edlSignInt (σ i₀)| = 1 := by cases σ i₀ <;> simp [edlSignInt]
          have hc : |coefNum| ≤ ((m + 1 : ℕ) : ℤ) := by
            dsimp only [coefNum]; split_ifs
            · rw [abs_of_nonneg (Nat.cast_nonneg _)]
              exact_mod_cast (show k.val + 1 ≤ m + 1 by omega)
            · rw [abs_of_nonneg (Nat.cast_nonneg _)]
          rw [hs, one_mul]
          exact mul_le_mul hc hW_le (abs_nonneg _) (Nat.cast_nonneg _)
        have h1 : |((m + 1 : ℕ) : ℤ) * S * bitVal (xStar j)| ≤ ((m + 1 : ℕ) : ℤ) * S := by
          cases xStar j
          · simp only [bitVal_eq, Bool.false_eq_true, ↓reduceIte, mul_zero, abs_zero]
            exact mul_nonneg (Nat.cast_nonneg _) (le_of_lt hS_pos)
          · simp only [bitVal_eq, ↓reduceIte, mul_one, abs_mul,
              abs_of_nonneg (Nat.cast_nonneg (α := ℤ) (m + 1)), abs_of_pos hS_pos, le_refl]
        have habs : |num| ≤ 2 * ((m + 1 : ℕ) : ℤ) * S := by
          have htri := abs_add_le (((m + 1 : ℕ) : ℤ) * S * bitVal (xStar j))
            (edlSignInt (σ i₀) * coefNum * disjointBinaryMatrix m n i₀ j)
          dsimp only [num]; linarith
        have hnum_nat : num.natAbs ≤ 2 * (m + 1) * S.natAbs := by
          have hcast : (num.natAbs : ℤ) ≤ ((2 * (m + 1) * S.natAbs : ℕ) : ℤ) := by
            zify; rw [abs_of_pos hS_pos]; exact habs
          exact_mod_cast hcast
        apply ratResolution_div_le num den hden_pos
        · calc
            num.natAbs + 1 ≤ 2 * (m + 1) * S.natAbs + 1 := by omega
            _ ≤ 4 * (m + 2) * 2 ^ (2 * n) := by
              have : 1 ≤ 2 ^ (2 * n) := Nat.one_le_two_pow
              nlinarith
            _ ≤ 4 * 2 ^ Nat.clog 2 (m + 2) * 2 ^ (2 * n) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 hm_pow)
            _ = 2 ^ (Nat.clog 2 (m + 2) + 2 * n + 2) := by
              rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add, ← pow_add]; ring_nf
            _ ≤ 2 ^ (Nat.clog 2 (m + 2) + 2 * n + 4) :=
              Nat.pow_le_pow_right (by norm_num) (by omega)
        · calc
            den + 1 = (m + 1) * S.natAbs + 1 := rfl
            _ ≤ 2 * (m + 2) * 2 ^ (2 * n) := by
              have : 1 ≤ 2 ^ (2 * n) := Nat.one_le_two_pow
              nlinarith
            _ ≤ 2 * 2 ^ Nat.clog 2 (m + 2) * 2 ^ (2 * n) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hm_pow)
            _ = 2 ^ (Nat.clog 2 (m + 2) + 2 * n + 1) := by
              rw [← pow_succ', ← pow_add]; ring_nf
            _ ≤ 2 ^ (Nat.clog 2 (m + 2) + 2 * n + 4) :=
              Nat.pow_le_pow_right (by norm_num) (by omega)
      exact RationalNNRep.resolution_le r
        (fun p hp j => hbound_entry p (Finset.mem_union_left _ hp) j)
        (fun q hq j => hbound_entry q (Finset.mem_union_right _ hq) j)

/-- **Corollary 6.1 (`cor:edl`, `O(n)` regime)**: Whenever `m ≤ 2^n`, `OMB_m ∘ EQ_{2n}` admits
a rational NN representation of size at most `(m + 1) 2^m` and resolution `≤ 3n + 6` (`O(n)`). -/
theorem corollary_omb_eq_of_le_pow (m n : ℕ) (hmn : m ≤ 2 ^ n) :
    ∃ r : RationalNNRep (composeDisjoint (ombFn m) (fun _ => eqFn n)),
      r.size ≤ (m + 1) * 2 ^ m ∧ r.resolution ≤ 3 * n + 6 := by
  obtain ⟨r, hsize, hres⟩ := corollary_omb_eq m n
  refine ⟨r, hsize, ?_⟩
  have hclog : Nat.clog 2 (m + 2) ≤ n + 2 := by
    rw [Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)]
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have h4 : 2 ^ (n + 2) = 4 * 2 ^ n := by rw [pow_add]; ring
    omega
  omega

end Papers.arxiv_2402_08751
