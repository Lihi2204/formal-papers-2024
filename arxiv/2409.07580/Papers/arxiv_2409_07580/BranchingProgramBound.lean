module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Surendra Ghentiyala, Venkatesan Guruswami,
   "New constructions of pseudorandom codes", arXiv:2409.07580,
   https://arxiv.org/abs/2409.07580. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_07580.BranchingProgramDP
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Extractor-Based Branching-Program Learning & Next-Bit Lower Bounds (Lemma A.5)

This module formalizes Lemma A.5 (`lem: ts-lem3`, Theorem 5 of Garg–Kothari–Liu–Raz 2021,
`appendix.tex:23-28`) and its next-bit unpredictability companion (`appendix.tex:39`) from
Ghentiyala and Guruswami, *New constructions of pseudorandom codes* (`arXiv:2409.07580`), proved
unconditionally under standard Lean axioms via the truncated-path convex-potential method.

## Main results

* `l2Extractor_bp_learning_and_nextBit_bound`: unified finite learning & next-bit upper bound.
* `l2Extractor_bp_learning_bound` (`lem: ts-lem3`, `appendix.tex:23-28`): learning lower bound.
* `l2Extractor_bp_nextBit_bound` (`appendix.tex:39`): next-bit unpredictability companion.
-/

public section

namespace Papers.arxiv_2409_07580

open scoped BigOperators

/-- Convex potential `Z_k(φ) = ∑_v mass(Q_k v) * (max ⟨normLR (Q_k v), φ⟩ 1)^q`. -/
private noncomputable def potential {A X : Type*} [Fintype A] [Fintype X] {m W : ℕ}
    (bp : LearningBP A m W) (M : A → X → ℝ) (β L1 L2 r' : ℝ)
    (φ : X → ℝ) (q : ℕ) (k : ℕ) (hk : k ≤ m) : ℝ :=
  ∑ v : Fin W, weightMass (bpTruncDist bp M β L1 L2 r' k hk v) *
    (max (avgInner (normLR (bpTruncDist bp M β L1 L2 r' k hk v)) φ) 1) ^ q

/-- **One-step growth bound for `potential` (`Z_{k+1}(φ) ≤ exp(Δ) * Z_k(φ)`)**. -/
private theorem potential_step_le {A X : Type*} [Fintype A] [Fintype X] [Nonempty A] [Nonempty X]
    {m W : ℕ} (bp : LearningBP A m W) (M : A → X → ℝ) {k' ℓ' r' : ℝ}
    (hExt : IsL2Extractor M k' ℓ' r') {β L1 L2 : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hr' : 2 ≤ r')
    (hgap : (2 : ℝ) ^ (2 * L1 - L2) ≤ 1 / 4)
    {φ : X → ℝ} (hφ0 : ∀ x, 0 ≤ φ x) (hφ_l2 : avgL2Norm φ ≤ 8 * (2 : ℝ) ^ L1)
    (hsumL : L1 + L2 + 6 ≤ ℓ') (q : ℕ) (k : ℕ) (hk : k + 1 ≤ m) :
    potential bp M β L1 L2 r' φ q (k + 1) hk ≤
      Real.exp (2 * (2 : ℝ) ^ (2 * L1 - L2) * (q : ℝ) +
        3 * β * (2 : ℝ) ^ (-r') * (q : ℝ) +
        (2 : ℝ) ^ (-k') * Real.exp (β * (q : ℝ))) *
      potential bp M β L1 L2 r' φ q k (Nat.le_of_succ_le hk) := by
  classical
  have hXpos : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos (α := X)
  have hApos : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos (α := A)
  have hM := hExt.1
  have hgap2 : (2 : ℝ) ^ (2 * L1 - L2) ≤ 1 / 2 := hgap.trans (by norm_num)
  have h2r_le : (2 : ℝ) ^ (-r') ≤ 1 / 4 := by
    have h1 : (2 : ℝ) ^ (-r') ≤ (2 : ℝ) ^ (-2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    exact h1.trans (by norm_num)
  have hβ2r : β * (2 : ℝ) ^ (-r') ≤ 1 / 4 := by
    calc β * (2 : ℝ) ^ (-r') ≤ 1 * (1 / 4) :=
          mul_le_mul hβ1 h2r_le (by positivity) zero_le_one
      _ = 1 / 4 := one_mul _
  have hden_pos_all : 0 < 1 - β * (2 : ℝ) ^ (-r') := by linarith
  let Qk : Fin W → X → ℝ := bpTruncDist bp M β L1 L2 r' k (Nat.le_of_succ_le hk)
  let q' : Fin W → X → ℝ := fun v => trimState L1 L2 (Qk v)
  have hQk_nn : ∀ v x, 0 ≤ Qk v x := fun v x =>
    (bpTruncDist_nonneg_le_full bp M hM hβ0 hβ1 L1 L2 r' k (Nat.le_of_succ_le hk) v x).1
  have hq'_nn : ∀ v x, 0 ≤ q' v x := fun v x => (trimState_bounds (hQk_nn v) hgap2).1 x
  -- Step 1: By weighted Jensen on each `w : Fin W`, split incoming edges `(v, a, b)`.
  let edgeMass : Fin W → A → Bool → ℝ := fun v a b =>
    if ¬ IsBadQuery M r' (q' v) a then
      ∑ x : X, q' v x * ((1 / (Fintype.card A : ℝ)) * noisyBitProb M β a x b)
    else 0
  let edgeVal : Fin W → A → Bool → ℝ := fun v a b =>
    if edgeMass v a b = 0 then 0 else
      (∑ x : X, q' v x * ((1 / (Fintype.card A : ℝ)) * noisyBitProb M β a x b) * φ x) /
        edgeMass v a b
  have hedgeMass_nn : ∀ v a b, 0 ≤ edgeMass v a b := fun v a b => by
    dsimp only [edgeMass]
    by_cases h : IsBadQuery M r' (q' v) a
    · simp only [h, not_true_eq_false, ↓reduceIte, le_rfl]
    · simp only [h, not_false_eq_true, ↓reduceIte]
      exact Finset.sum_nonneg fun x _ =>
        mul_nonneg (hq'_nn v x) (mul_nonneg (div_nonneg zero_le_one hApos.le)
          (noisyBitProb_nonneg hM hβ0 hβ1 a x b))
  have hmerge : potential bp M β L1 L2 r' φ q (k + 1) hk ≤
      ∑ v : Fin W, ∑ a : A, ∑ b : Bool, edgeMass v a b * (max (edgeVal v a b) 1) ^ q := by
    have hper_w : ∀ w : Fin W,
        weightMass (bpTruncDist bp M β L1 L2 r' (k + 1) hk w) *
            (max (avgInner (normLR (bpTruncDist bp M β L1 L2 r' (k + 1) hk w)) φ) 1) ^ q ≤
          ∑ v : Fin W, ∑ a : A, ∑ b : Bool,
            if bp.step ⟨k, hk⟩ v a b = w then
              edgeMass v a b * (max (edgeVal v a b) 1) ^ q
            else 0 := by
      intro w
      let S_w : Finset (Fin W × A × Bool) :=
        Finset.univ.filter fun e => bp.step ⟨k, hk⟩ e.1 e.2.1 e.2.2 = w
      have hw_sum : weightMass (bpTruncDist bp M β L1 L2 r' (k + 1) hk w) =
          ∑ e ∈ S_w, edgeMass e.1 e.2.1 e.2.2 := by
        rw [weightMass_eq_sum]
        simp_rw [bpTruncDist_succ]
        dsimp only [edgeMass]
        rw [Finset.sum_comm]
        have h1 : ∀ v : Fin W, ∑ x : X, ∑ a : A, ∑ b : Bool,
              (@ite ℝ (¬ IsBadQuery M r' (q' v) a ∧ bp.step ⟨k, hk⟩ v a b = w)
                (Classical.propDecidable _)
                (q' v x * (1 / (Fintype.card A : ℝ) * noisyBitProb M β a x b)) 0) =
            ∑ a : A, ∑ b : Bool, if bp.step ⟨k, hk⟩ v a b = w then
              if ¬ IsBadQuery M r' (q' v) a then
                ∑ x : X, q' v x * (1 / (Fintype.card A : ℝ) * noisyBitProb M β a x b)
              else 0 else 0 := fun v => by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          by_cases h1 : ¬ IsBadQuery M r' (q' v) a <;> by_cases h2 : bp.step ⟨k, hk⟩ v a b = w <;>
            simp [h1, h2]
        have h2 : ∑ v : Fin W, ∑ x : X, ∑ a : A, ∑ b : Bool,
              (@ite ℝ (¬ IsBadQuery M r' (q' v) a ∧ bp.step ⟨k, hk⟩ v a b = w)
                (Classical.propDecidable _)
                (q' v x * (1 / (Fintype.card A : ℝ) * noisyBitProb M β a x b)) 0) =
            ∑ v : Fin W, ∑ a : A, ∑ b : Bool, if bp.step ⟨k, hk⟩ v a b = w then
              if ¬ IsBadQuery M r' (q' v) a then
                ∑ x : X, q' v x * (1 / (Fintype.card A : ℝ) * noisyBitProb M β a x b)
              else 0 else 0 := Finset.sum_congr rfl fun v _ => h1 v
        refine h2.trans ?_
        symm
        rw [Finset.sum_filter, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Fintype.sum_prod_type]
      have hnum_sum : ∑ x : X, bpTruncDist bp M β L1 L2 r' (k + 1) hk w x * φ x =
          ∑ e ∈ S_w, edgeMass e.1 e.2.1 e.2.2 * edgeVal e.1 e.2.1 e.2.2 := by
        simp_rw [bpTruncDist_succ]
        have h1 : ∀ x : X, (∑ v : Fin W, ∑ a : A, ∑ b : Bool,
              @ite ℝ (¬ IsBadQuery M r' (q' v) a ∧ bp.step ⟨k, hk⟩ v a b = w)
                (Classical.propDecidable _)
                (q' v x * (1 / (Fintype.card A : ℝ) * noisyBitProb M β a x b)) 0) * φ x =
            ∑ v : Fin W, ∑ a : A, ∑ b : Bool,
              @ite ℝ (¬ IsBadQuery M r' (q' v) a ∧ bp.step ⟨k, hk⟩ v a b = w)
                (Classical.propDecidable _)
                (q' v x * (1 / (Fintype.card A : ℝ) * noisyBitProb M β a x b) * φ x) 0 :=
            fun x => by
          simp_rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun a _ =>
            Finset.sum_congr rfl fun b _ => by split_ifs <;> ring
        have h1s : (∑ x : X, (∑ v : Fin W, ∑ a : A, ∑ b : Bool,
              @ite ℝ (¬ IsBadQuery M r' (q' v) a ∧ bp.step ⟨k, hk⟩ v a b = w)
                (Classical.propDecidable _)
                (q' v x * (1 / (Fintype.card A : ℝ) * noisyBitProb M β a x b)) 0) * φ x) =
            ∑ x : X, ∑ v : Fin W, ∑ a : A, ∑ b : Bool,
              @ite ℝ (¬ IsBadQuery M r' (q' v) a ∧ bp.step ⟨k, hk⟩ v a b = w)
                (Classical.propDecidable _)
                (q' v x * (1 / (Fintype.card A : ℝ) * noisyBitProb M β a x b) * φ x) 0 :=
          Finset.sum_congr rfl fun x _ => h1 x
        refine h1s.trans ?_
        rw [Finset.sum_comm]
        have h2 : ∀ v : Fin W, ∑ x : X, ∑ a : A, ∑ b : Bool,
              (@ite ℝ (¬ IsBadQuery M r' (q' v) a ∧ bp.step ⟨k, hk⟩ v a b = w)
                (Classical.propDecidable _)
                (q' v x * (1 / (Fintype.card A : ℝ) * noisyBitProb M β a x b) * φ x) 0) =
            ∑ a : A, ∑ b : Bool, if bp.step ⟨k, hk⟩ v a b = w then
              edgeMass v a b * edgeVal v a b else 0 := fun v => by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          by_cases hstep : bp.step ⟨k, hk⟩ v a b = w
          · simp only [hstep, and_true, ↓reduceIte]
            by_cases hgood : ¬ IsBadQuery M r' (q' v) a
            · simp only [hgood, not_false_eq_true, ↓reduceIte]
              by_cases hem0 : edgeMass v a b = 0
              · have hzero : ∀ x : X,
                    q' v x * (1 / (Fintype.card A : ℝ) * noisyBitProb M β a x b) = 0 := by
                  intro x
                  dsimp only [edgeMass] at hem0
                  simp only [hgood, not_false_eq_true, ↓reduceIte] at hem0
                  exact (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => mul_nonneg (hq'_nn v y)
                    (mul_nonneg (div_nonneg zero_le_one hApos.le)
                      (noisyBitProb_nonneg hM hβ0 hβ1 a y b)))).mp hem0 x
                    (Finset.mem_univ x)
                rw [hem0, zero_mul]
                exact Finset.sum_eq_zero fun x _ => by rw [hzero x, zero_mul]
              · dsimp only [edgeVal]; simp only [hem0, ↓reduceIte]; rw [mul_div_cancel₀ _ hem0]
            · simp [hgood, edgeMass]
          · simp [hstep]
        refine (Finset.sum_congr rfl fun v _ => h2 v).trans ?_
        symm
        rw [Finset.sum_filter, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Fintype.sum_prod_type]
      by_cases hmw0 : weightMass (bpTruncDist bp M β L1 L2 r' (k + 1) hk w) = 0
      · rw [hmw0, zero_mul]
        exact Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun a _ =>
          Finset.sum_nonneg fun b _ => by
          split_ifs
          · exact mul_nonneg (hedgeMass_nn v a b) (by positivity)
          · exact le_rfl
      · rw [avgInner_normLR_comm hmw0, hnum_sum, hw_sum]
        have hj := weighted_jensen_max_one_pow S_w (fun e => edgeMass e.1 e.2.1 e.2.2)
          (fun e => edgeVal e.1 e.2.1 e.2.2) (fun e _ => hedgeMass_nn e.1 e.2.1 e.2.2) q
        refine hj.trans (le_of_eq ?_)
        rw [Finset.sum_filter, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Fintype.sum_prod_type]
    calc potential bp M β L1 L2 r' φ q (k + 1) hk
        ≤ ∑ w : Fin W, ∑ v : Fin W, ∑ a : A, ∑ b : Bool,
            if bp.step ⟨k, hk⟩ v a b = w then edgeMass v a b * (max (edgeVal v a b) 1) ^ q else 0 :=
          Finset.sum_le_sum fun w _ => hper_w w
      _ = ∑ v : Fin W, ∑ a : A, ∑ b : Bool, edgeMass v a b * (max (edgeVal v a b) 1) ^ q := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => by simp
  -- Step 2: For each fixed vertex `v`, bound `∑ a, ∑ b, edgeMass v a b * (max (edgeVal v a b)
  -- 1)^q`.
  have hper_v : ∀ v : Fin W,
      ∑ a : A, ∑ b : Bool, edgeMass v a b * (max (edgeVal v a b) 1) ^ q ≤
        Real.exp (2 * (2 : ℝ) ^ (2 * L1 - L2) * (q : ℝ) +
          3 * β * (2 : ℝ) ^ (-r') * (q : ℝ) +
          (2 : ℝ) ^ (-k') * Real.exp (β * (q : ℝ))) *
        (weightMass (Qk v) * (max (avgInner (normLR (Qk v)) φ) 1) ^ q) := by
    intro v
    by_cases hmq'0 : weightMass (q' v) = 0
    · have hq0 : ∀ x, q' v x = 0 := fun x =>
        (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => hq'_nn v y)).mp hmq'0 x (Finset.mem_univ x)
      have hem0 : ∀ a b, edgeMass v a b = 0 := fun a b => by simp [edgeMass, hq0]
      simp only [hem0, zero_mul, Finset.sum_const_zero]
      have hmq_nn : 0 ≤ weightMass (Qk v) := Finset.sum_nonneg fun x _ => hQk_nn v x
      positivity
    · have hmq'_pos : 0 < weightMass (q' v) :=
        lt_of_le_of_ne (Finset.sum_nonneg fun x _ => hq'_nn v x) (Ne.symm hmq'0)
      have hnsig : ¬ IsSigVertex L1 (Qk v) := by
        intro hsig
        have h0 : q' v = 0 := funext fun x => trimState_of_sig hsig x
        exact hmq'0 (by simp [h0])
      have htb := trimState_bounds (hQk_nn v) hgap2
      have hmass_rel : (1 - (2 : ℝ) ^ (2 * L1 - L2)) * weightMass (Qk v) ≤ weightMass (q' v) :=
        htb.2.2.1 hnsig
      have hmq_pos : 0 < weightMass (Qk v) := by
        have hle : weightMass (q' v) ≤ weightMass (Qk v) := Finset.sum_le_sum fun x _ => htb.2.1 x
        linarith
      -- Relate `q' v` potential to `Qk v` potential: loses at most factor `exp(2 * 2^{2 L1 - L2} *
      -- q)`.
      have htrim_pot : weightMass (q' v) * (max (avgInner (normLR (q' v)) φ) 1) ^ q ≤
          Real.exp (2 * (2 : ℝ) ^ (2 * L1 - L2) * (q : ℝ)) *
            (weightMass (Qk v) * (max (avgInner (normLR (Qk v)) φ) 1) ^ q) := by
        have hinner_le : avgInner (normLR (q' v)) φ ≤
            avgInner (normLR (Qk v)) φ / (1 - (2 : ℝ) ^ (2 * L1 - L2)) := by
          rw [avgInner_normLR_comm hmq'0, avgInner_normLR_comm hmq_pos.ne', div_div, mul_comm]
          have hnum : ∑ x : X, q' v x * φ x ≤ ∑ x : X, Qk v x * φ x :=
            Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (htb.2.1 x) (hφ0 x)
          have hnum_nn : 0 ≤ ∑ x : X, Qk v x * φ x :=
            Finset.sum_nonneg fun x _ => mul_nonneg (hQk_nn v x) (hφ0 x)
          calc (∑ x : X, q' v x * φ x) / weightMass (q' v)
              ≤ (∑ x : X, Qk v x * φ x) / weightMass (q' v) :=
                div_le_div_of_nonneg_right hnum hmq'_pos.le
            _ ≤ (∑ x : X, Qk v x * φ x) / ((1 - (2 : ℝ) ^ (2 * L1 - L2)) * weightMass (Qk v)) :=
                div_le_div_of_nonneg_left hnum_nn (mul_pos (by linarith) hmq_pos) hmass_rel
        have hmax_le : max (avgInner (normLR (q' v)) φ) 1 ≤
            max (avgInner (normLR (Qk v)) φ) 1 / (1 - (2 : ℝ) ^ (2 * L1 - L2)) := by
          have hden_pos : 0 < 1 - (2 : ℝ) ^ (2 * L1 - L2) := by linarith
          have hden_le1 : 1 - (2 : ℝ) ^ (2 * L1 - L2) ≤ 1 := by
            linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (2 * L1 - L2) by positivity]
          apply max_le
          · exact hinner_le.trans (div_le_div_of_nonneg_right (le_max_left _ _) hden_pos.le)
          · calc (1 : ℝ) ≤ 1 / (1 - (2 : ℝ) ^ (2 * L1 - L2)) := (one_le_div hden_pos).mpr hden_le1
              _ ≤ max (avgInner (normLR (Qk v)) φ) 1 / (1 - (2 : ℝ) ^ (2 * L1 - L2)) :=
                  div_le_div_of_nonneg_right (le_max_right _ _) hden_pos.le
        have hpow_le : (max (avgInner (normLR (q' v)) φ) 1) ^ q ≤
            Real.exp (2 * (2 : ℝ) ^ (2 * L1 - L2) * (q : ℝ)) *
              (max (avgInner (normLR (Qk v)) φ) 1) ^ q := by
          have hinv := inv_one_sub_le_exp (show (0 : ℝ) ≤
            (2 : ℝ) ^ (2 * L1 - L2) by positivity) hgap
          have hmul : max (avgInner (normLR (q' v)) φ) 1 ≤
              Real.exp (2 * (2 : ℝ) ^ (2 * L1 - L2)) * max (avgInner (normLR (Qk v)) φ) 1 := by
            calc max (avgInner (normLR (q' v)) φ) 1
                ≤ max (avgInner (normLR (Qk v)) φ) 1 / (1 - (2 : ℝ) ^ (2 * L1 - L2)) := hmax_le
              _ = (1 / (1 - (2 : ℝ) ^ (2 * L1 - L2))) * max (avgInner (normLR (Qk v)) φ) 1 := by
                ring
              _ ≤ Real.exp (2 * (2 : ℝ) ^ (2 * L1 - L2)) * max (avgInner (normLR (Qk v)) φ) 1 :=
                  mul_le_mul_of_nonneg_right hinv (by positivity)
          calc (max (avgInner (normLR (q' v)) φ) 1) ^ q
              ≤ (Real.exp (2 * (2 : ℝ) ^ (2 * L1 - L2)) * max (avgInner (normLR (Qk v)) φ) 1) ^ q :=
                pow_le_pow_left₀ (by positivity) hmul q
            _ = Real.exp (2 * (2 : ℝ) ^ (2 * L1 - L2) * (q : ℝ)) *
                  (max (avgInner (normLR (Qk v)) φ) 1) ^ q := by
                rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
        have hmass_le : weightMass (q' v) ≤ weightMass (Qk v) :=
          Finset.sum_le_sum fun x _ => htb.2.1 x
        calc weightMass (q' v) * (max (avgInner (normLR (q' v)) φ) 1) ^ q
            ≤ weightMass (Qk v) * (Real.exp (2 * (2 : ℝ) ^ (2 * L1 - L2) * (q : ℝ)) *
                (max (avgInner (normLR (Qk v)) φ) 1) ^ q) :=
              mul_le_mul hmass_le hpow_le (by positivity) hmq_pos.le
          _ = Real.exp (2 * (2 : ℝ) ^ (2 * L1 - L2) * (q : ℝ)) *
                (weightMass (Qk v) * (max (avgInner (normLR (Qk v)) φ) 1) ^ q) := by ring
      -- Now bound the step over `(a, b)` starting from `q' v`!
      set μ_φ : ℝ := avgInner (normLR (q' v)) φ
      have hμφ_nn : 0 ≤ μ_φ := by
        rw [show μ_φ = avgInner (normLR (q' v)) φ from rfl, avgInner_normLR_comm hmq'0]
        exact div_nonneg (Finset.sum_nonneg fun x _ => mul_nonneg (hq'_nn v x) (hφ0 x)) hmq'_pos.le
      -- For every non-bad `a` (`|μ_a| < 2^{-r'}`), compute `edgeMass` and `edgeVal` explicitly!
      have hper_a : ∀ a : A, ¬ IsBadQuery M r' (q' v) a →
          (∑ b : Bool, edgeMass v a b = (1 / (Fintype.card A : ℝ)) * weightMass (q' v)) ∧
          (∀ b : Bool, edgeVal v a b ≤
            (μ_φ + β * |avgInner (M a) (fun x => normLR (q' v) x * φ x)|) /
              (1 - β * (2 : ℝ) ^ (-r'))) := by
        intro a hgood
        have hmu_lt : |avgInner (M a) (normLR (q' v))| < (2 : ℝ) ^ (-r') := not_le.mp hgood
        have hsum_b : ∑ b : Bool, edgeMass v a b =
          (1 / (Fintype.card A : ℝ)) * weightMass (q' v) := by
          simp only [edgeMass, hgood, not_false_eq_true, ↓reduceIte]
          rw [Finset.sum_comm]
          have h1 : ∀ x : X, ∑ b : Bool,
            q' v x * (1 / (Fintype.card A : ℝ) * noisyBitProb M β a x b) =
              q' v x * (1 / (Fintype.card A : ℝ)) := fun x => by
            simp_rw [← mul_assoc, ← Finset.mul_sum, noisyBitProb_sum_bool, mul_one]
          simp_rw [h1, ← Finset.sum_mul, mul_comm]; rfl
        refine ⟨hsum_b, fun b => ?_⟩
        by_cases hem0 : edgeMass v a b = 0
        · simp only [edgeVal, hem0, ↓reduceIte]
          exact div_nonneg (add_nonneg hμφ_nn (mul_nonneg hβ0 (abs_nonneg _))) hden_pos_all.le
        · have hem_pos : 0 < edgeMass v a b := lt_of_le_of_ne (hedgeMass_nn v a b) (Ne.symm hem0)
          have hem_eq : edgeMass v a b = (1 / (Fintype.card A : ℝ)) * weightMass (q' v) *
              ((1 + β * paritySign b * avgInner (M a) (normLR (q' v))) / 2) := by
            simp only [edgeMass, hgood, not_false_eq_true, ↓reduceIte, noisyBitProb_eq_div]
            rw [avgInner_normLR hmq'0]
            have h1 : ∀ x : X, q' v x * (1 / (Fintype.card A : ℝ) * ((1 +
              β * paritySign b * M a x) / 2)) =
                (1 / (Fintype.card A : ℝ)) * (q' v x + β * paritySign b * (M a x * q' v x)) / 2 :=
              fun x => by ring
            simp_rw [h1, ← Finset.sum_div, ← Finset.mul_sum, Finset.sum_add_distrib,
              ← Finset.mul_sum]
            have hsum_ne : (∑ x : X, q' v x) ≠ 0 := hmq'0
            rw [weightMass_eq_sum]; field_simp
          have hnum_eq : ∑ x : X,
            q' v x * ((1 / (Fintype.card A : ℝ)) * noisyBitProb M β a x b) * φ x =
              (1 / (Fintype.card A : ℝ)) * weightMass (q' v) *
                ((μ_φ + β * paritySign b * avgInner (M a) (fun x => normLR (q' v) x * φ x)) / 2)
                  := by
            have h1 : avgInner (M a) (fun x => normLR (q' v) x * φ x) =
                (∑ x : X, M a x * (q' v x * φ x)) / weightMass (q' v) := by
              simp only [avgInner_eq_div, normLR_eq_ite, hmq'0, ↓reduceIte]
              have ht : ∀ x : X, M a x * ((Fintype.card X : ℝ) * q' v x / weightMass (q' v) * φ x) =
                  (Fintype.card X : ℝ) * (M a x * (q' v x * φ x)) / weightMass (q' v) :=
                    fun x => by ring
              simp_rw [ht, ← Finset.sum_div, ← Finset.mul_sum]; field_simp
            rw [h1, show μ_φ =
              (∑ x : X, q' v x * φ x) / weightMass (q' v) from avgInner_normLR_comm hmq'0 φ]
            have ht : ∀ x : X, q' v x * (1 / (Fintype.card A : ℝ) * noisyBitProb M β a x b) * φ x =
                (1 / (Fintype.card A : ℝ)) * (q' v x * φ x +
                  β * paritySign b * (M a x * (q' v x * φ x))) / 2 :=
              fun x => by rw [noisyBitProb_eq_div]; ring
            simp_rw [ht, ← Finset.sum_div, ← Finset.mul_sum, Finset.sum_add_distrib,
              ← Finset.mul_sum]
            field_simp
          have hden_ge : 1 - β * (2 : ℝ) ^ (-r') ≤
            1 + β * paritySign b * avgInner (M a) (normLR (q' v)) := by
            have habs : |β * paritySign b * avgInner (M a) (normLR (q' v))| ≤
              β * (2 : ℝ) ^ (-r') := by
              rw [abs_mul, abs_mul, abs_of_nonneg hβ0]
              have hps : |paritySign b| = 1 := abs_paritySign b
              rw [hps, mul_one]
              exact mul_le_mul_of_nonneg_left hmu_lt.le hβ0
            linarith [(abs_le.mp habs).1]
          have hnum_le : μ_φ + β * paritySign b * avgInner (M a) (fun x => normLR (q' v) x * φ x) ≤
              μ_φ + β * |avgInner (M a) (fun x => normLR (q' v) x * φ x)| := by
            have h1 : β * paritySign b * avgInner (M a) (fun x => normLR (q' v) x * φ x) ≤
                β * |avgInner (M a) (fun x => normLR (q' v) x * φ x)| := by
              have hps : |paritySign b| = 1 := abs_paritySign b
              calc _ ≤ |β * paritySign b * avgInner (M a) (fun x => normLR (q' v) x * φ x)| :=
                le_abs_self _
                _ = β * |avgInner (M a) (fun x => normLR (q' v) x * φ x)| := by
                    rw [abs_mul, abs_mul, abs_of_nonneg hβ0, hps, mul_one]
            linarith
          have hden_pos : 0 < 1 - β * (2 : ℝ) ^ (-r') := hden_pos_all
          have hval_eq : edgeVal v a b =
              (μ_φ + β * paritySign b * avgInner (M a) (fun x => normLR (q' v) x * φ x)) /
                (1 + β * paritySign b * avgInner (M a) (normLR (q' v))) := by
            dsimp only [edgeVal]
            simp only [hem0, ↓reduceIte]
            rw [hnum_eq, hem_eq]
            have hpos1 : (1 / (Fintype.card A : ℝ)) * weightMass (q' v) ≠ 0 := by positivity
            have hpos2 : 1 + β * paritySign b * avgInner (M a) (normLR (q' v)) ≠ 0 := by linarith
            field_simp
          rw [hval_eq]
          have hnum_nn : 0 ≤
            μ_φ + β * paritySign b * avgInner (M a) (fun x => normLR (q' v) x * φ x) := by
            have h0 : 0 ≤ ∑ x : X,
              q' v x * ((1 / (Fintype.card A : ℝ)) * noisyBitProb M β a x b) * φ x :=
              Finset.sum_nonneg fun x _ => mul_nonneg (mul_nonneg (hq'_nn v x)
                (mul_nonneg (by positivity) (noisyBitProb_nonneg hM hβ0 hβ1 a x b))) (hφ0 x)
            rw [hnum_eq] at h0
            have hpos1 : 0 < (1 / (Fintype.card A : ℝ)) * weightMass (q' v) := by positivity
            nlinarith
          calc _ ≤ (μ_φ + β * |avgInner (M a) (fun x => normLR (q' v) x * φ x)|) /
                  (1 + β * paritySign b * avgInner (M a) (normLR (q' v))) :=
                div_le_div_of_nonneg_right hnum_le (by linarith)
            _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hden_pos hden_ge
      have hstep_from_q' :
          ∑ a : A, ∑ b : Bool, edgeMass v a b * (max (edgeVal v a b) 1) ^ q ≤
            Real.exp (3 * β * (2 : ℝ) ^ (-r') * (q : ℝ) +
              (2 : ℝ) ^ (-k') * Real.exp (β * (q : ℝ))) *
            (weightMass (q' v) * (max μ_φ 1) ^ q) := by
        -- Always `|avgInner (M a) (f * φ)| ≤ μ_φ`.
        have hnu_le_mu : ∀ a : A, |avgInner (M a) (fun x => normLR (q' v) x * φ x)| ≤ μ_φ :=
          fun a => by
          rw [avgInner_eq_div,
            show μ_φ = (∑ x : X, normLR (q' v) x * φ x) / (Fintype.card X : ℝ) from rfl,
            abs_div, abs_of_pos hXpos]
          refine div_le_div_of_nonneg_right ?_ hXpos.le
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
          have hMa : |M a x| = 1 := by rcases hM a x with h | h <;> simp [h]
          rw [abs_mul, hMa, one_mul,
            abs_of_nonneg (mul_nonneg (normLR_nonneg (hq'_nn v) x) (hφ0 x))]
        by_cases hsmall_mu : μ_φ < 1 / 4
        · -- Subcase A (`μ_φ < 1 / 4`): every `edgeVal v a b ≤ (2 / 4) / (3 / 4) = 2 / 3 < 1`!
          have hval_le1 : ∀ a b, edgeVal v a b ≤ 1 := fun a b => by
            by_cases hgood : ¬ IsBadQuery M r' (q' v) a
            · have h1 := (hper_a a hgood).2 b
              have hnu := hnu_le_mu a
              have hden : 3 / 4 ≤ 1 - β * (2 : ℝ) ^ (-r') := by linarith
              have hnum : μ_φ + β * |avgInner (M a) (fun x => normLR (q' v) x * φ x)| ≤ 1 / 2 := by
                have hβnu : β * |avgInner (M a) (fun x => normLR (q' v) x * φ x)| ≤ 1 * μ_φ :=
                  mul_le_mul hβ1 hnu (abs_nonneg _) zero_le_one
                linarith
              exact h1.trans ((div_le_one (by linarith)).mpr (by linarith))
            · simp [edgeVal, edgeMass, hgood]
          have hsum_le : ∑ a : A, ∑ b : Bool, edgeMass v a b * (max (edgeVal v a b) 1) ^ q ≤
              weightMass (q' v) := by
            have h1 : ∀ a : A, ∑ b : Bool, edgeMass v a b * (max (edgeVal v a b) 1) ^ q ≤
                (1 / (Fintype.card A : ℝ)) * weightMass (q' v) := fun a => by
              have hmax1 : ∀ b : Bool, (max (edgeVal v a b) 1) ^ q = 1 := fun b => by
                rw [max_eq_right (hval_le1 a b), one_pow]
              simp_rw [hmax1, mul_one]
              by_cases hgood : ¬ IsBadQuery M r' (q' v) a
              · exact (hper_a a hgood).1.le
              · simp only [edgeMass, hgood, ↓reduceIte, Finset.sum_const_zero]; positivity
            calc _ ≤ ∑ _a : A, ((1 / (Fintype.card A : ℝ)) * weightMass (q' v)) :=
                  Finset.sum_le_sum fun a _ => h1 a
              _ = weightMass (q' v) := by
                rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp
          have hmax_ge1 : (1 : ℝ) ≤ (max μ_φ 1) ^ q := one_le_pow₀ (le_max_right _ _)
          have hexp_ge1 : (1 : ℝ) ≤ Real.exp (3 * β * (2 : ℝ) ^ (-r') * (q : ℝ) +
              (2 : ℝ) ^ (-k') * Real.exp (β * (q : ℝ))) := Real.one_le_exp (by positivity)
          calc _ ≤ weightMass (q' v) := hsum_le
            _ ≤ weightMass (q' v) * (max μ_φ 1) ^ q := le_mul_of_one_le_right hmq'_pos.le hmax_ge1
            _ ≤ _ := le_mul_of_one_le_left (by positivity) hexp_ge1
        · -- Subcase B (`μ_φ ≥ 1 / 4`): apply `IsL2Extractor` to `ψ = normLR (q' v) * φ`!
          push Not at hsmall_mu
          let ψ : X → ℝ := fun x => normLR (q' v) x * φ x
          have hψ0 : ∀ x, 0 ≤ ψ x := fun x => mul_nonneg (normLR_nonneg (hq'_nn v) x) (hφ0 x)
          have hψL1 : avgL1Norm ψ = μ_φ := by
            simp only [avgL1Norm_eq_div, μ_φ, avgInner_eq_div, ψ]
            congr 1; exact Finset.sum_congr rfl fun x _ => abs_of_nonneg (hψ0 x)
          have hψL2 : avgL2Norm ψ / avgL1Norm ψ ≤ (2 : ℝ) ^ ℓ' := by
            have hlinf := htb.2.2.2.1
            have hψ_sq : avgL2Norm ψ ≤ (2 * (2 : ℝ) ^ L2) * avgL2Norm φ := by
              rw [avgL2Norm_eq_sqrt, avgL2Norm_eq_sqrt,
                ← Real.sqrt_sq (show 0 ≤ 2 * (2 : ℝ) ^ L2 by positivity),
                ← Real.sqrt_mul (sq_nonneg _)]
              refine Real.sqrt_le_sqrt ?_
              rw [← mul_div_assoc, Finset.mul_sum]
              refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => ?_) hXpos.le
              dsimp only [ψ]
              rw [mul_pow]
              exact mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀ (normLR_nonneg (hq'_nn v) x) (hlinf x) 2) (sq_nonneg _)
            rw [hψL1]
            calc avgL2Norm ψ / μ_φ ≤ ((2 * (2 : ℝ) ^ L2) * (8 * (2 : ℝ) ^ L1)) / (1 / 4 : ℝ) :=
                  div_le_div₀ (by positivity)
                    (hψ_sq.trans (mul_le_mul_of_nonneg_left hφ_l2 (by positivity)))
                      (by norm_num) hsmall_mu
              _ = (2 : ℝ) ^ (L1 + L2 + 6) := by
                  rw [Real.rpow_add (by norm_num), Real.rpow_add (by norm_num)]
                  norm_num; ring
              _ ≤ (2 : ℝ) ^ ℓ' := Real.rpow_le_rpow_of_exponent_le (by norm_num) hsumL
          let BadA : Finset A :=
            Finset.univ.filter fun a => (2 : ℝ) ^ (-r') ≤ |avgInner (M a) ψ| / avgL1Norm ψ
          have hBadA_card : (BadA.card : ℝ) ≤ (2 : ℝ) ^ (-k') * (Fintype.card A : ℝ) :=
            hExt.2 ψ hψ0 (by linarith) hψL2
          -- Split the sum over `a` into `a ∉ BadA` (good) and `a ∈ BadA` (bad).
          have hgood_a : ∀ a : A, a ∉ BadA →
              ∑ b : Bool, edgeMass v a b * (max (edgeVal v a b) 1) ^ q ≤
                (1 / (Fintype.card A : ℝ)) * weightMass (q' v) *
                  Real.exp (3 * β * (2 : ℝ) ^ (-r') * (q : ℝ)) * (max μ_φ 1) ^ q := by
            intro a ha
            by_cases hgood : ¬ IsBadQuery M r' (q' v) a
            · have hnu_lt : |avgInner (M a) ψ| / μ_φ < (2 : ℝ) ^ (-r') := by
                simp only [BadA, Finset.mem_filter, Finset.mem_univ, true_and, hψL1, not_le] at ha
                exact ha
              have hnu : |avgInner (M a) ψ| ≤ (2 : ℝ) ^ (-r') * μ_φ :=
                (div_le_iff₀ (by linarith)).mp hnu_lt.le
              have hval_b : ∀ b : Bool, (max (edgeVal v a b) 1) ^ q ≤
                  Real.exp (3 * β * (2 : ℝ) ^ (-r') * (q : ℝ)) * (max μ_φ 1) ^ q := fun b => by
                have h1 := (hper_a a hgood).2 b
                have hfrac : (1 + β * (2 : ℝ) ^ (-r')) / (1 - β * (2 : ℝ) ^ (-r')) ≤
                    Real.exp (3 * β * (2 : ℝ) ^ (-r')) := by
                  have hle := one_add_div_one_sub_le_exp
                    (show 0 ≤ β * (2 : ℝ) ^ (-r') by positivity) hβ2r
                  simpa [mul_assoc] using hle
                have hge1 : 1 ≤ (1 + β * (2 : ℝ) ^ (-r')) / (1 - β * (2 : ℝ) ^ (-r')) :=
                  (one_le_div hden_pos_all).mpr
                    (by linarith [show 0 ≤ β * (2 : ℝ) ^ (-r') by positivity])
                have hm1 : max (edgeVal v a b) 1 ≤
                  Real.exp (3 * β * (2 : ℝ) ^ (-r')) * max μ_φ 1 := by
                  apply max_le
                  · calc edgeVal v a b
                        ≤ (μ_φ + β * ((2 : ℝ) ^ (-r') * μ_φ)) / (1 - β * (2 : ℝ) ^ (-r')) :=
                          h1.trans (div_le_div_of_nonneg_right
                            (add_le_add le_rfl (mul_le_mul_of_nonneg_left hnu hβ0))
                            hden_pos_all.le)
                      _ = ((1 + β * (2 : ℝ) ^ (-r')) / (1 - β * (2 : ℝ) ^ (-r'))) * μ_φ := by ring
                      _ ≤ Real.exp (3 * β * (2 : ℝ) ^ (-r')) * max μ_φ 1 :=
                          mul_le_mul hfrac (le_max_left _ _) hμφ_nn (Real.exp_pos _).le
                  · exact one_le_mul_of_one_le_of_one_le (hge1.trans hfrac) (le_max_right _ _)
                calc (max (edgeVal v a b) 1) ^ q
                    ≤ (Real.exp (3 * β * (2 : ℝ) ^ (-r')) * max μ_φ 1) ^ q :=
                      pow_le_pow_left₀ (by positivity) hm1 q
                  _ = Real.exp (3 * β * (2 : ℝ) ^ (-r') * (q : ℝ)) * (max μ_φ 1) ^ q := by
                      rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
              calc ∑ b : Bool, edgeMass v a b * (max (edgeVal v a b) 1) ^ q
                  ≤ ∑ b : Bool, edgeMass v a b *
                      (Real.exp (3 * β * (2 : ℝ) ^ (-r') * (q : ℝ)) * (max μ_φ 1) ^ q) :=
                    Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hval_b b)
                      (hedgeMass_nn v a b)
                _ = (∑ b : Bool, edgeMass v a b) *
                      (Real.exp (3 * β * (2 : ℝ) ^ (-r') * (q : ℝ)) * (max μ_φ 1) ^ q) :=
                    (Finset.sum_mul _ _ _).symm
                _ = _ := by rw [(hper_a a hgood).1]; ring
            · simp only [edgeMass, hgood, ↓reduceIte, zero_mul, Finset.sum_const_zero]; positivity
          have hbad_a : ∀ a : A,
              ∑ b : Bool, edgeMass v a b * (max (edgeVal v a b) 1) ^ q ≤
                (1 / (Fintype.card A : ℝ)) * weightMass (q' v) *
                  Real.exp (3 * β * (2 : ℝ) ^ (-r') * (q : ℝ) + β * (q : ℝ)) * (max μ_φ 1) ^ q := by
            intro a
            by_cases hgood : ¬ IsBadQuery M r' (q' v) a
            · have hval_b : ∀ b : Bool, (max (edgeVal v a b) 1) ^ q ≤
                  Real.exp (3 * β * (2 : ℝ) ^ (-r') * (q : ℝ) + β * (q : ℝ)) * (max μ_φ 1) ^ q :=
                    fun b => by
                have h1 := (hper_a a hgood).2 b
                have hnu := hnu_le_mu a
                have hinv := inv_one_sub_le_exp
                  (show 0 ≤ β * (2 : ℝ) ^ (-r') by positivity) hβ2r
                have h1b : 1 + β ≤ Real.exp β := by linarith [Real.add_one_le_exp β]
                have hprod : (1 + β) / (1 - β * (2 : ℝ) ^ (-r')) ≤
                    Real.exp (3 * β * (2 : ℝ) ^ (-r') + β) := by
                  calc (1 + β) / (1 - β * (2 : ℝ) ^ (-r'))
                      = (1 / (1 - β * (2 : ℝ) ^ (-r'))) * (1 + β) := by ring
                    _ ≤ Real.exp (2 * (β * (2 : ℝ) ^ (-r'))) * Real.exp β :=
                        mul_le_mul hinv h1b (by positivity) (Real.exp_pos _).le
                    _ = Real.exp (2 * β * (2 : ℝ) ^ (-r') + β) := by
                      rw [← Real.exp_add]; congr 1; ring
                    _ ≤ Real.exp (3 * β * (2 : ℝ) ^ (-r') + β) :=
                        Real.exp_le_exp.mpr
                          (by linarith [show 0 ≤ β * (2 : ℝ) ^ (-r') by positivity])
                have hm1 : max (edgeVal v a b) 1 ≤
                    Real.exp (3 * β * (2 : ℝ) ^ (-r') + β) * max μ_φ 1 := by
                  apply max_le
                  · calc edgeVal v a b
                        ≤ (μ_φ + β * μ_φ) / (1 - β * (2 : ℝ) ^ (-r')) :=
                          h1.trans (div_le_div_of_nonneg_right
                            (add_le_add le_rfl (mul_le_mul_of_nonneg_left hnu hβ0))
                            hden_pos_all.le)
                      _ = ((1 + β) / (1 - β * (2 : ℝ) ^ (-r'))) * μ_φ := by ring
                      _ ≤ Real.exp (3 * β * (2 : ℝ) ^ (-r') + β) * max μ_φ 1 :=
                          mul_le_mul hprod (le_max_left _ _) hμφ_nn (Real.exp_pos _).le
                  · exact one_le_mul_of_one_le_of_one_le
                      (Real.one_le_exp (by positivity)) (le_max_right _ _)
                calc (max (edgeVal v a b) 1) ^ q
                    ≤ (Real.exp (3 * β * (2 : ℝ) ^ (-r') + β) * max μ_φ 1) ^ q :=
                      pow_le_pow_left₀ (by positivity) hm1 q
                  _ = Real.exp (3 * β * (2 : ℝ) ^ (-r') * (q : ℝ) +
                      β * (q : ℝ)) * (max μ_φ 1) ^ q := by
                      rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
              calc ∑ b : Bool, edgeMass v a b * (max (edgeVal v a b) 1) ^ q
                  ≤ ∑ b : Bool, edgeMass v a b *
                      (Real.exp (3 * β * (2 : ℝ) ^ (-r') * (q : ℝ) +
                        β * (q : ℝ)) * (max μ_φ 1) ^ q) :=
                    Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hval_b b)
                      (hedgeMass_nn v a b)
                _ = _ := by rw [← Finset.sum_mul, (hper_a a hgood).1]; ring
            · simp only [edgeMass, hgood, ↓reduceIte, zero_mul, Finset.sum_const_zero]; positivity
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : A => a ∈ BadA)]
          have hf1 : Finset.univ.filter (fun a : A => a ∈ BadA) = BadA := by ext a; simp
          rw [hf1]
          have hpart1 : ∑ a ∈ BadA, ∑ b : Bool, edgeMass v a b * (max (edgeVal v a b) 1) ^ q ≤
              (2 : ℝ) ^ (-k') * Real.exp (3 * β * (2 : ℝ) ^ (-r') * (q : ℝ) + β * (q : ℝ)) *
                (weightMass (q' v) * (max μ_φ 1) ^ q) := by
            calc _ ≤ ∑ _a ∈ BadA, ((1 / (Fintype.card A : ℝ)) * weightMass (q' v) *
                    Real.exp (3 * β * (2 : ℝ) ^ (-r') * (q : ℝ) + β * (q : ℝ)) * (max μ_φ 1) ^ q) :=
                  Finset.sum_le_sum fun a _ => hbad_a a
              _ = ((BadA.card : ℝ) / (Fintype.card A : ℝ)) *
                    Real.exp (3 * β * (2 : ℝ) ^ (-r') * (q : ℝ) + β * (q : ℝ)) *
                    (weightMass (q' v) * (max μ_φ 1) ^ q) := by
                  rw [Finset.sum_const, nsmul_eq_mul]; ring
              _ ≤ (2 : ℝ) ^ (-k') * Real.exp (3 * β * (2 : ℝ) ^ (-r') * (q : ℝ) + β * (q : ℝ)) *
                    (weightMass (q' v) * (max μ_φ 1) ^ q) := by
                  have hdiv : (BadA.card : ℝ) / (Fintype.card A : ℝ) ≤ (2 : ℝ) ^ (-k') :=
                    (div_le_iff₀ hApos).mpr hBadA_card
                  exact mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right hdiv (Real.exp_pos _).le) (by positivity)
          have hpart2 : ∑ a ∈ Finset.univ.filter (fun a : A => a ∉ BadA),
                ∑ b : Bool, edgeMass v a b * (max (edgeVal v a b) 1) ^ q ≤
              Real.exp (3 * β * (2 : ℝ) ^ (-r') * (q : ℝ)) *
                (weightMass (q' v) * (max μ_φ 1) ^ q) := by
            have hcard_le : ((Finset.univ.filter (fun a : A => a ∉ BadA)).card : ℝ) ≤
                (Fintype.card A : ℝ) := by exact_mod_cast Finset.card_filter_le _ _
            calc _ ≤ ∑ _a ∈ Finset.univ.filter (fun a : A => a ∉ BadA),
                    ((1 / (Fintype.card A : ℝ)) * weightMass (q' v) *
                      Real.exp (3 * β * (2 : ℝ) ^ (-r') * (q : ℝ)) * (max μ_φ 1) ^ q) :=
                  Finset.sum_le_sum fun a ha => hgood_a a (Finset.mem_filter.mp ha).2
              _ = (((Finset.univ.filter (fun a : A => a ∉ BadA)).card : ℝ) / (Fintype.card A : ℝ)) *
                    Real.exp (3 * β * (2 : ℝ) ^ (-r') * (q : ℝ)) *
                    (weightMass (q' v) * (max μ_φ 1) ^ q) := by
                  rw [Finset.sum_const, nsmul_eq_mul]; ring
              _ ≤ 1 * Real.exp (3 * β * (2 : ℝ) ^ (-r') * (q : ℝ)) *
                    (weightMass (q' v) * (max μ_φ 1) ^ q) := by
                  refine mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right ((div_le_one hApos).mpr hcard_le)
                      (Real.exp_pos _).le) (by positivity)
              _ = _ := by ring
          have hcombine : Real.exp (3 * β * (2 : ℝ) ^ (-r') * (q : ℝ)) +
                (2 : ℝ) ^ (-k') * Real.exp (3 * β * (2 : ℝ) ^ (-r') * (q : ℝ) + β * (q : ℝ)) ≤
              Real.exp (3 * β * (2 : ℝ) ^ (-r') * (q : ℝ) +
                (2 : ℝ) ^ (-k') * Real.exp (β * (q : ℝ))) := by
            rw [Real.exp_add (3 * β * (2 : ℝ) ^ (-r') * (q : ℝ)) (β * (q : ℝ)),
              Real.exp_add (3 * β * (2 : ℝ) ^ (-r') * (q : ℝ))]
            have h1 := Real.add_one_le_exp ((2 : ℝ) ^ (-k') * Real.exp (β * (q : ℝ)))
            nlinarith only [h1, Real.exp_pos (3 * β * (2 : ℝ) ^ (-r') * (q : ℝ))]
          calc _ ≤ (Real.exp (3 * β * (2 : ℝ) ^ (-r') * (q : ℝ)) +
                  (2 : ℝ) ^ (-k') * Real.exp (3 * β * (2 : ℝ) ^ (-r') * (q : ℝ) + β * (q : ℝ))) *
                (weightMass (q' v) * (max μ_φ 1) ^ q) := by linarith
            _ ≤ _ := mul_le_mul_of_nonneg_right hcombine (by positivity)
      calc _ ≤ Real.exp (3 * β * (2 : ℝ) ^ (-r') * (q : ℝ) +
              (2 : ℝ) ^ (-k') * Real.exp (β * (q : ℝ))) *
              (Real.exp (2 * (2 : ℝ) ^ (2 * L1 - L2) * (q : ℝ)) *
                (weightMass (Qk v) * (max (avgInner (normLR (Qk v)) φ) 1) ^ q)) :=
            hstep_from_q'.trans (mul_le_mul_of_nonneg_left htrim_pot (Real.exp_pos _).le)
        _ = _ := by rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  calc potential bp M β L1 L2 r' φ q (k + 1) hk
      ≤ ∑ v : Fin W, ∑ a : A, ∑ b : Bool, edgeMass v a b * (max (edgeVal v a b) 1) ^ q := hmerge
    _ ≤ ∑ v : Fin W, Real.exp (2 * (2 : ℝ) ^ (2 * L1 - L2) * (q : ℝ) +
          3 * β * (2 : ℝ) ^ (-r') * (q : ℝ) + (2 : ℝ) ^ (-k') * Real.exp (β * (q : ℝ))) *
          (weightMass (Qk v) * (max (avgInner (normLR (Qk v)) φ) 1) ^ q) :=
        Finset.sum_le_sum fun v _ => hper_v v
    _ = _ := (Finset.mul_sum _ _ _).symm


/-! ### Main theorems: Lemma A.5 (`lem: ts-lem3`) and Next-Bit Unpredictability Companion -/

/-- Any `(k', ℓ')`-`L₂`-extractor with `0 < k'` and `0 ≤ r'` automatically satisfies
`2 * ℓ' ≤ log_2 |X|`. -/
private theorem l2Extractor_two_mul_ell_le_log2 {A X : Type*} [Fintype A] [Fintype X]
    [Nonempty A] [Nonempty X] {M : A → X → ℝ} {k' ℓ' r' : ℝ}
    (hExt : IsL2Extractor M k' ℓ' r') (hk' : 0 < k') (hr' : 0 ≤ r') :
    (2 : ℝ) ^ (2 * ℓ') ≤ (Fintype.card X : ℝ) := by
  classical
  by_contra hlt; push Not at hlt
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hXpos : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos (α := X)
  have hApos : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos (α := A)
  let f : X → ℝ := fun x => if x = x₀ then 1 else 0
  have hf0 : ∀ x, 0 ≤ f x := fun x => by dsimp only [f]; split_ifs <;> norm_num
  have hL1 : avgL1Norm f = 1 / (Fintype.card X : ℝ) := by
    simp only [avgL1Norm_eq_div, f, one_div]
    have h1 : ∀ x : X, |if x = x₀ then (1 : ℝ) else 0| = if x = x₀ then 1 else 0 := fun x => by
      split_ifs <;> norm_num
    simp [h1]
  have hL2 : avgL2Norm f / avgL1Norm f ≤ (2 : ℝ) ^ ℓ' := by
    have h1 : avgL2Norm f = Real.sqrt (1 / (Fintype.card X : ℝ)) := by
      simp [avgL2Norm_eq_sqrt, f]
    rw [h1, hL1, Real.sqrt_div (by norm_num), Real.sqrt_one]
    have hsq : (1 / Real.sqrt (Fintype.card X : ℝ)) / (1 / (Fintype.card X : ℝ)) =
        Real.sqrt (Fintype.card X : ℝ) := by
      have hrt : Real.sqrt (Fintype.card X : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hXpos).ne'
      field_simp
      exact (Real.sq_sqrt hXpos.le).symm
    rw [hsq, Real.sqrt_le_left (by positivity), ← Real.rpow_natCast ((2 : ℝ) ^ ℓ') 2,
      ← Real.rpow_mul (by norm_num), Nat.cast_ofNat, mul_comm ℓ' 2]
    exact hlt.le
  have hbad := hExt.2 f hf0 (by rw [hL1]; positivity) hL2
  have hall : (Finset.univ.filter fun a : A => (2 : ℝ) ^ (-r') ≤ |avgInner (M a) f| / avgL1Norm f) =
      Finset.univ := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    have hin : avgInner (M a) f = M a x₀ / (Fintype.card X : ℝ) := by
      simp [avgInner_eq_div, f]
    have hMa : |M a x₀| = 1 := by rcases hExt.1 a x₀ with h | h <;> simp [h]
    rw [hin, hL1, abs_div, abs_of_pos hXpos, hMa, div_self (by positivity)]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
  rw [hall, Finset.card_univ] at hbad
  have h2k_lt1 : (2 : ℝ) ^ (-k') < 1 := by
    rw [← Real.rpow_zero (2 : ℝ)]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  nlinarith

/-- Final deduction of both learning and next-bit upper bounds from layer-`m` truncation bounds. -/
private theorem bp_trunc_final_bounds {A X : Type*} [Fintype A] [Fintype X] [Nonempty A]
    [Nonempty X] {m W : ℕ} (bp : LearningBP A m W) (M : A → X → ℝ) {k' ℓ' r' β L1 L2 r : ℝ}
    (hExt : IsL2Extractor M k' ℓ' r') (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hX_ge : (2 : ℝ) ^ (2 * ℓ') ≤ (Fintype.card X : ℝ))
    (hk'_r : r ≤ k') (hr'_r : r ≤ r') (hL1_le : L1 ≤ ℓ') (hL1_sub : L1 - ℓ' ≤ -r)
    (hsig_final : (∑ u : Fin W,
      @ite ℝ (IsSigVertex L1 (bpTruncDist bp M β L1 L2 r' m le_rfl u)) (Classical.propDecidable _)
        (weightMass (bpTruncDist bp M β L1 L2 r' m le_rfl u)) 0) ≤ 3 * (2 : ℝ) ^ (-r))
    (hdrop_total : 1 - (∑ v : Fin W, weightMass (bpTruncDist bp M β L1 L2 r' m le_rfl v)) ≤
      5 * (2 : ℝ) ^ (-r)) :
    (∀ guess : Fin W → X, bpLearningSuccess bp M β guess ≤ 10 * (2 : ℝ) ^ (-r)) ∧
    (∀ pred : Fin W → A → Bool, bpNextBitSuccess bp M β pred ≤ 1 / 2 + 10 * (2 : ℝ) ^ (-r)) := by
  classical
  have hM := hExt.1
  have hXpos : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos (α := X)
  have hApos : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos (α := A)
  have hfull_tot : ∑ v : Fin W, ∑ x : X, bpFullDist bp M β m le_rfl v x = 1 :=
    bpFullDist_total_mass bp M β
  set Qm := bpTruncDist bp M β L1 L2 r' m le_rfl
  have hQm_le : ∀ v x, 0 ≤ Qm v x ∧ Qm v x ≤ bpFullDist bp M β m le_rfl v x :=
    bpTruncDist_nonneg_le_full bp M hM hβ0.le hβ1 L1 L2 r' m le_rfl
  have hQm_tot_le : ∑ v : Fin W, weightMass (Qm v) ≤ 1 := by
    calc ∑ v : Fin W, weightMass (Qm v)
        ≤ ∑ v : Fin W, ∑ x : X, bpFullDist bp M β m le_rfl v x :=
          Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun x _ => (hQm_le v x).2
      _ = 1 := hfull_tot
  constructor
  · intro guess
    have hdiff_le : ∑ v : Fin W, (bpFullDist bp M β m le_rfl v (guess v) - Qm v (guess v)) ≤
        1 - ∑ v : Fin W, weightMass (Qm v) := by
      rw [← hfull_tot, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun v _ => ?_
      rw [weightMass_eq_sum, ← Finset.sum_sub_distrib]
      exact Finset.single_le_sum (fun x _ => sub_nonneg.mpr (hQm_le v x).2)
        (Finset.mem_univ (guess v))
    have hQm_guess : ∑ v : Fin W, Qm v (guess v) ≤
        (∑ v : Fin W, if IsSigVertex L1 (Qm v) then weightMass (Qm v) else 0) +
          (2 : ℝ) ^ (-r) * ∑ v : Fin W, weightMass (Qm v) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun v _ => ?_
      by_cases hsig : IsSigVertex L1 (Qm v)
      · simp only [hsig, ↓reduceIte]
        have h1 : Qm v (guess v) ≤ weightMass (Qm v) :=
          Finset.single_le_sum (fun x _ => (hQm_le v x).1) (Finset.mem_univ (guess v))
        have h2 : 0 ≤ (2 : ℝ) ^ (-r) * weightMass (Qm v) :=
          mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ => (hQm_le v x).1)
        linarith
      · simp only [hsig, ↓reduceIte, zero_add]
        by_cases hm0 : weightMass (Qm v) = 0
        · have hq0 : Qm v (guess v) = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => (hQm_le v x).1)).mp hm0 _
              (Finset.mem_univ _)
          rw [hq0, hm0, mul_zero]
        · have hmv_pos : 0 < weightMass (Qm v) :=
            lt_of_le_of_ne (Finset.sum_nonneg fun x _ => (hQm_le v x).1) (Ne.symm hm0)
          have hL2_lt : avgL2Norm (normLR (Qm v)) < (2 : ℝ) ^ L1 := not_le.mp hsig
          have hsq : (normLR (Qm v) (guess v)) ^ 2 / (Fintype.card X : ℝ) ≤ (2 : ℝ) ^ (2 * L1) := by
            have h1 : (avgL2Norm (normLR (Qm v))) ^ 2 ≤ ((2 : ℝ) ^ L1) ^ 2 :=
              pow_le_pow_left₀ (Real.sqrt_nonneg _) hL2_lt.le 2
            rw [avgL2Norm_sq, ← Real.rpow_natCast ((2 : ℝ) ^ L1) 2,
              ← Real.rpow_mul (by norm_num), Nat.cast_ofNat, mul_comm L1 2] at h1
            exact (div_le_div_of_nonneg_right
              (Finset.single_le_sum (fun x _ => sq_nonneg _) (Finset.mem_univ (guess v)))
              hXpos.le).trans h1
          have hlr_le : normLR (Qm v) (guess v) ≤
              (2 : ℝ) ^ L1 * Real.sqrt (Fintype.card X : ℝ) := by
            have hsq2 : (normLR (Qm v) (guess v)) ^ 2 ≤
                ((2 : ℝ) ^ L1 * Real.sqrt (Fintype.card X : ℝ)) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt hXpos.le, ← Real.rpow_natCast ((2 : ℝ) ^ L1) 2,
                ← Real.rpow_mul (by norm_num), Nat.cast_ofNat, mul_comm L1 2]
              exact (div_le_iff₀ hXpos).mp hsq
            exact le_of_sq_le_sq hsq2 (by positivity)
          have hdiv_rt : (2 : ℝ) ^ L1 / Real.sqrt (Fintype.card X : ℝ) ≤ (2 : ℝ) ^ (-r) := by
            have hrt_ge : (2 : ℝ) ^ ℓ' ≤ Real.sqrt (Fintype.card X : ℝ) := by
              rw [Real.le_sqrt (by positivity) hXpos.le, ← Real.rpow_natCast ((2 : ℝ) ^ ℓ') 2,
                ← Real.rpow_mul (by norm_num), Nat.cast_ofNat, mul_comm ℓ' 2]
              exact hX_ge
            calc (2 : ℝ) ^ L1 / Real.sqrt (Fintype.card X : ℝ)
                ≤ (2 : ℝ) ^ L1 / (2 : ℝ) ^ ℓ' :=
                  div_le_div_of_nonneg_left (by positivity) (by positivity) hrt_ge
              _ = (2 : ℝ) ^ (L1 - ℓ') := (Real.rpow_sub (by norm_num) L1 ℓ').symm
              _ ≤ (2 : ℝ) ^ (-r) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hL1_sub
          have hq_eq : Qm v (guess v) =
              (normLR (Qm v) (guess v) / (Fintype.card X : ℝ)) * weightMass (Qm v) := by
            simp only [normLR_eq_ite, hm0, ↓reduceIte]; field_simp
          rw [hq_eq]
          refine mul_le_mul_of_nonneg_right ?_ hmv_pos.le
          calc normLR (Qm v) (guess v) / (Fintype.card X : ℝ)
              ≤ ((2 : ℝ) ^ L1 * Real.sqrt (Fintype.card X : ℝ)) / (Fintype.card X : ℝ) :=
                div_le_div_of_nonneg_right hlr_le hXpos.le
            _ = (2 : ℝ) ^ L1 / Real.sqrt (Fintype.card X : ℝ) := by
                have hrt_ne : Real.sqrt (Fintype.card X : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hXpos).ne'
                field_simp; exact Real.sq_sqrt hXpos.le
            _ ≤ (2 : ℝ) ^ (-r) := hdiv_rt
    have htot_eq : bpLearningSuccess bp M β guess =
        (∑ v : Fin W, (bpFullDist bp M β m le_rfl v (guess v) - Qm v (guess v))) +
          ∑ v : Fin W, Qm v (guess v) := by
      rw [bpLearningSuccess_eq_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun v _ => by ring
    have hmul1 : (2 : ℝ) ^ (-r) * ∑ v : Fin W, weightMass (Qm v) ≤ (2 : ℝ) ^ (-r) :=
      (mul_le_mul_of_nonneg_left hQm_tot_le (by positivity)).trans (le_of_eq (mul_one _))
    linarith
  · intro pred
    have hdiff_nb : ∑ v : Fin W, ∑ a : A, (1 / (Fintype.card A : ℝ)) *
          ∑ x : X, (bpFullDist bp M β m le_rfl v x - Qm v x) * noisyBitProb M β a x (pred v a) ≤
        1 - ∑ v : Fin W, weightMass (Qm v) := by
      calc _ ≤ ∑ v : Fin W, ∑ a : A, (1 / (Fintype.card A : ℝ)) *
              ∑ x : X, (bpFullDist bp M β m le_rfl v x - Qm v x) * 1 := by
            refine Finset.sum_le_sum fun v _ => Finset.sum_le_sum fun a _ =>
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ =>
                mul_le_mul_of_nonneg_left (noisyBitProb_le_one hM hβ0.le hβ1 a x _)
                  (sub_nonneg.mpr (hQm_le v x).2)) (by positivity)
        _ = 1 - ∑ v : Fin W, weightMass (Qm v) := by
            simp only [mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            have h1 : ∀ v : Fin W, (Fintype.card A : ℝ) * (1 / (Fintype.card A : ℝ) *
                  ∑ x : X, (bpFullDist bp M β m le_rfl v x - Qm v x)) =
                (∑ x : X, bpFullDist bp M β m le_rfl v x) - weightMass (Qm v) := fun v => by
              rw [Finset.sum_sub_distrib, weightMass_eq_sum]; field_simp
            simp_rw [h1, Finset.sum_sub_distrib, hfull_tot]
    have hQm_nb : ∑ v : Fin W, ∑ a : A, (1 / (Fintype.card A : ℝ)) *
          ∑ x : X, Qm v x * noisyBitProb M β a x (pred v a) ≤
        (1 / 2 : ℝ) * (∑ v : Fin W, weightMass (Qm v)) +
        (∑ v : Fin W, if IsSigVertex L1 (Qm v) then weightMass (Qm v) else 0) +
        ((2 : ℝ) ^ (-k') + (2 : ℝ) ^ (-r')) * (∑ v : Fin W, weightMass (Qm v)) := by
      have hper_v : ∀ v : Fin W,
          ∑ a : A, (1 / (Fintype.card A : ℝ)) * ∑ x : X, Qm v x * noisyBitProb M β a x (pred v a) ≤
          (1 / 2 : ℝ) * weightMass (Qm v) +
          (if IsSigVertex L1 (Qm v) then weightMass (Qm v) else 0) +
          ((2 : ℝ) ^ (-k') + (2 : ℝ) ^ (-r')) * weightMass (Qm v) := by
        intro v
        have hmv_nn : 0 ≤ weightMass (Qm v) := Finset.sum_nonneg fun x _ => (hQm_le v x).1
        by_cases hsig : IsSigVertex L1 (Qm v)
        · simp only [hsig, ↓reduceIte]
          have hle1 : ∑ a : A, (1 / (Fintype.card A : ℝ)) *
                ∑ x : X, Qm v x * noisyBitProb M β a x (pred v a) ≤ weightMass (Qm v) := by
            calc _ ≤ ∑ _a : A, (1 / (Fintype.card A : ℝ)) * ∑ x : X, Qm v x * 1 :=
                  Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
                    (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
                      (noisyBitProb_le_one hM hβ0.le hβ1 a x _) (hQm_le v x).1) (by positivity)
              _ = weightMass (Qm v) := by
                  simp only [mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
                  rw [weightMass_eq_sum]; field_simp
          have hnn : 0 ≤ ((2 : ℝ) ^ (-k') + (2 : ℝ) ^ (-r')) * weightMass (Qm v) := by positivity
          linarith
        · simp only [hsig, ↓reduceIte, add_zero]
          by_cases hm0 : weightMass (Qm v) = 0
          · have hq0 : ∀ x, Qm v x = 0 := fun x =>
              (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => (hQm_le v y).1)).mp hm0 x
                (Finset.mem_univ x)
            simp [hm0, hq0]
          · have hmv_pos : 0 < weightMass (Qm v) := lt_of_le_of_ne hmv_nn (Ne.symm hm0)
            have hL2_v : avgL2Norm (normLR (Qm v)) / avgL1Norm (normLR (Qm v)) ≤ (2 : ℝ) ^ ℓ' := by
              rw [avgL1Norm_normLR (fun x => (hQm_le v x).1) hmv_pos, div_one]
              exact (not_le.mp hsig).le.trans
                (Real.rpow_le_rpow_of_exponent_le (by norm_num) hL1_le)
            let BadV : Finset A := Finset.univ.filter fun a => IsBadQuery M r' (Qm v) a
            have hBadV : (BadV.card : ℝ) ≤ (2 : ℝ) ^ (-k') * (Fintype.card A : ℝ) := by
              have h1 := hExt.2 (normLR (Qm v)) (normLR_nonneg fun x => (hQm_le v x).1)
                (by rw [avgL1Norm_normLR (fun x => (hQm_le v x).1) hmv_pos]; norm_num) hL2_v
              have hcard_eq : BadV = Finset.univ.filter fun a =>
                  (2 : ℝ) ^ (-r') ≤
                    |avgInner (M a) (normLR (Qm v))| / avgL1Norm (normLR (Qm v)) := by
                ext a
                rw [Finset.mem_filter, Finset.mem_filter]
                simp [isBadQuery_iff, avgL1Norm_normLR (fun x => (hQm_le v x).1) hmv_pos]
              rw [hcard_eq]; exact h1
            have hexp_a : ∀ a : A, ∑ x : X, Qm v x * noisyBitProb M β a x (pred v a) ≤
                (1 / 2 : ℝ) * weightMass (Qm v) +
                  (if a ∈ BadV then 1 else (2 : ℝ) ^ (-r')) * weightMass (Qm v) := by
              intro a
              have hrew : ∑ x : X, Qm v x * noisyBitProb M β a x (pred v a) =
                  (1 / 2 : ℝ) * weightMass (Qm v) + (β / 2) * paritySign (pred v a) *
                    avgInner (M a) (normLR (Qm v)) * weightMass (Qm v) := by
                rw [avgInner_normLR hm0]
                have ht : ∀ x : X, Qm v x * noisyBitProb M β a x (pred v a) =
                    (1 / 2 : ℝ) * Qm v x + (β / 2) * paritySign (pred v a) * (M a x * Qm v x) :=
                  fun x => by rw [noisyBitProb_eq_div]; ring
                simp_rw [ht, Finset.sum_add_distrib, ← Finset.mul_sum]
                have hsum_ne : (∑ x : X, Qm v x) ≠ 0 := hm0
                rw [weightMass_eq_sum]; field_simp
              rw [hrew]
              have habs_term : (β / 2) * paritySign (pred v a) * avgInner (M a) (normLR (Qm v)) ≤
                  |avgInner (M a) (normLR (Qm v))| := by
                have hps : |paritySign (pred v a)| = 1 := abs_paritySign (pred v a)
                calc _ ≤ |(β / 2) * paritySign (pred v a) * avgInner (M a) (normLR (Qm v))| :=
                      le_abs_self _
                  _ = (β / 2) * |avgInner (M a) (normLR (Qm v))| := by
                      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity), hps, mul_one]
                  _ ≤ 1 * |avgInner (M a) (normLR (Qm v))| :=
                      mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
                  _ = _ := one_mul _
              have hbound_a : |avgInner (M a) (normLR (Qm v))| ≤
                  if a ∈ BadV then 1 else (2 : ℝ) ^ (-r') := by
                by_cases ha : a ∈ BadV
                · simp only [ha, ↓reduceIte]
                  rw [avgInner_normLR hm0, abs_div, abs_of_pos hmv_pos, div_le_one hmv_pos]
                  refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
                  calc ∑ x : X, |M a x * Qm v x| = ∑ x : X, Qm v x := by
                        refine Finset.sum_congr rfl fun x _ => ?_
                        have hMa : |M a x| = 1 := by rcases hM a x with h | h <;> simp [h]
                        rw [abs_mul, hMa, one_mul, abs_of_nonneg (hQm_le v x).1]
                    _ = weightMass (Qm v) := rfl
                · simp only [ha, ↓reduceIte]
                  have hnot : ¬ IsBadQuery M r' (Qm v) a := fun hb =>
                    ha (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hb⟩)
                  exact (not_le.mp hnot).le
              linarith [mul_le_mul_of_nonneg_right (habs_term.trans hbound_a) hmv_pos.le]
            calc _ ≤ ∑ a : A, (1 / (Fintype.card A : ℝ)) * ((1 / 2 : ℝ) * weightMass (Qm v) +
                    (if a ∈ BadV then 1 else (2 : ℝ) ^ (-r')) * weightMass (Qm v)) :=
                  Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hexp_a a) (by positivity)
              _ = (1 / 2 : ℝ) * weightMass (Qm v) +
                    ((∑ a : A, if a ∈ BadV then (1 : ℝ) else (2 : ℝ) ^ (-r')) /
                      (Fintype.card A : ℝ)) * weightMass (Qm v) := by
                  have ht : ∀ a : A, (1 / (Fintype.card A : ℝ)) *
                        ((1 / 2 : ℝ) * weightMass (Qm v) +
                          (if a ∈ BadV then 1 else (2 : ℝ) ^ (-r')) * weightMass (Qm v)) =
                      (1 / (Fintype.card A : ℝ)) * ((1 / 2 : ℝ) * weightMass (Qm v)) +
                        ((if a ∈ BadV then (1 : ℝ) else (2 : ℝ) ^ (-r')) / (Fintype.card A : ℝ)) *
                          weightMass (Qm v) := fun a => by ring
                  simp_rw [ht, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
                    nsmul_eq_mul, ← Finset.sum_mul, ← Finset.sum_div]
                  field_simp
              _ ≤ (1 / 2 : ℝ) * weightMass (Qm v) +
                    ((2 : ℝ) ^ (-k') + (2 : ℝ) ^ (-r')) * weightMass (Qm v) := by
                  refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ hmv_pos.le)
                  have hsum_a : ∑ a : A, (if a ∈ BadV then (1 : ℝ) else (2 : ℝ) ^ (-r')) ≤
                      (BadV.card : ℝ) + (Fintype.card A : ℝ) * (2 : ℝ) ^ (-r') := by
                    calc _ ≤ ∑ a : A, ((if a ∈ BadV then (1 : ℝ) else 0) + (2 : ℝ) ^ (-r')) :=
                          Finset.sum_le_sum fun a _ => by
                            split_ifs <;> linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (-r') by positivity]
                      _ = (BadV.card : ℝ) + (Fintype.card A : ℝ) * (2 : ℝ) ^ (-r') := by
                          rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
                            Finset.sum_const, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
                            nsmul_eq_mul, mul_one]
                  rw [div_le_iff₀ hApos]; linarith
      calc _ ≤ ∑ v : Fin W, ((1 / 2 : ℝ) * weightMass (Qm v) +
              (if IsSigVertex L1 (Qm v) then weightMass (Qm v) else 0) +
              ((2 : ℝ) ^ (-k') + (2 : ℝ) ^ (-r')) * weightMass (Qm v)) :=
            Finset.sum_le_sum fun v _ => hper_v v
        _ = _ := by simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    have htot_nb : bpNextBitSuccess bp M β pred =
        (∑ v : Fin W, ∑ a : A, (1 / (Fintype.card A : ℝ)) *
          ∑ x : X, (bpFullDist bp M β m le_rfl v x - Qm v x) * noisyBitProb M β a x (pred v a)) +
        (∑ v : Fin W, ∑ a : A, (1 / (Fintype.card A : ℝ)) *
          ∑ x : X, Qm v x * noisyBitProb M β a x (pred v a)) := by
      rw [bpNextBitSuccess_eq_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← mul_add, ← Finset.sum_add_distrib]
      congr 1; exact Finset.sum_congr rfl fun x _ => by ring
    have hk'_le : (2 : ℝ) ^ (-k') ≤ (2 : ℝ) ^ (-r) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hr'_le : (2 : ℝ) ^ (-r') ≤ (2 : ℝ) ^ (-r) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hsum_Qm_nn : 0 ≤ ∑ v : Fin W, weightMass (Qm v) :=
      Finset.sum_nonneg fun v _ => Finset.sum_nonneg fun x _ => (hQm_le v x).1
    have hmul_kr : ((2 : ℝ) ^ (-k') + (2 : ℝ) ^ (-r')) * (∑ v : Fin W, weightMass (Qm v)) ≤
        2 * (2 : ℝ) ^ (-r) := by
      have hkr : (2 : ℝ) ^ (-k') + (2 : ℝ) ^ (-r') ≤ 2 * (2 : ℝ) ^ (-r) := by linarith
      exact (mul_le_mul hkr hQm_tot_le hsum_Qm_nn (by positivity)).trans (le_of_eq (mul_one _))
    linarith

/-- Small-bias regime (`β ≤ 2^{-1.5 * r'}`) of `l2Extractor_bp_learning_and_nextBit_bound`. -/
private theorem bp_small_beta_regime {A X : Type*} [Fintype A] [Fintype X] [Nonempty A]
    [Nonempty X] {M : A → X → ℝ} {k' ℓ' r' γ β r : ℝ} (hExt : IsL2Extractor M k' ℓ' r')
    (hγ_pos : 0 < γ) (_hγ_hi : γ ≤ 1) (hℓ'_big : 200 ≤ ℓ') (hr'_big : 200 ≤ r')
    (hβ0 : 0 < β) (hβ1 : β ≤ 1) (hr_r' : r ≤ r' / 2) (hr_ℓ' : r ≤ (1 - γ) * ℓ' / 2 - 1)
    (hX_ge : (2 : ℝ) ^ (2 * ℓ') ≤ (Fintype.card X : ℝ))
    {m W : ℕ} (bp : LearningBP A m W) (hm : (m : ℝ) ≤ (2 : ℝ) ^ r)
    (hβ_small : β ≤ (2 : ℝ) ^ (-(3 / 2 : ℝ) * r')) :
    (∀ guess : Fin W → X, bpLearningSuccess bp M β guess ≤ 10 * (2 : ℝ) ^ (-r)) ∧
    (∀ pred : Fin W → A → Bool, bpNextBitSuccess bp M β pred ≤ 1 / 2 + 10 * (2 : ℝ) ^ (-r)) := by
  obtain ⟨hlearn, hnb⟩ := bp_small_beta_bounds bp M hExt.1 hβ0.le hβ1
  have h2r_inv_le : (2 : ℝ) ^ (-(3 / 2 : ℝ) * r') ≤ (2 : ℝ) ^ (-r) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  constructor
  · intro guess
    refine (hlearn guess).trans ?_
    have h1X : 1 / (Fintype.card X : ℝ) ≤ (2 : ℝ) ^ (-r) := by
      rw [one_div, Real.rpow_neg (by norm_num)]
      have hr_le_2ell : r ≤ 2 * ℓ' := by
        have h1 : (1 - γ) * ℓ' ≤ ℓ' := mul_le_of_le_one_left (by linarith) (by linarith)
        linarith
      exact inv_anti₀ (by positivity)
        ((Real.rpow_le_rpow_of_exponent_le (by norm_num) hr_le_2ell).trans hX_ge)
    have hmb2 : (m : ℝ) * β ^ 2 ≤ (2 : ℝ) ^ (-(5 / 2 : ℝ) * r') := by
      have hm2 : (m : ℝ) ≤ (2 : ℝ) ^ (r' / 2) :=
        hm.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hr_r')
      have hb2 : β ^ 2 ≤ (2 : ℝ) ^ (-(3 : ℝ) * r') := by
        calc β ^ 2 ≤ ((2 : ℝ) ^ (-(3 / 2 : ℝ) * r')) ^ 2 := pow_le_pow_left₀ hβ0.le hβ_small 2
          _ = (2 : ℝ) ^ (-(3 : ℝ) * r') := by
              rw [← Real.rpow_natCast ((2 : ℝ) ^ _) 2, ← Real.rpow_mul (by norm_num)]; congr 1; ring
      calc (m : ℝ) * β ^ 2 ≤ (2 : ℝ) ^ (r' / 2) * (2 : ℝ) ^ (-(3 : ℝ) * r') :=
            mul_le_mul hm2 hb2 (sq_nonneg β) (by positivity)
        _ = (2 : ℝ) ^ (-(5 / 2 : ℝ) * r') := by rw [← Real.rpow_add (by norm_num)]; congr 1; ring
    have hmb2_le1 : (m : ℝ) * β ^ 2 ≤ 1 :=
      hmb2.trans (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith))
    have hpow_sub : (1 + β ^ 2) ^ m - 1 ≤ 2 * ((m : ℝ) * β ^ 2) := by
      have h1 : (1 + β ^ 2) ^ m ≤ Real.exp ((m : ℝ) * β ^ 2) :=
        (pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (β ^ 2)]) m).trans_eq
          (Real.exp_nat_mul _ _).symm
      set t := (m : ℝ) * β ^ 2
      have ht0 : 0 ≤ t := by positivity
      have hcv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
        (show 0 ≤ 1 - t by linarith) ht0 (by ring)
      simp only [smul_eq_mul, mul_zero, zero_add, mul_one, Real.exp_zero] at hcv
      have he : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      nlinarith only [h1, hcv, he, ht0]
    have hsqrt_le : Real.sqrt ((1 + β ^ 2) ^ m - 1) ≤ 2 * (2 : ℝ) ^ (-r) := by
      rw [Real.sqrt_le_left (by positivity)]
      calc (1 + β ^ 2) ^ m - 1 ≤ 2 * (2 : ℝ) ^ (-(5 / 2 : ℝ) * r') := by linarith
        _ ≤ 4 * ((2 : ℝ) ^ (-r)) ^ 2 := by
            rw [← Real.rpow_natCast ((2 : ℝ) ^ (-r)) 2, ← Real.rpow_mul (by norm_num)]
            have hle : (2 : ℝ) ^ (-(5 / 2 : ℝ) * r') ≤ (2 : ℝ) ^ (-r * (2 : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
            linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (-r * (2 : ℝ)) by positivity]
        _ = (2 * (2 : ℝ) ^ (-r)) ^ 2 := by ring
    linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (-r) by positivity]
  · intro pred
    refine (hnb pred).trans ?_
    have h1 : β / 2 ≤ (2 : ℝ) ^ (-r) := by linarith [hβ_small.trans h2r_inv_le, hβ0]
    linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (-r) by positivity]

/-- **Core finite theorem unifying Lemma A.5 (`lem: ts-lem3`, `appendix.tex:23-28`) and next-bit
unpredictability (`appendix.tex:39`)**:
for any `(k', ℓ')`-`L₂`-extractor `M : A × X → {-1, 1}` with error `2^{-r'}`,
any `1/100 ≤ c ≤ ln(2)/3`, any `γ` with `3 c / ln(2) ≤ γ² ≤ 1` (`0 < γ ≤ 1`), sufficiently large
`k', ℓ', r' ≥ 200`, `r := min (r' / 2) (min ((1 - γ) * k' / 2) ((1 - γ) * ℓ' / 2 - 1))`, and any
branching program of length `m ≤ 2^r` and width `W ≤ 2^{c k' ℓ' / β}` (`0 < β ≤ 1`), BOTH:
1. every learning output rule `guess : Fin W → X` has success probability `≤ 10 * 2^{-r}`, AND
2. every next-bit predictor `pred : Fin W → A → Bool` has success probability
   `≤ 1/2 + 10 * 2^{-r}`. -/
theorem l2Extractor_bp_learning_and_nextBit_bound {A X : Type*} [Fintype A] [Fintype X]
    [Nonempty A] [Nonempty X] {M : A → X → ℝ} {k' ℓ' r' c γ β : ℝ}
    (hExt : IsL2Extractor M k' ℓ' r')
    (hc_lo : 1 / 100 ≤ c) (_hc_hi : c ≤ Real.log 2 / 3)
    (hγ_pos : 0 < γ) (hγ_lo : 3 * c / Real.log 2 ≤ γ ^ 2) (hγ_hi : γ ≤ 1)
    (hk'_big : 200 ≤ k') (hℓ'_big : 200 ≤ ℓ') (hr'_big : 200 ≤ r')
    (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    {m W : ℕ} (bp : LearningBP A m W)
    (hm : (m : ℝ) ≤ (2 : ℝ) ^ (min (r' / 2) (min ((1 - γ) * k' / 2) ((1 - γ) * ℓ' / 2 - 1))))
    (hW : (W : ℝ) ≤ (2 : ℝ) ^ (c * k' * ℓ' / β)) :
    let r := min (r' / 2) (min ((1 - γ) * k' / 2) ((1 - γ) * ℓ' / 2 - 1))
    (∀ guess : Fin W → X, bpLearningSuccess bp M β guess ≤ 10 * (2 : ℝ) ^ (-r)) ∧
    (∀ pred : Fin W → A → Bool, bpNextBitSuccess bp M β pred ≤ 1 / 2 + 10 * (2 : ℝ) ^ (-r)) := by
  classical
  intro r
  have hr_r' : r ≤ r' / 2 := min_le_left _ _
  have hr_k' : r ≤ (1 - γ) * k' / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hr_ℓ' : r ≤ (1 - γ) * ℓ' / 2 - 1 := (min_le_right _ _).trans (min_le_right _ _)
  have hM := hExt.1
  have hXpos : (0 : ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos (α := X)
  have hApos : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos (α := A)
  have hX_ge : (2 : ℝ) ^ (2 * ℓ') ≤ (Fintype.card X : ℝ) :=
    l2Extractor_two_mul_ell_le_log2 hExt (by linarith) (by linarith)
  by_cases hβ_small : β ≤ (2 : ℝ) ^ (-(3 / 2 : ℝ) * r')
  · exact bp_small_beta_regime hExt hγ_pos hγ_hi hℓ'_big hr'_big hβ0 hβ1 hr_r' hr_ℓ' hX_ge bp hm
      hβ_small
  · push Not at hβ_small
    by_cases hr_le0 : r ≤ 0
    · have h2r_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (-r) := Real.one_le_rpow (by norm_num) (by linarith)
      obtain ⟨_, hnb⟩ := bp_small_beta_bounds bp M hM hβ0.le hβ1
      refine ⟨fun guess => ?_, fun pred => (hnb pred).trans (by linarith)⟩
      have hP_le1 : bpLearningSuccess bp M β guess ≤ 1 := by
        have hP_nn : ∀ v x, 0 ≤ bpFullDist bp M β m le_rfl v x := fun v x =>
          (bpTruncDist_nonneg_le_full bp M hM hβ0.le hβ1 0 0 0 m le_rfl v x).1.trans
            (bpTruncDist_nonneg_le_full bp M hM hβ0.le hβ1 0 0 0 m le_rfl v x).2
        calc bpLearningSuccess bp M β guess
            ≤ ∑ v : Fin W, ∑ x : X, bpFullDist bp M β m le_rfl v x :=
              Finset.sum_le_sum fun v _ =>
                Finset.single_le_sum (fun x _ => hP_nn v x) (Finset.mem_univ (guess v))
          _ = 1 := bpFullDist_total_mass bp M β
      linarith
    · push Not at hr_le0
      -- Now `r > 0` (so `γ < 1`, `(1 - γ) k' > 0`, `(1 - γ) ℓ' > 2`).
      set L1 : ℝ := (γ / 3) * ℓ' - 2
      set L2 : ℝ := (1 - γ / 3) * ℓ' - 4
      have hsumL : L1 + L2 + 6 ≤ ℓ' := by dsimp only [L1, L2]; ring_nf; exact le_rfl
      have hL1_le : L1 + 1 ≤ ℓ' := by
        have h1 : (γ / 3) * ℓ' ≤ ℓ' := mul_le_of_le_one_left (by linarith) (by linarith)
        dsimp only [L1]; linarith
      have hdiffL : L2 - 2 * L1 = (1 - γ) * ℓ' := by dsimp only [L1, L2]; ring
      have hgapL : 2 * L1 - L2 ≤ -(2 * r + 2) := by linarith
      have hgap4 : (2 : ℝ) ^ (2 * L1 - L2) ≤ 1 / 4 := by
        have h1 : (2 : ℝ) ^ (2 * L1 - L2) ≤ (2 : ℝ) ^ (-2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        exact h1.trans (by norm_num)
      have hgap2 : (2 : ℝ) ^ (2 * L1 - L2) ≤ 1 / 2 := hgap4.trans (by norm_num)
      -- Choose integer exponent `q = ⌊γ * k' * ln 2 / β⌋`.
      have hlog2_lo : (69 / 100 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hlog2_hi : Real.log 2 < 7 / 10 := by linarith [Real.log_two_lt_d9]
      have hγ_ge : (1 / 5 : ℝ) ≤ γ := by
        have h1 : (1 / 25 : ℝ) ≤ γ ^ 2 := by
          have : 3 * (1 / 100 : ℝ) / (7 / 10 : ℝ) ≤ 3 * c / Real.log 2 :=
            div_le_div₀ (by positivity) (by linarith) (by linarith) hlog2_hi.le
          linarith
        nlinarith only [h1, hγ_pos, sq_nonneg (γ - 1 / 5)]
      set q : ℕ := Nat.floor (γ * k' * Real.log 2 / β)
      have hq_le : (q : ℝ) ≤ γ * k' * Real.log 2 / β := Nat.floor_le (by positivity)
      have hq_ge : γ * k' * Real.log 2 / β - 1 ≤ (q : ℝ) := (Nat.sub_one_lt_floor _).le
      have hβq_le : β * (q : ℝ) ≤ γ * k' * Real.log 2 :=
        (le_div_iff₀ hβ0).mp hq_le |> fun h => by linarith
      have hq_ratio_ge : (7 / 8 : ℝ) * (γ * k' * Real.log 2 / β) ≤ (q : ℝ) := by
        have hbig : (8 : ℝ) ≤ γ * k' * Real.log 2 / β := by
          rw [le_div_iff₀ hβ0]
          have h1 : (8 : ℝ) ≤ γ * k' * Real.log 2 := by
            have hγk : (40 : ℝ) ≤ γ * k' := by nlinarith only [hγ_ge, hk'_big]
            nlinarith only [hγk, hlog2_lo]
          nlinarith only [h1, hβ1, hβ0]
        linarith
      -- Bound the per-step growth rate `Δ` of `potential` and multiply by `m`.
      set Δ : ℝ := 2 * (2 : ℝ) ^ (2 * L1 - L2) * (q : ℝ) +
        3 * β * (2 : ℝ) ^ (-r') * (q : ℝ) + (2 : ℝ) ^ (-k') * Real.exp (β * (q : ℝ))
      have hm_gap_le : (m : ℝ) * (2 : ℝ) ^ (2 * L1 - L2) ≤ (1 / 4 : ℝ) * (2 : ℝ) ^ (-r) := by
        calc (m : ℝ) * (2 : ℝ) ^ (2 * L1 - L2)
            ≤ (2 : ℝ) ^ r * (2 : ℝ) ^ (-(2 * r + 2)) :=
              mul_le_mul hm (Real.rpow_le_rpow_of_exponent_le (by norm_num) hgapL)
                (by positivity) (by positivity)
          _ = (2 : ℝ) ^ (-2 + -r) := by rw [← Real.rpow_add (by norm_num)]; congr 1; ring
          _ = (1 / 4 : ℝ) * (2 : ℝ) ^ (-r) := by rw [Real.rpow_add (by norm_num)]; norm_num
      have hmΔ_le : (m : ℝ) * Δ ≤ 1 + (1 / 2 + 1 / 200 : ℝ) * (q : ℝ) := by
        have hterm1 : (m : ℝ) * (2 * (2 : ℝ) ^ (2 * L1 - L2) * (q : ℝ)) ≤
            (1 / 2 : ℝ) * (q : ℝ) := by
          have h2r1 : (2 : ℝ) ^ (-r) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
          have h1 : 2 * ((m : ℝ) * (2 : ℝ) ^ (2 * L1 - L2)) ≤ 1 / 2 := by linarith
          have : (m : ℝ) * (2 * (2 : ℝ) ^ (2 * L1 - L2) * (q : ℝ)) =
              (2 * ((m : ℝ) * (2 : ℝ) ^ (2 * L1 - L2))) * (q : ℝ) := by ring
          rw [this]; exact mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg q)
        have hterm2 : (m : ℝ) * (3 * β * (2 : ℝ) ^ (-r') * (q : ℝ)) ≤ (1 / 200 : ℝ) * (q : ℝ) := by
          have h1 : (m : ℝ) * (2 : ℝ) ^ (-r') ≤ (2 : ℝ) ^ (-(r' / 2)) := by
            calc (m : ℝ) * (2 : ℝ) ^ (-r')
                ≤ (2 : ℝ) ^ (r' / 2) * (2 : ℝ) ^ (-r') :=
                  mul_le_mul_of_nonneg_right
                    (hm.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hr_r'))
                    (by positivity)
              _ = (2 : ℝ) ^ (-(r' / 2)) := by rw [← Real.rpow_add (by norm_num)]; congr 1; ring
          have h2 : (2 : ℝ) ^ (-(r' / 2)) ≤ (2 : ℝ) ^ (-10 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          have h3 : 3 * β * ((m : ℝ) * (2 : ℝ) ^ (-r')) ≤ 1 / 200 := by
            have h210 : (2 : ℝ) ^ (-10 : ℝ) = 1 / 1024 := by
              rw [show (-10 : ℝ) = -((10 : ℕ) : ℝ) by norm_num,
                Real.rpow_neg (by norm_num), Real.rpow_natCast]
              norm_num
            have h12 : (m : ℝ) * (2 : ℝ) ^ (-r') ≤ 1 / 1024 := h210 ▸ h1.trans h2
            calc 3 * β * ((m : ℝ) * (2 : ℝ) ^ (-r'))
                ≤ 3 * 1 * (1 / 1024) :=
                  mul_le_mul (by linarith) h12 (by positivity) (by norm_num)
              _ ≤ 1 / 200 := by norm_num
          have : (m : ℝ) * (3 * β * (2 : ℝ) ^ (-r') * (q : ℝ)) =
              (3 * β * ((m : ℝ) * (2 : ℝ) ^ (-r'))) * (q : ℝ) := by ring
          rw [this]; exact mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg q)
        have hterm3 : (m : ℝ) * ((2 : ℝ) ^ (-k') * Real.exp (β * (q : ℝ))) ≤ 1 := by
          have hexp_le : Real.exp (β * (q : ℝ)) ≤ (2 : ℝ) ^ (γ * k') := by
            rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
            exact Real.exp_le_exp.mpr (by linarith)
          have hm_k : (m : ℝ) ≤ (2 : ℝ) ^ ((1 - γ) * k') :=
            hm.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
          calc (m : ℝ) * ((2 : ℝ) ^ (-k') * Real.exp (β * (q : ℝ)))
              ≤ (2 : ℝ) ^ ((1 - γ) * k') * ((2 : ℝ) ^ (-k') * (2 : ℝ) ^ (γ * k')) :=
                mul_le_mul hm_k (mul_le_mul_of_nonneg_left hexp_le (by positivity))
                  (by positivity) (by positivity)
            _ = (2 : ℝ) ^ ((1 - γ) * k' + (-k' + γ * k')) := by
                rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
            _ = 1 := by rw [show (1 - γ) * k' + (-k' + γ * k') = 0 by ring, Real.rpow_zero]
        have : (m : ℝ) * Δ = (m : ℝ) * (2 * (2 : ℝ) ^ (2 * L1 - L2) * (q : ℝ)) +
            (m : ℝ) * (3 * β * (2 : ℝ) ^ (-r') * (q : ℝ)) +
            (m : ℝ) * ((2 : ℝ) ^ (-k') * Real.exp (β * (q : ℝ))) := by dsimp only [Δ]; ring
        linarith
      -- Induction on `potential`: `Z_i(φ) ≤ exp(i * Δ)` whenever `avgL1Norm φ = 1` and `avgL2Norm φ
      -- ≤ 8 * 2^{L1}`.
      have hpot_le : ∀ (φ : X → ℝ), (∀ x, 0 ≤ φ x) → avgL1Norm φ = 1 →
        avgL2Norm φ ≤ 8 * (2 : ℝ) ^ L1 →
          ∀ (i : ℕ) (hi : i ≤ m), potential bp M β L1 L2 r' φ q i hi ≤ Real.exp ((i : ℝ) * Δ) := by
        intro φ hφ0 hφ1 hφ2 i
        induction i with
        | zero =>
          intro _
          simp only [Nat.cast_zero, zero_mul, Real.exp_zero]
          have hterm : ∀ v : Fin W, weightMass (bpTruncDist bp M β L1 L2 r' 0 (Nat.zero_le m) v) *
              (max (avgInner (normLR (bpTruncDist bp M β L1 L2 r' 0 (Nat.zero_le m) v)) φ) 1) ^ q =
              if v = bp.init then 1 else 0 := fun v => by
            by_cases hv : v = bp.init
            · simp only [hv, ↓reduceIte]
              have hmv : weightMass (bpTruncDist bp M β L1 L2 r' 0 (Nat.zero_le m) bp.init) =
                1 := by
                simp only [weightMass_eq_sum, bpTruncDist_zero, ↓reduceIte, Finset.sum_const,
                  Finset.card_univ, nsmul_eq_mul]; field_simp
              have hlr : normLR (bpTruncDist bp M β L1 L2 r' 0 (Nat.zero_le m) bp.init) =
                fun _ => 1 := by
                funext x; rw [normLR_eq_ite, hmv]
                simp only [one_ne_zero, ↓reduceIte, bpTruncDist_zero, div_one]
                field_simp
              have hin : avgInner (fun _ : X => (1 : ℝ)) φ = 1 := by
                rw [avgInner_eq_div]
                trans avgL1Norm φ
                · rw [avgL1Norm_eq_div]; congr 1
                  exact Finset.sum_congr rfl fun x _ => by rw [one_mul, abs_of_nonneg (hφ0 x)]
                · exact hφ1
              rw [hmv, hlr, hin]; simp
            · have hmv : weightMass (bpTruncDist bp M β L1 L2 r' 0 (Nat.zero_le m) v) = 0 := by
                simp [weightMass_eq_sum, hv]
              simp [hv, hmv]
          simp [potential, hterm]
        | succ i ih =>
          intro hi
          have hstep := potential_step_le bp M hExt hβ0.le hβ1 (by linarith) hgap4 hφ0 hφ2
            hsumL q i hi
          calc potential bp M β L1 L2 r' φ q (i + 1) hi
              ≤ Real.exp Δ * potential bp M β L1 L2 r' φ q i (Nat.le_of_succ_le hi) := hstep
            _ ≤ Real.exp Δ * Real.exp ((i : ℝ) * Δ) :=
                mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hi)) (Real.exp_pos _).le
            _ = Real.exp (((i + 1 : ℕ) : ℝ) * Δ) := by
                rw [← Real.exp_add]; congr 1; push_cast; ring
      -- Bound EVERY significant vertex `u` at layer `i ≤ m`!
      have hsig_vertex_le : ∀ (i : ℕ) (hi : i ≤ m) (u : Fin W),
          IsSigVertex L1 (bpTruncDist bp M β L1 L2 r' i hi u) →
          weightMass (bpTruncDist bp M β L1 L2 r' i hi u) ≤
            Real.exp (1 + (1 / 2 + 1 / 200 : ℝ) * (q : ℝ) - 2 * L1 * Real.log 2 * (q : ℝ)) := by
        intro i hi u hsig
        set Qu := bpTruncDist bp M β L1 L2 r' i hi u
        have hQu_nn : ∀ x, 0 ≤ Qu x := fun x =>
          (bpTruncDist_nonneg_le_full bp M hM hβ0.le hβ1 L1 L2 r' i hi u x).1
        by_cases hmu0 : weightMass Qu = 0
        · rw [hmu0]; exact (Real.exp_pos _).le
        · have hmu_pos : 0 < weightMass Qu :=
            lt_of_le_of_ne (Finset.sum_nonneg fun x _ => hQu_nn x) (Ne.symm hmu0)
          have hL1_pos : 0 < L1 := by dsimp only [L1]; nlinarith only [hγ_ge, hℓ'_big]
          have hi_pos : 0 < i := by
            rcases Nat.eq_zero_or_pos i with rfl | hp
            · exfalso
              have h1 : avgL2Norm (normLR Qu) ≤ 1 := by
                by_cases hu : u = bp.init
                · have hmv : weightMass (bpTruncDist bp M β L1 L2 r' 0 hi bp.init) = 1 := by
                    simp only [weightMass_eq_sum, bpTruncDist_zero, ↓reduceIte, Finset.sum_const,
                      Finset.card_univ, nsmul_eq_mul]; field_simp
                  have hlr : normLR (bpTruncDist bp M β L1 L2 r' 0 hi bp.init) = fun _ => 1 := by
                    funext x; rw [normLR_eq_ite, hmv]
                    simp only [one_ne_zero, ↓reduceIte, bpTruncDist_zero, div_one]
                    field_simp
                  dsimp only [Qu]; rw [hu, hlr, avgL2Norm_eq_sqrt]
                  simp only [one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
                    div_self hXpos.ne', Real.sqrt_one, le_refl]
                · have hmv : weightMass Qu = 0 := by simp [Qu, weightMass_eq_sum, hu]
                  simp [avgL2Norm_eq_sqrt, normLR_eq_ite, hmv]
              have h2L1_gt1 : (1 : ℝ) < (2 : ℝ) ^ L1 := Real.one_lt_rpow (by norm_num) hL1_pos
              have : (2 : ℝ) ^ L1 ≤ avgL2Norm (normLR Qu) := hsig
              linarith
            · exact hp
          let φ : X → ℝ := normLR Qu
          have hφ0 : ∀ x, 0 ≤ φ x := normLR_nonneg hQu_nn
          have hφ1 : avgL1Norm φ = 1 := avgL1Norm_normLR hQu_nn hmu_pos
          have hφ2 : avgL2Norm φ ≤ 8 * (2 : ℝ) ^ L1 := by
            obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi_pos.ne'
            exact normL2_bpTruncDist_le bp M hM hβ0.le hβ1 (by linarith) hgap2 j hi u
          have hpot := hpot_le φ hφ0 hφ1 hφ2 i hi
          have hinner_ge : (2 : ℝ) ^ (2 * L1) ≤ avgInner φ φ := by
            have h1 : avgInner φ φ = (avgL2Norm φ) ^ 2 := by
              rw [avgL2Norm_sq, avgInner_eq_div]
              congr 1; exact Finset.sum_congr rfl fun x _ => (sq _).symm
            rw [h1, show (2 : ℝ) ^ (2 * L1) = ((2 : ℝ) ^ L1) ^ 2 by
              rw [← Real.rpow_natCast ((2 : ℝ) ^ L1) 2, ← Real.rpow_mul (by norm_num),
                Nat.cast_ofNat, mul_comm]]
            exact pow_le_pow_left₀ (by positivity) hsig 2
          have hterm_le : weightMass Qu * ((2 : ℝ) ^ (2 * L1)) ^ q ≤
              potential bp M β L1 L2 r' φ q i hi := by
            have hmax : (2 : ℝ) ^ (2 * L1) ≤ max (avgInner φ φ) 1 :=
              hinner_ge.trans (le_max_left _ _)
            have h1 : weightMass Qu * ((2 : ℝ) ^ (2 * L1)) ^ q ≤
                weightMass Qu * (max (avgInner (normLR Qu) φ) 1) ^ q :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hmax q) hmu_pos.le
            exact h1.trans (Finset.single_le_sum
              (f := fun v => weightMass (bpTruncDist bp M β L1 L2 r' i hi v) *
                (max (avgInner (normLR (bpTruncDist bp M β L1 L2 r' i hi v)) φ) 1) ^ q)
              (fun v _ => mul_nonneg
                (Finset.sum_nonneg fun x _ => (bpTruncDist_nonneg_le_full bp M hM hβ0.le hβ1
                  L1 L2 r' i hi v x).1)
                (pow_nonneg (le_trans zero_le_one (le_max_right _ _)) q))
              (Finset.mem_univ u))
          have hiΔ_le : (i : ℝ) * Δ ≤ 1 + (1 / 2 + 1 / 200 : ℝ) * (q : ℝ) := by
            have hΔ0 : 0 ≤ Δ := by positivity
            have hi_le : (i : ℝ) ≤ (m : ℝ) := by exact_mod_cast hi
            exact (mul_le_mul_of_nonneg_right hi_le hΔ0).trans hmΔ_le
          have hpow_exp : ((2 : ℝ) ^ (2 * L1)) ^ q = Real.exp (2 * L1 * Real.log 2 * (q : ℝ)) := by
            rw [← Real.rpow_natCast ((2 : ℝ) ^ (2 * L1)) q, ← Real.rpow_mul (by norm_num),
              Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
            congr 1; ring
          have hcomb := hterm_le.trans (hpot.trans (Real.exp_le_exp.mpr hiΔ_le))
          rw [hpow_exp] at hcomb
          calc weightMass Qu
              = (weightMass Qu * Real.exp (2 * L1 * Real.log 2 * (q : ℝ))) *
                  Real.exp (-(2 * L1 * Real.log 2 * (q : ℝ))) := by
                rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
            _ ≤ Real.exp (1 + (1 / 2 + 1 / 200 : ℝ) * (q : ℝ)) *
                  Real.exp (-(2 * L1 * Real.log 2 * (q : ℝ))) :=
                mul_le_mul_of_nonneg_right hcomb (Real.exp_pos _).le
            _ = Real.exp (1 + (1 / 2 + 1 / 200 : ℝ) * (q : ℝ) - 2 * L1 * Real.log 2 * (q : ℝ)) := by
                rw [← Real.exp_add]; ring_nf
      -- Exponential dominance for union bound over `(m + 1) * W` significant vertices!
      have hsingle_W : (W : ℝ) *
            Real.exp (1 + (1 / 2 + 1 / 200 : ℝ) * (q : ℝ) - 2 * L1 * Real.log 2 * (q : ℝ)) ≤
          3 * (2 : ℝ) ^ (-(2 * r)) := by
        have hW' : (W : ℝ) ≤ Real.exp (c * Real.log 2 * k' * ℓ' / β) := by
          have h2 := hW
          rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)] at h2
          simpa [show Real.log 2 * (c * k' * ℓ' / β) =
            c * Real.log 2 * k' * ℓ' / β by ring] using h2
        have hexp_dom : c * Real.log 2 * k' * ℓ' / β +
            (1 + (1 / 2 + 1 / 200 : ℝ) * (q : ℝ) - 2 * L1 * Real.log 2 * (q : ℝ)) ≤
            1 - 2 * r * Real.log 2 := by
          have h2L1_ge : (17 / 20 : ℝ) * ((2 / 3 : ℝ) * γ * ℓ') ≤ 2 * L1 := by
            dsimp only [L1]; nlinarith only [hγ_ge, hℓ'_big]
          have hcoef_ge : (19 / 20 : ℝ) * (2 * L1 * Real.log 2) ≤
              2 * L1 * Real.log 2 - (1 / 2 + 1 / 200 : ℝ) := by
            have : (1 / 2 + 1 / 200 : ℝ) ≤ (1 / 20 : ℝ) * (2 * L1 * Real.log 2) := by
              have h2L1_big : (20 : ℝ) ≤ 2 * L1 := by
                dsimp only [L1]; nlinarith only [hγ_ge, hℓ'_big]
              nlinarith only [h2L1_big, hlog2_lo]
            linarith
          have hlog2_nn : 0 ≤ Real.log 2 := by linarith
          have hmain_ge : (19 / 20 : ℝ) * (17 / 20 : ℝ) * (7 / 8 : ℝ) *
                ((2 / 3 : ℝ) * γ ^ 2 * (Real.log 2) ^ 2 * k' * ℓ' / β) ≤
              (2 * L1 * Real.log 2 - (1 / 2 + 1 / 200 : ℝ)) * (q : ℝ) := by
            have h1 : (19 / 20 : ℝ) * (17 / 20 : ℝ) * ((2 / 3 : ℝ) * γ * ℓ') * Real.log 2 ≤
                2 * L1 * Real.log 2 - (1 / 2 + 1 / 200 : ℝ) := by
              have := mul_le_mul_of_nonneg_right h2L1_ge hlog2_nn; linarith
            have h1_nn : 0 ≤ 2 * L1 * Real.log 2 - (1 / 2 + 1 / 200 : ℝ) :=
              le_trans (by positivity) h1
            have h2 := mul_le_mul h1 hq_ratio_ge (by positivity) h1_nn
            refine le_trans (le_of_eq ?_) h2; ring
          have hc_step : 2 * c * Real.log 2 ≤ (2 / 3 : ℝ) * γ ^ 2 * (Real.log 2) ^ 2 := by
            have h1 : 3 * c ≤ γ ^ 2 * Real.log 2 := (div_le_iff₀ (by linarith)).mp hγ_lo
            nlinarith only [h1, hlog2_lo]
          have hprod_ge : (7 / 5 : ℝ) * (c * Real.log 2 * k' * ℓ' / β) ≤
              (2 * L1 * Real.log 2 - (1 / 2 + 1 / 200 : ℝ)) * (q : ℝ) := by
            have hnum : (7 / 5 : ℝ) ≤ (19 / 20 : ℝ) * (17 / 20 : ℝ) * (7 / 8 : ℝ) * 2 := by norm_num
            have h1 : (2 * c * Real.log 2) * (k' * ℓ' / β) ≤
                ((2 / 3 : ℝ) * γ ^ 2 * (Real.log 2) ^ 2) * (k' * ℓ' / β) :=
              mul_le_mul_of_nonneg_right hc_step (by positivity)
            have h2 : ((19 / 20 : ℝ) * (17 / 20 : ℝ) * (7 / 8 : ℝ) * 2) *
                  (c * Real.log 2 * k' * ℓ' / β) ≤
                (19 / 20 : ℝ) * (17 / 20 : ℝ) * (7 / 8 : ℝ) *
                  ((2 / 3 : ℝ) * γ ^ 2 * (Real.log 2) ^ 2 * k' * ℓ' / β) := by
              have h1' : (2 * c * Real.log 2) * (k' * ℓ' / β) ≤
                  (2 / 3 : ℝ) * γ ^ 2 * (Real.log 2) ^ 2 * k' * ℓ' / β := by
                simpa [mul_assoc, mul_div_assoc] using h1
              have : ((19 / 20 : ℝ) * (17 / 20 : ℝ) * (7 / 8 : ℝ) * 2) *
                    (c * Real.log 2 * k' * ℓ' / β) =
                  (19 / 20 : ℝ) * (17 / 20 : ℝ) * (7 / 8 : ℝ) *
                    ((2 * c * Real.log 2) * (k' * ℓ' / β)) := by ring
              rw [this]
              exact mul_le_mul_of_nonneg_left h1' (by norm_num)
            have h3 : (7 / 5 : ℝ) * (c * Real.log 2 * k' * ℓ' / β) ≤
                ((19 / 20 : ℝ) * (17 / 20 : ℝ) * (7 / 8 : ℝ) * 2) *
                  (c * Real.log 2 * k' * ℓ' / β) :=
              mul_le_mul_of_nonneg_right hnum (by positivity)
            exact (h3.trans h2).trans hmain_ge
          have h2r_le : 2 * r * Real.log 2 ≤ (2 / 5 : ℝ) * (c * Real.log 2 * k' * ℓ' / β) := by
            have hr_le_k : 2 * r ≤ (4 / 5 : ℝ) * k' := by nlinarith only [hr_k', hγ_ge, hk'_big]
            have hcℓ : (4 / 5 : ℝ) ≤ (2 / 5 : ℝ) * (c * ℓ' / β) := by
              rw [← mul_div_assoc, le_div_iff₀ hβ0]; nlinarith only [hc_lo, hℓ'_big, hβ1, hβ0]
            have h1 : 2 * r ≤ (2 / 5 : ℝ) * (c * k' * ℓ' / β) := by
              calc 2 * r ≤ (4 / 5 : ℝ) * k' := hr_le_k
                _ ≤ ((2 / 5 : ℝ) * (c * ℓ' / β)) * k' :=
                  mul_le_mul_of_nonneg_right hcℓ (by linarith)
                _ = (2 / 5 : ℝ) * (c * k' * ℓ' / β) := by ring
            have h2 := mul_le_mul_of_nonneg_right h1 hlog2_nn
            linarith [show (2 / 5 : ℝ) * (c * k' * ℓ' / β) * Real.log 2 =
              (2 / 5 : ℝ) * (c * Real.log 2 * k' * ℓ' / β) by ring]
          linarith
        have hstep := mul_le_mul_of_nonneg_right hW'
          (Real.exp_pos (1 + (1 / 2 + 1 / 200 : ℝ) * (q : ℝ) -
            2 * L1 * Real.log 2 * (q : ℝ))).le
        rw [← Real.exp_add] at hstep
        refine hstep.trans ((Real.exp_le_exp.mpr hexp_dom).trans ?_)
        rw [sub_eq_add_neg, Real.exp_add, show -(2 * r * Real.log 2) =
          Real.log 2 * (-(2 * r)) by ring,
          ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
        exact mul_le_mul_of_nonneg_right he3 (by positivity)
      have hsig_layers : ∑ i : Fin m, ∑ u : Fin W,
            (if IsSigVertex L1 (bpTruncDist bp M β L1 L2 r' i.val (Nat.le_of_lt i.isLt) u) then
              weightMass (bpTruncDist bp M β L1 L2 r' i.val (Nat.le_of_lt i.isLt) u) else 0) ≤
          3 * (2 : ℝ) ^ (-r) := by
        calc _ ≤ ∑ _i : Fin m, (W : ℝ) *
                Real.exp (1 + (1 / 2 + 1 / 200 : ℝ) * (q : ℝ) - 2 * L1 * Real.log 2 * (q : ℝ)) := by
              refine Finset.sum_le_sum fun i _ => ?_
              calc _ ≤ ∑ _u : Fin W,
                      Real.exp (1 + (1 / 2 +
                        1 / 200 : ℝ) * (q : ℝ) - 2 * L1 * Real.log 2 * (q : ℝ)) := by
                    refine Finset.sum_le_sum fun u _ => ?_
                    split_ifs with hsig
                    · exact hsig_vertex_le i.val (Nat.le_of_lt i.isLt) u hsig
                    · exact (Real.exp_pos _).le
                _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]
          _ = (m : ℝ) * ((W : ℝ) *
                Real.exp (1 + (1 / 2 +
                  1 / 200 : ℝ) * (q : ℝ) - 2 * L1 * Real.log 2 * (q : ℝ))) := by
              simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (2 : ℝ) ^ r * (3 * (2 : ℝ) ^ (-(2 * r))) :=
              mul_le_mul hm hsingle_W (by positivity) (by positivity)
          _ = 3 * (2 : ℝ) ^ (-r) := by
              rw [show (2 : ℝ) ^ r * (3 * (2 : ℝ) ^ (-(2 * r))) =
                3 * ((2 : ℝ) ^ r * (2 : ℝ) ^ (-(2 * r))) by ring,
                ← Real.rpow_add (by norm_num)]
              congr 2; ring
      have hsig_final : ∑ u : Fin W,
            (if IsSigVertex L1 (bpTruncDist bp M β L1 L2 r' m le_rfl u) then
              weightMass (bpTruncDist bp M β L1 L2 r' m le_rfl u) else 0) ≤
          3 * (2 : ℝ) ^ (-r) := by
        calc _ ≤ ∑ _u : Fin W,
                Real.exp (1 + (1 / 2 + 1 / 200 : ℝ) * (q : ℝ) - 2 * L1 * Real.log 2 * (q : ℝ)) := by
              refine Finset.sum_le_sum fun u _ => ?_
              split_ifs with hsig
              · exact hsig_vertex_le m le_rfl u hsig
              · exact (Real.exp_pos _).le
          _ = (W : ℝ) * Real.exp (1 + (1 / 2 +
            1 / 200 : ℝ) * (q : ℝ) - 2 * L1 * Real.log 2 * (q : ℝ)) := by
              simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ 3 * (2 : ℝ) ^ (-(2 * r)) := hsingle_W
          _ ≤ 3 * (2 : ℝ) ^ (-r) :=
              mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) (by norm_num)
      -- Total dropped mass up to layer `m` is `≤ 5 * 2^{-r}`.
      have hdrop_total : 1 - (∑ v : Fin W, weightMass (bpTruncDist bp M β L1 L2 r' m le_rfl v)) ≤
          5 * (2 : ℝ) ^ (-r) := by
        have hml := truncated_mass_loss_le bp M hExt hβ0.le hβ1 hgap2 hL1_le
        have hterm_m1 : (m : ℝ) * (2 : ℝ) ^ (-k') ≤ (2 : ℝ) ^ (-r) := by
          have hr_half_k : r ≤ k' / 2 := by nlinarith only [hr_k', hγ_pos, hk'_big]
          calc (m : ℝ) * (2 : ℝ) ^ (-k') ≤ (2 : ℝ) ^ r * (2 : ℝ) ^ (-k') :=
                mul_le_mul_of_nonneg_right hm (by positivity)
            _ = (2 : ℝ) ^ (r - k') := by rw [← Real.rpow_add (by norm_num)]; ring_nf
            _ ≤ (2 : ℝ) ^ (-r) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        have hterm_m2 : (m : ℝ) * (2 : ℝ) ^ (2 * L1 - L2) ≤ (2 : ℝ) ^ (-r) := by
          linarith [hm_gap_le, show (0 : ℝ) ≤ (2 : ℝ) ^ (-r) by positivity]
        have hmul_sum : (m : ℝ) * ((2 : ℝ) ^ (-k') + (2 : ℝ) ^ (2 * L1 - L2)) =
            (m : ℝ) * (2 : ℝ) ^ (-k') + (m : ℝ) * (2 : ℝ) ^ (2 * L1 - L2) := by ring
        linarith
      have hk'_r : r ≤ k' := by nlinarith only [hr_k', hγ_pos, hk'_big]
      have hr'_r : r ≤ r' := by linarith
      have hL1_sub : L1 - ℓ' ≤ -r := by
        dsimp only [L1]; nlinarith only [hr_ℓ', hγ_pos, hγ_hi, hℓ'_big]
      exact bp_trunc_final_bounds bp M hExt hβ0 hβ1 hX_ge hk'_r hr'_r (by linarith) hL1_sub
        hsig_final hdrop_total

/-- **Lemma A.5 (`lem: ts-lem3`, `appendix.tex:23-28`, GKLR21 Theorem 5)**:
projection to the learning-success upper bound. -/
theorem l2Extractor_bp_learning_bound {A X : Type*} [Fintype A] [Fintype X]
    [Nonempty A] [Nonempty X] {M : A → X → ℝ} {k' ℓ' r' c γ β : ℝ}
    (hExt : IsL2Extractor M k' ℓ' r')
    (hc_lo : 1 / 100 ≤ c) (hc_hi : c ≤ Real.log 2 / 3)
    (hγ_pos : 0 < γ) (hγ_lo : 3 * c / Real.log 2 ≤ γ ^ 2) (hγ_hi : γ ≤ 1)
    (hk'_big : 200 ≤ k') (hℓ'_big : 200 ≤ ℓ') (hr'_big : 200 ≤ r')
    (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    {m W : ℕ} (bp : LearningBP A m W)
    (hm : (m : ℝ) ≤ (2 : ℝ) ^ (min (r' / 2) (min ((1 - γ) * k' / 2) ((1 - γ) * ℓ' / 2 - 1))))
    (hW : (W : ℝ) ≤ (2 : ℝ) ^ (c * k' * ℓ' / β))
    (guess : Fin W → X) :
    bpLearningSuccess bp M β guess ≤
      10 * (2 : ℝ) ^ (-min (r' / 2) (min ((1 - γ) * k' / 2) ((1 - γ) * ℓ' / 2 - 1))) :=
  (l2Extractor_bp_learning_and_nextBit_bound hExt hc_lo hc_hi hγ_pos hγ_lo hγ_hi hk'_big hℓ'_big
    hr'_big hβ0 hβ1 bp hm hW).1 guess

/-- **Next-bit prediction companion to Lemma A.5 (`appendix.tex:39`)**:
projection to the next-bit unpredictability upper bound. -/
theorem l2Extractor_bp_nextBit_bound {A X : Type*} [Fintype A] [Fintype X]
    [Nonempty A] [Nonempty X] {M : A → X → ℝ} {k' ℓ' r' c γ β : ℝ}
    (hExt : IsL2Extractor M k' ℓ' r')
    (hc_lo : 1 / 100 ≤ c) (hc_hi : c ≤ Real.log 2 / 3)
    (hγ_pos : 0 < γ) (hγ_lo : 3 * c / Real.log 2 ≤ γ ^ 2) (hγ_hi : γ ≤ 1)
    (hk'_big : 200 ≤ k') (hℓ'_big : 200 ≤ ℓ') (hr'_big : 200 ≤ r')
    (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    {m W : ℕ} (bp : LearningBP A m W)
    (hm : (m : ℝ) ≤ (2 : ℝ) ^ (min (r' / 2) (min ((1 - γ) * k' / 2) ((1 - γ) * ℓ' / 2 - 1))))
    (hW : (W : ℝ) ≤ (2 : ℝ) ^ (c * k' * ℓ' / β))
    (pred : Fin W → A → Bool) :
    bpNextBitSuccess bp M β pred ≤
      1 / 2 + 10 * (2 : ℝ) ^ (-min (r' / 2) (min ((1 - γ) * k' / 2) ((1 - γ) * ℓ' / 2 - 1))) :=
  (l2Extractor_bp_learning_and_nextBit_bound hExt hc_lo hc_hi hγ_pos hγ_lo hγ_hi hk'_big hℓ'_big
    hr'_big hβ0 hβ1 bp hm hW).2 pred

end Papers.arxiv_2409_07580
