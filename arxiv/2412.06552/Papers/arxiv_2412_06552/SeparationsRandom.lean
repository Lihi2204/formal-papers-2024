module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tyler Besselman, Mika Göös, Siyao Guo,
   Gilbert Maystre, Weiqiang Yuan, "Direct Sums for Parity Decision Trees", arXiv:2412.06552,
   https://arxiv.org/abs/2412.06552. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_06552.SeparationsRandomDisc
import Papers.arxiv_2412_06552.LinearZMod2
import Papers.arxiv_2412_06552.SkewMeasure
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Random Sparse Function Product-Distributional Upper Bound and Separation

Formalization of `claim:random_f_dprod` and Item 2 of `lemma:disc-vs-dprod` in Section 7 of
`arXiv:2412.06552`: with overwhelming probability a random sparse function `f ~ Ber(2^{-0.9 n})`
satisfies `D^×(f) ≤ 20000`, giving functions with `disc(f) = Θ(n)` and `D^×(f) = O(1)`.

## Main definitions

* `eqTestDetTree`, `eqTestRandTree`: randomized parity-query equality test.
* `seqIfTree`, `listLookupRandTree`: top-`K` lookup tree of depth `≤ 20000`.

## Main results

* `random_f_dprod`: `Pr[D^×(f) > 20000] ≤ exp(-20 n)` for `n ≥ 200` (`claim:random_f_dprod`).
* `disc_vs_dprod_item2`: for every `n ≥ 500`, there exists `f : (Fin n → ZMod 2) → Bool` with
  `0.01 n ≤ disc(f) ≤ n` and `D^×(f) ≤ 20000` (Item 2 of `lemma:disc-vs-dprod`).
-/

public section

namespace Papers.arxiv_2412_06552

open scoped BigOperators ENNReal NNReal
open Cslib.Probability

section RandomSeparation

/-! ### Equality Testing Tree and Lookup Tree for `claim:random_f_dprod` -/

/-- Deterministic parity tree testing `dotProduct (s j) x = dotProduct (s j) x0` for all
`j : Fin m`, returning `true` iff all `m` parity checks match. -/
def eqTestDetTree {n : ℕ} : (m : ℕ) → (Fin m → (Fin n → ZMod 2)) → (Fin n → ZMod 2) →
    ParityTree (Fin n) Bool
  | 0, _, _ => .leaf true
  | m + 1, s, x0 =>
    let sub := eqTestDetTree m (fun j => s j.succ) x0
    if dotProduct (s 0) x0 = 0 then .node (s 0) sub (.leaf false)
    else .node (s 0) (.leaf false) sub

private theorem eqTestDetTree_depth_le {n : ℕ} (m : ℕ) (s : Fin m → (Fin n → ZMod 2))
    (x0 : Fin n → ZMod 2) : (eqTestDetTree m s x0).depth ≤ m := by
  induction m with
  | zero => simp [eqTestDetTree]
  | succ m ih =>
    simp only [eqTestDetTree]
    split_ifs <;> simp only [ParityTree.depth_node, ParityTree.depth_leaf] <;>
      have := ih (fun j => s j.succ) <;> omega

private theorem eqTestDetTree_eval {n : ℕ} (m : ℕ) (s : Fin m → (Fin n → ZMod 2))
    (x0 x : Fin n → ZMod 2) :
    (eqTestDetTree m s x0).eval x =
      decide (∀ j : Fin m, dotProduct (s j) x = dotProduct (s j) x0) := by
  induction m with
  | zero => simp [eqTestDetTree, ParityTree.eval_leaf]
  | succ m ih =>
    simp only [eqTestDetTree]
    by_cases h0 : dotProduct (s 0) x0 = 0
    · simp only [h0, ↓reduceIte, ParityTree.eval_node, ParityTree.eval_leaf]
      by_cases hx : dotProduct (s 0) x = 0
      · simp only [hx, ↓reduceIte, ih]
        congr 1; apply propext; rw [Fin.forall_fin_succ]; simp [hx, h0]
      · simp only [hx, ↓reduceIte]
        symm; rw [decide_eq_false_iff_not, Fin.forall_fin_succ]
        intro h; exact hx (h.1.trans h0)
    · have h1 : dotProduct (s 0) x0 = 1 := (zmod2_eq_zero_or_one _).resolve_left h0
      simp only [h0, ↓reduceIte, ParityTree.eval_node, ParityTree.eval_leaf]
      by_cases hx : dotProduct (s 0) x = 0
      · simp only [hx, ↓reduceIte]
        symm; rw [decide_eq_false_iff_not, Fin.forall_fin_succ]
        intro h; exact (by decide : (0 : ZMod 2) ≠ 1) (hx.symm.trans (h.1.trans h1))
      · have hx1 : dotProduct (s 0) x = 1 := (zmod2_eq_zero_or_one _).resolve_left hx
        simp only [hx, ↓reduceIte, ih]
        congr 1; apply propext; rw [Fin.forall_fin_succ]; simp [hx1, h1]

/-- Randomized `m`-query equality test against `x0`: returns `true` with probability `1` when
`x = x0`, and returns `true` with probability `2^{-m}` when `x ≠ x0`. -/
noncomputable def eqTestRandTree {n : ℕ} (m : ℕ) (x0 : Fin n → ZMod 2) :
    RandParityTree (Fin n) Bool :=
  RandParityTree.ofPMF (PMF.pi fun _ : Fin m => uniformDist (Fin n))
    (fun s => eqTestDetTree m s x0)

private theorem eqTestRandTree_depth_le {n : ℕ} (m : ℕ) (x0 : Fin n → ZMod 2) :
    (eqTestRandTree m x0).depth ≤ m := by
  rw [RandParityTree.depth_le_iff]
  intro T hT
  rw [eqTestRandTree, RandParityTree.toPMF_ofPMF, PMF.mem_support_map_iff] at hT
  obtain ⟨s, _, rfl⟩ := hT
  exact eqTestDetTree_depth_le m s x0

private theorem eqTestRandTree_pointwiseErr {n : ℕ} (m : ℕ) (x0 x : Fin n → ZMod 2) :
    (eqTestRandTree m x0).pointwiseErr (fun y => decide (y = x0)) x ≤
      if x = x0 then 0 else (2 : ℝ)⁻¹ ^ m := by
  classical
  have hexp :
      (eqTestRandTree m x0).pointwiseErr (fun y => decide (y = x0)) x =
        ∑ s : Fin m → (Fin n → ZMod 2),
          ((PMF.pi fun _ : Fin m => uniformDist (Fin n)) s).toReal *
            if (eqTestDetTree m s x0).eval x = decide (x = x0) then (0 : ℝ) else 1 := by
    have hpt : (eqTestRandTree m x0).pointwiseErr (fun y => decide (y = x0)) x =
        (eqTestRandTree m x0).errProb (PMF.pure x) (fun y => decide (y = x0)) := by
      rw [RandParityTree.errProb_eq_expect_pointwiseErr, Finset.sum_eq_single x]
      · simp
      · intro y _ hy; simp [PMF.pure_apply, hy]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [hpt, eqTestRandTree, RandParityTree.errProb_ofPMF]
    refine Finset.sum_congr rfl fun s _ => ?_
    congr 1
    rw [ParityTree.errProb_eq_sum, Finset.sum_eq_single x]
    · simp
    · intro y _ hy; simp [PMF.pure_apply, hy]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hexp]
  by_cases hx : x = x0
  · subst hx
    simp only [↓reduceIte, decide_true]
    have h0 : ∀ s : Fin m → (Fin n → ZMod 2), (eqTestDetTree m s x).eval x = true := fun s => by
      rw [eqTestDetTree_eval]; simp
    simp [h0]
  · simp only [hx, ↓reduceIte, decide_false]
    have hrew : ∀ s : Fin m → (Fin n → ZMod 2),
        ((PMF.pi fun _ : Fin m => uniformDist (Fin n)) s).toReal *
          (if (eqTestDetTree m s x0).eval x = false then (0 : ℝ) else 1) =
          ∏ j : Fin m, (uniformDist (Fin n) (s j)).toReal *
            if dotProduct (s j) (x + x0) = 0 then (1 : ℝ) else 0 := fun s => by
      rw [PMF.pi_apply, ENNReal.toReal_prod, eqTestDetTree_eval]
      by_cases hall : ∀ j : Fin m, dotProduct (s j) x = dotProduct (s j) x0
      · have h1 : decide (∀ j : Fin m, dotProduct (s j) x = dotProduct (s j) x0) = true :=
          decide_eq_true hall
        simp only [h1, Bool.true_eq_false, ↓reduceIte, mul_one]
        refine Finset.prod_congr rfl fun j _ => ?_
        have hd : dotProduct (s j) (x + x0) = 0 := by
          rw [dotProduct_add, hall j, CharTwo.add_self_eq_zero]
        simp [hd]
      · have h1 : decide (∀ j : Fin m, dotProduct (s j) x = dotProduct (s j) x0) = false :=
          decide_eq_false hall
        simp only [h1, ↓reduceIte, mul_zero]
        push Not at hall
        obtain ⟨j, hj⟩ := hall
        symm
        refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
        have hne : dotProduct (s j) (x + x0) ≠ 0 := by
          intro h0
          rw [dotProduct_add] at h0
          have := congrArg (· + dotProduct (s j) x0) h0
          rw [add_assoc, CharTwo.add_self_eq_zero, add_zero, zero_add] at this
          exact hj this
        simp only [hne, ↓reduceIte, mul_zero]
    simp_rw [hrew]
    rw [← Fintype.prod_sum (fun (_ : Fin m) (a : Fin n → ZMod 2) =>
      (uniformDist (Fin n) a).toReal * if dotProduct a (x + x0) = 0 then (1 : ℝ) else 0)]
    have h1step : ∀ j : Fin m,
        (∑ a : Fin n → ZMod 2, (uniformDist (Fin n) a).toReal *
            if dotProduct a (x + x0) = 0 then (1 : ℝ) else 0) = (2 : ℝ)⁻¹ := fun _ => by
      have hunif : ∀ a : Fin n → ZMod 2, (uniformDist (Fin n) a).toReal = (2 : ℝ)⁻¹ ^ n :=
        fun a => by
          rw [uniformDist_apply, ENNReal.toReal_inv, ENNReal.toReal_pow]
          simp [inv_pow]
      have hne : x + x0 ≠ 0 := by
        intro h0
        apply hx
        have := congrArg (· + x0) h0
        simpa [add_assoc, zmod2_add_self] using this
      have hhalf :
          (∑ a : Fin n → ZMod 2, if dotProduct a (x + x0) = 0 then (1 : ℝ) else 0) =
            (2 : ℝ) ^ n / 2 := by
        have hsum_sign : ∑ a : Fin n → ZMod 2, zmod2Sign (dotProduct (x + x0) a) = 0 := by
          have h := sum_zmod2Sign_eq (x + x0)
          simp only [hne, ↓reduceIte] at h
          convert h
        have hrel : ∀ a : Fin n → ZMod 2,
            (if dotProduct a (x + x0) = 0 then (1 : ℝ) else 0) =
              (1 + zmod2Sign (dotProduct (x + x0) a)) / 2 := fun a => by
          rw [dotProduct_comm]
          rcases zmod2_eq_zero_or_one (dotProduct (x + x0) a) with h | h <;> simp [h]
        simp_rw [hrel]
        rw [← Finset.sum_div, Finset.sum_add_distrib,
          show (∑ a : Fin n → ZMod 2, zmod2Sign (dotProduct (x + x0) a)) = 0 from hsum_sign,
          add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card,
          Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
      simp_rw [hunif, ← Finset.mul_sum, hhalf]
      have hpow : (2 : ℝ)⁻¹ ^ n * (2 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
      calc
        (2 : ℝ)⁻¹ ^ n * ((2 : ℝ) ^ n / 2) = ((2 : ℝ)⁻¹ ^ n * (2 : ℝ) ^ n) * (2 : ℝ)⁻¹ := by ring
        _ = (2 : ℝ)⁻¹ := by rw [hpow, one_mul]
    rw [Finset.prod_congr rfl (fun j _ => h1step j), Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]

/-- Sequential composition of two deterministic parity trees: replace every `true`-leaf of `T1`
with `out`, and every `false`-leaf of `T1` with `T2`. -/
def seqIfTree {n : ℕ} (T1 : ParityTree (Fin n) Bool) (out : Bool) (T2 : ParityTree (Fin n) Bool) :
    ParityTree (Fin n) Bool :=
  match T1 with
  | .leaf true => .leaf out
  | .leaf false => T2
  | .node a t₀ t₁ => .node a (seqIfTree t₀ out T2) (seqIfTree t₁ out T2)

private theorem seqIfTree_eval {n : ℕ} (T1 : ParityTree (Fin n) Bool) (out : Bool)
    (T2 : ParityTree (Fin n) Bool) (x : Fin n → ZMod 2) :
    (seqIfTree T1 out T2).eval x = if T1.eval x then out else T2.eval x := by
  induction T1 with
  | leaf b => cases b <;> simp [seqIfTree, ParityTree.eval_leaf]
  | node a t₀ t₁ ih₀ ih₁ =>
    simp only [seqIfTree, ParityTree.eval_node]
    by_cases h : dotProduct a x = 0 <;> simp [h, ih₀, ih₁]

private theorem seqIfTree_depth_le {n : ℕ} (T1 : ParityTree (Fin n) Bool) (out : Bool)
    (T2 : ParityTree (Fin n) Bool) : (seqIfTree T1 out T2).depth ≤ T1.depth + T2.depth := by
  induction T1 with
  | leaf b => cases b <;> simp [seqIfTree, ParityTree.depth_leaf]
  | node a t₀ t₁ ih₀ ih₁ => simp only [seqIfTree, ParityTree.depth_node]; omega

/-- Randomized parity tree testing membership in a list `L` (with `m` parity checks per entry),
returning `f x` if matched and `false` otherwise. -/
noncomputable def listLookupRandTree {n : ℕ} (m : ℕ) (f : (Fin n → ZMod 2) → Bool) :
    List (Fin n → ZMod 2) → RandParityTree (Fin n) Bool
  | [] => RandParityTree.pure (.leaf false)
  | x0 :: xs =>
    (eqTestRandTree m x0).bind fun T1 =>
      (listLookupRandTree m f xs).mapTree fun T2 => seqIfTree T1 (f x0) T2

private theorem listLookupRandTree_depth_le {n : ℕ} (m : ℕ) (f : (Fin n → ZMod 2) → Bool)
    (L : List (Fin n → ZMod 2)) :
    (listLookupRandTree m f L).depth ≤ m * L.length := by
  induction L with
  | nil => simp [listLookupRandTree, RandParityTree.depth_pure, ParityTree.depth_leaf]
  | cons x0 xs ih =>
    rw [RandParityTree.depth_le_iff]
    intro T hT
    rw [listLookupRandTree, RandParityTree.toPMF_bind, PMF.mem_support_bind_iff] at hT
    obtain ⟨T1, hT1, hT2⟩ := hT
    rw [RandParityTree.toPMF_mapTree, PMF.mem_support_map_iff] at hT2
    obtain ⟨T2, hT2, rfl⟩ := hT2
    have h1 : T1.depth ≤ m := (RandParityTree.le_depth hT1).trans (eqTestRandTree_depth_le m x0)
    have h2 : T2.depth ≤ m * xs.length := (RandParityTree.le_depth hT2).trans ih
    have h3 := seqIfTree_depth_le T1 (f x0) T2
    simp only [List.length_cons, mul_add, mul_one]
    omega

private theorem listLookupRandTree_pointwiseErr {n : ℕ} (m : ℕ) (f : (Fin n → ZMod 2) → Bool)
    (L : List (Fin n → ZMod 2)) (x : Fin n → ZMod 2) :
    (listLookupRandTree m f L).pointwiseErr (fun y => if y ∈ L then f y else false) x ≤
      (L.length : ℝ) * (2 : ℝ)⁻¹ ^ m := by
  classical
  induction L with
  | nil =>
    simp only [listLookupRandTree, List.not_mem_nil, ↓reduceIte, List.length_nil, Nat.cast_zero,
      zero_mul]
    rw [RandParityTree.pointwiseErr_eq_sum]
    have hs :
        (RandParityTree.pure (ParityTree.leaf false : ParityTree (Fin n) Bool)).supportFinset =
          {ParityTree.leaf false} := by ext T; simp [RandParityTree.toPMF_pure]
    rw [hs, Finset.sum_singleton]
    simp [ParityTree.eval_leaf]
  | cons x0 xs ih =>
    set gCons : (Fin n → ZMod 2) → Bool := fun y => if y ∈ x0 :: xs then f y else false
    set gTail : (Fin n → ZMod 2) → Bool := fun y => if y ∈ xs then f y else false
    -- Compute `pointwiseErr` of `bind (mapTree seqIfTree)` via `errProb` on `PMF.pure x`
    have hpt_eq :
        (listLookupRandTree m f (x0 :: xs)).pointwiseErr gCons x =
          ∑ T1 ∈ (eqTestRandTree m x0).supportFinset, ((eqTestRandTree m x0).toPMF T1).toReal *
            ∑ T2 ∈ (listLookupRandTree m f xs).supportFinset,
              ((listLookupRandTree m f xs).toPMF T2).toReal *
                if (seqIfTree T1 (f x0) T2).eval x = gCons x then (0 : ℝ) else 1 := by
      have h1 :=
        (listLookupRandTree m f (x0 :: xs)).errProb_eq_expect_pointwiseErr (PMF.pure x) gCons
      have h2 : (listLookupRandTree m f (x0 :: xs)).errProb (PMF.pure x) gCons =
          (listLookupRandTree m f (x0 :: xs)).pointwiseErr gCons x := by
        rw [h1, Finset.sum_eq_single x]
        · simp
        · intro y _ hy; simp [PMF.pure_apply_of_ne _ _ hy]
        · intro hx; exact (hx (Finset.mem_univ _)).elim
      rw [← h2, listLookupRandTree, RandParityTree.errProb_bind]
      refine Finset.sum_congr rfl fun T1 _ => ?_
      congr 1
      rw [RandParityTree.errProb_mapTree]
      refine Finset.sum_congr rfl fun T2 _ => ?_
      congr 1
      rw [ParityTree.errProb_eq_sum, Finset.sum_eq_single x]
      · simp
      · intro y _ hy; simp [PMF.pure_apply_of_ne _ _ hy]
      · intro hx; exact (hx (Finset.mem_univ _)).elim
    rw [hpt_eq]
    by_cases hxeq : x = x0
    · subst hxeq
      have hg : gCons x = f x := by simp [gCons]
      have hstep :
          (∑ T1 ∈ (eqTestRandTree m x).supportFinset, ((eqTestRandTree m x).toPMF T1).toReal *
              ∑ T2 ∈ (listLookupRandTree m f xs).supportFinset,
                ((listLookupRandTree m f xs).toPMF T2).toReal *
                  if (seqIfTree T1 (f x) T2).eval x = gCons x then (0 : ℝ) else 1) ≤
            (eqTestRandTree m x).pointwiseErr (fun y => decide (y = x)) x := by
        rw [RandParityTree.pointwiseErr_eq_sum]
        refine Finset.sum_le_sum fun T1 _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        calc
          ∑ T2 ∈ (listLookupRandTree m f xs).supportFinset,
              ((listLookupRandTree m f xs).toPMF T2).toReal *
                (if (seqIfTree T1 (f x) T2).eval x = gCons x then (0 : ℝ) else 1)
            ≤ ∑ T2 ∈ (listLookupRandTree m f xs).supportFinset,
                ((listLookupRandTree m f xs).toPMF T2).toReal *
                  (if T1.eval x = decide (x = x) then (0 : ℝ) else 1) := by
                refine Finset.sum_le_sum fun T2 _ =>
                  mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
                rw [seqIfTree_eval, hg]
                cases T1.eval x <;> simp
                split_ifs <;> norm_num
          _ = if T1.eval x = decide (x = x) then (0 : ℝ) else 1 := by
                rw [← Finset.sum_mul, RandParityTree.sum_supportFinset_toReal, one_mul]
      have h0 := eqTestRandTree_pointwiseErr m x x
      simp only [↓reduceIte] at h0
      have hnn : (0 : ℝ) ≤ ((x :: xs).length : ℝ) * (2 : ℝ)⁻¹ ^ m := by positivity
      linarith
    · have hg : gCons x = gTail x := by simp [gCons, gTail, hxeq]
      have hstep :
          (∑ T1 ∈ (eqTestRandTree m x0).supportFinset, ((eqTestRandTree m x0).toPMF T1).toReal *
              ∑ T2 ∈ (listLookupRandTree m f xs).supportFinset,
                ((listLookupRandTree m f xs).toPMF T2).toReal *
                  if (seqIfTree T1 (f x0) T2).eval x = gCons x then (0 : ℝ) else 1) ≤
            (eqTestRandTree m x0).pointwiseErr (fun y => decide (y = x0)) x +
              (listLookupRandTree m f xs).pointwiseErr gTail x := by
        rw [RandParityTree.pointwiseErr_eq_sum, RandParityTree.pointwiseErr_eq_sum]
        have h1 :
            (∑ T1 ∈ (eqTestRandTree m x0).supportFinset, ((eqTestRandTree m x0).toPMF T1).toReal *
                ∑ T2 ∈ (listLookupRandTree m f xs).supportFinset,
                  ((listLookupRandTree m f xs).toPMF T2).toReal *
                    if (seqIfTree T1 (f x0) T2).eval x = gCons x then (0 : ℝ) else 1) ≤
              ∑ T1 ∈ (eqTestRandTree m x0).supportFinset, ((eqTestRandTree m x0).toPMF T1).toReal *
                ((if T1.eval x = decide (x = x0) then (0 : ℝ) else 1) +
                  ∑ T2 ∈ (listLookupRandTree m f xs).supportFinset,
                    ((listLookupRandTree m f xs).toPMF T2).toReal *
                      if T2.eval x = gTail x then (0 : ℝ) else 1) := by
          refine Finset.sum_le_sum fun T1 _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
          rw [hg]
          cases hT1 : T1.eval x
          · simp only [hxeq, decide_false, ↓reduceIte, zero_add]
            refine Finset.sum_le_sum fun T2 _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
            rw [seqIfTree_eval, hT1]; simp
          · simp only [hxeq, decide_false, Bool.true_eq_false, ↓reduceIte]
            have hle1 :
                (∑ T2 ∈ (listLookupRandTree m f xs).supportFinset,
                    ((listLookupRandTree m f xs).toPMF T2).toReal *
                      if (seqIfTree T1 (f x0) T2).eval x = gTail x then (0 : ℝ) else 1) ≤ 1 := by
              calc
                _ ≤ ∑ T2 ∈ (listLookupRandTree m f xs).supportFinset,
                      ((listLookupRandTree m f xs).toPMF T2).toReal * 1 :=
                    Finset.sum_le_sum fun T2 _ => mul_le_mul_of_nonneg_left
                      (by split_ifs <;> norm_num) ENNReal.toReal_nonneg
                _ = 1 := by simp [RandParityTree.sum_supportFinset_toReal]
            have hnn : 0 ≤ ∑ T2 ∈ (listLookupRandTree m f xs).supportFinset,
                ((listLookupRandTree m f xs).toPMF T2).toReal *
                  if T2.eval x = gTail x then (0 : ℝ) else 1 :=
              Finset.sum_nonneg fun _ _ =>
                mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num)
            linarith
        refine h1.trans_eq ?_
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
          RandParityTree.sum_supportFinset_toReal, one_mul]
      have h0 := eqTestRandTree_pointwiseErr m x0 x
      simp only [hxeq, ↓reduceIte] at h0
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith

/-! ### High-Probability Product-Distributional Upper Bound (`claim:random_f_dprod`) -/

/-- Hybrid telescoping bound on `|errProb(T, μ, f) - errProb(T, ν, f)|` for two product
distributions `μ = ∏ Ber(p_i)` and `ν = ∏ Ber(q_i)`. -/
private theorem abs_errProb_sub_le_sum_abs_param {n : ℕ}
    (p q : Fin n → ℝ≥0) (hp : ∀ i, p i ≤ 1) (hq : ∀ i, q i ≤ 1)
    (T : ParityTree (Fin n) Bool) (f : (Fin n → ZMod 2) → Bool) :
    |T.errProb (PMF.pi fun i => bernoulliZMod2 (p i) (hp i)) f -
        T.errProb (PMF.pi fun i => bernoulliZMod2 (q i) (hq i)) f| ≤
      ∑ i : Fin n, |(p i : ℝ) - (q i : ℝ)| := by
  -- Prove `∑ x, |∏_i μ_i(x_i) - ∏_i ν_i(x_i)| ≤ 2 * ∑_i |p_i - q_i|`? Even sharper: `∑ x, max(0, μ
  -- x - ν x)`!
  -- Actually `∑ x, |(μ x).toReal - (ν x).toReal| ≤ ∑ i, (|1 - p_i - (1 - q_i)| + |p_i - q_i|) = 2 *
  -- ∑ |p_i - q_i|`,
  -- AND since `if T x = f x then 0 else 1 ∈ [0, 1]`, we only need `∑_x ((μ x).toReal - (ν
  -- x).toReal) * I_x ≤ ∑ |p_i - q_i|`!
  -- Because `∑_x (μ x - ν x) I_x = ∑_x (μ x - ν x) (I_x - 1/2) ≤ (1/2) ∑_x |μ x - ν x| ≤ ∑_i |p_i -
  -- q_i|`!
  set μ := PMF.pi fun i => bernoulliZMod2 (p i) (hp i)
  set ν := PMF.pi fun i => bernoulliZMod2 (q i) (hq i)
  have hl1 :
      ∑ x : Fin n → ZMod 2, |(μ x).toReal - (ν x).toReal| ≤
        2 * ∑ i : Fin n, |(p i : ℝ) - (q i : ℝ)| := by
    -- Induction on prefix `k ≤ n` for hybrid product distributions `η k`
    let η : ℕ → PMF (Fin n → ZMod 2) := fun k =>
      PMF.pi fun i => if (i : ℕ) < k then bernoulliZMod2 (q i) (hq i)
        else bernoulliZMod2 (p i) (hp i)
    have hη0 : η 0 = μ := by ext x; simp [η, μ]
    have hηn : η n = ν := by
      ext x; simp only [η, ν, PMF.pi_apply]
      refine Finset.prod_congr rfl fun i _ => by simp [i.isLt]
    have hstep : ∀ k (hk : k < n),
        ∑ x : Fin n → ZMod 2, |(η k x).toReal - (η (k + 1) x).toReal| =
          2 * |(p ⟨k, hk⟩ : ℝ) - (q ⟨k, hk⟩ : ℝ)| := by
      intro k hk
      set idx : Fin n := ⟨k, hk⟩
      have hfac : ∀ x : Fin n → ZMod 2,
          |(η k x).toReal - (η (k + 1) x).toReal| =
            (∏ i ∈ Finset.univ.erase idx,
              ((if (i : ℕ) < k then bernoulliZMod2 (q i) (hq i)
                else bernoulliZMod2 (p i) (hp i)) (x i)).toReal) *
            |(bernoulliZMod2 (p idx) (hp idx) (x idx)).toReal -
              (bernoulliZMod2 (q idx) (hq idx) (x idx)).toReal| := fun x => by
        simp only [η, PMF.pi_apply, ENNReal.toReal_prod]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ idx),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ idx)]
        have hsame :
            (∏ i ∈ Finset.univ.erase idx,
              ((if (i : ℕ) < k + 1 then bernoulliZMod2 (q i) (hq i)
                else bernoulliZMod2 (p i) (hp i)) (x i)).toReal) =
              ∏ i ∈ Finset.univ.erase idx,
                ((if (i : ℕ) < k then bernoulliZMod2 (q i) (hq i)
                  else bernoulliZMod2 (p i) (hp i)) (x i)).toReal := by
          refine Finset.prod_congr rfl fun i hi => ?_
          have hne : (i : ℕ) ≠ k := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
          by_cases hlt : (i : ℕ) < k
          · simp [hlt, Nat.lt_succ_of_lt hlt]
          · have hlt2 : ¬(i : ℕ) < k + 1 := by omega
            simp [hlt, hlt2]
        rw [hsame]
        have hk1 : ¬(idx : ℕ) < k := lt_irrefl k
        have hk2 : (idx : ℕ) < k + 1 := Nat.lt_succ_self k
        simp only [hk1, hk2, ↓reduceIte]
        rw [← sub_mul, abs_mul, abs_of_nonneg (Finset.prod_nonneg fun _ _ => ENNReal.toReal_nonneg),
          mul_comm]
      simp_rw [hfac]
      -- Factor sum over `x : Fin n → ZMod 2` via `Fintype.prod_sum`
      have hprod_term : ∀ x : Fin n → ZMod 2,
          (∏ i ∈ Finset.univ.erase idx,
              ((if (i : ℕ) < k then bernoulliZMod2 (q i) (hq i)
                else bernoulliZMod2 (p i) (hp i)) (x i)).toReal) *
            |(bernoulliZMod2 (p idx) (hp idx) (x idx)).toReal -
              (bernoulliZMod2 (q idx) (hq idx) (x idx)).toReal| =
            ∏ i : Fin n,
              if i = idx then
                |(bernoulliZMod2 (p idx) (hp idx) (x i)).toReal -
                  (bernoulliZMod2 (q idx) (hq idx) (x i)).toReal|
              else ((if (i : ℕ) < k then bernoulliZMod2 (q i) (hq i)
                else bernoulliZMod2 (p i) (hp i)) (x i)).toReal := fun x => by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ idx), mul_comm]
        simp only [↓reduceIte]
        congr 1
        refine Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_erase.mp hi).1]
      simp_rw [hprod_term]
      rw [← Fintype.prod_sum (fun (i : Fin n) (b : ZMod 2) =>
        if i = idx then
          |(bernoulliZMod2 (p idx) (hp idx) b).toReal -
            (bernoulliZMod2 (q idx) (hq idx) b).toReal|
        else ((if (i : ℕ) < k then bernoulliZMod2 (q i) (hq i)
          else bernoulliZMod2 (p i) (hp i)) b).toReal),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ idx)]
      have h1 :
          (∑ b : ZMod 2, if idx = idx then
              |(bernoulliZMod2 (p idx) (hp idx) b).toReal -
                (bernoulliZMod2 (q idx) (hq idx) b).toReal|
            else ((if (idx : ℕ) < k then bernoulliZMod2 (q idx) (hq idx)
              else bernoulliZMod2 (p idx) (hp idx)) b).toReal) =
            2 * |(p idx : ℝ) - (q idx : ℝ)| := by
        rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide,
          Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
        simp only [↓reduceIte, bernoulliZMod2_zero_toReal, bernoulliZMod2_one_toReal]
        have : |1 - (p idx : ℝ) - (1 - (q idx : ℝ))| = |(p idx : ℝ) - (q idx : ℝ)| := by
          rw [show 1 - (p idx : ℝ) - (1 - (q idx : ℝ)) = -((p idx : ℝ) - (q idx : ℝ)) by ring,
            abs_neg]
        linarith
      have hrest :
          ∏ i ∈ Finset.univ.erase idx, ∑ b : ZMod 2,
            (if i = idx then
              |(bernoulliZMod2 (p idx) (hp idx) b).toReal -
                (bernoulliZMod2 (q idx) (hq idx) b).toReal|
            else ((if (i : ℕ) < k then bernoulliZMod2 (q i) (hq i)
              else bernoulliZMod2 (p i) (hp i)) b).toReal) = 1 := by
        refine Finset.prod_eq_one fun i hi => ?_
        have hne : i ≠ idx := (Finset.mem_erase.mp hi).1
        simp only [hne, ↓reduceIte, PMF.sum_toReal]
      rw [h1, hrest, mul_one]
    have htele : ∀ m (hm : m ≤ n),
        ∑ x : Fin n → ZMod 2, |(η 0 x).toReal - (η m x).toReal| ≤
          2 * ∑ k ∈ Finset.range m,
            if hk : k < n then |(p ⟨k, hk⟩ : ℝ) - (q ⟨k, hk⟩ : ℝ)| else 0 := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ihm =>
        intro hm
        have htri :
            ∑ x : Fin n → ZMod 2, |(η 0 x).toReal - (η (m + 1) x).toReal| ≤
              (∑ x, |(η 0 x).toReal - (η m x).toReal|) +
              (∑ x, |(η m x).toReal - (η (m + 1) x).toReal|) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_le_sum fun x _ => abs_sub_le _ _ _
        rw [Finset.sum_range_succ, mul_add]
        simp only [show m < n by omega, ↓reduceDIte]
        linarith [ihm (by omega), hstep m (by omega)]
    have hfin := htele n le_rfl
    rw [hη0, hηn] at hfin
    refine hfin.trans_eq ?_
    congr 1
    rw [← Fin.sum_univ_eq_sum_range
      (fun k => if hk : k < n then |(p ⟨k, hk⟩ : ℝ) - (q ⟨k, hk⟩ : ℝ)| else 0) n]
    refine Finset.sum_congr rfl fun i _ => by simp [i.isLt]
  -- Convert `L_1` bound to `errProb` difference using `I_x - 1/2 ∈ {-1/2, +1/2}`
  rw [ParityTree.errProb_eq_sum, ParityTree.errProb_eq_sum, ← Finset.sum_sub_distrib]
  have hzero_sum : ∑ x : Fin n → ZMod 2, ((μ x).toReal - (ν x).toReal) * (1 / 2 : ℝ) = 0 := by
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, PMF.sum_toReal, PMF.sum_toReal, sub_self,
      zero_mul]
  have hshift :
      (∑ x : Fin n → ZMod 2, ((μ x).toReal * (if T.eval x = f x then (0 : ℝ) else 1) -
          (ν x).toReal * (if T.eval x = f x then (0 : ℝ) else 1))) =
        ∑ x : Fin n → ZMod 2, ((μ x).toReal - (ν x).toReal) *
          ((if T.eval x = f x then (0 : ℝ) else 1) - 1 / 2) := by
    have : ∀ x : Fin n → ZMod 2,
        (μ x).toReal * (if T.eval x = f x then (0 : ℝ) else 1) -
          (ν x).toReal * (if T.eval x = f x then (0 : ℝ) else 1) =
        ((μ x).toReal - (ν x).toReal) * ((if T.eval x = f x then (0 : ℝ) else 1) - 1 / 2) +
          ((μ x).toReal - (ν x).toReal) * (1 / 2 : ℝ) := fun x => by ring
    simp_rw [this, Finset.sum_add_distrib, hzero_sum, add_zero]
  rw [hshift]
  calc
    |∑ x, ((μ x).toReal - (ν x).toReal) * ((if T.eval x = f x then (0 : ℝ) else 1) - 1 / 2)|
      ≤ ∑ x, |((μ x).toReal - (ν x).toReal) * ((if T.eval x = f x then (0 : ℝ) else 1) - 1 / 2)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ = (1 / 2 : ℝ) * ∑ x, |(μ x).toReal - (ν x).toReal| := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [abs_mul]; split_ifs <;> norm_num <;> ring
    _ ≤ ∑ i : Fin n, |(p i : ℝ) - (q i : ℝ)| := by linarith

/-- **Claim (`claim:random_f_dprod`)**: For every `n ≥ 200`, a random sparse function
`f ~ randBoolFunDist n` satisfies `D^×(f) ≤ 20000` with probability at least `1 - exp(-20 n)`. -/
theorem random_f_dprod (n : ℕ) (hn : 200 ≤ n) :
    (∑ f : (Fin n → ZMod 2) → Bool,
        if 20000 < prodDistComplexity (1 / 3) f then (randBoolFunDist n f).toReal else 0) ≤
      Real.exp (-20 * (n : ℝ)) := by
  classical
  have hn0 : 0 < n := by omega
  -- Grid of `0`-biased product distributions `a : Fin n → Fin (5 * n + 1)` with `p_i = a_i / (10
  -- n)`
  let gridP : (Fin n → Fin (5 * n + 1)) → Fin n → ℝ≥0 := fun a i =>
    ⟨((a i : ℕ) : ℝ) / (10 * (n : ℝ)), by positivity⟩
  have hgridP_le : ∀ (a : Fin n → Fin (5 * n + 1)) (i : Fin n), gridP a i ≤ 1 := fun a i => by
    change ((a i : ℕ) : ℝ) / (10 * (n : ℝ)) ≤ 1
    rw [div_le_one (by positivity)]
    have : (a i : ℕ) ≤ 5 * n := by omega
    have : ((a i : ℕ) : ℝ) ≤ 5 * (n : ℝ) := by exact_mod_cast this
    linarith
  have hgridP_half : ∀ (a : Fin n → Fin (5 * n + 1)) (i : Fin n), (gridP a i : ℝ) ≤ 1 / 2 :=
    fun a i => by
      change ((a i : ℕ) : ℝ) / (10 * (n : ℝ)) ≤ 1 / 2
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (a i : ℕ) ≤ 5 * n := by omega
      have : ((a i : ℕ) : ℝ) ≤ 5 * (n : ℝ) := by exact_mod_cast this
      linarith
  let gridDist : (Fin n → Fin (5 * n + 1)) → PMF (Fin n → ZMod 2) := fun a =>
    PMF.pi fun i => bernoulliZMod2 (gridP a i) (hgridP_le a i)
  -- Step 1: If `distComplexity 0.22 f (gridDist a) ≤ 20000` for ALL `a`, then every `0`-biased
  -- product distribution `μ` has `distComplexity (1/3) f μ ≤ 20000`!
  have hround : ∀ f : (Fin n → ZMod 2) → Bool,
      (∀ a : Fin n → Fin (5 * n + 1), distComplexity (22 / 100) f (gridDist a) ≤ 20000) →
      ∀ μ : PMF (Fin n → ZMod 2), IsProductDist μ → IsZeroBiased μ →
        distComplexity (1 / 3) f μ ≤ 20000 := by
    intro f hgrid μ hprod hzb
    obtain ⟨π, rfl⟩ := hprod
    -- Extract parameters `p_i = (π i 1).toReal ∈ [0, 1/2]`
    let p : Fin n → ℝ≥0 := fun i => ⟨(π i 1).toReal, ENNReal.toReal_nonneg⟩
    have hp_le : ∀ i, p i ≤ 1 := fun i => by
      change (π i 1).toReal ≤ 1
      have hsum := PMF.sum_toReal (π i)
      rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide,
        Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)] at hsum
      linarith [ENNReal.toReal_nonneg (a := π i 0)]
    have hp_half : ∀ i, (p i : ℝ) ≤ 1 / 2 := fun i => by
      have h0 := hzb i
      rw [map_eval_pi] at h0
      have hsum := PMF.sum_toReal (π i)
      rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide,
        Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)] at hsum
      change (π i 1).toReal ≤ 1 / 2
      linarith
    have hμ_eq : (PMF.pi π) = PMF.pi fun i => bernoulliZMod2 (p i) (hp_le i) := by
      ext x
      simp only [PMF.pi_apply]
      refine Finset.prod_congr rfl fun i _ => ?_
      rcases zmod2_eq_zero_or_one (x i) with h | h
      · rw [h, bernoulliZMod2_zero]
        have hsum := PMF.sum_toReal (π i)
        rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide,
          Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)] at hsum
        rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top (π i) 0)]
        have hsub : ((1 - p i : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (1 - (p i : ℝ)) := by
          rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_sub (hp_le i), NNReal.coe_one]
        rw [hsub]
        congr 1; change (π i 0).toReal = 1 - (π i 1).toReal; linarith
      · rw [h, bernoulliZMod2_one, ← ENNReal.ofReal_toReal (PMF.apply_ne_top (π i) 1),
          ← ENNReal.ofReal_coe_nnreal]; rfl
    let a : Fin n → Fin (5 * n + 1) := fun i =>
      ⟨Nat.ceil (10 * (n : ℝ) * (p i : ℝ)), by
        have hle : 10 * (n : ℝ) * (p i : ℝ) ≤ (5 * n : ℕ) := by
          push_cast; nlinarith [hp_half i]
        have hc : Nat.ceil (10 * (n : ℝ) * (p i : ℝ)) ≤ 5 * n := Nat.ceil_le.mpr hle
        omega⟩
    have hdiff : ∀ i : Fin n, |(p i : ℝ) - (gridP a i : ℝ)| ≤ (10 * (n : ℝ))⁻¹ := fun i => by
      have hlo : (p i : ℝ) ≤ (gridP a i : ℝ) := by
        change (p i : ℝ) ≤ (Nat.ceil (10 * (n : ℝ) * (p i : ℝ)) : ℝ) / (10 * (n : ℝ))
        rw [le_div_iff₀ (by positivity)]
        have := Nat.le_ceil (10 * (n : ℝ) * (p i : ℝ)); linarith
      have hhi : (gridP a i : ℝ) ≤ (p i : ℝ) + (10 * (n : ℝ))⁻¹ := by
        change (Nat.ceil (10 * (n : ℝ) * (p i : ℝ)) : ℝ) / (10 * (n : ℝ)) ≤
          (p i : ℝ) + (10 * (n : ℝ))⁻¹
        have hc : (Nat.ceil (10 * (n : ℝ) * (p i : ℝ)) : ℝ) ≤
            10 * (n : ℝ) * (p i : ℝ) + 1 :=
          (Nat.ceil_lt_add_one (by positivity)).le
        have hpos : (0 : ℝ) < 10 * (n : ℝ) := by positivity
        rw [div_le_iff₀ hpos]
        have hinv : (10 * (n : ℝ))⁻¹ * (10 * (n : ℝ)) = 1 := inv_mul_cancel₀ hpos.ne'
        nlinarith
      rw [abs_le]; constructor <;> linarith
    obtain ⟨T, hTerr, hTdep⟩ := exists_errProb_le_depth_eq_distComplexity
      (by norm_num : (0 : ℝ) ≤ 22 / 100) f (gridDist a)
    have herr_μ : T.errProb (PMF.pi π) f ≤ 1 / 3 := by
      rw [hμ_eq]
      have habs := abs_errProb_sub_le_sum_abs_param p (gridP a) hp_le (hgridP_le a) T f
      have hsum_le : ∑ i : Fin n, |(p i : ℝ) - (gridP a i : ℝ)| ≤ 1 / 10 := by
        calc
          ∑ i : Fin n, |(p i : ℝ) - (gridP a i : ℝ)|
            ≤ ∑ _i : Fin n, (10 * (n : ℝ))⁻¹ := Finset.sum_le_sum fun i _ => hdiff i
          _ = (n : ℝ) * (10 * (n : ℝ))⁻¹ := by simp
          _ = 1 / 10 := by field_simp
      linarith [(abs_le.mp habs).2]
    exact (distComplexity_le_depth herr_μ).trans (hTdep.le.trans (hgrid a))
  -- Step 2: Bound the bad probability for a SINGLE grid point `a : Fin n → Fin (5 * n + 1)`
  set q : ℝ := (randFunProb n : ℝ)
  set lam : ℝ := (85 / 100 : ℝ) * (n : ℝ) * Real.log 2
  have hln2_ge : (68 / 100 : ℝ) ≤ Real.log 2 := by
    rw [Real.le_log_iff_exp_le (by norm_num : (0 : ℝ) < 2)]
    have hstep : Real.exp (68 / 2000 : ℝ) ≤ (2000 / 1932 : ℝ) := by
      have h1 : (1932 / 2000 : ℝ) ≤ Real.exp (-(68 / 2000 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(68 / 2000 : ℝ))]
      rw [Real.exp_neg] at h1
      have h2 := inv_anti₀ (by norm_num : (0 : ℝ) < 1932 / 2000) h1
      rw [inv_inv] at h2
      linarith
    have hpow : Real.exp (68 / 100 : ℝ) ≤ (2000 / 1932 : ℝ) ^ 20 := by
      have h20 : (Real.exp (68 / 2000 : ℝ)) ^ 20 = Real.exp (68 / 100 : ℝ) := by
        rw [← Real.exp_nat_mul]; congr 1; norm_num
      rw [← h20]
      exact pow_le_pow_left₀ (Real.exp_pos _).le hstep 20
    have hnum : (2000 / 1932 : ℝ) ^ 20 ≤ 2 := by norm_num
    linarith
  have hlam_pos : 0 < lam := by
    have : 0 < Real.log 2 := by linarith
    positivity
  have hq_exp : q * Real.exp lam ≤ 1 := by
    have h1 : Real.exp lam = (2 : ℝ) ^ ((85 / 100 : ℝ) * (n : ℝ)) := by
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      congr 1; simp only [lam]; ring
    rw [h1, show q = (2 : ℝ) ^ (-(9 / 10 : ℝ) * (n : ℝ)) from rfl,
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    calc
      (2 : ℝ) ^ (-(9 / 10 : ℝ) * (n : ℝ) + (85 / 100 : ℝ) * (n : ℝ))
        ≤ (2 : ℝ) ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 1 := Real.rpow_zero 2
  have hrate : (11 / 100 : ℝ) * (n : ℝ) ≤ lam * (1 / 5 : ℝ) - q * (Real.exp lam - 1) := by
    have h1 : (115 / 1000 : ℝ) * (n : ℝ) ≤ lam * (1 / 5 : ℝ) := by
      simp only [lam]; nlinarith
    have h2 : q * (Real.exp lam - 1) ≤ 1 := by
      have : 0 ≤ q := (randFunProb n).coe_nonneg
      linarith
    have hn_r : (200 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  -- Case 1: `100 * n ≤ ∑ i, a i` -> `Pr[D_{0.22}(f, gridDist a) > 20000] ≤ exp(-22 * ∑ a_i)`
  have hcase1 : ∀ a : Fin n → Fin (5 * n + 1), 100 * n ≤ ∑ i : Fin n, (a i : ℕ) →
      (∑ f : (Fin n → ZMod 2) → Bool,
          if 20000 < distComplexity (22 / 100) f (gridDist a) then
            (randBoolFunDist n f).toReal else 0) ≤
        Real.exp (-22 * ((∑ i : Fin n, (a i : ℕ) : ℕ) : ℝ)) := by
    intro a hsum_ge
    set S_p : ℝ := ∑ i : Fin n, (gridP a i : ℝ)
    have hSp_eq : S_p = ((∑ i : Fin n, (a i : ℕ) : ℕ) : ℝ) / (10 * (n : ℝ)) := by
      rw [Nat.cast_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => rfl
    have hSp_ge10 : 10 ≤ S_p := by
      rw [hSp_eq, le_div_iff₀ (by positivity)]
      have : (100 * n : ℕ) ≤ ∑ i : Fin n, (a i : ℕ) := hsum_ge
      have h' : (100 * (n : ℝ)) ≤ ((∑ i : Fin n, (a i : ℕ) : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    set M : ℝ := Real.exp (-S_p)
    have hM_pos : 0 < M := Real.exp_pos _
    have hmax_le : ∀ x : Fin n → ZMod 2, (gridDist a x).toReal ≤ M := fun x => by
      simp only [gridDist, PMF.pi_apply, ENNReal.toReal_prod, M, S_p]
      rw [← Finset.sum_neg_distrib, Real.exp_sum]
      gcongr with i _
      rcases zmod2_eq_zero_or_one (x i) with h | h
      · rw [h, bernoulliZMod2_zero_toReal]
        linarith [Real.add_one_le_exp (-(gridP a i : ℝ))]
      · rw [h, bernoulliZMod2_one_toReal]
        have hh := hgridP_half a i
        have h1 : (gridP a i : ℝ) ≤ 1 - (gridP a i : ℝ) := by linarith
        linarith [Real.add_one_le_exp (-(gridP a i : ℝ))]
    -- If `∑ x, (gridDist a x).toReal * 1_{f x} < 1 / 5`, constant `false` tree has error `< 0.22`!
    have htriv : ∀ f : (Fin n → ZMod 2) → Bool,
        20000 < distComplexity (22 / 100) f (gridDist a) →
        (1 / 5 : ℝ) ≤ ∑ x : Fin n → ZMod 2, (gridDist a x).toReal * if f x then (1 : ℝ) else 0 := by
      intro f hgt
      by_contra! hlt
      have herr0 : (ParityTree.leaf false : ParityTree (Fin n) Bool).errProb (gridDist a) f ≤
          22 / 100 := by
        rw [ParityTree.errProb_eq_sum]
        have heq : (∑ x : Fin n → ZMod 2, (gridDist a x).toReal *
            if (ParityTree.leaf false : ParityTree (Fin n) Bool).eval x = f x then (0 : ℝ) else 1) =
            ∑ x : Fin n → ZMod 2, (gridDist a x).toReal * if f x then (1 : ℝ) else 0 :=
          Finset.sum_congr rfl fun x _ => by cases f x <;> simp [ParityTree.eval_leaf]
        rw [heq]; linarith
      have hd0 : distComplexity (22 / 100) f (gridDist a) ≤ 0 :=
        (distComplexity_le_depth herr0).trans (by simp [ParityTree.depth_leaf])
      omega
    have htail := randBoolFunDist_weighted_upper_tail n (fun x => (gridDist a x).toReal)
      (M := M) (W := 1) (t := 1 / 5) (lam := lam)
      (fun _ => ENNReal.toReal_nonneg) hmax_le hM_pos (by rw [PMF.sum_toReal]) hlam_pos
    have hmono :
        (∑ f : (Fin n → ZMod 2) → Bool,
            if 20000 < distComplexity (22 / 100) f (gridDist a) then
              (randBoolFunDist n f).toReal else 0) ≤
          ∑ f : (Fin n → ZMod 2) → Bool,
            if (1 / 5 : ℝ) ≤ ∑ x, (gridDist a x).toReal * if f x then (1 : ℝ) else 0 then
              (randBoolFunDist n f).toReal else 0 := by
      refine Finset.sum_le_sum fun f _ => ?_
      by_cases h : 20000 < distComplexity (22 / 100) f (gridDist a)
      · simp only [h, htriv f h, ↓reduceIte, le_rfl]
      · simp only [h, ↓reduceIte]; split_ifs <;> positivity
    refine (hmono.trans htail).trans (Real.exp_le_exp.mpr ?_)
    -- Show `exp(S_p) ≥ 2000 * S_p` for `S_p ≥ 10` using `(65/24)^10 ≥ 20000`.
    have hexp1 : (65 / 24 : ℝ) ≤ Real.exp 1 := by
      have := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num) 5
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero, pow_one,
        Nat.cast_one, div_one, zero_add] at this
      norm_num at this; linarith
    have hexp10 : (20000 : ℝ) ≤ Real.exp 10 := by
      have hpow : (65 / 24 : ℝ) ^ 10 ≤ Real.exp 1 ^ 10 :=
        pow_le_pow_left₀ (by positivity) hexp1 10
      rw [← Real.exp_nat_mul] at hpow
      norm_num at hpow ⊢
      linarith
    have hexpSp : 2000 * S_p ≤ Real.exp S_p := by
      have h1 : Real.exp S_p = Real.exp 10 * Real.exp (S_p - 10) := by
        rw [← Real.exp_add]; congr 1; ring
      have h2 : 1 + (S_p - 10) ≤ Real.exp (S_p - 10) := by
        linarith [Real.add_one_le_exp (S_p - 10)]
      rw [h1]; nlinarith
    have hinvM : M⁻¹ = Real.exp S_p := by simp [M, Real.exp_neg]
    have hrew : -(lam * (1 / 5 : ℝ) / M) + q * (Real.exp lam - 1) * 1 / M =
        -M⁻¹ * (lam * (1 / 5 : ℝ) - q * (Real.exp lam - 1)) := by ring
    rw [hrew, hinvM]
    have hmul : 2000 * S_p * ((11 / 100 : ℝ) * (n : ℝ)) ≤
        Real.exp S_p * (lam * (1 / 5 : ℝ) - q * (Real.exp lam - 1)) := by
      have h1 : 0 ≤ (11 / 100 : ℝ) * (n : ℝ) := by positivity
      have h2 : 0 ≤ Real.exp S_p := (Real.exp_pos _).le
      nlinarith
    have hSp_n : 2000 * S_p * ((11 / 100 : ℝ) * (n : ℝ)) =
        22 * ((∑ i : Fin n, (a i : ℕ) : ℕ) : ℝ) := by
      rw [hSp_eq]; field_simp; ring
    linarith
  -- Case 2: `∑ i, a i < 100 * n` -> `Pr[D_{0.22}(f, gridDist a) > 20000] ≤ exp(-110 * n)`
  have hcase2 : ∀ a : Fin n → Fin (5 * n + 1),
      (∑ f : (Fin n → ZMod 2) → Bool,
          if 20000 < distComplexity (22 / 100) f (gridDist a) then
            (randBoolFunDist n f).toReal else 0) ≤
        Real.exp (-110 * (n : ℝ)) := by
    intro a
    -- Collect all inputs with mass `> 1 / 1000` (there are at most `1000` of them).
    let heavySet : Finset (Fin n → ZMod 2) :=
      Finset.univ.filter fun x => (1 / 1000 : ℝ) < (gridDist a x).toReal
    let topList : List (Fin n → ZMod 2) := heavySet.toList
    have htop_len : topList.length ≤ 1000 := by
      rw [Finset.length_toList]
      by_contra! hgt
      have hsum : (1 : ℝ) < ∑ x ∈ heavySet, (gridDist a x).toReal := by
        calc
          (1 : ℝ) < (heavySet.card : ℝ) * (1 / 1000 : ℝ) := by
              have : (1000 : ℝ) < (heavySet.card : ℝ) := by exact_mod_cast hgt
              linarith
          _ = ∑ _x ∈ heavySet, (1 / 1000 : ℝ) := by simp
          _ ≤ ∑ x ∈ heavySet, (gridDist a x).toReal :=
              Finset.sum_le_sum fun x hx => (Finset.mem_filter.mp hx).2.le
      have hle1 : ∑ x ∈ heavySet, (gridDist a x).toReal ≤ 1 := by
        rw [← PMF.sum_toReal (gridDist a)]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun _ _ _ => ENNReal.toReal_nonneg)
      linarith
    have hout_le : ∀ x : Fin n → ZMod 2, x ∉ topList → (gridDist a x).toReal ≤ 1 / 1000 := by
      intro x hx
      have hnot : x ∉ heavySet := fun h => hx (Finset.mem_toList.mpr h)
      simp only [heavySet, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
      exact hnot
    -- If `∑_{x ∉ topList} μ(x) 1_{f x} < 1 / 5`, then `listLookupRandTree 20 f topList` gives
    -- `distComplexity 0.22 f (gridDist a) ≤ 20000`!
    have hgood : ∀ f : (Fin n → ZMod 2) → Bool,
        20000 < distComplexity (22 / 100) f (gridDist a) →
        (1 / 5 : ℝ) ≤ ∑ x : Fin n → ZMod 2,
          (if x ∈ topList then (0 : ℝ) else (gridDist a x).toReal) *
            if f x then (1 : ℝ) else 0 := by
      intro f hgt
      by_contra! hlt
      let cT := listLookupRandTree 20 f topList
      let g : (Fin n → ZMod 2) → Bool := fun x => if x ∈ topList then f x else false
      have hcT_err : cT.errProb (gridDist a) f ≤ 22 / 100 := by
        rw [cT.errProb_eq_expect_pointwiseErr]
        have htri : ∀ x : Fin n → ZMod 2,
            cT.pointwiseErr f x ≤ cT.pointwiseErr g x + if g x = f x then (0 : ℝ) else 1 :=
              fun x => by
          rw [RandParityTree.pointwiseErr_eq_sum, RandParityTree.pointwiseErr_eq_sum]
          by_cases hgf : g x = f x
          · simp [hgf]
          · simp only [hgf, ↓reduceIte]
            have hle1 : cT.pointwiseErr f x ≤ 1 := cT.pointwiseErr_le_one f x
            have hnn : 0 ≤ cT.pointwiseErr g x := cT.pointwiseErr_nonneg g x
            rw [RandParityTree.pointwiseErr_eq_sum] at hle1 hnn
            linarith
        have hsum_bd :
            (∑ x, (gridDist a x).toReal * cT.pointwiseErr f x) ≤
              (∑ x, (gridDist a x).toReal * cT.pointwiseErr g x) +
              (∑ x, (gridDist a x).toReal * if g x = f x then (0 : ℝ) else 1) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun x _ => ?_
          rw [← mul_add]
          exact mul_le_mul_of_nonneg_left (htri x) ENNReal.toReal_nonneg
        have hp1 : (∑ x, (gridDist a x).toReal * cT.pointwiseErr g x) ≤
            (1000 : ℝ) * (2 : ℝ)⁻¹ ^ 20 := by
          calc
            ∑ x, (gridDist a x).toReal * cT.pointwiseErr g x
              ≤ ∑ x, (gridDist a x).toReal * ((topList.length : ℝ) * (2 : ℝ)⁻¹ ^ 20) :=
                  Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
                    (listLookupRandTree_pointwiseErr 20 f topList x) ENNReal.toReal_nonneg
            _ = (topList.length : ℝ) * (2 : ℝ)⁻¹ ^ 20 := by
                  rw [← Finset.sum_mul, PMF.sum_toReal, one_mul]
            _ ≤ (1000 : ℝ) * (2 : ℝ)⁻¹ ^ 20 := by
                  have : (topList.length : ℝ) ≤ 1000 := by exact_mod_cast htop_len
                  gcongr
        have hp2 : (∑ x, (gridDist a x).toReal * if g x = f x then (0 : ℝ) else 1) =
            ∑ x, (if x ∈ topList then (0 : ℝ) else (gridDist a x).toReal) *
              if f x then (1 : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun x _ => ?_
          by_cases hx : x ∈ topList
          · simp [g, hx]
          · cases hfx : f x <;> simp [g, hx, hfx]
        have hnum : (1000 : ℝ) * (2 : ℝ)⁻¹ ^ 20 ≤ 2 / 100 := by norm_num
        linarith
      obtain ⟨T, hTsupp, hTerr⟩ := cT.exists_mem_support_errProb_le (gridDist a) f
      have hTdep : T.depth ≤ 20000 := by
        calc T.depth ≤ cT.depth := RandParityTree.le_depth hTsupp
          _ ≤ 20 * topList.length := listLookupRandTree_depth_le 20 f topList
          _ ≤ 20000 := by omega
      have hdc : distComplexity (22 / 100) f (gridDist a) ≤ 20000 :=
        (distComplexity_le_depth (hTerr.trans hcT_err)).trans hTdep
      omega
    have htail := randBoolFunDist_weighted_upper_tail n
      (fun x => if x ∈ topList then (0 : ℝ) else (gridDist a x).toReal)
      (M := 1 / 1000) (W := 1) (t := 1 / 5) (lam := lam)
      (fun x => by split_ifs <;> positivity)
      (fun x => by
        by_cases hx : x ∈ topList
        · simp [hx]
        · simp only [hx, ↓reduceIte]; exact hout_le x hx)
      (by norm_num)
      (by
        calc
          ∑ x, (if x ∈ topList then (0 : ℝ) else (gridDist a x).toReal)
            ≤ ∑ x, (gridDist a x).toReal :=
              Finset.sum_le_sum fun x _ => by
                split_ifs
                · exact ENNReal.toReal_nonneg
                · exact le_rfl
          _ = 1 := PMF.sum_toReal _)
      hlam_pos
    have hmono :
        (∑ f : (Fin n → ZMod 2) → Bool,
            if 20000 < distComplexity (22 / 100) f (gridDist a) then
              (randBoolFunDist n f).toReal else 0) ≤
          ∑ f : (Fin n → ZMod 2) → Bool,
            if (1 / 5 : ℝ) ≤ ∑ x, (if x ∈ topList then (0 : ℝ) else (gridDist a x).toReal) *
                if f x then (1 : ℝ) else 0 then
              (randBoolFunDist n f).toReal else 0 := by
      refine Finset.sum_le_sum fun f _ => ?_
      by_cases h : 20000 < distComplexity (22 / 100) f (gridDist a)
      · have hg := hgood f h
        simp only [h, hg, ↓reduceIte, le_rfl]
      · simp only [h, ↓reduceIte]; split_ifs <;> positivity
    refine (hmono.trans htail).trans (Real.exp_le_exp.mpr ?_)
    have hrew : -(lam * (1 / 5 : ℝ) / (1 / 1000 : ℝ)) +
        q * (Real.exp lam - 1) * 1 / (1 / 1000 : ℝ) =
        -1000 * (lam * (1 / 5 : ℝ) - q * (Real.exp lam - 1)) := by ring
    rw [hrew]; linarith
  -- Step 3: Union bound over ALL grid points `a : Fin n → Fin (5 * n + 1)` gives `≤ exp(-38 n)`
  have hone_orthant :
      (∑ f : (Fin n → ZMod 2) → Bool,
          if ∃ a : Fin n → Fin (5 * n + 1), 20000 < distComplexity (22 / 100) f (gridDist a) then
            (randBoolFunDist n f).toReal else 0) ≤
        Real.exp (-38 * (n : ℝ)) := by
    have hu :
        (∑ f : (Fin n → ZMod 2) → Bool,
            if ∃ a : Fin n → Fin (5 * n + 1), 20000 < distComplexity (22 / 100) f (gridDist a) then
              (randBoolFunDist n f).toReal else 0) ≤
          ∑ a : Fin n → Fin (5 * n + 1), ∑ f : (Fin n → ZMod 2) → Bool,
            if 20000 < distComplexity (22 / 100) f (gridDist a) then
              (randBoolFunDist n f).toReal else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun f _ => ?_
      by_cases h : ∃ a : Fin n → Fin (5 * n + 1), 20000 < distComplexity (22 / 100) f (gridDist a)
      · obtain ⟨a, ha⟩ := h
        simp only [show ∃ a, 20000 < distComplexity (22 / 100) f (gridDist a) from ⟨a, ha⟩,
          ↓reduceIte]
        calc
          (randBoolFunDist n f).toReal
            = if 20000 < distComplexity (22 / 100) f (gridDist a) then
                (randBoolFunDist n f).toReal else 0 := by simp [ha]
          _ ≤ ∑ a' : Fin n → Fin (5 * n + 1),
                if 20000 < distComplexity (22 / 100) f (gridDist a') then
                  (randBoolFunDist n f).toReal else 0 :=
                Finset.single_le_sum
                  (f := fun a' => if 20000 < distComplexity (22 / 100) f (gridDist a') then
                    (randBoolFunDist n f).toReal else 0)
                  (fun _ _ => by split_ifs <;> positivity) (Finset.mem_univ a)
      · simp only [h, ↓reduceIte]
        exact Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
    set G1 : Finset (Fin n → Fin (5 * n + 1)) :=
      Finset.univ.filter fun a => 100 * n ≤ ∑ i : Fin n, (a i : ℕ)
    set G2 : Finset (Fin n → Fin (5 * n + 1)) :=
      Finset.univ.filter fun a => ¬100 * n ≤ ∑ i : Fin n, (a i : ℕ)
    have hG1 :
        (∑ a ∈ G1, ∑ f : (Fin n → ZMod 2) → Bool,
            if 20000 < distComplexity (22 / 100) f (gridDist a) then
              (randBoolFunDist n f).toReal else 0) ≤ Real.exp (-190 * (n : ℝ)) := by
      have hgeom : (∑ k : Fin (5 * n + 1), Real.exp (-20 * ((k : ℕ) : ℝ))) ≤ 2 := by
        have hstep : ∀ k : Fin (5 * n + 1), Real.exp (-20 * ((k : ℕ) : ℝ)) ≤
          (2 : ℝ)⁻¹ ^ (k : ℕ) := by
          intro k
          have h1 : Real.exp (-20 : ℝ) ≤ (2 : ℝ)⁻¹ := by
            rw [Real.exp_neg, inv_le_inv₀ (Real.exp_pos _) (by norm_num)]
            linarith [Real.add_one_le_exp (20 : ℝ)]
          calc
            Real.exp (-20 * ((k : ℕ) : ℝ)) = (Real.exp (-20 : ℝ)) ^ (k : ℕ) := by
              rw [← Real.exp_nat_mul]; congr 1; ring
            _ ≤ (2 : ℝ)⁻¹ ^ (k : ℕ) := pow_le_pow_left₀ (Real.exp_pos _).le h1 _
        calc
          ∑ k : Fin (5 * n + 1), Real.exp (-20 * ((k : ℕ) : ℝ))
            ≤ ∑ k : Fin (5 * n + 1), (2 : ℝ)⁻¹ ^ (k : ℕ) := Finset.sum_le_sum fun k _ => hstep k
          _ = ∑ k ∈ Finset.range (5 * n + 1), (2 : ℝ)⁻¹ ^ k :=
                Fin.sum_univ_eq_sum_range (fun k => (2 : ℝ)⁻¹ ^ k) (5 * n + 1)
          _ = ((2 : ℝ)⁻¹ ^ (5 * n + 1) - 1) / ((2 : ℝ)⁻¹ - 1) :=
                geom_sum_eq (show (2 : ℝ)⁻¹ ≠ 1 by norm_num) (5 * n + 1)
          _ ≤ 2 := by
                have h0 : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (5 * n + 1) := by positivity
                rw [div_le_iff_of_neg (by norm_num : (2 : ℝ)⁻¹ - 1 < 0)]
                linarith
      calc
        ∑ a ∈ G1, ∑ f, _
          ≤ ∑ a ∈ G1, Real.exp (-22 * ((∑ i : Fin n, (a i : ℕ) : ℕ) : ℝ)) :=
              Finset.sum_le_sum fun a ha => hcase1 a (Finset.mem_filter.mp ha).2
        _ ≤ ∑ a ∈ G1, Real.exp (-200 * (n : ℝ)) *
              Real.exp (-20 * ((∑ i : Fin n, (a i : ℕ) : ℕ) : ℝ)) := by
              refine Finset.sum_le_sum fun a ha => ?_
              rw [← Real.exp_add]
              apply Real.exp_le_exp.mpr
              have hge : (100 * (n : ℝ)) ≤ ((∑ i : Fin n, (a i : ℕ) : ℕ) : ℝ) := by
                exact_mod_cast (Finset.mem_filter.mp ha).2
              linarith
        _ ≤ Real.exp (-200 * (n : ℝ)) *
              ∑ a : Fin n → Fin (5 * n + 1),
                Real.exp (-20 * ((∑ i : Fin n, (a i : ℕ) : ℕ) : ℝ)) := by
              rw [← Finset.mul_sum]
              exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.subset_univ _) (fun _ _ _ => (Real.exp_pos _).le)) (Real.exp_pos _).le
        _ = Real.exp (-200 * (n : ℝ)) *
              (∑ k : Fin (5 * n + 1), Real.exp (-20 * ((k : ℕ) : ℝ))) ^ n := by
              congr 1
              have hprod : ∀ a : Fin n → Fin (5 * n + 1),
                  Real.exp (-20 * ((∑ i : Fin n, (a i : ℕ) : ℕ) : ℝ)) =
                    ∏ i : Fin n, Real.exp (-20 * ((a i : ℕ) : ℝ)) := fun a => by
                rw [← Real.exp_sum, Nat.cast_sum, Finset.mul_sum]
              simp_rw [hprod]
              rw [← Fintype.prod_sum
                  (fun (_ : Fin n) (k : Fin (5 * n + 1)) => Real.exp (-20 * ((k : ℕ) : ℝ))),
                Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ ≤ Real.exp (-200 * (n : ℝ)) * (2 : ℝ) ^ n := by
              gcongr
        _ ≤ Real.exp (-190 * (n : ℝ)) := by
              have h2e : (2 : ℝ) ^ n ≤ Real.exp (n : ℝ) := by
                have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
                calc (2 : ℝ) ^ n ≤ Real.exp 1 ^ n := pow_le_pow_left₀ (by norm_num) h2 n
                  _ = Real.exp (n : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
              calc
                Real.exp (-200 * (n : ℝ)) * (2 : ℝ) ^ n
                  ≤ Real.exp (-200 * (n : ℝ)) * Real.exp (n : ℝ) := by gcongr
                _ = Real.exp (-199 * (n : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
                _ ≤ Real.exp (-190 * (n : ℝ)) := Real.exp_le_exp.mpr (by linarith)
    have hG2 :
        (∑ a ∈ G2, ∑ f : (Fin n → ZMod 2) → Bool,
            if 20000 < distComplexity (22 / 100) f (gridDist a) then
              (randBoolFunDist n f).toReal else 0) ≤ Real.exp (-39 * (n : ℝ)) := by
      have hG2_card : (G2.card : ℝ) ≤ (2 : ℝ) ^ (101 * n) := by
        have hgeom2 : (∑ k : Fin (5 * n + 1), (2 : ℝ)⁻¹ ^ (k : ℕ)) ≤ 2 := by
          rw [Fin.sum_univ_eq_sum_range (fun k => (2 : ℝ)⁻¹ ^ k) (5 * n + 1),
            geom_sum_eq (show (2 : ℝ)⁻¹ ≠ 1 by norm_num) (5 * n + 1)]
          have h0 : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (5 * n + 1) := by positivity
          rw [div_le_iff_of_neg (by norm_num : (2 : ℝ)⁻¹ - 1 < 0)]
          linarith
        calc
          (G2.card : ℝ) = ∑ _a ∈ G2, (1 : ℝ) := by simp
          _ ≤ ∑ a ∈ G2, (2 : ℝ) ^ (100 * n) * (2 : ℝ)⁻¹ ^ (∑ i : Fin n, (a i : ℕ)) := by
                refine Finset.sum_le_sum fun a ha => ?_
                have hlt : ∑ i : Fin n, (a i : ℕ) ≤ 100 * n := by
                  have := (Finset.mem_filter.mp ha).2; omega
                have hle : (2 : ℝ) ^ (∑ i : Fin n, (a i : ℕ)) ≤ (2 : ℝ) ^ (100 * n) :=
                  pow_le_pow_right₀ (by norm_num) hlt
                rw [inv_pow, ← div_eq_mul_inv, one_le_div (by positivity)]
                exact hle
          _ ≤ (2 : ℝ) ^ (100 * n) * ∑ a : Fin n → Fin (5 * n + 1),
                (2 : ℝ)⁻¹ ^ (∑ i : Fin n, (a i : ℕ)) := by
                rw [← Finset.mul_sum]
                exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
                  (Finset.subset_univ _) (fun _ _ _ => by positivity)) (by positivity)
          _ = (2 : ℝ) ^ (100 * n) * (∑ k : Fin (5 * n + 1), (2 : ℝ)⁻¹ ^ (k : ℕ)) ^ n := by
                congr 1
                have hprod : ∀ a : Fin n → Fin (5 * n + 1),
                    (2 : ℝ)⁻¹ ^ (∑ i : Fin n, (a i : ℕ)) =
                      ∏ i : Fin n, (2 : ℝ)⁻¹ ^ (a i : ℕ) := fun a => by
                  rw [Finset.prod_pow_eq_pow_sum]
                simp_rw [hprod]
                rw [← Fintype.prod_sum
                    (fun (_ : Fin n) (k : Fin (5 * n + 1)) => (2 : ℝ)⁻¹ ^ (k : ℕ)),
                  Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          _ ≤ (2 : ℝ) ^ (100 * n) * (2 : ℝ) ^ n := by gcongr
          _ = (2 : ℝ) ^ (101 * n) := by rw [← pow_add]; congr 1; omega
      have h2_le_exp : (2 : ℝ) ^ (101 * n) ≤ Real.exp (71 * (n : ℝ)) := by
        have hln2 : Real.log 2 ≤ 70 / 100 := by
          rw [Real.log_le_iff_le_exp (by norm_num)]
          have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 70 / 100 by norm_num) 5
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero, pow_one,
            Nat.cast_one, div_one, zero_add] at h
          norm_num at h; linarith
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        apply Real.exp_le_exp.mpr
        push_cast; nlinarith
      calc
        ∑ a ∈ G2, ∑ f, _ ≤ ∑ _a ∈ G2, Real.exp (-110 * (n : ℝ)) :=
            Finset.sum_le_sum fun a _ => hcase2 a
        _ = (G2.card : ℝ) * Real.exp (-110 * (n : ℝ)) := by simp
        _ ≤ Real.exp (71 * (n : ℝ)) * Real.exp (-110 * (n : ℝ)) := by
            gcongr; exact hG2_card.trans h2_le_exp
        _ = Real.exp (-39 * (n : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
    have hsplit_G :
        (∑ a : Fin n → Fin (5 * n + 1), ∑ f : (Fin n → ZMod 2) → Bool,
            if 20000 < distComplexity (22 / 100) f (gridDist a) then
              (randBoolFunDist n f).toReal else 0) =
          (∑ a ∈ G1, ∑ f : (Fin n → ZMod 2) → Bool,
            if 20000 < distComplexity (22 / 100) f (gridDist a) then
              (randBoolFunDist n f).toReal else 0) +
          (∑ a ∈ G2, ∑ f : (Fin n → ZMod 2) → Bool,
            if 20000 < distComplexity (22 / 100) f (gridDist a) then
              (randBoolFunDist n f).toReal else 0) := by
      have hdisj : Disjoint G1 G2 := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
      have hun : G1 ∪ G2 = Finset.univ := by
        ext a; simp only [G1, G2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          iff_true]; exact em _
      rw [← hun, Finset.sum_union hdisj]
    refine (hu.trans (hsplit_G ▸ add_le_add hG1 hG2)).trans ?_
    have h190 : Real.exp (-190 * (n : ℝ)) ≤ Real.exp (-39 * (n : ℝ)) :=
      Real.exp_le_exp.mpr (by linarith)
    have h2 : 2 * Real.exp (-39 * (n : ℝ)) ≤ Real.exp (-38 * (n : ℝ)) := by
      have he : (2 : ℝ) ≤ Real.exp (n : ℝ) := by
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn0
        linarith [Real.add_one_le_exp (n : ℝ)]
      calc
        2 * Real.exp (-39 * (n : ℝ)) ≤ Real.exp (n : ℝ) * Real.exp (-39 * (n : ℝ)) := by gcongr
        _ = Real.exp (-38 * (n : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
    linarith
  -- Step 4: Union bound over all `2^n` sign orthants `s : Fin n → ZMod 2`!
  have hshift_dist_pres : ∀ (s : Fin n → ZMod 2) (f : (Fin n → ZMod 2) → Bool),
      (randBoolFunDist n (shiftFunc s f)).toReal = (randBoolFunDist n f).toReal := fun s f => by
    simp only [randBoolFunDist_apply, ENNReal.toReal_prod, shiftFunc_apply]
    exact Fintype.prod_equiv (Equiv.addRight s) _ _ fun _ => rfl
  have hsf_inv : ∀ (s : Fin n → ZMod 2) (f : (Fin n → ZMod 2) → Bool),
      shiftFunc s (shiftFunc s f) = f := fun s f => by
    ext x; simp only [shiftFunc_apply]; congr 1; ext i
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rcases zmod2_eq_zero_or_one (x i) with h | h <;>
      rcases zmod2_eq_zero_or_one (s i) with hs | hs <;> simp [h, hs, h11]
  have hbad_imp : ∀ f : (Fin n → ZMod 2) → Bool,
      20000 < prodDistComplexity (1 / 3) f →
      ∃ s : Fin n → ZMod 2, ∃ a : Fin n → Fin (5 * n + 1),
        20000 < distComplexity (22 / 100) (shiftFunc s f) (gridDist a) := by
    intro f hgt
    obtain ⟨μ, hprod, hμeq⟩ := exists_prodDist_eq_prodDistComplexity
      (by norm_num : (0 : ℝ) ≤ 1 / 3) f
    set s := flipVec μ
    have hprod' : IsProductDist (shiftDist s μ) := isProductDist_shiftDist s hprod
    have hzb' : IsZeroBiased (shiftDist s μ) := isZeroBiased_shiftDist_flipVec μ
    have hdc_eq : distComplexity (1 / 3) (shiftFunc s f) (shiftDist s μ) =
        distComplexity (1 / 3) f μ := by
      have hle1 : distComplexity (1 / 3) (shiftFunc s f) (shiftDist s μ) ≤
          distComplexity (1 / 3) f μ := by
        obtain ⟨T, hTerr, hTd⟩ := exists_errProb_le_depth_eq_distComplexity
          (by norm_num : (0 : ℝ) ≤ 1 / 3) f μ
        have hT' : (T.shiftInput s).errProb (shiftDist s μ) (shiftFunc s f) ≤ 1 / 3 := by
          rw [ParityTree.errProb_shiftInput]; exact hTerr
        exact (distComplexity_le_depth hT').trans (by rw [ParityTree.depth_shiftInput, hTd])
      have hle2 : distComplexity (1 / 3) f μ ≤
          distComplexity (1 / 3) (shiftFunc s f) (shiftDist s μ) := by
        obtain ⟨T, hTerr, hTd⟩ := exists_errProb_le_depth_eq_distComplexity
          (by norm_num : (0 : ℝ) ≤ 1 / 3) (shiftFunc s f) (shiftDist s μ)
        have hT' : (T.shiftInput s).errProb μ f ≤ 1 / 3 := by
          have := ParityTree.errProb_shiftInput s T (shiftDist s μ) (shiftFunc s f)
          rw [shiftDist_shiftDist, hsf_inv] at this
          rw [this]; exact hTerr
        exact (distComplexity_le_depth hT').trans (by rw [ParityTree.depth_shiftInput, hTd])
      exact le_antisymm hle1 hle2
    by_contra! hall
    have hle := hround (shiftFunc s f) (hall s) (shiftDist s μ) hprod' hzb'
    omega
  calc
    (∑ f : (Fin n → ZMod 2) → Bool,
        if 20000 < prodDistComplexity (1 / 3) f then (randBoolFunDist n f).toReal else 0)
      ≤ ∑ s : Fin n → ZMod 2, ∑ f : (Fin n → ZMod 2) → Bool,
          if ∃ a : Fin n → Fin (5 * n + 1),
              20000 < distComplexity (22 / 100) (shiftFunc s f) (gridDist a) then
            (randBoolFunDist n f).toReal else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_le_sum fun f _ => ?_
          by_cases h : 20000 < prodDistComplexity (1 / 3) f
          · simp only [h, ↓reduceIte]
            obtain ⟨s, a, ha⟩ := hbad_imp f h
            calc
              (randBoolFunDist n f).toReal
                = if ∃ a', 20000 < distComplexity (22 / 100) (shiftFunc s f) (gridDist a') then
                    (randBoolFunDist n f).toReal else 0 :=
                  (ite_eq_left_iff.mpr fun hna => (hna ⟨a, ha⟩).elim).symm
              _ ≤ ∑ s' : Fin n → ZMod 2,
                    if ∃ a', 20000 < distComplexity (22 / 100) (shiftFunc s' f) (gridDist a') then
                      (randBoolFunDist n f).toReal else 0 :=
                    Finset.single_le_sum
                      (f := fun s' => if ∃ a',
                          20000 < distComplexity (22 / 100) (shiftFunc s' f) (gridDist a') then
                        (randBoolFunDist n f).toReal else 0)
                      (fun _ _ => by split_ifs <;> positivity) (Finset.mem_univ s)
          · simp only [h, ↓reduceIte]
            exact Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity
    _ = ∑ s : Fin n → ZMod 2, ∑ f : (Fin n → ZMod 2) → Bool,
          if ∃ a : Fin n → Fin (5 * n + 1),
              20000 < distComplexity (22 / 100) f (gridDist a) then
            (randBoolFunDist n f).toReal else 0 := by
          refine Finset.sum_congr rfl fun s _ => ?_
          let e : ((Fin n → ZMod 2) → Bool) ≃ ((Fin n → ZMod 2) → Bool) :=
            { toFun := shiftFunc s
              invFun := shiftFunc s
              left_inv := fun f => hsf_inv s f
              right_inv := fun f => hsf_inv s f }
          refine Fintype.sum_equiv e _ _ fun f => ?_
          simp only [e, Equiv.coe_fn_mk, hshift_dist_pres s f]
    _ ≤ ∑ _s : Fin n → ZMod 2, Real.exp (-38 * (n : ℝ)) :=
          Finset.sum_le_sum fun _ _ => hone_orthant
    _ = (2 : ℝ) ^ n * Real.exp (-38 * (n : ℝ)) := by
          simp [Finset.sum_const, ZMod.card, nsmul_eq_mul]
    _ ≤ Real.exp (-20 * (n : ℝ)) := by
          have h2e : (2 : ℝ) ^ n ≤ Real.exp (n : ℝ) := by
            have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
            calc (2 : ℝ) ^ n ≤ Real.exp 1 ^ n := pow_le_pow_left₀ (by norm_num) h2 n
              _ = Real.exp (n : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
          calc
            (2 : ℝ) ^ n * Real.exp (-38 * (n : ℝ))
              ≤ Real.exp (n : ℝ) * Real.exp (-38 * (n : ℝ)) := by gcongr
            _ = Real.exp (-37 * (n : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
            _ ≤ Real.exp (-20 * (n : ℝ)) := Real.exp_le_exp.mpr (by linarith)

/-- **Lemma (`lemma:disc-vs-dprod`, Item 2)**: For every `n ≥ 500`, there exists an `n`-bit Boolean
function `f` with `0.01 n ≤ disc(f) ≤ n` (`Θ(n)`) while `D^×(f) ≤ 20000` (`O(1)`). -/
theorem disc_vs_dprod_item2 (n : ℕ) (hn : 500 ≤ n) :
    ∃ f : (Fin n → ZMod 2) → Bool,
      (1 / 100 : ℝ) * (n : ℝ) ≤ disc f ∧
      disc f ≤ (n : ℝ) ∧
      prodDistComplexity (1 / 3) f ≤ 20000 := by
  classical
  have h1 := random_f_disc n hn
  have h2 := random_f_dprod n (by omega)
  have hlt1 : Real.exp (-(2 : ℝ) ^ ((3 / 100 : ℝ) * (n : ℝ))) + Real.exp (-20 * (n : ℝ)) < 1 := by
    have he1 : Real.exp (-(2 : ℝ) ^ ((3 / 100 : ℝ) * (n : ℝ))) < 1 / 2 := by
      rw [Real.exp_neg, one_div]
      refine inv_strictAnti₀ (by norm_num : (0 : ℝ) < 2) ?_
      have hpow : (1 : ℝ) < (2 : ℝ) ^ ((3 / 100 : ℝ) * (n : ℝ)) :=
        Real.one_lt_rpow (by norm_num) (by positivity)
      linarith [Real.add_one_le_exp ((2 : ℝ) ^ ((3 / 100 : ℝ) * (n : ℝ)))]
    have he2 : Real.exp (-20 * (n : ℝ)) < 1 / 2 := by
      rw [show -20 * (n : ℝ) = -(20 * (n : ℝ)) by ring, Real.exp_neg, one_div]
      refine inv_strictAnti₀ (by norm_num : (0 : ℝ) < 2) ?_
      have hn_r : (500 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith [Real.add_one_le_exp (20 * (n : ℝ))]
    linarith
  by_contra! hall
  have hcov :
      (1 : ℝ) ≤
        (∑ f : (Fin n → ZMod 2) → Bool,
            if disc f < (1 / 100 : ℝ) * (n : ℝ) then (randBoolFunDist n f).toReal else 0) +
        (∑ f : (Fin n → ZMod 2) → Bool,
            if 20000 < prodDistComplexity (1 / 3) f then (randBoolFunDist n f).toReal else 0) := by
    calc
      (1 : ℝ) = ∑ f : (Fin n → ZMod 2) → Bool, (randBoolFunDist n f).toReal :=
        (PMF.sum_toReal _).symm
      _ ≤ _ := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun f _ => ?_
        by_cases hA : disc f < (1 / 100 : ℝ) * (n : ℝ) <;>
          by_cases hB : 20000 < prodDistComplexity (1 / 3) f
        · simp only [hA, hB, ↓reduceIte]
          linarith [ENNReal.toReal_nonneg (a := randBoolFunDist n f)]
        · simp only [hA, hB, ↓reduceIte, add_zero, le_rfl]
        · simp only [hA, hB, ↓reduceIte, zero_add, le_rfl]
        · exfalso
          have hge : (1 / 100 : ℝ) * (n : ℝ) ≤ disc f := not_lt.mp hA
          have hle_n : disc f ≤ (n : ℝ) := by simpa [Fintype.card_fin] using disc_le_card f
          exact hB (hall f hge hle_n)
  linarith

end RandomSeparation

end Papers.arxiv_2412_06552
