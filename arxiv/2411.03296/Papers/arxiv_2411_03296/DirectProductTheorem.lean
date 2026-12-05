module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mika Göös, Tom Gur, Siddhartha Jain, Jiawei
   Li, "Quantum Communication Advantage in TFNP", arXiv:2411.03296,
   https://arxiv.org/abs/2411.03296. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_03296.DirectProductAttemptLaw
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.StatisticalDistance
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring


/-!
# Full Communication Direct Product Theorem (`thm: direct product`, [BRWY13])

This module completes the unconditional proof of the Braverman–Rao–Weinstein–Yehudayoff direct
product theorem (`thm: direct product`, [BRWY13], `main.tex:1011-1016`) in
*Quantum Communication Advantage in TFNP* (`arXiv:2411.03296`), strictly under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2411_03296.AttemptSeed`, `Papers.arxiv_2411_03296.attemptSeedPMF`: finite
  public-coin seed space and distribution for one block rejection-sampling attempt.
* `Papers.arxiv_2411_03296.compressDet`, `Papers.arxiv_2411_03296.compressPublicCoin`:
  explicit two-way communication protocol simulating `simTruncNode` using `O(I * log^2 T)` bits.

## Main results

* `Papers.arxiv_2411_03296.attemptKernel_eq_convex`: exact block rejection-sampling transition
  identity with acceptance probability `p_acc = 1 / (256 * (2 * L + 1))`.
* `Papers.arxiv_2411_03296.dist_runAttempts_simTruncNode_le`: martingale tail bound on the total
  variation distance between `A_max` attempts and `simTruncNode`.
* `Papers.arxiv_2411_03296.thm_direct_product`: explicit direct product theorem for two-way
  communication relations over product distributions.
-/

public section

noncomputable section

namespace Papers.arxiv_2411_03296

open Finset
open Cslib.Communication Cslib.Probability Cslib.Probability.PMF
open scoped BigOperators ENNReal

section DirectProductCompression

variable {X Y Z : Type*} [Fintype X] [Fintype Y]


/-! ### 4. Iterated attempts, exact coupled law, martingale tail, and explicit protocol -/

/-- Distribution over `ProtocolNode p` after `k` independent attempts starting from `v`. -/
def runAttempts {n : ℕ} {O : Type*} {p : Protocol (Fin n → X) (Fin n → Y) O}
    (D : PMF ((Fin n → X) × (Fin n → Y))) (j : Fin n) (ε K_max : ℝ) (L : ℕ)
    (x₀ : X) (y₀ : Y) (x : X) (y : Y) : ℕ → ProtocolNode p → PMF (ProtocolNode p)
  | 0, v => PMF.pure v
  | k + 1, v =>
      (attemptKernel D j ε K_max L x₀ y₀ x y v).bind
        (runAttempts D j ε K_max L x₀ y₀ x y k)

/-- Exact coupled law: continuing `runAttempts k v` with `simTruncNode` reproduces
`simTruncNode v`. -/
theorem runAttempts_bind_simTruncNode {n : ℕ} {O : Type*} {p : Protocol (Fin n → X) (Fin n → Y) O}
    (D : PMF ((Fin n → X) × (Fin n → Y))) (j : Fin n) {ε : ℝ} (hε : ε < 1 / 2)
    (K_max : ℝ) {L : ℕ} (hL : (2 : ℝ) ^ (-(L : ℤ)) ≤ ε)
    (x₀ : X) (y₀ : Y) (x : X) (y : Y) :
    ∀ (k : ℕ) (v : ProtocolNode p),
      (runAttempts D j ε K_max L x₀ y₀ x y k v).bind (ProtocolNode.simTruncNode D j ε K_max x y) =
        ProtocolNode.simTruncNode D j ε K_max x y v
  | 0, v => by simp [runAttempts]
  | k + 1, v => by
      simp only [runAttempts, PMF.bind_bind]
      have hih : ∀ w : ProtocolNode p, (runAttempts D j ε K_max L x₀ y₀ x y k w).bind
          (ProtocolNode.simTruncNode D j ε K_max x y) =
          ProtocolNode.simTruncNode D j ε K_max x y w :=
        runAttempts_bind_simTruncNode (p := p) D j hε K_max hL x₀ y₀ x y k
      simp_rw [hih]
      by_cases hv : v.isLeaf = true
      · simp [attemptKernel_eq, hv]
      · have hnl : v.isLeaf = false := Bool.eq_false_iff.mpr hv
        ext u
        rw [PMF.bind_apply, tsum_fintype]
        simp_rw [attemptKernel_eq_convex D j hε K_max hL x₀ y₀ x y hnl, add_mul,
          Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
        have h1 : ∑ w : ProtocolNode p, PMF.pure v w *
            ProtocolNode.simTruncNode D j ε K_max x y w u =
            ProtocolNode.simTruncNode D j ε K_max x y v u := by
          rw [Finset.sum_eq_single v]
          · simp
          · intro w _ hw; simp [hw]
          · intro h; exact absurd (Finset.mem_univ _) h
        have h2 : ∑ w : ProtocolNode p, blockDist D j ε K_max L x y v (BlockState.init L) w *
            ProtocolNode.simTruncNode D j ε K_max x y w u =
            ProtocolNode.simTruncNode D j ε K_max x y v u := by
          have hb := congrArg (fun (P : PMF (ProtocolNode p)) => P u)
            (blockDist_bind_simTruncNode D j ε K_max L x y v (BlockState.init L))
          simpa [PMF.bind_apply, tsum_fintype] using hb
        rw [h1, h2, ← add_mul]
        have hpLe : ENNReal.ofReal (1 / (256 * (2 * (L : ℝ) + 1))) ≤ 1 := by
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (by
            have : (0 : ℝ) < 2 * (L : ℝ) + 1 := by positivity
            rw [div_le_one (by positivity)]; linarith)
        rw [tsub_add_cancel_of_le hpLe, one_mul]

/-- Exact TV distance between `runAttempts k v` and `simTruncNode v` equals the non-leaf tail
probability `∑_{w : ¬w.isLeaf} (runAttempts k v w).toReal`! -/
theorem dist_runAttempts_simTruncNode_eq {n : ℕ} {O : Type*}
    {p : Protocol (Fin n → X) (Fin n → Y) O}
    (D : PMF ((Fin n → X) × (Fin n → Y))) (j : Fin n) {ε : ℝ} (hε : ε < 1 / 2)
    (K_max : ℝ) {L : ℕ} (hL : (2 : ℝ) ^ (-(L : ℤ)) ≤ ε)
    (x₀ : X) (y₀ : Y) (x : X) (y : Y) (k : ℕ) (v : ProtocolNode p) :
    dist (runAttempts D j ε K_max L x₀ y₀ x y k v) (ProtocolNode.simTruncNode D j ε K_max x y v) =
      ∑ w : ProtocolNode p, if w.isLeaf then 0 else
        (runAttempts D j ε K_max L x₀ y₀ x y k v w).toReal := by
  classical
  set P := runAttempts D j ε K_max L x₀ y₀ x y k v
  set Q := ProtocolNode.simTruncNode D j ε K_max x y v
  have hQ_eq : P.bind (ProtocolNode.simTruncNode D j ε K_max x y) = Q :=
    runAttempts_bind_simTruncNode D j hε K_max hL x₀ y₀ x y k v
  have hQ_leaf : ∀ w : ProtocolNode p, w.isLeaf = true → (P w).toReal ≤ (Q w).toReal := by
    intro w hw
    have hle : P w ≤ Q w := by
      rw [← hQ_eq, PMF.bind_apply, tsum_fintype]
      have hterm : P w * ProtocolNode.simTruncNode D j ε K_max x y w w = P w := by
        rw [ProtocolNode.simTruncNode_of_isLeaf D j ε K_max x y hw]; simp
      rw [← hterm]
      exact Finset.single_le_sum (f := fun u => P u * ProtocolNode.simTruncNode D j ε K_max x y u w)
        (fun _ _ => bot_le) (Finset.mem_univ w)
    exact ENNReal.toReal_mono (PMF.apply_ne_top _ _) hle
  have hQ_nonleaf : ∀ w : ProtocolNode p, w.isLeaf = false → Q w = 0 := by
    intro w hw
    have hgen : ∀ d : ℕ, ∀ u : ProtocolNode p, u.remDepth = d →
        ProtocolNode.simTruncNode D j ε K_max x y u w = 0 := by
      intro d
      induction d using Nat.strong_induction_on with
      | _ d ih =>
        intro u hd
        cases hu : u.isLeaf with
        | true =>
          rw [ProtocolNode.simTruncNode_of_isLeaf D j ε K_max x y hu, PMF.pure_apply]
          have hne : w ≠ u := fun h => by subst h; rw [hu] at hw; cases hw
          simp [hne]
        | false =>
          rw [ProtocolNode.simTruncNode_of_not_isLeaf D j ε K_max x y hu, PMF.bind_apply,
            tsum_fintype, Fintype.sum_bool]
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [ih _ (hd ▸ ProtocolNode.remDepth_stepChild_lt hu true) _ rfl,
            ih _ (hd ▸ ProtocolNode.remDepth_stepChild_lt hu false) _ rfl]
          simp
    exact hgen v.remDepth v rfl
  rw [PMF.dist_eq_sum_filter_lt, Finset.sum_filter]
  refine Finset.sum_congr rfl fun w _ => ?_
  cases hwl : w.isLeaf
  · simp only [Bool.false_eq_true, ↓reduceIte, hQ_nonleaf w hwl, ENNReal.toReal_zero, sub_zero]
    by_cases h0 : (P w).toReal = 0
    · simp [h0]
    · have hpos : 0 < (P w).toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm h0)
      simp [hpos]
  · simp only [↓reduceIte]
    have hle := hQ_leaf w hwl
    simp [not_lt.mpr hle]

private lemma runAttempts_succ_eq_bind {n : ℕ} {O : Type*}
    {p : Protocol (Fin n → X) (Fin n → Y) O}
    (D : PMF ((Fin n → X) × (Fin n → Y))) (j : Fin n) (ε K_max : ℝ) (L : ℕ)
    (x₀ : X) (y₀ : Y) (x : X) (y : Y) :
    ∀ (t : ℕ) (v : ProtocolNode p),
      runAttempts D j ε K_max L x₀ y₀ x y (t + 1) v =
        (runAttempts D j ε K_max L x₀ y₀ x y t v).bind
          (attemptKernel D j ε K_max L x₀ y₀ x y)
  | 0, v => by simp [runAttempts]
  | t + 1, v => by
      simp only [runAttempts, PMF.bind_bind]
      congr 1; funext u
      exact runAttempts_succ_eq_bind D j ε K_max L x₀ y₀ x y t u

/-- **Martingale Tail Bound**: after `A_max > 0` attempts, the TV distance from
`runAttempts A_max v` to `simTruncNode v` is at most
`256 * (2 * L + 1) * expectedBlocks v / A_max`! -/
theorem dist_runAttempts_simTruncNode_le {n : ℕ} {O : Type*}
    {p : Protocol (Fin n → X) (Fin n → Y) O}
    (D : PMF ((Fin n → X) × (Fin n → Y))) (j : Fin n) {ε : ℝ} (hε : ε < 1 / 2)
    (K_max : ℝ) {L : ℕ} (hL : (2 : ℝ) ^ (-(L : ℤ)) ≤ ε)
    (x₀ : X) (y₀ : Y) (x : X) (y : Y) {A_max : ℕ} (hA : 0 < A_max) (v : ProtocolNode p) :
    dist (runAttempts D j ε K_max L x₀ y₀ x y A_max v)
        (ProtocolNode.simTruncNode D j ε K_max x y v) ≤
      (256 * (2 * (L : ℝ) + 1) * expectedBlocks D j ε K_max L x y v) / (A_max : ℝ) := by
  set pAccR : ℝ := 1 / (256 * (2 * (L : ℝ) + 1))
  have hpAcc_pos : 0 < pAccR := by positivity
  have hpAcc_le1 : pAccR ≤ 1 := by
    have : (0 : ℝ) < 2 * (L : ℝ) + 1 := by positivity
    rw [div_le_one (by positivity)]; linarith
  -- One-step martingale identity on `expectedBlocks`:
  have hone_step : ∀ u : ProtocolNode p,
      ∑ w : ProtocolNode p,
        (attemptKernel D j ε K_max L x₀ y₀ x y u w).toReal * expectedBlocks D j ε K_max L x y w =
      expectedBlocks D j ε K_max L x y u - (if u.isLeaf then 0 else pAccR) := by
    intro u
    cases hu : u.isLeaf
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hpt : ∀ w : ProtocolNode p,
          (attemptKernel D j ε K_max L x₀ y₀ x y u w).toReal =
            (1 - pAccR) * (PMF.pure u w).toReal +
              pAccR * (blockDist D j ε K_max L x y u (BlockState.init L) w).toReal := fun w => by
        rw [attemptKernel_eq_convex D j hε K_max hL x₀ y₀ x y hu w,
          ENNReal.toReal_add (ENNReal.mul_ne_top (by simp) (PMF.apply_ne_top _ _))
            (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (PMF.apply_ne_top _ _)),
          ENNReal.toReal_mul, ENNReal.toReal_mul,
          ENNReal.toReal_sub_of_le
            (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hpAcc_le1)
            ENNReal.one_ne_top,
          ENNReal.toReal_one, ENNReal.toReal_ofReal hpAcc_pos.le]
      simp_rw [hpt, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
      have h1 : ∑ w : ProtocolNode p, (PMF.pure u w).toReal * expectedBlocks D j ε K_max L x y w =
          expectedBlocks D j ε K_max L x y u := by
        rw [Finset.sum_eq_single u]
        · simp
        · intro w _ hw; simp [hw]
        · intro h; exact absurd (Finset.mem_univ _) h
      have h2 := expectedBlocks_unfold D j ε K_max L x y hu
      have h3 : ∑ w : ProtocolNode p,
          (blockDist D j ε K_max L x y u (BlockState.init L) w).toReal *
            expectedBlocks D j ε K_max L x y w =
          expectedBlocks D j ε K_max L x y u - 1 := by linarith
      rw [h1, h3]; ring
    · simp only [↓reduceIte, sub_zero, attemptKernel_eq, hu]
      rw [Finset.sum_eq_single u]
      · simp
      · intro w _ hw; simp [hw]
      · intro h; exact absurd (Finset.mem_univ _) h
  -- Non-leaf tail probability `q t := Pr[¬(V_t).isLeaf]` is nonincreasing in `t`!
  let tail : ℕ → ℝ := fun t =>
    ∑ w : ProtocolNode p, if w.isLeaf then 0 else
      (runAttempts D j ε K_max L x₀ y₀ x y t v w).toReal
  let expB : ℕ → ℝ := fun t =>
    ∑ w : ProtocolNode p, (runAttempts D j ε K_max L x₀ y₀ x y t v w).toReal *
      expectedBlocks D j ε K_max L x y w
  have hstep_exp : ∀ t : ℕ, expB (t + 1) = expB t - pAccR * tail t := by
    intro t
    dsimp only [expB, tail]
    have hpt : ∀ w : ProtocolNode p,
        (runAttempts D j ε K_max L x₀ y₀ x y (t + 1) v w).toReal =
          ∑ u : ProtocolNode p, (runAttempts D j ε K_max L x₀ y₀ x y t v u).toReal *
            (attemptKernel D j ε K_max L x₀ y₀ x y u w).toReal := fun w => by
      rw [runAttempts_succ_eq_bind, PMF.bind_apply, tsum_fintype,
        ENNReal.toReal_sum (fun _ _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
          (PMF.apply_ne_top _ _))]
      exact Finset.sum_congr rfl fun _ _ => ENNReal.toReal_mul
    simp_rw [hpt, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hone_step, mul_sub, Finset.sum_sub_distrib]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => by split_ifs <;> ring
  have htail_anti : ∀ t : ℕ, tail (t + 1) ≤ tail t := by
    intro t
    dsimp only [tail]
    have hpt : ∀ w : ProtocolNode p,
        (runAttempts D j ε K_max L x₀ y₀ x y (t + 1) v w).toReal =
          ∑ u : ProtocolNode p, (runAttempts D j ε K_max L x₀ y₀ x y t v u).toReal *
            (attemptKernel D j ε K_max L x₀ y₀ x y u w).toReal := fun w => by
      rw [runAttempts_succ_eq_bind, PMF.bind_apply, tsum_fintype,
        ENNReal.toReal_sum (fun _ _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
          (PMF.apply_ne_top _ _))]
      exact Finset.sum_congr rfl fun _ _ => ENNReal.toReal_mul
    simp_rw [hpt]
    have hswap : ∑ w : ProtocolNode p, (if w.isLeaf then (0 : ℝ) else
        ∑ u : ProtocolNode p, (runAttempts D j ε K_max L x₀ y₀ x y t v u).toReal *
          (attemptKernel D j ε K_max L x₀ y₀ x y u w).toReal) =
        ∑ u : ProtocolNode p, (runAttempts D j ε K_max L x₀ y₀ x y t v u).toReal *
          ∑ w : ProtocolNode p, if w.isLeaf then 0 else
            (attemptKernel D j ε K_max L x₀ y₀ x y u w).toReal := by
      have h1 : ∀ w : ProtocolNode p, (if w.isLeaf then (0 : ℝ) else
          ∑ u : ProtocolNode p, (runAttempts D j ε K_max L x₀ y₀ x y t v u).toReal *
            (attemptKernel D j ε K_max L x₀ y₀ x y u w).toReal) =
          ∑ u : ProtocolNode p, (runAttempts D j ε K_max L x₀ y₀ x y t v u).toReal *
            (if w.isLeaf then 0 else (attemptKernel D j ε K_max L x₀ y₀ x y u w).toReal) :=
        fun w => by split_ifs <;> simp
      simp_rw [h1]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
    rw [hswap]
    refine Finset.sum_le_sum fun u _ => ?_
    cases hu : u.isLeaf
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hle1 : ∑ w : ProtocolNode p, (if w.isLeaf then (0 : ℝ) else
          (attemptKernel D j ε K_max L x₀ y₀ x y u w).toReal) ≤ 1 := by
        calc _ ≤ ∑ w : ProtocolNode p, (attemptKernel D j ε K_max L x₀ y₀ x y u w).toReal :=
              Finset.sum_le_sum fun w _ => by
                split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
          _ = 1 := PMF.sum_toReal _
      nlinarith [ENNReal.toReal_nonneg (a := runAttempts D j ε K_max L x₀ y₀ x y t v u)]
    · simp only [↓reduceIte, attemptKernel_eq, hu]
      have h0 : ∑ w : ProtocolNode p, (if w.isLeaf then (0 : ℝ) else (PMF.pure u w).toReal) = 0 :=
        Finset.sum_eq_zero fun w _ => by
          by_cases hw : w = u
          · subst hw; simp [hu]
          · split_ifs <;> simp [hw]
      rw [h0, mul_zero]
  have htele : ∀ m : ℕ, pAccR * ∑ t ∈ Finset.range m, tail t = expB 0 - expB m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, mul_add, ih, hstep_exp m]; ring
  have htail_ge : ∀ t, t < A_max → tail A_max ≤ tail t := by
    intro t ht
    have hgen : ∀ d, tail (t + d) ≤ tail t := fun d => by
      induction d with
      | zero => exact le_rfl
      | succ d ihd => exact (htail_anti (t + d)).trans ihd
    have hEq : t + (A_max - t) = A_max := by omega
    simpa [hEq] using hgen (A_max - t)
  have hsum_ge : (A_max : ℝ) * tail A_max ≤ ∑ t ∈ Finset.range A_max, tail t := by
    calc (A_max : ℝ) * tail A_max = ∑ _t ∈ Finset.range A_max, tail A_max := by
            simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ t ∈ Finset.range A_max, tail t := Finset.sum_le_sum fun t ht =>
            htail_ge t (Finset.mem_range.mp ht)
  have hexp0 : expB 0 = expectedBlocks D j ε K_max L x y v := by
    dsimp only [expB, runAttempts]
    rw [Finset.sum_eq_single v]
    · simp
    · intro w _ hw; simp [hw]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hexp_nn : 0 ≤ expB A_max := Finset.sum_nonneg fun w _ =>
    mul_nonneg ENNReal.toReal_nonneg (expectedBlocks_nonneg D j ε K_max L x y w)
  have hprod_le : pAccR * ((A_max : ℝ) * tail A_max) ≤ expectedBlocks D j ε K_max L x y v := by
    have h1 := mul_le_mul_of_nonneg_left hsum_ge hpAcc_pos.le
    linarith [htele A_max]
  rw [dist_runAttempts_simTruncNode_eq D j hε K_max hL x₀ y₀ x y A_max v]
  change tail A_max ≤ _
  have hApos : (0 : ℝ) < (A_max : ℝ) := Nat.cast_pos.mpr hA
  rw [le_div_iff₀ hApos]
  have hp_inv : 256 * (2 * (L : ℝ) + 1) * pAccR = 1 := by
    dsimp only [pAccR]; field_simp
  have hmul := mul_le_mul_of_nonneg_left hprod_le (show (0 : ℝ) ≤
    256 * (2 * (L : ℝ) + 1) by positivity)
  calc tail A_max * (A_max : ℝ)
      = (256 * (2 * (L : ℝ) + 1) * pAccR) * ((A_max : ℝ) * tail A_max) := by rw [hp_inv]; ring
    _ = 256 * (2 * (L : ℝ) + 1) * (pAccR * ((A_max : ℝ) * tail A_max)) := by ring
    _ ≤ 256 * (2 * (L : ℝ) + 1) * expectedBlocks D j ε K_max L x y v := hmul

/-- Explicit two-way communication gadget implementing one attempt from node `v` with seed `s`
and continuing with `cont (nextNode)`. Uses at most `2 * Nat.clog 2 (p.depth + 1) + 4` bits. -/
def compressAttemptDet {n : ℕ} {O : Type*} {p : Protocol (Fin n → X) (Fin n → Y) O}
    (D : PMF ((Fin n → X) × (Fin n → Y))) (j : Fin n) (ε K_max : ℝ) (L : ℕ)
    (x₀ : X) (y₀ : Y) (s : AttemptSeed p L) (v : ProtocolNode p)
    (cont : ProtocolNode p → Protocol X Y Z) : Protocol X Y Z :=
  if v.isLeaf then cont v
  else
    let bDepth := Nat.clog 2 (p.depth + 1)
    have hpow : p.depth + 1 ≤ 2 ^ bDepth := Nat.le_pow_clog (by norm_num) (p.depth + 1)
    let ⟨opt, coins, idx, accRegA, accRegB, accSteepA, accSteepB⟩ := s
    let dA_reg : X → ℕ := fun x => firstStop (fun t =>
      BlockState.stoppedA (walkCoins coins v t)
        (walkCoinsState D j ε K_max L x y₀ coins v t)) 0 p.depth
    let dB_reg : Y → ℕ := fun y => firstStop (fun t =>
      BlockState.stoppedB (walkCoins coins v t)
        (walkCoinsState D j ε K_max L x₀ y coins v t)) 0 p.depth
    match opt with
    | none =>
        aliceSendFin bDepth
          (fun x => ⟨dA_reg x, lt_of_le_of_lt (firstStop_le _ 0 p.depth) (by omega)⟩)
          fun dA' =>
            bobSendFin bDepth
              (fun y => ⟨dB_reg y, lt_of_le_of_lt (firstStop_le _ 0 p.depth) (by omega)⟩)
              fun dB' =>
                let d := min dA'.1 dB'.1
                let w := walkCoins coins v d
                .alice (fun x => !(walkCoinsState D j ε K_max L x y₀ coins v d).steepA &&
                    accRegA (v, w, x))
                  (cont v)
                  (.bob (fun y => !(walkCoinsState D j ε K_max L x₀ y coins v d).steepB &&
                      accRegB (v, w, y))
                    (cont v) (cont w))
    | some (false, k) =>
        let dA : X → ℕ := fun x => firstStop (fun t =>
          let u := walkCoins coins v t
          let st := walkCoinsState D j ε K_max L x y₀ coins v t
          BlockState.stoppedA u st || aliceSteepTrig D j ε K_max L k (idx k).1 x u st) 0 p.depth
        aliceSendFin bDepth
          (fun x => ⟨dA x, lt_of_le_of_lt (firstStop_le _ 0 p.depth) (by omega)⟩)
          fun dA' =>
            let uA := walkCoins coins v dA'.1
            let stA : X → BlockState L := fun x => walkCoinsState D j ε K_max L x y₀ coins v dA'.1
            let forcedA : X → Bool := fun x =>
              !BlockState.stoppedA uA (stA x) &&
                aliceSteepTrig D j ε K_max L k (idx k).1 x uA (stA x)
            let bStar : X → Bool := fun x =>
              match steepBit L (ProtocolNode.bitA D j ε K_max x uA) (ProtocolNode.refBit D uA) with
              | some (b, _) => b
              | none => false
            .alice (fun x => forcedA x && accSteepA (v, uA, k, x))
              (cont v)
              (.alice bStar
                (.bob (fun y => decide (dA'.1 < dB_reg y) && accRegB (v, uA, y))
                  (cont v) (cont (ProtocolNode.stepChild uA false)))
                (.bob (fun y => decide (dA'.1 < dB_reg y) && accRegB (v, uA, y))
                  (cont v) (cont (ProtocolNode.stepChild uA true))))
    | some (true, k) =>
        let dB : Y → ℕ := fun y => firstStop (fun t =>
          let u := walkCoins coins v t
          let st := walkCoinsState D j ε K_max L x₀ y coins v t
          BlockState.stoppedB u st || bobSteepTrig D j ε K_max L k (idx k).1 y u st) 0 p.depth
        bobSendFin bDepth
          (fun y => ⟨dB y, lt_of_le_of_lt (firstStop_le _ 0 p.depth) (by omega)⟩)
          fun dB' =>
            let uB := walkCoins coins v dB'.1
            let stB : Y → BlockState L := fun y => walkCoinsState D j ε K_max L x₀ y coins v dB'.1
            let forcedB : Y → Bool := fun y =>
              !BlockState.stoppedB uB (stB y) && bobSteepTrig D j ε K_max L k (idx k).1 y uB (stB y)
            let bStar : Y → Bool := fun y =>
              match steepBit L (ProtocolNode.bitB D j ε K_max y uB) (ProtocolNode.refBit D uB) with
              | some (b, _) => b
              | none => false
            .bob (fun y => forcedB y && accSteepB (v, uB, k, y))
              (cont v)
              (.bob bStar
                (.alice (fun x => decide (dB'.1 < dA_reg x) && accRegA (v, uB, x))
                  (cont v) (cont (ProtocolNode.stepChild uB false)))
                (.alice (fun x => decide (dB'.1 < dA_reg x) && accRegA (v, uB, x))
                  (cont v) (cont (ProtocolNode.stepChild uB true))))

theorem compressAttemptDet_run {n : ℕ} {O : Type*} {p : Protocol (Fin n → X) (Fin n → Y) O}
    (D : PMF ((Fin n → X) × (Fin n → Y))) (j : Fin n) (ε K_max : ℝ) (L : ℕ)
    (x₀ : X) (y₀ : Y) (s : AttemptSeed p L) (v : ProtocolNode p)
    (cont : ProtocolNode p → Protocol X Y Z) (x : X) (y : Y) :
    (compressAttemptDet D j ε K_max L x₀ y₀ s v cont).run x y =
      (cont (if v.isLeaf then v else
        (attemptStep D j ε K_max L x₀ y₀ s v x y).getD v)).run x y := by
  unfold compressAttemptDet
  split_ifs with hv
  · rfl
  · rcases s with ⟨opt, coins, idx, accRegA, accRegB, accSteepA, accSteepB⟩
    rcases opt with _ | ⟨isB, k⟩
    · simp only [aliceSendFin_run, bobSendFin_run, Protocol.run, attemptStep_none]
      cases !(walkCoinsState D j ε K_max L x y₀ coins v _).steepA && accRegA _ <;>
      cases !(walkCoinsState D j ε K_max L x₀ y coins v _).steepB && accRegB _ <;> simp
    · cases isB
      · simp only [aliceSendFin_run, Protocol.run, attemptStep_some_false]
        set dA := firstStop (fun t =>
          let u := walkCoins coins v t
          let st := walkCoinsState D j ε K_max L x y₀ coins v t
          BlockState.stoppedA u st || aliceSteepTrig D j ε K_max L k (idx k).1 x u st) 0 p.depth
        set dB := firstStop (fun t =>
          BlockState.stoppedB (walkCoins coins v t)
            (walkCoinsState D j ε K_max L x₀ y coins v t)) 0 p.depth
        set uA := walkCoins coins v dA
        set stA := walkCoinsState D j ε K_max L x y₀ coins v dA
        cases (!BlockState.stoppedA uA stA && aliceSteepTrig D j ε K_max L k (idx k).1 x uA stA) &&
            accSteepA (v, uA, k, x) <;>
        cases decide (dA < dB) && accRegB (v, uA, y) <;>
        · cases steepBit L (ProtocolNode.bitA D j ε K_max x uA) (ProtocolNode.refBit D uA) with
          | none => simp
          | some bk => rcases bk with ⟨b, _⟩; cases b <;> simp
      · simp only [bobSendFin_run, Protocol.run, attemptStep_some_true]
        set dB := firstStop (fun t =>
          let u := walkCoins coins v t
          let st := walkCoinsState D j ε K_max L x₀ y coins v t
          BlockState.stoppedB u st || bobSteepTrig D j ε K_max L k (idx k).1 y u st) 0 p.depth
        set dA := firstStop (fun t =>
          BlockState.stoppedA (walkCoins coins v t)
            (walkCoinsState D j ε K_max L x y₀ coins v t)) 0 p.depth
        set uB := walkCoins coins v dB
        set stB := walkCoinsState D j ε K_max L x₀ y coins v dB
        cases (!BlockState.stoppedB uB stB && bobSteepTrig D j ε K_max L k (idx k).1 y uB stB) &&
            accSteepB (v, uB, k, y) <;>
        cases decide (dB < dA) && accRegA (v, uB, x) <;>
        · cases steepBit L (ProtocolNode.bitB D j ε K_max y uB) (ProtocolNode.refBit D uB) with
          | none => simp
          | some bk => rcases bk with ⟨b, _⟩; cases b <;> simp

theorem compressAttemptDet_depth_le {n : ℕ} {O : Type*} {p : Protocol (Fin n → X) (Fin n → Y) O}
    (D : PMF ((Fin n → X) × (Fin n → Y))) (j : Fin n) (ε K_max : ℝ) (L : ℕ)
    (x₀ : X) (y₀ : Y) (s : AttemptSeed p L) (v : ProtocolNode p)
    (cont : ProtocolNode p → Protocol X Y Z) {d : ℕ} (hd : ∀ w, (cont w).depth ≤ d) :
    (compressAttemptDet D j ε K_max L x₀ y₀ s v cont).depth ≤
      (2 * Nat.clog 2 (p.depth + 1) + 4) + d := by
  unfold compressAttemptDet
  split_ifs with hv
  · have := hd v; omega
  · rcases s with ⟨opt, coins, idx, accRegA, accRegB, accSteepA, accSteepB⟩
    rcases opt with _ | ⟨isB, k⟩
    · refine (aliceSendFin_depth_le _ _ _ (d :=
      Nat.clog 2 (p.depth + 1) + 2 + d) fun dA' => ?_).trans
        (by omega)
      refine (bobSendFin_depth_le _ _ _ (d := 2 + d) fun dB' => ?_).trans (by omega)
      simp only [Protocol.depth]
      have h1 := hd v; have h2 := hd (walkCoins coins v (min dA'.1 dB'.1)); omega
    · cases isB
      · refine (aliceSendFin_depth_le _ _ _ (d := 3 + d) fun dA' => ?_).trans (by omega)
        simp only [Protocol.depth]
        have h1 := hd v
        have h2 := hd (ProtocolNode.stepChild (walkCoins coins v dA'.1) false)
        have h3 := hd (ProtocolNode.stepChild (walkCoins coins v dA'.1) true)
        omega
      · refine (bobSendFin_depth_le _ _ _ (d := 3 + d) fun dB' => ?_).trans (by omega)
        simp only [Protocol.depth]
        have h1 := hd v
        have h2 := hd (ProtocolNode.stepChild (walkCoins coins v dB'.1) false)
        have h3 := hd (ProtocolNode.stepChild (walkCoins coins v dB'.1) true)
        omega

/-- Deterministic compressed protocol executing `k` attempts with seed list
`seeds : List (AttemptSeed p L)`. -/
def compressDet {n : ℕ} {p : Protocol (Fin n → X) (Fin n → Y) (Fin n → Z)}
    (D : PMF ((Fin n → X) × (Fin n → Y))) (j : Fin n) (ε K_max : ℝ) (L : ℕ)
    (x₀ : X) (y₀ : Y) (z₀ : Fin n → Z) :
    (k : ℕ) → (Fin k → AttemptSeed p L) → ProtocolNode p → Protocol X Y Z
  | 0, _, v => .output (v.leafVal z₀ j)
  | k + 1, seeds, v =>
      compressAttemptDet D j ε K_max L x₀ y₀ (seeds 0) v
        (compressDet D j ε K_max L x₀ y₀ z₀ k (fun i => seeds i.succ))

theorem compressDet_depth_le {n : ℕ} {p : Protocol (Fin n → X) (Fin n → Y) (Fin n → Z)}
    (D : PMF ((Fin n → X) × (Fin n → Y))) (j : Fin n) (ε K_max : ℝ) (L : ℕ)
    (x₀ : X) (y₀ : Y) (z₀ : Fin n → Z) :
    ∀ (k : ℕ) (seeds : Fin k → AttemptSeed p L) (v : ProtocolNode p),
      (compressDet D j ε K_max L x₀ y₀ z₀ k seeds v).depth ≤
        k * (2 * Nat.clog 2 (p.depth + 1) + 4)
  | 0, _, _ => by simp [compressDet]
  | k + 1, seeds, v => by
      unfold compressDet
      refine (compressAttemptDet_depth_le D j ε K_max L x₀ y₀ (seeds 0) v _
        (fun w => compressDet_depth_le D j ε K_max L x₀ y₀ z₀ k _ w)).trans ?_
      exact le_of_eq (by ring)

omit [Fintype X] [Fintype Y] in
private local instance instFiniteAttemptSeed {n : ℕ} {O : Type*} [Finite X] [Finite Y]
    {p : Protocol (Fin n → X) (Fin n → Y) O} {L : ℕ} :
    Finite (AttemptSeed p L) := by
  unfold AttemptSeed; infer_instance

/-- Public-coin compressed protocol drawing `A_max` independent attempt seeds from
`attemptSeedPMF`. -/
def compressPublicCoin {n : ℕ} {p : Protocol (Fin n → X) (Fin n → Y) (Fin n → Z)}
    (D : PMF ((Fin n → X) × (Fin n → Y))) (j : Fin n) (ε K_max : ℝ) (L : ℕ)
    (x₀ : X) (y₀ : Y) (z₀ : Fin n → Z) (A_max : ℕ) : PublicCoin X Y Z :=
  (PMF.pi fun _ : Fin A_max => attemptSeedPMF (p := p) D j ε K_max L x₀ y₀).map
    fun seeds => compressDet D j ε K_max L x₀ y₀ z₀ A_max seeds .root

theorem compressPublicCoin_depth_le {n : ℕ} {p : Protocol (Fin n → X) (Fin n → Y) (Fin n → Z)}
    (D : PMF ((Fin n → X) × (Fin n → Y))) (j : Fin n) (ε K_max : ℝ) (L : ℕ)
    (x₀ : X) (y₀ : Y) (z₀ : Fin n → Z) (A_max : ℕ) :
    (compressPublicCoin (p := p) D j ε K_max L x₀ y₀ z₀ A_max).depth ≤
      (A_max * (2 * Nat.clog 2 (p.depth + 1) + 4) : ℕ) := by
  unfold PublicCoin.depth PMF.maxCost compressPublicCoin
  refine iSup₂_le fun q hq => ?_
  rw [PMF.mem_support_map_iff] at hq
  obtain ⟨seeds, -, rfl⟩ := hq
  exact Nat.cast_le.mpr (compressDet_depth_le D j ε K_max L x₀ y₀ z₀ A_max seeds .root)

/-- Exact output distribution of `compressPublicCoin` on any `(x, y)` equals
`(runAttempts A_max .root).map (fun v => v.leafVal z₀ j)`. -/
theorem compressPublicCoin_run_law {n : ℕ} {p : Protocol (Fin n → X) (Fin n → Y) (Fin n → Z)}
    (D : PMF ((Fin n → X) × (Fin n → Y))) (j : Fin n) (ε K_max : ℝ) (L : ℕ)
    (x₀ : X) (y₀ : Y) (z₀ : Fin n → Z) (x : X) (y : Y) :
    ∀ (k : ℕ) (v : ProtocolNode p),
      ((PMF.pi fun _ : Fin k => attemptSeedPMF D j ε K_max L x₀ y₀).map
          fun seeds => (compressDet D j ε K_max L x₀ y₀ z₀ k seeds v).run x y) =
        (runAttempts D j ε K_max L x₀ y₀ x y k v).map fun w => w.leafVal z₀ j
  | 0, v => by
      ext z
      simp [compressDet, runAttempts, PMF.map, PMF.pure_bind]
  | k + 1, v => by
      set μS := attemptSeedPMF D j ε K_max L x₀ y₀
      let eCons : (Fin (k + 1) → AttemptSeed p L) ≃
          AttemptSeed p L × (Fin k → AttemptSeed p L) :=
        { toFun := fun f => (f 0, fun i => f i.succ)
          invFun := fun p => Fin.cons p.1 p.2
          left_inv := fun f => by funext i; exact Fin.cases rfl (fun _ => rfl) i
          right_inv := fun ⟨s, f⟩ => by ext <;> simp }
      have hpi_eq : (PMF.pi fun _ : Fin (k + 1) => μS).map eCons =
          pairProdDist μS (PMF.pi fun _ : Fin k => μS) := by
        have := Fintype.ofFinite (Fin (k + 1) → AttemptSeed p L)
        classical
        ext ⟨s, f⟩
        rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single (eCons.symm (s, f))]
        · rw [Equiv.apply_symm_apply]
          simp only [↓reduceIte, pairProdDist_apply, PMF.pi_apply,
            Fin.prod_univ_succ, eCons, Equiv.coe_fn_symm_mk, Fin.cons_zero, Fin.cons_succ]
        · intro g _ hg
          have : (s, f) ≠ eCons g := fun h => hg (by rw [h, Equiv.symm_apply_apply])
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hstep_run : ∀ seeds : Fin (k + 1) → AttemptSeed p L,
          (compressDet D j ε K_max L x₀ y₀ z₀ (k + 1) seeds v).run x y =
          (compressDet D j ε K_max L x₀ y₀ z₀ k (eCons seeds).2
            (if v.isLeaf then v else
              (attemptStep D j ε K_max L x₀ y₀ (eCons seeds).1 v x y).getD v)).run x y :=
        fun seeds => compressAttemptDet_run D j ε K_max L x₀ y₀ (seeds 0) v _ x y
      simp_rw [hstep_run]
      have hcomp : ((PMF.pi fun _ : Fin (k + 1) => μS).map fun seeds =>
            (compressDet D j ε K_max L x₀ y₀ z₀ k (eCons seeds).2
              (if v.isLeaf then v else
                (attemptStep D j ε K_max L x₀ y₀ (eCons seeds).1 v x y).getD v)).run x y) =
          ((PMF.pi fun _ : Fin (k + 1) => μS).map eCons).map fun sf =>
            (compressDet D j ε K_max L x₀ y₀ z₀ k sf.2
              (if v.isLeaf then v else
                (attemptStep D j ε K_max L x₀ y₀ sf.1 v x y).getD v)).run x y := by
        rw [PMF.map_comp]; rfl
      rw [hcomp, hpi_eq]
      rw [pairProdDist_eq_bind]
      rw [PMF.map_bind]
      have hinner : ∀ s : AttemptSeed p L,
          ((PMF.pi fun _ : Fin k => μS).map (s, ·)).map
            (fun sf => (compressDet D j ε K_max L x₀ y₀ z₀ k sf.2
              (if v.isLeaf then v else
                (attemptStep D j ε K_max L x₀ y₀ sf.1 v x y).getD v)).run x y) =
          (runAttempts D j ε K_max L x₀ y₀ x y k
            (if v.isLeaf then v else
              (attemptStep D j ε K_max L x₀ y₀ s v x y).getD v)).map fun w => w.leafVal z₀ j := by
        intro s
        rw [PMF.map_comp]
        dsimp only [Function.comp_def, μS]
        exact compressPublicCoin_run_law (p := p) D j ε K_max L x₀ y₀ z₀ x y k _
      simp_rw [hinner]
      change (μS.bind fun s => (runAttempts D j ε K_max L x₀ y₀ x y k
          (if v.isLeaf then v else (attemptStep D j ε K_max L x₀ y₀ s v x y).getD v)).map
            fun w => w.leafVal z₀ j) =
        ((attemptKernel D j ε K_max L x₀ y₀ x y v).bind
          (runAttempts D j ε K_max L x₀ y₀ x y k)).map fun w => w.leafVal z₀ j
      rw [attemptKernel_eq]
      split_ifs with hv
      · simp only [PMF.pure_bind, PMF.bind_const]
      · rw [PMF.map_bind, PMF.bind_map]; rfl

/-! ### 5. Main Communication Direct Product Theorem (`thm: direct product`, [BRWY13]) -/

/-- Event-probability difference between two finite PMFs is bounded by their TV distance `dist`. -/
private theorem abs_toOuterMeasure_sub_le_dist {α : Type*} [Fintype α] (P Q : PMF α) (E : Set α) :
    |(P.toOuterMeasure E).toReal - (Q.toOuterMeasure E).toReal| ≤ dist P Q := by
  classical
  have hE : ∀ R : PMF α, (R.toOuterMeasure E).toReal =
      ∑ a : α, if a ∈ E then (R a).toReal else 0 := fun R => by
    rw [PMF.toOuterMeasure_apply, tsum_fintype,
      ENNReal.toReal_sum (fun a _ => by
        by_cases ha : a ∈ E
        · simp [Set.indicator_of_mem ha, PMF.apply_ne_top]
        · simp [Set.indicator_of_notMem ha])]
    refine Finset.sum_congr rfl fun a _ => by
      by_cases ha : a ∈ E
      · simp [ha]
      · simp [ha]
  rw [hE P, hE Q]
  have hle1 : (∑ a : α, if a ∈ E then (P a).toReal else 0) -
      (∑ a : α, if a ∈ E then (Q a).toReal else 0) ≤
      ∑ a ∈ Finset.univ.filter fun a => (Q a).toReal < (P a).toReal,
        ((P a).toReal - (Q a).toReal) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_filter]
    refine Finset.sum_le_sum fun a _ => ?_
    split_ifs <;> linarith
  have hle2 : (∑ a : α, if a ∈ E then (Q a).toReal else 0) -
      (∑ a : α, if a ∈ E then (P a).toReal else 0) ≤
      ∑ a ∈ Finset.univ.filter fun a => (P a).toReal < (Q a).toReal,
        ((Q a).toReal - (P a).toReal) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_filter]
    refine Finset.sum_le_sum fun a _ => ?_
    split_ifs <;> linarith
  rw [← PMF.dist_eq_sum_filter_lt P Q] at hle1
  rw [← PMF.dist_eq_sum_filter_lt Q P, dist_comm] at hle2
  exact abs_le.mpr ⟨by linarith, hle1⟩

/-- Helper: `Nat.clog 2 m ≤ Real.logb 2 m + 1` for all `m ≥ 1`. -/
private theorem clog_two_le_logb_add_one {m : ℕ} (hm : 1 ≤ m) :
    (Nat.clog 2 m : ℝ) ≤ Real.logb 2 (m : ℝ) + 1 := by
  by_cases h1 : m = 1
  · subst h1; simp
  · have hm2 : 2 ≤ m := by omega
    have hclog_pos : 1 ≤ Nat.clog 2 m := by
      have : 0 < Nat.clog 2 m := Nat.clog_pos (by norm_num) (by omega)
      omega
    have hlt : 2 ^ (Nat.clog 2 m - 1) < m :=
      Nat.pow_pred_clog_lt_self 2 (by omega)
    have hltR : ((2 : ℝ) ^ (Nat.clog 2 m - 1)) < (m : ℝ) := by exact_mod_cast hlt
    have hlog := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by positivity) hltR
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at hlog
    have hsub : ((Nat.clog 2 m - 1 : ℕ) : ℝ) = (Nat.clog 2 m : ℝ) - 1 := by
      rw [Nat.cast_sub hclog_pos, Nat.cast_one]
    linarith

end DirectProductCompression

/-- Coupling TV bound for pairing a base PMF `μ` with two conditional kernels `f, g`. -/
private theorem dist_bind_pair_le {α β : Type*} [Fintype α] [Fintype β]
    (μ : PMF α) (f g : α → PMF β) :
    dist (μ.bind fun a => (f a).map (a, ·)) (μ.bind fun a => (g a).map (a, ·)) ≤
      ∑ a : α, (μ a).toReal * dist (f a) (g a) := by
  have htri := dist_bind_triangle μ μ (fun a => (f a).map (a, ·)) (fun a => (g a).map (a, ·))
  rw [dist_self, zero_add] at htri
  exact htri.trans (Finset.sum_le_sum fun a _ =>
    mul_le_mul_of_nonneg_left (PMF.dist_map_le (f a) (g a) (a, ·)) ENNReal.toReal_nonneg)

/-- If a PMF's support is contained in `E`, its outer measure of `E` equals `1`. -/
private theorem toOuterMeasure_eq_one_of_support_subset {α : Type*}
    (P : PMF α) {E : Set α} (hsub : P.support ⊆ E) :
    (P.toOuterMeasure E).toReal = 1 := by
  have h1 : P.toOuterMeasure E = 1 := by
    have hle := MeasureTheory.measure_mono (μ := P.toOuterMeasure) hsub
    have hsupp1 : P.toOuterMeasure P.support = 1 := by
      rw [PMF.toOuterMeasure_apply]
      have : ∑' q, P.support.indicator P q = ∑' q, P q := tsum_congr fun q => by
        by_cases hq : q ∈ P.support
        · simp [Set.indicator_of_mem hq]
        · simp [(PMF.apply_eq_zero_iff _ _).mpr hq]
      rw [this, PMF.tsum_coe]
    exact le_antisymm (by
      rw [← PMF.tsum_coe P, PMF.toOuterMeasure_apply]
      exact tsum_le_tsum fun q => Set.indicator_le_self _ _ q) (hsupp1 ▸ hle)
  rw [h1, ENNReal.toReal_one]

/-- Small-depth (`T ≤ 10⁻⁶ * n`) contradiction in the BRWY13 direct product proof: a 0-bit
public-coin protocol drawing `l ~ D_u(M)` already wins with probability `≥ 0.99 > 2 / 3`. -/
private theorem direct_product_small_T {X Y Z : Type*} [Fintype X] [Fintype Y]
    (R : X → Y → Z → Prop) (μX : PMF X) (μY : PMF Y)
    {n C T : ℕ} (hn : 0 < n) (p : Protocol (Fin n → X) (Fin n → Y) (Fin n → Z))
    (hpT : p.depth ≤ T) (hsingle : maxSuccessProb R (pairProdDist μX μY) C ≤ 2 / 3)
    (j : Fin n) (D_u : PMF ((Fin n → X) × (Fin n → Y)))
    (hwin : ∀ ω ∈ D_u.support, R (ω.1 j) (ω.2 j) ((ProtocolLeaf.runLeaf p ω.1 ω.2).leafOutput j))
    (hsupp_u : (D_u.map fun ω => (ω.1 j, ω.2 j)).support ⊆ (pairProdDist μX μY).support)
    (hkl_inp : klBits (D_u.map fun ω => (ω.1 j, ω.2 j)) (pairProdDist μX μY) ≤
      6 * (1 / (10 : ℝ) ^ 6))
    (hmi : mutualInfo (D_u.map fun ω => ((ω.1 j, ω.2 j), ProtocolLeaf.runLeaf p ω.1 ω.2)) ≤
      6 * ((p.depth : ℝ) / (n : ℝ) + 1 / (10 : ℝ) ^ 6))
    (hsmallT : (T : ℝ) ≤ (1 / (10 : ℝ) ^ 6) * (n : ℝ)) : False := by
  classical
  set α : ℝ := 1 / (10 : ℝ) ^ 6
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hp_le_T : (p.depth : ℝ) ≤ (T : ℝ) := Nat.cast_le.mpr hpT
  have hlog2_le : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set P_u : PMF ((X × Y) × ProtocolLeaf p) :=
    D_u.map fun ω => ((ω.1 j, ω.2 j), ProtocolLeaf.runLeaf p ω.1 ω.2)
  set μM : PMF (ProtocolLeaf p) := D_u.map fun ω => ProtocolLeaf.runLeaf p ω.1 ω.2
  set Q_u : PMF ((X × Y) × ProtocolLeaf p) := pairProdDist (pairProdDist μX μY) μM
  have hsupp_PQ : P_u.support ⊆ Q_u.support := by
    intro xyl hmem
    rw [PMF.mem_support_map_iff] at hmem
    obtain ⟨ω, hω, rfl⟩ := hmem
    rw [PMF.mem_support_iff, pairProdDist_apply]
    have h1 : (pairProdDist μX μY) (ω.1 j, ω.2 j) ≠ 0 :=
      (PMF.mem_support_iff _ _).mp (hsupp_u ((PMF.mem_support_map_iff _ _ _).mpr ⟨ω, hω, rfl⟩))
    have h2 : μM (ProtocolLeaf.runLeaf p ω.1 ω.2) ≠ 0 :=
      (PMF.mem_support_iff _ _).mp ((PMF.mem_support_map_iff _ _ _).mpr ⟨ω, hω, rfl⟩)
    exact mul_ne_zero h1 h2
  have hkl_PQ : klBits P_u Q_u ≤ 18 * α := by
    have hprod := klBits_prod_right P_u (pairProdDist μX μY) μM hsupp_PQ
    have hfst : P_u.map Prod.fst = D_u.map fun ω => (ω.1 j, ω.2 j) := by rw [PMF.map_comp]; rfl
    have hsnd : P_u.map Prod.snd = μM := by rw [PMF.map_comp]; rfl
    rw [hfst, hsnd, klBits_self, add_zero] at hprod
    have hp_div : (p.depth : ℝ) / (n : ℝ) ≤ α :=
      (div_le_iff₀ hnR).mpr (by linarith only [hp_le_T, hsmallT])
    calc klBits P_u Q_u
        = klBits (D_u.map fun ω => (ω.1 j, ω.2 j)) (pairProdDist μX μY) + mutualInfo P_u := hprod
      _ ≤ 6 * α + 6 * ((p.depth : ℝ) / (n : ℝ) + α) := add_le_add hkl_inp hmi
      _ ≤ 18 * α := by linarith only [hp_div]
  have hdist_PQ : dist P_u Q_u ≤ 0.01 := by
    have hpin := dist_le_sqrt_klBits hsupp_PQ
    have harg : Real.log 2 / 2 * klBits P_u Q_u ≤ 0.01 ^ 2 := by
      have h1 : klBits P_u Q_u ≤ 18 / (10 : ℝ) ^ 6 := by
        dsimp only [α] at hkl_PQ; linarith only [hkl_PQ]
      have h2 : Real.log 2 / 2 * klBits P_u Q_u ≤ (1 / 2) * (18 / (10 : ℝ) ^ 6) :=
        mul_le_mul (by linarith only [hlog2_le]) h1
          (klBits_nonneg hsupp_PQ) (by norm_num)
      linarith only [h2]
    calc dist P_u Q_u ≤ Real.sqrt (Real.log 2 / 2 * klBits P_u Q_u) := hpin
      _ ≤ Real.sqrt (0.01 ^ 2) := Real.sqrt_le_sqrt harg
      _ = 0.01 := Real.sqrt_sq (by norm_num)
  let π₀ : PublicCoin X Y Z :=
    μM.map fun (l : ProtocolLeaf p) => Protocol.output (ProtocolLeaf.leafOutput l j)
  have hdepth0 : π₀.depth ≤ C := by
    unfold PublicCoin.depth PMF.maxCost π₀
    refine iSup₂_le fun q hq => ?_
    rw [PMF.mem_support_map_iff] at hq
    obtain ⟨l, -, rfl⟩ := hq
    simp [Protocol.depth]
  have hwin_P : (P_u.toOuterMeasure
      {q : (X × Y) × ProtocolLeaf p | R q.1.1 q.1.2 (ProtocolLeaf.leafOutput q.2 j)}).toReal = 1 :=
    toOuterMeasure_eq_one_of_support_subset P_u fun q hq => by
      rw [PMF.mem_support_map_iff] at hq
      obtain ⟨ω, hω, rfl⟩ := hq
      exact hwin ω hω
  have hsucc_eq : pubCoinDistributionalSuccess π₀ (pairProdDist μX μY) R =
      (Q_u.toOuterMeasure
        {q : (X × Y) × ProtocolLeaf p |
          R q.1.1 q.1.2 (ProtocolLeaf.leafOutput q.2 j)}).toReal := by
    rw [pubCoinDistributionalSuccess_eq]
    congr 1
    have hmap_eq : (π₀.bind fun q => (pairProdDist μX μY).map fun xy => (xy, q.run xy.1 xy.2)) =
        Q_u.map fun (ql : (X × Y) × ProtocolLeaf p) =>
          (ql.1, ProtocolLeaf.leafOutput ql.2 j) := by
      set μXY := pairProdDist μX μY
      ext ⟨xy, z⟩
      simp only [π₀, Q_u, PMF.bind_map]
      change (μM.bind fun l => μXY.map fun xy' => (xy', l.leafOutput j)) (xy, z) =
        ((μXY.bind fun xy' => μM.map (xy', ·)).map
          fun ql => (ql.1, ql.2.leafOutput j)) (xy, z)
      rw [PMF.map_bind]
      simp only [PMF.map_comp, Function.comp_def, PMF.bind_apply, tsum_fintype]
      simp_rw [PMF.map_apply, tsum_fintype, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun xy' _ => Finset.sum_congr rfl fun l _ => ?_
      split_ifs <;> ring
    rw [hmap_eq, PMF.toOuterMeasure_map_apply]; rfl
  have habs := abs_toOuterMeasure_sub_le_dist P_u Q_u
    {q : (X × Y) × ProtocolLeaf p | R q.1.1 q.1.2 (ProtocolLeaf.leafOutput q.2 j)}
  have hpub_ge : 0.99 ≤ pubCoinDistributionalSuccess π₀ (pairProdDist μX μY) R := by
    rw [hsucc_eq]; linarith only [(abs_le.mp habs).2, hwin_P, hdist_PQ]
  have hmax_ge : pubCoinDistributionalSuccess π₀ (pairProdDist μX μY) R ≤
      maxSuccessProb R (pairProdDist μX μY) C :=
    pubCoinDistributionalSuccess_le_maxSuccessProb hdepth0
  linarith only [hsingle, hpub_ge, hmax_ge]

/-- Truncation TV bound `dist P_clip P_trunc ≤ 0.01` via Markov on `pathKLClipA + pathKLClipB`
under `P_real`. -/
private theorem dist_P_clip_P_trunc_le {X Y Z : Type*} [Fintype X] [Fintype Y]
    {n T : ℕ} (hn : 0 < n) (p : Protocol (Fin n → X) (Fin n → Y) (Fin n → Z))
    (hpT : p.depth ≤ T) (j : Fin n) (D_u : PMF ((Fin n → X) × (Fin n → Y)))
    (hmi : mutualInfo (D_u.map fun ω => ((ω.1 j, ω.2 j), ProtocolLeaf.runLeaf p ω.1 ω.2)) ≤
      6 * ((p.depth : ℝ) / (n : ℝ) + 1 / (10 : ℝ) ^ 6))
    {ε I₀ K_max : ℝ} (hε0 : 0 < ε) (hε_eq : ε = 1 / ((10 : ℝ) ^ 20 * ((T : ℝ) + 1) ^ 2))
    (hε_le_quarter : ε ≤ 1 / 4) (hε_lt_half : ε < 1 / 2)
    (hI₀_eq : I₀ = 6 * ((T : ℝ) / (n : ℝ) + 1 / (10 : ℝ) ^ 6))
    (hK_eq : K_max = 600 * I₀) (hK_pos : 0 < K_max)
    (hdist_sim : dist (D_u.map fun ω => ((ω.1 j, ω.2 j), ProtocolLeaf.runLeaf p ω.1 ω.2))
      ((D_u.map fun ω => (ω.1 j, ω.2 j)).bind fun xy =>
        (simTranscript p D_u j xy.1 xy.2).map (xy, ·)) ≤ 0.002)
    (hdist_clip : dist ((D_u.map fun ω => (ω.1 j, ω.2 j)).bind fun xy =>
        (simTranscript p D_u j xy.1 xy.2).map (xy, ·))
      ((D_u.map fun ω => (ω.1 j, ω.2 j)).bind fun xy =>
        (simClip p D_u j ε xy.1 xy.2).map (xy, ·)) ≤ 0.0001) :
    dist ((D_u.map fun ω => (ω.1 j, ω.2 j)).bind fun xy =>
        (simClip p D_u j ε xy.1 xy.2).map (xy, ·))
      ((D_u.map fun ω => (ω.1 j, ω.2 j)).bind fun xy =>
        (simTrunc p D_u j ε K_max xy.1 xy.2 0 0).map (xy, ·)) ≤ 0.01 := by
  classical
  set α : ℝ := 1 / (10 : ℝ) ^ 6
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hp_le_T : (p.depth : ℝ) ≤ (T : ℝ) := Nat.cast_le.mpr hpT
  have hI₀_ge_α : 6 * α ≤ I₀ := by
    rw [hI₀_eq]
    have : 0 ≤ (T : ℝ) / (n : ℝ) := by positivity
    linarith only [this]
  set μD : PMF (X × Y) := D_u.map fun ω => (ω.1 j, ω.2 j)
  set P_real : PMF ((X × Y) × ProtocolLeaf p) :=
    D_u.map fun ω => ((ω.1 j, ω.2 j), ProtocolLeaf.runLeaf p ω.1 ω.2)
  set P_sim : PMF ((X × Y) × ProtocolLeaf p) :=
    μD.bind fun xy => (simTranscript p D_u j xy.1 xy.2).map (xy, ·)
  set P_clip : PMF ((X × Y) × ProtocolLeaf p) :=
    μD.bind fun xy => (simClip p D_u j ε xy.1 xy.2).map (xy, ·)
  set P_trunc : PMF ((X × Y) × ProtocolLeaf p) :=
    μD.bind fun xy => (simTrunc p D_u j ε K_max xy.1 xy.2 0 0).map (xy, ·)
  have h1 : dist P_clip P_trunc ≤
      ∑ xy : X × Y, (μD xy).toReal *
        dist (simClip p D_u j ε xy.1 xy.2) (simTrunc p D_u j ε K_max xy.1 xy.2 0 0) :=
    dist_bind_pair_le μD (fun xy : X × Y => simClip p D_u j ε xy.1 xy.2)
      (fun xy : X × Y => simTrunc p D_u j ε K_max xy.1 xy.2 0 0)
  set B_bad : Set ((X × Y) × ProtocolLeaf p) :=
    {q | K_max < pathKLClipA p D_u j ε q.1.1 q.2 + pathKLClipB p D_u j ε q.1.2 q.2}
  have hclip_bad :
      ∑ xy : X × Y, (μD xy).toReal *
        dist (simClip p D_u j ε xy.1 xy.2) (simTrunc p D_u j ε K_max xy.1 xy.2 0 0) ≤
      (P_clip.toOuterMeasure B_bad).toReal := by
    have hmeas_clip : (P_clip.toOuterMeasure B_bad).toReal =
        ∑ xy : X × Y, (μD xy).toReal *
          ∑ l : ProtocolLeaf p, if K_max < pathKLClipA p D_u j ε xy.1 l +
            pathKLClipB p D_u j ε xy.2 l then
              (simClip p D_u j ε xy.1 xy.2 l).toReal else 0 := by
      rw [PMF.toOuterMeasure_apply, tsum_fintype, Fintype.sum_prod_type,
        ENNReal.toReal_sum (fun _ _ => ENNReal.sum_ne_top.mpr fun _ _ =>
          ne_top_of_le_ne_top (PMF.apply_ne_top _ _) (Set.indicator_le_self _ _ _))]
      refine Finset.sum_congr rfl fun xy _ => ?_
      rw [ENNReal.toReal_sum (fun _ _ =>
        ne_top_of_le_ne_top (PMF.apply_ne_top _ _) (Set.indicator_le_self _ _ _)), Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      have hP : P_clip (xy, l) = μD xy * simClip p D_u j ε xy.1 xy.2 l := by
        simp only [P_clip, PMF.bind_apply, tsum_fintype]
        rw [Finset.sum_eq_single xy]
        · simp [PMF.map_apply, tsum_fintype]
        · intro xy' _ hne
          have : ((simClip p D_u j ε xy'.1 xy'.2).map (xy', ·)) (xy, l) = 0 := by
            rw [PMF.map_apply, tsum_fintype]
            exact Finset.sum_eq_zero fun l' _ => by
              have : (xy, l) ≠ (xy', l') := fun h => hne (congrArg Prod.fst h).symm
              simp [this]
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      by_cases hm : (xy, l) ∈ B_bad
      · have hlt : K_max < pathKLClipA p D_u j ε xy.1 l + pathKLClipB p D_u j ε xy.2 l := hm
        simp [Set.indicator_of_mem hm, hlt, hP, ENNReal.toReal_mul]
      · have hnlt : ¬K_max < pathKLClipA p D_u j ε xy.1 l + pathKLClipB p D_u j ε xy.2 l := hm
        simp [Set.indicator_of_notMem hm, hnlt]
    rw [hmeas_clip]
    exact Finset.sum_le_sum fun xy _ =>
      mul_le_mul_of_nonneg_left (dist_simTrunc_simClip_le p D_u j hε_lt_half xy.1 xy.2)
        ENNReal.toReal_nonneg
  have hreal_bad : (P_real.toOuterMeasure B_bad).toReal ≤ 0.005 := by
    have hmarkov : K_max * (P_real.toOuterMeasure B_bad).toReal ≤
        ∑ ω : (Fin n → X) × (Fin n → Y), (D_u ω).toReal *
          (pathKLClipA p D_u j ε (ω.1 j) (ProtocolLeaf.runLeaf p ω.1 ω.2) +
           pathKLClipB p D_u j ε (ω.2 j) (ProtocolLeaf.runLeaf p ω.1 ω.2)) := by
      have hmeas_r : (P_real.toOuterMeasure B_bad).toReal =
          ∑ ω : (Fin n → X) × (Fin n → Y),
            if K_max < pathKLClipA p D_u j ε (ω.1 j) (ProtocolLeaf.runLeaf p ω.1 ω.2) +
              pathKLClipB p D_u j ε (ω.2 j) (ProtocolLeaf.runLeaf p ω.1 ω.2) then
              (D_u ω).toReal else 0 := by
        rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply, tsum_fintype,
          ENNReal.toReal_sum (fun _ _ =>
            ne_top_of_le_ne_top (PMF.apply_ne_top _ _) (Set.indicator_le_self _ _ _))]
        refine Finset.sum_congr rfl fun ω _ => ?_
        by_cases h : K_max < pathKLClipA p D_u j ε (ω.1 j) (ProtocolLeaf.runLeaf p ω.1 ω.2) +
            pathKLClipB p D_u j ε (ω.2 j) (ProtocolLeaf.runLeaf p ω.1 ω.2)
        · have hm : ω ∈ (fun ω => ((ω.1 j, ω.2 j), ProtocolLeaf.runLeaf p ω.1 ω.2)) ⁻¹' B_bad := h
          simp [Set.indicator_of_mem hm, h]
        · have hm : ω ∉ (fun ω => ((ω.1 j, ω.2 j), ProtocolLeaf.runLeaf p ω.1 ω.2)) ⁻¹' B_bad := h
          simp [Set.indicator_of_notMem hm, h]
      rw [hmeas_r, Finset.mul_sum]
      refine Finset.sum_le_sum fun ω _ => ?_
      split_ifs with hlt
      · rw [mul_comm]
        exact mul_le_mul_of_nonneg_left hlt.le ENNReal.toReal_nonneg
      · rw [mul_zero]
        exact mul_nonneg ENNReal.toReal_nonneg
          (add_nonneg (pathKLClipA_nonneg p D_u j hε_lt_half _ _)
            (pathKLClipB_nonneg p D_u j hε_lt_half _ _))
    have hexp_clip :
        ∑ ω : (Fin n → X) × (Fin n → Y), (D_u ω).toReal *
          (pathKLClipA p D_u j ε (ω.1 j) (ProtocolLeaf.runLeaf p ω.1 ω.2) +
           pathKLClipB p D_u j ε (ω.2 j) (ProtocolLeaf.runLeaf p ω.1 ω.2)) ≤ 3 * I₀ := by
      have hpt_le : ∀ ω : (Fin n → X) × (Fin n → Y),
          pathKLClipA p D_u j ε (ω.1 j) (ProtocolLeaf.runLeaf p ω.1 ω.2) +
          pathKLClipB p D_u j ε (ω.2 j) (ProtocolLeaf.runLeaf p ω.1 ω.2) ≤
          2 * pathKL p D_u j (ω.1 j) (ω.2 j) (ProtocolLeaf.runLeaf p ω.1 ω.2) +
            (p.depth : ℝ) * (10 * Real.sqrt ε) := fun ω =>
        pathKLClip_le p D_u j hε0.le hε_le_quarter _ _ _
      have hsum_le :
          ∑ ω : (Fin n → X) × (Fin n → Y), (D_u ω).toReal *
            (pathKLClipA p D_u j ε (ω.1 j) (ProtocolLeaf.runLeaf p ω.1 ω.2) +
             pathKLClipB p D_u j ε (ω.2 j) (ProtocolLeaf.runLeaf p ω.1 ω.2)) ≤
          2 * internalKL p D_u j + (p.depth : ℝ) * (10 * Real.sqrt ε) := by
        calc _ ≤ ∑ ω, (D_u ω).toReal *
                (2 * pathKL p D_u j (ω.1 j) (ω.2 j) (ProtocolLeaf.runLeaf p ω.1 ω.2) +
                  (p.depth : ℝ) * (10 * Real.sqrt ε)) :=
              Finset.sum_le_sum fun ω _ =>
                mul_le_mul_of_nonneg_left (hpt_le ω) ENNReal.toReal_nonneg
          _ = 2 * (∑ ω, (D_u ω).toReal *
                pathKL p D_u j (ω.1 j) (ω.2 j) (ProtocolLeaf.runLeaf p ω.1 ω.2)) +
              (∑ ω, (D_u ω).toReal) * ((p.depth : ℝ) * (10 * Real.sqrt ε)) := by
              simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
              congr 1; rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun _ _ => by ring
          _ = 2 * internalKL p D_u j + (p.depth : ℝ) * (10 * Real.sqrt ε) := by
              rw [expected_pathKL_eq_internalKL, PMF.sum_toReal, one_mul]
      have hint_le : internalKL p D_u j ≤ I₀ := by
        have hi := internalKL_le_mutualInfo p D_u j
        have h2 : 6 * ((p.depth : ℝ) / (n : ℝ) + α) ≤ I₀ := by
          rw [hI₀_eq]; gcongr
        exact (hi.trans hmi).trans h2
      have hsqrt_eps : (p.depth : ℝ) * (10 * Real.sqrt ε) ≤ α := by
        have hrt : Real.sqrt ε = 1 / ((10 : ℝ) ^ 10 * ((T : ℝ) + 1)) := by
          rw [hε_eq, Real.sqrt_div (by norm_num), Real.sqrt_one,
            Real.sqrt_mul (by positivity),
            show (10 : ℝ) ^ 20 = ((10 : ℝ) ^ 10) ^ 2 by norm_num,
            Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)]
        rw [hrt]
        have hdiv1 : (p.depth : ℝ) / ((T : ℝ) + 1) ≤ 1 :=
          (div_le_one (by positivity)).mpr (by linarith only [hp_le_T])
        have h2 : (p.depth : ℝ) * (10 * (1 / ((10 : ℝ) ^ 10 * ((T : ℝ) + 1)))) =
            ((p.depth : ℝ) / ((T : ℝ) + 1)) * (10 / (10 : ℝ) ^ 10) := by field_simp
        rw [h2]
        have h10 : (10 : ℝ) / (10 : ℝ) ^ 10 ≤ α := by dsimp only [α]; norm_num
        calc ((p.depth : ℝ) / ((T : ℝ) + 1)) * (10 / (10 : ℝ) ^ 10)
            ≤ 1 * (10 / (10 : ℝ) ^ 10) := mul_le_mul_of_nonneg_right hdiv1 (by positivity)
          _ ≤ α := by linarith only [h10]
      linarith only [hsum_le, hint_le, hsqrt_eps, hI₀_ge_α, hα_pos]
    have hle_k : K_max * (P_real.toOuterMeasure B_bad).toReal ≤ 3 * I₀ :=
      hmarkov.trans hexp_clip
    have hdiv : (P_real.toOuterMeasure B_bad).toReal ≤ (3 * I₀) / K_max :=
      (le_div_iff₀ hK_pos).mpr (by linarith only [hle_k])
    have hval : (3 * I₀) / K_max = 0.005 := by
      have hI₀_ne : I₀ ≠ 0 := by linarith only [hI₀_ge_α, hα_pos]
      rw [hK_eq]; field_simp [hI₀_ne]; norm_num
    linarith only [hdiv, hval]
  have habs := abs_toOuterMeasure_sub_le_dist P_clip P_real B_bad
  have hdist_cr : dist P_clip P_real ≤ 0.0021 := by
    have htri := dist_triangle P_clip P_sim P_real
    rw [dist_comm P_clip P_sim, dist_comm P_sim P_real] at htri
    linarith only [htri, hdist_clip, hdist_sim]
  have hbad_clip : (P_clip.toOuterMeasure B_bad).toReal ≤ 0.0071 := by
    linarith only [(abs_le.mp habs).2, hreal_bad, hdist_cr]
  exact h1.trans (hclip_bad.trans (by linarith only [hbad_clip]))

/-- **Communication Direct Product Theorem (`thm: direct product`, [BRWY13],
`main.tex:1011-1016`)**:
for any communication relation `R : X → Y → Z → Prop` over finite domains (`[Nonempty Z]`), any
product input distribution `μX × μY`, and any `n > 0`, `C`, `T` satisfying
`T * (log₂ (T + 2)) ^ 2 ≤ (1 / 10 ^ 13) * n * C` and `maxSuccessProb R (μX × μY) C ≤ 2 / 3`,
the `n`-fold direct product satisfies
`maxSuccessProb (prodRel R n) (prodDist μX μY n) T ≤ 2 ^ (-10⁻⁶ * n)`. -/
theorem thm_direct_product {X Y Z : Type*} [Finite X] [Finite Y] [Nonempty Z]
    (R : X → Y → Z → Prop) (μX : PMF X) (μY : PMF Y)
    {n C T : ℕ} (hn : 0 < n)
    (hbudget : (T : ℝ) * (Real.logb 2 ((T : ℝ) + 2)) ^ 2 ≤
      (1 / (10 : ℝ) ^ 13) * (n : ℝ) * (C : ℝ))
    (hsingle : maxSuccessProb R (pairProdDist μX μY) C ≤ 2 / 3) :
    maxSuccessProb (prodRel R n) (prodDist μX μY n) T ≤
      (2 : ℝ) ^ (-(10 : ℝ) ^ (-6 : ℤ) * (n : ℝ)) := by
  have := Fintype.ofFinite X
  have := Fintype.ofFinite Y
  classical
  set α : ℝ := 1 / (10 : ℝ) ^ 6
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  have hα_eq : (10 : ℝ) ^ (-6 : ℤ) = α := by dsimp only [α]; norm_num
  rw [hα_eq, maxSuccessProb_le_iff]
  intro p hpT
  by_contra hgt
  push Not at hgt
  have hprob : (2 : ℝ) ^ (-α * (n : ℝ)) ≤
      ((prodDist μX μY n).toOuterMeasure
        {ω : (Fin n → X) × (Fin n → Y) | prodRel R n ω.1 ω.2 (p.run ω.1 ω.2)}).toReal :=
    hgt.le
  obtain ⟨j, D_u, hwin, hsupp_u, hkl_inp, hsim_kl, hmi⟩ :=
    brwy_extract_good_coord hn R μX μY p hα_pos hprob
  have hlog2_le : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hp_le_T : (p.depth : ℝ) ≤ (T : ℝ) := Nat.cast_le.mpr hpT
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  -- Two-case split on whether `T ≤ α * n` (Case A: 0-bit simulator) or `α * n < T` (Case B:
  -- BRWY13/BBCR13 block rejection-sampling compressor).
  by_cases hsmallT : (T : ℝ) ≤ α * (n : ℝ)
  · exact direct_product_small_T R μX μY hn p hpT hsingle j D_u hwin hsupp_u hkl_inp hmi hsmallT
  · -- **Case B**: `α * n < T` (so `1 ≤ T` and `1 < 10^6 * (T / n)`).
    push Not at hsmallT
    have hT_pos : 1 ≤ T := by
      by_contra h0; have : T = 0 := by omega
      subst this; simp at hsmallT; linarith [mul_pos hα_pos hnR]
    set I₀ : ℝ := 6 * ((T : ℝ) / (n : ℝ) + α)
    have hI₀_pos : 0 < I₀ := by positivity
    have hI₀_le : I₀ ≤ 12 * ((T : ℝ) / (n : ℝ)) := by
      have : α < (T : ℝ) / (n : ℝ) := (lt_div_iff₀ hnR).mpr hsmallT
      dsimp only [I₀]; linarith only [this]
    set ε : ℝ := 1 / ((10 : ℝ) ^ 20 * ((T : ℝ) + 1) ^ 2)
    have hε0 : 0 < ε := by positivity
    have hε_le_quarter : ε ≤ 1 / 4 := by
      dsimp only [ε]; rw [div_le_iff₀ (by positivity)]
      have : (1 : ℝ) ≤ (T : ℝ) + 1 := by linarith
      nlinarith only [this]
    have hε_lt_half : ε < 1 / 2 := by linarith only [hε_le_quarter]
    set L : ℕ := Nat.clog 2 (10 ^ 20 * (T + 1) ^ 2)
    have hL : (2 : ℝ) ^ (-(L : ℤ)) ≤ ε := by
      have hpow : 10 ^ 20 * (T + 1) ^ 2 ≤ 2 ^ L := Nat.le_pow_clog (by norm_num) _
      have hpowR : (10 : ℝ) ^ 20 * ((T : ℝ) + 1) ^ 2 ≤ (2 : ℝ) ^ L := by exact_mod_cast hpow
      dsimp only [ε]
      rw [zpow_neg, zpow_natCast, one_div]
      exact inv_anti₀ (by positivity) hpowR
    set K_max : ℝ := 600 * I₀
    have hK_pos : 0 < K_max := by positivity
    set A_max : ℕ := ⌈20 * 256 * (2 * (L : ℝ) + 1) * (1 + 12 * K_max)⌉₊
    have hA_pos : 0 < A_max := by
      refine Nat.ceil_pos.mpr ?_; positivity
    obtain ⟨x₀, _⟩ := μX.support_nonempty
    obtain ⟨y₀, _⟩ := μY.support_nonempty
    obtain ⟨z₀_elem⟩ := ‹Nonempty Z›
    let z₀ : Fin n → Z := fun _ => z₀_elem
    -- Construct the compressed public-coin protocol `π`!
    let π : PublicCoin X Y Z := compressPublicCoin (p := p) D_u j ε K_max L x₀ y₀ z₀ A_max
    -- Step 1: Bound `π.depth ≤ C`!
    have hlogT2_ge1 : (1 : ℝ) ≤ Real.logb 2 ((T : ℝ) + 2) := by
      have h2 : (2 : ℝ) ≤ (T : ℝ) + 2 := by linarith
      have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num) h2
      rwa [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at this
    have hL_le : (L : ℝ) ≤ 70 * Real.logb 2 ((T : ℝ) + 2) := by
      have h1 := clog_two_le_logb_add_one (m := 10 ^ 20 * (T + 1) ^ 2)
        (Nat.one_le_iff_ne_zero.mpr (by positivity))
      have hcast : ((10 ^ 20 * (T + 1) ^ 2 : ℕ) : ℝ) = (10 : ℝ) ^ 20 * ((T : ℝ) + 1) ^ 2 := by
        push_cast; ring
      have hT1_sq : Real.logb 2 (((T : ℝ) + 1) ^ 2) = 2 * Real.logb 2 ((T : ℝ) + 1) := by
        rw [Real.logb_pow]; norm_num
      rw [hcast, Real.logb_mul (by positivity) (by positivity), hT1_sq] at h1
      have h10_20 : Real.logb 2 ((10 : ℝ) ^ 20) ≤ 67 := by
        have hle : (10 : ℝ) ^ 20 ≤ (2 : ℝ) ^ (67 : ℕ) := by norm_num
        have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hle
        have h67 : Real.logb 2 ((2 : ℝ) ^ (67 : ℕ)) = 67 := by
          rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]; norm_num
        exact hlog.trans_eq h67
      have hT1_le : Real.logb 2 ((T : ℝ) + 1) ≤ Real.logb 2 ((T : ℝ) + 2) :=
        Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) (by linarith)
      dsimp only [L]; linarith only [h1, h10_20, hT1_le, hlogT2_ge1]
    have h2L1_le : 2 * (L : ℝ) + 1 ≤ 141 * Real.logb 2 ((T : ℝ) + 2) := by
      linarith only [hL_le, hlogT2_ge1]
    have h1_le_ratio : (1 : ℝ) ≤ (10 : ℝ) ^ 6 * ((T : ℝ) / (n : ℝ)) := by
      have : α * (n : ℝ) < (T : ℝ) := hsmallT
      have h10 : α * (10 : ℝ) ^ 6 = 1 := by dsimp only [α]; norm_num
      have hdiv : α < (T : ℝ) / (n : ℝ) := (lt_div_iff₀ hnR).mpr this
      nlinarith only [h10, hdiv]
    have h12K_le : 1 + 12 * K_max ≤ (1.1 : ℝ) * (10 : ℝ) ^ 6 * ((T : ℝ) / (n : ℝ)) := by
      dsimp only [K_max]; linarith only [h1_le_ratio, hI₀_le]
    have hA_le : (A_max : ℝ) ≤ (8 : ℝ) * (10 : ℝ) ^ 11 * ((T : ℝ) / (n : ℝ)) *
        Real.logb 2 ((T : ℝ) + 2) := by
      set M : ℝ := (T : ℝ) / (n : ℝ) * Real.logb 2 ((T : ℝ) + 2)
      have hceil := (Nat.ceil_lt_add_one (show (0 : ℝ) ≤
        20 * 256 * (2 * (L : ℝ) + 1) * (1 + 12 * K_max) by positivity)).le
      have hprod1 : 20 * 256 * (2 * (L : ℝ) + 1) * (1 + 12 * K_max) ≤
          (7.94112 : ℝ) * (10 : ℝ) ^ 11 * M := by
        have ha : 0 ≤ 20 * 256 * (2 * (L : ℝ) + 1) := by positivity
        have hb : 0 ≤ (1.1 : ℝ) * (10 : ℝ) ^ 6 * ((T : ℝ) / (n : ℝ)) := by positivity
        have hstep : 20 * 256 * (2 * (L : ℝ) + 1) * (1 + 12 * K_max) ≤
            20 * 256 * (141 * Real.logb 2 ((T : ℝ) + 2)) *
              ((1.1 : ℝ) * (10 : ℝ) ^ 6 * ((T : ℝ) / (n : ℝ))) :=
          (mul_le_mul_of_nonneg_left h12K_le ha).trans
            (mul_le_mul_of_nonneg_right (by linarith only [h2L1_le]) hb)
        have hring : 20 * 256 * (141 * Real.logb 2 ((T : ℝ) + 2)) *
            ((1.1 : ℝ) * (10 : ℝ) ^ 6 * ((T : ℝ) / (n : ℝ))) =
            (7.94112 : ℝ) * (10 : ℝ) ^ 11 * M := by dsimp only [M]; ring
        exact hstep.trans_eq hring
      have h1_le_term : (1 : ℝ) ≤ (10 : ℝ) ^ 6 * M := by
        have hmul := mul_le_mul h1_le_ratio hlogT2_ge1 (by norm_num) (by positivity)
        have hring : (10 : ℝ) ^ 6 * ((T : ℝ) / (n : ℝ)) * Real.logb 2 ((T : ℝ) + 2) =
            (10 : ℝ) ^ 6 * M := by dsimp only [M]; ring
        linarith only [hmul, hring]
      have hM_nn : 0 ≤ M := by positivity
      have htarget : (8 : ℝ) * (10 : ℝ) ^ 11 * ((T : ℝ) / (n : ℝ)) * Real.logb 2 ((T : ℝ) + 2) =
          (8 : ℝ) * (10 : ℝ) ^ 11 * M := by dsimp only [M]; ring
      calc (A_max : ℝ)
          ≤ 20 * 256 * (2 * (L : ℝ) + 1) * (1 + 12 * K_max) + 1 := hceil
        _ ≤ (7.94112 : ℝ) * (10 : ℝ) ^ 11 * M + (10 : ℝ) ^ 6 * M :=
            add_le_add hprod1 h1_le_term
        _ = ((7.94112 : ℝ) * (10 : ℝ) ^ 11 + (10 : ℝ) ^ 6) * M := (add_mul _ _ _).symm
        _ ≤ ((8 : ℝ) * (10 : ℝ) ^ 11) * M := mul_le_mul_of_nonneg_right (by norm_num) hM_nn
        _ = (8 : ℝ) * (10 : ℝ) ^ 11 * ((T : ℝ) / (n : ℝ)) * Real.logb 2 ((T : ℝ) + 2) :=
            htarget.symm
    have hstep_bits_le : (2 * (Nat.clog 2 (p.depth + 1) : ℝ) + 4) ≤
        8 * Real.logb 2 ((T : ℝ) + 2) := by
      have h1 : Nat.clog 2 (p.depth + 1) ≤ Nat.clog 2 (T + 1) :=
        Nat.clog_mono_right 2 (Nat.succ_le_succ hpT)
      have h2 := clog_two_le_logb_add_one (m := T + 1) (by omega)
      have h3 : Real.logb 2 ((T + 1 : ℕ) : ℝ) ≤ Real.logb 2 ((T : ℝ) + 2) := by
        push_cast
        exact Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) (by linarith)
      have h1R : (Nat.clog 2 (p.depth + 1) : ℝ) ≤ (Nat.clog 2 (T + 1) : ℝ) := Nat.cast_le.mpr h1
      linarith only [h1R, h2, h3, hlogT2_ge1]
    have hdepth_le_C : π.depth ≤ C := by
      refine (compressPublicCoin_depth_le D_u j ε K_max L x₀ y₀ z₀ A_max).trans ?_
      rw [Nat.cast_le]
      have hreal : ((A_max * (2 * Nat.clog 2 (p.depth + 1) + 4) : ℕ) : ℝ) ≤ (C : ℝ) := by
        push_cast
        have hmul : (A_max : ℝ) * (2 * (Nat.clog 2 (p.depth + 1) : ℝ) + 4) ≤
            ((8 : ℝ) * (10 : ℝ) ^ 11 * ((T : ℝ) / (n : ℝ)) * Real.logb 2 ((T : ℝ) + 2)) *
              (8 * Real.logb 2 ((T : ℝ) + 2)) :=
          mul_le_mul hA_le hstep_bits_le (by positivity) (by positivity)
        have hmul' : ((8 : ℝ) * (10 : ℝ) ^ 11 * ((T : ℝ) / (n : ℝ)) *
            Real.logb 2 ((T : ℝ) + 2)) * (8 * Real.logb 2 ((T : ℝ) + 2)) =
            (64 : ℝ) * (10 : ℝ) ^ 11 *
              (((T : ℝ) / (n : ℝ)) * (Real.logb 2 ((T : ℝ) + 2)) ^ 2) := by ring
        rw [hmul'] at hmul
        have hbud' : ((T : ℝ) / (n : ℝ)) * (Real.logb 2 ((T : ℝ) + 2)) ^ 2 ≤
            (1 / (10 : ℝ) ^ 13) * (C : ℝ) := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hnR]
          have hbud_eq : (1 / (10 : ℝ) ^ 13) * (C : ℝ) * (n : ℝ) =
              (1 / (10 : ℝ) ^ 13) * (n : ℝ) * (C : ℝ) := by ring
          linarith only [hbudget, hbud_eq]
        have hstep2 : (64 : ℝ) * (10 : ℝ) ^ 11 *
            (((T : ℝ) / (n : ℝ)) * (Real.logb 2 ((T : ℝ) + 2)) ^ 2) ≤
            (64 : ℝ) * (10 : ℝ) ^ 11 * ((1 / (10 : ℝ) ^ 13) * (C : ℝ)) :=
          mul_le_mul_of_nonneg_left hbud' (by positivity)
        have hC0 : (0 : ℝ) ≤ (C : ℝ) := Nat.cast_nonneg C
        linarith only [hmul, hstep2, hC0]
      exact_mod_cast hreal
    -- Step 2: 5-step TV chain showing `pubCoinDistributionalSuccess π (pairProdDist μX μY) R ≥ 0.9
    -- > 2/3`!
    set μD : PMF (X × Y) := D_u.map fun ω => (ω.1 j, ω.2 j)
    -- (a) `dist μD (pairProdDist μX μY) ≤ 0.002`
    have hdist_inp : dist μD (pairProdDist μX μY) ≤ 0.002 := by
      have hpin := dist_le_sqrt_klBits hsupp_u
      have harg : Real.log 2 / 2 * klBits μD (pairProdDist μX μY) ≤ 0.002 ^ 2 := by
        have hkl : klBits μD (pairProdDist μX μY) ≤ 6 / (10 : ℝ) ^ 6 := by
          dsimp only [α] at hkl_inp; linarith only [hkl_inp]
        have h2 := mul_le_mul (by linarith only [hlog2_le] : Real.log 2 / 2 ≤ 1 / 2) hkl
          (klBits_nonneg hsupp_u) (by norm_num)
        linarith only [h2]
      calc dist μD (pairProdDist μX μY)
          ≤ Real.sqrt (Real.log 2 / 2 * klBits μD (pairProdDist μX μY)) := hpin
        _ ≤ Real.sqrt (0.002 ^ 2) := Real.sqrt_le_sqrt harg
        _ = 0.002 := Real.sqrt_sq (by norm_num)
    -- (b) `dist (D_u(X_j, Y_j, M)) (μD ⊗ simTranscript) ≤ 0.002`
    set P_real : PMF ((X × Y) × ProtocolLeaf p) :=
      D_u.map fun ω => ((ω.1 j, ω.2 j), ProtocolLeaf.runLeaf p ω.1 ω.2)
    set P_sim : PMF ((X × Y) × ProtocolLeaf p) :=
      μD.bind fun xy => (simTranscript p D_u j xy.1 xy.2).map (xy, ·)
    set P_clip : PMF ((X × Y) × ProtocolLeaf p) :=
      μD.bind fun xy => (simClip p D_u j ε xy.1 xy.2).map (xy, ·)
    set P_trunc : PMF ((X × Y) × ProtocolLeaf p) :=
      μD.bind fun xy => (simTrunc p D_u j ε K_max xy.1 xy.2 0 0).map (xy, ·)
    set P_att : PMF ((X × Y) × ProtocolNode p) :=
      μD.bind fun xy => (runAttempts D_u j ε K_max L x₀ y₀ xy.1 xy.2 A_max .root).map (xy, ·)
    have hdist_sim : dist P_real P_sim ≤ 0.002 := by
      have hsupp_rs : P_real.support ⊆ P_sim.support := by
        intro xyl hmem
        rw [PMF.mem_support_map_iff] at hmem
        obtain ⟨ω, hω, rfl⟩ := hmem
        rw [PMF.mem_support_bind_iff]
        refine ⟨(ω.1 j, ω.2 j), (PMF.mem_support_map_iff _ _ _).mpr ⟨ω, hω, rfl⟩, ?_⟩
        rw [PMF.mem_support_map_iff]
        refine ⟨ProtocolLeaf.runLeaf p ω.1 ω.2, ?_, rfl⟩
        have hrun_supp : ∀ (q : Protocol (Fin n → X) (Fin n → Y) (Fin n → Z))
            (D' : PMF ((Fin n → X) × (Fin n → Y))) (ω' : (Fin n → X) × (Fin n → Y)),
            ω' ∈ D'.support →
            ProtocolLeaf.runLeaf q ω'.1 ω'.2 ∈
              (simTranscript q D' j (ω'.1 j) (ω'.2 j)).support := by
          intro q; induction q with
          | output _ => intro _ _ _; simp
          | alice s p₀ p₁ ih₀ ih₁ =>
            intro D' ω' hω'
            simp only [ProtocolLeaf.runLeaf_alice, simTranscript_alice, PMF.mem_support_bind_iff]
            have hcond_x : ω' ∈ (condDist D' (fun ω => ω.1 j) (ω'.1 j)).support := by
              have hpx : (D'.map fun ω => ω.1 j) (ω'.1 j) ≠ 0 :=
                (PMF.mem_support_iff _ _).mp ((PMF.mem_support_map_iff _ _ _).mpr ⟨ω', hω', rfl⟩)
              rw [PMF.mem_support_iff, condDist_eq_conditionalSnd,
                PMF.conditionalSnd_map_prodMk_apply _ _ hpx]
              simp only [↓reduceIte]
              exact ne_of_gt (ENNReal.div_pos ((PMF.mem_support_iff _ _).mp hω')
                (PMF.apply_ne_top _ _))
            have hcond_b : ω' ∈ (condDist D' (fun ω => s ω.1) (s ω'.1)).support := by
              have hpb : (D'.map fun ω => s ω.1) (s ω'.1) ≠ 0 :=
                (PMF.mem_support_iff _ _).mp ((PMF.mem_support_map_iff _ _ _).mpr ⟨ω', hω', rfl⟩)
              rw [PMF.mem_support_iff, condDist_eq_conditionalSnd,
                PMF.conditionalSnd_map_prodMk_apply _ _ hpb]
              simp only [↓reduceIte]
              exact ne_of_gt (ENNReal.div_pos ((PMF.mem_support_iff _ _).mp hω')
                (PMF.apply_ne_top _ _))
            refine ⟨s ω'.1, (PMF.mem_support_map_iff _ _ _).mpr ⟨ω', hcond_x, rfl⟩, ?_⟩
            cases hs : s ω'.1
            · rw [hs] at hcond_b
              simp only [Bool.false_eq_true, ↓reduceIte, PMF.mem_support_map_iff]
              exact ⟨_, ih₀ _ _ hcond_b, rfl⟩
            · rw [hs] at hcond_b
              simp only [↓reduceIte, PMF.mem_support_map_iff]
              exact ⟨_, ih₁ _ _ hcond_b, rfl⟩
          | bob s p₀ p₁ ih₀ ih₁ =>
            intro D' ω' hω'
            simp only [ProtocolLeaf.runLeaf_bob, simTranscript_bob, PMF.mem_support_bind_iff]
            have hcond_y : ω' ∈ (condDist D' (fun ω => ω.2 j) (ω'.2 j)).support := by
              have hpy : (D'.map fun ω => ω.2 j) (ω'.2 j) ≠ 0 :=
                (PMF.mem_support_iff _ _).mp ((PMF.mem_support_map_iff _ _ _).mpr ⟨ω', hω', rfl⟩)
              rw [PMF.mem_support_iff, condDist_eq_conditionalSnd,
                PMF.conditionalSnd_map_prodMk_apply _ _ hpy]
              simp only [↓reduceIte]
              exact ne_of_gt (ENNReal.div_pos ((PMF.mem_support_iff _ _).mp hω')
                (PMF.apply_ne_top _ _))
            have hcond_b : ω' ∈ (condDist D' (fun ω => s ω.2) (s ω'.2)).support := by
              have hpb : (D'.map fun ω => s ω.2) (s ω'.2) ≠ 0 :=
                (PMF.mem_support_iff _ _).mp ((PMF.mem_support_map_iff _ _ _).mpr ⟨ω', hω', rfl⟩)
              rw [PMF.mem_support_iff, condDist_eq_conditionalSnd,
                PMF.conditionalSnd_map_prodMk_apply _ _ hpb]
              simp only [↓reduceIte]
              exact ne_of_gt (ENNReal.div_pos ((PMF.mem_support_iff _ _).mp hω')
                (PMF.apply_ne_top _ _))
            refine ⟨s ω'.2, (PMF.mem_support_map_iff _ _ _).mpr ⟨ω', hcond_y, rfl⟩, ?_⟩
            cases hs : s ω'.2
            · rw [hs] at hcond_b
              simp only [Bool.false_eq_true, ↓reduceIte, PMF.mem_support_map_iff]
              exact ⟨_, ih₀ _ _ hcond_b, rfl⟩
            · rw [hs] at hcond_b
              simp only [↓reduceIte, PMF.mem_support_map_iff]
              exact ⟨_, ih₁ _ _ hcond_b, rfl⟩
        exact hrun_supp p D_u ω hω
      have hkl_rs : klBits P_real P_sim = simKL p D_u j := by
        rw [klBits_chain_rule hsupp_rs]
        have hfst1 : P_real.map Prod.fst = μD := by rw [PMF.map_comp]; rfl
        have hfst2 : P_sim.map Prod.fst = μD := by
          simp only [P_sim, PMF.map_bind, PMF.map_comp, Function.comp_def]
          have hc : ∀ xy : X × Y, (simTranscript p D_u j xy.1 xy.2).map (fun _ => xy) =
              PMF.pure xy := fun xy => PMF.map_const _ xy
          simp_rw [hc]; exact PMF.bind_pure _
        rw [hfst1, hfst2, klBits_self, zero_add]
        rw [← expected_klBits_simTranscript_eq_simKL p D_u j]
        refine Finset.sum_congr rfl fun xy _ => ?_
        by_cases hxy : xy ∈ μD.support
        · rw [← condDist_map_eq_conditionalSnd D_u (fun ω => (ω.1 j, ω.2 j))
            (fun ω => ProtocolLeaf.runLeaf p ω.1 ω.2) hxy,
            PMF.conditionalSnd_bind_pair _ _ xy hxy]
        · have h0 : μD xy = 0 := (PMF.apply_eq_zero_iff _ _).mpr hxy
          rw [h0]; simp
      have hpin := dist_le_sqrt_klBits hsupp_rs
      rw [hkl_rs] at hpin
      have harg : Real.log 2 / 2 * simKL p D_u j ≤ 0.002 ^ 2 := by
        have hkl : simKL p D_u j ≤ 3 / (10 : ℝ) ^ 6 := by
          dsimp only [α] at hsim_kl; linarith only [hsim_kl]
        have hnn : 0 ≤ simKL p D_u j := by
          rw [← hkl_rs]; exact klBits_nonneg hsupp_rs
        have h2 := mul_le_mul (by linarith only [hlog2_le] : Real.log 2 / 2 ≤ 1 / 2) hkl hnn
          (by norm_num)
        linarith only [h2]
      calc dist P_real P_sim ≤ Real.sqrt (Real.log 2 / 2 * simKL p D_u j) := hpin
        _ ≤ Real.sqrt (0.002 ^ 2) := Real.sqrt_le_sqrt harg
        _ = 0.002 := Real.sqrt_sq (by norm_num)
    -- (c) `dist P_sim P_clip ≤ p.depth * ε ≤ 0.0001`
    have hdist_clip : dist P_sim P_clip ≤ 0.0001 := by
      have h1 := dist_bind_pair_le μD (fun xy : X × Y => simTranscript p D_u j xy.1 xy.2)
        (fun xy : X × Y => simClip p D_u j ε xy.1 xy.2)
      have h2 : ∑ xy : X × Y, (μD xy).toReal *
          dist (simTranscript p D_u j xy.1 xy.2) (simClip p D_u j ε xy.1 xy.2) ≤
          (p.depth : ℝ) * ε := by
        calc _ ≤ ∑ xy : X × Y, (μD xy).toReal * ((p.depth : ℝ) * ε) :=
              Finset.sum_le_sum fun xy _ => mul_le_mul_of_nonneg_left
                (by rw [dist_comm]; exact dist_simClip_simTranscript_le p D_u j hε0.le xy.1 xy.2)
                ENNReal.toReal_nonneg
          _ = (∑ xy : X × Y, (μD xy).toReal) * ((p.depth : ℝ) * ε) := (Finset.sum_mul _ _ _).symm
          _ = (p.depth : ℝ) * ε := by rw [PMF.sum_toReal, one_mul]
      have hpe : (p.depth : ℝ) * ε ≤ 0.0001 := by
        dsimp only [ε]
        rw [mul_one_div, div_le_iff₀ (by positivity)]
        have hT1 : (1 : ℝ) ≤ (T : ℝ) + 1 := by linarith
        have hsq : (T : ℝ) + 1 ≤ ((T : ℝ) + 1) ^ 2 := by nlinarith only [hT1]
        have hp1 : (p.depth : ℝ) ≤ (T : ℝ) + 1 := by linarith only [hp_le_T]
        linarith only [hp1, hsq, hT1]
      exact h1.trans (h2.trans hpe)
    -- (d) `dist P_clip P_trunc ≤ 0.01` via Markov on `pathKLClipA + pathKLClipB` under `P_real`!
    have hdist_trunc : dist P_clip P_trunc ≤ 0.01 :=
      dist_P_clip_P_trunc_le hn p hpT j D_u hmi hε0 rfl hε_le_quarter hε_lt_half rfl rfl hK_pos
        hdist_sim hdist_clip
    -- (e) `dist P_att (P_trunc.map (id × ofLeaf)) ≤ 0.05` via `dist_runAttempts_simTruncNode_le`!
    set P_truncNode : PMF ((X × Y) × ProtocolNode p) :=
      μD.bind fun xy => (ProtocolNode.simTruncNode D_u j ε K_max xy.1 xy.2 .root).map (xy, ·)
    have hP_truncNode_eq : P_truncNode = P_trunc.map (Prod.map id ProtocolNode.ofLeaf) := by
      simp only [P_truncNode, P_trunc, PMF.map_bind, PMF.map_comp]
      congr 1; funext xy
      rw [ProtocolNode.simTruncNode_root_eq_map_ofLeaf, PMF.map_comp]
      rfl
    have hdist_att : dist P_att P_truncNode ≤ 0.05 := by
      refine (dist_bind_pair_le μD
        (fun xy : X × Y => runAttempts D_u j ε K_max L x₀ y₀ xy.1 xy.2 A_max .root)
        (fun xy : X × Y => ProtocolNode.simTruncNode D_u j ε K_max xy.1 xy.2 .root)).trans ?_
      calc ∑ xy : X × Y, (μD xy).toReal *
              dist (runAttempts D_u j ε K_max L x₀ y₀ xy.1 xy.2 A_max .root)
                (ProtocolNode.simTruncNode D_u j ε K_max xy.1 xy.2 .root)
          ≤ ∑ xy : X × Y, (μD xy).toReal * 0.05 := by
            refine Finset.sum_le_sum fun xy _ => mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
            have h1 := dist_runAttempts_simTruncNode_le (p := p) D_u j hε_lt_half K_max hL x₀ y₀
              xy.1 xy.2 hA_pos .root
            have heb : expectedBlocks (p := p) D_u j ε K_max L xy.1 xy.2 .root ≤
                1 + 12 * K_max := by
              have he := expectedBlocks_le (p := p) D_u j hε_lt_half K_max L xy.1 xy.2 .root
              have hr := ProtocolNode.remKL_root_le D_u j ε hK_pos.le xy.1 xy.2 (p := p)
              split_ifs at he <;> linarith only [he, hr]
            have hA_ge : 20 * 256 * (2 * (L : ℝ) + 1) * (1 + 12 * K_max) ≤ (A_max : ℝ) :=
              Nat.le_ceil _
            have hA_ge' : 20 * (256 * (2 * (L : ℝ) + 1) * (1 + 12 * K_max)) ≤ (A_max : ℝ) := by
              have hr : 20 * 256 * (2 * (L : ℝ) + 1) * (1 + 12 * K_max) =
                  20 * (256 * (2 * (L : ℝ) + 1) * (1 + 12 * K_max)) := by ring
              linarith only [hA_ge, hr]
            have h2 : (256 * (2 * (L : ℝ) + 1) *
                expectedBlocks (p := p) D_u j ε K_max L xy.1 xy.2 .root) /
                (A_max : ℝ) ≤ 0.05 := by
              rw [div_le_iff₀ (Nat.cast_pos.mpr hA_pos)]
              have hpos_L : 0 ≤ 256 * (2 * (L : ℝ) + 1) := by positivity
              have hmul := mul_le_mul_of_nonneg_left heb hpos_L
              linarith only [hmul, hA_ge']
            exact h1.trans h2
        _ = (∑ xy : X × Y, (μD xy).toReal) * 0.05 := (Finset.sum_mul _ _ _).symm
        _ = 0.05 := by rw [PMF.sum_toReal, one_mul]
    -- Compare distributions on the finite space `(X × Y) × ProtocolNode p` (no `[Fintype Z]`):
    set P_realNode : PMF ((X × Y) × ProtocolNode p) :=
      P_real.map (Prod.map id ProtocolNode.ofLeaf)
    set P_finalNode : PMF ((X × Y) × ProtocolNode p) :=
      (pairProdDist μX μY).bind fun xy =>
        (runAttempts D_u j ε K_max L x₀ y₀ xy.1 xy.2 A_max .root).map (xy, ·)
    have hdist_r_t : dist P_realNode P_truncNode ≤ 0.0121 := by
      rw [hP_truncNode_eq]
      refine (PMF.dist_map_le P_real P_trunc _).trans ?_
      have h1 := dist_triangle P_real P_sim P_trunc
      have h2 := dist_triangle P_sim P_clip P_trunc
      linarith only [h1, h2, hdist_sim, hdist_clip, hdist_trunc]
    have hdist_t_a : dist P_truncNode P_att ≤ 0.05 := by
      rw [dist_comm]; exact hdist_att
    have hdist_a_f : dist P_att P_finalNode ≤ 0.002 := by
      have htri := dist_bind_triangle μD (pairProdDist μX μY)
        (fun xy => (runAttempts (p := p) D_u j ε K_max L x₀ y₀ xy.1 xy.2 A_max .root).map (xy, ·))
        (fun xy => (runAttempts (p := p) D_u j ε K_max L x₀ y₀ xy.1 xy.2 A_max .root).map (xy, ·))
      simp only [dist_self, mul_zero, Finset.sum_const_zero, add_zero] at htri
      exact htri.trans hdist_inp
    have hdist_total : dist P_realNode P_finalNode ≤ 0.0641 := by
      have h1 := dist_triangle P_realNode P_truncNode P_finalNode
      have h2 := dist_triangle P_truncNode P_att P_finalNode
      linarith only [h1, h2, hdist_r_t, hdist_t_a, hdist_a_f]
    set E_win : Set ((X × Y) × ProtocolNode p) := {qn | R qn.1.1 qn.1.2 (qn.2.leafVal z₀ j)}
    have hwin_realNode : (P_realNode.toOuterMeasure E_win).toReal = 1 :=
      toOuterMeasure_eq_one_of_support_subset P_realNode fun qn hqn => by
        rw [PMF.mem_support_map_iff] at hqn
        obtain ⟨ql, hql, rfl⟩ := hqn
        rw [PMF.mem_support_map_iff] at hql
        obtain ⟨ω, hω, rfl⟩ := hql
        change R (ω.1 j) (ω.2 j)
          ((ProtocolNode.ofLeaf (ProtocolLeaf.runLeaf p ω.1 ω.2)).leafVal z₀ j)
        rw [ProtocolNode.leafVal_ofLeaf]
        exact hwin ω hω
    have hsucc_eq : pubCoinDistributionalSuccess π (pairProdDist μX μY) R =
        (P_finalNode.toOuterMeasure E_win).toReal := by
      rw [pubCoinDistributionalSuccess_eq]
      congr 1
      have hdist_eq : (π.bind fun q => (pairProdDist μX μY).map fun xy => (xy, q.run xy.1 xy.2)) =
          P_finalNode.map fun qn => (qn.1, qn.2.leafVal z₀ j) := by
        have := Fintype.ofFinite (Fin A_max → AttemptSeed p L)
        ext ⟨xy, z⟩
        simp only [π, compressPublicCoin, P_finalNode, PMF.bind_map, PMF.map_bind, PMF.map_comp,
          Function.comp_def]
        rw [PMF.bind_apply, PMF.bind_apply, tsum_fintype, tsum_fintype]
        simp_rw [PMF.map_apply, tsum_fintype, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun xy' _ => ?_
        by_cases hxy' : xy = xy'
        · subst hxy'
          have hlaw := congrArg (fun (Q : PMF Z) => Q z)
            (compressPublicCoin_run_law (p := p) D_u j ε K_max L x₀ y₀ z₀ xy.1 xy.2 A_max .root)
          rw [PMF.map_apply, PMF.map_apply, tsum_fintype, tsum_fintype] at hlaw
          simp only [Prod.mk.injEq, true_and]
          have hL : ∀ seeds : Fin A_max → AttemptSeed p L,
              (PMF.pi fun _ : Fin A_max => attemptSeedPMF D_u j ε K_max L x₀ y₀) seeds *
                (if z = (compressDet D_u j ε K_max L x₀ y₀ z₀ A_max seeds .root).run xy.1 xy.2
                  then pairProdDist μX μY xy else 0) =
              pairProdDist μX μY xy *
                (if z = (compressDet D_u j ε K_max L x₀ y₀ z₀ A_max seeds .root).run xy.1 xy.2
                  then (PMF.pi fun _ : Fin A_max =>
                    attemptSeedPMF D_u j ε K_max L x₀ y₀) seeds else 0) := fun seeds => by
            split_ifs <;> ring
          simp_rw [hL, ← Finset.mul_sum]
          congr 1
        · have h0L : ∀ seeds : Fin A_max → AttemptSeed p L,
              (xy, z) ≠ (xy', (compressDet D_u j ε K_max L x₀ y₀ z₀ A_max seeds
                .root).run xy'.1 xy'.2) := fun _ h => hxy' (congrArg Prod.fst h)
          have h0R : ∀ w : ProtocolNode p, (xy, z) ≠ (xy', w.leafVal z₀ j) :=
            fun _ h => hxy' (congrArg Prod.fst h)
          simp [h0L, h0R]
      rw [hdist_eq, PMF.toOuterMeasure_map_apply]; rfl
    have habs := abs_toOuterMeasure_sub_le_dist P_realNode P_finalNode E_win
    have hpub_ge : 0.9 ≤ pubCoinDistributionalSuccess π (pairProdDist μX μY) R := by
      rw [hsucc_eq]; linarith only [(abs_le.mp habs).2, hwin_realNode, hdist_total]
    have hmax_ge : pubCoinDistributionalSuccess π (pairProdDist μX μY) R ≤
        maxSuccessProb R (pairProdDist μX μY) C :=
      pubCoinDistributionalSuccess_le_maxSuccessProb hdepth_le_C
    linarith only [hsingle, hpub_ge, hmax_ge]

end Papers.arxiv_2411_03296

