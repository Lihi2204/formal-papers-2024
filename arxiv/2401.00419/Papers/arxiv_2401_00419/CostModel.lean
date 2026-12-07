module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Bergé, Mari Chaikovskaia,
   Jean-Philippe Gayon, Alain Quilliot, "Approximation algorithms for Job Scheduling with
   reconfigurable resources", arXiv:2401.00419, https://arxiv.org/abs/2401.00419. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Papers.arxiv_2401_00419.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Step-Counted Cost Model and Bottom-Up Dynamic Programming Engine

This module provides the unit-cost operation-counting primitives in `Cslib.Algorithms.Lean.TimeM ℕ`
and the executable bottom-up `Array`-backed dynamic-programming routines (`dpFillJLoopM`,
`dpFillFastM`, `dpScanMinWM`, `dpRecoverJLoopM`, `dpRecoverFastM`) used by `BoundedDP`,
`UnlimitedPacking`, and `Main`.

Every primitive arithmetic operation, comparison, array allocation, array read/write, and loop
iteration explicitly charges `TimeM.tick`, so `(prog).time` records the actual operation count of
running `prog` and `(prog).ret` is the computed result.
-/

public section

namespace Papers.arxiv_2401_00419

open Cslib.Algorithms.Lean Finset

/-! ### Unit-cost `TimeM ℕ` arithmetic, array, and loop primitives -/

/-- Unit-cost natural-number addition. -/
@[expose] def addM (a b : ℕ) : TimeM ℕ ℕ := ⟨a + b, 1⟩

/-- Unit-cost natural-number subtraction. -/
@[expose] def subM (a b : ℕ) : TimeM ℕ ℕ := ⟨a - b, 1⟩

/-- Unit-cost natural-number multiplication. -/
@[expose] def mulM (a b : ℕ) : TimeM ℕ ℕ := ⟨a * b, 1⟩

/-- Unit-cost natural-number division. -/
@[expose] def divM (a b : ℕ) : TimeM ℕ ℕ := ⟨a / b, 1⟩

/-- Unit-cost natural-number `≤` comparison. -/
@[expose] def leM (a b : ℕ) : TimeM ℕ Bool := ⟨decide (a ≤ b), 1⟩

/-- Unit-cost natural-number `<` comparison. -/
@[expose] def ltM (a b : ℕ) : TimeM ℕ Bool := ⟨decide (a < b), 1⟩

/-- Allocate an array of length `n` filled with `v` (charges `n + 1` operations). -/
@[expose] def mkArrayM {α : Type*} (n : ℕ) (v : α) : TimeM ℕ (Array α) :=
  ⟨Array.replicate n v, n + 1⟩

/-- Unit-cost array lookup returning `default` when out of bounds. -/
@[expose] def arrGetM {α : Type*} [Inhabited α] (a : Array α) (i : ℕ) : TimeM ℕ α :=
  ⟨if _ : i < a.size then a[i] else default, 1⟩

/-- Unit-cost functional array update (`setIfInBounds`). -/
@[expose] def arrSetM {α : Type*} (a : Array α) (i : ℕ) (v : α) : TimeM ℕ (Array α) :=
  ⟨a.setIfInBounds i v, 1⟩

/-- Step-counted ascending loop over `i = 0, 1, ..., n - 1`. -/
@[expose] def forNatM {σ : Type*} (n : ℕ) (init : σ)
    (f : ℕ → σ → TimeM ℕ σ) : TimeM ℕ σ :=
  match n with
  | 0 => ⟨init, 1⟩
  | m + 1 => do
    let s ← forNatM m init f
    let s' ← f m s
    TimeM.tick 1
    pure s'

/-- Simultaneous invariant and variable-cost step bound for `forNatM`. -/
theorem forNatM_spec {σ : Type*} (n : ℕ) (init : σ) (f : ℕ → σ → TimeM ℕ σ)
    (Inv : ℕ → σ → Prop) (B : ℕ → ℕ)
    (h0 : Inv 0 init)
    (hstep : ∀ i < n, ∀ s, Inv i s → Inv (i + 1) (f i s).ret ∧ (f i s).time ≤ B i) :
    Inv n (forNatM n init f).ret ∧
      (forNatM n init f).time ≤ 1 + ∑ i ∈ Finset.range n, (B i + 1) := by
  induction n with
  | zero =>
    simpa [forNatM] using h0
  | succ m ih =>
    obtain ⟨hInvM, hTimeM⟩ := ih fun i hi s hs ↦ hstep i (Nat.lt_succ_of_lt hi) s hs
    obtain ⟨hInvSucc, hTimeSucc⟩ := hstep m (Nat.lt_succ_self m) _ hInvM
    refine ⟨?_, ?_⟩
    · simpa [forNatM] using hInvSucc
    · simp only [forNatM, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero,
        Finset.sum_range_succ]
      omega

/-- Constant-per-iteration specialization of `forNatM_spec`. -/
theorem forNatM_spec_const {σ : Type*} (n : ℕ) (init : σ) (f : ℕ → σ → TimeM ℕ σ)
    (Inv : ℕ → σ → Prop) (B : ℕ)
    (h0 : Inv 0 init)
    (hstep : ∀ i < n, ∀ s, Inv i s → Inv (i + 1) (f i s).ret ∧ (f i s).time ≤ B) :
    Inv n (forNatM n init f).ret ∧
      (forNatM n init f).time ≤ 1 + n * (B + 1) := by
  have h := forNatM_spec n init f Inv (fun _ ↦ B) h0 hstep
  simpa [Finset.sum_const, Finset.card_range, Nat.nsmul_eq_mul] using h

/-- Time-only specialization of `forNatM_spec_const`. -/
theorem forNatM_time_le_const {σ : Type*} (n : ℕ) (init : σ) (f : ℕ → σ → TimeM ℕ σ) (B : ℕ)
    (hstep : ∀ i < n, ∀ s, (f i s).time ≤ B) :
    (forNatM n init f).time ≤ 1 + n * (B + 1) :=
  (forNatM_spec_const n init f (fun _ _ ↦ True) B trivial fun i hi s _ ↦
    ⟨trivial, hstep i hi s⟩).2

/-- Step-counted list fold from left to right. -/
@[expose] def foldlTimeM {α σ : Type*} (l : List α) (init : σ)
    (f : σ → α → TimeM ℕ σ) : TimeM ℕ σ :=
  match l with
  | [] => ⟨init, 1⟩
  | a :: as => do
    let s ← f init a
    TimeM.tick 1
    foldlTimeM as s f

/-- Simultaneous invariant and cost bound for `foldlTimeM`. -/
theorem foldlTimeM_spec {α σ : Type*} (l : List α) (init : σ)
    (f : σ → α → TimeM ℕ σ) (Inv : List α → σ → Prop) (B : ℕ → ℕ)
    (h0 : Inv [] init)
    (hstep : ∀ pref a s, Inv pref s →
      Inv (pref ++ [a]) (f s a).ret ∧ (f s a).time ≤ B pref.length) :
    Inv l (foldlTimeM l init f).ret ∧
      (foldlTimeM l init f).time ≤
        1 + ∑ i ∈ Finset.range l.length, (B i + 1) := by
  have aux : ∀ (rest pref : List α) (s : σ), Inv pref s →
      Inv (pref ++ rest) (foldlTimeM rest s f).ret ∧
        (foldlTimeM rest s f).time ≤
          1 + ∑ i ∈ Finset.range rest.length, (B (pref.length + i) + 1) := by
    intro rest
    induction rest with
    | nil =>
      intro pref s hs
      simpa [foldlTimeM] using hs
    | cons a as ih =>
      intro pref s hs
      obtain ⟨hs', ht'⟩ := hstep pref a s hs
      obtain ⟨hInv, hTime⟩ := ih (pref ++ [a]) (f s a).ret hs'
      refine ⟨?_, ?_⟩
      · simpa [foldlTimeM, List.append_assoc] using hInv
      · have hsum : ∑ i ∈ Finset.range (as.length + 1), (B (pref.length + i) + 1) =
            (B pref.length + 1) +
              ∑ i ∈ Finset.range as.length, (B ((pref ++ [a]).length + i) + 1) := by
          rw [Finset.sum_range_succ']
          simp only [List.length_append, List.length_singleton, add_zero]
          rw [add_comm _ (B pref.length + 1)]
          refine congrArg ((B pref.length + 1) + ·) ?_
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          congr 2
          omega
        simp only [foldlTimeM, TimeM.time_bind, TimeM.time_tick, List.length_cons]
        rw [hsum]
        have h1 : (foldlTimeM as (f s a).ret f).time ≤
            1 + ∑ i ∈ Finset.range as.length, (B ((pref ++ [a]).length + i) + 1) := hTime
        omega
  simpa using aux l [] init h0

/-- Fuel-bounded step-counted `while` loop (`none` terminates early). -/
@[expose] def whileFuelM {σ : Type*} (fuel : ℕ) (init : σ)
    (step : σ → TimeM ℕ (Option σ)) : TimeM ℕ σ :=
  match fuel with
  | 0 => ⟨init, 1⟩
  | f + 1 => do
    TimeM.tick 1
    let next ← step init
    match next with
    | none => pure init
    | some s' => whileFuelM f s' step

/-- Invariant, early-termination correctness, and measure-bounded cost for `whileFuelM`. -/
theorem whileFuelM_spec {σ : Type*} (fuel : ℕ) (init : σ)
    (step : σ → TimeM ℕ (Option σ))
    (Inv : σ → Prop) (Done : σ → Prop) (μ : σ → ℕ) (B : ℕ)
    (h0 : Inv init) (hfuel : μ init < fuel)
    (hstep : ∀ s, Inv s →
      (step s).time ≤ B ∧
      match (step s).ret with
      | none => Done s
      | some s' => Inv s' ∧ μ s' < μ s) :
    ∃ sFin, (whileFuelM fuel init step).ret = sFin ∧
      Inv sFin ∧ Done sFin ∧
      (whileFuelM fuel init step).time ≤ (μ init + 1) * (B + 1) := by
  induction fuel generalizing init with
  | zero => omega
  | succ f ih =>
    obtain ⟨ht, hnext⟩ := hstep init h0
    cases hret : (step init).ret with
    | none =>
      rw [hret] at hnext
      refine ⟨init, ?_, h0, hnext, ?_⟩
      · simp [whileFuelM, hret]
      · simp only [whileFuelM, TimeM.time_bind, TimeM.time_tick, hret, TimeM.time_pure]
        have hpos : 1 ≤ μ init + 1 := Nat.succ_pos _
        nlinarith
    | some s' =>
      rw [hret] at hnext
      obtain ⟨hs', hμ⟩ := hnext
      have hf' : μ s' < f := by omega
      obtain ⟨sFin, hFinRet, hFinInv, hFinDone, hFinTime⟩ := ih s' hs' hf'
      refine ⟨sFin, ?_, hFinInv, hFinDone, ?_⟩
      · simpa [whileFuelM, hret] using hFinRet
      · simp only [whileFuelM, TimeM.time_bind, TimeM.time_tick, hret]
        have hmul : (μ s' + 1) * (B + 1) ≤ μ init * (B + 1) :=
          Nat.mul_le_mul_right (B + 1) hμ
        nlinarith

/-- Time-only specialization of `whileFuelM_spec`. -/
theorem whileFuelM_time_le {σ : Type*} (fuel : ℕ) (init : σ)
    (step : σ → TimeM ℕ (Option σ)) (Inv : σ → Prop) (μ : σ → ℕ) (B : ℕ)
    (h0 : Inv init) (hfuel : μ init < fuel)
    (hstep : ∀ s, Inv s →
      (step s).time ≤ B ∧
      match (step s).ret with
      | none => True
      | some s' => Inv s' ∧ μ s' < μ s) :
    (whileFuelM fuel init step).time ≤ (μ init + 1) * (B + 1) := by
  obtain ⟨_, _, _, _, h⟩ :=
    whileFuelM_spec fuel init step Inv (fun _ ↦ True) μ B h0 hfuel hstep
  exact h

/-! ### DP option arithmetic and flat 4D array indexing -/

/-- Maximum of two values in `ℕ ∪ {-∞}` (represented as `Option ℕ`, where `none` is `-∞`). -/
@[expose] def maxOpt (a b : Option ℕ) : Option ℕ :=
  match a, b with
  | none, y => y
  | x, none => x
  | some u, some v => some (max u v)

/-- Predicate `Option ℕ` is `some v` with `v ≥ d` (corresponding to `Table ≥ d`, where
`-∞ < d`). -/
@[expose] def optGe (x : Option ℕ) (d : ℕ) : Bool :=
  match x with
  | none => false
  | some v => decide (d ≤ v)

/-- Unit-cost `maxOpt` in `TimeM ℕ`. -/
@[expose] def maxOptM (a b : Option ℕ) : TimeM ℕ (Option ℕ) :=
  ⟨maxOpt a b, 2⟩

/-- Unit-cost `optGe` in `TimeM ℕ`. -/
@[expose] def optGeM (x : Option ℕ) (d : ℕ) : TimeM ℕ Bool :=
  ⟨optGe x d, 1⟩

/-- Step-counted `scaleWeight` (`eq:scale`, 5 arithmetic/comparison operations). -/
@[expose] def scaleWeightM (lam q : ℕ) : TimeM ℕ ℕ :=
  ⟨scaleWeight lam q, 5⟩

/-- Row-major flat index for 4D DP tables `(k, p, W, twoTau)` with dimensions
`K × (pMax + 1) × (Wmax + 1) × (twoT + 1)`. -/
@[expose] def dpIdx (pMax Wmax twoT k p W twoTau : ℕ) : ℕ :=
  ((k * (pMax + 1) + p) * (Wmax + 1) + W) * (twoT + 1) + twoTau

/-- Step-counted `dpIdx` computation (6 arithmetic operations). -/
@[expose] def dpIdxM (pMax Wmax twoT k p W twoTau : ℕ) : TimeM ℕ ℕ := do
  let a ← mulM k (pMax + 1)
  let b ← addM a p
  let c ← mulM b (Wmax + 1)
  let d ← addM c W
  let e ← mulM d (twoT + 1)
  addM e twoTau

theorem dpIdxM_ret (pMax Wmax twoT k p W twoTau : ℕ) :
    (dpIdxM pMax Wmax twoT k p W twoTau).ret = dpIdx pMax Wmax twoT k p W twoTau :=
  rfl

theorem dpIdxM_time (pMax Wmax twoT k p W twoTau : ℕ) :
    (dpIdxM pMax Wmax twoT k p W twoTau).time = 6 :=
  rfl

/-- `dpIdx` lies strictly within the total table size `K * (pMax + 1) * (Wmax + 1) * (twoT + 1)`. -/
theorem dpIdx_lt {K pMax Wmax twoT k p W twoTau : ℕ}
    (hk : k < K) (hp : p < pMax + 1) (hW : W < Wmax + 1) (ht : twoTau < twoT + 1) :
    dpIdx pMax Wmax twoT k p W twoTau < K * (pMax + 1) * (Wmax + 1) * (twoT + 1) := by
  have h1 : k * (pMax + 1) + p < K * (pMax + 1) := by nlinarith
  have h2 : (k * (pMax + 1) + p) * (Wmax + 1) + W < K * (pMax + 1) * (Wmax + 1) := by
    nlinarith
  dsimp [dpIdx]
  nlinarith

/-- `dpIdx` is injective on valid 4D coordinates. -/
theorem dpIdx_inj {pMax Wmax twoT k₁ p₁ W₁ t₁ k₂ p₂ W₂ t₂ : ℕ}
    (hp₁ : p₁ < pMax + 1) (hW₁ : W₁ < Wmax + 1) (ht₁ : t₁ < twoT + 1)
    (hp₂ : p₂ < pMax + 1) (hW₂ : W₂ < Wmax + 1) (ht₂ : t₂ < twoT + 1)
    (h : dpIdx pMax Wmax twoT k₁ p₁ W₁ t₁ = dpIdx pMax Wmax twoT k₂ p₂ W₂ t₂) :
    k₁ = k₂ ∧ p₁ = p₂ ∧ W₁ = W₂ ∧ t₁ = t₂ := by
  dsimp [dpIdx] at h
  have ht : t₁ = t₂ := by
    have hmod := congrArg (· % (twoT + 1)) h
    simpa [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt ht₁, Nat.mod_eq_of_lt ht₂] using hmod
  subst ht
  have hdiv1 : ((k₁ * (pMax + 1) + p₁) * (Wmax + 1) + W₁) =
      ((k₂ * (pMax + 1) + p₂) * (Wmax + 1) + W₂) := by
    have hpos : 0 < twoT + 1 := Nat.succ_pos _
    nlinarith
  have hW : W₁ = W₂ := by
    have hmod := congrArg (· % (Wmax + 1)) hdiv1
    simpa [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hW₁, Nat.mod_eq_of_lt hW₂] using hmod
  subst hW
  have hdiv2 : k₁ * (pMax + 1) + p₁ = k₂ * (pMax + 1) + p₂ := by
    have hpos : 0 < Wmax + 1 := Nat.succ_pos _
    nlinarith
  have hp : p₁ = p₂ := by
    have hmod := congrArg (· % (pMax + 1)) hdiv2
    simpa [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hp₁, Nat.mod_eq_of_lt hp₂] using hmod
  subst hp
  have hk : k₁ = k₂ := by
    have hpos : 0 < pMax + 1 := Nat.succ_pos _
    nlinarith
  exact ⟨hk, rfl, rfl, rfl⟩

/-! ### Bottom-up DP table fillers and recovery routines in `TimeM ℕ` -/

/-- Total cell count of the 4D DP tables. -/
@[expose] def dpTableSize (K pMax Wmax twoT : ℕ) : ℕ :=
  K * (pMax + 1) * (Wmax + 1) * (twoT + 1)

/-- Fill the `p = 0` slice of `tableArr` for job index `k` across all `0 ≤ W ≤ Wmax` and
`0 ≤ twoTau ≤ twoT`. -/
@[expose] def dpFillBasePM {K : ℕ} (demand : Fin K → ℕ) (pMax Wmax twoT k : ℕ)
    (tableArr : Array (Option ℕ)) : TimeM ℕ (Array (Option ℕ)) :=
  forNatM (Wmax + 1) tableArr fun W arrW ↦
    forNatM (twoT + 1) arrW fun twoTau arrT ↦ do
      let val ←
        match k with
        | 0 => pure (some 0)
        | k' + 1 =>
          if hk' : k' < K then do
            let prevIdx ← dpIdxM pMax Wmax twoT k' pMax W twoTau
            let prev ← arrGetM arrT prevIdx
            let ok ← optGeM prev (demand ⟨k', hk'⟩)
            pure (if ok then some 0 else none)
          else
            pure none
      let dstIdx ← dpIdxM pMax Wmax twoT k 0 W twoTau
      arrSetM arrT dstIdx val

theorem dpFillBasePM_time_le {K : ℕ} (demand : Fin K → ℕ) (pMax Wmax twoT k : ℕ)
    (tableArr : Array (Option ℕ)) :
    (dpFillBasePM demand pMax Wmax twoT k tableArr).time ≤
      1 + (Wmax + 1) * (1 + (twoT + 1) * 16 + 1) := by
  dsimp [dpFillBasePM]
  refine (forNatM_spec_const (Wmax + 1) tableArr _ (fun _ _ ↦ True)
    (1 + (twoT + 1) * 16) trivial fun W _ _ _ ↦ ?_).2
  refine ⟨trivial, ?_⟩
  refine (forNatM_spec_const (twoT + 1) _ _ (fun _ _ ↦ True) 15 trivial fun twoTau _ _ _ ↦ ?_).2
  refine ⟨trivial, ?_⟩
  cases k with
  | zero =>
    simp [dpIdxM_time, arrSetM]
  | succ k' =>
    by_cases hk' : k' < K <;>
      simp [hk', dpIdxM_time, arrGetM, optGeM, arrSetM]

/-- Single `j`-iteration of `dpFillJLoopCellM`. -/
@[expose] def dpFillJLoopInnerM {P K : ℕ} (cap : Fin P → Fin K → ℕ)
    (pMax Wmax twoT : ℕ) (hpMax : pMax ≤ P) (k p' w p W twoTau : ℕ)
    (tT : Array (Option ℕ)) (j : ℕ) (acc : Option ℕ × Option ℕ) :
    TimeM ℕ (Option ℕ × Option ℕ) := do
  let jw ← mulM j w
  let okScale ← leM jw twoTau
  if okScale then do
    let jp ← mulM j p
    let Wprev ← subM W jp
    let tauPrev ← subM twoTau jw
    let prevIdx ← dpIdxM pMax Wmax twoT k p' Wprev tauPrev
    let prevVal ← arrGetM tT prevIdx
    if hk : k < K then
      if hp' : p' < pMax then
        let q : Fin P := ⟨p', lt_of_lt_of_le hp' hpMax⟩
        let c ← mulM j (cap q ⟨k, hk⟩)
        let cand := prevVal.map (· + c)
        let nextVal ← maxOptM acc.1 cand
        let nextJ :=
          match acc.1, cand with
          | _, none => acc.2
          | none, some _ => some j
          | some u, some v => if u < v then some j else acc.2
        TimeM.tick 2
        pure (nextVal, nextJ)
      else
        pure acc
    else
      pure acc
  else
    pure acc

/-- Single cell update `(k, p'+1, W, twoTau)` for `dpFillJLoopM`. -/
@[expose] def dpFillJLoopCellM {P K : ℕ} (cap : Fin P → Fin K → ℕ)
    (pMax Wmax twoT : ℕ) (hpMax : pMax ≤ P) (k p' w p W twoTau : ℕ)
    (st : Array (Option ℕ) × Array (Option ℕ)) :
    TimeM ℕ (Array (Option ℕ) × Array (Option ℕ)) := do
  let qMax ← divM W p
  let jLim ← addM qMax 1
  let best ← forNatM jLim ((none : Option ℕ), (none : Option ℕ))
    (dpFillJLoopInnerM cap pMax Wmax twoT hpMax k p' w p W twoTau st.1)
  let dstIdx ← dpIdxM pMax Wmax twoT k p W twoTau
  let tT' ← arrSetM st.1 dstIdx best.1
  let pT' ← arrSetM st.2 dstIdx best.2
  pure (tT', pT')

/-- Row loop over `0 ≤ twoTau ≤ twoT` for `dpFillJLoopM`. -/
@[expose] def dpFillJLoopWStepM {P K : ℕ} (cap : Fin P → Fin K → ℕ)
    (pMax Wmax twoT : ℕ) (hpMax : pMax ≤ P) (k p' w p W : ℕ)
    (st : Array (Option ℕ) × Array (Option ℕ)) :
    TimeM ℕ (Array (Option ℕ) × Array (Option ℕ)) :=
  forNatM (twoT + 1) st fun twoTau stT ↦
    dpFillJLoopCellM cap pMax Wmax twoT hpMax k p' w p W twoTau stT

/-- Layer loop over `0 ≤ W ≤ Wmax` for `dpFillJLoopM`. -/
@[expose] def dpFillJLoopPStepM {P K : ℕ} (cap : Fin P → Fin K → ℕ)
    (lam pMax Wmax twoT : ℕ) (hpMax : pMax ≤ P) (k p' : ℕ)
    (st : Array (Option ℕ) × Array (Option ℕ)) :
    TimeM ℕ (Array (Option ℕ) × Array (Option ℕ)) := do
  let w ← scaleWeightM lam (p' + 1)
  let p ← addM p' 1
  forNatM (Wmax + 1) st fun W stW ↦
    dpFillJLoopWStepM cap pMax Wmax twoT hpMax k p' w p W stW

/-- Job-`k` loop body for `dpFillJLoopM`. -/
@[expose] def dpFillJLoopKStepM {P K : ℕ} (cap : Fin P → Fin K → ℕ)
    (demand : Fin K → ℕ) (lam pMax Wmax twoT : ℕ) (hpMax : pMax ≤ P) (k : ℕ)
    (st : Array (Option ℕ) × Array (Option ℕ)) :
    TimeM ℕ (Array (Option ℕ) × Array (Option ℕ)) := do
  let tBase ← dpFillBasePM demand pMax Wmax twoT k st.1
  forNatM pMax (tBase, st.2) fun p' stP ↦
    dpFillJLoopPStepM cap lam pMax Wmax twoT hpMax k p' stP

/-- Bottom-up `j`-loop DP fill (`eq:table_rec`, `eq:pack`, `algo:progdyn`), returning
`(tableArr, packArr)`. -/
@[expose] def dpFillJLoopM {P K : ℕ} (cap : Fin P → Fin K → ℕ)
    (demand : Fin K → ℕ) (lam pMax Wmax twoT : ℕ) (hpMax : pMax ≤ P) :
    TimeM ℕ (Array (Option ℕ) × Array (Option ℕ)) := do
  let sz := dpTableSize K pMax Wmax twoT
  let table0 ← mkArrayM sz (none : Option ℕ)
  let pack0 ← mkArrayM sz (none : Option ℕ)
  forNatM K (table0, pack0) fun k stK ↦
    dpFillJLoopKStepM cap demand lam pMax Wmax twoT hpMax k stK

/-- Step count bound for `dpFillJLoopM`. -/
theorem dpFillJLoopM_time_le {P K : ℕ} (hK : 0 < K) (cap : Fin P → Fin K → ℕ)
    (demand : Fin K → ℕ) (lam pMax Wmax twoT : ℕ) (hpMax : pMax ≤ P) :
    (dpFillJLoopM cap demand lam pMax Wmax twoT hpMax).time ≤
      30 * (K * (pMax + 1) * (Wmax + 1) * (twoT + 1)) +
        30 * (K * pMax * (Wmax + 1) * (twoT + 1) * (Wmax + 1)) := by
  dsimp only [dpFillJLoopM]
  simp only [TimeM.time_bind]
  have hmk1 : (mkArrayM (dpTableSize K pMax Wmax twoT) (none : Option ℕ)).time =
      dpTableSize K pMax Wmax twoT + 1 := rfl
  let B_j : ℕ := 19
  let B_tau : ℕ := 12 + 20 * (Wmax + 1)
  let B_W : ℕ := 1 + (twoT + 1) * (B_tau + 1)
  let B_p : ℕ := 5 + (1 + (1 + (Wmax + 1) * (B_W + 1)))
  let B_k : ℕ := (1 + (Wmax + 1) * (1 + (twoT + 1) * 16 + 1)) + (1 + pMax * (B_p + 1))
  refine Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_left
    (forNatM_time_le_const K _ _ B_k fun k _ st ↦ ?_) _) _) ?_
  · dsimp only [dpFillJLoopKStepM]
    simp only [TimeM.time_bind]
    have hBase := dpFillBasePM_time_le demand pMax Wmax twoT k st.1
    refine Nat.add_le_add hBase ?_
    refine forNatM_time_le_const pMax _ _ B_p fun p' _ stP ↦ ?_
    dsimp only [dpFillJLoopPStepM]
    simp only [TimeM.time_bind, scaleWeightM, addM]
    refine Nat.add_le_add_left (Nat.add_le_add_left ?_ 1) 5
    refine forNatM_time_le_const (Wmax + 1) _ _ B_W fun W hW stW ↦ ?_
    dsimp only [dpFillJLoopWStepM]
    refine forNatM_time_le_const (twoT + 1) _ _ B_tau fun twoTau _ stT ↦ ?_
    dsimp only [dpFillJLoopCellM]
    simp only [TimeM.time_bind, divM, addM, dpIdxM_time, arrSetM, TimeM.time_pure]
    have hjLim : W / (p' + 1) + 1 ≤ Wmax + 1 := by
      have hdiv : W / (p' + 1) ≤ W := Nat.div_le_self W (p' + 1)
      have hWle : W ≤ Wmax := Nat.lt_succ_iff.mp hW
      omega
    refine Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_left
      (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
        (forNatM_time_le_const (W / (p' + 1) + 1) _ _ B_j fun j _ _ ↦ ?_)
        1) 1) 6) 1) 1) ?_
    · dsimp only [dpFillJLoopInnerM]
      simp only [TimeM.time_bind, mulM, leM]
      split_ifs <;>
        simp only [TimeM.time_bind, TimeM.time_pure, subM,
          dpIdxM_time, arrGetM, maxOptM, TimeM.time_tick, B_j] <;> omega
    · have hmul : (W / (p' + 1) + 1) * (B_j + 1) ≤ (Wmax + 1) * (B_j + 1) :=
        Nat.mul_le_mul_right (B_j + 1) hjLim
      dsimp only [B_tau, B_j]
      omega
  · have h1 : 1 ≤ Wmax + 1 := Nat.succ_pos _
    have h2 : 1 ≤ twoT + 1 := Nat.succ_pos _
    have h4 : 1 ≤ K := hK
    have hBW : B_W + 1 ≤ 15 * (twoT + 1) + 20 * (Wmax + 1) * (twoT + 1) := by
      dsimp only [B_W, B_tau]
      nlinarith
    have hBp : B_p + 1 ≤ 23 * (Wmax + 1) * (twoT + 1) +
        20 * (Wmax + 1) * (twoT + 1) * (Wmax + 1) := by
      dsimp only [B_p]
      have hmul := Nat.mul_le_mul_left (Wmax + 1) hBW
      nlinarith
    have hBk : B_k + 1 ≤ 21 * (Wmax + 1) * (twoT + 1) +
        23 * pMax * (Wmax + 1) * (twoT + 1) +
        20 * pMax * (Wmax + 1) * (twoT + 1) * (Wmax + 1) := by
      dsimp only [B_k]
      have hmul := Nat.mul_le_mul_left pMax hBp
      nlinarith
    have hKmul : K * (B_k + 1) ≤
        21 * (K * (Wmax + 1) * (twoT + 1)) +
        23 * (K * pMax * (Wmax + 1) * (twoT + 1)) +
        20 * (K * pMax * (Wmax + 1) * (twoT + 1) * (Wmax + 1)) := by
      calc K * (B_k + 1)
          ≤ K * (21 * (Wmax + 1) * (twoT + 1) +
              23 * pMax * (Wmax + 1) * (twoT + 1) +
              20 * pMax * (Wmax + 1) * (twoT + 1) * (Wmax + 1)) :=
            Nat.mul_le_mul_left K hBk
        _ = _ := by ring
    have hsplit : K * (pMax + 1) * (Wmax + 1) * (twoT + 1) =
        K * (Wmax + 1) * (twoT + 1) + K * pMax * (Wmax + 1) * (twoT + 1) := by ring
    have hpos : 1 ≤ K * (Wmax + 1) * (twoT + 1) := Nat.mul_pos (Nat.mul_pos h4 h1) h2
    rw [hmk1, dpTableSize]
    omega

/-- Single cell update `(k, p'+1, W, twoTau)` for `dpFillFastM`. -/
@[expose] def dpFillFastCellM {P K : ℕ} (cap : Fin P → Fin K → ℕ)
    (pMax Wmax twoT : ℕ) (hpMax : pMax ≤ P) (k p' w p W twoTau : ℕ)
    (st : Array (Option ℕ) × Array Bool) :
    TimeM ℕ (Array (Option ℕ) × Array Bool) := do
  let withoutIdx ← dpIdxM pMax Wmax twoT k p' W twoTau
  let without ← arrGetM st.1 withoutIdx
  let condP ← leM p W
  let condT ← leM w twoTau
  let withOne ←
    if condP && condT then
      if hk : k < K then
        if hp' : p' < pMax then do
          let W' ← subM W p
          let tau' ← subM twoTau w
          let prevIdx ← dpIdxM pMax Wmax twoT k p W' tau'
          let prev ← arrGetM st.1 prevIdx
          let q : Fin P := ⟨p', lt_of_lt_of_le hp' hpMax⟩
          let v := prev.map (· + cap q ⟨k, hk⟩)
          TimeM.tick 1
          pure v
        else pure none
      else pure none
    else
      pure none
  let best ← maxOptM without withOne
  let take : Bool :=
    match without, withOne with
    | _, none => false
    | none, some _ => true
    | some u, some v => decide (u < v)
  TimeM.tick 1
  let dstIdx ← dpIdxM pMax Wmax twoT k p W twoTau
  let tT' ← arrSetM st.1 dstIdx best
  let bT' ← arrSetM st.2 dstIdx take
  pure (tT', bT')

/-- Row loop over `0 ≤ twoTau ≤ twoT` for `dpFillFastM`. -/
@[expose] def dpFillFastWStepM {P K : ℕ} (cap : Fin P → Fin K → ℕ)
    (pMax Wmax twoT : ℕ) (hpMax : pMax ≤ P) (k p' w p W : ℕ)
    (st : Array (Option ℕ) × Array Bool) :
    TimeM ℕ (Array (Option ℕ) × Array Bool) :=
  forNatM (twoT + 1) st fun twoTau stT ↦
    dpFillFastCellM cap pMax Wmax twoT hpMax k p' w p W twoTau stT

/-- Layer loop over `0 ≤ W ≤ Wmax` for `dpFillFastM`. -/
@[expose] def dpFillFastPStepM {P K : ℕ} (cap : Fin P → Fin K → ℕ)
    (lam pMax Wmax twoT : ℕ) (hpMax : pMax ≤ P) (k p' : ℕ)
    (st : Array (Option ℕ) × Array Bool) :
    TimeM ℕ (Array (Option ℕ) × Array Bool) := do
  let w ← scaleWeightM lam (p' + 1)
  let p ← addM p' 1
  forNatM (Wmax + 1) st fun W stW ↦
    dpFillFastWStepM cap pMax Wmax twoT hpMax k p' w p W stW

/-- Job-`k` loop body for `dpFillFastM`. -/
@[expose] def dpFillFastKStepM {P K : ℕ} (cap : Fin P → Fin K → ℕ)
    (demand : Fin K → ℕ) (lam pMax Wmax twoT : ℕ) (hpMax : pMax ≤ P) (k : ℕ)
    (st : Array (Option ℕ) × Array Bool) :
    TimeM ℕ (Array (Option ℕ) × Array Bool) := do
  let tBase ← dpFillBasePM demand pMax Wmax twoT k st.1
  forNatM pMax (tBase, st.2) fun p' stP ↦
    dpFillFastPStepM cap lam pMax Wmax twoT hpMax k p' stP

/-- Bottom-up `O(1)`-transition DP fill matching `dpTable` and `dpRecover`, returning
`(tableArr, takeArr)`. -/
@[expose] def dpFillFastM {P K : ℕ} (cap : Fin P → Fin K → ℕ)
    (demand : Fin K → ℕ) (lam pMax Wmax twoT : ℕ) (hpMax : pMax ≤ P) :
    TimeM ℕ (Array (Option ℕ) × Array Bool) := do
  let sz := dpTableSize K pMax Wmax twoT
  let table0 ← mkArrayM sz (none : Option ℕ)
  let take0 ← mkArrayM sz false
  forNatM K (table0, take0) fun k stK ↦
    dpFillFastKStepM cap demand lam pMax Wmax twoT hpMax k stK

/-- Step count bound for `dpFillFastM`. -/
theorem dpFillFastM_time_le {P K : ℕ} (hK : 0 < K) (cap : Fin P → Fin K → ℕ)
    (demand : Fin K → ℕ) (lam pMax Wmax twoT : ℕ) (hpMax : pMax ≤ P) :
    (dpFillFastM cap demand lam pMax Wmax twoT hpMax).time ≤
      45 * (K * (pMax + 1) * (Wmax + 1) * (twoT + 1)) := by
  dsimp only [dpFillFastM]
  simp only [TimeM.time_bind]
  have hmk1 : (mkArrayM (dpTableSize K pMax Wmax twoT) (none : Option ℕ)).time =
      dpTableSize K pMax Wmax twoT + 1 := rfl
  have hmk2 : (mkArrayM (dpTableSize K pMax Wmax twoT) false).time =
      dpTableSize K pMax Wmax twoT + 1 := rfl
  let B_tau : ℕ := 31
  let B_W : ℕ := 1 + (twoT + 1) * (B_tau + 1)
  let B_p : ℕ := 5 + (1 + (1 + (Wmax + 1) * (B_W + 1)))
  let B_k : ℕ := (1 + (Wmax + 1) * (1 + (twoT + 1) * 16 + 1)) + (1 + pMax * (B_p + 1))
  refine Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_left
    (forNatM_time_le_const K _ _ B_k fun k _ st ↦ ?_) _) _) ?_
  · dsimp only [dpFillFastKStepM]
    simp only [TimeM.time_bind]
    have hBase := dpFillBasePM_time_le demand pMax Wmax twoT k st.1
    refine Nat.add_le_add hBase ?_
    refine forNatM_time_le_const pMax _ _ B_p fun p' _ stP ↦ ?_
    dsimp only [dpFillFastPStepM]
    simp only [TimeM.time_bind, scaleWeightM, addM]
    refine Nat.add_le_add_left (Nat.add_le_add_left ?_ 1) 5
    refine forNatM_time_le_const (Wmax + 1) _ _ B_W fun W _ stW ↦ ?_
    dsimp only [dpFillFastWStepM]
    refine forNatM_time_le_const (twoT + 1) _ _ B_tau fun twoTau _ stT ↦ ?_
    dsimp only [dpFillFastCellM]
    simp only [TimeM.time_bind, dpIdxM_time, arrGetM, leM, maxOptM, arrSetM, B_tau]
    split_ifs <;>
      simp only [TimeM.time_bind, TimeM.time_pure, subM, dpIdxM_time, TimeM.time_tick] <;> omega
  · have h1 : 1 ≤ Wmax + 1 := Nat.succ_pos _
    have h2 : 1 ≤ twoT + 1 := Nat.succ_pos _
    have h4 : 1 ≤ K := hK
    have hBW : B_W + 1 ≤ 34 * (twoT + 1) := by
      dsimp only [B_W, B_tau]
      nlinarith
    have hBp : B_p + 1 ≤ 42 * (Wmax + 1) * (twoT + 1) := by
      dsimp only [B_p]
      have hmul := Nat.mul_le_mul_left (Wmax + 1) hBW
      nlinarith
    have hBk : B_k + 1 ≤ 21 * (Wmax + 1) * (twoT + 1) +
        42 * pMax * (Wmax + 1) * (twoT + 1) := by
      dsimp only [B_k]
      have hmul := Nat.mul_le_mul_left pMax hBp
      nlinarith
    have hKmul : K * (B_k + 1) ≤
        21 * (K * (Wmax + 1) * (twoT + 1)) + 42 * (K * pMax * (Wmax + 1) * (twoT + 1)) := by
      calc K * (B_k + 1)
          ≤ K * (21 * (Wmax + 1) * (twoT + 1) + 42 * pMax * (Wmax + 1) * (twoT + 1)) :=
            Nat.mul_le_mul_left K hBk
        _ = _ := by ring
    have hsplit : K * (pMax + 1) * (Wmax + 1) * (twoT + 1) =
        K * (Wmax + 1) * (twoT + 1) + K * pMax * (Wmax + 1) * (twoT + 1) := by ring
    have hpos : 1 ≤ K * (Wmax + 1) * (twoT + 1) := Nat.mul_pos (Nat.mul_pos h4 h1) h2
    rw [hmk1, hmk2, dpTableSize]
    omega

/-- Scan `W = 0 .. Wmax` on the filled `tableArr` for the smallest `W` with
`Table[pMax, K - 1, W, twoT] ≥ demand (K - 1)`. -/
@[expose] def dpScanMinWM {K : ℕ} (hK : 0 < K) (demand : Fin K → ℕ)
    (pMax Wmax twoT : ℕ) (tableArr : Array (Option ℕ)) : TimeM ℕ (Option ℕ) :=
  let kLast : Fin K := ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩
  forNatM (Wmax + 1) (none : Option ℕ) fun W acc ↦ do
    match acc with
    | some w => pure (some w)
    | none =>
      let idx ← dpIdxM pMax Wmax twoT kLast.val pMax W twoT
      let val ← arrGetM tableArr idx
      let ok ← optGeM val (demand kLast)
      pure (if ok then some W else none)

theorem dpScanMinWM_time_le {K : ℕ} (hK : 0 < K) (demand : Fin K → ℕ)
    (pMax Wmax twoT : ℕ) (tableArr : Array (Option ℕ)) :
    (dpScanMinWM hK demand pMax Wmax twoT tableArr).time ≤ 1 + (Wmax + 1) * 9 := by
  dsimp only [dpScanMinWM]
  refine (forNatM_spec_const (Wmax + 1) none _ (fun _ _ ↦ True) 8 trivial
    fun W _ acc _ ↦ ?_).2
  refine ⟨trivial, ?_⟩
  cases acc with
  | some w => simp
  | none => simp [dpIdxM_time, arrGetM, optGeM]

/-- Convert a flat `pMax × K` recovery array into a `Packing P K`. -/
@[expose] def packingOfArray {P K : ℕ} (pMax : ℕ) (arr : Array ℕ) : Packing P K :=
  fun p k ↦
    if p.val < pMax then
      if _ : p.val * K + k.val < arr.size then arr[p.val * K + k.val] else 0
    else 0

/-- Single step of `dpRecoverJLoopM`. -/
@[expose] def dpRecoverJLoopStepM (K lam pMax Wmax twoT : ℕ)
    (packArr : Array (Option ℕ)) :
    ℕ × ℕ × ℕ × ℕ × Array ℕ → TimeM ℕ (Option (ℕ × ℕ × ℕ × ℕ × Array ℕ)) :=
  fun (p, k, W, twoTau, sol) ↦ do
    match p with
    | 0 =>
      match k with
      | 0 => pure none
      | k' + 1 => pure (some (pMax, k', W, twoTau, sol))
    | p' + 1 =>
      let idx ← dpIdxM pMax Wmax twoT k (p' + 1) W twoTau
      let optJ ← arrGetM packArr idx
      match optJ with
      | none => pure none
      | some j =>
        let w ← scaleWeightM lam (p' + 1)
        let solRow ← mulM p' K
        let solIdx ← addM solRow k
        let cur ← arrGetM sol solIdx
        let nextVal ← addM cur j
        let sol' ← arrSetM sol solIdx nextVal
        let jp ← mulM j (p' + 1)
        let W' ← subM W jp
        let jw ← mulM j w
        let twoTau' ← subM twoTau jw
        pure (some (p', k, W', twoTau', sol'))

/-- Bottom-up `j`-loop witness recovery from `packArr` into a `pMax × K` array. -/
@[expose] def dpRecoverJLoopM (P K : ℕ) (lam pMax Wmax twoT : ℕ)
    (packArr : Array (Option ℕ)) (wInit twoTInit : ℕ) :
    TimeM ℕ (Packing P K) := do
  let sol0 ← mkArrayM (pMax * K) 0
  let stFin ← whileFuelM (K * (pMax + 1) + 1) (pMax, K - 1, wInit, twoTInit, sol0)
    (dpRecoverJLoopStepM K lam pMax Wmax twoT packArr)
  pure (packingOfArray pMax stFin.2.2.2.2)

theorem dpRecoverJLoopStepM_time_le (K lam pMax Wmax twoT : ℕ)
    (packArr : Array (Option ℕ)) (st : ℕ × ℕ × ℕ × ℕ × Array ℕ) :
    (dpRecoverJLoopStepM K lam pMax Wmax twoT packArr st).time ≤ 21 := by
  rcases st with ⟨p, k, W, twoTau, sol⟩
  cases p with
  | zero =>
    cases k with
    | zero => simp [dpRecoverJLoopStepM]
    | succ k' => simp [dpRecoverJLoopStepM]
  | succ p' =>
    dsimp only [dpRecoverJLoopStepM]
    simp only [TimeM.time_bind, dpIdxM_time]
    have h1 : (arrGetM packArr (dpIdxM pMax Wmax twoT k (p' + 1) W twoTau).ret).time = 1 := rfl
    rw [h1]
    cases (arrGetM packArr (dpIdxM pMax Wmax twoT k (p' + 1) W twoTau).ret).ret with
    | none => simp
    | some j =>
      simp only [TimeM.time_bind, TimeM.time_pure, scaleWeightM, mulM, addM, arrGetM, arrSetM,
        subM]
      omega

theorem dpRecoverJLoopM_time_le (P K : ℕ) (hK : 0 < K) (lam pMax Wmax twoT : ℕ)
    (packArr : Array (Option ℕ)) (wInit twoTInit : ℕ) :
    (dpRecoverJLoopM P K lam pMax Wmax twoT packArr wInit twoTInit).time ≤
      pMax * K + 1 + K * (pMax + 1) * 22 := by
  dsimp only [dpRecoverJLoopM]
  simp only [TimeM.time_bind, TimeM.time_pure, add_zero]
  have hmk : (mkArrayM (pMax * K) 0).time = pMax * K + 1 := rfl
  let Inv : ℕ × ℕ × ℕ × ℕ × Array ℕ → Prop := fun st ↦
    st.1 ≤ pMax ∧ st.2.1 < K
  let μ : ℕ × ℕ × ℕ × ℕ × Array ℕ → ℕ := fun st ↦ st.2.1 * (pMax + 1) + st.1
  have h0 : Inv (pMax, K - 1, wInit, twoTInit, (mkArrayM (pMax * K) 0).ret) :=
    ⟨le_rfl, Nat.sub_lt hK Nat.one_pos⟩
  have hK1 : (K - 1) * (pMax + 1) + pMax + 1 = K * (pMax + 1) := by
    cases K with
    | zero => exact absurd hK (Nat.not_lt_zero 0)
    | succ k' => simp [Nat.succ_mul]; omega
  have hfuel : μ (pMax, K - 1, wInit, twoTInit, (mkArrayM (pMax * K) 0).ret) <
      K * (pMax + 1) + 1 := by
    dsimp only [μ]
    omega
  refine Nat.le_trans (Nat.add_le_add_left
    (whileFuelM_time_le (K * (pMax + 1) + 1) _ _ Inv μ 21 h0 hfuel
      fun ⟨p, k, W, twoTau, sol⟩ ⟨hp, hk⟩ ↦ ?_) _) ?_
  · change p ≤ pMax at hp
    change k < K at hk
    refine ⟨dpRecoverJLoopStepM_time_le K lam pMax Wmax twoT packArr _, ?_⟩
    cases p with
    | zero =>
      cases k with
      | zero => simp [dpRecoverJLoopStepM]
      | succ k' =>
        simp only [dpRecoverJLoopStepM, TimeM.ret_pure, Inv, μ]
        refine ⟨⟨le_rfl, by omega⟩, ?_⟩
        have hlt : k' * (pMax + 1) + pMax < (k' + 1) * (pMax + 1) := by
          rw [Nat.succ_mul]
          omega
        exact Nat.lt_of_lt_of_le hlt (by simp)
    | succ p' =>
      dsimp only [dpRecoverJLoopStepM]
      simp only [TimeM.ret_bind]
      cases (arrGetM packArr (dpIdxM pMax Wmax twoT k (p' + 1) W twoTau).ret).ret with
      | none => simp
      | some j =>
        simp only [TimeM.ret_bind, TimeM.ret_pure, Inv, μ]
        refine ⟨⟨by omega, hk⟩, ?_⟩
        omega
  · have hμle : μ (pMax, K - 1, wInit, twoTInit, (mkArrayM (pMax * K) 0).ret) + 1 ≤
        K * (pMax + 1) := by
      dsimp only [μ]
      omega
    have hmul : (μ (pMax, K - 1, wInit, twoTInit, (mkArrayM (pMax * K) 0).ret) + 1) * (21 + 1) ≤
        K * (pMax + 1) * 22 := Nat.mul_le_mul_right 22 hμle
    rw [hmk]
    omega

/-- Single step of `dpRecoverFastM`. -/
@[expose] def dpRecoverFastStepM (K lam pMax Wmax twoT : ℕ)
    (takeArr : Array Bool) :
    ℕ × ℕ × ℕ × ℕ × Array ℕ → TimeM ℕ (Option (ℕ × ℕ × ℕ × ℕ × Array ℕ)) :=
  fun (p, k, W, twoTau, sol) ↦ do
    match p with
    | 0 =>
      match k with
      | 0 => pure none
      | k' + 1 => pure (some (pMax, k', W, twoTau, sol))
    | p' + 1 =>
      let idx ← dpIdxM pMax Wmax twoT k (p' + 1) W twoTau
      let take ← arrGetM takeArr idx
      if take then
        let okW ← leM (p' + 1) W
        if okW then do
          let w ← scaleWeightM lam (p' + 1)
          let solRow ← mulM p' K
          let solIdx ← addM solRow k
          let cur ← arrGetM sol solIdx
          let nextVal ← addM cur 1
          let sol' ← arrSetM sol solIdx nextVal
          let W' ← subM W (p' + 1)
          let twoTau' ← subM twoTau w
          pure (some (p' + 1, k, W', twoTau', sol'))
        else
          pure (some (p', k, W, twoTau, sol))
      else
        pure (some (p', k, W, twoTau, sol))

/-- Bottom-up `O(1)`-transition witness recovery from `takeArr` into a `pMax × K` array. -/
@[expose] def dpRecoverFastM (P K : ℕ) (lam pMax Wmax twoT : ℕ)
    (takeArr : Array Bool) (wInit twoTInit : ℕ) :
    TimeM ℕ (Packing P K) := do
  let sol0 ← mkArrayM (pMax * K) 0
  let stFin ← whileFuelM (K * (pMax + 1) + Wmax + 1)
    (pMax, K - 1, wInit, twoTInit, sol0)
    (dpRecoverFastStepM K lam pMax Wmax twoT takeArr)
  pure (packingOfArray pMax stFin.2.2.2.2)

theorem dpRecoverFastStepM_time_le (K lam pMax Wmax twoT : ℕ)
    (takeArr : Array Bool) (st : ℕ × ℕ × ℕ × ℕ × Array ℕ) :
    (dpRecoverFastStepM K lam pMax Wmax twoT takeArr st).time ≤ 20 := by
  rcases st with ⟨p, k, W, twoTau, sol⟩
  cases p with
  | zero =>
    cases k with
    | zero => simp [dpRecoverFastStepM]
    | succ k' => simp [dpRecoverFastStepM]
  | succ p' =>
    dsimp only [dpRecoverFastStepM]
    simp only [TimeM.time_bind, dpIdxM_time]
    have h1 : (arrGetM takeArr (dpIdxM pMax Wmax twoT k (p' + 1) W twoTau).ret).time = 1 := rfl
    rw [h1]
    cases (arrGetM takeArr (dpIdxM pMax Wmax twoT k (p' + 1) W twoTau).ret).ret with
    | false => simp
    | true =>
      simp only [↓reduceIte, TimeM.time_bind, leM]
      split_ifs <;>
        simp only [TimeM.time_bind, TimeM.time_pure,
          scaleWeightM, mulM, addM, arrGetM, arrSetM, subM] <;> omega

theorem dpRecoverFastM_time_le (P K : ℕ) (hK : 0 < K) (lam pMax Wmax twoT : ℕ)
    (takeArr : Array Bool) (wInit twoTInit : ℕ) (hw : wInit ≤ Wmax) :
    (dpRecoverFastM P K lam pMax Wmax twoT takeArr wInit twoTInit).time ≤
      pMax * K + 1 + (K * (pMax + 1) + Wmax) * 21 := by
  dsimp only [dpRecoverFastM]
  simp only [TimeM.time_bind, TimeM.time_pure, add_zero]
  have hmk : (mkArrayM (pMax * K) 0).time = pMax * K + 1 := rfl
  let Inv : ℕ × ℕ × ℕ × ℕ × Array ℕ → Prop := fun st ↦
    st.1 ≤ pMax ∧ st.2.1 < K ∧ st.2.2.1 ≤ Wmax
  let μ : ℕ × ℕ × ℕ × ℕ × Array ℕ → ℕ := fun st ↦ st.2.1 * (pMax + 1) + st.1 + st.2.2.1
  have h0 : Inv (pMax, K - 1, wInit, twoTInit, (mkArrayM (pMax * K) 0).ret) :=
    ⟨le_rfl, Nat.sub_lt hK Nat.one_pos, hw⟩
  have hK1 : (K - 1) * (pMax + 1) + pMax + 1 = K * (pMax + 1) := by
    cases K with
    | zero => exact absurd hK (Nat.not_lt_zero 0)
    | succ k' => simp [Nat.succ_mul]; omega
  have hfuel : μ (pMax, K - 1, wInit, twoTInit, (mkArrayM (pMax * K) 0).ret) <
      K * (pMax + 1) + Wmax + 1 := by
    dsimp only [μ]
    omega
  refine Nat.le_trans (Nat.add_le_add_left
    (whileFuelM_time_le (K * (pMax + 1) + Wmax + 1) _ _ Inv μ 20 h0 hfuel
      fun ⟨p, k, W, twoTau, sol⟩ ⟨hp, hk, hW⟩ ↦ ?_) _) ?_
  · change p ≤ pMax at hp
    change k < K at hk
    change W ≤ Wmax at hW
    refine ⟨dpRecoverFastStepM_time_le K lam pMax Wmax twoT takeArr _, ?_⟩
    cases p with
    | zero =>
      cases k with
      | zero => simp [dpRecoverFastStepM]
      | succ k' =>
        simp only [dpRecoverFastStepM, TimeM.ret_pure, Inv, μ]
        refine ⟨⟨le_rfl, by omega, hW⟩, ?_⟩
        have hlt : k' * (pMax + 1) + pMax < (k' + 1) * (pMax + 1) := by
          rw [Nat.succ_mul]
          omega
        omega
    | succ p' =>
      dsimp only [dpRecoverFastStepM]
      simp only [TimeM.ret_bind, leM]
      cases (arrGetM takeArr (dpIdxM pMax Wmax twoT k (p' + 1) W twoTau).ret).ret with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, TimeM.ret_pure, Inv, μ]
        refine ⟨⟨by omega, hk, hW⟩, ?_⟩
        omega
      | true =>
        by_cases hle : p' + 1 ≤ W
        · simp only [↓reduceIte, decide_eq_true_eq, hle, TimeM.ret_bind, TimeM.ret_pure, subM,
            Inv, μ]
          refine ⟨⟨hp, hk, by omega⟩, ?_⟩
          omega
        · have hdec : decide (p' + 1 ≤ W) = false := decide_eq_false_iff_not.mpr hle
          simp only [↓reduceIte, hdec, Inv, μ]
          dsimp
          refine ⟨⟨by omega, hk, hW⟩, ?_⟩
          omega
  · have hμle : μ (pMax, K - 1, wInit, twoTInit, (mkArrayM (pMax * K) 0).ret) + 1 ≤
        K * (pMax + 1) + Wmax := by
      dsimp only [μ]
      omega
    have hmul : (μ (pMax, K - 1, wInit, twoTInit, (mkArrayM (pMax * K) 0).ret) + 1) * (20 + 1) ≤
        (K * (pMax + 1) + Wmax) * 21 := Nat.mul_le_mul_right 21 hμle
    rw [hmk]
    omega

/-! ### Array primitive and `packingOfArray` specification lemmas -/

theorem mkArrayM_size {α : Type*} (n : ℕ) (v : α) :
    (mkArrayM n v).ret.size = n := by
  simp [mkArrayM]

theorem arrGetM_ret {α : Type*} [Inhabited α] (a : Array α) {i : ℕ} (hi : i < a.size) :
    (arrGetM a i).ret = a[i] := by
  simp [arrGetM, hi]

theorem mkArrayM_get {α : Type*} (n : ℕ) (v : α) {i : ℕ} (hi : i < n) :
    (mkArrayM n v).ret[i]'(by simpa [mkArrayM_size] using hi) = v := by
  simp [mkArrayM]

theorem arrSetM_size {α : Type*} (a : Array α) (i : ℕ) (v : α) :
    (arrSetM a i v).ret.size = a.size := by
  simp [arrSetM]

theorem arrSetM_get_eq {α : Type*} (a : Array α) {i : ℕ} (hi : i < a.size) (v : α) :
    (arrSetM a i v).ret[i]'(by simpa [arrSetM_size] using hi) = v := by
  simp [arrSetM]

theorem arrSetM_get_ne {α : Type*} (a : Array α) {i j : ℕ} (hj : j < a.size)
    (hne : i ≠ j) (v : α) :
    (arrSetM a i v).ret[j]'(by simpa [arrSetM_size] using hj) = a[j] := by
  by_cases hi : i < a.size
  · simp [arrSetM, Array.setIfInBounds, hi, Array.getElem_set, hne]
  · simp [arrSetM, Array.setIfInBounds, hi]

theorem packingOfArray_mkArray {P K : ℕ} (pMax : ℕ) :
    (packingOfArray pMax (mkArrayM (pMax * K) 0).ret : Packing P K) = fun _ _ ↦ 0 := by
  ext p k
  simp [packingOfArray, mkArrayM]

theorem flatIdx_lt {pMax K p' k : ℕ} (hp' : p' < pMax) (hk : k < K) :
    p' * K + k < pMax * K := by
  have h1 : p' * K + k < p' * K + K := Nat.add_lt_add_left hk (p' * K)
  have h2 : p' * K + K ≤ pMax * K := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right K hp'
  omega

theorem packingOfArray_set {P K : ℕ} (pMax : ℕ) (hpMax : pMax ≤ P) (sol : Array ℕ)
    (hsize : sol.size = pMax * K) {p' k : ℕ} (hp' : p' < pMax) (hk : k < K) (v : ℕ) :
    (packingOfArray pMax (arrSetM sol (p' * K + k) v).ret : Packing P K) =
      fun p q ↦ if p = ⟨p', lt_of_lt_of_le hp' hpMax⟩ ∧ q = ⟨k, hk⟩ then v
        else packingOfArray pMax sol p q := by
  have hidx : p' * K + k < sol.size := hsize ▸ flatIdx_lt hp' hk
  ext p q
  by_cases hpk : p = ⟨p', lt_of_lt_of_le hp' hpMax⟩ ∧ q = ⟨k, hk⟩
  · obtain ⟨rfl, rfl⟩ := hpk
    have hidx' : p' * K + k < (arrSetM sol (p' * K + k) v).ret.size :=
      arrSetM_size sol _ v ▸ hidx
    simp only [↓reduceIte, packingOfArray, hp', ↓reduceDIte, hidx']; exact arrSetM_get_eq sol hidx _
  · simp only [hpk, ↓reduceIte, packingOfArray]
    by_cases hp_lt : p.val < pMax
    · have hne : p' * K + k ≠ p.val * K + q.val := by
        intro heq
        have hmod : (p' * K + k) % K = (p.val * K + q.val) % K := congrArg (· % K) heq
        simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt q.isLt]
          at hmod
        have hp_eq : p' = p.val :=
          Nat.eq_of_mul_eq_mul_right (Nat.lt_of_le_of_lt (Nat.zero_le k) hk) (by omega)
        exact hpk ⟨Fin.ext hp_eq.symm, Fin.ext hmod.symm⟩
      have hj_sz : p.val * K + q.val < sol.size := hsize ▸ flatIdx_lt hp_lt q.isLt
      have hj_sz' : p.val * K + q.val < (arrSetM sol (p' * K + k) v).ret.size :=
        arrSetM_size sol _ v ▸ hj_sz
      simp only [hp_lt, ↓reduceIte, hj_sz, hj_sz', ↓reduceDIte]
      exact arrSetM_get_ne sol hj_sz hne _
    · simp [hp_lt]

theorem packingOfArray_add {P K : ℕ} (pMax : ℕ) (hpMax : pMax ≤ P) (sol : Array ℕ)
    (hsize : sol.size = pMax * K) {p' k : ℕ} (hp' : p' < pMax) (hk : k < K) (j : ℕ) :
    have hidx : p' * K + k < sol.size := hsize ▸ flatIdx_lt hp' hk
    (packingOfArray pMax (arrSetM sol (p' * K + k) (sol[p' * K + k] + j)).ret : Packing P K) =
      fun p q ↦ if p = ⟨p', lt_of_lt_of_le hp' hpMax⟩ ∧ q = ⟨k, hk⟩ then
          packingOfArray pMax sol p q + j else packingOfArray pMax sol p q := by
  intro hidx
  rw [packingOfArray_set pMax hpMax sol hsize hp' hk]
  ext p q; split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h; simp [packingOfArray, hp', hidx]
  · rfl

theorem dpIdx_ne {pMax Wmax twoT k₁ p₁ W₁ t₁ k₂ p₂ W₂ t₂ : ℕ}
    (hp₁ : p₁ ≤ pMax) (hW₁ : W₁ ≤ Wmax) (ht₁ : t₁ ≤ twoT)
    (hp₂ : p₂ ≤ pMax) (hW₂ : W₂ ≤ Wmax) (ht₂ : t₂ ≤ twoT)
    (hne : k₁ ≠ k₂ ∨ p₁ ≠ p₂ ∨ W₁ ≠ W₂ ∨ t₁ ≠ t₂) :
    dpIdx pMax Wmax twoT k₁ p₁ W₁ t₁ ≠ dpIdx pMax Wmax twoT k₂ p₂ W₂ t₂ := by
  intro heq
  have h := dpIdx_inj (Nat.lt_succ_of_le hp₁) (Nat.lt_succ_of_le hW₁) (Nat.lt_succ_of_le ht₁)
    (Nat.lt_succ_of_le hp₂) (Nat.lt_succ_of_le hW₂) (Nat.lt_succ_of_le ht₂) heq
  rcases hne with hne | hne | hne | hne <;> simp_all

theorem arrGetM_arrSetM_eq {α : Type*} [Inhabited α] (a : Array α) {i : ℕ} (hi : i < a.size)
    (v : α) :
    (arrGetM (arrSetM a i v).ret i).ret = v := by
  have hi' : i < (arrSetM a i v).ret.size := by simpa [arrSetM_size] using hi
  rw [arrGetM_ret _ hi']
  exact arrSetM_get_eq a hi v

theorem arrGetM_arrSetM_ne {α : Type*} [Inhabited α] (a : Array α) {i j : ℕ}
    (hj : j < a.size) (hne : i ≠ j) (v : α) :
    (arrGetM (arrSetM a i v).ret j).ret = (arrGetM a j).ret := by
  have hj' : j < (arrSetM a i v).ret.size := by simpa [arrSetM_size] using hj
  rw [arrGetM_ret _ hj', arrGetM_ret _ hj]
  exact arrSetM_get_ne a hj hne v

/-! ### Executable DP array specifications -/

theorem dpScanMinWM_spec {K : ℕ} (hK : 0 < K) (demand : Fin K → ℕ)
    (pMax Wmax twoT : ℕ) (tableArr : Array (Option ℕ)) :
    let kLast : Fin K := ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩
    let pred : ℕ → Bool := fun W ↦
      optGe (arrGetM tableArr (dpIdx pMax Wmax twoT kLast.val pMax W twoT)).ret (demand kLast)
    (dpScanMinWM hK demand pMax Wmax twoT tableArr).ret =
      (List.range (Wmax + 1)).find? pred := by
  dsimp only
  let kLast : Fin K := ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩
  let pred : ℕ → Bool := fun W ↦
    optGe (arrGetM tableArr (dpIdx pMax Wmax twoT kLast.val pMax W twoT)).ret (demand kLast)
  have h := forNatM_spec_const (Wmax + 1) (none : Option ℕ)
    (fun W acc ↦ do
      match acc with
      | some w => pure (some w)
      | none =>
        let idx ← dpIdxM pMax Wmax twoT kLast.val pMax W twoT
        let val ← arrGetM tableArr idx
        let ok ← optGeM val (demand kLast)
        pure (if ok then some W else none))
    (fun n acc ↦ acc = (List.range n).find? pred) 8 rfl
    (fun i _ acc hacc ↦ by
      refine ⟨?_, ?_⟩
      · rw [List.range_succ, List.find?_append, ← hacc]
        cases acc with
        | some w => simp
        | none =>
          simp only [Option.none_or, List.find?_cons, List.find?_nil,
            TimeM.ret_bind, TimeM.ret_pure, dpIdxM_ret, optGeM]
          cases hpi : pred i <;> simp [pred] at hpi ⊢ <;> simp [hpi]
      · cases acc with
        | some w => simp
        | none => simp [dpIdxM_time, arrGetM, optGeM])
  exact h.1

theorem forNatM_ret_spec {σ : Type*} (n : ℕ) (init : σ) (f : ℕ → σ → TimeM ℕ σ)
    (Inv : ℕ → σ → Prop) (h0 : Inv 0 init)
    (hstep : ∀ i < n, ∀ s, Inv i s → Inv (i + 1) (f i s).ret) :
    Inv n (forNatM n init f).ret := by
  induction n with
  | zero => simpa [forNatM] using h0
  | succ m ih =>
    simpa [forNatM] using hstep m (Nat.lt_succ_self m) _ (ih fun i hi s hs ↦
      hstep i (Nat.lt_succ_of_lt hi) s hs)

theorem forNatM_ret_congr {σ : Type*} (n : ℕ) (init : σ)
    (f g : ℕ → σ → TimeM ℕ σ) (h : ∀ i < n, ∀ s, (f i s).ret = (g i s).ret) :
    (forNatM n init f).ret = (forNatM n init g).ret := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [forNatM, TimeM.ret_bind]
    rw [ih (fun i hi s ↦ h i (Nat.lt_succ_of_lt hi) s)]
    exact h m (Nat.lt_succ_self m) _

theorem addM_ret (a b : ℕ) : (addM a b).ret = a + b := rfl
theorem subM_ret (a b : ℕ) : (subM a b).ret = a - b := rfl
theorem mulM_ret (a b : ℕ) : (mulM a b).ret = a * b := rfl
theorem divM_ret (a b : ℕ) : (divM a b).ret = a / b := rfl
theorem leM_ret (a b : ℕ) : (leM a b).ret = decide (a ≤ b) := rfl
theorem ltM_ret (a b : ℕ) : (ltM a b).ret = decide (a < b) := rfl
theorem maxOptM_ret (a b : Option ℕ) : (maxOptM a b).ret = maxOpt a b := rfl
theorem optGeM_ret (x : Option ℕ) (d : ℕ) : (optGeM x d).ret = optGe x d := rfl
theorem scaleWeightM_ret (lam q : ℕ) : (scaleWeightM lam q).ret = scaleWeight lam q := rfl

theorem dpIdx_lt_tableSize {K pMax Wmax twoT k p W twoTau : ℕ}
    (hk : k < K) (hp : p ≤ pMax) (hW : W ≤ Wmax) (ht : twoTau ≤ twoT) :
    dpIdx pMax Wmax twoT k p W twoTau < dpTableSize K pMax Wmax twoT :=
  dpIdx_lt hk (Nat.lt_succ_of_le hp) (Nat.lt_succ_of_le hW) (Nat.lt_succ_of_le ht)

/-- Base DP table value at `p = 0` for job index `k`, volume `W`, and doubled scale `t`. -/
@[expose] def baseCellVal {K : ℕ} (demand : Fin K → ℕ) (pMax Wmax twoT : ℕ)
    (ref : Array (Option ℕ)) (k W t : ℕ) : Option ℕ :=
  match k with
  | 0 => some 0
  | k' + 1 =>
    if hk' : k' < K then
      if optGe (arrGetM ref (dpIdx pMax Wmax twoT k' pMax W t)).ret (demand ⟨k', hk'⟩)
      then some 0 else none
    else none

theorem maxOpt_none_left (b : Option ℕ) : maxOpt none b = b := rfl
theorem maxOpt_none_right (a : Option ℕ) : maxOpt a none = a := by cases a <;> rfl
theorem maxOpt_some_some (u v : ℕ) : maxOpt (some u) (some v) = some (max u v) := rfl
theorem baseCellVal_zero {K : ℕ} (demand : Fin K → ℕ) (pMax Wmax twoT : ℕ)
    (ref : Array (Option ℕ)) (W t : ℕ) : baseCellVal demand pMax Wmax twoT ref 0 W t = some 0 := rfl
theorem baseCellVal_succ {K : ℕ} (demand : Fin K → ℕ) (pMax Wmax twoT : ℕ)
    (ref : Array (Option ℕ)) (k' W t : ℕ) :
    baseCellVal demand pMax Wmax twoT ref (k' + 1) W t =
      if hk' : k' < K then
        if optGe (arrGetM ref (dpIdx pMax Wmax twoT k' pMax W t)).ret (demand ⟨k', hk'⟩)
        then some 0 else none
      else none := rfl

theorem dpFillBasePM_spec {K : ℕ} (demand : Fin K → ℕ) (pMax Wmax twoT k : ℕ)
    (hk : k < K) (tableArr : Array (Option ℕ))
    (hsize : tableArr.size = dpTableSize K pMax Wmax twoT) :
    let res := (dpFillBasePM demand pMax Wmax twoT k tableArr).ret
    res.size = dpTableSize K pMax Wmax twoT ∧
    ∀ k₀ < K, ∀ p₀ ≤ pMax, ∀ W₀ ≤ Wmax, ∀ t₀ ≤ twoT,
      (arrGetM res (dpIdx pMax Wmax twoT k₀ p₀ W₀ t₀)).ret =
        if k₀ = k ∧ p₀ = 0 then
          baseCellVal demand pMax Wmax twoT tableArr k W₀ t₀
        else
          (arrGetM tableArr (dpIdx pMax Wmax twoT k₀ p₀ W₀ t₀)).ret := by
  let InvW : ℕ → Array (Option ℕ) → Prop := fun wLim arr ↦
    arr.size = dpTableSize K pMax Wmax twoT ∧
    ∀ k₀ < K, ∀ p₀ ≤ pMax, ∀ W₀ ≤ Wmax, ∀ t₀ ≤ twoT,
      (arrGetM arr (dpIdx pMax Wmax twoT k₀ p₀ W₀ t₀)).ret =
        if k₀ = k ∧ p₀ = 0 ∧ W₀ < wLim then
          baseCellVal demand pMax Wmax twoT tableArr k W₀ t₀
        else
          (arrGetM tableArr (dpIdx pMax Wmax twoT k₀ p₀ W₀ t₀)).ret
  suffices hWloop : InvW (Wmax + 1) (dpFillBasePM demand pMax Wmax twoT k tableArr).ret by
    refine ⟨hWloop.1, fun k₀ hk₀ p₀ hp₀ W₀ hW₀ t₀ ht₀ ↦ ?_⟩
    rw [hWloop.2 k₀ hk₀ p₀ hp₀ W₀ hW₀ t₀ ht₀]
    have hWLt : W₀ < Wmax + 1 := Nat.lt_succ_of_le hW₀
    simp [hWLt]
  unfold dpFillBasePM
  refine forNatM_ret_spec (Wmax + 1) tableArr _ InvW
    ⟨hsize, fun k₀ _ p₀ _ W₀ _ t₀ _ ↦ by simp⟩
    (fun W hW arrW hInvW ↦ by
      have hWle : W ≤ Wmax := Nat.lt_succ_iff.mp hW
      let InvT : ℕ → Array (Option ℕ) → Prop := fun tLim arr ↦
        arr.size = dpTableSize K pMax Wmax twoT ∧
        ∀ k₀ < K, ∀ p₀ ≤ pMax, ∀ W₀ ≤ Wmax, ∀ t₀ ≤ twoT,
          (arrGetM arr (dpIdx pMax Wmax twoT k₀ p₀ W₀ t₀)).ret =
            if k₀ = k ∧ p₀ = 0 ∧ (W₀ < W ∨ (W₀ = W ∧ t₀ < tLim)) then
              baseCellVal demand pMax Wmax twoT tableArr k W₀ t₀
            else
              (arrGetM tableArr (dpIdx pMax Wmax twoT k₀ p₀ W₀ t₀)).ret
      have hT0 : InvT 0 arrW := by
        refine ⟨hInvW.1, fun k₀ hk₀ p₀ hp₀ W₀ hW₀ t₀ ht₀ ↦ ?_⟩
        simpa using hInvW.2 k₀ hk₀ p₀ hp₀ W₀ hW₀ t₀ ht₀
      suffices hTloop :
          InvT (twoT + 1)
            (forNatM (twoT + 1) arrW fun twoTau arrT ↦ do
              let val ←
                match k with
                | 0 => pure (some 0)
                | k' + 1 =>
                  if hk' : k' < K then do
                    let prevIdx ← dpIdxM pMax Wmax twoT k' pMax W twoTau
                    let prev ← arrGetM arrT prevIdx
                    let ok ← optGeM prev (demand ⟨k', hk'⟩)
                    pure (if ok then some 0 else none)
                  else pure none
              let dstIdx ← dpIdxM pMax Wmax twoT k 0 W twoTau
              arrSetM arrT dstIdx val).ret by
        refine ⟨hTloop.1, fun k₀ hk₀ p₀ hp₀ W₀ hW₀ t₀ ht₀ ↦ ?_⟩
        rw [hTloop.2 k₀ hk₀ p₀ hp₀ W₀ hW₀ t₀ ht₀]
        have hiff : (k₀ = k ∧ p₀ = 0 ∧ (W₀ < W ∨ W₀ = W ∧ t₀ < twoT + 1)) ↔
            (k₀ = k ∧ p₀ = 0 ∧ W₀ < W + 1) := by
          have htLt : t₀ < twoT + 1 := Nat.lt_succ_of_le ht₀
          constructor <;> rintro ⟨hk0, hp0, h⟩ <;> refine ⟨hk0, hp0, ?_⟩ <;> omega
        simp [hiff]
      refine forNatM_ret_spec (twoT + 1) arrW _ InvT hT0
        (fun twoTau htwoTau arrT hInvT ↦ by
          have htLe : twoTau ≤ twoT := Nat.lt_succ_iff.mp htwoTau
          have hdstLt : dpIdx pMax Wmax twoT k 0 W twoTau < arrT.size := by
            rw [hInvT.1]
            exact dpIdx_lt_tableSize hk (Nat.zero_le _) hWle htLe
          have hval :
              (do
                let val ← match k with
                  | 0 => pure (some 0)
                  | k' + 1 =>
                    if hk' : k' < K then do
                      let prevIdx ← dpIdxM pMax Wmax twoT k' pMax W twoTau
                      let prev ← arrGetM arrT prevIdx
                      let ok ← optGeM prev (demand ⟨k', hk'⟩)
                      pure (if ok then some 0 else none)
                    else pure none
                let dstIdx ← dpIdxM pMax Wmax twoT k 0 W twoTau
                arrSetM arrT dstIdx val).ret =
              (arrSetM arrT (dpIdx pMax Wmax twoT k 0 W twoTau)
                (baseCellVal demand pMax Wmax twoT tableArr k W twoTau)).ret := by
            cases k with
            | zero => simp [baseCellVal, dpIdxM_ret]
            | succ k' =>
              by_cases hk' : k' < K
              · have hprev : (arrGetM arrT (dpIdx pMax Wmax twoT k' pMax W twoTau)).ret =
                    (arrGetM tableArr (dpIdx pMax Wmax twoT k' pMax W twoTau)).ret := by
                  have h := hInvT.2 k' hk' pMax le_rfl W hWle twoTau htLe
                  have hne : k' ≠ k' + 1 := Nat.ne_of_lt (Nat.lt_succ_self k')
                  simpa [hne] using h
                simp [hk', baseCellVal, dpIdxM_ret, optGeM, hprev]
              · simp [hk', baseCellVal, dpIdxM_ret]
          refine ⟨?_, ?_⟩
          · rw [hval, arrSetM_size]; exact hInvT.1
          · intro k₀ hk₀ p₀ hp₀ W₀ hW₀ t₀ ht₀
            rw [hval]
            by_cases heq : k₀ = k ∧ p₀ = 0 ∧ W₀ = W ∧ t₀ = twoTau
            · obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
              rw [arrGetM_arrSetM_eq _ hdstLt]
              simp
            · have hne : dpIdx pMax Wmax twoT k 0 W twoTau ≠
                  dpIdx pMax Wmax twoT k₀ p₀ W₀ t₀ :=
                dpIdx_ne (Nat.zero_le _) hWle htLe hp₀ hW₀ ht₀ (by tauto)
              have hlt0 : dpIdx pMax Wmax twoT k₀ p₀ W₀ t₀ < arrT.size := by
                rw [hInvT.1]
                exact dpIdx_lt_tableSize hk₀ hp₀ hW₀ ht₀
              rw [arrGetM_arrSetM_ne _ hlt0 hne, hInvT.2 k₀ hk₀ p₀ hp₀ W₀ hW₀ t₀ ht₀]
              have hiff : (k₀ = k ∧ p₀ = 0 ∧ (W₀ < W ∨ W₀ = W ∧ t₀ < twoTau + 1)) ↔
                  (k₀ = k ∧ p₀ = 0 ∧ (W₀ < W ∨ W₀ = W ∧ t₀ < twoTau)) := by
                constructor <;> rintro ⟨hk0, hp0, hwt⟩
                · refine ⟨hk0, hp0, ?_⟩
                  rcases hwt with hw | ⟨rfl, ht⟩
                  · exact Or.inl hw
                  · right
                    refine ⟨rfl, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp ht) fun h ↦ ?_⟩
                    exact heq ⟨hk0, hp0, rfl, h⟩
                · refine ⟨hk0, hp0, ?_⟩
                  rcases hwt with hw | ⟨rfl, ht⟩
                  · exact Or.inl hw
                  · exact Or.inr ⟨rfl, Nat.lt_succ_of_lt ht⟩
              simp [hiff]))

theorem dpFillFastM_ret_eq {P K : ℕ} (cap : Fin P → Fin K → ℕ)
    (demand : Fin K → ℕ) (lam pMax Wmax twoT : ℕ) (hpMax : pMax ≤ P) :
    (dpFillFastM cap demand lam pMax Wmax twoT hpMax).ret =
      (forNatM K ((mkArrayM (dpTableSize K pMax Wmax twoT) (none : Option ℕ)).ret,
          (mkArrayM (dpTableSize K pMax Wmax twoT) false).ret)
        fun k stK ↦ dpFillFastKStepM cap demand lam pMax Wmax twoT hpMax k stK).ret :=
  rfl

theorem dpFillFastKStepM_ret {P K : ℕ} (cap : Fin P → Fin K → ℕ)
    (demand : Fin K → ℕ) (lam pMax Wmax twoT : ℕ) (hpMax : pMax ≤ P) (k : ℕ)
    (st : Array (Option ℕ) × Array Bool) :
    (dpFillFastKStepM cap demand lam pMax Wmax twoT hpMax k st).ret =
      (forNatM pMax ((dpFillBasePM demand pMax Wmax twoT k st.1).ret, st.2)
        fun p' stP ↦ dpFillFastPStepM cap lam pMax Wmax twoT hpMax k p' stP).ret :=
  rfl

theorem dpFillFastPStepM_ret {P K : ℕ} (cap : Fin P → Fin K → ℕ)
    (lam pMax Wmax twoT : ℕ) (hpMax : pMax ≤ P) (k p' : ℕ)
    (st : Array (Option ℕ) × Array Bool) :
    (dpFillFastPStepM cap lam pMax Wmax twoT hpMax k p' st).ret =
      (forNatM (Wmax + 1) st fun W stW ↦
        dpFillFastWStepM cap pMax Wmax twoT hpMax k p'
          (scaleWeight lam (p' + 1)) (p' + 1) W stW).ret :=
  rfl

theorem dpFillFastWStepM_ret {P K : ℕ} (cap : Fin P → Fin K → ℕ)
    (pMax Wmax twoT : ℕ) (hpMax : pMax ≤ P) (k p' w p W : ℕ)
    (st : Array (Option ℕ) × Array Bool) :
    (dpFillFastWStepM cap pMax Wmax twoT hpMax k p' w p W st).ret =
      (forNatM (twoT + 1) st fun twoTau stT ↦
        dpFillFastCellM cap pMax Wmax twoT hpMax k p' w p W twoTau stT).ret :=
  rfl

theorem dpFillFastCellM_ret {P K : ℕ} (cap : Fin P → Fin K → ℕ)
    (lam pMax Wmax twoT : ℕ) (hpMax : pMax ≤ P)
    {k : ℕ} (hk : k < K) {p' : ℕ} (hp' : p' < pMax) (W twoTau : ℕ)
    (st : Array (Option ℕ) × Array Bool) :
    (dpFillFastCellM cap pMax Wmax twoT hpMax k p' (scaleWeight lam (p' + 1)) (p' + 1) W twoTau
        st).ret =
      let without := (arrGetM st.1 (dpIdx pMax Wmax twoT k p' W twoTau)).ret
      let w := scaleWeight lam (p' + 1)
      let q : Fin P := ⟨p', lt_of_lt_of_le hp' hpMax⟩
      let withOne :=
        if p' + 1 ≤ W ∧ w ≤ twoTau then
          ((arrGetM st.1
            (dpIdx pMax Wmax twoT k (p' + 1) (W - (p' + 1)) (twoTau - w))).ret).map
            (· + cap q ⟨k, hk⟩)
        else none
      let best := maxOpt without withOne
      let take : Bool :=
        match without, withOne with
        | _, none => false
        | none, some _ => true
        | some u, some v => decide (u < v)
      ((arrSetM st.1 (dpIdx pMax Wmax twoT k (p' + 1) W twoTau) best).ret,
       (arrSetM st.2 (dpIdx pMax Wmax twoT k (p' + 1) W twoTau) take).ret) := by
  dsimp only [dpFillFastCellM]
  simp only [TimeM.ret_bind, dpIdxM_ret, leM_ret, Bool.and_eq_true, decide_eq_true_eq]
  by_cases h1 : p' + 1 ≤ W <;> by_cases h2 : scaleWeight lam (p' + 1) ≤ twoTau
  · simp only [h1, h2, and_self, ↓reduceIte, hk, hp', ↓reduceDIte,
      TimeM.ret_bind, TimeM.ret_pure, subM_ret, dpIdxM_ret, maxOptM_ret]
  · simp only [h1, h2, and_false, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure,
      dpIdxM_ret, maxOptM_ret]
  · simp only [h1, h2, false_and, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure,
      dpIdxM_ret, maxOptM_ret]
  · simp only [h1, h2, and_self, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure,
      dpIdxM_ret, maxOptM_ret]

theorem dpFillJLoopM_ret_eq {P K : ℕ} (cap : Fin P → Fin K → ℕ)
    (demand : Fin K → ℕ) (lam pMax Wmax twoT : ℕ) (hpMax : pMax ≤ P) :
    (dpFillJLoopM cap demand lam pMax Wmax twoT hpMax).ret =
      (forNatM K ((mkArrayM (dpTableSize K pMax Wmax twoT) (none : Option ℕ)).ret,
          (mkArrayM (dpTableSize K pMax Wmax twoT) (none : Option ℕ)).ret)
        fun k stK ↦ dpFillJLoopKStepM cap demand lam pMax Wmax twoT hpMax k stK).ret :=
  rfl

theorem dpFillJLoopKStepM_ret {P K : ℕ} (cap : Fin P → Fin K → ℕ)
    (demand : Fin K → ℕ) (lam pMax Wmax twoT : ℕ) (hpMax : pMax ≤ P) (k : ℕ)
    (st : Array (Option ℕ) × Array (Option ℕ)) :
    (dpFillJLoopKStepM cap demand lam pMax Wmax twoT hpMax k st).ret =
      (forNatM pMax ((dpFillBasePM demand pMax Wmax twoT k st.1).ret, st.2)
        fun p' stP ↦ dpFillJLoopPStepM cap lam pMax Wmax twoT hpMax k p' stP).ret :=
  rfl

theorem dpFillJLoopPStepM_ret {P K : ℕ} (cap : Fin P → Fin K → ℕ)
    (lam pMax Wmax twoT : ℕ) (hpMax : pMax ≤ P) (k p' : ℕ)
    (st : Array (Option ℕ) × Array (Option ℕ)) :
    (dpFillJLoopPStepM cap lam pMax Wmax twoT hpMax k p' st).ret =
      (forNatM (Wmax + 1) st fun W stW ↦
        dpFillJLoopWStepM cap pMax Wmax twoT hpMax k p'
          (scaleWeight lam (p' + 1)) (p' + 1) W stW).ret :=
  rfl

theorem dpFillJLoopWStepM_ret {P K : ℕ} (cap : Fin P → Fin K → ℕ)
    (pMax Wmax twoT : ℕ) (hpMax : pMax ≤ P) (k p' w p W : ℕ)
    (st : Array (Option ℕ) × Array (Option ℕ)) :
    (dpFillJLoopWStepM cap pMax Wmax twoT hpMax k p' w p W st).ret =
      (forNatM (twoT + 1) st fun twoTau stT ↦
        dpFillJLoopCellM cap pMax Wmax twoT hpMax k p' w p W twoTau stT).ret :=
  rfl

theorem dpFillJLoopCellM_ret {P K : ℕ} (cap : Fin P → Fin K → ℕ)
    (lam pMax Wmax twoT : ℕ) (hpMax : pMax ≤ P)
    {k : ℕ} (hk : k < K) {p' : ℕ} (hp' : p' < pMax) (W twoTau : ℕ)
    (st : Array (Option ℕ) × Array (Option ℕ)) :
    (dpFillJLoopCellM cap pMax Wmax twoT hpMax k p' (scaleWeight lam (p' + 1)) (p' + 1) W twoTau
        st).ret =
      let q : Fin P := ⟨p', lt_of_lt_of_le hp' hpMax⟩
      let w := scaleWeight lam (p' + 1)
      let best := (forNatM (W / (p' + 1) + 1) ((none : Option ℕ), (none : Option ℕ))
        fun j (bestVal, bestJ) ↦
          if j * w ≤ twoTau then
            let prevVal :=
              (arrGetM st.1 (dpIdx pMax Wmax twoT k p' (W - j * (p' + 1)) (twoTau - j * w))).ret
            let cand := prevVal.map (· + j * cap q ⟨k, hk⟩)
            let nextVal := maxOpt bestVal cand
            let nextJ :=
              match bestVal, cand with
              | _, none => bestJ
              | none, some _ => some j
              | some u, some v => if u < v then some j else bestJ
            ⟨(nextVal, nextJ), 0⟩
          else
            ⟨(bestVal, bestJ), 0⟩).ret
      ((arrSetM st.1 (dpIdx pMax Wmax twoT k (p' + 1) W twoTau) best.1).ret,
       (arrSetM st.2 (dpIdx pMax Wmax twoT k (p' + 1) W twoTau) best.2).ret) := by
  dsimp only [dpFillJLoopCellM]
  simp only [TimeM.ret_bind, TimeM.ret_pure, divM_ret, addM_ret, dpIdxM_ret]
  have hfn :
      (forNatM (W / (p' + 1) + 1) (none, none)
          (dpFillJLoopInnerM cap pMax Wmax twoT hpMax k p'
            (scaleWeight lam (p' + 1)) (p' + 1) W twoTau st.1)).ret =
        (forNatM (W / (p' + 1) + 1) ((none : Option ℕ), (none : Option ℕ))
          fun j (bestVal, bestJ) ↦
            if j * scaleWeight lam (p' + 1) ≤ twoTau then
              let prevVal :=
                (arrGetM st.1 (dpIdx pMax Wmax twoT k p' (W - j * (p' + 1))
                  (twoTau - j * scaleWeight lam (p' + 1)))).ret
              let cand := prevVal.map (· + j * cap ⟨p', lt_of_lt_of_le hp' hpMax⟩ ⟨k, hk⟩)
              let nextVal := maxOpt bestVal cand
              let nextJ :=
                match bestVal, cand with
                | _, none => bestJ
                | none, some _ => some j
                | some u, some v => if u < v then some j else bestJ
              ⟨(nextVal, nextJ), 0⟩
            else
              ⟨(bestVal, bestJ), 0⟩).ret := by
    refine forNatM_ret_congr (W / (p' + 1) + 1) (none, none) _ _ fun j _ ⟨bestVal, bestJ⟩ ↦ ?_
    dsimp only [dpFillJLoopInnerM]
    simp only [TimeM.ret_bind, mulM_ret, leM_ret, decide_eq_true_eq]
    split_ifs with hsc
    · simp only [TimeM.ret_bind, TimeM.ret_pure, mulM_ret, subM_ret, dpIdxM_ret, maxOptM_ret]
    · rfl
  rw [hfn]

theorem dpRecoverJLoopM_ret_eq (P K : ℕ) (lam pMax Wmax twoT : ℕ)
    (packArr : Array (Option ℕ)) (wInit twoTInit : ℕ) :
    (dpRecoverJLoopM P K lam pMax Wmax twoT packArr wInit twoTInit).ret =
      packingOfArray pMax
        (whileFuelM (K * (pMax + 1) + 1)
          (pMax, K - 1, wInit, twoTInit, (mkArrayM (pMax * K) 0).ret)
          (dpRecoverJLoopStepM K lam pMax Wmax twoT packArr)).ret.2.2.2.2 :=
  rfl

theorem dpRecoverJLoopStepM_ret_zero_zero (K lam pMax Wmax twoT : ℕ)
    (packArr : Array (Option ℕ)) (W twoTau : ℕ) (sol : Array ℕ) :
    (dpRecoverJLoopStepM K lam pMax Wmax twoT packArr (0, 0, W, twoTau, sol)).ret = none := rfl

theorem dpRecoverJLoopStepM_ret_zero_succ (K lam pMax Wmax twoT : ℕ)
    (packArr : Array (Option ℕ)) (k' W twoTau : ℕ) (sol : Array ℕ) :
    (dpRecoverJLoopStepM K lam pMax Wmax twoT packArr (0, k' + 1, W, twoTau, sol)).ret =
      some (pMax, k', W, twoTau, sol) := rfl

theorem dpRecoverJLoopStepM_ret_succ (K lam pMax Wmax twoT : ℕ)
    (packArr : Array (Option ℕ)) (p' k W twoTau : ℕ) (sol : Array ℕ) :
    (dpRecoverJLoopStepM K lam pMax Wmax twoT packArr (p' + 1, k, W, twoTau, sol)).ret =
      match (arrGetM packArr (dpIdx pMax Wmax twoT k (p' + 1) W twoTau)).ret with
      | none => none
      | some j =>
        some (p', k, W - j * (p' + 1), twoTau - j * scaleWeight lam (p' + 1),
          (arrSetM sol (p' * K + k) ((arrGetM sol (p' * K + k)).ret + j)).ret) := by
  dsimp only [dpRecoverJLoopStepM]
  simp only [TimeM.ret_bind, dpIdxM_ret]
  cases (arrGetM packArr (dpIdx pMax Wmax twoT k (p' + 1) W twoTau)).ret with
  | none => rfl
  | some j => rfl

theorem dpRecoverFastM_ret_eq (P K : ℕ) (lam pMax Wmax twoT : ℕ)
    (takeArr : Array Bool) (wInit twoTInit : ℕ) :
    (dpRecoverFastM P K lam pMax Wmax twoT takeArr wInit twoTInit).ret =
      packingOfArray pMax
        (whileFuelM (K * (pMax + 1) + Wmax + 1)
          (pMax, K - 1, wInit, twoTInit, (mkArrayM (pMax * K) 0).ret)
          (dpRecoverFastStepM K lam pMax Wmax twoT takeArr)).ret.2.2.2.2 := rfl

theorem dpRecoverFastStepM_ret_zero_zero (K lam pMax Wmax twoT : ℕ)
    (takeArr : Array Bool) (W twoTau : ℕ) (sol : Array ℕ) :
    (dpRecoverFastStepM K lam pMax Wmax twoT takeArr (0, 0, W, twoTau, sol)).ret = none := rfl

theorem dpRecoverFastStepM_ret_zero_succ (K lam pMax Wmax twoT : ℕ)
    (takeArr : Array Bool) (k' W twoTau : ℕ) (sol : Array ℕ) :
    (dpRecoverFastStepM K lam pMax Wmax twoT takeArr (0, k' + 1, W, twoTau, sol)).ret =
      some (pMax, k', W, twoTau, sol) := rfl

theorem dpRecoverFastStepM_ret_succ (K lam pMax Wmax twoT : ℕ)
    (takeArr : Array Bool) (p' k W twoTau : ℕ) (sol : Array ℕ) :
    (dpRecoverFastStepM K lam pMax Wmax twoT takeArr (p' + 1, k, W, twoTau, sol)).ret =
      if (arrGetM takeArr (dpIdx pMax Wmax twoT k (p' + 1) W twoTau)).ret &&
          decide (p' + 1 ≤ W) then
        some (p' + 1, k, W - (p' + 1), twoTau - scaleWeight lam (p' + 1),
          (arrSetM sol (p' * K + k) ((arrGetM sol (p' * K + k)).ret + 1)).ret)
      else
        some (p', k, W, twoTau, sol) := by
  dsimp only [dpRecoverFastStepM]
  simp only [TimeM.ret_bind, dpIdxM_ret]
  cases (arrGetM takeArr (dpIdx pMax Wmax twoT k (p' + 1) W twoTau)).ret with
  | false => rfl
  | true =>
    simp only [Bool.true_and, ↓reduceIte, TimeM.ret_bind, leM_ret]
    by_cases hle : p' + 1 ≤ W
    · simp only [hle, decide_true, ↓reduceIte]; rfl
    · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte]; rfl

end Papers.arxiv_2401_00419
