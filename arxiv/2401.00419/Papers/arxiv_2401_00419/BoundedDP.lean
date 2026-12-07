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

public import CslibFrontier.Foundations.Analysis.Asymptotics.CostBound
public import Papers.arxiv_2401_00419.DPTable
public import Papers.arxiv_2401_00419.DPSpecs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounded Single-Period Dynamic Programming (`Bot-ProgDyn`)

This module formalizes Section 5.2 (`subsec:dp`) of Bergé, Chaikovskaia, Gayon, and Quilliot,
*Approximation algorithms for Job Scheduling with reconfigurable resources* (`arXiv:2401.00419`),
connecting the executable `TimeM ℕ` DP engines (`dpFillFastM`, `dpFillJLoopM`, `dpRecoverFastM`,
`dpRecoverJLoopM`) to `dpTable`/`dpRecover` (`DPTable`) and establishing Theorem 6
(`th:dp_lambda`).

## Main definitions

* `botProgDynJLoopM`, `botProgDynFastM`, `botProgDyn`: executable step-counted `TimeM ℕ`
  implementations of repaired `Bot-ProgDyn` (`algo:progdyn`) for both the paper's `j`-loop
  recurrence (`O(λ³ T³ K)`) and the equivalent `O(1)`-transition unbounded-knapsack recurrence
  (`O(λ² T² K)`).

## Main results

* `dpFillFastM_spec`, `dpFillJLoopM_spec`, `dpRecoverFastM_spec`, `dpRecoverJLoopM_spec`:
  soundness/completeness of the `Array`-backed `TimeM ℕ` DP engines against `dpTable`.
* `botProgDyn_spec`, `botProgDynFastM_spec`, `botProgDynJLoopM_spec`,
  `botProgDyn_jLoop_cost_isBigO`, `botProgDyn_fast_cost_isBigO`: Theorem 6
  (`th:dp_lambda`, `main.tex:688-698`).
* `literal_algo1_not_optimal`: compiling counterexample showing that returning
  `Recover(λ, K, λT, T)` directly (literal `algo:progdyn`, `main.tex:677-681`) can return a
  non-minimum-volume packing violating `IsOptMultiBot1P` and `vol(π) ≤ vol(π*)`.
-/

public section

namespace Papers.arxiv_2401_00419

open Cslib.Algorithms.Lean Finset



private theorem dpBase_eq_dpTable {P K : ℕ} (cap : Fin P → Fin K → ℕ)
    (demand : Fin K → ℕ) (lam pMax Wmax twoT : ℕ) (hpEq : pMax = min P lam)
    (arr : Array (Option ℕ)) {k : ℕ}
    (hk : k < K) (W : ℕ) (hW : W ≤ Wmax) (t : ℕ) (ht : t ≤ twoT)
    (hcell : (arrGetM arr (dpIdx pMax Wmax twoT k 0 W t)).ret =
      match k with
      | 0 => some 0
      | k' + 1 =>
        if hk' : k' < K then
          if optGe (arrGetM arr (dpIdx pMax Wmax twoT k' pMax W t)).ret (demand ⟨k', hk'⟩)
          then some 0 else none
        else none)
    (ihk : ∀ (k' : ℕ) (hk' : k' < K) (W : ℕ), W ≤ Wmax → ∀ t ≤ twoT,
      k' < k → (arrGetM arr (dpIdx pMax Wmax twoT k' pMax W t)).ret =
        dpTable cap demand lam pMax ⟨k', hk'⟩ W t) :
    (arrGetM arr (dpIdx pMax Wmax twoT k 0 W t)).ret =
      dpTable cap demand lam 0 ⟨k, hk⟩ W t := by
  cases k with
  | zero => rw [hcell, dpTable_zero_zero]
  | succ k' =>
    have hk' : k' < K := Nat.lt_of_succ_lt hk
    rw [hcell, dpTable_zero_succ]
    simp only [hk', ↓reduceDIte]
    rw [ihk k' hk' W hW t ht (Nat.lt_succ_self k'), hpEq]

/-- Specification of `dpFillFastM` against the mathematical `dpTable` recurrence. -/
theorem dpFillFastM_spec {P K : ℕ} (cap : Fin P → Fin K → ℕ) (demand : Fin K → ℕ)
    (lam pMax Wmax twoT : ℕ) (hpMaxLe : pMax ≤ P) (hpEq : pMax = min P lam) :
    let res := (dpFillFastM cap demand lam pMax Wmax twoT hpMaxLe).ret
    res.1.size = dpTableSize K pMax Wmax twoT ∧
    res.2.size = dpTableSize K pMax Wmax twoT ∧
    (∀ (k : ℕ) (hk : k < K) (p : ℕ), p ≤ pMax → ∀ W ≤ Wmax, ∀ t ≤ twoT,
      (arrGetM res.1 (dpIdx pMax Wmax twoT k p W t)).ret =
        dpTable cap demand lam p ⟨k, hk⟩ W t) ∧
    (∀ (k : ℕ) (hk : k < K) (p' : ℕ) (hp' : p' < pMax) (W : ℕ), W ≤ Wmax →
      ∀ t ≤ twoT, ∀ v,
        dpTable cap demand lam (p' + 1) ⟨k, hk⟩ W t = some v →
          if (arrGetM res.2 (dpIdx pMax Wmax twoT k (p' + 1) W t)).ret &&
              decide (p' + 1 ≤ W) then
            p' + 1 ≤ W ∧ scaleWeight lam (p' + 1) ≤ t ∧
            ∃ vPrev,
              dpTable cap demand lam (p' + 1) ⟨k, hk⟩
                (W - (p' + 1)) (t - scaleWeight lam (p' + 1)) = some vPrev ∧
              v = vPrev + cap ⟨p', lt_of_lt_of_le hp' hpMaxLe⟩ ⟨k, hk⟩
          else
            dpTable cap demand lam p' ⟨k, hk⟩ W t = some v) := by
  have hArr := dpFillFastM_spec_arr cap demand lam pMax Wmax twoT hpMaxLe
  dsimp only at hArr ⊢
  rcases hArr with ⟨hsz1, hsz2, hBase, hStep⟩
  have hCell : ∀ (k : ℕ) (hk : k < K) (p : ℕ), p ≤ pMax → ∀ W ≤ Wmax, ∀ t ≤ twoT,
      (arrGetM (dpFillFastM cap demand lam pMax Wmax twoT hpMaxLe).ret.1
        (dpIdx pMax Wmax twoT k p W t)).ret = dpTable cap demand lam p ⟨k, hk⟩ W t := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ihk =>
      intro hk p
      induction p with
      | zero =>
        intro _ W hW t ht
        exact dpBase_eq_dpTable cap demand lam pMax Wmax twoT hpEq _
          hk W hW t ht (hBase k hk W hW t ht)
          (fun k' hk' W' hW' t' ht' hkLt ↦ ihk k' hkLt hk' pMax le_rfl W' hW' t' ht')
      | succ p' ihp =>
        intro hp W
        induction W using Nat.strong_induction_on with
        | ind W ihW =>
          intro hW t ht
          have hp' : p' < pMax := hp
          have hplt : p' < min P lam := hpEq ▸ hp'
          have hSt := (hStep k hk p' hp' W hW t ht).1
          rw [hSt, dpTable_succ_lt cap demand lam hplt]
          congr 1
          · exact ihp (Nat.le_of_lt hp') W hW t ht
          · split_ifs with hcond
            · have hsub := ihW (W - (p' + 1)) (by omega) (by omega)
                (t - scaleWeight lam (p' + 1)) (by omega)
              rw [hsub]
            · rfl
  refine ⟨hsz1, hsz2, hCell, fun k hk p' hp' W hW t ht v hv ↦ ?_⟩
  have hSt := hStep k hk p' hp' W hW t ht
  have hcell1 : (arrGetM (dpFillFastM cap demand lam pMax Wmax twoT hpMaxLe).ret.1
      (dpIdx pMax Wmax twoT k (p' + 1) W t)).ret = some v := by
    rw [hCell k hk (p' + 1) hp' W hW t ht]; exact hv
  have hwo : (arrGetM (dpFillFastM cap demand lam pMax Wmax twoT hpMaxLe).ret.1
      (dpIdx pMax Wmax twoT k p' W t)).ret = dpTable cap demand lam p' ⟨k, hk⟩ W t :=
    hCell k hk p' (Nat.le_of_lt hp') W hW t ht
  rw [hSt.1] at hcell1
  rw [hSt.2]
  set without := (arrGetM (dpFillFastM cap demand lam pMax Wmax twoT hpMaxLe).ret.1
    (dpIdx pMax Wmax twoT k p' W t)).ret
  set withOne := if p' + 1 ≤ W ∧ scaleWeight lam (p' + 1) ≤ t then
    ((arrGetM (dpFillFastM cap demand lam pMax Wmax twoT hpMaxLe).ret.1
      (dpIdx pMax Wmax twoT k (p' + 1) (W - (p' + 1))
        (t - scaleWeight lam (p' + 1)))).ret).map
      (· + cap ⟨p', lt_of_lt_of_le hp' hpMaxLe⟩ ⟨k, hk⟩) else none
  cases hwo_val : without with
  | none =>
    cases hwi_val : withOne with
    | none => rw [hwo_val, hwi_val, maxOpt_none_left] at hcell1; cases hcell1
    | some v1 =>
      rw [hwo_val, hwi_val, maxOpt_none_left] at hcell1
      simp only [Option.some.injEq] at hcell1
      subst hcell1
      dsimp only [withOne] at hwi_val
      split_ifs at hwi_val with hc
      · cases hprev : (arrGetM (dpFillFastM cap demand lam pMax Wmax twoT hpMaxLe).ret.1
            (dpIdx pMax Wmax twoT k (p' + 1) (W - (p' + 1))
              (t - scaleWeight lam (p' + 1)))).ret with
        | none => rw [hprev] at hwi_val; simp at hwi_val
        | some u =>
          rw [hprev] at hwi_val
          simp only [Option.map_some, Option.some.injEq] at hwi_val
          have hprevEq := hCell k hk (p' + 1) hp' (W - (p' + 1)) (by omega)
            (t - scaleWeight lam (p' + 1)) (by omega)
          have hdt : decide (p' + 1 ≤ W) = true := decide_eq_true hc.1
          simp only [hdt, Bool.true_and, ↓reduceIte]
          exact ⟨hc.1, hc.2, u, hprevEq ▸ hprev, hwi_val.symm⟩
  | some u0 =>
    cases hwi_val : withOne with
    | none =>
      rw [hwo_val, hwi_val, maxOpt_none_right] at hcell1
      simp only [Option.some.injEq] at hcell1
      subst hcell1
      simpa [← hwo] using hwo_val
    | some u1 =>
      rw [hwo_val, hwi_val, maxOpt_some_some] at hcell1
      simp only [Option.some.injEq] at hcell1
      by_cases hlt : u0 < u1
      · simp only [hlt, decide_true, Bool.true_and]
        dsimp only [withOne] at hwi_val
        split_ifs at hwi_val with hc
        · have hdt : decide (p' + 1 ≤ W) = true := decide_eq_true hc.1
          simp only [hdt, ↓reduceIte]
          cases hprev : (arrGetM (dpFillFastM cap demand lam pMax Wmax twoT hpMaxLe).ret.1
              (dpIdx pMax Wmax twoT k (p' + 1) (W - (p' + 1))
                (t - scaleWeight lam (p' + 1)))).ret with
          | none => rw [hprev] at hwi_val; simp at hwi_val
          | some u =>
            rw [hprev] at hwi_val
            simp only [Option.map_some, Option.some.injEq] at hwi_val
            have hprevEq := hCell k hk (p' + 1) hp' (W - (p' + 1)) (by omega)
              (t - scaleWeight lam (p' + 1)) (by omega)
            have hvEq : v = u1 := by rw [← hcell1, max_eq_right hlt.le]
            exact ⟨hc.1, hc.2, u, hprevEq ▸ hprev, hvEq ▸ hwi_val.symm⟩
      · have hle : u1 ≤ u0 := not_lt.mp hlt
        have hfalse : decide (u0 < u1) = false := decide_eq_false hlt
        simp only [hfalse, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        rw [max_eq_left hle] at hcell1
        simpa [← hwo, hcell1] using hwo_val

/-- Specification of `dpFillJLoopM` against the mathematical `dpTable` recurrence. -/
theorem dpFillJLoopM_spec {P K : ℕ} (cap : Fin P → Fin K → ℕ) (demand : Fin K → ℕ)
    (lam pMax Wmax twoT : ℕ) (hpMaxLe : pMax ≤ P) (hpEq : pMax = min P lam) :
    let res := (dpFillJLoopM cap demand lam pMax Wmax twoT hpMaxLe).ret
    res.1.size = dpTableSize K pMax Wmax twoT ∧
    res.2.size = dpTableSize K pMax Wmax twoT ∧
    (∀ (k : ℕ) (hk : k < K) (p : ℕ), p ≤ pMax → ∀ W ≤ Wmax, ∀ t ≤ twoT,
      (arrGetM res.1 (dpIdx pMax Wmax twoT k p W t)).ret =
        dpTable cap demand lam p ⟨k, hk⟩ W t) ∧
    (∀ (k : ℕ) (hk : k < K) (p' : ℕ) (hp' : p' < pMax) (W : ℕ), W ≤ Wmax →
      ∀ t ≤ twoT, ∀ v,
        dpTable cap demand lam (p' + 1) ⟨k, hk⟩ W t = some v →
          ∃ j ≤ W / (p' + 1),
            (arrGetM res.2 (dpIdx pMax Wmax twoT k (p' + 1) W t)).ret = some j ∧
            j * scaleWeight lam (p' + 1) ≤ t ∧
            ∃ vPrev,
              dpTable cap demand lam p' ⟨k, hk⟩
                (W - j * (p' + 1)) (t - j * scaleWeight lam (p' + 1)) = some vPrev ∧
              v = vPrev + j * cap ⟨p', lt_of_lt_of_le hp' hpMaxLe⟩ ⟨k, hk⟩) := by
  have hArr := dpFillJLoopM_spec_arr cap demand lam pMax Wmax twoT hpMaxLe
  dsimp only at hArr ⊢
  rcases hArr with ⟨hsz1, hsz2, hBase, hStep⟩
  have hCell : ∀ (k : ℕ) (hk : k < K) (p : ℕ), p ≤ pMax → ∀ W ≤ Wmax, ∀ t ≤ twoT,
      (arrGetM (dpFillJLoopM cap demand lam pMax Wmax twoT hpMaxLe).ret.1
        (dpIdx pMax Wmax twoT k p W t)).ret = dpTable cap demand lam p ⟨k, hk⟩ W t := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ihk =>
      intro hk p
      induction p with
      | zero =>
        intro _ W hW t ht
        exact dpBase_eq_dpTable cap demand lam pMax Wmax twoT hpEq _
          hk W hW t ht (hBase k hk W hW t ht)
          (fun k' hk' W' hW' t' ht' hkLt ↦ ihk k' hkLt hk' pMax le_rfl W' hW' t' ht')
      | succ p' ihp =>
        intro hp W hW t ht
        have hp' : p' < pMax := hp
        have hplt : p' < min P lam := hpEq ▸ hp'
        rw [(hStep k hk p' hp' W hW t ht).1, dpTable_eq_jLoop cap demand lam hplt ⟨k, hk⟩ W t]
        congr 1
        funext acc j
        split_ifs with hjw
        · have hsub := ihp (Nat.le_of_lt hp') (W - j * (p' + 1)) (by omega)
            (t - j * scaleWeight lam (p' + 1)) (by omega)
          rw [hsub]
        · rfl
  refine ⟨hsz1, hsz2, hCell, fun k hk p' hp' W hW t ht v hv ↦ ?_⟩
  have hvArr : (arrGetM (dpFillJLoopM cap demand lam pMax Wmax twoT hpMaxLe).ret.1
      (dpIdx pMax Wmax twoT k (p' + 1) W t)).ret = some v := by
    rw [hCell k hk (p' + 1) hp' W hW t ht]; exact hv
  obtain ⟨j, hjDiv, hPack, hjSc, vPrev, hvPrev, hvv⟩ :=
    (hStep k hk p' hp' W hW t ht).2 v hvArr
  refine ⟨j, hjDiv, hPack, hjSc, vPrev, ?_, hvv⟩
  rw [← hCell k hk p' (Nat.le_of_lt hp') (W - j * (p' + 1)) (by omega)
    (t - j * scaleWeight lam (p' + 1)) (by omega)]
  exact hvPrev

private def dpFinTable {P K : ℕ} (cap : Fin P → Fin K → ℕ) (demand : Fin K → ℕ) (lam : ℕ)
    (p k W t : ℕ) : Option ℕ :=
  if hk : k < K then dpTable cap demand lam p ⟨k, hk⟩ W t else none

private theorem dpFinTable_base_ok {P K : ℕ} (cap : Fin P → Fin K → ℕ) (demand : Fin K → ℕ)
    (lam pMax Wmax twoT : ℕ) (hpEq : pMax = min P lam) :
    (∀ W ≤ Wmax, ∀ t ≤ twoT, ∀ v, dpFinTable cap demand lam 0 0 W t = some v → v = 0) ∧
    (∀ (k' : ℕ) (hk' : k' + 1 < K) (W : ℕ), W ≤ Wmax → ∀ t ≤ twoT,
      ∀ v, dpFinTable cap demand lam 0 (k' + 1) W t = some v →
        v = 0 ∧ ∃ vPrev, dpFinTable cap demand lam pMax k' W t = some vPrev ∧
          demand ⟨k', Nat.lt_of_succ_lt hk'⟩ ≤ vPrev) := by
  refine ⟨fun W _ t _ v hv ↦ ?_, fun k' hk' W _ t _ v hv ↦ ?_⟩
  · by_cases hK : 0 < K
    · simp only [dpFinTable, hK, ↓reduceDIte] at hv
      rw [dpTable_zero_zero] at hv
      exact (Option.some.inj hv).symm
    · simp [dpFinTable, hK] at hv
  · simp only [dpFinTable, hk', ↓reduceDIte] at hv
    rw [dpTable_zero_succ] at hv
    split_ifs at hv with hge
    · simp only [Option.some.injEq] at hv
      subst hv
      obtain ⟨vPrev, hvPrev, hdem⟩ := (optGe_eq_true_iff _ _).mp hge
      refine ⟨rfl, vPrev, ?_, hdem⟩
      simp only [dpFinTable, Nat.lt_of_succ_lt hk', ↓reduceDIte, hpEq]
      exact hvPrev

private theorem partialPackingValid_of_recPost {P K : ℕ} (hK : 0 < K)
    (cap : Fin P → Fin K → ℕ) (demand : Fin K → ℕ)
    (lam pMax wInit twoTInit vInit : ℕ) (hpEq : pMax = min P lam) {π : Packing P K}
    (hpost : (∀ (q : Fin P) (k' : Fin K), pMax ≤ q.val → π q k' = 0) ∧
      (∀ k' : Fin K, k'.val < K - 1 → demand k' ≤ ∑ q : Fin P, cap q k' * π q k') ∧
      (∑ q : Fin P, cap q ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ *
        π q ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ = vInit) ∧
      packingVolume π ≤ wInit ∧ twiceScale lam π ≤ twoTInit) :
    let kLast : Fin K := ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩
    PartialPackingValid cap demand lam pMax kLast wInit twoTInit π ∧
      jobProduction cap kLast π = vInit := by
  rcases hpost with ⟨hge, hdem, hlast, hvol, hsc⟩
  refine ⟨⟨fun q k' hk' ↦ ?_, fun q hq ↦ hge q _ hq, fun q k' hq ↦ ?_,
    fun k' hk' ↦ hdem k' hk', hvol, hsc⟩, hlast⟩
  · dsimp only at hk'; have := k'.isLt; omega
  · have : pMax ≤ q.val := by rw [hpEq]; exact le_trans (Nat.min_le_right P lam) (by omega)
    exact hge q k' this

/-- Specification of `dpRecoverFastM` against `PartialPackingValid` and `jobProduction`. -/
theorem dpRecoverFastM_spec {P K : ℕ} (hK : 0 < K) (cap : Fin P → Fin K → ℕ)
    (demand : Fin K → ℕ) (lam pMax Wmax twoT : ℕ) (hpMaxLe : pMax ≤ P) (hpEq : pMax = min P lam)
    (takeArr : Array Bool) (wInit twoTInit vInit : ℕ)
    (hwInit : wInit ≤ Wmax) (htInit : twoTInit ≤ twoT)
    (htab : dpTable cap demand lam pMax ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ wInit twoTInit =
      some vInit)
    (hstep : ∀ (k : ℕ) (hk : k < K) (p' : ℕ) (hp' : p' < pMax) (W : ℕ), W ≤ Wmax →
      ∀ t ≤ twoT, ∀ v,
        dpTable cap demand lam (p' + 1) ⟨k, hk⟩ W t = some v →
          if (arrGetM takeArr (dpIdx pMax Wmax twoT k (p' + 1) W t)).ret &&
              decide (p' + 1 ≤ W) then
            p' + 1 ≤ W ∧ scaleWeight lam (p' + 1) ≤ t ∧
            ∃ vPrev,
              dpTable cap demand lam (p' + 1) ⟨k, hk⟩
                (W - (p' + 1)) (t - scaleWeight lam (p' + 1)) = some vPrev ∧
              v = vPrev + cap ⟨p', lt_of_lt_of_le hp' hpMaxLe⟩ ⟨k, hk⟩
          else
            dpTable cap demand lam p' ⟨k, hk⟩ W t = some v) :
    let kLast : Fin K := ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩
    let π := (dpRecoverFastM P K lam pMax Wmax twoT takeArr wInit twoTInit).ret
    PartialPackingValid cap demand lam pMax kLast wInit twoTInit π ∧
      jobProduction cap kLast π = vInit := by
  have hb := dpFinTable_base_ok cap demand lam pMax Wmax twoT hpEq
  refine partialPackingValid_of_recPost hK cap demand lam pMax wInit twoTInit vInit hpEq ?_
  refine dpRecoverFastM_spec_raw hK cap demand lam pMax Wmax twoT hpMaxLe
    (dpFinTable cap demand lam) takeArr wInit twoTInit vInit hwInit htInit ?_ hb.1 hb.2 ?_
  · simp only [dpFinTable, Nat.sub_lt hK Nat.one_pos, ↓reduceDIte]; exact htab
  · intro k hk p' hp' W hW t ht v hv
    simp only [dpFinTable, hk, ↓reduceDIte] at hv ⊢
    exact hstep k hk p' hp' W hW t ht v hv

/-- Specification of `dpRecoverJLoopM` against `PartialPackingValid` and `jobProduction`. -/
theorem dpRecoverJLoopM_spec {P K : ℕ} (hK : 0 < K) (cap : Fin P → Fin K → ℕ)
    (demand : Fin K → ℕ) (lam pMax Wmax twoT : ℕ) (hpMaxLe : pMax ≤ P) (hpEq : pMax = min P lam)
    (packArr : Array (Option ℕ)) (wInit twoTInit vInit : ℕ)
    (hwInit : wInit ≤ Wmax) (htInit : twoTInit ≤ twoT)
    (htab : dpTable cap demand lam pMax ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩ wInit twoTInit =
      some vInit)
    (hstep : ∀ (k : ℕ) (hk : k < K) (p' : ℕ) (hp' : p' < pMax) (W : ℕ), W ≤ Wmax →
      ∀ t ≤ twoT, ∀ v,
        dpTable cap demand lam (p' + 1) ⟨k, hk⟩ W t = some v →
          ∃ j ≤ W / (p' + 1),
            (arrGetM packArr (dpIdx pMax Wmax twoT k (p' + 1) W t)).ret = some j ∧
            j * scaleWeight lam (p' + 1) ≤ t ∧
            ∃ vPrev,
              dpTable cap demand lam p' ⟨k, hk⟩
                (W - j * (p' + 1)) (t - j * scaleWeight lam (p' + 1)) = some vPrev ∧
              v = vPrev + j * cap ⟨p', lt_of_lt_of_le hp' hpMaxLe⟩ ⟨k, hk⟩) :
    let kLast : Fin K := ⟨K - 1, Nat.sub_lt hK Nat.one_pos⟩
    let π := (dpRecoverJLoopM P K lam pMax Wmax twoT packArr wInit twoTInit).ret
    PartialPackingValid cap demand lam pMax kLast wInit twoTInit π ∧
      jobProduction cap kLast π = vInit := by
  have hb := dpFinTable_base_ok cap demand lam pMax Wmax twoT hpEq
  refine partialPackingValid_of_recPost hK cap demand lam pMax wInit twoTInit vInit hpEq ?_
  refine dpRecoverJLoopM_spec_raw hK cap demand lam pMax Wmax twoT hpMaxLe
    (dpFinTable cap demand lam) packArr wInit twoTInit vInit hwInit htInit ?_ hb.1 hb.2 ?_
  · simp only [dpFinTable, Nat.sub_lt hK Nat.one_pos, ↓reduceDIte]; exact htab
  · intro k hk p' hp' W hW t ht v hv
    simp only [dpFinTable, hk, ↓reduceDIte] at hv ⊢
    exact hstep k hk p' hp' W hW t ht v hv

/-! ### Exact algorithm `Bot-ProgDyn` (Algorithm 1, repaired) and Theorem 6 (`th:dp_lambda`) -/

/-- Step-counted `O(1)`-transition `Bot-ProgDyn` (`algo:progdyn`) in `TimeM ℕ`. -/
@[expose] def botProgDynFastM (inst : MultiBotInstance) (lam : ℕ) :
    TimeM ℕ (Option (Packing inst.P inst.K)) := do
  let pMax := min inst.P lam
  let Wmax ← mulM lam inst.T
  let twoT ← mulM 2 inst.T
  let res ← dpFillFastM inst.cap inst.demand lam pMax Wmax twoT (Nat.min_le_left inst.P lam)
  let wOpt ← dpScanMinWM inst.hK inst.demand pMax Wmax twoT res.1
  match wOpt with
  | none => pure none
  | some wMin =>
    let π ← dpRecoverFastM inst.P inst.K lam pMax Wmax twoT res.2 wMin twoT
    pure (some π)

/-- Step-counted `j`-loop `Bot-ProgDyn` (`algo:progdyn` with `eq:table_rec`) in `TimeM ℕ`. -/
@[expose] def botProgDynJLoopM (inst : MultiBotInstance) (lam : ℕ) :
    TimeM ℕ (Option (Packing inst.P inst.K)) := do
  let pMax := min inst.P lam
  let Wmax ← mulM lam inst.T
  let twoT ← mulM 2 inst.T
  let res ← dpFillJLoopM inst.cap inst.demand lam pMax Wmax twoT (Nat.min_le_left inst.P lam)
  let wOpt ← dpScanMinWM inst.hK inst.demand pMax Wmax twoT res.1
  match wOpt with
  | none => pure none
  | some wMin =>
    let π ← dpRecoverJLoopM inst.P inst.K lam pMax Wmax twoT res.2 wMin twoT
    pure (some π)

/-- Exact repaired `Bot-ProgDyn` (`algo:progdyn`): scans `W = 0, ..., λT` for the smallest volume
`W` such that `Bool[min(P, λ), K, W, T] = true`, and recovers `π[min(P, λ), K, W, T]` (or returns
`none` if no such `W` exists). -/
@[expose] def botProgDyn (inst : MultiBotInstance) (lam : ℕ) :
    Option (Packing inst.P inst.K) :=
  (botProgDynFastM inst lam).ret

private theorem multiBot1PFeasible_iff_partial (inst : MultiBotInstance) (lam W : ℕ)
    (hW : W ≤ lam * inst.T) (π : Packing inst.P inst.K) :
    (MultiBot1PFeasible inst lam inst.T π ∧ packingVolume π ≤ W) ↔
      let kLast : Fin inst.K := ⟨inst.K - 1, Nat.sub_lt inst.hK Nat.one_pos⟩
      PartialPackingValid inst.cap inst.demand lam (min inst.P lam) kLast W (2 * inst.T) π ∧
        inst.demand kLast ≤ jobProduction inst.cap kLast π := by
  let kLast : Fin inst.K := ⟨inst.K - 1, Nat.sub_lt inst.hK Nat.one_pos⟩
  have hkLast : kLast.val = inst.K - 1 := rfl
  constructor
  · rintro ⟨⟨hdem, _, hmax, hscale⟩, hvolW⟩
    refine ⟨⟨?_, ?_, ?_, ?_, hvolW, ?_⟩, hdem kLast⟩
    · intro q k' hk'; have := k'.isLt; omega
    · intro q hq
      have hgt : lam < q.val + 1 := by omega
      exact (packingMax_le_iff π).mp hmax q kLast hgt
    · intro q k' hq
      exact (packingMax_le_iff π).mp hmax q k' hq
    · intro k' _; exact hdem k'
    · exact (packingScale_le_nat_iff lam π inst.T).mp hscale
  · rintro ⟨hval, hdemLast⟩
    refine ⟨⟨?_, hval.2.2.2.2.1.trans hW, ?_, ?_⟩, hval.2.2.2.2.1⟩
    · intro k'
      by_cases heq : k' = kLast
      · exact heq ▸ hdemLast
      · have hne : k'.val ≠ inst.K - 1 := fun h ↦ heq (Fin.ext h)
        have hlt : k'.val < kLast.val := by have := k'.isLt; omega
        exact hval.2.2.2.1 k' hlt
    · exact (packingMax_le_iff π).mpr fun p k' hp ↦ hval.2.2.1 p k' hp
    · exact (packingScale_le_nat_iff lam π inst.T).mpr hval.2.2.2.2.2

private theorem find?_range_lt_false (pred : ℕ → Bool) :
    ∀ (n m : ℕ), (List.range n).find? pred = some m → ∀ w < m, pred w = false := by
  intro n
  induction n with
  | zero => intro m hm; simp at hm
  | succ n ih =>
    intro m hm w hw
    rw [List.range_succ, List.find?_append] at hm
    cases hleft : (List.range n).find? pred with
    | some m' =>
      rw [hleft] at hm
      simp only [Option.some_or, Option.some.injEq] at hm
      exact ih m' hleft w (hm ▸ hw)
    | none =>
      rw [hleft, Option.none_or] at hm
      simp only [List.find?_cons] at hm
      cases hpn : pred n with
      | true =>
        rw [hpn] at hm
        simp only [Option.some.injEq] at hm
        subst hm
        exact Bool.eq_false_iff.mpr (List.find?_eq_none.mp hleft w (List.mem_range.mpr hw))
      | false =>
        rw [hpn] at hm
        simp at hm

private theorem botProgDynScan_spec (inst : MultiBotInstance) (lam : ℕ)
    (tableArr : Array (Option ℕ)) (recFn : ℕ → Packing inst.P inst.K)
    (htabEq : ∀ W ≤ lam * inst.T,
      (arrGetM tableArr (dpIdx (min inst.P lam) (lam * inst.T) (2 * inst.T)
        (inst.K - 1) (min inst.P lam) W (2 * inst.T))).ret =
        dpTable inst.cap inst.demand lam (min inst.P lam)
          ⟨inst.K - 1, Nat.sub_lt inst.hK Nat.one_pos⟩ W (2 * inst.T))
    (hrecOk : ∀ wMin ≤ lam * inst.T, ∀ v,
      dpTable inst.cap inst.demand lam (min inst.P lam)
        ⟨inst.K - 1, Nat.sub_lt inst.hK Nat.one_pos⟩ wMin (2 * inst.T) = some v →
      PartialPackingValid inst.cap inst.demand lam (min inst.P lam)
        ⟨inst.K - 1, Nat.sub_lt inst.hK Nat.one_pos⟩ wMin (2 * inst.T) (recFn wMin) ∧
        jobProduction inst.cap ⟨inst.K - 1, Nat.sub_lt inst.hK Nat.one_pos⟩ (recFn wMin) = v) :
    let wOpt := (dpScanMinWM inst.hK inst.demand (min inst.P lam) (lam * inst.T) (2 * inst.T)
      tableArr).ret
    let res : Option (Packing inst.P inst.K) := wOpt.map recFn
    ((∃ π, MultiBot1PFeasible inst lam inst.T π) ↔ res.isSome) ∧
    (∀ π, res = some π → IsOptMultiBot1P inst lam inst.T π) := by
  let pMax := min inst.P lam
  let kLast : Fin inst.K := ⟨inst.K - 1, Nat.sub_lt inst.hK Nat.one_pos⟩
  let pred : ℕ → Bool := fun W ↦ dpBool inst.cap inst.demand lam pMax kLast W (2 * inst.T)
  let scanPred : ℕ → Bool := fun W ↦
    optGe (arrGetM tableArr (dpIdx pMax (lam * inst.T) (2 * inst.T)
      kLast.val pMax W (2 * inst.T))).ret (inst.demand kLast)
  have hpred_congr : ∀ W ≤ lam * inst.T, scanPred W = pred W := by
    intro W hW
    simp only [scanPred, pred, dpBool_eq_optGe]
    rw [htabEq W hW]
  have hpred_iff : ∀ W ≤ lam * inst.T,
      pred W = true ↔ ∃ π, MultiBot1PFeasible inst lam inst.T π ∧ packingVolume π ≤ W := by
    intro W hW
    rw [(dpTable_spec inst.cap inst.demand lam le_rfl kLast W (2 * inst.T)).2.2]
    exact exists_congr fun π ↦ (multiBot1PFeasible_iff_partial inst lam W hW π).symm
  have hscan := dpScanMinWM_spec inst.hK inst.demand pMax (lam * inst.T) (2 * inst.T) tableArr
  dsimp only at hscan
  change (dpScanMinWM inst.hK inst.demand pMax (lam * inst.T) (2 * inst.T) tableArr).ret =
    (List.range (lam * inst.T + 1)).find? scanPred at hscan
  dsimp only
  rw [hscan]
  constructor
  · constructor
    · rintro ⟨π, hπ⟩
      have hpred : scanPred (packingVolume π) = true := by
        rw [hpred_congr _ hπ.2.1]
        exact (hpred_iff (packingVolume π) hπ.2.1).mpr ⟨π, hπ, le_rfl⟩
      have hmem : packingVolume π ∈ List.range (lam * inst.T + 1) :=
        List.mem_range.mpr (Nat.lt_succ_of_le hπ.2.1)
      cases hfind : (List.range (lam * inst.T + 1)).find? scanPred with
      | none => exact absurd (List.find?_eq_none.mp hfind _ hmem) (by simp [hpred])
      | some wMin => simp
    · intro hsome
      cases hfind : (List.range (lam * inst.T + 1)).find? scanPred with
      | none => rw [hfind] at hsome; simp at hsome
      | some wMin =>
        have hW : wMin ≤ lam * inst.T :=
          Nat.lt_succ_iff.mp (List.mem_range.mp (List.mem_of_find?_eq_some hfind))
        have hpw : pred wMin = true := by
          rw [← hpred_congr wMin hW]; exact List.find?_some hfind
        obtain ⟨π, hπ, _⟩ := (hpred_iff wMin hW).mp hpw
        exact ⟨π, hπ⟩
  · intro π hres
    cases hfind : (List.range (lam * inst.T + 1)).find? scanPred with
    | none => rw [hfind] at hres; simp at hres
    | some wMin =>
      rw [hfind] at hres
      simp only [Option.map_some, Option.some.injEq] at hres
      subst hres
      have hW : wMin ≤ lam * inst.T :=
        Nat.lt_succ_iff.mp (List.mem_range.mp (List.mem_of_find?_eq_some hfind))
      have hpw : pred wMin = true := by
        rw [← hpred_congr wMin hW]; exact List.find?_some hfind
      simp only [pred, dpBool_eq_optGe, optGe_eq_true_iff] at hpw
      obtain ⟨v, hv, hdv⟩ := hpw
      obtain ⟨hval, hprod⟩ := hrecOk wMin hW v hv
      have hfeas_vol :
          MultiBot1PFeasible inst lam inst.T (recFn wMin) ∧ packingVolume (recFn wMin) ≤ wMin :=
        (multiBot1PFeasible_iff_partial inst lam wMin hW _).mpr ⟨hval, hprod.symm ▸ hdv⟩
      refine ⟨hfeas_vol.1, fun π' hπ' ↦ ?_⟩
      have hwMin_le : wMin ≤ packingVolume π' := by
        by_contra hlt
        have hpred' : scanPred (packingVolume π') = true := by
          rw [hpred_congr _ hπ'.2.1]
          exact (hpred_iff (packingVolume π') hπ'.2.1).mpr ⟨π', hπ', le_rfl⟩
        have hfalse := find?_range_lt_false scanPred _ wMin hfind (packingVolume π')
          (Nat.lt_of_not_ge hlt)
        rw [hpred'] at hfalse
        cases hfalse
      exact hfeas_vol.2.trans hwMin_le

/-- **Theorem 6 (`th:dp_lambda`, fast executable correctness, `main.tex:688-698`)**:
`botProgDynFastM inst λ` returns `some π` iff `Multi_Bot_1P[λ, T]` is feasible, and in that case
`π` is an optimal solution of `Multi_Bot_1P[λ, T]`. -/
theorem botProgDynFastM_spec (inst : MultiBotInstance) (lam : ℕ) :
    ((∃ π, MultiBot1PFeasible inst lam inst.T π) ↔ (botProgDynFastM inst lam).ret.isSome) ∧
    (∀ π, (botProgDynFastM inst lam).ret = some π → IsOptMultiBot1P inst lam inst.T π) := by
  have hret : (botProgDynFastM inst lam).ret =
      ((dpScanMinWM inst.hK inst.demand (min inst.P lam) (lam * inst.T) (2 * inst.T)
        (dpFillFastM inst.cap inst.demand lam (min inst.P lam) (lam * inst.T) (2 * inst.T)
          (Nat.min_le_left inst.P lam)).ret.1).ret).map fun wMin ↦
        (dpRecoverFastM inst.P inst.K lam (min inst.P lam) (lam * inst.T) (2 * inst.T)
          (dpFillFastM inst.cap inst.demand lam (min inst.P lam) (lam * inst.T) (2 * inst.T)
            (Nat.min_le_left inst.P lam)).ret.2 wMin (2 * inst.T)).ret := by
    dsimp only [botProgDynFastM]
    simp only [TimeM.ret_bind, mulM_ret]
    cases (dpScanMinWM inst.hK inst.demand (min inst.P lam) (lam * inst.T) (2 * inst.T)
        (dpFillFastM inst.cap inst.demand lam (min inst.P lam) (lam * inst.T) (2 * inst.T)
          (Nat.min_le_left inst.P lam)).ret.1).ret <;>
      simp [TimeM.ret_pure]
  rw [hret]
  have hfill := dpFillFastM_spec inst.cap inst.demand lam (min inst.P lam)
    (lam * inst.T) (2 * inst.T) (Nat.min_le_left inst.P lam) rfl
  refine botProgDynScan_spec inst lam _ _ (fun W hW ↦ ?_) (fun wMin hwMin v hv ↦ ?_)
  · exact hfill.2.2.1 (inst.K - 1) (Nat.sub_lt inst.hK Nat.one_pos) (min inst.P lam) le_rfl
      W hW (2 * inst.T) le_rfl
  · exact dpRecoverFastM_spec inst.hK inst.cap inst.demand lam (min inst.P lam)
      (lam * inst.T) (2 * inst.T) (Nat.min_le_left inst.P lam) rfl _ wMin (2 * inst.T) v
      hwMin le_rfl hv hfill.2.2.2

/-- **Theorem 6 (`th:dp_lambda`, `j`-loop executable correctness, `main.tex:688-698`)**:
`botProgDynJLoopM inst λ` returns `some π` iff `Multi_Bot_1P[λ, T]` is feasible, and in that case
`π` is an optimal solution of `Multi_Bot_1P[λ, T]`. -/
theorem botProgDynJLoopM_spec (inst : MultiBotInstance) (lam : ℕ) :
    ((∃ π, MultiBot1PFeasible inst lam inst.T π) ↔ (botProgDynJLoopM inst lam).ret.isSome) ∧
    (∀ π, (botProgDynJLoopM inst lam).ret = some π → IsOptMultiBot1P inst lam inst.T π) := by
  have hret : (botProgDynJLoopM inst lam).ret =
      ((dpScanMinWM inst.hK inst.demand (min inst.P lam) (lam * inst.T) (2 * inst.T)
        (dpFillJLoopM inst.cap inst.demand lam (min inst.P lam) (lam * inst.T) (2 * inst.T)
          (Nat.min_le_left inst.P lam)).ret.1).ret).map fun wMin ↦
        (dpRecoverJLoopM inst.P inst.K lam (min inst.P lam) (lam * inst.T) (2 * inst.T)
          (dpFillJLoopM inst.cap inst.demand lam (min inst.P lam) (lam * inst.T) (2 * inst.T)
            (Nat.min_le_left inst.P lam)).ret.2 wMin (2 * inst.T)).ret := by
    dsimp only [botProgDynJLoopM]
    simp only [TimeM.ret_bind, mulM_ret]
    cases (dpScanMinWM inst.hK inst.demand (min inst.P lam) (lam * inst.T) (2 * inst.T)
        (dpFillJLoopM inst.cap inst.demand lam (min inst.P lam) (lam * inst.T) (2 * inst.T)
          (Nat.min_le_left inst.P lam)).ret.1).ret <;>
      simp [TimeM.ret_pure]
  rw [hret]
  have hfill := dpFillJLoopM_spec inst.cap inst.demand lam (min inst.P lam)
    (lam * inst.T) (2 * inst.T) (Nat.min_le_left inst.P lam) rfl
  refine botProgDynScan_spec inst lam _ _ (fun W hW ↦ ?_) (fun wMin hwMin v hv ↦ ?_)
  · exact hfill.2.2.1 (inst.K - 1) (Nat.sub_lt inst.hK Nat.one_pos) (min inst.P lam) le_rfl
      W hW (2 * inst.T) le_rfl
  · exact dpRecoverJLoopM_spec inst.hK inst.cap inst.demand lam (min inst.P lam)
      (lam * inst.T) (2 * inst.T) (Nat.min_le_left inst.P lam) rfl _ wMin (2 * inst.T) v
      hwMin le_rfl hv hfill.2.2.2

/-- **Theorem 6 (`th:dp_lambda`, correctness, `main.tex:688-698`)**: `botProgDyn inst λ` returns
`some π` if and only if `Multi_Bot_1P[λ, T]` is feasible, and in that case `π` is an optimal
(minimum-volume) solution of `Multi_Bot_1P[λ, T]`. -/
theorem botProgDyn_spec (inst : MultiBotInstance) (lam : ℕ) :
    ((∃ π, MultiBot1PFeasible inst lam inst.T π) ↔ (botProgDyn inst lam).isSome) ∧
    (∀ π, botProgDyn inst lam = some π → IsOptMultiBot1P inst lam inst.T π) :=
  botProgDynFastM_spec inst lam

/-! ### Actual `TimeM ℕ` step counts and `CostIsBigO` bounds (`th:dp_lambda`) -/

/-- Explicit polynomial upper bound on `(botProgDynJLoopM inst lam).time`: for `λ ≥ 1`,
`(botProgDynJLoopM inst lam).time ≤ 800 * (λ³ T³ K)`. -/
theorem botProgDynJLoopM_time_le (inst : MultiBotInstance) (lam : ℕ) (hlam : 1 ≤ lam) :
    (botProgDynJLoopM inst lam).time ≤ 800 * (lam ^ 3 * inst.T ^ 3 * inst.K) := by
  dsimp only [botProgDynJLoopM]
  simp only [TimeM.time_bind, mulM_ret]
  have hm1 : (mulM lam inst.T).time = 1 := rfl
  have hm2 : (mulM 2 inst.T).time = 1 := rfl
  rw [hm1, hm2]
  set pMax := min inst.P lam
  set Wmax := lam * inst.T
  set twoT := 2 * inst.T
  have hfill := dpFillJLoopM_time_le inst.hK inst.cap inst.demand lam pMax Wmax twoT
    (Nat.min_le_left inst.P lam)
  have hscan := dpScanMinWM_time_le inst.hK inst.demand pMax Wmax twoT
    (dpFillJLoopM inst.cap inst.demand lam pMax Wmax twoT (Nat.min_le_left inst.P lam)).ret.1
  have hrec : (match (dpScanMinWM inst.hK inst.demand pMax Wmax twoT
      (dpFillJLoopM inst.cap inst.demand lam pMax Wmax twoT
        (Nat.min_le_left inst.P lam)).ret.1).ret with
      | none => (pure none : TimeM ℕ (Option (Packing inst.P inst.K)))
      | some wMin => do
        let π ← dpRecoverJLoopM inst.P inst.K lam pMax Wmax twoT
          (dpFillJLoopM inst.cap inst.demand lam pMax Wmax twoT
            (Nat.min_le_left inst.P lam)).ret.2 wMin twoT
        pure (some π)).time ≤ pMax * inst.K + 1 + inst.K * (pMax + 1) * 22 := by
    cases (dpScanMinWM inst.hK inst.demand pMax Wmax twoT
        (dpFillJLoopM inst.cap inst.demand lam pMax Wmax twoT
          (Nat.min_le_left inst.P lam)).ret.1).ret with
    | none => simp [TimeM.time_pure]
    | some wMin =>
      simp only [TimeM.time_bind, TimeM.time_pure, add_zero]
      exact dpRecoverJLoopM_time_le inst.P inst.K inst.hK lam pMax Wmax twoT _ wMin twoT
  have hT := inst.hT
  have hK := inst.hK
  have hpMax : pMax ≤ lam := Nat.min_le_right inst.P lam
  have hp1 : pMax + 1 ≤ 2 * lam := by omega
  have hW1 : Wmax + 1 ≤ 2 * (lam * inst.T) := by
    have : 1 ≤ lam * inst.T := Nat.mul_pos hlam inst.hT
    omega
  have ht1 : twoT + 1 ≤ 3 * inst.T := by
    change 2 * inst.T + 1 ≤ 3 * inst.T
    omega
  have hl3 : lam ≤ lam ^ 3 := by
    calc lam = lam * 1 * 1 := by ring
      _ ≤ lam * lam * lam := Nat.mul_le_mul (Nat.mul_le_mul_left _ hlam) hlam
      _ = lam ^ 3 := by ring
  have ht3 : inst.T ≤ inst.T ^ 3 := by
    calc inst.T = inst.T * 1 * 1 := by ring
      _ ≤ inst.T * inst.T * inst.T :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ inst.hT) inst.hT
      _ = inst.T ^ 3 := by ring
  have hl2t2 : lam ^ 2 * inst.T ^ 2 * inst.K ≤ lam ^ 3 * inst.T ^ 3 * inst.K := by
    calc lam ^ 2 * inst.T ^ 2 * inst.K
        = lam ^ 2 * inst.T ^ 2 * 1 * inst.K := by ring
      _ ≤ lam ^ 2 * inst.T ^ 2 * (lam * inst.T) * inst.K :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_pos hlam inst.hT))
      _ = lam ^ 3 * inst.T ^ 3 * inst.K := by ring
  have hdp1 : inst.K * (pMax + 1) * (Wmax + 1) * (twoT + 1) ≤
      12 * (lam ^ 3 * inst.T ^ 3 * inst.K) := by
    have h12 : inst.K * (pMax + 1) * (Wmax + 1) * (twoT + 1) ≤
        12 * (lam ^ 2 * inst.T ^ 2 * inst.K) := by
      calc inst.K * (pMax + 1) * (Wmax + 1) * (twoT + 1)
          ≤ inst.K * (2 * lam) * (2 * (lam * inst.T)) * (3 * inst.T) :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hp1) hW1) ht1
        _ = 12 * (lam ^ 2 * inst.T ^ 2 * inst.K) := by ring
    omega
  have hdp2 : inst.K * pMax * (Wmax + 1) * (twoT + 1) * (Wmax + 1) ≤
      12 * (lam ^ 3 * inst.T ^ 3 * inst.K) := by
    calc inst.K * pMax * (Wmax + 1) * (twoT + 1) * (Wmax + 1)
        ≤ inst.K * lam * (2 * (lam * inst.T)) * (3 * inst.T) * (2 * (lam * inst.T)) := by
          refine Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
            (Nat.mul_le_mul_left _ hpMax) hW1) ht1) hW1
      _ = 12 * (lam ^ 3 * inst.T ^ 3 * inst.K) := by ring
  have hlamT_le : Wmax ≤ lam ^ 3 * inst.T ^ 3 * inst.K :=
    (Nat.mul_le_mul hl3 ht3).trans (Nat.le_mul_of_pos_right _ inst.hK)
  have hKp_le : inst.K * (pMax + 1) ≤ 2 * (lam ^ 3 * inst.T ^ 3 * inst.K) := by
    have hlam_le : lam ≤ lam ^ 3 * inst.T ^ 3 :=
      (Nat.le_mul_of_pos_right _ inst.hT).trans (Nat.mul_le_mul hl3 ht3)
    calc inst.K * (pMax + 1) ≤ inst.K * (2 * lam) := Nat.mul_le_mul_left _ hp1
      _ ≤ inst.K * (2 * (lam ^ 3 * inst.T ^ 3)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hlam_le)
      _ = 2 * (lam ^ 3 * inst.T ^ 3 * inst.K) := by ring
  have hpK : pMax * inst.K ≤ inst.K * (pMax + 1) := by nlinarith
  have h1le : 1 ≤ lam ^ 3 * inst.T ^ 3 * inst.K :=
    Nat.mul_pos (Nat.mul_pos (Nat.pow_pos hlam) (Nat.pow_pos inst.hT)) inst.hK
  dsimp only [pMax, Wmax, twoT] at *
  omega

/-- Explicit polynomial upper bound on `(botProgDynFastM inst lam).time`: for `λ ≥ 1`,
`(botProgDynFastM inst lam).time ≤ 650 * (λ² T² K)`. -/
theorem botProgDynFastM_time_le (inst : MultiBotInstance) (lam : ℕ) (hlam : 1 ≤ lam) :
    (botProgDynFastM inst lam).time ≤ 650 * (lam ^ 2 * inst.T ^ 2 * inst.K) := by
  dsimp only [botProgDynFastM]
  simp only [TimeM.time_bind, mulM_ret]
  have hm1 : (mulM lam inst.T).time = 1 := rfl
  have hm2 : (mulM 2 inst.T).time = 1 := rfl
  rw [hm1, hm2]
  set pMax := min inst.P lam
  set Wmax := lam * inst.T
  set twoT := 2 * inst.T
  set res := (dpFillFastM inst.cap inst.demand lam pMax Wmax twoT
    (Nat.min_le_left inst.P lam)).ret
  have hfill := dpFillFastM_time_le inst.hK inst.cap inst.demand lam pMax Wmax twoT
    (Nat.min_le_left inst.P lam)
  have hscan := dpScanMinWM_time_le inst.hK inst.demand pMax Wmax twoT res.1
  have hscanSpec := dpScanMinWM_spec inst.hK inst.demand pMax Wmax twoT res.1
  have hrec : (match (dpScanMinWM inst.hK inst.demand pMax Wmax twoT res.1).ret with
      | none => (pure none : TimeM ℕ (Option (Packing inst.P inst.K)))
      | some wMin => do
        let π ← dpRecoverFastM inst.P inst.K lam pMax Wmax twoT res.2 wMin twoT
        pure (some π)).time ≤ pMax * inst.K + 1 + (inst.K * (pMax + 1) + Wmax) * 21 := by
    cases hopt : (dpScanMinWM inst.hK inst.demand pMax Wmax twoT res.1).ret with
    | none => simp [TimeM.time_pure]
    | some wMin =>
      rw [hopt] at hscanSpec
      have hw : wMin ≤ Wmax :=
        Nat.lt_succ_iff.mp (List.mem_range.mp (List.mem_of_find?_eq_some hscanSpec.symm))
      simp only [TimeM.time_bind, TimeM.time_pure, add_zero]
      exact dpRecoverFastM_time_le inst.P inst.K inst.hK lam pMax Wmax twoT res.2 wMin twoT hw
  have hT := inst.hT
  have hK := inst.hK
  have hpMax : pMax ≤ lam := Nat.min_le_right inst.P lam
  have hp1 : pMax + 1 ≤ 2 * lam := by omega
  have hW1 : Wmax + 1 ≤ 2 * (lam * inst.T) := by
    have : 1 ≤ lam * inst.T := Nat.mul_pos hlam inst.hT
    omega
  have ht1 : twoT + 1 ≤ 3 * inst.T := by
    change 2 * inst.T + 1 ≤ 3 * inst.T
    omega
  have hdp : inst.K * (pMax + 1) * (Wmax + 1) * (twoT + 1) ≤
      12 * (lam ^ 2 * inst.T ^ 2 * inst.K) := by
    calc inst.K * (pMax + 1) * (Wmax + 1) * (twoT + 1)
        ≤ inst.K * (2 * lam) * (2 * (lam * inst.T)) * (3 * inst.T) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hp1) hW1) ht1
      _ = 12 * (lam ^ 2 * inst.T ^ 2 * inst.K) := by ring
  have hlamT_le : Wmax ≤ lam ^ 2 * inst.T ^ 2 * inst.K :=
    (Nat.mul_le_mul (by nlinarith) (by nlinarith)).trans (Nat.le_mul_of_pos_right _ inst.hK)
  have hKp_le : inst.K * (pMax + 1) ≤ 2 * (lam ^ 2 * inst.T ^ 2 * inst.K) := by
    have hlam_le : lam ≤ lam ^ 2 * inst.T ^ 2 :=
      (Nat.le_mul_of_pos_right _ inst.hT).trans (Nat.mul_le_mul (by nlinarith) (by nlinarith))
    calc inst.K * (pMax + 1) ≤ inst.K * (2 * lam) := Nat.mul_le_mul_left _ hp1
      _ ≤ inst.K * (2 * (lam ^ 2 * inst.T ^ 2)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hlam_le)
      _ = 2 * (lam ^ 2 * inst.T ^ 2 * inst.K) := by ring
  have hpK : pMax * inst.K ≤ inst.K * (pMax + 1) := by nlinarith
  have h1le : 1 ≤ lam ^ 2 * inst.T ^ 2 * inst.K :=
    Nat.mul_pos (Nat.mul_pos (Nat.pow_pos hlam) (Nat.pow_pos inst.hT)) inst.hK
  dsimp only [res, pMax, Wmax, twoT] at *
  omega

/-- **Theorem 6 (`th:dp_lambda`, `j`-loop complexity, `main.tex:689`)**: The executable
`j`-loop `Bot-ProgDyn` algorithm runs in `O(λ³ T³ K)` operations (`Cslib.CostIsBigO`). -/
theorem botProgDyn_jLoop_cost_isBigO :
    Cslib.CostIsBigO Filter.atTop
      (fun s : ℕ × ℕ × ℕ ↦ ((s.1 ^ 3 * s.2.1 ^ 3 * s.2.2 : ℕ) : ℝ))
      (fun x : MultiBotInstance × {lam : ℕ // 1 ≤ lam} ↦ (x.2.val, x.1.T, x.1.K))
      (fun x ↦ (botProgDynJLoopM x.1 x.2.val).time) := by
  refine Cslib.CostIsBigO.of_le_nat
    (F := fun s : ℕ × ℕ × ℕ ↦ 800 * (s.1 ^ 3 * s.2.1 ^ 3 * s.2.2)) ?_ ?_ ?_
  · intro a b hab
    exact Nat.mul_le_mul_left 800
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left hab.1 3)
        (Nat.pow_le_pow_left hab.2.1 3)) hab.2.2)
  · refine Asymptotics.IsBigO.of_bound 800 ?_
    filter_upwards with s
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    push_cast
    exact le_rfl
  · intro x
    exact botProgDynJLoopM_time_le x.1 x.2.val x.2.property

/-- **Theorem 6 (`th:dp_lambda`, fast `O(1)`-transition complexity)**: The executable
`O(1)`-transition `Bot-ProgDyn` runs in `O(λ² T² K)` operations (and hence `O(λ³ T³ K)`). -/
theorem botProgDyn_fast_cost_isBigO :
    Cslib.CostIsBigO Filter.atTop
      (fun s : ℕ × ℕ × ℕ ↦ ((s.1 ^ 2 * s.2.1 ^ 2 * s.2.2 : ℕ) : ℝ))
      (fun x : MultiBotInstance × {lam : ℕ // 1 ≤ lam} ↦ (x.2.val, x.1.T, x.1.K))
      (fun x ↦ (botProgDynFastM x.1 x.2.val).time) := by
  refine Cslib.CostIsBigO.of_le_nat
    (F := fun s : ℕ × ℕ × ℕ ↦ 650 * (s.1 ^ 2 * s.2.1 ^ 2 * s.2.2)) ?_ ?_ ?_
  · intro a b hab
    exact Nat.mul_le_mul_left 650
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left hab.1 2)
        (Nat.pow_le_pow_left hab.2.1 2)) hab.2.2)
  · refine Asymptotics.IsBigO.of_bound 650 ?_
    filter_upwards with s
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    push_cast
    exact le_rfl
  · intro x
    exact botProgDynFastM_time_le x.1 x.2.val x.2.property

/-! ### Closed-form operation counts and polynomial bounds (preserved) -/

/-- Closed-form arithmetic/comparison operation count of the bottom-up `j`-loop `Bot-ProgDyn`
(`algo:progdyn` with `eq:table_rec`) on `(K, P, T, λ)`. -/
@[expose] def botProgDynJLoopOps (K P T lam : ℕ) : ℕ :=
  let pMax := min P lam
  let Wmax := lam * T
  let twoT := 2 * T
  K * ((Wmax + 1) * (twoT + 1) +
      ∑ p ∈ Finset.range pMax, ∑ W ∈ Finset.range (Wmax + 1), (twoT + 1) * (W / (p + 1) + 1)) +
    (Wmax + 1) + (K * (pMax + 1) + Wmax)

/-- Closed-form arithmetic/comparison operation count of the equivalent `O(1)`-transition
bottom-up DP. -/
@[expose] def botProgDynFastOps (K P T lam : ℕ) : ℕ :=
  let pMax := min P lam
  let Wmax := lam * T
  let twoT := 2 * T
  K * (pMax + 1) * (Wmax + 1) * (twoT + 1) + (Wmax + 1) + (K * (pMax + 1) + Wmax)

/-- Explicit polynomial upper bound on `botProgDynJLoopOps`: for `K, T, λ ≥ 1`,
`botProgDynJLoopOps K P T lam ≤ 40 * lam^3 * T^3 * K`. -/
theorem botProgDynJLoopOps_le (K P T lam : ℕ) (hK : 1 ≤ K) (hT : 1 ≤ T) (hlam : 1 ≤ lam) :
    botProgDynJLoopOps K P T lam ≤ 40 * (lam ^ 3 * T ^ 3 * K) := by
  unfold botProgDynJLoopOps
  dsimp only
  set pMax := min P lam
  set Wmax := lam * T
  set twoT := 2 * T
  have hpMax : pMax ≤ lam := Nat.min_le_right P lam
  have hW1 : Wmax + 1 ≤ 2 * (lam * T) := by have : 1 ≤ lam * T := Nat.mul_pos hlam hT; omega
  have ht1 : twoT + 1 ≤ 3 * T := by omega
  have hl3 : lam ≤ lam ^ 3 := by
    calc lam = lam * 1 * 1 := by ring
      _ ≤ lam * lam * lam := Nat.mul_le_mul (Nat.mul_le_mul_left _ hlam) hlam
      _ = lam ^ 3 := by ring
  have ht3 : T ≤ T ^ 3 := by
    calc T = T * 1 * 1 := by ring
      _ ≤ T * T * T := Nat.mul_le_mul (Nat.mul_le_mul_left _ hT) hT
      _ = T ^ 3 := by ring
  have hlayerPos : ∑ p ∈ Finset.range pMax, ∑ W ∈ Finset.range (Wmax + 1),
      (twoT + 1) * (W / (p + 1) + 1) ≤
      lam * (Wmax + 1) * ((twoT + 1) * (Wmax + 1)) := by
    calc ∑ p ∈ Finset.range pMax, ∑ W ∈ Finset.range (Wmax + 1),
          (twoT + 1) * (W / (p + 1) + 1)
        ≤ ∑ _p ∈ Finset.range pMax, ∑ _W ∈ Finset.range (Wmax + 1),
            (twoT + 1) * (Wmax + 1) := by
          refine Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun W hW ↦ ?_
          have hWle : W ≤ Wmax := Nat.lt_succ_iff.mp (Finset.mem_range.mp hW)
          exact Nat.mul_le_mul_left _ (Nat.add_le_add_right ((Nat.div_le_self W _).trans hWle) 1)
      _ = pMax * ((Wmax + 1) * ((twoT + 1) * (Wmax + 1))) := by simp
      _ ≤ lam * (Wmax + 1) * ((twoT + 1) * (Wmax + 1)) := by
          rw [mul_assoc]; exact Nat.mul_le_mul_right _ hpMax
  have hL : (Wmax + 1) * (twoT + 1) + lam * (Wmax + 1) * ((twoT + 1) * (Wmax + 1)) ≤
      30 * (lam ^ 3 * T ^ 3) := by
    have h1 : (Wmax + 1) * (twoT + 1) ≤ 6 * (lam * T ^ 2) := by
      calc (Wmax + 1) * (twoT + 1)
          ≤ (2 * (lam * T)) * (3 * T) := Nat.mul_le_mul hW1 ht1
        _ = 6 * (lam * T ^ 2) := by ring
    have h2 : lam * (Wmax + 1) * ((twoT + 1) * (Wmax + 1)) ≤ 12 * (lam ^ 3 * T ^ 3) := by
      have hsq : (Wmax + 1) * (Wmax + 1) ≤ 4 * (lam ^ 2 * T ^ 2) := by
        calc (Wmax + 1) * (Wmax + 1)
            ≤ (2 * (lam * T)) * (2 * (lam * T)) := Nat.mul_le_mul hW1 hW1
          _ = 4 * (lam ^ 2 * T ^ 2) := by ring
      calc lam * (Wmax + 1) * ((twoT + 1) * (Wmax + 1))
          = lam * ((twoT + 1) * ((Wmax + 1) * (Wmax + 1))) := by ring
        _ ≤ lam * ((3 * T) * (4 * (lam ^ 2 * T ^ 2))) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul ht1 hsq)
        _ = 12 * (lam ^ 3 * T ^ 3) := by ring
    have hmon1 : lam * T ^ 2 ≤ lam ^ 3 * T ^ 3 :=
      Nat.mul_le_mul hl3 (by calc T ^ 2 = T ^ 2 * 1 := by ring
                                _ ≤ T ^ 2 * T := Nat.mul_le_mul_left _ hT
                                _ = T ^ 3 := by ring)
    nlinarith
  have hmain : K * ((Wmax + 1) * (twoT + 1) +
      ∑ p ∈ Finset.range pMax, ∑ W ∈ Finset.range (Wmax + 1),
        (twoT + 1) * (W / (p + 1) + 1)) ≤ 30 * (lam ^ 3 * T ^ 3 * K) := by
    calc K * ((Wmax + 1) * (twoT + 1) +
          ∑ p ∈ Finset.range pMax, ∑ W ∈ Finset.range (Wmax + 1),
            (twoT + 1) * (W / (p + 1) + 1))
        ≤ K * (30 * (lam ^ 3 * T ^ 3)) :=
          Nat.mul_le_mul_left _ ((Nat.add_le_add_left hlayerPos _).trans hL)
      _ = 30 * (lam ^ 3 * T ^ 3 * K) := by ring
  have hlamT_le : Wmax ≤ lam ^ 3 * T ^ 3 * K :=
    (Nat.mul_le_mul hl3 ht3).trans (Nat.le_mul_of_pos_right _ hK)
  have hKp_le : K * (pMax + 1) ≤ 2 * (lam ^ 3 * T ^ 3 * K) := by
    have hp1 : pMax + 1 ≤ 2 * lam := by omega
    have hlam_le : lam ≤ lam ^ 3 * T ^ 3 :=
      (Nat.le_mul_of_pos_right _ hT).trans (Nat.mul_le_mul hl3 ht3)
    calc K * (pMax + 1) ≤ K * (2 * lam) := Nat.mul_le_mul_left _ hp1
      _ ≤ K * (2 * (lam ^ 3 * T ^ 3)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hlam_le)
      _ = 2 * (lam ^ 3 * T ^ 3 * K) := by ring
  have h1le : 1 ≤ lam ^ 3 * T ^ 3 * K :=
    Nat.mul_pos (Nat.mul_pos (by positivity) (by positivity)) hK
  omega

/-- Explicit polynomial upper bound on `botProgDynFastOps`: for `K, T, λ ≥ 1`,
`botProgDynFastOps K P T lam ≤ 20 * lam^2 * T^2 * K`. -/
theorem botProgDynFastOps_le (K P T lam : ℕ) (hK : 1 ≤ K) (hT : 1 ≤ T) (hlam : 1 ≤ lam) :
    botProgDynFastOps K P T lam ≤ 20 * (lam ^ 2 * T ^ 2 * K) := by
  unfold botProgDynFastOps
  dsimp only
  set pMax := min P lam
  set Wmax := lam * T
  set twoT := 2 * T
  have hpMax : pMax ≤ lam := Nat.min_le_right P lam
  have hp1 : pMax + 1 ≤ 2 * lam := by omega
  have hW1 : Wmax + 1 ≤ 2 * (lam * T) := by have : 1 ≤ lam * T := Nat.mul_pos hlam hT; omega
  have ht1 : twoT + 1 ≤ 3 * T := by omega
  have hdp : K * (pMax + 1) * (Wmax + 1) * (twoT + 1) ≤ 12 * (lam ^ 2 * T ^ 2 * K) := by
    calc K * (pMax + 1) * (Wmax + 1) * (twoT + 1)
        ≤ K * (2 * lam) * (2 * (lam * T)) * (3 * T) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hp1) hW1) ht1
      _ = 12 * (lam ^ 2 * T ^ 2 * K) := by ring
  have hlamT_le : Wmax ≤ lam ^ 2 * T ^ 2 * K :=
    (Nat.mul_le_mul (by nlinarith) (by nlinarith)).trans (Nat.le_mul_of_pos_right _ hK)
  have hKp_le : K * (pMax + 1) ≤ 2 * (lam ^ 2 * T ^ 2 * K) := by
    have hlam_le : lam ≤ lam ^ 2 * T ^ 2 :=
      (Nat.le_mul_of_pos_right _ hT).trans (Nat.mul_le_mul (by nlinarith) (by nlinarith))
    calc K * (pMax + 1) ≤ K * (2 * lam) := Nat.mul_le_mul_left _ hp1
      _ ≤ K * (2 * (lam ^ 2 * T ^ 2)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hlam_le)
      _ = 2 * (lam ^ 2 * T ^ 2 * K) := by ring
  have h1le : 1 ≤ lam ^ 2 * T ^ 2 * K :=
    Nat.mul_pos (Nat.mul_pos (by positivity) (by positivity)) hK
  omega

/-! ### Formalization Note 1: Counterexample to literal Algorithm 1 (`main.tex:677-681`) -/

/-- Concrete `Multi_Bot` instance (`K = 1, P = 2, T = 2, c = 1, d = 1`) satisfying all standing
hypotheses (including `d_k > 0`) on which literal Algorithm 1 (`Recover(λ, K, λT, T)` without
minimizing `W`) returns a non-optimal packing of volume `2` instead of `1`. -/
@[expose] def counterexampleAlgo1Inst : MultiBotInstance where
  K := 1
  P := 2
  T := 2
  hK := by decide
  hP := by decide
  hT := by decide
  cap _ _ := 1
  demand _ := 1
  exists_pos_cap _ := ⟨⟨0, by decide⟩, by decide⟩

/-- **Formalization Note 1 (`algo:progdyn`, `main.tex:677-681`)**: On `counterexampleAlgo1Inst`
with `λ = 1 = H* < 3P`, returning `Recover(min(P, λ), K, λT, T)` yields a packing of volume `2`,
which is strictly suboptimal for `Multi_Bot_1P[1, 2]` (optimal volume `1`) and strictly exceeds
`vol(π*) = 1` for an optimal `Multi_Bot` schedule `x*`. Scanning for the smallest feasible `W`
(as in `botProgDyn`) repairs Algorithm 1 while preserving the asymptotic running time. -/
theorem literal_algo1_not_optimal :
    let πLit := dpRecover counterexampleAlgo1Inst.cap counterexampleAlgo1Inst.demand 1 1
      ⟨0, counterexampleAlgo1Inst.hK⟩ 2 4
    let πOpt : Packing counterexampleAlgo1Inst.P counterexampleAlgo1Inst.K :=
      fun p _ ↦ if p.val = 0 then 1 else 0
    let xStar : Schedule counterexampleAlgo1Inst.P counterexampleAlgo1Inst.K
      counterexampleAlgo1Inst.T := fun p _ t ↦ if p.val = 0 ∧ t.val = 0 then 1 else 0
    IsOptSchedule counterexampleAlgo1Inst xStar ∧
    optH counterexampleAlgo1Inst = 1 ∧
    MultiBot1PFeasible counterexampleAlgo1Inst 1 2 πOpt ∧
    packingVolume πOpt = 1 ∧
    packingVolume (associatedPacking xStar) = 1 ∧
    packingVolume πLit = 2 ∧
    ¬ IsOptMultiBot1P counterexampleAlgo1Inst 1 2 πLit := by
  dsimp only
  let k0 : Fin counterexampleAlgo1Inst.K := ⟨0, counterexampleAlgo1Inst.hK⟩
  let πLit := dpRecover counterexampleAlgo1Inst.cap counterexampleAlgo1Inst.demand 1 1 k0 2 4
  let πOpt : Packing counterexampleAlgo1Inst.P counterexampleAlgo1Inst.K :=
    fun p _ ↦ if p.val = 0 then 1 else 0
  let xStar : Schedule counterexampleAlgo1Inst.P counterexampleAlgo1Inst.K
    counterexampleAlgo1Inst.T := fun p _ t ↦ if p.val = 0 ∧ t.val = 0 then 1 else 0
  have hxStar_feas : ScheduleFeasible counterexampleAlgo1Inst xStar := by
    intro k; fin_cases k; decide
  have hxStar_mk : scheduleMakespan xStar = 1 := by decide
  have hoptH_eq : optH counterexampleAlgo1Inst = 1 := by
    refine le_antisymm (hxStar_mk ▸ optH_le counterexampleAlgo1Inst hxStar_feas) ?_
    obtain ⟨x, hxFeas, hxOpt⟩ := exists_optSchedule counterexampleAlgo1Inst
    rw [← hxOpt]
    by_contra hlt
    have h0 : scheduleMakespan x = 0 := by omega
    have hvol0 : packingVolume (associatedPacking x) = 0 := by
      have hle := packingVolume_associatedPacking_le x
      rw [h0, mul_zero] at hle
      exact Nat.le_zero.mp hle
    have hdem := (scheduleFeasible_iff_associatedPacking counterexampleAlgo1Inst x).mp hxFeas k0
    have hle_vol : ∑ p : Fin counterexampleAlgo1Inst.P,
        counterexampleAlgo1Inst.cap p k0 * associatedPacking x p k0 ≤
        packingVolume (associatedPacking x) := by
      calc ∑ p : Fin counterexampleAlgo1Inst.P,
            counterexampleAlgo1Inst.cap p k0 * associatedPacking x p k0
          ≤ ∑ p : Fin counterexampleAlgo1Inst.P, (p.val + 1) * associatedPacking x p k0 :=
            Finset.sum_le_sum fun p _ ↦ Nat.mul_le_mul_right _ (Nat.succ_pos _)
        _ ≤ packingVolume (associatedPacking x) :=
            Finset.single_le_sum
              (f := fun k' : Fin counterexampleAlgo1Inst.K ↦
                ∑ p : Fin counterexampleAlgo1Inst.P, (p.val + 1) * associatedPacking x p k')
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k0)
    have hd1 : counterexampleAlgo1Inst.demand k0 = 1 := rfl
    omega
  have hπOpt_feas : MultiBot1PFeasible counterexampleAlgo1Inst 1 2 πOpt := by
    refine ⟨fun k ↦ by fin_cases k; decide, by decide, by decide, ?_⟩
    rw [packingScale_le_nat_iff]; decide
  have hvol_πLit : packingVolume πLit = 2 := by
    have hspec := dpTable_spec counterexampleAlgo1Inst.cap counterexampleAlgo1Inst.demand 1
      (p := 1) (by decide) k0 2 4
    let π2 : Packing counterexampleAlgo1Inst.P counterexampleAlgo1Inst.K :=
      fun p _ ↦ if p.val = 0 then 2 else 0
    have hval2 : PartialPackingValid counterexampleAlgo1Inst.cap counterexampleAlgo1Inst.demand 1 1
        k0 2 4 π2 := by
      refine ⟨fun _ k' h ↦ by fin_cases k'; simp [k0] at h, fun q hq ↦ ?_, fun q _ hq ↦ ?_,
        fun k' h ↦ by fin_cases k'; simp [k0] at h, by decide, by decide⟩
      · have hne : q.val ≠ 0 := by omega
        simp [π2, hne]
      · have hne : q.val ≠ 0 := by omega
        simp [π2, hne]
    obtain ⟨v, hv, hle⟩ := dpTable_complete counterexampleAlgo1Inst.cap
      counterexampleAlgo1Inst.demand 1 k0 1 2 4 (by decide) hval2
    obtain ⟨hvalLit, hprodLit, _⟩ := hspec.2.1 v hv
    have hprod2 : jobProduction counterexampleAlgo1Inst.cap k0 π2 = 2 := by decide
    have hprod_le_vol : jobProduction counterexampleAlgo1Inst.cap k0 πLit ≤ packingVolume πLit := by
      calc jobProduction counterexampleAlgo1Inst.cap k0 πLit
          ≤ ∑ p : Fin counterexampleAlgo1Inst.P, (p.val + 1) * πLit p k0 :=
            Finset.sum_le_sum fun p _ ↦ Nat.mul_le_mul_right _ (Nat.succ_pos _)
        _ ≤ packingVolume πLit :=
            Finset.single_le_sum
              (f := fun k' : Fin counterexampleAlgo1Inst.K ↦
                ∑ p : Fin counterexampleAlgo1Inst.P, (p.val + 1) * πLit p k')
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k0)
    have hvol_le : packingVolume πLit ≤ 2 := hvalLit.2.2.2.2.1
    change jobProduction counterexampleAlgo1Inst.cap k0 πLit = v at hprodLit
    omega
  refine ⟨⟨hxStar_feas, hxStar_mk.trans hoptH_eq.symm⟩, hoptH_eq, hπOpt_feas, by decide,
    by decide, hvol_πLit, fun hopt ↦ ?_⟩
  have hle := hopt.2 πOpt hπOpt_feas
  have hvolOpt : packingVolume πOpt = 1 := by decide
  change packingVolume πLit ≤ packingVolume πOpt at hle
  omega

end Papers.arxiv_2401_00419
