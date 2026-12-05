module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kashob Kumar Roy, Md Hasibul Haque Moon, Md
   Mahmudur Rahman, Chowdhury Farhan Ahmed, Carson K. Leung, "Mining Sequential Patterns in
   Uncertain Databases Using Hierarchical Index Structure", arXiv:2404.01347,
   https://arxiv.org/abs/2404.01347. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2404_01347.Database
public import Papers.arxiv_2404_01347.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# `SupCalc` Dynamic Programming Array and Exactness Proof

Formalization of the dynamic programming recurrence underlying `SupCalc` in Section 3.1
(`main.tex:366-378`) of Roy et al. (`arXiv:2404.01347`).

## Main definitions

- `prefixMaxRec`: `O(1)`-per-step running prefix maximum over array indices `< k`.
- `supCalcStep`: single-step DP array update for `s-extension` (running prefix maximum times item
  probability) and `i-extension` (pointwise product with item probability).
- `supCalcDP`: the length-`|S|` DP array computed along a canonical extension path from the
  all-`1.0` root array.

## Main results

- `supCalcDP_eq_maxPrEndingAt`: for every uncertain sequence `S`, nonempty pattern `α`, and
  ending position `m`, `supCalcDP S α.toSteps m = S.maxPrEndingAt α m`.
- `supCalcDP_max_eq_maxPrSeq`: the maximum entry of `supCalcDP S α.toSteps` equals `S.maxPrSeq α`.
-/

public section

namespace Papers.arxiv_2404_01347

universe u

section SupCalcDP

variable {ι : Type u}

/-- Running prefix maximum of `arr` over indices `< k`, initialized with `initMax` at `k = 0`.
Computes each position in `O(1)` time from the previous position. -/
public def prefixMaxRec {n : ℕ} (arr : Fin n → ℝ) (initMax : ℝ) : (k : ℕ) → k ≤ n → ℝ
  | 0, _ => initMax
  | k + 1, hk => max (prefixMaxRec arr initMax k (Nat.le_of_succ_le hk)) (arr ⟨k, hk⟩)

/-- Base equation `prefixMaxRec arr initMax 0 _ = initMax`. -/
@[simp]
public theorem prefixMaxRec_zero {n : ℕ} (arr : Fin n → ℝ) (initMax : ℝ) (hk : 0 ≤ n) :
    prefixMaxRec arr initMax 0 hk = initMax := by rfl

/-- Step equation `prefixMaxRec arr initMax (k + 1) hk`. -/
public theorem prefixMaxRec_succ {n : ℕ} (arr : Fin n → ℝ) (initMax : ℝ)
    (k : ℕ) (hk : k + 1 ≤ n) :
    prefixMaxRec arr initMax (k + 1) hk =
      max (prefixMaxRec arr initMax k (Nat.le_of_succ_le hk)) (arr ⟨k, hk⟩) := by rfl

/-- `initMax ≤ prefixMaxRec arr initMax k hk`. -/
public theorem initMax_le_prefixMaxRec {n : ℕ} (arr : Fin n → ℝ) (initMax : ℝ)
    (k : ℕ) (hk : k ≤ n) : initMax ≤ prefixMaxRec arr initMax k hk := by
  induction k with
  | zero => exact le_refl _
  | succ k ih => exact le_trans (ih (Nat.le_of_succ_le hk)) (le_max_left _ _)

/-- Every entry `arr j` with `j.val < k` is bounded above by `prefixMaxRec arr initMax k hk`. -/
public theorem le_prefixMaxRec {n : ℕ} (arr : Fin n → ℝ) (initMax : ℝ)
    {k : ℕ} (hk : k ≤ n) {j : Fin n} (hj : j.val < k) :
    arr j ≤ prefixMaxRec arr initMax k hk := by
  induction k with
  | zero => omega
  | succ k ih =>
    unfold prefixMaxRec
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
    · exact le_trans (ih (Nat.le_of_succ_le hk) hlt) (le_max_left _ _)
    · have hj_eq : j = ⟨k, hk⟩ := Fin.ext heq
      rw [hj_eq]
      exact le_max_right _ _

/-- Upper bound criterion for `prefixMaxRec`. -/
public theorem prefixMaxRec_le {n : ℕ} {arr : Fin n → ℝ} {initMax B : ℝ}
    {k : ℕ} (hk : k ≤ n) (h0 : initMax ≤ B)
    (hall : ∀ j : Fin n, j.val < k → arr j ≤ B) :
    prefixMaxRec arr initMax k hk ≤ B := by
  induction k with
  | zero => exact h0
  | succ k ih =>
    unfold prefixMaxRec
    exact max_le
      (ih (Nat.le_of_succ_le hk) fun j hj ↦ hall j (Nat.lt_succ_of_lt hj))
      (hall ⟨k, hk⟩ (Nat.lt_succ_self k))

/-- On the constant-`1` root array with `initMax = 1`, `prefixMaxRec` is identically `1`. -/
public theorem prefixMaxRec_const_one {n : ℕ} (k : ℕ) (hk : k ≤ n) :
    prefixMaxRec (fun _ : Fin n ↦ (1 : ℝ)) 1 k hk = 1 :=
  le_antisymm
    (prefixMaxRec_le hk (le_refl 1) fun _ _ ↦ le_refl 1)
    (initMax_le_prefixMaxRec _ 1 k hk)

/-- Single `SupCalc` DP transition step (Section 3.1, Step 2, `main.tex:372-376`):
- for `s-extension`: multiplies `S.events[m].prob i` by the running maximum over positions `< m`
  in the parent array (initialized at `1` at the root and `0` at non-root nodes);
- for `i-extension`: multiplies `S.events[m].prob i` by `parentArr m`. -/
public def supCalcStep (S : UncertainSeq ι) (isRoot : Bool)
    (parentArr : Fin S.events.length → ℝ) (step : ExtStep ι) :
    Fin S.events.length → ℝ :=
  match step.kind with
  | .sExt => fun m ↦
      prefixMaxRec parentArr (if isRoot then 1 else 0) m.val (le_of_lt m.isLt) *
        (S.events[m]).prob step.item
  | .iExt => fun m ↦ parentArr m * (S.events[m]).prob step.item

/-- Equation for `supCalcStep` on an `s-extension`. -/
public theorem supCalcStep_sExt (S : UncertainSeq ι) (isRoot : Bool)
    (parentArr : Fin S.events.length → ℝ) (i : ι) (m : Fin S.events.length) :
    supCalcStep S isRoot parentArr ⟨.sExt, i⟩ m =
      prefixMaxRec parentArr (if isRoot then 1 else 0) m.val (le_of_lt m.isLt) *
        (S.events[m]).prob i := by rfl

/-- Equation for `supCalcStep` on an `i-extension`. -/
public theorem supCalcStep_iExt (S : UncertainSeq ι) (isRoot : Bool)
    (parentArr : Fin S.events.length → ℝ) (i : ι) (m : Fin S.events.length) :
    supCalcStep S isRoot parentArr ⟨.iExt, i⟩ m = parentArr m * (S.events[m]).prob i := by rfl

/-- Helper folding `supCalcStep` along a path of extension steps from an arbitrary node array. -/
private def supCalcDPFrom (S : UncertainSeq ι) (isRoot : Bool)
    (arr : Fin S.events.length → ℝ) : List (ExtStep ι) → (Fin S.events.length → ℝ)
  | [] => arr
  | s :: rest => supCalcDPFrom S false (supCalcStep S isRoot arr s) rest

/-- The `SupCalc` DP array at the node reached by `steps` from the root of `USeq-Trie`
(initialized with `1.0` at every position of the root array, `main.tex:369`). -/
public def supCalcDP (S : UncertainSeq ι) (steps : List (ExtStep ι)) :
    Fin S.events.length → ℝ :=
  supCalcDPFrom S true (fun _ ↦ 1) steps

private theorem supCalcDPFrom_append (S : UncertainSeq ι) (isRoot : Bool)
    (arr : Fin S.events.length → ℝ) (l₁ l₂ : List (ExtStep ι)) :
    supCalcDPFrom S isRoot arr (l₁ ++ l₂) =
      supCalcDPFrom S (if l₁ = [] then isRoot else false)
        (supCalcDPFrom S isRoot arr l₁) l₂ := by
  induction l₁ generalizing isRoot arr with
  | nil => simp [supCalcDPFrom]
  | cons a rest ih =>
    simp only [List.cons_append, supCalcDPFrom]
    rw [ih false (supCalcStep S isRoot arr a)]
    by_cases hrest : rest = []
    · simp [hrest]
    · simp [hrest]

/-- `supCalcDP` on the empty path is the all-`1` root array. -/
@[simp]
public theorem supCalcDP_nil (S : UncertainSeq ι) :
    supCalcDP S [] = fun _ ↦ 1 := by rfl

/-- `supCalcDP` on a single step from the root. -/
public theorem supCalcDP_singleton (S : UncertainSeq ι) (s : ExtStep ι) :
    supCalcDP S [s] = supCalcStep S true (fun _ ↦ 1) s := by rfl

/-- `supCalcDP` on a two-step path from the root. -/
public theorem supCalcDP_pair (S : UncertainSeq ι) (s₁ s₂ : ExtStep ι) :
    supCalcDP S [s₁, s₂] = supCalcStep S false (supCalcStep S true (fun _ ↦ 1) s₁) s₂ := by rfl

/-- `supCalcDP` on a non-empty prefix followed by one step applies `supCalcStep` with
`isRoot = false`. -/
public theorem supCalcDP_append_singleton (S : UncertainSeq ι)
    {l : List (ExtStep ι)} (hl : l ≠ []) (s : ExtStep ι) :
    supCalcDP S (l ++ [s]) = supCalcStep S false (supCalcDP S l) s := by
  unfold supCalcDP
  rw [supCalcDPFrom_append]
  simp only [hl, ↓reduceIte, supCalcDPFrom]

/-- Exact `maxPrEndingAt` of a singleton pattern `⟨(i)⟩` at position `m` equals `S[m].prob i`. -/
private theorem maxPrEndingAt_singleton (S : UncertainSeq ι) (i : ι) (m : Fin S.events.length) :
    S.maxPrEndingAt (Pattern.singleton i) m = (S.events[m]).prob i := by
  have hlen : (Pattern.singleton i).events.length = 1 := by simp
  have hpos : 0 < (Pattern.singleton i).events.length := by omega
  apply le_antisymm
  · apply S.maxPrEndingAt_le (Pattern.singleton i) m ((S.events[m]).prob_nonneg i)
    intro hne f _ hm
    rw [S.embProb_eq]
    let k0 : Fin (Pattern.singleton i).events.length := ⟨0, hpos⟩
    have huniv : (Finset.univ : Finset (Fin (Pattern.singleton i).events.length)) = {k0} := by
      ext k
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      apply Fin.ext
      have hk := k.isLt
      omega
    rw [huniv, Finset.prod_singleton]
    have hfk : f k0 = m := by
      have hk_eq : k0 = ⟨(Pattern.singleton i).events.length - 1, Nat.sub_lt hne Nat.one_pos⟩ := by
        apply Fin.ext; simp [k0]
      rw [hk_eq, hm]
    have hev : (Pattern.singleton i).events[k0] = {i} := by simp [k0]
    rw [hev, UncertainEvent.eventProb_singleton]
    have hse : S.events[f k0] = S.events[m] := by simp [hfk]
    rw [hse]
  · let f : Fin (Pattern.singleton i).events.length → Fin S.events.length := fun _ ↦ m
    have hf : StrictMono f := fun a b hab ↦ by
      have ha := a.isLt
      have hb := b.isLt
      have hlt : a.val < b.val := hab
      omega
    have hm : f ⟨(Pattern.singleton i).events.length - 1, Nat.sub_lt hpos Nat.one_pos⟩ = m := rfl
    have hemb : S.embProb (Pattern.singleton i) f = (S.events[m]).prob i := by
      rw [S.embProb_eq]
      let k0 : Fin (Pattern.singleton i).events.length := ⟨0, hpos⟩
      have huniv : (Finset.univ : Finset (Fin (Pattern.singleton i).events.length)) = {k0} := by
        ext k
        simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        apply Fin.ext
        have hk := k.isLt
        omega
      rw [huniv, Finset.prod_singleton]
      have hev : (Pattern.singleton i).events[k0] = {i} := by simp [k0]
      rw [hev, UncertainEvent.eventProb_singleton]
    rw [← hemb]
    exact S.embProb_le_maxPrEndingAt (Pattern.singleton i) hpos hf hm

/-- Embedding probability factorization for an `s-extension` step. -/
private theorem embProb_sExt [LinearOrder ι] (S : UncertainSeq ι) {α : Pattern ι} {i : ι}
    (hs : α.lastStep? = some ⟨.sExt, i⟩)
    (hlen : α.events.length = α.init.events.length + 1)
    (f : Fin α.events.length → Fin S.events.length) :
    S.embProb α f =
      S.embProb α.init (fun k ↦ f ⟨k.val, by omega⟩) *
        (S.events[f ⟨α.init.events.length, by omega⟩]).prob i := by
  have hev : α.events = α.init.events ++ [{i}] := by
    conv_lhs => rw [← Pattern.init_extend_lastStep hs]
    exact Pattern.events_extend_sExt α.init i
  rw [S.embProb_eq, S.embProb_eq]
  let e : Fin α.events.length ≃ Fin (α.init.events.length + 1) := finCongr hlen
  rw [← Equiv.prod_comp e.symm, Fin.prod_univ_castSucc]
  congr 1
  · apply Finset.prod_congr rfl
    intro k _
    have hk_ev : α.events[e.symm k.castSucc] = α.init.events[k] := by
      change α.events[k.val]'(by omega) = α.init.events[k]
      simp [hev, List.getElem_append_left k.isLt]
    rw [hk_ev]
    rfl
  · have hl_ev : α.events[e.symm (Fin.last α.init.events.length)] = {i} := by
      change α.events[α.init.events.length]'(by omega) = {i}
      simp [hev]
    rw [hl_ev, UncertainEvent.eventProb_singleton]
    rfl

/-- Embedding probability factorization for an `i-extension` step. -/
private theorem embProb_iExt [LinearOrder ι] (S : UncertainSeq ι) {α : Pattern ι} {i : ι}
    (hs : α.lastStep? = some ⟨.iExt, i⟩)
    (hne : 0 < α.events.length)
    (hlen : α.events.length = α.init.events.length)
    (f : Fin α.events.length → Fin S.events.length) :
    S.embProb α f =
      S.embProb α.init (fun k ↦ f (finCongr hlen.symm k)) *
        (S.events[f ⟨α.events.length - 1, Nat.sub_lt hne Nat.one_pos⟩]).prob i := by
  obtain ⟨hne_init, hlt_all⟩ := Pattern.lt_of_lastStep_iExt hs
  have hne_init' : α.init.events ≠ [] := (Pattern.nonempty_iff α.init).mp hne_init
  cases hrev : α.init.events.reverse with
  | nil => exact (hne_init' (List.reverse_eq_nil_iff.mp hrev)).elim
  | cons lastEv revInit =>
    have hinit_ev : α.init.events = revInit.reverse ++ [lastEv] := by
      have := congrArg List.reverse hrev; simpa using this
    have hα_ev : α.events = revInit.reverse ++ [insert i lastEv] := by
      conv_lhs => rw [← Pattern.init_extend_lastStep hs]
      exact Pattern.events_extend_iExt α.init i revInit.reverse lastEv hinit_ev
    have hlast_opt : α.init.lastEvent = some lastEv := by
      rw [Pattern.lastEvent_eq, hinit_ev, List.getLast?_append_of_ne_nil _ (by simp)]
      simp
    have hnotMem : i ∉ lastEv := fun hm ↦ lt_irrefl i (hlt_all lastEv hlast_opt i hm)
    let fInit : Fin α.init.events.length → Fin S.events.length :=
      fun k ↦ f (finCongr hlen.symm k)
    let lastIdxInit : Fin α.init.events.length :=
      ⟨revInit.reverse.length, by rw [hinit_ev]; simp⟩
    have hlast_val : revInit.reverse.length = α.events.length - 1 := by
      rw [hα_ev, List.length_append, List.length_singleton]; omega
    rw [S.embProb_eq, S.embProb_eq, ← Equiv.prod_comp (finCongr hlen.symm)]
    have hlast_mem : lastIdxInit ∈ (Finset.univ : Finset (Fin α.init.events.length)) :=
      Finset.mem_univ _
    rw [← Finset.mul_prod_erase _ _ hlast_mem, ← Finset.mul_prod_erase _ _ hlast_mem]
    have h1 : (S.events[f (finCongr hlen.symm lastIdxInit)]).eventProb
        (α.events[finCongr hlen.symm lastIdxInit]) =
        (S.events[fInit lastIdxInit]).eventProb (α.init.events[lastIdxInit]) *
          (S.events[f ⟨α.events.length - 1, Nat.sub_lt hne Nat.one_pos⟩]).prob i := by
      have he1 : α.init.events[lastIdxInit] = lastEv := by
        change α.init.events[revInit.reverse.length]'(by rw [hinit_ev]; simp) = lastEv
        simp [hinit_ev]
      have he2 : α.events[finCongr hlen.symm lastIdxInit] = insert i lastEv := by
        change α.events[revInit.reverse.length]'(by rw [hα_ev]; simp) = insert i lastEv
        simp [hα_ev]
      have hidx_eq : finCongr hlen.symm lastIdxInit =
          ⟨α.events.length - 1, Nat.sub_lt hne Nat.one_pos⟩ := Fin.ext hlast_val
      rw [he1, he2, (S.events[fInit lastIdxInit]).eventProb_insert hnotMem]
      exact congrArg (fun x ↦ (S.events[fInit lastIdxInit]).eventProb lastEv * x.prob i)
        (congrArg (fun k ↦ S.events[f k]) hidx_eq)
    have hrest : ∏ k ∈ Finset.univ.erase lastIdxInit,
        (S.events[f (finCongr hlen.symm k)]).eventProb (α.events[finCongr hlen.symm k]) =
        ∏ k ∈ Finset.univ.erase lastIdxInit,
          (S.events[fInit k]).eventProb (α.init.events[k]) := by
      apply Finset.prod_congr rfl
      intro k hk
      have hkne : k ≠ lastIdxInit := (Finset.mem_erase.mp hk).1
      have hklt : k.val < revInit.reverse.length := by
        have h1' := k.isLt
        have hlen1 : α.init.events.length = revInit.reverse.length + 1 := by
          rw [hinit_ev, List.length_append, List.length_singleton]
        have hne_val : k.val ≠ revInit.reverse.length := fun h ↦ hkne (Fin.ext h)
        omega
      have he1 : α.init.events[k] = revInit.reverse[k.val]'hklt := by
        change α.init.events[k.val]'k.isLt = revInit.reverse[k.val]'hklt
        simp [hinit_ev, List.getElem_append_left hklt]
      have he2 : α.events[finCongr hlen.symm k] = revInit.reverse[k.val]'hklt := by
        change α.events[k.val]'(by omega) = revInit.reverse[k.val]'hklt
        simp [hα_ev, List.getElem_append_left hklt]
      rw [he1, he2]
    rw [h1, hrest]
    ring

/-- **Exact `SupCalc` DP Correctness** (Section 3.1, Steps 1–3, `main.tex:369-378`):
for every uncertain sequence `S`, every nonempty pattern `α`, and every event position `m`,
the DP array value `supCalcDP S α.toSteps m` equals `S.maxPrEndingAt α m`. -/
public theorem supCalcDP_eq_maxPrEndingAt [LinearOrder ι] (S : UncertainSeq ι)
    {α : Pattern ι} (hα : α.Nonempty) (m : Fin S.events.length) :
    supCalcDP S α.toSteps m = S.maxPrEndingAt α m := by
  suffices h : ∀ n (β : Pattern ι), β.itemLength = n → β.Nonempty →
      ∀ pos : Fin S.events.length, supCalcDP S β.toSteps pos = S.maxPrEndingAt β pos from
    h α.itemLength α rfl hα m
  intro n
  induction n with
  | zero =>
    intro β hlen hne
    have hpos := (Pattern.itemLength_pos_iff β).mpr hne
    omega
  | succ k ih =>
    intro β hlen hne pos
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp ((Pattern.lastStep?_isSome_iff β).mpr hne)
    have hsteps := Pattern.toSteps_eq_init_append hs
    have hlen_init : β.init.itemLength = k := by
      have := Pattern.itemLength_init_add_one hne
      omega
    cases k with
    | zero =>
      have hinit_empty : β.init = Pattern.empty := by
        rw [Pattern.eq_empty_iff]
        by_contra hne'
        have hpos' :=
          (Pattern.itemLength_pos_iff β.init).mpr ((Pattern.nonempty_iff β.init).mpr hne')
        omega
      have hts_eq : β.toSteps = [s] := by
        rw [hsteps, hinit_empty, Pattern.toSteps_empty, List.nil_append]
      have hcan := Pattern.isCanonicalSteps_toSteps β
      rw [hts_eq] at hcan
      have hkind : s.kind = .sExt := (Pattern.isCanonicalSteps_singleton_iff s).mp hcan
      have hs_eq : s = ⟨.sExt, s.item⟩ := by cases s; cases hkind; rfl
      have hβ_eq : β = Pattern.singleton s.item := by
        apply Pattern.toSteps_injective
        rw [hts_eq, hs_eq, Pattern.toSteps_singleton]
      rw [hts_eq, hs_eq, supCalcDP_singleton, hβ_eq]
      simp only [supCalcStep, ↓reduceIte, prefixMaxRec_const_one, one_mul]
      exact (maxPrEndingAt_singleton S s.item pos).symm
    | succ k' =>
      have hinit_ne : β.init.Nonempty := (Pattern.itemLength_pos_iff β.init).mp (by omega)
      have hinit_ts_ne : β.init.toSteps ≠ [] := (Pattern.toSteps_ne_nil_iff β.init).mpr hinit_ne
      have hih : supCalcDP S β.init.toSteps = S.maxPrEndingAt β.init :=
        funext fun j ↦ ih β.init hlen_init hinit_ne j
      rw [hsteps, supCalcDP_append_singleton S hinit_ts_ne s, hih]
      cases hkind : s.kind with
      | sExt =>
        have hs_eq : s = ⟨.sExt, s.item⟩ := by cases s; cases hkind; rfl
        rw [hs_eq] at hs ⊢
        simp only [supCalcStep, Bool.false_eq_true, ↓reduceIte]
        have hβ_ev : β.events = β.init.events ++ [{s.item}] := by
          conv_lhs => rw [← Pattern.init_extend_lastStep hs]
          exact Pattern.events_extend_sExt β.init s.item
        have hlen_β : β.events.length = β.init.events.length + 1 := by
          rw [hβ_ev, List.length_append, List.length_singleton]
        have hpos_init : 0 < β.init.events.length :=
          List.length_pos_iff.mpr ((Pattern.nonempty_iff β.init).mp hinit_ne)
        have hpos_β : 0 < β.events.length := by omega
        apply le_antisymm
        · by_cases hp0 : (S.events[pos]).prob s.item = 0
          · rw [hp0, mul_zero]; exact S.maxPrEndingAt_nonneg β pos
          · have hp_pos : 0 < (S.events[pos]).prob s.item :=
              lt_of_le_of_ne ((S.events[pos]).prob_nonneg s.item) (Ne.symm hp0)
            rw [← le_div_iff₀ hp_pos]
            apply prefixMaxRec_le (le_of_lt pos.isLt)
              (div_nonneg (S.maxPrEndingAt_nonneg β pos) (le_of_lt hp_pos))
            intro j hj
            rw [le_div_iff₀ hp_pos]
            by_cases hmj : 0 < S.maxPrEndingAt β.init j
            · obtain ⟨hne_i, fInit, hfInit, hlast_i, heq_i⟩ :=
                UncertainSeq.exists_strictMono_eq_maxPrEndingAt hmj
              let f : Fin β.events.length → Fin S.events.length := fun r ↦
                if hr : r.val < β.init.events.length then fInit ⟨r.val, hr⟩ else pos
              have hf : StrictMono f := fun a b hab ↦ by
                have hlt : a.val < b.val := hab
                dsimp only [f]
                split_ifs with ha hb
                · exact hfInit
                    (show (⟨a.val, ha⟩ : Fin β.init.events.length) < ⟨b.val, hb⟩ from hlt)
                · have ha_le : (⟨a.val, ha⟩ : Fin β.init.events.length) ≤
                      ⟨β.init.events.length - 1, Nat.sub_lt hne_i Nat.one_pos⟩ := by
                    change a.val ≤ β.init.events.length - 1; omega
                  have hfa_le : fInit ⟨a.val, ha⟩ ≤ j := by
                    rw [← hlast_i]; exact hfInit.monotone ha_le
                  exact lt_of_le_of_lt hfa_le hj
                · omega
                · have ha' := a.isLt; have hb' := b.isLt; omega
              have hflast : f ⟨β.events.length - 1, Nat.sub_lt hpos_β Nat.one_pos⟩ = pos := by
                dsimp only [f]
                have hnot : ¬ (β.events.length - 1 < β.init.events.length) := by omega
                simp only [hnot, ↓reduceDIte]
              have hfac := embProb_sExt S hs hlen_β f
              have hfInit_eq : (fun r : Fin β.init.events.length ↦
                  f ⟨r.val, by omega⟩) = fInit := by
                funext r; dsimp only [f]; simp [r.isLt]
              have hfend : f ⟨β.init.events.length, by omega⟩ = pos := by
                dsimp only [f]; simp
              have hse : S.events[f ⟨β.init.events.length, by omega⟩] = S.events[pos] := by
                simp [hfend]
              rw [hfInit_eq, hse, heq_i] at hfac
              rw [← hfac]
              exact S.embProb_le_maxPrEndingAt β hpos_β hf hflast
            · have h0 : S.maxPrEndingAt β.init j = 0 :=
                le_antisymm (not_lt.mp hmj) (S.maxPrEndingAt_nonneg β.init j)
              rw [h0, zero_mul]
              exact S.maxPrEndingAt_nonneg β pos
        · apply S.maxPrEndingAt_le β pos
            (mul_nonneg (initMax_le_prefixMaxRec _ 0 _ _) ((S.events[pos]).prob_nonneg s.item))
          intro hne_β f hf hflast
          have hfac := embProb_sExt S hs hlen_β f
          let fInit : Fin β.init.events.length → Fin S.events.length :=
            fun r ↦ f ⟨r.val, by omega⟩
          have hfInit : StrictMono fInit := fun a b hab ↦ hf hab
          have hfend : f ⟨β.init.events.length, by omega⟩ = pos := by
            have hidx : (⟨β.init.events.length, by omega⟩ : Fin β.events.length) =
                ⟨β.events.length - 1, Nat.sub_lt hne_β Nat.one_pos⟩ :=
              Fin.ext (by dsimp only; omega)
            rw [hidx, hflast]
          let j : Fin S.events.length :=
            fInit ⟨β.init.events.length - 1, Nat.sub_lt hpos_init Nat.one_pos⟩
          have hj_lt : j.val < pos.val := by
            rw [← hfend]
            exact hf (show (⟨β.init.events.length - 1, by omega⟩ : Fin β.events.length) <
              ⟨β.init.events.length, by omega⟩ from by
                change β.init.events.length - 1 < β.init.events.length; omega)
          have hse : S.events[f ⟨β.init.events.length, by omega⟩] = S.events[pos] := by
            simp [hfend]
          rw [hfac, hse]
          apply mul_le_mul_of_nonneg_right _ ((S.events[pos]).prob_nonneg s.item)
          exact le_trans (S.embProb_le_maxPrEndingAt β.init hpos_init hfInit rfl)
            (le_prefixMaxRec _ 0 (le_of_lt pos.isLt) hj_lt)
      | iExt =>
        have hs_eq : s = ⟨.iExt, s.item⟩ := by cases s; cases hkind; rfl
        rw [hs_eq] at hs ⊢
        simp only [supCalcStep]
        have hpos_init : 0 < β.init.events.length :=
          List.length_pos_iff.mpr ((Pattern.nonempty_iff β.init).mp hinit_ne)
        have hlen_β : β.events.length = β.init.events.length := by
          have hne_init' : β.init.events ≠ [] := (Pattern.nonempty_iff β.init).mp hinit_ne
          cases hrev : β.init.events.reverse with
          | nil => exact (hne_init' (List.reverse_eq_nil_iff.mp hrev)).elim
          | cons lastEv revInit =>
            have hinit_ev : β.init.events = revInit.reverse ++ [lastEv] := by
              have := congrArg List.reverse hrev; simpa using this
            have hβ_ev : β.events = revInit.reverse ++ [insert s.item lastEv] := by
              conv_lhs => rw [← Pattern.init_extend_lastStep hs]
              exact Pattern.events_extend_iExt β.init s.item revInit.reverse lastEv hinit_ev
            rw [hβ_ev, hinit_ev]; simp
        have hpos_β : 0 < β.events.length := by omega
        apply le_antisymm
        · by_cases hmi : 0 < S.maxPrEndingAt β.init pos
          · obtain ⟨hne_i, fInit, hfInit, hlast_i, heq_i⟩ :=
              UncertainSeq.exists_strictMono_eq_maxPrEndingAt hmi
            let f : Fin β.events.length → Fin S.events.length :=
              fun r ↦ fInit (finCongr hlen_β r)
            have hf : StrictMono f := fun a b hab ↦ hfInit hab
            have hflast : f ⟨β.events.length - 1, Nat.sub_lt hpos_β Nat.one_pos⟩ = pos := by
              dsimp only [f]
              have hidx : finCongr hlen_β ⟨β.events.length - 1, Nat.sub_lt hpos_β Nat.one_pos⟩ =
                  ⟨β.init.events.length - 1, Nat.sub_lt hne_i Nat.one_pos⟩ :=
                Fin.ext (by simp [hlen_β])
              rw [hidx, hlast_i]
            have hfac := embProb_iExt S hs hpos_β hlen_β f
            have hfInit_eq : (fun r : Fin β.init.events.length ↦
                f (finCongr hlen_β.symm r)) = fInit := by
              funext r; dsimp only [f]; simp
            have hse : S.events[f ⟨β.events.length - 1, Nat.sub_lt hpos_β Nat.one_pos⟩] =
                S.events[pos] := by simp [hflast]
            rw [hfInit_eq, hse, heq_i] at hfac
            rw [← hfac]
            exact S.embProb_le_maxPrEndingAt β hpos_β hf hflast
          · have h0 : S.maxPrEndingAt β.init pos = 0 :=
              le_antisymm (not_lt.mp hmi) (S.maxPrEndingAt_nonneg β.init pos)
            rw [h0, zero_mul]
            exact S.maxPrEndingAt_nonneg β pos
        · apply S.maxPrEndingAt_le β pos
            (mul_nonneg (S.maxPrEndingAt_nonneg β.init pos) ((S.events[pos]).prob_nonneg s.item))
          intro hne_β f hf hflast
          have hfac := embProb_iExt S hs hne_β hlen_β f
          let fInit : Fin β.init.events.length → Fin S.events.length :=
            fun r ↦ f (finCongr hlen_β.symm r)
          have hfInit : StrictMono fInit := fun a b hab ↦ hf hab
          have hlast_i : fInit ⟨β.init.events.length - 1, Nat.sub_lt hpos_init Nat.one_pos⟩ =
              pos := by
            dsimp only [fInit]
            have hidx : finCongr hlen_β.symm
                ⟨β.init.events.length - 1, Nat.sub_lt hpos_init Nat.one_pos⟩ =
                ⟨β.events.length - 1, Nat.sub_lt hne_β Nat.one_pos⟩ :=
              Fin.ext (by simp [hlen_β])
            rw [hidx, hflast]
          have hse : S.events[f ⟨β.events.length - 1, Nat.sub_lt hne_β Nat.one_pos⟩] =
              S.events[pos] := by simp [hflast]
          rw [hfac, hse]
          exact mul_le_mul_of_nonneg_right
            (S.embProb_le_maxPrEndingAt β.init hpos_init hfInit hlast_i)
            ((S.events[pos]).prob_nonneg s.item)

/-- The maximum value in the `SupCalc` DP array for nonempty `α` equals `S.maxPrSeq α`. -/
public theorem supCalcDP_max_eq_maxPrSeq [LinearOrder ι] (S : UncertainSeq ι)
    {α : Pattern ι} (hα : α.Nonempty) :
    listMaxReal ((List.finRange S.events.length).map (supCalcDP S α.toSteps)) = S.maxPrSeq α := by
  rw [S.maxPrSeq_eq_listMaxReal_maxPrEndingAt α hα]
  congr 1
  apply List.map_congr_left
  intro m _
  exact supCalcDP_eq_maxPrEndingAt S hα m

end SupCalcDP

end Papers.arxiv_2404_01347
