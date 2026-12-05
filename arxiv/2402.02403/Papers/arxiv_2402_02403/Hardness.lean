module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pei Yuan, Shengyu Zhang, "Full
   Characterization of the Depth Overhead for Quantum Circuit Compilation with Arbitrary Qubit
   Connectivity Constraint", arXiv:2402.02403, https://arxiv.org/abs/2402.02403, DOI:
   https://doi.org/10.22331/q-2025-05-28-1757. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_02403.HardnessDepthNP
public import Papers.arxiv_2402_02403.HardnessRouting

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.EqualityPrimitives
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# NP-Completeness of the Depth Overhead Decision Problem (Theorem 11, `thm:depthoverhead_npc`)

This module completes Appendix A of arXiv:2402.02403 by proving **Theorem 11**
(`thm:depthoverhead_npc`): deciding whether `doh(G, C) ≤ α` is NP-complete.

* `involutionDecompLeftList`, `involutionDecompRightList`: polynomial-time list implementation of
  the constructive involution decomposition `π = σ₁ * σ₂` from `Involution.lean`.
* `routingToDepthOverhead`: polynomial-time Karp reduction from `RoutingDecision` (Lemma 10) to
  `DepthOverheadDecision`, mapping `(G, π, k)` to a depth-1 SWAP circuit with `α = k` when
  `π² = 1` and a depth-2 SWAP circuit `[ofInvolution σ₂, ofInvolution σ₁]` with `α = k / 2`
  otherwise, proved exact via Equation (21) (`minCompliantDepth_swapCircuit_eq_routingDist`).
* `depthOverheadDecision_npComplete`: `NPComplete encDepthOverheadInstance DepthOverheadDecision`.
* `hardness_nonvacuous_witness`: concrete non-degenerate YES and NO witnesses for `RoutingDecision`
  and `DepthOverheadDecision`.
-/

public section

namespace Papers.arxiv_2402_02403

open Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime SimpleGraph

/-! ### Polynomial-Time Constructive Involution Decomposition on `List ℕ` -/

/-- Apply permutation table `p` (of length `n`) `m` times starting at `x`, clamped to `< n`. -/
private def permPowList (p : List ℕ) (m x : ℕ) : ℕ :=
  (List.range m).foldl
    (fun cur _ ↦ let y := p.getD cur 0; if y < p.length then y else 0) x

private theorem permPowList_zero (p : List ℕ) (x : ℕ) : permPowList p 0 x = x := rfl

private theorem permPowList_succ (p : List ℕ) (m x : ℕ) :
    permPowList p (m + 1) x =
      let y := p.getD (permPowList p m x) 0
      if y < p.length then y else 0 := by
  simp [permPowList, List.range_succ, List.foldl_append]

private theorem permPowList_eq_pow {n : ℕ} {p : List ℕ} {π : Equiv.Perm (Fin n)}
    (hp_len : p.length = n) (hp_get : ∀ i : Fin n, p.getD i.1 0 = (π i).1)
    (m : ℕ) (x : Fin n) :
    permPowList p m x.1 = ((π ^ m) x).1 := by
  induction m with
  | zero => simp [permPowList_zero]
  | succ m ih =>
    rw [permPowList_succ, ih, hp_get ((π ^ m) x), hp_len, ite_eq_left (Fin.isLt _), pow_succ',
      Equiv.Perm.mul_apply]

/-- List mirror of `orbitList π x`. -/
private def orbitListIdx (p : List ℕ) (x : ℕ) : List ℕ :=
  (List.range p.length).map fun k ↦ permPowList p k x

/-- List mirror of `cycleRep π x`. -/
private def cycleRepIdx (p : List ℕ) (x : ℕ) : ℕ :=
  (orbitListIdx p x).foldl min x

/-- List mirror of `cycleLen π x`. -/
private def cycleLenIdx (p : List ℕ) (x : ℕ) : ℕ :=
  ((List.range p.length).find? fun k ↦ decide (permPowList p (k + 1) x = x)).getD (p.length - 1) + 1

/-- List mirror of `cyclePos π x`. -/
private def cyclePosIdx (p : List ℕ) (x : ℕ) : ℕ :=
  ((List.range (cycleLenIdx p x)).find? fun k ↦
    decide (permPowList p k (cycleRepIdx p x) = x)).getD 0

/-- List mirror of `involutionDecompRightFun π x`. -/
private def decompRightIdx (p : List ℕ) (x : ℕ) : ℕ :=
  permPowList p (cycleLenIdx p x - 1 - cyclePosIdx p x) (cycleRepIdx p x)

/-- List mirror of `involutionDecompLeftFun π x` (avoiding `%` via `pos = 0` check). -/
private def decompLeftIdx (p : List ℕ) (x : ℕ) : ℕ :=
  let L := cycleLenIdx p x
  let pos := cyclePosIdx p x
  permPowList p (if pos = 0 then 0 else L - pos) (cycleRepIdx p x)

private theorem orbitListIdx_eq {n : ℕ} {p : List ℕ} {π : Equiv.Perm (Fin n)}
    (hp_len : p.length = n) (hp_get : ∀ i : Fin n, p.getD i.1 0 = (π i).1) (x : Fin n) :
    orbitListIdx p x.1 = (orbitList π x).map Fin.val := by
  rw [orbitList_eq_map]
  simp only [orbitListIdx, hp_len, List.map_map]
  refine List.map_congr_left fun k _ ↦ permPowList_eq_pow hp_len hp_get k x

private theorem foldl_min_map_val {n : ℕ} (l : List (Fin n)) (a : Fin n) :
    (l.map Fin.val).foldl min a.1 = (l.foldl min a).1 := by
  induction l generalizing a with
  | nil => rfl
  | cons b rest ih =>
    simp only [List.map_cons, List.foldl_cons]
    exact ih (min a b)

private theorem cycleRepIdx_eq {n : ℕ} {p : List ℕ} {π : Equiv.Perm (Fin n)}
    (hp_len : p.length = n) (hp_get : ∀ i : Fin n, p.getD i.1 0 = (π i).1) (x : Fin n) :
    cycleRepIdx p x.1 = (cycleRep π x).1 := by
  rw [cycleRepIdx, orbitListIdx_eq hp_len hp_get x, foldl_min_map_val, cycleRep_eq_foldl]

private theorem cycleLenIdx_eq {n : ℕ} {p : List ℕ} {π : Equiv.Perm (Fin n)}
    (hp_len : p.length = n) (hp_get : ∀ i : Fin n, p.getD i.1 0 = (π i).1) (x : Fin n) :
    cycleLenIdx p x.1 = cycleLen π x := by
  rw [cycleLenIdx, cycleLen_eq_find, hp_len]
  congr 2
  refine List.find?_congr fun k _ ↦ ?_
  simp [permPowList_eq_pow hp_len hp_get (k + 1) x, Fin.ext_iff]

private theorem cyclePosIdx_eq {n : ℕ} {p : List ℕ} {π : Equiv.Perm (Fin n)}
    (hp_len : p.length = n) (hp_get : ∀ i : Fin n, p.getD i.1 0 = (π i).1) (x : Fin n) :
    cyclePosIdx p x.1 = cyclePos π x := by
  rw [cyclePosIdx, cyclePos_eq_find, cycleLenIdx_eq hp_len hp_get x, cycleRepIdx_eq hp_len hp_get x]
  congr 1
  refine List.find?_congr fun k _ ↦ ?_
  simp [permPowList_eq_pow hp_len hp_get k (cycleRep π x), Fin.ext_iff]

private theorem decompRightIdx_eq {n : ℕ} {p : List ℕ} {π : Equiv.Perm (Fin n)}
    (hp_len : p.length = n) (hp_get : ∀ i : Fin n, p.getD i.1 0 = (π i).1) (x : Fin n) :
    decompRightIdx p x.1 = (involutionDecompRight π x).1 := by
  unfold decompRightIdx
  rw [cycleLenIdx_eq hp_len hp_get x, cyclePosIdx_eq hp_len hp_get x,
    cycleRepIdx_eq hp_len hp_get x, permPowList_eq_pow hp_len hp_get,
    involutionDecompRight_apply]

private theorem decompLeftIdx_eq {n : ℕ} {p : List ℕ} {π : Equiv.Perm (Fin n)}
    (hp_len : p.length = n) (hp_get : ∀ i : Fin n, p.getD i.1 0 = (π i).1) (x : Fin n) :
    decompLeftIdx p x.1 = (involutionDecompLeft π x).1 := by
  unfold decompLeftIdx
  dsimp only
  rw [cycleLenIdx_eq hp_len hp_get x, cyclePosIdx_eq hp_len hp_get x,
    cycleRepIdx_eq hp_len hp_get x, permPowList_eq_pow hp_len hp_get,
    involutionDecompLeft_apply]
  have hpos_lt : cyclePos π x < cycleLen π x := cyclePos_lt_cycleLen π x
  by_cases h0 : cyclePos π x = 0
  · simp [h0]
  · rw [ite_eq_right h0, Nat.mod_eq_of_lt (by omega)]

/-! ### Polynomial-Time Certificates for Involution Decomposition -/

private theorem computableInPolyTime_permPowList :
    ComputableInPolyTime (fun q : (List ℕ × ℕ) × ℕ ↦ permPowList q.1.1 q.1.2 q.2)
      (encPair (encPair (encList encUnary) encUnary) encUnary) encUnary := by
  let encIn := encPair (encPair (encList encUnary) encUnary) encUnary
  have hstep : ComputableInPolyTime
      (fun r : (List ℕ × ℕ) × ℕ ↦
        let y := r.1.1.getD r.1.2 0
        if y < r.1.1.length then y else 0)
      (encPair (encPair (encList encUnary) encUnary) encUnary) encUnary := by
    fun_prop
  have hbound : PolyBounded (fun q : (List ℕ × ℕ) × ℕ ↦ (encIn q).length)
      (fun q ↦ q.1.1.length + q.2) := by
    have h1 : ComputableInPolyTime (fun q : (List ℕ × ℕ) × ℕ ↦ q.1.1.length) encIn encUnary := by
      fun_prop
    have h2 : ComputableInPolyTime (fun q : (List ℕ × ℕ) × ℕ ↦ q.2) encIn encUnary := by
      fun_prop
    obtain ⟨c1, d1, hc1⟩ := h1.polyBounded.exists_le
    obtain ⟨c2, d2, hc2⟩ := h2.polyBounded.exists_le
    refine PolyBounded.of_forall_le (c1 + c2) (d1 + d2) fun q ↦ ?_
    have hA := hc1 q
    have hB := hc2 q
    have hbase : 1 ≤ (encIn q).length + 1 := Nat.succ_pos _
    have hp1 : ((encIn q).length + 1) ^ d1 ≤ ((encIn q).length + 1) ^ (d1 + d2) :=
      Nat.pow_le_pow_right hbase (by omega)
    have hp2 : ((encIn q).length + 1) ^ d2 ≤ ((encIn q).length + 1) ^ (d1 + d2) :=
      Nat.pow_le_pow_right hbase (by omega)
    nlinarith
  refine foldlWith (encA := encUnary) (encB := encUnary)
    (step := fun (p : List ℕ) (cur : ℕ) (_ : ℕ) ↦
      let y := p.getD cur 0; if y < p.length then y else 0)
    (by fun_prop) (by fun_prop) (by fun_prop) hstep hbound fun q i _ ↦ ?_
  have hle : ∀ (l : List ℕ) (x : ℕ),
      l.foldl (fun cur _ ↦ let y := q.1.1.getD cur 0; if y < q.1.1.length then y else 0) x ≤
        q.1.1.length + x := by
    intro l
    induction l with
    | nil => intro x; simp
    | cons _ rest ih =>
      intro x
      simp only [List.foldl_cons]
      have h1 : (let y := q.1.1.getD x 0; if y < q.1.1.length then y else 0) ≤ q.1.1.length := by
        dsimp only; split_ifs <;> omega
      have hrest : ∀ (m : List ℕ) (a : ℕ), a ≤ q.1.1.length →
          m.foldl (fun cur _ ↦ let y := q.1.1.getD cur 0; if y < q.1.1.length then y else 0) a ≤
            q.1.1.length := by
        intro m
        induction m with
        | nil => intro a ha; exact ha
        | cons _ t iht =>
          intro a _
          refine iht _ ?_
          dsimp only; split_ifs <;> omega
      exact (hrest rest _ h1).trans (Nat.le_add_right _ _)
  simp only [encUnary_apply, List.length_replicate]
  exact hle ((List.range q.1.2).take i) q.2

private theorem computableInPolyTime_orbitListIdx :
    ComputableInPolyTime (fun q : List ℕ × ℕ ↦ orbitListIdx q.1 q.2)
      (encPair (encList encUnary) encUnary) (encList encUnary) := by
  unfold orbitListIdx
  exact mapWithInput (by fun_prop)
    (computableInPolyTime_permPowList.comp
      ((((fst _ _).comp (fst _ _)).prod (snd _ _)).prod ((snd _ _).comp (fst _ _))))

private theorem computableInPolyTime_cycleRepIdx :
    ComputableInPolyTime (fun q : List ℕ × ℕ ↦ cycleRepIdx q.1 q.2)
      (encPair (encList encUnary) encUnary) encUnary := by
  unfold cycleRepIdx
  have hstep : ComputableInPolyTime (fun r : ℕ × ℕ ↦ min r.1 r.2)
      (encPair encUnary encUnary) encUnary := by
    have heq : (fun r : ℕ × ℕ ↦ min r.1 r.2) = fun r ↦ if r.1 ≤ r.2 then r.1 else r.2 := by
      funext r; exact min_def r.1 r.2
    rw [heq]
    fun_prop
  have hbound : PolyBounded (fun q : List ℕ × ℕ ↦ (encPair (encList encUnary) encUnary q).length)
      (fun q ↦ q.2) := by
    have h2 : ComputableInPolyTime (fun q : List ℕ × ℕ ↦ q.2)
        (encPair (encList encUnary) encUnary) encUnary := by fun_prop
    exact h2.polyBounded
  refine foldl' (encA := encUnary) (encL := encList encUnary) (encB := encUnary)
    (step := min) computableInPolyTime_orbitListIdx (snd _ _) hstep hbound fun q i _ ↦ ?_
  have hle : ∀ (l : List ℕ) (a : ℕ), l.foldl min a ≤ a := by
    intro l
    induction l with
    | nil => intro a; exact le_rfl
    | cons b t ih => intro a; exact (ih (min a b)).trans (min_le_left a b)
  simp only [encUnary_apply, List.length_replicate]
  exact hle _ q.2

private theorem computableInPolyTime_cycleLenIdx :
    ComputableInPolyTime (fun q : List ℕ × ℕ ↦ cycleLenIdx q.1 q.2)
      (encPair (encList encUnary) encUnary) encUnary := by
  unfold cycleLenIdx
  have hfind : ComputableInPolyTime
      (fun q : List ℕ × ℕ ↦
        (List.range q.1.length).find? fun k ↦ decide (permPowList q.1 (k + 1) q.2 = q.2))
      (encPair (encList encUnary) encUnary) (encOption encUnary) := by
    have hsucc : ComputableInPolyTime (fun r : (List ℕ × ℕ) × ℕ ↦ r.2 + 1)
        (encPair (encPair (encList encUnary) encUnary) encUnary) encUnary := by fun_prop
    exact findWithInput (by fun_prop)
      ((computableInPolyTime_permPowList.comp
        ((((fst _ _).comp (fst _ _)).prod hsucc).prod ((snd _ _).comp (fst _ _)))).decide_eq'
        ((snd _ _).comp (fst _ _)))
  have hget : ComputableInPolyTime
      (fun q : List ℕ × ℕ ↦
        ((List.range q.1.length).find? fun k ↦
          decide (permPowList q.1 (k + 1) q.2 = q.2)).getD (q.1.length - 1))
      (encPair (encList encUnary) encUnary) encUnary :=
    optionGetDWithInput hfind (by fun_prop)
  fun_prop

private theorem computableInPolyTime_cyclePosIdx :
    ComputableInPolyTime (fun q : List ℕ × ℕ ↦ cyclePosIdx q.1 q.2)
      (encPair (encList encUnary) encUnary) encUnary := by
  unfold cyclePosIdx
  have hrange : ComputableInPolyTime
      (fun q : List ℕ × ℕ ↦ List.range (cycleLenIdx q.1 q.2))
      (encPair (encList encUnary) encUnary) (encList encUnary) :=
    range.comp computableInPolyTime_cycleLenIdx
  have hfind : ComputableInPolyTime
      (fun q : List ℕ × ℕ ↦
        (List.range (cycleLenIdx q.1 q.2)).find? fun k ↦
          decide (permPowList q.1 k (cycleRepIdx q.1 q.2) = q.2))
      (encPair (encList encUnary) encUnary) (encOption encUnary) :=
    findWithInput hrange
      ((computableInPolyTime_permPowList.comp
        ((((fst _ _).comp (fst _ _)).prod (snd _ _)).prod
          (computableInPolyTime_cycleRepIdx.comp (fst _ _)))).decide_eq'
        ((snd _ _).comp (fst _ _)))
  exact optionGetDWithInput hfind (const 0)

private theorem computableInPolyTime_decompRightIdx :
    ComputableInPolyTime (fun q : List ℕ × ℕ ↦ decompRightIdx q.1 q.2)
      (encPair (encList encUnary) encUnary) encUnary := by
  unfold decompRightIdx
  have hexp : ComputableInPolyTime
      (fun q : List ℕ × ℕ ↦ cycleLenIdx q.1 q.2 - 1 - cyclePosIdx q.1 q.2)
      (encPair (encList encUnary) encUnary) encUnary :=
    unary_sub' (unary_sub' computableInPolyTime_cycleLenIdx (const 1))
      computableInPolyTime_cyclePosIdx
  exact computableInPolyTime_permPowList.comp
    (((fst _ _).prod hexp).prod computableInPolyTime_cycleRepIdx)

private theorem computableInPolyTime_decompLeftIdx :
    ComputableInPolyTime (fun q : List ℕ × ℕ ↦ decompLeftIdx q.1 q.2)
      (encPair (encList encUnary) encUnary) encUnary := by
  unfold decompLeftIdx
  have hexp : ComputableInPolyTime
      (fun q : List ℕ × ℕ ↦
        if cyclePosIdx q.1 q.2 = 0 then 0 else cycleLenIdx q.1 q.2 - cyclePosIdx q.1 q.2)
      (encPair (encList encUnary) encUnary) encUnary := by
    have hcond : ComputableInPolyTime
        (fun q : List ℕ × ℕ ↦ decide (cyclePosIdx q.1 q.2 = 0))
        (encPair (encList encUnary) encUnary) encBool :=
      computableInPolyTime_cyclePosIdx.decide_eq' (const 0)
    have hsub : ComputableInPolyTime
        (fun q : List ℕ × ℕ ↦ cycleLenIdx q.1 q.2 - cyclePosIdx q.1 q.2)
        (encPair (encList encUnary) encUnary) encUnary :=
      unary_sub' computableInPolyTime_cycleLenIdx computableInPolyTime_cyclePosIdx
    fun_prop
  exact computableInPolyTime_permPowList.comp
    (((fst _ _).prod hexp).prod computableInPolyTime_cycleRepIdx)

/-! ### Involution SWAP Layer Construction and Karp Reduction -/

/-- Build the unconstrained depth-1 SWAP layer code for an involution table `σ : List ℕ`. -/
def involutionLayerCode (σ : List ℕ) : LayerCode :=
  ((List.range σ.length).filter fun i ↦ decide (i < σ.getD i 0)).map
    fun i ↦ ⟨4, i, σ.getD i 0⟩

private theorem computableInPolyTime_involutionLayerCode :
    ComputableInPolyTime involutionLayerCode (encList encUnary) (encList encGateCode) := by
  unfold involutionLayerCode
  fun_prop

private theorem involutionLayerCode_spec {n : ℕ} {σ : List ℕ} {π : Equiv.Perm (Fin n)}
    (hσ_len : σ.length = n) (hσ_get : ∀ i : Fin n, σ.getD i.1 0 = (π i).1)
    (hinv : IsInvolution π) :
    ∃ hL : ValidLayerCode n (involutionLayerCode σ),
      (LayerCode.toLayer (involutionLayerCode σ) hL).IsSwapLayer ∧
        (LayerCode.toLayer (involutionLayerCode σ) hL).swapPerm = π := by
  have hval_g : ∀ g ∈ involutionLayerCode σ, ValidGateCode n g := by
    intro g hg
    rcases List.mem_map.mp hg with ⟨i, hi, rfl⟩
    rcases List.mem_filter.mp hi with ⟨hir, hlt⟩
    have hi_lt : i < n := by rw [← hσ_len]; exact List.mem_range.mp hir
    have hj_eq : σ.getD i 0 = (π ⟨i, hi_lt⟩).1 := hσ_get ⟨i, hi_lt⟩
    refine Or.inr ⟨Or.inr rfl, hi_lt, by rw [hj_eq]; exact (π ⟨i, hi_lt⟩).2, ?_⟩
    exact Nat.ne_of_lt (of_decide_eq_true hlt)
  have hnd : ((involutionLayerCode σ).flatMap gateCodeWires).Nodup := by
    unfold involutionLayerCode
    rw [List.flatMap_map, List.nodup_flatMap]
    refine ⟨fun i hi ↦ ?_, ?_⟩
    · rcases List.mem_filter.mp hi with ⟨_, hlt⟩
      have hne : i ≠ σ.getD i 0 := Nat.ne_of_lt (of_decide_eq_true hlt)
      rw [gateCodeWires_of_ge (by dsimp; omega)]
      simp only [List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
        List.nodup_nil, and_true]
      exact hne
    · have hnd_f : ((List.range σ.length).filter fun i ↦ decide (i < σ.getD i 0)).Nodup :=
        List.nodup_range.filter _
      rw [List.pairwise_iff_getElem]
      intro a b ha hb hab x hx1 hx2
      set l := (List.range σ.length).filter fun i ↦ decide (i < σ.getD i 0)
      have ha_m := List.mem_filter.mp (List.getElem_mem ha)
      have hb_m := List.mem_filter.mp (List.getElem_mem hb)
      have hla : l[a] < n := by rw [← hσ_len]; exact List.mem_range.mp ha_m.1
      have hlb : l[b] < n := by rw [← hσ_len]; exact List.mem_range.mp hb_m.1
      have hlt_a : l[a] < (π ⟨l[a], hla⟩).1 := by
        rw [← hσ_get ⟨l[a], hla⟩]; exact of_decide_eq_true ha_m.2
      have hlt_b : l[b] < (π ⟨l[b], hlb⟩).1 := by
        rw [← hσ_get ⟨l[b], hlb⟩]; exact of_decide_eq_true hb_m.2
      have hne_ab : l[a] ≠ l[b] := fun h ↦ Nat.ne_of_lt hab (Fin.mk.inj
        ((List.nodup_iff_injective_get.mp hnd_f) (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) h))
      dsimp only at hx1 hx2
      rw [gateCodeWires_of_ge (by dsimp; omega)] at hx1 hx2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx1 hx2
      rw [hσ_get ⟨l[a], hla⟩] at hx1
      rw [hσ_get ⟨l[b], hlb⟩] at hx2
      rcases hx1 with rfl | rfl <;> rcases hx2 with h | h
      · exact hne_ab h
      · have h' : l[a] = (π ⟨l[b], hlb⟩).1 := h
        have hfin : (⟨l[a], hla⟩ : Fin n) = π ⟨l[b], hlb⟩ := Fin.ext h'
        have happ := congrArg π hfin
        rw [isInvolution_iff.mp hinv] at happ
        have hv : (π ⟨l[a], hla⟩).1 = l[b] := congrArg Fin.val happ
        omega
      · have h' : (π ⟨l[a], hla⟩).1 = l[b] := h
        have hfin : π ⟨l[a], hla⟩ = ⟨l[b], hlb⟩ := Fin.ext h'
        have happ := congrArg π hfin
        rw [isInvolution_iff.mp hinv] at happ
        have hv : l[a] = (π ⟨l[b], hlb⟩).1 := congrArg Fin.val happ
        omega
      · exact hne_ab (congrArg Fin.val (π.injective (Fin.ext h)))
  have hL : ValidLayerCode n (involutionLayerCode σ) := ⟨hval_g, hnd⟩
  have hsw : (LayerCode.toLayer (involutionLayerCode σ) hL).IsSwapLayer := by
    rw [LayerCode.isSwapLayer_toLayer_iff]
    intro g hg
    rcases List.mem_map.mp hg with ⟨_, _, rfl⟩
    rfl
  refine ⟨hL, hsw, ?_⟩
  have hfin_eq : ((List.range σ.length).filter fun i ↦ decide (i < σ.getD i 0)) =
      ((List.finRange n).filter fun u : Fin n ↦ decide (u < π u)).map Fin.val := by
    rw [hσ_len]
    have hr : List.range n = (List.finRange n).map Fin.val := by
      apply List.ext_getElem (by simp)
      intro i hi1 hi2
      simp
    rw [hr, List.filter_map]
    congr 1
    refine List.filter_congr fun u _ ↦ ?_
    rw [Function.comp_apply, hσ_get u]
    rfl
  have hinv_eq : involutionLayerCode σ =
      ((List.finRange n).filter fun u : Fin n ↦ decide (u < π u)).map
        fun u ↦ GateCode.mk 4 u.1 (π u).1 := by
    unfold involutionLayerCode
    rw [hfin_eq, List.map_map]
    refine List.map_congr_left fun u _ ↦ ?_
    simp only [Function.comp_apply]
    congr 1
    exact hσ_get u
  have haux : ∀ (us : List (Fin n)) (hnd_u : us.Nodup) (hlt_u : ∀ u ∈ us, u < π u)
      (hv : ValidLayerCode n (us.map fun u ↦ GateCode.mk 4 u.1 (π u).1)) (x : Fin n),
      (LayerCode.toLayer (us.map fun u ↦ GateCode.mk 4 u.1 (π u).1) hv).swapPerm x =
        if x ∈ us ∨ π x ∈ us then π x else x := by
    intro us
    induction us with
    | nil =>
      intro _ _ hv x
      change (LayerCode.toLayer ([] : LayerCode) hv).swapPerm x = _
      rw [LayerCode.toLayer_nil, Layer.swapPerm_eq_one_of_gates_nil (Layer.gates_empty n)]
      simp
    | cons u rest ih =>
      intro hnd_u hlt_u hv x
      rcases List.nodup_cons.mp hnd_u with ⟨hu_not, hnd_r⟩
      have hlt_head : u < π u := hlt_u u List.mem_cons_self
      have hlt_r : ∀ v ∈ rest, v < π v := fun v hv' ↦ hlt_u v (List.mem_cons_of_mem _ hv')
      have hv_r : ValidLayerCode n (rest.map fun v ↦ GateCode.mk 4 v.1 (π v).1) :=
        ⟨fun g hg ↦ hv.1 g (List.mem_cons_of_mem _ hg),
          (List.nodup_append.mp (by simpa [List.flatMap_cons] using hv.2)).2.1⟩
      have hg_v : ValidGateCode n (GateCode.mk 4 u.1 (π u).1) :=
        hv.1 _ List.mem_cons_self
      have hne_u : u ≠ π u := ne_of_lt hlt_head
      have hg_op : (GateCode.mk 4 u.1 (π u).1).toGateOp hg_v = GateOp.swap u (π u) hne_u :=
        GateCode.toGateOp_tag4 hg_v rfl u.2 (π u).2 hne_u
      have hsp_c : (LayerCode.toLayer ((u :: rest).map fun u ↦ GateCode.mk 4 u.1 (π u).1)
          hv).swapPerm =
          (LayerCode.toLayer (rest.map fun v ↦ GateCode.mk 4 v.1 (π v).1) hv_r).swapPerm *
            ((GateCode.mk 4 u.1 (π u).1).toGateOp hg_v).swapPerm :=
        LayerCode.toLayer_cons_swapPerm _ _ hv hv_r
      rw [hsp_c, Equiv.Perm.mul_apply, hg_op, GateOp.swapPerm_swap]
      have hpiu_not : π u ∉ rest := by
        intro hmem
        have hlt2 := hlt_r (π u) hmem
        rw [isInvolution_iff.mp hinv] at hlt2
        exact lt_asymm hlt_head hlt2
      have hinv_u : π (π u) = u := isInvolution_iff.mp hinv u
      by_cases hxu : x = u
      · subst hxu
        rw [Equiv.swap_apply_left, ih hnd_r hlt_r hv_r (π x)]
        simp [hu_not, hpiu_not, hinv_u]
      · by_cases hxpu : x = π u
        · subst hxpu
          rw [Equiv.swap_apply_right, ih hnd_r hlt_r hv_r u]
          simp [hu_not, hpiu_not, hinv_u]
        · rw [Equiv.swap_apply_of_ne_of_ne hxu hxpu, ih hnd_r hlt_r hv_r x]
          have hpxu : π x ≠ u := fun h ↦ hxpu (by rw [← h, isInvolution_iff.mp hinv])
          simp [hxu, hpxu]
  have hv_f : ValidLayerCode n (((List.finRange n).filter fun u : Fin n ↦ decide (u < π u)).map
      fun u ↦ GateCode.mk 4 u.1 (π u).1) := hinv_eq ▸ hL
  have hsame : ∀ (L₁ L₂ : LayerCode) (h : L₁ = L₂) (h1 : ValidLayerCode n L₁)
      (h2 : ValidLayerCode n L₂), LayerCode.toLayer L₁ h1 = LayerCode.toLayer L₂ h2 := by
    intro L₁ L₂ h; subst h; intros; rfl
  rw [hsame _ _ hinv_eq hL hv_f]
  ext x
  rw [haux _ ((List.nodup_finRange n).filter _)
    (fun u hu ↦ of_decide_eq_true (List.mem_filter.mp hu).2) hv_f x]
  rcases lt_trichotomy x (π x) with hlt | heq | hgt
  · have hm : x ∈ (List.finRange n).filter fun u : Fin n ↦ decide (u < π u) :=
      List.mem_filter.mpr ⟨List.mem_finRange x, decide_eq_true hlt⟩
    simp [hm]
  · simp [← heq]
  · have hlt' : π x < π (π x) := by rwa [isInvolution_iff.mp hinv]
    have hm : π x ∈ (List.finRange n).filter fun u : Fin n ↦ decide (u < π u) :=
      List.mem_filter.mpr ⟨List.mem_finRange (π x), decide_eq_true hlt'⟩
    simp [hm]

/-- Fixed NO-instance of `DepthOverheadDecision`: single-vertex graph `P₁`, depth-1 Hadamard gate
on qubit `0`, threshold `α = 0` (`doh(P₁, [H₀]) = 1 > 0`). -/
def noDepthOverheadInstance : DepthOverheadInstance where
  graph := ⟨[0], []⟩
  circuit := [[⟨0, 0, 0⟩]]
  alpha := 0

/-- `noDepthOverheadInstance` is not in `DepthOverheadDecision`. -/
theorem noDepthOverheadInstance_not_mem :
    noDepthOverheadInstance ∉ DepthOverheadDecision := by
  rw [mem_depthOverheadDecision_iff]
  rintro ⟨_, hvalid, _, hdoh⟩
  have hlen1 : noDepthOverheadInstance.graph.distinctVertices.length = 1 := by
    have hdv : noDepthOverheadInstance.graph.distinctVertices = [0] := by
      simp only [noDepthOverheadInstance, Cslib.Complexity.Graph.distinctVertices]
      decide
    rw [hdv]; rfl
  have hmin_ge : 1 ≤ LayeredCircuit.minCompliantDepth
      (graphOnFin noDepthOverheadInstance.graph)
      (CircuitCode.toLayeredCircuit noDepthOverheadInstance.circuit hvalid) := by
    have hex : ∃ C', LayeredCircuit.IsCompliant (graphOnFin noDepthOverheadInstance.graph) C' ∧
        LayeredCircuit.SwapEquiv C'
          (CircuitCode.toLayeredCircuit noDepthOverheadInstance.circuit hvalid) := by
      refine ⟨CircuitCode.toLayeredCircuit noDepthOverheadInstance.circuit hvalid,
        LayeredCircuit.isCompliant_of_forall fun L _ ↦ Layer.IsCompliant.of_forall fun g _ ↦ ?_,
        LayeredCircuit.SwapEquiv.refl _⟩
      cases g with
      | single _ _ => simp
      | two _ p q hne => exfalso; exact hne (Fin.ext (by omega))
      | swap p q hne => exfalso; exact hne (Fin.ext (by omega))
    obtain ⟨C', hd', _, heq'⟩ := LayeredCircuit.exists_compliant_eq_minCompliantDepth hex
    rw [← hd']
    cases C' with
    | nil =>
      have hsim := LayeredCircuit.SwapEquiv.iff_swapSim.mp heq'
      have hnil_v : ValidCircuitCode noDepthOverheadInstance.graph.distinctVertices.length [] :=
        fun _ h ↦ nomatch h
      change LayeredCircuit.SwapSim 1 1 []
        (CircuitCode.toLayeredCircuit [[⟨0, 0, 0⟩]] hvalid) at hsim
      rw [CircuitCode.toLayeredCircuit_cons [⟨0, 0, 0⟩] [] hvalid hnil_v,
        LayeredCircuit.SwapSim.cons_iff] at hsim
      rcases hsim with ⟨C₁', C₂', σ_mid, hnil, hcls, _⟩
      have h1 : C₁' = [] := (List.append_eq_nil_iff.mp hnil.symm).1
      subst h1
      obtain ⟨hperm, _⟩ := LayeredCircuit.CompiledLayerSim.iff.mp hcls
      simp only [LayeredCircuit.extractNonSwap_nil_fst, List.nil_perm] at hperm
      have hLnil_v : ValidLayerCode noDepthOverheadInstance.graph.distinctVertices.length [] :=
        ⟨(fun _ h ↦ nomatch h), List.nodup_nil⟩
      rw [LayerCode.toLayer_cons_nonSwapGates ⟨0, 0, 0⟩ [] _ hLnil_v] at hperm
      simp at hperm
    | cons _ _ => simp
  rw [LayeredCircuit.depthOverheadCircuit_eq, CircuitCode.depth_toLayeredCircuit] at hdoh
  have hclen : noDepthOverheadInstance.circuit.length = 1 := rfl
  have halpha : (noDepthOverheadInstance.alpha : ℝ) = 0 := by simp [noDepthOverheadInstance]
  rw [hclen, halpha, Nat.cast_one, div_one] at hdoh
  have h1r : (1 : ℝ) ≤ (LayeredCircuit.minCompliantDepth
      (graphOnFin noDepthOverheadInstance.graph)
      (CircuitCode.toLayeredCircuit noDepthOverheadInstance.circuit hvalid) : ℝ) :=
    Nat.one_le_cast.mpr hmin_ge
  linarith

/-- Test whether a permutation index table `p` is an involution (`p[p[i]] = i` for all `i`). -/
private def isInvolListBool (p : List ℕ) : Bool :=
  (List.range p.length).all fun i ↦ decide (p.getD (p.getD i 0) 0 = i)

private theorem computableInPolyTime_isInvolListBool :
    ComputableInPolyTime isInvolListBool (encList encUnary) encBool := by
  unfold isInvolListBool
  fun_prop

/-- Polynomial-time Karp reduction from `RoutingDecision` (Lemma 10) to `DepthOverheadDecision`
(Theorem 11, Appendix A of arXiv:2402.02403):
* If `π² = 1`, emit depth-1 SWAP circuit `[involutionLayerCode p]` with `α = k`.
* Otherwise, emit depth-2 SWAP circuit `[involutionLayerCode σ₂, involutionLayerCode σ₁]` from the
  constructive involution decomposition `π = σ₁ * σ₂` with `α = k / 2`. -/
def routingToDepthOverhead (x : RoutingInstance) : DepthOverheadInstance :=
  if isConnectedBool x.graph && isPermOfBool x.graph x.perm && decide (3 ≤ x.k) then
    let p := x.perm.map fun v ↦ x.graph.distinctVertices.idxOf v
    if isInvolListBool p then
      ⟨x.graph, [involutionLayerCode p], (x.k : ℚ)⟩
    else
      let σ₁ := (List.range p.length).map fun i ↦ decompLeftIdx p i
      let σ₂ := (List.range p.length).map fun i ↦ decompRightIdx p i
      ⟨x.graph, [involutionLayerCode σ₂, involutionLayerCode σ₁], (x.k : ℚ) / 2⟩
  else
    noDepthOverheadInstance

/-- `routingToDepthOverhead` is computable in polynomial time. -/
theorem computableInPolyTime_routingToDepthOverhead :
    ComputableInPolyTime routingToDepthOverhead encRoutingInstance encDepthOverheadInstance := by
  unfold routingToDepthOverhead
  have hcond : ComputableInPolyTime
      (fun x : RoutingInstance ↦
        isConnectedBool x.graph && isPermOfBool x.graph x.perm && decide (3 ≤ x.k))
      encRoutingInstance encBool := by fun_prop
  have hp : ComputableInPolyTime
      (fun x : RoutingInstance ↦ x.perm.map fun v ↦ x.graph.distinctVertices.idxOf v)
      encRoutingInstance (encList encUnary) := by fun_prop
  have hisInv : ComputableInPolyTime
      (fun x : RoutingInstance ↦
        isInvolListBool (x.perm.map fun v ↦ x.graph.distinctVertices.idxOf v))
      encRoutingInstance encBool :=
    computableInPolyTime_isInvolListBool.comp hp
  have hL_inv : ComputableInPolyTime
      (fun x : RoutingInstance ↦
        [involutionLayerCode (x.perm.map fun v ↦ x.graph.distinctVertices.idxOf v)])
      encRoutingInstance encCircuitCode :=
    cons' (computableInPolyTime_involutionLayerCode.comp hp) (const [])
  have hσ₁ : ComputableInPolyTime
      (fun x : RoutingInstance ↦
        let p := x.perm.map fun v ↦ x.graph.distinctVertices.idxOf v
        (List.range p.length).map fun i ↦ decompLeftIdx p i)
      encRoutingInstance (encList encUnary) :=
    mapWithInput ((range.comp (length encUnary)).comp hp)
      (computableInPolyTime_decompLeftIdx.comp ((hp.comp (fst _ _)).prod (snd _ _)))
  have hσ₂ : ComputableInPolyTime
      (fun x : RoutingInstance ↦
        let p := x.perm.map fun v ↦ x.graph.distinctVertices.idxOf v
        (List.range p.length).map fun i ↦ decompRightIdx p i)
      encRoutingInstance (encList encUnary) :=
    mapWithInput ((range.comp (length encUnary)).comp hp)
      (computableInPolyTime_decompRightIdx.comp ((hp.comp (fst _ _)).prod (snd _ _)))
  have hC2 : ComputableInPolyTime
      (fun x : RoutingInstance ↦
        let p := x.perm.map fun v ↦ x.graph.distinctVertices.idxOf v
        let σ₁ := (List.range p.length).map fun i ↦ decompLeftIdx p i
        let σ₂ := (List.range p.length).map fun i ↦ decompRightIdx p i
        [involutionLayerCode σ₂, involutionLayerCode σ₁])
      encRoutingInstance encCircuitCode :=
    cons' (computableInPolyTime_involutionLayerCode.comp hσ₂)
      (cons' (computableInPolyTime_involutionLayerCode.comp hσ₁) (const []))
  have hcase1 : ComputableInPolyTime
      (fun x : RoutingInstance ↦
        DepthOverheadInstance.mk x.graph
          [involutionLayerCode (x.perm.map fun v ↦ x.graph.distinctVertices.idxOf v)] (x.k : ℚ))
      encRoutingInstance encDepthOverheadInstance :=
    computableInPolyTime_depthOverheadInstance_mk (by fun_prop) hL_inv (by fun_prop)
  have hcase2 : ComputableInPolyTime
      (fun x : RoutingInstance ↦
        let p := x.perm.map fun v ↦ x.graph.distinctVertices.idxOf v
        let σ₁ := (List.range p.length).map fun i ↦ decompLeftIdx p i
        let σ₂ := (List.range p.length).map fun i ↦ decompRightIdx p i
        DepthOverheadInstance.mk x.graph [involutionLayerCode σ₂, involutionLayerCode σ₁]
          ((x.k : ℚ) / 2))
      encRoutingInstance encDepthOverheadInstance :=
    computableInPolyTime_depthOverheadInstance_mk (by fun_prop) hC2
      (rat_div' (by fun_prop) (const 2))
  have hinner : ComputableInPolyTime
      (fun x : RoutingInstance ↦
        let p := x.perm.map fun v ↦ x.graph.distinctVertices.idxOf v
        if isInvolListBool p then
          DepthOverheadInstance.mk x.graph [involutionLayerCode p] (x.k : ℚ)
        else
          let σ₁ := (List.range p.length).map fun i ↦ decompLeftIdx p i
          let σ₂ := (List.range p.length).map fun i ↦ decompRightIdx p i
          DepthOverheadInstance.mk x.graph [involutionLayerCode σ₂, involutionLayerCode σ₁]
            ((x.k : ℚ) / 2))
      encRoutingInstance encDepthOverheadInstance :=
    ite' hisInv hcase1 hcase2
  exact ite' hcond hinner (const noDepthOverheadInstance)

/-- Exact correctness of `routingToDepthOverhead` (Appendix A, Eq. `eq:npc-reduction`). -/
theorem routingToDepthOverhead_mem_iff (x : RoutingInstance) :
    routingToDepthOverhead x ∈ DepthOverheadDecision ↔ x ∈ RoutingDecision := by
  by_cases hpre :
      (isConnectedBool x.graph && isPermOfBool x.graph x.perm && decide (3 ≤ x.k)) = true
  · have hpre' := hpre
    simp only [Bool.and_eq_true, isConnectedBool_eq_true_iff, isPermOfBool_eq_true_iff,
      decide_eq_true_eq] at hpre'
    rcases hpre' with ⟨⟨hconn, hperm⟩, hk3⟩
    set n := x.graph.distinctVertices.length
    set π_ind : Equiv.Perm {v // v ∈ x.graph.vertices} := permToEquiv x.graph x.perm hperm
    set π : Equiv.Perm (Fin n) := Equiv.permCongr x.graph.vertexEquiv.symm π_ind
    let p : List ℕ := x.perm.map fun v ↦ x.graph.distinctVertices.idxOf v
    have hp_len : p.length = n := by simp [p, hperm.length_eq, n]
    have hp_get : ∀ i : Fin n, p.getD i.1 0 = (π i).1 := by
      intro i
      have hi : i.1 < x.perm.length := by rw [hperm.length_eq]; exact i.2
      rw [List.getD_eq_getElem _ _ (by simp [p, hi]), List.getElem_map]
      have hval := permToEquiv_vertexEquiv hperm i
      rw [List.getD_eq_getElem _ _ hi] at hval
      have hidx : (π i).1 = x.graph.distinctVertices.idxOf (π_ind (x.graph.vertexEquiv i) : ℕ) := by
        have hv : x.graph.vertexEquiv (π i) = π_ind (x.graph.vertexEquiv i) := by
          simp [π, Equiv.permCongr_apply]
        have hsub := congrArg Subtype.val hv
        rw [x.graph.vertexEquiv_apply, List.getD_eq_getElem _ _ (π i).2] at hsub
        rw [← hsub, List.Nodup.idxOf_getElem x.graph.nodup_distinctVertices]
      rw [hidx, hval]
    have hrt_eq : routingDist (graphOnFin x.graph) π = routingDist x.graph.induced π_ind :=
      routingDist_graphOnFin x.graph π_ind
    unfold routingToDepthOverhead
    rw [ite_eq_left hpre]
    change (if isInvolListBool p then
        DepthOverheadInstance.mk x.graph [involutionLayerCode p] (x.k : ℚ)
      else
        let σ₁ := (List.range p.length).map fun i ↦ decompLeftIdx p i
        let σ₂ := (List.range p.length).map fun i ↦ decompRightIdx p i
        DepthOverheadInstance.mk x.graph [involutionLayerCode σ₂, involutionLayerCode σ₁]
          ((x.k : ℚ) / 2)) ∈ DepthOverheadDecision ↔ x ∈ RoutingDecision
    rw [mem_routingDecision_iff]
    have hRHS : (x.graph.induced.Connected ∧ ∃ hperm' : IsPermOf x.graph x.perm,
        3 ≤ x.k ∧ routingDist x.graph.induced (permToEquiv x.graph x.perm hperm') ≤ x.k) ↔
        routingDist (graphOnFin x.graph) π ≤ x.k := by
      constructor
      · rintro ⟨_, _, _, hd⟩; rwa [hrt_eq]
      · intro hd; exact ⟨hconn, hperm, hk3, hrt_eq ▸ hd⟩
    rw [hRHS]
    split_ifs with hinvB
    · have hinv : IsInvolution π := by
        simp only [isInvolListBool, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hinvB
        rw [isInvolution_iff]
        intro i
        have hi := hinvB i.1 (by rw [hp_len]; exact i.2)
        rw [hp_get i, hp_get (π i)] at hi
        exact Fin.ext hi
      obtain ⟨hL, hL_sw, hL_sp⟩ := involutionLayerCode_spec hp_len hp_get hinv
      have hC_v : ValidCircuitCode n [involutionLayerCode p] := by
        intro M hM; rw [List.mem_singleton.mp hM]; exact hL
      have hnil_v : ValidCircuitCode n [] := fun _ h ↦ nomatch h
      have hC_eq : CircuitCode.toLayeredCircuit [involutionLayerCode p] hC_v =
          [LayerCode.toLayer (involutionLayerCode p) hL] := by
        rw [CircuitCode.toLayeredCircuit_cons _ [] hC_v hnil_v, CircuitCode.toLayeredCircuit_nil]
      have hC_sw : LayeredCircuit.IsSwapCircuit
          (CircuitCode.toLayeredCircuit [involutionLayerCode p] hC_v) := by
        rw [hC_eq]
        exact LayeredCircuit.isSwapCircuit_cons.mpr ⟨hL_sw, LayeredCircuit.isSwapCircuit_nil⟩
      have hC_sp : LayeredCircuit.swapPerm
          (CircuitCode.toLayeredCircuit [involutionLayerCode p] hC_v) = π := by
        rw [hC_eq, LayeredCircuit.swapPerm_cons, LayeredCircuit.swapPerm_nil, one_mul, hL_sp]
      rw [mem_depthOverheadDecision_iff]
      simp only [List.length_singleton, Nat.zero_lt_one, true_and]
      have hdoh_eq : LayeredCircuit.depthOverheadCircuit (graphOnFin x.graph)
          (CircuitCode.toLayeredCircuit [involutionLayerCode p] hC_v) =
          (routingDist (graphOnFin x.graph) π : ℝ) := by
        rw [LayeredCircuit.depthOverheadCircuit_eq, CircuitCode.depth_toLayeredCircuit,
          LayeredCircuit.minCompliantDepth_swapCircuit_eq_routingDist hC_sw, hC_sp]
        simp
      constructor
      · rintro ⟨_, _, hdoh⟩
        rw [hdoh_eq] at hdoh
        exact_mod_cast hdoh
      · intro hle
        refine ⟨hconn, hC_v, ?_⟩
        rw [hdoh_eq]
        exact_mod_cast hle
    · let σ₁ := (List.range p.length).map fun i ↦ decompLeftIdx p i
      let σ₂ := (List.range p.length).map fun i ↦ decompRightIdx p i
      have hσ₁_len : σ₁.length = n := by simp [σ₁, hp_len]
      have hσ₂_len : σ₂.length = n := by simp [σ₂, hp_len]
      have hσ₁_get : ∀ i : Fin n, σ₁.getD i.1 0 = (involutionDecompLeft π i).1 := fun i ↦ by
        rw [List.getD_eq_getElem _ _ (by rw [hσ₁_len]; exact i.2)]
        simp [σ₁, decompLeftIdx_eq hp_len hp_get i]
      have hσ₂_get : ∀ i : Fin n, σ₂.getD i.1 0 = (involutionDecompRight π i).1 := fun i ↦ by
        rw [List.getD_eq_getElem _ _ (by rw [hσ₂_len]; exact i.2)]
        simp [σ₂, decompRightIdx_eq hp_len hp_get i]
      obtain ⟨hL₁, hL₁_sw, hL₁_sp⟩ :=
        involutionLayerCode_spec hσ₁_len hσ₁_get (isInvolution_involutionDecompLeft π)
      obtain ⟨hL₂, hL₂_sw, hL₂_sp⟩ :=
        involutionLayerCode_spec hσ₂_len hσ₂_get (isInvolution_involutionDecompRight π)
      have hC_v : ValidCircuitCode n [involutionLayerCode σ₂, involutionLayerCode σ₁] := by
        intro M hM
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hM
        rcases hM with rfl | rfl
        · exact hL₂
        · exact hL₁
      have hC1_v : ValidCircuitCode n [involutionLayerCode σ₁] := by
        intro M hM; rw [List.mem_singleton.mp hM]; exact hL₁
      have hnil_v : ValidCircuitCode n [] := fun _ h ↦ nomatch h
      have hC_eq : CircuitCode.toLayeredCircuit [involutionLayerCode σ₂, involutionLayerCode σ₁]
          hC_v = [LayerCode.toLayer (involutionLayerCode σ₂) hL₂,
            LayerCode.toLayer (involutionLayerCode σ₁) hL₁] := by
        rw [CircuitCode.toLayeredCircuit_cons _ _ hC_v hC1_v,
          CircuitCode.toLayeredCircuit_cons _ [] hC1_v hnil_v, CircuitCode.toLayeredCircuit_nil]
      have hC_sw : LayeredCircuit.IsSwapCircuit
          (CircuitCode.toLayeredCircuit [involutionLayerCode σ₂, involutionLayerCode σ₁] hC_v) := by
        rw [hC_eq]
        exact LayeredCircuit.isSwapCircuit_cons.mpr
          ⟨hL₂_sw, LayeredCircuit.isSwapCircuit_cons.mpr ⟨hL₁_sw, LayeredCircuit.isSwapCircuit_nil⟩⟩
      have hC_sp : LayeredCircuit.swapPerm
          (CircuitCode.toLayeredCircuit [involutionLayerCode σ₂, involutionLayerCode σ₁] hC_v) =
          π := by
        rw [hC_eq, LayeredCircuit.swapPerm_cons, LayeredCircuit.swapPerm_cons,
          LayeredCircuit.swapPerm_nil, one_mul, hL₁_sp, hL₂_sp, involutionDecomp_mul]
      rw [mem_depthOverheadDecision_iff]
      simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.zero_lt_succ, true_and]
      have hdoh_eq : LayeredCircuit.depthOverheadCircuit (graphOnFin x.graph)
          (CircuitCode.toLayeredCircuit [involutionLayerCode σ₂, involutionLayerCode σ₁] hC_v) =
          (routingDist (graphOnFin x.graph) π : ℝ) / 2 := by
        rw [LayeredCircuit.depthOverheadCircuit_eq, CircuitCode.depth_toLayeredCircuit,
          LayeredCircuit.minCompliantDepth_swapCircuit_eq_routingDist hC_sw, hC_sp]
        norm_num
      have hhalf : (((x.k : ℚ) / 2 : ℚ) : ℝ) = (x.k : ℝ) / 2 := by push_cast; rfl
      constructor
      · rintro ⟨_, _, hdoh⟩
        rw [hdoh_eq, hhalf] at hdoh
        have hle_r : (routingDist (graphOnFin x.graph) π : ℝ) ≤ (x.k : ℝ) := by linarith
        exact_mod_cast hle_r
      · intro hle
        refine ⟨hconn, hC_v, ?_⟩
        rw [hdoh_eq, hhalf]
        have hle_r : (routingDist (graphOnFin x.graph) π : ℝ) ≤ (x.k : ℝ) := by exact_mod_cast hle
        linarith
  · have hfalse : (isConnectedBool x.graph && isPermOfBool x.graph x.perm && decide (3 ≤ x.k)) =
        false := Bool.eq_false_iff.mpr hpre
    unfold routingToDepthOverhead
    simp only [hfalse, Bool.false_eq_true, ite_false]
    constructor
    · intro h; exact absurd h noDepthOverheadInstance_not_mem
    · intro hx
      rcases mem_routingDecision_iff.mp hx with ⟨hconn, hperm, hk3, _⟩
      have htrue :
          (isConnectedBool x.graph && isPermOfBool x.graph x.perm && decide (3 ≤ x.k)) = true := by
        simp only [Bool.and_eq_true, isConnectedBool_eq_true_iff, isPermOfBool_eq_true_iff,
          decide_eq_true_eq]
        exact ⟨⟨hconn, hperm⟩, hk3⟩
      exact absurd htrue hpre

/-! ### Headline Theorems: Theorem 11 (`thm:depthoverhead_npc`) & Non-Vacuity Witness -/

/-- `RoutingDecision` reduces in polynomial time to `DepthOverheadDecision`. -/
theorem polyTimeReducible_routingDecision_depthOverheadDecision :
    PolyTimeReducible encRoutingInstance encDepthOverheadInstance
      RoutingDecision DepthOverheadDecision :=
  ⟨routingToDepthOverhead, computableInPolyTime_routingToDepthOverhead,
    fun x ↦ (routingToDepthOverhead_mem_iff x).symm⟩

/-- **Theorem 11** (`thm:depthoverhead_npc` of arXiv:2402.02403): deciding whether
`doh(G, C) ≤ α` on a connected `n`-vertex graph `G`, layered quantum circuit `C`, and rational
threshold `α` is NP-complete. -/
theorem depthOverheadDecision_npComplete :
    NPComplete encDepthOverheadInstance DepthOverheadDecision :=
  ⟨depthOverheadDecision_mem_NP,
    routingDecision_npComplete.2.trans polyTimeReducible_routingDecision_depthOverheadDecision⟩

/-- Non-degenerate witness showing that both `RoutingDecision` and `DepthOverheadDecision` have
concrete YES and NO instances on connected graphs (on `P₃` with `k = 3`, endpoint swap `(0, 2)`).
-/
theorem hardness_nonvacuous_witness :
    let xYes : RoutingInstance := ⟨⟨[0, 1, 2], [(0, 1), (1, 2)]⟩, [2, 1, 0], 3⟩
    xYes ∈ RoutingDecision ∧
      routingToDepthOverhead xYes ∈ DepthOverheadDecision ∧
      noDepthOverheadInstance ∉ DepthOverheadDecision := by
  intro xYes
  have hyes : xYes ∈ RoutingDecision := by
    let v0 : {v // v ∈ xYes.graph.vertices} := ⟨0, by simp [xYes]⟩
    let v1 : {v // v ∈ xYes.graph.vertices} := ⟨1, by simp [xYes]⟩
    let v2 : {v // v ∈ xYes.graph.vertices} := ⟨2, by simp [xYes]⟩
    have h01 : xYes.graph.induced.Adj v0 v1 := by
      rw [Cslib.Complexity.Graph.induced_adj, ← Cslib.Complexity.Graph.adjBool_eq_true_iff]; decide
    have h12 : xYes.graph.induced.Adj v1 v2 := by
      rw [Cslib.Complexity.Graph.induced_adj, ← Cslib.Complexity.Graph.adjBool_eq_true_iff]; decide
    have hdv : xYes.graph.distinctVertices = [0, 1, 2] := by
      simp only [xYes, Cslib.Complexity.Graph.distinctVertices]
      decide
    have hconn : xYes.graph.induced.Connected := by
      have : Nonempty {v // v ∈ xYes.graph.vertices} := ⟨v0⟩
      refine SimpleGraph.Connected.mk fun a b ↦ ?_
      have hreach : ∀ u : {v // v ∈ xYes.graph.vertices}, xYes.graph.induced.Reachable v1 u := by
        rintro ⟨u, hu⟩
        simp only [xYes, List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl
        · exact h01.symm.reachable
        · exact SimpleGraph.Reachable.refl v1
        · exact h12.reachable
      exact (hreach a).symm.trans (hreach b)
    have hperm : IsPermOf xYes.graph xYes.perm :=
      isPermOf_iff.mpr ⟨by decide, fun v ↦ by simp [xYes]; omega⟩
    rw [mem_routingDecision_iff]
    refine ⟨hconn, hperm, le_rfl, ?_⟩
    let p : RoutingProtocol xYes.graph.induced :=
      [MatchingStep.swap h01, MatchingStep.swap h12, MatchingStep.swap h01]
    have hp : RoutingProtocol.perm p = permToEquiv xYes.graph xYes.perm hperm := by
      ext v
      have hv : v = v0 ∨ v = v1 ∨ v = v2 := by
        rcases v with ⟨a, ha⟩
        simp only [xYes, List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      have hve : ∀ i : Fin xYes.graph.distinctVertices.length,
          (permToEquiv xYes.graph xYes.perm hperm (xYes.graph.vertexEquiv i) : ℕ) =
            xYes.perm.getD i.1 0 := permToEquiv_vertexEquiv hperm
      have hlen3 : xYes.graph.distinctVertices.length = 3 := by rw [hdv]; rfl
      rcases hv with rfl | rfl | rfl
      · have hv0 : xYes.graph.vertexEquiv ⟨0, by omega⟩ = v0 := by
          apply Subtype.ext; rw [xYes.graph.vertexEquiv_apply]; simp [hdv, v0]
        have hrhs := hve ⟨0, by omega⟩
        rw [hv0] at hrhs
        simp [p, RoutingProtocol.perm_cons, MatchingStep.swap_perm, Equiv.swap_apply_def,
          v0, v1, v2, hrhs, xYes]
      · have hv1 : xYes.graph.vertexEquiv ⟨1, by omega⟩ = v1 := by
          apply Subtype.ext; rw [xYes.graph.vertexEquiv_apply]; simp [hdv, v1]
        have hrhs := hve ⟨1, by omega⟩
        rw [hv1] at hrhs
        simp [p, RoutingProtocol.perm_cons, MatchingStep.swap_perm, Equiv.swap_apply_def,
          v0, v1, v2, hrhs, xYes]
      · have hv2 : xYes.graph.vertexEquiv ⟨2, by omega⟩ = v2 := by
          apply Subtype.ext; rw [xYes.graph.vertexEquiv_apply]; simp [hdv, v2]
        have hrhs := hve ⟨2, by omega⟩
        rw [hv2] at hrhs
        simp [p, RoutingProtocol.perm_cons, MatchingStep.swap_perm, Equiv.swap_apply_def,
          v0, v1, v2, hrhs, xYes]
    exact routingDist_le_of_protocol p hp
  exact ⟨hyes, (routingToDepthOverhead_mem_iff xYes).mpr hyes, noDepthOverheadInstance_not_mem⟩

end Papers.arxiv_2402_02403
