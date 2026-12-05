module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yasuko Matsui, Takeshi Naitoh, Ping Zhan,
   "A first efficient algorithm for enumerating all the extreme points of a bisubmodular
   polyhedron", arXiv:2405.01039, https://arxiv.org/abs/2405.01039. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Cslib.Algorithms.Lean.TimeM
public import Papers.arxiv_2405_01039.SpanningTree

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Oracle Queries, Greedy Tight Chains, and Reverse-Chain Peeling

This module implements the foundational oracle-based chain subroutines for Procedure 1 from
Section 3 of Yasuko Matsui, Takeshi Naitoh, and Ping Zhan, *"A first efficient algorithm for
enumerating all the extreme points of a bisubmodular polyhedron"* (`arXiv:2405.01039`),
instrumented in `Cslib.Algorithms.Lean.TimeM ℕ`.

## Main definitions

* `oracleQuery`, `isTightQueryM`: Oracle query primitive and tight-set test in `TimeM ℕ`.
* `ValidRevChain`: Invariant for a reversed greedy tight maximal chain at a vertex `x`.
* `findTightExtensionM`, `buildTightChainM`: Greedy tight maximal chain construction in `O(n^2)`
  time and oracle calls.
* `peelRevChainM`: Unified reverse-chain peeling subroutine computing minimal tight sets
  `dep(x, ±i)` in `O(n)` time and oracle calls per coordinate.

## Main results

* `buildTightChainM_spec`, `buildTightChainM_time_le`: Correctness and `O(n^2)` time bound.
* `peelRevChainM_eq_target`, `peelRevChainM_time_le`: Exact minimal tight set recovery in `O(n)`
  time.
-/

public section

namespace Papers.arxiv_2405_01039

open Cslib.Algorithms.Lean Finset Set

section OracleChain

variable {n : ℕ}

/-! ### Oracle queries and `TimeM` helpers -/

/-- Query the bisubmodular function oracle `f` on `A`, charging `1` tick in `TimeM ℕ`. -/
def oracleQuery (f : SignedSubset (Fin n) → ℝ) (A : SignedSubset (Fin n)) : TimeM ℕ ℝ :=
  TimeM.tick 1 *> pure (f A)

theorem oracleQuery_ret (f : SignedSubset (Fin n) → ℝ) (A : SignedSubset (Fin n)) :
    (oracleQuery f A).ret = f A := by
  simp [oracleQuery, TimeM.ret_seqRight, TimeM.ret_pure]

theorem oracleQuery_time (f : SignedSubset (Fin n) → ℝ) (A : SignedSubset (Fin n)) :
    (oracleQuery f A).time = 1 := by
  simp [oracleQuery, TimeM.time_seqRight, TimeM.time_tick, TimeM.time_pure]

/-- Test tightness `valA = f A` using 1 oracle call and 1 comparison (`2` ticks total). -/
noncomputable def isTightQueryM (f : SignedSubset (Fin n) → ℝ)
    (A : SignedSubset (Fin n)) (valA : ℝ) : TimeM ℕ Bool := by
  classical
  exact do
    let fv ← oracleQuery f A
    TimeM.tick 1
    pure (decide (valA = fv))

theorem isTightQueryM_ret (f : SignedSubset (Fin n) → ℝ)
    (A : SignedSubset (Fin n)) (valA : ℝ) :
    (isTightQueryM f A valA).ret = true ↔ valA = f A := by
  classical
  simp [isTightQueryM, TimeM.ret_bind, oracleQuery_ret]

theorem isTightQueryM_time (f : SignedSubset (Fin n) → ℝ)
    (A : SignedSubset (Fin n)) (valA : ℝ) :
    (isTightQueryM f A valA).time = 2 := by
  classical
  simp [isTightQueryM, TimeM.time_bind, TimeM.time_tick, oracleQuery_time]

/-! ### Greedy tight maximal chain construction (`O(n^2)`) -/

/-- Every non-orthant tight set `C ∈ ℱ(x)` at an extreme point `x ∈ P_*(f)` admits a single
element `e ∉ C.support` such that `C.insertPos e ∈ ℱ(x)` or `C.insertNeg e ∈ ℱ(x)`. -/
theorem exists_tight_extension {f : SignedSubset (Fin n) → ℝ} (hf : IsBisubmodularSystem f)
    {x : Fin n → ℝ} (hx : x ∈ extremePoints ℝ (bisubmodularPolyhedron f))
    {C : SignedSubset (Fin n)} (hC : C ∈ tightFamily f x) (hnot : C.support ≠ Finset.univ) :
    ∃ e : Fin n, e ∉ C.support ∧
      (C.insertPos e ∈ tightFamily f x ∨ C.insertNeg e ∈ tightFamily f x) := by
  obtain ⟨c, hc, hm⟩ := (mem_extremePoints_bisubmodularPolyhedron_iff hf).1 hx
  have hall := (matchesChain_iff_forall_evalSigned_eq hf.map_empty hc).1 hm
  have hcardN : Fintype.card (Fin n) = n := Fintype.card_fin n
  -- Find the smallest `k : ℕ` (`k ≤ n`) whose chain support is not contained in `C.support`.
  have hex_k : ∃ k : Fin (Fintype.card (Fin n) + 1), ¬ (c k).support ⊆ C.support := by
    refine ⟨Fin.last (Fintype.card (Fin n)), fun hsub => hnot ?_⟩
    have hcard_last :
        (c (Fin.last (Fintype.card (Fin n)))).support.card = Fintype.card (Fin n) := by
      have hle : ∀ r : Fin (Fintype.card (Fin n) + 1), r.val ≤ (c r).support.card := by
        intro r
        induction r using Fin.induction with
        | zero => simp
        | succ j ih =>
          have hlt := (isMaximalSignedChain_iff.1 hc).2 (Fin.castSucc_lt_succ (i := j))
          have hss := (SignedSubset.lt_iff_le_and_support_ssubset.1 hlt).2
          have hclt := Finset.card_lt_card hss
          simp only [Fin.val_castSucc, Fin.val_succ] at ih ⊢
          omega
      exact le_antisymm (Finset.card_le_univ _) (by simpa using hle (Fin.last _))
    have huniv : (c (Fin.last (Fintype.card (Fin n)))).support = Finset.univ :=
      Finset.eq_univ_of_card _ hcard_last
    exact Finset.eq_univ_iff_forall.2 fun i => hsub (huniv.symm ▸ Finset.mem_univ i)
  classical
  have hex_nat : ∃ k : ℕ, ∃ hk : k < Fintype.card (Fin n) + 1,
      ¬ (c ⟨k, hk⟩).support ⊆ C.support :=
    let ⟨k, hk⟩ := hex_k; ⟨k.val, k.isLt, hk⟩
  set k₀ := Nat.find hex_nat
  obtain ⟨hk₀, hnot_sub⟩ := Nat.find_spec hex_nat
  have hk₀_pos : 0 < k₀ := by
    by_contra h0
    have hz : k₀ = 0 := by omega
    apply hnot_sub
    have hcz : c ⟨k₀, hk₀⟩ = ∅ := by
      have : (⟨k₀, hk₀⟩ : Fin _) = 0 := Fin.ext hz
      rw [this, (isMaximalSignedChain_iff.1 hc).1]
    rw [hcz]
    intro i hi; simp at hi
  have hprev_sub : (c ⟨k₀ - 1, by omega⟩).support ⊆ C.support := by
    by_contra h
    exact Nat.find_min hex_nat (show k₀ - 1 < k₀ by omega) ⟨by omega, h⟩
  -- Since `c` is a maximal chain, `c k₀` adds a single element `e` to `c (k₀ - 1)`.
  have hcard_eq : ∀ r : Fin (Fintype.card (Fin n) + 1), (c r).support.card = r.val := by
    have hstep_le : ∀ r : Fin (Fintype.card (Fin n) + 1), r.val ≤ (c r).support.card := by
      intro r
      induction r using Fin.induction with
      | zero => simp
      | succ j ih =>
        have hlt := (isMaximalSignedChain_iff.1 hc).2 (Fin.castSucc_lt_succ (i := j))
        have hclt := Finset.card_lt_card (SignedSubset.lt_iff_le_and_support_ssubset.1 hlt).2
        simp only [Fin.val_castSucc, Fin.val_succ] at ih ⊢
        omega
    have hstep_ge : ∀ r : Fin (Fintype.card (Fin n) + 1),
        (c r).support.card + (Fintype.card (Fin n) - r.val) ≤ Fintype.card (Fin n) := by
      intro r
      have hdiff : ∀ d, ∀ j : Fin (Fintype.card (Fin n) + 1),
          Fintype.card (Fin n) - j.val = d →
          (c j).support.card + d ≤ Fintype.card (Fin n) := by
        intro d
        induction d with
        | zero => intro j _; exact Finset.card_le_univ _
        | succ d ih =>
          intro j hj
          have hj_lt : j.val < Fintype.card (Fin n) := by omega
          let jf : Fin (Fintype.card (Fin n)) := ⟨j.val, hj_lt⟩
          have hlt := (isMaximalSignedChain_iff.1 hc).2 (Fin.castSucc_lt_succ (i := jf))
          have hclt := Finset.card_lt_card (SignedSubset.lt_iff_le_and_support_ssubset.1 hlt).2
          have hj1 : jf.castSucc = j := Fin.ext rfl
          have ih' := ih jf.succ (by simp [jf]; omega)
          rw [hj1] at hclt
          omega
      exact hdiff _ r rfl
    intro r
    have h1 := hstep_le r
    have h2 := hstep_ge r
    have hr := r.isLt
    omega
  obtain ⟨e, he_in, he_notC⟩ := Finset.not_subset.1 hnot_sub
  have he_not_prev : e ∉ (c ⟨k₀ - 1, by omega⟩).support := fun h => he_notC (hprev_sub h)
  have hprev_le : c ⟨k₀ - 1, by omega⟩ ≤ c ⟨k₀, hk₀⟩ :=
    (isMaximalSignedChain_iff.1 hc).2.monotone (Fin.mk_le_mk.2 (by omega))
  have hsupp_eq : (c ⟨k₀, hk₀⟩).support = insert e (c ⟨k₀ - 1, by omega⟩).support := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_ |>.symm
    · exact Finset.insert_subset he_in (SignedSubset.support_mono hprev_le)
    · rw [Finset.card_insert_of_notMem he_not_prev, hcard_eq, hcard_eq]
      dsimp only; omega
  have hconf : C.conformalUnion (c ⟨k₀, hk₀⟩) ∈ tightFamily f x :=
    tightFamily_closed_conformalUnion hf.isBisubmodular hx.1 hC (mem_tightFamily_iff.2 (hall _))
  refine ⟨e, he_notC, ?_⟩
  rcases SignedSubset.mem_support.1 he_in with hep | hen
  · left
    have heq : C.conformalUnion (c ⟨k₀, hk₀⟩) = C.insertPos e := by
      ext i
      · rw [SignedSubset.mem_conformalUnion_pos, SignedSubset.pos_insertPos, Finset.mem_insert]
        constructor
        · rintro (hiC | ⟨hi_notC, hi_p⟩)
          · exact Or.inr hiC
          · have hi_s : i ∈ insert e (c ⟨k₀ - 1, by omega⟩).support :=
              hsupp_eq ▸ SignedSubset.mem_support.2 (Or.inl hi_p)
            rcases Finset.mem_insert.1 hi_s with rfl | hi_prev
            · exact Or.inl rfl
            · rcases SignedSubset.mem_support.1 (hprev_sub hi_prev) with hp | hn
              · exact Or.inr hp
              · exact absurd hn hi_notC
        · rintro (rfl | hiC)
          · exact Or.inr ⟨fun h => he_notC (SignedSubset.mem_support.2 (Or.inr h)), hep⟩
          · exact Or.inl hiC
      · rw [SignedSubset.mem_conformalUnion_neg, SignedSubset.neg_insertPos, Finset.mem_erase]
        constructor
        · rintro (hiC | ⟨hi_notC, hi_n⟩)
          · exact ⟨fun h => he_notC (h ▸ SignedSubset.mem_support.2 (Or.inr hiC)), hiC⟩
          · have hi_s : i ∈ insert e (c ⟨k₀ - 1, by omega⟩).support :=
              hsupp_eq ▸ SignedSubset.mem_support.2 (Or.inr hi_n)
            rcases Finset.mem_insert.1 hi_s with rfl | hi_prev
            · exact absurd hi_n (Finset.disjoint_left.1 (c ⟨k₀, hk₀⟩).disjoint hep)
            · rcases SignedSubset.mem_support.1 (hprev_sub hi_prev) with hp | hn
              · exact absurd hp hi_notC
              · exact ⟨fun h => he_notC (h ▸ SignedSubset.mem_support.2 (Or.inr hn)), hn⟩
        · rintro ⟨_, hiC⟩; exact Or.inl hiC
    exact heq ▸ hconf
  · right
    have heq : C.conformalUnion (c ⟨k₀, hk₀⟩) = C.insertNeg e := by
      ext i
      · rw [SignedSubset.mem_conformalUnion_pos, SignedSubset.pos_insertNeg, Finset.mem_erase]
        constructor
        · rintro (hiC | ⟨hi_notC, hi_p⟩)
          · exact ⟨fun h => he_notC (h ▸ SignedSubset.mem_support.2 (Or.inl hiC)), hiC⟩
          · have hi_s : i ∈ insert e (c ⟨k₀ - 1, by omega⟩).support :=
              hsupp_eq ▸ SignedSubset.mem_support.2 (Or.inl hi_p)
            rcases Finset.mem_insert.1 hi_s with rfl | hi_prev
            · exact absurd hi_p (Finset.disjoint_right.1 (c ⟨k₀, hk₀⟩).disjoint hen)
            · rcases SignedSubset.mem_support.1 (hprev_sub hi_prev) with hp | hn
              · exact ⟨fun h => he_notC (h ▸ SignedSubset.mem_support.2 (Or.inl hp)), hp⟩
              · exact absurd hn hi_notC
        · rintro ⟨_, hiC⟩; exact Or.inl hiC
      · rw [SignedSubset.mem_conformalUnion_neg, SignedSubset.neg_insertNeg, Finset.mem_insert]
        constructor
        · rintro (hiC | ⟨hi_notC, hi_n⟩)
          · exact Or.inr hiC
          · have hi_s : i ∈ insert e (c ⟨k₀ - 1, by omega⟩).support :=
              hsupp_eq ▸ SignedSubset.mem_support.2 (Or.inr hi_n)
            rcases Finset.mem_insert.1 hi_s with rfl | hi_prev
            · exact Or.inl rfl
            · rcases SignedSubset.mem_support.1 (hprev_sub hi_prev) with hp | hn
              · exact absurd hp hi_notC
              · exact Or.inr hn
        · rintro (rfl | hiC)
          · exact Or.inr ⟨fun h => he_notC (SignedSubset.mem_support.2 (Or.inl h)), hen⟩
          · exact Or.inl hiC
    exact heq ▸ hconf

/-- Valid reverse-ordered tight prefix chain `[(e_{k-1}, σ_{k-1}, c_{k-1}, val_{k-1}), ...,
(e_0, σ_0, ∅, 0)]` building up to `top ∈ ℱ(x)` with `valTop = evalSigned x top`. -/
inductive ValidRevChain (f : SignedSubset (Fin n) → ℝ) (x : Fin n → ℝ) :
    SignedSubset (Fin n) → ℝ → List (Fin n × Bool × SignedSubset (Fin n) × ℝ) → Prop
  | nil (hf0 : f ∅ = 0) : ValidRevChain f x ∅ 0 []
  | cons {e : Fin n} {s : Bool} {prev top : SignedSubset (Fin n)} {valPrev valTop : ℝ}
      {rest : List (Fin n × Bool × SignedSubset (Fin n) × ℝ)}
      (he : e ∉ prev.support)
      (htop : top = if s then prev.insertPos e else prev.insertNeg e)
      (hval : valTop = evalSigned x top)
      (htight : top ∈ tightFamily f x)
      (hrest : ValidRevChain f x prev valPrev rest) :
      ValidRevChain f x top valTop ((e, s, prev, valPrev) :: rest)

theorem ValidRevChain.mem_tight {f : SignedSubset (Fin n) → ℝ} {x : Fin n → ℝ}
    {top : SignedSubset (Fin n)} {valTop : ℝ}
    {L : List (Fin n × Bool × SignedSubset (Fin n) × ℝ)}
    (h : ValidRevChain f x top valTop L) :
    top ∈ tightFamily f x ∧ valTop = evalSigned x top := by
  cases h with
  | nil hf0 => exact ⟨empty_mem_tightFamily hf0 x, (evalSigned_empty x).symm⟩
  | cons _ _ hval htight _ => exact ⟨htight, hval⟩

theorem ValidRevChain.card_support {f : SignedSubset (Fin n) → ℝ} {x : Fin n → ℝ}
    {top : SignedSubset (Fin n)} {valTop : ℝ}
    {L : List (Fin n × Bool × SignedSubset (Fin n) × ℝ)}
    (h : ValidRevChain f x top valTop L) :
    top.support.card = L.length := by
  induction h with
  | nil => simp
  | @cons e s prev _ _ _ _ he htop _ _ _ ih =>
    subst htop
    have hsupp : (if s then prev.insertPos e else prev.insertNeg e).support =
        insert e prev.support := by
      cases s <;> ext k <;>
        simp [SignedSubset.mem_support, SignedSubset.pos_insertPos, SignedSubset.neg_insertPos,
          SignedSubset.pos_insertNeg, SignedSubset.neg_insertNeg] <;> tauto
    rw [hsupp, Finset.card_insert_of_notMem he, ih, List.length_cons]

/-- Scan `cands` for the first `e ∉ C.support` admitting a tight `insertPos` or `insertNeg`
extension (`≤ 5 * cands.length + 1` ticks). -/
noncomputable def findTightExtensionM (f : SignedSubset (Fin n) → ℝ) (x : Fin n → ℝ)
    (C : SignedSubset (Fin n)) (valC : ℝ) :
    List (Fin n) → TimeM ℕ (Option (Fin n × Bool × SignedSubset (Fin n) × ℝ))
  | [] => TimeM.tick 1 *> pure none
  | e :: rest => do
    TimeM.tick 1
    if e ∈ C.support then
      findTightExtensionM f x C valC rest
    else
      let Cp := C.insertPos e
      let vp := valC + x e
      let bp ← isTightQueryM f Cp vp
      if bp then
        pure (some (e, true, Cp, vp))
      else
        let Cm := C.insertNeg e
        let vm := valC - x e
        let bm ← isTightQueryM f Cm vm
        if bm then
          pure (some (e, false, Cm, vm))
        else
          findTightExtensionM f x C valC rest

theorem findTightExtensionM_time_le (f : SignedSubset (Fin n) → ℝ) (x : Fin n → ℝ)
    (C : SignedSubset (Fin n)) (valC : ℝ) (L : List (Fin n)) :
    (findTightExtensionM f x C valC L).time ≤ 5 * L.length + 1 := by
  induction L with
  | nil => simp [findTightExtensionM, TimeM.time_seqRight, TimeM.time_tick, TimeM.time_pure]
  | cons e rest ih =>
    simp only [findTightExtensionM, TimeM.time_bind, TimeM.time_tick, List.length_cons]
    split_ifs with h1
    · omega
    · simp only [TimeM.time_bind, isTightQueryM_time]
      split_ifs with h2
      · simp only [TimeM.time_pure]; omega
      · simp only [TimeM.time_bind, isTightQueryM_time]
        split_ifs with h3
        · simp only [TimeM.time_pure]; omega
        · omega

theorem findTightExtensionM_spec {f : SignedSubset (Fin n) → ℝ} {x : Fin n → ℝ}
    {C : SignedSubset (Fin n)} {valC : ℝ} (hvalC : valC = evalSigned x C)
    (L : List (Fin n))
    (hex : ∃ e ∈ L, e ∉ C.support ∧
      (C.insertPos e ∈ tightFamily f x ∨ C.insertNeg e ∈ tightFamily f x)) :
    ∃ e s top valTop,
      (findTightExtensionM f x C valC L).ret = some (e, s, top, valTop) ∧
      e ∉ C.support ∧
      top = (if s then C.insertPos e else C.insertNeg e) ∧
      valTop = evalSigned x top ∧
      top ∈ tightFamily f x := by
  induction L with
  | nil => rcases hex with ⟨_, h, _⟩; simp at h
  | cons e rest ih =>
    simp only [findTightExtensionM, TimeM.ret_bind]
    by_cases he : e ∈ C.support
    · simp only [he, ↓reduceIte]
      refine ih ?_
      rcases hex with ⟨e', he', hnot, ht⟩
      rcases List.mem_cons.1 he' with rfl | hmem
      · exact absurd he hnot
      · exact ⟨e', hmem, hnot, ht⟩
    · simp only [he, ↓reduceIte, TimeM.ret_bind]
      have hvp : valC + x e = evalSigned x (C.insertPos e) := by
        rw [hvalC, evalSigned_insertPos_of_notMem x he]
      have hvm : valC - x e = evalSigned x (C.insertNeg e) := by
        rw [hvalC, evalSigned_insertNeg_of_notMem x he]
      by_cases hbp : (isTightQueryM f (C.insertPos e) (valC + x e)).ret = true
      · simp only [hbp, ↓reduceIte, TimeM.ret_pure]
        have htp : C.insertPos e ∈ tightFamily f x := by
          rw [mem_tightFamily_iff, ← hvp]
          exact (isTightQueryM_ret f (C.insertPos e) (valC + x e)).1 hbp
        exact ⟨e, true, C.insertPos e, valC + x e, rfl, he, rfl, hvp, htp⟩
      · simp only [hbp, Bool.false_eq_true, ↓reduceIte, TimeM.ret_bind]
        by_cases hbm : (isTightQueryM f (C.insertNeg e) (valC - x e)).ret = true
        · simp only [hbm, ↓reduceIte, TimeM.ret_pure]
          have htm : C.insertNeg e ∈ tightFamily f x := by
            rw [mem_tightFamily_iff, ← hvm]
            exact (isTightQueryM_ret f (C.insertNeg e) (valC - x e)).1 hbm
          exact ⟨e, false, C.insertNeg e, valC - x e, rfl, he, rfl, hvm, htm⟩
        · simp only [hbm, Bool.false_eq_true, ↓reduceIte]
          refine ih ?_
          rcases hex with ⟨e', he', hnot, ht⟩
          rcases List.mem_cons.1 he' with rfl | hmem
          · exfalso
            rcases ht with htp | htm
            · exact hbp ((isTightQueryM_ret f _ _).2 (hvp.trans (mem_tightFamily_iff.1 htp)))
            · exact hbm ((isTightQueryM_ret f _ _).2 (hvm.trans (mem_tightFamily_iff.1 htm)))
          · exact ⟨e', hmem, hnot, ht⟩

/-- Iteratively extend `(C, valC, acc)` for `steps` steps to build a tight maximal chain. -/
noncomputable def buildTightChainAuxM (f : SignedSubset (Fin n) → ℝ) (x : Fin n → ℝ) :
    ℕ → SignedSubset (Fin n) → ℝ → List (Fin n × Bool × SignedSubset (Fin n) × ℝ) →
    TimeM ℕ (SignedSubset (Fin n) × ℝ × List (Fin n × Bool × SignedSubset (Fin n) × ℝ))
  | 0, C, valC, acc => pure (C, valC, acc)
  | k + 1, C, valC, acc => do
    let res ← findTightExtensionM f x C valC (List.finRange n)
    match res with
    | none => pure (C, valC, acc)
    | some (e, s, top, valTop) =>
      buildTightChainAuxM f x k top valTop ((e, s, C, valC) :: acc)

/-- Build a tight maximal chain and tight orthant for an extreme point `x ∈ P_*(f)` in `O(n^2)`
time and oracle calls. -/
noncomputable def buildTightChainM (f : SignedSubset (Fin n) → ℝ) (x : Fin n → ℝ) :
    TimeM ℕ (SignedSubset (Fin n) × ℝ × List (Fin n × Bool × SignedSubset (Fin n) × ℝ)) :=
  buildTightChainAuxM f x n ∅ 0 []

theorem buildTightChainAuxM_time_le (f : SignedSubset (Fin n) → ℝ) (x : Fin n → ℝ)
    (k : ℕ) (C : SignedSubset (Fin n)) (valC : ℝ)
    (acc : List (Fin n × Bool × SignedSubset (Fin n) × ℝ)) :
    (buildTightChainAuxM f x k C valC acc).time ≤ k * (5 * n + 1) := by
  induction k generalizing C valC acc with
  | zero => simp [buildTightChainAuxM, TimeM.time_pure]
  | succ k ih =>
    simp only [buildTightChainAuxM, TimeM.time_bind]
    have hfind := findTightExtensionM_time_le f x C valC (List.finRange n)
    rw [List.length_finRange] at hfind
    cases hres : (findTightExtensionM f x C valC (List.finRange n)).ret with
    | none =>
      simp only [TimeM.time_pure]
      nlinarith
    | some p =>
      rcases p with ⟨e, s, top, valTop⟩
      have hih := ih top valTop ((e, s, C, valC) :: acc)
      nlinarith

theorem buildTightChainM_spec {f : SignedSubset (Fin n) → ℝ} (hf : IsBisubmodularSystem f)
    {x : Fin n → ℝ} (hx : x ∈ extremePoints ℝ (bisubmodularPolyhedron f)) :
    let res := (buildTightChainM f x).ret
    IsOrthant res.1 ∧
    ValidRevChain f x res.1 res.2.1 res.2.2 ∧
    res.2.2.length = n ∧
    (buildTightChainM f x).time ≤ 5 * n ^ 2 + n := by
  have haux : ∀ k, ∀ C valC acc,
      ValidRevChain f x C valC acc → acc.length + k = n →
      let r := (buildTightChainAuxM f x k C valC acc).ret
      ValidRevChain f x r.1 r.2.1 r.2.2 ∧ r.2.2.length = n := by
    intro k
    induction k with
    | zero =>
      intro C valC acc hvalid hlen
      simpa [buildTightChainAuxM, TimeM.ret_pure] using ⟨hvalid, hlen⟩
    | succ k ih =>
      intro C valC acc hvalid hlen
      have hnot_univ : C.support ≠ Finset.univ := by
        intro huniv
        have hc := hvalid.card_support
        rw [huniv, Finset.card_univ, Fintype.card_fin] at hc
        omega
      obtain ⟨e₀, he₀_not, he₀_tight⟩ := exists_tight_extension hf hx hvalid.mem_tight.1 hnot_univ
      obtain ⟨e, s, top, valTop, hret, he_not, htop_eq, hval_eq, htight⟩ :=
        findTightExtensionM_spec hvalid.mem_tight.2 (List.finRange n)
          ⟨e₀, List.mem_finRange e₀, he₀_not, he₀_tight⟩
      have hvalid' : ValidRevChain f x top valTop ((e, s, C, valC) :: acc) :=
        .cons he_not htop_eq hval_eq htight hvalid
      have hlen' : ((e, s, C, valC) :: acc).length + k = n := by simp; omega
      have hih := ih top valTop ((e, s, C, valC) :: acc) hvalid' hlen'
      simpa [buildTightChainAuxM, TimeM.ret_bind, hret] using hih
  have hres := haux n ∅ 0 [] (.nil hf.map_empty) (by simp)
  refine ⟨?_, hres.1, hres.2, ?_⟩
  · have hcard : ((buildTightChainM f x).ret.1).support.card = Fintype.card (Fin n) := by
      dsimp only [buildTightChainM]
      rw [hres.1.card_support, hres.2, Fintype.card_fin]
    have huniv : ((buildTightChainM f x).ret.1).support = Finset.univ :=
      Finset.eq_univ_of_card _ hcard
    exact isOrthant_iff.2 fun i =>
      SignedSubset.mem_support.1 (huniv.symm ▸ Finset.mem_univ i)
  · have ht := buildTightChainAuxM_time_le f x n ∅ 0 []
    have hring : n * (5 * n + 1) = 5 * n ^ 2 + n := by ring
    exact hring ▸ ht

theorem buildTightChainM_time_le (f : SignedSubset (Fin n) → ℝ) (x : Fin n → ℝ) :
    (buildTightChainM f x).time ≤ 5 * n ^ 2 + n := by
  have ht := buildTightChainAuxM_time_le f x n ∅ 0 []
  have hring : n * (5 * n + 1) = 5 * n ^ 2 + n := by ring
  exact hring ▸ ht

theorem buildTightChainM_length_le (f : SignedSubset (Fin n) → ℝ) (x : Fin n → ℝ) :
    ((buildTightChainM f x).ret.2.2).length ≤ n := by
  have haux_len : ∀ k C v acc,
      ((buildTightChainAuxM f x k C v acc).ret.2.2).length ≤ acc.length + k := by
    intro k
    induction k with
    | zero => intro C v acc; simp [buildTightChainAuxM, TimeM.ret_pure]
    | succ k ih =>
      intro C v acc
      simp only [buildTightChainAuxM, TimeM.ret_bind]
      cases (findTightExtensionM f x C v (List.finRange n)).ret with
      | none => simp only [TimeM.ret_pure]; omega
      | some p =>
        rcases p with ⟨e, s, top, valTop⟩
        dsimp only
        have := ih top valTop ((e, s, C, v) :: acc)
        simp only [List.length_cons] at this
        omega
  simpa [buildTightChainM] using haux_len n ∅ 0 []

/-! ### Unified reverse-chain peeling (`O(n)` per coordinate) -/

/-- Reverse-chain peeling: given a tight set `D` with `valD = evalSigned x D`, a guard set
`guard` specifying which elements may be peeled, and a reverse chain `L`, peel every element `e`
in `L` belonging to `guard.support ∩ D.support` for which `D.erase e` remains tight.
Runs in `≤ 4 * L.length` ticks (`≤ L.length` oracle calls). -/
noncomputable def peelRevChainM (f : SignedSubset (Fin n) → ℝ) (x : Fin n → ℝ)
    (guard : SignedSubset (Fin n)) (D : SignedSubset (Fin n)) (valD : ℝ) :
    List (Fin n × Bool × SignedSubset (Fin n) × ℝ) → TimeM ℕ (SignedSubset (Fin n) × ℝ)
  | [] => pure (D, valD)
  | (e, _, _, _) :: rest => do
    TimeM.tick 1
    if e ∈ guard.support then
      if e ∈ D.pos then
        let D' := D.erase e
        let v' := valD - x e
        let ok ← isTightQueryM f D' v'
        if ok then peelRevChainM f x guard D' v' rest
        else peelRevChainM f x guard D valD rest
      else if e ∈ D.neg then
        let D' := D.erase e
        let v' := valD + x e
        let ok ← isTightQueryM f D' v'
        if ok then peelRevChainM f x guard D' v' rest
        else peelRevChainM f x guard D valD rest
      else
        peelRevChainM f x guard D valD rest
    else
      peelRevChainM f x guard D valD rest

theorem peelRevChainM_time_le (f : SignedSubset (Fin n) → ℝ) (x : Fin n → ℝ)
    (guard : SignedSubset (Fin n)) (D : SignedSubset (Fin n)) (valD : ℝ)
    (L : List (Fin n × Bool × SignedSubset (Fin n) × ℝ)) :
    (peelRevChainM f x guard D valD L).time ≤ 4 * L.length := by
  induction L generalizing D valD with
  | nil => simp [peelRevChainM, TimeM.time_pure]
  | cons hd rest ih =>
    rcases hd with ⟨e, s, prev, valPrev⟩
    simp only [peelRevChainM, TimeM.time_bind, TimeM.time_tick, List.length_cons]
    split_ifs with h1 h2 h3
    · simp only [TimeM.time_bind, isTightQueryM_time]
      split_ifs
      · have := ih (D.erase e) (valD - x e); omega
      · have := ih D valD; omega
    · simp only [TimeM.time_bind, isTightQueryM_time]
      split_ifs
      · have := ih (D.erase e) (valD + x e); omega
      · have := ih D valD; omega
    · have := ih D valD; omega
    · have := ih D valD; omega

lemma support_erase_eq' (A : SignedSubset (Fin n)) (i : Fin n) :
    (A.erase i).support = A.support.erase i := by
  ext k
  simp only [SignedSubset.mem_support, SignedSubset.pos_erase, SignedSubset.neg_erase,
    Finset.mem_erase]
  tauto

lemma conformal_le_union_inter {O A B : SignedSubset (Fin n)} (hA : A ≤ O) (hB : B ≤ O) :
    A.reducedUnion B ≤ O ∧
    (A.reducedUnion B).support = A.support ∪ B.support ∧
    A.reducedInter B ≤ O ∧
    (A.reducedInter B).support = A.support ∩ B.support := by
  refine ⟨⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro i hi
    rcases (SignedSubset.mem_reducedUnion_pos.1 hi).1 with h | h
    · exact hA.1 h
    · exact hB.1 h
  · intro i hi
    rcases (SignedSubset.mem_reducedUnion_neg.1 hi).1 with h | h
    · exact hA.2 h
    · exact hB.2 h
  · ext i
    simp only [SignedSubset.mem_support, SignedSubset.mem_reducedUnion_pos,
      SignedSubset.mem_reducedUnion_neg, Finset.mem_union]
    constructor
    · rintro (⟨h | h, _, _⟩ | ⟨h | h, _, _⟩) <;> tauto
    · rintro ((h | h) | (h | h))
      · exact Or.inl ⟨Or.inl h, fun h' => Finset.disjoint_left.1 O.disjoint (hA.1 h) (hA.2 h'),
          fun h' => Finset.disjoint_left.1 O.disjoint (hA.1 h) (hB.2 h')⟩
      · exact Or.inr ⟨Or.inl h, fun h' => Finset.disjoint_right.1 O.disjoint (hA.2 h) (hA.1 h'),
          fun h' => Finset.disjoint_right.1 O.disjoint (hA.2 h) (hB.1 h')⟩
      · exact Or.inl ⟨Or.inr h, fun h' => Finset.disjoint_left.1 O.disjoint (hB.1 h) (hA.2 h'),
          fun h' => Finset.disjoint_left.1 O.disjoint (hB.1 h) (hB.2 h')⟩
      · exact Or.inr ⟨Or.inr h, fun h' => Finset.disjoint_right.1 O.disjoint (hB.2 h) (hA.1 h'),
          fun h' => Finset.disjoint_right.1 O.disjoint (hB.2 h) (hB.1 h')⟩
  · intro i hi; exact hA.1 (SignedSubset.mem_reducedInter_pos.1 hi).1
  · intro i hi; exact hA.2 (SignedSubset.mem_reducedInter_neg.1 hi).1
  · ext i
    simp only [SignedSubset.mem_support, SignedSubset.mem_reducedInter_pos,
      SignedSubset.mem_reducedInter_neg, Finset.mem_inter]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> tauto
    · rintro ⟨h1 | h1, h2 | h2⟩
      · exact Or.inl ⟨h1, h2⟩
      · exact absurd (hB.2 h2) (Finset.disjoint_left.1 O.disjoint (hA.1 h1))
      · exact absurd (hA.2 h1) (Finset.disjoint_left.1 O.disjoint (hB.1 h2))
      · exact Or.inr ⟨h1, h2⟩

lemma eq_of_le_of_support_eq {O A B : SignedSubset (Fin n)}
    (hA : A ≤ O) (hB : B ≤ O) (hs : A.support = B.support) : A = B := by
  ext i
  · constructor
    · intro hi
      have h1 : i ∈ B.support := hs ▸ SignedSubset.mem_support.2 (Or.inl hi)
      rcases SignedSubset.mem_support.1 h1 with hp | hn
      · exact hp
      · exact absurd (hB.2 hn) (Finset.disjoint_left.1 O.disjoint (hA.1 hi))
    · intro hi
      have h1 : i ∈ A.support := hs.symm ▸ SignedSubset.mem_support.2 (Or.inl hi)
      rcases SignedSubset.mem_support.1 h1 with hp | hn
      · exact hp
      · exact absurd (hA.2 hn) (Finset.disjoint_left.1 O.disjoint (hB.1 hi))
  · constructor
    · intro hi
      have h1 : i ∈ B.support := hs ▸ SignedSubset.mem_support.2 (Or.inr hi)
      rcases SignedSubset.mem_support.1 h1 with hp | hn
      · exact absurd (hA.2 hi) (Finset.disjoint_left.1 O.disjoint (hB.1 hp))
      · exact hn
    · intro hi
      have h1 : i ∈ A.support := hs.symm ▸ SignedSubset.mem_support.2 (Or.inr hi)
      rcases SignedSubset.mem_support.1 h1 with hp | hn
      · exact absurd (hB.2 hi) (Finset.disjoint_left.1 O.disjoint (hA.1 hp))
      · exact hn

/-- Core correctness theorem for unified reverse-chain peeling: if `target` is minimal among
tight sets containing its protected part `Finset.univ \ guard.support`, and `D` starts tight
with `target ≤ D ≤ O_target` and already matches `target` outside `top.support ∩ guard.support`,
then `peelRevChainM` returns `target` exactly. -/
theorem peelRevChainM_eq_target {f : SignedSubset (Fin n) → ℝ} (hf : IsBisubmodularSystem f)
    {x : Fin n → ℝ} (hx : x ∈ bisubmodularPolyhedron f)
    {O_chain O_target guard target : SignedSubset (Fin n)}
    (hguard_tight : guard ∈ tightFamily f x)
    (hguard_le_chain : guard ≤ O_chain)
    (hguard_le_target : guard ≤ O_target)
    (htarget_tight : target ∈ tightFamily f x)
    (htarget_le : target ≤ O_target)
    (htarget_min : ∀ A ∈ tightFamily f x, A ≤ O_target →
      (∀ k, k ∉ guard.support → k ∈ target.support → k ∈ A.support) → target ≤ A)
    {top : SignedSubset (Fin n)} {valTop : ℝ}
    {L : List (Fin n × Bool × SignedSubset (Fin n) × ℝ)}
    (hchain : ValidRevChain f x top valTop L)
    (htop_le_chain : top ≤ O_chain)
    {D : SignedSubset (Fin n)} {valD : ℝ}
    (hD_tight : D ∈ tightFamily f x)
    (hD_val : valD = evalSigned x D)
    (htarget_le_D : target ≤ D)
    (hD_le : D ≤ O_target)
    (houtside : ∀ k, (k ∉ top.support ∨ k ∉ guard.support) →
      (k ∈ D.support ↔ k ∈ target.support)) :
    (peelRevChainM f x guard D valD L).ret.1 = target := by
  induction hchain generalizing D valD with
  | nil =>
    simp only [peelRevChainM, TimeM.ret_pure]
    refine eq_of_le_of_support_eq hD_le htarget_le ?_
    ext k
    exact houtside k (Or.inl (by simp))
  | @cons e s prev top' valPrev valTop' rest he_not htop' _ _ hrest ih =>
    have hprev_le_top' : prev ≤ top' := by
      rw [htop']
      cases s
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨fun i hi => by
          rw [SignedSubset.pos_insertNeg]; exact Finset.mem_erase.2
            ⟨fun h => he_not (h ▸ SignedSubset.mem_support.2 (Or.inl hi)), hi⟩,
          fun i hi => by rw [SignedSubset.neg_insertNeg]; exact Finset.mem_insert_of_mem hi⟩
      · simp only [↓reduceIte]
        exact ⟨fun i hi => by rw [SignedSubset.pos_insertPos]; exact Finset.mem_insert_of_mem hi,
          fun i hi => by
            rw [SignedSubset.neg_insertPos]; exact Finset.mem_erase.2
              ⟨fun h => he_not (h ▸ SignedSubset.mem_support.2 (Or.inr hi)), hi⟩⟩
    have hprev_le_chain : prev ≤ O_chain := le_trans hprev_le_top' htop_le_chain
    have htop'_supp : top'.support = insert e prev.support := by
      rw [htop']
      cases s <;> ext k <;>
        simp [SignedSubset.mem_support, SignedSubset.pos_insertPos, SignedSubset.neg_insertPos,
          SignedSubset.pos_insertNeg, SignedSubset.neg_insertNeg] <;> tauto
    simp only [peelRevChainM, TimeM.ret_bind]
    by_cases heg : e ∈ guard.support
    · simp only [heg, ↓reduceIte]
      have hDe_le : D.erase e ≤ O_target :=
        ⟨fun i hi => hD_le.1 (Finset.mem_erase.1 (SignedSubset.pos_erase D e ▸ hi)).2,
         fun i hi => hD_le.2 (Finset.mem_erase.1 (SignedSubset.neg_erase D e ▸ hi)).2⟩
      -- Key equivalence: `D.erase e ∈ tightFamily f x ↔ e ∉ target.support` (when `e ∈ D.support`).
      have herase_iff : e ∈ D.support → (D.erase e ∈ tightFamily f x ↔ e ∉ target.support) := by
        intro heD
        constructor
        · intro htight_e he_t
          have hle_t : target ≤ D.erase e :=
            htarget_min (D.erase e) htight_e hDe_le fun k hkg hkt => by
            have hk_ne : k ≠ e := fun h => hkg (h ▸ heg)
            rw [support_erase_eq', Finset.mem_erase]
            exact ⟨hk_ne, SignedSubset.support_mono htarget_le_D hkt⟩
          have h1 := SignedSubset.support_mono hle_t he_t
          rw [support_erase_eq'] at h1
          exact (Finset.mem_erase.1 h1).1 rfl
        · intro he_not_t
          -- Construct `B = (D ⊓ (prev ⊓ guard)) ⊔ target ∈ ℱ(x)` and prove `B = D.erase e`.
          have hpg_tight : prev.reducedInter guard ∈ tightFamily f x :=
            (tightFamily_closed_reducedUnion_reducedInter hf.isBisubmodular hx
              hrest.mem_tight.1 hguard_tight).2
          have hpg_le_target : prev.reducedInter guard ≤ O_target :=
            le_trans (SignedSubset.reducedInter_le_right prev guard) hguard_le_target
          have hpg_supp : (prev.reducedInter guard).support = prev.support ∩ guard.support :=
            (conformal_le_union_inter hprev_le_chain hguard_le_chain).2.2.2
          have hDpg_tight : D.reducedInter (prev.reducedInter guard) ∈ tightFamily f x :=
            (tightFamily_closed_reducedUnion_reducedInter hf.isBisubmodular hx
              hD_tight hpg_tight).2
          have hDpg_info := conformal_le_union_inter hD_le hpg_le_target
          have hB_tight :
              (D.reducedInter (prev.reducedInter guard)).reducedUnion target ∈ tightFamily f x :=
            (tightFamily_closed_reducedUnion_reducedInter hf.isBisubmodular hx
              hDpg_tight htarget_tight).1
          have hB_info := conformal_le_union_inter hDpg_info.2.2.1 htarget_le
          have hB_eq :
              (D.reducedInter (prev.reducedInter guard)).reducedUnion target = D.erase e := by
            refine eq_of_le_of_support_eq hB_info.1 hDe_le ?_
            rw [hB_info.2.1, hDpg_info.2.2.2, hpg_supp, support_erase_eq']
            ext k
            simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_erase]
            by_cases hke : k = e
            · subst hke; simp [he_not, he_not_t]
            · simp only [hke, ne_eq, not_false_eq_true, true_and]
              by_cases hkg : k ∈ guard.support
              · by_cases hkp : k ∈ prev.support
                · exact ⟨fun h => h.elim (fun a => a.1) (SignedSubset.support_mono htarget_le_D ·),
                    fun hkD => Or.inl ⟨hkD, hkp, hkg⟩⟩
                · have hk_not_top' : k ∉ top'.support := by
                    rw [htop'_supp, Finset.mem_insert]; push Not; exact ⟨hke, hkp⟩
                  have hiff := houtside k (Or.inl hk_not_top')
                  simp [hkp, hiff]
              · have hiff := houtside k (Or.inr hkg)
                simp [hkg, hiff]
          exact hB_eq ▸ hB_tight
      by_cases hep : e ∈ D.pos
      · simp only [hep, ↓reduceIte, TimeM.ret_bind]
        have heD : e ∈ D.support := SignedSubset.mem_support.2 (Or.inl hep)
        have hve : valD - x e = evalSigned x (D.erase e) := by
          rw [hD_val, evalSigned_erase_of_mem_pos x hep]
        by_cases hok : (isTightQueryM f (D.erase e) (valD - x e)).ret = true
        · simp only [hok, ↓reduceIte]
          have htight_e : D.erase e ∈ tightFamily f x := by
            rw [mem_tightFamily_iff, ← hve]
            exact (isTightQueryM_ret f (D.erase e) (valD - x e)).1 hok
          have he_not_t : e ∉ target.support := (herase_iff heD).1 htight_e
          have ht_le' : target ≤ D.erase e :=
            ⟨fun i hi => by
              rw [SignedSubset.pos_erase]; exact Finset.mem_erase.2
                ⟨fun h => he_not_t (h ▸ SignedSubset.mem_support.2 (Or.inl hi)), htarget_le_D.1 hi⟩,
             fun i hi => by
              rw [SignedSubset.neg_erase]; exact Finset.mem_erase.2
                ⟨fun h => he_not_t (h ▸ SignedSubset.mem_support.2 (Or.inr hi)), htarget_le_D.2 hi⟩⟩
          refine ih hprev_le_chain htight_e hve ht_le' hDe_le fun k hk => ?_
          rw [support_erase_eq', Finset.mem_erase]
          by_cases hke : k = e
          · subst hke; simp [he_not_t]
          · simp only [hke, ne_eq, not_false_eq_true, true_and]
            exact houtside k (hk.imp (fun hp => by
              rw [htop'_supp, Finset.mem_insert]; push Not; exact ⟨hke, hp⟩) id)
        · simp only [hok, Bool.false_eq_true, ↓reduceIte]
          have hnot_tight : D.erase e ∉ tightFamily f x := fun h =>
            hok ((isTightQueryM_ret f _ _).2 (hve.trans (mem_tightFamily_iff.1 h)))
          have he_t : e ∈ target.support := by
            by_contra hnt; exact hnot_tight ((herase_iff heD).2 hnt)
          refine ih hprev_le_chain hD_tight hD_val htarget_le_D hD_le fun k hk => ?_
          by_cases hke : k = e
          · subst hke; exact ⟨fun _ => he_t, fun _ => heD⟩
          · exact houtside k (hk.imp (fun hp => by
              rw [htop'_supp, Finset.mem_insert]; push Not; exact ⟨hke, hp⟩) id)
      · simp only [hep, ↓reduceIte]
        by_cases hen : e ∈ D.neg
        · simp only [hen, ↓reduceIte, TimeM.ret_bind]
          have heD : e ∈ D.support := SignedSubset.mem_support.2 (Or.inr hen)
          have hve : valD + x e = evalSigned x (D.erase e) := by
            rw [hD_val, evalSigned_erase_of_mem_neg x hen]
          by_cases hok : (isTightQueryM f (D.erase e) (valD + x e)).ret = true
          · simp only [hok, ↓reduceIte]
            have htight_e : D.erase e ∈ tightFamily f x := by
              rw [mem_tightFamily_iff, ← hve]
              exact (isTightQueryM_ret f (D.erase e) (valD + x e)).1 hok
            have he_not_t : e ∉ target.support := (herase_iff heD).1 htight_e
            have ht_le' : target ≤ D.erase e :=
              ⟨fun i hi => by
                rw [SignedSubset.pos_erase]
                exact Finset.mem_erase.2
                  ⟨fun h => he_not_t (h ▸ SignedSubset.mem_support.2 (Or.inl hi)),
                    htarget_le_D.1 hi⟩,
               fun i hi => by
                rw [SignedSubset.neg_erase]
                exact Finset.mem_erase.2
                  ⟨fun h => he_not_t (h ▸ SignedSubset.mem_support.2 (Or.inr hi)),
                    htarget_le_D.2 hi⟩⟩
            refine ih hprev_le_chain htight_e hve ht_le' hDe_le fun k hk => ?_
            rw [support_erase_eq', Finset.mem_erase]
            by_cases hke : k = e
            · subst hke; simp [he_not_t]
            · simp only [hke, ne_eq, not_false_eq_true, true_and]
              exact houtside k (hk.imp (fun hp => by
                rw [htop'_supp, Finset.mem_insert]; push Not; exact ⟨hke, hp⟩) id)
          · simp only [hok, Bool.false_eq_true, ↓reduceIte]
            have hnot_tight : D.erase e ∉ tightFamily f x := fun h =>
              hok ((isTightQueryM_ret f _ _).2 (hve.trans (mem_tightFamily_iff.1 h)))
            have he_t : e ∈ target.support := by
              by_contra hnt; exact hnot_tight ((herase_iff heD).2 hnt)
            refine ih hprev_le_chain hD_tight hD_val htarget_le_D hD_le fun k hk => ?_
            by_cases hke : k = e
            · subst hke; exact ⟨fun _ => he_t, fun _ => heD⟩
            · exact houtside k (hk.imp (fun hp => by
                rw [htop'_supp, Finset.mem_insert]; push Not; exact ⟨hke, hp⟩) id)
        · simp only [hen, ↓reduceIte]
          have he_notD : e ∉ D.support := by
            rw [SignedSubset.mem_support]; push Not; exact ⟨hep, hen⟩
          have he_not_t : e ∉ target.support :=
            fun ht => he_notD (SignedSubset.support_mono htarget_le_D ht)
          refine ih hprev_le_chain hD_tight hD_val htarget_le_D hD_le fun k hk => ?_
          by_cases hke : k = e
          · subst hke; simp [he_notD, he_not_t]
          · exact houtside k (hk.imp (fun hp => by
              rw [htop'_supp, Finset.mem_insert]; push Not; exact ⟨hke, hp⟩) id)
    · simp only [heg, ↓reduceIte]
      refine ih hprev_le_chain hD_tight hD_val htarget_le_D hD_le fun k hk => ?_
      by_cases hke : k = e
      · subst hke; exact houtside _ (Or.inr heg)
      · exact houtside k (hk.imp (fun hp => by
          rw [htop'_supp, Finset.mem_insert]; push Not; exact ⟨hke, hp⟩) id)

/-- If two guards agree on membership for all elements occurring in a valid reverse chain,
`peelRevChainM` returns identical sets. -/
theorem peelRevChainM_congr_guard {f : SignedSubset (Fin n) → ℝ} {x : Fin n → ℝ}
    {guard₁ guard₂ top : SignedSubset (Fin n)} {valTop : ℝ}
    {L : List (Fin n × Bool × SignedSubset (Fin n) × ℝ)}
    (hchain : ValidRevChain f x top valTop L)
    (hagree : ∀ a ∈ top.support, a ∈ guard₁.support ↔ a ∈ guard₂.support) :
    ∀ (D : SignedSubset (Fin n)) (valD : ℝ),
      (peelRevChainM f x guard₁ D valD L).ret.1 =
        (peelRevChainM f x guard₂ D valD L).ret.1 := by
  induction hchain with
  | nil => intro D valD; rfl
  | @cons a sa pa ta vpa vta ra ha_not hta _ _ hra iha =>
    have hpa_le_ta : pa ≤ ta := by
      rw [hta]
      cases sa
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨fun i hi => by
          rw [SignedSubset.pos_insertNeg]; exact Finset.mem_erase.2
            ⟨fun h => ha_not (h ▸ SignedSubset.mem_support.2 (Or.inl hi)), hi⟩,
          fun i hi => by rw [SignedSubset.neg_insertNeg]; exact Finset.mem_insert_of_mem hi⟩
      · simp only [↓reduceIte]
        exact ⟨fun i hi => by rw [SignedSubset.pos_insertPos]; exact Finset.mem_insert_of_mem hi,
          fun i hi => by
            rw [SignedSubset.neg_insertPos]; exact Finset.mem_erase.2
              ⟨fun h => ha_not (h ▸ SignedSubset.mem_support.2 (Or.inr hi)), hi⟩⟩
    have ha_in_ta : a ∈ ta.support := by
      rw [hta]; cases sa <;> simp [SignedSubset.mem_support, SignedSubset.pos_insertPos,
        SignedSubset.neg_insertNeg]
    have hiff_a := hagree a ha_in_ta
    have hagree_pa : ∀ b ∈ pa.support, b ∈ guard₁.support ↔ b ∈ guard₂.support :=
      fun b hb => hagree b (SignedSubset.support_mono hpa_le_ta hb)
    intro D valD
    simp only [peelRevChainM, TimeM.ret_bind]
    by_cases h1 : a ∈ guard₁.support
    · have h2 : a ∈ guard₂.support := hiff_a.1 h1
      simp only [h1, h2, ↓reduceIte]
      by_cases hp : a ∈ D.pos
      · simp only [hp, ↓reduceIte, TimeM.ret_bind]
        split_ifs
        · exact iha hagree_pa (D.erase a) (valD - x a)
        · exact iha hagree_pa D valD
      · simp only [hp, ↓reduceIte]
        by_cases hn : a ∈ D.neg
        · simp only [hn, ↓reduceIte, TimeM.ret_bind]
          split_ifs
          · exact iha hagree_pa (D.erase a) (valD + x a)
          · exact iha hagree_pa D valD
        · simp only [hn, ↓reduceIte]
          exact iha hagree_pa D valD
    · have h2 : a ∉ guard₂.support := fun h => h1 (hiff_a.2 h)
      simp only [h1, h2, ↓reduceIte]
      exact iha hagree_pa D valD


end OracleChain

end Papers.arxiv_2405_01039
