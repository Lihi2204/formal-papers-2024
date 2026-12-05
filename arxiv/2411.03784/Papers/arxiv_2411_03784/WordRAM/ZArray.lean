module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Solon P. Pissis, "Optimal prefix-suffix
   queries with applications", arXiv:2411.03784, https://arxiv.org/abs/2411.03784. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_03784.Combinatorics
public import CslibFrontier.Algorithms.Lean.ZFunction.Basic
public import CslibFrontier.Computability.WordRAM.ListArray
public import CslibFrontier.Computability.WordRAM.Notation

import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Mathlib.Tactic.FinCases

/-!
# Relocatable Word-RAM `PrefSuf` Value Evaluator, Reverse Copy, and Z-Array Construction

This module provides relocatable `Cslib.WordRAM.Code .standard` subroutines shared across the
linear-time, optimal packed, and bipartite pattern matching constructions:

* `prefSufFromValuesCode`: computes `prefSufCompactFromValues n p zFwd zRev i j` in `≤ 40`
  instructions with zero memory writes.
* `reverseCopyCode`: writes `s.reverse` at a disjoint destination base address in `≤ 9 * |s| + 4`
  instructions.
* `zArrayCode`: constructs `zFunction s` at any disjoint destination base address in
  `≤ 45 * |s| + 10` instructions.
-/

public section

namespace Papers.arxiv_2411_03784

open Cslib.WordRAM
open Cslib.Algorithms.Lean.ZFunction

/-! ## Potential-based loop execution helper -/

/-- Potential-method loop rule: if each iteration preserving `I` takes `T` steps with
`T + 2 + Φ z' ≤ Φ z`, the full loop terminates within `Φ x + 2` instructions at a state
satisfying `I y ∧ ¬ c.Holds y`. -/
theorem execWithin_loop_potential {B : Basis} {r w : ℕ} {c : Cond r} {body : Code B r}
    (I : Data r → Prop) (Φ : Data r → ℕ)
    (hstep : ∀ z, I z → c.Holds z →
      ∃ z' T, ExecWithin w body z z' T ∧ I z' ∧ T + 2 + Φ z' ≤ Φ z)
    {x : Data r} (hI : I x) :
    ∃ y, ExecWithin w (.loop c body) x y (Φ x + 2) ∧ I y ∧ ¬ c.Holds y := by
  induction hΦ : Φ x using Nat.strongRecOn generalizing x with
  | ind n ih =>
    by_cases hc : c.Holds x
    · obtain ⟨x', T, hb, hI', hdec⟩ := hstep x hI hc
      obtain ⟨y, hrest, hIy, hstop⟩ := ih (Φ x') (by omega) hI' rfl
      exact ⟨y, (ExecWithin.loop_iter hc hb hrest).mono (by omega), hIy, hstop⟩
    · exact ⟨x, (ExecWithin.loop_exit hc).mono (by omega), hI, hc⟩

/-! ## `O(1)` Word-RAM computation of `prefSufCompactFromValues` -/

namespace PrefSufValReg

/-- Input: string length `n`. -/
abbrev rN : Fin 12 := 0
/-- Input: minimum period `p` (or `0` when not periodic). -/
abbrev rP : Fin 12 := 1
/-- Input: `Z(T)[L]`. -/
abbrev rZFwd : Fin 12 := 2
/-- Input: `Z(T^R)[L]`. -/
abbrev rZRev : Fin 12 := 3
/-- Input: query index `i`. -/
abbrev rI : Fin 12 := 4
/-- Input: query index `j`. -/
abbrev rJ : Fin 12 := 5
/-- Output: `CompactAP.start`. -/
abbrev rStart : Fin 12 := 6
/-- Output: `CompactAP.step`. -/
abbrev rStep : Fin 12 := 7
/-- Output: `CompactAP.count`. -/
abbrev rCount : Fin 12 := 8
private abbrev t0 : Fin 12 := 9
private abbrev t1 : Fin 12 := 10
private abbrev t2 : Fin 12 := 11

end PrefSufValReg

private def prefSufPeriodicFlagCode : Code .standard 12 :=
  open PrefSufValReg in
  ram[
    rStart ← #0;
    rStep ← #0;
    if rStart < rP then [
      rCount ← rP + rP;
      if rN < rCount then [
        rStep ← #0
      ] else [
        if rP < t2 then [
          rCount ← t2 % rP;
          if rCount = rStart then [
            rStep ← #1
          ] else [
            rStep ← #0
          ]
        ] else [
          rStep ← #0
        ]
      ]
    ] else [
      rStep ← #0
    ]
  ]

private def prefSufAperiodicCode : Code .standard 12 :=
  open PrefSufValReg in
  .seq (ram[
      if t1 = rN then [
        rStart ← #1
      ] else [
        rCount ← rN - t1;
        if rZRev < rCount then [
          rStart ← #0
        ] else [
          rStart ← #1
        ]
      ] ])
    (.seq (ram[
        rStep ← #0;
        if rJ = rStep then [
          rStep ← #1
        ] else [
          if rZFwd < rJ then [
            rStep ← #0
          ] else [
            rStep ← #1
          ]
        ] ])
      (ram[
        t1 ← #0;
        if t1 < rStart then [
          if t1 < rStep then [
            rStart ← #0;
            rStep ← t2;
            rCount ← #2
          ] else [
            rStart ← #0;
            rStep ← #1;
            rCount ← #1
          ]
        ] else [
          if t1 < rStep then [
            rStart ← t2;
            rStep ← #1;
            rCount ← #1
          ] else [
            rStart ← #0;
            rStep ← #1;
            rCount ← #0
          ]
        ] ]))

/-- Straight-line `O(1)` Word-RAM routine computing `prefSufCompactFromValues` into
`(rStart, rStep, rCount)` without reading or modifying memory. -/
def prefSufFromValuesCode : Code .standard 12 :=
  open PrefSufValReg in
  .seq (ram[ t0 ← #1; t1 ← rI + t0 ])
    (.branch (.lt t1 rJ)
      (ram[ rStart ← #0; rStep ← #1; rCount ← #0 ])
      (.branch (.eq rJ t1)
        (ram[ rStart ← #0; rStep ← #1; rCount ← #1 ])
        (.seq (ram[ t2 ← rI - rJ; t2 ← t2 + t0 ])
          (.seq prefSufPeriodicFlagCode
            (.branch (.lt rStart rStep)
              (ram[ rStart ← #0; rStep ← rP; rCount ← t2 / rP; rCount ← rCount + t0 ])
              prefSufAperiodicCode)))))

/-- `prefSufFromValuesCode` computes `prefSufCompactFromValues` in at most `45` Word-RAM
instructions, preserving memory and all six input registers. -/
theorem prefSufFromValuesCode_exec {w : ℕ} (x : Data 12)
    (hfit_n : Fits w (2 * x.regs PrefSufValReg.rN + 2))
    (hfit_p : Fits w (2 * x.regs PrefSufValReg.rP + 2))
    (hfit_i : Fits w (x.regs PrefSufValReg.rI + 2)) :
    let n := x.regs PrefSufValReg.rN
    let p := x.regs PrefSufValReg.rP
    let zFwd := x.regs PrefSufValReg.rZFwd
    let zRev := x.regs PrefSufValReg.rZRev
    let i := x.regs PrefSufValReg.rI
    let j := x.regs PrefSufValReg.rJ
    let ap := prefSufCompactFromValues n p zFwd zRev i j
    ∃ y, ExecWithin w prefSufFromValuesCode x y 45 ∧
      y.regs PrefSufValReg.rStart = ap.start ∧
      y.regs PrefSufValReg.rStep = ap.step ∧
      y.regs PrefSufValReg.rCount = ap.count ∧
      y.mem = x.mem ∧
      ∀ r : Fin 12, r.val < 6 → y.regs r = x.regs r := by
  intro n p zFwd zRev i j ap
  have hf0 : Fits w 0 := hfit_n.of_le (by omega)
  have hf1 : Fits w 1 := hfit_n.of_le (by omega)
  have hf2 : Fits w 2 := hfit_n.of_le (by omega)
  have hfi1 : Fits w (i + 1) := hfit_i.of_le (by omega)
  have hfp2 : Fits w (p + p) := hfit_p.of_le (by omega)
  have hf_l : Fits w (i - j + 1) := hfit_i.of_le (by omega)
  have hf_div : Fits w ((i - j + 1) / p + 1) := hfit_i.of_le (by
    have := Nat.div_le_self (i - j + 1) p; omega)
  have hf_sub : Fits w (n - (i + 1)) := hfit_n.of_le (by omega)
  have hf_mod : Fits w ((i - j + 1) % p) := hfit_i.of_le (by
    have := Nat.mod_le (i - j + 1) p; omega)
  have hinit : ∃ x₁, ExecWithin (B := .standard) w (ram[
      PrefSufValReg.t0 ← #1; PrefSufValReg.t1 ← PrefSufValReg.rI + PrefSufValReg.t0 ]) x x₁ 2 ∧
      x₁.regs PrefSufValReg.t0 = 1 ∧ x₁.regs PrefSufValReg.t1 = i + 1 ∧ x₁.mem = x.mem ∧
      ∀ r : Fin 12, r.val < 6 → x₁.regs r = x.regs r := by
    refine WP.exists_execWithin ?_
    wram_exec [hf1, hfi1]
    refine ⟨by wram_simp, by wram_simp; rfl, rfl, fun r hr ↦ ?_⟩
    fin_cases r <;> (dsimp only at hr ⊢; first | omega | wram_simp)
  obtain ⟨x₁, he_init, hx₁_t0, hx₁_t1, hx₁_mem, hx₁_fr⟩ := hinit
  have hx₁_rN : x₁.regs PrefSufValReg.rN = n := hx₁_fr PrefSufValReg.rN (by decide)
  have hx₁_rP : x₁.regs PrefSufValReg.rP = p := hx₁_fr PrefSufValReg.rP (by decide)
  have hx₁_rZF : x₁.regs PrefSufValReg.rZFwd = zFwd := hx₁_fr PrefSufValReg.rZFwd (by decide)
  have hx₁_rZR : x₁.regs PrefSufValReg.rZRev = zRev := hx₁_fr PrefSufValReg.rZRev (by decide)
  have hx₁_rI : x₁.regs PrefSufValReg.rI = i := hx₁_fr PrefSufValReg.rI (by decide)
  have hx₁_rJ : x₁.regs PrefSufValReg.rJ = j := hx₁_fr PrefSufValReg.rJ (by decide)
  by_cases hlt1 : i + 1 < j
  · have hc1 : (Cond.lt PrefSufValReg.t1 PrefSufValReg.rJ).Holds x₁ := by
      simp only [Cond.holds_lt, hx₁_t1, hx₁_rJ]; exact hlt1
    have hb : ∃ y, ExecWithin (B := .standard) w (ram[
        PrefSufValReg.rStart ← #0; PrefSufValReg.rStep ← #1; PrefSufValReg.rCount ← #0 ])
        x₁ y 3 ∧ y.regs PrefSufValReg.rStart = 0 ∧ y.regs PrefSufValReg.rStep = 1 ∧
        y.regs PrefSufValReg.rCount = 0 ∧ y.mem = x₁.mem ∧
        ∀ r : Fin 12, r.val < 6 → y.regs r = x₁.regs r := by
      refine WP.exists_execWithin ?_
      wram_exec [hf0, hf1]
      refine ⟨by wram_simp, by wram_simp, by wram_simp, rfl, fun r hr ↦ ?_⟩
      fin_cases r <;> (dsimp only at hr ⊢; first | omega | wram_simp)
    obtain ⟨y, hy, hst, hsp, hct, hmem, hfr⟩ := hb
    have hap0 : ap = ⟨0, 1, 0⟩ := prefSufCompactFromValues_of_lt n p zFwd zRev i j hlt1
    refine ⟨y, (he_init.seq (ExecWithin.branch_pos hc1 hy)).mono (by omega), ?_, ?_, ?_,
      hmem.trans hx₁_mem, fun r hr ↦ (hfr r hr).trans (hx₁_fr r hr)⟩
    · rw [hap0]; exact hst
    · rw [hap0]; exact hsp
    · rw [hap0]; exact hct
  · have hnc1 : ¬ (Cond.lt PrefSufValReg.t1 PrefSufValReg.rJ).Holds x₁ := by
      simp only [Cond.holds_lt, hx₁_t1, hx₁_rJ]; exact hlt1
    by_cases heq1 : j = i + 1
    · have hc2 : (Cond.eq PrefSufValReg.rJ PrefSufValReg.t1).Holds x₁ := by
        simp only [Cond.holds_eq, hx₁_t1, hx₁_rJ]; exact heq1
      have hb : ∃ y, ExecWithin (B := .standard) w (ram[
          PrefSufValReg.rStart ← #0; PrefSufValReg.rStep ← #1; PrefSufValReg.rCount ← #1 ])
          x₁ y 3 ∧ y.regs PrefSufValReg.rStart = 0 ∧ y.regs PrefSufValReg.rStep = 1 ∧
          y.regs PrefSufValReg.rCount = 1 ∧ y.mem = x₁.mem ∧
          ∀ r : Fin 12, r.val < 6 → y.regs r = x₁.regs r := by
        refine WP.exists_execWithin ?_
        wram_exec [hf0, hf1]
        refine ⟨by wram_simp, by wram_simp, by wram_simp, rfl, fun r hr ↦ ?_⟩
        fin_cases r <;> (dsimp only at hr ⊢; first | omega | wram_simp)
      obtain ⟨y, hy, hst, hsp, hct, hmem, hfr⟩ := hb
      have hap1 : ap = ⟨0, 1, 1⟩ := prefSufCompactFromValues_of_eq n p zFwd zRev i j heq1
      refine ⟨y, (he_init.seq (ExecWithin.branch_neg hnc1 (ExecWithin.branch_pos hc2 hy))).mono
          (by omega), ?_, ?_, ?_, hmem.trans hx₁_mem, fun r hr ↦ (hfr r hr).trans (hx₁_fr r hr)⟩
      · rw [hap1]; exact hst
      · rw [hap1]; exact hsp
      · rw [hap1]; exact hct
    · have hnc2 : ¬ (Cond.eq PrefSufValReg.rJ PrefSufValReg.t1).Holds x₁ := by
        simp only [Cond.holds_eq, hx₁_t1, hx₁_rJ]; exact heq1
      set L := i - j + 1
      have hL : ∃ x₂, ExecWithin (B := .standard) w (ram[
          PrefSufValReg.t2 ← PrefSufValReg.rI - PrefSufValReg.rJ;
          PrefSufValReg.t2 ← PrefSufValReg.t2 + PrefSufValReg.t0 ]) x₁ x₂ 2 ∧
          x₂.regs PrefSufValReg.t0 = 1 ∧ x₂.regs PrefSufValReg.t1 = i + 1 ∧
          x₂.regs PrefSufValReg.t2 = L ∧ x₂.mem = x₁.mem ∧
          ∀ r : Fin 12, r.val < 6 → x₂.regs r = x₁.regs r := by
        refine WP.exists_execWithin ?_
        wram_exec [hx₁_rI, hx₁_rJ, hx₁_t0, hf_l, hfit_i.of_le (by omega : i - j ≤ i + 2)]
        refine ⟨by wram_simp [hx₁_t0], by wram_simp [hx₁_t1], by wram_simp [L], rfl,
          fun r hr ↦ ?_⟩
        fin_cases r <;> (dsimp only at hr ⊢; first | omega | wram_simp)
      obtain ⟨x₂, heL, hx₂_t0, hx₂_t1, hx₂_t2, hx₂_mem, hx₂_fr⟩ := hL
      have hx₂_rN : x₂.regs PrefSufValReg.rN = n := (hx₂_fr _ (by decide)).trans hx₁_rN
      have hx₂_rP : x₂.regs PrefSufValReg.rP = p := (hx₂_fr _ (by decide)).trans hx₁_rP
      have hx₂_rZF : x₂.regs PrefSufValReg.rZFwd = zFwd := (hx₂_fr _ (by decide)).trans hx₁_rZF
      have hx₂_rZR : x₂.regs PrefSufValReg.rZRev = zRev := (hx₂_fr _ (by decide)).trans hx₁_rZR
      have hx₂_rJ : x₂.regs PrefSufValReg.rJ = j := (hx₂_fr _ (by decide)).trans hx₁_rJ
      set perFlag : ℕ := if 0 < p ∧ 2 * p ≤ n ∧ p < L ∧ L % p = 0 then 1 else 0
      have hflag : ∃ x₃, ExecWithin w prefSufPeriodicFlagCode x₂ x₃ 12 ∧
          x₃.regs PrefSufValReg.rStart = 0 ∧ x₃.regs PrefSufValReg.rStep = perFlag ∧
          x₃.regs PrefSufValReg.t0 = 1 ∧ x₃.regs PrefSufValReg.t1 = i + 1 ∧
          x₃.regs PrefSufValReg.t2 = L ∧ x₃.mem = x₂.mem ∧
          ∀ r : Fin 12, r.val < 6 → x₃.regs r = x₂.regs r := by
        refine WP.exists_execWithin ?_
        unfold prefSufPeriodicFlagCode
        wram_exec [hx₂_rN, hx₂_rP, hx₂_t2, hf0, hf1, hfp2, hf_mod]
        all_goals
          refine ⟨by wram_simp, ?_, by wram_simp [hx₂_t0], by wram_simp [hx₂_t1],
            by wram_simp [hx₂_t2], rfl, fun r hr ↦ ?_⟩
        all_goals
          first
          | (fin_cases r <;> (dsimp only at hr ⊢; first | omega | wram_simp))
          | (wram_simp [perFlag]; split_ifs <;> omega)
      obtain ⟨x₃, heFlag, hx₃_st, hx₃_sp, hx₃_t0, hx₃_t1, hx₃_t2, hx₃_mem, hx₃_fr⟩ := hflag
      have hx₃_rN : x₃.regs PrefSufValReg.rN = n := (hx₃_fr _ (by decide)).trans hx₂_rN
      have hx₃_rP : x₃.regs PrefSufValReg.rP = p := (hx₃_fr _ (by decide)).trans hx₂_rP
      have hx₃_rZF : x₃.regs PrefSufValReg.rZFwd = zFwd := (hx₃_fr _ (by decide)).trans hx₂_rZF
      have hx₃_rZR : x₃.regs PrefSufValReg.rZRev = zRev := (hx₃_fr _ (by decide)).trans hx₂_rZR
      have hx₃_rJ : x₃.regs PrefSufValReg.rJ = j := (hx₃_fr _ (by decide)).trans hx₂_rJ
      by_cases hper : 0 < p ∧ 2 * p ≤ n ∧ p < L ∧ L % p = 0
      · have hc3 : (Cond.lt PrefSufValReg.rStart PrefSufValReg.rStep).Holds x₃ := by
          simp only [Cond.holds_lt, hx₃_st, hx₃_sp, perFlag, hper]
          exact Nat.zero_lt_one
        have hb : ∃ y, ExecWithin (B := .standard) w (ram[
            PrefSufValReg.rStart ← #0; PrefSufValReg.rStep ← PrefSufValReg.rP;
            PrefSufValReg.rCount ← PrefSufValReg.t2 / PrefSufValReg.rP;
            PrefSufValReg.rCount ← PrefSufValReg.rCount + PrefSufValReg.t0 ]) x₃ y 4 ∧
            y.regs PrefSufValReg.rStart = 0 ∧ y.regs PrefSufValReg.rStep = p ∧
            y.regs PrefSufValReg.rCount = L / p + 1 ∧ y.mem = x₃.mem ∧
            ∀ r : Fin 12, r.val < 6 → y.regs r = x₃.regs r := by
          refine WP.exists_execWithin ?_
          wram_exec [hx₃_rP, hx₃_t0, hx₃_t2, hf0, hf_div,
            hfit_i.of_le (by have := Nat.div_le_self L p; omega : L / p ≤ i + 2)]
          refine ⟨by wram_simp, by wram_simp, by wram_simp, rfl, fun r hr ↦ ?_⟩
          fin_cases r <;> (dsimp only at hr ⊢; first | omega | wram_simp)
        obtain ⟨y, hy, hst, hsp, hct, hmem, hfr⟩ := hb
        have hapP : ap = ⟨0, p, L / p + 1⟩ :=
          prefSufCompactFromValues_of_periodic n p zFwd zRev i j (by omega) hper
        refine ⟨y, (he_init.seq (ExecWithin.branch_neg hnc1 (ExecWithin.branch_neg hnc2
          (heL.seq (heFlag.seq (ExecWithin.branch_pos hc3 hy)))))).mono (by omega), ?_, ?_, ?_,
          hmem.trans (hx₃_mem.trans (hx₂_mem.trans hx₁_mem)),
          fun r hr ↦ (hfr r hr).trans ((hx₃_fr r hr).trans ((hx₂_fr r hr).trans (hx₁_fr r hr)))⟩
        · rw [hapP]; exact hst
        · rw [hapP]; exact hsp
        · rw [hapP]; exact hct
      · have hnc3 : ¬ (Cond.lt PrefSufValReg.rStart PrefSufValReg.rStep).Holds x₃ := by
          simp only [Cond.holds_lt, hx₃_st, hx₃_sp, perFlag, hper, ↓reduceIte, Nat.lt_irrefl,
            not_false_eq_true]
        set prefFlag : ℕ := if i + 1 = n ∨ n - i - 1 ≤ zRev then 1 else 0
        set sufFlag : ℕ := if j = 0 ∨ j ≤ zFwd then 1 else 0
        have ha1 : ∃ x₄, ExecWithin (B := .standard) w (ram[
            if PrefSufValReg.t1 = PrefSufValReg.rN then [ PrefSufValReg.rStart ← #1 ]
            else [
              PrefSufValReg.rCount ← PrefSufValReg.rN - PrefSufValReg.t1;
              if PrefSufValReg.rZRev < PrefSufValReg.rCount then [ PrefSufValReg.rStart ← #0 ]
              else [ PrefSufValReg.rStart ← #1 ] ] ]) x₃ x₄ 7 ∧
            x₄.regs PrefSufValReg.rStart = prefFlag ∧ x₄.regs PrefSufValReg.t2 = L ∧
            x₄.mem = x₃.mem ∧ ∀ r : Fin 12, r.val < 6 → x₄.regs r = x₃.regs r := by
          refine WP.exists_execWithin ?_
          wram_exec [hx₃_t1, hx₃_rN, hx₃_rZR, hf0, hf1, hf_sub]
          all_goals
            refine ⟨?_, by wram_simp [hx₃_t2], rfl, fun r hr ↦ ?_⟩
          all_goals
            first
            | (fin_cases r <;> (dsimp only at hr ⊢; first | omega | wram_simp))
            | (wram_simp [prefFlag]; split_ifs <;> omega)
        obtain ⟨x₄, heA1, hx₄_st, hx₄_t2, hx₄_mem, hx₄_fr⟩ := ha1
        have hx₄_rZF : x₄.regs PrefSufValReg.rZFwd = zFwd := (hx₄_fr _ (by decide)).trans hx₃_rZF
        have hx₄_rJ : x₄.regs PrefSufValReg.rJ = j := (hx₄_fr _ (by decide)).trans hx₃_rJ
        have ha2 : ∃ x₅, ExecWithin (B := .standard) w (ram[
            PrefSufValReg.rStep ← #0;
            if PrefSufValReg.rJ = PrefSufValReg.rStep then [ PrefSufValReg.rStep ← #1 ]
            else [
              if PrefSufValReg.rZFwd < PrefSufValReg.rJ then [ PrefSufValReg.rStep ← #0 ]
              else [ PrefSufValReg.rStep ← #1 ] ] ]) x₄ x₅ 7 ∧
            x₅.regs PrefSufValReg.rStart = prefFlag ∧ x₅.regs PrefSufValReg.rStep = sufFlag ∧
            x₅.regs PrefSufValReg.t2 = L ∧ x₅.mem = x₄.mem ∧
            ∀ r : Fin 12, r.val < 6 → x₅.regs r = x₄.regs r := by
          refine WP.exists_execWithin ?_
          wram_exec [hx₄_rJ, hx₄_rZF, hf0, hf1]
          all_goals
            refine ⟨by wram_simp [hx₄_st], ?_, by wram_simp [hx₄_t2], rfl, fun r hr ↦ ?_⟩
          all_goals
            first
            | (fin_cases r <;> (dsimp only at hr ⊢; first | omega | wram_simp))
            | (wram_simp [sufFlag]; split_ifs <;> omega)
        obtain ⟨x₅, heA2, hx₅_st, hx₅_sp, hx₅_t2, hx₅_mem, hx₅_fr⟩ := ha2
        have ha3 : ∃ y, ExecWithin (B := .standard) w (ram[
            PrefSufValReg.t1 ← #0;
            if PrefSufValReg.t1 < PrefSufValReg.rStart then [
              if PrefSufValReg.t1 < PrefSufValReg.rStep then [
                PrefSufValReg.rStart ← #0; PrefSufValReg.rStep ← PrefSufValReg.t2;
                PrefSufValReg.rCount ← #2 ]
              else [
                PrefSufValReg.rStart ← #0; PrefSufValReg.rStep ← #1;
                PrefSufValReg.rCount ← #1 ] ]
            else [
              if PrefSufValReg.t1 < PrefSufValReg.rStep then [
                PrefSufValReg.rStart ← PrefSufValReg.t2; PrefSufValReg.rStep ← #1;
                PrefSufValReg.rCount ← #1 ]
              else [
                PrefSufValReg.rStart ← #0; PrefSufValReg.rStep ← #1;
                PrefSufValReg.rCount ← #0 ] ] ]) x₅ y 8 ∧
            y.regs PrefSufValReg.rStart = ap.start ∧ y.regs PrefSufValReg.rStep = ap.step ∧
            y.regs PrefSufValReg.rCount = ap.count ∧ y.mem = x₅.mem ∧
            ∀ r : Fin 12, r.val < 6 → y.regs r = x₅.regs r := by
          have hap : ap =
              let isPref := i + 1 = n ∨ n - i - 1 ≤ zRev
              let isSuf := j = 0 ∨ j ≤ zFwd
              if isPref ∧ isSuf then ⟨0, L, 2⟩
              else if isPref then ⟨0, 1, 1⟩
              else if isSuf then ⟨L, 1, 1⟩
              else ⟨0, 1, 0⟩ :=
            prefSufCompactFromValues_of_not_periodic n p zFwd zRev i j (by omega) hper
          by_cases hP : i + 1 = n ∨ n - i - 1 ≤ zRev <;> by_cases hS : j = 0 ∨ j ≤ zFwd
          · have hst5 : x₅.regs PrefSufValReg.rStart = 1 := by
              simp only [hx₅_st, prefFlag, hP, ↓reduceIte]
            have hsp5 : x₅.regs PrefSufValReg.rStep = 1 := by
              simp only [hx₅_sp, sufFlag, hS, ↓reduceIte]
            have hap' : ap = ⟨0, L, 2⟩ := by simp only [hap, hP, hS, and_self, ↓reduceIte]
            refine WP.exists_execWithin ?_
            wram_exec [hst5, hsp5, hx₅_t2, hf0, hf1, hf2]
            refine ⟨by wram_simp [hap'], by wram_simp [hap'], by wram_simp [hap'], rfl,
              fun r hr ↦ ?_⟩
            fin_cases r <;> (dsimp only at hr ⊢; first | omega | wram_simp)
          · have hst5 : x₅.regs PrefSufValReg.rStart = 1 := by
              simp only [hx₅_st, prefFlag, hP, ↓reduceIte]
            have hsp5 : x₅.regs PrefSufValReg.rStep = 0 := by
              simp only [hx₅_sp, sufFlag, hS, ↓reduceIte]
            have hap' : ap = ⟨0, 1, 1⟩ := by simp only [hap, hP, hS, and_false, ↓reduceIte]
            refine WP.exists_execWithin ?_
            wram_exec [hst5, hsp5, hx₅_t2, hf0, hf1, hf2]
            refine ⟨by wram_simp [hap'], by wram_simp [hap'], by wram_simp [hap'], rfl,
              fun r hr ↦ ?_⟩
            fin_cases r <;> (dsimp only at hr ⊢; first | omega | wram_simp)
          · have hst5 : x₅.regs PrefSufValReg.rStart = 0 := by
              simp only [hx₅_st, prefFlag, hP, ↓reduceIte]
            have hsp5 : x₅.regs PrefSufValReg.rStep = 1 := by
              simp only [hx₅_sp, sufFlag, hS, ↓reduceIte]
            have hap' : ap = ⟨L, 1, 1⟩ := by simp only [hap, hP, hS, false_and, ↓reduceIte]
            refine WP.exists_execWithin ?_
            wram_exec [hst5, hsp5, hx₅_t2, hf0, hf1, hf2]
            refine ⟨by wram_simp [hap'], by wram_simp [hap'], by wram_simp [hap'], rfl,
              fun r hr ↦ ?_⟩
            fin_cases r <;> (dsimp only at hr ⊢; first | omega | wram_simp)
          · have hst5 : x₅.regs PrefSufValReg.rStart = 0 := by
              simp only [hx₅_st, prefFlag, hP, ↓reduceIte]
            have hsp5 : x₅.regs PrefSufValReg.rStep = 0 := by
              simp only [hx₅_sp, sufFlag, hS, ↓reduceIte]
            have hap' : ap = ⟨0, 1, 0⟩ := by simp only [hap, hP, hS, and_false, ↓reduceIte]
            refine WP.exists_execWithin ?_
            wram_exec [hst5, hsp5, hx₅_t2, hf0, hf1, hf2]
            refine ⟨by wram_simp [hap'], by wram_simp [hap'], by wram_simp [hap'], rfl,
              fun r hr ↦ ?_⟩
            fin_cases r <;> (dsimp only at hr ⊢; first | omega | wram_simp)
        obtain ⟨y, heA3, hst, hsp, hct, hmem, hfr⟩ := ha3
        refine ⟨y, (he_init.seq (ExecWithin.branch_neg hnc1 (ExecWithin.branch_neg hnc2
          (heL.seq (heFlag.seq (ExecWithin.branch_neg hnc3
            (heA1.seq (heA2.seq heA3)))))))).mono (by omega), hst, hsp, hct,
          hmem.trans (hx₅_mem.trans (hx₄_mem.trans (hx₃_mem.trans (hx₂_mem.trans hx₁_mem)))),
          fun r hr ↦ (hfr r hr).trans ((hx₅_fr r hr).trans ((hx₄_fr r hr).trans
            ((hx₃_fr r hr).trans ((hx₂_fr r hr).trans (hx₁_fr r hr)))))⟩

/-! ## Relocatable reverse copy (`reverseCopyCode`) -/

namespace RevCopyReg

/-- Source base address. -/
abbrev srcBase : Fin 8 := 0
/-- Destination base address. -/
abbrev dstBase : Fin 8 := 1
/-- String length. -/
abbrev len : Fin 8 := 2
private abbrev idx : Fin 8 := 3
private abbrev one : Fin 8 := 4
private abbrev t0 : Fin 8 := 5
private abbrev t1 : Fin 8 := 6
private abbrev ch : Fin 8 := 7

end RevCopyReg

private def reverseCopyBody : Code .standard 8 :=
  open RevCopyReg in
  ram[
    t0 ← srcBase + idx;
    ch ← *t0;
    t1 ← len - one;
    t1 ← t1 - idx;
    t1 ← dstBase + t1;
    *t1 ← ch;
    idx ← idx + one
  ]

/-- Copy `s` at `[srcBase, srcBase + |s|)` in reverse order to `[dstBase, dstBase + |s|)`. -/
def reverseCopyCode : Code .standard 8 :=
  open RevCopyReg in
  .seq (ram[ idx ← #0; one ← #1 ]) (.loop (.lt idx len) reverseCopyBody)

/-- `reverseCopyCode` writes `s.reverse` at `[dstBase, dstBase + |s|)` within `9 * |s| + 4`
instructions, preserving memory outside `[dstBase, dstBase + |s|)` and registers `0..2`. -/
theorem reverseCopyCode_exec {w : ℕ} (s : List ℕ) (x : Data 8)
    (hlen : x.regs RevCopyReg.len = s.length)
    (hf_src : Fits w (x.regs RevCopyReg.srcBase + s.length))
    (hf_dst : Fits w (x.regs RevCopyReg.dstBase + s.length))
    (hf1 : Fits w 1)
    (hs : Block.HoldsList (x.regs RevCopyReg.srcBase) s x.mem)
    (hdisj : x.regs RevCopyReg.srcBase + s.length ≤ x.regs RevCopyReg.dstBase ∨
             x.regs RevCopyReg.dstBase + s.length ≤ x.regs RevCopyReg.srcBase) :
    ∃ y, ExecWithin w reverseCopyCode x y (9 * s.length + 4) ∧
      Block.HoldsList (x.regs RevCopyReg.dstBase) s.reverse y.mem ∧
      (∀ a, a < x.regs RevCopyReg.dstBase ∨ x.regs RevCopyReg.dstBase + s.length ≤ a →
        y.mem a = x.mem a) ∧
      ∀ r : Fin 8, r.val < 3 → y.regs r = x.regs r := by
  set sb := x.regs RevCopyReg.srcBase
  set db := x.regs RevCopyReg.dstBase
  have hf0 : Fits w 0 := hf1.of_le (by omega)
  let I (z : Data 8) : Prop :=
    z.regs RevCopyReg.srcBase = sb ∧
    z.regs RevCopyReg.dstBase = db ∧
    z.regs RevCopyReg.len = s.length ∧
    z.regs RevCopyReg.one = 1 ∧
    z.regs RevCopyReg.idx ≤ s.length ∧
    (∀ (j : ℕ) (hj : j < s.length), j < z.regs RevCopyReg.idx →
      z.mem (db + (s.length - 1 - j)) = s[j]'hj) ∧
    (∀ a, a < db ∨ db + s.length ≤ a → z.mem a = x.mem a)
  let Φ (z : Data 8) : ℕ := 9 * (s.length - z.regs RevCopyReg.idx)
  have hinit : ∃ x₀, ExecWithin (B := .standard) w
      (ram[ RevCopyReg.idx ← #0; RevCopyReg.one ← #1 ]) x x₀ 2 ∧
      I x₀ ∧ x₀.regs RevCopyReg.idx = 0 := by
    refine WP.exists_execWithin ?_
    wram_exec [hf0, hf1]
    exact ⟨⟨by wram_simp; rfl, by wram_simp; rfl, by wram_simp [hlen], by wram_simp,
      by wram_simp; omega, fun _ _ hj ↦ by wram_simp at hj, fun _ _ ↦ rfl⟩, by wram_simp⟩
  obtain ⟨x₀, hinit_exec, hIx₀, hx₀_i⟩ := hinit
  have hstep : ∀ z, I z → (Cond.lt RevCopyReg.idx RevCopyReg.len).Holds z →
      ∃ z' T, ExecWithin w reverseCopyBody z z' T ∧ I z' ∧ T + 2 + Φ z' ≤ Φ z := by
    rintro z ⟨hsb, hdb, hl, h1, hile, hdone, hframe⟩ hc
    have hilt : z.regs RevCopyReg.idx < s.length := by
      simpa only [Cond.holds_lt, hl] using hc
    have hread : z.mem (sb + z.regs RevCopyReg.idx) = s[z.regs RevCopyReg.idx]'hilt := by
      rw [hframe _ (by omega)]
      exact hs.get _ hilt
    have hf_s : Fits w (sb + z.regs RevCopyReg.idx) := hf_src.of_le (by omega)
    have hf_l1 : Fits w (s.length - 1) := hf_src.of_le (by omega)
    have hf_l2 : Fits w (s.length - 1 - z.regs RevCopyReg.idx) := hf_src.of_le (by omega)
    have hf_d : Fits w (db + (s.length - 1 - z.regs RevCopyReg.idx)) := hf_dst.of_le (by omega)
    have hf_i1 : Fits w (z.regs RevCopyReg.idx + 1) := hf_src.of_le (by omega)
    have hb : ∃ z', ExecWithin w reverseCopyBody z z' 7 ∧ I z' ∧
        z'.regs RevCopyReg.idx = z.regs RevCopyReg.idx + 1 := by
      refine WP.exists_execWithin ?_
      unfold reverseCopyBody
      wram_exec [hsb, hdb, hl, h1, hread, hf_s, hf_l1, hf_l2, hf_d, hf_i1]
      refine ⟨⟨by wram_simp [hsb], by wram_simp [hdb], by wram_simp [hl],
        by wram_simp [h1], by wram_simp; omega, fun j hj hlt ↦ ?_, fun a ha ↦ ?_⟩,
        by wram_simp⟩
      · wram_simp at hlt
        by_cases hjeq : j = z.regs RevCopyReg.idx
        · subst hjeq; wram_simp [hread]
        · wram_simp [Function.update_of_ne (by omega : db + (s.length - 1 - j) ≠
            db + (s.length - 1 - z.regs RevCopyReg.idx))]
          exact hdone j hj (by omega)
      · wram_simp [Function.update_of_ne (by omega : a ≠
          db + (s.length - 1 - z.regs RevCopyReg.idx))]
        exact hframe a ha
    obtain ⟨z', hbe, hIz', hz'i⟩ := hb
    exact ⟨z', 7, hbe, hIz', by dsimp only [Φ]; rw [hz'i]; omega⟩
  obtain ⟨y, hloop_exec, ⟨hsb, hdb, hl, _, hile, hdone, hframe⟩, hc⟩ :=
    execWithin_loop_potential I Φ hstep hIx₀
  have hieq : y.regs RevCopyReg.idx = s.length := by
    simp only [Cond.holds_lt, hl, not_lt] at hc
    omega
  have hΦ0 : Φ x₀ = 9 * s.length := by dsimp only [Φ]; rw [hx₀_i]; omega
  refine ⟨y, (hinit_exec.seq hloop_exec).mono (by omega), ?_, hframe, fun r hr ↦ ?_⟩
  · intro ⟨k, hk⟩
    have hk' : k < s.length := by simpa only [List.length_reverse] using hk
    have h1 := hdone (s.length - 1 - k) (by omega) (by omega)
    change y.mem (db + k) = s.reverse[k]'hk
    rw [List.getElem_reverse]
    have hidx : s.length - 1 - (s.length - 1 - k) = k := by omega
    simpa only [hidx] using h1
  · fin_cases r <;>
      (dsimp only at hr ⊢; first | omega | exact hsb | exact hdb | exact hl.trans hlen.symm)

/-! ## Relocatable Z-array construction (`zArrayCode`) -/

namespace ZArrReg

/-- Input string base address. -/
abbrev sBase : Fin 14 := 0
/-- Input string length (`> 0`). -/
abbrev sLen : Fin 14 := 1
/-- Output Z-array base address. -/
abbrev zBase : Fin 14 := 2
private abbrev zero : Fin 14 := 3
private abbrev one : Fin 14 := 4
private abbrev regi : Fin 14 := 5
private abbrev regl : Fin 14 := 6
private abbrev regr : Fin 14 := 7
private abbrev regk : Fin 14 := 8
private abbrev go : Fin 14 := 9
private abbrev t0 : Fin 14 := 10
private abbrev t1 : Fin 14 := 11
private abbrev t2 : Fin 14 := 12
private abbrev t3 : Fin 14 := 13

end ZArrReg

private def zExtBody : Code .standard 14 :=
  open ZArrReg in
  ram[
    t0 ← regi + regk;
    if t0 < sLen then [
      t1 ← sBase + regk;
      t1 ← *t1;
      t0 ← sBase + t0;
      t0 ← *t0;
      if t1 = t0 then [
        regk ← regk + one
      ] else [
        go ← #0
      ]
    ] else [
      go ← #0
    ]
  ]

private def zExtCode : Code .standard 14 :=
  open ZArrReg in
  .seq (ram[ go ← #1 ]) (.loop (.lt zero go) zExtBody)

private def zStepBody : Code .standard 14 :=
  open ZArrReg in
  .seq (ram[
      if regi < regr then [
        t0 ← regi - regl;
        t0 ← zBase + t0;
        t0 ← *t0;
        t1 ← regr - regi;
        if t0 < t1 then [
          regk ← t0
        ] else [
          regk ← t1
        ]
      ] else [
        regk ← #0
      ] ])
    (.seq zExtCode (ram[
      t0 ← zBase + regi;
      *t0 ← regk;
      t1 ← regi + regk;
      if regr < t1 then [
        regl ← regi;
        regr ← t1
      ] else [
        go ← #0
      ];
      regi ← regi + one ]))

/-- Relocatable Gusfield Z-algorithm: for any nonempty string `s` at `[sBase, sBase + |s|)` and
disjoint `[zBase, zBase + |s|)`, writes `zFunction s` at `zBase`. -/
def zArrayCode : Code .standard 14 :=
  open ZArrReg in
  .seq (ram[ zero ← #0; one ← #1; *zBase ← sLen; regi ← one; regl ← zero; regr ← zero ])
    (.loop (.lt regi sLen) zStepBody)

private theorem zExt_loop_spec {w : ℕ} (s : List ℕ) (sb : ℕ) :
    ∀ (rem : ℕ) (x : Data 14),
      s.length - (x.regs ZArrReg.regi + x.regs ZArrReg.regk) = rem →
      x.regs ZArrReg.zero = 0 →
      x.regs ZArrReg.one = 1 →
      x.regs ZArrReg.sBase = sb →
      x.regs ZArrReg.sLen = s.length →
      x.regs ZArrReg.go = 1 →
      0 < x.regs ZArrReg.regi →
      x.regs ZArrReg.regi + x.regs ZArrReg.regk ≤ s.length →
      Fits w (sb + s.length) →
      Block.HoldsList sb s x.mem →
      ∃ y T, ExecWithin w (.loop (.lt ZArrReg.zero ZArrReg.go) zExtBody) x y T ∧
        y.regs ZArrReg.regk = x.regs ZArrReg.regk +
          List.lcpLen (s.drop (x.regs ZArrReg.regk))
            (s.drop (x.regs ZArrReg.regi + x.regs ZArrReg.regk)) ∧
        T ≤ 10 * List.lcpLen (s.drop (x.regs ZArrReg.regk))
            (s.drop (x.regs ZArrReg.regi + x.regs ZArrReg.regk)) + 13 ∧
        y.mem = x.mem ∧
        ∀ r : Fin 14, r ≠ ZArrReg.regk → r ≠ ZArrReg.go → r ≠ ZArrReg.t0 → r ≠ ZArrReg.t1 →
          y.regs r = x.regs r := by
  intro rem
  induction rem using Nat.strongRecOn with
  | ind rem ih =>
    intro x hrem hz ho hsb hsl hgo hipos hikle hfsb hs
    have hc_go : (Cond.lt ZArrReg.zero ZArrReg.go).Holds x := by
      simp only [Cond.holds_lt, hz, hgo]; exact Nat.zero_lt_one
    have hf0 : Fits w 0 := hfsb.of_le (by omega)
    have hf_ik : Fits w (x.regs ZArrReg.regi + x.regs ZArrReg.regk) := hfsb.of_le (by omega)
    by_cases hik : x.regs ZArrReg.regi + x.regs ZArrReg.regk < s.length
    · have hklt : x.regs ZArrReg.regk < s.length := by omega
      have hread_k : x.mem (sb + x.regs ZArrReg.regk) = s[x.regs ZArrReg.regk]'hklt :=
        hs.get _ hklt
      have hread_ik : x.mem (sb + (x.regs ZArrReg.regi + x.regs ZArrReg.regk)) =
          s[x.regs ZArrReg.regi + x.regs ZArrReg.regk]'hik := hs.get _ hik
      have hf_sk : Fits w (sb + x.regs ZArrReg.regk) := hfsb.of_le (by omega)
      have hf_sik : Fits w (sb + (x.regs ZArrReg.regi + x.regs ZArrReg.regk)) :=
        hfsb.of_le (by omega)
      by_cases heq : s[x.regs ZArrReg.regk]'hklt =
          s[x.regs ZArrReg.regi + x.regs ZArrReg.regk]'hik
      · have hf_k1 : Fits w (x.regs ZArrReg.regk + 1) := hfsb.of_le (by omega)
        have hbody : ∃ x₁, ExecWithin w zExtBody x x₁ 8 ∧
            x₁.regs ZArrReg.regk = x.regs ZArrReg.regk + 1 ∧ x₁.regs ZArrReg.go = 1 ∧
            x₁.mem = x.mem ∧
            ∀ r : Fin 14, r ≠ ZArrReg.regk → r ≠ ZArrReg.go → r ≠ ZArrReg.t0 → r ≠ ZArrReg.t1 →
              x₁.regs r = x.regs r := by
          refine WP.exists_execWithin ?_
          unfold zExtBody
          wram_exec [ho, hsb, hsl, hik, hread_k, hread_ik, heq, hf_ik, hf_sk, hf_sik, hf_k1]
          refine ⟨by wram_simp, by wram_simp [hgo], rfl, fun r h1 _ h3 h4 ↦ ?_⟩
          simp only [Data.set_regs, Function.update_of_ne h1, Function.update_of_ne h3,
            Function.update_of_ne h4]
        obtain ⟨x₁, hb, hx₁k, hx₁go, hx₁mem, hx₁fr⟩ := hbody
        have hx₁i : x₁.regs ZArrReg.regi = x.regs ZArrReg.regi :=
          hx₁fr _ (by decide) (by decide) (by decide) (by decide)
        obtain ⟨y, T', hrest, hyk, hT', hymem, hyfr⟩ :=
          ih (s.length - (x₁.regs ZArrReg.regi + x₁.regs ZArrReg.regk)) (by omega) x₁ rfl
            ((hx₁fr _ (by decide) (by decide) (by decide) (by decide)).trans hz)
            ((hx₁fr _ (by decide) (by decide) (by decide) (by decide)).trans ho)
            ((hx₁fr _ (by decide) (by decide) (by decide) (by decide)).trans hsb)
            ((hx₁fr _ (by decide) (by decide) (by decide) (by decide)).trans hsl)
            hx₁go (by omega) (by omega) hfsb (hx₁mem ▸ hs)
        have hlcp : List.lcpLen (s.drop (x.regs ZArrReg.regk))
              (s.drop (x.regs ZArrReg.regi + x.regs ZArrReg.regk)) =
            List.lcpLen (s.drop (x.regs ZArrReg.regk + 1))
              (s.drop (x.regs ZArrReg.regi + (x.regs ZArrReg.regk + 1))) + 1 := by
          rw [List.drop_eq_getElem_cons hklt, List.drop_eq_getElem_cons hik, heq,
            List.lcpLen_cons_cons_self, Nat.add_assoc]
        rw [hx₁i, hx₁k] at hyk hT'
        refine ⟨y, 8 + T' + 2, ExecWithin.loop_iter hc_go hb hrest, by omega, by omega,
          hymem.trans hx₁mem, fun r h1 h2 h3 h4 ↦ (hyfr r h1 h2 h3 h4).trans (hx₁fr r h1 h2 h3 h4)⟩
      · have hbody : ∃ x₁, ExecWithin w zExtBody x x₁ 9 ∧
            x₁.regs ZArrReg.regk = x.regs ZArrReg.regk ∧ x₁.regs ZArrReg.go = 0 ∧
            x₁.mem = x.mem ∧
            ∀ r : Fin 14, r ≠ ZArrReg.regk → r ≠ ZArrReg.go → r ≠ ZArrReg.t0 → r ≠ ZArrReg.t1 →
              x₁.regs r = x.regs r := by
          refine WP.exists_execWithin ?_
          unfold zExtBody
          wram_exec [hsb, hsl, hik, hread_k, hread_ik, heq, hf_ik, hf_sk, hf_sik, hf0]
          refine ⟨by wram_simp, by wram_simp, rfl, fun r _ h2 h3 h4 ↦ ?_⟩
          simp only [Data.set_regs, Function.update_of_ne h2, Function.update_of_ne h3,
            Function.update_of_ne h4]
        obtain ⟨x₁, hb, hx₁k, hx₁go, hx₁mem, hx₁fr⟩ := hbody
        have hstop : ¬ (Cond.lt ZArrReg.zero ZArrReg.go).Holds x₁ := by
          simp only [Cond.holds_lt,
            (hx₁fr _ (by decide) (by decide) (by decide) (by decide)).trans hz, hx₁go]
          omega
        have hlcp0 : List.lcpLen (s.drop (x.regs ZArrReg.regk))
            (s.drop (x.regs ZArrReg.regi + x.regs ZArrReg.regk)) = 0 := by
          rw [List.drop_eq_getElem_cons hklt, List.drop_eq_getElem_cons hik, List.lcpLen_cons_cons]
          simp only [heq, ↓reduceIte]
        refine ⟨x₁, 13, ExecWithin.loop_once hc_go hb hstop, by omega, by omega, hx₁mem, hx₁fr⟩
    · have hik_eq : x.regs ZArrReg.regi + x.regs ZArrReg.regk = s.length := by omega
      have hbody : ∃ x₁, ExecWithin w zExtBody x x₁ 4 ∧
          x₁.regs ZArrReg.regk = x.regs ZArrReg.regk ∧ x₁.regs ZArrReg.go = 0 ∧
          x₁.mem = x.mem ∧
          ∀ r : Fin 14, r ≠ ZArrReg.regk → r ≠ ZArrReg.go → r ≠ ZArrReg.t0 → r ≠ ZArrReg.t1 →
            x₁.regs r = x.regs r := by
        refine WP.exists_execWithin ?_
        unfold zExtBody
        wram_exec [hsl, hik, hf_ik, hf0]
        refine ⟨by wram_simp, by wram_simp, rfl, fun r _ h2 h3 _ ↦ ?_⟩
        simp only [Data.set_regs, Function.update_of_ne h2, Function.update_of_ne h3]
      obtain ⟨x₁, hb, hx₁k, hx₁go, hx₁mem, hx₁fr⟩ := hbody
      have hstop : ¬ (Cond.lt ZArrReg.zero ZArrReg.go).Holds x₁ := by
        simp only [Cond.holds_lt,
          (hx₁fr _ (by decide) (by decide) (by decide) (by decide)).trans hz, hx₁go]
        omega
      have hlcp0 : List.lcpLen (s.drop (x.regs ZArrReg.regk))
          (s.drop (x.regs ZArrReg.regi + x.regs ZArrReg.regk)) = 0 := by
        rw [hik_eq, List.drop_length, List.lcpLen_nil_right]
      refine ⟨x₁, 8, ExecWithin.loop_once hc_go hb hstop, by omega, by omega, hx₁mem, hx₁fr⟩

/-- Relocatable Z-array construction on the Word RAM: writes `zFunction s` at `[zBase, zBase+|s|)`
within `45 * |s| + 10` instructions, preserving outside memory and registers `0..2`. -/
theorem zArrayCode_exec {w : ℕ} (s : List ℕ) (hs_pos : 0 < s.length) (x : Data 14)
    (hlen : x.regs ZArrReg.sLen = s.length)
    (hf_s : Fits w (x.regs ZArrReg.sBase + s.length))
    (hf_z : Fits w (x.regs ZArrReg.zBase + s.length))
    (hs : Block.HoldsList (x.regs ZArrReg.sBase) s x.mem)
    (hdisj : x.regs ZArrReg.sBase + s.length ≤ x.regs ZArrReg.zBase ∨
             x.regs ZArrReg.zBase + s.length ≤ x.regs ZArrReg.sBase) :
    ∃ y, ExecWithin w zArrayCode x y (45 * s.length + 10) ∧
      Block.HoldsList (x.regs ZArrReg.zBase) (zFunction s) y.mem ∧
      (∀ a, a < x.regs ZArrReg.zBase ∨ x.regs ZArrReg.zBase + s.length ≤ a →
        y.mem a = x.mem a) ∧
      ∀ r : Fin 14, r.val < 3 → y.regs r = x.regs r := by
  set sb := x.regs ZArrReg.sBase
  set zb := x.regs ZArrReg.zBase
  have hf0 : Fits w 0 := hf_s.of_le (by omega)
  have hf1 : Fits w 1 := hf_s.of_le (by omega)
  let I (z : Data 14) : Prop :=
    z.regs ZArrReg.zero = 0 ∧
    z.regs ZArrReg.one = 1 ∧
    z.regs ZArrReg.sBase = sb ∧
    z.regs ZArrReg.sLen = s.length ∧
    z.regs ZArrReg.zBase = zb ∧
    1 ≤ z.regs ZArrReg.regi ∧
    z.regs ZArrReg.regi ≤ s.length ∧
    z.regs ZArrReg.regl ≤ z.regs ZArrReg.regi ∧
    z.regs ZArrReg.regr ≤ s.length ∧
    (z.regs ZArrReg.regl = 0 → z.regs ZArrReg.regr = 0) ∧
    (0 < z.regs ZArrReg.regl →
      z.regs ZArrReg.regr ≤ z.regs ZArrReg.regl +
        List.lcpLen s (s.drop (z.regs ZArrReg.regl))) ∧
    (∀ j < z.regs ZArrReg.regi, z.mem (zb + j) = List.lcpLen s (s.drop j)) ∧
    (∀ a, a < zb ∨ zb + s.length ≤ a → z.mem a = x.mem a)
  let Φ (z : Data 14) : ℕ :=
    35 * (s.length - z.regs ZArrReg.regi) + 10 * (s.length - z.regs ZArrReg.regr)
  have hinit : ∃ x₀, ExecWithin (B := .standard) w (ram[
      ZArrReg.zero ← #0; ZArrReg.one ← #1; *ZArrReg.zBase ← ZArrReg.sLen;
      ZArrReg.regi ← ZArrReg.one; ZArrReg.regl ← ZArrReg.zero; ZArrReg.regr ← ZArrReg.zero ])
      x x₀ 6 ∧ I x₀ ∧ x₀.regs ZArrReg.regi = 1 ∧ x₀.regs ZArrReg.regr = 0 := by
    refine WP.exists_execWithin ?_
    wram_exec [hf0, hf1]
    refine ⟨⟨by wram_simp, by wram_simp, by wram_simp; rfl, by wram_simp [hlen],
      by wram_simp; rfl, by wram_simp, by wram_simp; omega, by wram_simp, by wram_simp; omega,
      fun _ ↦ by wram_simp, fun h ↦ by wram_simp at h, fun j hj ↦ ?_, fun a ha ↦ ?_⟩,
      by wram_simp, by wram_simp⟩
    · wram_simp at hj
      have hj0 : j = 0 := by omega
      subst hj0
      wram_simp [hlen, List.lcpLen_self, List.drop_zero]
    · wram_simp [Function.update_of_ne (by omega : a ≠ zb)]
  obtain ⟨x₀, hinit_exec, hIx₀, hx₀_i, hx₀_r⟩ := hinit
  have hstep : ∀ z, I z → (Cond.lt ZArrReg.regi ZArrReg.sLen).Holds z →
      ∃ z' T, ExecWithin w zStepBody z z' T ∧ I z' ∧ T + 2 + Φ z' ≤ Φ z := by
    rintro z ⟨hz0, hz1, hsb, hsl, hzb, hge1, hle, hli, hrle, hl0, hlpos, hzdone, hframe⟩ hc
    set i := z.regs ZArrReg.regi
    set l := z.regs ZArrReg.regl
    set r := z.regs ZArrReg.regr
    have hilt : i < s.length := by simpa only [Cond.holds_lt, hsl] using hc
    set k0 := if i < r then min (List.lcpLen s (s.drop (i - l))) (r - i) else 0
    have hk0_le_lcp : k0 ≤ List.lcpLen s (s.drop i) := by
      dsimp only [k0]
      split_ifs with hir
      · have hl_pos : 0 < l := by
          by_contra h0
          have := hl0 (by omega)
          omega
        have hbox := min_lcpLen_zBox s hli (le_of_lt hir) (hlpos hl_pos)
        rw [hbox]
        exact min_le_left _ _
      · exact Nat.zero_le _
    have hk0_add_le : i + k0 ≤ s.length := by
      have := List.lcpLen_le_length_right s (s.drop i)
      simp only [List.length_drop] at this
      omega
    have hpre : ∃ z₁, ExecWithin (B := .standard) w (ram[
        if ZArrReg.regi < ZArrReg.regr then [
          ZArrReg.t0 ← ZArrReg.regi - ZArrReg.regl;
          ZArrReg.t0 ← ZArrReg.zBase + ZArrReg.t0;
          ZArrReg.t0 ← *ZArrReg.t0;
          ZArrReg.t1 ← ZArrReg.regr - ZArrReg.regi;
          if ZArrReg.t0 < ZArrReg.t1 then [ ZArrReg.regk ← ZArrReg.t0 ]
          else [ ZArrReg.regk ← ZArrReg.t1 ]
        ] else [ ZArrReg.regk ← #0 ] ]) z z₁ 10 ∧
        z₁.regs ZArrReg.regk = k0 ∧ z₁.mem = z.mem ∧
        ∀ reg : Fin 14, reg ≠ ZArrReg.regk → reg ≠ ZArrReg.t0 → reg ≠ ZArrReg.t1 →
          z₁.regs reg = z.regs reg := by
      by_cases hir : i < r
      · have hl_pos : 0 < l := by
          by_contra h0
          have := hl0 (by omega)
          omega
        have hread_z : z.mem (zb + (i - l)) = List.lcpLen s (s.drop (i - l)) :=
          hzdone (i - l) (by omega)
        have hzi : z.regs ZArrReg.regi = i := rfl
        have hzl : z.regs ZArrReg.regl = l := rfl
        have hzr : z.regs ZArrReg.regr = r := rfl
        have hf_il : Fits w (i - l) := hf_s.of_le (by omega)
        have hf_zbil : Fits w (zb + (i - l)) := hf_z.of_le (by omega)
        have hf_ri : Fits w (r - i) := hf_s.of_le (by omega)
        refine WP.exists_execWithin ?_
        wram_exec [hzb, hzi, hzl, hzr, hir, hread_z, hf_il, hf_zbil, hf_ri]
        · refine ⟨by wram_simp [k0, hir]; omega, rfl, fun reg h1 h2 h3 ↦ ?_⟩
          simp only [Data.set_regs, Function.update_of_ne h1, Function.update_of_ne h2,
            Function.update_of_ne h3]
        · refine ⟨by wram_simp [k0, hir]; omega, rfl, fun reg h1 h2 h3 ↦ ?_⟩
          simp only [Data.set_regs, Function.update_of_ne h1, Function.update_of_ne h2,
            Function.update_of_ne h3]
      · refine WP.exists_execWithin ?_
        wram_exec [hir, hf0]
        refine ⟨by wram_simp [k0, hir], rfl, fun reg h1 _ _ ↦ ?_⟩
        simp only [Data.set_regs, Function.update_of_ne h1]
    obtain ⟨z₁, hpre_exec, hz₁_k, hz₁_mem, hz₁_fr⟩ := hpre
    have hz₁_i : z₁.regs ZArrReg.regi = i := hz₁_fr ZArrReg.regi (by decide) (by decide) (by decide)
    have hz₁_z0 : z₁.regs ZArrReg.zero = 0 :=
      (hz₁_fr ZArrReg.zero (by decide) (by decide) (by decide)).trans hz0
    have hz₁_z1 : z₁.regs ZArrReg.one = 1 :=
      (hz₁_fr ZArrReg.one (by decide) (by decide) (by decide)).trans hz1
    have hz₁_sb : z₁.regs ZArrReg.sBase = sb :=
      (hz₁_fr ZArrReg.sBase (by decide) (by decide) (by decide)).trans hsb
    have hz₁_sl : z₁.regs ZArrReg.sLen = s.length :=
      (hz₁_fr ZArrReg.sLen (by decide) (by decide) (by decide)).trans hsl
    have hgo_step : ExecWithin (B := .standard) w (ram[ ZArrReg.go ← #1 ]) z₁ (z₁.set ZArrReg.go 1)
        1 := (Exec.const hf1).within
    have hs_z₁ : Block.HoldsList sb s z₁.mem := by
      rw [hz₁_mem]
      exact hs.frame fun a ha1 ha2 ↦ hframe a (by omega)
    have hloop := zExt_loop_spec s sb (s.length - (i + k0)) (z₁.set ZArrReg.go 1)
      (by simp +decide [hz₁_k, hz₁_i])
      (by simp +decide [hz₁_z0])
      (by simp +decide [hz₁_z1])
      (by simp +decide [hz₁_sb])
      (by simp +decide [hz₁_sl])
      (by simp +decide)
      (by simp +decide [hz₁_i]; omega)
      (by simp +decide [hz₁_k, hz₁_i]; omega)
      hf_s (by simpa only [Data.set_mem] using hs_z₁)
    obtain ⟨z₂, Text, hext_loop, hz₂_k, hText, hz₂_mem, hz₂_fr⟩ := hloop
    have hi1 : (z₁.set ZArrReg.go 1).regs ZArrReg.regi = i := by simp +decide [hz₁_i]
    have hk1 : (z₁.set ZArrReg.go 1).regs ZArrReg.regk = k0 := by simp +decide [hz₁_k]
    have hz₂_k_eq : z₂.regs ZArrReg.regk = List.lcpLen s (s.drop i) := by
      rw [hi1, hk1] at hz₂_k
      have heq := List.lcpLen_eq_add_lcpLen_drop hk0_le_lcp
      rw [List.drop_drop, Nat.add_comm] at heq
      omega
    set delta := List.lcpLen (s.drop k0) (s.drop (i + k0))
    have hText_le : Text ≤ 10 * delta + 13 := by
      simpa only [hi1, hk1, delta] using hText
    have hdelta_eq : z₂.regs ZArrReg.regk = k0 + delta := by
      simpa only [hi1, hk1, delta] using hz₂_k
    have hdelta_adv : delta ≤ max r (i + z₂.regs ZArrReg.regk) - r := by
      by_cases hd0 : delta = 0
      · omega
      · have hge_r : r ≤ i + k0 := by
          by_contra hlt_r
          have hir : i < r := by omega
          have hl_pos : 0 < l := by
            by_contra h0; have := hl0 (by omega); omega
          have hbox := min_lcpLen_zBox s hli (le_of_lt hir) (hlpos hl_pos)
          have hk0_eq : k0 = min (List.lcpLen s (s.drop i)) (r - i) := by
            simpa only [k0, hir, ↓reduceIte] using hbox
          omega
        omega
    have hz₂_fr' : ∀ reg : Fin 14, reg ≠ ZArrReg.regk → reg ≠ ZArrReg.go → reg ≠ ZArrReg.t0 →
        reg ≠ ZArrReg.t1 → z₂.regs reg = z.regs reg := fun reg h1 h2 h3 h4 ↦
      (hz₂_fr reg h1 h2 h3 h4).trans (by
        simp only [Data.set_regs, Function.update_of_ne h2]
        exact hz₁_fr reg h1 h3 h4)
    have hf_zbi : Fits w (zb + i) := hf_z.of_le (by omega)
    have hf_ik2 : Fits w (i + z₂.regs ZArrReg.regk) := hf_s.of_le (by
      rw [hz₂_k_eq]
      have := List.lcpLen_le_length_right s (s.drop i)
      simp only [List.length_drop] at this
      omega)
    have hf_i1 : Fits w (i + 1) := hf_s.of_le (by omega)
    have hz₂_z0 : z₂.regs ZArrReg.zero = 0 :=
      (hz₂_fr' ZArrReg.zero (by decide) (by decide) (by decide) (by decide)).trans hz0
    have hz₂_o : z₂.regs ZArrReg.one = 1 :=
      (hz₂_fr' ZArrReg.one (by decide) (by decide) (by decide) (by decide)).trans hz1
    have hz₂_sb : z₂.regs ZArrReg.sBase = sb :=
      (hz₂_fr' ZArrReg.sBase (by decide) (by decide) (by decide) (by decide)).trans hsb
    have hz₂_sl : z₂.regs ZArrReg.sLen = s.length :=
      (hz₂_fr' ZArrReg.sLen (by decide) (by decide) (by decide) (by decide)).trans hsl
    have hz₂_zb : z₂.regs ZArrReg.zBase = zb :=
      (hz₂_fr' ZArrReg.zBase (by decide) (by decide) (by decide) (by decide)).trans hzb
    have hz₂_i : z₂.regs ZArrReg.regi = i :=
      hz₂_fr' ZArrReg.regi (by decide) (by decide) (by decide) (by decide)
    have hz₂_l : z₂.regs ZArrReg.regl = l :=
      hz₂_fr' ZArrReg.regl (by decide) (by decide) (by decide) (by decide)
    have hz₂_r : z₂.regs ZArrReg.regr = r :=
      hz₂_fr' ZArrReg.regr (by decide) (by decide) (by decide) (by decide)
    have hpost : ∃ z₃, ExecWithin (B := .standard) w (ram[
        ZArrReg.t0 ← ZArrReg.zBase + ZArrReg.regi;
        *ZArrReg.t0 ← ZArrReg.regk;
        ZArrReg.t1 ← ZArrReg.regi + ZArrReg.regk;
        if ZArrReg.regr < ZArrReg.t1 then [
          ZArrReg.regl ← ZArrReg.regi;
          ZArrReg.regr ← ZArrReg.t1
        ] else [ ZArrReg.go ← #0 ];
        ZArrReg.regi ← ZArrReg.regi + ZArrReg.one ]) z₂ z₃ 8 ∧
        I z₃ ∧ z₃.regs ZArrReg.regi = i + 1 ∧
        z₃.regs ZArrReg.regr = max r (i + z₂.regs ZArrReg.regk) := by
      refine WP.exists_execWithin ?_
      wram_exec [hz₂_zb, hz₂_i, hz₂_r, hz₂_o, hf_zbi, hf_ik2, hf_i1, hf0]
      · refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
          by wram_simp, by wram_simp; omega⟩
        · wram_simp [hz₂_z0]
        · wram_simp [hz₂_o]
        · wram_simp [hz₂_sb]
        · wram_simp [hz₂_sl]
        · wram_simp [hz₂_zb]
        · wram_simp
        · wram_simp; omega
        · wram_simp; omega
        · wram_simp; rw [hz₂_k_eq]
          have := List.lcpLen_le_length_right s (s.drop i)
          simp only [List.length_drop] at this; omega
        · intro h0; wram_simp at h0; omega
        · intro _; wram_simp [hz₂_k_eq]; exact le_rfl
        · intro j hj
          wram_simp at hj
          by_cases hjeq : j = i
          · subst hjeq; wram_simp [hz₂_k_eq]
          · wram_simp [Function.update_of_ne (by omega : zb + j ≠ zb + i), hz₂_mem, hz₁_mem]
            exact hzdone j (by omega)
        · intro a ha
          wram_simp [Function.update_of_ne (by omega : a ≠ zb + i), hz₂_mem, hz₁_mem]
          exact hframe a ha
      · refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
          by wram_simp, by wram_simp; omega⟩
        · wram_simp [hz₂_z0]
        · wram_simp [hz₂_o]
        · wram_simp [hz₂_sb]
        · wram_simp [hz₂_sl]
        · wram_simp [hz₂_zb]
        · wram_simp
        · wram_simp; omega
        · wram_simp [hz₂_l]; omega
        · wram_simp [hz₂_r]; omega
        · intro h0
          wram_simp [hz₂_l] at h0
          wram_simp [hz₂_r, hl0 h0]
        · intro hp
          wram_simp [hz₂_l] at hp
          wram_simp [hz₂_r, hz₂_l, hlpos hp]
        · intro j hj
          wram_simp at hj
          by_cases hjeq : j = i
          · subst hjeq; wram_simp [hz₂_k_eq]
          · wram_simp [Function.update_of_ne (by omega : zb + j ≠ zb + i), hz₂_mem, hz₁_mem]
            exact hzdone j (by omega)
        · intro a ha
          wram_simp [Function.update_of_ne (by omega : a ≠ zb + i), hz₂_mem, hz₁_mem]
          exact hframe a ha
    obtain ⟨z₃, hpost_exec, hIz₃, hz₃_i, hz₃_r⟩ := hpost
    have hstep_exec : ExecWithin w zStepBody z z₃ (10 + ((1 + Text) + 8)) :=
      hpre_exec.seq ((hgo_step.seq hext_loop).seq hpost_exec)
    refine ⟨z₃, 10 + ((1 + Text) + 8), hstep_exec, hIz₃, ?_⟩
    dsimp only [Φ]
    rw [hz₃_i, hz₃_r]
    have hrmax_le : max r (i + z₂.regs ZArrReg.regk) ≤ s.length := by
      have := hIz₃.2.2.2.2.2.2.2.2.1
      rw [hz₃_r] at this
      exact this
    omega
  obtain ⟨y, hloop_exec, hIy, hstop⟩ := execWithin_loop_potential I Φ hstep hIx₀
  obtain ⟨_, _, hsb, hsl, hzb, _, _, _, _, _, _, hzdone, hframe⟩ := hIy
  have hi_eq : y.regs ZArrReg.regi = s.length := by
    simp only [Cond.holds_lt, hsl, not_lt] at hstop
    omega
  have hΦ0 : Φ x₀ = 35 * (s.length - 1) + 10 * s.length := by
    dsimp only [Φ]; rw [hx₀_i, hx₀_r]; omega
  refine ⟨y, (hinit_exec.seq hloop_exec).mono (by omega), ?_, hframe, fun reg hr ↦ ?_⟩
  · intro ⟨j, hj⟩
    have hj_len : j < s.length := by simpa only [length_zFunction] using hj
    change y.mem (zb + j) = (zFunction s)[j]'hj
    rw [hzdone j (by omega), getElem_zFunction s j hj]
  · fin_cases reg <;>
      (dsimp only at hr ⊢; first | omega | exact hsb | exact hsl.trans hlen.symm | exact hzb)

end Papers.arxiv_2411_03784
