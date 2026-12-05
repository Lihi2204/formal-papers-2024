module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zsuzsanna Lipták, Francesco Masillo,
   Gonzalo Navarro, "BAT-LZ Out of Hell", arXiv:2403.09893, https://arxiv.org/abs/2403.09893.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_09893.WordRAM.GeomLinearBuild

import CslibFrontier.Tactic.Realize

/-!
# Word-RAM `O(n)`-Space, `O(log³ n)`-Time Point Update (`arXiv:2403.09893`, §5)

This module implements `update1Prog` (`O(log³ n)` arbitrary point update `D[j] := newVal`) on the
`O(n)`-word `Geom1Work` structure constructed in `WordRAM.GeomLinearBuild` (Section 5,
`main.tex:482–551`) of Zsuzsanna Lipták, Francesco Masillo, and Gonzalo Navarro, *"BAT-LZ Out of
Hell"* (`arXiv:2403.09893`).

## Main definitions

* `update1Prog`, `Update1Safe`: `O(log³ n)` arbitrary update preserving `Geom1Valid`.

## Main results

* `update1Prog_realizes`, `update1Prog_spec`: correctness and `O(log³ n)` cost of `update1Prog`.
-/

public section

namespace Papers.arxiv_2403_09893

open Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.DataStructure
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

/-! ## `O(log³ n)` Arbitrary Point Update (`update1Prog`) -/

private theorem iterationWork_const_g1 {δ σ : Type} (body : δ × σ → Memory.Prog σ)
    (c : ℕ) (d : δ) (m : ℕ) (a : σ) (t : Memory.State) :
    iterationWork body (fun _ _ => c) d m a t = m * (c + 1) := by
  induction m generalizing a t with
  | zero => simp [iterationWork]
  | succ m ih => simp only [iterationWork, ih]; rw [Nat.succ_mul]; omega

private def leftChildVal1 (x : (Geom1Work × ℕ) × ℕ) : Memory.Prog ℕ :=
  subtreeVal1Prog (x.1, x.2 + x.2)

private abbrev LeftChildVal1Safe (w : ℕ) (x : (Geom1Work × ℕ) × ℕ) (s : Memory.State) : Prop :=
  Fits w (x.2 + x.2) ∧ SubtreeVal1Safe w (x.1, x.2 + x.2) s

private theorem leftChildVal1_realizes :
    Realizes .exact leftChildVal1
      (appendWords (appendWords encGeom1Work wordWords) wordWords) wordWords
      LeftChildVal1Safe (fun x _ => x.1.1.wm.L) := by
  unfold leftChildVal1
  realize [subtreeVal1Prog_realizes]
  all_goals first | exact h.1 | exact h.2

private def rightChildVal1 (x : (Geom1Work × ℕ) × ℕ) : Memory.Prog ℕ :=
  subtreeVal1Prog (x.1, x.2 + x.2 + 1)

private abbrev RightChildVal1Safe (w : ℕ) (x : (Geom1Work × ℕ) × ℕ) (s : Memory.State) : Prop :=
  Fits w 1 ∧ Fits w (x.2 + x.2 + 1) ∧ SubtreeVal1Safe w (x.1, x.2 + x.2 + 1) s

private theorem rightChildVal1_realizes :
    Realizes .exact rightChildVal1
      (appendWords (appendWords encGeom1Work wordWords) wordWords) wordWords
      RightChildVal1Safe (fun x _ => x.1.1.wm.L) := by
  unfold rightChildVal1
  realize [subtreeVal1Prog_realizes]
  all_goals
    rcases h with ⟨_h1, hc1, hS1⟩
    first | exact hc1 | exact hS1

private def cmpLt1Prog (x : ℕ × ℕ) : Memory.Prog ℕ :=
  if x.1 < x.2 then pure 1 else pure 0

private theorem cmpLt1Prog_realizes :
    Realizes .exact cmpLt1Prog (appendWords wordWords wordWords) wordWords
      (fun w _ _ => Fits w 0 ∧ Fits w 1) (fun _ _ => 0) := by
  unfold cmpLt1Prog
  realize
  exact h.2

private def retWord1Prog (n : ℕ) : Memory.Prog ℕ := pure n

private theorem retWord1Prog_realizes :
    Realizes .exact retWord1Prog wordWords wordWords (fun _ _ _ => True) (fun _ _ => 0) := by
  unfold retWord1Prog
  realize

private def cmpChildren1Prog (x : (Geom1Work × ℕ) × ℕ) : Memory.Prog ℕ := do
  let m0 ← leftChildVal1 x
  let m1 ← rightChildVal1 x
  cmpLt1Prog (m0, m1)

private abbrev CmpChildren1Safe (w : ℕ) (x : (Geom1Work × ℕ) × ℕ) (s : Memory.State) : Prop :=
  let c0 := x.2 + x.2
  Fits w 0 ∧ Fits w 1 ∧ Fits w (c0 + 1) ∧
  SubtreeVal1Safe w (x.1, c0) s ∧
  SubtreeVal1Safe w (x.1, c0 + 1) s

private theorem cmpChildren1Prog_realizes :
    Realizes .exact cmpChildren1Prog
      (appendWords (appendWords encGeom1Work wordWords) wordWords) wordWords
      CmpChildren1Safe (fun x _ => x.1.1.wm.L + x.1.1.wm.L + 2) := by
  let encE := appendWords (appendWords encGeom1Work wordWords) wordWords
  let encE1 := appendWords encE wordWords
  let encE2 := appendWords encE1 wordWords
  have hR : Realizes .exact (fun e : ((Geom1Work × ℕ) × ℕ) × ℕ => rightChildVal1 e.1)
      encE1 wordWords (fun w e s => RightChildVal1Safe w e.1 s) (fun e _ => e.1.1.1.wm.L) :=
    rightChildVal1_realizes.reindex Prod.fst encE1 (Fin.castAdd 1) fun e i =>
      (appendWords_castAdd encE wordWords e i).symm
  have hC : Realizes .exact (fun e : (((Geom1Work × ℕ) × ℕ) × ℕ) × ℕ => cmpLt1Prog (e.1.2, e.2))
      encE2 wordWords (fun w _ _ => Fits w 0 ∧ Fits w 1) (fun _ _ => 0) := by
    let ix : Fin (1 + 1) → Fin (((15 + 1) + 1 + 1) + 1) :=
      Fin.addCases (fun j => Fin.castAdd 1 (Fin.natAdd ((15 + 1) + 1) j))
        (fun k => Fin.natAdd (((15 + 1) + 1) + 1) k)
    refine cmpLt1Prog_realizes.reindex (fun e => (e.1.2, e.2)) encE2 ix fun e i => ?_
    refine Fin.addCases (fun j => ?_) (fun k => ?_) i
    · dsimp only [ix]; rw [Fin.addCases_left, appendWords_castAdd, appendWords_castAdd,
        appendWords_natAdd]
    · dsimp only [ix]; rw [Fin.addCases_right, appendWords_natAdd, appendWords_natAdd]
  have hB : Realizes .exact cmpChildren1Prog encE wordWords _ _ :=
    leftChildVal1_realizes.bind (hR.bind hC)
  refine hB.consequence_work (fun w d s _ _ _ h => ?_) (fun _ d _ _ _ _ _ => by dsimp only; omega)
  rcases h with ⟨h0, h1, hc1, hS0, hS1⟩
  have hstL : (Memory.spec 0).clientState s (leftChildVal1 d) = s := clientState_subtreeVal1Prog _ _
  refine ⟨⟨hc1.of_le (by omega), hS0⟩, ?_⟩
  rw [hstL]
  exact ⟨⟨h1, hc1, hS1⟩, ⟨h0, h1⟩⟩

private theorem clientState_cmpChildren1Prog (x : (Geom1Work × ℕ) × ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (cmpChildren1Prog x) = s := by
  unfold cmpChildren1Prog leftChildVal1 rightChildVal1 cmpLt1Prog; dsimp only
  rw [clientState_bind, clientState_subtreeVal1Prog, clientState_bind,
    clientState_subtreeVal1Prog]
  split_ifs <;> rfl

private def writeBitAt1 (x : ((Geom1Work × ℕ) × ℕ) × ℕ) : Memory.Prog ℕ :=
  writeHeapBitProg (x.1.1, (x.1.2, x.2))

private abbrev WriteBitAt1Safe (w : ℕ) (x : ((Geom1Work × ℕ) × ℕ) × ℕ) (s : Memory.State) : Prop :=
  WriteHeapBitSafe w (x.1.1, (x.1.2, x.2)) s

private theorem writeBitAt1_realizes :
    Realizes .exact writeBitAt1
      (appendWords (appendWords (appendWords encGeom1Work wordWords) wordWords) wordWords)
      wordWords WriteBitAt1Safe (fun _ _ => 0) := by
  let encE := appendWords (appendWords encGeom1Work wordWords) wordWords
  let encE1 := appendWords encE wordWords
  let ix : Fin ((15 + 1) + (1 + 1)) → Fin (((15 + 1) + 1) + 1) :=
    Fin.addCases (fun i => Fin.castAdd 1 (Fin.castAdd 1 i))
      (Fin.addCases (fun j => Fin.castAdd 1 (Fin.natAdd (15 + 1) j))
        (fun k => Fin.natAdd ((15 + 1) + 1) k))
  refine writeHeapBitProg_realizes.reindex (fun e => (e.1.1, (e.1.2, e.2))) encE1 ix fun e i => ?_
  refine Fin.addCases (fun a => ?_) (Fin.addCases (fun b => ?_) (fun c => ?_)) i
  · dsimp only [ix]; rw [Fin.addCases_left, appendWords_castAdd, appendWords_castAdd,
      appendWords_castAdd]
  · dsimp only [ix]; rw [Fin.addCases_right, Fin.addCases_left, appendWords_natAdd,
      appendWords_castAdd, appendWords_castAdd, appendWords_natAdd]
  · dsimp only [ix]; rw [Fin.addCases_right, Fin.addCases_right, appendWords_natAdd,
      appendWords_natAdd, appendWords_natAdd]

private def update1ParProg (x : (Geom1Work × ℕ) × ℕ) : Memory.Prog ℕ := do
  let bit ← cmpChildren1Prog x
  let _ ← writeBitAt1 (x, bit)
  retWord1Prog x.2

private abbrev Update1ParSafe (w : ℕ) (x : (Geom1Work × ℕ) × ℕ) (s : Memory.State) : Prop :=
  let bit := (Memory.spec 0).clientResult s (cmpChildren1Prog x)
  CmpChildren1Safe w x s ∧ WriteHeapBitSafe w (x.1, (x.2, bit)) s

private theorem update1ParProg_realizes :
    Realizes .exact update1ParProg
      (appendWords (appendWords encGeom1Work wordWords) wordWords) wordWords
      Update1ParSafe (fun x _ => x.1.1.wm.L + x.1.1.wm.L + 4) := by
  let encE := appendWords (appendWords encGeom1Work wordWords) wordWords
  let encE1 := appendWords encE wordWords
  let encE2 := appendWords encE1 wordWords
  have hRet : Realizes .exact (fun e : (((Geom1Work × ℕ) × ℕ) × ℕ) × ℕ => retWord1Prog e.1.1.2)
      encE2 wordWords (fun _ _ _ => True) (fun _ _ => 0) :=
    retWord1Prog_realizes.reindex (fun e => e.1.1.2) encE2
      (fun j => Fin.castAdd 1 (Fin.castAdd 1 (Fin.natAdd (15 + 1) j))) fun e j => by
        rw [appendWords_castAdd, appendWords_castAdd, appendWords_natAdd]
  have hB : Realizes .exact update1ParProg encE wordWords _ _ :=
    cmpChildren1Prog_realizes.bind (writeBitAt1_realizes.bind hRet)
  refine hB.consequence_work (fun w d s _ _ _ h => ?_) (fun _ d _ _ _ _ _ => by omega)
  rcases h with ⟨hCmp, hW⟩
  refine ⟨hCmp, ?_⟩
  rw [clientState_cmpChildren1Prog]
  exact ⟨hW, trivial⟩

private def update1AncStep (x : (Geom1Work × ℕ) × ℕ) : Memory.Prog ℕ :=
  update1ParProg (x.1, x.2 / 2)

private abbrev Update1AncSafe (w : ℕ) (x : (Geom1Work × ℕ) × ℕ) (s : Memory.State) : Prop :=
  let par := x.2 / 2
  let bit := (Memory.spec 0).clientResult s (cmpChildren1Prog (x.1, par))
  Fits w 2 ∧
  CmpChildren1Safe w (x.1, par) s ∧
  WriteHeapBitSafe w (x.1, (par, bit)) s

private theorem update1AncStep_realizes :
    Realizes .exact update1AncStep
      (appendWords (appendWords encGeom1Work wordWords) wordWords) wordWords
      Update1AncSafe (fun x _ => x.1.1.wm.L + x.1.1.wm.L + 4) := by
  unfold update1AncStep
  realize [update1ParProg_realizes]
  all_goals
    rcases h with ⟨h2, hCmp, hW⟩
    first | exact h2 | exact Nat.succ_ne_zero 1 | exact ⟨hCmp, hW⟩

private def update1LvlStep (x : Geom1Work × (ℕ × ℕ)) : Memory.Prog (ℕ × ℕ) := do
  let g1 := x.1
  let l := x.2.1
  let pos := x.2.2
  let leaf := g1.powL + pos
  let _ ← iterate update1AncStep (g1, l) g1.wm.L leaf
  if l < g1.wm.L then
    let nxt ← wmStepPosProg (g1.wm, (l, pos))
    pure (l + 1, nxt)
  else
    pure (l + 1, pos)

private abbrev Update1LvlSafe (w : ℕ) (x : Geom1Work × (ℕ × ℕ)) (s : Memory.State) : Prop :=
  let g1 := x.1
  let l := x.2.1
  let pos := x.2.2
  let leaf := g1.powL + pos
  let s2 := (Memory.spec 0).clientState s (iterate update1AncStep (g1, l) g1.wm.L leaf)
  Fits w leaf ∧ Fits w (l + 1) ∧
  iterationSafe update1AncStep Update1AncSafe w (g1, l) g1.wm.L leaf s ∧
  (l < g1.wm.L → WMStepPosSafe w (g1.wm, (l, pos)) s2)

private theorem update1LvlStep_realizes :
    Realizes .exact update1LvlStep
      (appendWords encGeom1Work (appendWords wordWords wordWords))
      (appendWords wordWords wordWords) Update1LvlSafe
      (fun x _ => x.1.wm.L * (x.1.wm.L + x.1.wm.L + 5)) := by
  unfold update1LvlStep
  realize [update1AncStep_realizes, wmStepPosProg_realizes]
  all_goals
    rcases h with ⟨hlf, hl1, hAnc, hStep⟩
    first
    | exact hlf
    | exact hl1
    | exact hStep ‹_›
    | exact (iterationWork_const_g1 update1AncStep (d.1.wm.L + d.1.wm.L + 4) _ _ _ _).le
    | (apply iterationSafe_map_wm
        (f := fun d' : Geom1Work × (ℕ × ℕ) => (d'.1, d'.2.1))
        update1AncStep Update1AncSafe; exact hAnc)

/-- Update `D[j] := newVal` in the `O(n)`-space geometric structure in `O(log³ n)` memory
operations. -/
def update1Prog (x : Geom1Work × (ℕ × ℕ)) : Memory.Prog ℕ := do
  let g1 := x.1
  let j := x.2.1
  let newVal := x.2.2
  let tr ← wmTrackDownProg (g1.wm, (0, j))
  Memory.write (g1.wm.bDbot + tr.1) newVal
  let _ ← iterate update1LvlStep g1 (g1.wm.L + 1) (0, j)
  pure 0

/-- Domain predicate for `update1Prog`. -/
def Update1Safe (w : ℕ) (x : Geom1Work × (ℕ × ℕ)) (s₀ : Memory.State) : Prop :=
  let g1 := x.1
  let j := x.2.1
  let newVal := x.2.2
  let tr := (Memory.spec 0).clientResult s₀ (wmTrackDownProg (g1.wm, (0, j)))
  let s1 : Memory.State := ⟨Function.update s₀.mem (g1.wm.bDbot + tr.1) newVal, s₀.frontier⟩
  Fits w 0 ∧ Fits w (g1.wm.L + 1) ∧
  WMTrackDownSafe w (g1.wm, (0, j)) s₀ ∧
  Fits w (g1.wm.bDbot + tr.1) ∧
  iterationSafe update1LvlStep Update1LvlSafe w g1 (g1.wm.L + 1) (0, j) s1

/-- Word-RAM realization certificate for `update1Prog`
(`work = (L + 1) * (L * (2 * L + 5) + 1) = O(log³ n)`). -/
theorem update1Prog_realizes :
    Realizes .exact update1Prog
      (appendWords encGeom1Work (appendWords wordWords wordWords)) wordWords
      Update1Safe
      (fun x _ => (x.1.wm.L + 1) * (x.1.wm.L * (x.1.wm.L + x.1.wm.L + 5) + 1)) := by
  unfold update1Prog
  realize [wmTrackDownProg_realizes, update1LvlStep_realizes]
  all_goals
    rcases h with ⟨_h0, hL1, hTr, hAddr, hLvl⟩
    try rw [clientState_wmTrackDownProg] at *
    first
    | exact hL1
    | exact hTr
    | exact hAddr
    | exact (iterationWork_const_g1 update1LvlStep
        (d.1.wm.L * (d.1.wm.L + d.1.wm.L + 5)) _ _ _ _).le
    | (apply iterationSafe_map_wm
        (f := fun d' : ((Geom1Work × (ℕ × ℕ)) × (ℕ × ℕ)) × Unit => d'.1.1.1)
        update1LvlStep Update1LvlSafe; exact hLvl)

private theorem segSubtreeRange_contained_div (L p q : ℕ) (hp1 : 1 ≤ p) (hp2 : p < 2 ^ L)
    (hq1 : 1 ≤ q) (hq2 : q < 2 * 2 ^ L)
    (h1 : (segSubtreeRange L q).1 ≤ (segSubtreeRange L p).1)
    (h2 : (segSubtreeRange L p).2 ≤ (segSubtreeRange L q).2) :
    Nat.log 2 q ≤ Nat.log 2 p := by
  have hdp : Nat.log 2 p < L := Nat.log_lt_of_lt_pow (by omega) hp2
  have hdq : Nat.log 2 q ≤ L := by
    apply Nat.lt_succ_iff.mp; apply Nat.log_lt_of_lt_pow (by omega); rw [Nat.pow_succ]; omega
  rw [segSubtreeRange_eq_pair, segSubtreeRange_eq_pair] at h1 h2
  have hspan : 2 ^ (L - Nat.log 2 p) ≤ 2 ^ (L - Nat.log 2 q) := by
    have hlo : (p - 2 ^ Nat.log 2 p + 1) * 2 ^ (L - Nat.log 2 p) -
        (p - 2 ^ Nat.log 2 p) * 2 ^ (L - Nat.log 2 p) = 2 ^ (L - Nat.log 2 p) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel_left]
    have hhi : (q - 2 ^ Nat.log 2 q + 1) * 2 ^ (L - Nat.log 2 q) -
        (q - 2 ^ Nat.log 2 q) * 2 ^ (L - Nat.log 2 q) = 2 ^ (L - Nat.log 2 q) := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel_left]
    omega
  have hsub : L - Nat.log 2 p ≤ L - Nat.log 2 q :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hspan
  omega

/-- **Correctness and `O(log³ n)` complexity of `update1Prog`:** updating column `j < g1.wm.n`
to `newVal ≤ g1.wm.n` preserves `Geom1Valid` on `Function.update D j newVal`, preserves memory
outside `[g1.wm.bDbot, g1.bBuf)`, and uses
`≤ (L + 1) * (14 * L² + 4 * L + 6) + 6 * L + 1` memory operations. -/
theorem update1Prog_spec {w : ℕ} (g1 : Geom1Work) (S : List ℕ) (D : ℕ → ℕ) (s₀ : Memory.State)
    (hv : Geom1Valid g1 S D s₀) {j newVal : ℕ} (hj : j < g1.wm.n) (hnv : newVal ≤ g1.wm.n)
    (hfit_fr : Fits w s₀.frontier) (hfit_2pow : Fits w (2 * g1.powL)) (hfit2 : Fits w 2) :
    let p := update1Prog (g1, (j, newVal))
    let s' := (Memory.spec 0).clientState s₀ p
    Update1Safe w (g1, (j, newVal)) s₀ ∧
      (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ p) ∧
      memoryCost p s₀ ≤ (g1.wm.L + 1) * (14 * g1.wm.L * g1.wm.L + 4 * g1.wm.L + 6) +
        6 * g1.wm.L + 1 ∧
      s'.frontier = s₀.frontier ∧
      (∀ a, ¬(g1.wm.bDbot ≤ a ∧ a < g1.bBuf) → s'.mem a = s₀.mem a) ∧
      Geom1Valid g1 S (Function.update D j newVal) s' := by
  have hfit1 : Fits w 1 := hfit2.of_le (by decide)
  have hfit0 : Fits w 0 := hfit1.of_le (Nat.zero_le 1)
  have hL_pos := hv.hWM.hL_pos
  have hn_eq := hv.hWM.hn_eq
  have hn_le_pow := hv.hWM.hn_le
  have hpowL := hv.hpowL
  have hwordsH := hv.hwordsH
  have hfit_pow : Fits w (2 ^ g1.wm.L) := hfit_2pow.of_le (by omega)
  have hfit_n1 : Fits w (g1.wm.n + 1) := hfit_2pow.of_le (by
    have := Nat.one_le_two_pow (n := g1.wm.L); omega)
  have hD'_le : ∀ c < g1.wm.n, Function.update D j newVal c ≤ g1.wm.n := fun c hc => by
    by_cases hcj : c = j
    · subst hcj; simp [hnv]
    · rw [Function.update_of_ne hcj]; exact hv.hD_le c hc
  let D' := Function.update D j newVal
  -- Step 1: track `(0, j)` down to bottom level and update `bDbot`
  obtain ⟨hsTr, hvTr, hmcTr, hstTr, hresTr⟩ :=
    wmTrackDownProg_spec g1.wm S s₀ hv.hWM (Nat.zero_le _) hj hfit_fr hfit_pow hfit1
  obtain ⟨hbot_lt, hget_bot, _⟩ :=
    wmTrackDown_spec g1.wm.L S (Nat.zero_le _) (by rw [hn_eq]; exact hj)
  set tr := (Memory.spec 0).clientResult s₀ (wmTrackDownProg (g1.wm, (0, j)))
  have htr1_lt : tr.1 < g1.wm.n := by rw [hresTr]; omega
  have hbot_addr : g1.wm.bDbot + tr.1 < s₀.frontier := by have := hv.hWM.hfr; omega
  have hfr_n : g1.wm.n ≤ s₀.frontier := by have := hv.hWM.hfr; omega
  let s1 : Memory.State := ⟨Function.update s₀.mem (g1.wm.bDbot + tr.1) newVal, s₀.frontier⟩
  have hWM_s1 : WMValid g1.wm S s1 :=
    hv.hWM.of_frame le_rfl fun a h1 h2 => by
      dsimp only [s1]; rw [Function.update_of_ne (by omega)]
  have hDbot_s1 : ∀ (bpos : ℕ) (hbpos : bpos < g1.wm.n),
      s1.mem (g1.wm.bDbot + bpos) =
        D' ((wmLevel g1.wm.L S g1.wm.L)[bpos]'(by rw [length_wmLevel, hn_eq]; exact hbpos)).1 := by
    intro bpos hbpos
    have htr1_L : tr.1 < (wmLevel g1.wm.L S g1.wm.L).length := by
      rw [length_wmLevel, hn_eq]; exact htr1_lt
    have hbot_col : ((wmLevel g1.wm.L S g1.wm.L)[tr.1]'htr1_L).1 = j := by
      have h1 : (wmLevel g1.wm.L S g1.wm.L)[tr.1]'htr1_L =
          (wmLevel g1.wm.L S 0)[j]'(by rw [length_wmLevel, hn_eq]; exact hj) := by
        simpa only [hresTr] using hget_bot
      rw [h1, wmLevel_zero_getElem g1.wm.L S (by rw [hn_eq]; exact hj)]
    by_cases hbt : bpos = tr.1
    · subst hbt; dsimp only [s1, D']; rw [Function.update_self, hbot_col, Function.update_self]
    · dsimp only [s1, D']; rw [Function.update_of_ne (by omega), hv.hDbot bpos hbpos]
      have hnd := wmLevel_fst_nodup g1.wm.L S g1.wm.L
      have hbpos_L : bpos < (wmLevel g1.wm.L S g1.wm.L).length := by
        rw [length_wmLevel, hn_eq]; exact hbpos
      have hne_col : ((wmLevel g1.wm.L S g1.wm.L)[bpos]'hbpos_L).1 ≠ j := by
        rw [← hbot_col]; intro heq
        have hlen : ((wmLevel g1.wm.L S g1.wm.L).map Prod.fst).length = S.length := by
          rw [List.length_map, length_wmLevel]
        have h1 : ((wmLevel g1.wm.L S g1.wm.L).map Prod.fst)[bpos]'(by omega) =
            ((wmLevel g1.wm.L S g1.wm.L).map Prod.fst)[tr.1]'(by omega) := by
          simpa [List.getElem_map] using heq
        exact hbt (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd)
          (a₁ := ⟨bpos, by omega⟩) (a₂ := ⟨tr.1, by omega⟩) h1))
      rw [Function.update_of_ne hne_col]
  -- Step 2: level-by-level heap bit update
  let InvL : ℕ → ℕ × ℕ → Memory.State → Prop := fun rem st s =>
    st.1 + rem = g1.wm.L + 1 ∧
    s.frontier = s₀.frontier ∧
    (∀ a, ¬(g1.bH ≤ a ∧ a < g1.bBuf) → s.mem a = s1.mem a) ∧
    (st.1 ≤ g1.wm.L → ∃ hpos : st.2 < S.length,
      ((wmLevel g1.wm.L S st.1)[st.2]'(by rw [length_wmLevel]; exact hpos)).1 = j) ∧
    (∀ l ≤ g1.wm.L, ∀ q < g1.wordsH, s.mem (g1.bH + (l * g1.wordsH + q)) < 2 ^ g1.wm.L) ∧
    (∀ l < st.1, l ≤ g1.wm.L →
      IsValidHeapBits g1.wm.L (geomVal g1.wm.L S D' l) (readHeapBit g1 s.mem l)) ∧
    (∀ l, st.1 ≤ l → l ≤ g1.wm.L →
      IsValidHeapBits g1.wm.L (geomVal g1.wm.L S D l) (readHeapBit g1 s.mem l))
  have hstepL : ∀ rem st s, InvL (rem + 1) st s →
      Update1LvlSafe w (g1, st) s ∧
      (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (update1LvlStep (g1, st))) ∧
      memoryCost (update1LvlStep (g1, st)) s ≤ 14 * g1.wm.L * g1.wm.L + 4 * g1.wm.L + 6 ∧
      InvL rem ((Memory.spec 0).clientResult s (update1LvlStep (g1, st)))
               ((Memory.spec 0).clientState s (update1LvlStep (g1, st))) := by
    intro rem ⟨l, pos⟩ s ⟨hsum, hsfr, hframe, hcol_ex, hHlt, hdone, htodo⟩
    dsimp only at hsum hcol_ex hdone htodo
    have hl_le : l ≤ g1.wm.L := by omega
    obtain ⟨hpos_lt, hcol⟩ := hcol_ex hl_le
    have hpos_pow : pos < g1.powL := by omega
    obtain ⟨hval_at, hval_ne⟩ := geomVal_update g1.wm.L S D l j newVal pos hpos_lt hcol
    set leaf := g1.powL + pos
    let val' := geomVal g1.wm.L S D' l
    have hblk_end : (l + 1) * g1.wordsH = l * g1.wordsH + g1.wordsH := by
      rw [Nat.add_mul, Nat.one_mul]
    have hblk_le : (l + 1) * g1.wordsH ≤ (g1.wm.L + 1) * g1.wordsH :=
      Nat.mul_le_mul_right _ (by omega)
    -- Inner ancestor loop invariant
    let InvA : ℕ → ℕ → Memory.State → Prop := fun remA cur t =>
      remA ≤ g1.wm.L ∧
      cur = leaf / 2 ^ (g1.wm.L - remA) ∧
      t.frontier = s₀.frontier ∧
      (∀ a, ¬(g1.bH + l * g1.wordsH ≤ a ∧ a < g1.bH + (l + 1) * g1.wordsH) → t.mem a = s.mem a) ∧
      (∀ q < g1.wordsH, t.mem (g1.bH + (l * g1.wordsH + q)) < 2 ^ g1.wm.L) ∧
      (∀ p, 1 ≤ p → p < g1.powL →
        (p ∈ (List.range (g1.wm.L - remA)).map (fun k => leaf / 2 ^ (k + 1)) ∨
         ¬((segSubtreeRange g1.wm.L p).1 ≤ pos ∧ pos < (segSubtreeRange g1.wm.L p).2)) →
        if readHeapBit g1 t.mem l p then
          segSubtreeMax g1.wm.L val' (2 * p) ≤ segSubtreeMax g1.wm.L val' (2 * p + 1)
        else
          segSubtreeMax g1.wm.L val' (2 * p + 1) ≤ segSubtreeMax g1.wm.L val' (2 * p))
    have hstepA : ∀ remA cur t, InvA (remA + 1) cur t →
        Update1AncSafe w ((g1, l), cur) t ∧
        (Memory.spec w).ValidHistory t
          ((Memory.spec w).clientHistory t (update1AncStep ((g1, l), cur))) ∧
        memoryCost (update1AncStep ((g1, l), cur)) t ≤ 14 * g1.wm.L + 4 ∧
        InvA remA ((Memory.spec 0).clientResult t (update1AncStep ((g1, l), cur)))
                  ((Memory.spec 0).clientState t (update1AncStep ((g1, l), cur))) := by
      intro remA cur t ⟨hremA, hcur, htfr, htframe, htHlt, htok⟩
      set par := cur / 2
      have hpar_eq : par = leaf / 2 ^ (g1.wm.L - remA) := by
        simp only [par, hcur, Nat.div_div_eq_div_mul, ← Nat.pow_succ]; congr 2; omega
      have hpow_ge : 2 ^ remA ≤ par ∧ par < 2 ^ (remA + 1) := by
        have hpow_sp : 2 ^ g1.wm.L = 2 ^ remA * 2 ^ (g1.wm.L - remA) := by
          rw [← pow_add, Nat.add_sub_of_le (by omega)]
        have hspan_pos : 0 < 2 ^ (g1.wm.L - remA) := Nat.two_pow_pos _
        have hlo : 2 ^ remA * 2 ^ (g1.wm.L - remA) ≤ leaf := by rw [← hpow_sp]; omega
        have hhi : leaf < 2 ^ (remA + 1) * 2 ^ (g1.wm.L - remA) := by
          rw [Nat.pow_succ, Nat.mul_comm _ 2, Nat.mul_assoc, ← hpow_sp]; omega
        rw [hpar_eq]
        exact ⟨(Nat.le_div_iff_mul_le hspan_pos).mpr hlo,
          Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
      have hpar1 : 1 ≤ par := le_trans Nat.one_le_two_pow hpow_ge.1
      have hpar2 : par < g1.powL := by
        have : 2 ^ (remA + 1) ≤ 2 ^ g1.wm.L := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have hlog_par : Nat.log 2 par = remA := le_antisymm
        (Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by omega) hpow_ge.2))
        (Nat.le_log_of_pow_le (by decide) hpow_ge.1)
      have hWM_t : WMValid g1.wm S t :=
        hWM_s1.of_frame (by rw [htfr]) fun a h1 h2 => by
          have := hv.hbH; have := hv.hbBuf
          rw [htframe a (by omega), hframe a (by omega)]
      have hDbot_t : ∀ (bpos : ℕ) (hbpos : bpos < g1.wm.n),
          t.mem (g1.wm.bDbot + bpos) =
            D' ((wmLevel g1.wm.L S g1.wm.L)[bpos]'(by rw [length_wmLevel, hn_eq]; exact hbpos)).1 :=
        fun bpos hbpos => by
          have := hv.hbH; have := hv.hbBuf
          rw [htframe _ (by omega), hframe _ (by omega)]; exact hDbot_s1 bpos hbpos
      have hsub_ch : ∀ c, c = 2 * par ∨ c = 2 * par + 1 →
          ∀ p, 1 ≤ p → p < g1.powL →
          (segSubtreeRange g1.wm.L c).1 ≤ (segSubtreeRange g1.wm.L p).1 →
          (segSubtreeRange g1.wm.L p).2 ≤ (segSubtreeRange g1.wm.L c).2 →
          if readHeapBit g1 t.mem l p then
            segSubtreeMax g1.wm.L val' (2 * p) ≤ segSubtreeMax g1.wm.L val' (2 * p + 1)
          else
            segSubtreeMax g1.wm.L val' (2 * p + 1) ≤ segSubtreeMax g1.wm.L val' (2 * p) := by
        intro c hc p hp1 hp2 hr1 hr2
        apply htok p hp1 hp2
        by_cases hin : (segSubtreeRange g1.wm.L p).1 ≤ pos ∧ pos < (segSubtreeRange g1.wm.L p).2
        · left
          have hlog_c : Nat.log 2 c = remA + 1 := by
            rcases hc with rfl | rfl
            · rw [Nat.mul_comm, Nat.log_mul_base (by decide) (by omega), hlog_par]
            · apply le_antisymm
              · apply Nat.lt_succ_iff.mp; apply Nat.log_lt_of_lt_pow (by omega)
                rw [Nat.pow_succ]; omega
              · apply Nat.le_log_of_pow_le (by decide); rw [Nat.pow_succ]; omega
          have hlog_ge : remA + 1 ≤ Nat.log 2 p := by
            rw [← hlog_c]
            exact segSubtreeRange_contained_div g1.wm.L p c hp1 (by omega) (by omega) (by omega)
              hr1 hr2
          have hdp : Nat.log 2 p < g1.wm.L := Nat.log_lt_of_lt_pow (by omega) (by omega)
          simp only [List.mem_map, List.mem_range]
          refine ⟨g1.wm.L - Nat.log 2 p - 1, by omega, ?_⟩
          rw [show g1.wm.L - Nat.log 2 p - 1 + 1 = g1.wm.L - Nat.log 2 p by omega]
          rw [segSubtreeRange_eq_pair] at hin
          have hle : 2 ^ Nat.log 2 p ≤ p := Nat.pow_log_le_self 2 (by omega)
          have hsp : 0 < 2 ^ (g1.wm.L - Nat.log 2 p) := Nat.two_pow_pos _
          have hps : 2 ^ g1.wm.L = 2 ^ Nat.log 2 p * 2 ^ (g1.wm.L - Nat.log 2 p) := by
            rw [← pow_add, Nat.add_sub_of_le (by omega)]
          have hm1 : p * 2 ^ (g1.wm.L - Nat.log 2 p) ≤ leaf := by
            have : (p - 2 ^ Nat.log 2 p) * 2 ^ (g1.wm.L - Nat.log 2 p) +
                2 ^ Nat.log 2 p * 2 ^ (g1.wm.L - Nat.log 2 p) =
                p * 2 ^ (g1.wm.L - Nat.log 2 p) := by
              rw [← Nat.add_mul, Nat.sub_add_cancel hle]
            dsimp only [leaf]; rw [hpowL, hps]; omega
          have hm2 : leaf < (p + 1) * 2 ^ (g1.wm.L - Nat.log 2 p) := by
            have : (p - 2 ^ Nat.log 2 p + 1) * 2 ^ (g1.wm.L - Nat.log 2 p) +
                2 ^ Nat.log 2 p * 2 ^ (g1.wm.L - Nat.log 2 p) =
                (p + 1) * 2 ^ (g1.wm.L - Nat.log 2 p) := by
              rw [← Nat.add_mul]; congr 1; omega
            dsimp only [leaf]; rw [hpowL, hps]; omega
          exact le_antisymm (Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])))
            ((Nat.le_div_iff_mul_le hsp).mpr hm1)
        · exact Or.inr hin
      have hH_fr_t : g1.bH + (g1.wm.L + 1) * g1.wordsH ≤ t.frontier := by
        rw [htfr]; have := hv.hbBuf; have := hv.hfr; omega
      have h2p : par + par = 2 * par := by omega
      obtain ⟨hsS0, hvS0, hmcS0, hstS0, hresS0⟩ :=
        subtreeVal1Prog_spec (w := w) g1 S D' t hl_le hWM_t hpowL hwordsH hH_fr_t hD'_le hDbot_t
          (by omega) (by omega) (htfr.symm ▸ hfit_fr) hfit_2pow hfit_n1 hfit1
          (hsub_ch (2 * par) (Or.inl rfl))
      obtain ⟨hsS1, hvS1, hmcS1, hstS1, hresS1⟩ :=
        subtreeVal1Prog_spec (w := w) g1 S D' t hl_le hWM_t hpowL hwordsH hH_fr_t hD'_le hDbot_t
          (by omega) (by omega) (htfr.symm ▸ hfit_fr) hfit_2pow hfit_n1 hfit1
          (hsub_ch (2 * par + 1) (Or.inr rfl))
      set bitB := decide (segSubtreeMax g1.wm.L val' (2 * par) <
        segSubtreeMax g1.wm.L val' (2 * par + 1))
      have hq_par : par / g1.wm.L < g1.wordsH := by
        rw [hwordsH]; have := Nat.div_le_div_right (c := g1.wm.L) (le_of_lt hpar2); omega
      obtain ⟨hsW, hvW, hmcW, hfrW, hframeW, hltW, hbitsW⟩ :=
        writeHeapBitProg_spec (w := w) g1 t (bit := bitB) hl_le hL_pos hpowL hwordsH hH_fr_t hpar2
          (htHlt _ hq_par) (htfr.symm ▸ hfit_fr) hfit_pow hfit1
      have hbit_eq : (if (Memory.spec 0).clientResult t (subtreeVal1Prog ((g1, l), par + par)) <
          (Memory.spec 0).clientResult t (subtreeVal1Prog ((g1, l), par + par + 1)) then 1 else 0) =
          bitB.toNat := by
        rw [h2p, hresS0, hresS1]; dsimp only [bitB, val']
        by_cases hlt : segSubtreeMax g1.wm.L (geomVal g1.wm.L S D' l) (2 * par) <
            segSubtreeMax g1.wm.L (geomVal g1.wm.L S D' l) (2 * par + 1)
        · simp [hlt]
        · simp [hlt]
      have hcmp_res : (Memory.spec 0).clientResult t (cmpChildren1Prog ((g1, l), par)) =
          bitB.toNat := by
        unfold cmpChildren1Prog leftChildVal1 rightChildVal1 cmpLt1Prog; dsimp only
        rw [clientResult_bind, clientState_subtreeVal1Prog, clientResult_bind,
          clientState_subtreeVal1Prog]
        by_cases hlt : (Memory.spec 0).clientResult t (subtreeVal1Prog ((g1, l), par + par)) <
            (Memory.spec 0).clientResult t (subtreeVal1Prog ((g1, l), par + par + 1))
        · rw [ite_eq_left hlt, clientResult_pure, ← hbit_eq, ite_eq_left hlt]
        · rw [ite_eq_right hlt, clientResult_pure, ← hbit_eq, ite_eq_right hlt]
      have hcmp_vh : (Memory.spec w).ValidHistory t
          ((Memory.spec w).clientHistory t (cmpChildren1Prog ((g1, l), par))) := by
        unfold cmpChildren1Prog leftChildVal1 rightChildVal1 cmpLt1Prog; dsimp only
        refine validHistory_bind_step (by rw [h2p]; exact hvS0) ?_
        rw [clientState_subtreeVal1Prog]
        refine validHistory_bind_step (by rw [h2p]; exact hvS1) ?_
        rw [clientState_subtreeVal1Prog]
        exact validHistory_ite (fun _ => validHistory_pure w _ _) (fun _ => validHistory_pure w _ _)
      have hcmp_mc : memoryCost (cmpChildren1Prog ((g1, l), par)) t ≤ 14 * g1.wm.L + 2 := by
        unfold cmpChildren1Prog leftChildVal1 rightChildVal1 cmpLt1Prog; dsimp only
        rw [memoryCost_bind', clientState_subtreeVal1Prog, memoryCost_bind',
          clientState_subtreeVal1Prog]
        have hmcI : memoryCost (if (Memory.spec 0).clientResult t
            (subtreeVal1Prog ((g1, l), par + par)) < (Memory.spec 0).clientResult t
            (subtreeVal1Prog ((g1, l), par + par + 1)) then pure 1 else pure 0) t = 0 := by
          split_ifs <;> exact memoryCost_pure _ _
        rw [hmcI, h2p]; omega
      have hsafeA : Update1AncSafe w ((g1, l), cur) t := by
        dsimp only [Update1AncSafe, CmpChildren1Safe]; rw [hcmp_res, h2p]
        exact ⟨hfit2, ⟨hfit0, hfit1, hfit_2pow.of_le (by omega), hsS0, hsS1⟩, hsW⟩
      have hvhA : (Memory.spec w).ValidHistory t
          ((Memory.spec w).clientHistory t (update1AncStep ((g1, l), cur))) := by
        unfold update1AncStep update1ParProg writeBitAt1 retWord1Prog; dsimp only
        refine validHistory_bind_step hcmp_vh ?_
        rw [clientState_cmpChildren1Prog, hcmp_res]
        exact validHistory_bind_step hvW (validHistory_pure w _ _)
      have hmcA : memoryCost (update1AncStep ((g1, l), cur)) t ≤ 14 * g1.wm.L + 4 := by
        unfold update1AncStep update1ParProg writeBitAt1 retWord1Prog; dsimp only
        rw [memoryCost_bind', clientState_cmpChildren1Prog, hcmp_res, memoryCost_bind',
          memoryCost_pure, Nat.add_zero]
        dsimp only [par] at hcmp_mc hmcW; omega
      have hresA : (Memory.spec 0).clientResult t (update1AncStep ((g1, l), cur)) = par := by
        unfold update1AncStep update1ParProg writeBitAt1 retWord1Prog; dsimp only
        rw [clientResult_bind, clientState_cmpChildren1Prog, clientResult_bind, clientResult_pure]
      have hstA : (Memory.spec 0).clientState t (update1AncStep ((g1, l), cur)) =
          (Memory.spec 0).clientState t (writeHeapBitProg ((g1, l), (par, bitB.toNat))) := by
        unfold update1AncStep update1ParProg writeBitAt1 retWord1Prog; dsimp only
        rw [clientState_bind, clientState_cmpChildren1Prog, hcmp_res, clientState_bind,
          clientState_pure]
      refine ⟨hsafeA, hvhA, hmcA, ?_⟩
      rw [hresA, hstA]; dsimp only [InvA]
      refine ⟨by omega, hpar_eq, hfrW.trans htfr, fun a ha => ?_, fun q hq => ?_,
        fun p hp1 hp2 hcase => ?_⟩
      · have hne_a : a ≠ g1.bH + (l * g1.wordsH + par / g1.wm.L) := fun heq => ha
          ⟨by rw [heq]; exact Nat.add_le_add_left (Nat.le_add_right _ _) _,
           by rw [heq, hblk_end]; exact Nat.add_lt_add_left (Nat.add_lt_add_left hq_par _) _⟩
        rw [hframeW a hne_a]; exact htframe a ha
      · by_cases hqp : q = par / g1.wm.L
        · subst hqp; exact hltW
        · rw [hframeW _ (by omega)]; exact htHlt q hq
      · rw [hbitsW p hp2]
        by_cases hpp : p = par
        · subst hpp; rw [ite_eq_left rfl]; dsimp only [bitB]
          by_cases hlt : segSubtreeMax g1.wm.L val' (2 * par) <
              segSubtreeMax g1.wm.L val' (2 * par + 1)
          · simp [hlt, le_of_lt hlt]
          · simp [hlt]; omega
        · rw [ite_eq_right hpp]
          apply htok p hp1 hp2
          rcases hcase with hmem | hnot
          · left; simp only [List.mem_map, List.mem_range] at hmem ⊢
            obtain ⟨k, hk, rfl⟩ := hmem
            by_cases htop : k = g1.wm.L - (remA + 1)
            · subst htop
              have heq : leaf / 2 ^ (g1.wm.L - (remA + 1) + 1) = par := by
                rw [hpar_eq]; congr 2; omega
              exact absurd heq hpp
            · exact ⟨k, by omega, rfl⟩
          · exact Or.inr hnot
    have hinitA : InvA g1.wm.L leaf s := by
      refine ⟨le_rfl, by simp, hsfr, fun _ _ => rfl, fun q hq => hHlt l hl_le q hq,
        fun p hp1 hp2 hcase => ?_⟩
      rcases hcase with hmem | hnot
      · simp at hmem
      · obtain ⟨hc0, hc1, _, _⟩ := segSubtreeRange_children g1.wm.L p hp1 (by omega)
        have hdp : Nat.log 2 p < g1.wm.L := Nat.log_lt_of_lt_pow (by omega) (by omega)
        have hpow_le : 2 ^ (g1.wm.L - Nat.log 2 p - 1) ≤ 2 ^ (g1.wm.L - Nat.log 2 p) :=
          Nat.pow_le_pow_right (by decide) (by omega)
        have hnot0 : ¬((segSubtreeRange g1.wm.L (2 * p)).1 ≤ pos ∧
            pos < (segSubtreeRange g1.wm.L (2 * p)).2) := by
          rw [hc0]; intro h; apply hnot; exact ⟨h.1, by omega⟩
        have hnot1 : ¬((segSubtreeRange g1.wm.L (2 * p + 1)).1 ≤ pos ∧
            pos < (segSubtreeRange g1.wm.L (2 * p + 1)).2) := by
          rw [hc1]; intro h; apply hnot; exact ⟨by omega, h.2⟩
        have hm0 := segSubtreeMax_congr_of_not_mem g1.wm.L (geomVal g1.wm.L S D l) val' (2 * p)
          pos hnot0 hval_ne
        have hm1 := segSubtreeMax_congr_of_not_mem g1.wm.L (geomVal g1.wm.L S D l) val' (2 * p + 1)
          pos hnot1 hval_ne
        rw [hm0, hm1]
        exact htodo l le_rfl hl_le p hp1 (by omega)
    have hsA := iterationSafe_of_stepInv update1AncStep Update1AncSafe w (g1, l) InvA
      (fun remA cur t hI => let h := hstepA remA cur t hI; ⟨h.1, h.2.2.2⟩) hinitA
    have hvA := validHistory_iterate_wm update1AncStep w (g1, l) InvA
      (fun remA cur t hI => let h := hstepA remA cur t hI; ⟨h.2.1, h.2.2.2⟩)
      g1.wm.L leaf s hinitA
    have hmcA : ∀ remA cur t, InvA remA cur t →
        memoryCost (iterate update1AncStep (g1, l) remA cur) t ≤ remA * (14 * g1.wm.L + 4) := by
      intro remA; induction remA with
      | zero => intro _ _ _; simp [iterate]
      | succ remA ih =>
        intro cur t hI; obtain ⟨_, _, hmc1, hI'⟩ := hstepA remA cur t hI
        change memoryCost (update1AncStep ((g1, l), cur) >>=
          iterate update1AncStep (g1, l) remA) t ≤ _
        rw [memoryCost_bind']; have h2 := ih _ _ hI'; rw [Nat.succ_mul]; omega
    obtain ⟨_, _, hfrA, hframeA, hHltA, hokA⟩ :=
      iterate_invariant_of update1AncStep (g1, l) InvA
        (fun remA cur t hI => (hstepA remA cur t hI).2.2.2) hinitA
    set s2 := (Memory.spec 0).clientState s (iterate update1AncStep (g1, l) g1.wm.L leaf)
    have hokA_all : IsValidHeapBits g1.wm.L val' (readHeapBit g1 s2.mem l) := by
      intro p hp1 hp2
      apply hokA p hp1 (by omega)
      by_cases hin : (segSubtreeRange g1.wm.L p).1 ≤ pos ∧ pos < (segSubtreeRange g1.wm.L p).2
      · left
        have hdp : Nat.log 2 p < g1.wm.L := Nat.log_lt_of_lt_pow (by omega) hp2
        simp only [Nat.sub_zero, List.mem_map, List.mem_range]
        refine ⟨g1.wm.L - Nat.log 2 p - 1, by omega, ?_⟩
        rw [show g1.wm.L - Nat.log 2 p - 1 + 1 = g1.wm.L - Nat.log 2 p by omega]
        rw [segSubtreeRange_eq_pair] at hin
        have hle : 2 ^ Nat.log 2 p ≤ p := Nat.pow_log_le_self 2 (by omega)
        have hsp : 0 < 2 ^ (g1.wm.L - Nat.log 2 p) := Nat.two_pow_pos _
        have hps : 2 ^ g1.wm.L = 2 ^ Nat.log 2 p * 2 ^ (g1.wm.L - Nat.log 2 p) := by
          rw [← pow_add, Nat.add_sub_of_le (by omega)]
        have hm1 : p * 2 ^ (g1.wm.L - Nat.log 2 p) ≤ leaf := by
          have : (p - 2 ^ Nat.log 2 p) * 2 ^ (g1.wm.L - Nat.log 2 p) +
              2 ^ Nat.log 2 p * 2 ^ (g1.wm.L - Nat.log 2 p) =
              p * 2 ^ (g1.wm.L - Nat.log 2 p) := by
            rw [← Nat.add_mul, Nat.sub_add_cancel hle]
          dsimp only [leaf]; rw [hpowL, hps]; omega
        have hm2 : leaf < (p + 1) * 2 ^ (g1.wm.L - Nat.log 2 p) := by
          have : (p - 2 ^ Nat.log 2 p + 1) * 2 ^ (g1.wm.L - Nat.log 2 p) +
              2 ^ Nat.log 2 p * 2 ^ (g1.wm.L - Nat.log 2 p) =
              (p + 1) * 2 ^ (g1.wm.L - Nat.log 2 p) := by
            rw [← Nat.add_mul]; congr 1; omega
          dsimp only [leaf]; rw [hpowL, hps]; omega
        exact le_antisymm (Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])))
          ((Nat.le_div_iff_mul_le hsp).mpr hm1)
      · exact Or.inr hin
    have hs2_frame : ∀ a, ¬(g1.bH ≤ a ∧ a < g1.bBuf) → s2.mem a = s1.mem a := fun a ha => by
      have := hv.hbBuf
      rw [hframeA a (by omega)]; exact hframe a ha
    have hv_wm_s2 : WMValid g1.wm S s2 :=
      hWM_s1.of_frame (by rw [hfrA]) fun a h1 h2 =>
        hs2_frame a (by have := hv.hbH; omega)
    have hstep_wm : ∀ hl_lt : l < g1.wm.L,
        WMStepPosSafe w (g1.wm, (l, pos)) s2 ∧
        (Memory.spec w).ValidHistory s2
          ((Memory.spec w).clientHistory s2 (wmStepPosProg (g1.wm, (l, pos)))) ∧
        memoryCost (wmStepPosProg (g1.wm, (l, pos))) s2 ≤ 6 ∧
        (Memory.spec 0).clientState s2 (wmStepPosProg (g1.wm, (l, pos))) = s2 ∧
        (Memory.spec 0).clientResult s2 (wmStepPosProg (g1.wm, (l, pos))) =
          wmStep g1.wm.L S l pos := fun hl_lt =>
      wmStepPosProg_spec g1.wm S s2 hv_wm_s2 hl_lt (by omega) (hfrA.symm ▸ hfit_fr) hfit_pow
    have hsafeL : Update1LvlSafe w (g1, (l, pos)) s := by
      dsimp only [Update1LvlSafe]
      have := hv.hfr; have := hv.hbBuf; have := hv.hbH
      exact ⟨hfit_2pow.of_le (by omega), hfit_fr.of_le (by omega), hsA, fun hl_lt =>
        (hstep_wm hl_lt).1⟩
    have hvhL : (Memory.spec w).ValidHistory s
        ((Memory.spec w).clientHistory s (update1LvlStep (g1, (l, pos)))) := by
      unfold update1LvlStep; dsimp only
      refine validHistory_bind_step hvA ?_
      exact validHistory_ite
        (fun hl_lt => validHistory_bind_step (hstep_wm hl_lt).2.1 (validHistory_pure w _ _))
        (fun _ => validHistory_pure w _ _)
    have hmcL_step : memoryCost (update1LvlStep (g1, (l, pos))) s ≤
        14 * g1.wm.L * g1.wm.L + 4 * g1.wm.L + 6 := by
      unfold update1LvlStep; dsimp only
      rw [memoryCost_bind']
      have h1 := hmcA g1.wm.L leaf s hinitA
      have hexp : g1.wm.L * (14 * g1.wm.L + 4) = 14 * g1.wm.L * g1.wm.L + 4 * g1.wm.L := by ring
      have htail : memoryCost
          (if l < g1.wm.L then do let nxt ← wmStepPosProg (g1.wm, (l, pos)); pure (l + 1, nxt)
           else pure (l + 1, pos)) s2 ≤ 6 := by
        split_ifs with hl_lt
        · rw [memoryCost_bind', memoryCost_pure, Nat.add_zero]; exact (hstep_wm hl_lt).2.2.1
        · rw [memoryCost_pure]; decide
      dsimp only [leaf] at h1; dsimp only [s2, leaf] at htail; omega
    have hst_end : (Memory.spec 0).clientState s (update1LvlStep (g1, (l, pos))) = s2 := by
      unfold update1LvlStep; dsimp only
      rw [clientState_bind]
      split_ifs with hl_lt
      · rw [clientState_bind, (hstep_wm hl_lt).2.2.2.1, clientState_pure]
      · rw [clientState_pure]
    have hres_end : (Memory.spec 0).clientResult s (update1LvlStep (g1, (l, pos))) =
        (l + 1, if l < g1.wm.L then wmStep g1.wm.L S l pos else pos) := by
      unfold update1LvlStep; dsimp only
      rw [clientResult_bind]
      split_ifs with hl_lt
      · rw [clientResult_bind, (hstep_wm hl_lt).2.2.2.2, clientResult_pure]
      · rw [clientResult_pure]
    refine ⟨hsafeL, hvhL, hmcL_step, ?_⟩
    rw [hst_end, hres_end]; dsimp only [InvL]
    refine ⟨by omega, hfrA, hs2_frame, ?_, ?_, ?_, ?_⟩
    · intro hl1
      rw [ite_eq_left (by omega)]
      refine ⟨wmStep_lt g1.wm.L S l hpos_lt, ?_⟩
      rw [wmLevel_getElem_wmStep g1.wm.L S l hpos_lt, hcol]
    · intro l' hl' q hq
      by_cases hll : l' = l
      · subst hll; exact hHltA q hq
      · have hne_blk : ¬(g1.bH + l * g1.wordsH ≤ g1.bH + (l' * g1.wordsH + q) ∧
            g1.bH + (l' * g1.wordsH + q) < g1.bH + (l + 1) * g1.wordsH) := by
          rcases Nat.lt_or_gt_of_ne hll with hlt | hgt
          · have h1 : (l' + 1) * g1.wordsH ≤ l * g1.wordsH := Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul, Nat.one_mul] at h1; omega
          · have h1 : (l + 1) * g1.wordsH ≤ l' * g1.wordsH := Nat.mul_le_mul_right _ (by omega)
            omega
        rw [hframeA _ hne_blk]; exact hHlt l' hl' q hq
    · intro l' hl'1 hl'2
      by_cases hll : l' = l
      · subst hll; exact hokA_all
      · intro p hp1 hp2
        have hq : p / g1.wm.L < g1.wordsH := by
          rw [hwordsH, hpowL]; have := Nat.div_le_div_right (c := g1.wm.L) (le_of_lt hp2); omega
        have h1 : (l' + 1) * g1.wordsH ≤ l * g1.wordsH := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, Nat.one_mul] at h1
        have hbit : readHeapBit g1 s2.mem l' p = readHeapBit g1 s.mem l' p := by
          rw [readHeapBit_eq_testBit, readHeapBit_eq_testBit, hframeA _ (by omega)]
        rw [hbit]; exact hdone l' (by omega) hl'2 p hp1 hp2
    · intro l' hl'1 hl'2 p hp1 hp2
      have hq : p / g1.wm.L < g1.wordsH := by
        rw [hwordsH, hpowL]; have := Nat.div_le_div_right (c := g1.wm.L) (le_of_lt hp2); omega
      have h1 : (l + 1) * g1.wordsH ≤ l' * g1.wordsH := Nat.mul_le_mul_right _ hl'1
      have hbit : readHeapBit g1 s2.mem l' p = readHeapBit g1 s.mem l' p := by
        rw [readHeapBit_eq_testBit, readHeapBit_eq_testBit]
        rw [hframeA _ (fun ⟨_, hlt⟩ =>
          absurd hlt (not_lt_of_ge (Nat.add_le_add_left (le_trans h1 (Nat.le_add_right _ _)) _)))]
      rw [hbit]; exact htodo l' (by omega) hl'2 p hp1 hp2
  have hinitL : InvL (g1.wm.L + 1) (0, j) s1 := by
    have hH_s1 : ∀ a, g1.bH ≤ a → s1.mem a = s₀.mem a := fun a ha => by
      dsimp only [s1]; have := hv.hbH; rw [Function.update_of_ne (by omega)]
    refine ⟨Nat.zero_add _, rfl, fun _ _ => rfl,
      fun _ => ⟨by omega, by rw [wmLevel_zero_getElem _ _ (by omega)]⟩,
      fun l hl q hq => by rw [hH_s1 _ (by omega)]; exact hv.hH_lt l hl q hq,
      fun _ h => by omega, fun l _ hl p hp1 hp2 => ?_⟩
    have hbit : readHeapBit g1 s1.mem l p = readHeapBit g1 s₀.mem l p := by
      rw [readHeapBit_eq_testBit, readHeapBit_eq_testBit, hH_s1 _ (Nat.le_add_right _ _)]
    rw [hbit]; exact hv.hHeap l hl p hp1 hp2
  have hsL := iterationSafe_of_stepInv update1LvlStep Update1LvlSafe w g1 InvL
    (fun rem st s hI => let h := hstepL rem st s hI; ⟨h.1, h.2.2.2⟩) hinitL
  have hvL := validHistory_iterate_wm update1LvlStep w g1 InvL
    (fun rem st s hI => let h := hstepL rem st s hI; ⟨h.2.1, h.2.2.2⟩)
    (g1.wm.L + 1) (0, j) s1 hinitL
  have hmcL : ∀ rem st s, InvL rem st s →
      memoryCost (iterate update1LvlStep g1 rem st) s ≤
        rem * (14 * g1.wm.L * g1.wm.L + 4 * g1.wm.L + 6) := by
    intro rem; induction rem with
    | zero => intro _ _ _; simp [iterate]
    | succ rem ih =>
      intro st s hI; obtain ⟨_, _, hmc1, hI'⟩ := hstepL rem st s hI
      change memoryCost (update1LvlStep (g1, st) >>= iterate update1LvlStep g1 rem) s ≤ _
      rw [memoryCost_bind']; have h2 := ih _ _ hI'; rw [Nat.succ_mul]; omega
  obtain ⟨hsumF, hfrF, hframeF, _, hHltF, hdoneF, _⟩ :=
    iterate_invariant_of update1LvlStep g1 InvL
      (fun rem st s hI => (hstepL rem st s hI).2.2.2) hinitL
  have hlvlF : ((Memory.spec 0).clientResult s1
      (iterate update1LvlStep g1 (g1.wm.L + 1) (0, j))).1 = g1.wm.L + 1 := by omega
  rw [hlvlF] at hdoneF
  have hst_all : (Memory.spec 0).clientState s₀ (update1Prog (g1, (j, newVal))) =
      (Memory.spec 0).clientState s1 (iterate update1LvlStep g1 (g1.wm.L + 1) (0, j)) := by
    unfold update1Prog; dsimp only
    rw [clientState_bind, hstTr, clientState_bind, clientState_write, clientState_bind,
      clientState_pure]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [Update1Safe]
    have := hv.hfr; have := hv.hbBuf; have := hv.hbH; have := hv.hWM.hL_pos
    exact ⟨hfit0, hfit_fr.of_le (by omega), hsTr,
      hfit_fr.of_le (by dsimp only [tr] at hbot_addr; omega), hsL⟩
  · unfold update1Prog; dsimp only
    refine validHistory_bind_step hvTr ?_; rw [hstTr]
    exact validHistory_write_bind hbot_addr (hfit_fr.of_le (by omega))
      (validHistory_bind_step hvL (validHistory_pure w _ _))
  · unfold update1Prog; dsimp only
    rw [memoryCost_bind', hstTr, memoryCost_bind', memoryCost_write, clientState_write,
      memoryCost_bind', memoryCost_pure, Nat.add_zero]
    have h1 := hmcL _ _ _ hinitL; dsimp only [s1, tr] at h1; omega
  · rw [hst_all, hfrF]
  · intro a ha
    rw [hst_all, hframeF a (by have := hv.hbH; omega)]
    dsimp only [s1]; rw [Function.update_of_ne (by have := hv.hbH; have := hv.hbBuf; omega)]
  · rw [hst_all]
    refine ⟨hWM_s1.of_frame (by rw [hfrF]) (fun a h1 h2 =>
      hframeF a (by have := hv.hbH; omega)),
      hv.hpowL, hv.hwordsH, hv.hbH, hv.hbBuf, by rw [hfrF]; exact hv.hfr, hD'_le,
      fun bpos hbpos => by
        rw [hframeF _ (by have := hv.hbH; omega)]; exact hDbot_s1 bpos hbpos,
      hHltF, fun l hl => hdoneF l (by omega) hl⟩

end Papers.arxiv_2403_09893
