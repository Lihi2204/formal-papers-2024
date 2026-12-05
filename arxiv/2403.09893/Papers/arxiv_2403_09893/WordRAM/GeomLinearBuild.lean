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

public import Papers.arxiv_2403_09893.WordRAM.GeomFastBuild

import CslibFrontier.Tactic.Realize

/-!
# Word-RAM `O(n)`-Space 5-Sided Geometric Structure Builder & Primitives (`arXiv:2403.09893`, §5)

This module defines the `O(n)`-word workspace `Geom1Work`, representation invariant `Geom1Valid`,
`O(n log n)`-time / `O(n)`-space constructor `buildGeom1Prog`, packed 1-bit heap navigation
(`navigateHeap1Prog`), subtree-maximum evaluation (`subtreeVal1Prog`), and packed 1-bit heap
updates (`writeHeapBitProg`) for Section 5 (`main.tex:482–551`) of Zsuzsanna Lipták, Francesco
Masillo, and Gonzalo Navarro, *"BAT-LZ Out of Hell"* (`arXiv:2403.09893`).

Each Wavelet Matrix level `l ∈ [0, L]` stores `2^L` direction bits packed at `L = wmLevels n` bits
per word (`(L + 1) * (2^L / L + 1) ≤ 5 * n + 1` words across all levels), plus `n` words at the
bottom level (`wm.bDbot`) and `8 * L` scratch words (`bBuf`), for `≤ 24 * n` words total.

## Main definitions

* `Geom1Work`, `readHeapBit`, `Geom1Valid`: `O(n)`-word workspace descriptor and invariant.
* `buildGeom1Prog`, `BuildGeom1Safe`: `O(n log n)`-time, `O(n)`-space builder.
* `navigateHeap1Prog`, `subtreeVal1Prog`, `writeHeapBitProg`: 1-bit heap RMQ primitives.

## Main results

* `buildGeom1Prog_realizes`, `buildGeom1Prog_spec`: construction correctness and `≤ 24 * n` space.
* `navigateHeap1Prog_realizes`, `navigateHeap1Prog_subtree_spec`: `O(log n)` heap navigation.
* `subtreeVal1Prog_realizes`, `subtreeVal1Prog_spec`: `O(log n)` exact subtree-max evaluation.
* `writeHeapBitProg_realizes`, `writeHeapBitProg_spec`: `O(1)` packed bit set/clear primitive.
-/

public section

namespace Papers.arxiv_2403_09893

open Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.DataStructure
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

/-! ## Packed Bit-Clearing & Shift-Mask Lemmas -/

/-- `(w >>> r) &&& 1` equals `(w.testBit r).toNat`. -/
theorem nat_shiftRight_and_one_eq_testBit (w r : ℕ) :
    ((w >>> r) &&& 1) = (w.testBit r).toNat := by
  rw [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod, Nat.testBit_eq_decide_div_mod_eq]
  have hlt : (w / 2 ^ r) % 2 < 2 := Nat.mod_lt _ (by decide)
  by_cases h1 : (w / 2 ^ r) % 2 = 1
  · simp [h1]
  · have h0 : (w / 2 ^ r) % 2 = 0 := by omega
    simp [h0]

/-- Clearing a set bit `r` via subtraction `w - 2 ^ r` preserves all other bits and clears `r`. -/
theorem nat_sub_two_pow_testBit {w r : ℕ} (h : w.testBit r = true) :
    2 ^ r ≤ w ∧ ∀ k, (w - 2 ^ r).testBit k = if k = r then false else w.testBit k := by
  induction r generalizing w with
  | zero =>
    rw [Nat.testBit_zero] at h
    have hm : w % 2 = 1 := by simpa using h
    refine ⟨by omega, fun k => ?_⟩
    cases k with
    | zero =>
      simp only [↓reduceIte, Nat.pow_zero, Nat.testBit_zero]
      have : (w - 1) % 2 = 0 := by omega
      simp [this]
    | succ m =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.pow_zero,
        Nat.testBit_succ]
      congr 1; omega
  | succ r ih =>
    rw [Nat.testBit_succ] at h
    obtain ⟨hle, htb⟩ := ih h
    have hpow : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [Nat.pow_succ]; ring
    refine ⟨by omega, fun k => ?_⟩
    cases k with
    | zero =>
      simp only [Nat.zero_ne_add_one, ↓reduceIte, Nat.testBit_zero]
      have : (w - 2 ^ (r + 1)) % 2 = w % 2 := by omega
      simp [this]
    | succ m =>
      rw [Nat.testBit_succ, Nat.testBit_succ]
      have hdiv : (w - 2 ^ (r + 1)) / 2 = w / 2 - 2 ^ r := by omega
      rw [hdiv, htb m]
      by_cases hmr : m = r
      · subst hmr; simp
      · simp [hmr]

/-! ## `O(n)`-Space Workspace Descriptor and Invariant -/

/-- Word-RAM workspace for the `O(n)`-space, `O(log³ n)`-time 5-sided geometric structure. -/
@[ext]
structure Geom1Work where
  /-- Underlying `O(n)`-word packed Wavelet Matrix workspace (including `bDbot[0..n)`). -/
  wm : WMWork
  /-- Power-of-two leaf count `2 ^ wm.L`. -/
  powL : ℕ
  /-- Packed words per level for the 1-bit heap array (`powL / wm.L + 1`). -/
  wordsH : ℕ
  /-- Base address of `(wm.L + 1) * wordsH` packed 1-bit heap words. -/
  bH : ℕ
  /-- Base address of `8 * wm.L`-word scratch buffer for `wmDecompProg`. -/
  bBuf : ℕ
  deriving DecidableEq, Repr

/-- Faithful 15-word encoding of `Geom1Work`. -/
word_enc_structure encGeom1Work : Geom1Work where
  wm : encWMWork,
  powL : wordWords,
  wordsH : wordWords,
  bH : wordWords,
  bBuf : wordWords

/-- Registered `WordEncoding` for `Geom1Work`. -/
instance instWordEncodingGeom1Work : WordEncoding Geom1Work := ⟨15, encGeom1Work⟩

/-- Read bit `p` of the packed 1-bit heap array at Wavelet Matrix level `l`. -/
@[expose] def readHeapBit (g1 : Geom1Work) (mem : ℕ → ℕ) (l p : ℕ) : Bool :=
  (mem (g1.bH + (l * g1.wordsH + p / g1.wm.L))).testBit (p % g1.wm.L)

/-- Bit-extraction formula for `readHeapBit`. -/
theorem readHeapBit_eq_testBit (g1 : Geom1Work) (mem : ℕ → ℕ) (l p : ℕ) :
    readHeapBit g1 mem l p =
      (mem (g1.bH + (l * g1.wordsH + p / g1.wm.L))).testBit (p % g1.wm.L) := rfl

/-- Representation invariant for the `O(n)`-space geometric structure storing `S` and `D`. -/
structure Geom1Valid (g1 : Geom1Work) (S : List ℕ) (D : ℕ → ℕ) (s : Memory.State) : Prop where
  /-- Underlying Wavelet Matrix is valid. -/
  hWM : WMValid g1.wm S s
  /-- `powL = 2 ^ L`. -/
  hpowL : g1.powL = 2 ^ g1.wm.L
  /-- `wordsH = powL / L + 1`. -/
  hwordsH : g1.wordsH = g1.powL / g1.wm.L + 1
  /-- `bH` lies above `wm`. -/
  hbH : g1.wm.bDbot + g1.wm.n ≤ g1.bH
  /-- `bBuf` lies above `bH`. -/
  hbBuf : g1.bH + (g1.wm.L + 1) * g1.wordsH ≤ g1.bBuf
  /-- Frontier covers `bBuf`. -/
  hfr : g1.bBuf + 8 * g1.wm.L ≤ s.frontier
  /-- All active `D` values are bounded by `n`. -/
  hD_le : ∀ j < g1.wm.n, D j ≤ g1.wm.n
  /-- Bottom-level array `bDbot` stores `D[col]` for every bottom-level entry. -/
  hDbot : ∀ (pos : ℕ) (hpos : pos < g1.wm.n),
    s.mem (g1.wm.bDbot + pos) =
      D ((wmLevel g1.wm.L S g1.wm.L)[pos]'(by rw [length_wmLevel, hWM.hn_eq]; exact hpos)).1
  /-- Every packed 1-bit heap word fits in `L` bits. -/
  hH_lt : ∀ l ≤ g1.wm.L, ∀ q < g1.wordsH, s.mem (g1.bH + (l * g1.wordsH + q)) < 2 ^ g1.wm.L
  /-- Every level's packed 1-bit heap array satisfies `IsValidHeapBits`. -/
  hHeap : ∀ l ≤ g1.wm.L, IsValidHeapBits g1.wm.L (geomVal g1.wm.L S D l) (readHeapBit g1 s.mem l)

/-- `Geom1Valid` is preserved by any memory change disjoint from `[g1.wm.bPop, g1.bBuf)`. -/
theorem Geom1Valid.of_frame {g1 : Geom1Work} {S : List ℕ} {D : ℕ → ℕ} {s s' : Memory.State}
    (hv : Geom1Valid g1 S D s) (hfr : s.frontier ≤ s'.frontier)
    (hmem : ∀ a, g1.wm.bPop ≤ a → a < g1.bBuf → s'.mem a = s.mem a) :
    Geom1Valid g1 S D s' where
  hWM := hv.hWM.of_frame (by have := hv.hbH; have := hv.hbBuf; omega)
    fun a h1 h2 => hmem a h1 (by have := hv.hbH; have := hv.hbBuf; omega)
  hpowL := hv.hpowL
  hwordsH := hv.hwordsH
  hbH := hv.hbH
  hbBuf := hv.hbBuf
  hfr := le_trans hv.hfr hfr
  hD_le := hv.hD_le
  hDbot := fun pos hpos => by
    have := hv.hWM.hbB; have := hv.hWM.hbBR; have := hv.hWM.hbZ; have := hv.hWM.hbDbot
    have := hv.hbH; have := hv.hbBuf
    rw [hmem _ (by omega) (by omega)]
    exact hv.hDbot pos hpos
  hH_lt := fun l hl q hq => by
    have hmul : l * g1.wordsH + q < (g1.wm.L + 1) * g1.wordsH := by
      have h1 : (l + 1) * g1.wordsH ≤ (g1.wm.L + 1) * g1.wordsH :=
        Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.one_mul] at h1; omega
    have := hv.hWM.hbB; have := hv.hWM.hbBR; have := hv.hWM.hbZ; have := hv.hWM.hbDbot
    have := hv.hbH; have := hv.hbBuf
    rw [hmem _ (by omega) (by omega)]
    exact hv.hH_lt l hl q hq
  hHeap := fun l hl p hp1 hp2 => by
    have hq : p / g1.wm.L < g1.wordsH := by
      rw [hv.hwordsH, hv.hpowL]
      have := Nat.div_le_div_right (c := g1.wm.L) (le_of_lt hp2)
      omega
    have hmul : l * g1.wordsH + p / g1.wm.L < (g1.wm.L + 1) * g1.wordsH := by
      have h1 : (l + 1) * g1.wordsH ≤ (g1.wm.L + 1) * g1.wordsH :=
        Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.one_mul] at h1; omega
    have := hv.hWM.hbB; have := hv.hWM.hbBR; have := hv.hWM.hbZ; have := hv.hWM.hbDbot
    have := hv.hbH; have := hv.hbBuf; have hdiv0 : 0 ≤ p / g1.wm.L := Nat.zero_le _
    have hbit : readHeapBit g1 s'.mem l p = readHeapBit g1 s.mem l p := by
      unfold readHeapBit; rw [hmem _ (by omega) (by omega)]
    rw [hbit]
    exact hv.hHeap l hl p hp1 hp2

/-! ## `O(n log n)`-Time, `O(n)`-Space Construction (`buildGeom1Prog`) -/

private theorem isValidHeapBits_const_false (L : ℕ) (S : List ℕ) (c l : ℕ) :
    IsValidHeapBits L (geomVal L S (fun _ => c) l) (fun _ => false) := by
  intro p hp1 hp2
  simp only [Bool.false_eq_true, ↓reduceIte]
  obtain ⟨hc0, hc1, _, hspan⟩ := segSubtreeRange_children L p hp1 hp2
  have hdp : Nat.log 2 p < L := Nat.log_lt_of_lt_pow (by omega) hp2
  have hmid_pos : 0 < 2 ^ (L - Nat.log 2 p - 1) := Nat.two_pow_pos _
  set lo := (segSubtreeRange L p).1
  have hlo_in : (segSubtreeRange L (2 * p)).1 ≤ lo ∧ lo < (segSubtreeRange L (2 * p)).2 := by
    rw [hc0]; exact ⟨le_rfl, by omega⟩
  rw [segSubtreeMax_le_iff]
  intro pos hp1' hp2'
  rw [hc1] at hp1'
  have hle : geomVal L S (fun _ => c) l pos ≤ geomVal L S (fun _ => c) l lo := by
    rw [geomVal_const, geomVal_const]
    split_ifs <;> omega
  exact le_trans hle (le_segSubtreeMax L _ (2 * p) lo hlo_in.1 hlo_in.2)

private def allocGeom1Prog (x : WMArgs × ℕ) : Memory.Prog Geom1Work := do
  let wm ← buildWMProg x.1
  let powL := x.2
  let wordsH := powL / x.1.L + 1
  let totH := (x.1.L + 1) * wordsH
  let l2 := x.1.L + x.1.L
  let l4 := l2 + l2
  let bH ← Memory.allocDirty totH
  let bBuf ← Memory.allocDirty (l4 + l4)
  pure ⟨wm, powL, wordsH, bH, bBuf⟩

private abbrev AllocGeom1Safe (w : ℕ) (x : WMArgs × ℕ) (s : Memory.State) : Prop :=
  BuildWMSafe w x.1 s ∧ 0 < x.1.L ∧
  Fits w ((x.1.L + 1) * (x.2 / x.1.L + 1)) ∧ Fits w (8 * x.1.L)

private theorem allocGeom1Prog_realizes :
    Realizes .exact allocGeom1Prog (appendWords encWMArgs wordWords) encGeom1Work
      AllocGeom1Safe (fun _ _ => 0) := by
  unfold allocGeom1Prog
  realize [buildWMProg_realizes]
  all_goals
    rcases h with ⟨hWM, hLpos, htot, h8⟩
    first
    | assumption
    | exact Nat.ne_of_gt hLpos
    | exact htot.of_le (Nat.le_mul_of_pos_left _ (by omega))
    | exact h8.of_le (by omega)

/-- Build the `O(n)`-space, `O(log³ n)`-time 5-sided geometric structure for `S[0..n)`
with initial `D = fun _ => n` (`∞`). -/
def buildGeom1Prog (x : WMArgs × ℕ) : Memory.Prog Geom1Work := do
  let g1 ← allocGeom1Prog x
  let totH := (x.1.L + 1) * g1.wordsH
  let _ ← iterate fillConstStep (g1.bH, 0) totH 0
  pure g1

/-- Domain predicate for `buildGeom1Prog`. -/
def BuildGeom1Safe (w : ℕ) (x : WMArgs × ℕ) (s₀ : Memory.State) : Prop :=
  let g1 := (Memory.spec 0).clientResult s₀ (allocGeom1Prog x)
  let sA := (Memory.spec 0).clientState s₀ (allocGeom1Prog x)
  AllocGeom1Safe w x s₀ ∧ Fits w 0 ∧
  Fits w ((x.1.L + 1) * g1.wordsH) ∧
  iterationSafe fillConstStep FillConstSafe w (g1.bH, 0) ((x.1.L + 1) * g1.wordsH) 0 sA

/-- Word-RAM realization certificate for `buildGeom1Prog`
(`work = (L + 1) * (powL / L + 1) = O(n)`). -/
theorem buildGeom1Prog_realizes :
    Realizes .exact buildGeom1Prog (appendWords encWMArgs wordWords) encGeom1Work
      BuildGeom1Safe (fun x _ => (x.1.L + 1) * (x.2 / x.1.L + 1)) := by
  unfold buildGeom1Prog
  realize [allocGeom1Prog_realizes, fillConstStep_realizes]
  all_goals
    rcases h with ⟨hA, _h0, htot, h2⟩
    have hEqW : ((Memory.spec 0).clientResult s (allocGeom1Prog d)).wordsH = d.2 / d.1.L + 1 := by
      unfold allocGeom1Prog; simp only [clientResult_bind, clientResult_allocDirty,
        clientResult_pure]
    first
    | exact hA
    | exact htot
    | exact htot.of_le (Nat.le_mul_of_pos_right (d.1.L + 1)
        (by rw [hEqW]; exact Nat.succ_pos _ :
          0 < ((Memory.spec 0).clientResult s (allocGeom1Prog d)).wordsH))
    | (apply iterationSafe_map_wm (f := fun d' : (WMArgs × ℕ) × Geom1Work => (d'.2.bH, 0))
        fillConstStep FillConstSafe; exact h2)

/-- **End-to-end correctness and `O(n log n)`-time / `O(n)`-space complexity of
`buildGeom1Prog`:** constructs a valid `Geom1Work` for `S` with initial `D = fun _ => n`
in `≤ 24 * n` words of space. -/
theorem buildGeom1Prog_spec {w : ℕ} (args : WMArgs) (powL : ℕ) (S : List ℕ) (s₀ : Memory.State)
    (hn_eq : S.length = args.n) (hn_pos : 0 < args.n)
    (hL_eq : args.L = wmLevels args.n) (hh_eq : args.h = wmHalfBits args.L)
    (hpowH : args.powH = 2 ^ args.h) (hwordsB : args.wordsB = args.n / args.L + 1)
    (hpowL : powL = 2 ^ args.L)
    (hS_lt : ∀ y ∈ S, y < 2 ^ args.L)
    (hbS : args.bS + args.n ≤ s₀.frontier)
    (hS_mem : ∀ (i : ℕ) (hi : i < args.n), s₀.mem (args.bS + i) = S[i]'(by omega))
    (hfit_end : Fits w (s₀.frontier + 24 * args.n))
    (hfit_pow : Fits w (2 ^ args.L)) (hfit1 : Fits w 1) :
    let p := buildGeom1Prog (args, powL)
    let g1 := (Memory.spec 0).clientResult s₀ p
    let s' := (Memory.spec 0).clientState s₀ p
    BuildGeom1Safe w (args, powL) s₀ ∧
      (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ p) ∧
      memoryCost p s₀ ≤ 10 * args.n * (args.L + 1) + 12 * args.n + 20 ∧
      s'.frontier ≤ s₀.frontier + 24 * args.n ∧
      (∀ a < s₀.frontier, s'.mem a = s₀.mem a) ∧
      Geom1Valid g1 S (fun _ => args.n) s' ∧
      g1.wm.L = args.L ∧ g1.wm.bPop = s₀.frontier := by
  have hL_pos : 0 < args.L := by rw [hL_eq]; exact wmLevels_pos args.n
  have hL_le_n : args.L ≤ args.n := by rw [hL_eq]; exact wmLevels_le_self hn_pos
  have hn_le_pow : args.n ≤ powL := by rw [hpowL, hL_eq]; exact le_two_pow_wmLevels args.n
  have hpowL_le : powL ≤ 2 * args.n := by rw [hpowL, hL_eq]; exact two_pow_wmLevels_le hn_pos
  have hfit0 : Fits w 0 := hfit1.of_le (Nat.zero_le 1)
  have hfit_wm : Fits w (s₀.frontier + 10 * args.n) := hfit_end.of_le (by omega)
  obtain ⟨hsWM, hvWM, hmcWM, hfrWM, hpreWM, hvWM_v, hDbot_w, hwm_L, hpop_eq⟩ :=
    buildWMProg_spec (w := w) args S s₀ hn_eq hn_pos hL_eq hh_eq hpowH hwordsB hS_lt hbS hS_mem
      hfit_wm hfit_pow hfit1
  set wm := (Memory.spec 0).clientResult s₀ (buildWMProg args)
  set sW := (Memory.spec 0).clientState s₀ (buildWMProg args)
  have hwm_n : wm.n = args.n := by rw [← hvWM_v.hn_eq, hn_eq]
  have hs0_le_sW : s₀.frontier ≤ sW.frontier := by
    have := hvWM_v.hbB; have := hvWM_v.hbBR; have := hvWM_v.hbZ; have := hvWM_v.hbDbot
    have := hvWM_v.hfr; omega
  set wordsH := powL / args.L + 1
  set totH := (args.L + 1) * wordsH
  have htotH_le : totH ≤ 5 * args.n + 1 := by
    have hmul : args.L * (powL / args.L) ≤ powL := Nat.mul_div_le powL args.L
    have hdiv : powL / args.L ≤ powL := Nat.div_le_self powL args.L
    have hexp : totH = args.L * (powL / args.L) + powL / args.L + args.L + 1 := by
      dsimp only [totH, wordsH]; ring
    omega
  set bH := sW.frontier
  set bBuf := bH + totH
  set frA := bBuf + 8 * args.L
  have hfrA_le : frA ≤ s₀.frontier + 24 * args.n := by omega
  have hfit_frA : Fits w frA := hfit_end.of_le hfrA_le
  set g1 : Geom1Work := ⟨wm, powL, wordsH, bH, bBuf⟩
  let sA : Memory.State := ⟨sW.mem, frA⟩
  have halloc_res : (Memory.spec 0).clientResult s₀ (allocGeom1Prog (args, powL)) = g1 := by
    unfold allocGeom1Prog; simp only [clientResult_bind, clientResult_allocDirty, clientResult_pure]
    rfl
  have halloc_st : (Memory.spec 0).clientState s₀ (allocGeom1Prog (args, powL)) = sA := by
    unfold allocGeom1Prog
    rw [clientState_bind, clientState_bind, clientState_allocDirty, clientResult_allocDirty,
      clientState_bind, clientState_allocDirty, clientResult_allocDirty, clientState_pure]
    change Memory.State.mk sW.mem
      (sW.frontier + totH + (args.L + args.L + (args.L + args.L) +
        (args.L + args.L + (args.L + args.L)))) = sA
    dsimp only [sA, frA, bBuf, bH]
    congr 1; omega
  have halloc_vh : (Memory.spec w).ValidHistory s₀
      ((Memory.spec w).clientHistory s₀ (allocGeom1Prog (args, powL))) := by
    unfold allocGeom1Prog; dsimp only
    refine validHistory_bind_step hvWM ?_
    change (Memory.spec w).ValidHistory sW ((Memory.spec w).clientHistory sW
      (Memory.allocDirty totH >>= fun bH =>
        Memory.allocDirty (args.L + args.L + (args.L + args.L) +
          (args.L + args.L + (args.L + args.L))) >>= fun bBuf =>
        pure (⟨wm, powL, wordsH, bH, bBuf⟩ : Geom1Work)))
    refine validHistory_allocDirty_bind (hfit_frA.of_le (by omega)) ?_
    exact validHistory_allocDirty_bind (by dsimp only; exact hfit_frA.of_le (by omega))
      (validHistory_pure w _ _)
  have halloc_mc : memoryCost (allocGeom1Prog (args, powL)) s₀ ≤
      10 * args.n * (args.L + 1) + 12 := by
    unfold allocGeom1Prog; dsimp only
    rw [memoryCost_bind', memoryCost_bind', memoryCost_allocDirty, clientState_allocDirty,
      clientResult_allocDirty, memoryCost_bind', memoryCost_allocDirty, clientState_allocDirty,
      clientResult_allocDirty, memoryCost_pure]
    omega
  -- Fill `bH[0..totH)` with `0`
  have hbH_fr : bH + totH ≤ sA.frontier := by dsimp only [sA]; omega
  obtain ⟨hsH, hvH, hmcH, hfrH, hframeH, hH_fill⟩ :=
    fillConst_spec (w := w) bH 0 totH sA hbH_fr hfit_frA hfit0
  set s2 := (Memory.spec 0).clientState sA (iterate fillConstStep (bH, 0) totH 0)
  have hres_all : (Memory.spec 0).clientResult s₀ (buildGeom1Prog (args, powL)) = g1 := by
    unfold buildGeom1Prog; dsimp only; rw [clientResult_bind, halloc_res]
    simp only [clientResult_bind, clientResult_pure]
  have hst_all : (Memory.spec 0).clientState s₀ (buildGeom1Prog (args, powL)) = s2 := by
    unfold buildGeom1Prog; dsimp only
    rw [clientState_bind, halloc_st, halloc_res, clientState_bind, clientState_pure]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, by rw [hres_all]; exact hwm_L,
    by rw [hres_all]; exact hpop_eq⟩
  · dsimp only [BuildGeom1Safe, AllocGeom1Safe]
    rw [halloc_st, halloc_res]
    have htot_eq : (args.L + 1) * (powL / args.L + 1) = totH := rfl
    rw [htot_eq]
    exact ⟨⟨hsWM, hL_pos, hfit_frA.of_le (by omega), hfit_frA.of_le (by omega)⟩,
      hfit0, hfit_frA.of_le (by omega), hsH⟩
  · unfold buildGeom1Prog; dsimp only
    refine validHistory_bind_step halloc_vh ?_
    rw [halloc_st, halloc_res]
    exact validHistory_bind_step hvH (validHistory_pure w _ _)
  · unfold buildGeom1Prog; dsimp only
    rw [memoryCost_bind', halloc_st, halloc_res, memoryCost_bind', memoryCost_pure]
    change memoryCost (allocGeom1Prog (args, powL)) s₀ +
      (memoryCost (iterate fillConstStep (bH, 0) totH 0) sA + 0) ≤ _
    omega
  · rw [hst_all, hfrH]; exact hfrA_le
  · intro a ha
    rw [hst_all, hframeH a (by omega)]
    exact hpreWM a ha
  · rw [hres_all, hst_all]
    have hWM2 : WMValid wm S s2 :=
      hvWM_v.of_frame (by rw [hfrH]; dsimp only [sA]; omega) fun a h1 h2 => by
        have := hvWM_v.hfr
        rw [hframeH a (by omega)]
    have hH_zero : ∀ l ≤ wm.L, ∀ q < wordsH, s2.mem (bH + (l * wordsH + q)) = 0 := by
      intro l hl q hq
      have hmul : l * wordsH + q < totH := by
        have h1 : (l + 1) * wordsH ≤ (args.L + 1) * wordsH := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, Nat.one_mul] at h1; omega
      exact hH_fill _ hmul
    refine ⟨hWM2, by dsimp only [g1]; rw [hwm_L, hpowL], by dsimp only [g1]; rw [hwm_L],
      hvWM_v.hfr, by dsimp only [g1]; rw [hwm_L], by dsimp only [g1]; rw [hwm_L, hfrH],
      fun _ _ => by dsimp only [g1]; rw [hwm_n], fun pos hpos => ?_, fun l hl q hq => ?_,
      fun l hl => ?_⟩
    · have := hvWM_v.hfr
      dsimp only [g1] at hpos ⊢; rw [hwm_n] at hpos
      rw [hframeH _ (by omega)]
      exact hDbot_w pos hpos
    · rw [hH_zero l hl q hq]; exact Nat.two_pow_pos _
    · have hbit_false : ∀ p, 1 ≤ p → p < 2 ^ wm.L → readHeapBit g1 s2.mem l p = false := by
        intro p _ hp2
        unfold readHeapBit; dsimp only [g1]
        have hq : p / wm.L < wordsH := by
          rw [hwm_L]
          have := Nat.div_le_div_right (c := args.L)
            (le_of_lt (by rw [hwm_L] at hp2; exact hp2))
          dsimp only [wordsH]; rw [hpowL]; omega
        rw [hH_zero l hl _ hq]; exact Nat.zero_testBit _
      intro p hp1 hp2
      rw [hbit_false p hp1 hp2]
      exact isValidHeapBits_const_false wm.L S args.n l p hp1 hp2

/-! ## `O(log n)` 1-Bit Heap Navigation (`navigateHeap1Prog`) & Subtree-Max Evaluation -/

/-- One downward step along the packed 1-bit heap at level `l` (no-op once at a leaf `p ≥ powL`). -/
def navStep1Prog (x : (Geom1Work × ℕ) × ℕ) : Memory.Prog ℕ := do
  let g1 := x.1.1
  let l := x.1.2
  let p := x.2
  if p < g1.powL then
    let w ← Memory.read (g1.bH + (l * g1.wordsH + p / g1.wm.L))
    let bit := (w >>> (p % g1.wm.L)) &&& 1
    pure (p + p + bit)
  else
    pure p

/-- Domain predicate for `navStep1Prog`. -/
def NavStep1Safe (w : ℕ) (x : (Geom1Work × ℕ) × ℕ) (s : Memory.State) : Prop :=
  let g1 := x.1.1
  let l := x.1.2
  let p := x.2
  p < g1.powL →
    0 < g1.wm.L ∧ Fits w 1 ∧
    Fits w (g1.bH + (l * g1.wordsH + p / g1.wm.L)) ∧
    Fits w (p + p + ((s.mem (g1.bH + (l * g1.wordsH + p / g1.wm.L)) >>> (p % g1.wm.L)) &&& 1))

/-- Word-RAM realization certificate for `navStep1Prog` (`work = 0`). -/
theorem navStep1Prog_realizes :
    Realizes .exact navStep1Prog
      (appendWords (appendWords encGeom1Work wordWords) wordWords) wordWords
      NavStep1Safe (fun _ _ => 0) := by
  unfold navStep1Prog
  realize
  all_goals
    rcases h ‹_› with ⟨hL, h1, haddr, hnxt⟩
    first | exact Nat.ne_of_gt hL | exact h1 | exact haddr | exact hnxt

/-- `navStep1Prog` is read-only. -/
theorem clientState_navStep1Prog (x : (Geom1Work × ℕ) × ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (navStep1Prog x) = s := by
  unfold navStep1Prog; dsimp only; split_ifs <;> rfl

/-- Navigate down from heap node `node` at level `l` to its argmax leaf index `pos ∈ [0, 2^L)`
in `≤ L` memory reads (`O(log n)` time). -/
def navigateHeap1Prog (x : (Geom1Work × ℕ) × ℕ) : Memory.Prog ℕ := do
  let fin ← iterate navStep1Prog x.1 x.1.1.wm.L x.2
  pure (fin - x.1.1.powL)

/-- Domain predicate for `navigateHeap1Prog`. -/
def NavHeap1Safe (w : ℕ) (x : (Geom1Work × ℕ) × ℕ) (s : Memory.State) : Prop :=
  iterationSafe navStep1Prog NavStep1Safe w x.1 x.1.1.wm.L x.2 s ∧
  x.1.1.powL ≤ (Memory.spec 0).clientResult s (iterate navStep1Prog x.1 x.1.1.wm.L x.2)

/-- Word-RAM realization certificate for `navigateHeap1Prog` (`work = L`). -/
theorem navigateHeap1Prog_realizes :
    Realizes .exact navigateHeap1Prog
      (appendWords (appendWords encGeom1Work wordWords) wordWords) wordWords
      NavHeap1Safe (fun x _ => x.1.1.wm.L) := by
  unfold navigateHeap1Prog
  realize [navStep1Prog_realizes]
  all_goals
    rcases h with ⟨hit, hge⟩
    first
    | exact hge
    | exact (iterationWork_zero _ _ _ _ _).le
    | (apply iterationSafe_map_wm (f := fun d' : (Geom1Work × ℕ) × ℕ => d'.1)
        navStep1Prog NavStep1Safe; exact hit)

/-- `navigateHeap1Prog` is read-only. -/
theorem clientState_navigateHeap1Prog (x : (Geom1Work × ℕ) × ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (navigateHeap1Prog x) = s := by
  have hit : ∀ env n a t, (Memory.spec 0).clientState t (iterate navStep1Prog env n a) = t := by
    intro env n; induction n with
    | zero => intro _ _; rfl
    | succ n ih =>
      intro a t
      change (Memory.spec 0).clientState t (navStep1Prog (env, a) >>= iterate navStep1Prog env n) =
        t
      rw [clientState_bind, clientState_navStep1Prog, ih]
  unfold navigateHeap1Prog; dsimp only; rw [clientState_bind, hit, clientState_pure]

/-- **Localized 1-bit heap navigation correctness:** if every internal node inside the subtree of
`node` satisfies the 1-bit heap condition for `val`, then `navigateHeap1Prog ((g1, l), node)`
lands at a leaf `pos ∈ segSubtreeRange g1.wm.L node` with `val pos = segSubtreeMax g1.wm.L val node`
in `≤ L` memory reads. -/
theorem navigateHeap1Prog_subtree_spec {w : ℕ} (g1 : Geom1Work) (val : ℕ → ℕ) (s : Memory.State)
    {l node : ℕ} (hl : l ≤ g1.wm.L) (hL_pos : 0 < g1.wm.L)
    (hpowL : g1.powL = 2 ^ g1.wm.L) (hwordsH : g1.wordsH = g1.powL / g1.wm.L + 1)
    (hH_fr : g1.bH + (g1.wm.L + 1) * g1.wordsH ≤ s.frontier)
    (hn1 : 1 ≤ node) (hn2 : node < 2 * g1.powL)
    (hfit_fr : Fits w s.frontier) (hfit_2pow : Fits w (2 * g1.powL)) (hfit1 : Fits w 1)
    (hsub_valid : ∀ p, 1 ≤ p → p < g1.powL →
      (segSubtreeRange g1.wm.L node).1 ≤ (segSubtreeRange g1.wm.L p).1 →
      (segSubtreeRange g1.wm.L p).2 ≤ (segSubtreeRange g1.wm.L node).2 →
      if readHeapBit g1 s.mem l p then
        segSubtreeMax g1.wm.L val (2 * p) ≤ segSubtreeMax g1.wm.L val (2 * p + 1)
      else
        segSubtreeMax g1.wm.L val (2 * p + 1) ≤ segSubtreeMax g1.wm.L val (2 * p)) :
    let p := navigateHeap1Prog ((g1, l), node)
    let pos := (Memory.spec 0).clientResult s p
    NavHeap1Safe w ((g1, l), node) s ∧
      (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s p) ∧
      memoryCost p s ≤ g1.wm.L ∧
      (Memory.spec 0).clientState s p = s ∧
      (segSubtreeRange g1.wm.L node).1 ≤ pos ∧ pos < (segSubtreeRange g1.wm.L node).2 ∧
      val pos = segSubtreeMax g1.wm.L val node := by
  let Inv : ℕ → ℕ → Memory.State → Prop := fun rem p t =>
    t = s ∧ 1 ≤ p ∧ p < 2 * g1.powL ∧
    g1.wm.L - Nat.log 2 p ≤ rem ∧
    (segSubtreeRange g1.wm.L node).1 ≤ (segSubtreeRange g1.wm.L p).1 ∧
    (segSubtreeRange g1.wm.L p).2 ≤ (segSubtreeRange g1.wm.L node).2 ∧
    segSubtreeMax g1.wm.L val p = segSubtreeMax g1.wm.L val node
  have hstep : ∀ rem p t, Inv (rem + 1) p t →
      NavStep1Safe w ((g1, l), p) t ∧
      (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t (navStep1Prog ((g1, l), p))) ∧
      Inv rem ((Memory.spec 0).clientResult t (navStep1Prog ((g1, l), p)))
              ((Memory.spec 0).clientState t (navStep1Prog ((g1, l), p))) := by
    intro rem p t ⟨ht, hp1, hp2, hrem, hr1, hr2, hmax⟩
    rcases ht.symm with rfl
    by_cases hlt : p < g1.powL
    · have hq : p / g1.wm.L < g1.wordsH := by
        rw [hwordsH]; have := Nat.div_le_div_right (c := g1.wm.L) (le_of_lt hlt); omega
      have hmul : l * g1.wordsH + p / g1.wm.L < (g1.wm.L + 1) * g1.wordsH := by
        have h1 : (l + 1) * g1.wordsH ≤ (g1.wm.L + 1) * g1.wordsH :=
          Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, Nat.one_mul] at h1; omega
      have haddr_fr : g1.bH + (l * g1.wordsH + p / g1.wm.L) < s.frontier := by omega
      have hbit_eq : ((s.mem (g1.bH + (l * g1.wordsH + p / g1.wm.L)) >>> (p % g1.wm.L)) &&& 1) =
          (readHeapBit g1 s.mem l p).toNat :=
        nat_shiftRight_and_one_eq_testBit _ _
      set b := readHeapBit g1 s.mem l p
      have hb_le1 : b.toNat ≤ 1 := by cases b <;> decide
      set nxt := 2 * p + b.toNat
      have hnxt_eq : p + p + ((s.mem (g1.bH + (l * g1.wordsH + p / g1.wm.L)) >>>
          (p % g1.wm.L)) &&& 1) = nxt := by rw [hbit_eq]; dsimp only [nxt]; omega
      have hdp : Nat.log 2 p < g1.wm.L := Nat.log_lt_of_lt_pow (by omega) (by omega)
      have hlog_nxt : Nat.log 2 nxt = Nat.log 2 p + 1 := by
        dsimp only [nxt]; cases b
        · simp only [Bool.toNat_false, Nat.add_zero]
          rw [Nat.mul_comm, Nat.log_mul_base (by decide) (by omega)]
        · simp only [Bool.toNat_true]
          apply le_antisymm
          · apply Nat.lt_succ_iff.mp; apply Nat.log_lt_of_lt_pow (by omega)
            have := Nat.lt_pow_succ_log_self (b := 2) (by decide) p; rw [Nat.pow_succ]; omega
          · apply Nat.le_log_of_pow_le (by decide)
            have := Nat.pow_log_le_self 2 (by omega : p ≠ 0); rw [Nat.pow_succ]; omega
      obtain ⟨hc0, hc1, _, hspan⟩ := segSubtreeRange_children g1.wm.L p hp1 (by omega)
      have hpow_le : 2 ^ (g1.wm.L - Nat.log 2 p - 1) ≤ 2 ^ (g1.wm.L - Nat.log 2 p) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have hv_p := hsub_valid p hp1 hlt hr1 hr2
      have hint := segSubtreeMax_internal g1.wm.L val hp1 (by omega)
      have hres : (Memory.spec 0).clientResult s (navStep1Prog ((g1, l), p)) = nxt := by
        unfold navStep1Prog; dsimp only
        rw [ite_eq_left hlt, clientResult_bind, clientState_read, clientResult_read,
          clientResult_pure, hnxt_eq]
      refine ⟨fun _ => ⟨hL_pos, hfit1, hfit_fr.of_le (le_of_lt haddr_fr),
        hfit_2pow.of_le (by rw [hnxt_eq]; dsimp only [nxt]; omega)⟩, ?_, ?_⟩
      · unfold navStep1Prog; dsimp only; rw [ite_eq_left hlt]
        exact validHistory_read_bind haddr_fr (validHistory_pure w _ _)
      · rw [clientState_navStep1Prog, hres]; dsimp only [Inv]
        refine ⟨rfl, by omega, by omega, by rw [hlog_nxt]; omega, ?_, ?_, ?_⟩
        · cases hb : b
          · dsimp only [nxt]; rw [hb]; simp only [Bool.toNat_false, Nat.add_zero, hc0]; exact hr1
          · dsimp only [nxt]; rw [hb]; simp only [Bool.toNat_true, hc1]
            exact le_trans hr1 (Nat.le_add_right _ _)
        · cases hb : b
          · dsimp only [nxt]; rw [hb]; simp only [Bool.toNat_false, Nat.add_zero, hc0]; omega
          · dsimp only [nxt]; rw [hb]; simp only [Bool.toNat_true, hc1]; exact hr2
        · cases hb : b
          · dsimp only [nxt]; rw [hb]; simp only [Bool.toNat_false, Nat.add_zero]
            dsimp only [b] at hb; rw [hb] at hv_p
            rw [← hmax, hint, max_eq_left hv_p]
          · dsimp only [nxt]; rw [hb]; simp only [Bool.toNat_true]
            dsimp only [b] at hb; rw [hb] at hv_p
            rw [← hmax, hint, max_eq_right hv_p]
    · have hres : (Memory.spec 0).clientResult s (navStep1Prog ((g1, l), p)) = p := by
        unfold navStep1Prog; dsimp only; rw [ite_eq_right hlt, clientResult_pure]
      have hlogp : Nat.log 2 p = g1.wm.L := le_antisymm
        (Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by omega) (by rw [Nat.pow_succ]; omega)))
        (Nat.le_log_of_pow_le (by decide) (by omega))
      refine ⟨fun h => absurd h hlt,
        by unfold navStep1Prog; dsimp only; rw [ite_eq_right hlt]; exact validHistory_pure w _ _,
          ?_⟩
      rw [clientState_navStep1Prog, hres]; dsimp only [Inv]
      exact ⟨rfl, hp1, hp2, by rw [hlogp]; omega, hr1, hr2, hmax⟩
  have hinit : Inv g1.wm.L node s := ⟨rfl, hn1, hn2, Nat.sub_le _ _, le_rfl, le_rfl, rfl⟩
  have hs_it := iterationSafe_of_stepInv navStep1Prog NavStep1Safe w (g1, l) Inv
    (fun rem p t hI => let h := hstep rem p t hI; ⟨h.1, h.2.2⟩) hinit
  have hv_it := validHistory_iterate_wm navStep1Prog w (g1, l) Inv
    (fun rem p t hI => (hstep rem p t hI).2) g1.wm.L node s hinit
  have hmc_it : memoryCost (iterate navStep1Prog (g1, l) g1.wm.L node) s ≤ g1.wm.L := by
    have h := memoryCost_iterate_le_of navStep1Prog 1 (g1, l) (fun p t => by
      unfold navStep1Prog; dsimp only
      exact memoryCost_ite_le
        (memoryCost_read_bind_le (k := 0) fun _ _ => (memoryCost_pure _ _).le)
        (by rw [memoryCost_pure]; decide)) g1.wm.L node s
    omega
  obtain ⟨_, hp1F, hp2F, hremF, hr1F, hr2F, hmaxF⟩ :=
    iterate_invariant_of navStep1Prog (g1, l) Inv
      (fun rem p t hI => (hstep rem p t hI).2.2) hinit
  set fin := (Memory.spec 0).clientResult s (iterate navStep1Prog (g1, l) g1.wm.L node)
  have hfin_ge : g1.powL ≤ fin := by
    by_contra hlt
    have hlog : Nat.log 2 fin < g1.wm.L := Nat.log_lt_of_lt_pow (by omega) (by omega)
    omega
  have hpos_lt : fin - g1.powL < 2 ^ g1.wm.L := by omega
  have hfin_eq : fin = 2 ^ g1.wm.L + (fin - g1.powL) := by omega
  have hres_all : (Memory.spec 0).clientResult s (navigateHeap1Prog ((g1, l), node)) =
      fin - g1.powL := by
    unfold navigateHeap1Prog; dsimp only; rw [clientResult_bind, clientResult_pure]
  refine ⟨⟨hs_it, hfin_ge⟩, ?_, ?_, clientState_navigateHeap1Prog _ _, ?_, ?_, ?_⟩
  · unfold navigateHeap1Prog; dsimp only
    exact validHistory_bind_step hv_it (validHistory_pure w _ _)
  · unfold navigateHeap1Prog; dsimp only; rw [memoryCost_bind', memoryCost_pure, Nat.add_zero]
    exact hmc_it
  · rw [hres_all]; rw [hfin_eq, segSubtreeRange_leaf g1.wm.L _ hpos_lt] at hr1F; exact hr1F
  · rw [hres_all]; rw [hfin_eq, segSubtreeRange_leaf g1.wm.L _ hpos_lt] at hr2F; omega
  · rw [hres_all]; rw [hfin_eq, segSubtreeMax_leaf g1.wm.L val hpos_lt] at hmaxF; exact hmaxF

/-- Evaluate `segSubtreeMax` of heap node `node` at level `l` in `≤ 7 * L + 1` memory reads
(`O(log n)` time) by navigating `bH`, tracking down `wm`, and reading `bDbot`. -/
def subtreeVal1Prog (x : (Geom1Work × ℕ) × ℕ) : Memory.Prog ℕ := do
  let g1 := x.1.1
  let l := x.1.2
  let pos ← navigateHeap1Prog x
  if pos < g1.wm.n then
    let tr ← wmTrackDownProg (g1.wm, (l, pos))
    let d ← Memory.read (g1.wm.bDbot + tr.1)
    pure (d + 1)
  else
    pure 0

/-- Domain predicate for `subtreeVal1Prog`. -/
def SubtreeVal1Safe (w : ℕ) (x : (Geom1Work × ℕ) × ℕ) (s : Memory.State) : Prop :=
  let g1 := x.1.1
  let l := x.1.2
  let pos := (Memory.spec 0).clientResult s (navigateHeap1Prog x)
  let tr := (Memory.spec 0).clientResult s (wmTrackDownProg (g1.wm, (l, pos)))
  NavHeap1Safe w x s ∧ Fits w 0 ∧
  (pos < g1.wm.n →
    WMTrackDownSafe w (g1.wm, (l, pos)) s ∧
    Fits w (g1.wm.bDbot + tr.1) ∧
    Fits w (s.mem (g1.wm.bDbot + tr.1) + 1))

/-- Word-RAM realization certificate for `subtreeVal1Prog` (`work = L`). -/
theorem subtreeVal1Prog_realizes :
    Realizes .exact subtreeVal1Prog
      (appendWords (appendWords encGeom1Work wordWords) wordWords) wordWords
      SubtreeVal1Safe (fun x _ => x.1.1.wm.L) := by
  unfold subtreeVal1Prog
  realize [navigateHeap1Prog_realizes, wmTrackDownProg_realizes]
  all_goals
    rcases h with ⟨hN, _h0, hlt⟩
    try rw [clientState_navigateHeap1Prog] at *
    try rw [clientState_wmTrackDownProg] at *
    first
    | exact hN
    | exact (hlt ‹_›).1
    | exact (hlt ‹_›).2.1
    | exact (hlt ‹_›).2.2

/-- `subtreeVal1Prog` is read-only. -/
theorem clientState_subtreeVal1Prog (x : (Geom1Work × ℕ) × ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (subtreeVal1Prog x) = s := by
  unfold subtreeVal1Prog; dsimp only
  rw [clientState_bind, clientState_navigateHeap1Prog]
  split_ifs
  · rw [clientState_bind, clientState_wmTrackDownProg, clientState_bind, clientState_read,
      clientState_pure]
  · rfl

/-- **Localized exactness and `O(log n)` cost of `subtreeVal1Prog`:** under the local subtree
1-bit heap condition for `geomVal L S D l`, `subtreeVal1Prog ((g1, l), node)` returns the exact
value `segSubtreeMax g1.wm.L (geomVal g1.wm.L S D l) node` in `≤ 7 * L + 1` memory reads. -/
theorem subtreeVal1Prog_spec {w : ℕ} (g1 : Geom1Work) (S : List ℕ) (D : ℕ → ℕ) (s : Memory.State)
    {l node : ℕ} (hl : l ≤ g1.wm.L)
    (hWM : WMValid g1.wm S s) (hpowL : g1.powL = 2 ^ g1.wm.L)
    (hwordsH : g1.wordsH = g1.powL / g1.wm.L + 1)
    (hH_fr : g1.bH + (g1.wm.L + 1) * g1.wordsH ≤ s.frontier)
    (hD_le : ∀ j < g1.wm.n, D j ≤ g1.wm.n)
    (hDbot : ∀ (pos : ℕ) (hpos : pos < g1.wm.n),
      s.mem (g1.wm.bDbot + pos) =
        D ((wmLevel g1.wm.L S g1.wm.L)[pos]'(by rw [length_wmLevel, hWM.hn_eq]; exact hpos)).1)
    (hn1 : 1 ≤ node) (hn2 : node < 2 * g1.powL)
    (hfit_fr : Fits w s.frontier) (hfit_2pow : Fits w (2 * g1.powL))
    (hfit_n1 : Fits w (g1.wm.n + 1)) (hfit1 : Fits w 1)
    (hsub_valid : ∀ p, 1 ≤ p → p < g1.powL →
      (segSubtreeRange g1.wm.L node).1 ≤ (segSubtreeRange g1.wm.L p).1 →
      (segSubtreeRange g1.wm.L p).2 ≤ (segSubtreeRange g1.wm.L node).2 →
      if readHeapBit g1 s.mem l p then
        segSubtreeMax g1.wm.L (geomVal g1.wm.L S D l) (2 * p) ≤
          segSubtreeMax g1.wm.L (geomVal g1.wm.L S D l) (2 * p + 1)
      else
        segSubtreeMax g1.wm.L (geomVal g1.wm.L S D l) (2 * p + 1) ≤
          segSubtreeMax g1.wm.L (geomVal g1.wm.L S D l) (2 * p)) :
    let p := subtreeVal1Prog ((g1, l), node)
    SubtreeVal1Safe w ((g1, l), node) s ∧
      (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s p) ∧
      memoryCost p s ≤ 7 * g1.wm.L + 1 ∧
      (Memory.spec 0).clientState s p = s ∧
      (Memory.spec 0).clientResult s p = segSubtreeMax g1.wm.L (geomVal g1.wm.L S D l) node := by
  have hfit0 : Fits w 0 := hfit1.of_le (Nat.zero_le 1)
  have hfit_pow : Fits w (2 ^ g1.wm.L) := hfit_2pow.of_le (by omega)
  obtain ⟨hsN, hvN, hmcN, hstN, _, _, hvalN⟩ :=
    navigateHeap1Prog_subtree_spec (w := w) g1 (geomVal g1.wm.L S D l) s hl hWM.hL_pos hpowL
      hwordsH hH_fr hn1 hn2 hfit_fr hfit_2pow hfit1 hsub_valid
  set pos := (Memory.spec 0).clientResult s (navigateHeap1Prog ((g1, l), node))
  have hlt_case : pos < g1.wm.n →
      WMTrackDownSafe w (g1.wm, (l, pos)) s ∧
      (Memory.spec w).ValidHistory s
        ((Memory.spec w).clientHistory s (wmTrackDownProg (g1.wm, (l, pos)))) ∧
      memoryCost (wmTrackDownProg (g1.wm, (l, pos))) s ≤ 6 * g1.wm.L ∧
      let tr := (Memory.spec 0).clientResult s (wmTrackDownProg (g1.wm, (l, pos)))
      g1.wm.bDbot + tr.1 < s.frontier ∧
      s.mem (g1.wm.bDbot + tr.1) + 1 = geomVal g1.wm.L S D l pos ∧
      s.mem (g1.wm.bDbot + tr.1) + 1 ≤ g1.wm.n + 1 := by
    intro hpos
    obtain ⟨hsT, hvT, hmcT, _, hresT⟩ :=
      wmTrackDownProg_spec g1.wm S s hWM hl hpos hfit_fr hfit_pow hfit1
    obtain ⟨hbot_lt, hget_bot, _⟩ := wmTrackDown_spec g1.wm.L S hl (by rw [hWM.hn_eq]; exact hpos)
    have hbot_n : (wmTrackDown g1.wm.L S l pos).1 < g1.wm.n := by rw [← hWM.hn_eq]; exact hbot_lt
    have hdbot_eq : s.mem (g1.wm.bDbot + (wmTrackDown g1.wm.L S l pos).1) =
        D ((wmLevel g1.wm.L S l)[pos]'(by rw [length_wmLevel, hWM.hn_eq]; exact hpos)).1 := by
      rw [hDbot _ hbot_n]; congr 1; exact congrArg Prod.fst hget_bot
    have hcol_lt : ((wmLevel g1.wm.L S l)[pos]'(by rw [length_wmLevel, hWM.hn_eq]; exact hpos)).1 <
        g1.wm.n := by
      have hmem := List.getElem_mem (l := wmLevel g1.wm.L S l) (n := pos)
        (by rw [length_wmLevel, hWM.hn_eq]; exact hpos)
      have hmem0 := (wmLevel_perm g1.wm.L S l).mem_iff.mp hmem
      have hlt0 := List.mem_range.mp (List.of_mem_zip hmem0).1
      exact lt_of_lt_of_eq hlt0 hWM.hn_eq
    have hpos_S : pos < S.length := by rw [hWM.hn_eq]; exact hpos
    have hgv : geomVal g1.wm.L S D l pos =
        D ((wmLevel g1.wm.L S l)[pos]'(by rw [length_wmLevel]; exact hpos_S)).1 + 1 :=
      geomVal_of_lt hpos_S
    have hfr_db : g1.wm.bDbot + (wmTrackDown g1.wm.L S l pos).1 < s.frontier := by
      have := hWM.hfr; omega
    refine ⟨hsT, hvT, by omega, by rw [hresT]; exact hfr_db, by rw [hresT, hdbot_eq, hgv], ?_⟩
    rw [hresT, hdbot_eq]; have := hD_le _ hcol_lt; omega
  refine ⟨⟨hsN, hfit0, fun hpos => ?_⟩, ?_, ?_, clientState_subtreeVal1Prog _ _, ?_⟩
  · dsimp only
    obtain ⟨hsT, _, _, hfr_db, _, hd_le⟩ := hlt_case hpos
    exact ⟨hsT, hfit_fr.of_le (le_of_lt hfr_db), hfit_n1.of_le hd_le⟩
  · unfold subtreeVal1Prog; dsimp only
    refine validHistory_bind_step hvN ?_; rw [hstN]
    refine validHistory_ite (fun hpos => ?_) (fun _ => validHistory_pure w _ _)
    have h := hlt_case hpos
    refine validHistory_bind_step h.2.1 ?_
    rw [clientState_wmTrackDownProg]
    exact validHistory_read_bind h.2.2.2.1 (validHistory_pure w _ _)
  · unfold subtreeVal1Prog; dsimp only
    rw [memoryCost_bind', hstN]
    have htail : memoryCost
        (if pos < g1.wm.n then do
          let tr ← wmTrackDownProg (g1.wm, (l, pos))
          let d ← Memory.read (g1.wm.bDbot + tr.1)
          pure (d + 1)
         else pure 0) s ≤ 6 * g1.wm.L + 1 := by
      split_ifs with hpos
      · rw [memoryCost_bind', clientState_wmTrackDownProg, memoryCost_bind', memoryCost_read,
          memoryCost_pure]
        have := (hlt_case hpos).2.2.1; omega
      · rw [memoryCost_pure]; omega
    exact le_trans (Nat.add_le_add hmcN htail) (by omega)
  · unfold subtreeVal1Prog; dsimp only
    rw [clientResult_bind, hstN]
    split_ifs with hpos
    · rw [clientResult_bind, clientState_wmTrackDownProg, clientResult_bind, clientState_read,
        clientResult_read, clientResult_pure]
      rw [(hlt_case hpos).2.2.2.2.1, hvalN]
    · rw [clientResult_pure, ← hvalN, geomVal_of_ge (by rw [hWM.hn_eq]; omega)]

/-! ## `O(1)` Packed 1-Bit Heap Update Primitive (`writeHeapBitProg`) -/

/-- Set or clear bit `p` of the packed 1-bit heap at level `l` to `bit ∈ {0, 1}` in `≤ 2` memory
operations (`O(1)` time). -/
def writeHeapBitProg (x : (Geom1Work × ℕ) × (ℕ × ℕ)) : Memory.Prog ℕ := do
  let g1 := x.1.1
  let l := x.1.2
  let p := x.2.1
  let bit := x.2.2
  let addr := g1.bH + (l * g1.wordsH + p / g1.wm.L)
  let r := p % g1.wm.L
  let w ← Memory.read addr
  let mask := 1 <<< r
  if bit = 1 then
    Memory.write addr (w ||| mask)
    pure 0
  else
    if ((w >>> r) &&& 1) = 1 then
      Memory.write addr (w - mask)
      pure 0
    else
      pure 0

/-- Domain predicate for `writeHeapBitProg`. -/
def WriteHeapBitSafe (w : ℕ) (x : (Geom1Work × ℕ) × (ℕ × ℕ)) (s : Memory.State) : Prop :=
  let g1 := x.1.1
  let l := x.1.2
  let p := x.2.1
  let bit := x.2.2
  let addr := g1.bH + (l * g1.wordsH + p / g1.wm.L)
  let r := p % g1.wm.L
  0 < g1.wm.L ∧ Fits w 0 ∧ Fits w 1 ∧ Fits w addr ∧ Fits w (1 <<< r) ∧
  Fits w (s.mem addr ||| (1 <<< r)) ∧
  (bit ≠ 1 → ((s.mem addr >>> r) &&& 1) = 1 → 1 <<< r ≤ s.mem addr)

/-- Word-RAM realization certificate for `writeHeapBitProg` (`work = 0`). -/
theorem writeHeapBitProg_realizes :
    Realizes .exact writeHeapBitProg
      (appendWords (appendWords encGeom1Work wordWords) (appendWords wordWords wordWords))
      wordWords WriteHeapBitSafe (fun _ _ => 0) := by
  unfold writeHeapBitProg
  realize
  all_goals
    rcases h with ⟨hL, _h0, h1, haddr, _hmask, hor, hsub⟩
    first | exact Nat.ne_of_gt hL | exact h1 | exact haddr | exact hor | exact hsub ‹_› ‹_›

/-- Correctness and `≤ 2` memory cost of `writeHeapBitProg`. -/
theorem writeHeapBitProg_spec {w : ℕ} (g1 : Geom1Work) (s : Memory.State)
    {l p : ℕ} {bit : Bool} (hl : l ≤ g1.wm.L) (hL_pos : 0 < g1.wm.L)
    (_hpowL : g1.powL = 2 ^ g1.wm.L) (hwordsH : g1.wordsH = g1.powL / g1.wm.L + 1)
    (hH_fr : g1.bH + (g1.wm.L + 1) * g1.wordsH ≤ s.frontier)
    (hp_lt : p < g1.powL)
    (hw_lt : s.mem (g1.bH + (l * g1.wordsH + p / g1.wm.L)) < 2 ^ g1.wm.L)
    (hfit_fr : Fits w s.frontier) (hfit_pow : Fits w (2 ^ g1.wm.L)) (hfit1 : Fits w 1) :
    let prog := writeHeapBitProg ((g1, l), (p, bit.toNat))
    let s' := (Memory.spec 0).clientState s prog
    let addr := g1.bH + (l * g1.wordsH + p / g1.wm.L)
    WriteHeapBitSafe w ((g1, l), (p, bit.toNat)) s ∧
      (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
      memoryCost prog s ≤ 2 ∧
      s'.frontier = s.frontier ∧
      (∀ a, a ≠ addr → s'.mem a = s.mem a) ∧
      s'.mem addr < 2 ^ g1.wm.L ∧
      (∀ q < g1.powL,
        readHeapBit g1 s'.mem l q = if q = p then bit else readHeapBit g1 s.mem l q) := by
  have hfit0 : Fits w 0 := hfit1.of_le (Nat.zero_le 1)
  have hq_lt : p / g1.wm.L < g1.wordsH := by
    rw [hwordsH]; have := Nat.div_le_div_right (c := g1.wm.L) (le_of_lt hp_lt); omega
  have hmul : l * g1.wordsH + p / g1.wm.L < (g1.wm.L + 1) * g1.wordsH := by
    have h1 : (l + 1) * g1.wordsH ≤ (g1.wm.L + 1) * g1.wordsH :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  set addr := g1.bH + (l * g1.wordsH + p / g1.wm.L)
  set r := p % g1.wm.L
  have haddr_fr : addr < s.frontier := by omega
  have hr_lt : r < g1.wm.L := Nat.mod_lt p hL_pos
  have hmask_eq : 1 <<< r = 2 ^ r := by rw [Nat.shiftLeft_eq, Nat.one_mul]
  have hmask_lt : 1 <<< r < 2 ^ g1.wm.L := by
    rw [hmask_eq]; exact Nat.pow_lt_pow_right (by decide) hr_lt
  have hsub_le : ((s.mem addr >>> r) &&& 1) = 1 → 1 <<< r ≤ s.mem addr := fun h1 => by
    rw [nat_shiftRight_and_one_eq_testBit] at h1
    have htb : (s.mem addr).testBit r = true := by
      cases h : (s.mem addr).testBit r <;> simp [h] at h1 ⊢
    rw [hmask_eq]; exact (nat_sub_two_pow_testBit htb).1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [WriteHeapBitSafe]
    exact ⟨hL_pos, hfit0, hfit1, hfit_fr.of_le (by omega), hfit_pow.of_le (le_of_lt hmask_lt),
      hfit_pow.of_le (le_of_lt (nat_or_shift_one_lt hw_lt hr_lt)), fun _ h1 => hsub_le h1⟩
  · unfold writeHeapBitProg; dsimp only
    refine validHistory_read_bind haddr_fr ?_
    exact validHistory_ite
      (fun _ => validHistory_write_bind haddr_fr
        (hfit_pow.of_le (le_of_lt (nat_or_shift_one_lt hw_lt hr_lt))) (validHistory_pure w _ _))
      (fun _ => validHistory_ite
        (fun h1 => validHistory_write_bind haddr_fr
          (hfit_pow.of_le (le_trans (Nat.sub_le _ _) (le_of_lt hw_lt))) (validHistory_pure w _ _))
        (fun _ => validHistory_pure w _ _))
  · unfold writeHeapBitProg; dsimp only
    exact memoryCost_read_bind_le (k := 1) fun _ _ =>
      memoryCost_ite_le
        (memoryCost_write_bind_le (k := 0) fun _ _ => (memoryCost_pure _ _).le)
        (memoryCost_ite_le
          (memoryCost_write_bind_le (k := 0) fun _ _ => (memoryCost_pure _ _).le)
          (by rw [memoryCost_pure]; decide))
  · unfold writeHeapBitProg; dsimp only
    rw [clientState_bind, clientState_read, clientResult_read]
    split_ifs <;> rfl
  · intro a ha
    unfold writeHeapBitProg; dsimp only
    rw [clientState_bind, clientState_read, clientResult_read]
    split_ifs
    · rw [clientState_bind, clientState_write, clientState_pure]; dsimp only
      exact Function.update_of_ne ha _ _
    · rw [clientState_bind, clientState_write, clientState_pure]; dsimp only
      exact Function.update_of_ne ha _ _
    · rfl
  · unfold writeHeapBitProg; dsimp only
    rw [clientState_bind, clientState_read, clientResult_read]
    split_ifs
    · rw [clientState_bind, clientState_write, clientState_pure]; dsimp only
      rw [Function.update_self]; exact nat_or_shift_one_lt hw_lt hr_lt
    · rw [clientState_bind, clientState_write, clientState_pure]; dsimp only
      rw [Function.update_self]; exact lt_of_le_of_lt (Nat.sub_le _ _) hw_lt
    · exact hw_lt
  · intro q _
    unfold readHeapBit writeHeapBitProg; dsimp only
    rw [clientState_bind, clientState_read, clientResult_read]
    by_cases hdiv : q / g1.wm.L = p / g1.wm.L
    · have hsame : g1.bH + (l * g1.wordsH + q / g1.wm.L) = addr := by rw [hdiv]
      rw [hsame]
      have hqp_iff : q = p ↔ q % g1.wm.L = r := by
        constructor
        · intro h; subst h; rfl
        · intro hm
          have h1 := (Nat.div_add_mod q g1.wm.L).symm
          have h2 := (Nat.div_add_mod p g1.wm.L).symm
          have hmul_eq : g1.wm.L * (q / g1.wm.L) = g1.wm.L * (p / g1.wm.L) := by rw [hdiv]
          dsimp only [r] at hm; omega
      cases bit
      · rw [ite_eq_right (by decide : ¬(Bool.toNat false = 1))]
        by_cases hset : ((s.mem addr >>> r) &&& 1) = 1
        · rw [ite_eq_left hset, clientState_bind, clientState_write, clientState_pure]
          dsimp only; rw [Function.update_self]
          have htb : (s.mem addr).testBit r = true := by
            rw [nat_shiftRight_and_one_eq_testBit] at hset
            cases h : (s.mem addr).testBit r <;> simp [h] at hset ⊢
          rw [hmask_eq, (nat_sub_two_pow_testBit htb).2 (q % g1.wm.L)]
          by_cases hqp : q = p
          · rw [ite_eq_left hqp, ite_eq_left (hqp_iff.mp hqp)]
          · rw [ite_eq_right hqp, ite_eq_right (mt hqp_iff.mpr hqp)]
        · rw [ite_eq_right hset, clientState_pure]
          have htb : (s.mem addr).testBit r = false := by
            rw [nat_shiftRight_and_one_eq_testBit] at hset
            cases h : (s.mem addr).testBit r <;> simp [h] at hset ⊢
          by_cases hqp : q = p
          · rw [ite_eq_left hqp, hqp_iff.mp hqp, htb]
          · rw [ite_eq_right hqp]
      · rw [ite_eq_left (by decide : Bool.toNat true = 1), clientState_bind, clientState_write,
          clientState_pure]
        dsimp only; rw [Function.update_self, nat_or_shift_one_testBit]
        by_cases hqp : q = p
        · rw [ite_eq_left hqp, hqp_iff.mp hqp]; simp [r]
        · rw [ite_eq_right hqp]
          have hne_r : q % g1.wm.L ≠ p % g1.wm.L := mt hqp_iff.mpr hqp
          simp [hne_r]; rfl
    · have hne_q : q ≠ p := fun h => hdiv (by rw [h])
      have hne_a : g1.bH + (l * g1.wordsH + q / g1.wm.L) ≠ addr := by omega
      rw [ite_eq_right hne_q]
      split_ifs
      · rw [clientState_bind, clientState_write, clientState_pure]; dsimp only
        rw [Function.update_of_ne hne_a]
      · rw [clientState_bind, clientState_write, clientState_pure]; dsimp only
        rw [Function.update_of_ne hne_a]
      · rfl

end Papers.arxiv_2403_09893
