module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Natal, Oleksiy Al-saadi, "Fast
   Simulation of Cellular Automata by Self-Composition", arXiv:2409.07065,
   https://arxiv.org/abs/2409.07065, DOI: https://doi.org/10.25088/ComplexSystems.34.3.259.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.WordRAM.BoundedExec
public import CslibFrontier.Computability.WordRAM.ListOutput
public import CslibFrontier.Computability.WordRAM.Notation
public import CslibFrontier.Computability.WordRAM.Time
public import Papers.arxiv_2409_07065.Asymptotics
public import Papers.arxiv_2409_07065.Defs
public import Papers.arxiv_2409_07065.SelfComposition
public import Papers.arxiv_2409_07065.WordRAMChooseK
public import Papers.arxiv_2409_07065.WordRAMFold
public import Papers.arxiv_2409_07065.WordRAMWalk

import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fast Simulation of Cellular Automata — Theorem 8 (`thr:faster`) and Corollary 9 (`cor:memUsage`)

This module implements and verifies the complete uniform `Cslib.WordRAM` simulation algorithm of
Joseph Natal and Oleksiy Al-saadi, *Fast Simulation of Cellular Automata by Self-Composition*
(`arXiv:2409.07065`):

- `ChooseK.code`: register-only `Code .standard 12` subroutine computing the canonical integer
  optimal self-composition depth `optimalK r n = ⌊optimalKReal r n⌋₊` (clamped at `1`) and
  `2^{2kr}` in `O(log n)` instructions and `0` memory cells.
- `encodeSimInput`: canonical Word RAM input encoding `[n, r, m₀, bg₀] ++ hTable ++ initWindow`.
- `encodeConfig`: canonical Word RAM output encoding `[bg_n] ++ activeWindow(X_nᴴ)`, which
  uniquely determines the full bi-infinite configuration `H.configAt n` via `Config.ofActiveWindow`.
- `FastSim.code`: a single uniform `Code .standard 32` program that reads the input, computes
  `k = optimalK r n` via `ChooseK.code`, builds `Bᴴ` and `Bᶠ` via `FastFold.code`, runs
  `⌊(n - 1) / k⌋` steps on `Bᶠ` and `(n - 1) % k` remainder steps on `Bᴴ` via `DeBruijnWalk.code`,
  and emits `encodeConfig` for `Cslib.WordRAM.outputList`.
- **Theorem 8 (`theorem_faster`)**: `FastSim.code` computes `X_nᴴ` in `O(n² / log n)` Word RAM
  instructions at logarithmic word width `w = O(log n)`.
- **Corollary 9 (`corollary_memUsage`)** & **combined (`theorem_faster_and_memUsage`)**: the exact
  same execution simultaneously uses only `O(n² / (log n)³)` words of memory (every `load` and
  `store` accesses an address strictly below `L_sim H m₀ n = O(n² / (log n)³)`).
- Non-vacuity witnesses (`rule30_fastSim_nonvacuity`, `rule150_fastSim_nonvacuity`) confirming all
  hypotheses are jointly inhabited on Rule 30 and Rule 150.
-/

public section

namespace Papers.arxiv_2409_07065

open Cslib.WordRAM Asymptotics Filter

/-! ## Canonical Input and Output Encodings -/

/-- Canonical Word RAM input encoding of target generation `n`, CA `H`, and finite-support
parameters `(m₀, bg₀)`: `[n, r, m₀, bg₀.toNat] ++ hTable ++ initWindow`. -/
@[expose] def encodeSimInput (H : CellularAutomaton) (m₀ : ℕ) (bg₀ : Bool) (n : ℕ) : List ℕ :=
  [n, H.radius, m₀, bg₀.toNat] ++
    List.ofFn (fun u : Fin (2 ^ (2 * H.radius + 1)) =>
      (H.rule (natToBits (2 * H.radius + 1) u.val)).toNat) ++
    List.ofFn (fun t : Fin (2 * m₀ + 1) => (H.init.activeWindow m₀ t).toNat)

/-- Canonical Word RAM output encoding of configuration `X` with finite support radius `m` and
background `bg`: `[bg.toNat] ++ activeWindow X m`. -/
@[expose] def encodeConfig (m : ℕ) (bg : Bool) (X : Config) : List ℕ :=
  bg.toNat :: List.ofFn (fun t : Fin (2 * m + 1) => (X.activeWindow m t).toNat)

/-- `encodeConfig` faithfully determines the full bi-infinite configuration `X`. -/
theorem decodeConfig_encodeConfig {X : Config} {m : ℕ} {bg : Bool}
    (hX : X.HasFiniteSupportRadius m bg) :
    ∀ i : ℤ,
      (if |i| ≤ (m : ℤ) then
        (encodeConfig m bg X)[(i + (m : ℤ)).toNat + 1]?.getD 0 = 1
       else (encodeConfig m bg X)[0]?.getD 0 = 1) ↔ X i = true := by
  intro i
  split_ifs with h
  · have h1 : -(m : ℤ) ≤ i := (abs_le.mp h).1
    have h2 : i ≤ (m : ℤ) := (abs_le.mp h).2
    have hlt : (i + (m : ℤ)).toNat < 2 * m + 1 := by omega
    simp only [encodeConfig, List.getElem?_cons_succ, List.getElem?_ofFn, hlt, ↓reduceDIte,
      Option.getD_some, Config.activeWindow_apply]
    have heq : (((i + (m : ℤ)).toNat : ℤ) - (m : ℤ)) = i := by
      have hto : ((i + (m : ℤ)).toNat : ℤ) = i + (m : ℤ) := Int.toNat_of_nonneg (by omega)
      omega
    rw [heq]
    cases X i <;> decide
  · simp only [encodeConfig, List.getElem?_cons_zero, Option.getD_some]
    rw [hX i (not_le.mp h)]
    cases bg <;> decide

theorem data_init_mem_encodeSimInput (H : CellularAutomaton) (m₀ : ℕ) (bg₀ : Bool) (n : ℕ) :
    let m := (Data.init (r := 32) (encodeSimInput H m₀ bg₀ n)).mem
    m 1 = n ∧ m 2 = H.radius ∧ m 3 = m₀ ∧ m 4 = bg₀.toNat ∧
    HoldsRuleTable 5 H.radius H.rule m ∧
    HoldsActiveWindow (5 + 2 ^ (2 * H.radius + 1)) m₀ H.init m := by
  dsimp only
  have hmem : ∀ i : ℕ, (Data.init (r := 32) (encodeSimInput H m₀ bg₀ n)).mem (i + 1) =
      (encodeSimInput H m₀ bg₀ n).getD i 0 := fun i => by
    simp [Data.init, List.getD_eq_getElem?_getD]
  have h1 : (Data.init (r := 32) (encodeSimInput H m₀ bg₀ n)).mem 1 = n := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, hmem]; simp [encodeSimInput]
  have h2 : (Data.init (r := 32) (encodeSimInput H m₀ bg₀ n)).mem 2 = H.radius := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, hmem]; simp [encodeSimInput]
  have h3 : (Data.init (r := 32) (encodeSimInput H m₀ bg₀ n)).mem 3 = m₀ := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, hmem]; simp [encodeSimInput]
  have h4 : (Data.init (r := 32) (encodeSimInput H m₀ bg₀ n)).mem 4 = bg₀.toNat := by
    rw [show (4 : ℕ) = 3 + 1 from rfl, hmem]; simp [encodeSimInput]
  refine ⟨h1, h2, h3, h4, ?_, ?_⟩
  · intro u hu
    have hidx : 5 + u = (4 + u) + 1 := by omega
    rw [hidx, hmem]
    simp only [encodeSimInput, List.append_assoc, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by simp),
      show 4 + u - ([n, H.radius, m₀, bg₀.toNat] : List ℕ).length = u by simp,
      List.getElem?_append_left (by simp [hu])]
    simp only [List.getElem?_ofFn, hu, ↓reduceDIte, Option.getD_some]
  · intro t ht
    have hidx : 5 + 2 ^ (2 * H.radius + 1) + t = (4 + 2 ^ (2 * H.radius + 1) + t) + 1 := by omega
    rw [hidx, hmem]
    simp only [encodeSimInput, List.append_assoc, List.getD_eq_getElem?_getD]
    have h4le :
        ([n, H.radius, m₀, bg₀.toNat] : List ℕ).length ≤ 4 + 2 ^ (2 * H.radius + 1) + t := by
      rw [show ([n, H.radius, m₀, bg₀.toNat] : List ℕ).length = 4 from rfl, Nat.add_assoc]
      exact Nat.le_add_right 4 _
    have h4sub : 4 + 2 ^ (2 * H.radius + 1) + t - ([n, H.radius, m₀, bg₀.toNat] : List ℕ).length =
        2 ^ (2 * H.radius + 1) + t := by
      rw [show ([n, H.radius, m₀, bg₀.toNat] : List ℕ).length = 4 from rfl, Nat.add_assoc,
        Nat.add_sub_cancel_left]
    have htle : (List.ofFn (fun u : Fin (2 ^ (2 * H.radius + 1)) =>
        (H.rule (natToBits (2 * H.radius + 1) u.val)).toNat)).length ≤
        2 ^ (2 * H.radius + 1) + t := by
      rw [List.length_ofFn]; omega
    have htsub : 2 ^ (2 * H.radius + 1) + t -
        (List.ofFn (fun u : Fin (2 ^ (2 * H.radius + 1)) =>
          (H.rule (natToBits (2 * H.radius + 1) u.val)).toNat)).length = t := by
      rw [List.length_ofFn]; omega
    rw [List.getElem?_append_right h4le, h4sub, List.getElem?_append_right htle, htsub]
    simp only [List.getElem?_ofFn, ht, ↓reduceDIte, Option.getD_some, Config.activeWindow_apply]

theorem encodeConfig_length (m : ℕ) (bg : Bool) (X : Config) :
    (encodeConfig m bg X).length = 2 * m + 2 := by
  simp [encodeConfig]

theorem encodeConfig_getElem_zero (m : ℕ) (bg : Bool) (X : Config) :
    (encodeConfig m bg X)[0]'(by rw [encodeConfig_length]; omega) = bg.toNat := rfl

theorem encodeConfig_getElem_succ (m : ℕ) (bg : Bool) (X : Config) (t : ℕ)
    (ht : t < 2 * m + 1) :
    (encodeConfig m bg X)[t + 1]'(by rw [encodeConfig_length]; omega) =
      (X.activeWindow m ⟨t, ht⟩).toNat := by
  simp only [encodeConfig, List.getElem_cons_succ, List.getElem_ofFn]

/-! ## Uniform Fast Simulation Program `FastSim.code` -/

namespace FastSim

-- Registers `0..18` match `FastFold` directly.
/-- Shared register `0` (`FastFold.rH`: rule table base address). -/
abbrev s0 : Fin 32 := 0
/-- Shared register `1` (`FastFold.rBuf0`: first pyramid scratch buffer base). -/
abbrev s1 : Fin 32 := 1
/-- Shared register `2` (`FastFold.rBuf1`: second pyramid scratch buffer base). -/
abbrev s2 : Fin 32 := 2
/-- Shared register `3` (`FastFold.rTable` / `DeBruijnWalk.rTable`: table base). -/
abbrev s3 : Fin 32 := 3
/-- Shared register `4` (`FastFold.rK`: fold depth argument). -/
abbrev s4 : Fin 32 := 4
/-- Shared register `5` (`FastFold.rTwoR` / `DeBruijnWalk.rTwoR`: twice the radius). -/
abbrev s5 : Fin 32 := 5
/-- Shared register `6` (`FastFold.rModH` / `ChooseK.rModH`: `2^{2r + 1}`). -/
abbrev s6 : Fin 32 := 6
/-- Shared register `7` (`FastFold.rV` / `DeBruijnWalk.rV`: vertex count `2^{2R}`). -/
abbrev s7 : Fin 32 := 7
/-- Scratch register `8` (loop index / temporary). -/
abbrev s8 : Fin 32 := 8
/-- Scratch register `9` (address / temporary). -/
abbrev s9 : Fin 32 := 9
/-- Scratch register `10` (loaded value / temporary). -/
abbrev s10 : Fin 32 := 10
/-- Scratch register `11` (temporary). -/
abbrev s11 : Fin 32 := 11
/-- Scratch register `12` (`initBase`: initial active-window base address). -/
abbrev s12 : Fin 32 := 12
/-- Scratch register `13` (arithmetic temporary). -/
abbrev s13 : Fin 32 := 13
/-- Scratch register `14` (arithmetic / swap temporary). -/
abbrev s14 : Fin 32 := 14
/-- Scratch register `15` (constant `1` / temporary). -/
abbrev s15 : Fin 32 := 15
/-- Scratch register `16` (constant `0` or `2` / temporary). -/
abbrev s16 : Fin 32 := 16
/-- Register holding target generation `n`. -/
abbrev sN : Fin 32 := 19
/-- Register holding base radius `r`. -/
abbrev sR : Fin 32 := 20
/-- Register holding initial finite-support radius `m₀`. -/
abbrev sM0 : Fin 32 := 21
/-- Register holding the current background color bit. -/
abbrev sBg : Fin 32 := 22
/-- Register holding base address of De Bruijn graph `Bᴴ`. -/
abbrev sBaseBH : Fin 32 := 23
/-- Register holding base address of folded De Bruijn graph `Bᶠ`. -/
abbrev sBaseBF : Fin 32 := 24
/-- Register holding `|V(Bᴴ)| = 2^{2r}`. -/
abbrev sVH : Fin 32 := 25
/-- Register holding `|V(Bᶠ)| = 2^{2kr}`. -/
abbrev sVF : Fin 32 := 26
/-- Register holding optimal self-composition depth `k = optimalK r n`. -/
abbrev sKF : Fin 32 := 27
/-- Register holding current active-window buffer base address. -/
abbrev sWinCur : Fin 32 := 28
/-- Register holding next ping-pong active-window buffer base address. -/
abbrev sWinNxt : Fin 32 := 29
/-- Register holding current active-window length `2m + 1`. -/
abbrev sWinLen : Fin 32 := 30
/-- Register holding step loop counter and final `outputList` header pointer. -/
abbrev sStep : Fin 32 := 31

/-- Register embedding of `FastFold` (`Fin 19 → Fin 32`) as `0..18`. -/
@[expose] def foldMap : Fin 19 → Fin 32 := Fin.castLE (by decide)

theorem foldMap_injective : Function.Injective foldMap :=
  Fin.castLE_injective _

theorem foldMap_val (j : Fin 19) : (foldMap j).val = j.val := rfl

/-- Register embedding of `ChooseK` (`Fin 12 → Fin 32`). -/
@[expose] def chooseKMap : Fin 12 → Fin 32
  | ⟨0, _⟩ => sN
  | ⟨1, _⟩ => sR
  | ⟨2, _⟩ => sKF
  | ⟨3, _⟩ => 5
  | ⟨4, _⟩ => sVH
  | ⟨5, _⟩ => 6
  | ⟨6, _⟩ => sVF
  | ⟨7, _⟩ => 8
  | ⟨8, _⟩ => 9
  | ⟨9, _⟩ => 10
  | ⟨10, _⟩ => 11
  | ⟨11, _⟩ => 15

theorem chooseKMap_injective : Function.Injective chooseKMap := by
  decide

/-- Register embedding of `DeBruijnWalk` (`Fin 12 → Fin 32`). -/
@[expose] def walkMap : Fin 12 → Fin 32
  | ⟨0, _⟩ => 3
  | ⟨1, _⟩ => sWinCur
  | ⟨2, _⟩ => sWinNxt
  | ⟨3, _⟩ => sWinLen
  | ⟨4, _⟩ => 5
  | ⟨5, _⟩ => 7
  | ⟨6, _⟩ => sBg
  | ⟨7, _⟩ => 8
  | ⟨8, _⟩ => 9
  | ⟨9, _⟩ => 10
  | ⟨10, _⟩ => 11
  | ⟨11, _⟩ => 15

theorem walkMap_injective : Function.Injective walkMap := by
  decide

/-- Exact memory footprint bound `L_sim H m₀ n` (in words) used by `FastSim.code`. -/
@[expose] def memBound (r m₀ n : ℕ) : ℕ :=
  let k := optimalK r n
  5 + 2 ^ (2 * r + 1) + (2 * m₀ + 1) +
    4 * 2 ^ (2 * r) +
    2 * (2 * k * r + 1) +
    4 * 2 ^ (2 * k * r) +
    2 * (2 * (m₀ + n * r) + 3)

/-- Required word width bound `maxWordSim r m₀ n`: every value computed by `FastSim.code` is
strictly below `maxWordSim r m₀ n`, which is `O(n²)` and hence fits in `O(log n)` bits. -/
@[expose] def wordBound (r m₀ n : ℕ) : ℕ :=
  memBound r m₀ n + ChooseK.maxWord r n + 1

/-- Explicit time bound `T_sim r m₀ n` (in Word RAM instructions) for `FastSim.code`. -/
@[expose] def timeBound (r m₀ n : ℕ) : ℕ :=
  let k := optimalK r n
  -- ChooseK + build B^H + build B^F + copy init + q steps of B^F + rem steps of B^H + epilogue
  (9 * k + 15) +
  (2 ^ (2 * r + 1) * (26 * r + 64 * r + 46) + 6) +
  (2 ^ (2 * k * r + 1) * (26 * r * k ^ 2 + 64 * r * k + 46) + 6) +
  (14 * m₀ + 25) +
  ((n / k) * (28 * (m₀ + n * r) + 46) + 10) +
  (k * (28 * (m₀ + n * r) + 24 * r + 46) + 10) +
  80

theorem memBound_eq_sum (r m₀ n : ℕ) :
    memBound r m₀ n =
      5 + 2 ^ (2 * r + 1) + (2 * m₀ + 1) + 4 * 2 ^ (2 * r) +
        2 * (2 * optimalK r n * r + 1) + 4 * 2 ^ (2 * optimalK r n * r) +
        2 * (2 * (m₀ + n * r) + 3) := rfl

theorem wordBound_eq_add (r m₀ n : ℕ) :
    wordBound r m₀ n = memBound r m₀ n + ChooseK.maxWord r n + 1 := rfl

theorem memBound_le_wordBound (r m₀ n : ℕ) : memBound r m₀ n ≤ wordBound r m₀ n := by
  dsimp only [wordBound]; omega

theorem maxWord_le_wordBound (r m₀ n : ℕ) : ChooseK.maxWord r n ≤ wordBound r m₀ n := by
  dsimp only [wordBound]; omega

theorem wordBound_pos (r m₀ n : ℕ) : 0 < wordBound r m₀ n := by
  dsimp only [wordBound]; omega

theorem timeBound_eq_sum (r m₀ n : ℕ) :
    timeBound r m₀ n =
      (9 * optimalK r n + 15) +
      (2 ^ (2 * r + 1) * (26 * r + 64 * r + 46) + 6) +
      (2 ^ (2 * optimalK r n * r + 1) *
        (26 * r * optimalK r n ^ 2 + 64 * r * optimalK r n + 46) + 6) +
      (14 * m₀ + 25) +
      ((n / optimalK r n) * (28 * (m₀ + n * r) + 46) + 10) +
      (optimalK r n * (28 * (m₀ + n * r) + 24 * r + 46) + 10) +
      80 := rfl

/-- Phase 1: load `n`, `r`, `m₀`, `bg₀` from input addresses `1..4`. -/
@[expose] def phase1 : Code .standard 32 :=
  ram[
    s0 ← #1; sN ← *s0;
    s0 ← #2; sR ← *s0;
    s0 ← #3; sM0 ← *s0;
    s0 ← #4; sBg ← *s0
  ]

/-- Phase 2: compute `k = optimalK r n` and powers of 2 via `ChooseK.code`. -/
@[expose] def phase2 : Code .standard 32 :=
  ChooseK.code.rename chooseKMap

/-- Phase 3: compute memory layout bases `initBase`, `sBaseBH`, `buf0`, `buf1`, `sBaseBF`. -/
@[expose] def phase3 : Code .standard 32 :=
  ram[
    s0 ← #5;
    s12 ← s0 + s6;
    sWinLen ← sM0 + sM0;
    s15 ← #1;
    sWinLen ← sWinLen + s15;
    sBaseBH ← s12 + sWinLen;
    s13 ← sVH + sVH;
    s13 ← s13 + s13;
    s1 ← sBaseBH + s13;
    s14 ← sKF * s5;
    s14 ← s14 + s15;
    s2 ← s1 + s14;
    sBaseBF ← s2 + s14
  ]

/-- Phase 4: construct `Bᴴ` at `sBaseBH` using `FastFold.code` with `k = 1`. -/
@[expose] def phase4 : Code .standard 32 :=
  ram[
    s3 ← sBaseBH;
    s4 ← #1;
    s7 ← sVH;
    ⟪FastFold.code.rename foldMap⟫
  ]

/-- Phase 5: construct `Bᶠ` at `sBaseBF` using `FastFold.code` with `k = sKF`. -/
@[expose] def phase5 : Code .standard 32 :=
  ram[
    s3 ← sBaseBF;
    s4 ← sKF;
    s7 ← sVF;
    ⟪FastFold.code.rename foldMap⟫
  ]

/-- Copy loop body used in Phase 6. -/
@[expose] def copyBody : Code .standard 32 :=
  ram[
    s9 ← s12 + s8;
    s10 ← *s9;
    s9 ← sWinCur + s8;
    *s9 ← s10;
    s8 ← s8 + s15
  ]

/-- Phase 6: compute ping-pong buffer bases `winA`/`winB` and copy `initWindow` into `winA`. -/
@[expose] def phase6 : Code .standard 32 :=
  ram[
    s15 ← #1;
    s13 ← sVF + sVF;
    s13 ← s13 + s13;
    s14 ← sBaseBF + s13;
    s16 ← #2;
    sWinCur ← s14 + s16;
    s13 ← sN * sR;
    s13 ← sM0 + s13;
    s13 ← s13 + s13;
    s13 ← s13 + s15;
    s13 ← s13 + s16;
    sWinNxt ← sWinCur + s13;
    s12 ← s0 + s6;
    s8 ← #0;
    while s8 < sWinLen do [ ⟪copyBody⟫ ]
  ]

/-- Single De Bruijn walk step with ping-pong buffer swap and loop counter decrement. -/
@[expose] def walkStepBody : Code .standard 32 :=
  ram[
    ⟪DeBruijnWalk.code.rename walkMap⟫;
    s14 ← sWinCur;
    sWinCur ← sWinNxt;
    sWinNxt ← s14;
    s16 ← #0;
    s15 ← #1;
    sStep ← sStep - s15
  ]

/-- Phase 7: execute `q = (n - 1) / k` steps on `Bᶠ`. -/
@[expose] def phase7 : Code .standard 32 :=
  ram[
    s15 ← #1;
    s13 ← sN - s15;
    sStep ← s13 / sKF;
    s3 ← sBaseBF;
    s5 ← sKF * s5;
    s7 ← sVF;
    s16 ← #0;
    while s16 < sStep do [ ⟪walkStepBody⟫ ]
  ]

/-- Phase 8: execute `rem = (n - 1) % k` remainder steps on `Bᴴ`. -/
@[expose] def phase8 : Code .standard 32 :=
  ram[
    s15 ← #1;
    s13 ← sN - s15;
    sStep ← s13 % sKF;
    s3 ← sBaseBH;
    s5 ← sR + sR;
    s7 ← sVH;
    s16 ← #0;
    while s16 < sStep do [ ⟪walkStepBody⟫ ]
  ]

/-- Phase 9: write 2-word `outputList` header `[sWinLen + 1, sBg]` before `sWinCur`. -/
@[expose] def phase9 : Code .standard 32 :=
  ram[
    s15 ← #1;
    s16 ← #2;
    sStep ← sWinCur - s16;
    s14 ← sWinLen + s15;
    *sStep ← s14;
    s14 ← sWinCur - s15;
    *s14 ← sBg
  ]

/-- Uniform fast simulation program (`Code .standard 32`): computes `X_nᴴ` from
`Data.init (encodeSimInput H m₀ bg₀ n)` in `O(n² / log n)` instructions and `O(n² / (log n)³)`
memory cells. Returns the pointer to `[bg_n] ++ activeWindow(X_nᴴ)` in register `sStep` (31). -/
@[expose] def code : Code .standard 32 :=
  ram[
    ⟪phase1⟫;
    ⟪phase2⟫;
    ⟪phase3⟫;
    ⟪phase4⟫;
    ⟪phase5⟫;
    ⟪phase6⟫;
    ⟪phase7⟫;
    ⟪phase8⟫;
    ⟪phase9⟫
  ]

theorem phase1_eq_seq : phase1 =
    ram[s0 ← #1; sN ← *s0; s0 ← #2; sR ← *s0; s0 ← #3; sM0 ← *s0; s0 ← #4; sBg ← *s0] := rfl

theorem phase3_eq_seq : phase3 =
    ram[s0 ← #5; s12 ← s0 + s6; sWinLen ← sM0 + sM0; s15 ← #1; sWinLen ← sWinLen + s15;
      sBaseBH ← s12 + sWinLen; s13 ← sVH + sVH; s13 ← s13 + s13; s1 ← sBaseBH + s13;
      s14 ← sKF * s5; s14 ← s14 + s15; s2 ← s1 + s14; sBaseBF ← s2 + s14] := rfl

theorem phase4_eq_seq : phase4 =
    ram[s3 ← sBaseBH; s4 ← #1; s7 ← sVH; ⟪FastFold.code.rename foldMap⟫] := rfl

theorem phase5_eq_seq : phase5 =
    ram[s3 ← sBaseBF; s4 ← sKF; s7 ← sVF; ⟪FastFold.code.rename foldMap⟫] := rfl

theorem phase6_eq_seq : phase6 =
    ram[s15 ← #1; s13 ← sVF + sVF; s13 ← s13 + s13; s14 ← sBaseBF + s13; s16 ← #2;
      sWinCur ← s14 + s16; s13 ← sN * sR; s13 ← sM0 + s13; s13 ← s13 + s13; s13 ← s13 + s15;
      s13 ← s13 + s16; sWinNxt ← sWinCur + s13; s12 ← s0 + s6; s8 ← #0;
      while s8 < sWinLen do [ ⟪copyBody⟫ ]] := rfl

theorem phase7_eq_seq : phase7 =
    ram[s15 ← #1; s13 ← sN - s15; sStep ← s13 / sKF; s3 ← sBaseBF; s5 ← sKF * s5; s7 ← sVF;
      s16 ← #0; while s16 < sStep do [ ⟪walkStepBody⟫ ]] := rfl

theorem phase8_eq_seq : phase8 =
    ram[s15 ← #1; s13 ← sN - s15; sStep ← s13 % sKF; s3 ← sBaseBH; s5 ← sR + sR; s7 ← sVH;
      s16 ← #0; while s16 < sStep do [ ⟪walkStepBody⟫ ]] := rfl

theorem phase9_eq_seq : phase9 =
    ram[s15 ← #1; s16 ← #2; sStep ← sWinCur - s16; s14 ← sWinLen + s15; *sStep ← s14;
      s14 ← sWinCur - s15; *s14 ← sBg] := rfl

theorem code_eq_seq : code =
    ram[⟪phase1⟫; ⟪phase2⟫; ⟪phase3⟫; ⟪phase4⟫; ⟪phase5⟫;
      ⟪phase6⟫; ⟪phase7⟫; ⟪phase8⟫; ⟪phase9⟫] := rfl

/-- Helper: memory copy loop preserves regions below `dstBase` and copies `len` words. -/
theorem copyLoop_execBounded {w L srcBase dstBase len : ℕ} {x : Data 32}
    (hsrc_L : srcBase + len ≤ L) (hdst_L : dstBase + len ≤ L)
    (hdisj : srcBase + len ≤ dstBase ∨ dstBase + len ≤ srcBase)
    (hfitL : Fits w L)
    (hr12 : x.regs 12 = srcBase) (hr28 : x.regs sWinCur = dstBase)
    (hr30 : x.regs sWinLen = len) (hr15 : x.regs 15 = 1) (hr8 : x.regs 8 = 0) :
    ∃ y : Data 32,
      ExecBounded w L (.loop (.lt 8 sWinLen) copyBody) x y (7 * len + 2) ∧
      (∀ t < len, y.mem (dstBase + t) = x.mem (srcBase + t)) ∧
      Modifies (Block.mk dstBase len).footprint x.mem y.mem ∧
      ∀ i : Fin 32, i ≠ 8 → i ≠ 9 → i ≠ 10 → y.regs i = x.regs i := by
  let I (t : ℕ) (u : Data 32) : Prop :=
    t ≤ len ∧
    u.regs 8 = t ∧
    (∀ i : Fin 32, i ≠ 8 → i ≠ 9 → i ≠ 10 → u.regs i = x.regs i) ∧
    Modifies (Block.mk dstBase len).footprint x.mem u.mem ∧
    ∀ s < t, u.mem (dstBase + s) = x.mem (srcBase + s)
  have hI0 : I 0 x :=
    ⟨Nat.zero_le _, hr8, fun _ _ _ _ => rfl, Modifies.refl _ _, fun _ h => by omega⟩
  have haux : ∀ (rem t : ℕ) (u : Data 32), t + rem = len → I t u →
      ∃ y : Data 32,
        ExecBounded w L (.loop (.lt 8 sWinLen) copyBody) u y (7 * rem + 2) ∧
        I len y := by
    intro rem
    induction rem with
    | zero =>
      intro t u ht hu
      have hteq : t = len := by omega
      subst hteq
      have hnc : ¬(Cond.lt 8 sWinLen).Holds u := by
        simp only [Cond.Holds, hu.2.1, hu.2.2.1 sWinLen (by decide) (by decide) (by decide), hr30]
        omega
      exact ⟨u, (ExecBounded.loop_exit hnc).mono (by omega), hu⟩
    | succ rem ih =>
      intro t u ht hu
      obtain ⟨_, u8, uframe, uMod, uCopy⟩ := hu
      have ht_lt : t < len := by omega
      have u12 : u.regs 12 = srcBase := (uframe 12 (by decide) (by decide) (by decide)).trans hr12
      have u28 : u.regs sWinCur = dstBase :=
        (uframe sWinCur (by decide) (by decide) (by decide)).trans hr28
      have u30 : u.regs sWinLen = len :=
        (uframe sWinLen (by decide) (by decide) (by decide)).trans hr30
      have u15 : u.regs 15 = 1 := (uframe 15 (by decide) (by decide) (by decide)).trans hr15
      have hc : (Cond.lt 8 sWinLen).Holds u := by simp only [Cond.Holds, u8, u30]; exact ht_lt
      have hsrc_mem : u.mem (srcBase + t) = x.mem (srcBase + t) := by
        apply uMod
        simp only [Block.mem_footprint, Block.Owns]
        omega
      let q1 := u.set 9 (srcBase + t)
      let q2 := q1.set 10 (x.mem (srcBase + t))
      let q3 := q2.set 9 (dstBase + t)
      let q4 := q3.write (dstBase + t) (x.mem (srcBase + t))
      let q5 := q4.set 8 (t + 1)
      have hq1 : ExecBounded w L (ram[s9 ← s12 + s8]) u q1 1 := by
        simpa [q1, BinOp.eval, u12, u8] using
          ExecBounded.bin (w := w) (L := L) (f := .add) (d := 9) (i := 12) (j := 8) (x := u)
            (by rw [u12, u8]; exact hfitL.of_le (by simp [BinOp.eval]; omega))
      have hq2 : ExecBounded (B := .standard) w L (ram[s10 ← *s9]) q1 q2 1 := by
        have h1 : q1.regs 9 = srcBase + t := by wram_simp [q1]
        have h2 : q1.mem (srcBase + t) = x.mem (srcBase + t) := hsrc_mem
        simpa [q2, h1, h2] using ExecBounded.load (B := .standard) (w := w) (L := L)
          (d := 10) (a := 9) (x := q1) (by rw [h1]; omega)
      have hq3 : ExecBounded w L (ram[s9 ← sWinCur + s8]) q2 q3 1 := by
        have h1 : q2.regs sWinCur = dstBase := by wram_simp [q2, q1, u28]
        have h2 : q2.regs 8 = t := by wram_simp [q2, q1, u8]
        simpa [q3, BinOp.eval, h1, h2] using
          ExecBounded.bin (w := w) (L := L) (f := .add) (d := 9) (i := sWinCur) (j := 8) (x := q2)
            (by rw [h1, h2]; exact hfitL.of_le (by simp [BinOp.eval]; omega))
      have hq4 : ExecBounded (B := .standard) w L (ram[*s9 ← s10]) q3 q4 1 := by
        have h1 : q3.regs 9 = dstBase + t := by wram_simp [q3]
        have h2 : q3.regs 10 = x.mem (srcBase + t) := by wram_simp [q3, q2]
        simpa [q4, h1, h2] using ExecBounded.store (B := .standard) (w := w) (L := L)
          (a := 9) (s := 10) (x := q3) (by rw [h1]; omega)
      have hq5 : ExecBounded w L (ram[s8 ← s8 + s15]) q4 q5 1 := by
        have h1 : q4.regs 8 = t := by wram_simp [q4, q3, q2, q1, u8]
        have h2 : q4.regs 15 = 1 := by wram_simp [q4, q3, q2, q1, u15]
        simpa [q5, BinOp.eval, h1, h2] using
          ExecBounded.bin (w := w) (L := L) (f := .add) (d := 8) (i := 8) (j := 15) (x := q4)
            (by rw [h1, h2]; exact hfitL.of_le (by simp [BinOp.eval]; omega))
      have hIq5 : I (t + 1) q5 := by
        refine ⟨by omega, by wram_simp [q5], ?_, ?_, ?_⟩
        · intro i h8 h9 h10
          have : q5.regs i = u.regs i := by wram_simp [q5, q4, q3, q2, q1, h8, h9, h10]
          exact this.trans (uframe i h8 h9 h10)
        · intro a ha
          have hne : a ≠ dstBase + t := by
            intro h; apply ha; subst h
            simp only [Block.mem_footprint, Block.Owns]; omega
          simp only [q5, q4, Data.set_mem, Data.write_mem, Function.update_of_ne hne]
          exact uMod a ha
        · intro s hs
          by_cases hst : s = t
          · subst hst; simp [q5, q4]
          · have hne : dstBase + s ≠ dstBase + t := by omega
            simp only [q5, q4, Data.set_mem, Data.write_mem, Function.update_of_ne hne]
            exact uCopy s (by omega)
      obtain ⟨y, hy, hIy⟩ := ih (t + 1) q5 (by omega) hIq5
      have hstep : ExecBounded w L copyBody u q5 5 := by
        unfold copyBody
        exact hq1.seq (hq2.seq (hq3.seq (hq4.seq hq5)))
      exact ⟨y, (ExecBounded.loop_iter hc hstep hy).mono (by omega), hIy⟩
  obtain ⟨y, hy, hIy⟩ := haux len 0 x (by omega) hI0
  exact ⟨y, hy, hIy.2.2.2.2, hIy.2.2.2.1, hIy.2.2.1⟩

/-- Helper: general ping-pong De Bruijn walk loop executing `steps` iterations of local rule `h`
(radius `R ≥ 1`) starting from configuration `X₀` with radius `m` and background `bg₀`. -/
theorem walkLoop_execBounded {w L R tableBase winA winB maxWinLen steps m : ℕ}
    {h : LocalRule R} {X₀ : Config} {bg₀ : Bool} {x : Data 32}
    (hR : 1 ≤ R)
    (hX₀ : X₀.HasFiniteSupportRadius m bg₀)
    (hB : HoldsDeBruijnGraph tableBase R h x.mem)
    (hWin : HoldsActiveWindow (x.regs sWinCur) m X₀ x.mem)
    (hpair : (x.regs sWinCur = winA ∧ x.regs sWinNxt = winB) ∨
             (x.regs sWinCur = winB ∧ x.regs sWinNxt = winA))
    (hmax : 2 * (m + steps * R) + 1 ≤ maxWinLen)
    (hdisjAB : winA + maxWinLen ≤ winB)
    (htable_disjA : tableBase + 4 * 2 ^ (2 * R) ≤ winA)
    (hL_table : tableBase + 4 * 2 ^ (2 * R) ≤ L)
    (hL_winB : winB + maxWinLen ≤ L)
    (hfitL : Fits w L)
    (hr3 : x.regs 3 = tableBase)
    (hr5 : x.regs 5 = 2 * R)
    (hr7 : x.regs 7 = 2 ^ (2 * R))
    (hr16 : x.regs 16 = 0)
    (hrBg : x.regs sBg = bg₀.toNat)
    (hrLen : x.regs sWinLen = 2 * m + 1)
    (hrStep : x.regs sStep = steps) :
    ∃ y : Data 32,
      ExecBounded w L (.loop (.lt 16 sStep) walkStepBody) x y
        (steps * (28 * (m + steps * R) + 42) + 2) ∧
      HoldsActiveWindow (y.regs sWinCur) (m + steps * R) ((globalUpdate h)^[steps] X₀) y.mem ∧
      ((y.regs sWinCur = winA ∧ y.regs sWinNxt = winB) ∨
       (y.regs sWinCur = winB ∧ y.regs sWinNxt = winA)) ∧
      y.regs sBg = (backgroundAt h bg₀ steps).toNat ∧
      y.regs sWinLen = 2 * (m + steps * R) + 1 ∧
      Modifies ((Block.mk winA maxWinLen).footprint ∪ (Block.mk winB maxWinLen).footprint)
        x.mem y.mem ∧
      (∀ i : Fin 32, i ∈ ({sN, sR, sM0, sBaseBH, sBaseBF, sVH, sVF, sKF} : Finset (Fin 32)) →
        y.regs i = x.regs i) := by
  set Fwin : Finset ℕ := (Block.mk winA maxWinLen).footprint ∪ (Block.mk winB maxWinLen).footprint
  have htable_not_Fwin : ∀ a : ℕ, tableBase ≤ a → a < tableBase + 4 * 2 ^ (2 * R) → a ∉ Fwin := by
    intro a ha1 ha2 hmem
    simp only [Fwin, Finset.mem_union, Block.mem_footprint, Block.Owns] at hmem
    rcases hmem with h1 | h2 <;> omega
  let I (j : ℕ) (u : Data 32) : Prop :=
    j ≤ steps ∧
    HoldsDeBruijnGraph tableBase R h u.mem ∧
    HoldsActiveWindow (u.regs sWinCur) (m + j * R) ((globalUpdate h)^[j] X₀) u.mem ∧
    ((u.regs sWinCur = winA ∧ u.regs sWinNxt = winB) ∨
     (u.regs sWinCur = winB ∧ u.regs sWinNxt = winA)) ∧
    u.regs 3 = tableBase ∧
    u.regs 5 = 2 * R ∧
    u.regs 7 = 2 ^ (2 * R) ∧
    u.regs 16 = 0 ∧
    u.regs sBg = (backgroundAt h bg₀ j).toNat ∧
    u.regs sWinLen = 2 * (m + j * R) + 1 ∧
    u.regs sStep = steps - j ∧
    Modifies Fwin x.mem u.mem ∧
    ∀ i : Fin 32, i ∈ ({sN, sR, sM0, sBaseBH, sBaseBF, sVH, sVF, sKF} : Finset (Fin 32)) →
      u.regs i = x.regs i
  have hI0 : I 0 x := by
    refine ⟨Nat.zero_le _, hB, by simpa using hWin, hpair, hr3, hr5, hr7, hr16,
      by simpa [backgroundAt_zero] using hrBg, by simpa using hrLen, by simpa using hrStep,
      Modifies.refl _ _, fun _ _ => rfl⟩
  have haux : ∀ (rem j : ℕ) (u : Data 32), j + rem = steps → I j u →
      ∃ y : Data 32,
        ExecBounded w L (.loop (.lt 16 sStep) walkStepBody) u y
          (rem * (28 * (m + steps * R) + 42) + 2) ∧
        I steps y := by
    intro rem
    induction rem with
    | zero =>
      intro j u hj hu
      have hjeq : j = steps := by omega
      subst hjeq
      have hnc : ¬(Cond.lt 16 sStep).Holds u := by
        simp only [Cond.Holds, hu.2.2.2.2.2.2.2.1, hu.2.2.2.2.2.2.2.2.2.2.1, Nat.sub_self,
          lt_self_iff_false, not_false_eq_true]
      exact ⟨u, (ExecBounded.loop_exit hnc).mono (by omega), hu⟩
    | succ rem ih =>
      intro j u hj hu
      obtain ⟨_, uB, uWin, upair, u3, u5, u7, u16, uBg, uLen, uStep, uMod, uKeep⟩ := hu
      have hj_lt : j < steps := by omega
      have hX_j : ((globalUpdate h)^[j] X₀).HasFiniteSupportRadius (m + j * R)
          (backgroundAt h bg₀ j) :=
        evolve_hasFiniteSupportRadius ⟨R, h, X₀⟩ hX₀ j
      have hsrc_lt_dst_or : u.regs sWinCur + (2 * (m + j * R) + 1) ≤ u.regs sWinNxt ∨
          u.regs sWinNxt + (2 * (m + j * R + R) + 1) ≤ u.regs sWinCur := by
        have hlen1 : 2 * (m + j * R) + 1 ≤ maxWinLen := by
          have := Nat.mul_le_mul_right R (show j ≤ steps by omega); omega
        have hlen2 : 2 * (m + j * R + R) + 1 ≤ maxWinLen := by
          have : j + 1 ≤ steps := by omega
          have := Nat.mul_le_mul_right R this
          have hmul : (j + 1) * R = j * R + R := Nat.succ_mul j R
          omega
        rcases upair with ⟨hc, hn⟩ | ⟨hc, hn⟩ <;> rw [hc, hn]
        · left; omega
        · right; omega
      have htable_disj_dst : tableBase + 4 * 2 ^ (2 * R) ≤ u.regs sWinNxt ∨
          u.regs sWinNxt + (2 * (m + j * R + R) + 1) ≤ tableBase := by
        rcases upair with ⟨_, hn⟩ | ⟨_, hn⟩ <;> rw [hn] <;> left <;> omega
      have hL_src : u.regs sWinCur + (2 * (m + j * R) + 1) ≤ L := by
        have hlen1 : 2 * (m + j * R) + 1 ≤ maxWinLen := by
          have := Nat.mul_le_mul_right R (show j ≤ steps by omega); omega
        rcases upair with ⟨hc, _⟩ | ⟨hc, _⟩ <;> rw [hc] <;> omega
      have hL_dst : u.regs sWinNxt + (2 * (m + j * R + R) + 1) ≤ L := by
        have hlen2 : 2 * (m + j * R + R) + 1 ≤ maxWinLen := by
          have : (j + 1) * R ≤ steps * R := Nat.mul_le_mul_right R (by omega)
          have hmul : (j + 1) * R = j * R + R := Nat.succ_mul j R
          omega
        rcases upair with ⟨_, hn⟩ | ⟨_, hn⟩ <;> rw [hn] <;> omega
      have hwalk_call :=
        DeBruijnWalk.execBounded (w := w) (L := L) (R := R) (m := m + j * R)
          (tableBase := tableBase) (srcBase := u.regs sWinCur) (dstBase := u.regs sWinNxt)
          (h := h) (X := (globalUpdate h)^[j] X₀) (bg := backgroundAt h bg₀ j)
          (x := u.comap walkMap) hX_j uB uWin
          (by simpa [Nat.add_assoc] using htable_disj_dst)
          (by simpa [Nat.add_assoc] using hsrc_lt_dst_or)
          hL_table hL_src (by simpa [Nat.add_assoc] using hL_dst) hfitL
          (by exact u3) rfl rfl (by exact uLen) (by exact u5) (by exact u7) (by exact uBg)
      obtain ⟨wy, hwy_exec, hwy_Win, _, hwy_Mod, hwy_T, hwy_S, hwy_D,
          hwy_L, hwy_2R, hwy_V, hwy_Bg⟩ := hwalk_call
      obtain ⟨z0, hz0_exec, hz0_comap, hz0_frame⟩ :=
        execBounded_rename_post walkMap_injective hwy_exec
      have hz0_mem : z0.mem = wy.mem := congrArg Data.mem hz0_comap
      have hz0_S : z0.regs sWinCur = u.regs sWinCur :=
        (congrArg (fun d => d.regs DeBruijnWalk.rSrc) hz0_comap).trans hwy_S
      have hz0_D : z0.regs sWinNxt = u.regs sWinNxt :=
        (congrArg (fun d => d.regs DeBruijnWalk.rDst) hz0_comap).trans hwy_D
      have hz0_L : z0.regs sWinLen = 2 * (m + j * R + R) + 1 :=
        (congrArg (fun d => d.regs DeBruijnWalk.rLen) hz0_comap).trans hwy_L
      have hz0_T : z0.regs 3 = tableBase :=
        (congrArg (fun d => d.regs DeBruijnWalk.rTable) hz0_comap).trans hwy_T
      have hz0_2R : z0.regs 5 = 2 * R :=
        (congrArg (fun d => d.regs DeBruijnWalk.rTwoR) hz0_comap).trans hwy_2R
      have hz0_V : z0.regs 7 = 2 ^ (2 * R) :=
        (congrArg (fun d => d.regs DeBruijnWalk.rV) hz0_comap).trans hwy_V
      have hz0_Bg : z0.regs sBg = (backgroundStep h (backgroundAt h bg₀ j)).toNat :=
        (congrArg (fun d => d.regs DeBruijnWalk.rBg) hz0_comap).trans hwy_Bg
      have hz0_Step : z0.regs sStep = steps - j := by
        rw [hz0_frame sStep (by decide), uStep]
      -- Execute the 6 post-walk instructions: swap `sWinCur`/`sWinNxt`, `16 ← #0`, `15 ← #1`,
      -- `sStep ← sStep - 15`.
      let z1 := z0.set 14 (u.regs sWinCur)
      let z2 := z1.set sWinCur (u.regs sWinNxt)
      let z3 := z2.set sWinNxt (u.regs sWinCur)
      let z4 := z3.set 16 0
      let z5 := z4.set 15 1
      let z6 := z5.set sStep (steps - (j + 1))
      have hz1 : ExecBounded (B := .standard) w L (ram[s14 ← sWinCur]) z0 z1 1 := by
        simpa [z1, hz0_S] using ExecBounded.copy (B := .standard) (w := w) (L := L)
          (d := 14) (s := sWinCur) (x := z0)
      have hz2 : ExecBounded (B := .standard) w L (ram[sWinCur ← sWinNxt]) z1 z2 1 := by
        have h1 : z1.regs sWinNxt = u.regs sWinNxt := by wram_simp [z1, hz0_D]
        simpa [z2, h1] using ExecBounded.copy (B := .standard) (w := w) (L := L)
          (d := sWinCur) (s := sWinNxt) (x := z1)
      have hz3 : ExecBounded (B := .standard) w L (ram[sWinNxt ← s14]) z2 z3 1 := by
        have h1 : z2.regs 14 = u.regs sWinCur := by wram_simp [z2, z1]
        simpa [z3, h1] using ExecBounded.copy (B := .standard) (w := w) (L := L)
          (d := sWinNxt) (s := 14) (x := z2)
      have hz4 : ExecBounded (B := .standard) w L (ram[s16 ← #0]) z3 z4 1 :=
        ExecBounded.const (fits_zero w)
      have hz5 : ExecBounded (B := .standard) w L (ram[s15 ← #1]) z4 z5 1 :=
        ExecBounded.const (hfitL.of_le (by omega))
      have hz6 : ExecBounded w L (ram[sStep ← sStep - s15]) z5 z6 1 := by
        have h1 : z5.regs sStep = steps - j := by wram_simp [z5, z4, z3, z2, z1, hz0_Step]
        have h2 : z5.regs 15 = 1 := by wram_simp [z5]
        have hsub : steps - j - 1 = steps - (j + 1) := by omega
        simpa [z6, BinOp.eval, h1, h2, hsub] using
          ExecBounded.bin (w := w) (L := L) (f := .sub) (d := sStep) (i := sStep) (j := 15)
            (x := z5) (by
              rw [h1, h2]
              exact hfitL.of_le (by
                have hst : steps ≤ steps * R := Nat.le_mul_of_pos_right steps hR
                simp only [BinOp.eval]; omega))
      have hbody : ExecBounded w L walkStepBody u z6 (28 * (m + steps * R) + 40) := by
        unfold walkStepBody
        refine (hz0_exec.seq (hz1.seq (hz2.seq (hz3.seq (hz4.seq (hz5.seq hz6)))))).mono ?_
        have hmj : m + j * R + R ≤ m + steps * R := by
          have : (j + 1) * R ≤ steps * R := Nat.mul_le_mul_right R (by omega)
          have hmul : (j + 1) * R = j * R + R := Nat.succ_mul j R
          omega
        omega
      have hz6_Mod : Modifies Fwin x.mem z6.mem := by
        intro a ha
        have hnotin_dst : a ∉ (Block.mk (u.regs sWinNxt) (2 * (m + j * R + R) + 1)).footprint := by
          intro hm
          apply ha
          simp only [Fwin, Finset.mem_union, Block.mem_footprint, Block.Owns] at hm ⊢
          have hlen2 : 2 * (m + j * R + R) + 1 ≤ maxWinLen := by
            have : (j + 1) * R ≤ steps * R := Nat.mul_le_mul_right R (by omega)
            have hmul : (j + 1) * R = j * R + R := Nat.succ_mul j R
            omega
          rcases upair with ⟨_, hn⟩ | ⟨_, hn⟩ <;> rw [hn] at hm
          · right; omega
          · left; omega
        have h1 : z6.mem a = u.mem a := by
          change z0.mem a = u.mem a
          rw [hz0_mem]
          exact hwy_Mod a hnotin_dst
        exact h1.trans (uMod a ha)
      have hz6_B : HoldsDeBruijnGraph tableBase R h z6.mem := by
        intro e he
        have ha1 : tableBase + 2 * e ∉ Fwin := htable_not_Fwin _ (by omega) (by
          have : 2 ^ (2 * R + 1) = 2 * 2 ^ (2 * R) := by ring
          omega)
        have ha2 : tableBase + 2 * e + 1 ∉ Fwin := htable_not_Fwin _ (by omega) (by
          have : 2 ^ (2 * R + 1) = 2 * 2 ^ (2 * R) := by ring
          omega)
        have hm1 : z6.mem (tableBase + 2 * e) = x.mem (tableBase + 2 * e) := hz6_Mod _ ha1
        have hm2 : z6.mem (tableBase + 2 * e + 1) = x.mem (tableBase + 2 * e + 1) := hz6_Mod _ ha2
        rw [hm1, hm2]
        exact hB e he
      have hIz6 : I (j + 1) z6 := by
        refine ⟨by omega, hz6_B, ?_, ?_,
          by wram_simp [z6, z5, z4, z3, z2, z1, hz0_T],
          by wram_simp [z6, z5, z4, z3, z2, z1, hz0_2R],
          by wram_simp [z6, z5, z4, z3, z2, z1, hz0_V],
          by wram_simp [z6, z5, z4],
          ?_, ?_, by wram_simp [z6], hz6_Mod, ?_⟩
        · have hz6_cur : z6.regs sWinCur = u.regs sWinNxt := by wram_simp [z6, z5, z4, z3, z2]
          have hz6_mem : z6.mem = wy.mem := hz0_mem
          rw [hz6_cur, hz6_mem, Function.iterate_succ_apply']
          have hrad : m + (j + 1) * R = m + j * R + R := by rw [Nat.succ_mul]; omega
          rw [hrad]; exact hwy_Win
        · rcases upair with ⟨hc, hn⟩ | ⟨hc, hn⟩
          · right; constructor <;> wram_simp [z6, z5, z4, z3, z2, z1, hc, hn]
          · left; constructor <;> wram_simp [z6, z5, z4, z3, z2, z1, hc, hn]
        · have hz6_bg : z6.regs sBg = (backgroundStep h (backgroundAt h bg₀ j)).toNat := by
            wram_simp [z6, z5, z4, z3, z2, z1, hz0_Bg]
          rw [hz6_bg, backgroundAt_succ]
        · have hz6_len : z6.regs sWinLen = 2 * (m + j * R + R) + 1 := by
            wram_simp [z6, z5, z4, z3, z2, z1, hz0_L]
          rw [hz6_len]; ring
        · intro i hi
          have hnot_wm : ∀ k : Fin 12, walkMap k ≠ i := by
            intro k h; subst h; revert hi; fin_cases k <;> decide
          have hnot_14 : i ≠ 14 := by intro h; subst h; revert hi; decide
          have hnot_cur : i ≠ sWinCur := by intro h; subst h; revert hi; decide
          have hnot_nxt : i ≠ sWinNxt := by intro h; subst h; revert hi; decide
          have hnot_16 : i ≠ 16 := by intro h; subst h; revert hi; decide
          have hnot_15 : i ≠ 15 := by intro h; subst h; revert hi; decide
          have hnot_step : i ≠ sStep := by intro h; subst h; revert hi; decide
          have : z6.regs i = z0.regs i := by
            wram_simp [z6, z5, z4, z3, z2, z1, hnot_step, hnot_15, hnot_16,
              hnot_nxt, hnot_cur, hnot_14]
          rw [this, hz0_frame i hnot_wm, uKeep i hi]
      have hc : (Cond.lt 16 sStep).Holds u := by
        simp only [Cond.Holds, u16, uStep]; omega
      obtain ⟨y, hy, hIy⟩ := ih (j + 1) z6 (by omega) hIz6
      exact ⟨y, (ExecBounded.loop_iter hc hbody hy).mono (by
        have hstep_eq : (rem + 1) * (28 * (m + steps * R) + 42) =
            rem * (28 * (m + steps * R) + 42) + (28 * (m + steps * R) + 42) := by ring
        omega), hIy⟩
  obtain ⟨y, hy, hIy⟩ := haux steps 0 x (by omega) hI0
  obtain ⟨_, _, hWinF, hpairF, _, _, _, _, hBgF, hLenF, _, hModF, hKeepF⟩ := hIy
  exact ⟨y, hy, hWinF, hpairF, hBgF, hLenF, hModF, hKeepF⟩

end FastSim

end Papers.arxiv_2409_07065
