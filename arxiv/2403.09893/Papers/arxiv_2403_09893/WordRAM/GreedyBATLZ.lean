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

public import Papers.arxiv_2403_09893.WordRAM.GreedyBATLZRealize
public import Papers.arxiv_2403_09893.WordRAM.GeomLinear
public import Papers.arxiv_2403_09893.WordRAM.GeomFast
public import Papers.arxiv_2403_09893.Examples
public import CslibFrontier.Computability.WordRAM.Realization.Program.Standard

import CslibFrontier.DataStructure.Memory.Frame
import Mathlib.Tactic.Ring

/-!
# Theorem 1: Word-RAM Greedy BAT-LZ Parsing (`arXiv:2403.09893`, Theorem 1)

This module instantiates the polymorphic Word-RAM Greedy BAT-LZ driver `greedyBATLZProg` with
both dynamic 5-sided geometric data structures of Section 5:

1. **Linear-space variant (`greedyBATLZLinearProg`, using `Geom1Work`):** computes a greedy
   BAT-LZ parse of `T[0..n-1]` in `≤ 34 * (n + 1)` words of space (`O(n)` words) and
   `O(n log³ n)` Word-RAM instructions.
2. **Fast-time variant (`greedyBATLZFastProg`, using `Geom2Work`):** computes a greedy BAT-LZ
   parse of `T[0..n-1]` in `≤ 72 * (n * (Nat.log 2 n + 1) + 1)` words of space (`O(n log n)` words)
   and `O(n log² n)` Word-RAM instructions.

Lifting both certified `Realizes .exact` clients through
`Realizes.exists_standard_basis_init_program_state_from_words` and `stripRand` yields deterministic,
width-blind standard Word-RAM programs (`Cslib.WordRAM.Program .standard r`) establishing
**Theorem 1 (`main.tex:473–476`)**.

## Main definitions

* `greedyBATLZLinearProg`, `GreedyBATLZLinearSafe`, `greedyBATLZLinearWork`: `O(n)`-space,
  `O(n log³ n)`-time Greedy BAT-LZ memory-client program and bounds.
* `greedyBATLZFastProg`, `GreedyBATLZFastSafe`, `greedyBATLZFastWork`: `O(n log n)`-space,
  `O(n log² n)`-time Greedy BAT-LZ memory-client program and bounds.

## Main results

* `greedyBATLZLinearProg_realizes`, `greedyBATLZLinearProg_spec`: Word-RAM realization and full
  space/time/correctness specification for the linear-space variant.
* `greedyBATLZFastProg_realizes`, `greedyBATLZFastProg_spec`: Word-RAM realization and full
  space/time/correctness specification for the fast-time variant.
* `greedy_batlz_linear_space`, `greedy_batlz_fast_time`, `greedy_batlz_theorem`: **Theorem 1
  (`main.tex:473–476`)** on the deterministic width-blind standard Word RAM.
* `greedy_batlz_theorem_witness`: concrete non-vacuity witness on `"alabaralalabarda$"` (`c = 2`).
-/

public section

namespace Papers.arxiv_2403_09893

open Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.DataStructure
open Cslib.Algorithms.Lean.SuffixArray
open StateTransitionSpec (clientResult_bind clientState_bind clientResult_pure clientState_pure)

/-! ## Helper Congruence, Log, and Unallocated-Memory Lemmas -/

private theorem geomVal_congr {L : ℕ} {S : List ℕ} {D₁ D₂ : ℕ → ℕ}
    (hD : ∀ r < S.length, D₁ r = D₂ r) (l : ℕ) :
    geomVal L S D₁ l = geomVal L S D₂ l := by
  funext pos
  by_cases hlt : pos < S.length
  · rw [geomVal_of_lt hlt, geomVal_of_lt hlt]
    have hmem := List.getElem_mem (l := wmLevel L S l) (n := pos)
      (by rw [length_wmLevel]; exact hlt)
    have hmem0 := (wmLevel_perm L S l).mem_iff.mp hmem
    have hcol : ((wmLevel L S l)[pos]'(by rw [length_wmLevel]; exact hlt)).1 < S.length :=
      List.mem_range.mp (List.of_mem_zip hmem0).1
    rw [hD _ hcol]
  · rw [geomVal_of_ge (by omega), geomVal_of_ge (by omega)]

private theorem geom1Valid_congr {g1 : Geom1Work} {S : List ℕ} {D₁ D₂ : ℕ → ℕ} {s : Memory.State}
    (hv : Geom1Valid g1 S D₁ s) (hD : ∀ r < S.length, D₁ r = D₂ r) :
    Geom1Valid g1 S D₂ s where
  hWM := hv.hWM
  hpowL := hv.hpowL
  hwordsH := hv.hwordsH
  hbH := hv.hbH
  hbBuf := hv.hbBuf
  hfr := hv.hfr
  hD_le := fun j hj => by rw [← hD j (hv.hWM.hn_eq.symm ▸ hj)]; exact hv.hD_le j hj
  hDbot := fun pos hpos => by
    have hmem := List.getElem_mem (l := wmLevel g1.wm.L S g1.wm.L) (n := pos)
      (by rw [length_wmLevel, hv.hWM.hn_eq]; exact hpos)
    have hcol : ((wmLevel g1.wm.L S g1.wm.L)[pos]'(by
        rw [length_wmLevel, hv.hWM.hn_eq]; exact hpos)).1 < S.length :=
      List.mem_range.mp (List.of_mem_zip ((wmLevel_perm g1.wm.L S g1.wm.L).mem_iff.mp hmem)).1
    rw [← hD _ hcol]; exact hv.hDbot pos hpos
  hH_lt := hv.hH_lt
  hHeap := fun l hl => by rw [← geomVal_congr hD l]; exact hv.hHeap l hl

private theorem geom2Valid_congr {g2 : Geom2Work} {S : List ℕ} {D₁ D₂ : ℕ → ℕ} {s : Memory.State}
    (hv : Geom2Valid g2 S D₁ s) (hD : ∀ r < S.length, D₁ r = D₂ r) :
    Geom2Valid g2 S D₂ s where
  hWM := hv.hWM
  hpowL := hv.hpowL
  hstride := hv.hstride
  hbMax := hv.hbMax
  hbArg := hv.hbArg
  hbBuf := hv.hbBuf
  hfr := hv.hfr
  hD_le := fun j hj => by rw [← hD j (hv.hWM.hn_eq.symm ▸ hj)]; exact hv.hD_le j hj
  hMax := fun l hl node hn1 hn2 => by
    rw [← geomVal_congr hD l]; exact hv.hMax l hl node hn1 hn2
  hArg := fun l hl node hn1 hn2 => by
    rw [← geomVal_congr hD l]; exact hv.hArg l hl node hn1 hn2

private theorem mem_init_eq_zero_of_ge_frontier (words : List ℕ) {a : ℕ}
    (ha : (Memory.State.init words).frontier ≤ a) :
    (Memory.State.init words).mem a = 0 := by
  have hfr : (Memory.State.init words).frontier = words.length + 1 := rfl
  rw [hfr] at ha
  change (if a = 0 then words.length else words.getD (a - 1) 0) = 0
  have ha0 : a ≠ 0 := by omega
  simp only [ha0, ↓reduceIte, List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_none (by omega)]
  rfl

private theorem isGreedyBATLZParse_nil (c : ℕ) : IsGreedyBATLZParse c ([] : List ℕ) [] :=
  ⟨⟨⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩, fun _ h => absurd h List.not_mem_nil⟩,
    fun _ h => absurd h (Nat.not_lt_zero _)⟩

private theorem buildSAWork_le {n L g : ℕ} (hn : 0 < n) (hL : L ≤ g) (hg : 1 ≤ g) :
    buildSAWork ⟨3, n, L⟩ ≤ 7 * (n * (g * g)) := by
  rw [buildSAWork_eq_poly]; dsimp only
  have h1 : 2 * n + 1 ≤ 3 * n := by omega
  have h2 : L * (2 * n + 1) ≤ 3 * (n * g) := by
    calc L * (2 * n + 1) ≤ g * (3 * n) := Nat.mul_le_mul hL h1
      _ = 3 * (n * g) := by ring
  have h3 : L * (2 * n + 1) ≤ 3 * (n * (g * g)) := by
    calc L * (2 * n + 1) ≤ 3 * (n * g) := h2
      _ = 3 * (n * (g * 1)) := by ring
      _ ≤ 3 * (n * (g * g)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left g hg))
  have h4 : L * (L * (2 * n + 1) + 1) ≤ 4 * (n * (g * g)) := by
    have hsub : L * (2 * n + 1) + 1 ≤ 4 * (n * g) := by
      have : 1 ≤ n * g := Nat.mul_pos hn hg
      omega
    calc L * (L * (2 * n + 1) + 1) ≤ g * (4 * (n * g)) := Nat.mul_le_mul hL hsub
      _ = 4 * (n * (g * g)) := by ring
  omega

private theorem greedyBATLZProg_empty_spec {G : Type} {w : ℕ}
    (buildG : WMArgs × ℕ → Memory.Prog G)
    (queryP : G × GeomQuery → Memory.Prog (ℕ × ℕ))
    (updateP : G × (ℕ × ℕ) → Memory.Prog ℕ)
    (BSafe : ℕ → WMArgs × ℕ → Memory.State → Prop)
    (QSafe : ℕ → G × GeomQuery → Memory.State → Prop)
    (USafe : ℕ → G × (ℕ × ℕ) → Memory.State → Prop)
    (bWork : WMArgs × ℕ → ℕ) (qWork uWork : G → ℕ)
    (c : ℕ) (hfit4 : Fits w 4) :
    let s₀ := Memory.State.init (encodeBATLZInput c [])
    let p := greedyBATLZProg buildG queryP updateP (c, 0)
    let bOut := (Memory.spec 0).clientResult s₀ p
    let s' := (Memory.spec 0).clientState s₀ p
    GreedyBATLZSafe buildG queryP updateP BSafe QSafe USafe w (c, 0) s₀ ∧
      (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ p) ∧
      s'.frontier = 4 ∧
      memoryCost p s₀ + greedyBATLZWork buildG bWork qWork uWork (c, 0) s₀ = 5 ∧
      ∃ ps : List (Phrase ℕ),
        IsGreedyBATLZParse c [] ps ∧
        outputList s'.mem bOut = encodePhrases ps ∧
        Fits w (bOut + (encodePhrases ps).length) := by
  dsimp only
  set s₀ := Memory.State.init (encodeBATLZInput c [])
  have hfr0 : s₀.frontier = 3 := (mem_init_encodeBATLZInput c []).1
  have hfit0 : Fits w 0 := hfit4.of_le (by decide)
  have hfit1 : Fits w 1 := hfit4.of_le (by decide)
  have hst : (Memory.spec 0).clientState s₀ (greedyBATLZProg buildG queryP updateP (c, 0)) =
      ⟨Function.update s₀.mem 3 0, 4⟩ := by
    rw [greedyBATLZProg_of_zero buildG queryP updateP rfl,
      clientState_bind, clientState_allocDirty, clientResult_allocDirty,
      clientState_bind, clientState_write, clientState_pure, hfr0]
  have hres :
      (Memory.spec 0).clientResult s₀ (greedyBATLZProg buildG queryP updateP (c, 0)) = 3 := by
    rw [greedyBATLZProg_of_zero buildG queryP updateP rfl,
      clientResult_bind, clientState_allocDirty, clientResult_allocDirty,
      clientResult_bind, clientState_write, clientResult_pure, hfr0]
  have hvh : (Memory.spec w).ValidHistory s₀
      ((Memory.spec w).clientHistory s₀ (greedyBATLZProg buildG queryP updateP (c, 0))) := by
    rw [greedyBATLZProg_of_zero buildG queryP updateP rfl]
    refine validHistory_allocDirty_bind (by rw [hfr0]; exact hfit4) ?_
    exact validHistory_write_bind (by dsimp only; rw [hfr0]; omega) hfit0 (validHistory_pure w _ _)
  have hmc : memoryCost (greedyBATLZProg buildG queryP updateP (c, 0)) s₀ = 2 := by
    rw [greedyBATLZProg_of_zero buildG queryP updateP rfl,
      memoryCost_bind', memoryCost_allocDirty, clientState_allocDirty, clientResult_allocDirty,
      memoryCost_bind', memoryCost_write, clientState_write, memoryCost_pure]
  have hwk : greedyBATLZWork buildG bWork qWork uWork (c, 0) s₀ = 3 :=
    greedyBATLZWork_of_zero buildG bWork qWork uWork rfl s₀
  refine ⟨⟨hfit0, hfit1, by simp⟩, hvh, by rw [hst], by rw [hmc, hwk], [],
    isGreedyBATLZParse_nil c, ?_, ?_⟩
  · rw [hst, hres]
    exact outputList_eq_encodePhrases (ps := []) (by simp) (fun _ h => absurd h (Nat.not_lt_zero _))
  · rw [hres, encodePhrases_nil, List.length_nil, add_zero]
    exact hfit4.of_le (by decide)

/-! ## Variant 1: `O(n)`-Space, `O(n log³ n)`-Time Greedy BAT-LZ -/

/-- `O(n)`-space, `O(n log³ n)`-time Greedy BAT-LZ memory-client program (Theorem 1, part 1). -/
@[expose] def greedyBATLZLinearProg : ℕ × ℕ → Memory.Prog ℕ :=
  greedyBATLZProg buildGeom1Prog query5Sided1Prog update1Prog

/-- Domain predicate for `greedyBATLZLinearProg`. -/
@[expose] def GreedyBATLZLinearSafe : ℕ → ℕ × ℕ → Memory.State → Prop :=
  GreedyBATLZSafe buildGeom1Prog query5Sided1Prog update1Prog
    BuildGeom1Safe Query5Sided1Safe Update1Safe

/-- Local work function for `greedyBATLZLinearProg`. -/
@[expose] def greedyBATLZLinearWork : ℕ × ℕ → Memory.State → ℕ :=
  greedyBATLZWork buildGeom1Prog
    (fun x => (x.1.L + 1) * (x.2 / x.1.L + 1))
    (fun g1 => 2 * g1.wm.L * ((g1.wm.L + 1) * (g1.wm.L + g1.wm.L + 6) + 1))
    (fun g1 => (g1.wm.L + 1) * (g1.wm.L * (g1.wm.L + g1.wm.L + 5) + 1))

/-- Uniform Word-RAM realization certificate for `greedyBATLZLinearProg`. -/
theorem greedyBATLZLinearProg_realizes :
    Realizes .exact greedyBATLZLinearProg (appendWords wordWords wordWords) wordWords
      GreedyBATLZLinearSafe greedyBATLZLinearWork :=
  greedyBATLZProg_realizes encGeom1Work buildGeom1Prog query5Sided1Prog update1Prog
    BuildGeom1Safe Query5Sided1Safe Update1Safe
    (fun x => (x.1.L + 1) * (x.2 / x.1.L + 1))
    (fun g1 => 2 * g1.wm.L * ((g1.wm.L + 1) * (g1.wm.L + g1.wm.L + 6) + 1))
    (fun g1 => (g1.wm.L + 1) * (g1.wm.L * (g1.wm.L + g1.wm.L + 5) + 1))
    buildGeom1Prog_realizes query5Sided1Prog_realizes update1Prog_realizes

/-- **End-to-end memory-client specification for Variant 1 (`O(n)` words space,
`O(n log³ n)` work + memory ops):** for any `c > 0` and text `T : List ℕ` fitting in `w`-bit words
with `Fits w (34 * (T.length + 1))`, `greedyBATLZLinearProg (c, T.length)` runs cleanly in
`≤ 34 * (T.length + 1)` words of space and `≤ 900 * (T.length * (Nat.log 2 T.length + 1) ^ 3 + 1)`
total cost, outputting `encodePhrases ps` for a genuine `IsGreedyBATLZParse c T ps`. -/
theorem greedyBATLZLinearProg_spec {w c : ℕ} {T : List ℕ} (hc : 0 < c)
    (hin : InputFits w (encodeBATLZInput c T)) (hfit_sp : Fits w (34 * (T.length + 1))) :
    let s₀ := Memory.State.init (encodeBATLZInput c T)
    let p := greedyBATLZLinearProg (c, T.length)
    let bOut := (Memory.spec 0).clientResult s₀ p
    let s' := (Memory.spec 0).clientState s₀ p
    GreedyBATLZLinearSafe w (c, T.length) s₀ ∧
      (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ p) ∧
      s'.frontier ≤ 34 * (T.length + 1) ∧
      memoryCost p s₀ + greedyBATLZLinearWork (c, T.length) s₀ ≤
        900 * (T.length * (Nat.log 2 T.length + 1) ^ 3 + 1) ∧
      ∃ ps : List (Phrase ℕ),
        IsGreedyBATLZParse c T ps ∧
        outputList s'.mem bOut = encodePhrases ps ∧
        Fits w (bOut + (encodePhrases ps).length) := by
  dsimp only
  by_cases hn0 : T.length = 0
  · have hTnil : T = [] := List.eq_nil_of_length_eq_zero hn0
    subst hTnil
    have h4 : Fits w 4 := hfit_sp.of_le (by decide)
    obtain ⟨hs, hv, hfr, hcost, ps, hgp, hout, hfitO⟩ :=
      greedyBATLZProg_empty_spec buildGeom1Prog query5Sided1Prog update1Prog
        BuildGeom1Safe Query5Sided1Safe Update1Safe
        (fun x => (x.1.L + 1) * (x.2 / x.1.L + 1))
        (fun g1 => 2 * g1.wm.L * ((g1.wm.L + 1) * (g1.wm.L + g1.wm.L + 6) + 1))
        (fun g1 => (g1.wm.L + 1) * (g1.wm.L * (g1.wm.L + g1.wm.L + 5) + 1)) c h4
    refine ⟨hs, hv, ?_, ?_, ps, hgp, hout, hfitO⟩
    · change ((Memory.spec 0).clientState _ (greedyBATLZProg _ _ _ (c, 0))).frontier ≤ 34 * (0 + 1)
      omega
    · change memoryCost (greedyBATLZProg _ _ _ (c, 0)) _ +
        greedyBATLZWork _ _ _ _ (c, 0) _ ≤ 900 * (0 * (Nat.log 2 0 + 1) ^ 3 + 1)
      omega
  · set s₀ := Memory.State.init (encodeBATLZInput c T)
    set n := T.length
    have hn : 0 < n := Nat.pos_of_ne_zero hn0
    obtain ⟨hfr0_raw, _, _, hT0⟩ := mem_init_encodeBATLZInput c T
    have hfr0 : s₀.frontier = n + 3 := hfr0_raw
    have hfit_c : Fits w c := hin.2 c (mem_encodeBATLZInput_c c T)
    have hfit_T : ∀ k < n, Fits w (s₀.mem (3 + k)) := fun k hk => by
      have hget : s₀.mem (3 + k) = T[k] := by
        have := congrArg (fun xs => xs[k]?) hT0
        rw [List.getElem?_eq_getElem (by rw [length_memSlice]; exact hk), getElem_memSlice,
          List.getElem?_eq_getElem hk] at this
        exact Option.some.inj this
      rw [hget]; exact hin.2 T[k] (mem_encodeBATLZInput_of_mem (List.getElem_mem hk))
    have hfit0 : Fits w 0 := hfit_sp.of_le (Nat.zero_le _)
    have hfit1 : Fits w 1 := hfit_sp.of_le (by omega)
    have hfit2 : Fits w 2 := hfit_sp.of_le (by omega)
    have hfit3 : Fits w 3 := hfit_sp.of_le (by omega)
    -- Step 1: computeWMParamsProg
    obtain ⟨hsWP, hvWP, hmcWP, hstWP, hL_eq, hpowL_eq, hh_eq, hpowH_eq, hwb_eq⟩ :=
      computeWMParamsProg_spec (w := w) hn s₀ (hfit_sp.of_le (by omega)) (hfit_sp.of_le (by omega))
    set wp := (Memory.spec 0).clientResult s₀ (computeWMParamsProg n)
    set s1 := (Memory.spec 0).clientState s₀ (computeWMParamsProg n)
    have hs1_eq : s1 = s₀ := hstWP
    have hL_pos : 0 < wp.L := by rw [hL_eq]; exact wmLevels_pos n
    have hL_le_n : wp.L ≤ n := by rw [hL_eq]; exact wmLevels_le_self hn
    have hn_le_pow : n ≤ 2 ^ wp.L := by rw [hL_eq]; exact le_two_pow_wmLevels n
    have hpow_le : 2 ^ wp.L ≤ 2 * n := by rw [hL_eq]; exact two_pow_wmLevels_le hn
    -- Step 2: buildSAProg
    let saArgs : SAArgs := ⟨3, n, wp.L⟩
    obtain ⟨hsSA, hvSA, hmcSA, hfr2, hpre2, hws_n, hws_tBase, _, hvSA_w, hsa, hisa⟩ :=
      buildSAProg_spec (w := w) saArgs s1
        (by dsimp only [saArgs]; rw [hs1_eq, hfr0]; omega)
        hn_le_pow
        (hfit_sp.of_le (by dsimp only [saArgs]; rw [hs1_eq, hfr0]; omega))
        (hfit_sp.of_le (by dsimp only [saArgs]; omega))
        hfit1 (fun i hi => by dsimp only [saArgs]; rw [hs1_eq]; exact hfit_T i hi)
    dsimp only [saArgs] at hws_n hws_tBase
    set ws := (Memory.spec 0).clientResult s1 (buildSAProg saArgs)
    set s2 := (Memory.spec 0).clientState s1 (buildSAProg saArgs)
    set sa := memSlice s2.mem ws.bSA n
    have hT1 : memSlice s1.mem 3 n = T := by rw [hs1_eq]; exact hT0
    have hsa_T : IsSuffixArray T sa := by rw [← hT1]; exact hsa
    have hsa_len : sa.length = n := hsa_T.length_eq
    have hsa_lt : ∀ y ∈ sa, y < 2 ^ wp.L := fun y hy =>
      lt_of_lt_of_le (hsa_T.mem_iff.mp hy) hn_le_pow
    have hfr2_eq : s2.frontier = 6 * n + 3 := by
      dsimp only [saArgs] at hfr2; rw [hfr2, hs1_eq, hfr0]; omega
    -- Step 3: buildGeom1Prog
    let gArgs : WMArgs := ⟨ws.bSA, n, wp.L, wp.h, wp.powH, wp.wordsB⟩
    have hbSA_fr2 : ws.bSA + n ≤ s2.frontier := by
      have := hvSA_w.hbTmp; have := hvSA_w.hbISA; have := hvSA_w.hbK1; have := hvSA_w.hbK2
      have := hvSA_w.hfr; omega
    obtain ⟨hsG1, hvG1, hmcG1, hfr3_le, hpre3, hvG1_init, hg1_L, hg1_pop⟩ :=
      buildGeom1Prog_spec (w := w) gArgs wp.powL sa s2
        hsa_len hn hL_eq hh_eq hpowH_eq hwb_eq hpowL_eq hsa_lt hbSA_fr2
        (fun i hi => by dsimp only [gArgs, sa]; rw [getElem_memSlice])
        (hfit_sp.of_le (by dsimp only [gArgs]; omega))
        (hfit_sp.of_le (by dsimp only [gArgs]; omega))
        hfit1
    dsimp only [gArgs] at hfr3_le hg1_L
    set g1 := (Memory.spec 0).clientResult s2 (buildGeom1Prog (gArgs, wp.powL))
    set s3 := (Memory.spec 0).clientState s2 (buildGeom1Prog (gArgs, wp.powL))
    -- Step 4: allocate bC and bOut
    set bC := s3.frontier
    set bOut := bC + n
    let s4 : Memory.State := ⟨s3.mem, bOut + (3 * n + 1)⟩
    have hfr2_le_fr3 : s2.frontier ≤ s3.frontier := by
      have := hvG1_init.hWM.hbB; have := hvG1_init.hWM.hbBR; have := hvG1_init.hWM.hbZ
      have := hvG1_init.hWM.hbDbot; have := hvG1_init.hbH; have := hvG1_init.hbBuf
      have := hvG1_init.hfr; omega
    have hfr4_le : s4.frontier ≤ 34 * (n + 1) := by dsimp only [s4, bOut, bC]; omega
    have hfit_fr4 : Fits w s4.frontier := hfit_sp.of_le hfr4_le
    -- Step 5: greedyLoopProg
    let env : GreedyEnv := ⟨c, n, wp.L, 3, ws.bSA, ws.bISA, bC, bOut⟩
    have hT_mem4 : memSlice s4.mem 3 n = T := by
      rw [← hT0]
      exact memSlice_congr fun k hk => by
        dsimp only [s4]; rw [hpre3 _ (by omega), hpre2 _ (by rw [hs1_eq, hfr0]; omega), hs1_eq]
    have hSA_mem4 : memSlice s4.mem ws.bSA n = sa :=
      memSlice_congr fun k hk => by dsimp only [s4]; rw [hpre3 _ (by omega)]
    have hISA_fr2 : ws.bISA + n ≤ s2.frontier := by
      have := hvSA_w.hbK1; have := hvSA_w.hbK2; have := hvSA_w.hfr; omega
    have hISA_mem4 : ∀ s < n, s4.mem (ws.bISA + s) = (rankArray n sa)[s]! := fun s hs => by
      dsimp only [s4]; rw [hpre3 _ (by omega)]; exact hisa s hs
    have hT_le_bSA : 3 + n ≤ ws.bSA := by have := hvSA_w.htBase; omega
    have hSA_le_ISA : ws.bSA + n ≤ ws.bISA := by
      have := hvSA_w.hbTmp; have := hvSA_w.hbISA; omega
    have hG1_s4 : Geom1Valid g1 sa (fun _ => n) s4 :=
      hvG1_init.of_frame (by dsimp only [s4, bOut, bC]; omega) (fun _ _ _ => rfl)
    have hg1_n : g1.wm.n = n := by rw [← hvG1_init.hWM.hn_eq, hsa_len]
    have hg1_fr3 : g1.bBuf + 8 * g1.wm.L ≤ s3.frontier := hvG1_init.hfr
    have hg1_2pow : Fits w (2 * g1.powL) :=
      hfit_sp.of_le (by rw [hvG1_init.hpowL, hg1_L]; omega)
    set qCost1 := 28 * wp.L * wp.L * wp.L + 32 * wp.L * wp.L + 44 * wp.L + 8
    set uCost1 := (wp.L + 1) * (14 * wp.L * wp.L + 4 * wp.L + 6) + 6 * wp.L + 1
    obtain ⟨hsLp, hvLp, hmcLp, hfrLp, _, _, ps, hgreedy, houtCnt, hps_le, hOutMem⟩ :=
      greedyLoopProg_spec query5Sided1Prog update1Prog Geom1Valid Query5Sided1Safe Update1Safe
        s2.frontier s3.frontier qCost1 uCost1 env g1 T sa s4 hc hn rfl hn_le_pow
        (by dsimp only [env, s4, bOut, bC]; omega)
        (by dsimp only [env, s4, bOut, bC]; omega)
        (by dsimp only [env, s4, bOut, bC]; omega)
        (by dsimp only [env, s4, bOut, bC]; omega)
        (by dsimp only [env, s4, bOut, bC]; omega)
        hT_mem4 hSA_mem4 hsa_T hISA_mem4
        (Or.inr (by dsimp only [env]; omega))
        (Or.inr (by dsimp only [env]; omega))
        (Or.inr (by dsimp only [env]; omega))
        (Or.inl (by dsimp only [env, bC]; omega))
        (Or.inl (by dsimp only [env, bOut, bC]; omega))
        (Or.inr (by dsimp only [env, bC]; omega))
        (Or.inr (by dsimp only [env, bC]; omega))
        (Or.inr (by dsimp only [env, bC]; omega))
        (Or.inl (by dsimp only [env, bOut, bC]; omega))
        (Or.inr (by dsimp only [env, bOut, bC]; omega))
        (Or.inr (by dsimp only [env, bOut, bC]; omega))
        (Or.inr (by dsimp only [env, bOut, bC]; omega))
        hfit_fr4 hfit_c (hfit_sp.of_le (by dsimp only [env]; omega)) hfit3
        (fun k hk => by
          dsimp only [env, s4] at hk ⊢
          rw [hpre3 _ (by omega), hpre2 _ (by rw [hs1_eq, hfr0]; omega), hs1_eq]
          exact hfit_T k hk)
        hG1_s4
        (fun D t1 t2 hv hfr hm =>
          hv.of_frame (le_of_eq hfr.symm) fun a ha1 ha2 =>
            hm a (by rw [← hg1_pop]; exact ha1) (by omega))
        (fun D1 D2 t hv hD => geom1Valid_congr hv hD)
        (fun D q t hv hfr hx1 hx2 hy2 _ => by
          obtain ⟨hqs, hqv, hqm, hqfr, hqframe, hqv', hqb, hq1, hq2⟩ :=
            query5Sided1Prog_spec g1 sa D q t hv hx1 (by rw [hg1_n]; exact hx2)
              (by rw [hg1_L]; exact hy2) (hfr.symm ▸ hfit_fr4) hg1_2pow hfit2
          refine ⟨hqs, hqv, by rw [hg1_L] at hqm; exact hqm, hqfr, fun a ha => ?_, hqv', hqb,
            hq1, hq2⟩
          apply hqframe a
          intro ⟨h1, h2⟩; apply ha
          have := hv.hWM.hbB; have := hv.hWM.hbBR; have := hv.hWM.hbZ; have := hv.hWM.hbDbot
          have := hv.hbH; have := hv.hbBuf; omega)
        (fun D j nv t hv hfr hj hnv => by
          obtain ⟨hus, huv, hum, hufr, huframe, huv'⟩ :=
            update1Prog_spec g1 sa D t hv (j := j) (newVal := nv)
              (by rw [hg1_n]; exact hj) (by rw [hg1_n]; exact hnv)
              (hfr.symm ▸ hfit_fr4) hg1_2pow hfit2
          refine ⟨hus, huv, by rw [hg1_L] at hum; exact hum, hufr, fun a ha => ?_, huv'⟩
          apply huframe a
          intro ⟨h1, h2⟩; apply ha
          have := hv.hWM.hbB; have := hv.hWM.hbBR; have := hv.hWM.hbZ; have := hv.hWM.hbDbot
          have := hv.hbH; have := hv.hbBuf; omega)
    dsimp only [env] at hps_le
    set st' := (Memory.spec 0).clientResult s4 (greedyLoopProg query5Sided1Prog update1Prog env g1)
    set s5 := (Memory.spec 0).clientState s4 (greedyLoopProg query5Sided1Prog update1Prog env g1)
    -- Step 6: write header and assemble end-to-end result
    have hfit_out : Fits w (3 * st'.outCnt) := hfit_sp.of_le (by rw [houtCnt]; omega)
    have hst_all : (Memory.spec 0).clientState s₀ (greedyBATLZLinearProg (c, n)) =
        ⟨Function.update s5.mem bOut (3 * st'.outCnt), s5.frontier⟩ := by
      unfold greedyBATLZLinearProg
      rw [greedyBATLZProg_of_ne_zero _ _ _ hn0]
      rw [clientState_bind, clientState_bind, clientState_bind, clientState_bind,
        clientState_allocDirty, clientResult_allocDirty, clientState_bind, clientState_allocDirty,
        clientResult_allocDirty, clientState_bind, clientState_bind, clientState_write,
        clientState_pure]
    have hres_all : (Memory.spec 0).clientResult s₀ (greedyBATLZLinearProg (c, n)) = bOut := by
      unfold greedyBATLZLinearProg
      rw [greedyBATLZProg_of_ne_zero _ _ _ hn0]
      rw [clientResult_bind, clientResult_bind, clientResult_bind, clientResult_bind,
        clientState_allocDirty, clientResult_allocDirty, clientResult_bind, clientState_allocDirty,
        clientResult_allocDirty, clientResult_bind, clientResult_bind, clientState_write,
        clientResult_pure]
    have hvh_all : (Memory.spec w).ValidHistory s₀
        ((Memory.spec w).clientHistory s₀ (greedyBATLZLinearProg (c, n))) := by
      unfold greedyBATLZLinearProg
      rw [greedyBATLZProg_of_ne_zero _ _ _ hn0]
      refine validHistory_bind_step hvWP (validHistory_bind_step hvSA
        (validHistory_bind_step hvG1 ?_))
      refine validHistory_allocDirty_bind (hfit_sp.of_le (by
        change s3.frontier + n ≤ 34 * (n + 1); omega)) ?_
      refine validHistory_allocDirty_bind (hfit_sp.of_le (by
        change s3.frontier + n + (3 * n + 1) ≤ 34 * (n + 1); omega)) ?_
      refine validHistory_bind_step hvLp ?_
      exact validHistory_write_bind (by
        change bOut < s5.frontier; rw [hfrLp]; dsimp only [s4, bOut, bC]; omega) hfit_out
        (validHistory_pure w _ _)
    -- Arithmetic cost bound: ≤ 900 * (n * (Nat.log 2 n + 1) ^ 3 + 1)
    set g := Nat.log 2 n + 1
    have hg_pos : 1 ≤ g := Nat.succ_pos _
    have hL_le_g : wp.L ≤ g := by rw [hL_eq]; exact wmLevels_le_log_add_one n
    have hg_le_g2 : g ≤ g * g := Nat.le_mul_of_pos_right g hg_pos
    have hg2_le_g3 : g * g ≤ g * g * g := Nat.le_mul_of_pos_right (g * g) hg_pos
    have hg_le_g3 : g ≤ g * g * g := le_trans hg_le_g2 hg2_le_g3
    have h1_le_g3 : 1 ≤ g * g * g := le_trans hg_pos hg_le_g3
    have hng_le : n * g ≤ n * (g * g * g) := Nat.mul_le_mul_left n hg_le_g3
    have hng2_le : n * (g * g) ≤ n * (g * g * g) := Nat.mul_le_mul_left n hg2_le_g3
    have hmc_all : memoryCost (greedyBATLZLinearProg (c, n)) s₀ ≤
        40 * n * (wp.L + 1) ^ 2 + 5 + (10 * n * (wp.L + 1) + 12 * n + 20) +
        4 * n * (4 * (wp.L + 1) + max qCost1 uCost1 + 4) + 3 := by
      unfold greedyBATLZLinearProg
      rw [greedyBATLZProg_of_ne_zero _ _ _ hn0]
      rw [memoryCost_bind', memoryCost_bind', memoryCost_bind', memoryCost_bind',
        memoryCost_allocDirty, clientState_allocDirty, clientResult_allocDirty,
        memoryCost_bind', memoryCost_allocDirty, clientState_allocDirty, clientResult_allocDirty,
        memoryCost_bind', memoryCost_bind', memoryCost_write, clientState_write, memoryCost_pure]
      change memoryCost (computeWMParamsProg n) s₀ +
        (memoryCost (buildSAProg saArgs) s1 +
          (memoryCost (buildGeom1Prog (gArgs, wp.powL)) s2 +
            (1 + (1 + (memoryCost (greedyLoopProg query5Sided1Prog update1Prog env g1) s4 +
              (1 + 0)))))) ≤ _
      dsimp only [saArgs, gArgs, env] at hmcSA hmcG1 hmcLp ⊢
      omega
    have hmc_sa_bd : 40 * n * (wp.L + 1) ^ 2 ≤ 160 * (n * (g * g * g)) := by
      have h1 : (wp.L + 1) ^ 2 ≤ 4 * (g * g) := by
        have : wp.L + 1 ≤ 2 * g := by omega
        calc (wp.L + 1) ^ 2 = (wp.L + 1) * (wp.L + 1) := by ring
          _ ≤ (2 * g) * (2 * g) := Nat.mul_le_mul this this
          _ = 4 * (g * g) := by ring
      calc 40 * n * (wp.L + 1) ^ 2 ≤ 40 * n * (4 * (g * g)) := Nat.mul_le_mul_left _ h1
        _ = 160 * (n * (g * g)) := by ring
        _ ≤ 160 * (n * (g * g * g)) := Nat.mul_le_mul_left _ hng2_le
    have hmc_g1_bd : 10 * n * (wp.L + 1) + 12 * n ≤ 32 * (n * (g * g * g)) := by
      have h1 : 10 * n * (wp.L + 1) ≤ 20 * (n * g) := by
        calc 10 * n * (wp.L + 1) ≤ 10 * n * (2 * g) := Nat.mul_le_mul_left _ (by omega)
          _ = 20 * (n * g) := by ring
      have h2 : 12 * n ≤ 12 * (n * g) := Nat.mul_le_mul_left 12 (Nat.le_mul_of_pos_right n hg_pos)
      omega
    have hqC1_bd : qCost1 ≤ 112 * (g * g * g) := by
      have hL2 : wp.L * wp.L ≤ g * g := Nat.mul_le_mul hL_le_g hL_le_g
      have hL3 : wp.L * wp.L * wp.L ≤ g * g * g := Nat.mul_le_mul hL2 hL_le_g
      have hqeq : qCost1 = 28 * (wp.L * wp.L * wp.L) + 32 * (wp.L * wp.L) + 44 * wp.L + 8 := by
        dsimp only [qCost1]; ring
      omega
    have huC1_bd : uCost1 ≤ 55 * (g * g * g) := by
      have hL2 : wp.L * wp.L ≤ g * g := Nat.mul_le_mul hL_le_g hL_le_g
      have h1 : 14 * wp.L * wp.L + 4 * wp.L + 6 ≤ 24 * (g * g) := by
        have : 14 * wp.L * wp.L = 14 * (wp.L * wp.L) := by ring
        omega
      have h2 : (wp.L + 1) * (14 * wp.L * wp.L + 4 * wp.L + 6) ≤ 48 * (g * g * g) := by
        calc (wp.L + 1) * (14 * wp.L * wp.L + 4 * wp.L + 6)
              ≤ (2 * g) * (24 * (g * g)) := Nat.mul_le_mul (by omega) h1
          _ = 48 * (g * g * g) := by ring
      dsimp only [uCost1]; omega
    have hlp_mc_bd : 4 * n * (4 * (wp.L + 1) + max qCost1 uCost1 + 4) ≤
        496 * (n * (g * g * g)) := by
      have h1 : 4 * (wp.L + 1) + max qCost1 uCost1 + 4 ≤ 124 * (g * g * g) := by omega
      calc 4 * n * (4 * (wp.L + 1) + max qCost1 uCost1 + 4)
            ≤ 4 * n * (124 * (g * g * g)) := Nat.mul_le_mul_left _ h1
        _ = 496 * (n * (g * g * g)) := by ring
    have hbW1_bd : (wp.L + 1) * (wp.powL / wp.L + 1) ≤ 5 * n + 1 := by
      have hmul : wp.L * (wp.powL / wp.L) ≤ wp.powL := Nat.mul_div_le wp.powL wp.L
      have hdiv : wp.powL / wp.L ≤ wp.powL := Nat.div_le_self wp.powL wp.L
      have hexp : (wp.L + 1) * (wp.powL / wp.L + 1) =
          wp.L * (wp.powL / wp.L) + wp.powL / wp.L + wp.L + 1 := by ring
      omega
    have hqW1_bd : 2 * g1.wm.L * ((g1.wm.L + 1) * (g1.wm.L + g1.wm.L + 6) + 1) ≤
        34 * (g * g * g) := by
      rw [hg1_L]
      have h1 : (wp.L + 1) * (wp.L + wp.L + 6) + 1 ≤ 17 * (g * g) := by
        have hsub : (wp.L + 1) * (wp.L + wp.L + 6) ≤ 16 * (g * g) := by
          calc (wp.L + 1) * (wp.L + wp.L + 6) ≤ (2 * g) * (8 * g) :=
                Nat.mul_le_mul (by omega) (by omega)
            _ = 16 * (g * g) := by ring
        omega
      calc 2 * wp.L * ((wp.L + 1) * (wp.L + wp.L + 6) + 1)
            ≤ (2 * g) * (17 * (g * g)) := Nat.mul_le_mul (by omega) h1
        _ = 34 * (g * g * g) := by ring
    have huW1_bd : (g1.wm.L + 1) * (g1.wm.L * (g1.wm.L + g1.wm.L + 5) + 1) ≤
        16 * (g * g * g) := by
      rw [hg1_L]
      have h1 : wp.L * (wp.L + wp.L + 5) + 1 ≤ 8 * (g * g) := by
        have hsub : wp.L * (wp.L + wp.L + 5) ≤ 7 * (g * g) := by
          calc wp.L * (wp.L + wp.L + 5) ≤ g * (7 * g) := Nat.mul_le_mul hL_le_g (by omega)
            _ = 7 * (g * g) := by ring
        omega
      calc (wp.L + 1) * (wp.L * (wp.L + wp.L + 5) + 1)
            ≤ (2 * g) * (8 * (g * g)) := Nat.mul_le_mul (by omega) h1
        _ = 16 * (g * g * g) := by ring
    have hlp_wk_bd : 4 * n * (max
        (2 * g1.wm.L * ((g1.wm.L + 1) * (g1.wm.L + g1.wm.L + 6) + 1))
        ((g1.wm.L + 1) * (g1.wm.L * (g1.wm.L + g1.wm.L + 5) + 1)) + 13) ≤
        188 * (n * (g * g * g)) := by
      have h1 : max (2 * g1.wm.L * ((g1.wm.L + 1) * (g1.wm.L + g1.wm.L + 6) + 1))
          ((g1.wm.L + 1) * (g1.wm.L * (g1.wm.L + g1.wm.L + 5) + 1)) + 13 ≤ 47 * (g * g * g) := by
        omega
      calc 4 * n * _ ≤ 4 * n * (47 * (g * g * g)) := Nat.mul_le_mul_left _ h1
        _ = 188 * (n * (g * g * g)) := by ring
    have hwk_bd : greedyBATLZLinearWork (c, n) s₀ ≤ 201 * (n * (g * g * g)) + 15 := by
      unfold greedyBATLZLinearWork
      rw [greedyBATLZWork_of_ne_zero _ _ _ _ hn0]
      have hsa_w : buildSAWork saArgs ≤ 7 * (n * (g * g)) := buildSAWork_le hn hL_le_g hg_pos
      have hn_le : n ≤ n * (g * g * g) := Nat.le_mul_of_pos_right n h1_le_g3
      change n + buildSAWork saArgs + (wp.L + 1) * (wp.powL / wp.L + 1) +
        4 * n * (max (2 * g1.wm.L * ((g1.wm.L + 1) * (g1.wm.L + g1.wm.L + 6) + 1))
          ((g1.wm.L + 1) * (g1.wm.L * (g1.wm.L + g1.wm.L + 5) + 1)) + 13) + 14 ≤ _
      omega
    have hpow3 : g ^ 3 = g * g * g := by ring
    refine ⟨⟨hfit0, hfit1, ?_⟩, hvh_all, by rw [hst_all, hfrLp]; exact hfr4_le,
      by rw [hpow3]; omega, ps, hgreedy, ?_, ?_⟩
    · dsimp only; simp only [hn0, ↓reduceIte]
      exact ⟨hfit3, hfit_sp.of_le (by omega), hsWP, hsSA, hsG1, hsLp, hfit_out⟩
    · rw [hst_all, hres_all]
      apply outputList_eq_encodePhrases (by simp [houtCnt])
      intro k hk
      obtain ⟨e0, e1, e2⟩ := hOutMem k hk
      refine ⟨?_, ?_, ?_⟩
      · dsimp only; rw [Function.update_of_ne (by omega)]; exact e0
      · dsimp only; rw [Function.update_of_ne (by omega)]; exact e1
      · dsimp only; rw [Function.update_of_ne (by omega)]; exact e2
    · rw [hres_all, length_encodePhrases]
      exact hfit_sp.of_le (by dsimp only [s4, bOut, bC] at hfr4_le ⊢; omega)

/-! ## Variant 2: `O(n log n)`-Space, `O(n log² n)`-Time Greedy BAT-LZ -/

/-- `O(n log n)`-space, `O(n log² n)`-time Greedy BAT-LZ memory-client program
(Theorem 1, part 2). -/
@[expose] def greedyBATLZFastProg : ℕ × ℕ → Memory.Prog ℕ :=
  greedyBATLZProg buildGeom2Prog query5Sided2Prog update2Prog

/-- Domain predicate for `greedyBATLZFastProg`. -/
@[expose] def GreedyBATLZFastSafe : ℕ → ℕ × ℕ → Memory.State → Prop :=
  GreedyBATLZSafe buildGeom2Prog query5Sided2Prog update2Prog
    BuildGeom2Safe Query5Sided2Safe Update2Safe

/-- Local work function for `greedyBATLZFastProg`. -/
@[expose] def greedyBATLZFastWork : ℕ × ℕ → Memory.State → ℕ :=
  greedyBATLZWork buildGeom2Prog
    (fun x => x.2 + (x.2 - 1) + x.1.L)
    (fun g2 => 2 * g2.wm.L * (g2.wm.L + 2))
    (fun g2 => (g2.wm.L + 1) * (g2.wm.L + 1))

/-- Uniform Word-RAM realization certificate for `greedyBATLZFastProg`. -/
theorem greedyBATLZFastProg_realizes :
    Realizes .exact greedyBATLZFastProg (appendWords wordWords wordWords) wordWords
      GreedyBATLZFastSafe greedyBATLZFastWork :=
  greedyBATLZProg_realizes encGeom2Work buildGeom2Prog query5Sided2Prog update2Prog
    BuildGeom2Safe Query5Sided2Safe Update2Safe
    (fun x => x.2 + (x.2 - 1) + x.1.L)
    (fun g2 => 2 * g2.wm.L * (g2.wm.L + 2))
    (fun g2 => (g2.wm.L + 1) * (g2.wm.L + 1))
    buildGeom2Prog_realizes query5Sided2Prog_realizes update2Prog_realizes

/-- **End-to-end memory-client specification for Variant 2 (`O(n log n)` words space,
`O(n log² n)` work + memory ops):** for any `c > 0` and text `T : List ℕ` fitting in `w`-bit words
with `Fits w (72 * (T.length * (Nat.log 2 T.length + 1) + 1))`, `greedyBATLZFastProg (c, T.length)`
runs cleanly in `≤ 72 * (T.length * (Nat.log 2 T.length + 1) + 1)` words of space and
`≤ 650 * (T.length * (Nat.log 2 T.length + 1) ^ 2 + 1)` total cost, outputting `encodePhrases ps`
for a genuine `IsGreedyBATLZParse c T ps`. -/
theorem greedyBATLZFastProg_spec {w c : ℕ} {T : List ℕ} (hc : 0 < c)
    (hin : InputFits w (encodeBATLZInput c T))
    (hfit_sp : Fits w (72 * (T.length * (Nat.log 2 T.length + 1) + 1))) :
    let s₀ := Memory.State.init (encodeBATLZInput c T)
    let p := greedyBATLZFastProg (c, T.length)
    let bOut := (Memory.spec 0).clientResult s₀ p
    let s' := (Memory.spec 0).clientState s₀ p
    GreedyBATLZFastSafe w (c, T.length) s₀ ∧
      (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ p) ∧
      s'.frontier ≤ 72 * (T.length * (Nat.log 2 T.length + 1) + 1) ∧
      memoryCost p s₀ + greedyBATLZFastWork (c, T.length) s₀ ≤
        650 * (T.length * (Nat.log 2 T.length + 1) ^ 2 + 1) ∧
      ∃ ps : List (Phrase ℕ),
        IsGreedyBATLZParse c T ps ∧
        outputList s'.mem bOut = encodePhrases ps ∧
        Fits w (bOut + (encodePhrases ps).length) := by
  dsimp only
  by_cases hn0 : T.length = 0
  · have hTnil : T = [] := List.eq_nil_of_length_eq_zero hn0
    subst hTnil
    have h4 : Fits w 4 := hfit_sp.of_le (by decide)
    obtain ⟨hs, hv, hfr, hcost, ps, hgp, hout, hfitO⟩ :=
      greedyBATLZProg_empty_spec buildGeom2Prog query5Sided2Prog update2Prog
        BuildGeom2Safe Query5Sided2Safe Update2Safe
        (fun x => x.2 + (x.2 - 1) + x.1.L)
        (fun g2 => 2 * g2.wm.L * (g2.wm.L + 2))
        (fun g2 => (g2.wm.L + 1) * (g2.wm.L + 1)) c h4
    refine ⟨hs, hv, ?_, ?_, ps, hgp, hout, hfitO⟩
    · change ((Memory.spec 0).clientState _ (greedyBATLZProg _ _ _ (c, 0))).frontier ≤
        72 * (0 * (Nat.log 2 0 + 1) + 1)
      omega
    · change memoryCost (greedyBATLZProg _ _ _ (c, 0)) _ +
        greedyBATLZWork _ _ _ _ (c, 0) _ ≤ 650 * (0 * (Nat.log 2 0 + 1) ^ 2 + 1)
      omega
  · set s₀ := Memory.State.init (encodeBATLZInput c T)
    set n := T.length
    set g := Nat.log 2 n + 1
    have hg_pos : 1 ≤ g := Nat.succ_pos _
    have hn_le_ng : n ≤ n * g := Nat.le_mul_of_pos_right n hg_pos
    have hn : 0 < n := Nat.pos_of_ne_zero hn0
    obtain ⟨hfr0_raw, _, _, hT0⟩ := mem_init_encodeBATLZInput c T
    have hfr0 : s₀.frontier = n + 3 := hfr0_raw
    have hfit_c : Fits w c := hin.2 c (mem_encodeBATLZInput_c c T)
    have hfit_T : ∀ k < n, Fits w (s₀.mem (3 + k)) := fun k hk => by
      have hget : s₀.mem (3 + k) = T[k] := by
        have := congrArg (fun xs => xs[k]?) hT0
        rw [List.getElem?_eq_getElem (by rw [length_memSlice]; exact hk), getElem_memSlice,
          List.getElem?_eq_getElem hk] at this
        exact Option.some.inj this
      rw [hget]; exact hin.2 T[k] (mem_encodeBATLZInput_of_mem (List.getElem_mem hk))
    have hfit0 : Fits w 0 := hfit_sp.of_le (Nat.zero_le _)
    have hfit1 : Fits w 1 := hfit_sp.of_le (by omega)
    have hfit2 : Fits w 2 := hfit_sp.of_le (by omega)
    have hfit3 : Fits w 3 := hfit_sp.of_le (by omega)
    -- Step 1: computeWMParamsProg
    obtain ⟨hsWP, hvWP, hmcWP, hstWP, hL_eq, hpowL_eq, hh_eq, hpowH_eq, hwb_eq⟩ :=
      computeWMParamsProg_spec (w := w) hn s₀ (hfit_sp.of_le (by omega)) (hfit_sp.of_le (by omega))
    set wp := (Memory.spec 0).clientResult s₀ (computeWMParamsProg n)
    set s1 := (Memory.spec 0).clientState s₀ (computeWMParamsProg n)
    have hs1_eq : s1 = s₀ := hstWP
    have hL_pos : 0 < wp.L := by rw [hL_eq]; exact wmLevels_pos n
    have hL_le_n : wp.L ≤ n := by rw [hL_eq]; exact wmLevels_le_self hn
    have hL_le_g : wp.L ≤ g := by rw [hL_eq]; exact wmLevels_le_log_add_one n
    have hn_le_pow : n ≤ 2 ^ wp.L := by rw [hL_eq]; exact le_two_pow_wmLevels n
    have hpow_le : 2 ^ wp.L ≤ 2 * n := by rw [hL_eq]; exact two_pow_wmLevels_le hn
    -- Step 2: buildSAProg
    let saArgs : SAArgs := ⟨3, n, wp.L⟩
    obtain ⟨hsSA, hvSA, hmcSA, hfr2, hpre2, hws_n, hws_tBase, _, hvSA_w, hsa, hisa⟩ :=
      buildSAProg_spec (w := w) saArgs s1
        (by dsimp only [saArgs]; rw [hs1_eq, hfr0]; omega)
        hn_le_pow
        (hfit_sp.of_le (by dsimp only [saArgs]; rw [hs1_eq, hfr0]; omega))
        (hfit_sp.of_le (by dsimp only [saArgs]; omega))
        hfit1 (fun i hi => by dsimp only [saArgs]; rw [hs1_eq]; exact hfit_T i hi)
    dsimp only [saArgs] at hws_n hws_tBase
    set ws := (Memory.spec 0).clientResult s1 (buildSAProg saArgs)
    set s2 := (Memory.spec 0).clientState s1 (buildSAProg saArgs)
    set sa := memSlice s2.mem ws.bSA n
    have hT1 : memSlice s1.mem 3 n = T := by rw [hs1_eq]; exact hT0
    have hsa_T : IsSuffixArray T sa := by rw [← hT1]; exact hsa
    have hsa_len : sa.length = n := hsa_T.length_eq
    have hsa_lt : ∀ y ∈ sa, y < 2 ^ wp.L := fun y hy =>
      lt_of_lt_of_le (hsa_T.mem_iff.mp hy) hn_le_pow
    have hfr2_eq : s2.frontier = 6 * n + 3 := by
      dsimp only [saArgs] at hfr2; rw [hfr2, hs1_eq, hfr0]; omega
    -- Step 3: buildGeom2Prog
    let gArgs : WMArgs := ⟨ws.bSA, n, wp.L, wp.h, wp.powH, wp.wordsB⟩
    have hbSA_fr2 : ws.bSA + n ≤ s2.frontier := by
      have := hvSA_w.hbTmp; have := hvSA_w.hbISA; have := hvSA_w.hbK1; have := hvSA_w.hbK2
      have := hvSA_w.hfr; omega
    have h26_bd : 26 * n * (wp.L + 1) ≤ 52 * (n * g) := by
      calc 26 * n * (wp.L + 1) ≤ 26 * n * (2 * g) := Nat.mul_le_mul_left _ (by omega)
        _ = 52 * (n * g) := by ring
    obtain ⟨hsG2, hvG2, hmcG2, hfr3_le, hpre3, hvG2_init, hg2_L, hg2_pop⟩ :=
      buildGeom2Prog_spec (w := w) gArgs wp.powL sa s2
        hsa_len hn hL_eq hh_eq hpowH_eq hwb_eq hpowL_eq hsa_lt hbSA_fr2
        (fun i hi => by dsimp only [gArgs, sa]; rw [getElem_memSlice])
        (hfit_sp.of_le (by dsimp only [gArgs]; omega))
        (hfit_sp.of_le (by dsimp only [gArgs]; omega))
        hfit1
    dsimp only [gArgs] at hfr3_le hg2_L
    set g2 := (Memory.spec 0).clientResult s2 (buildGeom2Prog (gArgs, wp.powL))
    set s3 := (Memory.spec 0).clientState s2 (buildGeom2Prog (gArgs, wp.powL))
    -- Step 4: allocate bC and bOut
    set bC := s3.frontier
    set bOut := bC + n
    let s4 : Memory.State := ⟨s3.mem, bOut + (3 * n + 1)⟩
    have hfr2_le_fr3 : s2.frontier ≤ s3.frontier := by
      have := hvG2_init.hWM.hbB; have := hvG2_init.hWM.hbBR; have := hvG2_init.hWM.hbZ
      have := hvG2_init.hWM.hbDbot; have := hvG2_init.hbMax; have := hvG2_init.hbArg
      have := hvG2_init.hbBuf; have := hvG2_init.hfr; omega
    have hfr4_le : s4.frontier ≤ 72 * (n * g + 1) := by dsimp only [s4, bOut, bC]; omega
    have hfit_fr4 : Fits w s4.frontier := hfit_sp.of_le hfr4_le
    -- Step 5: greedyLoopProg
    let env : GreedyEnv := ⟨c, n, wp.L, 3, ws.bSA, ws.bISA, bC, bOut⟩
    have hT_mem4 : memSlice s4.mem 3 n = T := by
      rw [← hT0]
      exact memSlice_congr fun k hk => by
        dsimp only [s4]; rw [hpre3 _ (by omega), hpre2 _ (by rw [hs1_eq, hfr0]; omega), hs1_eq]
    have hSA_mem4 : memSlice s4.mem ws.bSA n = sa :=
      memSlice_congr fun k hk => by dsimp only [s4]; rw [hpre3 _ (by omega)]
    have hISA_fr2 : ws.bISA + n ≤ s2.frontier := by
      have := hvSA_w.hbK1; have := hvSA_w.hbK2; have := hvSA_w.hfr; omega
    have hISA_mem4 : ∀ s < n, s4.mem (ws.bISA + s) = (rankArray n sa)[s]! := fun s hs => by
      dsimp only [s4]; rw [hpre3 _ (by omega)]; exact hisa s hs
    have hT_le_bSA : 3 + n ≤ ws.bSA := by have := hvSA_w.htBase; omega
    have hSA_le_ISA : ws.bSA + n ≤ ws.bISA := by
      have := hvSA_w.hbTmp; have := hvSA_w.hbISA; omega
    have hG2_s4 : Geom2Valid g2 sa (fun _ => n) s4 :=
      hvG2_init.of_frame (by dsimp only [s4, bOut, bC]; omega) (fun _ _ _ => rfl)
    have hg2_n : g2.wm.n = n := by rw [← hvG2_init.hWM.hn_eq, hsa_len]
    have hg2_fr3 : g2.bBuf + 8 * g2.wm.L ≤ s3.frontier := hvG2_init.hfr
    have hg2_pow : Fits w (2 ^ g2.wm.L) := hfit_sp.of_le (by rw [hg2_L]; omega)
    set qCost2 := 8 * wp.L * wp.L + 48 * wp.L + 8
    set uCost2 := (wp.L + 1) * (5 * wp.L + 8)
    obtain ⟨hsLp, hvLp, hmcLp, hfrLp, _, _, ps, hgreedy, houtCnt, hps_le, hOutMem⟩ :=
      greedyLoopProg_spec query5Sided2Prog update2Prog Geom2Valid Query5Sided2Safe Update2Safe
        s2.frontier s3.frontier qCost2 uCost2 env g2 T sa s4 hc hn rfl hn_le_pow
        (by dsimp only [env, s4, bOut, bC]; omega)
        (by dsimp only [env, s4, bOut, bC]; omega)
        (by dsimp only [env, s4, bOut, bC]; omega)
        (by dsimp only [env, s4, bOut, bC]; omega)
        (by dsimp only [env, s4, bOut, bC]; omega)
        hT_mem4 hSA_mem4 hsa_T hISA_mem4
        (Or.inr (by dsimp only [env]; omega))
        (Or.inr (by dsimp only [env]; omega))
        (Or.inr (by dsimp only [env]; omega))
        (Or.inl (by dsimp only [env, bC]; omega))
        (Or.inl (by dsimp only [env, bOut, bC]; omega))
        (Or.inr (by dsimp only [env, bC]; omega))
        (Or.inr (by dsimp only [env, bC]; omega))
        (Or.inr (by dsimp only [env, bC]; omega))
        (Or.inl (by dsimp only [env, bOut, bC]; omega))
        (Or.inr (by dsimp only [env, bOut, bC]; omega))
        (Or.inr (by dsimp only [env, bOut, bC]; omega))
        (Or.inr (by dsimp only [env, bOut, bC]; omega))
        hfit_fr4 hfit_c (hfit_sp.of_le (by dsimp only [env]; omega)) hfit3
        (fun k hk => by
          dsimp only [env, s4] at hk ⊢
          rw [hpre3 _ (by omega), hpre2 _ (by rw [hs1_eq, hfr0]; omega), hs1_eq]
          exact hfit_T k hk)
        hG2_s4
        (fun D t1 t2 hv hfr hm =>
          hv.of_frame (le_of_eq hfr.symm) fun a ha1 ha2 =>
            hm a (by rw [← hg2_pop]; exact ha1) (by omega))
        (fun D1 D2 t hv hD => geom2Valid_congr hv hD)
        (fun D q t hv hfr hx1 hx2 hy2 hell => by
          obtain ⟨hqs, hqv, hqm, hqfr, hqframe, hqv', hqb, hq1, hq2⟩ :=
            query5Sided2Prog_spec g2 sa D q t hv hx1 (by rw [hg2_n]; exact hx2)
              (by rw [hg2_L]; exact hy2) (by rw [hg2_n]; exact hell)
              (hfr.symm ▸ hfit_fr4) hg2_pow hfit2
          refine ⟨hqs, hqv, by rw [hg2_L] at hqm; exact hqm, hqfr, fun a ha => ?_, hqv', hqb,
            hq1, hq2⟩
          apply hqframe a
          intro ⟨h1, h2⟩; apply ha
          have := hv.hWM.hbB; have := hv.hWM.hbBR; have := hv.hWM.hbZ; have := hv.hWM.hbDbot
          have := hv.hbMax; have := hv.hbArg; have := hv.hbBuf; omega)
        (fun D j nv t hv hfr hj hnv => by
          obtain ⟨hus, huv, hum, hufr, huframe, huv'⟩ :=
            update2Prog_spec g2 sa D t hv (j := j) (newVal := nv)
              (by rw [hg2_n]; exact hj) (by rw [hg2_n]; exact hnv)
              (hfr.symm ▸ hfit_fr4) hg2_pow hfit1
          refine ⟨hus, huv, by rw [hg2_L] at hum; exact hum, hufr, fun a ha => ?_, huv'⟩
          apply huframe a
          intro ⟨h1, h2⟩; apply ha
          have := hv.hWM.hbB; have := hv.hWM.hbBR; have := hv.hWM.hbZ; have := hv.hWM.hbDbot
          have := hv.hbMax; have := hv.hbArg; have := hv.hbBuf; omega)
    dsimp only [env] at hps_le
    set st' := (Memory.spec 0).clientResult s4 (greedyLoopProg query5Sided2Prog update2Prog env g2)
    set s5 := (Memory.spec 0).clientState s4 (greedyLoopProg query5Sided2Prog update2Prog env g2)
    -- Step 6: write header and assemble end-to-end result
    have hfit_out : Fits w (3 * st'.outCnt) := hfit_sp.of_le (by rw [houtCnt]; omega)
    have hst_all : (Memory.spec 0).clientState s₀ (greedyBATLZFastProg (c, n)) =
        ⟨Function.update s5.mem bOut (3 * st'.outCnt), s5.frontier⟩ := by
      unfold greedyBATLZFastProg
      rw [greedyBATLZProg_of_ne_zero _ _ _ hn0]
      rw [clientState_bind, clientState_bind, clientState_bind, clientState_bind,
        clientState_allocDirty, clientResult_allocDirty, clientState_bind, clientState_allocDirty,
        clientResult_allocDirty, clientState_bind, clientState_bind, clientState_write,
        clientState_pure]
    have hres_all : (Memory.spec 0).clientResult s₀ (greedyBATLZFastProg (c, n)) = bOut := by
      unfold greedyBATLZFastProg
      rw [greedyBATLZProg_of_ne_zero _ _ _ hn0]
      rw [clientResult_bind, clientResult_bind, clientResult_bind, clientResult_bind,
        clientState_allocDirty, clientResult_allocDirty, clientResult_bind, clientState_allocDirty,
        clientResult_allocDirty, clientResult_bind, clientResult_bind, clientState_write,
        clientResult_pure]
    have hvh_all : (Memory.spec w).ValidHistory s₀
        ((Memory.spec w).clientHistory s₀ (greedyBATLZFastProg (c, n))) := by
      unfold greedyBATLZFastProg
      rw [greedyBATLZProg_of_ne_zero _ _ _ hn0]
      refine validHistory_bind_step hvWP (validHistory_bind_step hvSA
        (validHistory_bind_step hvG2 ?_))
      refine validHistory_allocDirty_bind (hfit_sp.of_le (by
        change s3.frontier + n ≤ 72 * (n * g + 1); omega)) ?_
      refine validHistory_allocDirty_bind (hfit_sp.of_le (by
        change s3.frontier + n + (3 * n + 1) ≤ 72 * (n * g + 1); omega)) ?_
      refine validHistory_bind_step hvLp ?_
      exact validHistory_write_bind (by
        change bOut < s5.frontier; rw [hfrLp]; dsimp only [s4, bOut, bC]; omega) hfit_out
        (validHistory_pure w _ _)
    -- Arithmetic cost bound: ≤ 650 * (n * (Nat.log 2 n + 1) ^ 2 + 1)
    have hg_le_g2 : g ≤ g * g := Nat.le_mul_of_pos_right g hg_pos
    have h1_le_g2 : 1 ≤ g * g := le_trans hg_pos hg_le_g2
    have hng_le : n * g ≤ n * (g * g) := Nat.mul_le_mul_left n hg_le_g2
    have hn_le_ng2 : n ≤ n * (g * g) := Nat.le_mul_of_pos_right n h1_le_g2
    have hmc_all : memoryCost (greedyBATLZFastProg (c, n)) s₀ ≤
        40 * n * (wp.L + 1) ^ 2 + 5 + (40 * n * (wp.L + 1) + 20) +
        4 * n * (4 * (wp.L + 1) + max qCost2 uCost2 + 4) + 3 := by
      unfold greedyBATLZFastProg
      rw [greedyBATLZProg_of_ne_zero _ _ _ hn0]
      rw [memoryCost_bind', memoryCost_bind', memoryCost_bind', memoryCost_bind',
        memoryCost_allocDirty, clientState_allocDirty, clientResult_allocDirty,
        memoryCost_bind', memoryCost_allocDirty, clientState_allocDirty, clientResult_allocDirty,
        memoryCost_bind', memoryCost_bind', memoryCost_write, clientState_write, memoryCost_pure]
      change memoryCost (computeWMParamsProg n) s₀ +
        (memoryCost (buildSAProg saArgs) s1 +
          (memoryCost (buildGeom2Prog (gArgs, wp.powL)) s2 +
            (1 + (1 + (memoryCost (greedyLoopProg query5Sided2Prog update2Prog env g2) s4 +
              (1 + 0)))))) ≤ _
      dsimp only [saArgs, gArgs, env] at hmcSA hmcG2 hmcLp ⊢
      omega
    have hmc_sa_bd : 40 * n * (wp.L + 1) ^ 2 ≤ 160 * (n * (g * g)) := by
      have h1 : (wp.L + 1) ^ 2 ≤ 4 * (g * g) := by
        have : wp.L + 1 ≤ 2 * g := by omega
        calc (wp.L + 1) ^ 2 = (wp.L + 1) * (wp.L + 1) := by ring
          _ ≤ (2 * g) * (2 * g) := Nat.mul_le_mul this this
          _ = 4 * (g * g) := by ring
      calc 40 * n * (wp.L + 1) ^ 2 ≤ 40 * n * (4 * (g * g)) := Nat.mul_le_mul_left _ h1
        _ = 160 * (n * (g * g)) := by ring
    have hmc_g2_bd : 40 * n * (wp.L + 1) ≤ 80 * (n * (g * g)) := by
      calc 40 * n * (wp.L + 1) ≤ 40 * n * (2 * g) := Nat.mul_le_mul_left _ (by omega)
        _ = 80 * (n * g) := by ring
        _ ≤ 80 * (n * (g * g)) := Nat.mul_le_mul_left _ hng_le
    have hqC2_bd : qCost2 ≤ 64 * (g * g) := by
      have hL2 : wp.L * wp.L ≤ g * g := Nat.mul_le_mul hL_le_g hL_le_g
      have hqeq : qCost2 = 8 * (wp.L * wp.L) + 48 * wp.L + 8 := by dsimp only [qCost2]; ring
      omega
    have huC2_bd : uCost2 ≤ 26 * (g * g) := by
      dsimp only [uCost2]
      calc (wp.L + 1) * (5 * wp.L + 8) ≤ (2 * g) * (13 * g) :=
            Nat.mul_le_mul (by omega) (by omega)
        _ = 26 * (g * g) := by ring
    have hlp_mc_bd : 4 * n * (4 * (wp.L + 1) + max qCost2 uCost2 + 4) ≤
        304 * (n * (g * g)) := by
      have h1 : 4 * (wp.L + 1) + max qCost2 uCost2 + 4 ≤ 76 * (g * g) := by omega
      calc 4 * n * _ ≤ 4 * n * (76 * (g * g)) := Nat.mul_le_mul_left _ h1
        _ = 304 * (n * (g * g)) := by ring
    have hqW2_bd : 2 * g2.wm.L * (g2.wm.L + 2) ≤ 6 * (g * g) := by
      rw [hg2_L]
      calc 2 * wp.L * (wp.L + 2) ≤ (2 * g) * (3 * g) := Nat.mul_le_mul (by omega) (by omega)
        _ = 6 * (g * g) := by ring
    have huW2_bd : (g2.wm.L + 1) * (g2.wm.L + 1) ≤ 4 * (g * g) := by
      rw [hg2_L]
      calc (wp.L + 1) * (wp.L + 1) ≤ (2 * g) * (2 * g) := Nat.mul_le_mul (by omega) (by omega)
        _ = 4 * (g * g) := by ring
    have hlp_wk_bd : 4 * n * (max (2 * g2.wm.L * (g2.wm.L + 2))
        ((g2.wm.L + 1) * (g2.wm.L + 1)) + 13) ≤ 76 * (n * (g * g)) := by
      have h1 : max (2 * g2.wm.L * (g2.wm.L + 2)) ((g2.wm.L + 1) * (g2.wm.L + 1)) + 13 ≤
          19 * (g * g) := by omega
      calc 4 * n * _ ≤ 4 * n * (19 * (g * g)) := Nat.mul_le_mul_left _ h1
        _ = 76 * (n * (g * g)) := by ring
    have hwk_bd : greedyBATLZFastWork (c, n) s₀ ≤ 89 * (n * (g * g)) + 14 := by
      unfold greedyBATLZFastWork
      rw [greedyBATLZWork_of_ne_zero _ _ _ _ hn0]
      have hsa_w : buildSAWork saArgs ≤ 7 * (n * (g * g)) := buildSAWork_le hn hL_le_g hg_pos
      change n + buildSAWork saArgs + (wp.powL + (wp.powL - 1) + wp.L) +
        4 * n * (max (2 * g2.wm.L * (g2.wm.L + 2)) ((g2.wm.L + 1) * (g2.wm.L + 1)) + 13) + 14 ≤ _
      omega
    have hpow2 : g ^ 2 = g * g := by ring
    refine ⟨⟨hfit0, hfit1, ?_⟩, hvh_all, by rw [hst_all, hfrLp]; exact hfr4_le,
      by rw [hpow2]; omega, ps, hgreedy, ?_, ?_⟩
    · dsimp only; simp only [hn0, ↓reduceIte]
      exact ⟨hfit3, hfit_sp.of_le (by omega), hsWP, hsSA, hsG2, hsLp, hfit_out⟩
    · rw [hst_all, hres_all]
      apply outputList_eq_encodePhrases (by simp [houtCnt])
      intro k hk
      obtain ⟨e0, e1, e2⟩ := hOutMem k hk
      refine ⟨?_, ?_, ?_⟩
      · dsimp only; rw [Function.update_of_ne (by omega)]; exact e0
      · dsimp only; rw [Function.update_of_ne (by omega)]; exact e1
      · dsimp only; rw [Function.update_of_ne (by omega)]; exact e2
    · rw [hres_all, length_encodePhrases]
      exact hfit_sp.of_le (by dsimp only [s4, bOut, bC] at hfr4_le ⊢; omega)

/-! ## Theorem 1 on the Deterministic Standard Word RAM (`main.tex:473–476`) -/

/-- **Theorem 1, Part 1 (`main.tex:473–476`):** there exists a single deterministic, width-blind
standard Word-RAM program (`Program .standard r`) with fixed register count `r` and constant `C`
that, given any chain-length bound `c > 0` and text `T : List ℕ` encoded as
`encodeBATLZInput c T` at any fitting word width `w` with `Fits w (34 * (T.length + 1))`,
computes a genuine greedy BAT-LZ parse `ps` (`IsGreedyBATLZParse c T ps`) using at most
`34 * (T.length + 1)` words of memory (`O(n)` space, leaving all cells at addresses
`≥ y.regs frontier` equal to `0`) and at most `C * (T.length * (Nat.log 2 T.length + 1) ^ 3 + 1)`
Word-RAM instructions (`O(n log³ n)` time). -/
theorem greedy_batlz_linear_space :
    ∃ (r C pc : ℕ) (prog : Program .standard r) (frontier : Fin r),
      prog.IsRandFree ∧ ¬prog.ReadsWidth ∧
      ∀ (w c : ℕ) (T : List ℕ), 0 < c →
        InputFits w (encodeBATLZInput c T) →
        Fits w (34 * (T.length + 1)) →
        ∃ (ps : List (Phrase ℕ)) (y : Data r) (t v : ℕ),
          IsGreedyBATLZParse c T ps ∧
          Runs w prog (State.init (encodeBATLZInput c T)) ⟨pc, y⟩ t ∧
          step w prog ⟨pc, y⟩ = .halt v ∧
          outputList y.mem v = encodePhrases ps ∧
          Fits w (v + (encodePhrases ps).length) ∧
          ExecutesList w prog (State.init (encodeBATLZInput c T)) (encodePhrases ps) (t + 1) ∧
          y.regs frontier ≤ 34 * (T.length + 1) ∧
          (∀ a, y.regs frontier ≤ a → y.mem a = 0) ∧
          t + 1 ≤ C * (T.length * (Nat.log 2 T.length + 1) ^ 3 + 1) := by
  obtain ⟨r, C₀, pc, prog₀, hnw₀, frontier, _, hrun⟩ :=
    greedyBATLZLinearProg_realizes.exists_standard_basis_init_program_state_from_words (0 : Fin 1)
  refine ⟨r, 902 * C₀ + 2, pc, stripRand prog₀, frontier,
    isRandFree_stripRand prog₀, not_readsWidth_stripRand hnw₀, ?_⟩
  intro w c T hc hin hfit_sp
  obtain ⟨hsafe, hvh, hfr_le, hcost, ps, hgreedy, hout, hfit_out⟩ :=
    greedyBATLZLinearProg_spec hc hin hfit_sp
  have hlayout : ∀ j : Fin (1 + 1),
      (encodeBATLZInput c T).getD j.val 0 = (appendWords wordWords wordWords) (c, T.length) j := by
    intro j
    refine Fin.addCases (fun a => ?_) (fun b => ?_) j
    · fin_cases a; rw [appendWords_castAdd]; rfl
    · fin_cases b; rw [appendWords_natAdd]; rfl
  obtain ⟨y, t, hr₀, hh₀, hms, _, ht_le⟩ := hrun w (c, T.length) (encodeBATLZInput c T)
    hlayout (by rw [length_encodeBATLZInput]; omega)
    (hfit_sp.of_le (by rw [length_encodeBATLZInput]; omega))
    hin hsafe hvh
  rw [clientResult_width] at hh₀
  rw [clientState_width] at hms
  set bOut := (Memory.spec 0).clientResult (Memory.State.init (encodeBATLZInput c T))
    (greedyBATLZLinearProg (c, T.length))
  set s' := (Memory.spec 0).clientState (Memory.State.init (encodeBATLZInput c T))
    (greedyBATLZLinearProg (c, T.length))
  have hymem : y.mem = s'.mem := congrArg Memory.State.mem hms
  have hyfr : y.regs frontier = s'.frontier := congrArg Memory.State.frontier hms
  have hr := runs_stripRand hr₀
  have hh := step_stripRand_of_halt hh₀
  have hout' : outputList y.mem bOut = encodePhrases ps := by rw [hymem]; exact hout
  have hzero : ∀ a, y.regs frontier ≤ a → y.mem a = 0 := fun a ha => by
    rw [hymem]
    rw [hyfr] at ha
    have hEq := Memory.mem_clientState_of_frontier_le (w := w) (a := a)
      (Memory.State.init (encodeBATLZInput c T)) (greedyBATLZLinearProg (c, T.length)) hvh
      (by rw [clientState_width]; exact ha)
    rw [clientState_width] at hEq
    rw [hEq]
    exact mem_init_eq_zero_of_ge_frontier (encodeBATLZInput c T)
      (le_trans (Memory.frontier_le_clientState (w := 0) _ _) ha)
  refine ⟨ps, y, t, bOut, hgreedy, hr, hh, hout', hfit_out,
    ⟨⟨pc, y⟩, t, bOut, hr, hh, hout', hfit_out, rfl⟩,
    by rw [hyfr]; exact hfr_le, hzero, ?_⟩
  set M := T.length * (Nat.log 2 T.length + 1) ^ 3 + 1
  have h1 : memoryCost (greedyBATLZLinearProg (c, T.length))
      (Memory.State.init (encodeBATLZInput c T)) +
      greedyBATLZLinearWork (c, T.length) (Memory.State.init (encodeBATLZInput c T)) + 1 ≤
      902 * M := by omega
  have h2 : C₀ * (memoryCost (greedyBATLZLinearProg (c, T.length))
      (Memory.State.init (encodeBATLZInput c T)) +
      greedyBATLZLinearWork (c, T.length) (Memory.State.init (encodeBATLZInput c T)) + 1) ≤
      C₀ * (902 * M) := Nat.mul_le_mul_left C₀ h1
  have h3 : 1 ≤ M := Nat.succ_pos _
  have h4 : (902 * C₀ + 2) * M = C₀ * (902 * M) + 2 * M := by ring
  omega

/-- **Theorem 1, Part 2 (`main.tex:473–476`):** there exists a single deterministic, width-blind
standard Word-RAM program (`Program .standard r`) with fixed register count `r` and constant `C`
that, given any chain-length bound `c > 0` and text `T : List ℕ` encoded as
`encodeBATLZInput c T` at any fitting word width `w` with
`Fits w (72 * (T.length * (Nat.log 2 T.length + 1) + 1))`, computes a genuine greedy BAT-LZ parse
`ps` (`IsGreedyBATLZParse c T ps`) using at most `72 * (T.length * (Nat.log 2 T.length + 1) + 1)`
words of memory (`O(n log n)` space, leaving all cells at addresses `≥ y.regs frontier` equal to
`0`) and at most `C * (T.length * (Nat.log 2 T.length + 1) ^ 2 + 1)` Word-RAM instructions
(`O(n log² n)` time). -/
theorem greedy_batlz_fast_time :
    ∃ (r C pc : ℕ) (prog : Program .standard r) (frontier : Fin r),
      prog.IsRandFree ∧ ¬prog.ReadsWidth ∧
      ∀ (w c : ℕ) (T : List ℕ), 0 < c →
        InputFits w (encodeBATLZInput c T) →
        Fits w (72 * (T.length * (Nat.log 2 T.length + 1) + 1)) →
        ∃ (ps : List (Phrase ℕ)) (y : Data r) (t v : ℕ),
          IsGreedyBATLZParse c T ps ∧
          Runs w prog (State.init (encodeBATLZInput c T)) ⟨pc, y⟩ t ∧
          step w prog ⟨pc, y⟩ = .halt v ∧
          outputList y.mem v = encodePhrases ps ∧
          Fits w (v + (encodePhrases ps).length) ∧
          ExecutesList w prog (State.init (encodeBATLZInput c T)) (encodePhrases ps) (t + 1) ∧
          y.regs frontier ≤ 72 * (T.length * (Nat.log 2 T.length + 1) + 1) ∧
          (∀ a, y.regs frontier ≤ a → y.mem a = 0) ∧
          t + 1 ≤ C * (T.length * (Nat.log 2 T.length + 1) ^ 2 + 1) := by
  obtain ⟨r, C₀, pc, prog₀, hnw₀, frontier, _, hrun⟩ :=
    greedyBATLZFastProg_realizes.exists_standard_basis_init_program_state_from_words (0 : Fin 1)
  refine ⟨r, 652 * C₀ + 2, pc, stripRand prog₀, frontier,
    isRandFree_stripRand prog₀, not_readsWidth_stripRand hnw₀, ?_⟩
  intro w c T hc hin hfit_sp
  obtain ⟨hsafe, hvh, hfr_le, hcost, ps, hgreedy, hout, hfit_out⟩ :=
    greedyBATLZFastProg_spec hc hin hfit_sp
  have hlayout : ∀ j : Fin (1 + 1),
      (encodeBATLZInput c T).getD j.val 0 = (appendWords wordWords wordWords) (c, T.length) j := by
    intro j
    refine Fin.addCases (fun a => ?_) (fun b => ?_) j
    · fin_cases a; rw [appendWords_castAdd]; rfl
    · fin_cases b; rw [appendWords_natAdd]; rfl
  have hlen_le : T.length + 3 ≤ 72 * (T.length * (Nat.log 2 T.length + 1) + 1) := by
    have hmul : T.length ≤ T.length * (Nat.log 2 T.length + 1) :=
      Nat.le_mul_of_pos_right T.length (by omega)
    omega
  obtain ⟨y, t, hr₀, hh₀, hms, _, ht_le⟩ := hrun w (c, T.length) (encodeBATLZInput c T)
    hlayout (by rw [length_encodeBATLZInput]; omega)
    (hfit_sp.of_le (by rw [length_encodeBATLZInput]; omega))
    hin hsafe hvh
  rw [clientResult_width] at hh₀
  rw [clientState_width] at hms
  set bOut := (Memory.spec 0).clientResult (Memory.State.init (encodeBATLZInput c T))
    (greedyBATLZFastProg (c, T.length))
  set s' := (Memory.spec 0).clientState (Memory.State.init (encodeBATLZInput c T))
    (greedyBATLZFastProg (c, T.length))
  have hymem : y.mem = s'.mem := congrArg Memory.State.mem hms
  have hyfr : y.regs frontier = s'.frontier := congrArg Memory.State.frontier hms
  have hr := runs_stripRand hr₀
  have hh := step_stripRand_of_halt hh₀
  have hout' : outputList y.mem bOut = encodePhrases ps := by rw [hymem]; exact hout
  have hzero : ∀ a, y.regs frontier ≤ a → y.mem a = 0 := fun a ha => by
    rw [hymem]
    rw [hyfr] at ha
    have hEq := Memory.mem_clientState_of_frontier_le (w := w) (a := a)
      (Memory.State.init (encodeBATLZInput c T)) (greedyBATLZFastProg (c, T.length)) hvh
      (by rw [clientState_width]; exact ha)
    rw [clientState_width] at hEq
    rw [hEq]
    exact mem_init_eq_zero_of_ge_frontier (encodeBATLZInput c T)
      (le_trans (Memory.frontier_le_clientState (w := 0) _ _) ha)
  refine ⟨ps, y, t, bOut, hgreedy, hr, hh, hout', hfit_out,
    ⟨⟨pc, y⟩, t, bOut, hr, hh, hout', hfit_out, rfl⟩,
    by rw [hyfr]; exact hfr_le, hzero, ?_⟩
  set M := T.length * (Nat.log 2 T.length + 1) ^ 2 + 1
  have h1 : memoryCost (greedyBATLZFastProg (c, T.length))
      (Memory.State.init (encodeBATLZInput c T)) +
      greedyBATLZFastWork (c, T.length) (Memory.State.init (encodeBATLZInput c T)) + 1 ≤
      652 * M := by omega
  have h2 : C₀ * (memoryCost (greedyBATLZFastProg (c, T.length))
      (Memory.State.init (encodeBATLZInput c T)) +
      greedyBATLZFastWork (c, T.length) (Memory.State.init (encodeBATLZInput c T)) + 1) ≤
      C₀ * (652 * M) := Nat.mul_le_mul_left C₀ h1
  have h3 : 1 ≤ M := Nat.succ_pos _
  have h4 : (652 * C₀ + 2) * M = C₀ * (652 * M) + 2 * M := by ring
  omega

/-- **Theorem 1 (`main.tex:473–476`):** A Greedy BAT-LZ parse of a text `T[0..n-1]` can be
computed on a deterministic, width-blind standard Word RAM using either:
1. `O(n)` words of space and `O(n log³ n)` time (`greedy_batlz_linear_space`), or
2. `O(n log n)` words of space and `O(n log² n)` time (`greedy_batlz_fast_time`). -/
theorem greedy_batlz_theorem :
    (∃ (r C pc : ℕ) (prog : Program .standard r) (frontier : Fin r),
      prog.IsRandFree ∧ ¬prog.ReadsWidth ∧
      ∀ (w c : ℕ) (T : List ℕ), 0 < c →
        InputFits w (encodeBATLZInput c T) →
        Fits w (34 * (T.length + 1)) →
        ∃ (ps : List (Phrase ℕ)) (y : Data r) (t v : ℕ),
          IsGreedyBATLZParse c T ps ∧
          Runs w prog (State.init (encodeBATLZInput c T)) ⟨pc, y⟩ t ∧
          step w prog ⟨pc, y⟩ = .halt v ∧
          outputList y.mem v = encodePhrases ps ∧
          Fits w (v + (encodePhrases ps).length) ∧
          ExecutesList w prog (State.init (encodeBATLZInput c T)) (encodePhrases ps) (t + 1) ∧
          y.regs frontier ≤ 34 * (T.length + 1) ∧
          (∀ a, y.regs frontier ≤ a → y.mem a = 0) ∧
          t + 1 ≤ C * (T.length * (Nat.log 2 T.length + 1) ^ 3 + 1)) ∧
    (∃ (r C pc : ℕ) (prog : Program .standard r) (frontier : Fin r),
      prog.IsRandFree ∧ ¬prog.ReadsWidth ∧
      ∀ (w c : ℕ) (T : List ℕ), 0 < c →
        InputFits w (encodeBATLZInput c T) →
        Fits w (72 * (T.length * (Nat.log 2 T.length + 1) + 1)) →
        ∃ (ps : List (Phrase ℕ)) (y : Data r) (t v : ℕ),
          IsGreedyBATLZParse c T ps ∧
          Runs w prog (State.init (encodeBATLZInput c T)) ⟨pc, y⟩ t ∧
          step w prog ⟨pc, y⟩ = .halt v ∧
          outputList y.mem v = encodePhrases ps ∧
          Fits w (v + (encodePhrases ps).length) ∧
          ExecutesList w prog (State.init (encodeBATLZInput c T)) (encodePhrases ps) (t + 1) ∧
          y.regs frontier ≤ 72 * (T.length * (Nat.log 2 T.length + 1) + 1) ∧
          (∀ a, y.regs frontier ≤ a → y.mem a = 0) ∧
          t + 1 ≤ C * (T.length * (Nat.log 2 T.length + 1) ^ 2 + 1)) :=
  ⟨greedy_batlz_linear_space, greedy_batlz_fast_time⟩

/-- Concrete non-vacuity witness for Theorem 1 (`greedy_batlz_theorem`) on the benchmark text
`T = "alabaralalabarda$"` (`n = 17`, `c = 2`, word width `w = 16`): both Word-RAM programs satisfy
all input/width hypotheses and halt with genuine greedy BAT-LZ parses. -/
theorem greedy_batlz_theorem_witness :
    let T := exAlabarText.map Char.toNat
    0 < (2 : ℕ) ∧
    InputFits 16 (encodeBATLZInput 2 T) ∧
    Fits 16 (34 * (T.length + 1)) ∧
    Fits 16 (72 * (T.length * (Nat.log 2 T.length + 1) + 1)) := by
  dsimp only
  refine ⟨by decide, ⟨by decide, ?_⟩, by decide, by decide⟩
  have hall :
      (encodeBATLZInput 2 (exAlabarText.map Char.toNat)).all (fun x => decide (Fits 16 x)) =
        true := by decide
  intro x hx
  exact of_decide_eq_true (List.all_eq_true.mp hall x hx)

end Papers.arxiv_2403_09893
