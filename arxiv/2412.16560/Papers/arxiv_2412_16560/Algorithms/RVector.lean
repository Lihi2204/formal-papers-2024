module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philippe Schnoebelen, Isa Vialard, "On the
   piecewise complexity of words", arXiv:2412.16560, https://arxiv.org/abs/2412.16560. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_16560.Algorithms.HTable
public import CslibFrontier.Computability.WordRAM.ListOutput

import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import Mathlib.Tactic.Linarith

/-!
# Linear-Time Word-RAM Computation of the `r`-Vector and `ρ(u)`

Formalization of Section 4.2 (`subsec-algo-rho`), Figure 1 (`fig-algo-rvector`), and
Corollary `coro-algo-rho` of Philippe Schnoebelen and Isa Vialard, "On the piecewise complexity of
words" (`arXiv:2412.16560`).

## Main definitions

* `finWordRVector`, `finWordMinimalityIndex`: word-RAM target functions for the `r`-vector and
  minimality index `ρ(u)` of a `FinWord`.
* `RVector.coreCode`: reusable standard word-RAM implementation of Figure 1 (`fig-algo-rvector`)
  with sentinel-guarded stack operations.
* `RVector.listCode`, `RVector.listProgram`: list-output word-RAM program returning `rVector u` in
  `O(|A| + |u|)` instructions.
* `RVector.rhoCode`, `RVector.rhoProgram`: standard word-RAM program computing `ρ(u)` in
  `O(|A| + |u|)` instructions by running `RVector.coreCode` on `u` and `u.reverse`.

## Main results

* `rVector_computesListInTime`: Figure 1 (`fig-algo-rvector`) computes `rVector u` in
  `O(|A| + |u|)` instructions on the standard word RAM.
* `minimalityIndex_uniformComputableInTimeLogWord` (Corollary `coro-algo-rho`): `ρ(u)` is
  uniformly computable on the standard word RAM in `O(|A| + |u|)` instructions under the
  transdichotomous word-size assumption `w ≥ 2 · (⌊log₂(|A| + |u| + 1)⌋ + 1)`.
-/

public section

namespace Papers.arxiv_2412_16560

open Cslib.WordRAM

universe u

section PureHelpers

/-- Entrywise mirror identity relating `lVector u` to `rVector u.reverse`. -/
theorem getElem_lVector_eq_getElem_rVector_reverse {A : Type u} (u : List A) {i : ℕ}
    (hi : i < u.length) :
    (lVector u)[i]'(by simpa using hi) =
      (rVector u.reverse)[u.length - 1 - i]'(by simp; omega) := by
  rw [getElem_lVector, getElem_rVector, leftDistLetter_eq_rightDistLetter_reverse]
  congr 1
  · rw [List.take_reverse]
    congr 2
    omega
  · rw [List.getElem_reverse]
    congr 1
    omega

/-- Prefix maximum `max_{0 ≤ j < m} (r_j + ℓ_j + 1)`, evaluating to `0` at `m = 0` and to
`minimalityIndex u` at `m = u.length`. -/
private noncomputable def prefixMaxRho {A : Type u} (u : List A) : ℕ → ℕ
  | 0 => 0
  | m + 1 =>
    if hm : m < u.length then
      max (prefixMaxRho u m)
        ((rVector u)[m]'(by simpa using hm) +
          (rVector u.reverse)[u.length - 1 - m]'(by simp; omega) + 1)
    else
      prefixMaxRho u m

private theorem prefixMaxRho_zero {A : Type u} (u : List A) : prefixMaxRho u 0 = 0 := rfl

private theorem prefixMaxRho_succ_of_lt {A : Type u} (u : List A) {m : ℕ} (hm : m < u.length) :
    prefixMaxRho u (m + 1) =
      max (prefixMaxRho u m)
        ((rVector u)[m]'(by simpa using hm) +
          (rVector u.reverse)[u.length - 1 - m]'(by simp; omega) + 1) := by
  simp [prefixMaxRho, hm]

private theorem le_prefixMaxRho {A : Type u} (u : List A) {m j : ℕ} (hjm : j < m)
    (hj : j < u.length) :
    (rVector u)[j]'(by simpa using hj) +
        (rVector u.reverse)[u.length - 1 - j]'(by simp; omega) + 1 ≤
      prefixMaxRho u m := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hm : m < u.length
    · rw [prefixMaxRho_succ_of_lt u hm]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hjm with hlt | rfl
      · exact (ih hlt).trans (le_max_left _ _)
      · exact le_max_right _ _
    · simp only [prefixMaxRho, hm, ↓reduceDIte]
      exact ih (by omega)

private theorem prefixMaxRho_le {A : Type u} (u : List A) {m B : ℕ}
    (hB : ∀ j : ℕ, j < m → (hj : j < u.length) →
      (rVector u)[j]'(by simpa using hj) +
        (rVector u.reverse)[u.length - 1 - j]'(by simp; omega) + 1 ≤ B) :
    prefixMaxRho u m ≤ B := by
  induction m with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    by_cases hm : m < u.length
    · rw [prefixMaxRho_succ_of_lt u hm]
      exact max_le (ih fun j hjm hj ↦ hB j (by omega) hj) (hB m (by omega) hm)
    · simp only [prefixMaxRho, hm, ↓reduceDIte]
      exact ih fun j hjm hj ↦ hB j (by omega) hj

private theorem prefixMaxRho_length {A : Type u} (u : List A) :
    prefixMaxRho u u.length = minimalityIndex u := by
  cases u with
  | nil => simp [prefixMaxRho_zero, minimalityIndex_nil]
  | cons a t =>
    have hne : a :: t ≠ [] := List.cons_ne_nil a t
    rw [minimalityIndex_eq_sup_rVector_lVector hne]
    apply le_antisymm
    · refine prefixMaxRho_le (a :: t) fun j _ hj ↦ ?_
      rw [← getElem_lVector_eq_getElem_rVector_reverse (a :: t) hj]
      exact Finset.le_sup'
        (f := fun i : Fin (a :: t).length ↦
          (rVector (a :: t))[i.1]'(by rw [length_rVector]; exact i.2) +
            (lVector (a :: t))[i.1]'(by rw [length_lVector]; exact i.2) + 1)
        (Finset.mem_univ ⟨j, hj⟩)
    · refine Finset.sup'_le _ _ fun i _ ↦ ?_
      rw [getElem_lVector_eq_getElem_rVector_reverse (a :: t) i.2]
      exact le_prefixMaxRho (a :: t) i.2 i.2

/-- Word-RAM target function: the `r`-vector of a `FinWord`. -/
noncomputable def finWordRVector (inst : FinWord) : List ℕ :=
  rVector inst.2

theorem finWordRVector_eq (inst : FinWord) : finWordRVector inst = rVector inst.2 := by rfl

/-- Word-RAM target function: the minimality index `ρ(u)` of a `FinWord`. -/
noncomputable def finWordMinimalityIndex (inst : FinWord) : ℕ :=
  minimalityIndex inst.2

theorem finWordMinimalityIndex_eq (inst : FinWord) :
    finWordMinimalityIndex inst = minimalityIndex inst.2 := by rfl

end PureHelpers

namespace RVector

private abbrev rZero : Fin 16 := 0
private abbrev rOne : Fin 16 := 1
private abbrev rTwo : Fin 16 := 2
private abbrev rK : Fin 16 := 3
private abbrev rN : Fin 16 := 4
private abbrev rWord : Fin 16 := 5
private abbrev rLocc : Fin 16 := 6
private abbrev rStack : Fin 16 := 7
private abbrev rOut : Fin 16 := 8
private abbrev rI : Fin 16 := 9
private abbrev rSp : Fin 16 := 10
private abbrev rA : Fin 16 := 11
private abbrev rLa : Fin 16 := 12
private abbrev rJ : Fin 16 := 13
private abbrev rTop : Fin 16 := 14
/-- Scratch address register and final output register for `listCode` and `rhoCode`. -/
abbrev rAns : Fin 16 := 15

/-- Initialize `locc[0 .. k - 1] = 1` (representing "unseen", shifted by `+1`). -/
def initLoccCode : Code .standard 16 :=
  ram[
    rI ← #0;
    while rI < rK do [
      rAns ← rLocc + rI;
      *rAns ← rOne;
      rI ← rI + rOne
    ]
  ]

/-- Pop one element from the monotone stack `L`, saving it in `rJ` and refreshing `rTop`. -/
def popBody : Code .standard 16 :=
  ram[
    rJ ← rTop;
    rSp ← rSp - rOne;
    rAns ← rSp - rOne;
    rAns ← rStack + rAns;
    rTop ← *rAns
  ]

/-- One outer iteration of Figure 1 (`fig-algo-rvector`), processing position `rI`. -/
def outerBody : Code .standard 16 :=
  ram[
    rAns ← rWord + rI;
    rA ← *rAns;
    rAns ← rLocc + rA;
    rLa ← *rAns;
    rLa ← rLa - rOne;
    rAns ← rSp - rOne;
    rAns ← rStack + rAns;
    rTop ← *rAns;
    while rLa < rTop do [ ⟪popBody⟫ ];
    if rJ = rOne then [
      rTop ← #0
    ] else [
      rAns ← rJ - rTwo;
      rAns ← rOut + rAns;
      rTop ← *rAns;
      rTop ← rTop + rOne
    ];
    rAns ← rOut + rI;
    *rAns ← rTop;
    rAns ← rStack + rSp;
    *rAns ← rJ;
    rSp ← rSp + rOne;
    rTop ← rI + rTwo;
    rAns ← rStack + rSp;
    *rAns ← rTop;
    rSp ← rSp + rOne;
    rAns ← rLocc + rA;
    *rAns ← rTop;
    rI ← rI + rOne
  ]

/-- Reusable standard word-RAM subroutine implementing Figure 1 (`fig-algo-rvector`) on a word
stored at `[rWord, rWord + rN)`, writing `rVector u` into `[rOut, rOut + rN)`. -/
def coreCode : Code .standard 16 :=
  ram[
    ⟪initLoccCode⟫;
    *rStack ← rZero;
    rAns ← rStack + rOne;
    *rAns ← rOne;
    rSp ← #2;
    rI ← #0;
    while rI < rN do [ ⟪outerBody⟫ ]
  ]

/-- Full list-output standard word-RAM program implementing Figure 1 (`fig-algo-rvector`). -/
def listCode : Code .standard 16 :=
  ram[
    rZero ← #0;
    rOne ← #1;
    rTwo ← #2;
    rN ← *rZero;
    rN ← rN - rOne;
    rK ← *rOne;
    rWord ← #2;
    rLocc ← rTwo + rN;
    rStack ← rLocc + rK;
    rOut ← rStack + rN;
    rOut ← rOut + rTwo;
    *rOut ← rN;
    rOut ← rOut + rOne;
    ⟪coreCode⟫;
    rAns ← rOut - rOne
  ]

/-- Flat word-RAM program returning `rVector u` as a length-prefixed array. -/
def listProgram : Program .standard 16 := listCode.program rAns

/-- Copy `u[0 .. n - 1]` from `2 .. 2 + n - 1` into `[rWord, rWord + n)` in reverse order. -/
def reverseBody : Code .standard 16 :=
  ram[
    rTop ← rN - rI;
    rTop ← rTop - rOne;
    rAns ← rTwo + rTop;
    rA ← *rAns;
    rAns ← rWord + rI;
    *rAns ← rA;
    rI ← rI + rOne
  ]

/-- Scan `i = 0 .. n - 1` accumulating `max (r[i] + r_rev[n - 1 - i] + 1)` in `rSp`. -/
def scanRhoBody : Code .standard 16 :=
  ram[
    rAns ← rWord + rI;
    rA ← *rAns;
    rTop ← rN - rI;
    rTop ← rTop - rOne;
    rAns ← rOut + rTop;
    rJ ← *rAns;
    rA ← rA + rJ;
    rA ← rA + rOne;
    if rSp < rA then [
      rSp ← rA
    ] else [
      rSp ← rSp
    ];
    rI ← rI + rOne
  ]

/-- Full standard word-RAM program computing `ρ(u)` in `O(|A| + |u|)` instructions
(Corollary `coro-algo-rho`). -/
def rhoCode : Code .standard 16 :=
  ram[
    rZero ← #0;
    rOne ← #1;
    rTwo ← #2;
    rN ← *rZero;
    rN ← rN - rOne;
    rK ← *rOne;
    rWord ← #2;
    rLocc ← rTwo + rN;
    rStack ← rLocc + rK;
    rOut ← rStack + rN;
    rOut ← rOut + rTwo;
    ⟪coreCode⟫;
    rWord ← rOut + rN;
    rI ← #0;
    while rI < rN do [ ⟪reverseBody⟫ ];
    rOut ← rWord + rN;
    ⟪coreCode⟫;
    rWord ← rStack + rN;
    rWord ← rWord + rTwo;
    rSp ← #0;
    rI ← #0;
    while rI < rN do [ ⟪scanRhoBody⟫ ];
    rAns ← rSp
  ]

/-- Flat word-RAM program returning `ρ(u)`. -/
def rhoProgram : Program .standard 16 := rhoCode.program rAns

/-- Two half-open address intervals `[a₁, a₁ + l₁)` and `[a₂, a₂ + l₂)` are disjoint. -/
private def Disj (a₁ l₁ a₂ l₂ : ℕ) : Prop :=
  a₁ + l₁ ≤ a₂ ∨ a₂ + l₂ ≤ a₁

private theorem Disj.symm {a₁ l₁ a₂ l₂ : ℕ} (h : Disj a₁ l₁ a₂ l₂) : Disj a₂ l₂ a₁ l₁ :=
  Or.symm h

private theorem Disj.ne {a₁ l₁ a₂ l₂ x y : ℕ} (h : Disj a₁ l₁ a₂ l₂)
    (hx : a₁ ≤ x ∧ x < a₁ + l₁) (hy : a₂ ≤ y ∧ y < a₂ + l₂) : x ≠ y := by
  rcases h with h | h <;> omega

/-- Strict monotonicity of `f` on `[0, m)` from adjacent strict inequalities. -/
private theorem strictMono_on_range {f : ℕ → ℕ} {m : ℕ}
    (hstep : ∀ s : ℕ, s + 1 < m → f s < f (s + 1)) {a b : ℕ} (hab : a < b) (hb : b < m) :
    f a < f b := by
  induction b with
  | zero => omega
  | succ b ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hab with hlt | rfl
    · exact lt_trans (ih hlt (by omega)) (hstep b hb)
    · exact hstep a hb

private theorem mono_on_range {f : ℕ → ℕ} {m : ℕ}
    (hstep : ∀ s : ℕ, s + 1 < m → f s < f (s + 1)) {a b : ℕ} (hab : a ≤ b) (hb : b < m) :
    f a ≤ f b := by
  rcases lt_or_eq_of_le hab with hlt | rfl
  · exact le_of_lt (strictMono_on_range hstep hlt hb)
  · exact le_rfl

/-- Existence of the unique split index `s* ∈ [1, m)` with `f (s* - 1) ≤ t < f s*`. -/
private theorem exists_stack_split {f : ℕ → ℕ} {m t : ℕ} (hm : 2 ≤ m)
    (h0 : f 0 = 0) (htop : t < f (m - 1)) :
    ∃ s : ℕ, 1 ≤ s ∧ s < m ∧ f (s - 1) ≤ t ∧ t < f s := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hprev : t < f (m - 1)
    · have hm2 : 2 ≤ m := by
        by_contra hlt
        have hm1 : m = 1 := by omega
        subst hm1
        simp [h0] at hprev
      obtain ⟨s, hs1, hsm, hle, hlt⟩ := ih hm2 hprev
      exact ⟨s, hs1, by omega, hle, hlt⟩
    · refine ⟨m, by omega, by omega, by omega, by simpa using htop⟩

/-- Core loop invariant for Figure 1 (`fig-algo-rvector`) after processing prefix `0 .. i - 1`. -/
private structure CoreInv (k : ℕ+) (u : List (Fin k.1))
    (wordBase loccBase stackBase outBase i sp : ℕ) (mem : ℕ → ℕ) : Prop where
  hi : i ≤ u.length
  hsp_lo : 2 ≤ sp
  hsp_hi : sp ≤ i + 2
  hword : ∀ m : ℕ, (hm : m < u.length) → mem (wordBase + m) = (u[m]'hm).1
  hlocc : ∀ a : Fin k.1,
    (mem (loccBase + a.1) = 1 ∧
      ∀ m : ℕ, (hm : m < i) → u[m]'(lt_of_lt_of_le hm hi) ≠ a) ∨
    (∃ q : ℕ, ∃ hq : q < i, mem (loccBase + a.1) = q + 2 ∧
      u[q]'(lt_of_lt_of_le hq hi) = a ∧
      ∀ m : ℕ, q < m → (hm : m < i) → u[m]'(lt_of_lt_of_le hm hi) ≠ a)
  hout : ∀ m : ℕ, (hm : m < i) → mem (outBase + m) = (rVector u)[m]'(by simp; omega)
  hst0 : mem (stackBase + 0) = 0
  hst1 : mem (stackBase + 1) = 1
  hmono : ∀ s : ℕ, s + 1 < sp → mem (stackBase + s) < mem (stackBase + (s + 1))
  htop_st : (i = 0 ∧ sp = 2) ∨ (0 < i ∧ 3 ≤ sp ∧ mem (stackBase + (sp - 1)) = i + 1)
  hst_val : ∀ s : ℕ, 2 ≤ s → s < sp →
    ∃ p : ℕ, ∃ hp : p < i, mem (stackBase + s) = p + 2 ∧
      (rVector u)[p]'(by simp; omega) = s - 2 ∧
      ∀ m : ℕ, p < m → (hm : m < i) → s - 2 < (rVector u)[m]'(by simp; omega)

/-- Memory preservation predicate outside the three mutable buffers (`locc`, `stack`, `out`). -/
private def InMutable (loccBase stackBase outBase k n addr : ℕ) : Prop :=
  (loccBase ≤ addr ∧ addr < loccBase + k) ∨
  (stackBase ≤ addr ∧ addr < stackBase + (n + 2)) ∨
  (outBase ≤ addr ∧ addr < outBase + n)

private theorem exec_initLoccCode {w loccBase k : ℕ} (x : Data 16)
    (h1 : x.regs rOne = 1) (hk : x.regs rK = k) (hlocc : x.regs rLocc = loccBase)
    (hfit : Fits w (loccBase + k)) :
    ∃ y, ExecWithin w initLoccCode x y (5 * k + 3) ∧
      (∀ a : ℕ, a < k → y.mem (loccBase + a) = 1) ∧
      (∀ addr : ℕ, ¬(loccBase ≤ addr ∧ addr < loccBase + k) → y.mem addr = x.mem addr) ∧
      (∀ reg : Fin 16, reg ≠ rI → reg ≠ rAns → y.regs reg = x.regs reg) := by
  unfold initLoccCode
  wram_exec
  let P (i : ℕ) (s : Data 16) : Prop :=
    (∀ reg : Fin 16, reg ≠ rI → reg ≠ rAns → s.regs reg = x.regs reg) ∧
    (∀ a : ℕ, a < i → s.mem (loccBase + a) = 1) ∧
    (∀ addr : ℕ, ¬(loccBase ≤ addr ∧ addr < loccBase + i) → s.mem addr = x.mem addr)
  refine WP.of_spec (ExecWithin.loop_count (index := rI) (limit := rK) (N := k) (T := 3)
    P (fun s hs ↦ (hs.1 rK (by decide) (by decide)).trans hk) ?_
    (by wram_simp; exact Nat.zero_le _) ?_) ?_
  · intro s hs hlt
    obtain ⟨hreg, hwr, hout⟩ := hs
    have hs1 : s.regs rOne = 1 := (hreg rOne (by decide) (by decide)).trans h1
    have hsl : s.regs rLocc = loccBase := (hreg rLocc (by decide) (by decide)).trans hlocc
    have hf1 : Fits w (loccBase + s.regs rI) := hfit.of_le (by omega)
    have hf2 : Fits w (s.regs rI + 1) := hfit.of_le (by omega)
    wram_exec [hs1, hsl]
    refine ⟨⟨fun reg hr1 hr2 ↦ by wram_simp [hr1, hr2, hreg reg hr1 hr2], ?_, ?_⟩,
      by wram_simp⟩
    · intro a ha
      by_cases hai : a = s.regs rI
      · subst hai; wram_simp
      · wram_simp; exact hwr a (by omega)
    · intro addr hna
      wram_simp
      exact hout addr (by omega)
  · refine ⟨fun reg hr1 hr2 ↦ by wram_simp [hr1, hr2],
      fun a ha ↦ by wram_simp at ha, fun addr _ ↦ rfl⟩
  · rintro y ⟨⟨hreg, hwr, hout⟩, _⟩
    exact ⟨by omega, hwr, hout, hreg⟩

private theorem exec_popLoop {w stackBase sp₀ sStar la : ℕ} (x : Data 16)
    (h1 : x.regs rOne = 1) (hst : x.regs rStack = stackBase)
    (hsp : x.regs rSp = sp₀) (hla : x.regs rLa = la)
    (htop : x.regs rTop = x.mem (stackBase + (sp₀ - 1)))
    (hs1 : 1 ≤ sStar) (hss : sStar < sp₀)
    (hmono : ∀ s : ℕ, s + 1 < sp₀ → x.mem (stackBase + s) < x.mem (stackBase + (s + 1)))
    (hle : x.mem (stackBase + (sStar - 1)) ≤ la) (hlt : la < x.mem (stackBase + sStar))
    (hfit : Fits w (stackBase + sp₀)) :
    ∃ y, ExecWithin w (.loop (.lt rLa rTop) popBody) x y (7 * (sp₀ - sStar) + 2) ∧
      y.regs rSp = sStar ∧
      y.regs rJ = x.mem (stackBase + sStar) ∧
      y.mem = x.mem ∧
      (∀ reg : Fin 16, reg ≠ rSp → reg ≠ rJ → reg ≠ rTop → reg ≠ rAns →
        y.regs reg = x.regs reg) := by
  let I (s : Data 16) : Prop :=
    sStar ≤ s.regs rSp ∧ s.regs rSp ≤ sp₀ ∧
    s.regs rTop = x.mem (stackBase + (s.regs rSp - 1)) ∧
    (s.regs rSp < sp₀ → s.regs rJ = x.mem (stackBase + s.regs rSp)) ∧
    s.mem = x.mem ∧
    (∀ reg : Fin 16, reg ≠ rSp → reg ≠ rJ → reg ≠ rTop → reg ≠ rAns → s.regs reg = x.regs reg)
  let Φ (s : Data 16) : ℕ := 7 * (s.regs rSp - sStar)
  have hloop := ExecWithin.loop_potential (w := w) (cond := .lt rLa rTop) (body := popBody)
    I Φ (x := x) ?_ ⟨by omega, by omega, by rwa [hsp], fun h ↦ by omega, rfl, fun _ _ _ _ _ ↦ rfl⟩
  · obtain ⟨y, hy, ⟨hge, hle_sp, hytop, hyJ, hymem, hyreg⟩, hnot⟩ := hloop
    have hyla : y.regs rLa = la :=
      (hyreg rLa (by decide) (by decide) (by decide) (by decide)).trans hla
    have hnot' : ¬(la < x.mem (stackBase + (y.regs rSp - 1))) := by
      simpa [Cond.Holds, hyla, hytop] using hnot
    have hysp : y.regs rSp = sStar := by
      by_contra hne
      have hgt : sStar ≤ y.regs rSp - 1 := by omega
      have hle_f := mono_on_range hmono hgt (by omega)
      exact hnot' (lt_of_lt_of_le hlt hle_f)
    have hJ : y.regs rJ = x.mem (stackBase + sStar) := by
      have := hyJ (by omega)
      rwa [hysp] at this
    exact ⟨y, by simpa [Φ, hsp] using hy, hysp, hJ, hymem, hyreg⟩
  · intro s ⟨hge, hle_sp, hstop, _, hsmem, hsreg⟩ hcond
    have hsla : s.regs rLa = la :=
      (hsreg rLa (by decide) (by decide) (by decide) (by decide)).trans hla
    have hlt_top : la < x.mem (stackBase + (s.regs rSp - 1)) := by
      simpa [Cond.Holds, hsla, hstop] using hcond
    have hsgt : sStar < s.regs rSp := by
      by_contra hle'
      have heq : s.regs rSp = sStar := by omega
      rw [heq] at hlt_top
      omega
    have hs1' : s.regs rOne = 1 :=
      (hsreg rOne (by decide) (by decide) (by decide) (by decide)).trans h1
    have hsst : s.regs rStack = stackBase :=
      (hsreg rStack (by decide) (by decide) (by decide) (by decide)).trans hst
    have hf1 : Fits w (s.regs rSp - 1) := hfit.of_le (by omega)
    have hf2 : Fits w (s.regs rSp - 1 - 1) := hfit.of_le (by omega)
    have hf3 : Fits w (stackBase + (s.regs rSp - 1 - 1)) := hfit.of_le (by omega)
    have hstep : ∃ y, ExecWithin w popBody s y 5 ∧ I y ∧ 5 + 2 + Φ y ≤ Φ s := by
      unfold popBody
      wram_exec [hs1', hsst]
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · wram_simp; omega
      · wram_simp; omega
      · wram_simp [hsmem]
      · intro _; wram_simp [hstop]
      · exact hsmem
      · intro reg hr1 hr2 hr3 hr4
        wram_simp [hr1, hr2, hr3, hr4, hsreg reg hr1 hr2 hr3 hr4]
      · dsimp only [Φ]; wram_simp; omega
    obtain ⟨y, hy, hIy, hΦ⟩ := hstep
    exact ⟨y, 5, hy, hIy, hΦ⟩

private theorem exec_outerBody {w : ℕ} {k : ℕ+} {u : List (Fin k.1)}
    {wordBase loccBase stackBase outBase i sp : ℕ} (x : Data 16)
    (hi_lt : i < u.length)
    (h1 : x.regs rOne = 1) (h2 : x.regs rTwo = 2)
    (hwb : x.regs rWord = wordBase) (hlb : x.regs rLocc = loccBase)
    (hsb : x.regs rStack = stackBase) (hob : x.regs rOut = outBase)
    (hi_reg : x.regs rI = i) (hsp_reg : x.regs rSp = sp)
    (hinv : CoreInv k u wordBase loccBase stackBase outBase i sp x.mem)
    (hdWL : Disj wordBase u.length loccBase k.1)
    (hdWS : Disj wordBase u.length stackBase (u.length + 2))
    (hdWO : Disj wordBase u.length outBase u.length)
    (hdLS : Disj loccBase k.1 stackBase (u.length + 2))
    (hdLO : Disj loccBase k.1 outBase u.length)
    (hdSO : Disj stackBase (u.length + 2) outBase u.length)
    (hfitW : Fits w (wordBase + u.length))
    (hfitL : Fits w (loccBase + k.1))
    (hfitS : Fits w (stackBase + (u.length + 2)))
    (hfitO : Fits w (outBase + u.length))
    (hfitN : Fits w (u.length + 2)) :
    ∃ y sp', ExecWithin w outerBody x y (7 * (sp + 2 - sp') + 28) ∧
      CoreInv k u wordBase loccBase stackBase outBase (i + 1) sp' y.mem ∧
      y.regs rI = i + 1 ∧ y.regs rSp = sp' ∧ sp' ≤ sp + 1 ∧
      (∀ addr : ℕ, ¬InMutable loccBase stackBase outBase k.1 u.length addr →
        y.mem addr = x.mem addr) ∧
      (∀ reg : Fin 16, reg ≠ rI → reg ≠ rSp → reg ≠ rA → reg ≠ rLa → reg ≠ rJ →
        reg ≠ rTop → reg ≠ rAns → y.regs reg = x.regs reg) := by
  obtain ⟨_, hsp_lo, hsp_hi, hword, hlocc, hout, hst0, hst1, hmono, htop_st, hst_val⟩ := hinv
  let aFin : Fin k.1 := u[i]'hi_lt
  have hword_i : x.mem (wordBase + i) = aFin.1 := hword i hi_lt
  have ha_lt : aFin.1 < k.1 := aFin.2
  have hla_bounds : 1 ≤ x.mem (loccBase + aFin.1) ∧
      x.mem (loccBase + aFin.1) ≤ x.mem (stackBase + (sp - 1)) := by
    rcases hlocc aFin with ⟨h1', _⟩ | ⟨q, hq, hq_eq, _, _⟩
    · refine ⟨by omega, ?_⟩
      rcases htop_st with ⟨_, hsp2⟩ | ⟨_, _, htop_eq⟩
      · rw [hsp2]; simp [hst1, h1']
      · rw [htop_eq]; omega
    · rcases htop_st with ⟨hi0, _⟩ | ⟨_, _, htop_eq⟩
      · omega
      · rw [hq_eq, htop_eq]; omega
  let la : ℕ := x.mem (loccBase + aFin.1) - 1
  have hlt_top : la < x.mem (stackBase + (sp - 1)) := by omega
  obtain ⟨sStar, hs1, hss, hst_le, hst_lt⟩ :=
    exists_stack_split (f := fun s ↦ x.mem (stackBase + s)) hsp_lo hst0 hlt_top
  have hf_wi : Fits w (wordBase + i) := hfitW.of_le (by omega)
  have hf_la : Fits w (loccBase + aFin.1) := hfitL.of_le (by omega)
  have hf_la1 : Fits w la := hfitN.of_le (by
    rcases htop_st with ⟨_, hsp2⟩ | ⟨_, _, htop_eq⟩
    · rw [hsp2] at hlt_top; simp [hst1] at hlt_top; omega
    · rw [htop_eq] at hlt_top; omega)
  have hf_sp1 : Fits w (sp - 1) := hfitN.of_le (by omega)
  have hf_st_sp1 : Fits w (stackBase + (sp - 1)) := hfitS.of_le (by omega)
  have hf_st_sp : Fits w (stackBase + sp) := hfitS.of_le (by omega)
  have hri_val :
      (x.mem (stackBase + sStar) = 1 → (rVector u)[i]'(by simp; omega) = 0 ∧ sStar = 1) ∧
      (x.mem (stackBase + sStar) ≠ 1 →
        2 ≤ sStar ∧ ∃ p : ℕ, ∃ hp : p < i, x.mem (stackBase + sStar) = p + 2 ∧
          (rVector u)[p]'(by simp; omega) = sStar - 2 ∧
          (rVector u)[i]'(by simp; omega) = sStar - 1) := by
    constructor
    · intro hj1
      have hsStar_eq : sStar = 1 := by
        by_contra hne
        have hgt : 1 < sStar := by omega
        have := strictMono_on_range hmono hgt hss
        rw [hst1, hj1] at this
        omega
      have hfirst : ∀ m : ℕ, (hm : m < i) → u[m]'(lt_trans hm hi_lt) ≠ aFin := by
        rcases hlocc aFin with ⟨_, hnf⟩ | ⟨q, hq, hq_eq, _, _⟩
        · exact hnf
        · dsimp only [la] at hst_lt
          rw [hq_eq] at hst_lt
          omega
      exact ⟨getElem_rVector_eq_zero_of_first_occ u hi_lt hfirst, hsStar_eq⟩
    · intro hjne
      have hs2 : 2 ≤ sStar := by
        by_contra hlt2
        have heq1 : sStar = 1 := by omega
        rw [heq1, hst1] at hjne
        exact hjne rfl
      obtain ⟨p, hp, hp_eq, hrv_p, hrv_gt⟩ := hst_val sStar hs2 hss
      rcases hlocc aFin with ⟨h1', _⟩ | ⟨q, hq, hq_eq, huq, hlast⟩
      · have hle1 : x.mem (stackBase + 1) ≤ x.mem (stackBase + (sStar - 1)) :=
          mono_on_range hmono (by omega) (by omega)
        rw [hst1] at hle1
        dsimp only [la] at hst_le
        omega
      · have hqp : q ≤ p := by
          dsimp only [la] at hst_lt
          rw [hq_eq] at hst_lt
          omega
        have hr_eq : (rVector u)[i]'(by simp; omega) = sStar - 1 := by
          rw [getElem_rVector_eq_succ_inf u hq hi_lt huq hlast]
          have hinf : (Finset.Ico q i).inf' (Finset.nonempty_Ico.mpr hq)
              (fun m ↦ (rVector u).getD m 0) = sStar - 2 := by
            apply le_antisymm
            · have hp_mem : p ∈ Finset.Ico q i := Finset.mem_Ico.mpr ⟨hqp, hp⟩
              have hle' := Finset.inf'_le (f := fun m ↦ (rVector u).getD m 0) hp_mem
              have hgetD : (rVector u).getD p 0 = (rVector u)[p]'(by simp; omega) := by
                have hp' : p < (rVector u).length := by simp; omega
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp', Option.getD_some]
              rw [hgetD, hrv_p] at hle'
              exact hle'
            · refine Finset.le_inf' _ _ fun m hm ↦ ?_
              rw [Finset.mem_Ico] at hm
              have hgetD : (rVector u).getD m 0 = (rVector u)[m]'(by simp; omega) := by
                have hm' : m < (rVector u).length := by simp; omega
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm', Option.getD_some]
              rw [hgetD]
              by_cases hs3 : 3 ≤ sStar
              · obtain ⟨p', hp', hp'_eq, _, hgt'⟩ := hst_val (sStar - 1) (by omega) (by omega)
                have hp'_lt_q : p' < q := by
                  dsimp only [la] at hst_le
                  rw [hq_eq] at hst_le
                  omega
                have := hgt' m (by omega) hm.2
                omega
              · omega
          rw [hinf]
          omega
        exact ⟨hs2, p, hp, hp_eq, hrv_p, hr_eq⟩
  have hmain : ∃ y, ExecWithin w outerBody x y (7 * (sp - sStar) + 28) ∧
      CoreInv k u wordBase loccBase stackBase outBase (i + 1) (sStar + 2) y.mem ∧
      y.regs rI = i + 1 ∧ y.regs rSp = sStar + 2 ∧
      (∀ addr : ℕ, ¬InMutable loccBase stackBase outBase k.1 u.length addr →
        y.mem addr = x.mem addr) ∧
      (∀ reg : Fin 16, reg ≠ rI → reg ≠ rSp → reg ≠ rA → reg ≠ rLa → reg ≠ rJ →
        reg ≠ rTop → reg ≠ rAns → y.regs reg = x.regs reg) := by
    unfold outerBody
    wram_exec [h1, hwb, hlb, hsb, hi_reg, hsp_reg, hword_i]
    wram_call (exec_popLoop (stackBase := stackBase) (sp₀ := sp) (sStar := sStar) (la := la)
      (h1 := by wram_simp [h1]) (hst := by wram_simp [hsb]) (hsp := by wram_simp [hsp_reg])
      (hla := by wram_simp; rfl) (htop := by wram_simp) (hs1 := hs1) (hss := hss)
      (hmono := hmono) (hle := hst_le) (hlt := hst_lt) (hfit := hf_st_sp))
      with y1 ⟨hy1_sp, hy1_J, hy1_mem, hy1_reg⟩
    have hy1_1 : y1.regs rOne = 1 :=
      (hy1_reg rOne (by decide) (by decide) (by decide) (by decide)).trans (by wram_simp [h1])
    have hy1_2 : y1.regs rTwo = 2 :=
      (hy1_reg rTwo (by decide) (by decide) (by decide) (by decide)).trans (by wram_simp [h2])
    have hy1_lb : y1.regs rLocc = loccBase :=
      (hy1_reg rLocc (by decide) (by decide) (by decide) (by decide)).trans (by wram_simp [hlb])
    have hy1_sb : y1.regs rStack = stackBase :=
      (hy1_reg rStack (by decide) (by decide) (by decide) (by decide)).trans (by wram_simp [hsb])
    have hy1_ob : y1.regs rOut = outBase :=
      (hy1_reg rOut (by decide) (by decide) (by decide) (by decide)).trans (by wram_simp [hob])
    have hy1_I : y1.regs rI = i :=
      (hy1_reg rI (by decide) (by decide) (by decide) (by decide)).trans (by wram_simp [hi_reg])
    have hy1_A : y1.regs rA = aFin.1 :=
      (hy1_reg rA (by decide) (by decide) (by decide) (by decide)).trans (by wram_simp [hword_i])
    have hf_oi : Fits w (outBase + i) := hfitO.of_le (by omega)
    have hf_st_s : Fits w (stackBase + sStar) := hfitS.of_le (by omega)
    have hf_st_s1 : Fits w (stackBase + (sStar + 1)) := hfitS.of_le (by omega)
    have hf_s1 : Fits w (sStar + 1) := hfitN.of_le (by omega)
    have hf_s2 : Fits w (sStar + 2) := hfitN.of_le (by omega)
    have hf_i2 : Fits w (i + 2) := hfitN.of_le (by omega)
    have hf_i1 : Fits w (i + 1) := hfitN.of_le (by omega)
    have hpost : ∀ (rv : ℕ) (zmem : ℕ → ℕ),
        rv = (rVector u)[i]'(by simp; omega) →
        (rv = sStar - 1) →
        x.mem (stackBase + sStar) < i + 2 →
        (zmem = fun addr ↦
          if addr = loccBase + aFin.1 then i + 2
          else if addr = stackBase + (sStar + 1) then i + 2
          else if addr = stackBase + sStar then x.mem (stackBase + sStar)
          else if addr = outBase + i then rv
          else x.mem addr) →
        CoreInv k u wordBase loccBase stackBase outBase (i + 1) (sStar + 2) zmem ∧
        (∀ addr : ℕ, ¬InMutable loccBase stackBase outBase k.1 u.length addr →
          zmem addr = x.mem addr) := by
      intro rv zmem hrv_eq hrv_s hst_lt_i2 hzmem
      constructor
      · refine ⟨by omega, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro m hm
          rw [hzmem]
          have h1' : wordBase + m ≠ loccBase + aFin.1 :=
            hdWL.ne ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
          have h2' : wordBase + m ≠ stackBase + (sStar + 1) :=
            hdWS.ne ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
          have h3' : wordBase + m ≠ stackBase + sStar :=
            hdWS.ne ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
          have h4' : wordBase + m ≠ outBase + i :=
            hdWO.ne ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
          simp only [h1', h2', h3', h4', ↓reduceIte]
          exact hword m hm
        · intro b
          rw [hzmem]
          by_cases hba : b = aFin
          · subst hba
            right
            refine ⟨i, by omega, by simp, rfl, fun m hm1 hm2 ↦ by omega⟩
          · have hne1 : loccBase + b.1 ≠ loccBase + aFin.1 := by
              intro heq; exact hba (Fin.ext (by omega))
            have hne2 : loccBase + b.1 ≠ stackBase + (sStar + 1) :=
              hdLS.ne ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
            have hne3 : loccBase + b.1 ≠ stackBase + sStar :=
              hdLS.ne ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
            have hne4 : loccBase + b.1 ≠ outBase + i :=
              hdLO.ne ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
            simp only [hne1, hne2, hne3, hne4, ↓reduceIte]
            rcases hlocc b with ⟨hb1, hbnf⟩ | ⟨q, hq, hq_eq, huq, hlast⟩
            · left
              refine ⟨hb1, fun m hm ↦ ?_⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt' | rfl
              · exact hbnf m hlt'
              · exact Ne.symm hba
            · right
              refine ⟨q, by omega, hq_eq, huq, fun m hqm hm ↦ ?_⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt' | rfl
              · exact hlast m hqm hlt'
              · exact Ne.symm hba
        · intro m hm
          rw [hzmem]
          have hne1 : outBase + m ≠ loccBase + aFin.1 :=
            (hdLO.symm).ne ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
          have hne2 : outBase + m ≠ stackBase + (sStar + 1) :=
            (hdSO.symm).ne ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
          have hne3 : outBase + m ≠ stackBase + sStar :=
            (hdSO.symm).ne ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
          simp only [hne1, hne2, hne3, ↓reduceIte]
          by_cases hmi : m = i
          · subst hmi; simp [hrv_eq]
          · have hne4 : outBase + m ≠ outBase + i := by omega
            simp only [hne4, ↓reduceIte]
            exact hout m (by omega)
        · rw [hzmem]
          have hne1 : stackBase + 0 ≠ loccBase + aFin.1 :=
            (hdLS.symm).ne ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
          have hne2 : stackBase + 0 ≠ stackBase + (sStar + 1) := by omega
          have hne3 : stackBase + 0 ≠ stackBase + sStar := by omega
          have hne4 : stackBase + 0 ≠ outBase + i :=
            hdSO.ne ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
          simp only [hne1, hne2, hne3, hne4, ↓reduceIte]
          exact hst0
        · rw [hzmem]
          have hne1 : stackBase + 1 ≠ loccBase + aFin.1 :=
            (hdLS.symm).ne ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
          have hne2 : stackBase + 1 ≠ stackBase + (sStar + 1) := by omega
          have hne4 : stackBase + 1 ≠ outBase + i :=
            hdSO.ne ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
          simp only [hne1, hne2, ↓reduceIte]
          split_ifs with h3
          · have : sStar = 1 := by omega
            rw [this]; exact hst1
          · exact hst1
        · intro s hs
          have hval : ∀ t : ℕ, t ≤ sStar + 1 →
              zmem (stackBase + t) =
                if t = sStar + 1 then i + 2 else x.mem (stackBase + t) := by
            intro t ht
            rw [hzmem]
            have hne1 : stackBase + t ≠ loccBase + aFin.1 :=
              (hdLS.symm).ne ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
            have hne4 : stackBase + t ≠ outBase + i :=
              hdSO.ne ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
            simp only [hne1, hne4, ↓reduceIte]
            by_cases ht1 : t = sStar + 1
            · subst ht1; simp
            · have hne2 : stackBase + t ≠ stackBase + (sStar + 1) := by omega
              simp only [ht1, hne2, ↓reduceIte]
              split_ifs with h3
              · have : t = sStar := by omega
                rw [this]
              · rfl
          rw [hval s (by omega), hval (s + 1) (by omega)]
          by_cases hs' : s = sStar
          · rw [hs']
            simp only [show sStar ≠ sStar + 1 by omega, ↓reduceIte]
            exact hst_lt_i2
          · simp only [show s ≠ sStar + 1 by omega, show s + 1 ≠ sStar + 1 by omega, ↓reduceIte]
            exact hmono s (by omega)
        · right
          refine ⟨by omega, by omega, ?_⟩
          rw [hzmem]
          have heq2 : stackBase + (sStar + 2 - 1) = stackBase + (sStar + 1) := by omega
          simp only [heq2, ↓reduceIte, ite_self]
        · intro s hs2 hslt
          have hval : zmem (stackBase + s) =
              if s = sStar + 1 then i + 2 else x.mem (stackBase + s) := by
            rw [hzmem]
            have hne1 : stackBase + s ≠ loccBase + aFin.1 :=
              (hdLS.symm).ne ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
            have hne4 : stackBase + s ≠ outBase + i :=
              hdSO.ne ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
            simp only [hne1, hne4, ↓reduceIte]
            by_cases hs1' : s = sStar + 1
            · subst hs1'; simp
            · have hne2 : stackBase + s ≠ stackBase + (sStar + 1) := by omega
              simp only [hs1', hne2, ↓reduceIte]
              split_ifs with h3
              · have : s = sStar := by omega
                rw [this]
              · rfl
          rw [hval]
          by_cases hs1' : s = sStar + 1
          · subst hs1'
            simp only [↓reduceIte]
            refine ⟨i, by omega, rfl, by rw [← hrv_eq]; omega, fun m hm1 hm2 ↦ by omega⟩
          · simp only [hs1', ↓reduceIte]
            obtain ⟨p, hp, hp_eq, hrv_p, hgt_p⟩ := hst_val s hs2 (by omega)
            refine ⟨p, by omega, hp_eq, hrv_p, fun m hpm hm ↦ ?_⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt' | rfl
            · exact hgt_p m hpm hlt'
            · rw [← hrv_eq, hrv_s]; omega
      · intro addr hna
        rw [hzmem]
        have h1' : addr ≠ loccBase + aFin.1 := fun h ↦
          hna (Or.inl ⟨by omega, by omega⟩)
        have h2' : addr ≠ stackBase + (sStar + 1) := fun h ↦
          hna (Or.inr (Or.inl ⟨by omega, by omega⟩))
        have h3' : addr ≠ stackBase + sStar := fun h ↦
          hna (Or.inr (Or.inl ⟨by omega, by omega⟩))
        have h4' : addr ≠ outBase + i := fun h ↦
          hna (Or.inr (Or.inr ⟨by omega, by omega⟩))
        simp only [h1', h2', h3', h4', ↓reduceIte]
    have hst_lt_sStar : x.mem (stackBase + sStar) < i + 2 := by
      rcases htop_st with ⟨hi0, hsp2⟩ | ⟨_, _, htop_eq⟩
      · have hs1' : sStar = 1 := by omega
        rw [hs1', hst1]; omega
      · have hle' := mono_on_range hmono (a := sStar) (b := sp - 1) (by omega) (by omega)
        omega
    have hy1_mem' : y1.mem = x.mem := by rw [hy1_mem]; rfl
    have hy1_J' : y1.regs rJ = x.mem (stackBase + sStar) := by rw [hy1_J]; rfl
    by_cases hj1 : x.mem (stackBase + sStar) = 1
    · obtain ⟨hr0, hsStar_eq⟩ := hri_val.1 hj1
      wram_exec [hy1_1, hy1_2, hy1_lb, hy1_sb, hy1_ob, hy1_I, hy1_A, hy1_sp, hy1_J', hj1]
      refine ⟨?_, by wram_simp, by wram_simp, ?_,
        fun reg h1' h2' h3' h4' h5' h6' h7' ↦ ?_⟩
      · exact (hpost 0 _ hr0.symm (by omega) hst_lt_sStar (by
          funext addr; simp [Data.write, Data.set, Function.update, hy1_mem', hj1])).1
      · exact (hpost 0 _ hr0.symm (by omega) hst_lt_sStar (by
          funext addr; simp [Data.write, Data.set, Function.update, hy1_mem', hj1])).2
      · have hreg' : y1.regs reg = x.regs reg := by
          rw [hy1_reg reg h2' h5' h6' h7']; wram_simp [h3', h4', h6', h7']
        wram_simp [h1', h2', h3', h4', h5', h6', h7', hreg']
    · obtain ⟨hs2, p, hp, hp_eq, hrv_p, hri_eq⟩ := hri_val.2 hj1
      have hf_p : Fits w p := hfitN.of_le (by omega)
      have hf_op : Fits w (outBase + p) := hfitO.of_le (by omega)
      have hout_p : y1.mem (outBase + p) = sStar - 2 := by
        rw [hy1_mem', hout p hp, hrv_p]
      have hf_rv : Fits w (sStar - 2 + 1) := hfitN.of_le (by omega)
      have hJ_sub : x.mem (stackBase + sStar) - 2 = p := by omega
      wram_exec [hy1_1, hy1_2, hy1_lb, hy1_sb, hy1_ob, hy1_I, hy1_A, hy1_sp, hy1_J', hj1,
        hJ_sub, hout_p]
      refine ⟨?_, by wram_simp, by wram_simp, ?_,
        fun reg h1' h2' h3' h4' h5' h6' h7' ↦ ?_⟩
      · exact (hpost (sStar - 2 + 1) _ (by omega) (by omega) hst_lt_sStar (by
          funext addr; simp [Data.write, Data.set, Function.update, hy1_mem'])).1
      · exact (hpost (sStar - 2 + 1) _ (by omega) (by omega) hst_lt_sStar (by
          funext addr; simp [Data.write, Data.set, Function.update, hy1_mem'])).2
      · have hreg' : y1.regs reg = x.regs reg := by
          rw [hy1_reg reg h2' h5' h6' h7']; wram_simp [h3', h4', h6', h7']
        wram_simp [h1', h2', h3', h4', h5', h6', h7', hreg']
  obtain ⟨y, hy, hinv', hyI, hySp, hpres, hyreg⟩ := hmain
  have hsub : sp + 2 - (sStar + 2) = sp - sStar := by omega
  exact ⟨y, sStar + 2, by rwa [hsub], hinv', hyI, hySp, by omega, hpres, hyreg⟩

private theorem exec_coreCode {w : ℕ} {k : ℕ+} {u : List (Fin k.1)}
    {wordBase loccBase stackBase outBase : ℕ} (x : Data 16)
    (h0 : x.regs rZero = 0) (h1 : x.regs rOne = 1) (h2 : x.regs rTwo = 2)
    (hk : x.regs rK = k.1) (hn : x.regs rN = u.length)
    (hwb : x.regs rWord = wordBase) (hlb : x.regs rLocc = loccBase)
    (hsb : x.regs rStack = stackBase) (hob : x.regs rOut = outBase)
    (hword : ∀ m : ℕ, (hm : m < u.length) → x.mem (wordBase + m) = (u[m]'hm).1)
    (hdWL : Disj wordBase u.length loccBase k.1)
    (hdWS : Disj wordBase u.length stackBase (u.length + 2))
    (hdWO : Disj wordBase u.length outBase u.length)
    (hdLS : Disj loccBase k.1 stackBase (u.length + 2))
    (hdLO : Disj loccBase k.1 outBase u.length)
    (hdSO : Disj stackBase (u.length + 2) outBase u.length)
    (hfitW : Fits w (wordBase + u.length))
    (hfitL : Fits w (loccBase + k.1))
    (hfitS : Fits w (stackBase + (u.length + 2)))
    (hfitO : Fits w (outBase + u.length))
    (hfitN : Fits w (u.length + 2)) :
    ∃ y, ExecWithin w coreCode x y (5 * k.1 + 44 * u.length + 24) ∧
      (∀ m : ℕ, (hm : m < u.length) → y.mem (outBase + m) = (rVector u)[m]'(by simp; omega)) ∧
      (∀ addr : ℕ, ¬InMutable loccBase stackBase outBase k.1 u.length addr →
        y.mem addr = x.mem addr) ∧
      (∀ reg : Fin 16, reg ≠ rI → reg ≠ rSp → reg ≠ rA → reg ≠ rLa → reg ≠ rJ →
        reg ≠ rTop → reg ≠ rAns → y.regs reg = x.regs reg) := by
  refine WP.exists_execWithin (by
    unfold coreCode
    wram_call (exec_initLoccCode (loccBase := loccBase) (k := k.1)
      (h1 := h1) (hk := hk) (hlocc := hlb) (hfit := hfitL))
      with y1 ⟨hy1_locc, hy1_out, hy1_reg⟩
    have hy1_0 : y1.regs rZero = 0 := (hy1_reg rZero (by decide) (by decide)).trans h0
    have hy1_1 : y1.regs rOne = 1 := (hy1_reg rOne (by decide) (by decide)).trans h1
    have hy1_2 : y1.regs rTwo = 2 := (hy1_reg rTwo (by decide) (by decide)).trans h2
    have hy1_k : y1.regs rK = k.1 := (hy1_reg rK (by decide) (by decide)).trans hk
    have hy1_n : y1.regs rN = u.length := (hy1_reg rN (by decide) (by decide)).trans hn
    have hy1_wb : y1.regs rWord = wordBase := (hy1_reg rWord (by decide) (by decide)).trans hwb
    have hy1_lb : y1.regs rLocc = loccBase := (hy1_reg rLocc (by decide) (by decide)).trans hlb
    have hy1_sb : y1.regs rStack = stackBase := (hy1_reg rStack (by decide) (by decide)).trans hsb
    have hy1_ob : y1.regs rOut = outBase := (hy1_reg rOut (by decide) (by decide)).trans hob
    have hf_s0 : Fits w stackBase := hfitS.of_le (by omega)
    have hf_s1 : Fits w (stackBase + 1) := hfitS.of_le (by omega)
    have hf_2 : Fits w 2 := hfitN.of_le (by omega)
    wram_exec [hy1_0, hy1_1, hy1_sb]
    let I (s : Data 16) : Prop :=
      CoreInv k u wordBase loccBase stackBase outBase (s.regs rI) (s.regs rSp) s.mem ∧
      (∀ addr : ℕ, ¬InMutable loccBase stackBase outBase k.1 u.length addr →
        s.mem addr = x.mem addr) ∧
      (∀ reg : Fin 16, reg ≠ rI → reg ≠ rSp → reg ≠ rA → reg ≠ rLa → reg ≠ rJ →
        reg ≠ rTop → reg ≠ rAns → s.regs reg = x.regs reg)
    let Φ (s : Data 16) : ℕ := 44 * (u.length - s.regs rI) + 7 * s.regs rSp
    refine WP.of_spec (ExecWithin.loop_potential (w := w) (cond := .lt rI rN) (body := outerBody)
      I Φ ?_ ?_) ?_
    · intro s ⟨hinv, hpres, hreg⟩ hcond
      have hsn : s.regs rN = u.length :=
        (hreg rN (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide)).trans hn
      have hi_lt : s.regs rI < u.length := by simpa [Cond.Holds, hsn] using hcond
      obtain ⟨z, sp', hz, hinv', hzI, hzSp, hsp_le, hzpres, hzreg⟩ :=
        exec_outerBody (w := w) (k := k) (u := u) (wordBase := wordBase) (loccBase := loccBase)
          (stackBase := stackBase) (outBase := outBase) (i := s.regs rI) (sp := s.regs rSp) s hi_lt
          ((hreg rOne (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide)).trans h1)
          ((hreg rTwo (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide)).trans h2)
          ((hreg rWord (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide)).trans hwb)
          ((hreg rLocc (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide)).trans hlb)
          ((hreg rStack (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide)).trans hsb)
          ((hreg rOut (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide)).trans hob)
          rfl rfl hinv hdWL hdWS hdWO hdLS hdLO hdSO hfitW hfitL hfitS hfitO hfitN
      refine ⟨z, 7 * (s.regs rSp + 2 - sp') + 28, hz, ⟨?_, ?_, ?_⟩, ?_⟩
      · rwa [hzI, hzSp]
      · intro addr hna; rw [hzpres addr hna, hpres addr hna]
      · intro reg h1' h2' h3' h4' h5' h6' h7'
        exact (hzreg reg h1' h2' h3' h4' h5' h6' h7').trans (hreg reg h1' h2' h3' h4' h5' h6' h7')
      · dsimp only [Φ]
        rw [hzI, hzSp]
        omega
    · refine ⟨?_, ?_, ?_⟩
      · refine ⟨by wram_simp; exact Nat.zero_le _, by wram_simp, by wram_simp, ?_, ?_,
          fun m hm ↦ by wram_simp at hm, ?_, ?_, ?_,
          Or.inl ⟨by wram_simp, by wram_simp⟩, fun s hs2 hslt ↦ by wram_simp at hslt; omega⟩
        · intro m hm
          have hne1 : wordBase + m ≠ stackBase + 1 :=
            hdWS.ne ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
          have hne0 : wordBase + m ≠ stackBase :=
            hdWS.ne ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
          have hneL : ¬(loccBase ≤ wordBase + m ∧ wordBase + m < loccBase + k.1) := by
            rcases hdWL with h | h <;> omega
          wram_simp [hne1, hne0]
          rw [hy1_out _ hneL]
          exact hword m hm
        · intro a
          left
          refine ⟨?_, fun m hm ↦ by wram_simp at hm⟩
          have hne1 : loccBase + a.1 ≠ stackBase + 1 :=
            hdLS.ne ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
          have hne0 : loccBase + a.1 ≠ stackBase :=
            hdLS.ne ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
          wram_simp [hne1, hne0]
          exact hy1_locc a.1 a.2
        · wram_simp
        · wram_simp
        · intro s hs
          wram_simp at hs
          have hs0 : s = 0 := by omega
          subst hs0
          wram_simp
      · intro addr hna
        have hne1 : addr ≠ stackBase + 1 := fun h ↦ hna (Or.inr (Or.inl ⟨by omega, by omega⟩))
        have hne0 : addr ≠ stackBase := fun h ↦ hna (Or.inr (Or.inl ⟨by omega, by omega⟩))
        have hneL : ¬(loccBase ≤ addr ∧ addr < loccBase + k.1) := fun h ↦ hna (Or.inl h)
        wram_simp [hne1, hne0]
        exact hy1_out addr hneL
      · intro reg h1' h2' h3' h4' h5' h6' h7'
        wram_simp [h1', h2', h7']
        exact hy1_reg reg h1' h7'
    · rintro y2 ⟨⟨hinv2, hpres2, hreg2⟩, hnot⟩
      have hy2_n : y2.regs rN = u.length :=
        (hreg2 rN (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide)).trans hn
      have hy2_I : y2.regs rI = u.length := by
        have hle := hinv2.hi
        have hge : ¬(y2.regs rI < u.length) := by simpa [Cond.Holds, hy2_n] using hnot
        omega
      refine ⟨?_, ?_, hpres2, hreg2⟩
      · dsimp only [Φ]; wram_simp; omega
      · intro m hm
        exact hinv2.hout m (by omega))

/-- Correctness and `O(|A| + |u|)` instruction bound for `listCode` (Figure 1). -/
theorem listCode_exec {w : ℕ} (inst : FinWord)
    (hfit : Fits w (5 + 3 * inst.2.length + inst.1.1)) :
    ∃ y, ExecWithin w listCode (.init (encodeFinWord w inst)) y
        (5 * inst.1.1 + 44 * inst.2.length + 39) ∧
      outputList y.mem (y.regs rAns) = rVector inst.2 ∧
      Fits w (y.regs rAns + (rVector inst.2).length) := by
  rcases inst with ⟨k, u⟩
  dsimp only at hfit ⊢
  let n := u.length
  let loccBase := 2 + n
  let stackBase := loccBase + k.1
  let hdr := stackBase + n + 2
  let outBase := hdr + 1
  have hinit0 : (Data.init (encodeFinWord w ⟨k, u⟩) : Data 16).mem 0 = n + 1 := by
    simp [encodeFinWord_eq, Data.init_mem_zero, n]
  have hinit1 : (Data.init (encodeFinWord w ⟨k, u⟩) : Data 16).mem 1 = k.1 := by
    simp [encodeFinWord_eq, Data.init_mem_succ]
  have hinit_word : ∀ m : ℕ, (hm : m < n) →
      (Data.init (encodeFinWord w ⟨k, u⟩) : Data 16).mem (2 + m) = (u[m]'hm).1 := by
    intro m hm
    have hidx : 2 + m = (m + 1) + 1 := by omega
    rw [hidx, Data.init_mem_succ]
    simp [encodeFinWord_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm]
  have hf_0 : Fits w 0 := hfit.of_le (by omega)
  have hf_1 : Fits w 1 := hfit.of_le (by omega)
  have hf_2 : Fits w 2 := hfit.of_le (by omega)
  have hf_n : Fits w n := hfit.of_le (by omega)
  have hf_locc : Fits w loccBase := hfit.of_le (by omega)
  have hf_st : Fits w stackBase := hfit.of_le (by omega)
  have hf_stn : Fits w (stackBase + n) := hfit.of_le (by omega)
  have hf_hdr : Fits w hdr := hfit.of_le (by omega)
  have hf_out : Fits w outBase := hfit.of_le (by omega)
  have hf_W : Fits w (2 + n) := hfit.of_le (by omega)
  have hf_L : Fits w (loccBase + k.1) := hfit.of_le (by omega)
  have hf_S : Fits w (stackBase + (n + 2)) := hfit.of_le (by omega)
  have hf_O : Fits w (outBase + n) := hfit.of_le (by omega)
  have hf_N : Fits w (n + 2) := hfit.of_le (by omega)
  unfold listCode
  wram_exec [hinit0, hinit1]
  wram_call (exec_coreCode (w := w) (k := k) (u := u)
    (wordBase := 2) (loccBase := loccBase) (stackBase := stackBase) (outBase := outBase)
    (h0 := by wram_simp) (h1 := by wram_simp) (h2 := by wram_simp)
    (hk := by wram_simp) (hn := by wram_simp; rfl) (hwb := by wram_simp)
    (hlb := by wram_simp; rfl) (hsb := by wram_simp; rfl) (hob := by wram_simp; rfl)
    (hword := fun m hm ↦ by
      have hne : 2 + m ≠ hdr := by omega
      wram_simp [hne, hinit_word m hm])
    (hdWL := Or.inl (by omega)) (hdWS := Or.inl (by omega)) (hdWO := Or.inl (by omega))
    (hdLS := Or.inl (by omega)) (hdLO := Or.inl (by omega)) (hdSO := Or.inl (by omega))
    (hfitW := hf_W) (hfitL := hf_L) (hfitS := hf_S) (hfitO := hf_O) (hfitN := hf_N))
    with y1 ⟨hy1_out, hy1_pres, hy1_reg⟩
  have hy1_1 : y1.regs rOne = 1 :=
    (hy1_reg rOne (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)).trans (by wram_simp)
  have hy1_ob : y1.regs rOut = outBase :=
    (hy1_reg rOut (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)).trans (by wram_simp; rfl)
  have hhdr_pres : y1.mem hdr = n := by
    rw [hy1_pres hdr (by unfold InMutable; omega)]
    wram_simp
  wram_exec [hy1_1, hy1_ob]
  refine ⟨?_, ?_⟩
  · wram_simp
    rw [outputList_eq_iff]
    refine ⟨?_, fun ⟨m, hm⟩ ↦ ?_⟩
    · have hsub : outBase - 1 = hdr := by dsimp only [outBase]; omega
      rw [hsub, hhdr_pres, length_rVector]
    · have hm' : m < n := by simpa [n] using hm
      have haddr : outBase - 1 + 1 + m = outBase + m := by omega
      dsimp only [Block.read]
      rw [haddr]
      exact hy1_out m hm'
  · wram_simp
    exact hfit.of_le (by simp [outBase, hdr, stackBase, loccBase, n]; omega)

/-- Execution lemma for `reverseBody` copying `u` backwards into `[revBase, revBase + n)`. -/
private theorem exec_reverseLoop {w revBase : ℕ} {k : ℕ+} {u : List (Fin k.1)} (x : Data 16)
    (h1 : x.regs rOne = 1) (h2 : x.regs rTwo = 2)
    (hn : x.regs rN = u.length) (hwb : x.regs rWord = revBase) (hI : x.regs rI = 0)
    (hword : ∀ m : ℕ, (hm : m < u.length) → x.mem (2 + m) = (u[m]'hm).1)
    (hd : Disj 2 u.length revBase u.length)
    (hfitW : Fits w (2 + u.length)) (hfitR : Fits w (revBase + u.length)) :
    ∃ y, ExecWithin w (.loop (.lt rI rN) reverseBody) x y (9 * u.length + 2) ∧
      (∀ m : ℕ, (hm : m < u.length) →
        y.mem (revBase + m) = (u.reverse[m]'(by simpa using hm)).1) ∧
      (∀ addr : ℕ, ¬(revBase ≤ addr ∧ addr < revBase + u.length) → y.mem addr = x.mem addr) ∧
      (∀ reg : Fin 16, reg ≠ rI → reg ≠ rA → reg ≠ rTop → reg ≠ rAns →
        y.regs reg = x.regs reg) := by
  let P (i : ℕ) (s : Data 16) : Prop :=
    i ≤ u.length ∧
    (∀ reg : Fin 16, reg ≠ rI → reg ≠ rA → reg ≠ rTop → reg ≠ rAns → s.regs reg = x.regs reg) ∧
    (∀ m : ℕ, (hm : m < i) → (hm' : m < u.length) →
      s.mem (revBase + m) = (u.reverse[m]'(by simpa using hm')).1) ∧
    (∀ addr : ℕ, ¬(revBase ≤ addr ∧ addr < revBase + i) → s.mem addr = x.mem addr)
  refine WP.exists_execWithin (by
    refine WP.of_spec (ExecWithin.loop_count (index := rI) (limit := rN) (N := u.length) (T := 7)
      P (fun s hs ↦ (hs.2.1 rN (by decide) (by decide) (by decide) (by decide)).trans hn)
      ?_ (by rw [hI]; exact Nat.zero_le _) ?_) ?_
    · intro s ⟨_, hreg, hwr, hout⟩ hlt
      have hs1 : s.regs rOne = 1 :=
        (hreg rOne (by decide) (by decide) (by decide) (by decide)).trans h1
      have hs2 : s.regs rTwo = 2 :=
        (hreg rTwo (by decide) (by decide) (by decide) (by decide)).trans h2
      have hsn : s.regs rN = u.length :=
        (hreg rN (by decide) (by decide) (by decide) (by decide)).trans hn
      have hsw : s.regs rWord = revBase :=
        (hreg rWord (by decide) (by decide) (by decide) (by decide)).trans hwb
      have hf1 : Fits w (u.length - s.regs rI) := hfitW.of_le (by omega)
      have hf2 : Fits w (u.length - s.regs rI - 1) := hfitW.of_le (by omega)
      have hf3 : Fits w (2 + (u.length - s.regs rI - 1)) := hfitW.of_le (by omega)
      have hf4 : Fits w (revBase + s.regs rI) := hfitR.of_le (by omega)
      have hf5 : Fits w (s.regs rI + 1) := hfitW.of_le (by omega)
      have hsrc : s.mem (2 + (u.length - s.regs rI - 1)) =
          (u.reverse[s.regs rI]'(by simpa using hlt)).1 := by
        have hne : ¬(revBase ≤ 2 + (u.length - s.regs rI - 1) ∧
            2 + (u.length - s.regs rI - 1) < revBase + s.regs rI) := by
          rcases hd with h | h <;> omega
        rw [hout _ hne, hword (u.length - s.regs rI - 1) (by omega), List.getElem_reverse]
        congr 2; omega
      unfold reverseBody
      wram_exec [hs1, hs2, hsn, hsw, hsrc]
      refine ⟨⟨by omega, fun reg hr1 hr2 hr3 hr4 ↦ by
        wram_simp [hr1, hr2, hr3, hr4, hreg reg hr1 hr2 hr3 hr4], ?_, ?_⟩, by wram_simp⟩
      · intro m hm hm'
        by_cases hmi : m = s.regs rI
        · subst hmi; wram_simp
        · wram_simp; exact hwr m (by omega) hm'
      · intro addr hna
        wram_simp
        exact hout addr (by omega)
    · refine ⟨by rw [hI]; exact Nat.zero_le _, fun _ _ _ _ _ ↦ rfl,
        fun m hm _ ↦ by rw [hI] at hm; omega, fun _ _ ↦ rfl⟩
    · rintro y ⟨⟨_, hreg, hwr, hout⟩, _⟩
      exact ⟨by omega, fun m hm ↦ hwr m hm hm, hout, hreg⟩)

/-- Execution lemma for `scanRhoBody` computing `prefixMaxRho u u.length = minimalityIndex u`. -/
private theorem exec_scanRhoLoop {w rOutBase lRevBase : ℕ} {k : ℕ+} {u : List (Fin k.1)}
    (x : Data 16)
    (h1 : x.regs rOne = 1) (hn : x.regs rN = u.length)
    (hrb : x.regs rWord = rOutBase) (hlb : x.regs rOut = lRevBase)
    (hI : x.regs rI = 0) (hSp : x.regs rSp = 0)
    (hrVec : ∀ m : ℕ, (hm : m < u.length) →
      x.mem (rOutBase + m) = (rVector u)[m]'(by simpa using hm))
    (hlVec : ∀ m : ℕ, (hm : m < u.length) →
      x.mem (lRevBase + m) = (rVector u.reverse)[m]'(by simp; omega))
    (hfitR : Fits w (rOutBase + u.length)) (hfitL : Fits w (lRevBase + u.length))
    (hfit2N : Fits w (2 * u.length + 1)) :
    ∃ y, ExecWithin w (.loop (.lt rI rN) scanRhoBody) x y (15 * u.length + 2) ∧
      y.regs rSp = minimalityIndex u := by
  let P (i : ℕ) (s : Data 16) : Prop :=
    s.regs rSp = prefixMaxRho u i ∧
    s.mem = x.mem ∧
    (∀ reg : Fin 16, reg ≠ rI → reg ≠ rSp → reg ≠ rA → reg ≠ rJ → reg ≠ rTop → reg ≠ rAns →
      s.regs reg = x.regs reg)
  refine WP.exists_execWithin (by
    refine WP.of_spec (ExecWithin.loop_count (index := rI) (limit := rN) (N := u.length) (T := 13)
      P (fun s hs ↦ (hs.2.2 rN (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide)).trans hn) ?_ (by rw [hI]; exact Nat.zero_le _) ?_) ?_
    · intro s ⟨hsp, hmem, hreg⟩ hlt
      have hs1 : s.regs rOne = 1 :=
        (hreg rOne (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide)).trans h1
      have hsn : s.regs rN = u.length :=
        (hreg rN (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide)).trans hn
      have hsr : s.regs rWord = rOutBase :=
        (hreg rWord (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide)).trans hrb
      have hsl : s.regs rOut = lRevBase :=
        (hreg rOut (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide)).trans hlb
      have hr_le : (rVector u)[s.regs rI]'(by simpa using hlt) ≤ u.length := by
        rw [getElem_rVector]
        exact (rightDistLetter_le_length _ _).trans (by simp)
      have hl_le : (rVector u.reverse)[u.length - 1 - s.regs rI]'(by simp; omega) ≤ u.length := by
        rw [getElem_rVector]
        exact (rightDistLetter_le_length _ _).trans (by simp)
      have hf1 : Fits w (rOutBase + s.regs rI) := hfitR.of_le (by omega)
      have hf2 : Fits w (u.length - s.regs rI) := hfit2N.of_le (by omega)
      have hf3 : Fits w (u.length - s.regs rI - 1) := hfit2N.of_le (by omega)
      have hf4 : Fits w (lRevBase + (u.length - s.regs rI - 1)) := hfitL.of_le (by omega)
      have hr_m : s.mem (rOutBase + s.regs rI) = (rVector u)[s.regs rI]'(by simpa using hlt) := by
        rw [hmem]; exact hrVec (s.regs rI) hlt
      have hl_m : s.mem (lRevBase + (u.length - s.regs rI - 1)) =
          (rVector u.reverse)[u.length - 1 - s.regs rI]'(by simp; omega) := by
        rw [hmem]
        have hidx : u.length - s.regs rI - 1 = u.length - 1 - s.regs rI := by omega
        simpa [hidx] using hlVec (u.length - 1 - s.regs rI) (by omega)
      have hf5 : Fits w ((rVector u)[s.regs rI]'(by simpa using hlt) +
          (rVector u.reverse)[u.length - 1 - s.regs rI]'(by simp; omega)) := hfit2N.of_le (by omega)
      have hf6 : Fits w ((rVector u)[s.regs rI]'(by simpa using hlt) +
          (rVector u.reverse)[u.length - 1 - s.regs rI]'(by simp; omega) + 1) :=
        hfit2N.of_le (by omega)
      have hf7 : Fits w (s.regs rI + 1) := hfit2N.of_le (by omega)
      unfold scanRhoBody
      wram_exec [hs1, hsn, hsr, hsl, hr_m, hl_m, hsp]
      · refine ⟨⟨?_, hmem, fun reg h1' h2' h3' h4' h5' h6' ↦ by
          wram_simp [h1', h2', h3', h4', h5', h6', hreg reg h1' h2' h3' h4' h5' h6']⟩,
          by wram_simp⟩
        wram_simp
        rw [prefixMaxRho_succ_of_lt u hlt]
        omega
      · refine ⟨⟨?_, hmem, fun reg h1' h2' h3' h4' h5' h6' ↦ by
          wram_simp [h1', h2', h3', h4', h5', h6', hreg reg h1' h2' h3' h4' h5' h6']⟩,
          by wram_simp⟩
        wram_simp
        rw [prefixMaxRho_succ_of_lt u hlt]
        omega
    · exact ⟨by rw [hI, hSp, prefixMaxRho_zero], rfl, fun _ _ _ _ _ _ _ ↦ rfl⟩
    · rintro y ⟨⟨hsp, _, _⟩, _⟩
      exact ⟨by omega, by rw [hsp, prefixMaxRho_length]⟩)

/-- Correctness and `O(|A| + |u|)` instruction bound for `rhoCode` (Corollary `coro-algo-rho`). -/
theorem rhoCode_exec {w : ℕ} (inst : FinWord)
    (hfit : Fits w (4 + 5 * inst.2.length + inst.1.1)) :
    ∃ y, ExecWithin w rhoCode (.init (encodeFinWord w inst)) y
        (10 * inst.1.1 + 112 * inst.2.length + 71) ∧
      y.regs rAns = minimalityIndex inst.2 := by
  rcases inst with ⟨k, u⟩
  dsimp only at hfit ⊢
  let n := u.length
  let loccBase := 2 + n
  let stackBase := loccBase + k.1
  let rOutBase := stackBase + n + 2
  let revBase := rOutBase + n
  let lRevBase := revBase + n
  have hinit0 : (Data.init (encodeFinWord w ⟨k, u⟩) : Data 16).mem 0 = n + 1 := by
    simp [encodeFinWord_eq, Data.init_mem_zero, n]
  have hinit1 : (Data.init (encodeFinWord w ⟨k, u⟩) : Data 16).mem 1 = k.1 := by
    simp [encodeFinWord_eq, Data.init_mem_succ]
  have hinit_word : ∀ m : ℕ, (hm : m < n) →
      (Data.init (encodeFinWord w ⟨k, u⟩) : Data 16).mem (2 + m) = (u[m]'hm).1 := by
    intro m hm
    have hidx : 2 + m = (m + 1) + 1 := by omega
    rw [hidx, Data.init_mem_succ]
    simp [encodeFinWord_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm]
  have hf_0 : Fits w 0 := hfit.of_le (by omega)
  have hf_1 : Fits w 1 := hfit.of_le (by omega)
  have hf_2 : Fits w 2 := hfit.of_le (by omega)
  have hf_n : Fits w n := hfit.of_le (by omega)
  have hf_W : Fits w (2 + n) := hfit.of_le (by omega)
  have hf_L : Fits w (loccBase + k.1) := hfit.of_le (by omega)
  have hf_S : Fits w (stackBase + (n + 2)) := hfit.of_le (by omega)
  have hf_stn : Fits w (stackBase + n) := hfit.of_le (by omega)
  have hf_rOut : Fits w (rOutBase + n) := hfit.of_le (by omega)
  have hf_rev : Fits w (revBase + n) := hfit.of_le (by omega)
  have hf_lRev : Fits w (lRevBase + n) := hfit.of_le (by omega)
  have hf_N : Fits w (n + 2) := hfit.of_le (by omega)
  have hf_2N : Fits w (2 * n + 1) := hfit.of_le (by omega)
  unfold rhoCode
  wram_exec [hinit0, hinit1]
  -- Phase 1: compute `rVector u` into `[rOutBase, rOutBase + n)`.
  wram_call (exec_coreCode (w := w) (k := k) (u := u)
    (wordBase := 2) (loccBase := loccBase) (stackBase := stackBase) (outBase := rOutBase)
    (h0 := by wram_simp) (h1 := by wram_simp) (h2 := by wram_simp)
    (hk := by wram_simp) (hn := by wram_simp; rfl) (hwb := by wram_simp)
    (hlb := by wram_simp; rfl) (hsb := by wram_simp; rfl) (hob := by wram_simp; rfl)
    (hword := hinit_word)
    (hdWL := Or.inl (by omega)) (hdWS := Or.inl (by omega)) (hdWO := Or.inl (by omega))
    (hdLS := Or.inl (by omega)) (hdLO := Or.inl (by omega)) (hdSO := Or.inl (by omega))
    (hfitW := hf_W) (hfitL := hf_L) (hfitS := hf_S) (hfitO := hf_rOut) (hfitN := hf_N))
    with y1 ⟨hy1_rVec, hy1_pres, hy1_reg⟩
  have hy1_0 : y1.regs rZero = 0 :=
    (hy1_reg rZero (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)).trans (by wram_simp)
  have hy1_1 : y1.regs rOne = 1 :=
    (hy1_reg rOne (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)).trans (by wram_simp)
  have hy1_2 : y1.regs rTwo = 2 :=
    (hy1_reg rTwo (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)).trans (by wram_simp)
  have hy1_k : y1.regs rK = k.1 :=
    (hy1_reg rK (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)).trans (by wram_simp)
  have hy1_n : y1.regs rN = n :=
    (hy1_reg rN (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)).trans (by wram_simp)
  have hy1_lb : y1.regs rLocc = loccBase :=
    (hy1_reg rLocc (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)).trans (by wram_simp; rfl)
  have hy1_sb : y1.regs rStack = stackBase :=
    (hy1_reg rStack (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)).trans (by wram_simp; rfl)
  have hy1_ob : y1.regs rOut = rOutBase :=
    (hy1_reg rOut (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)).trans (by wram_simp; rfl)
  wram_exec [hy1_ob, hy1_n]
  -- Phase 2: copy `u.reverse` into `[revBase, revBase + n)`.
  have hrev_spec := exec_reverseLoop (w := w) (revBase := revBase) (k := k) (u := u)
    ((y1.set rWord (rOutBase + n)).set rI 0)
    (by wram_simp [hy1_1]) (by wram_simp [hy1_2]) (by wram_simp [hy1_n]; rfl)
    (by wram_simp; rfl) (by wram_simp)
    (fun m hm ↦ by
      wram_simp
      rw [hy1_pres (2 + m) (by unfold InMutable; omega)]
      exact hinit_word m hm)
    (Or.inl (by omega)) hf_W hf_rev
  wram_call hrev_spec with y2 ⟨hy2_rev, hy2_pres, hy2_reg⟩
  have hy2_0 : y2.regs rZero = 0 :=
    (hy2_reg rZero (by decide) (by decide) (by decide) (by decide)).trans (by wram_simp [hy1_0])
  have hy2_1 : y2.regs rOne = 1 :=
    (hy2_reg rOne (by decide) (by decide) (by decide) (by decide)).trans (by wram_simp [hy1_1])
  have hy2_2 : y2.regs rTwo = 2 :=
    (hy2_reg rTwo (by decide) (by decide) (by decide) (by decide)).trans (by wram_simp [hy1_2])
  have hy2_k : y2.regs rK = k.1 :=
    (hy2_reg rK (by decide) (by decide) (by decide) (by decide)).trans (by wram_simp [hy1_k])
  have hy2_n : y2.regs rN = n :=
    (hy2_reg rN (by decide) (by decide) (by decide) (by decide)).trans (by wram_simp [hy1_n])
  have hy2_wb : y2.regs rWord = revBase :=
    (hy2_reg rWord (by decide) (by decide) (by decide) (by decide)).trans (by wram_simp; rfl)
  have hy2_lb : y2.regs rLocc = loccBase :=
    (hy2_reg rLocc (by decide) (by decide) (by decide) (by decide)).trans (by wram_simp [hy1_lb])
  have hy2_sb : y2.regs rStack = stackBase :=
    (hy2_reg rStack (by decide) (by decide) (by decide) (by decide)).trans (by wram_simp [hy1_sb])
  wram_exec [hy2_wb, hy2_n]
  -- Phase 3: compute `rVector u.reverse` into `[lRevBase, lRevBase + n)`.
  have hrev_len : u.reverse.length = n := List.length_reverse
  have hfitW_rev : Fits w (revBase + u.reverse.length) := by rw [hrev_len]; exact hf_rev
  have hfitS_rev : Fits w (stackBase + (u.reverse.length + 2)) := by rw [hrev_len]; exact hf_S
  have hfitO_rev : Fits w (lRevBase + u.reverse.length) := by rw [hrev_len]; exact hf_lRev
  have hfitN_rev : Fits w (u.reverse.length + 2) := by rw [hrev_len]; exact hf_N
  have hcore2_spec := exec_coreCode (w := w) (k := k) (u := u.reverse)
    (wordBase := revBase) (loccBase := loccBase) (stackBase := stackBase) (outBase := lRevBase)
    (y2.set rOut (revBase + n))
    (by wram_simp [hy2_0]) (by wram_simp [hy2_1]) (by wram_simp [hy2_2])
    (by wram_simp [hy2_k]) (by wram_simp [hy2_n, hrev_len])
    (by wram_simp [hy2_wb]) (by wram_simp [hy2_lb])
    (by wram_simp [hy2_sb]) (by wram_simp; rfl)
    (fun m hm ↦ by wram_simp; exact hy2_rev m (by simpa [n] using hm))
    (Or.inr (by omega)) (Or.inr (by omega))
    (Or.inl (by rw [hrev_len])) (Or.inl (by omega))
    (Or.inl (by omega)) (Or.inl (by rw [hrev_len]; omega))
    hfitW_rev hf_L hfitS_rev hfitO_rev hfitN_rev
  wram_call hcore2_spec with y3 ⟨hy3_lVec, hy3_pres, hy3_reg⟩
  have hy3_1 : y3.regs rOne = 1 :=
    (hy3_reg rOne (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)).trans (by wram_simp [hy2_1])
  have hy3_2 : y3.regs rTwo = 2 :=
    (hy3_reg rTwo (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)).trans (by wram_simp [hy2_2])
  have hy3_n : y3.regs rN = n :=
    (hy3_reg rN (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)).trans (by wram_simp [hy2_n])
  have hy3_sb : y3.regs rStack = stackBase :=
    (hy3_reg rStack (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)).trans (by wram_simp [hy2_sb])
  have hy3_ob : y3.regs rOut = lRevBase :=
    (hy3_reg rOut (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)).trans (by wram_simp; rfl)
  wram_exec [hy3_sb, hy3_n, hy3_2]
  -- Phase 4: scan `max_{i < n} (r[i] + r_rev[n - 1 - i] + 1)`.
  have hscan_spec := exec_scanRhoLoop (w := w) (rOutBase := rOutBase) (lRevBase := lRevBase)
    (k := k) (u := u)
    ((((y3.set rWord (stackBase + n)).set rWord (stackBase + n + 2)).set rSp 0).set rI 0)
    (by wram_simp [hy3_1]) (by wram_simp [hy3_n]; rfl)
    (by wram_simp; rfl) (by wram_simp [hy3_ob])
    (by wram_simp) (by wram_simp)
    (fun m hm ↦ by
      wram_simp
      rw [hy3_pres (rOutBase + m) (by unfold InMutable; rw [hrev_len]; omega)]
      wram_simp
      rw [hy2_pres (rOutBase + m) (by omega)]
      wram_simp
      exact hy1_rVec m hm)
    (fun m hm ↦ by wram_simp; exact hy3_lVec m (by simpa [n] using hm))
    hf_rOut hf_lRev hf_2N
  wram_call hscan_spec with y4 hy4_rho
  wram_exec [hy4_rho]
  exact rfl

end RVector

/-- Figure 1 (`fig-algo-rvector`): `rVector u` is computed in linear time `O(|A| + |u|)` on the
standard word RAM at every fitting word width `w ≥ 2 · (⌊log₂(|A| + |u| + 1)⌋ + 1)`. -/
theorem rVector_computesListInTime :
    RVector.listProgram.ComputesListInTime encodeFinWord
      (fun inst _ ↦ 5 * inst.1.1 + 44 * inst.2.length + 40)
      (fun inst w ↦ logWidth 2 (finWordSize inst) ≤ w) finWordRVector := by
  refine RVector.listCode.computesListInTime_program RVector.rAns fun inst w hw _ ↦ ?_
  have hfit : Fits w (5 + 3 * inst.2.length + inst.1.1) := by
    have hlt : 5 + 3 * inst.2.length + inst.1.1 < (finWordSize inst + 1) ^ 2 := by
      rw [finWordSize_eq, sq]
      have hk : 1 ≤ inst.1.1 := inst.1.2
      nlinarith
    exact (fits_of_lt_pow hlt).mono hw
  exact RVector.listCode_exec inst hfit

/-- Corollary `coro-algo-rho`: `ρ(u)` is uniformly computable on the standard word RAM in linear
time `O(|A| + |u|)` under the transdichotomous word-size assumption
`w ≥ 2 · (⌊log₂(|A| + |u| + 1)⌋ + 1)`. -/
theorem minimalityIndex_uniformComputableInTimeLogWord :
    UniformComputableInTimeLogWord .standard finWordMinimalityIndex encodeFinWord finWordSize
      (fun inst _ ↦ 10 * inst.1.1 + 112 * inst.2.length + 72) := by
  refine ⟨2, by omega, ?_⟩
  have hadm : InputAdmissible encodeFinWord (fun inst w ↦ logWidth 2 (finWordSize inst) ≤ w) := by
    have hfn : encodeFinWord = fun _ inst ↦ encodeFinWord 0 inst := by
      funext w inst; rw [encodeFinWord_eq, encodeFinWord_eq]
    rw [hfn]
    exact inputAdmissible_of_widthIndependent (fun inst ↦ encodeFinWord 0 inst)
      (fun inst ↦ logWidth 2 (finWordSize inst))
  refine UniformComputableInTime.of_code RVector.rhoCode RVector.rAns hadm ?_
  intro inst w hw _
  have hfit : Fits w (4 + 5 * inst.2.length + inst.1.1) := by
    have hlt : 4 + 5 * inst.2.length + inst.1.1 < (finWordSize inst + 1) ^ 2 := by
      rw [finWordSize_eq, sq]
      have hk : 1 ≤ inst.1.1 := inst.1.2
      nlinarith
    exact (fits_of_lt_pow hlt).mono hw
  exact RVector.rhoCode_exec inst hfit

end Papers.arxiv_2412_16560
