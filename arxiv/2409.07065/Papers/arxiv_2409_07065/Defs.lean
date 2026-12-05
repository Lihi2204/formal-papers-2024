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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Int.Basic
public import Mathlib.Logic.Equiv.Defs

import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for One-Dimensional Cellular Automata, Self-Composition, and De Bruijn Graphs

This module formalizes the foundational objects from Section 2 (Preliminaries) and Section 3
(Automata Self-Composition) of Joseph Natal and Oleksiy Al-saadi, *Fast Simulation of Cellular
Automata by Self-Composition* (`arXiv:2409.07065`):

- Two-color one-dimensional cellular automata (`CellularAutomaton`), bi-infinite configurations
  (`Config`), local update rules (`LocalRule`), global updates (`globalUpdate`), evolution
  (`evolve`, `configAt`), and finite-support / light-cone bounds (`HasFiniteSupportRadius`).
- Canonical MSB-first binary neighborhood encodings (`bitsToNat`, `natToBits`, `bitsToNatEquiv`)
  and Wolfram's numbering scheme (`wolframRule`, `rule30`, `rule150`) together with the algebraic
  and Boolean equations for Rule 30 and Rule 150.
- Definition 1 (`def:deB`): the colored De Bruijn graph (`DeBruijnGraph`, `deBruijnNextVertex`,
  `deBruijnWalk`) and the proof that walking `Bᴴ` computes `globalUpdate`.
- Definition 2 (`def:composition`): rule composition (`ruleComp`) with exact global-update
  composition and associativity.
- Definition 4 (`def:folding`): `k`-fold self-composition (`ruleFold`, `IsKFoldComposition`,
  `CellularAutomaton.kFold`) together with Table 1 verifications for Rule 30.
-/

public section

namespace Papers.arxiv_2409_07065

/-! ## Configurations, Local Rules, and Cellular Automata -/

/-- A bi-infinite two-color configuration `X : ℤ → Bool` (`false = □ = 0`, `true = ■ = 1`). -/
abbrev Config : Type := ℤ → Bool

/-- A local update rule of radius `r` maps a `(2r + 1)`-cell neighborhood to a single cell color. -/
abbrev LocalRule (r : ℕ) : Type := (Fin (2 * r + 1) → Bool) → Bool

/-- A one-dimensional two-color cellular automaton with radius `r`, local rule, and initial
configuration `X₁`. -/
@[ext]
structure CellularAutomaton where
  /-- Neighborhood radius `r` (cells inspected to the left and right of the center cell). -/
  radius : ℕ
  /-- Local update rule `h : Σ^{2r + 1} → Σ`. -/
  rule : LocalRule radius
  /-- Initial bi-infinite configuration `X₁`. -/
  init : Config

/-- Global update of a bi-infinite configuration `X` under local rule `h` (Equations (1)–(2)):
`x_i^{n+1} = h(x_{i-r}^n, ..., x_{i+r}^n)`. -/
@[expose] def globalUpdate {r : ℕ} (h : LocalRule r) (X : Config) : Config :=
  fun i => h (fun j => X (i + (j : ℤ) - (r : ℤ)))

/-- Evolution of `H` after `t` applications of its global update (`0`-indexed step count). -/
@[expose] def CellularAutomaton.evolve (H : CellularAutomaton) (t : ℕ) : Config :=
  (globalUpdate H.rule)^[t] H.init

/-- Configuration `X_nᴴ` at generation `n` (`1`-indexed, matching Section 2: `X₁ᴴ = H.init` and
`X_{n+1}ᴴ` is obtained after `n` applications of the global update). -/
@[expose] def CellularAutomaton.configAt (H : CellularAutomaton) (n : ℕ) : Config :=
  H.evolve (n - 1)

/-- The simple seed configuration `⟨..., □, □, ■, □, □, ...⟩` with a single `true` cell at `0`. -/
@[expose] def simpleSeed : Config :=
  fun i => decide (i = 0)

@[simp]
theorem CellularAutomaton.evolve_zero (H : CellularAutomaton) : H.evolve 0 = H.init := rfl

@[simp]
theorem CellularAutomaton.evolve_succ (H : CellularAutomaton) (t : ℕ) :
    H.evolve (t + 1) = globalUpdate H.rule (H.evolve t) :=
  Function.iterate_succ_apply' (globalUpdate H.rule) t H.init

@[simp]
theorem CellularAutomaton.configAt_one (H : CellularAutomaton) : H.configAt 1 = H.init := rfl

theorem CellularAutomaton.configAt_succ (H : CellularAutomaton) {n : ℕ} (hn : 1 ≤ n) :
    H.configAt (n + 1) = globalUpdate H.rule (H.configAt n) := by
  unfold CellularAutomaton.configAt
  have hsub : n + 1 - 1 = (n - 1) + 1 := by omega
  rw [hsub, evolve_succ]

theorem CellularAutomaton.configAt_succ_eq_evolve (H : CellularAutomaton) (t : ℕ) :
    H.configAt (t + 1) = H.evolve t := rfl

theorem globalUpdate_apply {r : ℕ} (h : LocalRule r) (X : Config) (i : ℤ) :
    globalUpdate h X i = h (fun j => X (i + (j : ℤ) - (r : ℤ))) := rfl

theorem CellularAutomaton.evolve_add (H : CellularAutomaton) (a b : ℕ) :
    H.evolve (a + b) = (globalUpdate H.rule)^[a] (H.evolve b) :=
  Function.iterate_add_apply (globalUpdate H.rule) a b H.init

theorem CellularAutomaton.configAt_eq_evolve_sub (H : CellularAutomaton) (n : ℕ) :
    H.configAt n = H.evolve (n - 1) := rfl

/-! ## Finite-Support / Eventually-Constant Configurations and Light-Cone Growth -/

/-- Configuration `X` has finite support radius `m` over background color `bg` if `X i = bg` for
all indices `|i| > m`. Thus `X` is completely determined by `bg` and its odd-length active window
`⟨x_{-m}, ..., x_m⟩` of length `2m + 1`. -/
@[expose] def Config.HasFiniteSupportRadius (X : Config) (m : ℕ) (bg : Bool) : Prop :=
  ∀ i : ℤ, (m : ℤ) < |i| → X i = bg

/-- The background color after one global update under rule `h`. -/
@[expose] def backgroundStep {r : ℕ} (h : LocalRule r) (bg : Bool) : Bool :=
  h (fun _ => bg)

/-- The background color after `t` global updates under rule `h`. -/
@[expose] def backgroundAt {r : ℕ} (h : LocalRule r) (bg : Bool) (t : ℕ) : Bool :=
  (backgroundStep h)^[t] bg

theorem backgroundStep_apply {r : ℕ} (h : LocalRule r) (bg : Bool) :
    backgroundStep h bg = h (fun _ => bg) := rfl

@[simp]
theorem backgroundAt_zero {r : ℕ} (h : LocalRule r) (bg : Bool) :
    backgroundAt h bg 0 = bg := rfl

@[simp]
theorem backgroundAt_succ {r : ℕ} (h : LocalRule r) (bg : Bool) (t : ℕ) :
    backgroundAt h bg (t + 1) = backgroundStep h (backgroundAt h bg t) :=
  Function.iterate_succ_apply' (backgroundStep h) t bg

theorem backgroundAt_add {r : ℕ} (h : LocalRule r) (bg : Bool) (a b : ℕ) :
    backgroundAt h bg (a + b) = backgroundAt h (backgroundAt h bg b) a :=
  Function.iterate_add_apply (backgroundStep h) a b bg

theorem simpleSeed_hasFiniteSupportRadius : simpleSeed.HasFiniteSupportRadius 0 false := by
  intro i hi
  simp only [Nat.cast_zero, abs_pos] at hi
  simp [simpleSeed, hi]

theorem globalUpdate_hasFiniteSupportRadius {r m : ℕ} {h : LocalRule r} {X : Config} {bg : Bool}
    (hX : X.HasFiniteSupportRadius m bg) :
    (globalUpdate h X).HasFiniteSupportRadius (m + r) (backgroundStep h bg) := by
  intro i hi
  unfold globalUpdate backgroundStep
  congr 1
  funext j
  apply hX
  have hj : (j : ℤ) ≤ (2 * r : ℕ) := by exact_mod_cast Nat.le_of_lt_succ j.isLt
  have hj0 : (0 : ℤ) ≤ (j : ℤ) := Nat.cast_nonneg _
  have hbound : |(j : ℤ) - (r : ℤ)| ≤ (r : ℤ) := by
    rw [abs_le]
    push_cast at hj
    constructor <;> linarith
  have htri : |i| ≤ |i + (j : ℤ) - (r : ℤ)| + |(j : ℤ) - (r : ℤ)| := by
    have h1 := abs_add_le (i + (j : ℤ) - (r : ℤ)) (-((j : ℤ) - (r : ℤ)))
    have h2 : i + (j : ℤ) - (r : ℤ) + -((j : ℤ) - (r : ℤ)) = i := by ring
    rw [h2, abs_neg] at h1
    exact h1
  have hi' : (m : ℤ) + (r : ℤ) < |i| := by exact_mod_cast hi
  linarith

theorem evolve_hasFiniteSupportRadius (H : CellularAutomaton) {m₀ : ℕ} {bg₀ : Bool}
    (hinit : H.init.HasFiniteSupportRadius m₀ bg₀) (t : ℕ) :
    (H.evolve t).HasFiniteSupportRadius (m₀ + t * H.radius) (backgroundAt H.rule bg₀ t) := by
  induction t with
  | zero =>
    simpa [CellularAutomaton.evolve, backgroundAt] using hinit
  | succ t ih =>
    rw [CellularAutomaton.evolve_succ, backgroundAt, Function.iterate_succ_apply']
    have hEq : m₀ + (t + 1) * H.radius = (m₀ + t * H.radius) + H.radius := by ring
    rw [hEq]
    exact globalUpdate_hasFiniteSupportRadius ih

theorem configAt_hasFiniteSupportRadius (H : CellularAutomaton) {m₀ : ℕ} {bg₀ : Bool}
    (hinit : H.init.HasFiniteSupportRadius m₀ bg₀) {n : ℕ} :
    (H.configAt n).HasFiniteSupportRadius (m₀ + (n - 1) * H.radius)
      (backgroundAt H.rule bg₀ (n - 1)) :=
  evolve_hasFiniteSupportRadius H hinit (n - 1)

theorem backgroundAt_false_of_quiescent {r : ℕ} {h : LocalRule r}
    (hq : h (fun _ => false) = false) (t : ℕ) :
    backgroundAt h false t = false := by
  induction t with
  | zero => rfl
  | succ t ih =>
    unfold backgroundAt at ih ⊢
    rw [Function.iterate_succ_apply', ih]
    exact hq

/-- Active window extraction: maps `t ∈ {0, ..., 2m}` to `X (t - m)`. -/
@[expose] def Config.activeWindow (X : Config) (m : ℕ) : Fin (2 * m + 1) → Bool :=
  fun t => X ((t.val : ℤ) - (m : ℤ))

theorem Config.activeWindow_apply (X : Config) (m : ℕ) (t : Fin (2 * m + 1)) :
    X.activeWindow m t = X ((t.val : ℤ) - (m : ℤ)) := rfl

/-- Reconstruct a bi-infinite configuration from an active window of radius `m` and background. -/
@[expose] def Config.ofActiveWindow (m : ℕ) (bg : Bool) (w : Fin (2 * m + 1) → Bool) : Config :=
  fun i =>
    if h : |i| ≤ (m : ℤ) then
      w ⟨(i + (m : ℤ)).toNat, by
        have h1 : -(m : ℤ) ≤ i := (abs_le.mp h).1
        have h2 : i ≤ (m : ℤ) := (abs_le.mp h).2
        omega⟩
    else bg

theorem Config.ofActiveWindow_activeWindow {X : Config} {m : ℕ} {bg : Bool}
    (hX : X.HasFiniteSupportRadius m bg) :
    Config.ofActiveWindow m bg (X.activeWindow m) = X := by
  funext i
  unfold Config.ofActiveWindow Config.activeWindow
  split_ifs with h
  · have h1 : -(m : ℤ) ≤ i := (abs_le.mp h).1
    have h2 : i ≤ (m : ℤ) := (abs_le.mp h).2
    congr 1
    dsimp only
    have hnn : 0 ≤ i + (m : ℤ) := by omega
    have hto : ((i + (m : ℤ)).toNat : ℤ) = i + (m : ℤ) := Int.toNat_of_nonneg hnn
    omega
  · exact (hX i (not_le.mp h)).symm

theorem Config.activeWindow_ofActiveWindow (m : ℕ) (bg : Bool) (w : Fin (2 * m + 1) → Bool) :
    (Config.ofActiveWindow m bg w).activeWindow m = w := by
  funext t
  unfold Config.activeWindow Config.ofActiveWindow
  have hle : |(t.val : ℤ) - (m : ℤ)| ≤ (m : ℤ) := by
    rw [abs_le]
    omega
  simp only [hle, ↓reduceDIte]
  congr 1
  ext
  dsimp only
  omega

/-! ## MSB-First Binary Encodings of Cell Neighborhoods -/

/-- MSB-first binary encoding of a length-`d` Boolean tuple: `bitsToNat [b₀, ..., b_{d-1}]` equals
`∑ i, b_i * 2^(d - 1 - i)`. -/
@[expose] def bitsToNat : {d : ℕ} → (Fin d → Bool) → ℕ
  | 0, _ => 0
  | d + 1, v => 2 * bitsToNat (fun i : Fin d => v i.castSucc) + (v (Fin.last d)).toNat

/-- Inverse MSB-first decoding of an integer `n` into `d` Boolean cells. -/
@[expose] def natToBits : (d : ℕ) → ℕ → (Fin d → Bool)
  | 0, _ => Fin.elim0
  | d + 1, n =>
    Fin.snoc (natToBits d (n / 2)) (decide (n % 2 = 1))

theorem bitsToNat_zero (v : Fin 0 → Bool) : bitsToNat v = 0 := rfl

theorem bitsToNat_succ {d : ℕ} (v : Fin (d + 1) → Bool) :
    bitsToNat v = 2 * bitsToNat (fun i : Fin d => v i.castSucc) + (v (Fin.last d)).toNat := rfl

theorem natToBits_succ_last (d n : ℕ) :
    natToBits (d + 1) n (Fin.last d) = decide (n % 2 = 1) := by
  simp [natToBits]

theorem natToBits_succ_castSucc (d n : ℕ) (i : Fin d) :
    natToBits (d + 1) n i.castSucc = natToBits d (n / 2) i := by
  simp [natToBits, Fin.snoc_castSucc]

theorem bitsToNat_lt : ∀ {d : ℕ} (v : Fin d → Bool), bitsToNat v < 2 ^ d
  | 0, _ => by simp [bitsToNat]
  | d + 1, v => by
    have ih := bitsToNat_lt (fun i : Fin d => v i.castSucc)
    have hb : (v (Fin.last d)).toNat ≤ 1 := Bool.toNat_le (v (Fin.last d))
    simp only [bitsToNat, pow_succ]
    omega

theorem bitsToNat_natToBits : ∀ (d n : ℕ), bitsToNat (natToBits d n) = n % 2 ^ d
  | 0, n => by simp [bitsToNat, pow_zero, Nat.mod_one]
  | d + 1, n => by
    have ih := bitsToNat_natToBits d (n / 2)
    have hsnoc : (fun i : Fin d => (natToBits (d + 1) n) i.castSucc) = natToBits d (n / 2) := by
      funext i
      simp [natToBits, Fin.snoc_castSucc]
    have hlast : (natToBits (d + 1) n) (Fin.last d) = decide (n % 2 = 1) := by
      simp [natToBits]
    simp only [bitsToNat, hsnoc, hlast, ih]
    have hpow : 2 ^ (d + 1) = 2 ^ d * 2 := by ring
    have hdiv : n % (2 ^ d * 2) = 2 * (n / 2 % 2 ^ d) + n % 2 := by
      have h1 := Nat.div_add_mod n 2
      have h2 := Nat.div_add_mod (n / 2) (2 ^ d)
      have hmod2 : n % 2 < 2 := Nat.mod_lt _ (by decide)
      have hmodd : n / 2 % 2 ^ d < 2 ^ d := Nat.mod_lt _ (Nat.two_pow_pos d)
      have hdecomp : n = (n / 2 / 2 ^ d) * (2 ^ d * 2) + (2 * (n / 2 % 2 ^ d) + n % 2) := by
        linarith
      have hlt : 2 * (n / 2 % 2 ^ d) + n % 2 < 2 ^ d * 2 := by omega
      calc n % (2 ^ d * 2)
          = ((n / 2 / 2 ^ d) * (2 ^ d * 2) + (2 * (n / 2 % 2 ^ d) + n % 2)) % (2 ^ d * 2) := by
            rw [← hdecomp]
        _ = (2 * (n / 2 % 2 ^ d) + n % 2) % (2 ^ d * 2) := by
            rw [Nat.mul_add_mod']
        _ = 2 * (n / 2 % 2 ^ d) + n % 2 := Nat.mod_eq_of_lt hlt
    rw [hpow, hdiv]
    cases h : n % 2 with
    | zero => simp
    | succ k =>
      have hk : k = 0 := by
        have := Nat.mod_lt n (by decide : 0 < 2)
        omega
      subst hk
      simp

theorem natToBits_bitsToNat : ∀ {d : ℕ} (v : Fin d → Bool), natToBits d (bitsToNat v) = v
  | 0, v => by funext i; exact Fin.elim0 i
  | d + 1, v => by
    have hdiv : bitsToNat v / 2 = bitsToNat (fun i : Fin d => v i.castSucc) := by
      simp only [bitsToNat]
      have hb : (v (Fin.last d)).toNat < 2 := by cases v (Fin.last d) <;> decide
      omega
    have hmod : decide (bitsToNat v % 2 = 1) = v (Fin.last d) := by
      simp only [bitsToNat]
      have haux : ∀ (m : ℕ) (b : Bool), decide ((2 * m + b.toNat) % 2 = 1) = b := by
        intro m b; cases b <;> simp
      exact haux _ _
    have ih := natToBits_bitsToNat (fun i : Fin d => v i.castSucc)
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [natToBits, hmod]
    · simp [natToBits, Fin.snoc_castSucc, hdiv, ih]

/-- Bijection between length-`d` Boolean tuples and `Fin (2 ^ d)` via MSB-first binary encoding. -/
@[expose] def bitsToNatEquiv (d : ℕ) : (Fin d → Bool) ≃ Fin (2 ^ d) where
  toFun v := ⟨bitsToNat v, bitsToNat_lt v⟩
  invFun n := natToBits d n.val
  left_inv v := natToBits_bitsToNat v
  right_inv n := by
    ext
    simp [bitsToNat_natToBits, Nat.mod_eq_of_lt n.isLt]

theorem natToBits_mod (d n : ℕ) : natToBits d (n % 2 ^ d) = natToBits d n := by
  have h := natToBits_bitsToNat (natToBits d n)
  rw [bitsToNat_natToBits] at h
  exact h

theorem natToBits_apply_zero_of_lt {d : ℕ} (i : Fin d) :
    natToBits d 0 i = false := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ d ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [natToBits]
    · simp only [natToBits, Fin.snoc_castSucc, Nat.zero_div]
      exact ih j

theorem bitsToNat_const_false (d : ℕ) : bitsToNat (fun _ : Fin d => false) = 0 := by
  induction d with
  | zero => rfl
  | succ d ih => simp [bitsToNat, ih]

theorem bitsToNat_const_true (d : ℕ) : bitsToNat (fun _ : Fin d => true) = 2 ^ d - 1 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [bitsToNat, ih, Bool.toNat_true, pow_succ]
    have := Nat.two_pow_pos d
    omega

theorem natToBits_const_false (d : ℕ) : natToBits d 0 = fun _ => false := by
  rw [← bitsToNat_const_false d, natToBits_bitsToNat]

theorem natToBits_const_true (d : ℕ) : natToBits d (2 ^ d - 1) = fun _ => true := by
  rw [← bitsToNat_const_true d, natToBits_bitsToNat]

/-- Shifting a length-`d` neighborhood left by one cell and appending `b`. -/
@[expose] def shiftBits {d : ℕ} (v : Fin d → Bool) (b : Bool) : Fin d → Bool :=
  fun i =>
    if h : i.val + 1 < d then v ⟨i.val + 1, h⟩ else b

/-- Prepending a length-`d` neighborhood `v` with a single trailing cell `b`. -/
@[expose] def snocBits {d : ℕ} (v : Fin d → Bool) (b : Bool) : Fin (d + 1) → Bool :=
  Fin.snoc v b

theorem shiftBits_apply {d : ℕ} (v : Fin d → Bool) (b : Bool) (i : Fin d) :
    shiftBits v b i = if h : i.val + 1 < d then v ⟨i.val + 1, h⟩ else b := rfl

theorem snocBits_castSucc {d : ℕ} (v : Fin d → Bool) (b : Bool) (i : Fin d) :
    snocBits v b i.castSucc = v i := by
  simp [snocBits, Fin.snoc_castSucc]

theorem snocBits_last {d : ℕ} (v : Fin d → Bool) (b : Bool) :
    snocBits v b (Fin.last d) = b := by
  simp [snocBits]

theorem bitsToNat_snocBits {d : ℕ} (v : Fin d → Bool) (b : Bool) :
    bitsToNat (snocBits v b) = 2 * bitsToNat v + b.toNat := by
  simp only [bitsToNat, snocBits, Fin.snoc_last]
  have h : (fun i : Fin d => Fin.snoc (α := fun _ => Bool) v b i.castSucc) = v := by
    funext i
    simp [Fin.snoc_castSucc]
  rw [h]

theorem bitsToNat_shiftBits {d : ℕ} (v : Fin d → Bool) (b : Bool) :
    bitsToNat (shiftBits v b) = (2 * bitsToNat v + b.toNat) % 2 ^ d := by
  induction d generalizing b with
  | zero => simp [bitsToNat, pow_zero, Nat.mod_one]
  | succ d ih =>
    cases d with
    | zero =>
      simp only [bitsToNat, shiftBits, pow_one, mul_zero, zero_add]
      cases b <;> simp
    | succ k =>
      have hinit : (fun i : Fin (k + 1) => shiftBits v b i.castSucc) =
          shiftBits (fun i : Fin (k + 1) => v i.castSucc) (v (Fin.last (k + 1))) := by
        funext i
        simp only [shiftBits, Fin.val_castSucc]
        have hlt : i.val + 1 < k + 2 := by have := i.isLt; omega
        simp only [hlt, ↓reduceDIte]
        split_ifs with h2
        · rfl
        · congr 1; apply Fin.ext; simp [Fin.last]; omega
      have hlast : shiftBits v b (Fin.last (k + 1)) = b := by
        simp [shiftBits]
      rw [bitsToNat, hinit, hlast, ih (fun i : Fin (k + 1) => v i.castSucc) (v (Fin.last (k + 1)))]
      have hpow : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by ring
      rw [hpow]
      have hv_prev : bitsToNat v =
          2 * bitsToNat (fun i : Fin (k + 1) => v i.castSucc) +
          (v (Fin.last (k + 1))).toNat := rfl
      rw [hv_prev]
      set A := bitsToNat (fun i : Fin (k + 1) => v i.castSucc)
      set x := (v (Fin.last (k + 1))).toNat
      set y := b.toNat
      have hlt : A < 2 ^ (k + 1) := bitsToNat_lt _
      have hx : x ≤ 1 := Bool.toNat_le _
      have hy : y ≤ 1 := Bool.toNat_le _
      have hpow' : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      have hmod1 : (2 * A + x) % 2 ^ (k + 1) =
          if A < 2 ^ k then 2 * A + x else 2 * A + x - 2 ^ (k + 1) := by
        split_ifs with hA
        · exact Nat.mod_eq_of_lt (by omega)
        · have hsub : 2 * A + x = 2 ^ (k + 1) + (2 * A + x - 2 ^ (k + 1)) := by omega
          conv_lhs => rw [hsub]
          rw [Nat.add_mod_left]
          exact Nat.mod_eq_of_lt (by omega)
      have hmod2 : (2 * (2 * A + x) + y) % (2 * 2 ^ (k + 1)) =
          if A < 2 ^ k then 2 * (2 * A + x) + y
          else 2 * (2 * A + x - 2 ^ (k + 1)) + y := by
        split_ifs with hA
        · exact Nat.mod_eq_of_lt (by omega)
        · have hsub : 2 * (2 * A + x) + y =
              2 * 2 ^ (k + 1) + (2 * (2 * A + x - 2 ^ (k + 1)) + y) := by omega
          conv_lhs => rw [hsub]
          rw [Nat.add_mod_left]
          exact Nat.mod_eq_of_lt (by omega)
      rw [hmod1, hmod2]
      split_ifs <;> omega

theorem natToBits_shift {d : ℕ} (i : ℕ) (b : Bool) :
    shiftBits (natToBits d i) b = natToBits d ((2 * i + b.toNat) % 2 ^ d) := by
  have h := natToBits_bitsToNat (shiftBits (natToBits d i) b)
  rw [bitsToNat_shiftBits, bitsToNat_natToBits] at h
  have hmod : (2 * (i % 2 ^ d) + b.toNat) % 2 ^ d = (2 * i + b.toNat) % 2 ^ d := by
    have : 2 * (i % 2 ^ d) + b.toNat ≡ 2 * i + b.toNat [MOD 2 ^ d] :=
      (Nat.ModEq.mul_left 2 (Nat.mod_modEq i (2 ^ d))).add_right b.toNat
    exact this
  rw [hmod] at h
  exact h.symm

/-! ## Wolfram Numbering, Rule 30, and Rule 150 -/

/-- Wolfram's numbering scheme for a local rule of radius `r`: rule `k` assigns the `j`-th binary
digit of `k` to the neighborhood with MSB-first binary index `j`. -/
@[expose] def wolframRule (r : ℕ) (k : ℕ) : LocalRule r :=
  fun v => k.testBit (bitsToNat v)

/-- The Wolfram number of a local rule `h` of radius `r`. -/
@[expose] def LocalRule.wolframNumber {r : ℕ} (h : LocalRule r) : ℕ :=
  ∑ j : Fin (2 ^ (2 * r + 1)), if h (natToBits (2 * r + 1) j.val) then 2 ^ j.val else 0

/-- Elementary Cellular Automaton Rule 150 (Equation (3)):
`x_i^{n+1} = x_{i-1}^n + x_i^n + x_{i+1}^n (mod 2)`. -/
@[expose] def rule150 : LocalRule 1 :=
  fun v => decide (((v 0).toNat + (v 1).toNat + (v 2).toNat) % 2 = 1)

/-- Elementary Cellular Automaton Rule 30 in Boolean form (Equation (5)):
`x_i^{n+1} = x_{i-1}^n ⊕ (x_i^n ∨ x_{i+1}^n)`. -/
@[expose] def rule30 : LocalRule 1 :=
  fun v => xor (v 0) (v 1 || v 2)

/-- Rule 30 expressed in its nonlinear algebraic form (Equation (4)):
`x_{i-1} + x_i + x_{i+1} + x_i * x_{i+1} (mod 2)`. -/
theorem rule30_eq_algebraic (v : Fin 3 → Bool) :
    (rule30 v).toNat =
      ((v 0).toNat + (v 1).toNat + (v 2).toNat + (v 1).toNat * (v 2).toNat) % 2 := by
  cases h0 : v 0 <;> cases h1 : v 1 <;> cases h2 : v 2 <;> simp [rule30, h0, h1, h2]

theorem rule30_eq_wolfram : rule30 = wolframRule 1 30 := by
  funext v
  have hbits : bitsToNat v = 2 * (2 * (v 0).toNat + (v 1).toNat) + (v 2).toNat := by
    simp [bitsToNat]
  unfold rule30 wolframRule
  rw [hbits]
  cases h0 : v 0 <;> cases h1 : v 1 <;> cases h2 : v 2 <;> decide

theorem rule150_eq_wolfram : rule150 = wolframRule 1 150 := by
  funext v
  have hbits : bitsToNat v = 2 * (2 * (v 0).toNat + (v 1).toNat) + (v 2).toNat := by
    simp [bitsToNat]
  unfold rule150 wolframRule
  rw [hbits]
  cases h0 : v 0 <;> cases h1 : v 1 <;> cases h2 : v 2 <;> decide

/-- Rule 30 cellular automaton starting from the simple seed. -/
@[expose] def rule30CA : CellularAutomaton :=
  ⟨1, rule30, simpleSeed⟩

/-- Rule 150 cellular automaton starting from the simple seed. -/
@[expose] def rule150CA : CellularAutomaton :=
  ⟨1, rule150, simpleSeed⟩

/-! ## Definition 1: Colored De Bruijn Graph of a Cellular Automaton -/

/-- Definition 1 (`def:deB`): the colored De Bruijn graph `Bᴴ` of a 2-color cellular automaton of
radius `r` and local rule `h`. It has `2^{2r}` vertices indexed by length-`2r` cell neighborhoods,
each with 2 outgoing edges labeled by the `(2r + 1)`-th cell color `b ∈ Bool`:
- `nextVertex v b` is the unit-shifted neighborhood `shiftBits v b` (`i ↦ (2i + b) mod 2^{2r}`),
- `edgeColor v b` is the local rule output `h (snocBits v b)`. -/
@[ext]
structure DeBruijnGraph (r : ℕ) where
  /-- Local update rule defining the edge colors. -/
  rule : LocalRule r

/-- The De Bruijn graph `Bᴴ` associated to cellular automaton `H`. -/
@[expose] def CellularAutomaton.deBruijnGraph (H : CellularAutomaton) : DeBruijnGraph H.radius :=
  ⟨H.rule⟩

/-- Vertex count `|V(Bᴴ)| = |Σ^{2r}| = 2^{2r}`. -/
@[expose] def DeBruijnGraph.numVertices (r : ℕ) : ℕ := 2 ^ (2 * r)

/-- Outgoing edge target in integer coordinates: `v_i → v_{(2i + b) mod |V|}`. -/
@[expose] def deBruijnNextVertex (r : ℕ) (i : ℕ) (b : Bool) : ℕ :=
  (2 * i + b.toNat) % 2 ^ (2 * r)

/-- Outgoing edge color in integer coordinates: output of `h` on the `(2r + 1)`-cell neighborhood
represented by `2i + b`. -/
@[expose] def DeBruijnGraph.edgeColor {r : ℕ} (B : DeBruijnGraph r) (i : ℕ) (b : Bool) : Bool :=
  B.rule (natToBits (2 * r + 1) (2 * i + b.toNat))

theorem deBruijnNextVertex_apply (r i : ℕ) (b : Bool) :
    deBruijnNextVertex r i b = (2 * i + b.toNat) % 2 ^ (2 * r) := rfl

theorem DeBruijnGraph.edgeColor_apply {r : ℕ} (B : DeBruijnGraph r) (i : ℕ) (b : Bool) :
    B.edgeColor i b = B.rule (natToBits (2 * r + 1) (2 * i + b.toNat)) := rfl

theorem deBruijnNextVertex_lt (r i : ℕ) (b : Bool) :
    deBruijnNextVertex r i b < 2 ^ (2 * r) :=
  Nat.mod_lt _ (Nat.two_pow_pos _)

theorem deBruijnNextVertex_eq_bitsToNat {r : ℕ} (v : Fin (2 * r) → Bool) (b : Bool) :
    deBruijnNextVertex r (bitsToNat v) b = bitsToNat (shiftBits v b) :=
  (bitsToNat_shiftBits v b).symm

theorem DeBruijnGraph.edgeColor_eq_rule {r : ℕ} (B : DeBruijnGraph r)
    (v : Fin (2 * r) → Bool) (b : Bool) :
    B.edgeColor (bitsToNat v) b = B.rule (snocBits v b) := by
  unfold DeBruijnGraph.edgeColor
  rw [← bitsToNat_snocBits, natToBits_bitsToNat]

/-- Execute a walk on `B` starting at vertex `v` along a list of input cell colors, returning the
final vertex and the list of traversed edge colors. -/
@[expose] def DeBruijnGraph.walk {r : ℕ} (B : DeBruijnGraph r) :
    ℕ → List Bool → ℕ × List Bool
  | v, [] => (v, [])
  | v, b :: bs =>
    let res := B.walk (deBruijnNextVertex r v b) bs
    (res.1, B.edgeColor v b :: res.2)

theorem DeBruijnGraph.walk_length {r : ℕ} (B : DeBruijnGraph r) (v : ℕ) (bs : List Bool) :
    (B.walk v bs).2.length = bs.length := by
  induction bs generalizing v with
  | nil => rfl
  | cons b bs ih =>
    simp [DeBruijnGraph.walk, ih]

/-- Walking `B` starting from `{bg}^{2r}` along an active window `w` followed by `2r` trailing
`bg` cells returns to vertex `{bg}^{2r}` and produces the exact active window of
`globalUpdate B.rule X`. -/
theorem DeBruijnGraph.walk_computes_globalUpdate {r m : ℕ} (B : DeBruijnGraph r)
    {X : Config} {bg : Bool} (hX : X.HasFiniteSupportRadius m bg) :
    let startV := if bg then 2 ^ (2 * r) - 1 else 0
    let inputs : List Bool :=
      (List.ofFn (X.activeWindow m)) ++ List.replicate (2 * r) bg
    let res := B.walk startV inputs
    res.1 = startV ∧
    res.2 = List.ofFn ((globalUpdate B.rule X).activeWindow (m + r)) := by
  intro startV inputs
  have hstart : natToBits (2 * r) startV = fun _ => bg := by
    cases bg <;> simp [startV, natToBits_const_false, natToBits_const_true]
  -- General invariant for walking from index `p` after reading `t` elements of `inputs`.
  have hgen : ∀ (len : ℕ) (bs : List Bool) (pos : ℤ) (v : ℕ),
      (hlen : bs.length = len) →
      (∀ t : ℕ, (ht : t < len) → bs[t]'(by omega) = X (pos + (t : ℤ))) →
      natToBits (2 * r) v = (fun j : Fin (2 * r) => X (pos - (2 * r : ℕ) + (j.val : ℤ))) →
      natToBits (2 * r) (B.walk v bs).1 =
        (fun j : Fin (2 * r) => X (pos + (len : ℕ) - (2 * r : ℕ) + (j.val : ℤ))) ∧
      (B.walk v bs).2 =
        List.ofFn (fun t : Fin len => globalUpdate B.rule X (pos - (r : ℤ) + (t.val : ℤ))) := by
    intro len
    induction len with
    | zero =>
      intro bs pos v hlen _ hv
      cases bs with
      | nil =>
        refine ⟨?_, rfl⟩
        simpa [DeBruijnGraph.walk] using hv
      | cons _ _ => simp at hlen
    | succ len ih =>
      intro bs pos v hlen hbs hv
      cases bs with
      | nil => simp at hlen
      | cons b bs =>
        have hlen' : bs.length = len := by simpa using hlen
        have hb : b = X pos := by
          have := hbs 0 (Nat.zero_lt_succ len)
          simpa using this
        have hnext : natToBits (2 * r) (deBruijnNextVertex r v b) =
            fun j : Fin (2 * r) => X (pos + 1 - (2 * r : ℕ) + (j.val : ℤ)) := by
          unfold deBruijnNextVertex
          rw [← natToBits_shift, hv]
          funext j
          unfold shiftBits
          split_ifs with hlt
          · apply congrArg X; dsimp only; push_cast; ring
          · have hjlt := j.isLt
            rw [hb]; congr 1; omega
        have hbs' : ∀ t : ℕ, (ht : t < len) → bs[t]'(by omega) = X (pos + 1 + (t : ℤ)) := by
          intro t ht
          have := hbs (t + 1) (Nat.succ_lt_succ ht)
          simp only [List.getElem_cons_succ] at this
          rw [this]; congr 1; omega
        obtain ⟨ih1, ih2⟩ := ih bs (pos + 1) (deBruijnNextVertex r v b) hlen' hbs' hnext
        refine ⟨?_, ?_⟩
        · simpa only [DeBruijnGraph.walk, Nat.cast_succ, add_assoc] using
            (show natToBits (2 * r) (B.walk (deBruijnNextVertex r v b) bs).1 =
              fun j : Fin (2 * r) => X (pos + ↑(len + 1) - ↑(2 * r) + ↑j.val) by
              rw [ih1]; funext j; congr 1; push_cast; ring)
        · simp only [DeBruijnGraph.walk, ih2, List.ofFn_succ]
          congr 1
          · have hcolor : B.edgeColor v b = globalUpdate B.rule X (pos - (r : ℤ)) := by
              have hv_mod : bitsToNat (natToBits (2 * r) v) = v % 2 ^ (2 * r) :=
                bitsToNat_natToBits (2 * r) v
              unfold DeBruijnGraph.edgeColor globalUpdate
              have harg : natToBits (2 * r + 1) (2 * v + b.toNat) =
                  snocBits (natToBits (2 * r) v) b := by
                have h2 : natToBits (2 * r + 1) (2 * v + b.toNat) =
                    natToBits (2 * r + 1) (2 * (v % 2 ^ (2 * r)) + b.toNat) := by
                  rw [← natToBits_mod (2 * r + 1) (2 * v + b.toNat),
                      ← natToBits_mod (2 * r + 1) (2 * (v % 2 ^ (2 * r)) + b.toNat)]
                  congr 1
                  have hpow : 2 ^ (2 * r + 1) = 2 * 2 ^ (2 * r) := by ring
                  rw [hpow]
                  have hdecomp : 2 * v + b.toNat =
                      (2 * 2 ^ (2 * r)) * (v / 2 ^ (2 * r)) +
                        (2 * (v % 2 ^ (2 * r)) + b.toNat) := by
                    have hdm := Nat.div_add_mod v (2 ^ (2 * r))
                    linarith
                  rw [hdecomp, Nat.mul_add_mod]
                rw [h2, ← hv_mod, ← bitsToNat_snocBits, natToBits_bitsToNat]
              rw [harg]
              congr 1
              funext j
              refine Fin.lastCases ?_ (fun k => ?_) j
              · simp only [snocBits, Fin.snoc_last, hb, Fin.val_last]
                congr 1; omega
              · simp only [snocBits, Fin.snoc_castSucc, hv, Fin.val_castSucc]
                congr 1; omega
            simpa [Nat.cast_zero, add_zero] using hcolor
          · congr 1
            funext t
            congr 1
            simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]
            ring
  have hlen_in : inputs.length = 2 * (m + r) + 1 := by
    simp only [inputs, List.length_append, List.length_ofFn, List.length_replicate]
    omega
  have hin_get : ∀ t : ℕ, (ht : t < 2 * (m + r) + 1) →
      inputs[t]'(by omega) = X (-(m : ℤ) + (t : ℤ)) := by
    intro t ht
    simp only [inputs]
    by_cases htm : t < 2 * m + 1
    · rw [List.getElem_append_left (by simp [htm])]
      simp only [List.getElem_ofFn, Config.activeWindow]
      congr 1; ring
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.getElem_replicate]
      symm
      apply hX
      rw [lt_abs]
      left
      omega
  have hv0 : natToBits (2 * r) startV =
      fun j : Fin (2 * r) => X (-(m : ℤ) - (2 * r : ℕ) + (j.val : ℤ)) := by
    rw [hstart]
    funext j
    symm
    apply hX
    rw [lt_abs]
    right
    have := j.isLt
    omega
  obtain ⟨h1, h2⟩ := hgen (2 * (m + r) + 1) inputs (-(m : ℤ)) startV hlen_in hin_get hv0
  have hend_eq : (fun j : Fin (2 * r) =>
      X (-(m : ℤ) + ↑(2 * (m + r) + 1) - ↑(2 * r) + ↑j.val)) = fun _ => bg := by
    funext j
    apply hX
    rw [lt_abs]
    left
    omega
  rw [hend_eq, ← hstart] at h1
  have hv_lt : (B.walk startV inputs).1 < 2 ^ (2 * r) := by
    have hwalk_lt : ∀ (bs : List Bool) (v : ℕ), v < 2 ^ (2 * r) →
        (B.walk v bs).1 < 2 ^ (2 * r) := by
      intro bs
      induction bs with
      | nil => intro v hv; exact hv
      | cons b bs ih =>
        intro v _
        exact ih _ (deBruijnNextVertex_lt r v b)
    have hs_lt : startV < 2 ^ (2 * r) := by
      cases bg <;> simp only [startV]
      · exact Nat.two_pow_pos _
      · exact Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos
    exact hwalk_lt inputs startV hs_lt
  have h1' : (B.walk startV inputs).1 = startV := by
    have := congrArg bitsToNat h1
    rw [bitsToNat_natToBits, bitsToNat_natToBits, Nat.mod_eq_of_lt hv_lt,
        Nat.mod_eq_of_lt (by
          cases bg <;> simp only [startV]
          · exact Nat.two_pow_pos _
          · exact Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos)] at this
    exact this
  refine ⟨h1', ?_⟩
  rw [h2]
  congr 1
  funext t
  unfold Config.activeWindow
  congr 1
  push_cast
  ring

/-! ## Definition 2: Composition of Local Rules -/

/-- Definition 2 (`def:composition`, Equation (6)): composition `(f₂ ∘ f₁)` of local rule `f₁`
(radius `r₁`) and local rule `f₂` (radius `r₂`), producing a local rule of radius `r₁ + r₂`:
`(f₂ ∘ f₁)(X) = f₂(i ↦ f₁(j ↦ X(i + j)))`. -/
@[expose] def ruleComp {r₁ r₂ : ℕ} (f₂ : LocalRule r₂) (f₁ : LocalRule r₁) :
    LocalRule (r₁ + r₂) :=
  fun X => f₂ (fun i => f₁ (fun j => X ⟨i.val + j.val, by omega⟩))

/-- Global update under `ruleComp f₂ f₁` equals sequential composition of global updates. -/
theorem globalUpdate_ruleComp {r₁ r₂ : ℕ} (f₂ : LocalRule r₂) (f₁ : LocalRule r₁) (X : Config) :
    globalUpdate (ruleComp f₂ f₁) X = globalUpdate f₂ (globalUpdate f₁ X) := by
  funext k
  unfold globalUpdate ruleComp
  congr 1
  funext i
  congr 1
  funext j
  dsimp only
  congr 1
  push_cast
  ring

/-- Associativity of rule composition (up to the canonical radius cast). -/
theorem ruleComp_assoc {r₁ r₂ r₃ : ℕ} (f₃ : LocalRule r₃) (f₂ : LocalRule r₂) (f₁ : LocalRule r₁)
    (X : Fin (2 * ((r₁ + r₂) + r₃) + 1) → Bool) :
    ruleComp f₃ (ruleComp f₂ f₁) X =
      ruleComp (ruleComp f₃ f₂) f₁ (fun i => X ⟨i.val, by omega⟩) := by
  unfold ruleComp
  congr 1
  funext i
  congr 1
  funext j
  congr 1
  funext k
  apply congrArg X
  apply Fin.ext
  dsimp
  omega

/-! ## Definition 4: `k`-Fold Self-Composition -/

/-- Definition 4 (`def:folding`): the `k`-fold self-composition `h^{(k)}` of local rule `h`
(radius `r`), yielding a local rule of radius `k * r`. -/
@[expose] def ruleFold {r : ℕ} (h : LocalRule r) : (k : ℕ) → LocalRule (k * r)
  | 0 => fun X => X ⟨0, by omega⟩
  | k + 1 =>
    fun X => ruleComp (ruleFold h k) h (fun i => X ⟨i.val, by
      have hi := i.isLt
      have hmul : (k + 1) * r = k * r + r := Nat.succ_mul k r
      omega⟩)

/-- `globalUpdate` of `ruleFold h k` equals `k` iterated applications of `globalUpdate h`. -/
theorem globalUpdate_ruleFold {r : ℕ} (h : LocalRule r) (k : ℕ) (X : Config) :
    globalUpdate (ruleFold h k) X = (globalUpdate h)^[k] X := by
  induction k generalizing X with
  | zero =>
    funext i
    simp [globalUpdate, ruleFold]
  | succ k ih =>
    have hstep : globalUpdate (ruleFold h (k + 1)) X =
        globalUpdate (ruleFold h k) (globalUpdate h X) := by
      funext i
      change ruleFold h k (fun a => h (fun b => X (i + ↑(a.val + b.val) - ↑((k + 1) * r)))) =
        ruleFold h k (fun a => h (fun b => X (i + ↑a.val - ↑(k * r) + ↑b.val - ↑r)))
      congr 1
      funext a
      congr 1
      funext b
      congr 1
      push_cast
      ring
    rw [hstep, ih, Function.iterate_succ_apply]

/-- Predicate expressing that `F` is a `k`-fold composition of `H` (Definition 4). -/
@[expose] def IsKFoldComposition (F H : CellularAutomaton) (k : ℕ) : Prop :=
  ∃ hR : F.radius = k * H.radius,
    ∀ X : Fin (2 * F.radius + 1) → Bool,
      F.rule X = ruleFold H.rule k (fun i => X ⟨i.val, by omega⟩)

/-- Canonical `k`-fold composition `H.kFold k` of `H` with itself (preserving `H.init`). -/
@[expose] def CellularAutomaton.kFold (H : CellularAutomaton) (k : ℕ) : CellularAutomaton :=
  ⟨k * H.radius, ruleFold H.rule k, H.init⟩

theorem CellularAutomaton.isKFoldComposition_kFold (H : CellularAutomaton) (k : ℕ) :
    IsKFoldComposition (H.kFold k) H k :=
  ⟨rfl, fun _ => rfl⟩

theorem ruleFold_one {r : ℕ} (h : LocalRule r) (X : Fin (2 * (1 * r) + 1) → Bool) :
    ruleFold h 1 X = h (fun i => X ⟨i.val, by omega⟩) := by
  change h (fun i => X ⟨0 + i.val, by omega⟩) = h (fun i => X ⟨i.val, by omega⟩)
  congr 1
  funext i
  simp

theorem ruleFold_two {r : ℕ} (h : LocalRule r) (X : Fin (2 * (2 * r) + 1) → Bool) :
    ruleFold h 2 X = ruleComp h h (fun i => X ⟨i.val, by omega⟩) := by
  change h (fun i => h (fun j => X ⟨(0 + i.val) + j.val, by omega⟩)) =
    h (fun i => h (fun j => X ⟨i.val + j.val, by omega⟩))
  congr 1
  funext i
  congr 1
  funext j
  simp

/-- Iterative pyramid evaluation of `ruleFold h k`: given an array of length `2kr + 1`,
applying `h` across every contiguous `(2r + 1)`-window shrinks the array by `2r` cells per step;
after `k` steps a single cell remains, equal to `ruleFold h k`. This is the exact recurrence
underlying the `O(k^2)` inner loop of Lemma 6 (`lem:fastFold`). -/
@[expose] def pyramidStep {r : ℕ} (h : LocalRule r) {m : ℕ}
    (row : Fin (m + 2 * r + 1) → Bool) : Fin (m + 1) → Bool :=
  fun l => h (fun j => row ⟨l.val + j.val, by omega⟩)

theorem pyramidStep_apply {r m : ℕ} (h : LocalRule r) (row : Fin (m + 2 * r + 1) → Bool)
    (l : Fin (m + 1)) :
    pyramidStep h row l = h (fun j => row ⟨l.val + j.val, by omega⟩) := rfl

theorem ruleFold_succ_eq_pyramidStep {r : ℕ} (h : LocalRule r) (k : ℕ)
    (X : Fin (2 * ((k + 1) * r) + 1) → Bool) :
    ruleFold h (k + 1) X =
      ruleFold h k (pyramidStep h (m := 2 * (k * r)) (fun i => X ⟨i.val, by
        have hi := i.isLt
        have hmul : (k + 1) * r = k * r + r := Nat.succ_mul k r
        omega⟩)) := by
  rfl

/-! ## Table 1 Verification: `k`-Fold Compositions of Rule 30 -/

theorem rule30_kFold_1_eq_wolfram :
    ∀ v : Fin (2 * (1 * 1) + 1) → Bool,
      ruleFold rule30 1 v = wolframRule (1 * 1) 30 v := by
  intro v
  rw [ruleFold_one]
  exact congrFun rule30_eq_wolfram _

theorem rule30_kFold_2_eq_wolfram :
    ∀ v : Fin (2 * (2 * 1) + 1) → Bool,
      ruleFold rule30 2 v = wolframRule (2 * 1) 535945230 v := by
  intro v
  rw [ruleFold_two]
  have hbits : bitsToNat v =
      2 * (2 * (2 * (2 * (v 0).toNat + (v 1).toNat) + (v 2).toNat) + (v 3).toNat) +
        (v 4).toNat := by
    simp [bitsToNat]
  unfold wolframRule
  rw [hbits]
  have hcomp : ruleComp rule30 rule30 (fun i => v ⟨i.val, by omega⟩) =
      xor (xor (v 0) (v 1 || v 2))
        ((xor (v 1) (v 2 || v 3)) || (xor (v 2) (v 3 || v 4))) := by
    rfl
  rw [hcomp]
  cases h0 : v 0 <;> cases h1 : v 1 <;> cases h2 : v 2 <;> cases h3 : v 3 <;> cases h4 : v 4 <;>
    decide

end Papers.arxiv_2409_07065
