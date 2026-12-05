module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huiqin Xie, Li Yang, "Quantum Truncated
   Differential and Boomerang Attack", arXiv:2407.15126, https://arxiv.org/abs/2407.15126.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Data.BitString.PartialAssignment
public import CslibFrontier.Foundations.Data.BitString.Sign
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Basic.Real.Basic

import CslibFrontier.Foundations.Data.BitString.Parity.DotProduct
import CslibFrontier.Foundations.Data.BitString.PartialAssignment.Counting
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Quantum Truncated Differential and Boomerang Attack

This module formalizes the foundational definitions and basic properties from Sections 2.1, 2.3,
and 3 of Huiqin Xie and Li Yang, *Quantum Truncated Differential and Boomerang Attack*
(`arXiv:2407.15126`).

Bit strings over `𝔽₂` are represented by `Cslib.BitString n` (`Fin n → Bool`) with coordinatewise
XOR given by `+` from `BooleanRing Bool`, single-output Boolean functions `𝒞_{n, 1}` by
`Cslib.BooleanFunction n`, and truncated differences over `{*, 0, 1}ⁿ` by
`Cslib.BitString.PartialAssignment (Fin n)` (`none` for `*`, `some b` for a predicted bit `b`).

## Main definitions

* `Papers.arxiv_2407_15126.BooleanMap`: multi-output Boolean functions `𝒞_{u, v}`.
* `Papers.arxiv_2407_15126.iteratedEnc`: `r`-round iterated block cipher
  `Enc_k^r = Enc_{k_r} ∘ ⋯ ∘ Enc_{k_1}`.
* `Papers.arxiv_2407_15126.cipherComponent`: the `j`-th component function `Enc^t[j]` viewed as
  a single-output Boolean function on `(x, k) ∈ 𝔽₂^{n+m}`.
* `Papers.arxiv_2407_15126.diffProb`, `Papers.arxiv_2407_15126.boolDiffProb`: differential
  probabilities for `𝒞_{u, v}` and `𝒞_{u, 1}`.
* `Papers.arxiv_2407_15126.completeDiffSet`, `Papers.arxiv_2407_15126.completeDiff`:
  complete differentials (linear structures) `D_f^0`, `D_f^1`, and `D_f = D_f^0 ∪ D_f^1`.
* `Papers.arxiv_2407_15126.maxNonCompleteDiffProb`: the parameter `γ_f` bounding non-complete
  differential probabilities.
* `Papers.arxiv_2407_15126.walshTransform`: the Walsh transform `S_f(u)` via
  `Cslib.BitString.fourierCoeff`.
* `Papers.arxiv_2407_15126.TruncatedDiff`, `Papers.arxiv_2407_15126.matchingSet`,
  `Papers.arxiv_2407_15126.predictedCount`, `Papers.arxiv_2407_15126.truncDiffProb`,
  `Papers.arxiv_2407_15126.exactTruncDiffProb`: truncated differences and their probabilities.

## Main results

* `Papers.arxiv_2407_15126.mem_completeDiffSet_iff_boolDiffProb_eq_one`: characterization of
  `D_f^i` as the `1`-probability differentials of `f`.
* `Papers.arxiv_2407_15126.maxNonCompleteDiffProb_lt_one`: `γ_f < 1`.
* `Papers.arxiv_2407_15126.walshTransform_eq_sum`,
  `Papers.arxiv_2407_15126.sum_walshTransform_sq`: explicit sum formula and Parseval identity
  for `S_f`.
* `Papers.arxiv_2407_15126.card_matchingSet`: `|Ω_b| = 2^{n - d}` for a truncated difference
  with `d` predicted bits.
-/

public section

namespace Papers.arxiv_2407_15126

open Cslib Cslib.BitString Finset

/-! ### Boolean Functions and Iterated Block Ciphers (Section 2.1, `main.tex:127-151`) -/

/-- The type of Boolean functions mapping `u` bits to `v` bits (`𝒞_{u, v}`). -/
abbrev BooleanMap (u v : ℕ) : Type :=
  BitString u → BitString v

/-- The `r`-round iterated block cipher `Enc_k^r = Enc_{k_r} ∘ ⋯ ∘ Enc_{k_1}` obtained by
iterating a keyed round function `roundEnc` along a key schedule `keySchedule`. -/
def iteratedEnc {n m m_r : ℕ} (roundEnc : BitString m_r → BitString n → BitString n)
    (keySchedule : BitString m → ℕ → BitString m_r) :
    ℕ → BitString m → BitString n → BitString n
  | 0, _, x => x
  | r + 1, k, x => roundEnc (keySchedule k r) (iteratedEnc roundEnc keySchedule r k x)

/-- Zero rounds of an iterated block cipher is the identity. -/
@[simp] theorem iteratedEnc_zero {n m m_r : ℕ}
    (roundEnc : BitString m_r → BitString n → BitString n)
    (keySchedule : BitString m → ℕ → BitString m_r) (k : BitString m) (x : BitString n) :
    iteratedEnc roundEnc keySchedule 0 k x = x := by
  rfl

/-- Appending one round applies `roundEnc` with the next round key. -/
@[simp] theorem iteratedEnc_succ {n m m_r : ℕ}
    (roundEnc : BitString m_r → BitString n → BitString n)
    (keySchedule : BitString m → ℕ → BitString m_r) (r : ℕ) (k : BitString m)
    (x : BitString n) :
    iteratedEnc roundEnc keySchedule (r + 1) k x =
      roundEnc (keySchedule k r) (iteratedEnc roundEnc keySchedule r k x) := by
  rfl

/-- Splitting an `(t₁ + t₂)`-round iterated cipher into `t₁` rounds followed by `t₂` rounds
(using the shifted key schedule for the second half). -/
theorem iteratedEnc_add {n m m_r : ℕ} (roundEnc : BitString m_r → BitString n → BitString n)
    (keySchedule : BitString m → ℕ → BitString m_r) (t₁ t₂ : ℕ) (k : BitString m)
    (x : BitString n) :
    iteratedEnc roundEnc keySchedule (t₁ + t₂) k x =
      iteratedEnc roundEnc (fun k' i ↦ keySchedule k' (t₁ + i)) t₂ k
        (iteratedEnc roundEnc keySchedule t₁ k x) := by
  induction t₂ with
  | zero => rfl
  | succ t₂ ih =>
    rw [← Nat.add_assoc, iteratedEnc_succ, iteratedEnc_succ, ih]

/-- The `j`-th component function `Enc^t[j] : 𝔽₂^{n+m} → 𝔽₂` of a keyed cipher
`E : 𝔽₂^m → 𝔽₂^n → 𝔽₂^n`, taking plaintext and key jointly as `(x, k) ∈ 𝔽₂^{n+m}`. -/
def cipherComponent {n m : ℕ} (E : BitString m → BitString n → BitString n) (j : Fin n) :
    BooleanFunction (n + m) :=
  fun z ↦ E (sndBits z) (fstBits z) j

/-- Evaluating `cipherComponent E j` on an arbitrary `(n + m)`-bit string. -/
theorem cipherComponent_apply {n m : ℕ} (E : BitString m → BitString n → BitString n)
    (j : Fin n) (z : BitString (n + m)) :
    cipherComponent E j z = E (sndBits z) (fstBits z) j := by
  rfl

/-- Evaluating `cipherComponent E j` on an appended plaintext-key pair `(x ‖ k)`. -/
@[simp] theorem cipherComponent_append {n m : ℕ} (E : BitString m → BitString n → BitString n)
    (j : Fin n) (x : BitString n) (k : BitString m) :
    cipherComponent E j (Fin.append x k) = E k x j := by
  simp [cipherComponent]

/-! ### Differential Probabilities and Complete Differentials (`main.tex:130-151`) -/

/-- The probability of a differential `(Δx, Δy)` for a multi-output Boolean function
`f : 𝔽₂^u → 𝔽₂^v`: `2^{-u} |{x ∈ 𝔽₂^u | f(x ⊕ Δx) ⊕ f(x) = Δy}|`. -/
noncomputable def diffProb {u v : ℕ} (f : BooleanMap u v) (Δx : BitString u) (Δy : BitString v) :
    ℝ :=
  (#(Finset.univ.filter fun x : BitString u ↦ f (x + Δx) + f x = Δy) : ℝ) / (2 ^ u : ℝ)

/-- Differential probabilities are nonnegative. -/
theorem diffProb_nonneg {u v : ℕ} (f : BooleanMap u v) (Δx : BitString u) (Δy : BitString v) :
    0 ≤ diffProb f Δx Δy := by
  unfold diffProb
  positivity

/-- Differential probabilities are at most `1`. -/
theorem diffProb_le_one {u v : ℕ} (f : BooleanMap u v) (Δx : BitString u) (Δy : BitString v) :
    diffProb f Δx Δy ≤ 1 := by
  unfold diffProb
  rw [div_le_one (by positivity)]
  have hle : #(Finset.univ.filter fun x : BitString u ↦ f (x + Δx) + f x = Δy) ≤
      Fintype.card (BitString u) := Finset.card_filter_le _ _
  have hcard : Fintype.card (BitString u) = 2 ^ u := BitString.card
  exact_mod_cast hle.trans_eq hcard

/-- The probability of a differential `(Δx, i)` for a single-output Boolean function
`f : 𝔽₂^u → 𝔽₂`: `2^{-u} |{x ∈ 𝔽₂^u | f(x ⊕ Δx) ⊕ f(x) = i}|`. -/
noncomputable def boolDiffProb {u : ℕ} (f : BooleanFunction u) (Δx : BitString u) (i : Bool) : ℝ :=
  (#(Finset.univ.filter fun x : BitString u ↦ (f (x + Δx) ^^ f x) = i) : ℝ) / (2 ^ u : ℝ)

/-- Cardinality-ratio formula for `boolDiffProb`. -/
theorem boolDiffProb_eq_div {u : ℕ} (f : BooleanFunction u) (Δx : BitString u) (i : Bool) :
    boolDiffProb f Δx i =
      (#(Finset.univ.filter fun x : BitString u ↦ (f (x + Δx) ^^ f x) = i) : ℝ) / (2 ^ u : ℝ) := by
  rfl

/-- Single-bit differential probabilities are nonnegative. -/
theorem boolDiffProb_nonneg {u : ℕ} (f : BooleanFunction u) (Δx : BitString u) (i : Bool) :
    0 ≤ boolDiffProb f Δx i := by
  unfold boolDiffProb
  positivity

/-- Single-bit differential probabilities are at most `1`. -/
theorem boolDiffProb_le_one {u : ℕ} (f : BooleanFunction u) (Δx : BitString u) (i : Bool) :
    boolDiffProb f Δx i ≤ 1 := by
  unfold boolDiffProb
  rw [div_le_one (by positivity)]
  have hle : #(Finset.univ.filter fun x : BitString u ↦ (f (x + Δx) ^^ f x) = i) ≤
      Fintype.card (BitString u) := Finset.card_filter_le _ _
  have hcard : Fintype.card (BitString u) = 2 ^ u := BitString.card
  exact_mod_cast hle.trans_eq hcard

/-- The probabilities of output differences `false` (`0`) and `true` (`1`) sum to `1`. -/
theorem boolDiffProb_add_compl {u : ℕ} (f : BooleanFunction u) (Δx : BitString u) :
    boolDiffProb f Δx false + boolDiffProb f Δx true = 1 := by
  unfold boolDiffProb
  rw [← add_div, ← Nat.cast_add]
  have hpart :
      #(Finset.univ.filter fun x : BitString u ↦ (f (x + Δx) ^^ f x) = false) +
      #(Finset.univ.filter fun x : BitString u ↦ (f (x + Δx) ^^ f x) = true) =
      #(Finset.univ : Finset (BitString u)) := by
    have hfilt :
        (Finset.univ.filter fun x : BitString u ↦ (f (x + Δx) ^^ f x) = true) =
        (Finset.univ.filter fun x : BitString u ↦ ¬((f (x + Δx) ^^ f x) = false)) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      cases f (x + Δx) ^^ f x <;> simp
    rw [hfilt, Finset.card_filter_add_card_filter_not]
  rw [hpart, Finset.card_univ, BitString.card]
  have hpos : (2 ^ u : ℝ) ≠ 0 := by positivity
  simp [hpos]

/-- `boolDiffProb f Δx (!i) = 1 - boolDiffProb f Δx i`. -/
theorem boolDiffProb_not {u : ℕ} (f : BooleanFunction u) (Δx : BitString u) (i : Bool) :
    boolDiffProb f Δx (!i) = 1 - boolDiffProb f Δx i := by
  have h := boolDiffProb_add_compl f Δx
  cases i <;> simp only [Bool.not_false, Bool.not_true] <;> linarith

/-- The zero input difference always produces output difference `0` with probability `1`. -/
@[simp] theorem boolDiffProb_zero_false {u : ℕ} (f : BooleanFunction u) :
    boolDiffProb f 0 false = 1 := by
  unfold boolDiffProb
  have hall : (Finset.univ.filter fun x : BitString u ↦ (f (x + 0) ^^ f x) = false) =
      Finset.univ := by
    ext x
    simp
  rw [hall, Finset.card_univ, BitString.card]
  have hpos : (2 ^ u : ℝ) ≠ 0 := by positivity
  simp [hpos]

/-- The zero input difference produces output difference `1` with probability `0`. -/
@[simp] theorem boolDiffProb_zero_true {u : ℕ} (f : BooleanFunction u) :
    boolDiffProb f 0 true = 0 := by
  have h := boolDiffProb_add_compl f 0
  rw [boolDiffProb_zero_false] at h
  linarith

/-- The set `D_f^i = {Δx ∈ 𝔽₂^u | ∀ x, f(x) ⊕ f(x ⊕ Δx) = i}` of `i`-linear structures
(complete differentials with constant output difference `i`), `main.tex:148-149`. -/
def completeDiffSet {u : ℕ} (f : BooleanFunction u) (i : Bool) : Finset (BitString u) :=
  Finset.univ.filter fun Δx ↦ ∀ x : BitString u, (f x ^^ f (x + Δx)) = i

/-- Membership in `completeDiffSet f i`. -/
theorem mem_completeDiffSet {u : ℕ} {f : BooleanFunction u} {i : Bool} {Δx : BitString u} :
    Δx ∈ completeDiffSet f i ↔ ∀ x : BitString u, (f x ^^ f (x + Δx)) = i := by
  simp [completeDiffSet]

/-- The set `D_f = D_f^0 ∪ D_f^1` of all complete differentials of `f`, `main.tex:151`. -/
def completeDiff {u : ℕ} (f : BooleanFunction u) : Finset (BitString u) :=
  completeDiffSet f false ∪ completeDiffSet f true

/-- Membership in `completeDiff f`. -/
theorem mem_completeDiff {u : ℕ} {f : BooleanFunction u} {Δx : BitString u} :
    Δx ∈ completeDiff f ↔ Δx ∈ completeDiffSet f false ∨ Δx ∈ completeDiffSet f true := by
  simp [completeDiff]

/-- The zero vector is always in `D_f^0`. -/
theorem zero_mem_completeDiffSet_false {u : ℕ} (f : BooleanFunction u) :
    (0 : BitString u) ∈ completeDiffSet f false := by
  rw [mem_completeDiffSet]
  intro x
  simp

/-- `D_f^0` and `D_f^1` are disjoint. -/
theorem disjoint_completeDiffSet {u : ℕ} (f : BooleanFunction u) :
    Disjoint (completeDiffSet f false) (completeDiffSet f true) := by
  rw [Finset.disjoint_left]
  intro Δx h0 h1
  have hf := (mem_completeDiffSet.mp h0) 0
  have ht := (mem_completeDiffSet.mp h1) 0
  rw [hf] at ht
  exact Bool.false_ne_true ht

/-- `Δx ∈ D_f^i` if and only if `(Δx, i)` is a `1`-probability differential of `f`
(`main.tex:151`). -/
theorem mem_completeDiffSet_iff_boolDiffProb_eq_one {u : ℕ} {f : BooleanFunction u} {i : Bool}
    {Δx : BitString u} :
    Δx ∈ completeDiffSet f i ↔ boolDiffProb f Δx i = 1 := by
  have hpos : (2 ^ u : ℝ) ≠ 0 := by positivity
  rw [mem_completeDiffSet, boolDiffProb, div_eq_one_iff_eq hpos]
  have hcard : (Fintype.card (BitString u) : ℝ) = (2 ^ u : ℝ) := by
    exact_mod_cast BitString.card (n := u)
  rw [← hcard, Nat.cast_inj, Finset.card_eq_iff_eq_univ, Finset.filter_eq_self]
  constructor
  · intro h x _
    rw [Bool.xor_comm]
    exact h x
  · intro h x
    rw [Bool.xor_comm]
    exact h x (Finset.mem_univ x)

/-- If `Δx ∉ D_f^i`, then `boolDiffProb f Δx i < 1`. -/
theorem boolDiffProb_lt_one_of_notMem_completeDiffSet {u : ℕ} {f : BooleanFunction u} {i : Bool}
    {Δx : BitString u} (hΔ : Δx ∉ completeDiffSet f i) :
    boolDiffProb f Δx i < 1 :=
  lt_of_le_of_ne (boolDiffProb_le_one f Δx i)
    (fun heq ↦ hΔ (mem_completeDiffSet_iff_boolDiffProb_eq_one.mpr heq))

/-- If `Δx ∈ D_f^(!i)`, then `boolDiffProb f Δx i = 0`. -/
theorem boolDiffProb_eq_zero_of_mem_completeDiffSet_not {u : ℕ} {f : BooleanFunction u} {i : Bool}
    {Δx : BitString u} (hΔ : Δx ∈ completeDiffSet f (!i)) :
    boolDiffProb f Δx i = 0 := by
  have h1 := mem_completeDiffSet_iff_boolDiffProb_eq_one.mp hΔ
  have hnot := boolDiffProb_not f Δx i
  linarith

/-- The parameter `γ_f = max_{Δx ∉ D_f} max_{i ∈ {0, 1}} Pr_x[Δx →_f i]` (`main.tex:241-243`),
defined to be `0` when `D_f = 𝔽₂^u` (every input difference is complete, i.e. `f` is affine). -/
noncomputable def maxNonCompleteDiffProb {u : ℕ} (f : BooleanFunction u) : ℝ :=
  if h : (Finset.univ \ completeDiff f).Nonempty then
    (Finset.univ \ completeDiff f).sup' h fun Δx ↦
      max (boolDiffProb f Δx false) (boolDiffProb f Δx true)
  else 0

/-- `γ_f` is nonnegative. -/
theorem maxNonCompleteDiffProb_nonneg {u : ℕ} (f : BooleanFunction u) :
    0 ≤ maxNonCompleteDiffProb f := by
  unfold maxNonCompleteDiffProb
  split_ifs with h
  · obtain ⟨Δx, hΔx⟩ := h
    have hle : max (boolDiffProb f Δx false) (boolDiffProb f Δx true) ≤
        (Finset.univ \ completeDiff f).sup' ⟨Δx, hΔx⟩ fun y ↦
          max (boolDiffProb f y false) (boolDiffProb f y true) :=
      Finset.le_sup' (f := fun y ↦ max (boolDiffProb f y false) (boolDiffProb f y true)) hΔx
    exact le_trans (le_max_of_le_left (boolDiffProb_nonneg f Δx false)) hle
  · exact le_refl 0

/-- For every `f ∈ 𝒞_{u, 1}`, it holds that `γ_f < 1` (`main.tex:244`). -/
theorem maxNonCompleteDiffProb_lt_one {u : ℕ} (f : BooleanFunction u) :
    maxNonCompleteDiffProb f < 1 := by
  unfold maxNonCompleteDiffProb
  split_ifs with h
  · rw [Finset.sup'_lt_iff]
    intro Δx hΔx
    rw [Finset.mem_sdiff] at hΔx
    have h0 : Δx ∉ completeDiffSet f false := fun hf ↦ hΔx.2 (mem_completeDiff.mpr (Or.inl hf))
    have h1 : Δx ∉ completeDiffSet f true := fun ht ↦ hΔx.2 (mem_completeDiff.mpr (Or.inr ht))
    exact max_lt (boolDiffProb_lt_one_of_notMem_completeDiffSet h0)
      (boolDiffProb_lt_one_of_notMem_completeDiffSet h1)
  · norm_num

/-- Every non-complete differential has probability at most `γ_f`. -/
theorem boolDiffProb_le_maxNonCompleteDiffProb {u : ℕ} (f : BooleanFunction u) {Δx : BitString u}
    (hΔx : Δx ∉ completeDiff f) (i : Bool) :
    boolDiffProb f Δx i ≤ maxNonCompleteDiffProb f := by
  have hmem : Δx ∈ Finset.univ \ completeDiff f := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hΔx⟩
  unfold maxNonCompleteDiffProb
  rw [dite_eq_left ⟨Δx, hmem⟩]
  have hle : max (boolDiffProb f Δx false) (boolDiffProb f Δx true) ≤
      (Finset.univ \ completeDiff f).sup' ⟨Δx, hmem⟩ fun y ↦
        max (boolDiffProb f y false) (boolDiffProb f y true) :=
    Finset.le_sup' (f := fun y ↦ max (boolDiffProb f y false) (boolDiffProb f y true)) hmem
  cases i
  · exact le_trans (le_max_left _ _) hle
  · exact le_trans (le_max_right _ _) hle

/-- Upper bound criterion for `γ_f`: if `0 ≤ c` and every non-complete differential has
probability at most `c`, then `maxNonCompleteDiffProb f ≤ c`. -/
theorem maxNonCompleteDiffProb_le_of_forall {u : ℕ} (f : BooleanFunction u) {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ Δx : BitString u, Δx ∉ completeDiff f → ∀ i : Bool,
      boolDiffProb f Δx i ≤ c) :
    maxNonCompleteDiffProb f ≤ c := by
  unfold maxNonCompleteDiffProb
  split_ifs with hne
  · rw [Finset.sup'_le_iff]
    intro Δx hΔx
    have hnot : Δx ∉ completeDiff f := (Finset.mem_sdiff.mp hΔx).2
    exact max_le (h Δx hnot false) (h Δx hnot true)
  · exact hc

/-- For any `Δx ∉ D_f^i`, `boolDiffProb f Δx i ≤ γ_f` (even if `Δx ∈ D_f^{!i}`, where the
probability is `0 ≤ γ_f`). -/
theorem boolDiffProb_le_maxNonCompleteDiffProb_of_notMem {u : ℕ} (f : BooleanFunction u)
    {Δx : BitString u} {i : Bool} (hΔx : Δx ∉ completeDiffSet f i) :
    boolDiffProb f Δx i ≤ maxNonCompleteDiffProb f := by
  by_cases hD : Δx ∈ completeDiff f
  · rw [mem_completeDiff] at hD
    have hother : Δx ∈ completeDiffSet f (!i) := by
      cases i
      · exact hD.resolve_left hΔx
      · exact hD.resolve_right hΔx
    rw [boolDiffProb_eq_zero_of_mem_completeDiffSet_not hother]
    exact maxNonCompleteDiffProb_nonneg f
  · exact boolDiffProb_le_maxNonCompleteDiffProb f hD i

/-! ### Walsh Transform (`main.tex:196-203`) -/

/-- The support subset of `Fin n` corresponding to a bit string `u : BitString n`. -/
def bitSupport {n : ℕ} (u : BitString n) : Finset (Fin n) :=
  Finset.univ.filter fun i ↦ u i = true

/-- The bijection between bit strings `BitString n` and subsets `Finset (Fin n)`. -/
def bitSupportEquiv (n : ℕ) : BitString n ≃ Finset (Fin n) where
  toFun := bitSupport
  invFun S i := decide (i ∈ S)
  left_inv u := by
    ext i
    simp [bitSupport]
  right_inv S := by
    ext i
    simp [bitSupport]

/-- The Walsh transform `S_f(u) = 2^{-n} ∑_{x ∈ 𝔽₂^n} (-1)^{f(x) + u · x}` of a Boolean function
`f ∈ 𝒞_{n, 1}` (`main.tex:199`), defined via `Cslib.BitString.fourierCoeff`. -/
noncomputable def walshTransform {n : ℕ} (f : BooleanFunction n) (u : BitString n) : ℝ :=
  fourierCoeff (fun x ↦ signVal (f x)) (bitSupport u)

/-- Explicit sum formula for the Walsh transform matching `main.tex:199`. -/
theorem walshTransform_eq_sum {n : ℕ} (f : BooleanFunction n) (u : BitString n) :
    walshTransform f u =
      (∑ x : BitString n, (-1 : ℝ) ^ ((f x).toNat + (u ⬝ᵥ x).toNat)) / (2 ^ n : ℝ) := by
  rw [walshTransform, fourierCoeff_eq_sum, Fintype.card_fin]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [chi_eq_neg_one_pow_parityOn, signVal_eq_neg_one_pow, ← pow_add,
    dotProduct_comm u x, dotProduct_eq_parityOn x u]
  rfl

/-- Equivalent `signVal` form of the Walsh transform. -/
theorem walshTransform_eq_sum_signVal {n : ℕ} (f : BooleanFunction n) (u : BitString n) :
    walshTransform f u =
      (∑ x : BitString n, signVal (f x) * signVal (u ⬝ᵥ x)) / (2 ^ n : ℝ) := by
  rw [walshTransform_eq_sum]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [signVal_eq_neg_one_pow, signVal_eq_neg_one_pow, ← pow_add]

/-- Parseval's identity for the Walsh transform: `∑_u S_f(u)^2 = 1` (`main.tex:203`). -/
theorem sum_walshTransform_sq {n : ℕ} (f : BooleanFunction n) :
    ∑ u : BitString n, walshTransform f u ^ 2 = 1 := by
  have h := sum_fourierCoeff_sq_signVal f
  rw [← (bitSupportEquiv n).sum_comp] at h
  exact h

/-- Walsh transform of a linear function `f(x) = s · x` (`main.tex:189-192`). -/
theorem walshTransform_linear {n : ℕ} (s u : BitString n) :
    walshTransform (fun x ↦ s ⬝ᵥ x) u = if u = s then 1 else 0 := by
  have hlin : (fun x : BitString n ↦ signVal (s ⬝ᵥ x)) =
      (fun x : BitString n ↦ signVal (parityOn (bitSupport s) x)) := by
    funext x
    rw [dotProduct_comm s x, dotProduct_eq_parityOn x s]
    rfl
  rw [walshTransform, hlin, fourierCoeff_signVal_parityOn]
  have heq : (bitSupport u = bitSupport s) ↔ u = s :=
    (bitSupportEquiv n).injective.eq_iff
  simp [heq]

/-- The average differential sign equals `2 * boolDiffProb f Δx false - 1`. -/
theorem expect_signVal_diff_eq_two_mul_boolDiffProb_sub_one {u : ℕ} (f : BooleanFunction u)
    (Δx : BitString u) :
    (∑ x : BitString u, signVal (f (x + Δx) ^^ f x)) / (2 ^ u : ℝ) =
      2 * boolDiffProb f Δx false - 1 := by
  have hsplit :
      (∑ x : BitString u, signVal (f (x + Δx) ^^ f x)) =
        (#(Finset.univ.filter fun x : BitString u ↦ (f (x + Δx) ^^ f x) = false) : ℝ) -
        (#(Finset.univ.filter fun x : BitString u ↦ (f (x + Δx) ^^ f x) = true) : ℝ) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun x : BitString u ↦ (f (x + Δx) ^^ f x) = false)]
    have h0 :
        ∑ x ∈ Finset.univ.filter (fun x : BitString u ↦ (f (x + Δx) ^^ f x) = false),
          signVal (f (x + Δx) ^^ f x) =
        (#(Finset.univ.filter fun x : BitString u ↦ (f (x + Δx) ^^ f x) = false) : ℝ) := by
      calc ∑ x ∈ Finset.univ.filter (fun x : BitString u ↦ (f (x + Δx) ^^ f x) = false),
            signVal (f (x + Δx) ^^ f x)
          = ∑ _x ∈ Finset.univ.filter (fun x : BitString u ↦ (f (x + Δx) ^^ f x) = false),
              (1 : ℝ) :=
            Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]; rfl
        _ = _ := by simp
    have hfilt :
        (Finset.univ.filter fun x : BitString u ↦ ¬(f (x + Δx) ^^ f x) = false) =
        (Finset.univ.filter fun x : BitString u ↦ (f (x + Δx) ^^ f x) = true) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      cases f (x + Δx) ^^ f x <;> simp
    have h1 :
        ∑ x ∈ Finset.univ.filter (fun x : BitString u ↦ ¬(f (x + Δx) ^^ f x) = false),
          signVal (f (x + Δx) ^^ f x) =
        -(#(Finset.univ.filter fun x : BitString u ↦ (f (x + Δx) ^^ f x) = true) : ℝ) := by
      rw [hfilt]
      calc ∑ x ∈ Finset.univ.filter (fun x : BitString u ↦ (f (x + Δx) ^^ f x) = true),
            signVal (f (x + Δx) ^^ f x)
          = ∑ _x ∈ Finset.univ.filter (fun x : BitString u ↦ (f (x + Δx) ^^ f x) = true),
              (-1 : ℝ) :=
            Finset.sum_congr rfl fun x hx ↦ by rw [(Finset.mem_filter.mp hx).2]; rfl
        _ = _ := by simp
    rw [h0, h1, sub_eq_add_neg]
  rw [hsplit, sub_div]
  have htot := boolDiffProb_add_compl f Δx
  unfold boolDiffProb at htot ⊢
  linarith

/-- Autocorrelation–Walsh identity: the expected sign `𝔼_x[(-1)^{f(x ⊕ Δx) ⊕ f(x)}]` equals
`∑_u (-1)^{Δx · u} S_f(u)^2`. -/
theorem expect_signVal_diff_eq_sum_walshTransform_sq {n : ℕ} (f : BooleanFunction n)
    (Δx : BitString n) :
    (∑ x : BitString n, signVal (f (x + Δx) ^^ f x)) / (2 ^ n : ℝ) =
      ∑ u : BitString n, signVal (Δx ⬝ᵥ u) * walshTransform f u ^ 2 := by
  have h1 : (∑ x : BitString n, signVal (f (x + Δx) ^^ f x)) / (2 ^ n : ℝ) =
      Finset.expect Finset.univ (fun x : BitString n ↦ signVal (f (x + Δx)) * signVal (f x)) := by
    rw [Finset.expect_eq_sum_div_card, Finset.card_univ, BitString.card, Nat.cast_pow,
      Nat.cast_ofNat]
    congr 1
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [signVal_xor]
  rw [h1, expect_mul_eq_sum_fourierCoeff_mul]
  rw [← (bitSupportEquiv n).sum_comp]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  change fourierCoeff (fun x ↦ signVal (f (x + Δx))) (bitSupport u) *
      fourierCoeff (fun x ↦ signVal (f x)) (bitSupport u) =
    signVal (Δx ⬝ᵥ u) * walshTransform f u ^ 2
  rw [fourierCoeff_comp_add (fun x ↦ signVal (f x)) Δx (bitSupport u),
    chi_eq_signVal_parityOn, walshTransform]
  have hpar : parityOn (bitSupport u) Δx = Δx ⬝ᵥ u := (dotProduct_eq_parityOn Δx u).symm
  rw [hpar]
  ring

/-! ### Truncated Differentials (`main.tex:264-280`) -/

/-- A truncated difference over `{*, 0, 1}ⁿ`, represented as `PartialAssignment (Fin n)`:
`none` denotes an unpredicted bit `*`, and `some b` denotes a predicted bit `b ∈ 𝔽₂`. -/
abbrev TruncatedDiff (n : ℕ) : Type :=
  PartialAssignment (Fin n)

/-- Embed a complete difference `a ∈ 𝔽₂^n` as a truncated difference with all `n` bits predicted. -/
def ofComplete {n : ℕ} (a : BitString n) : TruncatedDiff n :=
  fun i ↦ some (a i)

/-- Coordinate evaluation of `ofComplete`. -/
@[simp] theorem ofComplete_apply {n : ℕ} (a : BitString n) (i : Fin n) :
    ofComplete a i = some (a i) := by
  rfl

/-- Every coordinate is predicted in `ofComplete a`. -/
@[simp] theorem support_ofComplete {n : ℕ} (a : BitString n) :
    (ofComplete a).support = Finset.univ := by
  ext i
  simp [ofComplete_apply]

/-- A complete difference `x` agrees with `ofComplete a` if and only if `x = a`. -/
@[simp] theorem agrees_ofComplete_iff {n : ℕ} (a x : BitString n) :
    (ofComplete a).Agrees x ↔ x = a := by
  constructor
  · intro h
    funext i
    exact h i (a i) rfl
  · rintro rfl i b h
    simp only [ofComplete, Option.some.injEq] at h
    exact h

/-- The set `Ω_{Δ̄x}` of complete differences matching a truncated difference `ρ`
(`main.tex:268-272`). -/
def matchingSet {n : ℕ} (ρ : TruncatedDiff n) : Finset (BitString n) :=
  Finset.univ.filter fun x ↦ ρ.Agrees x

/-- Membership in `matchingSet ρ`. -/
theorem mem_matchingSet {n : ℕ} {ρ : TruncatedDiff n} {x : BitString n} :
    x ∈ matchingSet ρ ↔ ρ.Agrees x := by
  simp [matchingSet]

/-- The matching set of `ofComplete a` is `{a}`. -/
@[simp] theorem matchingSet_ofComplete {n : ℕ} (a : BitString n) :
    matchingSet (ofComplete a) = {a} := by
  ext x
  simp [mem_matchingSet]

/-- The number of predicted (non-`*`) bits in a truncated difference `ρ`. -/
def predictedCount {n : ℕ} (ρ : TruncatedDiff n) : ℕ :=
  #ρ.support

/-- Semantic characterization of `predictedCount`. -/
theorem predictedCount_eq_card_support {n : ℕ} (ρ : TruncatedDiff n) :
    predictedCount ρ = #ρ.support := by
  rfl

/-- The number of predicted bits is at most `n`. -/
theorem predictedCount_le {n : ℕ} (ρ : TruncatedDiff n) : predictedCount ρ ≤ n := by
  simpa [predictedCount] using Finset.card_le_univ ρ.support

/-- The number of unpredicted (`*`) bits plus the number of predicted bits equals `n`. -/
theorem card_free_add_predictedCount {n : ℕ} (ρ : TruncatedDiff n) :
    #ρ.free + predictedCount ρ = n := by
  rw [predictedCount, ← PartialAssignment.compl_free, Finset.card_add_card_compl, Fintype.card_fin]

/-- A truncated difference with `d` predicted bits matches exactly `2^{n - d}` complete
differences (`main.tex:363`). -/
theorem card_matchingSet {n : ℕ} (ρ : TruncatedDiff n) :
    #(matchingSet ρ) = 2 ^ (n - predictedCount ρ) := by
  have hsub : #ρ.free = n - predictedCount ρ := by
    have h := card_free_add_predictedCount ρ
    omega
  rw [← hsub, ← PartialAssignment.card_filter_outside_eq ρ]
  congr 1
  ext z
  simp only [matchingSet, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hz
    funext i
    by_cases hi : i ∈ ρ.free
    · rw [PartialAssignment.mem_free.mp hi]
      simp [PartialAssignment.outside, hi]
    · obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp fun h' ↦
        hi (PartialAssignment.mem_free.mpr h')
      rw [hb]
      simp [PartialAssignment.outside, hi, hz i b hb]
  · intro hz i b hi
    have hnotfree : i ∉ ρ.free := by
      simp [PartialAssignment.mem_free, hi]
    have hi' := congrFun hz i
    simp only [PartialAssignment.outside, hnotfree, ↓reduceIte, hi, Option.some.injEq] at hi'
    exact hi'

/-- The matching set of any truncated difference is nonempty. -/
theorem card_matchingSet_pos {n : ℕ} (ρ : TruncatedDiff n) : 0 < #(matchingSet ρ) := by
  rw [card_matchingSet]
  positivity

/-- The general conditional probability `Pr_x[Enc(x ⊕ Δx) ⊕ Enc(x) ~ Δ̄y | Δx ~ Δ̄x]` of a
truncated differential `(Δ̄x, Δ̄y)` (`main.tex:276-279`). -/
noncomputable def truncDiffProb {n : ℕ} (E : BitString n → BitString n)
    (Δx Δy : TruncatedDiff n) : ℝ :=
  (#(Finset.univ.filter fun p : BitString n × BitString n ↦
    Δx.Agrees p.2 ∧ Δy.Agrees (E (p.1 + p.2) + E p.1)) : ℝ) /
    ((2 ^ n : ℝ) * (#(matchingSet Δx) : ℝ))

/-- The probability `2^{-n} |{x ∈ 𝔽₂^n | E(x ⊕ a) ⊕ E(x) ~ b}|` of a truncated differential
`(a, b)` with a complete input difference `a ∈ 𝔽₂^n` and truncated output difference `b`
(`main.tex:374`). -/
noncomputable def exactTruncDiffProb {n : ℕ} (E : BitString n → BitString n)
    (a : BitString n) (b : TruncatedDiff n) : ℝ :=
  (#(Finset.univ.filter fun x : BitString n ↦ b.Agrees (E (x + a) + E x)) : ℝ) / (2 ^ n : ℝ)

/-- Cardinality-ratio formula for `exactTruncDiffProb`. -/
theorem exactTruncDiffProb_eq_div {n : ℕ} (E : BitString n → BitString n)
    (a : BitString n) (b : TruncatedDiff n) :
    exactTruncDiffProb E a b =
      (#(Finset.univ.filter fun x : BitString n ↦ b.Agrees (E (x + a) + E x)) : ℝ) /
        (2 ^ n : ℝ) := by
  rfl

/-- `exactTruncDiffProb` is nonnegative. -/
theorem exactTruncDiffProb_nonneg {n : ℕ} (E : BitString n → BitString n)
    (a : BitString n) (b : TruncatedDiff n) :
    0 ≤ exactTruncDiffProb E a b := by
  unfold exactTruncDiffProb
  positivity

/-- `exactTruncDiffProb` is at most `1`. -/
theorem exactTruncDiffProb_le_one {n : ℕ} (E : BitString n → BitString n)
    (a : BitString n) (b : TruncatedDiff n) :
    exactTruncDiffProb E a b ≤ 1 := by
  unfold exactTruncDiffProb
  rw [div_le_one (by positivity)]
  have hle : #(Finset.univ.filter fun x : BitString n ↦ b.Agrees (E (x + a) + E x)) ≤
      Fintype.card (BitString n) := Finset.card_filter_le _ _
  have hcard : Fintype.card (BitString n) = 2 ^ n := BitString.card
  exact_mod_cast hle.trans_eq hcard

/-- When the input difference is completely determined (`ofComplete a`), `truncDiffProb` agrees
with `exactTruncDiffProb`. -/
theorem truncDiffProb_ofComplete {n : ℕ} (E : BitString n → BitString n)
    (a : BitString n) (b : TruncatedDiff n) :
    truncDiffProb E (ofComplete a) b = exactTruncDiffProb E a b := by
  unfold truncDiffProb exactTruncDiffProb
  rw [matchingSet_ofComplete, Finset.card_singleton, Nat.cast_one, mul_one]
  congr 2
  refine Finset.card_bij (fun p _ ↦ p.1) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, agrees_ofComplete_iff] at hp ⊢
    simpa [hp.1] using hp.2
  · intro p₁ hp₁ p₂ hp₂ heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, agrees_ofComplete_iff] at hp₁ hp₂
    exact Prod.ext heq (hp₁.1.trans hp₂.1.symm)
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    exact ⟨(x, a), by simp [hx], rfl⟩

end Papers.arxiv_2407_15126
