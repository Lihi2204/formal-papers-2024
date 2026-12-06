module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qian Feng, Zhihua Xia, Zhifeng Xu, Jiasi
   Weng, Jian Weng, "OPAF: Optimized Secure Two-Party Computation Protocols for Nonlinear
   Activation Functions in Recurrent Neural Network", arXiv:2403.00239,
   https://arxiv.org/abs/2403.00239. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Protocols.SecretSharing.AccessStructure.Additive
public import CslibFrontier.Languages.Probabilistic.Sharing
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fixed-Point Arithmetic and 2-out-of-2 Secret Sharing (OPAF §3)

This module formalizes Section 3 of Feng, Xia, Xu, Weng, and Weng,
*OPAF: Optimized Secure Two-Party Computation Protocols for Nonlinear Activation Functions in
Recurrent Neural Network* (`arXiv:2403.00239`), covering fixed-point representation (§3.1,
Eqs. 1–4), ULP precision metrics (§3.2), and 2-out-of-2 additive and Boolean secret sharing over
power-of-two rings (§3.3, Eqs. 5–7), together with the core signed-reconstruction identity
(§4.1, Eq. 9) and exact local doubling/rescaling lemmas used by the sigmoid and tanh protocols.

All declarations live in `namespace Papers.arxiv_2403_00239` and reuse `ZMod`, `Int.floor`,
`Cslib.Crypto.Protocols.SecretSharing.additiveUniformAccessScheme`, and
`Cslib.ProbComp.sampleAdditiveShares` under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2403_00239.fix`, `msb`, `sfp`, `rev`: fixed-point encoding `Fix(x_f, s)`,
  most-significant bit `msb(x)`, signed fixed-point integer `sfp(x)`, and reverse map `rev(x)`
  (`main.tex:245-280`, Eqs. `equ:Fix`, `equ:msb`, `equ:sfp`, `equ:rev`).
* `Papers.arxiv_2403_00239.ulpDist`, `ulpIntError`: real and integer ULP error metrics
  (`main.tex:284-286`).
* `Papers.arxiv_2403_00239.wrap`, `reconstAdd`, `reconstBool`: additive wrap indicator and
  additive/Boolean 2-out-of-2 reconstruction (`main.tex:291-317`, Eqs. `equ:msb`, `equ:Reconst`,
  `equ:Reconstb`).
* `Papers.arxiv_2403_00239.additiveSharingScheme`, `booleanSharingScheme`: 2-out-of-2 additive
  and Boolean sharing schemes instantiated from
  `Cslib.Crypto.Protocols.SecretSharing.additiveUniformAccessScheme`.
* `Papers.arxiv_2403_00239.liftDouble`: zero-overflow local doubling from `ZMod (2 ^ l)` to
  `ZMod (2 ^ (l + 1))`.

## Main results

* `Papers.arxiv_2403_00239.reconstAdd_val_eq`: exact integer reconstruction identity
  `x = [x]_1 + [x]_2 - wrap([x]_1, [x]_2) * L` (`main.tex:300-307`, Eq. `equ:Reconst`).
* `Papers.arxiv_2403_00239.rev_reconstAdd_eq`: signed real reconstruction from additive shares
  `rev(x) = ([x]_1 + [x]_2 - wrap * L - msb * L) / 2^s` (`main.tex:377-384`, Eq. `equ:rev1`).
* `Papers.arxiv_2403_00239.additiveSharingScheme_correct`,
  `additiveSharingScheme_private`, `booleanSharingScheme_correct`,
  `booleanSharingScheme_private`: correctness and perfect privacy of 2-out-of-2 additive and
  Boolean sharing.
* `Papers.arxiv_2403_00239.sfp_liftDouble`, `rev_liftDouble`, `rev_two_mul_same_ring`,
  `rev_two_mul_sub_fix_one`: exact fixed-point doubling and output rescaling identities.
-/

public section

namespace Papers.arxiv_2403_00239

open Cslib Cslib.Crypto.Protocols.SecretSharing Cslib.Probability

/-! ### Section 3.1: Fixed-Point Representation -/

/-- Fixed-point encoding `Fix(x_f, s) = ⌊x_f * 2^s⌋ mod 2^l` in `ZMod (2 ^ l)`
(`main.tex:245-251`, Eq. `equ:Fix`). -/
noncomputable def fix (l : ℕ) (x : ℝ) (s : ℤ) : ZMod (2 ^ l) :=
  ((⌊x * (2 : ℝ) ^ s⌋ : ℤ) : ZMod (2 ^ l))

/-- Most-significant bit `msb(x) = 1{x ≥ 2^(l - 1)}` for an `l`-bit fixed-point value `x`
(`main.tex:255-260`, Eq. `equ:msb`). -/
def msb {l : ℕ} (x : ZMod (2 ^ l)) : ZMod 2 :=
  if 2 ^ (l - 1) ≤ x.val then 1 else 0

/-- Signed fixed-point integer `sfp(x) = x - msb(x) * 2^l` (`main.tex:264-269`, Eq. `equ:sfp`). -/
def sfp {l : ℕ} (x : ZMod (2 ^ l)) : ℤ :=
  (x.val : ℤ) - ((msb x).val : ℤ) * (2 ^ l : ℤ)

/-- Reverse map `rev(x) = sfp(x) / 2^s` from fixed-point representation back to `ℝ`
(`main.tex:274-280`, Eq. `equ:rev`). -/
noncomputable def rev {l : ℕ} (x : ZMod (2 ^ l)) (s : ℤ) : ℝ :=
  (sfp x : ℝ) / (2 : ℝ) ^ s

/-- Semantic characterization of `fix`: `fix l x s = (⌊x * 2^s⌋ : ZMod (2 ^ l))`. -/
theorem fix_eq_intCast (l : ℕ) (x : ℝ) (s : ℤ) :
    fix l x s = ((⌊x * (2 : ℝ) ^ s⌋ : ℤ) : ZMod (2 ^ l)) := by rfl

/-- Semantic characterization of `rev`: `rev x s = sfp x / 2^s`. -/
theorem rev_eq_sfp_div {l : ℕ} (x : ZMod (2 ^ l)) (s : ℤ) :
    rev x s = (sfp x : ℝ) / (2 : ℝ) ^ s := by rfl

/-! ### Section 3.2: ULP Error Metrics -/

/-- Continuous ULP distance `|r * 2^s - sfp(res)|` between an exact real value `r` and a
fixed-point output `res` at scale `s` (`main.tex:284-286`). -/
noncomputable def ulpDist {l : ℕ} (r : ℝ) (res : ZMod (2 ^ l)) (s : ℤ) : ℝ :=
  |r * (2 : ℝ) ^ s - (sfp res : ℝ)|

/-- Integer ULP error `|⌊r * 2^s⌋ - sfp(res)|` counting the number of scale-`s` fixed-point steps
between `⌊r * 2^s⌋` and `sfp(res)` (`main.tex:284-286`). -/
noncomputable def ulpIntError {l : ℕ} (r : ℝ) (res : ZMod (2 ^ l)) (s : ℤ) : ℕ :=
  Int.natAbs (⌊r * (2 : ℝ) ^ s⌋ - sfp res)

/-- Semantic characterization of `ulpIntError`:
`ulpIntError r res s = Int.natAbs (⌊r * 2^s⌋ - sfp res)`. -/
theorem ulpIntError_eq {l : ℕ} (r : ℝ) (res : ZMod (2 ^ l)) (s : ℤ) :
    ulpIntError r res s = Int.natAbs (⌊r * (2 : ℝ) ^ s⌋ - sfp res) := by rfl

/-! ### Section 3.3: 2-out-of-2 Additive and Boolean Secret Sharing -/

/-- Wrap indicator `wrap([x]_1, [x]_2, 2^l) = 1{[x]_1 + [x]_2 ≥ 2^l}`
(`main.tex:291-296`, Eq. `equ:msb`). -/
def wrap {l : ℕ} (x₁ x₂ : ZMod (2 ^ l)) : ZMod 2 :=
  if 2 ^ l ≤ x₁.val + x₂.val then 1 else 0

/-- Additive 2-out-of-2 secret-sharing reconstruction `Reconst([x]_1, [x]_2) = [x]_1 + [x]_2 mod L`
(`main.tex:300-307`, Eq. `equ:Reconst`). -/
def reconstAdd {l : ℕ} (x₁ x₂ : ZMod (2 ^ l)) : ZMod (2 ^ l) :=
  x₁ + x₂

/-- Boolean 2-out-of-2 secret-sharing reconstruction `Reconst(⟨x⟩_1, ⟨x⟩_2) = ⟨x⟩_1 ⊕ ⟨x⟩_2`
modeled in `ZMod 2` (`main.tex:311-317`, Eq. `equ:Reconstb`). -/
def reconstBool (b₁ b₂ : ZMod 2) : ZMod 2 :=
  b₁ + b₂

/-- Semantic characterization of `reconstAdd`: additive reconstruction is ring addition in
`ZMod (2 ^ l)`. -/
theorem reconstAdd_eq_add {l : ℕ} (x₁ x₂ : ZMod (2 ^ l)) :
    reconstAdd x₁ x₂ = x₁ + x₂ := by rfl

/-- Semantic characterization of `reconstBool`: Boolean reconstruction is XOR (`+` in `ZMod 2`). -/
theorem reconstBool_eq_add (b₁ b₂ : ZMod 2) :
    reconstBool b₁ b₂ = b₁ + b₂ := by rfl

/-- 2-out-of-2 additive secret sharing over `ZMod (2 ^ l)` instantiated from
`Cslib.Crypto.Protocols.SecretSharing.additiveUniformAccessScheme` (`main.tex:287-307`). -/
noncomputable abbrev additiveSharingScheme (l : ℕ) :
    AccessScheme (ZMod (2 ^ l)) (Fin 1 → ZMod (2 ^ l)) (Fin 2) (fun _ => ZMod (2 ^ l)) :=
  additiveUniformAccessScheme 1 (ZMod (2 ^ l))

/-- 2-out-of-2 Boolean secret sharing over `ZMod 2` instantiated from
`Cslib.Crypto.Protocols.SecretSharing.additiveUniformAccessScheme` (`main.tex:309-317`). -/
noncomputable abbrev booleanSharingScheme :
    AccessScheme (ZMod 2) (Fin 1 → ZMod 2) (Fin 2) (fun _ => ZMod 2) :=
  additiveUniformAccessScheme 1 (ZMod 2)

/-- Correctness of 2-out-of-2 additive sharing over `ZMod (2 ^ l)`: the two shares sum to the
secret (`main.tex:300-307`, Eq. `equ:Reconst`). -/
theorem additiveSharingScheme_correct (l : ℕ) (r : Fin 1 → ZMod (2 ^ l)) (x : ZMod (2 ^ l)) :
    reconstAdd ((additiveSharingScheme l).share r x 0) ((additiveSharingScheme l).share r x 1) =
      x := by
  have h := additiveReconstruct_share (m := 1) (G := ZMod (2 ^ l)) r x
    ((additiveAccessStructure_authorized_iff 1 Finset.univ).mpr rfl)
  simpa [reconstAdd, additiveSharingScheme, additiveUniformAccessScheme, additiveAccessScheme,
    AccessScheme.monoSources, additiveReconstruct, Fin.sum_univ_two] using h

/-- Perfect privacy of 2-out-of-2 additive sharing over `ZMod (2 ^ l)`: any unauthorized (proper)
subset of parties sees a uniform view independent of the secret (`main.tex:287-289`). -/
theorem additiveSharingScheme_private (l : ℕ) {s : Finset (Fin 2)} (hs : s ≠ Finset.univ)
    (x : ZMod (2 ^ l)) :
    (additiveSharingScheme l).viewDist (PMF.uniformOfFintype (Fin 1 → ZMod (2 ^ l))) s x =
      PMF.uniformOfFintype ((j : s) → ZMod (2 ^ l)) := by
  apply additiveUniform_viewDist_eq 1 (ZMod (2 ^ l))
  simpa [additiveAccessStructure_authorized_iff] using hs

/-- Correctness of 2-out-of-2 Boolean sharing over `ZMod 2` (`main.tex:311-317`,
Eq. `equ:Reconstb`). -/
theorem booleanSharingScheme_correct (r : Fin 1 → ZMod 2) (b : ZMod 2) :
    reconstBool (booleanSharingScheme.share r b 0) (booleanSharingScheme.share r b 1) = b := by
  have h := additiveReconstruct_share (m := 1) (G := ZMod 2) r b
    ((additiveAccessStructure_authorized_iff 1 Finset.univ).mpr rfl)
  simpa [reconstBool, booleanSharingScheme, additiveUniformAccessScheme, additiveAccessScheme,
    AccessScheme.monoSources, additiveReconstruct, Fin.sum_univ_two] using h

/-- Perfect privacy of 2-out-of-2 Boolean sharing over `ZMod 2` (`main.tex:309-310`). -/
theorem booleanSharingScheme_private {s : Finset (Fin 2)} (hs : s ≠ Finset.univ) (b : ZMod 2) :
    booleanSharingScheme.viewDist (PMF.uniformOfFintype (Fin 1 → ZMod 2)) s b =
      PMF.uniformOfFintype ((j : s) → ZMod 2) := by
  apply additiveUniform_viewDist_eq 1 (ZMod 2)
  simpa [additiveAccessStructure_authorized_iff] using hs

/-- Two-party `sampleAdditiveShares` produces shares reconstructing to `target` via
`reconstAdd`. -/
theorem reconstAdd_of_mem_support_sampleAdditiveShares {l : ℕ} (target : ZMod (2 ^ l))
    {s : Fin 2 → ZMod (2 ^ l)}
    (hs : s ∈ (ProbComp.eval (ProbComp.sampleAdditiveShares 2 target)).support) :
    reconstAdd (s 0) (s 1) = target := by
  simpa [reconstAdd, Fin.sum_univ_two] using ProbComp.sum_sampleAdditiveShares target hs

/-- Two-party `sampleAdditiveShares` over `ZMod 2` produces Boolean shares reconstructing to
`target` via `reconstBool`. -/
theorem reconstBool_of_mem_support_sampleAdditiveShares (target : ZMod 2)
    {s : Fin 2 → ZMod 2}
    (hs : s ∈ (ProbComp.eval (ProbComp.sampleAdditiveShares 2 target)).support) :
    reconstBool (s 0) (s 1) = target := by
  simpa [reconstBool, Fin.sum_univ_two] using ProbComp.sum_sampleAdditiveShares target hs

/-! ### Semantic API for `msb`, `sfp`, `rev`, `fix`, and `wrap` -/

/-- `msb x = 1` iff `2 ^ (l - 1) ≤ x.val`. -/
theorem msb_eq_one_iff {l : ℕ} (x : ZMod (2 ^ l)) : msb x = 1 ↔ 2 ^ (l - 1) ≤ x.val := by
  unfold msb
  split_ifs with h
  · simp [h]
  · simp [h]

/-- `msb x = 0` iff `x.val < 2 ^ (l - 1)`. -/
theorem msb_eq_zero_iff {l : ℕ} (x : ZMod (2 ^ l)) : msb x = 0 ↔ x.val < 2 ^ (l - 1) := by
  unfold msb
  split_ifs with h
  · constructor
    · intro h10
      exact absurd h10 (by decide)
    · intro hlt
      omega
  · simp [Nat.lt_of_not_ge h]

/-- `msb x` is either `0` or `1`. -/
theorem msb_eq_zero_or_one {l : ℕ} (x : ZMod (2 ^ l)) : msb x = 0 ∨ msb x = 1 := by
  unfold msb
  split_ifs <;> simp

/-- `msb 0 = 0`. -/
@[simp] theorem msb_zero (l : ℕ) : msb (0 : ZMod (2 ^ l)) = 0 := by
  rw [msb_eq_zero_iff, ZMod.val_zero]
  positivity

/-- Natural value of `msb x`: `1` if `2 ^ (l - 1) ≤ x.val` and `0` otherwise. -/
theorem msb_val_eq {l : ℕ} (x : ZMod (2 ^ l)) :
    (msb x).val = if 2 ^ (l - 1) ≤ x.val then 1 else 0 := by
  unfold msb
  split_ifs <;> rfl

/-- When `msb x = 0`, `sfp x = x.val`. -/
theorem sfp_eq_val_of_msb_zero {l : ℕ} {x : ZMod (2 ^ l)} (h : msb x = 0) :
    sfp x = (x.val : ℤ) := by
  simp only [sfp, h, ZMod.val_zero, Nat.cast_zero, zero_mul, sub_zero]

/-- When `msb x = 1`, `sfp x = x.val - 2^l`. -/
theorem sfp_eq_val_sub_of_msb_one {l : ℕ} {x : ZMod (2 ^ l)} (h : msb x = 1) :
    sfp x = (x.val : ℤ) - (2 ^ l : ℤ) := by
  simp only [sfp, h, ZMod.val_one, Nat.cast_one, one_mul]

/-- Range of `sfp x` for `1 ≤ l`: `sfp x ∈ [-2^(l-1), 2^(l-1))`. -/
theorem sfp_bounds {l : ℕ} (hl : 1 ≤ l) (x : ZMod (2 ^ l)) :
    -(2 ^ (l - 1) : ℤ) ≤ sfp x ∧ sfp x < (2 ^ (l - 1) : ℤ) := by
  have hlt : (x.val : ℤ) < (2 : ℤ) ^ l := by exact_mod_cast x.val_lt
  have hpow : (2 : ℤ) ^ l = 2 * (2 : ℤ) ^ (l - 1) := by
    have : l = (l - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ']
  rcases msb_eq_zero_or_one x with h0 | h1
  · have hx : (x.val : ℤ) < (2 : ℤ) ^ (l - 1) := by exact_mod_cast (msb_eq_zero_iff x).mp h0
    rw [sfp_eq_val_of_msb_zero h0]
    constructor <;> omega
  · have hx : (2 : ℤ) ^ (l - 1) ≤ (x.val : ℤ) := by exact_mod_cast (msb_eq_one_iff x).mp h1
    rw [sfp_eq_val_sub_of_msb_one h1]
    constructor <;> omega

/-- `msb x = 1` iff `sfp x < 0`. -/
theorem msb_eq_one_iff_sfp_neg {l : ℕ} (x : ZMod (2 ^ l)) :
    msb x = 1 ↔ sfp x < 0 := by
  have hlt : (x.val : ℤ) < (2 : ℤ) ^ l := by exact_mod_cast x.val_lt
  rcases msb_eq_zero_or_one x with h0 | h1
  · rw [sfp_eq_val_of_msb_zero h0, h0]
    constructor
    · intro h
      exact absurd h (by decide)
    · intro h
      omega
  · rw [sfp_eq_val_sub_of_msb_one h1, h1]
    constructor
    · intro _
      omega
    · intro _
      rfl

/-- `msb x = 0` iff `0 ≤ sfp x`. -/
theorem msb_eq_zero_iff_sfp_nonneg {l : ℕ} (x : ZMod (2 ^ l)) :
    msb x = 0 ↔ 0 ≤ sfp x := by
  rcases msb_eq_zero_or_one x with h0 | h1
  · rw [sfp_eq_val_of_msb_zero h0, h0]
    exact ⟨fun _ => Int.natCast_nonneg _, fun _ => rfl⟩
  · have hlt : (x.val : ℤ) < (2 : ℤ) ^ l := by exact_mod_cast x.val_lt
    rw [sfp_eq_val_sub_of_msb_one h1, h1]
    constructor
    · intro h
      exact absurd h (by decide)
    · intro h
      omega

/-- `msb x = 1` iff `rev x s < 0`. -/
theorem msb_eq_one_iff_rev_neg {l : ℕ} (x : ZMod (2 ^ l)) (s : ℤ) :
    msb x = 1 ↔ rev x s < 0 := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
  rw [msb_eq_one_iff_sfp_neg x, rev, div_neg_iff]
  constructor
  · intro h
    right
    exact ⟨by exact_mod_cast h, hpos⟩
  · rintro (⟨_, hneg⟩ | ⟨hneg, _⟩)
    · linarith
    · exact_mod_cast hneg

/-- `msb x = 0` iff `0 ≤ rev x s`. -/
theorem msb_eq_zero_iff_rev_nonneg {l : ℕ} (x : ZMod (2 ^ l)) (s : ℤ) :
    msb x = 0 ↔ 0 ≤ rev x s := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
  rw [msb_eq_zero_iff_sfp_nonneg x, rev, div_nonneg_iff]
  constructor
  · intro h
    left
    exact ⟨by exact_mod_cast h, le_of_lt hpos⟩
  · rintro (⟨hnn, _⟩ | ⟨_, hnp⟩)
    · exact_mod_cast hnn
    · linarith

/-- Casting `sfp x` back to `ZMod (2 ^ l)` recovers `x`. -/
theorem intCast_sfp {l : ℕ} (x : ZMod (2 ^ l)) : ((sfp x : ℤ) : ZMod (2 ^ l)) = x := by
  unfold sfp
  push_cast
  have hL : ((2 : ZMod (2 ^ l)) ^ l) = 0 := by
    have h := ZMod.natCast_self (2 ^ l)
    push_cast at h
    exact h
  rw [hL, mul_zero, sub_zero, ZMod.natCast_zmod_val]

/-- Round-trip signed integer recovery: if `-(2^(l-1)) ≤ k < 2^(l-1)` (with `1 ≤ l`), then
`sfp (k : ZMod (2 ^ l)) = k`. -/
theorem sfp_intCast_of_bounds {l : ℕ} (hl : 1 ≤ l) {k : ℤ}
    (hlo : -(2 ^ (l - 1) : ℤ) ≤ k) (hhi : k < (2 ^ (l - 1) : ℤ)) :
    sfp (k : ZMod (2 ^ l)) = k := by
  have hpow : (2 : ℤ) ^ l = 2 * (2 : ℤ) ^ (l - 1) := by
    have : l = (l - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ']
  have hval : ((k : ZMod (2 ^ l)).val : ℤ) = k % (2 ^ l : ℤ) := by
    simpa using ZMod.val_intCast k (n := 2 ^ l)
  by_cases hk : 0 ≤ k
  · have hmod : k % (2 ^ l : ℤ) = k := Int.emod_eq_of_lt hk (by omega)
    have hval_eq : ((k : ZMod (2 ^ l)).val : ℤ) = k := by rw [hval, hmod]
    have hmsb : msb (k : ZMod (2 ^ l)) = 0 := by
      rw [msb_eq_zero_iff]
      have : ((k : ZMod (2 ^ l)).val : ℤ) < (2 : ℤ) ^ (l - 1) := by omega
      exact_mod_cast this
    rw [sfp_eq_val_of_msb_zero hmsb, hval_eq]
  · have hmod : k % (2 ^ l : ℤ) = k + (2 ^ l : ℤ) := by
      have h1 : (k + (2 ^ l : ℤ)) % (2 ^ l : ℤ) = k % (2 ^ l : ℤ) := Int.add_emod_right k _
      rw [← h1, Int.emod_eq_of_lt (by omega) (by omega)]
    have hval_eq : ((k : ZMod (2 ^ l)).val : ℤ) = k + (2 ^ l : ℤ) := by rw [hval, hmod]
    have hmsb : msb (k : ZMod (2 ^ l)) = 1 := by
      rw [msb_eq_one_iff]
      have : (2 : ℤ) ^ (l - 1) ≤ ((k : ZMod (2 ^ l)).val : ℤ) := by omega
      exact_mod_cast this
    rw [sfp_eq_val_sub_of_msb_one hmsb, hval_eq]
    ring

/-- Round-trip signed fixed-point recovery for `fix`: if `-(2^(l-1)) ≤ ⌊x * 2^s⌋ < 2^(l-1)`,
then `sfp (fix l x s) = ⌊x * 2^s⌋`. -/
theorem sfp_fix_of_bounds {l : ℕ} (hl : 1 ≤ l) (x : ℝ) (s : ℤ)
    (hlo : -(2 ^ (l - 1) : ℤ) ≤ ⌊x * (2 : ℝ) ^ s⌋)
    (hhi : ⌊x * (2 : ℝ) ^ s⌋ < (2 ^ (l - 1) : ℤ)) :
    sfp (fix l x s) = ⌊x * (2 : ℝ) ^ s⌋ :=
  sfp_intCast_of_bounds hl hlo hhi

/-- Round-trip real recovery for `fix` when `x * 2^s` is in signed range:
`rev (fix l x s) s = ⌊x * 2^s⌋ / 2^s`. -/
theorem rev_fix_of_bounds {l : ℕ} (hl : 1 ≤ l) (x : ℝ) (s : ℤ)
    (hlo : -(2 ^ (l - 1) : ℤ) ≤ ⌊x * (2 : ℝ) ^ s⌋)
    (hhi : ⌊x * (2 : ℝ) ^ s⌋ < (2 ^ (l - 1) : ℤ)) :
    rev (fix l x s) s = (⌊x * (2 : ℝ) ^ s⌋ : ℝ) / (2 : ℝ) ^ s := by
  rw [rev, sfp_fix_of_bounds hl x s hlo hhi]

/-- Exact encoding of `1`: for `s : ℕ`, `fix l 1 (s : ℤ) = (2 ^ s : ZMod (2 ^ l))`. -/
theorem fix_one_eq_pow (l s : ℕ) : fix l 1 (s : ℤ) = ((2 ^ s : ℕ) : ZMod (2 ^ l)) := by
  unfold fix
  have h1 : (1 : ℝ) * (2 : ℝ) ^ (s : ℤ) = ((2 ^ s : ℕ) : ℝ) := by
    simp [zpow_natCast]
  rw [h1, Int.floor_natCast]
  simp

/-- Canonical value of `fix l 1 s` when `s < l`. -/
theorem fix_one_val {l s : ℕ} (hsl : s < l) : (fix l 1 (s : ℤ)).val = 2 ^ s := by
  rw [fix_one_eq_pow, ZMod.val_natCast, Nat.mod_eq_of_lt]
  exact Nat.pow_lt_pow_right (by norm_num) hsl

/-- Signed value of `fix l 1 s` when `s + 2 ≤ l`. -/
theorem sfp_fix_one {l s : ℕ} (hsl : s + 2 ≤ l) : sfp (fix l 1 (s : ℤ)) = (2 ^ s : ℤ) := by
  have hl : 1 ≤ l := by omega
  have hpow : (2 : ℕ) ^ s < 2 ^ (l - 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hval : (fix l 1 (s : ℤ)).val = 2 ^ s := fix_one_val (by omega)
  have hmsb : msb (fix l 1 (s : ℤ)) = 0 := by
    rw [msb_eq_zero_iff, hval]
    exact hpow
  rw [sfp_eq_val_of_msb_zero hmsb, hval]
  norm_cast

/-- Real value of `fix l 1 s` when `s + 2 ≤ l`: `rev (fix l 1 s) s = 1`. -/
theorem rev_fix_one {l s : ℕ} (hsl : s + 2 ≤ l) : rev (fix l 1 (s : ℤ)) (s : ℤ) = 1 := by
  rw [rev, sfp_fix_one hsl]
  have hne : (2 : ℝ) ^ (s : ℤ) ≠ 0 := by positivity
  simp [zpow_natCast, div_self]

/-! ### Exact Wrap and Reconstruction Identities -/

/-- `wrap x₁ x₂ = 1` iff `2 ^ l ≤ x₁.val + x₂.val`. -/
theorem wrap_eq_one_iff {l : ℕ} (x₁ x₂ : ZMod (2 ^ l)) :
    wrap x₁ x₂ = 1 ↔ 2 ^ l ≤ x₁.val + x₂.val := by
  unfold wrap
  split_ifs with h
  · simp [h]
  · simp [h]

/-- `wrap x₁ x₂ = 0` iff `x₁.val + x₂.val < 2 ^ l`. -/
theorem wrap_eq_zero_iff {l : ℕ} (x₁ x₂ : ZMod (2 ^ l)) :
    wrap x₁ x₂ = 0 ↔ x₁.val + x₂.val < 2 ^ l := by
  unfold wrap
  split_ifs with h
  · constructor
    · intro h10
      exact absurd h10 (by decide)
    · intro hlt
      omega
  · simp [Nat.lt_of_not_ge h]

/-- `wrap x₁ x₂` is either `0` or `1`. -/
theorem wrap_eq_zero_or_one {l : ℕ} (x₁ x₂ : ZMod (2 ^ l)) :
    wrap x₁ x₂ = 0 ∨ wrap x₁ x₂ = 1 := by
  unfold wrap
  split_ifs <;> simp

/-- Natural value of `wrap x₁ x₂`: `1` if `2 ^ l ≤ x₁.val + x₂.val` and `0` otherwise. -/
theorem wrap_val_eq {l : ℕ} (x₁ x₂ : ZMod (2 ^ l)) :
    (wrap x₁ x₂).val = if 2 ^ l ≤ x₁.val + x₂.val then 1 else 0 := by
  unfold wrap
  split_ifs <;> rfl

/-- Exact integer reconstruction identity (`main.tex:300-307`, Eq. `equ:Reconst`):
`Reconst([x]_1, [x]_2) = [x]_1 + [x]_2 - wrap([x]_1, [x]_2) * 2^l`. -/
theorem reconstAdd_val_eq {l : ℕ} (x₁ x₂ : ZMod (2 ^ l)) :
    ((reconstAdd x₁ x₂).val : ℤ) =
      (x₁.val : ℤ) + (x₂.val : ℤ) - ((wrap x₁ x₂).val : ℤ) * (2 ^ l : ℤ) := by
  have h1 : x₁.val < 2 ^ l := x₁.val_lt
  have h2 : x₂.val < 2 ^ l := x₂.val_lt
  have hval : (reconstAdd x₁ x₂).val = (x₁.val + x₂.val) % 2 ^ l := ZMod.val_add x₁ x₂
  rw [hval, wrap_val_eq]
  split_ifs with hw
  · have hmod : (x₁.val + x₂.val) % 2 ^ l = x₁.val + x₂.val - 2 ^ l := by
      have hsub : x₁.val + x₂.val = (x₁.val + x₂.val - 2 ^ l) + 2 ^ l := by omega
      conv_lhs => rw [hsub, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hmod, Nat.cast_sub hw]
    push_cast
    ring
  · have hmod : (x₁.val + x₂.val) % 2 ^ l = x₁.val + x₂.val :=
      Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    push_cast
    ring

/-- Signed fixed-point integer reconstruction from additive shares:
`sfp([x]_1 + [x]_2) = [x]_1 + [x]_2 - wrap * 2^l - msb * 2^l`. -/
theorem sfp_reconstAdd_eq {l : ℕ} (x₁ x₂ : ZMod (2 ^ l)) :
    sfp (reconstAdd x₁ x₂) =
      (x₁.val : ℤ) + (x₂.val : ℤ) - ((wrap x₁ x₂).val : ℤ) * (2 ^ l : ℤ) -
        ((msb (reconstAdd x₁ x₂)).val : ℤ) * (2 ^ l : ℤ) := by
  rw [sfp, reconstAdd_val_eq]

/-- Real signed reconstruction from additive shares (`main.tex:377-384`, Eq. `equ:rev1`):
`rev(x) = ([x]_1 + [x]_2 - wrap * L - msb * L) / 2^s`. -/
theorem rev_reconstAdd_eq {l : ℕ} (x₁ x₂ : ZMod (2 ^ l)) (s : ℤ) :
    rev (reconstAdd x₁ x₂) s =
      ((x₁.val : ℝ) + (x₂.val : ℝ) - ((wrap x₁ x₂).val : ℝ) * (2 ^ l : ℝ) -
        ((msb (reconstAdd x₁ x₂)).val : ℝ) * (2 ^ l : ℝ)) / (2 : ℝ) ^ s := by
  rw [rev, sfp_reconstAdd_eq]
  push_cast
  rfl

/-! ### Exact Local Doubling and Output Rescaling Lemmas (for §4.4 Tanh) -/

/-- Zero-communication, zero-overflow local doubling map `ZMod (2 ^ l) → ZMod (2 ^ (l + 1))`
mapping `[x]_i` to `2 * [x]_i mod 2^(l + 1)`. -/
def liftDouble {l : ℕ} (x : ZMod (2 ^ l)) : ZMod (2 ^ (l + 1)) :=
  ((2 * x.val : ℕ) : ZMod (2 ^ (l + 1)))

/-- Local doubling of additive shares from `ZMod (2 ^ l)` to `ZMod (2 ^ (l + 1))` automatically
absorbs the wrap term `wrap * 2^l` since `2 * 2^l = 2^(l+1) ≡ 0 (mod 2^(l+1))`. -/
theorem liftDouble_reconstAdd {l : ℕ} (x₁ x₂ : ZMod (2 ^ l)) :
    reconstAdd (liftDouble x₁) (liftDouble x₂) = liftDouble (reconstAdd x₁ x₂) := by
  unfold reconstAdd liftDouble
  have h1 : x₁.val < 2 ^ l := x₁.val_lt
  have h2 : x₂.val < 2 ^ l := x₂.val_lt
  have hval : (x₁ + x₂).val = (x₁.val + x₂.val) % 2 ^ l := ZMod.val_add x₁ x₂
  rw [hval]
  by_cases hw : 2 ^ l ≤ x₁.val + x₂.val
  · have hmod : (x₁.val + x₂.val) % 2 ^ l = x₁.val + x₂.val - 2 ^ l := by
      have hsub : x₁.val + x₂.val = (x₁.val + x₂.val - 2 ^ l) + 2 ^ l := by omega
      conv_lhs => rw [hsub, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    have hEq : 2 * x₁.val + 2 * x₂.val = 2 * (x₁.val + x₂.val - 2 ^ l) + 2 ^ (l + 1) := by
      rw [pow_succ']
      omega
    rw [← Nat.cast_add, hEq, Nat.cast_add, ZMod.natCast_self, add_zero]
  · have hmod : (x₁.val + x₂.val) % 2 ^ l = x₁.val + x₂.val := Nat.mod_eq_of_lt (by omega)
    rw [hmod, ← Nat.cast_add, ← Nat.mul_add]

/-- Exact signed value under `liftDouble`: `sfp (liftDouble x) = 2 * sfp x` for all
`x : ZMod (2 ^ l)` (`1 ≤ l`), with zero overflow. -/
theorem sfp_liftDouble {l : ℕ} (hl : 1 ≤ l) (x : ZMod (2 ^ l)) :
    sfp (liftDouble x) = 2 * sfp x := by
  have hx : x.val < 2 ^ l := x.val_lt
  have hlt : 2 * x.val < 2 ^ (l + 1) := by
    rw [pow_succ']
    omega
  have hval : (liftDouble x).val = 2 * x.val := by
    unfold liftDouble
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  have hpow : (2 : ℕ) ^ l = 2 * 2 ^ (l - 1) := by
    have : l = (l - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ']
  rcases msb_eq_zero_or_one x with h0 | h1
  · have hxlo : x.val < 2 ^ (l - 1) := (msb_eq_zero_iff x).mp h0
    have hmsb : msb (liftDouble x) = 0 := by
      rw [msb_eq_zero_iff, hval]
      simp only [Nat.add_sub_cancel]
      omega
    rw [sfp_eq_val_of_msb_zero hmsb, sfp_eq_val_of_msb_zero h0, hval]
    omega
  · have hxhi : 2 ^ (l - 1) ≤ x.val := (msb_eq_one_iff x).mp h1
    have hmsb : msb (liftDouble x) = 1 := by
      rw [msb_eq_one_iff, hval]
      simp only [Nat.add_sub_cancel]
      omega
    rw [sfp_eq_val_sub_of_msb_one hmsb, sfp_eq_val_sub_of_msb_one h1, hval]
    have hpow2 : (2 : ℤ) ^ (l + 1) = 2 * (2 : ℤ) ^ l := by ring
    omega

/-- Exact real value under `liftDouble`: `rev (liftDouble x) s = 2 * rev x s` for all
`x : ZMod (2 ^ l)` (`1 ≤ l`). -/
theorem rev_liftDouble {l : ℕ} (hl : 1 ≤ l) (x : ZMod (2 ^ l)) (s : ℤ) :
    rev (liftDouble x) s = 2 * rev x s := by
  rw [rev, rev, sfp_liftDouble hl x]
  push_cast
  ring

/-- Same-ring doubling `2 * x` in `ZMod (2 ^ l)` (`2 ≤ l`) preserves the signed value whenever
`sfp x ∈ [-2^(l-2), 2^(l-2))`. -/
theorem sfp_two_mul_same_ring {l : ℕ} (hl : 2 ≤ l) {x : ZMod (2 ^ l)}
    (hlo : -(2 ^ (l - 2) : ℤ) ≤ sfp x) (hhi : sfp x < (2 ^ (l - 2) : ℤ)) :
    sfp (2 * x) = 2 * sfp x := by
  have hcast : (2 * x : ZMod (2 ^ l)) = ((2 * sfp x : ℤ) : ZMod (2 ^ l)) := by
    push_cast
    rw [intCast_sfp]
  have hpow : (2 : ℤ) ^ (l - 1) = 2 * (2 : ℤ) ^ (l - 2) := by
    have : l - 1 = (l - 2) + 1 := by omega
    rw [this, pow_succ']
  rw [hcast]
  exact sfp_intCast_of_bounds (by omega) (by omega) (by omega)

/-- Same-ring real doubling: `rev (2 * x) s = 2 * rev x s` under no-overflow bounds. -/
theorem rev_two_mul_same_ring {l : ℕ} (hl : 2 ≤ l) {x : ZMod (2 ^ l)} (s : ℤ)
    (hlo : -(2 ^ (l - 2) : ℤ) ≤ sfp x) (hhi : sfp x < (2 ^ (l - 2) : ℤ)) :
    rev (2 * x) s = 2 * rev x s := by
  rw [rev, rev, sfp_two_mul_same_ring hl hlo hhi]
  push_cast
  ring

/-- Exact signed output rescaling for Algorithm 4 Step 3 (`main.tex:724-725`): when `s + 2 ≤ bw`
and `z.val ≤ 2 ^ s`, `sfp (2 * z - fix bw 1 s) = 2 * z.val - 2 ^ s`. -/
theorem sfp_two_mul_sub_fix_one {bw s : ℕ} (hbw : s + 2 ≤ bw) {z : ZMod (2 ^ bw)}
    (hz : z.val ≤ 2 ^ s) :
    sfp (2 * z - fix bw 1 (s : ℤ)) = 2 * (z.val : ℤ) - (2 ^ s : ℤ) := by
  have hcast : (2 * z - fix bw 1 (s : ℤ) : ZMod (2 ^ bw)) =
      (((2 * (z.val : ℤ) - (2 ^ s : ℤ)) : ℤ) : ZMod (2 ^ bw)) := by
    rw [fix_one_eq_pow]
    push_cast
    rw [ZMod.natCast_zmod_val]
  have hpow2 : (2 : ℤ) ^ (s + 1) ≤ (2 : ℤ) ^ (bw - 1) := by
    exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega : s + 1 ≤ bw - 1)
  have hpow : (2 : ℤ) ^ s < (2 : ℤ) ^ (bw - 1) := by
    exact_mod_cast Nat.pow_lt_pow_right (by norm_num) (by omega : s < bw - 1)
  have hz' : (z.val : ℤ) ≤ (2 : ℤ) ^ s := by exact_mod_cast hz
  have h2s : (2 : ℤ) ^ (s + 1) = 2 * (2 : ℤ) ^ s := by ring
  rw [hcast]
  apply sfp_intCast_of_bounds (by omega)
  · omega
  · omega

/-- Exact real output rescaling for Algorithm 4 Step 3 (`main.tex:724-725`): when `s + 2 ≤ bw`
and `z.val ≤ 2 ^ s`, `rev (2 * z - fix bw 1 s) s = 2 * rev z s - 1`. -/
theorem rev_two_mul_sub_fix_one {bw s : ℕ} (hbw : s + 2 ≤ bw) {z : ZMod (2 ^ bw)}
    (hz : z.val ≤ 2 ^ s) :
    rev (2 * z - fix bw 1 (s : ℤ)) (s : ℤ) = 2 * rev z (s : ℤ) - 1 := by
  have hpow : (2 : ℕ) ^ s < 2 ^ (bw - 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hmsb : msb z = 0 := by
    rw [msb_eq_zero_iff]
    omega
  rw [rev, rev, sfp_two_mul_sub_fix_one hbw hz, sfp_eq_val_of_msb_zero hmsb]
  have hne : (2 : ℝ) ^ s ≠ 0 := by positivity
  push_cast
  rw [zpow_natCast, sub_div, div_self hne]
  ring

end Papers.arxiv_2403_00239
