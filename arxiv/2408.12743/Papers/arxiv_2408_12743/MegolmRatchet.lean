module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Ginesin, Cristina Nita-Rotaru, "The
   Matrix Reloaded: A Mechanized Formal Analysis of the Matrix Cryptographic Suite",
   arXiv:2408.12743, https://arxiv.org/abs/2408.12743. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Foundations.Semantics.LTS.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Papers.arxiv_2408_12743.DolevYao

import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.SplitIfs

/-!
# Megolm Four-Component Ratchet, Fast-Forward Complexity, and Forward Secrecy

This module formalizes the four-component Megolm ratchet definition from Appendix Section 8.1
(`sub:Megolm Ratchet Definition`, `main.tex:267,528-567`) of `arXiv:2408.12743`, together with
its `Cslib.LTS` transition semantics, exact fast-forward advancement algorithm, tight worst-case
hash-computation bound, and symbolic forward secrecy (`main.tex:404,423-425,566`).

## Main definitions

- `MegolmHashes`, `MegolmRatchetState`: Four distinct hash functions `(H_0, H_1, H_2, H_3)` and
  four-component ratchet state `R_i = (R_{i,0}, R_{i,1}, R_{i,2}, R_{i,3})`.
- `megolmStep`, `megolmRatchet`: Exact single-step transition and indexed ratchet sequence
  matching `main.tex:534-555`.
- `megolmRatchetLTS`: `Cslib.LTS` operational semantics for multi-step ratchet advancement.
- `megolmFastAdvance`, `megolmFastAdvanceCost`: Non-wasteful four-stage fast-forward advancement
  algorithm and its exact hash-evaluation count from any index `k` to any `j ≥ k`.
- `HashTerm`, `HashProg`: Free hash-term algebra and straight-line hash-evaluation programs for
  proving lower bounds on required hash computations.
- `megolmTermHashes`, `megolmKeyOfState`: Embedding of the four-component Megolm ratchet into the
  symbolic Dolev-Yao term algebra `Term Atom`.

## Main results

- `megolmRatchet_eq_paper_recurrence`: Proves `megolmRatchet` satisfies the verbatim recurrence
  in `main.tex:534-555` (`R_{2^24 n, c} = H_c(R_{2^24(n-1), 0})`, etc.).
- `megolmFastAdvance_eq`: For all `k ≤ j`, `megolmFastAdvance H k j (R_k) = R_j`.
- `megolmFastAdvanceCost_le_1023`: Sharp upper bound showing every 32-bit forward jump
  `0 ≤ k ≤ j < 2^32` requires at most `1023` hash evaluations (`1023 = 255 + 256 + 256 + 256`).
- `megolm_advance_lower_bound_1023` and `megolm_advance_not_le_1020`: Compiling counterexample to
  the `≤ 1020` claim in `main.tex:267,566`: under the exact recurrence in `main.tex:534-555`,
  every straight-line hash computation of `R_{2^32 - 1}` from `R_0` requires at least `1023`
  distinct hash evaluations (`1023 > 1020`).
- `megolmRatchet_compromise_future`: From `R_k`, a Dolev-Yao intruder can derive `R_j` and the
  encryption key `K_j` for every `j ≥ k` (`main.tex:423-425,566`).
- `megolmRatchet_forward_secrecy`: From `R_j` (and all prior/present Megolm ciphertexts), a
  Dolev-Yao intruder cannot derive any prior encryption key `K_i` or prior message `m_i` for any
  `i < j` (`main.tex:404,566`).
-/

public section

namespace Papers.arxiv_2408_12743

universe u

/-! ## Four-Component Megolm Ratchet Definition (`main.tex:531-564`) -/

/-- Four distinct hash functions `(H_0, H_1, H_2, H_3)` parameterizing the Megolm ratchet
(`main.tex:558`). -/
@[ext]
structure MegolmHashes (Val : Type u) where
  /-- Component-0 hash function `H_0`. -/
  h0 : Val → Val
  /-- Component-1 hash function `H_1`. -/
  h1 : Val → Val
  /-- Component-2 hash function `H_2`. -/
  h2 : Val → Val
  /-- Component-3 hash function `H_3`. -/
  h3 : Val → Val

/-- Four-component Megolm ratchet state `R_i = (R_{i,0}, R_{i,1}, R_{i,2}, R_{i,3})`
(`main.tex:531`). -/
@[ext]
structure MegolmRatchetState (Val : Type u) where
  /-- Component `R_{i,0}` (advances every `2^24` steps). -/
  r0 : Val
  /-- Component `R_{i,1}` (reseeded every `2^24` steps, advances every `2^16` steps). -/
  r1 : Val
  /-- Component `R_{i,2}` (reseeded every `2^16` steps, advances every `2^8` steps). -/
  r2 : Val
  /-- Component `R_{i,3}` (reseeded every `2^8` steps, advances every step). -/
  r3 : Val
  deriving DecidableEq

/-- Single ratchet transition from index `nextIdx - 1` to `nextIdx` (`main.tex:534-555`). -/
@[expose] def megolmStep {Val : Type u} (H : MegolmHashes Val) (nextIdx : ℕ)
    (st : MegolmRatchetState Val) : MegolmRatchetState Val :=
  if 2 ^ 24 ∣ nextIdx then
    ⟨H.h0 st.r0, H.h1 st.r0, H.h2 st.r0, H.h3 st.r0⟩
  else if 2 ^ 16 ∣ nextIdx then
    ⟨st.r0, H.h1 st.r1, H.h2 st.r1, H.h3 st.r1⟩
  else if 2 ^ 8 ∣ nextIdx then
    ⟨st.r0, st.r1, H.h2 st.r2, H.h3 st.r2⟩
  else
    ⟨st.r0, st.r1, st.r2, H.h3 st.r3⟩

/-- The `i`-th Megolm ratchet state `R_i` starting from initial state `R_0` (`main.tex:534-555`). -/
@[expose] def megolmRatchet {Val : Type u} (H : MegolmHashes Val) (R0 : MegolmRatchetState Val) :
    ℕ → MegolmRatchetState Val
  | 0 => R0
  | i + 1 => megolmStep H (i + 1) (megolmRatchet H R0 i)

@[simp] theorem megolmRatchet_zero {Val : Type u} (H : MegolmHashes Val)
    (R0 : MegolmRatchetState Val) :
    megolmRatchet H R0 0 = R0 := by rfl

@[simp] theorem megolmRatchet_succ {Val : Type u} (H : MegolmHashes Val)
    (R0 : MegolmRatchetState Val) (i : ℕ) :
    megolmRatchet H R0 (i + 1) = megolmStep H (i + 1) (megolmRatchet H R0 i) := by rfl

/-- Any componentwise invariant closed under `(H.h0, H.h1, H.h2, H.h3)` holds for all four
components of `megolmRatchet H R0 n` at every index `n`. -/
theorem megolmRatchet_step_prop {Val : Type u} (H : MegolmHashes Val) (P : Val → Prop)
    (h0 : ∀ x, P x → P (H.h0 x)) (h1 : ∀ x, P x → P (H.h1 x))
    (h2 : ∀ x, P x → P (H.h2 x)) (h3 : ∀ x, P x → P (H.h3 x))
    {R0 : MegolmRatchetState Val} (hi : P R0.r0 ∧ P R0.r1 ∧ P R0.r2 ∧ P R0.r3) (n : ℕ) :
    let st := megolmRatchet H R0 n
    P st.r0 ∧ P st.r1 ∧ P st.r2 ∧ P st.r3 := by
  induction n with
  | zero => exact hi
  | succ n ih =>
    simp only [megolmRatchet_succ, megolmStep]
    split_ifs
    · exact ⟨h0 _ ih.1, h1 _ ih.1, h2 _ ih.1, h3 _ ih.1⟩
    · exact ⟨ih.1, h1 _ ih.2.1, h2 _ ih.2.1, h3 _ ih.2.1⟩
    · exact ⟨ih.1, ih.2.1, h2 _ ih.2.2.1, h3 _ ih.2.2.1⟩
    · exact ⟨ih.1, ih.2.1, ih.2.2.1, h3 _ ih.2.2.2⟩

/-- `Cslib.LTS` operational semantics for single-step Megolm ratchet advancement. -/
def megolmRatchetLTS {Val : Type u} (H : MegolmHashes Val) :
    Cslib.LTS (ℕ × MegolmRatchetState Val) Unit where
  Tr s _ s' := s'.1 = s.1 + 1 ∧ s'.2 = megolmStep H (s.1 + 1) s.2

/-- Multistep `Cslib.LTS` transitions of `megolmRatchetLTS` correspond exactly to iterating
`megolmRatchet`. -/
theorem megolmRatchetLTS_mTr_iff {Val : Type u} (H : MegolmHashes Val)
    (R0 : MegolmRatchetState Val) (k : ℕ) (μs : List Unit) (s' : ℕ × MegolmRatchetState Val) :
    (megolmRatchetLTS H).MTr (k, megolmRatchet H R0 k) μs s' ↔
      s' = (k + μs.length, megolmRatchet H R0 (k + μs.length)) := by
  induction μs generalizing k with
  | nil =>
    simp [Cslib.LTS.MTr.nil_iff, eq_comm]
  | cons u μs ih =>
    rw [Cslib.LTS.MTr.cons_iff]
    constructor
    · rintro ⟨mid, ⟨h1, h2⟩, hmtr⟩
      have hmid : mid = (k + 1, megolmRatchet H R0 (k + 1)) := by
        cases mid; simp only at h1 h2; subst h1; subst h2; rfl
      rw [hmid] at hmtr
      have hs := (ih (k + 1)).mp hmtr
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hs
    · intro hs
      refine ⟨(k + 1, megolmRatchet H R0 (k + 1)), ⟨rfl, rfl⟩, (ih (k + 1)).mpr ?_⟩
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hs

/-! ## Constancy Within Blocks and Verbatim Paper Recurrence (`main.tex:534-555`) -/

/-- Component `r0` stays constant across every `2^24`-block `[2^24 * q, 2^24 * q + r]`
(`r < 2^24`). -/
theorem megolmRatchet_r0_const {Val : Type u} (H : MegolmHashes Val)
    (R0 : MegolmRatchetState Val) (q r : ℕ) (hr : r < 2 ^ 24) :
    (megolmRatchet H R0 (2 ^ 24 * q + r)).r0 = (megolmRatchet H R0 (2 ^ 24 * q)).r0 := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hnd : ¬ (2 ^ 24 ∣ 2 ^ 24 * q + r + 1) := by omega
    have hprev := ih (by omega)
    rw [show 2 ^ 24 * q + (r + 1) = (2 ^ 24 * q + r) + 1 by omega, megolmRatchet_succ,
      megolmStep]
    simp only [hnd, ↓reduceIte]
    split_ifs <;> exact hprev

/-- Component `r1` stays constant across every `2^16`-block `[2^16 * q, 2^16 * q + r]`
(`r < 2^16`). -/
theorem megolmRatchet_r1_const {Val : Type u} (H : MegolmHashes Val)
    (R0 : MegolmRatchetState Val) (q r : ℕ) (hr : r < 2 ^ 16) :
    (megolmRatchet H R0 (2 ^ 16 * q + r)).r1 = (megolmRatchet H R0 (2 ^ 16 * q)).r1 := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hnd16 : ¬ (2 ^ 16 ∣ 2 ^ 16 * q + r + 1) := by omega
    have hnd24 : ¬ (2 ^ 24 ∣ 2 ^ 16 * q + r + 1) := fun h => hnd16 (dvd_trans (by decide) h)
    have hprev := ih (by omega)
    rw [show 2 ^ 16 * q + (r + 1) = (2 ^ 16 * q + r) + 1 by omega, megolmRatchet_succ,
      megolmStep]
    simp only [hnd24, hnd16, ↓reduceIte]
    split_ifs <;> exact hprev

/-- Component `r2` stays constant across every `2^8`-block `[2^8 * q, 2^8 * q + r]`
(`r < 2^8`). -/
theorem megolmRatchet_r2_const {Val : Type u} (H : MegolmHashes Val)
    (R0 : MegolmRatchetState Val) (q r : ℕ) (hr : r < 2 ^ 8) :
    (megolmRatchet H R0 (2 ^ 8 * q + r)).r2 = (megolmRatchet H R0 (2 ^ 8 * q)).r2 := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hnd8 : ¬ (2 ^ 8 ∣ 2 ^ 8 * q + r + 1) := by omega
    have hnd16 : ¬ (2 ^ 16 ∣ 2 ^ 8 * q + r + 1) := fun h => hnd8 (dvd_trans (by decide) h)
    have hnd24 : ¬ (2 ^ 24 ∣ 2 ^ 8 * q + r + 1) := fun h => hnd8 (dvd_trans (by decide) h)
    have hprev := ih (by omega)
    rw [show 2 ^ 8 * q + (r + 1) = (2 ^ 8 * q + r) + 1 by omega, megolmRatchet_succ,
      megolmStep]
    simp only [hnd24, hnd16, hnd8, ↓reduceIte]
    exact hprev

/-- Exact verification that `megolmRatchet` satisfies all four cases of the verbatim recurrence
in Appendix Section 8.1 (`main.tex:534-555`). -/
theorem megolmRatchet_eq_paper_recurrence {Val : Type u} (H : MegolmHashes Val)
    (R0 : MegolmRatchetState Val) :
    (∀ n ≥ 1, megolmRatchet H R0 (2 ^ 24 * n) =
      ⟨H.h0 (megolmRatchet H R0 (2 ^ 24 * (n - 1))).r0,
       H.h1 (megolmRatchet H R0 (2 ^ 24 * (n - 1))).r0,
       H.h2 (megolmRatchet H R0 (2 ^ 24 * (n - 1))).r0,
       H.h3 (megolmRatchet H R0 (2 ^ 24 * (n - 1))).r0⟩) ∧
    (∀ m ≥ 1, ¬ (2 ^ 24 ∣ 2 ^ 16 * m) → megolmRatchet H R0 (2 ^ 16 * m) =
      ⟨(megolmRatchet H R0 (2 ^ 16 * m - 1)).r0,
       H.h1 (megolmRatchet H R0 (2 ^ 16 * (m - 1))).r1,
       H.h2 (megolmRatchet H R0 (2 ^ 16 * (m - 1))).r1,
       H.h3 (megolmRatchet H R0 (2 ^ 16 * (m - 1))).r1⟩) ∧
    (∀ p ≥ 1, ¬ (2 ^ 16 ∣ 2 ^ 8 * p) → megolmRatchet H R0 (2 ^ 8 * p) =
      ⟨(megolmRatchet H R0 (2 ^ 8 * p - 1)).r0,
       (megolmRatchet H R0 (2 ^ 8 * p - 1)).r1,
       H.h2 (megolmRatchet H R0 (2 ^ 8 * (p - 1))).r2,
       H.h3 (megolmRatchet H R0 (2 ^ 8 * (p - 1))).r2⟩) := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    have hidx : 2 ^ 24 * n = (2 ^ 24 * (n - 1) + (2 ^ 24 - 1)) + 1 := by omega
    have hconst := megolmRatchet_r0_const H R0 (n - 1) (2 ^ 24 - 1) (by omega)
    have hd24 : 2 ^ 24 ∣ 2 ^ 24 * (n - 1) + (2 ^ 24 - 1) + 1 := by
      rw [← hidx]; exact dvd_mul_right _ _
    rw [hidx, megolmRatchet_succ, megolmStep]
    simp only [hd24, ↓reduceIte, hconst]
  · intro m hm hnd24
    have hidx : 2 ^ 16 * m = (2 ^ 16 * (m - 1) + (2 ^ 16 - 1)) + 1 := by omega
    have hprev : 2 ^ 16 * m - 1 = 2 ^ 16 * (m - 1) + (2 ^ 16 - 1) := by omega
    have hconst := megolmRatchet_r1_const H R0 (m - 1) (2 ^ 16 - 1) (by omega)
    have hnd24' : ¬ (2 ^ 24 ∣ 2 ^ 16 * (m - 1) + (2 ^ 16 - 1) + 1) := by rwa [← hidx]
    have hd16 : 2 ^ 16 ∣ 2 ^ 16 * (m - 1) + (2 ^ 16 - 1) + 1 := by
      rw [← hidx]; exact dvd_mul_right _ _
    rw [hprev, hidx, megolmRatchet_succ, megolmStep]
    simp only [hnd24', hd16, ↓reduceIte, hconst]
  · intro p hp hnd16
    have hnd24 : ¬ (2 ^ 24 ∣ 2 ^ 8 * p) := fun h => hnd16 (dvd_trans (by decide) h)
    have hidx : 2 ^ 8 * p = (2 ^ 8 * (p - 1) + (2 ^ 8 - 1)) + 1 := by omega
    have hprev : 2 ^ 8 * p - 1 = 2 ^ 8 * (p - 1) + (2 ^ 8 - 1) := by omega
    have hconst := megolmRatchet_r2_const H R0 (p - 1) (2 ^ 8 - 1) (by omega)
    have hnd24' : ¬ (2 ^ 24 ∣ 2 ^ 8 * (p - 1) + (2 ^ 8 - 1) + 1) := by rwa [← hidx]
    have hnd16' : ¬ (2 ^ 16 ∣ 2 ^ 8 * (p - 1) + (2 ^ 8 - 1) + 1) := by rwa [← hidx]
    have hd8 : 2 ^ 8 ∣ 2 ^ 8 * (p - 1) + (2 ^ 8 - 1) + 1 := by
      rw [← hidx]; exact dvd_mul_right _ _
    rw [hprev, hidx, megolmRatchet_succ, megolmStep]
    simp only [hnd24', hnd16', hd8, ↓reduceIte, hconst]

/-! ## Multi-Step Fast-Forward Advancement and Sharp 1023 Bound (`main.tex:267,566`) -/

/-- Advances a ratchet state across `d` full `2^24` blocks, reseeding lower components once at
the final boundary. -/
def megolmAdvance24 {Val : Type u} (H : MegolmHashes Val) :
    ℕ → MegolmRatchetState Val → MegolmRatchetState Val
  | 0, st => st
  | d + 1, st =>
    let p := H.h0^[d] st.r0
    ⟨H.h0 p, H.h1 p, H.h2 p, H.h3 p⟩

/-- Advances a ratchet state across `d` full `2^16` blocks within a `2^24` block. -/
def megolmAdvance16 {Val : Type u} (H : MegolmHashes Val) :
    ℕ → MegolmRatchetState Val → MegolmRatchetState Val
  | 0, st => st
  | d + 1, st =>
    let p := H.h1^[d] st.r1
    ⟨st.r0, H.h1 p, H.h2 p, H.h3 p⟩

/-- Advances a ratchet state across `d` full `2^8` blocks within a `2^16` block. -/
def megolmAdvance8 {Val : Type u} (H : MegolmHashes Val) :
    ℕ → MegolmRatchetState Val → MegolmRatchetState Val
  | 0, st => st
  | d + 1, st =>
    let p := H.h2^[d] st.r2
    ⟨st.r0, st.r1, H.h2 p, H.h3 p⟩

/-- Advances component `r3` by `d` single steps within a `2^8` block. -/
def megolmAdvance1 {Val : Type u} (H : MegolmHashes Val) (d : ℕ)
    (st : MegolmRatchetState Val) : MegolmRatchetState Val :=
  ⟨st.r0, st.r1, st.r2, H.h3^[d] st.r3⟩

/-- Four-stage fast-forward algorithm advancing `R_k` directly to `R_j` for any `k ≤ j`. -/
def megolmFastAdvance {Val : Type u} (H : MegolmHashes Val) (k j : ℕ)
    (st : MegolmRatchetState Val) : MegolmRatchetState Val :=
  let k0 := k / 2 ^ 24; let j0 := j / 2 ^ 24
  let k1 := (k / 2 ^ 16) % 256; let j1 := (j / 2 ^ 16) % 256
  let k2 := (k / 2 ^ 8) % 256; let j2 := (j / 2 ^ 8) % 256
  let k3 := k % 256; let j3 := j % 256
  let d0 := j0 - k0
  let st0 := megolmAdvance24 H d0 st
  let d1 := if 0 < d0 then j1 else j1 - k1
  let st1 := megolmAdvance16 H d1 st0
  let d2 := if 0 < d0 ∨ 0 < d1 then j2 else j2 - k2
  let st2 := megolmAdvance8 H d2 st1
  let d3 := if 0 < d0 ∨ 0 < d1 ∨ 0 < d2 then j3 else j3 - k3
  megolmAdvance1 H d3 st2

/-- Exact hash-evaluation count of the non-wasteful fast-forward advancement from `k` to `j`
(skipping reseed hashes of lower components that will immediately be overwritten by a subsequent
stage). -/
def megolmFastAdvanceCost (k j : ℕ) : ℕ :=
  let k0 := k / 2 ^ 24; let j0 := j / 2 ^ 24
  let k1 := (k / 2 ^ 16) % 256; let j1 := (j / 2 ^ 16) % 256
  let k2 := (k / 2 ^ 8) % 256; let j2 := (j / 2 ^ 8) % 256
  let k3 := k % 256; let j3 := j % 256
  let d0 := j0 - k0
  let d1 := if 0 < d0 then j1 else j1 - k1
  let d2 := if 0 < d0 ∨ 0 < d1 then j2 else j2 - k2
  let d3 := if 0 < d0 ∨ 0 < d1 ∨ 0 < d2 then j3 else j3 - k3
  let c0 := if d0 = 0 then 0 else if 0 < d1 then d0 + 1 else if 0 < d2 then d0 + 2 else d0 + 3
  let c1 := if d1 = 0 then 0 else if 0 < d2 then d1 + 1 else d1 + 2
  let c2 := if d2 = 0 then 0 else d2 + 1
  c0 + c1 + c2 + d3

private theorem megolmRatchet_r0_eq_iterate {Val : Type u} (H : MegolmHashes Val)
    (R0 : MegolmRatchetState Val) (n : ℕ) :
    (megolmRatchet H R0 (2 ^ 24 * n)).r0 = H.h0^[n] R0.r0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hrec := (megolmRatchet_eq_paper_recurrence H R0).1 (n + 1) (by omega)
    simp only [Nat.add_sub_cancel] at hrec
    rw [hrec, Function.iterate_succ_apply', ih]

private theorem megolmRatchet_advance24_eq {Val : Type u} (H : MegolmHashes Val)
    (R0 : MegolmRatchetState Val) (k0 j0 : ℕ) (h : k0 < j0) :
    megolmRatchet H R0 (2 ^ 24 * j0) =
      megolmAdvance24 H (j0 - k0) (megolmRatchet H R0 (2 ^ 24 * k0)) := by
  have hd : j0 - k0 = (j0 - k0 - 1) + 1 := by omega
  rw [hd, megolmAdvance24]
  have hrec := (megolmRatchet_eq_paper_recurrence H R0).1 j0 (by omega)
  rw [hrec]
  have hprev : (megolmRatchet H R0 (2 ^ 24 * (j0 - 1))).r0 =
      H.h0^[j0 - k0 - 1] (megolmRatchet H R0 (2 ^ 24 * k0)).r0 := by
    rw [megolmRatchet_r0_eq_iterate, megolmRatchet_r0_eq_iterate, ← Function.iterate_add_apply,
      show j0 - k0 - 1 + k0 = j0 - 1 by omega]
  rw [hprev]

private theorem megolmRatchet_advance16_eq {Val : Type u} (H : MegolmHashes Val)
    (R0 : MegolmRatchetState Val) (q0 k1 j1 : ℕ) (hk : k1 < j1) (hj : j1 < 256) :
    megolmRatchet H R0 (2 ^ 24 * q0 + 2 ^ 16 * j1) =
      megolmAdvance16 H (j1 - k1) (megolmRatchet H R0 (2 ^ 24 * q0 + 2 ^ 16 * k1)) := by
  have h1 : ∀ t < 256, (megolmRatchet H R0 (2 ^ 24 * q0 + 2 ^ 16 * t)).r1 =
      H.h1^[t] (megolmRatchet H R0 (2 ^ 24 * q0)).r1 := by
    intro t ht
    induction t with
    | zero => simp
    | succ t ih =>
      have hidx : 2 ^ 24 * q0 + 2 ^ 16 * (t + 1) = 2 ^ 16 * (256 * q0 + (t + 1)) := by omega
      have hnd24 : ¬ (2 ^ 24 ∣ 2 ^ 16 * (256 * q0 + (t + 1))) := by omega
      have hrec := (megolmRatchet_eq_paper_recurrence H R0).2.1 (256 * q0 + (t + 1))
        (by omega) hnd24
      rw [hidx, hrec]
      have hsub : 2 ^ 16 * (256 * q0 + (t + 1) - 1) = 2 ^ 24 * q0 + 2 ^ 16 * t := by omega
      rw [hsub, ih (by omega), Function.iterate_succ_apply']
  have hidx : 2 ^ 24 * q0 + 2 ^ 16 * j1 = 2 ^ 16 * (256 * q0 + j1) := by omega
  have hnd24 : ¬ (2 ^ 24 ∣ 2 ^ 16 * (256 * q0 + j1)) := by omega
  have hrec := (megolmRatchet_eq_paper_recurrence H R0).2.1 (256 * q0 + j1) (by omega) hnd24
  have hd : j1 - k1 = (j1 - k1 - 1) + 1 := by omega
  rw [hd, megolmAdvance16, hidx, hrec]
  have hsub : 2 ^ 16 * (256 * q0 + j1 - 1) = 2 ^ 24 * q0 + 2 ^ 16 * (j1 - 1) := by omega
  have hr0_1 : (megolmRatchet H R0 (2 ^ 16 * (256 * q0 + j1) - 1)).r0 =
      (megolmRatchet H R0 (2 ^ 24 * q0)).r0 := by
    rw [show 2 ^ 16 * (256 * q0 + j1) - 1 = 2 ^ 24 * q0 + (2 ^ 16 * j1 - 1) by omega]
    exact megolmRatchet_r0_const H R0 q0 (2 ^ 16 * j1 - 1) (by omega)
  have hr0_2 : (megolmRatchet H R0 (2 ^ 24 * q0 + 2 ^ 16 * k1)).r0 =
      (megolmRatchet H R0 (2 ^ 24 * q0)).r0 :=
    megolmRatchet_r0_const H R0 q0 (2 ^ 16 * k1) (by omega)
  have hr1 : (megolmRatchet H R0 (2 ^ 16 * (256 * q0 + j1 - 1))).r1 =
      H.h1^[j1 - k1 - 1] (megolmRatchet H R0 (2 ^ 24 * q0 + 2 ^ 16 * k1)).r1 := by
    rw [hsub, h1 (j1 - 1) (by omega), h1 k1 (by omega), ← Function.iterate_add_apply,
      show j1 - k1 - 1 + k1 = j1 - 1 by omega]
  rw [hr0_1, ← hr0_2, hr1]

private theorem megolmRatchet_advance8_eq {Val : Type u} (H : MegolmHashes Val)
    (R0 : MegolmRatchetState Val) (q1 k2 j2 : ℕ) (hk : k2 < j2) (hj : j2 < 256) :
    megolmRatchet H R0 (2 ^ 16 * q1 + 2 ^ 8 * j2) =
      megolmAdvance8 H (j2 - k2) (megolmRatchet H R0 (2 ^ 16 * q1 + 2 ^ 8 * k2)) := by
  have h2 : ∀ t < 256, (megolmRatchet H R0 (2 ^ 16 * q1 + 2 ^ 8 * t)).r2 =
      H.h2^[t] (megolmRatchet H R0 (2 ^ 16 * q1)).r2 := by
    intro t ht
    induction t with
    | zero => simp
    | succ t ih =>
      have hidx : 2 ^ 16 * q1 + 2 ^ 8 * (t + 1) = 2 ^ 8 * (256 * q1 + (t + 1)) := by omega
      have hnd16 : ¬ (2 ^ 16 ∣ 2 ^ 8 * (256 * q1 + (t + 1))) := by omega
      have hrec := (megolmRatchet_eq_paper_recurrence H R0).2.2 (256 * q1 + (t + 1))
        (by omega) hnd16
      rw [hidx, hrec]
      have hsub : 2 ^ 8 * (256 * q1 + (t + 1) - 1) = 2 ^ 16 * q1 + 2 ^ 8 * t := by omega
      rw [hsub, ih (by omega), Function.iterate_succ_apply']
  have hidx : 2 ^ 16 * q1 + 2 ^ 8 * j2 = 2 ^ 8 * (256 * q1 + j2) := by omega
  have hnd16 : ¬ (2 ^ 16 ∣ 2 ^ 8 * (256 * q1 + j2)) := by omega
  have hrec := (megolmRatchet_eq_paper_recurrence H R0).2.2 (256 * q1 + j2) (by omega) hnd16
  have hd : j2 - k2 = (j2 - k2 - 1) + 1 := by omega
  rw [hd, megolmAdvance8, hidx, hrec]
  have hsub : 2 ^ 8 * (256 * q1 + j2 - 1) = 2 ^ 16 * q1 + 2 ^ 8 * (j2 - 1) := by omega
  have hr0_1 : (megolmRatchet H R0 (2 ^ 8 * (256 * q1 + j2) - 1)).r0 =
      (megolmRatchet H R0 (2 ^ 24 * (q1 / 256))).r0 := by
    rw [show 2 ^ 8 * (256 * q1 + j2) - 1 =
        2 ^ 24 * (q1 / 256) + (2 ^ 16 * (q1 % 256) + 2 ^ 8 * j2 - 1) by omega]
    exact megolmRatchet_r0_const H R0 (q1 / 256) _ (by omega)
  have hr0_2 : (megolmRatchet H R0 (2 ^ 16 * q1 + 2 ^ 8 * k2)).r0 =
      (megolmRatchet H R0 (2 ^ 24 * (q1 / 256))).r0 := by
    rw [show 2 ^ 16 * q1 + 2 ^ 8 * k2 =
        2 ^ 24 * (q1 / 256) + (2 ^ 16 * (q1 % 256) + 2 ^ 8 * k2) by omega]
    exact megolmRatchet_r0_const H R0 (q1 / 256) _ (by omega)
  have hr1_1 : (megolmRatchet H R0 (2 ^ 8 * (256 * q1 + j2) - 1)).r1 =
      (megolmRatchet H R0 (2 ^ 16 * q1)).r1 := by
    rw [show 2 ^ 8 * (256 * q1 + j2) - 1 = 2 ^ 16 * q1 + (2 ^ 8 * j2 - 1) by omega]
    exact megolmRatchet_r1_const H R0 q1 _ (by omega)
  have hr1_2 : (megolmRatchet H R0 (2 ^ 16 * q1 + 2 ^ 8 * k2)).r1 =
      (megolmRatchet H R0 (2 ^ 16 * q1)).r1 :=
    megolmRatchet_r1_const H R0 q1 (2 ^ 8 * k2) (by omega)
  have hr2 : (megolmRatchet H R0 (2 ^ 8 * (256 * q1 + j2 - 1))).r2 =
      H.h2^[j2 - k2 - 1] (megolmRatchet H R0 (2 ^ 16 * q1 + 2 ^ 8 * k2)).r2 := by
    rw [hsub, h2 (j2 - 1) (by omega), h2 k2 (by omega), ← Function.iterate_add_apply,
      show j2 - k2 - 1 + k2 = j2 - 1 by omega]
  rw [hr0_1, ← hr0_2, hr1_1, ← hr1_2, hr2]

private theorem megolmRatchet_advance1_eq {Val : Type u} (H : MegolmHashes Val)
    (R0 : MegolmRatchetState Val) (q2 k3 j3 : ℕ) (hk : k3 ≤ j3) (hj : j3 < 256) :
    megolmRatchet H R0 (2 ^ 8 * q2 + j3) =
      megolmAdvance1 H (j3 - k3) (megolmRatchet H R0 (2 ^ 8 * q2 + k3)) := by
  have hstep : ∀ t < 256, megolmRatchet H R0 (2 ^ 8 * q2 + t) =
      ⟨(megolmRatchet H R0 (2 ^ 8 * q2)).r0,
       (megolmRatchet H R0 (2 ^ 8 * q2)).r1,
       (megolmRatchet H R0 (2 ^ 8 * q2)).r2,
       H.h3^[t] (megolmRatchet H R0 (2 ^ 8 * q2)).r3⟩ := by
    intro t ht
    induction t with
    | zero => simp
    | succ t ih =>
      have hnd8 : ¬ (2 ^ 8 ∣ 2 ^ 8 * q2 + t + 1) := by omega
      have hnd16 : ¬ (2 ^ 16 ∣ 2 ^ 8 * q2 + t + 1) := fun h => hnd8 (dvd_trans (by decide) h)
      have hnd24 : ¬ (2 ^ 24 ∣ 2 ^ 8 * q2 + t + 1) := fun h => hnd8 (dvd_trans (by decide) h)
      rw [show 2 ^ 8 * q2 + (t + 1) = (2 ^ 8 * q2 + t) + 1 by omega, megolmRatchet_succ,
        megolmStep]
      simp only [hnd24, hnd16, hnd8, ↓reduceIte, ih (by omega), Function.iterate_succ_apply']
  rw [hstep j3 hj, hstep k3 (by omega), megolmAdvance1, ← Function.iterate_add_apply,
    show j3 - k3 + k3 = j3 by omega]

/-- **Correctness of Megolm fast-forward advancement** (`main.tex:267,566`): for all indices
`k ≤ j`, `megolmFastAdvance` computes the exact ratchet state `R_j` from `R_k`. -/
theorem megolmFastAdvance_eq {Val : Type u} (H : MegolmHashes Val)
    (R0 : MegolmRatchetState Val) {k j : ℕ} (hkj : k ≤ j) :
    megolmFastAdvance H k j (megolmRatchet H R0 k) = megolmRatchet H R0 j := by
  set k0 := k / 2 ^ 24; set j0 := j / 2 ^ 24
  set k1 := (k / 2 ^ 16) % 256; set j1 := (j / 2 ^ 16) % 256
  set k2 := (k / 2 ^ 8) % 256; set j2 := (j / 2 ^ 8) % 256
  set k3 := k % 256; set j3 := j % 256
  have hk_eq : k = 2 ^ 24 * k0 + 2 ^ 16 * k1 + 2 ^ 8 * k2 + k3 := by omega
  have hj_eq : j = 2 ^ 24 * j0 + 2 ^ 16 * j1 + 2 ^ 8 * j2 + j3 := by omega
  have hk0j0 : k0 ≤ j0 := Nat.div_le_div_right hkj
  unfold megolmFastAdvance
  dsimp only
  change megolmAdvance1 H (if 0 < j0 - k0 ∨ 0 < (if 0 < j0 - k0 then j1 else j1 - k1) ∨
      0 < (if 0 < j0 - k0 ∨ 0 < (if 0 < j0 - k0 then j1 else j1 - k1) then j2 else j2 - k2)
      then j3 else j3 - k3)
    (megolmAdvance8 H
      (if 0 < j0 - k0 ∨ 0 < (if 0 < j0 - k0 then j1 else j1 - k1) then j2 else j2 - k2)
      (megolmAdvance16 H (if 0 < j0 - k0 then j1 else j1 - k1)
        (megolmAdvance24 H (j0 - k0) (megolmRatchet H R0 k)))) = megolmRatchet H R0 j
  have hFinishFrom : ∀ (s : ℕ),
      (s = 2 ^ 24 * j0 + 2 ^ 16 * j1 + 2 ^ 8 * j2) →
      megolmAdvance1 H j3 (megolmRatchet H R0 s) = megolmRatchet H R0 j := by
    intro s hs
    have hq : s = 2 ^ 8 * (2 ^ 16 * j0 + 2 ^ 8 * j1 + j2) := by omega
    have hj' : j = 2 ^ 8 * (2 ^ 16 * j0 + 2 ^ 8 * j1 + j2) + j3 := by omega
    have h1 := megolmRatchet_advance1_eq H R0 (2 ^ 16 * j0 + 2 ^ 8 * j1 + j2) 0 j3
      (Nat.zero_le _) (by omega)
    rw [hq, hj']
    simpa using h1.symm
  have hStep2From0 : ∀ (s : ℕ),
      (s = 2 ^ 24 * j0 + 2 ^ 16 * j1) →
      megolmAdvance8 H j2 (megolmRatchet H R0 s) =
        megolmRatchet H R0 (2 ^ 24 * j0 + 2 ^ 16 * j1 + 2 ^ 8 * j2) := by
    intro s hs
    by_cases hj2 : j2 = 0
    · simp [hj2, hs, megolmAdvance8]
    · have h8 := megolmRatchet_advance8_eq H R0 (256 * j0 + j1) 0 j2 (by omega) (by omega)
      have hs' : s = 2 ^ 16 * (256 * j0 + j1) := by omega
      have ht' : 2 ^ 24 * j0 + 2 ^ 16 * j1 + 2 ^ 8 * j2 =
          2 ^ 16 * (256 * j0 + j1) + 2 ^ 8 * j2 := by omega
      rw [hs', ht']
      simpa using h8.symm
  by_cases h0 : k0 < j0
  · have hd0 : 0 < j0 - k0 := by omega
    have hr0 : (megolmRatchet H R0 k).r0 = (megolmRatchet H R0 (2 ^ 24 * k0)).r0 := by
      rw [show k = 2 ^ 24 * k0 + (2 ^ 16 * k1 + 2 ^ 8 * k2 + k3) by omega]
      exact megolmRatchet_r0_const H R0 k0 _ (by omega)
    have hst0 : megolmAdvance24 H (j0 - k0) (megolmRatchet H R0 k) =
        megolmRatchet H R0 (2 ^ 24 * j0) := by
      have hd : j0 - k0 = (j0 - k0 - 1) + 1 := by omega
      rw [megolmRatchet_advance24_eq H R0 k0 j0 h0, hd, megolmAdvance24, megolmAdvance24, hr0]
    have hst1 : megolmAdvance16 H j1 (megolmRatchet H R0 (2 ^ 24 * j0)) =
        megolmRatchet H R0 (2 ^ 24 * j0 + 2 ^ 16 * j1) := by
      by_cases hj1 : j1 = 0
      · simp [hj1, megolmAdvance16]
      · have h16 := megolmRatchet_advance16_eq H R0 j0 0 j1 (by omega) (by omega)
        simpa using h16.symm
    simp only [hd0, ↓reduceIte, true_or, hst0, hst1]
    rw [hStep2From0 _ rfl]
    exact hFinishFrom _ rfl
  · have hk0eq : k0 = j0 := by omega
    have hd0 : j0 - k0 = 0 := by omega
    have hk1j1 : k1 ≤ j1 := by omega
    simp only [hd0, Nat.lt_irrefl, ↓reduceIte, false_or, megolmAdvance24]
    by_cases h1 : k1 < j1
    · have hd1 : 0 < j1 - k1 := by omega
      have hr0 : (megolmRatchet H R0 k).r0 =
          (megolmRatchet H R0 (2 ^ 24 * j0 + 2 ^ 16 * k1)).r0 := by
        rw [show k = 2 ^ 24 * j0 + (2 ^ 16 * k1 + 2 ^ 8 * k2 + k3) by omega,
          megolmRatchet_r0_const H R0 j0 _ (by omega),
          megolmRatchet_r0_const H R0 j0 _ (by omega)]
      have hr1 : (megolmRatchet H R0 k).r1 =
          (megolmRatchet H R0 (2 ^ 24 * j0 + 2 ^ 16 * k1)).r1 := by
        rw [show k = 2 ^ 16 * (256 * j0 + k1) + (2 ^ 8 * k2 + k3) by omega,
          megolmRatchet_r1_const H R0 (256 * j0 + k1) _ (by omega)]
        congr 2; omega
      have hst1 : megolmAdvance16 H (j1 - k1) (megolmRatchet H R0 k) =
          megolmRatchet H R0 (2 ^ 24 * j0 + 2 ^ 16 * j1) := by
        have hd : j1 - k1 = (j1 - k1 - 1) + 1 := by omega
        rw [megolmRatchet_advance16_eq H R0 j0 k1 j1 h1 (by omega), hd, megolmAdvance16,
          megolmAdvance16, hr0, hr1]
      simp only [hd1, ↓reduceIte, true_or, hst1]
      rw [hStep2From0 _ rfl]
      exact hFinishFrom _ rfl
    · have hk1eq : k1 = j1 := by omega
      have hd1 : j1 - k1 = 0 := by omega
      have hk2j2 : k2 ≤ j2 := by omega
      simp only [hd1, Nat.lt_irrefl, ↓reduceIte, false_or, megolmAdvance16]
      by_cases h2 : k2 < j2
      · have hd2 : 0 < j2 - k2 := by omega
        have hr0 : (megolmRatchet H R0 k).r0 =
            (megolmRatchet H R0 (2 ^ 16 * (256 * j0 + j1) + 2 ^ 8 * k2)).r0 := by
          rw [show k = 2 ^ 24 * j0 + (2 ^ 16 * j1 + 2 ^ 8 * k2 + k3) by omega,
            show 2 ^ 16 * (256 * j0 + j1) + 2 ^ 8 * k2 =
              2 ^ 24 * j0 + (2 ^ 16 * j1 + 2 ^ 8 * k2) by omega,
            megolmRatchet_r0_const H R0 j0 _ (by omega),
            megolmRatchet_r0_const H R0 j0 _ (by omega)]
        have hr1 : (megolmRatchet H R0 k).r1 =
            (megolmRatchet H R0 (2 ^ 16 * (256 * j0 + j1) + 2 ^ 8 * k2)).r1 := by
          rw [show k = 2 ^ 16 * (256 * j0 + j1) + (2 ^ 8 * k2 + k3) by omega,
            megolmRatchet_r1_const H R0 (256 * j0 + j1) _ (by omega),
            megolmRatchet_r1_const H R0 (256 * j0 + j1) _ (by omega)]
        have hr2 : (megolmRatchet H R0 k).r2 =
            (megolmRatchet H R0 (2 ^ 16 * (256 * j0 + j1) + 2 ^ 8 * k2)).r2 := by
          rw [show k = 2 ^ 8 * (2 ^ 16 * j0 + 2 ^ 8 * j1 + k2) + k3 by omega,
            megolmRatchet_r2_const H R0 _ _ (by omega)]
          congr 2; omega
        have hst2 : megolmAdvance8 H (j2 - k2) (megolmRatchet H R0 k) =
            megolmRatchet H R0 (2 ^ 24 * j0 + 2 ^ 16 * j1 + 2 ^ 8 * j2) := by
          have hd : j2 - k2 = (j2 - k2 - 1) + 1 := by omega
          have h8 := megolmRatchet_advance8_eq H R0 (256 * j0 + j1) k2 j2 h2 (by omega)
          rw [show 2 ^ 24 * j0 + 2 ^ 16 * j1 + 2 ^ 8 * j2 =
              2 ^ 16 * (256 * j0 + j1) + 2 ^ 8 * j2 by omega, h8, hd, megolmAdvance8,
              megolmAdvance8, hr0, hr1, hr2]
        simp only [hd2, ↓reduceIte, hst2]
        exact hFinishFrom _ rfl
      · have hk2eq : k2 = j2 := by omega
        have hd2 : j2 - k2 = 0 := by omega
        simp only [hd2, Nat.lt_irrefl, ↓reduceIte, megolmAdvance8]
        have h1 := megolmRatchet_advance1_eq H R0 (2 ^ 16 * j0 + 2 ^ 8 * j1 + j2) k3 j3
          (by omega) (by omega)
        rw [show k = 2 ^ 8 * (2 ^ 16 * j0 + 2 ^ 8 * j1 + j2) + k3 by omega,
          show j = 2 ^ 8 * (2 ^ 16 * j0 + 2 ^ 8 * j1 + j2) + j3 by omega]
        exact h1.symm

/-- **Sharp Upper Bound (`1023`) on Megolm Fast-Forward Hash Computations**: for every 32-bit
forward advancement `0 ≤ k ≤ j < 2^32`, `megolmFastAdvanceCost k j ≤ 1023`, and equality `1023`
is achieved at `k = 0, j = 2^32 - 1`. -/
theorem megolmFastAdvanceCost_le_1023 {k j : ℕ} (hkj : k ≤ j) (hj : j < 2 ^ 32) :
    megolmFastAdvanceCost k j ≤ 1023 := by
  unfold megolmFastAdvanceCost
  dsimp only
  split_ifs <;> omega

/-- Exact cost evaluation at `k = 0, j = 2^32 - 1`. -/
theorem megolmFastAdvanceCost_max : megolmFastAdvanceCost 0 (2 ^ 32 - 1) = 1023 := by
  decide

/-! ## Lower Bound `≥ 1023` and Counterexample to `≤ 1020` (`main.tex:267,566`) -/

/-- Free term algebra generated by four initial seeds and four distinct unary hash functions
`H_0, H_1, H_2, H_3`. -/
inductive HashTerm where
  /-- Initial seed component `R_{0, idx}` (`idx ∈ Fin 4`). -/
  | init (idx : Fin 4)
  /-- Application of hash function `H_fn` to `arg`. -/
  | h (fn : Fin 4) (arg : HashTerm)
  deriving DecidableEq

/-- Depth (number of nested hash applications) of a `HashTerm`. -/
def HashTerm.depth : HashTerm → ℕ
  | .init _ => 0
  | .h _ arg => arg.depth + 1

/-- Set of all non-leaf hash applications occurring as subterms of `t`. -/
def HashTerm.hashSubterms : HashTerm → Finset HashTerm
  | .init _ => ∅
  | .h fn arg => insert (.h fn arg) arg.hashSubterms

/-- Free-algebra hash functions `(H_0, H_1, H_2, H_3)`. -/
def freeMegolmHashes : MegolmHashes HashTerm where
  h0 := .h 0
  h1 := .h 1
  h2 := .h 2
  h3 := .h 3

/-- Free-algebra initial state `R_0 = (init 0, init 1, init 2, init 3)`. -/
def freeMegolmInit : MegolmRatchetState HashTerm :=
  ⟨.init 0, .init 1, .init 2, .init 3⟩

/-- A straight-line hash-evaluation program starting from the four initial seeds `init 0..3`:
each step applies one of `H_0, H_1, H_2, H_3` to a previously computed value (or initial seed). -/
structure HashProg where
  /-- Sequence of hash evaluations `(fn, arg)` yielding `HashTerm.h fn arg`. -/
  steps : List (Fin 4 × HashTerm)
  /-- Validity: every step's argument is either an initial seed or computed by an earlier step. -/
  valid : ∀ i (hi : i < steps.length),
    (∃ idx : Fin 4, (steps[i]'hi).2 = .init idx) ∨
      ∃ j, ∃ hj : j < i, (steps[i]'hi).2 =
        .h (steps[j]'(Nat.lt_trans hj hi)).1 (steps[j]'(Nat.lt_trans hj hi)).2

/-- Finset of all hash terms computed by a `HashProg`. -/
def HashProg.computed (P : HashProg) : Finset HashTerm :=
  (P.steps.map (fun p => HashTerm.h p.1 p.2)).toFinset

/-- Predicate stating that `P` computes term `t` (either as an initial seed or in `P.computed`). -/
def HashProg.Computes (P : HashProg) (t : HashTerm) : Prop :=
  (∃ idx, t = .init idx) ∨ t ∈ P.computed

private theorem HashProg.hashSubterms_subset_computed (P : HashProg) :
    ∀ {t : HashTerm}, P.Computes t → t.hashSubterms ⊆ P.computed := by
  have hprefix : ∀ (n : ℕ) (hn : n ≤ P.steps.length) {t : HashTerm},
      (t ∈ (P.steps.take n).map (fun p => HashTerm.h p.1 p.2)) →
      t.hashSubterms ⊆ P.computed := by
    intro n
    induction n with
    | zero => intro _ _ ht; simp at ht
    | succ n ih =>
      intro hn t ht
      rw [List.take_succ_eq_append_getElem (by omega), List.map_append, List.mem_append] at ht
      rcases ht with ht | ht
      · exact ih (by omega) ht
      · simp only [List.map_cons, List.map_nil, List.mem_singleton] at ht
        subst ht
        simp only [HashTerm.hashSubterms]
        intro u hu
        rcases Finset.mem_insert.mp hu with rfl | hu
        · simp only [HashProg.computed, List.mem_toFinset, List.mem_map]
          exact ⟨P.steps[n]'(by omega), List.getElem_mem (by omega), rfl⟩
        · rcases P.valid n (by omega) with ⟨idx, harg⟩ | ⟨j, hj, harg⟩
          · rw [harg, HashTerm.hashSubterms] at hu
            exact absurd hu (Finset.notMem_empty _)
          · rw [harg] at hu
            refine ih (by omega) ?_ hu
            rw [List.mem_map]
            refine ⟨P.steps[j]'(by omega), ?_, rfl⟩
            have hmem : P.steps[j]'(by omega) = (P.steps.take n)[j]'(by simp; omega) := by
              simp
            rw [hmem]
            exact List.getElem_mem _
  intro t ht
  rcases ht with ⟨idx, rfl⟩ | ht
  · simp [HashTerm.hashSubterms]
  · simp only [HashProg.computed, List.mem_toFinset] at ht
    exact hprefix P.steps.length (le_refl _) (by simpa using ht)

private theorem HashTerm.iterate_depth (c : Fin 4) (x : HashTerm) (n : ℕ) :
    ((HashTerm.h c)^[n] x).depth = x.depth + n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', HashTerm.depth, ih]; omega

private theorem HashTerm.iterate_hashSubterms_mem (c : Fin 4) (x : HashTerm) {m n : ℕ}
    (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    (HashTerm.h c)^[m] x ∈ ((HashTerm.h c)^[n] x).hashSubterms := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [Function.iterate_succ_apply', HashTerm.hashSubterms, Finset.mem_insert]
    rcases Nat.eq_or_lt_of_le hmn with rfl | hlt
    · exact Or.inl (Function.iterate_succ_apply' _ _ _)
    · exact Or.inr (ih (by omega))

private theorem HashTerm.iterate_image_card (c : Fin 4) (x : HashTerm) (n : ℕ) :
    ((Finset.Icc 1 n).image (fun m => (HashTerm.h c)^[m] x)).card = n := by
  rw [Finset.card_image_of_injective]
  · simp
  · intro a b hab
    have hd := congrArg HashTerm.depth hab
    rw [HashTerm.iterate_depth, HashTerm.iterate_depth] at hd
    omega

private theorem megolmFastAdvance_full_succ {Val : Type u} (H : MegolmHashes Val)
    (R0 : MegolmRatchetState Val) (a0 a1 a2 a3 : ℕ) :
    let x0 := H.h0^[a0] R0.r0
    let x1 := H.h1^[a1 + 1] x0
    let x2 := H.h2^[a2 + 1] x1
    megolmAdvance1 H a3
      (megolmAdvance8 H (a2 + 1)
        (megolmAdvance16 H (a1 + 1)
          (megolmAdvance24 H (a0 + 1) R0))) =
      ⟨H.h0^[a0 + 1] R0.r0, H.h1^[a1 + 2] x0, H.h2^[a2 + 2] x1, H.h3^[a3 + 1] x2⟩ := by
  intro x0 x1 x2
  unfold megolmAdvance24 megolmAdvance16 megolmAdvance8 megolmAdvance1
  dsimp only
  have h0 : H.h0 x0 = H.h0^[a0 + 1] R0.r0 := (Function.iterate_succ_apply' H.h0 a0 R0.r0).symm
  have h1a : H.h1^[a1] (H.h1 x0) = x1 := (Function.iterate_succ_apply H.h1 a1 x0).symm
  have h1b : H.h1 x1 = H.h1^[a1 + 2] x0 := (Function.iterate_succ_apply' H.h1 (a1 + 1) x0).symm
  have h2a : H.h2^[a2] (H.h2 x1) = x2 := (Function.iterate_succ_apply H.h2 a2 x1).symm
  have h2b : H.h2 x2 = H.h2^[a2 + 2] x1 := (Function.iterate_succ_apply' H.h2 (a2 + 1) x1).symm
  have h3 : H.h3^[a3] (H.h3 x2) = H.h3^[a3 + 1] x2 := (Function.iterate_succ_apply H.h3 a3 x2).symm
  rw [h0, h1a, h1b, h2a, h2b, h3]

private theorem megolm_lower_bound_of_eq (P : HashProg) (n0 n1 n2 n3 : ℕ)
    (t0 t1 t2 t3 x0 x1 x2 : HashTerm)
    (hr0 : t0 = (HashTerm.h 0)^[n0] (.init 0))
    (hr1 : t1 = (HashTerm.h 1)^[n1] x0)
    (hr2 : t2 = (HashTerm.h 2)^[n2] x1)
    (hr3 : t3 = (HashTerm.h 3)^[n3] x2)
    (hcomp : P.Computes t0 ∧ P.Computes t1 ∧ P.Computes t2 ∧ P.Computes t3) :
    n0 + n1 + n2 + n3 ≤ P.steps.length := by
  let S0 := (Finset.Icc 1 n0).image (fun m => (HashTerm.h 0)^[m] (.init 0))
  let S1 := (Finset.Icc 1 n1).image (fun m => (HashTerm.h 1)^[m] x0)
  let S2 := (Finset.Icc 1 n2).image (fun m => (HashTerm.h 2)^[m] x1)
  let S3 := (Finset.Icc 1 n3).image (fun m => (HashTerm.h 3)^[m] x2)
  have hsub0 : S0 ⊆ P.computed := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨m, hm, rfl⟩
    have hmem : (HashTerm.h 0)^[m] (.init 0) ∈ t0.hashSubterms := by
      rw [hr0]
      exact HashTerm.iterate_hashSubterms_mem 0 (.init 0) (Finset.mem_Icc.mp hm).1
        (Finset.mem_Icc.mp hm).2
    exact P.hashSubterms_subset_computed hcomp.1 hmem
  have hsub1 : S1 ⊆ P.computed := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨m, hm, rfl⟩
    have hmem : (HashTerm.h 1)^[m] x0 ∈ t1.hashSubterms := by
      rw [hr1]
      exact HashTerm.iterate_hashSubterms_mem 1 x0 (Finset.mem_Icc.mp hm).1
        (Finset.mem_Icc.mp hm).2
    exact P.hashSubterms_subset_computed hcomp.2.1 hmem
  have hsub2 : S2 ⊆ P.computed := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨m, hm, rfl⟩
    have hmem : (HashTerm.h 2)^[m] x1 ∈ t2.hashSubterms := by
      rw [hr2]
      exact HashTerm.iterate_hashSubterms_mem 2 x1 (Finset.mem_Icc.mp hm).1
        (Finset.mem_Icc.mp hm).2
    exact P.hashSubterms_subset_computed hcomp.2.2.1 hmem
  have hsub3 : S3 ⊆ P.computed := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨m, hm, rfl⟩
    have hmem : (HashTerm.h 3)^[m] x2 ∈ t3.hashSubterms := by
      rw [hr3]
      exact HashTerm.iterate_hashSubterms_mem 3 x2 (Finset.mem_Icc.mp hm).1
        (Finset.mem_Icc.mp hm).2
    exact P.hashSubterms_subset_computed hcomp.2.2.2 hmem
  have hdisj : ∀ (c₁ c₂ : Fin 4) (y₁ y₂ : HashTerm) (m₁ m₂ : ℕ), c₁ ≠ c₂ →
      Disjoint ((Finset.Icc 1 m₁).image (fun m => (HashTerm.h c₁)^[m] y₁))
        ((Finset.Icc 1 m₂).image (fun m => (HashTerm.h c₂)^[m] y₂)) := by
    intro c₁ c₂ y₁ y₂ m₁ m₂ hne
    rw [Finset.disjoint_left]
    intro u hu₁ hu₂
    rcases Finset.mem_image.mp hu₁ with ⟨k₁, hk₁, rfl⟩
    rcases Finset.mem_image.mp hu₂ with ⟨k₂, hk₂, heq⟩
    have hk1' : 1 ≤ k₁ := (Finset.mem_Icc.mp hk₁).1
    have hk2' : 1 ≤ k₂ := (Finset.mem_Icc.mp hk₂).1
    cases k₁ with
    | zero => omega
    | succ a =>
      cases k₂ with
      | zero => omega
      | succ b =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at heq
        exact hne (HashTerm.h.inj heq).1.symm
  have hUsub : S0 ∪ (S1 ∪ (S2 ∪ S3)) ⊆ P.computed :=
    Finset.union_subset hsub0 (Finset.union_subset hsub1 (Finset.union_subset hsub2 hsub3))
  have hcardU : (S0 ∪ (S1 ∪ (S2 ∪ S3))).card = n0 + (n1 + (n2 + n3)) := by
    rw [Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
      Finset.card_union_of_disjoint]
    · rw [HashTerm.iterate_image_card, HashTerm.iterate_image_card,
        HashTerm.iterate_image_card, HashTerm.iterate_image_card]
    · exact hdisj 2 3 x1 x2 n2 n3 (by decide)
    · exact Finset.disjoint_union_right.mpr
        ⟨hdisj 1 2 x0 x1 n1 n2 (by decide), hdisj 1 3 x0 x2 n1 n3 (by decide)⟩
    · exact Finset.disjoint_union_right.mpr
        ⟨hdisj 0 1 (.init 0) x0 n0 n1 (by decide),
         Finset.disjoint_union_right.mpr
          ⟨hdisj 0 2 (.init 0) x1 n0 n2 (by decide),
           hdisj 0 3 (.init 0) x2 n0 n3 (by decide)⟩⟩
  have hlen : P.computed.card ≤ P.steps.length := by
    calc P.computed.card ≤ (P.steps.map (fun p => HashTerm.h p.1 p.2)).length :=
          List.toFinset_card_le _
      _ = P.steps.length := List.length_map _
  have hle : n0 + (n1 + (n2 + n3)) ≤ P.steps.length :=
    le_trans (hcardU ▸ Finset.card_le_card hUsub) hlen
  omega

/-- **Exact Lower Bound (`≥ 1023`) on Megolm Ratchet Advancement** (`main.tex:267,534-566`):
under the exact four-component recurrence of Appendix Section 8.1, computing all four components
of `R_{2^32 - 1}` from `R_0` in the free hash-term algebra requires at least `1023` distinct hash
evaluations (`255` calls to `H_0` and `256` calls each to `H_1, H_2, H_3`). -/
theorem megolm_advance_lower_bound_1023 (P : HashProg)
    (hcomp :
      let target := megolmRatchet freeMegolmHashes freeMegolmInit (2 ^ 32 - 1)
      P.Computes target.r0 ∧ P.Computes target.r1 ∧
      P.Computes target.r2 ∧ P.Computes target.r3) :
    1023 ≤ P.steps.length := by
  have htarget : megolmRatchet freeMegolmHashes freeMegolmInit (2 ^ 32 - 1) =
      let x0 := (HashTerm.h 0)^[254] (.init 0)
      let x1 := (HashTerm.h 1)^[255] x0
      let x2 := (HashTerm.h 2)^[255] x1
      ⟨(HashTerm.h 0)^[255] (.init 0), (HashTerm.h 1)^[256] x0,
       (HashTerm.h 2)^[256] x1, (HashTerm.h 3)^[256] x2⟩ := by
    rw [(megolmFastAdvance_eq freeMegolmHashes freeMegolmInit (Nat.zero_le _)).symm]
    have hdiv : (2 ^ 32 - 1) / 2 ^ 24 = 255 ∧ ((2 ^ 32 - 1) / 2 ^ 16) % 256 = 255 ∧
        ((2 ^ 32 - 1) / 2 ^ 8) % 256 = 255 ∧ (2 ^ 32 - 1) % 256 = 255 := by decide
    unfold megolmFastAdvance
    dsimp only
    rw [hdiv.1, hdiv.2.1, hdiv.2.2.1, hdiv.2.2.2]
    simp only [Nat.zero_div, Nat.sub_zero, Nat.zero_lt_succ, ↓reduceIte, true_or]
    have hfull := megolmFastAdvance_full_succ freeMegolmHashes freeMegolmInit 254 254 254 255
    have hf0 : freeMegolmHashes.h0 = HashTerm.h 0 := rfl
    have hf1 : freeMegolmHashes.h1 = HashTerm.h 1 := rfl
    have hf2 : freeMegolmHashes.h2 = HashTerm.h 2 := rfl
    have hf3 : freeMegolmHashes.h3 = HashTerm.h 3 := rfl
    have hi0 : freeMegolmInit.r0 = HashTerm.init 0 := rfl
    rw [hf0, hf1, hf2, hf3, hi0] at hfull
    exact hfull
  have hr0 : (megolmRatchet freeMegolmHashes freeMegolmInit (2 ^ 32 - 1)).r0 =
      (HashTerm.h 0)^[255] (.init 0) := by rw [htarget]
  have hr1 : (megolmRatchet freeMegolmHashes freeMegolmInit (2 ^ 32 - 1)).r1 =
      (HashTerm.h 1)^[256] ((HashTerm.h 0)^[254] (.init 0)) := by rw [htarget]
  have hr2 : (megolmRatchet freeMegolmHashes freeMegolmInit (2 ^ 32 - 1)).r2 =
      (HashTerm.h 2)^[256] ((HashTerm.h 1)^[255] ((HashTerm.h 0)^[254] (.init 0))) := by
    rw [htarget]
  have hr3 : (megolmRatchet freeMegolmHashes freeMegolmInit (2 ^ 32 - 1)).r3 =
      (HashTerm.h 3)^[256] ((HashTerm.h 2)^[255] ((HashTerm.h 1)^[255]
        ((HashTerm.h 0)^[254] (.init 0)))) := by rw [htarget]
  exact megolm_lower_bound_of_eq P 255 256 256 256 _ _ _ _ _ _ _ hr0 hr1 hr2 hr3 hcomp

/-- **Compiling Counterexample to the `≤ 1020` Claim** (`main.tex:267,566`): no straight-line
hash-evaluation program computes `R_{2^32 - 1}` from `R_0` in `≤ 1020` hash computations. -/
theorem megolm_advance_not_le_1020 :
    ¬ ∃ P : HashProg,
      let target := megolmRatchet freeMegolmHashes freeMegolmInit (2 ^ 32 - 1)
      P.Computes target.r0 ∧ P.Computes target.r1 ∧
      P.Computes target.r2 ∧ P.Computes target.r3 ∧
      P.steps.length ≤ 1020 := by
  rintro ⟨P, h0, h1, h2, h3, hle⟩
  have hge := megolm_advance_lower_bound_1023 P ⟨h0, h1, h2, h3⟩
  omega

/-! ## Symbolic Dolev-Yao Embedding, Compromise Propagation & Forward Secrecy -/

/-- Domain-separated Megolm ratchet hash `H_c(x) = HASH((pubConst (200 + c), x))` in `Term Atom`. -/
@[expose] def megolmHashTerm {Atom : Type u} (c : Fin 4) (x : Term Atom) : Term Atom :=
  .hash (.pair (.pubConst (200 + c.val)) x)

/-- Symbolic Dolev-Yao `MegolmHashes` instance over `Term Atom`. -/
@[expose] def megolmTermHashes {Atom : Type u} : MegolmHashes (Term Atom) where
  h0 := megolmHashTerm 0
  h1 := megolmHashTerm 1
  h2 := megolmHashTerm 2
  h3 := megolmHashTerm 3

/-- Complete Megolm ratchet state serialized as a 4-tuple `(r0, r1, r2, r3)`. -/
@[expose] def MegolmRatchetState.toTerm {Atom : Type u}
    (st : MegolmRatchetState (Term Atom)) : Term Atom :=
  .pair4 st.r0 st.r1 st.r2 st.r3

/-- Encryption key derived by hashing the complete four-component ratchet state (`main.tex:566`). -/
@[expose] def megolmKeyOfState {Atom : Type u}
    (st : MegolmRatchetState (Term Atom)) : Term Atom :=
  .hash st.toTerm

@[simp] theorem tag_megolmHashTerm {Atom : Type u} (c : Fin 4) (x : Term Atom) :
    (megolmHashTerm c x).tag = .hash := Term.tag_hash _

@[simp] theorem tag_megolmKeyOfState {Atom : Type u} (st : MegolmRatchetState (Term Atom)) :
    (megolmKeyOfState st).tag = .hash := Term.tag_hash _

/-- **Future compromise from ratchet leakage (`main.tex:423-425,566`)**: if the Dolev-Yao intruder
can derive all four components of `R_k`, then for every `j ≥ k` the intruder can derive all four
components of `R_j` and the Megolm encryption key `megolmKeyOfState R_j`. -/
theorem megolmRatchet_compromise_future {Atom : Type u} {K : Set (Term Atom)}
    (R0 : MegolmRatchetState (Term Atom)) {k j : ℕ} (hkj : k ≤ j)
    (h0 : Derives K (megolmRatchet megolmTermHashes R0 k).r0)
    (h1 : Derives K (megolmRatchet megolmTermHashes R0 k).r1)
    (h2 : Derives K (megolmRatchet megolmTermHashes R0 k).r2)
    (h3 : Derives K (megolmRatchet megolmTermHashes R0 k).r3) :
    let stj := megolmRatchet megolmTermHashes R0 j
    Derives K stj.r0 ∧ Derives K stj.r1 ∧ Derives K stj.r2 ∧ Derives K stj.r3 ∧
      Derives K (megolmKeyOfState stj) := by
  have hstep : ∀ (n : ℕ) (st : MegolmRatchetState (Term Atom)),
      Derives K st.r0 → Derives K st.r1 → Derives K st.r2 → Derives K st.r3 →
      let st' := megolmStep megolmTermHashes n st
      Derives K st'.r0 ∧ Derives K st'.r1 ∧ Derives K st'.r2 ∧ Derives K st'.r3 := by
    intro n st d0 d1 d2 d3
    have hh : ∀ (c : Fin 4) {x : Term Atom}, Derives K x → Derives K (megolmHashTerm c x) :=
      fun c _ hx => .hash (.pair (.pubConst _) hx)
    unfold megolmStep
    split_ifs
    · exact ⟨hh 0 d0, hh 1 d0, hh 2 d0, hh 3 d0⟩
    · exact ⟨d0, hh 1 d1, hh 2 d1, hh 3 d1⟩
    · exact ⟨d0, d1, hh 2 d2, hh 3 d2⟩
    · exact ⟨d0, d1, d2, hh 3 d3⟩
  have hind : ∀ d : ℕ,
      let st := megolmRatchet megolmTermHashes R0 (k + d)
      Derives K st.r0 ∧ Derives K st.r1 ∧ Derives K st.r2 ∧ Derives K st.r3 := by
    intro d
    induction d with
    | zero => exact ⟨h0, h1, h2, h3⟩
    | succ d ih =>
      rw [show k + (d + 1) = (k + d) + 1 by omega, megolmRatchet_succ]
      exact hstep _ _ ih.1 ih.2.1 ih.2.2.1 ih.2.2.2
  have hres := hind (j - k)
  rw [Nat.add_sub_cancel' hkj] at hres
  exact ⟨hres.1, hres.2.1, hres.2.2.1, hres.2.2.2,
    .hash (Derives.pair4 hres.1 hres.2.1 hres.2.2.1 hres.2.2.2)⟩

/-! ## Forward Secrecy of the Four-Component Megolm Ratchet (`main.tex:404,566`) -/

/-- Ancestor relation along Megolm ratchet hash steps: `RatchetSubterm target u` means `u` is
reachable from `target` by peeling off `megolmHashTerm` layers. -/
private inductive RatchetSubterm {Atom : Type u} (target : Term Atom) : Term Atom → Prop where
  | refl : RatchetSubterm target target
  | step (c : Fin 4) {x : Term Atom} :
      RatchetSubterm target (megolmHashTerm c x) → RatchetSubterm target x

private theorem RatchetSubterm.size_le {Atom : Type u} {target u : Term Atom}
    (h : RatchetSubterm target u) : u.size ≤ target.size := by
  induction h with
  | refl => exact le_refl _
  | step c _ ih =>
    simp only [megolmHashTerm, Term.size_hash, Term.size_pair, Term.size_pubConst] at ih
    omega

private theorem RatchetSubterm.not_hash_of_not {Atom : Type u} {target x : Term Atom}
    (c : Fin 4) (h : ¬ RatchetSubterm target x) :
    ¬ RatchetSubterm target (megolmHashTerm c x) :=
  fun hh => h (.step c hh)

private theorem RatchetSubterm.of_step_ne {Atom : Type u} {x y : Term Atom} {c : Fin 4}
    (h : RatchetSubterm (megolmHashTerm c x) y) (hne : y ≠ megolmHashTerm c x) :
    RatchetSubterm x y := by
  have haux : ∀ {t u : Term Atom}, RatchetSubterm t u → t = megolmHashTerm c x →
      u ≠ megolmHashTerm c x → RatchetSubterm x u := by
    intro t u hsub
    induction hsub with
    | refl => intro ht hne'; exact absurd ht hne'
    | step c' hprev ih =>
      intro ht _
      classical
      rename_i x' _
      by_cases heq : megolmHashTerm c' x' = megolmHashTerm c x
      · injection heq with hpair
        injection hpair with _ hx
        subst hx
        exact .refl
      · exact .step c' (ih ht heq)
  exact haux h rfl hne

private theorem megolmHashTerm_size_gt {Atom : Type u} (c : Fin 4) (x : Term Atom) :
    x.size < (megolmHashTerm c x).size := by
  simp only [megolmHashTerm, Term.size_hash, Term.size_pair, Term.size_pubConst]; omega

private theorem megolmHashTerm_ne_of_fin_ne {Atom : Type u} {c₁ c₂ : Fin 4} {x y : Term Atom}
    (hne : c₁ ≠ c₂) : megolmHashTerm c₁ x ≠ megolmHashTerm c₂ y := by
  intro heq
  injection heq with hpair
  injection hpair with htag _
  injection htag with hval
  exact hne (Fin.ext (by omega))

private theorem not_ratchetSubterm_hash_of_ne {Atom : Type u} {c₁ c₂ : Fin 4} {x : Term Atom}
    (hne : c₁ ≠ c₂) : ¬ RatchetSubterm (megolmHashTerm c₂ x) (megolmHashTerm c₁ x) := by
  intro h
  have hsub := RatchetSubterm.of_step_ne h (megolmHashTerm_ne_of_fin_ne hne)
  have hle := hsub.size_le
  have hlt := megolmHashTerm_size_gt c₁ x
  omega

/-- Component-head invariant: for every `i`, `R_{i, c}` is either an initial atom or a
`megolmHashTerm c` with matching index `c`. -/
private theorem megolmRatchet_head_inv {Atom : Type u} (s0 s1 s2 s3 : Atom) (i : ℕ) :
    let st := megolmRatchet megolmTermHashes ⟨.atom s0, .atom s1, .atom s2, .atom s3⟩ i
    (st.r0 = .atom s0 ∨ ∃ x, st.r0 = megolmHashTerm 0 x) ∧
    (st.r1 = .atom s1 ∨ ∃ x, st.r1 = megolmHashTerm 1 x) ∧
    (st.r2 = .atom s2 ∨ ∃ x, st.r2 = megolmHashTerm 2 x) ∧
    (st.r3 = .atom s3 ∨ ∃ x, st.r3 = megolmHashTerm 3 x) := by
  induction i with
  | zero => exact ⟨Or.inl rfl, Or.inl rfl, Or.inl rfl, Or.inl rfl⟩
  | succ i ih =>
    simp only [megolmRatchet_succ, megolmStep, megolmTermHashes]
    split_ifs
    · exact ⟨Or.inr ⟨_, rfl⟩, Or.inr ⟨_, rfl⟩, Or.inr ⟨_, rfl⟩, Or.inr ⟨_, rfl⟩⟩
    · exact ⟨ih.1, Or.inr ⟨_, rfl⟩, Or.inr ⟨_, rfl⟩, Or.inr ⟨_, rfl⟩⟩
    · exact ⟨ih.1, ih.2.1, Or.inr ⟨_, rfl⟩, Or.inr ⟨_, rfl⟩⟩
    · exact ⟨ih.1, ih.2.1, ih.2.2.1, Or.inr ⟨_, rfl⟩⟩

private theorem megolmRatchet_head_ne_hash {Atom : Type u} {s : Atom} {c₁ c₂ : Fin 4}
    {t x : Term Atom} (ht : t = .atom s ∨ ∃ y, t = megolmHashTerm c₁ y) (hne : c₁ ≠ c₂) :
    t ≠ megolmHashTerm c₂ x := by
  rcases ht with rfl | ⟨y, rfl⟩
  · intro h; cases h
  · exact megolmHashTerm_ne_of_fin_ne hne

/-- Pairwise anti-subterm invariant: at every index `i`, no slower component `R_{i, a}` (`a < b`)
is ever a `RatchetSubterm` of a faster component `R_{i, b}`. -/
private theorem megolmRatchet_pairwise_non_subterm {Atom : Type u} (s0 s1 s2 s3 : Atom)
    (hnodup : [s0, s1, s2, s3].Nodup) (i : ℕ) :
    let st := megolmRatchet megolmTermHashes ⟨.atom s0, .atom s1, .atom s2, .atom s3⟩ i
    ¬ RatchetSubterm st.r1 st.r0 ∧ ¬ RatchetSubterm st.r2 st.r0 ∧ ¬ RatchetSubterm st.r3 st.r0 ∧
    ¬ RatchetSubterm st.r2 st.r1 ∧ ¬ RatchetSubterm st.r3 st.r1 ∧
    ¬ RatchetSubterm st.r3 st.r2 := by
  have hne : s0 ≠ s1 ∧ s0 ≠ s2 ∧ s0 ≠ s3 ∧ s1 ≠ s2 ∧ s1 ≠ s3 ∧ s2 ≠ s3 := by
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true,
      and_true] at hnodup
    exact ⟨hnodup.1.1, hnodup.1.2.1, hnodup.1.2.2, hnodup.2.1.1, hnodup.2.1.2, hnodup.2.2.1⟩
  have hatom : ∀ {a b : Atom}, a ≠ b → ¬ RatchetSubterm (Term.atom b) (.atom a) := by
    intro a b hab h
    cases h with
    | refl => exact hab rfl
    | step c hp =>
      have hle := hp.size_le
      have hlt := megolmHashTerm_size_gt c (.atom a)
      simp only [Term.size_atom] at hle hlt
      omega
  induction i with
  | zero =>
    exact ⟨hatom hne.1, hatom hne.2.1, hatom hne.2.2.1,
      hatom hne.2.2.2.1, hatom hne.2.2.2.2.1, hatom hne.2.2.2.2.2⟩
  | succ i ih =>
    have hhead := megolmRatchet_head_inv s0 s1 s2 s3 i
    simp only [megolmRatchet_succ, megolmStep, megolmTermHashes]
    split_ifs
    · exact ⟨not_ratchetSubterm_hash_of_ne (by decide),
        not_ratchetSubterm_hash_of_ne (by decide),
        not_ratchetSubterm_hash_of_ne (by decide),
        not_ratchetSubterm_hash_of_ne (by decide),
        not_ratchetSubterm_hash_of_ne (by decide),
        not_ratchetSubterm_hash_of_ne (by decide)⟩
    · refine ⟨fun h => ih.1 (RatchetSubterm.of_step_ne h
          (megolmRatchet_head_ne_hash hhead.1 (by decide))),
        fun h => ih.1 (RatchetSubterm.of_step_ne h
          (megolmRatchet_head_ne_hash hhead.1 (by decide))),
        fun h => ih.1 (RatchetSubterm.of_step_ne h
          (megolmRatchet_head_ne_hash hhead.1 (by decide))),
        not_ratchetSubterm_hash_of_ne (by decide),
        not_ratchetSubterm_hash_of_ne (by decide),
        not_ratchetSubterm_hash_of_ne (by decide)⟩
    · refine ⟨ih.1,
        fun h => ih.2.1 (RatchetSubterm.of_step_ne h
          (megolmRatchet_head_ne_hash hhead.1 (by decide))),
        fun h => ih.2.1 (RatchetSubterm.of_step_ne h
          (megolmRatchet_head_ne_hash hhead.1 (by decide))),
        fun h => ih.2.2.2.1 (RatchetSubterm.of_step_ne h
          (megolmRatchet_head_ne_hash hhead.2.1 (by decide))),
        fun h => ih.2.2.2.1 (RatchetSubterm.of_step_ne h
          (megolmRatchet_head_ne_hash hhead.2.1 (by decide))),
        not_ratchetSubterm_hash_of_ne (by decide)⟩
    · refine ⟨ih.1, ih.2.1,
        fun h => ih.2.2.1 (RatchetSubterm.of_step_ne h
          (megolmRatchet_head_ne_hash hhead.1 (by decide))),
        ih.2.2.2.1,
        fun h => ih.2.2.2.2.1 (RatchetSubterm.of_step_ne h
          (megolmRatchet_head_ne_hash hhead.2.1 (by decide))),
        fun h => ih.2.2.2.2.2 (RatchetSubterm.of_step_ne h
          (megolmRatchet_head_ne_hash hhead.2.2.1 (by decide)))⟩

/-- At any future step `j > i`, there exists a component `target` of `R_i` (namely the component
that advanced at step `i + 1`) such that none of the four components of `R_j` is a
`RatchetSubterm` of `target`. -/
private theorem megolmRatchet_exists_protected_component {Atom : Type u} (s0 s1 s2 s3 : Atom)
    (hnodup : [s0, s1, s2, s3].Nodup) {i j : ℕ} (hij : i < j) :
    let R0 : MegolmRatchetState (Term Atom) := ⟨.atom s0, .atom s1, .atom s2, .atom s3⟩
    let sti := megolmRatchet megolmTermHashes R0 i
    let stj := megolmRatchet megolmTermHashes R0 j
    ∃ target : Term Atom,
      (target = sti.r0 ∨ target = sti.r1 ∨ target = sti.r2 ∨ target = sti.r3) ∧
      ¬ RatchetSubterm target stj.r0 ∧ ¬ RatchetSubterm target stj.r1 ∧
      ¬ RatchetSubterm target stj.r2 ∧ ¬ RatchetSubterm target stj.r3 := by
  intro R0 sti stj
  have hpair := megolmRatchet_pairwise_non_subterm s0 s1 s2 s3 hnodup i
  have hnot_hash : ∀ (c : Fin 4) (x : Term Atom), ¬ RatchetSubterm x (megolmHashTerm c x) := by
    intro c x h
    have hle := h.size_le
    have hlt := megolmHashTerm_size_gt c x
    omega
  have hbase : ∃ target : Term Atom,
      (target = sti.r0 ∨ target = sti.r1 ∨ target = sti.r2 ∨ target = sti.r3) ∧
      let st1 := megolmRatchet megolmTermHashes R0 (i + 1)
      ¬ RatchetSubterm target st1.r0 ∧ ¬ RatchetSubterm target st1.r1 ∧
      ¬ RatchetSubterm target st1.r2 ∧ ¬ RatchetSubterm target st1.r3 := by
    simp only [megolmRatchet_succ, megolmStep, megolmTermHashes]
    split_ifs
    · exact ⟨sti.r0, Or.inl rfl, hnot_hash 0 _, hnot_hash 1 _, hnot_hash 2 _, hnot_hash 3 _⟩
    · exact ⟨sti.r1, Or.inr (Or.inl rfl), hpair.1, hnot_hash 1 _, hnot_hash 2 _, hnot_hash 3 _⟩
    · exact ⟨sti.r2, Or.inr (Or.inr (Or.inl rfl)),
        hpair.2.1, hpair.2.2.2.1, hnot_hash 2 _, hnot_hash 3 _⟩
    · exact ⟨sti.r3, Or.inr (Or.inr (Or.inr rfl)),
        hpair.2.2.1, hpair.2.2.2.2.1, hpair.2.2.2.2.2, hnot_hash 3 _⟩
  rcases hbase with ⟨target, hmem, h0, h1, h2, h3⟩
  refine ⟨target, hmem, ?_⟩
  have hstep : ∀ d : ℕ,
      let st := megolmRatchet megolmTermHashes R0 (i + 1 + d)
      ¬ RatchetSubterm target st.r0 ∧ ¬ RatchetSubterm target st.r1 ∧
      ¬ RatchetSubterm target st.r2 ∧ ¬ RatchetSubterm target st.r3 := by
    intro d
    induction d with
    | zero => exact ⟨h0, h1, h2, h3⟩
    | succ d ih =>
      rw [show i + 1 + (d + 1) = (i + 1 + d) + 1 by omega, megolmRatchet_succ, megolmStep,
        megolmTermHashes]
      split_ifs
      · exact ⟨RatchetSubterm.not_hash_of_not 0 ih.1, RatchetSubterm.not_hash_of_not 1 ih.1,
          RatchetSubterm.not_hash_of_not 2 ih.1, RatchetSubterm.not_hash_of_not 3 ih.1⟩
      · exact ⟨ih.1, RatchetSubterm.not_hash_of_not 1 ih.2.1,
          RatchetSubterm.not_hash_of_not 2 ih.2.1, RatchetSubterm.not_hash_of_not 3 ih.2.1⟩
      · exact ⟨ih.1, ih.2.1, RatchetSubterm.not_hash_of_not 2 ih.2.2.1,
          RatchetSubterm.not_hash_of_not 3 ih.2.2.1⟩
      · exact ⟨ih.1, ih.2.1, ih.2.2.1, RatchetSubterm.not_hash_of_not 3 ih.2.2.2⟩
  have hres := hstep (j - (i + 1))
  rw [show i + 1 + (j - (i + 1)) = j by omega] at hres
  exact hres

private def megolmFSForbid {Atom : Type u} (R0 : MegolmRatchetState (Term Atom))
    (target : Term Atom) (i : ℕ) (mi : Atom) (t : Term Atom) : Prop :=
  (∃ u, DHEquiv t u ∧ RatchetSubterm target u) ∨
    DHEquiv t (megolmKeyOfState (megolmRatchet megolmTermHashes R0 i)) ∨
    DHEquiv t (.atom mi)

private theorem RatchetSubterm.is_atom_or_hash {Atom : Type u} {s0 s1 s2 s3 : Atom} {i : ℕ}
    {target u : Term Atom}
    (ht : target = (megolmRatchet megolmTermHashes
        ⟨.atom s0, .atom s1, .atom s2, .atom s3⟩ i).r0 ∨
      target = (megolmRatchet megolmTermHashes
        ⟨.atom s0, .atom s1, .atom s2, .atom s3⟩ i).r1 ∨
      target = (megolmRatchet megolmTermHashes
        ⟨.atom s0, .atom s1, .atom s2, .atom s3⟩ i).r2 ∨
      target = (megolmRatchet megolmTermHashes
        ⟨.atom s0, .atom s1, .atom s2, .atom s3⟩ i).r3)
    (hsub : RatchetSubterm target u) :
    (∃ a ∈ [s0, s1, s2, s3], u = .atom a) ∨
      ∃ (c : Fin 4) (x : Term Atom), u = megolmHashTerm c x := by
  have hall : ∀ n,
      let st := megolmRatchet megolmTermHashes ⟨.atom s0, .atom s1, .atom s2, .atom s3⟩ n
      (∀ v, RatchetSubterm st.r0 v →
        (∃ a ∈ [s0, s1, s2, s3], v = .atom a) ∨ ∃ c x, v = megolmHashTerm c x) ∧
      (∀ v, RatchetSubterm st.r1 v →
        (∃ a ∈ [s0, s1, s2, s3], v = .atom a) ∨ ∃ c x, v = megolmHashTerm c x) ∧
      (∀ v, RatchetSubterm st.r2 v →
        (∃ a ∈ [s0, s1, s2, s3], v = .atom a) ∨ ∃ c x, v = megolmHashTerm c x) ∧
      (∀ v, RatchetSubterm st.r3 v →
        (∃ a ∈ [s0, s1, s2, s3], v = .atom a) ∨ ∃ c x, v = megolmHashTerm c x) := by
    intro n
    have hstepLift : ∀ (c : Fin 4) {x : Term Atom},
        (∀ v, RatchetSubterm x v →
          (∃ a ∈ [s0, s1, s2, s3], v = .atom a) ∨ ∃ c' y, v = megolmHashTerm c' y) →
        ∀ v, RatchetSubterm (megolmHashTerm c x) v →
          (∃ a ∈ [s0, s1, s2, s3], v = .atom a) ∨ ∃ c' y, v = megolmHashTerm c' y := by
      intro c x hx v hv
      classical
      by_cases heq : v = megolmHashTerm c x
      · exact Or.inr ⟨c, x, heq⟩
      · exact hx v (RatchetSubterm.of_step_ne hv heq)
    have hatomBase : ∀ a ∈ [s0, s1, s2, s3], ∀ v, RatchetSubterm (Term.atom a) v →
        (∃ b ∈ [s0, s1, s2, s3], v = .atom b) ∨ ∃ c x, v = megolmHashTerm c x := by
      intro a ha v hv
      cases hv with
      | refl => exact Or.inl ⟨a, ha, rfl⟩
      | step c hp =>
        have hle := hp.size_le
        have hgt : 1 < (megolmHashTerm c v).size := by
          simp only [megolmHashTerm, Term.size_hash, Term.size_pair, Term.size_pubConst]; omega
        simp only [Term.size_atom] at hle
        omega
    induction n with
    | zero =>
      exact ⟨hatomBase s0 (by simp), hatomBase s1 (by simp),
        hatomBase s2 (by simp), hatomBase s3 (by simp)⟩
    | succ n ih =>
      simp only [megolmRatchet_succ, megolmStep, megolmTermHashes]
      split_ifs
      · exact ⟨hstepLift 0 ih.1, hstepLift 1 ih.1, hstepLift 2 ih.1, hstepLift 3 ih.1⟩
      · exact ⟨ih.1, hstepLift 1 ih.2.1, hstepLift 2 ih.2.1, hstepLift 3 ih.2.1⟩
      · exact ⟨ih.1, ih.2.1, hstepLift 2 ih.2.2.1, hstepLift 3 ih.2.2.1⟩
      · exact ⟨ih.1, ih.2.1, ih.2.2.1, hstepLift 3 ih.2.2.2⟩
  rcases ht with rfl | rfl | rfl | rfl
  · exact (hall i).1 u hsub
  · exact (hall i).2.1 u hsub
  · exact (hall i).2.2.1 u hsub
  · exact (hall i).2.2.2 u hsub

/-- Predicate identifying terms built exclusively from atoms and Megolm hash applications
`megolmHashTerm c` (containing no Diffie-Hellman exponentiations). -/
private inductive IsRatchetTerm {Atom : Type u} : Term Atom → Prop where
  | atom (a : Atom) : IsRatchetTerm (.atom a)
  | hash (c : Fin 4) {x : Term Atom} : IsRatchetTerm x → IsRatchetTerm (megolmHashTerm c x)

private theorem IsRatchetTerm.eq_of_dhEquiv {Atom : Type u} {u v : Term Atom}
    (hu : IsRatchetTerm u) (hv : IsRatchetTerm v) (heq : DHEquiv u v) : u = v := by
  induction hu generalizing v with
  | atom a =>
    cases hv with
    | atom b => exact congrArg Term.atom (DHEquiv.atom_inj heq)
    | hash _ _ => exact absurd heq (DHEquiv.not_of_tag_ne (by simp [megolmHashTerm]))
  | hash c₁ _ ih =>
    cases hv with
    | atom _ => exact absurd heq (DHEquiv.not_of_tag_ne (by simp [megolmHashTerm]))
    | hash c₂ hx₂ =>
      obtain ⟨htag, hx⟩ := DHEquiv.pair_inj (DHEquiv.hash_inj heq)
      have hc : c₁ = c₂ := Fin.ext (by have := DHEquiv.pubConst_inj htag; omega)
      subst hc
      rw [ih hx₂ hx]

private theorem IsRatchetTerm.tag_ne_pubConst {Atom : Type u} {u : Term Atom}
    (hu : IsRatchetTerm u) : u.tag ≠ .pubConst := by
  cases hu <;> simp [megolmHashTerm]

private theorem megolmRatchet_isRatchetTerm {Atom : Type u} (s0 s1 s2 s3 : Atom) (n : ℕ) :
    let st := megolmRatchet megolmTermHashes ⟨.atom s0, .atom s1, .atom s2, .atom s3⟩ n
    IsRatchetTerm st.r0 ∧ IsRatchetTerm st.r1 ∧ IsRatchetTerm st.r2 ∧ IsRatchetTerm st.r3 := by
  induction n with
  | zero => exact ⟨.atom _, .atom _, .atom _, .atom _⟩
  | succ n ih =>
    simp only [megolmRatchet_succ, megolmStep, megolmTermHashes]
    split_ifs
    · exact ⟨.hash 0 ih.1, .hash 1 ih.1, .hash 2 ih.1, .hash 3 ih.1⟩
    · exact ⟨ih.1, .hash 1 ih.2.1, .hash 2 ih.2.1, .hash 3 ih.2.1⟩
    · exact ⟨ih.1, ih.2.1, .hash 2 ih.2.2.1, .hash 3 ih.2.2.1⟩
    · exact ⟨ih.1, ih.2.1, ih.2.2.1, .hash 3 ih.2.2.2⟩

private theorem RatchetSubterm.isRatchetTerm {Atom : Type u} {target u : Term Atom}
    (ht : IsRatchetTerm target) (hsub : RatchetSubterm target u) : IsRatchetTerm u := by
  induction hsub with
  | refl => exact ht
  | step c _ ih =>
    rename_i x _
    have haux : ∀ y, IsRatchetTerm y → y = megolmHashTerm c x → IsRatchetTerm x := by
      intro y hy heq
      cases hy with
      | atom _ => cases heq
      | hash c' hx' =>
        injection heq with hpair
        injection hpair with _ hx
        subst hx
        exact hx'
    exact haux _ ih rfl

/-- **Extended Four-Component Megolm Ratchet Forward Secrecy** (`main.tex:404,566`): given four
distinct initial seed atoms `s0, s1, s2, s3` and a distinct plaintext atom `mi`, leaking the
complete ratchet state `R_j` at ANY future index `j > i` together with `AEAD_ENC(K_i, m_i, ad)`,
any additional ciphertexts encrypting other plaintexts `m ∉ [s0, s1, s2, s3, mi]`, any signatures,
arbitrary public keys, and attacker atoms never allows deriving `K_i` or `m_i`. -/
theorem megolmRatchet_forward_secrecy_with_traffic {Atom : Type u} (s0 s1 s2 s3 mi : Atom)
    (hnodup : [s0, s1, s2, s3, mi].Nodup) (attackerAtoms : Set Atom)
    (extraPub extraTraffic : Set (Term Atom))
    (hpub : ∀ p ∈ extraPub, ∃ x, p = .pubKey x)
    (htraffic : ∀ t ∈ extraTraffic,
      (∃ k m ad, t = .aeadEnc k (.atom m) ad ∧ m ∉ [s0, s1, s2, s3, mi]) ∨
      (∃ sk m, t = .sign sk m))
    (hseeds : ∀ a ∈ [s0, s1, s2, s3], a ∉ attackerAtoms) (hmiAtt : mi ∉ attackerAtoms)
    (ad : Term Atom) {i j : ℕ} (hij : i < j) :
    let R0 : MegolmRatchetState (Term Atom) := ⟨.atom s0, .atom s1, .atom s2, .atom s3⟩
    let sti := megolmRatchet megolmTermHashes R0 i
    let stj := megolmRatchet megolmTermHashes R0 j
    let K : Set (Term Atom) :=
      (Term.atom '' attackerAtoms) ∪ extraPub ∪ extraTraffic ∪
      {stj.r0, stj.r1, stj.r2, stj.r3,
       .aeadEnc (megolmKeyOfState sti) (.atom mi) ad}
    ¬ Derives K (megolmKeyOfState sti) ∧ ¬ Derives K (.atom mi) := by
  intro R0 sti stj K
  have hnodup4 : [s0, s1, s2, s3].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true,
      and_true] at hnodup ⊢
    exact ⟨⟨hnodup.1.1, hnodup.1.2.1, hnodup.1.2.2.1⟩,
      ⟨hnodup.2.1.1, hnodup.2.1.2.1⟩, hnodup.2.2.1.1, trivial, List.nodup_nil⟩
  have hseedNeMi : ∀ a ∈ [s0, s1, s2, s3], a ≠ mi := by
    simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil, not_false_eq_true,
      and_true] at hnodup
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact hnodup.1.2.2.2
    · rcases List.mem_cons.mp ha with rfl | ha
      · exact hnodup.2.1.2.2
      · rcases List.mem_cons.mp ha with rfl | ha
        · exact hnodup.2.2.1.2
        · rcases List.mem_cons.mp ha with rfl | ha
          · exact hnodup.2.2.2.1
          · exact False.elim (List.not_mem_nil ha)
  obtain ⟨target, htargetMem, hnr0, hnr1, hnr2, hnr3⟩ :=
    megolmRatchet_exists_protected_component s0 s1 s2 s3 hnodup4 hij
  have hRTi := megolmRatchet_isRatchetTerm s0 s1 s2 s3 i
  have hRTj := megolmRatchet_isRatchetTerm s0 s1 s2 s3 j
  have hRTtarget : IsRatchetTerm target := by
    rcases htargetMem with rfl | rfl | rfl | rfl
    · exact hRTi.1
    · exact hRTi.2.1
    · exact hRTi.2.2.1
    · exact hRTi.2.2.2
  have htag : ∀ {t : Term Atom}, megolmFSForbid R0 target i mi t →
      t.tag = .atom ∨ t.tag = .hash := by
    intro t h
    rcases h with ⟨u, heq, hsub⟩ | heq | heq
    · rcases RatchetSubterm.is_atom_or_hash htargetMem hsub with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
      · exact Or.inl (heq.tag_eq.trans (Term.tag_atom _))
      · exact Or.inr (heq.tag_eq.trans (Term.tag_hash _))
    · exact Or.inr (heq.tag_eq.trans (Term.tag_hash _))
    · exact Or.inl (heq.tag_eq.trans (Term.tag_atom _))
  have hnotTag : ∀ {t : Term Atom}, t.tag ≠ .atom → t.tag ≠ .hash →
      ¬ megolmFSForbid R0 target i mi t :=
    fun ha hh h => (htag h).elim ha hh
  have hEquiv : ∀ {t₁ t₂ : Term Atom}, DHEquiv t₁ t₂ →
      megolmFSForbid R0 target i mi t₁ → megolmFSForbid R0 target i mi t₂ := by
    intro t₁ t₂ heq h
    rcases h with ⟨u, h, hsub⟩ | h | h
    · exact Or.inl ⟨u, heq.symm.trans h, hsub⟩
    · exact Or.inr (Or.inl (heq.symm.trans h))
    · exact Or.inr (Or.inr (heq.symm.trans h))
  let S : ForbiddenSpec Atom := {
    forbid := megolmFSForbid R0 target i mi
    equiv_closed := hEquiv
    not_pubConst := fun _ => hnotTag (by simp) (by simp)
    not_gen := hnotTag (by simp) (by simp)
    not_pair := fun _ _ => hnotTag (by simp) (by simp)
    dhExp_closed := fun h => absurd h (hnotTag (by simp) (by simp))
    hash_closed := fun {x} h => by
      rcases h with ⟨u, heq, hsub⟩ | heq | heq
      · rcases RatchetSubterm.is_atom_or_hash htargetMem hsub with ⟨_, _, rfl⟩ | ⟨c, y, rfl⟩
        · exact absurd heq (DHEquiv.not_of_tag_ne (by simp))
        · have harg := DHEquiv.hash_inj heq
          have hunsafe : ¬ Safe (megolmFSForbid R0 target i mi)
              (.pair (.pubConst (200 + c.val)) y) :=
            Safe.not_pair_right (Safe.not_of_forbid (Or.inl ⟨y, .refl _, .step c hsub⟩))
          exact Safe.not_of_equiv hEquiv harg.symm hunsafe
      · have harg := DHEquiv.hash_inj heq
        have htargetUnsafe : ¬ Safe (megolmFSForbid R0 target i mi) target :=
          Safe.not_of_forbid (Or.inl ⟨target, .refl _, .refl⟩)
        have hstUnsafe : ¬ Safe (megolmFSForbid R0 target i mi) sti.toTerm := by
          unfold MegolmRatchetState.toTerm
          rcases htargetMem with h | h | h | h
          · rw [← h]; exact Safe.not_pair_left htargetUnsafe
          · rw [← h]; exact Safe.not_pair_right (Safe.not_pair_left htargetUnsafe)
          · rw [← h]
            exact Safe.not_pair_right (Safe.not_pair_right (Safe.not_pair_left htargetUnsafe))
          · rw [← h]
            exact Safe.not_pair_right (Safe.not_pair_right (Safe.not_pair_right htargetUnsafe))
        exact Safe.not_of_equiv hEquiv harg.symm hstUnsafe
      · exact absurd heq (DHEquiv.not_of_tag_ne (by simp))
    hkdf_closed := fun h => absurd h (hnotTag (by simp) (by simp))
    hmac_closed := fun h => absurd h (hnotTag (by simp) (by simp))
    enc_closed := fun h => absurd h (hnotTag (by simp) (by simp))
    aeadEnc_closed := fun h => absurd h (hnotTag (by simp) (by simp))
    sign_closed := fun h => absurd h (hnotTag (by simp) (by simp))
  }
  have hcompSafe : ∀ {v : Term Atom}, IsRatchetTerm v → ¬ RatchetSubterm target v →
      (∀ a, v = .atom a → a ∈ [s0, s1, s2, s3]) → Safe S.forbid v := by
    intro v hRT hns hseed
    have hnf : ¬ megolmFSForbid R0 target i mi v := by
      rintro (⟨u, heq, hsub⟩ | heq | heq)
      · have hvu : v = u := hRT.eq_of_dhEquiv (hsub.isRatchetTerm hRTtarget) heq
        exact hns (hvu ▸ hsub)
      · cases hRT with
        | atom _ => exact DHEquiv.not_of_tag_ne (by simp [megolmKeyOfState]) heq
        | hash _ _ =>
          have hfst := (DHEquiv.pair_inj (DHEquiv.hash_inj heq)).1
          exact hRTi.1.tag_ne_pubConst (hfst.tag_eq.symm.trans (Term.tag_pubConst _))
      · cases hRT with
        | atom a => exact hseedNeMi a (hseed a rfl) (DHEquiv.atom_inj heq)
        | hash _ _ => exact DHEquiv.not_of_tag_ne (by simp [megolmHashTerm]) heq
    cases hRT with
    | atom _ => rw [Safe.atom_eq]; exact hnf
    | hash _ _ => rw [megolmHashTerm, Safe.hash_eq]; exact hnf
  have hheadj := megolmRatchet_head_inv s0 s1 s2 s3 j
  have hK : ∀ t ∈ K, Safe S.forbid t := by
    intro t ht
    rcases ht with (((⟨a, ha, rfl⟩ | hp) | htr) | (rfl | rfl | rfl | rfl | rfl))
    · rw [Safe.atom_eq]
      rintro (⟨u, heq, hsub⟩ | heq | heq)
      · rcases RatchetSubterm.is_atom_or_hash htargetMem hsub with ⟨b, hb, rfl⟩ | ⟨_, _, rfl⟩
        · exact hseeds b hb (DHEquiv.atom_inj heq ▸ ha)
        · exact DHEquiv.not_of_tag_ne (by simp [megolmHashTerm]) heq
      · exact DHEquiv.not_of_tag_ne (by simp [megolmKeyOfState]) heq
      · exact hmiAtt (DHEquiv.atom_inj heq ▸ ha)
    · obtain ⟨x, rfl⟩ := hpub t hp
      rw [Safe.dhExp_eq]; exact hnotTag (by simp) (by simp)
    · rcases htraffic t htr with ⟨k, m, ad', rfl, hmNot⟩ | ⟨sk, m, rfl⟩
      · rw [Safe.aeadEnc_eq]
        refine ⟨hnotTag (by simp) (by simp), fun _ => ?_⟩
        rw [Safe.atom_eq]
        rintro (⟨u, heq, hsub⟩ | heq | heq)
        · rcases RatchetSubterm.is_atom_or_hash htargetMem hsub with ⟨b, hb, rfl⟩ | ⟨_, _, rfl⟩
          · have hbm : m = b := DHEquiv.atom_inj heq
            subst hbm
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hb hmNot
            exact hmNot (by rcases hb with rfl | rfl | rfl | rfl <;> simp)
          · exact DHEquiv.not_of_tag_ne (by simp [megolmHashTerm]) heq
        · exact DHEquiv.not_of_tag_ne (by simp [megolmKeyOfState]) heq
        · exact hmNot (DHEquiv.atom_inj heq ▸ by simp)
      · rw [Safe.sign_eq]; exact hnotTag (by simp) (by simp)
    · refine hcompSafe hRTj.1 hnr0 (fun a ha => ?_)
      rcases hheadj.1 with h | ⟨_, h⟩
      · rw [ha] at h; cases h; simp
      · rw [ha] at h; cases h
    · refine hcompSafe hRTj.2.1 hnr1 (fun a ha => ?_)
      rcases hheadj.2.1 with h | ⟨_, h⟩
      · rw [ha] at h; cases h; simp
      · rw [ha] at h; cases h
    · refine hcompSafe hRTj.2.2.1 hnr2 (fun a ha => ?_)
      rcases hheadj.2.2.1 with h | ⟨_, h⟩
      · rw [ha] at h; cases h; simp
      · rw [ha] at h; cases h
    · refine hcompSafe hRTj.2.2.2 hnr3 (fun a ha => ?_)
      rcases hheadj.2.2.2 with h | ⟨_, h⟩
      · rw [ha] at h; cases h; simp
      · rw [ha] at h; cases h
    · exact Safe.aeadEnc_of_unsafe_key (hnotTag (by simp) (by simp))
        (Safe.not_of_forbid (Or.inr (Or.inl (.refl _))))
  exact ⟨S.not_derives hK (Or.inr (Or.inl (.refl _))),
    S.not_derives hK (Or.inr (Or.inr (.refl _)))⟩

/-- **Four-Component Megolm Ratchet Forward Secrecy** (`main.tex:404,566`): given four distinct
initial seed atoms `s0, s1, s2, s3` and a distinct plaintext atom `mi`, leaking the complete
ratchet state `R_j` at ANY future index `j > i` together with the ciphertext
`AEAD_ENC(K_i, m_i, ad)` encrypted at index `i < j` (plus any arbitrary attacker atoms and
public keys) never allows a Dolev-Yao intruder to derive either `K_i` or `m_i`. -/
theorem megolmRatchet_forward_secrecy {Atom : Type u} (s0 s1 s2 s3 mi : Atom)
    (hnodup : [s0, s1, s2, s3, mi].Nodup) (attackerAtoms : Set Atom) (extraPub : Set (Term Atom))
    (hpub : ∀ p ∈ extraPub, ∃ x, p = .pubKey x)
    (hseeds : ∀ a ∈ [s0, s1, s2, s3], a ∉ attackerAtoms) (hmiAtt : mi ∉ attackerAtoms)
    (ad : Term Atom) {i j : ℕ} (hij : i < j) :
    let R0 : MegolmRatchetState (Term Atom) := ⟨.atom s0, .atom s1, .atom s2, .atom s3⟩
    let sti := megolmRatchet megolmTermHashes R0 i
    let stj := megolmRatchet megolmTermHashes R0 j
    let K : Set (Term Atom) :=
      (Term.atom '' attackerAtoms) ∪ extraPub ∪
      {stj.r0, stj.r1, stj.r2, stj.r3,
       .aeadEnc (megolmKeyOfState sti) (.atom mi) ad}
    ¬ Derives K (megolmKeyOfState sti) ∧ ¬ Derives K (.atom mi) := by
  have h := megolmRatchet_forward_secrecy_with_traffic s0 s1 s2 s3 mi hnodup attackerAtoms
    extraPub ∅ hpub (fun _ ht => absurd ht (Set.notMem_empty _)) hseeds hmiAtt ad hij
  simpa only [Set.union_empty] using h

/-! ## Non-Vacuity Witness -/

/-- Concrete intended-domain witness verifying both Megolm fast-forward advancement and
forward secrecy across a `2^8` reseed boundary (`i = 255 < j = 256`). -/
theorem megolmRatchet_nonvacuity_witness :
    megolmFastAdvanceCost 0 (2 ^ 32 - 1) = 1023 ∧
    let R0 : MegolmRatchetState (Term ℕ) := ⟨.atom 0, .atom 1, .atom 2, .atom 3⟩
    let st255 := megolmRatchet megolmTermHashes R0 255
    let st256 := megolmRatchet megolmTermHashes R0 256
    ¬ Derives {st256.r0, st256.r1, st256.r2, st256.r3,
      .aeadEnc (megolmKeyOfState st255) (.atom 4) (.pubConst 0)} (.atom 4) := by
  refine ⟨megolmFastAdvanceCost_max, ?_⟩
  intro R0 st255 st256 hd
  have hfs := (megolmRatchet_forward_secrecy 0 1 2 3 4 (by decide) ∅ ∅
    (fun _ h => absurd h (Set.notMem_empty _)) (fun _ _ h => h) (fun h => h)
    (.pubConst 0) (show 255 < 256 by omega)).2
  exact hfs (hd.mono (fun _ ht => Or.inr ht))

end Papers.arxiv_2408_12743
