/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iddo Tzameret, Lu-Ming Zhang, "Stretching
   Demi-Bits and Nondeterministic-Secure Pseudorandomness", lipics-itcs-2024-95, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2024.95. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2024_95.Defs
import CslibFrontier.Foundations.Data.BitString.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Converting Infinitely Often Generators to Everywhere Generators (Lemma 23)

This module formalizes Section 3.6 (Lemma 23) of Iddo Tzameret and Lu-Ming Zhang, *"Stretching
Demi-Bits and Nondeterministic-Secure Pseudorandomness"* (LIPIcs ITCS 2024, Article 95,
`doi:10.4230/LIPIcs.ITCS.2024.95`).

Given a `P/poly`-computable generator `g` with output length `n + c`, and a strictly increasing
polynomially spaced sequence `(n_i)_{i ∈ ℕ}` (`n_{i+1} ≤ p(n_i)`) along which `g` achieves
exponential super-hardness (resp. demi-hardness), the prefix-padded generator `ioToEverywhere`
evaluates `g` on the prefix of length `n_i` (for `n_i ≤ n < n_{i+1}`) and passes the remaining
`n - n_i` input bits directly to the output, yielding an everywhere super-bit (resp. demi-bit)
generator.

## Main definitions

* `ioToEverywhere`: prefix-padded `PolyCircuitGenerator` from a `P/poly` generator and a strictly
  monotone length sequence `nSeq`.

## Main results

* `ioToEverywhere_outLen`, `ioToEverywhere_eval_lt`, `ioToEverywhere_eval_between`: characterization
  of the output length and evaluation of `ioToEverywhere`.
* `lemma23_superBit`: Lemma 23 for super-bits.
* `lemma23_demiBit`: Lemma 23 for demi-bits.
* `lemma23_exists_superBit`, `lemma23_exists_demiBit`: existential corollaries matching the paper's
  phrasing.
* `nonvacuity_ioToEverywhere`: joint satisfiability of the structural hypotheses.
-/

public section

namespace Papers.lipics_itcs_2024_95

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Filter
open scoped ENNReal

/-! ### Block indexing for strictly monotone sequences -/

private theorem exists_lt_of_strictMono {nSeq : ℕ → ℕ} (hnSeq : StrictMono nSeq) (n : ℕ) :
    ∃ k : ℕ, n < nSeq k :=
  ⟨n + 1, Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (hnSeq.id_le (n + 1))⟩

private noncomputable def ioBlockIndex (nSeq : ℕ → ℕ) (hnSeq : StrictMono nSeq) (n : ℕ) : ℕ :=
  Nat.find (exists_lt_of_strictMono hnSeq n) - 1

private theorem ioBlockIndex_le {nSeq : ℕ → ℕ} (hnSeq : StrictMono nSeq) {n : ℕ}
    (hn : nSeq 0 ≤ n) : nSeq (ioBlockIndex nSeq hnSeq n) ≤ n := by
  classical
  set h := exists_lt_of_strictMono hnSeq n
  set k := Nat.find h
  have hk_spec : n < nSeq k := Nat.find_spec h
  have hk_pos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · rw [hk0] at hk_spec
      omega
    · exact hkpos
  have hmin : ¬ (n < nSeq (k - 1)) := Nat.find_min h (Nat.sub_lt hk_pos Nat.one_pos)
  exact Nat.le_of_not_lt hmin

private theorem lt_ioBlockIndex_succ {nSeq : ℕ → ℕ} (hnSeq : StrictMono nSeq) {n : ℕ}
    (hn : nSeq 0 ≤ n) : n < nSeq (ioBlockIndex nSeq hnSeq n + 1) := by
  classical
  set h := exists_lt_of_strictMono hnSeq n
  set k := Nat.find h
  have hk_spec : n < nSeq k := Nat.find_spec h
  have hk_pos : 0 < k := by
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · rw [hk0] at hk_spec
      omega
    · exact hkpos
  have hsucc : ioBlockIndex nSeq hnSeq n + 1 = k := by
    unfold ioBlockIndex
    omega
  rw [hsucc]
  exact hk_spec

private theorem ioBlockIndex_eq_of_between {nSeq : ℕ → ℕ} (hnSeq : StrictMono nSeq) {n i : ℕ}
    (h1 : nSeq i ≤ n) (h2 : n < nSeq (i + 1)) : ioBlockIndex nSeq hnSeq n = i := by
  have hn0 : nSeq 0 ≤ n := le_trans (hnSeq.monotone (Nat.zero_le i)) h1
  set j := ioBlockIndex nSeq hnSeq n
  have hj1 : nSeq j ≤ n := ioBlockIndex_le hnSeq hn0
  have hj2 : n < nSeq (j + 1) := lt_ioBlockIndex_succ hnSeq hn0
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have : nSeq (j + 1) ≤ nSeq i := hnSeq.monotone hlt
    omega
  · have : nSeq (i + 1) ≤ nSeq j := hnSeq.monotone hgt
    omega

/-! ### Prefix-padded generator construction -/

private noncomputable def ioToEverywhereEval (g : PolyCircuitGenerator) {c : ℕ}
    (hc : ∀ n, g.outLen n = n + c) (nSeq : ℕ → ℕ) (hnSeq : StrictMono nSeq)
    (n : ℕ) (x : BitString n) : BitString (n + c) :=
  if hn : n < nSeq 0 then
    Fin.append x (fun _ : Fin c => false)
  else
    let i := ioBlockIndex nSeq hnSeq n
    have hle : nSeq i ≤ n := ioBlockIndex_le hnSeq (not_lt.mp hn)
    have hlen : nSeq i + c + (n - nSeq i) = n + c := by omega
    let prefixBits : BitString (nSeq i) := fun j => x (Fin.castLE hle j)
    let suffixBits : BitString (n - nSeq i) := fun j => x ⟨nSeq i + j.val, by omega⟩
    let gOut : BitString (nSeq i + c) := g.eval (nSeq i) prefixBits ∘ Fin.cast (hc (nSeq i)).symm
    Fin.append gOut suffixBits ∘ Fin.cast hlen.symm

private theorem ioToEverywhereEval_complexity_le (g : PolyCircuitGenerator) {c : ℕ}
    (hc : ∀ n, g.outLen n = n + c) (nSeq : ℕ → ℕ) (hnSeq : StrictMono nSeq) (n : ℕ) :
    complexity interpretation (ioToEverywhereEval g hc nSeq hnSeq n) ≤
      if n < nSeq 0 then 2
      else complexity interpretation (g.eval (nSeq (ioBlockIndex nSeq hnSeq n))) := by
  by_cases hn : n < nSeq 0
  · rw [ite_eq_left_iff.mpr (fun h => absurd hn h)]
    let ρ : Fin (n + c) → Fin n ⊕ Bool := fun j =>
      if hj : j.val < n then .inl ⟨j.val, hj⟩ else .inr false
    have heq : ioToEverywhereEval g hc nSeq hnSeq n = substitute ρ := by
      funext x j
      simp only [ioToEverywhereEval, dite_eq_left_iff.mpr (fun h => absurd hn h), substitute, ρ]
      by_cases hj : j.val < n
      · have hcast : j = Fin.castAdd c ⟨j.val, hj⟩ := Fin.ext rfl
        rw [hcast, Fin.append_left]
        simp [hj]
      · have hcast : j = Fin.natAdd n ⟨j.val - n, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hcast, Fin.append_right]
        simp
    rw [heq]
    exact complexity_substitute_le_two ρ
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hn)]
    set i := ioBlockIndex nSeq hnSeq n
    have hle : nSeq i ≤ n := ioBlockIndex_le hnSeq (not_lt.mp hn)
    have hlen : nSeq i + c + (n - nSeq i) = n + c := by omega
    let selPref : Fin (nSeq i) → Fin n := Fin.castLE hle
    let selSuff : Fin (n - nSeq i) → Fin n := fun j => ⟨nSeq i + j.val, by omega⟩
    let gCast : BitString (nSeq i) → BitString (nSeq i + c) :=
      fun u => g.eval (nSeq i) u ∘ Fin.cast (hc (nSeq i)).symm
    have hgCast : complexity interpretation gCast ≤
        complexity interpretation (g.eval (nSeq i)) := by
      have hcomp := complexity_comp_le (I := interpretation) (g.eval (nSeq i))
        (fun y : BitString (g.outLen (nSeq i)) => y ∘ Fin.cast (hc (nSeq i)).symm)
      have hfun : (fun y : BitString (g.outLen (nSeq i)) => y ∘ Fin.cast (hc (nSeq i)).symm) ∘
          g.eval (nSeq i) = gCast := rfl
      rw [hfun, complexity_wiring] at hcomp
      omega
    have hgPref : complexity interpretation (gCast ∘ fun x => x ∘ selPref) ≤
        complexity interpretation (g.eval (nSeq i)) := by
      have hcomp := complexity_comp_le (I := interpretation) (fun x : BitString n => x ∘ selPref)
        gCast
      rw [complexity_wiring, zero_add] at hcomp
      exact hcomp.trans hgCast
    have hApp : complexity interpretation (fun x : BitString n =>
        Fin.append ((gCast ∘ fun x => x ∘ selPref) x) (x ∘ selSuff)) ≤
        complexity interpretation (g.eval (nSeq i)) := by
      have happ := complexity_append_le (I := interpretation)
        (gCast ∘ fun x => x ∘ selPref) (fun x : BitString n => x ∘ selSuff)
      rw [complexity_wiring, add_zero] at happ
      exact happ.trans hgPref
    have hOut : complexity interpretation (ioToEverywhereEval g hc nSeq hnSeq n) ≤
        complexity interpretation (fun x : BitString n =>
          Fin.append ((gCast ∘ fun x => x ∘ selPref) x) (x ∘ selSuff)) := by
      have hcomp := complexity_comp_le (I := interpretation)
        (fun x : BitString n => Fin.append ((gCast ∘ fun x => x ∘ selPref) x) (x ∘ selSuff))
        (fun y : BitString (nSeq i + c + (n - nSeq i)) => y ∘ Fin.cast hlen.symm)
      have heq : (fun y : BitString (nSeq i + c + (n - nSeq i)) => y ∘ Fin.cast hlen.symm) ∘
          (fun x : BitString n => Fin.append ((gCast ∘ fun x => x ∘ selPref) x) (x ∘ selSuff)) =
          ioToEverywhereEval g hc nSeq hnSeq n := by
        funext x j
        unfold ioToEverywhereEval
        split_ifs
        rfl
      rw [heq, complexity_wiring, add_zero] at hcomp
      exact hcomp
    exact hOut.trans hApp

private theorem ioToEverywhereEval_inPPoly (g : PolyCircuitGenerator) {c : ℕ}
    (hc : ∀ n, g.outLen n = n + c) (nSeq : ℕ → ℕ) (hnSeq : StrictMono nSeq) :
    PolynomiallyBounded
      (fun n => complexity interpretation (ioToEverywhereEval g hc nSeq hnSeq n)) := by
  obtain ⟨C, D, hg⟩ := polynomiallyBounded_iff_le.1 g.inPPoly
  refine PolynomiallyBounded.of_forall_le (max C 2) D fun n => ?_
  refine (ioToEverywhereEval_complexity_le g hc nSeq hnSeq n).trans ?_
  by_cases hn : n < nSeq 0
  · rw [ite_eq_left_iff.mpr (fun h => absurd hn h)]
    have h1 : 1 ≤ (n + 1) ^ D := Nat.one_le_pow _ _ (by omega)
    calc (2 : ℕ) ≤ max C 2 := le_max_right C 2
      _ = max C 2 * 1 := (Nat.mul_one _).symm
      _ ≤ max C 2 * (n + 1) ^ D := Nat.mul_le_mul_left _ h1
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hn)]
    have hle : nSeq (ioBlockIndex nSeq hnSeq n) ≤ n := ioBlockIndex_le hnSeq (not_lt.mp hn)
    calc complexity interpretation (g.eval (nSeq (ioBlockIndex nSeq hnSeq n)))
        ≤ C * (nSeq (ioBlockIndex nSeq hnSeq n) + 1) ^ D := hg _
      _ ≤ C * (n + 1) ^ D := by gcongr
      _ ≤ max C 2 * (n + 1) ^ D := Nat.mul_le_mul_right _ (le_max_left C 2)

/-- The prefix-padded `PolyCircuitGenerator` constructed from a `P/poly` generator `g` of stretch
`c` and a strictly monotone length sequence `nSeq` (Section 3.6, Lemma 23). -/
noncomputable def ioToEverywhere (g : PolyCircuitGenerator) {c : ℕ}
    (hc : ∀ n, g.outLen n = n + c) (nSeq : ℕ → ℕ) (hnSeq : StrictMono nSeq) :
    PolyCircuitGenerator where
  outLen n := n + c
  stretching n := by
    have h0 := g.stretching 0
    rw [hc 0] at h0
    omega
  outLen_poly := PolynomiallyBounded.id.add (.const c)
  eval := ioToEverywhereEval g hc nSeq hnSeq
  inPPoly := ioToEverywhereEval_inPPoly g hc nSeq hnSeq

@[simp] theorem ioToEverywhere_outLen (g : PolyCircuitGenerator) {c : ℕ}
    (hc : ∀ n, g.outLen n = n + c) (nSeq : ℕ → ℕ) (hnSeq : StrictMono nSeq) (n : ℕ) :
    (ioToEverywhere g hc nSeq hnSeq).outLen n = n + c := by
  cases g; unfold ioToEverywhere; rfl

theorem ioToEverywhere_eval_lt (g : PolyCircuitGenerator) {c : ℕ}
    (hc : ∀ n, g.outLen n = n + c) (nSeq : ℕ → ℕ) (hnSeq : StrictMono nSeq)
    {n : ℕ} (hn : n < nSeq 0) (x : BitString n) :
    (ioToEverywhere g hc nSeq hnSeq).eval n x =
      Fin.append x (fun _ : Fin c => false) ∘
        Fin.cast (ioToEverywhere_outLen g hc nSeq hnSeq n) := by
  cases g
  conv_lhs => unfold ioToEverywhere; dsimp only; unfold ioToEverywhereEval
  split_ifs
  rfl

theorem ioToEverywhere_eval_between (g : PolyCircuitGenerator) {c : ℕ}
    (hc : ∀ n, g.outLen n = n + c) (nSeq : ℕ → ℕ) (hnSeq : StrictMono nSeq)
    {n i : ℕ} (h1 : nSeq i ≤ n) (h2 : n < nSeq (i + 1)) (x : BitString n) :
    (ioToEverywhere g hc nSeq hnSeq).eval n x =
      Fin.append (g.eval (nSeq i) (fun j : Fin (nSeq i) => x (Fin.castLE h1 j)) ∘
        Fin.cast (hc (nSeq i)).symm)
        (fun j : Fin (n - nSeq i) => x ⟨nSeq i + j.val, by omega⟩) ∘
        Fin.cast (show (ioToEverywhere g hc nSeq hnSeq).outLen n = nSeq i + c + (n - nSeq i) by
          rw [ioToEverywhere_outLen]; omega) := by
  have hn0 : ¬ (n < nSeq 0) := by
    have := hnSeq.monotone (Nat.zero_le i)
    omega
  have hi : ioBlockIndex nSeq hnSeq n = i := ioBlockIndex_eq_of_between hnSeq h1 h2
  cases g
  conv_lhs => unfold ioToEverywhere; dsimp only; unfold ioToEverywhereEval
  split_ifs
  dsimp only
  generalize_proofs hle hlen
  subst hi
  rfl

/-! ### Hardwiring a fixed suffix into a nondeterministic distinguisher -/

private def fixSuffixSub {m m_i b : ℕ} (hm : m_i + b = m) (wLen : ℕ) (w : BitString b) :
    Fin (m + wLen) → Fin (m_i + wLen) ⊕ Bool := fun k =>
  if hk : k.val < m then
    if hk1 : k.val < m_i then .inl (Fin.castAdd wLen ⟨k.val, hk1⟩)
    else .inr (w ⟨k.val - m_i, by omega⟩)
  else
    .inl (Fin.natAdd m_i ⟨k.val - m, by omega⟩)

private theorem substitute_fixSuffixSub {m m_i b : ℕ} (hm : m_i + b = m) (wLen : ℕ)
    (w : BitString b) (y₁ : BitString m_i) (r : BitString wLen) :
    substitute (fixSuffixSub hm wLen w) (Fin.append y₁ r) =
      Fin.append (Fin.append y₁ w ∘ Fin.cast hm.symm) r := by
  funext k
  refine Fin.addCases (fun j => ?_) (fun j => ?_) k
  · simp only [substitute, fixSuffixSub, Fin.val_castAdd, Function.comp_apply, Fin.append_left]
    split_ifs with h1 h2
    · simp only [Sum.elim_inl, Fin.append_left]
      have hcast : Fin.cast hm.symm j = Fin.castAdd b ⟨j.val, h2⟩ := Fin.ext rfl
      rw [hcast, Fin.append_left]
    · simp only [Sum.elim_inr, id_eq]
      have hcast : Fin.cast hm.symm j = Fin.natAdd m_i ⟨j.val - m_i, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hcast, Fin.append_right]
    · exact absurd j.isLt h1
  · simp only [substitute, fixSuffixSub, Fin.val_natAdd, Fin.append_right]
    split_ifs with h1 h2
    · omega
    · omega
    · dsimp only [Sum.elim]
      have hsub : (⟨m + j.val - m, by omega⟩ : Fin wLen) = j := Fin.ext (by dsimp; omega)
      rw [hsub, Fin.append_right]

private def fixSuffixCircuit {m m_i b : ℕ} (hm : m_i + b = m)
    (D : NondetCircuit m) (w : BitString b) : NondetCircuit m_i where
  witnessLen := D.witnessLen
  circuit := D.circuit.comp (substituteCircuit (fixSuffixSub hm D.witnessLen w))

private theorem fixSuffixCircuit_size_le {m m_i b : ℕ} (hm : m_i + b = m)
    (D : NondetCircuit m) (w : BitString b) :
    (fixSuffixCircuit hm D w).size ≤ D.size + 2 := by
  change m_i + D.witnessLen +
      (D.circuit.comp (substituteCircuit (fixSuffixSub hm D.witnessLen w))).size ≤
    m + D.witnessLen + D.circuit.size + 2
  rw [Circuit.size_comp, size_substituteCircuit]
  omega

private theorem fixSuffixCircuit_accepts {m m_i b : ℕ} (hm : m_i + b = m)
    (D : NondetCircuit m) (w : BitString b) (y₁ : BitString m_i) :
    (fixSuffixCircuit hm D w).accepts y₁ = D.accepts (Fin.append y₁ w ∘ Fin.cast hm.symm) := by
  rw [Bool.eq_iff_iff, NondetCircuit.accepts_eq_true_iff, NondetCircuit.accepts_eq_true_iff]
  simp only [fixSuffixCircuit, Circuit.eval_comp, eval_substituteCircuit, substitute_fixSuffixSub]

/-! ### Averaging and hardness reduction lemmas -/

private theorem uniformProb_comp_finCast {a b : ℕ} (h : a = b) (P : BitString b → Bool) :
    uniformProb P = uniformProb (fun z : BitString a => P (z ∘ Fin.cast h.symm)) := by
  subst h
  simp only [Fin.cast_refl, Function.comp_id]

private theorem ioToEverywhere_eval_append {g : PolyCircuitGenerator} {c : ℕ}
    (hc : ∀ n, g.outLen n = n + c) {nSeq : ℕ → ℕ} (hnSeq : StrictMono nSeq)
    {n i : ℕ} (h1 : nSeq i ≤ n) (h2 : n < nSeq (i + 1))
    (ha : nSeq i + (n - nSeq i) = n)
    (hm : nSeq i + c + (n - nSeq i) = (ioToEverywhere g hc nSeq hnSeq).outLen n)
    (x₁ : BitString (nSeq i)) (w : BitString (n - nSeq i)) :
    (ioToEverywhere g hc nSeq hnSeq).eval n (Fin.append x₁ w ∘ Fin.cast ha.symm) =
      Fin.append (g.eval (nSeq i) x₁ ∘ Fin.cast (hc (nSeq i)).symm) w ∘ Fin.cast hm.symm := by
  rw [ioToEverywhere_eval_between g hc nSeq hnSeq h1 h2]
  funext k
  simp only [Function.comp_apply]
  refine Fin.addCases (fun j => ?_) (fun j => ?_) (Fin.cast hm.symm k)
  · simp only [Fin.append_left]
    congr 2
    funext t
    have hcast : Fin.cast ha.symm (Fin.castLE h1 t) = Fin.castAdd (n - nSeq i) t := Fin.ext rfl
    simp [hcast]
  · simp only [Fin.append_right]
    have hcast : Fin.cast ha.symm ⟨nSeq i + j.val, by omega⟩ = Fin.natAdd (nSeq i) j :=
      Fin.ext rfl
    simp [hcast]

private def nondetCast {a b : ℕ} (h : a = b) (D : NondetCircuit a) : NondetCircuit b :=
  h ▸ D

private theorem nondetCast_size {a b : ℕ} (h : a = b) (D : NondetCircuit a) :
    (nondetCast h D).size = D.size := by
  subst h
  rfl

private theorem nondetCast_accepts {a b : ℕ} (h : a = b) (D : NondetCircuit a)
    (y : BitString b) : (nondetCast h D).accepts y = D.accepts (y ∘ Fin.cast h) := by
  subst h
  rfl

private theorem breaksSuper_prefix_of_io {g : PolyCircuitGenerator} {c : ℕ}
    (hc : ∀ n, g.outLen n = n + c) {nSeq : ℕ → ℕ} (hnSeq : StrictMono nSeq)
    {n i s : ℕ} (h1 : nSeq i ≤ n) (h2 : n < nSeq (i + 1))
    (hbr : BreaksSuper ((ioToEverywhere g hc nSeq hnSeq).eval n) s) :
    BreaksSuper (g.eval (nSeq i)) (s + 2) := by
  let G := ioToEverywhere g hc nSeq hnSeq
  change BreaksSuper (G.eval n) s at hbr
  obtain ⟨hs, D, hsize, hprob⟩ := hbr
  let b := n - nSeq i
  have ha : nSeq i + b = n := by omega
  have hm : (nSeq i + c) + b = G.outLen n := by
    dsimp [G]
    rw [ioToEverywhere_outLen]
    omega
  have h1' :
      uniformProb (fun y : BitString (G.outLen n) => D.accepts y) =
        (∑ w : BitString b,
          uniformProb (fun y₁ : BitString (nSeq i + c) =>
            D.accepts (Fin.append y₁ w ∘ Fin.cast hm.symm))) / (2 : ℝ) ^ b := by
    rw [uniformProb_comp_finCast hm (fun y => D.accepts y)]
    exact uniformProb_append_avg _
  have h2' :
      uniformProb (fun x : BitString n => D.accepts (G.eval n x)) =
        (∑ w : BitString b,
          uniformProb (fun x₁ : BitString (nSeq i) =>
            D.accepts (Fin.append (g.eval (nSeq i) x₁ ∘ Fin.cast (hc (nSeq i)).symm) w ∘
              Fin.cast hm.symm))) / (2 : ℝ) ^ b := by
    rw [uniformProb_comp_finCast ha (fun x => D.accepts (G.eval n x))]
    rw [uniformProb_append_avg]
    congr 1
    refine Finset.sum_congr rfl fun w _ => uniformProb_congr fun x₁ => ?_
    rw [ioToEverywhere_eval_append hc hnSeq h1 h2 ha hm x₁ w]
  have havg :
      (1 : ℝ) / s ≤
        (∑ w : BitString b,
          (uniformProb (fun y₁ : BitString (nSeq i + c) =>
              D.accepts (Fin.append y₁ w ∘ Fin.cast hm.symm)) -
            uniformProb (fun x₁ : BitString (nSeq i) =>
              D.accepts (Fin.append (g.eval (nSeq i) x₁ ∘ Fin.cast (hc (nSeq i)).symm) w ∘
                Fin.cast hm.symm)))) / (2 : ℝ) ^ b := by
    rw [Finset.sum_sub_distrib, sub_div, ← h1', ← h2']
    exact hprob
  obtain ⟨w, hw⟩ := exists_ge_of_avg_ge havg
  let D₀ : NondetCircuit (nSeq i + c) := fixSuffixCircuit hm D w
  let D' : NondetCircuit (g.outLen (nSeq i)) := nondetCast (hc (nSeq i)).symm D₀
  refine ⟨by omega, D', ?_, ?_⟩
  · rw [nondetCast_size]
    exact (fixSuffixCircuit_size_le hm D w).trans (by omega)
  · have hD'₁ :
        uniformProb D'.accepts =
          uniformProb (fun y₁ : BitString (nSeq i + c) =>
            D.accepts (Fin.append y₁ w ∘ Fin.cast hm.symm)) := by
      rw [uniformProb_comp_finCast (hc (nSeq i)).symm D'.accepts]
      refine uniformProb_congr fun y => ?_
      dsimp only [D']
      rw [nondetCast_accepts]
      have hy : (y ∘ Fin.cast (hc (nSeq i))) ∘ Fin.cast (hc (nSeq i)).symm = y := by
        ext t; simp
      rw [hy]
      exact fixSuffixCircuit_accepts hm D w y
    have hD'₂ :
        uniformProb (fun x₁ : BitString (nSeq i) => D'.accepts (g.eval (nSeq i) x₁)) =
          uniformProb (fun x₁ : BitString (nSeq i) =>
            D.accepts (Fin.append (g.eval (nSeq i) x₁ ∘ Fin.cast (hc (nSeq i)).symm) w ∘
              Fin.cast hm.symm)) := by
      refine uniformProb_congr fun x₁ => ?_
      rw [nondetCast_accepts, fixSuffixCircuit_accepts]
    rw [hD'₁, hD'₂]
    have hs_inv : (1 : ℝ) / ((s + 2 : ℕ) : ℝ) ≤ (1 : ℝ) / s := by
      have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
      exact one_div_le_one_div_of_le hs0 (by exact_mod_cast (by omega : s ≤ s + 2))
    exact hs_inv.trans hw

private theorem breaksDemi_prefix_of_io {g : PolyCircuitGenerator} {c : ℕ}
    (hc : ∀ n, g.outLen n = n + c) {nSeq : ℕ → ℕ} (hnSeq : StrictMono nSeq)
    {n i s : ℕ} (h1 : nSeq i ≤ n) (h2 : n < nSeq (i + 1))
    (hbr : BreaksDemi ((ioToEverywhere g hc nSeq hnSeq).eval n) s) :
    BreaksDemi (g.eval (nSeq i)) (s + 2) := by
  let G := ioToEverywhere g hc nSeq hnSeq
  change BreaksDemi (G.eval n) s at hbr
  obtain ⟨hs, D, hsize, hacc, hzero⟩ := hbr
  let b := n - nSeq i
  have ha : nSeq i + b = n := by omega
  have hm : (nSeq i + c) + b = G.outLen n := by
    dsimp [G]
    rw [ioToEverywhere_outLen]
    omega
  have h1' :
      (1 : ℝ) / s ≤
        uniformProb (fun z : BitString ((nSeq i + c) + b) =>
          D.accepts (z ∘ Fin.cast hm.symm)) := by
    rwa [← uniformProb_comp_finCast hm (fun y => D.accepts y)]
  obtain ⟨w, hw⟩ := exists_fix_suffix_ge h1'
  let D₀ : NondetCircuit (nSeq i + c) := fixSuffixCircuit hm D w
  let D' : NondetCircuit (g.outLen (nSeq i)) := nondetCast (hc (nSeq i)).symm D₀
  refine ⟨by omega, D', ?_, ?_, ?_⟩
  · rw [nondetCast_size]
    exact (fixSuffixCircuit_size_le hm D w).trans (by omega)
  · have hD'₁ :
        uniformProb D'.accepts =
          uniformProb (fun y₁ : BitString (nSeq i + c) =>
            D.accepts (Fin.append y₁ w ∘ Fin.cast hm.symm)) := by
      rw [uniformProb_comp_finCast (hc (nSeq i)).symm D'.accepts]
      refine uniformProb_congr fun y => ?_
      dsimp only [D']
      rw [nondetCast_accepts]
      have hy : (y ∘ Fin.cast (hc (nSeq i))) ∘ Fin.cast (hc (nSeq i)).symm = y := by
        ext t; simp
      rw [hy]
      exact fixSuffixCircuit_accepts hm D w y
    rw [hD'₁]
    have hs_inv : (1 : ℝ) / ((s + 2 : ℕ) : ℝ) ≤ (1 : ℝ) / s := by
      have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
      exact one_div_le_one_div_of_le hs0 (by exact_mod_cast (by omega : s ≤ s + 2))
    exact hs_inv.trans hw
  · rw [uniformProb_eq_zero_iff] at hzero ⊢
    intro x₁
    rw [nondetCast_accepts, fixSuffixCircuit_accepts]
    have hx := hzero (Fin.append x₁ w ∘ Fin.cast ha.symm)
    rwa [ioToEverywhere_eval_append hc hnSeq h1 h2 ha hm x₁ w] at hx

/-! ### Asymptotic polynomial-to-exponential bound -/

private theorem exists_threshold_rpow_le {p : Polynomial ℕ} {ε : ℝ} (hε : 0 < ε) :
    ∃ (δ : ℝ) (K : ℕ), 0 < δ ∧ 1 ≤ K ∧
      ∀ {n k : ℕ}, K ≤ k → 1 ≤ n → n ≤ p.eval k →
        (2 : ℝ) ^ ((n : ℝ) ^ δ) + 2 ≤ (2 : ℝ) ^ ((k : ℝ) ^ ε) := by
  obtain ⟨C₀, d₀, hp_bound⟩ := polynomiallyBounded_iff_le.1 (PolynomiallyBounded.polynomial_eval p)
  set d : ℕ := max d₀ 1
  have hd : 1 ≤ d := le_max_right _ _
  set C : ℕ := C₀ * 2 ^ d + 1
  set δ : ℝ := ε / (2 * d)
  have hδ : 0 < δ := by positivity
  have hlim : Tendsto (fun k : ℕ => (k : ℝ) ^ (ε / 2)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
  obtain ⟨K₀, hK₀⟩ := (tendsto_atTop.mp hlim ((C : ℝ) ^ δ + 1)).exists_forall_of_atTop
  refine ⟨δ, max K₀ 1, hδ, le_max_right _ _, fun {n k} hk hn hnp => ?_⟩
  have hkK₀ : K₀ ≤ k := le_trans (le_max_left _ _) hk
  have hk1 : 1 ≤ k := le_trans (le_max_right _ _) hk
  have hk_rpow : (C : ℝ) ^ δ + 1 ≤ (k : ℝ) ^ (ε / 2) := hK₀ k hkK₀
  have hk_le : k + 1 ≤ 2 * k := by omega
  have hd0 : d₀ ≤ d := le_max_left _ _
  have hp_le : n ≤ C * k ^ d := by
    calc n ≤ p.eval k := hnp
      _ ≤ C₀ * (k + 1) ^ d₀ := hp_bound k
      _ ≤ C₀ * (2 * k) ^ d₀ := by gcongr
      _ ≤ C₀ * (2 * k) ^ d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hd0)
      _ = C₀ * 2 ^ d * k ^ d := by rw [mul_pow, mul_assoc]
      _ ≤ C * k ^ d := Nat.mul_le_mul_right _ (Nat.le_add_right _ 1)
  have hp_real : (n : ℝ) ≤ (C : ℝ) * (k : ℝ) ^ d := by exact_mod_cast hp_le
  have hn_rpow : (n : ℝ) ^ δ ≤ (C : ℝ) ^ δ * (k : ℝ) ^ (ε / 2) := by
    calc (n : ℝ) ^ δ
        ≤ ((C : ℝ) * (k : ℝ) ^ d) ^ δ := Real.rpow_le_rpow (Nat.cast_nonneg n) hp_real hδ.le
      _ = (C : ℝ) ^ δ * ((k : ℝ) ^ (d : ℕ)) ^ δ :=
          Real.mul_rpow (Nat.cast_nonneg C) (by positivity)
      _ = (C : ℝ) ^ δ * (k : ℝ) ^ ((d : ℝ) * δ) := by
          rw [← Real.rpow_natCast (k : ℝ) d, ← Real.rpow_mul (Nat.cast_nonneg k)]
      _ = (C : ℝ) ^ δ * (k : ℝ) ^ (ε / 2) := by
          have hd0' : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          congr 2
          dsimp [δ]
          field_simp [hd0']
  have h1_le_n : (1 : ℝ) ≤ (n : ℝ) ^ δ := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    simpa using Real.rpow_le_rpow (by norm_num) this hδ.le
  have hk_pos : (0 : ℝ) ≤ (k : ℝ) ^ (ε / 2) := by positivity
  have hpow_eps : (n : ℝ) ^ δ + 1 ≤ (k : ℝ) ^ ε := by
    have heq : (k : ℝ) ^ ε = (k : ℝ) ^ (ε / 2) * (k : ℝ) ^ (ε / 2) := by
      rw [← Real.rpow_add (by positivity : (0 : ℝ) < k)]
      ring_nf
    calc (n : ℝ) ^ δ + 1
        ≤ (C : ℝ) ^ δ * (k : ℝ) ^ (ε / 2) + 1 := by gcongr
      _ ≤ (C : ℝ) ^ δ * (k : ℝ) ^ (ε / 2) + (k : ℝ) ^ (ε / 2) := by
          gcongr
          have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
          simpa using Real.rpow_le_rpow (by norm_num) this (by positivity)
      _ = ((C : ℝ) ^ δ + 1) * (k : ℝ) ^ (ε / 2) := by ring
      _ ≤ (k : ℝ) ^ (ε / 2) * (k : ℝ) ^ (ε / 2) := mul_le_mul_of_nonneg_right hk_rpow hk_pos
      _ = (k : ℝ) ^ ε := heq.symm
  calc (2 : ℝ) ^ ((n : ℝ) ^ δ) + 2
      ≤ (2 : ℝ) ^ ((n : ℝ) ^ δ) + (2 : ℝ) ^ ((n : ℝ) ^ δ) := by
        gcongr
        simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) h1_le_n
    _ = (2 : ℝ) ^ ((n : ℝ) ^ δ + 1) := by
        rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
        ring
    _ ≤ (2 : ℝ) ^ ((k : ℝ) ^ ε) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hpow_eps

/-! ### Lemma 23: From i.o. super-bits / demi-bits to super-bits / demi-bits -/

/-- **Lemma 23 (super-bit case):** If `g` has output length `n + c` and achieves exponential
super-hardness `≥ 2^{n^ε}` along a strictly monotone polynomially spaced sequence `(n_i)`
(`n_{i+1} ≤ p(n_i)`), then `ioToEverywhere g hc nSeq hnSeq` is a super-bit generator. -/
theorem lemma23_superBit (g : PolyCircuitGenerator) {c : ℕ} (hc : ∀ n, g.outLen n = n + c)
    (nSeq : ℕ → ℕ) (hnSeq : StrictMono nSeq) (p : Polynomial ℕ)
    (hp : ∀ i, nSeq (i + 1) ≤ p.eval (nSeq i)) (ε : ℝ) (hε : 0 < ε)
    (hhard : ∀ i,
      ENNReal.ofReal ((2 : ℝ) ^ ((nSeq i : ℝ) ^ ε)) ≤ (superHardness (g.eval (nSeq i)) : ℝ≥0∞)) :
    IsSuperBit (ioToEverywhere g hc nSeq hnSeq) := by
  obtain ⟨δ, K, hδ, hK1, hbound⟩ := exists_threshold_rpow_le (p := p) hε
  refine ⟨δ, hδ, eventually_atTop.mpr ⟨nSeq K, fun n hn => ?_⟩⟩
  rw [ofReal_le_superHardness_iff]
  intro s hs
  have hn0 : nSeq 0 ≤ n := le_trans (hnSeq.monotone (Nat.zero_le K)) hn
  set i := ioBlockIndex nSeq hnSeq n
  have hi1 : nSeq i ≤ n := ioBlockIndex_le hnSeq hn0
  have hi2 : n < nSeq (i + 1) := lt_ioBlockIndex_succ hnSeq hn0
  have hKi : K ≤ i := by
    have hlt : nSeq K < nSeq (i + 1) := lt_of_le_of_lt hn hi2
    exact Nat.lt_succ_iff.mp (hnSeq.lt_iff_lt.mp hlt)
  have hKk : K ≤ nSeq i := le_trans (hnSeq.id_le K) (hnSeq.monotone hKi)
  have hn1 : 1 ≤ n := le_trans hK1 (le_trans hKk hi1)
  have hnp : n ≤ p.eval (nSeq i) := le_trans hi2.le (hp i)
  have hbr' : BreaksSuper (g.eval (nSeq i)) (s + 2) :=
    breaksSuper_prefix_of_io hc hnSeq hi1 hi2 hs
  have hge : (2 : ℝ) ^ ((nSeq i : ℝ) ^ ε) ≤ ((s + 2 : ℕ) : ℝ) :=
    (ofReal_le_superHardness_iff.mp (hhard i)) (s + 2) hbr'
  have hpow := hbound hKk hn1 hnp
  have hs2 : ((s + 2 : ℕ) : ℝ) = (s : ℝ) + 2 := by push_cast; ring
  linarith

/-- **Lemma 23 (demi-bit case):** If `g` has output length `n + c` and achieves exponential
demi-hardness `≥ 2^{n^ε}` along a strictly monotone polynomially spaced sequence `(n_i)`
(`n_{i+1} ≤ p(n_i)`), then `ioToEverywhere g hc nSeq hnSeq` is a demi-bit generator. -/
theorem lemma23_demiBit (g : PolyCircuitGenerator) {c : ℕ} (hc : ∀ n, g.outLen n = n + c)
    (nSeq : ℕ → ℕ) (hnSeq : StrictMono nSeq) (p : Polynomial ℕ)
    (hp : ∀ i, nSeq (i + 1) ≤ p.eval (nSeq i)) (ε : ℝ) (hε : 0 < ε)
    (hhard : ∀ i,
      ENNReal.ofReal ((2 : ℝ) ^ ((nSeq i : ℝ) ^ ε)) ≤ (demiHardness (g.eval (nSeq i)) : ℝ≥0∞)) :
    IsDemiBit (ioToEverywhere g hc nSeq hnSeq) := by
  obtain ⟨δ, K, hδ, hK1, hbound⟩ := exists_threshold_rpow_le (p := p) hε
  refine ⟨δ, hδ, eventually_atTop.mpr ⟨nSeq K, fun n hn => ?_⟩⟩
  rw [ofReal_le_demiHardness_iff]
  intro s hs
  have hn0 : nSeq 0 ≤ n := le_trans (hnSeq.monotone (Nat.zero_le K)) hn
  set i := ioBlockIndex nSeq hnSeq n
  have hi1 : nSeq i ≤ n := ioBlockIndex_le hnSeq hn0
  have hi2 : n < nSeq (i + 1) := lt_ioBlockIndex_succ hnSeq hn0
  have hKi : K ≤ i := by
    have hlt : nSeq K < nSeq (i + 1) := lt_of_le_of_lt hn hi2
    exact Nat.lt_succ_iff.mp (hnSeq.lt_iff_lt.mp hlt)
  have hKk : K ≤ nSeq i := le_trans (hnSeq.id_le K) (hnSeq.monotone hKi)
  have hn1 : 1 ≤ n := le_trans hK1 (le_trans hKk hi1)
  have hnp : n ≤ p.eval (nSeq i) := le_trans hi2.le (hp i)
  have hbr' : BreaksDemi (g.eval (nSeq i)) (s + 2) :=
    breaksDemi_prefix_of_io hc hnSeq hi1 hi2 hs
  have hge : (2 : ℝ) ^ ((nSeq i : ℝ) ^ ε) ≤ ((s + 2 : ℕ) : ℝ) :=
    (ofReal_le_demiHardness_iff.mp (hhard i)) (s + 2) hbr'
  have hpow := hbound hKk hn1 hnp
  have hs2 : ((s + 2 : ℕ) : ℝ) = (s : ℝ) + 2 := by push_cast; ring
  linarith

/-- Existential phrasing of Lemma 23 (super-bit case). -/
theorem lemma23_exists_superBit (g : PolyCircuitGenerator) {c : ℕ} (hc : ∀ n, g.outLen n = n + c)
    (nSeq : ℕ → ℕ) (hnSeq : StrictMono nSeq) (p : Polynomial ℕ)
    (hp : ∀ i, nSeq (i + 1) ≤ p.eval (nSeq i)) (ε : ℝ) (hε : 0 < ε)
    (hhard : ∀ i,
      ENNReal.ofReal ((2 : ℝ) ^ ((nSeq i : ℝ) ^ ε)) ≤ (superHardness (g.eval (nSeq i)) : ℝ≥0∞)) :
    ∃ G : PolyCircuitGenerator, (∀ n, G.outLen n = n + c) ∧ IsSuperBit G :=
  ⟨ioToEverywhere g hc nSeq hnSeq, ioToEverywhere_outLen g hc nSeq hnSeq,
    lemma23_superBit g hc nSeq hnSeq p hp ε hε hhard⟩

/-- Existential phrasing of Lemma 23 (demi-bit case). -/
theorem lemma23_exists_demiBit (g : PolyCircuitGenerator) {c : ℕ} (hc : ∀ n, g.outLen n = n + c)
    (nSeq : ℕ → ℕ) (hnSeq : StrictMono nSeq) (p : Polynomial ℕ)
    (hp : ∀ i, nSeq (i + 1) ≤ p.eval (nSeq i)) (ε : ℝ) (hε : 0 < ε)
    (hhard : ∀ i,
      ENNReal.ofReal ((2 : ℝ) ^ ((nSeq i : ℝ) ^ ε)) ≤ (demiHardness (g.eval (nSeq i)) : ℝ≥0∞)) :
    ∃ G : PolyCircuitGenerator, (∀ n, G.outLen n = n + c) ∧ IsDemiBit G :=
  ⟨ioToEverywhere g hc nSeq hnSeq, ioToEverywhere_outLen g hc nSeq hnSeq,
    lemma23_demiBit g hc nSeq hnSeq p hp ε hε hhard⟩

/-- Non-vacuity check: the structural hypotheses of `ioToEverywhere` (`g.outLen n = n + c`,
`StrictMono nSeq`, and `nSeq (i + 1) ≤ p.eval (nSeq i)`) are jointly satisfiable by a concrete
`PolyCircuitGenerator`. -/
theorem nonvacuity_ioToEverywhere :
    ∃ (g : PolyCircuitGenerator) (nSeq : ℕ → ℕ) (p : Polynomial ℕ)
      (hc : ∀ n, g.outLen n = n + 1) (hnSeq : StrictMono nSeq),
      (∀ i, nSeq (i + 1) ≤ p.eval (nSeq i)) ∧
      (∀ n, (ioToEverywhere g hc nSeq hnSeq).outLen n = n + 1) := by
  obtain ⟨g, hg_out, -, -⟩ := nonvacuity_polyCircuitGenerator
  refine ⟨g, fun i => 2 * i + 1, Polynomial.X + Polynomial.C 2, hg_out, ?_, ?_,
    fun n => ioToEverywhere_outLen g hg_out _ _ n⟩
  · intro a b hab
    dsimp only
    omega
  · intro i
    simp [Polynomial.eval_add, Polynomial.eval_X]
    omega

end Papers.lipics_itcs_2024_95
