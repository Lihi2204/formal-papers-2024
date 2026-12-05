module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harry Buhrman, François Le Gall, Jordi
   Weggemans, "Classical versus quantum queries in quantum PCPs with classical proofs",
   arXiv:2411.00946, https://arxiv.org/abs/2411.00946. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_00946.CircuitCombinators
public import Papers.arxiv_2411_00946.ComplexityClasses

import CslibFrontier.Computability.Circuit.Quantum.Input
import CslibFrontier.Computability.Circuit.Quantum.Parallel
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic
import CslibFrontier.Foundations.Data.Nat.Div
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith

/-!
# Basic Class Containments and Monotone Envelopes

Core structural inclusions among the relativized quantum-classical complexity classes of
`arXiv:2411.00946`:

* `monoEnvelope` / `invStrictMono`: polynomial-time strictly monotone length envelopes used to
  invert uniform circuit input lengths across multi-stage compositions.
* `QCMAWithOracle_eq_QCIPWithOracle_one`: `QCMA_{c, s}^O = QCIP_{c, s}[1]^O` (`def:QCIP`).
* `QCMAWithOracle_subset_QCIPWithOracle`: `QCMA_{c, s}^O ⊆ QCIP_{c, s}[k]^O` for every `k ≥ 1`.
* `QCPCPQWithOracle_subset_QCMAWithOracle`: `QCPCP_{Q, c, s}[p, q]^O ⊆ QCMA_{c, s}^O` for
  polynomial proof length `p`, compiling `.proofQuery` gates via `compileExplicitProofQuery`.

## Main definitions

* `Papers.arxiv_2411_00946.monoEnvelope`, `invStrictMono`: strictly monotone envelope and
  polynomial-time left inverse.

## Main results

* `Papers.arxiv_2411_00946.QCMAWithOracle_eq_QCIPWithOracle_one`
* `Papers.arxiv_2411_00946.QCMAWithOracle_subset_QCIPWithOracle`
* `Papers.arxiv_2411_00946.QCPCPQWithOracle_subset_QCMAWithOracle`
-/

public section

namespace Papers.arxiv_2411_00946

open Finset Cslib.Quantum Cslib.BitString Cslib.Complexity Turing.MultiTapeTM

/-! ### Strictly Monotone Envelopes and Length Inversion -/

/-- A strictly monotone upper envelope `n ↦ (max_{i ≤ n} f i) + n` of any `f : ℕ → ℕ`. -/
def monoEnvelope (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  ((List.range (n + 1)).map f).foldl max 0 + n

/-- Polynomial-time left inverse of any function `g : ℕ → ℕ` with `∀ n, n ≤ g n` and
`StrictMono g`, via bounded linear search over `0 .. L`. -/
def invStrictMono (g : ℕ → ℕ) (L : ℕ) : ℕ :=
  ((List.range (L + 1)).find? fun n => decide (g n = L)).getD 0

private theorem foldl_max_ge_init (l : List ℕ) (init : ℕ) : init ≤ l.foldl max init := by
  induction l generalizing init with
  | nil => exact le_rfl
  | cons a l ih => exact (le_max_left init a).trans (ih (max init a))

private theorem le_foldl_max_of_mem {l : List ℕ} {a init : ℕ} (ha : a ∈ l) :
    a ≤ l.foldl max init := by
  induction l generalizing init with
  | nil => simp at ha
  | cons b l ih =>
    rcases List.mem_cons.mp ha with rfl | ha'
    · exact (le_max_right init a).trans (foldl_max_ge_init l (max init a))
    · exact ih ha'

private theorem foldl_max_mono_prefix (f : ℕ → ℕ) {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) :
    ((List.range (n₁ + 1)).map f).foldl max 0 ≤ ((List.range (n₂ + 1)).map f).foldl max 0 := by
  have hle : ∀ (l : List ℕ) (m : ℕ), (∀ x ∈ l, x ≤ m) → l.foldl max 0 ≤ m := by
    intro l m hm
    have haux : ∀ (l : List ℕ) (init : ℕ), init ≤ m → (∀ x ∈ l, x ≤ m) → l.foldl max init ≤ m := by
      intro l
      induction l with
      | nil => intro init hi _; exact hi
      | cons a l ih =>
        intro init hi hl
        exact ih (max init a) (max_le hi (hl a (List.mem_cons_self ..)))
          fun x hx => hl x (List.mem_cons_of_mem _ hx)
    exact haux l 0 (Nat.zero_le m) hm
  refine hle _ _ fun x hx => ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  have hi' := List.mem_range.mp hi
  exact le_foldl_max_of_mem (List.mem_map_of_mem (List.mem_range.mpr (by omega)))

theorem le_monoEnvelope (f : ℕ → ℕ) (n : ℕ) : f n ≤ monoEnvelope f n :=
  (le_foldl_max_of_mem (List.mem_map_of_mem (List.mem_range.mpr (by omega)))).trans
    (Nat.le_add_right _ _)

theorem self_le_monoEnvelope (f : ℕ → ℕ) (n : ℕ) : n ≤ monoEnvelope f n :=
  Nat.le_add_left _ _

theorem strictMono_monoEnvelope (f : ℕ → ℕ) : StrictMono (monoEnvelope f) := by
  intro a b hab
  have h1 := foldl_max_mono_prefix f hab.le
  unfold monoEnvelope
  omega

theorem invStrictMono_apply {g : ℕ → ℕ} (hmono : StrictMono g) (hle : ∀ n, n ≤ g n) (n : ℕ) :
    invStrictMono g (g n) = n := by
  unfold invStrictMono
  cases hf : (List.range (g n + 1)).find? (fun k => decide (g k = g n)) with
  | none =>
    exfalso
    have hnone := List.find?_eq_none.mp hf n (List.mem_range.mpr (by have := hle n; omega))
    simp at hnone
  | some k =>
    have hk := List.find?_some hf
    simp only [decide_eq_true_eq] at hk
    exact hmono.injective hk

theorem computableInPolyTime_monoEnvelope {f : ℕ → ℕ}
    (hf : ComputableInPolyTime f encUnary encUnary) :
    ComputableInPolyTime (monoEnvelope f) encUnary encUnary := by
  unfold monoEnvelope
  have hlist : ComputableInPolyTime (fun n => (List.range (n + 1)).map f)
      encUnary (encList encUnary) :=
    (ComputableInPolyTime.map hf).comp
      (ComputableInPolyTime.range.comp
        (ComputableInPolyTime.unary_add' .id' (.const 1)))
  have hB : ComputableInPolyTime (fun n => ((List.range (n + 1)).map f).foldl max 0)
      encUnary encUnary := by
    obtain ⟨c, d, hbound⟩ := hf.polyBounded_length.exists_le
    refine ComputableInPolyTime.foldl' (encA := encUnary) (encL := encList encUnary)
      (encB := encUnary) (step := fun a b => max a b) hlist (.const 0)
      ComputableInPolyTime.unary_max (B := fun n => c * (n + 2) ^ d)
      (ComputableInPolyTime.unary_mul' (.const c)
        ((ComputableInPolyTime.unary_pow d).comp
          (ComputableInPolyTime.unary_add' .id' (.const 2)))).polyBounded
      fun n i _ => ?_
    have hstep : ∀ (l : List ℕ) (init : ℕ), init ≤ c * (n + 2) ^ d →
        (∀ x ∈ l, x ≤ c * (n + 2) ^ d) → l.foldl max init ≤ c * (n + 2) ^ d := by
      intro l
      induction l with
      | nil => intro init hi _; exact hi
      | cons a l ih =>
        intro init hi hl
        exact ih (max init a) (max_le hi (hl a (List.mem_cons_self ..)))
          fun x hx => hl x (List.mem_cons_of_mem _ hx)
    simp only [encUnary_apply, List.length_replicate]
    refine hstep _ 0 (Nat.zero_le _) fun x hx => ?_
    have hx' := List.mem_of_mem_take hx
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx'
    have hj' := List.mem_range.mp hj
    have hb := hbound j
    simp only [encUnary_apply, List.length_replicate] at hb
    exact hb.trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) d))
  exact ComputableInPolyTime.unary_add' hB .id'

theorem computableInPolyTime_invStrictMono {g : ℕ → ℕ}
    (hg : ComputableInPolyTime g encUnary encUnary) :
    ComputableInPolyTime (invStrictMono g) encUnary encUnary := by
  unfold invStrictMono
  have hfind : ComputableInPolyTime
      (fun L => (List.range (L + 1)).find? fun n => decide (g n = L))
      encUnary (encOption encUnary) := by
    have htest : ComputableInPolyTime (fun p : ℕ × ℕ => decide (g p.2 = p.1))
        (encPair encUnary encUnary) encBool := by
      have hbeq := ComputableInPolyTime.unary_beq (hg.comp (.snd _ _)) (.fst _ _)
      exact hbeq.of_enc_eq fun p => by by_cases h : g p.2 = p.1 <;> simp [h]
    exact ComputableInPolyTime.findWithInput
      (ComputableInPolyTime.range.comp (ComputableInPolyTime.unary_add' .id' (.const 1)))
      htest
  exact ComputableInPolyTime.optionGetDWithInput hfind (.const 0)

/-! ### `QCMA^O = QCIP[1]^O` and `QCMA^O ⊆ QCIP[k]^O` -/

/-- Every polynomial over `ℕ` is monotone on `ℕ`. -/
theorem eval_poly_mono (p : Polynomial ℕ) : Monotone (fun n => p.eval n) := by
  intro a b hab
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ =>
    simp only [Polynomial.eval_add]
    dsimp only at hp₁ hp₂ ⊢
    omega
  | monomial k c =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left c (Nat.pow_le_pow_left hab k)

/-- For any nonempty finite domain `α`, the `sSup` of `f '' Set.univ` is attained by some `a`. -/
private theorem exists_eq_sSup_image_univ {α : Type*} [Finite α] [Nonempty α] (f : α → ℝ) :
    ∃ a₀ : α, sSup (f '' Set.univ) = f a₀ ∧ ∀ a : α, f a ≤ f a₀ := by
  have := Fintype.ofFinite α
  obtain ⟨a₀, _, ha₀⟩ := Finset.univ.exists_max_image f Finset.univ_nonempty
  refine ⟨a₀, le_antisymm ?_ ?_, fun a => ha₀ a (mem_univ a)⟩
  · exact csSup_le ⟨f a₀, a₀, trivial, rfl⟩ fun y hy => by
      obtain ⟨a, _, rfl⟩ := hy; exact ha₀ a (mem_univ a)
  · exact le_csSup ⟨f a₀, fun y hy => by obtain ⟨a, _, rfl⟩ := hy; exact ha₀ a (mem_univ a)⟩
      ⟨a₀, trivial, rfl⟩

/-- **`QCMA_{c, s}^O = QCIP_{c, s}[1]^O`** (`def:QCIP`, `main.tex:174`): a single-round
quantum-classical interactive proof is identical to `QCMA`. -/
theorem QCMAWithOracle_eq_QCIPWithOracle_one (c s : ℕ → ℝ) (O : Set (List Bool)) :
    QCMAWithOracle c s O = QCIPWithOracle c s 1 O := by
  ext A
  simp only [mem_QCMAWithOracle_iff, mem_QCIPWithOracle_iff]
  constructor
  · rintro ⟨p, V, hpf, hout, hyes, hno⟩
    refine ⟨p, fun _ => V, fun r _ => ⟨hpf, hout⟩, fun x hx => ?_, fun x hx => ?_⟩
    · obtain ⟨y, hylen, hacc⟩ := hyes x hx
      rw [qcipValue_one]
      obtain ⟨m₀, hsup, hmax⟩ := exists_eq_sSup_image_univ
        (fun m : Fin (p.eval x.length) → Bool =>
          V.acceptProb O [] (encPair encBits encBits (x, List.ofFn m)))
      rw [hsup]
      let m : Fin (p.eval x.length) → Bool := fun i => y[i.1]'(by omega)
      have hm : List.ofFn m = y := List.ext_getElem (by simp [hylen]) fun i _ _ => by simp [m]
      exact hacc.trans (hm ▸ hmax m)
    · rw [qcipValue_one]
      obtain ⟨m₀, hsup, _⟩ := exists_eq_sSup_image_univ
        (fun m : Fin (p.eval x.length) → Bool =>
          V.acceptProb O [] (encPair encBits encBits (x, List.ofFn m)))
      rw [hsup]
      exact hno x hx (List.ofFn m₀) List.length_ofFn
  · rintro ⟨p, V, hV, hyes, hno⟩
    refine ⟨p, V 0, (hV 0 (by omega)).1, (hV 0 (by omega)).2, fun x hx => ?_,
      fun x hx y hylen => ?_⟩
    · have h := hyes x hx
      rw [qcipValue_one] at h
      obtain ⟨m₀, hsup, _⟩ := exists_eq_sSup_image_univ
        (fun m : Fin (p.eval x.length) → Bool =>
          (V 0).acceptProb O [] (encPair encBits encBits (x, List.ofFn m)))
      rw [hsup] at h
      exact ⟨List.ofFn m₀, List.length_ofFn, h⟩
    · have h := hno x hx
      rw [qcipValue_one] at h
      obtain ⟨m₀, hsup, hmax⟩ := exists_eq_sSup_image_univ
        (fun m : Fin (p.eval x.length) → Bool =>
          (V 0).acceptProb O [] (encPair encBits encBits (x, List.ofFn m)))
      rw [hsup] at h
      let m : Fin (p.eval x.length) → Bool := fun i => y[i.1]'(by omega)
      have hm : List.ofFn m = y := List.ext_getElem (by simp [hylen]) fun i _ _ => by simp [m]
      exact (hm ▸ hmax m).trans h

private def peelTranscript : ℕ → List Bool → List Bool
  | 0, h => h
  | r + 1, h =>
    peelTranscript r
      ((Decoder.pair Decoder.bits Decoder.bits).decode
        ((Decoder.pair Decoder.bits Decoder.bits).decode h).1).1

private theorem peelTranscript_step (r : ℕ) (h m ch : List Bool) :
    peelTranscript (r + 1) (encPair encBits encBits (encPair encBits encBits (h, m), ch)) =
      peelTranscript r h := by
  simp only [peelTranscript, (Decoder.pair Decoder.bits Decoder.bits).decode_enc]

private theorem computableInPolyTime_peelTranscript (d : ℕ) :
    ComputableInPolyTime (peelTranscript d) encBits encBits := by
  induction d with
  | zero => exact ComputableInPolyTime.id'
  | succ d ih =>
    have hdec := (Decoder.pair Decoder.bits Decoder.bits).computableInPolyTime
    have hstep : ComputableInPolyTime
        (fun h => ((Decoder.pair Decoder.bits Decoder.bits).decode
          ((Decoder.pair Decoder.bits Decoder.bits).decode h).1).1) encBits encBits :=
      (ComputableInPolyTime.fst encBits encBits).comp
        (hdec.comp ((ComputableInPolyTime.fst encBits encBits).comp hdec))
    exact ih.comp hstep

private def qcipHistLen (p : Polynomial ℕ) (n : ℕ) : ℕ → ℕ
  | 0 => n
  | r + 1 => 2 * (2 * qcipHistLen p n r + 1 + p.eval n) + 1 + 1

private theorem qcipHistLen_mono (p : Polynomial ℕ) (d : ℕ) :
    StrictMono (fun n => qcipHistLen p n d) := by
  induction d with
  | zero => exact strictMono_id
  | succ d ih =>
    intro a b hab
    have h1 := ih hab
    have h2 : p.eval a ≤ p.eval b := eval_poly_mono p hab.le
    simp only [qcipHistLen]
    dsimp only at h1 ⊢
    omega

private theorem self_le_qcipHistLen (p : Polynomial ℕ) (n d : ℕ) : n ≤ qcipHistLen p n d := by
  induction d with
  | zero => exact le_rfl
  | succ d ih => simp only [qcipHistLen]; omega

private theorem computableInPolyTime_qcipHistLen (p : Polynomial ℕ) (d : ℕ) :
    ComputableInPolyTime (fun n => qcipHistLen p n d) encUnary encUnary := by
  induction d with
  | zero => exact ComputableInPolyTime.id'
  | succ d ih =>
    simp only [qcipHistLen]
    have h1 := ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_mul' (.const 2) ih) (.const 1))
      (ComputableInPolyTime.unary_eval p)
    exact ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' (.const 2) h1) (.const 1))
      (.const 1)

/-- **`QCMA_{c, s}^O ⊆ QCIP_{c, s}[k]^O`** for every `k ≥ 1` (`main.tex:180`): the verifier
performs `k - 1` dummy challenge rounds outputting `[false]` and runs the `QCMA` verifier on
`(x, m_k)` in the final round. -/
theorem QCMAWithOracle_subset_QCIPWithOracle (c s : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k)
    (O : Set (List Bool)) :
    QCMAWithOracle c s O ⊆ QCIPWithOracle c s k O := by
  obtain ⟨d, rfl⟩ : ∃ d, k = d + 1 := ⟨k - 1, by omega⟩
  rintro A ⟨p, V, hVpf, hVout, hyes, hno⟩
  let finalLen (n : ℕ) : ℕ := 2 * qcipHistLen p n d + 1 + p.eval n
  have hfinal_mono : StrictMono finalLen := fun a b hab => by
    have h1 := qcipHistLen_mono p d hab
    have h2 : p.eval a ≤ p.eval b := eval_poly_mono p hab.le
    dsimp only [finalLen] at h1 ⊢
    omega
  have hfinal_le : ∀ n, n ≤ finalLen n := fun n => by
    have := self_le_qcipHistLen p n d; dsimp only [finalLen]; omega
  have hfinal_pt : ComputableInPolyTime finalLen encUnary encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_mul' (.const 2) (computableInPolyTime_qcipHistLen p d))
        (.const 1))
      (ComputableInPolyTime.unary_eval p)
  let invN := invStrictMono finalLen
  have hinv_pt : ComputableInPolyTime invN encUnary encUnary :=
    computableInPolyTime_invStrictMono hfinal_pt
  let targetLen (L : ℕ) : ℕ := 2 * invN L + 1 + p.eval (invN L)
  have htarget_pt : ComputableInPolyTime targetLen encUnary encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.unary_mul' (.const 2) hinv_pt) (.const 1))
      ((ComputableInPolyTime.unary_eval p).comp hinv_pt)
  let extract (w : List Bool) : List Bool :=
    let pair := (Decoder.pair Decoder.bits Decoder.bits).decode w
    let raw := encPair encBits encBits (peelTranscript d pair.1, pair.2)
    let t := targetLen w.length
    raw.take t ++ List.replicate (t - raw.length) false
  have hextract_len (w : List Bool) : (extract w).length = targetLen w.length := by
    simp only [extract, List.length_append, List.length_take, List.length_replicate]
    omega
  have hextract_pt : ComputableInPolyTime extract encBits encBits := by
    have hdec := (Decoder.pair Decoder.bits Decoder.bits).computableInPolyTime
    have hraw : ComputableInPolyTime
        (fun w => encPair encBits encBits
          (peelTranscript d ((Decoder.pair Decoder.bits Decoder.bits).decode w).1,
           ((Decoder.pair Decoder.bits Decoder.bits).decode w).2)) encBits encBits :=
      ComputableInPolyTime.bitsAppend
        ((ComputableInPolyTime.bitsFrame encBits).comp
          ((computableInPolyTime_peelTranscript d).comp
            ((ComputableInPolyTime.fst encBits encBits).comp hdec)))
        ((ComputableInPolyTime.snd encBits encBits).comp hdec)
    have hwlen : ComputableInPolyTime (fun w : List Bool => w.length) encBits encUnary :=
      (ComputableInPolyTime.length encBool).comp ComputableInPolyTime.bitsToList
    have ht : ComputableInPolyTime (fun w : List Bool => targetLen w.length) encBits encUnary :=
      htarget_pt.comp hwlen
    have hrawlen : ComputableInPolyTime
        (fun w => (encPair encBits encBits
          (peelTranscript d ((Decoder.pair Decoder.bits Decoder.bits).decode w).1,
           ((Decoder.pair Decoder.bits Decoder.bits).decode w).2)).length) encBits encUnary :=
      (ComputableInPolyTime.length encBool).comp (ComputableInPolyTime.bitsToList.comp hraw)
    have htake : ComputableInPolyTime
        (fun w => (encPair encBits encBits
          (peelTranscript d ((Decoder.pair Decoder.bits Decoder.bits).decode w).1,
           ((Decoder.pair Decoder.bits Decoder.bits).decode w).2)).take (targetLen w.length))
        encBits encBits :=
      ComputableInPolyTime.bitsTakeWithInput hraw ht
    have hpad : ComputableInPolyTime
        (fun w => List.replicate (targetLen w.length - (encPair encBits encBits
          (peelTranscript d ((Decoder.pair Decoder.bits Decoder.bits).decode w).1,
           ((Decoder.pair Decoder.bits Decoder.bits).decode w).2)).length) false)
        encBits encBits :=
      (ComputableInPolyTime.bitsReplicate false).comp (ComputableInPolyTime.unary_sub' ht hrawlen)
    exact ComputableInPolyTime.bitsAppend htake hpad
  obtain ⟨F_ext, _, hFext_pf, _, hFext_dist⟩ :=
    UniformDualOracleCircuit.exists_ofPolyTimeList hextract_pt htarget_pt hextract_len
  let V_rounds : ℕ → UniformDualOracleCircuit
    | 0 => F_ext.comp V
    | _ + 1 => UniformDualOracleCircuit.ofConst [false]
  have hV_rounds_ok : ∀ r < d + 1, (V_rounds r).IsProofFree ∧ ∀ n, 0 < (V_rounds r).outLen n := by
    intro r _
    cases r with
    | zero =>
      refine ⟨UniformDualOracleCircuit.isProofFree_comp hFext_pf hVpf, fun n => ?_⟩
      simp only [V_rounds, UniformDualOracleCircuit.outLen_comp]
      exact hVout _
    | succ r =>
      refine ⟨UniformDualOracleCircuit.isProofFree_ofConst [false], fun n => ?_⟩
      simp [V_rounds]
  have hval_eq (x : List Bool) : ∀ r ≤ d, ∀ h : List Bool,
      h.length = qcipHistLen p x.length (d - r) → peelTranscript (d - r) h = x →
      qcipValue p V_rounds O x (r + 1) h = qcipValue p (fun _ => V) O x 1 x := by
    intro r
    induction r with
    | zero =>
      intro _ h hlen hpeel
      simp only [Nat.sub_zero] at hlen hpeel
      simp only [Nat.zero_add, qcipValue_one]
      congr 1
      ext v
      simp only [Set.mem_image, Set.mem_univ, true_and]
      refine exists_congr fun m => ?_
      have hacc : (V_rounds 0).acceptProb O [] (encPair encBits encBits (h, List.ofFn m)) =
          V.acceptProb O [] (encPair encBits encBits (x, List.ofFn m)) := by
        dsimp only [V_rounds]
        rw [UniformDualOracleCircuit.acceptProb_comp F_ext V hVout O [] _,
          hFext_dist O [] _, tsum_eq_single (extract (encPair encBits encBits (h, List.ofFn m)))
            (fun w hw => by rw [PMF.pure_apply_of_ne _ _ hw, ENNReal.toReal_zero, zero_mul])]
        simp only [PMF.pure_apply_self, ENNReal.toReal_one, one_mul]
        congr 1
        have hwlen : (encPair encBits encBits (h, List.ofFn m)).length = finalLen x.length := by
          simp [finalLen, hlen]
        have hinv : invN (encPair encBits encBits (h, List.ofFn m)).length = x.length := by
          rw [hwlen]; exact invStrictMono_apply hfinal_mono hfinal_le x.length
        simp only [extract, (Decoder.pair Decoder.bits Decoder.bits).decode_enc, hpeel,
          targetLen, hinv]
        have hrawlen : (encPair encBits encBits (x, List.ofFn m)).length =
            2 * x.length + 1 + p.eval x.length := by simp
        rw [hrawlen, Nat.sub_self, List.replicate_zero, List.append_nil,
          List.take_of_length_le hrawlen.le]
      rw [hacc]
    | succ r ih =>
      intro hr h hlen hpeel
      conv_lhs => rw [qcipValue_add_two]
      have hconst (m : Fin (p.eval x.length) → Bool) :
          (∑' ch : List Bool,
            ((V_rounds (r + 1)).outputDist O []
                (encPair encBits encBits (h, List.ofFn m)) ch).toReal *
              qcipValue p V_rounds O x (r + 1)
                (encPair encBits encBits (encPair encBits encBits (h, List.ofFn m), ch))) =
          qcipValue p (fun _ => V) O x 1 x := by
        have hdist : (V_rounds (r + 1)).outputDist O []
            (encPair encBits encBits (h, List.ofFn m)) = PMF.pure [false] :=
          UniformDualOracleCircuit.outputDist_ofConst [false] O [] _
        rw [hdist, tsum_eq_single [false] (fun ch hch => by
          rw [PMF.pure_apply_of_ne _ _ hch, ENNReal.toReal_zero, zero_mul]),
          PMF.pure_apply_self, ENNReal.toReal_one, one_mul]
        have hsub : d - r = (d - (r + 1)) + 1 := by omega
        refine ih (by omega) _ ?_ ?_
        · rw [hsub, qcipHistLen]
          simp [hlen]
        · rw [hsub, peelTranscript_step, hpeel]
      have hfn : (fun m : Fin (p.eval x.length) → Bool =>
          let hist' := encPair encBits encBits (h, List.ofFn m)
          ∑' ch : List Bool,
            ((V_rounds (r + 1)).outputDist O [] hist' ch).toReal *
              qcipValue p V_rounds O x (r + 1) (encPair encBits encBits (hist', ch))) =
          fun _ => qcipValue p (fun _ => V) O x 1 x := funext hconst
      rw [hfn]
      have hne : (Set.univ : Set (Fin (p.eval x.length) → Bool)).Nonempty := Set.univ_nonempty
      rw [hne.image_const, csSup_singleton]
  refine ⟨p, V_rounds, hV_rounds_ok, fun x hx => ?_, fun x hx => ?_⟩
  · rw [hval_eq x d le_rfl x (by simp [qcipHistLen]) (by simp [peelTranscript])]
    have hmem : A ∈ QCIPWithOracle c s 1 O :=
      QCMAWithOracle_eq_QCIPWithOracle_one c s O ▸ ⟨p, V, hVpf, hVout, hyes, hno⟩
    -- Directly evaluate the 1-round `sSup` from `hyes`
    obtain ⟨y, hylen, hacc⟩ := hyes x hx
    rw [qcipValue_one]
    obtain ⟨m₀, hsup, hmax⟩ := exists_eq_sSup_image_univ
      (fun m : Fin (p.eval x.length) → Bool =>
        V.acceptProb O [] (encPair encBits encBits (x, List.ofFn m)))
    rw [hsup]
    let m : Fin (p.eval x.length) → Bool := fun i => y[i.1]'(by omega)
    have hm : List.ofFn m = y := List.ext_getElem (by simp [hylen]) fun i _ _ => by simp [m]
    exact hacc.trans (hm ▸ hmax m)
  · rw [hval_eq x d le_rfl x (by simp [qcipHistLen]) (by simp [peelTranscript])]
    rw [qcipValue_one]
    obtain ⟨m₀, hsup, _⟩ := exists_eq_sSup_image_univ
      (fun m : Fin (p.eval x.length) → Bool =>
        V.acceptProb O [] (encPair encBits encBits (x, List.ofFn m)))
    rw [hsup]
    exact hno x hx (List.ofFn m₀) List.length_ofFn

/-! ### Polynomial-Time Uniformity of Coherent Proof Compilers -/

section CompilerPolyTime

variable {γ : Type} {encIn : γ ↪ List Bool}

/-- `binaryWord w a` is computable in polynomial time for unary width `w` and binary value `a`. -/
theorem computableInPolyTime_binaryWord {w a : γ → ℕ}
    (hw : ComputableInPolyTime w encIn encUnary)
    (ha : ComputableInPolyTime a encIn encNat) :
    ComputableInPolyTime (fun x => binaryWord (w x) (a x)) encIn encBits := by
  have hbits : ComputableInPolyTime (fun x => (a x).bits) encIn encBits :=
    (ComputableInPolyTime.of_eq (f := encNat) (encOut := encBits) fun _ => rfl).comp ha
  have hblen : ComputableInPolyTime (fun x => (a x).bits.length) encIn encUnary :=
    (ComputableInPolyTime.length encBool).comp (ComputableInPolyTime.bitsToList.comp hbits)
  unfold binaryWord
  exact ComputableInPolyTime.bitsAppend
    ((ComputableInPolyTime.bitsReplicate false).comp (ComputableInPolyTime.unary_sub' hw hblen))
    (ComputableInPolyTime.bitsReverse.comp hbits)

/-- Testing `a < 2 ^ w` is computable in polynomial time for binary `a` and unary `w`. -/
theorem computableInPolyTime_lt_two_pow {a w : γ → ℕ}
    (ha : ComputableInPolyTime a encIn encNat)
    (hw : ComputableInPolyTime w encIn encUnary) :
    ComputableInPolyTime (fun x => decide (a x < 2 ^ w x)) encIn encBool := by
  have hbits : ComputableInPolyTime (fun x => (a x).bits) encIn encBits :=
    (ComputableInPolyTime.of_eq (f := encNat) (encOut := encBits) fun _ => rfl).comp ha
  have hblen : ComputableInPolyTime (fun x => (a x).bits.length) encIn encUnary :=
    (ComputableInPolyTime.length encBool).comp (ComputableInPolyTime.bitsToList.comp hbits)
  convert ComputableInPolyTime.unary_le' hblen hw using 1
  funext x
  exact decide_eq_decide.mpr (by rw [← Nat.size_le, Nat.size_eq_bits_len])

/-- `matchAddrCodes` is computable in polynomial time. -/
theorem computableInPolyTime_matchAddrCodes {addr : γ → List ℕ} {bits : γ → List Bool}
    {anc : γ → ℕ} (haddr : ComputableInPolyTime addr encIn (encList encUnary))
    (hbits : ComputableInPolyTime bits encIn encBits)
    (hanc : ComputableInPolyTime anc encIn encUnary) :
    ComputableInPolyTime (fun x => matchAddrCodes (addr x) (bits x) (anc x))
      encIn (encList encGateCode) := by
  simp_rw [matchAddrCodes_eq_cons_flatMap]
  have hzip : ComputableInPolyTime (fun x => ((addr x).zip (bits x)).zipIdx)
      encIn (encList (encPair (encPair encUnary encBool) encUnary)) :=
    (ComputableInPolyTime.zipIdx _).comp
      ((ComputableInPolyTime.zip _ _).comp
        (haddr.prod (ComputableInPolyTime.bitsToList.comp hbits)))
  have hhead : ComputableInPolyTime (fun x => ((false, anc x, []) : GateCode)) encIn encGateCode :=
    (ComputableInPolyTime.const false).prod (hanc.prod (.const []))
  refine (ComputableInPolyTime.cons encGateCode).comp
    (hhead.prod (ComputableInPolyTime.flatMapWithInput hzip ?_))
  let E := encPair encIn (encPair (encPair encUnary encBool) encUnary)
  have hp2 : ComputableInPolyTime (fun q : γ × ((ℕ × Bool) × ℕ) => q.2.2) E encUnary :=
    (ComputableInPolyTime.snd _ _).comp (.snd _ _)
  have hp1 : ComputableInPolyTime (fun q : γ × ((ℕ × Bool) × ℕ) => q.2.1.1) E encUnary :=
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp (.snd _ _))
  have hcond : ComputableInPolyTime (fun q : γ × ((ℕ × Bool) × ℕ) => q.2.1.2) E encBool :=
    (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp (.snd _ _))
  have ha1 : ComputableInPolyTime (fun q : γ × ((ℕ × Bool) × ℕ) => anc q.1 + q.2.2) E encUnary :=
    ComputableInPolyTime.unary_add' (hanc.comp (.fst _ _)) hp2
  have hmid : ComputableInPolyTime
      (fun q : γ × ((ℕ × Bool) × ℕ) =>
        ((false, anc q.1 + q.2.2 + 1, [anc q.1 + q.2.2, q.2.1.1]) : GateCode)) E encGateCode :=
    (ComputableInPolyTime.const false).prod
      ((ComputableInPolyTime.unary_add' ha1 (.const 1)).prod
        ((ComputableInPolyTime.cons encUnary).comp
          (ha1.prod ((ComputableInPolyTime.cons encUnary).comp (hp1.prod (.const []))))))
  have hnot : ComputableInPolyTime
      (fun q : γ × ((ℕ × Bool) × ℕ) => ((false, q.2.1.1, []) : GateCode)) E encGateCode :=
    (ComputableInPolyTime.const false).prod (hp1.prod (.const []))
  have ht : ComputableInPolyTime
      (fun q : γ × ((ℕ × Bool) × ℕ) =>
        [((false, anc q.1 + q.2.2 + 1, [anc q.1 + q.2.2, q.2.1.1]) : GateCode)])
      E (encList encGateCode) :=
    (ComputableInPolyTime.cons encGateCode).comp (hmid.prod (.const []))
  have hf : ComputableInPolyTime
      (fun q : γ × ((ℕ × Bool) × ℕ) =>
        [((false, q.2.1.1, []) : GateCode),
         ((false, anc q.1 + q.2.2 + 1, [anc q.1 + q.2.2, q.2.1.1]) : GateCode),
         ((false, q.2.1.1, []) : GateCode)])
      E (encList encGateCode) :=
    (ComputableInPolyTime.cons encGateCode).comp
      (hnot.prod ((ComputableInPolyTime.cons encGateCode).comp
        (hmid.prod ((ComputableInPolyTime.cons encGateCode).comp (hnot.prod (.const []))))))
  exact hcond.ite' ht hf

private theorem computableInPolyTime_proofQueryLoop
    {addr : γ → List ℕ} {anc : γ → ℕ} {list : γ → List ℕ} {act : γ × ℕ → List GateCode}
    (haddr : ComputableInPolyTime addr encIn (encList encUnary))
    (hanc : ComputableInPolyTime anc encIn encUnary)
    (hlist : ComputableInPolyTime list encIn (encList encUnary))
    (hact : ComputableInPolyTime act (encPair encIn encUnary) (encList encGateCode)) :
    ComputableInPolyTime (fun x => (list x).flatMap fun j =>
      if j < 2 ^ (addr x).length then
        let m := matchAddrCodes (addr x) (binaryWord (addr x).length j) (anc x)
        m ++ act (x, j) ++ m.reverse
      else []) encIn (encList encGateCode) := by
  refine ComputableInPolyTime.flatMapWithInput hlist ?_
  have haddr' : ComputableInPolyTime (fun p : γ × ℕ => addr p.1)
      (encPair encIn encUnary) (encList encUnary) := haddr.comp (.fst _ _)
  have hlen' : ComputableInPolyTime (fun p : γ × ℕ => (addr p.1).length)
      (encPair encIn encUnary) encUnary := (ComputableInPolyTime.length encUnary).comp haddr'
  have hj_bin : ComputableInPolyTime (fun p : γ × ℕ => p.2) (encPair encIn encUnary) encNat :=
    ComputableInPolyTime.unary_to_binary.comp (.snd _ _)
  have hm : ComputableInPolyTime
      (fun p : γ × ℕ => matchAddrCodes (addr p.1) (binaryWord (addr p.1).length p.2) (anc p.1))
      (encPair encIn encUnary) (encList encGateCode) :=
    computableInPolyTime_matchAddrCodes haddr'
      (computableInPolyTime_binaryWord hlen' hj_bin) (hanc.comp (.fst _ _))
  have hthen : ComputableInPolyTime
      (fun p : γ × ℕ =>
        let m := matchAddrCodes (addr p.1) (binaryWord (addr p.1).length p.2) (anc p.1)
        m ++ act (p.1, p.2) ++ m.reverse)
      (encPair encIn encUnary) (encList encGateCode) :=
    (ComputableInPolyTime.listAppend encGateCode).comp
      (((ComputableInPolyTime.listAppend encGateCode).comp (hm.prod hact)).prod
        ((ComputableInPolyTime.listReverse encGateCode).comp hm))
  exact ((computableInPolyTime_lt_two_pow hj_bin hlen').ite' hthen (.const [])).of_enc_eq
    fun p => by simp only [decide_eq_true_eq]

/-- `compileSparseProofQuery` is computable in polynomial time. -/
theorem computableInPolyTime_compileSparseProofQuery
    {addr : γ → List ℕ} {target anc : γ → ℕ} {S : γ → List ℕ}
    (haddr : ComputableInPolyTime addr encIn (encList encUnary))
    (htarget : ComputableInPolyTime target encIn encUnary)
    (hanc : ComputableInPolyTime anc encIn encUnary)
    (hS : ComputableInPolyTime S encIn (encList encUnary)) :
    ComputableInPolyTime (fun x => compileSparseProofQuery (addr x) (target x) (anc x) (S x))
      encIn (encList encGateCode) := by
  have hact : ComputableInPolyTime
      (fun p : γ × ℕ => [((false, target p.1, [anc p.1 + (addr p.1).length]) : GateCode)])
      (encPair encIn encUnary) (encList encGateCode) := by
    have ha : ComputableInPolyTime (fun p : γ × ℕ => anc p.1 + (addr p.1).length)
        (encPair encIn encUnary) encUnary :=
      ComputableInPolyTime.unary_add' (hanc.comp (.fst _ _))
        ((ComputableInPolyTime.length encUnary).comp (haddr.comp (.fst _ _)))
    have hcs : ComputableInPolyTime (fun p : γ × ℕ => [anc p.1 + (addr p.1).length])
        (encPair encIn encUnary) (encList encUnary) :=
      (ComputableInPolyTime.cons encUnary).comp (ha.prod (.const []))
    have hg : ComputableInPolyTime
        (fun p : γ × ℕ => ((false, target p.1, [anc p.1 + (addr p.1).length]) : GateCode))
        (encPair encIn encUnary) encGateCode :=
      (ComputableInPolyTime.const false).prod ((htarget.comp (.fst _ _)).prod hcs)
    exact (ComputableInPolyTime.cons encGateCode).comp (hg.prod (.const []))
  exact (computableInPolyTime_proofQueryLoop haddr hanc hS hact).of_enc_eq fun x => by
    rw [compileSparseProofQuery_eq_flatMap]

/-- `compileExplicitProofQuery` is computable in polynomial time. -/
theorem computableInPolyTime_compileExplicitProofQuery
    {addr : γ → List ℕ} {target proofStart proofLen anc : γ → ℕ}
    (haddr : ComputableInPolyTime addr encIn (encList encUnary))
    (htarget : ComputableInPolyTime target encIn encUnary)
    (hstart : ComputableInPolyTime proofStart encIn encUnary)
    (hlen : ComputableInPolyTime proofLen encIn encUnary)
    (hanc : ComputableInPolyTime anc encIn encUnary) :
    ComputableInPolyTime
      (fun x => compileExplicitProofQuery (addr x) (target x) (proofStart x) (proofLen x) (anc x))
      encIn (encList encGateCode) := by
  have hact : ComputableInPolyTime
      (fun p : γ × ℕ =>
        [((false, target p.1, [anc p.1 + (addr p.1).length, proofStart p.1 + p.2]) : GateCode)])
      (encPair encIn encUnary) (encList encGateCode) := by
    have ha : ComputableInPolyTime (fun p : γ × ℕ => anc p.1 + (addr p.1).length)
        (encPair encIn encUnary) encUnary :=
      ComputableInPolyTime.unary_add' (hanc.comp (.fst _ _))
        ((ComputableInPolyTime.length encUnary).comp (haddr.comp (.fst _ _)))
    have hp : ComputableInPolyTime (fun p : γ × ℕ => proofStart p.1 + p.2)
        (encPair encIn encUnary) encUnary :=
      ComputableInPolyTime.unary_add' (hstart.comp (.fst _ _)) (.snd _ _)
    have hcs : ComputableInPolyTime
        (fun p : γ × ℕ => [anc p.1 + (addr p.1).length, proofStart p.1 + p.2])
        (encPair encIn encUnary) (encList encUnary) :=
      (ComputableInPolyTime.cons encUnary).comp
        (ha.prod ((ComputableInPolyTime.cons encUnary).comp (hp.prod (.const []))))
    have hg : ComputableInPolyTime
        (fun p : γ × ℕ =>
          ((false, target p.1, [anc p.1 + (addr p.1).length, proofStart p.1 + p.2]) : GateCode))
        (encPair encIn encUnary) encGateCode :=
      (ComputableInPolyTime.const false).prod ((htarget.comp (.fst _ _)).prod hcs)
    exact (ComputableInPolyTime.cons encGateCode).comp (hg.prod (.const []))
  exact (computableInPolyTime_proofQueryLoop haddr hanc (ComputableInPolyTime.range.comp hlen)
    hact).of_enc_eq fun x => by rw [compileExplicitProofQuery_eq_flatMap]; rfl

end CompilerPolyTime

/-! ### `QCPCP_Q[p, q]^O ⊆ QCMA^O` -/

/-- Replacing `.proofQuery` gates in a `DualOracleGateCode` list with `compileExplicitProofQuery`
against explicit proof wires `[proofStart, proofStart + proofLen)` and zeroed ancillas at `anc`. -/
private def compileExplicitGate (off proofStart proofLen anc : ℕ) :
    DualOracleGateCode → List DualOracleGateCode
  | .elem g => [.elem (g.shift off)]
  | .extQuery as t => [.extQuery (as.map (· + off)) (t + off)]
  | .proofQuery as t =>
    (compileExplicitProofQuery (as.map (· + off)) (t + off) proofStart proofLen anc).map .elem

private theorem computableInPolyTime_compileExplicitGate {γ : Type} {encIn : γ ↪ List Bool}
    {off proofStart proofLen anc : γ → ℕ} {g : γ → DualOracleGateCode}
    (hoff : ComputableInPolyTime off encIn encUnary)
    (hstart : ComputableInPolyTime proofStart encIn encUnary)
    (hlen : ComputableInPolyTime proofLen encIn encUnary)
    (hanc : ComputableInPolyTime anc encIn encUnary)
    (hg : ComputableInPolyTime g encIn DualOracleGateCode.enc) :
    ComputableInPolyTime
      (fun x => compileExplicitGate (off x) (proofStart x) (proofLen x) (anc x) (g x))
      encIn (encList DualOracleGateCode.enc) := by
  have htup : ComputableInPolyTime (fun x => DualOracleGateCode.toTupleEquiv (g x)) encIn
      (encPair encBool (encPair encBool (encPair encUnary (encList encUnary)))) :=
    (ComputableInPolyTime.of_eq (f := DualOracleGateCode.toTupleEquiv) fun _ => rfl).comp hg
  have hb1 : ComputableInPolyTime (fun x => (DualOracleGateCode.toTupleEquiv (g x)).1)
      encIn encBool := (ComputableInPolyTime.fst _ _).comp htup
  have hb2 : ComputableInPolyTime (fun x => (DualOracleGateCode.toTupleEquiv (g x)).2.1)
      encIn encBool :=
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp htup)
  have ht : ComputableInPolyTime (fun x => (DualOracleGateCode.toTupleEquiv (g x)).2.2.1)
      encIn encUnary :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp htup))
  have has : ComputableInPolyTime (fun x => (DualOracleGateCode.toTupleEquiv (g x)).2.2.2)
      encIn (encList encUnary) :=
    (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp htup))
  have has_shift : ComputableInPolyTime
      (fun x => (DualOracleGateCode.toTupleEquiv (g x)).2.2.2.map (· + off x))
      encIn (encList encUnary) :=
    ComputableInPolyTime.mapWithInput has
      (ComputableInPolyTime.unary_add' (.snd _ _) (hoff.comp (.fst _ _)))
  have ht_shift : ComputableInPolyTime
      (fun x => (DualOracleGateCode.toTupleEquiv (g x)).2.2.1 + off x) encIn encUnary :=
    ComputableInPolyTime.unary_add' ht hoff
  have hshift_single : ComputableInPolyTime (fun x => [(g x).shift (off x)])
      encIn (encList DualOracleGateCode.enc) :=
    (ComputableInPolyTime.cons DualOracleGateCode.enc).comp
      ((DualOracleGateCode.computableInPolyTime_shift hoff hg).prod (.const []))
  have hproof : ComputableInPolyTime
      (fun x => (compileExplicitProofQuery
        ((DualOracleGateCode.toTupleEquiv (g x)).2.2.2.map (· + off x))
        ((DualOracleGateCode.toTupleEquiv (g x)).2.2.1 + off x)
        (proofStart x) (proofLen x) (anc x)).map DualOracleGateCode.elem)
      encIn (encList DualOracleGateCode.enc) :=
    (ComputableInPolyTime.map (DualOracleGateCode.computableInPolyTime_elem .id')).comp
      (computableInPolyTime_compileExplicitProofQuery has_shift ht_shift hstart hlen hanc)
  have hcond : ComputableInPolyTime
      (fun x => (DualOracleGateCode.toTupleEquiv (g x)).1 &&
        (DualOracleGateCode.toTupleEquiv (g x)).2.1) encIn encBool :=
    ComputableInPolyTime.bool_and.comp (hb1.prod hb2)
  have hite := hcond.ite' hproof hshift_single
  convert hite using 1
  funext x
  cases hgx : g x with
  | elem c =>
    rcases c with ⟨b, t, cs⟩
    simp [compileExplicitGate]
  | extQuery as t =>
    simp [compileExplicitGate]
  | proofQuery as t =>
    simp [compileExplicitGate]

private theorem eval_compileExplicitGate_embedState {Vw W off proofStart proofLen anc : ℕ}
    {O : Set (List Bool)} {y : List Bool} (hylen : y.length = proofLen)
    (hoff : proofStart + proofLen ≤ off) (hVw : off + Vw ≤ anc) (hanc : anc + Vw < W)
    (emb : Fin Vw ↪ Fin W) (hemb : ∀ i : Fin Vw, (emb i : ℕ) = off + i.1)
    (baseZ : Fin W → Bool)
    (hbase_y : ∀ j < proofLen, readBit baseZ (proofStart + j) = y.getD j false)
    (hbase_anc : ∀ j ≤ Vw, readBit baseZ (anc + j) = false)
    {c : DualOracleGateCode} (hc : c.WellFormed Vw) (ψ : Qubits Vw) :
    Circuit.eval (DualOracleGateCode.toCircuit W O []
        (compileExplicitGate off proofStart proofLen anc c))
      (embedState emb baseZ ψ) =
      embedState emb baseZ (Circuit.eval (DualOracleGateCode.toCircuit Vw O y [c]) ψ) := by
  have hemb_eq : emb = blockEmb off (by omega) := by
    ext i; simp [hemb i, blockEmb_apply_val, add_comm]
  subst hemb_eq
  cases c with
  | elem g =>
    have hmap : compileExplicitGate off proofStart proofLen anc (.elem g) =
        [DualOracleGateCode.elem g].map (DualOracleGateCode.shift off) := rfl
    rw [hmap, DualOracleGateCode.eval_toCircuit_map_shift (show off + Vw ≤ W by omega) O []
        (cs := [.elem g]) (by simpa using hc),
      Circuit.eval_mapWires_embedState,
      DualOracleGateCode.toCircuit_congr_of_proofQueryCount_eq_zero _ O [] y (by
        simp)]
  | extQuery as t =>
    have hmap : compileExplicitGate off proofStart proofLen anc (.extQuery as t) =
        [DualOracleGateCode.extQuery as t].map (DualOracleGateCode.shift off) := rfl
    rw [hmap, DualOracleGateCode.eval_toCircuit_map_shift (show off + Vw ≤ W by omega) O []
        (cs := [.extQuery as t]) (by simpa using hc),
      Circuit.eval_mapWires_embedState,
      DualOracleGateCode.toCircuit_congr_of_proofQueryCount_eq_zero _ O [] y (by
        simp)]
  | proofQuery as t =>
    obtain ⟨hnodup, hbounds⟩ := hc
    have ht_lt : t < Vw := hbounds t (List.mem_cons_self ..)
    have ht_not : t ∉ as := (List.nodup_cons.mp hnodup).1
    have has_lt : ∀ a ∈ as, a < Vw := fun a ha => hbounds a (List.mem_cons_of_mem _ ha)
    have has_len : as.length ≤ Vw := by
      have hnd : as.Nodup := (List.nodup_cons.mp hnodup).2
      have hsub : as.toFinset ⊆ Finset.range Vw := fun a ha =>
        Finset.mem_range.mpr (has_lt a (List.mem_toFinset.mp ha))
      calc as.length = as.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
        _ ≤ (Finset.range Vw).card := Finset.card_le_card hsub
        _ = Vw := Finset.card_range Vw
    have hcl : GateCode.IsClassical W
        (compileExplicitProofQuery (as.map (· + off)) (t + off) proofStart proofLen anc) :=
      isClassical_compileExplicitProofQuery (by omega) (Or.inl (by omega)) (Or.inr (by omega))
        (by omega) (Or.inl (by omega))
        (fun a ha => by obtain ⟨a', ha', rfl⟩ := List.mem_map.mp ha; have := has_lt a' ha'; omega)
        (fun a ha => Or.inl (by
          obtain ⟨a', ha', rfl⟩ := List.mem_map.mp ha; have := has_lt a' ha'; omega))
        (by simp; omega)
    have hbasis (z : Fin Vw → Bool) :
        Circuit.eval (DualOracleGateCode.toCircuit W O []
            (compileExplicitGate off proofStart proofLen anc (.proofQuery as t)))
          (embedState (blockEmb off (by omega)) baseZ (ket z)) =
        embedState (blockEmb off (by omega)) baseZ
          (Circuit.eval (DualOracleGateCode.toCircuit Vw O y [.proofQuery as t]) (ket z)) := by
      rw [embedState_ket, compileExplicitGate, DualOracleGateCode.toCircuit_map_elem,
        Circuit.eval_ofCodes_ket hcl,
        DualOracleGateCode.toCircuit_singleton_proofQuery O y as t ⟨hnodup, hbounds⟩,
        Circuit.eval_cons, Circuit.eval_nil]
      have hx := DualOracleGateCode.eval_xorQuery_wireEmb_ket (m := Vw) as t ⟨hnodup, hbounds⟩
        (fun l => y.getD (binaryValue l) false) z
      rw [hx, embedState_ket]
      congr 1
      apply funext_readBit
      intro p
      have hzero : ∀ j ≤ (as.map (· + off)).length,
          readBit (glue (blockEmb off (by omega)) z baseZ) (anc + j) = false := by
        intro j hj
        rw [List.length_map] at hj
        rw [GateCode.readBit_glue_of_forall_ne (blockEmb off (by omega)) _ _ fun i => by
          rw [blockEmb_apply_val]; omega]
        exact hbase_anc j (by omega)
      rw [readBit_classicalRun_compileExplicitProofQuery (by omega)
        (fun h => by
          obtain ⟨a', ha', heq⟩ := List.mem_map.mp h
          exact ht_not ((show t = a' by omega) ▸ ha'))
        (Or.inl (by omega)) (Or.inr (by omega)) (by omega) (Or.inl (by omega))
        (fun a ha => by obtain ⟨a', ha', rfl⟩ := List.mem_map.mp ha; have := has_lt a' ha'; omega)
        (fun a ha => Or.inl (by
          obtain ⟨a', ha', rfl⟩ := List.mem_map.mp ha; have := has_lt a' ha'; omega))
        (by simp; omega) _ hzero p]
      have hy_list : (List.range proofLen).map
          (fun j => readBit (glue (blockEmb off (by omega)) z baseZ) (proofStart + j)) = y := by
        apply List.ext_getElem (by simp [hylen])
        intro j hj₁ hj₂
        simp only [List.getElem_map, List.getElem_range]
        rw [GateCode.readBit_glue_of_forall_ne (blockEmb off (by omega)) _ _ fun i => by
          rw [blockEmb_apply_val]; omega,
          hbase_y j (by omega), List.getD_eq_getElem _ _ hj₂]
      have haddr_eq : (as.map (· + off)).map (readBit (glue (blockEmb off (by omega)) z baseZ)) =
          as.map (readBit z) := by
        rw [List.map_map]
        refine List.map_congr_left fun a ha => ?_
        have ha_lt : a < Vw := has_lt a ha
        simp only [Function.comp_apply]
        have hpos : a + off = ((blockEmb off (by omega) ⟨a, ha_lt⟩ : Fin W) : ℕ) := by
          rw [blockEmb_apply_val]
        rw [hpos, readBit_fin, glue_apply_emb, readBit_of_lt _ ha_lt]
      rw [hy_list, haddr_eq]
      by_cases hp : p = t + off
      · subst hp
        rw [ite_eq_left rfl]
        have hpos : t + off = ((blockEmb off (by omega) ⟨t, ht_lt⟩ : Fin W) : ℕ) := by
          rw [blockEmb_apply_val]
        rw [hpos, readBit_fin, glue_apply_emb, readBit_fin, glue_apply_emb, Function.update_self]
      · rw [ite_eq_right hp]
        by_cases hpin : off ≤ p ∧ p < off + Vw
        · let emb' : Fin Vw ↪ Fin W := blockEmb off (by omega)
          have hpos : p = ((emb' ⟨p - off, by omega⟩ : Fin W) : ℕ) := by
            dsimp only [emb']; rw [blockEmb_apply_val]; dsimp only; omega
          rw [hpos, readBit_fin, glue_apply_emb, readBit_fin, glue_apply_emb,
            Function.update_of_ne (by
              intro h; have := congrArg Fin.val h; dsimp only at this; omega)]
        · rw [GateCode.readBit_glue_of_forall_ne (blockEmb off (by omega)) _ _ fun i => by
              rw [blockEmb_apply_val]; omega,
            GateCode.readBit_glue_of_forall_ne (blockEmb off (by omega)) _ _ fun i => by
              rw [blockEmb_apply_val]; omega]
    rw [← sum_smul_ket ψ, map_sum, map_sum, map_sum, map_sum]
    refine sum_congr rfl fun z _ => ?_
    rw [map_smul, map_smul, map_smul, map_smul, hbasis z]

/-- **`QCPCP_{Q, c, s}[p, q]^O ⊆ QCMA_{c, s}^O`** for polynomial proof length `p` (`main.tex:872`):
given explicit proof `y` in `encPair (x, y)`, every `.proofQuery` gate is compiled coherently via
`compileExplicitProofQuery`. -/
theorem QCPCPQWithOracle_subset_QCMAWithOracle (p : Polynomial ℕ) (q : ℕ → ℕ)
    (c s : ℕ → ℝ) (O : Set (List Bool)) :
    QCPCPQWithOracle (fun n => p.eval n) q c s O ⊆ QCMAWithOracle c s O := by
  rintro A ⟨V, _, hVout, hyes, hno⟩
  let sumLen (n : ℕ) : ℕ := n + p.eval n
  have hsum_mono : StrictMono sumLen := fun a b hab => by
    have h2 : p.eval a ≤ p.eval b := eval_poly_mono p hab.le
    dsimp only [sumLen]; omega
  have hsum_le : ∀ n, n ≤ sumLen n := fun n => Nat.le_add_right _ _
  have hsum_pt : ComputableInPolyTime sumLen encUnary encUnary :=
    ComputableInPolyTime.unary_add' .id' (ComputableInPolyTime.unary_eval p)
  let invS := invStrictMono sumLen
  have hinvS_pt : ComputableInPolyTime invS encUnary encUnary :=
    computableInPolyTime_invStrictMono hsum_pt
  let pairLen (n : ℕ) : ℕ := 2 * n + 1 + p.eval n
  have hpair_mono : StrictMono pairLen := fun a b hab => by
    have := hsum_mono hab; dsimp only [pairLen, sumLen] at *; omega
  have hpair_le : ∀ n, n ≤ pairLen n := fun n => by dsimp only [pairLen]; omega
  have hpair_pt : ComputableInPolyTime pairLen encUnary encUnary :=
    ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_mul' (.const 2) .id') (.const 1))
      (ComputableInPolyTime.unary_eval p)
  let invP := invStrictMono pairLen
  have hinvP_pt : ComputableInPolyTime invP encUnary encUnary :=
    computableInPolyTime_invStrictMono hpair_pt
  let unpackLen (L : ℕ) : ℕ := sumLen (invP L)
  have hunpackLen_pt : ComputableInPolyTime unpackLen encUnary encUnary := hsum_pt.comp hinvP_pt
  let unpack (w : List Bool) : List Bool :=
    let pair := (Decoder.pair Decoder.bits Decoder.bits).decode w
    let raw := pair.1 ++ pair.2
    let t := unpackLen w.length
    raw.take t ++ List.replicate (t - raw.length) false
  have hunpack_len (w : List Bool) : (unpack w).length = unpackLen w.length := by
    simp only [unpack, List.length_append, List.length_take, List.length_replicate]; omega
  have hunpack_pt : ComputableInPolyTime unpack encBits encBits := by
    have hdec := (Decoder.pair Decoder.bits Decoder.bits).computableInPolyTime
    have hraw : ComputableInPolyTime
        (fun w => ((Decoder.pair Decoder.bits Decoder.bits).decode w).1 ++
          ((Decoder.pair Decoder.bits Decoder.bits).decode w).2) encBits encBits :=
      ComputableInPolyTime.bitsAppend
        ((ComputableInPolyTime.fst encBits encBits).comp hdec)
        ((ComputableInPolyTime.snd encBits encBits).comp hdec)
    have hwlen : ComputableInPolyTime (fun w : List Bool => w.length) encBits encUnary :=
      (ComputableInPolyTime.length encBool).comp ComputableInPolyTime.bitsToList
    have ht := hunpackLen_pt.comp hwlen
    have hrawlen : ComputableInPolyTime
        (fun w => (((Decoder.pair Decoder.bits Decoder.bits).decode w).1 ++
          ((Decoder.pair Decoder.bits Decoder.bits).decode w).2).length) encBits encUnary :=
      (ComputableInPolyTime.length encBool).comp (ComputableInPolyTime.bitsToList.comp hraw)
    exact ComputableInPolyTime.bitsAppend
      (ComputableInPolyTime.bitsTakeWithInput hraw ht)
      ((ComputableInPolyTime.bitsReplicate false).comp (ComputableInPolyTime.unary_sub' ht hrawlen))
  obtain ⟨F_unpack, _, hFunpack_pf, _, hFunpack_dist⟩ :=
    UniformDualOracleCircuit.exists_ofPolyTimeList hunpack_pt hunpackLen_pt hunpack_len
  -- Build explicit proof-free verifier `V_exp` receiving `x ++ y` of length `L = n + p.eval n`
  let nOf (L : ℕ) : ℕ := invS L
  let off (L : ℕ) : ℕ := max L (nOf L + p.eval (nOf L))
  let anc (L : ℕ) : ℕ := off L + V.width (nOf L)
  let W (L : ℕ) : ℕ := anc L + V.width (nOf L) + 1
  have hnOf_pt : ComputableInPolyTime nOf encUnary encUnary := hinvS_pt
  have hoff_pt : ComputableInPolyTime off encUnary encUnary :=
    ComputableInPolyTime.unary_max.comp
      (ComputableInPolyTime.id'.prod
        (ComputableInPolyTime.unary_add' hnOf_pt
          ((ComputableInPolyTime.unary_eval p).comp hnOf_pt)))
  have hVw_pt : ComputableInPolyTime (fun L => V.width (nOf L)) encUnary encUnary :=
    V.computableInPolyTime_width.comp hnOf_pt
  have hanc_pt : ComputableInPolyTime anc encUnary encUnary :=
    ComputableInPolyTime.unary_add' hoff_pt hVw_pt
  have hW_pt : ComputableInPolyTime W encUnary encUnary :=
    ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_add' hanc_pt hVw_pt) (.const 1)
  let V_exp : UniformDualOracleCircuit := {
    width := W
    outStart L := off L + V.outStart (nOf L)
    outLen L := V.outLen (nOf L)
    gates L :=
      (copyBlockCodes 0 (off L) (nOf L)).map DualOracleGateCode.elem ++
        (V.gates (nOf L)).flatMap
          (compileExplicitGate (off L) (nOf L) (p.eval (nOf L)) (anc L))
    computableInPolyTime_width := hW_pt
    computableInPolyTime_outStart :=
      ComputableInPolyTime.unary_add' hoff_pt (V.computableInPolyTime_outStart.comp hnOf_pt)
    computableInPolyTime_outLen := V.computableInPolyTime_outLen.comp hnOf_pt
    computableInPolyTime_gates := by
      have hcopy :=
        (ComputableInPolyTime.map (DualOracleGateCode.computableInPolyTime_elem .id')).comp
          (computableInPolyTime_copyBlockCodes (.const 0) hoff_pt hnOf_pt)
      have hbody : ComputableInPolyTime
          (fun L => (V.gates (nOf L)).flatMap
            (compileExplicitGate (off L) (nOf L) (p.eval (nOf L)) (anc L)))
          encUnary (encList DualOracleGateCode.enc) := by
        have h1 : ComputableInPolyTime (fun q : ℕ × DualOracleGateCode => off q.1)
            (encPair encUnary DualOracleGateCode.enc) encUnary :=
          hoff_pt.comp (.fst encUnary DualOracleGateCode.enc)
        have h2 : ComputableInPolyTime (fun q : ℕ × DualOracleGateCode => nOf q.1)
            (encPair encUnary DualOracleGateCode.enc) encUnary :=
          hnOf_pt.comp (.fst encUnary DualOracleGateCode.enc)
        have h3 : ComputableInPolyTime (fun q : ℕ × DualOracleGateCode => p.eval (nOf q.1))
            (encPair encUnary DualOracleGateCode.enc) encUnary :=
          ((ComputableInPolyTime.unary_eval p).comp hnOf_pt).comp
            (.fst encUnary DualOracleGateCode.enc)
        have h4 : ComputableInPolyTime (fun q : ℕ × DualOracleGateCode => anc q.1)
            (encPair encUnary DualOracleGateCode.enc) encUnary :=
          hanc_pt.comp (.fst encUnary DualOracleGateCode.enc)
        exact ComputableInPolyTime.flatMapWithInput (V.computableInPolyTime_gates.comp hnOf_pt)
          (computableInPolyTime_compileExplicitGate h1 h2 h3 h4
            (.snd encUnary DualOracleGateCode.enc))
      exact (ComputableInPolyTime.listAppend DualOracleGateCode.enc).comp (hcopy.prod hbody)
    le_width L := by dsimp only [W, anc, off]; omega
    out_le_width L := by have := V.out_le_width (nOf L); dsimp only [W, anc]; omega
    width_pos L := by dsimp only [W]; omega
    wellFormed L c hc := by
      rcases List.mem_append.mp hc with hc | hc
      · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hc
        exact (isClassical_copyBlockCodes (W := W L) (Or.inl (by dsimp only [off]; omega))
          (by dsimp only [W, anc, off]; omega)
          (by have := V.le_width (nOf L); dsimp only [W, anc]; omega) g hg).2
      · obtain ⟨g, hg, hc⟩ := List.mem_flatMap.mp hc
        have hwf := V.wellFormed (nOf L) g hg
        cases g with
        | elem e =>
          simp only [compileExplicitGate, List.mem_singleton] at hc
          subst hc
          exact GateCode.WellFormed.shift (by dsimp only [W, anc]; omega) hwf
        | extQuery as t =>
          simp only [compileExplicitGate, List.mem_singleton] at hc
          subst hc
          exact DualOracleGateCode.WellFormed.shift (g := .extQuery as t)
            (by dsimp only [W, anc]; omega) hwf
        | proofQuery as t =>
          simp only [compileExplicitGate, List.mem_map] at hc
          obtain ⟨e, he, rfl⟩ := hc
          obtain ⟨hnodup, hbounds⟩ := hwf
          have ht_lt : t < V.width (nOf L) := hbounds t (List.mem_cons_self ..)
          have has_lt : ∀ a ∈ as, a < V.width (nOf L) := fun a ha =>
            hbounds a (List.mem_cons_of_mem _ ha)
          have has_len : as.length ≤ V.width (nOf L) := by
            have hnd : as.Nodup := (List.nodup_cons.mp hnodup).2
            have hsub : as.toFinset ⊆ Finset.range (V.width (nOf L)) := fun a ha =>
              Finset.mem_range.mpr (has_lt a (List.mem_toFinset.mp ha))
            calc as.length = as.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
              _ ≤ (Finset.range (V.width (nOf L))).card := Finset.card_le_card hsub
              _ = V.width (nOf L) := Finset.card_range _
          exact (isClassical_compileExplicitProofQuery (W := W L)
            (by dsimp only [W, anc]; omega) (Or.inl (by dsimp only [anc]; omega))
            (Or.inr (by dsimp only [off]; omega)) (by dsimp only [W, anc, off]; omega)
            (Or.inl (by dsimp only [anc, off]; omega))
            (fun a ha => by
              obtain ⟨a', ha', rfl⟩ := List.mem_map.mp ha
              have := has_lt a' ha'; dsimp only [W, anc]; omega)
            (fun a ha => Or.inl (by
              obtain ⟨a', ha', rfl⟩ := List.mem_map.mp ha
              have := has_lt a' ha'; dsimp only [anc]; omega))
            (by simp only [List.length_map]; dsimp only [W]; omega) e he).2
  }
  have hVexp_pf : V_exp.IsProofFree := by
    intro L
    rw [DualOracleGateCode.proofQueryCount_eq_countP, List.countP_eq_zero]
    intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hc; simp
    · obtain ⟨g, _, hc⟩ := List.mem_flatMap.mp hc
      cases g with
      | elem _ =>
        simp only [compileExplicitGate, List.mem_singleton] at hc
        subst hc; simp
      | extQuery _ _ =>
        simp only [compileExplicitGate, List.mem_singleton] at hc
        subst hc; simp
      | proofQuery _ _ =>
        simp only [compileExplicitGate, List.mem_map] at hc
        obtain ⟨_, _, rfl⟩ := hc; simp
  have hVexp_acc (x y : List Bool) (hylen : y.length = p.eval x.length) :
      V_exp.acceptProb O [] (x ++ y) = V.acceptProb O y x := by
    let n := x.length
    have hL : (x ++ y).length = sumLen n := by simp [sumLen, hylen, n]
    have hnOf : nOf (x ++ y).length = n := by rw [hL]; exact invStrictMono_apply hsum_mono hsum_le n
    have hoff_eq : off (x ++ y).length = sumLen n := by
      dsimp only [off]; rw [hnOf, hL]; simp [sumLen]
    set L := (x ++ y).length
    let emb : Fin (V.width n) ↪ Fin (W L) := blockEmb (off L) (by
      dsimp only [W, anc]; rw [hnOf]; omega)
    let baseZ : Fin (W L) → Bool := inputState (W L) (x ++ y)
    have hcopy_cl : GateCode.IsClassical (W L) (copyBlockCodes 0 (off L) (nOf L)) :=
      isClassical_copyBlockCodes (Or.inl (by dsimp only [off]; omega))
        (by dsimp only [W, anc, off]; omega)
        (by have := V.le_width (nOf L); dsimp only [W, anc]; omega)
    have hstep1 : Circuit.eval (DualOracleGateCode.toCircuit (W L) O []
        ((copyBlockCodes 0 (off L) (nOf L)).map DualOracleGateCode.elem)) (ket baseZ) =
        embedState emb baseZ (ket (inputState (V.width n) x)) := by
      rw [DualOracleGateCode.toCircuit_map_elem, Circuit.eval_ofCodes_ket hcopy_cl, embedState_ket]
      congr 1
      apply funext_readBit
      intro q
      rw [readBit_classicalRun_copyBlockCodes (Or.inl (by dsimp only [off]; omega))
        (by dsimp only [W, anc, off]; omega)
        (by have := V.le_width (nOf L); dsimp only [W, anc]; omega)]
      by_cases hqin : off L ≤ q ∧ q < off L + V.width n
      · have hfin : (⟨q, by dsimp only [W, anc]; rw [hnOf]; omega⟩ : Fin (W L)) =
            emb ⟨q - off L, by omega⟩ := by
          ext; simp [emb, blockEmb_apply_val]; omega
        rw [readBit_of_lt (glue emb _ _) (by dsimp only [W, anc]; rw [hnOf]; omega),
          hfin, glue_apply_emb, ← readBit_fin (inputState (V.width n) x),
          readBit_inputState (V.le_width n)]
        have hbase_q : readBit baseZ q = false :=
          readBit_inputState_of_le (le_trans (le_max_left L _) hqin.1)
        by_cases hqn : q < off L + n
        · rw [ite_eq_left (by rw [hnOf]; omega), hbase_q, Bool.false_xor, Nat.zero_add,
            readBit_inputState (by dsimp only [W, anc, off]; omega),
            List.getD_eq_getElem _ _ (by simp [hylen]; dsimp only [n] at *; omega),
            List.getD_eq_getElem _ _ (by dsimp only [n] at *; omega),
            List.getElem_append_left (by dsimp only [n] at *; omega)]
        · rw [ite_eq_right (by rw [hnOf]; omega), hbase_q,
            List.getD_eq_default _ _ (by dsimp only [n] at *; omega)]
      · rw [ite_eq_right (by have := V.le_width n; rw [hnOf]; omega),
          GateCode.readBit_glue_of_forall_ne emb _ _ fun i => by
            simp [emb, blockEmb_apply_val]; omega]
    have hlist_eval : ∀ (cs : List DualOracleGateCode), (∀ c ∈ cs, c.WellFormed (V.width n)) →
        ∀ (ψ : Qubits (V.width n)),
          Circuit.eval (DualOracleGateCode.toCircuit (W L) O []
            (cs.flatMap (compileExplicitGate (off L) n (p.eval n) (anc L))))
            (embedState emb baseZ ψ) =
          embedState emb baseZ
            (Circuit.eval (DualOracleGateCode.toCircuit (V.width n) O y cs) ψ) := by
      intro cs
      induction cs with
      | nil =>
        intro _ ψ
        simp only [List.flatMap_nil, DualOracleGateCode.toCircuit_nil, Circuit.eval_nil]
      | cons c cs ih =>
        intro hwf ψ
        rw [List.flatMap_cons, DualOracleGateCode.toCircuit_append, Circuit.eval_append,
          DualOracleGateCode.toCircuit_cons, Circuit.eval_append]
        have hc := eval_compileExplicitGate_embedState (Vw := V.width n) (W := W L)
          (off := off L) (proofStart := n) (proofLen := p.eval n) (anc := anc L)
          (O := O) hylen (by rw [hoff_eq])
          (by dsimp only [anc]; rw [hnOf]) (by dsimp only [W]; rw [hnOf]; omega)
          emb (fun i => by simp [emb, blockEmb_apply_val, add_comm]) baseZ
          (fun j hj => by
            rw [readBit_inputState (by dsimp only [W, anc, off]; omega),
              List.getD_eq_getElem _ _ (by simp [hylen]; dsimp only [n] at *; omega),
              List.getD_eq_getElem _ _ (by dsimp only [n] at *; omega),
              List.getElem_append_right (by dsimp only [n] at *; omega)]
            simp [n])
          (fun j _ => readBit_inputState_of_le (by dsimp only [anc, off]; omega))
          (hwf c (List.mem_cons_self ..)) ψ
        rw [hc]
        exact ih (fun c' hc' => hwf c' (List.mem_cons_of_mem _ hc')) _
    have hrun_eq : V_exp.runState O [] (x ++ y) =
        embedState emb baseZ (V.runState O y x) := by
      rw [UniformDualOracleCircuit.runState_eq_run, UniformDualOracleCircuit.runState_eq_run]
      dsimp only [V_exp]
      rw [Circuit.run, Circuit.run, DualOracleGateCode.toCircuit_append, Circuit.eval_append,
        hstep1]
      have hcast : (V.gates (nOf L)).flatMap
          (compileExplicitGate (off L) (nOf L) (p.eval (nOf L)) (anc L)) =
          (V.gates n).flatMap (compileExplicitGate (off L) n (p.eval n) (anc L)) := by
        rw [hnOf]
      rw [hcast]
      exact hlist_eval (V.gates n) (V.wellFormed n) (ket (inputState (V.width n) x))
    rw [UniformDualOracleCircuit.acceptProb_eq_measureProb,
      UniformDualOracleCircuit.acceptProb_eq_measureProb]
    rw [hrun_eq]
    let glueEmb : (Fin (V.width n) → Bool) ↪ (Fin (W L) → Bool) :=
      ⟨fun z => glue emb z baseZ, fun z₁ z₂ h => by simpa using congrArg (· ∘ emb) h⟩
    have hglue_apply (z : Fin (V.width n) → Bool) : glueEmb z = glue emb z baseZ := rfl
    have hS : onesAt (W L) [V_exp.outStart L] =
        (onesAt (V.width n) [V.outStart n]).map glueEmb ∪
        (onesAt (W L) [V_exp.outStart L] \
          (onesAt (V.width n) [V.outStart n]).map glueEmb) := by
      ext Z
      simp only [mem_union, mem_sdiff]
      constructor
      · intro hZ
        by_cases hm : Z ∈ (onesAt (V.width n) [V.outStart n]).map glueEmb
        · exact Or.inl hm
        · exact Or.inr ⟨hZ, hm⟩
      · rintro (hm | ⟨hZ, _⟩)
        · obtain ⟨z, hz, rfl⟩ := mem_map.mp hm
          simp only [onesAt, mem_filter, mem_univ, true_and, List.forall_mem_singleton] at hz ⊢
          have hout_lt : V.outStart n < V.width n := by
            have := V.out_le_width n; have := hVout n; omega
          refine ⟨by dsimp only [V_exp, W, anc]; rw [hnOf]; omega, ?_⟩
          have hpos : (⟨V_exp.outStart L, by dsimp only [V_exp, W, anc]; rw [hnOf]; omega⟩ :
              Fin (W L)) = emb ⟨V.outStart n, hout_lt⟩ := by
            ext; simp [V_exp, emb, blockEmb_apply_val, hnOf, add_comm]
          rw [hglue_apply, hpos, glue_apply_emb]
          exact hz.2
        · exact hZ
    rw [measureProb, hS, sum_union disjoint_sdiff_self_right, sum_map]
    have hrest0 : ∑ Z ∈ onesAt (W L) [V_exp.outStart L] \
        (onesAt (V.width n) [V.outStart n]).map glueEmb,
        ‖(embedState emb baseZ (V.runState O y x)).ofLp Z‖ ^ 2 = 0 := by
      refine sum_eq_zero fun Z hZ => ?_
      obtain ⟨hZ1, hZnot⟩ := mem_sdiff.mp hZ
      by_cases hagree : AgreeOff emb Z baseZ
      · exfalso
        apply hZnot
        refine mem_map.mpr ⟨Z ∘ emb, ?_, ?_⟩
        · simp only [onesAt, mem_filter, mem_univ, true_and, List.forall_mem_singleton] at hZ1 ⊢
          have hout_lt : V.outStart n < V.width n := by
            have := V.out_le_width n; have := hVout n; omega
          refine ⟨hout_lt, ?_⟩
          have hpos : emb ⟨V.outStart n, hout_lt⟩ =
              ⟨V_exp.outStart L, by dsimp only [V_exp, W, anc]; rw [hnOf]; omega⟩ := by
            ext; simp [V_exp, emb, blockEmb_apply_val, hnOf, add_comm]
          simpa [Function.comp_apply, hpos] using hZ1.2
        · rw [hglue_apply]
          funext j
          by_cases hj : ∃ i, emb i = j
          · obtain ⟨i, rfl⟩ := hj; rw [glue_apply_emb]; rfl
          · push Not at hj; rw [glue_of_not _ _ _ hj, hagree j hj]
      · have h0 : (embedState emb baseZ (V.runState O y x)).ofLp Z = 0 := by
          rw [embedState_apply, ite_eq_right hagree]
        simp [h0]
    rw [hrest0, add_zero, measureProb]
    refine sum_congr rfl fun z _ => ?_
    rw [hglue_apply, embedState_apply, ite_eq_left (agreeOff_glue emb z baseZ), glue_comp]
  refine ⟨p, F_unpack.comp V_exp,
    UniformDualOracleCircuit.isProofFree_comp hFunpack_pf hVexp_pf,
    fun n => by simp only [UniformDualOracleCircuit.outLen_comp]; exact hVout _,
    fun x hx => ?_, fun x hx y hylen => ?_⟩
  · obtain ⟨y, hylen, hacc⟩ := hyes x hx
    refine ⟨y, hylen, ?_⟩
    rw [UniformDualOracleCircuit.acceptProb_comp F_unpack V_exp (fun _ => hVout _) O [] _,
      hFunpack_dist O [] _, tsum_eq_single (unpack (encPair encBits encBits (x, y)))
        (fun w hw => by rw [PMF.pure_apply_of_ne _ _ hw, ENNReal.toReal_zero, zero_mul]),
      PMF.pure_apply_self, ENNReal.toReal_one, one_mul]
    have hup : unpack (encPair encBits encBits (x, y)) = x ++ y := by
      have hlen_w : (encPair encBits encBits (x, y)).length = pairLen x.length := by
        simp [pairLen, hylen]
      have hinv : invP (encPair encBits encBits (x, y)).length = x.length := by
        rw [hlen_w]; exact invStrictMono_apply hpair_mono hpair_le x.length
      simp only [unpack, (Decoder.pair Decoder.bits Decoder.bits).decode_enc, unpackLen, hinv,
        sumLen]
      have hxy : (x ++ y).length = x.length + p.eval x.length := by simp [hylen]
      rw [hxy, Nat.sub_self, List.replicate_zero, List.append_nil, List.take_of_length_le hxy.le]
    rw [hup, hVexp_acc x y hylen]
    exact hacc
  · rw [UniformDualOracleCircuit.acceptProb_comp F_unpack V_exp (fun _ => hVout _) O [] _,
      hFunpack_dist O [] _, tsum_eq_single (unpack (encPair encBits encBits (x, y)))
        (fun w hw => by rw [PMF.pure_apply_of_ne _ _ hw, ENNReal.toReal_zero, zero_mul]),
      PMF.pure_apply_self, ENNReal.toReal_one, one_mul]
    have hup : unpack (encPair encBits encBits (x, y)) = x ++ y := by
      have hlen_w : (encPair encBits encBits (x, y)).length = pairLen x.length := by
        simp [pairLen, hylen]
      have hinv : invP (encPair encBits encBits (x, y)).length = x.length := by
        rw [hlen_w]; exact invStrictMono_apply hpair_mono hpair_le x.length
      simp only [unpack, (Decoder.pair Decoder.bits Decoder.bits).decode_enc, unpackLen, hinv,
        sumLen]
      have hxy : (x ++ y).length = x.length + p.eval x.length := by simp [hylen]
      rw [hxy, Nat.sub_self, List.replicate_zero, List.append_nil, List.take_of_length_le hxy.le]
    rw [hup, hVexp_acc x y hylen]
    exact hno x hx y hylen

end Papers.arxiv_2411_00946
