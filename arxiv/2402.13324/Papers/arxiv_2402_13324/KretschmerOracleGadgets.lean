module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Bouaziz--Ermann, Garazi Muguruza,
   "Quantum Pseudorandomness Cannot Be Shrunk In a Black-Box Way", arXiv:2402.13324,
   https://arxiv.org/abs/2402.13324. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_13324.CombinatorsSeq
public import Papers.arxiv_2402_13324.KretschmerOracleBounds

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

/-!
# Kretschmer Oracle QPT Gadgets and Block Concentration

Polynomial-time arithmetic helpers, single-final-measurement semantics, the deterministic 1-query
classical oracle reader, and simultaneous Hoeffding bounds across non-adaptive `iteratedBitPMF`
blocks, used in the `PromiseBQP^O = PromiseQMA^O` half of Theorem `thm:kre21`:

* `computableInPolyTime_natToBits`, `natLog2PlusOne`, `computableInPolyTime_twoPow_of_polyBounded`.
* `applyOracle_range_eq`, `pureStepState`, `classicalOutputPMF_single_final_measure`.
* `classicalOracleReader` and `classicalOutputPMF_classicalOracleReader`.
* `iteratedBitPMF_nonadaptive_block_bound`.
-/

public section

namespace Papers.arxiv_2402_13324

open Cslib.Quantum Turing.MultiTapeTM MeasureTheory Finset
open scoped BigOperators NNReal

/-! ### Polynomial-time arithmetic helpers (`natToBits`, `natLog2PlusOne`, `2 ^ f`) -/

theorem list_getLastD_eq_reverse_headD {α : Type*} (l : List α) (d : α) :
    l.getLastD d = l.reverse.headD d := by
  have hsnoc : ∀ (xs : List α) (x : α), (xs ++ [x]).getLastD d = x := by
    intro xs x
    induction xs with
    | nil => rfl
    | cons a rest ih =>
      cases rest with
      | nil => rfl
      | cons b u => exact ih
  refine List.reverseRecOn l rfl ?_
  intro xs x _
  rw [hsnoc, List.reverse_append, List.reverse_singleton, List.singleton_append, List.headD_cons]

private theorem foldl_natToBits_fst_le (l : List ℕ) (v : ℕ) (acc : List Bool) :
    (l.foldl (fun (st : ℕ × List Bool) _ => (st.1 / 2, st.2 ++ [decide (st.1 % 2 = 1)]))
      (v, acc)).1 ≤ v := by
  induction l generalizing v acc with
  | nil => exact le_rfl
  | cons _ rest ih =>
    simp only [List.foldl_cons]
    exact (ih (v / 2) _).trans (Nat.div_le_self v 2)

private theorem foldl_natToBits_snd_len (l : List ℕ) (v : ℕ) (acc : List Bool) :
    (l.foldl (fun (st : ℕ × List Bool) _ => (st.1 / 2, st.2 ++ [decide (st.1 % 2 = 1)]))
      (v, acc)).2.length = acc.length + l.length := by
  induction l generalizing v acc with
  | nil => simp
  | cons _ rest ih =>
    simp only [List.foldl_cons, ih, List.length_append, List.length_cons, List.length_nil]
    omega

theorem computableInPolyTime_natToBits :
    ComputableInPolyTime (fun p : ℕ × ℕ => natToBits p.1 p.2)
      (encPair encUnary encUnary) encBits := by
  let step : Unit → ℕ × List Bool → ℕ → ℕ × List Bool :=
    fun _ st _ => (st.1 / 2, st.2 ++ [decide (st.1 % 2 = 1)])
  have hstep : ComputableInPolyTime
      (fun s : (Unit × (ℕ × List Bool)) × ℕ => step s.1.1 s.1.2 s.2)
      (encPair (encPair encUnit (encPair encUnary encBits)) encUnary)
      (encPair encUnary encBits) := by
    dsimp only [step]
    have hdiv : ComputableInPolyTime
        (fun s : (Unit × (ℕ × List Bool)) × ℕ => s.1.2.1 / 2)
        (encPair (encPair encUnit (encPair encUnary encBits)) encUnary) encUnary :=
      (ComputableInPolyTime.unary_div_const 2).comp (by fun_prop)
    have hmod_sub : ComputableInPolyTime
        (fun s : (Unit × (ℕ × List Bool)) × ℕ => s.1.2.1 - 2 * (s.1.2.1 / 2))
        (encPair (encPair encUnit (encPair encUnary encBits)) encUnary) encUnary := by
      have h2div : ComputableInPolyTime
          (fun s : (Unit × (ℕ × List Bool)) × ℕ => 2 * (s.1.2.1 / 2))
          (encPair (encPair encUnit (encPair encUnary encBits)) encUnary) encUnary :=
        ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 2).prod hdiv)
      exact ComputableInPolyTime.unary_sub.comp ((by fun_prop : ComputableInPolyTime
        (fun s : (Unit × (ℕ × List Bool)) × ℕ => s.1.2.1) _ encUnary).prod h2div)
    have hmod : ComputableInPolyTime
        (fun s : (Unit × (ℕ × List Bool)) × ℕ => s.1.2.1 % 2)
        (encPair (encPair encUnit (encPair encUnary encBits)) encUnary) encUnary :=
      hmod_sub.of_enc_eq fun s => by congr 1; omega
    have hbit : ComputableInPolyTime
        (fun s : (Unit × (ℕ × List Bool)) × ℕ => [decide (s.1.2.1 % 2 = 1)])
        (encPair (encPair encUnit (encPair encUnary encBits)) encUnary) encBits :=
      (ComputableInPolyTime.of_finite fun b : Bool => [b]).comp
        (ComputableInPolyTime.decide_eq' hmod (ComputableInPolyTime.const 1))
    exact hdiv.prod (ComputableInPolyTime.bitsAppend (by fun_prop) hbit)
  have hbd : PolyBounded (fun p : ℕ × ℕ => (encPair encUnary encUnary p).length)
      (fun p : ℕ × ℕ => 2 * p.2 + p.1 + 2) := by
    refine ⟨fun n => 2 * n + 2, ?_, fun p => ?_⟩
    · rw [Cslib.polynomiallyBounded_iff_le]
      exact ⟨2, 1, fun n => by simp only [pow_one]; omega⟩
    · dsimp only
      rw [length_encPair]
      have h1 : (encUnary p.1).length = p.1 := List.length_replicate
      have h2 : (encUnary p.2).length = p.2 := List.length_replicate
      omega
  have hfold := ComputableInPolyTime.foldlWith
    (encA := encUnary) (encB := encPair encUnary encBits) (encL := encList encUnary)
    (encP := encUnit) (step := step)
    (ComputableInPolyTime.const ())
    (ComputableInPolyTime.range.comp (ComputableInPolyTime.fst _ _))
    ((ComputableInPolyTime.snd _ _).prod (ComputableInPolyTime.const []))
    hstep hbd fun p i hi => by
      rw [length_encPair]
      dsimp only [step, Function.comp_apply]
      have hfst : ((((List.range p.1).take i).foldl
          (fun (st : ℕ × List Bool) _ => (st.1 / 2, st.2 ++ [decide (st.1 % 2 = 1)]))
          (p.2, [])).1) ≤ p.2 := foldl_natToBits_fst_le _ p.2 []
      have hsnd : ((((List.range p.1).take i).foldl
          (fun (st : ℕ × List Bool) _ => (st.1 / 2, st.2 ++ [decide (st.1 % 2 = 1)]))
          (p.2, [])).2).length ≤ p.1 := by
        rw [foldl_natToBits_snd_len, List.length_nil, Nat.zero_add, List.length_take,
          List.length_range]
        exact Nat.min_le_right _ _
      have hlen_u : ∀ k : ℕ, (encUnary k).length = k := fun _ => List.length_replicate
      simp only [encBits_apply, hlen_u]
      omega
  exact ((ComputableInPolyTime.snd _ _).comp hfold).of_enc_eq fun p => by
    dsimp only [step, Function.comp_apply]
    rw [natToBits_eq]

private def log2Step (st : ℕ × ℕ) : ℕ × ℕ :=
  if st.1 = 0 then st else (st.1 / 2, st.2 + 1)

/-- Integer bit-length `⌊log₂ n⌋ + 1` (for `n ≥ 1`), written as a `foldl` over `List.range n`
for direct polynomial-time computability. -/
def natLog2PlusOne (n : ℕ) : ℕ :=
  ((List.range n).foldl (fun st _ => log2Step st) (n, 0)).2

private theorem foldl_log2Step_zero (l : List ℕ) (k : ℕ) :
    (l.foldl (fun st _ => log2Step st) (0, k)) = (0, k) := by
  induction l with
  | nil => rfl
  | cons _ rest ih =>
    rw [List.foldl_cons]
    have h0 : log2Step (0, k) = (0, k) := rfl
    rw [h0, ih]

private theorem foldl_log2Step_shift (l : List ℕ) (m k : ℕ) :
    (l.foldl (fun st _ => log2Step st) (m, k)).2 =
      k + (l.foldl (fun st _ => log2Step st) (m, 0)).2 := by
  induction l generalizing m k with
  | nil => simp
  | cons _ rest ih =>
    rw [List.foldl_cons, List.foldl_cons]
    by_cases hm : m = 0
    · subst hm
      have h1 : log2Step (0, k) = (0, k) := rfl
      have h2 : log2Step (0, 0) = (0, 0) := rfl
      rw [h1, h2, foldl_log2Step_zero, foldl_log2Step_zero]
      simp
    · have h1 : log2Step (m, k) = (m / 2, k + 1) := by simp [log2Step, hm]
      have h2 : log2Step (m, 0) = (m / 2, 1) := by simp [log2Step, hm]
      rw [h1, h2, ih (m / 2) (k + 1), ih (m / 2) 1]
      omega

private theorem foldl_log2Step_range_succ (t m k : ℕ) :
    ((List.range (t + 1)).foldl (fun st _ => log2Step st) (m, k)) =
      (List.range t).foldl (fun st _ => log2Step st) (log2Step (m, k)) := by
  have hr : List.range (t + 1) = 0 :: (List.range t).map Nat.succ := List.range_succ_eq_map
  rw [hr, List.foldl_cons]
  have hmap : ∀ (l : List ℕ) (st : ℕ × ℕ),
      (l.map Nat.succ).foldl (fun s _ => log2Step s) st =
        l.foldl (fun s _ => log2Step s) st := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons _ rest ih => intro st; simp [List.foldl_cons, ih]
  exact hmap (List.range t) _

private theorem foldl_log2Step_bounds :
    ∀ (m t : ℕ), 1 ≤ m → m ≤ t →
      let r := ((List.range t).foldl (fun st _ => log2Step st) (m, 0)).2
      m < 2 ^ r ∧ 2 ^ r ≤ 2 * m := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro t hm1 hmt
    rcases Nat.exists_eq_succ_of_ne_zero (show t ≠ 0 by omega) with ⟨t', rfl⟩
    dsimp only
    rw [foldl_log2Step_range_succ]
    have hm0 : m ≠ 0 := by omega
    have hst : log2Step (m, 0) = (m / 2, 1) := by simp [log2Step, hm0]
    rw [hst, foldl_log2Step_shift]
    by_cases h1 : m = 1
    · subst h1
      simp [foldl_log2Step_zero]
    · have hm2 : 1 ≤ m / 2 := by omega
      have hmlt : m / 2 < m := Nat.div_lt_self (by omega) (by omega)
      have hmt' : m / 2 ≤ t' := by omega
      obtain ⟨hlo, hhi⟩ := ih (m / 2) hmlt t' hm2 hmt'
      set r' := ((List.range t').foldl (fun st _ => log2Step st) (m / 2, 0)).2
      rw [show 1 + r' = r' + 1 by omega, pow_succ']
      omega

theorem lt_two_pow_natLog2PlusOne {n : ℕ} (hn : 1 ≤ n) : n < 2 ^ natLog2PlusOne n :=
  (foldl_log2Step_bounds n n hn le_rfl).1

theorem two_pow_natLog2PlusOne_le {n : ℕ} (hn : 1 ≤ n) : 2 ^ natLog2PlusOne n ≤ 2 * n :=
  (foldl_log2Step_bounds n n hn le_rfl).2

theorem natLog2PlusOne_le (n : ℕ) : natLog2PlusOne n ≤ n := by
  unfold natLog2PlusOne
  have hgen : ∀ (l : List ℕ) (m k : ℕ),
      (l.foldl (fun st _ => log2Step st) (m, k)).2 ≤ k + l.length := by
    intro l
    induction l with
    | nil => intro _ _; simp
    | cons _ rest ih =>
      intro m k
      rw [List.foldl_cons, List.length_cons]
      by_cases hm : m = 0
      · subst hm
        have h0 : log2Step (0, k) = (0, k) := rfl
        rw [h0]
        exact (ih 0 k).trans (by omega)
      · have h1 : log2Step (m, k) = (m / 2, k + 1) := by simp [log2Step, hm]
        rw [h1]
        exact (ih (m / 2) (k + 1)).trans (by omega)
  simpa using hgen (List.range n) n 0

theorem computableInPolyTime_natLog2PlusOne :
    ComputableInPolyTime natLog2PlusOne encUnary encUnary := by
  let step : Unit → ℕ × ℕ → ℕ → ℕ × ℕ := fun _ st _ => log2Step st
  have hstep : ComputableInPolyTime
      (fun s : (Unit × (ℕ × ℕ)) × ℕ => step s.1.1 s.1.2 s.2)
      (encPair (encPair encUnit (encPair encUnary encUnary)) encUnary)
      (encPair encUnary encUnary) := by
    dsimp only [step, log2Step]
    have hcond : ComputableInPolyTime
        (fun s : (Unit × (ℕ × ℕ)) × ℕ => decide (s.1.2.1 = 0))
        (encPair (encPair encUnit (encPair encUnary encUnary)) encUnary) encBool :=
      ComputableInPolyTime.decide_eq' (by fun_prop) (ComputableInPolyTime.const 0)
    have hdiv : ComputableInPolyTime
        (fun s : (Unit × (ℕ × ℕ)) × ℕ => s.1.2.1 / 2)
        (encPair (encPair encUnit (encPair encUnary encUnary)) encUnary) encUnary :=
      (ComputableInPolyTime.unary_div_const 2).comp (by fun_prop)
    have hsucc : ComputableInPolyTime
        (fun s : (Unit × (ℕ × ℕ)) × ℕ => s.1.2.2 + 1)
        (encPair (encPair encUnit (encPair encUnary encUnary)) encUnary) encUnary := by fun_prop
    exact ComputableInPolyTime.ite_decide hcond (by fun_prop) (hdiv.prod hsucc)
  have hbd : PolyBounded (fun n : ℕ => (encUnary n).length) (fun n : ℕ => 3 * n + 2) := by
    refine ⟨fun n => 3 * n + 2, ?_, fun n => ?_⟩
    · rw [Cslib.polynomiallyBounded_iff_le]
      exact ⟨3, 1, fun n => by simp only [pow_one]; omega⟩
    · dsimp only
      have h1 : (encUnary n).length = n := List.length_replicate
      omega
  have hfst_le : ∀ (l : List ℕ) (m k : ℕ),
      (l.foldl (fun st _ => log2Step st) (m, k)).1 ≤ m := by
    intro l
    induction l with
    | nil => intro _ _; exact le_rfl
    | cons _ rest ih =>
      intro m k
      rw [List.foldl_cons]
      by_cases hm : m = 0
      · subst hm; exact ih 0 k
      · have h1 : log2Step (m, k) = (m / 2, k + 1) := by simp [log2Step, hm]
        rw [h1]
        exact (ih (m / 2) (k + 1)).trans (Nat.div_le_self m 2)
  have hsnd_le : ∀ (l : List ℕ) (m k : ℕ),
      (l.foldl (fun st _ => log2Step st) (m, k)).2 ≤ k + l.length := by
    intro l
    induction l with
    | nil => intro _ _; simp
    | cons _ rest ih =>
      intro m k
      rw [List.foldl_cons, List.length_cons]
      by_cases hm : m = 0
      · subst hm; exact (ih 0 k).trans (by omega)
      · have h1 : log2Step (m, k) = (m / 2, k + 1) := by simp [log2Step, hm]
        rw [h1]
        exact (ih (m / 2) (k + 1)).trans (by omega)
  have hfold := ComputableInPolyTime.foldlWith
    (encA := encUnary) (encB := encPair encUnary encUnary) (encL := encList encUnary)
    (encP := encUnit) (step := step)
    (ComputableInPolyTime.const ())
    ComputableInPolyTime.range
    ((ComputableInPolyTime.id' (encIn := encUnary)).prod (ComputableInPolyTime.const 0))
    hstep hbd fun n i hi => by
      rw [length_encPair]
      dsimp only [step]
      have hlen_u : ∀ k : ℕ, (encUnary k).length = k := fun _ => List.length_replicate
      rw [hlen_u, hlen_u]
      have ha : (((List.range n).take i).foldl (fun st _ => log2Step st) (n, 0)).1 ≤ n :=
        hfst_le _ n 0
      have hb : (((List.range n).take i).foldl (fun st _ => log2Step st) (n, 0)).2 ≤ n := by
        have := hsnd_le ((List.range n).take i) n 0
        rw [List.length_take, List.length_range] at this
        omega
      omega
  exact (ComputableInPolyTime.snd _ _).comp hfold

theorem computableInPolyTime_twoPow_of_polyBounded {α : Type} {enc : α ↪ List Bool}
    {f : α → ℕ} (hf : ComputableInPolyTime f enc encUnary)
    (hpb : PolyBounded (fun a => (enc a).length) (fun a => 2 ^ f a)) :
    ComputableInPolyTime (fun a => 2 ^ f a) enc encUnary := by
  have hfold_eq : ∀ (l : List ℕ) (acc : ℕ),
      l.foldl (fun x _ => 2 * x) acc = 2 ^ l.length * acc := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons _ rest ih =>
      intro acc
      simp only [List.foldl_cons, ih, List.length_cons, pow_succ]
      ring
  let step : Unit → ℕ → ℕ → ℕ := fun _ x _ => 2 * x
  have hstep : ComputableInPolyTime
      (fun s : (Unit × ℕ) × ℕ => step s.1.1 s.1.2 s.2)
      (encPair (encPair encUnit encUnary) encUnary) encUnary := by
    dsimp only [step]; fun_prop
  have hfold := ComputableInPolyTime.foldlWith
    (encA := encUnary) (encB := encUnary) (encL := encList encUnary) (encP := encUnit)
    (step := step)
    (ComputableInPolyTime.const ())
    (ComputableInPolyTime.range.comp hf)
    (ComputableInPolyTime.const 1)
    hstep hpb fun a i hi => by
      have hlen_u : ∀ k : ℕ, (encUnary k).length = k := fun _ => List.length_replicate
      rw [hlen_u]
      dsimp only [step, Function.comp_apply]
      rw [hfold_eq, mul_one, List.length_take, List.length_range]
      exact Nat.pow_le_pow_right (by norm_num) (Nat.min_le_right _ _)
  refine hfold.of_enc_eq fun a => ?_
  dsimp only [step, Function.comp_apply]
  rw [hfold_eq, List.length_range, mul_one]

/-! ### Oracle action on `List.range m` and single-final-measurement semantics -/

theorem applyOracle_range_eq (O : QuantumOracle) (W : ℕ) (v : Qubits W) :
    applyOracle O W (List.range W) v = unitaryEquiv (O W) v := by
  have hnd : (List.range W).Nodup := List.nodup_range
  have hlt : ∀ i ∈ List.range W, i < W := fun i hi => List.mem_range.mp hi
  rw [applyOracle_eq_of_nodup_lt O hnd hlt]
  set A : Fin (List.range W).length ↪ Fin W := wiresEmb (List.range W) hnd hlt
  have hlen : (List.range W).length = W := List.length_range
  have hA : ∀ i : Fin (List.range W).length, A i = Fin.cast hlen i := fun i => by
    ext
    simp [A]
  ext y
  simp only [PlacedGate.eval, PlacedGate.matrix, unitaryEquiv_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 1
  rw [place_apply]
  have hall : ∀ j : Fin W, (¬∃ i : Fin (List.range W).length, A i = j) → y j = x j := fun j hj => by
    exfalso
    apply hj
    refine ⟨Fin.cast hlen.symm j, ?_⟩
    rw [hA]
    exact Fin.ext rfl
  rw [ite_eq_left hall]
  have hsubst : ∀ {m : ℕ} (hm : m = W) (B : Fin m ↪ Fin W) (_ : ∀ i, B i = Fin.cast hm i),
      (O m : Matrix _ _ ℂ) (y ∘ B) (x ∘ B) = (O W : Matrix _ _ ℂ) y x := by
    intro m hm B hB
    subst hm
    have hBid : B = Function.Embedding.refl _ := by ext i; exact congrArg Fin.val (hB i)
    rw [hBid]; rfl
  exact hsubst hlen A hA

theorem applyOracle_range_embedState (O : QuantumOracle) {m W : ℕ} (hm : m ≤ W)
    (z : Fin W → Bool) (v : Qubits m) :
    applyOracle O W (List.range m) (embedState (blockEmb 0 (by simpa using hm)) z v) =
      embedState (blockEmb 0 (by simpa using hm)) z (unitaryEquiv (O m) v) := by
  have hnd : (List.range m).Nodup := List.nodup_range
  have hlt : ∀ i ∈ List.range m, i < m := fun i hi => List.mem_range.mp hi
  rw [applyOracle_embedState O hm hnd hlt z v, applyOracle_range_eq]

/-- Purely unitary evolution along the all-`false` measurement transcript. -/
noncomputable def pureStepState (A : QPTAlgorithm) (O : QuantumOracle) (x : List Bool)
    (ψ : Qubits (A.qWidth x.length)) : ℕ → Qubits (A.width x.length)
  | 0 => A.initState x.length ψ
  | t + 1 =>
    QPTAlgorithm.stepBranch O (A.width x.length)
      (A.stepOp (x, List.replicate t false)) false (pureStepState A O x ψ t)

theorem pureStepState_zero (A : QPTAlgorithm) (O : QuantumOracle) (x : List Bool)
    (ψ : Qubits (A.qWidth x.length)) :
    pureStepState A O x ψ 0 = A.initState x.length ψ := by
  rfl

theorem pureStepState_succ (A : QPTAlgorithm) (O : QuantumOracle) (x : List Bool)
    (ψ : Qubits (A.qWidth x.length)) (t : ℕ) :
    pureStepState A O x ψ (t + 1) =
      QPTAlgorithm.stepBranch O (A.width x.length)
        (A.stepOp (x, List.replicate t false)) false (pureStepState A O x ψ t) := by
  rfl

theorem evalBranch_eq_pureStepState (A : QPTAlgorithm) (O : QuantumOracle) (x : List Bool)
    (ψ : Qubits (A.qWidth x.length)) {S : ℕ}
    (hno_meas : ∀ t < S, ∀ w, A.stepOp (x, List.replicate t false) ≠ .measure w) :
    ∀ t ≤ S, ∀ h : Fin t → Bool,
      A.evalBranch O x ψ t h =
        if h = fun _ => false then pureStepState A O x ψ t else 0 := by
  intro t ht
  induction t with
  | zero =>
    intro h
    have heq : h = fun _ => false := funext fun i => Fin.elim0 i
    simp [heq, QPTAlgorithm.evalBranch_zero, pureStepState]
  | succ t ih =>
    intro h
    rw [QPTAlgorithm.evalBranch_succ, ih (Nat.le_of_succ_le ht)]
    by_cases hpre : (fun i : Fin t => h i.castSucc) = fun _ => false
    · rw [ite_eq_left hpre]
      have hof : (List.ofFn fun i : Fin t => h i.castSucc) = List.replicate t false := by
        rw [hpre, List.ofFn_const]
      rw [hof]
      by_cases hlast : h (Fin.last t) = false
      · have hall : h = fun _ => false := by
          funext i
          refine Fin.lastCases hlast (fun j => congrFun hpre j) i
        rw [hlast, ite_eq_left hall, pureStepState]
      · have hne : h ≠ fun _ => false := fun heq => hlast (congrFun heq (Fin.last t))
        rw [ite_eq_right hne]
        have hlast_t : h (Fin.last t) = true := Bool.eq_true_of_not_eq_false hlast
        rw [hlast_t]
        cases hop : A.stepOp (x, List.replicate t false) with
        | gate _ => simp [QPTAlgorithm.stepBranch_gate]
        | oracle _ => simp [QPTAlgorithm.stepBranch_oracle]
        | noop => simp [QPTAlgorithm.stepBranch_noop]
        | measure w => exact (hno_meas t (by omega) w hop).elim
    · have hne : h ≠ fun _ => false := fun heq => hpre (funext fun i => congrFun heq i.castSucc)
      rw [ite_eq_right hpre, ite_eq_right hne, QPTAlgorithm.stepBranch_zero]

/-- Output distribution of a classical-input `QPTAlgorithm` whose first `S` steps are unitary and
whose final step `S` measures qubit `wire` (`A.steps x.length = S + 1`). -/
theorem classicalOutputPMF_single_final_measure (A : QPTAlgorithm) (O : QuantumOracle)
    (x : List Bool) {S wire : ℕ} (hS : A.steps x.length = S + 1)
    (hno_meas : ∀ t < S, ∀ w, A.stepOp (x, List.replicate t false) ≠ .measure w)
    (hmeas : A.stepOp (x, List.replicate S false) = .measure wire)
    (y : List Bool) :
    A.classicalOutputPMF O x y =
      ENNReal.ofReal
          (‖projectWire (A.width x.length) wire false
              (pureStepState A O x (ket fun _ => false) S)‖ ^ 2) *
          (if A.finish (x, List.replicate S false ++ [false]) = y then 1 else 0) +
        ENNReal.ofReal
          (‖projectWire (A.width x.length) wire true
              (pureStepState A O x (ket fun _ => false) S)‖ ^ 2) *
          (if A.finish (x, List.replicate S false ++ [true]) = y then 1 else 0) := by
  have h1 : A.classicalOutputPMF O x y =
      ∑' z, A.classicalOutputPMF O x z * (if z = y then 1 else 0) := by
    rw [tsum_eq_single y]; · simp
    · intro z hz; simp [hz]
  rw [h1, tsum_classicalOutputPMF_mul]
  let e : (Fin S → Bool) × Bool ≃ (Fin (A.steps x.length) → Bool) :=
    { toFun := fun p i =>
        if hi : i.val < S then p.1 ⟨i.val, hi⟩ else p.2
      invFun := fun h => (fun i => h ⟨i.val, by omega⟩, h ⟨S, by omega⟩)
      left_inv := fun p => by
        ext i
        · simp [i.isLt]
        · simp
      right_inv := fun h => by
        funext i
        by_cases hi : i.val < S
        · simp [hi]
        · have hiS : i = ⟨S, by omega⟩ := Fin.ext (by have := i.isLt; dsimp only; omega)
          rw [hiS]
          simp }
  rw [← e.sum_comp, Fintype.sum_prod_type]
  have hterm : ∀ (h' : Fin S → Bool) (b : Bool),
      A.evalBranch O x (ket fun _ => false) (A.steps x.length) (e (h', b)) =
        if h' = fun _ => false then
          projectWire (A.width x.length) wire b (pureStepState A O x (ket fun _ => false) S)
        else 0 := fun h' b => by
    have hcast_eq : A.evalBranch O x (ket fun _ => false) (A.steps x.length) (e (h', b)) =
        A.evalBranch O x (ket fun _ => false) (S + 1) (e (h', b) ∘ Fin.cast hS.symm) :=
      evalBranch_cast A O x (ket fun _ => false) hS.symm (e (h', b))
    rw [hcast_eq, QPTAlgorithm.evalBranch_succ]
    have hpre_eq : (fun i : Fin S => (e (h', b) ∘ Fin.cast hS.symm) i.castSucc) = h' := by
      funext i; simp [e, i.isLt]
    have hlast_eq : (e (h', b) ∘ Fin.cast hS.symm) (Fin.last S) = b := by
      simp [e]
    rw [hpre_eq, hlast_eq, evalBranch_eq_pureStepState A O x (ket fun _ => false) hno_meas S le_rfl]
    by_cases hh' : h' = fun _ => false
    · rw [ite_eq_left hh', ite_eq_left hh']
      have hof : List.ofFn h' = List.replicate S false := by rw [hh', List.ofFn_const]
      rw [hof, hmeas, QPTAlgorithm.stepBranch_measure]
    · rw [ite_eq_right hh', ite_eq_right hh', QPTAlgorithm.stepBranch_zero]
  rw [Finset.sum_eq_single (fun _ : Fin S => false)]
  · rw [Fintype.sum_bool, add_comm]
    have hof_e : ∀ b : Bool, List.ofFn (e (fun _ => false, b)) = List.replicate S false ++ [b] :=
      fun b => by
        apply List.ext_getElem
        · simp [hS]
        · intro i hi₁ hi₂
          rw [List.getElem_ofFn]
          by_cases hi : i < S
          · simp [e, hi, List.getElem_append_left]
          · have his : i = S := by simp [hS] at hi₁; omega
            subst his
            simp [e, List.getElem_append_right]
    simp only [hterm, ↓reduceIte, hof_e]
  · intro h' _ hh'
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [hterm h' b, ite_eq_right hh']
    simp
  · intro h; exact (h (Finset.mem_univ _)).elim

/-! ### Gadget 1: deterministic 1-query classical oracle reader -/

/-- Deterministic 1-query QPT algorithm reading `C q` via the `(z 0 = true, z 1 = false)` branch
of `kretschmerOracle C Ψ`. -/
def classicalOracleReader : QPTAlgorithm where
  width n := n + 3
  qWidth _ := 0
  steps n := n + 3
  stepOp p :=
    let q := p.1
    let s := p.2.length
    if s = 0 then QOp.gate (false, false, 0, [])
    else if s ≤ q.length then
      if q.getD (s - 1) false then QOp.gate (false, false, s + 1, []) else QOp.noop
    else if s = q.length + 1 then QOp.oracle (List.range (q.length + 3))
    else QOp.measure (q.length + 2)
  finish p := [p.2.getLastD false]
  computableInPolyTime_width := by fun_prop
  computableInPolyTime_qWidth := ComputableInPolyTime.const 0
  computableInPolyTime_steps := by fun_prop
  computableInPolyTime_stepOp := by
    have hs : ComputableInPolyTime (fun p : List Bool × List Bool => p.2.length)
        (encPair encBits encBits) encUnary := by fun_prop
    have hqlen : ComputableInPolyTime (fun p : List Bool × List Bool => p.1.length)
        (encPair encBits encBits) encUnary := by fun_prop
    have hc0 : ComputableInPolyTime (fun p : List Bool × List Bool => decide (p.2.length = 0))
        (encPair encBits encBits) encBool :=
      ComputableInPolyTime.decide_eq' hs (ComputableInPolyTime.const 0)
    have hc1 : ComputableInPolyTime
        (fun p : List Bool × List Bool => decide (p.2.length ≤ p.1.length))
        (encPair encBits encBits) encBool :=
      ComputableInPolyTime.unary_le.comp (hs.prod hqlen)
    have hc2 : ComputableInPolyTime
        (fun p : List Bool × List Bool => decide (p.2.length = p.1.length + 1))
        (encPair encBits encBits) encBool :=
      ComputableInPolyTime.decide_eq' hs (by fun_prop)
    have hget : ComputableInPolyTime
        (fun p : List Bool × List Bool => p.1.getD (p.2.length - 1) false)
        (encPair encBits encBits) encBool := by
      have hdrop : ComputableInPolyTime
          (fun p : List Bool × List Bool => (p.1.drop (p.2.length - 1)).headD false)
          (encPair encBits encBits) encBool :=
        (ComputableInPolyTime.headD (encL := encBits) false).comp (by fun_prop)
      refine hdrop.of_enc_eq fun p => ?_
      congr 1
      by_cases hlt : p.2.length - 1 < p.1.length
      · simp [List.getD_eq_getElem?_getD, hlt, List.head?_drop]
      · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.mp hlt),
          List.drop_eq_nil_of_le (not_lt.mp hlt)]
    have hget_dec : ComputableInPolyTime
        (fun p : List Bool × List Bool => decide (p.1.getD (p.2.length - 1) false = true))
        (encPair encBits encBits) encBool :=
      hget.of_enc_eq fun p => by cases p.1.getD (p.2.length - 1) false <;> rfl
    have hnot_s : ComputableInPolyTime
        (fun p : List Bool × List Bool => QOp.gate (false, false, p.2.length + 1, []))
        (encPair encBits encBits) encQOp :=
      computableInPolyTime_qOp_gate (by
        have : ComputableInPolyTime
            (fun p : List Bool × List Bool => (false, false, p.2.length + 1, ([] : List ℕ)))
            (encPair encBits encBits)
            (encPair encBool (encPair encBool (encPair encUnary (encList encUnary)))) := by
          fun_prop
        exact this.of_enc_eq fun _ => rfl)
    have horacle : ComputableInPolyTime
        (fun p : List Bool × List Bool => QOp.oracle (List.range (p.1.length + 3)))
        (encPair encBits encBits) encQOp :=
      computableInPolyTime_qOp_oracle (ComputableInPolyTime.range.comp (by fun_prop))
    have hmeas : ComputableInPolyTime
        (fun p : List Bool × List Bool => QOp.measure (p.1.length + 2))
        (encPair encBits encBits) encQOp :=
      computableInPolyTime_qOp_measure (by fun_prop)
    have hinner := ComputableInPolyTime.ite_decide hget_dec hnot_s computableInPolyTime_qOp_noop
    have htail := ComputableInPolyTime.ite_decide hc2 horacle hmeas
    have hmid := ComputableInPolyTime.ite_decide hc1 hinner htail
    exact ComputableInPolyTime.ite_decide hc0
      (ComputableInPolyTime.const (QOp.gate (false, false, 0, []))) hmid
  computableInPolyTime_finish := by
    have hlast : ComputableInPolyTime (fun p : List Bool × List Bool => p.2.getLastD false)
        (encPair encBits encBits) encBool := by
      have hrev : ComputableInPolyTime (fun p : List Bool × List Bool => p.2.reverse.headD false)
          (encPair encBits encBits) encBool :=
        (ComputableInPolyTime.headD (encL := encBits) false).comp (by fun_prop)
      exact hrev.of_enc_eq fun p => congrArg encBool (list_getLastD_eq_reverse_headD p.2 false)
    exact (ComputableInPolyTime.of_finite fun b : Bool => [b]).comp hlast
  qWidth_le_width _ := Nat.zero_le _

@[simp]
theorem classicalOracleReader_qWidth (n : ℕ) : classicalOracleReader.qWidth n = 0 := by rfl

theorem classicalOutputPMF_classicalOracleReader (C : List Bool → Bool) (Ψ : StateSpace)
    (q : List Bool) :
    classicalOracleReader.classicalOutputPMF (kretschmerOracle C Ψ) q = PMF.pure [C q] := by
  let L := q.length
  let O := kretschmerOracle C Ψ
  have hS : classicalOracleReader.steps L = (L + 2) + 1 := rfl
  have hno_meas : ∀ t < L + 2, ∀ w,
      classicalOracleReader.stepOp (q, List.replicate t false) ≠ .measure w := by
    intro t ht w
    simp only [classicalOracleReader, List.length_replicate]
    split_ifs <;> simp_all
    omega
  have hmeas :
      classicalOracleReader.stepOp (q, List.replicate (L + 2) false) = .measure (L + 2) := by
    simp only [classicalOracleReader, List.length_replicate]
    split_ifs <;> simp_all <;> omega
  let prefState : ℕ → (Fin (L + 3) → Bool) := fun t i =>
    if i.val = 0 then true
    else if 2 ≤ i.val ∧ i.val < t + 1 then q.getD (i.val - 2) false
    else false
  have hpure_pref : ∀ t ≤ L,
      pureStepState classicalOracleReader O q (ket fun _ => false) (t + 1) =
        ket (prefState (t + 1)) := by
    intro t ht
    induction t with
    | zero =>
      rw [pureStepState_succ, pureStepState_zero, initState_ket_false]
      have hop0 : classicalOracleReader.stepOp (q, List.replicate 0 false) =
          QOp.gate (false, false, 0, []) := rfl
      rw [hop0, QPTAlgorithm.stepBranch_gate]
      change applyPhaseGate (L + 3) (false, false, 0, []) (ket fun _ => false) = _
      rw [applyPhaseGate_not_ket (by omega : 0 < L + 3)]
      congr 1; funext i
      by_cases hi : i.val = 0
      · have hi0 : i = ⟨0, by omega⟩ := Fin.ext hi
        rw [hi0]; simp [prefState]
      · have hne : i ≠ ⟨0, by omega⟩ := fun h => hi (congrArg Fin.val h)
        have hnot : ¬ (2 ≤ i.val ∧ i.val < 0 + 1 + 1) := by omega
        simp only [Function.update_of_ne hne, prefState, hi, hnot, ↓reduceIte]
    | succ t ih =>
      rw [pureStepState_succ, ih (Nat.le_of_succ_le ht)]
      have hne0 : t + 1 ≠ 0 := by omega
      have hle : t + 1 ≤ q.length := ht
      have hop : classicalOracleReader.stepOp (q, List.replicate (t + 1) false) =
          if q.getD t false then QOp.gate (false, false, t + 2, []) else QOp.noop := by
        simp only [classicalOracleReader, List.length_replicate, hne0, ↓reduceIte, hle,
          Nat.add_sub_cancel]
      rw [hop]
      by_cases hq : q.getD t false = true
      · simp only [hq, ↓reduceIte]
        change QPTAlgorithm.stepBranch O (L + 3) (QOp.gate (false, false, t + 2, [])) false
            (ket (prefState (t + 1))) = _
        rw [QPTAlgorithm.stepBranch_gate, ite_eq_left rfl,
          applyPhaseGate_not_ket (by omega : t + 2 < L + 3)]
        congr 1; funext i
        by_cases hi : i = ⟨t + 2, by omega⟩
        · subst hi
          have h0 : t + 2 ≠ 0 := by omega
          have h1 : ¬ (t + 2 < t + 1 + 1) := by omega
          have h2 : 2 ≤ t + 2 := by omega
          have h3 : t + 2 < t + 1 + 1 + 1 := by omega
          simp only [Function.update_self, prefState, h0, h1, h2, h3, and_false, and_true,
            Nat.add_sub_cancel, ↓reduceIte, Bool.not_false, hq]
        · have hne : i.val ≠ t + 2 := fun h => hi (Fin.ext h)
          rw [Function.update_of_ne hi]
          by_cases h0 : i.val = 0
          · simp only [prefState, h0, ↓reduceIte]
          · have hiff : (2 ≤ i.val ∧ i.val < t + 1 + 1) ↔ (2 ≤ i.val ∧ i.val < t + 1 + 1 + 1) := by
              omega
            simp only [prefState, h0, hiff, ↓reduceIte]
      · simp only [hq, Bool.false_eq_true, ↓reduceIte]
        change QPTAlgorithm.stepBranch O (L + 3) QOp.noop false (ket (prefState (t + 1))) = _
        rw [QPTAlgorithm.stepBranch_noop, ite_eq_left rfl]
        congr 1; funext i
        by_cases h0 : i.val = 0
        · simp only [prefState, h0, ↓reduceIte]
        · by_cases hi : i.val = t + 2
          · have h1 : ¬ (i.val < t + 1 + 1) := by omega
            have h2 : 2 ≤ i.val := by omega
            have h3 : i.val < t + 1 + 1 + 1 := by omega
            have hqf : q.getD (i.val - 2) false = false := by
              rw [hi, Nat.add_sub_cancel]
              exact Bool.eq_false_iff.mpr hq
            simp only [prefState, h0, h1, h2, h3, and_false, and_true, ↓reduceIte, hqf]
          · have hiff : (2 ≤ i.val ∧ i.val < t + 1 + 1) ↔ (2 ≤ i.val ∧ i.val < t + 1 + 1 + 1) := by
              omega
            simp only [prefState, h0, hiff, ↓reduceIte]
  have hpure_final :
      pureStepState classicalOracleReader O q (ket fun _ => false) (L + 2) =
        ket (classicalFlip C (by omega : 3 ≤ L + 3) (prefState (L + 1))) := by
    rw [pureStepState_succ, hpure_pref L le_rfl]
    have hstep : classicalOracleReader.stepOp (q, List.replicate (L + 1) false) =
        QOp.oracle (List.range (L + 3)) := by
      simp only [classicalOracleReader, List.length_replicate, L]
      split_ifs <;> simp_all
    rw [hstep]
    change QPTAlgorithm.stepBranch O (L + 3) (QOp.oracle (List.range (L + 3))) false
        (ket (prefState (L + 1))) = _
    rw [QPTAlgorithm.stepBranch_oracle, ite_eq_left rfl, applyOracle_range_eq]
    exact kretschmerOracle_ket_classical C Ψ (by omega : 3 ≤ L + 3)
      (by simp [prefState]) (by simp [prefState])
  have hqbits : classicalQueryBits (by omega : 3 ≤ L + 3) (prefState (L + 1)) = q := by
    apply List.ext_getElem
    · simp [classicalQueryBits_eq, L]
    · intro i hi₁ hi₂
      simp only [classicalQueryBits_eq, List.getElem_ofFn, prefState]
      have h0 : i + 2 ≠ 0 := by omega
      have h2 : 2 ≤ i + 2 := by omega
      have h3 : i + 2 < L + 1 + 1 := by omega
      simp only [h0, h2, h3, and_self, Nat.add_sub_cancel, ↓reduceIte, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hi₂, Option.getD_some]
  have hbit_final : classicalFlip C (by omega : 3 ≤ L + 3) (prefState (L + 1))
      ⟨L + 2, by omega⟩ = C q := by
    have hlast_eq : (⟨L + 3 - 1, by omega⟩ : Fin (L + 3)) = ⟨L + 2, by omega⟩ := by ext; simp
    rw [classicalFlip_eq, hqbits, hlast_eq, Function.update_self]
    have h0 : L + 2 ≠ 0 := by omega
    have h1 : ¬ (2 ≤ L + 2 ∧ L + 2 < L + 2) := by omega
    simp only [prefState, h0, h1, ↓reduceIte, Bool.false_xor]
  ext y
  rw [classicalOutputPMF_single_final_measure classicalOracleReader O q hS hno_meas hmeas y,
    hpure_final]
  change ENNReal.ofReal (‖projectWire (L + 3) (L + 2) false
        (ket (classicalFlip C (by omega : 3 ≤ L + 3) (prefState (L + 1))))‖ ^ 2) * _ +
      ENNReal.ofReal (‖projectWire (L + 3) (L + 2) true
        (ket (classicalFlip C (by omega : 3 ≤ L + 3) (prefState (L + 1))))‖ ^ 2) * _ = _
  rw [projectWire_ket (by omega : L + 2 < L + 3),
    projectWire_ket (by omega : L + 2 < L + 3), hbit_final, PMF.pure_apply]
  have hfin : ∀ b : Bool, classicalOracleReader.finish (q, List.replicate (L + 2) false ++ [b]) =
      [b] := fun b => by simp [classicalOracleReader]
  rw [hfin false, hfin true]
  cases hC : C q
  · simp [norm_ket, eq_comm]
  · simp [norm_ket, eq_comm]

/-! ### Simultaneous Hoeffding bound for non-adaptive `iteratedBitPMF` blocks -/

private theorem tsum_finset_sum_ennreal {ι α : Type*} (s : Finset ι)
    (f : ι → α → ENNReal) :
    ∑ i ∈ s, ∑' a, f i a = ∑' a, ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi, ih, ← tsum_add]

private theorem tsum_iteratedBitPMF_mul_const (μ : PMF Bool) :
    ∀ (r : ℕ) (g : List Bool → ENNReal),
      ∑' bs, iteratedBitPMF (fun _ => μ) r bs * g bs =
        ∑' bs, iidListPMF μ r bs * g bs := by
  intro r
  induction r with
  | zero =>
    intro g
    rw [tsum_iteratedBitPMF_mul, tsum_iidListPMF_mul]
  | succ r ih =>
    intro g
    rw [tsum_iteratedBitPMF_mul, tsum_iidListPMF_mul]
    exact ih (fun bs => ∑' b, μ b * g (bs ++ [b]))

private theorem tsum_iteratedBitPMF_nonadaptive_take (step₀ : ℕ → PMF Bool) :
    ∀ {m n : ℕ}, m ≤ n → ∀ g : List Bool → ENNReal,
      ∑' bs, iteratedBitPMF (fun l => step₀ l.length) n bs * g (bs.take m) =
        ∑' bs, iteratedBitPMF (fun l => step₀ l.length) m bs * g bs := by
  intro m n hmn
  induction n with
  | zero =>
    intro g
    have hm0 : m = 0 := Nat.le_zero.mp hmn
    subst hm0
    rw [tsum_iteratedBitPMF_mul, tsum_iteratedBitPMF_mul]
    simp
  | succ n ih =>
    intro g
    by_cases hEq : m = n + 1
    · subst hEq
      refine tsum_congr fun bs => ?_
      by_cases hsupp : iteratedBitPMF (fun l => step₀ l.length) (n + 1) bs = 0
      · simp [hsupp]
      · have hlen : bs.length = n + 1 :=
          length_of_mem_support_iteratedBitPMF _ ((PMF.mem_support_iff _ _).mpr hsupp)
        rw [List.take_of_length_le hlen.le]
    · have hle : m ≤ n := by omega
      rw [tsum_iteratedBitPMF_mul]
      dsimp only
      have hinner : (∑' bs, iteratedBitPMF (fun l => step₀ l.length) n bs *
            ∑' b, step₀ bs.length b * g ((bs ++ [b]).take m)) =
          ∑' bs, iteratedBitPMF (fun l => step₀ l.length) n bs * g (bs.take m) := by
        refine tsum_congr fun bs => ?_
        by_cases hsupp : iteratedBitPMF (fun l => step₀ l.length) n bs = 0
        · simp [hsupp]
        · have hlen : bs.length = n :=
            length_of_mem_support_iteratedBitPMF _ ((PMF.mem_support_iff _ _).mpr hsupp)
          have htake : ∀ b : Bool, (bs ++ [b]).take m = bs.take m := fun b =>
            List.take_append_of_le_length (by omega)
          simp_rw [htake]
          rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
      rw [hinner, ih hle]

private theorem tsum_iteratedBitPMF_nonadaptive_drop (step₀ : ℕ → PMF Bool) (a : ℕ) :
    ∀ (b : ℕ) (g : List Bool → ENNReal),
      ∑' bs, iteratedBitPMF (fun l => step₀ l.length) (a + b) bs * g (bs.drop a) =
        ∑' blk, iteratedBitPMF (fun l => step₀ (a + l.length)) b blk * g blk := by
  intro b
  induction b with
  | zero =>
    intro g
    rw [Nat.add_zero]
    have hrew : (∑' bs, iteratedBitPMF (fun l => step₀ l.length) a bs * g (bs.drop a)) =
        ∑' bs, iteratedBitPMF (fun l => step₀ l.length) a bs * g [] := by
      refine tsum_congr fun bs => ?_
      by_cases hsupp : iteratedBitPMF (fun l => step₀ l.length) a bs = 0
      · simp [hsupp]
      · have hlen : bs.length = a :=
          length_of_mem_support_iteratedBitPMF _ ((PMF.mem_support_iff _ _).mpr hsupp)
        rw [List.drop_eq_nil_of_le hlen.le]
    rw [hrew, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, tsum_iteratedBitPMF_mul]
  | succ b ih =>
    intro g
    rw [← Nat.add_assoc, tsum_iteratedBitPMF_mul, tsum_iteratedBitPMF_mul]
    dsimp only
    have hrew : (∑' bs, iteratedBitPMF (fun l => step₀ l.length) (a + b) bs *
          ∑' c, step₀ bs.length c * g ((bs ++ [c]).drop a)) =
        ∑' bs, iteratedBitPMF (fun l => step₀ l.length) (a + b) bs *
          ∑' c, step₀ (a + (bs.drop a).length) c * g (bs.drop a ++ [c]) := by
      refine tsum_congr fun bs => ?_
      by_cases hsupp : iteratedBitPMF (fun l => step₀ l.length) (a + b) bs = 0
      · simp [hsupp]
      · have hlen : bs.length = a + b :=
          length_of_mem_support_iteratedBitPMF _ ((PMF.mem_support_iff _ _).mpr hsupp)
        have hdrop_len : a + (bs.drop a).length = bs.length := by
          rw [List.length_drop]; omega
        have hdrop_app : ∀ c : Bool, (bs ++ [c]).drop a = bs.drop a ++ [c] := fun c =>
          List.drop_append_of_le_length (by omega)
        simp_rw [hdrop_len, hdrop_app]
    rw [hrew]
    exact ih (fun blk => ∑' c, step₀ (a + blk.length) c * g (blk ++ [c]))

private theorem tsum_iteratedBitPMF_congr_len {step₁ step₂ : ℕ → PMF Bool} :
    ∀ {r : ℕ}, (∀ k < r, step₁ k = step₂ k) → ∀ g : List Bool → ENNReal,
      ∑' bs, iteratedBitPMF (fun l => step₁ l.length) r bs * g bs =
        ∑' bs, iteratedBitPMF (fun l => step₂ l.length) r bs * g bs := by
  intro r
  induction r with
  | zero =>
    intro _ g
    rw [tsum_iteratedBitPMF_mul, tsum_iteratedBitPMF_mul]
  | succ r ih =>
    intro h g
    rw [tsum_iteratedBitPMF_mul, tsum_iteratedBitPMF_mul]
    dsimp only
    have hrew : (∑' bs, iteratedBitPMF (fun l => step₁ l.length) r bs *
          ∑' c, step₁ bs.length c * g (bs ++ [c])) =
        ∑' bs, iteratedBitPMF (fun l => step₁ l.length) r bs *
          ∑' c, step₂ bs.length c * g (bs ++ [c]) := by
      refine tsum_congr fun bs => ?_
      by_cases hsupp : iteratedBitPMF (fun l => step₁ l.length) r bs = 0
      · simp [hsupp]
      · have hlen : bs.length = r :=
          length_of_mem_support_iteratedBitPMF _ ((PMF.mem_support_iff _ _).mpr hsupp)
        rw [hlen, h r (Nat.lt_succ_self r)]
    rw [hrew]
    exact ih (fun k hk => h k (Nat.lt_succ_of_lt hk)) _

/-- Simultaneous Hoeffding tail bound across `K` non-adaptive `R`-sample blocks of
`iteratedBitPMF`. -/
theorem iteratedBitPMF_nonadaptive_block_bound (step₀ : ℕ → PMF Bool) (K R : ℕ)
    (p : Fin K → ℝ)
    (hp : ∀ (j : Fin K) (r : ℕ), r < R → (step₀ (j.val * R + r) true).toReal = p j)
    {ε : ℝ} (hε : 0 ≤ ε) :
    (∑' bs, iteratedBitPMF (fun l => step₀ l.length) (K * R) bs *
      (if ∃ j : Fin K,
          (R : ℝ) * (p j + ε) ≤ (((bs.drop (j.val * R)).take R).count true : ℝ) ∨
          (((bs.drop (j.val * R)).take R).count true : ℝ) ≤ (R : ℝ) * (p j - ε)
        then 1 else 0)).toReal ≤
      2 * (K : ℝ) * Real.exp (-2 * (R : ℝ) * ε ^ 2) := by
  let μ_all := iteratedBitPMF (fun l => step₀ l.length) (K * R)
  let badBlk : Fin K → List Bool → Prop := fun j bs =>
    (R : ℝ) * (p j + ε) ≤ (((bs.drop (j.val * R)).take R).count true : ℝ) ∨
      (((bs.drop (j.val * R)).take R).count true : ℝ) ≤ (R : ℝ) * (p j - ε)
  have hsingle : ∀ j : Fin K,
      (∑' bs, μ_all bs * (if badBlk j bs then 1 else 0)).toReal ≤
        2 * Real.exp (-2 * (R : ℝ) * ε ^ 2) := fun j => by
    have hle_end : j.val * R + R ≤ K * R := by
      have : (j.val + 1) * R ≤ K * R := Nat.mul_le_mul_right R j.isLt
      linarith
    have hstep_const : ∀ r < R, step₀ (j.val * R + r) = step₀ (j.val * R) := fun r hr => by
      ext b
      have ht : (step₀ (j.val * R + r) true).toReal = (step₀ (j.val * R) true).toReal := by
        rw [hp j r hr, show j.val * R = j.val * R + 0 by omega, hp j 0 (by omega)]
      have ht' : step₀ (j.val * R + r) true = step₀ (j.val * R) true :=
        (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp ht
      cases b
      · have hsum_bool : ∀ μ : PMF Bool, μ true + μ false = 1 := fun μ => by
          have h := μ.tsum_coe
          rw [tsum_fintype, Fintype.sum_bool] at h
          exact h
        have hsum1 := hsum_bool (step₀ (j.val * R + r))
        have hsum2 := hsum_bool (step₀ (j.val * R))
        rw [ht'] at hsum1
        exact (ENNReal.add_right_inj (PMF.apply_ne_top (step₀ (j.val * R)) true)).mp
          (hsum1.trans hsum2.symm)
      · exact ht'
    let indBad : List Bool → ENNReal := fun blk =>
      if (R : ℝ) * (p j + ε) ≤ (blk.count true : ℝ) ∨
          (blk.count true : ℝ) ≤ (R : ℝ) * (p j - ε) then 1 else 0
    have hrew : (∑' bs, μ_all bs * (if badBlk j bs then 1 else 0)) =
        ∑' blk, iidListPMF (step₀ (j.val * R)) R blk * indBad blk := by
      have hcomm : ∀ bs : List Bool,
          (bs.drop (j.val * R)).take R = (bs.take (j.val * R + R)).drop (j.val * R) := fun bs => by
        rw [List.drop_take, Nat.add_sub_cancel_left]
      have h1 : (∑' bs, μ_all bs * (if badBlk j bs then 1 else 0)) =
          ∑' bs, μ_all bs * indBad ((bs.take (j.val * R + R)).drop (j.val * R)) := by
        refine tsum_congr fun bs => ?_
        simp only [badBlk, indBad, hcomm]
      rw [h1, tsum_iteratedBitPMF_nonadaptive_take step₀ hle_end (fun l => indBad (l.drop _)),
        tsum_iteratedBitPMF_nonadaptive_drop step₀ (j.val * R) R indBad,
        tsum_iteratedBitPMF_congr_len hstep_const indBad,
        tsum_iteratedBitPMF_mul_const]
    rw [hrew]
    by_cases hR0 : R = 0
    · subst hR0
      have hle1 : (∑' blk, iidListPMF (step₀ (j.val * 0)) 0 blk * indBad blk) ≤ 1 := by
        calc _ ≤ ∑' blk, iidListPMF (step₀ (j.val * 0)) 0 blk * 1 :=
              tsum_le_tsum fun blk => mul_le_mul' le_rfl (by dsimp [indBad]; split_ifs <;> simp)
          _ = 1 := by simp [PMF.tsum_coe]
      have h1 : (∑' blk, iidListPMF (step₀ (j.val * 0)) 0 blk * indBad blk).toReal ≤ 1 :=
        ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle1)
      have h2 : (1 : ℝ) ≤ 2 * Real.exp (-2 * ((0 : ℕ) : ℝ) * ε ^ 2) := by norm_num
      linarith
    · have hp_eq : (step₀ (j.val * R) true).toReal = p j := by
        simpa using hp j 0 (by omega)
      have hp0 : 0 ≤ p j := hp_eq ▸ ENNReal.toReal_nonneg
      have hp1 : p j ≤ 1 := hp_eq ▸ ENNReal.toReal_le_of_le_ofReal zero_le_one
        (by simpa using PMF.coe_le_one _ _)
      have hcount_id : ∀ blk : List Bool, blk.count true = blk.countP id := fun blk => by
        rw [List.count_eq_countP]
        exact List.countP_congr fun b _ => by cases b <;> rfl
      have htoReal_pred : ∀ (P : ℕ → Prop) [DecidablePred P],
          (∑' blk, if P (blk.count true) then iidListPMF (step₀ (j.val * R)) R blk else 0).toReal =
            ∑ v : Fin R → Bool, if P (countTrue v) then bernWeight (p j) v else 0 := by
        intro P _
        have hmap : (iidListPMF (step₀ (j.val * R)) R).map
              (fun blk => decide (P (blk.countP id))) true =
            ∑' blk, if P (blk.count true) then iidListPMF (step₀ (j.val * R)) R blk else 0 := by
          rw [PMF.map_apply]
          refine tsum_congr fun blk => ?_
          rw [hcount_id]
          by_cases hP : P (blk.countP id) <;> simp [hP]
        rw [← hmap, iidListPMF_countP_toReal, PMF.map_id, hp_eq]
      have hsplit : (∑' blk, iidListPMF (step₀ (j.val * R)) R blk * indBad blk) ≤
          (∑' blk, if (R : ℝ) * (p j + ε) ≤ (blk.count true : ℝ) then
            iidListPMF (step₀ (j.val * R)) R blk else 0) +
          (∑' blk, if (blk.count true : ℝ) ≤ (R : ℝ) * (p j - ε) then
            iidListPMF (step₀ (j.val * R)) R blk else 0) := by
        rw [← tsum_add]
        refine tsum_le_tsum fun blk => ?_
        dsimp only [indBad]
        by_cases h1 : (R : ℝ) * (p j + ε) ≤ (blk.count true : ℝ) <;>
          by_cases h2 : (blk.count true : ℝ) ≤ (R : ℝ) * (p j - ε) <;>
          simp [h1, h2]
      have hne1 : (∑' blk, if (R : ℝ) * (p j + ε) ≤ (blk.count true : ℝ) then
          iidListPMF (step₀ (j.val * R)) R blk else 0) ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.one_ne_top <| by
          calc _ ≤ ∑' blk, iidListPMF (step₀ (j.val * R)) R blk :=
                tsum_le_tsum fun blk => by split_ifs <;> simp
            _ = 1 := PMF.tsum_coe _
      have hne2 : (∑' blk, if (blk.count true : ℝ) ≤ (R : ℝ) * (p j - ε) then
          iidListPMF (step₀ (j.val * R)) R blk else 0) ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.one_ne_top <| by
          calc _ ≤ ∑' blk, iidListPMF (step₀ (j.val * R)) R blk :=
                tsum_le_tsum fun blk => by split_ifs <;> simp
            _ = 1 := PMF.tsum_coe _
      calc (∑' blk, iidListPMF (step₀ (j.val * R)) R blk * indBad blk).toReal
          ≤ ((∑' blk, if (R : ℝ) * (p j + ε) ≤ (blk.count true : ℝ) then
                iidListPMF (step₀ (j.val * R)) R blk else 0) +
              (∑' blk, if (blk.count true : ℝ) ≤ (R : ℝ) * (p j - ε) then
                iidListPMF (step₀ (j.val * R)) R blk else 0)).toReal :=
            ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hne1, hne2⟩) hsplit
        _ = (∑' blk, if (R : ℝ) * (p j + ε) ≤ (blk.count true : ℝ) then
                iidListPMF (step₀ (j.val * R)) R blk else 0).toReal +
              (∑' blk, if (blk.count true : ℝ) ≤ (R : ℝ) * (p j - ε) then
                iidListPMF (step₀ (j.val * R)) R blk else 0).toReal :=
            ENNReal.toReal_add hne1 hne2
        _ = (∑ v : Fin R → Bool with (R : ℝ) * (p j + ε) ≤ (countTrue v : ℝ), bernWeight (p j) v) +
              (∑ v : Fin R → Bool with (countTrue v : ℝ) ≤ (R : ℝ) * (p j - ε),
                bernWeight (p j) v) := by
            rw [htoReal_pred (fun c => (R : ℝ) * (p j + ε) ≤ (c : ℝ)),
              htoReal_pred (fun c => (c : ℝ) ≤ (R : ℝ) * (p j - ε)),
              ← Finset.sum_filter, ← Finset.sum_filter]
        _ ≤ Real.exp (-2 * (R : ℝ) * ε ^ 2) + Real.exp (-2 * (R : ℝ) * ε ^ 2) :=
            add_le_add (bernoulli_upper_tail_le hp0 hp1 hε) (bernoulli_lower_tail_le hp0 hp1 hε)
        _ = 2 * Real.exp (-2 * (R : ℝ) * ε ^ 2) := by ring
  have hunion : (∑' bs, μ_all bs * (if ∃ j : Fin K, badBlk j bs then 1 else 0)) ≤
      ∑ j : Fin K, ∑' bs, μ_all bs * (if badBlk j bs then 1 else 0) := by
    rw [tsum_finset_sum_ennreal]
    refine tsum_le_tsum fun bs => ?_
    by_cases hex : ∃ j : Fin K, badBlk j bs
    · rcases hex with ⟨j₀, hj₀⟩
      rw [ite_eq_left ⟨j₀, hj₀⟩, mul_one]
      have hterm := Finset.single_le_sum (f := fun j : Fin K => μ_all bs *
        (if badBlk j bs then 1 else 0)) (fun _ _ => zero_le) (Finset.mem_univ j₀)
      simpa [hj₀] using hterm
    · rw [ite_eq_right hex, mul_zero]; exact zero_le
  have hne_j : ∀ j : Fin K, (∑' bs, μ_all bs * (if badBlk j bs then 1 else 0)) ≠ ⊤ := fun j =>
    ne_top_of_le_ne_top ENNReal.one_ne_top <| by
      calc _ ≤ ∑' bs, μ_all bs * 1 :=
            tsum_le_tsum fun bs => mul_le_mul' le_rfl (by split_ifs <;> simp)
        _ = 1 := by simp [PMF.tsum_coe]
  calc (∑' bs, μ_all bs * (if ∃ j : Fin K, badBlk j bs then 1 else 0)).toReal
      ≤ (∑ j : Fin K, ∑' bs, μ_all bs * (if badBlk j bs then 1 else 0)).toReal :=
        ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun j _ => hne_j j) hunion
    _ = ∑ j : Fin K, (∑' bs, μ_all bs * (if badBlk j bs then 1 else 0)).toReal :=
        ENNReal.toReal_sum fun j _ => hne_j j
    _ ≤ ∑ _j : Fin K, 2 * Real.exp (-2 * (R : ℝ) * ε ^ 2) :=
        Finset.sum_le_sum fun j _ => hsingle j
    _ = 2 * (K : ℝ) * Real.exp (-2 * (R : ℝ) * ε ^ 2) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

end Papers.arxiv_2402_13324
