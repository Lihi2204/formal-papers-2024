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
public import CslibFrontier.Computability.Complexity.Classes.BQP.Amplification

import Papers.arxiv_2411_00946.BQOperator
import Papers.arxiv_2411_00946.SparseProofCompile
import CslibFrontier.Computability.Circuit.Quantum.Input
import CslibFrontier.Computability.Circuit.Quantum.Parallel
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Foundations.Data.Nat.Div
import CslibFrontier.Probability.Product
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Iterated Quantum Circuits and Parallel Amplified BQP Dispatch

Provides two general circuit combinators used in `OracleSimulation.lean`:

1. `UniformDualOracleCircuit.iterate`: `T(n)`-fold sequential iteration of a length-preserving
   uniform dual-oracle quantum circuit family, proved exact via deferred measurement.
2. `exists_dispatchBQP`: a parallel amplified `UniformDualOracleCircuit` evaluating a
   `UniformCircuitFamily` simultaneously at all input lengths `0, …, m` with error `≤ (8 / 9)^R(m)`.

## Main definitions

* `Papers.arxiv_2411_00946.iteratePMF`: `k`-fold Kleisli iteration of a stochastic kernel.
* `Papers.arxiv_2411_00946.UniformDualOracleCircuit.iterate`: `T(n)`-step circuit iteration.

## Main results

* `Papers.arxiv_2411_00946.UniformDualOracleCircuit.outputDist_iterate`: exact Kleisli law
  for `UniformDualOracleCircuit.iterate`.
* `Papers.arxiv_2411_00946.exists_dispatchBQP`: parallel length-dispatched amplified BQP
  evaluator with exact marginal acceptance probabilities.
-/

public section

namespace Papers.arxiv_2411_00946

open Finset Cslib Cslib.Quantum Cslib.BitString Cslib.Complexity Cslib.Probability
open Turing.MultiTapeTM
open scoped BigOperators

/-! ### Section 1: Sequential Iteration (`UniformDualOracleCircuit.iterate`) -/

/-- `k`-fold Kleisli iteration of a `PMF` transition kernel `step` starting from `a`. -/
@[expose] noncomputable def iteratePMF {α : Type*} (step : α → PMF α) : ℕ → α → PMF α
  | 0, a => PMF.pure a
  | k + 1, a => (iteratePMF step k a).bind step

/-- Zero-step Kleisli iteration is `PMF.pure`. -/
@[simp] theorem iteratePMF_zero {α : Type*} (step : α → PMF α) (a : α) :
    iteratePMF step 0 a = PMF.pure a := rfl

/-- Successor step of `iteratePMF`. -/
theorem iteratePMF_succ {α : Type*} (step : α → PMF α) (k : ℕ) (a : α) :
    iteratePMF step (k + 1) a = (iteratePMF step k a).bind step := rfl

/-- Source offset for round `j` of `UniformDualOracleCircuit.iterate`. -/
private def iterRoundSrc (Step : UniformDualOracleCircuit) (n j : ℕ) : ℕ :=
  if j = 0 then 0 else n + (j - 1) * Step.width n + Step.outStart n

/-- Gates for round `j` of `UniformDualOracleCircuit.iterate`. -/
private def iterRoundGates (Step : UniformDualOracleCircuit) (n j : ℕ) :
    List DualOracleGateCode :=
  (copyBlockCodes (iterRoundSrc Step n j) (n + j * Step.width n) n).map DualOracleGateCode.elem ++
    (Step.gates n).map (DualOracleGateCode.shift (n + j * Step.width n))

/-- `T(n)`-fold sequential iteration of a length-preserving uniform dual-oracle quantum circuit
`Step` (`∀ n, Step.outLen n = n`). Each round runs `Step` in a fresh disjoint register block. -/
def UniformDualOracleCircuit.iterate (T : ℕ → ℕ)
    (hT : ComputableInPolyTime T encUnary encUnary)
    (Step : UniformDualOracleCircuit) (hStep_len : ∀ n, Step.outLen n = n) :
    UniformDualOracleCircuit where
  width n := n + T n * Step.width n + n + 1
  outStart n := n + T n * Step.width n
  outLen n := n
  gates n :=
    ((List.range (T n)).flatMap (iterRoundGates Step n)) ++
      (copyBlockCodes (iterRoundSrc Step n (T n)) (n + T n * Step.width n) n).map
        DualOracleGateCode.elem
  computableInPolyTime_width := by
    have := Step.computableInPolyTime_width
    fun_prop
  computableInPolyTime_outStart := by
    have := Step.computableInPolyTime_width
    fun_prop
  computableInPolyTime_outLen := by fun_prop
  computableInPolyTime_gates := by
    have hw := Step.computableInPolyTime_width
    have hos := Step.computableInPolyTime_outStart
    have hg := Step.computableInPolyTime_gates
    have hsrc : ComputableInPolyTime (fun p : ℕ × ℕ => iterRoundSrc Step p.1 p.2)
        (encPair encUnary encUnary) encUnary := by
      unfold iterRoundSrc
      have hcond : ComputableInPolyTime (fun p : ℕ × ℕ => p.2 == 0)
          (encPair encUnary encUnary) encBool :=
        ComputableInPolyTime.unary_beq (.snd _ _) (.const 0)
      have hhi : ComputableInPolyTime
          (fun p : ℕ × ℕ => p.1 + (p.2 - 1) * Step.width p.1 + Step.outStart p.1)
          (encPair encUnary encUnary) encUnary := by fun_prop
      exact (hcond.ite' (.const 0) hhi).of_enc_eq fun p => by simp [beq_iff_eq]
    have hround : ComputableInPolyTime (fun p : ℕ × ℕ => iterRoundGates Step p.1 p.2)
        (encPair encUnary encUnary) (encList DualOracleGateCode.enc) := by
      unfold iterRoundGates
      have hcopy : ComputableInPolyTime
          (fun p : ℕ × ℕ =>
            (copyBlockCodes (iterRoundSrc Step p.1 p.2) (p.1 + p.2 * Step.width p.1) p.1).map
              DualOracleGateCode.elem)
          (encPair encUnary encUnary) (encList DualOracleGateCode.enc) := by
        have hcb : ComputableInPolyTime
            (fun p : ℕ × ℕ =>
              copyBlockCodes (iterRoundSrc Step p.1 p.2) (p.1 + p.2 * Step.width p.1) p.1)
            (encPair encUnary encUnary) (encList encGateCode) := by fun_prop
        exact (ComputableInPolyTime.map
          (DualOracleGateCode.computableInPolyTime_elem .id')).comp hcb
      have hsh : ComputableInPolyTime
          (fun p : ℕ × ℕ =>
            (Step.gates p.1).map (DualOracleGateCode.shift (p.1 + p.2 * Step.width p.1)))
          (encPair encUnary encUnary) (encList DualOracleGateCode.enc) :=
        ComputableInPolyTime.mapWithInput (hg.comp (.fst _ _)) (by fun_prop)
      exact (ComputableInPolyTime.listAppend DualOracleGateCode.enc).comp (hcopy.prod hsh)
    have hbody : ComputableInPolyTime
        (fun n => (List.range (T n)).flatMap (iterRoundGates Step n))
        encUnary (encList DualOracleGateCode.enc) :=
      ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hT) hround
    have hfin : ComputableInPolyTime
        (fun n =>
          (copyBlockCodes (iterRoundSrc Step n (T n)) (n + T n * Step.width n) n).map
            DualOracleGateCode.elem)
        encUnary (encList DualOracleGateCode.enc) := by
      have hsrcT : ComputableInPolyTime (fun n => iterRoundSrc Step n (T n)) encUnary encUnary :=
        hsrc.comp (ComputableInPolyTime.id'.prod hT)
      have hcb : ComputableInPolyTime
          (fun n => copyBlockCodes (iterRoundSrc Step n (T n)) (n + T n * Step.width n) n)
          encUnary (encList encGateCode) := by fun_prop
      exact (ComputableInPolyTime.map
        (DualOracleGateCode.computableInPolyTime_elem .id')).comp hcb
    exact (ComputableInPolyTime.listAppend DualOracleGateCode.enc).comp (hbody.prod hfin)
  le_width n := by omega
  out_le_width n := by omega
  width_pos n := by omega
  wellFormed n c hc := by
    have hw := Step.le_width n
    have ho : Step.outStart n + n ≤ Step.width n := by
      have := Step.out_le_width n; rw [hStep_len n] at this; exact this
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨j, hj, hc⟩ := List.mem_flatMap.mp hc
      have hj' : j < T n := List.mem_range.mp hj
      have hjw : (j + 1) * Step.width n ≤ T n * Step.width n :=
        Nat.mul_le_mul_right _ hj'
      have hjw' : j * Step.width n + Step.width n ≤ T n * Step.width n := by
        simpa [Nat.add_mul, Nat.one_mul] using hjw
      rcases List.mem_append.mp hc with hc | hc
      · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hc
        have hsrc_le : iterRoundSrc Step n j + n ≤ n + j * Step.width n := by
          unfold iterRoundSrc
          split_ifs with h0
          · omega
          · have : (j - 1) * Step.width n + Step.width n = j * Step.width n := by
              cases j with
              | zero => exact absurd rfl h0
              | succ j' => simp [Nat.add_mul]
            omega
        exact (isClassical_copyBlockCodes (Or.inl hsrc_le) (by omega) (by omega) g hg).2
      · obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
        exact (Step.wellFormed n c' hc').shift (by omega)
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hc
      have hsrc_le : iterRoundSrc Step n (T n) + n ≤ n + T n * Step.width n := by
        unfold iterRoundSrc
        split_ifs with h0
        · omega
        · have : (T n - 1) * Step.width n + Step.width n = T n * Step.width n := by
            cases hTn : T n with
            | zero => exact absurd hTn h0
            | succ t' => simp [Nat.add_mul]
          omega
      exact (isClassical_copyBlockCodes (Or.inl hsrc_le) (by omega) (by omega) g hg).2

@[simp] theorem UniformDualOracleCircuit.outLen_iterate (T : ℕ → ℕ)
    (hT : ComputableInPolyTime T encUnary encUnary)
    (Step : UniformDualOracleCircuit) (hStep_len : ∀ n, Step.outLen n = n) (n : ℕ) :
    (UniformDualOracleCircuit.iterate T hT Step hStep_len).outLen n = n := by
  simp [UniformDualOracleCircuit.iterate]

theorem UniformDualOracleCircuit.isOracleFree_iterate (T : ℕ → ℕ)
    (hT : ComputableInPolyTime T encUnary encUnary)
    {Step : UniformDualOracleCircuit} (hStep_len : ∀ n, Step.outLen n = n)
    (hO : Step.IsOracleFree) :
    (UniformDualOracleCircuit.iterate T hT Step hStep_len).IsOracleFree := by
  intro n
  rw [UniformDualOracleCircuit.iterate, DualOracleGateCode.extQueryCount_eq_countP,
    List.countP_eq_zero]
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨j, _, hc⟩ := List.mem_flatMap.mp hc
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hc; simp
    · obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
      have h0 := List.countP_eq_zero.mp (hO n) c' hc'
      cases c' <;> simp at h0 ⊢
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hc; simp

theorem UniformDualOracleCircuit.isProofFree_iterate (T : ℕ → ℕ)
    (hT : ComputableInPolyTime T encUnary encUnary)
    {Step : UniformDualOracleCircuit} (hStep_len : ∀ n, Step.outLen n = n)
    (hP : Step.IsProofFree) :
    (UniformDualOracleCircuit.iterate T hT Step hStep_len).IsProofFree := by
  intro n
  rw [UniformDualOracleCircuit.iterate, DualOracleGateCode.proofQueryCount_eq_countP,
    List.countP_eq_zero]
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · obtain ⟨j, _, hc⟩ := List.mem_flatMap.mp hc
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hc; simp
    · obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
      have h0 := List.countP_eq_zero.mp (hP n) c' hc'
      cases c' <;> simp at h0 ⊢
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hc; simp

/-- Helper: filter congruence independent of `DecidablePred` instances. -/
private theorem filter_congr_dec {α : Type*} (s : Finset α) {p q : α → Prop}
    {d1 : DecidablePred p} {d2 : DecidablePred q} (h : ∀ a, p a ↔ q a) :
    @Finset.filter _ p d1 s = @Finset.filter _ q d2 s := by
  ext a
  simp only [@Finset.mem_filter _ p d1 s a, @Finset.mem_filter _ q d2 s a, h a]

/-- **Deferred-measurement law for `UniformDualOracleCircuit.iterate`**:
iterating `Step` for `T |x|` rounds produces the exact `T |x|`-fold Kleisli iterate of
`Step.outputDist O y` starting from `x`. -/
theorem UniformDualOracleCircuit.outputDist_iterate (T : ℕ → ℕ)
    (hT : ComputableInPolyTime T encUnary encUnary)
    (Step : UniformDualOracleCircuit) (hStep_len : ∀ n, Step.outLen n = n)
    (O : Set (List Bool)) (y x : List Bool) :
    (UniformDualOracleCircuit.iterate T hT Step hStep_len).outputDist O y x =
      iteratePMF (Step.outputDist O y) (T x.length) x := by
  classical
  let F := UniformDualOracleCircuit.iterate T hT Step hStep_len
  let n := x.length
  let w := Step.width n
  let W := n + T n * w + n + 1
  have hw : n ≤ w := Step.le_width n
  have ho : Step.outStart n + n ≤ w := by
    have := Step.out_le_width n; rw [hStep_len n] at this; exact this
  have hsrc_le (k : ℕ) : iterRoundSrc Step n k + n ≤ n + k * w := by
    unfold iterRoundSrc
    split_ifs with h0
    · omega
    · cases k with
      | zero => exact absurd rfl h0
      | succ k' =>
        simp only [Nat.add_sub_cancel]
        have hmul : (k' + 1) * w = k' * w + w := by ring
        have hw_eq : Step.width n = w := rfl
        rw [hw_eq]
        omega
  have hsupp_iter : ∀ j, ∀ u ∈ (iteratePMF (Step.outputDist O y) j x).support, u.length = n := by
    intro j
    induction j with
    | zero =>
      intro u hu
      rw [iteratePMF, PMF.mem_support_pure_iff] at hu
      rw [hu]
    | succ j' ih' =>
      intro u hu
      rw [iteratePMF, PMF.mem_support_bind_iff] at hu
      obtain ⟨u', hu', huu'⟩ := hu
      have := Step.length_of_mem_support_outputDist O y u' huu'
      rw [hStep_len, ih' u' hu'] at this
      exact this
  let readAt (off : ℕ) (hoff : off + n ≤ W) (Z : Fin W → Bool) : List Bool :=
    List.ofFn fun i : Fin n => Z ⟨off + i.1, by omega⟩
  let prefixGates (k : ℕ) : List DualOracleGateCode :=
    (List.range k).flatMap (iterRoundGates Step n)
  let ψ (k : ℕ) : Qubits W :=
    Circuit.eval (DualOracleGateCode.toCircuit W O y (prefixGates k)) (ket (inputState W x))
  have hsrc_leW (k : ℕ) (hk : k ≤ T n) : iterRoundSrc Step n k + n ≤ W := by
    have h1 := hsrc_le k
    have h2 : k * w ≤ T n * w := Nat.mul_le_mul_right w hk
    omega
  have hind : ∀ k (hk : k ≤ T n),
      (∀ Z : Fin W → Bool, (ψ k).ofLp Z ≠ 0 → ∀ p, n + k * w ≤ p → readBit Z p = false) ∧
      (∀ s : List Bool,
        ENNReal.ofReal (measureProb (ψ k)
          (univ.filter fun Z => readAt (iterRoundSrc Step n k) (hsrc_leW k hk) Z = s)) =
          iteratePMF (Step.outputDist O y) k x s) := by
    intro k
    induction k with
    | zero =>
      intro hk
      have hψ0 : ψ 0 = ket (inputState W x) := by
        simp [ψ, prefixGates]
      refine ⟨fun Z hZ p hp => ?_, fun s => ?_⟩
      · rw [hψ0, ket_apply] at hZ
        have hZeq : Z = inputState W x := by
          by_contra hne; exact hZ (ite_eq_right hne)
        rw [hZeq]
        exact readBit_inputState_of_le (show x.length ≤ p by dsimp only [n] at *; omega)
      · rw [hψ0, measureProb_ket, iteratePMF, PMF.pure_apply]
        have hread0 : readAt (iterRoundSrc Step n 0) (hsrc_leW 0 hk) (inputState W x) = x := by
          apply List.ext_getElem (by simp [readAt, n])
          intro i hi₁ hi₂
          simp only [readAt, iterRoundSrc, ite_true, Nat.zero_add, List.getElem_ofFn,
            ← readBit_fin (inputState W x), readBit_inputState (show x.length ≤ W by omega),
            List.getD_eq_getElem _ _ hi₂]
        simp only [mem_filter, mem_univ, true_and, hread0]
        by_cases hs : s = x
        · subst hs; simp
        · have hne : x ≠ s := Ne.symm hs
          simp [hs, hne]
    | succ k ih =>
      intro hk
      obtain ⟨hzero_k, hdist_k⟩ := ih (Nat.le_of_succ_le hk)
      have hkw_le : n + k * w + w ≤ W := by
        have h1 : (k + 1) * w ≤ T n * w := Nat.mul_le_mul_right w hk
        have h2 : k * w + w = (k + 1) * w := by ring
        omega
      let emb : Fin w ↪ Fin W := blockEmb (n + k * w) hkw_le
      have hsrc_k_leW : iterRoundSrc Step n k + n ≤ W := hsrc_leW k (Nat.le_of_succ_le hk)
      have hkw_n : n + k * w + n ≤ W := by omega
      let copyGs : List GateCode := copyBlockCodes (iterRoundSrc Step n k) (n + k * w) n
      have hcopy_cl : GateCode.IsClassical W copyGs :=
        isClassical_copyBlockCodes (Or.inl (hsrc_le k)) hsrc_k_leW hkw_n
      let C : Circuit w := DualOracleGateCode.toCircuit w O y (Step.gates n)
      let supp : Finset (Fin W → Bool) :=
        univ.filter fun Z : Fin W → Bool => ∀ p, n + k * w ≤ p → readBit Z p = false
      have hψk_decomp : ψ k = ∑ Z ∈ supp, (ψ k).ofLp Z • ket Z := by
        ext Z
        simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
          ket_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
        by_cases hmem : Z ∈ supp
        · rw [sum_eq_single Z (fun Z' _ hne => ite_eq_right (Ne.symm hne))
            (fun h => absurd hmem h), ite_eq_left rfl]
        · rw [sum_eq_zero fun Z' hZ' => ite_eq_right fun heq => by subst heq; exact hmem hZ']
          by_contra hne
          exact hmem (mem_filter.mpr ⟨mem_univ _, hzero_k Z hne⟩)
      have hcopy_action (Z : Fin W → Bool) (hZ : Z ∈ supp) :
          GateCode.classicalRun copyGs Z =
            glue emb (inputState w (readAt (iterRoundSrc Step n k)
              (hsrc_leW k (Nat.le_of_succ_le hk)) Z)) Z := by
        have hZhi : ∀ p, n + k * w ≤ p → readBit Z p = false := (mem_filter.mp hZ).2
        apply funext_readBit
        intro p
        rw [readBit_classicalRun_copyBlockCodes (Or.inl (hsrc_le k)) hsrc_k_leW hkw_n]
        by_cases hp : n + k * w ≤ p ∧ p < n + k * w + w
        · have hfin : (⟨p, by omega⟩ : Fin W) = emb ⟨p - (n + k * w), by omega⟩ := by
            ext; simp [emb, blockEmb_apply_val]; omega
          conv_rhs => rw [readBit_of_lt _ (show p < W by omega), hfin, glue_apply_emb]
          change _ = (readAt (iterRoundSrc Step n k) (hsrc_leW k (Nat.le_of_succ_le hk)) Z).getD
            (p - (n + k * w)) false
          by_cases hpn : p < n + k * w + n
          · rw [ite_eq_left ⟨hp.1, hpn⟩, hZhi p hp.1, Bool.false_xor]
            simp only [readAt, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
              dite_eq_left (show p - (n + k * w) < n by omega), Option.getD_some,
              ← readBit_fin Z]
          · rw [ite_eq_right (by omega), hZhi p hp.1]
            symm
            exact List.getD_eq_default _ _ (by simp [readAt]; omega)
        · rw [ite_eq_right (by omega), GateCode.readBit_glue_of_forall_ne emb _ _ fun i => by
            simp only [emb, blockEmb_apply_val]; omega]
      have hψ_next : ψ (k + 1) =
          ∑ Z ∈ supp, (ψ k).ofLp Z •
            embedState emb Z
              (Circuit.run C (inputState w (readAt (iterRoundSrc Step n k)
                (hsrc_leW k (Nat.le_of_succ_le hk)) Z))) := by
        have hpg : prefixGates (k + 1) = prefixGates k ++ iterRoundGates Step n k := by
          simp [prefixGates, List.range_succ, List.flatMap_append]
        dsimp only [ψ]
        rw [hpg, iterRoundGates, DualOracleGateCode.toCircuit_append,
          DualOracleGateCode.toCircuit_append, DualOracleGateCode.toCircuit_map_elem,
          Circuit.eval_append, Circuit.eval_append,
          DualOracleGateCode.eval_toCircuit_map_shift hkw_le O y (Step.wellFormed n)]
        change Circuit.eval (Circuit.mapWires emb C)
          (Circuit.eval (Circuit.ofCodes W copyGs) (ψ k)) = _
        rw [hψk_decomp, map_sum, map_sum]
        refine sum_congr rfl fun Z hZ => ?_
        rw [map_smul, map_smul, Circuit.eval_ofCodes_ket hcopy_cl, hcopy_action Z hZ,
          ← embedState_ket, Circuit.eval_mapWires_embedState]
        rfl
      have hglue_inj : ∀ Z₁ ∈ supp, ∀ Z₂ ∈ supp, ∀ z₁ z₂ : Fin w → Bool,
          glue emb z₁ Z₁ = glue emb z₂ Z₂ → Z₁ = Z₂ ∧ z₁ = z₂ := by
        intro Z₁ hZ₁ Z₂ hZ₂ z₁ z₂ heq
        have hz : z₁ = z₂ := by simpa using congrArg (· ∘ emb) heq
        have hZ : Z₁ = Z₂ := by
          funext j
          by_cases hj : ∃ i : Fin w, emb i = j
          · obtain ⟨i, rfl⟩ := hj
            have h1 := (mem_filter.mp hZ₁).2 (emb i).1 (by simp [emb, blockEmb_apply_val])
            have h2 := (mem_filter.mp hZ₂).2 (emb i).1 (by simp [emb, blockEmb_apply_val])
            rw [readBit_fin] at h1 h2
            exact h1.trans h2.symm
          · have h1 := congrFun heq j
            rw [glue_of_not emb z₁ Z₁ (by simpa using hj),
              glue_of_not emb z₂ Z₂ (by simpa using hj)] at h1
            exact h1
        exact ⟨hZ, hz⟩
      let a (Z : Fin W → Bool) (z : Fin w → Bool) : ℂ :=
        (Circuit.run C (inputState w (readAt (iterRoundSrc Step n k)
          (hsrc_leW k (Nat.le_of_succ_le hk)) Z))).ofLp z
      have hamp_next (Y : Fin W → Bool) :
          (ψ (k + 1)).ofLp Y =
            ∑ Z ∈ supp, ∑ z : Fin w → Bool,
              if glue emb z Z = Y then (ψ k).ofLp Z * a Z z else 0 := by
        rw [hψ_next]
        simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
          smul_eq_mul]
        refine sum_congr rfl fun Z _ => ?_
        rw [embedState_eq_sum]
        simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
          ket_apply, smul_eq_mul, mul_sum, mul_ite, mul_one, mul_zero, eq_comm]
        rfl
      have hnorm_next (Y : Fin W → Bool) :
          ‖(ψ (k + 1)).ofLp Y‖ ^ 2 =
            ∑ Z ∈ supp, ∑ z : Fin w → Bool,
              if glue emb z Z = Y then ‖(ψ k).ofLp Z‖ ^ 2 * ‖a Z z‖ ^ 2 else 0 := by
        rw [hamp_next Y]
        by_cases hex : ∃ Z ∈ supp, ∃ z : Fin w → Bool, glue emb z Z = Y
        · obtain ⟨Z₀, hZ₀, z₀, hY₀⟩ := hex
          rw [sum_eq_single Z₀, sum_eq_single z₀, sum_eq_single Z₀, sum_eq_single z₀,
            ite_eq_left hY₀, ite_eq_left hY₀, norm_mul, mul_pow]
          · intro z _ hz
            exact ite_eq_right fun h => hz (hglue_inj Z₀ hZ₀ Z₀ hZ₀ z z₀ (h.trans hY₀.symm)).2
          · exact fun h => absurd (mem_univ z₀) h
          · intro Z hZ hne
            exact sum_eq_zero fun z _ => ite_eq_right fun h =>
              hne (hglue_inj Z hZ Z₀ hZ₀ z z₀ (h.trans hY₀.symm)).1
          · exact fun h => absurd hZ₀ h
          · intro z _ hz
            exact ite_eq_right fun h => hz (hglue_inj Z₀ hZ₀ Z₀ hZ₀ z z₀ (h.trans hY₀.symm)).2
          · exact fun h => absurd (mem_univ z₀) h
          · intro Z hZ hne
            exact sum_eq_zero fun z _ => ite_eq_right fun h =>
              hne (hglue_inj Z hZ Z₀ hZ₀ z z₀ (h.trans hY₀.symm)).1
          · exact fun h => absurd hZ₀ h
        · push Not at hex
          have h0 : ∀ Z ∈ supp, ∀ z : Fin w → Bool, glue emb z Z ≠ Y := hex
          rw [sum_eq_zero fun Z hZ => sum_eq_zero fun z _ => ite_eq_right (h0 Z hZ z),
            sum_eq_zero fun Z hZ => sum_eq_zero fun z _ => ite_eq_right (h0 Z hZ z)]
          simp
      refine ⟨fun Y hY p hp => ?_, fun s => ?_⟩
      · have hex : ∃ Z ∈ supp, ∃ z : Fin w → Bool, glue emb z Z = Y := by
          by_contra hno
          push Not at hno
          apply hY
          rw [hamp_next Y]
          exact sum_eq_zero fun Z hZ => sum_eq_zero fun z _ => ite_eq_right (hno Z hZ z)
        obtain ⟨Z, hZ, z, rfl⟩ := hex
        have hp_ge : n + k * w + w ≤ p := by
          have : (k + 1) * w = k * w + w := by ring
          omega
        rw [GateCode.readBit_glue_of_forall_ne emb z Z fun i => by
          simp only [emb, blockEmb_apply_val]; omega]
        exact (mem_filter.mp hZ).2 p (by omega)
      · rw [iteratePMF, PMF.bind_apply, measureProb, sum_filter]
        simp_rw [hnorm_next]
        have hpush : (∑ Y : Fin W → Bool,
            if readAt (iterRoundSrc Step n (k + 1)) (hsrc_leW (k + 1) hk) Y = s then
              ∑ Z ∈ supp, ∑ z : Fin w → Bool,
                if glue emb z Z = Y then ‖(ψ k).ofLp Z‖ ^ 2 * ‖a Z z‖ ^ 2 else 0
            else 0) =
            ∑ Z ∈ supp, ∑ z : Fin w → Bool,
              if Step.readout n z = s then ‖(ψ k).ofLp Z‖ ^ 2 * ‖a Z z‖ ^ 2 else 0 := by
          have h1 : (∑ Y : Fin W → Bool,
              if readAt (iterRoundSrc Step n (k + 1)) (hsrc_leW (k + 1) hk) Y = s then
                ∑ Z ∈ supp, ∑ z : Fin w → Bool,
                  if glue emb z Z = Y then ‖(ψ k).ofLp Z‖ ^ 2 * ‖a Z z‖ ^ 2 else 0
              else 0) =
              ∑ Y : Fin W → Bool, ∑ Z ∈ supp, ∑ z : Fin w → Bool,
                if readAt (iterRoundSrc Step n (k + 1)) (hsrc_leW (k + 1) hk) Y = s then
                  if glue emb z Z = Y then ‖(ψ k).ofLp Z‖ ^ 2 * ‖a Z z‖ ^ 2 else 0
                else 0 :=
            sum_congr rfl fun Y _ => by split_ifs <;> simp
          rw [h1, sum_comm]
          refine sum_congr rfl fun Z _ => ?_
          rw [sum_comm]
          refine sum_congr rfl fun z _ => ?_
          rw [sum_eq_single (glue emb z Z)
            (fun Y _ hY => by split_ifs with h1 h2 <;> [exact absurd h2.symm hY; rfl; rfl])
            (fun h => absurd (mem_univ _) h)]
          simp only [ite_true]
          have hread_glue : readAt (iterRoundSrc Step n (k + 1)) (hsrc_leW (k + 1) hk)
              (glue emb z Z) = Step.readout n z := by
            apply List.ext_getElem (by simp [readAt, readout, hStep_len n])
            intro idx h1 h2
            have hidx : idx < n := by simpa [readAt] using h1
            simp only [readAt, iterRoundSrc, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel,
              readout, List.getElem_ofFn]
            have hpos : (⟨n + k * w + Step.outStart n + idx, by omega⟩ : Fin W) =
                emb ⟨Step.outStart n + idx, by omega⟩ := by
              ext; simp [emb, blockEmb_apply_val]; omega
            rw [hpos, glue_apply_emb]
          rw [hread_glue]
        rw [hpush]
        -- Group `Z ∈ supp` by `u = readAt (iterRoundSrc Step n k) Z`
        have hgroup : (∑ Z ∈ supp, ∑ z : Fin w → Bool,
            if Step.readout n z = s then ‖(ψ k).ofLp Z‖ ^ 2 * ‖a Z z‖ ^ 2 else 0) =
            ∑ v : Fin n → Bool,
              measureProb (ψ k) (univ.filter fun Z =>
                  readAt (iterRoundSrc Step n k) (hsrc_leW k (Nat.le_of_succ_le hk)) Z =
                    List.ofFn v) *
                measureProb (Step.runState O y (List.ofFn v))
                  (univ.filter fun z => Step.readout (List.ofFn v).length z = s) := by
          have hall : (∑ Z ∈ supp, ∑ z : Fin w → Bool,
              if Step.readout n z = s then ‖(ψ k).ofLp Z‖ ^ 2 * ‖a Z z‖ ^ 2 else 0) =
              ∑ Z : Fin W → Bool, ∑ z : Fin w → Bool,
                if Step.readout n z = s then ‖(ψ k).ofLp Z‖ ^ 2 * ‖a Z z‖ ^ 2 else 0 := by
            refine sum_subset (subset_univ _) fun Z _ hZ => sum_eq_zero fun z _ => ?_
            have h0 : (ψ k).ofLp Z = 0 := by
              by_contra hne; exact hZ (mem_filter.mpr ⟨mem_univ _, hzero_k Z hne⟩)
            simp [h0]
          rw [hall, ← sum_fiberwise univ (fun Z : Fin W → Bool =>
            (fun i : Fin n => Z ⟨iterRoundSrc Step n k + i.1, by omega⟩))]
          refine sum_congr rfl fun v _ => ?_
          have hv_len : (List.ofFn v).length = n := List.length_ofFn
          have hfact : (∑ Z ∈ univ.filter (fun Z : Fin W → Bool =>
                (fun i : Fin n => Z ⟨iterRoundSrc Step n k + i.1, by omega⟩) = v),
              ∑ z : Fin w → Bool,
                if Step.readout n z = s then ‖(ψ k).ofLp Z‖ ^ 2 * ‖a Z z‖ ^ 2 else 0) =
              (∑ Z ∈ univ.filter (fun Z : Fin W → Bool =>
                (fun i : Fin n => Z ⟨iterRoundSrc Step n k + i.1, by omega⟩) = v),
                ‖(ψ k).ofLp Z‖ ^ 2) *
              (∑ z : Fin w → Bool,
                if Step.readout n z = s then
                  ‖(Circuit.run C (inputState w (List.ofFn v))).ofLp z‖ ^ 2
                else 0) := by
            rw [sum_mul]
            refine sum_congr rfl fun Z hZ => ?_
            have hreadZ : readAt (iterRoundSrc Step n k) (hsrc_leW k (Nat.le_of_succ_le hk)) Z =
                List.ofFn v := by
              dsimp only [readAt]; rw [(mem_filter.mp hZ).2]
            rw [mul_sum]
            refine sum_congr rfl fun z _ => ?_
            by_cases hs' : Step.readout n z = s <;> simp [hs', a, hreadZ]
          rw [hfact]
          congr 1
          · rw [measureProb]
            refine sum_congr (filter_congr_dec _ fun Z =>
              ⟨fun h => by dsimp only [readAt]; rw [h], fun h => List.ofFn_injective h⟩)
              fun _ _ => rfl
          · have hcast : ∀ (m : ℕ) (hm : m = n),
                (∑ z : Fin (Step.width m) → Bool,
                  if Step.readout m z = s then
                    ‖(Circuit.run (DualOracleGateCode.toCircuit (Step.width m) O y (Step.gates m))
                      (inputState (Step.width m) (List.ofFn v))).ofLp z‖ ^ 2
                  else 0) =
                ∑ z : Fin w → Bool,
                  if Step.readout n z = s then
                    ‖(Circuit.run C (inputState w (List.ofFn v))).ofLp z‖ ^ 2
                  else 0 := by
              rintro _ rfl; rfl
            rw [measureProb, sum_filter, ← hcast (List.ofFn v).length hv_len]
            refine sum_congr rfl fun z _ => ?_
            by_cases h : Step.readout (List.ofFn v).length z = s
            · simp only [ite_eq_left h, runState]
            · simp only [ite_eq_right h]
        rw [hgroup, ENNReal.ofReal_sum_of_nonneg fun _ _ =>
          mul_nonneg (measureProb_nonneg _ _) (measureProb_nonneg _ _)]
        rw [tsum_eq_sum (s := univ.image (fun v : Fin n → Bool => List.ofFn v))]
        · rw [sum_image fun v₁ _ v₂ _ h => List.ofFn_injective h]
          refine sum_congr rfl fun v _ => ?_
          rw [ENNReal.ofReal_mul (measureProb_nonneg _ _), hdist_k (List.ofFn v),
            outputDist, measureOut_eq_ofReal_measureProb]
        · intro u hu
          by_cases hmem : u ∈ (iteratePMF (Step.outputDist O y) k x).support
          · exfalso
            have hlen : u.length = n := hsupp_iter k u hmem
            exact hu (mem_image.mpr ⟨fun i => u[i.1]'(by omega), mem_univ _,
              List.ext_getElem (by simp [hlen]) fun i _ _ => by simp⟩)
          · rw [(PMF.apply_eq_zero_iff _ _).mpr hmem, zero_mul]
  obtain ⟨hzero_T, hdist_T⟩ := hind (T n) le_rfl
  let outGs : List GateCode := copyBlockCodes (iterRoundSrc Step n (T n)) (n + T n * w) n
  have hsrcT_leW : iterRoundSrc Step n (T n) + n ≤ W := hsrc_leW (T n) le_rfl
  have hout_leW : n + T n * w + n ≤ W := by dsimp only [W]; omega
  have hout_cl : GateCode.IsClassical W outGs :=
    isClassical_copyBlockCodes (Or.inl (hsrc_le (T n))) hsrcT_leW hout_leW
  refine PMF.ext fun s => ?_
  change F.outputDist O y x s = _
  rw [outputDist, measureOut_eq_ofReal_measureProb, ← hdist_T s]
  congr 1
  have hrun_full : (F.runState O y x : Qubits W) =
      Circuit.eval (Circuit.ofCodes W outGs) (ψ (T n)) := by
    unfold runState
    dsimp only [F, UniformDualOracleCircuit.iterate, ψ, prefixGates, outGs]
    rw [DualOracleGateCode.toCircuit_append, DualOracleGateCode.toCircuit_map_elem,
      Circuit.run, Circuit.eval_append]
  let S_word : Finset (Fin W → Bool) := univ.filter fun Z => F.readout n Z = s
  have hmp : measureProb (F.runState O y x) {Z | F.readout x.length Z = s} =
      measureProb (Circuit.eval (Circuit.ofCodes W outGs) (ψ (T n))) S_word := by
    rw [hrun_full]
    dsimp only [measureProb]
    exact sum_congr (filter_congr_dec _ fun _ => Iff.rfl) fun _ _ => rfl
  rw [hmp, Circuit.measureProb_eval_ofCodes hout_cl, measureProb, sum_filter]
  refine sum_congr rfl fun Z _ => ?_
  by_cases hZ0 : (ψ (T n)).ofLp Z = 0
  · simp [hZ0]
  · have hread_eq : F.readout n (GateCode.classicalRun outGs Z) =
        readAt (iterRoundSrc Step n (T n)) (hsrc_leW (T n) le_rfl) Z := by
      apply List.ext_getElem (by simp [readout, readAt, F, UniformDualOracleCircuit.iterate])
      intro idx h1 h2
      have hidx : idx < n := by simpa [readAt] using h2
      simp only [readout, F, UniformDualOracleCircuit.iterate, readAt, List.getElem_ofFn,
        ← readBit_fin (GateCode.classicalRun outGs Z), ← readBit_fin Z]
      rw [readBit_classicalRun_copyBlockCodes (Or.inl (hsrc_le (T n))) hsrcT_leW hout_leW]
      have hbd : n + T n * w ≤ n + T n * w + idx ∧ n + T n * w + idx < n + T n * w + n := by omega
      change (if n + T n * w ≤ n + T n * w + idx ∧ n + T n * w + idx < n + T n * w + n then
        readBit Z (n + T n * w + idx) ^^
          readBit Z (iterRoundSrc Step n (T n) + (n + T n * w + idx - (n + T n * w)))
        else readBit Z (n + T n * w + idx)) = _
      rw [ite_eq_left hbd, hzero_T Z hZ0 _ (by omega), Bool.false_xor, Nat.add_sub_cancel_left]
    simp only [S_word, mem_filter, mem_univ, true_and]
    split_ifs with h1 h2 h3
    · rfl
    · exact absurd (hread_eq.symm.trans h1) h2
    · exact absurd (hread_eq.trans h3) h1
    · rfl

/-! ### Section 2: Parallel Length-Dispatched Amplified BQP Evaluator (`dispatchBQP`) -/

/-- Uniform block width covering `Amplify.width (F.width ℓ) (2 * R m) (R m)` for all `ℓ ≤ m`. -/
private def dispatchBlockWidth (Cw Dw : ℕ) (R : ℕ → ℕ) (m : ℕ) : ℕ :=
  Amplify.width (Cw * (m + 1) ^ Dw + 1) (2 * R m) (R m)

private theorem dispatchBlockWidth_ge {F : UniformCircuitFamily} {Cw Dw : ℕ}
    (hCw : ∀ ℓ, F.width ℓ ≤ Cw * (ℓ + 1) ^ Dw) (R : ℕ → ℕ) {m ℓ : ℕ} (hℓ : ℓ ≤ m) :
    Amplify.width (F.width ℓ) (2 * R m) (R m) ≤ dispatchBlockWidth Cw Dw R m := by
  unfold dispatchBlockWidth Amplify.width Amplify.base
  have hpow : (ℓ + 1) ^ Dw ≤ (m + 1) ^ Dw := Nat.pow_le_pow_left (by omega) Dw
  have h1 : F.width ℓ ≤ Cw * (m + 1) ^ Dw + 1 :=
    (hCw ℓ).trans ((Nat.mul_le_mul_left Cw hpow).trans (Nat.le_succ _))
  have h2 := Nat.mul_le_mul_left (2 * R m + 1) h1
  omega

private theorem gateCode_wellFormed_mono {w₁ w₂ : ℕ} {g : GateCode}
    (hg : g.WellFormed w₁) (hw : w₁ ≤ w₂) : g.WellFormed w₂ := by
  rcases g with ⟨_ | _, t, cs⟩
  · exact ⟨hg.1, hg.2.1, fun q hq => (hg.2.2 q hq).trans_le hw⟩
  · exact ⟨hg.1.trans_le hw, hg.2⟩

private theorem dispatchBlockWidth_pos (Cw Dw : ℕ) (R : ℕ → ℕ) (m : ℕ) :
    0 < dispatchBlockWidth Cw Dw R m := by
  unfold dispatchBlockWidth Amplify.width Amplify.base
  omega

/-- Parallel length-dispatched amplified BQP evaluator: on an input `w_pad` of length `m`,
evaluates `F.amplify (fun _ => R m) _` independently on `w_pad.take ℓ` for every `ℓ ∈ {0, …, m}`
and outputs the `m + 1` resulting bits. -/
private def dispatchBQPAux (F : UniformCircuitFamily) (Cw Dw : ℕ)
    (hCw : ∀ ℓ, F.width ℓ ≤ Cw * (ℓ + 1) ^ Dw)
    (R : ℕ → ℕ) (hR : ComputableInPolyTime R encUnary encUnary) : UniformDualOracleCircuit where
  width m := m + (m + 1) * dispatchBlockWidth Cw Dw R m + (m + 1) + 1
  outStart m := m + (m + 1) * dispatchBlockWidth Cw Dw R m
  outLen m := m + 1
  gates m :=
    let bw := dispatchBlockWidth Cw Dw R m
    let outB := m + (m + 1) * bw
    let copyGs : List GateCode :=
      (List.range (m + 1)).flatMap fun ℓ => copyBlockCodes 0 (m + ℓ * bw) ℓ
    let evalGs : List GateCode :=
      (List.range (m + 1)).flatMap fun ℓ =>
        (Amplify.codes ℓ (F.width ℓ) (2 * R m) (R m) (F.gates ℓ)).map
          (GateCode.shift (m + ℓ * bw))
    let outGs : List GateCode :=
      (List.range (m + 1)).map fun ℓ => (false, outB + ℓ, [m + ℓ * bw])
    (copyGs ++ evalGs ++ outGs).map DualOracleGateCode.elem
  computableInPolyTime_width := by
    have hbw : ComputableInPolyTime (dispatchBlockWidth Cw Dw R) encUnary encUnary := by
      unfold dispatchBlockWidth Amplify.width Amplify.base
      have hpow : ComputableInPolyTime (fun m => Cw * (m + 1) ^ Dw + 1) encUnary encUnary :=
        (ComputableInPolyTime.unary_eval (Polynomial.C Cw * (Polynomial.X + 1) ^ Dw + 1)).of_enc_eq
          fun m => by simp
      fun_prop
    fun_prop
  computableInPolyTime_outStart := by
    have hbw : ComputableInPolyTime (dispatchBlockWidth Cw Dw R) encUnary encUnary := by
      unfold dispatchBlockWidth Amplify.width Amplify.base
      have hpow : ComputableInPolyTime (fun m => Cw * (m + 1) ^ Dw + 1) encUnary encUnary :=
        (ComputableInPolyTime.unary_eval (Polynomial.C Cw * (Polynomial.X + 1) ^ Dw + 1)).of_enc_eq
          fun m => by simp
      fun_prop
    fun_prop
  computableInPolyTime_outLen := by fun_prop
  computableInPolyTime_gates := by
    have hbw : ComputableInPolyTime (dispatchBlockWidth Cw Dw R) encUnary encUnary := by
      unfold dispatchBlockWidth Amplify.width Amplify.base
      have hpow : ComputableInPolyTime (fun m => Cw * (m + 1) ^ Dw + 1) encUnary encUnary :=
        (ComputableInPolyTime.unary_eval (Polynomial.C Cw * (Polynomial.X + 1) ^ Dw + 1)).of_enc_eq
          fun m => by simp
      fun_prop
    have hrange : ComputableInPolyTime (fun m => List.range (m + 1)) encUnary (encList encUnary) :=
      by fun_prop
    have hcopy : ComputableInPolyTime
        (fun m => (List.range (m + 1)).flatMap fun ℓ =>
          copyBlockCodes 0 (m + ℓ * dispatchBlockWidth Cw Dw R m) ℓ)
        encUnary (encList encGateCode) :=
      ComputableInPolyTime.flatMapWithInput hrange (by fun_prop)
    have hcodes : ComputableInPolyTime
        (fun p : ℕ × ℕ =>
          Amplify.codes p.2 (F.width p.2) (2 * R p.1) (R p.1) (F.gates p.2))
        (encPair encUnary encUnary) (encList encGateCode) :=
      Amplify.computableInPolyTime_codes (.snd _ _)
        (F.computableInPolyTime_width.comp (.snd _ _))
        (by fun_prop) (hR.comp (.fst _ _))
        (F.computableInPolyTime_gates.comp (.snd _ _))
    have hsh : ComputableInPolyTime
        (fun p : ℕ × ℕ =>
          (Amplify.codes p.2 (F.width p.2) (2 * R p.1) (R p.1) (F.gates p.2)).map
            (GateCode.shift (p.1 + p.2 * dispatchBlockWidth Cw Dw R p.1)))
        (encPair encUnary encUnary) (encList encGateCode) := by
      have hshift (o : ℕ) : GateCode.shift o = fun g => (g.1, g.2.1 + o, g.2.2.map (· + o)) := rfl
      simp only [hshift]
      fun_prop
    have heval : ComputableInPolyTime
        (fun m => (List.range (m + 1)).flatMap fun ℓ =>
          (Amplify.codes ℓ (F.width ℓ) (2 * R m) (R m) (F.gates ℓ)).map
            (GateCode.shift (m + ℓ * dispatchBlockWidth Cw Dw R m)))
        encUnary (encList encGateCode) :=
      ComputableInPolyTime.flatMapWithInput hrange hsh
    have hout : ComputableInPolyTime
        (fun m => (List.range (m + 1)).map fun ℓ =>
          ((false, m + (m + 1) * dispatchBlockWidth Cw Dw R m + ℓ,
            [m + ℓ * dispatchBlockWidth Cw Dw R m]) : GateCode))
        encUnary (encList encGateCode) := by
      refine ComputableInPolyTime.mapWithInput hrange ?_
      have ht : ComputableInPolyTime
          (fun p : ℕ × ℕ => p.1 + (p.1 + 1) * dispatchBlockWidth Cw Dw R p.1 + p.2)
          (encPair encUnary encUnary) encUnary := by fun_prop
      have hc : ComputableInPolyTime
          (fun p : ℕ × ℕ => [p.1 + p.2 * dispatchBlockWidth Cw Dw R p.1])
          (encPair encUnary encUnary) (encList encUnary) :=
        (ComputableInPolyTime.cons encUnary).comp
          ((by fun_prop : ComputableInPolyTime
              (fun p : ℕ × ℕ => p.1 + p.2 * dispatchBlockWidth Cw Dw R p.1)
              (encPair encUnary encUnary) encUnary).prod (.const []))
      exact (ComputableInPolyTime.const false).prod (ht.prod hc)
    have hall : ComputableInPolyTime
        (fun m =>
          ((List.range (m + 1)).flatMap fun ℓ =>
            copyBlockCodes 0 (m + ℓ * dispatchBlockWidth Cw Dw R m) ℓ) ++
          ((List.range (m + 1)).flatMap fun ℓ =>
            (Amplify.codes ℓ (F.width ℓ) (2 * R m) (R m) (F.gates ℓ)).map
              (GateCode.shift (m + ℓ * dispatchBlockWidth Cw Dw R m))) ++
          ((List.range (m + 1)).map fun ℓ =>
            ((false, m + (m + 1) * dispatchBlockWidth Cw Dw R m + ℓ,
              [m + ℓ * dispatchBlockWidth Cw Dw R m]) : GateCode)))
        encUnary (encList encGateCode) :=
      (ComputableInPolyTime.listAppend encGateCode).comp
        (((ComputableInPolyTime.listAppend encGateCode).comp (hcopy.prod heval)).prod hout)
    exact (ComputableInPolyTime.map (DualOracleGateCode.computableInPolyTime_elem .id')).comp hall
  le_width m := by omega
  out_le_width m := by omega
  width_pos m := by omega
  wellFormed m c hc := by
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hc
    set bw := dispatchBlockWidth Cw Dw R m
    set outB := m + (m + 1) * bw
    have hbw_pos : 0 < bw := dispatchBlockWidth_pos Cw Dw R m
    simp only [List.mem_append] at hg
    rcases hg with (hg | hg) | hg
    · obtain ⟨ℓ, hℓ, hg⟩ := List.mem_flatMap.mp hg
      have hℓ' : ℓ ≤ m := Nat.lt_succ_iff.mp (List.mem_range.mp hℓ)
      have hℓw : ℓ ≤ bw := by
        have h1 := F.le_width ℓ
        have h2 := dispatchBlockWidth_ge hCw R hℓ'
        have h3 : F.width ℓ ≤ Amplify.width (F.width ℓ) (2 * R m) (R m) :=
          Amplify.le_base.trans Amplify.base_lt_width.le
        omega
      have hbl : m + ℓ * bw + bw ≤ outB := by
        have := Nat.mul_le_mul_right bw (show ℓ + 1 ≤ m + 1 by omega)
        have : ℓ * bw + bw = (ℓ + 1) * bw := by ring
        omega
      exact (isClassical_copyBlockCodes (Or.inl (by omega)) (by omega) (by omega) g hg).2
    · obtain ⟨ℓ, hℓ, hg⟩ := List.mem_flatMap.mp hg
      have hℓ' : ℓ ≤ m := Nat.lt_succ_iff.mp (List.mem_range.mp hℓ)
      obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
      let Fm := F.amplify (fun _ => R m) (.const (R m))
      have hwf' : g'.WellFormed (Amplify.width (F.width ℓ) (2 * R m) (R m)) :=
        Fm.wellFormed ℓ g' hg'
      have hge := dispatchBlockWidth_ge hCw R hℓ'
      have hbl : m + ℓ * bw + bw ≤ outB := by
        have := Nat.mul_le_mul_right bw (show ℓ + 1 ≤ m + 1 by omega)
        have : ℓ * bw + bw = (ℓ + 1) * bw := by ring
        omega
      exact hwf'.shift (by omega)
    · obtain ⟨ℓ, hℓ, rfl⟩ := List.mem_map.mp hg
      have hℓ' : ℓ ≤ m := Nat.lt_succ_iff.mp (List.mem_range.mp hℓ)
      have hbl : m + ℓ * bw < outB := by
        have := Nat.mul_le_mul_right bw (show ℓ + 1 ≤ m + 1 by omega)
        have : ℓ * bw + bw = (ℓ + 1) * bw := by ring
        omega
      refine ⟨by simp, by simp; omega, fun q hq => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> omega

/-- Exact `outputDist` of `dispatchBQPAux`: the `m + 1` output bits are independent Bernoullis
with probabilities `(F.amplify (fun _ => R m) _).acceptProb (w_pad.take ℓ)`. -/
private theorem outputDist_dispatchBQPAux (F : UniformCircuitFamily) (Cw Dw : ℕ)
    (hCw : ∀ ℓ, F.width ℓ ≤ Cw * (ℓ + 1) ^ Dw)
    (R : ℕ → ℕ) (hR : ComputableInPolyTime R encUnary encUnary)
    (O : Set (List Bool)) (y w_pad : List Bool) :
    let m := w_pad.length
    let Fm := F.amplify (fun _ => R m) (.const (R m))
    (dispatchBQPAux F Cw Dw hCw R hR).outputDist O y w_pad =
      (Cslib.Probability.PMF.pi fun ℓ : Fin (m + 1) =>
        bernoulliPMF (Fm.acceptProb (w_pad.take ℓ.1))
          (Fm.acceptProb_nonneg _) (Fm.acceptProb_le_one _)).map
        (fun bits => List.ofFn bits) := by
  classical
  let G := dispatchBQPAux F Cw Dw hCw R hR
  let m := w_pad.length
  let Fm := F.amplify (fun _ => R m) (.const (R m))
  let bw := dispatchBlockWidth Cw Dw R m
  let outB := m + (m + 1) * bw
  let W := outB + (m + 1) + 1
  have hbw_pos : 0 < bw := dispatchBlockWidth_pos Cw Dw R m
  have hbl (ℓ : Fin (m + 1)) : m + ℓ.1 * bw + bw ≤ outB := by
    have := Nat.mul_le_mul_right bw (show ℓ.1 + 1 ≤ m + 1 by omega)
    have : ℓ.1 * bw + bw = (ℓ.1 + 1) * bw := by ring
    omega
  have hWℓ_le (ℓ : Fin (m + 1)) : Fm.width ℓ.1 ≤ bw :=
    dispatchBlockWidth_ge hCw R (Nat.lt_succ_iff.mp ℓ.2)
  have hℓ_le_bw (ℓ : Fin (m + 1)) : ℓ.1 ≤ bw := (Fm.le_width ℓ.1).trans (hWℓ_le ℓ)
  let copyGs : List GateCode :=
    (List.range (m + 1)).flatMap fun ℓ => copyBlockCodes 0 (m + ℓ * bw) ℓ
  let evalGs : List GateCode :=
    (List.range (m + 1)).flatMap fun ℓ =>
      (Fm.gates ℓ).map (GateCode.shift (m + ℓ * bw))
  let outGs : List GateCode :=
    (List.range (m + 1)).map fun ℓ => (false, outB + ℓ, [m + ℓ * bw])
  have hcopy_cl : GateCode.IsClassical W copyGs := by
    intro g hg
    obtain ⟨ℓ, hℓ, hg⟩ := List.mem_flatMap.mp hg
    have hℓ' : ℓ < m + 1 := List.mem_range.mp hℓ
    have hbl' : m + ℓ * bw + bw ≤ outB := hbl ⟨ℓ, hℓ'⟩
    have hℓw' : ℓ ≤ bw := hℓ_le_bw ⟨ℓ, hℓ'⟩
    have hmW : m ≤ outB := by dsimp only [outB]; omega
    have houtW : outB + (m + 1) ≤ W := by dsimp only [W]; omega
    exact isClassical_copyBlockCodes (Or.inl (by omega)) (by omega) (by omega) g hg
  have hout_cl : GateCode.IsClassical W outGs := by
    intro g hg
    obtain ⟨ℓ, hℓ, rfl⟩ := List.mem_map.mp hg
    have hℓ' : ℓ < m + 1 := List.mem_range.mp hℓ
    have hbl' : m + ℓ * bw + bw ≤ outB := hbl ⟨ℓ, hℓ'⟩
    have houtW : outB + (m + 1) ≤ W := by dsimp only [W]; omega
    refine ⟨rfl, by simp, by simp; omega, fun q hq => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> omega
  let blk (ℓ : Fin (m + 1)) : Fin bw ↪ Fin W :=
    blockEmb (m + ℓ.1 * bw) (by have := hbl ℓ; omega)
  let blks : Fin (m + 1) × Fin bw ↪ Fin W := {
    toFun p := blk p.1 p.2
    inj' p₁ p₂ h := by
      have hv : p₁.2.1 + p₁.1.1 * bw = p₂.2.1 + p₂.1.1 * bw := by
        have := congrArg Fin.val h
        simp only [blk, blockEmb_apply_val] at this; omega
      have := Nat.eq_of_add_mul_eq p₁.2.2 p₂.2.2 hv
      exact Prod.ext (Fin.ext this.2) (Fin.ext this.1)
  }
  -- Stage 1: `copyGs` copies `w_pad.take ℓ` into block `ℓ`.
  let X := GateCode.classicalRun copyGs (inputState W w_pad)
  have hX_blk (ℓ : Fin (m + 1)) : X ∘ blk ℓ = inputState bw (w_pad.take ℓ.1) := by
    have hread_no : ∀ g ∈ copyGs, ∀ g' ∈ copyGs, g.target ∉ g'.controls := by
      intro g hg g' hg' hmem
      obtain ⟨ℓ₁, hℓ₁, hg⟩ := List.mem_flatMap.mp hg
      obtain ⟨ℓ₂, hℓ₂, hg'⟩ := List.mem_flatMap.mp hg'
      obtain ⟨j₁, hj₁, rfl⟩ := mem_copyBlockCodes.mp hg
      obtain ⟨j₂, hj₂, rfl⟩ := mem_copyBlockCodes.mp hg'
      have hℓ₂' : ℓ₂ ≤ m := Nat.lt_succ_iff.mp (List.mem_range.mp hℓ₂)
      simp only [GateCode.target_mk, GateCode.controls_mk, List.mem_cons, List.not_mem_nil,
        or_false] at hmem
      omega
    funext i
    rw [Function.comp_apply, ← readBit_fin X, ← readBit_fin (inputState bw (w_pad.take ℓ.1))]
    dsimp only [blk]
    rw [blockEmb_apply_val, add_comm i.1 (m + ℓ.1 * bw)]
    have htake_len : (w_pad.take ℓ.1).length = ℓ.1 := by
      rw [List.length_take, Nat.min_eq_left (Nat.lt_succ_iff.mp ℓ.2)]
    rw [readBit_inputState (by rw [htake_len]; exact hℓ_le_bw ℓ)]
    dsimp only [X]
    rw [GateCode.readBit_classicalRun_of_forall_notMem hcopy_cl hread_no,
      readBit_inputState_of_le (show w_pad.length ≤ m + ℓ.1 * bw + i.1 by dsimp only [m]; omega)]
    dsimp only [copyGs]
    rw [List.foldl_flatMap]
    have hinner (acc : Bool) (ℓ' : ℕ) :
        (copyBlockCodes 0 (m + ℓ' * bw) ℓ').foldl
          (fun b g => b ^^ (decide (m + ℓ.1 * bw + i.1 = g.target) &&
            g.controls.all (readBit (inputState W w_pad)))) acc =
        (acc ^^ (decide (ℓ' = ℓ.1 ∧ i.1 < ℓ.1) && readBit (inputState W w_pad) i.1)) := by
      rw [copyBlockCodes_eq, List.foldl_map]
      by_cases hcond : ℓ' = ℓ.1 ∧ i.1 < ℓ.1
      · obtain ⟨rfl, hi⟩ := hcond
        rw [GateCode.foldl_xor_range ℓ.1 i.1 _ _ fun j _ hne => by
          simp only [GateCode.target_mk, GateCode.controls_mk, List.all_cons, List.all_nil,
            Bool.and_true]
          rw [decide_eq_false (by omega), Bool.false_and]]
        simp [hi, GateCode.target_mk, GateCode.controls_mk]
      · rw [GateCode.foldl_xor_range ℓ' ℓ' _ _ fun j hj _ => ?_]
        · simp [hcond]
        · simp only [GateCode.target_mk, GateCode.controls_mk, List.all_cons, List.all_nil,
            Bool.and_true]
          have hne : m + ℓ.1 * bw + i.1 ≠ m + ℓ' * bw + j := by
            intro heq
            by_cases hℓ'le : ℓ' ≤ m
            · have hj_bw : j < bw := hj.trans_le (hℓ_le_bw ⟨ℓ', by omega⟩)
              have hv : i.1 + ℓ.1 * bw = j + ℓ' * bw := by omega
              have hpair := Nat.eq_of_add_mul_eq i.2 hj_bw hv
              exact hcond ⟨hpair.2.symm, by omega⟩
            · have : ℓ.1 * bw + i.1 < (m + 1) * bw := by
                have := hbl ℓ; omega
              have : (m + 1) * bw ≤ ℓ' * bw := Nat.mul_le_mul_right bw (by omega)
              omega
          rw [decide_eq_false hne, Bool.false_and]
    have hinner' : (fun acc ℓ' => (copyBlockCodes 0 (m + ℓ' * bw) ℓ').foldl
          (fun b g => b ^^ (decide (m + ℓ.1 * bw + i.1 = g.target) &&
            g.controls.all (readBit (inputState W w_pad)))) acc) =
        fun acc ℓ' =>
          (acc ^^ (decide (ℓ' = ℓ.1 ∧ i.1 < ℓ.1) && readBit (inputState W w_pad) i.1)) :=
      funext fun acc => funext fun ℓ' => hinner acc ℓ'
    rw [hinner']
    rw [GateCode.foldl_xor_range (m + 1) ℓ.1 _ _ fun ℓ' _ hne => by simp [hne]]
    simp only [ℓ.2, decide_true, Bool.true_and, Bool.false_xor, true_and]
    rw [readBit_inputState (show w_pad.length ≤ W by dsimp only [W, outB, m]; omega)]
    by_cases hi : i.1 < ℓ.1
    · rw [decide_eq_true hi, Bool.true_and, List.getD_eq_getElem _ _ (by omega),
        List.getD_eq_getElem _ _ (by rw [htake_len]; exact hi), List.getElem_take]
    · rw [decide_eq_false hi, Bool.false_and, List.getD_eq_default _ _ (by rw [htake_len]; omega)]
  have hX_out_zero (p : ℕ) (hp : outB ≤ p) : readBit X p = false := by
    have hnone : ∀ g ∈ copyGs, p ≠ g.target := by
      intro g hg heq
      obtain ⟨ℓ, hℓ, hg⟩ := List.mem_flatMap.mp hg
      obtain ⟨j, hj', rfl⟩ := mem_copyBlockCodes.mp hg
      have hℓ' : ℓ < m + 1 := List.mem_range.mp hℓ
      have hbl' : m + ℓ * bw + bw ≤ outB := hbl ⟨ℓ, hℓ'⟩
      have hℓw' : ℓ ≤ bw := hℓ_le_bw ⟨ℓ, hℓ'⟩
      simp only [GateCode.target_mk] at heq
      omega
    have hunch : ∀ (l : List GateCode) (Z : Fin W → Bool),
        GateCode.IsClassical W l → (∀ g ∈ l, p ≠ g.target) →
        readBit (GateCode.classicalRun l Z) p = readBit Z p := by
      intro l
      induction l with
      | nil => intro _ _ _; rfl
      | cons g gs ih =>
        intro Z hcl hl
        rw [GateCode.classicalRun_cons,
          ih _ (fun g' hg' => hcl g' (List.mem_cons_of_mem _ hg'))
            (fun g' hg' => hl g' (List.mem_cons_of_mem _ hg')),
          GateCode.readBit_classicalStep]
        simp [hl g (List.mem_cons_self ..)]
    rw [hunch copyGs _ hcopy_cl hnone,
      readBit_inputState_of_le (show w_pad.length ≤ p by
        have hm_out : m ≤ outB := by dsimp only [outB]; omega
        dsimp only [m] at hm_out; omega)]
  -- Stage 2: heterogeneous disjoint-block tensor product on `evalGs`.
  let blockCirc (ℓ : Fin (m + 1)) : Circuit bw := Circuit.ofCodes bw (Fm.gates ℓ.1)
  let L_het : List ((Fin bw ↪ Fin W) × Circuit bw) :=
    (List.finRange (m + 1)).map fun ℓ => (blk ℓ, blockCirc ℓ)
  have hL_pair : L_het.Pairwise fun p q => ∀ i i', p.1 i ≠ q.1 i' := by
    dsimp only [L_het]
    rw [List.pairwise_map]
    refine (List.nodup_finRange _).imp fun {a b} hab i i' heq => hab ?_
    exact congrArg Prod.fst (blks.injective (a₁ := (a, i)) (a₂ := (b, i')) heq)
  have heval_eq : Circuit.ofCodes W evalGs =
      L_het.flatMap fun p => Circuit.mapWires p.1 p.2 := by
    dsimp only [evalGs, L_het]
    rw [Circuit.ofCodes_flatMap, ← List.map_coe_finRange_eq_range, List.flatMap_map,
      List.flatMap_map]
    congr 1 with ℓ : 1
    exact Circuit.ofCodes_map_shift (by have := hbl ℓ; dsimp only [W]; omega) fun g hg =>
      gateCode_wellFormed_mono (Fm.wellFormed ℓ.1 g hg) (hWℓ_le ℓ)
  let ψ₂ : Qubits W := Circuit.eval (Circuit.ofCodes W evalGs) (ket X)
  have hψ₂_amp (Y : Fin W → Bool) :
      ψ₂.ofLp Y = if AgreeOff blks Y X then
        ∏ ℓ : Fin (m + 1), ((blockCirc ℓ).eval (ket (inputState bw (w_pad.take ℓ.1)))).ofLp
          (Y ∘ blk ℓ)
      else 0 := by
    dsimp only [ψ₂]
    rw [heval_eq, Circuit.eval_ket_apply, matrix_flatMap_mapWires_hetero L_het hL_pair]
    have hcond : (∀ j : Fin W, (∀ p ∈ L_het, ∀ i, p.1 i ≠ j) → Y j = X j) ↔
        AgreeOff blks Y X := by
      constructor
      · intro h j hj
        refine h j fun p hp i => ?_
        obtain ⟨ℓ, _, rfl⟩ := List.mem_map.mp hp
        exact hj (ℓ, i)
      · intro h j hj
        refine h j fun q => hj (blk q.1, blockCirc q.1)
          (List.mem_map.mpr ⟨q.1, List.mem_finRange _, rfl⟩) q.2
    simp only [hcond]
    split_ifs
    · rw [List.map_map, ← Fin.prod_univ_def]
      refine Finset.prod_congr rfl fun ℓ _ => ?_
      simp only [Function.comp_apply, hX_blk ℓ, Circuit.eval_ket_apply]
    · rfl
  have hblock_prob (ℓ : Fin (m + 1)) (b : Bool) :
      (∑ a ∈ univ.filter (fun a : Fin bw → Bool => a ⟨0, hbw_pos⟩ = b),
        ‖((blockCirc ℓ).eval (ket (inputState bw (w_pad.take ℓ.1)))).ofLp a‖ ^ 2) =
      if b then Fm.acceptProb (w_pad.take ℓ.1) else 1 - Fm.acceptProb (w_pad.take ℓ.1) := by
    let wℓ := Fm.width ℓ.1
    have hwℓ_pos : 0 < wℓ := Fm.width_pos ℓ.1
    have hwℓ_le : wℓ ≤ bw := hWℓ_le ℓ
    let emb₀ : Fin wℓ ↪ Fin bw := blockEmb 0 (by omega)
    let u₀ : Fin bw → Bool := fun _ => false
    have htake_len : (w_pad.take ℓ.1).length = ℓ.1 := by
      rw [List.length_take, Nat.min_eq_left (Nat.lt_succ_iff.mp ℓ.2)]
    have hinp_eq : inputState bw (w_pad.take ℓ.1) =
        glue emb₀ (inputState wℓ (w_pad.take ℓ.1)) u₀ := by
      apply funext_readBit; intro p
      by_cases hp : p < wℓ
      · have hfin : (⟨p, by omega⟩ : Fin bw) = emb₀ ⟨p, hp⟩ := by
          ext; simp [emb₀, blockEmb_apply_val]
        conv_rhs => rw [readBit_of_lt _ (by omega), hfin, glue_apply_emb]
        rw [readBit_inputState (by rw [htake_len]; exact hℓ_le_bw ℓ),
          ← readBit_fin (inputState wℓ _),
          readBit_inputState (by rw [htake_len]; exact Fm.le_width ℓ.1)]
      · rw [readBit_inputState_of_le (by rw [htake_len]; have := Fm.le_width ℓ.1; omega),
          GateCode.readBit_glue_of_forall_ne emb₀ _ _ fun i => by
            simp only [emb₀, blockEmb_apply_val]; omega]
        simp [u₀, readBit]
    have hrun_emb : (blockCirc ℓ).eval (ket (inputState bw (w_pad.take ℓ.1))) =
        embedState emb₀ u₀
          (Circuit.run (Circuit.ofCodes wℓ (Fm.gates ℓ.1)) (inputState wℓ (w_pad.take ℓ.1))) := by
      have hsh0 : (Fm.gates ℓ.1).map (GateCode.shift 0) = Fm.gates ℓ.1 := by
        conv_rhs => rw [← List.map_id (Fm.gates ℓ.1)]
        refine List.map_congr_left fun g _ => ?_
        rcases g with ⟨b, t, cs⟩
        simp [GateCode.shift]
      dsimp only [blockCirc]
      have hemb0 : blockEmb 0 (show 0 + wℓ ≤ bw by omega) = emb₀ := rfl
      rw [hinp_eq, ← embedState_ket]
      conv_lhs => rw [← hsh0]
      rw [Circuit.ofCodes_map_shift (by omega) (Fm.wellFormed ℓ.1), hemb0,
        Circuit.eval_mapWires_embedState]
      rfl
    rw [hrun_emb]
    have htrue : (∑ a ∈ univ.filter (fun a : Fin bw → Bool => a ⟨0, hbw_pos⟩ = true),
        ‖(embedState emb₀ u₀ (Circuit.run (Circuit.ofCodes wℓ (Fm.gates ℓ.1))
          (inputState wℓ (w_pad.take ℓ.1)))).ofLp a‖ ^ 2) = Fm.acceptProb (w_pad.take ℓ.1) := by
      rw [sum_filter]
      let term (a : Fin bw → Bool) : ℝ :=
        ‖(Circuit.run (Circuit.ofCodes wℓ (Fm.gates ℓ.1))
          (inputState wℓ (w_pad.take ℓ.1))).ofLp (a ∘ emb₀)‖ ^ 2
      have hterm (a : Fin bw → Bool) :
          ‖(embedState emb₀ u₀ (Circuit.run (Circuit.ofCodes wℓ (Fm.gates ℓ.1))
            (inputState wℓ (w_pad.take ℓ.1)))).ofLp a‖ ^ 2 =
          if AgreeOff emb₀ a u₀ then term a else 0 := by
        rw [embedState_apply]; split_ifs <;> simp [term]
      simp_rw [hterm]
      rw [show (∑ a : Fin bw → Bool,
            if a ⟨0, hbw_pos⟩ = true then (if AgreeOff emb₀ a u₀ then term a else 0) else 0) =
          ∑ a : Fin bw → Bool,
            if AgreeOff emb₀ a u₀ then (if a ⟨0, hbw_pos⟩ = true then term a else 0) else 0 from
        sum_congr rfl fun _ _ => by split_ifs <;> rfl,
        sum_agreeOff emb₀ u₀]
      have hpos0 : (⟨0, hbw_pos⟩ : Fin bw) = emb₀ ⟨0, hwℓ_pos⟩ := by
        ext; simp [emb₀, blockEmb_apply_val]
      simp_rw [hpos0, glue_apply_emb, term, glue_comp, ← sum_filter]
      unfold UniformCircuitFamily.acceptProb Cslib.Quantum.acceptProb
      have hcast : ∀ (k : ℕ) (hk : k = ℓ.1),
          measureProb (Circuit.run (Circuit.ofCodes (Fm.width k) (Fm.gates k))
            (inputState (Fm.width k) (w_pad.take ℓ.1))) (accepting (Fm.width k)) =
          measureProb (Circuit.run (Circuit.ofCodes wℓ (Fm.gates ℓ.1))
            (inputState wℓ (w_pad.take ℓ.1))) (accepting wℓ) := by
        rintro _ rfl; rfl
      rw [hcast _ htake_len, measureProb]
      refine sum_congr ?_ fun _ _ => rfl
      ext z; simp [mem_accepting hwℓ_pos]
    cases b
    · rw [ite_eq_right Bool.false_ne_true]
      have htot : (∑ a : Fin bw → Bool,
          ‖(embedState emb₀ u₀ (Circuit.run (Circuit.ofCodes wℓ (Fm.gates ℓ.1))
            (inputState wℓ (w_pad.take ℓ.1)))).ofLp a‖ ^ 2) = 1 := by
        have hterm (a : Fin bw → Bool) :
            ‖(embedState emb₀ u₀ (Circuit.run (Circuit.ofCodes wℓ (Fm.gates ℓ.1))
              (inputState wℓ (w_pad.take ℓ.1)))).ofLp a‖ ^ 2 =
            if AgreeOff emb₀ a u₀ then
              ‖(Circuit.run (Circuit.ofCodes wℓ (Fm.gates ℓ.1))
                (inputState wℓ (w_pad.take ℓ.1))).ofLp (a ∘ emb₀)‖ ^ 2
            else 0 := by rw [embedState_apply]; split_ifs <;> simp
        simp_rw [hterm]
        rw [sum_agreeOff emb₀ u₀]
        simp_rw [glue_comp]
        rw [← EuclideanSpace.norm_sq_eq, Circuit.norm_run, one_pow]
      have hsplit := sum_filter_add_sum_filter_not (univ : Finset (Fin bw → Bool))
        (fun a => a ⟨0, hbw_pos⟩ = true)
        (fun a => ‖(embedState emb₀ u₀ (Circuit.run (Circuit.ofCodes wℓ (Fm.gates ℓ.1))
          (inputState wℓ (w_pad.take ℓ.1)))).ofLp a‖ ^ 2)
      have hcompl : (univ.filter fun a : Fin bw → Bool => a ⟨0, hbw_pos⟩ = false) =
          univ.filter fun a : Fin bw → Bool => ¬ a ⟨0, hbw_pos⟩ = true := by
        ext a; cases a ⟨0, hbw_pos⟩ <;> simp
      rw [hcompl]; linarith
    · rw [ite_eq_left rfl]; exact htrue
  -- Stage 3: `outGs` copies qubit `m + ℓ * bw` into `outB + ℓ`.
  have hout_read (Y : Fin W → Bool) (hY : ∀ p, outB ≤ p → readBit Y p = false) :
      G.readout m (GateCode.classicalRun outGs Y) =
        List.ofFn fun ℓ : Fin (m + 1) => (Y ∘ blk ℓ) ⟨0, hbw_pos⟩ := by
    have hout_no : ∀ g ∈ outGs, ∀ g' ∈ outGs, g.target ∉ g'.controls := by
      intro g hg g' hg' hmem
      obtain ⟨ℓ₁, hℓ₁, rfl⟩ := List.mem_map.mp hg
      obtain ⟨ℓ₂, hℓ₂, rfl⟩ := List.mem_map.mp hg'
      have hℓ₂' : ℓ₂ < m + 1 := List.mem_range.mp hℓ₂
      have hbl₂ : m + ℓ₂ * bw + bw ≤ outB := hbl ⟨ℓ₂, hℓ₂'⟩
      simp only [GateCode.target_mk, GateCode.controls_mk, List.mem_cons, List.not_mem_nil,
        or_false] at hmem
      omega
    apply List.ext_getElem (by simp [UniformDualOracleCircuit.readout_eq_ofFn, G, dispatchBQPAux])
    intro ℓ h1 h2
    have hℓ : ℓ < m + 1 := by simpa using h2
    have houtW : outB + (m + 1) ≤ W := by dsimp only [W]; omega
    change (List.ofFn fun k : Fin (m + 1) =>
      (GateCode.classicalRun outGs Y) ⟨outB + k.1, by have := k.2; omega⟩)[ℓ]'(by
        simp [hℓ]) = (List.ofFn fun k : Fin (m + 1) => (Y ∘ blk k) ⟨0, hbw_pos⟩)[ℓ]'h2
    rw [List.getElem_ofFn, List.getElem_ofFn, ← readBit_fin (GateCode.classicalRun outGs Y),
      GateCode.readBit_classicalRun_of_forall_notMem hout_cl hout_no, hY (outB + ℓ) (by omega)]
    dsimp only [outGs]
    rw [List.foldl_map, GateCode.foldl_xor_range (m + 1) ℓ _ _ fun ℓ' _ hne => by
      simp only [GateCode.target_mk, GateCode.controls_mk, List.all_cons, List.all_nil,
        Bool.and_true]
      rw [decide_eq_false (by omega), Bool.false_and]]
    simp only [hℓ, decide_true, Bool.true_and, GateCode.target_mk, GateCode.controls_mk,
      List.all_cons, List.all_nil, Bool.and_true, Bool.false_xor, Function.comp_apply,
      blk, blockEmb_apply_val, Nat.zero_add, ← readBit_fin Y]
  have hrun_full : (G.runState O y w_pad : Qubits W) =
      Circuit.eval (Circuit.ofCodes W outGs) ψ₂ := by
    rw [UniformDualOracleCircuit.runState_eq_run]
    dsimp only [G, dispatchBQPAux, ψ₂, X, copyGs, evalGs, outGs, bw, outB, m]
    rw [DualOracleGateCode.toCircuit_map_elem, Circuit.ofCodes_append, Circuit.ofCodes_append,
      Circuit.run, Circuit.eval_append, Circuit.eval_append, Circuit.eval_ofCodes_ket hcopy_cl]
    rfl
  refine PMF.ext fun s => ?_
  change G.outputDist O y w_pad s = _
  rw [UniformDualOracleCircuit.outputDist_eq_measureOut, measureOut_eq_ofReal_measureProb,
    PMF.map_apply]
  have hmp_s : measureProb (G.runState O y w_pad) {Z | G.readout w_pad.length Z = s} =
      ∑ Y ∈ univ.filter (fun Y : Fin W → Bool =>
          AgreeOff blks Y X ∧
            (List.ofFn fun ℓ : Fin (m + 1) => (Y ∘ blk ℓ) ⟨0, hbw_pos⟩) = s),
        ‖ψ₂.ofLp Y‖ ^ 2 := by
    have hmp_cast : measureProb (G.runState O y w_pad) {Z | G.readout w_pad.length Z = s} =
        measureProb (Circuit.eval (Circuit.ofCodes W outGs) ψ₂)
          (univ.filter fun Z : Fin W → Bool => G.readout m Z = s) := by
      rw [hrun_full]
      dsimp only [measureProb]
      exact sum_congr (filter_congr_dec _ fun _ => Iff.rfl) fun _ _ => rfl
    rw [hmp_cast, Circuit.measureProb_eval_ofCodes hout_cl]
    have hY_zero : ∀ Y : Fin W → Bool, AgreeOff blks Y X → ∀ p, outB ≤ p → readBit Y p = false := by
      intro Y hY p hp
      by_cases hpW : p < W
      · rw [readBit_of_lt Y hpW, hY ⟨p, hpW⟩ fun q h => by
          have hv : (blk q.1 q.2 : ℕ) = p := congrArg Fin.val h
          simp only [blk, blockEmb_apply_val] at hv
          have := hbl q.1; omega, ← readBit_of_lt X hpW]
        exact hX_out_zero p hp
      · rw [readBit_of_le Y (not_lt.mp hpW)]
    rw [sum_filter]
    refine sum_congr rfl fun Y _ => ?_
    by_cases hA : AgreeOff blks Y X
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hA]
      have hr := hout_read Y (hY_zero Y hA)
      split_ifs with h1 h2 h3
      · rfl
      · exact absurd (hr.symm.trans h1) h2
      · exact absurd (hr.trans h3) h1
      · rfl
    · have h0 : ψ₂.ofLp Y = 0 := by rw [hψ₂_amp Y, ite_eq_right hA]
      simp [h0, hA]
  by_cases hs : ∃ bits : Fin (m + 1) → Bool, List.ofFn bits = s
  · obtain ⟨bits, rfl⟩ := hs
    rw [tsum_eq_single bits (fun b' hb' => by
      split_ifs with heq
      · exact absurd (List.ofFn_injective heq.symm) hb'
      · rfl)]
    simp only [ite_true, Cslib.Probability.PMF.pi_apply]
    have hprod_ofReal : (∏ ℓ : Fin (m + 1),
        bernoulliPMF (Fm.acceptProb (w_pad.take ℓ.1))
          (Fm.acceptProb_nonneg _) (Fm.acceptProb_le_one _) (bits ℓ)) =
        ENNReal.ofReal (∏ ℓ : Fin (m + 1),
          if bits ℓ then Fm.acceptProb (w_pad.take ℓ.1)
          else 1 - Fm.acceptProb (w_pad.take ℓ.1)) := by
      rw [ENNReal.ofReal_prod_of_nonneg fun ℓ _ => by
        split_ifs
        · exact Fm.acceptProb_nonneg _
        · linarith [Fm.acceptProb_le_one (w_pad.take ℓ.1)]]
      refine Finset.prod_congr rfl fun ℓ _ => ?_
      cases bits ℓ <;> simp
    rw [hprod_ofReal, hmp_s]
    congr 1
    have hsum_eq : (∑ Y ∈ univ.filter (fun Y : Fin W → Bool =>
          AgreeOff blks Y X ∧
            (List.ofFn fun ℓ : Fin (m + 1) => (Y ∘ blk ℓ) ⟨0, hbw_pos⟩) = List.ofFn bits),
          ‖ψ₂.ofLp Y‖ ^ 2) =
        ∑ Y : Fin W → Bool, if AgreeOff blks Y X then
          if (fun ℓ : Fin (m + 1) => (Y ∘ blk ℓ) ⟨0, hbw_pos⟩) = bits then
            ∏ ℓ : Fin (m + 1),
              ‖((blockCirc ℓ).eval (ket (inputState bw (w_pad.take ℓ.1)))).ofLp (Y ∘ blk ℓ)‖ ^ 2
          else 0 else 0 := by
      rw [sum_filter]
      refine sum_congr rfl fun Y _ => ?_
      by_cases hA : AgreeOff blks Y X
      · rw [ite_eq_left hA]
        by_cases hL : (fun ℓ : Fin (m + 1) => (Y ∘ blk ℓ) ⟨0, hbw_pos⟩) = bits
        · rw [ite_eq_left ⟨hA, congrArg List.ofFn hL⟩, ite_eq_left hL, hψ₂_amp Y, ite_eq_left hA,
            norm_prod, Finset.prod_pow]
        · rw [ite_eq_right fun h => hL (List.ofFn_injective h.2), ite_eq_right hL]
      · simp [hA]
    rw [hsum_eq, sum_agreeOff blks X]
    let curryEquiv : (Fin (m + 1) × Fin bw → Bool) ≃ (Fin (m + 1) → Fin bw → Bool) :=
      Equiv.curry _ _ _
    have hcomp_blk (u : Fin (m + 1) × Fin bw → Bool) (ℓ : Fin (m + 1)) :
        (glue blks u X) ∘ blk ℓ = curryEquiv u ℓ := by
      funext i; exact glue_apply_emb blks u X (ℓ, i)
    simp_rw [hcomp_blk]
    rw [Fintype.sum_equiv curryEquiv _ (fun u : Fin (m + 1) → Fin bw → Bool =>
      if (fun ℓ : Fin (m + 1) => u ℓ ⟨0, hbw_pos⟩) = bits then
        ∏ ℓ : Fin (m + 1),
          ‖((blockCirc ℓ).eval (ket (inputState bw (w_pad.take ℓ.1)))).ofLp (u ℓ)‖ ^ 2
      else 0) (fun _ => rfl), ← sum_filter]
    have hfib : (∑ u ∈ univ.filter (fun u : Fin (m + 1) → Fin bw → Bool =>
          (fun ℓ : Fin (m + 1) => u ℓ ⟨0, hbw_pos⟩) = bits),
          ∏ ℓ : Fin (m + 1),
            ‖((blockCirc ℓ).eval (ket (inputState bw (w_pad.take ℓ.1)))).ofLp (u ℓ)‖ ^ 2) =
        ∏ ℓ : Fin (m + 1), ∑ a ∈ univ.filter (fun a : Fin bw → Bool => a ⟨0, hbw_pos⟩ = bits ℓ),
          ‖((blockCirc ℓ).eval (ket (inputState bw (w_pad.take ℓ.1)))).ofLp a‖ ^ 2 := by
      rw [Finset.prod_univ_sum]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext u
      simp [Fintype.mem_piFinset, funext_iff]
    rw [hfib]
    exact Finset.prod_congr rfl fun ℓ _ => hblock_prob ℓ (bits ℓ)
  · have hrhs0 : (∑' a : Fin (m + 1) → Bool,
        @ite ENNReal (s = List.ofFn a) (Classical.propDecidable _)
          ((Cslib.Probability.PMF.pi fun ℓ : Fin (m + 1) =>
            bernoulliPMF (Fm.acceptProb (w_pad.take ℓ.1))
              (Fm.acceptProb_nonneg _) (Fm.acceptProb_le_one _)) a) 0) = 0 := by
      rw [tsum_eq_zero_iff]
      intro a
      exact ite_eq_right fun heq => hs ⟨a, heq.symm⟩
    rw [hrhs0, hmp_s]
    have h0 : (∑ Y ∈ univ.filter (fun Y : Fin W → Bool =>
        AgreeOff blks Y X ∧
          (List.ofFn fun ℓ : Fin (m + 1) => (Y ∘ blk ℓ) ⟨0, hbw_pos⟩) = s),
        ‖ψ₂.ofLp Y‖ ^ 2) = 0 :=
      sum_eq_zero fun Y hY => absurd ⟨_, (mem_filter.mp hY).2.2⟩ hs
    rw [h0, ENNReal.ofReal_zero]

/-- Existence wrapper for `dispatchBQP`: given `F : UniformCircuitFamily` and
`R : ℕ → ℕ`, builds an oracle-free, proof-free `UniformDualOracleCircuit` of output length `m + 1`
whose `ℓ`-th output bit is `true` with probability `(F.amplify (fun _ => R m) _).acceptProb
(w_pad.take ℓ)`. -/
theorem exists_dispatchBQP (F : UniformCircuitFamily) (R : ℕ → ℕ)
    (hR : ComputableInPolyTime R encUnary encUnary) :
    ∃ G : UniformDualOracleCircuit,
      G.IsOracleFree ∧ G.IsProofFree ∧ (∀ m, G.outLen m = m + 1) ∧
      ∀ (O : Set (List Bool)) (y w_pad : List Bool) (ℓ : ℕ), ℓ ≤ w_pad.length →
        let Fm := F.amplify (fun _ => R w_pad.length) (.const (R w_pad.length))
        ((G.outputDist O y w_pad).toOuterMeasure {r | r.getD ℓ false = true}).toReal =
          Fm.acceptProb (w_pad.take ℓ) := by
  classical
  obtain ⟨Cw, Dw, hCw⟩ := F.computableInPolyTime_width.polyBounded_length.exists_le
  have hCw' (ℓ : ℕ) : F.width ℓ ≤ Cw * (ℓ + 1) ^ Dw := by
    have := hCw ℓ
    simpa [encUnary_apply] using this
  let G := dispatchBQPAux F Cw Dw hCw' R hR
  have hGo : G.IsOracleFree := fun m => by
    rw [DualOracleGateCode.extQueryCount_eq_countP, List.countP_eq_zero]
    intro c hc; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hc; simp
  have hGp : G.IsProofFree := fun m => by
    rw [DualOracleGateCode.proofQueryCount_eq_countP, List.countP_eq_zero]
    intro c hc; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hc; simp
  refine ⟨G, hGo, hGp, fun _ => rfl, fun O y w_pad ℓ hℓ => ?_⟩
  let m := w_pad.length
  let Fm := F.amplify (fun _ => R m) (.const (R m))
  let μ : PMF (Fin (m + 1) → Bool) :=
    Cslib.Probability.PMF.pi fun i : Fin (m + 1) =>
      bernoulliPMF (Fm.acceptProb (w_pad.take i.1))
        (Fm.acceptProb_nonneg _) (Fm.acceptProb_le_one _)
  have hdist : G.outputDist O y w_pad = μ.map List.ofFn :=
    outputDist_dispatchBQPAux F Cw Dw hCw' R hR O y w_pad
  rw [hdist, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply, tsum_fintype]
  let idx : Fin (m + 1) := ⟨ℓ, Nat.lt_succ_of_le hℓ⟩
  have hmem (bits : Fin (m + 1) → Bool) :
      ((List.ofFn bits).getD ℓ false = true) ↔ bits idx = true := by
    rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact Nat.lt_succ_of_le hℓ),
      List.getElem_ofFn]
  have hsum_ind : (∑ bits : Fin (m + 1) → Bool,
      ((List.ofFn ⁻¹' {r | r.getD ℓ false = true}).indicator μ) bits) =
      ∑ bits : Fin (m + 1) → Bool, if bits idx = true then μ bits else 0 := by
    refine sum_congr rfl fun bits _ => ?_
    rw [Set.indicator_apply, Set.mem_preimage, Set.mem_ofPred_eq, hmem bits]
    by_cases hb : bits idx = true <;> simp [hb]
  rw [hsum_ind]
  -- Marginal of `PMF.pi` at coordinate `idx` equals `bernoulliPMF (Fm.acceptProb _) true`.
  let p (i : Fin (m + 1)) : ENNReal :=
    bernoulliPMF (Fm.acceptProb (w_pad.take i.1))
      (Fm.acceptProb_nonneg _) (Fm.acceptProb_le_one _) true
  have hmarg : (∑ bits : Fin (m + 1) → Bool, if bits idx = true then μ bits else 0) = p idx := by
    let f (i : Fin (m + 1)) (b : Bool) : ENNReal :=
      if i = idx then (if b = true then bernoulliPMF (Fm.acceptProb (w_pad.take i.1))
        (Fm.acceptProb_nonneg _) (Fm.acceptProb_le_one _) b else 0)
      else bernoulliPMF (Fm.acceptProb (w_pad.take i.1))
        (Fm.acceptProb_nonneg _) (Fm.acceptProb_le_one _) b
    have hprod_eq (bits : Fin (m + 1) → Bool) :
        (if bits idx = true then μ bits else 0) = ∏ i : Fin (m + 1), f i (bits i) := by
      by_cases hb : bits idx = true
      · rw [ite_eq_left hb, Cslib.Probability.PMF.pi_apply]
        refine Finset.prod_congr rfl fun i _ => ?_
        dsimp only [f]
        split_ifs with h1 h2
        · rfl
        · subst h1; exact absurd hb h2
        · rfl
      · rw [ite_eq_right hb]
        symm
        exact Finset.prod_eq_zero (mem_univ idx) (by simp [f, hb])
    rw [show (∑ bits : Fin (m + 1) → Bool, if bits idx = true then μ bits else 0) =
        ∑ bits : Fin (m + 1) → Bool, ∏ i : Fin (m + 1), f i (bits i) from
      sum_congr rfl fun bits _ => hprod_eq bits]
    rw [← Fintype.prod_sum]
    rw [Finset.prod_eq_single idx]
    · simp [f, p]
    · intro i _ hi
      simp only [f, ite_eq_right hi, Fintype.sum_bool]
      have htot := (bernoulliPMF (Fm.acceptProb (w_pad.take i.1))
        (Fm.acceptProb_nonneg _) (Fm.acceptProb_le_one _)).tsum_coe
      rw [tsum_fintype, Fintype.sum_bool] at htot
      exact htot
    · exact fun h => absurd (mem_univ idx) h
  rw [hmarg]
  dsimp only [p, idx, Fm, m]
  rw [bernoulliPMF_true, ENNReal.toReal_ofReal (UniformCircuitFamily.acceptProb_nonneg _ _)]

end Papers.arxiv_2411_00946
