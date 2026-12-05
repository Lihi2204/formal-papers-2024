module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mason L. Rhodes, Sam Slezak, Anirban
   Chowdhury, Yiğit Subaşı, "Quantum Approximate Counting with Additive Error: Hardness and
   Optimality", arXiv:2411.02602, https://arxiv.org/abs/2411.02602. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2411_02602.MarriottWatrousCircuit
public import CslibFrontier.Computability.Circuit.Quantum.Counter
public import CslibFrontier.Computability.Circuit.Quantum.Reversible.Circuit
public import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Completeness

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Witness-Preserving Marriott–Watrous Strong QMA Amplification

Assembles the complete witness-preserving strong error-reduction verifier `strongAmplify` and the
input-dependent classical post-processing verifier `strongAmplifyPostproc` from
`MarriottWatrousSpectral` and `MarriottWatrousCircuit`.

## Main definitions

* `Papers.arxiv_2411_02602.mwWidth`, `Papers.arxiv_2411_02602.mwCodes`: circuit layout for
  `strongAmplify`.
* `Papers.arxiv_2411_02602.strongAmplify`: witness-preserving Marriott–Watrous amplified
  `UniformVerifierFamily`.
* `Papers.arxiv_2411_02602.strongAmplifyPostproc`: witness-preserving Marriott–Watrous verifier
  with arbitrary polynomial-time input-dependent classical post-processing.

## Main results

* `Papers.arxiv_2411_02602.strongAmplify_acceptOp_eigenvector`: exact eigenbasis preservation and
  binomial-tail eigenvalue map.
* `Papers.arxiv_2411_02602.strongAmplify_eigenvalue_ge`,
  `Papers.arxiv_2411_02602.strongAmplify_eigenvalue_le`: Hoeffding bounds on transformed
  eigenvalues.
* `Papers.arxiv_2411_02602.countEigenvaluesGe_strongAmplify_bounds`: eigenvalue-count bounds.
* `Papers.arxiv_2411_02602.strongAmplifyPostproc_acceptOp_eigenvector`: exact eigenbasis
  preservation and post-processed eigenvalue map for Lemma 1.

## References

* Chris Marriott and John Watrous, *Quantum Arthur–Merlin games*, Computational Complexity 14(2),
  122–152 (2005).
* Mason L. Rhodes, Sam Slezak, Anirban Chowdhury, Yiğit Subaşı,
  *Quantum Approximate Counting with Additive Error: Hardness and Optimality*, `arXiv:2411.02602`.
-/

public section

namespace Papers.arxiv_2411_02602

open Cslib Cslib.Quantum Cslib.Complexity
open GateCode Turing.MultiTapeTM
open Finset Module
open scoped InnerProductSpace

section StrongAmplifyVerifier

/-- Total width of `strongAmplify V L T`. -/
@[expose] def mwWidth (V : UniformVerifierFamily) (L T : ℕ → ℕ) (n : ℕ) : ℕ :=
  let m := V.width n
  let w := V.witnessLength n
  let c_base := m + n + 2 * L n + 2 * (m - w) + 1
  c_base + 1 + (L n + 1) * (T n + 1)

/-- Complete gate codes of `strongAmplify V L T`. -/
@[expose] def mwCodes (V : UniformVerifierFamily) (L T : ℕ → ℕ) (n : ℕ) : List GateCode :=
  let m := V.width n
  let w := V.witnessLength n
  let x_base := m
  let r_base := m + n
  let s_base := m + n + L n
  let e_base := m + n + L n + 2 * (m - w) + 1
  let c_base := e_base + L n
  mwCopyXCodes n x_base ++
    mwAlternatingCodes n w m x_base r_base s_base (V.gates n) (L n) ++
    mwMatchCodes r_base e_base (L n) ++
    Counter.codes c_base (T n + 1) (fun t => e_base + t) (L n) ++
    swapCodes (Counter.level c_base (T n + 1) (L n) (T n))

private theorem computableInPolyTime_counterStage {γ : Type} {enc : γ ↪ List Bool}
    {base T b s : γ → ℕ}
    (hbase : ComputableInPolyTime base enc encUnary) (hT : ComputableInPolyTime T enc encUnary)
    (hb : ComputableInPolyTime b enc encUnary) (hs : ComputableInPolyTime s enc encUnary) :
    ComputableInPolyTime (fun c => Counter.stage (base c) (T c) (b c) (s c))
      enc (encList encGateCode) := by
  simp only [Counter.stage, Counter.level, Counter.below]
  fun_prop

private theorem computableInPolyTime_counterCodes {γ : Type} {enc : γ ↪ List Bool}
    {base T e_base k : γ → ℕ}
    (hbase : ComputableInPolyTime base enc encUnary) (hT : ComputableInPolyTime T enc encUnary)
    (he : ComputableInPolyTime e_base enc encUnary) (hk : ComputableInPolyTime k enc encUnary) :
    ComputableInPolyTime
      (fun c => Counter.codes (base c) (T c) (fun t => e_base c + t) (k c))
      enc (encList encGateCode) := by
  have hstage := computableInPolyTime_counterStage (enc := encPair enc encUnary)
    (base := fun p => base p.1) (T := fun p => T p.1) (b := fun p => e_base p.1 + p.2)
    (s := fun p => p.2)
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  have hflat : ComputableInPolyTime
      (fun c => (List.range (k c)).flatMap fun s => Counter.stage (base c) (T c) (e_base c + s) s)
      enc (encList encGateCode) :=
    ComputableInPolyTime.flatMapWith hstage ComputableInPolyTime.id'
      (ComputableInPolyTime.range.comp hk)
  unfold Counter.codes
  fun_prop

private theorem computableInPolyTime_map_shift {γ : Type} {enc : γ ↪ List Bool}
    {o : γ → ℕ} {gs : γ → List GateCode}
    (ho : ComputableInPolyTime o enc encUnary)
    (hgs : ComputableInPolyTime gs enc (encList encGateCode)) :
    ComputableInPolyTime (fun c => (gs c).map (GateCode.shift (o c)))
      enc (encList encGateCode) := by
  have hstep : ComputableInPolyTime
      (fun p : ℕ × GateCode => GateCode.shift p.1 p.2)
      (encPair encUnary encGateCode) encGateCode := by
    have hshift : (fun p : ℕ × GateCode => GateCode.shift p.1 p.2) =
        fun p => (p.2.1, p.2.2.1 + p.1, p.2.2.2.map (· + p.1)) := rfl
    rw [hshift]
    have hctrl : ComputableInPolyTime
        (fun p : ℕ × GateCode => p.2.2.2.map (· + p.1))
        (encPair encUnary encGateCode) (encList encUnary) :=
      ComputableInPolyTime.mapWith
        (f := fun q : ℕ × ℕ => q.2 + q.1) (by fun_prop)
        (ComputableInPolyTime.fst encUnary encGateCode) (by fun_prop)
    fun_prop
  exact ComputableInPolyTime.mapWith hstep ho hgs

theorem computableInPolyTime_mwWidth {γ : Type} {enc : γ ↪ List Bool}
    (V : UniformVerifierFamily) {n L T : γ → ℕ}
    (hn : ComputableInPolyTime n enc encUnary) (hL : ComputableInPolyTime L enc encUnary)
    (hT : ComputableInPolyTime T enc encUnary) :
    ComputableInPolyTime (fun c => mwWidth V (fun _ => L c) (fun _ => T c) (n c)) enc encUnary := by
  have := V.computableInPolyTime_width
  have := V.computableInPolyTime_witnessLength
  unfold mwWidth
  fun_prop

theorem computableInPolyTime_mwCodes {γ : Type} {enc : γ ↪ List Bool}
    (V : UniformVerifierFamily) {n L T : γ → ℕ}
    (hn : ComputableInPolyTime n enc encUnary) (hL : ComputableInPolyTime L enc encUnary)
    (hT : ComputableInPolyTime T enc encUnary) :
    ComputableInPolyTime (fun c => mwCodes V (fun _ => L c) (fun _ => T c) (n c))
      enc (encList encGateCode) := by
  have := V.computableInPolyTime_width
  have := V.computableInPolyTime_witnessLength
  have := V.computableInPolyTime_gates
  have hcopy := computableInPolyTime_mwCopyXCodes hn (by fun_prop :
    ComputableInPolyTime (fun c => V.width (n c)) enc encUnary)
  have halt := computableInPolyTime_mwAlternatingCodes
    (n := n) (w := fun c => V.witnessLength (n c)) (m := fun c => V.width (n c))
    (x_base := fun c => V.width (n c)) (r_base := fun c => V.width (n c) + n c)
    (s_base := fun c => V.width (n c) + n c + L c) (gs := fun c => V.gates (n c)) (L := L)
    hn (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) hL
  have hmatch := computableInPolyTime_mwMatchCodes
    (r_base := fun c => V.width (n c) + n c)
    (e_base := fun c => V.width (n c) + n c + L c + 2 * (V.width (n c) - V.witnessLength (n c)) + 1)
    (L := L) (by fun_prop) (by fun_prop) hL
  have he_base : ComputableInPolyTime
      (fun c => V.width (n c) + n c + L c + 2 * (V.width (n c) - V.witnessLength (n c)) + 1)
      enc encUnary := by fun_prop
  have hc_base : ComputableInPolyTime
      (fun c => V.width (n c) + n c + L c + 2 * (V.width (n c) - V.witnessLength (n c)) + 1 + L c)
      enc encUnary := by fun_prop
  have hcnt := computableInPolyTime_counterCodes hc_base
    (by fun_prop : ComputableInPolyTime (fun c => T c + 1) enc encUnary) he_base hL
  have hsw : ComputableInPolyTime (fun c =>
      swapCodes (Counter.level
        (V.width (n c) + n c + L c + 2 * (V.width (n c) - V.witnessLength (n c)) + 1 + L c)
        (T c + 1) (L c) (T c)))
      enc (encList encGateCode) := by
    unfold swapCodes swapWireCodes Counter.level
    fun_prop
  have h12 := (ComputableInPolyTime.listAppend encGateCode).comp (hcopy.prod halt)
  have h123 := (ComputableInPolyTime.listAppend encGateCode).comp (h12.prod hmatch)
  have h1234 := (ComputableInPolyTime.listAppend encGateCode).comp (h123.prod hcnt)
  exact (ComputableInPolyTime.listAppend encGateCode).comp (h1234.prod hsw)

/-- **Witness-preserving Marriott–Watrous strong amplification** (`[Marriott, Watrous, 2005]`,
Theorem 3.3): runs `L(n)` alternating coherent measurements of `Π_acc` and `Π₀`, counts agreements,
and accepts iff more than `T(n)` agreements occur. Preserves `witnessLength` identically. -/
@[expose] def strongAmplify (V : UniformVerifierFamily) (L T : ℕ → ℕ)
    (hL : ComputableInPolyTime L encUnary encUnary)
    (hT : ComputableInPolyTime T encUnary encUnary) : UniformVerifierFamily where
  width := mwWidth V L T
  witnessLength := V.witnessLength
  gates := mwCodes V L T
  computableInPolyTime_width :=
    computableInPolyTime_mwWidth V ComputableInPolyTime.id' hL hT
  computableInPolyTime_witnessLength := V.computableInPolyTime_witnessLength
  computableInPolyTime_gates :=
    computableInPolyTime_mwCodes V ComputableInPolyTime.id' hL hT
  le_width n := by
    have := V.le_width n; dsimp only [mwWidth]; omega
  width_pos n := by
    have := V.width_pos n; dsimp only [mwWidth]; omega
  add_witnessLength_le n := by
    have := V.add_witnessLength_le n; dsimp only [mwWidth]; omega
  wellFormed n g hg := by
    have hnm := V.add_witnessLength_le n
    have hm0 := V.width_pos n
    let m := V.width n
    let w := V.witnessLength n
    let e_base := m + n + L n + 2 * (m - w) + 1
    let c_base := e_base + L n
    let N := mwWidth V L T n
    have hN_eq : N = c_base + 1 + (L n + 1) * (T n + 1) := by
      dsimp only [N, mwWidth, c_base, e_base]; omega
    unfold mwCodes at hg
    rcases List.mem_append.mp hg with hg | hg
    · rcases List.mem_append.mp hg with hg | hg
      · rcases List.mem_append.mp hg with hg | hg
        · rcases List.mem_append.mp hg with hg | hg
          · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
            have hi := List.mem_range.mp hi
            refine ⟨by simp, ?_, ?_⟩ <;> simp <;> omega
          · exact wellFormed_mwAlternatingCodes (V.wellFormed n) hm0 hnm (le_refl m)
              (le_refl _) (le_refl _) (by omega) g hg
        · exact (isClassical_mwMatchCodes (by omega) (by omega) g hg).2
      · exact (Counter.isClassical_codes (N := N) (fun s hs => by omega) (by omega) g hg).2
    · have hans_lt : Counter.level c_base (T n + 1) (L n) (T n) < N := by
        unfold Counter.level
        have : L n * (T n + 1) + T n < (L n + 1) * (T n + 1) := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        omega
      have hans_pos : 0 < Counter.level c_base (T n + 1) (L n) (T n) := by
        unfold Counter.level; omega
      exact (isClassical_swapCodes hans_pos hans_lt g hg).2

/-- Shared inner-product identity for any classical post-processing circuit appended after
`mwCopyXCodes ++ mwAlternatingCodes`. -/
private theorem inner_mw_postCodes (V : UniformVerifierFamily) (x : List Bool) (L N : ℕ)
    (hN : V.width x.length + x.length + L +
      2 * (V.width x.length - V.witnessLength x.length) + 1 ≤ N)
    (postCodes : List GateCode) (hcl_post : IsClassical N postCodes)
    (pred : (Fin L → Bool) → Prop) [DecidablePred pred]
    (hpost_acc : ∀ y : Fin N → Bool,
      let baseX : Fin N → Bool := fun q =>
        if V.width x.length ≤ (q : ℕ) ∧ (q : ℕ) < V.width x.length + x.length then
          x.getD (q - V.width x.length) false
        else false
      AgreeOff (blockEmb 0 (by omega : 0 + V.width x.length ≤ N)) y
        (glue (blockEmb (V.width x.length + x.length)
            (by omega : V.width x.length + x.length + L ≤ N))
          (y ∘ blockEmb (V.width x.length + x.length)
            (by omega : V.width x.length + x.length + L ≤ N)) baseX) →
      (classicalRun postCodes y ∈ accepting N ↔
        pred (y ∘ blockEmb (V.width x.length + x.length)
          (by omega : V.width x.length + x.length + L ≤ N))))
    (ψk ψi : Qubits (V.witnessLength x.length)) :
    let gs := mwCopyXCodes x.length (V.width x.length) ++
      mwAlternatingCodes x.length (V.witnessLength x.length) (V.width x.length)
        (V.width x.length) (V.width x.length + x.length) (V.width x.length + x.length + L)
        (V.gates x.length) L ++ postCodes
    let emb := embedState
      (blockEmb x.length (by
        have := V.add_witnessLength_le x.length
        omega : x.length + V.witnessLength x.length ≤ N))
      (inputState N x)
    inner ℂ (restrictOutcomes (accepting N) (Circuit.eval (Circuit.ofCodes N gs) (emb ψk)))
      (restrictOutcomes (accepting N) (Circuit.eval (Circuit.ofCodes N gs) (emb ψi))) =
    ∑ b ∈ (Finset.univ : Finset (Fin L → Bool)).filter pred,
      inner ℂ (mwBranch V x L b ψk) (mwBranch V x L b ψi) := by
  dsimp only
  let n := x.length
  let m := V.width n
  let w := V.witnessLength n
  let r_base := m + n
  have hN' : m + n + L + 2 * (m - w) + 1 ≤ N := hN
  have hnm : n + w ≤ m := V.add_witnessLength_le n
  let baseX : Fin N → Bool := fun q =>
    if m ≤ (q : ℕ) ∧ (q : ℕ) < m + n then x.getD (q - m) false else false
  let Φ : Qubits w → Qubits N := fun ψ =>
    ∑ b : Fin L → Bool,
      embedState (blockEmb 0 (by omega : 0 + m ≤ N))
        (glue (blockEmb r_base (by omega : r_base + L ≤ N)) b baseX)
        (mwBranch V x L b ψ)
  have hrun (ψ : Qubits w) :
      Circuit.eval (Circuit.ofCodes N (mwCopyXCodes n m ++
        mwAlternatingCodes n w m m r_base (r_base + L) (V.gates n) L ++ postCodes))
        (embedState (blockEmb n (by omega : n + w ≤ N)) (inputState N x) ψ) =
      Circuit.eval (Circuit.ofCodes N postCodes) (Φ ψ) := by
    rw [Circuit.ofCodes_append, Circuit.eval_append]
    congr 1
    exact eval_mwCopy_alternating V x L N hN ψ
  rw [inner_restrictOutcomes, hrun ψk, hrun ψi]
  simp_rw [Circuit.eval_ofCodes_apply hcl_post]
  have hbij :
      ∑ y ∈ accepting N,
        star ((Φ ψk).ofLp (classicalUnrun postCodes y)) *
          (Φ ψi).ofLp (classicalUnrun postCodes y) =
      ∑ y : Fin N → Bool,
        if classicalRun postCodes y ∈ accepting N then
          star ((Φ ψk).ofLp y) * (Φ ψi).ofLp y else 0 := by
    rw [← Finset.univ_inter (accepting N), ← Finset.sum_ite_mem Finset.univ (accepting N)]
    let ePost : (Fin N → Bool) ≃ (Fin N → Bool) :=
      ⟨classicalRun postCodes, classicalUnrun postCodes,
        classicalUnrun_classicalRun hcl_post, classicalRun_classicalUnrun hcl_post⟩
    symm
    refine Fintype.sum_equiv ePost _ _ fun y => ?_
    simp only [Finset.mem_inter, Finset.mem_univ, true_and, ePost, Equiv.coe_fn_mk,
      classicalUnrun_classicalRun hcl_post]
  rw [hbij]
  have hdisj_emb : ∀ (j : Fin m) (t : Fin L),
      blockEmb 0 (by omega : 0 + m ≤ N) j ≠ blockEmb r_base (by omega : r_base + L ≤ N) t := by
    intro j t hj
    have := congrArg Fin.val hj
    simp only [blockEmb_apply_val] at this
    omega
  have hΦ_apply (ψ : Qubits w) (y : Fin N → Bool) :
      (Φ ψ).ofLp y =
      if AgreeOff (blockEmb 0 (by omega : 0 + m ≤ N)) y
          (glue (blockEmb r_base (by omega : r_base + L ≤ N))
            (y ∘ blockEmb r_base (by omega : r_base + L ≤ N)) baseX) then
        (mwBranch V x L (y ∘ blockEmb r_base (by omega : r_base + L ≤ N)) ψ).ofLp
          (y ∘ blockEmb 0 (by omega : 0 + m ≤ N))
      else 0 := by
    dsimp only [Φ]
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    simp_rw [embedState_apply]
    rw [Finset.sum_eq_single (y ∘ blockEmb r_base (by omega : r_base + L ≤ N))]
    · intro b _ hb
      refine ite_eq_right fun hagree => hb ?_
      funext t
      have h := hagree (blockEmb r_base (by omega : r_base + L ≤ N) t) (fun j => hdisj_emb j t)
      simpa [glue_apply_emb] using h.symm
    · intro h; exact absurd (Finset.mem_univ _) h
  have hterm (y : Fin N → Bool) :
      (if classicalRun postCodes y ∈ accepting N then
        star ((Φ ψk).ofLp y) * (Φ ψi).ofLp y else 0) =
      ∑ b : Fin L → Bool,
        if AgreeOff (blockEmb 0 (by omega : 0 + m ≤ N)) y
            (glue (blockEmb r_base (by omega : r_base + L ≤ N)) b baseX) then
          if pred b then
            star ((mwBranch V x L b ψk).ofLp (y ∘ blockEmb 0 (by omega : 0 + m ≤ N))) *
              (mwBranch V x L b ψi).ofLp (y ∘ blockEmb 0 (by omega : 0 + m ≤ N))
          else 0
        else 0 := by
    rw [Finset.sum_eq_single (y ∘ blockEmb r_base (by omega : r_base + L ≤ N))]
    · by_cases hy : AgreeOff (blockEmb 0 (by omega : 0 + m ≤ N)) y
          (glue (blockEmb r_base (by omega : r_base + L ≤ N))
            (y ∘ blockEmb r_base (by omega : r_base + L ≤ N)) baseX)
      · rw [ite_eq_left hy]
        exact if_congr (hpost_acc y hy) (by simp [hΦ_apply, hy]) rfl
      · rw [ite_eq_right hy]
        split_ifs
        · simp [hΦ_apply, hy]
        · rfl
    · intro b _ hb
      refine ite_eq_right fun hagree => hb ?_
      funext t
      have h := hagree (blockEmb r_base (by omega : r_base + L ≤ N) t) (fun j => hdisj_emb j t)
      simpa [glue_apply_emb] using h.symm
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hterm]
  rw [Finset.sum_comm, Finset.sum_filter]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [sum_agreeOff_comp (F := fun u =>
    if pred b then star ((mwBranch V x L b ψk).ofLp u) * (mwBranch V x L b ψi).ofLp u else 0)]
  split_ifs
  · rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Pi.star_apply, mul_comm]
  · simp

/-- Shared eigenvector conclusion from `inner_mw_postCodes`. -/
private theorem acceptOp_eigenvector_of_mwInner (V : UniformVerifierFamily) (x : List Bool)
    (L : ℕ) (pred : (Fin L → Bool) → Prop) [DecidablePred pred]
    (A : Qubits (V.witnessLength x.length) →ₗ[ℂ] Qubits (V.witnessLength x.length))
    (hinner : ∀ ψk ψi,
      inner ℂ ψk (A ψi) =
        ∑ b ∈ (Finset.univ : Finset (Fin L → Bool)).filter pred,
          inner ℂ (mwBranch V x L b ψk) (mwBranch V x L b ψi))
    (i : Fin (Module.finrank ℂ (Qubits (V.witnessLength x.length)))) :
    let hS := (V.isPositive_acceptOp x).isSymmetric
    let lam := hS.eigenvalues rfl i
    A (hS.eigenvectorBasis rfl i) =
      ((∑ b ∈ (Finset.univ : Finset (Fin L → Bool)).filter pred,
          lam ^ mwMatchCount L b * (1 - lam) ^ (L - mwMatchCount L b) : ℝ) : ℂ) •
        hS.eigenvectorBasis rfl i := by
  dsimp only
  let hS := (V.isPositive_acceptOp x).isSymmetric
  refine ext_inner_left ℂ fun φ => ?_
  rw [← (hS.eigenvectorBasis rfl).sum_repr' φ, sum_inner, sum_inner]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [inner_smul_left, inner_smul_left]
  congr 1
  rw [hinner]
  by_cases hki : k = i
  · subst hki
    have hinner_self : ∀ b : Fin L → Bool,
        inner ℂ (mwBranch V x L b (hS.eigenvectorBasis rfl k))
          (mwBranch V x L b (hS.eigenvectorBasis rfl k)) =
        ((hS.eigenvalues rfl k ^ mwMatchCount L b *
          (1 - hS.eigenvalues rfl k) ^ (L - mwMatchCount L b) : ℝ) : ℂ) := by
      intro b
      rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow,
        norm_sq_mwBranch_eigenvector V x (hS.eigenvectorBasis rfl k)
          ((hS.eigenvectorBasis rfl).norm_eq_one k) (hS.apply_eigenvectorBasis rfl k) L b]
      rfl
    simp_rw [hinner_self]
    rw [← Complex.ofReal_sum, inner_smul_right, inner_self_eq_norm_sq_to_K,
      (hS.eigenvectorBasis rfl).norm_eq_one k, RCLike.ofReal_one, one_pow, mul_one]
  · have horth : inner ℂ (hS.eigenvectorBasis rfl k) (hS.eigenvectorBasis rfl i) = 0 :=
      (hS.eigenvectorBasis rfl).orthonormal.2 hki
    rw [inner_smul_right, horth, mul_zero]
    refine Finset.sum_eq_zero fun b _ =>
      inner_mwBranch_eigenvector_of_orth V x (hS.eigenvectorBasis rfl k)
        (hS.eigenvectorBasis rfl i) (hS.apply_eigenvectorBasis rfl k)
        (hS.apply_eigenvectorBasis rfl i) horth L b

/-- **Main spectral theorem for `strongAmplify`**: `(strongAmplify V L T hL hT).acceptOp x` has
the EXACT same orthonormal eigenbasis as `V.acceptOp x`, with eigenvalue
`∑_{j > T(|x|)} C(L(|x|), j) λ_i^j (1 - λ_i)^{L(|x|) - j}` on eigenvector `ψ_i`. -/
theorem strongAmplify_acceptOp_eigenvector (V : UniformVerifierFamily) (L T : ℕ → ℕ)
    (hL : ComputableInPolyTime L encUnary encUnary)
    (hT : ComputableInPolyTime T encUnary encUnary) (x : List Bool)
    (i : Fin (Module.finrank ℂ (Qubits (V.witnessLength x.length)))) :
    let hS := (V.isPositive_acceptOp x).isSymmetric
    let lam := hS.eigenvalues rfl i
    (strongAmplify V L T hL hT).acceptOp x (hS.eigenvectorBasis rfl i) =
      ((∑ j ∈ (Finset.range (L x.length + 1)).filter (fun j : ℕ => T x.length < j),
          ((L x.length).choose j : ℝ) * lam ^ j * (1 - lam) ^ (L x.length - j) : ℝ) : ℂ) •
        hS.eigenvectorBasis rfl i := by
  dsimp only
  let n := x.length
  let m := V.width n
  let w := V.witnessLength n
  let Ln := L n
  let Tn := T n
  let r_base := m + n
  let e_base := m + n + Ln + 2 * (m - w) + 1
  let c_base := e_base + Ln
  let N := mwWidth V L T n
  have hnm : n + w ≤ m := V.add_witnessLength_le n
  have hm0 : 0 < m := V.width_pos n
  have hN_eq : N = c_base + 1 + (Ln + 1) * (Tn + 1) := by
    dsimp only [N, mwWidth, c_base, e_base, Ln, Tn]; omega
  let postCodes := mwMatchCodes r_base e_base Ln ++
      Counter.codes c_base (Tn + 1) (fun t => e_base + t) Ln ++
      swapCodes (Counter.level c_base (Tn + 1) Ln Tn)
  have hans_lt : Counter.level c_base (Tn + 1) Ln Tn < N := by
    unfold Counter.level
    have : Ln * (Tn + 1) + Tn < (Ln + 1) * (Tn + 1) := by rw [Nat.add_mul, Nat.one_mul]; omega
    omega
  have hans_pos : 0 < Counter.level c_base (Tn + 1) Ln Tn := by unfold Counter.level; omega
  have hcl_post : IsClassical N postCodes :=
    IsClassical.append.mpr ⟨IsClassical.append.mpr
      ⟨isClassical_mwMatchCodes (by omega) (by omega),
       Counter.isClassical_codes (fun s hs => by omega) (by omega)⟩,
      isClassical_swapCodes hans_pos hans_lt⟩
  have hpost_acc : ∀ y : Fin N → Bool,
      let baseX : Fin N → Bool := fun q =>
        if m ≤ (q : ℕ) ∧ (q : ℕ) < m + n then x.getD (q - m) false else false
      AgreeOff (blockEmb 0 (by omega : 0 + m ≤ N)) y
        (glue (blockEmb (m + n) (by omega : m + n + Ln ≤ N))
          (y ∘ blockEmb (m + n) (by omega : m + n + Ln ≤ N)) baseX) →
      (classicalRun postCodes y ∈ accepting N ↔
        Tn < mwMatchCount Ln (y ∘ blockEmb (m + n) (by omega : m + n + Ln ≤ N))) := by
    intro y baseX hy
    have he0 : ∀ t < Ln, readBit y (e_base + t) = false := by
      intro t ht
      rw [readBit_of_lt _ (by omega)]
      have hnot : ∀ j : Fin m, blockEmb 0 (by omega : 0 + m ≤ N) j ≠ ⟨e_base + t, by omega⟩ := by
        intro j hj; have := congrArg Fin.val hj; simp only [blockEmb_apply_val] at this; omega
      rw [hy _ hnot, glue_blockEmb_apply, dite_eq_right (by dsimp only [e_base]; omega)]
      simp only [baseX]
      rw [ite_eq_right (by dsimp only [e_base]; omega)]
    have hc0 : ∀ p, c_base ≤ p → readBit y p = false := by
      intro p hp
      by_cases hpN : p < N
      · rw [readBit_of_lt _ hpN]
        have hnot : ∀ j : Fin m, blockEmb 0 (by omega : 0 + m ≤ N) j ≠ ⟨p, hpN⟩ := by
          intro j hj; have := congrArg Fin.val hj; simp only [blockEmb_apply_val] at this; omega
        have hp_hi : m + n + Ln ≤ p := by dsimp only [c_base, e_base] at hp; omega
        rw [hy _ hnot, glue_blockEmb_apply, dite_eq_right (by simp only; omega)]
        simp only [baseX]
        rw [ite_eq_right (by omega)]
      · exact readBit_of_le _ (not_lt.mp hpN)
    obtain ⟨_, hmatch_hi, hmatch_bits⟩ :=
      readBit_classicalRun_mwMatchCodes (by omega : r_base + Ln ≤ e_base) (by omega) y he0
    set ym := classicalRun (mwMatchCodes r_base e_base Ln) y
    have hcnt_zero : ∀ p, c_base ≤ p → readBit ym p = false := fun p hp => by
      rw [hmatch_hi p (by omega), hc0 p hp]
    obtain ⟨_, hcnt_bits⟩ := Counter.readBit_classicalRun_codes (N := N)
      (base := c_base) (T := Tn + 1) (k := Ln) (src := fun t => e_base + t)
      (fun s hs => by omega) (by omega) ym hcnt_zero
    rw [mem_accepting (by omega : 0 < N),
      ← readBit_fin (classicalRun postCodes y) ⟨0, by omega⟩]
    simp only [postCodes, classicalRun_append]
    rw [readBit_classicalRun_swapCodes hans_pos hans_lt, hcnt_bits Tn (by omega),
      decide_eq_true_eq]
    have hcnt_eq : Counter.count ym (fun t => e_base + t) Ln =
        mwMatchCount Ln (y ∘ blockEmb r_base (by omega : r_base + Ln ≤ N)) := by
      by_cases hLn0 : Ln = 0
      · rw [mwMatchCount_eq_card]; simp [hLn0, Counter.count]
      unfold Counter.count
      rw [mwMatchCount_eq_card]
      refine Finset.card_nbij' (fun t => if h : t < Ln then ⟨t, h⟩ else ⟨0, by omega⟩)
        (fun t => (t : ℕ)) ?_ ?_ ?_ ?_
      · intro t ht
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, Finset.mem_univ,
          true_and] at ht ⊢
        rw [dite_eq_left ht.1]
        have hbit := hmatch_bits ⟨t, ht.1⟩
        have hfun : (fun j : Fin Ln => readBit y (r_base + (j : ℕ))) =
            (y ∘ blockEmb r_base (by omega : r_base + Ln ≤ N)) := by
          funext j; rw [readBit_of_lt _ (by omega), Function.comp_apply]
          congr 1; ext; simp only [blockEmb_apply_val]; omega
        rw [hfun] at hbit
        exact hbit.symm.trans ht.2
      · intro t ht
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_range] at ht ⊢
        refine ⟨t.2, ?_⟩
        have hbit := hmatch_bits t
        have hfun : (fun j : Fin Ln => readBit y (r_base + (j : ℕ))) =
            (y ∘ blockEmb r_base (by omega : r_base + Ln ≤ N)) := by
          funext j; rw [readBit_of_lt _ (by omega), Function.comp_apply]
          congr 1; ext; simp only [blockEmb_apply_val]; omega
        rw [hfun] at hbit
        exact hbit.trans ht
      · intro t ht
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ht
        dsimp only
        rw [dite_eq_left ht.1]
      · intro t _; ext; simp [t.2]
    exact Eq.to_iff (congrArg (Tn < ·) hcnt_eq)
  have hinner : ∀ ψk ψi,
      inner ℂ ψk ((strongAmplify V L T hL hT).acceptOp x ψi) =
        ∑ b ∈ (Finset.univ : Finset (Fin Ln → Bool)).filter (fun b => Tn < mwMatchCount Ln b),
          inner ℂ (mwBranch V x Ln b ψk) (mwBranch V x Ln b ψi) := by
    intro ψk ψi
    rw [acceptOp_eq_adjoint_comp_acceptMap, LinearMap.comp_apply, LinearMap.adjoint_inner_right,
      acceptMap_eq, acceptMap_eq]
    have hsplit : (strongAmplify V L T hL hT).gates n =
        mwCopyXCodes n m ++ mwAlternatingCodes n w m m (m + n) (m + n + Ln) (V.gates n) Ln ++
          postCodes := by
      simp only [strongAmplify, mwCodes, postCodes, List.append_assoc, m, w, Ln, Tn, r_base,
        e_base, c_base]
    change inner ℂ
        (restrictOutcomes (accepting N)
          (Circuit.eval (Circuit.ofCodes N ((strongAmplify V L T hL hT).gates n))
            (embedState (blockEmb n (by omega : n + w ≤ N)) (inputState N x) ψk)))
        (restrictOutcomes (accepting N)
          (Circuit.eval (Circuit.ofCodes N ((strongAmplify V L T hL hT).gates n))
            (embedState (blockEmb n (by omega : n + w ≤ N)) (inputState N x) ψi))) = _
    rw [hsplit]
    exact inner_mw_postCodes V x Ln N
      (by dsimp only [N, mwWidth, c_base, e_base, m, w, Ln, Tn, n]; omega) postCodes hcl_post
      (fun b => Tn < mwMatchCount Ln b) hpost_acc ψk ψi
  exact (acceptOp_eigenvector_of_mwInner V x Ln (fun b => Tn < mwMatchCount Ln b)
    ((strongAmplify V L T hL hT).acceptOp x) hinner i).trans (by
      rw [sum_mwMatchCount_gt_eq_binomial_tail])

/-- **Hoeffding lower bound on `strongAmplify` eigenvalues**: if `T ≤ L (λ - δ)` with `0 ≤ δ`,
the amplified eigenvalue is at least `1 - exp (-2 L δ^2)`. -/
theorem strongAmplify_eigenvalue_ge {L T : ℕ} {lam δ : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (hδ : 0 ≤ δ) (hTL : (T : ℝ) ≤ (L : ℝ) * (lam - δ)) :
    1 - Real.exp (-2 * (L : ℝ) * δ ^ 2) ≤
      ∑ j ∈ (Finset.range (L + 1)).filter (fun j : ℕ => T < j),
        (L.choose j : ℝ) * lam ^ j * (1 - lam) ^ (L - j) := by
  have hbad :
      ∑ j ∈ (Finset.range (L + 1)).filter (fun j : ℕ => ¬ T < j),
        (L.choose j : ℝ) * lam ^ j * (1 - lam) ^ (L - j) ≤
      Real.exp (-2 * (L : ℝ) * δ ^ 2) := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_)
      fun _ _ _ => by positivity).trans
      ((sum_filter_le_mul_sub_choose_mul_pow_le L h0 h1
        (mul_nonneg (Nat.cast_nonneg L) hδ)).trans_eq ?_)
    · simp only [Finset.mem_filter, Finset.mem_range, not_lt] at hj ⊢
      refine ⟨hj.1, ?_⟩
      have hjT : (j : ℝ) ≤ (T : ℝ) := by exact_mod_cast hj.2
      nlinarith
    · by_cases hL0 : (L : ℝ) = 0
      · simp [hL0]
      · exact congrArg Real.exp (by field_simp [hL0])
  have htot := Finset.sum_filter_add_sum_filter_not (Finset.range (L + 1)) (fun j : ℕ => T < j)
    (fun j => (L.choose j : ℝ) * lam ^ j * (1 - lam) ^ (L - j))
  rw [sum_choose_mul_pow_eq_one] at htot
  linarith

/-- **Hoeffding upper bound on `strongAmplify` eigenvalues**: if `L (λ + δ) ≤ T + 1` with `0 ≤ δ`,
the amplified eigenvalue is at most `exp (-2 L δ^2)`. -/
theorem strongAmplify_eigenvalue_le {L T : ℕ} {lam δ : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1)
    (hδ : 0 ≤ δ) (hLT : (L : ℝ) * (lam + δ) ≤ (T : ℝ) + 1) :
    ∑ j ∈ (Finset.range (L + 1)).filter (fun j : ℕ => T < j),
        (L.choose j : ℝ) * lam ^ j * (1 - lam) ^ (L - j) ≤
      Real.exp (-2 * (L : ℝ) * δ ^ 2) := by
  refine (Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_)
    fun _ _ _ => by positivity).trans
    ((sum_filter_le_sub_choose_mul_pow_le L h0 h1
      (mul_nonneg (Nat.cast_nonneg L) hδ)).trans_eq ?_)
  · simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
    refine ⟨hj.1, ?_⟩
    have hjT : (T : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hj.2
    nlinarith
  · by_cases hL0 : (L : ℝ) = 0
    · simp [hL0]
    · exact congrArg Real.exp (by field_simp [hL0])

/-- **Eigenvalue count containment for `strongAmplify`**: if `L(n)` and `T(n)` separate `s(n)` from
`c(n)` with error `η`, then `N_{≥ c}(V) ≤ N_{≥ 1 - η}(V')` and `N_{≥ η}(V') ≤ N_{≥ s}(V)`. -/
theorem countEigenvaluesGe_strongAmplify_bounds (V : UniformVerifierFamily) (L T : ℕ → ℕ)
    (hL : ComputableInPolyTime L encUnary encUnary)
    (hT : ComputableInPolyTime T encUnary encUnary) (x : List Bool)
    {c s δ : ℝ} (hδ : 0 ≤ δ)
    (hTc : (T x.length : ℝ) ≤ (L x.length : ℝ) * (c - δ))
    (hTs : (L x.length : ℝ) * (s + δ) ≤ (T x.length : ℝ) + 1)
    {η : ℝ} (hη : Real.exp (-2 * (L x.length : ℝ) * δ ^ 2) < η) :
    countEigenvaluesGe (V.acceptOp x) (V.isPositive_acceptOp x).isSymmetric c ≤
      countEigenvaluesGe ((strongAmplify V L T hL hT).acceptOp x)
        ((strongAmplify V L T hL hT).isPositive_acceptOp x).isSymmetric (1 - η) ∧
    countEigenvaluesGe ((strongAmplify V L T hL hT).acceptOp x)
      ((strongAmplify V L T hL hT).isPositive_acceptOp x).isSymmetric η ≤
      countEigenvaluesGe (V.acceptOp x) (V.isPositive_acceptOp x).isSymmetric s := by
  let hS := (V.isPositive_acceptOp x).isSymmetric
  let hS' := ((strongAmplify V L T hL hT).isPositive_acceptOp x).isSymmetric
  let f : ℝ → ℝ := fun lam =>
    ∑ j ∈ (Finset.range (L x.length + 1)).filter (fun j : ℕ => T x.length < j),
      ((L x.length).choose j : ℝ) * lam ^ j * (1 - lam) ^ (L x.length - j)
  have hmap : ∀ i, (strongAmplify V L T hL hT).acceptOp x (hS.eigenvectorBasis rfl i) =
      (f (hS.eigenvalues rfl i) : ℂ) • hS.eigenvectorBasis rfl i :=
    strongAmplify_acceptOp_eigenvector V L T hL hT x
  have heig_bounds (i : Fin (Module.finrank ℂ (Qubits (V.witnessLength x.length)))) :
      0 ≤ hS.eigenvalues rfl i ∧ hS.eigenvalues rfl i ≤ 1 := by
    refine ⟨(V.isPositive_acceptOp x).nonneg_eigenvalues rfl i, ?_⟩
    rw [hS.eigenvalues_eq_re_inner rfl i, V.re_inner_acceptOp]
    have hle := V.acceptProb_le x (hS.eigenvectorBasis rfl i)
    rwa [(hS.eigenvectorBasis rfl).norm_eq_one i, one_pow] at hle
  have hcnt1 :
      countEigenvaluesGe ((strongAmplify V L T hL hT).acceptOp x) hS' (1 - η) =
        ((Finset.univ : Finset (Fin (Module.finrank ℂ (Qubits (V.witnessLength x.length))))).filter
          fun i => 1 - η ≤ f (hS.eigenvalues rfl i)).card :=
    countEigenvaluesGe_of_same_eigenbasis (V.acceptOp x) ((strongAmplify V L T hL hT).acceptOp x)
      hS hS' f hmap (1 - η)
  have hcnt2 :
      countEigenvaluesGe ((strongAmplify V L T hL hT).acceptOp x) hS' η =
        ((Finset.univ : Finset (Fin (Module.finrank ℂ (Qubits (V.witnessLength x.length))))).filter
          fun i => η ≤ f (hS.eigenvalues rfl i)).card :=
    countEigenvaluesGe_of_same_eigenbasis (V.acceptOp x) ((strongAmplify V L T hL hT).acceptOp x)
      hS hS' f hmap η
  rw [hcnt1, hcnt2, countEigenvaluesGe_eq_card, countEigenvaluesGe_eq_card]
  refine ⟨Finset.card_le_card fun i hi => ?_, Finset.card_le_card fun i hi => ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    obtain ⟨h0, h1⟩ := heig_bounds i
    have hge := strongAmplify_eigenvalue_ge (L := L x.length) (T := T x.length) h0 h1 hδ
      (by nlinarith)
    linarith
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    by_contra hlt
    push Not at hlt
    obtain ⟨h0, h1⟩ := heig_bounds i
    have hle := strongAmplify_eigenvalue_le (L := L x.length) (T := T x.length) h0 h1 hδ
      (by nlinarith)
    linarith

/-! ### Part 4: Input-dependent classical post-processing for Lemma 1 -/

/-- Uniform witness-preserving Marriott–Watrous verifier with arbitrary polynomial-time
input-dependent classical post-processing `dec : List Bool → Bool` applied to `x ++ List.ofFn b`.
Its `witnessLength` is definitionally `V.witnessLength`. -/
@[expose] noncomputable def strongAmplifyPostproc (V : UniformVerifierFamily) (L : ℕ → ℕ)
    (hL : ComputableInPolyTime L encUnary encUnary)
    (dec : List Bool → Bool) (hdec : ComputableInPolyTime dec encBits encBool) :
    UniformVerifierFamily :=
  let circuits := Classical.choose (CircuitValue.exists_uniformCircuits hdec)
  let B : ℕ → List (Circuits.Boolean.Op × List ℕ) × List ℕ := fun n => (circuits (n + L n)).code
  let m := V.width
  let w := V.witnessLength
  let c_base : ℕ → ℕ := fun n => m n + n + L n + 2 * (m n - w n) + 1
  let copyIn : ℕ → List GateCode := fun n =>
    (List.range (n + L n)).map fun j => (false, c_base n + j, [m n + j])
  { width := fun n => c_base n + (n + L n) + (B n).1.length + 1
    witnessLength := V.witnessLength
    gates := fun n =>
      mwCopyXCodes n (m n) ++
        mwAlternatingCodes n (w n) (m n) (m n) (m n + n) (m n + n + L n) (V.gates n) (L n) ++
        copyIn n ++
        (Reversible.circuitCodes (n + L n) (B n)).map (GateCode.shift (c_base n)) ++
        swapCodes (c_base n)
    computableInPolyTime_width := by
      have hcode := (Classical.choose_spec (CircuitValue.exists_uniformCircuits hdec)).1
      have hB : ComputableInPolyTime B encUnary Circuits.Boolean.encCode :=
        hcode.comp (by fun_prop : ComputableInPolyTime (fun n => n + L n) encUnary encUnary)
      have := V.computableInPolyTime_width
      have := V.computableInPolyTime_witnessLength
      dsimp only [c_base, m, w]
      fun_prop
    computableInPolyTime_witnessLength := V.computableInPolyTime_witnessLength
    computableInPolyTime_gates := by
      have hcode := (Classical.choose_spec (CircuitValue.exists_uniformCircuits hdec)).1
      have hB : ComputableInPolyTime B encUnary Circuits.Boolean.encCode :=
        hcode.comp (by fun_prop : ComputableInPolyTime (fun n => n + L n) encUnary encUnary)
      have := V.computableInPolyTime_width
      have := V.computableInPolyTime_witnessLength
      have := V.computableInPolyTime_gates
      have hcb : ComputableInPolyTime c_base encUnary encUnary := by
        dsimp only [c_base, m, w]; fun_prop
      have h1 := computableInPolyTime_mwCopyXCodes ComputableInPolyTime.id'
        V.computableInPolyTime_width
      have h2 := computableInPolyTime_mwAlternatingCodes
        (n := id) (w := V.witnessLength) (m := V.width) (x_base := V.width)
        (r_base := fun n => V.width n + n) (s_base := fun n => V.width n + n + L n)
        (gs := V.gates) (L := L)
        ComputableInPolyTime.id' V.computableInPolyTime_witnessLength
        V.computableInPolyTime_width V.computableInPolyTime_width
        (by fun_prop) (by fun_prop) V.computableInPolyTime_gates hL
      have h3 : ComputableInPolyTime copyIn encUnary (encList encGateCode) := by
        dsimp only [copyIn, m]; fun_prop
      have hrev := Reversible.computableInPolyTime_circuitCodes (enc := encUnary)
        (n := fun n => n + L n) (code := B) (by fun_prop) hB
      have h4 := computableInPolyTime_map_shift hcb hrev
      have h5 : ComputableInPolyTime (fun n => swapCodes (c_base n))
          encUnary (encList encGateCode) := by
        unfold swapCodes swapWireCodes; fun_prop
      fun_prop
    le_width := fun n => by have := V.le_width n; dsimp only [c_base, m]; omega
    width_pos := fun n => by have := V.width_pos n; dsimp only [c_base, m]; omega
    add_witnessLength_le := fun n => by
      have := V.add_witnessLength_le n; dsimp only [c_base, m, w]; omega
    wellFormed := fun n g hg => by
      have hnm := V.add_witnessLength_le n
      have hm0 := V.width_pos n
      rcases List.mem_append.mp hg with hg | hg
      · rcases List.mem_append.mp hg with hg | hg
        · rcases List.mem_append.mp hg with hg | hg
          · rcases List.mem_append.mp hg with hg | hg
            · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
              have hi := List.mem_range.mp hi
              refine ⟨by simp, ?_, ?_⟩
              · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
                  List.nodup_nil, not_false_eq_true, and_true]
                dsimp only [c_base, m, w]; omega
              · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
                dsimp only [c_base, m, w]; omega
            · exact wellFormed_mwAlternatingCodes (V.wellFormed n) hm0 hnm (le_refl _)
                (le_refl _) (le_refl _) (by dsimp only [c_base, m, w]; omega) g hg
          · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
            have hj := List.mem_range.mp hj
            refine ⟨by simp, ?_, ?_⟩
            · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
                List.nodup_nil, not_false_eq_true, and_true]
              dsimp only [c_base, m, w]; omega
            · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
              dsimp only [c_base, m, w]; omega
        · obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
          have hwf' := (Reversible.isClassical_circuitCodes (n + L n) (B n) g' hg').2
          exact hwf'.shift (by dsimp only [c_base, m, w]; omega)
      · exact (isClassical_swapCodes (by dsimp only [c_base, m, w]; omega)
          (by dsimp only [c_base, m, w]; omega) g hg).2 }

/-- Exact eigenbasis preservation and eigenvalue formula for `strongAmplifyPostproc`. -/
theorem strongAmplifyPostproc_acceptOp_eigenvector (V : UniformVerifierFamily) (L : ℕ → ℕ)
    (hL : ComputableInPolyTime L encUnary encUnary)
    (dec : List Bool → Bool) (hdec : ComputableInPolyTime dec encBits encBool)
    (x : List Bool) (i : Fin (Module.finrank ℂ (Qubits (V.witnessLength x.length)))) :
    let hS := (V.isPositive_acceptOp x).isSymmetric
    let lam := hS.eigenvalues rfl i
    (strongAmplifyPostproc V L hL dec hdec).acceptOp x (hS.eigenvectorBasis rfl i) =
      ((∑ b ∈ (Finset.univ : Finset (Fin (L x.length) → Bool)).filter
            (fun b => dec (x ++ List.ofFn b) = true),
          lam ^ mwMatchCount (L x.length) b *
            (1 - lam) ^ (L x.length - mwMatchCount (L x.length) b) : ℝ) : ℂ) •
        hS.eigenvectorBasis rfl i := by
  dsimp only
  let circuits := Classical.choose (CircuitValue.exists_uniformCircuits hdec)
  have hcorrect := (Classical.choose_spec (CircuitValue.exists_uniformCircuits hdec)).2
  let n := x.length
  let mn := V.width n
  let wn := V.witnessLength n
  let Ln := L n
  let Bn : List (Circuits.Boolean.Op × List ℕ) × List ℕ := (circuits (n + Ln)).code
  let cb : ℕ := mn + n + Ln + 2 * (mn - wn) + 1
  let W_rev : ℕ := (n + Ln) + Bn.1.length + 1
  let N : ℕ := cb + (n + Ln) + Bn.1.length + 1
  have hN_width : (strongAmplifyPostproc V L hL dec hdec).width n = N := rfl
  have hnm : n + wn ≤ mn := V.add_witnessLength_le n
  have hm0 : 0 < mn := V.width_pos n
  have hcb_pos : 0 < cb := by dsimp only [cb]; omega
  let copyIn : List GateCode := (List.range (n + Ln)).map fun j => (false, cb + j, [mn + j])
  let postCodes : List GateCode :=
    copyIn ++ (Reversible.circuitCodes (n + Ln) Bn).map (GateCode.shift cb) ++ swapCodes cb
  have hcl_copyIn : IsClassical N copyIn := by
    intro g hg
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg
    have hj := List.mem_range.mp hj
    refine ⟨rfl, by simp, ?_, ?_⟩
    · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
        List.nodup_nil, not_false_eq_true, and_true]
      dsimp only [N, cb]; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      dsimp only [N, cb]; omega
  have hcl_rev : IsClassical N ((Reversible.circuitCodes (n + Ln) Bn).map (GateCode.shift cb)) := by
    intro g hg
    obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
    have hg'cl := Reversible.isClassical_circuitCodes (n + Ln) Bn g' hg'
    exact ⟨hg'cl.1, hg'cl.2.shift (by dsimp only [N, cb]; omega)⟩
  have hcl_post : IsClassical N postCodes :=
    IsClassical.append.mpr ⟨IsClassical.append.mpr ⟨hcl_copyIn, hcl_rev⟩,
      isClassical_swapCodes hcb_pos (by dsimp only [N, cb]; omega)⟩
  have hpost_acc : ∀ y : Fin N → Bool,
      let baseX : Fin N → Bool := fun q =>
        if mn ≤ (q : ℕ) ∧ (q : ℕ) < mn + n then x.getD (q - mn) false else false
      AgreeOff (blockEmb 0 (by dsimp only [N, cb]; omega : 0 + mn ≤ N)) y
        (glue (blockEmb (mn + n) (by dsimp only [N, cb]; omega : mn + n + Ln ≤ N))
          (y ∘ blockEmb (mn + n) (by dsimp only [N, cb]; omega : mn + n + Ln ≤ N)) baseX) →
      (classicalRun postCodes y ∈ accepting N ↔
        dec (x ++ List.ofFn
          (y ∘ blockEmb (mn + n) (by dsimp only [N, cb]; omega : mn + n + Ln ≤ N))) = true) := by
    intro y baseX hy
    let b := y ∘ blockEmb (mn + n) (by dsimp only [N, cb]; omega : mn + n + Ln ≤ N)
    let word := x ++ List.ofFn b
    have hword_len : word.length = n + Ln := by simp [word, n, Ln]
    have hY1_block :
        (classicalRun copyIn y) ∘
          blockEmb cb (by dsimp only [N, W_rev, cb]; omega : cb + W_rev ≤ N) =
        inputState W_rev word := by
      have hnodup : (copyIn.map fun g => g.2.1).Nodup := by
        simp only [copyIn, List.map_map, Function.comp_def]
        exact List.nodup_range.map fun i j h => by omega
      have hdisj : ∀ g ∈ copyIn, ∀ g' ∈ copyIn, g.2.1 ∉ g'.2.2 := by
        intro g hg g' hg'
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg'
        have hi := List.mem_range.mp hi; have hj := List.mem_range.mp hj
        simp only [List.mem_cons, List.not_mem_nil, or_false]; dsimp only [cb]; omega
      funext q
      rw [Function.comp_apply, ← readBit_fin (classicalRun copyIn y), blockEmb_apply_val]
      by_cases hq : (q : ℕ) < n + Ln
      · have hmem : ((false, cb + (q : ℕ), [mn + (q : ℕ)]) : GateCode) ∈ copyIn :=
          List.mem_map.mpr ⟨(q : ℕ), List.mem_range.mpr hq, rfl⟩
        have hrun := readBit_classicalRun_of_mem (fun g hg => by
          obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg; have := List.mem_range.mp hj
          simp only [GateCode.target_mk]; dsimp only [N, cb]; omega)
          hnodup hdisj y hmem
        rw [show (q : ℕ) + cb = cb + (q : ℕ) by omega, hrun]
        simp only [GateCode.target_mk, GateCode.controls_mk, List.all_cons, List.all_nil,
          Bool.and_true]
        have hdst0 : readBit y (cb + (q : ℕ)) = false := by
          rw [readBit_of_lt _ (by dsimp only [N, cb]; omega)]
          have hnot : ∀ j : Fin mn,
              blockEmb 0 (by dsimp only [N, cb]; omega : 0 + mn ≤ N) j ≠
              ⟨cb + (q : ℕ), by dsimp only [N, cb]; omega⟩ := by
            intro j hj; have := congrArg Fin.val hj
            simp only [blockEmb_apply_val] at this; dsimp only [cb] at this; omega
          rw [hy _ hnot, glue_blockEmb_apply, dite_eq_right (by dsimp only [cb]; omega)]
          simp only [baseX]
          rw [ite_eq_right (by dsimp only [cb]; omega)]
        rw [hdst0, Bool.false_xor]
        by_cases hqn : (q : ℕ) < n
        · have hsrc : readBit y (mn + (q : ℕ)) = x.getD (q : ℕ) false := by
            rw [readBit_of_lt _ (by dsimp only [N, cb]; omega)]
            have hnot : ∀ j : Fin mn,
                blockEmb 0 (by dsimp only [N, cb]; omega : 0 + mn ≤ N) j ≠
                ⟨mn + (q : ℕ), by dsimp only [N, cb]; omega⟩ := by
              intro j hj; have := congrArg Fin.val hj
              simp only [blockEmb_apply_val] at this; omega
            rw [hy _ hnot, glue_blockEmb_apply, dite_eq_right (by simp only; omega)]
            simp only [baseX]
            rw [ite_eq_left (by omega : mn ≤ mn + (q : ℕ) ∧ mn + (q : ℕ) < mn + n),
              Nat.add_sub_cancel_left]
          rw [hsrc, inputState, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
          dsimp only [word]
          rw [List.getElem?_append_left (by omega)]
        · have hsrc : readBit y (mn + (q : ℕ)) = b ⟨(q : ℕ) - n, by omega⟩ := by
            rw [readBit_of_lt _ (by dsimp only [N, cb]; omega)]
            simp only [b, Function.comp_apply]
            congr 1; ext; simp only [blockEmb_apply_val]; omega
          rw [hsrc, inputState, List.getD_eq_getElem?_getD]
          dsimp only [word]
          rw [List.getElem?_append_right (by omega)]
          simp [n, show (q : ℕ) - n < Ln by omega]
      · rw [readBit_classicalRun_of_forall_ne (fun g hg => by
          obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg; have := List.mem_range.mp hj
          simp only [GateCode.target_mk]; omega)]
        rw [readBit_of_lt _ (by dsimp only [N, W_rev, cb]; omega)]
        have hnot : ∀ j : Fin mn,
            blockEmb 0 (by dsimp only [N, cb]; omega : 0 + mn ≤ N) j ≠
            ⟨(q : ℕ) + cb, by dsimp only [N, W_rev, cb]; omega⟩ := by
          intro j hj; have := congrArg Fin.val hj
          simp only [blockEmb_apply_val] at this; dsimp only [cb] at this; omega
        rw [hy _ hnot, glue_blockEmb_apply, dite_eq_right (by dsimp only [cb]; omega)]
        simp only [baseX, inputState, List.getD_eq_getElem?_getD]
        rw [ite_eq_right (by dsimp only [cb]; omega), List.getElem?_eq_none (by omega)]
        rfl
    have hrev_bit :
        readBit (classicalRun ((Reversible.circuitCodes (n + Ln) Bn).map (GateCode.shift cb))
          (classicalRun copyIn y)) cb = dec word := by
      have hket_eq :
          Circuit.eval (Circuit.ofCodes N
            ((Reversible.circuitCodes (n + Ln) Bn).map (GateCode.shift cb)))
            (ket (classicalRun copyIn y)) =
          ket (glue (blockEmb cb (by dsimp only [N, W_rev, cb]; omega : cb + W_rev ≤ N))
            (classicalRun (Reversible.circuitCodes (n + Ln) Bn) (inputState W_rev word))
            (classicalRun copyIn y)) := by
        have hgl : classicalRun copyIn y =
            glue (blockEmb cb (by dsimp only [N, W_rev, cb]; omega : cb + W_rev ≤ N))
              (inputState W_rev word) (classicalRun copyIn y) := by
          rw [← hY1_block]
          exact (glue_comp_of_agreeOff (AgreeOff.refl _ _)).symm
        conv_lhs => rw [hgl, ← embedState_ket]
        rw [Circuit.ofCodes_map_shift (by dsimp only [N, W_rev, cb]; omega : cb + W_rev ≤ N)
            (fun g hg => (Reversible.isClassical_circuitCodes (n + Ln) Bn g hg).2),
          Circuit.eval_mapWires_embedState,
          Circuit.eval_ofCodes_ket (Reversible.isClassical_circuitCodes (n + Ln) Bn),
          embedState_ket]
      rw [Circuit.eval_ofCodes_ket hcl_rev] at hket_eq
      have hstate_eq :
          classicalRun ((Reversible.circuitCodes (n + Ln) Bn).map (GateCode.shift cb))
            (classicalRun copyIn y) =
          glue (blockEmb cb (by dsimp only [N, W_rev, cb]; omega : cb + W_rev ≤ N))
            (classicalRun (Reversible.circuitCodes (n + Ln) Bn) (inputState W_rev word))
            (classicalRun copyIn y) := by
        by_contra hne
        have hpt := congrArg (fun φ : Qubits N =>
          φ.ofLp (classicalRun ((Reversible.circuitCodes (n + Ln) Bn).map (GateCode.shift cb))
            (classicalRun copyIn y))) hket_eq
        simp [ket_apply, hne] at hpt
      rw [hstate_eq, readBit_of_lt _ (by dsimp only [N, cb]; omega : cb < N)]
      have hcb_emb : (⟨cb, by dsimp only [N, cb]; omega⟩ : Fin N) =
          blockEmb cb (by dsimp only [N, W_rev, cb]; omega : cb + W_rev ≤ N)
            ⟨0, by dsimp only [W_rev]; omega⟩ := by
        ext; simp only [blockEmb_apply_val]; omega
      rw [hcb_emb, glue_apply_emb]
      have hcode := (Classical.choose_spec (CircuitValue.exists_uniformCircuits hdec)).1
      have hacc_eval :
          acceptProb W_rev (Reversible.circuitCodes (n + Ln) Bn) word =
            if dec word then 1 else 0 := by
        have hF := UniformCircuitFamily.acceptProb_ofBooleanCircuits circuits hcode word
        have hcor : (circuits word.length).eval Circuits.Boolean.interpretation
            (fun j => word[j]) 0 = dec word := hcorrect word
        rw [← hcor, ← hF, UniformCircuitFamily.acceptProb]
        change acceptProb W_rev (Reversible.circuitCodes (n + Ln) Bn) word =
          acceptProb (word.length + (circuits word.length).code.1.length + 1)
            (Reversible.circuitCodes word.length (circuits word.length).code) word
        dsimp only [W_rev, Bn]
        rw [hword_len]
      have hprob_bit :
          acceptProb W_rev (Reversible.circuitCodes (n + Ln) Bn) word =
            if classicalRun (Reversible.circuitCodes (n + Ln) Bn) (inputState W_rev word)
                ⟨0, by dsimp only [W_rev]; omega⟩ = true then 1 else 0 := by
        rw [acceptProb, Circuit.run_ofCodes (Reversible.isClassical_circuitCodes (n + Ln) Bn),
          measureProb_ket]
        exact if_congr (mem_accepting (by dsimp only [W_rev]; omega)) rfl rfl
      rw [hprob_bit] at hacc_eval
      cases h1 : classicalRun (Reversible.circuitCodes (n + Ln) Bn) (inputState W_rev word)
          ⟨0, by dsimp only [W_rev]; omega⟩ <;> cases h2 : dec word <;> simp_all
    rw [mem_accepting (by dsimp only [N, cb]; omega : 0 < N),
      ← readBit_fin (classicalRun postCodes y) ⟨0, by dsimp only [N, cb]; omega⟩]
    simp only [postCodes, classicalRun_append]
    rw [readBit_classicalRun_swapCodes hcb_pos (by dsimp only [N, cb]; omega), hrev_bit]
  have hinner : ∀ ψk ψi,
      inner ℂ ψk ((strongAmplifyPostproc V L hL dec hdec).acceptOp x ψi) =
        ∑ b ∈ (Finset.univ : Finset (Fin Ln → Bool)).filter
            (fun b => dec (x ++ List.ofFn b) = true),
          inner ℂ (mwBranch V x Ln b ψk) (mwBranch V x Ln b ψi) := by
    intro ψk ψi
    rw [acceptOp_eq_adjoint_comp_acceptMap, LinearMap.comp_apply, LinearMap.adjoint_inner_right,
      acceptMap_eq, acceptMap_eq]
    have hsplit : (strongAmplifyPostproc V L hL dec hdec).gates n =
        mwCopyXCodes n mn ++ mwAlternatingCodes n wn mn mn (mn + n) (mn + n + Ln) (V.gates n) Ln ++
          postCodes := by
      simp only [strongAmplifyPostproc, postCodes, copyIn, List.append_assoc, mn, wn, Ln, cb, Bn,
        circuits]
    change inner ℂ
        (restrictOutcomes (accepting N)
          (Circuit.eval (Circuit.ofCodes N ((strongAmplifyPostproc V L hL dec hdec).gates n))
            (embedState (blockEmb n (by dsimp only [N, cb]; omega : n + wn ≤ N))
              (inputState N x) ψk)))
        (restrictOutcomes (accepting N)
          (Circuit.eval (Circuit.ofCodes N ((strongAmplifyPostproc V L hL dec hdec).gates n))
            (embedState (blockEmb n (by dsimp only [N, cb]; omega : n + wn ≤ N))
              (inputState N x) ψi))) = _
    rw [hsplit]
    exact inner_mw_postCodes V x Ln N (by dsimp only [N, cb, mn, wn, Ln, n]; omega) postCodes
      hcl_post (fun b => dec (x ++ List.ofFn b) = true) hpost_acc ψk ψi
  exact acceptOp_eigenvector_of_mwInner V x Ln (fun b => dec (x ++ List.ofFn b) = true)
    ((strongAmplifyPostproc V L hL dec hdec).acceptOp x) hinner i

end StrongAmplifyVerifier

end Papers.arxiv_2411_02602
