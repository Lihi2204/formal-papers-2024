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

public import Papers.arxiv_2411_02602.SpectralAndGap
public import CslibFrontier.Computability.Complexity.Classes.Promise.Reduction
public import CslibFrontier.Computability.Circuit.Quantum.HadamardLayer

import CslibFrontier.Computability.Circuit.Quantum.Controlled
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Average Accept Probability (`Lemma 2`) and `#BQP`-Hardness of Smaller Normalization (`Theorem 2`)

This module formalizes:

1. **EPR-pair maximally mixed witness circuit** (`avgCircuit V`): prepares `w(|x|)` Bell pairs
   between the witness register and `w(|x|)` partner ancillas using `hadamardCodes` and CNOT gates,
   then runs `V`, achieving exact acceptance probability
   `(avgCircuit V).acceptProb x = verifierAvgAcceptProb V x = Tr[𝒱_x] / 2^{w(|x|)}`.
2. **Lemma 2 (`lem:avg-accept-verifer-circ-BQP-comp`, `main.tex:546-567`)**: the Average Accept
   Probability of Verifier Circuits problem (`avgAcceptProb V c s hgap`) lies in `PromiseBQP` and
   is `PromiseBQP`-hard under polynomial-time reductions.
3. **Witness-padded verifier** (`padWitness V l hl`): realizes `V ⊗ I^{\otimes l(|x|)}` in pure
   `GateCode`, multiplying every eigenvalue count `N_{≥ a}` by `2^{l(|x|)}`.
4. **Theorem 2 (`thm:better-u-is-sharpBQP-hard`, `main.tex:210-213, 339-351`)**: for any
   `c : ℕ → ℝ` with `1 - c(n) = Ω(poly(n)⁻¹)` (and in particular any constant `c < 1`), returning
   additive-error approximations with normalization `u(n) = 2^{c(n) · w(n)}` and accuracy `ε < 1`
   solves every `#BQP` relation exactly in polynomial time (via the sharp padding bound
   `l > (w_r + 1) / (1 - c)`).
5. **Counterexample to `main.tex:346`**: `theorem2_line346_counterexample` verifies that
   `l > w_r / (1 - c) + 1` alone is insufficient (`w_r = 1, c = 99/100, l = 102` satisfies
   `102 > 101`, yet `2^{1 - (1 - 99/100) · 102} = 2^{-1/50} > 1/2`).

## Main definitions

* `Papers.arxiv_2411_02602.avgCircuit`: EPR-pair maximally mixed witness circuit family.
* `Papers.arxiv_2411_02602.padWitness`: witness-padded verifier family `V ⊗ I^{\otimes l}`.

## Main results

* `Papers.arxiv_2411_02602.acceptProb_avgCircuit`:
  `(avgCircuit V).acceptProb x = verifierAvgAcceptProb V x`.
* `Papers.arxiv_2411_02602.lemma2_avgAcceptProb_mem_PromiseBQP` and
  `Papers.arxiv_2411_02602.lemma2_avgAcceptProb_PromiseBQPHard`: Lemma 2 (`BQP`-completeness).
* `Papers.arxiv_2411_02602.countEigenvaluesGe_padWitness`:
  `N_{≥ a}((padWitness V l hl).acceptOp x) = 2^{l(|x|)} * N_{≥ a}(V.acceptOp x)`.
* `Papers.arxiv_2411_02602.theorem2_sharpBQP_hard`: Theorem 2 (`#BQP`-hardness for
  `u(n) = 2^{c · w(n)}`, `c < 1`).
* `Papers.arxiv_2411_02602.theorem2_line346_counterexample`: compiling counterexample to the
  unsharpened bound `l > w_r / (1 - c) + 1` at `main.tex:346`.

## References

* Mason L. Rhodes, Sam Slezak, Anirban Chowdhury, Yiğit Subaşı,
  *Quantum Approximate Counting with Additive Error: Hardness and Optimality*, `arXiv:2411.02602`.
-/

public section

namespace Papers.arxiv_2411_02602

open Cslib Cslib.Quantum Cslib.Complexity
open GateCode Turing.MultiTapeTM
open Finset Module
open scoped InnerProductSpace

private theorem splitBits_symm_castAdd {a b : ℕ} (u : Fin a → Bool) (v : Fin b → Bool) (i : Fin a) :
    (splitBits a b).symm (u, v) (Fin.castAdd b i) = u i := by
  change (Equiv.sumArrowEquivProdArrow (Fin a) (Fin b) Bool).symm (u, v)
    (finSumFinEquiv.symm (Fin.castAdd b i)) = u i
  rw [finSumFinEquiv_symm_apply_castAdd]
  rfl

/-- Coordinate extraction `⟨z | φ⟩ = φ_z` on computational basis kets. -/
theorem inner_ket_left {n : ℕ} (z : Fin n → Bool) (φ : Qubits n) :
    inner ℂ (ket z) φ = φ.ofLp z := by
  change inner ℂ (EuclideanSpace.single z (1 : ℂ)) φ = _
  rw [EuclideanSpace.inner_single_left]
  simp

/-- Orthonormality `⟨a | b⟩ = δ_{a,b}` of computational basis kets. -/
theorem inner_ket_ket {n : ℕ} (a b : Fin n → Bool) :
    inner ℂ (ket a) (ket b) = if a = b then 1 else 0 := by
  rw [inner_ket_left]
  change Pi.single (M := fun _ => ℂ) b (1 : ℂ) a = _
  simp [Pi.single_apply]

/-- Explicit formula for `V.acceptMap x` on arbitrary witness states via linearity from basis
kets. -/
theorem acceptMap_eq (V : UniformVerifierFamily) (x : List Bool)
    (ψ : Qubits (V.witnessLength x.length)) :
    V.acceptMap x ψ =
      restrictOutcomes (accepting (V.width x.length))
        (Circuit.eval (Circuit.ofCodes (V.width x.length) (V.gates x.length))
          (embedState (V.witnessQubits x.length) (inputState (V.width x.length) x) ψ)) := by
  rw [← sum_smul_ket ψ, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [map_smul, map_smul, map_smul, map_smul, V.acceptMap_ket, embedState_ket,
    UniformVerifierFamily.witnessQubits, glue_blockEmb_inputState _ _ rfl]
  rfl

/-- Characterization of `V.acceptOp x` as `(V.acceptMap x)† ∘ (V.acceptMap x)` via the complex
polarization identity for symmetric operators. -/
theorem acceptOp_eq_adjoint_comp_acceptMap (V : UniformVerifierFamily) (x : List Bool) :
    V.acceptOp x = (V.acceptMap x).adjoint ∘ₗ V.acceptMap x := by
  set A := V.acceptOp x
  set B := (V.acceptMap x).adjoint ∘ₗ V.acceptMap x
  have hAsym : A.IsSymmetric := (V.isPositive_acceptOp x).isSymmetric
  have hBsym : B.IsSymmetric := (LinearMap.isPositive_adjoint_comp_self (V.acceptMap x)).isSymmetric
  have hTsym : (A - B).IsSymmetric := fun u v => by
    simp only [LinearMap.sub_apply, inner_sub_left, inner_sub_right, hAsym u v, hBsym u v]
  have hself : ∀ ψ, inner ℂ ψ ((A - B) ψ) = 0 := by
    intro ψ
    have hre : RCLike.re (inner ℂ ψ ((A - B) ψ)) = 0 := by
      rw [LinearMap.sub_apply, inner_sub_right, map_sub, V.re_inner_acceptOp,
        LinearMap.re_inner_adjoint_comp_self_apply, V.norm_acceptMap_sq, sub_self]
    have him : (inner ℂ ψ ((A - B) ψ)).im = 0 := by
      have hconj := inner_conj_symm (𝕜 := ℂ) ((A - B) ψ) ψ
      rw [hTsym ψ ψ] at hconj
      have him_eq := congrArg Complex.im hconj
      simp only [Complex.conj_im] at him_eq
      linarith
    exact Complex.ext hre him
  refine LinearMap.ext fun u => ext_inner_left ℂ fun v => ?_
  have h1 := hself (v + u)
  have h2 := hself (v - u)
  have h3 := hself (v + Complex.I • u)
  have h4 := hself (v - Complex.I • u)
  simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right, inner_smul_left, inner_smul_right, hself v, hself u,
    Complex.conj_I] at h1 h2 h3 h4
  have hA : inner ℂ v ((A - B) u) = 0 := by
    have hsum : (2 : ℂ) * inner ℂ v ((A - B) u) + 2 * inner ℂ u ((A - B) v) = 0 := by
      linear_combination h1 - h2
    have hdiff : (2 * Complex.I : ℂ) * inner ℂ v ((A - B) u) -
        (2 * Complex.I : ℂ) * inner ℂ u ((A - B) v) = 0 := by
      linear_combination h3 - h4
    have hdiff' : (2 : ℂ) * inner ℂ v ((A - B) u) - 2 * inner ℂ u ((A - B) v) = 0 := by
      have : Complex.I * ((2 : ℂ) * inner ℂ v ((A - B) u) - 2 * inner ℂ u ((A - B) v)) = 0 := by
        linear_combination hdiff
      exact (mul_eq_zero.mp this).resolve_left Complex.I_ne_zero
    have h4v : (4 : ℂ) * inner ℂ v ((A - B) u) = 0 := by linear_combination hsum + hdiff'
    exact (mul_eq_zero.mp h4v).resolve_left (by norm_num)
  rw [LinearMap.sub_apply, inner_sub_right, sub_eq_zero] at hA
  exact hA

/-! ### Part 1: EPR-pair maximally mixed witness circuit and Lemma 2 -/

section AvgCircuit

/-- CNOT gates copying witness wires `n, ..., n + w - 1` into fresh partner wires
`m, ..., m + w - 1` to create `w` Bell pairs `(1/√2)(|00⟩ + |11⟩)`. -/
@[expose] def eprCnotCodes (n m w : ℕ) : List GateCode :=
  (List.range w).map fun j => (false, m + j, [n + j])

theorem computableInPolyTime_eprCnotCodes {γ : Type} {enc : γ ↪ List Bool}
    {n m w : γ → ℕ}
    (hn : ComputableInPolyTime n enc encUnary) (hm : ComputableInPolyTime m enc encUnary)
    (hw : ComputableInPolyTime w enc encUnary) :
    ComputableInPolyTime (fun c => eprCnotCodes (n c) (m c) (w c))
      enc (encList encGateCode) := by
  have hf : ComputableInPolyTime
      (fun q : γ × ℕ => ((false, m q.1 + q.2, [n q.1 + q.2]) : GateCode))
      (encPair enc encUnary) encGateCode := by
    have h1 := hm.comp (ComputableInPolyTime.fst enc encUnary)
    have h2 := hn.comp (ComputableInPolyTime.fst enc encUnary)
    have hsnd := ComputableInPolyTime.snd enc encUnary
    have h3 := ComputableInPolyTime.unary_add' h1 hsnd
    have h4 := (ComputableInPolyTime.cons encUnary).comp
      ((ComputableInPolyTime.unary_add' h2 hsnd).prod (ComputableInPolyTime.const []))
    exact (ComputableInPolyTime.const false).prod (h3.prod h4)
  unfold eprCnotCodes
  exact ComputableInPolyTime.mapWith hf ComputableInPolyTime.id'
    (ComputableInPolyTime.range.comp hw)

private theorem mem_eprCnotCodes {n m w : ℕ} {g : GateCode} :
    g ∈ eprCnotCodes n m w ↔ ∃ j < w, g = (false, m + j, [n + j]) := by
  simp only [eprCnotCodes, List.mem_map, List.mem_range, eq_comm (a := g)]

private theorem isClassical_eprCnotCodes {n m w : ℕ} (hnm : n + w ≤ m) :
    IsClassical (m + w) (eprCnotCodes n m w) := by
  intro g hg
  obtain ⟨j, hj, rfl⟩ := mem_eprCnotCodes.mp hg
  refine ⟨rfl, by simp, ?_, ?_⟩
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
      not_false_eq_true, and_true]
    omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    omega

private theorem classicalRun_eprCnotCodes {n m w : ℕ} (hnm : n + w ≤ m)
    (x : List Bool) (hx : x.length = n) (z : Fin w → Bool) :
    classicalRun (eprCnotCodes n m w)
        (glue (blockEmb n (by omega : n + w ≤ m + w)) z (inputState (m + w) x)) =
      (splitBits m w).symm (inputState m (x ++ List.ofFn z), z) := by
  have hcl := isClassical_eprCnotCodes (n := n) (m := m) (w := w) hnm
  have hnodup : ((eprCnotCodes n m w).map fun g => g.2.1).Nodup := by
    simp only [eprCnotCodes, List.map_map, Function.comp_def]
    exact (List.nodup_range).map fun i j h => by omega
  have hdisj : ∀ g ∈ eprCnotCodes n m w, ∀ g' ∈ eprCnotCodes n m w, g.2.1 ∉ g'.2.2 := by
    intro g hg g' hg'
    obtain ⟨j, hj, rfl⟩ := mem_eprCnotCodes.mp hg
    obtain ⟨j', hj', rfl⟩ := mem_eprCnotCodes.mp hg'
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  have hglue : glue (blockEmb n (by omega : n + w ≤ m + w)) z (inputState (m + w) x) =
      inputState (m + w) (x ++ List.ofFn z) :=
    glue_blockEmb_inputState _ x hx z
  rw [hglue]
  refine funext_readBit fun c => ?_
  by_cases hc : c < m + w
  · by_cases hcm : c < m
    · have hne : ∀ g ∈ eprCnotCodes n m w, g.2.1 ≠ c := by
        intro g hg
        obtain ⟨j, _, rfl⟩ := mem_eprCnotCodes.mp hg
        dsimp only; omega
      rw [readBit_classicalRun_of_forall_ne hne, readBit_of_lt _ hc, readBit_of_lt _ hc]
      have hsb : (splitBits m w).symm (inputState m (x ++ List.ofFn z), z) ⟨c, hc⟩ =
          inputState m (x ++ List.ofFn z) ⟨c, hcm⟩ := by
        change (splitBits m w).symm (inputState m (x ++ List.ofFn z), z)
          (Fin.castAdd w ⟨c, hcm⟩) = _
        exact splitBits_symm_castAdd _ _ _
      rw [hsb]
      simp [inputState]
    · have hj : c - m < w := by omega
      have hmem : ((false, m + (c - m), [n + (c - m)]) : GateCode) ∈ eprCnotCodes n m w :=
        mem_eprCnotCodes.mpr ⟨c - m, hj, rfl⟩
      have hrun := readBit_classicalRun_of_mem (fun g hg => by
        obtain ⟨j, hj', rfl⟩ := mem_eprCnotCodes.mp hg
        simp only [GateCode.target_mk]; omega) hnodup hdisj
        (inputState (m + w) (x ++ List.ofFn z)) hmem
      have hcm_eq : m + (c - m) = c := by omega
      rw [hcm_eq] at hrun
      rw [hrun]
      simp only [GateCode.controls_mk, List.all_cons, List.all_nil, Bool.and_true]
      have hlow : readBit (inputState (m + w) (x ++ List.ofFn z)) c = false := by
        rw [readBit_of_lt _ hc, inputState, List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (by simp [hx]; omega)]
        rfl
      have hctrl : readBit (inputState (m + w) (x ++ List.ofFn z)) (n + (c - m)) =
          z ⟨c - m, hj⟩ := by
        rw [readBit_of_lt _ (by omega), inputState, List.getD_eq_getElem?_getD,
          List.getElem?_append_right (by simp; omega)]
        simp [hx, hj]
      rw [hlow, hctrl, Bool.false_xor, readBit_of_lt _ hc]
      have hsb : (splitBits m w).symm (inputState m (x ++ List.ofFn z), z) ⟨c, hc⟩ =
          z ⟨c - m, hj⟩ := by
        have hidx : (⟨c, hc⟩ : Fin (m + w)) = Fin.natAdd m ⟨c - m, hj⟩ := by
          ext; simp; omega
        rw [hidx]
        exact splitBits_symm_natAdd m w _ _ _
      exact hsb.symm
  · rw [readBit_of_le _ (not_lt.mp hc), readBit_of_le _ (not_lt.mp hc)]

/-- **EPR-pair maximally mixed witness circuit** (`main.tex`, Lemma 2, L549–556): prepares `w(|x|)`
Bell pairs on witness + partner qubits, then runs `V` on the first `V.width(|x|)` qubits. -/
def avgCircuit (V : UniformVerifierFamily) : UniformCircuitFamily where
  width n := V.width n + V.witnessLength n
  gates n :=
    hadamardCodes n (V.witnessLength n) ++
      eprCnotCodes n (V.width n) (V.witnessLength n) ++ V.gates n
  computableInPolyTime_width := by
    have := V.computableInPolyTime_width
    have := V.computableInPolyTime_witnessLength
    fun_prop
  computableInPolyTime_gates := by
    have := V.computableInPolyTime_width
    have := V.computableInPolyTime_witnessLength
    have := V.computableInPolyTime_gates
    have hH := computableInPolyTime_hadamardCodes (enc := encUnary) (o := id)
      (p := V.witnessLength) (by fun_prop) V.computableInPolyTime_witnessLength
    have hC : ComputableInPolyTime (fun n => eprCnotCodes n (V.width n) (V.witnessLength n))
        encUnary (encList encGateCode) := by
      unfold eprCnotCodes
      fun_prop
    fun_prop
  le_width n := (V.le_width n).trans (Nat.le_add_right _ _)
  width_pos n := Nat.lt_of_lt_of_le (V.width_pos n) (Nat.le_add_right _ _)
  wellFormed n g hg := by
    rcases List.mem_append.mp hg with hg | hg
    · rcases List.mem_append.mp hg with hg | hg
      · exact wellFormed_hadamardCodes (by have := V.add_witnessLength_le n; omega) g hg
      · exact (isClassical_eprCnotCodes (V.add_witnessLength_le n) g hg).2
    · simpa [GateCode.shift_zero] using
        (V.wellFormed n g hg).shift (o := 0) (N := V.width n + V.witnessLength n) (by omega)

theorem avgCircuit_width (V : UniformVerifierFamily) (n : ℕ) :
    (avgCircuit V).width n = V.width n + V.witnessLength n := by rfl

theorem avgCircuit_gates (V : UniformVerifierFamily) (n : ℕ) :
    (avgCircuit V).gates n =
      hadamardCodes n (V.witnessLength n) ++
        eprCnotCodes n (V.width n) (V.witnessLength n) ++ V.gates n := by rfl

/-- **Exact acceptance probability of `avgCircuit V`** (`main.tex`, Lemma 2):
`(avgCircuit V).acceptProb x = Tr[𝒱_x] / 2^{w(|x|)} = verifierAvgAcceptProb V x`. -/
theorem acceptProb_avgCircuit (V : UniformVerifierFamily) (x : List Bool) :
    (avgCircuit V).acceptProb x = verifierAvgAcceptProb V x := by
  set n := x.length
  set m := V.width n
  set w := V.witnessLength n
  have hnm : n + w ≤ m := V.add_witnessLength_le n
  have hm0 : 0 < m := V.width_pos n
  set s : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
  -- Step 1: evaluate Hadamard + EPR CNOTs on |x 0...⟩
  have hprep :
      Circuit.eval (Circuit.ofCodes (m + w) (hadamardCodes n w ++ eprCnotCodes n m w))
        (ket (inputState (m + w) x)) =
      ∑ z : Fin w → Bool,
        s ^ w • ket ((splitBits m w).symm (inputState m (x ++ List.ofFn z), z)) := by
    rw [Circuit.ofCodes_append, Circuit.eval_append,
      eval_hadamardCodes_ket (by omega : n + w ≤ m + w) (inputState (m + w) x) (fun i => by
        simp [inputState, List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (by omega : x.length ≤ (i : ℕ) + n)]),
      map_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [map_smul, Circuit.eval_ofCodes_ket (isClassical_eprCnotCodes hnm),
      classicalRun_eprCnotCodes hnm x rfl z]
  -- Step 2: V.gates n acts only on blockEmb 0 (0 + m ≤ m + w)
  have hm0w : 0 + m ≤ m + w := by omega
  have hVmap : Circuit.ofCodes (m + w) (V.gates n) =
      (Circuit.ofCodes m (V.gates n)).mapWires (blockEmb 0 hm0w) := by
    have hshift0 : (V.gates n).map (GateCode.shift 0) = V.gates n := by
      induction (V.gates n) with
      | nil => rfl
      | cons g gs ih => rcases g with ⟨b, t, cs⟩; simp [GateCode.shift, ih]
    have hshift := Circuit.ofCodes_map_shift (o := 0) hm0w (V.wellFormed n)
    rw [hshift0] at hshift
    exact hshift
  have hcomp_block (y : Fin (m + w) → Bool) :
      y ∘ blockEmb 0 hm0w = (splitBits m w y).1 := by
    funext i
    rw [Function.comp_apply, splitBits_fst_apply]
    congr 1
  have hagree_iff (y : Fin (m + w) → Bool) (u : Fin m → Bool) (z : Fin w → Bool) :
      AgreeOff (blockEmb 0 hm0w) y ((splitBits m w).symm (u, z)) ↔
        (splitBits m w y).2 = z := by
    constructor
    · intro h
      funext j
      have hnot : ∀ i : Fin m, blockEmb 0 hm0w i ≠ Fin.natAdd m j := by
        intro i hi
        have := congrArg Fin.val hi
        simp [blockEmb] at this
        omega
      have hj := h (Fin.natAdd m j) hnot
      rw [splitBits_snd_apply, ← splitBits_symm_natAdd m w u z j, hj]
    · intro hz j hj
      have hjm : m ≤ (j : ℕ) := by
        by_contra hlt
        exact hj ⟨j, by omega⟩ (Fin.ext (by simp [blockEmb]))
      let j' : Fin w := ⟨j - m, by omega⟩
      have hj_eq : j = Fin.natAdd m j' := Fin.ext (by simp [j']; omega)
      rw [hj_eq, ← splitBits_snd_apply m w y j', splitBits_symm_natAdd, hz]
  -- Step 3: exact amplitude at outcome y
  have hamp (y : Fin (m + w) → Bool) :
      (Circuit.run (Circuit.ofCodes (m + w) ((avgCircuit V).gates n))
        (inputState (m + w) x)).ofLp y =
      s ^ w * (Circuit.run (Circuit.ofCodes m (V.gates n))
        (inputState m (x ++ List.ofFn (splitBits m w y).2))).ofLp (splitBits m w y).1 := by
    change (Circuit.eval (Circuit.ofCodes (m + w)
      ((hadamardCodes n w ++ eprCnotCodes n m w) ++ V.gates n))
        (ket (inputState (m + w) x))).ofLp y = _
    rw [Circuit.ofCodes_append, Circuit.eval_append, hprep, map_sum, WithLp.ofLp_sum,
      Finset.sum_apply]
    simp_rw [map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hVmap,
      Circuit.eval_ket_apply, Circuit.matrix_mapWires, hagree_iff, hcomp_block]
    rw [Finset.sum_eq_single (splitBits m w y).2]
    · simp only [↓reduceIte]
      congr 1
      rw [Equiv.apply_symm_apply, ← Circuit.eval_ket_apply]
      rfl
    · intro z _ hz
      rw [ite_eq_right (Ne.symm hz), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  -- Step 4: sum squared norms over accepting (m + w)
  have hs_sq : ‖s ^ w‖ ^ 2 = (1 : ℝ) / (2 : ℝ) ^ w := by
    rw [norm_pow, ← pow_mul, mul_comm, pow_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      inv_pow, Real.sq_sqrt (by norm_num), one_div, inv_pow]
  change measureProb (Circuit.run (Circuit.ofCodes (m + w) ((avgCircuit V).gates n))
    (inputState (m + w) x)) (accepting (m + w)) = _
  rw [measureProb, verifierAvgAcceptProb_eq]
  simp_rw [hamp, norm_mul, mul_pow, hs_sq, ← Finset.mul_sum]
  have hacc_iff (y : Fin (m + w) → Bool) :
      y ∈ accepting (m + w) ↔ (splitBits m w y).1 ∈ accepting m := by
    rw [mem_accepting (by omega : 0 < m + w), mem_accepting hm0, splitBits_fst_apply]
    rfl
  have hsum_acc :
      ∑ y ∈ accepting (m + w),
        ‖(Circuit.run (Circuit.ofCodes m (V.gates n))
          (inputState m (x ++ List.ofFn (splitBits m w y).2))).ofLp (splitBits m w y).1‖ ^ 2 =
      ∑ z : Fin w → Bool, ∑ u ∈ accepting m,
        ‖(Circuit.run (Circuit.ofCodes m (V.gates n))
          (inputState m (x ++ List.ofFn z))).ofLp u‖ ^ 2 := by
    rw [← Finset.univ_inter (accepting (m + w)),
      ← Finset.sum_ite_mem Finset.univ (accepting (m + w))]
    have hbij := (splitBits m w).symm.sum_comp (fun y : Fin (m + w) → Bool =>
      if y ∈ accepting (m + w) then
        ‖(Circuit.run (Circuit.ofCodes m (V.gates n))
          (inputState m (x ++ List.ofFn (splitBits m w y).2))).ofLp (splitBits m w y).1‖ ^ 2
      else 0)
    rw [← hbij, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp_rw [hacc_iff, Equiv.apply_symm_apply]
    rw [Finset.sum_ite_mem Finset.univ (accepting m), Finset.univ_inter]
  rw [hsum_acc]
  have htrace :
      RCLike.re (LinearMap.trace ℂ _ (V.acceptOp x)) =
      ∑ z : Fin w → Bool, ∑ u ∈ accepting m,
        ‖(Circuit.run (Circuit.ofCodes m (V.gates n))
          (inputState m (x ++ List.ofFn z))).ofLp u‖ ^ 2 := by
    rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin w → Bool) ℂ), map_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [EuclideanSpace.basisFun_apply]
    change RCLike.re (inner ℂ (ket z) (V.acceptOp x (ket z))) = _
    rw [V.re_inner_acceptOp, UniformVerifierFamily.acceptProb,
      embedState_ket, UniformVerifierFamily.witnessQubits, glue_blockEmb_inputState _ x rfl z,
      measureProb]
    rfl
  rw [htrace, one_div, div_eq_inv_mul]

/-- **Lemma 2 (`lem:avg-accept-verifer-circ-BQP-comp`, containment in `BQP`)**:
for any uniform verifier family `V` and inverse-polynomial gap `(c, s)`,
`avgAcceptProb V c s hgap ∈ PromiseBQP encBits`. -/
theorem lemma2_avgAcceptProb_mem_PromiseBQP (V : UniformVerifierFamily) (c s : ℕ → ℚ)
    (hgap : HasInversePolyGap c s) :
    avgAcceptProb V c s hgap ∈ PromiseBQP encBits := by
  rw [mem_PromiseBQP]
  refine ⟨c, s, hgap, mem_PromiseBQPWithGap.mpr ⟨avgCircuit V, fun x => ?_⟩⟩
  simp only [encBits, Function.Embedding.coe_refl, id_eq, acceptProb_avgCircuit,
    mem_avgAcceptProb_yes, mem_avgAcceptProb_no]
  exact ⟨fun h => h, fun h => h⟩

/-- **Lemma 2 (`lem:avg-accept-verifer-circ-BQP-comp`, `BQP`-hardness)**:
every `Q ∈ PromiseBQP enc` reduces in polynomial time to `avgAcceptProb V c s hgap` for a
zero-witness verifier family `V` with constant gap `(2/3, 1/3)`. -/
theorem lemma2_avgAcceptProb_PromiseBQPHard {α : Type} {enc : α ↪ List Bool}
    {Q : PromiseProblem α} (hQ : Q ∈ PromiseBQP enc) :
    ∃ V : UniformVerifierFamily,
      PromiseProblem.PolyTimeReducible enc encBits Q
        (avgAcceptProb V (fun _ => 2 / 3) (fun _ => 1 / 3)
          hasInversePolyGap_two_thirds_one_third) := by
  rw [mem_PromiseBQP_iff_constant_gap, mem_PromiseBQPWithGap] at hQ
  obtain ⟨F, hF⟩ := hQ
  refine ⟨UniformVerifierFamily.ofCircuitFamily F, enc, ?_, ?_, ?_⟩
  · exact ComputableInPolyTime.of_eq fun _ => rfl
  · intro a ha
    rw [mem_avgAcceptProb_yes, verifierAvgAcceptProb_eq]
    have htr : RCLike.re (LinearMap.trace ℂ _
        ((UniformVerifierFamily.ofCircuitFamily F).acceptOp (enc a))) = F.acceptProb (enc a) := by
      rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun _ ℂ), map_sum]
      have : Unique (Fin ((UniformVerifierFamily.ofCircuitFamily F).witnessLength
          (enc a).length) → Bool) := inferInstanceAs (Unique (Fin 0 → Bool))
      rw [Fintype.sum_unique]
      simp_rw [EuclideanSpace.basisFun_apply]
      have hsing : ∀ z : Fin ((UniformVerifierFamily.ofCircuitFamily F).witnessLength
          (enc a).length) → Bool, EuclideanSpace.single z (1 : ℂ) = ket z := fun _ => rfl
      rw [hsing, UniformVerifierFamily.re_inner_acceptOp,
        UniformVerifierFamily.acceptProb_ofCircuitFamily, norm_ket, one_pow, one_mul]
    rw [htr]
    change ((2 / 3 : ℚ) : ℝ) ≤ F.acceptProb (enc a) / (2 : ℝ) ^ (0 : ℕ)
    simpa using (hF a).1 ha
  · intro a ha
    rw [mem_avgAcceptProb_no, verifierAvgAcceptProb_eq]
    have htr : RCLike.re (LinearMap.trace ℂ _
        ((UniformVerifierFamily.ofCircuitFamily F).acceptOp (enc a))) = F.acceptProb (enc a) := by
      rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun _ ℂ), map_sum]
      have : Unique (Fin ((UniformVerifierFamily.ofCircuitFamily F).witnessLength
          (enc a).length) → Bool) := inferInstanceAs (Unique (Fin 0 → Bool))
      rw [Fintype.sum_unique]
      simp_rw [EuclideanSpace.basisFun_apply]
      have hsing : ∀ z : Fin ((UniformVerifierFamily.ofCircuitFamily F).witnessLength
          (enc a).length) → Bool, EuclideanSpace.single z (1 : ℂ) = ket z := fun _ => rfl
      rw [hsing, UniformVerifierFamily.re_inner_acceptOp,
        UniformVerifierFamily.acceptProb_ofCircuitFamily, norm_ket, one_pow, one_mul]
    rw [htr]
    change F.acceptProb (enc a) / (2 : ℝ) ^ (0 : ℕ) ≤ ((1 / 3 : ℚ) : ℝ)
    simpa using (hF a).2 ha

end AvgCircuit

/-! ### Part 2: Witness padding `V ⊗ I^{\otimes l}` and Theorem 2 -/

section WitnessPadding

/-- CNOTs copying the `n` input wires `0..n-1` into block 1 (`W..W+n-1`). -/
def padCopyInput (n W : ℕ) : List GateCode :=
  (List.range n).map fun i => (false, i + W, [i])

/-- CNOTs moving the first `w` witness wires `n..n+w-1` into block 1 (`W+n..W+n+w-1`). -/
def padMoveIn (n w W : ℕ) : List GateCode :=
  (List.range w).map fun i => (false, i + n + W, [i + n])

/-- CNOTs clearing `n..n+w-1` from `W+n..W+n+w-1`. -/
def padMoveOut (n w W : ℕ) : List GateCode :=
  (List.range w).map fun i => (false, i + n, [i + n + W])

private theorem isClassical_padCopyInput {n W : ℕ} (hnW : n ≤ W) :
    IsClassical (2 * W) (padCopyInput n W) := by
  intro g hg
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
  have hi := List.mem_range.mp hi
  refine ⟨rfl, by simp, ?_, ?_⟩
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
      not_false_eq_true, and_true]; omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; omega

private theorem isClassical_padMoveIn {n w W : ℕ} (hnwW : n + w ≤ W) :
    IsClassical (2 * W) (padMoveIn n w W) := by
  intro g hg
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
  have hi := List.mem_range.mp hi
  refine ⟨rfl, by simp, ?_, ?_⟩
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
      not_false_eq_true, and_true]; omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; omega

private theorem isClassical_padMoveOut {n w W : ℕ} (hnwW : n + w ≤ W) :
    IsClassical (2 * W) (padMoveOut n w W) := by
  intro g hg
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
  have hi := List.mem_range.mp hi
  refine ⟨rfl, by simp, ?_, ?_⟩
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
      not_false_eq_true, and_true]; omega
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; omega

/-- The inactive block-0 state holding `x` on `0..n-1`, zeros on `n..n+w-1`, `v` on
`n+w..n+w+l-1`, and zeros elsewhere. -/
private def padBase0 {n w l m : ℕ} (x : List Bool) (v : Fin l → Bool) :
    Fin (2 * (m + l)) → Bool :=
  fun q =>
    if (q : ℕ) < n then x.getD q false
    else if h : n + w ≤ (q : ℕ) ∧ (q : ℕ) < n + w + l then v ⟨q - (n + w), by omega⟩
    else false

private theorem classicalRun_padPrep {n w l m : ℕ} (hnm : n + w ≤ m)
    (x : List Bool) (hx : x.length = n) (u : Fin w → Bool) (v : Fin l → Bool) :
    classicalRun (padCopyInput n (m + l) ++ padMoveIn n w (m + l) ++ padMoveOut n w (m + l))
        (inputState (2 * (m + l)) (x ++ List.ofFn ((splitBits w l).symm (u, v)))) =
      glue (blockEmb (m + l) (by omega : (m + l) + m ≤ 2 * (m + l)))
        (inputState m (x ++ List.ofFn u)) (padBase0 (n := n) (w := w) (m := m) x v) := by
  set W := m + l
  set X0 := inputState (2 * W) (x ++ List.ofFn ((splitBits w l).symm (u, v)))
  have hX0_read (c : ℕ) : readBit X0 c =
      if c < n then x.getD c false
      else if h1 : n ≤ c ∧ c < n + w then u ⟨c - n, by omega⟩
      else if h2 : n + w ≤ c ∧ c < n + w + l then v ⟨c - (n + w), by omega⟩
      else false := by
    by_cases hc : c < 2 * W
    · rw [readBit_of_lt _ hc]
      simp only [X0, inputState, List.getD_eq_getElem?_getD]
      by_cases hcn : c < n
      · rw [ite_eq_left hcn, List.getElem?_append_left (by omega)]
      · rw [ite_eq_right hcn, List.getElem?_append_right (by omega)]
        by_cases h1 : n ≤ c ∧ c < n + w
        · rw [dite_eq_left h1]
          have hlt : c - n < w + l := by omega
          simp only [hx, List.getElem?_ofFn, hlt, ↓reduceDIte, Option.getD_some]
          change (splitBits w l).symm (u, v) (Fin.castAdd l ⟨c - n, by omega⟩) = _
          exact splitBits_symm_castAdd u v _
        · rw [dite_eq_right h1]
          by_cases h2 : n + w ≤ c ∧ c < n + w + l
          · rw [dite_eq_left h2]
            have hlt : c - n < w + l := by omega
            simp only [hx, List.getElem?_ofFn, hlt, ↓reduceDIte, Option.getD_some]
            have hidx : (⟨c - n, hlt⟩ : Fin (w + l)) = Fin.natAdd w ⟨c - (n + w), by omega⟩ := by
              ext; simp; omega
            rw [hidx]
            exact splitBits_symm_natAdd w l u v _
          · rw [dite_eq_right h2, List.getElem?_eq_none (by simp [hx]; omega)]
            rfl
    · rw [readBit_of_le _ (not_lt.mp hc)]
      have hcge : n + w + l ≤ c := by omega
      rw [ite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]
  -- Step 1: padCopyInput n W
  set X1 := classicalRun (padCopyInput n W) X0
  have hX1 (c : ℕ) : readBit X1 c =
      if W ≤ c ∧ c < W + n then x.getD (c - W) false else readBit X0 c := by
    by_cases h : W ≤ c ∧ c < W + n
    · rw [ite_eq_left h]
      have hnodup : ((padCopyInput n W).map fun g => g.2.1).Nodup := by
        simp only [padCopyInput, List.map_map, Function.comp_def]
        exact List.nodup_range.map fun i j hij => by omega
      have hdisj : ∀ g ∈ padCopyInput n W, ∀ g' ∈ padCopyInput n W, g.2.1 ∉ g'.2.2 := by
        intro g hg g' hg'
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg'
        have hi := List.mem_range.mp hi; have hj := List.mem_range.mp hj
        simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
      have hmem : ((false, c - W + W, [c - W]) : GateCode) ∈ padCopyInput n W :=
        List.mem_map.mpr ⟨c - W, List.mem_range.mpr (by omega), rfl⟩
      have hrun := readBit_classicalRun_of_mem (fun g hg => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg; have := List.mem_range.mp hi
        simp only [GateCode.target_mk]; omega) hnodup hdisj X0 hmem
      have hcW : c - W + W = c := by omega
      rw [hcW] at hrun
      rw [hrun]
      simp only [GateCode.target_mk, GateCode.controls_mk, List.all_cons, List.all_nil,
        Bool.and_true, hX0_read]
      rw [ite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
        ite_eq_left (by omega), Bool.false_xor]
    · rw [ite_eq_right h]
      exact readBit_classicalRun_of_forall_ne (fun g hg => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg; have := List.mem_range.mp hi
        change i + W ≠ c; omega) X0
  -- Step 2: padMoveIn n w W
  set X2 := classicalRun (padMoveIn n w W) X1
  have hX2 (c : ℕ) : readBit X2 c =
      if h : W + n ≤ c ∧ c < W + n + w then u ⟨c - (W + n), by omega⟩ else readBit X1 c := by
    by_cases h : W + n ≤ c ∧ c < W + n + w
    · rw [dite_eq_left h]
      have hnodup : ((padMoveIn n w W).map fun g => g.2.1).Nodup := by
        simp only [padMoveIn, List.map_map, Function.comp_def]
        exact List.nodup_range.map fun i j hij => by omega
      have hdisj : ∀ g ∈ padMoveIn n w W, ∀ g' ∈ padMoveIn n w W, g.2.1 ∉ g'.2.2 := by
        intro g hg g' hg'
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg'
        have hi := List.mem_range.mp hi; have hj := List.mem_range.mp hj
        simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
      have hmem : ((false, c - (W + n) + n + W, [c - (W + n) + n]) : GateCode) ∈ padMoveIn n w W :=
        List.mem_map.mpr ⟨c - (W + n), List.mem_range.mpr (by omega), rfl⟩
      have hrun := readBit_classicalRun_of_mem (fun g hg => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg; have := List.mem_range.mp hi
        simp only [GateCode.target_mk]; omega) hnodup hdisj X1 hmem
      have hceq : c - (W + n) + n + W = c := by omega
      rw [hceq] at hrun
      rw [hrun]
      simp only [GateCode.target_mk, GateCode.controls_mk, List.all_cons, List.all_nil,
        Bool.and_true, hX1, hX0_read]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), dite_eq_right (by omega),
        dite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        dite_eq_left (by omega : n ≤ c - (W + n) + n ∧ c - (W + n) + n < n + w), Bool.false_xor]
      congr 1; ext; dsimp only; omega
    · rw [dite_eq_right h]
      exact readBit_classicalRun_of_forall_ne (fun g hg => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg; have := List.mem_range.mp hi
        change i + n + W ≠ c; omega) X1
  -- Step 3: padMoveOut n w W
  rw [classicalRun_append, classicalRun_append]
  refine funext_readBit fun c => ?_
  by_cases h : n ≤ c ∧ c < n + w
  · have hnodup : ((padMoveOut n w W).map fun g => g.2.1).Nodup := by
      simp only [padMoveOut, List.map_map, Function.comp_def]
      exact List.nodup_range.map fun i j hij => by omega
    have hdisj : ∀ g ∈ padMoveOut n w W, ∀ g' ∈ padMoveOut n w W, g.2.1 ∉ g'.2.2 := by
      intro g hg g' hg'
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hg'
      have hi := List.mem_range.mp hi; have hj := List.mem_range.mp hj
      simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
    have hmem : ((false, c - n + n, [c - n + n + W]) : GateCode) ∈ padMoveOut n w W :=
      List.mem_map.mpr ⟨c - n, List.mem_range.mpr (by omega), rfl⟩
    have hrun := readBit_classicalRun_of_mem (fun g hg => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg; have := List.mem_range.mp hi
      simp only [GateCode.target_mk]; omega) hnodup hdisj X2 hmem
    have hceq : c - n + n = c := by omega
    rw [hceq] at hrun
    rw [hrun]
    simp only [GateCode.target_mk, GateCode.controls_mk, List.all_cons, List.all_nil, Bool.and_true]
    have h1 : readBit X2 c = u ⟨c - n, by omega⟩ := by
      rw [hX2, dite_eq_right (by omega), hX1, ite_eq_right (by omega), hX0_read,
        ite_eq_right (by omega), dite_eq_left h]
    have h2 : readBit X2 (c + W) = u ⟨c - n, by omega⟩ := by
      rw [hX2, dite_eq_left (by omega : W + n ≤ c + W ∧ c + W < W + n + w)]
      congr 1; ext; dsimp only; omega
    rw [h1, h2, Bool.xor_self]
    rw [readBit_of_lt _ (by omega), glue_blockEmb_apply]
    rw [dite_eq_right (by dsimp only; omega)]
    simp only [padBase0, ite_eq_right (by omega : ¬ c < n),
      dite_eq_right (by omega : ¬ (n + w ≤ c ∧ c < n + w + l))]
  · rw [readBit_classicalRun_of_forall_ne (fun g hg => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hg; have := List.mem_range.mp hi
      change i + n ≠ c; omega) X2]
    by_cases hc : c < 2 * W
    · rw [readBit_of_lt _ hc, readBit_of_lt _ hc, glue_blockEmb_apply]
      by_cases hblk : W ≤ c ∧ c < W + m
      · rw [dite_eq_left hblk]
        simp only [inputState, List.getD_eq_getElem?_getD]
        by_cases h1 : W + n ≤ c ∧ c < W + n + w
        · rw [← readBit_of_lt X2 hc, hX2, dite_eq_left h1]
          rw [List.getElem?_append_right (by simp [hx]; omega)]
          simp only [hx, List.getElem?_ofFn]
          rw [dite_eq_left (by omega)]
          simp only [Option.getD_some]
          congr 1; exact Fin.ext (by dsimp only [W]; omega)
        · rw [← readBit_of_lt X2 hc, hX2, dite_eq_right h1, hX1]
          by_cases h2 : W ≤ c ∧ c < W + n
          · rw [ite_eq_left h2, List.getElem?_append_left (by omega), List.getD_eq_getElem?_getD]
          · rw [ite_eq_right h2, hX0_read, ite_eq_right (by omega), dite_eq_right (by omega),
              dite_eq_right (by omega), List.getElem?_eq_none (by simp [hx]; omega)]
            rfl
      · rw [dite_eq_right hblk, ← readBit_of_lt X2 hc, hX2, dite_eq_right (by omega), hX1,
          ite_eq_right (by omega), hX0_read]
        simp only [padBase0]
        by_cases hcn : c < n
        · rw [ite_eq_left hcn, ite_eq_left hcn]
        · rw [ite_eq_right hcn, ite_eq_right hcn, dite_eq_right h]
    · rw [readBit_of_le _ (not_lt.mp hc), readBit_of_le _ (not_lt.mp hc)]

/-- **Witness-padded verifier `V ⊗ I^{\otimes l}`** (`main.tex`, Theorem 2 proof, L342):
expands the witness register by `l(n)` unused qubits while leaving the verifier action on the
original `w(n)` witness qubits identical. -/
@[expose] def padWitness (V : UniformVerifierFamily) (l : ℕ → ℕ)
    (hl : ComputableInPolyTime l encUnary encUnary) : UniformVerifierFamily where
  width n := 2 * (V.width n + l n)
  witnessLength n := V.witnessLength n + l n
  gates n :=
    padCopyInput n (V.width n + l n) ++
      padMoveIn n (V.witnessLength n) (V.width n + l n) ++
      padMoveOut n (V.witnessLength n) (V.width n + l n) ++
      (V.gates n).map (GateCode.shift (V.width n + l n)) ++
      swapCodes (V.width n + l n)
  computableInPolyTime_width := by
    have := V.computableInPolyTime_width
    fun_prop
  computableInPolyTime_witnessLength := by
    have := V.computableInPolyTime_witnessLength
    fun_prop
  computableInPolyTime_gates := by
    have := V.computableInPolyTime_width
    have := V.computableInPolyTime_witnessLength
    have := V.computableInPolyTime_gates
    have h1 : ComputableInPolyTime (fun n => padCopyInput n (V.width n + l n))
        encUnary (encList encGateCode) := by unfold padCopyInput; fun_prop
    have h2 : ComputableInPolyTime (fun n => padMoveIn n (V.witnessLength n) (V.width n + l n))
        encUnary (encList encGateCode) := by unfold padMoveIn; fun_prop
    have h3 : ComputableInPolyTime (fun n => padMoveOut n (V.witnessLength n) (V.width n + l n))
        encUnary (encList encGateCode) := by unfold padMoveOut; fun_prop
    have h4 : ComputableInPolyTime (fun n => (V.gates n).map (GateCode.shift (V.width n + l n)))
        encUnary (encList encGateCode) := by unfold GateCode.shift; fun_prop
    have h5 : ComputableInPolyTime (fun n => swapCodes (V.width n + l n))
        encUnary (encList encGateCode) := by unfold swapCodes swapWireCodes; fun_prop
    fun_prop
  le_width n := by have := V.le_width n; omega
  width_pos n := by have := V.width_pos n; omega
  add_witnessLength_le n := by have := V.add_witnessLength_le n; omega
  wellFormed n g hg := by
    have hnm := V.add_witnessLength_le n
    have hm0 := V.width_pos n
    rcases List.mem_append.mp hg with hg | hg
    · rcases List.mem_append.mp hg with hg | hg
      · rcases List.mem_append.mp hg with hg | hg
        · rcases List.mem_append.mp hg with hg | hg
          · exact (isClassical_padCopyInput (n := n) (W := V.width n + l n) (by omega) g hg).2
          · exact (isClassical_padMoveIn (n := n) (w := V.witnessLength n)
              (W := V.width n + l n) (by omega) g hg).2
        · exact (isClassical_padMoveOut (n := n) (w := V.witnessLength n)
            (W := V.width n + l n) (by omega) g hg).2
      · obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
        exact (V.wellFormed n g' hg').shift (by omega)
    · exact (isClassical_swapCodes (by omega) (by omega) g hg).2

/-- Action of `(padWitness V l hl).acceptOp x` on the tensor-product witness basis:
acts as `V.acceptOp x` on the first `w` qubits and identity on the `l` padded qubits. -/
theorem padWitness_acceptOp_ket (V : UniformVerifierFamily) (l : ℕ → ℕ)
    (hl : ComputableInPolyTime l encUnary encUnary) (x : List Bool)
    (u : Fin (V.witnessLength x.length) → Bool) (v : Fin (l x.length) → Bool) :
    (padWitness V l hl).acceptOp x
        (ket ((splitBits (V.witnessLength x.length) (l x.length)).symm (u, v))) =
      ∑ u' : Fin (V.witnessLength x.length) → Bool,
        (V.acceptOp x (ket u)).ofLp u' •
          ket ((splitBits (V.witnessLength x.length) (l x.length)).symm (u', v)) := by
  let n := x.length
  let m := V.width n
  let w := V.witnessLength n
  let ln := l n
  let W := m + ln
  have hnm : n + w ≤ m := V.add_witnessLength_le n
  have hm0 : 0 < m := V.width_pos n
  have hW0 : 0 < W := by omega
  -- Prove equality by checking inner products against every basis vector
  refine ext_inner_left ℂ fun ψ => ?_
  let ψ' : Qubits (w + ln) := ψ
  let lhs : Qubits (w + ln) :=
    (padWitness V l hl).acceptOp x (ket ((splitBits w ln).symm (u, v)))
  change inner ℂ ψ' lhs =
    inner ℂ ψ' (∑ u' : Fin w → Bool, (V.acceptOp x (ket u)).ofLp u' •
      ket ((splitBits w ln).symm (u', v)))
  rw [← sum_smul_ket ψ', sum_inner, sum_inner]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [inner_smul_left, inner_smul_left]
  congr 1
  set u' := (splitBits w ln z).1
  set v' := (splitBits w ln z).2
  have hz : z = (splitBits w ln).symm (u', v') := (Equiv.symm_apply_apply (splitBits w ln) z).symm
  rw [hz]
  -- Compute RHS inner product
  have hRHS :
      inner ℂ (ket ((splitBits w ln).symm (u', v')))
        (∑ u'' : Fin w → Bool, (V.acceptOp x (ket u)).ofLp u'' •
          ket ((splitBits w ln).symm (u'', v))) =
      if v' = v then inner ℂ (ket u') (V.acceptOp x (ket u)) else 0 := by
    rw [inner_sum]
    by_cases hvv : v' = v
    · rw [ite_eq_left hvv, hvv, Finset.sum_eq_single u']
      · rw [inner_smul_right, inner_ket_ket, ite_eq_left rfl, mul_one, inner_ket_left]
      · intro u'' _ hu''
        have hne : (splitBits w ln).symm (u', v) ≠ (splitBits w ln).symm (u'', v) := by
          intro h
          have := (splitBits w ln).symm.injective h
          exact hu'' (congrArg Prod.fst this).symm
        rw [inner_smul_right, inner_ket_ket, ite_eq_right hne, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [ite_eq_right hvv]
      refine Finset.sum_eq_zero fun u'' _ => ?_
      have hne : (splitBits w ln).symm (u', v') ≠ (splitBits w ln).symm (u'', v) := by
        intro h
        have := (splitBits w ln).symm.injective h
        exact hvv (congrArg Prod.snd this)
      rw [inner_smul_right, inner_ket_ket, ite_eq_right hne, mul_zero]
  rw [hRHS]
  -- Compute LHS inner product via acceptMap_ket
  have hstate (a : Fin w → Bool) (b : Fin ln → Bool) :
      Circuit.run (Circuit.ofCodes (2 * W) ((padWitness V l hl).gates n))
        (inputState (2 * W) (x ++ List.ofFn ((splitBits w ln).symm (a, b)))) =
      Circuit.eval (Circuit.ofCodes (2 * W) (swapCodes W))
        (embedState (blockEmb W (by omega : W + m ≤ 2 * W))
          (padBase0 (n := n) (w := w) (m := m) x b)
          (Circuit.run (Circuit.ofCodes m (V.gates n)) (inputState m (x ++ List.ofFn a)))) := by
    change Circuit.eval (Circuit.ofCodes (2 * W)
      (((padCopyInput n W ++ padMoveIn n w W ++ padMoveOut n w W) ++
        (V.gates n).map (GateCode.shift W)) ++ swapCodes W)) _ = _
    have hcl_prep : IsClassical (2 * W) (padCopyInput n W ++ padMoveIn n w W ++ padMoveOut n w W) :=
      IsClassical.append.mpr ⟨IsClassical.append.mpr ⟨isClassical_padCopyInput (by omega),
        isClassical_padMoveIn (by omega)⟩, isClassical_padMoveOut (by omega)⟩
    rw [Circuit.ofCodes_append, Circuit.eval_append, Circuit.ofCodes_append, Circuit.eval_append,
      Circuit.eval_ofCodes_ket hcl_prep, classicalRun_padPrep hnm x rfl a b,
      ← embedState_ket, Circuit.ofCodes_map_shift (by omega : W + m ≤ 2 * W) (V.wellFormed n),
      Circuit.eval_mapWires_embedState]
    rfl
  let uv : Fin ((padWitness V l hl).witnessLength x.length) → Bool := (splitBits w ln).symm (u, v)
  let uv' : Fin ((padWitness V l hl).witnessLength x.length) → Bool :=
    (splitBits w ln).symm (u', v')
  change inner ℂ (ket uv') ((padWitness V l hl).acceptOp x (ket uv)) = _
  rw [acceptOp_eq_adjoint_comp_acceptMap, LinearMap.comp_apply, LinearMap.adjoint_inner_right,
    UniformVerifierFamily.acceptMap_ket, UniformVerifierFamily.acceptMap_ket,
    inner_restrictOutcomes]
  change ∑ y ∈ accepting (2 * W),
      star ((Circuit.run (Circuit.ofCodes (2 * W) ((padWitness V l hl).gates n))
        (inputState (2 * W) (x ++ List.ofFn ((splitBits w ln).symm (u', v'))))).ofLp y) *
      (Circuit.run (Circuit.ofCodes (2 * W) ((padWitness V l hl).gates n))
        (inputState (2 * W) (x ++ List.ofFn ((splitBits w ln).symm (u, v))))).ofLp y = _
  rw [hstate u' v', hstate u v]
  set φ₁ := embedState (blockEmb W (by omega : W + m ≤ 2 * W))
      (padBase0 (n := n) (w := w) (m := m) x v')
      (Circuit.run (Circuit.ofCodes m (V.gates n)) (inputState m (x ++ List.ofFn u')))
  set φ₂ := embedState (blockEmb W (by omega : W + m ≤ 2 * W))
      (padBase0 (n := n) (w := w) (m := m) x v)
      (Circuit.run (Circuit.ofCodes m (V.gates n)) (inputState m (x ++ List.ofFn u)))
  have hcl_swap : IsClassical (2 * W) (swapCodes W) := isClassical_swapCodes hW0 (by omega)
  simp_rw [Circuit.eval_ofCodes_apply hcl_swap]
  -- Reindex sum along the bijection y ↦ classicalUnrun (swapCodes W) y
  have hbij :
      ∑ y ∈ accepting (2 * W),
        star (φ₁.ofLp (classicalUnrun (swapCodes W) y)) *
          φ₂.ofLp (classicalUnrun (swapCodes W) y) =
      ∑ y : Fin (2 * W) → Bool,
        if readBit y W = true then star (φ₁.ofLp y) * φ₂.ofLp y else 0 := by
    rw [← Finset.univ_inter (accepting (2 * W)),
      ← Finset.sum_ite_mem Finset.univ (accepting (2 * W))]
    let eSwap : (Fin (2 * W) → Bool) ≃ (Fin (2 * W) → Bool) :=
      ⟨classicalRun (swapCodes W), classicalUnrun (swapCodes W),
        classicalUnrun_classicalRun hcl_swap, classicalRun_classicalUnrun hcl_swap⟩
    symm
    refine Fintype.sum_equiv eSwap _ _ fun y => ?_
    have hrun_eq : eSwap y = classicalRun (swapCodes W) y := rfl
    have hunrun_run : classicalUnrun (swapCodes W) (classicalRun (swapCodes W) y) = y :=
      classicalUnrun_classicalRun hcl_swap y
    rw [hrun_eq, hunrun_run]
    have hacc : classicalRun (swapCodes W) y ∈ accepting (2 * W) ↔ readBit y W = true := by
      rw [mem_accepting (by omega : 0 < 2 * W),
        ← readBit_of_lt (classicalRun (swapCodes W) y) (by omega : 0 < 2 * W),
        readBit_classicalRun_swapCodes hW0 (by omega)]
    exact if_congr hacc.symm rfl rfl
  rw [hbij]
  by_cases hvv : v' = v
  · rw [ite_eq_left hvv]
    simp_rw [φ₁, φ₂, embedState_apply]
    rw [hvv]
    have hterm (y : Fin (2 * W) → Bool) :
        (if readBit y W = true then
          star (if AgreeOff (blockEmb W (by omega : W + m ≤ 2 * W)) y
              (padBase0 (n := n) (w := w) (m := m) x v) then
            (Circuit.run (Circuit.ofCodes m (V.gates n)) (inputState m (x ++ List.ofFn u'))).ofLp
              (y ∘ blockEmb W (by omega : W + m ≤ 2 * W)) else 0) *
          (if AgreeOff (blockEmb W (by omega : W + m ≤ 2 * W)) y
              (padBase0 (n := n) (w := w) (m := m) x v) then
            (Circuit.run (Circuit.ofCodes m (V.gates n)) (inputState m (x ++ List.ofFn u))).ofLp
              (y ∘ blockEmb W (by omega : W + m ≤ 2 * W)) else 0)
        else 0) =
        if AgreeOff (blockEmb W (by omega : W + m ≤ 2 * W)) y
            (padBase0 (n := n) (w := w) (m := m) x v) then
          if (y ∘ blockEmb W (by omega : W + m ≤ 2 * W)) ⟨0, hm0⟩ = true then
            star ((Circuit.run (Circuit.ofCodes m (V.gates n))
              (inputState m (x ++ List.ofFn u'))).ofLp
              (y ∘ blockEmb W (by omega : W + m ≤ 2 * W))) *
            (Circuit.run (Circuit.ofCodes m (V.gates n)) (inputState m (x ++ List.ofFn u))).ofLp
              (y ∘ blockEmb W (by omega : W + m ≤ 2 * W))
          else 0
        else 0 := by
      have hWread : readBit y W = (y ∘ blockEmb W (by omega : W + m ≤ 2 * W)) ⟨0, hm0⟩ := by
        rw [readBit_of_lt _ (by omega : W < 2 * W)]
        congr 1
        apply Fin.ext
        change W = 0 + W
        omega
      rw [hWread]
      split_ifs <;> simp
    simp_rw [hterm]
    rw [sum_agreeOff_comp (blockEmb W (by omega : W + m ≤ 2 * W))
        (padBase0 (n := n) (w := w) (m := m) x v) (fun r =>
          if r ⟨0, hm0⟩ = true then
            star ((Circuit.run (Circuit.ofCodes m (V.gates n))
              (inputState m (x ++ List.ofFn u'))).ofLp r) *
            (Circuit.run (Circuit.ofCodes m (V.gates n))
              (inputState m (x ++ List.ofFn u))).ofLp r
          else 0),
      ← Finset.sum_filter]
    have hfilt_acc : (Finset.univ.filter fun r : Fin m → Bool => r ⟨0, hm0⟩ = true) =
        accepting m := by
      ext r; simp [mem_accepting hm0]
    rw [hfilt_acc]
    symm
    rw [acceptOp_eq_adjoint_comp_acceptMap, LinearMap.comp_apply, LinearMap.adjoint_inner_right,
      UniformVerifierFamily.acceptMap_ket, UniformVerifierFamily.acceptMap_ket,
      inner_restrictOutcomes]
  · rw [ite_eq_right hvv]
    refine Finset.sum_eq_zero fun y _ => ?_
    split_ifs with hW
    · simp only [φ₁, φ₂, embedState_apply]
      by_cases ha1 : AgreeOff (blockEmb W (by omega : W + m ≤ 2 * W)) y
          (padBase0 (n := n) (w := w) (m := m) x v')
      · have hna2 : ¬ AgreeOff (blockEmb W (by omega : W + m ≤ 2 * W)) y
            (padBase0 (n := n) (w := w) (m := m) x v) := by
          intro ha2
          apply hvv
          funext j
          let q : Fin (2 * W) := ⟨n + w + j, by omega⟩
          have hnot : ∀ i : Fin m, blockEmb W (by omega : W + m ≤ 2 * W) i ≠ q := by
            intro i hi
            have := congrArg Fin.val hi
            change (i : ℕ) + (m + ln) = n + w + (j : ℕ) at this
            omega
          have h1 := ha1 q hnot
          have h2 := ha2 q hnot
          have hjlt : (j : ℕ) < l x.length := j.isLt
          have hp1 : padBase0 (n := n) (w := w) (m := m) x v' q = v' j := by
            unfold padBase0
            dsimp only [q]
            rw [ite_eq_right (by omega), dite_eq_left (by omega)]
            congr 1; ext; dsimp only; omega
          have hp2 : padBase0 (n := n) (w := w) (m := m) x v q = v j := by
            unfold padBase0
            dsimp only [q]
            rw [ite_eq_right (by omega), dite_eq_left (by omega)]
            congr 1; ext; dsimp only; omega
          rw [← hp1, ← hp2, ← h1, h2]
        rw [ite_eq_right hna2, mul_zero]
      · rw [ite_eq_right ha1, star_zero, zero_mul]
    · rfl

/-- **Eigenvalue counting for `padWitness`** (`main.tex`, Theorem 2 proof, L342):
`N_{≥ a}((padWitness V l hl).acceptOp x) = 2^{l(|x|)} * N_{≥ a}(V.acceptOp x)`. -/
theorem countEigenvaluesGe_padWitness (V : UniformVerifierFamily) (l : ℕ → ℕ)
    (hl : ComputableInPolyTime l encUnary encUnary) (x : List Bool) (a : ℝ) :
    countEigenvaluesGe ((padWitness V l hl).acceptOp x)
        ((padWitness V l hl).isPositive_acceptOp x).isSymmetric a =
      2 ^ l x.length * countEigenvaluesGe (V.acceptOp x) (V.isPositive_acceptOp x).isSymmetric a :=
  countEigenvaluesGe_tensor_id (V.acceptOp x) (V.isPositive_acceptOp x).isSymmetric
    ((padWitness V l hl).acceptOp x) ((padWitness V l hl).isPositive_acceptOp x).isSymmetric
    (padWitness_acceptOp_ket V l hl x) a

/-- **Theorem 2 (`thm:better-u-is-sharpBQP-hard`, `main.tex:210-213, 339-351`)**:
for any `#BQP` verifier `(V, c_V, s_V)` and any `c : ℕ → ℝ` satisfying `1 - c(n) = Ω(poly(n)⁻¹)`
(i.e. `∃ q : Polynomial ℕ, ∀ n, 1 / (q(n) + 1) ≤ 1 - c(n)`), there exists a polynomial-time
witness-padded `#BQP` verifier `V' = padWitness V l hl` (with `l(n) = (w(n) + 1) * (q(n) + 1) + 1`)
such that for every input `x`, every `ε < 1`, and every additive-error approximation `est'` to `V'`
with normalization `u'(n) = 2^{c(n) · (w(n) + l(n))}` and accuracy `ε`, dividing by `2^{l(|x|)}`
and rounding to the nearest integer recovers an **exact** element of `sharpBQPInterval V c_V s_V x`.
-/
theorem theorem2_sharpBQP_hard (V : UniformVerifierFamily) (c_V s_V : ℕ → ℚ)
    {c : ℕ → ℝ} (hc_gap : ∃ q : Polynomial ℕ, ∀ n : ℕ, 1 / (((q.eval n : ℕ) : ℝ) + 1) ≤ 1 - c n) :
    ∃ (l : ℕ → ℕ) (hl : ComputableInPolyTime l encUnary encUnary),
      (∀ x : List Bool,
        (padWitness V l hl).witnessLength x.length = V.witnessLength x.length + l x.length) ∧
      ∀ (x : List Bool) {ε : ℝ}, ε < 1 → ∀ (est' : ℝ),
        IsAdditiveApprox (sharpBQPInterval (padWitness V l hl) c_V s_V)
          (fun n => (2 : ℝ) ^ (c n * ((V.witnessLength n + l n : ℕ) : ℝ))) ε x est' →
        ⌊est' / (2 : ℝ) ^ (l x.length) + 1 / 2⌋₊ ∈ sharpBQPInterval V c_V s_V x := by
  obtain ⟨q, hq⟩ := hc_gap
  have hq_poly : ∀ p : Polynomial ℕ,
      ComputableInPolyTime (fun n => p.eval n) encUnary encUnary := fun p => by
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ ih₁ ih₂ =>
        simpa [Polynomial.eval_add] using ComputableInPolyTime.unary_add' ih₁ ih₂
    | monomial d a =>
        have hid : ComputableInPolyTime (fun n : ℕ => n) encUnary encUnary := by fun_prop
        have hpow : ∀ e : ℕ, ComputableInPolyTime (fun n : ℕ => n ^ e) encUnary encUnary := by
          intro e; induction e with
          | zero =>
              simpa using ComputableInPolyTime.const (encIn := encUnary) (encOut := encUnary) 1
          | succ e ih =>
              simpa [pow_succ] using ComputableInPolyTime.unary_mul' ih hid
        simpa [Polynomial.eval_monomial] using
          ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const a) (hpow d)
  let l : ℕ → ℕ := fun n => (V.witnessLength n + 1) * (q.eval n + 1) + 1
  have hl : ComputableInPolyTime l encUnary encUnary := by
    dsimp only [l]
    exact ComputableInPolyTime.unary_add'
      (ComputableInPolyTime.unary_mul'
        (ComputableInPolyTime.unary_add' V.computableInPolyTime_witnessLength
          (ComputableInPolyTime.const 1))
        (ComputableInPolyTime.unary_add' (hq_poly q) (ComputableInPolyTime.const 1)))
      (ComputableInPolyTime.const 1)
  refine ⟨l, hl, fun _ => rfl, fun x ε hε1 est' happrox => ?_⟩
  rw [isAdditiveApprox_iff] at happrox
  obtain ⟨y', hy', herr⟩ := happrox
  rw [mem_sharpBQPInterval, countEigenvaluesGe_padWitness, countEigenvaluesGe_padWitness] at hy'
  set n := x.length
  set w := V.witnessLength n
  set ln := l n
  set N1 := countEigenvaluesGe (V.acceptOp x) (V.isPositive_acceptOp x).isSymmetric (c_V n)
  set N2 := countEigenvaluesGe (V.acceptOp x) (V.isPositive_acceptOp x).isSymmetric (s_V n)
  have hq_pos : (0 : ℝ) < ((q.eval n : ℕ) : ℝ) + 1 := by positivity
  have h1c : 0 < 1 - c n := lt_of_lt_of_le (by positivity) (hq n)
  have h1c_q : 1 ≤ (1 - c n) * (((q.eval n : ℕ) : ℝ) + 1) := by
    have hq' := (div_le_iff₀ hq_pos).mp (hq n)
    linarith
  have h2l_pos : (0 : ℝ) < (2 : ℝ) ^ ln := by positivity
  have hexp_lt : c n * ((w + ln : ℕ) : ℝ) - (ln : ℝ) < -1 := by
    have hln_eq : (ln : ℝ) = ((w : ℝ) + 1) * (((q.eval n : ℕ) : ℝ) + 1) + 1 := by
      dsimp only [ln, l]; push_cast; ring
    have hw0 : (0 : ℝ) ≤ (w : ℝ) := Nat.cast_nonneg w
    have hmul : (w : ℝ) + 1 < (1 - c n) * (ln : ℝ) := by
      rw [hln_eq]
      nlinarith
    have hcw : c n * (w : ℝ) ≤ (w : ℝ) := by nlinarith
    push_cast
    linarith
  have hpow_lt : (2 : ℝ) ^ (c n * ((w + ln : ℕ) : ℝ)) / (2 : ℝ) ^ ln < 1 / 2 := by
    have h2l_rpow : ((2 : ℝ) ^ ln : ℝ) = (2 : ℝ) ^ (ln : ℝ) := (Real.rpow_natCast 2 ln).symm
    rw [h2l_rpow, ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
    calc (2 : ℝ) ^ (c n * ((w + ln : ℕ) : ℝ) - (ln : ℝ))
        < (2 : ℝ) ^ (-1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hexp_lt
      _ = 1 / 2 := by norm_num
  set δ : ℝ := ε * ((2 : ℝ) ^ (c n * ((w + ln : ℕ) : ℝ)) / (2 : ℝ) ^ ln)
  have hδ_lt : δ < 1 / 2 := by
    have hpow_pos : 0 < (2 : ℝ) ^ (c n * ((w + ln : ℕ) : ℝ)) / (2 : ℝ) ^ ln := by positivity
    nlinarith
  have herr_scaled : |est' / (2 : ℝ) ^ ln - (y' : ℝ) / (2 : ℝ) ^ ln| ≤ δ := by
    rw [← sub_div, abs_div, abs_of_pos h2l_pos, div_le_iff₀ h2l_pos]
    dsimp only [δ]
    have hmul : ε * ((2 : ℝ) ^ (c n * ((w + ln : ℕ) : ℝ)) / (2 : ℝ) ^ ln) * (2 : ℝ) ^ ln =
        ε * (2 : ℝ) ^ (c n * ((w + ln : ℕ) : ℝ)) := by
      field_simp [h2l_pos.ne']
    rw [hmul]
    exact herr
  have hy'_lo : (N1 : ℝ) ≤ (y' : ℝ) / (2 : ℝ) ^ ln := by
    rw [le_div_iff₀ h2l_pos]
    have : (2 ^ ln * N1 : ℕ) ≤ y' := hy'.1
    have hR : ((2 ^ ln * N1 : ℕ) : ℝ) ≤ (y' : ℝ) := by exact_mod_cast this
    push_cast at hR
    linarith
  have hy'_hi : (y' : ℝ) / (2 : ℝ) ^ ln ≤ (N2 : ℝ) := by
    rw [div_le_iff₀ h2l_pos]
    have : y' ≤ 2 ^ ln * N2 := hy'.2
    have hR : (y' : ℝ) ≤ ((2 ^ ln * N2 : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at hR
    linarith
  have habs := abs_le.mp herr_scaled
  rw [mem_sharpBQPInterval]
  exact floor_add_half_mem_Icc hδ_lt (by linarith) (by linarith)

/-- **Corollary of Theorem 2 for constant `c < 1`**: specialization of `theorem2_sharpBQP_hard`
to any fixed real constant `c < 1`. -/
theorem theorem2_sharpBQP_hard_const (V : UniformVerifierFamily) (c_V s_V : ℕ → ℚ)
    {c : ℝ} (hc1 : c < 1) :
    ∃ (l : ℕ → ℕ) (hl : ComputableInPolyTime l encUnary encUnary),
      (∀ x : List Bool,
        (padWitness V l hl).witnessLength x.length = V.witnessLength x.length + l x.length) ∧
      ∀ (x : List Bool) {ε : ℝ}, ε < 1 → ∀ (est' : ℝ),
        IsAdditiveApprox (sharpBQPInterval (padWitness V l hl) c_V s_V)
          (fun n => (2 : ℝ) ^ (c * ((V.witnessLength n + l n : ℕ) : ℝ))) ε x est' →
        ⌊est' / (2 : ℝ) ^ (l x.length) + 1 / 2⌋₊ ∈ sharpBQPInterval V c_V s_V x := by
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / (1 - c))
  refine theorem2_sharpBQP_hard V c_V s_V (c := fun _ => c) ⟨Polynomial.C k, fun _ => ?_⟩
  simp only [Polynomial.eval_C]
  have h1c : 0 < 1 - c := sub_pos.mpr hc1
  have hk1 : 1 / (1 - c) < (k : ℝ) + 1 := by linarith
  rw [div_le_iff₀ (by positivity)]
  have hmul : 1 < (1 - c) * ((k : ℝ) + 1) := by rwa [div_lt_iff₀ h1c, mul_comm] at hk1
  linarith

/-- **Counterexample to the unsharpened padding bound at `main.tex:346`**:
taking `w_r = 1`, `c = 99 / 100`, `l = 102` satisfies `l > w_r / (1 - c) + 1 = 101`, yet
`2^{w_r - (1 - c) * l} = 2^{-1/50} > 1 / 2`, failing to guarantee rounding error `< 1 / 2`. -/
theorem theorem2_line346_counterexample :
    ∃ (w_r l : ℕ) (c : ℝ),
      0 < c ∧ c < 1 ∧
      (w_r : ℝ) / (1 - c) + 1 < (l : ℝ) ∧
      (1 / 2 : ℝ) < (2 : ℝ) ^ ((w_r : ℝ) - (1 - c) * (l : ℝ)) := by
  refine ⟨1, 102, 99 / 100, by norm_num, by norm_num, by norm_num, ?_⟩
  push_cast
  have hexp : (-1 : ℝ) < (1 : ℝ) - (1 - 99 / 100) * (102 : ℝ) := by norm_num
  calc (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) := by norm_num
    _ < (2 : ℝ) ^ ((1 : ℝ) - (1 - 99 / 100) * (102 : ℝ)) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hexp

end WitnessPadding

end Papers.arxiv_2411_02602
