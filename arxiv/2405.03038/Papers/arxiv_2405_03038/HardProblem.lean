module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Everett, "On the use of dynamical
   systems in cryptography", arXiv:2405.03038, https://arxiv.org/abs/2405.03038. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Computational.OneWay
public import CslibFrontier.Crypto.Computational.PseudorandomGenerator
public import CslibFrontier.Foundations.Data.BitString.List.Binary
public import CslibFrontier.Foundations.Data.BitString.List.Operations
public import Papers.arxiv_2405_03038.CryptoDefs
public import Papers.arxiv_2405_03038.DynamicsDefs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Tactic.PPT
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Papers.arxiv_2405_03038.TentMapAttack

/-!
# Section 4: Candidate One-Way Function from Parallel Chaotic Dynamics

Formalizes Section 4 (, `main.tex:392-438`) of *On the use of dynamical systems in
cryptography* (`arXiv:2405.03038`):

- `parallelMinIndex`: the parallel argmin map `h^i(x₀, …, x_{N-1}) = argmin_r f^[i](x_r)`
  (Eqs. (7)–(8), `main.tex:402-417`), with canonical least-index tie-breaking, strict-minimum
  uniqueness, and invariance under strictly increasing topological conjugacy.
- `parallelMinOutput`, `parallelMinCandidate`: the length-`m · l` binary output string
  `h^1(x) ‖ h^2(x) ‖ … ‖ h^l(x)` (`main.tex:400-422`) and its expansion property when
  `l > n N / m`.
- `Question1` (Problem 1  and Open Question ,
  `main.tex:420-428`): existence of a PPT inverter solving Problem 1 with non-negligible
  probability.
- `oneWay_of_not_question1`, `exists_prg_of_not_question1` (`main.tex:430`): a negative answer
  to Question 1 for a polynomial-time computable candidate `H` yields `Cslib.Crypto.OneWay H`
  and hence a provably secure `Cslib.Crypto.PseudorandomGenerator` of arbitrary polynomial-time
  stretch; conversely `question1_id` witnesses that `Question1` holds unconditionally when `f = id`
  (showing that chaos — not surjectivity alone — is necessary in Section 4).
- `tentMap_two_parallelMinIndex_collapse`, `tentMap_two_parallelMinOutput_tail_false`,
  `tentMap_two_parallelMinOutput_not_injective`: exact dyadic collapse of `tentMap 2` causes
  all symbols after step `n` to collapse to `0`, making `parallelMinOutput (tentMap 2) m n l`
  non-injective for every `m : ℕ`, `n ≥ 1`, and `l : ℕ`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2405_03038

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

/-! ### Parallel argmin map `h` and iterates `h^i` (Eqs. (7)–(8), `main.tex:400-417`) -/

/-- The `i`-th parallel argmin map `h^i(x₀, …, x_{N-1}) ∈ Fin N` returning the least index `r`
minimizing `f^[i] (x r)` (Eqs. (7)–(8), `main.tex:402-417`). -/
noncomputable def parallelMinIndex {N : ℕ} (hN : 0 < N) (f : ℝ → ℝ) (i : ℕ)
    (x : Fin N → ℝ) : Fin N := by
  classical
  have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  let S := Finset.univ.filter fun r : Fin N => ∀ j : Fin N, f^[i] (x r) ≤ f^[i] (x j)
  have hSne : S.Nonempty := by
    obtain ⟨r, _, hr⟩ :=
      Finset.exists_min_image Finset.univ (fun j : Fin N => f^[i] (x j)) hne
    exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, fun j => hr j (Finset.mem_univ j)⟩⟩
  exact S.min' hSne

/-- `parallelMinIndex hN f i x` achieves the global minimum of `r ↦ f^[i] (x r)` over `Fin N`
(Eqs. (7)–(8), `main.tex:402-417`). -/
theorem parallelMinIndex_isMin {N : ℕ} (hN : 0 < N) (f : ℝ → ℝ) (i : ℕ)
    (x : Fin N → ℝ) (j : Fin N) :
    f^[i] (x (parallelMinIndex hN f i x)) ≤ f^[i] (x j) := by
  classical
  have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  let S := Finset.univ.filter fun r : Fin N => ∀ k : Fin N, f^[i] (x r) ≤ f^[i] (x k)
  have hSne : S.Nonempty := by
    obtain ⟨r, _, hr⟩ :=
      Finset.exists_min_image Finset.univ (fun k : Fin N => f^[i] (x k)) hne
    exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, fun k => hr k (Finset.mem_univ k)⟩⟩
  have hmem : parallelMinIndex hN f i x ∈ S := Finset.min'_mem S hSne
  exact (Finset.mem_filter.mp hmem).2 j

/-- Canonical least-index tie-breaking: `parallelMinIndex` is at most any minimizing index `r`. -/
theorem parallelMinIndex_le_of_isMin {N : ℕ} (hN : 0 < N) (f : ℝ → ℝ) (i : ℕ)
    (x : Fin N → ℝ) {r : Fin N} (hr : ∀ j : Fin N, f^[i] (x r) ≤ f^[i] (x j)) :
    parallelMinIndex hN f i x ≤ r := by
  classical
  unfold parallelMinIndex
  exact Finset.min'_le _ r (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩)

/-- Whenever `r` is the strict unique minimizer of `f^[i] (x ·)`, `parallelMinIndex` equals `r`. -/
theorem parallelMinIndex_eq_of_strictMin {N : ℕ} (hN : 0 < N) (f : ℝ → ℝ) (i : ℕ)
    (x : Fin N → ℝ) {r : Fin N} (hr : ∀ j : Fin N, j ≠ r → f^[i] (x r) < f^[i] (x j)) :
    parallelMinIndex hN f i x = r := by
  by_contra hne
  have hlt := hr (parallelMinIndex hN f i x) hne
  have hle := parallelMinIndex_isMin hN f i x r
  linarith

/-- If all `f^[i] (x j)` are equal, canonical tie-breaking selects index `0`. -/
theorem parallelMinIndex_eq_zero_of_const {N : ℕ} (hN : 0 < N) (f : ℝ → ℝ) (i : ℕ)
    (x : Fin N → ℝ) {c : ℝ} (hc : ∀ j : Fin N, f^[i] (x j) = c) :
    parallelMinIndex hN f i x = ⟨0, hN⟩ := by
  have hle : parallelMinIndex hN f i x ≤ ⟨0, hN⟩ :=
    parallelMinIndex_le_of_isMin hN f i x fun j => by rw [hc ⟨0, hN⟩, hc j]
  exact Fin.ext (Nat.le_zero.mp hle)

/-- Order-preserving conjugacy invariance: if `φ` is strictly increasing and conjugates `f` to `f'`
(`φ (f t) = f' (φ t)`), then `parallelMinIndex` is invariant under `φ`. -/
theorem parallelMinIndex_conj_strictMono {N : ℕ} (hN : 0 < N) {f f' φ : ℝ → ℝ}
    (hφ : StrictMono φ) (hconj : ∀ t, φ (f t) = f' (φ t)) (i : ℕ) (x : Fin N → ℝ) :
    parallelMinIndex hN f' i (fun r => φ (x r)) = parallelMinIndex hN f i x := by
  have hiter : ∀ k t, φ (f^[k] t) = f'^[k] (φ t) := by
    intro k
    induction k with
    | zero => intro t; rfl
    | succ k ih =>
      intro t
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hconj, ih]
  have hmin1 : ∀ j : Fin N, f'^[i] (φ (x (parallelMinIndex hN f i x))) ≤ f'^[i] (φ (x j)) := by
    intro j
    rw [← hiter, ← hiter]
    exact hφ.monotone (parallelMinIndex_isMin hN f i x j)
  have hmin2 : ∀ j : Fin N,
      f^[i] (x (parallelMinIndex hN f' i (fun r => φ (x r)))) ≤ f^[i] (x j) := by
    intro j
    have h := parallelMinIndex_isMin hN f' i (fun r => φ (x r)) j
    rw [← hiter, ← hiter] at h
    exact hφ.le_iff_le.mp h
  exact le_antisymm
    (parallelMinIndex_le_of_isMin hN f' i (fun r => φ (x r)) hmin1)
    (parallelMinIndex_le_of_isMin hN f i x hmin2)

/-! ### Candidate one-way function, Problem 1, and Question 1 (`main.tex:400-430`) -/

/-- The length-`m · l` binary output string `h^1(x) ‖ h^2(x) ‖ … ‖ h^l(x)` produced from
`N = 2^m` binary `n`-bit initial conditions (`main.tex:400-422`). -/
noncomputable def parallelMinOutput (f : ℝ → ℝ) (m n l : ℕ)
    (x : Fin (2 ^ m) → List Bool) : List Bool :=
  (List.range l).flatMap fun i =>
    (BitString.lowBits m
      (parallelMinIndex (Nat.two_pow_pos m) f (i + 1)
        (fun r => dyadicPoint n (BitString.binaryValue (x r)))).1).reverse

/-- `parallelMinOutput f m n l x` has exact bit length `m * l` (`main.tex:421`). -/
@[simp]
theorem length_parallelMinOutput (f : ℝ → ℝ) (m n l : ℕ)
    (x : Fin (2 ^ m) → List Bool) :
    (parallelMinOutput f m n l x).length = m * l := by
  simp only [parallelMinOutput, List.length_flatMap, List.length_reverse,
    BitString.length_lowBits, List.map_const', List.length_range, List.sum_replicate,
    smul_eq_mul, Nat.mul_comm]

/-- Flat binary-string formulation of the Problem 1 candidate map (`main.tex:420-422`):
given a flat input word `w` of `2^m` consecutive `n`-bit blocks (with `n = w.length / 2^m`),
output `h^1(x) ‖ … ‖ h^{l n}(x)` of length `m * l n`. -/
noncomputable def parallelMinCandidate (f : ℝ → ℝ) (m : ℕ) (l : ℕ → ℕ)
    (w : List Bool) : List Bool :=
  let n := w.length / 2 ^ m
  parallelMinOutput f m n (l n) (fun r => BitString.listRow n r.1 w)

/-- On an input word of length `n * 2^m`, `parallelMinCandidate f m l w` has length `m * l n`. -/
theorem length_parallelMinCandidate (f : ℝ → ℝ) (m : ℕ) (l : ℕ → ℕ)
    {n : ℕ} {w : List Bool} (hw : w.length = n * 2 ^ m) :
    (parallelMinCandidate f m l w).length = m * l n := by
  have hdiv : w.length / 2 ^ m = n := by
    rw [hw, Nat.mul_div_cancel n (Nat.two_pow_pos m)]
  simp only [parallelMinCandidate, hdiv, length_parallelMinOutput]

/-- Expansion property of Problem 1 (`main.tex:421`): whenever `n * 2^m < m * l n`
(i.e. `l n > n N / m`), `parallelMinCandidate f m l` strictly expands `n * 2^m`-bit inputs. -/
theorem parallelMinCandidate_stretches (f : ℝ → ℝ) (m : ℕ) (l : ℕ → ℕ)
    {n : ℕ} {w : List Bool} (hw : w.length = n * 2 ^ m) (hstretch : n * 2 ^ m < m * l n) :
    w.length < (parallelMinCandidate f m l w).length := by
  rw [hw, length_parallelMinCandidate f m l hw]
  exact hstretch

/-- **Open Question 1 (, `main.tex:426-428`)**:
Does there exist a PPT inverter solving Problem 1 (`parallelMinCandidate f m l`) with
non-negligible success probability? -/
def Question1 (f : ℝ → ℝ) (m : ℕ) (l : ℕ → ℕ) : Prop :=
  ∃ A : Inverter, IsPPT encBits A ∧
    ¬ Negligible (fun n =>
      Game.succProbability (ProbComp.eval (inversionGame (parallelMinCandidate f m l) A n)))

/-- Characterization of `Question1`. -/
theorem question1_iff (f : ℝ → ℝ) (m : ℕ) (l : ℕ → ℕ) :
    Question1 f m l ↔
      ∃ A : Inverter, IsPPT encBits A ∧
        ¬ Negligible (fun n =>
          Game.succProbability
            (ProbComp.eval (inversionGame (parallelMinCandidate f m l) A n))) :=
  Iff.rfl

/-- **Section 4 implication (`main.tex:430`)**: if `parallelMinCandidate f m l` is polynomial-time
computable and Question 1 has a negative answer, then `parallelMinCandidate f m l` is a one-way
function (`Cslib.Crypto.OneWay`). -/
theorem oneWay_of_not_question1 {f : ℝ → ℝ} {m : ℕ} {l : ℕ → ℕ}
    (hpoly : IsPolyTime (parallelMinCandidate f m l))
    (hneg : ¬ Question1 f m l) :
    IsOWF (parallelMinCandidate f m l) := by
  refine OneWay.of_inversion_negligible hpoly fun A hPPT => ?_
  by_contra hnot
  exact hneg ⟨A, hPPT, hnot⟩

/-- **Section 4 PRG consequence (`main.tex:430`)**: under polynomial-time computability and a
negative answer to Question 1, there exists a provably secure pseudorandom generator with
arbitrary polynomial-time stretch `n + count n`. -/
theorem exists_prg_of_not_question1 {f : ℝ → ℝ} {m : ℕ} {l count : ℕ → ℕ}
    (hpoly : IsPolyTime (parallelMinCandidate f m l))
    (hneg : ¬ Question1 f m l)
    (hcount : ComputableInPolyTime count encUnary encUnary)
    (hpos : ∀ n, 0 < count n) :
    ∃ G : List Bool → List Bool, IsPRG G (fun n => n + count n) :=
  exists_prg_of_owf (oneWay_of_not_question1 hpoly hneg) hcount hpos

private theorem binaryValue_replicate_false (k : ℕ) :
    BitString.binaryValue (List.replicate k false) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ', BitString.binaryValue_snoc, ih]
    rfl

private theorem binaryValue_cons_true_pos (xs : List Bool) :
    0 < BitString.binaryValue (true :: xs) := by
  induction xs using List.reverseRecOn with
  | nil => decide
  | append_singleton ys b ih =>
    rw [← List.cons_append, BitString.binaryValue_snoc]
    omega

private theorem parallelMinCandidate_id_eq (l : ℕ → ℕ) (w : List Bool) :
    let k := w.length / 2
    parallelMinCandidate id 1 l w =
      List.replicate (l k)
        (decide (BitString.binaryValue (BitString.listRow k 1 w) <
          BitString.binaryValue (BitString.listRow k 0 w))) := by
  intro k
  have hpow : (2 : ℕ) ^ 1 = 2 := rfl
  have hstep : ∀ i : ℕ,
      (parallelMinIndex (Nat.two_pow_pos 1) id (i + 1)
        (fun r => dyadicPoint k (BitString.binaryValue (BitString.listRow k r.1 w)))).1 =
      if BitString.binaryValue (BitString.listRow k 1 w) <
          BitString.binaryValue (BitString.listRow k 0 w) then 1 else 0 := by
    intro i
    split_ifs with hlt
    · have hltR :
          dyadicPoint k (BitString.binaryValue (BitString.listRow k 1 w)) <
            dyadicPoint k (BitString.binaryValue (BitString.listRow k 0 w)) :=
        dyadicPoint_lt_iff.mpr hlt
      have hidx := parallelMinIndex_eq_of_strictMin (Nat.two_pow_pos 1) id (i + 1)
        (fun r => dyadicPoint k (BitString.binaryValue (BitString.listRow k r.1 w)))
        (r := ⟨1, by decide⟩) fun j hj => by
          fin_cases j
          · simpa [Function.iterate_id] using hltR
          · exact absurd rfl hj
      exact congrArg Fin.val hidx
    · have hleR :
          dyadicPoint k (BitString.binaryValue (BitString.listRow k 0 w)) ≤
            dyadicPoint k (BitString.binaryValue (BitString.listRow k 1 w)) :=
        dyadicPoint_le_iff.mpr (Nat.le_of_not_lt hlt)
      have hle :
          parallelMinIndex (Nat.two_pow_pos 1) id (i + 1)
            (fun r => dyadicPoint k (BitString.binaryValue (BitString.listRow k r.1 w))) ≤
            ⟨0, by decide⟩ :=
        parallelMinIndex_le_of_isMin (Nat.two_pow_pos 1) id (i + 1) _ fun j => by
          fin_cases j
          · exact le_rfl
          · simpa [Function.iterate_id] using hleR
      exact Nat.le_zero.mp hle
  unfold parallelMinCandidate parallelMinOutput
  simp only [hpow]
  have hblk : ∀ i : ℕ,
      (BitString.lowBits 1
        (parallelMinIndex (Nat.two_pow_pos 1) id (i + 1)
          (fun r => dyadicPoint k (BitString.binaryValue (BitString.listRow k r.1 w)))).1).reverse =
      [decide (BitString.binaryValue (BitString.listRow k 1 w) <
        BitString.binaryValue (BitString.listRow k 0 w))] := by
    intro i
    rw [hstep i]
    split_ifs with hlt
    · simp [hlt, BitString.lowBits]
    · simp [hlt, BitString.lowBits]
  have hcongr :
      (List.range (l k)).flatMap (fun i =>
        (BitString.lowBits 1
          (parallelMinIndex (Nat.two_pow_pos 1) id (i + 1)
            (fun r =>
              dyadicPoint k (BitString.binaryValue (BitString.listRow k r.1 w)))).1).reverse) =
      (List.range (l k)).flatMap (fun _ =>
        [decide (BitString.binaryValue (BitString.listRow k 1 w) <
          BitString.binaryValue (BitString.listRow k 0 w))]) :=
    List.flatMap_congr fun i _ => hblk i
  rw [hcongr]
  generalize b : decide (BitString.binaryValue (BitString.listRow k 1 w) <
    BitString.binaryValue (BitString.listRow k 0 w)) = bit
  induction l k with
  | zero => rfl
  | succ d ihd =>
    rw [List.range_succ, List.flatMap_append, ihd, List.flatMap_singleton, List.replicate_succ']

/-- **Non-vacuity and necessity of chaos for `Question1` (`main.tex:400, 426-428`)**: for the
surjective non-chaotic identity map `f = id` and `m = 1` (`N = 2`), `Question1 id 1 l` holds
unconditionally for every stretch `l : ℕ → ℕ`, via an explicit 1-step PPT inverter with success
probability `1` at every security parameter. -/
theorem question1_id (l : ℕ → ℕ) : Question1 id 1 l := by
  let inv : ℕ → List Bool → List Bool := fun n word =>
    BitString.lowBits n (if word.getD 0 false then 1 else 0)
  have hpoly : ComputableInPolyTime (fun p : ℕ × List Bool => inv p.1 p.2)
      (encPair encUnary encBits) encBits := by
    have hp := ComputableInPolyTime.id' (encIn := encPair encUnary encBits)
    have hbit : ComputableInPolyTime (fun p : ℕ × List Bool => p.2.getD 0 false)
        (encPair encUnary encBits) encBool := by fun_prop
    have hval : ComputableInPolyTime
        (fun p : ℕ × List Bool => if p.2.getD 0 false then (1 : ℕ) else 0)
        (encPair encUnary encBits) encNat :=
      ComputableInPolyTime.ite' hbit (.const 1) (.const 0)
    exact ComputableInPolyTime.bitsLow hp.fst' hval
  have hPPT : IsPPT encBits (fun n y => pure (inv n y)) := by
    ppt
  have hinv : ∀ w : List Bool,
      parallelMinCandidate id 1 l (inv w.length (parallelMinCandidate id 1 l w)) =
        parallelMinCandidate id 1 l w := by
    intro w
    set k := w.length / 2
    set out := parallelMinCandidate id 1 l w
    have hout : out = List.replicate (l k)
        (decide (BitString.binaryValue (BitString.listRow k 1 w) <
          BitString.binaryValue (BitString.listRow k 0 w))) :=
      parallelMinCandidate_id_eq l w
    have hlen_inv : (inv w.length out).length = w.length :=
      BitString.length_lowBits _ _
    have h2 : parallelMinCandidate id 1 l (inv w.length out) =
        List.replicate (l k)
          (decide (BitString.binaryValue (BitString.listRow k 1 (inv w.length out)) <
            BitString.binaryValue (BitString.listRow k 0 (inv w.length out)))) := by
      simpa [k, hlen_inv] using parallelMinCandidate_id_eq l (inv w.length out)
    refine h2.trans (Eq.trans ?_ hout.symm)
    cases hl : l k with
    | zero => rfl
    | succ d =>
      congr 1
      by_cases hlt : BitString.binaryValue (BitString.listRow k 1 w) <
          BitString.binaryValue (BitString.listRow k 0 w)
      · have hk_pos : 1 ≤ k := by
          by_contra hk0
          have hkeq : k = 0 := by omega
          simp [hkeq, BitString.listRow, BitString.binaryValue] at hlt
        have hhead : out.getD 0 false = true := by
          rw [hout, hl, decide_eq_true hlt]
          simp
        have hinv_eq : inv w.length out = BitString.lowBits w.length 1 := by
          dsimp only [inv]
          rw [hhead]
          rfl
        have hrow0 : BitString.listRow k 0 (inv w.length out) =
            true :: List.replicate (k - 1) false := by
          rw [hinv_eq]
          apply List.ext_getElem
          · simp; omega
          · intro j hj₁ hj₂
            have hj_lt : j < k := by simpa using hj₁
            rw [BitString.getElem_listRow hj_lt, Nat.zero_mul, zero_add]
            have hjn : j < (BitString.lowBits w.length 1).length := by
              rw [BitString.length_lowBits]; omega
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjn, Option.getD_some]
            simp only [BitString.lowBits, List.getElem_map, List.getElem_range]
            cases j with
            | zero => rfl
            | succ j' =>
              simp [Nat.testBit_succ]
        have hrow1 : BitString.listRow k 1 (inv w.length out) = List.replicate k false := by
          rw [hinv_eq]
          apply List.ext_getElem
          · simp
          · intro j hj₁ hj₂
            have hj_lt : j < k := by simpa using hj₁
            rw [BitString.getElem_listRow hj_lt]
            have hjn : 1 * k + j < (BitString.lowBits w.length 1).length := by
              rw [BitString.length_lowBits]; omega
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjn, Option.getD_some]
            simp only [BitString.lowBits, List.getElem_map, List.getElem_range,
              List.getElem_replicate]
            have hm : 1 * k + j = (k - 1 + j) + 1 := by omega
            rw [hm]
            simp [Nat.testBit_succ]
        have hlt' : BitString.binaryValue (BitString.listRow k 1 (inv w.length out)) <
            BitString.binaryValue (BitString.listRow k 0 (inv w.length out)) := by
          rw [hrow0, hrow1, binaryValue_replicate_false]
          exact binaryValue_cons_true_pos _
        rw [decide_eq_true hlt, decide_eq_true hlt']
      · have hhead : out.getD 0 false = false := by
          rw [hout, hl, decide_eq_false hlt]
          simp
        have hinv_eq : inv w.length out = BitString.lowBits w.length 0 := by
          dsimp only [inv]
          rw [hhead]
          rfl
        have hrow : ∀ r : ℕ,
            BitString.listRow k r (inv w.length out) = List.replicate k false := by
          intro r
          rw [hinv_eq]
          apply List.ext_getElem
          · simp
          · intro j hj₁ hj₂
            have hj_lt : j < k := by simpa using hj₁
            rw [BitString.getElem_listRow hj_lt]
            simp only [List.getD_eq_getElem?_getD, List.getElem_replicate]
            by_cases hjn : r * k + j < w.length
            · rw [List.getElem?_eq_getElem (by simpa [BitString.length_lowBits] using hjn)]
              simp [BitString.lowBits]
            · rw [List.getElem?_eq_none
                (by simpa [BitString.length_lowBits] using Nat.le_of_not_lt hjn)]
              rfl
        have hnot' : ¬ BitString.binaryValue (BitString.listRow k 1 (inv w.length out)) <
            BitString.binaryValue (BitString.listRow k 0 (inv w.length out)) := by
          rw [hrow 0, hrow 1, binaryValue_replicate_false]
          exact Nat.lt_irrefl 0
        rw [decide_eq_false hlt, decide_eq_false hnot']
  refine ⟨fun n y => pure (inv n y), hPPT, ?_⟩
  have hsucc : (fun n => Game.succProbability
      (ProbComp.eval (inversionGame (parallelMinCandidate id 1 l)
        (fun n y => pure (inv n y)) n))) = fun _ => 1 := by
    funext n
    rw [Game.succProbability,
      eval_inversionGame_of_rightInverse (parallelMinCandidate id 1 l) inv hinv n,
      PMF.pure_apply_self, ENNReal.toNNReal_one]
  rw [hsucc]
  exact not_negligible_const one_ne_zero

/-! ### Exact dyadic collapse of `tentMap 2` in Problem 1 -/

/-- When Problem 1 is instantiated with `f = tentMap 2` on exact `n`-bit dyadic rationals,
every iterate from step `n + 1` onward collapses identically to `0`, so `parallelMinIndex`
collapses to index `0`. -/
theorem tentMap_two_parallelMinIndex_collapse {N n i : ℕ} (hN : 0 < N)
    {x : Fin N → ℝ} (hx : ∀ r : Fin N, x r ∈ dyadicGrid n) (hi : n + 1 ≤ i) :
    parallelMinIndex hN (tentMap 2) i x = ⟨0, hN⟩ :=
  parallelMinIndex_eq_zero_of_const hN (tentMap 2) i x (c := 0) fun r =>
    tentMap_two_dyadic_collapse (hx r) hi

/-- Under exact dyadic `tentMap 2`, every output bit of `parallelMinOutput (tentMap 2) m n l x`
at position `j ≥ m * n` is `false`. -/
theorem tentMap_two_parallelMinOutput_tail_false (m n l : ℕ)
    {x : Fin (2 ^ m) → List Bool} (hx : ∀ r, (x r).length = n)
    {j : ℕ} (hj_ge : m * n ≤ j) (hj_lt : j < m * l) :
    (parallelMinOutput (tentMap 2) m n l x)[j]'(by simpa using hj_lt) = false := by
  have hm_pos : 0 < m := by
    by_contra hm0
    have hm_eq : m = 0 := Nat.eq_zero_of_not_pos hm0
    subst hm_eq
    simp at hj_lt
  have hzero_block : ∀ i ≥ n,
      (BitString.lowBits m
        (parallelMinIndex (Nat.two_pow_pos m) (tentMap 2) (i + 1)
          (fun r => dyadicPoint n (BitString.binaryValue (x r)))).1).reverse =
        List.replicate m false := by
    intro i hi
    have hcol :
        parallelMinIndex (Nat.two_pow_pos m) (tentMap 2) (i + 1)
          (fun r => dyadicPoint n (BitString.binaryValue (x r))) =
          ⟨0, Nat.two_pow_pos m⟩ :=
      tentMap_two_parallelMinIndex_collapse (Nat.two_pow_pos m)
        (fun r => dyadicPoint_mem_dyadicGrid
          (by rw [← hx r]; exact (BitString.binaryValue_lt_two_pow (x r)).le))
        (Nat.succ_le_succ hi)
    have hzero : Nat.testBit 0 = fun _ => false := funext Nat.zero_testBit
    rw [hcol, BitString.lowBits, hzero, List.map_const', List.length_range, List.reverse_replicate]
  have hprefix :
      parallelMinOutput (tentMap 2) m n l x =
        parallelMinOutput (tentMap 2) m n n x ++ List.replicate (m * (l - n)) false := by
    have hn_le : n ≤ l := by nlinarith
    have hrange : List.range l = List.range n ++ (List.range (l - n)).map (· + n) := by
      conv_lhs => rw [← Nat.add_sub_of_le hn_le]
      rw [List.range_add]
      congr 1
      apply List.ext_getElem
      · simp
      · intro k hk₁ hk₂
        simp [Nat.add_comm]
    unfold parallelMinOutput
    rw [hrange, List.flatMap_append]
    congr 1
    rw [List.flatMap_map]
    have hcongr :
        (List.range (l - n)).flatMap (fun k =>
          (BitString.lowBits m
            (parallelMinIndex (Nat.two_pow_pos m) (tentMap 2) (k + n + 1)
              (fun r => dyadicPoint n (BitString.binaryValue (x r)))).1).reverse) =
          (List.range (l - n)).flatMap (fun _ => List.replicate m false) := by
      refine List.flatMap_congr fun k _ => ?_
      exact hzero_block (k + n) (Nat.le_add_left n k)
    rw [hcongr]
    induction (l - n) with
    | zero => simp
    | succ d ihd =>
      rw [List.range_succ, List.flatMap_append, ihd, List.flatMap_singleton,
        List.replicate_append_replicate, Nat.mul_succ]
  have hlen_pref : (parallelMinOutput (tentMap 2) m n n x).length = m * n :=
    length_parallelMinOutput (tentMap 2) m n n x
  have hget :
      (parallelMinOutput (tentMap 2) m n n x ++ List.replicate (m * (l - n)) false)[j]'(by
          rw [← hprefix, length_parallelMinOutput]; exact hj_lt) =
        false := by
    rw [List.getElem_append_right (by omega)]
    simp
  simpa [hprefix] using hget

/-- Under exact dyadic `tentMap 2`, `parallelMinOutput (tentMap 2) m n l` is never injective on
`Fin (2^m) → BitString n` whenever `1 ≤ n`: all bits after index `m * n` are constant `false`,
leaving at most `2^(m * n) < 2^(n * 2^m)` distinct outputs. -/
theorem tentMap_two_parallelMinOutput_not_injective {m n : ℕ} (hn : 1 ≤ n) (l : ℕ) :
    ¬ Function.Injective (fun x : Fin (2 ^ m) → BitString n =>
        parallelMinOutput (tentMap 2) m n l (fun r => List.ofFn (x r))) := by
  intro hinj
  let proj : (Fin (2 ^ m) → BitString n) → BitString (m * n) := fun x =>
    BitString.ofList (m * n) (parallelMinOutput (tentMap 2) m n l (fun r => List.ofFn (x r)))
  have hproj_inj : Function.Injective proj := by
    intro x y hxy
    apply hinj
    apply List.ext_getElem
    · simp
    · intro j hj₁ hj₂
      have hj_lt : j < m * l := by simpa using hj₁
      by_cases hjm : j < m * n
      · have hbit := congrFun hxy ⟨j, hjm⟩
        simp only [proj, BitString.ofList, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hj₁, List.getElem?_eq_getElem hj₂, Option.getD_some] at hbit
        exact hbit
      · have hj_ge : m * n ≤ j := Nat.le_of_not_lt hjm
        rw [tentMap_two_parallelMinOutput_tail_false m n l (fun _ => List.length_ofFn) hj_ge hj_lt,
          tentMap_two_parallelMinOutput_tail_false m n l (fun _ => List.length_ofFn) hj_ge hj_lt]
  have hcard := Fintype.card_le_of_injective proj hproj_inj
  simp only [BitString, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hcard
  have hmlt : m < 2 ^ m := Nat.lt_two_pow_self
  have hexp : m * n < n * 2 ^ m := by nlinarith
  have hpow : (2 ^ n) ^ (2 ^ m) = 2 ^ (n * 2 ^ m) := (Nat.pow_mul 2 n (2 ^ m)).symm
  rw [hpow] at hcard
  have hlt : 2 ^ (m * n) < 2 ^ (n * 2 ^ m) := Nat.pow_lt_pow_right (by decide) hexp
  omega

end Papers.arxiv_2405_03038
