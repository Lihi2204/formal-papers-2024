module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joon Soo Yoo, Mi Yeon Hong, Ji Won Heo,
   Kang Hoon Lee, Ji Won Yoon, "Fast Private Location-based Information Retrieval Over the
   Torus", arXiv:2407.19871, https://arxiv.org/abs/2407.19871. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_19871.Comparison

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# LocPIR Circuit, Bitwise Masking, HomAddXOR, Complexity, and Source Notes

Formalizes Sections 4.3–4.4 and Section 5.2 of `arXiv:2407.19871`:
* Algorithm 4 (`bitwiseAND`, `alg:bitAND`, `main.tex:380-394`),
* Algorithm 5 (`HomAddXOR`, `alg:homxor`, `main.tex:419-438`),
* Algorithm 3 (`LocPIR`, `alg:locpir`, `main.tex:337-374`),
* End-to-end homomorphic correctness over `UnitAddCircle` composed with Algorithm 1 (`Preprocess`),
* Exact bootstrapped gate counts, parallel depth, and Section 5.2 complexity analysis
  (`main.tex:522,557`),
* Compiling counterexamples for three compiled-source discrepancies documented in `README.md`
  `## Formalization Notes`:
  1. Swapped `HomCompLE` arguments in Algorithm 3 lines 347 & 351 (`boxValidateLiteralCircuit`),
  2. Wrong assignment target `S_i[j]` instead of `S[j]` in Algorithm 5 line 430
     (`homAddXorLiteral`),
  3. Combined validation gate count `N * (m + 3)` vs. `O(N + m)` in Section 5.2 (`main.tex:522`).

## Main definitions

* `bitwiseAndCircuit`, `xorVecCircuit`, `homAddXorCircuit`: Algorithms 4 and 5 as
  `Cslib.Circuits.Circuit tfheSignature` circuits.
* `boxValidateCircuit`, `locPIRCircuit`: Algorithm 3 (`LocPIR`) with repaired `HomCompLE`
  operand order and accumulator assignment.
* `boxValidateLiteralCircuit`, `homAddXorLiteral`: literal compiled-TeX versions used for the
  formalization-note counterexamples.

## Main results

* `eval_bitwiseAndCircuit_bool`, `eval_homAddXorCircuit_bool_of_unique`: correctness of
  Algorithms 4 and 5.
* `eval_locPIRCircuit_bool_of_mem`, `eval_locPIRCircuit_bool_of_not_mem`: plaintext correctness
  of `LocPIR` for pairwise disjoint bounding boxes.
* `locPIR_end_to_end_of_mem`, `locPIR_end_to_end_of_not_mem`: full homomorphic protocol
  correctness over `UnitAddCircle` starting from Algorithm 1 (`preprocessTable`).
* `circuitBootCost_locPIRCircuit`, `bootCost_locPIRCircuit_bounds`, `depthWith_locPIRCircuit_le`:
  exact `N * (12 * l + 2 * m + 3)` bootstrapped gate count, `Θ(N(l + m))` total bound, and
  `3 * l + 3 + N` parallel bootstrapping depth.
* `boxValidateLiteral_counterexample_interior`, `boxValidateLiteral_counterexample_exterior`,
  `homAddXorLiteral_counterexample`, `validation_stage_not_add_linear`: counterexample theorems
  under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2407_19871

/-! ### Algorithm 4: `bitwiseAND` (`alg:bitAND`, `main.tex:380-394`) -/

/-- Wire map selecting `(flag, Fin.init s)` from `Fin (1 + (m + 1))`. -/
private def bitAndInitMap (m : ℕ) : Fin (1 + m) → Fin (1 + (m + 1)) :=
  Fin.append (fun _ ↦ 0) (fun i ↦ Fin.natAdd 1 i.castSucc)

/-- Wire map selecting `(flag, s (Fin.last m))` from `Fin (1 + (m + 1))`. -/
private def bitAndLastMap (m : ℕ) : Fin 2 → Fin (1 + (m + 1)) :=
  ![0, Fin.natAdd 1 (Fin.last m)]

/-- Algorithm 4 (`bitwiseAND`, `alg:bitAND`, `main.tex:380-394`): ANDs a 1-bit flag `ct` against
each of `m` service bits `c[0..m-1]` in parallel. -/
def bitwiseAndCircuit : (m : ℕ) → Cslib.Circuits.Circuit tfheSignature (1 + m) m
  | 0 => Cslib.Circuits.Circuit.wiring tfheSignature Fin.elim0
  | m + 1 =>
    ((bitwiseAndCircuit m).mapInputs (bitAndInitMap m)).append
      (andCircuit.mapInputs (bitAndLastMap m))

private theorem append_comp_bitAndInitMap {U : Type*} {m : ℕ} (f : U) (s : Fin (m + 1) → U) :
    Fin.append ![f] s ∘ bitAndInitMap m = Fin.append ![f] (Fin.init s) := by
  funext i
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
  · have hj : j = 0 := Subsingleton.elim j 0
    subst hj
    have h0 : (0 : Fin (1 + (m + 1))) = Fin.castAdd (m + 1) 0 := rfl
    simp only [Function.comp_apply, bitAndInitMap, Fin.append_left, h0]
  · simp only [Function.comp_apply, bitAndInitMap, Fin.append_right, Fin.init]

/-- Plaintext evaluation of Algorithm 4 (`bitwiseAND`, `main.tex:383,396`): outputs `s` when
`f = true` and `0` when `f = false`. -/
theorem eval_bitwiseAndCircuit_bool {m : ℕ} (f : Bool) (s : Cslib.BitString m) :
    (bitwiseAndCircuit m).eval tfheBoolInterp (Fin.append ![f] s) =
      fun j ↦ f && s j := by
  induction m with
  | zero =>
    funext j
    exact j.elim0
  | succ m ih =>
    funext j
    cases j using Fin.lastCases with
    | last =>
      have hlast : Fin.last m = Fin.natAdd m 0 := by ext; simp
      rw [hlast]
      simp only [bitwiseAndCircuit, Cslib.Circuits.Circuit.eval_append, Fin.append_right,
        Cslib.Circuits.Circuit.eval_mapInputs, eval_andCircuit_bool, Function.comp_apply]
      have h0 : bitAndLastMap m 0 = Fin.castAdd (m + 1) 0 := rfl
      have h1 : bitAndLastMap m 1 = Fin.natAdd 1 (Fin.last m) := rfl
      rw [h0, h1, Fin.append_left, Fin.append_right]
      have hidx : Fin.natAdd m (0 : Fin 1) = Fin.last m := hlast.symm
      rw [hidx]
      rfl
    | cast j' =>
      have hcast : j'.castSucc = Fin.castAdd 1 j' := rfl
      rw [hcast]
      simp only [bitwiseAndCircuit, Cslib.Circuits.Circuit.eval_append, Fin.append_left,
        Cslib.Circuits.Circuit.eval_mapInputs, append_comp_bitAndInitMap, ih (Fin.init s)]
      rfl

/-- Exact bootstrapped gate count of Algorithm 4 (`bitwiseAND`) is `m` (`main.tex:385-388`). -/
@[simp]
theorem circuitBootCost_bitwiseAndCircuit (m : ℕ) :
    circuitBootCost (bitwiseAndCircuit m) = m := by
  induction m with
  | zero => simp [bitwiseAndCircuit]
  | succ m ih =>
    simp only [bitwiseAndCircuit, circuitBootCost_append, circuitBootCost_mapInputs,
      circuitBootCost_andCircuit, ih]

/-- Weighted parallel bootstrapping depth of `bitwiseAND` is at most `1` (all `m` gates run
concurrently, `main.tex:559`). -/
theorem depthWith_bitwiseAndCircuit_le (m : ℕ) :
    (bitwiseAndCircuit m).depthWith opBootCost ≤ 1 := by
  induction m with
  | zero =>
    simp [bitwiseAndCircuit]
  | succ m ih =>
    have happ := Cslib.Circuits.Circuit.depthWith_append_le opBootCost
      ((bitwiseAndCircuit m).mapInputs (bitAndInitMap m))
      (andCircuit.mapInputs (bitAndLastMap m))
    rw [depthWith_mapInputs, depthWith_mapInputs, depthWith_andCircuit, opBootCost_and] at happ
    change (((bitwiseAndCircuit m).mapInputs (bitAndInitMap m)).append
      (andCircuit.mapInputs (bitAndLastMap m))).depthWith opBootCost ≤ 1
    omega

/-- End-to-end homomorphic correctness of Algorithm 4 (`bitwiseAND`) over `UnitAddCircle`. -/
theorem bitwiseAnd_hom_encrypts {n m : ℕ} {K : Cslib.BitString n} (boot : GateBootstrap n K)
    (f : Bool) (s : Cslib.BitString m) (ctf : TLWESample n) (cs : Fin m → TLWESample n)
    (hf : Encrypts K f (1 / 16) ctf) (hs : ∀ j, Encrypts K (s j) (1 / 16) (cs j)) :
    ∀ j, Encrypts K (f && s j) (1 / 16)
      ((bitwiseAndCircuit m).eval (tfheHomInterp boot) (Fin.append ![ctf] cs) j) := by
  have hxs : ∀ i : Fin (1 + m),
      Encrypts K (Fin.append ![f] s i) (1 / 16) (Fin.append ![ctf] cs i) := by
    intro i
    refine Fin.addCases (fun k ↦ ?_) (fun k ↦ ?_) i
    · have hk : k = 0 := Subsingleton.elim k 0
      subst hk
      simpa [Fin.append] using hf
    · simpa [Fin.append] using hs k
  intro j
  simpa [eval_bitwiseAndCircuit_bool] using
    eval_tfheHomInterp_encrypts boot (bitwiseAndCircuit m) (Fin.append ![f] s)
      (Fin.append ![ctf] cs) hxs j

/-- Decryption corollary for homomorphic `bitwiseAND`. -/
theorem bitwiseAnd_hom_decrypt {n m : ℕ} {K : Cslib.BitString n} (boot : GateBootstrap n K)
    (f : Bool) (s : Cslib.BitString m) (ctf : TLWESample n) (cs : Fin m → TLWESample n)
    (hf : Encrypts K f (1 / 16) ctf) (hs : ∀ j, Encrypts K (s j) (1 / 16) (cs j)) :
    ∀ j, decrypt K ((bitwiseAndCircuit m).eval (tfheHomInterp boot) (Fin.append ![ctf] cs) j) =
      (f && s j) :=
  fun j ↦ decrypt_eq_of_encrypts_sixteenth (bitwiseAnd_hom_encrypts boot f s ctf cs hf hs j)

/-! ### Bitwise Vector XOR and Algorithm 5 (`HomAddXOR`, `alg:homxor`, `main.tex:410-438`) -/

/-- Bitwise `HomXOR` of two `m`-bit vectors in parallel (`main.tex:367,413`). -/
def xorVecCircuit : (m : ℕ) → Cslib.Circuits.Circuit tfheSignature (m + m) m
  | 0 => Cslib.Circuits.Circuit.wiring tfheSignature Fin.elim0
  | m + 1 =>
    ((xorVecCircuit m).mapInputs (lowBitPairMap m)).append
      (xorCircuit.mapInputs (topBitPairMap m))

/-- Plaintext evaluation of `xorVecCircuit`. -/
theorem eval_xorVecCircuit_bool {m : ℕ} (a b : Cslib.BitString m) :
    (xorVecCircuit m).eval tfheBoolInterp (Fin.append a b) = fun j ↦ xor (a j) (b j) := by
  induction m with
  | zero =>
    funext j
    exact j.elim0
  | succ m ih =>
    funext j
    cases j using Fin.lastCases with
    | last =>
      have hlast : Fin.last m = Fin.natAdd m 0 := by ext; simp
      rw [hlast]
      simp only [xorVecCircuit, Cslib.Circuits.Circuit.eval_append, Fin.append_right,
        Cslib.Circuits.Circuit.eval_mapInputs, eval_xorCircuit_bool, Function.comp_apply,
        topBitPairMap_zero, topBitPairMap_one, Fin.append_left]
      have hidx : Fin.natAdd m (0 : Fin 1) = Fin.last m := hlast.symm
      rw [hidx]
    | cast j' =>
      have hcast : j'.castSucc = Fin.castAdd 1 j' := rfl
      rw [hcast]
      simp only [xorVecCircuit, Cslib.Circuits.Circuit.eval_append, Fin.append_left,
        Cslib.Circuits.Circuit.eval_mapInputs, append_comp_lowBitPairMap, ih (Fin.init a)]
      rfl

/-- Exact bootstrapped gate count of `xorVecCircuit m` is `m`. -/
@[simp]
theorem circuitBootCost_xorVecCircuit (m : ℕ) :
    circuitBootCost (xorVecCircuit m) = m := by
  induction m with
  | zero => simp [xorVecCircuit]
  | succ m ih =>
    simp only [xorVecCircuit, circuitBootCost_append, circuitBootCost_mapInputs,
      circuitBootCost_xorCircuit, ih]

/-- Weighted bootstrapping depth of `xorVecCircuit m` is at most `1`. -/
theorem depthWith_xorVecCircuit_le (m : ℕ) :
    (xorVecCircuit m).depthWith opBootCost ≤ 1 := by
  induction m with
  | zero => simp [xorVecCircuit]
  | succ m ih =>
    have happ := Cslib.Circuits.Circuit.depthWith_append_le opBootCost
      ((xorVecCircuit m).mapInputs (lowBitPairMap m))
      (xorCircuit.mapInputs (topBitPairMap m))
    rw [depthWith_mapInputs, depthWith_mapInputs, depthWith_xorCircuit, opBootCost_xor] at happ
    change (((xorVecCircuit m).mapInputs (lowBitPairMap m)).append
      (xorCircuit.mapInputs (topBitPairMap m))).depthWith opBootCost ≤ 1
    omega

/-- Pack an `N × m` table `T : Fin N → Fin m → U` into a flat vector `Fin (m * N) → U`. -/
def packTable {U : Type*} : {N m : ℕ} → (Fin N → Fin m → U) → (Fin (m * N) → U)
  | 0, _, _ => Fin.elim0
  | N + 1, _, T => Fin.append (packTable (fun i : Fin N ↦ T i.castSucc)) (T (Fin.last N))

/-- Constant all-`false` `m`-bit circuit (`0` inputs, `m` outputs, `0` bootstraps). -/
def zeroVecCircuit (m : ℕ) : Cslib.Circuits.Circuit tfheSignature 0 m :=
  (constCircuit false).comapOutputs (fun _ ↦ 0)

@[simp]
theorem eval_zeroVecCircuit_bool (m : ℕ) (x : Fin 0 → Bool) :
    (zeroVecCircuit m).eval tfheBoolInterp x = fun _ ↦ false := by
  funext j
  simp [zeroVecCircuit]

@[simp]
theorem circuitBootCost_zeroVecCircuit (m : ℕ) :
    circuitBootCost (zeroVecCircuit m) = 0 := by
  simp [zeroVecCircuit]

@[simp]
theorem depthWith_zeroVecCircuit (m : ℕ) :
    (zeroVecCircuit m).depthWith opBootCost = 0 := by
  have h := depthWith_comapOutputs_le opBootCost (fun _ : Fin m ↦ (0 : Fin 1)) (constCircuit false)
  rw [depthWith_constCircuit, opBootCost_const] at h
  exact Nat.le_zero.mp h

/-- Algorithm 5 (`HomAddXOR`, `alg:homxor`, `main.tex:413,419-438`, repaired accumulator target
`S[j] ← HomXOR(S[j], S_i[j])`): computes `S₁[j] ⊕ ... ⊕ S_N[j]` for each bit `j < m`. -/
def homAddXorCircuit : (N m : ℕ) → Cslib.Circuits.Circuit tfheSignature (m * N) m
  | 0, m => (zeroVecCircuit m).mapInputs Fin.elim0
  | N + 1, m =>
    let prev := (homAddXorCircuit N m).mapInputs (Fin.castAdd m)
    let last := Cslib.Circuits.Circuit.wiring tfheSignature (Fin.natAdd (m * N))
    (xorVecCircuit m).comp (prev.append last)

/-- Exact bootstrapped gate count of Algorithm 5 (`HomAddXOR`) is `N * m` (`main.tex:522`). -/
@[simp]
theorem circuitBootCost_homAddXorCircuit (N m : ℕ) :
    circuitBootCost (homAddXorCircuit N m) = N * m := by
  induction N with
  | zero => simp [homAddXorCircuit]
  | succ N ih =>
    simp only [homAddXorCircuit, circuitBootCost_comp, circuitBootCost_append,
      circuitBootCost_mapInputs, circuitBootCost_wiring, circuitBootCost_xorVecCircuit, ih]
    rw [Nat.succ_mul]
    omega

/-- Weighted bootstrapping depth of `homAddXorCircuit N m` is at most `N`. -/
theorem depthWith_homAddXorCircuit_le (N m : ℕ) :
    (homAddXorCircuit N m).depthWith opBootCost ≤ N := by
  induction N with
  | zero =>
    simp [homAddXorCircuit, depthWith_mapInputs]
  | succ N ih =>
    have hcomp := Cslib.Circuits.Circuit.depthWith_comp_le opBootCost (xorVecCircuit m)
      (((homAddXorCircuit N m).mapInputs (Fin.castAdd m)).append
        (Cslib.Circuits.Circuit.wiring tfheSignature (Fin.natAdd (m * N))))
    have happ := Cslib.Circuits.Circuit.depthWith_append_le opBootCost
      ((homAddXorCircuit N m).mapInputs (Fin.castAdd m))
      (Cslib.Circuits.Circuit.wiring tfheSignature (Fin.natAdd (m * N)))
    rw [depthWith_mapInputs, Cslib.Circuits.Circuit.depthWith_wiring] at happ
    have hxor := depthWith_xorVecCircuit_le m
    change ((xorVecCircuit m).comp
      (((homAddXorCircuit N m).mapInputs (Fin.castAdd m)).append
        (Cslib.Circuits.Circuit.wiring tfheSignature (Fin.natAdd (m * N))))).depthWith
          opBootCost ≤ N + 1
    omega

/-- Recursive evaluation step for `homAddXorCircuit`. -/
theorem eval_homAddXorCircuit_succ {N m : ℕ} (S : Fin (N + 1) → Cslib.BitString m) :
    (homAddXorCircuit (N + 1) m).eval tfheBoolInterp (packTable S) =
      fun j ↦ xor
        ((homAddXorCircuit N m).eval tfheBoolInterp (packTable (fun i : Fin N ↦ S i.castSucc)) j)
        (S (Fin.last N) j) := by
  have h1 : packTable S ∘ Fin.castAdd m = packTable (fun i : Fin N ↦ S i.castSucc) :=
    Fin.append_comp_castAdd _ _
  have h2 : packTable S ∘ Fin.natAdd (m * N) = S (Fin.last N) :=
    Fin.append_comp_natAdd _ _
  simp only [homAddXorCircuit, Cslib.Circuits.Circuit.eval_comp,
    Cslib.Circuits.Circuit.eval_append, Cslib.Circuits.Circuit.eval_mapInputs,
    Cslib.Circuits.Circuit.eval_wiring, h1, h2, eval_xorVecCircuit_bool]

/-- When all `N` input vectors are zero, `HomAddXOR` outputs the all-zero vector (`main.tex:411`).
-/
theorem eval_homAddXorCircuit_bool_of_all_zero {N m : ℕ} (S : Fin N → Cslib.BitString m)
    (hzero : ∀ i j, S i j = false) :
    (homAddXorCircuit N m).eval tfheBoolInterp (packTable S) = fun _ ↦ false := by
  induction N with
  | zero =>
    simp [homAddXorCircuit]
  | succ N ih =>
    rw [eval_homAddXorCircuit_succ, ih (fun i ↦ S i.castSucc) (fun i j ↦ hzero i.castSucc j)]
    funext j
    simp [hzero (Fin.last N) j]

/-- Correctness of Algorithm 5 (`HomAddXOR`, `main.tex:411,421-422`): when every entry `i ≠ i₀`
is zero, `HomAddXOR` recovers `S i₀` exactly. -/
theorem eval_homAddXorCircuit_bool_of_unique {N m : ℕ} (S : Fin N → Cslib.BitString m)
    (i₀ : Fin N) (hother : ∀ i : Fin N, i ≠ i₀ → ∀ j, S i j = false) :
    (homAddXorCircuit N m).eval tfheBoolInterp (packTable S) = S i₀ := by
  induction N with
  | zero => exact i₀.elim0
  | succ N ih =>
    rw [eval_homAddXorCircuit_succ]
    cases i₀ using Fin.lastCases with
    | last =>
      rw [eval_homAddXorCircuit_bool_of_all_zero (fun i ↦ S i.castSucc)
        (fun i j ↦ hother i.castSucc (Fin.castSucc_ne_last i) j)]
      funext j
      simp
    | cast i' =>
      have hlast : ∀ j, S (Fin.last N) j = false :=
        hother (Fin.last N) (Fin.castSucc_ne_last i').symm
      rw [ih (fun i ↦ S i.castSucc) i'
        (fun i hi j ↦ hother i.castSucc (fun heq ↦ hi (Fin.castSucc_injective N heq)) j)]
      funext j
      simp [hlast j]

private theorem packTable_encrypts {n N m : ℕ} {K : Cslib.BitString n} {B : ℝ}
    {S : Fin N → Cslib.BitString m} {C : Fin N → Fin m → TLWESample n}
    (hC : ∀ i j, Encrypts K (S i j) B (C i j)) :
    ∀ k : Fin (m * N), Encrypts K (packTable S k) B (packTable C k) := by
  induction N with
  | zero =>
    intro k
    exact k.elim0
  | succ N ih =>
    intro k
    refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) k
    · simpa [packTable, Fin.append] using ih (fun i j ↦ hC i.castSucc j) a
    · simpa [packTable, Fin.append] using hC (Fin.last N) b

/-- End-to-end homomorphic correctness of Algorithm 5 (`HomAddXOR`) over `UnitAddCircle`. -/
theorem homAddXor_hom_encrypts_of_unique {n N m : ℕ} {K : Cslib.BitString n}
    (boot : GateBootstrap n K) (S : Fin N → Cslib.BitString m) (C : Fin N → Fin m → TLWESample n)
    (hC : ∀ i j, Encrypts K (S i j) (1 / 16) (C i j))
    (i₀ : Fin N) (hother : ∀ i : Fin N, i ≠ i₀ → ∀ j, S i j = false) :
    ∀ j, Encrypts K (S i₀ j) (1 / 16)
      ((homAddXorCircuit N m).eval (tfheHomInterp boot) (packTable C) j) := by
  intro j
  simpa [eval_homAddXorCircuit_bool_of_unique S i₀ hother] using
    eval_tfheHomInterp_encrypts boot (homAddXorCircuit N m) (packTable S) (packTable C)
      (packTable_encrypts hC) j

/-- Source Note 2 (`alg:homxor`, `main.tex:430,434`): literal execution of Algorithm 5, where line
430 writes `S_i[j] ← HomXOR(S[j], S_i[j])` while line 434 returns the unmodified accumulator `S`.
-/
def homAddXorLiteral {N m : ℕ} (S : Fin N → Cslib.BitString m) : Cslib.BitString m :=
  let init : Cslib.BitString m × (Fin N → Cslib.BitString m) := (fun _ ↦ false, S)
  (List.finRange N).foldl
    (fun (st : Cslib.BitString m × (Fin N → Cslib.BitString m)) (i : Fin N) ↦
      (st.1, Function.update st.2 i (fun j ↦ xor (st.1 j) (st.2 i j))))
    init |>.1

/-- Literal Algorithm 5 (`main.tex:430,434`) always returns the all-zero vector regardless of `S`.
-/
theorem homAddXorLiteral_eq_zero {N m : ℕ} (S : Fin N → Cslib.BitString m) :
    homAddXorLiteral S = fun _ ↦ false := by
  have hinv : ∀ (l : List (Fin N)) (st : Cslib.BitString m × (Fin N → Cslib.BitString m)),
      (l.foldl (fun (st : Cslib.BitString m × (Fin N → Cslib.BitString m)) (i : Fin N) ↦
        (st.1, Function.update st.2 i (fun j ↦ xor (st.1 j) (st.2 i j)))) st).1 = st.1 := by
    intro l
    induction l with
    | nil => intro st; rfl
    | cons a t ih => intro st; exact ih _
  exact hinv (List.finRange N) (fun _ ↦ false, S)

/-- Counterexample for Source Note 2 (`alg:homxor`, `main.tex:430,434`): on a single nonzero
3-bit service `S₀ = 101₂`, literal Algorithm 5 outputs `000₂ ≠ S₀`. -/
theorem homAddXorLiteral_counterexample :
    let S : Fin 1 → Cslib.BitString 3 := fun _ ↦ ![true, false, true]
    (∀ i : Fin 1, i ≠ 0 → ∀ j, S i j = false) ∧
      homAddXorLiteral S ≠ S 0 := by
  refine ⟨fun i hi ↦ absurd (Subsingleton.elim i 0) hi, ?_⟩
  rw [homAddXorLiteral_eq_zero]
  intro h
  have h0 := congrFun h 0
  simp at h0

/-! ### Bounding-Box Validation (`alg:locpir` lines 346–361) and Source Note 1 -/

/-- Bit width of one 2D bounding box `(xMin, xMax, yMin, yMax)` (`4 * l` bits). -/
abbrev boxWidth (l : ℕ) : ℕ := (l + l) + (l + l)

/-- Pack a `BoundingBox l` into a flat `boxWidth l`-bit vector. -/
def packBox {l : ℕ} (b : BoundingBox l) : Cslib.BitString (boxWidth l) :=
  Fin.append (Fin.append b.xMin b.xMax) (Fin.append b.yMin b.yMax)

private def queryXWire (l : ℕ) : Fin l → Fin ((l + l) + boxWidth l) :=
  fun i ↦ Fin.castAdd (boxWidth l) (Fin.castAdd l i)

private def queryYWire (l : ℕ) : Fin l → Fin ((l + l) + boxWidth l) :=
  fun i ↦ Fin.castAdd (boxWidth l) (Fin.natAdd l i)

private def boxXMinWire (l : ℕ) : Fin l → Fin ((l + l) + boxWidth l) :=
  fun i ↦ Fin.natAdd (l + l) (Fin.castAdd (l + l) (Fin.castAdd l i))

private def boxXMaxWire (l : ℕ) : Fin l → Fin ((l + l) + boxWidth l) :=
  fun i ↦ Fin.natAdd (l + l) (Fin.castAdd (l + l) (Fin.natAdd l i))

private def boxYMinWire (l : ℕ) : Fin l → Fin ((l + l) + boxWidth l) :=
  fun i ↦ Fin.natAdd (l + l) (Fin.natAdd (l + l) (Fin.castAdd l i))

private def boxYMaxWire (l : ℕ) : Fin l → Fin ((l + l) + boxWidth l) :=
  fun i ↦ Fin.natAdd (l + l) (Fin.natAdd (l + l) (Fin.natAdd l i))

private theorem comp_queryX {U : Type*} {l : ℕ} (x y : Fin l → U)
    (b : Fin (boxWidth l) → U) :
    Fin.append (Fin.append x y) b ∘ queryXWire l = x := by
  funext i; simp only [Function.comp_apply, queryXWire, Fin.append_left]

private theorem comp_queryY {U : Type*} {l : ℕ} (x y : Fin l → U)
    (b : Fin (boxWidth l) → U) :
    Fin.append (Fin.append x y) b ∘ queryYWire l = y := by
  funext i; simp only [Function.comp_apply, queryYWire, Fin.append_left, Fin.append_right]

private theorem comp_boxXMin {U : Type*} {l : ℕ} (q : Fin (l + l) → U)
    (xMin xMax yMin yMax : Fin l → U) :
    Fin.append q (Fin.append (Fin.append xMin xMax) (Fin.append yMin yMax)) ∘ boxXMinWire l =
      xMin := by
  funext i; simp only [Function.comp_apply, boxXMinWire, Fin.append_right, Fin.append_left]

private theorem comp_boxXMax {U : Type*} {l : ℕ} (q : Fin (l + l) → U)
    (xMin xMax yMin yMax : Fin l → U) :
    Fin.append q (Fin.append (Fin.append xMin xMax) (Fin.append yMin yMax)) ∘ boxXMaxWire l =
      xMax := by
  funext i; simp only [Function.comp_apply, boxXMaxWire, Fin.append_right, Fin.append_left]

private theorem comp_boxYMin {U : Type*} {l : ℕ} (q : Fin (l + l) → U)
    (xMin xMax yMin yMax : Fin l → U) :
    Fin.append q (Fin.append (Fin.append xMin xMax) (Fin.append yMin yMax)) ∘ boxYMinWire l =
      yMin := by
  funext i; simp only [Function.comp_apply, boxYMinWire, Fin.append_right, Fin.append_left]

private theorem comp_boxYMax {U : Type*} {l : ℕ} (q : Fin (l + l) → U)
    (xMin xMax yMin yMax : Fin l → U) :
    Fin.append q (Fin.append (Fin.append xMin xMax) (Fin.append yMin yMax)) ∘ boxYMaxWire l =
      yMax := by
  funext i; simp only [Function.comp_apply, boxYMaxWire, Fin.append_right]

private theorem comp_append_pair {U : Type*} {p a b : ℕ} (v : Fin p → U)
    (f : Fin a → Fin p) (g : Fin b → Fin p) :
    v ∘ Fin.append f g = Fin.append (v ∘ f) (v ∘ g) := by
  funext i
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
  · simp only [Function.comp_apply, Fin.append_left]
  · simp only [Function.comp_apply, Fin.append_right]

/-- Repaired single-box comparison and validation circuit (`alg:locpir` lines 346–361, using
`HomCompLE(x, xMin)` and `HomCompLE(y, yMin)` for `xMin ≤ x < xMax ∧ yMin ≤ y < yMax`). -/
def boxValidateCircuit {l : ℕ} (hl : 1 ≤ l) :
    Cslib.Circuits.Circuit tfheSignature ((l + l) + boxWidth l) 1 :=
  let xl := (homCompLECircuit hl).mapInputs (Fin.append (queryXWire l) (boxXMinWire l))
  let xr := (homCompSCircuit hl).mapInputs (Fin.append (queryXWire l) (boxXMaxWire l))
  let yl := (homCompLECircuit hl).mapInputs (Fin.append (queryYWire l) (boxYMinWire l))
  let yr := (homCompSCircuit hl).mapInputs (Fin.append (queryYWire l) (boxYMaxWire l))
  let v1 := andCircuit.comp (xl.append xr)
  let v2 := andCircuit.comp (yl.append yr)
  andCircuit.comp (v1.append v2)

/-- Plaintext correctness of `boxValidateCircuit`: evaluates to `decide (box.Contains x y)`. -/
theorem eval_boxValidateCircuit_bool {l : ℕ} (hl : 1 ≤ l)
    (x y : Cslib.BitString l) (box : BoundingBox l) (j : Fin 1) :
    (boxValidateCircuit hl).eval tfheBoolInterp
        (Fin.append (Fin.append x y) (packBox box)) j =
      decide (box.Contains x y) := by
  have h10 : (0 : Fin 2) = Fin.castAdd 1 (0 : Fin 1) := rfl
  have h11 : (1 : Fin 2) = Fin.natAdd 1 (0 : Fin 1) := by decide
  simp only [boxValidateCircuit, packBox, Cslib.Circuits.Circuit.eval_comp,
    Cslib.Circuits.Circuit.eval_append, Cslib.Circuits.Circuit.eval_mapInputs,
    eval_andCircuit_bool, h10, h11, Fin.append_left, Fin.append_right,
    comp_append_pair, comp_queryX, comp_queryY, comp_boxXMin, comp_boxXMax,
    comp_boxYMin, comp_boxYMax, eval_homCompLECircuit_bool, eval_homCompSCircuit_bool]
  simp [BoundingBox.contains_iff, Bool.and_assoc]

/-- Exact bootstrapped gate count of `boxValidateCircuit`: `4 * (3 * l) + 3 = 12 * l + 3`. -/
@[simp]
theorem circuitBootCost_boxValidateCircuit {l : ℕ} (hl : 1 ≤ l) :
    circuitBootCost (boxValidateCircuit hl) = 12 * l + 3 := by
  simp only [boxValidateCircuit, circuitBootCost_comp, circuitBootCost_append,
    circuitBootCost_mapInputs, circuitBootCost_andCircuit, circuitBootCost_homCompLECircuit,
    circuitBootCost_homCompSCircuit]
  omega

/-- Weighted parallel bootstrapping depth of `boxValidateCircuit` is at most `3 * l + 2`
(all 4 comparisons run in parallel, followed by two levels of `HomAND`). -/
theorem depthWith_boxValidateCircuit_le {l : ℕ} (hl : 1 ≤ l) :
    (boxValidateCircuit hl).depthWith opBootCost ≤ 3 * l + 2 := by
  let xl := (homCompLECircuit hl).mapInputs (Fin.append (queryXWire l) (boxXMinWire l))
  let xr := (homCompSCircuit hl).mapInputs (Fin.append (queryXWire l) (boxXMaxWire l))
  let yl := (homCompLECircuit hl).mapInputs (Fin.append (queryYWire l) (boxYMinWire l))
  let yr := (homCompSCircuit hl).mapInputs (Fin.append (queryYWire l) (boxYMaxWire l))
  let v1 := andCircuit.comp (xl.append xr)
  let v2 := andCircuit.comp (yl.append yr)
  have hxl : xl.depthWith opBootCost ≤ 3 * l := by
    rw [depthWith_mapInputs]; exact depthWith_homCompLECircuit_le hl
  have hxr : xr.depthWith opBootCost ≤ 3 * l := by
    rw [depthWith_mapInputs]; exact depthWith_homCompSCircuit_le hl
  have hyl : yl.depthWith opBootCost ≤ 3 * l := by
    rw [depthWith_mapInputs]; exact depthWith_homCompLECircuit_le hl
  have hyr : yr.depthWith opBootCost ≤ 3 * l := by
    rw [depthWith_mapInputs]; exact depthWith_homCompSCircuit_le hl
  have hv1 : v1.depthWith opBootCost ≤ 3 * l + 1 := by
    have h1 := Cslib.Circuits.Circuit.depthWith_comp_le opBootCost andCircuit (xl.append xr)
    have h2 := Cslib.Circuits.Circuit.depthWith_append_le opBootCost xl xr
    rw [depthWith_andCircuit, opBootCost_and] at h1
    change (andCircuit.comp (xl.append xr)).depthWith opBootCost ≤ 3 * l + 1
    omega
  have hv2 : v2.depthWith opBootCost ≤ 3 * l + 1 := by
    have h1 := Cslib.Circuits.Circuit.depthWith_comp_le opBootCost andCircuit (yl.append yr)
    have h2 := Cslib.Circuits.Circuit.depthWith_append_le opBootCost yl yr
    rw [depthWith_andCircuit, opBootCost_and] at h1
    change (andCircuit.comp (yl.append yr)).depthWith opBootCost ≤ 3 * l + 1
    omega
  have hf := Cslib.Circuits.Circuit.depthWith_comp_le opBootCost andCircuit (v1.append v2)
  have happ := Cslib.Circuits.Circuit.depthWith_append_le opBootCost v1 v2
  rw [depthWith_andCircuit, opBootCost_and] at hf
  change (andCircuit.comp (v1.append v2)).depthWith opBootCost ≤ 3 * l + 2
  omega

/-- Source Note 1 (`alg:locpir` lines 347 & 351 vs. `main.tex:314`): literal bounding-box
validation circuit passing `(xMin, x)` and `(yMin, y)` to `HomCompLE`. -/
def boxValidateLiteralCircuit {l : ℕ} (hl : 1 ≤ l) :
    Cslib.Circuits.Circuit tfheSignature ((l + l) + boxWidth l) 1 :=
  let xl := (homCompLECircuit hl).mapInputs (Fin.append (boxXMinWire l) (queryXWire l))
  let xr := (homCompSCircuit hl).mapInputs (Fin.append (queryXWire l) (boxXMaxWire l))
  let yl := (homCompLECircuit hl).mapInputs (Fin.append (boxYMinWire l) (queryYWire l))
  let yr := (homCompSCircuit hl).mapInputs (Fin.append (queryYWire l) (boxYMaxWire l))
  let v1 := andCircuit.comp (xl.append xr)
  let v2 := andCircuit.comp (yl.append yr)
  andCircuit.comp (v1.append v2)

/-- Literal Algorithm 3 lines 347–361 evaluate `(x ≤ xMin ∧ x < xMax) ∧ (y ≤ yMin ∧ y < yMax)`
instead of `[xMin, xMax) × [yMin, yMax)`. -/
theorem eval_boxValidateLiteralCircuit_bool {l : ℕ} (hl : 1 ≤ l)
    (x y : Cslib.BitString l) (box : BoundingBox l) (j : Fin 1) :
    (boxValidateLiteralCircuit hl).eval tfheBoolInterp
        (Fin.append (Fin.append x y) (packBox box)) j =
      decide (signedVal x ≤ signedVal box.xMin ∧ signedVal x < signedVal box.xMax ∧
        signedVal y ≤ signedVal box.yMin ∧ signedVal y < signedVal box.yMax) := by
  have h10 : (0 : Fin 2) = Fin.castAdd 1 (0 : Fin 1) := rfl
  have h11 : (1 : Fin 2) = Fin.natAdd 1 (0 : Fin 1) := by decide
  simp only [boxValidateLiteralCircuit, packBox, Cslib.Circuits.Circuit.eval_comp,
    Cslib.Circuits.Circuit.eval_append, Cslib.Circuits.Circuit.eval_mapInputs,
    eval_andCircuit_bool, h10, h11, Fin.append_left, Fin.append_right,
    comp_append_pair, comp_queryX, comp_queryY, comp_boxXMin, comp_boxXMax,
    comp_boxYMin, comp_boxYMax, eval_homCompLECircuit_bool, eval_homCompSCircuit_bool]
  simp [Bool.and_assoc]

/-- Counterexample 1a for Source Note 1 (`alg:locpir` lines 347 & 351, `main.tex:408`):
for the paper's illustrative bounding box `[37.4, 37.6) × [126.8, 127.1)` quantized at `l = 16`
(`7` fractional bits, scale `128`), the interior point `(37.5, 127.0)` satisfies `box.Contains`,
yet `boxValidateLiteralCircuit` outputs `false`. -/
theorem boxValidateLiteral_counterexample_interior :
    let hl : 1 ≤ 16 := by decide
    let box : BoundingBox 16 :=
      ⟨encodeSigned 16 4787, encodeSigned 16 4813, encodeSigned 16 16230, encodeSigned 16 16269⟩
    let x := encodeSigned 16 4800
    let y := encodeSigned 16 16256
    box.Contains x y ∧
      (boxValidateLiteralCircuit hl).eval tfheBoolInterp
        (Fin.append (Fin.append x y) (packBox box)) 0 = false := by
  have h1 : signedVal (encodeSigned 16 4787) = 4787 :=
    signedVal_encodeSigned (by decide) (by norm_num) (by norm_num)
  have h2 : signedVal (encodeSigned 16 4813) = 4813 :=
    signedVal_encodeSigned (by decide) (by norm_num) (by norm_num)
  have h3 : signedVal (encodeSigned 16 16230) = 16230 :=
    signedVal_encodeSigned (by decide) (by norm_num) (by norm_num)
  have h4 : signedVal (encodeSigned 16 16269) = 16269 :=
    signedVal_encodeSigned (by decide) (by norm_num) (by norm_num)
  have hx : signedVal (encodeSigned 16 4800) = 4800 :=
    signedVal_encodeSigned (by decide) (by norm_num) (by norm_num)
  have hy : signedVal (encodeSigned 16 16256) = 16256 :=
    signedVal_encodeSigned (by decide) (by norm_num) (by norm_num)
  refine ⟨?_, ?_⟩
  · simp only [BoundingBox.contains_iff, h1, h2, h3, h4, hx, hy]
    omega
  · rw [eval_boxValidateLiteralCircuit_bool]
    simp only [h1, h2, h3, h4, hx, hy]
    decide

/-- Counterexample 1b for Source Note 1 (`alg:locpir` lines 347 & 351): on the same quantized
bounding box `[37.4, 37.6) × [126.8, 127.1)`, the exterior point `(37.0, 126.0)` fails
`box.Contains`, yet `boxValidateLiteralCircuit` outputs `true`. -/
theorem boxValidateLiteral_counterexample_exterior :
    let hl : 1 ≤ 16 := by decide
    let box : BoundingBox 16 :=
      ⟨encodeSigned 16 4787, encodeSigned 16 4813, encodeSigned 16 16230, encodeSigned 16 16269⟩
    let x := encodeSigned 16 4736
    let y := encodeSigned 16 16128
    ¬ box.Contains x y ∧
      (boxValidateLiteralCircuit hl).eval tfheBoolInterp
        (Fin.append (Fin.append x y) (packBox box)) 0 = true := by
  have h1 : signedVal (encodeSigned 16 4787) = 4787 :=
    signedVal_encodeSigned (by decide) (by norm_num) (by norm_num)
  have h2 : signedVal (encodeSigned 16 4813) = 4813 :=
    signedVal_encodeSigned (by decide) (by norm_num) (by norm_num)
  have h3 : signedVal (encodeSigned 16 16230) = 16230 :=
    signedVal_encodeSigned (by decide) (by norm_num) (by norm_num)
  have h4 : signedVal (encodeSigned 16 16269) = 16269 :=
    signedVal_encodeSigned (by decide) (by norm_num) (by norm_num)
  have hx : signedVal (encodeSigned 16 4736) = 4736 :=
    signedVal_encodeSigned (by decide) (by norm_num) (by norm_num)
  have hy : signedVal (encodeSigned 16 16128) = 16128 :=
    signedVal_encodeSigned (by decide) (by norm_num) (by norm_num)
  refine ⟨?_, ?_⟩
  · simp only [BoundingBox.contains_iff, h1, h2, h3, h4, hx, hy]
    omega
  · rw [eval_boxValidateLiteralCircuit_bool]
    simp only [h1, h2, h3, h4, hx, hy]
    decide

/-! ### Algorithm 3: Full `LocPIR` Circuit (`alg:locpir`, `main.tex:337-374`) -/

/-- Bit width of one database entry `(box_i, service_i)` (`4 * l + m` bits). -/
abbrev entryWidth (l m : ℕ) : ℕ := boxWidth l + m

/-- Pack one database entry `(box, service)` into `Fin (entryWidth l m) → U`. -/
def packEntry {l m : ℕ} (box : BoundingBox l) (service : Cslib.BitString m) :
    Cslib.BitString (entryWidth l m) :=
  Fin.append (packBox box) service

/-- Pack an entire `N`-entry plaintext database `(boxes, services)` into a flat bitstring. -/
def packDatabase {N l m : ℕ} (boxes : Fin N → BoundingBox l)
    (services : Fin N → Cslib.BitString m) : Cslib.BitString (entryWidth l m * N) :=
  packTable (fun i ↦ packEntry (boxes i) (services i))

/-- Single-location masking circuit (`alg:locpir` lines 346–364): given query `(x, y)` and
entry `(box_i, S_i)`, computes `bitwiseAND(boxValidate(x, y, box_i), S_i)`. -/
def locPIRBoxMaskCircuit {l : ℕ} (hl : 1 ≤ l) (m : ℕ) :
    Cslib.Circuits.Circuit tfheSignature ((l + l) + entryWidth l m) m :=
  let qAndBox : Fin ((l + l) + boxWidth l) → Fin ((l + l) + entryWidth l m) :=
    Fin.append (Fin.castAdd (entryWidth l m)) (fun i ↦ Fin.natAdd (l + l) (Fin.castAdd m i))
  let flag := (boxValidateCircuit hl).mapInputs qAndBox
  let svc := Cslib.Circuits.Circuit.wiring tfheSignature
    (fun j : Fin m ↦ Fin.natAdd (l + l) (Fin.natAdd (boxWidth l) j))
  (bitwiseAndCircuit m).comp (flag.append svc)

/-- Plaintext evaluation of `locPIRBoxMaskCircuit`: outputs `service` if `box.Contains x y`
and `0` otherwise (`main.tex:396,408`). -/
theorem eval_locPIRBoxMaskCircuit_bool {l m : ℕ} (hl : 1 ≤ l)
    (x y : Cslib.BitString l) (box : BoundingBox l) (service : Cslib.BitString m) :
    (locPIRBoxMaskCircuit hl m).eval tfheBoolInterp
        (Fin.append (Fin.append x y) (packEntry box service)) =
      fun j ↦ decide (box.Contains x y) && service j := by
  have hqb :
      Fin.append (Fin.append x y) (packEntry box service) ∘
        Fin.append (Fin.castAdd (entryWidth l m))
          (fun i ↦ Fin.natAdd (l + l) (Fin.castAdd m i)) =
      Fin.append (Fin.append x y) (packBox box) := by
    funext i
    refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
    · simp only [Function.comp_apply, Fin.append_left]
    · simp only [Function.comp_apply, Fin.append_right, packEntry, Fin.append_left]
  have hsvc :
      Fin.append (Fin.append x y) (packEntry box service) ∘
        (fun j : Fin m ↦ Fin.natAdd (l + l) (Fin.natAdd (boxWidth l) j)) = service := by
    funext j
    simp only [Function.comp_apply, Fin.append_right, packEntry]
  have hflag :
      (boxValidateCircuit hl).eval tfheBoolInterp
        (Fin.append (Fin.append x y) (packBox box)) =
      ![decide (box.Contains x y)] := by
    funext k
    have hk : k = 0 := Subsingleton.elim k 0
    subst hk
    exact eval_boxValidateCircuit_bool hl x y box 0
  simp only [locPIRBoxMaskCircuit, Cslib.Circuits.Circuit.eval_comp,
    Cslib.Circuits.Circuit.eval_append, Cslib.Circuits.Circuit.eval_mapInputs,
    Cslib.Circuits.Circuit.eval_wiring, hqb, hsvc, hflag, eval_bitwiseAndCircuit_bool]

/-- Exact bootstrapped gate count of one location block is `12 * l + 3 + m`. -/
@[simp]
theorem circuitBootCost_locPIRBoxMaskCircuit {l : ℕ} (hl : 1 ≤ l) (m : ℕ) :
    circuitBootCost (locPIRBoxMaskCircuit hl m) = 12 * l + 3 + m := by
  simp only [locPIRBoxMaskCircuit, circuitBootCost_comp, circuitBootCost_append,
    circuitBootCost_mapInputs, circuitBootCost_wiring, circuitBootCost_boxValidateCircuit,
    circuitBootCost_bitwiseAndCircuit, add_zero]

/-- Parallel bootstrapping depth of one location block is at most `3 * l + 3`. -/
theorem depthWith_locPIRBoxMaskCircuit_le {l : ℕ} (hl : 1 ≤ l) (m : ℕ) :
    (locPIRBoxMaskCircuit hl m).depthWith opBootCost ≤ 3 * l + 3 := by
  let qAndBox : Fin ((l + l) + boxWidth l) → Fin ((l + l) + entryWidth l m) :=
    Fin.append (Fin.castAdd (entryWidth l m)) (fun i ↦ Fin.natAdd (l + l) (Fin.castAdd m i))
  let flag := (boxValidateCircuit hl).mapInputs qAndBox
  let svc := Cslib.Circuits.Circuit.wiring tfheSignature
    (fun j : Fin m ↦ Fin.natAdd (l + l) (Fin.natAdd (boxWidth l) j))
  have hcomp := Cslib.Circuits.Circuit.depthWith_comp_le opBootCost
    (bitwiseAndCircuit m) (flag.append svc)
  have happ := Cslib.Circuits.Circuit.depthWith_append_le opBootCost flag svc
  have hflag : flag.depthWith opBootCost ≤ 3 * l + 2 := by
    rw [depthWith_mapInputs]; exact depthWith_boxValidateCircuit_le hl
  have hsvc : svc.depthWith opBootCost = 0 := Cslib.Circuits.Circuit.depthWith_wiring _ _
  have hbit := depthWith_bitwiseAndCircuit_le m
  change ((bitwiseAndCircuit m).comp (flag.append svc)).depthWith opBootCost ≤ 3 * l + 3
  omega

private def locPIRInitMap (N l m : ℕ) :
    Fin ((l + l) + entryWidth l m * N) → Fin ((l + l) + entryWidth l m * (N + 1)) :=
  Fin.append (Fin.castAdd (entryWidth l m * (N + 1)))
    (fun i ↦ Fin.natAdd (l + l) (Fin.castAdd (entryWidth l m) i))

private def locPIRLastMap (N l m : ℕ) :
    Fin ((l + l) + entryWidth l m) → Fin ((l + l) + entryWidth l m * (N + 1)) :=
  Fin.append (Fin.castAdd (entryWidth l m * (N + 1)))
    (fun i ↦ Fin.natAdd (l + l) (Fin.natAdd (entryWidth l m * N) i))

/-- Parallel comparison, validation, and service-masking stage across all `N` bounding boxes
(`alg:locpir` lines 344–364). -/
def locPIRMaskAllCircuit :
    (N : ℕ) → {l : ℕ} → (1 ≤ l) → (m : ℕ) →
    Cslib.Circuits.Circuit tfheSignature ((l + l) + entryWidth l m * N) (m * N)
  | 0, _, _, _ => Cslib.Circuits.Circuit.wiring tfheSignature Fin.elim0
  | N + 1, l, hl, m =>
    ((locPIRMaskAllCircuit N hl m).mapInputs (locPIRInitMap N l m)).append
      ((locPIRBoxMaskCircuit hl m).mapInputs (locPIRLastMap N l m))

/-- Plaintext evaluation of `locPIRMaskAllCircuit`: produces the packed table of masked services
`fun i j ↦ decide ((boxes i).Contains x y) && services i j`. -/
theorem eval_locPIRMaskAllCircuit_bool {N l m : ℕ} (hl : 1 ≤ l)
    (x y : Cslib.BitString l) (boxes : Fin N → BoundingBox l)
    (services : Fin N → Cslib.BitString m) :
    (locPIRMaskAllCircuit N hl m).eval tfheBoolInterp
        (Fin.append (Fin.append x y) (packDatabase boxes services)) =
      packTable (fun i j ↦ decide ((boxes i).Contains x y) && services i j) := by
  induction N with
  | zero =>
    funext k
    exact k.elim0
  | succ N ih =>
    have hinit :
        Fin.append (Fin.append x y) (packDatabase boxes services) ∘ locPIRInitMap N l m =
        Fin.append (Fin.append x y)
          (packDatabase (fun i : Fin N ↦ boxes i.castSucc)
            (fun i : Fin N ↦ services i.castSucc)) := by
      funext k
      refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) k
      · simp only [Function.comp_apply, locPIRInitMap, Fin.append_left]
      · simp only [Function.comp_apply, locPIRInitMap, Fin.append_right, packDatabase, packTable]
        exact Fin.append_left _ _ b
    have hlast :
        Fin.append (Fin.append x y) (packDatabase boxes services) ∘ locPIRLastMap N l m =
        Fin.append (Fin.append x y) (packEntry (boxes (Fin.last N)) (services (Fin.last N))) := by
      funext k
      refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) k
      · simp only [Function.comp_apply, locPIRLastMap, Fin.append_left]
      · simp only [Function.comp_apply, locPIRLastMap, Fin.append_right, packDatabase, packTable]
        exact Fin.append_right _ _ b
    simp only [locPIRMaskAllCircuit, Cslib.Circuits.Circuit.eval_append,
      Cslib.Circuits.Circuit.eval_mapInputs]
    rw [hinit, hlast, ih (fun i ↦ boxes i.castSucc) (fun i ↦ services i.castSucc),
      eval_locPIRBoxMaskCircuit_bool]
    rfl

/-- Exact bootstrapped gate count of `locPIRMaskAllCircuit` is `N * (12 * l + 3 + m)`. -/
@[simp]
theorem circuitBootCost_locPIRMaskAllCircuit (N : ℕ) {l : ℕ} (hl : 1 ≤ l) (m : ℕ) :
    circuitBootCost (locPIRMaskAllCircuit N hl m) = N * (12 * l + 3 + m) := by
  induction N with
  | zero => simp [locPIRMaskAllCircuit]
  | succ N ih =>
    simp only [locPIRMaskAllCircuit, circuitBootCost_append, circuitBootCost_mapInputs,
      circuitBootCost_locPIRBoxMaskCircuit, ih]
    ring

/-- Parallel bootstrapping depth of `locPIRMaskAllCircuit` is at most `3 * l + 3` (independent of
both `N` and `m`, `main.tex:557-559`). -/
theorem depthWith_locPIRMaskAllCircuit_le (N : ℕ) {l : ℕ} (hl : 1 ≤ l) (m : ℕ) :
    (locPIRMaskAllCircuit N hl m).depthWith opBootCost ≤ 3 * l + 3 := by
  induction N with
  | zero =>
    simp [locPIRMaskAllCircuit]
  | succ N ih =>
    have happ := Cslib.Circuits.Circuit.depthWith_append_le opBootCost
      ((locPIRMaskAllCircuit N hl m).mapInputs (locPIRInitMap N l m))
      ((locPIRBoxMaskCircuit hl m).mapInputs (locPIRLastMap N l m))
    rw [depthWith_mapInputs, depthWith_mapInputs] at happ
    have hbox := depthWith_locPIRBoxMaskCircuit_le hl m
    change (((locPIRMaskAllCircuit N hl m).mapInputs (locPIRInitMap N l m)).append
      ((locPIRBoxMaskCircuit hl m).mapInputs (locPIRLastMap N l m))).depthWith opBootCost ≤
        3 * l + 3
    omega

/-- Full Algorithm 3 (`LocPIR`, `alg:locpir`, `main.tex:337-374`): compares encrypted GPS
coordinates `(x, y)` against `N` bounding boxes, validates and masks each `m`-bit service via
`bitwiseAND`, and sums all masked services via `HomAddXOR`. -/
def locPIRCircuit (N : ℕ) {l : ℕ} (hl : 1 ≤ l) (m : ℕ) :
    Cslib.Circuits.Circuit tfheSignature ((l + l) + entryWidth l m * N) m :=
  (homAddXorCircuit N m).comp (locPIRMaskAllCircuit N hl m)

/-- Plaintext correctness of `LocPIR` when `(x, y)` lies inside box `i₀` of a pairwise disjoint
collection (`main.tex:376,396,411`): outputs `services i₀`. -/
theorem eval_locPIRCircuit_bool_of_mem {N l m : ℕ} (hl : 1 ≤ l)
    (x y : Cslib.BitString l) (boxes : Fin N → BoundingBox l)
    (services : Fin N → Cslib.BitString m)
    (hdisj : PairwiseDisjoint boxes) {i₀ : Fin N} (hmem : (boxes i₀).Contains x y) :
    (locPIRCircuit N hl m).eval tfheBoolInterp
        (Fin.append (Fin.append x y) (packDatabase boxes services)) =
      services i₀ := by
  simp only [locPIRCircuit, Cslib.Circuits.Circuit.eval_comp, eval_locPIRMaskAllCircuit_bool]
  have hother : ∀ i : Fin N, i ≠ i₀ → ∀ j,
      (decide ((boxes i).Contains x y) && services i j) = false := by
    intro i hi j
    have hnot : ¬ (boxes i).Contains x y :=
      fun hci ↦ hi (hdisj.eq_of_contains hci hmem)
    simp [hnot]
  rw [eval_homAddXorCircuit_bool_of_unique
    (fun i j ↦ decide ((boxes i).Contains x y) && services i j) i₀ hother]
  funext j
  simp [hmem]

/-- Plaintext correctness of `LocPIR` when `(x, y)` lies outside every bounding box
(`main.tex:408,411`): outputs the all-zero service string. -/
theorem eval_locPIRCircuit_bool_of_not_mem {N l m : ℕ} (hl : 1 ≤ l)
    (x y : Cslib.BitString l) (boxes : Fin N → BoundingBox l)
    (services : Fin N → Cslib.BitString m)
    (hout : ∀ i : Fin N, ¬ (boxes i).Contains x y) :
    (locPIRCircuit N hl m).eval tfheBoolInterp
        (Fin.append (Fin.append x y) (packDatabase boxes services)) =
      fun _ ↦ false := by
  simp only [locPIRCircuit, Cslib.Circuits.Circuit.eval_comp, eval_locPIRMaskAllCircuit_bool]
  refine eval_homAddXorCircuit_bool_of_all_zero
    (fun i j ↦ decide ((boxes i).Contains x y) && services i j) (fun i j ↦ ?_)
  simp [hout i]

/-! ### End-to-End Homomorphic Protocol Correctness over `UnitAddCircle` -/

/-- Pack encrypted query `(encX, encY)`, encrypted bounding boxes `encBoxes`, and preprocessed
encrypted services `preprocessTable services zeroCts` into the input wire vector of `locPIRCircuit`.
-/
noncomputable def packLocPIRInputs {n N l m : ℕ}
    (encX encY : Fin l → TLWESample n)
    (encBoxes : Fin N → Fin (boxWidth l) → TLWESample n)
    (services : Fin N → Cslib.BitString m)
    (zeroCts : Fin N → Fin m → TLWESample n) :
    Fin ((l + l) + entryWidth l m * N) → TLWESample n :=
  Fin.append (Fin.append encX encY)
    (packTable (fun i ↦ Fin.append (encBoxes i) (preprocessTable services zeroCts i)))

private theorem packLocPIRInputs_encrypts {n N l m : ℕ} {K : Cslib.BitString n}
    (x y : Cslib.BitString l) (boxes : Fin N → BoundingBox l)
    (services : Fin N → Cslib.BitString m)
    (encX encY : Fin l → TLWESample n)
    (encBoxes : Fin N → Fin (boxWidth l) → TLWESample n)
    (zeroCts : Fin N → Fin m → TLWESample n)
    (hx : ∀ k, Encrypts K (x k) (1 / 16) (encX k))
    (hy : ∀ k, Encrypts K (y k) (1 / 16) (encY k))
    (hboxes : ∀ i k, Encrypts K (packBox (boxes i) k) (1 / 16) (encBoxes i k))
    (hzero : ∀ i j, ZeroEncryption K (1 / 16) (zeroCts i j)) :
    ∀ w : Fin ((l + l) + entryWidth l m * N),
      Encrypts K (Fin.append (Fin.append x y) (packDatabase boxes services) w) (1 / 16)
        (packLocPIRInputs encX encY encBoxes services zeroCts w) := by
  have hprep := preprocessTable_encrypts services zeroCts hzero
  have hentry : ∀ i : Fin N, ∀ k : Fin (entryWidth l m),
      Encrypts K (packEntry (boxes i) (services i) k) (1 / 16)
        (Fin.append (encBoxes i) (preprocessTable services zeroCts i) k) := by
    intro i k
    refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) k
    · simp only [packEntry, Fin.append_left]; exact hboxes i a
    · simp only [packEntry, Fin.append_right]; exact hprep i b
  have hdb := packTable_encrypts hentry
  intro w
  refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) w
  · refine Fin.addCases (fun c ↦ ?_) (fun d ↦ ?_) a
    · simp only [packLocPIRInputs, Fin.append_left]; exact hx c
    · simp only [packLocPIRInputs, Fin.append_left, Fin.append_right]; exact hy d
  · simp only [packLocPIRInputs, packDatabase, Fin.append_right]; exact hdb b

/-- End-to-end homomorphic `LocPIR` correctness (in-box case, Algorithms 1–5 combined,
`main.tex:248-438`): preprocessing `services` via Algorithm 1 (`preprocessTable`), encrypting
`(x, y)` and pairwise disjoint bounding boxes under `< 1/16` TLWE noise, and evaluating
`locPIRCircuit` over `UnitAddCircle` yields `< 1/16`-noise encryptions that decrypt to
`services i₀`. -/
theorem locPIR_end_to_end_of_mem {n N l m : ℕ} (hl : 1 ≤ l) {K : Cslib.BitString n}
    (boot : GateBootstrap n K)
    (x y : Cslib.BitString l) (boxes : Fin N → BoundingBox l)
    (services : Fin N → Cslib.BitString m)
    (encX encY : Fin l → TLWESample n)
    (encBoxes : Fin N → Fin (boxWidth l) → TLWESample n)
    (zeroCts : Fin N → Fin m → TLWESample n)
    (hx : ∀ k, Encrypts K (x k) (1 / 16) (encX k))
    (hy : ∀ k, Encrypts K (y k) (1 / 16) (encY k))
    (hboxes : ∀ i k, Encrypts K (packBox (boxes i) k) (1 / 16) (encBoxes i k))
    (hzero : ∀ i j, ZeroEncryption K (1 / 16) (zeroCts i j))
    (hdisj : PairwiseDisjoint boxes) {i₀ : Fin N} (hmem : (boxes i₀).Contains x y) :
    (∀ j, Encrypts K (services i₀ j) (1 / 16)
      ((locPIRCircuit N hl m).eval (tfheHomInterp boot)
        (packLocPIRInputs encX encY encBoxes services zeroCts) j)) ∧
    (∀ j, decrypt K ((locPIRCircuit N hl m).eval (tfheHomInterp boot)
        (packLocPIRInputs encX encY encBoxes services zeroCts) j) = services i₀ j) := by
  have hin := packLocPIRInputs_encrypts x y boxes services encX encY encBoxes zeroCts
    hx hy hboxes hzero
  have henc : ∀ j, Encrypts K (services i₀ j) (1 / 16)
      ((locPIRCircuit N hl m).eval (tfheHomInterp boot)
        (packLocPIRInputs encX encY encBoxes services zeroCts) j) := by
    intro j
    simpa [eval_locPIRCircuit_bool_of_mem hl x y boxes services hdisj hmem] using
      eval_tfheHomInterp_encrypts boot (locPIRCircuit N hl m)
        (Fin.append (Fin.append x y) (packDatabase boxes services))
        (packLocPIRInputs encX encY encBoxes services zeroCts) hin j
  exact ⟨henc, fun j ↦ decrypt_eq_of_encrypts_sixteenth (henc j)⟩

/-- End-to-end homomorphic `LocPIR` correctness (out-of-boxes case, Algorithms 1–5 combined):
when `(x, y)` lies outside all bounding boxes, the circuit outputs `< 1/16`-noise encryptions
that decrypt to all-`false`. -/
theorem locPIR_end_to_end_of_not_mem {n N l m : ℕ} (hl : 1 ≤ l) {K : Cslib.BitString n}
    (boot : GateBootstrap n K)
    (x y : Cslib.BitString l) (boxes : Fin N → BoundingBox l)
    (services : Fin N → Cslib.BitString m)
    (encX encY : Fin l → TLWESample n)
    (encBoxes : Fin N → Fin (boxWidth l) → TLWESample n)
    (zeroCts : Fin N → Fin m → TLWESample n)
    (hx : ∀ k, Encrypts K (x k) (1 / 16) (encX k))
    (hy : ∀ k, Encrypts K (y k) (1 / 16) (encY k))
    (hboxes : ∀ i k, Encrypts K (packBox (boxes i) k) (1 / 16) (encBoxes i k))
    (hzero : ∀ i j, ZeroEncryption K (1 / 16) (zeroCts i j))
    (hout : ∀ i : Fin N, ¬ (boxes i).Contains x y) :
    (∀ j, Encrypts K false (1 / 16)
      ((locPIRCircuit N hl m).eval (tfheHomInterp boot)
        (packLocPIRInputs encX encY encBoxes services zeroCts) j)) ∧
    (∀ j, decrypt K ((locPIRCircuit N hl m).eval (tfheHomInterp boot)
        (packLocPIRInputs encX encY encBoxes services zeroCts) j) = false) := by
  have hin := packLocPIRInputs_encrypts x y boxes services encX encY encBoxes zeroCts
    hx hy hboxes hzero
  have henc : ∀ j, Encrypts K false (1 / 16)
      ((locPIRCircuit N hl m).eval (tfheHomInterp boot)
        (packLocPIRInputs encX encY encBoxes services zeroCts) j) := by
    intro j
    simpa [eval_locPIRCircuit_bool_of_not_mem hl x y boxes services hout] using
      eval_tfheHomInterp_encrypts boot (locPIRCircuit N hl m)
        (Fin.append (Fin.append x y) (packDatabase boxes services))
        (packLocPIRInputs encX encY encBoxes services zeroCts) hin j
  exact ⟨henc, fun j ↦ decrypt_eq_of_encrypts_sixteenth (henc j)⟩

/-! ### Section 5.2 Complexity, Parallel Depth, and Source Note 3 (`main.tex:522,557`) -/

/-- Exact total bootstrapped gate count of `LocPIR` (`main.tex:522`):
`12 N l` (comparison) + `3 N` (box validation) + `N m` (`bitwiseAND`) + `N m` (`HomAddXOR`)
`= N * (12 * l + 2 * m + 3)`. -/
theorem circuitBootCost_locPIRCircuit (N : ℕ) {l : ℕ} (hl : 1 ≤ l) (m : ℕ) :
    circuitBootCost (locPIRCircuit N hl m) = N * (12 * l + 2 * m + 3) := by
  simp only [locPIRCircuit, circuitBootCost_comp, circuitBootCost_locPIRMaskAllCircuit,
    circuitBootCost_homAddXorCircuit]
  have h1 : N * (12 * l + 3 + m) + N * m = N * (12 * l + 2 * m + 3) := by
    rw [← Nat.mul_add]
    congr 1
    omega
  exact h1

/-- Exact stage decomposition matching Table 2 and Section 5.2 (`main.tex:499,522`):
`comparison = 12 N l`, `validation (box + bitwiseAND) = N (m + 3)`, `homAddXOR = N m`. -/
theorem circuitBootCost_locPIRCircuit_stages (N : ℕ) {l : ℕ} (hl : 1 ≤ l) (m : ℕ) :
    circuitBootCost (locPIRCircuit N hl m) =
      12 * N * l + N * (m + 3) + N * m := by
  rw [circuitBootCost_locPIRCircuit]
  ring

/-- Asymptotic `Θ(N(l + m))` total complexity bound (`main.tex:522`) for `l + m ≥ 1` (in
particular whenever `1 ≤ l`). -/
theorem bootCost_locPIRCircuit_bounds (N : ℕ) {l : ℕ} (hl : 1 ≤ l) (m : ℕ) :
    2 * N * (l + m) ≤ circuitBootCost (locPIRCircuit N hl m) ∧
      circuitBootCost (locPIRCircuit N hl m) ≤ 15 * N * (l + m) := by
  rw [circuitBootCost_locPIRCircuit]
  constructor
  · calc
      2 * N * (l + m) = N * (2 * l + 2 * m) := by ring
      _ ≤ N * (12 * l + 2 * m + 3) := Nat.mul_le_mul_left N (by omega)
  · calc
      N * (12 * l + 2 * m + 3) ≤ N * (15 * l + 15 * m) :=
        Nat.mul_le_mul_left N (by omega)
      _ = 15 * N * (l + m) := by ring

/-- Source Note 3 (`main.tex:522`): the combined Validation stage (`3 N` box-validation `HomAND`
gates + `N m` `bitwiseAND` gates = `N * (m + 3)`) is `Θ(N m)` and is not bounded by `O(N + m)`. -/
theorem validation_stage_not_add_linear :
    ¬ ∃ C : ℕ, ∀ N m : ℕ, N * (m + 3) ≤ C * (N + m) := by
  rintro ⟨C, hC⟩
  have h := hC (2 * C + 1) (2 * C + 1)
  have h1 : (2 * C + 1) * (2 * C + 1 + 3) = 4 * C * C + 10 * C + 4 := by
    have : 2 * C + 1 + 3 = 2 * C + 4 := by omega
    rw [this, Nat.add_mul, Nat.mul_add, Nat.mul_add]
    have h4 : 2 * C * (2 * C) = 4 * C * C := by
      rw [Nat.mul_assoc 2 C (2 * C), Nat.mul_left_comm C 2 C, ← Nat.mul_assoc, ← Nat.mul_assoc]
    omega
  have h2 : C * (2 * C + 1 + (2 * C + 1)) = 4 * C * C + 2 * C := by
    have : 2 * C + 1 + (2 * C + 1) = 4 * C + 2 := by omega
    rw [this, Nat.mul_add]
    have h4 : C * (4 * C) = 4 * C * C := by
      rw [Nat.mul_left_comm, Nat.mul_assoc]
    omega
  omega

/-- Parallel bootstrapping depth bound (`main.tex:557-559`, "Highly Parallel Structure"):
all `N` bounding-box evaluations, `4 N` comparisons, and `N m` `bitwiseAND` gates execute in
depth `3 * l + 3` independent of `N` and `m`, giving total depth at most `3 * l + 3 + N`. -/
theorem depthWith_locPIRCircuit_le (N : ℕ) {l : ℕ} (hl : 1 ≤ l) (m : ℕ) :
    (locPIRCircuit N hl m).depthWith opBootCost ≤ 3 * l + 3 + N := by
  have hcomp := Cslib.Circuits.Circuit.depthWith_comp_le opBootCost
    (homAddXorCircuit N m) (locPIRMaskAllCircuit N hl m)
  have hsum := depthWith_homAddXorCircuit_le N m
  have hmask := depthWith_locPIRMaskAllCircuit_le N hl m
  change ((homAddXorCircuit N m).comp (locPIRMaskAllCircuit N hl m)).depthWith opBootCost ≤
    3 * l + 3 + N
  omega

end Papers.arxiv_2407_19871
