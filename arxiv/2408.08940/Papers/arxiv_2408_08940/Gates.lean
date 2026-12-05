module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Varun Puram, Ruthvik Rao Bobbili, Johnson P
   Thomas, "Quantum Algorithm for Jaccard Similarity", arXiv:2408.08940,
   https://arxiv.org/abs/2408.08940. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.Parallel
public import Papers.arxiv_2408_08940.Defs
import CslibFrontier.Computability.Circuit.Quantum.Code
import Mathlib.Tactic.FinCases

/-!
# Multi-Controlled NOT Gates, Three-Register Layout, and Controlled Binary Incrementer

Builds the quantum circuit primitives used by Algorithms 1 and 2 of Varun Puram, Ruthvik Rao
Bobbili, and Johnson P Thomas, *Quantum Algorithm for Jaccard Similarity* (`arXiv:2408.08940`),
directly on `Cslib.Quantum` (`CslibFrontier.Computability.Circuit.Quantum.Basic` and
`CslibFrontier.Computability.Circuit.Quantum.Parallel`).

## Main definitions

* `Papers.arxiv_2408_08940.multiControlledNot`: the `k`-controlled NOT unitary gate
  `C^k X : Cslib.Quantum.Gate (k + 1)` with controls `0, …, k - 1` and target `k`.
* `Papers.arxiv_2408_08940.placedMCX`, `placedNot`, `placedCnot`: placed gates on an `n`-qubit
  register.
* `Papers.arxiv_2408_08940.xWire`, `yWire`, `cWire`, `regState`, `regX`, `regY`, `regC`:
  three-register decomposition `Q_x^{⊗ N} ⊗ Q_y^{⊗ N} ⊗ Q_a^{⊗ m}` on `2 * N + m` qubits
  (Equations (4) and (6)).
* `Papers.arxiv_2408_08940.counterMeasureProb`, `counterMeasurePMF`: computational-basis
  measurement probabilities and marginal outcome distribution on the `m`-qubit counter register.
* `Papers.arxiv_2408_08940.ctrlIncCircuit`: descending-order multi-controlled NOT cascade that
  increments the `m`-qubit counter register by `1` modulo `2 ^ m` whenever all external controls
  are `1`.

## Main results

* `Papers.arxiv_2408_08940.multiControlledNot_zero`, `multiControlledNot_one`,
  `multiControlledNot_two`: exact coincidence of `multiControlledNot` with `Cslib.Quantum.Gate.not`,
  `Cslib.Quantum.Gate.cnot`, and `Cslib.Quantum.Gate.toffoli`.
* `Papers.arxiv_2408_08940.eval_placedMCX_ket`: exact computational-basis action of a placed
  multi-controlled NOT gate.
* `Papers.arxiv_2408_08940.ket_regState_apply`: factorization of `|x⟩ ⊗ |y⟩ ⊗ |a⟩` as a
  three-register tensor product (Equations (4) and (6)).
* `Papers.arxiv_2408_08940.eval_ctrlIncCircuit_ket`: exact unitary action of the controlled
  binary incrementer on any three-register basis state.
-/

public section

namespace Papers.arxiv_2408_08940

open Cslib.Quantum Finset

/-! ### Multi-controlled NOT gate (`C^k X`) -/

/-- Classical bit-string involution of the `k`-controlled NOT gate: wires `0, …, k - 1` are
controls and wire `k` (`Fin.last k`) is the target. -/
def mcxFun (k : ℕ) (z : Fin (k + 1) → Bool) : Fin (k + 1) → Bool :=
  Function.update z (Fin.last k)
    (z (Fin.last k) ^^ decide (∀ i : Fin k, z i.castSucc = true))

/-- `mcxFun k` is an involution on `{0, 1}^{k + 1}`. -/
theorem mcxFun_involutive (k : ℕ) : Function.Involutive (mcxFun k) := by
  intro z
  funext j
  by_cases hj : j = Fin.last k
  · subst hj
    simp [mcxFun]
  · simp [mcxFun, Function.update_of_ne hj]

/-- The **`k`-controlled NOT gate** `C^k X` as a `(k + 1)`-qubit unitary gate
(`Cslib.Quantum.Gate (k + 1)`), with controls on wires `0, …, k - 1` and target on wire `k`. -/
noncomputable def multiControlledNot (k : ℕ) : Gate (k + 1) :=
  Gate.ofInvolutive (mcxFun k) (mcxFun_involutive k)

private theorem ofInvolutive_congr {k : ℕ} {f g : (Fin k → Bool) → Fin k → Bool}
    (hf : Function.Involutive f) (hg : Function.Involutive g) (h : ∀ z, f z = g z) :
    Gate.ofInvolutive f hf = Gate.ofInvolutive g hg := by
  have hp : hf.toPerm f = hg.toPerm g := Equiv.ext h
  simp [Gate.ofInvolutive, hp]

/-- `multiControlledNot k` is self-inverse (`(C^k X)² = I`). -/
theorem multiControlledNot_mul_self (k : ℕ) :
    multiControlledNot k * multiControlledNot k = 1 := by
  let σ := (mcxFun_involutive k).toPerm (mcxFun k)
  have hσ : σ⁻¹ * σ⁻¹ = 1 :=
    Equiv.ext fun z ↦ mcxFun_involutive k z
  apply Subtype.ext
  change σ⁻¹.permMatrix ℂ * σ⁻¹.permMatrix ℂ = 1
  rw [← Matrix.permMatrix_mul, hσ, Matrix.permMatrix_one]

/-- The `0`-controlled NOT gate coincides with `Cslib.Quantum.Gate.not` (`X`). -/
theorem multiControlledNot_zero : multiControlledNot 0 = Gate.not := by
  refine ofInvolutive_congr (mcxFun_involutive 0) _ fun x ↦ ?_
  funext i
  fin_cases i
  simp [mcxFun]

/-- The `1`-controlled NOT gate coincides with `Cslib.Quantum.Gate.cnot` (`CX`). -/
theorem multiControlledNot_one : multiControlledNot 1 = Gate.cnot := by
  refine ofInvolutive_congr (mcxFun_involutive 1) _ fun x ↦ ?_
  funext i
  fin_cases i <;> simp [mcxFun]

/-- The `2`-controlled NOT gate coincides with `Cslib.Quantum.Gate.toffoli` (`CCX`). -/
theorem multiControlledNot_two : multiControlledNot 2 = Gate.toffoli := by
  refine ofInvolutive_congr (mcxFun_involutive 2) _ fun x ↦ ?_
  funext i
  fin_cases i
  · simp [mcxFun]
  · simp [mcxFun]
  · simp only [mcxFun, Fin.isValue, Fin.reduceLast]
    congr 1
    cases h0 : x 0 <;> cases h1 : x 1 <;> simp [Fin.forall_fin_two, h0, h1]

/-- Place `multiControlledNot k` on the ordered distinct wires `wires : Fin (k + 1) ↪ Fin n`,
where `wires i.castSucc` are the `k` control qubits and `wires (Fin.last k)` is the target. -/
noncomputable def placedMCX {n k : ℕ} (wires : Fin (k + 1) ↪ Fin n) : PlacedGate n :=
  ⟨k + 1, multiControlledNot k, wires⟩

/-- Exact basis-state action of a placed multi-controlled NOT gate. -/
theorem eval_placedMCX_ket {n k : ℕ} (wires : Fin (k + 1) ↪ Fin n) (s : Fin n → Bool) :
    (placedMCX wires).eval (ket s) =
      ket (Function.update s (wires (Fin.last k))
        (s (wires (Fin.last k)) ^^ decide (∀ i : Fin k, s (wires i.castSucc) = true))) := by
  exact PlacedGate.eval_ofPerm_ket_of_update
    ((mcxFun_involutive k).toPerm (mcxFun k)) wires (Fin.last k)
    (fun z ↦ z (Fin.last k) ^^ decide (∀ i : Fin k, z i.castSucc = true))
    (fun _ ↦ rfl) s

/-- Place `Cslib.Quantum.Gate.not` (`X`) on qubit `q`. -/
noncomputable def placedNot {n : ℕ} (q : Fin n) : PlacedGate n :=
  ⟨1, Gate.not, ⟨fun _ ↦ q, fun i j _ ↦ Subsingleton.elim i j⟩⟩

/-- Exact basis-state action of a placed `X` gate: flips qubit `q`. -/
theorem eval_placedNot_ket {n : ℕ} (q : Fin n) (s : Fin n → Bool) :
    (placedNot q).eval (ket s) = ket (Function.update s q (!s q)) := by
  let w : Fin 1 ↪ Fin n := ⟨fun _ ↦ q, fun i j _ ↦ Subsingleton.elim i j⟩
  have h := PlacedGate.eval_ofPerm_ket_of_update
    (σ := Function.Involutive.toPerm (fun x : Fin 1 → Bool ↦ fun _ ↦ !x 0)
      (fun x ↦ by funext i; fin_cases i; simp))
    w 0 (fun z ↦ !z 0) (fun z ↦ by funext i; fin_cases i; rfl) s
  exact h

/-- Place `Cslib.Quantum.Gate.cnot` (`CX`) with control qubit `ctrl` and distinct target `tgt`. -/
noncomputable def placedCnot {n : ℕ} (ctrl tgt : Fin n) (hne : ctrl ≠ tgt) : PlacedGate n :=
  ⟨2, Gate.cnot, ⟨![ctrl, tgt], by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij hne | exact absurd hij.symm hne⟩⟩

/-- Exact basis-state action of a placed CNOT gate: `|ctrl, tgt⟩ ↦ |ctrl, tgt ⊕ ctrl⟩`. -/
theorem eval_placedCnot_ket {n : ℕ} (ctrl tgt : Fin n) (hne : ctrl ≠ tgt) (s : Fin n → Bool) :
    (placedCnot ctrl tgt hne).eval (ket s) = ket (Function.update s tgt (s tgt ^^ s ctrl)) := by
  let w : Fin 2 ↪ Fin n := ⟨![ctrl, tgt], by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij hne | exact absurd hij.symm hne⟩
  have h := PlacedGate.eval_ofPerm_ket_of_update
    (σ := Function.Involutive.toPerm (fun x : Fin 2 → Bool ↦ Function.update x 1 (x 1 ^^ x 0))
      (fun x ↦ by funext i; fin_cases i <;> simp [Function.update]))
    w 1 (fun z ↦ z 1 ^^ z 0) (fun _ ↦ rfl) s
  exact h

/-! ### Three-register layout `Q_x^{⊗ N} ⊗ Q_y^{⊗ N} ⊗ Q_a^{⊗ m}` (Equations (4) and (6)) -/

/-- Wire embedding for the `N`-qubit input register `Q_x` inside the `(2 * N + m)`-qubit system. -/
def xWire (N m : ℕ) : Fin N ↪ Fin (2 * N + m) :=
  blockEmb 0 (by omega)

/-- Wire embedding for the `N`-qubit input register `Q_y` inside the `(2 * N + m)`-qubit system. -/
def yWire (N m : ℕ) : Fin N ↪ Fin (2 * N + m) :=
  blockEmb N (by omega)

/-- Wire embedding for the `m`-qubit counter register `Q_a` / `Q_b` inside the `(2 * N + m)`-qubit
system. -/
def cWire (N m : ℕ) : Fin m ↪ Fin (2 * N + m) :=
  blockEmb (2 * N) (by omega)

@[simp]
theorem xWire_val (N m : ℕ) (i : Fin N) : (xWire N m i : ℕ) = i := by
  simp [xWire, blockEmb_apply_val]

@[simp]
theorem yWire_val (N m : ℕ) (i : Fin N) : (yWire N m i : ℕ) = i + N := by
  simp [yWire, blockEmb_apply_val]

@[simp]
theorem cWire_val (N m : ℕ) (k : Fin m) : (cWire N m k : ℕ) = k + 2 * N := by
  simp [cWire, blockEmb_apply_val]

theorem xWire_ne_yWire (N m : ℕ) (i j : Fin N) : xWire N m i ≠ yWire N m j := by
  intro h
  have := congrArg Fin.val h
  simp only [xWire_val, yWire_val] at this
  omega

theorem xWire_ne_cWire (N m : ℕ) (i : Fin N) (k : Fin m) : xWire N m i ≠ cWire N m k := by
  intro h
  have := congrArg Fin.val h
  simp only [xWire_val, cWire_val] at this
  omega

theorem yWire_ne_cWire (N m : ℕ) (i : Fin N) (k : Fin m) : yWire N m i ≠ cWire N m k := by
  intro h
  have := congrArg Fin.val h
  simp only [yWire_val, cWire_val] at this
  omega

/-- Assemble bit strings `(x, y, a)` of registers `Q_x^{⊗ N}`, `Q_y^{⊗ N}`, and `Q_a^{⊗ m}` into
a `(2 * N + m)`-qubit computational basis label. -/
def regState {N m : ℕ} (x y : Fin N → Bool) (a : Fin m → Bool) : Fin (2 * N + m) → Bool :=
  fun q ↦
    if h₁ : (q : ℕ) < N then x ⟨q, h₁⟩
    else if h₂ : (q : ℕ) < 2 * N then y ⟨q - N, by omega⟩
    else a ⟨q - 2 * N, by omega⟩

/-- Extract register `Q_x` from a `(2 * N + m)`-qubit basis string. -/
def regX {N m : ℕ} (s : Fin (2 * N + m) → Bool) : Fin N → Bool :=
  s ∘ xWire N m

/-- Extract register `Q_y` from a `(2 * N + m)`-qubit basis string. -/
def regY {N m : ℕ} (s : Fin (2 * N + m) → Bool) : Fin N → Bool :=
  s ∘ yWire N m

/-- Extract the counter register `Q_a` / `Q_b` from a `(2 * N + m)`-qubit basis string. -/
def regC {N m : ℕ} (s : Fin (2 * N + m) → Bool) : Fin m → Bool :=
  s ∘ cWire N m

@[simp]
theorem regState_xWire {N m : ℕ} (x y : Fin N → Bool) (a : Fin m → Bool) (i : Fin N) :
    regState x y a (xWire N m i) = x i := by
  simp [regState, i.isLt]

@[simp]
theorem regState_yWire {N m : ℕ} (x y : Fin N → Bool) (a : Fin m → Bool) (i : Fin N) :
    regState x y a (yWire N m i) = y i := by
  have h1 : ¬((yWire N m i : ℕ) < N) := by simp
  have h2 : (yWire N m i : ℕ) < 2 * N := by simp; omega
  simp only [regState, h1, ↓reduceDIte, h2]
  congr 1
  ext
  simp

@[simp]
theorem regState_cWire {N m : ℕ} (x y : Fin N → Bool) (a : Fin m → Bool) (k : Fin m) :
    regState x y a (cWire N m k) = a k := by
  have h1 : ¬((cWire N m k : ℕ) < N) := by simp; omega
  have h2 : ¬((cWire N m k : ℕ) < 2 * N) := by simp
  simp only [regState, h1, ↓reduceDIte, h2]
  congr 1
  ext
  simp

@[simp]
theorem regX_regState {N m : ℕ} (x y : Fin N → Bool) (a : Fin m → Bool) :
    regX (regState x y a) = x := by
  funext i
  exact regState_xWire x y a i

@[simp]
theorem regY_regState {N m : ℕ} (x y : Fin N → Bool) (a : Fin m → Bool) :
    regY (regState x y a) = y := by
  funext i
  exact regState_yWire x y a i

@[simp]
theorem regC_regState {N m : ℕ} (x y : Fin N → Bool) (a : Fin m → Bool) :
    regC (regState x y a) = a := by
  funext k
  exact regState_cWire x y a k

/-- Every `(2 * N + m)`-qubit basis string splits uniquely into its three register slices. -/
theorem regState_eta {N m : ℕ} (s : Fin (2 * N + m) → Bool) :
    regState (regX s) (regY s) (regC s) = s := by
  funext q
  simp only [regState, regX, regY, regC, Function.comp_apply]
  split_ifs with h₁ h₂
  · congr 1
  · congr 1; ext; simp [Nat.sub_add_cancel (Nat.le_of_not_lt h₁)]
  · congr 1; ext; simp [Nat.sub_add_cancel (Nat.le_of_not_lt h₂)]

/-- The all-zero `(2 * N + m)`-qubit basis string equals `regState 0 0 0`. -/
theorem regState_false (N m : ℕ) :
    regState (fun _ : Fin N ↦ false) (fun _ : Fin N ↦ false) (fun _ : Fin m ↦ false) =
      fun _ ↦ false := by
  funext q
  simp [regState]

/-- Updating wire `xWire N m i` updates only coordinate `i` of register `Q_x`. -/
theorem update_regState_xWire {N m : ℕ} (x y : Fin N → Bool) (a : Fin m → Bool)
    (i : Fin N) (b : Bool) :
    Function.update (regState x y a) (xWire N m i) b =
      regState (Function.update x i b) y a := by
  rw [← regState_eta (Function.update (regState x y a) (xWire N m i) b)]
  congr 1
  · funext j
    simp only [regX, Function.comp_apply, Function.update_apply,
      (xWire N m).injective.eq_iff, regState_xWire]
  · funext j
    simp [regY, Function.update_of_ne (xWire_ne_yWire N m i j).symm]
  · funext k
    simp [regC, Function.update_of_ne (xWire_ne_cWire N m i k).symm]

/-- Updating wire `yWire N m i` updates only coordinate `i` of register `Q_y`. -/
theorem update_regState_yWire {N m : ℕ} (x y : Fin N → Bool) (a : Fin m → Bool)
    (i : Fin N) (b : Bool) :
    Function.update (regState x y a) (yWire N m i) b =
      regState x (Function.update y i b) a := by
  rw [← regState_eta (Function.update (regState x y a) (yWire N m i) b)]
  congr 1
  · funext j
    simp [regX, Function.update_of_ne (xWire_ne_yWire N m j i)]
  · funext j
    simp only [regY, Function.comp_apply, Function.update_apply,
      (yWire N m).injective.eq_iff, regState_yWire]
  · funext k
    simp [regC, Function.update_of_ne (yWire_ne_cWire N m i k).symm]

/-- Updating wire `cWire N m k` updates only coordinate `k` of the counter register `Q_a`/`Q_b`. -/
theorem update_regState_cWire {N m : ℕ} (x y : Fin N → Bool) (a : Fin m → Bool)
    (k : Fin m) (b : Bool) :
    Function.update (regState x y a) (cWire N m k) b =
      regState x y (Function.update a k b) := by
  rw [← regState_eta (Function.update (regState x y a) (cWire N m k) b)]
  congr 1
  · funext j
    simp [regX, Function.update_of_ne (xWire_ne_cWire N m j k)]
  · funext j
    simp [regY, Function.update_of_ne (yWire_ne_cWire N m j k)]
  · funext r
    simp only [regC, Function.comp_apply, Function.update_apply,
      (cWire N m).injective.eq_iff, regState_cWire]

/-- **Equations (4) and (6) tensor-product factorization**: the amplitudes of `ket (regState x y a)`
factor coordinatewise as `|x⟩ ⊗ |y⟩ ⊗ |a⟩`. -/
theorem ket_regState_apply {N m : ℕ} (x y : Fin N → Bool) (a : Fin m → Bool)
    (s : Fin (2 * N + m) → Bool) :
    (ket (regState x y a)).ofLp s =
      (ket x).ofLp (regX s) * (ket y).ofLp (regY s) * (ket a).ofLp (regC s) := by
  have heq : s = regState x y a ↔ regX s = x ∧ regY s = y ∧ regC s = a := by
    constructor
    · rintro rfl
      simp
    · rintro ⟨hx, hy, ha⟩
      rw [← regState_eta s, hx, hy, ha]
  simp only [ket_apply, heq]
  by_cases hx : regX s = x <;> by_cases hy : regY s = y <;> by_cases ha : regC s = a <;>
    simp [hx, hy, ha]

/-! ### Measurement of the `m`-qubit counter register -/

/-- The set of `(2 * N + m)`-qubit basis outcomes whose counter register equals `a`. -/
def counterEvent (N m : ℕ) (a : Fin m → Bool) : Finset (Fin (2 * N + m) → Bool) :=
  univ.filter fun s ↦ regC s = a

/-- Probability of obtaining bit string `a` when measuring the counter register of state `ψ`. -/
noncomputable def counterMeasureProb {N m : ℕ} (ψ : Qubits (2 * N + m)) (a : Fin m → Bool) : ℝ :=
  measureProb ψ (counterEvent N m a)

/-- Marginal probability mass function obtained by running `C` on basis state `s₀` and measuring
the `m`-qubit counter register `Q_a` / `Q_b`. -/
noncomputable def counterMeasurePMF {N m : ℕ} (C : Circuit (2 * N + m))
    (s₀ : Fin (2 * N + m) → Bool) : PMF (Fin m → Bool) :=
  (C.measure s₀).map regC

/-- Measuring the counter register of `|x⟩ ⊗ |y⟩ ⊗ |a⟩` yields `a` with probability `1` and any
other bit string with probability `0`. -/
theorem counterMeasureProb_ket_regState {N m : ℕ} (x y : Fin N → Bool) (a a' : Fin m → Bool) :
    counterMeasureProb (ket (regState x y a)) a' = if a = a' then 1 else 0 := by
  simp [counterMeasureProb, counterEvent, measureProb_ket]

/-- If circuit `C` started in `|s₀⟩` ends in `|x⟩ ⊗ |y⟩ ⊗ |a⟩`, then measuring its counter
register produces the point-mass distribution `PMF.pure a`. -/
theorem counterMeasurePMF_eq_pure {N m : ℕ} {C : Circuit (2 * N + m)}
    {s₀ : Fin (2 * N + m) → Bool} {x y : Fin N → Bool} {a : Fin m → Bool}
    (hrun : C.run s₀ = ket (regState x y a)) :
    counterMeasurePMF C s₀ = PMF.pure a := by
  ext a'
  simp only [counterMeasurePMF, PMF.map_apply, PMF.pure_apply, Circuit.measure_apply, hrun,
    ket_apply]
  rw [tsum_eq_single (regState x y a)]
  · by_cases h : a' = a <;> simp [h]
  · intro s hs
    simp [hs]

/-! ### Reusable descending-order controlled binary incrementer -/

/-- Wire embedding for the single multi-controlled NOT gate targeting counter bit `k`, controlled
by external wires `extCtrls` and all lower counter bits `0, …, k - 1`. -/
def incGateWires {N m extCount : ℕ} (extCtrls : Fin extCount ↪ Fin (2 * N + m))
    (hdisj : ∀ c : Fin extCount, ∀ r : Fin m, extCtrls c ≠ cWire N m r) (k : Fin m) :
    Fin (extCount + k + 1) ↪ Fin (2 * N + m) where
  toFun r :=
    if h₁ : (r : ℕ) < extCount then extCtrls ⟨r, h₁⟩
    else if h₂ : (r : ℕ) < extCount + k then cWire N m ⟨r - extCount, by omega⟩
    else cWire N m k
  inj' r₁ r₂ h := by
    simp only at h
    split_ifs at h with h1 h2 h3 h4 h5 h6
    · have hv := congrArg Fin.val (extCtrls.injective h)
      exact Fin.ext (by simpa using hv)
    · exact absurd h (hdisj _ _)
    · exact absurd h (hdisj _ _)
    · exact absurd h.symm (hdisj _ _)
    · have hv := congrArg Fin.val ((cWire N m).injective h)
      simp only at hv
      exact Fin.ext (by omega)
    · have hv := congrArg Fin.val ((cWire N m).injective h)
      simp only at hv
      omega
    · exact absurd h.symm (hdisj _ _)
    · have hv := congrArg Fin.val ((cWire N m).injective h)
      simp only at hv
      omega
    · exact Fin.ext (by omega)

/-- Single placed multi-controlled NOT gate for target counter bit `k`. -/
noncomputable def incStepGate {N m extCount : ℕ} (extCtrls : Fin extCount ↪ Fin (2 * N + m))
    (hdisj : ∀ c : Fin extCount, ∀ r : Fin m, extCtrls c ≠ cWire N m r) (k : Fin m) :
    PlacedGate (2 * N + m) :=
  placedMCX (incGateWires extCtrls hdisj k)

/-- The underlying arity and unitary gate of `incStepGate` for target bit `k` are
`⟨extCount + k + 1, multiControlledNot (extCount + k)⟩`. -/
theorem incStepGate_gate {N m extCount : ℕ} (extCtrls : Fin extCount ↪ Fin (2 * N + m))
    (hdisj : ∀ c : Fin extCount, ∀ r : Fin m, extCtrls c ≠ cWire N m r) (k : Fin m) :
    (⟨(incStepGate extCtrls hdisj k).arity, (incStepGate extCtrls hdisj k).gate⟩ :
      Σ d, Gate d) = ⟨extCount + k + 1, multiControlledNot (extCount + k)⟩ := by
  rfl

/-- Exact basis-state action of `incStepGate`: flips bit `k` of the counter register iff all
external controls and all lower counter bits `r < k` are `1`. -/
theorem eval_incStepGate_ket {N m extCount : ℕ} (extCtrls : Fin extCount ↪ Fin (2 * N + m))
    (hdisj : ∀ c : Fin extCount, ∀ r : Fin m, extCtrls c ≠ cWire N m r) (k : Fin m)
    (x y : Fin N → Bool) (a : Fin m → Bool) :
    (incStepGate extCtrls hdisj k).eval (ket (regState x y a)) =
      ket (regState x y (Function.update a k
        (a k ^^ (decide (∀ c : Fin extCount, regState x y a (extCtrls c) = true) &&
          decide (∀ r : Fin m, (r : ℕ) < (k : ℕ) → a r = true))))) := by
  rw [incStepGate, eval_placedMCX_ket]
  have hlast : incGateWires extCtrls hdisj k (Fin.last (extCount + k)) = cWire N m k := by
    change (if h₁ : extCount + (k : ℕ) < extCount then _
      else if h₂ : extCount + (k : ℕ) < extCount + (k : ℕ) then _ else cWire N m k) = _
    have h1 : ¬(extCount + (k : ℕ) < extCount) := by omega
    simp [h1]
  rw [hlast, regState_cWire, update_regState_cWire]
  congr 4
  have hiff : (∀ i : Fin (extCount + k),
      regState x y a (incGateWires extCtrls hdisj k i.castSucc) = true) ↔
      (∀ c : Fin extCount, regState x y a (extCtrls c) = true) ∧
      (∀ r : Fin m, (r : ℕ) < (k : ℕ) → a r = true) := by
    constructor
    · intro hall
      refine ⟨fun c ↦ ?_, fun r hr ↦ ?_⟩
      · have h := hall ⟨c, by omega⟩
        change regState x y a (if h₁ : (c : ℕ) < extCount then extCtrls ⟨c, h₁⟩ else _) = true at h
        simpa [c.isLt] using h
      · have h := hall ⟨extCount + r, by omega⟩
        have hlt1 : ¬(extCount + (r : ℕ) < extCount) := by omega
        have hlt2 : extCount + (r : ℕ) < extCount + (k : ℕ) := by omega
        change regState x y a
          (if h₁ : extCount + (r : ℕ) < extCount then _
            else if h₂ : extCount + (r : ℕ) < extCount + (k : ℕ) then
              cWire N m ⟨extCount + (r : ℕ) - extCount, by omega⟩
            else _) = true at h
        simp only [hlt1, ↓reduceDIte, hlt2, regState_cWire] at h
        have hr_eq : (⟨extCount + (r : ℕ) - extCount, by omega⟩ : Fin m) = r := by
          ext; dsimp only; omega
        rwa [hr_eq] at h
    · rintro ⟨hext, hlow⟩ i
      change regState x y a
        (if h₁ : (i : ℕ) < extCount then extCtrls ⟨i, h₁⟩
          else if _ : (i : ℕ) < extCount + (k : ℕ) then
            cWire N m ⟨(i : ℕ) - extCount, by omega⟩
          else cWire N m k) = true
      split_ifs with h₁ h₂
      · exact hext ⟨i, h₁⟩
      · rw [regState_cWire]
        exact hlow ⟨i - extCount, by omega⟩ (by dsimp only; omega)
      · omega
  rw [← Bool.decide_and]
  exact decide_eq_decide.mpr hiff

/-- Descending-order prefix of the controlled binary incrementer targeting counter bits
`t - 1, t - 2, …, 0`. -/
noncomputable def ctrlIncPrefix {N m extCount : ℕ} (extCtrls : Fin extCount ↪ Fin (2 * N + m))
    (hdisj : ∀ c : Fin extCount, ∀ r : Fin m, extCtrls c ≠ cWire N m r) :
    (t : ℕ) → t ≤ m → Circuit (2 * N + m)
  | 0, _ => []
  | t + 1, ht => incStepGate extCtrls hdisj ⟨t, ht⟩ :: ctrlIncPrefix extCtrls hdisj t (by omega)

@[simp]
theorem ctrlIncPrefix_length {N m extCount : ℕ} (extCtrls : Fin extCount ↪ Fin (2 * N + m))
    (hdisj : ∀ c : Fin extCount, ∀ r : Fin m, extCtrls c ≠ cWire N m r) (t : ℕ) (ht : t ≤ m) :
    (ctrlIncPrefix extCtrls hdisj t ht).length = t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [ctrlIncPrefix, ih]

/-- Full descending-order controlled binary incrementer targeting counter bits `m - 1, …, 0`,
matching the inner loop of Algorithms 1 and 2. -/
noncomputable def ctrlIncCircuit {N m extCount : ℕ} (extCtrls : Fin extCount ↪ Fin (2 * N + m))
    (hdisj : ∀ c : Fin extCount, ∀ r : Fin m, extCtrls c ≠ cWire N m r) : Circuit (2 * N + m) :=
  ctrlIncPrefix extCtrls hdisj m le_rfl

/-- `ctrlIncCircuit` consists of exactly `m` multi-controlled NOT gates. -/
@[simp]
theorem ctrlIncCircuit_length {N m extCount : ℕ} (extCtrls : Fin extCount ↪ Fin (2 * N + m))
    (hdisj : ∀ c : Fin extCount, ∀ r : Fin m, extCtrls c ≠ cWire N m r) :
    (ctrlIncCircuit extCtrls hdisj).length = m :=
  ctrlIncPrefix_length extCtrls hdisj m le_rfl

private theorem eval_ctrlIncPrefix_ket {N m extCount : ℕ}
    (extCtrls : Fin extCount ↪ Fin (2 * N + m))
    (hdisj : ∀ c : Fin extCount, ∀ r : Fin m, extCtrls c ≠ cWire N m r)
    (t : ℕ) (ht : t ≤ m) (x y : Fin N → Bool) (a : Fin m → Bool) :
    (ctrlIncPrefix extCtrls hdisj t ht).eval (ket (regState x y a)) =
      ket (regState x y fun r ↦
        if (r : ℕ) < t then
          a r ^^ (decide (∀ c : Fin extCount, regState x y a (extCtrls c) = true) &&
            decide (∀ j : Fin m, (j : ℕ) < (r : ℕ) → a j = true))
        else a r) := by
  induction t generalizing a with
  | zero =>
    simp [ctrlIncPrefix]
  | succ t ih =>
    simp only [ctrlIncPrefix, Circuit.eval_cons]
    rw [eval_incStepGate_ket]
    let a₁ : Fin m → Bool := Function.update a ⟨t, ht⟩
      (a ⟨t, ht⟩ ^^ (decide (∀ c : Fin extCount, regState x y a (extCtrls c) = true) &&
        decide (∀ r : Fin m, (r : ℕ) < t → a r = true)))
    have ha₁_lt : ∀ r : Fin m, (r : ℕ) < t → a₁ r = a r := by
      intro r hr
      exact Function.update_of_ne
        (fun h ↦ by have hv := congrArg Fin.val h; simp only at hv; omega) _ _
    have hext_eq : ∀ c : Fin extCount,
        regState x y a₁ (extCtrls c) = regState x y a (extCtrls c) := by
      intro c
      have hupd := update_regState_cWire x y a ⟨t, ht⟩
        (a ⟨t, ht⟩ ^^ (decide (∀ c : Fin extCount, regState x y a (extCtrls c) = true) &&
          decide (∀ r : Fin m, (r : ℕ) < t → a r = true)))
      rw [← hupd]
      exact Function.update_of_ne (hdisj c ⟨t, ht⟩) _ _
    rw [ih (by omega) a₁]
    congr 2
    funext r
    by_cases hrt : (r : ℕ) < t
    · have hrt' : (r : ℕ) < t + 1 := by omega
      simp only [hrt, ↓reduceIte, hrt', ha₁_lt r hrt, hext_eq]
      congr 2
      exact decide_eq_decide.mpr (forall_congr' fun j ↦ imp_congr_right fun hj ↦ by
        rw [ha₁_lt j (by omega)])
    · by_cases hreq : (r : ℕ) = t
      · have hrfin : r = ⟨t, ht⟩ := Fin.ext hreq
        subst hrfin
        simp [a₁]
      · have hgt : ¬((r : ℕ) < t + 1) := by omega
        have hne : r ≠ ⟨t, ht⟩ := fun h ↦ hreq (congrArg Fin.val h)
        simp [hrt, hgt, a₁, Function.update_of_ne hne]

/-- **Controlled binary incrementer theorem**: `ctrlIncCircuit` leaves `Q_x` and `Q_y` intact and
applies `incBits` to the counter register `Q_a`/`Q_b` if all external controls are `1`, and leaves
it unchanged otherwise. -/
theorem eval_ctrlIncCircuit_ket {N m extCount : ℕ} (extCtrls : Fin extCount ↪ Fin (2 * N + m))
    (hdisj : ∀ c : Fin extCount, ∀ r : Fin m, extCtrls c ≠ cWire N m r)
    (x y : Fin N → Bool) (a : Fin m → Bool) :
    (ctrlIncCircuit extCtrls hdisj).eval (ket (regState x y a)) =
      ket (regState x y
        (if ∀ c : Fin extCount, regState x y a (extCtrls c) = true then incBits a else a)) := by
  rw [ctrlIncCircuit, eval_ctrlIncPrefix_ket]
  congr 2
  funext r
  by_cases hc : ∀ c : Fin extCount, regState x y a (extCtrls c) = true
  · rw [ite_eq_left r.isLt, ite_eq_left hc, incBits_apply, decide_eq_true hc, Bool.true_and]
  · simp [r.isLt, hc]

/-- **Modular arithmetic form of `eval_ctrlIncCircuit_ket`**: on `|x⟩ ⊗ |y⟩ ⊗ |natToBits m v⟩`,
the controlled incrementer updates the encoded integer to `v + 1` (mod `2 ^ m`) iff all external
controls are `1`. -/
theorem eval_ctrlIncCircuit_natToBits {N m extCount : ℕ}
    (extCtrls : Fin extCount ↪ Fin (2 * N + m))
    (hdisj : ∀ c : Fin extCount, ∀ r : Fin m, extCtrls c ≠ cWire N m r)
    (x y : Fin N → Bool) (v : ℕ) :
    (ctrlIncCircuit extCtrls hdisj).eval (ket (regState x y (natToBits m v))) =
      ket (regState x y (natToBits m (v +
        if ∀ c : Fin extCount, regState x y (natToBits m v) (extCtrls c) = true then
          1
        else 0))) := by
  rw [eval_ctrlIncCircuit_ket]
  split_ifs with hc
  · rw [incBits_natToBits]
  · simp

end Papers.arxiv_2408_08940
