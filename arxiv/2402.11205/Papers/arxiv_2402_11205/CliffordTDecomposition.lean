module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diyi Liu, Weijie Du, Lin Lin, James P.
   Vary, Chao Yang, "An Efficient Quantum Circuit for Block Encoding a Pairing Hamiltonian",
   arXiv:2402.11205 (v3), https://arxiv.org/abs/2402.11205. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_11205.CompleteCircuitAndComplexity

/-!
# Syntactic Clifford+$T$ + $CR_y$ Primitives (`arXiv:2402.11205v3`)

This module constructs an explicit syntactic gate-list representation over elementary gates
$\{H, X, T, T^\dagger, \mathrm{CNOT}, CR_y\}$ for multi-controlled NOTs via Shende–Markov
Toffolis and clean-ancilla V-chains (`circuit.tex:592`), used by `CircuitSynthesis.lean` to
compile `uhCompleteCircuitTwoCNOT` and `uhCompleteCircuitTwoCNOTLiteral` under standard Lean
axioms:

1. **Syntactic gate model (`ElemGate`, `gateListMatrix`)**:
   Every gate list compiles to an exact unitary matrix in `Matrix.unitaryGroup (Fin N → Bool) ℂ`,
   with syntactic counters `twoQubitCount`, `cnotCount`, `mcryCount`, and `tGateCount`.
2. **Shende–Markov 6-CNOT / 7-$T$ Toffoli decomposition (`toffoliCNOTGates`)**:
   Explicit 15-gate decomposition (`2 H + 6 CNOT + 7 T/T†`) with exact basis-action verification.
3. **Clean-ancilla V-chain MCX decomposition (`mcxGates`)**:
   Decomposes any $k$-controlled NOT (`k ≥ 2`) into `2 * k - 3` Toffolis using `k - 2` clean
   scratch ancillas initialized and uncomputed back to `false`.
-/

public section

open scoped Matrix Kronecker Matrix.Norms.L2Operator
open QuantumInformation

namespace Papers.arxiv_2402_11205

/-! ### 1. Elementary gate set, unitary semantics, and syntactic gate counters -/

/-- Single-qubit $T = \mathrm{diag}(1, e^{i\pi/4})$ gate on `Bool`. -/
noncomputable def tGateBool : Matrix Bool Bool ℂ :=
  Matrix.diagonal fun b : Bool ↦ if b then Complex.exp (Complex.I * Real.pi / 4) else 1

/-- Single-qubit $T^\dagger = \mathrm{diag}(1, e^{-i\pi/4})$ gate on `Bool`. -/
noncomputable def tdgGateBool : Matrix Bool Bool ℂ :=
  Matrix.diagonal fun b : Bool ↦ if b then Complex.exp (-Complex.I * Real.pi / 4) else 1

private lemma tGateBool_mem_unitaryGroup : tGateBool ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext a b
  simp only [tGateBool, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
    Matrix.one_apply, Fintype.sum_bool]
  cases a <;> cases b
  · simp
  · simp
  · simp
  · simp only [Bool.true_eq_false, ↓reduceIte, zero_mul, add_zero, RCLike.star_def]
    rw [← Complex.exp_conj]
    simp only [map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
    rw [← Complex.exp_add]
    have h0 : Complex.I * Real.pi / 4 + -Complex.I * Real.pi / 4 = 0 := by ring
    rw [h0, Complex.exp_zero]

private lemma tdgGateBool_mem_unitaryGroup : tdgGateBool ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  ext a b
  simp only [tdgGateBool, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
    Matrix.one_apply, Fintype.sum_bool]
  cases a <;> cases b
  · simp
  · simp
  · simp
  · simp only [Bool.true_eq_false, ↓reduceIte, zero_mul, add_zero, RCLike.star_def]
    rw [← Complex.exp_conj]
    simp only [map_div₀, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
    rw [← Complex.exp_add]
    have h0 : -Complex.I * Real.pi / 4 + - -Complex.I * Real.pi / 4 = 0 := by ring
    rw [h0, Complex.exp_zero]

/-- Single-qubit gate $U$ applied to wire `q` of an `N`-qubit register `Fin N → Bool`. -/
def singleQubitMatrix (N : ℕ) (q : Fin N) (U : Matrix Bool Bool ℂ) :
    Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  Matrix.of fun x y : Fin N → Bool ↦
    if ∀ i : Fin N, i ≠ q → x i = y i then U (x q) (y q) else 0

private lemma singleQubitMatrix_conjTranspose (N : ℕ) (q : Fin N) (U : Matrix Bool Bool ℂ) :
    (singleQubitMatrix N q U)ᴴ = singleQubitMatrix N q Uᴴ := by
  ext x y
  simp only [Matrix.conjTranspose_apply, singleQubitMatrix, Matrix.of_apply]
  split_ifs with h₁ h₂ h₂
  · rfl
  · exact absurd (fun i hi ↦ (h₁ i hi).symm) h₂
  · exact absurd (fun i hi ↦ (h₂ i hi).symm) h₁
  · simp

private lemma singleQubitMatrix_mul (N : ℕ) (q : Fin N) (U V : Matrix Bool Bool ℂ) :
    singleQubitMatrix N q U * singleQubitMatrix N q V = singleQubitMatrix N q (U * V) := by
  ext x z
  rw [Matrix.mul_apply]
  simp only [singleQubitMatrix, Matrix.of_apply]
  by_cases hxz : ∀ i : Fin N, i ≠ q → x i = z i
  · simp only [eq_true hxz, ite_true]
    have hfalse_ne : Function.update x q false ≠ Function.update x q true := fun h ↦ by
      have := congrFun h q; simp at this
    have hsum : (∑ w : Fin N → Bool,
        (if ∀ i, i ≠ q → x i = w i then U (x q) (w q) else 0) *
        (if ∀ i, i ≠ q → w i = z i then V (w q) (z q) else 0)) =
        (if ∀ i, i ≠ q → x i = Function.update x q false i then
          U (x q) (Function.update x q false q) else 0) *
          (if ∀ i, i ≠ q → Function.update x q false i = z i then
            V (Function.update x q false q) (z q) else 0) +
        (if ∀ i, i ≠ q → x i = Function.update x q true i then
          U (x q) (Function.update x q true q) else 0) *
          (if ∀ i, i ≠ q → Function.update x q true i = z i then
            V (Function.update x q true q) (z q) else 0) := by
      refine Finset.sum_eq_add (Function.update x q false) (Function.update x q true)
        hfalse_ne (fun w _ hne ↦ ?_) (fun h ↦ absurd (Finset.mem_univ _) h)
        (fun h ↦ absurd (Finset.mem_univ _) h)
      have hne' : ¬(∀ i, i ≠ q → x i = w i) := fun hw ↦ by
        cases hq : w q
        · apply hne.1; ext i; by_cases hi : i = q
          · subst hi; simp [hq]
          · simp [Function.update_of_ne hi, hw i hi]
        · apply hne.2; ext i; by_cases hi : i = q
          · subst hi; simp [hq]
          · simp [Function.update_of_ne hi, hw i hi]
      simp [hne']
    rw [hsum]
    have hf1 : ∀ i, i ≠ q → x i = Function.update x q false i :=
      fun i hi ↦ by simp [Function.update_of_ne hi]
    have hf2 : ∀ i, i ≠ q → Function.update x q false i = z i :=
      fun i hi ↦ by simp [Function.update_of_ne hi, hxz i hi]
    have ht1 : ∀ i, i ≠ q → x i = Function.update x q true i :=
      fun i hi ↦ by simp [Function.update_of_ne hi]
    have ht2 : ∀ i, i ≠ q → Function.update x q true i = z i :=
      fun i hi ↦ by simp [Function.update_of_ne hi, hxz i hi]
    simp only [eq_true hf1, eq_true hf2, eq_true ht1, eq_true ht2, ite_true,
      Function.update_self, Matrix.mul_apply, Fintype.sum_bool, add_comm]
  · simp only [eq_false hxz, ite_false]
    refine Finset.sum_eq_zero fun w _ ↦ ?_
    by_cases hxw : ∀ i, i ≠ q → x i = w i
    · have hwz : ¬(∀ i, i ≠ q → w i = z i) := fun h ↦ hxz fun i hi ↦ (hxw i hi).trans (h i hi)
      simp [hwz]
    · simp [hxw]

private lemma singleQubitMatrix_one (N : ℕ) (q : Fin N) :
    singleQubitMatrix N q (1 : Matrix Bool Bool ℂ) = 1 := by
  ext x y
  simp only [singleQubitMatrix, Matrix.of_apply, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · split_ifs with h heq
    · exact absurd (funext fun i ↦ if hi : i = q then hi ▸ heq else h i hi) hxy
    · rfl
    · rfl

private lemma singleQubitMatrix_mem_unitaryGroup {N : ℕ} (q : Fin N) {U : Matrix Bool Bool ℂ}
    (hU : U ∈ Matrix.unitaryGroup Bool ℂ) :
    singleQubitMatrix N q U ∈ Matrix.unitaryGroup (Fin N → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at hU ⊢
  rw [singleQubitMatrix_conjTranspose, singleQubitMatrix_mul, hU, singleQubitMatrix_one]

lemma singleQubitMatrix_mulVec_single {N : ℕ} (q : Fin N) (U : Matrix Bool Bool ℂ)
    (y : Fin N → Bool) :
    singleQubitMatrix N q U *ᵥ Pi.single y 1 =
      U false (y q) • Pi.single (Function.update y q false) 1 +
      U true (y q) • Pi.single (Function.update y q true) 1 := by
  ext x
  rw [Matrix.mulVec_single_one, Matrix.col_apply, singleQubitMatrix, Matrix.of_apply]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  have hfalse_ne : Function.update y q false ≠ Function.update y q true := fun h ↦ by
    have := congrFun h q; simp at this
  by_cases hxy : ∀ i : Fin N, i ≠ q → x i = y i
  · simp only [eq_true hxy, ite_true]
    cases hxq : x q
    · have hx0 : x = Function.update y q false :=
        funext fun i ↦ if hi : i = q then by subst hi; simp [hxq]
          else by rw [Function.update_of_ne hi, hxy i hi]
      simp [hx0, hfalse_ne]
    · have hx1 : x = Function.update y q true :=
        funext fun i ↦ if hi : i = q then by subst hi; simp [hxq]
          else by rw [Function.update_of_ne hi, hxy i hi]
      simp [hx1, hfalse_ne.symm]
  · simp only [eq_false hxy, ite_false]
    have hn0 : x ≠ Function.update y q false := fun h ↦ hxy fun i hi ↦ by
      have := congrFun h i; rwa [Function.update_of_ne hi] at this
    have hn1 : x ≠ Function.update y q true := fun h ↦ hxy fun i hi ↦ by
      have := congrFun h i; rwa [Function.update_of_ne hi] at this
    simp [hn0, hn1]

private def cnotPerm (N : ℕ) (ctrl tgt : Fin N) (h : ctrl ≠ tgt) : Equiv.Perm (Fin N → Bool) :=
  Function.Involutive.toPerm
    (fun y ↦ Function.update y tgt (xor (y ctrl) (y tgt)))
    (fun y ↦ by
      ext i
      by_cases hi : i = tgt
      · subst hi
        simp only [Function.update_self, Function.update_of_ne h]
        cases y ctrl <;> cases y i <;> rfl
      · simp [Function.update_of_ne hi])

/-- Two-qubit CNOT gate on `Fin N → Bool` (totalized to identity if `ctrl = tgt`). -/
def cnotMatrix (N : ℕ) (ctrl tgt : Fin N) : Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  if h : ctrl ≠ tgt then
    Matrix.of fun x y ↦ if x = cnotPerm N ctrl tgt h y then 1 else 0
  else 1

private lemma cnotMatrix_mem_unitaryGroup (N : ℕ) (ctrl tgt : Fin N) :
    cnotMatrix N ctrl tgt ∈ Matrix.unitaryGroup (Fin N → Bool) ℂ := by
  by_cases h : ctrl ≠ tgt
  · have hcnot : cnotMatrix N ctrl tgt =
        Matrix.of fun x y ↦ if x = cnotPerm N ctrl tgt h y then (1 : ℂ) else 0 := by
      simp [cnotMatrix, h]
    rw [hcnot, Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    ext x y
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single ((cnotPerm N ctrl tgt h).symm x)
      (fun z _ hz ↦ by
        have hne : x ≠ cnotPerm N ctrl tgt h z := fun heq ↦
          hz ((cnotPerm N ctrl tgt h).symm_apply_apply z ▸
            congrArg (cnotPerm N ctrl tgt h).symm heq.symm)
        simp [hne])
      (by simp)]
    by_cases hxy : x = y
    · subst hxy; simp
    · have hyx : y ≠ x := fun heq ↦ hxy heq.symm
      simp [hxy, hyx]
  · have hcnot : cnotMatrix N ctrl tgt = 1 := by simp [cnotMatrix, h]
    rw [hcnot]; exact OneMemClass.one_mem _

lemma cnotMatrix_mulVec_single {N : ℕ} {ctrl tgt : Fin N} (h : ctrl ≠ tgt)
    (y : Fin N → Bool) :
    cnotMatrix N ctrl tgt *ᵥ Pi.single y 1 =
      Pi.single (Function.update y tgt (xor (y ctrl) (y tgt))) 1 := by
  have hcnot : cnotMatrix N ctrl tgt =
      Matrix.of fun x y ↦ if x = cnotPerm N ctrl tgt h y then (1 : ℂ) else 0 := by
    simp [cnotMatrix, h]
  ext x
  rw [Matrix.mulVec_single_one, Matrix.col_apply, hcnot]
  simp only [Matrix.of_apply, Pi.single_apply]
  rfl

/-- Multi-controlled $R_y(\theta)$ gate on `Fin N → Bool` (totalized to identity if `tgt` is in
`ctrls.map Prod.fst`). -/
noncomputable def mcryMatrix (N : ℕ) (ctrls : List (Fin N × Bool)) (tgt : Fin N) (θ : ℝ) :
    Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  if tgt ∉ ctrls.map Prod.fst then
    Matrix.of fun x y : Fin N → Bool ↦
      if ∀ i : Fin N, i ≠ tgt → x i = y i then
        if ∀ p ∈ ctrls, x p.1 = p.2 then rotYBool θ (x tgt) (y tgt)
        else (1 : Matrix Bool Bool ℂ) (x tgt) (y tgt)
      else 0
  else 1

private lemma mcryMatrix_mem_unitaryGroup (N : ℕ) (ctrls : List (Fin N × Bool)) (tgt : Fin N)
    (θ : ℝ) :
    mcryMatrix N ctrls tgt θ ∈ Matrix.unitaryGroup (Fin N → Bool) ℂ := by
  by_cases hnot : tgt ∉ ctrls.map Prod.fst
  · have hdef : mcryMatrix N ctrls tgt θ =
        Matrix.of fun x y : Fin N → Bool ↦
          if ∀ i : Fin N, i ≠ tgt → x i = y i then
            if ∀ p ∈ ctrls, x p.1 = p.2 then rotYBool θ (x tgt) (y tgt)
            else (1 : Matrix Bool Bool ℂ) (x tgt) (y tgt)
          else 0 := by
      simp [mcryMatrix, hnot]
    rw [hdef, Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    ext x z
    rw [Matrix.mul_apply]
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
    by_cases hxz : ∀ i : Fin N, i ≠ tgt → x i = z i
    · have hc_eq : (∀ p ∈ ctrls, x p.1 = p.2) ↔ (∀ p ∈ ctrls, z p.1 = p.2) := by
        refine forall₂_congr fun p hp ↦ ?_
        have hne : p.1 ≠ tgt := fun heq ↦ hnot (heq ▸ List.mem_map.mpr ⟨p, hp, rfl⟩)
        rw [hxz p.1 hne]
      have hfalse_ne : Function.update x tgt false ≠ Function.update x tgt true := fun h ↦ by
        have := congrFun h tgt; simp at this
      have hsum : (∑ w : Fin N → Bool,
          (if ∀ i, i ≠ tgt → x i = w i then
            if ∀ p ∈ ctrls, x p.1 = p.2 then rotYBool θ (x tgt) (w tgt)
            else (if x tgt = w tgt then (1 : ℂ) else 0) else 0) *
          star (if ∀ i, i ≠ tgt → z i = w i then
            if ∀ p ∈ ctrls, z p.1 = p.2 then rotYBool θ (z tgt) (w tgt)
            else (if z tgt = w tgt then (1 : ℂ) else 0) else 0)) =
          (if ∀ p ∈ ctrls, x p.1 = p.2 then rotYBool θ (x tgt) false
            else (if x tgt = false then (1 : ℂ) else 0)) *
            star (if ∀ p ∈ ctrls, x p.1 = p.2 then rotYBool θ (z tgt) false
              else (if z tgt = false then (1 : ℂ) else 0)) +
          (if ∀ p ∈ ctrls, x p.1 = p.2 then rotYBool θ (x tgt) true
            else (if x tgt = true then (1 : ℂ) else 0)) *
            star (if ∀ p ∈ ctrls, x p.1 = p.2 then rotYBool θ (z tgt) true
              else (if z tgt = true then (1 : ℂ) else 0)) := by
        have hfx : ∀ i, i ≠ tgt → x i = Function.update x tgt false i :=
          fun i hi ↦ (Function.update_of_ne hi false x).symm
        have hfz : ∀ i, i ≠ tgt → z i = Function.update x tgt false i :=
          fun i hi ↦ (hxz i hi).symm.trans (hfx i hi)
        have htx : ∀ i, i ≠ tgt → x i = Function.update x tgt true i :=
          fun i hi ↦ (Function.update_of_ne hi true x).symm
        have htz : ∀ i, i ≠ tgt → z i = Function.update x tgt true i :=
          fun i hi ↦ (hxz i hi).symm.trans (htx i hi)
        rw [Finset.sum_eq_add (Function.update x tgt false) (Function.update x tgt true)
          hfalse_ne
          (fun w _ hne ↦ by
            have hn : ¬(∀ i, i ≠ tgt → x i = w i) := fun hw ↦ by
              cases hq : w tgt
              · apply hne.1; ext i; by_cases hi : i = tgt
                · subst hi; simp [hq]
                · rw [Function.update_of_ne hi, hw i hi]
              · apply hne.2; ext i; by_cases hi : i = tgt
                · subst hi; simp [hq]
                · rw [Function.update_of_ne hi, hw i hi]
            simp [hn])
          (fun h ↦ absurd (Finset.mem_univ _) h) (fun h ↦ absurd (Finset.mem_univ _) h)]
        simp only [eq_true hfx, eq_true hfz, eq_true htx, eq_true htz, ite_true, hc_eq,
          Function.update_self]
      rw [hsum]
      by_cases hc : ∀ p ∈ ctrls, x p.1 = p.2
      · simp only [eq_true hc, ite_true]
        have hU := Matrix.mem_unitaryGroup_iff.mp (rotYBool_mem_unitaryGroup θ)
        have hU_entry := congrFun (congrFun hU (x tgt)) (z tgt)
        simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
          Fintype.sum_bool, Matrix.one_apply] at hU_entry
        have hU' : rotYBool θ (x tgt) false * star (rotYBool θ (z tgt) false) +
            rotYBool θ (x tgt) true * star (rotYBool θ (z tgt) true) =
            if x tgt = z tgt then (1 : ℂ) else 0 := by
          simpa only [add_comm] using hU_entry
        rw [hU']
        by_cases hxt : x tgt = z tgt
        · have heq : x = z := funext fun i ↦ if hi : i = tgt then hi ▸ hxt else hxz i hi
          simp [heq]
        · have hne : x ≠ z := fun h ↦ hxt (congrFun h tgt)
          simp [hxt, hne]
      · simp only [eq_false hc, ite_false]
        by_cases hxt : x tgt = z tgt
        · have heq : x = z := funext fun i ↦ if hi : i = tgt then hi ▸ hxt else hxz i hi
          rw [heq]
          by_cases hz0 : z tgt = false <;> simp [hz0]
        · have hne : x ≠ z := fun h ↦ hxt (congrFun h tgt)
          cases hx0 : x tgt <;> cases hz0 : z tgt <;> simp_all
    · have hne : x ≠ z := fun h ↦ hxz fun i _ ↦ congrFun h i
      simp only [eq_false hne, ite_false]
      refine Finset.sum_eq_zero fun w _ ↦ ?_
      by_cases hxw : ∀ i, i ≠ tgt → x i = w i
      · have hzw : ¬ ∀ i, i ≠ tgt → z i = w i :=
          fun h ↦ hxz fun i hi ↦ (hxw i hi).trans (h i hi).symm
        simp only [eq_false hzw, ite_false, star_zero, mul_zero]
      · simp only [eq_false hxw, ite_false, zero_mul]
  · simp only [mcryMatrix, eq_false hnot, ite_false]
    exact OneMemClass.one_mem _

/-- Syntactic elementary gate alphabet on `N` qubits (`H, X, T, T†, CNOT, MCR_y`). -/
inductive ElemGate (N : ℕ) where
  | h (q : Fin N)
  | x (q : Fin N)
  | t (q : Fin N)
  | tdg (q : Fin N)
  | cnot (ctrl tgt : Fin N)
  | mcry (ctrls : List (Fin N × Bool)) (tgt : Fin N) (θ : ℝ)

/-- Unitary matrix semantics of a single `ElemGate N`. -/
noncomputable def elemGateMatrix {N : ℕ} : ElemGate N → Matrix (Fin N → Bool) (Fin N → Bool) ℂ
  | .h q => singleQubitMatrix N q hadamardBool
  | .x q => singleQubitMatrix N q pauliXBool
  | .t q => singleQubitMatrix N q tGateBool
  | .tdg q => singleQubitMatrix N q tdgGateBool
  | .cnot c t => cnotMatrix N c t
  | .mcry ctrls tgt θ => mcryMatrix N ctrls tgt θ

/-- Unitary matrix semantics of a circuit gate list `[g₀, g₁, ...]` (applied left-to-right, so
matrix multiplication is `.reverse.prod`). -/
noncomputable def gateListMatrix {N : ℕ} (gs : List (ElemGate N)) :
    Matrix (Fin N → Bool) (Fin N → Bool) ℂ :=
  (gs.map elemGateMatrix).reverse.prod

lemma gateListMatrix_nil (N : ℕ) : gateListMatrix ([] : List (ElemGate N)) = 1 := by
  simp [gateListMatrix]

lemma gateListMatrix_singleton {N : ℕ} (g : ElemGate N) :
    gateListMatrix [g] = elemGateMatrix g := by
  simp [gateListMatrix]

lemma gateListMatrix_append {N : ℕ} (gs₁ gs₂ : List (ElemGate N)) :
    gateListMatrix (gs₁ ++ gs₂) = gateListMatrix gs₂ * gateListMatrix gs₁ := by
  simp [gateListMatrix]

theorem elemGateMatrix_mem_unitaryGroup {N : ℕ} (g : ElemGate N) :
    elemGateMatrix g ∈ Matrix.unitaryGroup (Fin N → Bool) ℂ := by
  cases g with
  | h q => exact singleQubitMatrix_mem_unitaryGroup q hadamardBool_mem_unitaryGroup
  | x q => exact singleQubitMatrix_mem_unitaryGroup q pauliXBool_mem_unitaryGroup
  | t q => exact singleQubitMatrix_mem_unitaryGroup q tGateBool_mem_unitaryGroup
  | tdg q => exact singleQubitMatrix_mem_unitaryGroup q tdgGateBool_mem_unitaryGroup
  | cnot c t => exact cnotMatrix_mem_unitaryGroup N c t
  | mcry ctrls tgt θ => exact mcryMatrix_mem_unitaryGroup N ctrls tgt θ

theorem gateListMatrix_mem_unitaryGroup {N : ℕ} (gs : List (ElemGate N)) :
    gateListMatrix gs ∈ Matrix.unitaryGroup (Fin N → Bool) ℂ := by
  refine Submonoid.list_prod_mem _ fun U hU ↦ ?_
  rw [List.mem_reverse, List.mem_map] at hU
  rcases hU with ⟨g, _, rfl⟩
  exact elemGateMatrix_mem_unitaryGroup g

/-- Syntactic CNOT count of a gate list. -/
def cnotCount {N : ℕ} : List (ElemGate N) → ℕ
  | [] => 0
  | .cnot _ _ :: tl => 1 + cnotCount tl
  | _ :: tl => cnotCount tl

/-- Syntactic controlled-rotation (`mcry`) count of a gate list. -/
def mcryCount {N : ℕ} : List (ElemGate N) → ℕ
  | [] => 0
  | .mcry _ _ _ :: tl => 1 + mcryCount tl
  | _ :: tl => mcryCount tl

/-- Syntactic two-qubit gate count (`CNOT` + `CR_y`) following `circuit.tex:592`. -/
def twoQubitCount {N : ℕ} : List (ElemGate N) → ℕ
  | [] => 0
  | .cnot _ _ :: tl => 1 + twoQubitCount tl
  | .mcry _ _ _ :: tl => 1 + twoQubitCount tl
  | _ :: tl => twoQubitCount tl

/-- Syntactic $T / T^\dagger$-gate count of a gate list. -/
def tGateCount {N : ℕ} : List (ElemGate N) → ℕ
  | [] => 0
  | .t _ :: tl => 1 + tGateCount tl
  | .tdg _ :: tl => 1 + tGateCount tl
  | _ :: tl => tGateCount tl

lemma cnotCount_append {N : ℕ} (a b : List (ElemGate N)) :
    cnotCount (a ++ b) = cnotCount a + cnotCount b := by
  induction a with
  | nil => simp [cnotCount]
  | cons g gs ih => cases g <;> simp [cnotCount, ih, Nat.add_assoc]

lemma twoQubitCount_append {N : ℕ} (a b : List (ElemGate N)) :
    twoQubitCount (a ++ b) = twoQubitCount a + twoQubitCount b := by
  induction a with
  | nil => simp [twoQubitCount]
  | cons g gs ih => cases g <;> simp [twoQubitCount, ih, Nat.add_assoc]

lemma tGateCount_append {N : ℕ} (a b : List (ElemGate N)) :
    tGateCount (a ++ b) = tGateCount a + tGateCount b := by
  induction a with
  | nil => simp [tGateCount]
  | cons g gs ih => cases g <;> simp [tGateCount, ih, Nat.add_assoc]

lemma cnotCount_nil {N : ℕ} : cnotCount ([] : List (ElemGate N)) = 0 := by simp [cnotCount]
lemma mcryCount_nil {N : ℕ} : mcryCount ([] : List (ElemGate N)) = 0 := by simp [mcryCount]
lemma twoQubitCount_nil {N : ℕ} : twoQubitCount ([] : List (ElemGate N)) = 0 := by
  simp [twoQubitCount]
lemma tGateCount_nil {N : ℕ} : tGateCount ([] : List (ElemGate N)) = 0 := by simp [tGateCount]

lemma cnotCount_cons {N : ℕ} (g : ElemGate N) (gs : List (ElemGate N)) :
    cnotCount (g :: gs) = (match g with | .cnot _ _ => 1 | _ => 0) + cnotCount gs := by
  cases g <;> simp [cnotCount]

lemma mcryCount_cons {N : ℕ} (g : ElemGate N) (gs : List (ElemGate N)) :
    mcryCount (g :: gs) = (match g with | .mcry _ _ _ => 1 | _ => 0) + mcryCount gs := by
  cases g <;> simp [mcryCount]

lemma twoQubitCount_cons {N : ℕ} (g : ElemGate N) (gs : List (ElemGate N)) :
    twoQubitCount (g :: gs) =
      (match g with | .cnot _ _ => 1 | .mcry _ _ _ => 1 | _ => 0) + twoQubitCount gs := by
  cases g <;> simp [twoQubitCount]

lemma tGateCount_cons {N : ℕ} (g : ElemGate N) (gs : List (ElemGate N)) :
    tGateCount (g :: gs) =
      (match g with | .t _ => 1 | .tdg _ => 1 | _ => 0) + tGateCount gs := by
  cases g <;> simp [tGateCount]

/-! ### 2. Shende–Markov 6-CNOT / 7-$T$ Toffoli decomposition (`circuit.tex:592`) -/

lemma xGate_mulVec_single {N : ℕ} (q : Fin N) (y : Fin N → Bool) :
    elemGateMatrix (.x q) *ᵥ Pi.single y 1 = Pi.single (Function.update y q (!y q)) 1 := by
  rw [elemGateMatrix, singleQubitMatrix_mulVec_single]
  cases hy : y q <;> simp [pauliXBool_apply]

lemma cnotGate_mulVec_single {N : ℕ} {ctrl tgt : Fin N} (h : ctrl ≠ tgt) (y : Fin N → Bool) :
    elemGateMatrix (.cnot ctrl tgt) *ᵥ Pi.single y 1 =
      Pi.single (Function.update y tgt (xor (y ctrl) (y tgt))) 1 :=
  cnotMatrix_mulVec_single h y

lemma mcryGate_mulVec_single {N : ℕ} (ctrls : List (Fin N × Bool)) (tgt : Fin N) (θ : ℝ)
    (hnot : tgt ∉ ctrls.map Prod.fst) (y : Fin N → Bool) :
    elemGateMatrix (.mcry ctrls tgt θ) *ᵥ Pi.single y 1 =
      if ∀ p ∈ ctrls, y p.1 = p.2 then
        rotYBool θ false (y tgt) • Pi.single (Function.update y tgt false) 1 +
          rotYBool θ true (y tgt) • Pi.single (Function.update y tgt true) 1
      else Pi.single y 1 := by
  ext x
  rw [Matrix.mulVec_single_one, Matrix.col_apply, elemGateMatrix, mcryMatrix]
  simp only [eq_true hnot, ite_true, Matrix.of_apply]
  by_cases hxy : ∀ i : Fin N, i ≠ tgt → x i = y i
  · simp only [eq_true hxy, ite_true]
    have hce : (∀ p ∈ ctrls, x p.1 = p.2) ↔ ∀ p ∈ ctrls, y p.1 = p.2 :=
      ⟨fun h p hp ↦ (hxy p.1 (fun heq ↦ hnot (heq ▸ List.mem_map.mpr ⟨_, hp, rfl⟩))).symm.trans
          (h p hp),
       fun h p hp ↦ (hxy p.1 (fun heq ↦ hnot (heq ▸ List.mem_map.mpr ⟨_, hp, rfl⟩))).trans
          (h p hp)⟩
    by_cases hc : ∀ p ∈ ctrls, y p.1 = p.2
    · have hcx : ∀ p ∈ ctrls, x p.1 = p.2 := hce.mpr hc
      simp only [eq_true hc, eq_true hcx, ite_true, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Pi.single_apply]
      have h01 : Function.update y tgt false ≠ Function.update y tgt true := fun h ↦ by
        have := congrFun h tgt; simp at this
      cases hxt : x tgt
      · have hxf : x = Function.update y tgt false := funext fun i ↦
          if hi : i = tgt then by subst hi; simp [hxt]
          else by rw [Function.update_of_ne hi]; exact hxy i hi
        simp [hxf, h01]
      · have hxt' : x = Function.update y tgt true := funext fun i ↦
          if hi : i = tgt then by subst hi; simp [hxt]
          else by rw [Function.update_of_ne hi]; exact hxy i hi
        simp [hxt', h01.symm]
    · have hcx : ¬ ∀ p ∈ ctrls, x p.1 = p.2 := fun h ↦ hc (hce.mp h)
      simp only [eq_false hc, eq_false hcx, ite_false]
      have heq_iff : (x = y) ↔ (x tgt = y tgt) :=
        ⟨fun h ↦ congrFun h tgt, fun ht ↦ funext fun i ↦
          if hi : i = tgt then hi ▸ ht else hxy i hi⟩
      cases hxt : x tgt <;> cases hyt : y tgt <;> simp [Pi.single_apply, heq_iff, hxt, hyt]
  · simp only [eq_false hxy, ite_false]
    have hn0 : x ≠ Function.update y tgt false := fun h ↦ hxy fun i hi ↦ by
      have := congrFun h i; rwa [Function.update_of_ne hi] at this
    have hn1 : x ≠ Function.update y tgt true := fun h ↦ hxy fun i hi ↦ by
      have := congrFun h i; rwa [Function.update_of_ne hi] at this
    have hny : x ≠ y := fun h ↦ hxy fun i _ ↦ congrFun h i
    by_cases hc : ∀ p ∈ ctrls, y p.1 = p.2
    · simp only [eq_true hc, ↓reduceIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
        eq_false hn0, eq_false hn1, mul_zero, add_zero]
    · simp only [eq_false hc, ↓reduceIte, Pi.single_apply, eq_false hny]

private lemma update_eq_self_of_eq {N : ℕ} (y : Fin N → Bool) (q : Fin N) {b : Bool}
    (hb : y q = b) : Function.update y q b = y :=
  funext fun i ↦ if hi : i = q then by subst hi; simp [hb] else Function.update_of_ne hi b y

private lemma tGate_mulVec_single {N : ℕ} (q : Fin N) (y : Fin N → Bool) :
    elemGateMatrix (.t q) *ᵥ Pi.single y 1 =
      (if y q then Complex.exp (Complex.I * Real.pi / 4) else (1 : ℂ)) • Pi.single y 1 := by
  rw [elemGateMatrix, singleQubitMatrix_mulVec_single]
  cases hy : y q <;> simp [tGateBool, update_eq_self_of_eq y q hy]

private lemma tdgGate_mulVec_single {N : ℕ} (q : Fin N) (y : Fin N → Bool) :
    elemGateMatrix (.tdg q) *ᵥ Pi.single y 1 =
      (if y q then Complex.exp (-Complex.I * Real.pi / 4) else (1 : ℂ)) • Pi.single y 1 := by
  rw [elemGateMatrix, singleQubitMatrix_mulVec_single]
  cases hy : y q <;> simp [tdgGateBool, update_eq_self_of_eq y q hy]

lemma hGate_mulVec_single {N : ℕ} (q : Fin N) (y : Fin N → Bool) :
    elemGateMatrix (.h q) *ᵥ Pi.single y 1 =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ •
        (Pi.single (Function.update y q false) 1 +
          (if y q then (-1 : ℂ) else 1) • Pi.single (Function.update y q true) 1) := by
  rw [elemGateMatrix, singleQubitMatrix_mulVec_single]
  cases hy : y q
  · simp [hadamardBool_apply, smul_add]
  · simp [hadamardBool_apply, smul_add, smul_neg]

private def cczCoreGates {N : ℕ} (c₁ c₂ tgt : Fin N) : List (ElemGate N) :=
  [ .t c₁, .t c₂, .t tgt
  , .cnot c₂ tgt, .tdg tgt
  , .cnot c₁ tgt, .t tgt
  , .cnot c₂ tgt, .tdg tgt
  , .cnot c₁ tgt
  , .cnot c₁ c₂, .tdg c₂, .cnot c₁ c₂ ]

/-- Canonical 15-gate Clifford+$T$ Toffoli decomposition (`2 H + 6 CNOT + 7 T/T†`,
Shende–Markov 2008 / Nielsen–Chuang Fig. 4.9). -/
def toffoliCNOTGates (N : ℕ) (c₁ c₂ tgt : Fin N) : List (ElemGate N) :=
  [.h tgt] ++ cczCoreGates c₁ c₂ tgt ++ [.h tgt]

lemma toffoliCNOTGates_counts (N : ℕ) (c₁ c₂ tgt : Fin N) :
    twoQubitCount (toffoliCNOTGates N c₁ c₂ tgt) = 6 ∧
      cnotCount (toffoliCNOTGates N c₁ c₂ tgt) = 6 ∧
      tGateCount (toffoliCNOTGates N c₁ c₂ tgt) = 7 := by
  simp [toffoliCNOTGates, cczCoreGates, twoQubitCount, cnotCount, tGateCount]

private lemma cczCoreGates_mulVec_single {N : ℕ} {c₁ c₂ tgt : Fin N}
    (hc₁₂ : c₁ ≠ c₂) (hc₁t : c₁ ≠ tgt) (hc₂t : c₂ ≠ tgt) (z : Fin N → Bool) :
    gateListMatrix (cczCoreGates c₁ c₂ tgt) *ᵥ Pi.single z 1 =
      (if z c₁ = true ∧ z c₂ = true ∧ z tgt = true then (-1 : ℂ) else 1) • Pi.single z 1 := by
  have hc₂₁ : c₂ ≠ c₁ := hc₁₂.symm
  have htc₁ : tgt ≠ c₁ := hc₁t.symm
  have htc₂ : tgt ≠ c₂ := hc₂t.symm
  simp only [cczCoreGates, gateListMatrix, List.map_cons, List.map_nil, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.cons_append, List.prod_cons, List.prod_nil, mul_one]
  simp only [← Matrix.mulVec_mulVec,
    show ∀ a b : Fin N, elemGateMatrix (.cnot a b) = cnotMatrix N a b from fun _ _ ↦ rfl]
  rw [tGate_mulVec_single, Matrix.mulVec_smul, tGate_mulVec_single]
  simp only [Matrix.mulVec_smul]
  rw [tGate_mulVec_single]
  simp only [Matrix.mulVec_smul]
  rw [cnotMatrix_mulVec_single hc₂t]
  rw [tdgGate_mulVec_single]
  simp only [Matrix.mulVec_smul]
  rw [cnotMatrix_mulVec_single hc₁t]
  rw [tGate_mulVec_single]
  simp only [Matrix.mulVec_smul]
  rw [cnotMatrix_mulVec_single hc₂t]
  rw [tdgGate_mulVec_single]
  simp only [Matrix.mulVec_smul]
  rw [cnotMatrix_mulVec_single hc₁t]
  rw [cnotMatrix_mulVec_single hc₁₂]
  rw [tdgGate_mulVec_single]
  simp only [Matrix.mulVec_smul]
  rw [cnotMatrix_mulVec_single hc₁₂]
  set s1 := Function.update z tgt (xor (z c₂) (z tgt))
  set s2 := Function.update s1 tgt (xor (s1 c₁) (s1 tgt))
  set s3 := Function.update s2 tgt (xor (s2 c₂) (s2 tgt))
  set s4 := Function.update s3 tgt (xor (s3 c₁) (s3 tgt))
  set s5 := Function.update s4 c₂ (xor (s4 c₁) (s4 c₂))
  set s6 := Function.update s5 c₂ (xor (s5 c₁) (s5 c₂))
  have hs1_c1 : s1 c₁ = z c₁ := Function.update_of_ne hc₁t _ _
  have hs1_c2 : s1 c₂ = z c₂ := Function.update_of_ne hc₂t _ _
  have hs1_tgt : s1 tgt = xor (z c₂) (z tgt) := Function.update_self _ _ _
  have hs2_c1 : s2 c₁ = z c₁ := (Function.update_of_ne hc₁t _ _).trans hs1_c1
  have hs2_c2 : s2 c₂ = z c₂ := (Function.update_of_ne hc₂t _ _).trans hs1_c2
  have hs2_tgt : s2 tgt = xor (z c₁) (xor (z c₂) (z tgt)) := by
    rw [show s2 tgt = xor (s1 c₁) (s1 tgt) from Function.update_self _ _ _, hs1_c1, hs1_tgt]
  have hs3_c1 : s3 c₁ = z c₁ := (Function.update_of_ne hc₁t _ _).trans hs2_c1
  have hs3_c2 : s3 c₂ = z c₂ := (Function.update_of_ne hc₂t _ _).trans hs2_c2
  have hs3_tgt : s3 tgt = xor (z c₂) (xor (z c₁) (xor (z c₂) (z tgt))) := by
    rw [show s3 tgt = xor (s2 c₂) (s2 tgt) from Function.update_self _ _ _, hs2_c2, hs2_tgt]
  have hs4_c1 : s4 c₁ = z c₁ := (Function.update_of_ne hc₁t _ _).trans hs3_c1
  have hs4_c2 : s4 c₂ = z c₂ := (Function.update_of_ne hc₂t _ _).trans hs3_c2
  have hs4_tgt : s4 tgt = xor (z c₁) (xor (z c₂) (xor (z c₁) (xor (z c₂) (z tgt)))) := by
    rw [show s4 tgt = xor (s3 c₁) (s3 tgt) from Function.update_self _ _ _, hs3_c1, hs3_tgt]
  have hs5_c1 : s5 c₁ = z c₁ := (Function.update_of_ne hc₁₂ _ _).trans hs4_c1
  have hs5_c2 : s5 c₂ = xor (z c₁) (z c₂) := by
    rw [show s5 c₂ = xor (s4 c₁) (s4 c₂) from Function.update_self _ _ _, hs4_c1, hs4_c2]
  have hs6 : s6 = z := by
    ext i
    by_cases hit : i = tgt
    · rw [hit]
      dsimp [s6]; rw [Function.update_of_ne htc₂]
      dsimp [s5]; rw [Function.update_of_ne htc₂, hs4_tgt]
      cases z c₁ <;> cases z c₂ <;> cases z tgt <;> rfl
    · by_cases hi₂ : i = c₂
      · rw [hi₂]
        dsimp [s6]; rw [Function.update_self, hs5_c1, hs5_c2]
        cases z c₁ <;> cases z c₂ <;> rfl
      · simp only [s6, s5, s4, s3, s2, s1, Function.update_of_ne hi₂, Function.update_of_ne hit]
  rw [hs6, hs1_tgt, hs2_tgt, hs3_tgt, hs5_c2]
  simp only [smul_smul]
  set φ : ℂ := Complex.exp (Complex.I * Real.pi / 4)
  have hφne : φ ≠ 0 := Complex.exp_ne_zero _
  have hφneg : Complex.exp (-Complex.I * Real.pi / 4) = φ⁻¹ := by
    rw [← Complex.exp_neg]; congr 1; ring
  have hφ4 : φ ^ 4 = -1 := by
    have hmul : φ ^ 4 = Complex.exp (Real.pi * Complex.I) := by
      simp only [φ, pow_succ, pow_zero, one_mul, ← Complex.exp_add]; congr 1; ring
    rw [hmul, Complex.exp_pi_mul_I]
  rw [hφneg]
  congr 1
  cases z c₁ <;> cases z c₂ <;> cases z tgt <;>
    simp only [Bool.false_eq_true, ↓reduceIte, and_self, and_false, and_true,
      Bool.xor_true, Bool.xor_false, Bool.not_false, Bool.not_true] <;>
    · first | (field_simp; done) | (field_simp; exact hφ4)

/-- **Verified 6-CNOT / 7-$T$ Toffoli theorem (`circuit.tex:592`)**:
for any three distinct wires `c₁, c₂, tgt : Fin N`, the 15-gate list `toffoliCNOTGates N c₁ c₂ tgt`
acts as the exact three-qubit Toffoli gate `CCX` on `Fin N → Bool`. -/
theorem toffoliCNOTGates_mulVec_single {N : ℕ} {c₁ c₂ tgt : Fin N}
    (hc₁₂ : c₁ ≠ c₂) (hc₁t : c₁ ≠ tgt) (hc₂t : c₂ ≠ tgt) (y : Fin N → Bool) :
    gateListMatrix (toffoliCNOTGates N c₁ c₂ tgt) *ᵥ Pi.single y 1 =
      Pi.single (if y c₁ = true ∧ y c₂ = true then Function.update y tgt (!y tgt) else y) 1 := by
  have hinv2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (1 / 2 : ℂ) := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hsq2 : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ 2 = (1 / 2 : ℂ) := by rw [sq, hinv2]
  simp only [toffoliCNOTGates, gateListMatrix_append, gateListMatrix_singleton,
    ← Matrix.mulVec_mulVec]
  rw [hGate_mulVec_single, Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_smul,
    cczCoreGates_mulVec_single hc₁₂ hc₁t hc₂t, Matrix.mulVec_smul,
    cczCoreGates_mulVec_single hc₁₂ hc₁t hc₂t]
  have hf1 : Function.update y tgt false c₁ = y c₁ := Function.update_of_ne hc₁t false y
  have hf2 : Function.update y tgt false c₂ = y c₂ := Function.update_of_ne hc₂t false y
  have ht1 : Function.update y tgt true c₁ = y c₁ := Function.update_of_ne hc₁t true y
  have ht2 : Function.update y tgt true c₂ = y c₂ := Function.update_of_ne hc₂t true y
  simp only [hf1, hf2, ht1, ht2, Function.update_self, Bool.false_eq_true, and_false, ↓reduceIte,
    one_smul, and_true]
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
    hGate_mulVec_single, hGate_mulVec_single]
  simp only [Function.update_idem, Function.update_self, Bool.false_eq_true, ↓reduceIte]
  rw [smul_smul, smul_add, smul_smul, smul_add]
  by_cases h12 : y c₁ = true ∧ y c₂ = true
  · simp only [eq_true h12, ite_true, neg_smul, one_smul]
    cases hy : y tgt
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      ext x
      simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, smul_add]
      ring_nf; rw [hsq2]; ring
    · simp only [↓reduceIte, Bool.not_true]
      ext x
      simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, smul_add]
      ring_nf; rw [hsq2]; ring
  · simp only [eq_false h12, ite_false, one_smul]
    cases hy : y tgt
    · simp only [Bool.false_eq_true, ↓reduceIte, update_eq_self_of_eq y tgt hy]
      ext x
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, smul_add]
      ring_nf; rw [hsq2]; ring
    · simp only [↓reduceIte, neg_smul, update_eq_self_of_eq y tgt hy]
      ext x
      simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, smul_add, one_smul]
      ring_nf; rw [hsq2]; ring

/-! ### 3. Clean-ancilla V-chain MCX decomposition (`circuit.tex:592`) -/

/-- Recursive V-chain multi-controlled NOT decomposition using `scratch` clean ancillas
initialized and uncomputed back to `false` (Vale et al. 2023 / Barenco et al. 1995). -/
def posMCXGates (N : ℕ) : List (Fin N) → Fin N → List (Fin N) → List (ElemGate N)
  | [], tgt, _ => [.x tgt]
  | [c], tgt, _ => [.cnot c tgt]
  | [c₀, c₁], tgt, _ => toffoliCNOTGates N c₀ c₁ tgt
  | c₀ :: c₁ :: c₂ :: cs, tgt, s₀ :: ss =>
      toffoliCNOTGates N c₀ c₁ s₀ ++
        posMCXGates N (s₀ :: c₂ :: cs) tgt ss ++
        toffoliCNOTGates N c₀ c₁ s₀
  | _ :: _ :: _ :: _, _, [] => []
termination_by cs _ _ => cs.length

lemma posMCXGates_nil_counts (N : ℕ) (tgt : Fin N) (scratch : List (Fin N)) :
    twoQubitCount (posMCXGates N [] tgt scratch) = 0 ∧
      cnotCount (posMCXGates N [] tgt scratch) = 0 ∧
      tGateCount (posMCXGates N [] tgt scratch) = 0 := by
  simp [posMCXGates, twoQubitCount, cnotCount, tGateCount]

lemma posMCXGates_one_counts (N : ℕ) (c tgt : Fin N) (scratch : List (Fin N)) :
    twoQubitCount (posMCXGates N [c] tgt scratch) = 1 ∧
      cnotCount (posMCXGates N [c] tgt scratch) = 1 ∧
      tGateCount (posMCXGates N [c] tgt scratch) = 0 := by
  simp [posMCXGates, twoQubitCount, cnotCount, tGateCount]

lemma posMCXGates_counts (N : ℕ) :
    ∀ (cs : List (Fin N)) (tgt : Fin N) (scratch : List (Fin N)),
      2 ≤ cs.length → cs.length - 2 ≤ scratch.length →
      twoQubitCount (posMCXGates N cs tgt scratch) = 6 * (2 * cs.length - 3) ∧
        cnotCount (posMCXGates N cs tgt scratch) = 6 * (2 * cs.length - 3) ∧
        tGateCount (posMCXGates N cs tgt scratch) = 7 * (2 * cs.length - 3) := by
  intro cs tgt scratch h2 hsc
  induction cs, tgt, scratch using posMCXGates.induct with
  | case1 tgt scratch => simp at h2
  | case2 c tgt scratch => simp at h2
  | case3 c₀ c₁ tgt scratch =>
    simpa [posMCXGates] using toffoliCNOTGates_counts N c₀ c₁ tgt
  | case4 c₀ c₁ c₂ cs tgt s₀ ss ih =>
    have h2' : 2 ≤ (s₀ :: c₂ :: cs).length := by simp
    have hsc' : (s₀ :: c₂ :: cs).length - 2 ≤ ss.length := by simp at hsc ⊢; omega
    obtain ⟨ih1, ih2, ih3⟩ := ih h2' hsc'
    obtain ⟨ht1, ht2, ht3⟩ := toffoliCNOTGates_counts N c₀ c₁ s₀
    simp only [posMCXGates, twoQubitCount_append, cnotCount_append, tGateCount_append,
      ht1, ht2, ht3, ih1, ih2, ih3]
    simp only [List.length_cons] at h2 hsc ⊢
    refine ⟨by omega, by omega, by omega⟩
  | case5 c₀ c₁ c₂ cs tgt =>
    simp at hsc

private lemma posMCXGates_mulVec_single {N : ℕ} :
    ∀ (cs : List (Fin N)) (tgt : Fin N) (scratch : List (Fin N)),
      cs.Nodup → scratch.Nodup → tgt ∉ cs → tgt ∉ scratch →
      List.Disjoint cs scratch → cs.length - 2 ≤ scratch.length →
      ∀ y : Fin N → Bool, (∀ s ∈ scratch, y s = false) →
      gateListMatrix (posMCXGates N cs tgt scratch) *ᵥ Pi.single y 1 =
        Pi.single (if ∀ c ∈ cs, y c = true then Function.update y tgt (!y tgt) else y) 1 := by
  intro cs tgt scratch hcs hsc htcs htsc hdisj hlen y hysc
  induction cs, tgt, scratch using posMCXGates.induct generalizing y with
  | case1 tgt scratch =>
    simp only [posMCXGates, gateListMatrix_singleton]
    rw [xGate_mulVec_single]; simp
  | case2 c tgt scratch =>
    have hct : c ≠ tgt := fun h ↦ htcs (by simp [h])
    simp only [posMCXGates, gateListMatrix_singleton]
    change cnotMatrix N c tgt *ᵥ Pi.single y 1 = _
    rw [cnotMatrix_mulVec_single hct]
    simp only [List.mem_singleton, forall_eq]
    cases hyc : y c <;> cases hyt : y tgt <;>
      simp [update_eq_self_of_eq y tgt hyt]
  | case3 c₀ c₁ tgt scratch =>
    have hc₀₁ : c₀ ≠ c₁ := fun h ↦ (List.nodup_cons.mp hcs).1 (by simp [h])
    have hc₀t : c₀ ≠ tgt := fun h ↦ htcs (by simp [h])
    have hc₁t : c₁ ≠ tgt := fun h ↦ htcs (by simp [h])
    simp only [posMCXGates, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq]
    exact toffoliCNOTGates_mulVec_single hc₀₁ hc₀t hc₁t y
  | case5 c₀ c₁ c₂ cs tgt =>
    simp at hlen
  | case4 c₀ c₁ c₂ cs tgt s₀ ss ih =>
    have hc₀₁ : c₀ ≠ c₁ := fun h ↦ (List.nodup_cons.mp hcs).1 (by simp [h])
    have hc₀s : c₀ ≠ s₀ := fun h ↦ hdisj List.mem_cons_self (h ▸ List.mem_cons_self)
    have hc₁s : c₁ ≠ s₀ := fun h ↦
      hdisj (List.mem_cons_of_mem _ List.mem_cons_self) (h ▸ List.mem_cons_self)
    have hts : tgt ≠ s₀ := fun h ↦ htsc (h ▸ List.mem_cons_self)
    have hs₀_rest : s₀ ∉ c₂ :: cs := fun h ↦
      hdisj (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)) List.mem_cons_self
    have hs₀_ss : s₀ ∉ ss := (List.nodup_cons.mp hsc).1
    have hcs_nodup' : (s₀ :: c₂ :: cs).Nodup :=
      List.nodup_cons.mpr ⟨hs₀_rest, (List.nodup_cons.mp (List.nodup_cons.mp hcs).2).2⟩
    have hsc_nodup' : ss.Nodup := (List.nodup_cons.mp hsc).2
    have htcs' : tgt ∉ s₀ :: c₂ :: cs := fun h ↦ by
      simp only [List.mem_cons] at h
      rcases h with rfl | rfl | hmem
      · exact hts rfl
      · exact htcs (by simp)
      · exact htcs (by simp [hmem])
    have htsc' : tgt ∉ ss := fun h ↦ htsc (by simp [h])
    have hdisj' : List.Disjoint (s₀ :: c₂ :: cs) ss := by
      intro x hx hxs
      simp only [List.mem_cons] at hx
      rcases hx with rfl | rfl | hmem
      · exact hs₀_ss hxs
      · exact hdisj (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
          (List.mem_cons_of_mem _ hxs)
      · exact hdisj (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hmem)))
          (List.mem_cons_of_mem _ hxs)
    have hlen' : (s₀ :: c₂ :: cs).length - 2 ≤ ss.length := by simp at hlen ⊢; omega
    have hys₀ : y s₀ = false := hysc s₀ (by simp)
    let y₁ : Fin N → Bool :=
      if y c₀ = true ∧ y c₁ = true then Function.update y s₀ (!y s₀) else y
    have hy₁_ss : ∀ s ∈ ss, y₁ s = false := fun s hs ↦ by
      have hne : s ≠ s₀ := fun h ↦ hs₀_ss (h ▸ hs)
      have hy1s : y₁ s = y s := by
        dsimp [y₁]; split_ifs
        · exact Function.update_of_ne hne (!y s₀) y
        · rfl
      rw [hy1s]; exact hysc s (by simp [hs])
    rw [posMCXGates, gateListMatrix_append, gateListMatrix_append, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, toffoliCNOTGates_mulVec_single hc₀₁ hc₀s hc₁s y]
    change gateListMatrix (toffoliCNOTGates N c₀ c₁ s₀) *ᵥ
        (gateListMatrix (posMCXGates N (s₀ :: c₂ :: cs) tgt ss) *ᵥ Pi.single y₁ 1) = _
    rw [ih hcs_nodup' hsc_nodup' htcs' htsc' hdisj' hlen' y₁ hy₁_ss,
      toffoliCNOTGates_mulVec_single hc₀₁ hc₀s hc₁s]
    congr 1
    have hy₁c₀ : y₁ c₀ = y c₀ := by
      dsimp [y₁]; split_ifs <;> simp [Function.update_of_ne hc₀s]
    have hy₁c₁ : y₁ c₁ = y c₁ := by
      dsimp [y₁]; split_ifs <;> simp [Function.update_of_ne hc₁s]
    have hy₁t : y₁ tgt = y tgt := by
      dsimp [y₁]; split_ifs <;> simp [Function.update_of_ne hts]
    have hy₁_rest : ∀ q ∈ c₂ :: cs, y₁ q = y q := fun q hq ↦ by
      have hqs₀ : q ≠ s₀ := fun h ↦ hs₀_rest (h ▸ hq)
      dsimp [y₁]; split_ifs <;> simp [Function.update_of_ne hqs₀]
    have hy₁s₀ : y₁ s₀ = true ↔ (y c₀ = true ∧ y c₁ = true) := by
      dsimp [y₁]; split_ifs with h12
      · simp [hys₀, h12]
      · simp [hys₀, h12]
    have hcond : (∀ q ∈ s₀ :: c₂ :: cs, y₁ q = true) ↔
        (∀ q ∈ c₀ :: c₁ :: c₂ :: cs, y q = true) := by
      constructor
      · intro h q hq
        simp only [List.mem_cons] at hq
        rcases hq with rfl | rfl | rfl | hmem
        · exact (hy₁s₀.mp (h s₀ (by simp))).1
        · exact (hy₁s₀.mp (h s₀ (by simp))).2
        · rw [← hy₁_rest q (by simp)]; exact h q (by simp)
        · rw [← hy₁_rest q (by simp [hmem])]; exact h q (by simp [hmem])
      · intro h q hq
        simp only [List.mem_cons] at hq
        rcases hq with rfl | rfl | hmem
        · exact hy₁s₀.mpr ⟨h c₀ (by simp), h c₁ (by simp)⟩
        · rw [hy₁_rest q (by simp)]; exact h q (by simp)
        · rw [hy₁_rest q (by simp [hmem])]; exact h q (by simp [hmem])
    simp only [hcond]
    by_cases h12 : y c₀ = true ∧ y c₁ = true
    · by_cases hall : ∀ q ∈ c₀ :: c₁ :: c₂ :: cs, y q = true
      · simp only [eq_true hall, ite_true]
        have hc₀t : c₀ ≠ tgt := fun h ↦ htcs (by simp [h])
        have hc₁t : c₁ ≠ tgt := fun h ↦ htcs (by simp [h])
        have hupd₀ : Function.update y₁ tgt (!y₁ tgt) c₀ = true := by
          rw [Function.update_of_ne hc₀t, hy₁c₀]; exact h12.1
        have hupd₁ : Function.update y₁ tgt (!y₁ tgt) c₁ = true := by
          rw [Function.update_of_ne hc₁t, hy₁c₁]; exact h12.2
        simp only [hupd₀, hupd₁, and_self, ↓reduceIte]
        ext i
        by_cases hit : i = tgt
        · rw [hit, Function.update_of_ne hts, Function.update_self, Function.update_self, hy₁t]
        · by_cases his : i = s₀
          · rw [his, Function.update_self, Function.update_of_ne hts.symm,
              Function.update_of_ne hts.symm]
            have hy₁s_true : y₁ s₀ = true := hy₁s₀.mpr h12
            rw [hy₁s_true, Bool.not_true, hys₀]
          · rw [Function.update_of_ne his, Function.update_of_ne hit, Function.update_of_ne hit]
            dsimp [y₁]; simp [h12, Function.update_of_ne his]
      · simp only [eq_false hall, ite_false, hy₁c₀, hy₁c₁, h12, and_self, ite_true]
        ext i
        by_cases his : i = s₀
        · rw [his, Function.update_self, hy₁s₀.mpr h12, Bool.not_true, hys₀]
        · rw [Function.update_of_ne his]
          dsimp [y₁]; simp [h12, Function.update_of_ne his]
    · have hnotall : ¬ ∀ q ∈ c₀ :: c₁ :: c₂ :: cs, y q = true := fun h ↦
        h12 ⟨h c₀ (by simp), h c₁ (by simp)⟩
      simp only [eq_false hnotall, ite_false, hy₁c₀, hy₁c₁, h12]
      dsimp [y₁]; simp [h12]

/-- Single-qubit `X` conjugation layer flipping every open-control (`Bool.false`) qubit. -/
def openCtrlGates (N : ℕ) : List (Fin N × Bool) → List (ElemGate N)
  | [] => []
  | (q, false) :: tl => .x q :: openCtrlGates N tl
  | (_, true) :: tl => openCtrlGates N tl

lemma openCtrlGates_counts (N : ℕ) (ctrls : List (Fin N × Bool)) :
    twoQubitCount (openCtrlGates N ctrls) = 0 ∧
      cnotCount (openCtrlGates N ctrls) = 0 ∧
      mcryCount (openCtrlGates N ctrls) = 0 ∧
      tGateCount (openCtrlGates N ctrls) = 0 := by
  induction ctrls with
  | nil => simp [openCtrlGates, twoQubitCount, cnotCount, mcryCount, tGateCount]
  | cons p tl ih =>
    rcases p with ⟨q, b⟩
    cases b <;> simp [openCtrlGates, twoQubitCount, cnotCount, mcryCount, tGateCount, ih]

private lemma openCtrlGates_mulVec_single {N : ℕ} :
    ∀ (ctrls : List (Fin N × Bool)), (ctrls.map Prod.fst).Nodup →
      ∀ y : Fin N → Bool,
      gateListMatrix (openCtrlGates N ctrls) *ᵥ Pi.single y 1 =
        Pi.single (fun i ↦ if (i, false) ∈ ctrls then !y i else y i) 1 := by
  intro ctrls hnd y
  induction ctrls generalizing y with
  | nil =>
    rw [openCtrlGates, gateListMatrix_nil, Matrix.one_mulVec]
    simp
  | cons p tl ih =>
    rcases p with ⟨q, b⟩
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hq_not_mem : q ∉ tl.map Prod.fst := hnd.1
    have htl_nd : (tl.map Prod.fst).Nodup := hnd.2
    cases b
    · rw [openCtrlGates, show (.x q :: openCtrlGates N tl) = [.x q] ++ openCtrlGates N tl by rfl,
        gateListMatrix_append, gateListMatrix_singleton, ← Matrix.mulVec_mulVec,
        xGate_mulVec_single, ih htl_nd]
      congr 1; ext i
      by_cases hi : i = q
      · subst hi
        have hnot : (i, false) ∉ tl := fun h ↦ hq_not_mem (List.mem_map.mpr ⟨_, h, rfl⟩)
        simp [hnot]
      · simp [Prod.ext_iff, hi]
    · rw [openCtrlGates, ih htl_nd]
      congr 1; ext i
      by_cases hi : i = q
      · subst hi
        have hnot : (i, false) ∉ tl := fun h ↦ hq_not_mem (List.mem_map.mpr ⟨_, h, rfl⟩)
        simp [hnot]
      · simp [Prod.ext_iff, hi]

/-- Syntactic Clifford+$T$ multi-controlled NOT gate list supporting both open (`false`) and
closed (`true`) controls using clean scratch ancillas. -/
def mcxGates (N : ℕ) (ctrls : List (Fin N × Bool)) (tgt : Fin N) (scratch : List (Fin N)) :
    List (ElemGate N) :=
  openCtrlGates N ctrls ++ posMCXGates N (ctrls.map Prod.fst) tgt scratch ++ openCtrlGates N ctrls

lemma mcryCount_append {N : ℕ} (a b : List (ElemGate N)) :
    mcryCount (a ++ b) = mcryCount a + mcryCount b := by
  induction a with
  | nil => simp [mcryCount]
  | cons g gs ih => cases g <;> simp [mcryCount, ih, Nat.add_assoc]

lemma twoQubitCount_flatten {N : ℕ} (xs : List (List (ElemGate N))) :
    twoQubitCount xs.flatten = (xs.map twoQubitCount).sum := by
  induction xs with
  | nil => simp [twoQubitCount]
  | cons a tl ih => simp [twoQubitCount_append, ih]

lemma cnotCount_flatten {N : ℕ} (xs : List (List (ElemGate N))) :
    cnotCount xs.flatten = (xs.map cnotCount).sum := by
  induction xs with
  | nil => simp [cnotCount]
  | cons a tl ih => simp [cnotCount_append, ih]

lemma mcryCount_flatten {N : ℕ} (xs : List (List (ElemGate N))) :
    mcryCount xs.flatten = (xs.map mcryCount).sum := by
  induction xs with
  | nil => simp [mcryCount]
  | cons a tl ih => simp [mcryCount_append, ih]

lemma tGateCount_flatten {N : ℕ} (xs : List (List (ElemGate N))) :
    tGateCount xs.flatten = (xs.map tGateCount).sum := by
  induction xs with
  | nil => simp [tGateCount]
  | cons a tl ih => simp [tGateCount_append, ih]

lemma mcxGates_one_counts (N : ℕ) (p : Fin N × Bool) (tgt : Fin N) (scratch : List (Fin N)) :
    twoQubitCount (mcxGates N [p] tgt scratch) = 1 ∧
      cnotCount (mcxGates N [p] tgt scratch) = 1 ∧
      mcryCount (mcxGates N [p] tgt scratch) = 0 ∧
      tGateCount (mcxGates N [p] tgt scratch) = 0 := by
  have ho := openCtrlGates_counts N [p]
  have hp := posMCXGates_one_counts N p.1 tgt scratch
  have hmc : mcryCount (posMCXGates N [p.1] tgt scratch) = 0 := by
    simp [posMCXGates, mcryCount]
  simp only [mcxGates, twoQubitCount_append, cnotCount_append, mcryCount_append,
    tGateCount_append, List.map_cons, List.map_nil]
  rw [ho.1, ho.2.1, ho.2.2.1, ho.2.2.2, hp.1, hp.2.1, hp.2.2, hmc]
  exact ⟨rfl, rfl, rfl, rfl⟩

lemma mcxGates_counts (N : ℕ) (ctrls : List (Fin N × Bool)) (tgt : Fin N) (scratch : List (Fin N))
    (h2 : 2 ≤ ctrls.length) (hsc : ctrls.length - 2 ≤ scratch.length) :
    twoQubitCount (mcxGates N ctrls tgt scratch) = 6 * (2 * ctrls.length - 3) ∧
      cnotCount (mcxGates N ctrls tgt scratch) = 6 * (2 * ctrls.length - 3) ∧
      mcryCount (mcxGates N ctrls tgt scratch) = 0 ∧
      tGateCount (mcxGates N ctrls tgt scratch) = 7 * (2 * ctrls.length - 3) := by
  have ho := openCtrlGates_counts N ctrls
  have hlen : (ctrls.map Prod.fst).length = ctrls.length := List.length_map _
  obtain ⟨hp1, hp2, hp3⟩ := posMCXGates_counts N (ctrls.map Prod.fst) tgt scratch
    (hlen ▸ h2) (hlen ▸ hsc)
  rw [hlen] at hp1 hp2 hp3
  have hmc : ∀ (cs : List (Fin N)) (t : Fin N) (sc : List (Fin N)),
      mcryCount (posMCXGates N cs t sc) = 0 := by
    intro cs t sc
    induction cs, t, sc using posMCXGates.induct with
    | case1 _ _ => simp [posMCXGates, mcryCount]
    | case2 _ _ _ => simp [posMCXGates, mcryCount]
    | case3 c₀ c₁ t sc => simp [posMCXGates, toffoliCNOTGates, cczCoreGates, mcryCount]
    | case4 c₀ c₁ c₂ cs t s₀ ss ih =>
      simp [posMCXGates, mcryCount_append, toffoliCNOTGates, cczCoreGates, mcryCount, ih]
    | case5 _ _ _ _ _ => simp [posMCXGates, mcryCount]
  simp only [mcxGates, twoQubitCount_append, cnotCount_append, mcryCount_append,
    tGateCount_append]
  rw [ho.1, ho.2.1, ho.2.2.1, ho.2.2.2, hp1, hp2, hp3, hmc]
  exact ⟨by simp, by simp, rfl, by simp⟩

/-- **Verified V-Chain MCX Decomposition**: for any duplicate-free control list `ctrls` disjoint
from `tgt` and duplicate-free clean `scratch` of length `≥ ctrls.length - 2`, `mcxGates` realizes
the exact multi-controlled NOT while restoring all `scratch` qubits to `false`. -/
theorem mcxGates_mulVec_single {N : ℕ} (ctrls : List (Fin N × Bool)) (tgt : Fin N)
    (scratch : List (Fin N)) (hnd : (ctrls.map Prod.fst).Nodup) (hsc : scratch.Nodup)
    (ht_cs : tgt ∉ ctrls.map Prod.fst) (ht_sc : tgt ∉ scratch)
    (hdisj : List.Disjoint (ctrls.map Prod.fst) scratch)
    (hlen : ctrls.length - 2 ≤ scratch.length)
    (y : Fin N → Bool) (hy_sc : ∀ s ∈ scratch, y s = false) :
    gateListMatrix (mcxGates N ctrls tgt scratch) *ᵥ Pi.single y 1 =
      Pi.single (if ∀ p ∈ ctrls, y p.1 = p.2 then Function.update y tgt (!y tgt) else y) 1 := by
  rw [mcxGates, gateListMatrix_append, gateListMatrix_append, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, openCtrlGates_mulVec_single ctrls hnd y]
  let y₁ : Fin N → Bool := fun i ↦ if (i, false) ∈ ctrls then !y i else y i
  have hy₁_sc : ∀ s ∈ scratch, y₁ s = false := fun s hs ↦ by
    have hnot : (s, false) ∉ ctrls := fun h ↦
      hdisj (List.mem_map.mpr ⟨_, h, rfl⟩) hs
    dsimp [y₁]; simp only [eq_false hnot, ite_false]; exact hy_sc s hs
  rw [posMCXGates_mulVec_single (ctrls.map Prod.fst) tgt scratch hnd hsc ht_cs ht_sc hdisj
    (by simpa using hlen) y₁ hy₁_sc, openCtrlGates_mulVec_single ctrls hnd]
  have hnot_false : ∀ (cs : List (Fin N × Bool)), (cs.map Prod.fst).Nodup →
      ∀ q : Fin N, (q, true) ∈ cs → (q, false) ∉ cs := by
    intro cs hcs_nd q hmem hf
    induction cs with
    | nil => simp at hmem
    | cons a tl ih =>
      simp only [List.map_cons, List.nodup_cons] at hcs_nd
      simp only [List.mem_cons] at hmem hf
      rcases hmem with rfl | hmem' <;> rcases hf with heq | hf'
      · cases heq
      · exact hcs_nd.1 (List.mem_map.mpr ⟨_, hf', rfl⟩)
      · subst heq; exact hcs_nd.1 (List.mem_map.mpr ⟨_, hmem', rfl⟩)
      · exact ih hcs_nd.2 hmem' hf'
  have hcond : (∀ c ∈ ctrls.map Prod.fst, y₁ c = true) ↔ (∀ p ∈ ctrls, y p.1 = p.2) := by
    constructor
    · intro h ⟨q, b⟩ hmem
      have hq := h q (List.mem_map.mpr ⟨(q, b), hmem, rfl⟩)
      cases b
      · dsimp [y₁] at hq; simp only [eq_true hmem, ite_true] at hq; simpa using hq
      · dsimp [y₁] at hq
        simp only [eq_false (hnot_false ctrls hnd q hmem), ite_false] at hq; exact hq
    · intro h c hc
      obtain ⟨⟨q, b⟩, hmem, rfl⟩ := List.mem_map.mp hc
      have hqb := h (q, b) hmem
      cases b
      · dsimp [y₁]; simp [hmem, hqb]
      · dsimp [y₁]; simp [hnot_false ctrls hnd q hmem, hqb]
  simp only [hcond]
  congr 1; ext i
  have ht_not : (tgt, false) ∉ ctrls := fun h ↦ ht_cs (List.mem_map.mpr ⟨_, h, rfl⟩)
  by_cases hc : ∀ p ∈ ctrls, y p.1 = p.2
  · simp only [eq_true hc, ite_true]
    by_cases hit : i = tgt
    · subst hit
      simp only [eq_false ht_not, ite_false, Function.update_self, y₁]
    · rw [Function.update_of_ne hit, Function.update_of_ne hit]
      by_cases hi : (i, false) ∈ ctrls <;> simp [y₁, hi]
  · simp only [eq_false hc, ite_false]
    by_cases hi : (i, false) ∈ ctrls <;> simp [y₁, hi]

end Papers.arxiv_2402_11205
