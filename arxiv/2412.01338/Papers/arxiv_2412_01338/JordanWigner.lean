module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konrad Deka, Emil Zak, "Simultaneously
   optimizing symmetry shifts and tensor factorizations for cost-efficient Fault-Tolerant
   Quantum Simulations of electronic Hamiltonians", arXiv:2412.01338,
   https://arxiv.org/abs/2412.01338. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2412_01338.BlockEncoding
public import Papers.arxiv_2412_01338.NuclearNormOpt

import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import CslibFrontier.Foundations.Quantum.Pauli
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Jordan–Wigner Transformation, Fermionic Operators, and Rotated Unitary Generators

This module formalizes Section 2.1 (`main.tex` lines 335–354) and
the rotated fermionic and Majorana operator identities of Section 2.2 (lines 425–448) of
`arXiv:2412.01338`, reusing `Cslib.Quantum.pauliX` and `Cslib.Quantum.pauliZ` from
`CslibFrontier.Foundations.Quantum.Pauli`.

## Main definitions

* `Papers.arxiv_2412_01338.pauliY`: the single-qubit Pauli-`Y` matrix on `Bool`.
* `Papers.arxiv_2412_01338.singleQubitOp` and `Papers.arxiv_2412_01338.jwZString`:
  single-qubit Pauli embeddings and the Jordan–Wigner string `Z_0 Z_1 ⋯ Z_{p-1}`.
* `Papers.arxiv_2412_01338.annihilationOp` and `Papers.arxiv_2412_01338.creationOp`:
  spin-orbital fermionic ladder operators `a_{jσ}`, `a_{jσ}†` (`eq:annihilation-creation`).
* `Papers.arxiv_2412_01338.orbitalExcitation` and `Papers.arxiv_2412_01338.numberOp`:
  orbital excitation operators `E_{ij} = ∑_σ a_{iσ}† a_{jσ}` (`eq:orbital-excitation`) and
  total electron number operator `N_e = ∑_i E_{ii}`.
* `Papers.arxiv_2412_01338.rotatedAnnihilation`, `Papers.arxiv_2412_01338.rotatedCreation`,
  `Papers.arxiv_2412_01338.rotatedUnitary`: rotated fermionic operators `B_{uσ}`, `B_{uσ}†`
  (`eq:B-op`) and reflections `V_{uσ} = 2 B_{uσ}† B_{uσ} - I`.
* `Papers.arxiv_2412_01338.majoranaZero`, `Papers.arxiv_2412_01338.majoranaOne`,
  `Papers.arxiv_2412_01338.rotatedMajoranaZero`, `Papers.arxiv_2412_01338.rotatedMajoranaOne`:
  Majorana operators `γ_{jσ0}`, `γ_{jσ1}`, `γ_{uσ0}`, `γ_{uσ1}` (line 448).

## Main results

* `Papers.arxiv_2412_01338.annihilationOp_sq`, `creationOp_sq`,
  `anticomm_annihilation_creation_self`, `anticomm_annihilation_of_ne`,
  `anticomm_creation_of_ne`, `anticomm_annihilation_creation_of_ne`: full canonical
  anticommutation relations (`eq:commutation-relations-a`, lines 339–342).
* `Papers.arxiv_2412_01338.numberOp_eq_diagonal` and
  `Papers.arxiv_2412_01338.orbitalExcitation_comm_numberOp`: `N_e` counts occupied spin-orbitals
  and commutes with every `E_{ij}`.
* `Papers.arxiv_2412_01338.anticomm_rotated_self`, `rotatedAnnihilation_sq`,
  `rotatedNumber_idempotent`, `rotatedUnitary_mem_unitaryGroup`, and
  `rotatedUnitary_eq_I_mul_majorana`: CARs, projection/unitarity of `V_{uσ}`, and Majorana
  representation `V_{uσ} = i γ_{uσ0} γ_{uσ1}` (lines 432–448).
-/

public section

namespace Papers.arxiv_2412_01338

open scoped Matrix

/-- The single-qubit Pauli-`Y` matrix `[[0, -i], [i, 0]]` on `Bool`
(`false = |0⟩`, `true = |1⟩`). -/
def pauliY : Matrix Bool Bool ℂ :=
  Matrix.of fun b c ↦
    match b, c with
    | false, true => -Complex.I
    | true, false => Complex.I
    | _, _ => 0

/-- Entry evaluation of `pauliY`. -/
@[simp]
theorem pauliY_apply (b c : Bool) :
    pauliY b c = match b, c with
      | false, true => -Complex.I
      | true, false => Complex.I
      | _, _ => 0 := by
  cases b <;> cases c <;> simp [pauliY]

/-- `pauliY` is Hermitian. -/
theorem pauliY_isHermitian : pauliY.IsHermitian := by
  ext b c
  cases b <;> cases c <;> simp [Matrix.conjTranspose_apply]

/-- `pauliY` squares to the identity. -/
theorem pauliY_mul_self : pauliY * pauliY = 1 := by
  ext b c
  cases b <;> cases c <;> simp [Matrix.mul_apply]

/-- `pauliY` is unitary. -/
theorem pauliY_mem_unitaryGroup : pauliY ∈ Matrix.unitaryGroup Bool ℂ :=
  pauliY_isHermitian.mem_unitaryGroup_of_mul_self pauliY_mul_self

/-- Embeds a single-qubit matrix `M : Matrix Bool Bool ℂ` on qubit `p` of an `n`-qubit system,
acting as the identity on all other qubits `q ≠ p`. -/
def singleQubitOp {n : ℕ} (p : Fin n) (M : Matrix Bool Bool ℂ) : QubitOp n :=
  Matrix.of fun x y ↦ if ∀ q : Fin n, q ≠ p → x q = y q then M (x p) (y p) else 0

/-- Entry evaluation of `singleQubitOp`. -/
@[simp]
theorem singleQubitOp_apply {n : ℕ} (p : Fin n) (M : Matrix Bool Bool ℂ)
    (x y : QubitState n) :
    singleQubitOp p M x y = if ∀ q : Fin n, q ≠ p → x q = y q then M (x p) (y p) else 0 := by
  simp [singleQubitOp]

/-- The Jordan–Wigner parity sign `∏_{q < p} (-1)^{x_q}` of basis state `x` at site `p`. -/
def jwSign {n : ℕ} (p : Fin n) (x : QubitState n) : ℂ :=
  ∏ q ∈ Finset.univ.filter (fun q : Fin n ↦ q.val < p.val), (if x q then (-1 : ℂ) else 1)

/-- The Jordan–Wigner Pauli-`Z` string `Z_0 Z_1 ⋯ Z_{p-1}` on `n` qubits. -/
noncomputable def jwZString {n : ℕ} (p : Fin n) : QubitOp n :=
  (((List.finRange n).filter (fun q : Fin n ↦ q.val < p.val)).map
    (fun q ↦ singleQubitOp q Cslib.Quantum.pauliZ)).prod

private theorem singleQubitOp_pauliZ_eq_diagonal {n : ℕ} (q : Fin n) :
    singleQubitOp q Cslib.Quantum.pauliZ =
      Matrix.diagonal (fun x : QubitState n ↦ if x q then (-1 : ℂ) else 1) := by
  ext x y
  simp only [singleQubitOp_apply, Cslib.Quantum.pauliZ_apply, Matrix.diagonal_apply]
  by_cases hxy : x = y
  · subst hxy; simp
  · have hne : ¬ (∀ r : Fin n, r ≠ q → x r = y r) ∨ x q ≠ y q := by
      by_contra h
      push Not at h
      apply hxy
      funext r
      by_cases hr : r = q
      · subst hr; exact h.2
      · exact h.1 r hr
    rcases hne with h1 | h2
    · simp [hxy, h1]
    · simp [hxy, h2]

private theorem list_prod_singleQubitOp_pauliZ {n : ℕ} (l : List (Fin n)) :
    (l.map (fun q ↦ singleQubitOp q Cslib.Quantum.pauliZ)).prod =
      Matrix.diagonal (fun x : QubitState n ↦
        (l.map (fun q ↦ if x q then (-1 : ℂ) else 1)).prod) := by
  induction l with
  | nil =>
    ext x y
    simp [Matrix.diagonal_apply, Matrix.one_apply]
  | cons q qs ih =>
    rw [List.map_cons, List.prod_cons, ih, singleQubitOp_pauliZ_eq_diagonal,
      Matrix.diagonal_mul_diagonal]
    ext x y
    simp [Matrix.diagonal_apply]

/-- The Jordan–Wigner string `Z_0 ⋯ Z_{p-1}` equals the diagonal matrix of parity signs
`jwSign p`. -/
theorem jwZString_eq_diagonal {n : ℕ} (p : Fin n) :
    jwZString p = Matrix.diagonal (jwSign p) := by
  rw [jwZString, list_prod_singleQubitOp_pauliZ]
  refine congrArg Matrix.diagonal (funext fun x ↦ ?_)
  let l : List (Fin n) := (List.finRange n).filter (fun q : Fin n ↦ q.val < p.val)
  have hnodup : l.Nodup := (List.nodup_finRange n).filter _
  have hset : l.toFinset = Finset.univ.filter (fun q : Fin n ↦ q.val < p.val) := by
    ext q
    simp [l]
  rw [jwSign, ← hset, ← List.prod_toFinset _ hnodup]

private theorem jwSign_sq {n : ℕ} (p : Fin n) (x : QubitState n) :
    jwSign p x * jwSign p x = 1 := by
  rw [jwSign, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun q _ ↦ ?_
  cases x q <;> simp

private theorem star_jwSign {n : ℕ} (p : Fin n) (x : QubitState n) :
    star (jwSign p x) = jwSign p x := by
  rw [jwSign, star_prod]
  refine Finset.prod_congr rfl fun q _ ↦ ?_
  cases x q <;> simp

private theorem jwSign_congr_lt {n : ℕ} (p : Fin n) {x y : QubitState n}
    (h : ∀ q : Fin n, q.val < p.val → x q = y q) :
    jwSign p x = jwSign p y := by
  rw [jwSign, jwSign]
  refine Finset.prod_congr rfl fun q hq ↦ ?_
  rw [h q (Finset.mem_filter.mp hq).2]

private theorem jwSign_update_of_lt {n : ℕ} {p r : Fin n} (hpr : r.val < p.val)
    (x : QubitState n) :
    jwSign p (Function.update x r (!x r)) = -jwSign p x := by
  let S := Finset.univ.filter (fun q : Fin n ↦ q.val < p.val)
  have hr : r ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hpr⟩
  rw [jwSign, jwSign, ← Finset.mul_prod_erase S _ hr, ← Finset.mul_prod_erase S _ hr]
  have hrest : ∏ q ∈ S.erase r, (if Function.update x r (!x r) q then (-1 : ℂ) else 1) =
      ∏ q ∈ S.erase r, (if x q then (-1 : ℂ) else 1) := by
    refine Finset.prod_congr rfl fun q hq ↦ ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hq)]
  rw [hrest, Function.update_self]
  cases x r <;> simp

/-- Jordan–Wigner annihilation operator `a_p = ½ Z_0 ⋯ Z_{p-1} (X_p + i Y_p)` at qubit site `p`
(`eq:annihilation-creation`, line 346). -/
noncomputable def siteAnnihilation {n : ℕ} (p : Fin n) : QubitOp n :=
  (1 / 2 : ℂ) • (jwZString p *
    (singleQubitOp p Cslib.Quantum.pauliX + Complex.I • singleQubitOp p pauliY))

/-- Jordan–Wigner creation operator `a_p† = ½ Z_0 ⋯ Z_{p-1} (X_p - i Y_p)` at qubit site `p`
(`eq:annihilation-creation`, line 347). -/
noncomputable def siteCreation {n : ℕ} (p : Fin n) : QubitOp n :=
  (1 / 2 : ℂ) • (jwZString p *
    (singleQubitOp p Cslib.Quantum.pauliX - Complex.I • singleQubitOp p pauliY))

/-- Unified Jordan–Wigner ladder operator (`false ↦ a_p`, `true ↦ a_p†`). -/
private noncomputable def siteLadder {n : ℕ} (p : Fin n) (b : Bool) : QubitOp n :=
  if b then siteCreation p else siteAnnihilation p

private theorem siteLadder_apply {n : ℕ} (p : Fin n) (b : Bool) (x y : QubitState n) :
    siteLadder p b x y =
      if (∀ q : Fin n, q ≠ p → x q = y q) ∧ x p = b ∧ y p = !b then jwSign p x else 0 := by
  cases b
  · simp only [siteLadder, Bool.false_eq_true, ↓reduceIte, siteAnnihilation, jwZString_eq_diagonal,
      Matrix.smul_apply, Matrix.diagonal_mul, Matrix.add_apply, singleQubitOp_apply,
      Cslib.Quantum.pauliX_apply, pauliY_apply, smul_eq_mul]
    by_cases hall : ∀ q : Fin n, q ≠ p → x q = y q
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hall), ite_eq_left_of_eq_true _ _ (eq_true hall)]
      simp only [eq_true hall, true_and]
      cases hxp : x p <;> cases hyp : y p <;> simp [Complex.I_mul_I]
      ring
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hall),
        ite_eq_right_of_eq_false _ _ (eq_false hall)]
      simp only [eq_false hall, false_and, ↓reduceIte, mul_zero, add_zero]
  · simp only [siteLadder, ↓reduceIte, siteCreation, jwZString_eq_diagonal,
      Matrix.smul_apply, Matrix.diagonal_mul, Matrix.sub_apply, singleQubitOp_apply,
      Cslib.Quantum.pauliX_apply, pauliY_apply, smul_eq_mul]
    by_cases hall : ∀ q : Fin n, q ≠ p → x q = y q
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hall), ite_eq_left_of_eq_true _ _ (eq_true hall)]
      simp only [eq_true hall, true_and]
      cases hxp : x p <;> cases hyp : y p <;> simp [Complex.I_mul_I]
      ring
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hall),
        ite_eq_right_of_eq_false _ _ (eq_false hall)]
      simp only [eq_false hall, false_and, ↓reduceIte, mul_zero, sub_zero]

/-- Entrywise formula for `siteAnnihilation`. -/
theorem siteAnnihilation_apply {n : ℕ} (p : Fin n) (x y : QubitState n) :
    siteAnnihilation p x y =
      if (∀ q : Fin n, q ≠ p → x q = y q) ∧ x p = false ∧ y p = true then jwSign p x else 0 :=
  siteLadder_apply p false x y

/-- Entrywise formula for `siteCreation`. -/
theorem siteCreation_apply {n : ℕ} (p : Fin n) (x y : QubitState n) :
    siteCreation p x y =
      if (∀ q : Fin n, q ≠ p → x q = y q) ∧ x p = true ∧ y p = false then jwSign p x else 0 :=
  siteLadder_apply p true x y

private theorem siteCreation_eq_conjTranspose {n : ℕ} (p : Fin n) :
    (siteAnnihilation p)ᴴ = siteCreation p := by
  ext x y
  simp only [Matrix.conjTranspose_apply, siteAnnihilation_apply, siteCreation_apply]
  by_cases hall : ∀ q : Fin n, q ≠ p → x q = y q
  · have hall' : ∀ q : Fin n, q ≠ p → y q = x q := fun q hq ↦ (hall q hq).symm
    simp only [eq_true hall, eq_true hall', true_and]
    cases hxp : x p <;> cases hyp : y p <;> simp only [and_self, ↓reduceIte, Bool.true_eq_false,
      Bool.false_eq_true, and_false, false_and, star_zero]
    rw [star_jwSign]
    exact jwSign_congr_lt p fun q hq ↦ hall' q (Fin.ne_of_lt hq)
  · have hall' : ¬ ∀ q : Fin n, q ≠ p → y q = x q := fun h ↦ hall fun q hq ↦ (h q hq).symm
    simp only [eq_false hall, eq_false hall', false_and, ↓reduceIte, star_zero]

private theorem siteLadder_mul_self {n : ℕ} (p : Fin n) (b : Bool) :
    siteLadder p b * siteLadder p b = 0 := by
  ext x y
  simp only [Matrix.mul_apply, siteLadder_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun z _ ↦ ?_
  by_cases h1 : (∀ q : Fin n, q ≠ p → x q = z q) ∧ x p = b ∧ z p = !b
  · have h2 : ¬ ((∀ q : Fin n, q ≠ p → z q = y q) ∧ z p = b ∧ y p = !b) := by
      rintro ⟨_, hzp, _⟩
      rw [h1.2.2] at hzp
      cases b <;> cases hzp
    simp [h2]
  · simp [h1]

private theorem siteCreation_mul_siteAnnihilation {n : ℕ} (p : Fin n) :
    siteCreation p * siteAnnihilation p =
      Matrix.diagonal (fun x : QubitState n ↦ if x p then (1 : ℂ) else 0) := by
  ext x y
  simp only [Matrix.mul_apply, siteCreation_apply, siteAnnihilation_apply, Matrix.diagonal_apply]
  let z₀ : QubitState n := Function.update x p false
  rw [Finset.sum_eq_single z₀]
  · by_cases hxy : x = y
    · subst hxy
      cases hxp : x p
      · simp [z₀]
      · have h1 : (∀ q : Fin n, q ≠ p → x q = z₀ q) ∧ true = true ∧ z₀ p = false :=
          ⟨fun q hq ↦ (Function.update_of_ne hq ..).symm, rfl, Function.update_self p false x⟩
        have h2 : (∀ q : Fin n, q ≠ p → z₀ q = x q) ∧ z₀ p = false ∧ true = true :=
          ⟨fun q hq ↦ Function.update_of_ne hq .., Function.update_self p false x, rfl⟩
        have hsign : jwSign p z₀ = jwSign p x :=
          jwSign_congr_lt p fun q hq ↦ Function.update_of_ne (Fin.ne_of_lt hq) ..
        rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_left_of_eq_true _ _ (eq_true h2),
          hsign, jwSign_sq]
        simp
    · simp only [hxy, ↓reduceIte]
      by_cases hcond : ((∀ q : Fin n, q ≠ p → x q = z₀ q) ∧ x p = true ∧ z₀ p = false) ∧
          ((∀ q : Fin n, q ≠ p → z₀ q = y q) ∧ z₀ p = false ∧ y p = true)
      · exfalso
        apply hxy
        funext q
        by_cases hq : q = p
        · subst hq; rw [hcond.1.2.1, hcond.2.2.2]
        · exact (hcond.1.1 q hq).trans (hcond.2.1 q hq)
      · by_cases h1 : (∀ q : Fin n, q ≠ p → x q = z₀ q) ∧ x p = true ∧ z₀ p = false
        · have h2 : ¬ ((∀ q : Fin n, q ≠ p → z₀ q = y q) ∧ z₀ p = false ∧ y p = true) :=
            fun h2 ↦ hcond ⟨h1, h2⟩
          simp [h2]
        · simp [h1]
  · intro z _ hz
    by_cases h1 : (∀ q : Fin n, q ≠ p → x q = z q) ∧ x p = true ∧ z p = false
    · exfalso
      apply hz
      funext q
      by_cases hq : q = p
      · subst hq; simp [z₀, h1.2.2]
      · simp [z₀, Function.update_of_ne hq, h1.1 q hq]
    · simp [h1]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem siteAnnihilation_mul_siteCreation {n : ℕ} (p : Fin n) :
    siteAnnihilation p * siteCreation p =
      Matrix.diagonal (fun x : QubitState n ↦ if x p then (0 : ℂ) else 1) := by
  ext x y
  simp only [Matrix.mul_apply, siteAnnihilation_apply, siteCreation_apply, Matrix.diagonal_apply]
  let z₀ : QubitState n := Function.update x p true
  rw [Finset.sum_eq_single z₀]
  · by_cases hxy : x = y
    · subst hxy
      cases hxp : x p
      · have h1 : (∀ q : Fin n, q ≠ p → x q = z₀ q) ∧ false = false ∧ z₀ p = true :=
          ⟨fun q hq ↦ (Function.update_of_ne hq ..).symm, rfl, Function.update_self p true x⟩
        have h2 : (∀ q : Fin n, q ≠ p → z₀ q = x q) ∧ z₀ p = true ∧ false = false :=
          ⟨fun q hq ↦ Function.update_of_ne hq .., Function.update_self p true x, rfl⟩
        have hsign : jwSign p z₀ = jwSign p x :=
          jwSign_congr_lt p fun q hq ↦ Function.update_of_ne (Fin.ne_of_lt hq) ..
        rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_left_of_eq_true _ _ (eq_true h2),
          hsign, jwSign_sq]
        simp
      · simp [z₀]
    · simp only [hxy, ↓reduceIte]
      by_cases hcond : ((∀ q : Fin n, q ≠ p → x q = z₀ q) ∧ x p = false ∧ z₀ p = true) ∧
          ((∀ q : Fin n, q ≠ p → z₀ q = y q) ∧ z₀ p = true ∧ y p = false)
      · exfalso
        apply hxy
        funext q
        by_cases hq : q = p
        · subst hq; rw [hcond.1.2.1, hcond.2.2.2]
        · exact (hcond.1.1 q hq).trans (hcond.2.1 q hq)
      · by_cases h1 : (∀ q : Fin n, q ≠ p → x q = z₀ q) ∧ x p = false ∧ z₀ p = true
        · have h2 : ¬ ((∀ q : Fin n, q ≠ p → z₀ q = y q) ∧ z₀ p = true ∧ y p = false) :=
            fun h2 ↦ hcond ⟨h1, h2⟩
          simp [h2]
        · simp [h1]
  · intro z _ hz
    by_cases h1 : (∀ q : Fin n, q ≠ p → x q = z q) ∧ x p = false ∧ z p = true
    · exfalso
      apply hz
      funext q
      by_cases hq : q = p
      · subst hq; simp [z₀, h1.2.2]
      · simp [z₀, Function.update_of_ne hq, h1.1 q hq]
    · simp [h1]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem siteLadder_mul_apply_of_ne {n : ℕ} {p r : Fin n} (hpr : p ≠ r)
    (b₁ b₂ : Bool) (x y : QubitState n) :
    (siteLadder p b₁ * siteLadder r b₂) x y =
      if (∀ q : Fin n, q ≠ p → q ≠ r → x q = y q) ∧
          x p = b₁ ∧ y p = !b₁ ∧ x r = b₂ ∧ y r = !b₂ then
        jwSign p x * jwSign r (Function.update x p (!b₁))
      else 0 := by
  simp only [Matrix.mul_apply, siteLadder_apply]
  let z₀ : QubitState n := Function.update x p (!b₁)
  rw [Finset.sum_eq_single z₀]
  · by_cases hcond : (∀ q : Fin n, q ≠ p → q ≠ r → x q = y q) ∧
        x p = b₁ ∧ y p = !b₁ ∧ x r = b₂ ∧ y r = !b₂
    · have h1 : (∀ q : Fin n, q ≠ p → x q = z₀ q) ∧ x p = b₁ ∧ z₀ p = !b₁ :=
        ⟨fun q hq ↦ (Function.update_of_ne hq ..).symm, hcond.2.1, Function.update_self ..⟩
      have h2 : (∀ q : Fin n, q ≠ r → z₀ q = y q) ∧ z₀ r = b₂ ∧ y r = !b₂ := by
        refine ⟨fun q hqr ↦ ?_, ?_, hcond.2.2.2.2⟩
        · by_cases hqp : q = p
          · subst hqp; simp [z₀, hcond.2.2.1]
          · simp [z₀, Function.update_of_ne hqp, hcond.1 q hqp hqr]
        · simp [z₀, Function.update_of_ne hpr.symm, hcond.2.2.2.1]
      rw [ite_eq_left_of_eq_true _ _ (eq_true h1), ite_eq_left_of_eq_true _ _ (eq_true h2),
        ite_eq_left_of_eq_true _ _ (eq_true hcond)]
    · simp only [hcond, ↓reduceIte]
      by_cases h1 : (∀ q : Fin n, q ≠ p → x q = z₀ q) ∧ x p = b₁ ∧ z₀ p = !b₁
      · have h2 : ¬ ((∀ q : Fin n, q ≠ r → z₀ q = y q) ∧ z₀ r = b₂ ∧ y r = !b₂) := by
          intro h2
          apply hcond
          refine ⟨fun q hqp hqr ↦ (h1.1 q hqp).trans (h2.1 q hqr), h1.2.1, ?_, ?_, h2.2.2⟩
          · rw [← h2.1 p hpr, h1.2.2]
          · rw [h1.1 r hpr.symm, h2.2.1]
        simp [h2]
      · simp [h1]
  · intro z _ hz
    by_cases h1 : (∀ q : Fin n, q ≠ p → x q = z q) ∧ x p = b₁ ∧ z p = !b₁
    · exfalso
      apply hz
      funext q
      by_cases hq : q = p
      · subst hq; simp [z₀, h1.2.2]
      · simp [z₀, Function.update_of_ne hq, h1.1 q hq]
    · simp [h1]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem siteLadder_anticomm_of_lt {n : ℕ} {p r : Fin n} (hpr : p.val < r.val)
    (b₁ b₂ : Bool) :
    siteLadder p b₁ * siteLadder r b₂ + siteLadder r b₂ * siteLadder p b₁ = 0 := by
  have hne : p ≠ r := Fin.ne_of_lt hpr
  ext x y
  simp only [Matrix.add_apply, Matrix.zero_apply, siteLadder_mul_apply_of_ne hne,
    siteLadder_mul_apply_of_ne hne.symm]
  by_cases hcond : (∀ q : Fin n, q ≠ p → q ≠ r → x q = y q) ∧
      x p = b₁ ∧ y p = !b₁ ∧ x r = b₂ ∧ y r = !b₂
  · have hcond' : (∀ q : Fin n, q ≠ r → q ≠ p → x q = y q) ∧
        x r = b₂ ∧ y r = !b₂ ∧ x p = b₁ ∧ y p = !b₁ :=
      ⟨fun q hqr hqp ↦ hcond.1 q hqp hqr, hcond.2.2.2.1, hcond.2.2.2.2, hcond.2.1, hcond.2.2.1⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true hcond), ite_eq_left_of_eq_true _ _ (eq_true hcond')]
    have hsign1 : jwSign r (Function.update x p (!b₁)) = -jwSign r x := by
      have hupd : Function.update x p (!b₁) = Function.update x p (!x p) := by rw [hcond.2.1]
      rw [hupd]
      exact jwSign_update_of_lt hpr x
    have hsign2 : jwSign p (Function.update x r (!b₂)) = jwSign p x :=
      jwSign_congr_lt p fun q hqp ↦ Function.update_of_ne (Fin.ne_of_lt (lt_trans hqp hpr)) ..
    rw [hsign1, hsign2]; ring
  · have hcond' : ¬ ((∀ q : Fin n, q ≠ r → q ≠ p → x q = y q) ∧
        x r = b₂ ∧ y r = !b₂ ∧ x p = b₁ ∧ y p = !b₁) := by
      rintro ⟨h1, h2, h3, h4, h5⟩
      exact hcond ⟨fun q hqp hqr ↦ h1 q hqr hqp, h4, h5, h2, h3⟩
    rw [ite_eq_right_of_eq_false _ _ (eq_false hcond),
      ite_eq_right_of_eq_false _ _ (eq_false hcond'), add_zero]

private theorem siteLadder_anticomm_of_ne {n : ℕ} {p r : Fin n} (hpr : p ≠ r) (b₁ b₂ : Bool) :
    siteLadder p b₁ * siteLadder r b₂ + siteLadder r b₂ * siteLadder p b₁ = 0 := by
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hpr) with hlt | hgt
  · exact siteLadder_anticomm_of_lt hlt b₁ b₂
  · rw [add_comm]
    exact siteLadder_anticomm_of_lt hgt b₂ b₁

/-! ### Spin-orbital fermionic operators (`N` spatial orbitals, `2 N` qubits) -/

/-- Qubit index `j + N σ` of spin-orbital `(j, σ)` (`0 ≤ j < N`, `σ ∈ {false, true}`). -/
def spinOrbitalIdx (N : ℕ) (j : Fin N) (σ : Bool) : Fin (2 * N) :=
  ⟨j.val + if σ then N else 0, by cases σ <;> simp <;> omega⟩

/-- Injectivity of spin-orbital indexing `(j, σ) ↦ j + N σ`. -/
theorem spinOrbitalIdx_injective (N : ℕ) {j k : Fin N} {σ τ : Bool}
    (h : spinOrbitalIdx N j σ = spinOrbitalIdx N k τ) : j = k ∧ σ = τ := by
  have hval : j.val + (if σ then N else 0) = k.val + (if τ then N else 0) :=
    congrArg Fin.val h
  cases σ <;> cases τ <;> simp at hval
  · exact ⟨Fin.ext (by omega), rfl⟩
  · omega
  · omega
  · exact ⟨Fin.ext (by omega), rfl⟩

/-- Equivalence `Fin N × Bool ≃ Fin (2 * N)` via `spinOrbitalIdx`. -/
def spinOrbitalEquiv (N : ℕ) : Fin N × Bool ≃ Fin (2 * N) where
  toFun p := spinOrbitalIdx N p.1 p.2
  invFun q :=
    if h : q.val < N then (⟨q.val, h⟩, false)
    else (⟨q.val - N, by omega⟩, true)
  left_inv p := by
    rcases p with ⟨j, σ⟩
    cases σ
    · simp [spinOrbitalIdx, j.isLt]
    · have hnot : ¬ j.val + N < N := by omega
      simp [spinOrbitalIdx, hnot]
  right_inv q := by
    by_cases h : q.val < N
    · simp [spinOrbitalIdx, h]
    · simp only [h, ↓reduceDIte, spinOrbitalIdx, ↓reduceIte]
      ext
      dsimp
      omega

/-- Spin-orbital annihilation operator `a_{jσ}` on `2 N` qubits (`eq:annihilation-creation`). -/
noncomputable def annihilationOp (N : ℕ) (j : Fin N) (σ : Bool) : QubitOp (2 * N) :=
  siteAnnihilation (spinOrbitalIdx N j σ)

/-- Spin-orbital creation operator `a_{jσ}†` on `2 N` qubits (`eq:annihilation-creation`). -/
noncomputable def creationOp (N : ℕ) (j : Fin N) (σ : Bool) : QubitOp (2 * N) :=
  siteCreation (spinOrbitalIdx N j σ)

/-- The creation operator is the Hermitian adjoint of the annihilation operator. -/
theorem creationOp_eq_conjTranspose (N : ℕ) (j : Fin N) (σ : Bool) :
    (annihilationOp N j σ)ᴴ = creationOp N j σ :=
  siteCreation_eq_conjTranspose (spinOrbitalIdx N j σ)

/-- The annihilation operator is the Hermitian adjoint of the creation operator. -/
theorem annihilationOp_eq_conjTranspose (N : ℕ) (j : Fin N) (σ : Bool) :
    (creationOp N j σ)ᴴ = annihilationOp N j σ := by
  rw [← creationOp_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]

/-- Canonical anticommutation relation (`main.tex` line 339): `a_{jσ}² = 0`. -/
theorem annihilationOp_sq (N : ℕ) (j : Fin N) (σ : Bool) :
    annihilationOp N j σ * annihilationOp N j σ = 0 :=
  siteLadder_mul_self (spinOrbitalIdx N j σ) false

/-- Canonical anticommutation relation: `(a_{jσ}†)² = 0`. -/
theorem creationOp_sq (N : ℕ) (j : Fin N) (σ : Bool) :
    creationOp N j σ * creationOp N j σ = 0 :=
  siteLadder_mul_self (spinOrbitalIdx N j σ) true

/-- Canonical anticommutation relation (`main.tex` line 340): `{a_{jσ}, a_{jσ}†} = I`. -/
theorem anticomm_annihilation_creation_self (N : ℕ) (j : Fin N) (σ : Bool) :
    annihilationOp N j σ * creationOp N j σ + creationOp N j σ * annihilationOp N j σ = 1 := by
  rw [annihilationOp, creationOp, siteAnnihilation_mul_siteCreation,
    siteCreation_mul_siteAnnihilation]
  ext x y
  simp only [Matrix.add_apply, Matrix.diagonal_apply, Matrix.one_apply]
  by_cases h : x = y
  · subst h
    cases x (spinOrbitalIdx N j σ) <;> simp
  · simp [h]

/-- Canonical anticommutation relation (`main.tex` line 341): `{a_{jσ}, a_{kτ}} = 0` for
`(j, σ) ≠ (k, τ)`. -/
theorem anticomm_annihilation_of_ne (N : ℕ) {j k : Fin N} {σ τ : Bool}
    (hne : j ≠ k ∨ σ ≠ τ) :
    annihilationOp N j σ * annihilationOp N k τ +
      annihilationOp N k τ * annihilationOp N j σ = 0 := by
  have hidx : spinOrbitalIdx N j σ ≠ spinOrbitalIdx N k τ := by
    intro h
    have ⟨hjk, hστ⟩ := spinOrbitalIdx_injective N h
    rcases hne with h1 | h2
    · exact h1 hjk
    · exact h2 hστ
  exact siteLadder_anticomm_of_ne hidx false false

/-- Canonical anticommutation relation: `{a_{jσ}†, a_{kτ}†} = 0` for `(j, σ) ≠ (k, τ)`. -/
theorem anticomm_creation_of_ne (N : ℕ) {j k : Fin N} {σ τ : Bool}
    (hne : j ≠ k ∨ σ ≠ τ) :
    creationOp N j σ * creationOp N k τ + creationOp N k τ * creationOp N j σ = 0 := by
  have hidx : spinOrbitalIdx N j σ ≠ spinOrbitalIdx N k τ := by
    intro h
    have ⟨hjk, hστ⟩ := spinOrbitalIdx_injective N h
    rcases hne with h1 | h2
    · exact h1 hjk
    · exact h2 hστ
  exact siteLadder_anticomm_of_ne hidx true true

/-- Canonical anticommutation relation (used on `main.tex` lines 435–438):
`{a_{jσ}, a_{kτ}†} = 0` for `(j, σ) ≠ (k, τ)`. -/
theorem anticomm_annihilation_creation_of_ne (N : ℕ) {j k : Fin N} {σ τ : Bool}
    (hne : j ≠ k ∨ σ ≠ τ) :
    annihilationOp N j σ * creationOp N k τ + creationOp N k τ * annihilationOp N j σ = 0 := by
  have hidx : spinOrbitalIdx N j σ ≠ spinOrbitalIdx N k τ := by
    intro h
    have ⟨hjk, hστ⟩ := spinOrbitalIdx_injective N h
    rcases hne with h1 | h2
    · exact h1 hjk
    · exact h2 hστ
  exact siteLadder_anticomm_of_ne hidx false true

/-! ### Orbital excitation operators `E_{ij}` and electron number operator `N_e` -/

/-- Spin-independent one-electron orbital excitation operator
`E_{ij} = ∑_{σ ∈ {0, 1}} a_{iσ}† a_{jσ}` (`eq:orbital-excitation`, line 352). -/
noncomputable def orbitalExcitation (N : ℕ) (i j : Fin N) : QubitOp (2 * N) :=
  ∑ σ : Bool, creationOp N i σ * annihilationOp N j σ

/-- Expansion of `orbitalExcitation` over spin indices. -/
theorem orbitalExcitation_eq_sum (N : ℕ) (i j : Fin N) :
    orbitalExcitation N i j = ∑ σ : Bool, creationOp N i σ * annihilationOp N j σ := by
  simp [orbitalExcitation]

/-- Adjoint of an orbital excitation operator: `E_{ij}† = E_{ji}`. -/
theorem orbitalExcitation_conjTranspose (N : ℕ) (i j : Fin N) :
    (orbitalExcitation N i j)ᴴ = orbitalExcitation N j i := by
  rw [orbitalExcitation, orbitalExcitation, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Matrix.conjTranspose_mul, creationOp_eq_conjTranspose, annihilationOp_eq_conjTranspose]

/-- Number of electrons (occupied spin-orbitals / Hamming weight) in computational basis state
`x`. -/
def electronCount {n : ℕ} (x : QubitState n) : ℕ :=
  (Finset.univ.filter fun p : Fin n ↦ x p = true).card

/-- Cardinality formula for `electronCount`. -/
theorem electronCount_eq {n : ℕ} (x : QubitState n) :
    electronCount x = (Finset.univ.filter fun p : Fin n ↦ x p = true).card := by
  simp [electronCount]

/-- Total electron number operator `N_e = ∑_i E_{ii} = ∑_{i,σ} a_{iσ}† a_{iσ}`
(`main.tex` lines 323, 563). -/
noncomputable def numberOp (N : ℕ) : QubitOp (2 * N) :=
  ∑ i : Fin N, orbitalExcitation N i i

/-- Expansion of `N_e` in terms of orbital excitation operators (`main.tex` line 563). -/
theorem numberOp_eq_sum_orbital (N : ℕ) :
    numberOp N = ∑ i : Fin N, orbitalExcitation N i i := by
  simp [numberOp]

/-- Expansion of `N_e` as a double sum over orbital and spin indices (line 323). -/
theorem numberOp_eq_sum_spinOrbital (N : ℕ) :
    numberOp N = ∑ i : Fin N, ∑ σ : Bool, creationOp N i σ * annihilationOp N i σ := by
  rfl

/-- `N_e` is diagonal in the computational basis with eigenvalue `electronCount x`. -/
theorem numberOp_eq_diagonal (N : ℕ) :
    numberOp N = Matrix.diagonal (fun x : QubitState (2 * N) ↦ (electronCount x : ℂ)) := by
  rw [numberOp_eq_sum_spinOrbital]
  ext x y
  simp only [Matrix.sum_apply, creationOp, annihilationOp, siteCreation_mul_siteAnnihilation,
    Matrix.diagonal_apply]
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte]
    rw [← Fintype.sum_prod_type']
    change (∑ p : Fin N × Bool, if x (spinOrbitalEquiv N p) = true then (1 : ℂ) else 0) =
      (electronCount x : ℂ)
    rw [Fintype.sum_equiv (spinOrbitalEquiv N) _
      (fun p : Fin (2 * N) ↦ if x p then (1 : ℂ) else 0) (fun _ ↦ rfl)]
    simp [electronCount, Finset.sum_boole]
  · simp [hxy]

/-- The electron number operator `N_e` is Hermitian. -/
theorem numberOp_isHermitian (N : ℕ) : (numberOp N).IsHermitian := by
  rw [Matrix.IsHermitian, numberOp_eq_diagonal, Matrix.diagonal_conjTranspose]
  congr 1; funext x; simp

private theorem electronCount_update_false {n : ℕ} (x : QubitState n) (p : Fin n)
    (hp : x p = true) :
    electronCount (Function.update x p false) + 1 = electronCount x := by
  let S := Finset.univ.filter fun q : Fin n ↦ x q = true
  have hmem : p ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩
  have hset : (Finset.univ.filter fun q : Fin n ↦ Function.update x p false q = true) =
      S.erase p := by
    ext q
    by_cases hq : q = p
    · subst hq; simp [S]
    · simp [S, hq]
  rw [electronCount, electronCount, hset]
  exact Finset.card_erase_add_one hmem

private theorem electronCount_eq_of_siteCreation_mul_siteAnnihilation_ne_zero {n : ℕ}
    {p r : Fin n} {x y : QubitState n}
    (h : (siteCreation p * siteAnnihilation r) x y ≠ 0) :
    electronCount x = electronCount y := by
  simp only [Matrix.mul_apply, siteCreation_apply, siteAnnihilation_apply] at h
  have ⟨z, _, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have h1 : (∀ q : Fin n, q ≠ p → x q = z q) ∧ x p = true ∧ z p = false := by
    by_contra hnot; simp [hnot] at hz
  have h2 : (∀ q : Fin n, q ≠ r → z q = y q) ∧ z r = false ∧ y r = true := by
    by_contra hnot; simp [hnot] at hz
  have hzx : z = Function.update x p false := by
    funext q
    by_cases hq : q = p
    · subst hq; simp [h1.2.2]
    · simp [Function.update_of_ne hq, h1.1 q hq]
  have hzy : z = Function.update y r false := by
    funext q
    by_cases hq : q = r
    · subst hq; simp [h2.2.1]
    · simp [Function.update_of_ne hq, h2.1 q hq]
  have hx := electronCount_update_false x p h1.2.1
  have hy := electronCount_update_false y r h2.2.2
  rw [← hzx] at hx
  rw [← hzy] at hy
  omega

/-- Every orbital excitation operator `E_{ij}` commutes with the electron number operator `N_e`. -/
theorem orbitalExcitation_comm_numberOp (N : ℕ) (i j : Fin N) :
    orbitalExcitation N i j * numberOp N = numberOp N * orbitalExcitation N i j := by
  rw [orbitalExcitation, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [numberOp_eq_diagonal]
  ext x y
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases h0 : (creationOp N i σ * annihilationOp N j σ) x y = 0
  · simp [h0]
  · have heq := electronCount_eq_of_siteCreation_mul_siteAnnihilation_ne_zero h0
    rw [heq, mul_comm]

/-! ### Rotated fermionic operators `B_{uσ}`, reflections `V_{uσ}`, and Majorana operators -/

/-- Rotated fermionic annihilation operator `B_{uσ} = ∑_j u_j a_{jσ}` (`eq:B-op`, line 427). -/
noncomputable def rotatedAnnihilation (N : ℕ) (u : Fin N → ℝ) (σ : Bool) : QubitOp (2 * N) :=
  ∑ j : Fin N, (u j : ℂ) • annihilationOp N j σ

/-- Sum expansion of `rotatedAnnihilation`. -/
theorem rotatedAnnihilation_eq_sum (N : ℕ) (u : Fin N → ℝ) (σ : Bool) :
    rotatedAnnihilation N u σ = ∑ j : Fin N, (u j : ℂ) • annihilationOp N j σ := by
  simp [rotatedAnnihilation]

/-- Rotated fermionic creation operator `B_{uσ}† = ∑_j u_j a_{jσ}†`. -/
noncomputable def rotatedCreation (N : ℕ) (u : Fin N → ℝ) (σ : Bool) : QubitOp (2 * N) :=
  ∑ j : Fin N, (u j : ℂ) • creationOp N j σ

/-- Sum expansion of `rotatedCreation`. -/
theorem rotatedCreation_eq_sum (N : ℕ) (u : Fin N → ℝ) (σ : Bool) :
    rotatedCreation N u σ = ∑ j : Fin N, (u j : ℂ) • creationOp N j σ := by
  simp [rotatedCreation]

/-- `B_{uσ}†` is the Hermitian adjoint of `B_{uσ}` (for real vector `u`). -/
theorem rotatedCreation_eq_conjTranspose (N : ℕ) (u : Fin N → ℝ) (σ : Bool) :
    (rotatedAnnihilation N u σ)ᴴ = rotatedCreation N u σ := by
  rw [rotatedAnnihilation, rotatedCreation, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, creationOp_eq_conjTranspose]

/-- Canonical anticommutation relation for `B_{uσ}` (`main.tex` lines 432–439):
for a real unit vector `u`, `B_{uσ}† B_{uσ} + B_{uσ} B_{uσ}† = I`. -/
theorem anticomm_rotated_self (N : ℕ) {u : Fin N → ℝ} (hu : IsUnitVec u) (σ : Bool) :
    rotatedCreation N u σ * rotatedAnnihilation N u σ +
      rotatedAnnihilation N u σ * rotatedCreation N u σ = 1 := by
  have h1 : rotatedCreation N u σ * rotatedAnnihilation N u σ =
      ∑ i : Fin N, ∑ j : Fin N,
        ((u i : ℂ) * (u j : ℂ)) • (creationOp N i σ * annihilationOp N j σ) := by
    rw [rotatedCreation, rotatedAnnihilation, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have h2 : rotatedAnnihilation N u σ * rotatedCreation N u σ =
      ∑ i : Fin N, ∑ j : Fin N,
        ((u i : ℂ) * (u j : ℂ)) • (annihilationOp N j σ * creationOp N i σ) := by
    rw [rotatedAnnihilation, rotatedCreation, Finset.sum_mul]
    conv_lhs =>
      arg 2; ext j
      rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm (u j : ℂ)]
  rw [h1, h2, ← Finset.sum_add_distrib]
  have hrow : ∀ i : Fin N,
      (∑ j : Fin N, ((u i : ℂ) * (u j : ℂ)) • (creationOp N i σ * annihilationOp N j σ)) +
      (∑ j : Fin N, ((u i : ℂ) * (u j : ℂ)) • (annihilationOp N j σ * creationOp N i σ)) =
      ((u i : ℂ) ^ 2) • (1 : QubitOp (2 * N)) := by
    intro i
    rw [← Finset.sum_add_distrib, Finset.sum_eq_single i]
    · rw [← smul_add, add_comm, anticomm_annihilation_creation_self, sq]
    · intro j _ hji
      rw [← smul_add, add_comm, anticomm_annihilation_creation_of_ne N (Or.inl hji), smul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hrow, ← Finset.sum_smul]
  have hsum : ∑ i : Fin N, (u i : ℂ) ^ 2 = 1 := by
    have hreal : ∑ i : Fin N, u i ^ 2 = 1 := hu.sum_sq_eq_one
    exact_mod_cast hreal
  rw [hsum, one_smul]

/-- `B_{uσ}² = 0` for any real vector `u` (`main.tex` line 441). -/
theorem rotatedAnnihilation_sq (N : ℕ) (u : Fin N → ℝ) (σ : Bool) :
    rotatedAnnihilation N u σ * rotatedAnnihilation N u σ = 0 := by
  have h2 : rotatedAnnihilation N u σ * rotatedAnnihilation N u σ +
      rotatedAnnihilation N u σ * rotatedAnnihilation N u σ = 0 := by
    have hexp : rotatedAnnihilation N u σ * rotatedAnnihilation N u σ =
        ∑ i : Fin N, ∑ j : Fin N,
          ((u i : ℂ) * (u j : ℂ)) • (annihilationOp N i σ * annihilationOp N j σ) := by
      rw [rotatedAnnihilation, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hexp' : rotatedAnnihilation N u σ * rotatedAnnihilation N u σ =
        ∑ i : Fin N, ∑ j : Fin N,
          ((u i : ℂ) * (u j : ℂ)) • (annihilationOp N j σ * annihilationOp N i σ) := by
      rw [hexp, Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        rw [mul_comm (u j : ℂ)]
    conv_lhs => arg 1; rw [hexp]
    conv_lhs => arg 2; rw [hexp']
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [← smul_add]
    by_cases hij : i = j
    · subst hij; rw [annihilationOp_sq, add_zero, smul_zero]
    · rw [anticomm_annihilation_of_ne N (Or.inl hij), smul_zero]
  ext x y
  have hxy := congrFun (congrFun h2 x) y
  simp only [Matrix.add_apply, Matrix.zero_apply] at hxy ⊢
  linear_combination (1 / 2 : ℂ) * hxy

/-- `(B_{uσ}†)² = 0` for any real vector `u`. -/
theorem rotatedCreation_sq (N : ℕ) (u : Fin N → ℝ) (σ : Bool) :
    rotatedCreation N u σ * rotatedCreation N u σ = 0 := by
  have h := congrArg Matrix.conjTranspose (rotatedAnnihilation_sq N u σ)
  simpa [Matrix.conjTranspose_mul, rotatedCreation_eq_conjTranspose] using h

/-- `B_{uσ}† B_{uσ}` is Hermitian (`main.tex` line 448). -/
theorem rotatedNumber_isHermitian (N : ℕ) (u : Fin N → ℝ) (σ : Bool) :
    (rotatedCreation N u σ * rotatedAnnihilation N u σ).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, rotatedCreation_eq_conjTranspose,
    ← rotatedCreation_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]

/-- `B_{uσ}† B_{uσ}` is idempotent (`(B_{uσ}† B_{uσ})² = B_{uσ}† B_{uσ}`, lines 442–447). -/
theorem rotatedNumber_idempotent (N : ℕ) {u : Fin N → ℝ} (hu : IsUnitVec u) (σ : Bool) :
    (rotatedCreation N u σ * rotatedAnnihilation N u σ) *
      (rotatedCreation N u σ * rotatedAnnihilation N u σ) =
      rotatedCreation N u σ * rotatedAnnihilation N u σ := by
  have hcar : rotatedAnnihilation N u σ * rotatedCreation N u σ =
      1 - rotatedCreation N u σ * rotatedAnnihilation N u σ :=
    eq_sub_of_add_eq' (anticomm_rotated_self N hu σ)
  calc (rotatedCreation N u σ * rotatedAnnihilation N u σ) *
        (rotatedCreation N u σ * rotatedAnnihilation N u σ)
      = rotatedCreation N u σ * (rotatedAnnihilation N u σ * rotatedCreation N u σ) *
          rotatedAnnihilation N u σ := by simp [Matrix.mul_assoc]
    _ = rotatedCreation N u σ * (1 - rotatedCreation N u σ * rotatedAnnihilation N u σ) *
          rotatedAnnihilation N u σ := by rw [hcar]
    _ = rotatedCreation N u σ * rotatedAnnihilation N u σ -
          (rotatedCreation N u σ * rotatedCreation N u σ) *
            (rotatedAnnihilation N u σ * rotatedAnnihilation N u σ) := by
        simp [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    _ = rotatedCreation N u σ * rotatedAnnihilation N u σ := by
        rw [rotatedCreation_sq, rotatedAnnihilation_sq, Matrix.zero_mul, sub_zero]

/-- Reflection unitary `V_{uσ} = 2 B_{uσ}† B_{uσ} - I` (`main.tex` line 448). -/
noncomputable def rotatedUnitary (N : ℕ) (u : Fin N → ℝ) (σ : Bool) : QubitOp (2 * N) :=
  (2 : ℂ) • (rotatedCreation N u σ * rotatedAnnihilation N u σ) - 1

/-- Formula for `rotatedUnitary`. -/
theorem rotatedUnitary_eq (N : ℕ) (u : Fin N → ℝ) (σ : Bool) :
    rotatedUnitary N u σ = (2 : ℂ) • (rotatedCreation N u σ * rotatedAnnihilation N u σ) - 1 := by
  simp [rotatedUnitary]

/-- `V_{uσ}` is Hermitian. -/
theorem rotatedUnitary_isHermitian (N : ℕ) (u : Fin N → ℝ) (σ : Bool) :
    (rotatedUnitary N u σ).IsHermitian := by
  rw [Matrix.IsHermitian, rotatedUnitary, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, (rotatedNumber_isHermitian N u σ).eq]
  simp

/-- `V_{uσ}² = I` for any real unit vector `u`. -/
theorem rotatedUnitary_mul_self (N : ℕ) {u : Fin N → ℝ} (hu : IsUnitVec u) (σ : Bool) :
    rotatedUnitary N u σ * rotatedUnitary N u σ = 1 := by
  simp only [rotatedUnitary, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_smul, rotatedNumber_idempotent N hu σ]
  ext x y
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- `V_{uσ} = 2 B_{uσ}† B_{uσ} - I` is unitary for any real unit vector `u` (line 448). -/
theorem rotatedUnitary_mem_unitaryGroup (N : ℕ) {u : Fin N → ℝ} (hu : IsUnitVec u) (σ : Bool) :
    rotatedUnitary N u σ ∈ Matrix.unitaryGroup (QubitState (2 * N)) ℂ :=
  (rotatedUnitary_isHermitian N u σ).mem_unitaryGroup_of_mul_self (rotatedUnitary_mul_self N hu σ)

/-- Majorana operator `γ_{jσ0} = a_{jσ} + a_{jσ}†` (`main.tex` line 448). -/
noncomputable def majoranaZero (N : ℕ) (j : Fin N) (σ : Bool) : QubitOp (2 * N) :=
  annihilationOp N j σ + creationOp N j σ

/-- Majorana operator `γ_{jσ1} = -i (a_{jσ} - a_{jσ}†)` (`main.tex` line 448). -/
noncomputable def majoranaOne (N : ℕ) (j : Fin N) (σ : Bool) : QubitOp (2 * N) :=
  (-Complex.I) • (annihilationOp N j σ - creationOp N j σ)

/-- Rotated Majorana operator `γ_{uσ0} = ∑_j u_j γ_{jσ0}` (`main.tex` line 448). -/
noncomputable def rotatedMajoranaZero (N : ℕ) (u : Fin N → ℝ) (σ : Bool) : QubitOp (2 * N) :=
  ∑ j : Fin N, (u j : ℂ) • majoranaZero N j σ

/-- Rotated Majorana operator `γ_{uσ1} = ∑_j u_j γ_{jσ1}` (`main.tex` line 448). -/
noncomputable def rotatedMajoranaOne (N : ℕ) (u : Fin N → ℝ) (σ : Bool) : QubitOp (2 * N) :=
  ∑ j : Fin N, (u j : ℂ) • majoranaOne N j σ

/-- Majorana representation of `V_{uσ}` (`main.tex` line 448):
`V_{uσ} = i γ_{uσ0} γ_{uσ1}` for any real unit vector `u`. -/
theorem rotatedUnitary_eq_I_mul_majorana (N : ℕ) {u : Fin N → ℝ} (hu : IsUnitVec u) (σ : Bool) :
    rotatedUnitary N u σ =
      Complex.I • (rotatedMajoranaZero N u σ * rotatedMajoranaOne N u σ) := by
  have h0 : rotatedMajoranaZero N u σ = rotatedAnnihilation N u σ + rotatedCreation N u σ := by
    simp [rotatedMajoranaZero, majoranaZero, rotatedAnnihilation, rotatedCreation,
      smul_add, Finset.sum_add_distrib]
  have h1 : rotatedMajoranaOne N u σ =
      (-Complex.I) • (rotatedAnnihilation N u σ - rotatedCreation N u σ) := by
    rw [rotatedMajoranaOne, rotatedAnnihilation, rotatedCreation, ← Finset.sum_sub_distrib,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [majoranaOne, smul_comm, smul_sub]
  have hcar : rotatedAnnihilation N u σ * rotatedCreation N u σ =
      1 - rotatedCreation N u σ * rotatedAnnihilation N u σ :=
    eq_sub_of_add_eq' (anticomm_rotated_self N hu σ)
  rw [h0, h1, Matrix.mul_smul, smul_smul]
  have hII : Complex.I * -Complex.I = 1 := by simp
  rw [hII, one_smul, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, rotatedAnnihilation_sq,
    rotatedCreation_sq, hcar, rotatedUnitary]
  ext x y
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
  ring

end Papers.arxiv_2412_01338
