module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tapaswini Mohanty, Vikas Srivastava, Sumit
   Kumar Debnath, Debasish Roy, Kouichi Sakurai, Sourav Mukhopadhyay, "An Experimentally
   Validated Feasible Quantum Protocol for Identity-Based Signature with Application to Secure
   Email Communication", arXiv:2403.18247, https://arxiv.org/abs/2403.18247v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Authors: Tapaswini Mohanty, Vikas Srivastava, Sumit Kumar Debnath, Debasish Roy, Kouichi Sakurai,
Sourav Mukhopadhyay.
Title: "An Experimentally Validated Feasible Quantum Protocol for Identity-Based Signature with
Application to Secure Email Communication"
Source: arXiv:2403.18247 (v1), https://arxiv.org/abs/2403.18247v1
Copyright © 2024 Tapaswini Mohanty et al. Retained under CC BY 4.0.
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
  https://creativecommons.org/licenses/by/4.0/
  https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided "AS IS" without warranty of any kind; see Section 5 of the
CC BY 4.0 Legal Code.
Adaptation notice: This Lean 4 file is an AI-generated formalization adapted from the source
preprint above.
Non-endorsement notice: Nothing in this adaptation constitutes or implies permission to assert or
imply that the original authors or Licensor are connected with, sponsor, endorse, or grant official
status to this formalization.
-/

public import Papers.arxiv_2403_18247.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Security Against Communicative Pauli Operator Attack (Section 6, Theorem 2)

This module formalizes Section 6, Theorem 2 of Tapaswini Mohanty, Vikas Srivastava, Sumit Kumar
Debnath, Debasish Roy, Kouichi Sakurai, and Sourav Mukhopadhyay, *"An Experimentally Validated
Feasible Quantum Protocol for Identity-Based Signature with Application to Secure Email
Communication"* (`arXiv:2403.18247v1`, lines 365–372), built on the canonical single-qubit and
multi-qubit Pauli-string types `QuantumInformation.SinglePauli`, `QuantumInformation.PauliString`,
and `QuantumInformation.SinglePauli.toOp` from
`PaperLib.InformationTheory.QuantumStabilizerCode.PauliString` together with
`QuantumInformation.qubitKronOp` from `PaperLib.LinearAlgebra.QuantumInformation.OneTimePad`.
All theorems are proved under standard Lean axioms only.

1. **Canonical Pauli-String Bridge**:
   - `singlePauliMat`, `constPauliString`, `pauliStringOp`, `singlePauli_toOp_eq_qubitKronOp`,
     `pauliStringOp_eq_foldr_singlePauli_toOp`, and `pauliStringOp_pauliStringOp`:
     connects `SinglePauli` and `PauliString (Fin m)` to `qubitKronOp` and proves exact agreement
     with the `List.finRange m` composition of the sitewise operators `SinglePauli.toOp i (p i)`.
2. **Gate-Level Non-Commutation and Sharpness**:
   - `singlePauli_mul_uGateSpecialMat_ne`: for every $V \in \{X, Y, Z\}$ and every valid phase
     $\phi \in (0, 2\pi)$, $V\,U(\pi/2, \phi, 0) \ne U(\pi/2, \phi, 0)\,V$.
   - `pauliYMat_mul_uGateSpecialMat_zero_comm` and `pauliYMat_mul_uGateSpecialMat_pi`: sharpness at
     $\phi = 0$ (commutation) and anticommutation at $\phi = \pi \in (0, 2\pi)$.
3. **Counterexamples Under Valid Phase $\phi \in (0, 2\pi)$**:
   - `pauliAttack_counterexample_at_pi`: at $\phi = \pi$ and any QOTP key $T_i$ with
     $(T_i)_r.1 \ne (T_i)_r.2$ on every qubit, $Y^{\otimes m}$ commutes with the full signing
     operator $E_{T_i} U(\pi/2, \pi, 0)^{\otimes m}$, so $(Y^{\otimes m}|P\rangle,
     Y^{\otimes m}|S\rangle, |ID_i\rangle)$ passes exact verification.
   - `pauliAttack_X_counterexample_at_pi_div_two`: at $\phi = \pi/2 \in (0, 2\pi)$ with $m = 2$,
     $T_i = 0$, and $|P\rangle = |01\rangle$, $U^\dagger X U = -Y$ produces opposite phases
     $(-i)(+i) = 1$ on $|0\rangle$ and $|1\rangle$, so $(X^{\otimes 2}|01\rangle,
     X^{\otimes 2}|S\rangle, |ID_i\rangle)$ passes exact verification with
     $X^{\otimes 2}|01\rangle \ne |01\rangle$.
4. **Sharp Repaired Projective Non-Commutation (up to Arbitrary Global Scalar $c \in \mathbb{C}$)**:
   - `pauliAttack_XZ_ne_smul_all_phase`: for $V \in \{X, Z\}$, $V (E_{(a,b)} U(\pi/2, \phi, 0))
     \ne c \cdot ((E_{(a,b)} U(\pi/2, \phi, 0)) V)$ for all $a, b, \phi, c$.
   - `pauliAttack_repaired_ne_smul_of_ne_pi` and `pauliStringAttack_operator_ne_smul_of_ne_pi`:
     for every $\phi \in (0, 2\pi) \setminus \{\pi\}$, every $c \in \mathbb{C}$, and every
     nontrivial Pauli string $p : \mathrm{PauliString}(\mathrm{Fin}\,m)$,
     $P \circ \mathrm{qibsSignOp}(T_i, \phi) \ne c \cdot (\mathrm{qibsSignOp}(T_i, \phi) \circ P)$.
5. **Multi-Qubit Computational-Basis Rejection**:
   - `qibs_pauliStringAttack_ket_rejected_of_hasZ`,
     `qibs_pauliStringAttack_ket_rejected_of_hasY_ne_pi`,
     `qibs_pauliStringAttack_ket_rejected_of_hasX_cos_ne_zero`, and homogeneous corollaries
     `qibs_pauliZAttack_ket_rejected`, `qibs_pauliYAttack_ket_rejected_of_ne_pi`, and
     `qibs_pauliXAttack_ket_rejected_of_cos_ne_zero`.

## Main declarations

- `Papers.arxiv_2403_18247.singlePauliMat`, `Papers.arxiv_2403_18247.constPauliString`,
  `Papers.arxiv_2403_18247.pauliStringOp`,
  `Papers.arxiv_2403_18247.pauliStringOp_eq_foldr_singlePauli_toOp`:
  canonical Pauli-string operator realization and sitewise composition bridge.
- `Papers.arxiv_2403_18247.singlePauli_mul_uGateSpecialMat_ne`,
  `Papers.arxiv_2403_18247.pauliYMat_mul_uGateSpecialMat_zero_comm`,
  `Papers.arxiv_2403_18247.pauliYMat_mul_uGateSpecialMat_pi`:
  gate-level non-commutation and boundary/phase sharpness.
- `Papers.arxiv_2403_18247.pauliAttack_counterexample_at_pi`,
  `Papers.arxiv_2403_18247.pauliAttack_X_counterexample_at_pi_div_two`:
  explicit valid-phase counterexamples at $\phi = \pi$ ($V = Y$) and $\phi = \pi/2$ ($V = X$).
- `Papers.arxiv_2403_18247.pauliAttack_XZ_ne_smul_all_phase`,
  `Papers.arxiv_2403_18247.pauliAttack_repaired_ne_smul_of_ne_pi`,
  `Papers.arxiv_2403_18247.pauliStringAttack_operator_ne_smul_of_ne_pi`:
  sharp repaired projective non-commutation theorems.
- `Papers.arxiv_2403_18247.qibs_pauliStringAttack_ket_rejected_of_hasZ`,
  `Papers.arxiv_2403_18247.qibs_pauliStringAttack_ket_rejected_of_hasY_ne_pi`,
  `Papers.arxiv_2403_18247.qibs_pauliStringAttack_ket_rejected_of_hasX_cos_ne_zero`,
  `Papers.arxiv_2403_18247.qibs_pauliZAttack_ket_rejected`,
  `Papers.arxiv_2403_18247.qibs_pauliYAttack_ket_rejected_of_ne_pi`,
  `Papers.arxiv_2403_18247.qibs_pauliXAttack_ket_rejected_of_cos_ne_zero`:
  sharp computational-basis rejection theorems for general and homogeneous Pauli-string attacks.

## Source correspondence

- `main.tex` (`arXiv:2403.18247v1`), Section 6, Theorem 2
  (lines 365–372): all declarations in this module.

## Formalization Notes

- Section 6, Theorem 2 (lines 365–372): see `pauliAttack_counterexample_at_pi` ($\phi = \pi$,
  $V = Y$), `pauliAttack_X_counterexample_at_pi_div_two` ($\phi = \pi/2$, $V = X$ on $|01\rangle$),
  and sharp repaired theorems `pauliAttack_repaired_ne_smul_of_ne_pi`,
  `pauliStringAttack_operator_ne_smul_of_ne_pi`, `qibs_pauliStringAttack_ket_rejected_of_hasZ`,
  `qibs_pauliStringAttack_ket_rejected_of_hasY_ne_pi`, and
  `qibs_pauliStringAttack_ket_rejected_of_hasX_cos_ne_zero`.
-/

public section

open scoped BigOperators InnerProductSpace
open QuantumInformation PaperLib.QuantumInformation

namespace Papers.arxiv_2403_18247

section PauliStringBridge

variable {m : ℕ}

@[simp] private lemma finTwoEquiv_symm_false : finTwoEquiv.symm false = 0 := rfl
@[simp] private lemma finTwoEquiv_symm_true : finTwoEquiv.symm true = 1 := rfl
@[simp] private lemma pauliZMatC_zero_zero : pauliZMatC 0 0 = 1 := by simp [pauliZMatC_def]
@[simp] private lemma pauliZMatC_zero_one : pauliZMatC 0 1 = 0 := by simp [pauliZMatC_def]
@[simp] private lemma pauliZMatC_one_zero : pauliZMatC 1 0 = 0 := by simp [pauliZMatC_def]
private lemma pauliZMatC_one_one : pauliZMatC 1 1 = -1 := by simp [pauliZMatC_def]
@[simp] private lemma pauliXMatC_zero_zero : pauliXMatC 0 0 = 0 := by simp [pauliXMatC_def]
@[simp] private lemma pauliXMatC_zero_one : pauliXMatC 0 1 = 1 := by simp [pauliXMatC_def]
@[simp] private lemma pauliXMatC_one_zero : pauliXMatC 1 0 = 1 := by simp [pauliXMatC_def]
@[simp] private lemma pauliXMatC_one_one : pauliXMatC 1 1 = 0 := by simp [pauliXMatC_def]

/-- The $2 \times 2$ complex unitary matrix associated with a canonical single-qubit Pauli letter
`V : SinglePauli`. -/
noncomputable def singlePauliMat : SinglePauli → Matrix (Fin 2) (Fin 2) ℂ
  | .I => 1
  | .X => pauliXMatC
  | .Z => pauliZMatC
  | .Y => pauliYMat

/-- Matrix evaluation of `singlePauliMat .I`. -/
@[simp, grind =]
lemma singlePauliMat_I : singlePauliMat .I = 1 := by rfl

/-- Matrix evaluation of `singlePauliMat .X`. -/
@[simp, grind =]
lemma singlePauliMat_X : singlePauliMat .X = pauliXMatC := by rfl

/-- Matrix evaluation of `singlePauliMat .Z`. -/
@[simp, grind =]
lemma singlePauliMat_Z : singlePauliMat .Z = pauliZMatC := by rfl

/-- Matrix evaluation of `singlePauliMat .Y`. -/
@[simp, grind =]
lemma singlePauliMat_Y : singlePauliMat .Y = pauliYMat := by rfl

/-- Every single-qubit Pauli matrix is Hermitian ($V^\dagger = V$). -/
@[simp]
lemma singlePauliMat_conjTranspose (V : SinglePauli) :
    (singlePauliMat V).conjTranspose = singlePauliMat V := by
  cases V <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp

/-- Every single-qubit Pauli matrix is an involution ($V^2 = I_2$). -/
@[simp]
lemma singlePauliMat_mul_self (V : SinglePauli) :
    singlePauliMat V * singlePauliMat V = 1 := by
  cases V <;> simp

/-- Every single-qubit Pauli matrix lies in the unitary group $\mathrm{U}(2)$. -/
theorem singlePauliMat_mem_unitaryGroup (V : SinglePauli) :
    singlePauliMat V ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, singlePauliMat_conjTranspose,
    singlePauliMat_mul_self]

/-- The determinant of `singlePauliMat V` is $1$ for $V = I$ and $-1$ for $V \in \{X, Z, Y\}$. -/
theorem singlePauliMat_det (V : SinglePauli) :
    (singlePauliMat V).det = if V = .I then 1 else -1 := by
  cases V <;> simp

/-- The homogeneous $m$-qubit Pauli string $V^{\otimes m}$ with letter $V$ on every qubit. -/
def constPauliString (V : SinglePauli) : PauliString (Fin m) :=
  fun _ ↦ V

/-- Definitional expansion of `constPauliString`. -/
lemma constPauliString_def (V : SinglePauli) :
    constPauliString (m := m) V = fun _ ↦ V := by rfl

/-- Coordinate evaluation of `constPauliString`. -/
@[simp, grind =]
lemma constPauliString_apply (V : SinglePauli) (r : Fin m) :
    constPauliString V r = V := by rfl

/-- Multi-qubit Kronecker operator realization $\bigotimes_{r=0}^{m-1} \mathrm{singlePauliMat}(p_r)$
of a canonical Pauli string `p : PauliString (Fin m)` on `QubitSpace m`. -/
noncomputable def pauliStringOp (p : PauliString (Fin m)) : QubitSpace m →ₗ[ℂ] QubitSpace m :=
  qubitKronOp (fun r ↦ singlePauliMat (p r))

/-- Definitional expansion of `pauliStringOp`. -/
lemma pauliStringOp_def (p : PauliString (Fin m)) :
    pauliStringOp p = qubitKronOp (fun r ↦ singlePauliMat (p r)) := by rfl

/-- Evaluation of `pauliStringOp` on a homogeneous Pauli string `constPauliString V`. -/
lemma pauliStringOp_const (V : SinglePauli) :
    pauliStringOp (constPauliString (m := m) V) = qubitKronOp (fun _ : Fin m ↦ singlePauliMat V) :=
  by rfl

/-- Operator-level involution law: `pauliStringOp p` squares to the identity. -/
@[simp]
theorem pauliStringOp_comp_self (p : PauliString (Fin m)) :
    (pauliStringOp p).comp (pauliStringOp p) = LinearMap.id := by
  rw [pauliStringOp_def, qubitKronOp_comp]
  simp

/-- Pointwise involution law: `pauliStringOp p (pauliStringOp p ψ) = ψ`. -/
@[simp]
theorem pauliStringOp_pauliStringOp (p : PauliString (Fin m)) (ψ : QubitSpace m) :
    pauliStringOp p (pauliStringOp p ψ) = ψ :=
  DFunLike.congr_fun (pauliStringOp_comp_self p) ψ

private lemma prod_update_one_eq_ite (i : Fin m) (M : Matrix (Fin 2) (Fin 2) ℂ)
    (x y : Fin m → Bool) :
    (∏ j : Fin m, (Function.update (fun _ : Fin m ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ)) i M j)
        (finTwoEquiv.symm (x j)) (finTwoEquiv.symm (y j))) =
      if ∀ j, j ≠ i → x j = y j then
        M (finTwoEquiv.symm (x i)) (finTwoEquiv.symm (y i))
      else 0 := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
  have herase :
      (∏ j ∈ Finset.univ.erase i,
        (Function.update (fun _ : Fin m ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ)) i M j)
          (finTwoEquiv.symm (x j)) (finTwoEquiv.symm (y j))) =
      if ∀ j, j ≠ i → x j = y j then 1 else 0 := by
    split_ifs with hall
    · refine Finset.prod_eq_one fun j hj ↦ ?_
      have hne : j ≠ i := Finset.ne_of_mem_erase hj
      rw [Function.update_of_ne hne, hall j hne, Matrix.one_apply_eq]
    · push Not at hall
      rcases hall with ⟨j, hne, hxy⟩
      refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩) ?_
      rw [Function.update_of_ne hne, Matrix.one_apply_ne]
      exact fun h ↦ hxy (finTwoEquiv.symm.injective h)
  rw [herase]
  split_ifs <;> simp

/-- Every sitewise single-qubit operator `SinglePauli.toOp i V` coincides with the Kronecker
product placing `singlePauliMat V` at site `i` and $I_2$ at all other sites. -/
theorem singlePauli_toOp_eq_qubitKronOp (i : Fin m) (V : SinglePauli) :
    V.toOp i = qubitKronOp (Function.update (fun _ : Fin m ↦ (1 : Matrix (Fin 2) (Fin 2) ℂ)) i
      (singlePauliMat V)) := by
  ext ψ x
  rw [qubitKronOp_apply]
  simp_rw [prod_update_one_eq_ite]
  cases V
  · simp only [SinglePauli.toOp_I, LinearMap.id_apply, singlePauliMat_I]
    have hterm : ∀ y : Fin m → Bool,
        (if ∀ j, j ≠ i → x j = y j then
          (1 : Matrix (Fin 2) (Fin 2) ℂ) (finTwoEquiv.symm (x i)) (finTwoEquiv.symm (y i))
        else 0) * ψ.ofLp y = if y = x then ψ.ofLp x else 0 := by
      intro y
      by_cases hy : y = x
      · rw [hy]; simp
      · rw [ite_eq_right_iff.mpr fun h ↦ (hy h).elim]
        split_ifs with hall
        · have hxi : x i ≠ y i := by
            intro hEq
            apply hy
            funext j
            by_cases hji : j = i
            · subst hji; exact hEq.symm
            · exact (hall j hji).symm
          rw [Matrix.one_apply_ne (fun h ↦ hxi (finTwoEquiv.symm.injective h)), zero_mul]
        · exact zero_mul _
    rw [Finset.sum_congr rfl fun y _ ↦ hterm y]
    simp
  · simp only [SinglePauli.toOp_X, pauliXOp_apply, singlePauliMat_X]
    have hterm : ∀ y : Fin m → Bool,
        (if ∀ j, j ≠ i → x j = y j then
          pauliXMatC (finTwoEquiv.symm (x i)) (finTwoEquiv.symm (y i))
        else 0) * ψ.ofLp y = if y = bitFlip i x then ψ.ofLp (bitFlip i x) else 0 := by
      intro y
      by_cases hy : y = bitFlip i x
      · subst hy
        have hall : ∀ j, j ≠ i → x j = bitFlip i x j := fun j hne ↦ (bitFlip_ne x hne).symm
        rw [ite_eq_left_iff.mpr fun h ↦ (h hall).elim, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim,
          bitFlip_same]
        cases x i <;> simp
      · rw [ite_eq_right_iff.mpr fun h ↦ (hy h).elim]
        split_ifs with hall
        · have hxi : y i = x i := by
            cases h1 : x i <;> cases h2 : y i <;> try rfl
            all_goals
              exfalso; apply hy; funext j
              by_cases hji : j = i
              · subst hji; simp [bitFlip_same, h1, h2]
              · rw [bitFlip_ne x hji]; exact (hall j hji).symm
          rw [hxi]
          cases x i <;> simp
        · exact zero_mul _
    rw [Finset.sum_congr rfl fun y _ ↦ hterm y]
    simp
  · simp only [SinglePauli.toOp_Z, pauliZOp_apply, singlePauliMat_Z]
    have hterm : ∀ y : Fin m → Bool,
        (if ∀ j, j ≠ i → x j = y j then
          pauliZMatC (finTwoEquiv.symm (x i)) (finTwoEquiv.symm (y i))
        else 0) * ψ.ofLp y = if y = x then (bitSpin (x i) : ℂ) * ψ.ofLp x else 0 := by
      intro y
      by_cases hy : y = x
      · rw [hy]
        cases x i <;> simp
      · rw [ite_eq_right_iff.mpr fun h ↦ (hy h).elim]
        split_ifs with hall
        · have hxi : x i ≠ y i := by
            intro hEq; apply hy; funext j
            by_cases hji : j = i
            · subst hji; exact hEq.symm
            · exact (hall j hji).symm
          cases h1 : x i <;> cases h2 : y i <;> simp_all
        · exact zero_mul _
    rw [Finset.sum_congr rfl fun y _ ↦ hterm y]
    simp
  · simp only [SinglePauli.toOp_Y, pauliYOp_apply, singlePauliMat_Y]
    have hterm : ∀ y : Fin m → Bool,
        (if ∀ j, j ≠ i → x j = y j then
          pauliYMat (finTwoEquiv.symm (x i)) (finTwoEquiv.symm (y i))
        else 0) * ψ.ofLp y =
          if y = bitFlip i x then
            -Complex.I * (bitSpin (x i) : ℂ) * ψ.ofLp (bitFlip i x)
          else 0 := by
      intro y
      by_cases hy : y = bitFlip i x
      · subst hy
        have hall : ∀ j, j ≠ i → x j = bitFlip i x j := fun j hne ↦ (bitFlip_ne x hne).symm
        rw [ite_eq_left_iff.mpr fun h ↦ (h hall).elim, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim,
          bitFlip_same]
        cases x i <;> simp
      · rw [ite_eq_right_iff.mpr fun h ↦ (hy h).elim]
        split_ifs with hall
        · have hxi : y i = x i := by
            cases h1 : x i <;> cases h2 : y i <;> try rfl
            all_goals
              exfalso; apply hy; funext j
              by_cases hji : j = i
              · subst hji; simp [bitFlip_same, h1, h2]
              · rw [bitFlip_ne x hji]; exact (hall j hji).symm
          rw [hxi]
          cases x i <;> simp
        · exact zero_mul _
    rw [Finset.sum_congr rfl fun y _ ↦ hterm y]
    simp

private lemma foldr_singlePauli_toOp_eq_qubitKronOp (p : PauliString (Fin m)) :
    ∀ l : List (Fin m), l.Nodup →
      l.foldr (fun i acc ↦ (p i).toOp i ∘ₗ acc) LinearMap.id =
        qubitKronOp (fun r ↦ if r ∈ l then singlePauliMat (p r) else 1)
  | [], _ => by simp [qubitKronOp_one]
  | i :: tl, hnd => by
    simp only [List.nodup_cons] at hnd
    rw [List.foldr_cons, foldr_singlePauli_toOp_eq_qubitKronOp p tl hnd.2,
      singlePauli_toOp_eq_qubitKronOp, qubitKronOp_comp]
    congr 1
    funext r
    by_cases hri : r = i
    · subst hri
      simp [hnd.1]
    · simp [hri]

/-- **Sitewise Pauli-String Bridge**: `pauliStringOp p` coincides identically with the
`List.finRange m` composition of the exposed sitewise operators `SinglePauli.toOp i (p i)`. -/
theorem pauliStringOp_eq_foldr_singlePauli_toOp (p : PauliString (Fin m)) :
    pauliStringOp p =
      (List.finRange m).foldr (fun i acc ↦ (p i).toOp i ∘ₗ acc) LinearMap.id := by
  rw [foldr_singlePauli_toOp_eq_qubitKronOp p (List.finRange m) (List.nodup_finRange m),
    pauliStringOp_def]
  congr 1
  funext r
  simp

end PauliStringBridge

section GateNonCommutation

private lemma inv_sqrt_two_mul_inv_sqrt_two :
    ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num), Complex.ofReal_ofNat]

private lemma inv_sqrt_two_complex_ne_zero :
    ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ≠ 0 :=
  inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num)))

private lemma inv_sqrt_two_mul_self_mul_two :
    ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * 2 = 1 := by
  rw [inv_sqrt_two_mul_inv_sqrt_two]
  norm_num

private lemma star_exp_I_mul (ϕ : ℝ) :
    (starRingEnd ℂ) (Complex.exp (Complex.I * (ϕ : ℂ))) =
      Complex.exp (-(Complex.I * (ϕ : ℂ))) := by
  rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]

private lemma exp_neg_I_mul_mul_exp_I_mul (ϕ : ℝ) :
    Complex.exp (-(Complex.I * (ϕ : ℂ))) * Complex.exp (Complex.I * (ϕ : ℂ)) = 1 := by
  rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]

private lemma exp_I_mul_re (ϕ : ℝ) :
    (Complex.exp (Complex.I * (ϕ : ℂ))).re = Real.cos ϕ := by
  rw [mul_comm, Complex.exp_ofReal_mul_I_re]

private lemma exp_I_mul_im (ϕ : ℝ) :
    (Complex.exp (Complex.I * (ϕ : ℂ))).im = Real.sin ϕ := by
  rw [mul_comm, Complex.exp_ofReal_mul_I_im]

private lemma exp_neg_I_mul_re (ϕ : ℝ) :
    (Complex.exp (-(Complex.I * (ϕ : ℂ)))).re = Real.cos ϕ := by
  have h : -(Complex.I * (ϕ : ℂ)) = ((-ϕ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h, Complex.exp_ofReal_mul_I_re, Real.cos_neg]

private lemma exp_neg_I_mul_im (ϕ : ℝ) :
    (Complex.exp (-(Complex.I * (ϕ : ℂ)))).im = -Real.sin ϕ := by
  have h : -(Complex.I * (ϕ : ℂ)) = ((-ϕ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h, Complex.exp_ofReal_mul_I_im, Real.sin_neg]

private lemma sq_sqrt_two : Real.sqrt 2 ^ 2 = 2 :=
  Real.sq_sqrt (by norm_num)

private lemma exp_I_mul_ne_one_of_isValidPhase {ϕ : ℝ} (hϕ : IsValidPhase ϕ) :
    Complex.exp (Complex.I * (ϕ : ℂ)) ≠ 1 := by
  rw [isValidPhase_iff] at hϕ
  rcases hϕ with ⟨hpos, hlt⟩
  intro h
  rcases lt_trichotomy ϕ Real.pi with h1 | rfl | h2
  · have hsin : 0 < Real.sin ϕ := Real.sin_pos_of_pos_of_lt_pi hpos h1
    have him := congrArg Complex.im h
    rw [exp_I_mul_im, Complex.one_im] at him
    linarith
  · rw [mul_comm, Complex.exp_pi_mul_I] at h
    norm_num at h
  · have hsin : 0 < Real.sin (ϕ - Real.pi) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    rw [Real.sin_sub_pi] at hsin
    have him := congrArg Complex.im h
    rw [exp_I_mul_im, Complex.one_im] at him
    linarith

private lemma sin_ne_zero_of_isValidPhase_of_ne_pi {ϕ : ℝ} (hϕ : IsValidPhase ϕ)
    (hne : ϕ ≠ Real.pi) : Real.sin ϕ ≠ 0 := by
  rw [isValidPhase_iff] at hϕ
  rcases hϕ with ⟨hpos, hlt⟩
  rcases lt_trichotomy ϕ Real.pi with h1 | rfl | h2
  · exact ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hpos h1)
  · exact (hne rfl).elim
  · have hsin : 0 < Real.sin (ϕ - Real.pi) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    rw [Real.sin_sub_pi] at hsin
    linarith

private lemma exp_I_mul_ne_neg_one_of_isValidPhase {ϕ : ℝ} (hϕ : IsValidPhase ϕ)
    (hne : ϕ ≠ Real.pi) : Complex.exp (Complex.I * (ϕ : ℂ)) ≠ -1 := by
  intro h
  have him := congrArg Complex.im h
  rw [exp_I_mul_im, Complex.neg_im, Complex.one_im, neg_zero] at him
  exact sin_ne_zero_of_isValidPhase_of_ne_pi hϕ hne him

/-- **Gate-Level Non-Commutation Theorem** (Section 6, Theorem 2, line 370):
for every non-trivial single-qubit Pauli operator $V \in \{X, Y, Z\}$ and every valid phase
$\phi \in (0, 2\pi)$, $V\,U(\pi/2, \phi, 0) \ne U(\pi/2, \phi, 0)\,V$. -/
theorem singlePauli_mul_uGateSpecialMat_ne (V : SinglePauli) (hV : V ≠ .I) {ϕ : ℝ}
    (hϕ : IsValidPhase ϕ) :
    singlePauliMat V * uGateSpecialMat ϕ ≠ uGateSpecialMat ϕ * singlePauliMat V := by
  cases V
  · exact (hV rfl).elim
  · intro h
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) h
    simp only [singlePauliMat_X, Matrix.mul_apply, Fin.sum_univ_two,
      pauliXMatC_zero_zero, pauliXMatC_zero_one, pauliXMatC_one_one,
      uGateSpecialMat_apply_zero_zero, uGateSpecialMat_apply_zero_one,
      uGateSpecialMat_apply_one_one,
      zero_mul, one_mul, mul_zero, mul_one, zero_add, add_zero] at h01
    have h1 : Complex.exp (Complex.I * (ϕ : ℂ)) = 1 := by
      apply mul_left_cancel₀ inv_sqrt_two_complex_ne_zero
      linear_combination h01
    exact exp_I_mul_ne_one_of_isValidPhase hϕ h1
  · intro h
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) h
    simp only [singlePauliMat_Z, Matrix.mul_apply, Fin.sum_univ_two,
      pauliZMatC_zero_zero, pauliZMatC_zero_one, pauliZMatC_one_one,
      uGateSpecialMat_apply_zero_zero, uGateSpecialMat_apply_zero_one,
      uGateSpecialMat_apply_one_one,
      one_mul, zero_mul, mul_zero, mul_neg, mul_one, add_zero, neg_neg] at h01
    have hbad : (1 : ℂ) = -1 := by
      apply mul_left_cancel₀ inv_sqrt_two_complex_ne_zero
      linear_combination -h01
    norm_num at hbad
  · intro h
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) h
    simp only [singlePauliMat_Y, Matrix.mul_apply, Fin.sum_univ_two,
      pauliYMat_apply_zero_zero, pauliYMat_apply_zero_one, pauliYMat_apply_one_zero,
      uGateSpecialMat_apply_zero_zero, uGateSpecialMat_apply_zero_one,
      uGateSpecialMat_apply_one_zero, zero_mul, mul_zero, zero_add] at h00
    have hI : -Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ≠ 0 :=
      mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) inv_sqrt_two_complex_ne_zero
    have h1 : Complex.exp (Complex.I * (ϕ : ℂ)) = 1 := by
      apply mul_left_cancel₀ hI
      linear_combination h00
    exact exp_I_mul_ne_one_of_isValidPhase hϕ h1

/-- Sharpness of $\phi \in (0, 2\pi)$ in `singlePauli_mul_uGateSpecialMat_ne`: at the excluded
boundary $\phi = 0$, the Pauli-$Y$ matrix commutes with $U(\pi/2, 0, 0)$. -/
theorem pauliYMat_mul_uGateSpecialMat_zero_comm :
    pauliYMat * uGateSpecialMat 0 = uGateSpecialMat 0 * pauliYMat := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- At $\phi = \pi \in (0, 2\pi)$, the Pauli-$Y$ matrix anticommutes with $U(\pi/2, \pi, 0)$:
$Y\,U(\pi/2, \pi, 0) = -U(\pi/2, \pi, 0)\,Y$. -/
theorem pauliYMat_mul_uGateSpecialMat_pi :
    pauliYMat * uGateSpecialMat Real.pi = -(uGateSpecialMat Real.pi * pauliYMat) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm Complex.I, Complex.exp_pi_mul_I]

end GateNonCommutation

section Counterexamples

variable {m : ℕ}

/-- **Errata Counterexample 1 (Pauli-$Y$ Attack at $\phi = \pi$)**
(Section 6, Theorem 2, lines 365–372):
when $\phi = \pi \in (0, 2\pi)$ and the signer's QOTP key $T_i$ satisfies
$(T_i)_r.1 \ne (T_i)_r.2$ on every qubit (so $E_{(T_i)_r} \in \{Z, X\}$, as on every qubit of the
Section 9 key $T_i = 010110$), the Pauli-$Y$ matrix anticommutes with both $E_{(T_i)_r}$ and
$U(\pi/2, \pi, 0)$; the two sign flips cancel so that $Y^{\otimes m}$ commutes with the signing
operator, and $(Y^{\otimes m}|P\rangle, Y^{\otimes m}|S\rangle, |ID_i\rangle)$ passes exact
verification for every quantum message $|P\rangle$. -/
theorem pauliAttack_counterexample_at_pi (T_i : QOTPKey m)
    (hT : ∀ r : Fin m, (T_i r).1 ≠ (T_i r).2) (P : QubitSpace m) :
    IsValidPhase Real.pi ∧
      pauliStringOp (constPauliString .Y) (qibsSignState T_i Real.pi P) =
        qibsSignState T_i Real.pi (pauliStringOp (constPauliString .Y) P) ∧
      skgRecoverMessage T_i Real.pi
          (pauliStringOp (constPauliString .Y) (qibsSignState T_i Real.pi P)) =
        pauliStringOp (constPauliString .Y) P := by
  have hsingle : ∀ r : Fin m,
      pauliYMat * (qotpSingleMat (T_i r).1 (T_i r).2 * uGateSpecialMat Real.pi) =
        (qotpSingleMat (T_i r).1 (T_i r).2 * uGateSpecialMat Real.pi) * pauliYMat := by
    intro r
    have hr := hT r
    cases h1 : (T_i r).1 <;> cases h2 : (T_i r).2
    · exact (hr (h1.trans h2.symm)).elim
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [qotpSingleMat_def, Matrix.mul_apply,
          Fin.sum_univ_two, mul_comm Complex.I, Complex.exp_pi_mul_I]
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [qotpSingleMat_def, Matrix.mul_apply,
          Fin.sum_univ_two, mul_comm Complex.I, Complex.exp_pi_mul_I]
    · exact (hr (h1.trans h2.symm)).elim
  have hcomm :
      pauliStringOp (constPauliString .Y) (qibsSignState T_i Real.pi P) =
        qibsSignState T_i Real.pi (pauliStringOp (constPauliString .Y) P) := by
    rw [pauliStringOp_const, qibsSignState_eq_qubitKronOp, qibsSignState_eq_qubitKronOp,
      qubitKronOp_qubitKronOp, qubitKronOp_qubitKronOp]
    congr 2
    funext r
    exact hsingle r
  refine ⟨isValidPhase_pi, hcomm, ?_⟩
  rw [hcomm, skgRecoverMessage_qibsSignState]

private lemma uGateSpecialMat_pi_div_two_conj_X :
    (uGateSpecialMat (Real.pi / 2)).conjTranspose * qotpSingleDecMat false false *
      (pauliXMatC * (qotpSingleMat false false * uGateSpecialMat (Real.pi / 2))) = -pauliYMat := by
  have hexp : Complex.exp (Complex.I * ((Real.pi : ℂ) / 2)) = Complex.I := by
    rw [mul_comm, Complex.exp_pi_div_two_mul_I]
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ 2 = (2 : ℂ)⁻¹ := by
    rw [sq, inv_sqrt_two_mul_inv_sqrt_two]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [qotpSingleDecMat_def, qotpSingleMat_def, Matrix.mul_apply, Fin.sum_univ_two, hexp]
  · ring
  · ring_nf; rw [hsq]; ring
  · ring_nf; rw [hsq]; ring
  · ring

/-- **Errata Counterexample 2 (Pauli-$X$ Attack at $\phi = \pi/2$ on $|01\rangle$)**
(Section 6, Theorem 2, lines 365–372):
at the valid phase $\phi = \pi/2 \in (0, 2\pi)$ (where $\cos\phi = 0$) with $m = 2$,
$T_i = \mathrm{const}(\mathrm{false}, \mathrm{false})$, and $|P\rangle = |01\rangle$,
$U(\pi/2, \pi/2, 0)^\dagger X U(\pi/2, \pi/2, 0) = -Y$ maps $|0\rangle \mapsto -i\,X|0\rangle$ and
$|1\rangle \mapsto +i\,X|1\rangle$; the opposite phases cancel via $(-i)(+i) = 1$, so
$(X^{\otimes 2}|01\rangle, X^{\otimes 2}|S\rangle, |ID_i\rangle)$ passes exact verification while
$X^{\otimes 2}|01\rangle \ne |01\rangle$. -/
theorem pauliAttack_X_counterexample_at_pi_div_two :
    let T_i : QOTPKey 2 := fun _ ↦ (false, false)
    let P : QubitSpace 2 := ket ![false, true]
    let V : PauliString (Fin 2) := constPauliString .X
    IsValidPhase (Real.pi / 2) ∧
      IsNormalizedState P ∧
      pauliStringOp V P ≠ P ∧
      skgRecoverMessage T_i (Real.pi / 2)
          (pauliStringOp V (qibsSignState T_i (Real.pi / 2) P)) =
        pauliStringOp V P := by
  dsimp only
  refine ⟨isValidPhase_pi_div_two, isNormalizedState_ket _, ?_, ?_⟩
  · intro h
    have h0 := congrArg (fun ψ : QubitSpace 2 ↦ ψ.ofLp ![false, true]) h
    rw [pauliStringOp_const, qubitKronOp_ket_apply, ket_apply, Fin.prod_univ_two] at h0
    simp at h0
  · rw [skgRecoverMessage_eq_qubitKronOp, pauliStringOp_const, qibsSignState_eq_qubitKronOp,
      qubitKronOp_qubitKronOp, qubitKronOp_qubitKronOp]
    dsimp only
    have hmat :
        (fun _ : Fin 2 ↦
          (uGateSpecialMat (Real.pi / 2)).conjTranspose * qotpSingleDecMat false false *
            singlePauliMat .X * (qotpSingleMat false false * uGateSpecialMat (Real.pi / 2))) =
        fun _ : Fin 2 ↦ -pauliYMat := by
      funext _
      simpa only [mul_assoc, singlePauliMat_X] using uGateSpecialMat_pi_div_two_conj_X
    rw [hmat]
    ext x
    rw [qubitKronOp_ket_apply, qubitKronOp_ket_apply, Fin.prod_univ_two, Fin.prod_univ_two]
    cases x 0 <;> cases x 1 <;> simp

end Counterexamples

section ProjectiveNonCommutation

private lemma qotpSingleMat_mul_uGateSpecialMat_det_ne_zero (a b : Bool) (ϕ : ℝ) :
    (qotpSingleMat a b * uGateSpecialMat ϕ).det ≠ 0 := by
  rw [Matrix.det_mul, uGateSpecialMat_det]
  have hq : (qotpSingleMat a b).det ≠ 0 := by
    cases a <;> cases b <;> simp [qotpSingleMat_def, Matrix.det_fin_two]
  exact mul_ne_zero hq (Complex.exp_ne_zero _)

private lemma scalar_eq_one_or_neg_one_of_mul_eq_smul_mul
    {V M : Matrix (Fin 2) (Fin 2) ℂ} (hV : V.det ≠ 0) (hM : M.det ≠ 0) {c : ℂ}
    (h : V * M = c • (M * V)) : c = 1 ∨ c = -1 := by
  have hdet := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_smul, Fintype.card_fin, Matrix.det_mul,
    mul_comm M.det V.det] at hdet
  have hc2 : c ^ 2 = 1 := by
    apply mul_right_cancel₀ (mul_ne_zero hV hM)
    rw [one_mul]
    exact hdet.symm
  exact sq_eq_one_iff.mp hc2

private lemma singlePauli_comm_or_anticomm_qotpSingleMat (V : SinglePauli) (a b : Bool) :
    singlePauliMat V * qotpSingleMat a b = qotpSingleMat a b * singlePauliMat V ∨
      singlePauliMat V * qotpSingleMat a b = -(qotpSingleMat a b * singlePauliMat V) := by
  cases V <;> cases a <;> cases b <;>
    first
    | (left; ext i j; fin_cases i <;> fin_cases j <;>
        simp [qotpSingleMat_def, Matrix.mul_apply, Fin.sum_univ_two] <;> done)
    | (right; ext i j; fin_cases i <;> fin_cases j <;>
        simp [qotpSingleMat_def, Matrix.mul_apply, Fin.sum_univ_two])

private lemma pauliAttack_XZ_ne_pm_all_phase (V : SinglePauli) (hV : V = .X ∨ V = .Z)
    (a b : Bool) (ϕ : ℝ) :
    singlePauliMat V * (qotpSingleMat a b * uGateSpecialMat ϕ) ≠
      (qotpSingleMat a b * uGateSpecialMat ϕ) * singlePauliMat V ∧
    singlePauliMat V * (qotpSingleMat a b * uGateSpecialMat ϕ) ≠
      -((qotpSingleMat a b * uGateSpecialMat ϕ) * singlePauliMat V) := by
  have hU_ne_pos : singlePauliMat V * uGateSpecialMat ϕ ≠ uGateSpecialMat ϕ * singlePauliMat V := by
    rcases hV with rfl | rfl
    · intro h
      have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) h
      have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) h
      simp only [singlePauliMat_X, Matrix.mul_apply, Fin.sum_univ_two,
        pauliXMatC_zero_zero, pauliXMatC_zero_one, pauliXMatC_one_zero, pauliXMatC_one_one,
        uGateSpecialMat_apply_zero_zero, uGateSpecialMat_apply_zero_one,
        uGateSpecialMat_apply_one_zero, uGateSpecialMat_apply_one_one,
        zero_mul, one_mul, mul_zero, mul_one, zero_add, add_zero] at h00 h01
      have h1 : Complex.exp (Complex.I * (ϕ : ℂ)) = 1 := by
        apply mul_left_cancel₀ inv_sqrt_two_complex_ne_zero
        linear_combination h01
      have h2 : Complex.exp (Complex.I * (ϕ : ℂ)) = -1 := by
        apply mul_left_cancel₀ inv_sqrt_two_complex_ne_zero
        linear_combination h00
      rw [h1] at h2
      norm_num at h2
    · intro h
      have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) h
      simp only [singlePauliMat_Z, Matrix.mul_apply, Fin.sum_univ_two,
        pauliZMatC_zero_zero, pauliZMatC_zero_one, pauliZMatC_one_one,
        uGateSpecialMat_apply_zero_zero, uGateSpecialMat_apply_zero_one,
        uGateSpecialMat_apply_one_one,
        one_mul, zero_mul, mul_zero, mul_neg, mul_one, add_zero, neg_neg] at h01
      have hbad : (1 : ℂ) = -1 := by
        apply mul_left_cancel₀ inv_sqrt_two_complex_ne_zero
        linear_combination -h01
      norm_num at hbad
  have hU_ne_neg :
      singlePauliMat V * uGateSpecialMat ϕ ≠ -(uGateSpecialMat ϕ * singlePauliMat V) := by
    rcases hV with rfl | rfl
    · intro h
      have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) h
      have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 1) h
      simp only [singlePauliMat_X, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.neg_apply, pauliXMatC_zero_zero, pauliXMatC_zero_one, pauliXMatC_one_zero,
        pauliXMatC_one_one, uGateSpecialMat_apply_zero_zero, uGateSpecialMat_apply_zero_one,
        uGateSpecialMat_apply_one_zero, uGateSpecialMat_apply_one_one,
        zero_mul, one_mul, mul_zero, mul_one, zero_add, add_zero, neg_neg] at h00 h01
      have h1 : Complex.exp (Complex.I * (ϕ : ℂ)) = 1 := by
        apply mul_left_cancel₀ inv_sqrt_two_complex_ne_zero
        linear_combination h00
      have h2 : Complex.exp (Complex.I * (ϕ : ℂ)) = -1 := by
        apply mul_left_cancel₀ inv_sqrt_two_complex_ne_zero
        linear_combination h01
      rw [h1] at h2
      norm_num at h2
    · intro h
      have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) h
      simp only [singlePauliMat_Z, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.neg_apply, pauliZMatC_zero_zero, pauliZMatC_zero_one, pauliZMatC_one_zero,
        uGateSpecialMat_apply_zero_zero, uGateSpecialMat_apply_zero_one,
        uGateSpecialMat_apply_one_zero,
        one_mul, zero_mul, mul_zero, mul_one, add_zero] at h00
      have hbad : (1 : ℂ) = -1 := by
        apply mul_left_cancel₀ inv_sqrt_two_complex_ne_zero
        linear_combination h00
      norm_num at hbad
  rcases singlePauli_comm_or_anticomm_qotpSingleMat V a b with hpos | hneg
  · constructor
    · intro h
      rw [← mul_assoc, hpos, mul_assoc, mul_assoc] at h
      have h' := congrArg (qotpSingleDecMat a b * ·) h
      simp only [← mul_assoc, qotpSingleDecMat_mul_qotpSingleMat, one_mul] at h'
      exact hU_ne_pos h'
    · intro h
      rw [← mul_assoc, hpos, mul_assoc, mul_assoc, ← mul_neg] at h
      have h' := congrArg (qotpSingleDecMat a b * ·) h
      simp only [← mul_assoc, qotpSingleDecMat_mul_qotpSingleMat, one_mul] at h'
      exact hU_ne_neg h'
  · constructor
    · intro h
      rw [← mul_assoc, hneg, neg_mul, mul_assoc, mul_assoc] at h
      have h' := congrArg (fun M ↦ -(qotpSingleDecMat a b * M)) h
      simp only [mul_neg, neg_neg, ← mul_assoc, qotpSingleDecMat_mul_qotpSingleMat, one_mul] at h'
      exact hU_ne_neg h'
    · intro h
      rw [← mul_assoc, hneg, neg_mul, mul_assoc, mul_assoc] at h
      have h' := congrArg (fun M ↦ qotpSingleDecMat a b * (-M)) h
      simp only [neg_neg, ← mul_assoc, qotpSingleDecMat_mul_qotpSingleMat, one_mul] at h'
      exact hU_ne_pos h'

/-- **Projective Non-Commutation for $X$ and $Z$ at All Phases**
(Section 6, Theorem 2, lines 365–372):
for $V \in \{X, Z\}$, any QOTP key $(a, b)$, any phase $\phi \in \mathbb{R}$, and any scalar
$c \in \mathbb{C}$, $V\,(E_{(a,b)}\,U(\pi/2, \phi, 0)) \ne
c \cdot ((E_{(a,b)}\,U(\pi/2, \phi, 0))\,V)$. -/
theorem pauliAttack_XZ_ne_smul_all_phase (V : SinglePauli) (hV : V = .X ∨ V = .Z)
    (a b : Bool) (ϕ : ℝ) (c : ℂ) :
    singlePauliMat V * (qotpSingleMat a b * uGateSpecialMat ϕ) ≠
      c • ((qotpSingleMat a b * uGateSpecialMat ϕ) * singlePauliMat V) := by
  intro h
  have hVdet : (singlePauliMat V).det ≠ 0 := by
    rcases hV with rfl | rfl <;> simp
  have hpm := pauliAttack_XZ_ne_pm_all_phase V hV a b ϕ
  rcases scalar_eq_one_or_neg_one_of_mul_eq_smul_mul hVdet
      (qotpSingleMat_mul_uGateSpecialMat_det_ne_zero a b ϕ) h with rfl | rfl
  · rw [one_smul] at h; exact hpm.1 h
  · rw [neg_one_smul] at h; exact hpm.2 h

/-- **Sharp Repaired Single-Qubit Projective Non-Commutation**
(Section 6, Theorem 2, lines 365–372):
for every non-trivial single-qubit Pauli $V \ne I$, every QOTP key $(a, b)$, every valid phase
$\phi \in (0, 2\pi) \setminus \{\pi\}$, and every global scalar $c \in \mathbb{C}$,
$V\,(E_{(a,b)}\,U(\pi/2, \phi, 0)) \ne c \cdot ((E_{(a,b)}\,U(\pi/2, \phi, 0))\,V)$. -/
theorem pauliAttack_repaired_ne_smul_of_ne_pi (V : SinglePauli) (hV : V ≠ .I)
    (a b : Bool) {ϕ : ℝ} (hϕ : IsValidPhase ϕ) (hne_pi : ϕ ≠ Real.pi) (c : ℂ) :
    singlePauliMat V * (qotpSingleMat a b * uGateSpecialMat ϕ) ≠
      c • ((qotpSingleMat a b * uGateSpecialMat ϕ) * singlePauliMat V) := by
  cases V
  · exact (hV rfl).elim
  · exact pauliAttack_XZ_ne_smul_all_phase .X (Or.inl rfl) a b ϕ c
  · exact pauliAttack_XZ_ne_smul_all_phase .Z (Or.inr rfl) a b ϕ c
  · intro h
    have hY_pos : pauliYMat * uGateSpecialMat ϕ ≠ uGateSpecialMat ϕ * pauliYMat :=
      singlePauli_mul_uGateSpecialMat_ne .Y (by decide) hϕ
    have hY_neg : pauliYMat * uGateSpecialMat ϕ ≠ -(uGateSpecialMat ϕ * pauliYMat) := by
      intro hneg
      have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0) hneg
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.neg_apply,
        pauliYMat_apply_zero_zero, pauliYMat_apply_zero_one, pauliYMat_apply_one_zero,
        uGateSpecialMat_apply_zero_zero, uGateSpecialMat_apply_zero_one,
        uGateSpecialMat_apply_one_zero, zero_mul, mul_zero, zero_add] at h00
      have hI : -Complex.I * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ≠ 0 :=
        mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) inv_sqrt_two_complex_ne_zero
      have h1 : Complex.exp (Complex.I * (ϕ : ℂ)) = -1 := by
        apply mul_left_cancel₀ hI
        linear_combination h00
      exact exp_I_mul_ne_neg_one_of_isValidPhase hϕ hne_pi h1
    have hpm :
        pauliYMat * (qotpSingleMat a b * uGateSpecialMat ϕ) ≠
          (qotpSingleMat a b * uGateSpecialMat ϕ) * pauliYMat ∧
        pauliYMat * (qotpSingleMat a b * uGateSpecialMat ϕ) ≠
          -((qotpSingleMat a b * uGateSpecialMat ϕ) * pauliYMat) := by
      rcases singlePauli_comm_or_anticomm_qotpSingleMat .Y a b with hpos | hneg
      · simp only [singlePauliMat_Y] at hpos
        constructor
        · intro heq
          rw [← mul_assoc, hpos, mul_assoc, mul_assoc] at heq
          have h' := congrArg (qotpSingleDecMat a b * ·) heq
          simp only [← mul_assoc, qotpSingleDecMat_mul_qotpSingleMat, one_mul] at h'
          exact hY_pos h'
        · intro heq
          rw [← mul_assoc, hpos, mul_assoc, mul_assoc, ← mul_neg] at heq
          have h' := congrArg (qotpSingleDecMat a b * ·) heq
          simp only [← mul_assoc, qotpSingleDecMat_mul_qotpSingleMat, one_mul] at h'
          exact hY_neg h'
      · simp only [singlePauliMat_Y] at hneg
        constructor
        · intro heq
          rw [← mul_assoc, hneg, neg_mul, mul_assoc, mul_assoc] at heq
          have h' := congrArg (fun M ↦ -(qotpSingleDecMat a b * M)) heq
          simp only [mul_neg, neg_neg, ← mul_assoc, qotpSingleDecMat_mul_qotpSingleMat,
            one_mul] at h'
          exact hY_neg h'
        · intro heq
          rw [← mul_assoc, hneg, neg_mul, mul_assoc, mul_assoc] at heq
          have h' := congrArg (fun M ↦ qotpSingleDecMat a b * (-M)) heq
          simp only [neg_neg, ← mul_assoc, qotpSingleDecMat_mul_qotpSingleMat, one_mul] at h'
          exact hY_pos h'
    have hVdet : (singlePauliMat .Y).det ≠ 0 := by simp
    rcases scalar_eq_one_or_neg_one_of_mul_eq_smul_mul hVdet
        (qotpSingleMat_mul_uGateSpecialMat_det_ne_zero a b ϕ) h with rfl | rfl
    · rw [one_smul] at h; exact hpm.1 h
    · rw [neg_one_smul] at h; exact hpm.2 h

private lemma exists_entry_ne_zero_of_mem_unitaryGroup {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hM : M ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    ∃ u v : Bool, M (finTwoEquiv.symm u) (finTwoEquiv.symm v) ≠ 0 := by
  by_contra hall
  push Not at hall
  have hzero : M = 0 := by
    ext i j
    have hi := hall (finTwoEquiv i) (finTwoEquiv j)
    simpa using hi
  have h1 := Matrix.mem_unitaryGroup_iff.mp hM
  rw [hzero, zero_mul] at h1
  exact zero_ne_one (congrArg (fun N : Matrix (Fin 2) (Fin 2) ℂ ↦ N 0 0) h1)

/-- **Sharp Repaired Multi-Qubit Projective Operator Non-Commutation**
(Section 6, Theorem 2, lines 365–372):
for every non-trivial $m$-qubit Pauli string $p : \mathrm{PauliString}(\mathrm{Fin}\,m)$
(having at least one non-identity coordinate $p_r \ne I$), every QOTP key $T_i$, every valid phase
$\phi \in (0, 2\pi) \setminus \{\pi\}$, and every global scalar $c \in \mathbb{C}$,
$\mathrm{pauliStringOp}(p) \circ \mathrm{qibsSignOp}(T_i, \phi) \ne
c \cdot (\mathrm{qibsSignOp}(T_i, \phi) \circ \mathrm{pauliStringOp}(p))$. -/
theorem pauliStringAttack_operator_ne_smul_of_ne_pi {m : ℕ} (p : PauliString (Fin m))
    (hp : ∃ r, p r ≠ .I) (T_i : QOTPKey m) {ϕ : ℝ} (hϕ : IsValidPhase ϕ) (hne_pi : ϕ ≠ Real.pi)
    (c : ℂ) :
    (pauliStringOp p).comp (qibsSignOp T_i ϕ) ≠
      c • ((qibsSignOp T_i ϕ).comp (pauliStringOp p)) := by
  classical
  intro hEq
  rw [pauliStringOp_def, qibsSignOp_eq_qubitKronOp, qubitKronOp_comp, qubitKronOp_comp] at hEq
  let M : Fin m → Matrix (Fin 2) (Fin 2) ℂ :=
    fun j ↦ qotpSingleMat (T_i j).1 (T_i j).2 * uGateSpecialMat ϕ
  let A : Fin m → Matrix (Fin 2) (Fin 2) ℂ := fun j ↦ singlePauliMat (p j) * M j
  let B : Fin m → Matrix (Fin 2) (Fin 2) ℂ := fun j ↦ M j * singlePauliMat (p j)
  change qubitKronOp A = c • qubitKronOp B at hEq
  have hM_unit : ∀ j, M j ∈ Matrix.unitaryGroup (Fin 2) ℂ := fun j ↦
    Submonoid.mul_mem _ (qotpSingleMat_mem_unitaryGroup _ _) (uGateSpecialMat_mem_unitaryGroup ϕ)
  have hA_unit : ∀ j, A j ∈ Matrix.unitaryGroup (Fin 2) ℂ := fun j ↦
    Submonoid.mul_mem _ (singlePauliMat_mem_unitaryGroup _) (hM_unit j)
  have hB_unit : ∀ j, B j ∈ Matrix.unitaryGroup (Fin 2) ℂ := fun j ↦
    Submonoid.mul_mem _ (hM_unit j) (singlePauliMat_mem_unitaryGroup _)
  have hc_ne : c ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hEq
    have hnorm := norm_qubitKronOp_of_mem_unitaryGroup hA_unit (ket default)
    rw [hEq, LinearMap.zero_apply, norm_zero, norm_ket] at hnorm
    norm_num at hnorm
  have hex : ∀ j, ∃ uv : Bool × Bool,
      B j (finTwoEquiv.symm uv.1) (finTwoEquiv.symm uv.2) ≠ 0 := fun j ↦ by
    rcases exists_entry_ne_zero_of_mem_unitaryGroup (hB_unit j) with ⟨u, v, huv⟩
    exact ⟨(u, v), huv⟩
  let u : Fin m → Bool := fun j ↦ (Classical.choose (hex j)).1
  let v : Fin m → Bool := fun j ↦ (Classical.choose (hex j)).2
  have huv : ∀ j, B j (finTwoEquiv.symm (u j)) (finTwoEquiv.symm (v j)) ≠ 0 :=
    fun j ↦ Classical.choose_spec (hex j)
  rcases hp with ⟨r, hr⟩
  let PA : ℂ := ∏ j ∈ Finset.univ.erase r, A j (finTwoEquiv.symm (u j)) (finTwoEquiv.symm (v j))
  let PB : ℂ := ∏ j ∈ Finset.univ.erase r, B j (finTwoEquiv.symm (u j)) (finTwoEquiv.symm (v j))
  have hPB_ne : PB ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ huv j
  have hentry : ∀ a b : Fin 2, A r a b * PA = c * (B r a b * PB) := by
    intro a b
    let x : Fin m → Bool := Function.update u r (finTwoEquiv a)
    let y : Fin m → Bool := Function.update v r (finTwoEquiv b)
    have hxy := congrArg (fun T : QubitSpace m →ₗ[ℂ] QubitSpace m ↦ (T (ket y)).ofLp x) hEq
    simp only [LinearMap.smul_apply, PiLp.smul_apply, smul_eq_mul, qubitKronOp_ket_apply] at hxy
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)] at hxy
    have hAx : (∏ j ∈ Finset.univ.erase r,
        A j (finTwoEquiv.symm (x j)) (finTwoEquiv.symm (y j))) = PA := by
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hne : j ≠ r := Finset.ne_of_mem_erase hj
      simp [x, y, hne]
    have hBx : (∏ j ∈ Finset.univ.erase r,
        B j (finTwoEquiv.symm (x j)) (finTwoEquiv.symm (y j))) = PB := by
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hne : j ≠ r := Finset.ne_of_mem_erase hj
      simp [x, y, hne]
    have hxr : finTwoEquiv.symm (x r) = a := by simp [x]
    have hyr : finTwoEquiv.symm (y r) = b := by simp [y]
    rw [hAx, hBx, hxr, hyr] at hxy
    exact hxy
  have hPA_ne : PA ≠ 0 := by
    intro h0
    have htest := hentry (finTwoEquiv.symm (u r)) (finTwoEquiv.symm (v r))
    rw [h0, mul_zero] at htest
    exact mul_ne_zero hc_ne (mul_ne_zero (huv r) hPB_ne) htest.symm
  have hmat : A r = (c * PB * PA⁻¹) • B r := by
    ext a b
    simp only [Matrix.smul_apply, smul_eq_mul]
    have hmul : A r a b * PA = (c * PB * PA⁻¹ * B r a b) * PA := by
      rw [hentry a b]
      have hinv : PA⁻¹ * PA = 1 := inv_mul_cancel₀ hPA_ne
      calc
        c * (B r a b * PB) = c * PB * B r a b * 1 := by ring
        _ = c * PB * B r a b * (PA⁻¹ * PA) := by rw [hinv]
        _ = c * PB * PA⁻¹ * B r a b * PA := by ring
    exact mul_right_cancel₀ hPA_ne hmul
  exact pauliAttack_repaired_ne_smul_of_ne_pi (p r) hr (T_i r).1 (T_i r).2 hϕ hne_pi
    (c * PB * PA⁻¹) hmat

end ProjectiveNonCommutation

section ComputationalBasisRejection

variable {m : ℕ}

private lemma qubitKronOp_ket_ne_self_of_offDiag_ne_zero (M : Fin m → Matrix (Fin 2) (Fin 2) ℂ)
    (x : Fin m → Bool) (r : Fin m)
    (hoff : M r (finTwoEquiv.symm (!x r)) (finTwoEquiv.symm (x r)) ≠ 0) :
    qubitKronOp M (ket x) ≠ ket x := by
  intro hEq
  have hx := congrArg (fun ψ : QubitSpace m ↦ ψ.ofLp x) hEq
  rw [qubitKronOp_ket_apply, ket_apply] at hx
  simp only [↓reduceIte] at hx
  have hdiag_ne : ∀ i : Fin m, M i (finTwoEquiv.symm (x i)) (finTwoEquiv.symm (x i)) ≠ 0 := by
    have hprod_ne :
        (∏ i : Fin m, M i (finTwoEquiv.symm (x i)) (finTwoEquiv.symm (x i))) ≠ 0 := by
      rw [hx]
      exact one_ne_zero
    exact fun i ↦ (Finset.prod_ne_zero_iff.mp hprod_ne) i (Finset.mem_univ i)
  have hflip := congrArg (fun ψ : QubitSpace m ↦ ψ.ofLp (bitFlip r x)) hEq
  rw [qubitKronOp_ket_apply, ket_apply,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r), bitFlip_same] at hflip
  simp only [bitFlip_ne_self r x, ↓reduceIte] at hflip
  have hrest :
      (∏ i ∈ Finset.univ.erase r,
        M i (finTwoEquiv.symm (bitFlip r x i)) (finTwoEquiv.symm (x i))) =
      (∏ i ∈ Finset.univ.erase r,
        M i (finTwoEquiv.symm (x i)) (finTwoEquiv.symm (x i))) := by
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [bitFlip_ne x (Finset.ne_of_mem_erase hi)]
  rw [hrest] at hflip
  have hrest_ne :
      (∏ i ∈ Finset.univ.erase r,
        M i (finTwoEquiv.symm (x i)) (finTwoEquiv.symm (x i))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ hdiag_ne i
  exact mul_ne_zero hoff hrest_ne hflip

private lemma qibs_pauliStringAttack_ket_rejected_of_offDiag_ne_zero (keys : QIBSKeys m)
    (p : PauliString (Fin m)) (x : Fin m → Bool) (r : Fin m)
    (hoff :
      (singlePauliMat (p r) *
        ((uGateSpecialMat keys.ϕ).conjTranspose *
          qotpSingleDecMat (keys.signerKey r).1 (keys.signerKey r).2) *
        singlePauliMat (p r) *
        (qotpSingleMat (keys.signerKey r).1 (keys.signerKey r).2 *
          uGateSpecialMat keys.ϕ))
        (finTwoEquiv.symm (!x r)) (finTwoEquiv.symm (x r)) ≠ 0) :
    ¬ qibsVerify keys
      ⟨pauliStringOp p (ket x),
       pauliStringOp p (qibsSignState keys.signerKey keys.ϕ (ket x)),
       encodeIdentity keys.idBits⟩ := by
  rw [qibsVerify_iff]
  rintro ⟨_, hrec⟩
  have hrec' := congrArg (pauliStringOp p) hrec
  rw [pauliStringOp_pauliStringOp] at hrec'
  rw [pauliStringOp_def, skgRecoverMessage_eq_qubitKronOp, qibsSignState_eq_qubitKronOp,
    qubitKronOp_qubitKronOp, qubitKronOp_qubitKronOp, qubitKronOp_qubitKronOp] at hrec'
  refine qubitKronOp_ket_ne_self_of_offDiag_ne_zero _ x r ?_ hrec'
  simpa only [mul_assoc] using hoff

/-- **General Multi-Qubit Pauli-String Rejection (Pauli-$Z$ Coordinate)**
(Section 6, Theorem 2, lines 365–372):
for any `keys`, any Pauli string `p : PauliString (Fin m)` with $p_r = Z$ at some qubit $r$, and
any computational basis message $|x\rangle$, the forged triple
$(P|x\rangle, P|S\rangle, |ID_i\rangle)$ is rejected by `qibsVerify keys` for EVERY phase
$\phi \in \mathbb{R}$. -/
theorem qibs_pauliStringAttack_ket_rejected_of_hasZ (keys : QIBSKeys m)
    (p : PauliString (Fin m)) (r : Fin m) (hr : p r = .Z) (x : Fin m → Bool) :
    ¬ qibsVerify keys
      ⟨pauliStringOp p (ket x),
       pauliStringOp p (qibsSignState keys.signerKey keys.ϕ (ket x)),
       encodeIdentity keys.idBits⟩ := by
  refine qibs_pauliStringAttack_ket_rejected_of_offDiag_ne_zero keys p x r ?_
  rw [hr, singlePauliMat_Z]
  have hexp := exp_neg_I_mul_mul_exp_I_mul keys.ϕ
  have hval :
      (bitSpin (keys.signerKey r).2 : ℂ) * (bitSpin (x r) : ℂ) *
        (pauliZMatC *
              ((uGateSpecialMat keys.ϕ).conjTranspose *
                qotpSingleDecMat (keys.signerKey r).1 (keys.signerKey r).2) *
            pauliZMatC *
          (qotpSingleMat (keys.signerKey r).1 (keys.signerKey r).2 *
            uGateSpecialMat keys.ϕ))
          (finTwoEquiv.symm (!(x r))) (finTwoEquiv.symm (x r)) = 1 := by
    cases (keys.signerKey r).1 <;> cases (keys.signerKey r).2 <;> cases (x r) <;>
      simp [qotpSingleDecMat_def, qotpSingleMat_def, Matrix.mul_apply, Fin.sum_univ_two,
        star_exp_I_mul] <;>
    linear_combination (norm := ring)
      inv_sqrt_two_mul_self_mul_two +
        (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * hexp
  intro hzero
  rw [hzero, mul_zero] at hval
  exact zero_ne_one hval

/-- **General Multi-Qubit Pauli-String Rejection (Pauli-$Y$ Coordinate, $\phi \ne \pi$)**
(Section 6, Theorem 2, lines 365–372):
for any `keys` with valid phase $\phi \in (0, 2\pi) \setminus \{\pi\}$, any Pauli string
`p : PauliString (Fin m)` with $p_r = Y$ at some qubit $r$, and any computational basis message
$|x\rangle$, the forged triple $(P|x\rangle, P|S\rangle, |ID_i\rangle)$ is rejected by
`qibsVerify keys`. -/
theorem qibs_pauliStringAttack_ket_rejected_of_hasY_ne_pi (keys : QIBSKeys m)
    (hϕ : IsValidPhase keys.ϕ) (hne_pi : keys.ϕ ≠ Real.pi)
    (p : PauliString (Fin m)) (r : Fin m) (hr : p r = .Y) (x : Fin m → Bool) :
    ¬ qibsVerify keys
      ⟨pauliStringOp p (ket x),
       pauliStringOp p (qibsSignState keys.signerKey keys.ϕ (ket x)),
       encodeIdentity keys.idBits⟩ := by
  refine qibs_pauliStringAttack_ket_rejected_of_offDiag_ne_zero keys p x r ?_
  rw [hr, singlePauliMat_Y]
  have him :
      bitSpin (keys.signerKey r).1 * bitSpin (keys.signerKey r).2 *
        ((pauliYMat *
              ((uGateSpecialMat keys.ϕ).conjTranspose *
                qotpSingleDecMat (keys.signerKey r).1 (keys.signerKey r).2) *
            pauliYMat *
          (qotpSingleMat (keys.signerKey r).1 (keys.signerKey r).2 *
            uGateSpecialMat keys.ϕ))
          (finTwoEquiv.symm (!(x r))) (finTwoEquiv.symm (x r))).im =
      Real.sin keys.ϕ := by
    cases (keys.signerKey r).1 <;> cases (keys.signerKey r).2 <;> cases (x r) <;>
      simp [qotpSingleDecMat_def, qotpSingleMat_def, Matrix.mul_apply, Fin.sum_univ_two,
        star_exp_I_mul, exp_I_mul_im, exp_neg_I_mul_im] <;>
    linear_combination (norm := ring) (1 / 2 * Real.sin keys.ϕ) * sq_sqrt_two
  intro hzero
  rw [hzero, Complex.zero_im, mul_zero] at him
  exact sin_ne_zero_of_isValidPhase_of_ne_pi hϕ hne_pi him.symm

/-- **General Multi-Qubit Pauli-String Rejection (Pauli-$X$ Coordinate, $\cos\phi \ne 0$)**
(Section 6, Theorem 2, lines 365–372):
for any `keys` with $\cos\phi \ne 0$, any Pauli string `p : PauliString (Fin m)` with $p_r = X$
at some qubit $r$, and any computational basis message $|x\rangle$, the forged triple
$(P|x\rangle, P|S\rangle, |ID_i\rangle)$ is rejected by `qibsVerify keys`. -/
theorem qibs_pauliStringAttack_ket_rejected_of_hasX_cos_ne_zero (keys : QIBSKeys m)
    (hcos : Real.cos keys.ϕ ≠ 0) (p : PauliString (Fin m)) (r : Fin m) (hr : p r = .X)
    (x : Fin m → Bool) :
    ¬ qibsVerify keys
      ⟨pauliStringOp p (ket x),
       pauliStringOp p (qibsSignState keys.signerKey keys.ϕ (ket x)),
       encodeIdentity keys.idBits⟩ := by
  refine qibs_pauliStringAttack_ket_rejected_of_offDiag_ne_zero keys p x r ?_
  rw [hr, singlePauliMat_X]
  have hre :
      bitSpin (keys.signerKey r).1 * bitSpin (x r) *
        ((pauliXMatC *
              ((uGateSpecialMat keys.ϕ).conjTranspose *
                qotpSingleDecMat (keys.signerKey r).1 (keys.signerKey r).2) *
            pauliXMatC *
          (qotpSingleMat (keys.signerKey r).1 (keys.signerKey r).2 *
            uGateSpecialMat keys.ϕ))
          (finTwoEquiv.symm (!(x r))) (finTwoEquiv.symm (x r))).re =
      Real.cos keys.ϕ := by
    cases (keys.signerKey r).1 <;> cases (keys.signerKey r).2 <;> cases (x r) <;>
      simp [qotpSingleDecMat_def, qotpSingleMat_def, Matrix.mul_apply, Fin.sum_univ_two,
        star_exp_I_mul, exp_I_mul_re, exp_neg_I_mul_re] <;>
    linear_combination (norm := ring) (1 / 2 * Real.cos keys.ϕ) * sq_sqrt_two
  intro hzero
  rw [hzero, Complex.zero_re, mul_zero] at hre
  exact hcos hre.symm

/-- **Homogeneous Multi-Qubit Pauli-$Z$ Attack Rejection**
(Section 6, Theorem 2, lines 365–372):
for $m \ge 1$, applying $Z^{\otimes m}$ to $|x\rangle$ and its signature yields a triple rejected
by `qibsVerify keys` for every phase $\phi \in \mathbb{R}$. -/
theorem qibs_pauliZAttack_ket_rejected [NeZero m] (keys : QIBSKeys m) (x : Fin m → Bool) :
    ¬ qibsVerify keys
      ⟨pauliStringOp (constPauliString .Z) (ket x),
       pauliStringOp (constPauliString .Z) (qibsSignState keys.signerKey keys.ϕ (ket x)),
       encodeIdentity keys.idBits⟩ :=
  qibs_pauliStringAttack_ket_rejected_of_hasZ keys (constPauliString .Z) 0 rfl x

/-- **Homogeneous Multi-Qubit Pauli-$Y$ Attack Rejection ($\phi \ne \pi$)**
(Section 6, Theorem 2, lines 365–372):
for $m \ge 1$ and $\phi \in (0, 2\pi) \setminus \{\pi\}$, applying $Y^{\otimes m}$ to $|x\rangle$
and its signature yields a triple rejected by `qibsVerify keys`. -/
theorem qibs_pauliYAttack_ket_rejected_of_ne_pi [NeZero m] (keys : QIBSKeys m)
    (hϕ : IsValidPhase keys.ϕ) (hne_pi : keys.ϕ ≠ Real.pi) (x : Fin m → Bool) :
    ¬ qibsVerify keys
      ⟨pauliStringOp (constPauliString .Y) (ket x),
       pauliStringOp (constPauliString .Y) (qibsSignState keys.signerKey keys.ϕ (ket x)),
       encodeIdentity keys.idBits⟩ :=
  qibs_pauliStringAttack_ket_rejected_of_hasY_ne_pi keys hϕ hne_pi (constPauliString .Y) 0 rfl x

/-- **Homogeneous Multi-Qubit Pauli-$X$ Attack Rejection ($\cos\phi \ne 0$)**
(Section 6, Theorem 2, lines 365–372):
for $m \ge 1$ and $\cos\phi \ne 0$, applying $X^{\otimes m}$ to $|x\rangle$ and its signature
yields a triple rejected by `qibsVerify keys`. -/
theorem qibs_pauliXAttack_ket_rejected_of_cos_ne_zero [NeZero m] (keys : QIBSKeys m)
    (hcos : Real.cos keys.ϕ ≠ 0) (x : Fin m → Bool) :
    ¬ qibsVerify keys
      ⟨pauliStringOp (constPauliString .X) (ket x),
       pauliStringOp (constPauliString .X) (qibsSignState keys.signerKey keys.ϕ (ket x)),
       encodeIdentity keys.idBits⟩ :=
  qibs_pauliStringAttack_ket_rejected_of_hasX_cos_ne_zero keys hcos (constPauliString .X) 0 rfl x

end ComputationalBasisRejection

end Papers.arxiv_2403_18247

end
