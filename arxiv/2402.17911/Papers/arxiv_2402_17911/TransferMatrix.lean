module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hong-Ye Hu, Andi Gu, Swarnadeep Majumder,
   Hang Ren, Yipei Zhang, Derek S. Wang, Yi-Zhuang You, Zlatko Minev, Susanne F. Yelin, Alireza
   Seif, "Demonstration of Robust and Efficient Quantum Property Learning with Shallow Shadows",
   arXiv:2402.17911 (v2), https://arxiv.org/abs/2402.17911, DOI:
   https://doi.org/10.1038/s41467-025-57349-w. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_17911.PauliChannel
public import PaperLib.InformationTheory.UnitaryDesign.HaarTwirl
public import PaperLib.LinearAlgebra.Matrix.Kronecker

import Mathlib.Data.Matrix.PEquiv
import TauCeti.RepresentationTheory.Compact.Averaging
import TauCeti.Topology.Instances.Matrix

/-!
# Two-Replica Haar Twirling, Pauli Transfer Matrices, and Tensor-Network Contraction

Formalizes the two-replica Schur-Weyl unitary commutant, Weingarten Haar twirling, single- and
two-qubit `{I, S}`, Pauli, and particle-hole transfer matrices, twirled two-qubit Pauli-Lindblad
noise reduction, CNOT Pauli transfer matrices, $|0\rangle\langle 0|$ contractions, and three-MPS
contraction under standard Lean axioms for `arXiv:2402.17911v2`.

## Main declarations
- `twoReplicaEquiv`, `swapTwoReplica`, `commute_forall_unitaryGroup_two_iff`,
  `haarTensorTwirl_two_eq`, `haarTensorTwirl_two_pauliStringOp`, `singleQubitTwirlTransfer`,
  `haarTensorTwirl_two_singleQubit_pauli`.
- `nQubitISBasis`, `twoQubitISBasis`, `twoQubitISTransfer`, `haarTensorTwirl_two_twoQubitISBasis`,
  `haarTensorTwirl_two_pauliStringOp_two`, `twoQubit_nonid_support_counts`,
  `trace_zeroKetProj_twoReplica_nQubitISBasis_sum`.
- `cnotMat`, `cnotPauliPerm`, `cnotTransfer`, `twirledTwoQubitNoise_apply`,
  `trace_zeroProj_twoReplica_pauliStringOp`, `PauliMPS`, `mps_triple_contraction_eq_pauli_sum`.

## Source correspondence
- Section 3.2 (`\label{sec:noise}`, `main.tex:272, 278, 293, 299-300`, Fig. 1(c), Algorithm 1):
  `twirledTwoQubitNoise`, `twirledTwoQubitNoise_apply`, `twirledTwoQubitNoise_col_sum`,
  `PauliMPS`, `pauliMPS_bondOne_representations`, `mps_triple_contraction_eq_pauli_sum`.
- Appendix C.1 (`\label{app:tensor-network}`, `main.tex:645-695`):
  `commute_forall_unitaryGroup_two_iff`, `haarTensorTwirl_two_eq`,
  `haarTensorTwirl_two_pauliStringOp`, `twoQubitISBasis`, `twoQubitISTransfer`
  (`main.tex:680-685`), `haarTensorTwirl_two_twoQubitISBasis`,
  `trace_zeroKetProj_twoReplica_nQubitISBasis_sum`.
- Appendix C.2 (`\label{app:tensor-network}`, `main.tex:697-724`): `singleQubitTwirlTransfer`
  (`main.tex:702-709`), `haarTensorTwirl_two_singleQubit_pauli`, `cnotPauliPerm`, `cnotTransfer`
  (`main.tex:711-715`), `cnotMat_kronecker_conj_pauliStringOp`,
  `trace_zeroProj_twoReplica_pauliStringOp` (`main.tex:720-723`).
- Appendix D (`\label{app:optimal-depth}`, `main.tex:777-786`):
  `haarTensorTwirl_two_pauliStringOp_two`, `twoQubit_nonid_support_counts`.

## Formalization notes
None.
-/

public section
noncomputable section

namespace Papers.arxiv_2402_17911

open MeasureTheory
open scoped Kronecker Matrix Matrix.Norms.L2Operator

/-! ### 1. Two-replica Schur-Weyl unitary commutant and Weingarten Haar twirl -/

/-- Canonical equivalence `(Fin 2 → d) ≃ d × d` identifying `f` with `(f 0, f 1)`. -/
def twoReplicaEquiv (d : Type*) : (Fin 2 → d) ≃ (d × d) where
  toFun f := (f 0, f 1)
  invFun p i := if i = 0 then p.1 else p.2
  left_inv f := by ext i; fin_cases i <;> rfl
  right_inv p := by cases p; rfl
@[simp] lemma twoReplicaEquiv_apply (d : Type*) (f : Fin 2 → d) :
    twoReplicaEquiv d f = (f 0, f 1) := by rfl
@[simp] lemma twoReplicaEquiv_symm_apply_zero (d : Type*) (p : d × d) :
    (twoReplicaEquiv d).symm p 0 = p.1 := by rfl
@[simp] lemma twoReplicaEquiv_symm_apply_one (d : Type*) (p : d × d) :
    (twoReplicaEquiv d).symm p 1 = p.2 := by rfl

/-- Two-replica swap operator on `Fin 2 → d`, transported from `Matrix.kroneckerComm ℂ d d`. -/
def swapTwoReplica (d : Type*) [DecidableEq d] : Matrix (Fin 2 → d) (Fin 2 → d) ℂ :=
  (Matrix.kroneckerComm ℂ d d).submatrix (twoReplicaEquiv d) (twoReplicaEquiv d)
theorem swapTwoReplica_def (d : Type*) [DecidableEq d] : swapTwoReplica d =
    (Matrix.kroneckerComm ℂ d d).submatrix (twoReplicaEquiv d) (twoReplicaEquiv d) := by rfl
@[simp] theorem swapTwoReplica_apply (d : Type*) [DecidableEq d] (f g : Fin 2 → d) :
    swapTwoReplica d f g = if f 1 = g 0 ∧ f 0 = g 1 then 1 else 0 := by
  simp [swapTwoReplica_def, Matrix.kroneckerComm_apply, Prod.ext_iff]
@[simp] theorem swapTwoReplica_mul_self (d : Type*) [Fintype d] [DecidableEq d] :
    swapTwoReplica d * swapTwoReplica d = 1 := by
  rw [swapTwoReplica_def, Matrix.submatrix_mul_equiv, Matrix.kroneckerComm_mul_self_swap,
    Matrix.submatrix_one_equiv]
@[simp] theorem swapTwoReplica_conjTranspose (d : Type*) [DecidableEq d] :
    (swapTwoReplica d)ᴴ = swapTwoReplica d := by
  rw [swapTwoReplica_def, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_kroneckerComm]
private lemma piKronecker_two_eq_submatrix {d : Type*} (A B : Matrix d d ℂ) :
    Matrix.piKronecker ![A, B] = (A ⊗ₖ B).submatrix (twoReplicaEquiv d) (twoReplicaEquiv d) := by
  ext f g; simp [Matrix.piKronecker_apply, Fin.prod_univ_two]

/-- Any symmetric two-replica Kronecker square `A^{\otimes 2}` commutes with `swapTwoReplica d`. -/
theorem piKronecker_mul_swapTwoReplica (d : Type*) [Fintype d] [DecidableEq d] (A : Matrix d d ℂ) :
    Matrix.piKronecker (fun _ : Fin 2 ↦ A) * swapTwoReplica d =
      swapTwoReplica d * Matrix.piKronecker (fun _ : Fin 2 ↦ A) := by
  rw [show (fun _ : Fin 2 ↦ A) = ![A, A] by ext i; fin_cases i <;> rfl,
    piKronecker_two_eq_submatrix, swapTwoReplica_def, Matrix.submatrix_mul_equiv,
    Matrix.submatrix_mul_equiv, Matrix.mul_kroneckerComm, Matrix.kroneckerComm_mul]
  ext f g; simp [mul_comm]

/-- Trace identity $\mathrm{Tr}((A \otimes B) S) = \mathrm{Tr}(A B)$ on `Fin 2 → d`. -/
theorem trace_piKronecker_two_mul_swapTwoReplica (d : Type*) [Fintype d] [DecidableEq d]
    (A B : Matrix d d ℂ) :
    (Matrix.piKronecker ![A, B] * swapTwoReplica d).trace = (A * B).trace := by
  let M : Matrix (d × d) (d × d) ℂ := (A ⊗ₖ B).submatrix id (Equiv.prodComm d d)
  have hM : Matrix.piKronecker ![A, B] * swapTwoReplica d =
      M.submatrix (twoReplicaEquiv d) (twoReplicaEquiv d) := by
    rw [piKronecker_two_eq_submatrix, swapTwoReplica_def, Matrix.submatrix_mul_equiv,
      Matrix.mul_kroneckerComm]
  rw [hM]; simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
  rw [Equiv.sum_comp (twoReplicaEquiv d) (fun p ↦ M p p), Fintype.sum_prod_type]
  simp [M, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply]
@[simp] theorem trace_swapTwoReplica (d : Type*) [Fintype d] [DecidableEq d] :
    (swapTwoReplica d).trace = (Fintype.card d : ℂ) := by
  have h1 : Matrix.piKronecker ![(1 : Matrix d d ℂ), 1] = 1 := by
    rw [show ![(1 : Matrix d d ℂ), 1] = fun _ ↦ 1 by ext i; fin_cases i <;> rfl,
      Matrix.piKronecker_one]
  rw [← Matrix.one_mul (swapTwoReplica d), ← h1, trace_piKronecker_two_mul_swapTwoReplica,
    Matrix.one_mul, Matrix.trace_one]

private lemma iDiag_mem_unitaryGroup {d : Type*} [Fintype d] [DecidableEq d] (p : d) :
    (Matrix.diagonal fun x : d ↦ if x = p then Complex.I else 1) ∈ Matrix.unitaryGroup d ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal]; ext x y; by_cases hxy : x = y
  · subst hxy; simp only [Pi.star_apply, Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
    split_ifs <;> simp
  · simp [Matrix.diagonal_apply_ne _ hxy, Matrix.one_apply_ne hxy]
private lemma I_pow_inj {m n : ℕ} (hm : m ≤ 2) (hn : n ≤ 2)
    (h : (Complex.I : ℂ) ^ m = Complex.I ^ n) : m = n := by
  interval_cases m <;> interval_cases n <;> try rfl
  all_goals exfalso; revert h; norm_num [pow_two, Complex.ext_iff]
private lemma permMat_mem_unitaryGroup {d : Type*} [Fintype d] [DecidableEq d] (σ : Equiv.Perm d) :
    (σ.toPEquiv.toMatrix : Matrix d d ℂ) ∈ Matrix.unitaryGroup d ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have hstar : star (σ.toPEquiv.toMatrix : Matrix d d ℂ) = σ.symm.toPEquiv.toMatrix := by
    rw [Matrix.star_eq_conjTranspose, Equiv.toPEquiv_symm, PEquiv.toMatrix_symm]
    ext a b; simp [PEquiv.toMatrix_apply]
  rw [hstar, ← PEquiv.toMatrix_trans, ← Equiv.toPEquiv_trans, Equiv.self_trans_symm,
    Equiv.toPEquiv_refl, PEquiv.toMatrix_refl]
private lemma involPermMat_sq_and_ct {d : Type*} [Fintype d] [DecidableEq d] (σ : Equiv.Perm d)
    (hσ : ∀ x, σ (σ x) = x) :
    (σ.toPEquiv.toMatrix : Matrix d d ℂ) * σ.toPEquiv.toMatrix = 1 ∧
    (σ.toPEquiv.toMatrix : Matrix d d ℂ)ᴴ = σ.toPEquiv.toMatrix := by
  have htr : σ.trans σ = Equiv.refl d := Equiv.ext hσ
  refine ⟨by rw [← PEquiv.toMatrix_trans, ← Equiv.toPEquiv_trans, htr, Equiv.toPEquiv_refl,
      PEquiv.toMatrix_refl], ?_⟩
  ext x y; simp only [Matrix.conjTranspose_apply, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
    Option.mem_def, Option.some.injEq]
  by_cases h : σ y = x <;> [ (subst h; simp [hσ]);
    simp [h, show σ x ≠ y from fun hx ↦ h (by rw [← hx, hσ])] ]
private def swapRotUnitary {d : Type*} [DecidableEq d] (a b : d) : Matrix d d ℂ :=
  (3 / 5 : ℂ) • 1 + (4 / 5 * Complex.I : ℂ) • ((Equiv.swap a b).toPEquiv.toMatrix : Matrix d d ℂ)
private lemma swapRotUnitary_mem_unitaryGroup {d : Type*} [Fintype d] [DecidableEq d] (a b : d) :
    swapRotUnitary a b ∈ Matrix.unitaryGroup d ℂ := by
  obtain ⟨hS_sq, hS_ct⟩ := involPermMat_sq_and_ct (Equiv.swap a b) (Equiv.swap_apply_self a b)
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, swapRotUnitary,
    Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, hS_ct, show star (3 / 5 : ℂ) = 3 / 5 by simp,
    show star (4 / 5 * Complex.I : ℂ) = -(4 / 5 * Complex.I) by simp, add_mul, mul_add, mul_add]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, hS_sq, smul_smul]
  ext x y; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring_nf; rw [Complex.I_sq]; ring

/-- **Schur-Weyl two-replica unitary commutant**: `M` commutes with `V^{\otimes 2}` for all
`V ∈ U(d)` iff `M` lies in the span of `1` and `swapTwoReplica d`. -/
theorem commute_forall_unitaryGroup_two_iff {d : Type*} [Fintype d] [DecidableEq d]
    {M : Matrix (Fin 2 → d) (Fin 2 → d) ℂ} :
    (∀ V : Matrix.unitaryGroup d ℂ, Matrix.piKronecker (fun _ : Fin 2 ↦ (V : Matrix d d ℂ)) * M =
      M * Matrix.piKronecker (fun _ : Fin 2 ↦ (V : Matrix d d ℂ))) ↔
      ∃ α β : ℂ, M = α • 1 + β • swapTwoReplica d := by
  refine ⟨fun hM ↦ ?_, fun ⟨α, β, h⟩ V ↦ ?_⟩
  · let cnt (f : Fin 2 → d) (p : d) : ℕ := (if f 0 = p then 1 else 0) + (if f 1 = p then 1 else 0)
    have hdiag (v : d → ℂ) : Matrix.piKronecker (fun _ : Fin 2 ↦ Matrix.diagonal v) =
        Matrix.diagonal (fun f : Fin 2 → d ↦ v (f 0) * v (f 1)) := by
      ext f g; by_cases h : f = g
      · subst h; simp [Matrix.piKronecker_apply, Fin.prod_univ_two]
      · by_cases h0 : f 0 = g 0
        · have h1 : f 1 ≠ g 1 := fun h1 ↦ h (by ext i; fin_cases i <;> assumption)
          simp [Matrix.piKronecker_apply, Fin.prod_univ_two, Matrix.diagonal_apply_ne _ h,
            Matrix.diagonal_apply_ne _ h1]
        · simp [Matrix.piKronecker_apply, Fin.prod_univ_two, Matrix.diagonal_apply_ne _ h,
            Matrix.diagonal_apply_ne _ h0]
    have hsupp (f g : Fin 2 → d) (hfg : M f g ≠ 0) (p : d) : cnt f p = cnt g p := by
      let v (x : d) : ℂ := if x = p then Complex.I else 1
      have hv (h : Fin 2 → d) : v (h 0) * v (h 1) = Complex.I ^ cnt h p := by
        dsimp [v, cnt]; by_cases h0 : h 0 = p <;> by_cases h1 : h 1 = p <;> simp [h0, h1, pow_two]
      have hD := congr_fun₂ (hM ⟨Matrix.diagonal v, iDiag_mem_unitaryGroup p⟩) f g
      simp only [hdiag, Matrix.diagonal_mul, Matrix.mul_diagonal, hv] at hD
      rw [mul_comm (M f g)] at hD
      exact I_pow_inj (by dsimp [cnt]; split_ifs <;> omega) (by dsimp [cnt]; split_ifs <;> omega)
        (mul_right_cancel₀ hfg hD)
    have hpair (f g : Fin 2 → d) (hfg : M f g ≠ 0) : f = g ∨ (f 1 = g 0 ∧ f 0 = g 1) := by
      have hc0 := hsupp f g hfg (f 0); have hc1 := hsupp f g hfg (f 1)
      by_cases hf01 : f 0 = f 1
      · by_cases hg0 : g 0 = f 0 <;> by_cases hg1 : g 1 = f 0 <;>
          simp_all [cnt, funext_iff, Fin.forall_fin_two]
      · have hf10 : f 1 ≠ f 0 := Ne.symm hf01
        by_cases hg0 : g 0 = f 0
        · by_cases hg1 : g 1 = f 1 <;> simp_all [cnt, funext_iff, Fin.forall_fin_two]
        · by_cases hg1 : g 1 = f 0 <;> by_cases hg0' : g 0 = f 1 <;>
            simp_all [cnt, funext_iff, Fin.forall_fin_two]
    have hperm_kron (σ : Equiv.Perm d) :
        Matrix.piKronecker (fun _ : Fin 2 ↦ (σ.toPEquiv.toMatrix : Matrix d d ℂ)) =
          ((Equiv.piCongrRight fun _ : Fin 2 ↦ σ).toPEquiv.toMatrix) := by
      ext f g; simp only [Matrix.piKronecker_apply, Fin.prod_univ_two, PEquiv.toMatrix_apply,
        Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq, Equiv.piCongrRight_apply,
        funext_iff, Fin.forall_fin_two]
      by_cases h0 : σ (f 0) = g 0 <;> by_cases h1 : σ (f 1) = g 1 <;> simp [h0, h1]
    have hperm (σ : Equiv.Perm d) (f g : Fin 2 → d) : M (σ ∘ f) (σ ∘ g) = M f g := by
      have hP := congr_fun₂ (hM ⟨_, permMat_mem_unitaryGroup σ⟩) f (σ ∘ g)
      simp only [hperm_kron, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv,
        Matrix.submatrix_apply, id_eq] at hP
      rwa [show (Equiv.piCongrRight fun _ : Fin 2 ↦ σ) f = σ ∘ f from rfl,
        show (Equiv.piCongrRight fun _ : Fin 2 ↦ σ).symm (σ ∘ g) = g by ext i; simp] at hP
    by_cases hcard : Fintype.card d ≤ 1
    · by_cases hempty : IsEmpty d
      · exact ⟨0, 0, by ext f _; exact (hempty.false (f 0)).elim⟩
      · obtain ⟨x₀⟩ := not_isEmpty_iff.mp hempty
        have : Subsingleton d := Fintype.card_le_one_iff_subsingleton.mp hcard
        exact ⟨M (fun _ ↦ x₀) (fun _ ↦ x₀), 0, by
          ext f g; rw [Subsingleton.elim f (fun _ ↦ x₀), Subsingleton.elim g (fun _ ↦ x₀)]; simp⟩
    · obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card d)
      let α : ℂ := M ![a, b] ![a, b]; let β : ℂ := M ![a, b] ![b, a]; let γ : ℂ := M ![a, a] ![a, a]
      have hdiag_const (x : d) : M ![x, x] ![x, x] = γ := by
        have h := hperm (Equiv.swap a x) ![a, a] ![a, a]
        rwa [show (Equiv.swap a x) ∘ ![a, a] = ![x, x] by ext i; fin_cases i <;> simp] at h
      have hoff_diag {x y : d} (hxy : x ≠ y) : M ![x, y] ![x, y] = α ∧ M ![x, y] ![y, x] = β := by
        obtain ⟨σ, hσa, hσb⟩ : ∃ σ : Equiv.Perm d, σ a = x ∧ σ b = y := by
          by_cases hbx : (Equiv.swap a x) b = y
          · exact ⟨Equiv.swap a x, Equiv.swap_apply_left a x, hbx⟩
          · refine ⟨(Equiv.swap a x).trans (Equiv.swap ((Equiv.swap a x) b) y), ?_, by simp⟩
            simp only [Equiv.trans_apply, Equiv.swap_apply_left]
            exact Equiv.swap_apply_of_ne_of_ne
              (fun heq ↦ hab ((Equiv.swap a x).injective ((Equiv.swap_apply_left a x).trans heq)))
              hxy
        have hc1 : σ ∘ ![a, b] = ![x, y] := by ext i; fin_cases i <;> simp [hσa, hσb]
        have hc2 : σ ∘ ![b, a] = ![y, x] := by ext i; fin_cases i <;> simp [hσa, hσb]
        exact ⟨hc1 ▸ hperm σ ![a, b] ![a, b], hc2 ▸ hc1 ▸ hperm σ ![a, b] ![b, a]⟩
      let R : Matrix (Fin 2 → d) (Fin 2 → d) ℂ := M - α • 1 - β • swapTwoReplica d
      have hR_apply (f g : Fin 2 → d) : R f g = if f 0 = f 1 ∧ f = g then γ - α - β else 0 := by
        have hf : ![f 0, f 1] = f := by ext i; fin_cases i <;> rfl
        by_cases hfg : f = g
        · subst hfg; by_cases hf01 : f 0 = f 1
          · have hfxx : f = ![f 0, f 0] := by ext i; fin_cases i <;> dsimp; exact hf01.symm
            simp only [R, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
              swapTwoReplica_apply, hf01, and_self, ↓reduceIte, smul_eq_mul, mul_one]
            rw [hfxx, hdiag_const (f 0)]
          · simp [R, hf01, (hf ▸ (hoff_diag hf01).1 : M f f = α)]
        · by_cases hsw : f 1 = g 0 ∧ f 0 = g 1
          · have hf01 : f 0 ≠ f 1 := fun e ↦ hfg (by
              ext i; fin_cases i <;> dsimp <;> [exact e.trans hsw.1; exact e.symm.trans hsw.2])
            have hg : g = ![f 1, f 0] := by ext i; fin_cases i <;> simp [hsw.1.symm, hsw.2.symm]
            simp [R, hfg, hsw, (by rw [← hf, hg]; exact (hoff_diag hf01).2 : M f g = β)]
          · simp [R, hfg, hsw, show M f g = 0 by
              by_contra hne; exact (hpair f g hne).elim hfg hsw]
      let U : Matrix.unitaryGroup d ℂ := ⟨_, swapRotUnitary_mem_unitaryGroup a b⟩
      have heval := congr_fun₂ (show Matrix.piKronecker (fun _ : Fin 2 ↦ (U : Matrix d d ℂ)) * R =
          R * Matrix.piKronecker (fun _ : Fin 2 ↦ (U : Matrix d d ℂ)) by
        simp only [R, mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
          Matrix.one_mul, hM U, piKronecker_mul_swapTwoReplica]) ![a, b] ![a, a]
      have hL0 : (Matrix.piKronecker (fun _ : Fin 2 ↦ (U : Matrix d d ℂ)) * R)
          ![a, b] ![a, a] = ((3 / 5 : ℂ) * (4 / 5 * Complex.I)) * (γ - α - β) := by
        rw [Matrix.mul_apply, Finset.sum_eq_single ![a, a]]
        · simp [U, swapRotUnitary, Matrix.piKronecker_apply, Fin.prod_univ_two, hR_apply,
            hab.symm, PEquiv.toMatrix_apply, Matrix.one_apply]
        · intro k _ hk; rw [hR_apply]; split_ifs with hk' <;> [exact (hk hk'.2).elim; simp]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hR0 : (R * Matrix.piKronecker (fun _ : Fin 2 ↦ (U : Matrix d d ℂ)))
          ![a, b] ![a, a] = 0 := by
        rw [Matrix.mul_apply]; exact Finset.sum_eq_zero fun k _ ↦ by rw [hR_apply]; simp [hab]
      rw [hL0, hR0] at heval
      have hγ : γ - α - β = 0 := (mul_eq_zero.mp heval).resolve_left
        (mul_ne_zero (by norm_num) (mul_ne_zero (by norm_num) Complex.I_ne_zero))
      refine ⟨α, β, sub_eq_zero.mp ?_⟩
      rw [← sub_sub]; ext f g; change R f g = 0; rw [hR_apply, hγ, ite_self]
  · subst h; simp only [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.one_mul, piKronecker_mul_swapTwoReplica]

private def traceCLM {m : Type*} [Fintype m] [DecidableEq m] : Matrix m m ℂ →L[ℂ] ℂ :=
  LinearMap.mkContinuous (Matrix.traceLinearMap m ℂ ℂ) (Fintype.card m)
    Matrix.norm_trace_le_card_mul_l2_opNorm
private def mulRightCLM {m : Type*} [Fintype m] [DecidableEq m] (B : Matrix m m ℂ) :
    Matrix m m ℂ →L[ℂ] Matrix m m ℂ :=
  LinearMap.mkContinuous
    { toFun X := X * B, map_add' X Y := add_mul X Y B,
      map_smul' c X := by rw [Matrix.smul_mul, RingHom.id_apply] }
    ‖B‖ fun X ↦ (Matrix.l2_opNorm_mul X B).trans_eq (mul_comm _ _)
private lemma piKronecker_unitary_conjTranspose_mul {d : Type*} [Fintype d] [DecidableEq d]
    (k : ℕ) (U : Matrix.unitaryGroup d ℂ) :
    (Matrix.piKronecker fun _ : Fin k ↦ (U : Matrix d d ℂ))ᴴ *
      Matrix.piKronecker (fun _ : Fin k ↦ (U : Matrix d d ℂ)) = 1 := by
  rw [Matrix.piKronecker_conjTranspose, Matrix.piKronecker_mul,
    show (fun _ : Fin k ↦ ((U : Matrix d d ℂ))ᴴ * (U : Matrix d d ℂ)) = fun _ ↦ 1 from
      funext fun _ ↦ by rw [← Matrix.star_eq_conjTranspose, Unitary.star_mul_self_of_mem U.2],
    Matrix.piKronecker_one]
private lemma clm_haarTensorTwirl {d : Type*} [Fintype d] [DecidableEq d] (k : ℕ)
    (O : Matrix (Fin k → d) (Fin k → d) ℂ) (L : Matrix (Fin k → d) (Fin k → d) ℂ →L[ℂ] ℂ)
    (c : ℂ) (hc : ∀ U : Matrix.unitaryGroup d ℂ,
      L (Matrix.piKronecker (fun _ : Fin k ↦ (U : Matrix d d ℂ)) * O *
        (Matrix.piKronecker (fun _ : Fin k ↦ (U : Matrix d d ℂ)))ᴴ) = c) :
    L (Matrix.haarTensorTwirl k O) = c := by
  rw [Matrix.haarTensorTwirl_def,
    ← L.integral_comp_comm (Matrix.integrable_unitaryGroup_piKronecker_conj k O),
    funext hc, integral_const, probReal_univ, one_smul]
@[simp] theorem trace_haarTensorTwirl {d : Type*} [Fintype d] [DecidableEq d] (k : ℕ)
    (O : Matrix (Fin k → d) (Fin k → d) ℂ) : (Matrix.haarTensorTwirl k O).trace = O.trace :=
  clm_haarTensorTwirl k O traceCLM O.trace fun U ↦ by
    change (Matrix.piKronecker (fun _ : Fin k ↦ (U : Matrix d d ℂ)) * O *
      (Matrix.piKronecker (fun _ : Fin k ↦ (U : Matrix d d ℂ)))ᴴ).trace = O.trace
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, piKronecker_unitary_conjTranspose_mul k U,
      Matrix.one_mul]
/-- Two-replica Haar twirling preserves the swap-contracted trace $\mathrm{Tr}(\Phi(O) S)$. -/
theorem trace_haarTensorTwirl_two_mul_swapTwoReplica {d : Type*} [Fintype d] [DecidableEq d]
    (O : Matrix (Fin 2 → d) (Fin 2 → d) ℂ) :
    (Matrix.haarTensorTwirl 2 O * swapTwoReplica d).trace = (O * swapTwoReplica d).trace :=
  clm_haarTensorTwirl 2 O (traceCLM.comp (mulRightCLM (swapTwoReplica d)))
    (O * swapTwoReplica d).trace fun U ↦ by
      change (Matrix.piKronecker (fun _ : Fin 2 ↦ (U : Matrix d d ℂ)) * O *
        (Matrix.piKronecker (fun _ : Fin 2 ↦ (U : Matrix d d ℂ)))ᴴ * swapTwoReplica d).trace = _
      rw [Matrix.piKronecker_conjTranspose, Matrix.mul_assoc _ _ (swapTwoReplica d),
        piKronecker_mul_swapTwoReplica d ((U : Matrix d d ℂ))ᴴ, ← Matrix.mul_assoc,
        Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        ← Matrix.piKronecker_conjTranspose, piKronecker_unitary_conjTranspose_mul 2 U,
        Matrix.one_mul]

/-- **Weingarten two-replica Haar twirl formula** for `2 ≤ Fintype.card d` in `{1, S}`. -/
theorem haarTensorTwirl_two_eq {d : Type*} [Fintype d] [DecidableEq d]
    (hd : 2 ≤ Fintype.card d) (O : Matrix (Fin 2 → d) (Fin 2 → d) ℂ) :
    Matrix.haarTensorTwirl 2 O =
      ((O.trace - ((Fintype.card d : ℂ))⁻¹ * (O * swapTwoReplica d).trace) /
          ((Fintype.card d : ℂ) ^ 2 - 1)) • 1 +
        (((O * swapTwoReplica d).trace - ((Fintype.card d : ℂ))⁻¹ * O.trace) /
          ((Fintype.card d : ℂ) ^ 2 - 1)) • swapTwoReplica d := by
  have hcomm (V : Matrix.unitaryGroup d ℂ) :
      Matrix.piKronecker (fun _ : Fin 2 ↦ (V : Matrix d d ℂ)) * Matrix.haarTensorTwirl 2 O =
        Matrix.haarTensorTwirl 2 O * Matrix.piKronecker (fun _ : Fin 2 ↦ (V : Matrix d d ℂ)) := by
    let VK := Matrix.piKronecker (fun _ : Fin 2 ↦ (V : Matrix d d ℂ))
    calc VK * Matrix.haarTensorTwirl 2 O
      _ = (VK * Matrix.haarTensorTwirl 2 O * VKᴴ) * VK := by
          rw [Matrix.mul_assoc _ VKᴴ, piKronecker_unitary_conjTranspose_mul 2 V, Matrix.mul_one]
      _ = Matrix.haarTensorTwirl 2 O * VK := by
          rw [Matrix.unitary_piKronecker_conj_haarTensorTwirl 2 O V]
  obtain ⟨α, β, hαβ⟩ := commute_forall_unitaryGroup_two_iff.mp hcomm
  set D : ℂ := (Fintype.card d : ℂ); have hD_ne : D ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hD2_ne : D ^ 2 - 1 ≠ 0 := by
    have hne : Fintype.card d ^ 2 ≠ 1 := by nlinarith
    dsimp only [D]; exact sub_ne_zero.mpr (by exact_mod_cast hne)
  have hcard2 : (Fintype.card (Fin 2 → d) : ℂ) = D ^ 2 := by simp [D, Fintype.card_fin]
  have htr1 : D ^ 2 * α + D * β = O.trace := by
    have h := trace_haarTensorTwirl 2 O
    rw [hαβ, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_one,
      trace_swapTwoReplica, hcard2, smul_eq_mul, smul_eq_mul] at h; linear_combination h
  have htr2 : D * α + D ^ 2 * β = (O * swapTwoReplica d).trace := by
    have h := trace_haarTensorTwirl_two_mul_swapTwoReplica O
    rw [hαβ, add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, swapTwoReplica_mul_self,
      Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, trace_swapTwoReplica,
      Matrix.trace_one, hcard2, smul_eq_mul, smul_eq_mul] at h; linear_combination h
  rw [hαβ, show α = (O.trace - D⁻¹ * (O * swapTwoReplica d).trace) / (D ^ 2 - 1) by
      apply eq_div_of_mul_eq hD2_ne; rw [← htr1, ← htr2]; field_simp [hD_ne]; ring,
    show β = ((O * swapTwoReplica d).trace - D⁻¹ * O.trace) / (D ^ 2 - 1) by
      apply eq_div_of_mul_eq hD2_ne; rw [← htr1, ← htr2]; field_simp [hD_ne]; ring]

/-- **Multi-qubit Pauli two-replica Haar twirl** for $N \ge 1$ and $P \in \mathbb{P}_N$. -/
theorem haarTensorTwirl_two_pauliStringOp {N : ℕ} (hN : 1 ≤ N) (P : PauliString N) :
    Matrix.haarTensorTwirl 2 (Matrix.piKronecker (fun _ : Fin 2 ↦ pauliStringOp P)) =
      if P = fun _ ↦ .I then 1 else (-(1 / ((4 : ℂ) ^ N - 1))) • 1 +
        ((2 : ℂ) ^ N / ((4 : ℂ) ^ N - 1)) • swapTwoReplica (Fin N → Fin 2) := by
  have hcard : Fintype.card (Fin N → Fin 2) = 2 ^ N := by simp [Fintype.card_fin]
  rw [haarTensorTwirl_two_eq
    (hcard ▸ le_trans (by norm_num : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by norm_num) hN))]
  have hD : (Fintype.card (Fin N → Fin 2) : ℂ) = (2 : ℂ) ^ N := by rw [hcard]; norm_cast
  have hD2 : ((2 : ℂ) ^ N) ^ 2 = (4 : ℂ) ^ N := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have h2_ne : (2 : ℂ) ^ N ≠ 0 := pow_ne_zero N (by norm_num)
  have h4_ne : (4 : ℂ) ^ N - 1 ≠ 0 := by
    have hge := le_trans (by norm_num : 4 ≤ 4 ^ 1) (Nat.pow_le_pow_right (by norm_num) hN)
    exact sub_ne_zero.mpr (by exact_mod_cast (by omega : (4 : ℕ) ^ N ≠ 1))
  have htrO : (Matrix.piKronecker (fun _ : Fin 2 ↦ pauliStringOp P)).trace =
      ((pauliStringOp P).trace) ^ 2 := by rw [Matrix.trace_piKronecker, Fin.prod_univ_two, pow_two]
  have htrOS : (Matrix.piKronecker (fun _ : Fin 2 ↦ pauliStringOp P) *
      swapTwoReplica (Fin N → Fin 2)).trace = (2 : ℂ) ^ N := by
    rw [show (fun _ : Fin 2 ↦ pauliStringOp P) = ![pauliStringOp P, pauliStringOp P] by
        ext i; fin_cases i <;> rfl,
      trace_piKronecker_two_mul_swapTwoReplica, pauliStringOp_mul_self, Matrix.trace_one, hD]
  rw [hD, hD2, htrO, htrOS, trace_pauliStringOp]; split_ifs with hP
  · rw [hD2, inv_mul_cancel₀ h2_ne, div_self h4_ne,
      show ((2 : ℂ) ^ N - ((2 : ℂ) ^ N)⁻¹ * (4 : ℂ) ^ N) / ((4 : ℂ) ^ N - 1) = 0 by
        rw [← hD2, pow_two, inv_mul_cancel_left₀ h2_ne, sub_self, zero_div],
      one_smul, zero_smul, add_zero]
  · simp only [zero_pow two_ne_zero, zero_sub, mul_zero, sub_zero, inv_mul_cancel₀ h2_ne]
    congr 2; ring

private lemma sum_pauliOp {M : Type*} [AddCommMonoid M] (f : PauliOp → M) :
    ∑ p : PauliOp, f p = f .I + f .X + f .Y + f .Z := by
  have hu : (Finset.univ : Finset PauliOp) = {.I, .X, .Y, .Z} := by ext p; cases p <;> simp
  rw [hu]; simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq,
    or_self, not_false_eq_true, Finset.sum_singleton]; abel
private lemma sum_pauliMat_twoReplica_entry (a0 a1 b0 b1 : Fin 2) :
    ∑ p : PauliOp, pauliMat p a0 b0 * pauliMat p a1 b1 =
      if a1 = b0 ∧ a0 = b1 then (2 : ℂ) else 0 := by
  rw [sum_pauliOp]; fin_cases a0 <;> fin_cases a1 <;> fin_cases b0 <;> fin_cases b1 <;>
    simp <;> norm_num

/-- Sum of two-replica squares over all $4^N$ $N$-qubit Pauli operators equals $2^N S$. -/
theorem sum_twoReplica_pauliStringOp (N : ℕ) :
    (∑ Q : PauliString N, Matrix.piKronecker (fun _ : Fin 2 ↦ pauliStringOp Q)) =
      ((2 : ℂ) ^ N) • swapTwoReplica (Fin N → Fin 2) := by
  ext f g; simp only [Matrix.sum_apply, Matrix.piKronecker_apply, Fin.prod_univ_two,
    pauliStringOp_apply, ← Finset.prod_mul_distrib, Matrix.smul_apply, swapTwoReplica_apply,
    smul_eq_mul]
  rw [(Fintype.prod_sum fun (j : Fin N) (p : PauliOp) ↦
    pauliMat p (f 0 j) (g 0 j) * pauliMat p (f 1 j) (g 1 j)).symm]
  simp_rw [sum_pauliMat_twoReplica_entry]; split_ifs with hsw
  · rw [Finset.prod_eq_pow_card (b := (2 : ℂ)) fun j _ ↦ by
      simp [congr_fun hsw.1 j, congr_fun hsw.2 j]]; simp
  · obtain ⟨j, hj⟩ : ∃ j : Fin N, ¬(f 1 j = g 0 j ∧ f 0 j = g 1 j) := by
      by_contra hall; push Not at hall
      exact hsw ⟨funext fun j ↦ (hall j).1, funext fun j ↦ (hall j).2⟩
    rw [mul_zero]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right_iff.mpr fun h ↦ (hj h).elim)

/-- Single-qubit $4 \times 4$ twirling transfer matrix in the Pauli basis $\{I, X, Y, Z\}$. -/
def singleQubitTwirlTransfer : Matrix PauliOp PauliOp ℝ :=
  Matrix.of fun p q ↦ if p = .I ∧ q = .I then 1 else if p ≠ .I ∧ q ≠ .I then 1 / 3 else 0
@[simp] theorem singleQubitTwirlTransfer_apply (p q : PauliOp) : singleQubitTwirlTransfer p q =
    if p = .I ∧ q = .I then 1 else if p ≠ .I ∧ q ≠ .I then 1 / 3 else 0 := by rfl
/-- `singleQubitTwirlTransfer` is an idempotent projection matrix ($T^2 = T$). -/
theorem singleQubitTwirlTransfer_mul_self :
    singleQubitTwirlTransfer * singleQubitTwirlTransfer = singleQubitTwirlTransfer := by
  ext p q; rw [Matrix.mul_apply, sum_pauliOp]; cases p <;> cases q <;> simp <;> norm_num

/-- **Single-qubit two-replica Haar twirl** in both `{I, S}` and Pauli bases (`p ≠ .I`). -/
theorem haarTensorTwirl_two_singleQubit_pauli (p : PauliOp) (hp : p ≠ .I) :
    Matrix.haarTensorTwirl 2
        (Matrix.piKronecker (fun _ : Fin 2 ↦ pauliStringOp (fun _ : Fin 1 ↦ p))) =
      (-(1 / 3 : ℂ)) • 1 + (2 / 3 : ℂ) • swapTwoReplica (Fin 1 → Fin 2) ∧
    (-(1 / 3 : ℂ)) • (1 : Matrix (Fin 2 → (Fin 1 → Fin 2)) (Fin 2 → (Fin 1 → Fin 2)) ℂ) +
        (2 / 3 : ℂ) • swapTwoReplica (Fin 1 → Fin 2) =
      ∑ q : PauliOp, (singleQubitTwirlTransfer q p : ℂ) •
        Matrix.piKronecker (fun _ : Fin 2 ↦ pauliStringOp (fun _ : Fin 1 ↦ q)) := by
  have hPne : (fun _ : Fin 1 ↦ p) ≠ fun _ ↦ .I := fun h ↦ hp (congr_fun h 0)
  refine ⟨by rw [haarTensorTwirl_two_pauliStringOp le_rfl (fun _ : Fin 1 ↦ p),
      ite_eq_right_iff.mpr fun h ↦ (hPne h).elim]; norm_num, ?_⟩
  have hsum1 := sum_twoReplica_pauliStringOp 1
  have he (q : PauliOp) : (Equiv.funUnique (Fin 1) PauliOp).symm q = fun _ ↦ q := rfl
  rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) PauliOp).symm] at hsum1
  simp only [he, sum_pauliOp, pauliStringOp_id, Matrix.piKronecker_one, pow_one] at hsum1
  rw [sum_pauliOp, show singleQubitTwirlTransfer .I p = 0 by simp [hp],
    show singleQubitTwirlTransfer .X p = 1 / 3 by simp [hp],
    show singleQubitTwirlTransfer .Y p = 1 / 3 by simp [hp],
    show singleQubitTwirlTransfer .Z p = 1 / 3 by simp [hp]]
  simp only [Complex.ofReal_zero, zero_smul, zero_add]; push_cast
  have hXYZ : Matrix.piKronecker (fun _ : Fin 2 ↦ pauliStringOp (fun _ : Fin 1 ↦ .X)) +
      Matrix.piKronecker (fun _ : Fin 2 ↦ pauliStringOp (fun _ : Fin 1 ↦ .Y)) +
      Matrix.piKronecker (fun _ : Fin 2 ↦ pauliStringOp (fun _ : Fin 1 ↦ .Z)) =
      (2 : ℂ) • swapTwoReplica (Fin 1 → Fin 2) - 1 := by
    rw [eq_sub_iff_add_eq', ← add_assoc, ← add_assoc]; exact hsum1
  rw [← smul_add, ← smul_add, hXYZ, smul_sub, smul_smul]; norm_num; abel

/-! ### 2. Two-qubit `{II, IS, SI, SS}` Haar transfer matrix and particle-hole projection -/

/-- Single-site two-replica `{I, S}` basis operator (`false` = `1`, `true` = `swapTwoReplica`). -/
def singleSiteISOp : Bool → Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ
  | false => 1 | true => swapTwoReplica (Fin 2)
@[simp] lemma singleSiteISOp_false : singleSiteISOp false = 1 := by rfl
@[simp] lemma singleSiteISOp_true : singleSiteISOp true = swapTwoReplica (Fin 2) := by rfl
private lemma singleSiteISOp_mul (b₁ b₂ : Bool) :
    singleSiteISOp b₁ * singleSiteISOp b₂ = singleSiteISOp (bne b₁ b₂) := by
  cases b₁ <;> cases b₂ <;> simp
private lemma trace_singleSiteISOp (b : Bool) :
    (singleSiteISOp b).trace = if b then 2 else 4 := by cases b <;> simp

/-- $N$-qubit two-replica `{I, S}^N` product basis operator indexed by `s : Fin N → Bool`. -/
def nQubitISBasis {N : ℕ} (s : Fin N → Bool) :
    Matrix (Fin 2 → (Fin N → Fin 2)) (Fin 2 → (Fin N → Fin 2)) ℂ :=
  (Matrix.piKronecker fun j : Fin N ↦ singleSiteISOp (s j)).submatrix
    (Equiv.piComm fun (_ : Fin 2) (_ : Fin N) ↦ Fin 2)
    (Equiv.piComm fun (_ : Fin 2) (_ : Fin N) ↦ Fin 2)
theorem nQubitISBasis_def {N : ℕ} (s : Fin N → Bool) : nQubitISBasis s =
    (Matrix.piKronecker fun j : Fin N ↦ singleSiteISOp (s j)).submatrix
      (Equiv.piComm fun (_ : Fin 2) (_ : Fin N) ↦ Fin 2)
      (Equiv.piComm fun (_ : Fin 2) (_ : Fin N) ↦ Fin 2) := by rfl
@[simp] theorem nQubitISBasis_false (N : ℕ) : nQubitISBasis (fun _ : Fin N ↦ false) = 1 := by
  rw [nQubitISBasis_def]; simp
@[simp] theorem nQubitISBasis_true (N : ℕ) :
    nQubitISBasis (fun _ : Fin N ↦ true) = swapTwoReplica (Fin N → Fin 2) := by
  ext f g; rw [nQubitISBasis_def, Matrix.submatrix_apply, Matrix.piKronecker_apply,
    swapTwoReplica_apply]; simp only [singleSiteISOp_true]; split_ifs with hsw
  · exact Finset.prod_eq_one fun j _ ↦ by
      simp [Equiv.piComm_apply, congr_fun hsw.1 j, congr_fun hsw.2 j]
  · obtain ⟨j, hj⟩ : ∃ j : Fin N, ¬(f 1 j = g 0 j ∧ f 0 j = g 1 j) := by
      by_contra hall; push Not at hall
      exact hsw ⟨funext fun j ↦ (hall j).1, funext fun j ↦ (hall j).2⟩
    exact Finset.prod_eq_zero (Finset.mem_univ j)
      (by simp [Equiv.piComm_apply, ite_eq_right_iff.mpr fun h ↦ (hj h).elim])
/-- Multiplication law for the $\{I, S\}^N$ two-replica basis operators (`I` and `S` multiply
as $\mathbb{Z}/2\mathbb{Z}$). -/
theorem nQubitISBasis_mul {N : ℕ} (s₁ s₂ : Fin N → Bool) :
    nQubitISBasis s₁ * nQubitISBasis s₂ = nQubitISBasis (fun j ↦ bne (s₁ j) (s₂ j)) := by
  rw [nQubitISBasis_def, nQubitISBasis_def, nQubitISBasis_def, Matrix.submatrix_mul_equiv,
    Matrix.piKronecker_mul]; simp_rw [singleSiteISOp_mul]
/-- Trace of the $\{I, S\}^N$ basis operator `nQubitISBasis s` equals $\prod_j 2^{2 - s_j}$. -/
theorem trace_nQubitISBasis {N : ℕ} (s : Fin N → Bool) :
    (nQubitISBasis s).trace = ∏ j : Fin N, (if s j then (2 : ℂ) else 4) := by
  let P := Matrix.piKronecker fun j : Fin N ↦ singleSiteISOp (s j)
  have htr : (nQubitISBasis s).trace = P.trace := by
    rw [nQubitISBasis_def, show (Matrix.piKronecker fun j : Fin N ↦ singleSiteISOp (s j)) = P
      from rfl]; simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
    exact Equiv.sum_comp (Equiv.piComm fun (_ : Fin 2) (_ : Fin N) ↦ Fin 2) (fun x ↦ P x x)
  rw [htr, Matrix.trace_piKronecker]; simp_rw [trace_singleSiteISOp]

/-- Two-qubit `{II, IS, SI, SS}` basis operator indexed by `b : Bool × Bool`. -/
def twoQubitISBasis (b : Bool × Bool) :
    Matrix (Fin 2 → (Fin 2 → Fin 2)) (Fin 2 → (Fin 2 → Fin 2)) ℂ := nQubitISBasis ![b.1, b.2]
/-- Two-qubit $4 \times 4$ column-substochastic Haar transfer matrix $T_{12}$ in the
`{II, IS, SI, SS}` basis (`main.tex:680-685`), indexed `(row b', col b)` with
`(false, false) = II`, `(false, true) = IS`, `(true, false) = SI`, `(true, true) = SS`. -/
def twoQubitISTransfer : Matrix (Bool × Bool) (Bool × Bool) ℝ :=
  Matrix.of fun b' b ↦ match b', b with
    | (false, false), (false, false) | (true, true), (true, true) => 1
    | (false, false), (false, true) | (true, true), (false, true) => 2 / 5
    | (false, false), (true, false) | (true, true), (true, false) => 2 / 5
    | _, _ => 0

@[simp] theorem twoQubitISTransfer_apply (b' b : Bool × Bool) :
    twoQubitISTransfer b' b = match b', b with
      | (false, false), (false, false) | (true, true), (true, true) => 1
      | (false, false), (false, true) | (true, true), (false, true) => 2 / 5
      | (false, false), (true, false) | (true, true), (true, false) => 2 / 5
      | _, _ => 0 := by rfl

/-- **Two-qubit Haar transfer matrix in `{II, IS, SI, SS}`** (`main.tex:672-686`): `II ↦ II`,
`SS ↦ SS`, and `IS, SI ↦ (2/5)(II + SS)`, matching column-substochastic `twoQubitISTransfer`. -/
theorem haarTensorTwirl_two_twoQubitISBasis :
    Matrix.haarTensorTwirl 2 (twoQubitISBasis (false, false)) = twoQubitISBasis (false, false) ∧
    Matrix.haarTensorTwirl 2 (twoQubitISBasis (true, true)) = twoQubitISBasis (true, true) ∧
    Matrix.haarTensorTwirl 2 (twoQubitISBasis (false, true)) =
      (2 / 5 : ℂ) • (twoQubitISBasis (false, false) + twoQubitISBasis (true, true)) ∧
    Matrix.haarTensorTwirl 2 (twoQubitISBasis (true, false)) =
      (2 / 5 : ℂ) • (twoQubitISBasis (false, false) + twoQubitISBasis (true, true)) ∧
    ∀ b : Bool × Bool, Matrix.haarTensorTwirl 2 (twoQubitISBasis b) =
      ∑ b' : Bool × Bool, (twoQubitISTransfer b' b : ℂ) • twoQubitISBasis b' := by
  have hcard : Fintype.card (Fin 2 → Fin 2) = 4 := by decide
  have hII : twoQubitISBasis (false, false) = 1 := by
    rw [twoQubitISBasis, show ![false, false] = (fun _ : Fin 2 ↦ false) by
      ext i; fin_cases i <;> rfl, nQubitISBasis_false]
  have hSS : twoQubitISBasis (true, true) = swapTwoReplica (Fin 2 → Fin 2) := by
    rw [twoQubitISBasis, show ![true, true] = (fun _ : Fin 2 ↦ true) by
      ext i; fin_cases i <;> rfl, nQubitISBasis_true]
  have heval (b₁ b₂ : Bool) : Matrix.haarTensorTwirl 2 (twoQubitISBasis (b₁, b₂)) =
      ((((if b₁ then (2 : ℂ) else 4) * (if b₂ then 2 else 4)) -
          (4 : ℂ)⁻¹ * ((if !b₁ then (2 : ℂ) else 4) * (if !b₂ then 2 else 4))) / 15) •
        twoQubitISBasis (false, false) +
      ((((if !b₁ then (2 : ℂ) else 4) * (if !b₂ then 2 else 4)) -
          (4 : ℂ)⁻¹ * ((if b₁ then (2 : ℂ) else 4) * (if b₂ then 2 else 4))) / 15) •
        twoQubitISBasis (true, true) := by
    have hmul : twoQubitISBasis (b₁, b₂) * swapTwoReplica (Fin 2 → Fin 2) =
        nQubitISBasis ![!b₁, !b₂] := by
      rw [← hSS, twoQubitISBasis, twoQubitISBasis, nQubitISBasis_mul]
      congr 1; ext i; fin_cases i <;> simp
    rw [haarTensorTwirl_two_eq (by rw [hcard]; norm_num), hcard, hmul, twoQubitISBasis,
      trace_nQubitISBasis, trace_nQubitISBasis, Fin.prod_univ_two, Fin.prod_univ_two, ← hII, ← hSS]
    cases b₁ <;> cases b₂ <;> norm_num
  refine ⟨by rw [heval]; norm_num, by rw [heval]; norm_num,
    by rw [heval, smul_add]; norm_num, by rw [heval, smul_add]; norm_num, fun ⟨b₁, b₂⟩ ↦ ?_⟩
  rw [heval, Fintype.sum_prod_type]; cases b₁ <;> cases b₂
  · simp only [Fintype.sum_bool, twoQubitISTransfer]; norm_num
  · simp only [Fintype.sum_bool, twoQubitISTransfer]; norm_num; exact add_comm (_ : Matrix _ _ ℂ) _
  · simp only [Fintype.sum_bool, twoQubitISTransfer]; norm_num; exact add_comm (_ : Matrix _ _ ℂ) _
  · simp only [Fintype.sum_bool, twoQubitISTransfer]; norm_num

/-- **Uniform 15-Pauli two-qubit Haar twirl** over all non-identity two-qubit Pauli squares. -/
theorem haarTensorTwirl_two_pauliStringOp_two (P : PauliString 2) (hP : P ≠ fun _ ↦ .I) :
    Matrix.haarTensorTwirl 2 (Matrix.piKronecker (fun _ : Fin 2 ↦ pauliStringOp P)) =
      (1 / 15 : ℂ) • ∑ Q ∈ Finset.univ.filter (fun Q : PauliString 2 ↦ Q ≠ fun _ ↦ .I),
        Matrix.piKronecker (fun _ : Fin 2 ↦ pauliStringOp Q) := by
  rw [haarTensorTwirl_two_pauliStringOp (by norm_num : 1 ≤ 2) P,
    ite_eq_right_iff.mpr fun h ↦ (hP h).elim]
  have hsplit : (∑ Q ∈ Finset.univ.filter (fun Q : PauliString 2 ↦ Q ≠ fun _ ↦ .I),
      Matrix.piKronecker (fun _ : Fin 2 ↦ pauliStringOp Q)) +
      Matrix.piKronecker (fun _ : Fin 2 ↦ pauliStringOp (fun _ : Fin 2 ↦ .I)) =
      ∑ Q : PauliString 2, Matrix.piKronecker (fun _ : Fin 2 ↦ pauliStringOp Q) := by
    simp [Finset.filter_ne']
  rw [pauliStringOp_id, Matrix.piKronecker_one, sum_twoReplica_pauliStringOp 2] at hsplit
  rw [eq_sub_of_add_eq hsplit, smul_sub, smul_smul]; norm_num; abel

private lemma pauliSupport_two_iff (Q : PauliString 2) (S : Finset (Fin 2)) :
    pauliSupport Q = S ↔ (0 ∈ S ↔ Q 0 ≠ .I) ∧ (1 ∈ S ↔ Q 1 ≠ .I) := by
  rw [Finset.ext_iff]
  exact ⟨fun h ↦ ⟨(h 0).symm.trans mem_pauliSupport, (h 1).symm.trans mem_pauliSupport⟩,
    fun ⟨h0, h1⟩ j ↦ by fin_cases j <;> simp [mem_pauliSupport, h0, h1]⟩

private lemma card_filter_pauli2 (P : PauliString 2 → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card =
      ∑ a : PauliOp, ∑ b : PauliOp, if P ![a, b] then 1 else 0 := by
  rw [Finset.card_filter]
  have heq : ⇑(twoReplicaEquiv PauliOp).symm = fun p : PauliOp × PauliOp ↦ ![p.1, p.2] := by
    ext ⟨a, b⟩ i; fin_cases i <;> rfl
  rw [← Equiv.sum_comp (twoReplicaEquiv PauliOp).symm, heq, Fintype.sum_prod_type]

/-- **Support-sector cardinalities `(3, 3, 9)` and particle-hole weights `(1/5, 1/5, 3/5)`**. -/
theorem twoQubit_nonid_support_counts :
    (Finset.univ.filter fun Q : PauliString 2 ↦ Q ≠ fun _ ↦ .I).card = 15 ∧
    (Finset.univ.filter fun Q : PauliString 2 ↦ pauliSupport Q = {0}).card = 3 ∧
    (Finset.univ.filter fun Q : PauliString 2 ↦ pauliSupport Q = {1}).card = 3 ∧
    (Finset.univ.filter fun Q : PauliString 2 ↦ pauliSupport Q = {0, 1}).card = 9 ∧
    ((Finset.univ.filter fun Q : PauliString 2 ↦ pauliSupport Q = {0}).card : ℝ) / 15 = 1 / 5 ∧
    ((Finset.univ.filter fun Q : PauliString 2 ↦ pauliSupport Q = {1}).card : ℝ) / 15 = 1 / 5 ∧
    ((Finset.univ.filter fun Q : PauliString 2 ↦ pauliSupport Q = {0, 1}).card : ℝ) / 15 =
      3 / 5 := by
  have h15 : (Finset.univ.filter fun Q : PauliString 2 ↦ Q ≠ fun _ ↦ .I).card = 15 := by
    rw [card_filter_pauli2]; simp [-Finset.sum_boole, sum_pauliOp, funext_iff, Fin.forall_fin_two]
  have hc0 : (Finset.univ.filter fun Q : PauliString 2 ↦ pauliSupport Q = {0}).card = 3 := by
    simp_rw [pauliSupport_two_iff]; rw [card_filter_pauli2]; simp [-Finset.sum_boole, sum_pauliOp]
  have hc1 : (Finset.univ.filter fun Q : PauliString 2 ↦ pauliSupport Q = {1}).card = 3 := by
    simp_rw [pauliSupport_two_iff]; rw [card_filter_pauli2]; simp [-Finset.sum_boole, sum_pauliOp]
  have hc01 : (Finset.univ.filter fun Q : PauliString 2 ↦ pauliSupport Q = {0, 1}).card = 9 := by
    simp_rw [pauliSupport_two_iff]; rw [card_filter_pauli2]; simp [-Finset.sum_boole, sum_pauliOp]
  exact ⟨h15, hc0, hc1, hc01, by rw [hc0]; norm_num, by rw [hc1]; norm_num,
    by rw [hc01]; norm_num⟩

private lemma trace_single_one_mul {m : Type*} [Fintype m] [DecidableEq m] (x₀ : m)
    (A : Matrix m m ℂ) : (Matrix.single x₀ x₀ (1 : ℂ) * A).trace = A x₀ x₀ := by
  rw [Matrix.trace]; simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.single]
  rw [Finset.sum_eq_single x₀]
  · rw [Finset.sum_eq_single x₀]; · simp
    · intro k _ hk; simp [Ne.symm hk]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro x _ hx; exact Finset.sum_eq_zero fun k _ ↦ by simp [Ne.symm hx]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Rank-one projector $|0\rangle\langle 0|^{\otimes N}$ onto the $N$-qubit all-zero state. -/
def zeroKetProj (N : ℕ) : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ :=
  Matrix.single (fun _ ↦ 0) (fun _ ↦ 0) 1
theorem zeroKetProj_def (N : ℕ) : zeroKetProj N = Matrix.single (fun _ ↦ 0) (fun _ ↦ 0) 1 := by rfl
@[simp] theorem zeroKetProj_apply {N : ℕ} (x y : Fin N → Fin 2) :
    zeroKetProj N x y = if x = (fun _ ↦ 0) ∧ y = (fun _ ↦ 0) then 1 else 0 := by
  simp [zeroKetProj_def, Matrix.single, eq_comm]
/-- Contraction $\mathrm{Tr}(|0\rangle\langle 0|^{\otimes N} A) = A_{0,0}$. -/
theorem trace_zeroKetProj_mul {N : ℕ} (A : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ) :
    (zeroKetProj N * A).trace = A (fun _ ↦ 0) (fun _ ↦ 0) := trace_single_one_mul (fun _ ↦ 0) A

/-- **Contraction of `{I, S}^N` operators against $|0\rangle\langle 0|^{\otimes 2N}$**. -/
theorem trace_zeroKetProj_twoReplica_nQubitISBasis_sum {N : ℕ} (c : (Fin N → Bool) → ℂ) :
    (∀ s : Fin N → Bool,
      (Matrix.piKronecker (fun _ : Fin 2 ↦ zeroKetProj N) * nQubitISBasis s).trace = 1) ∧
    (Matrix.piKronecker (fun _ : Fin 2 ↦ zeroKetProj N) *
        ∑ s : Fin N → Bool, c s • nQubitISBasis s).trace = ∑ s : Fin N → Bool, c s := by
  have hz (h : Fin 2 → Fin N → Fin 2) :
      ((fun _ _ ↦ (0 : Fin 2)) = h) ↔ (h 0 = (fun _ ↦ 0) ∧ h 1 = (fun _ ↦ 0)) :=
    ⟨fun e ↦ ⟨congr_fun e.symm 0, congr_fun e.symm 1⟩,
      fun ⟨e0, e1⟩ ↦ funext fun r ↦ by fin_cases r <;> [exact e0.symm; exact e1.symm]⟩
  have hpk : Matrix.piKronecker (fun _ : Fin 2 ↦ zeroKetProj N) =
      Matrix.single (fun _ _ ↦ 0) (fun _ _ ↦ 0) 1 := by
    ext f g; simp only [Matrix.piKronecker_apply, Fin.prod_univ_two, zeroKetProj_apply,
      Matrix.single, Matrix.of_apply, hz]
    by_cases hf0 : f 0 = fun _ ↦ 0 <;> by_cases hf1 : f 1 = fun _ ↦ 0 <;>
      by_cases hg0 : g 0 = fun _ ↦ 0 <;> by_cases hg1 : g 1 = fun _ ↦ 0 <;>
      simp [hf0, hf1, hg0, hg1]
  have hsingle (s : Fin N → Bool) :
      (Matrix.piKronecker (fun _ : Fin 2 ↦ zeroKetProj N) * nQubitISBasis s).trace = 1 := by
    rw [hpk, trace_single_one_mul, nQubitISBasis_def, Matrix.submatrix_apply,
      Matrix.piKronecker_apply]
    exact Finset.prod_eq_one fun j _ ↦ by cases s j <;> simp [Equiv.piComm_apply]
  refine ⟨hsingle, ?_⟩; rw [Matrix.mul_sum, Matrix.trace_sum]
  exact Finset.sum_congr rfl fun s _ ↦ by
    rw [Matrix.mul_smul, Matrix.trace_smul, hsingle s, smul_eq_mul, mul_one]

/-! ### 3. CNOT transfer matrix, twirled Pauli-Lindblad noise, and MPS contraction -/

private lemma cnotBit_inv (x : Fin 2 → Fin 2) : ![x 0, x 0 + (x 0 + x 1)] = x := by
  ext i; fin_cases i <;> dsimp
  generalize x 0 = a; generalize x 1 = b; fin_cases a <;> fin_cases b <;> decide
private def cnotBitPerm : Equiv.Perm (Fin 2 → Fin 2) :=
  ⟨fun x ↦ ![x 0, x 0 + x 1], fun x ↦ ![x 0, x 0 + x 1], cnotBit_inv, cnotBit_inv⟩
/-- Two-qubit CNOT unitary matrix mapping $|x_0, x_1\rangle \mapsto |x_0, x_0 + x_1\rangle$. -/
def cnotMat : Matrix (Fin 2 → Fin 2) (Fin 2 → Fin 2) ℂ := cnotBitPerm.toPEquiv.toMatrix
@[simp] theorem cnotMat_apply (x y : Fin 2 → Fin 2) :
    cnotMat x y = if ![x 0, x 0 + x 1] = y then 1 else 0 := by
  simp only [cnotMat, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def,
    Option.some.injEq]; rfl
/-- Algebraic and unitarity properties of `cnotMat`: involution ($U^2 = I$), Hermiticity
($U^\dagger = U$), and membership in `unitaryGroup`. -/
theorem cnotMat_properties : cnotMat * cnotMat = 1 ∧ cnotMatᴴ = cnotMat ∧
    cnotMat ∈ Matrix.unitaryGroup (Fin 2 → Fin 2) ℂ :=
  let ⟨hsq, hct⟩ := involPermMat_sq_and_ct cnotBitPerm cnotBit_inv
  ⟨hsq, hct, permMat_mem_unitaryGroup cnotBitPerm⟩

private def cnotPauliPair : PauliOp × PauliOp → PauliOp × PauliOp
  | (.I, .I) => (.I, .I) | (.I, .X) => (.I, .X) | (.I, .Y) => (.Z, .Y) | (.I, .Z) => (.Z, .Z)
  | (.X, .I) => (.X, .X) | (.X, .X) => (.X, .I) | (.X, .Y) => (.Y, .Z) | (.X, .Z) => (.Y, .Y)
  | (.Y, .I) => (.Y, .X) | (.Y, .X) => (.Y, .I) | (.Y, .Y) => (.X, .Z) | (.Y, .Z) => (.X, .Y)
  | (.Z, .I) => (.Z, .I) | (.Z, .X) => (.Z, .X) | (.Z, .Y) => (.I, .Y) | (.Z, .Z) => (.I, .Z)
private def cnotPauliSign : PauliOp × PauliOp → ℤ | (.X, .Z) | (.Y, .Y) => -1 | _ => 1
private lemma cnotPauliPair_inv (P : PauliString 2) :
    (twoReplicaEquiv PauliOp).symm
      (cnotPauliPair ((twoReplicaEquiv PauliOp).symm (cnotPauliPair (P 0, P 1)) 0,
        (twoReplicaEquiv PauliOp).symm (cnotPauliPair (P 0, P 1)) 1)) = P := by
  have hp : cnotPauliPair (cnotPauliPair (P 0, P 1)) = (P 0, P 1) := by
    cases P 0 <;> cases P 1 <;> rfl
  ext i; fin_cases i <;> simp [hp]
/-- Involutory permutation of two-qubit Pauli strings induced by CNOT conjugation. -/
def cnotPauliPerm : Equiv.Perm (PauliString 2) :=
  ⟨fun P ↦ (twoReplicaEquiv PauliOp).symm (cnotPauliPair (P 0, P 1)),
    fun P ↦ (twoReplicaEquiv PauliOp).symm (cnotPauliPair (P 0, P 1)),
    cnotPauliPair_inv, cnotPauliPair_inv⟩

private lemma cnot_conj_pauliMat_I (q : PauliOp) (a0 a1 b0 b1 : Fin 2) :
    pauliMat .I a0 b0 * pauliMat q (a0 + a1) (b0 + b1) =
      (cnotPauliSign (.I, q) : ℂ) *
        (pauliMat (cnotPauliPair (.I, q)).1 a0 b0 *
          pauliMat (cnotPauliPair (.I, q)).2 a1 b1) := by
  fin_cases a0 <;> fin_cases a1 <;> fin_cases b0 <;> fin_cases b1 <;>
    cases q <;> simp [cnotPauliPair, cnotPauliSign]

private lemma cnot_conj_pauliMat_X (q : PauliOp) (a0 a1 b0 b1 : Fin 2) :
    pauliMat .X a0 b0 * pauliMat q (a0 + a1) (b0 + b1) =
      (cnotPauliSign (.X, q) : ℂ) *
        (pauliMat (cnotPauliPair (.X, q)).1 a0 b0 *
          pauliMat (cnotPauliPair (.X, q)).2 a1 b1) := by
  fin_cases a0 <;> fin_cases a1 <;> fin_cases b0 <;> fin_cases b1 <;>
    cases q <;> simp [cnotPauliPair, cnotPauliSign]

private lemma cnot_conj_pauliMat_Y (q : PauliOp) (a0 a1 b0 b1 : Fin 2) :
    pauliMat .Y a0 b0 * pauliMat q (a0 + a1) (b0 + b1) =
      (cnotPauliSign (.Y, q) : ℂ) *
        (pauliMat (cnotPauliPair (.Y, q)).1 a0 b0 *
          pauliMat (cnotPauliPair (.Y, q)).2 a1 b1) := by
  fin_cases a0 <;> fin_cases a1 <;> fin_cases b0 <;> fin_cases b1 <;>
    cases q <;> simp [cnotPauliPair, cnotPauliSign]

private lemma cnot_conj_pauliMat_Z (q : PauliOp) (a0 a1 b0 b1 : Fin 2) :
    pauliMat .Z a0 b0 * pauliMat q (a0 + a1) (b0 + b1) =
      (cnotPauliSign (.Z, q) : ℂ) *
        (pauliMat (cnotPauliPair (.Z, q)).1 a0 b0 *
          pauliMat (cnotPauliPair (.Z, q)).2 a1 b1) := by
  fin_cases a0 <;> fin_cases a1 <;> fin_cases b0 <;> fin_cases b1 <;>
    cases q <;> simp [cnotPauliPair, cnotPauliSign]

private lemma cnot_conj_pauliMat_entry (p q : PauliOp) (a0 a1 b0 b1 : Fin 2) :
    pauliMat p a0 b0 * pauliMat q (a0 + a1) (b0 + b1) =
      (cnotPauliSign (p, q) : ℂ) *
        (pauliMat (cnotPauliPair (p, q)).1 a0 b0 * pauliMat (cnotPauliPair (p, q)).2 a1 b1) := by
  cases p
  · exact cnot_conj_pauliMat_I q a0 a1 b0 b1
  · exact cnot_conj_pauliMat_X q a0 a1 b0 b1
  · exact cnot_conj_pauliMat_Y q a0 a1 b0 b1
  · exact cnot_conj_pauliMat_Z q a0 a1 b0 b1

/-- Deterministic $16 \times 16$ Pauli transfer matrix of a CNOT gate. -/
def cnotTransfer : Matrix (PauliString 2) (PauliString 2) ℝ :=
  Matrix.of fun P Q ↦ if Q = cnotPauliPerm P then 1 else 0

@[simp]
lemma cnotTransfer_apply (P Q : PauliString 2) :
    cnotTransfer P Q = if Q = cnotPauliPerm P then 1 else 0 := by rfl

/-- **CNOT signed Pauli conjugation and two-replica permutation transfer**. -/
theorem cnotMat_kronecker_conj_pauliStringOp (P : PauliString 2) :
    (∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      cnotMat * pauliStringOp P * cnotMat = (ε : ℂ) • pauliStringOp (cnotPauliPerm P)) ∧
    (cnotMat ⊗ₖ cnotMat) * (pauliStringOp P ⊗ₖ pauliStringOp P) * (cnotMat ⊗ₖ cnotMat) =
      pauliStringOp (cnotPauliPerm P) ⊗ₖ pauliStringOp (cnotPauliPerm P) ∧
    (cnotMat ⊗ₖ cnotMat) * (pauliStringOp P ⊗ₖ pauliStringOp P) * (cnotMat ⊗ₖ cnotMat) =
      ∑ Q : PauliString 2, (cnotTransfer P Q : ℂ) • (pauliStringOp Q ⊗ₖ pauliStringOp Q) := by
  let ε : ℤ := cnotPauliSign (P 0, P 1)
  have hε : ε = 1 ∨ ε = -1 := by dsimp [ε, cnotPauliSign]; cases P 0 <;> cases P 1 <;> simp
  have hconj : cnotMat * pauliStringOp P * cnotMat = (ε : ℂ) • pauliStringOp (cnotPauliPerm P) := by
    have hsub : cnotMat * pauliStringOp P * cnotMat =
        (pauliStringOp P).submatrix cnotBitPerm cnotBitPerm := by
      rw [cnotMat, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv,
        (rfl : cnotBitPerm.symm = cnotBitPerm)]; rfl
    rw [hsub]; ext x y
    simp only [Matrix.submatrix_apply, pauliStringOp_apply, Fin.prod_univ_two, cnotBitPerm,
      Equiv.coe_fn_mk, Matrix.smul_apply, smul_eq_mul, cnotPauliPerm,
      twoReplicaEquiv_symm_apply_zero, twoReplicaEquiv_symm_apply_one, ε]
    exact cnot_conj_pauliMat_entry (P 0) (P 1) (x 0) (x 1) (y 0) (y 1)
  have htwo : (cnotMat ⊗ₖ cnotMat) * (pauliStringOp P ⊗ₖ pauliStringOp P) * (cnotMat ⊗ₖ cnotMat) =
      pauliStringOp (cnotPauliPerm P) ⊗ₖ pauliStringOp (cnotPauliPerm P) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hconj, Matrix.smul_kronecker,
      Matrix.kronecker_smul, smul_smul,
      show (ε : ℂ) * (ε : ℂ) = 1 by rcases hε with h | h <;> rw [h] <;> norm_num, one_smul]
  refine ⟨⟨ε, hε, hconj⟩, htwo, ?_⟩; rw [htwo, Finset.sum_eq_single (cnotPauliPerm P)]
  · simp [cnotTransfer]
  · intro Q _ hQ; simp [cnotTransfer, hQ]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Two-site single-qubit twirling transfer matrix $(T \otimes T)$ on `PauliString 2`. -/
def twoSiteTwirlTransfer : Matrix (PauliString 2) (PauliString 2) ℝ :=
  (singleQubitTwirlTransfer ⊗ₖ singleQubitTwirlTransfer).submatrix
    (twoReplicaEquiv PauliOp) (twoReplicaEquiv PauliOp)
/-- Edge damping rate $\alpha_{PI}$ on support `{0}` of a two-qubit Pauli damping map `d`. -/
def edgeNoisePI (d : PauliString 2 → ℝ) : ℝ :=
  (1 / 3 : ℝ) * ∑ a ∈ ({.X, .Y, .Z} : Finset PauliOp), d ![a, .I]
/-- Edge damping rate $\alpha_{IP}$ on support `{1}` of a two-qubit Pauli damping map `d`. -/
def edgeNoiseIP (d : PauliString 2 → ℝ) : ℝ :=
  (1 / 3 : ℝ) * ∑ b ∈ ({.X, .Y, .Z} : Finset PauliOp), d ![.I, b]
/-- Edge damping rate $\alpha_{PP}$ on support `{0, 1}` of a two-qubit Pauli damping map `d`. -/
def edgeNoisePP (d : PauliString 2 → ℝ) : ℝ :=
  (1 / 9 : ℝ) * ∑ a ∈ ({.X, .Y, .Z} : Finset PauliOp),
    ∑ b ∈ ({.X, .Y, .Z} : Finset PauliOp), d ![a, b]
/-- Effective two-qubit Pauli transfer matrix from single-qubit twirling `Matrix.diagonal d`. -/
def twirledTwoQubitNoise (d : PauliString 2 → ℝ) : Matrix (PauliString 2) (PauliString 2) ℝ :=
  twoSiteTwirlTransfer * Matrix.diagonal d * twoSiteTwirlTransfer

private lemma singleQubitTwirl_quad (f : PauliOp → ℝ) (q p : PauliOp) :
    (∑ r : PauliOp, singleQubitTwirlTransfer q r * f r * singleQubitTwirlTransfer r p) =
      if q ≠ .I ↔ p ≠ .I then
        if p ≠ .I then (1 / 9 : ℝ) * ∑ r ∈ ({.X, .Y, .Z} : Finset PauliOp), f r else f .I
      else 0 := by
  have hs3 : ({.X, .Y, .Z} : Finset PauliOp).sum f = f .X + f .Y + f .Z := by
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_self,
      not_false_eq_true, Finset.sum_singleton]; ring
  rw [sum_pauliOp, hs3]; cases q <;> cases p <;> simp <;> ring
private lemma sum_pauliString_two (f : PauliString 2 → ℝ) :
    ∑ R : PauliString 2, f R = ∑ a : PauliOp, ∑ b : PauliOp, f ![a, b] := by
  have heq : ⇑(twoReplicaEquiv PauliOp).symm = fun p : PauliOp × PauliOp ↦ ![p.1, p.2] := by
    ext ⟨a, b⟩ i; fin_cases i <;> rfl
  rw [← Equiv.sum_comp (twoReplicaEquiv PauliOp).symm, heq, Fintype.sum_prod_type]
private lemma pauliSupport_eq_two_iff (Q P : PauliString 2) :
    (pauliSupport Q = pauliSupport P) ↔ ((Q 0 ≠ .I ↔ P 0 ≠ .I) ∧ (Q 1 ≠ .I ↔ P 1 ≠ .I)) := by
  rw [Finset.ext_iff]
  exact ⟨fun h ↦ ⟨by simpa using h 0, by simpa using h 1⟩,
    fun ⟨h0, h1⟩ j ↦ by fin_cases j <;> simpa using ‹_›⟩

/-- **Twirled two-qubit Pauli-Lindblad noise simplification** reducing `Matrix.diagonal d` to the
three support-sector rates `(edgeNoisePI, edgeNoiseIP, edgeNoisePP)`. -/
theorem twirledTwoQubitNoise_apply (d : PauliString 2 → ℝ) (hd : d (fun _ ↦ .I) = 1)
    (Q P : PauliString 2) :
    twirledTwoQubitNoise d Q P =
      if pauliSupport Q = pauliSupport P then
        match decide (P 0 ≠ .I), decide (P 1 ≠ .I) with
        | false, false => 1 | true, false => (1 / 3 : ℝ) * edgeNoisePI d
        | false, true => (1 / 3 : ℝ) * edgeNoiseIP d | true, true => (1 / 9 : ℝ) * edgeNoisePP d
      else 0 := by
  have hdI : d ![.I, .I] = 1 := by
    rwa [show (![.I, .I] : PauliString 2) = fun _ ↦ .I by ext i; fin_cases i <;> rfl]
  rw [twirledTwoQubitNoise, Matrix.mul_assoc, Matrix.mul_apply, sum_pauliString_two]
  simp only [pauliSupport_eq_two_iff]
  have hfact : (∑ a : PauliOp, ∑ b : PauliOp,
      twoSiteTwirlTransfer Q ![a, b] * (Matrix.diagonal d * twoSiteTwirlTransfer) ![a, b] P) =
      ∑ a : PauliOp, singleQubitTwirlTransfer (Q 0) a *
        (∑ b : PauliOp,
          singleQubitTwirlTransfer (Q 1) b * d ![a, b] * singleQubitTwirlTransfer b (P 1)) *
        singleQubitTwirlTransfer a (P 0) := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_; rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [Matrix.diagonal_mul, twoSiteTwirlTransfer, Matrix.submatrix_apply,
      Matrix.kroneckerMap_apply, twoReplicaEquiv_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rw [hfact]; simp_rw [singleQubitTwirl_quad (fun b ↦ d ![_, b]) (Q 1) (P 1),
    singleQubitTwirl_quad _ (Q 0) (P 0)]
  by_cases hQ0 : Q 0 = .I <;> by_cases hQ1 : Q 1 = .I <;>
    by_cases hP0 : P 0 = .I <;> by_cases hP1 : P 1 = .I <;>
    simp [hQ0, hQ1, hP0, hP1, hdI, edgeNoisePI, edgeNoiseIP, edgeNoisePP, ← Finset.mul_sum] <;>
    ring
/-- Column sums of `twirledTwoQubitNoise d` equal the four support-sector damping factors
`1`, `edgeNoisePI d`, `edgeNoiseIP d`, `edgeNoisePP d`. -/
theorem twirledTwoQubitNoise_col_sum (d : PauliString 2 → ℝ) (hd : d (fun _ ↦ .I) = 1)
    (P : PauliString 2) :
    ∑ Q : PauliString 2, twirledTwoQubitNoise d Q P =
      match decide (P 0 ≠ .I), decide (P 1 ≠ .I) with
      | false, false => 1 | true, false => edgeNoisePI d
      | false, true => edgeNoiseIP d | true, true => edgeNoisePP d := by
  simp_rw [twirledTwoQubitNoise_apply d hd]; rw [sum_pauliString_two]
  simp_rw [sum_pauliOp, pauliSupport_eq_two_iff]; cases P 0 <;> cases P 1 <;> simp <;> ring

/-- **Computational-basis $|+_{IZ}\rangle$ contraction on two replicas**. -/
theorem trace_zeroProj_twoReplica_pauliStringOp {N : ℕ} (Q : PauliString N)
    (p : PauliString N → ℂ) :
    ((zeroKetProj N ⊗ₖ zeroKetProj N) * (pauliStringOp Q ⊗ₖ pauliStringOp Q)).trace =
      (if ∀ j : Fin N, Q j = .I ∨ Q j = .Z then 1 else 0) ∧
    ((zeroKetProj N ⊗ₖ zeroKetProj N) *
        ∑ R : PauliString N, p R • (pauliStringOp R ⊗ₖ pauliStringOp R)).trace =
      ∑ R : PauliString N, p R * ∏ j : Fin N, (if R j = .I ∨ R j = .Z then (1 : ℂ) else 0) := by
  have h1 (R : PauliString N) :
      ((zeroKetProj N ⊗ₖ zeroKetProj N) * (pauliStringOp R ⊗ₖ pauliStringOp R)).trace =
        ∏ j : Fin N, (if R j = .I ∨ R j = .Z then (1 : ℂ) else 0) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.trace_kronecker, trace_zeroKetProj_mul,
      pauliStringOp_apply, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ by cases R j <;> simp
  have hprod (R : PauliString N) : (∏ j : Fin N, if R j = .I ∨ R j = .Z then (1 : ℂ) else 0) =
      if ∀ j : Fin N, R j = .I ∨ R j = .Z then 1 else 0 := by
    split_ifs with hall
    · exact Finset.prod_eq_one fun j _ ↦ by simp [hall j]
    · push Not at hall; obtain ⟨j, hj⟩ := hall
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj.1, hj.2])
  refine ⟨(h1 Q).trans (hprod Q), ?_⟩; rw [Matrix.mul_sum, Matrix.trace_sum]
  exact Finset.sum_congr rfl fun R _ ↦ by rw [Matrix.mul_smul, Matrix.trace_smul, h1 R, smul_eq_mul]

/-- Ordered chain product $A_0 A_1 \cdots A_{N-1}$ of rectangular matrices. -/
def matrixChainProd : ∀ {N : ℕ} (β : Fin (N + 1) → Type*)
    [∀ k, Fintype (β k)] [∀ k, DecidableEq (β k)],
    (∀ j : Fin N, Matrix (β j.castSucc) (β j.succ) ℂ) →
      Matrix (β ⟨0, Nat.zero_lt_succ N⟩) (β (Fin.last N)) ℂ
  | 0, β, _, _, _ => (1 : Matrix (β ⟨0, Nat.zero_lt_succ 0⟩) (β ⟨0, Nat.zero_lt_succ 0⟩) ℂ)
  | N + 1, β, _, _, A => A ⟨0, Nat.zero_lt_succ N⟩ *
      matrixChainProd (fun k : Fin (N + 1) ↦ β k.succ) (fun j : Fin N ↦ A j.succ)
@[simp] lemma matrixChainProd_zero (β : Fin 1 → Type*) [∀ k, Fintype (β k)] [∀ k, DecidableEq (β k)]
    (A : ∀ j : Fin 0, Matrix (β j.castSucc) (β j.succ) ℂ) : matrixChainProd β A =
      (1 : Matrix (β ⟨0, Nat.zero_lt_succ 0⟩) (β ⟨0, Nat.zero_lt_succ 0⟩) ℂ) := by rfl
@[simp] lemma matrixChainProd_succ {N : ℕ} (β : Fin (N + 2) → Type*) [∀ k, Fintype (β k)]
    [∀ k, DecidableEq (β k)] (A : ∀ j : Fin (N + 1), Matrix (β j.castSucc) (β j.succ) ℂ) :
    matrixChainProd β A = A ⟨0, Nat.zero_lt_succ N⟩ *
      matrixChainProd (fun k : Fin (N + 1) ↦ β k.succ) (fun j : Fin N ↦ A j.succ) := by rfl
private lemma matrixChainProd_const_one {N : ℕ} (f : Fin N → ℂ) (i j : Fin 1) :
    matrixChainProd (fun _ ↦ Fin 1) (fun k ↦ Matrix.of fun _ _ ↦ f k) i j = ∏ k : Fin N, f k := by
  rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; induction N with
  | zero => simp
  | succ N ih =>
    rw [matrixChainProd_succ, Matrix.mul_apply, Fin.sum_univ_one, Fin.prod_univ_succ, ← ih]; rfl

/-- Open-boundary matrix product state in the $N$-qubit Pauli basis with bond dimensions `χ`. -/
structure PauliMPS (N : ℕ) (χ : Fin (N + 1) → ℕ) where
  /-- Left open-boundary bond dimension equals `1`. -/
  h0 : χ 0 = 1
  /-- Right open-boundary bond dimension equals `1`. -/
  hN : χ (Fin.last N) = 1
  /-- Site tensor assigning a `χ_j × χ_{j+1}` matrix to each qubit `j` and Pauli character `p`. -/
  tensor : ∀ j : Fin N, PauliOp → Matrix (Fin (χ j.castSucc)) (Fin (χ j.succ)) ℂ
/-- Canonical index in the 1-dimensional left open-boundary bond space `Fin (χ ⟨0, _⟩)`. -/
def PauliMPS.leftIdx {N : ℕ} {χ : Fin (N + 1) → ℕ} (M : PauliMPS N χ) :
    Fin (χ ⟨0, Nat.zero_lt_succ N⟩) :=
  ⟨0, by rw [show (⟨0, Nat.zero_lt_succ N⟩ : Fin (N + 1)) = 0 from Fin.ext (Nat.zero_mod _).symm,
    M.h0]; exact Nat.zero_lt_one⟩
@[simp] lemma PauliMPS.leftIdx_val {N : ℕ} {χ : Fin (N + 1) → ℕ} (M : PauliMPS N χ) :
    (M.leftIdx : ℕ) = 0 := by rfl
/-- Canonical index in the 1-dimensional right open-boundary bond space `Fin (χ (Fin.last N))`. -/
def PauliMPS.rightIdx {N : ℕ} {χ : Fin (N + 1) → ℕ} (M : PauliMPS N χ) :
    Fin (χ (Fin.last N)) := ⟨0, by rw [M.hN]; exact Nat.zero_lt_one⟩
@[simp] lemma PauliMPS.rightIdx_val {N : ℕ} {χ : Fin (N + 1) → ℕ} (M : PauliMPS N χ) :
    (M.rightIdx : ℕ) = 0 := by rfl
/-- Scalar amplitude assigned by `M : PauliMPS N χ` to a Pauli string `P : PauliString N`. -/
def PauliMPS.eval {N : ℕ} {χ : Fin (N + 1) → ℕ} (M : PauliMPS N χ) (P : PauliString N) : ℂ :=
  matrixChainProd (fun k ↦ Fin (χ k)) (fun j ↦ M.tensor j (P j)) M.leftIdx M.rightIdx
theorem PauliMPS.eval_def {N : ℕ} {χ : Fin (N + 1) → ℕ} (M : PauliMPS N χ) (P : PauliString N) :
    M.eval P = matrixChainProd (fun k ↦ Fin (χ k)) (fun j ↦ M.tensor j (P j))
      M.leftIdx M.rightIdx := by rfl
/-- Exact bond-dimension-1 `PauliMPS` representation of `pauliStringOp Q`. -/
def PauliMPS.ofPauliString {N : ℕ} (Q : PauliString N) : PauliMPS N (fun _ ↦ 1) :=
  ⟨rfl, rfl, fun j p ↦ Matrix.of fun _ _ ↦ if p = Q j then 1 else 0⟩
/-- Exact bond-dimension-1 `PauliMPS` representation of $\ket{0}\bra{0}^{\otimes N}$. -/
def PauliMPS.zeroKet (N : ℕ) : PauliMPS N (fun _ ↦ 1) :=
  ⟨rfl, rfl, fun _ p ↦ Matrix.of fun _ _ ↦ if p = .I ∨ p = .Z then (1 / 2 : ℂ) else 0⟩
lemma PauliMPS.ofPauliString_tensor {N : ℕ} (Q : PauliString N) (j : Fin N) (p : PauliOp) :
    (PauliMPS.ofPauliString Q).tensor j p = Matrix.of fun _ _ ↦ if p = Q j then 1 else 0 := by rfl
lemma PauliMPS.zeroKet_tensor (N : ℕ) (j : Fin N) (p : PauliOp) :
    (PauliMPS.zeroKet N).tensor j p =
      Matrix.of fun _ _ ↦ if p = .I ∨ p = .Z then (1 / 2 : ℂ) else 0 := by rfl

/-- Exact Pauli-basis reconstruction of `pauliStringOp Q` and `zeroKetProj N` from their
bond-dimension-1 `PauliMPS` representations. -/
theorem pauliMPS_bondOne_representations {N : ℕ} (Q P : PauliString N) :
    (PauliMPS.ofPauliString Q).eval P = (if P = Q then 1 else 0) ∧
    (∑ R : PauliString N, (PauliMPS.ofPauliString Q).eval R • pauliStringOp R) = pauliStringOp Q ∧
    (PauliMPS.zeroKet N).eval P =
      (if ∀ j : Fin N, P j = .I ∨ P j = .Z then (1 / 2 : ℂ) ^ N else 0) ∧
    (∑ R : PauliString N, (PauliMPS.zeroKet N).eval R • pauliStringOp R) = zeroKetProj N := by
  have hevQ (R : PauliString N) : (PauliMPS.ofPauliString Q).eval R = if R = Q then 1 else 0 := by
    change matrixChainProd (fun _ ↦ Fin 1)
      (fun j ↦ Matrix.of fun _ _ ↦ if R j = Q j then 1 else 0) _ _ = _
    rw [matrixChainProd_const_one]; split_ifs with hRQ <;> [ (subst hRQ; simp);
      (obtain ⟨j, hj⟩ := Function.ne_iff.mp hRQ
       exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])) ]
  have hev0 (R : PauliString N) : (PauliMPS.zeroKet N).eval R =
      if ∀ j : Fin N, R j = .I ∨ R j = .Z then (1 / 2 : ℂ) ^ N else 0 := by
    change matrixChainProd (fun _ ↦ Fin 1)
      (fun j ↦ Matrix.of fun _ _ ↦ if R j = .I ∨ R j = .Z then (1 / 2 : ℂ) else 0) _ _ = _
    rw [matrixChainProd_const_one]; split_ifs with hall
    · rw [Finset.prod_eq_pow_card (b := (1 / 2 : ℂ)) fun j _ ↦ by simp [hall j]]; simp
    · push Not at hall; obtain ⟨j, hj⟩ := hall
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj.1, hj.2])
  refine ⟨hevQ P, by simp_rw [hevQ]; simp, hev0 P, ?_⟩
  conv_rhs => rw [pauli_basis_expansion (zeroKetProj N)]
  rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun R _ ↦ ?_
  rw [hev0 R, trace_zeroKetProj_mul, pauliStringOp_apply, smul_smul]; congr 1
  have htr : (∏ j : Fin N, pauliMat (R j) 0 0) =
      if ∀ j : Fin N, R j = .I ∨ R j = .Z then 1 else 0 := by
    split_ifs with hall
    · exact Finset.prod_eq_one fun j _ ↦ by rcases hall j with h | h <;> rw [h] <;> simp
    · push Not at hall; obtain ⟨j, hj⟩ := hall
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by cases hRj : R j <;> simp_all)
  rw [htr, one_div, inv_pow]; split_ifs <;> simp

/-- Local $(\chi_\omega \chi_\sigma \chi_O)$-dimensional transfer matrix at site `j` for three-MPS
contraction. -/
def mpsTripleLocalTransfer {N : ℕ} {χω χσ χO : Fin (N + 1) → ℕ}
    (Mω : PauliMPS N χω) (Mσ : PauliMPS N χσ) (MO : PauliMPS N χO) (j : Fin N) :
    Matrix ((Fin (χω j.castSucc) × Fin (χσ j.castSucc)) × Fin (χO j.castSucc))
      ((Fin (χω j.succ) × Fin (χσ j.succ)) × Fin (χO j.succ)) ℂ :=
  ∑ p : PauliOp, (Mω.tensor j p ⊗ₖ Mσ.tensor j p) ⊗ₖ MO.tensor j p

lemma mpsTripleLocalTransfer_def {N : ℕ} {χω χσ χO : Fin (N + 1) → ℕ}
    (Mω : PauliMPS N χω) (Mσ : PauliMPS N χσ) (MO : PauliMPS N χO) (j : Fin N) :
    mpsTripleLocalTransfer Mω Mσ MO j =
      ∑ p : PauliOp, (Mω.tensor j p ⊗ₖ Mσ.tensor j p) ⊗ₖ MO.tensor j p := by rfl
private lemma mpsTripleChain_eq_sum :
    ∀ (N : ℕ) {χω χσ χO : Fin (N + 1) → ℕ}
      (Tω : ∀ j : Fin N, PauliOp → Matrix (Fin (χω j.castSucc)) (Fin (χω j.succ)) ℂ)
      (Tσ : ∀ j : Fin N, PauliOp → Matrix (Fin (χσ j.castSucc)) (Fin (χσ j.succ)) ℂ)
      (TO : ∀ j : Fin N, PauliOp → Matrix (Fin (χO j.castSucc)) (Fin (χO j.succ)) ℂ),
      matrixChainProd (fun k ↦ (Fin (χω k) × Fin (χσ k)) × Fin (χO k))
        (fun j ↦ ∑ p : PauliOp, (Tω j p ⊗ₖ Tσ j p) ⊗ₖ TO j p) =
      ∑ P : PauliString N,
        (matrixChainProd (fun k ↦ Fin (χω k)) (fun j ↦ Tω j (P j)) ⊗ₖ
          matrixChainProd (fun k ↦ Fin (χσ k)) (fun j ↦ Tσ j (P j))) ⊗ₖ
          matrixChainProd (fun k ↦ Fin (χO k)) (fun j ↦ TO j (P j)) := by
  intro N; induction N with
  | zero => intro χω χσ χO Tω Tσ TO; simp [matrixChainProd_zero]
  | succ N ih =>
    intro χω χσ χO Tω Tσ TO; rw [matrixChainProd_succ,
      @ih (fun k ↦ χω k.succ) (fun k ↦ χσ k.succ) (fun k ↦ χO k.succ)
        (fun j ↦ Tω j.succ) (fun j ↦ Tσ j.succ) (fun j ↦ TO j.succ), Matrix.sum_mul]
    simp_rw [Matrix.mul_sum, ← Matrix.mul_kronecker_mul]
    let e : PauliOp × PauliString N ≃ PauliString (N + 1) :=
      { toFun q := Fin.cons q.1 q.2, invFun P := (P 0, Fin.tail P),
        left_inv q := by simp, right_inv P := Fin.cons_self_tail P }
    rw [← Fintype.sum_prod_type', ← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun ⟨p, P'⟩ _ ↦ ?_
    have hz : (⟨0, Nat.zero_lt_succ N⟩ : Fin (N + 1)) = 0 := Fin.ext (Nat.zero_mod (N + 1)).symm
    simp [e, hz, Fin.cons_zero, Fin.cons_succ]

/-- **Sequential three-MPS transfer-matrix contraction** equals the $4^N$-term Pauli overlap sum. -/
theorem mps_triple_contraction_eq_pauli_sum {N : ℕ} {χω χσ χO : Fin (N + 1) → ℕ}
    (Mω : PauliMPS N χω) (Mσ : PauliMPS N χσ) (MO : PauliMPS N χO) :
    matrixChainProd (fun k ↦ (Fin (χω k) × Fin (χσ k)) × Fin (χO k))
        (mpsTripleLocalTransfer Mω Mσ MO)
        ((Mω.leftIdx, Mσ.leftIdx), MO.leftIdx) ((Mω.rightIdx, Mσ.rightIdx), MO.rightIdx) =
      ∑ P : PauliString N, Mω.eval P * Mσ.eval P * MO.eval P :=
  (congr_fun₂ (mpsTripleChain_eq_sum N Mω.tensor Mσ.tensor MO.tensor)
    ((Mω.leftIdx, Mσ.leftIdx), MO.leftIdx)
    ((Mω.rightIdx, Mσ.rightIdx), MO.rightIdx)).trans (Matrix.sum_apply _ _ _ _)

end Papers.arxiv_2402_17911
