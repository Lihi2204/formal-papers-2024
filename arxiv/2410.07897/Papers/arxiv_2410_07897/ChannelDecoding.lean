module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evagoras Stylianou, Vladimir Sidorenko,
   Christian Deppe, Holger Boche, "Minimal Trellises for non-Degenerate and Degenerate Decoding
   of Quantum Stabilizer Codes", arXiv:2410.07897 (v1), https://arxiv.org/abs/2410.07897v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_07897.PauliStabilizer
public import Papers.arxiv_2410_07897.Trellis

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

/-!
# Stabilizer Action Converse, Depolarizing Channel, and Trellis Viterbi / Sum-Product Decoding

Formalizes the remaining parts of Section 3 (`sec:depol`) and the Viterbi / sum-product
decoding correctness statements from Sections 4 and 5 of Stylianou, Sidorenko, Deppe, and Boche
(`arXiv:2410.07897v1`):
- `StabilizerCode.eq_mul_mem_S_unitary_iff_eq_on_codespace`: two Pauli errors act identically on
  `C.codespace` if and only if they differ by right multiplication by an element of `C.S_unitary`.
- `depolarizingChannel`, `trace_depolarizingChannel`, `exists_syndrome_coset_rep`: single-qubit
  depolarizing superoperator and coset parameterization of syndrome fibers.
- `viterbiCostDP`, `viterbi_ndml_correct`: dynamic-programming Viterbi decoder on a trellis
  presenting `ρ * N` and equivalence with NDML probability maximization via `-log Pr`.
- `sumProdDP`, `sumProdDP_eq_sum_paths`, `sumProdDP_eq_sum_codewords`: forward sum-product DP
  over a layered trellis and exact coset sum-product evaluation at each goal vertex.
- `pauliEffMat`, `nQubitDepolarizingChannel`, `trace_nQubitDepolarizingChannel`,
  `nQubitDepolarizingChannel_one`, `tensorDensity`, `nQubitDepolarizingChannel_tensorDensity`:
  $n$-qubit memoryless depolarizing channel $\mathcal{N}_n = \mathcal{N}^{\otimes n}$.
- `padZeroState`, `extractLogicalState`, `qsc_decode_eq_of_eq_mul_S_unitary`,
  `qsc_decode_effective_eq_smul_of_coset`: Section 3 QSC communication model (`fig:com`) encoder,
  channel error, syndrome-based error estimation, and decoder recovery theorems.
-/

@[expose] public section

namespace Papers.arxiv_2410_07897

open QuantumInformation

/-! ### 1. Converse Characterization of Equal Action on the Stabilizer Codespace -/

namespace StabilizerCode
variable {n k : ℕ} (C : StabilizerCode n k)

private lemma toEuclideanLin_mul_matrix (A B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    Matrix.toEuclideanLin (A * B) = Matrix.toEuclideanLin A ∘ₗ Matrix.toEuclideanLin B := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, ← Matrix.toLin_mul]

private lemma toEuclideanLin_one_matrix :
    Matrix.toEuclideanLin (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = LinearMap.id := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_one]

private lemma toEuclideanLin_pauli_ne_zero (U : ↥(pauliQubitGroup n)) {ψ : QubitSpace n}
    (hψ : ψ ≠ 0) : Matrix.toEuclideanLin U.1.1 ψ ≠ 0 := by
  intro h0
  have hinv : (U⁻¹).1.1 * U.1.1 = 1 := by
    rw [Subgroup.coe_inv, ← Matrix.UnitaryGroup.mul_val, inv_mul_cancel,
      Matrix.UnitaryGroup.one_val]
  have h1 := congrArg (Matrix.toEuclideanLin (U⁻¹).1.1) h0
  rw [map_zero, ← LinearMap.comp_apply, ← toEuclideanLin_mul_matrix, hinv,
    toEuclideanLin_one_matrix, LinearMap.id_apply] at h1
  exact hψ h1

private lemma mem_codespace_of_comm_S_unitary {V : ↥(pauliQubitGroup n)}
    (hV : effOfPauli V ∈ C.N_group) {ψ : QubitSpace n} (hψ : ψ ∈ C.codespace) :
    Matrix.toEuclideanLin V.1.1 ψ ∈ C.codespace := by
  intro g hg
  have hinner : pauliInner (effOfPauli g) (effOfPauli V) = 0 := by
    rw [pauliInner_eq_symplecticForm]
    have hVeff : phaseVecEquiv n (effOfPauli V) ∈ C.N_eff :=
      (mem_pauliSubgroup (V := C.N_eff)).mp hV
    have hgS : phaseVecEquiv n (effOfPauli g) ∈ C.S_eff := by
      change (phaseVecEquiv n).symm (phaseVecEquiv n (effOfPauli g)) ∈ C.S_group
      rw [Equiv.symm_apply_apply]
      exact Subgroup.mem_map_of_mem effOfPauli hg
    exact (TauCeti.mem_symplecticDual.mp hVeff) (phaseVecEquiv n (effOfPauli g)) hgS
  have hcomm : g * V = V * g := (commute_iff_pauliInner_eq_zero n g V).mpr hinner
  rw [← LinearMap.comp_apply, ← toEuclideanLin_mul_matrix, ← Matrix.UnitaryGroup.mul_val,
    ← Subgroup.coe_mul, hcomm, Subgroup.coe_mul, Matrix.UnitaryGroup.mul_val,
    toEuclideanLin_mul_matrix, LinearMap.comp_apply, hψ g hg]

private lemma exists_ne_zero_mem_codespace : ∃ ψ : QubitSpace n, ψ ∈ C.codespace ∧ ψ ≠ 0 := by
  have _ : Nontrivial C.codespace := C.nontrivial_codespace
  obtain ⟨⟨ψ, hψC⟩, hψ0⟩ := exists_ne (0 : C.codespace)
  exact ⟨ψ, hψC, fun h ↦ hψ0 (Subtype.ext h)⟩

private lemma mem_N_group_of_id_on_codespace {U : ↥(pauliQubitGroup n)}
    (hU : ∀ ψ ∈ C.codespace, Matrix.toEuclideanLin U.1.1 ψ = ψ) :
    effOfPauli U ∈ C.N_group := by
  rw [← C.syndrome_eq_zero_iff_mem_N_group]
  ext i
  by_contra hne
  have hnot : ¬ ((C.gens i).1 * U = U * (C.gens i).1) := by
    rw [commute_iff_pauliInner_eq_zero]; exact hne
  have hanti := (commute_or_anticommute (C.gens i).1 U).resolve_left hnot
  obtain ⟨ψ, hψC, hψne⟩ := C.exists_ne_zero_mem_codespace
  have h1 : Matrix.toEuclideanLin (C.gens i).1.1.1 (Matrix.toEuclideanLin U.1.1 ψ) = ψ := by
    rw [hU ψ hψC, hψC _ (C.gens i).2]
  have h2 : Matrix.toEuclideanLin (C.gens i).1.1.1 (Matrix.toEuclideanLin U.1.1 ψ) = -ψ := by
    rw [← LinearMap.comp_apply, ← toEuclideanLin_mul_matrix, hanti, map_neg, LinearMap.neg_apply,
      toEuclideanLin_mul_matrix, LinearMap.comp_apply, hψC _ (C.gens i).2, hU ψ hψC]
  have hneg : (2 : ℂ) • ψ = 0 := by
    rw [two_smul]; nth_rw 1 [← h1]; rw [h2, neg_add_cancel]
  exact hψne ((smul_eq_zero_iff_right (two_ne_zero' ℂ)).mp hneg)

private lemma mem_S_group_of_id_on_codespace {U : ↥(pauliQubitGroup n)}
    (hU : ∀ ψ ∈ C.codespace, Matrix.toEuclideanLin U.1.1 ψ = ψ) :
    effOfPauli U ∈ C.S_group := by
  rw [← pauliSubgroup_phaseSubmodule C.S_group, mem_pauliSubgroup]
  change phaseVecEquiv n (effOfPauli U) ∈ C.S_eff
  rw [← TauCeti.symplecticDual_symplecticDual C.S_eff]
  change phaseVecEquiv n (effOfPauli U) ∈ TauCeti.symplecticDual C.N_eff
  rw [TauCeti.mem_symplecticDual]
  intro v hv
  by_contra hne
  let V := liftPauli ((phaseVecEquiv n).symm v)
  have hVN : effOfPauli V ∈ C.N_group := by
    rw [effOfPauli_liftPauli]
    exact (mem_pauliSubgroup (V := C.N_eff)).mpr (by rwa [(phaseVecEquiv n).apply_symm_apply])
  have hcomm_not : ¬ (V * U = U * V) := by
    rw [commute_iff_pauliInner_eq_zero, pauliInner_eq_symplecticForm, effOfPauli_liftPauli,
      (phaseVecEquiv n).apply_symm_apply]
    exact hne
  have hanti := (commute_or_anticommute V U).resolve_left hcomm_not
  obtain ⟨ψ, hψC, hψne⟩ := C.exists_ne_zero_mem_codespace
  have hVψC := C.mem_codespace_of_comm_S_unitary hVN hψC
  have hVψne := toEuclideanLin_pauli_ne_zero V hψne
  have h1 : Matrix.toEuclideanLin V.1.1 (Matrix.toEuclideanLin U.1.1 ψ) =
      Matrix.toEuclideanLin V.1.1 ψ := by rw [hU ψ hψC]
  have h2 : Matrix.toEuclideanLin V.1.1 (Matrix.toEuclideanLin U.1.1 ψ) =
      -Matrix.toEuclideanLin V.1.1 ψ := by
    rw [← LinearMap.comp_apply, ← toEuclideanLin_mul_matrix, hanti, map_neg, LinearMap.neg_apply,
      toEuclideanLin_mul_matrix, LinearMap.comp_apply, hU _ hVψC]
  have hneg : (2 : ℂ) • Matrix.toEuclideanLin V.1.1 ψ = 0 := by
    rw [two_smul]; nth_rw 1 [← h1]; rw [h2, neg_add_cancel]
  exact hVψne ((smul_eq_zero_iff_right (two_ne_zero' ℂ)).mp hneg)

private lemma scalar_eq_zero_of_eq_on_codespace {c : ZMod 4}
    (hc : ∀ ψ ∈ C.codespace,
      Matrix.toEuclideanLin
        (equivPauliQubitGroup n (c, fun _ ↦ false, fun _ ↦ false)).1.1 ψ = ψ) :
    c = 0 := by
  obtain ⟨ψ, hψC, hψne⟩ := C.exists_ne_zero_mem_codespace
  have hact := hc ψ hψC
  have hmat : (equivPauliQubitGroup n (c, fun _ ↦ false, fun _ ↦ false)).1.1 =
      pauliPhase c • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
    rw [equivPauliQubitGroup_apply, coe_pauliNUnitary]
    ext a b
    simp only [Matrix.smul_apply, smul_eq_mul, pauliNMat_def, pauliBitMat_false_false,
      Matrix.one_apply, mul_ite, mul_one, mul_zero]
    split_ifs with hab
    · subst hab; simp only [↓reduceIte, Finset.prod_const_one, mul_one]
    · obtain ⟨i, hi⟩ : ∃ i, a i ≠ b i := by
        by_contra hall; push Not at hall; exact hab (funext hall)
      exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i)
        (ite_eq_right_iff.mpr fun h ↦ absurd (finTwoEquiv.symm.injective h) hi))
  rw [hmat, map_smul, LinearMap.smul_apply, toEuclideanLin_one_matrix, LinearMap.id_apply] at hact
  have hph : pauliPhase c = 1 := by
    by_contra hne
    have : (pauliPhase c - 1) • ψ = 0 := by rw [sub_smul, one_smul, hact, sub_self]
    exact hne (sub_eq_zero.mp ((smul_eq_zero.mp this).resolve_right hψne))
  exact pauliPhase_injective (hph.trans pauliPhase_zero.symm)

/-- **Degeneracy characterization**: two Pauli errors act identically on `C.codespace` if and
only if they differ by right multiplication by an element of `C.S_unitary`. -/
theorem eq_mul_mem_S_unitary_iff_eq_on_codespace (E₁ E₂ : ↥(pauliQubitGroup n)) :
    (∀ ψ ∈ C.codespace, Matrix.toEuclideanLin E₁.1.1 ψ = Matrix.toEuclideanLin E₂.1.1 ψ) ↔
      ∃ A ∈ C.S_unitary, E₁ = E₂ * A := by
  refine ⟨fun heq ↦ ?_, fun ⟨A, hA, hE⟩ _ hψ ↦
    C.toEuclideanLin_eq_of_eq_mul_mem_S_unitary hA hE hψ⟩
  let U := E₂⁻¹ * E₁
  have hU_id : ∀ ψ ∈ C.codespace, Matrix.toEuclideanLin U.1.1 ψ = ψ := fun ψ hψ ↦ by
    have hinv : (E₂⁻¹).1.1 * E₂.1.1 = 1 := by
      rw [Subgroup.coe_inv, ← Matrix.UnitaryGroup.mul_val, inv_mul_cancel,
        Matrix.UnitaryGroup.one_val]
    rw [show U.1.1 = (E₂⁻¹).1.1 * E₁.1.1 from rfl, toEuclideanLin_mul_matrix,
      LinearMap.comp_apply, heq ψ hψ, ← LinearMap.comp_apply, ← toEuclideanLin_mul_matrix, hinv,
      toEuclideanLin_one_matrix, LinearMap.id_apply]
  obtain ⟨A, hA, hEA⟩ := C.mem_S_group_of_id_on_codespace hU_id
  have hker : A⁻¹ * U ∈ pauliScalarCenter n := by
    rw [← ker_effOfPauli, MonoidHom.mem_ker, map_mul, map_inv, hEA, inv_mul_cancel]
  obtain ⟨c, hc⟩ := hker
  have hc_id : ∀ ψ ∈ C.codespace,
      Matrix.toEuclideanLin
        (equivPauliQubitGroup n (c, fun _ ↦ false, fun _ ↦ false)).1.1 ψ = ψ := fun ψ hψ ↦ by
    have hZ : A⁻¹ * U = equivPauliQubitGroup n (c, fun _ ↦ false, fun _ ↦ false) := Subtype.ext hc
    rw [← hZ, show (A⁻¹ * U).1.1 = (A⁻¹).1.1 * U.1.1 from rfl, toEuclideanLin_mul_matrix,
      LinearMap.comp_apply, hU_id ψ hψ]
    exact hψ _ (C.S_unitary.inv_mem hA)
  have hc0 := C.scalar_eq_zero_of_eq_on_codespace hc_id
  have hZ1 : A⁻¹ * U = 1 := by
    apply Subtype.ext
    rw [hc, hc0]
    exact pauliNUnitary_zero_false_false
  have hUA : U = A := (inv_mul_eq_one.mp hZ1).symm
  refine ⟨A, hA, ?_⟩
  rw [← hUA]; simp [U]

/-- Effective-Pauli consequence of degeneracy: errors acting identically on `C.codespace` lie in
the same stabilizer coset in `P_1^n`. -/
theorem effOfPauli_mem_cosetMul_of_eq_on_codespace {E₁ E₂ : ↥(pauliQubitGroup n)}
    (heq : ∀ ψ ∈ C.codespace, Matrix.toEuclideanLin E₁.1.1 ψ = Matrix.toEuclideanLin E₂.1.1 ψ) :
    effOfPauli E₁ ∈ cosetMul (effOfPauli E₂) (C.S_group : Set (Fin n → Pauli1)) := by
  obtain ⟨A, hA, rfl⟩ := (C.eq_mul_mem_S_unitary_iff_eq_on_codespace E₁ E₂).mp heq
  exact ⟨effOfPauli A, Subgroup.mem_map_of_mem effOfPauli hA, map_mul effOfPauli E₂ A⟩

end StabilizerCode

/-! ### 2. Single-Qubit Depolarizing Channel and Syndrome Cosets -/

/-- Matrix representation of an effective single-qubit Pauli `a : Pauli1` (`pauliBitMat`). -/
noncomputable def pauli1Mat (a : Pauli1) : Matrix (Fin 2) (Fin 2) ℂ :=
  pauliBitMat a.toBool.1 a.toBool.2

@[simp] theorem pauli1Mat_I : pauli1Mat .I = 1 := pauliBitMat_false_false
@[simp] theorem pauli1Mat_X : pauli1Mat .X = pauliXMatC := pauliBitMat_true_false
@[simp] theorem pauli1Mat_Z : pauli1Mat .Z = pauliZMatC := pauliBitMat_false_true
@[simp] theorem pauli1Mat_Y : pauli1Mat .Y = pauliYMat := pauliBitMat_true_true

theorem pauli1Mat_mul_self (a : Pauli1) : pauli1Mat a * pauli1Mat a = 1 :=
  pauliBitMat_mul_self a.toBool.1 a.toBool.2

/-- Single-qubit depolarizing quantum channel $\mathcal{N}_p(\rho)$ on $2 \times 2$ complex
density matrices. -/
noncomputable def depolarizingChannel (p : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 - p : ℝ) : ℂ) • ρ +
    ((p / 3 : ℝ) : ℂ) • (pauliXMatC * ρ * pauliXMatC + pauliZMatC * ρ * pauliZMatC +
      pauliYMat * ρ * pauliYMat)

theorem depolarizingChannel_eq_sum (p : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    depolarizingChannel p ρ =
      ∑ a : Pauli1, ((depolarizingProb p a : ℝ) : ℂ) • (pauli1Mat a * ρ * pauli1Mat a) := by
  rw [show (Finset.univ : Finset Pauli1) = {.I, .X, .Z, .Y} from rfl,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [depolarizingChannel, depolarizingProb_I, depolarizingProb_X, depolarizingProb_Z,
    depolarizingProb_Y, pauli1Mat_I, pauli1Mat_X, pauli1Mat_Z, pauli1Mat_Y, Matrix.one_mul,
    Matrix.mul_one, smul_add, add_assoc]

theorem trace_depolarizingChannel (p : ℝ) (ρ : Matrix (Fin 2) (Fin 2) ℂ) :
    (depolarizingChannel p ρ).trace = ρ.trace := by
  rw [depolarizingChannel_eq_sum, Matrix.trace_sum]
  have htr : ∀ a : Pauli1, (pauli1Mat a * ρ * pauli1Mat a).trace = ρ.trace := fun a ↦ by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, pauli1Mat_mul_self, Matrix.one_mul]
  simp_rw [Matrix.trace_smul, htr, smul_eq_mul, ← Finset.sum_mul, ← Complex.ofReal_sum,
    sum_depolarizingProb, Complex.ofReal_one, one_mul]

/-- Every syndrome `σ : Fin (n - k) → ZMod 2` determines a coset `ρ * N` of `C.N_group`. -/
theorem exists_syndrome_coset_rep {n k : ℕ} (C : StabilizerCode n k) (σ : Fin (n - k) → ZMod 2) :
    ∃ ρ : Fin n → Pauli1,
      {e : Fin n → Pauli1 | C.syndrome e = σ} =
        cosetMul ρ (C.N_group : Set (Fin n → Pauli1)) := by
  obtain ⟨ρ, rfl⟩ := C.syndrome_surjective σ
  refine ⟨ρ, Set.ext fun e ↦ ?_⟩
  simp only [Set.mem_ofPred_eq, mem_cosetMul_iff, SetLike.mem_coe, C.syndrome_eq_iff]

/-! ### 3. Forward Sum-Product DP and Viterbi Min-Sum Decoding on Layered Trellises -/

section TrellisDP
variable {n : ℕ} {A : Fin n → Type*}

/-- Partial path prefix of length `k ≤ n` through a layered trellis `T`. -/
@[ext] structure PartialPath (T : Trellis n A) (k : ℕ) (hk : k ≤ n) where
  /-- Visited vertices at layers `0, ..., k`. -/
  verts : (s : Fin (k + 1)) → T.V (Fin.castLE (Nat.succ_le_succ hk) s)
  /-- Edge labels along the first `k` sections. -/
  word : (s : Fin k) → A (Fin.castLE hk s)
  edge_mem : ∀ s : Fin k,
    (verts s.castSucc, verts s.succ, word s) ∈ T.E (Fin.castLE hk s)

instance instFinitePartialPath (T : Trellis n A) (k : ℕ) (hk : k ≤ n) :
    Finite (PartialPath T k hk) := by
  let enc (p : PartialPath T k hk) :
      T.V ⟨0, Nat.zero_lt_succ n⟩ × ((s : Fin k) → T.E (Fin.castLE hk s)) :=
    (p.verts 0, fun s ↦ ⟨(_, _, _), p.edge_mem s⟩)
  refine Finite.of_injective enc fun p q h ↦ ?_
  have hv0 : p.verts 0 = q.verts 0 := congrArg Prod.fst h
  have hedge : ∀ s : Fin k,
      (p.verts s.castSucc, p.verts s.succ, p.word s) =
        (q.verts s.castSucc, q.verts s.succ, q.word s) := fun s ↦
    congrArg Subtype.val (congrFun (congrArg Prod.snd h) s)
  have hverts : ∀ s : Fin (k + 1), p.verts s = q.verts s := fun s ↦ by
    induction s using Fin.induction with
    | zero => exact hv0
    | succ s _ => exact (Prod.mk.inj (Prod.mk.inj (hedge s)).2).1
  ext s
  · exact hverts s
  · exact (Prod.mk.inj (Prod.mk.inj (hedge s)).2).2

instance instFiniteTrellisPath (T : Trellis n A) : Finite T.Path :=
  Finite.of_injective (fun p : T.Path ↦
    (⟨p.verts, p.word, p.edge_mem⟩ : PartialPath T n le_rfl))
    (fun p q h ↦ by cases p; cases q; simpa using h)

/-- Restriction of a length-`k + 1` partial path to its length-`k` prefix. -/
def PartialPath.init {T : Trellis n A} {k : ℕ} (hk : k < n) (p : PartialPath T (k + 1) hk) :
    PartialPath T k (Nat.le_of_lt hk) where
  verts s := p.verts s.castSucc
  word s := p.word s.castSucc
  edge_mem s := p.edge_mem s.castSucc

/-- Extension of a length-`k` partial path by one edge in section `k`. -/
def PartialPath.snoc {T : Trellis n A} {k : ℕ} (hk : k < n)
    (p : PartialPath T k (Nat.le_of_lt hk))
    {w : T.V ⟨k + 1, Nat.succ_lt_succ hk⟩} {a : A ⟨k, hk⟩}
    (he : (p.verts (Fin.last k), w, a) ∈ T.E ⟨k, hk⟩) : PartialPath T (k + 1) hk where
  verts s := Fin.lastCases (motive := fun s ↦ T.V (Fin.castLE (Nat.succ_le_succ hk) s))
    w (fun i ↦ p.verts i) s
  word s := Fin.lastCases (motive := fun s ↦ A (Fin.castLE hk s)) a (fun i ↦ p.word i) s
  edge_mem s := by
    induction s using Fin.lastCases with
    | last =>
      simp only [Fin.lastCases_castSucc, Fin.succ_last, Fin.lastCases_last]
      exact he
    | cast i =>
      simp only [Fin.lastCases_castSucc, Fin.succ_castSucc, Fin.castLE_castSucc]
      exact p.edge_mem i

private lemma partialPath_snoc_verts_last {T : Trellis n A} {k : ℕ} (hk : k < n)
    (p : PartialPath T k (Nat.le_of_lt hk)) {w : T.V ⟨k + 1, Nat.succ_lt_succ hk⟩}
    {a : A ⟨k, hk⟩} (he : (p.verts (Fin.last k), w, a) ∈ T.E ⟨k, hk⟩) :
    (p.snoc hk he).verts (Fin.last (k + 1)) = w := by
  simp [PartialPath.snoc]

private lemma partialPath_snoc_word_last {T : Trellis n A} {k : ℕ} (hk : k < n)
    (p : PartialPath T k (Nat.le_of_lt hk)) {w : T.V ⟨k + 1, Nat.succ_lt_succ hk⟩}
    {a : A ⟨k, hk⟩} (he : (p.verts (Fin.last k), w, a) ∈ T.E ⟨k, hk⟩) :
    (p.snoc hk he).word (Fin.last k) = a := by
  simp [PartialPath.snoc]

private lemma partialPath_snoc_word_castSucc {T : Trellis n A} {k : ℕ} (hk : k < n)
    (p : PartialPath T k (Nat.le_of_lt hk)) {w : T.V ⟨k + 1, Nat.succ_lt_succ hk⟩}
    {a : A ⟨k, hk⟩} (he : (p.verts (Fin.last k), w, a) ∈ T.E ⟨k, hk⟩) (s : Fin k) :
    (p.snoc hk he).word s.castSucc = p.word s := by
  simp [PartialPath.snoc]

private lemma partialPath_init_snoc {T : Trellis n A} {k : ℕ} (hk : k < n)
    (p : PartialPath T k (Nat.le_of_lt hk)) {w : T.V ⟨k + 1, Nat.succ_lt_succ hk⟩}
    {a : A ⟨k, hk⟩} (he : (p.verts (Fin.last k), w, a) ∈ T.E ⟨k, hk⟩) :
    (p.snoc hk he).init hk = p := by
  ext s
  · simp [PartialPath.init, PartialPath.snoc]
  · simp [PartialPath.init, PartialPath.snoc]

private lemma partialPath_snoc_init {T : Trellis n A} {k : ℕ} (hk : k < n)
    (p : PartialPath T (k + 1) hk) :
    (p.init hk).snoc hk (p.edge_mem (Fin.last k)) = p := by
  ext s
  · induction s using Fin.lastCases with
    | last => simp [PartialPath.snoc]
    | cast i => simp [PartialPath.snoc, PartialPath.init]
  · induction s using Fin.lastCases with
    | last => simp [PartialPath.snoc]
    | cast i => simp [PartialPath.snoc, PartialPath.init]

/-- Bijection between length-`n` partial paths and full trellis paths `T.Path`. -/
def partialPathLastEquiv (T : Trellis n A) : PartialPath T n le_rfl ≃ T.Path where
  toFun p := ⟨p.verts, p.word, p.edge_mem⟩
  invFun q := ⟨q.verts, q.word, q.edge_mem⟩
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable def partialPathZero {T : Trellis n A} (hk : 0 ≤ n)
    (v : T.V ⟨0, Nat.zero_lt_succ n⟩) : PartialPath T 0 hk where
  verts := Fin.lastCases (motive := fun s ↦ T.V (Fin.castLE (Nat.succ_le_succ hk) s))
    v finZeroElim
  word := finZeroElim
  edge_mem := finZeroElim

private lemma partialPath_zero_filter {T : Trellis n A} (hk : 0 ≤ n)
    [Fintype (PartialPath T 0 hk)] (v : T.V ⟨0, Nat.zero_lt_succ n⟩) :
    ((Finset.univ : Finset (PartialPath T 0 hk)).filter
        (fun p ↦ p.verts (Fin.last 0) = v)) = {partialPathZero hk v} := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  refine ⟨fun hp ↦ ?_, fun hp ↦ hp ▸ rfl⟩
  ext s
  · induction s using Fin.lastCases with
    | last => exact hp
    | cast i => exact Fin.elim0 i
  · exact Fin.elim0 s

/-- Forward sum-product dynamic programming table on trellis `T` with edge weights
`w : (t : Fin n) → A t → ℝ`. -/
noncomputable def sumProdDP (T : Trellis n A) (w : (t : Fin n) → A t → ℝ) :
    (k : ℕ) → (hk : k ≤ n) → T.V ⟨k, Nat.lt_succ_of_le hk⟩ → ℝ
  | 0, _, _ => 1
  | k + 1, hk, v' => by
    classical
    exact ∑ e ∈ (T.E ⟨k, hk⟩).filter (fun e ↦ e.2.1 = v'),
      sumProdDP T w k (Nat.le_of_lt hk) e.1 * w ⟨k, hk⟩ e.2.2

theorem sumProdDP_eq_sum_partialPaths (T : Trellis n A) (w : (t : Fin n) → A t → ℝ) :
    ∀ (k : ℕ) (hk : k ≤ n) (v : T.V ⟨k, Nat.lt_succ_of_le hk⟩),
      sumProdDP T w k hk v =
        ∑ p ∈ (@Finset.univ (PartialPath T k hk) (Fintype.ofFinite _)).filter
            (fun p ↦ p.verts (Fin.last k) = v),
          ∏ s : Fin k, w (Fin.castLE hk s) (p.word s)
  | 0, hk, v => by
    classical
    let _ : Fintype (PartialPath T 0 hk) := Fintype.ofFinite _
    rw [sumProdDP, partialPath_zero_filter hk v, Finset.sum_singleton, Fintype.prod_empty]
  | k + 1, hk, v' => by
    classical
    let _ : Fintype (PartialPath T (k + 1) hk) := Fintype.ofFinite _
    let _ : Fintype (PartialPath T k (Nat.le_of_lt hk)) := Fintype.ofFinite _
    rw [sumProdDP]
    have ih := fun u ↦ sumProdDP_eq_sum_partialPaths T w k (Nat.le_of_lt hk) u
    simp_rw [ih, Finset.sum_mul]
    let tk : Fin n := ⟨k, hk⟩
    let S₁ := (T.E tk).filter (fun e ↦ e.2.1 = v')
    let S₂ := fun x : T.V tk.castSucc × T.V tk.succ × A tk ↦
      (Finset.univ : Finset (PartialPath T k (Nat.le_of_lt hk))).filter
        (fun p ↦ p.verts (Fin.last k) = x.1)
    let f := fun (x : T.V tk.castSucc × T.V tk.succ × A tk)
        (i : PartialPath T k (Nat.le_of_lt hk)) ↦
      (∏ s : Fin k, w (Fin.castLE (Nat.le_of_lt hk) s) (i.word s)) * w tk x.2.2
    refine (Finset.sum_sigma' S₁ S₂ f).trans ?_
    refine Finset.sum_bij'
      (fun x hx ↦
        x.2.snoc hk (by
          simp only [S₁, S₂, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hx
          rw [hx.2]; exact hx.1.1))
      (fun p _ ↦
        ⟨(p.verts (Fin.last k).castSucc, p.verts (Fin.last (k + 1)), p.word (Fin.last k)),
          p.init hk⟩) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      simp only [S₁, S₂, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact (partialPath_snoc_verts_last hk x.2 _).trans hx.1.2
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp only [S₁, S₂, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨⟨p.edge_mem (Fin.last k), hp⟩, rfl⟩
    · intro x hx
      simp only [S₁, S₂, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      refine Sigma.ext ?_ (heq_of_eq (partialPath_init_snoc hk x.2 _))
      simp only [PartialPath.snoc, Fin.lastCases_castSucc, Fin.lastCases_last]
      rw [hx.2]
    · intro p _
      exact partialPath_snoc_init hk p
    · intro x _
      rw [Fin.prod_univ_castSucc]
      simp only [Fin.castLE_castSucc, partialPath_snoc_word_castSucc, partialPath_snoc_word_last]
      rfl

/-- At the final layer `n`, `sumProdDP` at vertex `v` equals the sum of path weight products
over all trellis paths terminating at `v`. -/
theorem sumProdDP_eq_sum_paths (T : Trellis n A) (w : (t : Fin n) → A t → ℝ)
    (v : T.V (Fin.last n)) :
    sumProdDP T w n le_rfl v =
      ∑ p ∈ (@Finset.univ T.Path (Fintype.ofFinite _)).filter
          (fun p ↦ p.verts (Fin.last n) = v),
        ∏ t : Fin n, w t (p.word t) := by
  classical
  let _ : Fintype (PartialPath T n le_rfl) := Fintype.ofFinite _
  let _ : Fintype T.Path := Fintype.ofFinite _
  rw [sumProdDP_eq_sum_partialPaths]
  refine Finset.sum_bij (fun p _ ↦ partialPathLastEquiv T p) ?_ ?_ ?_ fun _ _ ↦ rfl
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact hp
  · intro p₁ _ p₂ _ h
    exact (partialPathLastEquiv T).injective h
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    exact ⟨(partialPathLastEquiv T).symm q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩,
      (partialPathLastEquiv T).apply_symm_apply q⟩

/-- When `T` has a single root and is right-proper, `sumProdDP` at goal vertex `v` computes the
exact sum-product over the codewords realized by paths ending at `v`. -/
theorem sumProdDP_eq_sum_codewords [∀ t, Fintype (A t)] {T : Trellis n A}
    (hRoot : Fintype.card (T.V 0) = 1) (hRight : T.IsRightProper)
    (w : (t : Fin n) → A t → ℝ) (v : T.V (Fin.last n))
    (C_v : Set ((t : Fin n) → A t))
    [DecidablePred (· ∈ C_v)]
    (hC : ∀ c, c ∈ C_v ↔ ∃ p : T.Path, p.verts (Fin.last n) = v ∧ p.word = c) :
    sumProdDP T w n le_rfl v =
      ∑ c ∈ Finset.univ.filter (· ∈ C_v), ∏ t : Fin n, w t (c t) := by
  classical
  let _ : Fintype T.Path := Fintype.ofFinite _
  have hS : Subsingleton (T.V 0) := Fintype.card_le_one_iff_subsingleton.mp hRoot.le
  have hinj : Function.Injective (Trellis.Path.word (T := T)) := fun p₁ p₂ hw ↦ by
    ext t
    · suffices ∀ (k : ℕ) (hk : k ≤ t.1),
          p₁.verts ⟨k, Nat.lt_succ_of_le (Nat.le_trans hk (Nat.le_of_lt_succ t.2))⟩ =
            p₂.verts ⟨k, Nat.lt_succ_of_le (Nat.le_trans hk (Nat.le_of_lt_succ t.2))⟩ from
        this t.1 le_rfl
      intro k hk
      induction k with
      | zero => exact @Subsingleton.elim _ hS _ _
      | succ k ih =>
        let s : Fin n := ⟨k, Nat.lt_of_lt_of_le hk (Nat.le_of_lt_succ t.2)⟩
        have hprev : p₁.verts s.castSucc = p₂.verts s.castSucc := ih (Nat.le_of_succ_le hk)
        have hws : p₁.word s = p₂.word s := congr_fun hw s
        have he := p₁.edge_mem s
        rw [hprev, hws] at he
        exact hRight s _ _ _ _ he (p₂.edge_mem s)
    · exact congr_fun hw t
  rw [sumProdDP_eq_sum_paths]
  refine Finset.sum_bij (fun p _ ↦ p.word) ?_ (fun p₁ _ p₂ _ h ↦ hinj h) ?_ fun _ _ ↦ rfl
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact (hC p.word).mpr ⟨p, hp, rfl⟩
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    obtain ⟨p, hp, rfl⟩ := (hC c).mp hc
    exact ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩, rfl⟩

/-- Viterbi minimum-cost dynamic programming table over `WithTop ℝ` on trellis `T`. -/
noncomputable def viterbiCostDP (T : Trellis n A) (cost : (t : Fin n) → A t → ℝ) :
    (k : ℕ) → (hk : k ≤ n) → T.V ⟨k, Nat.lt_succ_of_le hk⟩ → WithTop ℝ
  | 0, _, _ => (0 : ℝ)
  | k + 1, hk, v' => by
    classical
    exact ((T.E ⟨k, hk⟩).filter (fun e ↦ e.2.1 = v')).inf
      (fun e ↦ viterbiCostDP T cost k (Nat.le_of_lt hk) e.1 + (cost ⟨k, hk⟩ e.2.2 : WithTop ℝ))

private lemma withTop_inf_add_coe (x y : WithTop ℝ) (c : ℝ) :
    (x ⊓ y) + (c : WithTop ℝ) = (x + c) ⊓ (y + c) := by
  rcases le_total x y with h | h
  · rw [inf_of_le_left h, inf_of_le_left (add_le_add h le_rfl)]
  · rw [inf_of_le_right h, inf_of_le_right (add_le_add h le_rfl)]

theorem viterbiCostDP_eq_inf_partialPaths (T : Trellis n A) (cost : (t : Fin n) → A t → ℝ) :
    ∀ (k : ℕ) (hk : k ≤ n) (v : T.V ⟨k, Nat.lt_succ_of_le hk⟩),
      viterbiCostDP T cost k hk v =
        ((@Finset.univ (PartialPath T k hk) (Fintype.ofFinite _)).filter
            (fun p ↦ p.verts (Fin.last k) = v)).inf
          (fun p ↦ ((∑ s : Fin k, cost (Fin.castLE hk s) (p.word s) : ℝ) : WithTop ℝ))
  | 0, hk, v => by
    classical
    let _ : Fintype (PartialPath T 0 hk) := Fintype.ofFinite _
    rw [viterbiCostDP, partialPath_zero_filter hk v, Finset.inf_singleton]
    simp
  | k + 1, hk, v' => by
    classical
    let _ : Fintype (PartialPath T (k + 1) hk) := Fintype.ofFinite _
    let _ : Fintype (PartialPath T k (Nat.le_of_lt hk)) := Fintype.ofFinite _
    rw [viterbiCostDP]
    have ih := fun u ↦ viterbiCostDP_eq_inf_partialPaths T cost k (Nat.le_of_lt hk) u
    simp_rw [ih]
    apply le_antisymm
    · refine Finset.le_inf fun p hp ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      let e : T.V ⟨k, Nat.lt_succ_of_le (Nat.le_of_lt hk)⟩ ×
          T.V ⟨k + 1, Nat.succ_lt_succ hk⟩ × A ⟨k, hk⟩ :=
        (p.verts (Fin.last k).castSucc, p.verts (Fin.last (k + 1)), p.word (Fin.last k))
      have he : e ∈ (T.E ⟨k, hk⟩).filter (fun e ↦ e.2.1 = v') :=
        Finset.mem_filter.mpr ⟨p.edge_mem (Fin.last k), hp⟩
      have hsub : ((Finset.univ : Finset (PartialPath T k (Nat.le_of_lt hk))).filter
            (fun q ↦ q.verts (Fin.last k) = e.1)).inf
            (fun q ↦ ((∑ s : Fin k,
              cost (Fin.castLE (Nat.le_of_lt hk) s) (q.word s) : ℝ) : WithTop ℝ)) ≤
          ((∑ s : Fin k,
            cost (Fin.castLE (Nat.le_of_lt hk) s) ((p.init hk).word s) : ℝ) : WithTop ℝ) :=
        Finset.inf_le (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
      refine le_trans (Finset.inf_le he) ?_
      refine le_trans (add_le_add hsub le_rfl) ?_
      rw [← WithTop.coe_add, Fin.sum_univ_castSucc]
      rfl
    · refine Finset.le_inf fun e he ↦ ?_
      simp only [Finset.mem_filter] at he
      let S := (Finset.univ : Finset (PartialPath T k (Nat.le_of_lt hk))).filter
        (fun q ↦ q.verts (Fin.last k) = e.1)
      have hsup : S.inf (fun q ↦ ((∑ s : Fin k,
            cost (Fin.castLE (Nat.le_of_lt hk) s) (q.word s) : ℝ) : WithTop ℝ)) +
          (cost ⟨k, hk⟩ e.2.2 : WithTop ℝ) =
          S.inf (fun q ↦ ((∑ s : Fin k,
            cost (Fin.castLE (Nat.le_of_lt hk) s) (q.word s) : ℝ) : WithTop ℝ) +
            (cost ⟨k, hk⟩ e.2.2 : WithTop ℝ)) := by
        induction S using Finset.induction_on with
        | empty => simp
        | insert q S' _ ihS =>
          rw [Finset.inf_insert, Finset.inf_insert, ← ihS, withTop_inf_add_coe]
      change _ ≤ S.inf _ + _
      rw [hsup]
      refine Finset.le_inf fun q hq ↦ ?_
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      let p := q.snoc hk (by rw [hq]; exact he.1)
      have hp : p ∈ (Finset.univ : Finset (PartialPath T (k + 1) hk)).filter
          (fun p ↦ p.verts (Fin.last (k + 1)) = v') := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact (partialPath_snoc_verts_last hk q _).trans he.2
      refine le_trans (Finset.inf_le hp) ?_
      rw [← WithTop.coe_add, Fin.sum_univ_castSucc]
      simp only [p, Fin.castLE_castSucc, partialPath_snoc_word_castSucc,
        partialPath_snoc_word_last]
      rfl

/-- **NDML Viterbi equivalence**: for positive single-qubit channel probabilities `p : Pauli1 → ℝ`
and any simple trellis `T` presenting `ρ * N`, a path `q : T.Path` attains the Viterbi minimum
negative log-likelihood `viterbiCostDP T (fun _ a ↦ -Real.log (p a))` if and only if its word
`q.word` maximizes `channelProb p` over the syndrome coset `ρ * N`. -/
theorem viterbi_ndml_correct {n k : ℕ} (C : StabilizerCode n k) (p : Pauli1 → ℝ)
    (hp : ∀ a : Pauli1, 0 < p a) (ρ : Fin n → Pauli1)
    {T : Trellis n (fun _ ↦ Pauli1)} (hP : T.PresentsCode (cosetMul ρ (C.N_group : Set _)))
    (q : T.Path) :
    ((∑ t : Fin n, -Real.log (p (q.word t)) : ℝ) : WithTop ℝ) =
        viterbiCostDP T (fun _ a ↦ -Real.log (p a)) n le_rfl (q.verts (Fin.last n)) ↔
      ∀ e ∈ cosetMul ρ (C.N_group : Set (Fin n → Pauli1)),
        channelProb p e ≤ channelProb p q.word := by
  classical
  let _ : Fintype (PartialPath T n le_rfl) := Fintype.ofFinite _
  let _ : Fintype T.Path := Fintype.ofFinite _
  have hS_last : Subsingleton (T.V (Fin.last n)) := T.subsingleton_V_last hP.1
  have hcost : ∀ q' : T.Path,
      (∑ t : Fin n, -Real.log (p (q'.word t))) = -Real.log (channelProb p q'.word) := fun q' ↦ by
    rw [channelProb_def, Real.log_prod (fun t _ ↦ (hp _).ne'), Finset.sum_neg_distrib]
  have hprob_pos : ∀ w : Fin n → Pauli1, 0 < channelProb p w :=
    fun w ↦ Finset.prod_pos fun t _ ↦ hp (w t)
  rw [viterbiCostDP_eq_inf_partialPaths]
  constructor
  · intro hmin e he
    rw [← hP.2, Trellis.mem_code_iff] at he
    obtain ⟨q', rfl⟩ := he
    have hq'_mem : (partialPathLastEquiv T).symm q' ∈
        (Finset.univ : Finset (PartialPath T n le_rfl)).filter
          (fun r ↦ r.verts (Fin.last n) = q.verts (Fin.last n)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, @Subsingleton.elim _ hS_last _ _⟩
    have hle := hmin.symm ▸ Finset.inf_le hq'_mem
    have hle_real : ∑ t : Fin n, -Real.log (p (q.word t)) ≤
        ∑ t : Fin n, -Real.log (p (q'.word t)) := by
      exact_mod_cast hle
    rw [hcost q, hcost q', neg_le_neg_iff] at hle_real
    exact (Real.log_le_log_iff (hprob_pos _) (hprob_pos _)).mp hle_real
  · intro hmax
    apply le_antisymm
    · refine Finset.le_inf fun r _ ↦ ?_
      let q' := partialPathLastEquiv T r
      have hmem : q'.word ∈ cosetMul ρ (C.N_group : Set (Fin n → Pauli1)) := by
        rw [← hP.2]; exact ⟨q', rfl⟩
      have hle_prob := hmax q'.word hmem
      have hle_real : ∑ t : Fin n, -Real.log (p (q.word t)) ≤
          ∑ t : Fin n, -Real.log (p (q'.word t)) := by
        rw [hcost q, hcost q', neg_le_neg_iff]
        exact (Real.log_le_log_iff (hprob_pos _) (hprob_pos _)).mpr hle_prob
      exact_mod_cast hle_real
    · exact Finset.inf_le
        (s := (Finset.univ : Finset (PartialPath T n le_rfl)).filter
          (fun r ↦ r.verts (Fin.last n) = q.verts (Fin.last n)))
        (f := fun r : PartialPath T n le_rfl ↦
          ((∑ t : Fin n, -Real.log (p (r.word t)) : ℝ) : WithTop ℝ))
        (Finset.mem_filter.mpr ⟨Finset.mem_univ ((partialPathLastEquiv T).symm q), rfl⟩)

end TrellisDP

section DepolarizingAndQSC

open scoped Matrix InnerProductSpace

/-! ### 4. $n$-Qubit Memoryless Depolarizing Channel $\mathcal{N}_n = \mathcal{N}^{\otimes n}$ -/

/-- Tensor-product $n$-qubit unitary matrix of an effective Pauli vector `e : Fin n → Pauli1`. -/
noncomputable def pauliEffMat {n : ℕ} (e : Fin n → Pauli1) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  pauliNMat 0 (fun i ↦ (e i).toBool.1) (fun i ↦ (e i).toBool.2)

theorem pauliEffMat_def {n : ℕ} (e : Fin n → Pauli1) :
    pauliEffMat e = pauliNMat 0 (fun i ↦ (e i).toBool.1) (fun i ↦ (e i).toBool.2) := rfl

theorem pauliEffMat_apply {n : ℕ} (e : Fin n → Pauli1) (a b : Fin n → Bool) :
    pauliEffMat e a b =
      ∏ i : Fin n, pauli1Mat (e i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm (b i)) := by
  simp [pauliEffMat, pauliNMat_def, pauli1Mat]

@[simp] theorem pauliEffMat_conjTranspose {n : ℕ} (e : Fin n → Pauli1) :
    (pauliEffMat e)ᴴ = pauliEffMat e := by
  simp [pauliEffMat]

@[simp] theorem pauliEffMat_mul_self {n : ℕ} (e : Fin n → Pauli1) :
    pauliEffMat e * pauliEffMat e = 1 := by
  rw [pauliEffMat, pauliNMat_mul]
  have hz : ∀ i : Fin n,
      pauliMulPhase (e i).toBool.1 (e i).toBool.2 (e i).toBool.1 (e i).toBool.2 = 0 :=
    fun i ↦ pauliMulPhase_self _ _
  simp_rw [hz, Finset.sum_const_zero, add_zero, Bool.xor_self, pauliNMat_zero_false_false]

theorem pauliEffMat_mem_unitaryGroup {n : ℕ} (e : Fin n → Pauli1) :
    pauliEffMat e ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  pauliNMat_mem_unitaryGroup 0 _ _

/-- $n$-qubit memoryless depolarizing channel
$\mathcal{N}_n(\rho) = \sum_{e \in P_1^n} \Pr(e)\, E_e \rho E_e^\dagger$ (`L307`). -/
noncomputable def nQubitDepolarizingChannel {n : ℕ} (p : ℝ)
    (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  ∑ e : Fin n → Pauli1,
    ((channelProb (depolarizingProb p) e : ℝ) : ℂ) • (pauliEffMat e * ρ * (pauliEffMat e)ᴴ)

theorem nQubitDepolarizingChannel_def {n : ℕ} (p : ℝ)
    (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    nQubitDepolarizingChannel p ρ =
      ∑ e : Fin n → Pauli1,
        ((channelProb (depolarizingProb p) e : ℝ) : ℂ) •
          (pauliEffMat e * ρ * (pauliEffMat e)ᴴ) := rfl

/-- The $n$-qubit memoryless depolarizing channel is trace-preserving. -/
theorem trace_nQubitDepolarizingChannel {n : ℕ} (p : ℝ)
    (ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    (nQubitDepolarizingChannel p ρ).trace = ρ.trace := by
  rw [nQubitDepolarizingChannel, Matrix.trace_sum]
  have htr : ∀ e : Fin n → Pauli1,
      (pauliEffMat e * ρ * (pauliEffMat e)ᴴ).trace = ρ.trace := fun e ↦ by
    rw [pauliEffMat_conjTranspose, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
      pauliEffMat_mul_self, Matrix.one_mul]
  simp_rw [Matrix.trace_smul, htr, smul_eq_mul, ← Finset.sum_mul, ← Complex.ofReal_sum,
    sum_channelProb_eq_one (sum_depolarizingProb p), Complex.ofReal_one, one_mul]

private lemma reindex_singleQubitIndexEquiv_pauliEffMat (e : Fin 1 → Pauli1) :
    Matrix.reindexRingEquiv ℂ singleQubitIndexEquiv (pauliEffMat e) = pauli1Mat (e 0) := by
  rw [pauliEffMat, reindex_singleQubitIndexEquiv_pauliNMat, pauliOneMat_def, pauliPhase_zero,
    one_smul]
  rfl

/-- For `n = 1`, `nQubitDepolarizingChannel` agrees with `depolarizingChannel` under the canonical
index equivalence `singleQubitIndexEquiv : (Fin 1 → Bool) ≃ Fin 2`. -/
theorem nQubitDepolarizingChannel_one (p : ℝ)
    (ρ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) :
    Matrix.reindexRingEquiv ℂ singleQubitIndexEquiv (nQubitDepolarizingChannel p ρ) =
      depolarizingChannel p (Matrix.reindexRingEquiv ℂ singleQubitIndexEquiv ρ) := by
  rw [nQubitDepolarizingChannel, map_sum, depolarizingChannel_eq_sum]
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) Pauli1) _ _ fun e ↦ ?_
  have hsmul : ∀ (c : ℂ) (M : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ),
      Matrix.reindexRingEquiv ℂ singleQubitIndexEquiv (c • M) =
        c • Matrix.reindexRingEquiv ℂ singleQubitIndexEquiv M := fun c M ↦ by ext i j; rfl
  rw [hsmul, map_mul, map_mul, pauliEffMat_conjTranspose,
    reindex_singleQubitIndexEquiv_pauliEffMat, channelProb_def, Fin.prod_univ_one]
  rfl

/-- Product density matrix $\bigotimes_{i=0}^{n-1} \sigma_i$ on `Fin n → Bool` indexed
computational-basis states. -/
def tensorDensity {n : ℕ} (σs : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.of fun a b ↦ ∏ i : Fin n, σs i (finTwoEquiv.symm (a i)) (finTwoEquiv.symm (b i))

theorem tensorDensity_def {n : ℕ} (σs : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    tensorDensity σs =
      Matrix.of fun a b ↦
        ∏ i : Fin n, σs i (finTwoEquiv.symm (a i)) (finTwoEquiv.symm (b i)) := rfl

theorem tensorDensity_apply {n : ℕ} (σs : Fin n → Matrix (Fin 2) (Fin 2) ℂ)
    (a b : Fin n → Bool) :
    tensorDensity σs a b =
      ∏ i : Fin n, σs i (finTwoEquiv.symm (a i)) (finTwoEquiv.symm (b i)) := rfl

theorem pauliEffMat_eq_tensorDensity {n : ℕ} (e : Fin n → Pauli1) :
    pauliEffMat e = tensorDensity (fun i ↦ pauli1Mat (e i)) := by
  ext a b; exact pauliEffMat_apply e a b

theorem tensorDensity_mul {n : ℕ} (As Bs : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    tensorDensity As * tensorDensity Bs = tensorDensity (fun i ↦ As i * Bs i) := by
  classical
  ext a c
  rw [Matrix.mul_apply, tensorDensity_apply]
  simp only [tensorDensity_apply, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum fun i b' ↦
    As i (finTwoEquiv.symm (a i)) (finTwoEquiv.symm b') *
      Bs i (finTwoEquiv.symm b') (finTwoEquiv.symm (c i))]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Matrix.mul_apply]
  exact Fintype.sum_equiv finTwoEquiv.symm _ _ fun _ ↦ rfl

/-- Tensor-product factorization $\mathcal{N}_n(\bigotimes_{i=0}^{n-1} \sigma_i) =
\bigotimes_{i=0}^{n-1} \mathcal{N}(\sigma_i)$ matching $\mathcal{N}_n = \mathcal{N}^{\otimes n}$
(`L307`). -/
theorem nQubitDepolarizingChannel_tensorDensity {n : ℕ} (p : ℝ)
    (σs : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    nQubitDepolarizingChannel p (tensorDensity σs) =
      tensorDensity (fun i ↦ depolarizingChannel p (σs i)) := by
  classical
  ext a b
  rw [nQubitDepolarizingChannel, Matrix.sum_apply, tensorDensity_apply]
  have hterm : ∀ e : Fin n → Pauli1,
      (((channelProb (depolarizingProb p) e : ℝ) : ℂ) •
          (pauliEffMat e * tensorDensity σs * (pauliEffMat e)ᴴ)) a b =
        ∏ i : Fin n, ((depolarizingProb p (e i) : ℝ) : ℂ) *
          (pauli1Mat (e i) * σs i * pauli1Mat (e i))
            (finTwoEquiv.symm (a i)) (finTwoEquiv.symm (b i)) := fun e ↦ by
    rw [pauliEffMat_conjTranspose, pauliEffMat_eq_tensorDensity, tensorDensity_mul,
      tensorDensity_mul, Matrix.smul_apply, smul_eq_mul, tensorDensity_apply,
      channelProb_def, Complex.ofReal_prod, ← Finset.prod_mul_distrib]
  simp_rw [hterm, ← Fintype.prod_sum fun i x ↦
    ((depolarizingProb p x : ℝ) : ℂ) *
      (pauli1Mat x * σs i * pauli1Mat x) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm (b i))]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [depolarizingChannel_eq_sum, Matrix.sum_apply]
  rfl

/-! ### 5. Section 3 QSC Communication Model and Stabilizer Recovery (`fig:com`) -/

/-- Zero-padded encoding input $|\psi\rangle \otimes |0\rangle^{n-k} \in \mathrm{QubitSpace}(n)$
for a $[[n, k]]$ stabilizer code `C` and logical state `φ : QubitSpace k` (`fig:com`, `L309`). -/
def padZeroState {n k : ℕ} (C : StabilizerCode n k) (φ : QubitSpace k) : QubitSpace n :=
  WithLp.toLp 2 fun x : Fin n → Bool ↦
    if ∀ i : Fin n, k ≤ i.1 → x i = false then
      φ.ofLp (fun i : Fin k ↦ x (Fin.castLE C.hk i))
    else 0

theorem padZeroState_def {n k : ℕ} (C : StabilizerCode n k) (φ : QubitSpace k) :
    padZeroState C φ = WithLp.toLp 2 fun x : Fin n → Bool ↦
      if ∀ i : Fin n, k ≤ i.1 → x i = false then
        φ.ofLp (fun i : Fin k ↦ x (Fin.castLE C.hk i))
      else 0 := rfl

@[simp] theorem padZeroState_apply {n k : ℕ} (C : StabilizerCode n k) (φ : QubitSpace k)
    (x : Fin n → Bool) :
    (padZeroState C φ).ofLp x =
      if ∀ i : Fin n, k ≤ i.1 → x i = false then
        φ.ofLp (fun i : Fin k ↦ x (Fin.castLE C.hk i))
      else 0 := rfl

/-- Projection extracting the logical $k$-qubit state $\langle 0|^{\otimes (n-k)}$ component
from an $n$-qubit state `ψ : QubitSpace n` (`fig:com`). -/
def extractLogicalState {n k : ℕ} (C : StabilizerCode n k) (ψ : QubitSpace n) : QubitSpace k :=
  let _ := C.hk
  WithLp.toLp 2 fun y : Fin k → Bool ↦
    ψ.ofLp (fun i : Fin n ↦ if h : i.1 < k then y ⟨i.1, h⟩ else false)

theorem extractLogicalState_def {n k : ℕ} (C : StabilizerCode n k) (ψ : QubitSpace n) :
    extractLogicalState C ψ = WithLp.toLp 2 fun y : Fin k → Bool ↦
      ψ.ofLp (fun i : Fin n ↦ if h : i.1 < k then y ⟨i.1, h⟩ else false) := rfl

@[simp] theorem extractLogicalState_apply {n k : ℕ} (C : StabilizerCode n k) (ψ : QubitSpace n)
    (y : Fin k → Bool) :
    (extractLogicalState C ψ).ofLp y =
      ψ.ofLp (fun i : Fin n ↦ if h : i.1 < k then y ⟨i.1, h⟩ else false) := rfl

@[simp] theorem extractLogicalState_padZeroState {n k : ℕ} (C : StabilizerCode n k)
    (φ : QubitSpace k) : extractLogicalState C (padZeroState C φ) = φ := by
  ext y
  rw [extractLogicalState_apply, padZeroState_apply, ite_eq_left_iff.mpr (fun h ↦
    absurd (fun i hi ↦ dite_eq_right_iff.mpr fun hlt ↦ absurd hlt (Nat.not_lt.mpr hi)) h)]
  refine congrArg φ.ofLp (funext fun i ↦ ?_)
  split_ifs with h
  · rfl
  · exact absurd i.2 h

@[simp] theorem padZeroState_zero {n k : ℕ} (C : StabilizerCode n k) :
    padZeroState C 0 = 0 := by
  ext x; simp

theorem padZeroState_add {n k : ℕ} (C : StabilizerCode n k) (φ₁ φ₂ : QubitSpace k) :
    padZeroState C (φ₁ + φ₂) = padZeroState C φ₁ + padZeroState C φ₂ := by
  ext x; simp only [padZeroState_apply, PiLp.add_apply]; split_ifs <;> simp

@[simp] theorem padZeroState_smul {n k : ℕ} (C : StabilizerCode n k) (c : ℂ) (φ : QubitSpace k) :
    padZeroState C (c • φ) = c • padZeroState C φ := by
  ext x; simp only [padZeroState_apply, PiLp.smul_apply, smul_eq_mul]; split_ifs <;> simp

@[simp] theorem extractLogicalState_zero {n k : ℕ} (C : StabilizerCode n k) :
    extractLogicalState C 0 = 0 := by
  ext y; simp

theorem extractLogicalState_add {n k : ℕ} (C : StabilizerCode n k) (ψ₁ ψ₂ : QubitSpace n) :
    extractLogicalState C (ψ₁ + ψ₂) = extractLogicalState C ψ₁ + extractLogicalState C ψ₂ := by
  ext y; simp

@[simp] theorem extractLogicalState_smul {n k : ℕ} (C : StabilizerCode n k) (c : ℂ)
    (ψ : QubitSpace n) : extractLogicalState C (c • ψ) = c • extractLogicalState C ψ := by
  ext y; simp

theorem padZeroState_ket {n k : ℕ} (C : StabilizerCode n k) (y : Fin k → Bool) :
    padZeroState C (ket y) =
      ket (fun i : Fin n ↦ if h : i.1 < k then y ⟨i.1, h⟩ else false) := by
  ext x
  simp only [padZeroState_apply, ket_apply]
  by_cases hp : ∀ i : Fin n, k ≤ i.1 → x i = false
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hp h]
    have hiff : (fun i : Fin k ↦ x (Fin.castLE C.hk i)) = y ↔
        x = fun i : Fin n ↦ if h : i.1 < k then y ⟨i.1, h⟩ else false := by
      constructor
      · intro heq; funext i
        split_ifs with hi
        · exact congrFun heq ⟨i.1, hi⟩
        · exact hp i (Nat.le_of_not_lt hi)
      · intro heq; funext i
        have h1 := congrFun heq (Fin.castLE C.hk i)
        simpa [i.2] using h1
    simp only [hiff]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp]
    exact (ite_eq_right_iff.mpr fun h ↦ absurd (fun i hi ↦ by
      rw [h]; exact dite_eq_right_iff.mpr fun hlt ↦ absurd hlt (Nat.not_lt.mpr hi)) hp).symm

theorem inner_padZeroState {n k : ℕ} (C : StabilizerCode n k) (φ₁ φ₂ : QubitSpace k) :
    ⟪padZeroState C φ₁, padZeroState C φ₂⟫_ℂ = ⟪φ₁, φ₂⟫_ℂ := by
  classical
  simp only [PiLp.inner_apply, padZeroState_apply]
  have hite : ∀ x : Fin n → Bool,
      ⟪if ∀ i : Fin n, k ≤ i.1 → x i = false then
          φ₁.ofLp (fun i : Fin k ↦ x (Fin.castLE C.hk i)) else 0,
        if ∀ i : Fin n, k ≤ i.1 → x i = false then
          φ₂.ofLp (fun i : Fin k ↦ x (Fin.castLE C.hk i)) else 0⟫_ℂ =
      if ∀ i : Fin n, k ≤ i.1 → x i = false then
        ⟪φ₁.ofLp (fun i : Fin k ↦ x (Fin.castLE C.hk i)),
          φ₂.ofLp (fun i : Fin k ↦ x (Fin.castLE C.hk i))⟫_ℂ
      else 0 := fun x ↦ by split_ifs <;> simp
  simp_rw [hite, ← Finset.sum_filter]
  refine (Finset.sum_bij (fun y _ i ↦ if h : i.1 < k then y ⟨i.1, h⟩ else false)
    ?_ ?_ ?_ ?_).symm
  · intro y _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi ↦
      dite_eq_right_iff.mpr fun hlt ↦ absurd hlt (Nat.not_lt.mpr hi)⟩
  · intro y₁ _ y₂ _ h
    funext i
    have h1 := congrFun h (Fin.castLE C.hk i)
    simpa [i.2] using h1
  · intro x hx
    refine ⟨fun i ↦ x (Fin.castLE C.hk i), Finset.mem_univ _, ?_⟩
    funext i
    split_ifs with hi
    · rfl
    · exact ((Finset.mem_filter.mp hx).2 i (Nat.le_of_not_lt hi)).symm
  · intro y _
    have hy : (fun i : Fin k ↦ if h : (Fin.castLE C.hk i).1 < k then
        y ⟨(Fin.castLE C.hk i).1, h⟩ else false) = y := funext fun i ↦ by
      split_ifs with h
      · rfl
      · exact absurd i.2 h
    rw [hy]

@[simp] theorem norm_padZeroState {n k : ℕ} (C : StabilizerCode n k) (φ : QubitSpace k) :
    ‖padZeroState C φ‖ = ‖φ‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), inner_padZeroState, ← norm_eq_sqrt_re_inner (𝕜 := ℂ)]

private lemma toEuclideanLin_mul_mat {n : ℕ}
    (A B : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    Matrix.toEuclideanLin (A * B) = Matrix.toEuclideanLin A ∘ₗ Matrix.toEuclideanLin B := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, ← Matrix.toLin_mul]

private lemma toEuclideanLin_one_mat {n : ℕ} :
    Matrix.toEuclideanLin (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = LinearMap.id := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_one]

private lemma toEuclideanLin_unitary_inv_mul {n : ℕ}
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ) (ψ : QubitSpace n) :
    Matrix.toEuclideanLin (U⁻¹).1 (Matrix.toEuclideanLin U.1 ψ) = ψ := by
  have hmul : (U⁻¹).1 * U.1 = 1 := by
    rw [← Matrix.UnitaryGroup.mul_val, inv_mul_cancel, Matrix.UnitaryGroup.one_val]
  rw [← LinearMap.comp_apply, ← toEuclideanLin_mul_mat, hmul, toEuclideanLin_one_mat,
    LinearMap.id_apply]

private lemma toEuclideanLin_pauli_inv_mul {n : ℕ}
    (E : ↥(pauliQubitGroup n)) (ψ : QubitSpace n) :
    Matrix.toEuclideanLin (E⁻¹).1.1 (Matrix.toEuclideanLin E.1.1 ψ) = ψ := by
  rw [Subgroup.coe_inv]
  exact toEuclideanLin_unitary_inv_mul E.1 ψ

private lemma pauliNMat_scalar_eq {n : ℕ} (c : ZMod 4) :
    pauliNMat (n := n) c (fun _ ↦ false) (fun _ ↦ false) =
      pauliPhase c • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
  rw [← pauliNMat_zero_false_false (n := n)]
  ext a b
  rw [Matrix.smul_apply, smul_eq_mul, pauliNMat_def, pauliNMat_def, pauliPhase_zero, one_mul]

/-- Every canonical unity-phase Pauli lift `liftPauli e` is Hermitian (`Êᴴ = Ê`). -/
theorem liftPauli_conjTranspose {n : ℕ} (e : Fin n → Pauli1) :
    (liftPauli e).1.1ᴴ = (liftPauli e).1.1 :=
  pauliEffMat_conjTranspose e

/-- Exact recovery in the QSC communication model (`fig:com`, `L309`, `L353–357`): if the channel
error `E` and syndrome-processed estimate `Ê` satisfy `E = Ê * A` for a stabilizer element
`A ∈ C.S_unitary`, then `U⁻¹ Ê⁻¹ E U (|φ⟩ ⊗ |0⟩^{n-k}) = |φ⟩ ⊗ |0⟩^{n-k}`. -/
theorem qsc_decode_eq_of_eq_mul_S_unitary {n k : ℕ} (C : StabilizerCode n k)
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ)
    (hU : ∀ φ : QubitSpace k, Matrix.toEuclideanLin U.1 (padZeroState C φ) ∈ C.codespace)
    {E Ê A : ↥(pauliQubitGroup n)} (hA : A ∈ C.S_unitary) (hE : E = Ê * A)
    (φ : QubitSpace k) :
    Matrix.toEuclideanLin (U⁻¹).1
      (Matrix.toEuclideanLin (Ê⁻¹).1.1
        (Matrix.toEuclideanLin E.1.1
          (Matrix.toEuclideanLin U.1 (padZeroState C φ)))) = padZeroState C φ := by
  rw [C.toEuclideanLin_eq_of_eq_mul_mem_S_unitary hA hE (hU φ),
    toEuclideanLin_pauli_inv_mul Ê, toEuclideanLin_unitary_inv_mul U]

/-- Extracted logical state under exact stabilizer-equivalent recovery (`fig:com`):
`extractLogicalState C (U⁻¹ Ê⁻¹ E U (|φ⟩ ⊗ |0⟩^{n-k})) = φ`. -/
theorem qsc_decode_extract_of_eq_mul_S_unitary {n k : ℕ} (C : StabilizerCode n k)
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ)
    (hU : ∀ φ : QubitSpace k, Matrix.toEuclideanLin U.1 (padZeroState C φ) ∈ C.codespace)
    {E Ê A : ↥(pauliQubitGroup n)} (hA : A ∈ C.S_unitary) (hE : E = Ê * A)
    (φ : QubitSpace k) :
    extractLogicalState C
      (Matrix.toEuclideanLin (U⁻¹).1
        (Matrix.toEuclideanLin (Ê⁻¹).1.1
          (Matrix.toEuclideanLin E.1.1
            (Matrix.toEuclideanLin U.1 (padZeroState C φ))))) = φ := by
  rw [qsc_decode_eq_of_eq_mul_S_unitary C U hU hA hE φ, extractLogicalState_padZeroState]

/-- Hermitian `U† Ê E U` recovery theorem matching `fig:com` (`com21.pdf`): when `Ê` is Hermitian
(`Ê.1.1ᴴ = Ê.1.1`, e.g. `Ê = liftPauli ê`), `Ê⁻¹ = Ê` and `U† Ê E U (|φ⟩ ⊗ |0⟩^{n-k}) =
|φ⟩ ⊗ |0⟩^{n-k}` whenever `E = Ê * A` (`A ∈ C.S_unitary`). -/
theorem qsc_decode_eq_of_eq_mul_S_unitary_hermitian {n k : ℕ} (C : StabilizerCode n k)
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ)
    (hU : ∀ φ : QubitSpace k, Matrix.toEuclideanLin U.1 (padZeroState C φ) ∈ C.codespace)
    {E Ê A : ↥(pauliQubitGroup n)} (hHerm : Ê.1.1ᴴ = Ê.1.1)
    (hA : A ∈ C.S_unitary) (hE : E = Ê * A) (φ : QubitSpace k) :
    Matrix.toEuclideanLin U.1ᴴ
      (Matrix.toEuclideanLin Ê.1.1
        (Matrix.toEuclideanLin E.1.1
          (Matrix.toEuclideanLin U.1 (padZeroState C φ)))) = padZeroState C φ := by
  have hUinv : (U⁻¹).1 = U.1ᴴ := by
    rw [Matrix.UnitaryGroup.inv_val, Matrix.star_eq_conjTranspose]
  have hEinv : (Ê⁻¹).1.1 = Ê.1.1 := by
    rw [Subgroup.coe_inv, Matrix.UnitaryGroup.inv_val, Matrix.star_eq_conjTranspose, hHerm]
  have h := qsc_decode_eq_of_eq_mul_S_unitary C U hU hA hE φ
  rwa [hUinv, hEinv] at h

/-- Extracted logical state for the Hermitian `U† Ê E U` recovery theorem (`fig:com`). -/
theorem qsc_decode_extract_of_eq_mul_S_unitary_hermitian {n k : ℕ} (C : StabilizerCode n k)
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ)
    (hU : ∀ φ : QubitSpace k, Matrix.toEuclideanLin U.1 (padZeroState C φ) ∈ C.codespace)
    {E Ê A : ↥(pauliQubitGroup n)} (hHerm : Ê.1.1ᴴ = Ê.1.1)
    (hA : A ∈ C.S_unitary) (hE : E = Ê * A) (φ : QubitSpace k) :
    extractLogicalState C
      (Matrix.toEuclideanLin U.1ᴴ
        (Matrix.toEuclideanLin Ê.1.1
          (Matrix.toEuclideanLin E.1.1
            (Matrix.toEuclideanLin U.1 (padZeroState C φ))))) = φ := by
  rw [qsc_decode_eq_of_eq_mul_S_unitary_hermitian C U hU hHerm hA hE φ,
    extractLogicalState_padZeroState]

/-- Effective-Pauli recovery up to a global Pauli phase factor (`fig:com`, `L357`): if the
effective error and estimate lie in the same stabilizer coset `effOfPauli E = effOfPauli Ê * s`
with `s ∈ C.S_group`, then there exists a global phase index `c : ZMod 4` (independent of `φ`)
such that `U⁻¹ Ê⁻¹ E U (|φ⟩ ⊗ |0⟩^{n-k}) = pauliPhase c • (|φ⟩ ⊗ |0⟩^{n-k})`. -/
theorem qsc_decode_effective_eq_smul_of_coset {n k : ℕ} (C : StabilizerCode n k)
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ)
    (hU : ∀ φ : QubitSpace k, Matrix.toEuclideanLin U.1 (padZeroState C φ) ∈ C.codespace)
    {E Ê : ↥(pauliQubitGroup n)} {s : Fin n → Pauli1} (hs : s ∈ C.S_group)
    (hcoset : effOfPauli E = effOfPauli Ê * s) :
    ∃ c : ZMod 4, ∀ φ : QubitSpace k,
      Matrix.toEuclideanLin (U⁻¹).1
        (Matrix.toEuclideanLin (Ê⁻¹).1.1
          (Matrix.toEuclideanLin E.1.1
            (Matrix.toEuclideanLin U.1 (padZeroState C φ)))) =
        pauliPhase c • padZeroState C φ := by
  obtain ⟨A, hA, rfl⟩ := hs
  have hker : (Ê * A)⁻¹ * E ∈ pauliScalarCenter n := by
    rw [← ker_effOfPauli, MonoidHom.mem_ker, map_mul, map_inv, map_mul, hcoset, inv_mul_cancel]
  obtain ⟨c, hc⟩ := hker
  refine ⟨c, fun φ ↦ ?_⟩
  let Z := equivPauliQubitGroup n (c, fun _ ↦ false, fun _ ↦ false)
  have hEZ : E = (Ê * A) * Z := inv_mul_eq_iff_eq_mul.mp (Subtype.ext hc)
  have hZmat : Z.1.1 = pauliPhase c • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
    simpa [Z] using pauliNMat_scalar_eq c
  have hEψ : Matrix.toEuclideanLin E.1.1 (Matrix.toEuclideanLin U.1 (padZeroState C φ)) =
      pauliPhase c •
        Matrix.toEuclideanLin Ê.1.1 (Matrix.toEuclideanLin U.1 (padZeroState C φ)) := by
    rw [hEZ, Subgroup.coe_mul, Matrix.UnitaryGroup.mul_val, toEuclideanLin_mul_mat,
      LinearMap.comp_apply, hZmat, map_smul, toEuclideanLin_one_mat, LinearMap.smul_apply,
      LinearMap.id_apply, map_smul,
      C.toEuclideanLin_eq_of_eq_mul_mem_S_unitary hA rfl (hU φ)]
  rw [hEψ, map_smul, toEuclideanLin_pauli_inv_mul Ê, map_smul, toEuclideanLin_unitary_inv_mul U]

/-- Extracted logical state under effective-Pauli stabilizer coset recovery (`fig:com`, `L357`):
recovers `pauliPhase c • φ` for a global Pauli phase factor `pauliPhase c` (`c : ZMod 4`). -/
theorem qsc_decode_effective_extract_eq_smul_of_coset {n k : ℕ} (C : StabilizerCode n k)
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ)
    (hU : ∀ φ : QubitSpace k, Matrix.toEuclideanLin U.1 (padZeroState C φ) ∈ C.codespace)
    {E Ê : ↥(pauliQubitGroup n)} {s : Fin n → Pauli1} (hs : s ∈ C.S_group)
    (hcoset : effOfPauli E = effOfPauli Ê * s) :
    ∃ c : ZMod 4, ∀ φ : QubitSpace k,
      extractLogicalState C
        (Matrix.toEuclideanLin (U⁻¹).1
          (Matrix.toEuclideanLin (Ê⁻¹).1.1
            (Matrix.toEuclideanLin E.1.1
              (Matrix.toEuclideanLin U.1 (padZeroState C φ))))) =
        pauliPhase c • φ := by
  obtain ⟨c, hc⟩ := qsc_decode_effective_eq_smul_of_coset C U hU hs hcoset
  exact ⟨c, fun φ ↦ by rw [hc φ, extractLogicalState_smul, extractLogicalState_padZeroState]⟩

/-- Hermitian `U† Ê E U` version of `qsc_decode_effective_eq_smul_of_coset` matching `fig:com`
(`com21.pdf`). -/
theorem qsc_decode_effective_eq_smul_of_coset_hermitian {n k : ℕ} (C : StabilizerCode n k)
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ)
    (hU : ∀ φ : QubitSpace k, Matrix.toEuclideanLin U.1 (padZeroState C φ) ∈ C.codespace)
    {E Ê : ↥(pauliQubitGroup n)} (hHerm : Ê.1.1ᴴ = Ê.1.1) {s : Fin n → Pauli1}
    (hs : s ∈ C.S_group) (hcoset : effOfPauli E = effOfPauli Ê * s) :
    ∃ c : ZMod 4, ∀ φ : QubitSpace k,
      Matrix.toEuclideanLin U.1ᴴ
        (Matrix.toEuclideanLin Ê.1.1
          (Matrix.toEuclideanLin E.1.1
            (Matrix.toEuclideanLin U.1 (padZeroState C φ)))) =
        pauliPhase c • padZeroState C φ := by
  have hUinv : (U⁻¹).1 = U.1ᴴ := by
    rw [Matrix.UnitaryGroup.inv_val, Matrix.star_eq_conjTranspose]
  have hEinv : (Ê⁻¹).1.1 = Ê.1.1 := by
    rw [Subgroup.coe_inv, Matrix.UnitaryGroup.inv_val, Matrix.star_eq_conjTranspose, hHerm]
  have h := qsc_decode_effective_eq_smul_of_coset C U hU hs hcoset
  simp_rw [hUinv, hEinv] at h
  exact h

/-- Extracted logical state for the Hermitian `U† Ê E U` coset recovery theorem. -/
theorem qsc_decode_effective_extract_eq_smul_of_coset_hermitian {n k : ℕ} (C : StabilizerCode n k)
    (U : Matrix.unitaryGroup (Fin n → Bool) ℂ)
    (hU : ∀ φ : QubitSpace k, Matrix.toEuclideanLin U.1 (padZeroState C φ) ∈ C.codespace)
    {E Ê : ↥(pauliQubitGroup n)} (hHerm : Ê.1.1ᴴ = Ê.1.1) {s : Fin n → Pauli1}
    (hs : s ∈ C.S_group) (hcoset : effOfPauli E = effOfPauli Ê * s) :
    ∃ c : ZMod 4, ∀ φ : QubitSpace k,
      extractLogicalState C
        (Matrix.toEuclideanLin U.1ᴴ
          (Matrix.toEuclideanLin Ê.1.1
            (Matrix.toEuclideanLin E.1.1
              (Matrix.toEuclideanLin U.1 (padZeroState C φ))))) =
        pauliPhase c • φ := by
  obtain ⟨c, hc⟩ :=
    qsc_decode_effective_eq_smul_of_coset_hermitian C U hU hHerm hs hcoset
  exact ⟨c, fun φ ↦ by rw [hc φ, extractLogicalState_smul, extractLogicalState_padZeroState]⟩

private def padZeroIsometry {n k : ℕ} (C : StabilizerCode n k) :
    QubitSpace k →ₗᵢ[ℂ] QubitSpace n where
  toFun := padZeroState C
  map_add' := padZeroState_add C
  map_smul' := padZeroState_smul C
  norm_map' := norm_padZeroState C

private lemma finrank_range_padZeroIsometry {n k : ℕ} (C : StabilizerCode n k) :
    Module.finrank ℂ (LinearMap.range (padZeroIsometry C).toLinearMap) = 2 ^ k := by
  rw [(LinearEquiv.ofInjective _ (padZeroIsometry C).injective).symm.finrank_eq,
    finrank_euclideanSpace, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

private noncomputable def orthogonalSplitONB {n : ℕ} (W : Submodule ℂ (QubitSpace n)) :
    OrthonormalBasis (Fin (Module.finrank ℂ W) ⊕ Fin (Module.finrank ℂ Wᗮ)) ℂ (QubitSpace n) :=
  let bW := stdOrthonormalBasis ℂ W
  let bO := stdOrthonormalBasis ℂ Wᗮ
  let v : Fin (Module.finrank ℂ W) ⊕ Fin (Module.finrank ℂ Wᗮ) → QubitSpace n :=
    Sum.elim (fun i ↦ (bW i : QubitSpace n)) (fun j ↦ (bO j : QubitSpace n))
  have hv : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    rintro (i | j) (i' | j')
    · simpa [v] using orthonormal_iff_ite.mp bW.orthonormal i i'
    · simp [v, Submodule.inner_right_of_mem_orthogonal (bW i).2 (bO j').2]
    · simp [v, Submodule.inner_left_of_mem_orthogonal (bW i').2 (bO j).2]
    · simpa [v] using orthonormal_iff_ite.mp bO.orthonormal j j'
  have hcard :
      Fintype.card (Fin (Module.finrank ℂ W) ⊕ Fin (Module.finrank ℂ Wᗮ)) =
        Module.finrank ℂ (QubitSpace n) := by
    simp [Submodule.finrank_add_finrank_orthogonal W]
  OrthonormalBasis.mk hv (hv.linearIndependent.span_eq_top_of_card_eq_finrank' hcard).ge

private lemma orthogonalSplitONB_inl {n : ℕ} (W : Submodule ℂ (QubitSpace n))
    (i : Fin (Module.finrank ℂ W)) :
    orthogonalSplitONB W (Sum.inl i) = (stdOrthonormalBasis ℂ W i : QubitSpace n) := by
  simp [orthogonalSplitONB]

private noncomputable def linearIsometryEquivToUnitary {n : ℕ}
    (e : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n) : Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  let b0 := EuclideanSpace.basisFun (Fin n → Bool) ℂ
  let U := LinearMap.toMatrix b0.toBasis b0.toBasis e.toLinearEquiv.toLinearMap
  let V := LinearMap.toMatrix b0.toBasis b0.toBasis e.symm.toLinearEquiv.toLinearMap
  have hU_entry (x y : Fin n → Bool) : U x y = inner ℂ (b0 x) (e (b0 y)) := by
    dsimp only [U]
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis, ← OrthonormalBasis.repr_apply_apply]
    rfl
  have hV_entry (x y : Fin n → Bool) : V x y = inner ℂ (b0 x) (e.symm (b0 y)) := by
    dsimp only [V]
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis, ← OrthonormalBasis.repr_apply_apply]
    rfl
  have hstar : star U = V := by
    ext x y
    rw [Matrix.star_apply, hU_entry, hV_entry, RCLike.star_def, inner_conj_symm,
      ← e.inner_map_map (b0 x) (e.symm (b0 y)), e.apply_symm_apply]
  have hmem : U ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, hstar, ← LinearMap.toMatrix_mul,
      ← LinearMap.toMatrix_id b0.toBasis]
    congr 1
    ext x
    simp
  ⟨U, hmem⟩

private lemma toEuclideanLin_linearIsometryEquivToUnitary {n : ℕ}
    (e : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n) (ψ : QubitSpace n) :
    Matrix.toEuclideanLin (linearIsometryEquivToUnitary e).1 ψ = e ψ := by
  dsimp only [linearIsometryEquivToUnitary]
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_toMatrix]
  rfl

/-- Every $[[n, k]]$ stabilizer code `C` admits a unitary encoder `U` mapping every zero-padded
logical state `|φ⟩ ⊗ |0⟩^{n-k}` into `C.codespace` (`fig:com`, `L309`). -/
theorem StabilizerCode.exists_unitary_encoder {n k : ℕ} (C : StabilizerCode n k) :
    ∃ U : Matrix.unitaryGroup (Fin n → Bool) ℂ,
      ∀ φ : QubitSpace k, Matrix.toEuclideanLin U.1 (padZeroState C φ) ∈ C.codespace := by
  let W := LinearMap.range (padZeroIsometry C).toLinearMap
  have hfinW : Module.finrank ℂ W = Module.finrank ℂ C.codespace := by
    rw [finrank_range_padZeroIsometry, C.finrank_codespace]
  have hfinO : Module.finrank ℂ Wᗮ = Module.finrank ℂ C.codespaceᗮ := by
    have h1 := Submodule.finrank_add_finrank_orthogonal W
    have h2 := Submodule.finrank_add_finrank_orthogonal C.codespace
    omega
  let eIdx := Equiv.sumCongr (finCongr hfinW) (finCongr hfinO)
  let e := (orthogonalSplitONB W).equiv (orthogonalSplitONB C.codespace) eIdx
  refine ⟨linearIsometryEquivToUnitary e, fun φ ↦ ?_⟩
  rw [toEuclideanLin_linearIsometryEquivToUnitary]
  have hmem : ∀ w : W, e (w : QubitSpace n) ∈ C.codespace := fun w ↦ by
    rw [← (stdOrthonormalBasis ℂ W).sum_repr w, Submodule.coe_sum, map_sum]
    refine Submodule.sum_mem C.codespace fun i _ ↦ ?_
    rw [Submodule.coe_smul, map_smul]
    refine Submodule.smul_mem C.codespace _ ?_
    rw [← orthogonalSplitONB_inl W i]
    change e (orthogonalSplitONB W (Sum.inl i)) ∈ C.codespace
    rw [OrthonormalBasis.equiv_apply, OrthonormalBasis.repr_self]
    simp only [PiLp.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, eIdx, Equiv.sumCongr_apply, Sum.map_inl, orthogonalSplitONB_inl]
    exact (stdOrthonormalBasis ℂ C.codespace (finCongr hfinW i)).2
  exact hmem ⟨padZeroState C φ, ⟨φ, rfl⟩⟩

end DepolarizingAndQSC

end Papers.arxiv_2410_07897
