module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ernesto Campos, Daniil Rabinovich, Alexey
   Uvarov, "Depth scaling of unstructured search via quantum approximate optimization",
   arXiv:2403.15540, https://arxiv.org/abs/2403.15540, DOI:
   https://doi.org/10.1103/PhysRevA.110.012428. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_15540.Defs

import Mathlib.Data.Finset.Powerset
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Symmetric Subspace, Dicke Basis, and Hadamard-Dicke Basis (`arXiv:2403.15540`)

This module formalizes Definition 1 (symmetric subspace `H_s`), Definition 2 (Dicke basis vectors
`|e_k⟩`), the `(n + 1)`-dimensional tridiagonal representation of `H_x` (Section III, Eqs. 15–16),
and the Hadamard-Dicke basis `|h_k⟩ = H_a^{⊗ n} |e_k⟩` (Appendix A, Eqs. A1–A2).

## Main definitions

- `qubitSwapMatrix`: transposition operator `P_{ij}` swapping qubits `i` and `j`.
- `symmetricSubspace`: `H_s = span {|ψ⟩ : ∀ i j, P_{ij}|ψ⟩ = |ψ⟩}` (Definition 1).
- `dickeBasisVec`: Dicke state `|e_k⟩ = (C(n, k))^{-1/2} ∑_{|z|=k} |z⟩` (Definition 2).
- `dickeEmbed`: isometric embedding `ℂ^{n+1} ↪ Qubits n` sending `|k⟩ ↦ |e_k⟩`.
- `dickeMixerMatrix`, `dickeZeroProjMatrix`: `(n + 1) × (n + 1)` reduced matrices of `H_x` and
  `H_0` in the Dicke basis.
- `hadamardTensor`, `hadamardDickeVec`, `hadamardEmbed`: `n`-qubit Hadamard transform
  `H_a^{⊗ n}` and Hadamard-Dicke orthonormal basis `|h_k⟩ = H_a^{⊗ n} |e_k⟩` (Appendix A).
- `hadamardHamiltonian`: `(n + 1) × (n + 1)` matrix of `α H_x + H_0` in the `|h_k⟩` basis.

## Main results

- `mem_symmetricSubspace_iff`, `span_dickeBasisVec`, `finrank_symmetricSubspace`: `H_s` has
  orthonormal basis `{|e_0⟩, ..., |e_n⟩}` and dimension `n + 1`.
- `inner_dickeBasisVec_mixerMatrix`, `dickeMixerMatrix_entry_le`:
  `⟨e_{l+1} | H_x | e_l⟩ = √((l + 1)(n - l)) ≤ (n + 1) / 2` (Eq. 15).
- `pauliZSum_dickeBasisVec`, `mixerMatrix_hadamardDickeVec`, `inner_hadamardDickeVec_zero`:
  `(∑_i Z_i) |e_k⟩ = (n - 2k) |e_k⟩`, `H_x |h_k⟩ = (n - 2k) |h_k⟩`, and `⟨h_k | 0^n⟩ = √P_k`
  (Appendix A, Eqs. A1–A2).
- `opNorm_eq_reduced_of_intertwine_and_orth_zero`: operators preserving `H_s` and vanishing on
  `H_s^⊥` have identical spectral norm on `Qubits n` and on `ℂ^{n+1}`.
-/

public section

namespace Papers.arxiv_2403_15540

open Matrix Finset

/-! ### Helper: norm of linear combinations of orthonormal vectors -/

private lemma norm_sum_smul_orthonormal {ι E : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] {e : ι → E} (he : Orthonormal ℂ e)
    (v : EuclideanSpace ℂ ι) :
    ‖∑ k : ι, v.ofLp k • e k‖ = ‖v‖ := by
  classical
  have hsq : ‖∑ k : ι, v.ofLp k • e k‖ ^ 2 = ‖v‖ ^ 2 := by
    have hin : inner ℂ (∑ k : ι, v.ofLp k • e k) (∑ j : ι, v.ofLp j • e j) = inner ℂ v v := by
      rw [sum_inner]
      have hinner :
          ∑ k : ι, inner ℂ (v.ofLp k • e k) (∑ j : ι, v.ofLp j • e j) =
            ∑ k : ι, inner ℂ (v.ofLp k) (v.ofLp k) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [inner_sum, Finset.sum_eq_single k]
        · rw [inner_smul_left, inner_smul_right, (orthonormal_iff_ite.mp he) k k]
          simp only [↓reduceIte, mul_one, RCLike.inner_apply]
          ring
        · intro j _ hjk
          rw [inner_smul_left, inner_smul_right, (orthonormal_iff_ite.mp he) k j]
          simp [Ne.symm hjk]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hinner, ← PiLp.inner_apply]
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hin
    have hre := congrArg Complex.re hin
    simpa [← Complex.ofReal_pow] using hre
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-! ### Qubit swap operators and the symmetric subspace `H_s` (Definition 1) -/

/-- The unitary operator `P_{ij}` permuting qubits `i` and `j`. -/
def qubitSwapMatrix (n : ℕ) (i j : Fin n) : Matrix (BitString n) (BitString n) ℂ :=
  Matrix.of fun y z ↦ if y = z ∘ Equiv.swap i j then 1 else 0

/-- Action of `P_{ij}` on a state vector. -/
theorem qubitSwapMatrix_mulVec (n : ℕ) (i j : Fin n) (v : BitString n → ℂ) (y : BitString n) :
    (qubitSwapMatrix n i j *ᵥ v) y = v (y ∘ Equiv.swap i j) := by
  simp only [Matrix.mulVec, dotProduct, qubitSwapMatrix, Matrix.of_apply]
  rw [Finset.sum_eq_single (y ∘ Equiv.swap i j)]
  · have hinv : (y ∘ Equiv.swap i j) ∘ Equiv.swap i j = y := by
      funext k; simp
    rw [hinv]; simp
  · intro z _ hz
    have hne : y ≠ z ∘ Equiv.swap i j := by
      intro h; apply hz
      funext k; rw [h]; simp
    simp [hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Definition 1 (`main.tex:243-245`): the symmetric subspace
`H_s = span {|ψ⟩ : ∀ i j, P_{ij} |ψ⟩ = |ψ⟩}`. -/
def symmetricSubspace (n : ℕ) : Submodule ℂ (Cslib.Quantum.Qubits n) :=
  Submodule.span ℂ {ψ : Cslib.Quantum.Qubits n |
    ∀ i j : Fin n,
      Matrix.toEuclideanCLM (n := BitString n) (𝕜 := ℂ) (qubitSwapMatrix n i j) ψ = ψ}

private lemma hammingWeight_comp_equiv {n : ℕ} (z : BitString n) (σ : Equiv.Perm (Fin n)) :
    hammingWeight (z ∘ σ) = hammingWeight z := by
  rw [hammingWeight_eq, hammingWeight_eq]
  refine Finset.card_bij (fun i _ ↦ σ i) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hi ⊢
    exact hi
  · intro a _ b _ hab
    exact σ.injective hab
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    refine ⟨σ.symm b, ?_, σ.apply_symm_apply b⟩
    simp [hb]

private lemma card_subtype_false_eq {n : ℕ} (z : BitString n) :
    Fintype.card {i : Fin n // z i = false} = n - hammingWeight z := by
  have h1 : Fintype.card {i : Fin n // z i = true} = hammingWeight z := by
    rw [Fintype.card_subtype, hammingWeight_eq]
  have h2 : Fintype.card {i : Fin n // z i = false} = Fintype.card {i : Fin n // ¬z i = true} := by
    refine Fintype.card_congr (Equiv.subtypeEquivRight fun i ↦ ?_)
    cases z i <;> simp
  have h3 := Fintype.card_subtype_compl (fun i : Fin n ↦ z i = true)
  rw [Fintype.card_fin] at h3
  rw [h2, h3, h1]

private lemma exists_perm_of_hammingWeight_eq {n : ℕ} {y z : BitString n}
    (h : hammingWeight y = hammingWeight z) :
    ∃ σ : Equiv.Perm (Fin n), y = z ∘ σ := by
  let St_y := {i : Fin n // y i = true}
  let St_z := {i : Fin n // z i = true}
  let Sf_y := {i : Fin n // y i = false}
  let Sf_z := {i : Fin n // z i = false}
  have hct : Fintype.card St_y = Fintype.card St_z := by
    simp only [St_y, St_z, Fintype.card_subtype]
    rw [← hammingWeight_eq, ← hammingWeight_eq, h]
  have hcf : Fintype.card Sf_y = Fintype.card Sf_z := by
    simp only [Sf_y, Sf_z, card_subtype_false_eq, h]
  let et : St_y ≃ St_z := Fintype.equivOfCardEq hct
  let ef : Sf_y ≃ Sf_z := Fintype.equivOfCardEq hcf
  let splitOf : ∀ (u : BitString n),
      Fin n ≃ {i : Fin n // u i = true} ⊕ {i : Fin n // u i = false} := fun u ↦
    { toFun := fun i ↦
        if hi : u i = true then Sum.inl ⟨i, hi⟩
        else Sum.inr ⟨i, Bool.eq_false_iff.mpr hi⟩
      invFun := fun s ↦ Sum.elim Subtype.val Subtype.val s
      left_inv := fun i ↦ by
        by_cases hi : u i = true <;> simp [hi]
      right_inv := fun s ↦ by
        rcases s with ⟨i, hi⟩ | ⟨i, hi⟩
        · simp [hi]
        · have hne : u i ≠ true := by simp [hi]
          simp [hne] }
  let σ : Equiv.Perm (Fin n) :=
    ((splitOf y).trans (Equiv.sumCongr et ef)).trans (splitOf z).symm
  refine ⟨σ, ?_⟩
  funext i
  simp only [Function.comp_apply, σ, Equiv.trans_apply]
  by_cases hy : y i = true
  · have h1 : splitOf y i = Sum.inl ⟨i, hy⟩ := by simp [splitOf, hy]
    rw [h1, Equiv.sumCongr_apply, Sum.map_inl]
    have h2 : (splitOf z).symm (Sum.inl (et ⟨i, hy⟩)) = (et ⟨i, hy⟩).1 := rfl
    rw [h2, hy, (et ⟨i, hy⟩).2]
  · have hyf : y i = false := Bool.eq_false_iff.mpr hy
    have h1 : splitOf y i = Sum.inr ⟨i, hyf⟩ := by simp [splitOf, hy]
    rw [h1, Equiv.sumCongr_apply, Sum.map_inr]
    have h2 : (splitOf z).symm (Sum.inr (ef ⟨i, hyf⟩)) = (ef ⟨i, hyf⟩).1 := rfl
    rw [h2, hyf, (ef ⟨i, hyf⟩).2]

/-- A state lies in the symmetric subspace `H_s` iff its computational-basis amplitudes depend
only on the Hamming weight. -/
theorem mem_symmetricSubspace_iff {n : ℕ} (ψ : Cslib.Quantum.Qubits n) :
    ψ ∈ symmetricSubspace n ↔
      ∀ y z : BitString n, hammingWeight y = hammingWeight z → ψ.ofLp y = ψ.ofLp z := by
  let S : Submodule ℂ (Cslib.Quantum.Qubits n) :=
    { carrier := {φ | ∀ y z : BitString n, hammingWeight y = hammingWeight z → φ.ofLp y = φ.ofLp z}
      add_mem' := fun ha hb y z h ↦ by simp [ha y z h, hb y z h]
      zero_mem' := fun _ _ _ ↦ rfl
      smul_mem' := fun c _ ha y z h ↦ by simp [ha y z h] }
  constructor
  · intro hψ
    have hle : symmetricSubspace n ≤ S := by
      rw [symmetricSubspace, Submodule.span_le]
      intro φ hφ y z hyz
      have hswap : ∀ i j : Fin n, ∀ x : BitString n, φ.ofLp (x ∘ Equiv.swap i j) = φ.ofLp x := by
        intro i j x
        have hi := congrArg (fun u : Cslib.Quantum.Qubits n ↦ u.ofLp x) (hφ i j)
        rw [Matrix.ofLp_toEuclideanCLM, qubitSwapMatrix_mulVec] at hi
        exact hi
      have hperm : ∀ σ : Equiv.Perm (Fin n), ∀ x : BitString n, φ.ofLp (x ∘ σ) = φ.ofLp x := by
        intro σ
        induction σ using Equiv.Perm.swap_induction_on with
        | one => intro x; rfl
        | swap_mul f a b _ ih =>
          intro x
          have hcomp : x ∘ (Equiv.swap a b * f) = (x ∘ Equiv.swap a b) ∘ f := rfl
          rw [hcomp, ih, hswap]
      rcases exists_perm_of_hammingWeight_eq hyz with ⟨σ, rfl⟩
      exact hperm σ z
    exact hle hψ
  · intro hψ
    refine Submodule.subset_span ?_
    intro i j
    ext y
    rw [Matrix.ofLp_toEuclideanCLM, qubitSwapMatrix_mulVec]
    exact hψ (y ∘ Equiv.swap i j) y (hammingWeight_comp_equiv y (Equiv.swap i j))

/-! ### Dicke basis vectors `|e_k⟩` (Definition 2) -/

/-- The number of `n`-bit strings of Hamming weight `k` equals `C(n, k)`. -/
theorem card_hammingWeight_eq (n k : ℕ) :
    (Finset.univ.filter fun z : BitString n ↦ hammingWeight z = k).card = Nat.choose n k := by
  have hbij :
      (Finset.univ.filter fun z : BitString n ↦ hammingWeight z = k).card =
        ((Finset.univ : Finset (Fin n)).powersetCard k).card := by
    refine Finset.card_bij (fun z _ ↦ Finset.univ.filter fun i : Fin n ↦ z i = true) ?_ ?_ ?_
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
      rw [Finset.mem_powersetCard, ← hammingWeight_eq]
      exact ⟨Finset.subset_univ _, hz⟩
    · intro z₁ _ z₂ _ heq
      funext i
      have hi : i ∈ (Finset.univ.filter fun j : Fin n ↦ z₁ j = true) ↔
          i ∈ (Finset.univ.filter fun j : Fin n ↦ z₂ j = true) := by rw [heq]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      cases h1 : z₁ i <;> cases h2 : z₂ i
      · rfl
      · exact absurd (hi.mpr h2) (by simp [h1])
      · exact absurd (hi.mp h1) (by simp [h2])
      · rfl
    · intro s hs
      rw [Finset.mem_powersetCard] at hs
      refine ⟨fun i ↦ decide (i ∈ s), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hammingWeight_eq]
        have hfilt : (Finset.univ.filter fun i : Fin n ↦ decide (i ∈ s) = true) = s := by
          ext i; simp
        rw [hfilt, hs.2]
      · ext i; simp
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Definition 2 (`main.tex:247-249`): the `k`-th Dicke basis vector
`|e_k⟩ = (C(n, k))^{-1/2} ∑_{|z| = k} |z⟩`. -/
noncomputable def dickeBasisVec (n : ℕ) (k : Fin (n + 1)) : Cslib.Quantum.Qubits n :=
  WithLp.toLp 2 fun z : BitString n ↦
    if hammingWeight z = k.val then ((Real.sqrt (Nat.choose n k.val))⁻¹ : ℂ) else 0

/-- Coordinate formula for `|e_k⟩`. -/
lemma dickeBasisVec_apply (n : ℕ) (k : Fin (n + 1)) (z : BitString n) :
    (dickeBasisVec n k).ofLp z =
      if hammingWeight z = k.val then ((Real.sqrt (Nat.choose n k.val))⁻¹ : ℂ) else 0 := by rfl

/-- Explicit sum formula matching Definition 2:
`|e_k⟩ = (C(n, k))^{-1/2} ∑_{z : |z| = k} |z⟩`. -/
theorem dickeBasisVec_eq_sum (n : ℕ) (k : Fin (n + 1)) :
    dickeBasisVec n k =
      ((Real.sqrt (Nat.choose n k.val))⁻¹ : ℂ) •
        ∑ z ∈ Finset.univ.filter (fun z : BitString n ↦ hammingWeight z = k.val),
          Cslib.Quantum.ket z := by
  ext y
  rw [dickeBasisVec_apply, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply]
  by_cases hy : hammingWeight y = k.val
  · rw [Finset.sum_eq_single y]
    · simp [hy, Cslib.Quantum.ket_apply]
    · intro z _ hzy; simp [Cslib.Quantum.ket_apply, Ne.symm hzy]
    · intro hnot
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩) hnot
  · simp [hy]

/-- `|e_0⟩ = |0^n⟩`. -/
theorem dickeBasisVec_zero (n : ℕ) :
    dickeBasisVec n 0 = Cslib.Quantum.ket (zeroBitString n) := by
  ext z
  rw [dickeBasisVec_apply, Cslib.Quantum.ket_apply]
  simp only [Fin.val_zero, Nat.choose_zero_right, Nat.cast_one, Real.sqrt_one, inv_one,
    Complex.ofReal_one]
  by_cases hz : z = zeroBitString n
  · subst hz
    simp only [hammingWeight_zeroBitString, ↓reduceIte]
  · have hw : hammingWeight z ≠ 0 := mt hammingWeight_eq_zero_iff.mp hz
    simp only [hw, hz, ↓reduceIte]

/-- Inner product of two Dicke basis vectors: `⟨e_j | e_k⟩ = δ_{j, k}`. -/
theorem inner_dickeBasisVec (n : ℕ) (j k : Fin (n + 1)) :
    inner ℂ (dickeBasisVec n j) (dickeBasisVec n k) = if j = k then 1 else 0 := by
  rw [PiLp.inner_apply]
  by_cases hjk : j = k
  · subst hjk
    simp only [↓reduceIte]
    have hchoose : (0 : ℝ) < (Nat.choose n j.val : ℝ) := by
      exact_mod_cast Nat.choose_pos (Nat.lt_succ_iff.mp j.isLt)
    have hsum :
        ∑ z : BitString n,
            inner ℂ ((dickeBasisVec n j).ofLp z) ((dickeBasisVec n j).ofLp z) =
          ∑ z ∈ Finset.univ.filter (fun z : BitString n ↦ hammingWeight z = j.val),
            (((Nat.choose n j.val : ℝ)⁻¹ : ℝ) : ℂ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [dickeBasisVec_apply, RCLike.inner_apply]
      by_cases hz : hammingWeight z = j.val
      · simp only [hz, ↓reduceIte, map_inv₀, Complex.conj_ofReal]
        rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hchoose.le]
      · simp [hz]
    rw [hsum, Finset.sum_const, card_hammingWeight_eq, nsmul_eq_mul, ← Complex.ofReal_natCast,
      ← Complex.ofReal_mul, mul_inv_cancel₀ hchoose.ne', Complex.ofReal_one]
  · simp only [hjk, ↓reduceIte]
    refine Finset.sum_eq_zero fun z _ ↦ ?_
    rw [dickeBasisVec_apply, dickeBasisVec_apply]
    by_cases hj : hammingWeight z = j.val
    · have hk : hammingWeight z ≠ k.val := fun h ↦ hjk (Fin.ext (hj.symm.trans h))
      simp [hk]
    · simp [hj]

/-- The Dicke basis vectors `{|e_0⟩, ..., |e_n⟩}` are orthonormal. -/
theorem orthonormal_dickeBasisVec (n : ℕ) : Orthonormal ℂ (dickeBasisVec n) := by
  rw [orthonormal_iff_ite]
  exact fun j k ↦ inner_dickeBasisVec n j k

/-- Every Dicke basis vector belongs to the symmetric subspace `H_s`. -/
theorem dickeBasisVec_mem_symmetricSubspace (n : ℕ) (k : Fin (n + 1)) :
    dickeBasisVec n k ∈ symmetricSubspace n := by
  rw [mem_symmetricSubspace_iff]
  intro y z hyz
  simp only [dickeBasisVec_apply, hyz]

/-- The Dicke basis vectors span the symmetric subspace `H_s`. -/
theorem span_dickeBasisVec (n : ℕ) :
    Submodule.span ℂ (Set.range (dickeBasisVec n)) = symmetricSubspace n := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact dickeBasisVec_mem_symmetricSubspace n k
  · intro ψ hψ
    rw [mem_symmetricSubspace_iff] at hψ
    have hdecomp :
        ψ = ∑ k : Fin (n + 1),
          (inner ℂ (dickeBasisVec n k) ψ) • dickeBasisVec n k := by
      ext z
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      let k₀ : Fin (n + 1) := ⟨hammingWeight z, Nat.lt_succ_of_le (hammingWeight_le z)⟩
      rw [Finset.sum_eq_single k₀]
      · rw [PiLp.smul_apply, smul_eq_mul, dickeBasisVec_apply]
        simp only [k₀, ↓reduceIte]
        rw [PiLp.inner_apply]
        have hchoose : (0 : ℝ) < (Nat.choose n (hammingWeight z) : ℝ) := by
          exact_mod_cast Nat.choose_pos (hammingWeight_le z)
        have hsum :
            ∑ y : BitString n, inner ℂ ((dickeBasisVec n k₀).ofLp y) (ψ.ofLp y) =
              ∑ y ∈ Finset.univ.filter (fun y : BitString n ↦ hammingWeight y = hammingWeight z),
                ((Real.sqrt (Nat.choose n (hammingWeight z)))⁻¹ : ℂ) * ψ.ofLp z := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [dickeBasisVec_apply, RCLike.inner_apply]
          by_cases hy : hammingWeight y = hammingWeight z
          · simp only [k₀, hy, ↓reduceIte, map_inv₀, Complex.conj_ofReal, hψ y z hy, mul_comm]
          · simp [k₀, hy]
        change ψ.ofLp z = (∑ y : BitString n, inner ℂ ((dickeBasisVec n k₀).ofLp y) (ψ.ofLp y)) *
          ((Real.sqrt (Nat.choose n (hammingWeight z)))⁻¹ : ℂ)
        rw [hsum, Finset.sum_const, card_hammingWeight_eq, nsmul_eq_mul]
        have hsq : ((Real.sqrt (Nat.choose n (hammingWeight z)))⁻¹ : ℂ) *
            ((Real.sqrt (Nat.choose n (hammingWeight z)))⁻¹ : ℂ) *
            (Nat.choose n (hammingWeight z) : ℂ) = 1 := by
          rw [← Complex.ofReal_inv, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
            ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hchoose.le,
            inv_mul_cancel₀ hchoose.ne', Complex.ofReal_one]
        symm
        calc
          ((Nat.choose n (hammingWeight z) : ℂ) *
              (((Real.sqrt (Nat.choose n (hammingWeight z)))⁻¹ : ℂ) * ψ.ofLp z)) *
              ((Real.sqrt (Nat.choose n (hammingWeight z)))⁻¹ : ℂ)
              = (((Real.sqrt (Nat.choose n (hammingWeight z)))⁻¹ : ℂ) *
                  ((Real.sqrt (Nat.choose n (hammingWeight z)))⁻¹ : ℂ) *
                  (Nat.choose n (hammingWeight z) : ℂ)) * ψ.ofLp z := by ring
          _ = ψ.ofLp z := by rw [hsq, one_mul]
      · intro k _ hk
        have hne : hammingWeight z ≠ k.val := fun h ↦ hk (Fin.ext h.symm)
        simp [dickeBasisVec_apply, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hdecomp]
    exact Submodule.sum_mem _ fun k _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)

/-- The symmetric subspace `H_s` has dimension `n + 1` (Section III, line 242). -/
theorem finrank_symmetricSubspace (n : ℕ) :
    Module.finrank ℂ (symmetricSubspace n) = n + 1 := by
  have hind : LinearIndependent ℂ (dickeBasisVec n) :=
    (orthonormal_dickeBasisVec n).linearIndependent
  rw [← span_dickeBasisVec, finrank_span_eq_card hind, Fintype.card_fin]

/-! ### Isometric embedding `ℂ^{n+1} ↪ Qubits n` and Dicke-basis matrices (Section III) -/

/-- Isometric embedding `ℂ^{n+1} ↪ Qubits n` mapping `|k⟩ ↦ |e_k⟩`. -/
noncomputable def dickeEmbed (n : ℕ) :
    EuclideanSpace ℂ (Fin (n + 1)) →ₗᵢ[ℂ] Cslib.Quantum.Qubits n :=
  { toFun := fun v ↦ ∑ k : Fin (n + 1), v.ofLp k • dickeBasisVec n k
    map_add' := fun u v ↦ by
      simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
    map_smul' := fun c v ↦ by
      simp only [PiLp.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]
    norm_map' := fun v ↦ norm_sum_smul_orthonormal (orthonormal_dickeBasisVec n) v }

/-- `dickeEmbed` maps the computational basis vector `|k⟩` to `|e_k⟩`. -/
theorem dickeEmbed_ket (n : ℕ) (k : Fin (n + 1)) :
    dickeEmbed n (Cslib.Quantum.ket k) = dickeBasisVec n k := by
  change ∑ j : Fin (n + 1), (Cslib.Quantum.ket k).ofLp j • dickeBasisVec n j = dickeBasisVec n k
  rw [Finset.sum_eq_single k]
  · simp [Cslib.Quantum.ket_apply]
  · intro j _ hjk; simp [Cslib.Quantum.ket_apply, hjk]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The range of `dickeEmbed` is the symmetric subspace `H_s`. -/
theorem range_dickeEmbed (n : ℕ) :
    LinearMap.range (dickeEmbed n).toLinearMap = symmetricSubspace n := by
  rw [← span_dickeBasisVec]
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    change (∑ k : Fin (n + 1), v.ofLp k • dickeBasisVec n k) ∈ _
    exact Submodule.sum_mem _ fun k _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact ⟨Cslib.Quantum.ket k, dickeEmbed_ket n k⟩

/-- The representation of `|+⟩^{⊗ n}` in the Dicke basis: `k ↦ √P_k`. -/
noncomputable def dickePlusVec (n : ℕ) : EuclideanSpace ℂ (Fin (n + 1)) :=
  WithLp.toLp 2 fun k : Fin (n + 1) ↦ (Real.sqrt (binomProb n k.val) : ℂ)

/-- Coordinate formula for `dickePlusVec`. -/
lemma dickePlusVec_apply (n : ℕ) (k : Fin (n + 1)) :
    (dickePlusVec n).ofLp k = (Real.sqrt (binomProb n k.val) : ℂ) := by rfl

/-- `dickeEmbed` maps `dickePlusVec n` to `|+⟩^{⊗ n}`. -/
theorem dickeEmbed_dickePlusVec (n : ℕ) :
    dickeEmbed n (dickePlusVec n) = plusState n := by
  ext z
  change (∑ k : Fin (n + 1), (dickePlusVec n).ofLp k • dickeBasisVec n k).ofLp z =
    (plusState n).ofLp z
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  let k₀ : Fin (n + 1) := ⟨hammingWeight z, Nat.lt_succ_of_le (hammingWeight_le z)⟩
  rw [Finset.sum_eq_single k₀]
  · rw [PiLp.smul_apply, smul_eq_mul, dickeBasisVec_apply]
    simp only [k₀, ↓reduceIte, dickePlusVec_apply, plusState_apply, binomProb_eq]
    have hchoose : (0 : ℝ) < (Nat.choose n (hammingWeight z) : ℝ) := by
      exact_mod_cast Nat.choose_pos (hammingWeight_le z)
    rw [Real.sqrt_div (Nat.cast_nonneg _), ← Complex.ofReal_inv, ← Complex.ofReal_mul]
    have hsq : Real.sqrt (Nat.choose n (hammingWeight z) : ℝ) ≠ 0 :=
      (Real.sqrt_pos.mpr hchoose).ne'
    have h2n : Real.sqrt ((2 : ℝ) ^ n) ≠ 0 := by positivity
    push_cast
    field_simp [hsq, h2n]
  · intro k _ hk
    have hne : hammingWeight z ≠ k.val := fun h ↦ hk (Fin.ext h.symm)
    simp [dickeBasisVec_apply, hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The `(n + 1) × (n + 1)` tridiagonal matrix representing `H_x` on `H_s` in the Dicke basis
(Section III, Eq. 15). -/
noncomputable def dickeMixerMatrix (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.of fun j l ↦
    if j.val = l.val + 1 then (Real.sqrt (((l.val + 1 : ℕ) : ℝ) * ((n - l.val : ℕ) : ℝ)) : ℂ)
    else if l.val = j.val + 1 then (Real.sqrt (((j.val + 1 : ℕ) : ℝ) * ((n - j.val : ℕ) : ℝ)) : ℂ)
    else 0

/-- Entry formula for `dickeMixerMatrix`. -/
lemma dickeMixerMatrix_apply (n : ℕ) (j l : Fin (n + 1)) :
    dickeMixerMatrix n j l =
      if j.val = l.val + 1 then (Real.sqrt (((l.val + 1 : ℕ) : ℝ) * ((n - l.val : ℕ) : ℝ)) : ℂ)
      else if l.val = j.val + 1 then
        (Real.sqrt (((j.val + 1 : ℕ) : ℝ) * ((n - j.val : ℕ) : ℝ)) : ℂ)
      else 0 := by rfl

/-- The `(n + 1) × (n + 1)` matrix representing `H_0` on `H_s` in the Dicke basis: `E_{0, 0}`. -/
def dickeZeroProjMatrix (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.of fun j l ↦ if j = 0 ∧ l = 0 then 1 else 0

/-- Entry formula for `dickeZeroProjMatrix`. -/
lemma dickeZeroProjMatrix_apply (n : ℕ) (j l : Fin (n + 1)) :
    dickeZeroProjMatrix n j l = if j = 0 ∧ l = 0 then 1 else 0 := by rfl

/-- `dickeMixerMatrix n` is Hermitian. -/
theorem dickeMixerMatrix_isHermitian (n : ℕ) : (dickeMixerMatrix n).IsHermitian := by
  ext j l
  simp only [Matrix.conjTranspose_apply, dickeMixerMatrix_apply]
  split_ifs with h1 h2 h3
  all_goals first | omega | simp

/-- `dickeZeroProjMatrix n` is Hermitian. -/
theorem dickeZeroProjMatrix_isHermitian (n : ℕ) : (dickeZeroProjMatrix n).IsHermitian := by
  ext j l
  simp only [Matrix.conjTranspose_apply, dickeZeroProjMatrix_apply]
  split_ifs with h1 h2 h3
  · exact star_one ℂ
  · exact absurd ⟨h1.2, h1.1⟩ h2
  · exact absurd ⟨h3.2, h3.1⟩ h1
  · exact star_zero ℂ

/-- AM-GM off-diagonal bound `√((l + 1)(n - l)) ≤ (n + 1) / 2` (Section III, Eq. 15). -/
theorem sqrt_mul_le_half_succ (n l : ℕ) (hl : l ≤ n) :
    Real.sqrt (((l + 1 : ℕ) : ℝ) * ((n - l : ℕ) : ℝ)) ≤ ((n : ℝ) + 1) / 2 := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have hcast : ((n - l : ℕ) : ℝ) = (n : ℝ) - (l : ℝ) := Nat.cast_sub hl
  rw [hcast]
  push_cast
  have hsq : 0 ≤ (((l : ℝ) + 1) - ((n : ℝ) - (l : ℝ))) ^ 2 := sq_nonneg _
  nlinarith

/-- Every entry of `dickeMixerMatrix n` has norm at most `(n + 1) / 2`. -/
theorem dickeMixerMatrix_entry_le (n : ℕ) (j l : Fin (n + 1)) :
    ‖dickeMixerMatrix n j l‖ ≤ ((n : ℝ) + 1) / 2 := by
  rw [dickeMixerMatrix_apply]
  split_ifs with h1 h2
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact sqrt_mul_le_half_succ n l.val (Nat.lt_succ_iff.mp l.isLt)
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact sqrt_mul_le_half_succ n j.val (Nat.lt_succ_iff.mp j.isLt)
  · rw [norm_zero]; positivity

private lemma hammingWeight_update_true {n : ℕ} (y : BitString n) (j : Fin n) (hj : y j = true) :
    hammingWeight (Function.update y j (!y j)) + 1 = hammingWeight y := by
  rw [hammingWeight_eq, hammingWeight_eq]
  have hfilt :
      (Finset.univ.filter fun i : Fin n ↦ y i = true) =
        insert j (Finset.univ.filter fun i : Fin n ↦ Function.update y j (!y j) i = true) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases hij : i = j
    · subst hij; simp [hj]
    · simp [hij]
  have hnotmem : j ∉ Finset.univ.filter (fun i : Fin n ↦ Function.update y j (!y j) i = true) := by
    simp [hj]
  rw [hfilt, Finset.card_insert_of_notMem hnotmem]

private lemma hammingWeight_update_false {n : ℕ} (y : BitString n) (j : Fin n) (hj : y j = false) :
    hammingWeight (Function.update y j (!y j)) = hammingWeight y + 1 := by
  rw [hammingWeight_eq, hammingWeight_eq]
  have hfilt :
      (Finset.univ.filter fun i : Fin n ↦ Function.update y j (!y j) i = true) =
        insert j (Finset.univ.filter fun i : Fin n ↦ y i = true) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases hij : i = j
    · subst hij; simp [hj]
    · simp [hij]
  have hnotmem : j ∉ Finset.univ.filter (fun i : Fin n ↦ y i = true) := by
    simp [hj]
  rw [hfilt, Finset.card_insert_of_notMem hnotmem]

private lemma card_false_eq {n : ℕ} (y : BitString n) :
    (Finset.univ.filter fun j : Fin n ↦ y j = false).card = n - hammingWeight y := by
  have hdisj : Disjoint
      (Finset.univ.filter fun j : Fin n ↦ y j = true)
      (Finset.univ.filter fun j : Fin n ↦ y j = false) := by
    rw [Finset.disjoint_filter]
    intro j _ h1 h2; rw [h1] at h2; cases h2
  have hunion :
      (Finset.univ.filter fun j : Fin n ↦ y j = true) ∪
        (Finset.univ.filter fun j : Fin n ↦ y j = false) = Finset.univ := by
    ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    cases y j <;> simp
  have hcard := Finset.card_union_of_disjoint hdisj
  rw [hunion, Finset.card_univ, Fintype.card_fin, ← hammingWeight_eq] at hcard
  omega

private lemma choose_ratio_succ (n l : ℕ) :
    (l + 1 : ℝ) * (Nat.choose n (l + 1) : ℝ) = ((n - l : ℕ) : ℝ) * (Nat.choose n l : ℝ) := by
  have hnat : (l + 1) * Nat.choose n (l + 1) = (n - l) * Nat.choose n l := by
    have h1 := Nat.choose_succ_right_eq n l
    linarith
  exact_mod_cast hnat

/-- `H_x` maps `|e_l⟩` to its Dicke-basis tridiagonal image
`dickeEmbed n (dickeMixerMatrix n *ᵥ |l⟩)`. -/
theorem mixerMatrix_dickeBasisVec (n : ℕ) (l : Fin (n + 1)) :
    Matrix.toEuclideanCLM (n := BitString n) (𝕜 := ℂ) (mixerMatrix n) (dickeBasisVec n l) =
      dickeEmbed n (Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := ℂ)
        (dickeMixerMatrix n) (Cslib.Quantum.ket l)) := by
  ext y
  rw [Matrix.ofLp_toEuclideanCLM, mixerMatrix_mulVec]
  change ∑ j : Fin n, (dickeBasisVec n l).ofLp (Function.update y j (!y j)) =
    (∑ k : Fin (n + 1),
      (dickeMixerMatrix n *ᵥ (Cslib.Quantum.ket l).ofLp) k • dickeBasisVec n k).ofLp y
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  have hmul : ∀ k : Fin (n + 1),
      (dickeMixerMatrix n *ᵥ (Cslib.Quantum.ket l).ofLp) k = dickeMixerMatrix n k l := by
    intro k
    simp only [Matrix.mulVec, dotProduct, Cslib.Quantum.ket_apply]
    rw [Finset.sum_eq_single l]
    · simp
    · intro x _ hx; simp [hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [PiLp.smul_apply, smul_eq_mul, hmul]
  let ky : Fin (n + 1) := ⟨hammingWeight y, Nat.lt_succ_of_le (hammingWeight_le y)⟩
  rw [Finset.sum_eq_single ky]
  · rw [dickeBasisVec_apply]
    simp only [ky, ↓reduceIte, dickeMixerMatrix_apply]
    by_cases h1 : hammingWeight y = l.val + 1
    · have hl_lt : l.val < n := by
        have := hammingWeight_le y; omega
      have h2 : ¬(l.val = hammingWeight y + 1) := by omega
      simp only [h1, ↓reduceIte]
      have hsum :
          ∑ j : Fin n, (dickeBasisVec n l).ofLp (Function.update y j (!y j)) =
            ((l.val + 1 : ℕ) : ℂ) * ((Real.sqrt (Nat.choose n l.val))⁻¹ : ℂ) := by
        have hfilt :
            ∑ j : Fin n, (dickeBasisVec n l).ofLp (Function.update y j (!y j)) =
              ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ y j = true),
                ((Real.sqrt (Nat.choose n l.val))⁻¹ : ℂ) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [dickeBasisVec_apply]
          cases hj : y j
          · have hw := hammingWeight_update_false y j hj
            simp only [hj, Bool.not_false] at hw
            have hne : hammingWeight (Function.update y j true) ≠ l.val := by omega
            simp [hne]
          · have hw := hammingWeight_update_true y j hj
            simp only [hj, Bool.not_true] at hw
            have heq : hammingWeight (Function.update y j false) = l.val := by omega
            simp [heq]
        rw [hfilt, Finset.sum_const, nsmul_eq_mul, ← hammingWeight_eq, h1]
      rw [hsum]
      have hcl : (0 : ℝ) < (Nat.choose n l.val : ℝ) := by
        exact_mod_cast Nat.choose_pos hl_lt.le
      have hcl1 : (0 : ℝ) < (Nat.choose n (l.val + 1) : ℝ) := by
        exact_mod_cast Nat.choose_pos hl_lt
      have hratio := choose_ratio_succ n l.val
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_inv,
        ← Complex.ofReal_mul, ← Complex.ofReal_mul]
      congr 1
      have hsq_eq :
          (((l.val + 1 : ℕ) : ℝ) * (Real.sqrt (Nat.choose n l.val : ℝ))⁻¹) ^ 2 =
            (Real.sqrt (((l.val + 1 : ℕ) : ℝ) * ((n - l.val : ℕ) : ℝ)) *
              (Real.sqrt (Nat.choose n (l.val + 1) : ℝ))⁻¹) ^ 2 := by
        rw [mul_pow, mul_pow, inv_pow, inv_pow, Real.sq_sqrt hcl.le, Real.sq_sqrt hcl1.le,
          Real.sq_sqrt (by positivity)]
        field_simp [hcl.ne', hcl1.ne']
        push_cast at hratio ⊢
        nlinarith [hratio]
      have hL_nn : 0 ≤ ((l.val + 1 : ℕ) : ℝ) * (Real.sqrt (Nat.choose n l.val : ℝ))⁻¹ := by
        positivity
      have hR_nn : 0 ≤ Real.sqrt (((l.val + 1 : ℕ) : ℝ) * ((n - l.val : ℕ) : ℝ)) *
          (Real.sqrt (Nat.choose n (l.val + 1) : ℝ))⁻¹ := by positivity
      exact (sq_eq_sq₀ hL_nn hR_nn).mp hsq_eq
    · by_cases h2 : l.val = hammingWeight y + 1
      · have hy_lt : hammingWeight y < n := by
          have := Nat.lt_succ_iff.mp l.isLt; omega
        simp only [h1, ↓reduceIte]
        simp only [h2, ↓reduceIte]
        have hsum :
            ∑ j : Fin n, (dickeBasisVec n l).ofLp (Function.update y j (!y j)) =
              ((n - hammingWeight y : ℕ) : ℂ) * ((Real.sqrt (Nat.choose n l.val))⁻¹ : ℂ) := by
          have hfilt :
              ∑ j : Fin n, (dickeBasisVec n l).ofLp (Function.update y j (!y j)) =
                ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ y j = false),
                  ((Real.sqrt (Nat.choose n l.val))⁻¹ : ℂ) := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [dickeBasisVec_apply]
            cases hj : y j
            · have hw := hammingWeight_update_false y j hj
              simp only [hj, Bool.not_false] at hw
              have heq : hammingWeight (Function.update y j true) = l.val := by omega
              simp [heq]
            · have hw := hammingWeight_update_true y j hj
              simp only [hj, Bool.not_true] at hw
              have hne : hammingWeight (Function.update y j false) ≠ l.val := by omega
              simp [hne]
          rw [hfilt, Finset.sum_const, card_false_eq, nsmul_eq_mul]
        rw [hsum]
        have hcy : (0 : ℝ) < (Nat.choose n (hammingWeight y) : ℝ) := by
          exact_mod_cast Nat.choose_pos hy_lt.le
        have hcl : (0 : ℝ) < (Nat.choose n l.val : ℝ) := by
          exact_mod_cast Nat.choose_pos (Nat.lt_succ_iff.mp l.isLt)
        have hratio := choose_ratio_succ n (hammingWeight y)
        rw [← h2] at hratio
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_inv,
          ← Complex.ofReal_mul, ← Complex.ofReal_mul]
        congr 1
        have hsq_eq :
            (((n - hammingWeight y : ℕ) : ℝ) * (Real.sqrt (Nat.choose n l.val : ℝ))⁻¹) ^ 2 =
              (Real.sqrt (((hammingWeight y + 1 : ℕ) : ℝ) * ((n - hammingWeight y : ℕ) : ℝ)) *
                (Real.sqrt (Nat.choose n (hammingWeight y) : ℝ))⁻¹) ^ 2 := by
          rw [mul_pow, mul_pow, inv_pow, inv_pow, Real.sq_sqrt hcl.le, Real.sq_sqrt hcy.le,
            Real.sq_sqrt (by positivity)]
          field_simp [hcl.ne', hcy.ne']
          push_cast at hratio ⊢
          nlinarith [hratio]
        have hL_nn : 0 ≤ ((n - hammingWeight y : ℕ) : ℝ) *
            (Real.sqrt (Nat.choose n l.val : ℝ))⁻¹ := by positivity
        have hR_nn : 0 ≤ Real.sqrt (((hammingWeight y + 1 : ℕ) : ℝ) *
            ((n - hammingWeight y : ℕ) : ℝ)) *
            (Real.sqrt (Nat.choose n (hammingWeight y) : ℝ))⁻¹ := by positivity
        exact (sq_eq_sq₀ hL_nn hR_nn).mp hsq_eq
      · simp only [h1, h2, ↓reduceIte, zero_mul]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [dickeBasisVec_apply]
        cases hj : y j
        · have hw := hammingWeight_update_false y j hj
          simp only [hj, Bool.not_false] at hw
          have hne : hammingWeight (Function.update y j true) ≠ l.val := by omega
          simp [hne]
        · have hw := hammingWeight_update_true y j hj
          simp only [hj, Bool.not_true] at hw
          have hne : hammingWeight (Function.update y j false) ≠ l.val := by omega
          simp [hne]
  · intro k _ hky
    have hne : hammingWeight y ≠ k.val := fun h ↦ hky (Fin.ext h.symm)
    simp [dickeBasisVec_apply, hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `H_x` intertwines `dickeMixerMatrix n` through `dickeEmbed n`. -/
theorem mixerMatrix_dickeEmbed (n : ℕ) (v : EuclideanSpace ℂ (Fin (n + 1))) :
    Matrix.toEuclideanCLM (n := BitString n) (𝕜 := ℂ) (mixerMatrix n) (dickeEmbed n v) =
      dickeEmbed n (Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := ℂ) (dickeMixerMatrix n) v) := by
  have hv : v = ∑ l : Fin (n + 1), v.ofLp l • Cslib.Quantum.ket l :=
    (Cslib.Quantum.sum_smul_ket v).symm
  conv_lhs => rw [hv]
  conv_rhs => rw [hv]
  simp only [map_sum, map_smul, dickeEmbed_ket]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [mixerMatrix_dickeBasisVec]

/-- Section III, Eq. (15): `⟨e_{l+1} | H_x | e_l⟩ = √((l + 1)(n - l))`. -/
theorem inner_dickeBasisVec_mixerMatrix (n l : ℕ) (hl : l < n) :
    inner ℂ (dickeBasisVec n ⟨l + 1, Nat.succ_lt_succ hl⟩)
      (Matrix.toEuclideanCLM (n := BitString n) (𝕜 := ℂ) (mixerMatrix n)
        (dickeBasisVec n ⟨l, Nat.lt_succ_of_lt hl⟩)) =
      (Real.sqrt (((l + 1 : ℕ) : ℝ) * ((n - l : ℕ) : ℝ)) : ℂ) := by
  rw [mixerMatrix_dickeBasisVec, ← dickeEmbed_ket, (dickeEmbed n).inner_map_map,
    PiLp.inner_apply, Finset.sum_eq_single ⟨l + 1, Nat.succ_lt_succ hl⟩]
  · simp only [Cslib.Quantum.ket_apply, ↓reduceIte, Matrix.ofLp_toEuclideanCLM,
      Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single ⟨l, Nat.lt_succ_of_lt hl⟩]
    · simp [dickeMixerMatrix_apply]
    · intro x _ hx; simp [hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro x _ hx; simp [Cslib.Quantum.ket_apply, hx]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `H_0` intertwines `dickeZeroProjMatrix n` through `dickeEmbed n`. -/
theorem zeroProjMatrix_dickeEmbed (n : ℕ) (v : EuclideanSpace ℂ (Fin (n + 1))) :
    Matrix.toEuclideanCLM (n := BitString n) (𝕜 := ℂ) (zeroProjMatrix n) (dickeEmbed n v) =
      dickeEmbed n (Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := ℂ)
        (dickeZeroProjMatrix n) v) := by
  ext y
  rw [Matrix.ofLp_toEuclideanCLM, zeroProjMatrix_eq, targetProjMatrix_mulVec]
  change (if y = zeroBitString n then (dickeEmbed n v).ofLp (zeroBitString n) else 0) =
    (∑ k : Fin (n + 1),
      (dickeZeroProjMatrix n *ᵥ v.ofLp) k • dickeBasisVec n k).ofLp y
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  have hmul : ∀ k : Fin (n + 1),
      (dickeZeroProjMatrix n *ᵥ v.ofLp) k = if k = 0 then v.ofLp 0 else 0 := by
    intro k
    simp only [Matrix.mulVec, dotProduct, dickeZeroProjMatrix_apply]
    rw [Finset.sum_eq_single 0]
    · by_cases hk : k = 0 <;> simp [hk]
    · intro x _ hx; simp [hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [PiLp.smul_apply, smul_eq_mul, hmul]
  rw [Finset.sum_eq_single 0]
  · simp only [↓reduceIte, dickeBasisVec_zero, Cslib.Quantum.ket_apply]
    have h0 : (dickeEmbed n v).ofLp (zeroBitString n) = v.ofLp 0 := by
      change (∑ k : Fin (n + 1), v.ofLp k • dickeBasisVec n k).ofLp (zeroBitString n) = v.ofLp 0
      rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single 0]
      · simp [dickeBasisVec_zero, Cslib.Quantum.ket_apply]
      · intro k _ hk
        have hne : hammingWeight (zeroBitString n) ≠ k.val := by
          rw [hammingWeight_zeroBitString]; exact fun h ↦ hk (Fin.ext h.symm)
        simp [dickeBasisVec_apply, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [h0]
    by_cases hy : y = zeroBitString n <;> simp [hy]
  · intro k _ hk; simp [hk]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `H_0` vanishes on the orthogonal complement `H_s^⊥`. -/
theorem zeroProjMatrix_eq_zero_on_orth (n : ℕ) {ψ : Cslib.Quantum.Qubits n}
    (hψ : ψ ∈ (symmetricSubspace n)ᗮ) :
    Matrix.toEuclideanCLM (n := BitString n) (𝕜 := ℂ) (zeroProjMatrix n) ψ = 0 := by
  have h0 : inner ℂ (Cslib.Quantum.ket (zeroBitString n)) ψ = 0 := by
    rw [← dickeBasisVec_zero]
    exact hψ (dickeBasisVec n 0) (dickeBasisVec_mem_symmetricSubspace n 0)
  have hval : ψ.ofLp (zeroBitString n) = 0 := by
    rw [PiLp.inner_apply, Finset.sum_eq_single (zeroBitString n)] at h0
    · simpa [Cslib.Quantum.ket_apply] using h0
    · intro x _ hx; simp [Cslib.Quantum.ket_apply, hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  ext y
  rw [Matrix.ofLp_toEuclideanCLM, zeroProjMatrix_eq, targetProjMatrix_mulVec, hval]
  simp

/-- `H_x` preserves the orthogonal complement `H_s^⊥`. -/
theorem mixerMatrix_mem_orth (n : ℕ) {ψ : Cslib.Quantum.Qubits n}
    (hψ : ψ ∈ (symmetricSubspace n)ᗮ) :
    Matrix.toEuclideanCLM (n := BitString n) (𝕜 := ℂ) (mixerMatrix n) ψ ∈
      (symmetricSubspace n)ᗮ := by
  intro φ hφ
  rw [← range_dickeEmbed] at hφ
  rcases hφ with ⟨v, rfl⟩
  have hadj : inner ℂ (dickeEmbed n v)
      (Matrix.toEuclideanCLM (n := BitString n) (𝕜 := ℂ) (mixerMatrix n) ψ) =
      inner ℂ (Matrix.toEuclideanCLM (n := BitString n) (𝕜 := ℂ) (mixerMatrix n) (dickeEmbed n v))
        ψ := by
    have hH := mixerMatrix_isHermitian n
    rw [PiLp.inner_apply, PiLp.inner_apply]
    simp_rw [RCLike.inner_apply, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct,
      Finset.sum_mul, map_sum, map_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    have hentry : star (mixerMatrix n x y) = mixerMatrix n y x := by
      have := congrFun (congrFun hH.eq y) x
      simpa [Matrix.conjTranspose_apply] using this
    rw [← Complex.star_def, ← hentry]
    ring
  change inner ℂ (dickeEmbed n v) _ = 0
  rw [hadj, mixerMatrix_dickeEmbed]
  exact hψ _ (by rw [← range_dickeEmbed]; exact ⟨_, rfl⟩)

/-! ### General intertwining for matrix exponentials and full/reduced operator norms -/

/-- If `B` intertwines `A` through a linear isometry `ι`, then `exp(B)` intertwines `exp(A)`. -/
theorem exp_intertwine_isometry {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (ι : EuclideanSpace ℂ α →ₗᵢ[ℂ] EuclideanSpace ℂ β)
    {A : Matrix α α ℂ} {B : Matrix β β ℂ}
    (hAB : ∀ v, Matrix.toEuclideanCLM (n := β) (𝕜 := ℂ) B (ι v) =
      ι (Matrix.toEuclideanCLM (n := α) (𝕜 := ℂ) A v))
    (v : EuclideanSpace ℂ α) :
    Matrix.toEuclideanCLM (n := β) (𝕜 := ℂ) (NormedSpace.exp B) (ι v) =
      ι (Matrix.toEuclideanCLM (n := α) (𝕜 := ℂ) (NormedSpace.exp A) v) := by
  rw [toEuclideanCLM_exp, toEuclideanCLM_exp]
  set TA := Matrix.toEuclideanCLM (n := α) (𝕜 := ℂ) A
  set TB := Matrix.toEuclideanCLM (n := β) (𝕜 := ℂ) B
  have hpow : ∀ k : ℕ, (TB ^ k) (ι v) = ι ((TA ^ k) v) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ']
      change TB ((TB ^ k) (ι v)) = _
      rw [ih, hAB]
      have hTA : (TA ^ (k + 1)) v = TA ((TA ^ k) v) := by rw [pow_succ']; rfl
      rw [hTA]
  have hsumB : HasSum (fun k : ℕ ↦ ((k.factorial : ℂ)⁻¹ • TB ^ k) (ι v))
      (NormedSpace.exp TB (ι v)) := by
    have h := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) TB
    exact h.map
      ({ toFun := fun L ↦ L (ι v)
         map_zero' := rfl
         map_add' := fun _ _ ↦ rfl } :
        (EuclideanSpace ℂ β →L[ℂ] EuclideanSpace ℂ β) →+ EuclideanSpace ℂ β)
      (ContinuousLinearMap.apply ℂ (EuclideanSpace ℂ β) (ι v)).continuous
  have hsumA : HasSum (fun k : ℕ ↦ ι (((k.factorial : ℂ)⁻¹ • TA ^ k) v))
      (ι (NormedSpace.exp TA v)) := by
    have h := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) TA
    have h1 := h.map
      ({ toFun := fun L ↦ L v
         map_zero' := rfl
         map_add' := fun _ _ ↦ rfl } :
        (EuclideanSpace ℂ α →L[ℂ] EuclideanSpace ℂ α) →+ EuclideanSpace ℂ α)
      (ContinuousLinearMap.apply ℂ (EuclideanSpace ℂ α) v).continuous
    exact h1.map ι.toLinearMap.toAddMonoidHom ι.continuous
  have hterm : (fun k : ℕ ↦ ((k.factorial : ℂ)⁻¹ • TB ^ k) (ι v)) =
      (fun k : ℕ ↦ ι (((k.factorial : ℂ)⁻¹ • TA ^ k) v)) := by
    funext k
    rw [smul_apply, smul_apply, map_smul, hpow k]
  rw [hterm] at hsumB
  exact hsumB.unique hsumA

/-- If a `2^n × 2^n` operator `B` intertwines an `(n + 1) × (n + 1)` operator `A` on `H_s` and
vanishes on `H_s^⊥`, then `‖B‖₂ = ‖A‖₂`. -/
theorem opNorm_eq_reduced_of_intertwine_and_orth_zero (n : ℕ)
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} {B : Matrix (BitString n) (BitString n) ℂ}
    (hAB : ∀ v, Matrix.toEuclideanCLM (n := BitString n) (𝕜 := ℂ) B (dickeEmbed n v) =
      dickeEmbed n (Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := ℂ) A v))
    (horth : ∀ ψ ∈ (symmetricSubspace n)ᗮ,
      Matrix.toEuclideanCLM (n := BitString n) (𝕜 := ℂ) B ψ = 0) :
    ‖Matrix.toEuclideanCLM (n := BitString n) (𝕜 := ℂ) B‖ =
      ‖Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := ℂ) A‖ := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
    let v : EuclideanSpace ℂ (Fin (n + 1)) :=
      WithLp.toLp 2 fun k : Fin (n + 1) ↦ inner ℂ (dickeBasisVec n k) x
    let xPerp : Cslib.Quantum.Qubits n := x - dickeEmbed n v
    have hPerp_basis : ∀ k : Fin (n + 1), inner ℂ (dickeBasisVec n k) xPerp = 0 := by
      intro k
      simp only [xPerp, inner_sub_right]
      have hdv : inner ℂ (dickeBasisVec n k) (dickeEmbed n v) = v.ofLp k := by
        change inner ℂ (dickeBasisVec n k) (∑ j : Fin (n + 1), v.ofLp j • dickeBasisVec n j) = _
        rw [inner_sum, Finset.sum_eq_single k]
        · rw [inner_smul_right, inner_dickeBasisVec]; simp
        · intro j _ hjk
          rw [inner_smul_right, inner_dickeBasisVec]; simp [Ne.symm hjk]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hdv]; simp [v]
    have hPerp : xPerp ∈ (symmetricSubspace n)ᗮ := by
      intro φ hφ
      rw [← range_dickeEmbed] at hφ
      rcases hφ with ⟨u, rfl⟩
      change inner ℂ (∑ k : Fin (n + 1), u.ofLp k • dickeBasisVec n k) xPerp = 0
      rw [sum_inner]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [inner_smul_left, hPerp_basis k, mul_zero]
    have hx_split : x = dickeEmbed n v + xPerp := by simp [xPerp]
    have hBx : Matrix.toEuclideanCLM (n := BitString n) (𝕜 := ℂ) B x =
        dickeEmbed n (Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := ℂ) A v) := by
      rw [hx_split, map_add, hAB v, horth xPerp hPerp, add_zero]
    have hv_norm : ‖v‖ ≤ ‖x‖ := by
      have hortho_inner : inner ℂ (dickeEmbed n v) xPerp = 0 :=
        hPerp (dickeEmbed n v) (by rw [← range_dickeEmbed]; exact ⟨v, rfl⟩)
      have hpyth : ‖dickeEmbed n v + xPerp‖ ^ 2 = ‖dickeEmbed n v‖ ^ 2 + ‖xPerp‖ ^ 2 := by
        rw [norm_add_sq (𝕜 := ℂ), hortho_inner]
        simp
      rw [← hx_split, (dickeEmbed n).norm_map] at hpyth
      have hsq : ‖v‖ ^ 2 ≤ ‖x‖ ^ 2 := by linarith [sq_nonneg ‖xPerp‖]
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    calc
      ‖Matrix.toEuclideanCLM (n := BitString n) (𝕜 := ℂ) B x‖
          = ‖dickeEmbed n (Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := ℂ) A v)‖ := by rw [hBx]
      _ = ‖Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := ℂ) A v‖ := (dickeEmbed n).norm_map _
      _ ≤ ‖Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := ℂ) A‖ * ‖v‖ :=
            ContinuousLinearMap.le_opNorm _ v
      _ ≤ ‖Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := ℂ) A‖ * ‖x‖ :=
            mul_le_mul_of_nonneg_left hv_norm (norm_nonneg _)
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
    calc
      ‖Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := ℂ) A v‖
          = ‖dickeEmbed n (Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := ℂ) A v)‖ :=
            ((dickeEmbed n).norm_map _).symm
      _ = ‖Matrix.toEuclideanCLM (n := BitString n) (𝕜 := ℂ) B (dickeEmbed n v)‖ := by rw [← hAB v]
      _ ≤ ‖Matrix.toEuclideanCLM (n := BitString n) (𝕜 := ℂ) B‖ * ‖dickeEmbed n v‖ :=
            ContinuousLinearMap.le_opNorm _ _
      _ = ‖Matrix.toEuclideanCLM (n := BitString n) (𝕜 := ℂ) B‖ * ‖v‖ := by
            rw [(dickeEmbed n).norm_map]

/-! ### Hadamard transform `H_a^{⊗ n}` and Hadamard-Dicke basis `|h_k⟩` (Appendix A) -/

/-- Number of bit positions where both `y` and `z` are `true` (mod-2 inner product count). -/
def bitAndWeight {n : ℕ} (y z : BitString n) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ y i = true ∧ z i = true).card

/-- The `n`-qubit Hadamard transform `H_a^{⊗ n}` with entries `2^{-n/2} (-1)^{y · z}`. -/
noncomputable def hadamardTensor (n : ℕ) : Matrix (BitString n) (BitString n) ℂ :=
  Matrix.of fun y z ↦ (((-1 : ℂ) ^ bitAndWeight y z) * ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℂ))

/-- `H_a^{⊗ n}` is Hermitian. -/
theorem hadamardTensor_isHermitian (n : ℕ) : (hadamardTensor n).IsHermitian := by
  ext y z
  simp only [Matrix.conjTranspose_apply, hadamardTensor, Matrix.of_apply, star_mul', star_pow,
    star_neg, star_one, Complex.star_def, map_inv₀, Complex.conj_ofReal]
  have hcomm : bitAndWeight z y = bitAndWeight y z := by
    unfold bitAndWeight
    congr 1; ext i; simp [and_comm]
  rw [hcomm, mul_comm]

private lemma sum_neg_one_pow_bitAndWeight (n : ℕ) (w : BitString n) :
    ∑ x : BitString n, ((-1 : ℂ) ^ bitAndWeight w x) =
      if w = zeroBitString n then ((2 : ℂ) ^ n) else 0 := by
  have hprod : ∀ x : BitString n,
      ((-1 : ℂ) ^ bitAndWeight w x) =
        ∏ i : Fin n, if w i = true ∧ x i = true then (-1 : ℂ) else 1 := by
    intro x
    unfold bitAndWeight
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  simp_rw [hprod]
  have hswap := (Fintype.prod_sum
    (fun (i : Fin n) (b : Bool) ↦ if w i = true ∧ b = true then (-1 : ℂ) else 1)).symm
  rw [hswap]
  have hterm : ∀ i : Fin n,
      (∑ b : Bool, if w i = true ∧ b = true then (-1 : ℂ) else 1) =
        if w i = false then (2 : ℂ) else 0 := by
    intro i
    cases hw : w i <;> simp
  simp_rw [hterm]
  by_cases hw : w = zeroBitString n
  · subst hw
    simp [zeroBitString_apply]
  · simp only [hw, ↓reduceIte]
    have hex : ∃ i : Fin n, w i ≠ false := by
      by_contra h
      push Not at h
      exact hw (funext fun i ↦ by rw [h i, zeroBitString_apply])
    rcases hex with ⟨i, hi⟩
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp [hi]

private lemma bitAndWeight_bitFlip_parity {n : ℕ} (y z x : BitString n) :
    ((-1 : ℂ) ^ bitAndWeight y x) * ((-1 : ℂ) ^ bitAndWeight x z) =
      ((-1 : ℂ) ^ bitAndWeight (bitFlip y z) x) := by
  have hprod : ∀ u : BitString n,
      ((-1 : ℂ) ^ bitAndWeight u x) =
        ∏ i : Fin n, if u i = true ∧ x i = true then (-1 : ℂ) else 1 := by
    intro u
    unfold bitAndWeight
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  have hcomm : bitAndWeight x z = bitAndWeight z x := by
    unfold bitAndWeight; congr 1; ext i; simp [and_comm]
  rw [hcomm, hprod y, hprod z, hprod (bitFlip y z), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [bitFlip_apply]
  cases y i <;> cases z i <;> cases x i <;> simp

/-- `H_a^{⊗ n}` squares to the identity. -/
theorem hadamardTensor_mul_self (n : ℕ) : hadamardTensor n * hadamardTensor n = 1 := by
  ext y z
  simp only [Matrix.mul_apply, hadamardTensor, Matrix.of_apply, Matrix.one_apply]
  have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hfactor :
      ∑ x : BitString n,
          (((-1 : ℂ) ^ bitAndWeight y x) * ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℂ)) *
          (((-1 : ℂ) ^ bitAndWeight x z) * ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℂ)) =
        (((2 : ℝ) ^ n)⁻¹ : ℂ) * ∑ x : BitString n, ((-1 : ℂ) ^ bitAndWeight (bitFlip y z) x) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← bitAndWeight_bitFlip_parity]
    have hsq : ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℂ) * ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℂ) =
        (((2 : ℝ) ^ n)⁻¹ : ℂ) := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt h2n.le]
      push_cast; rfl
    calc
      ((-1 : ℂ) ^ bitAndWeight y x * ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℂ)) *
          ((-1 : ℂ) ^ bitAndWeight x z * ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℂ))
          = (((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℂ) * ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℂ)) *
              ((-1 : ℂ) ^ bitAndWeight y x * (-1 : ℂ) ^ bitAndWeight x z) := by ring
      _ = _ := by rw [hsq]
  rw [hfactor, sum_neg_one_pow_bitAndWeight]
  have hiff : bitFlip y z = zeroBitString n ↔ y = z := by
    constructor
    · intro h
      have h1 := congrArg (bitFlip y) h
      rw [bitFlip_involutive y z, bitFlip_zero_right] at h1
      exact h1.symm
    · rintro rfl; exact bitFlip_self y
  by_cases hyz : y = z
  · subst hyz
    simp only [bitFlip_self, ↓reduceIte]
    have h2c : ((2 : ℂ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
    push_cast
    exact inv_mul_cancel₀ h2c
  · have hb : bitFlip y z ≠ zeroBitString n := mt hiff.mp hyz
    simp only [hb, hyz, ↓reduceIte, mul_zero]

/-- `H_a^{⊗ n}` is unitary. -/
theorem hadamardTensor_mem_unitaryGroup (n : ℕ) :
    hadamardTensor n ∈ Matrix.unitaryGroup (BitString n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, (hadamardTensor_isHermitian n).eq]
  exact hadamardTensor_mul_self n

/-- `H_a^{⊗ n} |0^n⟩ = |+⟩^{⊗ n}`. -/
theorem hadamardTensor_apply_ket_zero (n : ℕ) :
    Matrix.toEuclideanCLM (n := BitString n) (𝕜 := ℂ) (hadamardTensor n)
      (Cslib.Quantum.ket (zeroBitString n)) = plusState n := by
  ext y
  rw [Matrix.ofLp_toEuclideanCLM, plusState_apply]
  simp only [Matrix.mulVec, dotProduct, hadamardTensor, Matrix.of_apply, Cslib.Quantum.ket_apply]
  rw [Finset.sum_eq_single (zeroBitString n)]
  · have hw : bitAndWeight y (zeroBitString n) = 0 := by
      simp [bitAndWeight, zeroBitString_apply]
    simp [hw]
  · intro x _ hx; simp [hx]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `H_a^{⊗ n} Z_j H_a^{⊗ n} = X_j`. -/
theorem hadamardTensor_conj_pauliZAt (n : ℕ) (j : Fin n) :
    hadamardTensor n * pauliZAt n j * hadamardTensor n = pauliXAt n j := by
  ext y z
  simp only [Matrix.mul_apply, hadamardTensor, pauliZAt_apply, pauliXAt_apply, Matrix.of_apply]
  have h2n : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hinner : ∀ x : BitString n,
      (∑ u : BitString n,
        ((-1 : ℂ) ^ bitAndWeight y u * ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℂ)) *
        (if u = x then (if x j then (-1 : ℂ) else 1) else 0)) =
      ((-1 : ℂ) ^ bitAndWeight y x * ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℂ)) *
        (if x j then (-1 : ℂ) else 1) := by
    intro x
    rw [Finset.sum_eq_single x]
    · simp
    · intro u _ hu; simp [hu]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp_rw [hinner]
  let ej : BitString n := Function.update (zeroBitString n) j true
  have hsign : ∀ x : BitString n,
      (if x j = true then (-1 : ℂ) else 1) = (-1 : ℂ) ^ bitAndWeight ej x := by
    intro x
    have hcard : bitAndWeight ej x = if x j = true then 1 else 0 := by
      unfold bitAndWeight
      by_cases hxj : x j = true
      · have hfilt : (Finset.univ.filter fun i : Fin n ↦ ej i = true ∧ x i = true) = {j} := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          by_cases hij : i = j
          · subst hij; simp [ej, hxj]
          · simp [ej, zeroBitString_apply, hij]
        rw [hfilt, Finset.card_singleton]
        simp [hxj]
      · have hfilt : (Finset.univ.filter fun i : Fin n ↦ ej i = true ∧ x i = true) = ∅ := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          by_cases hij : i = j
          · subst hij; simp [hxj]
          · simp [ej, zeroBitString_apply, Function.update_of_ne hij]
        rw [hfilt, Finset.card_empty]
        simp [hxj]
    rw [hcard]
    by_cases hxj : x j = true <;> simp [hxj]
  have hfactor :
      ∑ x : BitString n,
          ((-1 : ℂ) ^ bitAndWeight y x * ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℂ) *
            (if x j then (-1 : ℂ) else 1)) *
          ((-1 : ℂ) ^ bitAndWeight x z * ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℂ)) =
        (((2 : ℝ) ^ n)⁻¹ : ℂ) *
          ∑ x : BitString n, ((-1 : ℂ) ^ bitAndWeight (bitFlip (bitFlip y z) ej) x) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have hsq : ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℂ) * ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℂ) =
        (((2 : ℝ) ^ n)⁻¹ : ℂ) := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt h2n.le]
      push_cast; rfl
    have hcomm : bitAndWeight ej x = bitAndWeight x ej := by
      unfold bitAndWeight; congr 1; ext i; simp [and_comm]
    rw [hsign x, hcomm]
    have hpar1 := bitAndWeight_bitFlip_parity y z x
    have hpar2 := bitAndWeight_bitFlip_parity (bitFlip y z) ej x
    calc
      ((-1 : ℂ) ^ bitAndWeight y x * ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℂ) *
          (-1 : ℂ) ^ bitAndWeight x ej) *
          ((-1 : ℂ) ^ bitAndWeight x z * ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℂ))
          = (((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℂ) * ((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℂ)) *
              (((-1 : ℂ) ^ bitAndWeight y x * (-1 : ℂ) ^ bitAndWeight x z) *
                (-1 : ℂ) ^ bitAndWeight x ej) := by ring
      _ = (((2 : ℝ) ^ n)⁻¹ : ℂ) * (-1 : ℂ) ^ bitAndWeight (bitFlip (bitFlip y z) ej) x := by
            rw [hsq, hpar1, hpar2]
  rw [hfactor, sum_neg_one_pow_bitAndWeight]
  have hiff : bitFlip (bitFlip y z) ej = zeroBitString n ↔ y = Function.update z j (!z j) := by
    constructor
    · intro h
      funext i
      have hi := congrFun h i
      rw [bitFlip_apply, bitFlip_apply, zeroBitString_apply] at hi
      by_cases hij : i = j
      · subst hij
        have heji : ej i = true := by simp [ej]
        rw [heji] at hi
        rw [Function.update_self]
        cases hyi : y i <;> cases hzi : z i <;> rw [hyi, hzi] at hi <;> simp_all
      · have heji : ej i = false := by simp [ej, zeroBitString_apply, Function.update_of_ne hij]
        rw [heji] at hi
        rw [Function.update_of_ne hij]
        cases hyi : y i <;> cases hzi : z i <;> rw [hyi, hzi] at hi <;> simp_all
    · rintro rfl
      funext i
      rw [bitFlip_apply, bitFlip_apply, zeroBitString_apply]
      by_cases hij : i = j
      · subst hij
        have heji : ej i = true := by simp [ej]
        rw [heji, Function.update_self]
        cases z i <;> rfl
      · have heji : ej i = false := by simp [ej, zeroBitString_apply, Function.update_of_ne hij]
        rw [heji, Function.update_of_ne hij]
        cases z i <;> rfl
  by_cases hy : y = Function.update z j (!z j)
  · have hb : bitFlip (bitFlip y z) ej = zeroBitString n := hiff.mpr hy
    simp only [hb, ↓reduceIte]
    simp only [hy, ↓reduceIte]
    have h2c : ((2 : ℂ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
    push_cast
    exact inv_mul_cancel₀ h2c
  · have hb : bitFlip (bitFlip y z) ej ≠ zeroBitString n := mt hiff.mp hy
    simp only [hb, hy, ↓reduceIte, mul_zero]

/-- `H_a^{⊗ n} (∑_j Z_j) H_a^{⊗ n} = H_x`. -/
theorem hadamardTensor_conj_pauliZSum (n : ℕ) :
    hadamardTensor n * pauliZSum n * hadamardTensor n = mixerMatrix n := by
  calc
    hadamardTensor n * pauliZSum n * hadamardTensor n
        = ∑ j : Fin n, hadamardTensor n * pauliZAt n j * hadamardTensor n := by
          simp [pauliZSum_eq, Matrix.mul_sum, Matrix.sum_mul]
    _ = ∑ j : Fin n, pauliXAt n j :=
          Finset.sum_congr rfl fun j _ ↦ hadamardTensor_conj_pauliZAt n j
    _ = mixerMatrix n := (mixerMatrix_eq n).symm

/-- Appendix A, Eq. (A1): `(∑_i Z_i) |e_k⟩ = (n - 2k) |e_k⟩`. -/
theorem pauliZSum_dickeBasisVec (n : ℕ) (k : Fin (n + 1)) :
    Matrix.toEuclideanCLM (n := BitString n) (𝕜 := ℂ) (pauliZSum n) (dickeBasisVec n k) =
      (((n : ℝ) - 2 * (k.val : ℝ) : ℝ) : ℂ) • dickeBasisVec n k := by
  ext z
  rw [Matrix.ofLp_toEuclideanCLM, PiLp.smul_apply, smul_eq_mul]
  have hact : (pauliZSum n *ᵥ (dickeBasisVec n k).ofLp) z =
      (((n : ℝ) - 2 * (hammingWeight z : ℝ) : ℝ) : ℂ) * (dickeBasisVec n k).ofLp z := by
    rw [pauliZSum_eq, Matrix.sum_mulVec, Finset.sum_apply]
    simp only [Matrix.mulVec, dotProduct, pauliZAt_apply]
    have hterm : ∀ j : Fin n,
        (∑ x : BitString n,
          (if z = x then (if x j then (-1 : ℂ) else 1) else 0) * (dickeBasisVec n k).ofLp x) =
        (if z j then (-1 : ℂ) else 1) * (dickeBasisVec n k).ofLp z := by
      intro j
      rw [Finset.sum_eq_single z]
      · simp
      · intro x _ hx; simp [Ne.symm hx]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hterm, ← Finset.sum_mul]
    congr 1
    have hsum :
        ∑ j : Fin n, (if z j = true then (-1 : ℂ) else 1) =
          ((n : ℂ) - 2 * (hammingWeight z : ℂ)) := by
      have hsplit :
          ∑ j : Fin n, (if z j = true then (-1 : ℂ) else 1) =
            ∑ j : Fin n, ((1 : ℂ) - if z j = true then 2 else 0) := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        cases z j <;> norm_num
      rw [hsplit, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
        ← hammingWeight_eq]
      ring
    rw [hsum]
    push_cast; rfl
  rw [hact, dickeBasisVec_apply]
  by_cases hz : hammingWeight z = k.val
  · simp [hz]
  · simp [hz]

/-- Appendix A (`main.tex:537`): the Hadamard-Dicke basis vector `|h_k⟩ = H_a^{⊗ n} |e_k⟩`. -/
noncomputable def hadamardDickeVec (n : ℕ) (k : Fin (n + 1)) : Cslib.Quantum.Qubits n :=
  Matrix.toEuclideanCLM (n := BitString n) (𝕜 := ℂ) (hadamardTensor n) (dickeBasisVec n k)

/-- `|h_0⟩ = |+⟩^{⊗ n}` (Appendix B, line 609). -/
theorem hadamardDickeVec_zero (n : ℕ) : hadamardDickeVec n 0 = plusState n := by
  rw [hadamardDickeVec, dickeBasisVec_zero, hadamardTensor_apply_ket_zero]

/-- The Hadamard-Dicke basis vectors `{|h_0⟩, ..., |h_n⟩}` are orthonormal. -/
theorem orthonormal_hadamardDickeVec (n : ℕ) : Orthonormal ℂ (hadamardDickeVec n) := by
  let U : Matrix.unitaryGroup (BitString n) ℂ :=
    ⟨hadamardTensor n, hadamardTensor_mem_unitaryGroup n⟩
  have heq : hadamardDickeVec n = fun k ↦ Cslib.Quantum.unitaryEquiv U (dickeBasisVec n k) := by
    funext k; ext y
    simp [hadamardDickeVec, Cslib.Quantum.unitaryEquiv_apply, Matrix.ofLp_toEuclideanCLM, U]
  rw [heq]
  exact (orthonormal_dickeBasisVec n).comp_linearIsometry
    (Cslib.Quantum.unitaryEquiv U).toLinearIsometry

/-- Every `|h_k⟩` belongs to the symmetric subspace `H_s`. -/
theorem hadamardDickeVec_mem_symmetricSubspace (n : ℕ) (k : Fin (n + 1)) :
    hadamardDickeVec n k ∈ symmetricSubspace n := by
  rw [mem_symmetricSubspace_iff]
  intro y z hyz
  rcases exists_perm_of_hammingWeight_eq hyz with ⟨σ, rfl⟩
  rw [hadamardDickeVec, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct,
    Matrix.mulVec, dotProduct]
  refine Fintype.sum_equiv (Equiv.arrowCongr σ (Equiv.refl Bool)) _ _ fun x ↦ ?_
  have h1 : (Equiv.arrowCongr σ (Equiv.refl Bool)) x = x ∘ σ.symm := rfl
  simp only [h1, hadamardTensor, Matrix.of_apply, dickeBasisVec_apply,
    hammingWeight_comp_equiv x σ.symm]
  have hbw : bitAndWeight (z ∘ σ) x = bitAndWeight z (x ∘ σ.symm) := by
    unfold bitAndWeight
    refine Finset.card_bij (fun i _ ↦ σ i) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hi ⊢
      exact ⟨hi.1, by simpa using hi.2⟩
    · intro a _ b _ hab; exact σ.injective hab
    · intro b hb
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hb
      refine ⟨σ.symm b, ?_, σ.apply_symm_apply b⟩
      simp [hb.1, hb.2]
  rw [hbw]

/-- The Hadamard-Dicke basis vectors span `H_s` (Appendix A, line 567). -/
theorem span_hadamardDickeVec (n : ℕ) :
    Submodule.span ℂ (Set.range (hadamardDickeVec n)) = symmetricSubspace n := by
  have hle : Submodule.span ℂ (Set.range (hadamardDickeVec n)) ≤ symmetricSubspace n := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact hadamardDickeVec_mem_symmetricSubspace n k
  have hdim : Module.finrank ℂ (Submodule.span ℂ (Set.range (hadamardDickeVec n))) =
      Module.finrank ℂ (symmetricSubspace n) := by
    rw [finrank_span_eq_card (orthonormal_hadamardDickeVec n).linearIndependent,
      Fintype.card_fin, finrank_symmetricSubspace]
  exact Submodule.eq_of_le_of_finrank_eq hle hdim

/-- Appendix A, Eq. (A2): `H_x |h_k⟩ = (n - 2k) |h_k⟩`. -/
theorem mixerMatrix_hadamardDickeVec (n : ℕ) (k : Fin (n + 1)) :
    Matrix.toEuclideanCLM (n := BitString n) (𝕜 := ℂ) (mixerMatrix n) (hadamardDickeVec n k) =
      (((n : ℝ) - 2 * (k.val : ℝ) : ℝ) : ℂ) • hadamardDickeVec n k := by
  rw [hadamardDickeVec, ← hadamardTensor_conj_pauliZSum]
  have h1 : Matrix.toEuclideanCLM (n := BitString n) (𝕜 := ℂ)
      (hadamardTensor n * pauliZSum n * hadamardTensor n)
      (Matrix.toEuclideanCLM (n := BitString n) (𝕜 := ℂ) (hadamardTensor n) (dickeBasisVec n k)) =
      Matrix.toEuclideanCLM (n := BitString n) (𝕜 := ℂ) (hadamardTensor n)
        (Matrix.toEuclideanCLM (n := BitString n) (𝕜 := ℂ) (pauliZSum n) (dickeBasisVec n k)) := by
    ext y
    simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_mulVec, Matrix.mul_assoc,
      hadamardTensor_mul_self, Matrix.mul_one]
  rw [h1, pauliZSum_dickeBasisVec, map_smul]

/-- Appendix A (`main.tex:567`): `⟨h_k | 0^n⟩ = √P_k = √(C(n, k) / 2^n)`. -/
theorem inner_hadamardDickeVec_zero (n : ℕ) (k : Fin (n + 1)) :
    inner ℂ (hadamardDickeVec n k) (Cslib.Quantum.ket (zeroBitString n)) =
      (Real.sqrt (binomProb n k.val) : ℂ) := by
  have hadj : inner ℂ (hadamardDickeVec n k) (Cslib.Quantum.ket (zeroBitString n)) =
      inner ℂ (dickeBasisVec n k) (plusState n) := by
    rw [hadamardDickeVec, ← hadamardTensor_apply_ket_zero]
    let U : Matrix.unitaryGroup (BitString n) ℂ :=
      ⟨hadamardTensor n, hadamardTensor_mem_unitaryGroup n⟩
    have h1 : Matrix.toEuclideanCLM (n := BitString n) (𝕜 := ℂ) (hadamardTensor n)
        (dickeBasisVec n k) = Cslib.Quantum.unitaryEquiv U (dickeBasisVec n k) := by
      ext y; simp [Cslib.Quantum.unitaryEquiv_apply, Matrix.ofLp_toEuclideanCLM, U]
    have h2 : Matrix.toEuclideanCLM (n := BitString n) (𝕜 := ℂ) (hadamardTensor n)
        (Cslib.Quantum.ket (zeroBitString n)) =
        Cslib.Quantum.unitaryEquiv U (Cslib.Quantum.ket (zeroBitString n)) := by
      ext y; simp [Cslib.Quantum.unitaryEquiv_apply, Matrix.ofLp_toEuclideanCLM, U]
    have h3 : Cslib.Quantum.ket (zeroBitString n) =
        Cslib.Quantum.unitaryEquiv U (Cslib.Quantum.unitaryEquiv U
          (Cslib.Quantum.ket (zeroBitString n))) := by
      ext y
      simp only [Cslib.Quantum.unitaryEquiv_apply, Matrix.mulVec_mulVec, U,
        hadamardTensor_mul_self, Matrix.one_mulVec]
    conv_lhs => rw [h3]
    rw [h1, (Cslib.Quantum.unitaryEquiv U).inner_map_map, ← h2]
  rw [hadj, ← dickeEmbed_ket, ← dickeEmbed_dickePlusVec, (dickeEmbed n).inner_map_map,
    PiLp.inner_apply, Finset.sum_eq_single k]
  · simp [Cslib.Quantum.ket_apply, dickePlusVec_apply]
  · intro x _ hx; simp [Cslib.Quantum.ket_apply, hx]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Isometric embedding `ℂ^{n+1} ↪ Qubits n` mapping `|k⟩ ↦ |h_k⟩`. -/
noncomputable def hadamardEmbed (n : ℕ) :
    EuclideanSpace ℂ (Fin (n + 1)) →ₗᵢ[ℂ] Cslib.Quantum.Qubits n :=
  { toFun := fun v ↦ ∑ k : Fin (n + 1), v.ofLp k • hadamardDickeVec n k
    map_add' := fun u v ↦ by
      simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
    map_smul' := fun c v ↦ by
      simp only [PiLp.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]
    norm_map' := fun v ↦ norm_sum_smul_orthonormal (orthonormal_hadamardDickeVec n) v }

/-- `hadamardEmbed` maps `|k⟩` to `|h_k⟩`. -/
theorem hadamardEmbed_ket (n : ℕ) (k : Fin (n + 1)) :
    hadamardEmbed n (Cslib.Quantum.ket k) = hadamardDickeVec n k := by
  change ∑ j : Fin (n + 1), (Cslib.Quantum.ket k).ofLp j • hadamardDickeVec n j =
    hadamardDickeVec n k
  rw [Finset.sum_eq_single k]
  · simp [Cslib.Quantum.ket_apply]
  · intro j _ hjk; simp [Cslib.Quantum.ket_apply, hjk]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `hadamardEmbed` maps `dickePlusVec n` (with coordinates `√P_k`) to `|0^n⟩`. -/
theorem hadamardEmbed_dickePlusVec (n : ℕ) :
    hadamardEmbed n (dickePlusVec n) = Cslib.Quantum.ket (zeroBitString n) := by
  have h1 : hadamardEmbed n (dickePlusVec n) =
      Matrix.toEuclideanCLM (n := BitString n) (𝕜 := ℂ) (hadamardTensor n)
        (dickeEmbed n (dickePlusVec n)) := by
    change ∑ k : Fin (n + 1), (dickePlusVec n).ofLp k • hadamardDickeVec n k =
      Matrix.toEuclideanCLM (n := BitString n) (𝕜 := ℂ) (hadamardTensor n)
        (∑ k : Fin (n + 1), (dickePlusVec n).ofLp k • dickeBasisVec n k)
    simp only [map_sum, map_smul, hadamardDickeVec]
  rw [h1, dickeEmbed_dickePlusVec, ← hadamardTensor_apply_ket_zero]
  ext y
  simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_mulVec, hadamardTensor_mul_self,
    Matrix.one_mulVec]

/-- The `(n + 1) × (n + 1)` matrix of `H(α) = α H_x + H_0` in the Hadamard-Dicke basis `|h_k⟩`:
`H_{j, k} = α (n - 2j) δ_{j, k} + √(P_j P_k)` (Appendix A). -/
noncomputable def hadamardHamiltonian (n : ℕ) (α : ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.of fun j k ↦
    (if j = k then ((α * ((n : ℝ) - 2 * (j.val : ℝ)) : ℝ) : ℂ) else 0) +
      ((Real.sqrt (binomProb n j.val) * Real.sqrt (binomProb n k.val) : ℝ) : ℂ)

/-- Entry formula for `hadamardHamiltonian`. -/
lemma hadamardHamiltonian_apply (n : ℕ) (α : ℝ) (j k : Fin (n + 1)) :
    hadamardHamiltonian n α j k =
      (if j = k then ((α * ((n : ℝ) - 2 * (j.val : ℝ)) : ℝ) : ℂ) else 0) +
        ((Real.sqrt (binomProb n j.val) * Real.sqrt (binomProb n k.val) : ℝ) : ℂ) := by rfl

/-- `H(α)` intertwines `hadamardHamiltonian n α` through `hadamardEmbed n`. -/
theorem ctqwHamiltonian_hadamardEmbed (n : ℕ) (α : ℝ) (v : EuclideanSpace ℂ (Fin (n + 1))) :
    Matrix.toEuclideanCLM (n := BitString n) (𝕜 := ℂ) (ctqwHamiltonian n (zeroBitString n) α)
      (hadamardEmbed n v) =
      hadamardEmbed n (Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := ℂ)
        (hadamardHamiltonian n α) v) := by
  have hv : v = ∑ k : Fin (n + 1), v.ofLp k • Cslib.Quantum.ket k :=
    (Cslib.Quantum.sum_smul_ket v).symm
  conv_lhs => rw [hv]
  conv_rhs => rw [hv]
  simp only [map_sum, map_smul, hadamardEmbed_ket]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  have hproj :
      Matrix.toEuclideanCLM (n := BitString n) (𝕜 := ℂ) (targetProjMatrix n (zeroBitString n))
        (hadamardDickeVec n k) =
        (Real.sqrt (binomProb n k.val) : ℂ) • Cslib.Quantum.ket (zeroBitString n) := by
    have hcoeff : (hadamardDickeVec n k).ofLp (zeroBitString n) =
        (Real.sqrt (binomProb n k.val) : ℂ) := by
      have h := inner_hadamardDickeVec_zero n k
      have hstar : inner ℂ (Cslib.Quantum.ket (zeroBitString n)) (hadamardDickeVec n k) =
          (Real.sqrt (binomProb n k.val) : ℂ) := by
        rw [← inner_conj_symm, h, Complex.conj_ofReal]
      rw [PiLp.inner_apply, Finset.sum_eq_single (zeroBitString n)] at hstar
      · simpa [Cslib.Quantum.ket_apply] using hstar
      · intro x _ hx; simp [Cslib.Quantum.ket_apply, hx]
      · intro h; exact absurd (Finset.mem_univ _) h
    ext y
    rw [Matrix.ofLp_toEuclideanCLM, targetProjMatrix_mulVec, hcoeff, PiLp.smul_apply, smul_eq_mul,
      Cslib.Quantum.ket_apply]
    by_cases hy : y = zeroBitString n <;> simp [hy]
  rw [ctqwHamiltonian_eq, map_add, map_smul, add_apply, smul_apply,
    mixerMatrix_hadamardDickeVec, hproj, ← hadamardEmbed_dickePlusVec, smul_smul]
  have hR :
      hadamardEmbed n
        (Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := ℂ) (hadamardHamiltonian n α)
          (Cslib.Quantum.ket k)) =
      ∑ j : Fin (n + 1), (hadamardHamiltonian n α j k) • hadamardDickeVec n j := by
    change ∑ j : Fin (n + 1),
        (hadamardHamiltonian n α *ᵥ (Cslib.Quantum.ket k).ofLp) j • hadamardDickeVec n j = _
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    simp only [Matrix.mulVec, dotProduct, Cslib.Quantum.ket_apply]
    rw [Finset.sum_eq_single k]
    · simp
    · intro x _ hx; simp [hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hR]
  have hsplit :
      ∑ j : Fin (n + 1), (hadamardHamiltonian n α j k) • hadamardDickeVec n j =
        (∑ j : Fin (n + 1),
          (if j = k then ((α * ((n : ℝ) - 2 * (j.val : ℝ)) : ℝ) : ℂ) else 0) •
            hadamardDickeVec n j) +
        (∑ j : Fin (n + 1),
          ((Real.sqrt (binomProb n j.val) * Real.sqrt (binomProb n k.val) : ℝ) : ℂ) •
            hadamardDickeVec n j) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [hadamardHamiltonian_apply, add_smul]
  rw [hsplit]
  congr 1
  · rw [Finset.sum_eq_single k]
    · simp only [↓reduceIte]; push_cast; rfl
    · intro j _ hjk; simp [hjk]
    · intro h; exact absurd (Finset.mem_univ _) h
  · change (Real.sqrt (binomProb n k.val) : ℂ) •
      ∑ j : Fin (n + 1), (dickePlusVec n).ofLp j • hadamardDickeVec n j = _
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [dickePlusVec_apply, smul_smul]
    congr 1
    push_cast; ring

end Papers.arxiv_2403_15540
