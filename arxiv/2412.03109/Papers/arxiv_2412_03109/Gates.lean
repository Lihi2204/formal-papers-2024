module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhong-Xia Shang, "Pauli quantum computing:
   $I$ as $|0\rangle$ and $X$ as $|1\rangle$", arXiv:2412.03109,
   https://arxiv.org/abs/2412.03109. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.PhaseGates
public import Papers.arxiv_2412_03109.GammaBound
import CslibFrontier.Foundations.BooleanAnalysis.HadamardRectangles
import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup

/-!
# Optimal Channel Constructions of Universal Quantum Gates (Appendix A1)

This module formalizes the universal-gate portion of Appendix A1 (`\label{A1}`,
`main.tex:300-406`) of Zhong-Xia Shang, *"Pauli quantum computing: $I$ as $|0\rangle$ and $X$ as
$|1\rangle$"* (`arXiv:2412.03109`), together with wire-placement lifting
(`placeBlockDiagChannel`) used in Section 3.2.

## Main definitions

* `placeMatrix`, `placeBlockDiagChannel`: lift a $k$-qubit matrix or block-diagonal channel onto
  chosen wires `A : Fin k ↪ Fin n` of an $n$-qubit register.
* `gateS`, `gateT`, `gateH`, `gateCNOT`, `pauliX1`, `pauliY1`, `pauliZ1`, `hSH`, `hTH`, `hCnotH`:
  elementary gates and their Hadamard conjugates (`main.tex:227, 302`).
* `hadamardChannel`, `hSHChannel`, `hTHChannel`, `hCnotHChannel`: optimal CBE channels for
  $\{H, H S_g H, H T H, (H \otimes H)\mathrm{CNOT}(H \otimes H)\}$.

## Main results

* `pqcTargetOp_proj0_apply`, `pqcTargetOp_one_apply`: closed-form entry formulas for
  $U_B^{\dagger \otimes n}(|0\rangle\langle 0|^{\otimes n} \otimes V) U_B^{\otimes n}$ and
  $U_B^{\dagger \otimes n}(I_n \otimes V) U_B^{\otimes n}$.
* `IsPQCOp.place`: placing an $\eta$-PQC channel on wires `A : Fin k ↪ Fin n` preserves `IsPQCOp`
  with the exact same $\eta$.
* `isPQCOp_hadamardChannel`, `isPQCOp_hSHChannel`, `isPQCOp_hTHChannel`, `isPQCOp_hCnotHChannel`,
  and optimality upper bounds `eta_le_one_hSH`, `eta_le_one_hTH`, `eta_le_one_hCnotH`.
* Formalization-note witnesses for Appendix A1 typos (`main.tex:330-405`):
  `paperHSHChannel_implements_adjoint`, `paperHTHChannel_implements_adjoint`,
  `paperHCnotHChannel_annihilates_identity`.
-/

public section

namespace Papers.arxiv_2412_03109

open Matrix Finset Cslib.Quantum Cslib.BitString
open scoped Kronecker ComplexOrder

/-! ### Closed-form entry formulas for `pqcTargetOp` -/

/-- Closed-form entry formula for $U_B^{\dagger \otimes n}(|0\rangle\langle 0|^{\otimes n} \otimes
V) U_B^{\otimes n}$: entry $((a, b), (c, d))$ equals $2^{-n} V_{b + a, d + c}$
(cf. `main.tex:304, 372, 498`). -/
theorem pqcTargetOp_proj0_apply {n : ℕ} (V : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (a b c d : Fin n → Bool) :
    pqcTargetOp (pureState (ket (0 : Fin n → Bool))) V (a, b) (c, d) =
      (((2 : ℝ) ^ n)⁻¹ : ℂ) * V (b + a) (d + c) := by
  rw [pqcTargetOp_eq_mul]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, conjTranspose_apply,
    bellCircuit_apply, kroneckerMap_apply, pureState_apply, ket_apply]
  rw [Finset.sum_eq_single (0 : Fin n → Bool) (fun u _ hu => by
    simp only [hu, ↓reduceIte, star_zero, mul_zero, zero_mul, Finset.sum_const_zero]) (by simp)]
  rw [Finset.sum_eq_single (d + c) (fun v _ hv => by simp [hv]) (by simp)]
  simp only [↓reduceIte, star_one, mul_one]
  rw [Finset.sum_eq_single (0 : Fin n → Bool) (fun x _ hx => by
    rw [Finset.sum_eq_zero fun y _ => by simp [hx]]) (by simp)]
  rw [Finset.sum_eq_single (b + a) (fun y _ hy => by simp [hy]) (by simp)]
  simp only [↓reduceIte, dotProduct_zero, one_mul, star_mul', Complex.star_def,
    Complex.conj_ofReal]
  have hsz : signVal (0 : Bool) = 1 := signVal_false
  rw [hsz, Complex.ofReal_one, mul_one]
  calc
    (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) * V (b + a) (d + c) *
        (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ)
      = ((((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ)) *
          V (b + a) (d + c) := by ring
    _ = (((2 : ℝ) ^ n)⁻¹ : ℂ) * V (b + a) (d + c) := by
      rw [inv_sqrt_two_pow_mul_self n]
      push_cast
      rfl

/-- Closed-form entry formula for $U_B^{\dagger \otimes n}(I_n \otimes V) U_B^{\otimes n}$:
entry $((a, b), (c, d))$ equals $\delta_{a, c} V_{b + a, d + c}$ (`main.tex:448-468`). -/
theorem pqcTargetOp_one_apply {n : ℕ} (V : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (a b c d : Fin n → Bool) :
    pqcTargetOp (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) V (a, b) (c, d) =
      if a = c then V (b + a) (d + c) else 0 := by
  rw [pqcTargetOp_eq_mul]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, conjTranspose_apply,
    bellCircuit_apply, kroneckerMap_apply, Matrix.one_apply]
  have hinner (u v : Fin n → Bool) :
      ∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
          star (if y = b + a then (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) * (signVal (a ⬝ᵥ x) : ℂ)
            else 0) * ((if x = u then 1 else 0) * V y v) =
        star ((((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) * (signVal (a ⬝ᵥ u) : ℂ)) * V (b + a) v := by
    rw [Finset.sum_eq_single u (fun x _ hx => by
      rw [Finset.sum_eq_zero fun y _ => by simp [hx]]) (by simp)]
    rw [Finset.sum_eq_single (b + a) (fun y _ hy => by simp [hy]) (by simp)]
    simp only [↓reduceIte, one_mul]
  simp_rw [hinner]
  have houter (u : Fin n → Bool) :
      ∑ v : Fin n → Bool,
          (star ((((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) * (signVal (a ⬝ᵥ u) : ℂ)) * V (b + a) v) *
          (if v = d + c then (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) * (signVal (c ⬝ᵥ u) : ℂ) else 0) =
        (((2 ^ n : ℝ)⁻¹ : ℂ) * V (b + a) (d + c)) *
          ((signVal (a ⬝ᵥ u) * signVal (c ⬝ᵥ u) : ℝ) : ℂ) := by
    rw [Finset.sum_eq_single (d + c) (fun v _ hv => by simp [hv]) (by simp)]
    simp only [↓reduceIte, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
    rw [← inv_sqrt_two_pow_mul_self n]
    ring
  simp_rw [houter, ← Finset.mul_sum, ← Complex.ofReal_sum]
  rw [sum_signVal_dotProduct_mul_signVal_dotProduct a c, Fintype.card_fin]
  split_ifs with h
  · push_cast
    have h2 : ((2 : ℂ) ^ n) ≠ 0 := by positivity
    rw [mul_assoc, mul_comm (V (b + a) (d + c)), ← mul_assoc, inv_mul_cancel₀ h2, one_mul]
  · simp

theorem pureState_ket_zero_fixes_zero (n : ℕ) :
    pureState (ket (0 : Fin n → Bool)) *ᵥ (ket (0 : Fin n → Bool)).ofLp =
      (ket (0 : Fin n → Bool)).ofLp := by
  funext y
  simp [mulVec, dotProduct, pureState_apply, ket_apply]

/-! ### Placing $k$-qubit operators and block-diagonal channels on wires `A : Fin k ↪ Fin n` -/

/-- Place an arbitrary $k$-qubit matrix $M$ onto wires `A : Fin k ↪ Fin n`, acting as the identity
on all remaining wires (matching `Cslib.Quantum.place` on unitaries). -/
noncomputable def placeMatrix {n k : ℕ} (A : Fin k ↪ Fin n)
    (M : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  (M ⊗ₖ (1 : Matrix ({j // ¬∃ i, A i = j} → Bool) _ ℂ)).submatrix
    (splitEquiv A) (splitEquiv A)

theorem placeMatrix_apply {n k : ℕ} (A : Fin k ↪ Fin n)
    (M : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) (y x : Fin n → Bool) :
    placeMatrix A M y x =
      if ∀ j, (¬∃ i, A i = j) → y j = x j then M (y ∘ A) (x ∘ A) else 0 := by
  classical
  simp only [placeMatrix, submatrix_apply, kroneckerMap_apply, splitEquiv_apply_fst,
    splitEquiv_apply_snd, Matrix.one_apply, funext_iff, Subtype.forall]
  split_ifs <;> simp

theorem placeMatrix_coe_gate {n k : ℕ} (A : Fin k ↪ Fin n) (U : Gate k) :
    placeMatrix A (U : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) =
      (place A U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
  ext y x
  rw [placeMatrix_apply, place_apply]

theorem placeMatrix_one {n k : ℕ} (A : Fin k ↪ Fin n) :
    placeMatrix A (1 : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) = 1 := by
  simp [placeMatrix, submatrix_one_equiv]

theorem placeMatrix_mul {n k : ℕ} (A : Fin k ↪ Fin n)
    (M N : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) :
    placeMatrix A (M * N) = placeMatrix A M * placeMatrix A N := by
  simp only [placeMatrix, submatrix_mul_equiv, ← mul_kronecker_mul, Matrix.mul_one]

theorem placeMatrix_conjTranspose {n k : ℕ} (A : Fin k ↪ Fin n)
    (M : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) :
    (placeMatrix A M)ᴴ = placeMatrix A Mᴴ := by
  simp only [placeMatrix, conjTranspose_submatrix, conjTranspose_kronecker, conjTranspose_one]

theorem placeMatrix_sum {n k : ℕ} {α : Type*} (s : Finset α) (A : Fin k ↪ Fin n)
    (f : α → Matrix (Fin k → Bool) (Fin k → Bool) ℂ) :
    placeMatrix A (∑ a ∈ s, f a) = ∑ a ∈ s, placeMatrix A (f a) := by
  ext y x
  simp only [Matrix.sum_apply, placeMatrix_apply]
  split_ifs with h <;> simp

theorem entryConj_placeMatrix {n k : ℕ} (A : Fin k ↪ Fin n)
    (M : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) :
    entryConj (placeMatrix A M) = placeMatrix A (entryConj M) := by
  ext y x
  simp only [entryConj_apply, placeMatrix_apply]
  split_ifs <;> simp

theorem placeMatrix_mulVec_ket_zero {n k : ℕ} (A : Fin k ↪ Fin n)
    {F₀ : Matrix (Fin k → Bool) (Fin k → Bool) ℂ}
    (hF₀ : F₀ *ᵥ (ket (0 : Fin k → Bool)).ofLp = (ket (0 : Fin k → Bool)).ofLp) :
    placeMatrix A F₀ *ᵥ (ket (0 : Fin n → Bool)).ofLp = (ket (0 : Fin n → Bool)).ofLp := by
  funext y
  simp only [mulVec, dotProduct, ket_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, placeMatrix_apply]
  have hcomp : ((0 : Fin n → Bool) ∘ A) = (0 : Fin k → Bool) := rfl
  have hF0_val : F₀ (y ∘ A) 0 = if y ∘ A = 0 then 1 else 0 := by
    have := congrFun hF₀ (y ∘ A)
    simpa [mulVec, dotProduct, ket_apply] using this
  rw [hcomp, hF0_val]
  by_cases hy : y = 0
  · subst hy; simp
  · by_cases hoff : ∀ j, (¬∃ i, A i = j) → y j = (0 : Fin n → Bool) j
    · have hne : y ∘ A ≠ 0 := by
        intro h0
        apply hy
        funext j
        by_cases hj : ∃ i, A i = j
        · obtain ⟨i, rfl⟩ := hj
          exact congrFun h0 i
        · exact hoff j hj
      simp only [hne, hy, ↓reduceIte, ite_self]
    · simp only [hoff, hy, ↓reduceIte]

/-- Place a $k$-qubit block-diagonal channel `C` onto wires `A : Fin k ↪ Fin n` of an $n$-qubit
register, preserving `numKraus` and CPTP completeness. -/
noncomputable def placeBlockDiagChannel {n k : ℕ} (A : Fin k ↪ Fin n)
    (C : BlockDiagChannel (Fin k → Bool)) : BlockDiagChannel (Fin n → Bool) where
  numKraus := C.numKraus
  K := fun i => placeMatrix A (C.K i)
  L := fun i => placeMatrix A (C.L i)
  sum_K_mul := by
    simp_rw [placeMatrix_conjTranspose, ← placeMatrix_mul, ← placeMatrix_sum, C.sum_K_mul,
      placeMatrix_one]
  sum_L_mul := by
    simp_rw [placeMatrix_conjTranspose, ← placeMatrix_mul, ← placeMatrix_sum, C.sum_L_mul,
      placeMatrix_one]

theorem placeBlockDiagChannel_numKraus {n k : ℕ} (A : Fin k ↪ Fin n)
    (C : BlockDiagChannel (Fin k → Bool)) :
    (placeBlockDiagChannel A C).numKraus = C.numKraus := by
  rfl

private theorem card_compl_range_embedding {n k : ℕ} (A : Fin k ↪ Fin n) :
    k + Fintype.card {j : Fin n // ¬∃ i : Fin k, A i = j} = n := by
  classical
  have h1 := Fintype.card_congr (Equiv.sumCompl (fun j : Fin n => ∃ i : Fin k, A i = j))
  have h2 : Fintype.card {j : Fin n // ∃ i : Fin k, A i = j} = k := by
    have heq : {j : Fin n // ∃ i : Fin k, A i = j} ≃ Set.range A :=
      Equiv.subtypeEquivRight fun _ => Set.mem_range.symm
    rw [Fintype.card_congr heq, ← Fintype.card_congr (Equiv.ofInjective A A.injective),
      Fintype.card_fin]
  simp only [Fintype.card_sum, Fintype.card_fin, h2] at h1
  exact h1

private theorem dotProduct_splitEquiv {n k : ℕ} (A : Fin k ↪ Fin n) (x y : Fin n → Bool) :
    x ⬝ᵥ y = ((splitEquiv A x).1 ⬝ᵥ (splitEquiv A y).1 +
      (splitEquiv A x).2 ⬝ᵥ (splitEquiv A y).2) := by
  classical
  rw [dotProduct, ← (Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n =>
    ∃ i : Fin k, A i = j))]
  congr 1
  · rw [dotProduct]
    refine (Finset.sum_bij (fun (i : Fin k) _ => A i)
      (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨i, rfl⟩⟩)
      (fun i₁ _ i₂ _ h => A.injective h)
      (fun j hj => by
        obtain ⟨i, rfl⟩ := (Finset.mem_filter.mp hj).2
        exact ⟨i, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)).symm
  · rw [dotProduct]
    refine (Finset.sum_bij (fun (j : {j : Fin n // ¬∃ i : Fin k, A i = j}) _ => j.1)
      (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩)
      (fun j₁ _ j₂ _ h => Subtype.ext h)
      (fun j hj => ⟨⟨j, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ => rfl)).symm

/-- Placing an $\eta$-PQC channel onto wires `A : Fin k ↪ Fin n` yields an $\eta$-PQC channel for
`placeMatrix A V` with the exact same $\eta$. -/
theorem IsPQCOp.place {n k : ℕ} (A : Fin k ↪ Fin n)
    {C : BlockDiagChannel (Fin k → Bool)}
    {V : Matrix (Fin k → Bool) (Fin k → Bool) ℂ} {η : ℝ}
    (hC : IsPQCOp C V η) :
    IsPQCOp (placeBlockDiagChannel A C) (placeMatrix A V) η := by
  classical
  obtain ⟨F₀, hfix, hcbe⟩ := isPQCOp_iff.mp hC
  refine isPQCOp_iff.mpr ⟨placeMatrix A F₀, placeMatrix_mulVec_ket_zero A hfix, hcbe.eta_pos, ?_⟩
  let R := {j : Fin n // ¬∃ i, A i = j}
  have hcard : k + Fintype.card R = n := card_compl_range_embedding A
  have hsplit_add (x y : Fin n → Bool) :
      splitEquiv A (x + y) = ((splitEquiv A x).1 + (splitEquiv A y).1,
        (splitEquiv A x).2 + (splitEquiv A y).2) := by
    ext i <;> rfl
  let bellR : Matrix ((R → Bool) × (R → Bool)) ((R → Bool) × (R → Bool)) ℂ :=
    fun p q => if p.2 = q.2 + q.1 then
      (((Real.sqrt (2 ^ Fintype.card R))⁻¹ : ℝ) : ℂ) * (signVal (q.1 ⬝ᵥ p.1) : ℂ)
    else 0
  have hbell_split (a b c d : Fin n → Bool) :
      bellCircuit n (a, b) (c, d) =
        bellCircuit k (a ∘ A, b ∘ A) (c ∘ A, d ∘ A) *
          bellR ((splitEquiv A a).2, (splitEquiv A b).2)
            ((splitEquiv A c).2, (splitEquiv A d).2) := by
    rw [bellCircuit_apply, bellCircuit_apply]
    dsimp only [bellR]
    have hiff : (b = d + c) ↔
        (b ∘ A = d ∘ A + c ∘ A ∧
          (splitEquiv A b).2 = (splitEquiv A d).2 + (splitEquiv A c).2) := by
      rw [← (splitEquiv A).injective.eq_iff, hsplit_add, Prod.ext_iff]
      rfl
    simp only [hiff]
    by_cases h2 : b ∘ A = d ∘ A + c ∘ A
    · by_cases h3 : (splitEquiv A b).2 = (splitEquiv A d).2 + (splitEquiv A c).2
      · simp only [h2, h3, and_self, ↓reduceIte]
        have hsq : (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) =
            (((Real.sqrt (2 ^ k))⁻¹ : ℝ) : ℂ) *
              (((Real.sqrt (2 ^ Fintype.card R))⁻¹ : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul, ← mul_inv, ← Real.sqrt_mul (by positivity), ← pow_add, hcard]
        have hdot : signVal (c ⬝ᵥ a) =
            signVal ((c ∘ A) ⬝ᵥ (a ∘ A)) *
              signVal ((splitEquiv A c).2 ⬝ᵥ (splitEquiv A a).2) := by
          rw [dotProduct_splitEquiv A c a]
          exact signVal_xor _ _
        rw [hsq, hdot, Complex.ofReal_mul]
        ring
      · simp only [h2, h3, and_false, ↓reduceIte, mul_zero]
    · simp only [h2, false_and, ↓reduceIte, zero_mul]
  have hbellR_unitary : bellRᴴ * bellR = 1 := by
    ext ⟨a, b⟩ ⟨c, d⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
    simp only [conjTranspose_apply, Prod.mk.injEq]
    dsimp only [bellR]
    have houter (u : R → Bool) :
        ∑ v : R → Bool,
            star (if v = b + a then
              (((Real.sqrt (2 ^ Fintype.card R))⁻¹ : ℝ) : ℂ) * (signVal (a ⬝ᵥ u) : ℂ)
            else 0) *
            (if v = d + c then
              (((Real.sqrt (2 ^ Fintype.card R))⁻¹ : ℝ) : ℂ) * (signVal (c ⬝ᵥ u) : ℂ)
            else 0) =
          if b + a = d + c then
            (((2 ^ Fintype.card R : ℝ)⁻¹ : ℂ)) *
              ((signVal (a ⬝ᵥ u) * signVal (c ⬝ᵥ u) : ℝ) : ℂ)
          else 0 := by
      rw [Finset.sum_eq_single (b + a) (fun v _ hv => by simp [hv]) (by simp)]
      simp only [↓reduceIte]
      split_ifs with h
      · simp only [star_mul', Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
        rw [← inv_sqrt_two_pow_mul_self (Fintype.card R)]
        ring
      · simp
    simp_rw [houter]
    by_cases hba : b + a = d + c
    · simp only [hba, ↓reduceIte, ← Finset.mul_sum, ← Complex.ofReal_sum]
      rw [sum_signVal_dotProduct_mul_signVal_dotProduct a c]
      by_cases hac : a = c
      · subst hac
        have hbd : b = d := by
          have := congrArg (· + a) hba
          simpa [Cslib.BitString.add_cancel_right] using this
        subst hbd
        push_cast
        simp
      · simp [hac]
    · simp only [hba, ↓reduceIte, Finset.sum_const_zero]
      split_ifs with h
      · exfalso; exact hba (by rw [h.1, h.2])
      · rfl
  let split2 :
      ((Fin n → Bool) × (Fin n → Bool)) ≃
        ((Fin k → Bool) × (Fin k → Bool)) × ((R → Bool) × (R → Bool)) :=
    { toFun := fun p => (((splitEquiv A p.1).1, (splitEquiv A p.2).1),
        ((splitEquiv A p.1).2, (splitEquiv A p.2).2))
      invFun := fun q => ((splitEquiv A).symm (q.1.1, q.2.1),
        (splitEquiv A).symm (q.1.2, q.2.2))
      left_inv := fun ⟨x, y⟩ =>
        Prod.ext ((splitEquiv A).symm_apply_apply x) ((splitEquiv A).symm_apply_apply y)
      right_inv := fun ⟨⟨x₁, y₁⟩, ⟨x₂, y₂⟩⟩ => by simp }
  have hbell_eq : bellCircuit n = (bellCircuit k ⊗ₖ bellR).submatrix split2 split2 := by
    ext ⟨a, b⟩ ⟨c, d⟩
    simpa [split2] using hbell_split a b c d
  have hFV_eq :
      placeMatrix A F₀ ⊗ₖ placeMatrix A V =
        ((F₀ ⊗ₖ V) ⊗ₖ (1 : Matrix ((R → Bool) × (R → Bool)) _ ℂ)).submatrix split2 split2 := by
    ext ⟨a, b⟩ ⟨c, d⟩
    simp only [kroneckerMap_apply, placeMatrix, submatrix_apply, split2, Equiv.coe_fn_mk,
      Matrix.one_apply, Prod.mk.injEq]
    split_ifs <;> simp_all
  have hpqc_eq :
      pqcTargetOp (placeMatrix A F₀) (placeMatrix A V) =
        (pqcTargetOp F₀ V ⊗ₖ
          (1 : Matrix ((R → Bool) × (R → Bool)) _ ℂ)).submatrix split2 split2 := by
    rw [pqcTargetOp_eq_mul, pqcTargetOp_eq_mul, hbell_eq, hFV_eq, conjTranspose_submatrix,
      conjTranspose_kronecker, submatrix_mul_equiv, submatrix_mul_equiv, ← mul_kronecker_mul,
      ← mul_kronecker_mul, Matrix.mul_one, hbellR_unitary]
  have hkron_eq :
      (placeBlockDiagChannel A C).kroneckerOp =
        (C.kroneckerOp ⊗ₖ (1 : Matrix ((R → Bool) × (R → Bool)) _ ℂ)).submatrix split2 split2 := by
    ext ⟨a, b⟩ ⟨c, d⟩
    rw [BlockDiagChannel.kroneckerOp_eq_sum, BlockDiagChannel.kroneckerOp_eq_sum]
    change (∑ i : Fin C.numKraus,
      placeMatrix A (C.K i) ⊗ₖ entryConj (placeMatrix A (C.L i))) (a, b) (c, d) = _
    simp_rw [entryConj_placeMatrix]
    simp only [Matrix.sum_apply, kroneckerMap_apply, placeMatrix,
      submatrix_apply, split2, Equiv.coe_fn_mk, Matrix.one_apply, Prod.mk.injEq]
    by_cases h1 : (fun j : {j // ¬∃ i, A i = j} => a j.1) = (fun j => c j.1)
    · by_cases h2 : (fun j : {j // ¬∃ i, A i = j} => b j.1) = (fun j => d j.1)
      · simp [h1, h2]
      · simp [h1, h2]
    · simp [h1]
  rw [hkron_eq, hpqc_eq, hcbe.kronecker_eq, smul_kronecker]
  rfl

/-- Conjugation by `hadamardN n` commutes with `placeMatrix A`:
$H^{\otimes n} (U[A]) H^{\otimes n} = (H^{\otimes k} U H^{\otimes k})[A]$. -/
theorem hadamardN_mul_placeMatrix_mul_hadamardN {n k : ℕ} (A : Fin k ↪ Fin n)
    (M : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) :
    hadamardN n * placeMatrix A M * hadamardN n =
      placeMatrix A (hadamardN k * M * hadamardN k) := by
  classical
  let R := {j : Fin n // ¬∃ i, A i = j}
  have hcard : k + Fintype.card R = n := card_compl_range_embedding A
  let HR : Matrix (R → Bool) (R → Bool) ℂ :=
    fun y x => (((Real.sqrt (2 ^ Fintype.card R))⁻¹ : ℝ) : ℂ) * (signVal (x ⬝ᵥ y) : ℂ)
  have hHR_sq : HR * HR = 1 := by
    ext y z
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hsum :
        ∑ x : R → Bool, HR y x * HR x z =
          (((2 ^ Fintype.card R : ℝ)⁻¹ : ℂ)) *
            ((∑ x : R → Bool, signVal (y ⬝ᵥ x) * signVal (z ⬝ᵥ x) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      dsimp only [HR]
      rw [Complex.ofReal_mul, dotProduct_comm x y, ← inv_sqrt_two_pow_mul_self (Fintype.card R)]
      ring
    rw [hsum, sum_signVal_dotProduct_mul_signVal_dotProduct y z]
    split_ifs with h
    · push_cast
      have hne : ((2 : ℂ) ^ Fintype.card R) ≠ 0 := by positivity
      exact inv_mul_cancel₀ hne
    · simp
  have hH_eq : hadamardN n = (hadamardN k ⊗ₖ HR).submatrix (splitEquiv A) (splitEquiv A) := by
    ext y x
    rw [hadamardN_apply, submatrix_apply, kroneckerMap_apply, hadamardN_apply]
    dsimp only [HR]
    have hsq : (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) =
        (((Real.sqrt (2 ^ k))⁻¹ : ℝ) : ℂ) *
          (((Real.sqrt (2 ^ Fintype.card R))⁻¹ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← mul_inv, ← Real.sqrt_mul (by positivity), ← pow_add, hcard]
    have hdot : signVal (x ⬝ᵥ y) =
        signVal ((splitEquiv A x).1 ⬝ᵥ (splitEquiv A y).1) *
          signVal ((splitEquiv A x).2 ⬝ᵥ (splitEquiv A y).2) := by
      rw [dotProduct_splitEquiv A x y]
      exact signVal_xor _ _
    rw [hsq, hdot, Complex.ofReal_mul]
    ring
  rw [hH_eq, placeMatrix, placeMatrix, submatrix_mul_equiv, submatrix_mul_equiv,
    ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, hHR_sq]

/-! ### Elementary gate definitions (`main.tex:208, 227, 302`) -/

/-- The single-qubit phase gate $S_g = \mathrm{diag}(1, i)$ on `Fin 1 → Bool`
(`main.tex:208`). -/
noncomputable def gateS : Gate 1 :=
  ⟨Matrix.diagonal fun x => if x 0 then Complex.I else 1, by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
    ext y x
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, conjTranspose_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single y (fun w _ hw => by simp [Ne.symm hw]) (by simp)]
    by_cases hyx : y = x
    · subst hyx
      cases y 0 <;> simp
    · simp [hyx, Ne.symm hyx]⟩

theorem gateS_apply (y x : Fin 1 → Bool) :
    (gateS : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y = x then (if x 0 then Complex.I else 1) else 0 := by
  change Matrix.diagonal (fun u : Fin 1 → Bool => if u 0 then Complex.I else 1) y x = _
  rw [Matrix.diagonal_apply]
  by_cases h : y = x
  · subst h; simp
  · simp [h]

/-- The single-qubit $T$ gate, reusing `Cslib.Quantum.Gate.phaseT`. -/
noncomputable abbrev gateT : Gate 1 := Cslib.Quantum.Gate.phaseT

/-- The single-qubit Hadamard gate, reusing `Cslib.Quantum.Gate.hadamard`. -/
noncomputable abbrev gateH : Gate 1 := Cslib.Quantum.Gate.hadamard

/-- The two-qubit CNOT gate, reusing `Cslib.Quantum.Gate.cnot`. -/
noncomputable abbrev gateCNOT : Gate 2 := Cslib.Quantum.Gate.cnot

/-- `hadamardN 1` equals `Cslib.Quantum.Gate.hadamard`. -/
theorem hadamardN_one_eq_gateH :
    hadamardN 1 = (gateH : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) := by
  ext y x
  rw [hadamardN_apply, Gate.hadamard_apply]
  have hdot : x ⬝ᵥ y = (x 0 && y 0) := by
    simp only [dotProduct, Fin.sum_univ_one]
    rfl
  rw [hdot, pow_one]
  cases hx : x 0 <;> cases hy : y 0 <;> simp [signVal_false, signVal_true, mul_comm]

/-- Single-qubit Pauli-$X$ on `Fin 1 → Bool`. -/
noncomputable def pauliX1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ :=
  pauliX.submatrix (Equiv.funUnique (Fin 1) Bool) (Equiv.funUnique (Fin 1) Bool)

/-- Single-qubit Pauli-$Y$ on `Fin 1 → Bool`. -/
noncomputable def pauliY1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ :=
  pauliY.submatrix (Equiv.funUnique (Fin 1) Bool) (Equiv.funUnique (Fin 1) Bool)

/-- Single-qubit Pauli-$Z$ on `Fin 1 → Bool`. -/
noncomputable def pauliZ1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ :=
  pauliZ.submatrix (Equiv.funUnique (Fin 1) Bool) (Equiv.funUnique (Fin 1) Bool)

theorem pauliX1_apply (y x : Fin 1 → Bool) :
    pauliX1 y x = if y 0 = !x 0 then 1 else 0 := by
  simp [pauliX1, pauliX_apply]

theorem pauliY1_apply (y x : Fin 1 → Bool) :
    pauliY1 y x = if y 0 = x 0 then 0 else if y 0 then Complex.I else -Complex.I := by
  simp [pauliY1, pauliY_apply]

theorem pauliZ1_apply (y x : Fin 1 → Bool) :
    pauliZ1 y x = if y 0 = x 0 then (if y 0 then -1 else 1) else 0 := by
  simp [pauliZ1, pauliZ_apply]

theorem pauliX1_isHermitian : pauliX1.IsHermitian := by
  rw [IsHermitian, pauliX1, conjTranspose_submatrix, pauliX_isHermitian.eq]

theorem pauliY1_isHermitian : pauliY1.IsHermitian := by
  rw [IsHermitian, pauliY1, conjTranspose_submatrix, pauliY_isHermitian.eq]

theorem pauliZ1_isHermitian : pauliZ1.IsHermitian := by
  rw [IsHermitian, pauliZ1, conjTranspose_submatrix, pauliZ_isHermitian.eq]

theorem pauliX1_mul_self : pauliX1 * pauliX1 = 1 := by
  rw [pauliX1, submatrix_mul_equiv, pauliX_mul_self, submatrix_one_equiv]

theorem pauliY1_mul_self : pauliY1 * pauliY1 = 1 := by
  rw [pauliY1, submatrix_mul_equiv, pauliY_mul_self, submatrix_one_equiv]

theorem pauliZ1_mul_self : pauliZ1 * pauliZ1 = 1 := by
  rw [pauliZ1, submatrix_mul_equiv, pauliZ_mul_self, submatrix_one_equiv]

theorem entryConj_pauliX1 : entryConj pauliX1 = pauliX1 := by
  ext y x; cases hy : y 0 <;> cases hx : x 0 <;> simp [entryConj_apply, pauliX1_apply, hy, hx]

theorem entryConj_pauliZ1 : entryConj pauliZ1 = pauliZ1 := by
  ext y x; cases hy : y 0 <;> cases hx : x 0 <;> simp [entryConj_apply, pauliZ1_apply, hy, hx]

theorem entryConj_pauliY1 : entryConj pauliY1 = -pauliY1 := by
  ext y x; cases hy : y 0 <;> cases hx : x 0 <;> simp [entryConj_apply, pauliY1_apply, hy, hx]

/-- Hadamard-conjugated $S_g$ gate $H S_g H$ (`main.tex:227, 328`). -/
noncomputable def hSH : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ :=
  hadamardN 1 * (gateS : Matrix _ _ ℂ) * hadamardN 1

theorem hSH_eq : hSH = hadamardN 1 * (gateS : Matrix _ _ ℂ) * hadamardN 1 := by rfl

/-- Hadamard-conjugated $T$ gate $H T H$ (`main.tex:227, 349`). -/
noncomputable def hTH : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ :=
  hadamardN 1 * (gateT : Matrix _ _ ℂ) * hadamardN 1

theorem hTH_eq : hTH = hadamardN 1 * (gateT : Matrix _ _ ℂ) * hadamardN 1 := by rfl

/-- Hadamard-conjugated CNOT gate $(H \otimes H)\,\mathrm{CNOT}\,(H \otimes H)$
(`main.tex:227, 370`). -/
noncomputable def hCnotH : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ :=
  hadamardN 2 * (gateCNOT : Matrix _ _ ℂ) * hadamardN 2

theorem hCnotH_eq : hCnotH = hadamardN 2 * (gateCNOT : Matrix _ _ ℂ) * hadamardN 2 := by rfl

/-- Generic $H$-conjugated diagonal phase gate $H\,\mathrm{diag}(1, \omega)\,H =
\frac{1+\omega}{2} I + \frac{1-\omega}{2} X$. -/
noncomputable def hadamardDiagPhase (ω : ℂ) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ :=
  ((1 + ω) / 2) • (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) + ((1 - ω) / 2) • pauliX1

theorem hadamardDiagPhase_apply (ω : ℂ) (y x : Fin 1 → Bool) :
    hadamardDiagPhase ω y x = if y 0 = x 0 then (1 + ω) / 2 else (1 - ω) / 2 := by
  have hiff : (y = x) ↔ (y 0 = x 0) := by
    constructor
    · intro h; rw [h]
    · intro h; funext i; fin_cases i; exact h
  simp only [hadamardDiagPhase, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    pauliX1_apply, smul_eq_mul, hiff]
  cases hy : y 0 <;> cases hx : x 0 <;> simp

theorem fin1_sum_eq (f : (Fin 1 → Bool) → ℂ) :
    ∑ x : Fin 1 → Bool, f x = f (fun _ => false) + f (fun _ => true) := by
  rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) Bool) _ (fun b => f (fun _ => b)) (fun x => by
    congr 1; funext i; fin_cases i; rfl), Fintype.sum_bool, add_comm]

theorem hadamardN_mul_diag_mul_hadamardN (ω : ℂ) :
    hadamardN 1 * (Matrix.diagonal fun x : Fin 1 → Bool => if x 0 then ω else 1) * hadamardN 1 =
      hadamardDiagPhase ω := by
  ext y x
  rw [hadamardDiagPhase_apply, Matrix.mul_apply]
  simp_rw [Matrix.mul_diagonal]
  simp only [fin1_sum_eq, hadamardN_apply]
  have h2 : (((Real.sqrt (2 ^ 1))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (2 ^ 1))⁻¹ : ℝ) : ℂ) = 2⁻¹ := by
    simpa [pow_one] using inv_sqrt_two_pow_mul_self 1
  have hdot (u v : Fin 1 → Bool) : u ⬝ᵥ v = (u 0 && v 0) := by
    simp only [dotProduct, Fin.sum_univ_one]; rfl
  simp_rw [hdot]
  cases hy : y 0 <;> cases hx : x 0 <;>
    simp only [Bool.and_false, Bool.and_true,
      Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, signVal_false, signVal_true,
      Complex.ofReal_one, Complex.ofReal_neg, mul_one, mul_neg, neg_mul, neg_neg]
  · linear_combination (1 + ω) * h2
  · linear_combination (1 - ω) * h2
  · linear_combination (1 - ω) * h2
  · linear_combination (1 + ω) * h2

theorem hSH_eq_hadamardDiagPhase : hSH = hadamardDiagPhase Complex.I := by
  rw [hSH, ← hadamardN_mul_diag_mul_hadamardN]
  rfl

theorem hTH_eq_hadamardDiagPhase :
    hTH = hadamardDiagPhase (Complex.exp (Complex.I * (Real.pi / 4))) := by
  rw [hTH, ← hadamardN_mul_diag_mul_hadamardN]
  congr 2
  ext y x
  rw [Gate.phaseT_apply, Matrix.diagonal_apply]
  by_cases h : y = x
  · subst h; simp
  · have h0 : y 0 ≠ x 0 := fun h0 => h (funext fun i => by fin_cases i; exact h0)
    simp [h, h0]

/-- Explicit entries of $(H \otimes H)\,\mathrm{CNOT}\,(H \otimes H) = \mathrm{CNOT}_{2,1}$. -/
theorem hCnotH_apply (y x : Fin 2 → Bool) :
    hCnotH y x = if y 0 = (x 0 ^^ x 1) ∧ y 1 = x 1 then 1 else 0 := by
  rw [hCnotH]
  have hmul (u v : Fin 2 → Bool) :
      (hadamardN 2 * (gateCNOT : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ)) u v =
        hadamardN 2 u (Function.update v 1 (v 1 ^^ v 0)) := by
    rw [Matrix.mul_apply]
    simp_rw [Gate.cnot_apply, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single (Function.update v 1 (v 1 ^^ v 0))
      (fun w _ hw => by simp [hw]) (by simp)]
    simp
  rw [Matrix.mul_apply]
  simp_rw [hmul, hadamardN_apply]
  have hsq : (((Real.sqrt (2 ^ 2))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (2 ^ 2))⁻¹ : ℝ) : ℂ) = 4⁻¹ := by
    simpa [show (2 : ℝ) ^ 2 = 4 by norm_num] using inv_sqrt_two_pow_mul_self 2
  have hdot2 (u v : Fin 2 → Bool) : u ⬝ᵥ v = ((u 0 && v 0) ^^ (u 1 && v 1)) := by
    simp only [dotProduct, Fin.sum_univ_two]
    rfl
  rw [Fintype.sum_equiv (finTwoArrowEquiv Bool) _
    (fun p : Bool × Bool =>
      ((((Real.sqrt (2 ^ 2))⁻¹ : ℝ) : ℂ) *
        (signVal ((Function.update (finTwoArrowEquiv Bool |>.symm p) 1
          (p.2 ^^ p.1)) ⬝ᵥ y) : ℂ)) *
      ((((Real.sqrt (2 ^ 2))⁻¹ : ℝ) : ℂ) *
        (signVal (x ⬝ᵥ (finTwoArrowEquiv Bool |>.symm p)) : ℂ)))
    (fun w => by
      have hw : (finTwoArrowEquiv Bool).symm (finTwoArrowEquiv Bool w) = w :=
        (finTwoArrowEquiv Bool).symm_apply_apply w
      rw [hw]; rfl)]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, hdot2, finTwoArrowEquiv_symm_apply, Function.update_self,
    Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
  have hfactor : ∀ a b : ℂ,
      ((((Real.sqrt (2 ^ 2))⁻¹ : ℝ) : ℂ) * a) * ((((Real.sqrt (2 ^ 2))⁻¹ : ℝ) : ℂ) * b) =
        4⁻¹ * (a * b) := fun a b => by
    calc
      ((((Real.sqrt (2 ^ 2))⁻¹ : ℝ) : ℂ) * a) * ((((Real.sqrt (2 ^ 2))⁻¹ : ℝ) : ℂ) * b)
        = ((((Real.sqrt (2 ^ 2))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (2 ^ 2))⁻¹ : ℝ) : ℂ)) * (a * b) := by
          ring
      _ = 4⁻¹ * (a * b) := by rw [hsq]
  simp_rw [hfactor]
  cases hy0 : y 0 <;> cases hy1 : y 1 <;> cases hx0 : x 0 <;> cases hx1 : x 1 <;>
    simp [signVal_false, signVal_true] <;> norm_num

/-! ### Appendix A1: Hadamard gate channel (`main.tex:307-326`) -/

/-- The 4-Kraus-operator channel implementing $H$ in PQC with optimal $\eta = 1/\sqrt{2}$
(Appendix A1, `main.tex:309-325`):
$\frac{1}{2}(I, X), \frac{1}{2}(Z, Z), \frac{1}{2}(X, I), \frac{1}{2}(Y, Y)$. -/
noncomputable def hadamardChannel : BlockDiagChannel (Fin 1 → Bool) where
  numKraus := 4
  K := fun
    | ⟨0, _⟩ => (2⁻¹ : ℂ) • 1
    | ⟨1, _⟩ => (2⁻¹ : ℂ) • pauliZ1
    | ⟨2, _⟩ => (2⁻¹ : ℂ) • pauliX1
    | ⟨3, _⟩ => (2⁻¹ : ℂ) • pauliY1
  L := fun
    | ⟨0, _⟩ => (2⁻¹ : ℂ) • pauliX1
    | ⟨1, _⟩ => (2⁻¹ : ℂ) • pauliZ1
    | ⟨2, _⟩ => (2⁻¹ : ℂ) • 1
    | ⟨3, _⟩ => (2⁻¹ : ℂ) • pauliY1
  sum_K_mul := by
    rw [Fin.sum_univ_four]
    simp only [conjTranspose_smul, conjTranspose_one, pauliZ1_isHermitian.eq,
      pauliX1_isHermitian.eq, pauliY1_isHermitian.eq, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, Matrix.mul_one, pauliZ1_mul_self, pauliX1_mul_self, pauliY1_mul_self]
    rw [← add_smul, ← add_smul, ← add_smul]
    have hstar : star (2⁻¹ : ℂ) = (2⁻¹ : ℂ) := by norm_num
    rw [hstar]
    norm_num
  sum_L_mul := by
    rw [Fin.sum_univ_four]
    simp only [conjTranspose_smul, conjTranspose_one, pauliZ1_isHermitian.eq,
      pauliX1_isHermitian.eq, pauliY1_isHermitian.eq, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, Matrix.mul_one, pauliZ1_mul_self, pauliX1_mul_self, pauliY1_mul_self]
    rw [← add_smul, ← add_smul, ← add_smul]
    have hstar : star (2⁻¹ : ℂ) = (2⁻¹ : ℂ) := by norm_num
    rw [hstar]
    norm_num

theorem hadamardChannel_numKraus : hadamardChannel.numKraus = 4 := by rfl

/-- `hadamardChannel` implements $H$ in PQC with $\eta = 1/\sqrt{2}$ (`main.tex:326`). -/
theorem isPQCOp_hadamardChannel :
    IsPQCOp hadamardChannel (hadamardN 1) ((Real.sqrt 2)⁻¹) := by
  refine isPQCOp_iff.mpr ⟨pureState (ket 0), pureState_ket_zero_fixes_zero 1, by positivity, ?_⟩
  ext ⟨a, b⟩ ⟨c, d⟩
  rw [BlockDiagChannel.kroneckerOp_eq_sum, Matrix.smul_apply, pqcTargetOp_proj0_apply,
    hadamardN_apply]
  change (∑ i : Fin 4, hadamardChannel.K i ⊗ₖ entryConj (hadamardChannel.L i)) (a, b) (c, d) = _
  rw [Fin.sum_univ_four]
  simp only [hadamardChannel, Matrix.add_apply, kroneckerMap_apply, entryConj_smul, entryConj_one,
    entryConj_pauliX1, entryConj_pauliZ1, entryConj_pauliY1, Matrix.smul_apply, Matrix.neg_apply,
    smul_eq_mul, pauliX1_apply, pauliZ1_apply, pauliY1_apply, Matrix.one_apply]
  have hstar : star (2⁻¹ : ℂ) = (2⁻¹ : ℂ) := by norm_num
  have h1iff (u v : Fin 1 → Bool) : (u = v) ↔ (u 0 = v 0) := by
    constructor
    · intro h; rw [h]
    · intro h; funext i; fin_cases i; exact h
  have hdot : (d + c) ⬝ᵥ (b + a) = ((d 0 ^^ c 0) && (b 0 ^^ a 0)) := by
    simp only [dotProduct, Fin.sum_univ_one]
    rfl
  have h2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 2⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  simp only [hstar, h1iff a c, h1iff b d, hdot, pow_one]
  push_cast
  have hfac : ((Real.sqrt 2 : ℂ))⁻¹ * (2⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹) = 4⁻¹ := by
    have h2' : ((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹ = 2⁻¹ := by
      simpa [Complex.ofReal_inv] using h2
    calc
      ((Real.sqrt 2 : ℂ))⁻¹ * (2⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹)
        = 2⁻¹ * (((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹) := by ring
      _ = 2⁻¹ * 2⁻¹ := by rw [h2']
      _ = 4⁻¹ := by norm_num
  cases ha : a 0 <;> cases hb : b 0 <;> cases hc : c 0 <;> cases hd : d 0 <;>
    simp only [Bool.xor_false, Bool.xor_true,
      Bool.and_false, Bool.and_true, Bool.not_false, Bool.not_true, Bool.false_eq_true,
      Bool.true_eq_false, ↓reduceIte, signVal_false, signVal_true, Complex.ofReal_one,
      Complex.ofReal_neg, mul_zero, zero_mul, mul_one, add_zero, zero_add,
      neg_zero, neg_neg, mul_neg, neg_mul, ← mul_assoc, hfac] <;>
    ring_nf <;> simp [Complex.I_sq] <;> norm_num

/-! ### Appendix A1: $H S_g H$ and $H T H$ channels (`main.tex:328-368`) -/

/-- Generic 2-Kraus-operator channel implementing `hadamardDiagPhase ω` for any unit-modulus
phase $\omega$ ($\bar{\omega}\omega = 1$) with optimal $\eta = 1$:
$K_0 = \frac{1}{\sqrt{2}} I$, $L_0 = \frac{1}{\sqrt{2}} B^*$,
$K_1 = \frac{1}{\sqrt{2}} X$, $L_1 = \frac{1}{\sqrt{2}} X B^*$, where
$B = \mathrm{hadamardDiagPhase}(\omega)$. -/
noncomputable def hadamardDiagPhaseChannel (ω : ℂ) (hω : star ω * ω = 1) :
    BlockDiagChannel (Fin 1 → Bool) where
  numKraus := 2
  K := fun
    | ⟨0, _⟩ => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • 1
    | ⟨1, _⟩ => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • pauliX1
  L := fun
    | ⟨0, _⟩ => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • hadamardDiagPhase (star ω)
    | ⟨1, _⟩ => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (pauliX1 * hadamardDiagPhase (star ω))
  sum_K_mul := by
    rw [Fin.sum_univ_two]
    have h2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 2⁻¹ := by
      rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
    simp only [conjTranspose_smul, conjTranspose_one, pauliX1_isHermitian.eq, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, Matrix.mul_one, pauliX1_mul_self, Complex.star_def,
      Complex.conj_ofReal, h2, ← add_smul]
    norm_num
  sum_L_mul := by
    rw [Fin.sum_univ_two]
    have h2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 2⁻¹ := by
      rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
    have hstar2 : star (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by simp
    have hB_unit : (hadamardDiagPhase (star ω))ᴴ * hadamardDiagPhase (star ω) = 1 := by
      rw [← hadamardN_mul_diag_mul_hadamardN]
      have hdiag_unit :
          (Matrix.diagonal fun x : Fin 1 → Bool => if x 0 then star ω else 1)ᴴ *
            (Matrix.diagonal fun x : Fin 1 → Bool => if x 0 then star ω else 1) = 1 := by
        ext y x
        rw [Matrix.mul_apply]
        simp only [conjTranspose_apply, Matrix.diagonal_apply, Matrix.one_apply]
        rw [Finset.sum_eq_single y (fun w _ hw => by
          simp only [hw, ↓reduceIte, star_zero, zero_mul]) (by simp)]
        by_cases hyx : y = x
        · subst hyx
          cases y 0
          · simp
          · simp only [↓reduceIte, star_star]
            rw [mul_comm, hω]
        · simp [hyx]
      simp only [conjTranspose_mul, (hadamardN_isHermitian 1).eq, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (hadamardN 1) (hadamardN 1), hadamardN_mul_self 1, Matrix.one_mul,
        ← Matrix.mul_assoc _ (Matrix.diagonal _), hdiag_unit, Matrix.one_mul, hadamardN_mul_self 1]
    simp only [conjTranspose_smul, conjTranspose_mul, pauliX1_isHermitian.eq, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, hstar2, h2]
    have hX :
        (hadamardDiagPhase (star ω))ᴴ * pauliX1 * (pauliX1 * hadamardDiagPhase (star ω)) = 1 := by
      rw [Matrix.mul_assoc _ pauliX1, ← Matrix.mul_assoc pauliX1 pauliX1, pauliX1_mul_self,
        Matrix.one_mul, hB_unit]
    rw [hB_unit, hX, ← add_smul]
    norm_num

/-- `hadamardDiagPhaseChannel ω hω` implements `hadamardDiagPhase ω` with $\eta = 1$. -/
theorem isPQCOp_hadamardDiagPhaseChannel (ω : ℂ) (hω : star ω * ω = 1) :
    IsPQCOp (hadamardDiagPhaseChannel ω hω) (hadamardDiagPhase ω) 1 := by
  refine isPQCOp_iff.mpr ⟨pureState (ket 0), pureState_ket_zero_fixes_zero 1, by norm_num, ?_⟩
  ext ⟨a, b⟩ ⟨c, d⟩
  rw [BlockDiagChannel.kroneckerOp_eq_sum, Matrix.smul_apply, pqcTargetOp_proj0_apply,
    hadamardDiagPhase_apply]
  change (∑ i : Fin 2,
    (hadamardDiagPhaseChannel ω hω).K i ⊗ₖ entryConj ((hadamardDiagPhaseChannel ω hω).L i))
      (a, b) (c, d) = _
  rw [Fin.sum_univ_two]
  have h2 : ((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹ = 2⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hfac (z : ℂ) :
      ((Real.sqrt 2 : ℂ))⁻¹ * (((Real.sqrt 2 : ℂ))⁻¹ * z) = 2⁻¹ * z := by
    rw [← mul_assoc, h2]
  have hentryB : entryConj (hadamardDiagPhase (star ω)) = hadamardDiagPhase ω := by
    ext u v
    simp only [entryConj_apply, hadamardDiagPhase_apply]
    split_ifs <;> simp
  have hentryXB : entryConj (pauliX1 * hadamardDiagPhase (star ω)) =
      pauliX1 * hadamardDiagPhase ω := by
    rw [entryConj_mul, entryConj_pauliX1, hentryB]
  have hXB_apply (u v : Fin 1 → Bool) :
      (pauliX1 * hadamardDiagPhase ω) u v =
        if u 0 = !v 0 then (1 + ω) / 2 else (1 - ω) / 2 := by
    rw [Matrix.mul_apply, fin1_sum_eq]
    simp only [pauliX1_apply, hadamardDiagPhase_apply]
    cases hu : u 0 <;> cases hv : v 0 <;> simp
  have h1iff (u v : Fin 1 → Bool) : (u = v) ↔ (u 0 = v 0) := by
    constructor
    · intro h; rw [h]
    · intro h; funext i; fin_cases i; exact h
  have hstar2 : star (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by simp
  simp only [hadamardDiagPhaseChannel, Matrix.add_apply, kroneckerMap_apply, entryConj_smul,
    hentryB, hentryXB, Matrix.smul_apply, smul_eq_mul, hstar2,
    Matrix.one_apply, pauliX1_apply, hadamardDiagPhase_apply, hXB_apply, h1iff a c, pow_one]
  push_cast
  have hadd0 (u v : Fin 1 → Bool) : (u + v) 0 = (u 0 ^^ v 0) := rfl
  rw [hadd0 b a, hadd0 d c]
  cases ha : a 0 <;> cases hb : b 0 <;> cases hc : c 0 <;> cases hd : d 0 <;>
    simp only [Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, mul_zero, zero_mul, mul_one, one_mul,
      add_zero, zero_add, hfac]

/-- Optimal $\eta = 1$ channel for $H S_g H$ (sharp conjugate repair of `main.tex:330-346`). -/
noncomputable def hSHChannel : BlockDiagChannel (Fin 1 → Bool) :=
  hadamardDiagPhaseChannel Complex.I (by simp)

/-- Optimal $\eta = 1$ channel for $H T H$ (sharp conjugate repair of `main.tex:351-367`). -/
noncomputable def hTHChannel : BlockDiagChannel (Fin 1 → Bool) :=
  hadamardDiagPhaseChannel (Complex.exp (Complex.I * (Real.pi / 4))) (by
    rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, map_div₀,
      Complex.conj_ofReal, map_ofNat, ← Complex.exp_add]
    have h0 : -(Complex.I * ((Real.pi : ℂ) / 4)) + Complex.I * ((Real.pi : ℂ) / 4) = 0 := by ring
    simp [neg_mul])

theorem hSHChannel_numKraus : hSHChannel.numKraus = 2 := by rfl

theorem hTHChannel_numKraus : hTHChannel.numKraus = 2 := by rfl

theorem isPQCOp_hSHChannel : IsPQCOp hSHChannel hSH 1 := by
  rw [hSH_eq_hadamardDiagPhase]
  exact isPQCOp_hadamardDiagPhaseChannel Complex.I (by simp)

theorem isPQCOp_hTHChannel : IsPQCOp hTHChannel hTH 1 := by
  rw [hTH_eq_hadamardDiagPhase]
  exact isPQCOp_hadamardDiagPhaseChannel _ _

/-- Optimality of $\eta = 1$ for $H S_g H$ (`main.tex:227, 347`). -/
theorem eta_le_one_hSH {C : BlockDiagChannel (Fin 1 → Bool)} {η : ℝ} (hC : IsPQCOp C hSH η) :
    η ≤ 1 := by
  have hψ : plusState 1 ≠ 0 := fun h0 => by have := norm_plusState 1; simp [h0] at this
  refine eta_le_one_of_preserves_hadamardL1 hC hψ ?_
  rw [hadamardL1Norm_eq_sum, hadamardL1Norm_eq_sum]
  have hvec : hadamardN 1 *ᵥ (hSH *ᵥ (plusState 1).ofLp) =
      (gateS : Matrix _ _ ℂ) *ᵥ (ket (0 : Fin 1 → Bool)).ofLp := by
    rw [hSH, mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hadamardN_mul_self,
      Matrix.one_mul, ← mulVec_mulVec, hadamardN_mulVec_plusState]
  rw [hvec, hadamardN_mulVec_plusState]
  refine Finset.sum_congr rfl fun α _ => ?_
  simp only [mulVec, dotProduct, gateS_apply, ket_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  by_cases hα : α = 0
  · subst hα; simp
  · simp [hα]

/-- Optimality of $\eta = 1$ for $H T H$ (`main.tex:227, 368`). -/
theorem eta_le_one_hTH {C : BlockDiagChannel (Fin 1 → Bool)} {η : ℝ} (hC : IsPQCOp C hTH η) :
    η ≤ 1 := by
  have hψ : plusState 1 ≠ 0 := fun h0 => by have := norm_plusState 1; simp [h0] at this
  refine eta_le_one_of_preserves_hadamardL1 hC hψ ?_
  rw [hadamardL1Norm_eq_sum, hadamardL1Norm_eq_sum]
  have hvec : hadamardN 1 *ᵥ (hTH *ᵥ (plusState 1).ofLp) =
      (gateT : Matrix _ _ ℂ) *ᵥ (ket (0 : Fin 1 → Bool)).ofLp := by
    rw [hTH, mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hadamardN_mul_self,
      Matrix.one_mul, ← mulVec_mulVec, hadamardN_mulVec_plusState]
  rw [hvec, hadamardN_mulVec_plusState]
  refine Finset.sum_congr rfl fun α _ => ?_
  simp only [mulVec, dotProduct, Gate.phaseT_apply, ket_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  by_cases hα : α = 0
  · subst hα; simp
  · have hα0 : α 0 ≠ false := fun h => hα (funext fun i => by fin_cases i; exact h)
    simp [hα, hα0]

/-- Formalization note (`main.tex:330-346`): the literal Kraus operators written in Eq. (330)
for $H S_g H$ (without conjugating $L_i$) implement $H S_g^\dagger H$ rather than $H S_g H$. -/
theorem paperHSHChannel_implements_adjoint :
    let paperC : BlockDiagChannel (Fin 1 → Bool) :=
      hadamardDiagPhaseChannel (-Complex.I) (by simp)
    IsPQCOp paperC (hadamardDiagPhase (-Complex.I)) 1 ∧
      ¬ IsPQCOp paperC hSH 1 := by
  intro paperC
  refine ⟨isPQCOp_hadamardDiagPhaseChannel (-Complex.I) (by simp), fun hbad => ?_⟩
  have h1 := (isPQCOp_hadamardDiagPhaseChannel (-Complex.I) (by simp)).sum_kraus_pauliEncode
    (ket (0 : Fin 1 → Bool))
  have h2 := hbad.sum_kraus_pauliEncode (ket (0 : Fin 1 → Bool))
  have heq : pauliEncode (WithLp.toLp 2 (hadamardDiagPhase (-Complex.I) *ᵥ (ket 0).ofLp)) =
      pauliEncode (WithLp.toLp 2 (hSH *ᵥ (ket 0).ofLp)) := by
    simpa only [Complex.ofReal_one, one_smul] using h1.symm.trans h2
  have hv := congrArg (fun v : Qubits 1 => (v.ofLp 0).im) (pauliEncode_injective heq)
  rw [hSH_eq_hadamardDiagPhase] at hv
  simp only [mulVec, dotProduct, hadamardDiagPhase_apply, ket_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hv
  norm_num at hv

/-- Formalization note (`main.tex:351-367`): the literal Kraus operators written in Eq. (351)
for $H T H$ (without conjugating $L_i$) implement $H T^\dagger H$ rather than $H T H$. -/
theorem paperHTHChannel_implements_adjoint :
    let ωT : ℂ := Complex.exp (Complex.I * (Real.pi / 4))
    let paperC : BlockDiagChannel (Fin 1 → Bool) :=
      hadamardDiagPhaseChannel (star ωT) (by
        rw [star_star, Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, map_div₀,
          Complex.conj_ofReal, map_ofNat, ← Complex.exp_add]
        simp [neg_mul])
    IsPQCOp paperC (hadamardDiagPhase (star ωT)) 1 ∧
      ¬ IsPQCOp paperC hTH 1 := by
  intro ωT paperC
  have hωT : star (star ωT) * star ωT = 1 := by
    rw [star_star, Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, map_div₀,
      Complex.conj_ofReal, map_ofNat, ← Complex.exp_add]
    simp [neg_mul]
  refine ⟨isPQCOp_hadamardDiagPhaseChannel (star ωT) hωT, fun hbad => ?_⟩
  have h1 := (isPQCOp_hadamardDiagPhaseChannel (star ωT) hωT).sum_kraus_pauliEncode
    (ket (0 : Fin 1 → Bool))
  have h2 := hbad.sum_kraus_pauliEncode (ket (0 : Fin 1 → Bool))
  have heq : pauliEncode (WithLp.toLp 2 (hadamardDiagPhase (star ωT) *ᵥ (ket 0).ofLp)) =
      pauliEncode (WithLp.toLp 2 (hTH *ᵥ (ket 0).ofLp)) := by
    simpa only [Complex.ofReal_one, one_smul] using h1.symm.trans h2
  have hv := congrArg (fun v : Qubits 1 => (v.ofLp 0).im) (pauliEncode_injective heq)
  rw [hTH_eq_hadamardDiagPhase] at hv
  simp only [mulVec, dotProduct, hadamardDiagPhase_apply, ket_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hv
  have him : ωT.im = Real.sin (Real.pi / 4) := by
    dsimp only [ωT]
    rw [mul_comm, show ((Real.pi : ℂ) / 4) = ((Real.pi / 4 : ℝ) : ℂ) by push_cast; rfl,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp
  have hsin_pos : 0 < Real.sin (Real.pi / 4) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  simp only [Complex.div_ofNat_im, Complex.add_im, Complex.one_im, Complex.star_def,
    Complex.conj_im, zero_add] at hv
  linarith

/-! ### Appendix A1: $(H \otimes H)\,\mathrm{CNOT}\,(H \otimes H)$ channel (`main.tex:370-406`) -/

/-- Tensor product of two single-qubit matrices on `Fin 2 → Bool` via `finTwoArrowEquiv Bool`. -/
noncomputable def twoQubitTensor (A B : Matrix Bool Bool ℂ) :
    Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ :=
  (A ⊗ₖ B).submatrix (finTwoArrowEquiv Bool) (finTwoArrowEquiv Bool)

theorem twoQubitTensor_apply (A B : Matrix Bool Bool ℂ) (y x : Fin 2 → Bool) :
    twoQubitTensor A B y x = A (y 0) (x 0) * B (y 1) (x 1) := by
  rfl

theorem twoQubitTensor_mul (A₁ B₁ A₂ B₂ : Matrix Bool Bool ℂ) :
    twoQubitTensor A₁ B₁ * twoQubitTensor A₂ B₂ = twoQubitTensor (A₁ * A₂) (B₁ * B₂) := by
  rw [twoQubitTensor, twoQubitTensor, twoQubitTensor, submatrix_mul_equiv, ← mul_kronecker_mul]

theorem twoQubitTensor_conjTranspose (A B : Matrix Bool Bool ℂ) :
    (twoQubitTensor A B)ᴴ = twoQubitTensor Aᴴ Bᴴ := by
  rw [twoQubitTensor, twoQubitTensor, conjTranspose_submatrix, conjTranspose_kronecker]

theorem entryConj_twoQubitTensor (A B : Matrix Bool Bool ℂ) :
    entryConj (twoQubitTensor A B) = twoQubitTensor (entryConj A) (entryConj B) := by
  ext y x
  simp [entryConj_apply, twoQubitTensor_apply]

/-- Projector $|+\rangle\langle +| = \frac{1}{2}(I + X)$ on `Bool`. -/
noncomputable def projPlus : Matrix Bool Bool ℂ :=
  (2⁻¹ : ℂ) • ((1 : Matrix Bool Bool ℂ) + pauliX)

/-- Projector $|-\rangle\langle -| = \frac{1}{2}(I - X)$ on `Bool`. -/
noncomputable def projMinus : Matrix Bool Bool ℂ :=
  (2⁻¹ : ℂ) • ((1 : Matrix Bool Bool ℂ) - pauliX)

private theorem projPlus_isHermitian : projPlus.IsHermitian := by
  ext a b; cases a <;> cases b <;> simp [projPlus, conjTranspose_apply]

private theorem projMinus_isHermitian : projMinus.IsHermitian := by
  ext a b; cases a <;> cases b <;> simp [projMinus, conjTranspose_apply]

private theorem projPlus_mul_self : projPlus * projPlus = projPlus := by
  ext a b; cases a <;> cases b <;> simp [projPlus, Matrix.mul_apply] <;> norm_num

private theorem projMinus_mul_self : projMinus * projMinus = projMinus := by
  ext a b; cases a <;> cases b <;> simp [projMinus, Matrix.mul_apply] <;> norm_num

private theorem entryConj_projPlus : entryConj projPlus = projPlus := by
  ext a b; cases a <;> cases b <;> simp [entryConj_apply, projPlus]

private theorem entryConj_projMinus : entryConj projMinus = projMinus := by
  ext a b; cases a <;> cases b <;> simp [entryConj_apply, projMinus]

/-- Optimal 4-Kraus-operator channel implementing $(H \otimes H)\,\mathrm{CNOT}\,(H \otimes H)$
with $F_0 = |00\rangle\langle 00|$ and $\eta = 1$ (sharp repair of `main.tex:377-405`):
$K_0 = L_0 = \frac{1}{\sqrt{2}}(|+\rangle\langle +| \otimes I)$,
$K_1 = L_1 = \frac{1}{\sqrt{2}}(|+\rangle\langle +| \otimes X)$,
$K_2 = L_2 = \frac{1}{\sqrt{2}}(|-\rangle\langle -| \otimes Z)$,
$K_3 = L_3 = \frac{1}{\sqrt{2}}(|-\rangle\langle -| \otimes Y)$. -/
noncomputable def hCnotHChannel : BlockDiagChannel (Fin 2 → Bool) where
  numKraus := 4
  K := fun
    | ⟨0, _⟩ => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • twoQubitTensor projPlus 1
    | ⟨1, _⟩ => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • twoQubitTensor projPlus pauliX
    | ⟨2, _⟩ => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • twoQubitTensor projMinus pauliZ
    | ⟨3, _⟩ => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • twoQubitTensor projMinus pauliY
  L := fun
    | ⟨0, _⟩ => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • twoQubitTensor projPlus 1
    | ⟨1, _⟩ => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • twoQubitTensor projPlus pauliX
    | ⟨2, _⟩ => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • twoQubitTensor projMinus pauliZ
    | ⟨3, _⟩ => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • twoQubitTensor projMinus pauliY
  sum_K_mul := by
    rw [Fin.sum_univ_four]
    have h2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 2⁻¹ := by
      rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
    simp only [conjTranspose_smul, twoQubitTensor_conjTranspose, projPlus_isHermitian.eq,
      projMinus_isHermitian.eq, conjTranspose_one, pauliX_isHermitian.eq, pauliZ_isHermitian.eq,
      pauliY_isHermitian.eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, twoQubitTensor_mul,
      projPlus_mul_self, projMinus_mul_self, Matrix.mul_one, pauliX_mul_self, pauliZ_mul_self,
      pauliY_mul_self, Complex.star_def, Complex.conj_ofReal, h2]
    ext y x
    have hiff : (y = x) ↔ (y 0 = x 0 ∧ y 1 = x 1) := by
      constructor
      · intro h; rw [h]; exact ⟨rfl, rfl⟩
      · rintro ⟨h0, h1⟩; funext i; fin_cases i <;> assumption
    simp only [Matrix.add_apply, Matrix.smul_apply, twoQubitTensor_apply, Matrix.one_apply,
      smul_eq_mul, hiff]
    cases hy0 : y 0 <;> cases hy1 : y 1 <;> cases hx0 : x 0 <;> cases hx1 : x 1 <;>
      simp [projPlus, projMinus] <;> norm_num
  sum_L_mul := by
    rw [Fin.sum_univ_four]
    have h2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 2⁻¹ := by
      rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
    simp only [conjTranspose_smul, twoQubitTensor_conjTranspose, projPlus_isHermitian.eq,
      projMinus_isHermitian.eq, conjTranspose_one, pauliX_isHermitian.eq, pauliZ_isHermitian.eq,
      pauliY_isHermitian.eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, twoQubitTensor_mul,
      projPlus_mul_self, projMinus_mul_self, Matrix.mul_one, pauliX_mul_self, pauliZ_mul_self,
      pauliY_mul_self, Complex.star_def, Complex.conj_ofReal, h2]
    ext y x
    have hiff : (y = x) ↔ (y 0 = x 0 ∧ y 1 = x 1) := by
      constructor
      · intro h; rw [h]; exact ⟨rfl, rfl⟩
      · rintro ⟨h0, h1⟩; funext i; fin_cases i <;> assumption
    simp only [Matrix.add_apply, Matrix.smul_apply, twoQubitTensor_apply, Matrix.one_apply,
      smul_eq_mul, hiff]
    cases hy0 : y 0 <;> cases hy1 : y 1 <;> cases hx0 : x 0 <;> cases hx1 : x 1 <;>
      simp [projPlus, projMinus] <;> norm_num

theorem hCnotHChannel_numKraus : hCnotHChannel.numKraus = 4 := by rfl

/-- `hCnotHChannel` implements $(H \otimes H)\,\mathrm{CNOT}\,(H \otimes H)$ with $\eta = 1$. -/
theorem isPQCOp_hCnotHChannel : IsPQCOp hCnotHChannel hCnotH 1 := by
  refine isPQCOp_iff.mpr ⟨pureState (ket 0), pureState_ket_zero_fixes_zero 2, by norm_num, ?_⟩
  ext ⟨a, b⟩ ⟨c, d⟩
  rw [BlockDiagChannel.kroneckerOp_eq_sum, Matrix.smul_apply, pqcTargetOp_proj0_apply, hCnotH_apply]
  change (∑ i : Fin 4, hCnotHChannel.K i ⊗ₖ entryConj (hCnotHChannel.L i)) (a, b) (c, d) = _
  rw [Fin.sum_univ_four]
  have h2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 2⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hwire0_plus (u v w z : Bool) : projPlus u w * projPlus v z = 4⁻¹ := by
    cases u <;> cases v <;> cases w <;> cases z <;> simp [projPlus] <;> norm_num
  have hwire0_minus (u v w z : Bool) :
      projMinus u w * projMinus v z =
        if (v ^^ u) = (z ^^ w) then (4⁻¹ : ℂ) else -(4⁻¹ : ℂ) := by
    cases u <;> cases v <;> cases w <;> cases z <;> simp [projMinus] <;> norm_num
  have hwire1_IX (u v w z : Bool) :
      (1 : Matrix Bool Bool ℂ) u w * (1 : Matrix Bool Bool ℂ) v z + pauliX u w * pauliX v z =
        if (v ^^ u) = (z ^^ w) then 1 else 0 := by
    cases u <;> cases v <;> cases w <;> cases z <;> simp
  have hwire1_ZY (u v w z : Bool) :
      pauliZ u w * pauliZ v z - pauliY u w * pauliY v z =
        if (v ^^ u) = (z ^^ w) then (if v ^^ u then -1 else 1) else 0 := by
    cases u <;> cases v <;> cases w <;> cases z <;> simp
  simp only [hCnotHChannel, Matrix.add_apply, kroneckerMap_apply, entryConj_smul,
    entryConj_twoQubitTensor, entryConj_projPlus, entryConj_projMinus, entryConj_one,
    entryConj_pauliX, entryConj_pauliZ, entryConj_pauliY, Matrix.smul_apply, smul_eq_mul,
    Complex.star_def, Complex.conj_ofReal, twoQubitTensor_apply, Matrix.neg_apply]
  have hcomb :
      ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (projPlus (a 0) (c 0) * (1 : Matrix Bool Bool ℂ) (a 1) (c 1)) *
          ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
            (projPlus (b 0) (d 0) * (1 : Matrix Bool Bool ℂ) (b 1) (d 1))) +
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (projPlus (a 0) (c 0) * pauliX (a 1) (c 1)) *
          ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (projPlus (b 0) (d 0) * pauliX (b 1) (d 1))) +
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (projMinus (a 0) (c 0) * pauliZ (a 1) (c 1)) *
          ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (projMinus (b 0) (d 0) * pauliZ (b 1) (d 1))) +
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (projMinus (a 0) (c 0) * pauliY (a 1) (c 1)) *
          ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (projMinus (b 0) (d 0) * -pauliY (b 1) (d 1)))) =
      2⁻¹ * (projPlus (a 0) (c 0) * projPlus (b 0) (d 0) *
          ((1 : Matrix Bool Bool ℂ) (a 1) (c 1) * (1 : Matrix Bool Bool ℂ) (b 1) (d 1) +
            pauliX (a 1) (c 1) * pauliX (b 1) (d 1)) +
        projMinus (a 0) (c 0) * projMinus (b 0) (d 0) *
          (pauliZ (a 1) (c 1) * pauliZ (b 1) (d 1) -
            pauliY (a 1) (c 1) * pauliY (b 1) (d 1))) := by
    rw [← h2]; ring
  rw [hcomb, hwire0_plus, hwire0_minus, hwire1_IX, hwire1_ZY]
  have hadd0 (u v : Fin 2 → Bool) : (u + v) 0 = (u 0 ^^ v 0) := rfl
  have hadd1 (u v : Fin 2 → Bool) : (u + v) 1 = (u 1 ^^ v 1) := rfl
  rw [hadd0 b a, hadd0 d c, hadd1 b a, hadd1 d c]
  push_cast
  by_cases h1 : (b 1 ^^ a 1) = (d 1 ^^ c 1)
  · rw [h1]
    cases hb0 : (b 0 ^^ a 0) <;> cases hd0 : (d 0 ^^ c 0) <;> cases hd1 : (d 1 ^^ c 1) <;>
      simp <;> norm_num
  · simp [h1]

/-- Optimality of $\eta = 1$ for $(H \otimes H)\,\mathrm{CNOT}\,(H \otimes H)$
(`main.tex:227, 406`). -/
theorem eta_le_one_hCnotH {C : BlockDiagChannel (Fin 2 → Bool)} {η : ℝ}
    (hC : IsPQCOp C hCnotH η) : η ≤ 1 := by
  have hψ : plusState 2 ≠ 0 := fun h0 => by have := norm_plusState 2; simp [h0] at this
  refine eta_le_one_of_preserves_hadamardL1 hC hψ ?_
  rw [hadamardL1Norm_eq_sum, hadamardL1Norm_eq_sum]
  have hvec : hadamardN 2 *ᵥ (hCnotH *ᵥ (plusState 2).ofLp) =
      (gateCNOT : Matrix _ _ ℂ) *ᵥ (ket (0 : Fin 2 → Bool)).ofLp := by
    rw [hCnotH, mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hadamardN_mul_self,
      Matrix.one_mul, ← mulVec_mulVec, hadamardN_mulVec_plusState]
  rw [hvec, hadamardN_mulVec_plusState]
  refine Finset.sum_congr rfl fun α _ => ?_
  simp only [mulVec, dotProduct, Gate.cnot_apply, ket_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have hupd : Function.update (0 : Fin 2 → Bool) 1 ((0 : Fin 2 → Bool) 1 ^^ (0 : Fin 2 → Bool) 0) =
      (0 : Fin 2 → Bool) := by
    funext i; fin_cases i <;> rfl
  rw [hupd]

/-- Formalization note (`main.tex:377-405`): the 8 Kraus operators written literally in Appendix A1
for $(H \otimes H)\,\mathrm{CNOT}\,(H \otimes H)$ annihilate $I \otimes I$ (and $I \otimes X$),
so they cannot implement $(H \otimes H)\,\mathrm{CNOT}\,(H \otimes H)$ for any $\eta > 0$. -/
theorem paperHCnotHChannel_annihilates_identity :
    let s : ℂ := (((2 * Real.sqrt 2)⁻¹ : ℝ) : ℂ)
    let K : Fin 8 → Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ := fun
      | ⟨0, _⟩ => s • twoQubitTensor 1 1
      | ⟨1, _⟩ => s • twoQubitTensor 1 pauliX
      | ⟨2, _⟩ => s • twoQubitTensor pauliZ 1
      | ⟨3, _⟩ => s • twoQubitTensor pauliZ pauliX
      | ⟨4, _⟩ => s • twoQubitTensor pauliX 1
      | ⟨5, _⟩ => s • twoQubitTensor pauliX pauliX
      | ⟨6, _⟩ => s • twoQubitTensor pauliY 1
      | ⟨7, _⟩ => s • twoQubitTensor pauliY pauliX
    let L : Fin 8 → Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ := fun
      | ⟨0, _⟩ => s • twoQubitTensor 1 1
      | ⟨1, _⟩ => s • twoQubitTensor 1 pauliX
      | ⟨2, _⟩ => s • twoQubitTensor pauliX 1
      | ⟨3, _⟩ => s • twoQubitTensor pauliX pauliX
      | ⟨4, _⟩ => s • twoQubitTensor pauliZ 1
      | ⟨5, _⟩ => s • twoQubitTensor pauliZ pauliX
      | ⟨6, _⟩ => s • twoQubitTensor (-pauliY) 1
      | ⟨7, _⟩ => s • twoQubitTensor (-pauliY) pauliX
    ∑ i : Fin 8, K i * (1 : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) * (L i)ᴴ = 0 := by
  intro s K L
  rw [Fin.sum_univ_eight]
  simp only [K, L, Matrix.mul_one, conjTranspose_smul, twoQubitTensor_conjTranspose,
    conjTranspose_one, conjTranspose_neg, pauliX_isHermitian.eq, pauliY_isHermitian.eq,
    pauliZ_isHermitian.eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, twoQubitTensor_mul,
    Matrix.mul_one, pauliX_mul_self]
  ext y x
  simp only [Matrix.add_apply, Matrix.smul_apply, twoQubitTensor_apply, Matrix.zero_apply,
    Matrix.mul_apply, Matrix.neg_apply, Matrix.one_apply, smul_eq_mul]
  cases hy0 : y 0 <;> cases hy1 : y 1 <;> cases hx0 : x 0 <;> cases hx1 : x 1 <;>
    simp

end Papers.arxiv_2412_03109
