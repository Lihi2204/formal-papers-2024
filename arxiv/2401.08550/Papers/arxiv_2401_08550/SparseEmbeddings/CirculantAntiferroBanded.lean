module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaqi Leng, Joseph Li, Yuxiang Peng, Xiaodi
   Wu, "Expanding Hardware-Efficiently Manipulable Hilbert Space via Hamiltonian Embedding",
   arXiv:2401.08550 (v1), https://arxiv.org/abs/2401.08550, DOI:
   https://doi.org/10.22331/q-2025-09-11-1857. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_08550.SparseEmbeddings.CirculantBanded

import PaperLib.InformationTheory.QuantumCode.PauliStabilizer

/-!
# General Banded Circulant Antiferromagnetic Embedding

Generalizes the `m`-qubit circulant antiferromagnetic embedding from cycle adjacency matrices to
arbitrary `2m × 2m` Hermitian banded circulant matrices `A` of bandwidth `d` (`main.tex:379`,
`tab:sparse-embedding`, `appendix.tex:498`).

## Main declarations

- `Papers.«arxiv-2401.08550».circAntiferroBandedQ`, `circAntiferroBandedQ_apply_shift`,
  `isHermitian_circAntiferroBandedQ`.
- `Papers.«arxiv-2401.08550».hasMaxPauliWeight_circAntiferroBandedQ_real`,
  `hasMaxPauliWeight_circAntiferroBandedQ`, `hasMaxPauliWeight_circAntiferroBanded_ham`.
- `Papers.«arxiv-2401.08550».circAntiferroBandedQ_compress_eq`,
  `circAntiferroBandedQ_cycleGraph_eq`, `circAntiferroBandedQ_diag_eq`.

## Source correspondence

Corresponds to `arXiv:2401.08550v1`:
- `main.tex:379, 399` (`\label{tab:sparse-embedding}`) and `appendix.tex:498`: banded circulant
  antiferromagnetic embeddings for real symmetric matrices (`HasMaxPauliWeight d`) and complex
  Hermitian extensions (`HasMaxPauliWeight (d + 1)`).

## Formalization notes

None (extends the repaired cycle-graph circulant antiferromagnetic embedding).
-/

public section

namespace Papers.arxiv_2401_08550

open scoped Matrix Kronecker Matrix.Norms.L2Operator

noncomputable section

/-! ### 1. Circulant Antiferromagnetic Banded Embedding (`main.tex:379`, `tab:sparse-embedding`) -/

/-- General banded-circulant antiferromagnetic embedding operator `Q_A` on `m` qubits for a
`2m × 2m` Hermitian circulant matrix `A` of bandwidth `d` (`main.tex:379`, `tab:sparse-embedding`).
-/
def circAntiferroBandedQ {m : ℕ} (d : ℕ) (A : TargetOp (Fin (2 * m))) : QubitOp m :=
  if h : 1 ≤ m then
    ((A ⟨0, by omega⟩ ⟨0, by omega⟩).re : ℂ) • (1 : QubitOp m) +
      (∑ r ∈ Finset.Icc 1 (min d (m - 1)), ∑ j : Fin m,
        let j2 : Fin (2 * m) := ⟨j.1, by omega⟩
        let k2 : Fin (2 * m) := circShiftIdx m j r
        let a := circUnaryDiffVec m j r
        let p : Fin m := ⟨(j.1 + r) % m, Nat.mod_lt _ h⟩
        let b : QubitBasis m := Pi.single j 1 + Pi.single p 1
        let sgn : ℝ := (-1 : ℝ) ^ (circAntiferroCode m k2 j + circAntiferroCode m k2 p).val
        ((A j2 k2).re : ℂ) • Matrix.pauliHermOp a 0 +
          (if (A j2 k2).im = 0 then (0 : QubitOp m)
           else ((sgn * (A j2 k2).im : ℝ) : ℂ) • Matrix.pauliHermOp a b)) +
      (if hm : m ≤ d then
        ((A ⟨0, by omega⟩ ⟨m, by omega⟩).re : ℂ) • Matrix.pauliHermOp (fun _ ↦ 1) 0
      else 0)
  else 0

theorem circAntiferroBandedQ_def {m : ℕ} (d : ℕ) (A : TargetOp (Fin (2 * m))) :
    circAntiferroBandedQ d A = if h : 1 ≤ m then
      ((A ⟨0, by omega⟩ ⟨0, by omega⟩).re : ℂ) • (1 : QubitOp m) +
        (∑ r ∈ Finset.Icc 1 (min d (m - 1)), ∑ j : Fin m,
          let j2 : Fin (2 * m) := ⟨j.1, by omega⟩
          let k2 : Fin (2 * m) := circShiftIdx m j r
          let a := circUnaryDiffVec m j r
          let p : Fin m := ⟨(j.1 + r) % m, Nat.mod_lt _ h⟩
          let b : QubitBasis m := Pi.single j 1 + Pi.single p 1
          let sgn : ℝ :=
            (-1 : ℝ) ^ (circAntiferroCode m k2 j + circAntiferroCode m k2 p).val
          ((A j2 k2).re : ℂ) • Matrix.pauliHermOp a 0 +
            (if (A j2 k2).im = 0 then (0 : QubitOp m)
             else ((sgn * (A j2 k2).im : ℝ) : ℂ) • Matrix.pauliHermOp a b)) +
        (if hm : m ≤ d then
          ((A ⟨0, by omega⟩ ⟨m, by omega⟩).re : ℂ) • Matrix.pauliHermOp (fun _ ↦ 1) 0
        else 0)
    else 0 := by
  unfold circAntiferroBandedQ; rfl

private lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 :=
  match x with | ⟨0, _⟩ => Or.inl rfl | ⟨1, _⟩ => Or.inr rfl

private lemma circAntiferroMask_add_self (m : ℕ) :
    circAntiferroMask m + circAntiferroMask m = 0 := by
  ext i; simp only [Pi.add_apply, Pi.zero_apply, circAntiferroMask_apply]
  split_ifs <;> decide

private lemma neg_one_pow_zmod2_mul (x y : ZMod 2) :
    (-1 : ℂ) ^ x.val * (-1 : ℂ) ^ y.val = (-1 : ℂ) ^ (x + y).val := by
  have h11 : (1 + 1 : ZMod 2) = 0 := by decide
  rcases zmod2_cases x with rfl | rfl <;> rcases zmod2_cases y with rfl | rfl
  · norm_num [show (0 : ZMod 2).val = 0 by rfl]
  · norm_num [show (0 : ZMod 2).val = 0 by rfl, show (1 : ZMod 2).val = 1 by rfl]
  · norm_num [show (0 : ZMod 2).val = 0 by rfl, show (1 : ZMod 2).val = 1 by rfl]
  · rw [h11]
    norm_num [show (0 : ZMod 2).val = 0 by rfl, show (1 : ZMod 2).val = 1 by rfl]

/-- Gauge equivalence between `circAntiferroBandedQ d A` and `circUnaryBandedQ d A`:
`circAntiferroBandedQ d A σ τ = circUnaryBandedQ d A (σ + mask) (τ + mask)`. -/
theorem circAntiferroBandedQ_apply_shift {m d : ℕ} (A : TargetOp (Fin (2 * m)))
    (σ τ : QubitBasis m) :
    circAntiferroBandedQ d A σ τ =
      circUnaryBandedQ d A (σ + circAntiferroMask m) (τ + circAntiferroMask m) := by
  by_cases hm : 1 ≤ m
  · rw [circAntiferroBandedQ_def, circUnaryBandedQ_def]
    simp only [hm, ↓reduceDIte, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    have hshift_eq : ∀ a : QubitBasis m,
        (σ = τ + a) ↔ (σ + circAntiferroMask m = τ + circAntiferroMask m + a) := fun a ↦ by
      constructor
      · intro h; subst h; abel
      · intro h
        have h1 := congrArg (· + circAntiferroMask m) h
        have h2 : τ + circAntiferroMask m + a + circAntiferroMask m =
            τ + a + (circAntiferroMask m + circAntiferroMask m) := by abel
        rw [add_assoc, circAntiferroMask_add_self, add_zero, h2, circAntiferroMask_add_self,
          add_zero] at h1
        exact h1
    have hX_shift : ∀ a : QubitBasis m, Matrix.pauliHermOp a 0 σ τ =
        Matrix.pauliHermOp a 0 (σ + circAntiferroMask m) (τ + circAntiferroMask m) := fun a ↦ by
      simp only [Matrix.pauliHermOp_eq_smul_pauliOp, Matrix.smul_apply, Matrix.pauliOp_apply,
        Pi.zero_apply, mul_zero, ZMod.val_zero, Finset.sum_const_zero, pow_zero, smul_eq_mul,
        zero_dotProduct]
      by_cases h : σ = τ + a
      · simp [h, add_right_comm]
      · simp [h, mt (hshift_eq a).mpr h]
    have h1_term : (1 : QubitOp m) σ τ =
        (1 : QubitOp m) (σ + circAntiferroMask m) (τ + circAntiferroMask m) := by
      simp only [Matrix.one_apply]
      have h0 := hshift_eq 0
      simp only [add_zero] at h0
      by_cases h : σ = τ
      · simp [h]
      · simp [h, mt h0.mpr h]
    have hhalf_term : Matrix.pauliHermOp (fun _ ↦ 1) (0 : QubitBasis m) σ τ =
        Matrix.pauliHermOp (fun _ ↦ 1) (0 : QubitBasis m)
          (σ + circAntiferroMask m) (τ + circAntiferroMask m) :=
      hX_shift (fun _ ↦ 1)
    have hoff_term : ∀ r ∈ Finset.Icc 1 (min d (m - 1)), ∀ j : Fin m,
        let j2 : Fin (2 * m) := ⟨j.1, by omega⟩
        let k2 : Fin (2 * m) := circShiftIdx m j r
        let a := circUnaryDiffVec m j r
        let p : Fin m := ⟨(j.1 + r) % m, Nat.mod_lt _ hm⟩
        let b : QubitBasis m := Pi.single j 1 + Pi.single p 1
        let sgnA : ℝ := (-1 : ℝ) ^ (circAntiferroCode m k2 j + circAntiferroCode m k2 p).val
        let sgnU : ℝ := (-1 : ℝ) ^ (circUnaryCode m k2 j + circUnaryCode m k2 p).val
        (((A j2 k2).re : ℂ) • Matrix.pauliHermOp a 0 +
          (if (A j2 k2).im = 0 then (0 : QubitOp m)
           else ((sgnA * (A j2 k2).im : ℝ) : ℂ) • Matrix.pauliHermOp a b)) σ τ =
        (((A j2 k2).re : ℂ) • Matrix.pauliHermOp a 0 +
          (if (A j2 k2).im = 0 then (0 : QubitOp m)
           else ((sgnU * (A j2 k2).im : ℝ) : ℂ) • Matrix.pauliHermOp a b))
          (σ + circAntiferroMask m) (τ + circAntiferroMask m) := by
      intro r hr j
      have hr' := Finset.mem_Icc.mp hr
      dsimp only
      set j2 : Fin (2 * m) := ⟨j.1, by omega⟩
      set k2 : Fin (2 * m) := circShiftIdx m j r
      set a : QubitBasis m := circUnaryDiffVec m j r
      set p : Fin m := ⟨(j.1 + r) % m, Nat.mod_lt _ hm⟩
      set b : QubitBasis m := Pi.single j 1 + Pi.single p 1
      have hjp : j ≠ p := fun he ↦ by
        have := congrArg Fin.val he; dsimp [p] at this
        have hm2 : r < m := by omega
        by_cases hjr : j.1 + r < m
        · rw [Nat.mod_eq_of_lt hjr] at this; omega
        · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at this; omega
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      rw [hX_shift a]
      congr 1
      split_ifs with him
      · rfl
      · simp only [Matrix.smul_apply, smul_eq_mul, Matrix.pauliHermOp_eq_smul_pauliOp,
          Matrix.pauliOp_apply]
        have hdot : ∀ τ' : QubitBasis m, b ⬝ᵥ τ' = τ' j + τ' p := fun τ' ↦ by
          rw [dotProduct, Finset.sum_eq_add j p hjp
            (fun i _ hi ↦ by simp [b, Pi.single_eq_of_ne hi.1, Pi.single_eq_of_ne hi.2])
            (fun hm' ↦ absurd (Finset.mem_univ _) hm')
            (fun hm' ↦ absurd (Finset.mem_univ _) hm')]
          simp [b, Pi.single_eq_same, Pi.single_eq_of_ne hjp, Pi.single_eq_of_ne hjp.symm]
        rw [hdot τ, hdot (τ + circAntiferroMask m)]
        by_cases hmatch : σ = τ + a
        · simp only [hmatch, add_right_comm τ a (circAntiferroMask m), ↓reduceIte]
          have hcA : circAntiferroCode m k2 j + circAntiferroCode m k2 p =
              (circUnaryCode m k2 j + circUnaryCode m k2 p) +
                (circAntiferroMask m j + circAntiferroMask m p) := by
            rw [circAntiferroCode_eq_circUnaryCode_add_mask]
            simp only [Pi.add_apply]; abel
          push_cast
          have hL : (-1 : ℂ) ^ (circAntiferroCode m k2 j + circAntiferroCode m k2 p).val *
              (-1 : ℂ) ^ (τ j + τ p).val =
              (-1 : ℂ) ^ (circUnaryCode m k2 j + circUnaryCode m k2 p).val *
              (-1 : ℂ) ^ ((τ + circAntiferroMask m) j + (τ + circAntiferroMask m) p).val := by
            rw [neg_one_pow_zmod2_mul, neg_one_pow_zmod2_mul, hcA]
            simp only [Pi.add_apply]
            congr 2; abel
          calc ((-1 : ℂ) ^ (circAntiferroCode m k2 j + circAntiferroCode m k2 p).val *
                (A j2 k2).im) *
                (Complex.I ^ (∑ i : Fin m, (a i * b i).val) * (-1 : ℂ) ^ (τ j + τ p).val)
              = (A j2 k2).im * Complex.I ^ (∑ i : Fin m, (a i * b i).val) *
                  ((-1 : ℂ) ^ (circAntiferroCode m k2 j + circAntiferroCode m k2 p).val *
                    (-1 : ℂ) ^ (τ j + τ p).val) := by ring
            _ = (A j2 k2).im * Complex.I ^ (∑ i : Fin m, (a i * b i).val) *
                  ((-1 : ℂ) ^ (circUnaryCode m k2 j + circUnaryCode m k2 p).val *
                    (-1 : ℂ) ^ ((τ + circAntiferroMask m) j +
                      (τ + circAntiferroMask m) p).val) := by rw [hL]
            _ = ((-1 : ℂ) ^ (circUnaryCode m k2 j + circUnaryCode m k2 p).val * (A j2 k2).im) *
                  (Complex.I ^ (∑ i : Fin m, (a i * b i).val) *
                    (-1 : ℂ) ^ ((τ + circAntiferroMask m) j +
                      (τ + circAntiferroMask m) p).val) := by ring
        · simp [hmatch, mt (hshift_eq a).mpr hmatch]
    rw [h1_term]
    congr 1
    · congr 1
      exact Finset.sum_congr rfl fun r hr ↦ Finset.sum_congr rfl fun j _ ↦ hoff_term r hr j
    · split_ifs <;> simp [hhalf_term]
  · rw [circAntiferroBandedQ_def, circUnaryBandedQ_def]; simp [hm]

/-! ### 2. Hermiticity, Pauli Locality, and Subspace Compression -/

/-- `circAntiferroBandedQ d A` is Hermitian for every `A`. -/
theorem isHermitian_circAntiferroBandedQ {m d : ℕ} (A : TargetOp (Fin (2 * m))) :
    (circAntiferroBandedQ d A).IsHermitian := by
  ext σ τ
  rw [Matrix.conjTranspose_apply, circAntiferroBandedQ_apply_shift,
    circAntiferroBandedQ_apply_shift]
  exact congr_fun₂ (isHermitian_circUnaryBandedQ A).eq
    (σ + circAntiferroMask m) (τ + circAntiferroMask m)

/-- Pauli-weight bound `HasMaxPauliWeight d (circAntiferroBandedQ d A)` for real symmetric
banded circulant matrices (`appendix.tex:498`, `tab:sparse-embedding`). -/
theorem hasMaxPauliWeight_circAntiferroBandedQ_real {m d : ℕ} (hm : 2 ≤ m)
    {A : TargetOp (Fin (2 * m))} (hreal : ∀ i j : Fin (2 * m), (A i j).im = 0) :
    HasMaxPauliWeight d (circAntiferroBandedQ d A) := by
  rw [circAntiferroBandedQ_def]
  simp only [show 1 ≤ m by omega, ↓reduceDIte]
  refine hasMaxPauliWeight_add (hasMaxPauliWeight_add
    (hasMaxPauliWeight_smul _ (hasMaxPauliWeight_one _))
    (hasMaxPauliWeight_sum _ _ fun r hr ↦ hasMaxPauliWeight_sum _ _ fun j _ ↦ ?_)) ?_
  · have hr' := Finset.mem_Icc.mp hr
    simp only [hreal _ _, ↓reduceIte, add_zero]
    exact hasMaxPauliWeight_smul _ (hasMaxPauliWeight_mono
      ((circUnaryDiffVec_weight_le j hr'.1 (by omega)).trans (by omega))
      (hasMaxPauliWeight_pauliHermOp _ _))
  · split_ifs with hmd
    · refine hasMaxPauliWeight_smul _
        (hasMaxPauliWeight_mono ?_ (hasMaxPauliWeight_pauliHermOp _ _))
      rw [QuantumCode.pauliSymplecticWeight_def]
      exact (Finset.card_le_univ _).trans (by simp [hmd])
    · exact hasMaxPauliWeight_zero _

/-- Pauli-weight bound `HasMaxPauliWeight (d + 1) (circAntiferroBandedQ d A)` for general
complex Hermitian banded circulant matrices. -/
theorem hasMaxPauliWeight_circAntiferroBandedQ {m d : ℕ} (hm : 2 ≤ m)
    (A : TargetOp (Fin (2 * m))) :
    HasMaxPauliWeight (d + 1) (circAntiferroBandedQ d A) := by
  rw [circAntiferroBandedQ_def]
  simp only [show 1 ≤ m by omega, ↓reduceDIte]
  refine hasMaxPauliWeight_add (hasMaxPauliWeight_add
    (hasMaxPauliWeight_smul _ (hasMaxPauliWeight_one _))
    (hasMaxPauliWeight_sum _ _ fun r hr ↦ hasMaxPauliWeight_sum _ _ fun j _ ↦ ?_)) ?_
  · have hr' := Finset.mem_Icc.mp hr
    refine hasMaxPauliWeight_add (hasMaxPauliWeight_smul _ (hasMaxPauliWeight_mono
      ((circUnaryDiffVec_weight_le j hr'.1 (by omega)).trans (by omega))
      (hasMaxPauliWeight_pauliHermOp _ _))) ?_
    split_ifs
    · exact hasMaxPauliWeight_zero _
    · exact hasMaxPauliWeight_smul _ (hasMaxPauliWeight_mono
        ((circUnaryDiffVec_term_weight_le j hr'.1 (by omega)).trans (by omega))
        (hasMaxPauliWeight_pauliHermOp _ _))
  · split_ifs with hmd
    · refine hasMaxPauliWeight_smul _
        (hasMaxPauliWeight_mono ?_ (hasMaxPauliWeight_pauliHermOp _ _))
      rw [QuantumCode.pauliSymplecticWeight_def]
      exact (Finset.card_le_univ _).trans (by simp only [Fintype.card_fin]; omega)
    · exact hasMaxPauliWeight_zero _

/-- Full embedding Hamiltonian `(g : ℂ) • circAntiferroHpen m + circAntiferroBandedQ d A` for a
real symmetric banded circulant matrix of bandwidth `d` has Pauli weight `≤ max d 2`. -/
theorem hasMaxPauliWeight_circAntiferroBanded_ham {m d : ℕ} (hm : 2 ≤ m) (g : ℝ)
    {A : TargetOp (Fin (2 * m))} (hreal : ∀ i j : Fin (2 * m), (A i j).im = 0) :
    HasMaxPauliWeight (max d 2) ((g : ℂ) • circAntiferroHpen m + circAntiferroBandedQ d A) :=
  hasMaxPauliWeight_add
    (hasMaxPauliWeight_smul g (hasMaxPauliWeight_mono (by omega)
      (hasMaxPauliWeight_circAntiferroHpen m)))
    (hasMaxPauliWeight_mono (by omega) (hasMaxPauliWeight_circAntiferroBandedQ_real hm hreal))

/-- Exact subspace compression for `circAntiferroBandedQ d A` (`m ≥ 2`) when `A` is Hermitian and
banded circulant of bandwidth `d`. -/
theorem circAntiferroBandedQ_compress_eq {m d : ℕ} (hm : 2 ≤ m) {A : TargetOp (Fin (2 * m))}
    (hA : A.IsHermitian)
    (hband : ∀ j : Fin (2 * m), d < j.1 → j.1 < 2 * m - d → A ⟨0, by omega⟩ j = 0)
    (hcirc : ∀ i j : Fin (2 * m),
      A i j = A ⟨0, by omega⟩ ⟨(j.1 + (2 * m - i.1)) % (2 * m), Nat.mod_lt _ (by omega)⟩) :
    (circAntiferroIsometry m)ᴴ * circAntiferroBandedQ d A * circAntiferroIsometry m = A := by
  ext l l'
  rw [circAntiferroIsometry_def, basisLift_conjTranspose_mul_mul, circAntiferroBandedQ_apply_shift,
    circAntiferroCode_eq_circUnaryCode_add_mask, circAntiferroCode_eq_circUnaryCode_add_mask,
    add_assoc, add_assoc, circAntiferroMask_add_self, add_zero, add_zero]
  have h := congr_fun₂ (circUnaryBandedQ_compress_eq hm hA hband hcirc) l l'
  simpa [circUnaryIsometry_def, basisLift_conjTranspose_mul_mul] using h

/-- For `d = 0` and `m ≥ 2`, `circAntiferroBandedQ 0 A` reduces to the diagonal scalar
`(A 0 0).re • 1`. -/
theorem circAntiferroBandedQ_diag_eq {m : ℕ} (hm : 2 ≤ m) (A : TargetOp (Fin (2 * m))) :
    circAntiferroBandedQ 0 A = ((A ⟨0, by omega⟩ ⟨0, by omega⟩).re : ℂ) • (1 : QubitOp m) := by
  rw [circAntiferroBandedQ_def]
  simp [show 1 ≤ m by omega, show ¬ m ≤ 0 by omega]

/-- For `d = 1` and `m ≥ 2`, `circAntiferroBandedQ 1` on `(cycleGraph (2 * m)).adjMatrix ℂ`
equals the cycle embedding `circAntiferroQ m`. -/
theorem circAntiferroBandedQ_cycleGraph_eq {m : ℕ} (hm : 2 ≤ m) :
    circAntiferroBandedQ 1 ((SimpleGraph.cycleGraph (2 * m)).adjMatrix ℂ) = circAntiferroQ m := by
  ext σ τ
  rw [circAntiferroBandedQ_apply_shift, circUnaryBandedQ_cycleGraph_eq hm,
    ← circAntiferroQ_apply_shift]

end

end Papers.arxiv_2401_08550
