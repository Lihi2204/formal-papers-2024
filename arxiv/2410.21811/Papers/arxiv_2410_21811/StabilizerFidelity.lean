module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zongbo Bao, Philippe van Dordrecht, Jonas
   Helsen, "Tolerant testing of stabilizer states with a polynomial gap via a generalized
   uncertainty relation", arXiv:2410.21811, https://arxiv.org/abs/2410.21811. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_21811.WeylOperators

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Stabilizer Fidelity Bounds and Ancilla Padding Invariance

This module formalizes the stabilizer-fidelity bounds and ancilla padding invariance of
arXiv:2410.21811 (Section 2.2, Section 2.3, Section 4, and Appendix B):

* **Proposition 4** (`prop:main-lowerbound`, `main.tex:452-461` & Appendix B): for every
  Lagrangian subspace `L ≤ 𝔽₂^{2n}` and unit state `|ψ⟩`, `∑_{x ∈ L} p_ψ(x) ≤ F_S(|ψ⟩)`.
* **Fact 6** (`fact:main-upperbound`, `main.tex:504-512`, Lemma 3.1 of Grewal et al. 2022):
  `F_S(|ψ⟩) ≤ (E_{x ~ q_ψ}[|⟨ψ | W_x | ψ⟩|²])^{1/6}`.
* **Ancilla `|0⟩`-padding invariance** (`main.tex:733`, Hayden et al. 2016 Appendix G):
  appending ancilla qubits `|0⟩^{⊗ r}` preserves `γ = E_{x ~ q_ψ}[2^n p_ψ(x)]` and `F_S(|ψ⟩)`.

## Main definitions

* `Papers.arxiv_2410_21811.padZeroState` / `padZeroStates`: ancilla padding
  `|ψ⟩ ↦ |ψ⟩ ⊗ |0⟩^{⊗ r}`.

## Main results

* `Papers.arxiv_2410_21811.stabilizerFidelity_le_weylExpect_rpow`: **Fact 6**
  (`fact:main-upperbound`, `main.tex:504-512`).
* `Papers.arxiv_2410_21811.stabilizerFidelity_ge_sum_lagrangian`: **Proposition 4**
  (`prop:main-lowerbound`, `main.tex:452-461` & Appendix B).
* `Papers.arxiv_2410_21811.weylExpect_padZeroStates` &
  `stabilizerFidelity_padZeroStates`: `|0⟩`-padding invariance (`main.tex:733`).
-/

public section

noncomputable section

open scoped Finset Matrix InnerProductSpace ComplexConjugate

namespace Papers.arxiv_2410_21811

section FidelityBounds

/-- Every stabilizer state has density matrix `|φ⟩⟨φ| = 2^{-n} ∑_{x ∈ L} s(x) W_x`. -/
theorem densityMatrix_eq_of_isStabilizerState {n : ℕ} {φ : QubitState n}
    {L : Submodule (ZMod 2) (PhaseSpace n)} {s : PhaseSpace n → ℤ}
    (hnorm : ‖φ‖ = 1) (hL : IsLagrangian L) (hs : ∀ x ∈ L, s x = 1 ∨ s x = -1)
    (heig : ∀ x ∈ L, weylAction x φ = (s x : ℂ) • φ) :
    let _ : DecidablePred (· ∈ L) := Classical.decPred _
    densityMatrix φ = ((2 : ℂ) ^ n)⁻¹ • ∑ x : L, (s x.1 : ℂ) • weylMatrix x.1 := by
  classical
  dsimp only
  have hval_in : ∀ x ∈ L, weylExp φ x = (s x : ℝ) := fun x hx ↦ by
    have h1 : ⟪φ, weylAction x φ⟫_ℂ = (s x : ℂ) := by
      rw [heig x hx, inner_smul_right, inner_self_eq_norm_sq_to_K, hnorm]
      simp
    rw [weylExp_eq_re_inner, h1]; simp
  have hsq_in : ∀ x ∈ L, (weylExp φ x) ^ 2 = 1 := fun x hx ↦ by
    rw [hval_in x hx]
    rcases hs x hx with h1 | h1 <;> simp [h1]
  have hsum_L : (∑ x : PhaseSpace n, if x ∈ L then charDist φ x else 0) = 1 := by
    have h1 : (∑ x : PhaseSpace n, if x ∈ L then charDist φ x else 0) =
        ∑ x : L, charDist φ x.1 := by
      rw [← Finset.sum_filter]
      exact Finset.sum_subtype (Finset.univ.filter (· ∈ L)) (fun _ ↦ by simp) (fun x ↦ charDist φ x)
    rw [h1]
    have hconst : ∀ x : L, charDist φ x.1 = ((2 : ℝ) ^ n)⁻¹ := fun x ↦ by
      rw [charDist_eq_inv_two_pow_mul_sq, hsq_in x.1 x.2, mul_one]
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card,
      hL.2]
    have h2ne : (2 : ℝ) ^ n ≠ 0 := by positivity
    push_cast
    exact mul_inv_cancel₀ h2ne
  have hzero_out : ∀ x : PhaseSpace n, x ∉ L → weylExp φ x = 0 := by
    intro x hx
    have hrest : (∑ y : PhaseSpace n, if y ∉ L then charDist φ y else 0) = 0 := by
      have htot := sum_charDist_eq_one hnorm
      have hsplit : (∑ y : PhaseSpace n, charDist φ y) =
          (∑ y : PhaseSpace n, if y ∈ L then charDist φ y else 0) +
          (∑ y : PhaseSpace n, if y ∉ L then charDist φ y else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun y _ ↦ by by_cases hy : y ∈ L <;> simp [hy]
      linarith
    have hx0 : charDist φ x = 0 := by
      have hle := Finset.single_le_sum (f := fun y ↦ if y ∉ L then charDist φ y else 0)
        (fun y _ ↦ by by_cases hy : y ∉ L <;> simp [hy, charDist_nonneg]) (Finset.mem_univ x)
      simp only [hx, not_false_eq_true, ↓reduceIte] at hle
      linarith [charDist_nonneg φ x]
    exact (charDist_eq_zero_iff φ x).mp hx0
  have hexp := matrix_eq_weyl_expansion (densityMatrix φ)
  simp_rw [trace_weylMatrix_mul_densityMatrix] at hexp
  rw [hexp]; congr 1
  have hsplit : (∑ x : PhaseSpace n, (weylExp φ x : ℂ) • weylMatrix x) =
      ∑ x ∈ Finset.univ.filter (· ∈ L), (s x : ℂ) • weylMatrix x := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : x ∈ L
    · simp [hx, hval_in x hx]
    · simp [hx, hzero_out x hx]
  rw [hsplit]
  exact Finset.sum_subtype (Finset.univ.filter (· ∈ L)) (fun _ ↦ by simp) _

private theorem pow_six_sum_le {α : Type*} (s : Finset α) (a : α → ℝ) :
    (∑ i ∈ s, a i) ^ 6 ≤ (s.card : ℝ) ^ 5 * ∑ i ∈ s, (a i) ^ 6 := by
  have h2 : (∑ i ∈ s, a i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (a i) ^ 2 := by
    have hnn : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (a i - a j) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hexp : (∑ i ∈ s, ∑ j ∈ s, (a i - a j) ^ 2) =
        2 * (s.card : ℝ) * (∑ i ∈ s, (a i) ^ 2) - 2 * (∑ i ∈ s, a i) ^ 2 := by
      have hterm : ∀ i j, (a i - a j) ^ 2 = (a i) ^ 2 - 2 * (a i * a j) + (a j) ^ 2 :=
        fun _ _ ↦ by ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul, sq]
      ring
    linarith
  have h3 : ∀ b : α → ℝ, (∀ i ∈ s, 0 ≤ b i) →
      (∑ i ∈ s, b i) ^ 3 ≤ (s.card : ℝ) ^ 2 * ∑ i ∈ s, (b i) ^ 3 := by
    intro b hb
    have hcube : ∀ x y z : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ z →
        3 * (x * y * z) ≤ x ^ 3 + y ^ 3 + z ^ 3 := fun x y z hx hy hz ↦ by
      have hpos : 0 ≤ (x + y + z) * ((x - y) ^ 2 + (y - z) ^ 2 + (z - x) ^ 2) := by positivity
      linarith
    have hsum_le : 3 * (∑ i ∈ s, b i) ^ 3 ≤
        ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, ((b i) ^ 3 + (b j) ^ 3 + (b k) ^ 3) := by
      have hmul : 3 * (∑ i ∈ s, b i) ^ 3 = ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, 3 * (b i * b j * b k) := by
        rw [pow_three, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hmul]
      exact Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦
        Finset.sum_le_sum fun k hk ↦ hcube _ _ _ (hb i hi) (hb j hj) (hb k hk)
    have hrhs : (∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, ((b i) ^ 3 + (b j) ^ 3 + (b k) ^ 3)) =
        3 * (s.card : ℝ) ^ 2 * ∑ i ∈ s, (b i) ^ 3 := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      ring
    linarith
  have hpow6 : (∑ i ∈ s, a i) ^ 6 = ((∑ i ∈ s, a i) ^ 2) ^ 3 := by ring
  rw [hpow6]
  calc ((∑ i ∈ s, a i) ^ 2) ^ 3
      ≤ ((s.card : ℝ) * ∑ i ∈ s, (a i) ^ 2) ^ 3 :=
        pow_le_pow_left₀ (sq_nonneg _) h2 3
    _ = (s.card : ℝ) ^ 3 * (∑ i ∈ s, (a i) ^ 2) ^ 3 := mul_pow _ _ 3
    _ ≤ (s.card : ℝ) ^ 3 * ((s.card : ℝ) ^ 2 * ∑ i ∈ s, ((a i) ^ 2) ^ 3) :=
        mul_le_mul_of_nonneg_left (h3 (fun i ↦ (a i) ^ 2) (fun i _ ↦ sq_nonneg _)) (by positivity)
    _ = (s.card : ℝ) ^ 5 * ∑ i ∈ s, (a i) ^ 6 := by
        have h6 : ∀ i, ((a i) ^ 2) ^ 3 = (a i) ^ 6 := fun i ↦ by ring
        simp_rw [h6]; ring

/-- **Fact 6** (`fact:main-upperbound`, `main.tex:504-512`, Lemma 3.1 of Grewal et al. 2022):
for any `n`-qubit pure state `|ψ⟩`, `F_S(|ψ⟩) ≤ (E_{x ~ q_ψ}[|⟨ψ | W_x | ψ⟩|²])^{1/6}`. -/
theorem stabilizerFidelity_le_weylExpect_rpow {n : ℕ} (ψ : QubitState n) :
    stabilizerFidelity ψ ≤ (weylExpect ψ) ^ ((1 : ℝ) / 6) := by
  classical
  have hpow6 : ∀ φ : QubitState n, IsStabilizerState φ →
      (‖⟪ψ, φ⟫_ℂ‖ ^ 2) ^ 6 ≤ weylExpect ψ := by
    intro φ ⟨hφ_norm, L, s, hL, hs, heig⟩
    have hdens := densityMatrix_eq_of_isStabilizerState hφ_norm hL hs heig
    have hinner_eq := trace_densityMatrix_mul_densityMatrix ψ φ
    have hbound : ‖⟪ψ, φ⟫_ℂ‖ ^ 2 ≤ ((2 : ℝ) ^ n)⁻¹ * ∑ x : L, |weylExp ψ x.1| := by
      have htr : (densityMatrix ψ * densityMatrix φ).trace =
          ((2 : ℂ) ^ n)⁻¹ * ∑ x : L, (s x.1 : ℂ) * (weylExp ψ x.1 : ℂ) := by
        rw [hdens, Matrix.mul_smul, Matrix.mul_sum, Matrix.trace_smul, Matrix.trace_sum,
          smul_eq_mul]
        congr 1
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_mul_comm,
          trace_weylMatrix_mul_densityMatrix, smul_eq_mul]
      rw [htr] at hinner_eq
      have hre : ‖⟪ψ, φ⟫_ℂ‖ ^ 2 = ((2 : ℝ) ^ n)⁻¹ * ∑ x : L, (s x.1 : ℝ) * weylExp ψ x.1 := by
        have hC : ((‖⟪ψ, φ⟫_ℂ‖ ^ 2 : ℝ) : ℂ) =
            ((((2 : ℝ) ^ n)⁻¹ * ∑ x : L, (s x.1 : ℝ) * weylExp ψ x.1 : ℝ) : ℂ) := by
          push_cast
          exact hinner_eq
        exact_mod_cast hC
      rw [hre]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine Finset.sum_le_sum fun x _ ↦ ?_
      rcases hs x.1 x.2 with h1 | h1
      · rw [h1]; simp [le_abs_self]
      · rw [h1]; simp [neg_le_abs]
    have hcard_L : (Finset.univ : Finset L).card = 2 ^ n := by
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card, hL.2]
    have hj := pow_six_sum_le (Finset.univ : Finset L) (fun x : L ↦ |weylExp ψ x.1|)
    rw [hcard_L] at hj
    have hsub : (∑ x : L, |weylExp ψ x.1| ^ 6) ≤ ∑ z : PhaseSpace n, (weylExp ψ z) ^ 6 := by
      have hsq6 : ∀ x : L, |weylExp ψ x.1| ^ 6 = (weylExp ψ x.1) ^ 6 := fun x ↦ by
        have h : |weylExp ψ x.1| ^ 6 = (|weylExp ψ x.1| ^ 2) ^ 3 := by ring
        rw [h, sq_abs]; ring
      simp_rw [hsq6]
      have hfilt : (∑ x : L, (weylExp ψ x.1) ^ 6) =
          ∑ z ∈ Finset.univ.filter (· ∈ L), (weylExp ψ z) ^ 6 :=
        (Finset.sum_subtype (Finset.univ.filter (· ∈ L)) (fun _ ↦ by simp)
          (fun z ↦ (weylExp ψ z) ^ 6)).symm
      rw [hfilt]
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun z _ _ ↦ ?_
      have : (weylExp ψ z) ^ 6 = ((weylExp ψ z) ^ 2) ^ 3 := by ring
      rw [this]; positivity
    rw [weylExpect_eq_sum_sixth_pow]
    calc (‖⟪ψ, φ⟫_ℂ‖ ^ 2) ^ 6
        ≤ (((2 : ℝ) ^ n)⁻¹ * ∑ x : L, |weylExp ψ x.1|) ^ 6 :=
          pow_le_pow_left₀ (sq_nonneg _) hbound 6
      _ = (((2 : ℝ) ^ n)⁻¹) ^ 6 * (∑ x : L, |weylExp ψ x.1|) ^ 6 := mul_pow _ _ 6
      _ ≤ (((2 : ℝ) ^ n)⁻¹) ^ 6 * (((2 ^ n : ℕ) : ℝ) ^ 5 * ∑ x : L, |weylExp ψ x.1| ^ 6) :=
          mul_le_mul_of_nonneg_left hj (by positivity)
      _ = ((2 : ℝ) ^ n)⁻¹ * ∑ x : L, |weylExp ψ x.1| ^ 6 := by
          have h2ne : (2 : ℝ) ^ n ≠ 0 := by positivity
          push_cast; field_simp [h2ne]
      _ ≤ ((2 : ℝ) ^ n)⁻¹ * ∑ z : PhaseSpace n, (weylExp ψ z) ^ 6 :=
          mul_le_mul_of_nonneg_left hsub (by positivity)
  refine csSup_le ⟨_, _, isStabilizerState_basisZero n, rfl⟩ ?_
  rintro r ⟨φ, hφ, rfl⟩
  have h6 := hpow6 φ hφ
  have h1 : ‖⟪ψ, φ⟫_ℂ‖ ^ 2 = ((‖⟪ψ, φ⟫_ℂ‖ ^ 2) ^ (6 : ℕ)) ^ ((1 : ℝ) / 6) := by
    rw [← Real.rpow_natCast (‖⟪ψ, φ⟫_ℂ‖ ^ 2) 6, ← Real.rpow_mul (sq_nonneg _)]
    norm_num
  rw [h1]
  exact Real.rpow_le_rpow (by positivity) h6 (by norm_num)

/-- **Proposition 4** (`prop:main-lowerbound`, `main.tex:452-461` & Appendix B):
for every Lagrangian subspace `L ≤ 𝔽₂^{2n}` and unit state `|ψ⟩`,
`∑_{x ∈ L} p_ψ(x) ≤ F_S(|ψ⟩)`. -/
theorem stabilizerFidelity_ge_sum_lagrangian {n : ℕ} {ψ : QubitState n} (hψ : ‖ψ‖ = 1)
    {L : Submodule (ZMod 2) (PhaseSpace n)} (hL : IsLagrangian L) :
    let _ : DecidablePred (· ∈ L) := Classical.decPred _
    (∑ x : L, charDist ψ x.1) ≤ stabilizerFidelity ψ := by
  classical
  dsimp only
  have hfinrank : Module.finrank (ZMod 2) L = n := by
    have hcard : Fintype.card L = 2 ^ Module.finrank (ZMod 2) L := by
      have he := Fintype.card_congr (Module.finBasis (ZMod 2) L).equivFun.toEquiv
      simpa [Fintype.card_fun, ZMod.card, Fintype.card_fin] using he
    rw [← Nat.card_eq_fintype_card, hL.2] at hcard
    exact (Nat.pow_right_injective (by norm_num : 2 ≤ 2) hcard).symm
  let b : Module.Basis (Fin n) (ZMod 2) L :=
    (Module.finBasis (ZMod 2) L).reindex (finCongr hfinrank)
  let projFactor (ε : Fin n → ZMod 2) (j : Fin n) :
      Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ :=
    ((2 : ℂ)⁻¹) • ((1 : Matrix _ _ ℂ) + ((-1 : ℂ) ^ (ε j).val) • weylMatrix (b j).1)
  have hpf_comm : ∀ (ε₁ ε₂ : Fin n → ZMod 2) (j k : Fin n),
      projFactor ε₁ j * projFactor ε₂ k = projFactor ε₂ k * projFactor ε₁ j := by
    intro ε₁ ε₂ j k
    have hc : weylMatrix (b j).1 * weylMatrix (b k).1 =
        weylMatrix (b k).1 * weylMatrix (b j).1 := by
      have := weylMatrix_mul_comm_symplectic (b j).1 (b k).1
      simpa [hL.1 (b j).1 (b j).2 (b k).1 (b k).2] using this
    simp only [projFactor, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.one_mul, Matrix.mul_one, smul_smul, hc]
    ext u v
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    ring
  have hpf_herm : ∀ (ε : Fin n → ZMod 2) (j : Fin n), (projFactor ε j).IsHermitian := by
    intro ε j
    have hsign : star ((-1 : ℂ) ^ (ε j).val) = (-1 : ℂ) ^ (ε j).val := by
      have h2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
      rcases h2 (ε j) with h | h <;> simp [h]
    simp only [projFactor, Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
      Matrix.conjTranspose_one, (weylMatrix_isHermitian _).eq, hsign]
    congr 1
    simp
  have hpf_idem : ∀ (ε : Fin n → ZMod 2) (j : Fin n),
      projFactor ε j * projFactor ε j = projFactor ε j := by
    intro ε j
    simp only [projFactor, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.one_mul, Matrix.mul_one, smul_smul, weylMatrix_mul_self]
    ext u v
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    have hsq2 : (-1 : ℂ) ^ (ε j).val * (-1 : ℂ) ^ (ε j).val = 1 := by
      rw [← mul_pow]; norm_num
    linear_combination (1 : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ) u v * (1 / 4 : ℂ) * hsq2
  let P (ε : Fin n → ZMod 2) : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ :=
    (List.finRange n).foldl (fun acc j ↦ acc * projFactor ε j) 1
  have hpf_eig : ∀ (ε : Fin n → ZMod 2) (j : Fin n),
      weylMatrix (b j).1 * projFactor ε j = ((-1 : ℂ) ^ (ε j).val) • projFactor ε j := by
    intro ε j
    simp only [projFactor, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, weylMatrix_mul_self,
      smul_smul, smul_add]
    ext u v
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    have hsq2 : (-1 : ℂ) ^ (ε j).val * (-1 : ℂ) ^ (ε j).val = 1 := by
      rw [← mul_pow]; norm_num
    linear_combination -((1 / 2 : ℂ) * weylMatrix (b j).1 u v) * hsq2
  have hW_comm_pf : ∀ (ε : Fin n → ZMod 2) (j k : Fin n),
      weylMatrix (b j).1 * projFactor ε k = projFactor ε k * weylMatrix (b j).1 := by
    intro ε j k
    have hc : weylMatrix (b j).1 * weylMatrix (b k).1 =
        weylMatrix (b k).1 * weylMatrix (b j).1 := by
      have := weylMatrix_mul_comm_symplectic (b j).1 (b k).1
      simpa [hL.1 (b j).1 (b j).2 (b k).1 (b k).2] using this
    simp only [projFactor, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_one, Matrix.one_mul, hc]
  have hfold_mul_left : ∀ (l : List (Fin n)) (ε : Fin n → ZMod 2) (A acc : Matrix _ _ ℂ),
      A * l.foldl (fun m j ↦ m * projFactor ε j) acc =
        l.foldl (fun m j ↦ m * projFactor ε j) (A * acc) := by
    intro l
    induction l with
    | nil => intro _ _ _; rfl
    | cons j tl ih =>
      intro ε A acc
      simp only [List.foldl_cons, Matrix.mul_assoc]
      exact ih ε A (acc * projFactor ε j)
  have hP_eig_basis : ∀ (ε : Fin n → ZMod 2) (j : Fin n),
      weylMatrix (b j).1 * P ε = ((-1 : ℂ) ^ (ε j).val) • P ε := by
    intro ε j
    have hmem : j ∈ List.finRange n := List.mem_finRange j
    have hgen : ∀ (l : List (Fin n)) (acc : Matrix _ _ ℂ), j ∈ l →
        weylMatrix (b j).1 * acc = acc * weylMatrix (b j).1 →
        weylMatrix (b j).1 * l.foldl (fun m k ↦ m * projFactor ε k) acc =
          ((-1 : ℂ) ^ (ε j).val) • l.foldl (fun m k ↦ m * projFactor ε k) acc := by
      intro l
      induction l with
      | nil => intro _ h; exact absurd h (List.not_mem_nil)
      | cons k tl ih =>
        intro acc hjl hcomm
        simp only [List.foldl_cons]
        rcases List.mem_cons.mp hjl with rfl | htl
        · rw [hfold_mul_left, ← Matrix.mul_assoc, hcomm, Matrix.mul_assoc, hpf_eig ε j,
            Matrix.mul_smul]
          have hsmul : ∀ (tl' : List (Fin n)) (c : ℂ) (m : Matrix _ _ ℂ),
              tl'.foldl (fun x y ↦ x * projFactor ε y) (c • m) =
                c • tl'.foldl (fun x y ↦ x * projFactor ε y) m := by
            intro tl'
            induction tl' with
            | nil => intro _ _; rfl
            | cons r rs ihr =>
              intro c m; simp only [List.foldl_cons, Matrix.smul_mul]; exact ihr c _
          exact hsmul tl _ _
        · refine ih (acc * projFactor ε k) htl ?_
          rw [← Matrix.mul_assoc, hcomm, Matrix.mul_assoc, hW_comm_pf ε j k, ← Matrix.mul_assoc]
    exact hgen (List.finRange n) 1 hmem (by simp)
  let baseProd (c : Fin n → ZMod 2) : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ :=
    (List.finRange n).foldl (fun acc j ↦ if c j = 1 then acc * weylMatrix (b j).1 else acc) 1
  have hbase_form : ∀ c : Fin n → ZMod 2, ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
      baseProd c = (s : ℂ) • weylMatrix (∑ j : Fin n, c j • (b j).1) := by
    intro c
    have hgen : ∀ (l : List (Fin n)), l.Nodup →
        ∃ s : ℤ, (s = 1 ∨ s = -1) ∧
          l.foldl (fun acc j ↦ if c j = 1 then acc * weylMatrix (b j).1 else acc) 1 =
            (s : ℂ) • weylMatrix ((l.map fun j ↦ c j • (b j).1).sum) := by
      intro l
      induction l using List.reverseRecOn with
      | nil => intro _; exact ⟨1, Or.inl rfl, by simp [weylMatrix_zero]⟩
      | append_singleton l j ih =>
        intro hnodup
        obtain ⟨s₁, hs₁, heq₁⟩ := ih (List.nodup_append.mp hnodup).1
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil, heq₁,
          List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
        by_cases hcj : c j = 1
        · simp only [hcj, ↓reduceIte, one_smul, Matrix.smul_mul]
          have hmem_L : (l.map fun i ↦ c i • (b i).1).sum ∈ L := by
            clear ih heq₁ hnodup
            induction l with
            | nil => exact L.zero_mem
            | cons a as iha =>
              simp only [List.map_cons, List.sum_cons]
              exact L.add_mem (L.smul_mem (c a) (b a).2) iha
          obtain ⟨s₂, hs₂, hmul⟩ := weylMatrix_mul_eq_sign_smul (hL.1 _ hmem_L (b j).1 (b j).2)
          rw [hmul, smul_smul]
          refine ⟨s₁ * s₂, ?_, by push_cast; rfl⟩
          rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;> simp
        · have hcj0 : c j = 0 := by
            have : ∀ a : ZMod 2, a ≠ 1 → a = 0 := by decide
            exact this _ hcj
          simp only [hcj0, zero_ne_one, ↓reduceIte, zero_smul, add_zero]
          exact ⟨s₁, hs₁, rfl⟩
    obtain ⟨s, hs, heq⟩ := hgen (List.finRange n) (List.nodup_finRange n)
    refine ⟨s, hs, ?_⟩
    dsimp only [baseProd]
    rw [heq]
    have hsum_eq : (List.map (fun j ↦ c j • (b j).1) (List.finRange n)).sum =
        ∑ j : Fin n, c j • (b j).1 := by
      rw [Fin.sum_univ_def]
    rw [hsum_eq]
  choose s_base hs_base hbase_eq using hbase_form
  have hP_expand : ∀ ε : Fin n → ZMod 2,
      P ε = ((2 : ℂ) ^ n)⁻¹ • ∑ c : Fin n → ZMod 2,
        ((-1 : ℂ) ^ (zmod2Dot ε c).val) • baseProd c := by
    intro ε
    have hgen : ∀ (l : List (Fin n)), l.Nodup →
        l.foldl (fun acc j ↦ acc * projFactor ε j) 1 =
          ((2 : ℂ) ^ l.length)⁻¹ • ∑ c ∈ (Finset.univ : Finset (Fin n → ZMod 2)).filter
            (fun c ↦ ∀ j, j ∉ l → c j = 0),
              ((-1 : ℂ) ^ (∑ j ∈ l.toFinset, ε j * c j).val) •
                l.foldl (fun acc j ↦ if c j = 1 then acc * weylMatrix (b j).1 else acc) 1 := by
      intro l
      induction l using List.reverseRecOn with
      | nil =>
        intro _
        simp only [List.foldl_nil, List.length_nil, pow_zero, inv_one, one_smul, List.not_mem_nil,
          not_false_eq_true, forall_const, List.toFinset_nil, Finset.sum_empty, ZMod.val_zero]
        have hsing : (Finset.univ : Finset (Fin n → ZMod 2)).filter (fun c ↦ ∀ j : Fin n, c j = 0) =
            {0} := by
          ext c; simp [funext_iff]
        rw [hsing, Finset.sum_singleton]
      | append_singleton l j ih =>
        intro hnodup
        have hnd := List.nodup_append.mp hnodup
        have hj_not : j ∉ l := fun hj ↦ hnd.2.2 j hj j (List.mem_singleton_self j) rfl
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ih hnd.1]
        let S₀ : Finset (Fin n → ZMod 2) :=
          Finset.univ.filter fun c ↦ ∀ i, i ∉ l → c i = 0
        let S₁ : Finset (Fin n → ZMod 2) :=
          Finset.univ.filter fun c ↦ ∀ i, i ∉ l ++ [j] → c i = 0
        have hlen : (l ++ [j]).length = l.length + 1 := by simp
        rw [hlen, pow_succ, mul_inv]
        have hpart : S₁ = S₀ ∪ S₀.image (fun c ↦ Function.update c j 1) := by
          ext c
          simp only [S₁, S₀, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
            true_and, List.mem_append, List.mem_singleton, not_or]
          constructor
          · intro hc
            by_cases hcj : c j = 0
            · left; intro i hi
              by_cases hij : i = j
              · subst hij; exact hcj
              · exact hc i ⟨hi, hij⟩
            · right
              have hcj1 : c j = 1 := by
                have : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
                exact this _ hcj
              refine ⟨Function.update c j 0, fun i hi ↦ ?_, ?_⟩
              · by_cases hij : i = j
                · subst hij; simp
                · simp [Function.update_of_ne hij, hc i ⟨hi, hij⟩]
              · ext i; by_cases hij : i = j
                · subst hij; simp [hcj1]
                · simp [Function.update_of_ne hij]
          · rintro (hc | ⟨c', hc', rfl⟩)
            · intro i ⟨hi, _⟩; exact hc i hi
            · intro i ⟨hi, hij⟩; simp [Function.update_of_ne hij, hc' i hi]
        have hdisj : Disjoint S₀ (S₀.image (fun c ↦ Function.update c j 1)) := by
          rw [Finset.disjoint_left]
          intro c hc0 hc1
          simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image] at hc0 hc1
          obtain ⟨c', _, rfl⟩ := hc1
          have h0 := hc0 j hj_not
          simp at h0
        have hinj : Set.InjOn (fun c : Fin n → ZMod 2 ↦ Function.update c j 1) S₀ := by
          intro c₁ hc₁ c₂ hc₂ heq
          simp only [S₀, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hc₁ hc₂
          ext i
          by_cases hij : i = j
          · rw [hij, hc₁ j hj_not, hc₂ j hj_not]
          · have := congrFun heq i
            simpa [Function.update_of_ne hij] using this
        have htf : (l ++ [j]).toFinset = insert j l.toFinset := by
          ext i; simp
        have hj_not_tf : j ∉ l.toFinset := by simpa using hj_not
        change (((2 : ℂ) ^ l.length)⁻¹ • ∑ c ∈ S₀,
            ((-1 : ℂ) ^ (∑ j_1 ∈ l.toFinset, ε j_1 * c j_1).val) •
              l.foldl (fun acc j_1 ↦ if c j_1 = 1 then acc * weylMatrix (b j_1).1 else acc) 1) *
            projFactor ε j =
          (((2 : ℂ) ^ l.length)⁻¹ * 2⁻¹) • ∑ c ∈ S₁,
            ((-1 : ℂ) ^ (∑ j_1 ∈ (l ++ [j]).toFinset, ε j_1 * c j_1).val) •
              (l ++ [j]).foldl (fun acc j_1 ↦
                if c j_1 = 1 then acc * weylMatrix (b j_1).1 else acc) 1
        rw [hpart, Finset.sum_union hdisj, Finset.sum_image hinj]
        simp only [projFactor, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.sum_mul,
          Matrix.mul_add, Matrix.mul_one, Finset.smul_sum, smul_add]
        congr 1
        · refine Finset.sum_congr rfl fun c hc ↦ ?_
          simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and] at hc
          have hcj0 : c j = 0 := hc j hj_not
          rw [htf, Finset.sum_insert hj_not_tf, hcj0, mul_zero, zero_add,
            List.foldl_append, List.foldl_cons, List.foldl_nil]
          simp only [hcj0, zero_ne_one, ↓reduceIte]
          congr 1; ring
        · refine Finset.sum_congr rfl fun c hc ↦ ?_
          simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and] at hc
          rw [htf, Finset.sum_insert hj_not_tf, Function.update_self, mul_one]
          have hsum_upd : (∑ i ∈ l.toFinset, ε i * Function.update c j 1 i) =
              ∑ i ∈ l.toFinset, ε i * c i := by
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            have hij : i ≠ j := fun h ↦ hj_not_tf (h ▸ hi)
            simp [Function.update_of_ne hij]
          have hfold_upd : l.foldl (fun acc i ↦ if Function.update c j 1 i = 1 then
              acc * weylMatrix (b i).1 else acc) 1 =
              l.foldl (fun acc i ↦ if c i = 1 then acc * weylMatrix (b i).1 else acc) 1 := by
            have hcongr : ∀ (l' : List (Fin n)) (acc : Matrix _ _ ℂ), j ∉ l' →
                l'.foldl (fun acc i ↦ if Function.update c j 1 i = 1 then
                  acc * weylMatrix (b i).1 else acc) acc =
                l'.foldl (fun acc i ↦ if c i = 1 then acc * weylMatrix (b i).1 else acc) acc := by
              intro l'
              induction l' with
              | nil => intro _ _; rfl
              | cons a as iha =>
                intro acc hja
                have haj : a ≠ j := fun h ↦ hja (h ▸ List.mem_cons_self ..)
                simp only [List.foldl_cons, Function.update_of_ne haj]
                exact iha _ (fun h ↦ hja (List.mem_cons_of_mem a h))
            exact hcongr l 1 hj_not
          rw [hsum_upd, zmod2_neg_one_pow_add_complex, List.foldl_append, List.foldl_cons,
            List.foldl_nil, hfold_upd, Function.update_self]
          simp only [↓reduceIte]
          congr 1; ring
    have hfull := hgen (List.finRange n) (List.nodup_finRange n)
    have hfilt : (Finset.univ : Finset (Fin n → ZMod 2)).filter
        (fun c ↦ ∀ j, j ∉ List.finRange n → c j = 0) = Finset.univ := by
      ext c; simp [List.mem_finRange]
    have htf : (List.finRange n).toFinset = Finset.univ := by ext j; simp
    simpa only [P, List.length_finRange, hfilt, htf, ← zmod2Dot_eq_sum, baseProd] using hfull
  have hbp0 : baseProd 0 = 1 := by
    have hgen : ∀ (l : List (Fin n)),
        l.foldl (fun acc j ↦ if (0 : Fin n → ZMod 2) j = 1 then
          acc * weylMatrix (b j).1 else acc) 1 = 1 := by
      intro l; induction l with
      | nil => rfl
      | cons a as _ => simp
    exact hgen (List.finRange n)
  have hP_trace : ∀ ε : Fin n → ZMod 2, (P ε).trace = 1 := fun ε ↦ by
    rw [hP_expand ε, Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul]
    rw [Finset.sum_eq_single (0 : Fin n → ZMod 2)]
    · rw [Matrix.trace_smul, hbp0, zmod2Dot_zero_right, ZMod.val_zero, pow_zero, one_smul]
      have htr1 : (1 : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ).trace = (2 : ℂ) ^ n := by
        simp [Matrix.trace, Matrix.diag]
      rw [htr1, inv_mul_cancel₀ (pow_ne_zero n (by norm_num))]
    · intro c _ hc0
      rw [Matrix.trace_smul, hbase_eq c, Matrix.trace_smul, trace_weylMatrix]
      have hne0 : (∑ j : Fin n, c j • (b j).1) ≠ 0 := by
        intro h0
        have hlin : (∑ j : Fin n, c j • b j) = 0 := Subtype.ext (by simpa using h0)
        have hc := Fintype.linearIndependent_iff.mp b.linearIndependent c hlin
        exact hc0 (funext hc)
      simp [hne0]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hP_sum : (∑ ε : Fin n → ZMod 2, P ε) = 1 := by
    simp_rw [hP_expand, ← Finset.smul_sum]
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single (0 : Fin n → ZMod 2)]
    · simp only [zmod2Dot_zero_right, ZMod.val_zero, pow_zero, one_smul, hbp0, Finset.sum_const,
        Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
      rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
      push_cast
      rw [inv_mul_cancel₀ (pow_ne_zero n (by norm_num)), one_smul]
    · intro c _ hc0
      rw [← Finset.sum_smul]
      have h0 : (∑ ε : Fin n → ZMod 2, (-1 : ℂ) ^ (zmod2Dot ε c).val) = 0 := by
        simp_rw [zmod2Dot_comm _ c, sum_neg_one_pow_zmod2Dot]
        simp [hc0]
      rw [h0, zero_smul]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hP_herm : ∀ ε : Fin n → ZMod 2, (P ε).IsHermitian := by
    intro ε
    have hgen : ∀ (l : List (Fin n)) (acc : Matrix _ _ ℂ), acc.IsHermitian →
        (∀ j ∈ l, acc * projFactor ε j = projFactor ε j * acc) →
        (l.foldl (fun m j ↦ m * projFactor ε j) acc).IsHermitian := by
      intro l
      induction l with
      | nil => intro acc hacc _; exact hacc
      | cons j tl ih =>
        intro acc hacc hcomm
        simp only [List.foldl_cons]
        refine ih (acc * projFactor ε j) ?_ ?_
        · rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, (hpf_herm ε j).eq, hacc.eq,
            ← hcomm j (List.mem_cons_self ..)]
        · intro k hk
          rw [Matrix.mul_assoc, hpf_comm ε ε j k, ← Matrix.mul_assoc,
            hcomm k (List.mem_cons_of_mem j hk), Matrix.mul_assoc]
    exact hgen (List.finRange n) 1 Matrix.isHermitian_one (fun _ _ ↦ by simp)
  have hP_idem : ∀ ε : Fin n → ZMod 2, P ε * P ε = P ε := by
    intro ε
    have hgen : ∀ (l : List (Fin n)) (acc : Matrix _ _ ℂ), acc * acc = acc →
        (∀ j ∈ l, acc * projFactor ε j = projFactor ε j * acc) →
        l.foldl (fun m j ↦ m * projFactor ε j) acc *
          l.foldl (fun m j ↦ m * projFactor ε j) acc =
          l.foldl (fun m j ↦ m * projFactor ε j) acc := by
      intro l
      induction l with
      | nil => intro acc hacc _; exact hacc
      | cons j tl ih =>
        intro acc hacc hcomm
        simp only [List.foldl_cons]
        refine ih (acc * projFactor ε j) ?_ ?_
        · calc (acc * projFactor ε j) * (acc * projFactor ε j)
              = acc * (projFactor ε j * acc) * projFactor ε j := by simp [Matrix.mul_assoc]
            _ = acc * (acc * projFactor ε j) * projFactor ε j := by
                rw [hcomm j (List.mem_cons_self ..)]
            _ = (acc * acc) * (projFactor ε j * projFactor ε j) := by simp [Matrix.mul_assoc]
            _ = acc * projFactor ε j := by rw [hacc, hpf_idem ε j]
        · intro k hk
          rw [Matrix.mul_assoc, hpf_comm ε ε j k, ← Matrix.mul_assoc,
            hcomm k (List.mem_cons_of_mem j hk), Matrix.mul_assoc]
    exact hgen (List.finRange n) 1 (Matrix.one_mul 1) (fun _ _ ↦ by simp)
  have hex_stab : ∀ ε : Fin n → ZMod 2, ∃ φ : QubitState n, IsStabilizerState φ ∧
      P ε = densityMatrix φ := by
    intro ε
    have hne0 : P ε ≠ 0 := fun h0 ↦ by
      have := hP_trace ε; rw [h0, Matrix.trace_zero] at this; exact zero_ne_one this
    have hex_col : ∃ u : Fin n → ZMod 2, WithLp.toLp 2 (P ε *ᵥ Pi.single u 1) ≠ 0 := by
      by_contra hall; push Not at hall
      apply hne0; ext v u
      have h := congrFun (congrArg WithLp.ofLp (hall u)) v
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using h
    obtain ⟨u, hu⟩ := hex_col
    let v0 : QubitState n := WithLp.toLp 2 (P ε *ᵥ Pi.single u 1)
    have hv0_norm : 0 < ‖v0‖ := norm_pos_iff.mpr hu
    let φ : QubitState n := ((‖v0‖ : ℂ)⁻¹) • v0
    have hφ_norm : ‖φ‖ = 1 := by
      simp [φ, norm_smul, inv_mul_cancel₀ hv0_norm.ne']
    have hPφ : P ε *ᵥ φ.ofLp = φ.ofLp := by
      simp only [φ, v0, WithLp.ofLp_smul, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hP_idem ε]
    have hPQ : P ε * densityMatrix φ = densityMatrix φ := mul_densityMatrix_eq_of_mulVec hPφ
    have hQP : densityMatrix φ * P ε = densityMatrix φ := by
      have h1 := congrArg Matrix.conjTranspose hPQ
      rw [Matrix.conjTranspose_mul, (densityMatrix_isHermitian φ).eq, (hP_herm ε).eq] at h1
      exact h1
    have hdd : densityMatrix φ * densityMatrix φ = densityMatrix φ :=
      densityMatrix_mul_self hφ_norm
    let Q := P ε - densityMatrix φ
    have hQ_herm : Q.IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, (hP_herm ε).eq,
        (densityMatrix_isHermitian φ).eq]
    have hQ_idem : Q * Q = Q := by
      simp only [Q, Matrix.sub_mul, Matrix.mul_sub, hP_idem ε, hPQ, hQP, hdd]
      abel
    have hQ_tr : Q.trace = 0 := by
      rw [Matrix.trace_sub, hP_trace ε, trace_densityMatrix, hφ_norm]
      simp
    have hQ0 : Q = 0 := by
      have htr_sq : (Qᴴ * Q).trace = 0 := by rw [hQ_herm.eq, hQ_idem, hQ_tr]
      have hsum0 : (∑ a : Fin n → ZMod 2, ∑ b : Fin n → ZMod 2, ‖Q b a‖ ^ 2) = 0 := by
        have hC : ((∑ a : Fin n → ZMod 2, ∑ b : Fin n → ZMod 2, ‖Q b a‖ ^ 2 : ℝ) : ℂ) = 0 := by
          rw [← htr_sq, Matrix.trace]
          push_cast
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          simp only [Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          norm_cast
        exact_mod_cast hC
      ext b a
      have ha : (∑ b' : Fin n → ZMod 2, ‖Q b' a‖ ^ 2) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp hsum0 a (Finset.mem_univ a)
      have hba : ‖Q b a‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp ha b (Finset.mem_univ b)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hba)
    have hP_eq : P ε = densityMatrix φ := sub_eq_zero.mp hQ0
    let s : PhaseSpace n → ℤ := fun x ↦
      if hx : x ∈ L then
        let c := b.repr ⟨x, hx⟩
        s_base c * ((-1 : ℤ) ^ (zmod2Dot ε c).val)
      else 1
    refine ⟨φ, ⟨hφ_norm, L, s, hL, ?_, ?_⟩, hP_eq⟩
    · intro x hx
      simp only [s, hx, ↓reduceDIte]
      have h1 := hs_base (b.repr ⟨x, hx⟩)
      have h2 : (-1 : ℤ) ^ (zmod2Dot ε (b.repr ⟨x, hx⟩)).val = 1 ∨
          (-1 : ℤ) ^ (zmod2Dot ε (b.repr ⟨x, hx⟩)).val = -1 := by
        have hz : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
        rcases hz (zmod2Dot ε (b.repr ⟨x, hx⟩)) with h | h <;> rw [h] <;>
          norm_num [ZMod.val_zero, ZMod.val_one]
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [h1, h2]
    · intro x hx
      let c := b.repr ⟨x, hx⟩
      have hx_eq : x = ∑ j : Fin n, c j • (b j).1 := by
        have hrepr := b.sum_repr ⟨x, hx⟩
        have hval := congrArg (fun y : L ↦ y.1) hrepr
        simpa only [Submodule.coe_sum, SetLike.val_smul, c] using hval.symm
      have hbp_eig : baseProd c * P ε = ((-1 : ℂ) ^ (zmod2Dot ε c).val) • P ε := by
        have hgen : ∀ (l : List (Fin n)), l.Nodup →
            l.foldl (fun acc j ↦ if c j = 1 then acc * weylMatrix (b j).1 else acc) 1 * P ε =
              ((-1 : ℂ) ^ (∑ j ∈ l.toFinset, ε j * c j).val) • P ε := by
          intro l
          induction l using List.reverseRecOn with
          | nil => intro _; simp
          | append_singleton l j ih =>
            intro hnodup
            have hnd := List.nodup_append.mp hnodup
            have hj_not : j ∉ l := fun hj ↦ hnd.2.2 j hj j (List.mem_singleton_self j) rfl
            have htf : (l ++ [j]).toFinset = insert j l.toFinset := by ext i; simp
            have hj_not_tf : j ∉ l.toFinset := by simpa using hj_not
            rw [List.foldl_append, List.foldl_cons, List.foldl_nil, htf,
              Finset.sum_insert hj_not_tf]
            by_cases hcj : c j = 1
            · simp only [hcj, ↓reduceIte, mul_one, Matrix.mul_assoc, hP_eig_basis ε j,
                Matrix.mul_smul, ih hnd.1, smul_smul, zmod2_neg_one_pow_add_complex]
            · have hcj0 : c j = 0 := by
                have : ∀ a : ZMod 2, a ≠ 1 → a = 0 := by decide
                exact this _ hcj
              simp [hcj0, ih hnd.1]
        have hfull := hgen (List.finRange n) (List.nodup_finRange n)
        have htf : (List.finRange n).toFinset = Finset.univ := by ext j; simp
        simpa only [baseProd, htf, ← zmod2Dot_eq_sum] using hfull
      have hW_P : weylMatrix x * P ε = (s x : ℂ) • P ε := by
        have hbe := hbase_eq c
        rw [← hx_eq] at hbe
        rw [hbe, Matrix.smul_mul] at hbp_eig
        have hs_sq : (s_base c : ℂ) * (s_base c : ℂ) = 1 := by
          rcases hs_base c with h1 | h1 <;> simp [h1]
        have h1 := congrArg ((s_base c : ℂ) • ·) hbp_eig
        simp only [smul_smul, hs_sq, one_smul] at h1
        rw [h1]
        simp only [s, hx, ↓reduceDIte, c]
        push_cast; rfl
      ext a
      have hvec := congrArg (· *ᵥ φ.ofLp) hW_P
      rw [← Matrix.mulVec_mulVec, hPφ, Matrix.smul_mulVec, hPφ] at hvec
      simpa [weylAction_ofLp] using congrFun hvec a
  choose φ_ε hφ_stab hP_dens using hex_stab
  let ov (ε : Fin n → ZMod 2) : ℝ := ‖⟪ψ, φ_ε ε⟫_ℂ‖ ^ 2
  have hov_eq : ∀ ε : Fin n → ZMod 2, (ov ε : ℂ) = (densityMatrix ψ * P ε).trace := fun ε ↦ by
    rw [hP_dens ε]
    exact_mod_cast trace_densityMatrix_mul_densityMatrix ψ (φ_ε ε)
  have hov_sum : (∑ ε : Fin n → ZMod 2, ov ε) = 1 := by
    have hC : ((∑ ε : Fin n → ZMod 2, ov ε : ℝ) : ℂ) = 1 := by
      push_cast
      simp_rw [hov_eq, ← Matrix.trace_sum, ← Matrix.mul_sum, hP_sum, Matrix.mul_one,
        trace_densityMatrix, hψ]
      simp
    exact_mod_cast hC
  have hov_expand : ∀ ε : Fin n → ZMod 2, ov ε = ((2 : ℝ) ^ n)⁻¹ *
      ∑ c : Fin n → ZMod 2, (-1 : ℝ) ^ (zmod2Dot ε c).val * (s_base c : ℝ) *
        weylExp ψ (∑ j : Fin n, c j • (b j).1) := fun ε ↦ by
    have hC : (ov ε : ℂ) = (((2 : ℝ) ^ n)⁻¹ * ∑ c : Fin n → ZMod 2,
        (-1 : ℝ) ^ (zmod2Dot ε c).val * (s_base c : ℝ) *
          weylExp ψ (∑ j : Fin n, c j • (b j).1) : ℝ) := by
      rw [hov_eq, hP_expand ε, Matrix.mul_smul, Matrix.mul_sum, Matrix.trace_smul,
        Matrix.trace_sum, smul_eq_mul]
      push_cast
      congr 1
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [hbase_eq c, smul_smul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_mul_comm,
        trace_weylMatrix_mul_densityMatrix, smul_eq_mul]
    exact_mod_cast hC
  have hov_sq_sum : (∑ ε : Fin n → ZMod 2, (ov ε) ^ 2) = ∑ x : L, charDist ψ x.1 := by
    let w : (Fin n → ZMod 2) → ℝ := fun c ↦ (s_base c : ℝ) * weylExp ψ (∑ j : Fin n, c j • (b j).1)
    have h1 : (∑ ε : Fin n → ZMod 2, (ov ε) ^ 2) =
        ((2 : ℝ) ^ n)⁻¹ * ∑ c : Fin n → ZMod 2, (w c) ^ 2 := by
      simp_rw [hov_expand, mul_pow, ← Finset.mul_sum]
      have hsq : ∀ ε : Fin n → ZMod 2,
          (∑ c : Fin n → ZMod 2, (-1 : ℝ) ^ (zmod2Dot ε c).val * w c) ^ 2 =
          ∑ c₁ : Fin n → ZMod 2, ∑ c₂ : Fin n → ZMod 2,
            (-1 : ℝ) ^ (zmod2Dot (c₁ + c₂) ε).val * (w c₁ * w c₂) := fun ε ↦ by
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun c₁ _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c₂ _ ↦ ?_
        rw [zmod2Dot_add_left, zmod2_neg_one_pow_add, zmod2Dot_comm c₁ ε, zmod2Dot_comm c₂ ε]
        ring
      have hlin : (∑ ε : Fin n → ZMod 2,
          (∑ c : Fin n → ZMod 2, (-1 : ℝ) ^ (zmod2Dot ε c).val * (s_base c : ℝ) *
            weylExp ψ (∑ j : Fin n, c j • (b j).1)) ^ 2) =
          (2 : ℝ) ^ n * ∑ c : Fin n → ZMod 2, (w c) ^ 2 := by
        have hrew : ∀ ε, (∑ c : Fin n → ZMod 2, (-1 : ℝ) ^ (zmod2Dot ε c).val * (s_base c : ℝ) *
            weylExp ψ (∑ j : Fin n, c j • (b j).1)) =
            ∑ c : Fin n → ZMod 2, (-1 : ℝ) ^ (zmod2Dot ε c).val * w c := fun ε ↦
          Finset.sum_congr rfl fun c _ ↦ by simp only [w]; ring
        simp_rw [hrew, hsq]
        rw [Finset.sum_comm]
        calc ∑ c₁, ∑ ε, ∑ c₂, (-1 : ℝ) ^ (zmod2Dot (c₁ + c₂) ε).val * (w c₁ * w c₂)
            = ∑ c₁, ∑ c₂, (∑ ε, (-1 : ℝ) ^ (zmod2Dot (c₁ + c₂) ε).val) * (w c₁ * w c₂) := by
              refine Finset.sum_congr rfl fun c₁ _ ↦ ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun c₂ _ ↦ (Finset.sum_mul _ _ _).symm
          _ = ∑ c₁, (2 : ℝ) ^ n * (w c₁) ^ 2 := by
              refine Finset.sum_congr rfl fun c₁ _ ↦ ?_
              rw [Finset.sum_eq_single c₁]
              · simp [vec_add_self, zmod2Dot_zero_left, sq]
              · intro c₂ _ hne
                have hne0 : c₁ + c₂ ≠ 0 := fun h ↦ hne (by
                  have h1 := congrArg (· + c₁) h
                  rw [add_comm c₁ c₂, add_assoc, vec_add_self, add_zero, zero_add] at h1
                  exact h1)
                have hC := sum_neg_one_pow_zmod2Dot (c₁ + c₂)
                simp only [hne0, ↓reduceIte] at hC
                have hR : (∑ ε : Fin n → ZMod 2, (-1 : ℝ) ^ (zmod2Dot (c₁ + c₂) ε).val) = 0 := by
                  have h' : ((∑ ε : Fin n → ZMod 2,
                      (-1 : ℝ) ^ (zmod2Dot (c₁ + c₂) ε).val : ℝ) : ℂ) = 0 := by
                    simpa using hC
                  exact_mod_cast h'
                rw [hR, zero_mul]
              · intro h; exact absurd (Finset.mem_univ _) h
          _ = (2 : ℝ) ^ n * ∑ c, (w c) ^ 2 := (Finset.mul_sum _ _ _).symm
      rw [hlin]
      have h2ne : (2 : ℝ) ^ n ≠ 0 := by positivity
      field_simp [h2ne]
    rw [h1, Finset.mul_sum]
    have hw_sq : ∀ c : Fin n → ZMod 2, ((2 : ℝ) ^ n)⁻¹ * (w c) ^ 2 =
        charDist ψ (∑ j : Fin n, c j • (b j).1) := fun c ↦ by
      simp only [w, charDist_eq_inv_two_pow_mul_sq, mul_pow]
      have hs1 : (s_base c : ℝ) ^ 2 = 1 := by
        rcases hs_base c with h | h <;> simp [h]
      rw [hs1, one_mul]
    simp_rw [hw_sq]
    exact Fintype.sum_equiv b.equivFun.symm.toEquiv _ _ fun c ↦ by
      congr 1
      change (∑ j : Fin n, c j • (b j).1) = (b.equivFun.symm c).1
      rw [Module.Basis.equivFun_symm_apply]
      simp
  rw [← hov_sq_sum]
  calc ∑ ε : Fin n → ZMod 2, (ov ε) ^ 2
      ≤ ∑ ε : Fin n → ZMod 2, ov ε * stabilizerFidelity ψ := by
        refine Finset.sum_le_sum fun ε _ ↦ ?_
        rw [sq]
        exact mul_le_mul_of_nonneg_left
          (norm_inner_sq_le_stabilizerFidelity ψ (hφ_stab ε)) (sq_nonneg _)
    _ = (∑ ε : Fin n → ZMod 2, ov ε) * stabilizerFidelity ψ := (Finset.sum_mul _ _ _).symm
    _ = stabilizerFidelity ψ := by rw [hov_sum, one_mul]

end FidelityBounds

section PaddingInvariance

private def finSnocEquiv (n : ℕ) :
    (Fin (n + 1) → ZMod 2) ≃ ((Fin n → ZMod 2) × ZMod 2) where
  toFun := fun u ↦ (Fin.init u, u (Fin.last n))
  invFun := fun p ↦ Fin.snoc p.1 p.2
  left_inv := fun u ↦ Fin.snoc_init_self u
  right_inv := fun ⟨v, a⟩ ↦ by simp [Fin.init_snoc, Fin.snoc_last]

private theorem sum_finSnoc_zero {n : ℕ} {α : Type*} [AddCommMonoid α]
    (f : (Fin (n + 1) → ZMod 2) → α) (hf : ∀ u, u (Fin.last n) ≠ 0 → f u = 0) :
    (∑ u : Fin (n + 1) → ZMod 2, f u) = ∑ v : Fin n → ZMod 2, f (Fin.snoc v 0) := by
  have hsplit : (∑ u : Fin (n + 1) → ZMod 2, f u) =
      ∑ p : (Fin n → ZMod 2) × ZMod 2, f (Fin.snoc p.1 p.2) :=
    Fintype.sum_equiv (finSnocEquiv n) _ _ fun u ↦ by simp [finSnocEquiv, Fin.snoc_init_self]
  rw [hsplit, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Finset.sum_eq_single (0 : ZMod 2)]
  · intro a _ ha; exact hf _ (by simpa using ha)
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Append a single ancilla qubit in state `|0⟩`: `|ψ⟩ ↦ |ψ⟩ ⊗ |0⟩`. -/
def padZeroState {n : ℕ} (ψ : QubitState n) : QubitState (n + 1) :=
  WithLp.toLp 2 fun u : Fin (n + 1) → ZMod 2 ↦
    if u (Fin.last n) = 0 then ψ.ofLp (Fin.init u) else 0

theorem norm_padZeroState {n : ℕ} (ψ : QubitState n) : ‖padZeroState ψ‖ = ‖ψ‖ := by
  have hsq : ‖padZeroState ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, sum_finSnoc_zero]
    · exact Finset.sum_congr rfl fun v _ ↦ by simp [padZeroState, Fin.init_snoc]
    · intro u hu; simp [padZeroState, hu]
  nlinarith [norm_nonneg (padZeroState ψ), norm_nonneg ψ]

theorem inner_padZeroState {n : ℕ} (ψ φ : QubitState n) :
    ⟪padZeroState ψ, padZeroState φ⟫_ℂ = ⟪ψ, φ⟫_ℂ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, ← Complex.star_def]
  rw [sum_finSnoc_zero]
  · exact Finset.sum_congr rfl fun v _ ↦ by simp [padZeroState, Fin.init_snoc]
  · intro u hu; simp [padZeroState, hu]

theorem weylExp_padZeroState {n : ℕ} (ψ : QubitState n) (x : PhaseSpace (n + 1)) :
    weylExp (padZeroState ψ) x =
      if x.1 (Fin.last n) = 0 then weylExp ψ (Fin.init x.1, Fin.init x.2) else 0 := by
  have hinner : ⟪padZeroState ψ, weylAction x (padZeroState ψ)⟫_ℂ =
      if x.1 (Fin.last n) = 0 then
        ⟪ψ, weylAction (Fin.init x.1, Fin.init x.2) ψ⟫_ℂ
      else 0 := by
    rw [inner_weylAction_eq_sum, inner_weylAction_eq_sum]
    have hred : (∑ u : Fin (n + 1) → ZMod 2,
        (∑ v : Fin (n + 1) → ZMod 2, weylMatrix x u v * (padZeroState ψ).ofLp v) *
          star ((padZeroState ψ).ofLp u)) =
        ∑ p₁ : Fin n → ZMod 2,
          (∑ q₁ : Fin n → ZMod 2, weylMatrix x (Fin.snoc p₁ 0) (Fin.snoc q₁ 0) * ψ.ofLp q₁) *
            star (ψ.ofLp p₁) := by
      rw [sum_finSnoc_zero _ (fun u hu ↦ by simp [padZeroState, hu])]
      refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
      rw [sum_finSnoc_zero _ (fun v hv ↦ by simp [padZeroState, hv])]
      simp [padZeroState, Fin.init_snoc]
    rw [hred]
    by_cases hx1 : x.1 (Fin.last n) = 0
    · simp only [hx1, ↓reduceIte]
      refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
      congr 1
      refine Finset.sum_congr rfl fun q₁ _ ↦ ?_
      congr 1
      simp only [weylMatrix_apply]
      have hiff : Fin.snoc p₁ (0 : ZMod 2) = Fin.snoc q₁ 0 + x.1 ↔ p₁ = q₁ + Fin.init x.1 := by
        constructor
        · intro h; ext i
          have := congrFun h i.castSucc
          simpa [Fin.snoc_castSucc, Fin.init_def] using this
        · intro h; ext i
          refine Fin.lastCases ?_ (fun j ↦ ?_) i
          · simp [hx1]
          · have := congrFun h j
            simpa [Fin.snoc_castSucc, Fin.init_def] using this
      have hham : zmod2HammingDot x.1 x.2 = zmod2HammingDot (Fin.init x.1) (Fin.init x.2) :=
        zmod2HammingDot_of_last_eq_zero hx1
      have hdot : zmod2Dot x.2 (Fin.snoc q₁ 0) = zmod2Dot (Fin.init x.2) q₁ :=
        zmod2Dot_snoc_zero x.2 q₁
      by_cases hpq : p₁ = q₁ + Fin.init x.1
      · rw [ite_eq_left_iff.mpr (fun hc ↦ absurd (hiff.mpr hpq) hc),
          ite_eq_left_iff.mpr (fun hc ↦ absurd hpq hc), hham, hdot]
      · rw [ite_eq_right_iff.mpr (fun hc ↦ absurd (hiff.mp hc) hpq),
          ite_eq_right_iff.mpr (fun hc ↦ absurd hc hpq)]
    · simp only [hx1, ↓reduceIte]
      refine Finset.sum_eq_zero fun p₁ _ ↦ ?_
      have h0 : ∀ q₁ : Fin n → ZMod 2, weylMatrix x (Fin.snoc p₁ 0) (Fin.snoc q₁ 0) = 0 := by
        intro q₁
        have hne : Fin.snoc p₁ (0 : ZMod 2) ≠ Fin.snoc q₁ 0 + x.1 := fun h ↦ by
          have := congrFun h (Fin.last n)
          simp at this
          exact hx1 this.symm
        simp [weylMatrix_apply, hne]
      simp [h0]
  rw [weylExp_eq_re_inner, weylExp_eq_re_inner, hinner]
  by_cases hx1 : x.1 (Fin.last n) = 0 <;> simp [hx1]

/-- Appending an ancilla `|0⟩` preserves the Bell-difference expectation `γ` (`main.tex:733`). -/
theorem weylExpect_padZeroState {n : ℕ} (ψ : QubitState n) :
    weylExpect (padZeroState ψ) = weylExpect ψ := by
  rw [weylExpect_eq_sum_sixth_pow, weylExpect_eq_sum_sixth_pow]
  simp_rw [weylExp_padZeroState]
  have hsplit : (∑ x : PhaseSpace (n + 1),
      (if x.1 (Fin.last n) = 0 then weylExp ψ (Fin.init x.1, Fin.init x.2) else 0) ^ 6) =
      2 * ∑ y : PhaseSpace n, (weylExp ψ y) ^ 6 := by
    let e : PhaseSpace (n + 1) ≃ (PhaseSpace n × (ZMod 2 × ZMod 2)) :=
      { toFun := fun x ↦ ((Fin.init x.1, Fin.init x.2), (x.1 (Fin.last n), x.2 (Fin.last n)))
        invFun := fun p ↦ (Fin.snoc p.1.1 p.2.1, Fin.snoc p.1.2 p.2.2)
        left_inv := fun ⟨a, b⟩ ↦ Prod.ext (Fin.snoc_init_self a) (Fin.snoc_init_self b)
        right_inv := fun ⟨⟨a, b⟩, ⟨c, d⟩⟩ ↦ by
          simp [Fin.init_snoc] }
    have hsum_e : (∑ x : PhaseSpace (n + 1),
        (if x.1 (Fin.last n) = 0 then weylExp ψ (Fin.init x.1, Fin.init x.2) else 0) ^ 6) =
        ∑ p : PhaseSpace n × (ZMod 2 × ZMod 2), (if p.2.1 = 0 then weylExp ψ p.1 else 0) ^ 6 :=
      Fintype.sum_equiv e _ _ fun _ ↦ rfl
    rw [hsum_e, Fintype.sum_prod_type]
    have hinner : ∀ y : PhaseSpace n,
        (∑ p : ZMod 2 × ZMod 2, (if p.1 = 0 then weylExp ψ y else 0) ^ 6) =
          2 * (weylExp ψ y) ^ 6 := fun y ↦ by
      rw [Fintype.sum_prod_type, Finset.sum_eq_single (0 : ZMod 2)]
      · simp [two_mul]
      · intro a _ ha; simp [ha]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hinner, ← Finset.mul_sum]
  rw [hsplit, pow_succ, mul_inv]
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  field_simp [h2]

/-- Appending an ancilla `|0⟩` preserves the stabilizer fidelity `F_S(|ψ⟩)`
(Hayden et al. 2016 Appendix G, `main.tex:733`). -/
theorem stabilizerFidelity_padZeroState {n : ℕ} (ψ : QubitState n) :
    stabilizerFidelity (padZeroState ψ) = stabilizerFidelity ψ := by
  classical
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨_, _, isStabilizerState_basisZero (n + 1), rfl⟩ ?_
    rintro r ⟨Φ, ⟨hΦ_norm, L, s, hL, hs, heig⟩, rfl⟩
    let φ₀ : QubitState n := WithLp.toLp 2 fun v : Fin n → ZMod 2 ↦ Φ.ofLp (Fin.snoc v 0)
    have hinner : ⟪padZeroState ψ, Φ⟫_ℂ = ⟪ψ, φ₀⟫_ℂ := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, ← Complex.star_def]
      rw [sum_finSnoc_zero]
      · exact Finset.sum_congr rfl fun v _ ↦ by simp [padZeroState, φ₀, Fin.init_snoc]
      · intro u hu; simp [padZeroState, hu]
    by_cases hφ₀ : φ₀ = 0
    · rw [hinner, hφ₀, inner_zero_right, norm_zero, zero_pow (by norm_num)]
      exact stabilizerFidelity_nonneg ψ
    · have hnorm_pos : 0 < ‖φ₀‖ := norm_pos_iff.mpr hφ₀
      have hnorm_le : ‖φ₀‖ ≤ 1 := by
        have hsq : ‖φ₀‖ ^ 2 ≤ ‖Φ‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
          have hsplit : (∑ u : Fin (n + 1) → ZMod 2, ‖Φ.ofLp u‖ ^ 2) =
              ∑ p : (Fin n → ZMod 2) × ZMod 2, ‖Φ.ofLp (Fin.snoc p.1 p.2)‖ ^ 2 :=
            Fintype.sum_equiv (finSnocEquiv n) _ _ fun u ↦ by
              simp [finSnocEquiv, Fin.snoc_init_self]
          rw [hsplit, Fintype.sum_prod_type]
          refine Finset.sum_le_sum fun v _ ↦ ?_
          exact Finset.single_le_sum (f := fun a : ZMod 2 ↦ ‖Φ.ofLp (Fin.snoc v a)‖ ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (0 : ZMod 2))
        rw [hΦ_norm, one_pow] at hsq
        nlinarith [norm_nonneg φ₀]
      let φ : QubitState n := ((‖φ₀‖ : ℂ)⁻¹) • φ₀
      have hφ_norm : ‖φ‖ = 1 := by
        simp [φ, norm_smul, inv_mul_cancel₀ hnorm_pos.ne']
      let π : PhaseSpace (n + 1) →ₗ[ZMod 2] PhaseSpace n :=
        { toFun := fun x ↦ (Fin.init x.1, Fin.init x.2)
          map_add' := fun _ _ ↦ by ext <;> simp [Fin.init_def]
          map_smul' := fun _ _ ↦ by ext <;> simp [Fin.init_def] }
      let L₀ : Submodule (ZMod 2) (PhaseSpace (n + 1)) :=
        { carrier := {x : PhaseSpace (n + 1) | x ∈ L ∧ x.1 (Fin.last n) = 0}
          add_mem' := fun {a b} ha hb ↦ ⟨L.add_mem ha.1 hb.1, by simp [ha.2, hb.2]⟩
          zero_mem' := ⟨L.zero_mem, rfl⟩
          smul_mem' := fun c {a} ha ↦ ⟨L.smul_mem c ha.1, by simp [ha.2]⟩ }
      let L' : Submodule (ZMod 2) (PhaseSpace n) := L₀.map π
      have hL'_iso : IsIsotropic L' := by
        rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
        have hxy := hL.1 x hx.1 y hy.1
        have hcalc : sympInner x y = sympInner (π x) (π y) :=
          sympInner_init_of_last_eq_zero hx.2 hy.2
        exact hcalc.symm.trans hxy
      have hL'_card : Nat.card L' = 2 ^ n := by
        let zlast : PhaseSpace (n + 1) := (0, Pi.single (Fin.last n) 1)
        have hL'_le : Nat.card L' ≤ 2 ^ n := card_le_two_pow_of_isIsotropic hL'_iso
        let f : L₀ →+ L' :=
          { toFun := fun x ↦ ⟨π x.1, x.1, x.2, rfl⟩
            map_zero' := Subtype.ext (map_zero π)
            map_add' := fun a b ↦ Subtype.ext (map_add π a.1 b.1) }
        have hf_surj : Function.Surjective f := fun ⟨_, x, hx, rfl⟩ ↦ ⟨⟨x, hx⟩, rfl⟩
        have hcard_ker_mul : Nat.card f.ker * Nat.card L' = Nat.card L₀ := by
          have heq := Nat.card_congr
            (QuotientAddGroup.quotientKerEquivOfSurjective f hf_surj).toEquiv
          have hlag := AddSubgroup.card_mul_index f.ker
          rw [AddSubgroup.index_eq_card, heq] at hlag
          exact hlag
        by_cases hz : zlast ∈ L
        · have hL₀_eq : L₀ = L := by
            ext x
            refine ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, ?_⟩⟩
            have h0 := hL.1 x hx zlast hz
            simpa [zlast, sympInner_zero_single] using h0
          have hL₀_card : Nat.card L₀ = 2 ^ (n + 1) := by rw [hL₀_eq, hL.2]
          have hker_le : Nat.card f.ker ≤ 2 := by
            have hsub : ∀ x : f.ker, x.1.1 = 0 ∨ x.1.1 = zlast := by
              intro ⟨⟨x, hx⟩, hkx⟩
              have hπ0 : π x = 0 := congrArg Subtype.val hkx
              have hx1 : x.1 = 0 := by
                ext i; refine Fin.lastCases hx.2 (fun j ↦ ?_) i
                have := congrFun (congrArg Prod.fst hπ0) j
                simpa [π, Fin.init_def] using this
              have hx2_init : ∀ j : Fin n, x.2 j.castSucc = 0 := fun j ↦ by
                have := congrFun (congrArg Prod.snd hπ0) j
                simpa [π, Fin.init_def] using this
              have hcases : x.2 (Fin.last n) = 0 ∨ x.2 (Fin.last n) = 1 := by
                have h2 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
                exact h2 _
              rcases hcases with h0 | h1
              · left; refine Prod.ext hx1 (funext fun i ↦ Fin.lastCases h0 hx2_init i)
              · right; refine Prod.ext hx1 (funext fun i ↦ Fin.lastCases ?_ (fun j ↦ ?_) i)
                · simp [zlast, h1]
                · simp [zlast, Fin.castSucc_ne_last, hx2_init j]
            rw [Nat.card_eq_fintype_card]
            have hinj : Function.Injective (fun x : f.ker ↦ decide (x.1.1 = zlast)) := by
              intro a b hab
              rcases hsub a with ha | ha <;> rcases hsub b with hb | hb
              · exact Subtype.ext (Subtype.ext (ha.trans hb.symm))
              · have hne : (0 : PhaseSpace (n + 1)) ≠ zlast := fun h ↦ by
                  have := congrFun (congrArg Prod.snd h) (Fin.last n); simp [zlast] at this
                simp [ha, hb, hne] at hab
              · have hne : (0 : PhaseSpace (n + 1)) ≠ zlast := fun h ↦ by
                  have := congrFun (congrArg Prod.snd h) (Fin.last n); simp [zlast] at this
                simp [ha, hb, hne] at hab
              · exact Subtype.ext (Subtype.ext (ha.trans hb.symm))
            simpa using Fintype.card_le_of_injective _ hinj
          rw [hL₀_card, pow_succ'] at hcard_ker_mul
          have hge : 2 ^ n ≤ Nat.card L' := by
            have : Nat.card f.ker * Nat.card L' ≤ 2 * Nat.card L' :=
              Nat.mul_le_mul_right _ hker_le
            linarith
          exact le_antisymm hL'_le hge
        · have hker_card : Nat.card f.ker = 1 := by
            have hsub : ∀ x : f.ker, x = 0 := by
              intro ⟨⟨x, hx⟩, hkx⟩
              have hπ0 : π x = 0 := congrArg Subtype.val hkx
              have hx1 : x.1 = 0 := by
                ext i; refine Fin.lastCases hx.2 (fun j ↦ ?_) i
                have := congrFun (congrArg Prod.fst hπ0) j
                simpa [π, Fin.init_def] using this
              have hx2_init : ∀ j : Fin n, x.2 j.castSucc = 0 := fun j ↦ by
                have := congrFun (congrArg Prod.snd hπ0) j
                simpa [π, Fin.init_def] using this
              have hlast0 : x.2 (Fin.last n) = 0 := by
                by_contra hne
                have h1 : x.2 (Fin.last n) = 1 := by
                  have : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
                  exact this _ hne
                have heq : x = zlast := Prod.ext hx1 (funext fun i ↦ Fin.lastCases
                  (by simp [zlast, h1]) (fun j ↦ by
                    simp [zlast, Fin.castSucc_ne_last, hx2_init j]) i)
                exact hz (heq ▸ hx.1)
              exact Subtype.ext (Subtype.ext (Prod.ext hx1
                (funext fun i ↦ Fin.lastCases hlast0 hx2_init i)))
            rw [Nat.card_eq_fintype_card]
            let : Unique f.ker := ⟨⟨0⟩, hsub⟩
            exact Fintype.card_unique
          let g : L →+ ZMod 2 :=
            { toFun := fun x ↦ x.1.1 (Fin.last n)
              map_zero' := rfl
              map_add' := fun _ _ ↦ rfl }
          have hg_ker : Nat.card g.ker = Nat.card L₀ := by
            refine Nat.card_congr
              { toFun := fun x ↦ ⟨x.1.1, x.1.2, x.2⟩
                invFun := fun x ↦ ⟨⟨x.1, x.2.1⟩, x.2.2⟩
                left_inv := fun _ ↦ rfl
                right_inv := fun _ ↦ rfl }
          have hL_le : Nat.card L ≤ 2 * Nat.card L₀ := by
            have hlag := AddSubgroup.card_mul_index g.ker
            rw [AddSubgroup.index_eq_card] at hlag
            have hq_le : Nat.card (L ⧸ g.ker) ≤ 2 := by
              rw [Nat.card_eq_fintype_card]
              have hinj := QuotientAddGroup.kerLift_injective g
              simpa using Fintype.card_le_of_injective _ hinj
            rw [← hg_ker]
            have hmul := Nat.mul_le_mul_left (Nat.card g.ker) hq_le
            linarith
          rw [hker_card, one_mul] at hcard_ker_mul
          rw [hL.2, pow_succ', ← hcard_ker_mul] at hL_le
          exact le_antisymm hL'_le (by linarith)
      have hact_L₀ : ∀ x ∈ L₀, weylAction (π x) φ = (s x : ℂ) • φ := by
        intro x hx
        have hact0 : weylAction (π x) φ₀ = (s x : ℂ) • φ₀ := by
          ext v
          have hΦ := congrFun (congrArg WithLp.ofLp (heig x hx.1)) (Fin.snoc v 0)
          simp only [weylAction_ofLp_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] at hΦ ⊢
          have hsplit : (∑ w : Fin (n + 1) → ZMod 2, weylMatrix x (Fin.snoc v 0) w * Φ.ofLp w) =
              ∑ p : (Fin n → ZMod 2) × ZMod 2,
                weylMatrix x (Fin.snoc v 0) (Fin.snoc p.1 p.2) * Φ.ofLp (Fin.snoc p.1 p.2) :=
            Fintype.sum_equiv (finSnocEquiv n) _ _ fun w ↦ by
              simp [finSnocEquiv, Fin.snoc_init_self]
          rw [hsplit, Fintype.sum_prod_type] at hΦ
          have hsum_eq : (∑ p₁ : Fin n → ZMod 2, ∑ p₂ : ZMod 2,
              weylMatrix x (Fin.snoc v 0) (Fin.snoc p₁ p₂) * Φ.ofLp (Fin.snoc p₁ p₂)) =
              ∑ p₁ : Fin n → ZMod 2, weylMatrix (π x) v p₁ * φ₀.ofLp p₁ := by
            refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
            rw [Finset.sum_eq_single (0 : ZMod 2)]
            · congr 1
              simp only [weylMatrix_apply, π]
              have hiff : Fin.snoc v (0 : ZMod 2) = Fin.snoc p₁ 0 + x.1 ↔
                  v = p₁ + Fin.init x.1 := by
                constructor
                · intro h; ext i
                  have := congrFun h i.castSucc
                  simpa [Fin.snoc_castSucc, Fin.init_def] using this
                · intro h; ext i
                  refine Fin.lastCases (by simp [hx.2]) (fun j ↦ ?_) i
                  have := congrFun h j
                  simpa [Fin.snoc_castSucc, Fin.init_def] using this
              have hham : zmod2HammingDot x.1 x.2 =
                  zmod2HammingDot (Fin.init x.1) (Fin.init x.2) :=
                zmod2HammingDot_of_last_eq_zero hx.2
              have hdot : zmod2Dot x.2 (Fin.snoc p₁ 0) = zmod2Dot (Fin.init x.2) p₁ :=
                zmod2Dot_snoc_zero x.2 p₁
              simp only [LinearMap.coe_mk, AddHom.coe_mk]
              by_cases hvp : v = p₁ + Fin.init x.1
              · rw [ite_eq_left_iff.mpr (fun hc ↦ absurd (hiff.mpr hvp) hc),
                  ite_eq_left_iff.mpr (fun hc ↦ absurd hvp hc), hham, hdot]
              · rw [ite_eq_right_iff.mpr (fun hc ↦ absurd (hiff.mp hc) hvp),
                  ite_eq_right_iff.mpr (fun hc ↦ absurd hc hvp)]
            · intro a _ ha
              have hne : Fin.snoc v (0 : ZMod 2) ≠ Fin.snoc p₁ a + x.1 := fun h ↦ by
                have := congrFun h (Fin.last n)
                simp [hx.2] at this
                exact ha this.symm
              simp [weylMatrix_apply, hne]
            · intro h; exact absurd (Finset.mem_univ _) h
          rwa [hsum_eq] at hΦ
        rw [show φ = ((‖φ₀‖ : ℂ)⁻¹) • φ₀ from rfl, weylAction_smul, hact0, smul_comm]
      let s' : PhaseSpace n → ℤ := fun y ↦
        if hy : y ∈ L' then s (Classical.choose hy) else 1
      have hφ_stab : IsStabilizerState φ := by
        refine ⟨hφ_norm, L', s', ⟨hL'_iso, hL'_card⟩, ?_, ?_⟩
        · intro y hy
          simp only [s', hy, ↓reduceDIte]
          exact hs _ (Classical.choose_spec hy).1.1
        · intro y hy
          simp only [s', hy, ↓reduceDIte]
          have hspec := Classical.choose_spec hy
          have hact := hact_L₀ _ hspec.1
          rw [hspec.2] at hact
          exact hact
      have hinner_φ : ‖⟪padZeroState ψ, Φ⟫_ℂ‖ ^ 2 = ‖φ₀‖ ^ 2 * ‖⟪ψ, φ⟫_ℂ‖ ^ 2 := by
        rw [hinner]
        have hφ₀_eq : φ₀ = (‖φ₀‖ : ℂ) • φ := by
          have hne : (‖φ₀‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm_pos.ne'
          simp only [φ, smul_smul, mul_inv_cancel₀ hne, one_smul]
        conv_lhs => rw [hφ₀_eq]
        rw [inner_smul_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg hnorm_pos.le,
          mul_pow]
      rw [hinner_φ]
      calc ‖φ₀‖ ^ 2 * ‖⟪ψ, φ⟫_ℂ‖ ^ 2
          ≤ 1 * ‖⟪ψ, φ⟫_ℂ‖ ^ 2 := mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg φ₀])
            (sq_nonneg _)
        _ = ‖⟪ψ, φ⟫_ℂ‖ ^ 2 := one_mul _
        _ ≤ stabilizerFidelity ψ := norm_inner_sq_le_stabilizerFidelity ψ hφ_stab
  · refine csSup_le ⟨_, _, isStabilizerState_basisZero n, rfl⟩ ?_
    rintro r ⟨φ, ⟨hφ_norm, L, s, hL, hs, heig⟩, rfl⟩
    let L' : Submodule (ZMod 2) (PhaseSpace (n + 1)) :=
      { carrier := {x : PhaseSpace (n + 1) |
          (Fin.init x.1, Fin.init x.2) ∈ L ∧ x.1 (Fin.last n) = 0}
        add_mem' := fun {a b} ha hb ↦ by
          refine ⟨?_, by simp [ha.2, hb.2]⟩
          have heq : (Fin.init (a + b).1, Fin.init (a + b).2) =
              (Fin.init a.1, Fin.init a.2) + (Fin.init b.1, Fin.init b.2) :=
            Prod.ext (funext fun _ ↦ rfl) (funext fun _ ↦ rfl)
          rw [heq]
          exact L.add_mem ha.1 hb.1
        zero_mem' := by
          refine ⟨?_, rfl⟩
          have heq : (Fin.init (0 : PhaseSpace (n + 1)).1,
              Fin.init (0 : PhaseSpace (n + 1)).2) = 0 :=
            Prod.ext (funext fun _ ↦ rfl) (funext fun _ ↦ rfl)
          rw [heq]
          exact L.zero_mem
        smul_mem' := fun c {a} ha ↦ by
          refine ⟨?_, by simp [ha.2]⟩
          have heq : (Fin.init (c • a).1, Fin.init (c • a).2) =
              c • (Fin.init a.1, Fin.init a.2) :=
            Prod.ext (funext fun _ ↦ rfl) (funext fun _ ↦ rfl)
          rw [heq]
          exact L.smul_mem c ha.1 }
    have hL'_lag : IsLagrangian L' := by
      refine ⟨fun x hx y hy ↦ ?_, ?_⟩
      · have hcalc : sympInner x y = sympInner (Fin.init x.1, Fin.init x.2)
            (Fin.init y.1, Fin.init y.2) := sympInner_init_of_last_eq_zero hx.2 hy.2
        rw [hcalc]
        exact hL.1 _ hx.1 _ hy.1
      · let e : L' ≃ L × ZMod 2 :=
          { toFun := fun x ↦ (⟨(Fin.init x.1.1, Fin.init x.1.2), x.2.1⟩, x.1.2 (Fin.last n))
            invFun := fun p ↦ ⟨(Fin.snoc p.1.1.1 0, Fin.snoc p.1.1.2 p.2),
              by simp [L', Fin.init_snoc, p.1.2]⟩
            left_inv := fun ⟨⟨a, b⟩, ⟨_, h2⟩⟩ ↦ Subtype.ext (Prod.ext
              (by dsimp only; rw [← show a (Fin.last n) = 0 from h2]; exact Fin.snoc_init_self a)
              (by dsimp only; exact Fin.snoc_init_self b))
            right_inv := fun ⟨⟨⟨a, b⟩, _⟩, c⟩ ↦ by simp [Fin.init_snoc] }
        rw [Nat.card_congr e, Nat.card_prod, hL.2, Nat.card_eq_fintype_card, ZMod.card, pow_succ]
    have hpad_stab : IsStabilizerState (padZeroState φ) := by
      refine ⟨by rw [norm_padZeroState, hφ_norm], L',
        fun x ↦ s (Fin.init x.1, Fin.init x.2), hL'_lag, fun x hx ↦ hs _ hx.1, ?_⟩
      intro x hx
      ext u
      simp only [weylAction_ofLp_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
      by_cases hu : u (Fin.last n) = 0
      · have hred : (∑ v : Fin (n + 1) → ZMod 2, weylMatrix x u v * (padZeroState φ).ofLp v) =
            ∑ p₁ : Fin n → ZMod 2,
              weylMatrix (Fin.init x.1, Fin.init x.2) (Fin.init u) p₁ * φ.ofLp p₁ := by
          rw [sum_finSnoc_zero _ (fun v hv ↦ by simp [padZeroState, hv])]
          refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
          simp only [padZeroState, Fin.snoc_last, ↓reduceIte, Fin.init_snoc]
          congr 1
          simp only [weylMatrix_apply]
          have hiff : u = Fin.snoc p₁ 0 + x.1 ↔ Fin.init u = p₁ + Fin.init x.1 := by
            constructor
            · intro h; ext i
              have := congrFun h i.castSucc
              simpa [Fin.snoc_castSucc, Fin.init_def] using this
            · intro h; ext i
              refine Fin.lastCases (by simp [hu, hx.2]) (fun j ↦ ?_) i
              have := congrFun h j
              simpa [Fin.snoc_castSucc, Fin.init_def] using this
          have hham : zmod2HammingDot x.1 x.2 =
              zmod2HammingDot (Fin.init x.1) (Fin.init x.2) :=
            zmod2HammingDot_of_last_eq_zero hx.2
          have hdot : zmod2Dot x.2 (Fin.snoc p₁ 0) = zmod2Dot (Fin.init x.2) p₁ :=
            zmod2Dot_snoc_zero x.2 p₁
          by_cases hup : Fin.init u = p₁ + Fin.init x.1
          · rw [ite_eq_left_iff.mpr (fun hc ↦ absurd (hiff.mpr hup) hc),
              ite_eq_left_iff.mpr (fun hc ↦ absurd hup hc), hham, hdot]
          · rw [ite_eq_right_iff.mpr (fun hc ↦ absurd (hiff.mp hc) hup),
              ite_eq_right_iff.mpr (fun hc ↦ absurd hc hup)]
        rw [hred]
        have he := congrFun (congrArg WithLp.ofLp (heig _ hx.1)) (Fin.init u)
        simpa only [weylAction_ofLp_apply, padZeroState, hu, ↓reduceIte,
          WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] using he
      · simp only [padZeroState, hu, ↓reduceIte, mul_zero]
        refine Finset.sum_eq_zero fun v _ ↦ ?_
        by_cases hv : v (Fin.last n) = 0
        · have hne : u ≠ v + x.1 := fun h ↦ hu (by
            have := congrFun h (Fin.last n); simpa [hv, hx.2] using this)
          simp [weylMatrix_apply, hne]
        · simp [hv]
    rw [← inner_padZeroState ψ φ]
    exact norm_inner_sq_le_stabilizerFidelity (padZeroState ψ) hpad_stab

/-- Iterated `|0⟩`-padding by `r` ancilla qubits: `|ψ⟩ ↦ |ψ⟩ ⊗ |0⟩^{⊗ r}`. -/
def padZeroStates {n : ℕ} : (r : ℕ) → QubitState n → QubitState (n + r)
  | 0, ψ => ψ
  | r + 1, ψ => padZeroState (padZeroStates r ψ)

theorem norm_padZeroStates {n : ℕ} (r : ℕ) (ψ : QubitState n) :
    ‖padZeroStates r ψ‖ = ‖ψ‖ := by
  induction r with
  | zero => rfl
  | succ r ih => simp [padZeroStates, norm_padZeroState, ih]

theorem weylExpect_padZeroStates {n : ℕ} (r : ℕ) (ψ : QubitState n) :
    weylExpect (padZeroStates r ψ) = weylExpect ψ := by
  induction r with
  | zero => rfl
  | succ r ih => simp [padZeroStates, weylExpect_padZeroState, ih]

theorem stabilizerFidelity_padZeroStates {n : ℕ} (r : ℕ) (ψ : QubitState n) :
    stabilizerFidelity (padZeroStates r ψ) = stabilizerFidelity ψ := by
  induction r with
  | zero => rfl
  | succ r ih => simp [padZeroStates, stabilizerFidelity_padZeroState, ih]

end PaddingInvariance

end Papers.arxiv_2410_21811
