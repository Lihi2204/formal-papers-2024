module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Foligno, Bruno Bertini,
   "Entanglement of Disjoint Intervals in Dual-Unitary Circuits: Exact Results",
   arXiv:2408.16750 (v3), https://arxiv.org/abs/2408.16750, DOI:
   https://doi.org/10.22331/q-2025-03-26-1678. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumChannel.UnitalEntropy
public import PaperLib.LinearAlgebra.Matrix.PositiveStochastic
public import Papers.arxiv_2408_16750.Defs

/-!
# Lightcone Reduction and Pyramid Recurrence for Dual-Unitary Brickwork Circuits

This module establishes the causal lightcone and brickwork pyramid recurrence for contiguous
interval reduced density matrices in periodic brickwork circuits initialized in nearest-neighbor
Bell pairs from `arXiv:2408.16750v3` under standard Lean axioms:

1. **Multipartite von Neumann entropy additivity** across Kronecker and `piKronecker` products of
   density matrices.
2. **Contiguous-interval reduced density matrices** and translation invariance on the periodic ring.
3. **Exact brickwork pyramid recurrence** `intervalReducedDensity_eq_pyramidIter` reducing the
   `n`-cell reduced density matrix at time `t` (`n + 2 * t ≤ L`) to `2 * t` iterations of
   `halfPyramidStep`.

## Source correspondence

* Brickwork reduced density matrix and causal lightcone: `\label{sec:entanglementdisjoint}`,
  `\label{eq:rmdinitial2}`.
-/

public section

namespace Papers.arxiv_2408_16750

open scoped Kronecker Matrix ComplexOrder

/-! ### 0. Multipartite Von Neumann Entropy and Pure-State Helpers -/

/-- Pure two-qudit Bell-pair density matrix $|\psi_0\rangle\langle \psi_0|$. -/
noncomputable def bellPairState (d : ℕ) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  Matrix.vecMulVec (bellPairVec d) (star (bellPairVec d))
theorem bellPairState_def (d : ℕ) :
    bellPairState d = Matrix.vecMulVec (bellPairVec d) (star (bellPairVec d)) := by rfl
@[simp] theorem bellPairState_apply (d : ℕ) (p q : Fin d × Fin d) :
    bellPairState d p q = bellPairVec d p * star (bellPairVec d q) := by rfl

/-- Entrywise formula for `bellPairState d`. -/
theorem bellPairState_eq_ite (d : ℕ) (p q : Fin d × Fin d) :
    bellPairState d p q = if p.1 = p.2 ∧ q.1 = q.2 then (d : ℂ)⁻¹ else 0 := by
  have hsq : (((Real.sqrt d : ℝ) : ℂ)⁻¹ * ((Real.sqrt d : ℝ) : ℂ)⁻¹) = (d : ℂ)⁻¹ := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv,
      Real.mul_self_sqrt (Nat.cast_nonneg d), Complex.ofReal_inv, Complex.ofReal_natCast]
  rw [bellPairState_apply, bellPairVec_apply, bellPairVec_apply]
  by_cases hp : p.1 = p.2 <;> by_cases hq : q.1 = q.2 <;> simp [hp, hq, hsq]

/-- The normalized Bell pair vector has unit `L²` norm for `1 ≤ d`. -/
theorem dotProduct_bellPairVec {d : ℕ} (hd : 1 ≤ d) :
    star (bellPairVec d) ⬝ᵥ bellPairVec d = 1 := by
  have h : (bellPairState d).trace = 1 := by
    simp only [Matrix.trace, Matrix.diag_apply, bellPairState_eq_ite d, and_self]
    rw [Fintype.sum_prod_type]
    simp_rw [show ∀ i : Fin d, (∑ j : Fin d, if i = j then (d : ℂ)⁻¹ else 0) = (d : ℂ)⁻¹ from
      fun _ ↦ by simp, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega))
  simpa [Matrix.trace, Matrix.diag_apply, bellPairState_apply, dotProduct, Pi.star_apply,
    mul_comm] using h

private lemma dotProduct_bellChainVec {L d : ℕ} (hd : 1 ≤ d) :
    star (bellChainVec L d) ⬝ᵥ bellChainVec L d = 1 := by
  change ∑ σ : CellConfig L d, star (bellChainVec L d σ) * bellChainVec L d σ = 1
  simp_rw [bellChainVec_apply, star_prod, ← Finset.prod_mul_distrib,
    ← (Fintype.prod_sum fun (_ : Fin L) (p : Fin d × Fin d) ↦
      star (bellPairVec d p) * bellPairVec d p),
    Finset.prod_const, Finset.card_fin, show ∑ p : Fin d × Fin d,
      star (bellPairVec d p) * bellPairVec d p = 1 from dotProduct_bellPairVec hd, one_pow]

private lemma isDensityMatrix_vecMulVec {α : Type*} [Fintype α]
    {ψ : α → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) : (Matrix.vecMulVec ψ (star ψ)).IsDensityMatrix := by
  let C : Matrix α (Fin 1) ℂ := Matrix.of fun p _ ↦ ψ p
  have heq : Matrix.vecMulVec ψ (star ψ) = Cᴴᴴ * Cᴴ := by
    ext p q; simp [C, Matrix.vecMulVec_apply, Matrix.mul_apply]
  refine Matrix.isDensityMatrix_iff.mpr ⟨heq ▸ Matrix.posSemidef_conjTranspose_mul_self Cᴴ, ?_⟩
  simpa [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply, dotProduct, Pi.star_apply,
    mul_comm] using hψ

/-- The pure Bell pair matrix is a density matrix for `1 ≤ d`. -/
theorem isDensityMatrix_bellPairState {d : ℕ} (hd : 1 ≤ d) :
    (bellPairState d).IsDensityMatrix :=
  bellPairState_def d ▸ isDensityMatrix_vecMulVec (dotProduct_bellPairVec hd)

/-- Von Neumann entropy is additive across Kronecker products of density matrices. -/
theorem vonNeumannEntropy_kronecker_of_isDensityMatrix {m n : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] {A : Matrix m m ℂ} {B : Matrix n n ℂ}
    (hA : A.IsDensityMatrix) (hB : B.IsDensityMatrix) :
    (A ⊗ₖ B).vonNeumannEntropy = A.vonNeumannEntropy + B.vonNeumannEntropy := by
  let UA := hA.isHermitian.eigenvectorUnitary
  let UB := hB.isHermitian.eigenvectorUnitary
  let W : Matrix (m × n) (m × n) ℂ := (UA : Matrix m m ℂ)ᴴ ⊗ₖ (UB : Matrix n n ℂ)ᴴ
  have hUA : (UA : Matrix m m ℂ) * (UA : Matrix m m ℂ)ᴴ = 1 := Unitary.coe_mul_star_self UA
  have hUB : (UB : Matrix n n ℂ) * (UB : Matrix n n ℂ)ᴴ = 1 := Unitary.coe_mul_star_self UB
  have hW : Wᴴ * W = 1 := by
    dsimp only [W]
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_conjTranspose, ← Matrix.mul_kronecker_mul, hUA, hUB,
      Matrix.one_kronecker_one]
  have hDA : (UA : Matrix m m ℂ)ᴴ * A * (UA : Matrix m m ℂ) =
      Matrix.diagonal (RCLike.ofReal ∘ hA.isHermitian.eigenvalues) := by
    have h := hA.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
    rwa [Unitary.conjStarAlgAut_star_apply, ← Unitary.coe_star] at h
  have hDB : (UB : Matrix n n ℂ)ᴴ * B * (UB : Matrix n n ℂ) =
      Matrix.diagonal (RCLike.ofReal ∘ hB.isHermitian.eigenvalues) := by
    have h := hB.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
    rwa [Unitary.conjStarAlgAut_star_apply, ← Unitary.coe_star] at h
  have hconj : W * (A ⊗ₖ B) * Wᴴ =
      ∑ p : m × n, (hA.isHermitian.eigenvalues p.1 * hB.isHermitian.eigenvalues p.2) •
        Matrix.single p p (1 : ℂ) := by
    dsimp only [W]
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_conjTranspose, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      hDA, hDB]
    ext p q; rw [Matrix.sum_apply]
    by_cases hpq : p = q
    · subst hpq
      rw [Finset.sum_eq_single p (fun r _ hr ↦ by simp [hr]) (by simp)]
      simp [Matrix.kroneckerMap_apply, RCLike.real_smul_eq_coe_mul]
    · rw [Finset.sum_eq_zero fun r _ ↦ by
        simp only [Matrix.smul_apply, Matrix.single_apply, RCLike.real_smul_eq_coe_mul, mul_ite,
          mul_one, mul_zero]
        exact ite_eq_right_iff.mpr fun h ↦ absurd (h.1.symm.trans h.2) hpq]
      rcases p with ⟨p₁, p₂⟩; rcases q with ⟨q₁, q₂⟩
      by_cases h1 : p₁ = q₁
      · have h2 : p₂ ≠ q₂ := fun h2 ↦ hpq (Prod.ext h1 h2)
        simp [Matrix.kroneckerMap_apply, h2]
      · simp [Matrix.kroneckerMap_apply, h1]
  have hsumA : ∑ i : m, hA.isHermitian.eigenvalues i = 1 := by
    simpa [hA.isHermitian.trace_eq_sum_eigenvalues] using hA.re_trace
  have hsumB : ∑ j : n, hB.isHermitian.eigenvalues j = 1 := by
    simpa [hB.isHermitian.trace_eq_sum_eigenvalues] using hB.re_trace
  rw [← Matrix.vonNeumannEntropy_conj_of_conjTranspose_mul_self hW (A ⊗ₖ B), hconj,
    (Matrix.isCompleteOrthProjFamily_single (m × n)).vonNeumannEntropy_sum_smul]
  have htr1 : ∀ p : m × n, RCLike.re (Matrix.single p p (1 : ℂ)).trace = 1 := fun p ↦ by
    rw [Matrix.trace, Finset.sum_eq_single p
      (fun q _ hq ↦ by simp [Ne.symm hq]) (by simp)]
    simp
  simp_rw [htr1, mul_one]
  rw [Fintype.sum_prod_type]
  simp_rw [Real.negMulLog_mul, Finset.sum_add_distrib, ← Finset.sum_mul, hsumB, one_mul,
    ← Finset.mul_sum]
  rw [← Finset.sum_mul, hsumA, one_mul, hA.isHermitian.vonNeumannEntropy_eq_sum_negMulLog,
    hB.isHermitian.vonNeumannEntropy_eq_sum_negMulLog]

/-- Kronecker product of two density matrices is a density matrix. -/
theorem isDensityMatrix_kronecker {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m m ℂ} {B : Matrix n n ℂ}
    (hA : A.IsDensityMatrix) (hB : B.IsDensityMatrix) : (A ⊗ₖ B).IsDensityMatrix :=
  Matrix.isDensityMatrix_iff.mpr ⟨hA.posSemidef.kronecker hB.posSemidef,
    by rw [Matrix.trace_kronecker, hA.trace, hB.trace, one_mul]⟩

/-- Finite `piKronecker` product of density matrices is a density matrix. -/
theorem isDensityMatrix_piKronecker {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] {M : ∀ i, Matrix (α i) (α i) ℂ}
    (hM : ∀ i, (M i).IsDensityMatrix) : (Matrix.piKronecker M).IsDensityMatrix :=
  Matrix.isDensityMatrix_iff.mpr ⟨Matrix.PosSemidef.piKronecker fun i ↦ (hM i).posSemidef,
    by rw [Matrix.trace_piKronecker]; exact Finset.prod_eq_one fun i _ ↦ (hM i).trace⟩

/-- Von Neumann entropy is additive across finite `piKronecker` tensor products of density
matrices. -/
theorem vonNeumannEntropy_piKronecker_of_isDensityMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    {M : ∀ i, Matrix (α i) (α i) ℂ} (hM : ∀ i, (M i).IsDensityMatrix) :
    (Matrix.piKronecker M).vonNeumannEntropy = ∑ i : ι, (M i).vonNeumannEntropy := by
  induction hn : Fintype.card ι generalizing ι with
  | zero =>
    have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hn
    have h1 : Matrix.piKronecker M = 1 := by
      ext σ τ; simp [Matrix.piKronecker_apply, Matrix.one_apply, Subsingleton.elim σ τ]
    rw [h1, Matrix.vonNeumannEntropy_one]; simp
  | succ k ih =>
    obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card ι)
    have hperm : (Matrix.sitePerm i₀ (Matrix.piKronecker M)).vonNeumannEntropy =
        (Matrix.piKronecker M).vonNeumannEntropy := by
      rw [Matrix.sitePerm_def, Matrix.vonNeumannEntropy_submatrix_equiv]
    rw [← hperm, Matrix.sitePerm_piKronecker,
      vonNeumannEntropy_kronecker_of_isDensityMatrix
        (isDensityMatrix_piKronecker fun j ↦ hM j.1) (hM i₀),
      ih (fun j ↦ hM j.1) (by rw [Fintype.card_subtype_compl, hn]; simp),
      Fintype.sum_eq_add_sum_subtype_ne _ i₀, add_comm]

/-- A unit-norm pure state `ψ ⊗ ψ*` has zero von Neumann entropy. -/
theorem vonNeumannEntropy_vecMulVec_eq_zero {α : Type*} [Fintype α] [DecidableEq α]
    {ψ : α → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) :
    (Matrix.vecMulVec ψ (star ψ)).vonNeumannEntropy = 0 := by
  let W : Matrix α (Fin 1) ℂ := Matrix.of fun i _ ↦ ψ i
  have hW : Wᴴ * W = 1 := by
    ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simpa [W, Matrix.mul_apply, dotProduct, Pi.star_apply] using hψ
  have hconj : W * (1 : Matrix (Fin 1) (Fin 1) ℂ) * Wᴴ = Matrix.vecMulVec ψ (star ψ) := by
    ext i j; simp [W, Matrix.mul_apply, Matrix.vecMulVec_apply]
  rw [← hconj, Matrix.vonNeumannEntropy_conj_of_conjTranspose_mul_self hW,
    Matrix.vonNeumannEntropy_one]

/-- Tensor power of `d⁻¹ • 1` on `Fin k → Fin d` equals `(d ^ k)⁻¹ • 1`. -/
theorem piKronecker_inv_smul_one {d : ℕ} (k : ℕ) :
    (Matrix.piKronecker fun _ : Fin k ↦ (d : ℝ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℂ)) =
      ((d : ℝ) ^ k)⁻¹ • (1 : Matrix (Fin k → Fin d) (Fin k → Fin d) ℂ) := by
  ext σ τ
  simp only [Matrix.piKronecker_apply, Matrix.smul_apply, Matrix.one_apply,
    RCLike.real_smul_eq_coe_mul]
  by_cases h : σ = τ
  · subst h; simp [Finset.prod_const]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    simp only [h, ↓reduceIte, mul_zero]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-! ### 1. Single-Interval Lightcone Reduction and Exact Entropy -/

/-- Contiguous interval of `n` unit cells starting at `a` on the periodic ring `Fin L`. -/
def intervalCells (L a n : ℕ) : Finset (Fin L) :=
  Finset.univ.filter fun m : Fin L ↦ (m.1 + L - a % L) % L < n
theorem intervalCells_def (L a n : ℕ) :
    intervalCells L a n = Finset.univ.filter fun m : Fin L ↦ (m.1 + L - a % L) % L < n := by rfl
@[simp] theorem mem_intervalCells_iff {L a n : ℕ} {m : Fin L} :
    m ∈ intervalCells L a n ↔ (m.1 + L - a % L) % L < n := by simp [intervalCells_def]

/-- Non-wrapping membership characterization for `intervalCells L a n` when `a + n ≤ L`. -/
theorem mem_intervalCells_of_add_le {L a n : ℕ} (hL : a + n ≤ L) (m : Fin L) :
    m ∈ intervalCells L a n ↔ a ≤ m.1 ∧ m.1 < a + n := by
  rw [mem_intervalCells_iff]
  by_cases hn : n = 0
  · subst hn; omega
  · rw [Nat.mod_eq_of_lt (by omega : a < L)]
    by_cases ham : a ≤ m.1
    · rw [show m.1 + L - a = (m.1 - a) + L by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]; omega
    · rw [Nat.mod_eq_of_lt (by omega)]; omega

private lemma mod_add_sub_mod {L : ℕ} [NeZero L] (a r : ℕ) (hr : r < L) :
    ((a + r) % L + L - a % L) % L = r := by
  have hL := NeZero.pos L
  have ha := Nat.mod_lt a hL
  rw [Nat.add_mod, Nat.mod_eq_of_lt hr]
  by_cases hw : a % L + r < L
  · rw [Nat.mod_eq_of_lt hw, show a % L + r + L - a % L = r + L by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hr]
  · have hsub : (a % L + r) % L = a % L + r - L := by
      conv_lhs => rw [show a % L + r = (a % L + r - L) + L by omega]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hsub, show a % L + r - L + L - a % L = r by omega, Nat.mod_eq_of_lt hr]

private lemma add_mod_sub_mod {L : ℕ} [NeZero L] (a m : ℕ) (hm : m < L) :
    (a + (m + L - a % L) % L) % L = m := by
  have hL := NeZero.pos L
  have ha := Nat.mod_lt a hL
  rw [Nat.add_mod a, Nat.mod_mod]
  by_cases hge : a % L ≤ m
  · have hr : (m + L - a % L) % L = m - a % L := by
      conv_lhs => rw [show m + L - a % L = (m - a % L) + L by omega]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hr, show a % L + (m - a % L) = m by omega, Nat.mod_eq_of_lt hm]
  · rw [Nat.mod_eq_of_lt (by omega : m + L - a % L < L),
      show a % L + (m + L - a % L) = m + L by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hm]

/-- Canonical order-preserving equivalence `Fin n ≃ intervalCells L a n` when `n ≤ L`. -/
def intervalFinEquiv {L : ℕ} [NeZero L] (a : ℕ) {n : ℕ} (hn : n ≤ L) :
    Fin n ≃ intervalCells L a n where
  toFun k := ⟨⟨(a + k.1) % L, Nat.mod_lt _ (NeZero.pos L)⟩, by
    rw [mem_intervalCells_iff]; change ((a + k.1) % L + L - a % L) % L < n
    rw [mod_add_sub_mod a k.1 (by omega)]; exact k.2⟩
  invFun m := ⟨(m.1.1 + L - a % L) % L, mem_intervalCells_iff.mp m.2⟩
  left_inv k := Fin.ext <| by dsimp only; exact mod_add_sub_mod a k.1 (by omega)
  right_inv m := by ext; dsimp only; exact add_mod_sub_mod a m.1.1 m.1.2
@[simp] theorem intervalFinEquiv_symm_apply {L : ℕ} [NeZero L] (a : ℕ) {n : ℕ} (hn : n ≤ L)
    (m : intervalCells L a n) :
    ((intervalFinEquiv a hn).symm m).1 = (m.1.1 + L - a % L) % L := by rfl

/-- Cardinality of `intervalCells L a n` when `n ≤ L`. -/
theorem card_intervalCells {L : ℕ} [NeZero L] (a : ℕ) {n : ℕ} (hn : n ≤ L) :
    (intervalCells L a n).card = n := by
  rw [← Fintype.card_coe]
  exact (Fintype.card_congr (intervalFinEquiv a hn)).symm.trans (Fintype.card_fin n)

/-- Reduced density matrix on `intervalCells L a n` after `t` brickwork Floquet steps. -/
noncomputable def intervalReducedDensity {d : ℕ}
    (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (L : ℕ) [NeZero L] (a n t : ℕ) :
    Matrix (intervalCells L a n → Fin d × Fin d) (intervalCells L a n → Fin d × Fin d) ℂ :=
  TauCeti.QuantumSpin.partialTrace (Finset.subset_univ (intervalCells L a n))
    ((Matrix.vecMulVec (circuitStateVec U L t) (star (circuitStateVec U L t))).submatrix
      (univCellEquiv L d) (univCellEquiv L d))
theorem intervalReducedDensity_def {d : ℕ}
    (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (L : ℕ) [NeZero L] (a n t : ℕ) :
    intervalReducedDensity U L a n t =
      TauCeti.QuantumSpin.partialTrace (Finset.subset_univ (intervalCells L a n))
        ((Matrix.vecMulVec (circuitStateVec U L t) (star (circuitStateVec U L t))).submatrix
          (univCellEquiv L d) (univCellEquiv L d)) := by rfl

/-- The single-interval reduced density matrix is a valid density matrix when `d ≥ 1` and `U` is
unitary. -/
theorem isDensityMatrix_intervalReducedDensity {d : ℕ} (hd : 1 ≤ d)
    {U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin d × Fin d) ℂ) (L : ℕ) [NeZero L] (a n t : ℕ) :
    (intervalReducedDensity U L a n t).IsDensityMatrix := by
  have hUU : (circuitStepMatrix U L ^ t)ᴴ * (circuitStepMatrix U L ^ t) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff'.mp (pow_mem (circuitStepMatrix_mem_unitaryGroup hU L) t)
  have hnorm : star (circuitStateVec U L t) ⬝ᵥ circuitStateVec U L t = 1 := by
    rw [circuitStateVec_def, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      hUU, Matrix.vecMul_one]; exact dotProduct_bellChainVec hd
  have hpure :
      ((Matrix.vecMulVec (circuitStateVec U L t) (star (circuitStateVec U L t))).submatrix
        (univCellEquiv L d) (univCellEquiv L d)).IsDensityMatrix :=
    (Matrix.isDensityMatrix_submatrix_equiv (univCellEquiv L d)).mpr
      (isDensityMatrix_vecMulVec hnorm)
  exact Matrix.isDensityMatrix_iff.mpr ⟨hpure.posSemidef.quantumSpinPartialTrace _,
    (TauCeti.QuantumSpin.trace_partialTrace _ _).trans hpure.trace⟩

/-! #### 1.1 Cyclic Ring Translation Symmetry and Open-Chain Pyramid Operators -/

private def ringCellShift (L : ℕ) [NeZero L] (s : ℕ) : Fin L ≃ Fin L where
  toFun m := ⟨(m.1 + s) % L, Nat.mod_lt _ (NeZero.pos L)⟩
  invFun m := ⟨(m.1 + (L - s % L)) % L, Nat.mod_lt _ (NeZero.pos L)⟩
  left_inv m := Fin.ext <| by
    dsimp only; have hL := NeZero.pos L; have := Nat.mod_lt s hL
    have hdiv : L * (s / L) + s % L = s := Nat.div_add_mod s L
    rw [Nat.add_mod ((m.1 + s) % L), Nat.mod_mod, ← Nat.add_mod,
      show m.1 + s + (L - s % L) = m.1 + L * (s / L) + L by omega,
      Nat.add_mod_right, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt m.2]
  right_inv m := Fin.ext <| by
    dsimp only; have hL := NeZero.pos L; have := Nat.mod_lt s hL
    have hdiv : L * (s / L) + s % L = s := Nat.div_add_mod s L
    rw [Nat.add_mod _ s, Nat.mod_mod, ← Nat.add_mod,
      show m.1 + (L - s % L) + s = m.1 + L * (s / L) + L by omega,
      Nat.add_mod_right, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt m.2]

private lemma halfShiftEquiv_comp_ringCellShift (L d : ℕ) [NeZero L] (s : ℕ)
    (ρ : CellConfig L d) :
    halfShiftEquiv L d (ρ ∘ ringCellShift L s) = halfShiftEquiv L d ρ ∘ ringCellShift L s := by
  funext m; simp only [halfShiftEquiv_apply, Function.comp_apply, ringCellShift, Equiv.coe_fn_mk]
  congr 1; exact congrArg (fun k : Fin L ↦ (ρ k).1) <| Fin.ext <| by
    dsimp only; rw [Nat.mod_add_mod, Nat.add_mod _ 1, Nat.mod_mod, ← Nat.add_mod]
    exact congrArg (· % L) (Nat.add_right_comm m.1 1 s)

private lemma evenLayerMatrix_mulVec_comp_shift {d : ℕ}
    (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (L : ℕ) [NeZero L] (s : ℕ)
    (ψ : CellConfig L d → ℂ) (σ : CellConfig L d) :
    (evenLayerMatrix U L *ᵥ (fun τ ↦ ψ (τ ∘ ringCellShift L s))) σ =
      (evenLayerMatrix U L *ᵥ ψ) (σ ∘ ringCellShift L s) := by
  simp only [Matrix.mulVec, dotProduct, evenLayerMatrix_apply, Function.comp_apply]
  rw [← (Equiv.arrowCongr (ringCellShift L s) (Equiv.refl _)).sum_comp]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  have h1 : (Equiv.arrowCongr (ringCellShift L s) (Equiv.refl _) τ) =
      τ ∘ (ringCellShift L s).symm := rfl
  rw [h1]; congr 1
  · rw [← (ringCellShift L s).prod_comp]
    exact Finset.prod_congr rfl fun m _ ↦ by
      simp only [Function.comp_apply, Equiv.symm_apply_apply]
  · exact congrArg ψ (funext fun m ↦ by simp only [Function.comp_apply, Equiv.symm_apply_apply])

private lemma circuitStateVec_comp_ringCellShift {d : ℕ}
    (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (L : ℕ) [NeZero L] (s t : ℕ)
    (σ : CellConfig L d) :
    circuitStateVec U L t (σ ∘ ringCellShift L s) = circuitStateVec U L t σ := by
  induction t generalizing σ with
  | zero =>
    simp only [circuitStateVec_def, pow_zero, Matrix.one_mulVec, bellChainVec_apply,
      Function.comp_apply]
    exact (ringCellShift L s).prod_comp fun m ↦ bellPairVec d (σ m)
  | succ t ih =>
    have heq : ∀ φ, (oddLayerMatrix U L *ᵥ φ) =
        (evenLayerMatrix U L *ᵥ (fun ν ↦ φ ((halfShiftEquiv L d).symm ν))) ∘
          halfShiftEquiv L d := fun φ ↦ by
      funext ν; simp only [Matrix.mulVec, dotProduct, oddLayerMatrix_apply, Function.comp_apply]
      rw [← (halfShiftEquiv L d).symm.sum_comp]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp
    have hcomm :
        (fun ν ↦ circuitStateVec U L t ((halfShiftEquiv L d).symm (ν ∘ ringCellShift L s))) =
        fun ν ↦ circuitStateVec U L t ((halfShiftEquiv L d).symm ν) := by
      funext ν
      have h1 : (halfShiftEquiv L d).symm (ν ∘ ringCellShift L s) =
          (halfShiftEquiv L d).symm ν ∘ ringCellShift L s := (halfShiftEquiv L d).injective <| by
        rw [Equiv.apply_symm_apply, halfShiftEquiv_comp_ringCellShift, Equiv.apply_symm_apply]
      rw [h1, ih]
    have hodd : ∀ ρ : CellConfig L d,
        (oddLayerMatrix U L *ᵥ circuitStateVec U L t) (ρ ∘ ringCellShift L s) =
          (oddLayerMatrix U L *ᵥ circuitStateVec U L t) ρ := fun ρ ↦ by
      rw [heq, Function.comp_apply, halfShiftEquiv_comp_ringCellShift,
        ← evenLayerMatrix_mulVec_comp_shift, hcomm]; rfl
    rw [circuitStateVec_def, pow_succ', ← Matrix.mulVec_mulVec, ← circuitStateVec_def,
      circuitStepMatrix_def, ← Matrix.mulVec_mulVec, ← evenLayerMatrix_mulVec_comp_shift]
    exact congrArg (fun f ↦ (evenLayerMatrix U L *ᵥ f) σ) (funext hodd)

private lemma intervalReducedDensity_eq_zero_shift {d L : ℕ} [NeZero L]
    (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (a : ℕ) {n : ℕ} (hn : n ≤ L) (t : ℕ) :
    (intervalReducedDensity U L a n t).submatrix
        (Equiv.arrowCongr (intervalFinEquiv (L := L) a hn) (Equiv.refl (Fin d × Fin d)))
        (Equiv.arrowCongr (intervalFinEquiv (L := L) a hn) (Equiv.refl (Fin d × Fin d))) =
      (intervalReducedDensity U L 0 n t).submatrix
        (Equiv.arrowCongr (intervalFinEquiv (L := L) 0 hn) (Equiv.refl (Fin d × Fin d)))
        (Equiv.arrowCongr (intervalFinEquiv (L := L) 0 hn) (Equiv.refl (Fin d × Fin d))) := by
  set S₀ := intervalCells L 0 n
  set Sa := intervalCells L a n
  have hmem : ∀ m : Fin L, m ∈ Sa ↔ (ringCellShift L a).symm m ∈ S₀ := fun m ↦ by
    rw [mem_intervalCells_iff, mem_intervalCells_of_add_le (a := 0) (n := n) (by omega)]
    have ha := (Nat.mod_lt a (NeZero.pos L)).le
    simp only [ringCellShift, Equiv.coe_fn_symm_mk, Nat.zero_le, zero_add, true_and]
    rw [Nat.add_sub_assoc ha]
  ext σ₀ τ₀
  simp only [Matrix.submatrix_apply, intervalReducedDensity_def,
    TauCeti.QuantumSpin.partialTrace_apply, Matrix.vecMulVec_apply, Pi.star_apply]
  let eC : ({i : ↥(Finset.univ : Finset (Fin L)) // (i : Fin L) ∉ S₀} → Fin d × Fin d) ≃
      ({i : ↥(Finset.univ : Finset (Fin L)) // (i : Fin L) ∉ Sa} → Fin d × Fin d) :=
    { toFun := fun ζ j ↦ ζ ⟨⟨(ringCellShift L a).symm j.1.1, Finset.mem_univ _⟩,
        mt (hmem j.1.1).mpr j.2⟩
      invFun := fun ζ j ↦ ζ ⟨⟨ringCellShift L a j.1.1, Finset.mem_univ _⟩, fun h ↦
        j.2 (by simpa using (hmem _).mp h)⟩
      left_inv := fun ζ ↦ by funext j; apply congrArg ζ; ext; simp
      right_inv := fun ζ ↦ by funext j; apply congrArg ζ; ext; simp }
  rw [← eC.sum_comp]
  refine Finset.sum_congr rfl fun ζ _ ↦ ?_
  have hcfg : ∀ ρ₀ : CellConfig n d,
      univCellEquiv L d ((TauCeti.QuantumSpin.configurationEquiv (Finset.subset_univ Sa)).symm
        (Equiv.arrowCongr (intervalFinEquiv (L := L) a hn) (Equiv.refl _) ρ₀, eC ζ)) =
      univCellEquiv L d ((TauCeti.QuantumSpin.configurationEquiv (Finset.subset_univ S₀)).symm
        (Equiv.arrowCongr (intervalFinEquiv (L := L) 0 hn) (Equiv.refl _) ρ₀, ζ)) ∘
          (ringCellShift L a).symm := fun ρ₀ ↦ by
    funext m; simp only [Function.comp_apply, univCellEquiv_apply]
    by_cases hm : (ringCellShift L a).symm m ∈ S₀
    · rw [TauCeti.QuantumSpin.configurationEquiv_symm_apply_of_mem _ _ ((hmem m).mpr hm),
        TauCeti.QuantumSpin.configurationEquiv_symm_apply_of_mem _ _ hm]
      apply congrArg ρ₀; apply Fin.ext
      dsimp only [Equiv.coe_fn_symm_mk, intervalFinEquiv, ringCellShift]
      have ha := (Nat.mod_lt a (NeZero.pos L)).le
      rw [Nat.zero_mod, Nat.sub_zero, Nat.add_mod_right,
        Nat.mod_eq_of_lt (Nat.mod_lt _ (NeZero.pos L)), Nat.add_sub_assoc ha]
    · rw [TauCeti.QuantumSpin.configurationEquiv_symm_apply_of_notMem _ _ (mt (hmem m).mp hm),
        TauCeti.QuantumSpin.configurationEquiv_symm_apply_of_notMem _ _ hm]; rfl
  have hinv : ∀ φ : CellConfig L d,
      circuitStateVec U L t (φ ∘ (ringCellShift L a).symm) = circuitStateVec U L t φ := fun φ ↦ by
    simpa [Function.comp_assoc] using
      (circuitStateVec_comp_ringCellShift U L a t (φ ∘ (ringCellShift L a).symm)).symm
  rw [hcfg σ₀, hcfg τ₀, hinv, hinv]

/-- Equivalence splitting an `(n + 1)`-cell chain into `n` inner half-shifted pairs and the two
outer boundary qudits `((σ 0).1, (σ (Fin.last n)).2)`. -/
def innerShiftEquiv (α : Type*) (n : ℕ) :
    (Fin (n + 1) → α × α) ≃ (Fin n → α × α) × (α × α) where
  toFun σ := (fun i ↦ ((σ i.castSucc).2, (σ i.succ).1), ((σ 0).1, (σ (Fin.last n)).2))
  invFun p k :=
    (if _ : k.1 = 0 then p.2.1 else (p.1 ⟨k.1 - 1, by omega⟩).2,
     if _ : k.1 = n then p.2.2 else (p.1 ⟨k.1, by omega⟩).1)
  left_inv σ := by
    funext k; ext <;> dsimp only
    · split_ifs with hk0
      · exact congrArg Prod.fst (congrArg σ (Fin.ext hk0.symm))
      · exact congrArg Prod.fst (congrArg σ (Fin.ext (by dsimp; omega)))
    · split_ifs with hkn
      · exact congrArg Prod.snd (congrArg σ (Fin.ext hkn.symm))
      · rfl
  right_inv := by
    rintro ⟨τ, a, b⟩
    refine Prod.ext ?_ (Prod.ext (by simp) (by simp))
    funext i; ext <;> dsimp only
    · split_ifs with h
      · exact absurd h (Nat.ne_of_lt i.isLt)
      · rfl
    · split_ifs with h
      · exact absurd h (Nat.succ_ne_zero i.1)
      · rfl

@[simp] theorem innerShiftEquiv_apply {α : Type*} (n : ℕ) (σ : Fin (n + 1) → α × α) :
    innerShiftEquiv α n σ =
      (fun i ↦ ((σ i.castSucc).2, (σ i.succ).1), ((σ 0).1, (σ (Fin.last n)).2)) := by rfl

@[simp] theorem innerShiftEquiv_symm_apply {α : Type*} (n : ℕ)
    (p : (Fin n → α × α) × (α × α)) (k : Fin (n + 1)) :
    (innerShiftEquiv α n).symm p k =
      (if _ : k.1 = 0 then p.2.1 else (p.1 ⟨k.1 - 1, by omega⟩).2,
       if _ : k.1 = n then p.2.2 else (p.1 ⟨k.1, by omega⟩).1) := by rfl

/-- Zero-cell formula for `(innerShiftEquiv α n).symm`. -/
theorem innerShiftEquiv_symm_zero {α : Type*} (n : ℕ) (p : (Fin n → α × α) × (α × α)) :
    (innerShiftEquiv α n).symm p 0 =
      (p.2.1, if h : (0 : ℕ) = n then p.2.2 else (p.1 ⟨0, Nat.pos_of_ne_zero (Ne.symm h)⟩).1) := by
  rfl

/-- Last-cell formula for `(innerShiftEquiv α n).symm`. -/
theorem innerShiftEquiv_symm_last {α : Type*} (n : ℕ) (p : (Fin n → α × α) × (α × α)) :
    (innerShiftEquiv α n).symm p (Fin.last n) =
      (if h : n = 0 then p.2.1
        else (p.1 ⟨n - 1, Nat.sub_lt (Nat.pos_of_ne_zero h) zero_lt_one⟩).2, p.2.2) := by
  ext <;> simp [innerShiftEquiv]

/-- Interior-cell formula for `(innerShiftEquiv α (n + 1)).symm`. -/
theorem innerShiftEquiv_symm_castSucc_succ {α : Type*} (n : ℕ)
    (p : (Fin (n + 1) → α × α) × (α × α)) (i : Fin n) :
    (innerShiftEquiv α (n + 1)).symm p i.castSucc.succ = (innerShiftEquiv α n p.1).1 i := by
  ext <;> dsimp only [innerShiftEquiv, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk]
  · simp only [Fin.val_succ, Fin.val_castSucc, add_eq_zero, one_ne_zero, and_false, ↓reduceDIte,
      Nat.add_sub_cancel]
    rfl
  · split_ifs with h
    · have hi := i.isLt; simp only [Fin.val_succ, Fin.val_castSucc] at h; omega
    · rfl

/-- Partial trace over the two outermost qudits of an `(n + 1)`-cell matrix. -/
noncomputable def traceOuter {d : ℕ} (n : ℕ)
    (X : Matrix (CellConfig (n + 1) d) (CellConfig (n + 1) d) ℂ) :
    Matrix (CellConfig n d) (CellConfig n d) ℂ :=
  Matrix.partialTraceRight
    (X.submatrix (innerShiftEquiv (Fin d) n).symm (innerShiftEquiv (Fin d) n).symm)
theorem traceOuter_def {d : ℕ} (n : ℕ)
    (X : Matrix (CellConfig (n + 1) d) (CellConfig (n + 1) d) ℂ) :
    traceOuter n X = Matrix.partialTraceRight
      (X.submatrix (innerShiftEquiv (Fin d) n).symm (innerShiftEquiv (Fin d) n).symm) := by rfl

/-- Single brickwork half-layer step: trace outer qudits and apply `evenLayerMatrix U n`. -/
noncomputable def halfPyramidStep {d : ℕ}
    (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (n : ℕ)
    (X : Matrix (CellConfig (n + 1) d) (CellConfig (n + 1) d) ℂ) :
    Matrix (CellConfig n d) (CellConfig n d) ℂ :=
  evenLayerMatrix U n * traceOuter n X * (evenLayerMatrix U n)ᴴ
theorem halfPyramidStep_def {d : ℕ}
    (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (n : ℕ)
    (X : Matrix (CellConfig (n + 1) d) (CellConfig (n + 1) d) ℂ) :
    halfPyramidStep U n X =
      evenLayerMatrix U n * traceOuter n X * (evenLayerMatrix U n)ᴴ := by rfl

private noncomputable def stepShrink {d : ℕ}
    (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (n : ℕ)
    (X : Matrix (CellConfig (n + 2) d) (CellConfig (n + 2) d) ℂ) :
    Matrix (CellConfig n d) (CellConfig n d) ℂ :=
  halfPyramidStep U n (halfPyramidStep U (n + 1) X)

private def splitRingIdxEquiv {L : ℕ} [NeZero L] (a : ℕ) {n : ℕ} (hn : n ≤ L) :
    Fin n ⊕ Fin (L - n) ≃ Fin L where
  toFun := Sum.elim (fun k ↦ ⟨(a + k.1) % L, Nat.mod_lt _ (NeZero.pos L)⟩)
    (fun j ↦ ⟨(a + n + j.1) % L, Nat.mod_lt _ (NeZero.pos L)⟩)
  invFun m :=
    let r := (m.1 + L - a % L) % L
    if hr : r < n then Sum.inl ⟨r, hr⟩
    else Sum.inr ⟨r - n, by have := Nat.mod_lt (m.1 + L - a % L) (NeZero.pos L); omega⟩
  left_inv := by
    rintro (k | j)
    · have hk := k.2
      have h : ((a + k.1) % L + L - a % L) % L = k.1 := mod_add_sub_mod a k.1 (by omega)
      change (if hr : ((a + k.1) % L + L - a % L) % L < n then _ else _) = Sum.inl k
      split_ifs with hr
      · exact congrArg Sum.inl (Fin.ext h)
      · omega
    · have hj := j.2
      have h : ((a + n + j.1) % L + L - a % L) % L = n + j.1 := by
        rw [Nat.add_assoc]; exact mod_add_sub_mod a (n + j.1) (by omega)
      change (if hr : ((a + n + j.1) % L + L - a % L) % L < n then _ else _) = Sum.inr j
      split_ifs with hr
      · omega
      · exact congrArg Sum.inr (Fin.ext (by dsimp; omega))
  right_inv m := by
    change Sum.elim _ _ (if hr : (m.1 + L - a % L) % L < n then Sum.inl _ else Sum.inr _) = m
    split_ifs with hr
    · exact Fin.ext (add_mod_sub_mod a m.1 m.2)
    · refine Fin.ext ?_
      change (a + n + ((m.1 + L - a % L) % L - n)) % L = m.1
      rw [Nat.add_assoc, show n + ((m.1 + L - a % L) % L - n) = (m.1 + L - a % L) % L by omega]
      exact add_mod_sub_mod a m.1 m.2

private def splitRingEquiv {L : ℕ} [NeZero L] (a : ℕ) {n : ℕ} (hn : n ≤ L) (α : Type*) :
    ((Fin n → α) × (Fin (L - n) → α)) ≃ (Fin L → α) :=
  (Equiv.sumArrowEquivProdArrow (Fin n) (Fin (L - n)) α).symm.trans
    (Equiv.arrowCongr (splitRingIdxEquiv a hn) (Equiv.refl α))

private lemma splitRingEquiv_apply {L : ℕ} [NeZero L] (a : ℕ) {n : ℕ} (hn : n ≤ L) {α : Type*}
    (p : (Fin n → α) × (Fin (L - n) → α)) (m : Fin L) :
    splitRingEquiv a hn α p m = Sum.elim p.1 p.2 ((splitRingIdxEquiv a hn).symm m) := rfl

private lemma partialTrace_eq_partialTraceRight_splitRing {d L : ℕ} [NeZero L]
    (a : ℕ) {n : ℕ} (hn : n ≤ L) (X : Matrix (CellConfig L d) (CellConfig L d) ℂ) :
    (TauCeti.QuantumSpin.partialTrace (Finset.subset_univ (intervalCells L a n))
      (X.submatrix (univCellEquiv L d) (univCellEquiv L d))).submatrix
        (Equiv.arrowCongr (intervalFinEquiv (L := L) a hn) (Equiv.refl (Fin d × Fin d)))
        (Equiv.arrowCongr (intervalFinEquiv (L := L) a hn) (Equiv.refl (Fin d × Fin d))) =
    Matrix.partialTraceRight
      (X.submatrix (splitRingEquiv a hn (Fin d × Fin d))
        (splitRingEquiv a hn (Fin d × Fin d))) := by
  set S := intervalCells L a n
  ext σ₀ τ₀
  simp only [Matrix.submatrix_apply, TauCeti.QuantumSpin.partialTrace_apply,
    Matrix.partialTraceRight_apply]
  let cEq : (Fin (L - n) → Fin d × Fin d) ≃
      ({i : ↥(Finset.univ : Finset (Fin L)) // (i : Fin L) ∉ S} → Fin d × Fin d) :=
    { toFun := fun η j ↦ η ⟨(j.1.1.1 + L - a % L) % L - n, by
        have := mt mem_intervalCells_iff.mpr j.2
        have := Nat.mod_lt (j.1.1.1 + L - a % L) (NeZero.pos L); omega⟩
      invFun := fun ζ k ↦ ζ ⟨⟨⟨(a + n + k.1) % L, Nat.mod_lt _ (NeZero.pos L)⟩,
        Finset.mem_univ _⟩, fun hm ↦ by
        have hk := k.2
        have h : ((a + n + k.1) % L + L - a % L) % L = n + k.1 := by
          rw [Nat.add_assoc]; exact mod_add_sub_mod a (n + k.1) (by omega)
        have hm' := mem_intervalCells_iff.mp hm
        change ((a + n + k.1) % L + L - a % L) % L < n at hm'
        omega⟩
      left_inv := fun η ↦ by
        funext k; apply congrArg η; apply Fin.ext; dsimp only
        have hk := k.2
        have h : ((a + n + k.1) % L + L - a % L) % L = n + k.1 := by
          rw [Nat.add_assoc]; exact mod_add_sub_mod a (n + k.1) (by omega)
        omega
      right_inv := fun ζ ↦ by
        funext j; apply congrArg ζ; ext; dsimp only
        have := mt mem_intervalCells_iff.mpr j.2
        have h := add_mod_sub_mod a j.1.1.1 j.1.1.2
        rwa [Nat.add_assoc, show n + ((j.1.1.1 + L - a % L) % L - n) =
          (j.1.1.1 + L - a % L) % L by omega] }
  rw [← cEq.sum_comp]
  refine Finset.sum_congr rfl fun η _ ↦ ?_
  have hcfg : ∀ ρ₀ : CellConfig n d,
      univCellEquiv L d ((TauCeti.QuantumSpin.configurationEquiv (Finset.subset_univ S)).symm
        (Equiv.arrowCongr (intervalFinEquiv (L := L) a hn) (Equiv.refl _) ρ₀, cEq η)) =
      splitRingEquiv a hn (Fin d × Fin d) (ρ₀, η) := fun ρ₀ ↦ by
    funext m; simp only [univCellEquiv_apply, splitRingEquiv_apply, splitRingIdxEquiv,
      Equiv.coe_fn_symm_mk]
    by_cases hm : m ∈ S
    · rw [TauCeti.QuantumSpin.configurationEquiv_symm_apply_of_mem _ _ hm]
      have hlt : (m.1 + L - a % L) % L < n := mem_intervalCells_iff.mp hm
      split_ifs; rfl
    · rw [TauCeti.QuantumSpin.configurationEquiv_symm_apply_of_notMem _ _ hm]
      have hge : ¬ ((m.1 + L - a % L) % L < n) := fun h ↦ hm (mem_intervalCells_iff.mpr h)
      split_ifs; rfl
  rw [hcfg σ₀, hcfg τ₀]

private lemma splitRingEquiv_inl {L : ℕ} [NeZero L] (a : ℕ) {n : ℕ} (hn : n ≤ L) {α : Type*}
    (p : (Fin n → α) × (Fin (L - n) → α)) (m : Fin L) (hm : (m.1 + L - a % L) % L < n) :
    splitRingEquiv a hn α p m = p.1 ⟨(m.1 + L - a % L) % L, hm⟩ := by
  simp only [splitRingEquiv_apply, splitRingIdxEquiv, Equiv.coe_fn_symm_mk]
  split_ifs; rfl

private lemma splitRingEquiv_inr {L : ℕ} [NeZero L] (a : ℕ) {n : ℕ} (hn : n ≤ L) {α : Type*}
    (p : (Fin n → α) × (Fin (L - n) → α)) (m : Fin L) (hm : ¬ ((m.1 + L - a % L) % L < n)) :
    splitRingEquiv a hn α p m =
      p.2 ⟨(m.1 + L - a % L) % L - n,
        by have := Nat.mod_lt (m.1 + L - a % L) (NeZero.pos L); omega⟩ := by
  simp only [splitRingEquiv_apply, splitRingIdxEquiv, Equiv.coe_fn_symm_mk]
  split_ifs; rfl

/-- Partial trace over the second factor cancels unitary conjugation on that factor. -/
theorem partialTraceRight_kronecker_conj_unitary {m n : Type*} [Fintype m]
    [Fintype n] [DecidableEq n] {W : Matrix n n ℂ} (hW : W ∈ Matrix.unitaryGroup n ℂ)
    (A : Matrix m m ℂ) (Z : Matrix (m × n) (m × n) ℂ) :
    Matrix.partialTraceRight ((A ⊗ₖ W) * Z * (A ⊗ₖ W)ᴴ) =
      A * Matrix.partialTraceRight Z * Aᴴ := by
  classical
  have hWW : Wᴴ * W = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hW
  have h1 : (A ⊗ₖ W) * Z * (A ⊗ₖ W)ᴴ =
      (A ⊗ₖ (1 : Matrix n n ℂ)) * (((1 : Matrix m m ℂ) ⊗ₖ W) * Z *
        ((1 : Matrix m m ℂ) ⊗ₖ Wᴴ)) * (Aᴴ ⊗ₖ (1 : Matrix n n ℂ)) := by
    rw [Matrix.conjTranspose_kronecker,
      show (A ⊗ₖ W) = (A ⊗ₖ (1 : Matrix n n ℂ)) * ((1 : Matrix m m ℂ) ⊗ₖ W) by
        rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul],
      show (Aᴴ ⊗ₖ Wᴴ) = ((1 : Matrix m m ℂ) ⊗ₖ Wᴴ) * (Aᴴ ⊗ₖ (1 : Matrix n n ℂ)) by
        rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]]
    simp only [Matrix.mul_assoc]
  rw [h1, Matrix.partialTraceRight_mul_kronecker_one, Matrix.partialTraceRight_kronecker_one_mul]
  congr 1; congr 1; ext i j
  let Zij : Matrix n n ℂ := Matrix.of fun a b ↦ Z (i, a) (j, b)
  have hL : Matrix.partialTraceRight (((1 : Matrix m m ℂ) ⊗ₖ W) * Z *
      ((1 : Matrix m m ℂ) ⊗ₖ Wᴴ)) i j = (W * Zij * Wᴴ).trace := by
    simp only [Matrix.partialTraceRight_apply, Matrix.mul_apply, Fintype.sum_prod_type,
      Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.trace, Matrix.diag_apply, Zij,
      Matrix.of_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_eq_single j
      (fun x₁ _ h ↦ Finset.sum_eq_zero fun x₂ _ ↦ by simp [h]) (by simp)]
    refine Finset.sum_congr rfl fun a₂ _ ↦ ?_
    rw [Finset.sum_eq_single i
      (fun x₁ _ h ↦ Finset.sum_eq_zero fun x₂ _ ↦ by simp [h.symm]) (by simp)]
    simp [Finset.sum_mul, mul_assoc]
  rw [hL, Matrix.trace_mul_cycle, hWW, Matrix.one_mul, Matrix.trace, Matrix.partialTraceRight_apply]
  simp [Matrix.diag_apply, Zij]

private lemma partialTrace_evenLayerMatrix_conj {d L : ℕ} [NeZero L]
    {U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin d × Fin d) ℂ)
    (a : ℕ) {n : ℕ} (hn : n ≤ L) (X : Matrix (CellConfig L d) (CellConfig L d) ℂ) :
    (TauCeti.QuantumSpin.partialTrace (Finset.subset_univ (intervalCells L a n))
      ((evenLayerMatrix U L * X * (evenLayerMatrix U L)ᴴ).submatrix
        (univCellEquiv L d) (univCellEquiv L d))).submatrix
          (Equiv.arrowCongr (intervalFinEquiv (L := L) a hn) (Equiv.refl (Fin d × Fin d)))
          (Equiv.arrowCongr (intervalFinEquiv (L := L) a hn) (Equiv.refl (Fin d × Fin d))) =
    evenLayerMatrix U n *
      (TauCeti.QuantumSpin.partialTrace (Finset.subset_univ (intervalCells L a n))
        (X.submatrix (univCellEquiv L d) (univCellEquiv L d))).submatrix
          (Equiv.arrowCongr (intervalFinEquiv (L := L) a hn) (Equiv.refl (Fin d × Fin d)))
          (Equiv.arrowCongr (intervalFinEquiv (L := L) a hn) (Equiv.refl (Fin d × Fin d))) *
      (evenLayerMatrix U n)ᴴ := by
  rw [partialTrace_eq_partialTraceRight_splitRing a hn,
    partialTrace_eq_partialTraceRight_splitRing a hn]
  set fullEq := splitRingEquiv a hn (Fin d × Fin d)
  have heven : (evenLayerMatrix U L).submatrix fullEq fullEq =
      evenLayerMatrix U n ⊗ₖ evenLayerMatrix U (L - n) := by
    ext ⟨σ₁, σ₂⟩ ⟨τ₁, τ₂⟩
    simp only [Matrix.submatrix_apply, evenLayerMatrix_apply, Matrix.kroneckerMap_apply]
    rw [← (splitRingIdxEquiv a hn).prod_comp, Fintype.prod_sum_type]
    congr 1 <;> refine Finset.prod_congr rfl fun k _ ↦ by simp [fullEq, splitRingEquiv_apply]
  have hct : ((evenLayerMatrix U L)ᴴ).submatrix fullEq fullEq =
      ((evenLayerMatrix U L).submatrix fullEq fullEq)ᴴ := by ext; simp
  rw [← Matrix.submatrix_mul_equiv (evenLayerMatrix U L * X) (evenLayerMatrix U L)ᴴ
      fullEq fullEq fullEq,
    ← Matrix.submatrix_mul_equiv (evenLayerMatrix U L) X fullEq fullEq fullEq, hct, heven]
  exact partialTraceRight_kronecker_conj_unitary
    (evenLayerMatrix_def U (L - n) ▸ Matrix.piKronecker_mem_unitaryGroup fun _ ↦ hU)
    (evenLayerMatrix U n) _

private lemma splitRingEquiv_cast_apply {L a n k : ℕ} [NeZero L] (hn : n ≤ L)
    (h : k = L - n) {α : Type*} (σ₀ : Fin n → α) (η : Fin k → α) (i : Fin L)
    (hi : ¬ ((i.1 + L - a % L) % L < n)) :
    splitRingEquiv a hn α
        (σ₀, Equiv.cast (congrArg (fun t ↦ Fin t → α) h) η) i =
      η ⟨(i.1 + L - a % L) % L - n, by
        have := Nat.mod_lt (i.1 + L - a % L) (NeZero.pos L); omega⟩ := by
  rw [splitRingEquiv_inr a hn _ i hi]; subst h; rfl

private lemma dite_of_pos {α : Type*} {P : Prop} [Decidable P] (h : P) (a : P → α) (b : ¬ P → α) :
    dite P a b = a h := by split_ifs; rfl

private lemma dite_of_neg {α : Type*} {P : Prop} [Decidable P] (h : ¬ P) (a : P → α)
    (b : ¬ P → α) : dite P a b = b h := by split_ifs; rfl

private lemma halfShift_splitRing_eq_one {d L : ℕ} [NeZero L] {n : ℕ} (hn : n + 1 ≤ L) :
    let k := L - (n + 1)
    have hk : k + 1 = L - n := by omega
    ∀ (σ₀ : CellConfig n d) (ab : Fin d × Fin d) (ζ : CellConfig k d),
      halfShiftEquiv L d (splitRingEquiv 1 (by omega : n ≤ L) (Fin d × Fin d)
        (σ₀, Equiv.cast (congrArg (fun m ↦ CellConfig m d) hk)
          ((innerShiftEquiv (Fin d) k).symm (ζ, ab.swap)))) =
      splitRingEquiv 0 hn (Fin d × Fin d) ((innerShiftEquiv (Fin d) n).symm (σ₀, ab), ζ) := by
  intro k hk σ₀ ⟨a, b⟩ ζ; funext m
  have hL_pos := NeZero.pos L
  have hm0 : (m.1 + L - 0 % L) % L = m.1 := by
    rw [Nat.zero_mod, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt m.2]
  have hsucc : ((m.1 + 1) % L + L - 1 % L) % L = m.1 := by
    have h' := mod_add_sub_mod 1 m.1 m.2; rwa [Nat.add_comm 1 m.1] at h'
  have hprev : (m.1 + L - 1 % L) % L = if m.1 = 0 then L - 1 else m.1 - 1 := by
    rcases (by omega : L = 1 ∨ 1 < L) with rfl | hL1
    · simp [Fin.eq_zero m]
    · rw [Nat.mod_eq_of_lt hL1]; split_ifs with hmz
      · rw [hmz, zero_add, Nat.mod_eq_of_lt (by omega)]
      · rw [show m.1 + L - 1 = (m.1 - 1) + L by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
  rw [halfShiftEquiv_apply]
  rcases (by omega : L = 1 ∨ 1 < L) with rfl | hL1
  · have hn0 : n = 0 := by omega
    subst hn0; have hmz : m.1 = 0 := congrArg Fin.val (Fin.eq_zero m)
    rw [splitRingEquiv_inl 0 hn _ m (by rw [hm0]; omega),
      splitRingEquiv_cast_apply (by omega) hk _ _ m (by omega),
      splitRingEquiv_cast_apply (by omega) hk _ _ ⟨(m.1 + 1) % 1, Nat.mod_lt _ hL_pos⟩ (by omega)]
    ext <;> dsimp only [innerShiftEquiv, Equiv.coe_fn_symm_mk, Prod.swap_prod_mk]
    · rw [dite_of_pos (by simp [k] : (m.1 + 1 - 1 % 1) % 1 - 0 = k),
        dite_of_pos (by simp : (m.1 + 1 - 0 % 1) % 1 = 0)]
    · rw [dite_of_pos (by simp : ((m.1 + 1) % 1 + 1 - 1 % 1) % 1 - 0 = 0),
        dite_of_pos (by simp : (m.1 + 1 - 0 % 1) % 1 = 0)]
  · have hm1_lt : (m.1 + 1) % L < L := Nat.mod_lt _ hL_pos
    by_cases hmlt : m.1 < n + 1
    · rw [splitRingEquiv_inl 0 hn _ m (by rw [hm0]; exact hmlt)]
      ext <;> dsimp only
      · by_cases hmz : m.1 = 0
        · have hr1 : (m.1 + L - 1 % L) % L = L - 1 := by
            rw [hprev]; exact ite_eq_left_iff.mpr fun h ↦ absurd hmz h
          rw [splitRingEquiv_cast_apply (by omega) hk _ _ m (by rw [hr1]; omega)]
          dsimp only [innerShiftEquiv, Equiv.coe_fn_symm_mk, Prod.swap_prod_mk]
          rw [dite_of_pos (by rw [hr1]; omega), dite_of_pos (by rw [hm0]; exact hmz)]
        · have hr1 : (m.1 + L - 1 % L) % L = m.1 - 1 := by rw [hprev]; simp [hmz]
          rw [splitRingEquiv_inl 1 (by omega) _ m (by rw [hr1]; omega)]
          dsimp only [innerShiftEquiv, Equiv.coe_fn_symm_mk]
          rw [dite_of_neg (by rw [hm0]; exact hmz)]
          exact congrArg (fun i ↦ (σ₀ i).2.1) (Fin.ext (by dsimp only; rw [hr1, hm0]))
      · by_cases hmn : m.1 = n
        · rw [splitRingEquiv_cast_apply (by omega) hk _ _ ⟨(m.1 + 1) % L, hm1_lt⟩
              (by dsimp only; rw [hsucc]; omega)]
          dsimp only [innerShiftEquiv, Equiv.coe_fn_symm_mk, Prod.swap_prod_mk]
          rw [dite_of_pos (by rw [hsucc]; omega), dite_of_pos (by rw [hm0]; exact hmn)]
        · rw [splitRingEquiv_inl 1 (by omega) _ ⟨(m.1 + 1) % L, hm1_lt⟩
              (by dsimp only; rw [hsucc]; omega)]
          dsimp only [innerShiftEquiv, Equiv.coe_fn_symm_mk]
          rw [dite_of_neg (by rw [hm0]; exact hmn)]
          exact congrArg (fun i ↦ (σ₀ i).1.1) (Fin.ext (by dsimp only; rw [hsucc, hm0]))
    · have hmz : m.1 ≠ 0 := by omega
      have hr1' : (m.1 + L - 1 % L) % L = m.1 - 1 := by rw [hprev]; simp [hmz]
      rw [splitRingEquiv_inr 0 hn _ m (by rw [hm0]; exact hmlt)]
      ext <;> dsimp only
      · rw [splitRingEquiv_cast_apply (by omega) hk _ _ m (by rw [hr1']; omega)]
        dsimp only [innerShiftEquiv, Equiv.coe_fn_symm_mk, Prod.swap_prod_mk]
        rw [dite_of_neg (by rw [hr1']; omega)]
        exact congrArg (fun i ↦ (ζ i).1.1) (Fin.ext (by dsimp only; rw [hr1', hm0]; omega))
      · rw [splitRingEquiv_cast_apply (by omega) hk _ _ ⟨(m.1 + 1) % L, hm1_lt⟩
            (by dsimp only; rw [hsucc]; omega)]
        dsimp only [innerShiftEquiv, Equiv.coe_fn_symm_mk, Prod.swap_prod_mk]
        rw [dite_of_neg (by rw [hsucc]; omega)]
        exact congrArg (fun i ↦ (ζ i).2.1) (Fin.ext (by dsimp only; rw [hsucc, hm0]; omega))

private lemma halfShift_symm_splitRing_eq_zero {d L : ℕ} [NeZero L] {n : ℕ} (hn : n + 2 ≤ L) :
    let k := L - (n + 2)
    have hk : k + 1 = L - (n + 1) := by omega
    ∀ (σ₀ : CellConfig (n + 1) d) (ab : Fin d × Fin d) (ζ : CellConfig k d),
      (halfShiftEquiv L d).symm (splitRingEquiv 0 (by omega : n + 1 ≤ L) (Fin d × Fin d)
        (σ₀, Equiv.cast (congrArg (fun m ↦ CellConfig m d) hk)
          ((innerShiftEquiv (Fin d) k).symm (ζ, ab.swap)))) =
      splitRingEquiv 0 hn (Fin d × Fin d)
        ((innerShiftEquiv (Fin d) (n + 1)).symm (σ₀, ab), ζ) := by
  intro k hk σ₀ ⟨a, b⟩ ζ; funext m
  have hmod0 : ∀ x : Fin L, (x.1 + L - 0 % L) % L = x.1 := fun x ↦ by
    rw [Nat.zero_mod, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt x.2]
  have hm0 := hmod0 m; have hL_pos := NeZero.pos L
  have hprev_lt : (m.1 + (L - 1)) % L < L := Nat.mod_lt _ hL_pos
  have hprev : ((m.1 + (L - 1)) % L + L - 0 % L) % L =
      if m.1 = 0 then L - 1 else m.1 - 1 := by
    rw [hmod0 ⟨(m.1 + (L - 1)) % L, hprev_lt⟩]; dsimp only; split_ifs with hmz
    · rw [hmz, zero_add, Nat.mod_eq_of_lt (by omega)]
    · rw [show m.1 + (L - 1) = (m.1 - 1) + L by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
  rw [halfShiftEquiv_symm_apply]
  by_cases hmlt : m.1 < n + 2
  · rw [splitRingEquiv_inl 0 hn _ m (by rw [hm0]; exact hmlt)]
    ext <;> dsimp only
    · by_cases hmz : m.1 = 0
      · have hp_z : ((m.1 + (L - 1)) % L + L - 0 % L) % L = L - 1 := by rw [hprev]; simp [hmz]
        rw [splitRingEquiv_cast_apply (by omega) hk _ _ ⟨(m.1 + (L - 1)) % L, hprev_lt⟩
            (by rw [hp_z]; omega)]
        dsimp only [innerShiftEquiv, Equiv.coe_fn_symm_mk, Prod.swap_prod_mk]
        rw [dite_of_pos (by rw [hp_z]; omega), dite_of_pos (by rw [hm0]; exact hmz)]
      · have hp_nz : ((m.1 + (L - 1)) % L + L - 0 % L) % L = m.1 - 1 := by rw [hprev]; simp [hmz]
        rw [splitRingEquiv_inl 0 (by omega) _ ⟨(m.1 + (L - 1)) % L, hprev_lt⟩
          (by rw [hp_nz]; omega)]
        dsimp only [innerShiftEquiv, Equiv.coe_fn_symm_mk]
        rw [dite_of_neg (by rw [hm0]; exact hmz)]
        exact congrArg (fun i ↦ (σ₀ i).2.1) (Fin.ext (by dsimp only; rw [hp_nz, hm0]))
    · by_cases hmn : m.1 = n + 1
      · rw [splitRingEquiv_cast_apply (by omega) hk _ _ m (by rw [hm0]; omega)]
        dsimp only [innerShiftEquiv, Equiv.coe_fn_symm_mk, Prod.swap_prod_mk]
        rw [dite_of_pos (by rw [hm0]; omega), dite_of_pos (by rw [hm0]; exact hmn)]
      · rw [splitRingEquiv_inl 0 (by omega) _ m (by rw [hm0]; omega)]
        dsimp only [innerShiftEquiv, Equiv.coe_fn_symm_mk]
        rw [dite_of_neg (by rw [hm0]; exact hmn)]
  · have hmz : m.1 ≠ 0 := by omega
    have hprev' : ((m.1 + (L - 1)) % L + L - 0 % L) % L = m.1 - 1 := by rw [hprev]; simp [hmz]
    rw [splitRingEquiv_inr 0 hn _ m (by rw [hm0]; exact hmlt)]
    ext <;> dsimp only
    · rw [splitRingEquiv_cast_apply (by omega) hk _ _ ⟨(m.1 + (L - 1)) % L, hprev_lt⟩
          (by rw [hprev']; omega)]
      dsimp only [innerShiftEquiv, Equiv.coe_fn_symm_mk, Prod.swap_prod_mk]
      rw [dite_of_neg (by rw [hprev']; omega)]
      exact congrArg (fun i ↦ (ζ i).1.1) (Fin.ext (by dsimp only; rw [hprev', hm0]; omega))
    · rw [splitRingEquiv_cast_apply (by omega) hk _ _ m (by rw [hm0]; omega)]
      dsimp only [innerShiftEquiv, Equiv.coe_fn_symm_mk, Prod.swap_prod_mk]
      rw [dite_of_neg (by rw [hm0]; omega)]
      exact congrArg (fun i ↦ (ζ i).2.1) (Fin.ext (by dsimp only; rw [hm0]; omega))

private lemma partialTrace_circuitStepMatrix_conj {d L : ℕ} [NeZero L]
    {U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin d × Fin d) ℂ)
    {n : ℕ} (hn : n + 2 ≤ L) (X : Matrix (CellConfig L d) (CellConfig L d) ℂ) :
    (TauCeti.QuantumSpin.partialTrace (Finset.subset_univ (intervalCells L 1 n))
      ((circuitStepMatrix U L * X * (circuitStepMatrix U L)ᴴ).submatrix
        (univCellEquiv L d) (univCellEquiv L d))).submatrix
          (Equiv.arrowCongr (intervalFinEquiv (L := L) 1 (by omega : n ≤ L)) (Equiv.refl _))
          (Equiv.arrowCongr (intervalFinEquiv (L := L) 1 (by omega : n ≤ L)) (Equiv.refl _)) =
    stepShrink U n
      ((TauCeti.QuantumSpin.partialTrace (Finset.subset_univ (intervalCells L 0 (n + 2)))
        (X.submatrix (univCellEquiv L d) (univCellEquiv L d))).submatrix
          (Equiv.arrowCongr (intervalFinEquiv (L := L) 0 hn) (Equiv.refl _))
          (Equiv.arrowCongr (intervalFinEquiv (L := L) 0 hn) (Equiv.refl _))) := by
  have hodd_conj : oddLayerMatrix U L * X * (oddLayerMatrix U L)ᴴ =
      (evenLayerMatrix U L *
        X.submatrix (halfShiftEquiv L d).symm (halfShiftEquiv L d).symm *
        (evenLayerMatrix U L)ᴴ).submatrix (halfShiftEquiv L d) (halfShiftEquiv L d) := by
    rw [oddLayerMatrix_def]
    have hct : ((evenLayerMatrix U L).submatrix (halfShiftEquiv L d) (halfShiftEquiv L d))ᴴ =
        (evenLayerMatrix U L)ᴴ.submatrix (halfShiftEquiv L d) (halfShiftEquiv L d) := by ext; simp
    have hX : X = (X.submatrix (halfShiftEquiv L d).symm (halfShiftEquiv L d).symm).submatrix
        (halfShiftEquiv L d) (halfShiftEquiv L d) := by ext; simp
    conv_lhs => rw [hX]
    rw [hct, Matrix.submatrix_mul_equiv (M := evenLayerMatrix U L)
        (e₂ := halfShiftEquiv L d),
      Matrix.submatrix_mul_equiv (M := evenLayerMatrix U L * _)
        (e₂ := halfShiftEquiv L d)]
  have hstep_conj : circuitStepMatrix U L * X * (circuitStepMatrix U L)ᴴ =
      evenLayerMatrix U L * (oddLayerMatrix U L * X * (oddLayerMatrix U L)ᴴ) *
        (evenLayerMatrix U L)ᴴ := by
    rw [circuitStepMatrix_def, Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
  have htr1 : ∀ Y : Matrix (CellConfig L d) (CellConfig L d) ℂ,
      (TauCeti.QuantumSpin.partialTrace (Finset.subset_univ (intervalCells L 1 n))
        ((Y.submatrix (halfShiftEquiv L d) (halfShiftEquiv L d)).submatrix
          (univCellEquiv L d) (univCellEquiv L d))).submatrix
            (Equiv.arrowCongr (intervalFinEquiv (L := L) 1 (by omega : n ≤ L)) (Equiv.refl _))
            (Equiv.arrowCongr (intervalFinEquiv (L := L) 1 (by omega : n ≤ L)) (Equiv.refl _)) =
      traceOuter n
        ((TauCeti.QuantumSpin.partialTrace (Finset.subset_univ (intervalCells L 0 (n + 1)))
          (Y.submatrix (univCellEquiv L d) (univCellEquiv L d))).submatrix
          (Equiv.arrowCongr (intervalFinEquiv (L := L) 0 (by omega)) (Equiv.refl _))
          (Equiv.arrowCongr (intervalFinEquiv (L := L) 0 (by omega)) (Equiv.refl _))) :=
    fun Y ↦ by
    rw [partialTrace_eq_partialTraceRight_splitRing 1 (by omega),
      partialTrace_eq_partialTraceRight_splitRing 0 (by omega)]
    ext σ₀ τ₀; simp only [traceOuter, Matrix.partialTraceRight_apply, Matrix.submatrix_apply]
    let k := L - (n + 1)
    have hk : k + 1 = L - n := by omega
    let envEq : (CellConfig k d × (Fin d × Fin d)) ≃ CellConfig (L - n) d :=
      (Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm (Fin d) (Fin d))).trans
        ((innerShiftEquiv (Fin d) k).symm.trans
          (Equiv.cast (congrArg (fun m ↦ CellConfig m d) hk)))
    rw [← envEq.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun ab _ ↦ Finset.sum_congr rfl fun ζ _ ↦ ?_
    change Y (halfShiftEquiv L d (splitRingEquiv 1 (by omega : n ≤ L) (Fin d × Fin d)
        (σ₀, Equiv.cast (congrArg (fun m ↦ CellConfig m d) hk)
          ((innerShiftEquiv (Fin d) k).symm (ζ, ab.swap)))))
      (halfShiftEquiv L d (splitRingEquiv 1 (by omega : n ≤ L) (Fin d × Fin d)
        (τ₀, Equiv.cast (congrArg (fun m ↦ CellConfig m d) hk)
          ((innerShiftEquiv (Fin d) k).symm (ζ, ab.swap))))) = _
    rw [halfShift_splitRing_eq_one (by omega : n + 1 ≤ L),
      halfShift_splitRing_eq_one (by omega : n + 1 ≤ L)]
  have htr2 :
      (TauCeti.QuantumSpin.partialTrace (Finset.subset_univ (intervalCells L 0 (n + 1)))
        ((X.submatrix (halfShiftEquiv L d).symm (halfShiftEquiv L d).symm).submatrix
          (univCellEquiv L d) (univCellEquiv L d))).submatrix
        (Equiv.arrowCongr (intervalFinEquiv (L := L) 0 (by omega)) (Equiv.refl _))
        (Equiv.arrowCongr (intervalFinEquiv (L := L) 0 (by omega)) (Equiv.refl _)) =
      traceOuter (n + 1)
        ((TauCeti.QuantumSpin.partialTrace (Finset.subset_univ (intervalCells L 0 (n + 2)))
          (X.submatrix (univCellEquiv L d) (univCellEquiv L d))).submatrix
            (Equiv.arrowCongr (intervalFinEquiv (L := L) 0 hn) (Equiv.refl _))
            (Equiv.arrowCongr (intervalFinEquiv (L := L) 0 hn) (Equiv.refl _))) := by
    rw [partialTrace_eq_partialTraceRight_splitRing 0 (by omega),
      partialTrace_eq_partialTraceRight_splitRing 0 hn]
    ext σ₀ τ₀; simp only [traceOuter, Matrix.partialTraceRight_apply, Matrix.submatrix_apply]
    let k := L - (n + 2)
    have hk : k + 1 = L - (n + 1) := by omega
    let envEq : (CellConfig k d × (Fin d × Fin d)) ≃ CellConfig (L - (n + 1)) d :=
      (Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm (Fin d) (Fin d))).trans
        ((innerShiftEquiv (Fin d) k).symm.trans
          (Equiv.cast (congrArg (fun m ↦ CellConfig m d) hk)))
    rw [← envEq.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun ab _ ↦ Finset.sum_congr rfl fun ζ _ ↦ ?_
    change X ((halfShiftEquiv L d).symm (splitRingEquiv 0 (by omega : n + 1 ≤ L) (Fin d × Fin d)
        (σ₀, Equiv.cast (congrArg (fun m ↦ CellConfig m d) hk)
          ((innerShiftEquiv (Fin d) k).symm (ζ, ab.swap)))))
      ((halfShiftEquiv L d).symm (splitRingEquiv 0 (by omega : n + 1 ≤ L) (Fin d × Fin d)
        (τ₀, Equiv.cast (congrArg (fun m ↦ CellConfig m d) hk)
          ((innerShiftEquiv (Fin d) k).symm (ζ, ab.swap))))) = _
    rw [halfShift_symm_splitRing_eq_zero hn, halfShift_symm_splitRing_eq_zero hn]
  rw [hstep_conj, partialTrace_evenLayerMatrix_conj hU 1 (by omega) _, hodd_conj, htr1,
    partialTrace_evenLayerMatrix_conj hU 0 (by omega) _, htr2]
  rfl

private lemma intervalReducedDensity_succ_eq_stepShrink {d : ℕ}
    {U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin d × Fin d) ℂ) {L : ℕ} [NeZero L]
    {n : ℕ} (hn : n + 2 ≤ L) (t : ℕ) :
    (intervalReducedDensity U L 0 n (t + 1)).submatrix
        (Equiv.arrowCongr (intervalFinEquiv (L := L) 0 (by omega : n ≤ L)) (Equiv.refl _))
        (Equiv.arrowCongr (intervalFinEquiv (L := L) 0 (by omega : n ≤ L)) (Equiv.refl _)) =
      stepShrink U n ((intervalReducedDensity U L 0 (n + 2) t).submatrix
        (Equiv.arrowCongr (intervalFinEquiv (L := L) 0 hn) (Equiv.refl _))
        (Equiv.arrowCongr (intervalFinEquiv (L := L) 0 hn) (Equiv.refl _))) := by
  rw [← intervalReducedDensity_eq_zero_shift U 1 (by omega : n ≤ L) (t + 1)]
  have hvec : Matrix.vecMulVec (circuitStateVec U L (t + 1))
      (star (circuitStateVec U L (t + 1))) =
      circuitStepMatrix U L *
        Matrix.vecMulVec (circuitStateVec U L t) (star (circuitStateVec U L t)) *
        (circuitStepMatrix U L)ᴴ := by
    have hst : circuitStateVec U L (t + 1) =
        circuitStepMatrix U L *ᵥ circuitStateVec U L t := by
      rw [circuitStateVec_def, pow_succ', ← Matrix.mulVec_mulVec, ← circuitStateVec_def]
    rw [hst]; ext σ τ
    simp only [Matrix.vecMulVec_apply, Pi.star_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.mulVec, dotProduct, star_sum, star_mul']
    simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ν _ ↦ Finset.sum_congr rfl fun μ _ ↦ by ring
  rw [intervalReducedDensity_def U L 1 n (t + 1), hvec]
  exact partialTrace_circuitStepMatrix_conj hU hn _

/-! #### 1.2 Exact Pyramid Evaluation via Dual-Unitary Peeling -/

/-- Iterated brickwork pyramid density matrix after `r` half-layers on `n` cells. -/
noncomputable def pyramidIter {d : ℕ}
    (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    ∀ (n _ : ℕ), Matrix (CellConfig n d) (CellConfig n d) ℂ
  | n, 0 => Matrix.piKronecker fun _ : Fin n ↦ bellPairState d
  | n, r + 1 => halfPyramidStep U n (pyramidIter U (n + 1) r)
@[simp] theorem pyramidIter_zero {d : ℕ} (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (n : ℕ) :
    pyramidIter U n 0 = Matrix.piKronecker fun _ : Fin n ↦ bellPairState d := by rfl
@[simp] theorem pyramidIter_succ {d : ℕ} (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (n r : ℕ) :
    pyramidIter U n (r + 1) = halfPyramidStep U n (pyramidIter U (n + 1) r) := by rfl

private lemma intervalReducedDensity_zero_eq_piKronecker {d : ℕ} (hd : 1 ≤ d)
    (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) {L : ℕ} [NeZero L]
    {n : ℕ} (hn : n ≤ L) :
    (intervalReducedDensity U L 0 n 0).submatrix
        (Equiv.arrowCongr (intervalFinEquiv (L := L) 0 hn) (Equiv.refl (Fin d × Fin d)))
        (Equiv.arrowCongr (intervalFinEquiv (L := L) 0 hn) (Equiv.refl (Fin d × Fin d))) =
      Matrix.piKronecker fun _ : Fin n ↦ bellPairState d := by
  rw [intervalReducedDensity_def, partialTrace_eq_partialTraceRight_splitRing 0 hn]
  ext σ₀ τ₀
  simp only [Matrix.partialTraceRight_apply, Matrix.submatrix_apply, circuitStateVec_def,
    pow_zero, Matrix.one_mulVec, Matrix.vecMulVec_apply, Pi.star_apply, bellChainVec_apply,
    Matrix.piKronecker_apply, bellPairState_apply]
  have hp : ∑ p : Fin d × Fin d, bellPairVec d p * star (bellPairVec d p) = 1 := by
    simpa [dotProduct, mul_comm] using dotProduct_bellPairVec hd
  have hsplit : ∀ ζ : CellConfig (L - n) d,
      (∏ m : Fin L, bellPairVec d (splitRingEquiv 0 hn (Fin d × Fin d) (σ₀, ζ) m)) *
        star (∏ m : Fin L, bellPairVec d (splitRingEquiv 0 hn (Fin d × Fin d) (τ₀, ζ) m)) =
      (∏ k : Fin n, bellPairVec d (σ₀ k) * star (bellPairVec d (τ₀ k))) *
        ∏ j : Fin (L - n), bellPairVec d (ζ j) * star (bellPairVec d (ζ j)) := fun ζ ↦ by
    rw [star_prod, ← Finset.prod_mul_distrib, ← (splitRingIdxEquiv 0 hn).prod_comp,
      Fintype.prod_sum_type]
    congr 1 <;> exact Finset.prod_congr rfl fun _ _ ↦ by simp [splitRingEquiv_apply]
  simp_rw [hsplit, ← Finset.mul_sum,
    ← (Fintype.prod_sum fun (_ : Fin (L - n)) (p : Fin d × Fin d) ↦
      bellPairVec d p * star (bellPairVec d p)),
    Finset.prod_const, hp, one_pow, mul_one]

/-- Exact reduction of a contiguous `n`-cell reduced density matrix at time `t`
(`n + 2 * t ≤ L`) to `pyramidIter U n (2 * t)`. -/
theorem intervalReducedDensity_eq_pyramidIter {d : ℕ} (hd : 1 ≤ d)
    {U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin d × Fin d) ℂ) {L : ℕ} [NeZero L]
    (a n t : ℕ) (hL : n + 2 * t ≤ L) :
    (intervalReducedDensity U L a n t).submatrix
        (Equiv.arrowCongr (intervalFinEquiv (L := L) a (by omega : n ≤ L)) (Equiv.refl _))
        (Equiv.arrowCongr (intervalFinEquiv (L := L) a (by omega : n ≤ L)) (Equiv.refl _)) =
      pyramidIter U n (2 * t) := by
  rw [intervalReducedDensity_eq_zero_shift U a (by omega : n ≤ L) t]
  induction t generalizing n with
  | zero => exact intervalReducedDensity_zero_eq_piKronecker hd U (by omega)
  | succ t ih =>
    rw [intervalReducedDensity_succ_eq_stepShrink hU (by omega : n + 2 ≤ L) t,
      ih (n + 2) (by omega), show 2 * (t + 1) = 2 * t + 2 by omega]
    rfl


end Papers.arxiv_2408_16750
