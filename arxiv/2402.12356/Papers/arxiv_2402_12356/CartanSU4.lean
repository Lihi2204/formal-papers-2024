module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Zindorf, Sougato Bose, "All You Need is
   pi: Quantum Computing with Hermitian Gates", arXiv:2402.12356,
   https://arxiv.org/abs/2402.12356, DOI: https://doi.org/10.22331/q-2025-12-02-1925. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_12356.Defs
import CslibFrontier.Computability.Circuit.Quantum.GateMatrix
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Quaternion.ComplexMatrix
import TauCeti.LinearAlgebra.CliffordAlgebra.RealForm.Basic
import TauCeti.LinearAlgebra.CliffordAlgebra.RealForm.Four
import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.Action
import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.Real.Basic
import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.Real.Four
import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic
import TauCeti.LinearAlgebra.QuadraticForm.SpecialOrthogonal.WeightedSumSquares

/-!
# Cartan KAK and 3-CNOT Decomposition of `SU(4)` (`su4_gen`)

This module provides a self-contained proof under standard Lean axioms of the optimal 3-CNOT
circuit decomposition (`qc:su4_gen`, `main.tex:752-759`, originally due to Shende–Markov–Bullock,
Vatan–Williams, and Vidal–Dawson) used as the starting point of Lemma 7 (`lem:SU4_pi_rot`).

## Main definitions

* `Papers.arxiv_2402_12356.magicBasis`: unitary Bell-state magic basis `M_q ∈ U(4)` aligned with
  `TauCeti.realCliffordFourZeroQuaternionEquiv` and `Quaternion.toComplexMatrix`.
* `Papers.arxiv_2402_12356.su4GenGate`: the 3-CNOT two-qubit circuit `qc:su4_gen`.

## Main results

* `Papers.arxiv_2402_12356.exists_SO_conj_diagonal_of_commute_isSymm`: simultaneous real
  special-orthogonal diagonalization of commuting real symmetric matrices.
* `Papers.arxiv_2402_12356.exists_kron_of_SO4`: surjectivity `SU(2) × SU(2) ↠ SO(4)` in the
  magic basis, via `TauCeti.realSpinFourEquivSpecialUnitaryProd`.
* `Papers.arxiv_2402_12356.exists_cartan_kak_of_mem_SU4`: Cartan KAK factorization of `SU(4)`.
* `Papers.arxiv_2402_12356.exists_su4_gen_decomp`: every `V ∈ U(4)` is implemented up to a
  global phase by `su4GenGate A B C D θ₁ θ₂ θ₃` with `A, B, C, D ∈ SU(2)`.

## References

* B. Zindorf and S. Bose, *All You Need is pi: Quantum Computing with Hermitian Gates*,
  arXiv:2402.12356 (Quantum **9** (2025), 1925, DOI: 10.22331/q-2025-12-02-1925).
* F. Vatan and C. Williams, *Optimal quantum circuits for general two-qubit gates*,
  Phys. Rev. A **69** (2004), 032315.
* V. V. Shende, I. L. Markov, and S. S. Bullock, *Minimal universal two-qubit controlled-NOT-based
  circuits*, Phys. Rev. A **69** (2004), 062321.
* G. Vidal and C. M. Dawson, *Universal quantum circuit for two-qubit transformations with three
  controlled-NOT gates*, Phys. Rev. A **69** (2004), 010301(R).
-/

public section

open Matrix Complex Real
open scoped Matrix InnerProductSpace Kronecker

namespace Papers.arxiv_2402_12356

/-! ### Simultaneous real special-orthogonal diagonalization -/

/-- Two commuting symmetric linear maps on a finite-dimensional real inner product space admit a
joint orthonormal eigenbasis. -/
private lemma exists_joint_orthonormalBasis_of_commute (d : ℕ) :
    ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
      (_hd : Module.finrank ℝ E = d)
      (T₁ T₂ : E →ₗ[ℝ] E) (_h₁ : T₁.IsSymmetric) (_h₂ : T₂.IsSymmetric)
      (_hcomm : T₁ ∘ₗ T₂ = T₂ ∘ₗ T₁),
      ∃ (b : OrthonormalBasis (Fin d) ℝ E) (μ₁ μ₂ : Fin d → ℝ),
        (∀ i, T₁ (b i) = μ₁ i • b i) ∧ (∀ i, T₂ (b i) = μ₂ i • b i) := by
  induction d with
  | zero =>
    intro E _ _ _ hd T₁ T₂ _ _ _
    have hsub : Subsingleton E := Module.finrank_zero_iff.mp hd
    refine ⟨OrthonormalBasis.mk (v := fun _ : Fin 0 => (0 : E))
      (by rw [orthonormal_iff_ite]; intro i; exact i.elim0)
      (by
        intro x _
        rw [Subsingleton.elim x 0]
        exact Submodule.zero_mem _),
      Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ d ih =>
    intro E _ _ _ hd T₁ T₂ h₁ h₂ hcomm
    -- Step 1: Pick an eigenvalue `lam1` of `T₁` via the real spectral theorem.
    let b₁ : OrthonormalBasis (Fin (d + 1)) ℝ E := h₁.eigenvectorBasis hd
    let lam1 : ℝ := h₁.eigenvalues hd 0
    let W₁ : Submodule ℝ E := Module.End.eigenspace T₁ lam1
    have hv₀_mem : b₁ 0 ∈ W₁ := by
      rw [Module.End.mem_eigenspace_iff]
      exact h₁.apply_eigenvectorBasis hd 0
    have hv₀_ne : (b₁ 0 : E) ≠ 0 := b₁.orthonormal.ne_zero 0
    have hW₁_pos : 0 < Module.finrank ℝ W₁ := by
      have : Nontrivial W₁ := ⟨⟨⟨b₁ 0, hv₀_mem⟩, 0, fun h => hv₀_ne (congrArg Subtype.val h)⟩⟩
      exact Module.finrank_pos
    -- Step 2: `T₂` preserves `W₁`, and its restriction `T₂'` is symmetric on `W₁`.
    have hT₂_maps : ∀ x ∈ W₁, T₂ x ∈ W₁ := by
      intro x hx
      rw [Module.End.mem_eigenspace_iff] at hx ⊢
      have hcomp := congrArg (fun f : E →ₗ[ℝ] E => f x) hcomm
      simp only [LinearMap.comp_apply] at hcomp
      rw [hcomp, hx, map_smul]
    let T₂' : W₁ →ₗ[ℝ] W₁ := T₂.restrict hT₂_maps
    have hT₂'_symm : T₂'.IsSymmetric := by
      intro x y
      exact h₂ x.1 y.1
    -- Step 3: Pick a unit eigenvector `u₀ ∈ W₁` of `T₂'`.
    let m := Module.finrank ℝ W₁
    have hm_pos : 0 < m := hW₁_pos
    let b₂ : OrthonormalBasis (Fin m) ℝ W₁ := hT₂'_symm.eigenvectorBasis rfl
    let idx0 : Fin m := ⟨0, hm_pos⟩
    let u₀ : W₁ := b₂ idx0
    let lam2 : ℝ := hT₂'_symm.eigenvalues rfl idx0
    let u : E := u₀.1
    have hu_norm : ‖u‖ = 1 := b₂.orthonormal.1 idx0
    have hu_ne : u ≠ 0 := by intro h; rw [h, norm_zero] at hu_norm; norm_num at hu_norm
    have hu_T₁ : T₁ u = lam1 • u := (Module.End.mem_eigenspace_iff.mp u₀.2)
    have hu_T₂ : T₂ u = lam2 • u := congrArg Subtype.val (hT₂'_symm.apply_eigenvectorBasis rfl idx0)
    -- Step 4: Restrict both `T₁` and `T₂` to `V := (ℝ ∙ u)ᗮ`.
    let L : Submodule ℝ E := ℝ ∙ u
    let V : Submodule ℝ E := Lᗮ
    have hT₁_V : ∀ x ∈ V, T₁ x ∈ V := by
      intro x hx
      rw [Submodule.mem_orthogonal] at hx ⊢
      intro y hy
      rcases Submodule.mem_span_singleton.mp hy with ⟨r, rfl⟩
      rw [inner_smul_left, real_inner_comm, h₁ x u, hu_T₁, inner_smul_right,
        real_inner_comm u x, hx u (Submodule.mem_span_singleton_self u), mul_zero, mul_zero]
    have hT₂_V : ∀ x ∈ V, T₂ x ∈ V := by
      intro x hx
      rw [Submodule.mem_orthogonal] at hx ⊢
      intro y hy
      rcases Submodule.mem_span_singleton.mp hy with ⟨r, rfl⟩
      rw [inner_smul_left, real_inner_comm, h₂ x u, hu_T₂, inner_smul_right,
        real_inner_comm u x, hx u (Submodule.mem_span_singleton_self u), mul_zero, mul_zero]
    have hfinV : Module.finrank ℝ V = d := by
      have hadd := Submodule.finrank_add_finrank_orthogonal L
      have hL : Module.finrank ℝ L = 1 := finrank_span_singleton hu_ne
      change Module.finrank ℝ Lᗮ = d
      omega
    have hcommV :
        T₁.restrict hT₁_V ∘ₗ T₂.restrict hT₂_V = T₂.restrict hT₂_V ∘ₗ T₁.restrict hT₁_V := by
      ext x
      exact congrArg (fun f : E →ₗ[ℝ] E => f x.1) hcomm
    obtain ⟨bV, ν₁, ν₂, hV₁, hV₂⟩ :=
      ih hfinV (T₁.restrict hT₁_V) (T₂.restrict hT₂_V)
        (fun x y => h₁ x.1 y.1) (fun x y => h₂ x.1 y.1) hcommV
    -- Step 5: Adjoin `u` to `bV` to form an orthonormal basis of `E`.
    let v : Fin (d + 1) → E := Fin.cons u (fun i => (bV i : E))
    have hv_orth : Orthonormal ℝ v := by
      rw [orthonormal_iff_ite]
      intro i j
      refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
      · simp [v, hu_norm]
      · simp only [v, Fin.cons_zero, Fin.cons_succ, (Fin.succ_ne_zero j').symm, ↓reduceIte]
        have hmem := (bV j').2
        rw [Submodule.mem_orthogonal] at hmem
        exact hmem u (Submodule.mem_span_singleton_self u)
      · simp only [v, Fin.cons_zero, Fin.cons_succ, Fin.succ_ne_zero, ↓reduceIte]
        have hmem := (bV i').2
        rw [Submodule.mem_orthogonal] at hmem
        rw [real_inner_comm]
        exact hmem u (Submodule.mem_span_singleton_self u)
      · simp only [v, Fin.cons_succ, Fin.succ_inj]
        exact (orthonormal_iff_ite.mp bV.orthonormal) i' j'
    let b : OrthonormalBasis (Fin (d + 1)) ℝ E :=
      OrthonormalBasis.mk hv_orth (by
        let hb' := basisOfOrthonormalOfCardEqFinrank hv_orth (by rw [Fintype.card_fin, hd])
        have hsp := hb'.span_eq
        simp only [hb', coe_basisOfOrthonormalOfCardEqFinrank] at hsp
        rw [hsp])
    refine ⟨b, Fin.cons lam1 ν₁, Fin.cons lam2 ν₂, ?_, ?_⟩
    · intro i
      simp only [b, OrthonormalBasis.coe_mk]
      refine Fin.cases ?_ (fun i' => ?_) i
      · simpa [v] using hu_T₁
      · simpa [v] using congrArg Subtype.val (hV₁ i')
    · intro i
      simp only [b, OrthonormalBasis.coe_mk]
      refine Fin.cases ?_ (fun i' => ?_) i
      · simpa [v] using hu_T₂
      · simpa [v] using congrArg Subtype.val (hV₂ i')

/-- Simultaneous real special-orthogonal diagonalization of two commuting real symmetric
matrices `A, B : Matrix (Fin n) (Fin n) ℝ` (`n > 0`). -/
theorem exists_SO_conj_diagonal_of_commute_isSymm {n : ℕ} (hn : 0 < n)
    {A B : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) (hB : B.IsSymm) (hAB : A * B = B * A) :
    ∃ (O : Matrix (Fin n) (Fin n) ℝ) (dA dB : Fin n → ℝ),
      O ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ ∧
      Oᵀ * A * O = Matrix.diagonal dA ∧
      Oᵀ * B * O = Matrix.diagonal dB := by
  have hsymm (M : Matrix (Fin n) (Fin n) ℝ) (hM : M.IsSymm) :
      (Matrix.toEuclideanLin M).IsSymmetric := by
    intro x y
    simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial]
    change ∑ i, y.ofLp i * (M *ᵥ x.ofLp) i = ∑ i, (M *ᵥ y.ofLp) i * x.ofLp i
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hij := congrFun (congrFun hM j) i
    simp only [Matrix.transpose_apply] at hij
    rw [hij]; ring
  let TA : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) := Matrix.toEuclideanLin A
  let TB : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) := Matrix.toEuclideanLin B
  have hTA : TA.IsSymmetric := hsymm A hA
  have hTB : TB.IsSymmetric := hsymm B hB
  have hcomm : TA ∘ₗ TB = TB ∘ₗ TA := by
    ext x i
    change (A *ᵥ (B *ᵥ x.ofLp)) i = (B *ᵥ (A *ᵥ x.ofLp)) i
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hAB]
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by
    rw [finrank_euclideanSpace_fin]
  obtain ⟨b, dA, dB, hbA, hbB⟩ :=
    exists_joint_orthonormalBasis_of_commute n hfin TA TB hTA hTB hcomm
  let O₀ : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => (b j).ofLp i
  have hO₀_orth : O₀ ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff']
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hdot : ∑ k : Fin n, O₀ᵀ i k * O₀ k j = ⟪b i, b j⟫_ℝ := by
      simp only [O₀, Matrix.transpose_apply, Matrix.of_apply, PiLp.inner_apply,
        RCLike.inner_apply, starRingEnd_apply, star_trivial, mul_comm]
    rw [hdot, orthonormal_iff_ite.mp b.orthonormal i j]
  have hdiag (M : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ)
      (hM : ∀ j, Matrix.toEuclideanLin M (b j) = d j • b j) :
      O₀ᵀ * M * O₀ = Matrix.diagonal d := by
    ext i j
    have hMO : (M * O₀) = Matrix.of fun r c => d c * (b c).ofLp r := by
      ext r c
      have hc := congrFun (congrArg WithLp.ofLp (hM c)) r
      simpa [O₀, Matrix.mul_apply, Matrix.mulVec, dotProduct] using hc
    rw [Matrix.mul_assoc, hMO, Matrix.mul_apply, Matrix.diagonal_apply]
    have hsum : ∑ k : Fin n, O₀ᵀ i k * (d j * (b j).ofLp k) = d j * ⟪b i, b j⟫_ℝ := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply, star_trivial]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [O₀, Matrix.transpose_apply, Matrix.of_apply]
      ring
    have hsum' : ∑ k : Fin n, O₀ᵀ i k * (Matrix.of fun r c => d c * (b c).ofLp r) k j =
        d j * ⟪b i, b j⟫_ℝ := by
      simpa using hsum
    rw [hsum', orthonormal_iff_ite.mp b.orthonormal i j]
    split_ifs with h <;> simp [h]
  have hO₀A : O₀ᵀ * A * O₀ = Matrix.diagonal dA := hdiag A dA hbA
  have hO₀B : O₀ᵀ * B * O₀ = Matrix.diagonal dB := hdiag B dB hbB
  rcases TauCeti.det_eq_one_or_neg_one_of_mem_orthogonalGroup hO₀_orth with hdet1 | hdetm1
  · exact ⟨O₀, dA, dB, ⟨hO₀_orth, hdet1⟩, hO₀A, hO₀B⟩
  · let R : Matrix.orthogonalGroup (Fin n) ℝ := TauCeti.orthogonalDiagonalReflection ℝ ⟨0, hn⟩
    let O : Matrix (Fin n) (Fin n) ℝ := O₀ * (R : Matrix (Fin n) (Fin n) ℝ)
    have hO_orth : O ∈ Matrix.orthogonalGroup (Fin n) ℝ := Submonoid.mul_mem _ hO₀_orth R.2
    have hO_det : O.det = 1 := by
      rw [Matrix.det_mul, hdetm1, TauCeti.det_orthogonalDiagonalReflection]; norm_num
    have hR_conj (d : Fin n → ℝ) :
        (R : Matrix (Fin n) (Fin n) ℝ)ᵀ * Matrix.diagonal d * (R : Matrix (Fin n) (Fin n) ℝ) =
          Matrix.diagonal d := by
      rw [TauCeti.coe_orthogonalDiagonalReflection]
      ext i j
      simp only [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
      split_ifs with h
      · subst h
        by_cases hi : i = ⟨0, hn⟩ <;> simp [hi]
      · rfl
    refine ⟨O, dA, dB, ⟨hO_orth, hO_det⟩, ?_, ?_⟩
    · calc Oᵀ * A * O
        _ = (R : Matrix (Fin n) (Fin n) ℝ)ᵀ * (O₀ᵀ * A * O₀) * (R : Matrix (Fin n) (Fin n) ℝ) := by
              simp [O, Matrix.transpose_mul, Matrix.mul_assoc]
        _ = Matrix.diagonal dA := by rw [hO₀A, hR_conj]
    · calc Oᵀ * B * O
        _ = (R : Matrix (Fin n) (Fin n) ℝ)ᵀ * (O₀ᵀ * B * O₀) * (R : Matrix (Fin n) (Fin n) ℝ) := by
              simp [O, Matrix.transpose_mul, Matrix.mul_assoc]
        _ = Matrix.diagonal dB := by rw [hO₀B, hR_conj]

/-! ### Magic basis and `SU(2) × SU(2) ↠ SO(4)` via `TauCeti` -/

/-- Canonical equivalence `Fin 4 ≃ Fin 2 × Fin 2` in big-endian binary order. -/
@[expose] def fin4EquivFin2Prod : Fin 4 ≃ Fin 2 × Fin 2 where
  toFun i := (⟨i.val / 2, by omega⟩, ⟨i.val % 2, by omega⟩)
  invFun p := ⟨2 * p.1.val + p.2.val, by omega⟩
  left_inv i := by fin_cases i <;> rfl
  right_inv p := by rcases p with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> rfl

/-- Kronecker product of two `2 × 2` complex matrices indexed by `Fin 4`. -/
noncomputable def kron4 (U V : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (U ⊗ₖ V).submatrix fin4EquivFin2Prod fin4EquivFin2Prod

lemma kron4_mul (U₁ U₂ V₁ V₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    kron4 U₁ V₁ * kron4 U₂ V₂ = kron4 (U₁ * U₂) (V₁ * V₂) := by
  rw [kron4, kron4, kron4, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul]

lemma kron4_one : kron4 (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 = 1 := by
  rw [kron4, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]

lemma det_kron4 (U V : Matrix (Fin 2) (Fin 2) ℂ) :
    (kron4 U V).det = U.det ^ 2 * V.det ^ 2 := by
  rw [kron4, Matrix.det_submatrix_equiv_self, Matrix.det_kronecker, Fintype.card_fin]

lemma kron4_mem_unitaryGroup {U V : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) (hV : V ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    kron4 U V ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hU hV ⊢
  have hstar : star (kron4 U V) = kron4 (star U) (star V) := by
    ext i j
    simp [kron4, Matrix.star_apply, Matrix.kroneckerMap_apply]
  rw [hstar, kron4_mul, hU, hV, kron4_one]

lemma gate2OfUnitary_kron4 (U V : Matrix.unitaryGroup (Fin 2) ℂ) :
    gate2OfUnitary ⟨kron4 U V, kron4_mem_unitaryGroup U.2 V.2⟩ =
      place1 (0 : Fin 2) (gate1OfUnitary U) * place1 (1 : Fin 2) (gate1OfUnitary V) := by
  let uM : Matrix (Fin 2) (Fin 2) ℂ := U
  let vM : Matrix (Fin 2) (Fin 2) ℂ := V
  apply Subtype.ext
  ext y x
  simp only [gate2OfUnitary_apply, kron4, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Submonoid.coe_mul, Matrix.mul_apply, place1_eq_place, Cslib.Quantum.place_apply, wire1_apply,
    gate1OfUnitary_apply]
  change uM (fin4EquivFin2Prod (fin2BoolEquivFin4 y)).1
        (fin4EquivFin2Prod (fin2BoolEquivFin4 x)).1 *
      vM (fin4EquivFin2Prod (fin2BoolEquivFin4 y)).2
        (fin4EquivFin2Prod (fin2BoolEquivFin4 x)).2 =
    ∑ z : Fin 2 → Bool,
      (if ∀ j : Fin 2, (¬∃ _ : Fin 1, (0 : Fin 2) = j) → y j = z j then
        uM (fin1BoolEquivFin2 fun _ => y 0) (fin1BoolEquivFin2 fun _ => z 0) else 0) *
      (if ∀ j : Fin 2, (¬∃ _ : Fin 1, (1 : Fin 2) = j) → z j = x j then
        vM (fin1BoolEquivFin2 fun _ => z 1) (fin1BoolEquivFin2 fun _ => x 1) else 0)
  have hne0 : ∀ j : Fin 2, (¬∃ _ : Fin 1, (0 : Fin 2) = j) ↔ j = 1 := fun j => by
    fin_cases j <;> simp
  have hne1 : ∀ j : Fin 2, (¬∃ _ : Fin 1, (1 : Fin 2) = j) ↔ j = 0 := fun j => by
    fin_cases j <;> simp
  simp only [hne0, hne1, forall_eq]
  let zstar : Fin 2 → Bool := ![x 0, y 1]
  rw [Finset.sum_eq_single zstar]
  · simp only [zstar, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      ↓reduceIte]
    cases hy0 : y 0 <;> cases hy1 : y 1 <;> cases hx0 : x 0 <;> cases hx1 : x 1 <;>
      simp [fin2BoolEquivFin4_apply, fin4EquivFin2Prod, fin1BoolEquivFin2_apply, hy0, hy1, hx0, hx1]
  · intro z _ hne
    by_cases h1 : y 1 = z 1
    · by_cases h2 : z 0 = x 0
      · exfalso; apply hne; funext i; fin_cases i
        · exact h2
        · exact h1.symm
      · simp [h2]
    · simp [h1]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

/-- Unitary magic basis `M_q ∈ U(4)` whose columns are the Bell states aligned with
`TauCeti.realCliffordFourZeroQuaternionEquiv` and `Quaternion.toComplexMatrix`. -/
noncomputable def magicBasis : Matrix (Fin 4) (Fin 4) ℂ :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
    !![0, Complex.I, -1, 0;
       -1, 0, 0, Complex.I;
       1, 0, 0, Complex.I;
       0, -Complex.I, -1, 0]

lemma magicBasis_mem_unitaryGroup : magicBasis ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
  have hs2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [Matrix.mem_unitaryGroup_iff]
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;>
    simp [magicBasis, Matrix.star_apply] <;>
    ring_nf <;> simp [Complex.I_sq, hs2] <;> norm_num

lemma det_magicBasis : magicBasis.det = -1 := by
  have hs4 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 4 = 1 / 4 := by
    have hs2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
      rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
    calc (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 4
      _ = ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) ^ 2 := by ring
      _ = 1 / 4 := by rw [hs2]; norm_num
  rw [magicBasis, Matrix.det_smul, Fintype.card_fin, hs4]
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two,
    pow_zero, pow_one, one_mul, neg_one_mul, Matrix.det_fin_three, Matrix.submatrix_apply,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Fin.succAbove]
  norm_num [Fin.lt_def]
  ring_nf
  simp [Complex.I_sq]
  norm_num

/-- Vectorization identity: for any `U₁, X, U₂ : Matrix (Fin 2) (Fin 2) ℂ`,
`vec(U₁ X U₂*) = kron4 U₁ (U₂.map star) *ᵥ vec(X)`. -/
private lemma kron4_mulVec_vec (U₁ X U₂ : Matrix (Fin 2) (Fin 2) ℂ) :
    kron4 U₁ (U₂.map star) *ᵥ (fun k : Fin 4 => X (fin4EquivFin2Prod k).1 (fin4EquivFin2Prod k).2) =
      fun k : Fin 4 => (U₁ * X * star U₂) (fin4EquivFin2Prod k).1 (fin4EquivFin2Prod k).2 := by
  ext k
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  fin_cases k <;>
    simp [kron4, fin4EquivFin2Prod, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two] <;>
    ring

/-- Entrywise conjugation preserves `SU(2)`. -/
private lemma map_star_mem_SU2 {U : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : U ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    U.map star ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  refine ⟨?_, ?_⟩
  · change U.map star ∈ Matrix.unitaryGroup (Fin 2) ℂ
    rw [Matrix.mem_unitaryGroup_iff]
    have h1 := Matrix.mem_unitaryGroup_iff.mp hU.1
    ext i j
    have h1ij := congrArg star (congrFun (congrFun h1 i) j)
    rw [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two] at h1ij ⊢
    simp only [Matrix.star_apply, Matrix.map_apply, star_add, star_mul', star_star] at h1ij ⊢
    convert h1ij using 1
    split_ifs <;> simp
  · change (U.map star).det = 1
    have hUdet : U.det = 1 := hU.2
    have hd := congrArg star hUdet
    rw [Matrix.det_fin_two] at hd ⊢
    simpa [Matrix.map_apply, mul_comm] using hd

private lemma coe_eqRec_specialOrthogonalGroup
    {Q₁ Q₂ : QuadraticForm ℝ (Fin 4 → ℝ)} (h : Q₁ = Q₂)
    (g : TauCeti.QuadraticMap.specialOrthogonalGroup Q₂) (v : Fin 4 → ℝ) :
    ((h.symm ▸ g : TauCeti.QuadraticMap.specialOrthogonalGroup Q₁) :
      (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ)) v =
      (g : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ)) v := by
  subst h; rfl

/-- **Magic-basis `SU(2) × SU(2) ↠ SO(4)` surjectivity**: for every `Q ∈ SO(4)`, there exist
`U₁, U₂ ∈ SU(2)` such that `M_q Q M_q† = U₁ ⊗ U₂`, proved directly via
`TauCeti.realSpinFourEquivSpecialUnitaryProd` and
`CliffordAlgebra.spinToSpecialOrthogonal_surjective_of_posDef`. -/
theorem exists_kron_of_SO4 {Q : Matrix (Fin 4) (Fin 4) ℝ}
    (hQ : Q ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ) :
    ∃ (U₁ U₂ : Matrix (Fin 2) (Fin 2) ℂ),
      U₁ ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
      U₂ ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
      magicBasis * Q.map Complex.ofReal * star magicBasis = kron4 U₁ U₂ := by
  -- Transport `Q` to `QuadraticMap.specialOrthogonalGroup (realCliffordForm 4 0)`!
  let g₁ := TauCeti.QuadraticMap.matrixSpecialOrthogonalEquivWeightedSumSquaresOne (Fin 4) ⟨Q, hQ⟩
  have hform : TauCeti.realCliffordForm 4 0 =
      QuadraticMap.weightedSumSquares ℝ (1 : Fin (4 + 0) → ℝ) :=
    TauCeti.realCliffordForm_zero_eq_weightedSumSquares_one 4
  let g : TauCeti.QuadraticMap.specialOrthogonalGroup (TauCeti.realCliffordForm 4 0) :=
    hform.symm ▸ g₁
  have hsurj :=
    CliffordAlgebra.spinToSpecialOrthogonal_surjective_of_posDef
      (TauCeti.realCliffordForm 4 0) (TauCeti.posDef_realCliffordForm_zero 4)
  obtain ⟨s, hs⟩ := hsurj g
  have hs_act : ∀ v : Fin 4 → ℝ, s • v = Q *ᵥ v := by
    intro v
    have h1 : (CliffordAlgebra.spinToSpecialOrthogonal (TauCeti.realCliffordForm 4 0) s :
        (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ)) v = s • v := by
      rw [CliffordAlgebra.coe_spinToSpecialOrthogonal_apply, CliffordAlgebra.spinGroup_smul_apply]
    rw [← h1, hs]
    have h2 := TauCeti.QuadraticMap.matrixSpecialOrthogonalEquivWeightedSumSquaresOne_apply
      (Fin 4) ⟨Q, hQ⟩ v
    exact (coe_eqRec_specialOrthogonalGroup hform g₁ v).trans h2
  let p := TauCeti.realSpinFourEquivQuaternionUnitaryProd s
  let U₁ : Matrix (Fin 2) (Fin 2) ℂ := Quaternion.toComplexMatrix (p.1 : Quaternion ℝ)
  let U₂₀ : Matrix (Fin 2) (Fin 2) ℂ := Quaternion.toComplexMatrix (p.2 : Quaternion ℝ)
  have hU₁ : U₁ ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ :=
    Quaternion.mem_specialUnitaryGroup_toComplexMatrix p.1.2
  have hU₂₀ : U₂₀ ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ :=
    Quaternion.mem_specialUnitaryGroup_toComplexMatrix p.2.2
  refine ⟨U₁, U₂₀.map star, hU₁, map_star_mem_SU2 hU₂₀, ?_⟩
  -- Compare action on every real vector `v : Fin 4 → ℝ`!
  have hvec (v : Fin 4 → ℝ) :
      (fun k : Fin 4 =>
        Quaternion.toComplexMatrix (TauCeti.realCliffordFourZeroQuaternionEquiv v)
          (fin4EquivFin2Prod k).1 (fin4EquivFin2Prod k).2) =
      ((Real.sqrt 2 : ℝ) : ℂ) • (magicBasis *ᵥ fun i => (v i : ℂ)) := by
    have hs2 : ((Real.sqrt 2 : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num)),
        Complex.ofReal_one]
    have hsmul : ((Real.sqrt 2 : ℝ) : ℂ) • (magicBasis *ᵥ fun i => (v i : ℂ)) =
        (!![0, Complex.I, -1, 0;
            -1, 0, 0, Complex.I;
            1, 0, 0, Complex.I;
            0, -Complex.I, -1, 0] : Matrix (Fin 4) (Fin 4) ℂ) *ᵥ fun i => (v i : ℂ) := by
      rw [magicBasis, Matrix.smul_mulVec, smul_smul, hs2, one_smul]
    rw [hsmul]
    ext k
    fin_cases k <;>
      simp [Quaternion.toComplexMatrix_apply, TauCeti.realCliffordFourZeroQuaternionEquiv_apply,
        fin4EquivFin2Prod, dotProduct, Fin.sum_univ_four, mul_comm, sub_eq_add_neg, add_comm]
  have hmul_eq : magicBasis * Q.map Complex.ofReal = kron4 U₁ (U₂₀.map star) * magicBasis := by
    ext i j
    have hact := TauCeti.realSpinFourEquivQuaternionUnitaryProd_action s (Pi.single j 1)
    rw [hs_act] at hact
    have hcm := congrArg Quaternion.toComplexMatrix hact
    have hcm' :
        Quaternion.toComplexMatrix
          (TauCeti.realCliffordFourZeroQuaternionEquiv (Q *ᵥ Pi.single j 1)) =
          U₁ * Quaternion.toComplexMatrix
            (TauCeti.realCliffordFourZeroQuaternionEquiv (Pi.single j 1)) * star U₂₀ := by
      simpa only [U₁, U₂₀, p, map_mul, Unitary.coe_star, map_star] using hcm
    have hmv := congrFun (hvec (Q *ᵥ Pi.single j 1)) i
    have hmv2 := congrFun (kron4_mulVec_vec U₁
      (Quaternion.toComplexMatrix (TauCeti.realCliffordFourZeroQuaternionEquiv (Pi.single j 1)))
      U₂₀) i
    rw [← hcm'] at hmv2
    rw [hmv, hvec (Pi.single j 1), Matrix.mulVec_smul] at hmv2
    have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
    have hcancel :
        (kron4 U₁ (U₂₀.map star) *ᵥ
          (magicBasis *ᵥ fun r => (((Pi.single j (1 : ℝ) : Fin 4 → ℝ) r : ℝ) : ℂ))) i =
          (magicBasis *ᵥ fun r => ((Q *ᵥ Pi.single j (1 : ℝ)) r : ℂ)) i := by
      exact mul_left_cancel₀ hne hmv2
    have h1 : (fun r => (((Pi.single j (1 : ℝ) : Fin 4 → ℝ) r : ℝ) : ℂ)) =
        Pi.single j (1 : ℂ) := by
      ext r; by_cases hr : r = j <;> simp [hr]
    have h2 : (fun r => ((Q *ᵥ Pi.single j (1 : ℝ)) r : ℂ)) =
        Q.map Complex.ofReal *ᵥ Pi.single j (1 : ℂ) := by
      ext r; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [h1, h2, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec] at hcancel
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hcancel.symm
  rw [hmul_eq, Matrix.mul_assoc, Matrix.mem_unitaryGroup_iff.mp magicBasis_mem_unitaryGroup,
    mul_one]

/-! ### Cartan KAK factorization of `SU(4)` -/

/-- **Cartan KAK factorization of `SU(4)`**: every `V ∈ SU(4)` factors as
`V = (A₁ ⊗ B₁) · (M_q diag(e^{iα₀}, e^{iα₁}, e^{iα₂}, e^{iα₃}) M_q†) · (C₁ ⊗ D₁)`
with `A₁, B₁, C₁, D₁ ∈ SU(2)` and `α₀ + α₁ + α₂ + α₃ = 0`. -/
theorem exists_cartan_kak_of_mem_SU4 {V : Matrix (Fin 4) (Fin 4) ℂ}
    (hV : V ∈ Matrix.specialUnitaryGroup (Fin 4) ℂ) :
    ∃ (A₁ B₁ C₁ D₁ : Matrix (Fin 2) (Fin 2) ℂ) (α : Fin 4 → ℝ),
      A₁ ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
      B₁ ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
      C₁ ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
      D₁ ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ∧
      (∑ j : Fin 4, α j) = 0 ∧
      V = kron4 A₁ B₁ *
        (magicBasis * Matrix.diagonal (fun j => Complex.exp (Complex.I * (α j : ℂ))) *
          star magicBasis) *
        kron4 C₁ D₁ := by
  have hM := magicBasis_mem_unitaryGroup
  have hM' : star magicBasis ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, star_star]
    exact Matrix.mem_unitaryGroup_iff'.mp hM
  -- Step 1: Conjugate into the magic basis `W = M_q† V M_q ∈ SU(4)`.
  let W : Matrix (Fin 4) (Fin 4) ℂ := star magicBasis * V * magicBasis
  have hW_unit : W ∈ Matrix.unitaryGroup (Fin 4) ℂ :=
    Submonoid.mul_mem _ (Submonoid.mul_mem _ hM' hV.1) hM
  have hV_det : V.det = 1 := hV.2
  have hW_det : W.det = 1 := by
    rw [Matrix.det_mul, Matrix.det_mul, star_eq_conjTranspose, Matrix.det_conjTranspose,
      det_magicBasis, hV_det]; simp
  -- Step 2: Form the complex symmetric unitary matrix `S = Wᵀ W`.
  let S : Matrix (Fin 4) (Fin 4) ℂ := Wᵀ * W
  have hS_symm : Sᵀ = S := by
    simp [S, Matrix.transpose_mul]
  have hWt_unit : Wᵀ ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    have h1 := Matrix.mem_unitaryGroup_iff'.mp hW_unit
    have ht := congrArg Matrix.transpose h1
    rw [Matrix.transpose_mul, Matrix.transpose_one] at ht
    simpa [star_eq_conjTranspose, Matrix.conjTranspose, Matrix.transpose_map] using ht
  have hS_unit : S ∈ Matrix.unitaryGroup (Fin 4) ℂ := Submonoid.mul_mem _ hWt_unit hW_unit
  have hS_det : S.det = 1 := by
    rw [Matrix.det_mul, Matrix.det_transpose, hW_det, one_mul]
  -- Step 3: Split `S = A + i B` into commuting real symmetric matrices.
  let A : Matrix (Fin 4) (Fin 4) ℝ := S.map Complex.re
  let B : Matrix (Fin 4) (Fin 4) ℝ := S.map Complex.im
  have hA_symm : A.IsSymm := by
    ext i j; have h := congrFun (congrFun hS_symm i) j
    simpa [A, Matrix.transpose_apply] using congrArg Complex.re h
  have hB_symm : B.IsSymm := by
    ext i j; have h := congrFun (congrFun hS_symm i) j
    simpa [B, Matrix.transpose_apply] using congrArg Complex.im h
  have hAB_comm : A * B = B * A := by
    have hSu := Matrix.mem_unitaryGroup_iff'.mp hS_unit
    ext i j
    have hij := congrArg Complex.im (congrFun (congrFun hSu i) j)
    rw [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_four] at hij
    have him_one : (if i = j then (1 : ℂ) else 0).im = 0 := by split_ifs <;> simp
    rw [him_one] at hij
    simp only [Complex.add_im, Matrix.star_apply, Complex.mul_im, Complex.star_def,
      Complex.conj_re, Complex.conj_im] at hij
    have hsym (k : Fin 4) : (S k i).re = A i k ∧ (S k i).im = B i k := by
      have h : S i k = S k i := congrFun (congrFun hS_symm k) i
      exact ⟨(congrArg Complex.re h).symm, (congrArg Complex.im h).symm⟩
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_four]
    have h0 := hsym 0; have h1 := hsym 1; have h2 := hsym 2; have h3 := hsym 3
    simp only [A, B, Matrix.map_apply] at h0 h1 h2 h3 ⊢
    rw [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2] at hij
    linarith
  -- Step 4: Simultaneously diagonalize `A` and `B` by `O₂ ∈ SO(4)`.
  obtain ⟨O₂, dA, dB, hO₂_SO, hO₂A, hO₂B⟩ :=
    exists_SO_conj_diagonal_of_commute_isSymm (by norm_num : 0 < 4) hA_symm hB_symm hAB_comm
  let O₂C : Matrix (Fin 4) (Fin 4) ℂ := O₂.map Complex.ofReal
  let d : Fin 4 → ℂ := fun j => (dA j : ℂ) + Complex.I * (dB j : ℂ)
  have hO₂C_unit : O₂C ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    have h1 := (Matrix.mem_orthogonalGroup_iff (Fin 4) ℝ).1 hO₂_SO.1
    ext i j
    have hij := congrArg Complex.ofReal (congrFun (congrFun h1 i) j)
    rw [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_four] at hij ⊢
    simpa [O₂C, Matrix.star_apply, Complex.star_def, apply_ite Complex.ofReal] using hij
  have hO₂C_star : star O₂C = O₂Cᵀ := by
    ext i j; simp [O₂C, Matrix.star_apply]
  have hO₂_det : O₂.det = 1 := hO₂_SO.2
  have hO₂C_det : O₂C.det = 1 := by
    have h := (Complex.ofRealHom.map_det O₂).symm
    change (Complex.ofRealHom.mapMatrix O₂).det = 1
    rw [h, hO₂_det, map_one]
  have hO₂_diag : O₂Cᵀ * S * O₂C = Matrix.diagonal d := by
    have hS_decomp : S = A.map Complex.ofReal + Complex.I • B.map Complex.ofReal := by
      ext i j
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, A, B]
      rw [mul_comm Complex.I, Complex.re_add_im]
    rw [hS_decomp, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
    have hmap_mul (X Y : Matrix (Fin 4) (Fin 4) ℝ) :
        X.map Complex.ofReal * Y.map Complex.ofReal = (X * Y).map Complex.ofReal := by
      ext i j; simp [Matrix.mul_apply, Fin.sum_univ_four]
    have hO₂Ct : O₂Cᵀ = O₂ᵀ.map Complex.ofReal := by ext i j; rfl
    rw [hO₂Ct, hmap_mul, hmap_mul, hmap_mul, hmap_mul, hO₂A, hO₂B]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.diagonal_apply,
      smul_eq_mul, d]
    split_ifs <;> simp
  -- Step 5: Extract unit-modulus half-angles `α` with `∑ α = 0` and `(e^{iα_j})² = d_j`.
  have hd_norm (j : Fin 4) : ‖d j‖ = 1 := by
    have hD_unit : Matrix.diagonal d ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
      rw [← hO₂_diag, ← hO₂C_star]
      have hO₂Cs : star O₂C ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
        rw [Matrix.mem_unitaryGroup_iff, star_star]; exact Matrix.mem_unitaryGroup_iff'.mp hO₂C_unit
      exact Submonoid.mul_mem _ (Submonoid.mul_mem _ hO₂Cs hS_unit) hO₂C_unit
    have h1 := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp hD_unit) j) j
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
    simp only [Matrix.star_apply, Matrix.diagonal_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at h1
    have hre := congrArg Complex.re h1
    simp only [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.one_re,
      Complex.ofReal_re] at hre
    nlinarith [norm_nonneg (d j)]
  have hd_prod : ∏ j : Fin 4, d j = 1 := by
    have hdet := congrArg Matrix.det hO₂_diag
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hO₂C_det, hS_det,
      Matrix.det_diagonal] at hdet
    simpa using hdet.symm
  let β₀ : Fin 4 → ℝ := fun j => Complex.arg (d j) / 2
  have hβ₀_sq (j : Fin 4) : Complex.exp (Complex.I * (β₀ j : ℂ)) ^ 2 = d j := by
    rw [sq, ← Complex.exp_add]
    have h := Complex.norm_mul_exp_arg_mul_I (d j)
    rw [hd_norm j, Complex.ofReal_one, one_mul] at h
    rw [← h]; congr 1; push_cast [β₀]; ring
  have hprod_sq : (∏ j : Fin 4, Complex.exp (Complex.I * (β₀ j : ℂ))) ^ 2 = 1 := by
    rw [← Finset.prod_pow]
    simp_rw [hβ₀_sq]
    exact hd_prod
  have hprod_pm :
      (∏ j : Fin 4, Complex.exp (Complex.I * (β₀ j : ℂ))) = 1 ∨
      (∏ j : Fin 4, Complex.exp (Complex.I * (β₀ j : ℂ))) = -1 :=
    sq_eq_one_iff.mp hprod_sq
  let β₁ : Fin 4 → ℝ :=
    if (∏ j : Fin 4, Complex.exp (Complex.I * (β₀ j : ℂ))) = 1 then β₀
    else Function.update β₀ 0 (β₀ 0 + Real.pi)
  have hβ₁_sq (j : Fin 4) : Complex.exp (Complex.I * (β₁ j : ℂ)) ^ 2 = d j := by
    dsimp only [β₁]
    split_ifs
    · exact hβ₀_sq j
    · by_cases hj : j = 0
      · subst hj
        simp only [Function.update_self, Complex.ofReal_add, mul_add, Complex.exp_add, mul_pow]
        rw [hβ₀_sq 0, sq, ← Complex.exp_add,
          show Complex.I * (Real.pi : ℂ) + Complex.I * (Real.pi : ℂ) =
            2 * Real.pi * Complex.I by ring,
          Complex.exp_two_pi_mul_I, mul_one]
      · simp only [Function.update_of_ne hj]; exact hβ₀_sq j
  have hβ₁_prod : ∏ j : Fin 4, Complex.exp (Complex.I * (β₁ j : ℂ)) = 1 := by
    dsimp only [β₁]
    split_ifs with h1
    · exact h1
    · have hm1 : ∏ j : Fin 4, Complex.exp (Complex.I * (β₀ j : ℂ)) = -1 := hprod_pm.resolve_left h1
      rw [Fin.prod_univ_four] at hm1 ⊢
      simp only [Function.update_self, Function.update_of_ne (by decide : (1 : Fin 4) ≠ 0),
        Function.update_of_ne (by decide : (2 : Fin 4) ≠ 0),
        Function.update_of_ne (by decide : (3 : Fin 4) ≠ 0),
        Complex.ofReal_add, mul_add, Complex.exp_add,
        show Complex.I * (Real.pi : ℂ) = (Real.pi : ℂ) * Complex.I by ring,
        Complex.exp_pi_mul_I, mul_neg_one]
      linear_combination -hm1
  have hexp_sum : Complex.exp (Complex.I * ((∑ j : Fin 4, β₁ j : ℝ) : ℂ)) = 1 := by
    rw [Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]
    exact hβ₁_prod
  rw [show Complex.I * ((∑ j : Fin 4, β₁ j : ℝ) : ℂ) =
      ((∑ j : Fin 4, β₁ j : ℝ) : ℂ) * Complex.I by ring,
    Complex.exp_eq_one_iff] at hexp_sum
  obtain ⟨k, hk⟩ := hexp_sum
  have hk_real : ∑ j : Fin 4, β₁ j = (k : ℝ) * (2 * Real.pi) := by
    have h1 : ((∑ j : Fin 4, β₁ j : ℝ) : ℂ) = ((k : ℝ) * (2 * Real.pi) : ℝ) := by
      have hne : Complex.I ≠ 0 := Complex.I_ne_zero
      apply mul_right_cancel₀ hne
      simpa [mul_assoc, mul_comm, mul_left_comm] using hk
    exact Complex.ofReal_injective h1
  let α : Fin 4 → ℝ := Function.update β₁ 3 (β₁ 3 - (k : ℝ) * (2 * Real.pi))
  have hα_sum : ∑ j : Fin 4, α j = 0 := by
    rw [Fin.sum_univ_four] at hk_real ⊢
    simp only [α, Function.update_self, Function.update_of_ne (by decide : (0 : Fin 4) ≠ 3),
      Function.update_of_ne (by decide : (1 : Fin 4) ≠ 3),
      Function.update_of_ne (by decide : (2 : Fin 4) ≠ 3)]
    linarith
  have hα_sq (j : Fin 4) : Complex.exp (Complex.I * (α j : ℂ)) ^ 2 = d j := by
    by_cases hj : j = 3
    · subst hj
      simp only [α, Function.update_self, Complex.ofReal_sub, mul_sub, Complex.exp_sub, div_pow]
      have h2pi : Complex.exp (Complex.I * (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ)) = 1 := by
        rw [show Complex.I * (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) =
          (k : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring]
        exact Complex.exp_int_mul_two_pi_mul_I k
      rw [h2pi, one_pow, div_one, hβ₁_sq 3]
    · simp only [α, Function.update_of_ne hj]; exact hβ₁_sq j
  -- Step 6: Build `Δ = diag(e^{iα}) ∈ SU(4)` and prove `O₁C = W O₂C Δ*` is real in `SO(4)`!
  let Δ : Matrix (Fin 4) (Fin 4) ℂ :=
    Matrix.diagonal (fun j => Complex.exp (Complex.I * (α j : ℂ)))
  have hΔ_unit : Δ ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Δ, Matrix.star_apply, Matrix.diagonal_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    by_cases h : i = j
    · subst h
      simp only [↓reduceIte]
      rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I,
        Complex.conj_ofReal, ← Complex.exp_add]
      have h0 : Complex.I * (α i : ℂ) + -Complex.I * (α i : ℂ) = 0 := by ring
      rw [h0, Complex.exp_zero]
    · simp [h, Ne.symm h]
  have hΔ_det : Δ.det = 1 := by
    rw [Matrix.det_diagonal, ← Complex.exp_sum, ← Finset.mul_sum, ← Complex.ofReal_sum,
      hα_sum, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  have hΔ_sq : Δ * Δ = Matrix.diagonal d := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; funext j; rw [← sq, hα_sq j]
  have hΔ_star_unit : star Δ ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, star_star]; exact Matrix.mem_unitaryGroup_iff'.mp hΔ_unit
  let O₁C : Matrix (Fin 4) (Fin 4) ℂ := W * O₂C * star Δ
  have hO₁C_unit : O₁C ∈ Matrix.unitaryGroup (Fin 4) ℂ :=
    Submonoid.mul_mem _ (Submonoid.mul_mem _ hW_unit hO₂C_unit) hΔ_star_unit
  have hO₁C_orth : O₁Cᵀ * O₁C = 1 := by
    have hΔt : (star Δ)ᵀ = star Δ := by
      ext i j
      simp only [Matrix.transpose_apply, Matrix.star_apply, Δ, Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij]
    calc O₁Cᵀ * O₁C
      _ = star Δ * (O₂Cᵀ * S * O₂C) * star Δ := by
            simp only [O₁C, S, Matrix.transpose_mul, hΔt, Matrix.mul_assoc]
      _ = star Δ * (Δ * Δ) * star Δ := by rw [hO₂_diag, hΔ_sq]
      _ = (star Δ * Δ) * (Δ * star Δ) := by simp [Matrix.mul_assoc]
      _ = 1 := by
            rw [Matrix.mem_unitaryGroup_iff'.mp hΔ_unit, Matrix.mem_unitaryGroup_iff.mp hΔ_unit,
              mul_one]
  -- Since `star O₁C * O₁C = 1 = O₁Cᵀ * O₁C`, we have `star O₁C = O₁Cᵀ`, so `O₁C` is real!
  have hO₁C_real : ∀ i j, (O₁C i j).im = 0 := by
    have hstar_eq_trans : star O₁C = O₁Cᵀ := by
      have h1 := Matrix.mem_unitaryGroup_iff.mp hO₁C_unit
      calc star O₁C = star O₁C * 1 := (mul_one _).symm
        _ = star O₁C * (O₁C * star O₁C) := by rw [h1]
        _ = (star O₁C * O₁C) * star O₁C := (Matrix.mul_assoc _ _ _).symm
        _ = (O₁Cᵀ * O₁C) * star O₁C := by rw [Matrix.mem_unitaryGroup_iff'.mp hO₁C_unit, hO₁C_orth]
        _ = O₁Cᵀ * (O₁C * star O₁C) := Matrix.mul_assoc _ _ _
        _ = O₁Cᵀ := by rw [h1, mul_one]
    intro i j
    have hij := congrFun (congrFun hstar_eq_trans j) i
    simp only [Matrix.star_apply, Matrix.transpose_apply, Complex.star_def] at hij
    have him := congrArg Complex.im hij
    simp only [Complex.conj_im] at him
    linarith
  let O₁ : Matrix (Fin 4) (Fin 4) ℝ := O₁C.map Complex.re
  have hO₁_map : O₁.map Complex.ofReal = O₁C := by
    ext i j
    apply Complex.ext
    · simp [O₁]
    · simp [hO₁C_real i j]
  have hO₁_SO : O₁ ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ := by
    refine ⟨?_, ?_⟩
    · change O₁ ∈ Matrix.orthogonalGroup (Fin 4) ℝ
      rw [Matrix.mem_orthogonalGroup_iff']
      ext i j
      have hij := congrFun (congrFun hO₁C_orth i) j
      rw [← hO₁_map] at hij
      have hre := congrArg Complex.re hij
      rw [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_four] at hre ⊢
      simpa [Matrix.transpose_apply, Complex.mul_re, apply_ite Complex.re] using hre
    · change O₁.det = 1
      have hdetC : O₁C.det = 1 := by
        rw [Matrix.det_mul, Matrix.det_mul, hW_det, hO₂C_det, star_eq_conjTranspose,
          Matrix.det_conjTranspose, hΔ_det]; simp
      have hmap := Complex.ofRealHom.map_det O₁
      rw [show Complex.ofRealHom.mapMatrix O₁ = O₁C from hO₁_map, hdetC] at hmap
      exact Complex.ofReal_injective (by simpa using hmap)
  -- Step 7: Recover `W = O₁C * Δ * O₂Cᵀ` and conjugate back by `magicBasis`!
  have hW_fac : W = O₁C * Δ * O₂Cᵀ := by
    calc W = W * (O₂C * star O₂C) := by rw [Matrix.mem_unitaryGroup_iff.mp hO₂C_unit, mul_one]
      _ = (W * O₂C) * (star Δ * Δ) * O₂Cᵀ := by
            rw [Matrix.mem_unitaryGroup_iff'.mp hΔ_unit, mul_one, ← hO₂C_star,
              Matrix.mul_assoc W O₂C (star O₂C)]
      _ = O₁C * Δ * O₂Cᵀ := by dsimp only [O₁C]; simp only [Matrix.mul_assoc]
  have hO₂t_SO : O₂ᵀ ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ := by
    refine ⟨?_, by change (O₂ᵀ).det = 1; rw [Matrix.det_transpose, hO₂_det]⟩
    change O₂ᵀ ∈ Matrix.orthogonalGroup (Fin 4) ℝ
    rw [Matrix.mem_orthogonalGroup_iff, Matrix.transpose_transpose]
    exact (Matrix.mem_orthogonalGroup_iff' (Fin 4) ℝ).1 hO₂_SO.1
  obtain ⟨A₁, B₁, hA₁, hB₁, hKron1⟩ := exists_kron_of_SO4 hO₁_SO
  obtain ⟨C₁, D₁, hC₁, hD₁, hKron2⟩ := exists_kron_of_SO4 hO₂t_SO
  refine ⟨A₁, B₁, C₁, D₁, α, hA₁, hB₁, hC₁, hD₁, hα_sum, ?_⟩
  have hV_eq : V = magicBasis * W * star magicBasis := by
    calc V = (magicBasis * star magicBasis) * V * (magicBasis * star magicBasis) := by
          rw [Matrix.mem_unitaryGroup_iff.mp hM, one_mul, mul_one]
      _ = magicBasis * W * star magicBasis := by simp [W, Matrix.mul_assoc]
  have hM_mul : star magicBasis * magicBasis = 1 := Matrix.mem_unitaryGroup_iff'.mp hM
  rw [hV_eq, hW_fac, ← hO₁_map, show O₂Cᵀ = O₂ᵀ.map Complex.ofReal by ext i j; rfl]
  rw [← hKron1, ← hKron2]
  simp only [Matrix.mul_assoc]
  have hcancel (X Y : Matrix (Fin 4) (Fin 4) ℂ) :
      X * (star magicBasis * (magicBasis * Y)) = X * Y := by
    rw [← Matrix.mul_assoc (star magicBasis), hM_mul, one_mul]
  rw [hcancel, hcancel]

/-! ### Vatan–Williams 3-CNOT circuit `su4_gen` (`main.tex:752-759`) -/

/-- The 3-CNOT circuit `su4_gen` (`main.tex:753-757`):
`[B]_0 [A]_1 [X]^0_1 [R_y(θ₂)]_0 [X]^1_0 [R_y(θ₁)]_0 [R_z(θ₃)]_1 [X]^0_1 [D]_0 [C]_1`. -/
@[expose] noncomputable def su4GenGate (A B C D : Cslib.Quantum.Gate 1) (θ₁ θ₂ θ₃ : ℝ) :
    Cslib.Quantum.Gate 2 :=
  place1 (0 : Fin 2) B * place1 (1 : Fin 2) A *
    cnotAt (0 : Fin 2) 1 (by decide) *
    place1 (0 : Fin 2) (rotYGate θ₂) *
    cnotAt (1 : Fin 2) 0 (by decide) *
    place1 (0 : Fin 2) (rotYGate θ₁) *
    place1 (1 : Fin 2) (rotZGate θ₃) *
    cnotAt (0 : Fin 2) 1 (by decide) *
    place1 (0 : Fin 2) D * place1 (1 : Fin 2) C

/-- Matrix version of the 3-CNOT middle kernel `G_mid(θ₁, θ₂, θ₃)` on `Fin 4`. -/
private noncomputable def su4MidMat (θ₁ θ₂ θ₃ : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  let c01 : Matrix (Fin 4) (Fin 4) ℂ := !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0]
  let c10 : Matrix (Fin 4) (Fin 4) ℂ := !![1, 0, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0; 0, 1, 0, 0]
  c01 * kron4 (rotYMat θ₂) 1 * c10 * kron4 (rotYMat θ₁) (rotZMat θ₃) * c01

/-- Pure polynomial core of `vatan_williams_mid_identity`, parameterized by `ω = e^{iπ/4}` and
`e_k = e^{iα_k/2}`. Factored into explicit `4 × 4` matrix steps so each entry closes in
milliseconds. -/
private lemma vatan_williams_mid_alg (ω e1 e2 e3 : ℂ) (hω : ω ^ 4 = -1)
    (he1 : e1 ≠ 0) (he2 : e2 ≠ 0) (he3 : e3 ≠ 0) :
    let rzP : Matrix (Fin 2) (Fin 2) ℂ := !![-ω ^ 3, 0; 0, ω]
    let rzM : Matrix (Fin 2) (Fin 2) ℂ := !![ω, 0; 0, -ω ^ 3]
    let rz3 : Matrix (Fin 2) (Fin 2) ℂ := !![ω * e1 * e2, 0; 0, -ω ^ 3 * e1⁻¹ * e2⁻¹]
    let c1 : ℂ := (ω * e2 * e3 - ω ^ 3 * e2⁻¹ * e3⁻¹) / 2
    let s1 : ℂ := (ω * e2⁻¹ * e3⁻¹ - ω ^ 3 * e2 * e3) / 2
    let ry1 : Matrix (Fin 2) (Fin 2) ℂ := !![c1, -s1; s1, c1]
    let c2 : ℂ := (-ω ^ 3 * e1⁻¹ * e3⁻¹ + ω * e1 * e3) / 2
    let s2 : ℂ := (ω ^ 3 * e1 * e3 - ω * e1⁻¹ * e3⁻¹) / 2
    let ry2 : Matrix (Fin 2) (Fin 2) ℂ := !![c2, -s2; s2, c2]
    let c01 : Matrix (Fin 4) (Fin 4) ℂ := !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0]
    let c10 : Matrix (Fin 4) (Fin 4) ℂ := !![1, 0, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0; 0, 1, 0, 0]
    let M0 : Matrix (Fin 4) (Fin 4) ℂ :=
      !![0, ω ^ 2, -1, 0;
         -1, 0, 0, ω ^ 2;
         1, 0, 0, ω ^ 2;
         0, -ω ^ 2, -1, 0]
    let M0h : Matrix (Fin 4) (Fin 4) ℂ :=
      !![0, -1, 1, 0;
         -ω ^ 2, 0, 0, ω ^ 2;
         -1, 0, 0, -1;
         0, -ω ^ 2, -ω ^ 2, 0]
    let D : Matrix (Fin 4) (Fin 4) ℂ :=
      Matrix.diagonal ![e1⁻¹ ^ 2 * e2⁻¹ ^ 2 * e3⁻¹ ^ 2, e1 ^ 2, e2 ^ 2, e3 ^ 2]
    kron4 1 rzP * (c01 * kron4 ry2 1 * c10 * kron4 ry1 rz3 * c01) * kron4 rzM 1 =
      (ω / 2) • (M0 * D * M0h) := by
  intro rzP rzM rz3 c1 s1 ry1 c2 s2 ry2 c01 c10 M0 M0h D
  let z3p : ℂ := ω * e1 * e2
  let z3m : ℂ := -ω ^ 3 * e1⁻¹ * e2⁻¹
  let d0 : ℂ := e1⁻¹ ^ 2 * e2⁻¹ ^ 2 * e3⁻¹ ^ 2
  let d1 : ℂ := e1 ^ 2
  let d2 : ℂ := e2 ^ 2
  let d3 : ℂ := e3 ^ 2
  -- Step 1: Simplify the middle product
  -- `c01 * kron4 ry2 1 * c10 * kron4 ry1 rz3 * c01` step-by-step.
  have hS1 : kron4 ry1 rz3 * c01 =
      !![c1 * z3p, 0, 0, -s1 * z3p;
         0, c1 * z3m, -s1 * z3m, 0;
         s1 * z3p, 0, 0, c1 * z3p;
         0, s1 * z3m, c1 * z3m, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [kron4, fin4EquivFin2Prod, ry1, rz3, c01, z3p, z3m, Matrix.mul_apply, Fin.sum_univ_four]
  have hS2 : c10 * (kron4 ry1 rz3 * c01) =
      !![c1 * z3p, 0, 0, -s1 * z3p;
         0, s1 * z3m, c1 * z3m, 0;
         s1 * z3p, 0, 0, c1 * z3p;
         0, c1 * z3m, -s1 * z3m, 0] := by
    rw [hS1]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [c10, Matrix.mul_apply, Fin.sum_univ_four]
  have hS3 : kron4 ry2 1 * (c10 * (kron4 ry1 rz3 * c01)) =
      !![(c2 * c1 - s2 * s1) * z3p, 0, 0, (-c2 * s1 - s2 * c1) * z3p;
         0, (c2 * s1 - s2 * c1) * z3m, (c2 * c1 + s2 * s1) * z3m, 0;
         (s2 * c1 + c2 * s1) * z3p, 0, 0, (-s2 * s1 + c2 * c1) * z3p;
         0, (s2 * s1 + c2 * c1) * z3m, (s2 * c1 - c2 * s1) * z3m, 0] := by
    rw [hS2]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [kron4, fin4EquivFin2Prod, ry2, Matrix.mul_apply, Matrix.one_apply,
        Fin.sum_univ_four] <;> ring
  have hS4 : c01 * (kron4 ry2 1 * (c10 * (kron4 ry1 rz3 * c01))) =
      !![(c2 * c1 - s2 * s1) * z3p, 0, 0, (-c2 * s1 - s2 * c1) * z3p;
         0, (c2 * s1 - s2 * c1) * z3m, (c2 * c1 + s2 * s1) * z3m, 0;
         0, (s2 * s1 + c2 * c1) * z3m, (s2 * c1 - c2 * s1) * z3m, 0;
         (s2 * c1 + c2 * s1) * z3p, 0, 0, (-s2 * s1 + c2 * c1) * z3p] := by
    rw [hS3]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [c01, Matrix.mul_apply, Fin.sum_univ_four]
  have hLHS : kron4 1 rzP * (c01 * kron4 ry2 1 * c10 * kron4 ry1 rz3 * c01) * kron4 rzM 1 =
      !![(-ω ^ 3) * ((c2 * c1 - s2 * s1) * z3p) * ω, 0, 0,
           (-ω ^ 3) * ((-c2 * s1 - s2 * c1) * z3p) * (-ω ^ 3);
         0, ω * ((c2 * s1 - s2 * c1) * z3m) * ω, ω * ((c2 * c1 + s2 * s1) * z3m) * (-ω ^ 3), 0;
         0, (-ω ^ 3) * ((s2 * s1 + c2 * c1) * z3m) * ω,
           (-ω ^ 3) * ((s2 * c1 - c2 * s1) * z3m) * (-ω ^ 3), 0;
         ω * ((s2 * c1 + c2 * s1) * z3p) * ω, 0, 0,
           ω * ((-s2 * s1 + c2 * c1) * z3p) * (-ω ^ 3)] := by
    have hassoc : c01 * kron4 ry2 1 * c10 * kron4 ry1 rz3 * c01 =
        c01 * (kron4 ry2 1 * (c10 * (kron4 ry1 rz3 * c01))) := by simp [Matrix.mul_assoc]
    rw [hassoc, hS4]
    have hL : kron4 1 rzP *
        !![(c2 * c1 - s2 * s1) * z3p, 0, 0, (-c2 * s1 - s2 * c1) * z3p;
           0, (c2 * s1 - s2 * c1) * z3m, (c2 * c1 + s2 * s1) * z3m, 0;
           0, (s2 * s1 + c2 * c1) * z3m, (s2 * c1 - c2 * s1) * z3m, 0;
           (s2 * c1 + c2 * s1) * z3p, 0, 0, (-s2 * s1 + c2 * c1) * z3p] =
        !![(-ω ^ 3) * ((c2 * c1 - s2 * s1) * z3p), 0, 0, (-ω ^ 3) * ((-c2 * s1 - s2 * c1) * z3p);
           0, ω * ((c2 * s1 - s2 * c1) * z3m), ω * ((c2 * c1 + s2 * s1) * z3m), 0;
           0, (-ω ^ 3) * ((s2 * s1 + c2 * c1) * z3m), (-ω ^ 3) * ((s2 * c1 - c2 * s1) * z3m), 0;
           ω * ((s2 * c1 + c2 * s1) * z3p), 0, 0, ω * ((-s2 * s1 + c2 * c1) * z3p)] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [kron4, fin4EquivFin2Prod, rzP, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_four]
    rw [hL]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [kron4, fin4EquivFin2Prod, rzM, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_four]
  -- Step 2: Simplify the RHS `(ω / 2) • (M0 * D * M0h)`.
  have hRHS : (ω / 2) • (M0 * D * M0h) =
      !![(ω / 2) * (d1 + d2), 0, 0, (ω / 2) * (-d1 + d2);
         0, (ω / 2) * (d0 + d3), (ω / 2) * (-d0 + d3), 0;
         0, (ω / 2) * (-d0 + d3), (ω / 2) * (d0 + d3), 0;
         (ω / 2) * (-d1 + d2), 0, 0, (ω / 2) * (d1 + d2)] := by
    have hMD : M0 * D =
        !![0, ω ^ 2 * d1, -d2, 0;
           -d0, 0, 0, ω ^ 2 * d3;
           d0, 0, 0, ω ^ 2 * d3;
           0, -ω ^ 2 * d1, -d2, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [M0, D, d0, d1, d2, d3, Matrix.mul_apply, Fin.sum_univ_four]
    rw [hMD]
    have hω4_mul (x : ℂ) : ω ^ 2 * x * ω ^ 2 = -x := by linear_combination x * hω
    ext i j; fin_cases i <;> fin_cases j <;> simp [M0h, hω4_mul]
  -- Step 3: Close the 4 scalar identities (with `ω^4 = -1`)!
  have h5 : ω ^ 5 = -ω := by linear_combination ω * hω
  have h6 : ω ^ 6 = -ω ^ 2 := by linear_combination ω ^ 2 * hω
  have h8 : ω ^ 8 = 1 := by linear_combination (ω ^ 4 - 1) * hω
  have h9 : ω ^ 9 = ω := by linear_combination ω * h8
  have hp1 : c2 * c1 - s2 * s1 = (e1 * e2⁻¹ + e1⁻¹ * e2) / 2 := by
    dsimp only [c1, s1, c2, s2]
    field_simp [he1, he2, he3]; ring_nf
    simp only [hω, h6]; ring
  have hp2 : c2 * s1 + s2 * c1 = ω ^ 2 * (e1 * e2⁻¹ - e1⁻¹ * e2) / 2 := by
    dsimp only [c1, s1, c2, s2]
    field_simp [he1, he2, he3]; ring_nf
    simp only [h6]; ring
  have hp3 : c2 * s1 - s2 * c1 = (e1⁻¹ * e2⁻¹ * e3⁻¹ ^ 2 + e1 * e2 * e3 ^ 2) / 2 := by
    dsimp only [c1, s1, c2, s2]
    field_simp [he1, he2, he3]; ring_nf
    simp only [hω, h6]; ring
  have hp4 : c2 * c1 + s2 * s1 = ω ^ 2 * (e1 * e2 * e3 ^ 2 - e1⁻¹ * e2⁻¹ * e3⁻¹ ^ 2) / 2 := by
    dsimp only [c1, s1, c2, s2]
    field_simp [he1, he2, he3]; ring_nf
    simp only [h6]; ring
  have hneg1 : -c2 * s1 - s2 * c1 = -(c2 * s1 + s2 * c1) := by ring
  have hneg2 : s2 * c1 + c2 * s1 = c2 * s1 + s2 * c1 := by ring
  have hneg3 : -s2 * s1 + c2 * c1 = c2 * c1 - s2 * s1 := by ring
  have hneg4 : s2 * s1 + c2 * c1 = c2 * c1 + s2 * s1 := by ring
  have hneg5 : s2 * c1 - c2 * s1 = -(c2 * s1 - s2 * c1) := by ring
  have hmat4 (a00 a03 a11 a12 a21 a22 a30 a33 b00 b03 b11 b12 b21 b22 b30 b33 : ℂ)
      (h00 : a00 = b00) (h03 : a03 = b03) (h11 : a11 = b11) (h12 : a12 = b12)
      (h21 : a21 = b21) (h22 : a22 = b22) (h30 : a30 = b30) (h33 : a33 = b33) :
      (!![a00, 0, 0, a03; 0, a11, a12, 0; 0, a21, a22, 0; a30, 0, 0, a33] :
        Matrix (Fin 4) (Fin 4) ℂ) =
      !![b00, 0, 0, b03; 0, b11, b12, 0; 0, b21, b22, 0; b30, 0, 0, b33] := by
    subst h00 h03 h11 h12 h21 h22 h30 h33; rfl
  rw [hLHS, hRHS]
  apply hmat4
  · rw [hp1]; dsimp only [z3p, d1, d2]; field_simp [he1, he2]; ring_nf; simp only [h5]; ring
  · rw [hneg1, hp2]; dsimp only [z3p, d1, d2]; field_simp [he1, he2]; ring_nf; simp only [h9]
  · rw [hp3]; dsimp only [z3m, d0, d3]; field_simp [he1, he2, he3]; ring_nf; simp only [h5]; ring
  · rw [hp4]; dsimp only [z3m, d0, d3]; field_simp [he1, he2, he3]; ring_nf; simp only [h9]
  · rw [hneg4, hp4]; dsimp only [z3m, d0, d3]; field_simp [he1, he2, he3]; ring_nf
    simp only [h9]
  · rw [hneg5, hp3]; dsimp only [z3m, d0, d3]; field_simp [he1, he2, he3]; ring_nf
    simp only [h9]
  · rw [hneg2, hp2]; dsimp only [z3p, d1, d2]; field_simp [he1, he2]; ring_nf; simp only [h5]; ring
  · rw [hneg3, hp1]; dsimp only [z3p, d1, d2]; field_simp [he1, he2]; ring_nf; simp only [h5]; ring

/-- Explicit trigonometric/exponential identity:
`(I ⊗ R_z(π/2)) · G_mid(π/2 + α₂ + α₃, -π/2 - α₁ - α₃, -π/2 - α₁ - α₂) · (R_z(-π/2) ⊗ I)
  = e^{iπ/4} · M_q diag(e^{iα₀}, e^{iα₁}, e^{iα₂}, e^{iα₃}) M_q†`
whenever `α₀ + α₁ + α₂ + α₃ = 0`. -/
private lemma vatan_williams_mid_identity (α : Fin 4 → ℝ) (hsum : ∑ j : Fin 4, α j = 0) :
    kron4 1 (rotZMat (Real.pi / 2)) *
      su4MidMat (Real.pi / 2 + α 2 + α 3) (-(Real.pi / 2) - α 1 - α 3)
        (-(Real.pi / 2) - α 1 - α 2) *
      kron4 (rotZMat (-(Real.pi / 2))) 1 =
    Complex.exp (Complex.I * (Real.pi / 4 : ℝ)) •
      (magicBasis * Matrix.diagonal (fun j => Complex.exp (Complex.I * (α j : ℂ))) *
        star magicBasis) := by
  have hα0 : α 0 = -(α 1 + α 2 + α 3) := by
    rw [Fin.sum_univ_four] at hsum; linarith
  set ω : ℂ := Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ))
  set e1 : ℂ := Complex.exp (Complex.I * ((α 1 / 2 : ℝ) : ℂ))
  set e2 : ℂ := Complex.exp (Complex.I * ((α 2 / 2 : ℝ) : ℂ))
  set e3 : ℂ := Complex.exp (Complex.I * ((α 3 / 2 : ℝ) : ℂ))
  have hωI : ω ^ 2 = Complex.I := by
    rw [sq, ← Complex.exp_add]
    have h : Complex.I * ((Real.pi / 4 : ℝ) : ℂ) + Complex.I * ((Real.pi / 4 : ℝ) : ℂ) =
        ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [h, Complex.exp_mul_I]; simp
  have hω4 : ω ^ 4 = -1 := by
    calc ω ^ 4 = (ω ^ 2) ^ 2 := by ring
      _ = Complex.I ^ 2 := by rw [hωI]
      _ = -1 := Complex.I_sq
  have hω_inv : Complex.exp (Complex.I * ((-(Real.pi / 4) : ℝ) : ℂ)) = -ω ^ 3 := by
    have hmul : ω * Complex.exp (Complex.I * ((-(Real.pi / 4) : ℝ) : ℂ)) = 1 := by
      rw [← Complex.exp_add]
      have h : Complex.I * ((Real.pi / 4 : ℝ) : ℂ) +
          Complex.I * ((-(Real.pi / 4) : ℝ) : ℂ) = 0 := by push_cast; ring
      rw [h, Complex.exp_zero]
    have hmul2 : ω * (-ω ^ 3) = 1 := by linear_combination -hω4
    have hω0 : ω ≠ 0 := Complex.exp_ne_zero _
    exact mul_left_cancel₀ hω0 (hmul.trans hmul2.symm)
  have he_inv (x : ℝ) :
      Complex.exp (Complex.I * ((-(x / 2) : ℝ) : ℂ)) =
        (Complex.exp (Complex.I * ((x / 2 : ℝ) : ℂ)))⁻¹ := by
    rw [← Complex.exp_neg]; congr 1; push_cast; ring
  have he_sq (x : ℝ) :
      Complex.exp (Complex.I * (x : ℂ)) =
        (Complex.exp (Complex.I * ((x / 2 : ℝ) : ℂ))) ^ 2 := by
    rw [sq, ← Complex.exp_add]; congr 1; push_cast; ring
  have hrotZ_eq (t : ℝ) : rotZMat t =
      !![Complex.exp (Complex.I * ((-(t / 2) : ℝ) : ℂ)), 0;
         0, Complex.exp (Complex.I * ((t / 2 : ℝ) : ℂ))] := by
    rw [rotZMat_eq_blochRot, blochRot_apply]
    simp only [eZ_zero, eZ_one, eZ_two]
    ext i j; fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
    · simp only [Matrix.of_apply, Matrix.cons_val_zero]
      rw [show Complex.I * ((-(t / 2) : ℝ) : ℂ) = ((-(t / 2) : ℝ) : ℂ) * Complex.I by ring,
        Complex.exp_mul_I]
      simp; ring
    · simp
    · simp
    · simp only [Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [show Complex.I * ((t / 2 : ℝ) : ℂ) = ((t / 2 : ℝ) : ℂ) * Complex.I by ring,
        Complex.exp_mul_I]
      simp; ring
  have hrotY_eq (t : ℝ) : rotYMat t =
      let p := Complex.exp (Complex.I * ((t / 2 : ℝ) : ℂ))
      let m := Complex.exp (Complex.I * ((-(t / 2) : ℝ) : ℂ))
      !![(p + m) / 2, -((m - p) * ω ^ 2 / 2);
         (m - p) * ω ^ 2 / 2, (p + m) / 2] := by
    rw [rotYMat_eq_blochRot, blochRot_apply, hωI]
    simp only [eY_zero, eY_one, eY_two]
    have hcos : (Real.cos (t / 2) : ℂ) =
        (Complex.exp (Complex.I * ((t / 2 : ℝ) : ℂ)) +
          Complex.exp (Complex.I * ((-(t / 2) : ℝ) : ℂ))) / 2 := by
      rw [Complex.ofReal_cos, Complex.cos]
      congr 1; congr 1
      · congr 1; push_cast; ring
      · congr 1; push_cast; ring
    have hsin : (Real.sin (t / 2) : ℂ) =
        (Complex.exp (Complex.I * ((-(t / 2) : ℝ) : ℂ)) -
          Complex.exp (Complex.I * ((t / 2 : ℝ) : ℂ))) * Complex.I / 2 := by
      rw [Complex.ofReal_sin, Complex.sin]
      have h1 : Complex.I * ((-(t / 2) : ℝ) : ℂ) = -(((t / 2 : ℝ) : ℂ) * Complex.I) := by
        push_cast; ring
      have h2 : Complex.I * ((t / 2 : ℝ) : ℂ) = ((t / 2 : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [h1, h2, neg_mul]
    ext i j; fin_cases i <;> fin_cases j <;> simp [hcos, hsin]
  have hrzP : rotZMat (Real.pi / 2) = !![-ω ^ 3, 0; 0, ω] := by
    rw [hrotZ_eq]
    ext i j; fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
    · simp only [Matrix.of_apply, Matrix.cons_val_zero]
      rw [show -((Real.pi / 2) / 2) = -(Real.pi / 4) by ring, hω_inv]
    · rfl
    · rfl
    · simp only [Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [show (Real.pi / 2) / 2 = Real.pi / 4 by ring]
  have hrzM : rotZMat (-(Real.pi / 2)) = !![ω, 0; 0, -ω ^ 3] := by
    rw [hrotZ_eq]
    ext i j; fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
    · simp only [Matrix.of_apply, Matrix.cons_val_zero]
      rw [show -((-(Real.pi / 2)) / 2) = Real.pi / 4 by ring]
    · rfl
    · rfl
    · simp only [Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [show (-(Real.pi / 2)) / 2 = -(Real.pi / 4) by ring, hω_inv]
  have hrz3 : rotZMat (-(Real.pi / 2) - α 1 - α 2) =
      !![ω * e1 * e2, 0; 0, -ω ^ 3 * e1⁻¹ * e2⁻¹] := by
    rw [hrotZ_eq]
    have hp : Complex.exp (Complex.I * (((-(Real.pi / 2) - α 1 - α 2) / 2 : ℝ) : ℂ)) =
        -ω ^ 3 * e1⁻¹ * e2⁻¹ := by
      rw [← hω_inv, ← he_inv (α 1), ← he_inv (α 2), ← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast; ring
    have hm : Complex.exp (Complex.I * ((-((-(Real.pi / 2) - α 1 - α 2) / 2) : ℝ) : ℂ)) =
        ω * e1 * e2 := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    rw [hp, hm]
  have hry1 : rotYMat (Real.pi / 2 + α 2 + α 3) =
      let c1 : ℂ := (ω * e2 * e3 - ω ^ 3 * e2⁻¹ * e3⁻¹) / 2
      let s1 : ℂ := (ω * e2⁻¹ * e3⁻¹ - ω ^ 3 * e2 * e3) / 2
      !![c1, -s1; s1, c1] := by
    rw [hrotY_eq]
    have hp : Complex.exp (Complex.I * (((Real.pi / 2 + α 2 + α 3) / 2 : ℝ) : ℂ)) =
        ω * e2 * e3 := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    have hm : Complex.exp (Complex.I * ((-((Real.pi / 2 + α 2 + α 3) / 2) : ℝ) : ℂ)) =
        -ω ^ 3 * e2⁻¹ * e3⁻¹ := by
      rw [← hω_inv, ← he_inv (α 2), ← he_inv (α 3), ← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast; ring
    dsimp only; rw [hp, hm]
    have h1 : (ω * e2 * e3 + -ω ^ 3 * e2⁻¹ * e3⁻¹) / 2 =
        (ω * e2 * e3 - ω ^ 3 * e2⁻¹ * e3⁻¹) / 2 := by ring
    have h2 : (-ω ^ 3 * e2⁻¹ * e3⁻¹ - ω * e2 * e3) * ω ^ 2 / 2 =
        (ω * e2⁻¹ * e3⁻¹ - ω ^ 3 * e2 * e3) / 2 := by
      linear_combination -(ω * e2⁻¹ * e3⁻¹ / 2) * hω4
    rw [h1, h2]
  have hry2 : rotYMat (-(Real.pi / 2) - α 1 - α 3) =
      let c2 : ℂ := (-ω ^ 3 * e1⁻¹ * e3⁻¹ + ω * e1 * e3) / 2
      let s2 : ℂ := (ω ^ 3 * e1 * e3 - ω * e1⁻¹ * e3⁻¹) / 2
      !![c2, -s2; s2, c2] := by
    rw [hrotY_eq]
    have hp : Complex.exp (Complex.I * (((-(Real.pi / 2) - α 1 - α 3) / 2 : ℝ) : ℂ)) =
        -ω ^ 3 * e1⁻¹ * e3⁻¹ := by
      rw [← hω_inv, ← he_inv (α 1), ← he_inv (α 3), ← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast; ring
    have hm : Complex.exp (Complex.I * ((-((-(Real.pi / 2) - α 1 - α 3) / 2) : ℝ) : ℂ)) =
        ω * e1 * e3 := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    dsimp only; rw [hp, hm]
    have h2 : (ω * e1 * e3 - -ω ^ 3 * e1⁻¹ * e3⁻¹) * ω ^ 2 / 2 =
        (ω ^ 3 * e1 * e3 - ω * e1⁻¹ * e3⁻¹) / 2 := by
      linear_combination (ω * e1⁻¹ * e3⁻¹ / 2) * hω4
    rw [h2]
  have hD : Matrix.diagonal (fun j => Complex.exp (Complex.I * (α j : ℂ))) =
      Matrix.diagonal ![e1⁻¹ ^ 2 * e2⁻¹ ^ 2 * e3⁻¹ ^ 2, e1 ^ 2, e2 ^ 2, e3 ^ 2] := by
    congr 1; ext j; fin_cases j
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, hα0]
      rw [← he_inv (α 1), ← he_inv (α 2), ← he_inv (α 3), sq, sq, sq,
        ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add,
        ← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast; ring
    · exact he_sq (α 1)
    · exact he_sq (α 2)
    · exact he_sq (α 3)
  have hRHS :
      ω • (magicBasis * Matrix.diagonal (fun j => Complex.exp (Complex.I * (α j : ℂ))) *
        star magicBasis) =
      (ω / 2) •
        (!![0, ω ^ 2, -1, 0;
            -1, 0, 0, ω ^ 2;
            1, 0, 0, ω ^ 2;
            0, -ω ^ 2, -1, 0] *
          Matrix.diagonal ![e1⁻¹ ^ 2 * e2⁻¹ ^ 2 * e3⁻¹ ^ 2, e1 ^ 2, e2 ^ 2, e3 ^ 2] *
          !![0, -1, 1, 0;
             -ω ^ 2, 0, 0, ω ^ 2;
             -1, 0, 0, -1;
             0, -ω ^ 2, -ω ^ 2, 0]) := by
    have hs2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
      rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
    have hM : magicBasis =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
          !![0, ω ^ 2, -1, 0;
             -1, 0, 0, ω ^ 2;
             1, 0, 0, ω ^ 2;
             0, -ω ^ 2, -1, 0] := by
      rw [magicBasis, hωI]
    have hMh : star magicBasis =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
          !![0, -1, 1, 0;
             -ω ^ 2, 0, 0, ω ^ 2;
             -1, 0, 0, -1;
             0, -ω ^ 2, -ω ^ 2, 0] := by
      ext i j
      rw [magicBasis, hωI]
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.star_apply]
    rw [hMh, hM, hD, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, smul_smul,
      show ω * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = ω / 2 by
        rw [mul_assoc, hs2]; ring]
  rw [su4MidMat, hrzP, hrzM, hrz3, hry1, hry2, hRHS]
  exact vatan_williams_mid_alg ω e1 e2 e3 hω4 (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
    (Complex.exp_ne_zero _)

/-- **Optimal 3-CNOT decomposition (`qc:su4_gen`, `main.tex:752-759`)**:
Every `V ∈ U(4)` (`Cslib.Quantum.Gate 2`) can be implemented up to a global phase using
`su4GenGate A B C D θ₁ θ₂ θ₃` with `A, B, C, D ∈ SU(2)`. -/
theorem exists_su4_gen_decomp (V : Cslib.Quantum.Gate 2) :
    ∃ (γ θ₁ θ₂ θ₃ : ℝ) (A B C D : Matrix.specialUnitaryGroup (Fin 2) ℂ),
      (V : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) =
        Complex.exp (Complex.I * (γ : ℂ)) •
          (su4GenGate
            (gate1OfUnitary ⟨A.1, A.2.1⟩)
            (gate1OfUnitary ⟨B.1, B.2.1⟩)
            (gate1OfUnitary ⟨C.1, C.2.1⟩)
            (gate1OfUnitary ⟨D.1, D.2.1⟩)
            θ₁ θ₂ θ₃ : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) := by
  let V₄ : Matrix (Fin 4) (Fin 4) ℂ := gate2OfUnitary.symm V
  have hV₄_unit : V₄ ∈ Matrix.unitaryGroup (Fin 4) ℂ := (gate2OfUnitary.symm V).2
  -- Extract a global phase `φ` so that `e^{-iφ} V₄ ∈ SU(4)`!
  have hdet_norm : ‖V₄.det‖ = 1 := by
    have h1 := Matrix.mem_unitaryGroup_iff.mp hV₄_unit
    have hd := congrArg Matrix.det h1
    rw [Matrix.det_mul, Matrix.det_one, star_eq_conjTranspose, Matrix.det_conjTranspose] at hd
    have hre := congrArg Complex.re hd
    simp only [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.one_re,
      Complex.ofReal_re] at hre
    nlinarith [norm_nonneg V₄.det]
  set φ : ℝ := Complex.arg V₄.det / 4
  have hdet_eq : V₄.det = Complex.exp (Complex.I * (4 * φ : ℝ)) := by
    have h := Complex.norm_mul_exp_arg_mul_I V₄.det
    rw [hdet_norm, Complex.ofReal_one, one_mul] at h
    rw [← h]; congr 1; push_cast [φ]; ring
  let V₀ : Matrix (Fin 4) (Fin 4) ℂ := Complex.exp (Complex.I * (-φ : ℝ)) • V₄
  have hV₀_SU4 : V₀ ∈ Matrix.specialUnitaryGroup (Fin 4) ℂ := by
    refine ⟨exp_I_smul_mem_unitaryGroup (-φ) hV₄_unit, ?_⟩
    change V₀.det = 1
    rw [Matrix.det_smul, Fintype.card_fin, hdet_eq, ← Complex.exp_nat_mul, ← Complex.exp_add]
    have h0 : (4 : ℕ) * (Complex.I * ((-φ : ℝ) : ℂ)) + Complex.I * ((4 * φ : ℝ) : ℂ) = 0 := by
      push_cast; ring
    rw [h0, Complex.exp_zero]
  obtain ⟨A₁, B₁, C₁, D₁, α, hA₁, hB₁, hC₁, hD₁, hsum, hKAK⟩ :=
    exists_cartan_kak_of_mem_SU4 hV₀_SU4
  -- Assemble the `SU(2)` local gates absorbing `R_z(±π/2)`!
  let B : Matrix.specialUnitaryGroup (Fin 2) ℂ := ⟨A₁, hA₁⟩
  let A : Matrix.specialUnitaryGroup (Fin 2) ℂ :=
    ⟨B₁ * rotZMat (Real.pi / 2),
      Submonoid.mul_mem _ hB₁ (blochRot_mem_specialUnitaryGroup isUnitVec_eZ _)⟩
  let D : Matrix.specialUnitaryGroup (Fin 2) ℂ :=
    ⟨rotZMat (-(Real.pi / 2)) * C₁,
      Submonoid.mul_mem _ (blochRot_mem_specialUnitaryGroup isUnitVec_eZ _) hC₁⟩
  let C : Matrix.specialUnitaryGroup (Fin 2) ℂ := ⟨D₁, hD₁⟩
  let θ₁ := Real.pi / 2 + α 2 + α 3
  let θ₂ := -(Real.pi / 2) - α 1 - α 3
  let θ₃ := -(Real.pi / 2) - α 1 - α 2
  -- Bridge `su4GenGate` to `kron4 B A * su4MidMat θ₁ θ₂ θ₃ * kron4 D C`!
  have hsymm_apply (G : Cslib.Quantum.Gate 2) (i j : Fin 4) :
      (gate2OfUnitary.symm G : Matrix (Fin 4) (Fin 4) ℂ) i j =
        G.val (fin2BoolEquivFin4.symm i) (fin2BoolEquivFin4.symm j) := by
    have h := congrFun (congrFun (congrArg Subtype.val (gate2OfUnitary.apply_symm_apply G))
      (fin2BoolEquivFin4.symm i)) (fin2BoolEquivFin4.symm j)
    rw [gate2OfUnitary_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
    exact h
  have hbridge :
      (gate2OfUnitary.symm
        (su4GenGate
          (gate1OfUnitary ⟨A.1, A.2.1⟩)
          (gate1OfUnitary ⟨B.1, B.2.1⟩)
          (gate1OfUnitary ⟨C.1, C.2.1⟩)
          (gate1OfUnitary ⟨D.1, D.2.1⟩)
          θ₁ θ₂ θ₃) : Matrix (Fin 4) (Fin 4) ℂ) =
      kron4 B.1 A.1 * su4MidMat θ₁ θ₂ θ₃ * kron4 D.1 C.1 := by
    have hc01 :
        (gate2OfUnitary.symm (cnotAt (0 : Fin 2) 1 (by decide)) : Matrix (Fin 4) (Fin 4) ℂ) =
        !![1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0] := by
      ext i j
      rw [hsymm_apply, cnotAt_eq_place2, place2_apply, Cslib.Quantum.Gate.cnot_apply]
      have hvac : ∀ p q : Fin 2 → Bool, ∀ k : Fin 2, k ≠ 0 → k ≠ 1 → p k = q k := fun _ _ k h0 h1 =>
        by fin_cases k <;> simp_all
      simp only [eq_true (hvac _ _), ↓reduceIte]
      have hsymm_val (k : Fin 4) : fin2BoolEquivFin4.symm k =
          ![k.val / 2 == 1, k.val % 2 == 1] := by
        apply fin2BoolEquivFin4.injective
        rw [fin2BoolEquivFin4.apply_symm_apply, fin2BoolEquivFin4_apply]
        fin_cases k <;> decide
      fin_cases i <;> fin_cases j <;>
        simp [hsymm_val, funext_iff, Fin.forall_fin_two, Function.update]
    have hc10 :
        (gate2OfUnitary.symm (cnotAt (1 : Fin 2) 0 (by decide)) : Matrix (Fin 4) (Fin 4) ℂ) =
        !![1, 0, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0; 0, 1, 0, 0] := by
      ext i j
      rw [hsymm_apply, cnotAt_eq_place2, place2_apply, Cslib.Quantum.Gate.cnot_apply]
      have hvac : ∀ p q : Fin 2 → Bool, ∀ k : Fin 2, k ≠ 1 → k ≠ 0 → p k = q k := fun _ _ k h1 h0 =>
        by fin_cases k <;> simp_all
      simp only [eq_true (hvac _ _), ↓reduceIte]
      have hsymm_val (k : Fin 4) : fin2BoolEquivFin4.symm k =
          ![k.val / 2 == 1, k.val % 2 == 1] := by
        apply fin2BoolEquivFin4.injective
        rw [fin2BoolEquivFin4.apply_symm_apply, fin2BoolEquivFin4_apply]
        fin_cases k <;> decide
      fin_cases i <;> fin_cases j <;>
        simp [hsymm_val, funext_iff, Fin.forall_fin_two, Function.update]
    have hkr (U₁ U₂ : Matrix.unitaryGroup (Fin 2) ℂ) :
        (gate2OfUnitary.symm
          (place1 (0 : Fin 2) (gate1OfUnitary U₁) * place1 (1 : Fin 2) (gate1OfUnitary U₂)) :
          Matrix (Fin 4) (Fin 4) ℂ) = kron4 U₁ U₂ := by
      rw [← gate2OfUnitary_kron4, gate2OfUnitary.symm_apply_apply]
    have hkr0 (U₁ : Matrix.unitaryGroup (Fin 2) ℂ) :
        (gate2OfUnitary.symm (place1 (0 : Fin 2) (gate1OfUnitary U₁)) : Matrix (Fin 4) (Fin 4) ℂ) =
          kron4 U₁ 1 := by
      have h := hkr U₁ 1
      simpa [map_one, mul_one] using h
    have hmul (X Y : Cslib.Quantum.Gate 2) :
        (gate2OfUnitary.symm (X * Y) : Matrix (Fin 4) (Fin 4) ℂ) =
          (gate2OfUnitary.symm X : Matrix (Fin 4) (Fin 4) ℂ) *
            (gate2OfUnitary.symm Y : Matrix (Fin 4) (Fin 4) ℂ) := by
      rw [map_mul, Submonoid.coe_mul]
    rw [su4GenGate]
    have hgrp :
        place1 (0 : Fin 2) (gate1OfUnitary ⟨B.1, B.2.1⟩) *
          place1 (1 : Fin 2) (gate1OfUnitary ⟨A.1, A.2.1⟩) *
          cnotAt (0 : Fin 2) 1 (by decide) *
          place1 (0 : Fin 2) (rotYGate θ₂) *
          cnotAt (1 : Fin 2) 0 (by decide) *
          place1 (0 : Fin 2) (rotYGate θ₁) *
          place1 (1 : Fin 2) (rotZGate θ₃) *
          cnotAt (0 : Fin 2) 1 (by decide) *
          place1 (0 : Fin 2) (gate1OfUnitary ⟨D.1, D.2.1⟩) *
          place1 (1 : Fin 2) (gate1OfUnitary ⟨C.1, C.2.1⟩) =
        (place1 (0 : Fin 2) (gate1OfUnitary ⟨B.1, B.2.1⟩) *
          place1 (1 : Fin 2) (gate1OfUnitary ⟨A.1, A.2.1⟩)) *
          (cnotAt (0 : Fin 2) 1 (by decide) *
            (place1 (0 : Fin 2) (rotYGate θ₂) *
              (cnotAt (1 : Fin 2) 0 (by decide) *
                ((place1 (0 : Fin 2) (rotYGate θ₁) * place1 (1 : Fin 2) (rotZGate θ₃)) *
                  cnotAt (0 : Fin 2) 1 (by decide))))) *
          (place1 (0 : Fin 2) (gate1OfUnitary ⟨D.1, D.2.1⟩) *
            place1 (1 : Fin 2) (gate1OfUnitary ⟨C.1, C.2.1⟩)) := by
      simp [mul_assoc]
    rw [hgrp, hmul, hmul, hkr, hkr, hmul, hc01, hmul, rotYGate_eq_blochRotGate,
      blochRotGate_eq_gate1, hkr0, hmul, hc10, hmul, rotYGate_eq_blochRotGate,
      rotZGate_eq_blochRotGate, blochRotGate_eq_gate1, blochRotGate_eq_gate1, hkr, hc01]
    simp only [su4MidMat, rotYMat_eq_blochRot, rotZMat_eq_blochRot, Matrix.mul_assoc]
  have hprod :
      kron4 B.1 A.1 * su4MidMat θ₁ θ₂ θ₃ * kron4 D.1 C.1 =
        Complex.exp (Complex.I * (Real.pi / 4 : ℝ)) • V₀ := by
    have hBA : kron4 B.1 A.1 = kron4 A₁ B₁ * kron4 1 (rotZMat (Real.pi / 2)) := by
      rw [kron4_mul, mul_one]
    have hDC : kron4 D.1 C.1 = kron4 (rotZMat (-(Real.pi / 2))) 1 * kron4 C₁ D₁ := by
      rw [kron4_mul, one_mul]
    rw [hBA, hDC, Matrix.mul_assoc, Matrix.mul_assoc,
      ← Matrix.mul_assoc (kron4 1 (rotZMat (Real.pi / 2))),
      ← Matrix.mul_assoc (kron4 1 (rotZMat (Real.pi / 2)) * su4MidMat θ₁ θ₂ θ₃),
      vatan_williams_mid_identity α hsum, Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc,
      ← hKAK]
  refine ⟨φ - Real.pi / 4, θ₁, θ₂, θ₃, A, B, C, D, ?_⟩
  have hV₄_eq : V₄ = Complex.exp (Complex.I * ((φ - Real.pi / 4 : ℝ) : ℂ)) •
      (kron4 B.1 A.1 * su4MidMat θ₁ θ₂ θ₃ * kron4 D.1 C.1) := by
    rw [hprod, smul_smul, ← Complex.exp_add]
    dsimp only [V₀]
    rw [smul_smul, ← Complex.exp_add]
    have h0 : Complex.I * ((φ - Real.pi / 4 : ℝ) : ℂ) +
        Complex.I * ((Real.pi / 4 : ℝ) : ℂ) +
        Complex.I * ((-φ : ℝ) : ℂ) = 0 := by push_cast; ring
    rw [h0, Complex.exp_zero, one_smul]
  rw [← hbridge] at hV₄_eq
  ext y x
  have h := congrFun (congrFun hV₄_eq (fin2BoolEquivFin4 y)) (fin2BoolEquivFin4 x)
  have hsub_at (G : Cslib.Quantum.Gate 2) :
      (gate2OfUnitary.symm G : Matrix (Fin 4) (Fin 4) ℂ)
        (fin2BoolEquivFin4 y) (fin2BoolEquivFin4 x) = G.val y x := by
    rw [← gate2OfUnitary_apply, gate2OfUnitary.apply_symm_apply]
  simpa [V₄, Matrix.smul_apply, hsub_at] using h

lemma su4GenGate_eq_prod (A B C D : Cslib.Quantum.Gate 1) (θ₁ θ₂ θ₃ : ℝ) :
    su4GenGate A B C D θ₁ θ₂ θ₃ =
      place1 (0 : Fin 2) B * place1 (1 : Fin 2) A *
        cnotAt (0 : Fin 2) 1 (by decide) *
        place1 (0 : Fin 2) (rotYGate θ₂) *
        cnotAt (1 : Fin 2) 0 (by decide) *
        place1 (0 : Fin 2) (rotYGate θ₁) *
        place1 (1 : Fin 2) (rotZGate θ₃) *
        cnotAt (0 : Fin 2) 1 (by decide) *
        place1 (0 : Fin 2) D * place1 (1 : Fin 2) C :=
  rfl

end Papers.arxiv_2402_12356
