module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marvin Richter, Abhishek Y. Dubey, Axel
   Plinge, Christopher Mutschler, Daniel D. Scherer, Michael J. Hartmann, "Quantum Wasserstein
   Compilation: Unitary Compilation using the Quantum Earth Mover's Distance", arXiv:2409.05849,
   https://arxiv.org/abs/2409.05849. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_05849.Defs
import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Wasserstein Distance of Order 1: Norm Bounds and Strong Duality

This module establishes the core theory of the quantum Wasserstein distance of order 1
(`quantumW1Norm`, `quantumW1Dist`) and the quantum Lipschitz constant (`quantumLipschitzNorm`)
used in Section 2.3 and Appendix A of arXiv:2409.05849:

- **Operator-norm / trace-norm duality** on Hermitian matrices and single-qubit Lipschitz duality
  (`qubitLipschitz_eq_dual`) via Hahn–Banach.
- **Trace-norm containment (`eq:W1-Trace-norm` / `eq:W1-norm-bounded-Trace-norm`)**:
  `(1 / 2) * (ρ - σ).traceNorm ≤ quantumW1Dist ρ σ ≤ (n / 2) * (ρ - σ).traceNorm` for all
  `n`-qubit density matrices `ρ, σ` (and more generally for all traceless Hermitian operators `X`).
- **Norm properties** of `quantumW1Norm` on traceless Hermitian operators (`quantumW1Norm_add_le`,
  `quantumW1Norm_smul`, `quantumW1Norm_eq_zero_iff`, `quantumW1Dist_comm`).
- **Proposition 1 (`prop:dual-form-EM`, `eqn:dual-EM`)**: Strong duality between the primal
  `quantumW1Dist` and the dual maximization `quantumW1Dual` over Hermitian observables `H` with
  `quantumLipschitzNorm H ≤ 1`, including attainment by a traceless Hermitian observable
  (`exists_optimal_observable_quantumW1Norm`, `isGreatest_quantumW1Dual`, `quantumW1Dist_eq_dual`).

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) only.
-/

public section

noncomputable section

open Matrix
open scoped ComplexOrder Kronecker Matrix.Norms.L2Operator InnerProductSpace

namespace Papers.arxiv_2409_05849

/-! ### Real Hermitian subspaces and Riesz representation -/

/-- Real subspace of Hermitian matrices on an index type `ι`. -/
private def hermSubmodule (ι : Type*) :
    Submodule ℝ (Matrix ι ι ℂ) where
  carrier := { A | A.IsHermitian }
  add_mem' ha hb := ha.add hb
  zero_mem' := Matrix.isHermitian_zero
  smul_mem' r a ha := by
    rw [Set.mem_ofPred_eq, Matrix.IsHermitian]
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Complex.real_smul, star_mul',
      Complex.star_def, Complex.conj_ofReal]
    have h := congrFun₂ ha i j
    simp only [Matrix.conjTranspose_apply, Complex.star_def] at h
    rw [h]

/-- Real subspace of traceless Hermitian `n`-qubit matrices. -/
private def tracelessHermSubmodule (n : ℕ) : Submodule ℝ (QubitMatrix n) where
  carrier := { A | A.IsHermitian ∧ A.trace = 0 }
  add_mem' ha hb := ⟨ha.1.add hb.1, by rw [Matrix.trace_add, ha.2, hb.2, add_zero]⟩
  zero_mem' := ⟨Matrix.isHermitian_zero, Matrix.trace_zero _ _⟩
  smul_mem' r a ha :=
    ⟨(hermSubmodule (QubitIndex n)).smul_mem r ha.1, by
      change ((r : ℂ) • a).trace = 0
      rw [Matrix.trace_smul, ha.2, smul_zero]⟩

/-- Real-linear embedding of complex `ι × ι` matrices into `EuclideanSpace ℝ ((ι × ι) ⊕ (ι × ι))`
by real and imaginary entries, turning `Re Tr(Aᴴ B)` into the standard real Euclidean inner
product. -/
private def matToRealEuclid (ι : Type*) :
    Matrix ι ι ℂ ≃ₗ[ℝ] EuclideanSpace ℝ ((ι × ι) ⊕ (ι × ι)) where
  toFun A := WithLp.toLp 2 (Sum.elim (fun p ↦ (A p.1 p.2).re) (fun p ↦ (A p.1 p.2).im))
  invFun x i j := ((x.ofLp (Sum.inl (i, j)) : ℂ) + (x.ofLp (Sum.inr (i, j)) : ℂ) * Complex.I)
  left_inv A := by ext i j; simp [Complex.re_add_im]
  right_inv x := by ext k; rcases k with ⟨i, j⟩ | ⟨i, j⟩ <;> simp
  map_add' A B := by ext k; rcases k with ⟨i, j⟩ | ⟨i, j⟩ <;> simp
  map_smul' r A := by ext k; rcases k with ⟨i, j⟩ | ⟨i, j⟩ <;> simp

/-- The standard real Euclidean inner product of `matToRealEuclid A` and `matToRealEuclid B`
equals `Re Tr(Aᴴ B)`. -/
private theorem inner_matToRealEuclid {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℂ) :
    @inner ℝ _ _ (matToRealEuclid ι A) (matToRealEuclid ι B) = (Aᴴ * B).trace.re := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fintype.sum_sum_type,
    Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Pi.star_apply, star_trivial, Matrix.trace, Matrix.diag_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum, Complex.mul_re,
    Complex.star_def, Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add]
  rw [← Finset.sum_add_distrib]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change (B i j).re * (A i j).re + (B i j).im * (A i j).im =
    (A i j).re * (B i j).re + (A i j).im * (B i j).im
  ring

/-- Riesz representation on any real subspace `S` of Hermitian matrices: every real-linear
functional on `S` is given by `Y ↦ Re Tr(G Y)` for some `G ∈ S`. -/
private theorem exists_riesz_on_herm_submodule {ι : Type*} [Fintype ι]
    (S : Submodule ℝ (Matrix ι ι ℂ)) (hS : ∀ A ∈ S, A.IsHermitian)
    (f : S →ₗ[ℝ] ℝ) :
    ∃ G : Matrix ι ι ℂ, G ∈ S ∧
      ∀ Y : Matrix ι ι ℂ, (hY : Y ∈ S) → f ⟨Y, hY⟩ = (G * Y).trace.re := by
  let E := EuclideanSpace ℝ ((ι × ι) ⊕ (ι × ι))
  let T : Submodule ℝ E := S.map (matToRealEuclid ι).toLinearMap
  let eST : S ≃ₗ[ℝ] T := (matToRealEuclid ι).submoduleMap S
  let fT : StrongDual ℝ T := (f.comp eST.symm.toLinearMap).toContinuousLinearMap
  let gT : T := (InnerProductSpace.toDual ℝ T).symm fT
  let Gsub : S := eST.symm gT
  refine ⟨Gsub.1, Gsub.2, fun Y hY ↦ ?_⟩
  have h1 : f ⟨Y, hY⟩ = fT (eST ⟨Y, hY⟩) := by
    simp [fT, eST]
  have h2 : fT (eST ⟨Y, hY⟩) = @inner ℝ _ _ gT (eST ⟨Y, hY⟩) := by
    have h := LinearIsometryEquiv.apply_symm_apply (InnerProductSpace.toDual ℝ T) fT
    exact (congrArg (fun φ : StrongDual ℝ T ↦ φ (eST ⟨Y, hY⟩)) h).symm
  have hgT_eq : (gT : E) = matToRealEuclid ι Gsub.1 :=
    (congrArg Subtype.val (eST.apply_symm_apply gT)).symm
  have heY_eq : ((eST ⟨Y, hY⟩ : T) : E) = matToRealEuclid ι Y := rfl
  rw [h1, h2]
  change @inner ℝ _ _ (gT : E) ((eST ⟨Y, hY⟩ : T) : E) = (Gsub.1 * Y).trace.re
  rw [hgT_eq, heY_eq, inner_matToRealEuclid, (hS Gsub.1 Gsub.2).eq]

/-- If a Hermitian matrix `A` satisfies `Re Tr(A * A) = 0`, then `A = 0`. -/
private theorem eq_zero_of_isHermitian_re_trace_mul_self_eq_zero {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (h : (A * A).trace.re = 0) : A = 0 := by
  have hnorm : ‖matToRealEuclid ι A‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq, inner_matToRealEuclid, hA.eq, h]
  have hz : matToRealEuclid ι A = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
  exact (matToRealEuclid ι).injective (hz.trans (map_zero _).symm)

/-! ### Operator-norm / trace-norm duality on Hermitian matrices -/

/-- The real trace pairing `Re Tr(H X)` of two Hermitian matrices is bounded in absolute value
by `‖H‖ * X.traceNorm`, where `‖H‖` is the Euclidean operator norm. -/
theorem abs_re_trace_mul_le_opNorm_mul_traceNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H X : Matrix ι ι ℂ} (hH : H.IsHermitian) (hX : X.IsHermitian) :
    |(H * X).trace.re| ≤ ‖H‖ * X.traceNorm := by
  let U := star hX.eigenvectorUnitary
  let e := hX.eigenvalues
  let H' : Matrix ι ι ℂ := Unitary.conjStarAlgAut ℂ _ U H
  have hnorm : ‖H'‖ = ‖H‖ := by
    dsimp only [H']
    rw [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star,
      CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
  have htr : (H * X).trace = (H' * diagonal fun i ↦ (e i : ℂ)).trace := by
    rw [← Matrix.trace_conjStarAlgAut U (H * X), map_mul, hX.conjStarAlgAut_star_eigenvectorUnitary]
    rfl
  have hH'_diag : ∀ i : ι, |(H' i i).re| ≤ ‖H‖ := fun i ↦ by
    have h1 : |(H' i i).re| ≤ ‖H' i i‖ := Complex.abs_re_le_norm (H' i i)
    have h2 : ‖H' i i‖ ≤ ‖H'‖ := by
      let v : EuclideanSpace ℂ ι := EuclideanSpace.single i (1 : ℂ)
      have hv : ‖v‖ = 1 := by simp [v]
      have hcomp : H' i i = (H'.toEuclideanLin v).ofLp i := by
        change H' i i = (H' *ᵥ v.ofLp) i
        simp [v, Matrix.mulVec, dotProduct]
      calc ‖H' i i‖ = ‖(H'.toEuclideanLin v).ofLp i‖ := by rw [hcomp]
        _ ≤ ‖H'.toEuclideanLin v‖ := PiLp.norm_apply_le _ i
        _ ≤ ‖H'‖ * ‖v‖ := by
          have hclm := ContinuousLinearMap.le_opNorm H'.toEuclideanLin.toContinuousLinearMap v
          simpa only [Matrix.l2_opNorm_def, LinearEquiv.trans_apply,
            LinearMap.coe_toContinuousLinearMap'] using hclm
        _ = ‖H'‖ := by rw [hv, mul_one]
    exact h1.trans (h2.trans_eq hnorm)
  have hH'_eq : (H' * diagonal fun i ↦ (e i : ℂ)).trace.re = ∑ i : ι, (H' i i).re * e i := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal, Complex.re_sum,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  have _ := hH
  rw [htr, hH'_eq, hX.traceNorm_eq_sum_abs_eigenvalues, Finset.mul_sum]
  calc |∑ i : ι, (H' i i).re * e i|
      ≤ ∑ i : ι, |(H' i i).re * e i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i : ι, |(H' i i).re| * |e i| := by
        refine Finset.sum_congr rfl fun i _ ↦ abs_mul _ _
    _ ≤ ∑ i : ι, ‖H‖ * |e i| := Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right (hH'_diag i) (abs_nonneg _)

/-- The trace norm of a pure state `|ψ⟩⟨ψ|` equals `‖ψ‖ ^ 2`. -/
theorem traceNorm_pureState {ι : Type*} [Fintype ι] [DecidableEq ι] (ψ : EuclideanSpace ℂ ι) :
    (Cslib.Quantum.pureState ψ).traceNorm = ‖ψ‖ ^ 2 := by
  have hpsd := Cslib.Quantum.posSemidef_pureState ψ
  have hH := hpsd.isHermitian
  rw [hH.traceNorm_eq_sum_abs_eigenvalues]
  have hsum : (∑ i : ι, |hH.eigenvalues i|) = ∑ i : ι, hH.eigenvalues i :=
    Finset.sum_congr rfl fun i _ ↦ abs_of_nonneg (hpsd.eigenvalues_nonneg i)
  rw [hsum]
  have htr : (Cslib.Quantum.pureState ψ).trace = ((∑ i : ι, hH.eigenvalues i : ℝ) : ℂ) := by
    rw [hH.trace_eq_sum_eigenvalues]
    simp
  have htr' := Cslib.Quantum.trace_pureState ψ
  have heq : ((∑ i : ι, hH.eigenvalues i : ℝ) : ℂ) = ((‖ψ‖ ^ 2 : ℝ) : ℂ) := htr.symm.trans htr'
  exact_mod_cast heq

/-- For every Hermitian matrix `G` on a nonempty finite type, there exists a Hermitian matrix `Y`
with `Y.traceNorm ≤ 2` attaining `Re Tr(G Y) = 2 * ‖G‖`. -/
theorem exists_hermitian_traceNorm_le_two_re_trace_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {G : Matrix ι ι ℂ} (hG : G.IsHermitian) :
    ∃ Y : Matrix ι ι ℂ, Y.IsHermitian ∧ Y.traceNorm ≤ 2 ∧ (G * Y).trace.re = 2 * ‖G‖ := by
  rw [hG.l2_opNorm_eq_norm_eigenvalues]
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : ι, |hG.eigenvalues i₀| = ‖hG.eigenvalues‖ := by
    obtain ⟨i₀, -, hmax⟩ := Finset.exists_max_image Finset.univ (fun i ↦ |hG.eigenvalues i|)
      Finset.univ_nonempty
    refine ⟨i₀, le_antisymm ?_ ?_⟩
    · simpa only [Real.norm_eq_abs] using norm_le_pi_norm hG.eigenvalues i₀
    · refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun i ↦ ?_
      simpa only [Real.norm_eq_abs] using hmax i (Finset.mem_univ i)
  let s : ℝ := if 0 ≤ hG.eigenvalues i₀ then 2 else -2
  let v : EuclideanSpace ℂ ι := hG.eigenvectorBasis i₀
  have hv : ‖v‖ = 1 := hG.eigenvectorBasis.norm_eq_one i₀
  let Y : Matrix ι ι ℂ := (s : ℂ) • Cslib.Quantum.pureState v
  have hY_herm : Y.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      (Cslib.Quantum.posSemidef_pureState v).isHermitian.eq]
  have hY_norm : Y.traceNorm ≤ 2 := by
    dsimp only [Y]
    rw [Matrix.traceNorm_smul, traceNorm_pureState, hv, one_pow, mul_one, Complex.norm_real,
      Real.norm_eq_abs]
    dsimp only [s]
    split_ifs <;> norm_num
  have hGv : G *ᵥ v.ofLp = (hG.eigenvalues i₀ : ℂ) • v.ofLp := by
    have h := hG.mulVec_eigenvectorBasis i₀
    ext k
    have hk := congrFun h k
    simpa only [v, Pi.smul_apply, Complex.real_smul, smul_eq_mul] using hk
  have hGP : G * Cslib.Quantum.pureState v =
      ((hG.eigenvalues i₀ : ℝ) : ℂ) • Cslib.Quantum.pureState v := by
    ext j k
    have hmul : (G * Cslib.Quantum.pureState v) j k =
        (G *ᵥ v.ofLp) j * star (v.ofLp k) := by
      simp only [Matrix.mul_apply, Cslib.Quantum.pureState_apply, Matrix.mulVec, dotProduct,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      ring
    rw [hmul, hGv]
    simp [Cslib.Quantum.pureState_apply, mul_assoc]
  have htr : (G * Y).trace.re = 2 * ‖hG.eigenvalues‖ := by
    dsimp only [Y]
    rw [Matrix.mul_smul, hGP, smul_smul, Matrix.trace_smul, Cslib.Quantum.trace_pureState, hv]
    simp only [one_pow, Complex.ofReal_one, smul_eq_mul, mul_one, ← Complex.ofReal_mul,
      Complex.ofReal_re, ← hi₀]
    dsimp only [s]
    split_ifs with h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg (lt_of_not_ge h)]; ring
  exact ⟨Y, hY_herm, hY_norm, htr⟩

/-! ### Single-qubit Lipschitz duality via Hahn–Banach -/

/-- Orthogonal complement characterization: a Hermitian `n`-qubit matrix orthogonal to all
Hermitian matrices with vanishing partial trace on qubit `i` is of the form `Iᵢ ⊗ K`. -/
private theorem exists_tensorIdentityQubit_of_orthog {n : ℕ} (i : Fin n) {A : QubitMatrix n}
    (hA : A.IsHermitian)
    (horth : ∀ Y : QubitMatrix n, Y.IsHermitian → partialTraceQubit i Y = 0 →
      (A * Y).trace.re = 0) :
    ∃ K : Matrix ({j : Fin n // j ≠ i} → Bool) ({j : Fin n // j ≠ i} → Bool) ℂ,
      K.IsHermitian ∧ A = tensorIdentityQubit i K := by
  let K := ((1 / 2 : ℝ) : ℂ) • partialTraceQubit i A
  have hK : K.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      (IsHermitian.partialTraceQubit hA i).eq]
  let Y₀ := A - tensorIdentityQubit i K
  have hY₀_herm : Y₀.IsHermitian := hA.sub (IsHermitian.tensorIdentityQubit hK)
  have hY₀_pt : partialTraceQubit i Y₀ = 0 := by
    simp only [Y₀, partialTraceQubit_sub, partialTraceQubit_tensorIdentityQubit, K, smul_smul]
    norm_num
  have h1 : (A * Y₀).trace.re = 0 := horth Y₀ hY₀_herm hY₀_pt
  have h2 : (tensorIdentityQubit i K * Y₀).trace.re = 0 := by
    rw [trace_tensorIdentityQubit_mul, hY₀_pt, Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re]
  have h3 : (Y₀ * Y₀).trace.re = 0 := by
    change ((A - tensorIdentityQubit i K) * Y₀).trace.re = 0
    rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re, h1, h2, sub_self]
  have hzero : Y₀ = 0 := eq_zero_of_isHermitian_re_trace_mul_self_eq_zero hY₀_herm h3
  exact ⟨K, hK, sub_eq_zero.mp hzero⟩

/-- Wrapper type equipping Hermitian `n`-qubit matrices with the half trace norm `(1/2) ‖·‖₁`
for Hahn–Banach duality. -/
private structure TraceHerm (n : ℕ) where
  toSub : hermSubmodule (QubitIndex n)

private def traceHermEquiv (n : ℕ) : TraceHerm n ≃ hermSubmodule (QubitIndex n) where
  toFun := TraceHerm.toSub
  invFun := TraceHerm.mk
  left_inv _ := rfl
  right_inv _ := rfl

private local instance instAddCommGroupTraceHerm (n : ℕ) : AddCommGroup (TraceHerm n) :=
  (traceHermEquiv n).addCommGroup

private local instance instModuleTraceHerm (n : ℕ) : Module ℝ (TraceHerm n) where
  smul r a := ⟨r • a.toSub⟩
  one_smul a := by cases a; exact congrArg TraceHerm.mk (one_smul ℝ _)
  mul_smul r s a := by cases a; exact congrArg TraceHerm.mk (mul_smul r s _)
  smul_zero r := congrArg TraceHerm.mk (smul_zero r)
  smul_add r a b := by cases a; cases b; exact congrArg TraceHerm.mk (smul_add r _ _)
  add_smul r s a := by cases a; exact congrArg TraceHerm.mk (add_smul r s _)
  zero_smul a := by cases a; exact congrArg TraceHerm.mk (zero_smul ℝ _)

private local instance instNormTraceHerm (n : ℕ) : Norm (TraceHerm n) :=
  ⟨fun a ↦ (1 / 2 : ℝ) * a.toSub.1.traceNorm⟩

private theorem traceHermCore (n : ℕ) : NormedSpace.Core ℝ (TraceHerm n) where
  norm_nonneg a := mul_nonneg (by norm_num) (Matrix.traceNorm_nonneg a.toSub.1)
  norm_smul r a := by
    change (1 / 2 : ℝ) * ((r : ℂ) • a.toSub.1).traceNorm =
      ‖r‖ * ((1 / 2 : ℝ) * a.toSub.1.traceNorm)
    rw [Matrix.traceNorm_smul, Complex.norm_real]
    ring
  norm_triangle a b := by
    have h := Matrix.traceNorm_add_le a.toSub.1 b.toSub.1
    change (1 / 2 : ℝ) * (a.toSub.1 + b.toSub.1).traceNorm ≤
      (1 / 2 : ℝ) * a.toSub.1.traceNorm + (1 / 2 : ℝ) * b.toSub.1.traceNorm
    linarith
  norm_eq_zero_iff a := by
    change (1 / 2 : ℝ) * a.toSub.1.traceNorm = 0 ↔ a = 0
    simp only [one_div, mul_eq_zero, inv_eq_zero, OfNat.ofNat_ne_zero, false_or,
      Matrix.traceNorm_eq_zero_iff]
    constructor
    · intro h; cases a with | mk s => cases s; dsimp at h; subst h; rfl
    · intro h; subst h; rfl

private local instance instNormedAddCommGroupTraceHerm (n : ℕ) :
    NormedAddCommGroup (TraceHerm n) :=
  NormedAddCommGroup.ofCore (traceHermCore n)

private local instance instNormedSpaceTraceHerm (n : ℕ) : NormedSpace ℝ (TraceHerm n) :=
  NormedSpace.ofCore (traceHermCore n)

/-- Single-qubit Lipschitz duality: for every Hermitian `H` and qubit `i`, the single-qubit
Lipschitz oscillation `∂ᵢ H` equals the supremum of `Re Tr(H Y)` over Hermitian `Y` with
`Trᵢ(Y) = 0` and `‖Y‖₁ ≤ 2`, and the infimum over `K` in `∂ᵢ H` is attained. -/
theorem qubitLipschitz_eq_dual {n : ℕ} (i : Fin n) {H : QubitMatrix n} (hH : H.IsHermitian) :
    (∀ Y : QubitMatrix n, Y.IsHermitian → partialTraceQubit i Y = 0 → Y.traceNorm ≤ 2 →
      (H * Y).trace.re ≤ qubitLipschitz i H) ∧
    (∃ K : Matrix ({j : Fin n // j ≠ i} → Bool) ({j : Fin n // j ≠ i} → Bool) ℂ,
      K.IsHermitian ∧ qubitLipschitz i H = 2 * ‖H - tensorIdentityQubit i K‖) ∧
    (∀ M : ℝ, (∀ Y : QubitMatrix n, Y.IsHermitian → partialTraceQubit i Y = 0 →
      Y.traceNorm ≤ 2 → (H * Y).trace.re ≤ M) → qubitLipschitz i H ≤ M) := by
  have hweak : ∀ Y : QubitMatrix n, Y.IsHermitian → partialTraceQubit i Y = 0 →
      Y.traceNorm ≤ 2 → (H * Y).trace.re ≤ qubitLipschitz i H := by
    intro Y hY hpt hnorm
    refine le_qubitLipschitz i H fun K hK ↦ ?_
    have hshift : (H * Y).trace.re = ((H - tensorIdentityQubit i K) * Y).trace.re := by
      rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re, trace_tensorIdentityQubit_mul, hpt,
        Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re, sub_zero]
    rw [hshift]
    calc ((H - tensorIdentityQubit i K) * Y).trace.re
        ≤ |((H - tensorIdentityQubit i K) * Y).trace.re| := le_abs_self _
      _ ≤ ‖H - tensorIdentityQubit i K‖ * Y.traceNorm :=
          abs_re_trace_mul_le_opNorm_mul_traceNorm (hH.sub (IsHermitian.tensorIdentityQubit hK)) hY
      _ ≤ ‖H - tensorIdentityQubit i K‖ * 2 :=
          mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)
      _ = 2 * ‖H - tensorIdentityQubit i K‖ := mul_comm _ _
  let V : Submodule ℝ (TraceHerm n) :=
    { carrier := { a | partialTraceQubit i a.toSub.1 = 0 }
      add_mem' := fun {a b} ha hb ↦ by
        change partialTraceQubit i (a.toSub.1 + b.toSub.1) = 0
        rw [partialTraceQubit_add, ha, hb, add_zero]
      zero_mem' := partialTraceQubit_zero i
      smul_mem' := fun r {a} ha ↦ by
        change partialTraceQubit i ((r : ℂ) • a.toSub.1) = 0
        rw [partialTraceQubit_smul, ha, smul_zero] }
  let fLin : V →ₗ[ℝ] ℝ :=
    { toFun := fun a ↦ (H * a.1.toSub.1).trace.re
      map_add' := fun a b ↦ by
        change (H * (a.1.toSub.1 + b.1.toSub.1)).trace.re = _
        rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re]
      map_smul' := fun r a ↦ by
        change (H * ((r : ℂ) • a.1.toSub.1)).trace.re = r * (H * a.1.toSub.1).trace.re
        rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] }
  have hbound_of : ∀ (M : ℝ), (∀ Y : QubitMatrix n, Y.IsHermitian → partialTraceQubit i Y = 0 →
      Y.traceNorm ≤ 2 → (H * Y).trace.re ≤ M) →
      ∀ a : V, ‖fLin a‖ ≤ M * ‖a‖ := by
    intro M hM a
    rw [Real.norm_eq_abs]
    change |(H * a.1.toSub.1).trace.re| ≤ M * ((1 / 2 : ℝ) * a.1.toSub.1.traceNorm)
    by_cases h0 : a.1.toSub.1 = 0
    · simp [h0]
    · have hpos : 0 < a.1.toSub.1.traceNorm :=
        lt_of_le_of_ne (Matrix.traceNorm_nonneg _)
          (Ne.symm ((Matrix.traceNorm_eq_zero_iff _).not.mpr h0))
      let t : ℝ := 2 / a.1.toSub.1.traceNorm
      have ht_pos : 0 < t := div_pos two_pos hpos
      have hscale : ∀ (s : ℝ), |s| = t → s * (H * a.1.toSub.1).trace.re ≤ M := fun s hs ↦ by
        let Y := (s : ℂ) • a.1.toSub.1
        have hY_herm : Y.IsHermitian := (hermSubmodule (QubitIndex n)).smul_mem s a.1.toSub.2
        have hY_pt : partialTraceQubit i Y = 0 := by
          dsimp only [Y]; rw [partialTraceQubit_smul, a.2, smul_zero]
        have hY_norm : Y.traceNorm ≤ 2 := by
          dsimp only [Y]
          rw [Matrix.traceNorm_smul, Complex.norm_real, Real.norm_eq_abs, hs]
          dsimp only [t]; rw [div_mul_cancel₀ _ hpos.ne']
        have hle := hM Y hY_herm hY_pt hY_norm
        dsimp only [Y] at hle
        rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hle
        exact hle
      have hpos_b : (H * a.1.toSub.1).trace.re ≤ M * ((1 / 2 : ℝ) * a.1.toSub.1.traceNorm) := by
        have hle := hscale t (abs_of_pos ht_pos)
        have hmul : (1 / 2 : ℝ) * a.1.toSub.1.traceNorm * (t * (H * a.1.toSub.1).trace.re) =
            (H * a.1.toSub.1).trace.re := by dsimp only [t]; field_simp [hpos.ne']
        calc (H * a.1.toSub.1).trace.re
            = (1 / 2 : ℝ) * a.1.toSub.1.traceNorm * (t * (H * a.1.toSub.1).trace.re) := hmul.symm
          _ ≤ (1 / 2 : ℝ) * a.1.toSub.1.traceNorm * M :=
              mul_le_mul_of_nonneg_left hle (by positivity)
          _ = M * ((1 / 2 : ℝ) * a.1.toSub.1.traceNorm) := mul_comm _ _
      have hneg_b : -(H * a.1.toSub.1).trace.re ≤ M * ((1 / 2 : ℝ) * a.1.toSub.1.traceNorm) := by
        have hle := hscale (-t) (by rw [abs_neg, abs_of_pos ht_pos])
        have hmul : (1 / 2 : ℝ) * a.1.toSub.1.traceNorm * ((-t) * (H * a.1.toSub.1).trace.re) =
            -(H * a.1.toSub.1).trace.re := by dsimp only [t]; field_simp [hpos.ne']
        calc -(H * a.1.toSub.1).trace.re
            = (1 / 2 : ℝ) * a.1.toSub.1.traceNorm * ((-t) * (H * a.1.toSub.1).trace.re) :=
                hmul.symm
          _ ≤ (1 / 2 : ℝ) * a.1.toSub.1.traceNorm * M :=
              mul_le_mul_of_nonneg_left hle (by positivity)
          _ = M * ((1 / 2 : ℝ) * a.1.toSub.1.traceNorm) := mul_comm _ _
      exact abs_le.mpr ⟨by linarith, hpos_b⟩
  let f : StrongDual ℝ V := fLin.mkContinuous (qubitLipschitz i H) (hbound_of _ hweak)
  obtain ⟨g, hgf, hgnorm⟩ := exists_extension_norm_eq V f
  let gHerm : hermSubmodule (QubitIndex n) →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ g ⟨x⟩
      map_add' := fun x y ↦ g.map_add ⟨x⟩ ⟨y⟩
      map_smul' := fun r x ↦ g.map_smul r ⟨x⟩ }
  obtain ⟨G, hG, hgG⟩ :=
    exists_riesz_on_herm_submodule (hermSubmodule (QubitIndex n)) (fun _ h ↦ h) gHerm
  have horth : ∀ Y : QubitMatrix n, Y.IsHermitian → partialTraceQubit i Y = 0 →
      ((H - G) * Y).trace.re = 0 := by
    intro Y hY hpt
    have hgY : g (⟨⟨Y, hY⟩⟩ : TraceHerm n) = (G * Y).trace.re := hgG Y hY
    have hfY : g (⟨⟨Y, hY⟩⟩ : TraceHerm n) = (H * Y).trace.re := hgf ⟨⟨⟨Y, hY⟩⟩, hpt⟩
    rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re, ← hfY, ← hgY, sub_self]
  obtain ⟨K, hK, hHG⟩ := exists_tensorIdentityQubit_of_orthog i (hH.sub hG) horth
  have hGeq : G = H - tensorIdentityQubit i K := by
    rw [← hHG]; abel
  have h2G_le : 2 * ‖G‖ ≤ ‖f‖ := by
    obtain ⟨Y, hY_herm, hY_norm, hY_tr⟩ :=
      exists_hermitian_traceNorm_le_two_re_trace_eq hG
    have hnorm_le : ‖(⟨⟨Y, hY_herm⟩⟩ : TraceHerm n)‖ ≤ 1 := by
      change (1 / 2 : ℝ) * Y.traceNorm ≤ 1
      linarith
    have hle := ContinuousLinearMap.le_opNorm g (⟨⟨Y, hY_herm⟩⟩ : TraceHerm n)
    rw [hgnorm] at hle
    have hgY : g (⟨⟨Y, hY_herm⟩⟩ : TraceHerm n) = 2 * ‖G‖ := (hgG Y hY_herm).trans hY_tr
    rw [hgY, Real.norm_of_nonneg (mul_nonneg (by norm_num) (norm_nonneg G))] at hle
    calc 2 * ‖G‖ ≤ ‖f‖ * ‖(⟨⟨Y, hY_herm⟩⟩ : TraceHerm n)‖ := hle
      _ ≤ ‖f‖ * 1 := mul_le_mul_of_nonneg_left hnorm_le (norm_nonneg f)
      _ = ‖f‖ := mul_one _
  have hf_le_lip : ‖f‖ ≤ qubitLipschitz i H :=
    LinearMap.mkContinuous_norm_le fLin (qubitLipschitz_nonneg i H) (hbound_of _ hweak)
  have hlip_le_2G : qubitLipschitz i H ≤ 2 * ‖H - tensorIdentityQubit i K‖ :=
    qubitLipschitz_le i H hK
  have hattain : qubitLipschitz i H = 2 * ‖H - tensorIdentityQubit i K‖ := by
    rw [← hGeq] at hlip_le_2G ⊢
    linarith
  refine ⟨hweak, ⟨K, hK, hattain⟩, fun M hM ↦ ?_⟩
  have hM_nn : 0 ≤ M := by
    have := hM 0 Matrix.isHermitian_zero (partialTraceQubit_zero i)
      (by rw [Matrix.traceNorm_zero]; norm_num)
    simpa using this
  have hf_le_M : ‖f‖ ≤ M :=
    ContinuousLinearMap.opNorm_le_bound f hM_nn (hbound_of M hM)
  rw [hattain, ← hGeq]
  exact h2G_le.trans hf_le_M

/-! ### Telescoping decomposition and trace-norm bounds (`eq:W1-Trace-norm`) -/

/-- Helper equivalence prepending a `Bool` to a bitstring of length `m`. -/
private def prependBoolEquiv (m : ℕ) : Bool × QubitIndex m ≃ QubitIndex (m + 1) where
  toFun p := Fin.cons p.1 p.2
  invFun x := (x 0, fun j ↦ x j.succ)
  left_inv p := by
    rcases p with ⟨b, y⟩
    ext
    · simp
    · simp
  right_inv x := by
    funext j
    refine Fin.cases ?_ ?_ j <;> simp

/-- Helper equivalence appending a `Bool` at the end of a bitstring of length `m`. -/
private def appendBoolEquiv (m : ℕ) : Bool × QubitIndex m ≃ QubitIndex (m + 1) where
  toFun p j := if h : j.1 < m then p.2 ⟨j.1, h⟩ else p.1
  invFun x := (x ⟨m, Nat.lt_succ_self m⟩, fun j ↦ x j.castSucc)
  left_inv p := by
    rcases p with ⟨b, y⟩
    ext
    · simp
    · rename_i j
      simp [j.2]
  right_inv x := by
    funext j
    by_cases h : j.1 < m
    · simp [h]
    · have hj : j = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by dsimp; have := j.2; omega)
      simp [hj]

/-- `tensorSplit` of two density matrices is a density matrix. -/
private theorem isDensityMatrix_tensorSplit {n k : ℕ} (hk : k ≤ n)
    {A : QubitMatrix k} {B : QubitMatrix (n - k)}
    (hA : Cslib.Quantum.IsDensityMatrix A) (hB : Cslib.Quantum.IsDensityMatrix B) :
    Cslib.Quantum.IsDensityMatrix (tensorSplit k hk A B) := by
  rw [tensorSplit_eq]
  refine ⟨?_, ?_⟩
  · exact (hA.posSemidef.kronecker hB.posSemidef).submatrix _
  · simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
    rw [(subsystemSplitEquiv k hk).sum_comp fun p ↦ (A ⊗ₖ B) p p, Fintype.sum_prod_type]
    simp only [Matrix.kroneckerMap_apply, ← Finset.mul_sum, ← Finset.sum_mul]
    change A.trace * B.trace = 1
    rw [hA.trace_eq_one, hB.trace_eq_one, mul_one]

/-- `partialTraceLast` preserves density matrices. -/
theorem isDensityMatrix_partialTraceLast {n k : ℕ} (hk : k ≤ n) {ρ : QubitMatrix n}
    (hρ : Cslib.Quantum.IsDensityMatrix ρ) :
    Cslib.Quantum.IsDensityMatrix (partialTraceLast k hk ρ) := by
  rw [partialTraceLast_eq]
  refine Cslib.Quantum.IsDensityMatrix.partialTraceRight ⟨hρ.posSemidef.submatrix _, ?_⟩
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
  rw [(subsystemSplitEquiv k hk).symm.sum_comp fun x ↦ ρ x x]
  exact hρ.trace_eq_one

/-- `partialTraceFirst` preserves density matrices. -/
theorem isDensityMatrix_partialTraceFirst {n k : ℕ} (hk : k ≤ n) {ρ : QubitMatrix n}
    (hρ : Cslib.Quantum.IsDensityMatrix ρ) :
    Cslib.Quantum.IsDensityMatrix (partialTraceFirst k hk ρ) := by
  rw [partialTraceFirst_eq]
  refine Cslib.Quantum.IsDensityMatrix.partialTraceLeft ⟨hρ.posSemidef.submatrix _, ?_⟩
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
  rw [(subsystemSplitEquiv k hk).symm.sum_comp fun x ↦ ρ x x]
  exact hρ.trace_eq_one

/-- Boundary case `k = n`: `tensorSplit n le_rfl (partialTraceLast n le_rfl ρ)
(partialTraceFirst n le_rfl σ) = ρ` when `Tr(σ) = 1`. -/
private theorem tensorSplit_n {n : ℕ} {ρ σ : QubitMatrix n} (hσ : σ.trace = 1) :
    tensorSplit n le_rfl (partialTraceLast n le_rfl ρ) (partialTraceFirst n le_rfl σ) = ρ := by
  ext x y
  rw [tensorSplit_eq, partialTraceLast_eq, partialTraceFirst_eq]
  simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Cslib.Quantum.partialTraceRight_apply, Cslib.Quantum.partialTraceLeft_apply]
  have h1 : (∑ w : QubitIndex (n - n),
      ρ ((subsystemSplitEquiv n le_rfl).symm ((subsystemSplitEquiv n le_rfl x).1, w))
        ((subsystemSplitEquiv n le_rfl).symm ((subsystemSplitEquiv n le_rfl y).1, w))) = ρ x y := by
    have huniq : Unique (QubitIndex (n - n)) :=
      { default := fun j ↦ False.elim (by have := j.2; omega)
        uniq := fun w ↦ funext fun j ↦ False.elim (by have := j.2; omega) }
    rw [Fintype.sum_unique]
    congr 1
    · funext j; simp [subsystemSplitEquiv_symm_apply, subsystemSplitEquiv_fst, j.2]
    · funext j; simp [subsystemSplitEquiv_symm_apply, subsystemSplitEquiv_fst, j.2]
  have h2 : (∑ r : QubitIndex n,
      σ ((subsystemSplitEquiv n le_rfl).symm (r, (subsystemSplitEquiv n le_rfl x).2))
        ((subsystemSplitEquiv n le_rfl).symm (r, (subsystemSplitEquiv n le_rfl y).2))) = 1 := by
    have heq : ∀ r : QubitIndex n,
        (subsystemSplitEquiv n le_rfl).symm (r, (subsystemSplitEquiv n le_rfl x).2) = r := by
      intro r; funext j; simp [subsystemSplitEquiv_symm_apply, j.2]
    have heq' : ∀ r : QubitIndex n,
        (subsystemSplitEquiv n le_rfl).symm (r, (subsystemSplitEquiv n le_rfl y).2) = r := by
      intro r; funext j; simp [subsystemSplitEquiv_symm_apply, j.2]
    simp_rw [heq, heq']
    exact hσ
  rw [h1, h2, mul_one]

/-- Boundary case `k = 0`: `tensorSplit 0 _ (partialTraceLast 0 _ ρ)
(partialTraceFirst 0 _ σ) = σ` when `Tr(ρ) = 1`. -/
private theorem tensorSplit_zero {n : ℕ} {ρ σ : QubitMatrix n} (hρ : ρ.trace = 1) :
    tensorSplit 0 (Nat.zero_le n) (partialTraceLast 0 (Nat.zero_le n) ρ)
      (partialTraceFirst 0 (Nat.zero_le n) σ) = σ := by
  ext x y
  rw [tensorSplit_eq, partialTraceLast_eq, partialTraceFirst_eq]
  simp only [Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Cslib.Quantum.partialTraceRight_apply, Cslib.Quantum.partialTraceLeft_apply]
  have h1 : (∑ w : QubitIndex (n - 0),
      ρ ((subsystemSplitEquiv 0 (Nat.zero_le n)).symm
          ((subsystemSplitEquiv 0 (Nat.zero_le n) x).1, w))
        ((subsystemSplitEquiv 0 (Nat.zero_le n)).symm
          ((subsystemSplitEquiv 0 (Nat.zero_le n) y).1, w))) = 1 := by
    let e : QubitIndex (n - 0) ≃ QubitIndex n :=
      Equiv.piCongrLeft' (fun _ ↦ Bool) (finCongr (Nat.sub_zero n))
    have hfun : ∀ w : QubitIndex (n - 0),
        (subsystemSplitEquiv 0 (Nat.zero_le n)).symm
          ((subsystemSplitEquiv 0 (Nat.zero_le n) x).1, w) = e w := by
      intro w; funext j
      rw [subsystemSplitEquiv_symm_apply]
      simp [e]
    have hfun' : ∀ w : QubitIndex (n - 0),
        (subsystemSplitEquiv 0 (Nat.zero_le n)).symm
          ((subsystemSplitEquiv 0 (Nat.zero_le n) y).1, w) = e w := by
      intro w; funext j
      rw [subsystemSplitEquiv_symm_apply]
      simp [e]
    simp_rw [hfun, hfun']
    rw [e.sum_comp (fun r ↦ ρ r r)]
    exact hρ
  have h2 : (∑ r : QubitIndex 0,
      σ ((subsystemSplitEquiv 0 (Nat.zero_le n)).symm
          (r, (subsystemSplitEquiv 0 (Nat.zero_le n) x).2))
        ((subsystemSplitEquiv 0 (Nat.zero_le n)).symm
          (r, (subsystemSplitEquiv 0 (Nat.zero_le n) y).2))) = σ x y := by
    have huniq : Unique (QubitIndex 0) :=
      { default := fun j ↦ False.elim (Nat.not_lt_zero j.1 j.2)
        uniq := fun r ↦ funext fun j ↦ False.elim (Nat.not_lt_zero j.1 j.2) }
    rw [Fintype.sum_unique]
    congr 1
    · funext j
      rw [subsystemSplitEquiv_symm_apply]
      simp only [Nat.not_lt_zero, ↓reduceDIte, subsystemSplitEquiv_snd]
      congr 1; exact Fin.ext (by simp)
    · funext j
      rw [subsystemSplitEquiv_symm_apply]
      simp only [Nat.not_lt_zero, ↓reduceDIte, subsystemSplitEquiv_snd]
      congr 1; exact Fin.ext (by simp)
  rw [h1, h2, one_mul]

/-- Key telescoping cancellation: tracing out qubit `j` gives the same reduced operator for the
interpolating states `ω (j + 1)` and `ω j`. -/
private theorem partialTraceQubit_interp_eq {n : ℕ} (ρ σ : QubitMatrix n) (j : Fin n) :
    let ω (k : ℕ) (hk : k ≤ n) :=
      tensorSplit k hk (partialTraceLast k hk ρ) (partialTraceFirst k hk σ)
    partialTraceQubit j (ω (j.1 + 1) (Nat.succ_le_of_lt j.2)) =
      partialTraceQubit j (ω j.1 j.2.le) := by
  intro ω
  ext u v
  simp only [partialTraceQubit_apply, ω, tensorSplit_eq, partialTraceLast_eq, partialTraceFirst_eq,
    Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Cslib.Quantum.partialTraceRight_apply, Cslib.Quantum.partialTraceLeft_apply]
  have hσ_arg : ∀ (b : Bool) (w : {l : Fin n // l ≠ j} → Bool) (r : QubitIndex (j.1 + 1)),
      (subsystemSplitEquiv (j.1 + 1) (Nat.succ_le_of_lt j.2)).symm
        (r, (subsystemSplitEquiv (j.1 + 1) (Nat.succ_le_of_lt j.2)
          ((qubitSplitEquiv j).symm (b, w))).2) =
      (fun l : Fin n ↦ if h : l.1 < j.1 + 1 then r ⟨l.1, h⟩
          else w ⟨l, fun heq ↦ by subst heq; omega⟩) := by
    intro b w r
    funext l
    simp only [subsystemSplitEquiv_symm_apply, subsystemSplitEquiv_snd, qubitSplitEquiv_symm_apply]
    by_cases hl : l.1 < j.1 + 1
    · simp only [hl, ↓reduceDIte]
    · have hne : l ≠ j := fun heq ↦ by subst heq; omega
      have hidx : (⟨j.1 + 1 + (l.1 - (j.1 + 1)), by have := l.2; omega⟩ : Fin n) = l :=
        Fin.ext (by dsimp; omega)
      simp only [hl, ↓reduceDIte, hidx, hne]
  have hρ_arg : ∀ (b : Bool) (w : {l : Fin n // l ≠ j} → Bool) (t : QubitIndex (n - j.1)),
      (subsystemSplitEquiv j.1 j.2.le).symm
        ((subsystemSplitEquiv j.1 j.2.le ((qubitSplitEquiv j).symm (b, w))).1, t) =
      (fun l : Fin n ↦ if h : l.1 < j.1 then w ⟨l, fun heq ↦ by subst heq; omega⟩
          else t ⟨l.1 - j.1, by have := l.2; omega⟩) := by
    intro b w t
    funext l
    simp only [subsystemSplitEquiv_symm_apply, subsystemSplitEquiv_fst, qubitSplitEquiv_symm_apply]
    by_cases hl : l.1 < j.1
    · have hne : l ≠ j := fun heq ↦ by subst heq; omega
      have hidx : (⟨l.1, by have := l.2; omega⟩ : Fin n) = l := Fin.ext rfl
      simp only [hl, ↓reduceDIte, hidx, hne]
    · simp only [hl, ↓reduceDIte]
  simp_rw [hσ_arg, hρ_arg, ← Finset.sum_mul, ← Finset.mul_sum]
  congr 1
  · have hsub : n - j.1 = (n - (j.1 + 1)) + 1 := by omega
    let e : Bool × QubitIndex (n - (j.1 + 1)) ≃ QubitIndex (n - j.1) :=
      (prependBoolEquiv (n - (j.1 + 1))).trans
        (Equiv.piCongrLeft' (fun _ ↦ Bool) (finCongr hsub.symm))
    have hmergeρ : ∀ (b : Bool) (w : {l : Fin n // l ≠ j} → Bool)
        (t : QubitIndex (n - (j.1 + 1))),
        (subsystemSplitEquiv (j.1 + 1) (Nat.succ_le_of_lt j.2)).symm
          ((subsystemSplitEquiv (j.1 + 1) (Nat.succ_le_of_lt j.2)
            ((qubitSplitEquiv j).symm (b, w))).1, t) =
        (fun l : Fin n ↦ if h : l.1 < j.1 then w ⟨l, fun heq ↦ by subst heq; omega⟩
          else e (b, t) ⟨l.1 - j.1, by have := l.2; omega⟩) := by
      intro b w t
      funext l
      simp only [subsystemSplitEquiv_symm_apply, subsystemSplitEquiv_fst,
        qubitSplitEquiv_symm_apply]
      by_cases hl : l.1 < j.1
      · have hlt : l.1 < j.1 + 1 := by omega
        have hne : l ≠ j := fun heq ↦ by subst heq; omega
        have hidx : (⟨l.1, by have := l.2; omega⟩ : Fin n) = l := Fin.ext rfl
        simp only [hl, hlt, ↓reduceDIte, hidx, hne]
      · by_cases hlj : l = j
        · have hlt : l.1 < j.1 + 1 := by rw [hlj]; exact Nat.lt_succ_self _
          have hidx : (⟨l.1, by have := l.2; omega⟩ : Fin n) = j := Fin.ext (by rw [hlj])
          have hzero : (finCongr hsub ⟨l.1 - j.1, by have := l.2; omega⟩ :
              Fin ((n - (j.1 + 1)) + 1)) = 0 := Fin.ext (by simp [hlj])
          simp only [hl, hlt, ↓reduceDIte, hidx, e, Equiv.trans_apply, Equiv.piCongrLeft'_apply,
            finCongr_symm, hzero, prependBoolEquiv, Equiv.coe_fn_mk, Fin.cons_zero]
        · have hgt : ¬ l.1 < j.1 + 1 := by
            have : l.1 ≠ j.1 := fun h ↦ hlj (Fin.ext h)
            omega
          have hsucc : (finCongr hsub ⟨l.1 - j.1, by have := l.2; omega⟩ :
              Fin ((n - (j.1 + 1)) + 1)) =
              Fin.succ ⟨l.1 - (j.1 + 1), by have := l.2; omega⟩ :=
            Fin.ext (by simp; omega)
          simp only [hl, hgt, ↓reduceDIte, e, Equiv.trans_apply, Equiv.piCongrLeft'_apply,
            finCongr_symm, hsucc, prependBoolEquiv, Equiv.coe_fn_mk, Fin.cons_succ]
    rw [← Fintype.sum_prod_type', ← e.sum_comp]
    refine Finset.sum_congr rfl fun ⟨b, t⟩ _ ↦ ?_
    rw [hmergeρ b u t, hmergeρ b v t]
  · have hmergeσ : ∀ (b : Bool) (w : {l : Fin n // l ≠ j} → Bool) (r : QubitIndex j.1),
        (subsystemSplitEquiv j.1 j.2.le).symm
          (r, (subsystemSplitEquiv j.1 j.2.le ((qubitSplitEquiv j).symm (b, w))).2) =
        (fun l : Fin n ↦ if h : l.1 < j.1 + 1 then (appendBoolEquiv j.1 (b, r)) ⟨l.1, h⟩
          else w ⟨l, fun heq ↦ by subst heq; omega⟩) := by
      intro b w r
      funext l
      simp only [subsystemSplitEquiv_symm_apply, subsystemSplitEquiv_snd,
        qubitSplitEquiv_symm_apply]
      by_cases hl : l.1 < j.1
      · have hlt : l.1 < j.1 + 1 := by omega
        simp only [hl, hlt, ↓reduceDIte, appendBoolEquiv, Equiv.coe_fn_mk]
      · by_cases hlj : l = j
        · have hlt : l.1 < j.1 + 1 := by rw [hlj]; exact Nat.lt_succ_self _
          have hidx : (⟨j.1 + (l.1 - j.1), by have := l.2; omega⟩ : Fin n) = j :=
            Fin.ext (by dsimp; rw [hlj]; omega)
          simp only [hl, hlt, ↓reduceDIte, hidx, appendBoolEquiv, Equiv.coe_fn_mk]
        · have hgt : ¬ l.1 < j.1 + 1 := by
            have : l.1 ≠ j.1 := fun h ↦ hlj (Fin.ext h)
            omega
          have hidx : (⟨j.1 + (l.1 - j.1), by have := l.2; omega⟩ : Fin n) = l :=
            Fin.ext (by dsimp; omega)
          simp only [hl, hgt, ↓reduceDIte, hidx, hlj]
    rw [← Fintype.sum_prod_type', ← (appendBoolEquiv j.1).sum_comp]
    refine Finset.sum_congr rfl fun ⟨b, r⟩ _ ↦ ?_
    rw [hmergeσ b u r, hmergeσ b v r]

/-- Every pair of `n`-qubit density matrices admits a valid `W₁` decomposition of cost at most
`n`. -/
theorem exists_w1Decomposition_of_isDensityMatrix {n : ℕ} {ρ σ : QubitMatrix n}
    (hρ : Cslib.Quantum.IsDensityMatrix ρ) (hσ : Cslib.Quantum.IsDensityMatrix σ) :
    ∃ D : Fin n → QubitMatrix n,
      IsW1Decomposition (ρ - σ) D ∧ (1 / 2 : ℝ) * ∑ i, (D i).traceNorm ≤ n := by
  let ω (k : ℕ) (hk : k ≤ n) : QubitMatrix n :=
    tensorSplit k hk (partialTraceLast k hk ρ) (partialTraceFirst k hk σ)
  have hω_dens : ∀ (k : ℕ) (hk : k ≤ n), Cslib.Quantum.IsDensityMatrix (ω k hk) :=
    fun k hk ↦ isDensityMatrix_tensorSplit hk
      (isDensityMatrix_partialTraceLast hk hρ) (isDensityMatrix_partialTraceFirst hk hσ)
  let D : Fin n → QubitMatrix n := fun j ↦
    ω (j.1 + 1) (Nat.succ_le_of_lt j.2) - ω j.1 j.2.le
  have hD_herm : ∀ j : Fin n, (D j).IsHermitian := fun j ↦
    (hω_dens _ _).posSemidef.isHermitian.sub (hω_dens _ _).posSemidef.isHermitian
  have hD_pt : ∀ j : Fin n, partialTraceQubit j (D j) = 0 := fun j ↦ by
    dsimp only [D]
    rw [partialTraceQubit_sub, partialTraceQubit_interp_eq ρ σ j, sub_self]
  have hD_sum : ∑ j : Fin n, D j = ρ - σ := by
    let g : ℕ → QubitMatrix n := fun k ↦ if h : k ≤ n then ω k h else 0
    have hterm : ∀ j : Fin n, D j = g (j.1 + 1) - g j.1 := fun j ↦ by
      simp [D, g, Nat.succ_le_of_lt j.2, j.2.le]
    simp_rw [hterm]
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ g (k + 1) - g k) n, Finset.sum_range_sub g n]
    simp only [g, le_rfl, ↓reduceDIte, Nat.zero_le, ω]
    rw [tensorSplit_n hσ.trace_eq_one, tensorSplit_zero hρ.trace_eq_one]
  have hD_cost : (1 / 2 : ℝ) * ∑ j : Fin n, (D j).traceNorm ≤ n := by
    rw [Finset.mul_sum]
    calc ∑ j : Fin n, (1 / 2 : ℝ) * (D j).traceNorm
        = ∑ j : Fin n, Cslib.Quantum.traceDistance
            (ω (j.1 + 1) (Nat.succ_le_of_lt j.2)) (ω j.1 j.2.le) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Cslib.Quantum.traceDistance]; ring
      _ ≤ ∑ _j : Fin n, (1 : ℝ) :=
          Finset.sum_le_sum fun j _ ↦
            Cslib.Quantum.traceDistance_le_one (hω_dens _ _) (hω_dens _ _)
      _ = n := by simp
  exact ⟨D, isW1Decomposition_iff.mpr ⟨fun j ↦ ⟨hD_herm j, hD_pt j⟩, hD_sum⟩, hD_cost⟩

/-- Jordan decomposition of a nonzero traceless Hermitian matrix: `X = ((1/2) ‖X‖₁) • (ρ - σ)`
for two density matrices `ρ, σ`. -/
private theorem exists_density_sub_of_traceless_hermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : Matrix ι ι ℂ} (hX : X.IsHermitian) (htr : X.trace = 0) (hne : X ≠ 0) :
    ∃ ρ σ : Matrix ι ι ℂ,
      Cslib.Quantum.IsDensityMatrix ρ ∧ Cslib.Quantum.IsDensityMatrix σ ∧
      X = (((1 / 2 : ℝ) * X.traceNorm : ℝ) : ℂ) • (ρ - σ) := by
  let U := hX.eigenvectorUnitary
  let e := hX.eigenvalues
  let P : Matrix ι ι ℂ :=
    Unitary.conjStarAlgAut ℂ _ U (diagonal fun i ↦ ((max (e i) 0 : ℝ) : ℂ))
  let Q : Matrix ι ι ℂ :=
    Unitary.conjStarAlgAut ℂ _ U (diagonal fun i ↦ ((max (-e i) 0 : ℝ) : ℂ))
  have hP_psd : P.PosSemidef := by
    dsimp only [P]
    rw [Unitary.conjStarAlgAut_apply]
    refine (Matrix.posSemidef_diagonal_iff.mpr fun i ↦ ?_).mul_mul_conjTranspose_same _
    exact Complex.zero_le_real.mpr (le_max_right _ _)
  have hQ_psd : Q.PosSemidef := by
    dsimp only [Q]
    rw [Unitary.conjStarAlgAut_apply]
    refine (Matrix.posSemidef_diagonal_iff.mpr fun i ↦ ?_).mul_mul_conjTranspose_same _
    exact Complex.zero_le_real.mpr (le_max_right _ _)
  have hPQ : P - Q = X := by
    dsimp only [P, Q]
    rw [← map_sub, hX.spectral_theorem]
    congr 1
    ext i j
    by_cases h : i = j
    · subst h
      simp only [Matrix.sub_apply, Matrix.diagonal_apply_eq, Function.comp_apply]
      change ((max (e i) 0 : ℝ) : ℂ) - ((max (-e i) 0 : ℝ) : ℂ) = (e i : ℂ)
      norm_cast
      rcases le_total 0 (e i) with hi | hi
      · rw [max_eq_left hi, max_eq_right (by linarith), sub_zero]
      · rw [max_eq_right hi, max_eq_left (by linarith), zero_sub, neg_neg]
    · simp [h]
  have hsum_e : ∑ i : ι, e i = 0 := by
    have h1 := hX.trace_eq_sum_eigenvalues
    rw [htr] at h1
    have h2 : ((∑ i : ι, e i : ℝ) : ℂ) = 0 := by
      simpa using h1.symm
    exact_mod_cast h2
  have hsum_abs : ∑ i : ι, |e i| = X.traceNorm := hX.traceNorm_eq_sum_abs_eigenvalues.symm
  have hsum_pos : ∑ i : ι, max (e i) 0 = (1 / 2 : ℝ) * X.traceNorm := by
    have h1 : ∀ i, max (e i) 0 = (|e i| + e i) / 2 := fun i ↦ by
      rcases le_total 0 (e i) with hi | hi
      · rw [max_eq_left hi, abs_of_nonneg hi]; ring
      · rw [max_eq_right hi, abs_of_nonpos hi]; ring
    simp_rw [h1, ← Finset.sum_div, Finset.sum_add_distrib, hsum_abs, hsum_e, add_zero]
    ring
  have hsum_neg : ∑ i : ι, max (-e i) 0 = (1 / 2 : ℝ) * X.traceNorm := by
    have h1 : ∀ i, max (-e i) 0 = (|e i| - e i) / 2 := fun i ↦ by
      rcases le_total 0 (e i) with hi | hi
      · rw [max_eq_right (by linarith), abs_of_nonneg hi]; ring
      · rw [max_eq_left (by linarith), abs_of_nonpos hi]; ring
    simp_rw [h1, ← Finset.sum_div, Finset.sum_sub_distrib, hsum_abs, hsum_e, sub_zero]
    ring
  have hP_tr : P.trace = (((1 / 2 : ℝ) * X.traceNorm : ℝ) : ℂ) := by
    dsimp only [P]
    rw [Matrix.trace_conjStarAlgAut, Matrix.trace_diagonal, ← Complex.ofReal_sum, hsum_pos]
  have hQ_tr : Q.trace = (((1 / 2 : ℝ) * X.traceNorm : ℝ) : ℂ) := by
    dsimp only [Q]
    rw [Matrix.trace_conjStarAlgAut, Matrix.trace_diagonal, ← Complex.ofReal_sum, hsum_neg]
  let c : ℝ := (1 / 2 : ℝ) * X.traceNorm
  have hc_pos : 0 < c := by
    have hpos : 0 < X.traceNorm :=
      lt_of_le_of_ne (Matrix.traceNorm_nonneg _)
        (Ne.symm ((Matrix.traceNorm_eq_zero_iff _).not.mpr hne))
    dsimp only [c]; positivity
  refine ⟨((c⁻¹ : ℝ) : ℂ) • P, ((c⁻¹ : ℝ) : ℂ) • Q, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · exact hP_psd.smul (Complex.zero_le_real.mpr (inv_nonneg.mpr hc_pos.le))
    · rw [Matrix.trace_smul, hP_tr, smul_eq_mul, ← Complex.ofReal_mul]
      change (((c⁻¹ * c : ℝ) : ℂ)) = 1
      rw [inv_mul_cancel₀ hc_pos.ne', Complex.ofReal_one]
  · refine ⟨?_, ?_⟩
    · exact hQ_psd.smul (Complex.zero_le_real.mpr (inv_nonneg.mpr hc_pos.le))
    · rw [Matrix.trace_smul, hQ_tr, smul_eq_mul, ← Complex.ofReal_mul]
      change (((c⁻¹ * c : ℝ) : ℂ)) = 1
      rw [inv_mul_cancel₀ hc_pos.ne', Complex.ofReal_one]
  · rw [← smul_sub, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hc_pos.ne',
      Complex.ofReal_one, one_smul, hPQ]

/-- Every traceless Hermitian `n`-qubit matrix admits a valid `W₁` decomposition of cost at most
`(n / 2) * X.traceNorm`. -/
theorem exists_w1Decomposition_of_traceless_hermitian {n : ℕ} {X : QubitMatrix n}
    (hX : X.IsHermitian) (htr : X.trace = 0) :
    ∃ D : Fin n → QubitMatrix n,
      IsW1Decomposition X D ∧ (1 / 2 : ℝ) * ∑ i, (D i).traceNorm ≤ (n : ℝ) / 2 * X.traceNorm := by
  by_cases h0 : X = 0
  · subst h0
    refine ⟨fun _ ↦ 0, isW1Decomposition_iff.mpr
      ⟨fun _ ↦ ⟨Matrix.isHermitian_zero, partialTraceQubit_zero _⟩, by simp⟩, by simp⟩
  · obtain ⟨ρ, σ, hρ, hσ, hXeq⟩ := exists_density_sub_of_traceless_hermitian hX htr h0
    obtain ⟨D₀, hD₀, hcost₀⟩ := exists_w1Decomposition_of_isDensityMatrix hρ hσ
    have hD₀' := isW1Decomposition_iff.mp hD₀
    let c : ℝ := (1 / 2 : ℝ) * X.traceNorm
    have hc_nn : 0 ≤ c := by
      dsimp only [c]; exact mul_nonneg (by norm_num) (Matrix.traceNorm_nonneg _)
    let D : Fin n → QubitMatrix n := fun i ↦ (c : ℂ) • D₀ i
    refine ⟨D, isW1Decomposition_iff.mpr
      ⟨fun i ↦ ⟨(hermSubmodule (QubitIndex n)).smul_mem c (hD₀'.1 i).1, by
        dsimp only [D]; rw [partialTraceQubit_smul, (hD₀'.1 i).2, smul_zero]⟩, by
        dsimp only [D]; rw [← Finset.smul_sum, hD₀'.2, hXeq]⟩, ?_⟩
    have hsum : ∑ i, (D i).traceNorm = c * ∑ i, (D₀ i).traceNorm := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [D]
      rw [Matrix.traceNorm_smul, Complex.norm_real, Real.norm_of_nonneg hc_nn]
    rw [hsum]
    calc (1 / 2 : ℝ) * (c * ∑ i, (D₀ i).traceNorm)
        = c * ((1 / 2 : ℝ) * ∑ i, (D₀ i).traceNorm) := by ring
      _ ≤ c * (n : ℝ) := mul_le_mul_of_nonneg_left hcost₀ hc_nn
      _ = (n : ℝ) / 2 * X.traceNorm := by dsimp only [c]; ring

/-- Lower trace-norm bound (`eq:W1-Trace-norm` LHS) for any traceless Hermitian operator:
`(1 / 2) * X.traceNorm ≤ quantumW1Norm X`. -/
theorem half_traceNorm_le_quantumW1Norm {n : ℕ} {X : QubitMatrix n}
    (hX : X.IsHermitian) (htr : X.trace = 0) :
    (1 / 2 : ℝ) * X.traceNorm ≤ quantumW1Norm X := by
  obtain ⟨D₀, hD₀, -⟩ := exists_w1Decomposition_of_traceless_hermitian hX htr
  refine le_quantumW1Norm ⟨D₀, hD₀⟩ fun D hD ↦ ?_
  have htri : (∑ i : Fin n, D i).traceNorm ≤ ∑ i : Fin n, (D i).traceNorm := by
    have haux : ∀ s : Finset (Fin n),
        (∑ i ∈ s, D i).traceNorm ≤ ∑ i ∈ s, (D i).traceNorm := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        exact (Matrix.traceNorm_add_le _ _).trans (add_le_add le_rfl ih)
    exact haux Finset.univ
  rw [(isW1Decomposition_iff.mp hD).2] at htri
  linarith

/-- Upper trace-norm bound (`eq:W1-Trace-norm` RHS) for any traceless Hermitian operator:
`quantumW1Norm X ≤ (n / 2) * X.traceNorm`. -/
theorem quantumW1Norm_le_half_mul_traceNorm {n : ℕ} {X : QubitMatrix n}
    (hX : X.IsHermitian) (htr : X.trace = 0) :
    quantumW1Norm X ≤ (n : ℝ) / 2 * X.traceNorm := by
  obtain ⟨D, hD, hcost⟩ := exists_w1Decomposition_of_traceless_hermitian hX htr
  exact (quantumW1Norm_le_of_decomp hD).trans hcost

/-- **Trace-norm containment (`eq:W1-Trace-norm` / `eq:W1-norm-bounded-Trace-norm`,
De Palma et al. 2021 Prop. 2)**:
`(1 / 2) * (ρ - σ).traceNorm ≤ quantumW1Dist ρ σ ≤ (n / 2) * (ρ - σ).traceNorm`
for all `n`-qubit density matrices `ρ, σ`. -/
theorem half_traceNorm_le_quantumW1Dist_le {n : ℕ} {ρ σ : QubitMatrix n}
    (hρ : Cslib.Quantum.IsDensityMatrix ρ) (hσ : Cslib.Quantum.IsDensityMatrix σ) :
    (1 / 2 : ℝ) * (ρ - σ).traceNorm ≤ quantumW1Dist ρ σ ∧
      quantumW1Dist ρ σ ≤ (n : ℝ) / 2 * (ρ - σ).traceNorm := by
  have hH : (ρ - σ).IsHermitian := hρ.posSemidef.isHermitian.sub hσ.posSemidef.isHermitian
  have htr : (ρ - σ).trace = 0 := by
    rw [Matrix.trace_sub, hρ.trace_eq_one, hσ.trace_eq_one, sub_self]
  rw [quantumW1Dist_eq_norm_sub]
  exact ⟨half_traceNorm_le_quantumW1Norm hH htr, quantumW1Norm_le_half_mul_traceNorm hH htr⟩

/-! ### Norm axioms for `quantumW1Norm` on traceless Hermitian operators -/

/-- `quantumW1Norm 0 = 0`. -/
@[simp] theorem quantumW1Norm_zero (n : ℕ) : quantumW1Norm (0 : QubitMatrix n) = 0 := by
  refine le_antisymm ?_ (quantumW1Norm_nonneg _)
  have h := quantumW1Norm_le_half_mul_traceNorm (n := n) (X := 0)
    Matrix.isHermitian_zero (Matrix.trace_zero _ _)
  simpa using h

/-- `quantumW1Norm (-X) = quantumW1Norm X`. -/
theorem quantumW1Norm_neg {n : ℕ} {X : QubitMatrix n} (hX : X.IsHermitian) (htr : X.trace = 0) :
    quantumW1Norm (-X) = quantumW1Norm X := by
  have hle : ∀ Y : QubitMatrix n, Y.IsHermitian → Y.trace = 0 →
      quantumW1Norm (-Y) ≤ quantumW1Norm Y := fun Y hY htrY ↦ by
    obtain ⟨D₀, hD₀, -⟩ := exists_w1Decomposition_of_traceless_hermitian hY htrY
    refine le_quantumW1Norm ⟨D₀, hD₀⟩ fun D hD ↦ ?_
    have hD' := isW1Decomposition_iff.mp hD
    have hDneg : IsW1Decomposition (-Y) (fun i ↦ -D i) :=
      isW1Decomposition_iff.mpr
        ⟨fun i ↦ ⟨(hD'.1 i).1.neg, by rw [partialTraceQubit_neg, (hD'.1 i).2, neg_zero]⟩, by
          rw [Finset.sum_neg_distrib, hD'.2]⟩
    calc quantumW1Norm (-Y)
        ≤ (1 / 2 : ℝ) * ∑ i, (-D i).traceNorm := quantumW1Norm_le_of_decomp hDneg
      _ = (1 / 2 : ℝ) * ∑ i, (D i).traceNorm := by
          congr 1; exact Finset.sum_congr rfl fun i _ ↦ Matrix.traceNorm_neg (D i)
  refine le_antisymm (hle X hX htr) ?_
  have := hle (-X) hX.neg (by rw [Matrix.trace_neg, htr, neg_zero])
  rwa [neg_neg] at this

/-- Real homogeneity of `quantumW1Norm`: `‖r • X‖_{W₁} = |r| * ‖X‖_{W₁}`. -/
theorem quantumW1Norm_smul {n : ℕ} (r : ℝ) {X : QubitMatrix n}
    (hX : X.IsHermitian) (htr : X.trace = 0) :
    quantumW1Norm ((r : ℂ) • X) = |r| * quantumW1Norm X := by
  by_cases hr : r = 0
  · simp [hr]
  have hle : ∀ (s : ℝ) (Y : QubitMatrix n), s ≠ 0 → Y.IsHermitian → Y.trace = 0 →
      quantumW1Norm ((s : ℂ) • Y) ≤ |s| * quantumW1Norm Y := fun s Y hs hY htrY ↦ by
    have hpos : 0 < |s| := abs_pos.mpr hs
    obtain ⟨D₀, hD₀, -⟩ := exists_w1Decomposition_of_traceless_hermitian hY htrY
    have hdiv : |s|⁻¹ * quantumW1Norm ((s : ℂ) • Y) ≤ quantumW1Norm Y := by
      refine le_quantumW1Norm ⟨D₀, hD₀⟩ fun D hD ↦ ?_
      have hD' := isW1Decomposition_iff.mp hD
      have hDs : IsW1Decomposition ((s : ℂ) • Y) (fun i ↦ (s : ℂ) • D i) :=
        isW1Decomposition_iff.mpr
          ⟨fun i ↦ ⟨(hermSubmodule (QubitIndex n)).smul_mem s (hD'.1 i).1, by
            rw [partialTraceQubit_smul, (hD'.1 i).2, smul_zero]⟩, by
            rw [← Finset.smul_sum, hD'.2]⟩
      have hcost := quantumW1Norm_le_of_decomp hDs
      have hsum : ∑ i, ((s : ℂ) • D i).traceNorm = |s| * ∑ i, (D i).traceNorm := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Matrix.traceNorm_smul, Complex.norm_real, Real.norm_eq_abs]
      rw [hsum] at hcost
      calc |s|⁻¹ * quantumW1Norm ((s : ℂ) • Y)
          ≤ |s|⁻¹ * ((1 / 2 : ℝ) * (|s| * ∑ i, (D i).traceNorm)) :=
            mul_le_mul_of_nonneg_left hcost (inv_nonneg.mpr hpos.le)
        _ = (1 / 2 : ℝ) * ∑ i, (D i).traceNorm := by field_simp [hpos.ne']
    calc quantumW1Norm ((s : ℂ) • Y)
        = |s| * (|s|⁻¹ * quantumW1Norm ((s : ℂ) • Y)) := by field_simp [hpos.ne']
      _ ≤ |s| * quantumW1Norm Y := mul_le_mul_of_nonneg_left hdiv hpos.le
  refine le_antisymm (hle r X hr hX htr) ?_
  have hrX_herm : ((r : ℂ) • X).IsHermitian := (hermSubmodule (QubitIndex n)).smul_mem r hX
  have hrX_tr : ((r : ℂ) • X).trace = 0 := by rw [Matrix.trace_smul, htr, smul_zero]
  have hinv := hle r⁻¹ ((r : ℂ) • X) (inv_ne_zero hr) hrX_herm hrX_tr
  rw [smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hr, Complex.ofReal_one, one_smul,
    abs_inv] at hinv
  have hpos : 0 < |r| := abs_pos.mpr hr
  calc |r| * quantumW1Norm X
      ≤ |r| * (|r|⁻¹ * quantumW1Norm ((r : ℂ) • X)) := mul_le_mul_of_nonneg_left hinv hpos.le
    _ = quantumW1Norm ((r : ℂ) • X) := by field_simp [hpos.ne']

/-- Triangle inequality for `quantumW1Norm` on traceless Hermitian operators. -/
theorem quantumW1Norm_add_le {n : ℕ} {X Y : QubitMatrix n}
    (hX : X.IsHermitian) (htrX : X.trace = 0) (hY : Y.IsHermitian) (htrY : Y.trace = 0) :
    quantumW1Norm (X + Y) ≤ quantumW1Norm X + quantumW1Norm Y := by
  obtain ⟨DX₀, hDX₀, -⟩ := exists_w1Decomposition_of_traceless_hermitian hX htrX
  obtain ⟨DY₀, hDY₀, -⟩ := exists_w1Decomposition_of_traceless_hermitian hY htrY
  have hstep : ∀ DY : Fin n → QubitMatrix n, IsW1Decomposition Y DY →
      quantumW1Norm (X + Y) - (1 / 2 : ℝ) * ∑ i, (DY i).traceNorm ≤ quantumW1Norm X := by
    intro DY hDY
    have hDY' := isW1Decomposition_iff.mp hDY
    refine le_quantumW1Norm ⟨DX₀, hDX₀⟩ fun DX hDX ↦ ?_
    have hDX' := isW1Decomposition_iff.mp hDX
    have hDsum : IsW1Decomposition (X + Y) (fun i ↦ DX i + DY i) :=
      isW1Decomposition_iff.mpr
        ⟨fun i ↦ ⟨(hDX'.1 i).1.add (hDY'.1 i).1, by
          rw [partialTraceQubit_add, (hDX'.1 i).2, (hDY'.1 i).2, add_zero]⟩, by
          rw [Finset.sum_add_distrib, hDX'.2, hDY'.2]⟩
    have hcost := quantumW1Norm_le_of_decomp hDsum
    have htri : ∑ i, (DX i + DY i).traceNorm ≤
        ∑ i, (DX i).traceNorm + ∑ i, (DY i).traceNorm := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ ↦ Matrix.traceNorm_add_le (DX i) (DY i)
    linarith
  have hstep2 : quantumW1Norm (X + Y) - quantumW1Norm X ≤ quantumW1Norm Y := by
    refine le_quantumW1Norm ⟨DY₀, hDY₀⟩ fun DY hDY ↦ ?_
    have := hstep DY hDY
    linarith
  linarith

/-- `quantumW1Norm X = 0 ↔ X = 0` for traceless Hermitian `X`. -/
theorem quantumW1Norm_eq_zero_iff {n : ℕ} {X : QubitMatrix n}
    (hX : X.IsHermitian) (htr : X.trace = 0) :
    quantumW1Norm X = 0 ↔ X = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, quantumW1Norm_zero]⟩
  have hlb := half_traceNorm_le_quantumW1Norm hX htr
  rw [h] at hlb
  have htn : X.traceNorm = 0 := le_antisymm (by linarith) (Matrix.traceNorm_nonneg X)
  exact (Matrix.traceNorm_eq_zero_iff X).mp htn

/-- Symmetry of `quantumW1Dist` on density matrices. -/
theorem quantumW1Dist_comm {n : ℕ} {ρ σ : QubitMatrix n}
    (hρ : Cslib.Quantum.IsDensityMatrix ρ) (hσ : Cslib.Quantum.IsDensityMatrix σ) :
    quantumW1Dist ρ σ = quantumW1Dist σ ρ := by
  rw [quantumW1Dist_eq_norm_sub, quantumW1Dist_eq_norm_sub, ← neg_sub σ ρ]
  exact quantumW1Norm_neg (hσ.posSemidef.isHermitian.sub hρ.posSemidef.isHermitian)
    (by rw [Matrix.trace_sub, hσ.trace_eq_one, hρ.trace_eq_one, sub_self])

/-- `quantumW1Dist ρ ρ = 0`. -/
@[simp] theorem quantumW1Dist_self {n : ℕ} (ρ : QubitMatrix n) :
    quantumW1Dist ρ ρ = 0 := by
  rw [quantumW1Dist_eq_norm_sub, sub_self, quantumW1Norm_zero]

/-! ### Proposition 1 (`prop:dual-form-EM`): Strong duality of quantum `W₁` -/

/-- Wrapper type equipping traceless Hermitian `n`-qubit matrices with `quantumW1Norm`. -/
private structure W1Space (n : ℕ) where
  toSub : tracelessHermSubmodule n

private def w1SpaceEquiv (n : ℕ) : W1Space n ≃ tracelessHermSubmodule n where
  toFun := W1Space.toSub
  invFun := W1Space.mk
  left_inv _ := rfl
  right_inv _ := rfl

private local instance instAddCommGroupW1Space (n : ℕ) : AddCommGroup (W1Space n) :=
  (w1SpaceEquiv n).addCommGroup

private local instance instModuleW1Space (n : ℕ) : Module ℝ (W1Space n) where
  smul r a := ⟨r • a.toSub⟩
  one_smul a := by cases a; exact congrArg W1Space.mk (one_smul ℝ _)
  mul_smul r s a := by cases a; exact congrArg W1Space.mk (mul_smul r s _)
  smul_zero r := congrArg W1Space.mk (smul_zero r)
  smul_add r a b := by cases a; cases b; exact congrArg W1Space.mk (smul_add r _ _)
  add_smul r s a := by cases a; exact congrArg W1Space.mk (add_smul r s _)
  zero_smul a := by cases a; exact congrArg W1Space.mk (zero_smul ℝ _)

private local instance instNormW1Space (n : ℕ) : Norm (W1Space n) :=
  ⟨fun a ↦ quantumW1Norm a.toSub.1⟩

private theorem w1SpaceCore (n : ℕ) : NormedSpace.Core ℝ (W1Space n) where
  norm_nonneg a := quantumW1Norm_nonneg a.toSub.1
  norm_smul r a := by
    change quantumW1Norm ((r : ℂ) • a.toSub.1) = ‖r‖ * quantumW1Norm a.toSub.1
    rw [quantumW1Norm_smul r a.toSub.2.1 a.toSub.2.2, Real.norm_eq_abs]
  norm_triangle a b :=
    quantumW1Norm_add_le a.toSub.2.1 a.toSub.2.2 b.toSub.2.1 b.toSub.2.2
  norm_eq_zero_iff a := by
    change quantumW1Norm a.toSub.1 = 0 ↔ a = 0
    rw [quantumW1Norm_eq_zero_iff a.toSub.2.1 a.toSub.2.2]
    constructor
    · intro h; cases a with | mk s => cases s; dsimp at h; subst h; rfl
    · intro h; subst h; rfl

private local instance instNormedAddCommGroupW1Space (n : ℕ) :
    NormedAddCommGroup (W1Space n) :=
  NormedAddCommGroup.ofCore (w1SpaceCore n)

private local instance instNormedSpaceW1Space (n : ℕ) : NormedSpace ℝ (W1Space n) :=
  NormedSpace.ofCore (w1SpaceCore n)

/-- Weak duality: for any traceless Hermitian `X` and any Hermitian observable `H` with
`‖H‖_L ≤ 1`, `Re Tr(H X) ≤ ‖X‖_{W₁}`. -/
theorem re_trace_mul_le_quantumW1Norm {n : ℕ} {H X : QubitMatrix n}
    (hH : H.IsHermitian) (hLip : quantumLipschitzNorm H ≤ 1)
    (hX : X.IsHermitian) (htr : X.trace = 0) :
    (H * X).trace.re ≤ quantumW1Norm X := by
  obtain ⟨D₀, hD₀, -⟩ := exists_w1Decomposition_of_traceless_hermitian hX htr
  refine le_quantumW1Norm ⟨D₀, hD₀⟩ fun D hD ↦ ?_
  have hD' := isW1Decomposition_iff.mp hD
  rw [← hD'.2, Finset.mul_sum, Matrix.trace_sum, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hLip_i : qubitLipschitz i H ≤ 1 :=
    (qubitLipschitz_le_quantumLipschitzNorm i H).trans hLip
  by_cases h0 : D i = 0
  · simp [h0]
  · have hpos : 0 < (D i).traceNorm :=
      lt_of_le_of_ne (Matrix.traceNorm_nonneg _)
        (Ne.symm ((Matrix.traceNorm_eq_zero_iff _).not.mpr h0))
    let t : ℝ := 2 / (D i).traceNorm
    have ht_pos : 0 < t := div_pos two_pos hpos
    let Y := (t : ℂ) • D i
    have hY_herm : Y.IsHermitian := (hermSubmodule (QubitIndex n)).smul_mem t (hD'.1 i).1
    have hY_pt : partialTraceQubit i Y = 0 := by
      dsimp only [Y]; rw [partialTraceQubit_smul, (hD'.1 i).2, smul_zero]
    have hY_norm : Y.traceNorm ≤ 2 := by
      dsimp only [Y]
      rw [Matrix.traceNorm_smul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
      dsimp only [t]; rw [div_mul_cancel₀ _ hpos.ne']
    have hle := ((qubitLipschitz_eq_dual i hH).1 Y hY_herm hY_pt hY_norm).trans hLip_i
    dsimp only [Y] at hle
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hle
    have hmul : (1 / 2 : ℝ) * (D i).traceNorm * (t * (H * D i).trace.re) =
        (H * D i).trace.re := by
      dsimp only [t]; field_simp [hpos.ne']
    calc (H * D i).trace.re
        = (1 / 2 : ℝ) * (D i).traceNorm * (t * (H * D i).trace.re) := hmul.symm
      _ ≤ (1 / 2 : ℝ) * (D i).traceNorm * 1 := mul_le_mul_of_nonneg_left hle (by positivity)
      _ = (1 / 2 : ℝ) * (D i).traceNorm := mul_one _

/-- Existence of an attaining traceless Hermitian observable `H` with `‖H‖_L ≤ 1` achieving
`Re Tr(H X) = ‖X‖_{W₁}` for any traceless Hermitian `X`. -/
theorem exists_optimal_observable_quantumW1Norm {n : ℕ} {X : QubitMatrix n}
    (hX : X.IsHermitian) (htr : X.trace = 0) :
    ∃ H : QubitMatrix n,
      H.IsHermitian ∧ H.trace = 0 ∧ quantumLipschitzNorm H ≤ 1 ∧
      (H * X).trace.re = quantumW1Norm X := by
  let x : W1Space n := ⟨⟨X, ⟨hX, htr⟩⟩⟩
  obtain ⟨φ, hφ_norm, hφ_val⟩ := exists_dual_vector'' (𝕜 := ℝ) x
  let φLin : tracelessHermSubmodule n →ₗ[ℝ] ℝ :=
    { toFun := fun a ↦ φ ⟨a⟩
      map_add' := fun a b ↦ φ.map_add ⟨a⟩ ⟨b⟩
      map_smul' := fun r a ↦ φ.map_smul r ⟨a⟩ }
  obtain ⟨H, hHmem, hHφ⟩ :=
    exists_riesz_on_herm_submodule (tracelessHermSubmodule n) (fun _ h ↦ h.1) φLin
  have hH : H.IsHermitian := hHmem.1
  have hHtr : H.trace = 0 := hHmem.2
  have hLip : quantumLipschitzNorm H ≤ 1 := by
    rw [quantumLipschitzNorm_le_iff H zero_le_one]
    intro i
    refine (qubitLipschitz_eq_dual i hH).2.2 1 fun Y hY hpt hnorm ↦ ?_
    have hYtr : Y.trace = 0 := by rw [← trace_partialTraceQubit i Y, hpt, Matrix.trace_zero]
    let D_single : Fin n → QubitMatrix n := fun j ↦ if j = i then Y else 0
    have hD_single : IsW1Decomposition Y D_single :=
      isW1Decomposition_iff.mpr
        ⟨fun j ↦ by
          dsimp only [D_single]
          split_ifs with hj
          · subst hj; exact ⟨hY, hpt⟩
          · exact ⟨Matrix.isHermitian_zero, partialTraceQubit_zero j⟩,
        by simp [D_single]⟩
    have hW1_le : ‖(⟨⟨Y, ⟨hY, hYtr⟩⟩⟩ : W1Space n)‖ ≤ 1 := by
      change quantumW1Norm Y ≤ 1
      have hcost := quantumW1Norm_le_of_decomp hD_single
      have hsum : ∑ j : Fin n, (D_single j).traceNorm = Y.traceNorm := by
        rw [Finset.sum_eq_single i]
        · simp [D_single]
        · intro j _ hj; simp [D_single, hj]
        · simp
      rw [hsum] at hcost
      linarith
    have hval : (H * Y).trace.re = φ (⟨⟨Y, ⟨hY, hYtr⟩⟩⟩ : W1Space n) :=
      (hHφ Y ⟨hY, hYtr⟩).symm
    rw [hval]
    calc φ (⟨⟨Y, ⟨hY, hYtr⟩⟩⟩ : W1Space n) ≤ |φ (⟨⟨Y, ⟨hY, hYtr⟩⟩⟩ : W1Space n)| := le_abs_self _
      _ = ‖φ (⟨⟨Y, ⟨hY, hYtr⟩⟩⟩ : W1Space n)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖φ‖ * ‖(⟨⟨Y, ⟨hY, hYtr⟩⟩⟩ : W1Space n)‖ := ContinuousLinearMap.le_opNorm φ _
      _ ≤ 1 * 1 := mul_le_mul hφ_norm hW1_le (norm_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  exact ⟨H, hH, hHtr, hLip, (hHφ X ⟨hX, htr⟩).symm.trans hφ_val⟩

/-- **Proposition 1 (`prop:dual-form-EM`, `eqn:dual-EM`, attainment form)**:
For any two `n`-qubit density matrices `ρ, σ`, `quantumW1Dist ρ σ` is the maximum of
`Re Tr[H (ρ - σ)]` over all Hermitian observables `H` with `‖H‖_L ≤ 1`. -/
theorem isGreatest_quantumW1Dual {n : ℕ} {ρ σ : QubitMatrix n}
    (hρ : Cslib.Quantum.IsDensityMatrix ρ) (hσ : Cslib.Quantum.IsDensityMatrix σ) :
    IsGreatest { r : ℝ | ∃ H : QubitMatrix n,
      H.IsHermitian ∧ quantumLipschitzNorm H ≤ 1 ∧ r = (H * (ρ - σ)).trace.re }
      (quantumW1Dist ρ σ) := by
  have hH : (ρ - σ).IsHermitian := hρ.posSemidef.isHermitian.sub hσ.posSemidef.isHermitian
  have htr : (ρ - σ).trace = 0 := by
    rw [Matrix.trace_sub, hρ.trace_eq_one, hσ.trace_eq_one, sub_self]
  obtain ⟨H, hH_herm, -, hH_lip, hH_val⟩ := exists_optimal_observable_quantumW1Norm hH htr
  rw [quantumW1Dist_eq_norm_sub]
  refine ⟨⟨H, hH_herm, hH_lip, hH_val.symm⟩, ?_⟩
  rintro r ⟨H', hH'_herm, hH'_lip, rfl⟩
  exact re_trace_mul_le_quantumW1Norm hH'_herm hH'_lip hH htr

/-- **Proposition 1 (`prop:dual-form-EM`, `eqn:dual-EM`)**:
For any two `n`-qubit quantum states `ρ, σ`, the quantum `W₁` distance equals its dual
formulation `quantumW1Dual ρ σ`. -/
theorem quantumW1Dist_eq_dual {n : ℕ} {ρ σ : QubitMatrix n}
    (hρ : Cslib.Quantum.IsDensityMatrix ρ) (hσ : Cslib.Quantum.IsDensityMatrix σ) :
    quantumW1Dist ρ σ = quantumW1Dual ρ σ := by
  rw [quantumW1Dual_eq_sSup]
  exact (isGreatest_quantumW1Dual hρ hσ).csSup_eq.symm

end Papers.arxiv_2409_05849
