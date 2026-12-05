module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benoît Dubus, Joseph Cunningham, Jérémie
   Roland, "New random compiler for Hamiltonians via Markov Chains", arXiv:2411.06485,
   https://arxiv.org/abs/2411.06485. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix.FidelityTraceDistance
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Schatten
public import TauCeti.Analysis.Matrix.L2OpNorm

import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Schatten `p`-norms, block-diagonal matrices, and fidelity bounds

Supporting matrix-analysis infrastructure for the formalization of Dubus–Cunningham–Roland
(`arXiv:2411.06485`, "New random compiler for Hamiltonians via Markov Chains"):

* Matrix-level Schatten `p`-norms (`schattenNorm p A`) built directly on
  `TauCeti.UnitarilyInvariantSeminorm.schatten`, with endpoint identifications to the spectral
  operator norm (`p = ∞`) and `CslibFrontier`'s `Matrix.traceNorm` (`p = 1`).
* Ideal, commutator, unitary-invariance, and interval-integral norm bounds for Schatten `p`-norms
  and general `TauCeti.UnitarilyInvariantSeminorm`s.
* Block-diagonal operators `blockDiag M = ∑ k, M k ⊗ₖ |k⟩⟨k|` on bipartite spaces `ι × κ`,
  exact Schatten `p`-norm formulas, Kronecker-diagonal factorization, and the Rastegin partial-trace
  inequality `‖tr_M(X)‖_p ≤ Q^((p-1)/p) ‖X‖_p` for block-diagonal `X`.
* Pure-state fidelity and Fuchs–van de Graaf trace-distance bounds, plus the induced `p → p`
  superoperator norm.
-/

public section

open Matrix Cslib.Quantum MeasureTheory
open scoped ENNReal Kronecker MatrixOrder ComplexOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2411_06485

/-- Local real normed-algebra instance on square complex matrices with the `ℓ²` operator norm,
re-exported from `TauCeti.Analysis.Matrix.L2OpNorm`. -/
noncomputable local instance instL2OpNormedAlgebraReal {n : Type*} [Fintype n] [DecidableEq n] :
    NormedAlgebra ℝ (Matrix n n ℂ) :=
  Matrix.l2OpNormedAlgebraReal

/-! ### Schatten `p`-norms on square complex matrices -/

section SchattenBasic

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Schatten `p`-norm `‖A‖_p` of a square complex matrix `A`, defined via
`TauCeti.UnitarilyInvariantSeminorm.schatten` on `A.toEuclideanLin`. -/
noncomputable def schattenNorm (p : ℝ≥0∞) [Fact (1 ≤ p)] (A : Matrix ι ι ℂ) : ℝ :=
  TauCeti.UnitarilyInvariantSeminorm.schatten ℂ (EuclideanSpace ℂ ι) (EuclideanSpace ℂ ι) p
    A.toEuclideanLin

/-- Unfolding lemma for `schattenNorm` in terms of `TauCeti.UnitarilyInvariantSeminorm.schatten`. -/
theorem schattenNorm_eq_uis (p : ℝ≥0∞) [Fact (1 ≤ p)] (A : Matrix ι ι ℂ) :
    schattenNorm p A =
      TauCeti.UnitarilyInvariantSeminorm.schatten ℂ (EuclideanSpace ℂ ι) (EuclideanSpace ℂ ι) p
        A.toEuclideanLin := by
  simp [schattenNorm]

/-- Matrix multiplication corresponds to composition of `toEuclideanLin`. -/
theorem toEuclideanLin_mul_eq_comp (A B : Matrix ι ι ℂ) :
    (A * B).toEuclideanLin = A.toEuclideanLin ∘ₗ B.toEuclideanLin := by
  change Matrix.toLpLin 2 2 (A * B) = _
  exact Matrix.toLpLin_mul_same 2 A B

/-- A unitary matrix `U ∈ unitaryGroup ι ℂ` induces a linear isometry equivalence on
`EuclideanSpace ℂ ι`. -/
noncomputable def unitaryToLinearIsometryEquiv (U : Matrix ι ι ℂ) (hU : U ∈ unitaryGroup ι ℂ) :
    EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι where
  toLinearMap := Matrix.toEuclideanLin U
  invFun := Matrix.toEuclideanLin Uᴴ
  left_inv x := by
    change (Uᴴ.toEuclideanLin ∘ₗ U.toEuclideanLin) x = x
    rw [← toEuclideanLin_mul_eq_comp, ← star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff'.mp hU]
    simp [Matrix.toEuclideanLin]
  right_inv x := by
    change (U.toEuclideanLin ∘ₗ Uᴴ.toEuclideanLin) x = x
    rw [← toEuclideanLin_mul_eq_comp, ← star_eq_conjTranspose, Matrix.mem_unitaryGroup_iff.mp hU]
    simp [Matrix.toEuclideanLin]
  norm_map' x := by
    change ‖U.toEuclideanLin x‖ = ‖x‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← inner_self_eq_norm_sq (𝕜 := ℂ),
      ← inner_self_eq_norm_sq (𝕜 := ℂ)]
    congr 1
    rw [← LinearMap.adjoint_inner_right U.toEuclideanLin,
      ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, ← LinearMap.comp_apply,
      ← toEuclideanLin_mul_eq_comp, ← star_eq_conjTranspose,
      Matrix.mem_unitaryGroup_iff'.mp hU]
    simp [Matrix.toEuclideanLin]

/-- Coercing `unitaryToLinearIsometryEquiv U hU` to a linear map recovers `U.toEuclideanLin`. -/
@[simp]
theorem coe_unitaryToLinearIsometryEquiv (U : Matrix ι ι ℂ) (hU : U ∈ unitaryGroup ι ℂ) :
    (unitaryToLinearIsometryEquiv U hU : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι) =
      U.toEuclideanLin := by
  ext x
  rfl

/-- Any unitarily invariant seminorm is preserved by two-sided multiplication by unitary
matrices. -/
theorem unitarilyInvariantSeminorm_unitary_mul_mul_unitary
    (N : TauCeti.UnitarilyInvariantSeminorm ℂ (EuclideanSpace ℂ ι) (EuclideanSpace ℂ ι))
    (A : Matrix ι ι ℂ) {U V : Matrix ι ι ℂ}
    (hU : U ∈ unitaryGroup ι ℂ) (hV : V ∈ unitaryGroup ι ℂ) :
    N (U * A * V).toEuclideanLin = N A.toEuclideanLin := by
  rw [toEuclideanLin_mul_eq_comp, toEuclideanLin_mul_eq_comp, LinearMap.comp_assoc,
    ← coe_unitaryToLinearIsometryEquiv U hU, ← coe_unitaryToLinearIsometryEquiv V hV]
  exact N.map_linearIsometryEquiv_comp_comp (unitaryToLinearIsometryEquiv U hU)
    (unitaryToLinearIsometryEquiv V hV) A.toEuclideanLin

/-- Any unitarily invariant seminorm is preserved by unitary conjugation `U * A * Uᴴ`. -/
theorem unitarilyInvariantSeminorm_conj_unitary
    (N : TauCeti.UnitarilyInvariantSeminorm ℂ (EuclideanSpace ℂ ι) (EuclideanSpace ℂ ι))
    (A : Matrix ι ι ℂ) {U : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ) :
    N (U * A * Uᴴ).toEuclideanLin = N A.toEuclideanLin := by
  have hUstar : Uᴴ ∈ unitaryGroup ι ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_conjTranspose]
    exact Matrix.mem_unitaryGroup_iff'.mp hU
  exact unitarilyInvariantSeminorm_unitary_mul_mul_unitary N A hU hUstar

/-- Every Schatten `p`-norm is nonnegative. -/
theorem schattenNorm_nonneg (p : ℝ≥0∞) [Fact (1 ≤ p)] (A : Matrix ι ι ℂ) :
    0 ≤ schattenNorm p A :=
  apply_nonneg _ _

/-- The Schatten `p`-norm of the zero matrix is zero. -/
@[simp]
theorem schattenNorm_zero (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    schattenNorm p (0 : Matrix ι ι ℂ) = 0 := by
  simp [schattenNorm]

/-- The Schatten `p`-norm vanishes if and only if the matrix is zero. -/
@[simp]
theorem schattenNorm_eq_zero_iff (p : ℝ≥0∞) [Fact (1 ≤ p)] {A : Matrix ι ι ℂ} :
    schattenNorm p A = 0 ↔ A = 0 := by
  rw [schattenNorm, TauCeti.UnitarilyInvariantSeminorm.schatten_apply_eq_zero_iff]
  exact Matrix.toEuclideanLin.map_eq_zero_iff

/-- Negation preserves the Schatten `p`-norm. -/
@[simp]
theorem schattenNorm_neg (p : ℝ≥0∞) [Fact (1 ≤ p)] (A : Matrix ι ι ℂ) :
    schattenNorm p (-A) = schattenNorm p A := by
  rw [schattenNorm, map_neg, map_neg_eq_map]
  rfl

/-- Complex scalar homogeneity of the Schatten `p`-norm. -/
theorem schattenNorm_smul (p : ℝ≥0∞) [Fact (1 ≤ p)] (c : ℂ) (A : Matrix ι ι ℂ) :
    schattenNorm p (c • A) = ‖c‖ * schattenNorm p A := by
  rw [schattenNorm, map_smul, map_smul_eq_mul]
  rfl

/-- Real scalar homogeneity of the Schatten `p`-norm. -/
theorem schattenNorm_real_smul (p : ℝ≥0∞) [Fact (1 ≤ p)] (r : ℝ) (A : Matrix ι ι ℂ) :
    schattenNorm p (r • A) = |r| * schattenNorm p A := by
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ) r A, schattenNorm_smul, RCLike.norm_ofReal]

/-- Triangle inequality for the Schatten `p`-norm. -/
theorem schattenNorm_add_le (p : ℝ≥0∞) [Fact (1 ≤ p)] (A B : Matrix ι ι ℂ) :
    schattenNorm p (A + B) ≤ schattenNorm p A + schattenNorm p B := by
  rw [schattenNorm, map_add]
  exact map_add_le_add _ _ _

/-- Subtraction triangle inequality for the Schatten `p`-norm. -/
theorem schattenNorm_sub_le (p : ℝ≥0∞) [Fact (1 ≤ p)] (A B : Matrix ι ι ℂ) :
    schattenNorm p (A - B) ≤ schattenNorm p A + schattenNorm p B := by
  rw [sub_eq_add_neg]
  exact (schattenNorm_add_le p A (-B)).trans_eq (by rw [schattenNorm_neg])

/-- Finite-sum triangle inequality for the Schatten `p`-norm. -/
theorem schattenNorm_sum_le {α : Type*} (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (s : Finset α) (f : α → Matrix ι ι ℂ) :
    schattenNorm p (∑ a ∈ s, f a) ≤ ∑ a ∈ s, schattenNorm p (f a) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (schattenNorm_add_le p _ _).trans (add_le_add le_rfl ih)

/-- Conjugate transposition preserves the Schatten `p`-norm. -/
@[simp]
theorem schattenNorm_conjTranspose (p : ℝ≥0∞) [Fact (1 ≤ p)] (A : Matrix ι ι ℂ) :
    schattenNorm p Aᴴ = schattenNorm p A := by
  rw [schattenNorm, Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    TauCeti.UnitarilyInvariantSeminorm.schatten_apply_adjoint]
  rfl

/-- Two-sided unitary invariance of the Schatten `p`-norm. -/
theorem schattenNorm_unitary_mul_mul_unitary (p : ℝ≥0∞) [Fact (1 ≤ p)] (A : Matrix ι ι ℂ)
    {U V : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ) (hV : V ∈ unitaryGroup ι ℂ) :
    schattenNorm p (U * A * V) = schattenNorm p A :=
  unitarilyInvariantSeminorm_unitary_mul_mul_unitary _ A hU hV

/-- Unitary conjugation invariance of the Schatten `p`-norm. -/
theorem schattenNorm_conj_unitary (p : ℝ≥0∞) [Fact (1 ≤ p)] (A : Matrix ι ι ℂ)
    {U : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ) :
    schattenNorm p (U * A * Uᴴ) = schattenNorm p A :=
  unitarilyInvariantSeminorm_conj_unitary _ A hU

/-- At `p = ∞`, the Schatten norm coincides with the `ℓ²` operator norm `‖A‖`. -/
@[simp]
theorem schattenNorm_top_eq_l2OpNorm (A : Matrix ι ι ℂ) :
    schattenNorm ∞ A = ‖A‖ := by
  rw [schattenNorm, TauCeti.UnitarilyInvariantSeminorm.schatten_top,
    TauCeti.UnitarilyInvariantSeminorm.opNorm_apply]
  exact Matrix.l2_opNorm_toEuclideanCLM A

/-- The `ℓ²` operator norm is dominated by every Schatten `p`-norm (`1 ≤ p ≤ ∞`). -/
theorem l2OpNorm_le_schattenNorm (p : ℝ≥0∞) [Fact (1 ≤ p)] (A : Matrix ι ι ℂ) :
    ‖A‖ ≤ schattenNorm p A := by
  rw [← schattenNorm_top_eq_l2OpNorm, schattenNorm, schattenNorm,
    TauCeti.UnitarilyInvariantSeminorm.schatten_top]
  exact TauCeti.UnitarilyInvariantSeminorm.opNorm_apply_le_schatten_apply p A.toEuclideanLin

/-- Left ideal inequality: `‖A * B‖_p ≤ ‖A‖_∞ * ‖B‖_p`. -/
theorem schattenNorm_mul_le_left (p : ℝ≥0∞) [Fact (1 ≤ p)] (A B : Matrix ι ι ℂ) :
    schattenNorm p (A * B) ≤ ‖A‖ * schattenNorm p B := by
  rw [schattenNorm, toEuclideanLin_mul_eq_comp]
  refine TauCeti.UnitarilyInvariantSeminorm.schatten_comp_le_left p A.toEuclideanLin
    B.toEuclideanLin fun y ↦ ?_
  have h := (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A).le_opNorm y
  rw [Matrix.l2_opNorm_toEuclideanCLM] at h
  exact h

/-- Right ideal inequality: `‖A * B‖_p ≤ ‖A‖_p * ‖B‖_∞`. -/
theorem schattenNorm_mul_le_right (p : ℝ≥0∞) [Fact (1 ≤ p)] (A B : Matrix ι ι ℂ) :
    schattenNorm p (A * B) ≤ schattenNorm p A * ‖B‖ := by
  rw [schattenNorm, toEuclideanLin_mul_eq_comp, mul_comm]
  refine TauCeti.UnitarilyInvariantSeminorm.schatten_comp_le_right p A.toEuclideanLin
    B.toEuclideanLin (norm_nonneg B) fun x ↦ ?_
  have h := (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) B).le_opNorm x
  rw [Matrix.l2_opNorm_toEuclideanCLM] at h
  exact h

/-- Commutator ideal inequality: `‖[A, B]‖_p ≤ 2 ‖A‖_∞ ‖B‖_p`. -/
theorem schattenNorm_commutator_le (p : ℝ≥0∞) [Fact (1 ≤ p)] (A B : Matrix ι ι ℂ) :
    schattenNorm p (A * B - B * A) ≤ 2 * ‖A‖ * schattenNorm p B := by
  have h1 := schattenNorm_mul_le_left p A B
  have h2 := schattenNorm_mul_le_right p B A
  have h3 := schattenNorm_sub_le p (A * B) (B * A)
  linarith

/-- For a diagonal matrix, the Schatten `p`-norm (`1 ≤ p < ∞`) is the `ℓᵖ` norm of its diagonal
entries. -/
theorem schattenNorm_diagonal_of_ne_top (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) (d : ι → ℂ) :
    schattenNorm p (Matrix.diagonal d) = (∑ i, ‖d i‖ ^ p.toReal) ^ (1 / p.toReal) := by
  classical
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos (one_pos.trans_le Fact.out).ne' hp
  let e : OrthonormalBasis ι ℂ (EuclideanSpace ℂ ι) := EuclideanSpace.basisFun ι ℂ
  have htoLin : (Matrix.diagonal d).toEuclideanLin =
      Matrix.toLin e.toBasis e.toBasis (Matrix.diagonal d) := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
  let e0 : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let g : Fin (Fintype.card ι) → ℝᵒᵈ := fun k ↦ OrderDual.toDual ‖d (e0 k)‖
  let π : Fin (Fintype.card ι) ≃ ι := (Tuple.sort g).trans e0
  have hπ : Antitone fun k : Fin (Fintype.card ι) ↦ ‖d (π k)‖ :=
    fun a b hab ↦ Tuple.monotone_sort g hab
  rw [schattenNorm, TauCeti.UnitarilyInvariantSeminorm.schatten_apply_of_ne_top p hp, htoLin]
  congr 1
  rw [← LinearMap.sum_fin_singularValues _ (· ^ p.toReal) (Real.zero_rpow hp0.ne')]
  have hfin : Module.finrank ℂ (EuclideanSpace ℂ ι) = Fintype.card ι := finrank_euclideanSpace
  refine (Fintype.sum_equiv (finCongr hfin) _ (fun k : Fin (Fintype.card ι) ↦ ‖d (π k)‖ ^ p.toReal)
    fun k ↦ ?_).trans (Fintype.sum_equiv π _ _ fun _ ↦ rfl)
  have hval : ((finCongr hfin k : Fin (Fintype.card ι)) : ℕ) = (k : ℕ) := rfl
  rw [← hval, Matrix.singularValues_toLin_diagonal e d π hπ]

/-- At `p = 1`, the Schatten `1`-norm agrees with `Matrix.traceNorm`. -/
@[simp]
theorem schattenNorm_one_eq_traceNorm (A : Matrix ι ι ℂ) :
    schattenNorm 1 A = A.traceNorm := by
  obtain ⟨U, hU, hUA⟩ := A.exists_unitary_polar
  set H : Matrix ι ι ℂ := CFC.sqrt (Aᴴ * A)
  have hH_psd : H.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Aᴴ * A))
  have hH_herm : H.IsHermitian := hH_psd.isHermitian
  have hA_eq : schattenNorm 1 A = schattenNorm 1 H := by
    rw [← hUA]
    simpa [Matrix.mul_one] using
      schattenNorm_unitary_mul_mul_unitary 1 H hU (one_mem (unitaryGroup ι ℂ))
  let UH : Matrix ι ι ℂ := hH_herm.eigenvectorUnitary
  have hUH : UH ∈ unitaryGroup ι ℂ := hH_herm.eigenvectorUnitary.property
  let D : Matrix ι ι ℂ := Matrix.diagonal (fun i ↦ (hH_herm.eigenvalues i : ℂ))
  have hspec : UHᴴ * H * UH = D := by
    have h := hH_herm.conjStarAlgAut_star_eigenvectorUnitary
    simpa only [UH, D, Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_eq_conjTranspose,
      conjTranspose_conjTranspose, Matrix.mul_assoc, Function.comp_def,
      RCLike.ofReal_eq_complex_ofReal] using h
  have hH_diag : schattenNorm 1 H = schattenNorm 1 D := by
    rw [← hspec]
    have hUHstar : UHᴴ ∈ unitaryGroup ι ℂ := by
      rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_conjTranspose]
      exact Matrix.mem_unitaryGroup_iff'.mp hUH
    exact (schattenNorm_unitary_mul_mul_unitary 1 H hUHstar hUH).symm
  have hD_norm : schattenNorm 1 D = ∑ i, hH_herm.eigenvalues i := by
    rw [schattenNorm_diagonal_of_ne_top 1 ENNReal.one_ne_top]
    simp only [ENNReal.toReal_one, div_one, Real.rpow_one, Complex.norm_real, Real.norm_eq_abs]
    refine Finset.sum_congr rfl fun i _ ↦ abs_of_nonneg (hH_psd.eigenvalues_nonneg i)
  have hH_tr : H.trace.re = ∑ i, hH_herm.eigenvalues i := by
    have htr : H.trace = D.trace := by
      rw [← hspec, Matrix.trace_mul_cycle, ← star_eq_conjTranspose,
        Matrix.mem_unitaryGroup_iff.mp hUH, Matrix.one_mul]
    rw [htr, Matrix.trace_diagonal]
    simp
  rw [hA_eq, hH_diag, hD_norm, ← hH_tr]
  rfl

/-- Every Schatten `p`-norm (`1 ≤ p ≤ ∞`) is bounded above by the Schatten `1`-norm. -/
theorem schattenNorm_le_schattenNorm_one (p : ℝ≥0∞) [Fact (1 ≤ p)] (A : Matrix ι ι ℂ) :
    schattenNorm p A ≤ schattenNorm 1 A := by
  rcases eq_or_ne p ∞ with rfl | hp
  · rw [schattenNorm_top_eq_l2OpNorm]
    exact l2OpNorm_le_schattenNorm 1 A
  · have hp1 : 1 ≤ p.toReal := by
      simpa using ENNReal.toReal_mono hp (Fact.out : (1 : ℝ≥0∞) ≤ p)
    have hp0 : 0 < p.toReal := lt_of_lt_of_le zero_lt_one hp1
    rw [schattenNorm, schattenNorm,
      TauCeti.UnitarilyInvariantSeminorm.schatten_apply_of_ne_top p hp,
      TauCeti.UnitarilyInvariantSeminorm.schatten_apply_of_ne_top 1 ENNReal.one_ne_top]
    simp only [ENNReal.toReal_one, div_one, Real.rpow_one]
    let S : ℝ := ∑ k : Fin (Module.finrank ℂ (EuclideanSpace ℂ ι)),
      A.toEuclideanLin.singularValues k
    have hSeq : (A.toEuclideanLin.singularValues.sum fun _ s ↦ s) = S :=
      (LinearMap.sum_fin_singularValues _ (fun s ↦ s) rfl).symm
    have hS_nonneg : 0 ≤ S :=
      Finset.sum_nonneg fun _ _ ↦ LinearMap.singularValues_nonneg _ _
    rw [hSeq, ← LinearMap.sum_fin_singularValues _ (· ^ p.toReal) (Real.zero_rpow hp0.ne')]
    rcases hS_nonneg.eq_or_lt with hS0 | hSpos
    · have hall : ∀ k : Fin (Module.finrank ℂ (EuclideanSpace ℂ ι)),
          A.toEuclideanLin.singularValues k = 0 := by
        intro k
        have hle : A.toEuclideanLin.singularValues k ≤ S :=
          Finset.single_le_sum (fun _ _ ↦ LinearMap.singularValues_nonneg _ _) (Finset.mem_univ k)
        exact le_antisymm (hle.trans hS0.symm.le) (LinearMap.singularValues_nonneg _ _)
      have hsum0 : ∑ k : Fin (Module.finrank ℂ (EuclideanSpace ℂ ι)),
          A.toEuclideanLin.singularValues k ^ p.toReal = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by rw [hall k, Real.zero_rpow hp0.ne']
      rw [hsum0, Real.zero_rpow (one_div_ne_zero hp0.ne'), ← hS0]
    · have hsum_le : ∑ k : Fin (Module.finrank ℂ (EuclideanSpace ℂ ι)),
          A.toEuclideanLin.singularValues k ^ p.toReal ≤ S ^ p.toReal := by
        have h1 : ∀ k : Fin (Module.finrank ℂ (EuclideanSpace ℂ ι)),
            (A.toEuclideanLin.singularValues k / S) ^ p.toReal ≤
              A.toEuclideanLin.singularValues k / S := by
          intro k
          have hk0 : 0 ≤ A.toEuclideanLin.singularValues k / S :=
            div_nonneg (LinearMap.singularValues_nonneg _ _) hSpos.le
          have hk1 : A.toEuclideanLin.singularValues k / S ≤ 1 := by
            rw [div_le_one hSpos]
            exact Finset.single_le_sum (fun _ _ ↦ LinearMap.singularValues_nonneg _ _)
              (Finset.mem_univ k)
          exact Real.rpow_le_self_of_le_one hk0 hk1 hp1
        have h2 : ∑ k : Fin (Module.finrank ℂ (EuclideanSpace ℂ ι)),
            (A.toEuclideanLin.singularValues k / S) ^ p.toReal ≤ 1 := by
          calc ∑ k : Fin (Module.finrank ℂ (EuclideanSpace ℂ ι)),
                (A.toEuclideanLin.singularValues k / S) ^ p.toReal
              ≤ ∑ k : Fin (Module.finrank ℂ (EuclideanSpace ℂ ι)),
                A.toEuclideanLin.singularValues k / S :=
                Finset.sum_le_sum fun k _ ↦ h1 k
            _ = S / S := by rw [← Finset.sum_div]
            _ = 1 := div_self hSpos.ne'
        have h3 : (∑ k : Fin (Module.finrank ℂ (EuclideanSpace ℂ ι)),
            A.toEuclideanLin.singularValues k ^ p.toReal) / S ^ p.toReal ≤ 1 := by
          rw [Finset.sum_div]
          refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans_le h2
          rw [Real.div_rpow (LinearMap.singularValues_nonneg _ _) hSpos.le]
        exact (div_le_one (Real.rpow_pos_of_pos hSpos p.toReal)).mp h3
      calc (∑ k : Fin (Module.finrank ℂ (EuclideanSpace ℂ ι)),
              A.toEuclideanLin.singularValues k ^ p.toReal) ^ (1 / p.toReal)
          ≤ (S ^ p.toReal) ^ (1 / p.toReal) :=
            Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦
              Real.rpow_nonneg (LinearMap.singularValues_nonneg _ _) _) hsum_le (by positivity)
        _ = S := by
            rw [← Real.rpow_mul hSpos.le, mul_one_div_cancel hp0.ne', Real.rpow_one]

/-- Every density matrix has Schatten `1`-norm equal to `1`. -/
theorem schattenNorm_one_of_isDensityMatrix {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    schattenNorm 1 ρ = 1 := by
  rw [schattenNorm_one_eq_traceNorm, Matrix.traceNorm]
  have hsqrt : CFC.sqrt (ρᴴ * ρ) = ρ := by
    apply CFC.sqrt_unique _ hρ.posSemidef.nonneg
    rw [hρ.posSemidef.isHermitian.eq]
  rw [hsqrt, hρ.trace_eq_one, Complex.one_re]

/-- Every density matrix satisfies `‖ρ‖_p ≤ 1` for all `1 ≤ p ≤ ∞`. -/
theorem schattenNorm_le_one_of_isDensityMatrix (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    schattenNorm p ρ ≤ 1 :=
  (schattenNorm_le_schattenNorm_one p ρ).trans_eq (schattenNorm_one_of_isDensityMatrix hρ)

end SchattenBasic

/-! ### Interval-integral triangle inequality for unitarily invariant seminorms -/

section WithUISNormSection

/-- Auxiliary type synonym equipping `Matrix ι ι ℂ` with the norm
`A ↦ N A.toEuclideanLin + ε * ‖A‖` for `ε > 0`. -/
private def WithUISNorm (ι : Type*) [Fintype ι]
    (_N : TauCeti.UnitarilyInvariantSeminorm ℂ (EuclideanSpace ℂ ι) (EuclideanSpace ℂ ι))
    (_ε : ℝ) : Type _ :=
  Matrix ι ι ℂ

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private local instance instWithUISNormAddCommGroup
    {N : TauCeti.UnitarilyInvariantSeminorm ℂ (EuclideanSpace ℂ ι) (EuclideanSpace ℂ ι)}
    {ε : ℝ} : AddCommGroup (WithUISNorm ι N ε) :=
  inferInstanceAs (AddCommGroup (Matrix ι ι ℂ))

private noncomputable local instance instWithUISNormModule
    {N : TauCeti.UnitarilyInvariantSeminorm ℂ (EuclideanSpace ℂ ι) (EuclideanSpace ℂ ι)}
    {ε : ℝ} : Module ℝ (WithUISNorm ι N ε) :=
  inferInstanceAs (Module ℝ (Matrix ι ι ℂ))

private def WithUISNorm.toMatrix
    {N : TauCeti.UnitarilyInvariantSeminorm ℂ (EuclideanSpace ℂ ι) (EuclideanSpace ℂ ι)}
    {ε : ℝ} (a : WithUISNorm ι N ε) : Matrix ι ι ℂ :=
  a

private noncomputable local instance instWithUISNormNorm
    {N : TauCeti.UnitarilyInvariantSeminorm ℂ (EuclideanSpace ℂ ι) (EuclideanSpace ℂ ι)}
    {ε : ℝ} : Norm (WithUISNorm ι N ε) where
  norm a := N a.toMatrix.toEuclideanLin + ε * ‖a.toMatrix‖

private theorem WithUISNorm.core
    (N : TauCeti.UnitarilyInvariantSeminorm ℂ (EuclideanSpace ℂ ι) (EuclideanSpace ℂ ι))
    {ε : ℝ} (hε : 0 < ε) :
    NormedSpace.Core ℝ (WithUISNorm ι N ε) where
  norm_nonneg a := add_nonneg (apply_nonneg _ _) (mul_nonneg hε.le (norm_nonneg _))
  norm_smul r a := by
    change N (r • a.toMatrix).toEuclideanLin + ε * ‖r • a.toMatrix‖ =
      ‖r‖ * (N a.toMatrix.toEuclideanLin + ε * ‖a.toMatrix‖)
    have hN : N (r • a.toMatrix).toEuclideanLin = ‖r‖ * N a.toMatrix.toEuclideanLin := by
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ) r a.toMatrix, map_smul, map_smul_eq_mul,
        RCLike.norm_ofReal, Real.norm_eq_abs]
    have hA : ‖r • a.toMatrix‖ = ‖r‖ * ‖a.toMatrix‖ := norm_smul r a.toMatrix
    rw [hN, hA]
    ring
  norm_triangle a b := by
    change N (a.toMatrix + b.toMatrix).toEuclideanLin + ε * ‖a.toMatrix + b.toMatrix‖ ≤
      (N a.toMatrix.toEuclideanLin + ε * ‖a.toMatrix‖) +
      (N b.toMatrix.toEuclideanLin + ε * ‖b.toMatrix‖)
    have h1 : N (a.toMatrix + b.toMatrix).toEuclideanLin ≤
        N a.toMatrix.toEuclideanLin + N b.toMatrix.toEuclideanLin := by
      rw [map_add]; exact map_add_le_add _ _ _
    have h2 : ‖a.toMatrix + b.toMatrix‖ ≤ ‖a.toMatrix‖ + ‖b.toMatrix‖ := norm_add_le _ _
    nlinarith
  norm_eq_zero_iff a := by
    change N a.toMatrix.toEuclideanLin + ε * ‖a.toMatrix‖ = 0 ↔ a.toMatrix = 0
    constructor
    · intro h
      have hN : 0 ≤ N a.toMatrix.toEuclideanLin := apply_nonneg _ _
      have hA : 0 ≤ ε * ‖a.toMatrix‖ := mul_nonneg hε.le (norm_nonneg _)
      have h0 : ε * ‖a.toMatrix‖ = 0 := by linarith
      exact norm_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hε.ne')
    · intro h
      simp [h]

/-- Every unitarily invariant seminorm on `Matrix ι ι ℂ` is continuous (for the `ℓ²` operator
norm topology). -/
theorem continuous_unitarilyInvariantSeminorm
    (N : TauCeti.UnitarilyInvariantSeminorm ℂ (EuclideanSpace ℂ ι) (EuclideanSpace ℂ ι)) :
    Continuous fun A : Matrix ι ι ℂ ↦ N A.toEuclideanLin := by
  let _ : NormedAddCommGroup (WithUISNorm ι N 1) :=
    NormedAddCommGroup.ofCore (WithUISNorm.core N zero_lt_one)
  let _ : NormedSpace ℝ (WithUISNorm ι N 1) :=
    NormedSpace.ofCore (WithUISNorm.core N zero_lt_one)
  let f : Matrix ι ι ℂ →ₗ[ℝ] WithUISNorm ι N 1 := LinearMap.id
  have hf : Continuous f := f.continuous_of_finiteDimensional
  have h1 : Continuous fun A : Matrix ι ι ℂ ↦ ‖f A‖ - ‖A‖ :=
    (continuous_norm.comp hf).sub continuous_norm
  refine h1.congr fun A ↦ ?_
  change (N A.toEuclideanLin + 1 * ‖A‖) - ‖A‖ = N A.toEuclideanLin
  ring

/-- Every Schatten `p`-norm is continuous on `Matrix ι ι ℂ`. -/
theorem continuous_schattenNorm (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Continuous (schattenNorm (ι := ι) p) :=
  continuous_unitarilyInvariantSeminorm _

/-- **Interval-integral triangle inequality** for any unitarily invariant seminorm:
`N (∫ t in a..b, f t) ≤ ∫ t in a..b, N (f t)` for continuous `f` and `a ≤ b`. -/
theorem unitarilyInvariantSeminorm_intervalIntegral_le
    (N : TauCeti.UnitarilyInvariantSeminorm ℂ (EuclideanSpace ℂ ι) (EuclideanSpace ℂ ι))
    {f : ℝ → Matrix ι ι ℂ} (hf : Continuous f) {a b : ℝ} (hab : a ≤ b) :
    N (∫ t in a..b, f t).toEuclideanLin ≤ ∫ t in a..b, N (f t).toEuclideanLin := by
  have hintN : IntervalIntegrable (fun t ↦ N (f t).toEuclideanLin) volume a b :=
    ((continuous_unitarilyInvariantSeminorm N).comp hf).intervalIntegrable a b
  have hintNorm : IntervalIntegrable (fun t ↦ ‖f t‖) volume a b :=
    (continuous_norm.comp hf).intervalIntegrable a b
  have hstep : ∀ ε : ℝ, 0 < ε →
      N (∫ t in a..b, f t).toEuclideanLin ≤
        (∫ t in a..b, N (f t).toEuclideanLin) + ε * ∫ t in a..b, ‖f t‖ := by
    intro ε hε
    let _ : NormedAddCommGroup (WithUISNorm ι N ε) :=
      NormedAddCommGroup.ofCore (WithUISNorm.core N hε)
    let _ : NormedSpace ℝ (WithUISNorm ι N ε) :=
      NormedSpace.ofCore (WithUISNorm.core N hε)
    let e : Matrix ι ι ℂ ≃ₗ[ℝ] WithUISNorm ι N ε := LinearEquiv.refl ℝ (Matrix ι ι ℂ)
    have _ : FiniteDimensional ℝ (WithUISNorm ι N ε) := e.finiteDimensional
    have _ : CompleteSpace (WithUISNorm ι N ε) := FiniteDimensional.completeSpace ℝ _
    let L : Matrix ι ι ℂ →L[ℝ] WithUISNorm ι N ε := e.toLinearMap.toContinuousLinearMap
    have hcomm : L (∫ t in a..b, f t) = ∫ t in a..b, L (f t) :=
      (L.intervalIntegral_comp_comm (hf.intervalIntegrable a b)).symm
    have hnorm := intervalIntegral.norm_integral_le_integral_norm (μ := volume) hab
      (f := fun t ↦ L (f t))
    rw [← hcomm] at hnorm
    have hL : ∀ A : Matrix ι ι ℂ, ‖L A‖ = N A.toEuclideanLin + ε * ‖A‖ := fun _ ↦ rfl
    simp_rw [hL] at hnorm
    rw [intervalIntegral.integral_add hintN (hintNorm.const_mul ε),
      intervalIntegral.integral_const_mul] at hnorm
    have hnonneg : 0 ≤ ε * ‖∫ t in a..b, f t‖ := mul_nonneg hε.le (norm_nonneg _)
    linarith
  have hI : 0 ≤ ∫ t in a..b, ‖f t‖ :=
    intervalIntegral.integral_nonneg hab fun _ _ ↦ norm_nonneg _
  rcases hI.eq_or_lt with hI0 | hIpos
  · have h1 := hstep 1 zero_lt_one
    rw [← hI0, mul_zero, add_zero] at h1
    exact h1
  · refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    have h := hstep (δ / ∫ t in a..b, ‖f t‖) (div_pos hδ hIpos)
    rwa [div_mul_cancel₀ _ hIpos.ne'] at h

/-- **Interval-integral triangle inequality** for Schatten `p`-norms (`1 ≤ p ≤ ∞`). -/
theorem schattenNorm_intervalIntegral_le (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {f : ℝ → Matrix ι ι ℂ} (hf : Continuous f) {a b : ℝ} (hab : a ≤ b) :
    schattenNorm p (∫ t in a..b, f t) ≤ ∫ t in a..b, schattenNorm p (f t) :=
  unitarilyInvariantSeminorm_intervalIntegral_le _ hf hab

end WithUISNormSection

/-! ### Block-diagonal operators on bipartite Hilbert spaces `ι × κ` -/

section BlockDiagAlgebra

variable {ι κ : Type*}

/-- The block-diagonal operator `∑ k, M k ⊗ |k⟩⟨k|` on `ι × κ` with diagonal blocks `M k`. -/
def blockDiag [DecidableEq κ] (M : κ → Matrix ι ι ℂ) : Matrix (ι × κ) (ι × κ) ℂ :=
  Matrix.of fun (i, k) (j, l) ↦ if k = l then M k i j else 0

/-- Entry evaluation of `blockDiag`. -/
@[simp]
theorem blockDiag_apply [DecidableEq κ] (M : κ → Matrix ι ι ℂ) (i j : ι) (k l : κ) :
    blockDiag M (i, k) (j, l) = if k = l then M k i j else 0 := by
  simp [blockDiag]

/-- `blockDiag` expressed as the Kronecker sum `∑ k, M k ⊗ₖ Matrix.single k k 1`. -/
theorem blockDiag_eq_sum_kronecker [Fintype κ] [DecidableEq κ] (M : κ → Matrix ι ι ℂ) :
    blockDiag M = ∑ k : κ, M k ⊗ₖ Matrix.single k k (1 : ℂ) := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp only [blockDiag_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.single]
  by_cases hkl : k = l
  · subst hkl
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hbk
      simp [Matrix.of_apply, hbk]
    · simp
  · simp only [hkl, ↓reduceIte]
    refine (Finset.sum_eq_zero fun b _ ↦ ?_).symm
    by_cases hbk : b = k
    · subst hbk
      simp [Matrix.of_apply, hkl]
    · simp [Matrix.of_apply, hbk]

/-- A Kronecker product with a diagonal matrix is block-diagonal. -/
theorem kronecker_diagonal_eq_blockDiag [DecidableEq κ] (A : Matrix ι ι ℂ) (w : κ → ℂ) :
    A ⊗ₖ Matrix.diagonal w = blockDiag (fun k ↦ w k • A) := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp only [Matrix.kroneckerMap_apply, Matrix.diagonal_apply, blockDiag_apply, Matrix.smul_apply,
    smul_eq_mul]
  split_ifs <;> ring

/-- `blockDiag` sends `0` to `0`. -/
@[simp]
theorem blockDiag_zero [DecidableEq κ] :
    blockDiag (fun _ : κ ↦ (0 : Matrix ι ι ℂ)) = 0 := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp

/-- `blockDiag` sends `1` to `1`. -/
@[simp]
theorem blockDiag_one [DecidableEq ι] [DecidableEq κ] :
    blockDiag (fun _ : κ ↦ (1 : Matrix ι ι ℂ)) = 1 := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp only [blockDiag_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases hkl : k = l <;> by_cases hij : i = j <;> simp [hkl, hij]

/-- `blockDiag` is additive. -/
theorem blockDiag_add [DecidableEq κ] (M N : κ → Matrix ι ι ℂ) :
    blockDiag (fun k ↦ M k + N k) = blockDiag M + blockDiag N := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp only [blockDiag_apply, Matrix.add_apply]
  split_ifs <;> simp

/-- `blockDiag` preserves subtraction. -/
theorem blockDiag_sub [DecidableEq κ] (M N : κ → Matrix ι ι ℂ) :
    blockDiag (fun k ↦ M k - N k) = blockDiag M - blockDiag N := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp only [blockDiag_apply, Matrix.sub_apply]
  split_ifs <;> simp

/-- `blockDiag` preserves negation. -/
theorem blockDiag_neg [DecidableEq κ] (M : κ → Matrix ι ι ℂ) :
    blockDiag (fun k ↦ -M k) = -blockDiag M := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp only [blockDiag_apply, Matrix.neg_apply]
  split_ifs <;> simp

/-- `blockDiag` preserves complex scalar multiplication. -/
theorem blockDiag_smul [DecidableEq κ] (c : ℂ) (M : κ → Matrix ι ι ℂ) :
    blockDiag (fun k ↦ c • M k) = c • blockDiag M := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp only [blockDiag_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp

/-- `blockDiag` is multiplicative: `blockDiag M * blockDiag N = blockDiag (fun k ↦ M k * N k)`. -/
theorem blockDiag_mul [Fintype ι] [Fintype κ] [DecidableEq κ] (M N : κ → Matrix ι ι ℂ) :
    blockDiag M * blockDiag N = blockDiag (fun k ↦ M k * N k) := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp only [Matrix.mul_apply, blockDiag_apply, Fintype.sum_prod_type]
  by_cases hkl : k = l
  · subst hkl
    simp only [↓reduceIte]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hbk
      simp [Ne.symm hbk]
    · simp
  · simp only [hkl, ↓reduceIte]
    refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
    by_cases hkb : k = b
    · subst hkb
      simp [hkl]
    · simp [hkb]

/-- `blockDiag` commutes with conjugate transposition. -/
theorem blockDiag_conjTranspose [DecidableEq κ] (M : κ → Matrix ι ι ℂ) :
    (blockDiag M)ᴴ = blockDiag (fun k ↦ (M k)ᴴ) := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp only [conjTranspose_apply, blockDiag_apply]
  by_cases hkl : k = l
  · subst hkl; simp
  · have hlk : l ≠ k := Ne.symm hkl
    simp [hkl, hlk]

/-- `blockDiag` of Hermitian blocks is Hermitian. -/
theorem blockDiag_isHermitian [DecidableEq κ] {M : κ → Matrix ι ι ℂ}
    (hM : ∀ k, (M k).IsHermitian) :
    (blockDiag M).IsHermitian := by
  rw [Matrix.IsHermitian, blockDiag_conjTranspose]
  congr 1
  funext k
  exact (hM k).eq

/-- `blockDiag` of unitary blocks is unitary. -/
theorem blockDiag_mem_unitaryGroup [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {U : κ → Matrix ι ι ℂ} (hU : ∀ k, U k ∈ unitaryGroup ι ℂ) :
    blockDiag U ∈ unitaryGroup (ι × κ) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, blockDiag_conjTranspose, blockDiag_mul]
  rw [← blockDiag_one]
  congr 1
  funext k
  exact Matrix.mem_unitaryGroup_iff.mp (hU k)

/-- Commutator of two block-diagonal matrices is computed blockwise. -/
theorem blockDiag_commutator [Fintype ι] [Fintype κ] [DecidableEq κ] (M N : κ → Matrix ι ι ℂ) :
    blockDiag M * blockDiag N - blockDiag N * blockDiag M =
      blockDiag (fun k ↦ M k * N k - N k * M k) := by
  rw [blockDiag_mul, blockDiag_mul, ← blockDiag_sub]

/-- Tracing out the Markov register `κ` sums the diagonal blocks. -/
theorem partialTraceRight_blockDiag [Fintype κ] [DecidableEq κ] (M : κ → Matrix ι ι ℂ) :
    partialTraceRight (blockDiag M) = ∑ k : κ, M k := by
  ext i j
  simp [partialTraceRight_apply, blockDiag_apply]

/-- Tracing out the quantum register `ι` yields the diagonal matrix of block traces. -/
theorem partialTraceLeft_blockDiag [Fintype ι] [DecidableEq κ] (M : κ → Matrix ι ι ℂ) :
    partialTraceLeft (blockDiag M) = Matrix.diagonal (fun k ↦ (M k).trace) := by
  ext k l
  simp only [partialTraceLeft_apply, blockDiag_apply, Matrix.diagonal_apply, Matrix.trace,
    Matrix.diag_apply]
  by_cases hkl : k = l
  · subst hkl; simp
  · simp [hkl]

/-- Extracting the `k`-th diagonal block `⟨k|P|k⟩` of a bipartite matrix `P`. -/
def diagBlock (P : Matrix (ι × κ) (ι × κ) ℂ) (k : κ) : Matrix ι ι ℂ :=
  P.submatrix (fun i ↦ (i, k)) (fun j ↦ (j, k))

/-- Entry evaluation of `diagBlock`. -/
@[simp]
theorem diagBlock_apply (P : Matrix (ι × κ) (ι × κ) ℂ) (k : κ) (i j : ι) :
    diagBlock P k i j = P (i, k) (j, k) := by
  simp [diagBlock]

/-- `diagBlock` recovers the `k`-th block of `blockDiag M`. -/
@[simp]
theorem diagBlock_blockDiag [DecidableEq κ] (M : κ → Matrix ι ι ℂ) (k : κ) :
    diagBlock (blockDiag M) k = M k := by
  ext i j
  simp [diagBlock_apply, blockDiag_apply]

end BlockDiagAlgebra

section BlockDiagSchatten

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Matrix singular-value decomposition over any finite index type `ι`. -/
private theorem exists_matrix_svd (A : Matrix ι ι ℂ) :
    ∃ U V : Matrix ι ι ℂ, U ∈ unitaryGroup ι ℂ ∧ V ∈ unitaryGroup ι ℂ ∧
      A = U * Matrix.diagonal (fun i ↦
        (A.toEuclideanLin.singularValues (Fintype.equivFin ι i) : ℂ)) * V := by
  classical
  let eFin : OrthonormalBasis (Fin (Fintype.card ι)) ℂ (EuclideanSpace ℂ ι) :=
    (EuclideanSpace.basisFun ι ℂ).reindex (Fintype.equivFin ι)
  obtain ⟨Ulin, Vlin, hSVD⟩ :=
    A.toEuclideanLin.exists_linearIsometryEquiv_eq_comp_toLin_diagonal_comp eFin
  let U : Matrix ι ι ℂ := Matrix.toEuclideanLin.symm (Ulin : EuclideanSpace ℂ ι →ₗ[ℂ] _)
  let V : Matrix ι ι ℂ := Matrix.toEuclideanLin.symm (Vlin : EuclideanSpace ℂ ι →ₗ[ℂ] _)
  have hU_lin : U.toEuclideanLin = (Ulin : EuclideanSpace ℂ ι →ₗ[ℂ] _) :=
    LinearEquiv.apply_symm_apply _ _
  have hV_lin : V.toEuclideanLin = (Vlin : EuclideanSpace ℂ ι →ₗ[ℂ] _) :=
    LinearEquiv.apply_symm_apply _ _
  have hU_mem : U ∈ unitaryGroup ι ℂ := by
    rw [Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM]
    intro x
    change ‖U.toEuclideanLin x‖ = ‖x‖
    rw [hU_lin]
    exact Ulin.norm_map x
  have hV_mem : V ∈ unitaryGroup ι ℂ := by
    rw [Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM]
    intro x
    change ‖V.toEuclideanLin x‖ = ‖x‖
    rw [hV_lin]
    exact Vlin.norm_map x
  refine ⟨U, V, hU_mem, hV_mem, ?_⟩
  apply Matrix.toEuclideanLin.injective
  rw [toEuclideanLin_mul_eq_comp, toEuclideanLin_mul_eq_comp, hU_lin, hV_lin, LinearMap.comp_assoc]
  conv_lhs => rw [hSVD]
  congr 2
  refine (EuclideanSpace.basisFun ι ℂ).toBasis.ext fun i ↦ ?_
  have hL := Matrix.toLin_diagonal_apply_self (EuclideanSpace.basisFun ι ℂ)
    (fun i ↦ (A.toEuclideanLin.singularValues (Fintype.equivFin ι i) : ℂ)) i
  have hR := Matrix.toLin_diagonal_apply_self eFin
    (fun k ↦ (A.toEuclideanLin.singularValues k : ℂ)) (Fintype.equivFin ι i)
  have heq : eFin (Fintype.equivFin ι i) = EuclideanSpace.basisFun ι ℂ i := by
    simp [eFin]
  rw [heq] at hR
  have htoLin : (Matrix.diagonal fun j ↦
      (A.toEuclideanLin.singularValues (Fintype.equivFin ι j) : ℂ)).toEuclideanLin =
      Matrix.toLin (EuclideanSpace.basisFun ι ℂ).toBasis (EuclideanSpace.basisFun ι ℂ).toBasis
        (Matrix.diagonal fun j ↦ (A.toEuclideanLin.singularValues (Fintype.equivFin ι j) : ℂ)) :=
    DFunLike.congr_fun Matrix.toEuclideanLin_eq_toLin_orthonormal _
  rw [htoLin]
  simpa only [OrthonormalBasis.coe_toBasis, RCLike.ofReal_eq_complex_ofReal] using hR.trans hL.symm

/-- Exact Schatten `p`-norm (`1 ≤ p < ∞`) of a block-diagonal matrix:
`‖blockDiag M‖_p = (∑ k, ‖M k‖_p^p)^(1/p)`. -/
theorem schattenNorm_blockDiag_of_ne_top (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (M : κ → Matrix ι ι ℂ) :
    schattenNorm p (blockDiag M) =
      (∑ k : κ, schattenNorm p (M k) ^ p.toReal) ^ (1 / p.toReal) := by
  classical
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos (one_pos.trans_le Fact.out).ne' hp
  choose U V hU hV hSVD using fun k ↦ exists_matrix_svd (M k)
  let s : κ → ι → ℝ := fun k i ↦ (M k).toEuclideanLin.singularValues (Fintype.equivFin ι i)
  let D : κ → Matrix ι ι ℂ := fun k ↦ Matrix.diagonal (fun i ↦ (s k i : ℂ))
  have hfactor : blockDiag M = blockDiag U * blockDiag D * blockDiag V := by
    rw [blockDiag_mul, blockDiag_mul]
    congr 1
    funext k
    exact hSVD k
  have hD_diag : blockDiag D = Matrix.diagonal (fun x : ι × κ ↦ (s x.2 x.1 : ℂ)) := by
    ext ⟨i, k⟩ ⟨j, l⟩
    simp only [blockDiag_apply, D, Matrix.diagonal_apply, Prod.mk.injEq]
    by_cases hkl : k = l <;> by_cases hij : i = j <;> simp [hkl, hij]
  rw [hfactor,
    schattenNorm_unitary_mul_mul_unitary p (blockDiag D) (blockDiag_mem_unitaryGroup hU)
      (blockDiag_mem_unitaryGroup hV),
    hD_diag, schattenNorm_diagonal_of_ne_top p hp]
  congr 1
  rw [Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hMk : schattenNorm p (M k) = (∑ i : ι, (s k i) ^ p.toReal) ^ (1 / p.toReal) := by
    rw [hSVD k, schattenNorm_unitary_mul_mul_unitary p _ (hU k) (hV k),
      schattenNorm_diagonal_of_ne_top p hp]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Complex.norm_real, Real.norm_of_nonneg (LinearMap.singularValues_nonneg _ _)]
  rw [hMk, ← Real.rpow_mul (Finset.sum_nonneg fun i _ ↦
      Real.rpow_nonneg (LinearMap.singularValues_nonneg _ _) _),
    one_div_mul_cancel hp0.ne', Real.rpow_one]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Complex.norm_real, Real.norm_of_nonneg (LinearMap.singularValues_nonneg _ _)]

/-- Upper bound on the `ℓ²` operator norm of a block-diagonal matrix:
`‖blockDiag M‖ ≤ C ↔ ∀ k, ‖M k‖ ≤ C` for `0 ≤ C`. -/
theorem l2OpNorm_blockDiag_le_iff (M : κ → Matrix ι ι ℂ) {C : ℝ} (hC : 0 ≤ C) :
    ‖blockDiag M‖ ≤ C ↔ ∀ k, ‖M k‖ ≤ C := by
  classical
  choose U V hU hV hSVD using fun k ↦ exists_matrix_svd (M k)
  let s : κ → ι → ℝ := fun k i ↦ (M k).toEuclideanLin.singularValues (Fintype.equivFin ι i)
  let D : κ → Matrix ι ι ℂ := fun k ↦ Matrix.diagonal (fun i ↦ (s k i : ℂ))
  have hfactor : blockDiag M = blockDiag U * blockDiag D * blockDiag V := by
    rw [blockDiag_mul, blockDiag_mul]
    congr 1; funext k; exact hSVD k
  have hD_diag : blockDiag D = Matrix.diagonal (fun x : ι × κ ↦ (s x.2 x.1 : ℂ)) := by
    ext ⟨i, k⟩ ⟨j, l⟩
    simp only [blockDiag_apply, D, Matrix.diagonal_apply, Prod.mk.injEq]
    by_cases hkl : k = l <;> by_cases hij : i = j <;> simp [hkl, hij]
  have hnorm_eq : ‖blockDiag M‖ = ‖Matrix.diagonal (fun x : ι × κ ↦ (s x.2 x.1 : ℂ))‖ := by
    rw [← schattenNorm_top_eq_l2OpNorm, ← schattenNorm_top_eq_l2OpNorm, hfactor,
      schattenNorm_unitary_mul_mul_unitary ∞ (blockDiag D) (blockDiag_mem_unitaryGroup hU)
        (blockDiag_mem_unitaryGroup hV), hD_diag]
  have hMk_eq : ∀ k, ‖M k‖ = ‖D k‖ := fun k ↦ by
    rw [← schattenNorm_top_eq_l2OpNorm, ← schattenNorm_top_eq_l2OpNorm, hSVD k,
      schattenNorm_unitary_mul_mul_unitary ∞ (D k) (hU k) (hV k)]
  rw [hnorm_eq, Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg hC]
  constructor
  · intro h k
    rw [hMk_eq k, Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg hC]
    intro i
    exact h (i, k)
  · intro h ⟨i, k⟩
    have hk := h k
    rw [hMk_eq k, Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg hC] at hk
    exact hk i

/-- Each block's `ℓ²` operator norm is bounded by the `ℓ²` operator norm of `blockDiag M`. -/
theorem l2OpNorm_le_l2OpNorm_blockDiag (M : κ → Matrix ι ι ℂ) (k : κ) :
    ‖M k‖ ≤ ‖blockDiag M‖ :=
  (l2OpNorm_blockDiag_le_iff M (norm_nonneg _)).mp le_rfl k

/-- Exact Schatten `p`-norm of a Kronecker product `A ⊗ₖ diagonal w` with nonnegative real weights
`w`: `‖A ⊗ₖ diag(w)‖_p = ‖A‖_p * ‖w‖_p`. -/
theorem schattenNorm_kronecker_diagonal (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (A : Matrix ι ι ℂ) {w : κ → ℝ} (hw : ∀ k, 0 ≤ w k) :
    schattenNorm p (A ⊗ₖ Matrix.diagonal (fun k ↦ (w k : ℂ))) =
      schattenNorm p A * ‖WithLp.toLp p w‖ := by
  rw [kronecker_diagonal_eq_blockDiag]
  rcases eq_or_ne p ∞ with rfl | hp
  · rw [schattenNorm_top_eq_l2OpNorm, schattenNorm_top_eq_l2OpNorm, PiLp.norm_toLp]
    refine le_antisymm ?_ ?_
    · rw [l2OpNorm_blockDiag_le_iff _ (mul_nonneg (norm_nonneg A) (norm_nonneg w))]
      intro k
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hw k), mul_comm]
      exact mul_le_mul_of_nonneg_left
        ((Real.norm_of_nonneg (hw k)).symm.le.trans (norm_le_pi_norm w k)) (norm_nonneg A)
    · by_cases hA : ‖A‖ = 0
      · rw [hA, zero_mul]; exact norm_nonneg _
      · have hApos : 0 < ‖A‖ := lt_of_le_of_ne (norm_nonneg A) (Ne.symm hA)
        rw [mul_comm, ← le_div_iff₀ hApos, pi_norm_le_iff_of_nonneg
          (div_nonneg (norm_nonneg _) hApos.le)]
        intro k
        rw [le_div_iff₀ hApos, Real.norm_of_nonneg (hw k)]
        have hk := l2OpNorm_le_l2OpNorm_blockDiag (fun k ↦ (w k : ℂ) • A) k
        rwa [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hw k)] at hk
  · have hp0 : 0 < p.toReal := ENNReal.toReal_pos (one_pos.trans_le Fact.out).ne' hp
    rw [schattenNorm_blockDiag_of_ne_top p hp, PiLp.norm_eq_sum hp0]
    have hsum : ∑ k : κ, schattenNorm p ((w k : ℂ) • A) ^ p.toReal =
        schattenNorm p A ^ p.toReal * ∑ k : κ, ‖w k‖ ^ p.toReal := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [schattenNorm_smul, Complex.norm_real,
        Real.mul_rpow (norm_nonneg (w k)) (schattenNorm_nonneg p A), mul_comm]
    rw [hsum, Real.mul_rpow (Real.rpow_nonneg (schattenNorm_nonneg p A) _)
      (Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
      ← Real.rpow_mul (schattenNorm_nonneg p A), mul_one_div_cancel hp0.ne', Real.rpow_one]

end BlockDiagSchatten

/-! ### Partial-trace Schatten bound (Rastegin inequality on block-diagonal operators) -/

section PartialTraceBound

/-- The exponent `(p - 1) / p = 1 - 1 / p` appearing in the partial-trace Schatten inequality
`‖tr_M(X)‖_p ≤ Q^((p - 1)/p) ‖X‖_p`, taking value `1` at `p = ∞` and `0` at `p = 1`. -/
noncomputable def qExp (p : ℝ≥0∞) : ℝ :=
  if p = ∞ then 1 else (p.toReal - 1) / p.toReal

/-- At `p = 1`, `qExp 1 = 0`. -/
@[simp]
theorem qExp_one : qExp 1 = 0 := by
  simp [qExp]

/-- At `p = ∞`, `qExp ∞ = 1`. -/
@[simp]
theorem qExp_top : qExp ∞ = 1 := by
  simp [qExp]

/-- For `1 ≤ p ≤ ∞`, `0 ≤ qExp p`. -/
theorem qExp_nonneg (p : ℝ≥0∞) [Fact (1 ≤ p)] : 0 ≤ qExp p := by
  unfold qExp
  split_ifs with hp
  · exact zero_le_one
  · have hp1 : 1 ≤ p.toReal := by
      simpa using ENNReal.toReal_mono hp (Fact.out : (1 : ℝ≥0∞) ≤ p)
    exact div_nonneg (sub_nonneg.mpr hp1) (lt_of_lt_of_le zero_lt_one hp1).le

/-- When `p = 1`, `Q^(qExp 1) * ‖w‖_1 = 1` for any probability vector `w`. -/
theorem card_rpow_qExp_one_mul_lpNorm {κ : Type*} [Fintype κ]
    {w : κ → ℝ} (hw : ∀ k, 0 ≤ w k) (hsum : ∑ k, w k = 1) :
    (Fintype.card κ : ℝ) ^ qExp 1 * ‖WithLp.toLp 1 w‖ = 1 := by
  rw [qExp_one, Real.rpow_zero, one_mul,
    PiLp.norm_eq_sum (by norm_num : (0 : ℝ) < (1 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_one, Real.rpow_one, div_one]
  calc ∑ k, ‖w k‖ = ∑ k, w k := Finset.sum_congr rfl fun k _ ↦ Real.norm_of_nonneg (hw k)
    _ = 1 := hsum

/-- For uniform weights `w k = 1 / Q` (with `Nonempty κ`), `Q^(qExp p) * ‖w‖_p = 1` for every
`1 ≤ p ≤ ∞`. -/
theorem card_rpow_qExp_mul_lpNorm_uniform {κ : Type*} [Fintype κ] [Nonempty κ]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    (Fintype.card κ : ℝ) ^ qExp p *
      ‖WithLp.toLp p (fun _ : κ ↦ (Fintype.card κ : ℝ)⁻¹)‖ = 1 := by
  have hQpos : (0 : ℝ) < Fintype.card κ := by exact_mod_cast Fintype.card_pos
  rcases eq_or_ne p ∞ with rfl | hp
  · rw [qExp_top, Real.rpow_one, PiLp.norm_toLp]
    have hpi : ‖(fun _ : κ ↦ (Fintype.card κ : ℝ)⁻¹)‖ = (Fintype.card κ : ℝ)⁻¹ := by
      refine le_antisymm ?_ ?_
      · rw [pi_norm_le_iff_of_nonneg (inv_nonneg.mpr hQpos.le)]
        intro _; rw [Real.norm_of_nonneg (inv_nonneg.mpr hQpos.le)]
      · obtain ⟨k₀⟩ := ‹Nonempty κ›
        have h := norm_le_pi_norm (fun _ : κ ↦ (Fintype.card κ : ℝ)⁻¹) k₀
        simpa only [Real.norm_of_nonneg (inv_nonneg.mpr hQpos.le)] using h
    rw [hpi, mul_inv_cancel₀ hQpos.ne']
  · have hp0 : 0 < p.toReal := ENNReal.toReal_pos (one_pos.trans_le Fact.out).ne' hp
    rw [PiLp.norm_eq_sum hp0]
    simp only [Real.norm_of_nonneg (inv_nonneg.mpr hQpos.le), Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, qExp, hp, ↓reduceIte]
    rw [Real.inv_rpow hQpos.le,
      Real.mul_rpow hQpos.le (inv_nonneg.mpr (Real.rpow_nonneg hQpos.le _)),
      Real.inv_rpow (Real.rpow_nonneg hQpos.le _), ← Real.rpow_mul hQpos.le,
      mul_one_div_cancel hp0.ne', Real.rpow_one, ← mul_assoc, ← Real.rpow_add hQpos]
    have hexp : (p.toReal - 1) / p.toReal + 1 / p.toReal = 1 := by
      rw [← add_div, sub_add_cancel, div_self hp0.ne']
    rw [hexp, Real.rpow_one, mul_inv_cancel₀ hQpos.ne']

/-- **Rastegin partial-trace Schatten inequality on block-diagonal operators**:
for any `M : κ → Matrix ι ι ℂ` and `1 ≤ p ≤ ∞`,
`‖tr_M(blockDiag M)‖_p ≤ Q^((p - 1)/p) ‖blockDiag M‖_p`. -/
theorem schattenNorm_partialTraceRight_blockDiag_le {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (M : κ → Matrix ι ι ℂ) :
    schattenNorm p (partialTraceRight (blockDiag M)) ≤
      (Fintype.card κ : ℝ) ^ qExp p * schattenNorm p (blockDiag M) := by
  rw [partialTraceRight_blockDiag]
  rcases eq_or_ne p ∞ with rfl | hp
  · rw [qExp_top, Real.rpow_one, schattenNorm_top_eq_l2OpNorm, schattenNorm_top_eq_l2OpNorm]
    calc ‖∑ k : κ, M k‖ ≤ ∑ k : κ, ‖M k‖ := norm_sum_le _ _
      _ ≤ ∑ _k : κ, ‖blockDiag M‖ :=
        Finset.sum_le_sum fun k _ ↦ l2OpNorm_le_l2OpNorm_blockDiag M k
      _ = (Fintype.card κ : ℝ) * ‖blockDiag M‖ := by simp
  · have hp1 : 1 ≤ p.toReal := by
      simpa using ENNReal.toReal_mono hp (Fact.out : (1 : ℝ≥0∞) ≤ p)
    have hp0 : 0 < p.toReal := lt_of_lt_of_le zero_lt_one hp1
    have htri : schattenNorm p (∑ k : κ, M k) ≤ ∑ k : κ, schattenNorm p (M k) :=
      schattenNorm_sum_le p Finset.univ M
    have hpow := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (s := Finset.univ)
      (f := fun k : κ ↦ schattenNorm p (M k)) hp1 fun k _ ↦ schattenNorm_nonneg p (M k)
    simp only [Finset.card_univ] at hpow
    have hsum_nonneg : 0 ≤ ∑ k : κ, schattenNorm p (M k) :=
      Finset.sum_nonneg fun k _ ↦ schattenNorm_nonneg p (M k)
    have hrpow_le := Real.rpow_le_rpow (Real.rpow_nonneg hsum_nonneg p.toReal) hpow
      (one_div_nonneg.mpr hp0.le)
    rw [← Real.rpow_mul hsum_nonneg, mul_one_div_cancel hp0.ne', Real.rpow_one,
      Real.mul_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        (Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (schattenNorm_nonneg p (M k)) _),
      ← Real.rpow_mul (Nat.cast_nonneg _), mul_one_div,
      ← schattenNorm_blockDiag_of_ne_top p hp M] at hrpow_le
    simpa [qExp, hp] using htri.trans hrpow_le

/-- **Source-term Hölder bound (Appendix A, Eq. (37))**: for `0 < p`, conjugate exponents
`q, r` with `q.HolderConjugate r`, and nonnegative `w, c : κ → ℝ`,
`(∑ k, w k ^ p * c k ^ p) ^ (1 / p) ≤ (∑ k, w k ^ (p * q)) ^ (1 / (p * q)) *
  (∑ k, c k ^ (p * r)) ^ (1 / (p * r))`. -/
theorem rpow_sum_mul_le_holder {κ : Type*} [Fintype κ] {p q r : ℝ} (hp : 0 < p)
    (hqr : q.HolderConjugate r) {w c : κ → ℝ} (hw : ∀ k, 0 ≤ w k) (hc : ∀ k, 0 ≤ c k) :
    (∑ k : κ, w k ^ p * c k ^ p) ^ (1 / p) ≤
      (∑ k : κ, w k ^ (p * q)) ^ (1 / (p * q)) *
        (∑ k : κ, c k ^ (p * r)) ^ (1 / (p * r)) := by
  have h1 := Real.inner_le_Lp_mul_Lq (s := Finset.univ)
    (f := fun k ↦ w k ^ p) (g := fun k ↦ c k ^ p) hqr
  have h2 : ∑ k : κ, w k ^ p * c k ^ p ≤
      (∑ k : κ, w k ^ (p * q)) ^ (1 / q) * (∑ k : κ, c k ^ (p * r)) ^ (1 / r) := by
    refine h1.trans_eq ?_
    congr 1
    · congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [abs_of_nonneg (Real.rpow_nonneg (hw k) p), ← Real.rpow_mul (hw k)]
    · congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [abs_of_nonneg (Real.rpow_nonneg (hc k) p), ← Real.rpow_mul (hc k)]
  have h3 := Real.rpow_le_rpow
    (Finset.sum_nonneg fun k _ ↦ mul_nonneg (Real.rpow_nonneg (hw k) p) (Real.rpow_nonneg (hc k) p))
    h2 (one_div_nonneg.mpr hp.le)
  rw [Real.mul_rpow (Real.rpow_nonneg (Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (hw k) _) _)
      (Real.rpow_nonneg (Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (hc k) _) _),
    ← Real.rpow_mul (Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (hw k) _),
    ← Real.rpow_mul (Finset.sum_nonneg fun k _ ↦ Real.rpow_nonneg (hc k) _)] at h3
  refine h3.trans_eq ?_
  congr 2 <;> ring

end PartialTraceBound

/-! ### Pure-state fidelity, Fuchs–van de Graaf, and induced `p → p` superoperator norm -/

section FidelityAndSuperop

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Pure-state fidelity `F(|ψ⟩⟨ψ|, ρ) = Re Tr(|ψ⟩⟨ψ| ρ) = Re ⟨ψ, ρ ψ⟩` (the Uhlmann–Jozsa squared
fidelity used in footnote 3 of Section 5.1, `main.tex:405-408`). -/
noncomputable def pureStateFidelity (ψ : EuclideanSpace ℂ ι) (ρ : Matrix ι ι ℂ) : ℝ :=
  (pureState ψ * ρ).trace.re

/-- **Pure-state Fuchs–van de Graaf inequality** (`main.tex:406`): for a unit vector `ψ` and any
density matrix `ρ`, `1 - F(|ψ⟩⟨ψ|, ρ) ≤ (1 / 2) ‖|ψ⟩⟨ψ| - ρ‖_1`. -/
theorem one_sub_pureStateFidelity_le_traceDistance {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1)
    {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    1 - pureStateFidelity ψ ρ ≤ traceDistance (pureState ψ) ρ := by
  let P : Matrix ι ι ℂ := pureState ψ
  have hP2 : P * P = P := pureState_mul_self_of_norm_eq_one ψ hψ
  have hP_herm : P.IsHermitian := (posSemidef_pureState ψ).isHermitian
  have hP_tr : P.trace = 1 := by
    rw [trace_pureState, hψ]
    simp
  let U : Matrix ι ι ℂ := (2 : ℂ) • P - 1
  have hU_herm : U.IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_sub, conjTranspose_smul, conjTranspose_one, hP_herm.eq]
    simp [U]
  have hU2 : U * U = 1 := by
    simp only [U, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, Matrix.one_mul, Matrix.mul_one,
      hP2]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    ring
  have hU_mem : U ∈ unitaryGroup ι ℂ := hU_herm.mem_unitaryGroup_of_mul_self hU2
  have hbound := Matrix.re_trace_conjTranspose_mul_le_traceNorm (P - ρ) U hU_mem
  rw [hU_herm.eq] at hbound
  have hcalc : (U * (P - ρ)).trace = (2 : ℂ) * (1 - (P * ρ).trace) := by
    have hmul : U * (P - ρ) = (2 : ℂ) • P - (2 : ℂ) • (P * ρ) - P + ρ := by
      simp only [U, sub_mul, mul_sub, smul_mul_assoc, Matrix.one_mul, hP2]
      abel
    rw [hmul, trace_add, trace_sub, trace_sub, trace_smul, trace_smul, hP_tr, hρ.trace_eq_one]
    simp only [smul_eq_mul]
    ring
  have hre : (U * (P - ρ)).trace.re = 2 * (1 - pureStateFidelity ψ ρ) := by
    rw [hcalc, Complex.mul_re]
    simp [pureStateFidelity, P]
  rw [hre] at hbound
  unfold traceDistance
  linarith

/-- Pure-state fidelity error bounded by half the Schatten `1`-norm difference. -/
theorem one_sub_pureStateFidelity_le_half_schattenNorm_one {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1)
    {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    1 - pureStateFidelity ψ ρ ≤ schattenNorm 1 (pureState ψ - ρ) / 2 := by
  rw [schattenNorm_one_eq_traceNorm]
  exact one_sub_pureStateFidelity_le_traceDistance hψ hρ

/-- General Uhlmann root-fidelity error bounded by half the Schatten `1`-norm difference,
wrapping `Cslib.Quantum.one_sub_rootFidelity_le_traceDistance`. -/
theorem one_sub_rootFidelity_le_half_schattenNorm_one {ρ σ : Matrix ι ι ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) :
    1 - rootFidelity ρ σ ≤ schattenNorm 1 (ρ - σ) / 2 := by
  rw [schattenNorm_one_eq_traceNorm]
  exact one_sub_rootFidelity_le_traceDistance hρ hσ

/-- The induced `p → p` superoperator norm
`‖Φ‖_{p → p} := sup_{‖σ‖_p ≤ 1} ‖Φ(σ)‖_p` (`main.tex:374`). -/
noncomputable def inducedSchattenNorm (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) : ℝ :=
  sSup {r : ℝ | ∃ σ : Matrix ι ι ℂ, schattenNorm p σ ≤ 1 ∧ r = schattenNorm p (Φ σ)}

/-- Every linear superoperator `Φ` on finite-dimensional matrices is bounded in Schatten
`p`-norm. -/
theorem exists_bound_schattenNorm_apply (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) :
    ∃ C ≥ 0, ∀ σ : Matrix ι ι ℂ, schattenNorm p (Φ σ) ≤ C * schattenNorm p σ := by
  have h1 : ∀ σ : Matrix ι ι ℂ, schattenNorm p (Φ σ) ≤
      (Fintype.card ι : ℝ) * ‖(Φ.toContinuousLinearMap : Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ)‖ *
        schattenNorm p σ := by
    intro σ
    have htr : schattenNorm 1 (Φ σ) ≤ (Fintype.card ι : ℝ) * ‖Φ σ‖ := by
      obtain ⟨U, hU, hmax, _⟩ := (Φ σ).traceNorm_eq_max_re_trace
      rw [schattenNorm_one_eq_traceNorm, ← hmax]
      calc (Uᴴ * Φ σ).trace.re ≤ ‖(Uᴴ * Φ σ).trace‖ := Complex.re_le_norm _
        _ ≤ (Fintype.card ι : ℝ) * ‖Uᴴ * Φ σ‖ := Matrix.norm_trace_le_card_mul_l2_opNorm _
        _ = (Fintype.card ι : ℝ) * ‖Φ σ‖ := by
          have hU' : Uᴴ ∈ unitaryGroup ι ℂ := by
            rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_conjTranspose]
            exact Matrix.mem_unitaryGroup_iff'.mp hU
          rw [← schattenNorm_top_eq_l2OpNorm, ← schattenNorm_top_eq_l2OpNorm]
          simpa [Matrix.mul_one] using
            congrArg ((Fintype.card ι : ℝ) * ·)
              (schattenNorm_unitary_mul_mul_unitary ∞ (Φ σ) hU' (one_mem _))
    calc schattenNorm p (Φ σ) ≤ schattenNorm 1 (Φ σ) := schattenNorm_le_schattenNorm_one p _
      _ ≤ (Fintype.card ι : ℝ) * ‖Φ σ‖ := htr
      _ ≤ (Fintype.card ι : ℝ) *
            (‖(Φ.toContinuousLinearMap : Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ)‖ * ‖σ‖) := by
          gcongr
          exact (Φ.toContinuousLinearMap : Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ).le_opNorm σ
      _ ≤ (Fintype.card ι : ℝ) *
            (‖(Φ.toContinuousLinearMap : Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ)‖ *
              schattenNorm p σ) := by
          gcongr
          exact l2OpNorm_le_schattenNorm p σ
      _ = (Fintype.card ι : ℝ) *
            ‖(Φ.toContinuousLinearMap : Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ)‖ *
            schattenNorm p σ := by ring
  exact ⟨(Fintype.card ι : ℝ) * ‖(Φ.toContinuousLinearMap : Matrix ι ι ℂ →L[ℂ] Matrix ι ι ℂ)‖,
    by positivity, h1⟩

/-- The defining set of `inducedSchattenNorm p Φ` is nonempty and bounded above. -/
private theorem inducedSchattenNorm_set_nonempty_bddAbove (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) :
    let S := {r : ℝ | ∃ σ : Matrix ι ι ℂ, schattenNorm p σ ≤ 1 ∧ r = schattenNorm p (Φ σ)}
    S.Nonempty ∧ BddAbove S := by
  refine ⟨⟨0, 0, by simp, by simp⟩, ?_⟩
  obtain ⟨C, hC, hbound⟩ := exists_bound_schattenNorm_apply p Φ
  refine ⟨C, ?_⟩
  rintro _ ⟨σ, hσ, rfl⟩
  calc schattenNorm p (Φ σ) ≤ C * schattenNorm p σ := hbound σ
    _ ≤ C * 1 := mul_le_mul_of_nonneg_left hσ hC
    _ = C := mul_one C

/-- The induced `p → p` superoperator norm is nonnegative. -/
theorem inducedSchattenNorm_nonneg (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) :
    0 ≤ inducedSchattenNorm p Φ := by
  have ⟨_, hbdd⟩ := inducedSchattenNorm_set_nonempty_bddAbove p Φ
  exact le_csSup hbdd ⟨0, by simp, by simp⟩

/-- Characterization of upper bounds on the induced `p → p` norm: for `0 ≤ B`,
`‖Φ‖_{p → p} ≤ B ↔ ∀ σ, ‖Φ σ‖_p ≤ B * ‖σ‖_p`. -/
theorem inducedSchattenNorm_le_iff (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) {B : ℝ} (hB : 0 ≤ B) :
    inducedSchattenNorm p Φ ≤ B ↔
      ∀ σ : Matrix ι ι ℂ, schattenNorm p (Φ σ) ≤ B * schattenNorm p σ := by
  have ⟨hne, hbdd⟩ := inducedSchattenNorm_set_nonempty_bddAbove p Φ
  constructor
  · intro h σ
    rcases (schattenNorm_nonneg p σ).eq_or_lt with h0 | hpos
    · have hσ0 : σ = 0 := (schattenNorm_eq_zero_iff p).mp h0.symm
      simp [hσ0]
    · set τ : Matrix ι ι ℂ := ((schattenNorm p σ)⁻¹ : ℂ) • σ
      have hτ : schattenNorm p τ ≤ 1 := by
        rw [schattenNorm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hpos.le,
          inv_mul_cancel₀ hpos.ne']
      have hle : schattenNorm p (Φ τ) ≤ B :=
        (le_csSup hbdd ⟨τ, hτ, rfl⟩).trans h
      rw [map_smul, schattenNorm_smul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg hpos.le, inv_mul_le_iff₀ hpos] at hle
      rwa [mul_comm] at hle
  · intro h
    refine csSup_le hne ?_
    rintro _ ⟨σ, hσ, rfl⟩
    calc schattenNorm p (Φ σ) ≤ B * schattenNorm p σ := h σ
      _ ≤ B * 1 := mul_le_mul_of_nonneg_left hσ hB
      _ = B := mul_one B

/-- Applying a superoperator scales Schatten `p`-norm by at most `‖Φ‖_{p → p}`. -/
theorem schattenNorm_apply_le_inducedSchattenNorm (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) (σ : Matrix ι ι ℂ) :
    schattenNorm p (Φ σ) ≤ inducedSchattenNorm p Φ * schattenNorm p σ :=
  (inducedSchattenNorm_le_iff p Φ (inducedSchattenNorm_nonneg p Φ)).mp le_rfl σ

/-- Triangle inequality for the induced `p → p` superoperator norm. -/
theorem inducedSchattenNorm_add_le (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (Φ Ψ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) :
    inducedSchattenNorm p (Φ + Ψ) ≤ inducedSchattenNorm p Φ + inducedSchattenNorm p Ψ := by
  rw [inducedSchattenNorm_le_iff p _
    (add_nonneg (inducedSchattenNorm_nonneg p Φ) (inducedSchattenNorm_nonneg p Ψ))]
  intro σ
  calc schattenNorm p ((Φ + Ψ) σ) = schattenNorm p (Φ σ + Ψ σ) := rfl
    _ ≤ schattenNorm p (Φ σ) + schattenNorm p (Ψ σ) := schattenNorm_add_le p _ _
    _ ≤ inducedSchattenNorm p Φ * schattenNorm p σ +
        inducedSchattenNorm p Ψ * schattenNorm p σ :=
      add_le_add (schattenNorm_apply_le_inducedSchattenNorm p Φ σ)
        (schattenNorm_apply_le_inducedSchattenNorm p Ψ σ)
    _ = (inducedSchattenNorm p Φ + inducedSchattenNorm p Ψ) * schattenNorm p σ := by ring

/-- Submultiplicativity of the induced `p → p` superoperator norm under composition. -/
theorem inducedSchattenNorm_comp_le (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (Φ Ψ : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) :
    inducedSchattenNorm p (Φ ∘ₗ Ψ) ≤ inducedSchattenNorm p Φ * inducedSchattenNorm p Ψ := by
  rw [inducedSchattenNorm_le_iff p _
    (mul_nonneg (inducedSchattenNorm_nonneg p Φ) (inducedSchattenNorm_nonneg p Ψ))]
  intro σ
  calc schattenNorm p ((Φ ∘ₗ Ψ) σ) = schattenNorm p (Φ (Ψ σ)) := rfl
    _ ≤ inducedSchattenNorm p Φ * schattenNorm p (Ψ σ) :=
      schattenNorm_apply_le_inducedSchattenNorm p Φ (Ψ σ)
    _ ≤ inducedSchattenNorm p Φ * (inducedSchattenNorm p Ψ * schattenNorm p σ) :=
      mul_le_mul_of_nonneg_left (schattenNorm_apply_le_inducedSchattenNorm p Ψ σ)
        (inducedSchattenNorm_nonneg p Φ)
    _ = (inducedSchattenNorm p Φ * inducedSchattenNorm p Ψ) * schattenNorm p σ := by ring

end FidelityAndSuperop

end Papers.arxiv_2411_06485
