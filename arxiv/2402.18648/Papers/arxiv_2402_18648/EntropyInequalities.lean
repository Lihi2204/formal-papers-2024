module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vahid Asadi, Richard Cleve, Eric Culf, Alex
   May, "Linear gate bounds against natural functions for position-verification",
   arXiv:2402.18648, https://arxiv.org/abs/2402.18648, DOI:
   https://doi.org/10.22331/q-2025-01-21-1604. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import Papers.arxiv_2402_18648.PurifiedDistance
import CslibFrontier.Computability.Circuit.Quantum.GateMatrix
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Kronecker
import CslibFrontier.Foundations.Quantum.DensityMatrix.RelativeEntropyDataProcessing
import CslibFrontier.Probability.Entropy.Fano
import CslibFrontier.Probability.PMF.Coin
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Conditional entropy, Complementary Information Trade-off (`thm:CIT`), and Winter continuity

This module formalizes Theorems 1 (`thm:CIT`, Renes–Boileau 2009) and 2 (`eq:condentropycont`,
Winter 2016) of Section 2.1 of `arXiv:2402.18648` ("Linear gate bounds against natural functions
for position-verification" by Vahid Asadi, Richard Cleve, Eric Culf, and Alex May),
unconditionally under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2402_18648.condEntropy`: quantum conditional von Neumann entropy `H(A|B)_ρ`.
* `Papers.arxiv_2402_18648.compBasisProj` / `hadBasisProj`: computational and Hadamard
  single-qubit measurement projectors.
* `Papers.arxiv_2402_18648.measureCompBasis` / `measureHadBasis`: computational and Hadamard
  basis measurement maps on a qubit register.
* `Papers.arxiv_2402_18648.traceOutThird` / `traceOutSecond`: tripartite partial traces.

## Main results

* `Papers.arxiv_2402_18648.condEntropy_le_partialTrace_cond`: strong subadditivity
  `H(A|BC)_ρ ≤ H(A|B)_ρ`.
* `Papers.arxiv_2402_18648.condEntropy_continuity` (`eq:condentropycont`, Winter 2016):
  `|H(A|B)_ρ - H(A|B)_σ| ≤ 2 ε log₂ d_A + (1 + ε) h(ε / (1 + ε))`.
* `Papers.arxiv_2402_18648.complementary_information_tradeoff` (`thm:CIT`, Renes–Boileau):
  `H(Z|E)_ρ + H(Z|F)_σ ≥ 1` for any tripartite pure state (and mixed-state corollary).
-/

public section

namespace Papers.arxiv_2402_18648

open Matrix Cslib.Quantum
open scoped MatrixOrder ComplexOrder Kronecker

variable {ι κ μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype μ] [DecidableEq μ]

/-- Quantum conditional von Neumann entropy `H(A|B)_ρ = S(ρ_{AB}) - S(ρ_B)` in bits. -/
@[expose] noncomputable def condEntropy (ρ : Matrix (ι × κ) (ι × κ) ℂ) : ℝ :=
  vonNeumannEntropy ρ - vonNeumannEntropy (partialTraceLeft ρ)

/-- Expansion of `condEntropy` as `S(ρ_{AB}) - S(ρ_B)`. -/
theorem condEntropy_eq_sub (ρ : Matrix (ι × κ) (ι × κ) ℂ) :
    condEntropy ρ = vonNeumannEntropy ρ - vonNeumannEntropy (partialTraceLeft ρ) := rfl

private theorem ofReal_smul_eq_real_smul {α β : Type*} (r : ℝ) (M : Matrix α β ℂ) :
    (r : ℂ) • M = r • M := by
  ext i j
  simp [Complex.real_smul]

/-- Functional calculus on a real diagonal matrix. -/
private theorem cfc_diagonal_real' (f : ℝ → ℝ) (d : ι → ℝ) :
    cfc f (diagonal fun i => (d i : ℂ)) = diagonal fun i => (f (d i) : ℂ) := by
  classical
  let D : Matrix ι ι ℂ := diagonal fun i => (d i : ℂ)
  have hD : D.IsHermitian := Matrix.isHermitian_diagonal_of_self_adjoint _ (by ext i; simp)
  let T : Set ℝ := spectrum ℝ D ∪ Set.range d
  have hT : T.Finite := D.finite_real_spectrum.union (Set.finite_range d)
  let P := Lagrange.interpolate hT.toFinset id f
  have hp (r : ℝ) (hr : r ∈ T) : P.eval r = f r :=
    Lagrange.eval_interpolate_at_node f (Set.injOn_id _) (hT.mem_toFinset.mpr hr)
  have hc : cfc f D = Polynomial.aeval D P := by
    rw [← cfc_polynomial P D hD.isSelfAdjoint]
    exact cfc_congr fun r hr => (hp r (Or.inl hr)).symm
  have haeval (Q : Polynomial ℝ) :
      Polynomial.aeval D Q = diagonal fun i => ((Q.eval (d i) : ℝ) : ℂ) := by
    induction Q using Polynomial.induction_on' with
    | add p q ihp ihq =>
      rw [map_add, ihp, ihq]
      ext i j
      by_cases hij : i = j <;> simp [hij, Polynomial.eval_add]
    | monomial n r =>
      rw [Polynomial.aeval_monomial]
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [D, Algebra.algebraMap_eq_smul_one, diagonal_pow, Polynomial.eval_monomial,
          Complex.real_smul]
      · simp [D, Algebra.algebraMap_eq_smul_one, diagonal_pow, hij]
  rw [hc, haeval P]
  congr 1; funext i
  exact congrArg Complex.ofReal (hp (d i) (Or.inr ⟨i, rfl⟩))

/-- Functional calculus commutes with `1 ⊗ₖ ·` on Hermitian matrices. -/
private theorem cfc_one_kronecker (f : ℝ → ℝ) {σ : Matrix κ κ ℂ} (hσ : σ.IsHermitian) :
    cfc f ((1 : Matrix ι ι ℂ) ⊗ₖ σ) = (1 : Matrix ι ι ℂ) ⊗ₖ cfc f σ := by
  let U : Matrix κ κ ℂ := hσ.eigenvectorUnitary
  let D : Matrix κ κ ℂ := diagonal fun k => (hσ.eigenvalues k : ℂ)
  have hU_mem : U ∈ unitaryGroup κ ℂ := hσ.eigenvectorUnitary.2
  have hU_mul' : Uᴴ * U = 1 := (mem_unitaryGroup_iff').mp hU_mem
  have hσ_eq : σ = U * D * Uᴴ := hσ.spectral_theorem
  let W : Matrix (ι × κ) (ι × κ) ℂ := (1 : Matrix ι ι ℂ) ⊗ₖ U
  have hW_mem : W ∈ unitaryGroup (ι × κ) ℂ := by
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose, conjTranspose_kronecker, conjTranspose_one,
      ← mul_kronecker_mul, Matrix.one_mul, hU_mul', one_kronecker_one]
  let W_unit : unitaryGroup (ι × κ) ℂ := ⟨W, hW_mem⟩
  let Dbig : Matrix (ι × κ) (ι × κ) ℂ := diagonal fun p : ι × κ => (hσ.eigenvalues p.2 : ℂ)
  have h1D : (1 : Matrix ι ι ℂ) ⊗ₖ D = Dbig := by
    ext ⟨i₁, k₁⟩ ⟨i₂, k₂⟩
    by_cases hi : i₁ = i₂ <;> by_cases hk : k₁ = k₂ <;> simp [D, Dbig, hi, hk]
  have hbig_eq : (1 : Matrix ι ι ℂ) ⊗ₖ σ = Unitary.conjStarAlgAut ℂ _ W_unit Dbig := by
    rw [Unitary.conjStarAlgAut_apply]
    change (1 : Matrix ι ι ℂ) ⊗ₖ σ = W * Dbig * Wᴴ
    rw [← h1D, hσ_eq]
    simp only [W, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
      Matrix.mul_one]
  have hDbig_herm : Dbig.IsHermitian :=
    Matrix.isHermitian_diagonal_of_self_adjoint _ (by ext p; simp)
  have hD_herm : D.IsHermitian :=
    Matrix.isHermitian_diagonal_of_self_adjoint _ (by ext k; simp)
  have hcfc_big : cfc f ((1 : Matrix ι ι ℂ) ⊗ₖ σ) =
      Unitary.conjStarAlgAut ℂ _ W_unit (cfc f Dbig) := by
    rw [hbig_eq]
    exact (StarAlgHomClass.map_cfc (Unitary.conjStarAlgAut ℂ (Matrix (ι × κ) (ι × κ) ℂ) W_unit)
      f Dbig (Dbig.finite_real_spectrum.continuousOn _)
      (Unitary.conjStarAlgAut ℂ _ W_unit).toAlgEquiv.toLinearMap.continuous_of_finiteDimensional
      hDbig_herm.isSelfAdjoint
      (hDbig_herm.isSelfAdjoint.map (Unitary.conjStarAlgAut ℂ _ W_unit))).symm
  have hcfc_σ : cfc f σ = Unitary.conjStarAlgAut ℂ _ hσ.eigenvectorUnitary (cfc f D) := by
    have h1 : σ = Unitary.conjStarAlgAut ℂ _ hσ.eigenvectorUnitary D := hσ.spectral_theorem
    conv_lhs => rw [h1]
    exact (StarAlgHomClass.map_cfc
      (Unitary.conjStarAlgAut ℂ (Matrix κ κ ℂ) hσ.eigenvectorUnitary)
      f D (D.finite_real_spectrum.continuousOn _)
      (Unitary.conjStarAlgAut ℂ _
        hσ.eigenvectorUnitary).toAlgEquiv.toLinearMap.continuous_of_finiteDimensional
      hD_herm.isSelfAdjoint
      (hD_herm.isSelfAdjoint.map (Unitary.conjStarAlgAut ℂ _ hσ.eigenvectorUnitary))).symm
  rw [hcfc_big, hcfc_σ, cfc_diagonal_real' f (fun p : ι × κ => hσ.eigenvalues p.2),
    cfc_diagonal_real' f hσ.eigenvalues]
  have hfD : (1 : Matrix ι ι ℂ) ⊗ₖ diagonal (fun k => (f (hσ.eigenvalues k) : ℂ)) =
      diagonal (fun p : ι × κ => (f (hσ.eigenvalues p.2) : ℂ)) := by
    ext ⟨i₁, k₁⟩ ⟨i₂, k₂⟩
    by_cases hi : i₁ = i₂ <;> by_cases hk : k₁ = k₂ <;> simp [hi, hk]
  change W * diagonal (fun p : ι × κ => (f (hσ.eigenvalues p.2) : ℂ)) * Wᴴ =
    (1 : Matrix ι ι ℂ) ⊗ₖ (U * diagonal (fun k => (f (hσ.eigenvalues k) : ℂ)) * Uᴴ)
  rw [← hfD]
  simp only [W, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
    Matrix.mul_one]

omit [DecidableEq κ] in
/-- Support inclusion `ρ ≪ 1 ⊗ₖ tr_A(ρ)` for any positive semidefinite bipartite matrix. -/
private theorem supportLE_one_kronecker_partialTraceLeft {ρ : Matrix (ι × κ) (ι × κ) ℂ}
    (hρ : ρ.PosSemidef) : SupportLE ρ ((1 : Matrix ι ι ℂ) ⊗ₖ partialTraceLeft ρ) := by
  intro v hv
  have hslice (i : ι) : partialTraceLeft ρ *ᵥ (fun k => v (i, k)) = 0 := by
    ext k
    have h1 := congrFun hv (i, k)
    rw [one_kronecker_mulVec_apply] at h1
    exact h1
  have hblock (i : ι) : ρ *ᵥ (fun p : ι × κ => if p.1 = i then v p else 0) = 0 := by
    let w : ι × κ → ℂ := fun p => if p.1 = i then v p else 0
    apply hρ.dotProduct_mulVec_zero_iff.mp
    have hle : (star w ⬝ᵥ (ρ *ᵥ w)).re ≤ 0 := by
      have hsub_le : (star w ⬝ᵥ (ρ *ᵥ w)).re ≤
          (star (fun k => v (i, k)) ⬝ᵥ (partialTraceLeft ρ *ᵥ (fun k => v (i, k)))).re := by
        have hsum_eq : star (fun k => v (i, k)) ⬝ᵥ (partialTraceLeft ρ *ᵥ (fun k => v (i, k))) =
            ∑ i' : ι, star (fun k => v (i, k)) ⬝ᵥ
              ((ρ.submatrix (fun k => (i', k)) (fun k => (i', k))) *ᵥ (fun k => v (i, k))) := by
          rw [partialTraceLeft_eq_sum_submatrix, Matrix.sum_mulVec, dotProduct_sum]
        have hself : star w ⬝ᵥ (ρ *ᵥ w) =
            star (fun k => v (i, k)) ⬝ᵥ
              ((ρ.submatrix (fun k => (i, k)) (fun k => (i, k))) *ᵥ (fun k => v (i, k))) := by
          simp only [dotProduct, mulVec, Pi.star_apply, w, Fintype.sum_prod_type, submatrix_apply]
          rw [Finset.sum_eq_single i]
          · refine Finset.sum_congr rfl fun k₁ _ => ?_
            simp only [ite_true]
            congr 1
            rw [Finset.sum_eq_single i]
            · simp
            · intro i' _ hi'; simp [hi']
            · intro h; exact absurd (Finset.mem_univ i) h
          · intro i' _ hi'; simp [hi']
          · intro h; exact absurd (Finset.mem_univ i) h
        rw [hself, hsum_eq, Complex.re_sum]
        refine Finset.single_le_sum
          (f := fun i' : ι => (star (fun k => v (i, k)) ⬝ᵥ
            ((ρ.submatrix (fun k => (i', k)) (fun k => (i', k))) *ᵥ (fun k => v (i, k)))).re)
          (fun i' _ => ?_) (Finset.mem_univ i)
        have hsub_psd : (ρ.submatrix (fun k => (i', k)) (fun k => (i', k))).PosSemidef :=
          hρ.submatrix _
        exact (Complex.nonneg_iff.mp (hsub_psd.dotProduct_mulVec_nonneg _)).1
      rw [hslice i, dotProduct_zero, Complex.zero_re] at hsub_le
      exact hsub_le
    have hge := hρ.dotProduct_mulVec_nonneg w
    have hre_eq : (star w ⬝ᵥ (ρ *ᵥ w)).re = 0 := le_antisymm hle (Complex.nonneg_iff.mp hge).1
    exact Complex.ext hre_eq (Complex.nonneg_iff.mp hge).2.symm
  have hv_sum : v = ∑ i : ι, fun p : ι × κ => if p.1 = i then v p else 0 := by
    ext ⟨i₀, k₀⟩
    simp [Finset.sum_apply]
  have hmul_sum : ρ *ᵥ (∑ i : ι, fun p : ι × κ => if p.1 = i then v p else 0) =
      ∑ i : ι, ρ *ᵥ (fun p : ι × κ => if p.1 = i then v p else 0) := by
    ext q
    simp only [mulVec, dotProduct, Finset.sum_apply, Finset.mul_sum]
    exact Finset.sum_comm
  rw [hv_sum, hmul_sum]
  exact Finset.sum_eq_zero fun i _ => hblock i

/-- Key identity: `D(ρ_{AB} ‖ 1_A ⊗ ρ_B) = -ln(2) · H(A|B)_ρ` for any density matrix `ρ`. -/
theorem relativeEntropy_one_kronecker_partialTraceLeft {ρ : Matrix (ι × κ) (ι × κ) ℂ}
    (hρ : IsDensityMatrix ρ) :
    relativeEntropy ρ ((1 : Matrix ι ι ℂ) ⊗ₖ partialTraceLeft ρ) =
      ((-(Real.log 2 * condEntropy ρ) : ℝ) : WithTop ℝ) := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [relativeEntropy_of_supportLE (supportLE_one_kronecker_partialTraceLeft hρ.posSemidef)]
  congr 1
  unfold relativeEntropyReal condEntropy vonNeumannEntropy
  rw [cfc_one_kronecker Real.log hρ.partialTraceLeft.posSemidef.isHermitian,
    mul_sub, trace_sub, Complex.sub_re]
  have htr : (ρ * ((1 : Matrix ι ι ℂ) ⊗ₖ cfc Real.log (partialTraceLeft ρ))).trace =
      (partialTraceLeft ρ * cfc Real.log (partialTraceLeft ρ)).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
      kroneckerMap_apply, Matrix.one_apply, partialTraceLeft_apply]
    trans ∑ i : ι, ∑ k₁ : κ, ∑ k₂ : κ,
        ρ (i, k₁) (i, k₂) * cfc Real.log (partialTraceLeft ρ) k₂ k₁
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k₁ _ => ?_
      rw [Finset.sum_eq_single i]
      · simp
      · intro i' _ hi'; simp [hi']
      · intro h; exact absurd (Finset.mem_univ i) h
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k₂ _ => ?_
      rw [← Finset.sum_mul]
  rw [htr]
  field_simp [hlog2]
  ring

/-- **Strong subadditivity / data processing for conditional entropy**:
tracing out part of the conditioning system cannot decrease conditional entropy,
`H(A | B C)_ρ ≤ H(A | B)_ρ`. -/
theorem condEntropy_le_partialTrace_cond {ρ : Matrix (ι × (κ × μ)) (ι × (κ × μ)) ℂ}
    (hρ : IsDensityMatrix ρ) :
    condEntropy ρ ≤
      condEntropy (partialTraceRight (reindex (Equiv.prodAssoc ι κ μ).symm
        (Equiv.prodAssoc ι κ μ).symm ρ)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let e : (ι × κ) × μ ≃ ι × (κ × μ) := Equiv.prodAssoc ι κ μ
  let ρ' : Matrix ((ι × κ) × μ) ((ι × κ) × μ) ℂ := reindex e.symm e.symm ρ
  let σ : Matrix (ι × (κ × μ)) (ι × (κ × μ)) ℂ := (1 : Matrix ι ι ℂ) ⊗ₖ partialTraceLeft ρ
  let σ' : Matrix ((ι × κ) × μ) ((ι × κ) × μ) ℂ := reindex e.symm e.symm σ
  have hρ'_psd : ρ'.PosSemidef := hρ.posSemidef.submatrix _
  have hσ_psd : σ.PosSemidef := Matrix.PosSemidef.one.kronecker hρ.partialTraceLeft.posSemidef
  have hσ'_psd : σ'.PosSemidef := hσ_psd.submatrix _
  have hdp := relativeEntropy_partialTraceRight_le hρ'_psd hσ'_psd
  have hre : relativeEntropy ρ' σ' = relativeEntropy ρ σ :=
    relativeEntropy_reindex e.symm hρ.posSemidef.isHermitian hσ_psd
  rw [hre, relativeEntropy_one_kronecker_partialTraceLeft hρ] at hdp
  have hσ'_tr : partialTraceRight σ' =
      (1 : Matrix ι ι ℂ) ⊗ₖ partialTraceLeft (partialTraceRight ρ') := by
    ext ⟨i₁, k₁⟩ ⟨i₂, k₂⟩
    simp only [partialTraceRight_apply, partialTraceLeft_apply, σ', ρ', σ, e,
      reindex_apply, submatrix_apply, Equiv.symm_symm, Equiv.prodAssoc_apply,
      kroneckerMap_apply, Matrix.one_apply]
    by_cases hi : i₁ = i₂
    · subst hi
      simp only [ite_true, one_mul]
      exact Finset.sum_comm
    · simp [hi]
  have hρ'_tr : IsDensityMatrix (partialTraceRight ρ') := by
    have hρ'_dm : IsDensityMatrix ρ' := by
      refine ⟨hρ'_psd, ?_⟩
      have htr : ρ'.trace = ρ.trace := by
        simpa only [ρ', trace, diag_apply, reindex_apply, submatrix_apply, Equiv.symm_symm] using
          e.sum_comp (fun p : ι × (κ × μ) => ρ p p)
      rw [htr, hρ.trace_eq_one]
    exact hρ'_dm.partialTraceRight
  rw [hσ'_tr, relativeEntropy_one_kronecker_partialTraceLeft hρ'_tr, WithTop.coe_le_coe] at hdp
  nlinarith

/-- Reindexing both factors by an equivalence preserves von Neumann entropy. -/
theorem vonNeumannEntropy_reindex (e : ι ≃ κ) {ρ : Matrix ι ι ℂ} (hρ : ρ.IsHermitian) :
    vonNeumannEntropy (reindex e e ρ) = vonNeumannEntropy ρ := by
  let V : Matrix κ ι ℂ := (1 : Matrix κ κ ℂ).submatrix (Equiv.refl κ) e
  have hV : Vᴴ * V = 1 := by
    ext i j
    simp [V, Matrix.mul_apply, Matrix.one_apply]
  have hconj : V * ρ * Vᴴ = reindex e e ρ := by
    ext k₁ k₂
    simp only [V, Matrix.mul_apply, conjTranspose_apply, submatrix_apply, Equiv.refl_apply,
      Matrix.one_apply, reindex_apply]
    rw [Finset.sum_eq_single (e.symm k₂)]
    · simp only [Equiv.apply_symm_apply, ite_true, star_one, mul_one]
      rw [Finset.sum_eq_single (e.symm k₁)]
      · simp
      · intro i _ hi
        have : k₁ ≠ e i := fun h => hi (by simp [h])
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro j _ hj
      have : k₂ ≠ e j := fun h => hj (by simp [h])
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [← hconj, vonNeumannEntropy_conj_isometry hV hρ]

/-- Upper bound `H(A|B)_ρ ≤ log₂ d_A` for every density matrix `ρ`. -/
theorem condEntropy_le_logb_card {ρ : Matrix (ι × κ) (ι × κ) ℂ} (hρ : IsDensityMatrix ρ) :
    condEntropy ρ ≤ Real.logb 2 (Fintype.card ι) := by
  unfold condEntropy
  have h1 := vonNeumannEntropy_subadditivity hρ
  have h2 := vonNeumannEntropy_le_logb_card hρ.partialTraceRight
  linarith

/-- Lower bound `-log₂ d_A ≤ H(A|B)_ρ` via Araki–Lieb. -/
theorem neg_logb_card_le_condEntropy {ρ : Matrix (ι × κ) (ι × κ) ℂ} (hρ : IsDensityMatrix ρ) :
    -Real.logb 2 (Fintype.card ι) ≤ condEntropy ρ := by
  unfold condEntropy
  have h1 := vonNeumannEntropy_arakiLieb hρ
  have h2 := vonNeumannEntropy_le_logb_card hρ.partialTraceRight
  linarith

/-- Von Neumann entropy of a classical-quantum state `∑_x p(x) ρ_x ⊗ |x⟩⟨x|` equals
`H(p) + ∑_x p(x) S(ρ_x)`. -/
theorem vonNeumannEntropy_classicalQuantumState {X : Type*} [Fintype X] [DecidableEq X]
    (p : PMF X) {ρ : X → Matrix ι ι ℂ} (hρ : ∀ x, IsDensityMatrix (ρ x)) :
    vonNeumannEntropy (classicalQuantumState p ρ) =
      Cslib.Probability.PMF.entropy p + ∑ x, (p x).toReal * vonNeumannEntropy (ρ x) := by
  let U : X → Matrix ι ι ℂ := fun x => (hρ x).posSemidef.isHermitian.eigenvectorUnitary
  let lam : X → ι → ℝ := fun x => (hρ x).posSemidef.isHermitian.eigenvalues
  let V : Matrix (ι × X) (ι × X) ℂ :=
    Matrix.of fun p₁ p₂ => if p₁.2 = p₂.2 then U p₁.2 p₁.1 p₂.1 else 0
  have hV : Vᴴ * V = 1 := by
    ext ⟨i₁, x₁⟩ ⟨i₂, x₂⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [conjTranspose_apply, V, of_apply]
    by_cases hx : x₁ = x₂
    · subst hx
      have hU : (U x₁)ᴴ * U x₁ = 1 :=
        Unitary.coe_star_mul_self (hρ x₁).posSemidef.isHermitian.eigenvectorUnitary
      have h1 : ∑ i : ι, ∑ x : X,
          star (if x = x₁ then U x i i₁ else 0) * (if x = x₁ then U x i i₂ else 0) =
          ((U x₁)ᴴ * U x₁) i₁ i₂ := by
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_eq_single x₁]
        · simp [conjTranspose_apply]
        · intro x _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ x₁) h
      rw [h1, hU]
      by_cases hi : i₁ = i₂ <;> simp [hi, Matrix.one_apply]
    · have h0 : ∑ i : ι, ∑ x : X,
          star (if x = x₁ then U x i i₁ else 0) * (if x = x₂ then U x i i₂ else 0) = 0 := by
        refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun x _ => ?_
        by_cases h1 : x = x₁
        · subst h1; simp [hx]
        · simp [h1]
      rw [h0]
      have hne : (i₁, x₁) ≠ (i₂, x₂) := fun h => hx (congrArg Prod.snd h)
      simp [hne]
  let D : Matrix (ι × X) (ι × X) ℂ :=
    diagonal fun q : ι × X => (((p q.2).toReal * lam q.2 q.1 : ℝ) : ℂ)
  have hconj : V * D * Vᴴ = classicalQuantumState p ρ := by
    ext ⟨i₁, x₁⟩ ⟨i₂, x₂⟩
    rw [Matrix.mul_apply]
    dsimp only [D]
    simp_rw [Matrix.mul_diagonal]
    simp only [Fintype.sum_prod_type, conjTranspose_apply, V, of_apply]
    by_cases hx : x₁ = x₂
    · subst hx
      have hspec : ρ x₁ = U x₁ * diagonal (fun j => (lam x₁ j : ℂ)) * (U x₁)ᴴ :=
        (hρ x₁).posSemidef.isHermitian.spectral_theorem
      have hsum : ∑ i : ι, ∑ x : X,
          (if x₁ = x then U x₁ i₁ i else 0) * (((p x).toReal * lam x i : ℝ) : ℂ) *
            star (if x₁ = x then U x₁ i₂ i else 0) =
          ((p x₁).toReal : ℂ) *
            (U x₁ * diagonal (fun j => (lam x₁ j : ℂ)) * (U x₁)ᴴ) i₁ i₂ := by
        rw [Matrix.mul_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Matrix.mul_diagonal, conjTranspose_apply, Finset.sum_eq_single x₁]
        · simp only [ite_true, Complex.ofReal_mul]
          ring
        · intro x _ hne; simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ x₁) h
      rw [hsum, ← hspec]
      simp [classicalQuantumState, blockDiagonal_apply, Complex.real_smul]
    · have h0 : ∑ i : ι, ∑ x : X,
          (if x₁ = x then U x₁ i₁ i else 0) * (((p x).toReal * lam x i : ℝ) : ℂ) *
            star (if x₂ = x then U x₂ i₂ i else 0) = 0 := by
        refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun x _ => ?_
        by_cases h1 : x₁ = x
        · subst h1; simp [Ne.symm hx]
        · simp [h1]
      rw [h0]
      simp [classicalQuantumState, blockDiagonal_apply, hx]
  have hD_herm : D.IsHermitian :=
    Matrix.isHermitian_diagonal_of_self_adjoint _ (by ext q; simp)
  rw [← hconj, vonNeumannEntropy_conj_isometry hV hD_herm,
    vonNeumannEntropy_diagonal, Cslib.Probability.PMF.entropy_eq_sum]
  simp_rw [vonNeumannEntropy_eq_sum_eigenvalues (hρ _).posSemidef.isHermitian]
  rw [Fintype.sum_prod_type_right]
  have hterm (x : X) :
      ∑ i : ι, Real.negMulLog ((p x).toReal * lam x i) =
        Real.negMulLog (p x).toReal + (p x).toReal * ∑ i : ι, Real.negMulLog (lam x i) := by
    have hsum_lam : ∑ i : ι, lam x i = 1 := by
      have ht := (hρ x).posSemidef.isHermitian.trace_eq_sum_eigenvalues
      rw [(hρ x).trace_eq_one] at ht
      change (1 : ℂ) = ∑ i, (lam x i : ℂ) at ht
      exact_mod_cast ht.symm
    have hsplit : ∑ i : ι, Real.negMulLog ((p x).toReal * lam x i) =
        ∑ i : ι, (lam x i * Real.negMulLog (p x).toReal +
          (p x).toReal * Real.negMulLog (lam x i)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Real.negMulLog_mul]
    rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_mul, hsum_lam, one_mul, ← Finset.mul_sum]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, add_div]
  congr 1
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [mul_div_assoc]

/-- **Concavity of quantum conditional entropy**:
`(1 - p) H(A|B)_ρ + p H(A|B)_σ ≤ H(A|B)_{(1-p)ρ + pσ}`. -/
theorem condEntropy_concave {ρ σ : Matrix (ι × κ) (ι × κ) ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (1 - p) * condEntropy ρ + p * condEntropy σ ≤
      condEntropy (((1 - p : ℝ) : ℂ) • ρ + (p : ℂ) • σ) := by
  let q : PMF Bool := Cslib.Probability.PMF.coin ⟨p, hp0, hp1⟩
  let f : Bool → Matrix (ι × κ) (ι × κ) ℂ := fun b => bif b then σ else ρ
  have hf (b : Bool) : IsDensityMatrix (f b) := by cases b <;> assumption
  have hqt : (q true).toReal = p := by
    simpa [q] using Cslib.Probability.PMF.coin_apply_toReal ⟨p, hp0, hp1⟩ true
  have hqf : (q false).toReal = 1 - p := by
    simpa [q] using Cslib.Probability.PMF.coin_apply_toReal ⟨p, hp0, hp1⟩ false
  let Ω : Matrix ((ι × κ) × Bool) ((ι × κ) × Bool) ℂ := classicalQuantumState q f
  let e : (ι × κ) × Bool ≃ ι × (κ × Bool) := Equiv.prodAssoc ι κ Bool
  let Ω' : Matrix (ι × (κ × Bool)) (ι × (κ × Bool)) ℂ := reindex e e Ω
  have hΩ : IsDensityMatrix Ω := isDensityMatrix_classicalQuantumState q hf
  have hΩ' : IsDensityMatrix Ω' := by
    refine ⟨hΩ.posSemidef.submatrix _, ?_⟩
    have htr_Ω' : Ω'.trace = Ω.trace := by
      simpa only [Ω', trace, diag_apply, reindex_apply, submatrix_apply] using
        e.symm.sum_comp (fun x => Ω x x)
    rw [htr_Ω', hΩ.trace_eq_one]
  have hssa := condEntropy_le_partialTrace_cond hΩ'
  have hre_inv : reindex e.symm e.symm Ω' = Ω := by
    ext x y; simp [Ω', reindex_apply]
  rw [hre_inv] at hssa
  have htr : partialTraceRight Ω = ((1 - p : ℝ) : ℂ) • ρ + (p : ℂ) • σ := by
    rw [partialTraceRight_classicalQuantumState, Fintype.sum_bool, hqt, hqf]
    simp only [f, Bool.cond_true, Bool.cond_false]
    rw [← ofReal_smul_eq_real_smul, ← ofReal_smul_eq_real_smul, add_comm]
  rw [htr] at hssa
  have hS_Ω' : vonNeumannEntropy Ω' =
      Cslib.Probability.PMF.entropy q + (1 - p) * vonNeumannEntropy ρ +
        p * vonNeumannEntropy σ := by
    rw [vonNeumannEntropy_reindex e hΩ.posSemidef.isHermitian,
      vonNeumannEntropy_classicalQuantumState q hf, Fintype.sum_bool, hqt, hqf]
    simp only [f, Bool.cond_true, Bool.cond_false]
    ring
  have hmarg_eq : partialTraceLeft Ω' =
      classicalQuantumState q (fun b => partialTraceLeft (f b)) := by
    ext ⟨k₁, b₁⟩ ⟨k₂, b₂⟩
    simp only [partialTraceLeft_apply, Ω', Ω, reindex_apply, submatrix_apply, e,
      Equiv.prodAssoc_symm_apply, classicalQuantumState, blockDiagonal_apply]
    by_cases hb : b₁ = b₂
    · subst hb
      simp only [ite_true, Matrix.smul_apply, partialTraceLeft_apply, Complex.real_smul,
        ← Finset.mul_sum]
    · simp [hb]
  have hS_B : vonNeumannEntropy (partialTraceLeft Ω') =
      Cslib.Probability.PMF.entropy q +
        (1 - p) * vonNeumannEntropy (partialTraceLeft ρ) +
        p * vonNeumannEntropy (partialTraceLeft σ) := by
    rw [hmarg_eq, vonNeumannEntropy_classicalQuantumState q (fun b => (hf b).partialTraceLeft),
      Fintype.sum_bool, hqt, hqf]
    simp only [f, Bool.cond_true, Bool.cond_false]
    ring
  have hcond_Ω' : condEntropy Ω' = (1 - p) * condEntropy ρ + p * condEntropy σ := by
    unfold condEntropy
    rw [hS_Ω', hS_B]
    ring
  linarith

/-- **Almost-convexity of quantum conditional entropy** (Winter 2016):
`H(A|B)_{(1-p)ρ + pσ} ≤ (1 - p) H(A|B)_ρ + p H(A|B)_σ + h(p)`. -/
theorem condEntropy_almost_convex {ρ σ : Matrix (ι × κ) (ι × κ) ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    condEntropy (((1 - p : ℝ) : ℂ) • ρ + (p : ℂ) • σ) ≤
      (1 - p) * condEntropy ρ + p * condEntropy σ + binaryEntropy p := by
  let q : PMF Bool := Cslib.Probability.PMF.coin ⟨p, hp0, hp1⟩
  let f : Bool → Matrix (ι × κ) (ι × κ) ℂ := fun b => bif b then σ else ρ
  have hf (b : Bool) : IsDensityMatrix (f b) := by cases b <;> assumption
  have hqt : (q true).toReal = p := by
    simpa [q] using Cslib.Probability.PMF.coin_apply_toReal ⟨p, hp0, hp1⟩ true
  have hqf : (q false).toReal = 1 - p := by
    simpa [q] using Cslib.Probability.PMF.coin_apply_toReal ⟨p, hp0, hp1⟩ false
  have hAB := holevoInformation_le_entropy q hf
  have hB := holevoInformation_nonneg q (fun b => (hf b).partialTraceLeft)
  unfold holevoInformation at hAB hB
  rw [Fintype.sum_bool, Fintype.sum_bool, hqt, hqf] at hAB hB
  simp only [f, Bool.cond_true, Bool.cond_false] at hAB hB
  have hsumAB : p • σ + (1 - p) • ρ = ((1 - p : ℝ) : ℂ) • ρ + (p : ℂ) • σ := by
    rw [← ofReal_smul_eq_real_smul, ← ofReal_smul_eq_real_smul, add_comm]
  have hsumB : partialTraceLeft (((1 - p : ℝ) : ℂ) • ρ + (p : ℂ) • σ) =
      p • partialTraceLeft σ + (1 - p) • partialTraceLeft ρ := by
    rw [partialTraceLeft_add, partialTraceLeft_smul, partialTraceLeft_smul,
      ofReal_smul_eq_real_smul, ofReal_smul_eq_real_smul, add_comm]
  have hcoin_ent : Cslib.Probability.PMF.entropy q = binaryEntropy p := by
    rw [Cslib.Probability.PMF.entropy_coin, binaryEntropy_eq_div_log_two]
  rw [hsumAB, hcoin_ent] at hAB
  rw [← hsumB] at hB
  unfold condEntropy
  linarith

/-- Monotonicity of `t ↦ (1 + t) h(t / (1 + t))` for `0 ≤ t`. -/
private theorem g_winter_mono {t ε : ℝ} (ht : 0 ≤ t) (hle : t ≤ ε) :
    (1 + t) * binaryEntropy (t / (1 + t)) ≤ (1 + ε) * binaryEntropy (ε / (1 + ε)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let g : ℝ → ℝ := fun x => (1 + x) * Real.binEntropy (x / (1 + x))
  have hg_eq (x : ℝ) (hx : 0 ≤ x) :
      g x = (1 + x) * Real.log (1 + x) - x * Real.log x := by
    have h1x : 0 < 1 + x := by linarith
    dsimp only [g]
    by_cases hx0 : x = 0
    · subst hx0; simp
    · rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog]
      have h1sub : 1 - x / (1 + x) = 1 / (1 + x) := by field_simp [h1x.ne']; ring
      rw [h1sub, Real.log_div hx0 h1x.ne', Real.log_div (by norm_num : (1 : ℝ) ≠ 0) h1x.ne',
        Real.log_one, zero_sub]
      field_simp [h1x.ne']
      ring
  have hmono : g t ≤ g ε := by
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    · have hcont : ContinuousOn g (Set.Icc t ε) := by
        intro x hx
        have h1x : 0 < 1 + x := by linarith [hx.1]
        have h1 : ContinuousAt (fun y => (1 + y) * Real.binEntropy (y / (1 + y))) x :=
          (continuous_const.add continuous_id).continuousAt.mul
            (Real.binEntropy_continuous.continuousAt.comp
              (continuousAt_id.div (continuous_const.add continuous_id).continuousAt h1x.ne'))
        exact h1.continuousWithinAt
      have hderiv : ∀ x ∈ Set.Ioo t ε,
          HasDerivAt g (Real.log (1 + x) - Real.log x) x := by
        intro x hx
        have hxpos : 0 < x := lt_of_le_of_lt ht hx.1
        have h1x : 0 < 1 + x := by linarith
        have hEq : g =ᶠ[nhds x] fun y => (1 + y) * Real.log (1 + y) - y * Real.log y := by
          filter_upwards [eventually_gt_nhds hxpos] with y hy
          exact hg_eq y hy.le
        refine HasDerivAt.congr_of_eventuallyEq ?_ hEq
        have hlin : HasDerivAt (fun y : ℝ => 1 + y) 1 x := by
          simpa using (hasDerivAt_id x).const_add 1
        have hd1 : HasDerivAt (fun y : ℝ => (1 + y) * Real.log (1 + y))
            (1 * Real.log (1 + x) + (1 + x) * (1 / (1 + x))) x :=
          hlin.mul (hlin.log h1x.ne')
        have hd2 : HasDerivAt (fun y : ℝ => y * Real.log y) (1 * Real.log x + x * x⁻¹) x :=
          (hasDerivAt_id x).mul (Real.hasDerivAt_log hxpos.ne')
        have hd := hd1.sub hd2
        convert hd using 1
        field_simp [h1x.ne', hxpos.ne']
        ring
      have hpos_deriv : ∀ x ∈ Set.Ioo t ε, 0 ≤ Real.log (1 + x) - Real.log x := by
        intro x hx
        have hxpos : 0 < x := lt_of_le_of_lt ht hx.1
        linarith [Real.log_le_log hxpos (by linarith : x ≤ 1 + x)]
      exact monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc t ε) hcont
        (fun x hx => (hderiv x (by simpa [interior_Icc] using hx)).hasDerivWithinAt)
        (fun x hx => hpos_deriv x (by simpa [interior_Icc] using hx))
        ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
  rw [binaryEntropy_eq_div_log_two, binaryEntropy_eq_div_log_two, ← mul_div_assoc, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right hmono hlog2.le

/-- **Theorem 2 (`eq:condentropycont`, Winter 2016 — continuity of conditional entropy)**:
If `traceDistance ρ σ ≤ ε` for bipartite density matrices `ρ, σ` on `A × B`, then
`|H(A|B)_ρ - H(A|B)_σ| ≤ 2 ε log₂ d_A + (1 + ε) h(ε / (1 + ε))`. -/
theorem condEntropy_continuity {ρ σ : Matrix (ι × κ) (ι × κ) ℂ}
    (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) {ε : ℝ}
    (hdist : traceDistance ρ σ ≤ ε) :
    |condEntropy ρ - condEntropy σ| ≤
      2 * ε * Real.logb 2 (Fintype.card ι) + (1 + ε) * binaryEntropy (ε / (1 + ε)) := by
  suffices hside : ∀ {ρ₁ σ₁ : Matrix (ι × κ) (ι × κ) ℂ},
      IsDensityMatrix ρ₁ → IsDensityMatrix σ₁ → traceDistance ρ₁ σ₁ ≤ ε →
      condEntropy ρ₁ - condEntropy σ₁ ≤
        2 * ε * Real.logb 2 (Fintype.card ι) + (1 + ε) * binaryEntropy (ε / (1 + ε)) by
    refine abs_sub_le_iff.mpr ⟨hside hρ hσ hdist, ?_⟩
    exact hside hσ hρ (by rwa [traceDistance_comm])
  intro ρ₁ σ₁ hρ₁ hσ₁ hdist₁
  let t : ℝ := traceDistance ρ₁ σ₁
  have ht0 : 0 ≤ t := traceDistance_nonneg ρ₁ σ₁
  have hε0 : 0 ≤ ε := ht0.trans hdist₁
  have hcard : (1 : ℝ) ≤ Fintype.card ι := by
    have hne : Nonempty (ι × κ) := by
      by_contra h
      rw [not_nonempty_iff] at h
      have h0 : ρ₁.trace = 0 := by simp [Matrix.trace]
      rw [hρ₁.trace_eq_one] at h0
      exact one_ne_zero h0
    have : Nonempty ι := ⟨hne.some.1⟩
    exact_mod_cast Fintype.card_pos (α := ι)
  have hlogd : 0 ≤ Real.logb 2 (Fintype.card ι) := Real.logb_nonneg (by norm_num) hcard
  by_cases ht_zero : t = 0
  · have heq : ρ₁ = σ₁ := (traceDistance_eq_zero_iff ρ₁ σ₁).mp ht_zero
    subst heq
    rw [sub_self]
    have hterm2 : 0 ≤ (1 + ε) * binaryEntropy (ε / (1 + ε)) := by
      have h1 : (0 : ℝ) ≤ (1 + 0) * binaryEntropy (0 / (1 + 0)) := by simp
      exact h1.trans (g_winter_mono le_rfl hε0)
    nlinarith
  · have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht_zero)
    let Δ := ρ₁ - σ₁
    have hΔ : Δ.IsHermitian := hρ₁.posSemidef.isHermitian.sub hσ₁.posSemidef.isHermitian
    let U : Matrix (ι × κ) (ι × κ) ℂ := hΔ.eigenvectorUnitary
    have hU_mul : Uᴴ * U = 1 := Unitary.coe_star_mul_self hΔ.eigenvectorUnitary
    let posPart : (ι × κ) → ℝ := fun q => max (hΔ.eigenvalues q) 0
    let negPart : (ι × κ) → ℝ := fun q => max (-hΔ.eigenvalues q) 0
    let ΔPos : Matrix (ι × κ) (ι × κ) ℂ := U * diagonal (fun q => (posPart q : ℂ)) * Uᴴ
    let ΔNeg : Matrix (ι × κ) (ι × κ) ℂ := U * diagonal (fun q => (negPart q : ℂ)) * Uᴴ
    have hΔ_eq : Δ = ΔPos - ΔNeg := by
      have hspec : Δ = U * diagonal (fun q => (hΔ.eigenvalues q : ℂ)) * Uᴴ := hΔ.spectral_theorem
      rw [hspec]
      dsimp only [ΔPos, ΔNeg]
      rw [← sub_mul, ← mul_sub]
      congr 2
      ext q₁ q₂
      by_cases hq : q₁ = q₂
      · subst hq
        simp only [Matrix.sub_apply, diagonal_apply_eq, ← Complex.ofReal_sub, Complex.ofReal_inj,
          posPart, negPart]
        rcases le_total (hΔ.eigenvalues q₁) 0 with h | h
        · rw [max_eq_right h, max_eq_left (by linarith)]; ring
        · rw [max_eq_left h, max_eq_right (by linarith)]; ring
      · simp [hq]
    have hΔ_tr_zero : ∑ q, hΔ.eigenvalues q = 0 := by
      have ht := hΔ.trace_eq_sum_eigenvalues
      have htr0 : Δ.trace = 0 := by
        simp [Δ, trace_sub, hρ₁.trace_eq_one, hσ₁.trace_eq_one]
      rw [htr0] at ht
      have hc : ((∑ q, hΔ.eigenvalues q : ℝ) : ℂ) = 0 := by
        push_cast; exact ht.symm
      exact Complex.ofReal_eq_zero.mp hc
    have hsum_abs : ∑ q, |hΔ.eigenvalues q| = 2 * t := by
      have htn := hΔ.traceNorm_eq_sum_abs_eigenvalues
      have ht_def : t = Δ.traceNorm / 2 := rfl
      linarith
    have htr_pos : ∑ q, posPart q = t := by
      have h1 : ∀ q, posPart q - negPart q = hΔ.eigenvalues q := fun q => by
        dsimp only [posPart, negPart]
        rcases le_total (hΔ.eigenvalues q) 0 with h | h
        · rw [max_eq_right h, max_eq_left (by linarith)]; ring
        · rw [max_eq_left h, max_eq_right (by linarith)]; ring
      have h2 : ∀ q, posPart q + negPart q = |hΔ.eigenvalues q| := fun q => by
        dsimp only [posPart, negPart]
        rcases le_total (hΔ.eigenvalues q) 0 with h | h
        · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonpos h]; ring
        · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h]; ring
      have hs1 : (∑ q, posPart q) - ∑ q, negPart q = 0 := by
        rw [← Finset.sum_sub_distrib]
        simpa only [h1] using hΔ_tr_zero
      have hs2 : (∑ q, posPart q) + ∑ q, negPart q = 2 * t := by
        rw [← Finset.sum_add_distrib]
        simpa only [h2] using hsum_abs
      linarith
    have htr_neg : ∑ q, negPart q = t := by
      have h1 : ∀ q, posPart q - negPart q = hΔ.eigenvalues q := fun q => by
        dsimp only [posPart, negPart]
        rcases le_total (hΔ.eigenvalues q) 0 with h | h
        · rw [max_eq_right h, max_eq_left (by linarith)]; ring
        · rw [max_eq_left h, max_eq_right (by linarith)]; ring
      have hs1 : (∑ q, posPart q) - ∑ q, negPart q = 0 := by
        rw [← Finset.sum_sub_distrib]
        simpa only [h1] using hΔ_tr_zero
      linarith
    let τPos : Matrix (ι × κ) (ι × κ) ℂ := ((t⁻¹ : ℝ) : ℂ) • ΔPos
    let τNeg : Matrix (ι × κ) (ι × κ) ℂ := ((t⁻¹ : ℝ) : ℂ) • ΔNeg
    have hτPos : IsDensityMatrix τPos := by
      refine ⟨?_, ?_⟩
      · have hdiag : (diagonal fun q => (posPart q : ℂ)).PosSemidef :=
          Matrix.posSemidef_diagonal_iff.mpr fun q =>
            Complex.nonneg_iff.mpr ⟨le_max_right _ _, rfl⟩
        rw [show τPos = t⁻¹ • ΔPos from ofReal_smul_eq_real_smul _ _]
        exact (hdiag.mul_mul_conjTranspose_same U).smul (inv_nonneg.mpr ht_pos.le)
      · rw [trace_smul, trace_mul_cycle, hU_mul, Matrix.one_mul, trace_diagonal]
        have hsumc : (∑ q, (posPart q : ℂ)) = (t : ℂ) := by exact_mod_cast htr_pos
        rw [hsumc, smul_eq_mul, ← Complex.ofReal_mul, inv_mul_cancel₀ ht_pos.ne',
          Complex.ofReal_one]
    have hτNeg : IsDensityMatrix τNeg := by
      refine ⟨?_, ?_⟩
      · have hdiag : (diagonal fun q => (negPart q : ℂ)).PosSemidef :=
          Matrix.posSemidef_diagonal_iff.mpr fun q =>
            Complex.nonneg_iff.mpr ⟨le_max_right _ _, rfl⟩
        rw [show τNeg = t⁻¹ • ΔNeg from ofReal_smul_eq_real_smul _ _]
        exact (hdiag.mul_mul_conjTranspose_same U).smul (inv_nonneg.mpr ht_pos.le)
      · rw [trace_smul, trace_mul_cycle, hU_mul, Matrix.one_mul, trace_diagonal]
        have hsumc : (∑ q, (negPart q : ℂ)) = (t : ℂ) := by exact_mod_cast htr_neg
        rw [hsumc, smul_eq_mul, ← Complex.ofReal_mul, inv_mul_cancel₀ ht_pos.ne',
          Complex.ofReal_one]
    let p : ℝ := t / (1 + t)
    have h1t : 0 < 1 + t := by linarith
    have hp0 : 0 ≤ p := div_nonneg ht_pos.le h1t.le
    have hp1 : p ≤ 1 := (div_le_one h1t).mpr (by linarith)
    have h1p : 1 - p = 1 / (1 + t) := by dsimp only [p]; field_simp [h1t.ne']; ring
    have hω_eq : ((1 - p : ℝ) : ℂ) • ρ₁ + (p : ℂ) • τNeg =
        ((1 - p : ℝ) : ℂ) • σ₁ + (p : ℂ) • τPos := by
      have hdiff : ρ₁ + (t : ℂ) • τNeg = σ₁ + (t : ℂ) • τPos := by
        have h1 : (t : ℂ) • τNeg = ΔNeg := by
          simp only [τNeg, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ ht_pos.ne',
            Complex.ofReal_one, one_smul]
        have h2 : (t : ℂ) • τPos = ΔPos := by
          simp only [τPos, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ ht_pos.ne',
            Complex.ofReal_one, one_smul]
        rw [h1, h2]
        have h3 : ρ₁ - σ₁ = ΔPos - ΔNeg := hΔ_eq
        calc
          ρ₁ + ΔNeg = (ρ₁ - σ₁) + σ₁ + ΔNeg := by abel
          _ = (ΔPos - ΔNeg) + σ₁ + ΔNeg := by rw [h3]
          _ = σ₁ + ΔPos := by abel
      have hscale := congrArg (fun M : Matrix (ι × κ) (ι × κ) ℂ =>
        (((1 + t)⁻¹ : ℝ) : ℂ) • M) hdiff
      simp only [smul_add, smul_smul, ← Complex.ofReal_mul] at hscale
      have hc1 : (1 + t)⁻¹ = 1 - p := by rw [h1p, one_div]
      have hc2 : (1 + t)⁻¹ * t = p := by dsimp only [p]; ring
      rwa [hc2, hc1] at hscale
    have hconc := condEntropy_concave hρ₁ hτNeg hp0 hp1
    have hconv := condEntropy_almost_convex hσ₁ hτPos hp0 hp1
    rw [hω_eq] at hconc
    have hcomb : (1 - p) * (condEntropy ρ₁ - condEntropy σ₁) ≤
        p * (condEntropy τPos - condEntropy τNeg) + binaryEntropy p := by linarith
    have hbound : condEntropy τPos - condEntropy τNeg ≤ 2 * Real.logb 2 (Fintype.card ι) := by
      linarith [condEntropy_le_logb_card hτPos, neg_logb_card_le_condEntropy hτNeg]
    have hstep1 : (1 - p) * (condEntropy ρ₁ - condEntropy σ₁) ≤
        p * (2 * Real.logb 2 (Fintype.card ι)) + binaryEntropy p := by nlinarith
    have hmul := mul_le_mul_of_nonneg_left hstep1 h1t.le
    have h1t_1p : (1 + t) * (1 - p) = 1 := by rw [h1p]; field_simp [h1t.ne']
    have h1t_p : (1 + t) * p = t := by dsimp only [p]; field_simp [h1t.ne']
    have hfinal_t : condEntropy ρ₁ - condEntropy σ₁ ≤
        2 * t * Real.logb 2 (Fintype.card ι) + (1 + t) * binaryEntropy (t / (1 + t)) := by
      have ha1 : (1 + t) * ((1 - p) * (condEntropy ρ₁ - condEntropy σ₁)) =
          condEntropy ρ₁ - condEntropy σ₁ := by
        rw [← mul_assoc, h1t_1p, one_mul]
      have ha2 : (1 + t) * (p * (2 * Real.logb 2 (Fintype.card ι)) + binaryEntropy p) =
          2 * t * Real.logb 2 (Fintype.card ι) + (1 + t) * binaryEntropy (t / (1 + t)) := by
        rw [mul_add, ← mul_assoc, h1t_p]
        dsimp only [p]; ring
      linarith
    have hmono1 : 2 * t * Real.logb 2 (Fintype.card ι) ≤
        2 * ε * Real.logb 2 (Fintype.card ι) := by nlinarith
    have hmono2 := g_winter_mono ht0 hdist₁
    linarith

/-! ### Computational/Hadamard basis measurements, tripartite traces, and Theorem 1 (`thm:CIT`) -/

/-- Computational-basis measurement projector `|b⟩⟨b|` on a qubit. -/
@[expose] noncomputable def compBasisProj (b : Bool) : Matrix Bool Bool ℂ :=
  Matrix.single b b 1

/-- Hadamard-basis measurement projector `H |b⟩⟨b| H` on a qubit. -/
@[expose] noncomputable def hadBasisProj (b : Bool) : Matrix Bool Bool ℂ :=
  Cslib.Quantum.Gate.hadamardMatrix * compBasisProj b * Cslib.Quantum.Gate.hadamardMatrixᴴ

/-- Post-measurement state after measuring the first (qubit) register in the computational basis. -/
@[expose] noncomputable def measureCompBasis (ρ : Matrix (Bool × κ) (Bool × κ) ℂ) :
    Matrix (Bool × κ) (Bool × κ) ℂ :=
  ∑ b : Bool, (compBasisProj b ⊗ₖ (1 : Matrix κ κ ℂ)) * ρ *
    (compBasisProj b ⊗ₖ (1 : Matrix κ κ ℂ))ᴴ

/-- Post-measurement state after measuring the first (qubit) register in the Hadamard basis. -/
@[expose] noncomputable def measureHadBasis (ρ : Matrix (Bool × κ) (Bool × κ) ℂ) :
    Matrix (Bool × κ) (Bool × κ) ℂ :=
  ∑ b : Bool, (hadBasisProj b ⊗ₖ (1 : Matrix κ κ ℂ)) * ρ *
    (hadBasisProj b ⊗ₖ (1 : Matrix κ κ ℂ))ᴴ

/-- Entrywise formula for `measureCompBasis`: zeroes off-diagonal qubit blocks. -/
theorem measureCompBasis_apply (ρ : Matrix (Bool × κ) (Bool × κ) ℂ) (p₁ p₂ : Bool × κ) :
    measureCompBasis ρ p₁ p₂ = if p₁.1 = p₂.1 then ρ p₁ p₂ else 0 := by
  rcases p₁ with ⟨b₁, k₁⟩
  rcases p₂ with ⟨b₂, k₂⟩
  unfold measureCompBasis compBasisProj
  rw [Matrix.sum_apply, Fintype.sum_bool]
  have hterm (b : Bool) :
      ((Matrix.single b b (1 : ℂ) ⊗ₖ (1 : Matrix κ κ ℂ)) * ρ *
        (Matrix.single b b (1 : ℂ) ⊗ₖ (1 : Matrix κ κ ℂ))ᴴ) (b₁, k₁) (b₂, k₂) =
      if b₁ = b ∧ b₂ = b then ρ (b₁, k₁) (b₂, k₂) else 0 := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, conjTranspose_apply, kroneckerMap_apply,
      Matrix.single_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single b]
    · rw [Finset.sum_eq_single k₂]
      · simp only [ite_true, mul_one, mul_ite, mul_zero, apply_ite star, star_one, star_zero]
        rw [Finset.sum_eq_single b]
        · rw [Finset.sum_eq_single k₁]
          · cases b <;> cases b₁ <;> cases b₂ <;> simp
          · intro k _ hk; simp [Ne.symm hk]
          · intro h; exact absurd (Finset.mem_univ k₁) h
        · intro a _ ha; simp [Ne.symm ha]
        · intro h; exact absurd (Finset.mem_univ b) h
      · intro k _ hk; simp [Ne.symm hk]
      · intro h; exact absurd (Finset.mem_univ k₂) h
    · intro a _ ha; simp [Ne.symm ha]
    · intro h; exact absurd (Finset.mem_univ b) h
  rw [hterm true, hterm false]
  cases b₁ <;> cases b₂ <;> simp

/-- Entrywise formula for `measureHadBasis`. -/
theorem measureHadBasis_apply (ρ : Matrix (Bool × κ) (Bool × κ) ℂ) (p₁ p₂ : Bool × κ) :
    measureHadBasis ρ p₁ p₂ =
      ∑ b : Bool, ∑ a₁ : Bool, ∑ a₂ : Bool,
        hadBasisProj b p₁.1 a₁ * ρ (a₁, p₁.2) (a₂, p₂.2) * star (hadBasisProj b p₂.1 a₂) := by
  rcases p₁ with ⟨b₁, k₁⟩
  rcases p₂ with ⟨b₂, k₂⟩
  unfold measureHadBasis
  rw [Matrix.sum_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, conjTranspose_apply, kroneckerMap_apply,
    Matrix.one_apply]
  have h1 : ∑ a₂ : Bool, ∑ j : κ,
      (∑ a₁ : Bool, ∑ i : κ,
        (hadBasisProj b b₁ a₁ * if k₁ = i then 1 else 0) * ρ (a₁, i) (a₂, j)) *
        star (hadBasisProj b b₂ a₂ * if k₂ = j then 1 else 0) =
      ∑ a₂ : Bool, (∑ a₁ : Bool, hadBasisProj b b₁ a₁ * ρ (a₁, k₁) (a₂, k₂)) *
        star (hadBasisProj b b₂ a₂) := by
    refine Finset.sum_congr rfl fun a₂ _ => ?_
    rw [Finset.sum_eq_single k₂]
    · simp only [ite_true, mul_one]
      congr 1
      refine Finset.sum_congr rfl fun a₁ _ => ?_
      rw [Finset.sum_eq_single k₁]
      · simp
      · intro i _ hi; simp [Ne.symm hi]
      · intro h; exact absurd (Finset.mem_univ k₁) h
    · intro j _ hj; simp [Ne.symm hj]
    · intro h; exact absurd (Finset.mem_univ k₂) h
  rw [h1]
  simp_rw [Finset.sum_mul]
  exact Finset.sum_comm

private theorem compBasisProj_conjTranspose_mul_self (b : Bool) :
    (compBasisProj b)ᴴ * compBasisProj b = compBasisProj b := by
  ext x y
  simp only [compBasisProj, Matrix.mul_apply, conjTranspose_apply, Matrix.single_apply,
    Fintype.sum_bool]
  cases b <;> cases x <;> cases y <;> simp

private theorem compBasisProj_sum : compBasisProj false + compBasisProj true = 1 := by
  ext x y
  cases x <;> cases y <;> simp [compBasisProj]

/-- `compBasisProj b` equals the single-entry matrix `|b⟩⟨b|`. -/
theorem compBasisProj_eq_single (b : Bool) : compBasisProj b = Matrix.single b b 1 := rfl

/-- Entrywise evaluation of `compBasisProj b`. -/
theorem compBasisProj_apply (b x y : Bool) :
    compBasisProj b x y = if b = x ∧ b = y then 1 else 0 := by
  simp [compBasisProj, Matrix.single_apply]

/-- Characterization of `hadBasisProj b` as `H |b⟩⟨b| Hᴴ`. -/
theorem hadBasisProj_eq (b : Bool) :
    hadBasisProj b = Cslib.Quantum.Gate.hadamardMatrix * compBasisProj b *
      Cslib.Quantum.Gate.hadamardMatrixᴴ := rfl

/-- Sum representation of `measureCompBasis`. -/
theorem measureCompBasis_eq_sum (ρ : Matrix (Bool × κ) (Bool × κ) ℂ) :
    measureCompBasis ρ =
      ∑ b : Bool, (compBasisProj b ⊗ₖ (1 : Matrix κ κ ℂ)) * ρ *
        (compBasisProj b ⊗ₖ (1 : Matrix κ κ ℂ))ᴴ := rfl

/-- Sum representation of `measureHadBasis`. -/
theorem measureHadBasis_eq_sum (ρ : Matrix (Bool × κ) (Bool × κ) ℂ) :
    measureHadBasis ρ =
      ∑ b : Bool, (hadBasisProj b ⊗ₖ (1 : Matrix κ κ ℂ)) * ρ *
        (hadBasisProj b ⊗ₖ (1 : Matrix κ κ ℂ))ᴴ := rfl

/-- Computational-basis measurement channel on the first qubit register of `Bool × α`. -/
noncomputable def measureCompChannel (α : Type*) [Fintype α] [DecidableEq α] :
    QuantumChannel (Bool × α) (Bool × α) where
  numKraus := 2
  kraus := fun j => compBasisProj (j.1 == 1) ⊗ₖ (1 : Matrix α α ℂ)
  tracePreserving := by
    rw [Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, beq_self_eq_true,
      show (0 == 1) = false from rfl, conjTranspose_kronecker, conjTranspose_one,
      ← mul_kronecker_mul, Matrix.one_mul, compBasisProj_conjTranspose_mul_self,
      ← add_kronecker, compBasisProj_sum, one_kronecker_one]

private theorem hadBasisProj_conjTranspose_mul_self (b : Bool) :
    (hadBasisProj b)ᴴ * hadBasisProj b = hadBasisProj b := by
  have hH_mem := Cslib.Quantum.Gate.hadamardMatrix_mem_unitaryGroup
  have hHH' : Cslib.Quantum.Gate.hadamardMatrixᴴ * Cslib.Quantum.Gate.hadamardMatrix = 1 :=
    (mem_unitaryGroup_iff').mp hH_mem
  have hsing_h : (compBasisProj b)ᴴ = compBasisProj b := by
    ext x y; cases b <;> cases x <;> cases y <;> simp [compBasisProj]
  have hsing_sq : compBasisProj b * compBasisProj b = compBasisProj b := by
    simpa only [hsing_h] using compBasisProj_conjTranspose_mul_self b
  unfold hadBasisProj
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hsing_h]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Cslib.Quantum.Gate.hadamardMatrixᴴ Cslib.Quantum.Gate.hadamardMatrix,
    hHH', Matrix.one_mul, ← Matrix.mul_assoc (compBasisProj b), hsing_sq]

private theorem hadBasisProj_sum : hadBasisProj false + hadBasisProj true = 1 := by
  have hHH : Cslib.Quantum.Gate.hadamardMatrix * Cslib.Quantum.Gate.hadamardMatrixᴴ = 1 :=
    (mem_unitaryGroup_iff).mp Cslib.Quantum.Gate.hadamardMatrix_mem_unitaryGroup
  unfold hadBasisProj
  rw [← Matrix.add_mul, ← Matrix.mul_add, compBasisProj_sum, Matrix.mul_one, hHH]

/-- Hadamard-basis measurement channel on the first qubit register of `Bool × α`. -/
noncomputable def measureHadChannel (α : Type*) [Fintype α] [DecidableEq α] :
    QuantumChannel (Bool × α) (Bool × α) where
  numKraus := 2
  kraus := fun j => hadBasisProj (j.1 == 1) ⊗ₖ (1 : Matrix α α ℂ)
  tracePreserving := by
    rw [Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, beq_self_eq_true,
      show (0 == 1) = false from rfl, conjTranspose_kronecker, conjTranspose_one,
      ← mul_kronecker_mul, Matrix.one_mul, hadBasisProj_conjTranspose_mul_self,
      ← add_kronecker, hadBasisProj_sum, one_kronecker_one]

/-- `measureCompChannel.apply` coincides with `measureCompBasis`. -/
theorem measureCompChannel_apply (ρ : Matrix (Bool × κ) (Bool × κ) ℂ) :
    (measureCompChannel κ).apply ρ = measureCompBasis ρ := by
  rw [QuantumChannel.apply_eq_sum]
  unfold measureCompChannel measureCompBasis
  rw [Fin.sum_univ_two, Fintype.sum_bool, add_comm]
  rfl

/-- `measureHadChannel.apply` coincides with `measureHadBasis`. -/
theorem measureHadChannel_apply (ρ : Matrix (Bool × κ) (Bool × κ) ℂ) :
    (measureHadChannel κ).apply ρ = measureHadBasis ρ := by
  rw [QuantumChannel.apply_eq_sum]
  unfold measureHadChannel measureHadBasis
  rw [Fin.sum_univ_two, Fintype.sum_bool, add_comm]
  rfl

/-- Measuring the first qubit in the computational basis preserves density matrices. -/
theorem isDensityMatrix_measureCompBasis {ρ : Matrix (Bool × κ) (Bool × κ) ℂ}
    (hρ : IsDensityMatrix ρ) : IsDensityMatrix (measureCompBasis ρ) := by
  rw [← measureCompChannel_apply]
  exact (measureCompChannel κ).isDensityMatrix_apply hρ

/-- Measuring the first qubit in the Hadamard basis preserves density matrices. -/
theorem isDensityMatrix_measureHadBasis {ρ : Matrix (Bool × κ) (Bool × κ) ℂ}
    (hρ : IsDensityMatrix ρ) : IsDensityMatrix (measureHadBasis ρ) := by
  rw [← measureHadChannel_apply]
  exact (measureHadChannel κ).isDensityMatrix_apply hρ

/-- Measuring the first qubit in the computational basis does not alter the `κ` marginal. -/
theorem partialTraceLeft_measureCompBasis (ρ : Matrix (Bool × κ) (Bool × κ) ℂ) :
    partialTraceLeft (measureCompBasis ρ) = partialTraceLeft ρ :=
  partialTraceLeft_measure ρ

/-- Measuring the first qubit in the Hadamard basis does not alter the `κ` marginal. -/
theorem partialTraceLeft_measureHadBasis (ρ : Matrix (Bool × κ) (Bool × κ) ℂ) :
    partialTraceLeft (measureHadBasis ρ) = partialTraceLeft ρ := by
  have hsum : ∑ b : Bool, (hadBasisProj b)ᴴ * hadBasisProj b = 1 := by
    rw [Fintype.sum_bool, hadBasisProj_conjTranspose_mul_self, hadBasisProj_conjTranspose_mul_self,
      add_comm, hadBasisProj_sum]
  exact partialTraceLeft_kraus Finset.univ hadBasisProj hsum ρ

/-- Pinching identity: `D(τ ‖ M_Z(τ)) = ln(2) · (S(M_Z(τ)) - S(τ))` for `τ` on `Bool × κ`. -/
private theorem relativeEntropy_measureCompBasis {τ : Matrix (Bool × κ) (Bool × κ) ℂ}
    (hτ : IsDensityMatrix τ) :
    relativeEntropy τ (measureCompBasis τ) =
      ((Real.log 2 * (vonNeumannEntropy (measureCompBasis τ) - vonNeumannEntropy τ) : ℝ) :
        WithTop ℝ) := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  let P (b : Bool) : Matrix (Bool × κ) (Bool × κ) ℂ :=
    compBasisProj b ⊗ₖ (1 : Matrix κ κ ℂ)
  have hP_herm (b : Bool) : (P b)ᴴ = P b := by
    ext ⟨x₁, k₁⟩ ⟨x₂, k₂⟩
    simp only [P, conjTranspose_apply, kroneckerMap_apply, compBasisProj, Matrix.single_apply,
      Matrix.one_apply]
    cases b <;> cases x₁ <;> cases x₂ <;> by_cases hk : k₁ = k₂ <;> simp [hk, eq_comm]
  have hP_sq (b : Bool) : P b * P b = P b := by
    dsimp only [P]
    rw [← mul_kronecker_mul, Matrix.one_mul]
    congr 1
    have hsing_h : (compBasisProj b)ᴴ = compBasisProj b := by
      ext x y; cases b <;> cases x <;> cases y <;> simp [compBasisProj]
    simpa only [hsing_h] using compBasisProj_conjTranspose_mul_self b
  have hP_orth {a b : Bool} (hab : a ≠ b) : P a * P b = 0 := by
    dsimp only [P]
    rw [← mul_kronecker_mul, Matrix.one_mul]
    have h0 : compBasisProj a * compBasisProj b = 0 := by
      ext u v
      simp only [compBasisProj, Matrix.mul_apply, Fintype.sum_bool, Matrix.single_apply,
        Matrix.zero_apply]
      cases a <;> cases b <;> cases u <;> cases v <;> simp_all
    rw [h0, zero_kronecker]
  have hP_sum : ∑ b : Bool, P b = 1 := by
    rw [Fintype.sum_bool, add_comm]
    dsimp only [P]
    rw [← add_kronecker, compBasisProj_sum, one_kronecker_one]
  have hsupp : SupportLE τ (measureCompBasis τ) := by
    intro v hv
    have h0 : star v ⬝ᵥ (measureCompBasis τ *ᵥ v) = 0 := by rw [hv, dotProduct_zero]
    have hsplit : star v ⬝ᵥ (measureCompBasis τ *ᵥ v) =
        ∑ b : Bool, star (P b *ᵥ v) ⬝ᵥ (τ *ᵥ (P b *ᵥ v)) := by
      unfold measureCompBasis
      rw [Matrix.sum_mulVec, dotProduct_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      calc
        star v ⬝ᵥ ((P b * τ * (P b)ᴴ) *ᵥ v)
            = (star v ᵥ* (P b)ᴴ) ⬝ᵥ (τ *ᵥ (P b *ᵥ v)) := by
              rw [hP_herm b, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec]
        _ = star (P b *ᵥ v) ⬝ᵥ (τ *ᵥ (P b *ᵥ v)) := by
              rw [← star_mulVec]
    rw [hsplit] at h0
    have hre0 : ∑ b : Bool, (star (P b *ᵥ v) ⬝ᵥ (τ *ᵥ (P b *ᵥ v))).re = 0 := by
      simpa only [Complex.re_sum, Complex.zero_re] using congrArg Complex.re h0
    have heach (b : Bool) : τ *ᵥ (P b *ᵥ v) = 0 := by
      apply hτ.posSemidef.dotProduct_mulVec_zero_iff.mp
      have hge := hτ.posSemidef.dotProduct_mulVec_nonneg (P b *ᵥ v)
      have hre : (star (P b *ᵥ v) ⬝ᵥ (τ *ᵥ (P b *ᵥ v))).re = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun c _ =>
          (Complex.nonneg_iff.mp (hτ.posSemidef.dotProduct_mulVec_nonneg (P c *ᵥ v))).1).mp
          hre0 b (Finset.mem_univ b)
      exact Complex.ext hre (Complex.nonneg_iff.mp hge).2.symm
    have hmul_sum : τ *ᵥ (∑ b : Bool, P b *ᵥ v) = ∑ b : Bool, τ *ᵥ (P b *ᵥ v) := by
      ext q
      simp only [mulVec, dotProduct, Finset.sum_apply, Finset.mul_sum]
      exact Finset.sum_comm
    calc
      τ *ᵥ v = τ *ᵥ ((1 : Matrix (Bool × κ) (Bool × κ) ℂ) *ᵥ v) := by rw [one_mulVec]
      _ = τ *ᵥ ((∑ b : Bool, P b) *ᵥ v) := by rw [hP_sum]
      _ = ∑ b : Bool, τ *ᵥ (P b *ᵥ v) := by rw [Matrix.sum_mulVec, hmul_sum]
      _ = 0 := Finset.sum_eq_zero fun b _ => heach b
  rw [relativeEntropy_of_supportLE hsupp]
  congr 1
  have hcomm_M (b : Bool) : P b * measureCompBasis τ = measureCompBasis τ * P b := by
    unfold measureCompBasis
    simp_rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    change P b * (P c * τ * (P c)ᴴ) = P c * τ * (P c)ᴴ * P b
    rw [hP_herm c]
    by_cases hbc : b = c
    · subst hbc
      calc
        P b * (P b * τ * P b) = (P b * P b) * τ * P b := by simp only [Matrix.mul_assoc]
        _ = P b * τ * P b := by rw [hP_sq b]
        _ = P b * τ * (P b * P b) := by rw [hP_sq b]
        _ = P b * τ * P b * P b := by simp only [Matrix.mul_assoc]
    · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hP_orth hbc, Matrix.zero_mul,
        Matrix.zero_mul, Matrix.mul_assoc (P c * τ), hP_orth (Ne.symm hbc), Matrix.mul_zero]
  have hcomm_cfc (b : Bool) :
      P b * cfc Real.log (measureCompBasis τ) = cfc Real.log (measureCompBasis τ) * P b := by
    classical
    let M := measureCompBasis τ
    have hM_herm : M.IsHermitian := (isDensityMatrix_measureCompBasis hτ).posSemidef.isHermitian
    let T := M.finite_real_spectrum.toFinset
    let Q := Lagrange.interpolate T id Real.log
    have hQ : cfc Real.log M = Polynomial.aeval M Q := by
      rw [← cfc_polynomial Q M hM_herm.isSelfAdjoint]
      refine cfc_congr fun r hr => ?_
      exact (Lagrange.eval_interpolate_at_node Real.log (Set.injOn_id _)
        (M.finite_real_spectrum.mem_toFinset.mpr hr)).symm
    rw [hQ]
    induction Q using Polynomial.induction_on' with
    | add p q ihp ihq => rw [map_add, Matrix.mul_add, Matrix.add_mul, ihp, ihq]
    | monomial n r =>
      rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul,
        Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul]
      congr 1
      induction n with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, hcomm_M b, ← Matrix.mul_assoc]
  have htr_eq : (τ * cfc Real.log (measureCompBasis τ)).trace =
      (measureCompBasis τ * cfc Real.log (measureCompBasis τ)).trace := by
    let L := cfc Real.log (measureCompBasis τ)
    calc
      (τ * L).trace = (τ * (1 * L)).trace := by rw [Matrix.one_mul]
      _ = (τ * ((∑ b : Bool, P b) * L)).trace := by rw [hP_sum]
      _ = ∑ b : Bool, (τ * (P b * L)).trace := by
            rw [Matrix.sum_mul, Matrix.mul_sum, trace_sum]
      _ = ∑ b : Bool, (P b * τ * (P b)ᴴ * L).trace := by
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [hP_herm b]
            calc
              (τ * (P b * L)).trace = (τ * (P b * P b * L)).trace := by rw [hP_sq b]
              _ = (τ * P b * (L * P b)).trace := by
                rw [Matrix.mul_assoc (P b) (P b) L, hcomm_cfc b, ← Matrix.mul_assoc]
              _ = (P b * τ * P b * L).trace := by
                rw [← Matrix.mul_assoc (τ * P b) L (P b), trace_mul_comm _ (P b),
                  ← Matrix.mul_assoc, ← Matrix.mul_assoc]
      _ = (measureCompBasis τ * L).trace := by
            rw [← trace_sum, ← Matrix.sum_mul]; rfl
  unfold relativeEntropyReal vonNeumannEntropy
  rw [mul_sub, trace_sub, Complex.sub_re, htr_eq]
  field_simp [hlog2]
  ring

/-- Measuring in the Hadamard basis after the computational basis depolarizes the qubit register
to `(1/2) I ⊗ tr_R(τ)`. -/
private theorem measureHadBasis_measureCompBasis (τ : Matrix (Bool × κ) (Bool × κ) ℂ) :
    measureHadBasis (measureCompBasis τ) =
      (2⁻¹ : ℝ) • ((1 : Matrix Bool Bool ℂ) ⊗ₖ partialTraceLeft τ) := by
  have hH_star : Cslib.Quantum.Gate.hadamardMatrixᴴ = Cslib.Quantum.Gate.hadamardMatrix := by
    simpa only [star_eq_conjTranspose] using Cslib.Quantum.Gate.star_hadamardMatrix
  have hH_apply (a b : Bool) :
      Cslib.Quantum.Gate.hadamardMatrix a b =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (if a && b then -1 else 1) := by
    have hm := Cslib.Quantum.Gate.hadamardMatrix_mulVec (Pi.single b 1) a
    have h1 : (Cslib.Quantum.Gate.hadamardMatrix *ᵥ Pi.single b 1) a =
        Cslib.Quantum.Gate.hadamardMatrix a b := by
      simp [mulVec, dotProduct, Pi.single_apply]
    rw [h1] at hm
    cases a <;> cases b <;> simp at hm ⊢ <;> linear_combination hm
  have hhad_apply (b a c : Bool) :
      hadBasisProj b a c = ((2⁻¹ : ℝ) : ℂ) * ((if a && b then -1 else 1) *
        (if b && c then -1 else 1)) := by
    unfold hadBasisProj compBasisProj
    rw [hH_star, Matrix.mul_apply, Fintype.sum_bool]
    simp only [Matrix.mul_apply, Fintype.sum_bool, Matrix.single_apply, hH_apply]
    have hs2 : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = (2 : ℂ)⁻¹ := by
      rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
      push_cast; rfl
    cases b <;> cases a <;> cases c <;> simp [← sq, hs2]
  have h2x2 (a c z : Bool) :
      ∑ b : Bool, hadBasisProj b a z * star (hadBasisProj b c z) =
        if a = c then ((2⁻¹ : ℝ) : ℂ) else 0 := by
    rw [Fintype.sum_bool]
    simp only [hhad_apply, star_mul', Complex.star_def, Complex.conj_ofReal]
    cases a <;> cases c <;> cases z <;> simp <;> ring
  rw [← ofReal_smul_eq_real_smul]
  ext ⟨a, k₁⟩ ⟨c, k₂⟩
  rw [measureHadBasis_apply]
  simp_rw [measureCompBasis_apply]
  have hcollapse :
      ∑ b : Bool, ∑ a₁ : Bool, ∑ a₂ : Bool,
        hadBasisProj b a a₁ * (if a₁ = a₂ then τ (a₁, k₁) (a₂, k₂) else 0) *
          star (hadBasisProj b c a₂) =
      ∑ z : Bool, (∑ b : Bool, hadBasisProj b a z * star (hadBasisProj b c z)) *
        τ (z, k₁) (z, k₂) := by
    have h1 (b : Bool) :
        ∑ a₁ : Bool, ∑ a₂ : Bool,
          hadBasisProj b a a₁ * (if a₁ = a₂ then τ (a₁, k₁) (a₂, k₂) else 0) *
            star (hadBasisProj b c a₂) =
        ∑ z : Bool, hadBasisProj b a z * star (hadBasisProj b c z) * τ (z, k₁) (z, k₂) := by
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.sum_eq_single z]
      · simp; ring
      · intro a₂ _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ z) h
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => by rw [Finset.sum_mul]
  rw [hcollapse]
  simp_rw [h2x2]
  simp only [Matrix.smul_apply, kroneckerMap_apply, Matrix.one_apply, partialTraceLeft_apply,
    smul_eq_mul]
  by_cases hac : a = c
  · subst hac; simp; ring
  · simp [hac]

/-- Trace out the third factor `C` of a tripartite matrix on `A × (B × C)`. -/
noncomputable def traceOutThird {A B C : Type*} [Fintype C]
    (ρ : Matrix (A × (B × C)) (A × (B × C)) ℂ) : Matrix (A × B) (A × B) ℂ :=
  Matrix.of fun p₁ p₂ => ∑ c : C, ρ (p₁.1, (p₁.2, c)) (p₂.1, (p₂.2, c))

/-- Trace out the second factor `B` of a tripartite matrix on `A × (B × C)`. -/
noncomputable def traceOutSecond {A B C : Type*} [Fintype B]
    (ρ : Matrix (A × (B × C)) (A × (B × C)) ℂ) : Matrix (A × C) (A × C) ℂ :=
  Matrix.of fun p₁ p₂ => ∑ b : B, ρ (p₁.1, (b, p₁.2)) (p₂.1, (b, p₂.2))

/-- Entrywise formula for `traceOutThird`. -/
theorem traceOutThird_apply {A B C : Type*} [Fintype C]
    (ρ : Matrix (A × (B × C)) (A × (B × C)) ℂ) (p₁ p₂ : A × B) :
    traceOutThird ρ p₁ p₂ = ∑ c : C, ρ (p₁.1, (p₁.2, c)) (p₂.1, (p₂.2, c)) := by
  simp [traceOutThird]

/-- Entrywise formula for `traceOutSecond`. -/
theorem traceOutSecond_apply {A B C : Type*} [Fintype B]
    (ρ : Matrix (A × (B × C)) (A × (B × C)) ℂ) (p₁ p₂ : A × C) :
    traceOutSecond ρ p₁ p₂ = ∑ b : B, ρ (p₁.1, (b, p₁.2)) (p₂.1, (b, p₂.2)) := by
  simp [traceOutSecond]

/-- `traceOutThird` equals `partialTraceRight` after reassociating `A × (B × C) ≃ (A × B) × C`. -/
theorem traceOutThird_eq_partialTraceRight {A B C : Type*} [Fintype C]
    (ρ : Matrix (A × (B × C)) (A × (B × C)) ℂ) :
    traceOutThird ρ =
      partialTraceRight (reindex (Equiv.prodAssoc A B C).symm (Equiv.prodAssoc A B C).symm ρ) := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp [traceOutThird_apply, partialTraceRight_apply]

/-- `traceOutSecond` equals `partialTraceRight` after reindexing `A × (B × C) ≃ (A × C) × B`. -/
theorem traceOutSecond_eq_partialTraceRight {A B C : Type*} [Fintype B]
    (ρ : Matrix (A × (B × C)) (A × (B × C)) ℂ) :
    let e : (A × C) × B ≃ A × (B × C) :=
      (Equiv.prodAssoc A C B).trans ((Equiv.refl A).prodCongr (Equiv.prodComm C B))
    traceOutSecond ρ = partialTraceRight (reindex e.symm e.symm ρ) := by
  ext ⟨a₁, c₁⟩ ⟨a₂, c₂⟩
  simp [traceOutSecond_apply, partialTraceRight_apply]

/-- `traceOutThird` preserves density matrices. -/
theorem isDensityMatrix_traceOutThird {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    {ρ : Matrix (A × (B × C)) (A × (B × C)) ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (traceOutThird ρ) := by
  rw [traceOutThird_eq_partialTraceRight]
  have hre : IsDensityMatrix (reindex (Equiv.prodAssoc A B C).symm
      (Equiv.prodAssoc A B C).symm ρ) := by
    refine ⟨hρ.posSemidef.submatrix _, ?_⟩
    have htr : (reindex (Equiv.prodAssoc A B C).symm (Equiv.prodAssoc A B C).symm ρ).trace =
        ρ.trace := by
      simpa only [trace, diag_apply, reindex_apply, submatrix_apply, Equiv.symm_symm] using
        (Equiv.prodAssoc A B C).sum_comp (fun x => ρ x x)
    rw [htr, hρ.trace_eq_one]
  exact hre.partialTraceRight

/-- `traceOutSecond` preserves density matrices. -/
theorem isDensityMatrix_traceOutSecond {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    {ρ : Matrix (A × (B × C)) (A × (B × C)) ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (traceOutSecond ρ) := by
  rw [traceOutSecond_eq_partialTraceRight]
  let e : (A × C) × B ≃ A × (B × C) :=
    (Equiv.prodAssoc A C B).trans ((Equiv.refl A).prodCongr (Equiv.prodComm C B))
  have hre : IsDensityMatrix (reindex e.symm e.symm ρ) := by
    refine ⟨hρ.posSemidef.submatrix _, ?_⟩
    have htr : (reindex e.symm e.symm ρ).trace = ρ.trace := by
      simpa only [trace, diag_apply, reindex_apply, submatrix_apply, Equiv.symm_symm] using
        e.sum_comp (fun x => ρ x x)
    rw [htr, hρ.trace_eq_one]
  exact hre.partialTraceRight

/-- `traceOutThird` commutes with `measureCompBasis` on the first qubit register. -/
theorem traceOutThird_measureCompBasis {E F : Type*} [Fintype E] [DecidableEq E]
    [Fintype F] [DecidableEq F] (ρ : Matrix (Bool × (E × F)) (Bool × (E × F)) ℂ) :
    traceOutThird (measureCompBasis ρ) = measureCompBasis (traceOutThird ρ) := by
  ext ⟨b₁, e₁⟩ ⟨b₂, e₂⟩
  simp only [traceOutThird_apply, measureCompBasis_apply]
  by_cases hb : b₁ = b₂ <;> simp [hb]

/-- `traceOutSecond` commutes with `measureHadBasis` on the first qubit register. -/
theorem traceOutSecond_measureHadBasis {E F : Type*} [Fintype E] [DecidableEq E]
    [Fintype F] [DecidableEq F] (ρ : Matrix (Bool × (E × F)) (Bool × (E × F)) ℂ) :
    traceOutSecond (measureHadBasis ρ) = measureHadBasis (traceOutSecond ρ) := by
  ext ⟨b₁, f₁⟩ ⟨b₂, f₂⟩
  simp only [traceOutSecond_apply, measureHadBasis_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a₁ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a₂ _ => ?_
  simp only [Finset.mul_sum, Finset.sum_mul]

/-- `traceOutThird` contracts trace distance. -/
theorem traceDistance_traceOutThird_le {A B C : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
    (ρ σ : Matrix (A × (B × C)) (A × (B × C)) ℂ) :
    traceDistance (traceOutThird ρ) (traceOutThird σ) ≤ traceDistance ρ σ := by
  rw [traceOutThird_eq_partialTraceRight, traceOutThird_eq_partialTraceRight]
  refine (traceDistance_partialTraceRight_le _ _).trans_eq ?_
  let e := (Equiv.prodAssoc A B C).symm
  let U : Matrix ((A × B) × C) (A × (B × C)) ℂ := (1 : Matrix _ _ ℂ).submatrix (Equiv.refl _) e
  have hU : Uᴴ * U = 1 := by
    ext x y; simp [U, Matrix.mul_apply, Matrix.one_apply]
  have hconj (M : Matrix (A × (B × C)) (A × (B × C)) ℂ) :
      reindex e e M = densityConj U M := by
    rw [densityConj_apply]
    ext p₁ p₂
    simp only [U, Matrix.mul_apply, conjTranspose_apply, submatrix_apply, Equiv.refl_apply,
      Matrix.one_apply, reindex_apply]
    rw [Finset.sum_eq_single (e.symm p₂)]
    · simp only [Equiv.apply_symm_apply, ite_true, star_one, mul_one]
      rw [Finset.sum_eq_single (e.symm p₁)]
      · simp
      · intro i _ hi
        have : p₁ ≠ e i := fun h => hi (by simp [h])
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro j _ hj
      have : p₂ ≠ e j := fun h => hj (by simp [h])
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hconj ρ, hconj σ, traceDistance_densityConj hU]

/-- `traceOutSecond` contracts trace distance. -/
theorem traceDistance_traceOutSecond_le {A B C : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
    (ρ σ : Matrix (A × (B × C)) (A × (B × C)) ℂ) :
    traceDistance (traceOutSecond ρ) (traceOutSecond σ) ≤ traceDistance ρ σ := by
  rw [traceOutSecond_eq_partialTraceRight, traceOutSecond_eq_partialTraceRight]
  refine (traceDistance_partialTraceRight_le _ _).trans_eq ?_
  let e : A × (B × C) ≃ (A × C) × B :=
    ((Equiv.prodAssoc A C B).trans ((Equiv.refl A).prodCongr (Equiv.prodComm C B))).symm
  let U : Matrix ((A × C) × B) (A × (B × C)) ℂ := (1 : Matrix _ _ ℂ).submatrix (Equiv.refl _) e
  have hU : Uᴴ * U = 1 := by
    ext x y; simp [U, Matrix.mul_apply, Matrix.one_apply]
  have hconj (M : Matrix (A × (B × C)) (A × (B × C)) ℂ) :
      reindex e e M = densityConj U M := by
    rw [densityConj_apply]
    ext p₁ p₂
    simp only [U, Matrix.mul_apply, conjTranspose_apply, submatrix_apply, Equiv.refl_apply,
      Matrix.one_apply, reindex_apply]
    rw [Finset.sum_eq_single (e.symm p₂)]
    · simp only [Equiv.apply_symm_apply, ite_true, star_one, mul_one]
      rw [Finset.sum_eq_single (e.symm p₁)]
      · simp
      · intro i _ hi
        have : p₁ ≠ e i := fun h => hi (by simp [h])
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro j _ hj
      have : p₂ ≠ e j := fun h => hj (by simp [h])
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hconj ρ, hconj σ, traceDistance_densityConj hU]

/-- **Theorem 1 (`thm:CIT`, Renes–Boileau 2009 — Complementary Information Trade-off)**:
For any tripartite pure state `|ψ⟩_{REF}` with single-qubit `R`, let `ρ_{ZEF}` be obtained by
measuring `R` in the computational basis and `σ_{ZEF}` by measuring `R` in the Hadamard basis.
Then `H(Z|E)_ρ + H(Z|F)_σ ≥ 1`. -/
theorem complementary_information_tradeoff
    {E F : Type*} [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]
    {ψ : EuclideanSpace ℂ (Bool × (E × F))} (hψ : ‖ψ‖ = 1) :
    condEntropy (traceOutThird (measureCompBasis (pureState ψ))) +
      condEntropy (traceOutSecond (measureHadBasis (pureState ψ))) ≥ 1 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let ρZE := traceOutThird (measureCompBasis (pureState ψ))
  let τ : Matrix (Bool × F) (Bool × F) ℂ := traceOutSecond (pureState ψ)
  have hτ : IsDensityMatrix τ := isDensityMatrix_traceOutSecond (isDensityMatrix_pureState hψ)
  have hσZF_eq : traceOutSecond (measureHadBasis (pureState ψ)) = measureHadBasis τ :=
    traceOutSecond_measureHadBasis (pureState ψ)
  let Φ : EuclideanSpace ℂ ((Bool × E) × (Bool × F)) :=
    WithLp.toLp 2 fun p => if p.1.1 = p.2.1 then ψ.ofLp (p.1.1, (p.1.2, p.2.2)) else 0
  have hΦ_left : partialTraceRight (pureState Φ) = ρZE := by
    ext ⟨b₁, e₁⟩ ⟨b₂, e₂⟩
    simp only [partialTraceRight_apply, pureState_apply, Φ, Fintype.sum_prod_type, ρZE,
      traceOutThird_measureCompBasis, measureCompBasis_apply, traceOutThird_apply]
    by_cases hb : b₁ = b₂
    · subst hb
      rw [Finset.sum_eq_single b₁]
      · simp
      · intro b _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ b₁) h
    · simp only [hb, ite_false]
      refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun f _ => ?_
      by_cases h1 : b₁ = b
      · subst h1; simp [Ne.symm hb]
      · simp [h1]
  have hΦ_right : partialTraceLeft (pureState Φ) = measureCompBasis τ := by
    ext ⟨b₁, f₁⟩ ⟨b₂, f₂⟩
    simp only [partialTraceLeft_apply, pureState_apply, Φ, Fintype.sum_prod_type, τ,
      measureCompBasis_apply, traceOutSecond_apply]
    by_cases hb : b₁ = b₂
    · subst hb
      rw [Finset.sum_eq_single b₁]
      · simp
      · intro b _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ b₁) h
    · simp only [hb, ite_false]
      refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun e _ => ?_
      by_cases h1 : b = b₁
      · subst h1; simp [hb]
      · simp [h1]
  have hS1 : vonNeumannEntropy ρZE = vonNeumannEntropy (measureCompBasis τ) := by
    rw [← hΦ_left, ← hΦ_right]
    exact vonNeumannEntropy_partialTrace_pureState_eq Φ
  let ψ' : EuclideanSpace ℂ (E × (Bool × F)) :=
    WithLp.toLp 2 fun p => ψ.ofLp (p.2.1, (p.1, p.2.2))
  have hψ'_left : partialTraceRight (pureState ψ') = partialTraceLeft ρZE := by
    ext e₁ e₂
    simp only [partialTraceRight_apply, pureState_apply, ψ', Fintype.sum_prod_type, ρZE,
      partialTraceLeft_apply, traceOutThird_apply, measureCompBasis_apply, ite_true]
  have hψ'_right : partialTraceLeft (pureState ψ') = τ := by
    ext ⟨b₁, f₁⟩ ⟨b₂, f₂⟩
    simp only [partialTraceLeft_apply, pureState_apply, ψ', τ, traceOutSecond_apply]
  have hS2 : vonNeumannEntropy (partialTraceLeft ρZE) = vonNeumannEntropy τ := by
    rw [← hψ'_left, ← hψ'_right]
    exact vonNeumannEntropy_partialTrace_pureState_eq ψ'
  have hcond_eq :
      condEntropy ρZE = vonNeumannEntropy (measureCompBasis τ) - vonNeumannEntropy τ := by
    unfold condEntropy
    rw [hS1, hS2]
  have hdp := (measureHadChannel F).relativeEntropy_le hτ.posSemidef
    (isDensityMatrix_measureCompBasis hτ).posSemidef
  rw [measureHadChannel_apply, measureHadChannel_apply, measureHadBasis_measureCompBasis τ,
    relativeEntropy_measureCompBasis hτ, ← hcond_eq] at hdp
  have hτF_herm : ((1 : Matrix Bool Bool ℂ) ⊗ₖ partialTraceLeft τ).IsHermitian :=
    (Matrix.PosSemidef.one.kronecker hτ.partialTraceLeft.posSemidef).isHermitian
  have hσ_dm : IsDensityMatrix (measureHadBasis τ) := isDensityMatrix_measureHadBasis hτ
  have hhalf_pos : (0 : ℝ) < 2⁻¹ := by norm_num
  rw [relativeEntropy_smul_right hσ_dm.posSemidef.isHermitian hτF_herm hhalf_pos,
    ← partialTraceLeft_measureHadBasis τ,
    relativeEntropy_one_kronecker_partialTraceLeft hσ_dm, hσ_dm.trace_eq_one, Complex.one_re,
    mul_one, Real.log_inv, neg_neg, ← WithTop.coe_add, WithTop.coe_le_coe] at hdp
  rw [hσZF_eq]
  nlinarith

/-- Mixed-state corollary of Theorem 1 (`thm:CIT`): for any density matrix `ρ` on `Bool × (E × F)`,
`H(Z|E)_{M_Z(ρ)} + H(Z|F)_{M_X(ρ)} ≥ 1`. -/
theorem complementary_information_tradeoff_mixed
    {E F : Type*} [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]
    {ρ : Matrix (Bool × (E × F)) (Bool × (E × F)) ℂ} (hρ : IsDensityMatrix ρ) :
    condEntropy (traceOutThird (measureCompBasis ρ)) +
      condEntropy (traceOutSecond (measureHadBasis ρ)) ≥ 1 := by
  obtain ⟨ψ0, hψ0_norm, hψ0_eq⟩ := exists_purification hρ
  let X := Bool × (E × F)
  let e : (Bool × (E × F)) × X ≃ Bool × (E × (F × X)) :=
    (Equiv.prodAssoc Bool (E × F) X).trans
      ((Equiv.refl Bool).prodCongr (Equiv.prodAssoc E F X))
  let ψ : EuclideanSpace ℂ (Bool × (E × (F × X))) := WithLp.toLp 2 fun p => ψ0.ofLp (e.symm p)
  have hψ_norm : ‖ψ‖ = 1 := by
    have h1 : ‖ψ‖ ^ 2 = ‖ψ0‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, ψ]
      exact e.symm.sum_comp (fun q => ‖ψ0.ofLp q‖ ^ 2)
    rw [hψ0_norm] at h1
    nlinarith [norm_nonneg ψ]
  have hcit := complementary_information_tradeoff hψ_norm
  have hZE : traceOutThird (measureCompBasis (pureState ψ)) =
      traceOutThird (measureCompBasis ρ) := by
    rw [traceOutThird_measureCompBasis, traceOutThird_measureCompBasis]
    congr 1
    ext ⟨b₁, e₁⟩ ⟨b₂, e₂⟩
    simp only [traceOutThird_apply, pureState_apply, ψ, ← hψ0_eq, partialTraceRight_apply]
    rw [Fintype.sum_prod_type]
    rfl
  have hZFX : partialTraceRight
      (reindex (Equiv.prodAssoc Bool F X).symm (Equiv.prodAssoc Bool F X).symm
        (traceOutSecond (measureHadBasis (pureState ψ)))) =
      traceOutSecond (measureHadBasis ρ) := by
    rw [traceOutSecond_measureHadBasis, traceOutSecond_measureHadBasis]
    have htr : partialTraceRight (reindex (Equiv.prodAssoc Bool F X).symm
        (Equiv.prodAssoc Bool F X).symm (traceOutSecond (pureState ψ))) = traceOutSecond ρ := by
      ext ⟨b₁, f₁⟩ ⟨b₂, f₂⟩
      simp only [partialTraceRight_apply, reindex_apply, submatrix_apply, traceOutSecond_apply,
        pureState_apply, ψ, ← hψ0_eq]
      rw [Finset.sum_comm]
      rfl
    rw [← htr]
    ext ⟨b₁, f₁⟩ ⟨b₂, f₂⟩
    simp only [partialTraceRight_apply, reindex_apply, submatrix_apply, Equiv.symm_symm,
      Equiv.prodAssoc_apply, measureHadBasis_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a₂ _ => ?_
    simp only [Finset.mul_sum, Finset.sum_mul]
  have hssa := condEntropy_le_partialTrace_cond
    (isDensityMatrix_traceOutSecond
      (isDensityMatrix_measureHadBasis (isDensityMatrix_pureState hψ_norm)))
  rw [hZFX] at hssa
  rw [hZE] at hcit
  linarith

end Papers.arxiv_2402_18648
