module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vahid R. Asadi, Eric Culf, Alex May, "Rank
   lower bounds on non-local quantum computation", arXiv:2402.18647,
   https://arxiv.org/abs/2402.18647. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_18647.QuantumChannels
public import CslibFrontier.Foundations.Quantum.Bipartite
import CslibFrontier.Foundations.Quantum.DensityMatrix.Isometry
import CslibFrontier.Foundations.Quantum.DensityMatrix.PurificationOverlap
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Kronecker
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank

/-!
# Diamond-norm distance and Schmidt-rank decompositions

Defines the diamond-norm distance `diamondNormDiff` between finite-dimensional quantum channels,
establishes its universal ancilla bound across arbitrary finite reference systems, and proves the
Schmidt-rank and real-weighted Hermitian tensor decompositions for bipartite pure states used in
Asadi, Culf, and May, *Rank lower bounds on non-local quantum computation* (`arXiv:2402.18647`).

## Main definitions

* `Papers.arxiv_2402_18647.QuantumChannel.diamondNormDiff`: diamond-norm distance
  `‖Φ - Ψ‖_◇` between two quantum channels.
* `Papers.arxiv_2402_18647.schmidtRank`: Schmidt rank of a bipartite pure state.

## Main results

* `Papers.arxiv_2402_18647.QuantumChannel.traceNorm_idTensor_sub_le_diamondNormDiff`: universal
  ancilla bound for the diamond-norm distance across arbitrary finite reference systems.
* `Papers.arxiv_2402_18647.exists_schmidt_decomposition`: Schmidt product decomposition.
* `Papers.arxiv_2402_18647.exists_hermitian_tensor_decomp`: expansion of a pure bipartite state
  into `(schmidtRank ψ)²` real-weighted Hermitian Kronecker products.
-/

public section

namespace Papers.arxiv_2402_18647

open Matrix Cslib.Quantum Finset
open scoped MatrixOrder ComplexOrder Kronecker BigOperators

namespace QuantumChannel

section DiamondNorm

variable {ι κ μ : Type*}
variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]

/-- The **diamond-norm distance** `‖Φ - Ψ‖_◇` between two quantum channels `Φ, Ψ : ι → κ`,
defined as the supremum of `‖(id_ι ⊗ Φ)(ρ) - (id_ι ⊗ Ψ)(ρ)‖₁` over all bipartite density matrices
`ρ` on `ι × ι`. As proved in `traceNorm_idTensor_sub_le_diamondNormDiff`, this equals the supremum
over all finite reference systems `R`. -/
noncomputable def diamondNormDiff (Φ Ψ : QuantumChannel ι κ) : ℝ :=
  sSup { r : ℝ | ∃ ρ : Matrix (ι × ι) (ι × ι) ℂ, IsDensityMatrix ρ ∧
    r = ((Φ.idTensor ι).apply ρ - (Ψ.idTensor ι).apply ρ).traceNorm }

private theorem diamondNormDiff_bddAbove (Φ Ψ : QuantumChannel ι κ) :
    BddAbove { r : ℝ | ∃ ρ : Matrix (ι × ι) (ι × ι) ℂ, IsDensityMatrix ρ ∧
      r = ((Φ.idTensor ι).apply ρ - (Ψ.idTensor ι).apply ρ).traceNorm } := by
  refine ⟨2, ?_⟩
  rintro r ⟨ρ, hρ, rfl⟩
  have h1 := (Φ.idTensor ι).isDensityMatrix_apply hρ
  have h2 := (Ψ.idTensor ι).isDensityMatrix_apply hρ
  calc
    ((Φ.idTensor ι).apply ρ - (Ψ.idTensor ι).apply ρ).traceNorm
        = ((Φ.idTensor ι).apply ρ + -(Ψ.idTensor ι).apply ρ).traceNorm := by rw [sub_eq_add_neg]
    _ ≤ ((Φ.idTensor ι).apply ρ).traceNorm + (-(Ψ.idTensor ι).apply ρ).traceNorm :=
          traceNorm_add_le _ _
    _ = 1 + 1 := by
          rw [traceNorm_neg, traceNorm_of_isDensityMatrix h1, traceNorm_of_isDensityMatrix h2]
    _ = 2 := by norm_num

private theorem diamondNormDiff_nonempty [Nonempty ι] (Φ Ψ : QuantumChannel ι κ) :
    { r : ℝ | ∃ ρ : Matrix (ι × ι) (ι × ι) ℂ, IsDensityMatrix ρ ∧
      r = ((Φ.idTensor ι).apply ρ - (Ψ.idTensor ι).apply ρ).traceNorm }.Nonempty := by
  exact ⟨_, pureState (maxEntangled ι), isDensityMatrix_pureState norm_maxEntangled, rfl⟩

/-- Diamond-norm distance is nonnegative. -/
theorem diamondNormDiff_nonneg [Nonempty ι] (Φ Ψ : QuantumChannel ι κ) :
    0 ≤ diamondNormDiff Φ Ψ := by
  obtain ⟨r, ρ, hρ, rfl⟩ := diamondNormDiff_nonempty Φ Ψ
  exact le_trans (traceNorm_nonneg _)
    (le_csSup (diamondNormDiff_bddAbove Φ Ψ) ⟨ρ, hρ, rfl⟩)

/-- Diamond-norm distance is at most `2`. -/
theorem diamondNormDiff_le_two [Nonempty ι] (Φ Ψ : QuantumChannel ι κ) :
    diamondNormDiff Φ Ψ ≤ 2 := by
  refine csSup_le (diamondNormDiff_nonempty Φ Ψ) ?_
  rintro r ⟨ρ, hρ, rfl⟩
  have h1 := (Φ.idTensor ι).isDensityMatrix_apply hρ
  have h2 := (Ψ.idTensor ι).isDensityMatrix_apply hρ
  calc
    ((Φ.idTensor ι).apply ρ - (Ψ.idTensor ι).apply ρ).traceNorm
        = ((Φ.idTensor ι).apply ρ + -(Ψ.idTensor ι).apply ρ).traceNorm := by rw [sub_eq_add_neg]
    _ ≤ ((Φ.idTensor ι).apply ρ).traceNorm + (-(Ψ.idTensor ι).apply ρ).traceNorm :=
          traceNorm_add_le _ _
    _ = 1 + 1 := by
          rw [traceNorm_neg, traceNorm_of_isDensityMatrix h1, traceNorm_of_isDensityMatrix h2]
    _ = 2 := by norm_num

/-- Characterization of `diamondNormDiff Φ Ψ ≤ ε` via density matrices on `ι × ι`. -/
theorem diamondNormDiff_le_iff [Nonempty ι] (Φ Ψ : QuantumChannel ι κ) (ε : ℝ) :
    diamondNormDiff Φ Ψ ≤ ε ↔
      ∀ ρ : Matrix (ι × ι) (ι × ι) ℂ, IsDensityMatrix ρ →
        ((Φ.idTensor ι).apply ρ - (Ψ.idTensor ι).apply ρ).traceNorm ≤ ε := by
  constructor
  · intro h ρ hρ
    exact le_trans (le_csSup (diamondNormDiff_bddAbove Φ Ψ) ⟨ρ, hρ, rfl⟩) h
  · intro h
    refine csSup_le (diamondNormDiff_nonempty Φ Ψ) ?_
    rintro r ⟨ρ, hρ, rfl⟩
    exact h ρ hρ

/-- Symmetry of diamond-norm distance. -/
theorem diamondNormDiff_comm (Φ Ψ : QuantumChannel ι κ) :
    diamondNormDiff Φ Ψ = diamondNormDiff Ψ Φ := by
  unfold diamondNormDiff
  congr 1; ext r
  simp only [Set.mem_ofPred_eq, traceNorm_sub_comm]

/-- Self-distance is zero. -/
theorem diamondNormDiff_self [Nonempty ι] (Φ : QuantumChannel ι κ) :
    diamondNormDiff Φ Φ = 0 := by
  apply le_antisymm _ (diamondNormDiff_nonneg Φ Φ)
  rw [diamondNormDiff_le_iff]
  intro ρ _
  simp

/-- Triangle inequality for diamond-norm distance. -/
theorem diamondNormDiff_triangle [Nonempty ι] (Φ Ψ Ξ : QuantumChannel ι κ) :
    diamondNormDiff Φ Ξ ≤ diamondNormDiff Φ Ψ + diamondNormDiff Ψ Ξ := by
  rw [diamondNormDiff_le_iff]
  intro ρ hρ
  have h1 : ((Φ.idTensor ι).apply ρ - (Ψ.idTensor ι).apply ρ).traceNorm ≤
      diamondNormDiff Φ Ψ :=
    le_csSup (diamondNormDiff_bddAbove Φ Ψ) ⟨ρ, hρ, rfl⟩
  have h2 : ((Ψ.idTensor ι).apply ρ - (Ξ.idTensor ι).apply ρ).traceNorm ≤
      diamondNormDiff Ψ Ξ :=
    le_csSup (diamondNormDiff_bddAbove Ψ Ξ) ⟨ρ, hρ, rfl⟩
  have hsplit : (Φ.idTensor ι).apply ρ - (Ξ.idTensor ι).apply ρ =
      ((Φ.idTensor ι).apply ρ - (Ψ.idTensor ι).apply ρ) +
        ((Ψ.idTensor ι).apply ρ - (Ξ.idTensor ι).apply ρ) := by abel
  rw [hsplit]
  exact le_trans (traceNorm_add_le _ _) (add_le_add h1 h2)

/-- Post-processing by a quantum channel does not increase diamond-norm distance. -/
theorem diamondNormDiff_comp_left_le [Nonempty ι] (Ξ : QuantumChannel κ μ)
    (Φ Ψ : QuantumChannel ι κ) :
    diamondNormDiff (Ξ.comp Φ) (Ξ.comp Ψ) ≤ diamondNormDiff Φ Ψ := by
  rw [diamondNormDiff_le_iff]
  intro ρ hρ
  rw [apply_idTensor_comp, apply_idTensor_comp, ← map_sub]
  have hH : ((Φ.idTensor ι).apply ρ - (Ψ.idTensor ι).apply ρ).IsHermitian :=
    ((Φ.idTensor ι).isHermitian_apply hρ.posSemidef.isHermitian).sub
      ((Ψ.idTensor ι).isHermitian_apply hρ.posSemidef.isHermitian)
  exact le_trans ((Ξ.idTensor ι).traceNorm_apply_le_of_isHermitian hH)
    (le_csSup (diamondNormDiff_bddAbove Φ Ψ) ⟨ρ, hρ, rfl⟩)

private theorem conj_kronecker_one_apply_idTensor {S T : Type*}
    [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]
    (A : Matrix S T ℂ) (Ξ : QuantumChannel ι κ) (X : Matrix (T × ι) (T × ι) ℂ) :
    (A ⊗ₖ (1 : Matrix κ κ ℂ)) * (Ξ.idTensor T).apply X * (A ⊗ₖ (1 : Matrix κ κ ℂ))ᴴ =
      (Ξ.idTensor S).apply
        ((A ⊗ₖ (1 : Matrix ι ι ℂ)) * X * (A ⊗ₖ (1 : Matrix ι ι ℂ))ᴴ) := by
  rw [apply_idTensor_eq, apply_idTensor_eq, Matrix.mul_sum, Matrix.sum_mul]
  refine sum_congr rfl fun a _ => ?_
  simp only [conjTranspose_kronecker, conjTranspose_one]
  have h1 : (A ⊗ₖ (1 : Matrix κ κ ℂ)) * ((1 : Matrix T T ℂ) ⊗ₖ Ξ.kraus a) =
      ((1 : Matrix S S ℂ) ⊗ₖ Ξ.kraus a) * (A ⊗ₖ (1 : Matrix ι ι ℂ)) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.one_mul, Matrix.mul_one]
  have h2 : ((1 : Matrix T T ℂ) ⊗ₖ (Ξ.kraus a)ᴴ) * (Aᴴ ⊗ₖ (1 : Matrix κ κ ℂ)) =
      (Aᴴ ⊗ₖ (1 : Matrix ι ι ℂ)) * ((1 : Matrix S S ℂ) ⊗ₖ (Ξ.kraus a)ᴴ) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_one, Matrix.one_mul]
  calc
    (A ⊗ₖ (1 : Matrix κ κ ℂ)) * (((1 : Matrix T T ℂ) ⊗ₖ Ξ.kraus a) * X *
        ((1 : Matrix T T ℂ) ⊗ₖ (Ξ.kraus a)ᴴ)) * (Aᴴ ⊗ₖ (1 : Matrix κ κ ℂ))
        = ((A ⊗ₖ (1 : Matrix κ κ ℂ)) * ((1 : Matrix T T ℂ) ⊗ₖ Ξ.kraus a)) * X *
            (((1 : Matrix T T ℂ) ⊗ₖ (Ξ.kraus a)ᴴ) * (Aᴴ ⊗ₖ (1 : Matrix κ κ ℂ))) := by
          simp only [Matrix.mul_assoc]
    _ = ((1 : Matrix S S ℂ) ⊗ₖ Ξ.kraus a) *
          ((A ⊗ₖ (1 : Matrix ι ι ℂ)) * X * (Aᴴ ⊗ₖ (1 : Matrix ι ι ℂ))) *
          ((1 : Matrix S S ℂ) ⊗ₖ (Ξ.kraus a)ᴴ) := by
          rw [h1, h2]; simp only [Matrix.mul_assoc]

private theorem traceNorm_idTensor_sub_pureState_le (R : Type*) [Fintype R] [DecidableEq R]
    (Φ Ψ : QuantumChannel ι κ) (ψ : EuclideanSpace ℂ (R × ι)) (hψ : ‖ψ‖ = 1) :
    ((Φ.idTensor R).apply (pureState ψ) - (Ψ.idTensor R).apply (pureState ψ)).traceNorm ≤
      diamondNormDiff Φ Ψ := by
  have : Nonempty ι := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    have h0 : ψ = 0 := by ext ⟨_, i⟩; exact IsEmpty.elim hne i
    rw [h0, norm_zero] at hψ
    norm_num at hψ
  let M : Matrix R ι ℂ := coefficients ψ
  let S : Matrix ι ι ℂ := CFC.sqrt (Mᴴ * M)
  have hMM : (Mᴴ * M).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self M
  have hSpos : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hSS : Sᴴ * S = Mᴴ * M := by
    rw [hSpos.isHermitian.eq]
    exact CFC.sqrt_mul_sqrt_self _ hMM.nonneg
  let φ : EuclideanSpace ℂ (ι × ι) := WithLp.toLp 2 fun p => S p.1 p.2
  have hφ_coeff : coefficients φ = S := rfl
  have hφ_norm : ‖φ‖ = 1 := by
    have h1 : inner ℂ φ φ = inner ℂ ψ ψ := by
      rw [inner_eq_trace_coefficients, inner_eq_trace_coefficients, hφ_coeff, hSS]
    have h2 : ‖φ‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ) φ, norm_sq_eq_re_inner (𝕜 := ℂ) ψ]
      exact congrArg Complex.re h1
    rw [hψ, one_pow] at h2
    nlinarith [norm_nonneg φ]
  let Mpad : Matrix (R ⊕ ι) ι ℂ := Matrix.of fun s i =>
    match s with
    | Sum.inl r => M r i
    | Sum.inr _ => 0
  let Spad : Matrix (R ⊕ ι) ι ℂ := Matrix.of fun s i =>
    match s with
    | Sum.inl _ => 0
    | Sum.inr j => S j i
  have hpad : Spadᴴ * Spad = Mpadᴴ * Mpad := by
    ext i j
    simp only [Matrix.mul_apply, conjTranspose_apply, Spad, Mpad, of_apply, Fintype.sum_sum_type]
    have hzeroL : ∑ _ : R, star (0 : ℂ) * 0 = 0 := by simp
    have hzeroR : ∑ _ : ι, star (0 : ℂ) * 0 = 0 := by simp
    rw [hzeroL, hzeroR, zero_add, add_zero]
    simpa only [Matrix.mul_apply, conjTranspose_apply] using congrFun (congrFun hSS i) j
  obtain ⟨U, hU, hUS⟩ := Matrix.exists_unitary_mul_eq_of_conjTranspose_mul_eq Spad Mpad hpad
  let iR : Matrix (R ⊕ ι) R ℂ := Matrix.of fun s r => if s = Sum.inl r then 1 else 0
  let iI : Matrix (R ⊕ ι) ι ℂ := Matrix.of fun s j => if s = Sum.inr j then 1 else 0
  have hiR : iRᴴ * iR = 1 := by
    ext r r'
    simp only [Matrix.mul_apply, conjTranspose_apply, iR, of_apply, Matrix.one_apply,
      Fintype.sum_sum_type, Sum.inl.injEq, reduceCtorEq, ↓reduceIte, mul_zero,
      Finset.sum_const_zero, add_zero]
    rw [Finset.sum_eq_single r]
    · by_cases h : r = r' <;> simp [h]
    · intro x _ hx; simp [hx]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hiI : iIᴴ * iI = 1 := by
    ext j j'
    simp only [Matrix.mul_apply, conjTranspose_apply, iI, of_apply, Matrix.one_apply,
      Fintype.sum_sum_type, Sum.inr.injEq, reduceCtorEq, ↓reduceIte, mul_zero,
      Finset.sum_const_zero, zero_add]
    rw [Finset.sum_eq_single j]
    · by_cases h : j = j' <;> simp [h]
    · intro x _ hx; simp [hx]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hU_mul : Uᴴ * U = 1 := (Matrix.mem_unitaryGroup_iff').mp hU
  let W : Matrix (R ⊕ ι) ι ℂ := U * iI
  have hW : Wᴴ * W = 1 := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U, hU_mul, Matrix.one_mul, hiI]
  have hW_entry : ∀ s j, W s j = U s (Sum.inr j) := by
    intro s j
    simp only [W, Matrix.mul_apply, iI, of_apply, Fintype.sum_sum_type, reduceCtorEq, ↓reduceIte,
      mul_zero, Finset.sum_const_zero, zero_add]
    rw [Finset.sum_eq_single j]
    · simp
    · intro x _ hx; simp [hx]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hvec : ((iR ⊗ₖ (1 : Matrix ι ι ℂ)) *ᵥ ψ.ofLp) =
      ((W ⊗ₖ (1 : Matrix ι ι ℂ)) *ᵥ φ.ofLp) := by
    funext ⟨s, i⟩
    rw [Matrix.kronecker_one_mulVec_apply, Matrix.kronecker_one_mulVec_apply]
    have hL : (iR *ᵥ fun r => ψ.ofLp (r, i)) s = Mpad s i := by
      simp only [mulVec, dotProduct, iR, Mpad, of_apply]
      cases s with
      | inl r =>
        rw [Finset.sum_eq_single r]
        · simp [M, coefficients]
        · intro x _ hx; simp [Ne.symm hx]
        · intro h; exact (h (Finset.mem_univ _)).elim
      | inr j => simp
    have hR : (W *ᵥ fun j => φ.ofLp (j, i)) s = (U * Spad) s i := by
      simp only [mulVec, dotProduct, Matrix.mul_apply, Spad, of_apply, Fintype.sum_sum_type,
        mul_zero, Finset.sum_const_zero, zero_add]
      refine sum_congr rfl fun j _ => ?_
      rw [hW_entry]
    rw [hL, hR, hUS]
  have hpure : (iR ⊗ₖ (1 : Matrix ι ι ℂ)) * pureState ψ * (iR ⊗ₖ (1 : Matrix ι ι ℂ))ᴴ =
      (W ⊗ₖ (1 : Matrix ι ι ℂ)) * pureState φ * (W ⊗ₖ (1 : Matrix ι ι ℂ))ᴴ := by
    have h1 := densityConj_pureState (iR ⊗ₖ (1 : Matrix ι ι ℂ)) ψ
    have h2 := densityConj_pureState (W ⊗ₖ (1 : Matrix ι ι ℂ)) φ
    simp only [densityConj_apply] at h1 h2
    rw [h1, h2]
    congr 1
    ext p
    exact congrFun hvec p
  have hiR_iso : (iR ⊗ₖ (1 : Matrix κ κ ℂ))ᴴ * (iR ⊗ₖ (1 : Matrix κ κ ℂ)) = 1 := by
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, hiR, Matrix.one_mul,
      one_kronecker_one]
  have hW_iso : (W ⊗ₖ (1 : Matrix κ κ ℂ))ᴴ * (W ⊗ₖ (1 : Matrix κ κ ℂ)) = 1 := by
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, hW, Matrix.one_mul,
      one_kronecker_one]
  have heq :
      ((Φ.idTensor R).apply (pureState ψ) - (Ψ.idTensor R).apply (pureState ψ)).traceNorm =
        ((Φ.idTensor ι).apply (pureState φ) - (Ψ.idTensor ι).apply (pureState φ)).traceNorm := by
    rw [← traceNorm_conj_isometry hiR_iso, Matrix.mul_sub, Matrix.sub_mul,
      conj_kronecker_one_apply_idTensor iR Φ, conj_kronecker_one_apply_idTensor iR Ψ,
      hpure, ← conj_kronecker_one_apply_idTensor W Φ, ← conj_kronecker_one_apply_idTensor W Ψ,
      ← Matrix.sub_mul, ← Matrix.mul_sub, traceNorm_conj_isometry hW_iso]
  rw [heq]
  exact le_csSup (diamondNormDiff_bddAbove Φ Ψ)
    ⟨pureState φ, isDensityMatrix_pureState hφ_norm, rfl⟩

/-- **Universal ancilla bound for diamond-norm distance**: for every finite reference system `R`
and every density matrix `ρ` on `R × ι`,
`‖(id_R ⊗ Φ)(ρ) - (id_R ⊗ Ψ)(ρ)‖₁ ≤ diamondNormDiff Φ Ψ`. -/
theorem traceNorm_idTensor_sub_le_diamondNormDiff (R : Type*) [Fintype R] [DecidableEq R]
    (Φ Ψ : QuantumChannel ι κ) {ρ : Matrix (R × ι) (R × ι) ℂ} (hρ : IsDensityMatrix ρ) :
    ((Φ.idTensor R).apply ρ - (Ψ.idTensor R).apply ρ).traceNorm ≤ diamondNormDiff Φ Ψ := by
  obtain ⟨U, ev, hUU, hspec, hev⟩ := exists_spectral_decomp hρ.posSemidef.isHermitian
  let u : (R × ι) → EuclideanSpace ℂ (R × ι) := fun k => WithLp.toLp 2 fun p => U p k
  have hu_norm : ∀ k, ‖u k‖ = 1 := by
    intro k
    have h1 : inner ℂ (u k) (u k) = (Uᴴ * U) k k := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, Matrix.mul_apply, conjTranspose_apply, u, mul_comm]
    rw [hUU, Matrix.one_apply_eq] at h1
    have h2 : ‖u k‖ ^ 2 = 1 := by
      have hre : (inner ℂ (u k) (u k)).re = 1 := by rw [h1]; exact Complex.one_re
      rw [← hre]
      exact norm_sq_eq_re_inner (𝕜 := ℂ) (u k)
    nlinarith [norm_nonneg (u k)]
  have hρ_decomp : ρ = ∑ k, (ev k) • pureState (u k) := by
    ext p q
    rw [hspec, mul_diagonal_mul_conjTranspose_apply, Matrix.sum_apply]
    refine sum_congr rfl fun k _ => ?_
    simp only [Matrix.smul_apply, Complex.real_smul, pureState_apply, u]
    ring
  have hsum_ev : ∑ k, ev k = 1 := by
    have htr := congrArg Complex.re hρ.trace_eq_one
    rw [hspec, Matrix.trace_mul_cycle, hUU, Matrix.one_mul, Matrix.trace_diagonal,
      Complex.re_sum, Complex.one_re] at htr
    simpa only [Complex.ofReal_re] using htr
  rw [hρ_decomp, map_sum, map_sum, ← Finset.sum_sub_distrib]
  have hlin : ∀ k, (Φ.idTensor R).apply (ev k • pureState (u k)) -
      (Ψ.idTensor R).apply (ev k • pureState (u k)) =
      ev k • ((Φ.idTensor R).apply (pureState (u k)) - (Ψ.idTensor R).apply (pureState (u k))) := by
    intro k
    have hsmul : ∀ (Ξ : QuantumChannel (R × ι) (R × κ)),
        Ξ.apply (ev k • pureState (u k)) = ev k • Ξ.apply (pureState (u k)) := fun Ξ => by
      change Ξ.apply ((ev k : ℂ) • pureState (u k)) = (ev k : ℂ) • Ξ.apply (pureState (u k))
      exact map_smul Ξ.apply (ev k : ℂ) _
    rw [hsmul, hsmul, smul_sub]
  simp_rw [hlin]
  have hsum_tn : ∀ (s : Finset (R × ι)) (f : (R × ι) → Matrix (R × κ) (R × κ) ℂ),
      (∑ k ∈ s, f k).traceNorm ≤ ∑ k ∈ s, (f k).traceNorm := by
    intro s f
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact le_trans (traceNorm_add_le _ _) (add_le_add (le_refl _) ih)
  calc
    (∑ k, ev k • ((Φ.idTensor R).apply (pureState (u k)) -
        (Ψ.idTensor R).apply (pureState (u k)))).traceNorm
        ≤ ∑ k, (ev k • ((Φ.idTensor R).apply (pureState (u k)) -
            (Ψ.idTensor R).apply (pureState (u k)))).traceNorm := hsum_tn _ _
    _ = ∑ k, ev k * ((Φ.idTensor R).apply (pureState (u k)) -
            (Ψ.idTensor R).apply (pureState (u k))).traceNorm := by
          refine sum_congr rfl fun k _ =>
            traceNorm_smul_nonneg (hev hρ.posSemidef k) _
    _ ≤ ∑ k, ev k * diamondNormDiff Φ Ψ := by
          refine Finset.sum_le_sum fun k _ =>
            mul_le_mul_of_nonneg_left
              (traceNorm_idTensor_sub_pureState_le R Φ Ψ (u k) (hu_norm k))
              (hev hρ.posSemidef k)
    _ = diamondNormDiff Φ Ψ := by rw [← Finset.sum_mul, hsum_ev, one_mul]

/-- Pre-processing by a quantum channel does not increase diamond-norm distance. -/
theorem diamondNormDiff_comp_right_le [Nonempty ι] (Φ Ψ : QuantumChannel κ μ)
    (Ξ : QuantumChannel ι κ) :
    diamondNormDiff (Φ.comp Ξ) (Ψ.comp Ξ) ≤ diamondNormDiff Φ Ψ := by
  rw [diamondNormDiff_le_iff]
  intro ρ hρ
  rw [apply_idTensor_comp, apply_idTensor_comp]
  exact traceNorm_idTensor_sub_le_diamondNormDiff ι Φ Ψ ((Ξ.idTensor ι).isDensityMatrix_apply hρ)

/-- Extensional equality of two quantum channels preserves `diamondNormDiff` against any third
channel. -/
theorem diamondNormDiff_congr_left {Φ₁ Φ₂ Ψ : QuantumChannel ι κ}
    (h : ∀ M, Φ₁.apply M = Φ₂.apply M) :
    diamondNormDiff Φ₁ Ψ = diamondNormDiff Φ₂ Ψ := by
  have hid : ∀ ρ : Matrix (ι × ι) (ι × ι) ℂ,
      (Φ₁.idTensor ι).apply ρ = (Φ₂.idTensor ι).apply ρ := by
    intro ρ
    have hρ : ρ = ∑ r₁ : ι, ∑ r₂ : ι,
        single r₁ r₂ (1 : ℂ) ⊗ₖ Matrix.of fun q₁ q₂ => ρ (r₁, q₁) (r₂, q₂) := by
      ext ⟨r₁, q₁⟩ ⟨r₂, q₂⟩
      simp only [Matrix.sum_apply, kroneckerMap_apply, single_apply, of_apply]
      rw [Finset.sum_eq_single r₁]
      · rw [Finset.sum_eq_single r₂]
        · simp
        · intro y _ hy; simp [hy]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      · intro x _ hx; simp [hx]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    rw [hρ, map_sum, map_sum]
    refine sum_congr rfl fun r₁ _ => ?_
    rw [map_sum, map_sum]
    refine sum_congr rfl fun r₂ _ => ?_
    rw [apply_idTensor_kronecker, apply_idTensor_kronecker, h]
  unfold diamondNormDiff
  simp_rw [hid]

end DiamondNorm

end QuantumChannel

/-! ### Schmidt rank and Hermitian tensor decomposition -/

section SchmidtRank

variable {L R : Type*}

/-- The **Schmidt rank** of a bipartite pure state `ψ ∈ ℂ^{L × R}`, defined as the matrix rank
of its coefficient matrix `coefficients ψ : Matrix L R ℂ`. -/
noncomputable def schmidtRank [Fintype R] (ψ : EuclideanSpace ℂ (L × R)) : ℕ :=
  (coefficients ψ).rank

/-- The Schmidt rank equals the matrix rank of the coefficient matrix. -/
theorem schmidtRank_eq_rank_coefficients [Fintype R] (ψ : EuclideanSpace ℂ (L × R)) :
    schmidtRank ψ = (coefficients ψ).rank := by
  rfl

/-- A nonzero bipartite state has positive Schmidt rank. -/
theorem schmidtRank_pos_of_ne_zero [Fintype R] {ψ : EuclideanSpace ℂ (L × R)} (hψ : ψ ≠ 0) :
    0 < schmidtRank ψ := by
  unfold schmidtRank
  by_contra h0
  push Not at h0
  have hzero : coefficients ψ = 0 := Matrix.rank_eq_zero_iff.mp (Nat.eq_zero_of_le_zero h0)
  apply hψ
  ext ⟨l, r⟩
  exact congrFun (congrFun hzero l) r

/-- Any normalized bipartite pure state has positive Schmidt rank. -/
theorem schmidtRank_pos_of_norm_eq_one [Fintype L] [Fintype R] {ψ : EuclideanSpace ℂ (L × R)}
    (hψ : ‖ψ‖ = 1) : 0 < schmidtRank ψ :=
  schmidtRank_pos_of_ne_zero fun h => by rw [h, norm_zero] at hψ; norm_num at hψ

/-- The Schmidt rank is bounded above by the dimension of the left system. -/
theorem schmidtRank_le_card_left [Fintype L] [Fintype R] (ψ : EuclideanSpace ℂ (L × R)) :
    schmidtRank ψ ≤ Fintype.card L :=
  Matrix.rank_le_card_height (coefficients ψ)

/-- The Schmidt rank is bounded above by the dimension of the right system. -/
theorem schmidtRank_le_card_right [Fintype R] (ψ : EuclideanSpace ℂ (L × R)) :
    schmidtRank ψ ≤ Fintype.card R :=
  Matrix.rank_le_card_width (coefficients ψ)

/-- Every bipartite state `ψ` decomposes as a sum of `schmidtRank ψ` product states. -/
theorem exists_schmidt_decomposition [Fintype R] (ψ : EuclideanSpace ℂ (L × R)) :
    ∃ (u : Fin (schmidtRank ψ) → EuclideanSpace ℂ L)
      (v : Fin (schmidtRank ψ) → EuclideanSpace ℂ R),
      ψ = ∑ i, prodState (u i) (v i) := by
  obtain ⟨A, B, hAB⟩ := Matrix.exists_eq_mul_rank (coefficients ψ)
  refine ⟨fun i => WithLp.toLp 2 fun l => A l i, fun i => WithLp.toLp 2 fun r => B i r, ?_⟩
  ext ⟨l, r⟩
  have h := congrFun (congrFun hAB l) r
  simp only [coefficients, Matrix.mul_apply] at h
  rw [h]
  change _ = (WithLp.ofLp (∑ i, prodState _ _)) (l, r)
  simp only [WithLp.ofLp_sum, Finset.sum_apply, prodState_apply]
  rfl

/-- **Hermitian tensor decomposition**: for any bipartite state `ψ` of Schmidt rank `d_E`, the
density operator `pureState ψ` expands as a real-weighted sum of `d_E²` Kronecker products of
Hermitian matrices. -/
theorem exists_hermitian_tensor_decomp [Fintype R] (ψ : EuclideanSpace ℂ (L × R)) :
    ∃ (s : Fin (schmidtRank ψ ^ 2) → ℝ)
      (HL : Fin (schmidtRank ψ ^ 2) → Matrix L L ℂ)
      (HR : Fin (schmidtRank ψ ^ 2) → Matrix R R ℂ),
      (∀ α, (HL α).IsHermitian) ∧ (∀ α, (HR α).IsHermitian) ∧
      pureState ψ = ∑ α, (s α : ℂ) • (HL α ⊗ₖ HR α) := by
  set d := schmidtRank ψ
  obtain ⟨u, v, hψ⟩ := exists_schmidt_decomposition ψ
  let ketbraL (i j : Fin d) : Matrix L L ℂ :=
    Matrix.of fun a b => (u i).ofLp a * star ((u j).ofLp b)
  let ketbraR (i j : Fin d) : Matrix R R ℂ :=
    Matrix.of fun a b => (v i).ofLp a * star ((v j).ofLp b)
  have hpure_expand : pureState ψ = ∑ i : Fin d, ∑ j : Fin d, ketbraL i j ⊗ₖ ketbraR i j := by
    ext ⟨l₁, r₁⟩ ⟨l₂, r₂⟩
    rw [hψ, pureState_apply]
    simp only [WithLp.ofLp_sum, Finset.sum_apply, prodState_apply, star_sum, star_mul',
      Matrix.sum_apply, kroneckerMap_apply, ketbraL, ketbraR, of_apply]
    rw [Finset.sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine sum_congr rfl fun j _ => by ring
  let e : Fin d × Fin d ≃ Fin (d ^ 2) := finProdFinEquiv.trans (finCongr (sq d).symm)
  let sPair : Fin d × Fin d → ℝ := fun p =>
    if p.1 = p.2 then 1 else if p.1 < p.2 then (2 : ℝ)⁻¹ else -((2 : ℝ)⁻¹)
  let HLPair : Fin d × Fin d → Matrix L L ℂ := fun p =>
    if p.1 = p.2 then ketbraL p.1 p.1
    else if p.1 < p.2 then ketbraL p.1 p.2 + ketbraL p.2 p.1
    else (-Complex.I) • (ketbraL p.2 p.1 - ketbraL p.1 p.2)
  let HRPair : Fin d × Fin d → Matrix R R ℂ := fun p =>
    if p.1 = p.2 then ketbraR p.1 p.1
    else if p.1 < p.2 then ketbraR p.1 p.2 + ketbraR p.2 p.1
    else (-Complex.I) • (ketbraR p.2 p.1 - ketbraR p.1 p.2)
  have hkbL_conj : ∀ i j, (ketbraL i j)ᴴ = ketbraL j i := by
    intro i j; ext a b; simp [ketbraL, conjTranspose_apply, mul_comm]
  have hkbR_conj : ∀ i j, (ketbraR i j)ᴴ = ketbraR j i := by
    intro i j; ext a b; simp [ketbraR, conjTranspose_apply, mul_comm]
  have hHL_herm : ∀ p, (HLPair p).IsHermitian := by
    intro ⟨i, j⟩
    dsimp only [HLPair]
    split_ifs with h1 h2
    · subst h1; exact hkbL_conj i i
    · change (ketbraL i j + ketbraL j i)ᴴ = _
      rw [conjTranspose_add, hkbL_conj, hkbL_conj, add_comm]
    · change ((-Complex.I) • (ketbraL j i - ketbraL i j))ᴴ = _
      rw [conjTranspose_smul, conjTranspose_sub, hkbL_conj, hkbL_conj]
      simp only [star_neg, RCLike.star_def, Complex.conj_I, neg_neg]
      ext a b; simp; ring
  have hHR_herm : ∀ p, (HRPair p).IsHermitian := by
    intro ⟨i, j⟩
    dsimp only [HRPair]
    split_ifs with h1 h2
    · subst h1; exact hkbR_conj i i
    · change (ketbraR i j + ketbraR j i)ᴴ = _
      rw [conjTranspose_add, hkbR_conj, hkbR_conj, add_comm]
    · change ((-Complex.I) • (ketbraR j i - ketbraR i j))ᴴ = _
      rw [conjTranspose_smul, conjTranspose_sub, hkbR_conj, hkbR_conj]
      simp only [star_neg, RCLike.star_def, Complex.conj_I, neg_neg]
      ext a b; simp; ring
  refine ⟨fun α => sPair (e.symm α), fun α => HLPair (e.symm α), fun α => HRPair (e.symm α),
    fun α => hHL_herm _, fun α => hHR_herm _, ?_⟩
  rw [← e.sum_comp]
  simp only [Equiv.symm_apply_apply]
  rw [hpure_expand]
  have hprod_lhs : ∑ i : Fin d, ∑ j : Fin d, ketbraL i j ⊗ₖ ketbraR i j =
      ∑ p : Fin d × Fin d, ketbraL p.1 p.2 ⊗ₖ ketbraR p.1 p.2 :=
    (Fintype.sum_prod_type fun p : Fin d × Fin d => ketbraL p.1 p.2 ⊗ₖ ketbraR p.1 p.2).symm
  rw [hprod_lhs]
  have hpair : ∀ i j : Fin d, i < j →
      (sPair (i, j) : ℂ) • (HLPair (i, j) ⊗ₖ HRPair (i, j)) +
        (sPair (j, i) : ℂ) • (HLPair (j, i) ⊗ₖ HRPair (j, i)) =
      ketbraL i j ⊗ₖ ketbraR i j + ketbraL j i ⊗ₖ ketbraR j i := by
    intro i j hij
    have hne1 : i ≠ j := ne_of_lt hij
    have hne2 : j ≠ i := ne_of_gt hij
    have hnot : ¬ j < i := not_lt_of_gt hij
    simp only [sPair, HLPair, HRPair, hne1, hne2, hij, hnot, ↓reduceIte]
    ext ⟨l₁, r₁⟩ ⟨l₂, r₂⟩
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, kroneckerMap_apply,
      smul_eq_mul, Complex.ofReal_neg, Complex.ofReal_inv, Complex.ofReal_ofNat]
    ring_nf
    rw [Complex.I_sq]
    ring
  let sEq := (Finset.univ : Finset (Fin d × Fin d)).filter fun p => p.1 = p.2
  let sLt := (Finset.univ : Finset (Fin d × Fin d)).filter fun p => p.1 < p.2
  let sGt := (Finset.univ : Finset (Fin d × Fin d)).filter fun p => p.2 < p.1
  have hpart : ∀ (f : Fin d × Fin d → Matrix (L × R) (L × R) ℂ),
      ∑ p : Fin d × Fin d, f p =
        (∑ p ∈ sEq, f p) + (∑ p ∈ sLt, (f p + f (p.2, p.1))) := by
    intro f
    have hd1 : Disjoint sEq (sLt ∪ sGt) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [sEq, sLt, sGt, Finset.mem_filter, Finset.mem_union, Finset.mem_univ,
        true_and] at hp1 hp2
      rcases hp2 with h | h <;> omega
    have hd2 : Disjoint sLt sGt := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [sLt, sGt, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
      omega
    have hunion : sEq ∪ (sLt ∪ sGt) = Finset.univ := by
      ext ⟨i, j⟩
      simp only [sEq, sLt, sGt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]
      rcases lt_trichotomy i j with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    rw [← hunion, Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_add_distrib]
    congr 1; congr 1
    refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [sLt, sGt, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
    · intro p₁ _ p₂ _ h
      exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro p hp
      refine ⟨(p.2, p.1), ?_, rfl⟩
      simp only [sLt, sGt, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
    · intro _ _; rfl
  rw [hpart (fun p => ketbraL p.1 p.2 ⊗ₖ ketbraR p.1 p.2),
    hpart (fun p => (sPair p : ℂ) • (HLPair p ⊗ₖ HRPair p))]
  congr 1
  · refine sum_congr rfl fun p hp => ?_
    simp only [sEq, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp [sPair, HLPair, HRPair, hp]
  · refine sum_congr rfl fun p hp => ?_
    simp only [sLt, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact (hpair p.1 p.2 hp).symm

end SchmidtRank

end Papers.arxiv_2402_18647
