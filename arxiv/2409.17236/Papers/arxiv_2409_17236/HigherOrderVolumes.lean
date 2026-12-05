module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peyman Azodi, Benjamin Lienhard, Herschel
   A. Rabitz, "Measuring Entanglement by Exploiting its Anti-symmetric Nature", arXiv:2409.17236
   (v1), https://arxiv.org/abs/2409.17236v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Charpoly.PrincipalMinor
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Papers.arxiv_2409_17236.Defs
public import TauCeti.LinearAlgebra.Matrix.Minor

import Mathlib.RingTheory.Polynomial.Vieta
import TauCeti.Algebra.BigOperators.Finset.Pairs
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Higher-Order Volumes, Principal Minor Sums, and Elementary Symmetric Polynomials

This module formalizes the geometric theory of bipartite entanglement in terms of exterior
`r`-forms, Gram determinants, principal minor sums, and elementary symmetric polynomials (ESPs).
In particular, it establishes the Rényi-2 and linear entropy identities, the antisymmetry and
Gram pairing of exterior bra `r`-forms, the equality `|v_r|² = principalMinorSum = e_r` between
collective higher-order squared volumes and the ESPs of the reduced density matrix `ρ_M`, and the
complete identity chain for the second-order entanglement measure `Q̃_M^(2)`.

## Main declarations

- `reducedDensityMatrix_eq_sum_projectedM`, `renyiTwoEntropy_eq_neg_log_purity`,
  `renyiOrderEntropy_two_eq_renyiTwoEntropy`, `purity_pos_of_isDensityMatrix`,
  `exp_neg_renyiTwoEntropy_eq_purity`, `one_sub_exp_neg_renyiTwoEntropy_eq_linearEntropy`,
  `linearEntropy_eq_one_sub_sum_sq_eigenvalues`, `linearEntropy_eq_two_mul_esymm_two`,
  `linearEntropy_eq_two_mul_sum_lt`: Rényi-2 and linear entropy identities.
- `braWedge_eq_sum_perm`, `braWedge_comp_perm`, `braWedge_two_swap`, `braWedge_two_eq_sub`,
  `evalBraWedge_braWedge_ketTensor`, `projectedWedgePairing_eq_gramInner`,
  `projectedWedgePairing_eq_gramNormSq`, `projectedWedgePairing_nonneg`, `gramNormSq_comp_perm`,
  `projectedWedgePairing_comp_perm`: exterior `r`-form expansion, permutation invariance, and
  Gram determinant evaluation.
- `projectedWedgePairing_eq_principalMinor`, `higherOrderVolumeSq_cast_eq_principalMinorSum`,
  `IsHermitian.principalMinorSum_eq_esymm`, `higherOrderVolumeSq_eq_esymm`,
  `higherOrderVolumeSq_eq_zero_of_card_lt`, `higherOrderVolumeSq_zero`,
  `higherOrderVolumeSq_one`, `higherOrderVolumeSq_one_of_isNormalizedState`:
  collective higher-order volumes, principal minors, and elementary symmetric polynomials.
- `entanglementMeasureQ2_eq_half_one_sub_exp_neg_renyiTwo`,
  `entanglementMeasureQ2_eq_esymm_two`, `entanglementMeasureQ2_eq_sum_lt`,
  `entanglementMeasureQ2_eq_principalMinorSum_two`,
  `entanglementMeasureQ2_eq_sum_pairMinor_reducedDensityMatrix`,
  `entanglementMeasureQ2_eq_sum_pairMinor_gram`,
  `entanglementMeasureQ2_eq_higherOrderVolumeSq_two`: full identity chain for `Q̃_M^(2)`.
- `reducedDensityMatrix_congr_bR`, `reducedDensityMatrix_reindex`,
  `reducedDensityMatrix_eq_conj_of_orthonormalBasis`, `higherOrderVolumeSq_reindex`,
  `higherOrderVolumeSq_eq_of_orthonormalBasis`: basis-reindexing and unitary basis
  independence of `ρ_M` and `|v_r|²`.

## Source correspondence

- `MainV3.tex` (`arXiv:2409.17236v1`, lines 284–366):
  - Line 286 & 348 (arbitrary orthonormal bases / basis invariance):
    `reducedDensityMatrix_congr_bR`, `reducedDensityMatrix_reindex`,
    `reducedDensityMatrix_eq_conj_of_orthonormalBasis`, `higherOrderVolumeSq_reindex`,
    `higherOrderVolumeSq_eq_of_orthonormalBasis`.
  - Line 295 (`ρ_M = ∑ i, |i ψ⟩⟨i ψ|`): `reducedDensityMatrix_eq_sum_projectedM`.
  - Eq.: `renyiTwoEntropy_eq_neg_log_purity`,
    `exp_neg_renyiTwoEntropy_eq_purity`, `one_sub_exp_neg_renyiTwoEntropy_eq_linearEntropy`,
    `linearEntropy_eq_one_sub_sum_sq_eigenvalues`, `linearEntropy_eq_two_mul_esymm_two`,
    `linearEntropy_eq_two_mul_sum_lt`.
  - Eq.: `braWedge_two_swap`, `braWedge_two_eq_sub`.
  - Eq.: `braWedge_eq_sum_perm`, `braWedge_comp_perm`.
  - Eq.: `evalBraWedge_braWedge_ketTensor`,
    `projectedWedgePairing_eq_gramNormSq`, `projectedWedgePairing_nonneg`, `gramNormSq_comp_perm`.
  - Eqs.,: `projectedWedgePairing_eq_principalMinor`,
    `higherOrderVolumeSq_cast_eq_principalMinorSum`.
  - Eq.: `IsHermitian.principalMinorSum_eq_esymm`,
    `higherOrderVolumeSq_eq_esymm`, `higherOrderVolumeSq_eq_zero_of_card_lt`,
    `higherOrderVolumeSq_zero`, `higherOrderVolumeSq_one`.
  - Eq.: `entanglementMeasureQ2_eq_half_one_sub_exp_neg_renyiTwo`,
    `entanglementMeasureQ2_eq_esymm_two`, `entanglementMeasureQ2_eq_sum_lt`,
    `entanglementMeasureQ2_eq_principalMinorSum_two`,
    `entanglementMeasureQ2_eq_sum_pairMinor_reducedDensityMatrix`,
    `entanglementMeasureQ2_eq_sum_pairMinor_gram`,
    `entanglementMeasureQ2_eq_higherOrderVolumeSq_two`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_17236

open scoped InnerProductSpace ComplexOrder TensorProduct Matrix

/-! ### Linear Entropy, Rényi-2 Entropy, and Eigenvalue Pairs -/

section LinearAndRenyiEntropy

variable {HM HR : Type*} [NormedAddCommGroup HM] [InnerProductSpace ℂ HM]
  [NormedAddCommGroup HR] [InnerProductSpace ℂ HR]
variable {MIdx RIdx : Type*} [Fintype MIdx] [Fintype RIdx]

/-- Coordinate expansion of the reduced density matrix `ρ_M` as the sum over the environment basis
of rank-one outer products `|i ψ⟩⟨i ψ|` of the projected subsystem vectors. -/
theorem reducedDensityMatrix_eq_sum_projectedM (bM : OrthonormalBasis MIdx ℂ HM)
    (bR : OrthonormalBasis RIdx ℂ HR) (ψ : HM ⊗[ℂ] HR) :
    reducedDensityMatrix bM bR ψ =
      ∑ i : RIdx, Matrix.pureVecDensity fun j ↦ ⟪bM j, projectedM (bR i) ψ⟫_ℂ := by
  ext j₁ j₂
  rw [reducedDensityMatrix_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.pureVecDensity_apply, inner_projectedM, inner_projectedM]

/-- The second-order Rényi entropy equals `-Real.log ρ.purity`. -/
theorem renyiTwoEntropy_eq_neg_log_purity (ρ : Matrix MIdx MIdx ℂ) :
    renyiTwoEntropy ρ = -Real.log ρ.purity :=
  renyiTwoEntropy_def ρ

/-- The general order-`α` Rényi entropy evaluated at `α = 2` agrees with `renyiTwoEntropy` for any
Hermitian matrix `ρ`. -/
theorem renyiOrderEntropy_two_eq_renyiTwoEntropy [DecidableEq MIdx] {ρ : Matrix MIdx MIdx ℂ}
    (hρ : ρ.IsHermitian) :
    renyiOrderEntropy 2 ρ = renyiTwoEntropy ρ := by
  have hfn : (fun t : ℝ ↦ t ^ (2 : ℝ)) = (fun t : ℝ ↦ t ^ (2 : ℕ)) := funext Real.rpow_two
  have hsa : IsSelfAdjoint ρ := hρ.eq
  have hcfc : cfc (fun t : ℝ ↦ t ^ (2 : ℝ)) ρ = ρ * ρ := by
    rw [hfn, cfc_pow_id (R := ℝ) ρ 2 hsa, sq]
  rw [renyiOrderEntropy_def, renyiTwoEntropy_def, hcfc, ← Matrix.purity_apply]
  norm_num

/-- Every density matrix has strictly positive purity. -/
theorem purity_pos_of_isDensityMatrix {ρ : Matrix MIdx MIdx ℂ} (hρ : ρ.IsDensityMatrix) :
    0 < ρ.purity := by
  have : Nonempty MIdx := hρ.nonempty
  have hpos : (0 : ℝ) < (Fintype.card MIdx : ℝ)⁻¹ :=
    inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  exact lt_of_lt_of_le hpos hρ.inv_card_le_purity

/-- For a density matrix `ρ`, `exp (-H^(2)(ρ))` equals the purity `ρ.purity`. -/
theorem exp_neg_renyiTwoEntropy_eq_purity {ρ : Matrix MIdx MIdx ℂ} (hρ : ρ.IsDensityMatrix) :
    Real.exp (-renyiTwoEntropy ρ) = ρ.purity := by
  rw [renyiTwoEntropy_def, neg_neg, Real.exp_log (purity_pos_of_isDensityMatrix hρ)]

/-- For a density matrix `ρ`, `1 - exp (-H^(2)(ρ))` equals the linear entropy
`ρ.linearEntropy`. -/
theorem one_sub_exp_neg_renyiTwoEntropy_eq_linearEntropy {ρ : Matrix MIdx MIdx ℂ}
    (hρ : ρ.IsDensityMatrix) :
    1 - Real.exp (-renyiTwoEntropy ρ) = ρ.linearEntropy := by
  rw [exp_neg_renyiTwoEntropy_eq_purity hρ, Matrix.linearEntropy_def]

/-- For a Hermitian matrix `ρ`, the linear entropy equals `1 - ∑ j, λ_j ^ 2`. -/
theorem linearEntropy_eq_one_sub_sum_sq_eigenvalues [DecidableEq MIdx] {ρ : Matrix MIdx MIdx ℂ}
    (hρ : ρ.IsHermitian) :
    ρ.linearEntropy = 1 - ∑ j, hρ.eigenvalues j ^ 2 := by
  rw [Matrix.linearEntropy_def, hρ.purity_eq_sum_sq_eigenvalues]

private lemma sum_powersetCard_two_eq_sum_lt {ι G : Type*} [Fintype ι] [LinearOrder ι]
    [AddCommMonoid G] (g : Finset ι → G) :
    ∑ s ∈ Finset.univ.powersetCard 2, g s =
      ∑ p ∈ (Finset.univ : Finset (ι × ι)) with p.1 < p.2, g {p.1, p.2} := by
  symm
  refine Finset.sum_bij (fun p _ ↦ {p.1, p.2}) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ h ↦ ?_)
    (fun s hs ↦ ?_) (fun _ _ ↦ rfl)
  · have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hlt.ne⟩
  · have hlt₁ : p₁.1 < p₁.2 := (Finset.mem_filter.mp hp₁).2
    have hlt₂ : p₂.1 < p₂.2 := (Finset.mem_filter.mp hp₂).2
    have hm₁ : p₁.1 ∈ ({p₂.1, p₂.2} : Finset ι) := by
      rw [← h]; exact Finset.mem_insert_self _ _
    have hm₂ : p₂.1 ∈ ({p₁.1, p₁.2} : Finset ι) := by
      rw [h]; exact Finset.mem_insert_self _ _
    have hn₁ : p₁.2 ∈ ({p₂.1, p₂.2} : Finset ι) := by
      rw [← h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hn₂ : p₂.2 ∈ ({p₁.1, p₁.2} : Finset ι) := by
      rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm₁ hm₂ hn₁ hn₂
    rcases hm₁ with h₁ | h₁ <;> rcases hm₂ with h₂ | h₂ <;>
      rcases hn₁ with h₃ | h₃ <;> rcases hn₂ with h₄ | h₄ <;>
      ext <;> order
  · rcases Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hs).2 with ⟨a, b, hab, rfl⟩
    rcases lt_or_gt_of_ne hab with hlt | hlt
    · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
    · exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, Finset.pair_comm b a⟩

private lemma esymm_two_eq_sum_lt {ι : Type*} [Fintype ι] [LinearOrder ι] (f : ι → ℝ) :
    (Finset.univ.val.map f).esymm 2 =
      ∑ p ∈ (Finset.univ : Finset (ι × ι)) with p.1 < p.2, f p.1 * f p.2 := by
  rw [Finset.esymm_map_val, sum_powersetCard_two_eq_sum_lt]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  exact Finset.prod_pair (Finset.mem_filter.mp hp).2.ne

private lemma sq_sum_eq_sum_sq_add_two_mul_sum_lt {ι : Type*} [Fintype ι] [LinearOrder ι]
    (f : ι → ℝ) :
    (∑ j, f j) ^ 2 =
      ∑ j, f j ^ 2 +
        2 * ∑ p ∈ (Finset.univ : Finset (ι × ι)) with p.1 < p.2, f p.1 * f p.2 := by
  rw [sq, Finset.sum_mul_sum, TauCeti.sum_symmetric_pairs (fun i j ↦ f i * f j)
    (fun i j ↦ mul_comm _ _)]
  simp_rw [← sq, nsmul_eq_mul, Nat.cast_ofNat]
  congr 2
  exact (Finset.sum_subtype (Finset.univ.filter fun p : ι × ι ↦ p.1 < p.2)
    (fun p ↦ by simp) (fun p ↦ f p.1 * f p.2)).symm

private lemma sq_sum_eq_sum_sq_add_two_mul_esymm_two {ι : Type*} [Fintype ι] (f : ι → ℝ) :
    (∑ j, f j) ^ 2 = ∑ j, f j ^ 2 + 2 * (Finset.univ.val.map f).esymm 2 := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have hsum : ∑ j, f j = ∑ k, f (e.symm k) := (Equiv.sum_comp e.symm f).symm
  have hsq : ∑ j, f j ^ 2 = ∑ k, f (e.symm k) ^ 2 :=
    (Equiv.sum_comp e.symm (fun j ↦ f j ^ 2)).symm
  have hes : (Finset.univ.val.map f).esymm 2 =
      (Finset.univ.val.map (fun k ↦ f (e.symm k))).esymm 2 := by
    have hcomp : (fun k ↦ f (e.symm k)) = f ∘ e.symm := rfl
    have hval : (Finset.univ : Finset (Fin (Fintype.card ι))).val.map e.symm =
        (Finset.univ : Finset ι).val := by
      simp
    rw [hcomp, ← Multiset.map_map, hval]
  rw [hsum, hsq, hes, sq_sum_eq_sum_sq_add_two_mul_sum_lt,
    ← esymm_two_eq_sum_lt (fun k ↦ f (e.symm k))]

private lemma sum_eigenvalues_of_isDensityMatrix [DecidableEq MIdx] {ρ : Matrix MIdx MIdx ℂ}
    (hρ : ρ.IsDensityMatrix) :
    ∑ j, hρ.isHermitian.eigenvalues j = 1 := by
  have htr := congrArg Complex.re hρ.isHermitian.trace_eq_sum_eigenvalues
  have hre : ρ.trace.re = 1 := by rw [hρ.trace, Complex.one_re]
  rw [hre, Complex.re_sum] at htr
  simpa using htr.symm

/-- For a density matrix `ρ`, its linear entropy equals `2 * e_2(λ)`, twice the second elementary
symmetric polynomial of its eigenvalues. -/
theorem linearEntropy_eq_two_mul_esymm_two [DecidableEq MIdx] {ρ : Matrix MIdx MIdx ℂ}
    (hρ : ρ.IsDensityMatrix) :
    ρ.linearEntropy = 2 * (Finset.univ.val.map hρ.isHermitian.eigenvalues).esymm 2 := by
  rw [linearEntropy_eq_one_sub_sum_sq_eigenvalues hρ.isHermitian]
  have hsq := sq_sum_eq_sum_sq_add_two_mul_esymm_two hρ.isHermitian.eigenvalues
  rw [sum_eigenvalues_of_isDensityMatrix hρ, one_pow] at hsq
  linarith

/-- For a density matrix `ρ` on a linearly ordered index type, its linear entropy equals
`2 * ∑ j₁ < j₂, λ_{j₁} * λ_{j₂}`. -/
theorem linearEntropy_eq_two_mul_sum_lt [LinearOrder MIdx] {ρ : Matrix MIdx MIdx ℂ}
    (hρ : ρ.IsDensityMatrix) :
    ρ.linearEntropy =
      2 * ∑ p ∈ (Finset.univ : Finset (MIdx × MIdx)) with p.1 < p.2,
        hρ.isHermitian.eigenvalues p.1 * hρ.isHermitian.eigenvalues p.2 := by
  rw [linearEntropy_eq_two_mul_esymm_two hρ, esymm_two_eq_sum_lt]

end LinearAndRenyiEntropy

/-! ### Exterior `r`-Forms, Antisymmetry, and Gram Pairing -/

section ExteriorAndGram

variable {HM HR : Type*} [NormedAddCommGroup HM] [InnerProductSpace ℂ HM]
  [NormedAddCommGroup HR] [InnerProductSpace ℂ HR]
variable {MIdx : Type*} [Fintype MIdx]

/-- Expansion of the exterior `r`-form `braWedge r v` in `⨂[ℂ]^r (Dual ℂ HR)` as an alternating
sum over permutations of `Fin r`. -/
theorem braWedge_eq_sum_perm (r : ℕ) (v : Fin r → HR) :
    braWedge r v =
      ∑ σ : Equiv.Perm (Fin r),
        Equiv.Perm.sign σ • PiTensorProduct.tprod ℂ (fun k ↦ braDual (v (σ k))) := by
  rw [braWedge_def, exteriorPower.toTensorPower_apply_ιMulti]

/-- Permuting the vectors of `braWedge r v` multiplies the `r`-form by
`(Equiv.Perm.sign σ : ℂ)`. -/
theorem braWedge_comp_perm (r : ℕ) (v : Fin r → HR) (σ : Equiv.Perm (Fin r)) :
    braWedge r (v ∘ σ) = (Equiv.Perm.sign σ : ℂ) • braWedge r v := by
  rw [braWedge_def, braWedge_def]
  have hfun : (fun k ↦ braDual ((v ∘ σ) k)) = (fun k ↦ braDual (v k)) ∘ σ := rfl
  rw [hfun, (exteriorPower.ιMulti ℂ r).map_perm _ σ, Units.smul_def,
    ← Int.cast_smul_eq_zsmul ℂ, map_smul]

/-- Swapping the two arguments of a `2`-form `braWedge 2 v` negates it. -/
theorem braWedge_two_swap (v : Fin 2 → HR) :
    braWedge 2 (v ∘ Equiv.swap 0 1) = -braWedge 2 v := by
  rw [braWedge_comp_perm, Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)]
  simp

/-- Explicit `2`-form expansion `⟨v₀| ∧ ⟨v₁| = ⟨v₀| ⊗ ⟨v₁| - ⟨v₁| ⊗ ⟨v₀|`. -/
theorem braWedge_two_eq_sub (v : Fin 2 → HR) :
    braWedge 2 v =
      PiTensorProduct.tprod ℂ (fun k ↦ braDual (v k)) -
        PiTensorProduct.tprod ℂ (fun k ↦ braDual (v (Equiv.swap 0 1 k))) := by
  rw [braWedge_eq_sum_perm]
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  rw [huniv, Finset.sum_pair (by decide : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1)]
  simp [Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1), sub_eq_add_neg]

/-- Evaluation of the exterior `r`-form `braWedge r ν` on the pure ket tensor `ketTensor r μ`
equals the Gram determinant `gramInner r ν μ = det (⟨ν_i | μ_j⟩)`. -/
theorem evalBraWedge_braWedge_ketTensor (r : ℕ) (ν μ : Fin r → HR) :
    evalBraWedge r (braWedge r ν) (ketTensor r μ) = gramInner r ν μ := by
  rw [evalBraWedge_def, braWedge_eq_sum_perm, ketTensor_def, map_sum, LinearMap.sum_apply,
    gramInner_def, Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Units.smul_def, ← Int.cast_smul_eq_zsmul ℂ, map_smul, LinearMap.smul_apply,
    TensorPower.pairingDual_tprod_tprod, Int.cast_smul_eq_zsmul, ← Units.smul_def]
  congr 1
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [braDual_apply, Matrix.of_apply]

/-- The projected wedge pairing equals `gramInner r` on the projected vectors `|a_k ψ⟩`. -/
theorem projectedWedgePairing_eq_gramInner (bM : OrthonormalBasis MIdx ℂ HM)
    (ψ : HM ⊗[ℂ] HR) {r : ℕ} (a : Fin r → MIdx) :
    projectedWedgePairing bM ψ a =
      gramInner r (fun k ↦ projectedR (bM (a k)) ψ) (fun k ↦ projectedR (bM (a k)) ψ) := by
  rw [projectedWedgePairing_def, evalBraWedge_braWedge_ketTensor]

/-- The projected wedge pairing equals the squared Gram norm `gramNormSq` coerced to `ℂ`. -/
theorem projectedWedgePairing_eq_gramNormSq (bM : OrthonormalBasis MIdx ℂ HM)
    (ψ : HM ⊗[ℂ] HR) {r : ℕ} (a : Fin r → MIdx) :
    projectedWedgePairing bM ψ a =
      (gramNormSq r (fun k ↦ projectedR (bM (a k)) ψ) : ℂ) := by
  rw [projectedWedgePairing_eq_gramInner, gramNormSq_def, gramInner_self_eq_det_gram]
  have hdet : 0 ≤ (Matrix.gram ℂ (fun k ↦ projectedR (bM (a k)) ψ)).det :=
    (Matrix.posSemidef_gram ℂ _).det_nonneg
  rcases Complex.nonneg_iff.mp hdet with ⟨_, him⟩
  exact Complex.ext rfl him.symm

/-- The real part of the projected wedge pairing equals `gramNormSq`. -/
theorem re_projectedWedgePairing_eq_gramNormSq (bM : OrthonormalBasis MIdx ℂ HM)
    (ψ : HM ⊗[ℂ] HR) {r : ℕ} (a : Fin r → MIdx) :
    (projectedWedgePairing bM ψ a).re = gramNormSq r (fun k ↦ projectedR (bM (a k)) ψ) := by
  rw [projectedWedgePairing_eq_gramNormSq, Complex.ofReal_re]

/-- The imaginary part of `projectedWedgePairing bM ψ a` vanishes. -/
theorem projectedWedgePairing_im_eq_zero (bM : OrthonormalBasis MIdx ℂ HM)
    (ψ : HM ⊗[ℂ] HR) {r : ℕ} (a : Fin r → MIdx) :
    (projectedWedgePairing bM ψ a).im = 0 := by
  rw [projectedWedgePairing_eq_gramNormSq, Complex.ofReal_im]

/-- The real part of `projectedWedgePairing bM ψ a` is nonnegative. -/
theorem projectedWedgePairing_nonneg (bM : OrthonormalBasis MIdx ℂ HM)
    (ψ : HM ⊗[ℂ] HR) {r : ℕ} (a : Fin r → MIdx) :
    0 ≤ (projectedWedgePairing bM ψ a).re := by
  rw [re_projectedWedgePairing_eq_gramNormSq]
  exact gramNormSq_nonneg r _

/-- Permutation invariance of the squared Gram norm `gramNormSq r ν`. -/
theorem gramNormSq_comp_perm (r : ℕ) (ν : Fin r → HR) (σ : Equiv.Perm (Fin r)) :
    gramNormSq r (ν ∘ σ) = gramNormSq r ν := by
  rw [gramNormSq_def, gramNormSq_def, gramInner_self_eq_det_gram, gramInner_self_eq_det_gram]
  have hsub : Matrix.gram ℂ (ν ∘ σ) = Matrix.reindex σ.symm σ.symm (Matrix.gram ℂ ν) := by
    ext i j
    simp [Matrix.gram_apply]
  rw [hsub, Matrix.det_reindex_self]

/-- Permutation invariance of `projectedWedgePairing bM ψ a` under reindexing `a ∘ σ`. -/
theorem projectedWedgePairing_comp_perm (bM : OrthonormalBasis MIdx ℂ HM)
    (ψ : HM ⊗[ℂ] HR) {r : ℕ} (a : Fin r → MIdx) (σ : Equiv.Perm (Fin r)) :
    projectedWedgePairing bM ψ (a ∘ σ) = projectedWedgePairing bM ψ a := by
  rw [projectedWedgePairing_eq_gramNormSq, projectedWedgePairing_eq_gramNormSq]
  have hfun : (fun k ↦ projectedR (bM ((a ∘ σ) k)) ψ) =
      (fun k ↦ projectedR (bM (a k)) ψ) ∘ σ := rfl
  rw [hfun, gramNormSq_comp_perm]

end ExteriorAndGram

/-! ### Higher-Order Volumes, Principal Minor Sums, and Elementary Symmetric Polynomials -/

section VolumesMinorsAndESPs

variable {HM HR : Type*} [NormedAddCommGroup HM] [InnerProductSpace ℂ HM]
  [NormedAddCommGroup HR] [InnerProductSpace ℂ HR]
variable {MIdx RIdx : Type*} [Fintype MIdx] [Fintype RIdx]

private lemma projectedWedgePairing_eq_principalMinor_emb [DecidableEq MIdx]
    (bM : OrthonormalBasis MIdx ℂ HM) (bR : OrthonormalBasis RIdx ℂ HR)
    (ψ : HM ⊗[ℂ] HR) {r : ℕ} (a : Fin r ↪ MIdx) :
    projectedWedgePairing bM ψ a =
      (reducedDensityMatrix bM bR ψ).principalMinor (Finset.univ.map a) := by
  rw [projectedWedgePairing_eq_gramInner, gramInner_self_eq_det_gram]
  have hgram : Matrix.gram ℂ (fun k ↦ projectedR (bM (a k)) ψ) =
      (Matrix.gram ℂ (fun j ↦ projectedR (bM j) ψ)).submatrix a a := by
    ext k₁ k₂
    simp [Matrix.gram_apply]
  rw [hgram, ← Matrix.principalMinor_univ, Matrix.principalMinor_submatrix,
    ← reducedDensityMatrix_transpose_eq_gram bM bR ψ, Matrix.principalMinor_transpose]

/-- Each summand `projectedWedgePairing bM ψ a` equals the principal minor of
`reducedDensityMatrix bM bR ψ` on the image `Finset.univ.map a.toEmbedding`. -/
theorem projectedWedgePairing_eq_principalMinor [LinearOrder MIdx]
    (bM : OrthonormalBasis MIdx ℂ HM) (bR : OrthonormalBasis RIdx ℂ HR)
    (ψ : HM ⊗[ℂ] HR) {r : ℕ} (a : Fin r ↪o MIdx) :
    projectedWedgePairing bM ψ a =
      (reducedDensityMatrix bM bR ψ).principalMinor (Finset.univ.map a.toEmbedding) :=
  projectedWedgePairing_eq_principalMinor_emb bM bR ψ a.toEmbedding

omit [Fintype MIdx] in
/-- Every principal minor of a positive semidefinite complex matrix has zero imaginary part. -/
theorem principalMinor_im_eq_zero_of_posSemidef [DecidableEq MIdx]
    {A : Matrix MIdx MIdx ℂ} (hA : A.PosSemidef) (s : Finset MIdx) :
    (A.principalMinor s).im = 0 := by
  rw [Matrix.principalMinor_def]
  have hdet : 0 ≤ (A.submatrix (Subtype.val : s → MIdx) Subtype.val).det :=
    (hA.submatrix Subtype.val).det_nonneg
  exact (Complex.nonneg_iff.mp hdet).2.symm

omit [Fintype MIdx] in
/-- Every principal minor of a positive semidefinite complex matrix has nonnegative real part. -/
theorem principalMinor_re_nonneg_of_posSemidef [DecidableEq MIdx]
    {A : Matrix MIdx MIdx ℂ} (hA : A.PosSemidef) (s : Finset MIdx) :
    0 ≤ (A.principalMinor s).re := by
  rw [Matrix.principalMinor_def]
  have hdet : 0 ≤ (A.submatrix (Subtype.val : s → MIdx) Subtype.val).det :=
    (hA.submatrix Subtype.val).det_nonneg
  exact (Complex.nonneg_iff.mp hdet).1

/-- Every order-`r` principal minor sum of a positive semidefinite complex matrix has zero
imaginary part. -/
theorem principalMinorSum_im_eq_zero_of_posSemidef [DecidableEq MIdx]
    {A : Matrix MIdx MIdx ℂ} (hA : A.PosSemidef) (r : ℕ) :
    (A.principalMinorSum r).im = 0 := by
  rw [Matrix.principalMinorSum_def, Complex.im_sum]
  exact Finset.sum_eq_zero fun s _ ↦ principalMinor_im_eq_zero_of_posSemidef hA s

/-- Every order-`r` principal minor sum of a positive semidefinite complex matrix has nonnegative
real part. -/
theorem principalMinorSum_re_nonneg_of_posSemidef [DecidableEq MIdx]
    {A : Matrix MIdx MIdx ℂ} (hA : A.PosSemidef) (r : ℕ) :
    0 ≤ (A.principalMinorSum r).re := by
  rw [Matrix.principalMinorSum_def, Complex.re_sum]
  exact Finset.sum_nonneg fun s _ ↦ principalMinor_re_nonneg_of_posSemidef hA s

/-- The collective `r`-th-order squared volume `(higherOrderVolumeSq bM ψ r : ℂ)` equals the
order-`r` principal minor sum `(reducedDensityMatrix bM bR ψ).principalMinorSum r`. -/
theorem higherOrderVolumeSq_cast_eq_principalMinorSum [LinearOrder MIdx]
    (bM : OrthonormalBasis MIdx ℂ HM) (bR : OrthonormalBasis RIdx ℂ HR)
    (ψ : HM ⊗[ℂ] HR) (r : ℕ) :
    (higherOrderVolumeSq bM ψ r : ℂ) = (reducedDensityMatrix bM bR ψ).principalMinorSum r := by
  rw [higherOrderVolumeSq_def, Complex.ofReal_sum, Matrix.principalMinorSum_def]
  refine Finset.sum_bij (fun a _ ↦ Finset.univ.map a.toEmbedding)
    (fun a _ ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by simp⟩)
    (fun a₁ _ a₂ _ h ↦ ?_) (fun s hs ↦ ?_) (fun a _ ↦ ?_)
  · let s := Finset.univ.map a₁.toEmbedding
    have hs : s.card = r := by simp [s]
    have ha₁ : a₁ = s.orderEmbOfFin hs :=
      Finset.orderEmbOfFin_unique' hs fun k ↦ Finset.mem_map_of_mem _ (Finset.mem_univ k)
    have ha₂ : a₂ = s.orderEmbOfFin hs :=
      Finset.orderEmbOfFin_unique' hs fun k ↦ by
        dsimp [s]
        rw [h]
        exact Finset.mem_map_of_mem _ (Finset.mem_univ k)
    rw [ha₁, ha₂]
  · have hs' : s.card = r := (Finset.mem_powersetCard.mp hs).2
    refine ⟨s.orderEmbOfFin hs', Finset.mem_univ _, ?_⟩
    ext x
    simp only [Finset.mem_map, Finset.mem_univ, RelEmbedding.coe_toEmbedding, true_and]
    change x ∈ Set.range (s.orderEmbOfFin hs') ↔ x ∈ s
    rw [Finset.range_orderEmbOfFin]
    exact Finset.mem_coe
  · rw [← projectedWedgePairing_eq_principalMinor bM bR ψ a]
    exact Complex.ext (Complex.ofReal_re _)
      (by rw [Complex.ofReal_im, projectedWedgePairing_im_eq_zero])

/-- Real-part form of `higherOrderVolumeSq_cast_eq_principalMinorSum`. -/
theorem higherOrderVolumeSq_eq_re_principalMinorSum [LinearOrder MIdx]
    (bM : OrthonormalBasis MIdx ℂ HM) (bR : OrthonormalBasis RIdx ℂ HR)
    (ψ : HM ⊗[ℂ] HR) (r : ℕ) :
    higherOrderVolumeSq bM ψ r = ((reducedDensityMatrix bM bR ψ).principalMinorSum r).re := by
  have h := congrArg Complex.re (higherOrderVolumeSq_cast_eq_principalMinorSum bM bR ψ r)
  rwa [Complex.ofReal_re] at h

private lemma esymm_map_ofReal (s : Multiset ℝ) (r : ℕ) :
    (s.map Complex.ofReal).esymm r = ((s.esymm r : ℝ) : ℂ) := by
  change (s.map Complex.ofRealHom).esymm r = Complex.ofRealHom (s.esymm r)
  simp only [Multiset.esymm, Multiset.powersetCard_map, Multiset.map_map, map_multiset_sum]
  congr 1
  refine Multiset.map_congr rfl fun t _ ↦ ?_
  exact (map_multiset_prod Complex.ofRealHom t).symm

/-- For any complex Hermitian matrix `A` and any `r : ℕ`, the order-`r` principal minor sum
`A.principalMinorSum r` equals the `r`-th elementary symmetric polynomial of its eigenvalues. -/
theorem IsHermitian.principalMinorSum_eq_esymm [DecidableEq MIdx] {A : Matrix MIdx MIdx ℂ}
    (hA : A.IsHermitian) (r : ℕ) :
    A.principalMinorSum r = (((Finset.univ.val.map hA.eigenvalues).esymm r : ℝ) : ℂ) := by
  by_cases hr : r ≤ Fintype.card MIdx
  · have hpm := Matrix.coeff_charpoly_sub_eq_neg_one_pow_mul_principalMinorSum A hr
    let s : Multiset ℂ := Finset.univ.val.map fun i ↦ (hA.eigenvalues i : ℂ)
    have hcard : s.card = Fintype.card MIdx := by simp [s]
    have hle : Fintype.card MIdx - r ≤ s.card := hcard.symm ▸ Nat.sub_le _ _
    have hchar : A.charpoly = (s.map fun t ↦ Polynomial.X - Polynomial.C t).prod := by
      rw [hA.charpoly_eq, Finset.prod_eq_multiset_prod, Multiset.map_map]
      rfl
    have hcoeff := Multiset.prod_X_sub_C_coeff s hle
    rw [← hchar, hcard, Nat.sub_sub_self hr] at hcoeff
    rw [hpm] at hcoeff
    have hm : s = (Finset.univ.val.map hA.eigenvalues).map Complex.ofReal := by
      simp [s, Multiset.map_map]
    rw [hm, esymm_map_ofReal] at hcoeff
    have hmul := congrArg ((-1 : ℂ) ^ r * ·) hcoeff
    have hneg : (-1 : ℂ) ^ r * (-1 : ℂ) ^ r = 1 := by rw [← mul_pow]; norm_num
    rwa [← mul_assoc, hneg, one_mul, ← mul_assoc, hneg, one_mul] at hmul
  · have hlt : Fintype.card MIdx < r := Nat.lt_of_not_le hr
    rw [Matrix.principalMinorSum_eq_zero_of_card_lt A hlt,
      Multiset.esymm_of_card_lt (by simpa using hlt), Complex.ofReal_zero]

/-- The collective `r`-th-order squared volume `|v_r|²` equals the `r`-th elementary symmetric
polynomial `e_r(λ)` of the eigenvalues of the reduced density matrix `ρ_M`. -/
theorem higherOrderVolumeSq_eq_esymm [LinearOrder MIdx]
    (bM : OrthonormalBasis MIdx ℂ HM) (bR : OrthonormalBasis RIdx ℂ HR)
    (ψ : HM ⊗[ℂ] HR) (r : ℕ) :
    higherOrderVolumeSq bM ψ r =
      (Finset.univ.val.map (isHermitian_reducedDensityMatrix bM bR ψ).eigenvalues).esymm r := by
  apply Complex.ofReal_injective
  rw [higherOrderVolumeSq_cast_eq_principalMinorSum bM bR ψ r,
    IsHermitian.principalMinorSum_eq_esymm (isHermitian_reducedDensityMatrix bM bR ψ) r]

/-- The collective `r`-th-order squared volume `higherOrderVolumeSq bM ψ r` is nonnegative. -/
theorem higherOrderVolumeSq_nonneg [LinearOrder MIdx]
    (bM : OrthonormalBasis MIdx ℂ HM) (ψ : HM ⊗[ℂ] HR) (r : ℕ) :
    0 ≤ higherOrderVolumeSq bM ψ r := by
  rw [higherOrderVolumeSq_def]
  exact Finset.sum_nonneg fun a _ ↦ projectedWedgePairing_nonneg bM ψ a

/-- For orders `r > Fintype.card MIdx`, `higherOrderVolumeSq bM ψ r` vanishes. -/
theorem higherOrderVolumeSq_eq_zero_of_card_lt [LinearOrder MIdx]
    (bM : OrthonormalBasis MIdx ℂ HM) (ψ : HM ⊗[ℂ] HR) {r : ℕ}
    (hr : Fintype.card MIdx < r) :
    higherOrderVolumeSq bM ψ r = 0 := by
  have hempty : IsEmpty (Fin r ↪o MIdx) :=
    ⟨fun a ↦ absurd (Fintype.card_le_of_injective a a.injective) (by simpa using hr)⟩
  rw [higherOrderVolumeSq_def, Finset.univ_eq_empty, Finset.sum_empty]

/-- At order `r = 0`, `higherOrderVolumeSq bM ψ 0 = 1`. -/
theorem higherOrderVolumeSq_zero [LinearOrder MIdx]
    (bM : OrthonormalBasis MIdx ℂ HM) (ψ : HM ⊗[ℂ] HR) :
    higherOrderVolumeSq bM ψ 0 = 1 := by
  have hunique : Unique (Fin 0 ↪o MIdx) :=
    ⟨⟨⟨⟨Fin.elim0, fun i ↦ Fin.elim0 i⟩, fun {i} ↦ Fin.elim0 i⟩⟩,
      fun a ↦ RelEmbedding.ext fun i ↦ Fin.elim0 i⟩
  rw [higherOrderVolumeSq_def, Fintype.sum_unique, projectedWedgePairing_eq_gramInner,
    gramInner_def, Matrix.det_isEmpty, Complex.one_re]

/-- At order `r = 1`, `higherOrderVolumeSq bM ψ 1 = ‖ψ‖ ^ 2`. -/
theorem higherOrderVolumeSq_one [LinearOrder MIdx]
    (bM : OrthonormalBasis MIdx ℂ HM) (bR : OrthonormalBasis RIdx ℂ HR)
    (ψ : HM ⊗[ℂ] HR) :
    higherOrderVolumeSq bM ψ 1 = ‖ψ‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [higherOrderVolumeSq_cast_eq_principalMinorSum bM bR ψ 1,
    Matrix.principalMinorSum_one, trace_reducedDensityMatrix]
  push_cast
  rfl

/-- For a normalized state `ψ`, `higherOrderVolumeSq bM ψ 1 = 1`. -/
theorem higherOrderVolumeSq_one_of_isNormalizedState [LinearOrder MIdx]
    (bM : OrthonormalBasis MIdx ℂ HM) (bR : OrthonormalBasis RIdx ℂ HR)
    {ψ : HM ⊗[ℂ] HR} (hψ : QuantumInformation.IsNormalizedState ψ) :
    higherOrderVolumeSq bM ψ 1 = 1 := by
  rw [higherOrderVolumeSq_one bM bR ψ,
    (QuantumInformation.isNormalizedState_iff ψ).mp hψ, one_pow]

end VolumesMinorsAndESPs

/-! ### Complete Chain for `Q̃_M^(2)` -/

section MeasureQ2

variable {HM HR : Type*} [NormedAddCommGroup HM] [InnerProductSpace ℂ HM]
  [NormedAddCommGroup HR] [InnerProductSpace ℂ HR]
variable {MIdx RIdx : Type*} [Fintype MIdx] [Fintype RIdx]

/-- For a normalized state `ψ`, `Q̃_M^(2)` equals `(1 / 2) * (1 - exp (-H^(2)(ρ_M)))`. -/
theorem entanglementMeasureQ2_eq_half_one_sub_exp_neg_renyiTwo
    (bM : OrthonormalBasis MIdx ℂ HM) (bR : OrthonormalBasis RIdx ℂ HR)
    {ψ : HM ⊗[ℂ] HR} (hψ : QuantumInformation.IsNormalizedState ψ) :
    entanglementMeasureQ2 bM bR ψ =
      (1 / 2 : ℝ) * (1 - Real.exp (-renyiTwoEntropy (reducedDensityMatrix bM bR ψ))) := by
  rw [entanglementMeasureQ2_def,
    one_sub_exp_neg_renyiTwoEntropy_eq_linearEntropy
      (isDensityMatrix_reducedDensityMatrix bM bR hψ)]

/-- For a normalized state `ψ`, `Q̃_M^(2)` equals the second elementary symmetric polynomial
`e_2(λ)` of the eigenvalues of `ρ_M`. -/
theorem entanglementMeasureQ2_eq_esymm_two [DecidableEq MIdx]
    (bM : OrthonormalBasis MIdx ℂ HM) (bR : OrthonormalBasis RIdx ℂ HR)
    {ψ : HM ⊗[ℂ] HR} (hψ : QuantumInformation.IsNormalizedState ψ) :
    entanglementMeasureQ2 bM bR ψ =
      (Finset.univ.val.map (isHermitian_reducedDensityMatrix bM bR ψ).eigenvalues).esymm 2 := by
  rw [entanglementMeasureQ2_def,
    linearEntropy_eq_two_mul_esymm_two (isDensityMatrix_reducedDensityMatrix bM bR hψ)]
  ring

/-- For a normalized state `ψ`, `Q̃_M^(2)` equals `∑ j₁ < j₂, λ_{j₁} * λ_{j₂}`. -/
theorem entanglementMeasureQ2_eq_sum_lt [LinearOrder MIdx]
    (bM : OrthonormalBasis MIdx ℂ HM) (bR : OrthonormalBasis RIdx ℂ HR)
    {ψ : HM ⊗[ℂ] HR} (hψ : QuantumInformation.IsNormalizedState ψ) :
    entanglementMeasureQ2 bM bR ψ =
      ∑ p ∈ (Finset.univ : Finset (MIdx × MIdx)) with p.1 < p.2,
        (isHermitian_reducedDensityMatrix bM bR ψ).eigenvalues p.1 *
          (isHermitian_reducedDensityMatrix bM bR ψ).eigenvalues p.2 := by
  rw [entanglementMeasureQ2_eq_esymm_two bM bR hψ, esymm_two_eq_sum_lt]

/-- For a normalized state `ψ`, `(Q̃_M^(2) : ℂ)` equals the order-`2` principal minor sum
`(reducedDensityMatrix bM bR ψ).principalMinorSum 2`. -/
theorem entanglementMeasureQ2_eq_principalMinorSum_two [DecidableEq MIdx]
    (bM : OrthonormalBasis MIdx ℂ HM) (bR : OrthonormalBasis RIdx ℂ HR)
    {ψ : HM ⊗[ℂ] HR} (hψ : QuantumInformation.IsNormalizedState ψ) :
    (entanglementMeasureQ2 bM bR ψ : ℂ) = (reducedDensityMatrix bM bR ψ).principalMinorSum 2 := by
  rw [entanglementMeasureQ2_eq_esymm_two bM bR hψ,
    IsHermitian.principalMinorSum_eq_esymm (isHermitian_reducedDensityMatrix bM bR ψ) 2]

/-- Real-part form of `entanglementMeasureQ2_eq_principalMinorSum_two`. -/
theorem entanglementMeasureQ2_eq_re_principalMinorSum_two [DecidableEq MIdx]
    (bM : OrthonormalBasis MIdx ℂ HM) (bR : OrthonormalBasis RIdx ℂ HR)
    {ψ : HM ⊗[ℂ] HR} (hψ : QuantumInformation.IsNormalizedState ψ) :
    entanglementMeasureQ2 bM bR ψ = ((reducedDensityMatrix bM bR ψ).principalMinorSum 2).re := by
  have h := congrArg Complex.re (entanglementMeasureQ2_eq_principalMinorSum_two bM bR hψ)
  rwa [Complex.ofReal_re] at h

private lemma principalMinor_pair_eq_pairMinor {ι R : Type*} [DecidableEq ι] [CommRing R]
    (A : Matrix ι ι R) {a b : ι} (hab : a ≠ b) :
    A.principalMinor {a, b} = A.pairMinor (a, b) (a, b) := by
  let s : Finset ι := {a, b}
  let e : Fin 2 ≃ s :=
    { toFun := fun i ↦ if i = 0 then ⟨a, Finset.mem_insert_self a {b}⟩
        else ⟨b, Finset.mem_insert_of_mem (Finset.mem_singleton_self b)⟩
      invFun := fun x ↦ if x.1 = a then 0 else 1
      left_inv := fun i ↦ by fin_cases i <;> simp [hab.symm]
      right_inv := fun x ↦ by
        rcases Finset.mem_insert.mp x.2 with hx | hx
        · exact Subtype.ext (by simp [hx])
        · rw [Finset.mem_singleton] at hx
          exact Subtype.ext (by simp [hx, hab.symm]) }
  rw [Matrix.principalMinor_def, ← Matrix.det_submatrix_equiv_self e]
  have hsub : (A.submatrix (Subtype.val : s → ι) Subtype.val).submatrix e e =
      Matrix.of ![![A a a, A a b], ![A b a, A b b]] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [e]
  rw [hsub, Matrix.det_fin_two, Matrix.pairMinor_eq]
  simp

/-- For a normalized state `ψ`, `(Q̃_M^(2) : ℂ)` equals the sum over `j₁ < j₂` of the `2 × 2`
principal minors of `reducedDensityMatrix bM bR ψ`. -/
theorem entanglementMeasureQ2_eq_sum_pairMinor_reducedDensityMatrix [LinearOrder MIdx]
    (bM : OrthonormalBasis MIdx ℂ HM) (bR : OrthonormalBasis RIdx ℂ HR)
    {ψ : HM ⊗[ℂ] HR} (hψ : QuantumInformation.IsNormalizedState ψ) :
    (entanglementMeasureQ2 bM bR ψ : ℂ) =
      ∑ p ∈ (Finset.univ : Finset (MIdx × MIdx)) with p.1 < p.2,
        (reducedDensityMatrix bM bR ψ).pairMinor p p := by
  rw [entanglementMeasureQ2_eq_principalMinorSum_two bM bR hψ, Matrix.principalMinorSum_def,
    sum_powersetCard_two_eq_sum_lt]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  exact principalMinor_pair_eq_pairMinor (reducedDensityMatrix bM bR ψ)
    (Finset.mem_filter.mp hp).2.ne

/-- For a normalized state `ψ`, `(Q̃_M^(2) : ℂ)` equals the sum over `j₁ < j₂` of the `2 × 2`
Gram minors `det (⟨j_a ψ | j_b ψ⟩)` of the projected vectors. -/
theorem entanglementMeasureQ2_eq_sum_pairMinor_gram [LinearOrder MIdx]
    (bM : OrthonormalBasis MIdx ℂ HM) (bR : OrthonormalBasis RIdx ℂ HR)
    {ψ : HM ⊗[ℂ] HR} (hψ : QuantumInformation.IsNormalizedState ψ) :
    (entanglementMeasureQ2 bM bR ψ : ℂ) =
      ∑ p ∈ (Finset.univ : Finset (MIdx × MIdx)) with p.1 < p.2,
        (Matrix.gram ℂ (fun j ↦ projectedR (bM j) ψ)).pairMinor p p := by
  rw [entanglementMeasureQ2_eq_sum_pairMinor_reducedDensityMatrix bM bR hψ]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← reducedDensityMatrix_transpose_eq_gram bM bR ψ, Matrix.pairMinor_transpose]

/-- For a normalized state `ψ`, `Q̃_M^(2)` equals the collective second-order squared volume
`higherOrderVolumeSq bM ψ 2`. -/
theorem entanglementMeasureQ2_eq_higherOrderVolumeSq_two [LinearOrder MIdx]
    (bM : OrthonormalBasis MIdx ℂ HM) (bR : OrthonormalBasis RIdx ℂ HR)
    {ψ : HM ⊗[ℂ] HR} (hψ : QuantumInformation.IsNormalizedState ψ) :
    entanglementMeasureQ2 bM bR ψ = higherOrderVolumeSq bM ψ 2 := by
  rw [entanglementMeasureQ2_eq_esymm_two bM bR hψ,
    higherOrderVolumeSq_eq_esymm bM bR ψ 2]

end MeasureQ2

/-! ### Basis-Reindexing and Unitary Basis Independence -/

section BasisInvariance

variable {HM HR : Type*} [NormedAddCommGroup HM] [InnerProductSpace ℂ HM]
  [NormedAddCommGroup HR] [InnerProductSpace ℂ HR]

/-- `reducedDensityMatrix bM bR ψ` is independent of the environment orthonormal basis `bR`. -/
theorem reducedDensityMatrix_congr_bR {MIdx RIdx RIdx' : Type*} [Fintype MIdx] [Fintype RIdx]
    [Fintype RIdx'] (bM : OrthonormalBasis MIdx ℂ HM) (bR : OrthonormalBasis RIdx ℂ HR)
    (bR' : OrthonormalBasis RIdx' ℂ HR) (ψ : HM ⊗[ℂ] HR) :
    reducedDensityMatrix bM bR ψ = reducedDensityMatrix bM bR' ψ := by
  ext j₁ j₂
  rw [reducedDensityMatrix_apply_eq_inner_projectedR,
    reducedDensityMatrix_apply_eq_inner_projectedR]

/-- Reindexing the subsystem basis `bM` by `e : MIdx ≃ MIdx'` reindexes `reducedDensityMatrix`. -/
theorem reducedDensityMatrix_reindex {MIdx MIdx' RIdx : Type*} [Fintype MIdx] [Fintype MIdx']
    [Fintype RIdx] (bM : OrthonormalBasis MIdx ℂ HM) (bR : OrthonormalBasis RIdx ℂ HR)
    (e : MIdx ≃ MIdx') (ψ : HM ⊗[ℂ] HR) :
    reducedDensityMatrix (bM.reindex e) bR ψ =
      Matrix.reindex e e (reducedDensityMatrix bM bR ψ) := by
  ext j₁ j₂
  rw [Matrix.reindex_apply, Matrix.submatrix_apply,
    reducedDensityMatrix_apply_eq_inner_projectedR,
    reducedDensityMatrix_apply_eq_inner_projectedR,
    OrthonormalBasis.reindex_apply, OrthonormalBasis.reindex_apply]

/-- Unitary change-of-basis conjugation for `reducedDensityMatrix` between any two orthonormal
bases `bM₁, bM₂` sharing index type `MIdx`. -/
theorem reducedDensityMatrix_eq_conj_of_orthonormalBasis {MIdx RIdx : Type*} [Fintype MIdx]
    [DecidableEq MIdx] [Fintype RIdx] (bM₁ bM₂ : OrthonormalBasis MIdx ℂ HM)
    (bR : OrthonormalBasis RIdx ℂ HR) (ψ : HM ⊗[ℂ] HR) :
    let U : Matrix MIdx MIdx ℂ := Matrix.of fun k j ↦ ⟪bM₁ k, bM₂ j⟫_ℂ
    Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      reducedDensityMatrix bM₂ bR ψ = Uᴴ * reducedDensityMatrix bM₁ bR ψ * U := by
  intro U
  have hUhU : Uᴴ * U = 1 := by
    ext j₁ j₂
    dsimp [U]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Complex.star_def,
      inner_conj_symm, Matrix.one_apply]
    rw [bM₁.sum_inner_mul_inner, bM₂.inner_eq_ite]
  have hUUh : U * Uᴴ = 1 := by
    ext k₁ k₂
    dsimp [U]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Complex.star_def,
      inner_conj_symm, Matrix.one_apply]
    rw [bM₂.sum_inner_mul_inner, bM₁.inner_eq_ite]
  refine ⟨hUhU, hUUh, ?_⟩
  ext j₁ j₂
  rw [Matrix.mul_apply]
  have hL :
      ∑ k₂ : MIdx, (Uᴴ * reducedDensityMatrix bM₁ bR ψ) j₁ k₂ * U k₂ j₂ =
        ∑ k₂ : MIdx, ∑ k₁ : MIdx,
          star ⟪bM₁ k₁, bM₂ j₁⟫_ℂ * ⟪bM₁ k₁, reducedDensityOp bR ψ (bM₁ k₂)⟫_ℂ *
            ⟪bM₁ k₂, bM₂ j₂⟫_ℂ := by
    refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
    simp only [U, Matrix.conjTranspose_apply, Matrix.of_apply,
      inner_reducedDensityOp_eq_reducedDensityMatrix]
  rw [hL]
  have hR : ⟪bM₂ j₁, reducedDensityOp bR ψ (bM₂ j₂)⟫_ℂ =
      ∑ k₂ : MIdx, ∑ k₁ : MIdx,
        star ⟪bM₁ k₁, bM₂ j₁⟫_ℂ * ⟪bM₁ k₁, reducedDensityOp bR ψ (bM₁ k₂)⟫_ℂ *
          ⟪bM₁ k₂, bM₂ j₂⟫_ℂ := by
    conv_lhs => rw [← bM₁.sum_repr' (bM₂ j₁), ← bM₁.sum_repr' (bM₂ j₂)]
    rw [map_sum, inner_sum]
    refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
    rw [map_smul, inner_smul_right, sum_inner, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
    rw [inner_smul_left, Complex.star_def]
    ring
  rw [← hR, inner_reducedDensityOp_eq_reducedDensityMatrix]

private lemma map_orderEmbOfFin_univ {α : Type*} [LinearOrder α] {r : ℕ}
    (s : Finset α) (hs : s.card = r) :
    Finset.univ.map (s.orderEmbOfFin hs).toEmbedding = s := by
  ext x
  simp only [Finset.mem_map, Finset.mem_univ, RelEmbedding.coe_toEmbedding, true_and]
  change x ∈ Set.range (s.orderEmbOfFin hs) ↔ x ∈ s
  rw [Finset.range_orderEmbOfFin]
  exact Finset.mem_coe

/-- Reindexing the subsystem basis `bM` by `e : MIdx ≃ MIdx'` leaves `higherOrderVolumeSq`
invariant (independent of the index ordering on `MIdx`). -/
theorem higherOrderVolumeSq_reindex {MIdx MIdx' : Type*} [Fintype MIdx] [Fintype MIdx']
    [LinearOrder MIdx] [LinearOrder MIdx'] (bM : OrthonormalBasis MIdx ℂ HM)
    (e : MIdx ≃ MIdx') (ψ : HM ⊗[ℂ] HR) (r : ℕ) :
    higherOrderVolumeSq (bM.reindex e) ψ r = higherOrderVolumeSq bM ψ r := by
  let embM (a : Fin r ↪o MIdx) : Finset MIdx := Finset.univ.map a.toEmbedding
  let embM' (a' : Fin r ↪o MIdx') : Finset MIdx' := Finset.univ.map a'.toEmbedding
  have hperm_pair : ∀ (a' : Fin r ↪o MIdx') (a : Fin r ↪o MIdx),
      embM a = (embM' a').map e.symm.toEmbedding →
      (projectedWedgePairing (bM.reindex e) ψ a').re = (projectedWedgePairing bM ψ a).re := by
    intro a' a hs_eq
    have hinj_a : Function.Injective a := a.injective
    have hinj_e : Function.Injective (fun k ↦ e.symm (a' k)) := e.symm.injective.comp a'.injective
    have hbij : ∀ k : Fin r, ∃! j : Fin r, a j = e.symm (a' k) := fun k ↦ by
      have hmem : e.symm (a' k) ∈ embM a := by
        rw [hs_eq]
        exact Finset.mem_map.mpr ⟨a' k, Finset.mem_map_of_mem _ (Finset.mem_univ k), rfl⟩
      rcases Finset.mem_map.mp hmem with ⟨j, _, hj⟩
      exact ⟨j, hj, fun j' hj' ↦ hinj_a (hj'.trans hj.symm)⟩
    let fσ : Fin r → Fin r := fun k ↦ (hbij k).choose
    have hfσ : ∀ k, a (fσ k) = e.symm (a' k) := fun k ↦ (hbij k).choose_spec.1
    have hfσ_inj : Function.Injective fσ := fun k₁ k₂ h ↦
      hinj_e ((hfσ k₁).symm.trans ((congrArg a h).trans (hfσ k₂)))
    let σ : Equiv.Perm (Fin r) :=
      Equiv.ofBijective fσ ((Fintype.bijective_iff_injective_and_card fσ).mpr ⟨hfσ_inj, rfl⟩)
    have hcomp : (fun k ↦ e.symm (a' k)) = a ∘ σ := funext fun k ↦ (hfσ k).symm
    have hfun : projectedWedgePairing (bM.reindex e) ψ a' =
        projectedWedgePairing bM ψ (fun k ↦ e.symm (a' k)) := by
      simp only [projectedWedgePairing_def, OrthonormalBasis.reindex_apply]
    rw [hfun, hcomp, projectedWedgePairing_comp_perm]
  rw [higherOrderVolumeSq_def, higherOrderVolumeSq_def]
  refine Finset.sum_bij (fun a' _ ↦
      ((embM' a').map e.symm.toEmbedding).orderEmbOfFin (by simp [embM']))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun a₁ _ a₂ _ h ↦ ?_)
    (fun a _ ↦ ?_)
    (fun a' _ ↦ ?_)
  · have hrange := congrArg (fun g : Fin r ↪o MIdx ↦ Set.range g) h
    simp only [Finset.range_orderEmbOfFin, Finset.coe_inj] at hrange
    have hmap : embM' a₁ = embM' a₂ := by
      ext y
      have hy : e.symm y ∈ (embM' a₁).map e.symm.toEmbedding ↔
          e.symm y ∈ (embM' a₂).map e.symm.toEmbedding := by rw [hrange]
      simpa only [Finset.mem_map, Equiv.coe_toEmbedding, e.symm.apply_eq_iff_eq, exists_eq_right]
        using hy
    have hcard₁ : (embM' a₁).card = r := by simp [embM']
    have ha₁ : a₁ = (embM' a₁).orderEmbOfFin hcard₁ :=
      Finset.orderEmbOfFin_unique' hcard₁ fun k ↦ Finset.mem_map_of_mem _ (Finset.mem_univ k)
    have ha₂ : a₂ = (embM' a₁).orderEmbOfFin hcard₁ :=
      Finset.orderEmbOfFin_unique' hcard₁ fun k ↦ by
        rw [hmap]; exact Finset.mem_map_of_mem _ (Finset.mem_univ k)
    exact ha₁.trans ha₂.symm
  · have hs : ((embM a).map e.toEmbedding).card = r := by simp [embM]
    refine ⟨((embM a).map e.toEmbedding).orderEmbOfFin hs, Finset.mem_univ _, ?_⟩
    have hset : (embM' (((embM a).map e.toEmbedding).orderEmbOfFin hs)).map e.symm.toEmbedding =
        embM a := by
      dsimp [embM']
      rw [map_orderEmbOfFin_univ]
      ext x
      simp
    symm
    exact Finset.orderEmbOfFin_unique' (by rw [hset]; simp [embM]) fun k ↦ by
      rw [hset]; exact Finset.mem_map_of_mem _ (Finset.mem_univ k)
  · refine hperm_pair a' _ ?_
    dsimp [embM]
    exact map_orderEmbOfFin_univ _ _

/-- Total collective squared volume `higherOrderVolumeSq bM ψ r` is independent of the choice of
orthonormal basis `bM` on subsystem `HM` (for any index types `MIdx₁, MIdx₂`). -/
theorem higherOrderVolumeSq_eq_of_orthonormalBasis
    [FiniteDimensional ℂ HR] {MIdx₁ MIdx₂ : Type*}
    [Fintype MIdx₁] [Fintype MIdx₂] [LinearOrder MIdx₁] [LinearOrder MIdx₂]
    (bM₁ : OrthonormalBasis MIdx₁ ℂ HM) (bM₂ : OrthonormalBasis MIdx₂ ℂ HM)
    (ψ : HM ⊗[ℂ] HR) (r : ℕ) :
    higherOrderVolumeSq bM₁ ψ r = higherOrderVolumeSq bM₂ ψ r := by
  classical
  have hcard : Fintype.card MIdx₁ = Fintype.card MIdx₂ := by
    have := Module.finrank_eq_card_basis bM₁.toBasis
    have := Module.finrank_eq_card_basis bM₂.toBasis
    omega
  let e : MIdx₂ ≃ MIdx₁ := Fintype.equivOfCardEq hcard.symm
  let bM₂' : OrthonormalBasis MIdx₁ ℂ HM := bM₂.reindex e
  have hreidx : higherOrderVolumeSq bM₂' ψ r = higherOrderVolumeSq bM₂ ψ r :=
    higherOrderVolumeSq_reindex bM₂ e ψ r
  rw [← hreidx]
  let bR := stdOrthonormalBasis ℂ HR
  obtain ⟨hUhU, hUUh, hconj⟩ :=
    reducedDensityMatrix_eq_conj_of_orthonormalBasis bM₁ bM₂' bR ψ
  let U : Matrix MIdx₁ MIdx₁ ℂ := Matrix.of fun k j ↦ ⟪bM₁ k, bM₂' j⟫_ℂ
  let P : (Matrix MIdx₁ MIdx₁ ℂ)ˣ := ⟨Uᴴ, U, hUhU, hUUh⟩
  apply Complex.ofReal_injective
  rw [higherOrderVolumeSq_cast_eq_principalMinorSum bM₁ bR ψ r,
    higherOrderVolumeSq_cast_eq_principalMinorSum bM₂' bR ψ r, hconj]
  exact (Matrix.principalMinorSum_units_conj P (reducedDensityMatrix bM₁ bR ψ) r).symm

end BasisInvariance

end Papers.arxiv_2409_17236
