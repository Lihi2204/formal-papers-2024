module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zarina Shermatova, "Transposed Poisson
   structures on the extended Schr\"odinger-Virasoro and the original deformative
   Schr\"odinger-Virasoro algebras", arXiv:2408.14160, https://arxiv.org/abs/2408.14160v1. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2408_14160/README.md.
-/

public import PaperLib.Algebra.TransposedPoisson.LieStructure
public import Papers.arxiv_2408_14160.DeformativeType1Homog

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# $\frac{1}{2}$-Derivations and Transposed Poisson Structures on $\widetilde{L_{\lambda,\mu}}^1$

Formalizes Section 3 (`main.tex:1034-1151`) for the type-1 central extensions
`DeformativeSV1 K lam mu` ($\widetilde{L_{\lambda,\mu}}^1$):

1. **Rigidity for `λ ≠ 1` (`main.tex:1034-1035`)**: every `(2 : K)⁻¹`-derivation is scalar
   (`sv1_forall_isDeltaDerivation_inv_two_of_ne_one`,
   `sv1_forall_isDeltaDerivation_inv_two_of_regime`), and every transposed Poisson structure is
   trivial (`sv1_not_isTransposedPoissonAlgebra_of_ne_one`,
   `sv1_not_isTransposedPoissonAlgebra_of_regime`).
2. **Classification of `2⁻¹`-derivations for `λ = 1` (`main.tex:1043-1055`,
   Theorem `\ref{maini2}`)**: full `iff` characterization (`sv1_isDeltaDerivation_inv_two_iff_one`)
   via `sv1Deriv K mu c α β` plus the explicit generator presentation `sv1_theorem_maini2`.
3. **Classification of transposed Poisson structures for `λ = 1` (`main.tex:1069-1151`)**:
   explicit commutative associative multiplication `sv1TPMul K mu α β`, `iff` classification
   (`sv1_isTransposedPoissonMul_iff`), nontriviality criterion
   (`isTransposedPoissonAlgebra_sv1TPMul_iff`), and the paper's generator-relation theorem
   (`sv1_theorem_tp`).

## Source correspondence

* `main.tex` (`arXiv:2408.14160v1`, Section 3, lines 1034–1151).
-/

public section

namespace Papers.arxiv_2408_14160

/-! ### 1. Rigidity for `λ ≠ 1` (`main.tex:1034-1035`) -/

section SV1Rigidity

variable {K : Type*} [Field K] [CharZero K] {lam mu : K}

/-- For `lam ≠ 1` with `(lam = -3 → μ ∉ 1/2 + ℤ)`, every `(2 : K)⁻¹`-derivation of
`DeformativeSV1 K lam mu` is a scalar multiple of `LinearMap.id` (`main.tex:1034-1035`). -/
theorem sv1_forall_isDeltaDerivation_inv_two_of_ne_one (hlam : lam ≠ 1)
    (hreg : lam = -3 → ∀ t : ℤ, mu ≠ (t : K) - (2 : K)⁻¹)
    (φ : DeformativeSV1 K lam mu →ₗ[K] DeformativeSV1 K lam mu)
    (hφ : LieAlgebra.IsDeltaDerivation ((2 : K)⁻¹) φ) :
    ∃ c : K, φ = c • LinearMap.id :=
  exists_eq_smul_id_of_gradeProj (sv1Grading K lam mu)
    (exists_finset_lieSpan_eq_top_SV1 K lam mu)
    (fun g hg ψ hψ ↦ by
      rcases Int.even_or_odd g with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · rw [show j + j = 2 * j by omega] at hψ
        exact (sv1_homog_even_of_ne_one hlam hψ).1 (by omega)
      · exact sv1_homog_odd_of_ne_one hlam hreg hψ)
    (fun ψ hψ ↦ by
      rw [show (0 : ℤ) = 2 * 0 by omega] at hψ
      exact (sv1_homog_even_of_ne_one hlam hψ).2 rfl)
    hφ

/-- Under `sv1Regime K lam mu` and `lam ≠ 1`, every `(2 : K)⁻¹`-derivation of
`DeformativeSV1 K lam mu` is a scalar multiple of `LinearMap.id` (`main.tex:1034-1035`). -/
theorem sv1_forall_isDeltaDerivation_inv_two_of_regime (hreg : sv1Regime K lam mu)
    (hlam : lam ≠ 1)
    (φ : DeformativeSV1 K lam mu →ₗ[K] DeformativeSV1 K lam mu)
    (hφ : LieAlgebra.IsDeltaDerivation ((2 : K)⁻¹) φ) :
    ∃ c : K, φ = c • LinearMap.id :=
  sv1_forall_isDeltaDerivation_inv_two_of_ne_one hlam
    (sv1_not_minus_three_half_int_of_regime hreg) φ hφ

/-- Full `iff` characterization of `(2 : K)⁻¹`-derivations on `DeformativeSV1 K lam mu` for
`lam ≠ 1` (`lam = -3 → μ ∉ 1/2 + ℤ`). -/
theorem sv1_isDeltaDerivation_inv_two_iff_of_ne_one (hlam : lam ≠ 1)
    (hreg : lam = -3 → ∀ t : ℤ, mu ≠ (t : K) - (2 : K)⁻¹)
    {φ : DeformativeSV1 K lam mu →ₗ[K] DeformativeSV1 K lam mu} :
    LieAlgebra.IsDeltaDerivation ((2 : K)⁻¹) φ ↔ ∃ c : K, φ = c • LinearMap.id :=
  ⟨sv1_forall_isDeltaDerivation_inv_two_of_ne_one hlam hreg φ, fun ⟨c, hc⟩ ↦ hc ▸
    LieAlgebra.IsDeltaDerivation.smul_id_of_two_mul_eq_one (mul_inv_cancel₀ two_ne_zero) c⟩

/-- Full `iff` characterization of `(2 : K)⁻¹`-derivations on `DeformativeSV1 K lam mu` under
`sv1Regime K lam mu` and `lam ≠ 1`. -/
theorem sv1_isDeltaDerivation_inv_two_iff_of_regime (hreg : sv1Regime K lam mu) (hlam : lam ≠ 1)
    {φ : DeformativeSV1 K lam mu →ₗ[K] DeformativeSV1 K lam mu} :
    LieAlgebra.IsDeltaDerivation ((2 : K)⁻¹) φ ↔ ∃ c : K, φ = c • LinearMap.id :=
  sv1_isDeltaDerivation_inv_two_iff_of_ne_one hlam
    (sv1_not_minus_three_half_int_of_regime hreg)

/-- Every transposed Poisson multiplication on `DeformativeSV1 K lam mu` vanishes when `lam ≠ 1`
and `(lam = -3 → μ ∉ 1/2 + ℤ)`. -/
theorem sv1_eq_zero_of_isTransposedPoissonMul_of_ne_one (hlam : lam ≠ 1)
    (hreg : lam = -3 → ∀ t : ℤ, mu ≠ (t : K) - (2 : K)⁻¹)
    {mul : DeformativeSV1 K lam mu →ₗ[K] DeformativeSV1 K lam mu →ₗ[K] DeformativeSV1 K lam mu}
    (hmul : LieAlgebra.IsTransposedPoissonMul mul) : mul = 0 :=
  eq_zero_of_isTransposedPoissonMul_of_nonabelian_of_forall_inv_two two_ne_zero
    (deformativeSV1_nonabelian K lam mu)
    (sv1_forall_isDeltaDerivation_inv_two_of_ne_one hlam hreg) hmul

/-- Every transposed Poisson multiplication on `DeformativeSV1 K lam mu` vanishes under
`sv1Regime K lam mu` and `lam ≠ 1`. -/
theorem sv1_eq_zero_of_isTransposedPoissonMul_of_regime (hreg : sv1Regime K lam mu)
    (hlam : lam ≠ 1)
    {mul : DeformativeSV1 K lam mu →ₗ[K] DeformativeSV1 K lam mu →ₗ[K] DeformativeSV1 K lam mu}
    (hmul : LieAlgebra.IsTransposedPoissonMul mul) : mul = 0 :=
  sv1_eq_zero_of_isTransposedPoissonMul_of_ne_one hlam
    (sv1_not_minus_three_half_int_of_regime hreg) hmul

/-- `DeformativeSV1 K lam mu` admits no nontrivial transposed Poisson algebra structure when
`lam ≠ 1` and `(lam = -3 → μ ∉ 1/2 + ℤ)`. -/
theorem sv1_not_isTransposedPoissonAlgebra_of_ne_one (hlam : lam ≠ 1)
    (hreg : lam = -3 → ∀ t : ℤ, mu ≠ (t : K) - (2 : K)⁻¹)
    (mul : DeformativeSV1 K lam mu →ₗ[K] DeformativeSV1 K lam mu →ₗ[K] DeformativeSV1 K lam mu) :
    ¬ LieAlgebra.IsTransposedPoissonAlgebra mul :=
  not_isTransposedPoissonAlgebra_of_forall_inv_two two_ne_zero
    (sv1_forall_isDeltaDerivation_inv_two_of_ne_one hlam hreg) mul

/-- `DeformativeSV1 K lam mu` admits no nontrivial transposed Poisson algebra structure under
`sv1Regime K lam mu` and `lam ≠ 1`. -/
theorem sv1_not_isTransposedPoissonAlgebra_of_regime (hreg : sv1Regime K lam mu) (hlam : lam ≠ 1)
    (mul : DeformativeSV1 K lam mu →ₗ[K] DeformativeSV1 K lam mu →ₗ[K] DeformativeSV1 K lam mu) :
    ¬ LieAlgebra.IsTransposedPoissonAlgebra mul :=
  sv1_not_isTransposedPoissonAlgebra_of_ne_one hlam
    (sv1_not_minus_three_half_int_of_regime hreg) mul

end SV1Rigidity

/-! ### 2. Classification of `2⁻¹`-Derivations for `λ = 1` (`main.tex:1043-1055`, `maini2`) -/

section SV1Derivations

section Helpers

private lemma finsupp_sum_smul_add_index {K M : Type*} [Semiring K] [AddCommMonoid M] [Module K M]
    (f₁ f₂ : ℤ →₀ K) (g : ℤ → M) :
    (f₁ + f₂).sum (fun j r ↦ r • g j) =
      f₁.sum (fun j r ↦ r • g j) + f₂.sum (fun j r ↦ r • g j) :=
  Finsupp.sum_add_index' (fun _ ↦ zero_smul K _) (fun _ _ _ ↦ add_smul _ _ _)

private lemma finsupp_sum_smul_mapDomain_add {K M : Type*} [Semiring K] [AddCommMonoid M]
    [Module K M] (f : ℤ →₀ K) (m : ℤ) (g : ℤ → M) :
    (f.mapDomain (· + m)).sum (fun t r ↦ r • g t) = f.sum (fun t r ↦ r • g (t + m)) :=
  Finsupp.sum_mapDomain_index (fun _ ↦ zero_smul K _) (fun _ _ _ ↦ add_smul _ _ _)

private lemma finsupp_sum_linearMap_apply {K M N : Type*} [CommSemiring K] [AddCommMonoid M]
    [AddCommMonoid N] [Module K M] [Module K N] (f : ℤ →₀ K) (g : ℤ → (M →ₗ[K] N)) (x : M) :
    (f.sum fun j r ↦ r • g j) x = f.sum (fun j r ↦ r • g j x) := by
  simp only [Finsupp.sum, LinearMap.sum_apply, LinearMap.smul_apply]

private lemma finsupp_finset_sum_apply {α β ι : Type*} [AddCommMonoid β]
    (s : Finset ι) (g : ι → α →₀ β) (a : α) : (∑ i ∈ s, g i) a = ∑ i ∈ s, g i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ h _ => simp [Finset.sum_insert h]

private lemma mapDomain_add_apply {K : Type*} [AddCommMonoid K] (f : ℤ →₀ K) (k m : ℤ) :
    f.mapDomain (· + k) m = f (m - k) := by
  simpa using Finsupp.mapDomain_apply' Set.univ (f := (· + k)) f (by simp)
    (fun _ _ _ _ ↦ add_right_cancel) (Set.mem_univ (m - k))

variable {K : Type*} [Field K] [CharZero K]

private lemma sum_dfM_modeM {mu : K} (f : ℤ →₀ K) (m k : ℤ) :
    (f.sum fun j r ↦ r • dfM (cocycleSV1 K 1 mu) (m + j)).modeM k = f (k - m) := by
  rw [Finsupp.sum, sum_modeM, finsupp_finset_sum_apply]
  rw [Finset.sum_eq_single (k - m)]
  · simp [show m + (k - m) = k by omega]
  · intro j _ hj; simp [show m + j ≠ k by omega]
  · intro hnot; simp [Finsupp.notMem_support_iff.mp hnot]

private lemma sum_dfM_modeM_add_one {mu : K} (f : ℤ →₀ K) (m k : ℤ) :
    (f.sum fun j r ↦ r • dfM (cocycleSV1 K 1 mu) (m + j + 1)).modeM k = f (k - m - 1) := by
  rw [Finsupp.sum, sum_modeM, finsupp_finset_sum_apply]
  rw [Finset.sum_eq_single (k - m - 1)]
  · simp [show m + (k - m - 1) + 1 = k by omega]
  · intro j _ hj; simp [show m + j + 1 ≠ k by omega]
  · intro hnot; simp [Finsupp.notMem_support_iff.mp hnot]

private lemma sum_dfM_modeM_zero {mu : K} (f : ℤ →₀ K) (k : ℤ) :
    (f.sum fun j r ↦ r • dfM (cocycleSV1 K 1 mu) j).modeM k = f k := by
  simpa using sum_dfM_modeM f 0 k

private lemma sum_dfY_modeY {mu : K} (f : ℤ →₀ K) (m k : ℤ) :
    (f.sum fun j r ↦ r • dfY (cocycleSV1 K 1 mu) (m + j)).modeY k = f (k - m) := by
  rw [Finsupp.sum, sum_modeY, finsupp_finset_sum_apply]
  rw [Finset.sum_eq_single (k - m)]
  · simp [show m + (k - m) = k by omega]
  · intro j _ hj; simp [show m + j ≠ k by omega]
  · intro hnot; simp [Finsupp.notMem_support_iff.mp hnot]

private lemma sum_dfY_modeY_zero {mu : K} (f : ℤ →₀ K) (k : ℤ) :
    (f.sum fun j r ↦ r • dfY (cocycleSV1 K 1 mu) j).modeY k = f k := by
  simpa using sum_dfY_modeY f 0 k

private lemma sum_dfM_modeL {mu : K} (f : ℤ →₀ K) (m : ℤ) :
    (f.sum fun j r ↦ r • dfM (cocycleSV1 K 1 mu) (m + j)).modeL = 0 := by
  rw [Finsupp.sum, sum_modeL]; simp

private lemma sum_dfM_modeL_zero {mu : K} (f : ℤ →₀ K) :
    (f.sum fun j r ↦ r • dfM (cocycleSV1 K 1 mu) j).modeL = 0 := by
  simpa using sum_dfM_modeL f 0

private lemma sum_dfM_modeY_fn {mu : K} (f : ℤ →₀ K) (h : ℤ → ℤ) :
    (f.sum fun j r ↦ r • dfM (cocycleSV1 K 1 mu) (h j)).modeY = 0 := by
  rw [Finsupp.sum, sum_modeY]; simp

private lemma sum_dfM_modeY {mu : K} (f : ℤ →₀ K) (m : ℤ) :
    (f.sum fun j r ↦ r • dfM (cocycleSV1 K 1 mu) (m + j)).modeY = 0 :=
  sum_dfM_modeY_fn f (m + ·)

private lemma sum_dfM_modeY_zero {mu : K} (f : ℤ →₀ K) :
    (f.sum fun j r ↦ r • dfM (cocycleSV1 K 1 mu) j).modeY = 0 :=
  sum_dfM_modeY_fn f id

private lemma sum_dfY_modeL {mu : K} (f : ℤ →₀ K) (m : ℤ) :
    (f.sum fun j r ↦ r • dfY (cocycleSV1 K 1 mu) (m + j)).modeL = 0 := by
  rw [Finsupp.sum, sum_modeL]; simp

private lemma sum_dfY_modeL_zero {mu : K} (f : ℤ →₀ K) :
    (f.sum fun j r ↦ r • dfY (cocycleSV1 K 1 mu) j).modeL = 0 := by
  simpa using sum_dfY_modeL f 0

private lemma sum_dfY_modeM {mu : K} (f : ℤ →₀ K) (m : ℤ) :
    (f.sum fun j r ↦ r • dfY (cocycleSV1 K 1 mu) (m + j)).modeM = 0 := by
  rw [Finsupp.sum, sum_modeM]; simp

private lemma sum_dfY_modeM_zero {mu : K} (f : ℤ →₀ K) :
    (f.sum fun j r ↦ r • dfY (cocycleSV1 K 1 mu) j).modeM = 0 := by
  simpa using sum_dfY_modeM f 0

omit [CharZero K] in
private lemma isDeltaDerivation_sum_inv_two {L : Type*} [LieRing L] [LieAlgebra K L]
    (f : ℤ →₀ K) (g : ℤ → L →ₗ[K] L)
    (hg : ∀ j : ℤ, LieAlgebra.IsDeltaDerivation ((2 : K)⁻¹) (g j)) :
    LieAlgebra.IsDeltaDerivation ((2 : K)⁻¹) (f.sum fun j r ↦ r • g j) := by
  classical
  rw [Finsupp.sum]
  refine Finset.sum_induction (fun j ↦ f j • g j)
    (fun φ ↦ LieAlgebra.IsDeltaDerivation ((2 : K)⁻¹) φ)
    (fun _ _ ha hb ↦ ha.add hb) (LieAlgebra.isDeltaDerivation_zero ((2 : K)⁻¹))
    fun j _ ↦ (hg j).smul (f j)

end Helpers

variable (K : Type*) [Field K] [CharZero K] (mu : K)

/-- Canonical parameterization of all `(2 : K)⁻¹`-derivations on `DeformativeSV1 K 1 mu`
(`Theorem \ref{maini2}`, `main.tex:1043-1055`):
`c • Id + ∑ α_t Φ_t + ∑ β_t Ψ_t`. -/
noncomputable def sv1Deriv (c : K) (α β : ℤ →₀ K) :
    DeformativeSV1 K 1 mu →ₗ[K] DeformativeSV1 K 1 mu :=
  c • LinearMap.id + α.sum (fun j r ↦ r • sv1Phi K mu j) +
    β.sum (fun j r ↦ r • sv1Psi K mu j)

variable {K mu}

/-- Definitional unfolding of `sv1Deriv`. -/
theorem sv1Deriv_def (c : K) (α β : ℤ →₀ K) :
    sv1Deriv K mu c α β =
      c • LinearMap.id + α.sum (fun j r ↦ r • sv1Phi K mu j) +
        β.sum (fun j r ↦ r • sv1Psi K mu j) := by rfl

/-- Zero case of `sv1Deriv`. -/
@[simp, grind =] theorem sv1Deriv_zero : sv1Deriv K mu 0 0 0 = 0 := by
  simp [sv1Deriv_def]

/-- Additivity in parameters `(c, α, β)` for `sv1Deriv`. -/
theorem sv1Deriv_add (c₁ c₂ : K) (α₁ α₂ β₁ β₂ : ℤ →₀ K) :
    sv1Deriv K mu c₁ α₁ β₁ + sv1Deriv K mu c₂ α₂ β₂ =
      sv1Deriv K mu (c₁ + c₂) (α₁ + α₂) (β₁ + β₂) := by
  simp only [sv1Deriv_def, add_smul, finsupp_sum_smul_add_index]
  abel

/-- Scalar identity case of `sv1Deriv`. -/
theorem sv1Deriv_smul_id (c : K) : sv1Deriv K mu c 0 0 = c • LinearMap.id := by
  simp [sv1Deriv_def]

/-- Single `sv1Phi` basis case of `sv1Deriv`. -/
theorem sv1Deriv_single_phi (j : ℤ) (a : K) :
    sv1Deriv K mu 0 (Finsupp.single j a) 0 = a • sv1Phi K mu j := by
  simp [sv1Deriv_def]

/-- Single `sv1Psi` basis case of `sv1Deriv`. -/
theorem sv1Deriv_single_psi (j : ℤ) (b : K) :
    sv1Deriv K mu 0 0 (Finsupp.single j b) = b • sv1Psi K mu j := by
  simp [sv1Deriv_def]

/-- Action of `sv1Deriv K mu c α β` on `L_m` (`main.tex:1047`). -/
@[simp, grind =] theorem sv1Deriv_dfL (c : K) (α β : ℤ →₀ K) (m : ℤ) :
    sv1Deriv K mu c α β (dfL (cocycleSV1 K 1 mu) m) =
      c • dfL (cocycleSV1 K 1 mu) m +
        α.sum (fun t r ↦ r • dfM (cocycleSV1 K 1 mu) (m + t)) +
        β.sum (fun t r ↦ r • dfY (cocycleSV1 K 1 mu) (m + t)) := by
  simp only [sv1Deriv_def, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
    finsupp_sum_linearMap_apply, sv1Phi_dfL, sv1Psi_dfL]

/-- Action of `sv1Deriv K mu c α β` on `Y_{m + 1/2}` (`main.tex:1048`). -/
@[simp, grind =] theorem sv1Deriv_dfY (c : K) (α β : ℤ →₀ K) (m : ℤ) :
    sv1Deriv K mu c α β (dfY (cocycleSV1 K 1 mu) m) =
      c • dfY (cocycleSV1 K 1 mu) m +
        β.sum (fun t r ↦ r • dfM (cocycleSV1 K 1 mu) (m + t + 1)) := by
  simp only [sv1Deriv_def, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
    finsupp_sum_linearMap_apply]
  simp only [sv1Phi_dfY, sv1Psi_dfY, smul_zero, Finsupp.sum, Finset.sum_const_zero, add_zero]

/-- Action of `sv1Deriv K mu c α β` on `M_m` (`main.tex:1049`). -/
@[simp, grind =] theorem sv1Deriv_dfM (c : K) (α β : ℤ →₀ K) (m : ℤ) :
    sv1Deriv K mu c α β (dfM (cocycleSV1 K 1 mu) m) = c • dfM (cocycleSV1 K 1 mu) m := by
  simp only [sv1Deriv_def, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
    finsupp_sum_linearMap_apply]
  simp only [sv1Phi_dfM, sv1Psi_dfM, smul_zero, Finsupp.sum, Finset.sum_const_zero, add_zero]

/-- Action of `sv1Deriv K mu c α β` on `dfCentral` (`main.tex:1050`). -/
@[simp, grind =] theorem sv1Deriv_dfCentral (c : K) (α β : ℤ →₀ K) (z : K) :
    sv1Deriv K mu c α β (dfCentral (cocycleSV1 K 1 mu) z) =
      c • dfCentral (cocycleSV1 K 1 mu) z := by
  simp only [sv1Deriv_def, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply,
    finsupp_sum_linearMap_apply]
  simp only [sv1Phi_dfCentral, sv1Psi_dfCentral, smul_zero, Finsupp.sum, Finset.sum_const_zero,
    add_zero]

/-- Action of `sv1Deriv K mu c α β` on `C_L` (`main.tex:1050`). -/
theorem sv1Deriv_sv1CL (c : K) (α β : ℤ →₀ K) :
    sv1Deriv K mu c α β (sv1CL K 1 mu) = c • sv1CL K 1 mu := by
  rw [sv1CL_def, sv1Deriv_dfCentral]

private lemma sv1Deriv_modeL (c : K) (α β : ℤ →₀ K) (x : DeformativeSV1 K 1 mu) :
    (sv1Deriv K mu c α β x).modeL = c • x.modeL := by
  rw [sv1Deriv_def, LinearMap.add_apply, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.id_apply, finsupp_sum_linearMap_apply, finsupp_sum_linearMap_apply,
    add_modeL, add_modeL, smul_modeL, Finsupp.sum, Finsupp.sum, sum_modeL, sum_modeL]
  simp [sv1Phi_apply, sv1Psi_apply]

/-- Injectivity of the parameterization `(c, α, β) ↦ sv1Deriv K mu c α β`. -/
theorem sv1Deriv_eq_iff {c₁ c₂ : K} {α₁ α₂ β₁ β₂ : ℤ →₀ K} :
    sv1Deriv K mu c₁ α₁ β₁ = sv1Deriv K mu c₂ α₂ β₂ ↔
      c₁ = c₂ ∧ α₁ = α₂ ∧ β₁ = β₂ := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl, rfl⟩; rfl⟩
  have h0 := LinearMap.congr_fun h (dfL (cocycleSV1 K 1 mu) 0)
  have hc : c₁ = c₂ := by
    have hL := congrArg (·.modeL 0) h0
    rw [sv1Deriv_modeL, sv1Deriv_modeL] at hL
    simpa using hL
  rw [sv1Deriv_dfL, sv1Deriv_dfL] at h0
  refine ⟨hc, Finsupp.ext fun k ↦ ?_, Finsupp.ext fun k ↦ ?_⟩
  · have hM := congrArg (·.modeM k) h0
    simpa [sum_dfM_modeM_zero, sum_dfY_modeM_zero] using hM
  · have hY := congrArg (·.modeY k) h0
    simpa [sum_dfM_modeY_zero, sum_dfY_modeY_zero] using hY

/-- `sv1Deriv K mu c α β = 0 ↔ c = 0 ∧ α = 0 ∧ β = 0`. -/
theorem sv1Deriv_eq_zero_iff {c : K} {α β : ℤ →₀ K} :
    sv1Deriv K mu c α β = 0 ↔ c = 0 ∧ α = 0 ∧ β = 0 := by
  simpa only [sv1Deriv_zero] using (sv1Deriv_eq_iff (mu := mu) (c₂ := 0) (α₂ := 0) (β₂ := 0))

/-- Every `sv1Deriv K mu c α β` is a `(2 : K)⁻¹`-derivation of `DeformativeSV1 K 1 mu`. -/
theorem isDeltaDerivation_sv1Deriv (c : K) (α β : ℤ →₀ K) :
    LieAlgebra.IsDeltaDerivation ((2 : K)⁻¹) (sv1Deriv K mu c α β) := by
  rw [sv1Deriv_def]
  exact ((LieAlgebra.IsDeltaDerivation.smul_id_of_two_mul_eq_one (mul_inv_cancel₀ two_ne_zero)
    c).add (isDeltaDerivation_sum_inv_two α _ fun j ↦ isDeltaDerivation_sv1Phi mu j)).add
    (isDeltaDerivation_sum_inv_two β _ fun j ↦ isDeltaDerivation_sv1Psi mu j)

/-- **Full classification of `2⁻¹`-derivations on `DeformativeSV1 K 1 mu`**
(**Theorem `\ref{maini2}`**, `main.tex:1043-1055`): `φ` is a `(2 : K)⁻¹`-derivation if and only if
`φ = sv1Deriv K mu c α β` for some `c : K` and finitely supported `α β : ℤ →₀ K`. -/
theorem sv1_isDeltaDerivation_inv_two_iff_one
    {φ : DeformativeSV1 K 1 mu →ₗ[K] DeformativeSV1 K 1 mu} :
    LieAlgebra.IsDeltaDerivation ((2 : K)⁻¹) φ ↔
      ∃ c : K, ∃ α β : ℤ →₀ K, φ = sv1Deriv K mu c α β := by
  classical
  refine ⟨fun hφ ↦ ?_, fun ⟨c, α, β, h⟩ ↦ h ▸ isDeltaDerivation_sv1Deriv c α β⟩
  obtain ⟨S, hS⟩ := exists_finset_lieSpan_eq_top_SV1 K 1 mu
  obtain ⟨T, -, -, hT⟩ := exists_finset_sum_gradeProj_minimal (sv1Grading K 1 mu) hS hφ
  have hpart : ∀ s : Finset ℤ, (∀ g ∈ s,
      LieAlgebra.IsHomogeneousDeltaDerivation (sv1Grading K 1 mu) ((2 : K)⁻¹) g
        (LieAlgebra.gradeProj (sv1Grading K 1 mu) φ g)) →
      ∃ c : K, ∃ α β : ℤ →₀ K,
        ∑ g ∈ s, LieAlgebra.gradeProj (sv1Grading K 1 mu) φ g = sv1Deriv K mu c α β := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => exact ⟨0, 0, 0, by simp⟩
    | @insert g s hg ih =>
      rw [Finset.sum_insert hg]
      obtain ⟨cs, αs, βs, hsum⟩ := ih fun u hu ↦ hs u (Finset.mem_insert_of_mem hu)
      have hψ := hs g (Finset.mem_insert_self g s)
      have hterm : ∃ cg : K, ∃ αg βg : ℤ →₀ K,
          LieAlgebra.gradeProj (sv1Grading K 1 mu) φ g = sv1Deriv K mu cg αg βg := by
        rcases Int.even_or_odd g with ⟨j, rfl⟩ | ⟨j, rfl⟩
        · rw [show j + j = 2 * j by omega] at hψ
          by_cases hj : j = 0
          · subst hj
            obtain ⟨cg, a, hga⟩ := (sv1_homog_even_one hψ).2 rfl
            refine ⟨cg, Finsupp.single 0 a, 0, ?_⟩
            rw [show (0 : ℤ) + 0 = 2 * 0 by omega, hga, ← sv1Deriv_smul_id cg,
              ← sv1Deriv_single_phi 0 a, sv1Deriv_add]
            simp
          · obtain ⟨a, ha⟩ := (sv1_homog_even_one hψ).1 hj
            exact ⟨0, Finsupp.single j a, 0, by
              rw [show j + j = 2 * j by omega, ha, sv1Deriv_single_phi]⟩
        · obtain ⟨b, hb⟩ := sv1_homog_odd_one hψ
          exact ⟨0, 0, Finsupp.single j b, by rw [hb, sv1Deriv_single_psi]⟩
      obtain ⟨cg, αg, βg, hgt⟩ := hterm
      exact ⟨cg + cs, αg + αs, βg + βs, by rw [hgt, hsum, sv1Deriv_add]⟩
  rw [hT]
  exact hpart T fun g _ ↦ hφ.isHomogeneousDeltaDerivation_gradeProj (sv1Grading K 1 mu) g

/-- Explicit generator formulas of **Theorem `\ref{maini2}`** (`main.tex:1043-1052`) on
`DeformativeSV1 K 1 mu`. -/
theorem sv1_theorem_maini2
    {φ : DeformativeSV1 K 1 mu →ₗ[K] DeformativeSV1 K 1 mu}
    (hφ : LieAlgebra.IsDeltaDerivation ((2 : K)⁻¹) φ) :
    ∃ lam₁ : K, ∃ α β : ℤ →₀ K,
      (∀ m : ℤ, φ (dfL (cocycleSV1 K 1 mu) m) =
        lam₁ • dfL (cocycleSV1 K 1 mu) m +
          α.sum (fun t r ↦ r • dfM (cocycleSV1 K 1 mu) (m + t)) +
          β.sum (fun t r ↦ r • dfY (cocycleSV1 K 1 mu) (m + t))) ∧
      (∀ m : ℤ, φ (dfY (cocycleSV1 K 1 mu) m) =
        lam₁ • dfY (cocycleSV1 K 1 mu) m +
          β.sum (fun t r ↦ r • dfM (cocycleSV1 K 1 mu) (m + t + 1))) ∧
      (∀ m : ℤ, φ (dfM (cocycleSV1 K 1 mu) m) = lam₁ • dfM (cocycleSV1 K 1 mu) m) ∧
      φ (sv1CL K 1 mu) = lam₁ • sv1CL K 1 mu := by
  obtain ⟨c, α, β, rfl⟩ := sv1_isDeltaDerivation_inv_two_iff_one.mp hφ
  exact ⟨c, α, β, sv1Deriv_dfL c α β, sv1Deriv_dfY c α β, sv1Deriv_dfM c α β,
    sv1Deriv_sv1CL c α β⟩

end SV1Derivations

/-! ### 3. Transposed Poisson Classification for `λ = 1` (`main.tex:1069-1151`) -/

section SV1TransposedPoisson

variable (K : Type*) [Field K] [CharZero K] (mu : K)

/-- Canonical transposed Poisson multiplication on `DeformativeSV1 K 1 mu` parameterized by
`α β : ℤ →₀ K` (`main.tex:1072-1073`):
`L_m · L_n = ∑ α_t M_{m+n+t} + ∑ β_t Y_{m+n+t+1/2}`, `L_m · Y_{n+1/2} = ∑ β_t M_{m+n+t+1}`,
and `0` on remaining generator pairs. -/
noncomputable def sv1TPMul (α β : ℤ →₀ K) :
    DeformativeSV1 K 1 mu →ₗ[K] DeformativeSV1 K 1 mu →ₗ[K] DeformativeSV1 K 1 mu :=
  (Finsupp.linearCombination K fun m : ℤ ↦
    sv1Deriv K mu 0 (α.mapDomain (· + m)) (β.mapDomain (· + m))) ∘ₗ
      { toFun := DeformativeExt.modeL, map_add' := fun _ _ ↦ rfl,
        map_smul' := fun _ _ ↦ rfl } +
  (Finsupp.linearCombination K fun m : ℤ ↦
    sv1Deriv K mu 0 (β.mapDomain (· + (m + 1))) 0) ∘ₗ
      { toFun := DeformativeExt.modeY, map_add' := fun _ _ ↦ rfl,
        map_smul' := fun _ _ ↦ rfl }

variable {K mu}

/-- Action of `sv1TPMul K mu α β` on `L_m` from the left. -/
@[simp, grind =] theorem sv1TPMul_dfL_left (α β : ℤ →₀ K) (m : ℤ) :
    sv1TPMul K mu α β (dfL (cocycleSV1 K 1 mu) m) =
      sv1Deriv K mu 0 (α.mapDomain (· + m)) (β.mapDomain (· + m)) := by
  simp [sv1TPMul]

/-- Action of `sv1TPMul K mu α β` on `Y_{m + 1/2}` from the left. -/
@[simp, grind =] theorem sv1TPMul_dfY_left (α β : ℤ →₀ K) (m : ℤ) :
    sv1TPMul K mu α β (dfY (cocycleSV1 K 1 mu) m) =
      sv1Deriv K mu 0 (β.mapDomain (· + (m + 1))) 0 := by
  simp [sv1TPMul]

/-- Action of `sv1TPMul K mu α β` on `M_m` from the left vanishes. -/
@[simp, grind =] theorem sv1TPMul_dfM_left (α β : ℤ →₀ K) (m : ℤ) :
    sv1TPMul K mu α β (dfM (cocycleSV1 K 1 mu) m) = 0 := by
  simp [sv1TPMul]

/-- Action of `sv1TPMul K mu α β` on `dfCentral` from the left vanishes. -/
@[simp, grind =] theorem sv1TPMul_dfCentral_left (α β : ℤ →₀ K) (z : K) :
    sv1TPMul K mu α β (dfCentral (cocycleSV1 K 1 mu) z) = 0 := by
  simp [sv1TPMul]

/-- Formula for `L_m · L_n` under `sv1TPMul K mu α β` (`main.tex:1072`). -/
theorem sv1TPMul_dfL_dfL (α β : ℤ →₀ K) (m n : ℤ) :
    sv1TPMul K mu α β (dfL (cocycleSV1 K 1 mu) m) (dfL (cocycleSV1 K 1 mu) n) =
      α.sum (fun t r ↦ r • dfM (cocycleSV1 K 1 mu) (m + n + t)) +
        β.sum (fun t r ↦ r • dfY (cocycleSV1 K 1 mu) (m + n + t)) := by
  rw [sv1TPMul_dfL_left, sv1Deriv_dfL, zero_smul, zero_add]
  simp only [finsupp_sum_smul_mapDomain_add]
  congr 1 <;> exact Finsupp.sum_congr fun t _ ↦ by
    congr 1; congr 1; omega

/-- Formula for `L_m · Y_{n + 1/2}` under `sv1TPMul K mu α β` (`main.tex:1073`). -/
theorem sv1TPMul_dfL_dfY (α β : ℤ →₀ K) (m n : ℤ) :
    sv1TPMul K mu α β (dfL (cocycleSV1 K 1 mu) m) (dfY (cocycleSV1 K 1 mu) n) =
      β.sum (fun t r ↦ r • dfM (cocycleSV1 K 1 mu) (m + n + t + 1)) := by
  rw [sv1TPMul_dfL_left, sv1Deriv_dfY, zero_smul, zero_add, finsupp_sum_smul_mapDomain_add]
  exact Finsupp.sum_congr fun t _ ↦ by congr 1; congr 1; omega

/-- Formula for `Y_{m + 1/2} · L_n` under `sv1TPMul K mu α β`. -/
theorem sv1TPMul_dfY_dfL (α β : ℤ →₀ K) (m n : ℤ) :
    sv1TPMul K mu α β (dfY (cocycleSV1 K 1 mu) m) (dfL (cocycleSV1 K 1 mu) n) =
      β.sum (fun t r ↦ r • dfM (cocycleSV1 K 1 mu) (m + n + t + 1)) := by
  rw [sv1TPMul_dfY_left, sv1Deriv_dfL, zero_smul, zero_add, Finsupp.sum_zero_index, add_zero,
    finsupp_sum_smul_mapDomain_add]
  exact Finsupp.sum_congr fun t _ ↦ by congr 1; congr 1; omega

/-- `Y_{m + 1/2} · Y_{n + 1/2} = 0` under `sv1TPMul K mu α β`. -/
@[grind =] theorem sv1TPMul_dfY_dfY (α β : ℤ →₀ K) (m n : ℤ) :
    sv1TPMul K mu α β (dfY (cocycleSV1 K 1 mu) m) (dfY (cocycleSV1 K 1 mu) n) = 0 := by
  simp

/-- `x · M_n = 0` under `sv1TPMul K mu α β`. -/
@[simp, grind =] theorem sv1TPMul_dfM_right (α β : ℤ →₀ K) (x : DeformativeSV1 K 1 mu) (n : ℤ) :
    sv1TPMul K mu α β x (dfM (cocycleSV1 K 1 mu) n) = 0 := by
  simp only [sv1TPMul, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.coe_mk,
    AddHom.coe_mk, Finsupp.linearCombination_apply, Finsupp.sum, LinearMap.sum_apply,
    LinearMap.smul_apply, sv1Deriv_dfM, zero_smul, smul_zero, Finset.sum_const_zero, add_zero]

/-- `x · dfCentral z = 0` under `sv1TPMul K mu α β`. -/
@[simp, grind =] theorem sv1TPMul_dfCentral_right (α β : ℤ →₀ K) (x : DeformativeSV1 K 1 mu)
    (z : K) : sv1TPMul K mu α β x (dfCentral (cocycleSV1 K 1 mu) z) = 0 := by
  simp only [sv1TPMul, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.coe_mk,
    AddHom.coe_mk, Finsupp.linearCombination_apply, Finsupp.sum, LinearMap.sum_apply,
    LinearMap.smul_apply, sv1Deriv_dfCentral, zero_smul, smul_zero, Finset.sum_const_zero,
    add_zero]

private lemma sv1TPMul_comm (α β : ℤ →₀ K) (x y : DeformativeSV1 K 1 mu) :
    sv1TPMul K mu α β x y = sv1TPMul K mu α β y x := by
  have hfl : sv1TPMul K mu α β = (sv1TPMul K mu α β).flip := by
    refine linearMap_ext ?_ ?_ ?_ ?_
    · intro m; refine linearMap_ext ?_ ?_ ?_ ?_
      · intro n; simp only [LinearMap.flip_apply, sv1TPMul_dfL_dfL]
        congr 1 <;> exact Finsupp.sum_congr fun t _ ↦ by congr 1; congr 1; omega
      · intro n; simp
      · intro n; simp only [LinearMap.flip_apply, sv1TPMul_dfL_dfY, sv1TPMul_dfY_dfL]
        exact Finsupp.sum_congr fun t _ ↦ by congr 1; congr 1; omega
      · intro z; simp
    · intro m; refine linearMap_ext (fun _ ↦ by simp) (fun _ ↦ by simp) (fun _ ↦ by simp)
        (fun _ ↦ by simp)
    · intro m; refine linearMap_ext ?_ ?_ ?_ ?_
      · intro n; simp only [LinearMap.flip_apply, sv1TPMul_dfY_dfL, sv1TPMul_dfL_dfY]
        exact Finsupp.sum_congr fun t _ ↦ by congr 1; congr 1; omega
      · intro n; simp
      · intro n; simp
      · intro z; simp
    · intro z; refine linearMap_ext (fun _ ↦ by simp) (fun _ ↦ by simp) (fun _ ↦ by simp)
        (fun _ ↦ by simp)
  exact LinearMap.congr_fun (LinearMap.congr_fun hfl x) y

private lemma sv1TPMul_dfM_sum_left (α β : ℤ →₀ K) (f : ℤ →₀ K) (h : ℤ → ℤ)
    (z : DeformativeSV1 K 1 mu) :
    sv1TPMul K mu α β (f.sum fun t r ↦ r • dfM (cocycleSV1 K 1 mu) (h t)) z = 0 := by
  rw [Finsupp.sum, map_sum, LinearMap.sum_apply]
  exact Finset.sum_eq_zero fun t _ ↦ by simp

private lemma sv1TPMul_dfM_sum_right (α β : ℤ →₀ K) (x : DeformativeSV1 K 1 mu)
    (f : ℤ →₀ K) (h : ℤ → ℤ) :
    sv1TPMul K mu α β x (f.sum fun t r ↦ r • dfM (cocycleSV1 K 1 mu) (h t)) = 0 := by
  rw [Finsupp.sum, map_sum]
  exact Finset.sum_eq_zero fun t _ ↦ by simp

private lemma sv1TPMul_assoc (α β : ℤ →₀ K) (x y z : DeformativeSV1 K 1 mu) :
    sv1TPMul K mu α β (sv1TPMul K mu α β x y) z =
      sv1TPMul K mu α β x (sv1TPMul K mu α β y z) := by
  let mul := sv1TPMul K mu α β
  let A : DeformativeSV1 K 1 mu →ₗ[K] DeformativeSV1 K 1 mu →ₗ[K]
      DeformativeSV1 K 1 mu →ₗ[K] DeformativeSV1 K 1 mu :=
    LinearMap.mk₂ K (fun a b ↦
      ({ toFun := fun c ↦ mul (mul a b) c - mul a (mul b c),
         map_add' := fun _ _ ↦ by simp only [map_add]; abel,
         map_smul' := fun _ _ ↦ by simp only [map_smul, smul_sub]; rfl } :
        DeformativeSV1 K 1 mu →ₗ[K] DeformativeSV1 K 1 mu))
      (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add]; abel)
      (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul, smul_sub])
      (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add]; abel)
      (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul, smul_sub])
  have hA : A = 0 := by
    refine linearMap_ext ?_ ?_ ?_ ?_
    · intro m; refine linearMap_ext ?_ ?_ ?_ ?_
      · intro n; refine linearMap_ext ?_ ?_ ?_ ?_
        · intro k
          simp only [A, LinearMap.mk₂_apply, LinearMap.coe_mk, AddHom.coe_mk,
            LinearMap.zero_apply, sub_eq_zero, mul, sv1TPMul_dfL_dfL, map_add, LinearMap.add_apply,
            sv1TPMul_dfM_sum_left, sv1TPMul_dfM_sum_right, zero_add]
          simp only [Finsupp.sum, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
            sv1TPMul_dfY_dfL, sv1TPMul_dfL_dfY, Finset.smul_sum, smul_smul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
          rw [mul_comm (β s) (β t), show m + n + t + k + s + 1 = m + (n + k + s) + t + 1 by
            omega]
        · intro k; simp [A, mul]
        · intro k
          simp only [A, LinearMap.mk₂_apply, LinearMap.coe_mk, AddHom.coe_mk,
            LinearMap.zero_apply, sub_eq_zero, mul, sv1TPMul_dfL_dfL, sv1TPMul_dfL_dfY,
            map_add, LinearMap.add_apply, sv1TPMul_dfM_sum_left, sv1TPMul_dfM_sum_right]
          simp [Finsupp.sum]
        · intro w; simp [A, mul]
      · intro n; refine linearMap_ext (fun _ ↦ by simp [A, mul]) (fun _ ↦ by simp [A, mul])
          (fun _ ↦ by simp [A, mul]) (fun _ ↦ by simp [A, mul])
      · intro n; refine linearMap_ext ?_ (fun _ ↦ by simp [A, mul]) ?_ (fun _ ↦ by simp [A, mul])
        · intro k
          simp only [A, LinearMap.mk₂_apply, LinearMap.coe_mk, AddHom.coe_mk,
            LinearMap.zero_apply, sub_eq_zero, mul, sv1TPMul_dfL_dfY, sv1TPMul_dfY_dfL,
            sv1TPMul_dfM_sum_left, sv1TPMul_dfM_sum_right]
        · intro k
          simp only [A, LinearMap.mk₂_apply, LinearMap.coe_mk, AddHom.coe_mk,
            LinearMap.zero_apply, sub_eq_zero, mul, sv1TPMul_dfL_dfY, sv1TPMul_dfY_dfY,
            sv1TPMul_dfM_sum_left, map_zero]
      · intro w; refine linearMap_ext (fun _ ↦ by simp [A, mul]) (fun _ ↦ by simp [A, mul])
          (fun _ ↦ by simp [A, mul]) (fun _ ↦ by simp [A, mul])
    · intro m; refine linearMap_ext (fun _ ↦ linearMap_ext (fun _ ↦ by simp [A, mul])
        (fun _ ↦ by simp [A, mul]) (fun _ ↦ by simp [A, mul]) (fun _ ↦ by simp [A, mul]))
        (fun _ ↦ linearMap_ext (fun _ ↦ by simp [A, mul]) (fun _ ↦ by simp [A, mul])
          (fun _ ↦ by simp [A, mul]) (fun _ ↦ by simp [A, mul]))
        (fun _ ↦ linearMap_ext (fun _ ↦ by simp [A, mul]) (fun _ ↦ by simp [A, mul])
          (fun _ ↦ by simp [A, mul]) (fun _ ↦ by simp [A, mul]))
        (fun _ ↦ linearMap_ext (fun _ ↦ by simp [A, mul]) (fun _ ↦ by simp [A, mul])
          (fun _ ↦ by simp [A, mul]) (fun _ ↦ by simp [A, mul]))
    · intro m; refine linearMap_ext ?_ ?_ ?_ ?_
      · intro n; refine linearMap_ext ?_ (fun _ ↦ by simp [A, mul]) ?_ (fun _ ↦ by simp [A, mul])
        · intro k
          simp only [A, LinearMap.mk₂_apply, LinearMap.coe_mk, AddHom.coe_mk,
            LinearMap.zero_apply, sub_eq_zero, mul, sv1TPMul_dfY_dfL, sv1TPMul_dfL_dfL,
            sv1TPMul_dfM_sum_left, map_add, sv1TPMul_dfM_sum_right, zero_add]
          rw [Finsupp.sum, map_sum]
          exact (Finset.sum_eq_zero fun t _ ↦ by simp).symm
        · intro k
          simp only [A, LinearMap.mk₂_apply, LinearMap.coe_mk, AddHom.coe_mk,
            LinearMap.zero_apply, sub_eq_zero, mul, sv1TPMul_dfY_dfL, sv1TPMul_dfL_dfY,
            sv1TPMul_dfM_sum_left, sv1TPMul_dfM_sum_right]
      · intro n; refine linearMap_ext (fun _ ↦ by simp [A, mul]) (fun _ ↦ by simp [A, mul])
          (fun _ ↦ by simp [A, mul]) (fun _ ↦ by simp [A, mul])
      · intro n; refine linearMap_ext
          (fun _ ↦ by
            simp only [A, LinearMap.mk₂_apply, LinearMap.coe_mk, AddHom.coe_mk,
              LinearMap.zero_apply, sub_eq_zero, mul, sv1TPMul_dfY_dfY, sv1TPMul_dfY_dfL,
              sv1TPMul_dfM_sum_right, map_zero, LinearMap.zero_apply])
          (fun _ ↦ by simp [A, mul]) (fun _ ↦ by simp [A, mul]) (fun _ ↦ by simp [A, mul])
      · intro w; refine linearMap_ext (fun _ ↦ by simp [A, mul]) (fun _ ↦ by simp [A, mul])
          (fun _ ↦ by simp [A, mul]) (fun _ ↦ by simp [A, mul])
    · intro w; refine linearMap_ext (fun _ ↦ linearMap_ext (fun _ ↦ by simp [A, mul])
        (fun _ ↦ by simp [A, mul]) (fun _ ↦ by simp [A, mul]) (fun _ ↦ by simp [A, mul]))
        (fun _ ↦ linearMap_ext (fun _ ↦ by simp [A, mul]) (fun _ ↦ by simp [A, mul])
          (fun _ ↦ by simp [A, mul]) (fun _ ↦ by simp [A, mul]))
        (fun _ ↦ linearMap_ext (fun _ ↦ by simp [A, mul]) (fun _ ↦ by simp [A, mul])
          (fun _ ↦ by simp [A, mul]) (fun _ ↦ by simp [A, mul]))
        (fun _ ↦ linearMap_ext (fun _ ↦ by simp [A, mul]) (fun _ ↦ by simp [A, mul])
          (fun _ ↦ by simp [A, mul]) (fun _ ↦ by simp [A, mul]))
  exact sub_eq_zero.mp (LinearMap.congr_fun (LinearMap.congr_fun (LinearMap.congr_fun hA x) y) z)

/-- Every `sv1TPMul K mu α β` defines a transposed Poisson multiplication on
`DeformativeSV1 K 1 mu`. -/
theorem isTransposedPoissonMul_sv1TPMul (α β : ℤ →₀ K) :
    LieAlgebra.IsTransposedPoissonMul (sv1TPMul K mu α β) := by
  rw [isTransposedPoissonMul_iff_two_smul]
  refine ⟨sv1TPMul_comm α β, sv1TPMul_assoc α β, fun x y z ↦ ?_⟩
  have hderiv : LieAlgebra.IsDeltaDerivation ((2 : K)⁻¹) (sv1TPMul K mu α β z) := by
    simp only [sv1TPMul, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.coe_mk,
      AddHom.coe_mk, Finsupp.linearCombination_apply]
    exact (isDeltaDerivation_sum_inv_two z.modeL _ fun _ ↦
        isDeltaDerivation_sv1Deriv 0 _ _).add
      (isDeltaDerivation_sum_inv_two z.modeY _ fun _ ↦ isDeltaDerivation_sv1Deriv 0 _ _)
  exact (isDeltaDerivation_inv_two_iff two_ne_zero).mp hderiv x y

/-- `sv1TPMul K mu α β` defines a nontrivial transposed Poisson algebra structure on
`DeformativeSV1 K 1 mu` if and only if `α ≠ 0 ∨ β ≠ 0`. -/
theorem isTransposedPoissonAlgebra_sv1TPMul_iff (α β : ℤ →₀ K) :
    LieAlgebra.IsTransposedPoissonAlgebra (sv1TPMul K mu α β) ↔ α ≠ 0 ∨ β ≠ 0 := by
  rw [LieAlgebra.isTransposedPoissonAlgebra_iff]
  refine ⟨fun ⟨hne, _⟩ ↦ ?_, fun hab ↦ ⟨fun h0 ↦ ?_, deformativeSV1_nonabelian K 1 mu,
      isTransposedPoissonMul_sv1TPMul α β⟩⟩
  · by_contra h; push Not at h
    exact hne (LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by
      simp [sv1TPMul, h.1, h.2, Finsupp.linearCombination_apply, Finsupp.sum])
  · have h00 := LinearMap.congr_fun (LinearMap.congr_fun h0 (dfL (cocycleSV1 K 1 mu) 0))
      (dfL (cocycleSV1 K 1 mu) 0)
    rw [sv1TPMul_dfL_dfL, LinearMap.zero_apply, LinearMap.zero_apply] at h00
    rcases hab with hα | hβ
    · obtain ⟨t, ht⟩ := Finsupp.support_nonempty_iff.mpr hα
      have hm := congrArg (·.modeM t) h00
      simp only [add_modeM, zero_modeM, Finsupp.zero_apply, zero_add,
        sum_dfM_modeM_zero, sum_dfY_modeM_zero, add_zero] at hm
      exact Finsupp.mem_support_iff.mp ht hm
    · obtain ⟨t, ht⟩ := Finsupp.support_nonempty_iff.mpr hβ
      have hy := congrArg (·.modeY t) h00
      simp only [add_modeY, zero_modeY, Finsupp.zero_apply, zero_add,
        sum_dfM_modeY_zero, sum_dfY_modeY_zero] at hy
      exact Finsupp.mem_support_iff.mp ht hy

/-- **Full classification of transposed Poisson structures on `DeformativeSV1 K 1 mu`**
(`main.tex:1069-1151`): every transposed Poisson multiplication has the form `sv1TPMul K mu α β`
for finitely supported `α β : ℤ →₀ K`. -/
theorem sv1_isTransposedPoissonMul_iff
    {mul : DeformativeSV1 K 1 mu →ₗ[K] DeformativeSV1 K 1 mu →ₗ[K] DeformativeSV1 K 1 mu} :
    LieAlgebra.IsTransposedPoissonMul mul ↔ ∃ α β : ℤ →₀ K, mul = sv1TPMul K mu α β := by
  refine ⟨fun hmul ↦ ?_, fun ⟨α, β, h⟩ ↦ h ▸ isTransposedPoissonMul_sv1TPMul α β⟩
  let κ := cocycleSV1 K 1 mu
  have hderiv (z) := sv1_isDeltaDerivation_inv_two_iff_one.mp
    (isDeltaDerivation_inv_two_mulLeft two_ne_zero hmul z)
  have hc_zero (z : DeformativeSV1 K 1 mu) :
      ∃ αz βz : ℤ →₀ K, mul z = sv1Deriv K mu 0 αz βz := by
    obtain ⟨c, αz, βz, hz⟩ := hderiv z
    obtain ⟨c₀, _, _, hL0⟩ := hderiv (dfL κ 0)
    obtain ⟨c₁, _, _, hL1⟩ := hderiv (dfL κ 1)
    have h01 := hmul.mul_comm (dfL κ 0) (dfL κ 1); rw [hL0, hL1] at h01
    have hc0 : c₀ = 0 := by
      have hm := congrArg (·.modeL 1) h01; dsimp only [κ] at hm
      rw [sv1Deriv_modeL, sv1Deriv_modeL] at hm
      simpa using hm
    have hcomm0 := hmul.mul_comm z (dfL κ 0); rw [hz, hL0, hc0] at hcomm0
    have hcz : c = 0 := by
      have hm := congrArg (·.modeL 0) hcomm0; dsimp only [κ] at hm
      rw [sv1Deriv_modeL, sv1Deriv_modeL] at hm
      simpa using hm
    exact ⟨αz, βz, hcz ▸ hz⟩
  obtain ⟨α₀, β₀, hL0⟩ := hc_zero (dfL κ 0)
  have hC_zero (w : K) : mul (dfCentral κ w) = 0 := by
    obtain ⟨αw, βw, hw⟩ := hc_zero (dfCentral κ w)
    have hcomm := hmul.mul_comm (dfCentral κ w) (dfL κ 0)
    rw [hw, hL0] at hcomm; dsimp only [κ] at hcomm
    have h_eq : sv1Deriv K mu 0 αw βw = sv1Deriv K mu 0 0 0 := by
      rw [sv1Deriv_eq_iff]; refine ⟨rfl, Finsupp.ext fun k ↦ ?_, Finsupp.ext fun k ↦ ?_⟩
      · have hm := congrArg (·.modeM k) hcomm
        simpa [sum_dfM_modeM_zero, sum_dfY_modeM_zero] using hm
      · have hy := congrArg (·.modeY k) hcomm
        simpa [sum_dfM_modeY_zero, sum_dfY_modeY_zero] using hy
    rw [hw, h_eq, sv1Deriv_zero]
  have hM_zero (m : ℤ) : mul (dfM κ m) = 0 := by
    obtain ⟨αm, βm, hm_eq⟩ := hc_zero (dfM κ m)
    have hcomm := hmul.mul_comm (dfM κ m) (dfL κ 0)
    rw [hm_eq, hL0] at hcomm; dsimp only [κ] at hcomm
    have h_eq : sv1Deriv K mu 0 αm βm = sv1Deriv K mu 0 0 0 := by
      rw [sv1Deriv_eq_iff]; refine ⟨rfl, Finsupp.ext fun k ↦ ?_, Finsupp.ext fun k ↦ ?_⟩
      · have hm := congrArg (·.modeM k) hcomm
        simpa [sum_dfM_modeM_zero, sum_dfY_modeM_zero] using hm
      · have hy := congrArg (·.modeY k) hcomm
        simpa [sum_dfM_modeY_zero, sum_dfY_modeY_zero] using hy
    rw [hm_eq, h_eq, sv1Deriv_zero]
  have hL_eq (m : ℤ) : mul (dfL κ m) = sv1TPMul K mu α₀ β₀ (dfL κ m) := by
    obtain ⟨αm, βm, hm⟩ := hc_zero (dfL κ m)
    have hcomm := hmul.mul_comm (dfL κ m) (dfL κ 0)
    rw [hm, hL0] at hcomm; dsimp only [κ] at hcomm
    have hα : αm = α₀.mapDomain (· + m) := Finsupp.ext fun k ↦ by
      have hM := congrArg (·.modeM k) hcomm
      simpa [sum_dfM_modeM_zero, sum_dfY_modeM_zero, sum_dfM_modeM, sum_dfY_modeM,
        mapDomain_add_apply] using hM
    have hβ : βm = β₀.mapDomain (· + m) := Finsupp.ext fun k ↦ by
      have hY := congrArg (·.modeY k) hcomm
      simpa [sum_dfM_modeY_zero, sum_dfY_modeY_zero, sum_dfM_modeY, sum_dfY_modeY,
        mapDomain_add_apply] using hY
    rw [hm, hα, hβ, sv1TPMul_dfL_left]
  have hY_eq (m : ℤ) : mul (dfY κ m) = sv1TPMul K mu α₀ β₀ (dfY κ m) := by
    obtain ⟨αm, βm, hm⟩ := hc_zero (dfY κ m)
    have hcomm := hmul.mul_comm (dfY κ m) (dfL κ 0)
    rw [hm, hL0] at hcomm; dsimp only [κ] at hcomm
    have hα : αm = β₀.mapDomain (· + (m + 1)) := Finsupp.ext fun k ↦ by
      have hM := congrArg (·.modeM k) hcomm
      simpa [sum_dfM_modeM_zero, sum_dfY_modeM_zero, sum_dfM_modeM_add_one,
        mapDomain_add_apply, show k - (m + 1) = k - m - 1 by omega] using hM
    have hβ : βm = 0 := Finsupp.ext fun k ↦ by
      have hY := congrArg (·.modeY k) hcomm
      simpa [sum_dfM_modeY_zero, sum_dfY_modeY_zero, sum_dfM_modeY_fn] using hY
    rw [hm, hα, hβ, sv1TPMul_dfY_left]
  exact ⟨α₀, β₀, linearMap_ext hL_eq (fun m ↦ by dsimp only [κ] at hM_zero; simp [hM_zero m])
    hY_eq (fun w ↦ by dsimp only [κ] at hC_zero; simp [hC_zero w])⟩

/-- Generator-relation presentation of the transposed Poisson classification on
`DeformativeSV1 K 1 mu` (`main.tex:1069-1075`): for any transposed Poisson algebra structure
`(DeformativeSV1 K 1 mu, mul, [·, ·])`, `mul` is given on generators by finitely supported
`α β : ℤ →₀ K` with `α ≠ 0 ∨ β ≠ 0` and the relations `sv1TPMul_dfL_dfL`, `sv1TPMul_dfL_dfY`,
and vanishing on all other generator pairs. -/
theorem sv1_theorem_tp
    {mul : DeformativeSV1 K 1 mu →ₗ[K] DeformativeSV1 K 1 mu →ₗ[K] DeformativeSV1 K 1 mu}
    (hmul : LieAlgebra.IsTransposedPoissonAlgebra mul) :
    ∃ α β : ℤ →₀ K, (α ≠ 0 ∨ β ≠ 0) ∧
      (∀ m n : ℤ, mul (dfL (cocycleSV1 K 1 mu) m) (dfL (cocycleSV1 K 1 mu) n) =
        α.sum (fun t r ↦ r • dfM (cocycleSV1 K 1 mu) (m + n + t)) +
          β.sum (fun t r ↦ r • dfY (cocycleSV1 K 1 mu) (m + n + t))) ∧
      (∀ m n : ℤ, mul (dfL (cocycleSV1 K 1 mu) m) (dfY (cocycleSV1 K 1 mu) n) =
        β.sum (fun t r ↦ r • dfM (cocycleSV1 K 1 mu) (m + n + t + 1))) ∧
      (∀ m n : ℤ, mul (dfY (cocycleSV1 K 1 mu) m) (dfY (cocycleSV1 K 1 mu) n) = 0) ∧
      (∀ (m : ℤ) (x : DeformativeSV1 K 1 mu), mul (dfM (cocycleSV1 K 1 mu) m) x = 0) ∧
      (∀ (z : K) (x : DeformativeSV1 K 1 mu), mul (dfCentral (cocycleSV1 K 1 mu) z) x = 0) := by
  obtain ⟨α, β, rfl⟩ :=
    sv1_isTransposedPoissonMul_iff.mp (LieAlgebra.isTransposedPoissonAlgebra_iff.mp hmul).2.2
  refine ⟨α, β, (isTransposedPoissonAlgebra_sv1TPMul_iff α β).mp hmul,
    sv1TPMul_dfL_dfL α β, sv1TPMul_dfL_dfY α β, sv1TPMul_dfY_dfY α β,
    fun m x ↦ by rw [sv1TPMul_dfM_left, LinearMap.zero_apply],
    fun z x ↦ by rw [sv1TPMul_dfCentral_left, LinearMap.zero_apply]⟩

end SV1TransposedPoisson

end Papers.arxiv_2408_14160
