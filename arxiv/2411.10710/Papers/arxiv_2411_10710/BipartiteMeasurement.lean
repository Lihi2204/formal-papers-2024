module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mithilesh Kumar,
   "Local Operations in Multiparty Quantum Systems", arXiv:2411.10710 (v1),
   https://arxiv.org/abs/2411.10710v1.
   Original paper copyright (c) 2024 Mithilesh Kumar, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied.
   See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Papers.arxiv_2411_10710.MultipartiteTensor
public import Papers.arxiv_2411_10710.SchmidtAndDensity

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Bipartite Local Operation and Complete Measurement Simulation

This module proves that on any finite-dimensional bipartite Hilbert tensor product `H_A ⊗[ℂ] H_B`,
both individual local operators and complete quantum measurements performed by Bob can be simulated
by Alice together with local unitaries (`arXiv:2411.10710v1`, bipartite case of Theorem 2).

## Main declarations

- `Papers.arxiv_2411_10710.bipartite_localOp_simulable`: any local operator `B` on `H_B` acting
  on a bipartite state `ψ` can be simulated by a local operator `A` on `H_A` and local unitaries
  `(U_A, U_B)`.
- `Papers.arxiv_2411_10710.bipartite_measurement_simulation`: any complete quantum measurement
  `{M_j}` on `H_B` can be simulated by a complete measurement `{L_j}` on `H_A` and
  outcome-dependent local unitaries `(U_A j, U_B j)`.

## Source correspondence

- `main.tex` (`arXiv:2411.10710v1`, lines 179–209): bipartite
  Lo–Popescu simulation case of Theorem 2.
-/

public section

namespace Papers.arxiv_2411_10710

open scoped InnerProductSpace TensorProduct ComplexOrder

section BipartiteSimulation

private lemma exists_bipartite_unitary_of_orthonormal {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    {m : ℕ} {u v : Fin m → H} (hu : Orthonormal ℂ u) (hv : Orthonormal ℂ v) :
    ∃ U : H ≃ₗᵢ[ℂ] H, ∀ i : Fin m, U (u i) = v i := by
  obtain ⟨kU, obU, hobU⟩ := exists_orthonormalBasis_of_orthonormal hu
  obtain ⟨kV, obV, hobV⟩ := exists_orthonormalBasis_of_orthonormal hv
  have hcard : kU = kV := by
    have h1U := Module.finrank_eq_card_basis obU.toBasis
    have h1V := Module.finrank_eq_card_basis obV.toBasis
    simp only [Fintype.card_sum, Fintype.card_fin] at h1U h1V
    omega
  let eFin : Fin m ⊕ Fin kU ≃ Fin m ⊕ Fin kV := Equiv.sumCongr (Equiv.refl _) (finCongr hcard)
  refine ⟨obU.equiv obV eFin, fun i ↦ ?_⟩
  rw [← hobU i, obU.equiv_apply_basis]
  simp [eFin, hobV]

/-- **Bipartite local-operation simulation ($N = 2$)**: on any bipartite Hilbert tensor product
`H_A ⊗[ℂ] H_B` of finite-dimensional spaces, any local operator `B : H_B →ₗ[ℂ] H_B` acting on a
state `ψ` can be simulated by a local operator `A : H_A →ₗ[ℂ] H_A` together with local unitaries
`U_A` and `U_B`. -/
theorem bipartite_localOp_simulable {H_A H_B : Type*}
    [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A] [FiniteDimensional ℂ H_A]
    [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B] [FiniteDimensional ℂ H_B]
    (ψ : H_A ⊗[ℂ] H_B) (B : H_B →ₗ[ℂ] H_B) :
    ∃ (A : H_A →ₗ[ℂ] H_A) (U_A : H_A ≃ₗᵢ[ℂ] H_A) (U_B : H_B ≃ₗᵢ[ℂ] H_B),
      TensorProduct.map LinearMap.id B ψ =
        TensorProduct.map (U_A : H_A →ₗ[ℂ] H_A) (U_B : H_B →ₗ[ℂ] H_B)
          (TensorProduct.map A LinearMap.id ψ) := by
  classical
  obtain ⟨r, lam, u_A, u_B, hlam, huA, huB, hψ⟩ := exists_bipartite_schmidt_decomposition ψ
  let ϕ : H_A ⊗[ℂ] H_B := TensorProduct.map LinearMap.id B ψ
  obtain ⟨s, mu, v_A, v_B, hmu, hvA, hvB, hϕ⟩ := exists_bipartite_schmidt_decomposition ϕ
  have hv_mem (j : Fin s) : v_A j ∈ Submodule.span ℂ (Set.range u_A) := by
    have heig : reducedDensityLeft ϕ (v_A j) = (mu j ^ 2 : ℂ) • v_A j :=
      reducedDensityLeft_apply_schmidt hvA hvB ϕ hϕ j
    have hne : (mu j ^ 2 : ℂ) ≠ 0 := by exact_mod_cast (pow_pos (hmu j) 2).ne'
    have hϕ_span :
        reducedDensityLeft ϕ (v_A j) ∈ Submodule.span ℂ (Set.range u_A) := by
      have hϕ_exp : ϕ = ∑ l : Fin r, (lam l : ℂ) • (u_A l ⊗ₜ[ℂ] B (u_B l)) := by
        dsimp only [ϕ]
        rw [hψ, map_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [map_smul, TensorProduct.map_tmul, LinearMap.id_apply]
      rw [reducedDensityLeft_def, hϕ_exp]
      simp only [LinearMap.sum_apply, ContinuousLinearMap.coe_coe,
        InnerProductSpace.rankOne_apply]
      refine Submodule.sum_mem _ fun b _ ↦ Submodule.smul_mem _ _ ?_
      simp only [map_sum, map_smul, sliceRight_tmul, smul_smul]
      exact Submodule.sum_mem _ fun l _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
    have heq : v_A j = (mu j ^ 2 : ℂ)⁻¹ • reducedDensityLeft ϕ (v_A j) := by
      rw [heig, smul_smul, inv_mul_cancel₀ hne, one_smul]
    rw [heq]
    exact Submodule.smul_mem _ _ hϕ_span
  have hle : s ≤ r := by
    let S_u := Submodule.span ℂ (Set.range u_A)
    let vSub : Fin s → S_u := fun j ↦ ⟨v_A j, hv_mem j⟩
    have hvSub_li : LinearIndependent ℂ vSub :=
      LinearIndependent.of_comp S_u.subtype hvA.linearIndependent
    calc
      s = Fintype.card (Fin s) := (Fintype.card_fin s).symm
      _ ≤ Module.finrank ℂ S_u := hvSub_li.fintype_card_le_finrank
      _ ≤ Fintype.card (Fin r) := finrank_range_le_card u_A
      _ = r := Fintype.card_fin r
  let inc : Fin s → Fin r := fun j ↦ ⟨j.1, lt_of_lt_of_le j.2 hle⟩
  have hinc_inj : Function.Injective inc := fun a b h ↦
    Fin.ext (by simpa [inc] using congrArg Fin.val h)
  obtain ⟨U_B, hUB⟩ := exists_bipartite_unitary_of_orthonormal (huB.comp _ hinc_inj) hvB
  let A : H_A →ₗ[ℂ] H_A :=
    ∑ j : Fin s, (mu j / lam (inc j) : ℂ) •
      (InnerProductSpace.rankOne ℂ (v_A j) (u_A (inc j)) : H_A →ₗ[ℂ] H_A)
  refine ⟨A, LinearIsometryEquiv.refl ℂ H_A, U_B, ?_⟩
  have hA_inc (j : Fin s) : A (u_A (inc j)) = (mu j / lam (inc j) : ℂ) • v_A j := by
    simp only [A, LinearMap.sum_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
      InnerProductSpace.rankOne_apply]
    have hterm (k : Fin s) :
        (mu k / lam (inc k) : ℂ) • (⟪u_A (inc k), u_A (inc j)⟫_ℂ • v_A k) =
          if k = j then (mu j / lam (inc j) : ℂ) • v_A j else 0 := by
      by_cases hk : k = j
      · subst hk
        rw [orthonormal_iff_ite.mp huA (inc k) (inc k)]
        simp
      · have hne : inc k ≠ inc j := fun h ↦ hk (hinc_inj h)
        rw [orthonormal_iff_ite.mp huA (inc k) (inc j)]
        simp [hk, hne]
    simp_rw [hterm]
    simp
  have hA_not (l : Fin r) (hl : l ∉ Set.range inc) : A (u_A l) = 0 := by
    simp only [A, LinearMap.sum_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
      InnerProductSpace.rankOne_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hne : inc k ≠ l := fun h ↦ hl ⟨k, h⟩
    rw [orthonormal_iff_ite.mp huA (inc k) l]
    simp [hne]
  have hRHS :
      TensorProduct.map (LinearIsometryEquiv.refl ℂ H_A : H_A →ₗ[ℂ] H_A)
          (U_B : H_B →ₗ[ℂ] H_B) (TensorProduct.map A LinearMap.id ψ) =
        ∑ l : Fin r, (lam l : ℂ) • (A (u_A l) ⊗ₜ[ℂ] U_B (u_B l)) := by
    rw [hψ, map_sum, map_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [map_smul, map_smul, TensorProduct.map_tmul, TensorProduct.map_tmul, LinearMap.id_apply]
    rfl
  rw [show TensorProduct.map LinearMap.id B ψ = ϕ from rfl, hRHS,
    ← Finset.sum_subset (Finset.subset_univ (Finset.image inc Finset.univ))]
  · rw [Finset.sum_image (fun a _ b _ h ↦ hinc_inj h), hϕ]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hUBj : U_B (u_B (inc j)) = v_B j := hUB j
    rw [hA_inc j, hUBj, TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_smul]
    have hne : (lam (inc j) : ℂ) ≠ 0 := by exact_mod_cast (hlam (inc j)).ne'
    congr 1
    field_simp [hne]
  · intro l _ hl
    have hl' : l ∉ Set.range inc := by simpa [Finset.mem_image] using hl
    simp [hA_not l hl']

private lemma inner_sliceLeft_eq_tmul {H_A H_B : Type*}
    [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A]
    [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B]
    (x : H_A) (w : H_B) (ϕ : H_A ⊗[ℂ] H_B) :
    ⟪w, sliceLeft x ϕ⟫_ℂ = ⟪x ⊗ₜ[ℂ] w, ϕ⟫_ℂ := by
  induction ϕ using TensorProduct.inductionOn with
  | tmul a b =>
    simp only [sliceLeft_tmul, inner_smul_right, TensorProduct.inner_tmul]
  | add φ₁ φ₂ h₁ h₂ => simp only [map_add, inner_add_right, h₁, h₂]

private lemma eq_sum_tmul_sliceLeft {H_A H_B ιA : Type*}
    [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A]
    [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B] [FiniteDimensional ℂ H_B]
    [Fintype ιA] (eA : OrthonormalBasis ιA ℂ H_A) (ϕ : H_A ⊗[ℂ] H_B) :
    ϕ = ∑ a : ιA, eA a ⊗ₜ[ℂ] sliceLeft (eA a) ϕ := by
  let nB := Module.finrank ℂ H_B
  let eB : OrthonormalBasis (Fin nB) ℂ H_B := stdOrthonormalBasis ℂ H_B
  have hrep :
      ϕ = ∑ a : ιA, ∑ b : Fin nB, ⟪eA a ⊗ₜ[ℂ] eB b, ϕ⟫_ℂ • (eA a ⊗ₜ[ℂ] eB b) := by
    conv_lhs => rw [((eA.tensorProduct eB).sum_repr' ϕ).symm]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [OrthonormalBasis.tensorProduct_apply]
  conv_lhs => rw [hrep]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hs : sliceLeft (eA a) ϕ = ∑ b : Fin nB, ⟪eA a ⊗ₜ[ℂ] eB b, ϕ⟫_ℂ • eB b := by
    conv_lhs => rw [(eB.sum_repr' (sliceLeft (eA a) ϕ)).symm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [inner_sliceLeft_eq_tmul]
  rw [hs, TensorProduct.tmul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [TensorProduct.tmul_smul]

private lemma inner_sliceLeft_eq_inner_reducedDensityLeft {H_A H_B : Type*}
    [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A] [FiniteDimensional ℂ H_A]
    [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B] [FiniteDimensional ℂ H_B]
    (ϕ : H_A ⊗[ℂ] H_B) (x y : H_A) :
    ⟪sliceLeft x ϕ, sliceLeft y ϕ⟫_ℂ = ⟪y, reducedDensityLeft ϕ x⟫_ℂ := by
  obtain ⟨r, mu, v_A, v_B, _, hvA, hvB, hϕ⟩ := exists_bipartite_schmidt_decomposition ϕ
  have hrho : reducedDensityLeft ϕ =
      ∑ i : Fin r, (mu i ^ 2 : ℂ) •
        (InnerProductSpace.rankOne ℂ (v_A i) (v_A i)).toLinearMap :=
    reducedDensityLeft_eq_sum_rankOne hvB ϕ hϕ
  have hsl (z : H_A) :
      sliceLeft z ϕ = ∑ i : Fin r, ((mu i : ℂ) * ⟪z, v_A i⟫_ℂ) • v_B i := by
    rw [hϕ]
    simp only [map_sum, map_smul, sliceLeft_tmul, smul_smul]
  rw [hsl x, hsl y, hrho]
  simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    orthonormal_iff_ite.mp hvB, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    LinearMap.sum_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
    InnerProductSpace.rankOne_apply, map_mul, Complex.conj_ofReal, inner_conj_symm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma isPositive_reducedDensityLeft {H_A H_B : Type*}
    [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A] [FiniteDimensional ℂ H_A]
    [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B] [FiniteDimensional ℂ H_B]
    (ϕ : H_A ⊗[ℂ] H_B) : (reducedDensityLeft ϕ).IsPositive := by
  have hsym : (reducedDensityLeft ϕ).IsSymmetric := fun x y ↦ by
    calc
      ⟪reducedDensityLeft ϕ x, y⟫_ℂ = starRingEnd ℂ ⟪y, reducedDensityLeft ϕ x⟫_ℂ :=
        (inner_conj_symm _ _).symm
      _ = starRingEnd ℂ ⟪sliceLeft x ϕ, sliceLeft y ϕ⟫_ℂ := by
          rw [inner_sliceLeft_eq_inner_reducedDensityLeft]
      _ = ⟪sliceLeft y ϕ, sliceLeft x ϕ⟫_ℂ := inner_conj_symm _ _
      _ = ⟪x, reducedDensityLeft ϕ y⟫_ℂ := inner_sliceLeft_eq_inner_reducedDensityLeft ϕ y x
  rw [LinearMap.isPositive_iff]
  refine ⟨hsym, fun x ↦ ?_⟩
  rw [hsym x x, ← inner_sliceLeft_eq_inner_reducedDensityLeft,
    inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
  simp [Complex.le_def]

private lemma exists_right_unitary_of_reducedDensityLeft_eq {H_A H_B : Type*}
    [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A] [FiniteDimensional ℂ H_A]
    [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B] [FiniteDimensional ℂ H_B]
    {φ₁ φ₂ : H_A ⊗[ℂ] H_B} (hρ : reducedDensityLeft φ₁ = reducedDensityLeft φ₂) :
    ∃ U_B : H_B ≃ₗᵢ[ℂ] H_B,
      TensorProduct.map (LinearMap.id : H_A →ₗ[ℂ] H_A) (U_B : H_B →ₗ[ℂ] H_B) φ₁ = φ₂ := by
  classical
  let ρ := reducedDensityLeft φ₁
  have hρ_pos : ρ.IsPositive := isPositive_reducedDensityLeft φ₁
  let nA := Module.finrank ℂ H_A
  let eA := hρ_pos.isSymmetric.eigenvectorBasis (rfl : Module.finrank ℂ H_A = nA)
  let ν := hρ_pos.isSymmetric.eigenvalues (rfl : Module.finrank ℂ H_A = nA)
  have hν_nn (a : Fin nA) : 0 ≤ ν a :=
    hρ_pos.nonneg_eigenvalues (rfl : Module.finrank ℂ H_A = nA) a
  let posIdx := {a : Fin nA // 0 < ν a}
  let m := Fintype.card posIdx
  let ePos : Fin m ≃ posIdx := (Fintype.equivFin posIdx).symm
  let b₁ : Fin m → H_B := fun k ↦
    (Real.sqrt (ν (ePos k).1) : ℂ)⁻¹ • sliceLeft (eA (ePos k).1) φ₁
  let b₂ : Fin m → H_B := fun k ↦
    (Real.sqrt (ν (ePos k).1) : ℂ)⁻¹ • sliceLeft (eA (ePos k).1) φ₂
  have h_orth (ψ' : H_A ⊗[ℂ] H_B) (hψ'_ρ : reducedDensityLeft ψ' = ρ) :
      Orthonormal ℂ (fun k : Fin m ↦
        (Real.sqrt (ν (ePos k).1) : ℂ)⁻¹ • sliceLeft (eA (ePos k).1) ψ') := by
    rw [orthonormal_iff_ite]
    intro k₁ k₂
    have hk1_pos : 0 < Real.sqrt (ν (ePos k₁).1) := Real.sqrt_pos.mpr (ePos k₁).2
    have hinner :
        ⟪sliceLeft (eA (ePos k₁).1) ψ', sliceLeft (eA (ePos k₂).1) ψ'⟫_ℂ =
          (ν (ePos k₁).1 : ℂ) * ⟪eA (ePos k₂).1, eA (ePos k₁).1⟫_ℂ := by
      rw [inner_sliceLeft_eq_inner_reducedDensityLeft, hψ'_ρ]
      have heig :=
        hρ_pos.isSymmetric.apply_eigenvectorBasis (rfl : Module.finrank ℂ H_A = nA) (ePos k₁).1
      change ⟪eA (ePos k₂).1, ρ (eA (ePos k₁).1)⟫_ℂ = _
      rw [show ρ (eA (ePos k₁).1) = (ν (ePos k₁).1 : ℂ) • eA (ePos k₁).1 from heig,
        inner_smul_right]
    simp only [inner_smul_left, inner_smul_right, map_inv₀, Complex.conj_ofReal, hinner,
      orthonormal_iff_ite.mp eA.orthonormal]
    by_cases hk : k₁ = k₂
    · subst hk
      simp only [↓reduceIte, mul_one]
      have hsq : (Real.sqrt (ν (ePos k₁).1) : ℂ) ^ 2 = (ν (ePos k₁).1 : ℂ) := by
        exact_mod_cast Real.sq_sqrt (ePos k₁).2.le
      have hne : (Real.sqrt (ν (ePos k₁).1) : ℂ) ≠ 0 := by exact_mod_cast hk1_pos.ne'
      field_simp [hne]
      rw [hsq]
    · have hne : (ePos k₂).1 ≠ (ePos k₁).1 := fun h ↦ hk (ePos.injective (Subtype.ext h.symm))
      simp [hk, hne]
  obtain ⟨U_B, hUB⟩ :=
    exists_bipartite_unitary_of_orthonormal (h_orth φ₁ rfl) (h_orth φ₂ hρ.symm)
  have hzero (ψ' : H_A ⊗[ℂ] H_B) (hψ'_ρ : reducedDensityLeft ψ' = ρ)
      (a : Fin nA) (ha : ¬ 0 < ν a) : sliceLeft (eA a) ψ' = 0 := by
    have ha0 : ν a = 0 := le_antisymm (not_lt.mp ha) (hν_nn a)
    have hnorm0 : ⟪sliceLeft (eA a) ψ', sliceLeft (eA a) ψ'⟫_ℂ = 0 := by
      rw [inner_sliceLeft_eq_inner_reducedDensityLeft, hψ'_ρ]
      have heig := hρ_pos.isSymmetric.apply_eigenvectorBasis (rfl : Module.finrank ℂ H_A = nA) a
      change ⟪eA a, ρ (eA a)⟫_ℂ = 0
      rw [show ρ (eA a) = (ν a : ℂ) • eA a from heig, ha0]
      simp
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by
      have hre := congrArg Complex.re hnorm0
      rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)] at hre
      exact_mod_cast hre))
  refine ⟨U_B, ?_⟩
  conv_lhs => rw [eq_sum_tmul_sliceLeft eA φ₁, map_sum]
  conv_rhs => rw [eq_sum_tmul_sliceLeft eA φ₂]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [TensorProduct.map_tmul, LinearMap.id_apply]
  congr 1
  by_cases ha : 0 < ν a
  · let k : Fin m := ePos.symm ⟨a, ha⟩
    have hk_eq : (ePos k).1 = a := by simp [k]
    have hsq_pos : 0 < Real.sqrt (ν a) := Real.sqrt_pos.mpr ha
    have hne : (Real.sqrt (ν a) : ℂ) ≠ 0 := by exact_mod_cast hsq_pos.ne'
    have hslice_eq :
        sliceLeft (eA a) φ₁ = (Real.sqrt (ν a) : ℂ) • b₁ k := by
      simp [b₁, hk_eq, smul_smul, mul_inv_cancel₀ hne]
    have hslice_eq2 :
        sliceLeft (eA a) φ₂ = (Real.sqrt (ν a) : ℂ) • b₂ k := by
      simp [b₂, hk_eq, smul_smul, mul_inv_cancel₀ hne]
    rw [hslice_eq, map_smul]
    have hUBk : (U_B : H_B →ₗ[ℂ] H_B) (b₁ k) = b₂ k := hUB k
    rw [hUBk, ← hslice_eq2]
  · rw [hzero φ₁ rfl a ha, hzero φ₂ hρ.symm a ha, map_zero]

/-- **Bipartite complete measurement simulation**: any complete measurement `{M_j}_{j ∈ J}` on
Bob's subsystem in a bipartite state `ψ : H_A ⊗[ℂ] H_B` can be simulated by a complete measurement
`{L_j}_{j ∈ J}` on Alice's subsystem together with outcome-dependent local unitaries
`(U_A j, U_B j)`. -/
theorem bipartite_measurement_simulation {H_A H_B J : Type*}
    [NormedAddCommGroup H_A] [InnerProductSpace ℂ H_A] [FiniteDimensional ℂ H_A]
    [NormedAddCommGroup H_B] [InnerProductSpace ℂ H_B] [FiniteDimensional ℂ H_B]
    [Fintype J] [Nonempty J]
    (ψ : H_A ⊗[ℂ] H_B) (M : J → (H_B →ₗ[ℂ] H_B)) (hM : IsCompleteMeasurement M) :
    ∃ (L : J → (H_A →ₗ[ℂ] H_A))
      (U_A : J → (H_A ≃ₗᵢ[ℂ] H_A)) (U_B : J → (H_B ≃ₗᵢ[ℂ] H_B)),
      IsCompleteMeasurement L ∧
      ∀ j, TensorProduct.map LinearMap.id (M j) ψ =
        TensorProduct.map (U_A j : H_A →ₗ[ℂ] H_A) (U_B j : H_B →ₗ[ℂ] H_B)
          (TensorProduct.map (L j) LinearMap.id ψ) := by
  classical
  obtain ⟨r, lam, u_A, u_B, hlam, huA, huB, hψ⟩ := exists_bipartite_schmidt_decomposition ψ
  let P_supp : H_A →ₗ[ℂ] H_A :=
    ∑ l : Fin r, (InnerProductSpace.rankOne ℂ (u_A l) (u_A l) : H_A →ₗ[ℂ] H_A)
  let P_perp : H_A →ₗ[ℂ] H_A := 1 - P_supp
  let D_inv : H_A →ₗ[ℂ] H_A :=
    ∑ l : Fin r, ((lam l : ℂ)⁻¹) •
      (InnerProductSpace.rankOne ℂ (u_A l) (u_A l) : H_A →ₗ[ℂ] H_A)
  have hPsupp_apply (l : Fin r) : P_supp (u_A l) = u_A l := by
    simp only [P_supp, LinearMap.sum_apply, ContinuousLinearMap.coe_coe,
      InnerProductSpace.rankOne_apply]
    have hterm (l' : Fin r) : ⟪u_A l', u_A l⟫_ℂ • u_A l' = if l' = l then u_A l else 0 := by
      by_cases hl : l' = l
      · subst hl; rw [orthonormal_iff_ite.mp huA l' l']; simp
      · rw [orthonormal_iff_ite.mp huA l' l]; simp [hl]
    simp_rw [hterm]
    simp
  have hP_perp_apply (l : Fin r) : P_perp (u_A l) = 0 := by
    simp [P_perp, hPsupp_apply l]
  have hP_perp_adj : LinearMap.adjoint P_perp = P_perp := by
    refine LinearMap.ext fun x ↦ ext_inner_right ℂ fun y ↦ ?_
    rw [LinearMap.adjoint_inner_left]
    simp only [P_perp, P_supp, LinearMap.sub_apply, one_apply_eq_self, LinearMap.sum_apply,
      ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply, inner_sub_left,
      inner_sub_right, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
      inner_conj_symm]
    congr 1
    exact Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
  have hP_perp_idem : P_perp ∘ₗ P_perp = P_perp := by
    refine LinearMap.ext fun x ↦ ?_
    simp only [LinearMap.comp_apply, P_perp, P_supp, LinearMap.sub_apply, one_apply_eq_self,
      LinearMap.sum_apply, ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply,
      map_sub, map_sum, map_smul]
    have hsum_eq :
        (∑ l : Fin r, ⟪u_A l, x⟫_ℂ • ∑ l' : Fin r, ⟪u_A l', u_A l⟫_ℂ • u_A l') =
          ∑ l : Fin r, ⟪u_A l, x⟫_ℂ • u_A l := by
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      congr 1
      have hterm (l' : Fin r) : ⟪u_A l', u_A l⟫_ℂ • u_A l' = if l' = l then u_A l else 0 := by
        by_cases hl : l' = l
        · subst hl; rw [orthonormal_iff_ite.mp huA l' l']; simp
        · rw [orthonormal_iff_ite.mp huA l' l]; simp [hl]
      simp_rw [hterm]
      simp
    have hsum_sub :
        (∑ l : Fin r, ⟪u_A l, x⟫_ℂ • u_A l -
            ∑ l : Fin r, ⟪u_A l, x⟫_ℂ • ∑ l' : Fin r, ⟪u_A l', u_A l⟫_ℂ • u_A l') = 0 := by
      rw [hsum_eq, sub_self]
    have hdist :
        (∑ x_1 : Fin r, ⟪u_A x_1, x⟫_ℂ •
            (u_A x_1 - ∑ d : Fin r, ⟪u_A d, u_A x_1⟫_ℂ • u_A d)) =
          (∑ l : Fin r, ⟪u_A l, x⟫_ℂ • u_A l) -
            ∑ l : Fin r, ⟪u_A l, x⟫_ℂ • ∑ l' : Fin r, ⟪u_A l', u_A l⟫_ℂ • u_A l' := by
      simp_rw [smul_sub, Finset.sum_sub_distrib]
    rw [sub_sub, hdist, hsum_sub, add_zero]
  have hD_inv_adj : LinearMap.adjoint D_inv = D_inv := by
    refine LinearMap.ext fun x ↦ ext_inner_right ℂ fun y ↦ ?_
    rw [LinearMap.adjoint_inner_left]
    simp only [D_inv, LinearMap.sum_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
      InnerProductSpace.rankOne_apply, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
      map_inv₀, Complex.conj_ofReal, inner_conj_symm]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  have hD_inv_apply (l : Fin r) : D_inv (u_A l) = ((lam l : ℂ)⁻¹) • u_A l := by
    simp only [D_inv, LinearMap.sum_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
      InnerProductSpace.rankOne_apply]
    have hterm (l' : Fin r) :
        ((lam l' : ℂ)⁻¹) • (⟪u_A l', u_A l⟫_ℂ • u_A l') =
          if l' = l then ((lam l : ℂ)⁻¹) • u_A l else 0 := by
      by_cases hl : l' = l
      · subst hl; rw [orthonormal_iff_ite.mp huA l' l']; simp
      · rw [orthonormal_iff_ite.mp huA l' l]; simp [hl]
    simp_rw [hterm]
    simp
  let ρ_j (j : J) : H_A →ₗ[ℂ] H_A :=
    reducedDensityLeft (TensorProduct.map LinearMap.id (M j) ψ)
  let nA := Module.finrank ℂ H_A
  let hpos_j (j : J) := isPositive_reducedDensityLeft (TensorProduct.map LinearMap.id (M j) ψ)
  let eT_j (j : J) := (hpos_j j).isSymmetric.eigenvectorBasis (rfl : Module.finrank ℂ H_A = nA)
  let eigT_j (j : J) := (hpos_j j).isSymmetric.eigenvalues (rfl : Module.finrank ℂ H_A = nA)
  let S_j (j : J) : H_A →ₗ[ℂ] H_A :=
    ∑ a : Fin nA, (Real.sqrt (eigT_j j a) : ℂ) •
      (InnerProductSpace.rankOne ℂ (eT_j j a) (eT_j j a) : H_A →ₗ[ℂ] H_A)
  have hS_adj (j : J) : LinearMap.adjoint (S_j j) = S_j j := by
    refine LinearMap.ext fun x ↦ ext_inner_right ℂ fun y ↦ ?_
    rw [LinearMap.adjoint_inner_left]
    simp only [S_j, LinearMap.sum_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
      InnerProductSpace.rankOne_apply, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal, inner_conj_symm]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  have hS_sq (j : J) : S_j j ∘ₗ S_j j = ρ_j j := by
    have heigT_nn (a : Fin nA) : 0 ≤ eigT_j j a :=
      (hpos_j j).nonneg_eigenvalues (rfl : Module.finrank ℂ H_A = nA) a
    apply (eT_j j).toBasis.ext
    intro a
    have hS_e (a' : Fin nA) : S_j j (eT_j j a') = (Real.sqrt (eigT_j j a') : ℂ) • eT_j j a' := by
      simp only [S_j, LinearMap.sum_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
        InnerProductSpace.rankOne_apply]
      have hterm (b : Fin nA) :
          (Real.sqrt (eigT_j j b) : ℂ) • (⟪eT_j j b, eT_j j a'⟫_ℂ • eT_j j b) =
            if b = a' then (Real.sqrt (eigT_j j a') : ℂ) • eT_j j a' else 0 := by
        by_cases hb : b = a'
        · subst hb; rw [orthonormal_iff_ite.mp (eT_j j).orthonormal b b]; simp
        · rw [orthonormal_iff_ite.mp (eT_j j).orthonormal b a']; simp [hb]
      simp_rw [hterm]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hT_e : ρ_j j (eT_j j a) = (eigT_j j a : ℂ) • eT_j j a :=
      (hpos_j j).isSymmetric.apply_eigenvectorBasis (rfl : Module.finrank ℂ H_A = nA) a
    change S_j j (S_j j (eT_j j a)) = ρ_j j (eT_j j a)
    rw [hS_e a, map_smul, hS_e a, smul_smul, hT_e]
    have hsq : (Real.sqrt (eigT_j j a) : ℂ) * (Real.sqrt (eigT_j j a) : ℂ) = (eigT_j j a : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt (heigT_nn a)
    rw [hsq]
  have hρ_Pperp (j : J) : ρ_j j ∘ₗ P_perp = 0 := by
    refine LinearMap.ext fun x ↦ ext_inner_left ℂ fun y ↦ ?_
    change ⟪y, ρ_j j (P_perp x)⟫_ℂ = ⟪y, (0 : H_A)⟫_ℂ
    dsimp only [ρ_j]
    rw [← inner_sliceLeft_eq_inner_reducedDensityLeft]
    have hslice0 :
        sliceLeft (P_perp x) (TensorProduct.map (LinearMap.id : H_A →ₗ[ℂ] H_A) (M j) ψ) = 0 := by
      rw [hψ, map_sum, map_sum]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      simp only [map_smul, TensorProduct.map_tmul, LinearMap.id_apply, sliceLeft_tmul]
      have h0 : ⟪P_perp x, u_A l⟫_ℂ = 0 := by
        calc
          ⟪P_perp x, u_A l⟫_ℂ = ⟪x, LinearMap.adjoint P_perp (u_A l)⟫_ℂ :=
            (LinearMap.adjoint_inner_right P_perp x (u_A l)).symm
          _ = ⟪x, P_perp (u_A l)⟫_ℂ := by rw [hP_perp_adj]
          _ = 0 := by rw [hP_perp_apply l, inner_zero_right]
      rw [h0, zero_smul, smul_zero]
    rw [hslice0, inner_zero_left, inner_zero_right]
  have hS_Pperp (j : J) : S_j j ∘ₗ P_perp = 0 := by
    apply LinearMap.ext
    intro x
    have hnorm0 : ⟪S_j j (P_perp x), S_j j (P_perp x)⟫_ℂ = 0 := by
      calc
        ⟪S_j j (P_perp x), S_j j (P_perp x)⟫_ℂ
            = ⟪P_perp x, (LinearMap.adjoint (S_j j) ∘ₗ S_j j) (P_perp x)⟫_ℂ := by
              rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right]
        _ = ⟪P_perp x, ρ_j j (P_perp x)⟫_ℂ := by rw [hS_adj j, hS_sq j]
        _ = 0 := by
            have h0 := DFunLike.congr_fun (hρ_Pperp j) x
            change ρ_j j (P_perp x) = 0 at h0
            rw [h0, inner_zero_right]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by
      have hre := congrArg Complex.re hnorm0
      rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)] at hre
      exact_mod_cast hre))
  have hPperp_S (j : J) : P_perp ∘ₗ S_j j = 0 := by
    have hadj0 : LinearMap.adjoint (S_j j ∘ₗ P_perp) = 0 := by rw [hS_Pperp j, map_zero]
    rw [LinearMap.adjoint_comp, hS_adj j, hP_perp_adj] at hadj0
    exact hadj0
  have hPsupp_S (j : J) : P_supp ∘ₗ S_j j = S_j j := by
    have h : (1 - P_perp) ∘ₗ S_j j = S_j j := by
      apply LinearMap.ext
      intro x
      simp only [LinearMap.comp_apply, LinearMap.sub_apply, one_apply_eq_self]
      have h0 : P_perp (S_j j x) = 0 := DFunLike.congr_fun (hPperp_S j) x
      rw [h0, sub_zero]
    simpa [P_perp] using h
  let P : J → H_A →ₗ[ℂ] H_A := fun j ↦ S_j j ∘ₗ D_inv
  have hPperp_P (j : J) : P_perp ∘ₗ P j = 0 := by
    simp only [P, ← LinearMap.comp_assoc, hPperp_S j, LinearMap.zero_comp]
  have hsim_P (j : J) :
      ∃ U_Bj : H_B ≃ₗᵢ[ℂ] H_B,
        TensorProduct.map (LinearMap.id : H_A →ₗ[ℂ] H_A) (U_Bj : H_B →ₗ[ℂ] H_B)
          (TensorProduct.map (P j) LinearMap.id ψ) =
          TensorProduct.map LinearMap.id (M j) ψ := by
    apply exists_right_unitary_of_reducedDensityLeft_eq
    refine LinearMap.ext fun x ↦ ext_inner_left ℂ fun y ↦ ?_
    rw [← inner_sliceLeft_eq_inner_reducedDensityLeft]
    change ⟪sliceLeft x (TensorProduct.map (P j) LinearMap.id ψ),
        sliceLeft y (TensorProduct.map (P j) LinearMap.id ψ)⟫_ℂ = ⟪y, ρ_j j x⟫_ℂ
    have hsl_P (z : H_A) :
        sliceLeft z (TensorProduct.map (P j) (LinearMap.id : H_B →ₗ[ℂ] H_B) ψ) =
          ∑ l : Fin r, ⟪S_j j z, u_A l⟫_ℂ • u_B l := by
      rw [hψ, map_sum, map_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp only [map_smul, TensorProduct.map_tmul, LinearMap.id_apply, sliceLeft_tmul]
      have hPl : P j (u_A l) = ((lam l : ℂ)⁻¹) • S_j j (u_A l) := by
        simp [P, LinearMap.comp_apply, hD_inv_apply l, map_smul]
      have hne : (lam l : ℂ) ≠ 0 := by exact_mod_cast (hlam l).ne'
      rw [hPl, inner_smul_right, smul_smul, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
      have hSz : ⟪z, S_j j (u_A l)⟫_ℂ = ⟪S_j j z, u_A l⟫_ℂ := by
        rw [← LinearMap.adjoint_inner_left, hS_adj j]
      rw [hSz]
    rw [hsl_P x, hsl_P y]
    simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right,
      orthonormal_iff_ite.mp huB, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hPsupp_mul :
        (∑ l : Fin r, ⟪S_j j y, u_A l⟫_ℂ * starRingEnd ℂ ⟪S_j j x, u_A l⟫_ℂ) =
          ⟪(P_supp ∘ₗ S_j j) y, S_j j x⟫_ℂ := by
      simp only [LinearMap.comp_apply, P_supp, LinearMap.sum_apply, ContinuousLinearMap.coe_coe,
        InnerProductSpace.rankOne_apply, sum_inner, inner_smul_left, inner_conj_symm]
    have hPsupp_eq : ⟪(P_supp ∘ₗ S_j j) y, S_j j x⟫_ℂ = ⟪y, ρ_j j x⟫_ℂ := by
      have hadj_supp : LinearMap.adjoint P_supp = P_supp := by
        refine LinearMap.ext fun z ↦ ext_inner_right ℂ fun w ↦ ?_
        rw [LinearMap.adjoint_inner_left]
        simp only [P_supp, LinearMap.sum_apply, ContinuousLinearMap.coe_coe,
          InnerProductSpace.rankOne_apply, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
          inner_conj_symm]
        exact Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
      calc
        ⟪(P_supp ∘ₗ S_j j) y, S_j j x⟫_ℂ
            = ⟪S_j j y, P_supp (S_j j x)⟫_ℂ := by
              rw [LinearMap.comp_apply, ← LinearMap.adjoint_inner_right, hadj_supp]
        _ = ⟪S_j j y, (P_supp ∘ₗ S_j j) x⟫_ℂ := rfl
        _ = ⟪S_j j y, S_j j x⟫_ℂ := by rw [hPsupp_S j]
        _ = ⟪y, (LinearMap.adjoint (S_j j) ∘ₗ S_j j) x⟫_ℂ := by
              rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right]
        _ = ⟪y, ρ_j j x⟫_ℂ := by rw [hS_adj j, hS_sq j]
    exact hPsupp_mul.trans hPsupp_eq
  have hsum_P_adj : ∑ j : J, LinearMap.adjoint (P j) ∘ₗ P j = P_supp := by
    have hsum_rho : ∑ j : J, ρ_j j =
        ∑ l : Fin r, (lam l ^ 2 : ℂ) •
          (InnerProductSpace.rankOne ℂ (u_A l) (u_A l) : H_A →ₗ[ℂ] H_A) := by
      refine LinearMap.ext fun x ↦ ext_inner_left ℂ fun y ↦ ?_
      simp only [LinearMap.sum_apply, inner_sum]
      let vx : H_B := ∑ l : Fin r, ((lam l : ℂ) * ⟪x, u_A l⟫_ℂ) • u_B l
      let vy : H_B := ∑ l : Fin r, ((lam l : ℂ) * ⟪y, u_A l⟫_ℂ) • u_B l
      have hterm (j : J) : ⟪y, ρ_j j x⟫_ℂ = ⟪M j vx, M j vy⟫_ℂ := by
        dsimp only [ρ_j]
        rw [← inner_sliceLeft_eq_inner_reducedDensityLeft]
        have hsl (z : H_A) :
            sliceLeft z (TensorProduct.map (LinearMap.id : H_A →ₗ[ℂ] H_A) (M j) ψ) =
              M j (∑ l : Fin r, ((lam l : ℂ) * ⟪z, u_A l⟫_ℂ) • u_B l) := by
          rw [hψ, map_sum, map_sum, map_sum]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          simp only [map_smul, TensorProduct.map_tmul, LinearMap.id_apply, sliceLeft_tmul,
            smul_smul]
        rw [hsl x, hsl y]
      simp_rw [hterm]
      have hM_sum : (∑ j : J, ⟪M j vx, M j vy⟫_ℂ) = ⟪vx, vy⟫_ℂ := by
        have hcompM : ∑ j : J, LinearMap.adjoint (M j) ∘ₗ M j = 1 :=
          (isCompleteMeasurement_iff M).mp hM
        have h := congrArg (fun T : H_B →ₗ[ℂ] H_B ↦ ⟪vx, T vy⟫_ℂ) hcompM
        simpa only [LinearMap.sum_apply, LinearMap.comp_apply, inner_sum,
          LinearMap.adjoint_inner_right, one_apply_eq_self] using h
      rw [hM_sum]
      simp only [vx, vy, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
        orthonormal_iff_ite.mp huB, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        LinearMap.smul_apply, ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply,
        map_mul, Complex.conj_ofReal]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [inner_conj_symm (u_A l) x]
      ring
    have h_each (j : J) : LinearMap.adjoint (P j) ∘ₗ P j = D_inv ∘ₗ ρ_j j ∘ₗ D_inv := by
      calc
        LinearMap.adjoint (P j) ∘ₗ P j
            = (LinearMap.adjoint D_inv ∘ₗ LinearMap.adjoint (S_j j)) ∘ₗ (S_j j ∘ₗ D_inv) := by
              simp [P, LinearMap.adjoint_comp]
        _ = D_inv ∘ₗ (S_j j ∘ₗ S_j j) ∘ₗ D_inv := by
              rw [hD_inv_adj, hS_adj j]; simp only [LinearMap.comp_assoc]
        _ = D_inv ∘ₗ ρ_j j ∘ₗ D_inv := by rw [hS_sq j]
    apply LinearMap.ext
    intro x
    rw [LinearMap.sum_apply]
    simp_rw [h_each, LinearMap.comp_apply, ← map_sum, ← LinearMap.sum_apply, hsum_rho]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply,
      ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply, map_sum, map_smul,
      hD_inv_apply, P_supp, smul_smul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hD_inner : ⟪u_A l, D_inv x⟫_ℂ = ((lam l : ℂ)⁻¹) * ⟪u_A l, x⟫_ℂ := by
      calc
        ⟪u_A l, D_inv x⟫_ℂ = ⟪LinearMap.adjoint D_inv (u_A l), x⟫_ℂ :=
          (LinearMap.adjoint_inner_left D_inv x (u_A l)).symm
        _ = ⟪D_inv (u_A l), x⟫_ℂ := by rw [hD_inv_adj]
        _ = ((lam l : ℂ)⁻¹) * ⟪u_A l, x⟫_ℂ := by
          rw [hD_inv_apply l, inner_smul_left, map_inv₀, Complex.conj_ofReal]
    rw [hD_inner]
    have hne : (lam l : ℂ) ≠ 0 := by exact_mod_cast (hlam l).ne'
    congr 1
    field_simp [hne]
  let j₀ : J := Classical.arbitrary J
  let L : J → H_A →ₗ[ℂ] H_A := fun j ↦ if j = j₀ then P j + P_perp else P j
  have hL_comp : IsCompleteMeasurement L := by
    rw [isCompleteMeasurement_iff]
    have hterm (j : J) :
        LinearMap.adjoint (L j) ∘ₗ L j =
          (LinearMap.adjoint (P j) ∘ₗ P j) + if j = j₀ then P_perp else 0 := by
      by_cases hj : j = j₀
      · subst hj
        have hP_Pperp_term : LinearMap.adjoint (P j₀) ∘ₗ P_perp = 0 := by
          refine LinearMap.ext fun z ↦ ext_inner_right ℂ fun y ↦ ?_
          rw [LinearMap.comp_apply, LinearMap.adjoint_inner_left, LinearMap.zero_apply,
            inner_zero_left]
          have h0 : (P_perp ∘ₗ P j₀) y = 0 := DFunLike.congr_fun (hPperp_P j₀) y
          rw [LinearMap.comp_apply] at h0
          calc
            ⟪P_perp z, P j₀ y⟫_ℂ = ⟪z, LinearMap.adjoint P_perp (P j₀ y)⟫_ℂ := by
              rw [LinearMap.adjoint_inner_right]
            _ = ⟪z, P_perp (P j₀ y)⟫_ℂ := by rw [hP_perp_adj]
            _ = 0 := by rw [h0, inner_zero_right]
        have hPperp_P_term : LinearMap.adjoint P_perp ∘ₗ P j₀ = 0 := by
          rw [hP_perp_adj, hPperp_P j₀]
        have hL_eq : L j₀ = P j₀ + P_perp := by simp [L]
        calc
          LinearMap.adjoint (L j₀) ∘ₗ L j₀
              = LinearMap.adjoint (P j₀ + P_perp) ∘ₗ (P j₀ + P_perp) := by rw [hL_eq]
          _ = (LinearMap.adjoint (P j₀) ∘ₗ P j₀ + LinearMap.adjoint (P j₀) ∘ₗ P_perp) +
                (LinearMap.adjoint P_perp ∘ₗ P j₀ + LinearMap.adjoint P_perp ∘ₗ P_perp) := by
                simp only [map_add, LinearMap.add_comp, LinearMap.comp_add]
                abel
          _ = (LinearMap.adjoint (P j₀) ∘ₗ P j₀) + P_perp := by
                rw [hP_Pperp_term, hPperp_P_term, hP_perp_adj, hP_perp_idem, add_zero, zero_add]
          _ = (LinearMap.adjoint (P j₀) ∘ₗ P j₀) + if j₀ = j₀ then P_perp else 0 := by
                simp
      · simp [L, hj]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq',
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h (Finset.mem_univ j₀))), hsum_P_adj]
    simp [P_perp]
  choose U_B hUB_sim using hsim_P
  refine ⟨L, fun _ ↦ LinearIsometryEquiv.refl ℂ H_A, U_B, hL_comp, fun j ↦ ?_⟩
  have hL_psi :
      TensorProduct.map (L j) (LinearMap.id : H_B →ₗ[ℂ] H_B) ψ =
        TensorProduct.map (P j) (LinearMap.id : H_B →ₗ[ℂ] H_B) ψ := by
    by_cases hj : j = j₀
    · have hPperp_psi : TensorProduct.map P_perp (LinearMap.id : H_B →ₗ[ℂ] H_B) ψ = 0 := by
        rw [hψ, map_sum]
        refine Finset.sum_eq_zero fun l _ ↦ ?_
        simp [TensorProduct.map_tmul, hP_perp_apply l]
      simp only [L, hj, ↓reduceIte, TensorProduct.map_add_left, LinearMap.add_apply,
        hPperp_psi, add_zero]
    · simp [L, hj]
  change _ = TensorProduct.map (LinearMap.id : H_A →ₗ[ℂ] H_A) (U_B j : H_B →ₗ[ℂ] H_B)
    (TensorProduct.map (L j) LinearMap.id ψ)
  rw [hL_psi, hUB_sim j]

end BipartiteSimulation

end Papers.arxiv_2411_10710
