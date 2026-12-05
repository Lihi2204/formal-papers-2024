module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongru Zhao, Aaron J. Molstad, Adam J.
   Rothman, "Subspace decompositions for association structure learning in multivariate
   categorical response regression", arXiv:2410.04356 (v1), https://arxiv.org/abs/2410.04356.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_04356.Defs
public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Tensor Isomorphism, Helmert Contrast Basis, and Orthogonal Subspace Decomposition

Formalization of `arXiv:2410.04356v1` (Sections 1 and 2.2) under standard Lean axioms.

## Source correspondence

* Section 1 (`\label{eq:multinom_example}`): `logOddsZeroSubspace2x2`, `vecTwoTwo_eq_const`,
  `helmertContrast_two`, `vecJ_mem_stackedBasis_one_iff_mem_logOddsZeroSubspace2x2`,
  `softmaxProb_eq_prod_marginals_of_mem_logOddsZeroSubspace2x2`.
* Example 1 (`\label{example:subspace_decomposition_2}`): `prod_two_three_eq_six`,
  `assocSpace_two_two`, `interactionParamCount_two_three`, `example1_pairwise_ortho`,
  `example1_isInternal`, `example1_isInternalE`, `example1_tensorIsoJ_image`,
  `example1_helmert_decomposition`.
* Lemma 1 (`\label{lem:isomorphism_T}`): `subspaceTensorProd`,
  `tensorIsoJ_tprod_eq_vecJ_outerProd`, `tensorIsoJ_tprod_eq_colMajorKron`,
  `tensorIsoJ_comp_piTensorProduct_map`, `tensorIsoJ_map_subspaceTensorProd_colMajorKron`,
  `tensorIsoJ_map_interactionSubspaces`.
* Helmert basis & Lemma 2 (`\label{lem:decomposition}`): `isContrastBasis_helmertContrast`,
  `isOrthonormalCols_interactionBasis`, `interactionBasis_transpose_mul_eq_zero`,
  `isOrthonormalCols_stackedBasis`, `sum_interactionBasis_mul_transpose_eq_one`,
  `sum_interactionBasis_ne_empty_mul_transpose`, `identifiabilityProj_mul_stackedBasis`,
  `interactionSubspace`, `interactionSubspaceE`, `pairwise_ortho_interactionSubspaceE`,
  `isInternal_interactionSubspaceE`, `isInternal_interactionSubspace`,
  `starProjection_interactionSubspaceE`.
-/

public section

namespace Papers.arxiv_2410_04356

open scoped Matrix InnerProductSpace BigOperators TensorProduct

/-! ### 1. Subspace tensor products and Lemma 1 -/

section SubspaceTensorProd
variable {q : ℕ}

/-- Canonical tensor product of coordinate subspaces `V k ≤ (Fin (J k) → ℝ)` inside
$\bigotimes_k \mathbb{R}^{J_k}$. -/
noncomputable def subspaceTensorProd {J : Fin q → ℕ}
    (V : (k : Fin q) → Submodule ℝ (Fin (J k) → ℝ)) :
    Submodule ℝ (⨂[ℝ] k : Fin q, (Fin (J k) → ℝ)) :=
  LinearMap.range (PiTensorProduct.map fun k ↦ (V k).subtype)
theorem subspaceTensorProd_def {J : Fin q → ℕ} (V : (k : Fin q) → Submodule ℝ (Fin (J k) → ℝ)) :
    subspaceTensorProd V = LinearMap.range (PiTensorProduct.map fun k ↦ (V k).subtype) := by rfl
@[simp, grind =] theorem mem_subspaceTensorProd {J : Fin q → ℕ}
    {V : (k : Fin q) → Submodule ℝ (Fin (J k) → ℝ)} {t : ⨂[ℝ] k : Fin q, (Fin (J k) → ℝ)} :
    t ∈ subspaceTensorProd V ↔
      ∃ x : ⨂[ℝ] k : Fin q, V k, (PiTensorProduct.map fun k ↦ (V k).subtype) x = t := by rfl

/-- `subspaceTensorProd V` equals the `ℝ`-span of pure tensors `⨂ₜ[ℝ] k, v k` with `v k ∈ V k`. -/
theorem subspaceTensorProd_eq_span_tprod {J : Fin q → ℕ}
    (V : (k : Fin q) → Submodule ℝ (Fin (J k) → ℝ)) :
    subspaceTensorProd V = Submodule.span ℝ
      {t | ∃ v : (k : Fin q) → Fin (J k) → ℝ, (∀ k, v k ∈ V k) ∧ t = ⨂ₜ[ℝ] k, v k} := by
  refine le_antisymm ?_ (Submodule.span_le.mpr fun _ ⟨v, hv, ht⟩ ↦
    ⟨⨂ₜ[ℝ] k, ⟨v k, hv k⟩, ht ▸ by rw [PiTensorProduct.map_tprod]; rfl⟩)
  rintro _ ⟨x, rfl⟩; induction x using PiTensorProduct.induction_on with
  | smul_tprod r u =>
    rw [map_smul, PiTensorProduct.map_tprod]
    exact Submodule.smul_mem _ r (Submodule.subset_span ⟨fun k ↦ (u k : _), fun k ↦ (u k).2, rfl⟩)
  | add x y hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy

/-- Every pure tensor whose factors lie in `V k` belongs to `subspaceTensorProd V`. -/
theorem tprod_mem_subspaceTensorProd {J : Fin q → ℕ}
    {V : (k : Fin q) → Submodule ℝ (Fin (J k) → ℝ)} {v : (k : Fin q) → Fin (J k) → ℝ}
    (hv : ∀ k, v k ∈ V k) : (⨂ₜ[ℝ] k, v k) ∈ subspaceTensorProd V := by
  rw [subspaceTensorProd_eq_span_tprod]; exact Submodule.subset_span ⟨v, hv, rfl⟩

/-- `tensorIsoJ J` sends a pure tensor to the vectorization of its outer product. -/
theorem tensorIsoJ_tprod_eq_vecJ_outerProd (J : Fin q → ℕ) (v : (k : Fin q) → Fin (J k) → ℝ) :
    tensorIsoJ J (⨂ₜ[ℝ] k, v k) = vecJ J (Matrix.outerProd v) := by
  rw [tensorIsoJ_tprod, vecJ_outerProd]

/-- `tensorIsoJ J` sends pure tensors to the column-major Kronecker product of single-column
matrices `(v k) ↦ col`. -/
theorem tensorIsoJ_tprod_eq_colMajorKron (J : Fin q → ℕ) (v : (k : Fin q) → Fin (J k) → ℝ) :
    tensorIsoJ J (⨂ₜ[ℝ] k, v k) =
      colMajorKron (fun k ↦ Matrix.of fun i (_ : Fin 1) ↦ v k i) *ᵥ (fun _ ↦ 1) := by
  rw [tensorIsoJ_tprod, show (fun _ : Fin (∏ k : Fin q, 1) ↦ (1 : ℝ)) =
      Matrix.iteratedKroneckerVec (fun (_ : Fin q) (_ : Fin 1) ↦ (1 : ℝ)) from by
    ext p; obtain ⟨j, rfl⟩ := (Matrix.colMajorEquiv (fun _ : Fin q ↦ 1)).surjective p
    simp [Matrix.iteratedKroneckerVec_colMajorEquiv], colMajorKron_mulVec_iteratedKroneckerVec]
  congr 1; ext k i; simp [Matrix.mulVec, dotProduct]

/-- Intertwining between `PiTensorProduct.map` and `colMajorKron` under `tensorIsoJ`. -/
theorem tensorIsoJ_comp_piTensorProduct_map {M N : Fin q → ℕ}
    (A : (k : Fin q) → Matrix (Fin (M k)) (Fin (N k)) ℝ) :
    (tensorIsoJ M : (⨂[ℝ] k : Fin q, (Fin (M k) → ℝ)) →ₗ[ℝ] (Fin (∏ k, M k) → ℝ)) ∘ₗ
        PiTensorProduct.map (fun k ↦ (A k).mulVecLin) =
      (colMajorKron A).mulVecLin ∘ₗ
        (tensorIsoJ N : (⨂[ℝ] k : Fin q, (Fin (N k) → ℝ)) →ₗ[ℝ] (Fin (∏ k, N k) → ℝ)) := by
  refine PiTensorProduct.ext <| MultilinearMap.ext fun v ↦ ?_
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, PiTensorProduct.map_tprod, Matrix.mulVecLin_apply,
    tensorIsoJ_tprod, colMajorKron_mulVec_iteratedKroneckerVec]

private lemma piTensorProduct_map_surjective {ι : Type*}
    {s t : ι → Type*} [(i : ι) → AddCommMonoid (s i)] [(i : ι) → Module ℝ (s i)]
    [(i : ι) → AddCommMonoid (t i)] [(i : ι) → Module ℝ (t i)]
    {f : (i : ι) → s i →ₗ[ℝ] t i} (hf : ∀ i, Function.Surjective (f i)) :
    Function.Surjective (PiTensorProduct.map f) := by
  intro y; induction y using PiTensorProduct.induction_on with
  | smul_tprod r u =>
    choose g hg using fun i ↦ hf i (u i)
    exact ⟨r • ⨂ₜ[ℝ] i, g i, by rw [map_smul, PiTensorProduct.map_tprod]; simp_rw [hg]⟩
  | add x y hx hy => obtain ⟨x', rfl⟩ := hx; obtain ⟨y', rfl⟩ := hy; exact ⟨x' + y', map_add _ _ _⟩

private lemma range_mulVecLin_reindex_col {m n n' : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (e : Fin n ≃ Fin n') :
    LinearMap.range (A.reindex (Equiv.refl _) e).mulVecLin = LinearMap.range A.mulVecLin := by
  ext y; simp only [LinearMap.mem_range, Matrix.mulVecLin_apply]
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨fun j ↦ x (e j), ?_⟩, fun ⟨x, hx⟩ ↦ ⟨fun j' ↦ x (e.symm j'), ?_⟩⟩ <;>
    · rw [← hx]; ext i; simp [Matrix.mulVec, dotProduct, ← e.sum_comp]

/-- `tensorIsoJ J` maps the subspace tensor product of column spaces `range (A k)` onto the
column space of `colMajorKron A`. -/
theorem tensorIsoJ_map_subspaceTensorProd_colMajorKron {J N : Fin q → ℕ}
    (A : (k : Fin q) → Matrix (Fin (J k)) (Fin (N k)) ℝ) :
    Submodule.map (tensorIsoJ J : _ →ₗ[ℝ] _)
        (subspaceTensorProd fun k ↦ LinearMap.range (A k).mulVecLin) =
      LinearMap.range (colMajorKron A).mulVecLin := by
  have hrange : LinearMap.range (PiTensorProduct.map fun k ↦ (A k).mulVecLin) =
      subspaceTensorProd (fun k ↦ LinearMap.range (A k).mulVecLin) := by
    rw [show PiTensorProduct.map (fun k ↦ (A k).mulVecLin) =
        PiTensorProduct.map (fun k ↦ (LinearMap.range (A k).mulVecLin).subtype) ∘ₗ
          PiTensorProduct.map (fun k ↦ (A k).mulVecLin.rangeRestrict) from by
        rw [← PiTensorProduct.map_comp]; rfl,
      LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr
        (piTensorProduct_map_surjective fun k ↦ (A k).mulVecLin.surjective_rangeRestrict)),
      subspaceTensorProd_def]
  rw [← hrange, ← LinearMap.range_comp, tensorIsoJ_comp_piTensorProduct_map,
    LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr (tensorIsoJ N).surjective)]

/-- For `S : Finset (Fin q)` with `∀ k, 0 < J k`, `tensorIsoJ J` maps the tensor product of
`range (U k)` (`k ∈ S`) and `span {1}` (`k ∉ S`) onto `range (interactionBasis J U S)`. -/
theorem tensorIsoJ_map_interactionSubspaces {J : Fin q → ℕ} (hJ : ∀ k, 0 < J k)
    (U : (k : Fin q) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ) (S : Finset (Fin q)) :
    Submodule.map (tensorIsoJ J : _ →ₗ[ℝ] _) (subspaceTensorProd fun k ↦
        if k ∈ S then LinearMap.range (U k).mulVecLin
        else Submodule.span ℝ {fun _ : Fin (J k) ↦ (1 : ℝ)}) =
      LinearMap.range (interactionBasis J U S).mulVecLin := by
  have hfactor : (fun k ↦ if k ∈ S then LinearMap.range (U k).mulVecLin
      else Submodule.span ℝ {fun _ : Fin (J k) ↦ (1 : ℝ)}) =
      fun k ↦ LinearMap.range (interactionFactor J U S k).mulVecLin := by
    funext k; by_cases hk : k ∈ S
    · simp only [hk, ↓reduceIte, interactionFactor_of_mem]
      exact (range_mulVecLin_reindex_col (U k) _).symm
    · simp only [hk, ↓reduceIte]
      have hc : (Real.sqrt (J k : ℝ))⁻¹ ≠ 0 :=
        inv_ne_zero (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (hJ k)))
      let c₀ : Fin (if k ∈ S then J k - 1 else 1) := ⟨0, by simp [hk]⟩
      have hcol : ∀ x, interactionFactor J U S k *ᵥ x =
          ((Real.sqrt (J k : ℝ))⁻¹ * x c₀) • (fun _ : Fin (J k) ↦ (1 : ℝ)) := fun x ↦ by
        ext i; rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single c₀
          (fun c _ h ↦ absurd (Fin.ext (by have := c.isLt; simp [hk] at this; omega)) h)
          (fun h ↦ absurd (Finset.mem_univ c₀) h), interactionFactor_of_notMem J U hk]
        simp [mul_comm]
      ext y; simp only [Submodule.mem_span_singleton, LinearMap.mem_range, Matrix.mulVecLin_apply]
      exact ⟨fun ⟨a, ha⟩ ↦ ⟨fun _ ↦ a / (Real.sqrt (J k : ℝ))⁻¹,
        by rw [hcol, mul_div_cancel₀ _ hc, ha]⟩, fun ⟨x, hx⟩ ↦ ⟨_, hx ▸ (hcol x).symm⟩⟩
  rw [hfactor, tensorIsoJ_map_subspaceTensorProd_colMajorKron, interactionBasis_def]
  exact (range_mulVecLin_reindex_col _ _).symm

end SubspaceTensorProd

/-! ### 2. Contrast basis properties and the Helmert contrast matrix -/

section Helmert

/-- Any `IsContrastBasis U` on `Fin m × Fin r` forces `1 ≤ m`. -/
theorem IsContrastBasis.one_le {m r : ℕ} {U : Matrix (Fin m) (Fin r) ℝ}
    (hU : IsContrastBasis U) : 1 ≤ m := by have := (isContrastBasis_iff.mp hU).2.2; omega

/-- Any `IsContrastBasis U` on `Fin m × Fin r` forces `0 < m`. -/
theorem IsContrastBasis.pos {m r : ℕ} {U : Matrix (Fin m) (Fin r) ℝ}
    (hU : IsContrastBasis U) : 0 < m := hU.one_le

private lemma helmertContrast_sum_map {m : ℕ} (hm : 1 ≤ m) (j : Fin (m - 1))
    (f : ℝ → ℝ) (hf0 : f 0 = 0) :
    (∑ i : Fin m, f (helmertContrast m i j)) =
      ((j : ℕ) + 1 : ℝ) * f (1 / Real.sqrt (((j : ℕ) + 1 : ℝ) * ((j : ℕ) + 2 : ℝ))) +
      f (-((j : ℕ) + 1 : ℝ) / Real.sqrt (((j : ℕ) + 1 : ℝ) * ((j : ℕ) + 2 : ℝ))) := by
  let s : ℝ := Real.sqrt (((j : ℕ) + 1 : ℝ) * ((j : ℕ) + 2 : ℝ))
  have hsplit : ∀ i : Fin m, f (helmertContrast m i j) =
      (if (i : ℕ) ≤ (j : ℕ) then f (1 / s) else 0) +
      (if (i : ℕ) = (j : ℕ) + 1 then f (-((j : ℕ) + 1 : ℝ) / s) else 0) := fun i ↦ by
    by_cases h1 : (i : ℕ) ≤ (j : ℕ)
    · simp [helmertContrast_apply, h1, show (i : ℕ) ≠ (j : ℕ) + 1 by omega, s]
    · by_cases h2 : (i : ℕ) = (j : ℕ) + 1 <;> simp [helmertContrast_apply, h1, h2, s, hf0]
  have hle : (Finset.univ.filter (fun i : Fin m ↦ (i : ℕ) ≤ (j : ℕ))).card = (j : ℕ) + 1 := by
    have hk : (j : ℕ) < m := by omega
    rw [show Finset.univ.filter (fun i : Fin m ↦ (i : ℕ) ≤ (j : ℕ)) =
        Finset.image (Fin.castLE hk) Finset.univ by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun hi ↦ ⟨⟨i.1, Nat.lt_succ_of_le hi⟩, Fin.ext rfl⟩,
        fun ⟨a, ha⟩ ↦ ha ▸ Nat.le_of_lt_succ a.isLt⟩,
      Finset.card_image_of_injective _ (Fin.castLE_injective hk), Finset.card_fin]
  have heq : (Finset.univ.filter (fun i : Fin m ↦ (i : ℕ) = (j : ℕ) + 1)).card = 1 := by
    rw [show Finset.univ.filter (fun i : Fin m ↦ (i : ℕ) = (j : ℕ) + 1) =
      {⟨(j : ℕ) + 1, by omega⟩} by ext i; simp [Fin.ext_iff], Finset.card_singleton]
  simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, nsmul_eq_mul, hle, heq]; push_cast; rw [one_mul]

private lemma helmertContrast_sum_col {m : ℕ} (hm : 1 ≤ m) (j : Fin (m - 1)) :
    (∑ i : Fin m, helmertContrast m i j) = 0 := by
  have h := helmertContrast_sum_map hm j id rfl; simp only [id_eq] at h; rw [h]; ring

private lemma helmertContrast_dot_self {m : ℕ} (hm : 1 ≤ m) (j : Fin (m - 1)) :
    (∑ i : Fin m, helmertContrast m i j * helmertContrast m i j) = 1 := by
  rw [helmertContrast_sum_map hm j (fun x ↦ x * x) (mul_zero 0)]
  let a : ℝ := ((j : ℕ) + 1 : ℝ) * ((j : ℕ) + 2 : ℝ); have ha : 0 < a := by positivity
  calc ((j : ℕ) + 1 : ℝ) * (1 / Real.sqrt a * (1 / Real.sqrt a)) +
        (-((j : ℕ) + 1 : ℝ) / Real.sqrt a * (-((j : ℕ) + 1 : ℝ) / Real.sqrt a))
      = a / (Real.sqrt a * Real.sqrt a) := by dsimp only [a]; ring
    _ = 1 := by rw [Real.mul_self_sqrt ha.le, div_self ha.ne']

private lemma helmertContrast_dot_lt {m : ℕ} (hm : 1 ≤ m) {j₁ j₂ : Fin (m - 1)}
    (h12 : (j₁ : ℕ) < (j₂ : ℕ)) :
    (∑ i : Fin m, helmertContrast m i j₁ * helmertContrast m i j₂) = 0 := by
  let c₂ : ℝ := 1 / Real.sqrt (((j₂ : ℕ) + 1 : ℝ) * ((j₂ : ℕ) + 2 : ℝ))
  have hterm : ∀ i : Fin m,
      helmertContrast m i j₁ * helmertContrast m i j₂ = helmertContrast m i j₁ * c₂ := fun i ↦ by
    rw [helmertContrast_apply m i j₂]; by_cases hi : (i : ℕ) ≤ (j₂ : ℕ)
    · simp [hi, c₂]
    · simp [helmertContrast_apply, show ¬ (i : ℕ) ≤ (j₁ : ℕ) by omega,
        show (i : ℕ) ≠ (j₁ : ℕ) + 1 by omega]
  simp_rw [hterm, ← Finset.sum_mul, helmertContrast_sum_col hm j₁, zero_mul]

/-- For every `1 ≤ m`, `helmertContrast m` is an orthonormal contrast basis (`IsContrastBasis`). -/
theorem isContrastBasis_helmertContrast {m : ℕ} (hm : 1 ≤ m) :
    IsContrastBasis (helmertContrast m) := by
  rw [isContrastBasis_iff]; refine ⟨?_, helmertContrast_sum_col hm, by omega⟩
  rw [Matrix.isOrthonormalCols_iff]; ext j₁ j₂; rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.transpose_apply]
  rcases lt_trichotomy (j₁ : ℕ) (j₂ : ℕ) with hlt | heq | hgt
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Fin.ne_of_val_ne hlt.ne))]
    exact helmertContrast_dot_lt hm hlt
  · obtain rfl : j₁ = j₂ := Fin.ext heq
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]; exact helmertContrast_dot_self hm j₁
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Fin.ne_of_val_ne hgt.ne'))]
    simp_rw [mul_comm (helmertContrast m _ j₁)]; exact helmertContrast_dot_lt hm hgt

end Helmert

/-! ### 3. Orthonormality, completeness, and identifiability projection -/

section OrthonormalCompleteness
variable {q : ℕ}

private lemma isOrthonormalCols_reindex_col {m n n' : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : A.IsOrthonormalCols) (e : Fin n ≃ Fin n') :
    (A.reindex (Equiv.refl _) e).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff] at hA ⊢; ext c₁ c₂
  simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
    e.symm.apply_eq_iff_eq] using
    congr_arg (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M (e.symm c₁) (e.symm c₂)) hA

private lemma isOrthonormalCols_interactionFactor {J : Fin q → ℕ}
    {U : (k : Fin q) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ}
    (hU : ∀ k, IsContrastBasis (U k)) (S : Finset (Fin q)) (k : Fin q) :
    (interactionFactor J U S k).IsOrthonormalCols := by
  by_cases hk : k ∈ S
  · rw [interactionFactor_of_mem J U hk]
    exact isOrthonormalCols_reindex_col (isContrastBasis_iff.mp (hU k)).1 _
  · rw [interactionFactor_of_notMem J U hk, Matrix.isOrthonormalCols_iff]; ext c₁ c₂
    have hJk : (0 : ℝ) < J k := Nat.cast_pos.mpr (hU k).pos
    have hc : c₁ = c₂ := Fin.ext (by have := c₁.isLt; have := c₂.isLt; simp [hk] at *; omega)
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply,
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hc h), ← mul_inv, Real.mul_self_sqrt hJk.le,
      mul_inv_cancel₀ hJk.ne']

/-- For any family of contrast bases `U`, `interactionBasis J U S` has orthonormal columns. -/
theorem isOrthonormalCols_interactionBasis {J : Fin q → ℕ}
    {U : (k : Fin q) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ}
    (hU : ∀ k, IsContrastBasis (U k)) (S : Finset (Fin q)) :
    (interactionBasis J U S).IsOrthonormalCols := by
  rw [interactionBasis_def]; exact isOrthonormalCols_reindex_col
    (isOrthonormalCols_colMajorKron (isOrthonormalCols_interactionFactor hU S)) _

/-- Distinct interaction subsets `S₁ ≠ S₂` yield mutually orthogonal basis matrices. -/
theorem interactionBasis_transpose_mul_eq_zero {J : Fin q → ℕ}
    {U : (k : Fin q) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ}
    (hU : ∀ k, IsContrastBasis (U k)) {S₁ S₂ : Finset (Fin q)} (hS : S₁ ≠ S₂) :
    (interactionBasis J U S₁)ᵀ * interactionBasis J U S₂ = 0 := by
  obtain ⟨k₀, hk₀⟩ : ∃ k : Fin q, (k ∈ S₁ ∧ k ∉ S₂) ∨ (k ∉ S₁ ∧ k ∈ S₂) := by
    by_contra h; push Not at h; exact hS (Finset.ext fun k ↦ by have := h k; tauto)
  have hzero_k₀ : (interactionFactor J U S₁ k₀)ᵀ * interactionFactor J U S₂ k₀ = 0 := by
    ext c₁ c₂; rw [Matrix.mul_apply, Matrix.zero_apply]
    rcases hk₀ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      simp [Matrix.transpose_apply, h1, h2, ← Finset.sum_mul, ← Finset.mul_sum,
        (isContrastBasis_iff.mp (hU k₀)).2.1]
  ext c₁ c₂; rw [Matrix.mul_apply, Matrix.zero_apply]
  simp_rw [Matrix.transpose_apply, interactionBasis_apply]
  rw [show (∑ r, colMajorKron (interactionFactor J U S₁) r
        (finCongr (interactionParamCount_def J S₁) c₁) *
      colMajorKron (interactionFactor J U S₂) r
        (finCongr (interactionParamCount_def J S₂) c₂)) =
      colMajorKron (fun k ↦ (interactionFactor J U S₁ k)ᵀ * interactionFactor J U S₂ k)
        (finCongr (interactionParamCount_def J S₁) c₁)
        (finCongr (interactionParamCount_def J S₂) c₂) by
      rw [← colMajorKron_mul, ← colMajorKron_transpose]; simp [Matrix.mul_apply],
    colMajorKron_apply]
  exact Finset.prod_eq_zero (Finset.mem_univ k₀) (by rw [hzero_k₀, Matrix.zero_apply])

/-- For every maximal interaction order `d : ℕ`, `stackedBasis J U d` has orthonormal columns. -/
theorem isOrthonormalCols_stackedBasis {J : Fin q → ℕ}
    {U : (k : Fin q) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ}
    (hU : ∀ k, IsContrastBasis (U k)) (d : ℕ) : (stackedBasis J U d).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff]; ext sc₁ sc₂; rw [Matrix.mul_apply, Matrix.one_apply]
  rw [show (∑ r : Fin (∏ k, J k), (stackedBasis J U d)ᵀ sc₁ r * stackedBasis J U d r sc₂) =
      ((interactionBasis J U sc₁.1.1)ᵀ * interactionBasis J U sc₂.1.1) sc₁.2 sc₂.2 by
    simp [Matrix.mul_apply]]
  by_cases hS : sc₁.1 = sc₂.1
  · rcases sc₁ with ⟨S₁, c₁⟩; rcases sc₂ with ⟨S₂, c₂⟩; dsimp only at hS; subst hS
    rw [Matrix.isOrthonormalCols_iff.mp (isOrthonormalCols_interactionBasis hU S₁.1),
      Matrix.one_apply]; simp
  · rw [interactionBasis_transpose_mul_eq_zero hU (fun h ↦ hS (Subtype.ext h)), Matrix.zero_apply,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (fun h' ↦ hS (congr_arg Sigma.fst h')))]

/-- Summing `interactionParamCount J S` over all subsets `S : Finset (Fin q)` yields `∏ k, J k`. -/
theorem sum_interactionParamCount_powerset {J : Fin q → ℕ} (hJ : ∀ k, 1 ≤ J k) :
    (∑ S : Finset (Fin q), interactionParamCount J S) = ∏ k : Fin q, J k := by
  rw [show (∏ k : Fin q, J k) = ∏ k ∈ (Finset.univ : Finset (Fin q)), ((J k - 1) + 1) from
    Finset.prod_congr rfl fun k _ ↦ by have := hJ k; omega, Finset.prod_add, Finset.powerset_univ]
  exact Finset.sum_congr rfl fun S _ ↦ by
    rw [Finset.prod_const_one, mul_one, interactionParamCount_eq_prod_mem]

/-- Column dimension of `stackedBasis J U d`. -/
theorem card_stackedCols (J : Fin q → ℕ) (d : ℕ) :
    Fintype.card (Σ S : {S // S ∈ assocSpace q d}, Fin (interactionParamCount J S.1)) =
      ∑ S ∈ assocSpace q d, interactionParamCount J S := by
  rw [Fintype.card_sigma]; simp only [Fintype.card_fin]
  exact Finset.sum_coe_sort (assocSpace q d) (fun S ↦ interactionParamCount J S)

/-- When `d = q` and `∀ k, 1 ≤ J k`, `stackedBasis J U q` is square of order `∏ k, J k`. -/
theorem card_stackedCols_full {J : Fin q → ℕ} (hJ : ∀ k, 1 ≤ J k) :
    Fintype.card (Σ S : {S // S ∈ assocSpace q q}, Fin (interactionParamCount J S.1)) =
      ∏ k : Fin q, J k := by
  rw [card_stackedCols, assocSpace_self_eq_powerset, Finset.powerset_univ]
  exact sum_interactionParamCount_powerset hJ

/-- Completeness of the interaction basis family: `∑ S, H_S * H_Sᵀ = 1`. -/
theorem sum_interactionBasis_mul_transpose_eq_one {J : Fin q → ℕ}
    {U : (k : Fin q) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ}
    (hU : ∀ k, IsContrastBasis (U k)) :
    (∑ S : {S // S ∈ assocSpace q q},
      interactionBasis J U S.1 * (interactionBasis J U S.1)ᵀ) = 1 := by
  have hcard : Fintype.card (Fin (∏ k, J k)) =
      Fintype.card (Σ S : {S // S ∈ assocSpace q q}, Fin (interactionParamCount J S.1)) := by
    rw [Fintype.card_fin, card_stackedCols_full (fun k ↦ (hU k).one_le)]
  rw [← (Matrix.mul_eq_one_comm_of_card_eq _ _ ℝ hcard).mpr
    (Matrix.isOrthonormalCols_iff.mp (isOrthonormalCols_stackedBasis hU q))]
  ext r₁ r₂; rw [Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun S _ ↦ by simp [Matrix.mul_apply]

private lemma sum_interactionBasis_mul_transpose_mulVec {J : Fin q → ℕ}
    {U : (k : Fin q) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ}
    (hU : ∀ k, IsContrastBasis (U k)) (x : Fin (∏ k, J k) → ℝ) :
    (∑ S : {S // S ∈ assocSpace q q},
      (interactionBasis J U S.1 * (interactionBasis J U S.1)ᵀ) *ᵥ x) = x := by
  rw [← Matrix.sum_mulVec, sum_interactionBasis_mul_transpose_eq_one hU, Matrix.one_mulVec]

/-- Projection formula for the empty subset: `H_∅ * H_∅ᵀ = (∏ k, J k)⁻¹ • 11ᵀ`. -/
theorem interactionBasis_empty_mul_transpose (J : Fin q → ℕ)
    (U : (k : Fin q) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ) :
    interactionBasis J U ∅ * (interactionBasis J U ∅)ᵀ =
      ((∏ k, J k : ℕ) : ℝ)⁻¹ • Matrix.of (fun _ _ : Fin (∏ k, J k) ↦ (1 : ℝ)) := by
  ext r₁ r₂; rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, mul_one]
  simp_rw [Matrix.transpose_apply, interactionBasis_empty_apply]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, interactionParamCount_empty,
    one_smul, ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _)]

/-- Summing `H_S * H_Sᵀ` over all nonempty `S ∈ assocSpace q q` yields `identifiabilityProj`. -/
theorem sum_interactionBasis_ne_empty_mul_transpose {J : Fin q → ℕ}
    {U : (k : Fin q) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ}
    (hU : ∀ k, IsContrastBasis (U k)) :
    (∑ S ∈ (Finset.univ : Finset {S // S ∈ assocSpace q q}).filter (·.1 ≠ ∅),
      interactionBasis J U S.1 * (interactionBasis J U S.1)ᵀ) =
      identifiabilityProj (∏ k, J k) := by
  let S₀ : {S // S ∈ assocSpace q q} := ⟨∅, mem_assocSpace.mpr (by simp)⟩
  have hsum := Finset.add_sum_erase Finset.univ
    (fun S : {S // S ∈ assocSpace q q} ↦ interactionBasis J U S.1 * (interactionBasis J U S.1)ᵀ)
    (Finset.mem_univ S₀)
  rw [sum_interactionBasis_mul_transpose_eq_one hU, ← show
    (Finset.univ : Finset {S // S ∈ assocSpace q q}).filter (·.1 ≠ ∅) = Finset.univ.erase S₀ from
      by ext S; simp [S₀, Subtype.ext_iff]] at hsum
  rw [eq_sub_of_add_eq' hsum, identifiabilityProj_def, interactionBasis_empty_mul_transpose]

/-- For every nonempty `S`, `identifiabilityProj (∏ k, J k) * H_S = H_S`. -/
theorem identifiabilityProj_mul_interactionBasis_of_ne_empty {J : Fin q → ℕ}
    {U : (k : Fin q) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ}
    (hU : ∀ k, IsContrastBasis (U k)) {S : Finset (Fin q)} (hS : S ≠ ∅) :
    identifiabilityProj (∏ k, J k) * interactionBasis J U S = interactionBasis J U S := by
  rw [identifiabilityProj_def, ← interactionBasis_empty_mul_transpose J U, Matrix.sub_mul,
    Matrix.one_mul, Matrix.mul_assoc, interactionBasis_transpose_mul_eq_zero hU hS.symm,
    Matrix.mul_zero, sub_zero]

/-- For `S = ∅`, `identifiabilityProj (∏ k, J k) * H_∅ = 0`. -/
theorem identifiabilityProj_mul_interactionBasis_empty {J : Fin q → ℕ} (hJ : ∀ k, 0 < J k)
    (U : (k : Fin q) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ) :
    identifiabilityProj (∏ k, J k) * interactionBasis J U ∅ = 0 := by
  have hK : (0 : ℝ) < ((∏ k, J k : ℕ) : ℝ) := Nat.cast_pos.mpr (Finset.prod_pos fun k _ ↦ hJ k)
  ext r c; rw [Matrix.mul_apply, Matrix.zero_apply]
  change (identifiabilityProj (∏ k, J k) *ᵥ fun j ↦ interactionBasis J U ∅ j c) r = 0
  rw [identifiabilityProj_mulVec_apply]
  simp only [interactionBasis_empty_apply, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ hK.ne', one_mul, sub_self]

/-- Left multiplication of `stackedBasis J U d` by `identifiabilityProj (∏ k, J k)` zeros out the
`S = ∅` columns and preserves all `S ≠ ∅` columns. -/
theorem identifiabilityProj_mul_stackedBasis {J : Fin q → ℕ}
    {U : (k : Fin q) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ}
    (hU : ∀ k, IsContrastBasis (U k)) (d : ℕ) :
    identifiabilityProj (∏ k, J k) * stackedBasis J U d =
      Matrix.of fun r sc ↦ if sc.1.1 = ∅ then 0 else stackedBasis J U d r sc := by
  ext r ⟨⟨S, hSm⟩, c⟩; rw [Matrix.mul_apply, Matrix.of_apply]
  rw [show (∑ j : Fin (∏ k, J k),
      identifiabilityProj (∏ k, J k) r j * stackedBasis J U d j ⟨⟨S, hSm⟩, c⟩) =
      (identifiabilityProj (∏ k, J k) * interactionBasis J U S) r c by simp [Matrix.mul_apply]]
  by_cases hS : S = ∅
  · subst hS; simp [identifiabilityProj_mul_interactionBasis_empty (fun k ↦ (hU k).pos) U]
  · simp [hS, identifiabilityProj_mul_interactionBasis_of_ne_empty hU hS]

end OrthonormalCompleteness

/-! ### 4. Orthogonal subspace decomposition and projectors -/

section SubspaceDecomposition
variable {q : ℕ}

/-- Column-space interaction subspace $\mathcal{R}(\mathbf{H}_S) \le \mathbb{R}^{\prod_k J_k}$
for `S : Finset (Fin q)`. -/
noncomputable def interactionSubspace (J : Fin q → ℕ)
    (U : (k : Fin q) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ) (S : Finset (Fin q)) :
    Submodule ℝ (Fin (∏ k, J k) → ℝ) :=
  LinearMap.range (interactionBasis J U S).mulVecLin
theorem interactionSubspace_def (J : Fin q → ℕ)
    (U : (k : Fin q) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ) (S : Finset (Fin q)) :
    interactionSubspace J U S = LinearMap.range (interactionBasis J U S).mulVecLin := by rfl
@[simp, grind =] theorem mem_interactionSubspace {J : Fin q → ℕ}
    {U : (k : Fin q) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ} {S : Finset (Fin q)}
    {v : Fin (∏ k, J k) → ℝ} :
    v ∈ interactionSubspace J U S ↔ ∃ β, interactionBasis J U S *ᵥ β = v := by rfl

/-- Euclidean-space counterpart of `interactionSubspace J U S` in
`EuclideanSpace ℝ (Fin (∏ k, J k))`. -/
noncomputable def interactionSubspaceE (J : Fin q → ℕ)
    (U : (k : Fin q) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ) (S : Finset (Fin q)) :
    Submodule ℝ (EuclideanSpace ℝ (Fin (∏ k, J k))) :=
  (interactionSubspace J U S).map
    (WithLp.linearEquiv 2 ℝ (Fin (∏ k, J k) → ℝ)).symm.toLinearMap
theorem interactionSubspaceE_def (J : Fin q → ℕ)
    (U : (k : Fin q) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ) (S : Finset (Fin q)) :
    interactionSubspaceE J U S = (interactionSubspace J U S).map
      (WithLp.linearEquiv 2 ℝ (Fin (∏ k, J k) → ℝ)).symm.toLinearMap := by rfl
@[simp, grind =] theorem mem_interactionSubspaceE {J : Fin q → ℕ}
    {U : (k : Fin q) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ} {S : Finset (Fin q)}
    {v : EuclideanSpace ℝ (Fin (∏ k, J k))} :
    v ∈ interactionSubspaceE J U S ↔ v.ofLp ∈ interactionSubspace J U S := by
  rw [interactionSubspaceE_def, Submodule.mem_map]
  exact ⟨fun ⟨_, hw, hwv⟩ ↦ hwv ▸ hw, fun hv ↦ ⟨v.ofLp, hv, rfl⟩⟩

/-- Distinct interaction subspaces `interactionSubspaceE J U S₁` and `interactionSubspaceE J U S₂`
are mutually orthogonal. -/
theorem pairwise_ortho_interactionSubspaceE {J : Fin q → ℕ}
    {U : (k : Fin q) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ}
    (hU : ∀ k, IsContrastBasis (U k)) :
    Pairwise fun S₁ S₂ : Finset (Fin q) ↦
      interactionSubspaceE J U S₁ ⟂ interactionSubspaceE J U S₂ := by
  intro S₁ S₂ hne; rw [Submodule.isOrtho_iff_inner_eq]; intro u hu v hv
  obtain ⟨β₁, hβ₁⟩ := mem_interactionSubspace.mp (mem_interactionSubspaceE.mp hu)
  obtain ⟨β₂, hβ₂⟩ := mem_interactionSubspace.mp (mem_interactionSubspaceE.mp hv)
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, ← hβ₁, ← hβ₂,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
    interactionBasis_transpose_mul_eq_zero hU hne, Matrix.zero_mulVec, zero_dotProduct]

/-- `EuclideanSpace ℝ (Fin (∏ k, J k))` is the orthogonal internal direct sum of
`{interactionSubspaceE J U S}`. -/
theorem isInternal_interactionSubspaceE {J : Fin q → ℕ}
    {U : (k : Fin q) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ}
    (hU : ∀ k, IsContrastBasis (U k)) :
    DirectSum.IsInternal (fun S : Finset (Fin q) ↦ interactionSubspaceE J U S) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]; refine ⟨?_, ?_⟩
  · rw [iSupIndep_def]; intro S
    have horth : (⨆ (S' : Finset (Fin q)) (_ : S' ≠ S), interactionSubspaceE J U S') ≤
        (interactionSubspaceE J U S)ᗮ := iSup_le fun _ ↦ iSup_le fun hne ↦
      Submodule.isOrtho_iff_le.mp (pairwise_ortho_interactionSubspaceE hU hne)
    rw [disjoint_iff]; exact le_antisymm (fun x hx ↦ by
      rw [Submodule.mem_inf] at hx; exact inner_self_eq_zero.mp ((horth hx.2) x hx.1)) bot_le
  · rw [eq_top_iff]; intro v _
    have hsum : v = ∑ S : {S // S ∈ assocSpace q q},
        WithLp.toLp 2 ((interactionBasis J U S.1 * (interactionBasis J U S.1)ᵀ) *ᵥ v.ofLp) := by
      apply WithLp.ofLp_injective 2; rw [WithLp.ofLp_sum]
      exact (sum_interactionBasis_mul_transpose_mulVec hU v.ofLp).symm
    rw [hsum]; refine Submodule.sum_mem _ fun S _ ↦ Submodule.mem_iSup_of_mem S.1 ?_
    rw [mem_interactionSubspaceE, mem_interactionSubspace]
    exact ⟨(interactionBasis J U S.1)ᵀ *ᵥ v.ofLp, by rw [WithLp.ofLp_toLp, Matrix.mulVec_mulVec]⟩

/-- `Fin (∏ k, J k) → ℝ` is the internal direct sum of `{interactionSubspace J U S}`. -/
theorem isInternal_interactionSubspace {J : Fin q → ℕ}
    {U : (k : Fin q) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ}
    (hU : ∀ k, IsContrastBasis (U k)) :
    DirectSum.IsInternal (fun S : Finset (Fin q) ↦ interactionSubspace J U S) := by
  let e := WithLp.linearEquiv 2 ℝ (Fin (∏ k, J k) → ℝ)
  have hmap : ∀ S, (interactionSubspaceE J U S).map e.toLinearMap = interactionSubspace J U S := by
    intro S; ext x; simp only [Submodule.mem_map, LinearEquiv.coe_coe, mem_interactionSubspaceE]
    exact ⟨fun ⟨_, hw, hwx⟩ ↦ hwx ▸ hw, fun hx ↦ ⟨e.symm x, hx, rfl⟩⟩
  have hE := isInternal_interactionSubspaceE hU
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top] at hE ⊢
  refine ⟨?_, ?_⟩
  · simp_rw [← hmap]; exact LinearMap.iSupIndep_map e.toLinearMap e.injective hE.1
  · simp_rw [← hmap, ← Submodule.map_iSup, hE.2]
    exact (Submodule.map_top _).trans (LinearMap.range_eq_top.mpr e.surjective)

/-- Orthogonal projection onto `interactionSubspaceE J U S` acts on underlying vectors as
`(H_S * H_Sᵀ) *ᵥ v.ofLp`. -/
theorem starProjection_interactionSubspaceE {J : Fin q → ℕ}
    {U : (k : Fin q) → Matrix (Fin (J k)) (Fin (J k - 1)) ℝ}
    (hU : ∀ k, IsContrastBasis (U k)) (S : Finset (Fin q))
    (v : EuclideanSpace ℝ (Fin (∏ k, J k))) :
    ((interactionSubspaceE J U S).starProjection v).ofLp =
      (interactionBasis J U S * (interactionBasis J U S)ᵀ) *ᵥ v.ofLp := by
  let p : EuclideanSpace ℝ (Fin (∏ k, J k)) :=
    WithLp.toLp 2 ((interactionBasis J U S * (interactionBasis J U S)ᵀ) *ᵥ v.ofLp)
  have hp_mem : p ∈ interactionSubspaceE J U S := by
    rw [mem_interactionSubspaceE, mem_interactionSubspace]
    exact ⟨(interactionBasis J U S)ᵀ *ᵥ v.ofLp, by rw [WithLp.ofLp_toLp, Matrix.mulVec_mulVec]⟩
  have hp_orth : ∀ w ∈ interactionSubspaceE J U S, ⟪v - p, w⟫_ℝ = 0 := by
    intro w hw; obtain ⟨β, hβ⟩ := mem_interactionSubspace.mp (mem_interactionSubspaceE.mp hw)
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, WithLp.ofLp_sub, ← hβ,
      dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_sub,
      show (interactionBasis J U S)ᵀ *ᵥ p.ofLp = (interactionBasis J U S)ᵀ *ᵥ v.ofLp by
        rw [WithLp.ofLp_toLp, ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
          Matrix.isOrthonormalCols_iff.mp (isOrthonormalCols_interactionBasis hU S),
          Matrix.one_mulVec], sub_self, zero_dotProduct]
  rw [Submodule.eq_starProjection_of_mem_of_inner_eq_zero hp_mem hp_orth, WithLp.ofLp_toLp]

end SubspaceDecomposition

/-! ### 5. Two-way contingency example and 2 x 2 zero log-odds-ratio subspace -/

section ExampleAndLogOdds

/-- Category count product for `J = ![2, 3]`: `2 * 3 = 6`. -/
theorem prod_two_three_eq_six : (∏ k : Fin 2, (![2, 3] : Fin 2 → ℕ) k) = 6 := by decide

/-- Full association index space for `q = 2` consists of `{∅, {0}, {1}, {0, 1}}`. -/
theorem assocSpace_two_two :
    assocSpace 2 2 = {∅, ({0} : Finset (Fin 2)), {1}, {0, 1}} := by
  ext S; simp only [mem_assocSpace, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun _ ↦ ?_, fun _ ↦ by simpa using Finset.card_le_univ S⟩
  by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S <;>
    simp only [Finset.ext_iff, Fin.forall_fin_two, Finset.mem_insert, Finset.mem_singleton,
      Finset.notMem_empty, zero_ne_one, one_ne_zero, h0, h1] <;> tauto

/-- Parameter counts for `J = ![2, 3]`: `1, 1, 2, 2` for `∅, {0}, {1}, {0, 1}`. -/
theorem interactionParamCount_two_three :
    interactionParamCount ![2, 3] ∅ = 1 ∧ interactionParamCount ![2, 3] {0} = 1 ∧
    interactionParamCount ![2, 3] {1} = 2 ∧ interactionParamCount ![2, 3] {0, 1} = 2 := by
  simp [interactionParamCount_def, Fin.prod_univ_two]

/-- Pairwise orthogonality of interaction subspaces for `q = 2, J = ![2, 3]`. -/
theorem example1_pairwise_ortho
    {U : (k : Fin 2) → Matrix (Fin (![2, 3] k)) (Fin (![2, 3] k - 1)) ℝ}
    (hU : ∀ k, IsContrastBasis (U k)) :
    Pairwise fun S₁ S₂ : Finset (Fin 2) ↦
      interactionSubspaceE ![2, 3] U S₁ ⟂ interactionSubspaceE ![2, 3] U S₂ :=
  pairwise_ortho_interactionSubspaceE hU

/-- Internal direct sum decomposition of `ℝ^6` for `q = 2, J = ![2, 3]`. -/
theorem example1_isInternal
    {U : (k : Fin 2) → Matrix (Fin (![2, 3] k)) (Fin (![2, 3] k - 1)) ℝ}
    (hU : ∀ k, IsContrastBasis (U k)) :
    DirectSum.IsInternal (fun S : Finset (Fin 2) ↦ interactionSubspace ![2, 3] U S) :=
  isInternal_interactionSubspace hU

/-- Euclidean internal direct sum decomposition for `q = 2, J = ![2, 3]`. -/
theorem example1_isInternalE
    {U : (k : Fin 2) → Matrix (Fin (![2, 3] k)) (Fin (![2, 3] k - 1)) ℝ}
    (hU : ∀ k, IsContrastBasis (U k)) :
    DirectSum.IsInternal (fun S : Finset (Fin 2) ↦ interactionSubspaceE ![2, 3] U S) :=
  isInternal_interactionSubspaceE hU

/-- Image of the subspace tensor product under `tensorIsoJ ![2, 3]` for `S : Finset (Fin 2)`. -/
theorem example1_tensorIsoJ_image
    (U : (k : Fin 2) → Matrix (Fin (![2, 3] k)) (Fin (![2, 3] k - 1)) ℝ) (S : Finset (Fin 2)) :
    Submodule.map (tensorIsoJ ![2, 3] : _ →ₗ[ℝ] _) (subspaceTensorProd fun k ↦
        if k ∈ S then LinearMap.range (U k).mulVecLin
        else Submodule.span ℝ {fun _ : Fin (![2, 3] k) ↦ (1 : ℝ)}) =
      interactionSubspace ![2, 3] U S :=
  tensorIsoJ_map_interactionSubspaces (by decide) U S

/-- Concrete Helmert realization of the `2 × 3` subspace decomposition verifying non-vacuity. -/
theorem example1_helmert_decomposition :
    (∀ k : Fin 2, IsContrastBasis (helmertContrast (![2, 3] k))) ∧
    DirectSum.IsInternal (fun S : Finset (Fin 2) ↦
      interactionSubspaceE ![2, 3] (fun k ↦ helmertContrast (![2, 3] k)) S) := by
  have hU : ∀ k : Fin 2, IsContrastBasis (helmertContrast (![2, 3] k)) := fun k ↦
    isContrastBasis_helmertContrast (by fin_cases k <;> decide)
  exact ⟨hU, isInternal_interactionSubspaceE hU⟩

/-- Zero log-odds-ratio subspace
$\mathfrak{C}^0 = \{\zeta \in \mathbb{R}^{2 \times 2} : \zeta_{00} + \zeta_{11} - \zeta_{01} -
\zeta_{10} = 0\}$. -/
noncomputable def logOddsZeroSubspace2x2 : Submodule ℝ (((k : Fin 2) → Fin 2) → ℝ) where
  carrier := {ζ | ζ (fun _ ↦ 0) + ζ (fun _ ↦ 1) - ζ ![0, 1] - ζ ![1, 0] = 0}
  add_mem' {a b} ha hb := by
    have h1 : a (fun _ ↦ 0) + a (fun _ ↦ 1) - a ![0, 1] - a ![1, 0] = 0 := ha
    have h2 : b (fun _ ↦ 0) + b (fun _ ↦ 1) - b ![0, 1] - b ![1, 0] = 0 := hb
    change (a (fun _ ↦ 0) + b (fun _ ↦ 0)) + (a (fun _ ↦ 1) + b (fun _ ↦ 1)) -
      (a ![0, 1] + b ![0, 1]) - (a ![1, 0] + b ![1, 0]) = 0; linarith
  zero_mem' := by simp
  smul_mem' c {a} ha := by
    have h : a (fun _ ↦ 0) + a (fun _ ↦ 1) - a ![0, 1] - a ![1, 0] = 0 := ha
    change c * a (fun _ ↦ 0) + c * a (fun _ ↦ 1) - c * a ![0, 1] - c * a ![1, 0] = 0
    linear_combination c * h
theorem logOddsZeroSubspace2x2_def :
    (logOddsZeroSubspace2x2 : Set (((k : Fin 2) → Fin 2) → ℝ)) =
      {ζ | ζ (fun _ ↦ 0) + ζ (fun _ ↦ 1) - ζ ![0, 1] - ζ ![1, 0] = 0} := by rfl
@[simp, grind =] theorem mem_logOddsZeroSubspace2x2 {ζ : ((k : Fin 2) → Fin 2) → ℝ} :
    ζ ∈ logOddsZeroSubspace2x2 ↔
      ζ (fun _ ↦ 0) + ζ (fun _ ↦ 1) - ζ ![0, 1] - ζ ![1, 0] = 0 := by rfl

/-- Equality between `![2, 2]` and `fun _ : Fin 2 ↦ 2`. -/
theorem vecTwoTwo_eq_const : (![2, 2] : Fin 2 → ℕ) = fun _ ↦ 2 := by
  ext k; fin_cases k <;> rfl

/-- Explicit `2 × 1` Helmert contrast matrix `helmertContrast 2`. -/
theorem helmertContrast_two :
    helmertContrast 2 = Matrix.of ![![1 / Real.sqrt 2], ![-1 / Real.sqrt 2]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [helmertContrast_apply]

private def finTwoFunEquivProd : ((k : Fin 2) → Fin 2) ≃ Fin 2 × Fin 2 where
  toFun f := (f 0, f 1); invFun p := ![p.1, p.2]
  left_inv f := by ext k; fin_cases k <;> rfl
  right_inv p := by ext <;> rfl

private lemma fin2_zero_eq : (![(0 : Fin 2), 0] : Fin 2 → Fin 2) = fun _ ↦ 0 := by
  ext i; fin_cases i <;> rfl

private lemma fin2_one_eq : (![(1 : Fin 2), 1] : Fin 2 → Fin 2) = fun _ ↦ 1 := by
  ext i; fin_cases i <;> rfl

private lemma vecJ_two_two_dot_interactionBasis_univ (ζ : ((k : Fin 2) → Fin 2) → ℝ)
    (c : Fin (interactionParamCount (fun _ : Fin 2 ↦ 2) Finset.univ)) :
    ((interactionBasis (fun _ : Fin 2 ↦ 2) (fun _ : Fin 2 ↦ helmertContrast 2) Finset.univ)ᵀ *ᵥ
        vecJ (fun _ : Fin 2 ↦ 2) ζ) c =
      (1 / 2 : ℝ) * (ζ (fun _ ↦ 0) + ζ (fun _ ↦ 1) - ζ ![0, 1] - ζ ![1, 0]) := by
  rw [Matrix.mulVec, dotProduct, ← (Matrix.colMajorEquiv (fun _ : Fin 2 ↦ 2)).sum_comp]
  simp only [Matrix.transpose_apply, vecJ_apply, Equiv.symm_apply_apply]
  have hpair : ∀ j : (k : Fin 2) → Fin 2,
      interactionBasis (fun _ : Fin 2 ↦ 2) (fun _ : Fin 2 ↦ helmertContrast 2)
          Finset.univ (Matrix.colMajorEquiv (fun _ : Fin 2 ↦ 2) j) c * ζ j =
        (∏ k : Fin 2, helmertContrast 2 (j k) 0) * ζ j := fun j ↦ by
    congr 1; rw [interactionBasis_apply, colMajorKron_apply]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    simp only [interactionFactor_of_mem _ _ (Finset.mem_univ k), Matrix.reindex_apply,
      Equiv.refl_symm, Equiv.refl_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply]
    congr 1; exact Fin.ext (by omega)
  simp_rw [hpair, Fin.prod_univ_two, helmertContrast_two]
  rw [← finTwoFunEquivProd.symm.sum_comp, Fintype.sum_prod_type]
  simp only [finTwoFunEquivProd, Equiv.coe_fn_symm_mk, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, fin2_zero_eq, fin2_one_eq]
  have hsq : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = (1 / 2 : ℝ) := by
    rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]
  simp only [neg_div, mul_neg, neg_mul, neg_neg, hsq]; ring

/-- Characterization of $\mathfrak{C}^0$: `vecJ (fun _ : Fin 2 ↦ 2) ζ` lies in the order-`≤ 1`
Helmert stacked basis range iff `ζ ∈ logOddsZeroSubspace2x2`. -/
theorem vecJ_mem_stackedBasis_one_iff_mem_logOddsZeroSubspace2x2
    (ζ : ((k : Fin 2) → Fin 2) → ℝ) :
    vecJ (fun _ : Fin 2 ↦ 2) ζ ∈ LinearMap.range
        (stackedBasis (fun _ : Fin 2 ↦ 2) (fun _ : Fin 2 ↦ helmertContrast 2) 1).mulVecLin ↔
      ζ ∈ logOddsZeroSubspace2x2 := by
  let J₂ : Fin 2 → ℕ := fun _ ↦ 2
  let U : (k : Fin 2) → Matrix (Fin (J₂ k)) (Fin (J₂ k - 1)) ℝ := fun _ ↦ helmertContrast 2
  have hU : ∀ k : Fin 2, IsContrastBasis (U k) := fun _ ↦
    isContrastBasis_helmertContrast (by norm_num)
  have hcnt : interactionParamCount J₂ Finset.univ = 1 := by simp [J₂, interactionParamCount_def]
  constructor
  · rintro ⟨β, hβ⟩; rw [Matrix.mulVecLin_apply] at hβ
    have hzero : (interactionBasis J₂ U Finset.univ)ᵀ * stackedBasis J₂ U 1 = 0 := by
      ext c sc
      have hne : Finset.univ ≠ sc.1.1 := fun heq ↦ by
        have hle := mem_assocSpace.mp sc.1.2
        rw [← heq, Finset.card_univ, Fintype.card_fin] at hle; omega
      rw [show ((interactionBasis J₂ U Finset.univ)ᵀ * stackedBasis J₂ U 1) c sc =
          ((interactionBasis J₂ U Finset.univ)ᵀ * interactionBasis J₂ U sc.1.1) c sc.2 by
        simp [Matrix.mul_apply], interactionBasis_transpose_mul_eq_zero hU hne]; rfl
    have hmul : (interactionBasis J₂ U Finset.univ)ᵀ *ᵥ vecJ J₂ ζ = 0 := by
      rw [← hβ, Matrix.mulVec_mulVec, hzero, Matrix.zero_mulVec]
    have h0 := congr_fun hmul (finCongr hcnt.symm 0)
    rw [vecJ_two_two_dot_interactionBasis_univ, Pi.zero_apply] at h0
    rw [mem_logOddsZeroSubspace2x2]; linarith
  · intro hζ
    have hdot : (interactionBasis J₂ U Finset.univ)ᵀ *ᵥ vecJ J₂ ζ = 0 := by
      ext c; rw [vecJ_two_two_dot_interactionBasis_univ, mem_logOddsZeroSubspace2x2.mp hζ,
        mul_zero, Pi.zero_apply]
    let β : (Σ S : {S // S ∈ assocSpace 2 1}, Fin (interactionParamCount J₂ S.1)) → ℝ :=
      fun sc ↦ ((interactionBasis J₂ U sc.1.1)ᵀ *ᵥ vecJ J₂ ζ) sc.2
    refine ⟨β, ?_⟩; rw [Matrix.mulVecLin_apply]
    have hassoc : assocSpace 2 2 = insert Finset.univ (assocSpace 2 1) := by
      ext S; simp only [mem_assocSpace, Finset.mem_insert]
      refine ⟨fun _ ↦ by_cases (fun h : S = Finset.univ ↦ .inl h) (fun h ↦ .inr
        (Nat.lt_succ_iff.mp (by simpa using Finset.card_lt_card (Finset.ssubset_univ_iff.mpr h)))),
        fun _ ↦ by simpa using Finset.card_le_univ S⟩
    have hfull := (sum_interactionBasis_mul_transpose_mulVec hU (vecJ J₂ ζ)).symm
    rw [Finset.sum_coe_sort (assocSpace 2 2)
      (fun S ↦ (interactionBasis J₂ U S * (interactionBasis J₂ U S)ᵀ) *ᵥ vecJ J₂ ζ),
      hassoc, Finset.sum_insert (by simp [mem_assocSpace]),
      show (interactionBasis J₂ U Finset.univ * (interactionBasis J₂ U Finset.univ)ᵀ) *ᵥ
          vecJ J₂ ζ = 0 by rw [← Matrix.mulVec_mulVec, hdot, Matrix.mulVec_zero],
      zero_add, ← Finset.sum_coe_sort (assocSpace 2 1)] at hfull
    rw [hfull]; ext r; rw [Matrix.mulVec, dotProduct, Fintype.sum_sigma, Finset.sum_apply]
    simp_rw [stackedBasis_apply]; refine Finset.sum_congr rfl fun S _ ↦ ?_
    change (interactionBasis J₂ U S.1 *ᵥ ((interactionBasis J₂ U S.1)ᵀ *ᵥ vecJ J₂ ζ)) r =
      ((interactionBasis J₂ U S.1 * (interactionBasis J₂ U S.1)ᵀ) *ᵥ vecJ J₂ ζ) r
    rw [Matrix.mulVec_mulVec]

/-- If `ζ ∈ logOddsZeroSubspace2x2`, the `2 × 2` softmax joint distribution factors as the
product of its marginal probabilities for every `x : ℝ`. -/
theorem softmaxProb_eq_prod_marginals_of_mem_logOddsZeroSubspace2x2
    {ζ : ((k : Fin 2) → Fin 2) → ℝ} (hζ : ζ ∈ logOddsZeroSubspace2x2)
    (x : ℝ) (j : (k : Fin 2) → Fin 2) :
    softmaxProb (x • vecJ (fun _ : Fin 2 ↦ 2) ζ)
        (Matrix.colMajorEquiv (fun _ : Fin 2 ↦ 2) j) =
      (∑ j₂ : Fin 2, softmaxProb (x • vecJ (fun _ : Fin 2 ↦ 2) ζ)
        (Matrix.colMajorEquiv (fun _ : Fin 2 ↦ 2) ![j 0, j₂])) *
      (∑ j₁ : Fin 2, softmaxProb (x • vecJ (fun _ : Fin 2 ↦ 2) ζ)
        (Matrix.colMajorEquiv (fun _ : Fin 2 ↦ 2) ![j₁, j 1])) := by
  let J₂ : Fin 2 → ℕ := fun _ ↦ 2
  let η : Fin (∏ k : Fin 2, J₂ k) → ℝ := x • vecJ J₂ ζ
  let S : ℝ := ∑ p, Real.exp (η p)
  have hS_pos : 0 < S :=
    Finset.sum_pos (fun p _ ↦ Real.exp_pos (η p)) ⟨Matrix.colMajorEquiv J₂ j, Finset.mem_univ _⟩
  have heval : ∀ i : (k : Fin 2) → Fin 2,
      Real.exp (η (Matrix.colMajorEquiv J₂ i)) = Real.exp (x * ζ i) := fun i ↦ by
    simp [η, vecJ_apply]
  have hS_expand : S = Real.exp (x * ζ (fun _ ↦ 0)) + Real.exp (x * ζ ![0, 1]) +
      Real.exp (x * ζ ![1, 0]) + Real.exp (x * ζ (fun _ ↦ 1)) := by
    change (∑ p, Real.exp (η p)) = _
    rw [← (Matrix.colMajorEquiv J₂).sum_comp]; simp_rw [heval]
    rw [← finTwoFunEquivProd.symm.sum_comp, Fintype.sum_prod_type]
    simp only [finTwoFunEquivProd, Equiv.coe_fn_symm_mk, Fin.sum_univ_two,
      fin2_zero_eq, fin2_one_eq]; ring
  have hcross : Real.exp (x * ζ (fun _ ↦ 0)) * Real.exp (x * ζ (fun _ ↦ 1)) =
      Real.exp (x * ζ ![0, 1]) * Real.exp (x * ζ ![1, 0]) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1
    have hz := mem_logOddsZeroSubspace2x2.mp hζ; linear_combination x * hz
  have hprod : ∀ a b : Fin 2, Real.exp (x * ζ ![a, b]) * S =
      (Real.exp (x * ζ ![a, 0]) + Real.exp (x * ζ ![a, 1])) *
      (Real.exp (x * ζ ![0, b]) + Real.exp (x * ζ ![1, b])) := by
    rw [Fin.forall_fin_two]; simp_rw [Fin.forall_fin_two, fin2_zero_eq, fin2_one_eq, hS_expand]
    exact ⟨⟨by linear_combination hcross, by linear_combination -hcross⟩,
      ⟨by linear_combination -hcross, by linear_combination hcross⟩⟩
  have hj_eq : j = ![j 0, j 1] := by ext k; fin_cases k <;> rfl
  simp only [softmaxProb_apply, ← Finset.sum_div, Fin.sum_univ_two]
  change Real.exp (η (Matrix.colMajorEquiv J₂ j)) / S =
    ((Real.exp (η (Matrix.colMajorEquiv J₂ ![j 0, 0])) +
      Real.exp (η (Matrix.colMajorEquiv J₂ ![j 0, 1]))) / S) *
    ((Real.exp (η (Matrix.colMajorEquiv J₂ ![0, j 1])) +
      Real.exp (η (Matrix.colMajorEquiv J₂ ![1, j 1]))) / S)
  simp_rw [heval]; nth_rw 1 [hj_eq]; have hcore := hprod (j 0) (j 1)
  field_simp [hS_pos.ne']; exact hcore

end ExampleAndLogOdds

end Papers.arxiv_2410_04356
