module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erica Bertolini, Hyungrok Kim, "Strings as
   Hyper-Fractons", arXiv:2410.11678 (v1), https://arxiv.org/abs/2410.11678, DOI:
   https://doi.org/10.1007/JHEP10(2025)058. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_11678.LowRankTowers

/-!
# Intrinsic Low-Rank Gauss Kernels and Hyper-Fractonic Classification

This module completes Section 4.3 (`Table 2` / `\label{table:low_rank}` and `eqs. (43a)–(43b)`) of
Erica Bertolini and Hyungrok Kim, *"Strings as Hyper-Fractons"* (`arXiv:2410.11678v1`), proved
under standard Lean axioms (re-exporting `LowRankOps` and `LowRankTowers`):

* `Papers.arxiv_2410_11678.table2Kernel_scalarGrad`, `table2Kernel_scalarLaplacian`,
  `table2Kernel_scalarTracelessHessian`, `table2Kernel_vectorCurl`,
  `table2Kernel_vectorTracelessSym`, `table2Kernel_vectorLaplacian`,
  `table2Kernel_vectorTracelessDiv`, `table2Kernel_vectorTracelessSym2`, and
  `table2Kernel_vectorHook`, with `gaussLawOp_table2Kernel_*` bridge theorems.
* `Papers.arxiv_2410_11678.not_isHyperFractonic_table2Kernel_vectorHook_of_le_two` and
  `table2_all_hyperFractonic`: dimension sharpness ($d \le 2$) for the $(2,1)$ hook kernel and
  `IsHyperFractonic` classification of all nine non-Maxwell kernels in dimension $d \ge 3$.
* `Papers.arxiv_2410_11678.reducible_double_div_decomp`: trace-traceless decomposition
  $\partial_i \partial_j E^j = \frac{1}{d}\Delta E_i + \partial^{\langle i}\partial^{j\rangle} E_j$
  (`eqs. (43a)–(43b)`, `forme-frattoniche2.tex`, lines 432–469). Source discrepancies: None.
-/

public section

open scoped TensorProduct BigOperators

namespace Papers.arxiv_2410_11678

/-! ### 3. Intrinsic `GaussKernel` realizations and `IsHyperFractonic` classification -/

/-- Intrinsic `GaussKernel` for $\partial^i E = \rho^i$ (`Fin 1 → ℝ` to `Fin d → ℝ`). -/
def table2Kernel_scalarGrad (d : ℕ) : GaussKernel d 1 1 d :=
  fun idx a _ ↦ if idx 0 = a then 1 else 0

@[simp]
theorem table2Kernel_scalarGrad_apply (d : ℕ) (idx : Fin 1 → Fin d) (a : Fin d) (A : Fin 1) :
    table2Kernel_scalarGrad d idx a A = if idx 0 = a then 1 else 0 := by
  unfold table2Kernel_scalarGrad; rfl

/-- Intrinsic `GaussKernel` for $\Delta E = \rho$ (`Fin 1 → ℝ` to `Fin 1 → ℝ`). -/
def table2Kernel_scalarLaplacian (d : ℕ) : GaussKernel d 2 1 1 :=
  laplacianFactoredKernel 1 (fun _ _ _ ↦ 1)

@[simp]
theorem table2Kernel_scalarLaplacian_apply (d : ℕ) (idx : Fin 2 → Fin d) (a A : Fin 1) :
    table2Kernel_scalarLaplacian d idx a A = if idx 0 = idx 1 then 1 else 0 := by
  unfold table2Kernel_scalarLaplacian
  simp [laplacianFactoredKernel_succ, laplacianFactoredKernel_zero, laplacianStepKernel_apply]

/-- Intrinsic `GaussKernel` for $\partial^{\langle i}\partial^{j\rangle} E = \rho^{ij}$ valued in
`Module.finrank ℝ (tracelessSymTensor d 2)` coordinates. -/
noncomputable def table2Kernel_scalarTracelessHessian (d : ℕ) :
    GaussKernel d 2 1 (Module.finrank ℝ (tracelessSymTensor d 2)) :=
  fun idx a _ ↦
    subrepCoordEquiv (tracelessSymTensor d 2)
      ⟨tracelessSym2 d (Pi.single idx 1), tracelessSym2_mem_tracelessSymTensor d _⟩ a

@[simp]
theorem table2Kernel_scalarTracelessHessian_apply (d : ℕ) (idx : Fin 2 → Fin d)
    (a : Fin (Module.finrank ℝ (tracelessSymTensor d 2))) (A : Fin 1) :
    table2Kernel_scalarTracelessHessian d idx a A =
      subrepCoordEquiv (tracelessSymTensor d 2)
        ⟨tracelessSym2 d (Pi.single idx 1), tracelessSym2_mem_tracelessSymTensor d _⟩ a := by
  unfold table2Kernel_scalarTracelessHessian; rfl

/-- Intrinsic `GaussKernel` for $\partial^{[i} E^{j]} = \rho^{ij}$ valued in
`Module.finrank ℝ (altTensor d 2)` coordinates. -/
noncomputable def table2Kernel_vectorCurl (d : ℕ) :
    GaussKernel d 1 d (Module.finrank ℝ (altTensor d 2)) :=
  fun idx a A ↦
    subrepCoordEquiv (altTensor d 2)
      ⟨antisymmetrize2 d (Pi.single ![idx 0, A] 1), antisymmetrize2_mem_altTensor d _⟩ a

@[simp]
theorem table2Kernel_vectorCurl_apply (d : ℕ) (idx : Fin 1 → Fin d)
    (a : Fin (Module.finrank ℝ (altTensor d 2))) (A : Fin d) :
    table2Kernel_vectorCurl d idx a A =
      subrepCoordEquiv (altTensor d 2)
        ⟨antisymmetrize2 d (Pi.single ![idx 0, A] 1), antisymmetrize2_mem_altTensor d _⟩ a := by
  unfold table2Kernel_vectorCurl; rfl

/-- Intrinsic `GaussKernel` for $\partial^{\langle i} E^{j\rangle} = \rho^{ij}$ valued in
`Module.finrank ℝ (tracelessSymTensor d 2)` coordinates. -/
noncomputable def table2Kernel_vectorTracelessSym (d : ℕ) :
    GaussKernel d 1 d (Module.finrank ℝ (tracelessSymTensor d 2)) :=
  fun idx a A ↦
    subrepCoordEquiv (tracelessSymTensor d 2)
      ⟨tracelessSym2 d (Pi.single ![idx 0, A] 1), tracelessSym2_mem_tracelessSymTensor d _⟩ a

@[simp]
theorem table2Kernel_vectorTracelessSym_apply (d : ℕ) (idx : Fin 1 → Fin d)
    (a : Fin (Module.finrank ℝ (tracelessSymTensor d 2))) (A : Fin d) :
    table2Kernel_vectorTracelessSym d idx a A =
      subrepCoordEquiv (tracelessSymTensor d 2)
        ⟨tracelessSym2 d (Pi.single ![idx 0, A] 1),
          tracelessSym2_mem_tracelessSymTensor d _⟩ a := by
  unfold table2Kernel_vectorTracelessSym; rfl

/-- Intrinsic `GaussKernel` for $\Delta E^i = \rho^i$ (`Fin d → ℝ` to `Fin d → ℝ`). -/
def table2Kernel_vectorLaplacian (d : ℕ) : GaussKernel d 2 d d :=
  laplacianFactoredKernel 1 (fun _ a A ↦ if a = A then 1 else 0)

@[simp]
theorem table2Kernel_vectorLaplacian_apply (d : ℕ) (idx : Fin 2 → Fin d) (a A : Fin d) :
    table2Kernel_vectorLaplacian d idx a A =
      if idx 0 = idx 1 then (if a = A then 1 else 0) else 0 := by
  unfold table2Kernel_vectorLaplacian
  simp [laplacianFactoredKernel_succ, laplacianFactoredKernel_zero, laplacianStepKernel_apply]

/-- Intrinsic `GaussKernel` for $\partial^{\langle i}\partial^{j\rangle} E_j = \rho^i$
(`Fin d → ℝ` to `Fin d → ℝ`). -/
noncomputable def table2Kernel_vectorTracelessDiv (d : ℕ) : GaussKernel d 2 d d :=
  fun idx a A ↦ tracelessSym2 d (Pi.single idx 1) ![a, A]

@[simp]
theorem table2Kernel_vectorTracelessDiv_apply (d : ℕ) (idx : Fin 2 → Fin d) (a A : Fin d) :
    table2Kernel_vectorTracelessDiv d idx a A = tracelessSym2 d (Pi.single idx 1) ![a, A] := by
  unfold table2Kernel_vectorTracelessDiv; rfl

/-- Intrinsic `GaussKernel` for $\partial^{\langle i}\partial^j E^{k\rangle} = \rho^{ijk}$ valued
in `Module.finrank ℝ (tracelessSymTensor d 3)` coordinates. -/
noncomputable def table2Kernel_vectorTracelessSym2 (d : ℕ) :
    GaussKernel d 2 d (Module.finrank ℝ (tracelessSymTensor d 3)) :=
  fun idx a A ↦
    subrepCoordEquiv (tracelessSymTensor d 3)
      ⟨tracelessSym3 d (Pi.single ![idx 0, idx 1, A] 1), tracelessSym3_mem d _⟩ a

@[simp]
theorem table2Kernel_vectorTracelessSym2_apply (d : ℕ) (idx : Fin 2 → Fin d)
    (a : Fin (Module.finrank ℝ (tracelessSymTensor d 3))) (A : Fin d) :
    table2Kernel_vectorTracelessSym2 d idx a A =
      subrepCoordEquiv (tracelessSymTensor d 3)
        ⟨tracelessSym3 d (Pi.single ![idx 0, idx 1, A] 1), tracelessSym3_mem d _⟩ a := by
  unfold table2Kernel_vectorTracelessSym2; rfl

/-- Intrinsic `GaussKernel` for
$(Y_{\square^{\wedge 2}\vee\square})^{ijk}_{i'j'k'}
\partial^{\langle i'}\partial^{j'\rangle} E^{k'} = \rho^{ijk}$ valued in
`Module.finrank ℝ (irrepHookTensor d)` coordinates. -/
noncomputable def table2Kernel_vectorHook (d : ℕ) :
    GaussKernel d 2 d (Module.finrank ℝ (irrepHookTensor d)) :=
  fun idx a A ↦
    subrepCoordEquiv (irrepHookTensor d)
      ⟨hookProjector d (Pi.single ![idx 0, idx 1, A] 1), hookProjector_mem_irrepHookTensor d _⟩ a

@[simp]
theorem table2Kernel_vectorHook_apply (d : ℕ) (idx : Fin 2 → Fin d)
    (a : Fin (Module.finrank ℝ (irrepHookTensor d))) (A : Fin d) :
    table2Kernel_vectorHook d idx a A =
      subrepCoordEquiv (irrepHookTensor d)
        ⟨hookProjector d (Pi.single ![idx 0, idx 1, A] 1),
          hookProjector_mem_irrepHookTensor d _⟩ a := by
  unfold table2Kernel_vectorHook; rfl

private lemma linearMap_tensor_coord_expand {d r nS : ℕ}
    (Φ : Tensor d r →ₗ[ℝ] (Fin nS → ℝ)) (T : Tensor d r) (a : Fin nS) :
    (∑ idx : Fin r → Fin d, Φ (Pi.single idx 1) a * T idx) = Φ T a := by
  have hT : T = ∑ idx : Fin r → Fin d, T idx • Pi.single idx (1 : ℝ) := by
    ext p; simp [Pi.single_apply]
  conv_rhs => rw [hT, map_sum]
  simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun idx _ ↦ mul_comm _ _

private lemma sum_rank1_jet_coord {d nS : ℕ} (Φ : Tensor d 2 →ₗ[ℝ] (Fin nS → ℝ))
    (E : Space d → Fin d → ℝ) (x : Space d) (a : Fin nS) :
    (∑ A : Fin d, ∑ idx : Fin 1 → Fin d,
      Φ (Pi.single ![idx 0, A] 1) a * iteratedPartial d idx (fun y ↦ E y A) x) =
    Φ (fun p ↦ partialDeriv d (p 0) (fun y ↦ E y (p 1)) x) a := by
  let e1 : (Fin 1 → Fin d) ≃ Fin d :=
    { toFun := fun idx ↦ idx 0
      invFun := fun i _ ↦ i
      left_inv := fun idx ↦ by ext r; fin_cases r; rfl
      right_inv := fun _ ↦ rfl }
  let e2 : Fin d × Fin d ≃ (Fin 2 → Fin d) :=
    { toFun := fun ⟨A, i⟩ ↦ ![i, A]
      invFun := fun p ↦ (p 1, p 0)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun p ↦ by ext r; fin_cases r <;> rfl }
  have h1 : ∀ A : Fin d,
      (∑ idx : Fin 1 → Fin d,
        Φ (Pi.single ![idx 0, A] 1) a * iteratedPartial d idx (fun y ↦ E y A) x) =
      ∑ i : Fin d, Φ (Pi.single ![i, A] 1) a * partialDeriv d i (fun y ↦ E y A) x := by
    intro A
    rw [← e1.symm.sum_comp]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [iteratedPartial_fin1]; rfl
  simp_rw [h1]
  rw [← Fintype.sum_prod_type']
  refine (Fintype.sum_equiv e2 _ (fun p : Fin 2 → Fin d ↦
      Φ (Pi.single p 1) a * partialDeriv d (p 0) (fun y ↦ E y (p 1)) x)
    fun ⟨A, i⟩ ↦ rfl).trans ?_
  exact linearMap_tensor_coord_expand Φ _ a

private lemma sum_rank2_jet_coord {d nS : ℕ} (Φ : Tensor d 3 →ₗ[ℝ] (Fin nS → ℝ))
    (E : Space d → Fin d → ℝ) (x : Space d) (a : Fin nS) :
    (∑ A : Fin d, ∑ idx : Fin 2 → Fin d,
      Φ (Pi.single ![idx 0, idx 1, A] 1) a * iteratedPartial d idx (fun y ↦ E y A) x) =
    Φ (fun p ↦ partialDeriv d (p 0) (partialDeriv d (p 1) (fun y ↦ E y (p 2))) x) a := by
  let e3 : Fin d × (Fin 2 → Fin d) ≃ (Fin 3 → Fin d) :=
    { toFun := fun ⟨A, idx⟩ ↦ ![idx 0, idx 1, A]
      invFun := fun p ↦ (p 2, ![p 0, p 1])
      left_inv := fun ⟨A, idx⟩ ↦ Prod.ext rfl (by ext r; fin_cases r <;> rfl)
      right_inv := fun p ↦ by ext r; fin_cases r <;> rfl }
  simp_rw [iteratedPartial_fin2]
  rw [← Fintype.sum_prod_type']
  refine (Fintype.sum_equiv e3 _ (fun p : Fin 3 → Fin d ↦
      Φ (Pi.single p 1) a *
        partialDeriv d (p 0) (partialDeriv d (p 1) (fun y ↦ E y (p 2))) x)
    fun ⟨A, idx⟩ ↦ rfl).trans ?_
  exact linearMap_tensor_coord_expand Φ _ a

/-- `gaussLawOp` on `table2Kernel_scalarGrad` agrees with `lowRankOp_scalarGrad`. -/
theorem gaussLawOp_table2Kernel_scalarGrad (d : ℕ) (E : Space d → Fin 1 → ℝ)
    (x : Space d) (a : Fin d) :
    gaussLawOp (table2Kernel_scalarGrad d) E x a =
      lowRankOp_scalarGrad d (fun y ↦ E y 0) x a := by
  simp only [gaussLawOp_apply, table2Kernel_scalarGrad_apply, Finset.univ_unique,
    Fin.default_eq_zero, Finset.sum_singleton, lowRankOp_scalarGrad_apply]
  rw [Finset.sum_eq_single (fun _ : Fin 1 ↦ a)]
  · simp [iteratedPartial_fin1]
  · intro idx _ hne
    have h0 : idx 0 ≠ a := fun h ↦ hne (funext fun r ↦ by fin_cases r; exact h)
    simp [h0]
  · intro hm; exact absurd (Finset.mem_univ _) hm

/-- `gaussLawOp` on `table2Kernel_scalarLaplacian` agrees with `lowRankOp_scalarLaplacian`. -/
theorem gaussLawOp_table2Kernel_scalarLaplacian (d : ℕ) (E : Space d → Fin 1 → ℝ)
    (x : Space d) (a : Fin 1) :
    gaussLawOp (table2Kernel_scalarLaplacian d) E x a =
      lowRankOp_scalarLaplacian d (fun y ↦ E y 0) x := by
  let ePair : Fin d × Fin d ≃ (Fin 2 → Fin d) :=
    { toFun := fun ⟨i, j⟩ ↦ ![i, j]
      invFun := fun idx ↦ (idx 0, idx 1)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun idx ↦ by ext r; fin_cases r <;> rfl }
  simp only [gaussLawOp_apply, table2Kernel_scalarLaplacian_apply, Finset.univ_unique,
    Fin.default_eq_zero, Finset.sum_singleton, iteratedPartial_fin2,
    lowRankOp_scalarLaplacian_apply, laplacianField_apply]
  rw [← ePair.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp [ePair]
  · intro j _ hji; simp [ePair, hji.symm]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- `gaussLawOp` on `table2Kernel_scalarTracelessHessian` evaluates `subrepCoordEquiv` on
`lowRankOp_scalarTracelessHessian`. -/
theorem gaussLawOp_table2Kernel_scalarTracelessHessian (d : ℕ) (E : Space d → Fin 1 → ℝ)
    (x : Space d) (a : Fin (Module.finrank ℝ (tracelessSymTensor d 2))) :
    gaussLawOp (table2Kernel_scalarTracelessHessian d) E x a =
      subrepCoordEquiv (tracelessSymTensor d 2)
        ⟨lowRankOp_scalarTracelessHessian d (fun y ↦ E y 0) x,
          lowRankOp_scalarTracelessHessian_mem d (fun y ↦ E y 0) x⟩ a := by
  let Φ : Tensor d 2 →ₗ[ℝ] (Fin (Module.finrank ℝ (tracelessSymTensor d 2)) → ℝ) :=
    (subrepCoordEquiv (tracelessSymTensor d 2)).toLinearMap.comp
      ((tracelessSym2 d).codRestrict (tracelessSymTensor d 2)
        (tracelessSym2_mem_tracelessSymTensor d))
  simp only [gaussLawOp_apply, table2Kernel_scalarTracelessHessian_apply, Finset.univ_unique,
    Fin.default_eq_zero, Finset.sum_singleton, iteratedPartial_fin2]
  refine (linearMap_tensor_coord_expand Φ _ a).trans (congrArg (fun w ↦ subrepCoordEquiv _ w a)
    (Subtype.ext (funext fun idx ↦ (lowRankOp_scalarTracelessHessian_apply _ _ _ idx).symm)))

/-- `gaussLawOp` on `table2Kernel_vectorCurl` evaluates `subrepCoordEquiv` on
`lowRankOp_vectorCurl`. -/
theorem gaussLawOp_table2Kernel_vectorCurl (d : ℕ) (E : Space d → Fin d → ℝ)
    (x : Space d) (a : Fin (Module.finrank ℝ (altTensor d 2))) :
    gaussLawOp (table2Kernel_vectorCurl d) E x a =
      subrepCoordEquiv (altTensor d 2)
        ⟨lowRankOp_vectorCurl d E x, lowRankOp_vectorCurl_mem d E x⟩ a := by
  let Φ : Tensor d 2 →ₗ[ℝ] (Fin (Module.finrank ℝ (altTensor d 2)) → ℝ) :=
    (subrepCoordEquiv (altTensor d 2)).toLinearMap.comp
      ((antisymmetrize2 d).codRestrict (altTensor d 2) (antisymmetrize2_mem_altTensor d))
  simp only [gaussLawOp_apply, table2Kernel_vectorCurl_apply]
  refine (sum_rank1_jet_coord Φ E x a).trans (congrArg (fun w ↦ subrepCoordEquiv _ w a)
    (Subtype.ext (funext fun idx ↦ (lowRankOp_vectorCurl_apply _ _ _ idx).symm)))

/-- `gaussLawOp` on `table2Kernel_vectorTracelessSym` evaluates `subrepCoordEquiv` on
`lowRankOp_vectorTracelessSym`. -/
theorem gaussLawOp_table2Kernel_vectorTracelessSym (d : ℕ) (E : Space d → Fin d → ℝ)
    (x : Space d) (a : Fin (Module.finrank ℝ (tracelessSymTensor d 2))) :
    gaussLawOp (table2Kernel_vectorTracelessSym d) E x a =
      subrepCoordEquiv (tracelessSymTensor d 2)
        ⟨lowRankOp_vectorTracelessSym d E x, lowRankOp_vectorTracelessSym_mem d E x⟩ a := by
  let Φ : Tensor d 2 →ₗ[ℝ] (Fin (Module.finrank ℝ (tracelessSymTensor d 2)) → ℝ) :=
    (subrepCoordEquiv (tracelessSymTensor d 2)).toLinearMap.comp
      ((tracelessSym2 d).codRestrict (tracelessSymTensor d 2)
        (tracelessSym2_mem_tracelessSymTensor d))
  simp only [gaussLawOp_apply, table2Kernel_vectorTracelessSym_apply]
  refine (sum_rank1_jet_coord Φ E x a).trans (congrArg (fun w ↦ subrepCoordEquiv _ w a)
    (Subtype.ext (funext fun idx ↦ (lowRankOp_vectorTracelessSym_apply _ _ _ idx).symm)))

/-- `gaussLawOp` on `table2Kernel_vectorLaplacian` agrees with `lowRankOp_vectorLaplacian`. -/
theorem gaussLawOp_table2Kernel_vectorLaplacian (d : ℕ) (E : Space d → Fin d → ℝ)
    (x : Space d) (a : Fin d) :
    gaussLawOp (table2Kernel_vectorLaplacian d) E x a =
      lowRankOp_vectorLaplacian d E x a := by
  let ePair : Fin d × Fin d ≃ (Fin 2 → Fin d) :=
    { toFun := fun ⟨i, j⟩ ↦ ![i, j]
      invFun := fun idx ↦ (idx 0, idx 1)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun idx ↦ by ext r; fin_cases r <;> rfl }
  simp only [gaussLawOp_apply, table2Kernel_vectorLaplacian_apply, iteratedPartial_fin2,
    lowRankOp_vectorLaplacian_apply, laplacianField_apply]
  rw [Finset.sum_eq_single a]
  · simp only [↓reduceIte]
    rw [← ePair.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp [ePair]
    · intro j _ hji; simp [ePair, hji.symm]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · intro A _ hAa
    exact Finset.sum_eq_zero fun idx _ ↦ by simp [hAa.symm]
  · intro ha; exact absurd (Finset.mem_univ a) ha

/-- `gaussLawOp` on `table2Kernel_vectorTracelessDiv` agrees with `lowRankOp_vectorTracelessDiv`. -/
theorem gaussLawOp_table2Kernel_vectorTracelessDiv (d : ℕ) (E : Space d → Fin d → ℝ)
    (x : Space d) (a : Fin d) :
    gaussLawOp (table2Kernel_vectorTracelessDiv d) E x a =
      lowRankOp_vectorTracelessDiv d E x a := by
  simp only [gaussLawOp_apply, table2Kernel_vectorTracelessDiv_apply, iteratedPartial_fin2,
    lowRankOp_vectorTracelessDiv_apply]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  let Φ : Tensor d 2 →ₗ[ℝ] (Fin 1 → ℝ) :=
    { toFun := fun T _ ↦ tracelessSym2 d T ![a, A]
      map_add' := fun T₁ T₂ ↦ by ext _; simp
      map_smul' := fun c T ↦ by ext _; simp }
  exact linearMap_tensor_coord_expand Φ _ 0

/-- `gaussLawOp` on `table2Kernel_vectorTracelessSym2` evaluates `subrepCoordEquiv` on
`lowRankOp_vectorTracelessSym2`. -/
theorem gaussLawOp_table2Kernel_vectorTracelessSym2 (d : ℕ) (E : Space d → Fin d → ℝ)
    (x : Space d) (a : Fin (Module.finrank ℝ (tracelessSymTensor d 3))) :
    gaussLawOp (table2Kernel_vectorTracelessSym2 d) E x a =
      subrepCoordEquiv (tracelessSymTensor d 3)
        ⟨lowRankOp_vectorTracelessSym2 d E x, lowRankOp_vectorTracelessSym2_mem d E x⟩ a := by
  let Φ : Tensor d 3 →ₗ[ℝ] (Fin (Module.finrank ℝ (tracelessSymTensor d 3)) → ℝ) :=
    (subrepCoordEquiv (tracelessSymTensor d 3)).toLinearMap.comp
      ((tracelessSym3 d).codRestrict (tracelessSymTensor d 3) (tracelessSym3_mem d))
  simp only [gaussLawOp_apply, table2Kernel_vectorTracelessSym2_apply]
  refine (sum_rank2_jet_coord Φ E x a).trans (congrArg (fun w ↦ subrepCoordEquiv _ w a)
    (Subtype.ext (funext fun idx ↦ (lowRankOp_vectorTracelessSym2_apply _ _ _ idx).symm)))

/-- `gaussLawOp` on `table2Kernel_vectorHook` evaluates `subrepCoordEquiv` on
`lowRankOp_vectorHook`. -/
theorem gaussLawOp_table2Kernel_vectorHook (d : ℕ) (E : Space d → Fin d → ℝ)
    (x : Space d) (a : Fin (Module.finrank ℝ (irrepHookTensor d))) :
    gaussLawOp (table2Kernel_vectorHook d) E x a =
      subrepCoordEquiv (irrepHookTensor d)
        ⟨lowRankOp_vectorHook d E x, lowRankOp_vectorHook_mem d E x⟩ a := by
  let Φ : Tensor d 3 →ₗ[ℝ] (Fin (Module.finrank ℝ (irrepHookTensor d)) → ℝ) :=
    (subrepCoordEquiv (irrepHookTensor d)).toLinearMap.comp
      ((hookProjector d).codRestrict (irrepHookTensor d) (hookProjector_mem_irrepHookTensor d))
  simp only [gaussLawOp_apply, table2Kernel_vectorHook_apply]
  refine (sum_rank2_jet_coord Φ E x a).trans (congrArg (fun w ↦ subrepCoordEquiv _ w a)
    (Subtype.ext (funext fun idx ↦
      (hookProjector_apply _ _ idx).trans (lowRankOp_vectorHook_apply _ _ _ idx).symm)))

/-- Sharpness of $d \ge 3$ on the intrinsic hook kernel: for $d \le 2$, `table2Kernel_vectorHook d`
is not hyper-fractonic because `irrepHookTensor d = ⊥` has rank zero. -/
theorem not_isHyperFractonic_table2Kernel_vectorHook_of_le_two {d : ℕ} (hd : d ≤ 2) :
    ¬ IsHyperFractonic (table2Kernel_vectorHook d) := by
  have hfin0 : Module.finrank ℝ (irrepHookTensor d) = 0 := by
    rw [irrepHookTensor_eq_bot_of_le_two hd, finrank_bot]
  intro hh
  obtain ⟨l, _, P, hP⟩ := (isHyperFractonic_iff.1 hh) 1
  rcases (isConservedMomentProjector_iff.1 hP).2.1 with ⟨_, a, _⟩
  exact Fin.elim0 (Fin.cast hfin0 a)

private lemma isHyperFractonic_of_coordPow {d k nR nS : ℕ} (Y : GaussKernel d k nR nS)
    (c₀ : Fin d) (a₀ : Fin nS)
    (hvan : ∀ (L : ℕ) (E : Space d → Fin nR → ℝ),
      (∀ A, ContDiff ℝ k (fun x ↦ E x A)) →
      (∀ A, HasCompactSupport (fun x ↦ E x A)) →
      (∫ x : Space d, (x.ofLp c₀) ^ L * gaussLawOp Y E x a₀) = 0) :
    IsHyperFractonic Y := by
  rw [isHyperFractonic_iff]
  intro L
  let P : (Fin L → Fin d) → Fin nS → ℝ :=
    fun j a ↦ if a = a₀ ∧ (∀ r : Fin L, j r = c₀) then 1 else 0
  refine ⟨L, le_rfl, P, ?_⟩
  rw [isConservedMomentProjector_iff]
  refine ⟨fun a σ j ↦ ?_, ⟨fun _ ↦ c₀, a₀, by simp [P]⟩, fun E hEs hEc ↦ ?_⟩
  · have heq : (∀ r : Fin L, j (σ r) = c₀) ↔ (∀ r : Fin L, j r = c₀) :=
      ⟨fun h r ↦ by simpa using h (σ.symm r), fun h r ↦ h (σ r)⟩
    simp only [P, Function.comp_apply, heq]
  · simp only [chargeMoment_apply, MeasureTheory.Measure.restrict_univ]
    rw [Finset.sum_eq_single a₀
      (fun a _ ha ↦ Finset.sum_eq_zero fun j _ ↦ by simp [P, ha])
      (fun hm ↦ absurd (Finset.mem_univ a₀) hm)]
    rw [Finset.sum_eq_single (fun _ : Fin L ↦ c₀)]
    · have hmon : ∀ x : Space d, coordMonomial (fun _ : Fin L ↦ c₀) x = (x.ofLp c₀) ^ L := by
        intro x; simp [coordMonomial_apply]
      simp_rw [hmon]
      simpa [P] using hvan L E hEs hEc
    · intro j _ hj
      have hnot : ¬ (∀ r : Fin L, j r = c₀) := fun hall ↦ hj (funext hall)
      simp [P, hnot]
    · intro hm; exact absurd (Finset.mem_univ _) hm

private lemma isHyperFractonic_subrep_coordPow {d k nR s : ℕ}
    (W : Submodule ℝ (Tensor d s))
    (Y : GaussKernel d k nR (Module.finrank ℝ W))
    (op : (Space d → Fin nR → ℝ) → Space d → Tensor d s)
    (hop_mem : ∀ E x, op E x ∈ W)
    (hbridge : ∀ E x a, gaussLawOp Y E x a = subrepCoordEquiv W ⟨op E x, hop_mem E x⟩ a)
    (c₀ : Fin d) (q₀ : Fin s → Fin d)
    (hwit : ∃ T₀ ∈ W, T₀ q₀ ≠ 0)
    (hvan : ∀ (L : ℕ) (E : Space d → Fin nR → ℝ),
      (∀ A, ContDiff ℝ k (fun x ↦ E x A)) →
      (∀ A, HasCompactSupport (fun x ↦ E x A)) →
      (∫ x : Space d, (x.ofLp c₀) ^ L * op E x q₀) = 0) :
    IsHyperFractonic Y := by
  let ℓ : Tensor d s →ₗ[ℝ] ℝ :=
    { toFun := fun T ↦ T q₀
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  obtain ⟨a₀, ha₀⟩ := exists_dualCoordVec_ne_zero W ℓ hwit
  rw [isHyperFractonic_iff]
  intro L
  let P : (Fin L → Fin d) → Fin (Module.finrank ℝ W) → ℝ :=
    fun j a ↦ if ∀ r : Fin L, j r = c₀ then dualCoordVec W ℓ a else 0
  refine ⟨L, le_rfl, P, ?_⟩
  rw [isConservedMomentProjector_iff]
  refine ⟨fun a σ j ↦ ?_, ⟨fun _ ↦ c₀, a₀, by simp [P, ha₀]⟩, fun E hEs hEc ↦ ?_⟩
  · have heq : (∀ r : Fin L, j (σ r) = c₀) ↔ (∀ r : Fin L, j r = c₀) :=
      ⟨fun h r ↦ by simpa using h (σ.symm r), fun h r ↦ h (σ r)⟩
    simp only [P, Function.comp_apply, heq]
  · simp only [chargeMoment_apply, MeasureTheory.Measure.restrict_univ]
    have hinner : ∀ a : Fin (Module.finrank ℝ W),
        (∑ j : Fin L → Fin d,
          P j a * ∫ x : Space d, coordMonomial j x * gaussLawOp Y E x a) =
        ∫ x : Space d,
          dualCoordVec W ℓ a * ((x.ofLp c₀) ^ L * gaussLawOp Y E x a) := by
      intro a
      rw [Finset.sum_eq_single (fun _ : Fin L ↦ c₀)]
      · have hmon : ∀ x : Space d, coordMonomial (fun _ : Fin L ↦ c₀) x = (x.ofLp c₀) ^ L := by
          intro x; simp [coordMonomial_apply]
        simp_rw [hmon]
        simp [P, ← MeasureTheory.integral_const_mul]
      · intro j _ hj
        have hnot : ¬ (∀ r : Fin L, j r = c₀) := fun hall ↦ hj (funext hall)
        simp [P, hnot]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    simp_rw [hinner]
    have hint_a : ∀ a : Fin (Module.finrank ℝ W),
        MeasureTheory.Integrable
          (fun x : Space d ↦ dualCoordVec W ℓ a * ((x.ofLp c₀) ^ L * gaussLawOp Y E x a)) := by
      intro a
      have hpow_cont : Continuous (fun x : Space d ↦ (x.ofLp c₀) ^ L) :=
        (EuclideanSpace.proj (𝕜 := ℝ) c₀).continuous.pow L
      exact (continuous_const.mul
        (hpow_cont.mul (continuous_gaussLawOp Y hEs a))).integrable_of_hasCompactSupport
          (((hasCompactSupport_gaussLawOp Y hEc a).mul_left).comp_left (mul_zero _))
    rw [← MeasureTheory.integral_finsetSum Finset.univ fun a _ ↦ hint_a a]
    have hcongr :
        (∫ x : Space d,
          ∑ a : Fin (Module.finrank ℝ W),
            dualCoordVec W ℓ a * ((x.ofLp c₀) ^ L * gaussLawOp Y E x a)) =
        ∫ x : Space d, (x.ofLp c₀) ^ L * op E x q₀ := by
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      dsimp only []
      have hpull :
          (∑ a : Fin (Module.finrank ℝ W),
            dualCoordVec W ℓ a * ((x.ofLp c₀) ^ L * gaussLawOp Y E x a)) =
          (x.ofLp c₀) ^ L *
            ∑ a : Fin (Module.finrank ℝ W),
              dualCoordVec W ℓ a * subrepCoordEquiv W ⟨op E x, hop_mem E x⟩ a := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [hbridge E x a]; ring
      rw [hpull, sum_dualCoordVec_mul_subrepCoordEquiv]; rfl
    rw [hcongr]
    exact hvan L E hEs hEc

/-- **Hyper-fractonic classification of all nine non-Maxwell low-rank Gauss laws**:
for spatial dimension $d \ge 3$, every intrinsic `GaussKernel` in the low-rank enumeration other
than `maxwellKernel d` satisfies `IsHyperFractonic`. -/
theorem table2_all_hyperFractonic {d : ℕ} (hd : 3 ≤ d) :
    IsHyperFractonic (table2Kernel_scalarGrad d) ∧
    IsHyperFractonic (table2Kernel_scalarLaplacian d) ∧
    IsHyperFractonic (table2Kernel_scalarTracelessHessian d) ∧
    IsHyperFractonic (table2Kernel_vectorCurl d) ∧
    IsHyperFractonic (table2Kernel_vectorTracelessSym d) ∧
    IsHyperFractonic (table2Kernel_vectorLaplacian d) ∧
    IsHyperFractonic (table2Kernel_vectorTracelessDiv d) ∧
    IsHyperFractonic (table2Kernel_vectorTracelessSym2 d) ∧
    IsHyperFractonic (table2Kernel_vectorHook d) := by
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  let i2 : Fin d := ⟨2, by omega⟩
  have hi01 : i0 ≠ i1 := fun h ↦ by have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
  have hi02 : i0 ≠ i2 := fun h ↦ by have := congrArg Fin.val h; dsimp [i0, i2] at this; omega
  have hi12 : i1 ≠ i2 := fun h ↦ by have := congrArg Fin.val h; dsimp [i1, i2] at this; omega
  let f : Fin (d - 1) → Fin d := fun r ↦ r.castLE (by omega)
  have hf_inj : Function.Injective f := fun _ _ h ↦
    Fin.ext (by simpa [f] using congrArg Fin.val h)
  let idxLast : Fin d := ⟨d - 1, by omega⟩
  have hwit_sym2 : ∃ T₀ ∈ tracelessSymTensor d 2, T₀ ![i0, i1] ≠ 0 := by
    refine ⟨tracelessSym2 d (Pi.single ![i0, i1] 1),
      tracelessSym2_mem_tracelessSymTensor d _, ?_⟩
    have hneq : (![i1, i0] : Fin 2 → Fin d) ≠ ![i0, i1] := fun h ↦ hi01 (congrFun h 0).symm
    simp only [tracelessSym2_apply, symmetrize_rank2, hi01, ↓reduceIte, sub_zero,
      Pi.single_eq_same, Pi.single_eq_of_ne hneq]
    norm_num
  have hn_021 : (![i0, i2, i1] : Fin 3 → Fin d) ≠ ![i0, i1, i2] :=
    fun h ↦ hi12 (congrFun h 1).symm
  have hn_120 : (![i1, i2, i0] : Fin 3 → Fin d) ≠ ![i0, i1, i2] :=
    fun h ↦ hi01 (congrFun h 0).symm
  have hn_102 : (![i1, i0, i2] : Fin 3 → Fin d) ≠ ![i0, i1, i2] :=
    fun h ↦ hi01 (congrFun h 0).symm
  have hn_201 : (![i2, i0, i1] : Fin 3 → Fin d) ≠ ![i0, i1, i2] :=
    fun h ↦ hi02 (congrFun h 0).symm
  have hn_210 : (![i2, i1, i0] : Fin 3 → Fin d) ≠ ![i0, i1, i2] :=
    fun h ↦ hi02 (congrFun h 0).symm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Row 1: `scalarGrad`
    refine isHyperFractonic_of_coordPow _ i0 i1 fun L E hEs hEc ↦ ?_
    simp_rw [gaussLawOp_table2Kernel_scalarGrad]
    exact (lowRank_table2_hyperFractonic_towers hd L).1 i0 i1 hi01 _ (hEs 0) (hEc 0)
  · -- Row 2: `scalarLaplacian`
    exact isHyperFractonic_laplacianFactoredKernel (by omega) le_rfl le_rfl _ fun _ _ _ _ ↦ rfl
  · -- Row 3: `scalarTracelessHessian`
    exact isHyperFractonic_subrep_coordPow (tracelessSymTensor d 2)
      (table2Kernel_scalarTracelessHessian d)
      (fun E x ↦ lowRankOp_scalarTracelessHessian d (fun y ↦ E y 0) x)
      (fun E x ↦ lowRankOp_scalarTracelessHessian_mem d (fun y ↦ E y 0) x)
      (gaussLawOp_table2Kernel_scalarTracelessHessian d)
      i0 ![i0, i1] hwit_sym2
      (fun L E hEs hEc ↦
        (lowRank_table2_hyperFractonic_towers hd L).2.2.1 i0 i1 hi01 _ (hEs 0) (hEc 0))
  · -- Row 5: `vectorCurl`
    rw [isHyperFractonic_iff]
    intro L
    obtain ⟨H, hH, hH_ne⟩ := exists_ne_zero_mem_harmonicSubmodule (by omega : 2 ≤ d - 1) (L + 1)
    let Hlift : MvPolynomial (Fin d) ℝ := MvPolynomial.rename f H
    obtain ⟨_, hHlift_last⟩ := harmonic_rename_castLE_props (by omega) hH
    have hHlift_ne : Hlift ≠ 0 := fun h0 ↦
      hH_ne (MvPolynomial.rename_injective f hf_inj (h0.trans (map_zero _).symm))
    have hHlift_hom : Hlift.IsHomogeneous (L + 1) :=
      MvPolynomial.IsHomogeneous.rename_isHomogeneous
        (MvPolynomial.mem_harmonicSubmodule_iff.1 hH).1
    have hp_hom : ∀ i : Fin d, (MvPolynomial.pderiv i Hlift).IsHomogeneous L := fun i ↦ by
      simpa using hHlift_hom.pderiv (i := i)
    have hex_i : ∃ i : Fin d, MvPolynomial.pderiv i Hlift ≠ 0 := by
      by_contra hall
      push Not at hall
      have heuler : ∑ i : Fin d, MvPolynomial.X (R := ℝ) i * MvPolynomial.pderiv i Hlift =
          ((L + 1 : ℕ) : ℝ) • Hlift := by
        simpa [MvPolynomial.smul_eq_C_mul, Nat.cast_smul_eq_nsmul] using
          hHlift_hom.sum_X_mul_pderiv
      simp only [hall, mul_zero, Finset.sum_const_zero] at heuler
      exact hHlift_ne ((smul_eq_zero.1 heuler.symm).resolve_left (by positivity))
    obtain ⟨i₀, hi₀⟩ := hex_i
    have hi₀_ne_last : i₀ ≠ idxLast := fun h ↦ hi₀ (h ▸ hHlift_last)
    let Ti : Fin d → Tensor d L := fun i ↦ polyToSymTensor (k := L) (MvPolynomial.pderiv i Hlift)
    have hTi₀_ne : Ti i₀ ≠ 0 := fun h0 ↦ hi₀ <| by
      rw [← tensorToPoly_polyToSymTensor (hp_hom i₀)]
      change tensorToPoly (Ti i₀) = 0
      rw [h0, map_zero]
    have hex_j : ∃ j : Fin L → Fin d, Ti i₀ j ≠ 0 := by
      by_contra hall; push Not at hall; exact hTi₀_ne (funext hall)
    obtain ⟨j₀, hj₀⟩ := hex_j
    let ℓ : (Fin L → Fin d) → (Tensor d 2 →ₗ[ℝ] ℝ) := fun j ↦
      { toFun := fun T ↦ ∑ i : Fin d, Ti i j * T ![i, idxLast]
        map_add' := fun T₁ T₂ ↦ by simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun c T ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by ring }
    have hwit_curl : ∃ U ∈ altTensor d 2, ℓ j₀ U ≠ 0 := by
      refine ⟨antisymmetrize2 d (Pi.single ![i₀, idxLast] 1),
        antisymmetrize2_mem_altTensor d _, ?_⟩
      change (∑ i : Fin d,
          Ti i j₀ * antisymmetrize2 d (Pi.single ![i₀, idxLast] 1) ![i, idxLast]) ≠ 0
      rw [Finset.sum_eq_single i₀]
      · have hswap_ne : (![idxLast, i₀] : Fin 2 → Fin d) ≠ ![i₀, idxLast] :=
          fun h ↦ hi₀_ne_last (congrFun h 0).symm
        simp only [antisymmetrize2_apply, Pi.single_eq_same, Pi.single_eq_of_ne hswap_ne,
          sub_zero, mul_one]
        exact hj₀
      · intro i _ hne
        have h1_ne : (![i, idxLast] : Fin 2 → Fin d) ≠ ![i₀, idxLast] := fun h ↦ hne (congrFun h 0)
        have h2_ne : (![idxLast, i] : Fin 2 → Fin d) ≠ ![i₀, idxLast] :=
          fun h ↦ hi₀_ne_last (congrFun h 0).symm
        simp [antisymmetrize2_apply, Pi.single_eq_of_ne h1_ne, Pi.single_eq_of_ne h2_ne]
      · intro hm; exact absurd (Finset.mem_univ i₀) hm
    obtain ⟨a₀, ha₀⟩ := exists_dualCoordVec_ne_zero (altTensor d 2) (ℓ j₀) hwit_curl
    let P : (Fin L → Fin d) → Fin (Module.finrank ℝ (altTensor d 2)) → ℝ :=
      fun j a ↦ dualCoordVec (altTensor d 2) (ℓ j) a
    refine ⟨L, le_rfl, P, ?_⟩
    rw [isConservedMomentProjector_iff]
    refine ⟨fun a σ j ↦ ?_, ⟨j₀, a₀, ha₀⟩, fun E hEs hEc ↦ ?_⟩
    · have hℓ_sym : ℓ (j ∘ σ) = ℓ j := by
        refine LinearMap.ext fun T ↦ ?_
        change (∑ i : Fin d,
            polyToSymTensor (k := L) (MvPolynomial.pderiv i Hlift) (j ∘ σ) * T ![i, idxLast]) =
          ∑ i : Fin d, polyToSymTensor (k := L) (MvPolynomial.pderiv i Hlift) j * T ![i, idxLast]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [polyToSymTensor_mem_symTensor (MvPolynomial.pderiv i Hlift) σ j]
      simp [P, hℓ_sym]
    · simp only [chargeMoment_apply, MeasureTheory.Measure.restrict_univ]
      have hint_aj : ∀ (a : Fin (Module.finrank ℝ (altTensor d 2))) (j : Fin L → Fin d),
          MeasureTheory.Integrable
            (fun x : Space d ↦
              P j a * (coordMonomial j x * gaussLawOp (table2Kernel_vectorCurl d) E x a)) := by
        intro a j
        have hmon_cont : Continuous (coordMonomial j) := by
          rw [coordMonomial_eq_polyToField]; exact (differentiable_polyToField _).continuous
        exact (continuous_const.mul
          (hmon_cont.mul (continuous_gaussLawOp _ hEs a))).integrable_of_hasCompactSupport
            (((hasCompactSupport_gaussLawOp _ hEc a).mul_left).comp_left (mul_zero _))
      simp_rw [← MeasureTheory.integral_const_mul]
      have hsum_j : ∀ a : Fin (Module.finrank ℝ (altTensor d 2)),
          (∑ j : Fin L → Fin d,
            ∫ x : Space d,
              P j a * (coordMonomial j x * gaussLawOp (table2Kernel_vectorCurl d) E x a)) =
          ∫ x : Space d,
            ∑ j : Fin L → Fin d,
              P j a * (coordMonomial j x * gaussLawOp (table2Kernel_vectorCurl d) E x a) :=
        fun a ↦ (MeasureTheory.integral_finsetSum Finset.univ fun j _ ↦ hint_aj a j).symm
      simp_rw [hsum_j]
      rw [← MeasureTheory.integral_finsetSum Finset.univ fun a _ ↦
        MeasureTheory.integrable_finsetSum Finset.univ fun j _ ↦ hint_aj a j]
      have hcongr :
          (∫ x : Space d,
            ∑ a : Fin (Module.finrank ℝ (altTensor d 2)),
              ∑ j : Fin L → Fin d,
                P j a * (coordMonomial j x * gaussLawOp (table2Kernel_vectorCurl d) E x a)) =
          ∫ x : Space d,
            ∑ i : Fin d,
              partialDeriv d i (polyToField Hlift) x *
                lowRankOp_vectorCurl d E x ![i, idxLast] := by
        refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        dsimp only []
        rw [Finset.sum_comm]
        have hj_eval : ∀ j : Fin L → Fin d,
            (∑ a : Fin (Module.finrank ℝ (altTensor d 2)),
              P j a * (coordMonomial j x * gaussLawOp (table2Kernel_vectorCurl d) E x a)) =
            ∑ i : Fin d,
              (Ti i j * coordMonomial j x) * lowRankOp_vectorCurl d E x ![i, idxLast] := by
          intro j
          have hpull :
              (∑ a : Fin (Module.finrank ℝ (altTensor d 2)),
                P j a * (coordMonomial j x * gaussLawOp (table2Kernel_vectorCurl d) E x a)) =
              coordMonomial j x *
                ∑ a : Fin (Module.finrank ℝ (altTensor d 2)),
                  dualCoordVec (altTensor d 2) (ℓ j) a *
                    subrepCoordEquiv (altTensor d 2)
                      ⟨lowRankOp_vectorCurl d E x, lowRankOp_vectorCurl_mem d E x⟩ a := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [gaussLawOp_table2Kernel_vectorCurl]; dsimp only [P]; ring
          rw [hpull, sum_dualCoordVec_mul_subrepCoordEquiv]
          change coordMonomial j x *
              (∑ i : Fin d, Ti i j * lowRankOp_vectorCurl d E x ![i, idxLast]) = _
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
        simp_rw [hj_eval]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.sum_mul]
        congr 1
        have hpoly : (∑ j : Fin L → Fin d, Ti i j * coordMonomial j x) =
            polyToField (tensorToPoly (Ti i)) x := by
          simp [tensorToPoly_apply, polyToField_apply, coordMonomial_apply]
        rw [hpoly, tensorToPoly_polyToSymTensor (hp_hom i), ← partialDeriv_polyToField]
      rw [hcongr]
      exact (lowRank_table2_hyperFractonic_towers hd L).2.2.2.1 hH E hEs hEc
  · -- Row 6: `vectorTracelessSym`
    exact isHyperFractonic_subrep_coordPow (tracelessSymTensor d 2)
      (table2Kernel_vectorTracelessSym d)
      (lowRankOp_vectorTracelessSym d)
      (lowRankOp_vectorTracelessSym_mem d)
      (gaussLawOp_table2Kernel_vectorTracelessSym d)
      i2 ![i0, i1] hwit_sym2
      (fun L E hEs hEc ↦
        (lowRank_table2_hyperFractonic_towers hd L).2.2.2.2.1 i0 i1 i2 hi01 hi02 hi12 E hEs hEc)
  · -- Row 7: `vectorLaplacian`
    exact isHyperFractonic_laplacianFactoredKernel (by omega) le_rfl (by omega) _
      fun _ _ _ _ ↦ rfl
  · -- Row 8: `vectorTracelessDiv`
    rw [isHyperFractonic_iff]
    intro L
    obtain ⟨H, hH, hH_ne⟩ := exists_ne_zero_mem_harmonicSubmodule (by omega : 2 ≤ d - 1) L
    let Hlift : MvPolynomial (Fin d) ℝ := MvPolynomial.rename f H
    have hHlift_ne : Hlift ≠ 0 := fun h0 ↦
      hH_ne (MvPolynomial.rename_injective f hf_inj (h0.trans (map_zero _).symm))
    have hHlift_hom : Hlift.IsHomogeneous L :=
      MvPolynomial.IsHomogeneous.rename_isHomogeneous
        (MvPolynomial.mem_harmonicSubmodule_iff.1 hH).1
    have hT_ne : polyToSymTensor (k := L) Hlift ≠ 0 := fun h0 ↦
      hHlift_ne (by rw [← tensorToPoly_polyToSymTensor hHlift_hom, h0, map_zero])
    have hex_j : ∃ j : Fin L → Fin d, polyToSymTensor (k := L) Hlift j ≠ 0 := by
      by_contra hall; push Not at hall; exact hT_ne (funext hall)
    obtain ⟨j₀, hj₀⟩ := hex_j
    let P : (Fin L → Fin d) → Fin d → ℝ :=
      fun j a ↦ if a = idxLast then polyToSymTensor (k := L) Hlift j else 0
    refine ⟨L, le_rfl, P, ?_⟩
    rw [isConservedMomentProjector_iff]
    refine ⟨fun a ↦ ?_, ⟨j₀, idxLast, by simp [P, hj₀]⟩, fun E hEs hEc ↦ ?_⟩
    · by_cases ha : a = idxLast
      · simpa [P, ha] using polyToSymTensor_mem_symTensor Hlift
      · have h0 : (fun j : Fin L → Fin d ↦ P j a) = 0 := by ext j; simp [P, ha]
        rw [h0]; exact (symTensor d L).zero_mem
    · rw [chargeMoment_single_eq_integral_tensorToPoly (polyToSymTensor (k := L) Hlift) idxLast _
        (continuous_gaussLawOp _ hEs idxLast) (hasCompactSupport_gaussLawOp _ hEc idxLast),
        tensorToPoly_polyToSymTensor hHlift_hom]
      have heval : ∀ x : Space d,
          polyToField Hlift x =
            MvPolynomial.eval (fun r : Fin (d - 1) ↦ x.ofLp (r.castLE (by omega))) H := fun x ↦ by
        simp [Hlift, polyToField_apply, MvPolynomial.eval_rename, f]; rfl
      simp_rw [heval, gaussLawOp_table2Kernel_vectorTracelessDiv]
      exact (lowRank_table2_hyperFractonic_towers hd L).2.2.2.2.2.2.1 hH E hEs hEc
  · -- Row 9: `vectorTracelessSym2`
    have hwit_sym3 : ∃ T₀ ∈ tracelessSymTensor d 3, T₀ ![i0, i1, i2] ≠ 0 := by
      refine ⟨tracelessSym3 d (Pi.single ![i0, i1, i2] 1), tracelessSym3_mem d _, ?_⟩
      simp only [tracelessSym3_apply, symmetrize_rank3, hi01, hi12, hi02.symm, ↓reduceIte,
        add_zero, mul_zero, sub_zero, Pi.single_eq_same, Pi.single_eq_of_ne hn_021,
        Pi.single_eq_of_ne hn_120, Pi.single_eq_of_ne hn_102, Pi.single_eq_of_ne hn_201,
        Pi.single_eq_of_ne hn_210]
      norm_num
    exact isHyperFractonic_subrep_coordPow (tracelessSymTensor d 3)
      (table2Kernel_vectorTracelessSym2 d)
      (lowRankOp_vectorTracelessSym2 d)
      (lowRankOp_vectorTracelessSym2_mem d)
      (gaussLawOp_table2Kernel_vectorTracelessSym2 d)
      i2 ![i0, i1, i2] hwit_sym3
      (fun L E hEs hEc ↦
        (lowRank_table2_hyperFractonic_towers hd L).2.2.2.2.2.2.2.1
          i0 i1 i2 hi01 hi02 hi12 E hEs hEc)
  · -- Row 10: `vectorHook`
    have hwit_hook : ∃ T₀ ∈ irrepHookTensor d, T₀ ![i0, i1, i2] ≠ 0 := by
      refine ⟨hookProjector d (Pi.single ![i0, i1, i2] 1),
        hookProjector_mem_irrepHookTensor d _, ?_⟩
      simp only [hookProjector_apply, tracelessSym2_apply, symmetrize_rank2,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, ite_eq_right_iff.2 (fun h ↦ absurd h hi01),
        ite_eq_right_iff.2 (fun h ↦ absurd h hi12),
        ite_eq_right_iff.2 (fun h ↦ absurd h hi02.symm), sub_zero, mul_zero, add_zero,
        Pi.single_eq_same, Pi.single_eq_of_ne hn_102, Pi.single_eq_of_ne hn_120,
        Pi.single_eq_of_ne hn_210, Pi.single_eq_of_ne hn_201, Pi.single_eq_of_ne hn_021]
      norm_num
    exact isHyperFractonic_subrep_coordPow (irrepHookTensor d)
      (table2Kernel_vectorHook d)
      (lowRankOp_vectorHook d)
      (lowRankOp_vectorHook_mem d)
      (gaussLawOp_table2Kernel_vectorHook d)
      i2 ![i0, i1, i2] hwit_hook
      (fun L E hEs hEc ↦
        (lowRank_table2_hyperFractonic_towers hd L).2.2.2.2.2.2.2.2
          i0 i1 i2 hi01 hi02 hi12 E hEs hEc)

/-! ### 4. Reducible two-derivative vector Gauss-law decomposition (`eqs. (43a)–(43b)`) -/

/-- For any $C^2$ vector electric field $E$, the reducible double-divergence operator
$\partial_i \partial_j E^j$ decomposes into the trace part $\frac{1}{d}\Delta E_i$
(`lowRankOp_vectorLaplacian`) and the traceless symmetric part
$\partial^{\langle i}\partial^{j\rangle} E_j$ (`lowRankOp_vectorTracelessDiv`). -/
theorem reducible_double_div_decomp {d : ℕ} (E : Space d → Fin d → ℝ)
    (hE : ∀ j : Fin d, ContDiff ℝ 2 (fun y ↦ E y j)) (x : Space d) (i : Fin d) :
    (∑ j : Fin d, partialDeriv d i (partialDeriv d j (fun y ↦ E y j)) x) =
      ((d : ℝ))⁻¹ * lowRankOp_vectorLaplacian d E x i +
        lowRankOp_vectorTracelessDiv d E x i := by
  simp only [lowRankOp_vectorLaplacian_apply, lowRankOp_vectorTracelessDiv_apply]
  have hterm : ∀ j : Fin d,
      (tracelessSym2 d
        (fun idx ↦ partialDeriv d (idx 0) (partialDeriv d (idx 1) (fun y ↦ E y j)) x)) ![i, j] =
      partialDeriv d i (partialDeriv d j (fun y ↦ E y j)) x -
        (if i = j then ((d : ℝ))⁻¹ * laplacianField d (fun y ↦ E y j) x else 0) := by
    intro j
    have hcomm := congrFun (partialDeriv_comm j i (hE j)) x
    simp only [tracelessSym2_apply, symmetrize_rank2, Matrix.cons_val_zero, Matrix.cons_val_one,
      hcomm, laplacianField_apply]
    ring
  simp_rw [hterm, Finset.sum_sub_distrib]
  have hdiag :
      (∑ j : Fin d, if i = j then ((d : ℝ))⁻¹ * laplacianField d (fun y ↦ E y j) x else 0) =
        ((d : ℝ))⁻¹ * laplacianField d (fun y ↦ E y i) x := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hij; simp [hij.symm]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hdiag]
  ring

end Papers.arxiv_2410_11678
