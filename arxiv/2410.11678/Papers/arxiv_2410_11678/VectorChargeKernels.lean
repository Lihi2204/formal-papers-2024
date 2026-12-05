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

public import Papers.arxiv_2410_11678.VectorChargeFractons

/-!
# Intrinsic Gauss Kernels for Vector-Charge Fracton Models (`Table 1` Models 3–4)

This module constructs intrinsic `GaussKernel` realizations on $\square^{\vee 2}$ and
$\square^{\odot 2}$ for the rank-2 vector-charge fracton models of `Table 1` (Models 3–4) and
Section 3.2 (`eqs. (25)–(28)`) of Erica Bertolini and Hyungrok Kim, *"Strings as Hyper-Fractons"*
(`arXiv:2410.11678v1`), building on `VectorChargeFractons` and proved under standard Lean axioms:

* **Traceless symmetric 2-tensor vector-charge kernel (`Table 1`, Model 4 & `eqs. (26)–(27)`)**:
  `tracelessSym2VectorKernel`, agreement with `tracelessSym2VectorChargeOp`
  (`gaussLawOp_tracelessSym2VectorKernel_eq`), and `IsFractonic` classification in $d \ge 3$
  (`isFractonic_tracelessSym2VectorKernel`).
* **Pretko symmetric 2-tensor vector-charge kernel (`Table 1`, Model 3)**:
  `sym2VectorKernel`, agreement with `sym2VectorChargeOp` (`gaussLawOp_sym2VectorKernel_eq`), and
  `IsFractonic` classification in $d \ge 2$ (`isFractonic_sym2VectorKernel`).

## Source correspondence

* Section 1, `Table 1` (`forme-frattoniche2.tex`, lines 41–67): Pretko rank-2 vector-charge
  theories without and with trace constraint.
* Section 3.2 (`forme-frattoniche2.tex`, lines 266–298): `eqs. (25)–(28)`.

## Formalization Notes

None.
-/

public section

open scoped TensorProduct BigOperators

namespace Papers.arxiv_2410_11678

/-! ### 1. Intrinsic `GaussKernel`s and `IsFractonic` classification for vector-charge models -/

private def fin1Equiv (d : ℕ) : (Fin 1 → Fin d) ≃ Fin d where
  toFun idx := idx 0
  invFun i _ := i
  left_inv idx := funext fun r ↦ by fin_cases r; rfl
  right_inv _ := rfl

private lemma fun_fin1_eq_iff {α : Type*} (j : Fin 1 → α) (a : α) :
    (j = fun _ ↦ a) ↔ j 0 = a :=
  ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun r ↦ by fin_cases r; exact h⟩

private lemma iteratedPartial_fin1_coordMonomial {d : ℕ} (i : Fin d) (j : Fin 1 → Fin d)
    (x : Space d) :
    iteratedPartial d (fin1Equiv d |>.symm i) (coordMonomial j) x =
      if j 0 = i then 1 else 0 := by
  unfold fin1Equiv
  rw [coordMonomial_eq_polyToField, iteratedPartial_polyToField, polyToField_apply]
  simp only [Equiv.coe_fn_symm_mk, List.ofFn_succ, Fin.isValue, List.ofFn_zero, List.foldr_cons,
    List.foldr_nil, Fin.prod_univ_one, MvPolynomial.pderiv_X, Pi.single_apply]
  split_ifs <;> simp

private lemma exists_tensor2_dot_subrepCoordEquiv {d : ℕ}
    (W : Submodule ℝ (Tensor d 2)) (A : Fin (Module.finrank ℝ W)) :
    ∃ u : Tensor d 2, ∀ w : W,
      subrepCoordEquiv W w A = ∑ idx : Fin 2 → Fin d, u idx * w.1 idx := by
  let dotBilin : Tensor d 2 →ₗ[ℝ] Tensor d 2 →ₗ[ℝ] ℝ :=
    { toFun := fun u ↦
        { toFun := fun v ↦ ∑ idx : Fin 2 → Fin d, u idx * v idx
          map_add' := fun v₁ v₂ ↦ by simp [mul_add, Finset.sum_add_distrib]
          map_smul' := fun c v ↦ by
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring }
      map_add' := fun u₁ u₂ ↦ LinearMap.ext fun v ↦ by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c u ↦ LinearMap.ext fun v ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, LinearMap.coe_mk, AddHom.coe_mk,
          LinearMap.smul_apply, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring }
  let Φ : W →ₗ[ℝ] Module.Dual ℝ W :=
    { toFun := fun u ↦ (dotBilin u.1).comp W.subtype
      map_add' := fun u₁ u₂ ↦ by
        ext w; change dotBilin (u₁.1 + u₂.1) w.1 = dotBilin u₁.1 w.1 + dotBilin u₂.1 w.1
        rw [map_add]; rfl
      map_smul' := fun c u ↦ by
        ext w; change dotBilin (c • u.1) w.1 = c • dotBilin u.1 w.1
        rw [map_smul]; rfl }
  have hΦ_inj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro u hu
    have hu0 : (∑ idx : Fin 2 → Fin d, u.1 idx * u.1 idx) = 0 := LinearMap.congr_fun hu u
    have hall := (Finset.sum_eq_zero_iff_of_nonneg
      (fun idx (_ : idx ∈ Finset.univ) ↦ mul_self_nonneg (u.1 idx))).1 hu0
    exact Subtype.ext (funext fun idx ↦ mul_self_eq_zero.1 (hall idx (Finset.mem_univ idx)))
  have hΦ_surj : Function.Surjective Φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Subspace.dual_finrank_eq (K := ℝ) (V := W)).symm).1 hΦ_inj
  obtain ⟨u, hu⟩ := hΦ_surj ((LinearMap.proj A).comp (subrepCoordEquiv W).toLinearMap)
  exact ⟨u.1, fun w ↦ (LinearMap.congr_fun hu w).symm⟩

private lemma gaussLawOp_subrepVectorKernel_eq {d : ℕ}
    (W : Submodule ℝ (Tensor d 2))
    (E : Space d → W)
    (hE : ∀ i j : Fin d, ContDiff ℝ 1 (fun y ↦ (E y).1 ![i, j]))
    (x : Space d) (j : Fin d) :
    gaussLawOp (fun (idx : Fin 1 → Fin d) a A ↦ ((Module.finBasis ℝ W) A).1 ![idx 0, a])
      (fun y ↦ subrepCoordEquiv W (E y)) x j =
      ∑ i : Fin d, partialDeriv d i (fun y ↦ (E y).1 ![i, j]) x := by
  have hE_idx : ∀ idx : Fin 2 → Fin d, ContDiff ℝ 1 (fun y ↦ (E y).1 idx) := fun idx ↦ by
    have hidx : idx = ![idx 0, idx 1] := by ext r; fin_cases r <;> rfl
    rw [hidx]; exact hE (idx 0) (idx 1)
  have hdiff_A : ∀ A : Fin (Module.finrank ℝ W),
      DifferentiableAt ℝ (fun y ↦ subrepCoordEquiv W (E y) A) x := by
    intro A
    obtain ⟨u, hu⟩ := exists_tensor2_dot_subrepCoordEquiv W A
    have hfn : (fun y ↦ subrepCoordEquiv W (E y) A) =
        fun y ↦ ∑ idx : Fin 2 → Fin d, u idx * (E y).1 idx := funext fun y ↦ hu (E y)
    rw [hfn]
    exact (ContDiff.sum fun idx _ ↦ contDiff_const.mul (hE_idx idx)).differentiable one_ne_zero x
  simp only [gaussLawOp_apply]
  have hidx1 : ∀ A : Fin (Module.finrank ℝ W),
      (∑ idx : Fin 1 → Fin d,
        ((Module.finBasis ℝ W) A).1 ![idx 0, j] *
          iteratedPartial d idx (fun y ↦ subrepCoordEquiv W (E y) A) x) =
      ∑ i : Fin d,
        ((Module.finBasis ℝ W) A).1 ![i, j] *
          partialDeriv d i (fun y ↦ subrepCoordEquiv W (E y) A) x := by
    intro A
    rw [← (fin1Equiv d).symm.sum_comp]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    unfold fin1Equiv
    simp [iteratedPartial_succ, iteratedPartial_zero]
  simp_rw [hidx1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hexp : (fun y : Space d ↦ (E y).1 ![i, j]) =
      fun y ↦ ∑ A : Fin (Module.finrank ℝ W),
        ((Module.finBasis ℝ W) A).1 ![i, j] * subrepCoordEquiv W (E y) A := by
    ext y
    let evalIJ : Tensor d 2 →ₗ[ℝ] ℝ := LinearMap.proj ![i, j]
    simpa [evalIJ, dualCoordVec_apply] using
      (sum_dualCoordVec_mul_subrepCoordEquiv W evalIJ (E y)).symm
  rw [hexp, partialDeriv_apply,
    fderiv_fun_sum (fun A _ ↦ (hdiff_A A).const_mul _), sum_apply]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  rw [fderiv_const_mul (hdiff_A A), smul_apply, smul_eq_mul, partialDeriv_apply]

private lemma subrepVectorKernel_annihilates_poly {d m : ℕ}
    (W : Submodule ℝ (Tensor d 2))
    (P : (Fin (1 + m) → Fin d) → Fin d → ℝ)
    (hsym : ∀ a : Fin d, (fun j ↦ P j a) ∈ symTensor d (1 + m))
    (hZ : AnnihilatesImageZ (fun (idx : Fin 1 → Fin d) a A ↦
      ((Module.finBasis ℝ W) A).1 ![idx 0, a]) P) :
    ∀ T ∈ W,
      (∑ i : Fin d, ∑ a : Fin d,
        T ![i, a] • MvPolynomial.pderiv i (tensorToPoly (fun j ↦ P j a))) = 0 := by
  let M : Fin d → MvPolynomial (Fin d) ℝ := fun a ↦ tensorToPoly (fun j ↦ P j a)
  let B := Module.finBasis ℝ W
  have hbasis_ann : ∀ A : Fin (Module.finrank ℝ W),
      (∑ i : Fin d, ∑ a : Fin d, (B A).1 ![i, a] • MvPolynomial.pderiv i (M a)) = 0 := by
    intro A
    rw [← polyToField_eq_zero_iff]
    ext x
    have hvan := annihilatesImageZ_imp_deriv_vanish
      (fun (idx : Fin 1 → Fin d) a A' ↦ (B A').1 ![idx 0, a]) P hsym hZ A x
    rw [← (fin1Equiv d).symm.sum_comp] at hvan
    have hrew :
        (∑ i : Fin d, ∑ a : Fin d, ∑ j : Fin (1 + m) → Fin d,
          P j a * (B A).1 ![(fin1Equiv d).symm i 0, a] *
            iteratedPartial d ((fin1Equiv d).symm i) (coordMonomial j) x) =
        polyToField
          (∑ i : Fin d, ∑ a : Fin d, (B A).1 ![i, a] • MvPolynomial.pderiv i (M a)) x := by
      simp only [polyToField_apply, map_sum, MvPolynomial.smul_eq_C_mul, map_mul,
        MvPolynomial.eval_C]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
      have hi : (fin1Equiv d).symm i 0 = i := by unfold fin1Equiv; rfl
      rw [hi]
      dsimp only [M]
      rw [tensorToPoly_apply, map_sum, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hiter :
          iteratedPartial d ((fin1Equiv d).symm i) (coordMonomial j) x =
            MvPolynomial.eval (fun r ↦ x.ofLp r)
              (MvPolynomial.pderiv i (∏ r : Fin (1 + m), MvPolynomial.X (R := ℝ) (j r))) := by
        unfold fin1Equiv
        rw [coordMonomial_eq_polyToField, iteratedPartial_polyToField, polyToField_apply]
        simp
      rw [hiter, Derivation.map_smul, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]
      ring
    rw [← hrew]; exact hvan
  intro T hT
  have hT_exp : (⟨T, hT⟩ : W) = ∑ A, B.equivFun ⟨T, hT⟩ A • B A :=
    (B.sum_equivFun ⟨T, hT⟩).symm
  have hT_val : T = ∑ A, B.equivFun ⟨T, hT⟩ A • (B A).1 := by
    conv_lhs => change (⟨T, hT⟩ : W).1; rw [hT_exp]
    simp only [Submodule.coe_sum, SetLike.val_smul]
  rw [hT_val]
  have hval_ij : ∀ i a : Fin d,
      (∑ A, B.equivFun ⟨T, hT⟩ A • (B A).1) ![i, a] =
        ∑ A, B.equivFun ⟨T, hT⟩ A * (B A).1 ![i, a] := fun i a ↦ by
    simp [Finset.sum_apply, smul_eq_mul]
  simp_rw [hval_ij, Finset.sum_smul, mul_smul]
  have hswap :
      (∑ i : Fin d, ∑ a : Fin d, ∑ A,
        B.equivFun ⟨T, hT⟩ A • ((B A).1 ![i, a] • MvPolynomial.pderiv i (M a))) =
      ∑ A, B.equivFun ⟨T, hT⟩ A •
        (∑ i : Fin d, ∑ a : Fin d, (B A).1 ![i, a] • MvPolynomial.pderiv i (M a)) := by
    calc
      _ = ∑ i : Fin d, ∑ A, ∑ a : Fin d,
            B.equivFun ⟨T, hT⟩ A • ((B A).1 ![i, a] • MvPolynomial.pderiv i (M a)) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ A, ∑ i : Fin d, ∑ a : Fin d,
            B.equivFun ⟨T, hT⟩ A • ((B A).1 ![i, a] • MvPolynomial.pderiv i (M a)) :=
          Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun A _ ↦ by simp_rw [← Finset.smul_sum]
  rw [hswap]
  exact Finset.sum_eq_zero fun A _ ↦ by rw [hbasis_ann A, smul_zero]

/-- Intrinsic rank-1 `GaussKernel` on $\square^{\vee 2}$ (`tracelessSymTensor d 2`) with vector
charge ($n_S = d$) realizing $\partial_i E^{\langle ij\rangle} = \rho^j$
(`Section 3.2`, `eq. (26)`). -/
noncomputable def tracelessSym2VectorKernel (d : ℕ) :
    GaussKernel d 1 (Module.finrank ℝ (tracelessSymTensor d 2)) d :=
  fun idx a A ↦ ((Module.finBasis ℝ (tracelessSymTensor d 2)) A).1 ![idx 0, a]

theorem tracelessSym2VectorKernel_def (d : ℕ) :
    tracelessSym2VectorKernel d =
      fun idx a A ↦ ((Module.finBasis ℝ (tracelessSymTensor d 2)) A).1 ![idx 0, a] := by
  unfold tracelessSym2VectorKernel; rfl

@[simp]
theorem tracelessSym2VectorKernel_apply (d : ℕ) (idx : Fin 1 → Fin d) (a : Fin d)
    (A : Fin (Module.finrank ℝ (tracelessSymTensor d 2))) :
    tracelessSym2VectorKernel d idx a A =
      ((Module.finBasis ℝ (tracelessSymTensor d 2)) A).1 ![idx 0, a] := by
  unfold tracelessSym2VectorKernel; rfl

/-- On $C^1$ fields $E : \mathbb{R}^d \to \square^{\vee 2}$, `gaussLawOp` for the intrinsic kernel
`tracelessSym2VectorKernel d` agrees with `tracelessSym2VectorChargeOp d`. -/
theorem gaussLawOp_tracelessSym2VectorKernel_eq {d : ℕ}
    (E : Space d → tracelessSymTensor d 2)
    (hE : ∀ i j : Fin d, ContDiff ℝ 1 (fun y ↦ (E y).1 ![i, j]))
    (x : Space d) (j : Fin d) :
    gaussLawOp (tracelessSym2VectorKernel d)
      (fun y ↦ subrepCoordEquiv (tracelessSymTensor d 2) (E y)) x j =
      tracelessSym2VectorChargeOp d (fun y ↦ (E y).1) x j := by
  rw [tracelessSym2VectorChargeOp_apply]
  have h := gaussLawOp_subrepVectorKernel_eq (tracelessSymTensor d 2) E hE x j
  unfold tracelessSym2VectorKernel
  exact h

/-- **`IsFractonic` classification of the traceless symmetric 2-tensor vector-charge theory
(`Section 3.2`, `eq. (27)` & `Table 1`, Model 4)**: in spatial dimension $d \ge 3$,
`tracelessSym2VectorKernel d` is fractonic (nontrivial trace moment $Q^{(1)}$ at $l = 1$, and zero
conserved moments for all $l > 2$). -/
theorem isFractonic_tracelessSym2VectorKernel {d : ℕ} (hd : 3 ≤ d) :
    IsFractonic (tracelessSym2VectorKernel d) := by
  rw [isFractonic_iff]
  refine ⟨?_, ⟨2, fun l hl P hP ↦ ?_⟩⟩
  · let a₀ : Fin d := ⟨0, by omega⟩
    let P₁ : (Fin 1 → Fin d) → Fin d → ℝ := fun j a ↦ if j 0 = a then 1 else 0
    have hsym₁ : ∀ a : Fin d, (fun j ↦ P₁ j a) ∈ symTensor d 1 := fun _ σ _ ↦ by
      have hσ : σ = 1 := Subsingleton.elim _ _
      subst hσ; rfl
    have hne₁ : ∃ j a, P₁ j a ≠ 0 := ⟨fun _ ↦ a₀, a₀, by simp [P₁]⟩
    have hZ₁ : AnnihilatesImageZ (tracelessSym2VectorKernel d) (m := 0) P₁ := by
      refine annihilatesImageZ_of_deriv_vanish (m := 0) (tracelessSym2VectorKernel d) P₁ hsym₁
        fun A x ↦ ?_
      rw [← (fin1Equiv d).symm.sum_comp]
      simp_rw [iteratedPartial_fin1_coordMonomial]
      have hterm : ∀ i : Fin d,
          (∑ a : Fin d, ∑ j : Fin 1 → Fin d,
            P₁ j a * tracelessSym2VectorKernel d ((fin1Equiv d).symm i) a A *
              (if j 0 = i then 1 else 0)) =
          ((Module.finBasis ℝ (tracelessSymTensor d 2)) A).1 ![i, i] := by
        intro i
        have hi0 : (fin1Equiv d).symm i 0 = i := by unfold fin1Equiv; rfl
        rw [Finset.sum_eq_single i]
        · rw [Finset.sum_eq_single (fun _ ↦ i)
            (fun j _ hji ↦ by
              have hj0 : j 0 ≠ i := fun h ↦ hji ((fun_fin1_eq_iff j i).2 h)
              simp [hj0])
            (fun hm ↦ absurd (Finset.mem_univ _) hm)]
          simp [P₁, hi0]
        · intro a _ hai
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          by_cases hja : j 0 = a
          · have hji : j 0 ≠ i := hja ▸ hai
            simp [hji]
          · simp [P₁, hja]
        · intro hm; exact absurd (Finset.mem_univ i) hm
      simp_rw [hterm]
      exact tracelessSym2_trace ((Module.finBasis ℝ (tracelessSymTensor d 2)) A).2
    exact ⟨1, le_rfl, P₁,
      (isConservedMomentProjector_add_iff_annihilatesImageZ (m := 0)
        (tracelessSym2VectorKernel d) P₁).2 ⟨hsym₁, hne₁, hZ₁⟩⟩
  · obtain ⟨m, rfl⟩ : ∃ m, l = 1 + m := ⟨l - 1, by omega⟩
    rcases (isConservedMomentProjector_add_iff_annihilatesImageZ
      (tracelessSym2VectorKernel d) P).1 hP with ⟨hsym, ⟨j₀, a₀, hne⟩, hZ⟩
    have hZ' : AnnihilatesImageZ
        (fun (idx : Fin 1 → Fin d) a A ↦
          ((Module.finBasis ℝ (tracelessSymTensor d 2)) A).1 ![idx 0, a]) P := by
      unfold tracelessSym2VectorKernel at hZ; exact hZ
    let M : Fin d → MvPolynomial (Fin d) ℝ := fun a ↦ tensorToPoly (fun j ↦ P j a)
    have hCK : IsConformalKillingPoly M :=
      (annihilates_tracelessSym2_iff_isConformalKillingPoly M).1
        (subrepVectorKernel_annihilates_poly (tracelessSymTensor d 2) P hsym hZ')
    have hM0 : ∀ a : Fin d, M a = 0 :=
      conformalKilling_poly_eq_zero_of_ge_three hd (by omega : 3 ≤ 1 + m) M
        (fun a ↦ tensorToPoly_isHomogeneous _) (isConformalKillingPoly_iff.1 hCK)
    have hPa0 : (fun j ↦ P j a₀) = 0 := by
      rw [← polyToSymTensor_tensorToPoly (hsym a₀)]
      change polyToSymTensor (M a₀) = 0
      rw [hM0 a₀, map_zero]
    exact hne (congrFun hPa0 j₀)

/-- Intrinsic rank-1 `GaussKernel` on $\square^{\odot 2}$ (`symTensor d 2`) with vector charge
($n_S = d$) realizing Pretko's vector-charge Gauss law $\partial_i E^{ij} = \rho^j$ without trace
constraint (`Table 1`, Model 3). -/
noncomputable def sym2VectorKernel (d : ℕ) :
    GaussKernel d 1 (Module.finrank ℝ (symTensor d 2)) d :=
  fun idx a A ↦ ((Module.finBasis ℝ (symTensor d 2)) A).1 ![idx 0, a]

theorem sym2VectorKernel_def (d : ℕ) :
    sym2VectorKernel d =
      fun idx a A ↦ ((Module.finBasis ℝ (symTensor d 2)) A).1 ![idx 0, a] := by
  unfold sym2VectorKernel; rfl

@[simp]
theorem sym2VectorKernel_apply (d : ℕ) (idx : Fin 1 → Fin d) (a : Fin d)
    (A : Fin (Module.finrank ℝ (symTensor d 2))) :
    sym2VectorKernel d idx a A = ((Module.finBasis ℝ (symTensor d 2)) A).1 ![idx 0, a] := by
  unfold sym2VectorKernel; rfl

/-- On $C^1$ fields $E : \mathbb{R}^d \to \square^{\odot 2}$, `gaussLawOp` for the intrinsic
kernel `sym2VectorKernel d` agrees with `sym2VectorChargeOp d`. -/
theorem gaussLawOp_sym2VectorKernel_eq {d : ℕ}
    (E : Space d → symTensor d 2)
    (hE : ∀ i j : Fin d, ContDiff ℝ 1 (fun y ↦ (E y).1 ![i, j]))
    (x : Space d) (j : Fin d) :
    gaussLawOp (sym2VectorKernel d)
      (fun y ↦ subrepCoordEquiv (symTensor d 2) (E y)) x j =
      sym2VectorChargeOp d (fun y ↦ (E y).1) x j := by
  rw [sym2VectorChargeOp_apply]
  have h := gaussLawOp_subrepVectorKernel_eq (symTensor d 2) E hE x j
  unfold sym2VectorKernel
  exact h

/-- **`IsFractonic` classification of Pretko's rank-2 vector-charge theory (`Table 1`, Model 3)**:
for spatial dimension $d \ge 2$, `sym2VectorKernel d` is fractonic (nontrivial angular-momentum
projector at $l = 1$, and zero conserved moments for all $l > 1$). -/
theorem isFractonic_sym2VectorKernel {d : ℕ} (hd : 2 ≤ d) :
    IsFractonic (sym2VectorKernel d) := by
  rw [isFractonic_iff]
  refine ⟨?_, ⟨1, fun l hl P hP ↦ ?_⟩⟩
  · let i₀ : Fin d := ⟨0, by omega⟩
    let i₁ : Fin d := ⟨1, hd⟩
    have h10 : i₁ ≠ i₀ := Fin.ne_of_val_ne (by change (1 : ℕ) ≠ 0; decide)
    let P₁ : (Fin 1 → Fin d) → Fin d → ℝ :=
      fun j a ↦ if j 0 = i₀ ∧ a = i₁ then 1 else if j 0 = i₁ ∧ a = i₀ then -1 else 0
    have hsym₁ : ∀ a : Fin d, (fun j ↦ P₁ j a) ∈ symTensor d 1 := fun _ σ _ ↦ by
      have hσ : σ = 1 := Subsingleton.elim _ _
      subst hσ; rfl
    have hne₁ : ∃ j a, P₁ j a ≠ 0 := ⟨fun _ ↦ i₀, i₁, by simp [P₁]⟩
    have hZ₁ : AnnihilatesImageZ (sym2VectorKernel d) (m := 0) P₁ := by
      refine annihilatesImageZ_of_deriv_vanish (m := 0) (sym2VectorKernel d) P₁ hsym₁
        fun A x ↦ ?_
      rw [← (fin1Equiv d).symm.sum_comp]
      simp_rw [iteratedPartial_fin1_coordMonomial]
      have hj_collapse : ∀ i a : Fin d,
          (∑ j : Fin 1 → Fin d,
            P₁ j a * sym2VectorKernel d ((fin1Equiv d).symm i) a A *
              (if j 0 = i then 1 else 0)) =
          P₁ (fun _ ↦ i) a * ((Module.finBasis ℝ (symTensor d 2)) A).1 ![i, a] := by
        intro i a
        have hi0 : (fin1Equiv d).symm i 0 = i := by unfold fin1Equiv; rfl
        rw [Finset.sum_eq_single (fun _ ↦ i)
          (fun j _ hj ↦ by
            have hj0 : j 0 ≠ i := fun h ↦ hj ((fun_fin1_eq_iff j i).2 h)
            simp [hj0])
          (fun hm ↦ absurd (Finset.mem_univ _) hm)]
        simp [hi0]
      simp_rw [hj_collapse]
      have hi_eval : ∀ i : Fin d,
          (∑ a : Fin d,
            P₁ (fun _ ↦ i) a * ((Module.finBasis ℝ (symTensor d 2)) A).1 ![i, a]) =
          if i = i₀ then ((Module.finBasis ℝ (symTensor d 2)) A).1 ![i₀, i₁]
          else if i = i₁ then -((Module.finBasis ℝ (symTensor d 2)) A).1 ![i₁, i₀]
          else 0 := by
        intro i
        by_cases hi0 : i = i₀
        · subst hi0
          rw [Finset.sum_eq_single i₁
            (fun a _ ha1 ↦ by simp [P₁, ha1, h10.symm])
            (fun hm ↦ absurd (Finset.mem_univ i₁) hm)]
          simp [P₁]
        · by_cases hi1 : i = i₁
          · subst hi1
            rw [Finset.sum_eq_single i₀
              (fun a _ ha0 ↦ by simp [P₁, ha0, h10])
              (fun hm ↦ absurd (Finset.mem_univ i₀) hm)]
            simp [P₁, h10]
          · simp only [hi0, hi1, ↓reduceIte]
            exact Finset.sum_eq_zero fun a _ ↦ by simp [P₁, hi0, hi1]
      simp_rw [hi_eval]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨h10, Finset.mem_univ i₁⟩)]
      simp only [↓reduceIte, h10]
      have hrest :
          (∑ u ∈ (Finset.univ.erase i₀).erase i₁,
            if u = i₀ then ((Module.finBasis ℝ (symTensor d 2)) A).1 ![i₀, i₁]
            else if u = i₁ then -((Module.finBasis ℝ (symTensor d 2)) A).1 ![i₁, i₀]
            else 0) = 0 := by
        refine Finset.sum_eq_zero fun u hu ↦ ?_
        have hu1 : u ≠ i₁ := (Finset.mem_erase.1 hu).1
        have hu0 : u ≠ i₀ := (Finset.mem_erase.1 (Finset.mem_erase.1 hu).2).1
        simp [hu0, hu1]
      rw [hrest, add_zero, sym2_sym ((Module.finBasis ℝ (symTensor d 2)) A).2 i₁ i₀]
      ring
    exact ⟨1, le_rfl, P₁,
      (isConservedMomentProjector_add_iff_annihilatesImageZ (m := 0)
        (sym2VectorKernel d) P₁).2 ⟨hsym₁, hne₁, hZ₁⟩⟩
  · obtain ⟨m, rfl⟩ : ∃ m, l = 1 + m := ⟨l - 1, by omega⟩
    rcases (isConservedMomentProjector_add_iff_annihilatesImageZ
      (sym2VectorKernel d) P).1 hP with ⟨hsym, ⟨j₀, a₀, hne⟩, hZ⟩
    have hZ' : AnnihilatesImageZ
        (fun (idx : Fin 1 → Fin d) a A ↦
          ((Module.finBasis ℝ (symTensor d 2)) A).1 ![idx 0, a]) P := by
      unfold sym2VectorKernel at hZ; exact hZ
    let M : Fin d → MvPolynomial (Fin d) ℝ := fun a ↦ tensorToPoly (fun j ↦ P j a)
    have hsym_ann := subrepVectorKernel_annihilates_poly (symTensor d 2) P hsym hZ'
    have hK : ∀ u v : Fin d, MvPolynomial.pderiv u (M v) + MvPolynomial.pderiv v (M u) = 0 := by
      intro u v
      let Euv : Tensor d 2 := fun idx ↦ if idx 0 = u ∧ idx 1 = v then 1 else 0
      let Tuv : Tensor d 2 := (2 : ℝ) • symmetrize Euv
      have hTuv_sym : Tuv ∈ symTensor d 2 := Submodule.smul_mem _ 2 (symmetrize_mem_symTensor Euv)
      have hTuv_val : ∀ i a : Fin d,
          Tuv ![i, a] =
            (if i = u ∧ a = v then 1 else 0) + (if a = u ∧ i = v then 1 else 0) := by
        intro i a
        dsimp only [Tuv, Pi.smul_apply, smul_eq_mul]
        rw [symmetrize_rank2]
        simp only [Euv, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        ring
      have h0 := hsym_ann Tuv hTuv_sym
      simp_rw [hTuv_val, add_smul, Finset.sum_add_distrib] at h0
      have hs1 :
          (∑ x : Fin d, ∑ a : Fin d,
            (if x = u ∧ a = v then (1 : ℝ) else 0) • MvPolynomial.pderiv x (M a)) =
          MvPolynomial.pderiv u (M v) := by
        rw [Finset.sum_eq_single u
          (fun x _ hx ↦ Finset.sum_eq_zero fun a _ ↦ by simp [hx])
          (fun hm ↦ absurd (Finset.mem_univ u) hm),
          Finset.sum_eq_single v
            (fun a _ ha ↦ by simp [ha])
            (fun hm ↦ absurd (Finset.mem_univ v) hm)]
        simp
      have hs2 :
          (∑ x : Fin d, ∑ a : Fin d,
            (if a = u ∧ x = v then (1 : ℝ) else 0) • MvPolynomial.pderiv x (M a)) =
          MvPolynomial.pderiv v (M u) := by
        rw [Finset.sum_eq_single v
          (fun x _ hx ↦ Finset.sum_eq_zero fun a _ ↦ by simp [hx])
          (fun hm ↦ absurd (Finset.mem_univ v) hm),
          Finset.sum_eq_single u
            (fun a _ ha ↦ by simp [ha])
            (fun hm ↦ absurd (Finset.mem_univ u) hm)]
        simp
      rwa [hs1, hs2] at h0
    have hM0 : ∀ a : Fin d, M a = 0 :=
      killing_poly_eq_zero_of_ge_two (by omega : 2 ≤ 1 + m) M
        (fun a ↦ tensorToPoly_isHomogeneous _) hK
    have hPa0 : (fun j ↦ P j a₀) = 0 := by
      rw [← polyToSymTensor_tensorToPoly (hsym a₀)]
      change polyToSymTensor (M a₀) = 0
      rw [hM0 a₀, map_zero]
    exact hne (congrFun hPa0 j₀)

end Papers.arxiv_2410_11678
