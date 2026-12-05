module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Priyanka Joshi, Helena Šmigoc, "Arbitrarily
   Finely Divisible Matrices", arXiv:2409.11125, https://arxiv.org/abs/2409.11125. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_11125.JordanRoots

public import Mathlib.LinearAlgebra.Matrix.IsDiag
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import TauCeti.Topology.MetricSpace.SeparatedBalls

/-!
# Nilpotent Part Vanishing and Multiplicity Rearrangement (`arXiv:2409.11125`, Section 3.2)

Formalization of Proposition 3.3 and Theorem 3.5 from Section 3 of Priyanka Joshi and
Helena Šmigoc, *Arbitrarily Finely Divisible Matrices* (`arXiv:2409.11125`), inside
`namespace Papers.arxiv_2409_11125` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `prop_nilpotentpart0` (Proposition `\label{prop:nilpotentpart0}`)
* `thm_multRearrangement_complex` (Theorem `\label{prop:M(A,L)complex}`)

## Formalization Notes

None.
-/

@[expose] public section

open Filter Matrix Metric Polynomial Topology
open scoped Matrix

namespace Papers.arxiv_2409_11125

/-! ### 1. Nilpotent Part Vanishing -/

section NilpotentPart

/-- If `μ` is a root of `M.charpoly`, there exists a nonzero vector `v` with
`(M ^ t) *ᵥ v = (μ ^ t) • v` for all `t : ℕ`. -/
theorem mulVec_pow_of_isRoot_charpoly {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) {μ : ℂ}
    (hμ : M.charpoly.IsRoot μ) :
    ∃ v : Fin n → ℂ, v ≠ 0 ∧ ∀ t : ℕ, (M ^ t) *ᵥ v = (μ ^ t) • v := by
  have heig : Module.End.HasEigenvalue M.mulVecLin μ :=
    (Module.End.hasEigenvalue_iff_isRoot_charpoly M.mulVecLin μ).mpr
      (by rwa [Matrix.charpoly_mulVecLin])
  obtain ⟨v, hv⟩ := heig.exists_hasEigenvector
  have hMv : M *ᵥ v = μ • v := hv.apply_eq_smul
  refine ⟨v, hv.2, fun t ↦ ?_⟩
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hMv, smul_smul, ← pow_succ]

private lemma charpoly_eq_X_pow_of_roots_eq_zero {d : ℕ} {p : ℂ[X]} (hmon : p.Monic)
    (hdeg : p.natDegree = d) (hroot0 : ∀ z ∈ p.roots, z = 0) : p = X ^ d := by
  have h1 := (IsAlgClosed.splits p).eq_prod_roots
  rw [hmon.leadingCoeff, map_one, one_mul] at h1
  have hcard : p.roots.card = d := by
    rw [Polynomial.splits_iff_card_roots.mp (IsAlgClosed.splits p), hdeg]
  have hmap : p.roots.map (fun a ↦ X - C a) = Multiset.replicate d X := by
    rw [← hcard]; generalize p.roots = s at hroot0 ⊢
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      simp [hroot0 a (Multiset.mem_cons_self a s),
        ih fun z hz ↦ hroot0 z (Multiset.mem_cons_of_mem hz)]
  rw [h1, hmap, Multiset.prod_replicate]

private lemma pow_eq_zero_of_isNilpotent {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (hM : IsNilpotent M) : M ^ n = 0 := by
  obtain ⟨k, hk⟩ := hM
  have hroot0 : ∀ μ ∈ M.charpoly.roots, μ = 0 := fun μ hμ ↦ by
    obtain ⟨v, hv_ne, hv_pow⟩ := mulVec_pow_of_isRoot_charpoly M
      ((Polynomial.mem_roots (Matrix.charpoly_monic M).ne_zero).mp hμ)
    have h0 := hv_pow k; rw [hk, Matrix.zero_mulVec] at h0
    exact eq_zero_of_pow_eq_zero (smul_left_injective ℂ hv_ne (h0.symm.trans (zero_smul ℂ v).symm))
  have hprod := charpoly_eq_X_pow_of_roots_eq_zero (Matrix.charpoly_monic M)
    (Matrix.charpoly_natDegree_eq_dim M) hroot0
  have hch := Matrix.aeval_self_charpoly M
  rw [hprod, map_pow, Polynomial.aeval_X] at hch; simpa using hch

/-- Proposition `\label{prop:nilpotentpart0}`: if `A : Matrix (Fin n) (Fin n) ℂ` has infinitely
many complex root exponents and `L ∈ complexRootLimits A`, then the zero-eigenvalue Jordan part
`N(A)` vanishes (`∀ k ∈ jcfBlockSizes 0 A, k = 1` and `∀ v ∈ rightGenEigenspace 0 A, A *ᵥ v = 0`),
and every eigenvalue `ν` of `L` satisfies `‖ν‖ = 1 ∨ ν = 0`. -/
theorem prop_nilpotentpart0 {n : ℕ} {A L : Matrix (Fin n) (Fin n) ℂ}
    (hinf : (complexRootExponents A).Infinite) (hL : L ∈ complexRootLimits A) :
    (∀ k ∈ jcfBlockSizes 0 A, k = 1) ∧
      (∀ v ∈ rightGenEigenspace 0 A, A *ᵥ v = 0) ∧
      (∀ {ν : ℂ}, L.charpoly.IsRoot ν → ‖ν‖ = 1 ∨ ν = 0) := by
  obtain ⟨c, hc_mem, hnc⟩ := Set.infinite_iff_exists_gt.mp hinf n
  obtain ⟨hc1, B, hBc⟩ := mem_complexRootExponents.mp hc_mem
  obtain ⟨n₁, n₀, J_star, N_zero, e, Z, hZ, hJ_star, hN_pow, hJCF, hN_iff⟩ :=
    exists_jcf_nonzero_nilpotent A
  obtain ⟨X₁, X₀, _, hX₀, _⟩ :=
    thm_complex_singular_roots hc1 hZ hBc.symm e hJ_star ⟨n, hN_pow⟩ hJCF
  have hX₀_nil : IsNilpotent X₀ := ⟨c * n, by rw [pow_mul, hX₀, hN_pow]⟩
  have hX₀_pow : X₀ ^ n₀ = 0 := pow_eq_zero_of_isNilpotent X₀ hX₀_nil
  have hn₀_le : n₀ ≤ n := by
    have hcard := Fintype.card_congr e; simp only [Fintype.card_sum, Fintype.card_fin] at hcard
    omega
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show n₀ ≤ c by omega)
  have hN0 : N_zero = 0 := by rw [← hX₀, hd, pow_add, hX₀_pow, zero_mul]
  have hZdet := (Matrix.isUnit_iff_isUnit_det Z).mp hZ
  let D : Matrix (Fin n) (Fin n) ℂ := directSumMatrix J_star 0 e
  have hA_eq : A = Z * D * Z⁻¹ := by
    have h1 : Z⁻¹ * A * Z = D := by dsimp only [D]; rwa [hN0] at hJCF
    calc A = (Z * Z⁻¹) * A * (Z * Z⁻¹) := by
          rw [Matrix.mul_nonsing_inv _ hZdet, Matrix.one_mul, Matrix.mul_one]
      _ = Z * (Z⁻¹ * A * Z) * Z⁻¹ := by simp only [Matrix.mul_assoc]
      _ = Z * D * Z⁻¹ := by rw [h1]
  refine ⟨hN_iff.mp hN0, fun v hv ↦ ?_,
    fun hν ↦ isRoot_charpoly_norm_eq_one_or_zero_of_mem_complexRootLimits hL hν⟩
  rw [rightGenEigenspace_def, Module.End.maxGenEigenspace_eq_genEigenspace_finrank,
    Module.End.mem_genEigenspace_nat] at hv
  simp only [zero_smul, sub_zero, Module.finrank_fin_fun] at hv
  have hAnv : (A ^ n) *ᵥ v = 0 := by
    have hlin : ∀ t : ℕ, (A.mulVecLin ^ t) v = (A ^ t) *ᵥ v := fun t ↦ by
      induction t with
      | zero => simp
      | succ t ih =>
        rw [pow_succ', mul_apply_eq_comp, ih, pow_succ', ← Matrix.mulVec_mulVec]; rfl
    rw [LinearMap.mem_ker, hlin] at hv; exact hv
  have hAn_eq : A ^ n = Z * directSumMatrix (J_star ^ n) 0 e * Z⁻¹ := by
    have hconj : ∀ t : ℕ, (Z * D * Z⁻¹) ^ t = Z * (D ^ t) * Z⁻¹ := fun t ↦ by
      induction t with
      | zero => simp [Matrix.mul_nonsing_inv _ hZdet]
      | succ t ih =>
        rw [pow_succ, ih, pow_succ]
        calc Z * D ^ t * Z⁻¹ * (Z * D * Z⁻¹) = Z * (D ^ t * (Z⁻¹ * Z) * D) * Z⁻¹ := by
              simp only [Matrix.mul_assoc]
          _ = Z * (D ^ t * D) * Z⁻¹ := by rw [Matrix.nonsing_inv_mul _ hZdet, Matrix.mul_one]
    rw [hA_eq, hconj n]; dsimp only [D]; rw [directSumMatrix_pow]
    cases n with | zero => simp | succ m => simp [zero_pow (Nat.succ_ne_zero m)]
  let w : Fin n → ℂ := Z⁻¹ *ᵥ v
  have hDw : directSumMatrix (J_star ^ n) (0 : Matrix (Fin n₀) (Fin n₀) ℂ) e *ᵥ w = 0 := by
    calc directSumMatrix (J_star ^ n) 0 e *ᵥ w =
          ((Z⁻¹ * Z) * directSumMatrix (J_star ^ n) 0 e) *ᵥ (Z⁻¹ *ᵥ v) := by
            rw [Matrix.nonsing_inv_mul _ hZdet, Matrix.one_mul]
      _ = Z⁻¹ *ᵥ ((Z * directSumMatrix (J_star ^ n) 0 e * Z⁻¹) *ᵥ v) := by
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = 0 := by rw [← hAn_eq, hAnv, Matrix.mulVec_zero]
  let w₁ : Fin n₁ → ℂ := fun j ↦ w (e (.inl j))
  have hJw₁ : (J_star ^ n) *ᵥ w₁ = 0 := by
    ext i
    have hi := congrFun hDw (e (.inl i))
    rw [Matrix.mulVec, dotProduct, ← e.sum_comp, Fintype.sum_sum_type] at hi
    simp only [directSumMatrix_apply_inl_inl, directSumMatrix_apply_inl_inr, zero_mul,
      Finset.sum_const_zero, add_zero] at hi
    exact hi
  have hJndet := (Matrix.isUnit_iff_isUnit_det _).mp (hJ_star.pow n)
  have hw₁0 : w₁ = 0 := by
    have h1 := congrArg ((J_star ^ n)⁻¹ *ᵥ ·) hJw₁
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hJndet, Matrix.one_mulVec,
      Matrix.mulVec_zero] at h1
  have hD1w : D *ᵥ w = 0 := by
    ext p; obtain ⟨a, rfl⟩ := e.surjective p
    dsimp only [D]; rw [Matrix.mulVec, dotProduct, ← e.sum_comp, Fintype.sum_sum_type]
    rcases a with i | i
    · simp only [directSumMatrix_apply_inl_inl, directSumMatrix_apply_inl_inr, zero_mul,
        Finset.sum_const_zero, add_zero]
      have hmul : ∑ x : Fin n₁, J_star i x * w₁ x = ((J_star *ᵥ w₁) i) := rfl
      rw [hmul, hw₁0, Matrix.mulVec_zero]; rfl
    · simp [directSumMatrix_apply_inr_inl, directSumMatrix_apply_inr_inr]
  rw [hA_eq]
  calc (Z * D * Z⁻¹) *ᵥ v = Z *ᵥ (D *ᵥ w) := by
        simp only [w, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = 0 := by rw [hD1w, Matrix.mulVec_zero]

end NilpotentPart

/-! ### 2. Multiplicity Rearrangement Theorem -/

section MultiplicityRearrangement

private lemma charpoly_conj_right {n : ℕ} {Z M : Matrix (Fin n) (Fin n) ℂ} (hZ : IsUnit Z) :
    (Z * M * Z⁻¹).charpoly = M.charpoly := by
  have hZdet := (Matrix.isUnit_iff_isUnit_det Z).mp hZ
  calc (Z * M * Z⁻¹).charpoly = (Z⁻¹ * (Z * M)).charpoly := Matrix.charpoly_mul_comm (Z * M) Z⁻¹
    _ = ((Z⁻¹ * Z) * M).charpoly := by rw [Matrix.mul_assoc]
    _ = M.charpoly := by rw [Matrix.nonsing_inv_mul _ hZdet, Matrix.one_mul]

private lemma restrict_mulVecLin_pow {n : ℕ} {W : Submodule ℂ (Fin n → ℂ)}
    (M : Matrix (Fin n) (Fin n) ℂ) (hMW : ∀ w ∈ W, M.mulVecLin w ∈ W) (t : ℕ) (x : W) :
    (((M.mulVecLin.restrict hMW) ^ t) x).1 = (M ^ t) *ᵥ x.1 := by
  induction t with
  | zero => rw [pow_zero, pow_zero, one_apply_eq_self, Matrix.one_mulVec]
  | succ t ih =>
    rw [pow_succ', mul_apply_eq_comp]
    change M *ᵥ (((M.mulVecLin.restrict hMW) ^ t) x).1 = _
    rw [ih, pow_succ', ← Matrix.mulVec_mulVec]

private lemma restrict_sub_smul_pow {n : ℕ} {W : Submodule ℂ (Fin n → ℂ)}
    (M : Matrix (Fin n) (Fin n) ℂ) (hMW : ∀ w ∈ W, M.mulVecLin w ∈ W)
    (z : ℂ) (t : ℕ) (x : W) :
    ((((M.mulVecLin.restrict hMW) - z • (1 : Module.End ℂ W)) ^ t) x).1 =
      (((M.mulVecLin - z • (1 : Module.End ℂ (Fin n → ℂ))) ^ t) x.1) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [pow_succ', mul_apply_eq_comp]
    change (M.mulVecLin - z • (1 : Module.End ℂ (Fin n → ℂ)))
      ((((M.mulVecLin.restrict hMW) - z • (1 : Module.End ℂ W)) ^ t) x).1 = _
    rw [ih, ← mul_apply_eq_comp, ← pow_succ']

/-- Matrix representation of powers of restricted `mulVecLin` along a basis `b` of `W`. -/
theorem toMatrix_restrict_pow_eq {n d : ℕ} {W : Submodule ℂ (Fin n → ℂ)}
    (b : Module.Basis (Fin d) ℂ W)
    {B A : Matrix (Fin n) (Fin n) ℂ} (hBW : ∀ w ∈ W, B.mulVecLin w ∈ W)
    (hAW : ∀ w ∈ W, A.mulVecLin w ∈ W) (c : ℕ) (hpow : B ^ c = A) :
    (LinearMap.toMatrix b b (B.mulVecLin.restrict hBW)) ^ c =
      LinearMap.toMatrix b b (A.mulVecLin.restrict hAW) := by
  have hpow_end : ∀ k : ℕ, LinearMap.toMatrix b b ((B.mulVecLin.restrict hBW) ^ k) =
      (LinearMap.toMatrix b b (B.mulVecLin.restrict hBW)) ^ k := fun k ↦ by
    induction k with
    | zero => simp [LinearMap.toMatrix_one]
    | succ k ih => rw [pow_succ, pow_succ, LinearMap.toMatrix_mul, ih]
  rw [← hpow_end]
  congr 1
  refine LinearMap.ext fun x ↦ Subtype.ext ?_
  rw [restrict_mulVecLin_pow, hpow]; rfl

private lemma toMatrix_equivFun_apply {W : Type*} [AddCommGroup W] [Module ℂ W]
    {d : ℕ} (b : Module.Basis (Fin d) ℂ W) (f : Module.End ℂ W) (w : W) :
    b.equivFun (f w) = (LinearMap.toMatrix b b f) *ᵥ (b.equivFun w) := by
  ext i
  calc b.equivFun (f w) i = b.equivFun (f (∑ j : Fin d, b.repr w j • b j)) i :=
        congrArg (fun x ↦ b.equivFun (f x) i) (b.sum_repr w).symm
    _ = ∑ j : Fin d, b.repr w j * b.repr (f (b j)) i := by
        rw [map_sum, map_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_smul, map_smul, Pi.smul_apply, smul_eq_mul, Module.Basis.equivFun_apply]
    _ = ((LinearMap.toMatrix b b f) *ᵥ (b.equivFun w)) i := by
        simp [LinearMap.toMatrix_apply, Module.Basis.equivFun_apply, Matrix.mulVec, dotProduct,
          mul_comm]

private lemma toMatrix_restrict_sub_smul_pow {n d : ℕ} {W : Submodule ℂ (Fin n → ℂ)}
    (b : Module.Basis (Fin d) ℂ W) {M : Matrix (Fin n) (Fin n) ℂ}
    (hMW : ∀ w ∈ W, M.mulVecLin w ∈ W) (z : ℂ) (t : ℕ) (w : W) :
    b.equivFun ((((M.mulVecLin.restrict hMW) - z • (1 : Module.End ℂ W)) ^ t) w) =
      (((LinearMap.toMatrix b b (M.mulVecLin.restrict hMW)).mulVecLin -
        z • (1 : Module.End ℂ (Fin d → ℂ))) ^ t) (b.equivFun w) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', mul_apply_eq_comp]
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, map_sub, map_smul]
    rw [toMatrix_equivFun_apply b (M.mulVecLin.restrict hMW), ih]
    change (((LinearMap.toMatrix b b (M.mulVecLin.restrict hMW)).mulVecLin -
        z • (1 : Module.End ℂ (Fin d → ℂ)))
      ((((LinearMap.toMatrix b b (M.mulVecLin.restrict hMW)).mulVecLin -
        z • (1 : Module.End ℂ (Fin d → ℂ))) ^ t) (b.equivFun w))) = _
    rw [← mul_apply_eq_comp, ← pow_succ']

/-- Root multiplicity of `z` in the characteristic polynomial of the restriction of `M` to
`rightGenEigenspace lam A` equals `genEigenspaceInterDim A M lam z`. -/
theorem toMatrix_restrict_roots_count {n d : ℕ} {A M : Matrix (Fin n) (Fin n) ℂ}
    {lam : ℂ} (b : Module.Basis (Fin d) ℂ (rightGenEigenspace lam A))
    (hMW : ∀ w ∈ rightGenEigenspace lam A, M.mulVecLin w ∈ rightGenEigenspace lam A)
    (z : ℂ) :
    (LinearMap.toMatrix b b (M.mulVecLin.restrict hMW)).charpoly.roots.count z =
      genEigenspaceInterDim A M lam z := by
  let W := rightGenEigenspace lam A
  let M_W := LinearMap.toMatrix b b (M.mulVecLin.restrict hMW)
  rw [Polynomial.count_roots, ← algMult_def, ← finrank_rightGenEigenspace_eq_algMult]
  change Module.finrank ℂ ↥(Module.End.maxGenEigenspace M_W.mulVecLin z) =
    genEigenspaceInterDim A M lam z
  let eInter : Module.End.maxGenEigenspace M_W.mulVecLin z ≃ₗ[ℂ]
      ↥(rightGenEigenspace lam A ⊓ rightGenEigenspace z M) :=
    { toFun := fun y ↦ ⟨(b.equivFun.symm y.1).1,
        ⟨(b.equivFun.symm y.1).2, by
          obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace _ _ _).mp y.2
          rw [rightGenEigenspace_def, SetLike.mem_coe, Module.End.mem_maxGenEigenspace]
          refine ⟨k, ?_⟩
          rw [← restrict_sub_smul_pow M hMW]
          have hk0 : (((M.mulVecLin.restrict hMW) - z • (1 : Module.End ℂ W)) ^ k)
              (b.equivFun.symm y.1) = 0 := by
            apply b.equivFun.injective
            rw [toMatrix_restrict_sub_smul_pow b hMW, b.equivFun.apply_symm_apply, map_zero]
            exact hk
          rw [hk0]; rfl⟩⟩
      invFun := fun x ↦ ⟨b.equivFun ⟨x.1, x.2.1⟩, by
        obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace _ _ _).mp x.2.2
        rw [Module.End.mem_maxGenEigenspace]; refine ⟨k, ?_⟩
        rw [← toMatrix_restrict_sub_smul_pow b hMW]
        have hk0 : (((M.mulVecLin.restrict hMW) - z • (1 : Module.End ℂ W)) ^ k)
            ⟨x.1, x.2.1⟩ = 0 := Subtype.ext (by rw [restrict_sub_smul_pow]; exact hk)
        rw [hk0, map_zero]⟩
      map_add' := fun _ _ ↦ Subtype.ext (by simp [add_smul, Finset.sum_add_distrib])
      map_smul' := fun _ _ ↦ Subtype.ext (by simp)
      left_inv := fun y ↦ Subtype.ext (b.equivFun.apply_symm_apply y.1)
      right_inv := fun x ↦ Subtype.ext (by
        dsimp only; exact congrArg Subtype.val (b.equivFun.symm_apply_apply ⟨x.1, x.2.1⟩)) }
  rw [eInter.finrank_eq, genEigenspaceInterDim_def]

private lemma roots_prod_X_sub_C_pow {ι : Type*} (s : Finset ι) (μ : ι → ℂ) (sz : ι → ℕ) :
    (∏ r ∈ s, (X - C (μ r)) ^ (sz r)).roots = ∑ r ∈ s, Multiset.replicate (sz r) (μ r) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hmon1 : ((X - C (μ a)) ^ (sz a) : ℂ[X]).Monic := (Polynomial.monic_X_sub_C _).pow _
    have hmon2 : (∏ r ∈ s, (X - C (μ r)) ^ (sz r) : ℂ[X]).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun r _ ↦ (Polynomial.monic_X_sub_C _).pow _
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      Polynomial.roots_mul (hmon1.mul hmon2).ne_zero, Polynomial.roots_pow,
      Polynomial.roots_X_sub_C, Multiset.nsmul_singleton, ih]

private lemma countP_replicate_eq (k : ℕ) (x : ℂ) (P : ℂ → Prop) [DecidablePred P] :
    (Multiset.replicate k x).countP P = if P x then k else 0 := by
  induction k with
  | zero => simp
  | succ k ih => rw [Multiset.replicate_succ, Multiset.countP_cons, ih]; split_ifs <;> omega

private lemma countP_sum_replicate_eq {ι : Type*} (s : Finset ι) (μ : ι → ℂ)
    (sz : ι → ℕ) (P : ℂ → Prop) [DecidablePred P] :
    (∑ r ∈ s, Multiset.replicate (sz r) (μ r)).countP P =
      ((s.val.filter (fun r ↦ P (μ r))).map sz).sum := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Multiset.countP_add, countP_replicate_eq, ih,
      Finset.insert_val, Multiset.ndinsert_of_notMem ha, Multiset.filter_cons]
    split_ifs <;> simp

/-- Any complex root limit `L ∈ complexRootLimits A` commutes with `A`. -/
theorem commute_of_mem_complexRootLimits {n : ℕ} {A L : Matrix (Fin n) (Fin n) ℂ}
    (hL : L ∈ complexRootLimits A) : Commute L A := by
  obtain ⟨c, B, _, _, hpow, hlim⟩ := mem_complexRootLimits.mp hL
  have hcommB : ∀ i, B i * A = A * B i := fun i ↦ (hpow i ▸ Commute.self_pow (B i) (c i)).eq
  have h1 : Tendsto (fun i ↦ B i * A) atTop (𝓝 (L * A)) := hlim.mul tendsto_const_nhds
  have h2 : Tendsto (fun i ↦ A * B i) atTop (𝓝 (A * L)) := tendsto_const_nhds.mul hlim
  simp_rw [hcommB] at h1; exact tendsto_nhds_unique h1 h2

/-- If `M` commutes with `A`, `M.mulVecLin` preserves `rightGenEigenspace lam A`. -/
theorem mapsTo_rightGenEigenspace_of_commute {n : ℕ} {M A : Matrix (Fin n) (Fin n) ℂ}
    (hcomm : Commute M A) (lam : ℂ) :
    ∀ v ∈ rightGenEigenspace lam A, M.mulVecLin v ∈ rightGenEigenspace lam A :=
  Module.End.mapsTo_maxGenEigenspace_of_comm
    (LinearMap.ext fun v ↦ by simp [Matrix.mulVec_mulVec, hcomm.eq]) lam

private lemma iSup_finset_coe {n : ℕ} {α : Type*} (s : Finset α)
    (f : α → Submodule ℂ (Fin n → ℂ)) : (⨆ x ∈ s, f x) = ⨆ x : s, f x.1 :=
  le_antisymm (iSup₂_le fun x hx ↦ le_iSup (fun y : s ↦ f y.1) ⟨x, hx⟩)
    (iSup_le fun y ↦ le_iSup₂ (f := fun x (_ : x ∈ s) ↦ f x) y.1 y.2)

private lemma finrank_iSup_eq_sum_of_iSupIndep {n : ℕ} {ι : Type*} [Fintype ι]
    {W : ι → Submodule ℂ (Fin n → ℂ)} (hind : iSupIndep W) :
    Module.finrank ℂ ↥(⨆ i : ι, W i) = ∑ i : ι, Module.finrank ℂ ↥(W i) := by
  classical
  have hsub : ∀ s : Finset ι,
      Module.finrank ℂ ↥(⨆ i ∈ s, W i) = ∑ i ∈ s, Module.finrank ℂ ↥(W i) := by
    intro s; induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.iSup_insert, Finset.sum_insert ha]
      have hsum := Submodule.finrank_sup_add_finrank_inf_eq (W a) (⨆ i ∈ s, W i)
      have hdisj : W a ⊓ (⨆ i ∈ s, W i) = ⊥ := disjoint_iff.mp (hind.disjoint_biSup ha)
      rw [hdisj, finrank_bot, add_zero] at hsum
      rw [hsum, ih]
  have huniv_eq : (⨆ i ∈ Finset.univ, W i) = ⨆ i : ι, W i :=
    iSup_congr fun i ↦ iSup_pos (Finset.mem_univ i)
  rw [← huniv_eq]
  exact hsub Finset.univ

private lemma rightGenEigenspace_eq_iSup_inter_of_commute {n : ℕ}
    {A L : Matrix (Fin n) (Fin n) ℂ} (hcomm : Commute L A) (nu : ℂ) :
    rightGenEigenspace nu L =
      ⨆ μ ∈ A.charpoly.roots.toFinset, (rightGenEigenspace μ A ⊓ rightGenEigenspace nu L) := by
  classical
  let S := A.charpoly.roots.toFinset
  have htop : (⨆ μ : S, rightGenEigenspace μ.1 A) = ⊤ := by
    rw [eq_top_iff, ← Module.End.iSup_maxGenEigenspace_eq_top A.mulVecLin]
    refine iSup_le fun μ ↦ ?_
    by_cases hμ : μ ∈ S
    · exact le_iSup (fun x : S ↦ rightGenEigenspace x.1 A) ⟨μ, hμ⟩
    · have h0 : rightGenEigenspace μ A = ⊥ := by
        refine Submodule.finrank_eq_zero.mp ?_
        rw [finrank_rightGenEigenspace_eq_algMult, algMult_def]
        by_contra hne
        have hroot := (algMult_pos_iff (lam := μ) (A := A)).mp (Nat.pos_of_ne_zero hne)
        exact hμ (Multiset.mem_toFinset.mpr
          ((Polynomial.mem_roots (Matrix.charpoly_monic A).ne_zero).mpr hroot))
      rw [← rightGenEigenspace_def, h0]; exact bot_le
  have hind : iSupIndep (fun μ : S ↦ rightGenEigenspace μ.1 A) :=
    (Module.End.independent_maxGenEigenspace A.mulVecLin).comp Subtype.val_injective
  have hint := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hind htop
  have hcoe_eq : ∀ u : DirectSum S (fun μ : S ↦ rightGenEigenspace μ.1 A),
      (DirectSum.coeAddMonoidHom (fun μ : S ↦ rightGenEigenspace μ.1 A)) u =
        ∑ μ : S, (u μ).1 := fun u ↦ by
    change (DFinsupp.sumAddHom
      fun μ : S ↦ AddSubmonoidClass.subtype (rightGenEigenspace μ.1 A)) u = _
    rw [DFinsupp.sumAddHom_apply, DFinsupp.sum]
    exact Finset.sum_subset (Finset.subset_univ _) fun μ _ hnot ↦ by
      rw [DFinsupp.notMem_support_iff.mp hnot, map_zero]
  change rightGenEigenspace nu L = ⨆ μ ∈ S, (rightGenEigenspace μ A ⊓ rightGenEigenspace nu L)
  rw [iSup_finset_coe]
  refine le_antisymm (fun v hv ↦ ?_) (iSup_le fun μ ↦ inf_le_right)
  obtain ⟨w, hw⟩ := hint.2 v
  rw [hcoe_eq] at hw
  have hv_nil : ((L.mulVecLin - nu • (1 : Module.End ℂ (Fin n → ℂ))) ^ n) v = 0 := by
    rw [rightGenEigenspace_def, Module.End.maxGenEigenspace_eq_genEigenspace_finrank,
      Module.End.mem_genEigenspace_nat] at hv
    simpa [Module.finrank_fin_fun] using hv
  have hmaps : ∀ μ : S,
      ((L.mulVecLin - nu • (1 : Module.End ℂ (Fin n → ℂ))) ^ n) (w μ).1 ∈
        rightGenEigenspace μ.1 A := fun μ ↦ by
    have hstep : ∀ (t : ℕ) (x : Fin n → ℂ), x ∈ rightGenEigenspace μ.1 A →
        ((L.mulVecLin - nu • (1 : Module.End ℂ (Fin n → ℂ))) ^ t) x ∈
          rightGenEigenspace μ.1 A := fun t ↦ by
      induction t with
      | zero => intro x hx; simpa using hx
      | succ t ih =>
        intro x hx; rw [pow_succ', mul_apply_eq_comp]
        exact (rightGenEigenspace μ.1 A).sub_mem
          (mapsTo_rightGenEigenspace_of_commute hcomm μ.1 _ (ih x hx))
          ((rightGenEigenspace μ.1 A).smul_mem nu (ih x hx))
    exact hstep n (w μ).1 (w μ).2
  have hsum0 : ∑ μ : S, ((L.mulVecLin - nu • (1 : Module.End ℂ (Fin n → ℂ))) ^ n) (w μ).1 = 0 := by
    rw [← map_sum, hw, hv_nil]
  have hcomp0 : ∀ μ : S, (w μ).1 ∈ rightGenEigenspace nu L := fun μ ↦ by
    let df : DirectSum S (fun μ : S ↦ rightGenEigenspace μ.1 A) :=
      DFinsupp.equivFunOnFintype.symm fun μ ↦ ⟨_, hmaps μ⟩
    have hdf_apply : ∀ μ : S,
        (df μ).1 = ((L.mulVecLin - nu • (1 : Module.End ℂ (Fin n → ℂ))) ^ n) (w μ).1 :=
      fun _ ↦ rfl
    have hdf0 : df = 0 := hint.1 (by
      rw [hcoe_eq, map_zero]
      simp_rw [hdf_apply]
      exact hsum0)
    have hval := congrArg Subtype.val (DFinsupp.ext_iff.mp hdf0 μ)
    rw [hdf_apply] at hval
    rw [rightGenEigenspace_def, Module.End.maxGenEigenspace_eq_genEigenspace_finrank,
      Module.End.mem_genEigenspace_nat, Module.finrank_fin_fun]
    exact hval
  rw [← hw]
  exact sum_mem fun μ _ ↦ Submodule.mem_iSup_of_mem μ ⟨(w μ).2, hcomp0 μ⟩

private lemma genEigenspaceInterDim_zero_left_eq_zero {n : ℕ}
    {A L : Matrix (Fin n) (Fin n) ℂ} (hL : L ∈ complexRootLimits A) {nu : ℂ} (hnu : nu ≠ 0) :
    genEigenspaceInterDim A L 0 nu = 0 := by
  obtain ⟨c, B, hc_mono, hc1, hpow, hlim⟩ := mem_complexRootLimits.mp hL
  have hinf : (complexRootExponents A).Infinite :=
    Set.Infinite.mono (by rintro _ ⟨i, rfl⟩; exact ⟨hc1 i, B i, Set.mem_univ _, hpow i⟩)
      (Set.infinite_range_of_injective hc_mono.injective)
  obtain ⟨_, hA0, _⟩ := prop_nilpotentpart0 hinf hL
  let W₀ := rightGenEigenspace 0 A
  have hBW₀ : ∀ i, ∀ w ∈ W₀, (B i).mulVecLin w ∈ W₀ := fun i ↦
    mapsTo_rightGenEigenspace_of_commute (hpow i ▸ Commute.self_pow (B i) (c i)) 0
  obtain ⟨hLW₀, hcoeff⟩ := Module.End.tendsto_restrict_charpoly_coeff hlim hBW₀
  let d₀ := Module.finrank ℂ W₀
  have hBchar : ∀ i, ((B i).mulVecLin.restrict (hBW₀ i)).charpoly = X ^ d₀ := fun i ↦ by
    have hnil : (((B i).mulVecLin.restrict (hBW₀ i)) ^ (c i)) = 0 :=
      LinearMap.ext fun ⟨w, hw⟩ ↦
        Subtype.ext (by rw [restrict_mulVecLin_pow, hpow i, hA0 w hw]; rfl)
    have hmon := LinearMap.charpoly_monic ((B i).mulVecLin.restrict (hBW₀ i))
    have hroot0 : ∀ z ∈ ((B i).mulVecLin.restrict (hBW₀ i)).charpoly.roots, z = 0 := fun z hz ↦ by
      obtain ⟨v, hv⟩ := ((Module.End.hasEigenvalue_iff_isRoot_charpoly _ z).mpr
        ((Polynomial.mem_roots hmon.ne_zero).mp hz)).exists_hasEigenvector
      have hpow_v : ∀ t : ℕ, (((B i).mulVecLin.restrict (hBW₀ i)) ^ t) v = (z ^ t) • v := fun t ↦ by
        induction t with
        | zero => simp
        | succ t ih =>
          rw [pow_succ', mul_apply_eq_comp, ih, LinearMap.map_smul, hv.apply_eq_smul,
            smul_smul, ← pow_succ]
      have h0 := hpow_v (c i); rw [hnil, LinearMap.zero_apply] at h0
      exact eq_zero_of_pow_eq_zero (smul_left_injective ℂ hv.2 (h0.symm.trans (zero_smul ℂ v).symm))
    exact charpoly_eq_X_pow_of_roots_eq_zero hmon (LinearMap.charpoly_natDegree _) hroot0
  have hLchar : (L.mulVecLin.restrict hLW₀).charpoly = X ^ d₀ := by
    ext k
    have hk1 := hcoeff k; simp_rw [hBchar] at hk1
    exact tendsto_nhds_unique hk1 tendsto_const_nhds
  have hLnil : (L.mulVecLin.restrict hLW₀) ^ d₀ = 0 := by
    have hch := LinearMap.aeval_self_charpoly (L.mulVecLin.restrict hLW₀)
    rw [hLchar, map_pow, Polynomial.aeval_X] at hch; exact hch
  rw [genEigenspaceInterDim_def, Submodule.finrank_eq_zero, eq_bot_iff]
  rintro v ⟨hv0, hvnu⟩
  rw [Submodule.mem_bot]
  obtain ⟨P, Q, hPQ⟩ := (Polynomial.isCoprime_X_sub_C_of_isUnit_sub
    (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hnu.symm))).symm.pow (n := d₀) (m := n)
  have heval := congrArg (fun p : ℂ[X] ↦ (Polynomial.aeval (L.mulVecLin.restrict hLW₀) p) ⟨v, hv0⟩)
    hPQ
  rw [C_0, sub_zero, map_add, map_mul, map_mul, map_pow, map_pow, map_sub, Polynomial.aeval_X,
    Polynomial.aeval_C, map_one, LinearMap.add_apply, mul_apply_eq_comp, mul_apply_eq_comp,
    hLnil, LinearMap.zero_apply, map_zero, add_zero] at heval
  rw [SetLike.mem_coe, rightGenEigenspace_def, Module.End.maxGenEigenspace_eq_genEigenspace_finrank,
    Module.End.mem_genEigenspace_nat, Module.finrank_fin_fun] at hvnu
  have hann : (((L.mulVecLin.restrict hLW₀) - nu • (1 : Module.End ℂ W₀)) ^ n) ⟨v, hv0⟩ = 0 :=
    Subtype.ext (by rw [restrict_sub_smul_pow L hLW₀]; simpa using hvnu)
  have h1 : (((L.mulVecLin.restrict hLW₀) -
      algebraMap ℂ (Module.End ℂ W₀) nu) ^ n) ⟨v, hv0⟩ = 0 := by
    simpa [Algebra.algebraMap_eq_smul_one] using hann
  rw [h1, map_zero] at heval; exact congrArg Subtype.val heval.symm

/-- For characteristic polynomials `(B_W i).charpoly` converging coefficientwise to `L_W.charpoly`,
there is an isolating ball radius `r_ball ≤ r_max` around the eigenvalues of `L` such that
eventually all roots of `(B_W i).charpoly` lie in those balls and the root count in
`Metric.ball ν.1 r_ball` equals `multRearrangement A L ⟨lam, hlam⟩ ν`. -/
theorem eventually_ball_roots_count_eq {n d : ℕ} {A L : Matrix (Fin n) (Fin n) ℂ}
    {lam : ℂ} (hlam : lam ∈ nonzeroSpectrum A)
    {B_W : ℕ → Matrix (Fin d) (Fin d) ℂ} {L_W : Matrix (Fin d) (Fin d) ℂ}
    (hchar_coeff : ∀ k : ℕ,
      Tendsto (fun i ↦ (B_W i).charpoly.coeff k) atTop (𝓝 (L_W.charpoly.coeff k)))
    (hLW_count : ∀ nu : ℂ, L_W.charpoly.roots.count nu = genEigenspaceInterDim A L lam nu)
    {r_max : ℝ} (hr_max : 0 < r_max) :
    ∃ r_ball : ℝ, 0 < r_ball ∧ r_ball ≤ r_max ∧
      (∀ ν₁ ∈ L.charpoly.roots.toFinset, ∀ ν₂ ∈ L.charpoly.roots.toFinset, ν₁ ≠ ν₂ →
        Disjoint (Metric.ball ν₁ r_ball) (Metric.ball ν₂ r_ball)) ∧
      (∀ᶠ i in atTop, ∀ z ∈ (B_W i).charpoly.roots,
        ∃ ν ∈ L_W.charpoly.roots.toFinset, z ∈ Metric.ball ν r_ball) ∧
      (∀ᶠ i in atTop, ∀ (ν : nonzeroSpectrum L) (dec : DecidablePred (· ∈ Metric.ball ν.1 r_ball)),
        @Multiset.countP ℂ (· ∈ Metric.ball ν.1 r_ball) dec (B_W i).charpoly.roots =
          multRearrangement A L ⟨lam, hlam⟩ ν) := by
  classical
  let S_L := L.charpoly.roots.toFinset
  have hLW_sub : L_W.charpoly.roots.toFinset ⊆ S_L := by
    intro nu hnu
    have hpos : 0 < L_W.charpoly.roots.count nu :=
      Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hnu)
    rw [hLW_count] at hpos
    have hisr := (algMult_pos_iff (lam := nu) (A := L)).mp
      (lt_of_lt_of_le hpos (genEigenspaceInterDim_le_algMult_right A L lam nu))
    exact Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots (Matrix.charpoly_monic L).ne_zero).mpr hisr)
  obtain ⟨r₀, hr₀, -, hsep⟩ := TauCeti.exists_pos_closedBall_subset_and_lt_dist
    (T := S_L) (U := fun _ ↦ Set.univ) fun _ _ ↦ Filter.univ_mem
  let r_ball := min r₀ r_max
  have hr_ball : 0 < r_ball := lt_min hr₀ hr_max
  have hdisj_SL : ∀ ν₁ ∈ S_L, ∀ ν₂ ∈ S_L, ν₁ ≠ ν₂ →
      Disjoint (Metric.ball ν₁ r_ball) (Metric.ball ν₂ r_ball) := by
    intro ν₁ h₁ ν₂ h₂ hne; rw [Set.disjoint_left]; intro z hz₁ hz₂
    have hlt := hsep ν₁ h₁ ν₂ h₂ hne
    have htri : dist ν₁ ν₂ ≤ dist ν₁ z + dist z ν₂ := dist_triangle ν₁ z ν₂
    rw [dist_comm ν₁ z] at htri
    linarith [Metric.mem_ball.mp hz₁, Metric.mem_ball.mp hz₂, min_le_left r₀ r_max]
  obtain ⟨hev_mem, hev_cnt⟩ := Polynomial.eventually_roots_mem_iUnion_and_countP_eq
    (P := fun i ↦ (B_W i).charpoly) (Q := L_W.charpoly) (d := d)
    (fun i ↦ Matrix.charpoly_monic (B_W i)) (Matrix.charpoly_monic L_W)
    (fun i ↦ by simp [Matrix.charpoly_natDegree_eq_dim])
    (by simp [Matrix.charpoly_natDegree_eq_dim])
    hchar_coeff hr_ball (fun ν₁ h₁ ν₂ h₂ hne ↦ hdisj_SL ν₁ (hLW_sub h₁) ν₂ (hLW_sub h₂) hne)
  refine ⟨r_ball, hr_ball, min_le_right r₀ r_max, hdisj_SL, hev_mem, ?_⟩
  rw [eventually_all]; intro ν; rw [eventually_all]; intro dec
  by_cases hν_mem : ν.1 ∈ L_W.charpoly.roots.toFinset
  · filter_upwards [hev_cnt ν.1 hν_mem] with i hi
    rw [Subsingleton.elim dec _, hi, hLW_count, multRearrangement_apply]
  · filter_upwards [hev_mem] with i hi
    have h0_right : multRearrangement A L ⟨lam, hlam⟩ ν = 0 := by
      rw [multRearrangement_apply, ← hLW_count]
      exact Multiset.count_eq_zero.mpr (fun h ↦ hν_mem (Multiset.mem_toFinset.mpr h))
    rw [h0_right, @Multiset.countP_eq_zero ℂ (· ∈ Metric.ball ν.1 r_ball) dec]
    intro z hz hball
    obtain ⟨ν', hν'_mem, hball'⟩ := hi z hz
    have hne : ν.1 ≠ ν' := fun heq ↦ hν_mem (heq ▸ hν'_mem)
    exact Set.disjoint_left.mp (hdisj_SL ν.1 (Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots (Matrix.charpoly_monic L).ne_zero).mpr
        (mem_nonzeroSpectrum.mp ν.2).2)) ν' (hLW_sub hν'_mem) hne) hball hball'

/-- Evaluating `M.charpoly` at `0` yields `(-M).det`. -/
theorem charpoly_eval_zero_eq_det_neg {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    Polynomial.eval 0 M.charpoly = (-M).det := by
  change (Polynomial.evalRingHom (0 : ℂ)) M.charmatrix.det = (-M).det
  rw [RingHom.map_det]; congr 1; ext i j
  by_cases h : i = j <;> simp [Matrix.charmatrix, h]

private lemma multRearrangement_row_partition {n : ℕ} {A L : Matrix (Fin n) (Fin n) ℂ}
    (hL : L ∈ complexRootLimits A) (lam : ℂ) (hlam : lam ∈ nonzeroSpectrum A) :
    (∃ B_part : nonzeroSpectrum L → Multiset ℕ,
      (∑ ν : nonzeroSpectrum L, B_part ν) = jcfBlockSizes lam A ∧
      ∀ ν : nonzeroSpectrum L, (B_part ν).sum = multRearrangement A L ⟨lam, hlam⟩ ν) ∧
    (∑ ν : nonzeroSpectrum L, multRearrangement A L ⟨lam, hlam⟩ ν) = algMult lam A := by
  classical
  obtain ⟨c, B, hc_mono, hc1, hpow, hlim⟩ := mem_complexRootLimits.mp hL
  have hlam_ne : lam ≠ 0 := (mem_nonzeroSpectrum.mp hlam).1
  let W := rightGenEigenspace lam A
  let d := Module.finrank ℂ W
  let b := Module.finBasis ℂ W
  have hAW : ∀ w ∈ W, A.mulVecLin w ∈ W :=
    mapsTo_rightGenEigenspace_of_commute (Commute.refl A) lam
  have hBW : ∀ i, ∀ w ∈ W, (B i).mulVecLin w ∈ W := fun i ↦
    mapsTo_rightGenEigenspace_of_commute (hpow i ▸ Commute.self_pow (B i) (c i)) lam
  obtain ⟨hLW, hcoeff⟩ := Module.End.tendsto_restrict_charpoly_coeff hlim hBW
  let A_W : Matrix (Fin d) (Fin d) ℂ := LinearMap.toMatrix b b (A.mulVecLin.restrict hAW)
  let B_W : ℕ → Matrix (Fin d) (Fin d) ℂ := fun i ↦
    LinearMap.toMatrix b b ((B i).mulVecLin.restrict (hBW i))
  let L_W : Matrix (Fin d) (Fin d) ℂ := LinearMap.toMatrix b b (L.mulVecLin.restrict hLW)
  have hBW_pow : ∀ i, (B_W i) ^ (c i) = A_W := fun i ↦
    toMatrix_restrict_pow_eq b (hBW i) hAW (c i) (hpow i)
  have hAW_jcf : ∀ z : ℂ, jcfBlockSizes z A_W = if z = lam then jcfBlockSizes lam A else 0 := by
    intro z
    refine (eq_jcfBlockSizes_of_finrank_ker_pow_eq z A_W (fun k hk ↦ by
      split_ifs at hk with hz
      · exact jcfBlockSizes_pos lam A hk
      · simp at hk) fun j ↦ ?_).symm
    let kEquiv : LinearMap.ker (((A.mulVecLin.restrict hAW) - z • (1 : Module.End ℂ W)) ^ j) ≃ₗ[ℂ]
        LinearMap.ker ((A_W.mulVecLin - z • (1 : Module.End ℂ (Fin d → ℂ))) ^ j) :=
      { toFun := fun x ↦ ⟨b.equivFun x.1, by
          rw [LinearMap.mem_ker, ← toMatrix_restrict_sub_smul_pow b hAW,
            LinearMap.mem_ker.mp x.2, map_zero]⟩
        invFun := fun y ↦ ⟨b.equivFun.symm y.1, by
          rw [LinearMap.mem_ker]; apply b.equivFun.injective
          rw [toMatrix_restrict_sub_smul_pow b hAW, b.equivFun.apply_symm_apply, map_zero]
          exact LinearMap.mem_ker.mp y.2⟩
        map_add' := fun _ _ ↦ Subtype.ext (by simp)
        map_smul' := fun _ _ ↦ Subtype.ext (by simp)
        left_inv := fun x ↦ Subtype.ext (b.equivFun.symm_apply_apply x.1)
        right_inv := fun y ↦ Subtype.ext (b.equivFun.apply_symm_apply y.1) }
    rw [← kEquiv.finrank_eq]
    split_ifs with hz
    · subst hz; rw [← finrank_ker_sub_pow_eq_sum_jcfBlockSizes]
      let kW : LinearMap.ker (((A.mulVecLin.restrict hAW) - z • (1 : Module.End ℂ W)) ^ j) ≃ₗ[ℂ]
          LinearMap.ker ((A.mulVecLin - z • (1 : Module.End ℂ (Fin n → ℂ))) ^ j) :=
        { toFun := fun x ↦ ⟨x.1.1, by
            rw [LinearMap.mem_ker, ← restrict_sub_smul_pow A hAW, LinearMap.mem_ker.mp x.2]; rfl⟩
          invFun := fun y ↦ ⟨⟨y.1, by
            change (y : Fin n → ℂ) ∈ rightGenEigenspace z A
            rw [rightGenEigenspace_def, Module.End.mem_maxGenEigenspace]
            exact ⟨j, LinearMap.mem_ker.mp y.2⟩⟩,
            Subtype.ext (by rw [restrict_sub_smul_pow]; exact y.2)⟩
          map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
          left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
      exact kW.finrank_eq
    · simp only [Multiset.map_zero, Multiset.sum_zero, Submodule.finrank_eq_zero, eq_bot_iff]
      rintro ⟨v, hv⟩ hvker
      rw [Submodule.mem_bot]; apply Subtype.ext
      rw [LinearMap.mem_ker, Subtype.ext_iff, restrict_sub_smul_pow] at hvker
      have hvz : v ∈ rightGenEigenspace z A := by
        rw [rightGenEigenspace_def, Module.End.mem_maxGenEigenspace]; exact ⟨j, hvker⟩
      exact (Submodule.disjoint_def.mp (Module.End.disjoint_genEigenspace A.mulVecLin hz ⊤ ⊤))
        v hvz hv
  have hAW_unit : IsUnit A_W := by
    by_contra hnu
    have hdet0 : A_W.det = 0 := by
      rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_ne_iff] at hnu; exact hnu
    have hpos0 : 0 < algMult 0 A_W := (algMult_pos_iff (lam := 0) (A := A_W)).mpr
      (by rw [Polynomial.IsRoot, charpoly_eval_zero_eq_det_neg, Matrix.det_neg, hdet0, mul_zero])
    rw [← sum_jcfBlockSizes_eq_algMult, hAW_jcf 0,
      ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hlam_ne)] at hpos0
    simp at hpos0
  obtain ⟨m_W, lam_W, sizes_W, hsizes_W, e_W, Z_W, hZ_W, hJCF_W⟩ :=
    exists_jcf_sigmaBlockDiagEquiv A_W
  have hlam_W_eq : ∀ r : Fin m_W, lam_W r = lam := fun r ↦ by
    have hmem : sizes_W r ∈ jcfBlockSizes (lam_W r) A_W := by
      rw [← jcfBlockSizes_conj (lam_W r) A_W Z_W hZ_W, hJCF_W,
        jcfBlockSizes_sigmaBlockDiagEquiv_jordanBlock lam_W sizes_W hsizes_W e_W]
      exact Multiset.mem_map.mpr ⟨r, Multiset.mem_filter.mpr ⟨Finset.mem_univ r, rfl⟩, rfl⟩
    rw [hAW_jcf] at hmem; split_ifs at hmem with h
    · exact h
    · simp at hmem
  have hsizes_W_map : Finset.univ.val.map sizes_W = jcfBlockSizes lam A := by
    have h1 := jcfBlockSizes_conj lam A_W Z_W hZ_W
    rw [hJCF_W, jcfBlockSizes_sigmaBlockDiagEquiv_jordanBlock lam_W sizes_W hsizes_W e_W,
      hAW_jcf lam, ite_eq_left_iff.mpr fun h ↦ absurd rfl h] at h1
    have hfilt : Finset.univ.val.filter (fun r : Fin m_W ↦ lam_W r = lam) = Finset.univ.val := by
      ext r; simp [hlam_W_eq r]
    rw [hfilt] at h1; exact h1
  have hBW_coeff : ∀ k : ℕ,
      Tendsto (fun i ↦ (B_W i).charpoly.coeff k) atTop (𝓝 (L_W.charpoly.coeff k)) := fun k ↦ by
    have h1 : ∀ i, (B_W i).charpoly = ((B i).mulVecLin.restrict (hBW i)).charpoly :=
      fun i ↦ LinearMap.charpoly_toMatrix _ b
    have h2 : L_W.charpoly = (L.mulVecLin.restrict hLW).charpoly :=
      LinearMap.charpoly_toMatrix _ b
    simp_rw [h1, h2]; exact hcoeff k
  obtain ⟨r_ball, hr_ball, _, hdisj_SL, hev_mem, hev_all_cnt⟩ :=
    eventually_ball_roots_count_eq hlam hBW_coeff
      (toMatrix_restrict_roots_count b hLW) (by norm_num : (0 : ℝ) < 1 / 2)
  have hnorm_lim : Tendsto (fun i ↦ ‖lam‖ ^ ((c i : ℝ)⁻¹)) atTop (𝓝 1) := by
    have hexp : Tendsto (fun i ↦ ((c i : ℝ)⁻¹)) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hc_mono.tendsto_atTop)
    simpa [Function.comp_def] using
      (Real.continuousAt_const_rpow (norm_ne_zero_iff.mpr hlam_ne)).tendsto.comp hexp
  have hev_norm : ∀ᶠ i in atTop, (1 / 2 : ℝ) < ‖lam‖ ^ ((c i : ℝ)⁻¹) :=
    hnorm_lim.eventually (Ioi_mem_nhds (by norm_num))
  obtain ⟨i₀, hi₀_mem, hi₀_cnt, hi₀_norm⟩ := (hev_mem.and (hev_all_cnt.and hev_norm)).exists
  obtain ⟨μ₀, U₀, hμ₀_pow, hU₀, _, hB_W_eq⟩ :=
    (thm_higham_lin_roots_iff (hc1 i₀) hAW_unit hZ_W hsizes_W e_W hJCF_W).mp (hBW_pow i₀)
  have hchar_i₀ : (B_W i₀).charpoly = ∏ r : Fin m_W, (X - C (μ₀ r)) ^ (sizes_W r) := by
    have hconj_eq : Z_W * U₀ * sigmaBlockDiagEquiv
        (fun r ↦ jordanBlockRoot (lam_W r) (μ₀ r) (sizes_W r) (c i₀)) e_W * U₀⁻¹ * Z_W⁻¹ =
        (Z_W * U₀) * sigmaBlockDiagEquiv
          (fun r ↦ jordanBlockRoot (lam_W r) (μ₀ r) (sizes_W r) (c i₀)) e_W * (Z_W * U₀)⁻¹ := by
      rw [Matrix.mul_inv_rev]; simp only [Matrix.mul_assoc]
    rw [hB_W_eq, hconj_eq, charpoly_conj_right (hZ_W.mul hU₀), charpoly_sigmaBlockDiagEquiv]
    exact Finset.prod_congr rfl fun r _ ↦
      charpoly_jordanBlockRoot (lam_W r) (μ₀ r) (sizes_W r) (c i₀)
  have hroots_multiset : (B_W i₀).charpoly.roots =
      ∑ r : Fin m_W, Multiset.replicate (sizes_W r) (μ₀ r) := by
    rw [hchar_i₀, roots_prod_X_sub_C_pow]
  have hunique_ball : ∀ r : Fin m_W, ∃! ν : nonzeroSpectrum L, μ₀ r ∈ Metric.ball ν.1 r_ball := by
    intro r
    have hmem_roots : μ₀ r ∈ (B_W i₀).charpoly.roots := by
      rw [hroots_multiset, Multiset.mem_sum]
      refine ⟨r, Finset.mem_univ r, Multiset.mem_replicate.mpr ⟨(hsizes_W r).ne', rfl⟩⟩
    obtain ⟨ν, hν_LW, hball⟩ := hi₀_mem (μ₀ r) hmem_roots
    have hν_SL : ν ∈ L.charpoly.roots.toFinset := by
      have hpos : 0 < L_W.charpoly.roots.count ν :=
        Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hν_LW)
      rw [toMatrix_restrict_roots_count b hLW] at hpos
      have hisr := (algMult_pos_iff (lam := ν) (A := L)).mp
        (lt_of_lt_of_le hpos (genEigenspaceInterDim_le_algMult_right A L lam ν))
      exact Multiset.mem_toFinset.mpr
        ((Polynomial.mem_roots (Matrix.charpoly_monic L).ne_zero).mpr hisr)
    have hν_ne0 : ν ≠ 0 := by
      intro h0; rw [h0, Metric.mem_ball, dist_zero_right] at hball
      have hμ_norm : ‖μ₀ r‖ = ‖lam‖ ^ ((c i₀ : ℝ)⁻¹) := by
        have hpow_norm : ‖μ₀ r‖ ^ (c i₀) = ‖lam‖ := by
          rw [← norm_pow, hμ₀_pow r, hlam_W_eq r]
        rw [← hpow_norm, ← Real.rpow_natCast,
          Real.rpow_rpow_inv (norm_nonneg _) (Nat.cast_ne_zero.mpr (by have := hc1 i₀; omega))]
      linarith
    refine ⟨⟨ν, mem_nonzeroSpectrum.mpr ⟨hν_ne0,
      (Polynomial.mem_roots (Matrix.charpoly_monic L).ne_zero).mp
        (Multiset.mem_toFinset.mp hν_SL)⟩⟩, hball, fun ν' hball' ↦ Subtype.ext ?_⟩
    by_contra hne
    have hν'_SL : ν'.1 ∈ L.charpoly.roots.toFinset := Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots (Matrix.charpoly_monic L).ne_zero).mpr (mem_nonzeroSpectrum.mp ν'.2).2)
    exact Set.disjoint_left.mp (hdisj_SL ν'.1 hν'_SL ν hν_SL hne) hball' hball
  let B_part : nonzeroSpectrum L → Multiset ℕ := fun ν ↦
    (Finset.univ.val.filter (fun r : Fin m_W ↦ μ₀ r ∈ Metric.ball ν.1 r_ball)).map sizes_W
  have hmap_sum : ∀ (s : Finset (nonzeroSpectrum L))
      (g : nonzeroSpectrum L → Multiset (Fin m_W)),
      (∑ ν ∈ s, g ν).map sizes_W = ∑ ν ∈ s, (g ν).map sizes_W := fun s g ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => simp [Finset.sum_insert ha, Multiset.map_add, ih]
  have hpart_sum : (∑ ν : nonzeroSpectrum L, B_part ν) = jcfBlockSizes lam A := by
    rw [← hsizes_W_map]; dsimp only [B_part]; rw [← hmap_sum]; congr 1; ext r
    have hcnt_r : Multiset.count r Finset.univ.val = 1 :=
      Multiset.count_eq_one_of_mem Finset.univ.nodup (Finset.mem_univ r)
    simp only [Multiset.count_sum', Multiset.count_filter, hcnt_r, Finset.sum_boole]
    obtain ⟨ν₀, hball₀, huniq₀⟩ := hunique_ball r
    have hcard1 : (Finset.univ.filter fun ν : nonzeroSpectrum L ↦
        μ₀ r ∈ Metric.ball ν.1 r_ball).card = 1 := by
      rw [Finset.card_eq_one]; refine ⟨ν₀, ?_⟩; ext ν
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h ↦ huniq₀ ν h, fun h ↦ h ▸ hball₀⟩
    exact hcard1
  have hpart_elt_sum : ∀ ν : nonzeroSpectrum L,
      (B_part ν).sum = multRearrangement A L ⟨lam, hlam⟩ ν := fun ν ↦ by
    have hcnt := hi₀_cnt ν (Classical.decPred _)
    rw [hroots_multiset, countP_sum_replicate_eq] at hcnt; exact hcnt
  refine ⟨⟨B_part, hpart_sum, hpart_elt_sum⟩, ?_⟩
  calc (∑ ν : nonzeroSpectrum L, multRearrangement A L ⟨lam, hlam⟩ ν) =
        ∑ ν : nonzeroSpectrum L, (B_part ν).sum :=
          Finset.sum_congr rfl fun ν _ ↦ (hpart_elt_sum ν).symm
    _ = (∑ ν : nonzeroSpectrum L, B_part ν).sum := (Multiset.sum_sum B_part Finset.univ).symm
    _ = (jcfBlockSizes lam A).sum := by rw [hpart_sum]
    _ = algMult lam A := sum_jcfBlockSizes_eq_algMult lam A

private lemma span_iSup_of_eq_iSup_inter {n : ℕ} {ι : Type*}
    (U : Submodule ℂ (Fin n → ℂ)) (W : ι → Submodule ℂ (Fin n → ℂ)) (m : ι → ℕ)
    (hm : ∀ i, Module.finrank ℂ ↥(U ⊓ W i) = m i) (hU : U = ⨆ i : ι, (U ⊓ W i)) :
    U ≤ (⨆ (i : ι) (_ : m i ≠ 0), W i) ∧
      ((∀ i : ι, m i ≠ 0 → Module.finrank ℂ ↥(W i) = m i) →
        U = ⨆ (i : ι) (_ : m i ≠ 0), W i) := by
  have heq_nz : U = ⨆ (i : ι) (_ : m i ≠ 0), (U ⊓ W i) := by
    conv_lhs => rw [hU]
    refine le_antisymm (iSup_le fun i ↦ ?_) (iSup₂_le fun i _ ↦ le_iSup (fun j ↦ U ⊓ W j) i)
    by_cases hm0 : m i = 0
    · have hbot : U ⊓ W i = ⊥ := Submodule.finrank_eq_zero.mp ((hm i).trans hm0)
      rw [hbot]; exact bot_le
    · exact le_iSup₂ (f := fun (i : ι) (_ : m i ≠ 0) ↦ U ⊓ W i) i hm0
  refine ⟨?_, fun hall ↦ ?_⟩
  · rw [heq_nz]; exact iSup₂_le fun i hm0 ↦ le_iSup₂_of_le i hm0 inf_le_right
  · rw [heq_nz]; refine iSup_congr fun i ↦ iSup_congr fun hm0 ↦ ?_
    refine Submodule.eq_of_le_of_finrank_eq inf_le_right ((hm i).trans (hall i hm0).symm)

private lemma multRearrangement_col_sum {n : ℕ} {A L : Matrix (Fin n) (Fin n) ℂ}
    (hL : L ∈ complexRootLimits A) (nu : ℂ) (hnu : nu ∈ nonzeroSpectrum L) :
    (∑ lam : nonzeroSpectrum A, multRearrangement A L lam ⟨nu, hnu⟩) = algMult nu L := by
  classical
  have hnu_ne : nu ≠ 0 := (mem_nonzeroSpectrum.mp hnu).1
  have hdecomp :=
    rightGenEigenspace_eq_iSup_inter_of_commute (commute_of_mem_complexRootLimits hL) nu
  let S_A := A.charpoly.roots.toFinset
  have hind : iSupIndep (fun μ : S_A ↦ rightGenEigenspace μ.1 A ⊓ rightGenEigenspace nu L) :=
    ((Module.End.independent_maxGenEigenspace A.mulVecLin).comp Subtype.val_injective).mono
      fun _ ↦ inf_le_left
  have hfin : Module.finrank ℂ ↥(rightGenEigenspace nu L) =
      ∑ μ : S_A, genEigenspaceInterDim A L μ.1 nu := by
    rw [hdecomp]
    change Module.finrank ℂ ↥(⨆ μ ∈ S_A, rightGenEigenspace μ A ⊓ rightGenEigenspace nu L) = _
    rw [iSup_finset_coe, finrank_iSup_eq_sum_of_iSupIndep hind]
    refine Finset.sum_congr rfl fun μ _ ↦ (genEigenspaceInterDim_def A L μ.1 nu).symm
  have hsum_lhs : (∑ lam : nonzeroSpectrum A, multRearrangement A L lam ⟨nu, hnu⟩) =
      ∑ lam ∈ nonzeroSpectrum A, genEigenspaceInterDim A L lam nu := by
    calc (∑ lam : nonzeroSpectrum A, multRearrangement A L lam ⟨nu, hnu⟩) =
          ∑ lam : nonzeroSpectrum A, genEigenspaceInterDim A L lam.1 nu :=
            Finset.sum_congr rfl fun lam _ ↦ multRearrangement_apply A L lam ⟨nu, hnu⟩
      _ = ∑ lam ∈ nonzeroSpectrum A, genEigenspaceInterDim A L lam nu :=
            Finset.sum_coe_sort (nonzeroSpectrum A) (fun lam ↦ genEigenspaceInterDim A L lam nu)
  rw [hsum_lhs, ← finrank_rightGenEigenspace_eq_algMult, hfin,
    Finset.sum_coe_sort S_A (fun μ ↦ genEigenspaceInterDim A L μ nu), nonzeroSpectrum_def A]
  by_cases h0 : (0 : ℂ) ∈ S_A
  · rw [← Finset.add_sum_erase S_A _ h0, genEigenspaceInterDim_zero_left_eq_zero hL hnu_ne,
      zero_add]
  · rw [Finset.erase_eq_of_notMem h0]

private lemma multRearrangement_left_span {n : ℕ} {A L : Matrix (Fin n) (Fin n) ℂ}
    (hL : L ∈ complexRootLimits A) (lam : ℂ) (hlam : lam ∈ nonzeroSpectrum A) :
    rightGenEigenspace lam A ≤
      (⨆ (ν : nonzeroSpectrum L) (_ : multRearrangement A L ⟨lam, hlam⟩ ν ≠ 0),
        rightGenEigenspace ν.1 L) ∧
    ((∀ ν : nonzeroSpectrum L, multRearrangement A L ⟨lam, hlam⟩ ν ≠ 0 →
        algMult ν.1 L = multRearrangement A L ⟨lam, hlam⟩ ν) →
      rightGenEigenspace lam A =
        ⨆ (ν : nonzeroSpectrum L) (_ : multRearrangement A L ⟨lam, hlam⟩ ν ≠ 0),
          rightGenEigenspace ν.1 L) := by
  have hindL : iSupIndep (fun ν : nonzeroSpectrum L ↦
      rightGenEigenspace lam A ⊓ rightGenEigenspace ν.1 L) :=
    ((Module.End.independent_maxGenEigenspace L.mulVecLin).comp Subtype.val_injective).mono
      fun _ ↦ inf_le_right
  have heq_sup : rightGenEigenspace lam A =
      ⨆ ν : nonzeroSpectrum L, (rightGenEigenspace lam A ⊓ rightGenEigenspace ν.1 L) := by
    refine (Submodule.eq_of_le_of_finrank_eq (iSup_le fun _ ↦ inf_le_left) ?_).symm
    rw [finrank_iSup_eq_sum_of_iSupIndep hindL, finrank_rightGenEigenspace_eq_algMult,
      ← (multRearrangement_row_partition hL lam hlam).2]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    exact (genEigenspaceInterDim_def A L lam ν.1).symm.trans
      (multRearrangement_apply A L ⟨lam, hlam⟩ ν).symm
  have hsp := span_iSup_of_eq_iSup_inter (rightGenEigenspace lam A)
    (fun ν : nonzeroSpectrum L ↦ rightGenEigenspace ν.1 L)
    (fun ν ↦ multRearrangement A L ⟨lam, hlam⟩ ν) (fun _ ↦ rfl) heq_sup
  exact ⟨hsp.1, fun hall ↦ hsp.2 fun ν hM0 ↦
    (finrank_rightGenEigenspace_eq_algMult ν.1 L).trans (hall ν hM0)⟩

private lemma multRearrangement_right_span {n : ℕ} {A L : Matrix (Fin n) (Fin n) ℂ}
    (hL : L ∈ complexRootLimits A) (nu : ℂ) (hnu : nu ∈ nonzeroSpectrum L) :
    rightGenEigenspace nu L ≤
      (⨆ (lam : nonzeroSpectrum A) (_ : multRearrangement A L lam ⟨nu, hnu⟩ ≠ 0),
        rightGenEigenspace lam.1 A) ∧
    ((∀ lam : nonzeroSpectrum A, multRearrangement A L lam ⟨nu, hnu⟩ ≠ 0 →
        algMult lam.1 A = multRearrangement A L lam ⟨nu, hnu⟩) →
      rightGenEigenspace nu L =
        ⨆ (lam : nonzeroSpectrum A) (_ : multRearrangement A L lam ⟨nu, hnu⟩ ≠ 0),
          rightGenEigenspace lam.1 A) := by
  have hindA : iSupIndep (fun lam : nonzeroSpectrum A ↦
      rightGenEigenspace lam.1 A ⊓ rightGenEigenspace nu L) :=
    ((Module.End.independent_maxGenEigenspace A.mulVecLin).comp Subtype.val_injective).mono
      fun _ ↦ inf_le_left
  have heq_sup : rightGenEigenspace nu L =
      ⨆ lam : nonzeroSpectrum A, (rightGenEigenspace nu L ⊓ rightGenEigenspace lam.1 A) := by
    have hcomm_symm : ∀ lam : nonzeroSpectrum A,
        rightGenEigenspace lam.1 A ⊓ rightGenEigenspace nu L =
          rightGenEigenspace nu L ⊓ rightGenEigenspace lam.1 A := fun _ ↦ inf_comm _ _
    simp_rw [hcomm_symm] at hindA
    refine (Submodule.eq_of_le_of_finrank_eq (iSup_le fun _ ↦ inf_le_left) ?_).symm
    rw [finrank_iSup_eq_sum_of_iSupIndep hindA, finrank_rightGenEigenspace_eq_algMult,
      ← multRearrangement_col_sum hL nu hnu]
    refine Finset.sum_congr rfl fun lam _ ↦ ?_
    rw [inf_comm]
    exact (genEigenspaceInterDim_def A L lam.1 nu).symm.trans
      (multRearrangement_apply A L lam ⟨nu, hnu⟩).symm
  have hsp := span_iSup_of_eq_iSup_inter (rightGenEigenspace nu L)
    (fun lam : nonzeroSpectrum A ↦ rightGenEigenspace lam.1 A)
    (fun lam ↦ multRearrangement A L lam ⟨nu, hnu⟩)
    (fun lam ↦ by
      rw [inf_comm]
      exact (genEigenspaceInterDim_def A L lam.1 nu).symm.trans
        (multRearrangement_apply A L lam ⟨nu, hnu⟩).symm) heq_sup
  exact ⟨hsp.1, fun hall ↦ hsp.2 fun lam hM0 ↦
    (finrank_rightGenEigenspace_eq_algMult lam.1 A).trans (hall lam hM0)⟩

/-- Theorem `\label{prop:M(A,L)complex}`: structural properties of the multiplicity rearrangement
matrix `M = multRearrangement A L` for `L ∈ complexRootLimits A`:
1. For each `λ ∈ nonzeroSpectrum A`, `jcfBlockSizes λ A` partitions into multisets `B_part ν`
   (`ν ∈ nonzeroSpectrum L`) with `(B_part ν).sum = M ⟨λ, hλ⟩ ν`, and the `λ`-row sum of `M`
   equals `algMult λ A`.
2. For each `ν ∈ nonzeroSpectrum L`, the `ν`-column sum of `M` equals `algMult ν L`.
3. Generalized eigenspace inclusion `rightGenEigenspace λ A ≤ ⨆ ..., rightGenEigenspace ν.1 L`
   with equality when `algMult ν.1 L = M ⟨λ, hλ⟩ ν` whenever `M ⟨λ, hλ⟩ ν ≠ 0`.
4. Generalized eigenspace inclusion `rightGenEigenspace ν L ≤ ⨆ ..., rightGenEigenspace λ.1 A`
   with equality when `algMult λ.1 A = M λ ⟨ν, hν⟩` whenever `M λ ⟨ν, hν⟩ ≠ 0`. -/
theorem thm_multRearrangement_complex {n : ℕ} {A L : Matrix (Fin n) (Fin n) ℂ}
    (hL : L ∈ complexRootLimits A) :
    let M := multRearrangement A L
    (∀ (lam : ℂ) (hlam : lam ∈ nonzeroSpectrum A),
      (∃ B_part : nonzeroSpectrum L → Multiset ℕ,
        (∑ ν : nonzeroSpectrum L, B_part ν) = jcfBlockSizes lam A ∧
        ∀ ν : nonzeroSpectrum L, (B_part ν).sum = M ⟨lam, hlam⟩ ν) ∧
      (∑ ν : nonzeroSpectrum L, M ⟨lam, hlam⟩ ν) = algMult lam A) ∧
    (∀ (nu : ℂ) (hnu : nu ∈ nonzeroSpectrum L),
      (∑ lam : nonzeroSpectrum A, M lam ⟨nu, hnu⟩) = algMult nu L) ∧
    (∀ (lam : ℂ) (hlam : lam ∈ nonzeroSpectrum A),
      rightGenEigenspace lam A ≤
        (⨆ (ν : nonzeroSpectrum L) (_ : M ⟨lam, hlam⟩ ν ≠ 0), rightGenEigenspace ν.1 L) ∧
      ((∀ ν : nonzeroSpectrum L, M ⟨lam, hlam⟩ ν ≠ 0 → algMult ν.1 L = M ⟨lam, hlam⟩ ν) →
        rightGenEigenspace lam A =
          ⨆ (ν : nonzeroSpectrum L) (_ : M ⟨lam, hlam⟩ ν ≠ 0), rightGenEigenspace ν.1 L)) ∧
    (∀ (nu : ℂ) (hnu : nu ∈ nonzeroSpectrum L),
      rightGenEigenspace nu L ≤
        (⨆ (lam : nonzeroSpectrum A) (_ : M lam ⟨nu, hnu⟩ ≠ 0), rightGenEigenspace lam.1 A) ∧
      ((∀ lam : nonzeroSpectrum A, M lam ⟨nu, hnu⟩ ≠ 0 → algMult lam.1 A = M lam ⟨nu, hnu⟩) →
        rightGenEigenspace nu L =
          ⨆ (lam : nonzeroSpectrum A) (_ : M lam ⟨nu, hnu⟩ ≠ 0), rightGenEigenspace lam.1 A)) :=
  ⟨multRearrangement_row_partition hL, multRearrangement_col_sum hL,
    multRearrangement_left_span hL, multRearrangement_right_span hL⟩

end MultiplicityRearrangement

end Papers.arxiv_2409_11125
