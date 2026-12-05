module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karl Meerbergen, Zhijun Wang, "The
   shift-and-invert Arnoldi method for singular matrix pencils", arXiv:2411.02895,
   https://arxiv.org/abs/2411.02895. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Papers.arxiv_2411_02895.RegularizationSpectral
public import Papers.arxiv_2411_02895.WeightedArnoldi

/-!
# Equivalence of Semi-Inner-Product Arnoldi on Augmented and Projected Pencils (Section 3)

Formalizes Theorem 3.1 of Meerbergen & Wang
(`arXiv:2411.02895`, Section 3): running the weighted Modified Gram–Schmidt Arnoldi method under
the semi-inner-product weight $M_B = \mathrm{diag}(I_n, 0_p)$ on the augmented shift-and-invert
matrix $S^{(A)}$ starting from $(F_\perp v_1, v_2)$ yields identical projected vectors
$F_\perp^* V_{m+1}^{(A,1)} = V_{m+1}^{(P)}$ and Hessenberg matrix $H_m^{(A)} = H_m^{(P)}$
as standard Euclidean Arnoldi on $S^{(P)}$ starting from $v_1$, provided $F_\perp^* F_\perp = I_q$.

## Main declarations

* `shiftAndInvert_augmented_mulVec_inl`, `shiftAndInvert_augmented_mulVec_of_proj`: action of
  $S^{(A)}$ on vectors whose top block lies in $\mathrm{range}(F_\perp)$.
* `mArnoldiVec_aug_inl_eq`, `mArnoldi_aug_step_eq`: pointwise step correspondence for vectors,
  projection coefficients, residuals, and subdiagonal entries.
* `arnoldi_augmented_projected_equiv_of_steps`, `arnoldi_augmented_projected_equiv`,
  `arnoldi_augmented_projected_decomp_bridge`: **Theorem 3.1** and bridge to
  `Matrix.IsArnoldiDecomp`.
* `range_Fperp_iff_conjTranspose_F_mul_eq_zero`,
  `abstract_arnoldi_factorization_augmented_to_projected`: abstract Arnoldi factorization
  equivalence (`\eqref{eq:arnoldi-proof-PGEP}`–`\eqref{eq:Arn-proof}`).

## Source correspondence

* `main.tex` (`arXiv:2411.02895`, 2026-05-18), Section 3,
  Theorem 3.1 (`\label{th:arnoldi-augmented-projected}`, lines 712--792).

## Formalization Notes

* Erratum 3 (`README.md#formalization-notes`): Theorem 3.1 requires the orthonormal-columns
  hypothesis
  $F_\perp^* F_\perp = I_q$; see `ExamplesAndErrata.lean` for a compiling counterexample when
  $F_\perp^* F_\perp \ne I_q$.
-/

@[expose] public section

namespace Papers.arxiv_2411_02895

open Matrix
open scoped Matrix InnerProductSpace MatrixOrder ComplexOrder

private lemma matrix_eq_fromRows {n p c 𝕜 : Type*} (V : Matrix (n ⊕ p) c 𝕜) :
    V = fromRows (Matrix.of fun (i : n) (j : c) ↦ V (Sum.inl i) j)
      (Matrix.of fun (i : p) (j : c) ↦ V (Sum.inr i) j) := by
  ext i j; rcases i with i | i <;> rfl

section ArnoldiEquivalenceTheorem31

variable {n p q 𝕜 : Type*} [Fintype n] [Fintype p] [Fintype q]
  [DecidableEq n] [DecidableEq p] [DecidableEq q] [RCLike 𝕜]

omit [Fintype p] [DecidableEq n] [DecidableEq p] in
private lemma inner_toLp_mulVec_of_orthonormal {F_perp : Matrix n q 𝕜}
    (hFp_orth : F_perpᴴ * F_perp = 1) (x y : EuclideanSpace 𝕜 q) :
    ⟪WithLp.toLp 2 (F_perp *ᵥ x.ofLp), WithLp.toLp 2 (F_perp *ᵥ y.ofLp)⟫_𝕜 = ⟪x, y⟫_𝕜 := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, ← RCLike.star_def, Matrix.mulVec, dotProduct]
  simp only [star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    ∑ j : q, ∑ k : n, ∑ i : q,
        (F_perp k i * y.ofLp i) * (star (x.ofLp j) * star (F_perp k j))
      = ∑ i : q, ∑ j : q, (∑ k : n, star (F_perp k j) * F_perp k i) *
          (y.ofLp i * star (x.ofLp j)) := by
        calc
          ∑ j : q, ∑ k : n, ∑ i : q,
              (F_perp k i * y.ofLp i) * (star (x.ofLp j) * star (F_perp k j))
            = ∑ j : q, ∑ i : q, ∑ k : n,
                (F_perp k i * y.ofLp i) * (star (x.ofLp j) * star (F_perp k j)) := by
              refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
          _ = ∑ i : q, ∑ j : q, ∑ k : n,
                (F_perp k i * y.ofLp i) * (star (x.ofLp j) * star (F_perp k j)) := Finset.sum_comm
          _ = _ := by
              refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun k _ ↦ by ring
    _ = ∑ i : q, ∑ j : q, (if j = i then (1 : 𝕜) else 0) * (y.ofLp i * star (x.ofLp j)) := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        have hji := congrFun (congrFun hFp_orth j) i
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using
          congrArg (· * (y.ofLp i * star (x.ofLp j))) hji
    _ = ∑ i : q, y.ofLp i * star (x.ofLp i) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_eq_single i] <;> simp +contextual [eq_comm]

omit [Fintype p] [DecidableEq n] [DecidableEq p] in
private lemma norm_toLp_mulVec_of_orthonormal {F_perp : Matrix n q 𝕜}
    (hFp_orth : F_perpᴴ * F_perp = 1) (x : EuclideanSpace 𝕜 q) :
    ‖WithLp.toLp 2 (F_perp *ᵥ x.ofLp)‖ = ‖x‖ := by
  have hinner := inner_toLp_mulVec_of_orthonormal hFp_orth x x
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow,
    ← RCLike.ofReal_pow] at hinner
  have hsq : ‖WithLp.toLp 2 (F_perp *ᵥ x.ofLp)‖ ^ 2 = ‖x‖ ^ 2 := RCLike.ofReal_inj.mp hinner
  nlinarith [norm_nonneg (WithLp.toLp 2 (F_perp *ᵥ x.ofLp)), norm_nonneg x]

private lemma weightedMgs_aug_corresp {F_perp : Matrix n q 𝕜} (hFp_orth : F_perpᴴ * F_perp = 1)
    {j : ℕ} {qA : Fin j → EuclideanSpace 𝕜 (n ⊕ p)} {qP : Fin j → EuclideanSpace 𝕜 q}
    (hq : ∀ s : Fin j, (qA s).ofLp ∘ Sum.inl = F_perp *ᵥ (qP s).ofLp)
    {wA : EuclideanSpace 𝕜 (n ⊕ p)} {wP : EuclideanSpace 𝕜 q}
    (hw : wA.ofLp ∘ Sum.inl = F_perp *ᵥ wP.ofLp) :
    (∀ k : Fin (j + 1), (weightedMgsRes (augArnoldiWeight n p 𝕜) qA wA k).ofLp ∘ Sum.inl =
        F_perp *ᵥ (InnerProductSpace.mgsRes 𝕜 qP wP k).ofLp) ∧
      (∀ i : Fin j,
        weightedMgsCoeff (augArnoldiWeight n p 𝕜) qA wA i = InnerProductSpace.mgsCoeff 𝕜 qP wP i) ∧
      (weightedMgsFinalRes (augArnoldiWeight n p 𝕜) qA wA).ofLp ∘ Sum.inl =
        F_perp *ᵥ (InnerProductSpace.mgsFinalRes 𝕜 qP wP).ofLp := by
  have hcoeff_of : ∀ {k : Fin j},
      (weightedMgsRes (augArnoldiWeight n p 𝕜) qA wA k.castSucc).ofLp ∘ Sum.inl =
        F_perp *ᵥ (InnerProductSpace.mgsRes 𝕜 qP wP k.castSucc).ofLp →
      weightedMgsCoeff (augArnoldiWeight n p 𝕜) qA wA k =
        InnerProductSpace.mgsCoeff 𝕜 qP wP k := fun {k} hk ↦ by
    rw [weightedMgsCoeff_def, InnerProductSpace.mgsCoeff_def, augArnoldiWeight_weightedInner_eq,
      show WithLp.toLp 2 ((qA k).ofLp ∘ Sum.inl) = WithLp.toLp 2 (F_perp *ᵥ (qP k).ofLp)
        from congrArg (WithLp.toLp 2) (hq k),
      show WithLp.toLp 2 ((weightedMgsRes (augArnoldiWeight n p 𝕜) qA wA k.castSucc).ofLp ∘
          Sum.inl) = WithLp.toLp 2 (F_perp *ᵥ (InnerProductSpace.mgsRes 𝕜 qP wP k.castSucc).ofLp)
        from congrArg (WithLp.toLp 2) hk,
      inner_toLp_mulVec_of_orthonormal hFp_orth]
  have hres : ∀ k : Fin (j + 1),
      (weightedMgsRes (augArnoldiWeight n p 𝕜) qA wA k).ofLp ∘ Sum.inl =
        F_perp *ᵥ (InnerProductSpace.mgsRes 𝕜 qP wP k).ofLp := by
    intro k
    induction k using Fin.induction with
    | zero => simpa [weightedMgsRes_zero, InnerProductSpace.mgsRes_zero] using hw
    | succ i ih =>
      rw [weightedMgsRes_succ, InnerProductSpace.mgsRes_succ, hcoeff_of ih]
      ext a
      have ha_ih := congr_fun ih a
      have ha_q := congr_fun (hq i) a
      simp only [Function.comp_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        at ha_ih ha_q ⊢
      rw [ha_ih, ha_q]
      change ((F_perp *ᵥ (InnerProductSpace.mgsRes 𝕜 qP wP i.castSucc).ofLp) -
          (InnerProductSpace.mgsCoeff 𝕜 qP wP i) • (F_perp *ᵥ (qP i).ofLp)) a =
        (F_perp *ᵥ ((InnerProductSpace.mgsRes 𝕜 qP wP i.castSucc).ofLp -
          (InnerProductSpace.mgsCoeff 𝕜 qP wP i) • (qP i).ofLp)) a
      rw [← Matrix.mulVec_smul, ← Matrix.mulVec_sub]
  refine ⟨hres, fun i ↦ hcoeff_of (hres i.castSucc), ?_⟩
  rw [weightedMgsFinalRes_def, InnerProductSpace.mgsFinalRes_def]
  exact hres (Fin.last j)

omit [DecidableEq n] in
private lemma shiftAndInvert_tilde_mul_Fperp (A B : Matrix n n 𝕜) (F_perp G_perp : Matrix n q 𝕜)
    (σ : 𝕜) :
    ((evalPencil (projectedA A F_perp G_perp) (projectedB B F_perp G_perp) σ)⁻¹ *
      G_perpᴴ * B) * F_perp =
      shiftAndInvert (projectedA A F_perp G_perp) (projectedB B F_perp G_perp) σ := by
  rw [shiftAndInvert_def, projectedB_def]; simp only [Matrix.mul_assoc]

/-- Top-block invariance of `shiftAndInvert (augmentedA A F G) (augmentedB B) σ` on vectors of the
form `Sum.elim (F_perp *ᵥ x) z₂` (Section 3, lines 746--754). -/
theorem shiftAndInvert_augmented_mulVec_inl
    (A B : Matrix n n 𝕜) (F G : Matrix n p 𝕜) (G_dag : Matrix p n 𝕜)
    (F_perp G_perp : Matrix n q 𝕜) (eN : p ⊕ q ≃ n) (σ : 𝕜)
    (hGdag : G_dag * G = 1) (hGperp : G_perpᴴ * G = 0) (hFperp : F_perpᴴ * F = 0)
    (hL_unit : IsUnit ((fromRows G_dag G_perpᴴ).reindex eN (.refl n)))
    (hFF_unit : IsUnit (Fᴴ * F))
    (hproj_unit : IsUnit (evalPencil (projectedA A F_perp G_perp) (projectedB B F_perp G_perp) σ))
    (x : q → 𝕜) (z₂ : p → 𝕜) :
    (shiftAndInvert (augmentedA A F G) (augmentedB B) σ *ᵥ
        Sum.elim (F_perp *ᵥ x) z₂) ∘ Sum.inl =
      F_perp *ᵥ
        (shiftAndInvert (projectedA A F_perp G_perp) (projectedB B F_perp G_perp) σ *ᵥ x) := by
  rw [shiftAndInvert_augmented_eq A B F G G_dag F_perp G_perp eN σ hGdag hGperp hFperp
    hL_unit hFF_unit hproj_unit]
  ext i
  simp only [Function.comp_apply, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, add_zero,
    Sum.elim_inl]
  have hsub : (Sum.elim (F_perp *ᵥ x) z₂) ∘ Sum.inl = F_perp *ᵥ x := rfl
  rw [hsub, Matrix.mulVec_mulVec, Matrix.mul_assoc F_perp, shiftAndInvert_tilde_mul_Fperp,
    ← Matrix.mulVec_mulVec]

/-- Top-block action of `shiftAndInvert AGEP` when $F_\perp F_\perp^* z_1 = z_1$. -/
theorem shiftAndInvert_augmented_mulVec_of_proj
    (A B : Matrix n n 𝕜) (F G : Matrix n p 𝕜) (G_dag : Matrix p n 𝕜)
    (F_perp G_perp : Matrix n q 𝕜) (eN : p ⊕ q ≃ n) (σ : 𝕜)
    (hGdag : G_dag * G = 1) (hGperp : G_perpᴴ * G = 0) (hFperp : F_perpᴴ * F = 0)
    (hL_unit : IsUnit ((fromRows G_dag G_perpᴴ).reindex eN (.refl n)))
    (hFF_unit : IsUnit (Fᴴ * F))
    (hproj_unit : IsUnit (evalPencil (projectedA A F_perp G_perp) (projectedB B F_perp G_perp) σ))
    {z : n ⊕ p → 𝕜} (hz : F_perp *ᵥ (F_perpᴴ *ᵥ (z ∘ Sum.inl)) = z ∘ Sum.inl) :
    (shiftAndInvert (augmentedA A F G) (augmentedB B) σ *ᵥ z) ∘ Sum.inl =
      F_perp *ᵥ (shiftAndInvert (projectedA A F_perp G_perp) (projectedB B F_perp G_perp) σ *ᵥ
        (F_perpᴴ *ᵥ (z ∘ Sum.inl))) := by
  have hz_eq : z = Sum.elim (F_perp *ᵥ (F_perpᴴ *ᵥ (z ∘ Sum.inl))) (z ∘ Sum.inr) := by
    ext i; rcases i with i | i <;> [exact (congr_fun hz i).symm; rfl]
  conv_lhs => rw [hz_eq]
  exact shiftAndInvert_augmented_mulVec_inl A B F G G_dag F_perp G_perp eN σ hGdag hGperp
    hFperp hL_unit hFF_unit hproj_unit (F_perpᴴ *ᵥ (z ∘ Sum.inl)) (z ∘ Sum.inr)

private lemma mArnoldi_aug_step_lin
    {A B : Matrix n n 𝕜} {F G : Matrix n p 𝕜} {G_dag : Matrix p n 𝕜}
    {F_perp G_perp : Matrix n q 𝕜} {eN : p ⊕ q ≃ n} {σ : 𝕜}
    (hGdag : G_dag * G = 1) (hGperp : G_perpᴴ * G = 0) (hFperp : F_perpᴴ * F = 0)
    (hL_unit : IsUnit ((fromRows G_dag G_perpᴴ).reindex eN (.refl n)))
    (hFF_unit : IsUnit (Fᴴ * F))
    (hproj_unit : IsUnit (evalPencil (projectedA A F_perp G_perp) (projectedB B F_perp G_perp) σ))
    {v₁ : EuclideanSpace 𝕜 q} {v₂ : p → 𝕜} {r : ℕ}
    (hq_r : (mArnoldiVec (augArnoldiWeight n p 𝕜)
        (shiftAndInvert (augmentedA A F G) (augmentedB B) σ)
        (WithLp.toLp 2 (Sum.elim (F_perp *ᵥ v₁.ofLp) v₂)) r).ofLp ∘ Sum.inl =
      F_perp *ᵥ (arnoldiVec
        (shiftAndInvert (projectedA A F_perp G_perp) (projectedB B F_perp G_perp) σ) v₁ r).ofLp) :
    ((shiftAndInvert (augmentedA A F G) (augmentedB B) σ).toEuclideanLin
        (mArnoldiVec (augArnoldiWeight n p 𝕜)
          (shiftAndInvert (augmentedA A F G) (augmentedB B) σ)
          (WithLp.toLp 2 (Sum.elim (F_perp *ᵥ v₁.ofLp) v₂)) r)).ofLp ∘ Sum.inl =
      F_perp *ᵥ ((shiftAndInvert (projectedA A F_perp G_perp)
        (projectedB B F_perp G_perp) σ).toEuclideanLin (arnoldiVec
          (shiftAndInvert (projectedA A F_perp G_perp)
            (projectedB B F_perp G_perp) σ) v₁ r)).ofLp := by
  let S_A := shiftAndInvert (augmentedA A F G) (augmentedB B) σ
  let S_P := shiftAndInvert (projectedA A F_perp G_perp) (projectedB B F_perp G_perp) σ
  let v₁_aug : EuclideanSpace 𝕜 (n ⊕ p) := WithLp.toLp 2 (Sum.elim (F_perp *ᵥ v₁.ofLp) v₂)
  have hsplit : (mArnoldiVec (augArnoldiWeight n p 𝕜) S_A v₁_aug r).ofLp =
      Sum.elim (F_perp *ᵥ (arnoldiVec S_P v₁ r).ofLp)
        ((mArnoldiVec (augArnoldiWeight n p 𝕜) S_A v₁_aug r).ofLp ∘ Sum.inr) := by
    ext k; rcases k with k | k <;> [exact congr_fun hq_r k; rfl]
  change (S_A *ᵥ (mArnoldiVec (augArnoldiWeight n p 𝕜) S_A v₁_aug r).ofLp) ∘ Sum.inl =
    F_perp *ᵥ (S_P *ᵥ (arnoldiVec S_P v₁ r).ofLp)
  rw [hsplit]
  exact shiftAndInvert_augmented_mulVec_inl A B F G G_dag F_perp G_perp eN σ
    hGdag hGperp hFperp hL_unit hFF_unit hproj_unit _ _

/-- Stepwise Arnoldi vector correspondence for **Theorem 3.1**: under $F_\perp^* F_\perp = I_q$,
$q_r^{(A,1)} = F_\perp q_r^{(P)}$ for every $r \in \mathbb{N}$. -/
theorem mArnoldiVec_aug_inl_eq
    (A B : Matrix n n 𝕜) (F G : Matrix n p 𝕜) (G_dag : Matrix p n 𝕜)
    (F_perp G_perp : Matrix n q 𝕜) (eN : p ⊕ q ≃ n) (σ : 𝕜)
    (hGdag : G_dag * G = 1) (hGperp : G_perpᴴ * G = 0) (hFperp : F_perpᴴ * F = 0)
    (hL_unit : IsUnit ((fromRows G_dag G_perpᴴ).reindex eN (.refl n)))
    (hFF_unit : IsUnit (Fᴴ * F))
    (hproj_unit : IsUnit (evalPencil (projectedA A F_perp G_perp) (projectedB B F_perp G_perp) σ))
    (hFp_orth : F_perpᴴ * F_perp = 1) (v₁ : EuclideanSpace 𝕜 q) (v₂ : p → 𝕜) :
    ∀ r : ℕ,
      (mArnoldiVec (augArnoldiWeight n p 𝕜)
          (shiftAndInvert (augmentedA A F G) (augmentedB B) σ)
          (WithLp.toLp 2 (Sum.elim (F_perp *ᵥ v₁.ofLp) v₂)) r).ofLp ∘ Sum.inl =
        F_perp *ᵥ (arnoldiVec
          (shiftAndInvert (projectedA A F_perp G_perp)
            (projectedB B F_perp G_perp) σ) v₁ r).ofLp := by
  let S_A := shiftAndInvert (augmentedA A F G) (augmentedB B) σ
  let S_P := shiftAndInvert (projectedA A F_perp G_perp) (projectedB B F_perp G_perp) σ
  let v₁_aug : EuclideanSpace 𝕜 (n ⊕ p) := WithLp.toLp 2 (Sum.elim (F_perp *ᵥ v₁.ofLp) v₂)
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    rcases r with _ | r
    · have hnorm : (augArnoldiWeight n p 𝕜).energyNorm v₁_aug = ‖v₁‖ := by
        rw [augArnoldiWeight_energyNorm_eq]
        simpa [v₁_aug] using norm_toLp_mulVec_of_orthonormal hFp_orth v₁
      rw [mArnoldiVec_zero, arnoldiVec_zero, hnorm]
      ext i; simp [Matrix.mulVec_smul]
    · have hq : ∀ s : Fin (r + 1),
          (mArnoldiVec (augArnoldiWeight n p 𝕜) S_A v₁_aug s).ofLp ∘ Sum.inl =
            F_perp *ᵥ (arnoldiVec S_P v₁ s).ofLp := fun s ↦ ih s.1 s.isLt
      have hw := mArnoldi_aug_step_lin hGdag hGperp hFperp hL_unit hFF_unit hproj_unit
        (ih r (Nat.lt_succ_self r))
      have hres_inl : (mArnoldiRes (augArnoldiWeight n p 𝕜) S_A v₁_aug r).ofLp ∘ Sum.inl =
          F_perp *ᵥ (arnoldiRes S_P v₁ r).ofLp := by
        rw [mArnoldiRes_def, arnoldiRes_def]
        exact (weightedMgs_aug_corresp hFp_orth hq hw).2.2
      have hsub : mArnoldiSubdiag (augArnoldiWeight n p 𝕜) S_A v₁_aug r =
          arnoldiSubdiag S_P v₁ r := by
        rw [mArnoldiSubdiag_def, augArnoldiWeight_energyNorm_eq,
          show WithLp.toLp 2 ((mArnoldiRes (augArnoldiWeight n p 𝕜) S_A v₁_aug r).ofLp ∘ Sum.inl) =
              WithLp.toLp 2 (F_perp *ᵥ (arnoldiRes S_P v₁ r).ofLp)
            from congrArg (WithLp.toLp 2) hres_inl,
          norm_toLp_mulVec_of_orthonormal hFp_orth, arnoldiSubdiag_def]
      rw [mArnoldiVec_succ, arnoldiVec_succ, hsub]
      ext i
      have hi := congr_fun hres_inl i
      simp only [Function.comp_apply] at hi
      rw [show (((arnoldiSubdiag S_P v₁ r : 𝕜)⁻¹ •
          mArnoldiRes (augArnoldiWeight n p 𝕜) S_A v₁_aug r).ofLp ∘ Sum.inl) i =
          (arnoldiSubdiag S_P v₁ r : 𝕜)⁻¹ *
            (mArnoldiRes (augArnoldiWeight n p 𝕜) S_A v₁_aug r).ofLp (Sum.inl i) from rfl,
        hi, show (((arnoldiSubdiag S_P v₁ r : 𝕜)⁻¹ • arnoldiRes S_P v₁ r).ofLp) =
          (arnoldiSubdiag S_P v₁ r : 𝕜)⁻¹ • (arnoldiRes S_P v₁ r).ofLp from rfl,
        Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]

/-- Stepwise MGS column coefficient, residual, and subdiagonal equalities for **Theorem 3.1**. -/
theorem mArnoldi_aug_step_eq
    (A B : Matrix n n 𝕜) (F G : Matrix n p 𝕜) (G_dag : Matrix p n 𝕜)
    (F_perp G_perp : Matrix n q 𝕜) (eN : p ⊕ q ≃ n) (σ : 𝕜)
    (hGdag : G_dag * G = 1) (hGperp : G_perpᴴ * G = 0) (hFperp : F_perpᴴ * F = 0)
    (hL_unit : IsUnit ((fromRows G_dag G_perpᴴ).reindex eN (.refl n)))
    (hFF_unit : IsUnit (Fᴴ * F))
    (hproj_unit : IsUnit (evalPencil (projectedA A F_perp G_perp) (projectedB B F_perp G_perp) σ))
    (hFp_orth : F_perpᴴ * F_perp = 1) (v₁ : EuclideanSpace 𝕜 q) (v₂ : p → 𝕜) (r : ℕ) :
    let S_A := shiftAndInvert (augmentedA A F G) (augmentedB B) σ
    let S_P := shiftAndInvert (projectedA A F_perp G_perp) (projectedB B F_perp G_perp) σ
    let v₁_aug : EuclideanSpace 𝕜 (n ⊕ p) := WithLp.toLp 2 (Sum.elim (F_perp *ᵥ v₁.ofLp) v₂)
    mArnoldiColCoeff (augArnoldiWeight n p 𝕜) S_A v₁_aug r = arnoldiColCoeff S_P v₁ r ∧
      (mArnoldiRes (augArnoldiWeight n p 𝕜) S_A v₁_aug r).ofLp ∘ Sum.inl =
        F_perp *ᵥ (arnoldiRes S_P v₁ r).ofLp ∧
      mArnoldiSubdiag (augArnoldiWeight n p 𝕜) S_A v₁_aug r = arnoldiSubdiag S_P v₁ r := by
  have hvec := mArnoldiVec_aug_inl_eq A B F G G_dag F_perp G_perp eN σ
    hGdag hGperp hFperp hL_unit hFF_unit hproj_unit hFp_orth v₁ v₂
  have hw := mArnoldi_aug_step_lin hGdag hGperp hFperp hL_unit hFF_unit hproj_unit (hvec r)
  have hcor := weightedMgs_aug_corresp hFp_orth (fun s : Fin (r + 1) ↦ hvec s) hw
  have hcoeff : mArnoldiColCoeff (augArnoldiWeight n p 𝕜)
      (shiftAndInvert (augmentedA A F G) (augmentedB B) σ)
      (WithLp.toLp 2 (Sum.elim (F_perp *ᵥ v₁.ofLp) v₂)) r =
      arnoldiColCoeff (shiftAndInvert (projectedA A F_perp G_perp) (projectedB B F_perp G_perp) σ)
        v₁ r := by
    ext s; rw [mArnoldiColCoeff_apply, arnoldiColCoeff_apply]; exact hcor.2.1 s
  have hres : (mArnoldiRes (augArnoldiWeight n p 𝕜)
      (shiftAndInvert (augmentedA A F G) (augmentedB B) σ)
      (WithLp.toLp 2 (Sum.elim (F_perp *ᵥ v₁.ofLp) v₂)) r).ofLp ∘ Sum.inl =
      F_perp *ᵥ (arnoldiRes
        (shiftAndInvert (projectedA A F_perp G_perp)
          (projectedB B F_perp G_perp) σ) v₁ r).ofLp := by
    rw [mArnoldiRes_def, arnoldiRes_def]; exact hcor.2.2
  refine ⟨hcoeff, hres, ?_⟩
  rw [mArnoldiSubdiag_def, augArnoldiWeight_energyNorm_eq,
    show WithLp.toLp 2 ((mArnoldiRes (augArnoldiWeight n p 𝕜)
        (shiftAndInvert (augmentedA A F G) (augmentedB B) σ)
        (WithLp.toLp 2 (Sum.elim (F_perp *ᵥ v₁.ofLp) v₂)) r).ofLp ∘ Sum.inl) =
        WithLp.toLp 2 (F_perp *ᵥ (arnoldiRes
          (shiftAndInvert (projectedA A F_perp G_perp) (projectedB B F_perp G_perp) σ) v₁ r).ofLp)
      from congrArg (WithLp.toLp 2) hres,
    norm_toLp_mulVec_of_orthonormal hFp_orth, arnoldiSubdiag_def]

/-- **Theorem 3.1**: under $F_\perp^* F_\perp = I_q$,
$m$ iterations of `augArnoldiWeight`-MGS Arnoldi on $S^{(A)}$ starting from $(F_\perp v_1, v_2)$
yield $V_{m+1}^{(A,1)} = F_\perp V_{m+1}^{(P)}$, $F_\perp^* V_{m+1}^{(A,1)} = V_{m+1}^{(P)}$,
$[F_\perp^*, 0] V_{m+1}^{(A)} = V_{m+1}^{(P)}$, and $H_m^{(A)} = H_m^{(P)}$ (also stated for
general column count `k`). -/
theorem arnoldi_augmented_projected_equiv_of_steps
    (A B : Matrix n n 𝕜) (F G : Matrix n p 𝕜) (G_dag : Matrix p n 𝕜)
    (F_perp G_perp : Matrix n q 𝕜) (eN : p ⊕ q ≃ n) (σ : 𝕜)
    (hGdag : G_dag * G = 1) (hGperp : G_perpᴴ * G = 0) (hFperp : F_perpᴴ * F = 0)
    (hL_unit : IsUnit ((fromRows G_dag G_perpᴴ).reindex eN (.refl n)))
    (hFF_unit : IsUnit (Fᴴ * F))
    (hproj_unit : IsUnit (evalPencil (projectedA A F_perp G_perp) (projectedB B F_perp G_perp) σ))
    (hFp_orth : F_perpᴴ * F_perp = 1) (v₁ : EuclideanSpace 𝕜 q) (v₂ : p → 𝕜) (k : ℕ) :
    let S_A := shiftAndInvert (augmentedA A F G) (augmentedB B) σ
    let S_P := shiftAndInvert (projectedA A F_perp G_perp) (projectedB B F_perp G_perp) σ
    let v₁_aug : EuclideanSpace 𝕜 (n ⊕ p) := WithLp.toLp 2 (Sum.elim (F_perp *ᵥ v₁.ofLp) v₂)
    let V_A := mArnoldiQ (augArnoldiWeight n p 𝕜) S_A v₁_aug k
    let V_P := arnoldiQ S_P v₁ k
    Matrix.of (fun (i : n) (j : Fin k) ↦ V_A (Sum.inl i) j) = F_perp * V_P ∧
      F_perpᴴ * Matrix.of (fun (i : n) (j : Fin k) ↦ V_A (Sum.inl i) j) = V_P ∧
      fromCols F_perpᴴ (0 : Matrix q p 𝕜) * V_A = V_P ∧
      mArnoldiH (augArnoldiWeight n p 𝕜) S_A v₁_aug k = arnoldiH S_P v₁ k := by
  have hvec := mArnoldiVec_aug_inl_eq A B F G G_dag F_perp G_perp eN σ
    hGdag hGperp hFperp hL_unit hFF_unit hproj_unit hFp_orth v₁ v₂
  have hstep := fun r ↦ mArnoldi_aug_step_eq A B F G G_dag F_perp G_perp eN σ
    hGdag hGperp hFperp hL_unit hFF_unit hproj_unit hFp_orth v₁ v₂ r
  have htop : Matrix.of (fun (i : n) (j : Fin k) ↦ mArnoldiQ (augArnoldiWeight n p 𝕜)
      (shiftAndInvert (augmentedA A F G) (augmentedB B) σ)
      (WithLp.toLp 2 (Sum.elim (F_perp *ᵥ v₁.ofLp) v₂)) k (Sum.inl i) j) =
      F_perp * arnoldiQ
        (shiftAndInvert (projectedA A F_perp G_perp) (projectedB B F_perp G_perp) σ) v₁ k := by
    ext i j
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, mArnoldiQ_apply, arnoldiQ_apply] using
      congr_fun (hvec j) i
  have hproj : F_perpᴴ * Matrix.of (fun (i : n) (j : Fin k) ↦ mArnoldiQ (augArnoldiWeight n p 𝕜)
      (shiftAndInvert (augmentedA A F G) (augmentedB B) σ)
      (WithLp.toLp 2 (Sum.elim (F_perp *ᵥ v₁.ofLp) v₂)) k (Sum.inl i) j) =
      arnoldiQ (shiftAndInvert (projectedA A F_perp G_perp) (projectedB B F_perp G_perp) σ)
        v₁ k := by
    rw [htop, ← Matrix.mul_assoc, hFp_orth, Matrix.one_mul]
  have hfull : fromCols F_perpᴴ (0 : Matrix q p 𝕜) * mArnoldiQ (augArnoldiWeight n p 𝕜)
      (shiftAndInvert (augmentedA A F G) (augmentedB B) σ)
      (WithLp.toLp 2 (Sum.elim (F_perp *ᵥ v₁.ofLp) v₂)) k =
      arnoldiQ (shiftAndInvert (projectedA A F_perp G_perp) (projectedB B F_perp G_perp) σ)
        v₁ k := by
    rw [← hproj]; ext i j; simp [Matrix.mul_apply, Fintype.sum_sum_type]
  have hH : mArnoldiH (augArnoldiWeight n p 𝕜)
      (shiftAndInvert (augmentedA A F G) (augmentedB B) σ)
      (WithLp.toLp 2 (Sum.elim (F_perp *ᵥ v₁.ofLp) v₂)) k =
      arnoldiH (shiftAndInvert (projectedA A F_perp G_perp) (projectedB B F_perp G_perp) σ)
        v₁ k := by
    ext s c
    rw [mArnoldiH_apply, arnoldiH_apply]
    split_ifs
    · exact congr_fun (hstep c).1 _
    · rw [(hstep c).2.2]
    · rfl
  exact ⟨htop, hproj, hfull, hH⟩

/-- **Theorem 3.1** for `V_{m+1}` and `H_m` under
Section 2's standing hypotheses (`[F, F_perp]` and `[G, G_perp]` square and full rank,
`F_dag * F = G_dag * G = 1`, `F_perpᴴ * F = 0`, `G_perpᴴ * G = 0`), shift invertibility of `PGEP`,
and column orthonormality `F_perpᴴ * F_perp = 1` (see Erratum 3). -/
theorem arnoldi_augmented_projected_equiv
    (A B : Matrix n n 𝕜) (F G : Matrix n p 𝕜) (F_dag G_dag : Matrix p n 𝕜)
    (F_perp G_perp : Matrix n q 𝕜) (σ : 𝕜)
    (hdim : Fintype.card n = Fintype.card p + Fintype.card q)
    (hF_full : (fromCols F F_perp).rank = Fintype.card n)
    (hG_full : (fromCols G G_perp).rank = Fintype.card n)
    (hFdag : F_dag * F = 1) (hGdag : G_dag * G = 1)
    (hFperp : F_perpᴴ * F = 0) (hGperp : G_perpᴴ * G = 0)
    (hproj_unit : IsUnit (evalPencil (projectedA A F_perp G_perp) (projectedB B F_perp G_perp) σ))
    (hFp_orth : F_perpᴴ * F_perp = 1) (v₁ : EuclideanSpace 𝕜 q) (v₂ : p → 𝕜) (m : ℕ) :
    let S_A := shiftAndInvert (augmentedA A F G) (augmentedB B) σ
    let S_P := shiftAndInvert (projectedA A F_perp G_perp) (projectedB B F_perp G_perp) σ
    let v₁_aug : EuclideanSpace 𝕜 (n ⊕ p) := WithLp.toLp 2 (Sum.elim (F_perp *ᵥ v₁.ofLp) v₂)
    let V_A := mArnoldiQ (augArnoldiWeight n p 𝕜) S_A v₁_aug (m + 1)
    let V_P := arnoldiQ S_P v₁ (m + 1)
    Matrix.of (fun (i : n) (j : Fin (m + 1)) ↦ V_A (Sum.inl i) j) = F_perp * V_P ∧
      F_perpᴴ * Matrix.of (fun (i : n) (j : Fin (m + 1)) ↦ V_A (Sum.inl i) j) = V_P ∧
      fromCols F_perpᴴ (0 : Matrix q p 𝕜) * V_A = V_P ∧
      mArnoldiH (augArnoldiWeight n p 𝕜) S_A v₁_aug m = arnoldiH S_P v₁ m := by
  let eN : p ⊕ q ≃ n := Fintype.equivOfCardEq (by simp [hdim])
  obtain ⟨hFF_unit, _, _, _, _, _, hL_unit, _⟩ :=
    rclike_automatic_units hdim hF_full hG_full hFdag hGdag hFperp hGperp eN
  have hQ := arnoldi_augmented_projected_equiv_of_steps A B F G G_dag F_perp G_perp eN σ
    hGdag hGperp hFperp hL_unit hFF_unit hproj_unit hFp_orth v₁ v₂ (m + 1)
  have hH := arnoldi_augmented_projected_equiv_of_steps A B F G G_dag F_perp G_perp eN σ
    hGdag hGperp hFperp hL_unit hFF_unit hproj_unit hFp_orth v₁ v₂ m
  exact ⟨hQ.1, hQ.2.1, hQ.2.2.1, hH.2.2.2⟩

/-- Non-breakdown bridge to `Matrix.IsArnoldiDecomp`, `Matrix.IsWeightedOrthonormalCols`, and
weighted Galerkin compression $V_m^{(A)*} M_B S^{(A)} V_m^{(A)} = V_m^{(P)*} S^{(P)} V_m^{(P)}$
under Section 2's standing hypotheses. -/
theorem arnoldi_augmented_projected_decomp_bridge
    (A B : Matrix n n 𝕜) (F G : Matrix n p 𝕜) (F_dag G_dag : Matrix p n 𝕜)
    (F_perp G_perp : Matrix n q 𝕜) (σ : 𝕜)
    (hdim : Fintype.card n = Fintype.card p + Fintype.card q)
    (hF_full : (fromCols F F_perp).rank = Fintype.card n)
    (hG_full : (fromCols G G_perp).rank = Fintype.card n)
    (hFdag : F_dag * F = 1) (hGdag : G_dag * G = 1)
    (hFperp : F_perpᴴ * F = 0) (hGperp : G_perpᴴ * G = 0)
    (hproj_unit : IsUnit (evalPencil (projectedA A F_perp G_perp) (projectedB B F_perp G_perp) σ))
    (hFp_orth : F_perpᴴ * F_perp = 1)
    {v₁ : EuclideanSpace 𝕜 q} (v₂ : p → 𝕜) {m : ℕ} (hm : 1 ≤ m)
    (hkrylov : Module.finrank 𝕜 (Module.End.krylovSubspace
      (shiftAndInvert (projectedA A F_perp G_perp) (projectedB B F_perp G_perp) σ).toEuclideanLin
      v₁ m) = m) :
    let S_A := shiftAndInvert (augmentedA A F G) (augmentedB B) σ
    let S_P := shiftAndInvert (projectedA A F_perp G_perp) (projectedB B F_perp G_perp) σ
    let v₁_aug : EuclideanSpace 𝕜 (n ⊕ p) := WithLp.toLp 2 (Sum.elim (F_perp *ᵥ v₁.ofLp) v₂)
    let V_A := mArnoldiQ (augArnoldiWeight n p 𝕜) S_A v₁_aug m
    let V_P := arnoldiQ S_P v₁ m
    S_P.IsArnoldiDecomp V_P (arnoldiH S_P v₁ m) (arnoldiSubdiag S_P v₁ (m - 1) : 𝕜)
        (arnoldiVec S_P v₁ m) ∧
      (augArnoldiWeight n p 𝕜).IsWeightedOrthonormalCols V_A ∧
      V_Aᴴ * augArnoldiWeight n p 𝕜 * S_A * V_A = V_Pᴴ * S_P * V_P := by
  dsimp only
  let eN : p ⊕ q ≃ n := Fintype.equivOfCardEq (by simp [hdim])
  obtain ⟨hFF_unit, _, _, _, _, _, hL_unit, _⟩ :=
    rclike_automatic_units hdim hF_full hG_full hFdag hGdag hFperp hGperp eN
  set S_A := shiftAndInvert (augmentedA A F G) (augmentedB B) σ
  set S_P := shiftAndInvert (projectedA A F_perp G_perp) (projectedB B F_perp G_perp) σ
  set v₁_aug : EuclideanSpace 𝕜 (n ⊕ p) := WithLp.toLp 2 (Sum.elim (F_perp *ᵥ v₁.ofLp) v₂)
  obtain ⟨hv₁, hsubP⟩ := (finrank_krylovSubspace_eq_iff_arnoldiSubdiag_ne_zero hm).mp hkrylov
  have hv_aug : (augArnoldiWeight n p 𝕜).energyNorm v₁_aug ≠ 0 := by
    rw [augArnoldiWeight_energyNorm_eq]
    have hnorm : ‖WithLp.toLp 2 (v₁_aug.ofLp ∘ Sum.inl)‖ = ‖v₁‖ :=
      norm_toLp_mulVec_of_orthonormal hFp_orth v₁
    rw [hnorm, norm_ne_zero_iff]; exact hv₁
  have hnb_aug : ∀ r : ℕ, r + 1 < m →
      mArnoldiSubdiag (augArnoldiWeight n p 𝕜) S_A v₁_aug r ≠ 0 := fun r hr ↦ by
    rw [(mArnoldi_aug_step_eq A B F G G_dag F_perp G_perp eN σ hGdag hGperp hFperp
      hL_unit hFF_unit hproj_unit hFp_orth v₁ v₂ r).2.2]
    exact hsubP r hr
  refine ⟨isArnoldiDecomp_arnoldi hm hkrylov,
    isWeightedOrthonormalCols_mArnoldiQ (augArnoldiWeight_posSemidef n p 𝕜) S_A hv_aug hnb_aug, ?_⟩
  rw [conjTranspose_mul_mul_mArnoldiQ (augArnoldiWeight_posSemidef n p 𝕜) S_A hv_aug hnb_aug,
    (arnoldi_augmented_projected_equiv_of_steps A B F G G_dag F_perp G_perp eN σ hGdag hGperp
      hFperp hL_unit hFF_unit hproj_unit hFp_orth v₁ v₂ m).2.2.2,
    conjTranspose_arnoldiQ_mul_mul hm hkrylov]

/-- Equivalence between `[F; 0]ᴴ * V = 0` and `diag(F_perp * F_perpᴴ, I_p) * V = V` under
nondegeneracy and `F_perpᴴ * F_perp = 1` (lines 740--746, 868--880). -/
theorem range_Fperp_iff_conjTranspose_F_mul_eq_zero {c : Type*}
    {F : Matrix n p 𝕜} {F_perp : Matrix n q 𝕜} (eN : p ⊕ q ≃ n)
    (hFperp : F_perpᴴ * F = 0) (hR_unit : IsUnit ((fromCols F F_perp).reindex (.refl n) eN))
    (hFF_unit : IsUnit (Fᴴ * F)) (hFp_orth : F_perpᴴ * F_perp = 1)
    (V : Matrix (n ⊕ p) c 𝕜) :
    (fromRows F (0 : Matrix p p 𝕜))ᴴ * V = 0 ↔
      fromBlocks (F_perp * F_perpᴴ) 0 0 (1 : Matrix p p 𝕜) * V = V := by
  have hFFp : Fᴴ * F_perp = 0 := by
    calc Fᴴ * F_perp = (F_perpᴴ * F)ᴴ := by simp [Matrix.conjTranspose_mul]
      _ = 0 := by rw [hFperp]; simp
  set V₁ : Matrix n c 𝕜 := Matrix.of fun i j ↦ V (Sum.inl i) j
  set V₂ : Matrix p c 𝕜 := Matrix.of fun i j ↦ V (Sum.inr i) j
  have hV : V = fromRows V₁ V₂ := matrix_eq_fromRows V
  have hLHS : (fromRows F (0 : Matrix p p 𝕜))ᴴ * V = Fᴴ * V₁ := by
    conv_lhs => rw [hV]
    rw [conjTranspose_fromRows_eq_fromCols_conjTranspose, conjTranspose_zero,
      fromCols_mul_fromRows, Matrix.zero_mul, add_zero]
  have hRHS : fromBlocks (F_perp * F_perpᴴ) 0 0 (1 : Matrix p p 𝕜) * V =
      fromRows ((F_perp * F_perpᴴ) * V₁) V₂ := by
    conv_lhs => rw [hV]
    rw [fromBlocks_mul_fromRows, Matrix.zero_mul, add_zero, Matrix.zero_mul, zero_add,
      Matrix.one_mul]
  rw [hLHS, hRHS]
  constructor
  · intro hFV
    have hV1 : (F_perp * F_perpᴴ) * V₁ = V₁ := by
      ext i j
      let Rsq := (fromCols F F_perp).reindex (.refl n) eN
      let colj : n → 𝕜 := fun k ↦ V₁ k j
      let w : n → 𝕜 := Rsq⁻¹ *ᵥ colj
      have hw : Rsq *ᵥ w = colj := by
        change Rsq *ᵥ (Rsq⁻¹ *ᵥ colj) = colj
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
          ((Matrix.isUnit_iff_isUnit_det _).mp hR_unit), Matrix.one_mulVec]
      let w₁ : p → 𝕜 := fun a ↦ w (eN (Sum.inl a))
      let w₂ : q → 𝕜 := fun b ↦ w (eN (Sum.inr b))
      have hsplit : colj = F *ᵥ w₁ + F_perp *ᵥ w₂ := by
        rw [← hw]; ext k
        simp only [Rsq, Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
          Equiv.refl_symm, Pi.add_apply]
        rw [← Equiv.sum_comp eN, Fintype.sum_sum_type]; simp [w₁, w₂]
      have hcol0 : Fᴴ *ᵥ colj = 0 := funext fun a ↦ by
        simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, colj] using
          congr_fun (congr_fun hFV a) j
      have hw1 : w₁ = 0 := by
        have hm := congr_arg Fᴴ.mulVec hsplit
        rw [hcol0, Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hFFp,
          Matrix.zero_mulVec, add_zero] at hm
        have hi := congr_arg ((Fᴴ * F)⁻¹).mulVec hm.symm
        rwa [Matrix.mulVec_zero, Matrix.mulVec_mulVec,
          Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hFF_unit),
          Matrix.one_mulVec] at hi
      have hFp_col : colj = F_perp *ᵥ w₂ := by rw [hsplit, hw1, Matrix.mulVec_zero, zero_add]
      have hw2 : w₂ = F_perpᴴ *ᵥ colj := by
        rw [hFp_col, Matrix.mulVec_mulVec, hFp_orth, Matrix.one_mulVec]
      have hproj : (F_perp * F_perpᴴ) *ᵥ colj = colj := by
        rw [← Matrix.mulVec_mulVec, ← hw2, ← hFp_col]
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, colj, Matrix.mul_assoc] using
        congr_fun hproj i
    rw [hV1, ← hV]
  · intro hblk
    have hV1 : (F_perp * F_perpᴴ) * V₁ = V₁ := by
      ext i j
      simpa [V₁, fromRows_apply_inl] using congr_fun (congr_fun hblk (Sum.inl i)) j
    rw [← hV1, ← Matrix.mul_assoc, ← Matrix.mul_assoc Fᴴ F_perp, hFFp, Matrix.zero_mul,
      Matrix.zero_mul]

/-- Abstract Arnoldi factorization equivalence
(`\eqref{eq:arnoldi-proof-PGEP}`–`\eqref{eq:Arn-proof}`, lines 757--791). -/
theorem abstract_arnoldi_factorization_augmented_to_projected
    (A B : Matrix n n 𝕜) (F G : Matrix n p 𝕜) (G_dag : Matrix p n 𝕜)
    (F_perp G_perp : Matrix n q 𝕜) (eN : p ⊕ q ≃ n) (σ : 𝕜)
    (hGdag : G_dag * G = 1) (hGperp : G_perpᴴ * G = 0) (hFperp : F_perpᴴ * F = 0)
    (hL_unit : IsUnit ((fromRows G_dag G_perpᴴ).reindex eN (.refl n)))
    (hFF_unit : IsUnit (Fᴴ * F))
    (hproj_unit : IsUnit (evalPencil (projectedA A F_perp G_perp) (projectedB B F_perp G_perp) σ))
    (hFp_orth : F_perpᴴ * F_perp = 1)
    {m : ℕ} (V_m : Matrix (n ⊕ p) (Fin m) 𝕜) (H_m : Matrix (Fin m) (Fin m) 𝕜)
    (r_m : n ⊕ p → 𝕜)
    (hsub : fromBlocks (F_perp * F_perpᴴ) 0 0 (1 : Matrix p p 𝕜) * V_m = V_m)
    (harn : shiftAndInvert (augmentedA A F G) (augmentedB B) σ * V_m =
      V_m * H_m + Matrix.of fun i (c : Fin m) ↦ if (c : ℕ) + 1 = m then r_m i else 0) :
    let S_A := shiftAndInvert (augmentedA A F G) (augmentedB B) σ
    let S_P := shiftAndInvert (projectedA A F_perp G_perp) (projectedB B F_perp G_perp) σ
    let V₁ : Matrix n (Fin m) 𝕜 := Matrix.of fun i j ↦ V_m (Sum.inl i) j
    let V_P : Matrix q (Fin m) 𝕜 := F_perpᴴ * V₁
    let r_P : q → 𝕜 := F_perpᴴ *ᵥ (r_m ∘ Sum.inl)
    (S_P * V_P = V_P * H_m + Matrix.of fun i (c : Fin m) ↦ if (c : ℕ) + 1 = m then r_P i else 0) ∧
      ((fromRows V₁ (0 : Matrix p (Fin m) 𝕜))ᴴ * S_A * V_m = V_Pᴴ * S_P * V_P) ∧
      (V_mᴴ * augArnoldiWeight n p 𝕜 * S_A * V_m = V_Pᴴ * S_P * V_P) ∧
      (V_Pᴴ * V_P = 1 → V₁ᴴ *ᵥ (r_m ∘ Sum.inl) = 0 →
        H_m = V_Pᴴ * S_P * V_P ∧ H_m = (fromRows V₁ (0 : Matrix p (Fin m) 𝕜))ᴴ * S_A * V_m) := by
  dsimp only
  set S_A := shiftAndInvert (augmentedA A F G) (augmentedB B) σ
  set S_P := shiftAndInvert (projectedA A F_perp G_perp) (projectedB B F_perp G_perp) σ
  set V₁ : Matrix n (Fin m) 𝕜 := Matrix.of fun i j ↦ V_m (Sum.inl i) j
  set V₂ : Matrix p (Fin m) 𝕜 := Matrix.of fun i j ↦ V_m (Sum.inr i) j
  set V_P : Matrix q (Fin m) 𝕜 := F_perpᴴ * V₁
  set r_P : q → 𝕜 := F_perpᴴ *ᵥ (r_m ∘ Sum.inl)
  have hV_m : V_m = fromRows V₁ V₂ := matrix_eq_fromRows V_m
  have hV1 : F_perp * V_P = V₁ := by
    have hm := hsub
    conv_lhs at hm => rw [hV_m, fromBlocks_mul_fromRows]
    rw [hV_m] at hm
    ext i j
    have hij := congr_fun (congr_fun hm (Sum.inl i)) j
    simpa only [fromRows_apply_inl, Matrix.zero_mul, add_zero, Matrix.mul_assoc] using hij
  have hSA : S_A = fromBlocks (F_perp * ((evalPencil (projectedA A F_perp G_perp)
      (projectedB B F_perp G_perp) σ)⁻¹ * G_perpᴴ * B)) 0
      (G_dag * B - G_dag * evalPencil A B σ * (F_perp *
        ((evalPencil (projectedA A F_perp G_perp) (projectedB B F_perp G_perp) σ)⁻¹ *
          G_perpᴴ * B))) 0 :=
    shiftAndInvert_augmented_eq A B F G G_dag F_perp G_perp eN σ
      hGdag hGperp hFperp hL_unit hFF_unit hproj_unit
  set S_tilde := (evalPencil (projectedA A F_perp G_perp) (projectedB B F_perp G_perp) σ)⁻¹ *
    G_perpᴴ * B
  have hSA_V : (fromCols F_perpᴴ (0 : Matrix q p 𝕜)) * (S_A * V_m) = S_P * V_P := by
    rw [hSA, hV_m, Matrix.fromBlocks_mul_fromRows]
    simp only [Matrix.zero_mul, add_zero]
    rw [fromCols_mul_fromRows, Matrix.zero_mul, add_zero, ← Matrix.mul_assoc F_perpᴴ,
      ← Matrix.mul_assoc F_perpᴴ F_perp, hFp_orth, Matrix.one_mul, ← hV1,
      ← Matrix.mul_assoc S_tilde F_perp V_P]
    exact congrArg (· * V_P) (shiftAndInvert_tilde_mul_Fperp A B F_perp G_perp σ)
  have hres_P : S_P * V_P =
      V_P * H_m + Matrix.of fun i (c : Fin m) ↦ if (c : ℕ) + 1 = m then r_P i else 0 := by
    have hmul := congr_arg (fromCols F_perpᴴ (0 : Matrix q p 𝕜) * ·) harn
    have hL : fromCols F_perpᴴ (0 : Matrix q p 𝕜) * V_m = V_P := by
      rw [hV_m, fromCols_mul_fromRows, Matrix.zero_mul, add_zero]
    have hR : fromCols F_perpᴴ (0 : Matrix q p 𝕜) *
        (Matrix.of fun i (c : Fin m) ↦ if (c : ℕ) + 1 = m then r_m i else 0) =
        Matrix.of fun i (c : Fin m) ↦ if (c : ℕ) + 1 = m then r_P i else 0 := by
      ext i c; simp only [Matrix.mul_apply, Fintype.sum_sum_type, fromCols_apply_inl,
        fromCols_apply_inr, Matrix.zero_apply, Matrix.of_apply, zero_mul, Finset.sum_const_zero,
        add_zero]
      split_ifs <;> simp [r_P, Matrix.mulVec, dotProduct]
    rw [hSA_V, Matrix.mul_add, ← Matrix.mul_assoc _ V_m H_m, hL, hR] at hmul
    exact hmul
  have hleft_V1 : (fromRows V₁ (0 : Matrix p (Fin m) 𝕜))ᴴ * S_A * V_m = V_Pᴴ * S_P * V_P := by
    rw [conjTranspose_fromRows_eq_fromCols_conjTranspose, conjTranspose_zero, Matrix.mul_assoc,
      hSA, hV_m, Matrix.fromBlocks_mul_fromRows]
    simp only [Matrix.zero_mul, add_zero]
    rw [fromCols_mul_fromRows, Matrix.zero_mul, add_zero, ← hV1, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc F_perpᴴ F_perp, hFp_orth, Matrix.one_mul,
      ← Matrix.mul_assoc S_tilde F_perp, shiftAndInvert_tilde_mul_Fperp, ← Matrix.mul_assoc]
  have hweight_V : V_mᴴ * augArnoldiWeight n p 𝕜 =
      (fromRows V₁ (0 : Matrix p (Fin m) 𝕜))ᴴ := by
    rw [hV_m, augArnoldiWeight_def, conjTranspose_fromRows_eq_fromCols_conjTranspose,
      conjTranspose_fromRows_eq_fromCols_conjTranspose, conjTranspose_zero]
    ext i j; rcases j with j | j <;> simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  have hleft_M : V_mᴴ * augArnoldiWeight n p 𝕜 * S_A * V_m = V_Pᴴ * S_P * V_P := by
    rw [hweight_V, hleft_V1]
  refine ⟨hres_P, hleft_V1, hleft_M, fun hVP_orth hVr ↦ ?_⟩
  have hH_eq : V_Pᴴ * S_P * V_P = H_m := by
    have hmul := congr_arg (V_Pᴴ * ·) hres_P
    rw [Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc V_Pᴴ V_P, hVP_orth,
      Matrix.one_mul] at hmul
    have hVPr : V_Pᴴ *ᵥ r_P = 0 := by
      have hV1_conj : V₁ᴴ * (F_perp * F_perpᴴ) = V₁ᴴ := by
        calc V₁ᴴ * (F_perp * F_perpᴴ) = ((F_perp * F_perpᴴ) * V₁)ᴴ := by
              simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = V₁ᴴ := by rw [Matrix.mul_assoc, hV1]
      have hVP_t : V_Pᴴ = V₁ᴴ * F_perp := by
        simp [V_P, Matrix.conjTranspose_mul]
      calc V_Pᴴ *ᵥ r_P = (V₁ᴴ * F_perp) *ᵥ (F_perpᴴ *ᵥ (r_m ∘ Sum.inl)) := by rw [hVP_t]
        _ = (V₁ᴴ * (F_perp * F_perpᴴ)) *ᵥ (r_m ∘ Sum.inl) := by
            rw [Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = V₁ᴴ *ᵥ (r_m ∘ Sum.inl) := by rw [hV1_conj]
        _ = 0 := hVr
    have hzero : V_Pᴴ * Matrix.of (fun i (c : Fin m) ↦
        if (c : ℕ) + 1 = m then r_P i else 0) = 0 := by
      ext s c; simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply]
      split_ifs with hc
      · simpa [Matrix.mulVec, dotProduct] using congr_fun hVPr s
      · simp
    rw [hzero, add_zero] at hmul; exact hmul
  exact ⟨hH_eq.symm, hleft_V1.symm ▸ hH_eq.symm⟩

end ArnoldiEquivalenceTheorem31

end Papers.arxiv_2411_02895
