module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott McCullough, Georgios Tsikalas, "The
   complete Pick property for pairs of kernels and Shimorin's factorization", arXiv:2405.16319,
   https://arxiv.org/abs/2405.16319v3, DOI: https://doi.org/10.1112/jlms.70325. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_16319.DirectPassage.PolynomialMultipliers
public import Papers.arxiv_2405_16319.DirectPassage.Projections

import Papers.arxiv_2405_16319.Caratheodory.Equivalence
import Papers.arxiv_2405_16319.Caratheodory.MasterCert
import Papers.arxiv_2405_16319.Caratheodory.OneStep
import Mathlib.LinearAlgebra.Matrix.PosDef
import TauCeti.Analysis.Matrix.PosSemidef.Basic

/-!
# Graded-Lexicographic One-Step Extension and Direct CP-to-CC Passage

Section 5.4 of McCullough–Tsikalas (`arXiv:2405.16319v3`), proved
under standard Lean axioms (Lemma 5.18 (lexiconvenient) and Theorem 5.19 (directpassage)).

## Source correspondence
Cites `The_complete_Pick_property_for_pairs_of_kernels_and_`
`Shimorins_factorization.tex`:
* Lemma 5.18 (lexiconvenient), Eq. (5.106) (e:Cablex), Eq. (5.107) (onepointlex) (lines 1982–2003):
  `HasGradedLexOneStepCaratheodory`, `isCompleteCaratheodoryPair_iff_gradedLexOneStep`,
  `hasGradedLexOneStepCaratheodory_iff_hasMatrixCompleteCaratheodory`.
* Theorem 5.19 (directpassage), Eq. (5.108) (primalCP), Eq. (5.109) (thatsit) (lines 2005–2029):
  `opNorm_projBlock_polyMultAdjoint_zero_le_of_isCompletePickPair`,
  `opNorm_projBlock_polyMultAdjoint_spanSubspace_zero_le`,
  `isCompleteCaratheodoryPair_of_isCompletePickPair_normalized`,
  `isCompleteCaratheodoryPair_of_isCompletePickPair`.

## Formalization Notes: None.
-/

public section
noncomputable section
namespace Papers.arxiv_2405_16319

open Complex Filter Matrix Metric RKHS Set Topology
open scoped ComplexConjugate ComplexOrder ENNReal InnerProductSpace MatrixOrder Submodule

private lemma norm_sq_complex_eq_inner_self {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (x : H) : ((‖x‖ ^ 2 : ℝ) : ℂ) = ⟪x, x⟫_ℂ := by
  rw [Complex.ofReal_pow, ← RCLike.ofReal_eq_complex_ofReal, ← inner_self_eq_norm_sq_to_K]

/-! ### 1. Rescaling and Block Projections -/

variable {g : ℕ}

/-- Normalizing `(kc, ℓc)` leaves `caratheodoryBlockMatrix` invariant up to scaling `c` by
`√(kc 0 / ℓc 0)`. -/
theorem caratheodoryBlockMatrix_normalize_eq {kc ℓc : (Fin g → ℕ) → ℝ}
    (hk0 : 0 < kc 0) (hℓ0 : 0 < ℓc 0) (hk_nn : ∀ a, 0 ≤ kc a) (hℓ_pos : ∀ a, 0 < ℓc a)
    {F : Finset (Fin g → ℕ)} {J : ℕ} (c : (Fin g → ℕ) → Matrix (Fin J) (Fin J) ℂ) :
    caratheodoryBlockMatrix (fun a ↦ (kc 0)⁻¹ * kc a) (fun a ↦ (ℓc 0)⁻¹ * ℓc a) (F := F)
      (fun a ↦ ((Real.sqrt (kc 0 / ℓc 0) : ℝ) : ℂ) • c a) =
      caratheodoryBlockMatrix kc ℓc (F := F) c := by
  ext ⟨a, i⟩ ⟨b, j⟩; simp only [caratheodoryBlockMatrix_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs with hab; swap; · rfl
  have := hk_nn a.1; have := hℓ_pos b.1; rw [← mul_assoc, ← Complex.ofReal_mul,
    ← Real.sqrt_mul (by positivity)]; congr 2; field_simp [hk0.ne', hℓ0.ne', (hℓ_pos b.1).ne']

private lemma caratheodoryBlockMatrix_normalize_inv_eq {kc ℓc : (Fin g → ℕ) → ℝ}
    (hk0 : 0 < kc 0) (hℓ0 : 0 < ℓc 0) (hk_nn : ∀ a, 0 ≤ kc a) (hℓ_pos : ∀ a, 0 < ℓc a)
    {F : Finset (Fin g → ℕ)} {J : ℕ} (c : (Fin g → ℕ) → Matrix (Fin J) (Fin J) ℂ) :
    caratheodoryBlockMatrix (fun a ↦ (kc 0)⁻¹ * kc a) (fun a ↦ (ℓc 0)⁻¹ * ℓc a) (F := F) c =
      caratheodoryBlockMatrix kc ℓc (F := F)
        (fun a ↦ (((Real.sqrt (kc 0 / ℓc 0))⁻¹ : ℝ) : ℂ) • c a) := by
  have hs := (Real.sqrt_pos.mpr (div_pos hk0 hℓ0)).ne'
  rw [← caratheodoryBlockMatrix_normalize_eq hk0 hℓ0 hk_nn hℓ_pos]; congr 1; ext a i j
  simp [Matrix.smul_apply, smul_eq_mul, Complex.ofReal_inv, hs]

/-- `HasMatrixCompleteCaratheodory` is invariant under normalizing `(kc, ℓc)`. -/
theorem hasMatrixCompleteCaratheodory_normalize_iff {kc ℓc : (Fin g → ℕ) → ℝ}
    (hk_pos : ∀ a, 0 < kc a) (hℓ_pos : ∀ a, 0 < ℓc a) :
    HasMatrixCompleteCaratheodory (fun a ↦ (kc 0)⁻¹ * kc a) (fun a ↦ (ℓc 0)⁻¹ * ℓc a) ↔
      HasMatrixCompleteCaratheodory kc ℓc := by
  let s : ℝ := Real.sqrt (kc 0 / ℓc 0); have hk_nn : ∀ a, 0 ≤ kc a := fun a ↦ (hk_pos a).le
  have hs : 0 < s := Real.sqrt_pos.mpr (div_pos (hk_pos 0) (hℓ_pos 0))
  have hnorm {F J} (c : _ → Matrix (Fin J) (Fin J) ℂ) :=
    caratheodoryBlockMatrix_normalize_eq (hk_pos 0) (hℓ_pos 0) hk_nn hℓ_pos (F := F) c
  have hinv {F J} (c : _ → Matrix (Fin J) (Fin J) ℂ) :=
    caratheodoryBlockMatrix_normalize_inv_eq (hk_pos 0) (hℓ_pos 0) hk_nn hℓ_pos (F := F) c
  rw [hasMatrixCompleteCaratheodory_def, hasMatrixCompleteCaratheodory_def]
  refine ⟨fun h J hJ F hF c hc ↦ ?_, fun h J hJ F hF c hc ↦ ?_⟩
  · obtain ⟨c', h1, h2⟩ := h J hJ F hF _ ((hnorm c).symm ▸ hc)
    exact ⟨fun a ↦ ((s⁻¹ : ℝ) : ℂ) • c' a, fun a ha ↦ by
      dsimp only; rw [h1 a ha, show Real.sqrt (kc 0 / ℓc 0) = s from rfl, smul_smul,
        ← Complex.ofReal_mul, inv_mul_cancel₀ hs.ne', Complex.ofReal_one, one_smul],
      fun G ↦ (hinv c').symm ▸ h2 G⟩
  · obtain ⟨c', h1, h2⟩ := h J hJ F hF _ ((hinv c).symm ▸ hc)
    exact ⟨fun a ↦ (s : ℂ) • c' a, fun a ha ↦ by
      dsimp only; rw [h1 a ha, show Real.sqrt (kc 0 / ℓc 0) = s from rfl, smul_smul,
        ← Complex.ofReal_mul, mul_inv_cancel₀ hs.ne', Complex.ofReal_one, one_smul],
      fun G ↦ (hnorm c').symm ▸ h2 G⟩

private lemma norm_projBlock_apply_le (J : ℕ)
    (P : lp (fun _ : Fin g → ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Fin g → ℕ ↦ ℂ) 2)
    (x : PiLp 2 (fun _ : Fin J ↦ lp (fun _ : Fin g → ℕ ↦ ℂ) 2)) :
    ‖WithLp.toLp 2 fun i ↦ P (x i)‖ ≤ ‖P‖ * ‖x‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg P) (norm_nonneg x)),
    PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ by
    simpa only [← mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (P.le_opNorm (x i)) 2

/-- Block-diagonal lifting of `P` on `ℓ²(ℕ^g)` to `PiLp 2 (Fin J → ℓ²(ℕ^g))`. -/
def projBlock (J : ℕ) (P : lp (fun _ : Fin g → ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Fin g → ℕ ↦ ℂ) 2) :
    PiLp 2 (fun _ : Fin J ↦ lp (fun _ : Fin g → ℕ ↦ ℂ) 2) →L[ℂ]
      PiLp 2 (fun _ : Fin J ↦ lp (fun _ : Fin g → ℕ ↦ ℂ) 2) :=
  LinearMap.mkContinuous {
    toFun := fun x ↦ WithLp.toLp 2 fun i ↦ P (x i)
    map_add' := fun x y ↦ by ext i a; exact congrArg (fun f ↦ f a) (map_add P (x i) (y i))
    map_smul' := fun c x ↦ by ext i a; exact congrArg (fun f ↦ f a) (map_smul P c (x i)) }
    ‖P‖ (norm_projBlock_apply_le J P)

/-- Definitional unfolding of `projBlock`. -/
theorem projBlock_def (J : ℕ) (P : lp (fun _ : Fin g → ℕ ↦ ℂ) 2 →L[ℂ]
    lp (fun _ : Fin g → ℕ ↦ ℂ) 2) (x : PiLp 2 (fun _ : Fin J ↦ lp (fun _ : Fin g → ℕ ↦ ℂ) 2)) :
    projBlock J P x = WithLp.toLp 2 fun i ↦ P (x i) := by rfl

/-- Coordinate evaluation of `projBlock`. -/
@[simp] theorem projBlock_apply (J : ℕ) (P : lp (fun _ : Fin g → ℕ ↦ ℂ) 2 →L[ℂ]
    lp (fun _ : Fin g → ℕ ↦ ℂ) 2) (x : PiLp 2 (fun _ : Fin J ↦ lp (fun _ : Fin g → ℕ ↦ ℂ) 2))
    (i : Fin J) : projBlock J P x i = P (x i) := by rfl

/-- Zero operator lifts to zero under `projBlock`. -/
@[simp] theorem projBlock_zero (J : ℕ) : projBlock (g := g) J 0 = 0 := by ext x i; simp

/-- Linearity of `projBlock` under subtraction. -/
theorem projBlock_sub (J : ℕ) (P Q : lp (fun _ : Fin g → ℕ ↦ ℂ) 2 →L[ℂ]
    lp (fun _ : Fin g → ℕ ↦ ℂ) 2) : projBlock J (P - Q) = projBlock J P - projBlock J Q := by
  ext x i; simp

/-- Operator norm bound `‖projBlock J P‖ ≤ ‖P‖`. -/
theorem opNorm_projBlock_le (J : ℕ) (P : lp (fun _ : Fin g → ℕ ↦ ℂ) 2 →L[ℂ]
    lp (fun _ : Fin g → ℕ ↦ ℂ) 2) : ‖projBlock J P‖ ≤ ‖P‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg P) (norm_projBlock_apply_le J P)

/-- Continuity of `projBlock J` under operator-norm convergence. -/
theorem tendsto_projBlock {ι : Type*} {l : Filter ι} (J : ℕ) {P_t : ι →
    lp (fun _ : Fin g → ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Fin g → ℕ ↦ ℂ) 2} {P :
    lp (fun _ : Fin g → ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Fin g → ℕ ↦ ℂ) 2}
    (hP : Tendsto P_t l (𝓝 P)) : Tendsto (fun t ↦ projBlock J (P_t t)) l (𝓝 (projBlock J P)) :=
  tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun t ↦ (projBlock_sub J (P_t t) P).symm ▸ opNorm_projBlock_le J (P_t t - P))
    (tendsto_iff_norm_sub_tendsto_zero.mp hP)

/-- Compression of `polyMultAdjoint` by the monomial-span projection onto `A` has operator norm
equal to `caratheodoryBlockMatrix kc ℓc (F := A) c`. -/
theorem opNorm_projBlock_polyMultAdjoint_monomial_eq
    {kc ℓc : (Fin g → ℕ) → ℝ} (hℓ_pos : ∀ a, 0 < ℓc a)
    (F A : Finset (Fin g → ℕ)) {J : ℕ} (c : (Fin g → ℕ) → Matrix (Fin J) (Fin J) ℂ)
    (M : (Fin g → ℕ) → ℝ) (hM : ∀ b ∈ F, 0 ≤ M b) (hbound : ∀ b ∈ F, ∀ a, kc a ≤ M b * ℓc (a + b))
    (hsub : ∀ a ∈ A, ∀ b ∈ A, a ≤ b → b - a ∈ F) :
    ‖projBlock J (monomialSpanSubspace A).starProjection ∘L
        polyMultAdjoint kc ℓc hℓ_pos F c M hM hbound ∘L
        projBlock J (monomialSpanSubspace A).starProjection‖ =
      ‖(caratheodoryBlockMatrix kc ℓc (F := A) c).toEuclideanLin.toContinuousLinearMap‖ := by
  classical
  let P_A := (monomialSpanSubspace A).starProjection
  let T := projBlock J P_A ∘L polyMultAdjoint kc ℓc hℓ_pos F c M hM hbound ∘L projBlock J P_A
  let C := (caratheodoryBlockMatrix kc ℓc (F := A) c).toEuclideanLin.toContinuousLinearMap
  let Φ : EuclideanSpace ℂ (A × Fin J) →ₗᵢ[ℂ]
      PiLp 2 (fun _ : Fin J ↦ lp (fun _ : Fin g → ℕ ↦ ℂ) 2) :=
    { toFun := fun x ↦ WithLp.toLp 2 fun i ↦ ∑ a : A, x.ofLp (a, i) • stdBasisVec a.1
      map_add' := fun x y ↦ by ext i; simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r x ↦ by ext i; simp [Finset.smul_sum, smul_smul]
      norm_map' := fun x ↦ by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
          PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type_right]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        change ‖∑ a : A, x.ofLp (a, i) • stdBasisVec a.1‖ ^ 2 = ∑ a : A, ‖x.ofLp (a, i)‖ ^ 2
        rw [← Complex.ofReal_inj, norm_sq_complex_eq_inner_self, Complex.ofReal_sum,
          (show Orthonormal ℂ (fun a : A ↦ stdBasisVec a.1) from
            orthonormal_stdBasisVec.comp _ Subtype.val_injective).inner_sum _ _ Finset.univ]
        exact Finset.sum_congr rfl fun a _ ↦ by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq] }
  have hP_proj (y) : projBlock J P_A y = Φ (WithLp.toLp 2 fun p : A × Fin J ↦ y p.2 p.1.1) :=
    PiLp.ext fun i ↦ (starProjection_monomialSpanSubspace_eq_sum A (y i)).trans
      (Finset.sum_coe_sort A fun a ↦ y i a • stdBasisVec a).symm
  have hΦ_fixed (x) : projBlock J P_A (Φ x) = Φ x := PiLp.ext fun i ↦
    Submodule.starProjection_eq_self_iff.mpr <| Submodule.sum_mem _ fun a _ ↦
      Submodule.smul_mem _ _ (mem_monomialSpanSubspace_of_mem a.2)
  have hTΦ (x : EuclideanSpace ℂ (A × Fin J)) : T (Φ x) = Φ (C x) := by
    dsimp only [T]; rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      hΦ_fixed, hP_proj]; congr 1; ext ⟨a, i⟩; rw [WithLp.ofLp_toLp, ← inner_stdBasisVec_left,
      polyMultAdjoint_apply, inner_sum, show (C x).ofLp (a, i) = ∑ j : Fin J, ∑ u : A,
        caratheodoryBlockMatrix kc ℓc (F := A) c (a, i) (u, j) * x.ofLp (u, j) by
      rw [LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply, WithLp.ofLp_toLp,
        Matrix.mulVec, dotProduct, Fintype.sum_prod_type_right]]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Φ, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp,
      inner_sum, inner_smul_right, map_sum, map_smul,
      inner_stdBasisVec_monomialShiftAdjoint_stdBasisVec, Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp_rw [← mul_assoc, mul_right_comm _ (x.ofLp (u, j))]
    rw [← Finset.sum_mul, caratheodoryBlockMatrix_apply]
    congr 1; by_cases hau : a.1 ≤ u.1
    · have hiff (b : F) : a.1 + b.1 = u.1 ↔ b = ⟨u.1 - a.1, hsub a.1 a.2 u.1 u.2 hau⟩ :=
        ⟨fun h ↦ Subtype.ext (funext fun r ↦ by simp [← congrFun h r]),
          fun h ↦ by rw [h]; ext r; exact Nat.add_sub_cancel' (hau r)⟩
      simp only [ite_eq_left_iff.mpr (fun h ↦ (h hau).elim), hiff, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_attach, ↓reduceIte, mul_comm]
    · simp only [ite_eq_right_iff.mpr (fun h ↦ (hau h).elim),
        show ∀ b : F, a.1 + b.1 ≠ u.1 from fun b h ↦ hau (h ▸ fun _ ↦ Nat.le_add_right _ _),
        ↓reduceIte, mul_zero, Finset.sum_const_zero]
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg C) fun y ↦ ?_)
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun x ↦ by
      simpa only [Φ.norm_map, hTΦ x] using T.le_opNorm (Φ x))
  let x : EuclideanSpace ℂ (A × Fin J) := WithLp.toLp 2 fun p : A × Fin J ↦ y p.2 p.1.1
  rw [show T y = Φ (C x) by rw [← hTΦ x]; dsimp only [T, x]; simp only
    [ContinuousLinearMap.comp_apply, hP_proj y, hΦ_fixed], Φ.norm_map]
  refine (C.le_opNorm x).trans <| mul_le_mul_of_nonneg_left ?_ (norm_nonneg C)
  rw [← Φ.norm_map x, ← hP_proj y]; exact ((projBlock J P_A).le_opNorm y).trans <|
    mul_le_of_le_one_left (norm_nonneg y)
      ((opNorm_projBlock_le J P_A).trans (Submodule.starProjection_norm_le _))

/-! ### 2. Graded-Lexicographic One-Step Extension -/

/-- The graded-lexicographic one-step Carathéodory extension property:
whenever `caratheodoryBlockMatrix` on `F_n = {a^0, ..., a^n}` is contractive (`J ≥ 1`), the
shifted block matrix on `{a^1, ..., a^{n+1}}` is also contractive. -/
def HasGradedLexOneStepCaratheodory [NeZero g] (kc ℓc : (Fin g → ℕ) → ℝ) : Prop :=
  ∀ (J : ℕ), 1 ≤ J → ∀ n : ℕ, ∀ (c : (Fin g → ℕ) → Matrix (Fin J) (Fin J) ℂ),
    ‖(caratheodoryBlockMatrix kc ℓc (F := gradedLexInitial g n) c
      ).toEuclideanLin.toContinuousLinearMap‖ ≤ 1 →
    ‖(caratheodoryBlockMatrix kc ℓc (F := (Finset.range (n + 1)).image
      (fun j ↦ gradedLexEnum g (j + 1))) c).toEuclideanLin.toContinuousLinearMap‖ ≤ 1

/-- Definitional unfolding of `HasGradedLexOneStepCaratheodory`. -/
theorem hasGradedLexOneStepCaratheodory_def [NeZero g] (kc ℓc : (Fin g → ℕ) → ℝ) :
    HasGradedLexOneStepCaratheodory kc ℓc =
      ∀ (J : ℕ), 1 ≤ J → ∀ n : ℕ, ∀ (c : (Fin g → ℕ) → Matrix (Fin J) (Fin J) ℂ),
        ‖(caratheodoryBlockMatrix kc ℓc (F := gradedLexInitial g n) c
          ).toEuclideanLin.toContinuousLinearMap‖ ≤ 1 →
        ‖(caratheodoryBlockMatrix kc ℓc (F := (Finset.range (n + 1)).image
          (fun j ↦ gradedLexEnum g (j + 1))) c).toEuclideanLin.toContinuousLinearMap‖ ≤ 1 := by
  rfl

/-- Logical equivalence unfolding `HasGradedLexOneStepCaratheodory`. -/
@[grind =] theorem hasGradedLexOneStepCaratheodory_iff [NeZero g] (kc ℓc : (Fin g → ℕ) → ℝ) :
    HasGradedLexOneStepCaratheodory kc ℓc ↔
      ∀ (J : ℕ), 1 ≤ J → ∀ n : ℕ, ∀ (c : (Fin g → ℕ) → Matrix (Fin J) (Fin J) ℂ),
        ‖(caratheodoryBlockMatrix kc ℓc (F := gradedLexInitial g n) c
          ).toEuclideanLin.toContinuousLinearMap‖ ≤ 1 →
        ‖(caratheodoryBlockMatrix kc ℓc (F := (Finset.range (n + 1)).image
          (fun j ↦ gradedLexEnum g (j + 1))) c).toEuclideanLin.toContinuousLinearMap‖ ≤ 1 :=
  Iff.rfl

private lemma auxSeq_nonneg_and_sum_le_of_gradedLexOneStep [NeZero g]
    {kc ℓc : (Fin g → ℕ) → ℝ} (hk_nn : ∀ a, 0 ≤ kc a) (hℓ_pos : ∀ a, 0 < ℓc a)
    (hk0 : kc 0 = 1) (hℓ0 : ℓc 0 = 1) (hGL : HasGradedLexOneStepCaratheodory kc ℓc)
    (S : Set (Fin g → ℕ)) : ∀ a : Fin g → ℕ,
      0 ≤ auxSeq kc ℓc S a ∧ ∑ u ∈ multiBox a, auxSeq kc ℓc S u * kc (a - u) ≤ ℓc a := by
  classical
  suffices ∀ m a, (gradedLexEnum g).symm a = m → 0 ≤ auxSeq kc ℓc S a ∧
      ∑ u ∈ multiBox a, auxSeq kc ℓc S u * kc (a - u) ≤ ℓc a from fun a ↦ this _ a rfl
  intro m; induction m using Nat.strong_induction_on with | ind m ih =>
  intro a hma; rcases m with _ | n
  · obtain rfl : a = 0 := by rw [← (gradedLexEnum g).apply_symm_apply a, hma, gradedLexEnum_zero]
    rw [show multiBox (0 : Fin g → ℕ) = {0} from Finset.ext fun u ↦ by simp [mem_multiBox_iff],
      Finset.sum_singleton, show (0 : Fin g → ℕ) - 0 = 0 from rfl, hk0, mul_one, hℓ0]
    by_cases h0S : (0 : Fin g → ℕ) ∈ S
    exacts [by simp [auxSeq_of_mem kc ℓc h0S], by simp [auxSeq_zero_of_notMem kc ℓc h0S]]
  · have ha_eq : a = gradedLexEnum g (n + 1) := (gradedLexEnum g).symm_apply_eq.mp hma
    have ha0 : a ≠ 0 := ha_eq ▸ gradedLexEnum_ne_zero (Nat.succ_pos n)
    let F := gradedLexInitial g n; let v := auxSeq kc ℓc S
    let Fp := (Finset.range (n + 1)).image (fun j ↦ gradedLexEnum g (j + 1))
    have hF := isCoinvariant_gradedLexInitial g n; have h0F := zero_mem_of_isCoinvariant hF
    have hF_ih : ∀ b ∈ F, 0 ≤ v b ∧ ∑ u ∈ multiBox b, v u * kc (b - u) ≤ ℓc b := fun b hb ↦
      ih ((gradedLexEnum g).symm b) (Nat.lt_succ_of_le (mem_gradedLexInitial_iff.mp hb)) b rfl
    let J : ℕ := F.card; have hJ : 1 ≤ J := Finset.card_pos.mpr ⟨0, h0F⟩
    let eF : F ≃ Fin J := F.equivFin; let i₀ : Fin J := eF ⟨0, h0F⟩
    let c (u : Fin g → ℕ) : Matrix (Fin J) (Fin J) ℂ := if hu : u ∈ F then Matrix.of fun i j ↦
      if i = eF ⟨u, hu⟩ ∧ j = i₀ then ((Real.sqrt (v u) : ℝ) : ℂ) else 0 else 0
    have hcc (p q : Fin g → ℕ) (i j : Fin J) :
        ((c p)ᴴ * c q) i j = if p = q ∧ p ∈ F ∧ i = i₀ ∧ j = i₀ then (v p : ℂ) else 0 := by
      rw [Matrix.mul_apply]; split_ifs with hpq
      · rcases hpq with ⟨rfl, hp, rfl, rfl⟩; rw [Finset.sum_eq_single (eF ⟨p, hp⟩)]
        · simp [c, hp, Complex.conj_ofReal, ← Complex.ofReal_mul,
            Real.mul_self_sqrt (hF_ih p hp).1]
        exacts [fun k _ hk ↦ by simp [c, hp, hk], fun hk ↦ (hk (Finset.mem_univ _)).elim]
      · refine Finset.sum_eq_zero fun k _ ↦ ?_; by_cases hp : p ∈ F <;> by_cases hq : q ∈ F
        · simp only [c, hp, hq, ↓reduceDIte, Matrix.conjTranspose_apply, Matrix.of_apply]
          split_ifs with h1 h2
          · exact (hpq ⟨congrArg Subtype.val (eF.injective (h1.1.symm.trans h2.1)),
              hp, h1.2, h2.2⟩).elim
          all_goals simp
        all_goals simp [c, hp, hq]
    have hdefect_diag (T_set : Finset (Fin g → ℕ)) :
        1 - (caratheodoryBlockMatrix kc ℓc (F := T_set) c)ᴴ *
          caratheodoryBlockMatrix kc ℓc (F := T_set) c =
        Matrix.diagonal fun ai : T_set × Fin J ↦ if ai.2 = i₀ then ((1 - (ℓc ai.1.1)⁻¹ *
          ∑ u ∈ T_set, if u ≤ ai.1.1 ∧ ai.1.1 - u ∈ F then
            v (ai.1.1 - u) * kc u else 0 : ℝ) : ℂ) else 1 := by
      ext ⟨a_s, i⟩ ⟨b_s, j⟩; rw [Matrix.sub_apply,
        conjTranspose_mul_caratheodoryBlockMatrix_apply hk_nn, Matrix.diagonal_apply]
      by_cases heq : (a_s, i) = (b_s, j)
      · cases heq; rw [Matrix.one_apply_eq, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim,
          Real.mul_self_sqrt (hℓ_pos a_s.1).le]
        by_cases hi : i = i₀
        · subst hi; rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]; push_cast; congr 2
          exact Finset.sum_congr rfl fun u _ ↦ by rw [hcc]; split_ifs <;> simp_all [mul_comm]
        · rw [ite_eq_right_iff.mpr fun h ↦ (hi h).elim,
            Finset.sum_eq_zero (fun u _ ↦ by rw [hcc]; simp [hi]), mul_zero, sub_zero]
      · rw [Matrix.one_apply_ne heq, ite_eq_right_iff.mpr fun h ↦ (heq h).elim,
          Finset.sum_eq_zero (fun u _ ↦ ?_), mul_zero, sub_zero]
        split_ifs with hu; swap; · rfl
        rw [hcc]; split_ifs with h1; swap; · exact mul_zero _
        exact (heq (Prod.ext (Subtype.ext (funext fun r ↦ by
          have hr := congrArg (· + u r) (congrFun h1.1 r); dsimp only [Pi.sub_apply] at hr
          rwa [Nat.sub_add_cancel (hu.1 r), Nat.sub_add_cancel (hu.2 r)] at hr))
          (h1.2.2.1.trans h1.2.2.2.symm))).elim
    have hCF : ‖(caratheodoryBlockMatrix kc ℓc (F := F) c).toEuclideanLin.toContinuousLinearMap‖
        ≤ 1 := by
      rw [matrix_opNorm_le_one_iff_posSemidef, hdefect_diag F, Matrix.posSemidef_diagonal_iff]
      rintro ⟨a_s, i⟩; split_ifs with hi; swap; · exact zero_le_one
      rw [show (∑ u ∈ F, if u ≤ a_s.1 ∧ a_s.1 - u ∈ F then v (a_s.1 - u) * kc u else 0) =
          ∑ u ∈ multiBox a_s.1, v (a_s.1 - u) * kc u by
        rw [← Finset.sum_filter]; refine Finset.sum_congr (Finset.ext fun u ↦ ?_) fun _ _ ↦ rfl
        simp only [Finset.mem_filter, mem_multiBox_iff]; exact ⟨fun h ↦ h.2.1,
          fun h ↦ ⟨(isCoinvariant_iff.mp hF).2 a_s.1 a_s.2 u h, h, hF.sub_mem a_s.2 u⟩⟩]
      exact_mod_cast sub_nonneg.mpr <| (inv_mul_le_iff₀ (hℓ_pos a_s.1)).mpr <| by
        rw [mul_one]; exact (sum_multiBox_sub_eq v kc a_s.1).trans_le (hF_ih a_s.1 a_s.2).2
    have haFp : a ∈ Fp := ha_eq ▸ Finset.mem_image_of_mem _ (Finset.mem_range.mpr n.lt_succ_self)
    have hreal : (0 : ℝ) ≤ 1 - (ℓc a)⁻¹ * ∑ u ∈ Fp,
        if u ≤ a ∧ a - u ∈ F then v (a - u) * kc u else 0 := by
      have hCFp := (matrix_opNorm_le_one_iff_posSemidef _).mp (hGL J hJ n c hCF)
      rw [hdefect_diag Fp, Matrix.posSemidef_diagonal_iff] at hCFp
      have hdiag := hCFp (⟨a, haFp⟩, i₀); dsimp only at hdiag
      rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim] at hdiag; exact_mod_cast hdiag
    have hsum_Fp : (∑ u ∈ Fp, if u ≤ a ∧ a - u ∈ F then v (a - u) * kc u else 0) =
        ∑ u ∈ multiBoxPos a, v (a - u) * kc u := by
      have hFp (u) : u ∈ Fp ↔ u ≠ 0 ∧ (u = a ∨ u ∈ F) := by
        simp [Fp, F, gradedLexShift_eq_insert_erase_zero g n, ha_eq]
      rw [← Finset.sum_filter]; refine Finset.sum_congr (Finset.ext fun u ↦ ?_) fun _ _ ↦ rfl
      simp only [Finset.mem_filter, mem_multiBoxPos_iff]
      refine ⟨fun ⟨huFp, hua, _⟩ ↦ ⟨hua, (hFp u).mp huFp |>.1⟩, fun ⟨hua, hu0⟩ ↦ ?_⟩
      have huFp := (hFp u).mpr ⟨hu0, (eq_or_ne u a).imp_right fun hne ↦
        mem_gradedLexInitial_iff_gradedLexLt.mpr (ha_eq ▸ gradedLexLt_of_le_of_ne hua hne)⟩
      exact ⟨huFp, hua, sub_mem_gradedLexInitial huFp haFp hua⟩
    rw [hsum_Fp, sub_nonneg, inv_mul_le_iff₀ (hℓ_pos a), mul_one,
      ← sum_erase_self_multiBox_eq_sum_multiBoxPos] at hreal
    rw [← Finset.add_sum_erase _ _ (mem_multiBox_iff.mpr le_rfl),
      show a - a = 0 from funext fun _ ↦ Nat.sub_self _, hk0, mul_one]
    by_cases haS : a ∈ S
    exacts [by rw [auxSeq_of_mem kc ℓc haS, zero_add]; exact ⟨le_rfl, hreal⟩,
      by rw [auxSeq_ne_zero_of_notMem kc ℓc ha0 haS]; exact ⟨sub_nonneg.mpr hreal, by linarith⟩]

/-- Equivalence between the graded-lexicographic one-step Carathéodory condition and
`HasMatrixCompleteCaratheodory`. -/
theorem hasGradedLexOneStepCaratheodory_iff_hasMatrixCompleteCaratheodory [NeZero g]
    {kc ℓc : (Fin g → ℕ) → ℝ} (hk_pos : ∀ a, 0 < kc a) (hℓ_pos : ∀ a, 0 < ℓc a) :
    HasGradedLexOneStepCaratheodory kc ℓc ↔ HasMatrixCompleteCaratheodory kc ℓc := by
  refine ⟨fun hGL ↦ ?_, fun hCC J hJ n c hC ↦ ?_⟩
  · rw [← hasMatrixCompleteCaratheodory_normalize_iff hk_pos hℓ_pos]
    let kc' := fun a ↦ (kc 0)⁻¹ * kc a; let ℓc' := fun a ↦ (ℓc 0)⁻¹ * ℓc a
    have hk'p : ∀ a, 0 < kc' a := fun a ↦ mul_pos (inv_pos.mpr (hk_pos 0)) (hk_pos a)
    have hℓ'p : ∀ a, 0 < ℓc' a := fun a ↦ mul_pos (inv_pos.mpr (hℓ_pos 0)) (hℓ_pos a)
    have hk'0 : kc' 0 = 1 := inv_mul_cancel₀ (hk_pos 0).ne'
    have hℓ'0 : ℓc' 0 = 1 := inv_mul_cancel₀ (hℓ_pos 0).ne'
    refine (isFormalShimorinCertificate_masterCertCoeff_iff_hasMatrixCompleteCaratheodory
      hk'p hℓ'p hk'0 hℓ'0).mp <| (isFormalShimorinCertificate_iff_le).mpr
      ⟨masterCertCoeff_zero kc', masterCertCoeff_nonneg' (fun a ↦ (hk'p a).le), (hℓ'p 0).le,
        hk'0.le, fun a ha ↦ ?_,
        fun _ ha ↦ le_sum_masterCertCoeff_mul (fun a ↦ (hk'p a).le) hk'0 ha⟩
    let S : Set (Fin g → ℕ) := {b | masterCertCoeff kc' (a - b) = 0}
    rw [← sum_auxSeq_zeroSet_mul_eq_sum_cert_mul (kc := kc') (ℓc := ℓc')
      (tc := masterCertCoeff kc') (S := S) hℓ'0 ha (fun _ _ _ ↦ Iff.rfl) fun w _ hw0 ↦ by
        rw [masterCertCoeff_ne_zero_of_nonneg kc' (hk'p w).le hw0]; exact max_choice 0 _]
    obtain ⟨hv_nn, hsum_le⟩ := auxSeq_nonneg_and_sum_le_of_gradedLexOneStep (fun a ↦ (hk'p a).le)
      hℓ'p hk'0 hℓ'0 (fun J hJ n c hc ↦ by
        rw [caratheodoryBlockMatrix_normalize_inv_eq (hk_pos 0) (hℓ_pos 0)
          (fun b ↦ (hk_pos b).le) hℓ_pos] at hc ⊢
        exact hGL J hJ n _ hc) S a
    rw [← Finset.add_sum_erase _ _ (mem_multiBox_iff.mpr le_rfl)] at hsum_le
    linarith [mul_nonneg hv_nn (hk'p (a - a)).le]
  · exact (congrArg (fun S : Finset (Fin g → ℕ) ↦
      ‖(caratheodoryBlockMatrix kc ℓc (F := S) c).toEuclideanLin.toContinuousLinearMap‖)
      (gradedLexShift_eq_insert_erase_zero g n)).trans_le <|
      oneStep_contractive_of_hasMatrixCompleteCaratheodory hCC hJ
        (isCoinvariant_gradedLexInitial g n)
        (gradedLexInitial_succ_eq_insert g n ▸ isCoinvariant_gradedLexInitial g (n + 1)) hC

/-- Characterization of complete Carathéodory pairs via the graded-lexicographic one-step
extension property. -/
theorem isCompleteCaratheodoryPair_iff_gradedLexOneStep [NeZero g] {Ω : Set (Fin g → ℂ)}
    {k ℓ : (Fin g → ℂ) → (Fin g → ℂ) → ℂ} {kc ℓc : (Fin g → ℕ) → ℝ}
    (hk : IsDiagHolomorphicKernelOn Ω k kc) (hℓ : IsDiagHolomorphicKernelOn Ω ℓ ℓc) :
    IsCompleteCaratheodoryPair (Ω := Ω) k ℓ kc ℓc ↔ HasGradedLexOneStepCaratheodory kc ℓc :=
  (isCompleteCaratheodoryPair_iff_hasMatrixCompleteCaratheodory hk hℓ).trans
    (hasGradedLexOneStepCaratheodory_iff_hasMatrixCompleteCaratheodory
      hk.coeff_pos hℓ.coeff_pos).symm

/-! ### 3. Base Pick-to-Zero Inequality (Eq. (5.108) (primalCP)) -/

private lemma inner_diagFeatureVec_stdBasisVec_zero {Ω : Set (Fin g → ℂ)}
    {k : (Fin g → ℂ) → (Fin g → ℂ) → ℂ} {kc : (Fin g → ℕ) → ℝ}
    (hk : IsNormalizedDiagHolomorphicKernelOn Ω k kc) {z : Fin g → ℂ} (hz : z ∈ Ω) :
    ⟪diagFeatureVec kc (fun a ↦ (hk.isDiagHolomorphicKernelOn.coeff_pos a).le) z
      (hk.isDiagHolomorphicKernelOn.subset_diagConvDomain hz), stdBasisVec 0⟫_ℂ = 1 := by
  rw [inner_stdBasisVec_right, diagFeatureVec_apply]; simp [hk.coeff_zero]

private lemma inner_sum_lpBlockSingle_eq {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] {J : ℕ}
    (f₁ : ι₁ → lp (fun _ : Fin g → ℕ ↦ ℂ) 2) (i₁ : ι₁ → Fin J) (w₁ : ι₁ → ℂ)
    (f₂ : ι₂ → lp (fun _ : Fin g → ℕ ↦ ℂ) 2) (i₂ : ι₂ → Fin J) (w₂ : ι₂ → ℂ) :
    ⟪∑ p : ι₁, w₁ p • lpBlockSingle J (i₁ p) (f₁ p),
      ∑ q : ι₂, w₂ q • lpBlockSingle J (i₂ q) (f₂ q)⟫_ℂ =
      ∑ p : ι₁, ∑ q : ι₂, if i₁ p = i₂ q then star (w₁ p) * ⟪f₁ p, f₂ q⟫_ℂ * w₂ q else 0 := by
  simp_rw [sum_inner, inner_sum, inner_smul_left, inner_smul_right, inner_lpBlockSingle_left,
    lpBlockSingle_apply, RCLike.star_def]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by
    split_ifs <;> [ring; simp]

private lemma inner_kerFun_sub_zero {Ω : Type*} {k : Ω → Ω → ℂ} {J : ℕ} {Hk : Type*}
    [NormedAddCommGroup Hk] [InnerProductSpace ℂ Hk] [CompleteSpace Hk]
    [RKHS ℂ Hk Ω (EuclideanSpace ℂ (Fin J))]
    (hkK : RKHS.kernel Hk = RKHS.scalarOpKernel k (EuclideanSpace ℂ (Fin J)))
    (hkH : (Matrix.of k).IsHermitian) (z₀ : Ω) (hz0_l : ∀ z, k z₀ z = 1)
    (hz0_r : ∀ z, k z z₀ = 1) (x y : Ω) (v₁ v₂ : EuclideanSpace ℂ (Fin J)) :
    ⟪RKHS.kerFun Hk x v₁ - RKHS.kerFun Hk z₀ v₁,
      RKHS.kerFun Hk y v₂ - RKHS.kerFun Hk z₀ v₂⟫_ℂ = (k x y - 1) * ⟪v₁, v₂⟫_ℂ := by
  have hkxy (u₁ u₂ : Ω) :
      ⟪RKHS.kerFun Hk u₁ v₁, RKHS.kerFun Hk u₂ v₂⟫_ℂ = k u₁ u₂ * ⟪v₁, v₂⟫_ℂ := by
    rw [← RKHS.kernel_inner, hkK, RKHS.scalarOpKernel_apply, inner_smul_left,
      show starRingEnd ℂ (k u₂ u₁) = k u₁ u₂ by simpa [RCLike.star_def] using hkH.apply u₁ u₂]
  rw [inner_sub_left, inner_sub_right, inner_sub_right, hkxy x y, hkxy z₀ y, hkxy x z₀,
    hkxy z₀ z₀, hz0_l y, hz0_r x, hz0_r z₀]; ring

private lemma norm_sum_kerFun_sub_zero_eq {m J : ℕ} {Ω : Set (Fin g → ℂ)}
    {k : (Fin g → ℂ) → (Fin g → ℂ) → ℂ} {kc : (Fin g → ℕ) → ℝ}
    (hk : IsNormalizedDiagHolomorphicKernelOn Ω k kc) {Hk : Type*} [NormedAddCommGroup Hk]
    [InnerProductSpace ℂ Hk] [CompleteSpace Hk] [RKHS ℂ Hk Ω (EuclideanSpace ℂ (Fin J))]
    (hkK : RKHS.kernel Hk =
      RKHS.scalarOpKernel (fun z w : Ω ↦ k z.1 w.1) (EuclideanSpace ℂ (Fin J)))
    (zΛ : Fin m → Ω) (w : Fin m × Fin J → ℂ) :
    let z₀ : Ω := ⟨0, hk.isDiagHolomorphicKernelOn.zero_mem⟩
    ‖∑ p : Fin m × Fin J, w p • (RKHS.kerFun Hk (zΛ p.1) (EuclideanSpace.single p.2 (1 : ℂ)) -
        RKHS.kerFun Hk z₀ (EuclideanSpace.single p.2 (1 : ℂ)))‖ =
      ‖∑ p : Fin m × Fin J, w p • lpBlockSingle J p.2
        (diagFeatureVec kc (fun a ↦ (hk.isDiagHolomorphicKernelOn.coeff_pos a).le) (zΛ p.1).1
          (hk.isDiagHolomorphicKernelOn.subset_diagConvDomain (zΛ p.1).2) - stdBasisVec 0)‖ := by
  intro z₀; let hkd := hk.isDiagHolomorphicKernelOn
  let feat (p : Fin m × Fin J) := diagFeatureVec kc (fun a ↦ (hkd.coeff_pos a).le)
    (zΛ p.1).1 (hkd.subset_diagConvDomain (zΛ p.1).2) - stdBasisVec 0
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.ofReal_inj,
    norm_sq_complex_eq_inner_self, norm_sq_complex_eq_inner_self, sum_inner,
    inner_sum_lpBlockSingle_eq feat Prod.snd w feat Prod.snd w]
  refine Finset.sum_congr rfl fun p _ ↦ (inner_sum _ _ _).trans <|
    Finset.sum_congr rfl fun q _ ↦ ?_
  rw [inner_smul_left, inner_smul_right, inner_kerFun_sub_zero hkK hkd.posSemidef.isHermitian z₀
    (fun z ↦ hk.eval_zero_left z.2) (fun z ↦ hk.eval_zero_right z.2),
    EuclideanSpace.inner_single_left, RCLike.star_def]
  dsimp only [EuclideanSpace.single]; rw [PiLp.single_apply, map_one, one_mul, show
    ⟪feat p, feat q⟫_ℂ = k (zΛ p.1).1 (zΛ q.1).1 - 1 by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, hkd.inner_diagFeatureVec (zΛ p.1).2
      (zΛ q.1).2, inner_diagFeatureVec_stdBasisVec_zero hk (zΛ p.1).2,
      ← inner_conj_symm (stdBasisVec 0), inner_diagFeatureVec_stdBasisVec_zero hk (zΛ q.1).2,
      inner_stdBasisVec_left, stdBasisVec_apply, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim,
      map_one]; ring]
  by_cases hpq : p.2 = q.2 <;> simp [hpq]; ring

private lemma projBlock_sum_lpBlockSingle_eq {ι : Type*} [Fintype ι] {J : ℕ}
    {K : Submodule ℂ (lp (fun _ : Fin g → ℕ ↦ ℂ) 2)} [K.HasOrthogonalProjection]
    (w : ι → ℂ) (i : ι → Fin J) (f : ι → lp (fun _ : Fin g → ℕ ↦ ℂ) 2) (hf : ∀ p, f p ∈ K) :
    projBlock J K.starProjection (∑ p : ι, w p • lpBlockSingle J (i p) (f p)) =
      ∑ p : ι, w p • lpBlockSingle J (i p) (f p) := by
  simp only [map_sum, map_smul]; refine Finset.sum_congr rfl fun p _ ↦ congrArg (w p • ·) <|
    PiLp.ext fun j ↦ by simp only [projBlock_apply, lpBlockSingle_apply]; split_ifs; exacts
      [Submodule.starProjection_eq_self_iff.mpr (hf p), map_zero _]

private lemma polyMultAdjoint_sum_diagFeatureVec {Ω : Set (Fin g → ℂ)}
    {k ℓ : (Fin g → ℂ) → (Fin g → ℂ) → ℂ} {kc ℓc : (Fin g → ℕ) → ℝ}
    (hkd : IsDiagHolomorphicKernelOn Ω k kc) (hℓd : IsDiagHolomorphicKernelOn Ω ℓ ℓc)
    {J m : ℕ} (F : Finset (Fin g → ℕ)) (c : (Fin g → ℕ) → Matrix (Fin J) (Fin J) ℂ)
    (M : (Fin g → ℕ) → ℝ) (hM : ∀ b ∈ F, 0 ≤ M b) (hbound : ∀ b ∈ F, ∀ a, kc a ≤ M b * ℓc (a + b))
    (zΛ : Fin m → Ω) (v : Fin m × Fin J → ℂ) :
    polyMultAdjoint kc ℓc hℓd.coeff_pos F c M hM hbound (∑ p : Fin m × Fin J,
      v p • lpBlockSingle J p.2 (diagFeatureVec ℓc (fun a ↦ (hℓd.coeff_pos a).le) (zΛ p.1).1
        (hℓd.subset_diagConvDomain (zΛ p.1).2))) =
      ∑ pi : (Fin m × Fin J) × Fin J,
        (v pi.1 * (∑ b ∈ F, (∏ j : Fin g, (zΛ pi.1.1).1 j ^ b j) • (c b)ᴴ)ᴴ pi.2 pi.1.2) •
          lpBlockSingle J pi.2 (diagFeatureVec kc (fun a ↦ (hkd.coeff_pos a).le)
            (zΛ pi.1.1).1 (hkd.subset_diagConvDomain (zΛ pi.1.1).2)) := by
  conv_rhs => rw [Fintype.sum_prod_type]
  simp only [map_sum, map_smul]; refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [polyMultAdjoint_lpBlockSingle_diagFeatureVec (fun a ↦ (hkd.coeff_pos a).le) hℓd.coeff_pos
    F c M hM hbound (hℓd.subset_diagConvDomain (zΛ p.1).2)
    (hkd.subset_diagConvDomain (zΛ p.1).2) p.2, Finset.smul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ smul_smul _ _ _

private lemma exists_coeffs_projBlock_spanSubspaceZero [NeZero g] {m J : ℕ}
    {Ω : Set (Fin g → ℂ)} {k : (Fin g → ℂ) → (Fin g → ℂ) → ℂ} {kc : (Fin g → ℕ) → ℝ}
    (hkd : IsDiagHolomorphicKernelOn Ω k kc) {Λ : Set (Fin g → ℂ)} [Finite Λ]
    (hΛ : ∀ x ∈ Λ, x ∈ Ω) (eΛ : Fin m ≃ Λ) (zΛ : Fin m → Ω) (hz : ∀ i, (zΛ i).1 = (eΛ i).1)
    (u : PiLp 2 (fun _ : Fin J ↦ lp (fun _ : Fin g → ℕ ↦ ℂ) 2)) :
    ∃ v : Fin m × Fin J → ℂ, projBlock J (spanSubspaceZero hkd 0 Λ hΛ).starProjection u =
      ∑ p : Fin m × Fin J, v p • lpBlockSingle J p.2 (diagFeatureVec kc
        (fun a ↦ (hkd.coeff_pos a).le) (zΛ p.1).1 (hkd.subset_diagConvDomain (zΛ p.1).2) -
          stdBasisVec 0) := by
  let feat (j : Fin m) := diagFeatureVec kc (fun a ↦ (hkd.coeff_pos a).le) (zΛ j).1
    (hkd.subset_diagConvDomain (zΛ j).2) - stdBasisVec 0
  have hsub : spanSubspaceZero hkd 0 Λ hΛ = Submodule.span ℂ (Set.range feat) := by
    rw [spanSubspaceZero_zero_eq]; congr 1; ext z
    exact ⟨fun ⟨y, hy⟩ ↦ ⟨eΛ.symm y, by simpa [feat, hz] using hy⟩,
      fun ⟨j, hj⟩ ↦ ⟨eΛ j, by simpa [feat, hz] using hj⟩⟩
  have hmem (i : Fin J) :
      (spanSubspaceZero hkd 0 Λ hΛ).starProjection (u i) ∈ Submodule.span ℂ (Set.range feat) :=
    hsub ▸ (spanSubspaceZero hkd 0 Λ hΛ).starProjection_apply_mem (u i)
  choose v_fn hv_fn using fun i : Fin J ↦ Finsupp.mem_span_range_iff_exists_finsupp.mp (hmem i)
  refine ⟨fun p ↦ v_fn p.2 p.1, PiLp.ext fun i ↦ ?_⟩
  rw [projBlock_apply, ← hv_fn i, Finsupp.sum_fintype _ _ (fun j ↦ zero_smul ℂ (feat j)),
    Fintype.sum_prod_type]
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
    lpBlockSingle_apply, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; rfl

/-- Base Pick-to-zero inequality (Eq. (5.108) (primalCP)): for a complete Pick pair `(k, ℓ)` of
normalized diagonal holomorphic kernels on `Ω` and any finite set `Λ ⊆ Ω`, compressing
`polyMultAdjoint` by `P^0_Λ, Q^0_Λ` has norm bounded by compression by `P_Λ, Q_Λ`. -/
theorem opNorm_projBlock_polyMultAdjoint_zero_le_of_isCompletePickPair [NeZero g]
    {Ω : Set (Fin g → ℂ)} {k ℓ : (Fin g → ℂ) → (Fin g → ℂ) → ℂ} {kc ℓc : (Fin g → ℕ) → ℝ}
    (hk : IsNormalizedDiagHolomorphicKernelOn Ω k kc)
    (hℓ : IsNormalizedDiagHolomorphicKernelOn Ω ℓ ℓc)
    (hcp : IsCompletePickPair (fun z w : Ω ↦ k z.1 w.1) (fun z w : Ω ↦ ℓ z.1 w.1))
    (J : ℕ) (F : Finset (Fin g → ℕ)) (c : (Fin g → ℕ) → Matrix (Fin J) (Fin J) ℂ)
    (M : (Fin g → ℕ) → ℝ) (hM : ∀ b ∈ F, 0 ≤ M b) (hbound : ∀ b ∈ F, ∀ a, kc a ≤ M b * ℓc (a + b))
    (Λ : Set (Fin g → ℂ)) [Finite Λ] (hΛ : ∀ x ∈ Λ, x ∈ Ω) :
    let hkd := hk.isDiagHolomorphicKernelOn; let hℓd := hℓ.isDiagHolomorphicKernelOn
    let T := polyMultAdjoint kc ℓc hℓd.coeff_pos F c M hM hbound
    ‖projBlock J (spanSubspaceZero hkd 0 Λ hΛ).starProjection ∘L T ∘L
        projBlock J (spanSubspaceZero hℓd 0 Λ hΛ).starProjection‖ ≤
      ‖projBlock J (spanSubspace hkd 0 Λ hΛ).starProjection ∘L T ∘L
        projBlock J (spanSubspace hℓd 0 Λ hΛ).starProjection‖ := by
  classical
  cases nonempty_fintype Λ; intro hkd hℓd T; refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let α : ℝ := ‖projBlock J (spanSubspace hkd 0 Λ hΛ).starProjection ∘L T ∘L
    projBlock J (spanSubspace hℓd 0 Λ hΛ).starProjection‖ + ε
  have hα : 0 < α := add_pos_of_nonneg_of_pos (norm_nonneg _) hε
  let m : ℕ := Fintype.card Λ; let eΛ : Fin m ≃ Λ := (Fintype.equivFin Λ).symm
  let zΛ : Fin m → Ω := fun i ↦ ⟨(eΛ i).1, hΛ _ (eΛ i).2⟩
  let Φ (z : Fin g → ℂ) : Matrix (Fin J) (Fin J) ℂ :=
    ∑ b ∈ F, (∏ j : Fin g, z j ^ b j) • (c b)ᴴ
  let W (i : Fin m) : Matrix (Fin J) (Fin J) ℂ := ((α⁻¹ : ℝ) : ℂ) • Φ (zΛ i).1
  let D := RKHS.pickMatrix (fun z w : Ω ↦ k z.1 w.1) (fun z w : Ω ↦ ℓ z.1 w.1) zΛ W
  have hD_psd : D.PosSemidef := by
    have hD_herm : D.IsHermitian := by
      ext ⟨i, a⟩ ⟨j, b⟩
      simp only [D, Matrix.conjTranspose_apply, RKHS.pickMatrix_apply, star_sub, star_mul,
        hℓd.posSemidef.isHermitian.apply (zΛ i) (zΛ j), Matrix.isHermitian_one.apply a b,
        hkd.posSemidef.isHermitian.apply (zΛ i) (zΛ j), show star ((W j * (W i)ᴴ) b a) =
          (W i * (W j)ᴴ) a b by rw [← Matrix.conjTranspose_apply, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose]]; ring
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hD_herm, fun v ↦ ?_⟩
    let u := ∑ p : Fin m × Fin J, v p • lpBlockSingle J p.2 (diagFeatureVec ℓc
      (fun a ↦ (hℓd.coeff_pos a).le) (zΛ p.1).1 (hℓd.subset_diagConvDomain (zΛ p.1).2))
    have hTu_eq := polyMultAdjoint_sum_diagFeatureVec hkd hℓd F c M hM hbound zΛ v
    have hTu_norm : ‖T u‖ ≤ α * ‖u‖ := by
      have hu_p : projBlock J (spanSubspace hℓd 0 Λ hΛ).starProjection u = u :=
        projBlock_sum_lpBlockSingle_eq v Prod.snd _ fun p ↦
          mem_spanSubspace_diagFeatureVec hℓd 0 hΛ (eΛ p.1).2
      have hTu_p : projBlock J (spanSubspace hkd 0 Λ hΛ).starProjection (T u) = T u :=
        hTu_eq.symm ▸ projBlock_sum_lpBlockSingle_eq _ Prod.snd _ fun pi :
          (Fin m × Fin J) × Fin J ↦ mem_spanSubspace_diagFeatureVec hkd 0 hΛ (eΛ pi.1.1).2
      rw [show T u = (projBlock J (spanSubspace hkd 0 Λ hΛ).starProjection ∘L T ∘L
          projBlock J (spanSubspace hℓd 0 Λ hΛ).starProjection) u by
        simp only [ContinuousLinearMap.comp_apply, hu_p, hTu_p]]
      exact ((projBlock J _ ∘L T ∘L projBlock J _).le_opNorm u).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hε.le) (norm_nonneg u))
    have hu_sq : ((‖u‖ ^ 2 : ℝ) : ℂ) = ∑ p : Fin m × Fin J, ∑ q : Fin m × Fin J, star (v p) *
        (ℓ (zΛ p.1).1 (zΛ q.1).1 * (1 : Matrix (Fin J) (Fin J) ℂ) p.2 q.2) * v q := by
      rw [norm_sq_complex_eq_inner_self, inner_sum_lpBlockSingle_eq]
      exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by
        rw [hℓd.inner_diagFeatureVec (zΛ p.1).2 (zΛ q.1).2]
        by_cases h : p.2 = q.2 <;> simp [h, Matrix.one_apply]
    have hTu_sq : ((‖T u‖ ^ 2 : ℝ) : ℂ) = ∑ p : Fin m × Fin J, ∑ q : Fin m × Fin J, star (v p) *
        (k (zΛ p.1).1 (zΛ q.1).1 * (Φ (zΛ p.1).1 * (Φ (zΛ q.1).1)ᴴ) p.2 q.2) * v q := by
      rw [hTu_eq, norm_sq_complex_eq_inner_self, inner_sum_lpBlockSingle_eq,
        Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun p _ ↦ (Finset.sum_comm.trans
        (Fintype.sum_prod_type _)).trans (Finset.sum_congr rfl fun q _ ↦ ?_)
      simp only [hkd.inner_diagFeatureVec (zΛ p.1).2 (zΛ q.1).2, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul,
        star_mul, Matrix.conjTranspose_apply, Complex.star_def, starRingEnd_self_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hquad : star v ⬝ᵥ D.mulVec v = ((‖u‖ ^ 2 - (α⁻¹) ^ 2 * ‖T u‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sub, Complex.ofReal_mul, hu_sq, hTu_sq]; simp only [dotProduct,
        Matrix.mulVec, Pi.star_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      dsimp only [D]; rw [RKHS.pickMatrix_apply]; simp only [W, Matrix.conjTranspose_smul,
        Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.smul_apply, smul_eq_mul]; push_cast; ring
    rw [hquad, ← RCLike.ofReal_eq_complex_ofReal, RCLike.ofReal_nonneg, ← mul_pow]
    exact sub_nonneg.mpr <| pow_le_pow_left₀ (by positivity)
      ((inv_mul_le_iff₀ hα).mpr hTu_norm) 2
  obtain ⟨Φ_ext, hΦ_psd, hΦ_int⟩ := (RKHS.isCompletePickPair_iff.mp hcp).2.2 m J zΛ W hD_psd
  let Kk := RKHS.scalarOpKernel (fun z w : Ω ↦ k z.1 w.1) (EuclideanSpace ℂ (Fin J))
  let Kℓ := RKHS.scalarOpKernel (fun z w : Ω ↦ ℓ z.1 w.1) (EuclideanSpace ℂ (Fin J))
  let _ : Fact Kk.PosSemidef := ⟨RKHS.posSemidef_scalarOpKernel hkd.posSemidef⟩
  let _ : Fact Kℓ.PosSemidef := ⟨RKHS.posSemidef_scalarOpKernel hℓd.posSemidef⟩
  let Hk := RKHS.OfKernel Kk; let Hℓ := RKHS.OfKernel Kℓ
  obtain ⟨T_ext, hT_ext_norm, hT_ext_ker⟩ := (RKHS.isContractiveMultiplier_iff_exists_adjoint
    (Hk := Hk) (Hℓ := Hℓ) RKHS.OfKernel.kernel_ofKernel RKHS.OfKernel.kernel_ofKernel
    (fun z : Ω ↦ (Φ_ext z).toEuclideanLin.toContinuousLinearMap)).mp
    ((RKHS.isContractiveMultiplier_iff_posSemidef (Hk := Hk) (Hℓ := Hℓ)
      RKHS.OfKernel.kernel_ofKernel RKHS.OfKernel.kernel_ofKernel _).mpr
      ((RKHS.posSemidef_matrixMultiplierDefect_iff _ _ _).mp hΦ_psd))
  let z₀ : Ω := ⟨0, hkd.zero_mem⟩
  let S₀ : Submodule ℂ Hk := LinearMap.range (RKHS.kerFun Hk z₀).toLinearMap
  let _ : FiniteDimensional ℂ S₀ := Module.Finite.range _
  let T₀ : Hℓ →L[ℂ] Hk := S₀ᗮ.starProjection ∘L T_ext
  have hT₀_norm : ‖T₀‖ ≤ 1 := (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
    (mul_le_of_le_one_left (norm_nonneg _) (Submodule.starProjection_norm_le _)).trans hT_ext_norm
  have hS₀_proj (y : Ω) (v : EuclideanSpace ℂ (Fin J)) :
      S₀ᗮ.starProjection (RKHS.kerFun Hk y v) = RKHS.kerFun Hk y v - RKHS.kerFun Hk z₀ v := by
    rw [Submodule.starProjection_orthogonal_val]; congr 1
    refine Submodule.eq_starProjection_of_mem_orthogonal (K := S₀) ⟨v, rfl⟩ ?_
    rw [Submodule.mem_orthogonal]; rintro _ ⟨u', rfl⟩
    rw [inner_sub_right, ContinuousLinearMap.coe_coe, ← RKHS.kernel_inner, ← RKHS.kernel_inner,
      RKHS.OfKernel.kernel_ofKernel, RKHS.scalarOpKernel_apply, RKHS.scalarOpKernel_apply,
      hk.eval_zero_right y.2, hk.eval_zero_right z₀.2, one_smul, sub_self]
  refine ContinuousLinearMap.opNorm_le_bound _ hα.le fun u ↦ ?_
  let Q₀ := spanSubspaceZero hkd 0 Λ hΛ
  let u₀ := projBlock J (spanSubspaceZero hℓd 0 Λ hΛ).starProjection u
  let y₀ := projBlock J Q₀.starProjection (T u₀); change ‖y₀‖ ≤ α * ‖u‖
  obtain ⟨v, hu₀_eq⟩ := exists_coeffs_projBlock_spanSubspaceZero hℓd hΛ eΛ zΛ (fun _ ↦ rfl) u
  obtain ⟨w, hy₀_eq⟩ := exists_coeffs_projBlock_spanSubspaceZero hkd hΛ eΛ zΛ (fun _ ↦ rfl) (T u₀)
  let f_ℓ : Hℓ := ∑ p : Fin m × Fin J, v p • (RKHS.kerFun Hℓ (zΛ p.1)
    (EuclideanSpace.single p.2 (1 : ℂ)) - RKHS.kerFun Hℓ z₀ (EuclideanSpace.single p.2 (1 : ℂ)))
  let g_k : Hk := ∑ q : Fin m × Fin J, w q • (RKHS.kerFun Hk (zΛ q.1)
    (EuclideanSpace.single q.2 (1 : ℂ)) - RKHS.kerFun Hk z₀ (EuclideanSpace.single q.2 (1 : ℂ)))
  have hy₀_sq : ((‖y₀‖ ^ 2 : ℝ) : ℂ) = ⟪y₀, T u₀⟫_ℂ := by
    rw [norm_sq_complex_eq_inner_self]; simp only [y₀, PiLp.inner_apply, projBlock_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [← Submodule.inner_starProjection_left_eq_right,
        Submodule.starProjection_eq_self_iff.mpr (Q₀.starProjection_apply_mem _)]
  have hinner_eq : ⟪y₀, T u₀⟫_ℂ = (α : ℂ) * ⟪g_k, T₀ f_ℓ⟫_ℂ := by
    have hu₀_diff : u₀ = (∑ p : Fin m × Fin J, v p • lpBlockSingle J p.2 (diagFeatureVec ℓc
        (fun a ↦ (hℓd.coeff_pos a).le) (zΛ p.1).1 (hℓd.subset_diagConvDomain (zΛ p.1).2))) -
        ∑ p : Fin m × Fin J, v p • lpBlockSingle J p.2 (stdBasisVec 0) := by
      dsimp only [u₀]; rw [hu₀_eq]; simp only [← Finset.sum_sub_distrib, smul_sub, map_sub]
    have h0 :
        ⟪y₀, T (∑ p : Fin m × Fin J, v p • lpBlockSingle J p.2 (stdBasisVec 0))⟫_ℂ = 0 := by
      dsimp only [y₀, Q₀]; rw [hy₀_eq, map_sum, inner_sum]; simp_rw [sum_inner]
      refine Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun q _ ↦ ?_
      rw [map_smul, inner_smul_right, inner_smul_left, inner_lpBlockSingle_left,
        polyMultAdjoint_apply]
      simp only [inner_sum, inner_smul_right, lpBlockSingle_apply]
      refine mul_eq_zero_of_right _ <| mul_eq_zero_of_right _ <| Finset.sum_eq_zero fun b _ ↦
        Finset.sum_eq_zero fun j' _ ↦ ?_
      by_cases hb : b = p.2; swap; · simp [hb]
      simp only [hb, ↓reduceIte, monomialShiftAdjoint_stdBasisVec_zero]
      split_ifs; swap; · simp
      rw [inner_sub_left, inner_smul_right, inner_smul_right,
        inner_diagFeatureVec_stdBasisVec_zero hk (zΛ q.1).2, inner_stdBasisVec_left]
      simp [stdBasisVec_apply]
    trans ∑ q : Fin m × Fin J, ∑ p : Fin m × Fin J,
        star (w q) * v p * ((Φ (zΛ p.1).1)ᴴ q.2 p.2) * (k (zΛ q.1).1 (zΛ p.1).1 - 1)
    · rw [hu₀_diff, map_sub, inner_sub_right, h0, sub_zero]; dsimp only [y₀, Q₀]
      rw [hy₀_eq, polyMultAdjoint_sum_diagFeatureVec hkd hℓd F c M hM hbound zΛ v,
        inner_sum_lpBlockSingle_eq]
      refine Finset.sum_congr rfl fun q _ ↦ (Fintype.sum_prod_type _).trans <|
        Finset.sum_congr rfl fun p _ ↦ ?_
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, inner_sub_left,
        hkd.inner_diagFeatureVec (zΛ q.1).2 (zΛ p.1).2, ← inner_conj_symm (stdBasisVec 0),
        inner_diagFeatureVec_stdBasisVec_zero hk (zΛ p.1).2, map_one]
      dsimp only [Φ]; ring
    · symm; simp only [g_k, f_ℓ, map_sum, map_smul, T₀, ContinuousLinearMap.comp_apply, map_sub,
        hT_ext_ker, hS₀_proj, sub_self, sub_zero, sum_inner, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [inner_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [inner_smul_left, inner_smul_right, RCLike.star_def,
        inner_kerFun_sub_zero (Hk := Hk) RKHS.OfKernel.kernel_ofKernel hkd.posSemidef.isHermitian
          z₀ (fun z ↦ hk.eval_zero_left z.2) (fun z ↦ hk.eval_zero_right z.2),
        ContinuousLinearMap.adjoint_inner_right, hΦ_int p.1,
        LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply,
        EuclideanSpace.inner_single_right, one_mul, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct]
      dsimp only [EuclideanSpace.single]; simp only [W, Matrix.smul_apply, smul_eq_mul,
        PiLp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, map_mul, Complex.conj_ofReal, Matrix.conjTranspose_apply, Complex.star_def]
      have hαc : (α : ℂ) * ((α⁻¹ : ℝ) : ℂ) = 1 := by exact_mod_cast mul_inv_cancel₀ hα.ne'
      linear_combination starRingEnd ℂ (w q) * v p * (k (zΛ q.1).1 (zΛ p.1).1 - 1) *
        starRingEnd ℂ (Φ (zΛ p.1).1 p.2 q.2) * hαc
  have hsq_le : ‖y₀‖ ^ 2 ≤ α * ‖y₀‖ * ‖u‖ := by
    have h := congrArg norm hy₀_sq; rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _),
      hinner_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hα.le] at h
    rw [h, mul_assoc]; refine mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans <|
      (mul_le_mul_of_nonneg_left ((T₀.le_opNorm f_ℓ).trans
        (mul_le_of_le_one_left (norm_nonneg _) hT₀_norm)) (norm_nonneg _)).trans ?_) hα.le
    dsimp only [y₀, Q₀]
    rw [norm_sum_kerFun_sub_zero_eq hk RKHS.OfKernel.kernel_ofKernel zΛ w, ← hy₀_eq,
      norm_sum_kerFun_sub_zero_eq hℓ RKHS.OfKernel.kernel_ofKernel zΛ v, ← hu₀_eq]
    exact mul_le_mul_of_nonneg_left (((projBlock J _).le_opNorm u).trans <| mul_le_of_le_one_left
      (norm_nonneg u) ((opNorm_projBlock_le J _).trans (Submodule.starProjection_norm_le _)))
      (norm_nonneg _)
  by_cases hy0 : ‖y₀‖ = 0
  exacts [by rw [hy0]; exact mul_nonneg hα.le (norm_nonneg u),
    by nlinarith [lt_of_le_of_ne (norm_nonneg y₀) (Ne.symm hy0)]]

/-! ### 4. Inductive Curve Limit and Direct Passage -/

/-- Inductive Pick-to-zero norm inequality along curve limits: for all `m : ℕ` and all finite
`Λ ⊆ Ω \ {0}`, compressing `polyMultAdjoint` by `P^0_{m, Λ}, Q^0_{m, Λ}` has norm bounded by
compression by `P_{m, Λ}, Q_{m, Λ}`. -/
theorem opNorm_projBlock_polyMultAdjoint_spanSubspace_zero_le [NeZero g]
    {Ω : Set (Fin g → ℂ)} {k ℓ : (Fin g → ℂ) → (Fin g → ℂ) → ℂ} {kc ℓc : (Fin g → ℕ) → ℝ}
    (hk : IsNormalizedDiagHolomorphicKernelOn Ω k kc)
    (hℓ : IsNormalizedDiagHolomorphicKernelOn Ω ℓ ℓc)
    (hcp : IsCompletePickPair (fun z w : Ω ↦ k z.1 w.1) (fun z w : Ω ↦ ℓ z.1 w.1))
    (J : ℕ) (F : Finset (Fin g → ℕ)) (c : (Fin g → ℕ) → Matrix (Fin J) (Fin J) ℂ)
    (M : (Fin g → ℕ) → ℝ) (hM : ∀ b ∈ F, 0 ≤ M b) (hbound : ∀ b ∈ F, ∀ a, kc a ≤ M b * ℓc (a + b))
    (m : ℕ) (Λ : Set (Fin g → ℂ)) [Finite Λ] (hΛ : ∀ x ∈ Λ, x ∈ Ω) (hΛ0 : ∀ x ∈ Λ, x ≠ 0) :
    let hkd := hk.isDiagHolomorphicKernelOn; let hℓd := hℓ.isDiagHolomorphicKernelOn
    let T := polyMultAdjoint kc ℓc hℓd.coeff_pos F c M hM hbound
    ‖projBlock J (spanSubspaceZero hkd m Λ hΛ).starProjection ∘L T ∘L
        projBlock J (spanSubspaceZero hℓd m Λ hΛ).starProjection‖ ≤
      ‖projBlock J (spanSubspace hkd m Λ hΛ).starProjection ∘L T ∘L
        projBlock J (spanSubspace hℓd m Λ hΛ).starProjection‖ := by
  intro hkd hℓd T; induction m generalizing Λ with
  | zero => exact opNorm_projBlock_polyMultAdjoint_zero_le_of_isCompletePickPair hk hℓ hcp J F c M
              hM hbound Λ hΛ
  | succ m ih =>
    obtain ⟨δ, hδ, v, hvΩ, hv0, _, _, hall⟩ :=
      exists_curve_tendsto_spanProjection_forall hkd.isOpen hkd.zero_mem m hΛ hΛ0
    obtain ⟨hlim_k, hlim_k0⟩ := hall hk; obtain ⟨hlim_ℓ, hlim_ℓ0⟩ := hall hℓ
    have : (𝓝[Set.Ioi (0 : ℝ)] 0).NeBot := nhdsWithin_Ioi_neBot le_rfl
    refine le_of_tendsto_of_tendsto ((tendsto_projBlock J hlim_k0).mul (tendsto_const_nhds.mul
      (tendsto_projBlock J hlim_ℓ0))).norm ((tendsto_projBlock J hlim_k).mul
        (tendsto_const_nhds.mul (tendsto_projBlock J hlim_ℓ))).norm ?_
    filter_upwards [Ioc_mem_nhdsGT hδ] with t ht; simp only [ht, ↓reduceDIte]
    exact ih (insert (v t) Λ)
      (fun x hx ↦ (Set.mem_insert_iff.mp hx).elim (fun h ↦ h ▸ hvΩ t ht) (hΛ x))
      (fun x hx ↦ (Set.mem_insert_iff.mp hx).elim (fun h ↦ h ▸ hv0 t ht) (hΛ0 x))

/-- Direct passage from complete Pick to complete Carathéodory for normalized diagonal
holomorphic kernel pairs. -/
theorem isCompleteCaratheodoryPair_of_isCompletePickPair_normalized {Ω : Set (Fin g → ℂ)}
    {k ℓ : (Fin g → ℂ) → (Fin g → ℂ) → ℂ} {kc ℓc : (Fin g → ℕ) → ℝ}
    (hk : IsNormalizedDiagHolomorphicKernelOn Ω k kc)
    (hℓ : IsNormalizedDiagHolomorphicKernelOn Ω ℓ ℓc)
    (hcp : IsCompletePickPair (fun z w : Ω ↦ k z.1 w.1) (fun z w : Ω ↦ ℓ z.1 w.1)) :
    IsCompleteCaratheodoryPair (Ω := Ω) k ℓ kc ℓc := by
  have hkd := hk.isDiagHolomorphicKernelOn; have hℓd := hℓ.isDiagHolomorphicKernelOn
  rw [isCompleteCaratheodoryPair_iff_hasMatrixCompleteCaratheodory hkd hℓd]
  by_cases hg0 : g = 0
  · subst hg0; rw [hasMatrixCompleteCaratheodory_def]
    refine fun J _ F hF c _ ↦ ⟨c, fun _ _ ↦ rfl, fun G ↦ ?_⟩
    by_cases hG : G.Nonempty
    · obtain ⟨a, _⟩ := hG; have h0F := zero_mem_of_isCoinvariant hF
      rwa [show G = F from Finset.ext fun x ↦ ⟨fun _ ↦ by rwa [Subsingleton.elim x 0],
        fun _ ↦ by rwa [Subsingleton.elim x a]⟩]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hG]
      exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
        simp [show x = 0 by ext ⟨⟨a, ha⟩, _⟩; exact (Finset.notMem_empty a ha).elim]
  · have : NeZero g := ⟨hg0⟩
    rw [← hasGradedLexOneStepCaratheodory_iff_hasMatrixCompleteCaratheodory hkd.coeff_pos
      hℓd.coeff_pos]; intro J _ n c hC
    choose M_fn hM_pos hbound using monomial_coeff_le_of_isCompletePickPair hkd hℓd hcp
    let F := gradedLexInitial g n
    let Fp := (Finset.range (n + 1)).image (fun j ↦ gradedLexEnum g (j + 1))
    have hemp : ∀ x ∈ (∅ : Set (Fin g → ℂ)), x ∈ Ω := fun _ h ↦ h.elim
    have hM_nn : ∀ b ∈ F, 0 ≤ M_fn b := fun b _ ↦ (hM_pos b).le
    have hS_eq := congrArg monomialSpanSubspace (image_Icc_one_succ_gradedLexEnum g n)
    have hFp_norm := ((opNorm_projBlock_polyMultAdjoint_spanSubspace_zero_le hk hℓ hcp J F c M_fn
      hM_nn (fun b _ ↦ hbound b) (n + 1) ∅ hemp fun _ h ↦ h.elim).trans_eq
      (by rw [starProjection_congr (spanSubspace_succ_empty_eq hkd n hemp),
        starProjection_congr (spanSubspace_succ_empty_eq hℓd n hemp),
        opNorm_projBlock_polyMultAdjoint_monomial_eq hℓd.coeff_pos F F c M_fn hM_nn
          (fun b _ ↦ hbound b) fun a _ b hb _ ↦
            (isCoinvariant_gradedLexInitial g n).sub_mem hb a])).trans hC
    rwa [starProjection_congr ((spanSubspaceZero_succ_empty_eq hkd n hemp).trans hS_eq),
      starProjection_congr ((spanSubspaceZero_succ_empty_eq hℓd n hemp).trans hS_eq),
      opNorm_projBlock_polyMultAdjoint_monomial_eq hℓd.coeff_pos F Fp c M_fn hM_nn
        (fun b _ ↦ hbound b) fun a ha b hb hab ↦ sub_mem_gradedLexInitial ha hb hab]
      at hFp_norm

/-- Direct passage from complete Pick to complete Carathéodory for general (unnormalized) diagonal
holomorphic kernel pairs. -/
theorem isCompleteCaratheodoryPair_of_isCompletePickPair {Ω : Set (Fin g → ℂ)}
    {k ℓ : (Fin g → ℂ) → (Fin g → ℂ) → ℂ} {kc ℓc : (Fin g → ℕ) → ℝ}
    (hk : IsDiagHolomorphicKernelOn Ω k kc) (hℓ : IsDiagHolomorphicKernelOn Ω ℓ ℓc)
    (hcp : IsCompletePickPair (fun z w : Ω ↦ k z.1 w.1) (fun z w : Ω ↦ ℓ z.1 w.1)) :
    IsCompleteCaratheodoryPair (Ω := Ω) k ℓ kc ℓc := by
  have hcc_norm := isCompleteCaratheodoryPair_of_isCompletePickPair_normalized hk.normalize
    hℓ.normalize (isCompletePickPair_normalize hk hℓ hcp)
  rwa [isCompleteCaratheodoryPair_iff_hasMatrixCompleteCaratheodory
      hk.normalize.isDiagHolomorphicKernelOn hℓ.normalize.isDiagHolomorphicKernelOn,
    hasMatrixCompleteCaratheodory_normalize_iff hk.coeff_pos hℓ.coeff_pos,
    ← isCompleteCaratheodoryPair_iff_hasMatrixCompleteCaratheodory hk hℓ] at hcc_norm

end Papers.arxiv_2405_16319
