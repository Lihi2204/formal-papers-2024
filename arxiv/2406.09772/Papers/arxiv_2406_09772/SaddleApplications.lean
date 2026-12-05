module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingrong Wei, Long Chen, "Accelerated
   Over-Relaxation Heavy-Ball Method: Achieving Global Accelerated Convergence with Broad
   Generalization", arXiv:2406.09772 (v2), https://arxiv.org/abs/2406.09772v2. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_09772.CompositeAOR
public import Papers.arxiv_2406_09772.NonStrongAOR
public import Papers.arxiv_2406_09772.SaddleAOR
public import Papers.arxiv_2406_09772.SaddleImplicitAOR
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Convex.Conjugate
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Saddle-Point Applications (ERM & MSPBE) and Multi-Dimensional Benchmarks

Formalization of Section 4.3 (`eq:MSPBE`) and Appendix B.4 (`app:saddle`, `eq: comp opt form`,
`eq: saddle form`) of Jingrong Wei and Long Chen (`arXiv:2406.09772`, staged revision
`arXiv:2406.09772v2`), together with concrete
`EuclideanSpace ℝ (Fin 2)` benchmarks under standard Lean axioms.

## Main declarations
- **ERM (App. B.4)**: `ermPrimalObj`, `erm_inner_sub_le_of_fenchelConjugate`,
  `iSup_saddleLagrangian_eq_ermPrimalObj`, `isMinOn_ermPrimalObj_of_isSaddlePointOn`.
- **MSPBE (Sec. 4.3 & App. B.4)**: `mspbePrimalObj`, `mspbeDualPot`, `mspbeDualGrad`,
  `saddleLagrangian_mspbe_eq`, `hasFDerivAt_mspbeDualPot`, `strongConvexOn_mspbeDualPot`,
  `hasLipschitzGrad_mspbeDualPot_norm`, `hasLipschitzGrad_mspbeDualPot`,
  `saddleLagrangian_mspbe_eq_sub_quad`, `mspbe_dual_unique_max`, `isSaddlePointOn_mspbe_iff`,
  `mspbe_aorhb_saddle_convergence`, `mspbe_aorhb_saddleI_convergence`.
- **2D benchmarks**: `euclidean2_anisotropic_aorhb_convergence`,
  `euclidean2_nonstrong_aorhb0_convergence`, `euclidean2_lasso_composite_convergence`,
  `exists_euclidean2_skew_monotoneFlow_example`, `euclidean2_mspbe_saddle_convergence`.

## Source correspondence
- App. B.4 (Eqs. (32)–(33), L1242–1253): ERM Fenchel saddle reformulation.
- Sec. 4.3 & App. B.4 (Eq. (29), L735–745, L1255–1265): MSPBE saddle reformulation and rates.
-/

@[expose] public section
noncomputable section
open Filter Set Topology
open scoped InnerProductSpace
namespace Papers.arxiv_2406_09772

/-! ### 1. Regularized empirical risk minimization (`eq: comp opt form` & `eq: saddle form`) -/
section ERMDefs
variable {U P : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
/-- Primal objective `g (B u) + f u` of regularized empirical risk minimization. -/
def ermPrimalObj (f : U → ℝ) (g : P → ℝ) (B : U →L[ℝ] P) (u : U) : ℝ := g (B u) + f u
/-- Definitional formula for `ermPrimalObj`. -/
theorem ermPrimalObj_def (f : U → ℝ) (g : P → ℝ) (B : U →L[ℝ] P) :
    ermPrimalObj f g B = fun u ↦ g (B u) + f u := rfl
@[simp, grind =] theorem ermPrimalObj_apply (f : U → ℝ) (g : P → ℝ) (B : U →L[ℝ] P) (u : U) :
    ermPrimalObj f g B u = g (B u) + f u := rfl
end ERMDefs

section ERMDuality
variable {U P : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup P] [InnerProductSpace ℝ P]
/-- Fenchel–Young bound `⟪B u, p⟫_ℝ - gStar p ≤ g (B u)` when `g` is the conjugate of `gStar`. -/
theorem erm_inner_sub_le_of_fenchelConjugate {g gStar : P → ℝ} (B : U →L[ℝ] P) (u : U)
    (hg : ∀ y, (g y : EReal) = TauCeti.fenchelConjugate (innerₗ P) (fun p ↦ (gStar p : EReal)) y)
    (p : P) : ⟪B u, p⟫_ℝ - gStar p ≤ g (B u) := by
  have hfy := TauCeti.sub_le_fenchelConjugate (innerₗ P) (fun q ↦ (gStar q : EReal)) p (B u)
  rwa [← hg (B u), innerₗ_apply_apply, real_inner_comm (B u) p, ← EReal.coe_sub,
    EReal.coe_le_coe_iff] at hfy
/-- Dual maximization identity recovering `ermPrimalObj f g B u` as the `EReal` supremum of
`saddleLagrangian f gStar B u`. -/
theorem iSup_saddleLagrangian_eq_ermPrimalObj (f : U → ℝ) {g gStar : P → ℝ} (B : U →L[ℝ] P) (u : U)
    (hg : ∀ y, (g y : EReal) = TauCeti.fenchelConjugate (innerₗ P) (fun p ↦ (gStar p : EReal)) y) :
    (⨆ p : P, ((saddleLagrangian f gStar B u p : ℝ) : EReal)) =
      ((ermPrimalObj f g B u : ℝ) : EReal) := by
  set S : EReal := ⨆ p : P, ((saddleLagrangian f gStar B u p : ℝ) : EReal)
  have hub : S ≤ ((ermPrimalObj f g B u : ℝ) : EReal) := iSup_le fun p ↦ EReal.coe_le_coe_iff.mpr <|
    by rw [saddleLagrangian_apply, ermPrimalObj_apply]
       linarith [erm_inner_sub_le_of_fenchelConjugate B u hg p]
  refine le_antisymm hub ?_
  have hbot : S ≠ ⊥ := fun h ↦ EReal.coe_ne_bot _ <| le_bot_iff.mp <|
    (le_iSup (fun p : P ↦ ((saddleLagrangian f gStar B u p : ℝ) : EReal)) 0).trans_eq h
  have hS : (S.toReal : EReal) = S := EReal.coe_toReal
    (fun h ↦ EReal.coe_ne_top _ (top_le_iff.mp (h.symm.trans_le hub))) hbot
  have hconj : (g (B u) : EReal) ≤ ((S.toReal - f u : ℝ) : EReal) := by
    rw [hg (B u)]; refine TauCeti.fenchelConjugate_le (innerₗ P) fun p ↦ ?_
    have hp : saddleLagrangian f gStar B u p ≤ S.toReal := EReal.coe_le_coe_iff.mp <|
      (le_iSup (fun q : P ↦ ((saddleLagrangian f gStar B u q : ℝ) : EReal)) p).trans_eq hS.symm
    rw [saddleLagrangian_apply] at hp
    rw [innerₗ_apply_apply, real_inner_comm (B u) p, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    linarith
  rw [EReal.coe_le_coe_iff] at hconj; rw [← hS, EReal.coe_le_coe_iff, ermPrimalObj_apply]; linarith
/-- Every saddle point of `saddleLagrangian f gStar B` minimizes `ermPrimalObj f g B` on `univ`
with zero duality gap. -/
theorem isMinOn_ermPrimalObj_of_isSaddlePointOn {f : U → ℝ} {g gStar : P → ℝ} {B : U →L[ℝ] P}
    {uStar : U} {pStar : P}
    (hg : ∀ y, (g y : EReal) = TauCeti.fenchelConjugate (innerₗ P) (fun p ↦ (gStar p : EReal)) y)
    (hsad : IsSaddlePointOn univ univ (saddleLagrangian f gStar B) uStar pStar) :
    IsMinOn (ermPrimalObj f g B) univ uStar ∧
      saddleLagrangian f gStar B uStar pStar = ermPrimalObj f g B uStar := by
  have hub : ∀ u, saddleLagrangian f gStar B u pStar ≤ ermPrimalObj f g B u := fun u ↦ by
    rw [saddleLagrangian_apply, ermPrimalObj_apply]
    linarith [erm_inner_sub_le_of_fenchelConjugate B u hg pStar]
  have hge : ermPrimalObj f g B uStar ≤ saddleLagrangian f gStar B uStar pStar :=
    EReal.coe_le_coe_iff.mp <| (iSup_saddleLagrangian_eq_ermPrimalObj f B uStar hg).symm.trans_le <|
      iSup_le fun p ↦ EReal.coe_le_coe_iff.mpr (hsad uStar (mem_univ _) p (mem_univ _))
  have hval := le_antisymm (hub uStar) hge
  exact ⟨fun u _ ↦ hval.symm.trans_le ((hsad u (mem_univ u) pStar (mem_univ pStar)).trans (hub u)),
    hval⟩
end ERMDuality

/-! ### 2. Mean squared projected Bellman error (`eq:MSPBE`, Section 4.3 & Appendix B.4) -/
private lemma strongConvexOn_half_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] : StrongConvexOn univ 1 (fun u : E ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2) := by
  rw [show (fun u : E ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2) = quadObj (.id ℝ E) 0 0 by ext u; simp [quadObj_def]]
  exact strongConvexOn_quadObj (fun _ _ ↦ rfl) (fun v ↦ by simp) 0 0
private lemma hasLipschitzGrad_half_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] : TauCeti.HasLipschitzGrad 1 (fun u : E ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2) id :=
  TauCeti.hasLipschitzGrad_iff.mpr ⟨zero_le_one,
    fun u ↦ by simpa [one_div] using hasFDerivAt_half_norm_sq u, fun u v ↦ by simp⟩
private lemma linear_zero_of_quad_nonneg (a d : ℝ) (h : ∀ t : ℝ, 0 ≤ t * a + t ^ 2 * d) :
    a = 0 := by
  let M : ℝ := |d| + 1; have hM : 0 < M := by dsimp [M]; positivity
  have h2 : (-a / (2 * M)) ^ 2 * d ≤ (-a / (2 * M)) ^ 2 * M :=
    mul_le_mul_of_nonneg_left (by dsimp [M]; linarith [le_abs_self d]) (sq_nonneg _)
  have hid : 4 * M * ((-a / (2 * M)) * a + (-a / (2 * M)) ^ 2 * M) = -(a ^ 2) := by
    field_simp [hM.ne']; ring
  have hmul := mul_le_mul_of_nonneg_left
    ((h (-a / (2 * M))).trans (add_le_add_right h2 _)) (by positivity : 0 ≤ 4 * M)
  rw [mul_zero, hid] at hmul; exact sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg a))

section MSPBEDefs
variable {U P : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup P] [InnerProductSpace ℝ P]
/-- Primal regularized MSPBE objective `(1 / 2) * ⟪Cinv (B u - b), B u - b⟫_ℝ + (1 / 2) * ‖u‖ ^ 2`.
-/
def mspbePrimalObj (B : U →L[ℝ] P) (Cinv : P →L[ℝ] P) (b : P) (u : U) : ℝ :=
  (1 / 2 : ℝ) * ⟪Cinv (B u - b), B u - b⟫_ℝ + (1 / 2 : ℝ) * ‖u‖ ^ 2
/-- Definitional formula for `mspbePrimalObj`. -/
theorem mspbePrimalObj_def (B : U →L[ℝ] P) (Cinv : P →L[ℝ] P) (b : P) : mspbePrimalObj B Cinv b =
    fun u ↦ (1 / 2 : ℝ) * ⟪Cinv (B u - b), B u - b⟫_ℝ + (1 / 2 : ℝ) * ‖u‖ ^ 2 := rfl
@[simp, grind =] theorem mspbePrimalObj_apply (B : U →L[ℝ] P) (Cinv : P →L[ℝ] P) (b : P) (u : U) :
    mspbePrimalObj B Cinv b u =
      (1 / 2 : ℝ) * ⟪Cinv (B u - b), B u - b⟫_ℝ + (1 / 2 : ℝ) * ‖u‖ ^ 2 := rfl
/-- Dual quadratic potential `(1 / 2) * ⟪C p, p⟫_ℝ + ⟪b, p⟫_ℝ` in the MSPBE saddle problem. -/
def mspbeDualPot (C : P →L[ℝ] P) (b : P) (p : P) : ℝ := (1 / 2 : ℝ) * ⟪C p, p⟫_ℝ + ⟪b, p⟫_ℝ
/-- Definitional formula for `mspbeDualPot`. -/
theorem mspbeDualPot_def (C : P →L[ℝ] P) (b : P) :
    mspbeDualPot C b = fun p ↦ (1 / 2 : ℝ) * ⟪C p, p⟫_ℝ + ⟪b, p⟫_ℝ := rfl
@[simp, grind =] theorem mspbeDualPot_apply (C : P →L[ℝ] P) (b : P) (p : P) :
    mspbeDualPot C b p = (1 / 2 : ℝ) * ⟪C p, p⟫_ℝ + ⟪b, p⟫_ℝ := rfl
/-- Gradient `C p + b` of `mspbeDualPot C b` for symmetric `C`. -/
def mspbeDualGrad (C : P →L[ℝ] P) (b : P) (p : P) : P := C p + b
/-- Definitional formula for `mspbeDualGrad`. -/
theorem mspbeDualGrad_def (C : P →L[ℝ] P) (b : P) : mspbeDualGrad C b = fun p ↦ C p + b := rfl
@[simp, grind =] theorem mspbeDualGrad_apply (C : P →L[ℝ] P) (b : P) (p : P) :
    mspbeDualGrad C b p = C p + b := rfl
/-- Explicit expansion of the MSPBE saddle-point Lagrangian. -/
theorem saddleLagrangian_mspbe_eq (B : U →L[ℝ] P) (C : P →L[ℝ] P) (b : P) (u : U) (p : P) :
    saddleLagrangian (fun x : U ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) (mspbeDualPot C b) B u p =
      (1 / 2 : ℝ) * ‖u‖ ^ 2 - (1 / 2 : ℝ) * ⟪C p, p⟫_ℝ - ⟪b, p⟫_ℝ + ⟪B u, p⟫_ℝ := by
  simp only [saddleLagrangian_apply, mspbeDualPot_apply]; ring
/-- Fréchet derivative of `mspbeDualPot C b` when `C` is symmetric. -/
theorem hasFDerivAt_mspbeDualPot {C : P →L[ℝ] P} (hCsym : ∀ p q : P, ⟪C p, q⟫_ℝ = ⟪p, C q⟫_ℝ)
    (b : P) (p : P) : HasFDerivAt (mspbeDualPot C b) (innerSL ℝ (mspbeDualGrad C b p)) p := by
  rw [show mspbeDualPot C b = quadObj C (-b) 0 by ext q; simp [mspbeDualPot_apply, quadObj_def],
    show mspbeDualGrad C b p = quadGrad C (-b) p by simp [mspbeDualGrad_apply, quadGrad_def]]
  exact hasFDerivAt_quadObj hCsym (-b) 0 p
/-- `μg`-strong convexity of `mspbeDualPot C b` when `C` is symmetric and `μg`-coercive. -/
theorem strongConvexOn_mspbeDualPot {μg : ℝ} {C : P →L[ℝ] P}
    (hCsym : ∀ p q : P, ⟪C p, q⟫_ℝ = ⟪p, C q⟫_ℝ) (hCpos : ∀ p : P, μg * ‖p‖ ^ 2 ≤ ⟪C p, p⟫_ℝ)
    (b : P) : StrongConvexOn univ μg (mspbeDualPot C b) := by
  rw [show mspbeDualPot C b = quadObj C (-b) 0 by ext q; simp [mspbeDualPot_apply, quadObj_def]]
  exact strongConvexOn_quadObj hCsym hCpos (-b) 0
/-- `‖C‖`-Lipschitz gradient property of `mspbeDualPot C b` for symmetric `C`. -/
theorem hasLipschitzGrad_mspbeDualPot_norm {C : P →L[ℝ] P}
    (hCsym : ∀ p q : P, ⟪C p, q⟫_ℝ = ⟪p, C q⟫_ℝ) (b : P) :
    TauCeti.HasLipschitzGrad ‖C‖ (mspbeDualPot C b) (mspbeDualGrad C b) :=
  TauCeti.hasLipschitzGrad_iff.mpr ⟨norm_nonneg C, hasFDerivAt_mspbeDualPot hCsym b, fun p q ↦ by
    rw [show mspbeDualGrad C b p - mspbeDualGrad C b q = C (p - q) by
      simp only [mspbeDualGrad_apply, map_sub]; abel]; exact C.le_opNorm (p - q)⟩
/-- `Lg`-Lipschitz gradient property of `mspbeDualPot C b` whenever `‖C‖ ≤ Lg`. -/
theorem hasLipschitzGrad_mspbeDualPot {Lg : ℝ} {C : P →L[ℝ] P}
    (hCsym : ∀ p q : P, ⟪C p, q⟫_ℝ = ⟪p, C q⟫_ℝ) (hLg : ‖C‖ ≤ Lg) (b : P) :
    TauCeti.HasLipschitzGrad Lg (mspbeDualPot C b) (mspbeDualGrad C b) :=
  TauCeti.hasLipschitzGrad_iff.mpr ⟨(norm_nonneg C).trans hLg, hasFDerivAt_mspbeDualPot hCsym b,
    fun p q ↦ ((hasLipschitzGrad_mspbeDualPot_norm hCsym b).lipschitz p q).trans
      (mul_le_mul_of_nonneg_right hLg (norm_nonneg _))⟩
/-- Exact completion-of-the-square identity for the MSPBE Lagrangian. -/
theorem saddleLagrangian_mspbe_eq_sub_quad (B : U →L[ℝ] P) (C : P ≃L[ℝ] P)
    (hCsym : ∀ p q : P, ⟪C p, q⟫_ℝ = ⟪p, C q⟫_ℝ) (b : P) (u : U) (p : P) :
    saddleLagrangian (fun x : U ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2)
        (mspbeDualPot C.toContinuousLinearMap b) B u p =
      mspbePrimalObj B C.symm.toContinuousLinearMap b u -
        (1 / 2 : ℝ) * ⟪C (p - C.symm (B u - b)), p - C.symm (B u - b)⟫_ℝ := by
  let q : P := C.symm (B u - b); have hCq : C q = B u - b := C.apply_symm_apply (B u - b)
  have hsym : ⟪C p, q⟫_ℝ = ⟪B u - b, p⟫_ℝ := by rw [hCsym p q, hCq, real_inner_comm]
  have hexp : ⟪C (p - q), p - q⟫_ℝ = ⟪C p, p⟫_ℝ - 2 * ⟪B u - b, p⟫_ℝ + ⟪q, B u - b⟫_ℝ := by
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hsym, hCq,
      real_inner_comm q (B u - b)]; ring
  simp only [saddleLagrangian_mspbe_eq, mspbePrimalObj_apply, ContinuousLinearEquiv.coe_coe]
  change (1 / 2 : ℝ) * ‖u‖ ^ 2 - (1 / 2 : ℝ) * ⟪C p, p⟫_ℝ - ⟪b, p⟫_ℝ + ⟪B u, p⟫_ℝ =
    (1 / 2 : ℝ) * ⟪q, B u - b⟫_ℝ + (1 / 2 : ℝ) * ‖u‖ ^ 2 - (1 / 2 : ℝ) * ⟪C (p - q), p - q⟫_ℝ
  rw [hexp, inner_sub_left (B u) b p]; ring
/-- Unique dual maximization of the MSPBE Lagrangian at `p*(u) = C.symm (B u - b)`. -/
theorem mspbe_dual_unique_max {μg : ℝ} (hμg : 0 < μg) (B : U →L[ℝ] P) (C : P ≃L[ℝ] P)
    (hCsym : ∀ p q : P, ⟪C p, q⟫_ℝ = ⟪p, C q⟫_ℝ) (hCpos : ∀ p : P, μg * ‖p‖ ^ 2 ≤ ⟪C p, p⟫_ℝ)
    (b : P) (u : U) :
    let L := saddleLagrangian (fun x : U ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2)
      (mspbeDualPot C.toContinuousLinearMap b) B; let pOpt := C.symm (B u - b)
    L u pOpt = mspbePrimalObj B C.symm.toContinuousLinearMap b u ∧
      IsMaxOn (L u) univ pOpt ∧ ∀ p : P, IsMaxOn (L u) univ p ↔ p = pOpt := by
  intro L pOpt
  have hval : L u pOpt = mspbePrimalObj B C.symm.toContinuousLinearMap b u := by
    dsimp only [L, pOpt]; rw [saddleLagrangian_mspbe_eq_sub_quad B C hCsym b u (C.symm (B u - b))]
    simp
  have hmax : IsMaxOn (L u) univ pOpt := fun p _ ↦ by
    change L u p ≤ L u pOpt; rw [hval]; dsimp only [L]
    rw [saddleLagrangian_mspbe_eq_sub_quad B C hCsym b u p]
    linarith [(by positivity : 0 ≤ μg * ‖p - pOpt‖ ^ 2).trans (hCpos (p - pOpt))]
  refine ⟨hval, hmax, fun p ↦ ⟨fun hp ↦ ?_, fun hp ↦ hp ▸ hmax⟩⟩
  have hge : L u pOpt ≤ L u p := hp (mem_univ pOpt); rw [hval] at hge; dsimp only [L] at hge
  rw [saddleLagrangian_mspbe_eq_sub_quad B C hCsym b u p] at hge
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm
    (by nlinarith [hCpos (p - pOpt)]) (sq_nonneg _))))
/-- Exact equivalence between MSPBE saddle points and global primal minimizers paired with
`pStar = C.symm (B uStar - b)`. -/
theorem isSaddlePointOn_mspbe_iff {μg : ℝ} (hμg : 0 < μg) (B : U →L[ℝ] P) (C : P ≃L[ℝ] P)
    (hCsym : ∀ p q : P, ⟪C p, q⟫_ℝ = ⟪p, C q⟫_ℝ) (hCpos : ∀ p : P, μg * ‖p‖ ^ 2 ≤ ⟪C p, p⟫_ℝ)
    (b : P) (uStar : U) (pStar : P) :
    IsSaddlePointOn univ univ (saddleLagrangian (fun u : U ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2)
      (mspbeDualPot C.toContinuousLinearMap b) B) uStar pStar ↔
      IsMinOn (mspbePrimalObj B C.symm.toContinuousLinearMap b) univ uStar ∧
        pStar = C.symm (B uStar - b) := by
  let L := saddleLagrangian (fun u : U ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2)
    (mspbeDualPot C.toContinuousLinearMap b) B
  let Φ := mspbePrimalObj B C.symm.toContinuousLinearMap b; constructor
  · intro hsad; obtain ⟨hval_u, _, huniq_u⟩ := mspbe_dual_unique_max hμg B C hCsym hCpos b uStar
    have hp_eq := (huniq_u pStar).mp (fun q _ ↦ hsad uStar (mem_univ _) q (mem_univ _))
    refine ⟨fun u _ ↦ ?_, hp_eq⟩
    obtain ⟨hval_x, hmax_x, _⟩ := mspbe_dual_unique_max hμg B C hCsym hCpos b u
    have h1 : L uStar pStar ≤ L u pStar := hsad u (mem_univ u) pStar (mem_univ pStar)
    have h2 : L u pStar ≤ Φ u := (hmax_x (mem_univ pStar)).trans_eq hval_x
    change Φ uStar ≤ Φ u; linarith [hp_eq ▸ hval_u]
  · rintro ⟨hmin, rfl⟩ u _ q _
    set pStar : P := C.symm (B uStar - b); let v : U := u - uStar
    have hCp : C pStar = B uStar - b := C.apply_symm_apply (B uStar - b)
    obtain ⟨_, hmax_u, _⟩ := mspbe_dual_unique_max hμg B C hCsym hCpos b uStar
    have hdiff : ∀ w : U, Φ (uStar + w) - Φ uStar = ⟪uStar, w⟫_ℝ + ⟪B w, pStar⟫_ℝ +
        (1 / 2 : ℝ) * (⟪C.symm (B w), B w⟫_ℝ + ‖w‖ ^ 2) := fun w ↦ by
      have hBw : B (uStar + w) - b = (B uStar - b) + B w := by rw [map_add]; abel
      have hsym : ⟪C.symm (B w), B uStar - b⟫_ℝ = ⟪B w, pStar⟫_ℝ := by
        rw [← hCp, ← hCsym, C.apply_symm_apply]
      change ((1 / 2 : ℝ) * ⟪C.symm (B (uStar + w) - b), B (uStar + w) - b⟫_ℝ +
          (1 / 2 : ℝ) * ‖uStar + w‖ ^ 2) -
        ((1 / 2 : ℝ) * ⟪pStar, B uStar - b⟫_ℝ + (1 / 2 : ℝ) * ‖uStar‖ ^ 2) = _
      rw [hBw, map_add, inner_add_left, inner_add_right, inner_add_right, hsym,
        real_inner_comm pStar (B w), norm_add_sq_real]; ring
    have ha0 : ⟪uStar, v⟫_ℝ + ⟪B v, pStar⟫_ℝ = 0 :=
      linear_zero_of_quad_nonneg _ ((1 / 2 : ℝ) * (⟪C.symm (B v), B v⟫_ℝ + ‖v‖ ^ 2)) fun t ↦ by
        have hle : 0 ≤ Φ (uStar + t • v) - Φ uStar := sub_nonneg.mpr (hmin (mem_univ _))
        rw [hdiff (t • v), real_inner_smul_right, map_smul, real_inner_smul_left, map_smul,
          real_inner_smul_left, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
          sq_abs] at hle; linarith
    have hu_id : ‖u‖ ^ 2 - ‖uStar‖ ^ 2 = ‖v‖ ^ 2 + 2 * ⟪uStar, v⟫_ℝ := by
      rw [show u = uStar + v by dsimp [v]; abel, norm_add_sq_real]; ring
    have hBu : ⟪B u, pStar⟫_ℝ - ⟪B uStar, pStar⟫_ℝ = ⟪B v, pStar⟫_ℝ := by
      rw [← inner_sub_left, ← map_sub]
    refine (hmax_u (mem_univ q)).trans ?_; simp only [saddleLagrangian_apply]
    linarith [sq_nonneg ‖v‖]
end MSPBEDefs

section MSPBEHilbert
variable {U P : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup P] [InnerProductSpace ℝ P] [CompleteSpace P]
private lemma mspbe_saddle_eq {μg Lg : ℝ} (hμg : 0 < μg) (B : U →L[ℝ] P) (C : P ≃L[ℝ] P)
    (hCsym : ∀ p q : P, ⟪C p, q⟫_ℝ = ⟪p, C q⟫_ℝ) (hCpos : ∀ p : P, μg * ‖p‖ ^ 2 ≤ ⟪C p, p⟫_ℝ)
    (hCnorm : ‖C.toContinuousLinearMap‖ ≤ Lg) (b : P) {z : U × P} {u : U} {p : P}
    (h₁ : IsSaddlePointOn univ univ (saddleLagrangian (fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2)
      (mspbeDualPot C.toContinuousLinearMap b) B) z.1 z.2)
    (h₂ : IsSaddlePointOn univ univ (saddleLagrangian (fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2)
      (mspbeDualPot C.toContinuousLinearMap b) B) u p) : z = (u, p) := by
  obtain ⟨_, _, hzU⟩ := existsUnique_isSaddlePointOn_of_strongConvexOn zero_lt_one hμg
    strongConvexOn_half_norm_sq
    (strongConvexOn_mspbeDualPot (C := C.toContinuousLinearMap) hCsym hCpos b)
    hasLipschitzGrad_half_norm_sq
    (hasLipschitzGrad_mspbeDualPot (C := C.toContinuousLinearMap) hCsym hCnorm b) B
  exact (hzU z h₁).trans (hzU (u, p) h₂).symm
/-- Global accelerated linear convergence of explicit `AOR-HB-saddle` on Hilbert-space MSPBE. -/
theorem mspbe_aorhb_saddle_convergence {μg Lg : ℝ} (hμg : 0 < μg) (hLg : 0 < Lg) {B : U →L[ℝ] P}
    (hBne : B ≠ 0) (C : P ≃L[ℝ] P) (hCsym : ∀ p q : P, ⟪C p, q⟫_ℝ = ⟪p, C q⟫_ℝ)
    (hCpos : ∀ p : P, μg * ‖p‖ ^ 2 ≤ ⟪C p, p⟫_ℝ) (hCnorm : ‖C.toContinuousLinearMap‖ ≤ Lg)
    (b : P) (u₀ v₀ : U) (p₀ q₀ : P) :
    let f : U → ℝ := fun u ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2; let g := mspbeDualPot C.toContinuousLinearMap b
    let gradg : P → P := mspbeDualGrad C.toContinuousLinearMap b
    let α := sSup ((aorhbSaddleStepBound 1 1 μg Lg ‖B‖) '' Ioo (0 : ℝ) 1)
    let seq := aorhbSaddleSeq 1 μg α id gradg B B.adjoint u₀ v₀ p₀ q₀
    ∃! zStar : U × P, IsSaddlePointOn univ univ (saddleLagrangian f g B) zStar.1 zStar.2 ∧
      IsMinOn (mspbePrimalObj B C.symm.toContinuousLinearMap b) univ zStar.1 ∧
      zStar.2 = C.symm (B zStar.1 - b) ∧ ∃ C₀ : ℝ, 0 ≤ C₀ ∧
        C₀ = α⁻¹ * saddleModifiedLyapunov 1 μg α f g id gradg B zStar.1 zStar.2 u₀ v₀ p₀ q₀ ∧
        ∀ k : ℕ, saddleLyapunov 1 μg f g zStar.1 zStar.2
            (seq (k + 1)).1.1 (seq (k + 1)).1.2 (seq (k + 1)).2.1 (seq (k + 1)).2.2 ≤
          C₀ * (1 / (1 + α / 2)) ^ k := by
  intro f g gradg α seq; have hBpos : 0 < ‖B‖ := norm_pos_iff.mpr hBne
  have hα_pos : 0 < α := by
    dsimp only [α]; rw [sSup_aorhbSaddleStepBound_eq_optAlpha zero_lt_one zero_lt_one hμg hLg hBpos]
    exact (aorhbSaddleOptAlpha_bounds zero_lt_one zero_lt_one hμg hLg hBpos).1
  obtain ⟨zStar, ⟨hsad, _, C₀, hC0, hC0_eq, hrate⟩, _⟩ :=
    thm_convergence_rate_of_aorhb_saddle_hilbert zero_lt_one zero_lt_one hμg hLg
      strongConvexOn_half_norm_sq (strongConvexOn_mspbeDualPot hCsym hCpos b)
      hasLipschitzGrad_half_norm_sq (hasLipschitzGrad_mspbeDualPot hCsym hCnorm b) hBne
      (fun u p ↦ (B.adjoint_inner_right u p).symm) (aorhbSaddleSeq_isStep hα_pos.ne'
        (add_pos zero_lt_one hα_pos).ne' id gradg B B.adjoint u₀ v₀ p₀ q₀)
  simp only [aorhbSaddleSeq_zero] at hC0_eq
  obtain ⟨hmin, hp⟩ := (isSaddlePointOn_mspbe_iff hμg B C hCsym hCpos b zStar.1 zStar.2).mp hsad
  exact ⟨zStar, ⟨hsad, hmin, hp, C₀, hC0, hC0_eq,
      fun k ↦ by rw [saddleLyapunov_def]; exact hrate k⟩,
    fun z hz ↦ (mspbe_saddle_eq hμg B C hCsym hCpos hCnorm b hz.1 hsad).trans Prod.mk.eta⟩
/-- Global coupling-norm-independent convergence of implicit `AOR-HB-saddle-I` on MSPBE. -/
theorem mspbe_aorhb_saddleI_convergence {μg Lg : ℝ} (hμg : 0 < μg) (hLg : 0 < Lg) (B : U →L[ℝ] P)
    (C : P ≃L[ℝ] P) (hCsym : ∀ p q : P, ⟪C p, q⟫_ℝ = ⟪p, C q⟫_ℝ)
    (hCpos : ∀ p : P, μg * ‖p‖ ^ 2 ≤ ⟪C p, p⟫_ℝ) (hCnorm : ‖C.toContinuousLinearMap‖ ≤ Lg)
    (b : P) (u₀ v₀ : U) (p₀ q₀ : P) :
    let f : U → ℝ := fun u ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2; let g := mspbeDualPot C.toContinuousLinearMap b
    let gradg : P → P := mspbeDualGrad C.toContinuousLinearMap b
    let α := saddleImplicitAlpha 1 1 μg Lg
    let h1α : 1 + α ≠ 0 := (add_pos zero_lt_one (saddleImplicitAlpha_pos zero_lt_one zero_lt_one
      hμg hLg)).ne'
    let seq := aorhbSaddleISeq zero_lt_one hμg h1α id gradg B B.adjoint
      (fun u p ↦ (B.adjoint_inner_right u p).symm) u₀ v₀ p₀ q₀
    ∃! zStar : U × P, IsSaddlePointOn univ univ (saddleLagrangian f g B) zStar.1 zStar.2 ∧
      IsMinOn (mspbePrimalObj B C.symm.toContinuousLinearMap b) univ zStar.1 ∧
      zStar.2 = C.symm (B zStar.1 - b) ∧ ∃ C₀ : ℝ, 0 ≤ C₀ ∧
        C₀ = α⁻¹ * saddleImplicitModifiedLyapunov 1 μg α f g id gradg zStar.1 zStar.2 u₀ v₀ p₀ q₀ ∧
        ∀ k : ℕ, saddleLyapunov 1 μg f g zStar.1 zStar.2
            (seq (k + 1)).1.1 (seq (k + 1)).1.2 (seq (k + 1)).2.1 (seq (k + 1)).2.2 ≤
          C₀ * (1 / (1 + (1 / 2) * α)) ^ k := by
  intro f g gradg α h1α seq
  obtain ⟨zStar, ⟨hsad, _, hconv⟩, _⟩ := thm_convergence_rate_of_aorhb_saddleI_hilbert
    zero_lt_one zero_lt_one hμg hLg strongConvexOn_half_norm_sq
    (strongConvexOn_mspbeDualPot hCsym hCpos b) hasLipschitzGrad_half_norm_sq
    (hasLipschitzGrad_mspbeDualPot hCsym hCnorm b) B u₀ v₀ p₀ q₀
  obtain ⟨hmin, hp⟩ := (isSaddlePointOn_mspbe_iff hμg B C hCsym hCpos b zStar.1 zStar.2).mp hsad
  exact ⟨zStar, ⟨hsad, hmin, hp, hconv⟩,
    fun z hz ↦ (mspbe_saddle_eq hμg B C hCsym hCpos hCnorm b hz.1 hsad).trans Prod.mk.eta⟩
end MSPBEHilbert

/-! ### 3. Multi-dimensional (`EuclideanSpace ℝ (Fin 2)`) intended-domain benchmarks -/
section Euclidean2Benchmarks
private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private lemma e2_norm_sq (x : E2) : ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
private lemma e2_inner (x y : E2) : ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp only [RCLike.inner_apply, conj_trivial]; ring
@[simp] private lemma vec2_zero (a b : ℝ) : (!₂[a, b] : E2) 0 = a := rfl
@[simp] private lemma vec2_one (a b : ℝ) : (!₂[a, b] : E2) 1 = b := rfl
private def lin2 (a₁₁ a₁₂ a₂₁ a₂₂ : ℝ) : E2 →L[ℝ] E2 :=
  ContinuousLinearMap.smulRight (a₁₁ • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
      a₁₂ • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) !₂[1, 0] +
    ContinuousLinearMap.smulRight (a₂₁ • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
      a₂₂ • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) !₂[0, 1]
@[simp] private lemma lin2_zero (a₁₁ a₁₂ a₂₁ a₂₂ : ℝ) (x : E2) :
    lin2 a₁₁ a₁₂ a₂₁ a₂₂ x 0 = a₁₁ * x 0 + a₁₂ * x 1 := by simp [lin2]
@[simp] private lemma lin2_one (a₁₁ a₁₂ a₂₁ a₂₂ : ℝ) (x : E2) :
    lin2 a₁₁ a₁₂ a₂₁ a₂₂ x 1 = a₂₁ * x 0 + a₂₂ * x 1 := by simp [lin2]
private lemma diag2_symm (c₀ c₁ : ℝ) : ∀ x y : E2, ⟪lin2 c₀ 0 0 c₁ x, y⟫_ℝ =
    ⟪x, lin2 c₀ 0 0 c₁ y⟫_ℝ := fun x y ↦ by rw [e2_inner, e2_inner]; simp; ring
private lemma diag2_coercive {μ c₀ c₁ : ℝ} (h₀ : μ ≤ c₀) (h₁ : μ ≤ c₁) (x : E2) :
    μ * ‖x‖ ^ 2 ≤ ⟪lin2 c₀ 0 0 c₁ x, x⟫_ℝ := by
  rw [e2_norm_sq, e2_inner]; simp; nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
private lemma diag2_opNorm_le {M c₀ c₁ : ℝ} (hM : 0 ≤ M) (h₀0 : 0 ≤ c₀) (h₀ : c₀ ≤ M)
    (h₁0 : 0 ≤ c₁) (h₁ : c₁ ≤ M) : ‖lin2 c₀ 0 0 c₁‖ ≤ M :=
  ContinuousLinearMap.opNorm_le_bound _ hM fun x ↦
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM (norm_nonneg x))).mp <| by
      rw [e2_norm_sq, mul_pow, e2_norm_sq]; simp
      nlinarith [pow_le_pow_left₀ h₀0 h₀ 2, pow_le_pow_left₀ h₁0 h₁ 2, sq_nonneg (x 0),
        sq_nonneg (x 1)]
private lemma diag2_quad_props {μ L c₀ c₁ : ℝ} (hL : 0 ≤ L) (hμ0 : μ ≤ c₀) (hμ1 : μ ≤ c₁)
    (hc0 : 0 ≤ c₀) (hc0L : c₀ ≤ L) (hc1 : 0 ≤ c₁) (hc1L : c₁ ≤ L) (b : E2) (c : ℝ)
    {f : E2 → ℝ} {gradf : E2 → E2} (hf : f = quadObj (lin2 c₀ 0 0 c₁) b c)
    (hg : gradf = quadGrad (lin2 c₀ 0 0 c₁) b) :
    StrongConvexOn univ μ f ∧ (∀ x, HasFDerivAt f (innerSL ℝ (gradf x)) x) ∧
      TauCeti.HasLipschitzGrad L f gradf := by
  subst hf hg; have hfg := hasFDerivAt_quadObj (diag2_symm c₀ c₁) b c
  refine ⟨strongConvexOn_quadObj (diag2_symm c₀ c₁) (diag2_coercive hμ0 hμ1) b c, hfg,
    TauCeti.hasLipschitzGrad_iff.mpr ⟨hL, hfg, fun x y ↦ ?_⟩⟩
  rw [show quadGrad (lin2 c₀ 0 0 c₁) b x - quadGrad (lin2 c₀ 0 0 c₁) b y =
      lin2 c₀ 0 0 c₁ (x - y) by simp only [quadGrad_def, sub_sub_sub_cancel_right, map_sub]]
  exact ((lin2 c₀ 0 0 c₁).le_opNorm (x - y)).trans
    (mul_le_mul_of_nonneg_right (diag2_opNorm_le hL hc0 hc0L hc1 hc1L) (norm_nonneg _))
private lemma sqrt_quarter : Real.sqrt ((1 : ℝ) / 4) = 1 / 2 := by
  rw [show (1 : ℝ) / 4 = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
private lemma rate_quarter : 1 / (1 + (1 / 2 : ℝ) * Real.sqrt ((1 : ℝ) / 4)) = 4 / 5 := by
  rw [sqrt_quarter]; norm_num
private lemma not_hasDerivAt_abs_zero (c : ℝ) : ¬ HasDerivAt (abs : ℝ → ℝ) c 0 := fun hd ↦ by
  have hd0 : HasDerivAt (abs : ℝ → ℝ) c (-(0 : ℝ)) := by simpa using hd
  have hneg : HasDerivAt (abs : ℝ → ℝ) (-c) 0 :=
    (funext abs_neg : (abs : ℝ → ℝ) ∘ Neg.neg = abs) ▸
      (hd0.comp (0 : ℝ) (hasDerivAt_neg 0)).congr_deriv (by ring)
  have hlim := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp hd.hasDerivWithinAt
  have hev : slope (abs : ℝ → ℝ) 0 =ᶠ[𝓝[>] (0 : ℝ)] fun _ ↦ (1 : ℝ) := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp [slope_def_field, abs_of_pos ht, ht.ne']
  linarith [hd.unique hneg, tendsto_const_nhds_iff.mp (hlim.congr' hev)]
private lemma hasDerivAt_vec2 {a b : ℝ → ℝ} {a' b' t : ℝ} (ha : HasDerivAt a a' t)
    (hb : HasDerivAt b b' t) : HasDerivAt (fun s ↦ (!₂[a s, b s] : E2)) !₂[a', b'] t := by
  rw [show (fun s ↦ (!₂[a s, b s] : E2)) = fun s ↦ a s • !₂[1, 0] + b s • !₂[0, 1] by
      ext s i; fin_cases i <;> simp,
    show (!₂[a', b'] : E2) = a' • !₂[1, 0] + b' • !₂[0, 1] by ext i; fin_cases i <;> simp]
  exact (ha.smul_const !₂[1, 0]).add (hb.smul_const !₂[0, 1])
/-- 2D anisotropic strongly convex `AOR-HB` benchmark (`μ = 1`, `L = 4`, `xStar = !₂[1, -1]`). -/
theorem euclidean2_anisotropic_aorhb_convergence :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun x ↦ (1 / 2 : ℝ) * (x 0) ^ 2 + 2 * (x 1) ^ 2 - x 0 + 4 * x 1
    let gradf : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ !₂[x 0 - 1, 4 * x 1 + 4]
    let xStar : EuclideanSpace ℝ (Fin 2) := !₂[1, -1]
    let seq2 := aorhbTwoVarSeq 1 (Real.sqrt ((1 : ℝ) / 4)) gradf 0 0
    let seq3 := aorhbThreeTermSeq 1 4 gradf 0 0
    StrongConvexOn univ 1 f ∧ TauCeti.HasLipschitzGrad 4 f gradf ∧ IsMinOn f univ xStar ∧
      (∀ z, IsMinOn f univ z → z = xStar) ∧ (0 : EuclideanSpace ℝ (Fin 2)) ≠ xStar ∧
      ∃ C₀ : ℝ, 0 < C₀ ∧
        (∀ k : ℕ, f (seq2 (k + 1)).1 - f xStar + (1 / 2 : ℝ) * ‖(seq2 (k + 1)).2 - xStar‖ ^ 2 ≤
          C₀ * ((4 / 5 : ℝ)) ^ k) ∧
        (∀ k : ℕ, f (seq3 (k + 1)) - f xStar +
            (1 / 2 : ℝ) * ‖aorhbCompanionY (Real.sqrt ((1 : ℝ) / 4)) seq3 (k + 1) - xStar‖ ^ 2 ≤
          C₀ * ((4 / 5 : ℝ)) ^ k) := by
  intro f gradf xStar seq2 seq3
  obtain ⟨hsc, hfg, hsmooth⟩ := diag2_quad_props (μ := 1) (L := 4) (by norm_num) le_rfl
    (by norm_num) zero_le_one (by norm_num) (by norm_num) le_rfl !₂[1, -4] 0 (f := f)
    (gradf := gradf) (by ext x; dsimp [f]; rw [quadObj_def, e2_inner, e2_inner]; simp; ring)
    (by ext x i; fin_cases i <;> simp [gradf, quadGrad_def])
  have hg_star : gradf xStar = 0 := by ext i; fin_cases i <;> simp [gradf, xStar]
  have hmin := (isMinOn_iff_grad_eq_zero_of_convexOn (hsc.convexOn (fun _ ↦ by positivity))
    (hfg xStar)).mpr hg_star
  obtain ⟨_, _, hu⟩ := existsUnique_grad_eq_zero_of_strongConvexOn zero_lt_one hsc hfg
  have huniq : ∀ z, IsMinOn f univ z → z = xStar := fun z hz ↦
    (hu z ⟨grad_eq_zero_of_isMinOn (hfg z) hz, hz,
      fun w ↦ bregmanDivergence_eq_sub_of_isMinOn (hfg z) hz w⟩).trans
      (hu xStar ⟨hg_star, hmin,
        fun w ↦ bregmanDivergence_eq_sub_of_isMinOn (hfg xStar) hmin w⟩).symm
  have h0ne : (0 : E2) ≠ xStar := fun h ↦ by
    have h0 := congrArg (fun v : E2 ↦ v 0) h; simp [xStar] at h0
  obtain ⟨C₀, _, hC₀, hrate2⟩ := thm_convergence_rate_of_aorhb zero_lt_one (by norm_num) hsc hsmooth
    hmin (aorhbTwoVarSeq_isAORHBTwoVarStep (by rw [sqrt_quarter]; norm_num)
      (by rw [sqrt_quarter]; norm_num) gradf 0 0)
  obtain ⟨C₃, _, hC₃, hrate3⟩ := thm_convergence_rate_of_aorhb_threeTerm_of_init_eq zero_lt_one
    (by norm_num) hsc hsmooth hmin (x := seq3) rfl (aorhbThreeTermSeq_isStep 1 4 gradf 0 0)
  simp only [aorhbTwoVarSeq_zero] at hC₀; rw [show seq3 0 = 0 from rfl] at hC₃
  have hC_pos : 0 < C₀ := by
    rw [hC₀, sqrt_quarter, agdModifiedLyapunov_def, agdLyapunov_def, e2_norm_sq, e2_inner]
    norm_num [f, gradf, xStar]
  exact ⟨hsc, hsmooth, hmin, huniq, h0ne, C₀, hC_pos,
    fun k ↦ by simpa only [rate_quarter] using hrate2 k,
    fun k ↦ by simpa only [hC₃.trans hC₀.symm, rate_quarter] using hrate3 k⟩
/-- 2D non-strongly-convex smooth `AOR-HB-0` benchmark (`∀ μ > 0, ¬ StrongConvexOn univ μ f`). -/
theorem euclidean2_nonstrong_aorhb0_convergence :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ 2 * (x 0) ^ 2
    let gradf : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦ !₂[4 * x 0, 0]
    let x₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]; let seq := aorhb0TwoVarSeq 4 gradf x₀ x₀
    ConvexOn ℝ univ f ∧ TauCeti.HasLipschitzGrad 4 f gradf ∧
      (∀ μ : ℝ, 0 < μ → ¬ StrongConvexOn univ μ f) ∧
      IsMinOn f univ (0 : EuclideanSpace ℝ (Fin 2)) ∧ 0 < f x₀ - f 0 ∧ ∀ k : ℕ,
        let v₀ : EuclideanSpace ℝ (Fin 2) := x₀ + nonStrongBeta 4 0 • gradf x₀
        f (seq (k + 1)).1 - f 0 ≤
          (6 / (((k : ℝ) + 3) * ((k : ℝ) + 2))) * (f (seq 1).1 - f 0 + 4 * ‖v₀‖ ^ 2) := by
  intro f gradf x₀ seq
  obtain ⟨hsc0, hfg, hsmooth⟩ := diag2_quad_props (μ := 0) (L := 4) (by norm_num) (by norm_num)
    le_rfl (by norm_num) le_rfl le_rfl (by norm_num) 0 0 (f := f) (gradf := gradf)
    (by ext x; dsimp [f]; rw [quadObj_def, e2_inner, e2_inner]; simp; ring)
    (by ext x i; fin_cases i <;> simp [gradf, quadGrad_def])
  have hconv : ConvexOn ℝ univ f := hsc0.convexOn fun _ ↦ by simp
  have hnot_sc : ∀ μ : ℝ, 0 < μ → ¬ StrongConvexOn univ μ f := fun μ hμ hsc ↦ by
    have hb := half_mul_norm_sub_sq_le_bregmanDivergence hsc (hfg 0) !₂[0, 1]
    rw [bregmanDivergence_eq_sub_inner (hfg 0) !₂[0, 1], e2_norm_sq, e2_inner] at hb
    norm_num [f, gradf] at hb; linarith
  have hmin : IsMinOn f univ (0 : E2) := fun x _ ↦ by
    simpa [f] using mul_nonneg zero_le_two (sq_nonneg (x 0))
  refine ⟨hconv, hsmooth, hnot_sc, hmin, by norm_num [f, x₀], fun k ↦ ?_⟩
  have hr := (aorhb0_twoVar_convergence_rate (by norm_num : (0 : ℝ) < 4) hconv hsmooth
    (xStar := 0) (aorhb0TwoVarSeq_isAORHB0TwoVarStep 4 gradf x₀ x₀) k).2
  dsimp only at hr; rw [show aorhb0TwoVarSeq 4 gradf x₀ x₀ 0 = (x₀, x₀) from rfl, sub_zero] at hr
  exact hr
/-- 2D non-smooth `ℓ₁`-regularized anisotropic Lasso benchmark (`¬ DifferentiableAt ℝ g xStar`). -/
theorem euclidean2_lasso_composite_convergence :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun x ↦ (1 / 2 : ℝ) * (x 0 - 1 / 2) ^ 2 + 2 * (x 1 - 1) ^ 2
    let gradf : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ !₂[x 0 - 1 / 2, 4 * x 1 - 4]
    let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ |x 0| + |x 1|
    let xStar : EuclideanSpace ℝ (Fin 2) := !₂[0, 3 / 4]
    let seq := compositeAORHBSeq 1 (Real.sqrt ((1 : ℝ) / 4)) gradf g 0 0
    StrongConvexOn univ 1 f ∧ TauCeti.HasLipschitzGrad 4 f gradf ∧
      ConvexOn ℝ univ g ∧ LowerSemicontinuous g ∧ IsMinOn (compositeObjReal f g) univ xStar ∧
      (∀ z, IsMinOn (compositeObjReal f g) univ z → z = xStar) ∧
      ¬ DifferentiableAt ℝ g xStar ∧ gradf xStar ≠ 0 ∧
      -gradf xStar ∈ Optimization.hilbertSubdiff g xStar ∧ (0 : EuclideanSpace ℝ (Fin 2)) ≠ xStar ∧
      ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ k : ℕ, bregmanDivergence f (seq (k + 1)).1 xStar +
          (1 / 2 : ℝ) * ‖(seq (k + 1)).2 - xStar‖ ^ 2 ≤ C₀ * ((4 / 5 : ℝ)) ^ k := by
  intro f gradf g xStar seq
  obtain ⟨hsc, hfg, hsmooth⟩ := diag2_quad_props (μ := 1) (L := 4) (by norm_num) le_rfl
    (by norm_num) zero_le_one (by norm_num) (by norm_num) le_rfl !₂[1 / 2, 4] (17 / 8) (f := f)
    (gradf := gradf) (by ext x; dsimp [f]; rw [quadObj_def, e2_inner, e2_inner]; simp; ring)
    (by ext x i; fin_cases i <;> simp [gradf, quadGrad_def])
  have hg_conv : ConvexOn ℝ univ g := ⟨convex_univ, fun x _ y _ a c ha hc _ ↦ by
    have h0 := abs_add_le (a * x 0) (c * y 0); have h1 := abs_add_le (a * x 1) (c * y 1)
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hc] at h0 h1
    change |(a • x + c • y) 0| + |(a • x + c • y) 1| ≤ a * (|x 0| + |x 1|) + c * (|y 0| + |y 1|)
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; linarith⟩
  let c₀ := continuous_abs.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
  let c₁ := continuous_abs.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
  have hg_lsc : LowerSemicontinuous g := (c₀.add c₁).lowerSemicontinuous
  have hng : -gradf xStar = !₂[1 / 2, 1] := by ext i; fin_cases i <;> simp [gradf, xStar]; norm_num
  have hsubStar : -gradf xStar ∈ Optimization.hilbertSubdiff g xStar := by
    rw [Optimization.mem_hilbertSubdiff_iff, hng]; intro y; rw [e2_inner]
    dsimp [g, xStar]; norm_num; nlinarith [le_abs_self (y 0), neg_le_abs (y 0), le_abs_self (y 1)]
  have hnot_diff : ¬ DifferentiableAt ℝ g xStar := fun hd ↦ by
    let γ : ℝ → E2 := fun t ↦ xStar + t • !₂[1, 0]
    have hγ : HasDerivAt γ !₂[1, 0] 0 := ((hasDerivAt_const (0 : ℝ) xStar).add
      ((hasDerivAt_id (0 : ℝ)).smul_const !₂[1, 0])).congr_deriv (by simp)
    have hfd : HasFDerivAt g (fderiv ℝ g xStar) (γ 0) := by simpa [γ] using hd.hasFDerivAt
    have heq : (fun t : ℝ ↦ g (γ t) - (3 / 4 : ℝ)) = abs := by ext t; simp [g, γ, xStar]; norm_num
    exact not_hasDerivAt_abs_zero _ (heq ▸ (hfd.comp_hasDerivAt 0 hγ).sub_const (3 / 4 : ℝ))
  have hgrad_ne : gradf xStar ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun v : E2 ↦ v 0) h; norm_num [gradf, xStar] at h0
  have h0ne : (0 : E2) ≠ xStar := fun h ↦ by
    have h1 := congrArg (fun v : E2 ↦ v 1) h; norm_num [xStar] at h1
  obtain ⟨zStar, ⟨hz_min, C₀, _, hC₀, hrate⟩, _⟩ := thm_convergence_rate_of_aorhb_composite_prox
    zero_lt_one (by norm_num) hsc hsmooth hg_conv hg_lsc 0 0
  have hx_min := isMinOn_add_of_neg_grad_mem_hilbertSubdiff
    (hsc.convexOn (fun _ ↦ by positivity)) (hfg xStar) hsubStar
  obtain ⟨_, _, hw_uniq⟩ :=
    existsUnique_isMinOn_composite_of_strongConvexOn zero_lt_one hsc hfg hg_conv hg_lsc
  have huniq : ∀ z, IsMinOn (compositeObjReal f g) univ z → z = xStar := fun z hz ↦
    (hw_uniq z ⟨hz, neg_grad_mem_hilbertSubdiff_of_isMinOn_add hg_conv (hfg z) hz⟩).trans
      (hw_uniq xStar ⟨hx_min, hsubStar⟩).symm
  rw [huniq zStar hz_min] at hC₀ hrate
  have hC_pos : 0 < C₀ := by
    rw [hC₀, sqrt_quarter, bregmanModifiedLyapunov_def, agdLyapunovBregman_def,
      bregmanDivergence_eq_sub_inner (hfg xStar) 0, e2_norm_sq, e2_inner, e2_inner]
    norm_num [f, gradf, xStar]
  exact ⟨hsc, hsmooth, hg_conv, hg_lsc, hx_min, huniq, hnot_diff, hgrad_ne, hsubStar, h0ne,
    C₀, hC_pos, fun k ↦ by simpa only [rate_quarter] using hrate k⟩
/-- 2D monotone operator accelerated flow benchmark with non-zero skew-adjoint
`N(x) = !₂[-x 1, x 0]` and spiraling `C¹` solution exercising `N (y t) ≠ 0` for all `t : ℝ`. -/
theorem exists_euclidean2_skew_monotoneFlow_example :
    ∃ (F : EuclideanSpace ℝ (Fin 2) → ℝ)
      (N : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (x y : ℝ → EuclideanSpace ℝ (Fin 2)),
      (∀ z, F z = (1 / 2 : ℝ) * ‖z‖ ^ 2) ∧ (∀ z, N z = !₂[-z 1, z 0]) ∧
      N ≠ 0 ∧ N.adjoint = -N ∧ (∃! xStar, monotoneOp id N xStar = 0) ∧
      x 0 ≠ 0 ∧ (∀ t : ℝ, N (y t) ≠ 0) ∧ IsMonotoneAccFlow 1 id N x y ∧
      ∀ t ≥ (0 : ℝ), monotoneLyapunov 1 F 0 (x t) (y t) ≤
        Real.exp (-t) * monotoneLyapunov 1 F 0 (x 0) (y 0) := by
  let F : E2 → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2; let N := lin2 0 (-1) 1 0
  let x : ℝ → E2 := fun t ↦ Real.exp (-t) • !₂[Real.cos t, -Real.sin t]
  let y : ℝ → E2 := fun t ↦ Real.exp (-t) • !₂[-Real.sin t, -Real.cos t]
  have hN_apply : ∀ z, N z = !₂[-z 1, z 0] := fun z ↦ by ext i; fin_cases i <;> simp [N]
  have hN_ne : N ≠ 0 := fun h0 ↦ by have h1 : (N !₂[1, 0]) 1 = 0 := by rw [h0]; simp
                                    simp [N] at h1
  have hN_adj : N.adjoint = -N := (adjoint_eq_neg_iff_forall_inner_self_eq_zero N).mpr fun v ↦ by
    rw [e2_inner, hN_apply]; simp; ring
  have hx0 : x 0 ≠ 0 := fun h ↦ by have h0 := congrArg (fun v : E2 ↦ v 0) h; simp [x] at h0
  have hNy_ne : ∀ t : ℝ, N (y t) ≠ 0 := fun t h0 ↦ by
    have hn : ‖N (y t)‖ ^ 2 = 0 := by rw [h0, norm_zero, sq]; ring
    rw [e2_norm_sq, show N (y t) 0 = Real.exp (-t) * Real.cos t by simp [N, y],
      show N (y t) 1 = -(Real.exp (-t) * Real.sin t) by simp [N, y],
      show (Real.exp (-t) * Real.cos t) ^ 2 + (-(Real.exp (-t) * Real.sin t)) ^ 2 =
        Real.exp (-t) ^ 2 * (Real.cos t ^ 2 + Real.sin t ^ 2) by ring,
      Real.cos_sq_add_sin_sq, mul_one] at hn; exact (sq_pos_of_pos (Real.exp_pos (-t))).ne' hn
  have hflow : IsMonotoneAccFlow 1 id N x y := fun t _ ↦ by
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t :=
      ((hasDerivAt_neg t).exp).congr_deriv (by ring)
    refine ⟨?_, ?_⟩
    · rw [show x = fun s ↦ !₂[Real.exp (-s) * Real.cos s, Real.exp (-s) * (-Real.sin s)] by
        ext s i; fin_cases i <;> simp [x]]
      refine (hasDerivAt_vec2 (hexp.mul (Real.hasDerivAt_cos t))
        (hexp.mul (Real.hasDerivAt_sin t).neg)).congr_deriv ?_
      ext i; fin_cases i <;> simp [y] <;> ring
    · rw [show y = fun s ↦ !₂[Real.exp (-s) * (-Real.sin s), Real.exp (-s) * (-Real.cos s)] by
        ext s i; fin_cases i <;> simp [y]]
      refine (hasDerivAt_vec2 (hexp.mul (Real.hasDerivAt_sin t).neg)
        (hexp.mul (Real.hasDerivAt_cos t).neg)).congr_deriv ?_
      ext i; fin_cases i <;> simp [x, N]; ring
  exact ⟨F, N, x, y, fun _ ↦ rfl, hN_apply, hN_ne, hN_adj,
    existsUnique_monotoneOp_eq_zero_of_adjoint zero_lt_one strongConvexOn_half_norm_sq
      hasLipschitzGrad_half_norm_sq hN_adj, hx0, hNy_ne, hflow,
    monotoneAccFlow_exp_decay_of_adjoint zero_lt_one strongConvexOn_half_norm_sq
      hasLipschitzGrad_half_norm_sq.hasFDerivAt hN_adj (by simp [monotoneOp_apply]) hflow⟩
/-- 2D coupled anisotropic MSPBE saddle-point benchmark instantiating both `AOR-HB-saddle` and
`AOR-HB-saddle-I` from `(0, 0, 0, 0)` with `zStar ≠ (0, 0)` and `0 < C₀, C₀I`. -/
theorem euclidean2_mspbe_saddle_convergence :
    ∃ (B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (C : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2))
      (b : EuclideanSpace ℝ (Fin 2)),
      (∀ u, B u = !₂[2 * u 0, u 1]) ∧ (∀ p, C p = !₂[p 0, 4 * p 1]) ∧ b = !₂[1, 2] ∧ B ≠ 0 ∧
      let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun u ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2
      let g := mspbeDualPot C.toContinuousLinearMap b
      let gradg := mspbeDualGrad C.toContinuousLinearMap b
      let α := sSup ((aorhbSaddleStepBound 1 1 1 4 ‖B‖) '' Ioo (0 : ℝ) 1)
      let seq := aorhbSaddleSeq 1 1 α id gradg B B.adjoint 0 0 0 0
      let αI := saddleImplicitAlpha 1 1 1 4
      let h1αI : 1 + αI ≠ 0 := (add_pos zero_lt_one (saddleImplicitAlpha_pos zero_lt_one
        zero_lt_one zero_lt_one (by norm_num))).ne'
      let seqI := aorhbSaddleISeq zero_lt_one zero_lt_one h1αI id gradg B B.adjoint
        (fun u p ↦ (B.adjoint_inner_right u p).symm) 0 0 0 0
      ∃! zStar : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
        zStar = (!₂[2 / 5, 2 / 5], !₂[-1 / 5, -2 / 5]) ∧ zStar ≠ (0, 0) ∧
        IsSaddlePointOn univ univ (saddleLagrangian f g B) zStar.1 zStar.2 ∧
        IsMinOn (mspbePrimalObj B C.symm.toContinuousLinearMap b) univ zStar.1 ∧
        (∃ C₀ : ℝ, 0 < C₀ ∧ ∀ k : ℕ, saddleLyapunov 1 1 f g zStar.1 zStar.2
            (seq (k + 1)).1.1 (seq (k + 1)).1.2 (seq (k + 1)).2.1 (seq (k + 1)).2.2 ≤
          C₀ * (1 / (1 + α / 2)) ^ k) ∧
        (∃ C₀I : ℝ, 0 < C₀I ∧ ∀ k : ℕ, saddleLyapunov 1 1 f g zStar.1 zStar.2
            (seqI (k + 1)).1.1 (seqI (k + 1)).1.2 (seqI (k + 1)).2.1 (seqI (k + 1)).2.2 ≤
          C₀I * (1 / (1 + (1 / 2) * αI)) ^ k) := by
  let B := lin2 2 0 0 1; let b : E2 := !₂[1, 2]
  let C := ContinuousLinearEquiv.equivOfInverse (lin2 1 0 0 4) (lin2 1 0 0 (1 / 4))
    (fun p ↦ by ext i; fin_cases i <;> simp) (fun p ↦ by ext i; fin_cases i <;> simp)
  have hBne : B ≠ 0 := fun h0 ↦ by have h1 : (B !₂[1, 0]) 0 = 0 := by rw [h0]; simp
                                   simp [B] at h1
  have hCsym : ∀ p q, ⟪C p, q⟫_ℝ = ⟪p, C q⟫_ℝ := diag2_symm 1 4
  have hCpos : ∀ p, 1 * ‖p‖ ^ 2 ≤ ⟪C p, p⟫_ℝ := diag2_coercive le_rfl (by norm_num)
  have hCnorm : ‖C.toContinuousLinearMap‖ ≤ 4 :=
    diag2_opNorm_le (by norm_num) zero_le_one (by norm_num) (by norm_num) le_rfl
  refine ⟨B, C, b, fun u ↦ by ext i; fin_cases i <;> simp [B],
    fun p ↦ by ext i; fin_cases i <;> simp [C], rfl, hBne, ?_⟩
  let f : E2 → ℝ := fun u ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2; let g := mspbeDualPot C.toContinuousLinearMap b
  let gradg := mspbeDualGrad C.toContinuousLinearMap b
  obtain ⟨z₁, ⟨hsad₁, hmin₁, _, C₀, _, hC₀, hrate₁⟩, _⟩ := mspbe_aorhb_saddle_convergence
    zero_lt_one (by norm_num) hBne C hCsym hCpos hCnorm b 0 0 0 0
  obtain ⟨z₂, ⟨hsad₂, _, _, C₀I, _, hC₀I, hrate₂⟩, _⟩ := mspbe_aorhb_saddleI_convergence
    zero_lt_one (by norm_num) B C hCsym hCpos hCnorm b 0 0 0 0
  let uStar : E2 := !₂[2 / 5, 2 / 5]; let pStar : E2 := !₂[-1 / 5, -2 / 5]
  have hBadj : B.adjoint = B := ((ContinuousLinearMap.eq_adjoint_iff B B).mpr (diag2_symm 2 1)).symm
  have hkkt_star : IsSaddleKKT id gradg B B.adjoint uStar pStar := by
    rw [isSaddleKKT_iff, hBadj]
    constructor <;> (ext i; fin_cases i <;> simp [uStar, pStar, B, C, gradg, b] <;> norm_num)
  have hsad_star : IsSaddlePointOn univ univ (saddleLagrangian f g B) uStar pStar :=
    (isSaddlePointOn_iff_isSaddleKKT_adjoint B
      (strongConvexOn_half_norm_sq.convexOn (fun _ ↦ by positivity))
      ((strongConvexOn_mspbeDualPot (C := C.toContinuousLinearMap) hCsym hCpos b).convexOn
        (fun _ ↦ by positivity)) (hasLipschitzGrad_half_norm_sq.hasFDerivAt uStar)
      (hasFDerivAt_mspbeDualPot (C := C.toContinuousLinearMap) hCsym b pStar)).mpr hkkt_star
  have hz₁ : z₁ = (uStar, pStar) := mspbe_saddle_eq zero_lt_one B C hCsym hCpos hCnorm b hsad₁
    hsad_star
  have hz₂ : z₂ = (uStar, pStar) := mspbe_saddle_eq zero_lt_one B C hCsym hCpos hCnorm b hsad₂
    hsad_star
  rw [hz₁] at hsad₁ hmin₁ hC₀ hrate₁; rw [hz₂] at hC₀I hrate₂
  have hslya_val : saddleLyapunov 1 1 f g uStar pStar 0 0 0 0 = 19 / 25 := by
    rw [saddleLyapunov_def, bregmanDivergence_eq_sub_inner
        (hasLipschitzGrad_half_norm_sq.hasFDerivAt uStar) 0,
      bregmanDivergence_eq_sub_inner
        (hasFDerivAt_mspbeDualPot (C := C.toContinuousLinearMap) hCsym b pStar) 0,
      e2_norm_sq, e2_norm_sq, e2_inner, e2_inner]
    simp [C, b, uStar, pStar, e2_norm_sq, e2_inner]; norm_num
  have hcg : ⟪(0 : E2) - uStar, (0 : E2) - uStar⟫_ℝ +
      ⟪gradg 0 - gradg pStar, (0 : E2) - pStar⟫_ℝ = 1 := by
    rw [e2_inner, e2_inner]; simp [uStar, pStar, gradg, C, b]; norm_num
  have hcB : ⟪B ((0 : E2) - uStar), (0 : E2) - pStar⟫_ℝ = -8 / 25 := by
    rw [e2_inner]; simp [B, uStar, pStar]; norm_num
  have hα_pos : 0 < sSup ((aorhbSaddleStepBound 1 1 1 4 ‖B‖) '' Ioo (0 : ℝ) 1) := by
    rw [sSup_aorhbSaddleStepBound_eq_optAlpha zero_lt_one zero_lt_one zero_lt_one (by norm_num)
      (norm_pos_iff.mpr hBne)]
    exact (aorhbSaddleOptAlpha_bounds zero_lt_one zero_lt_one zero_lt_one (by norm_num)
      (norm_pos_iff.mpr hBne)).1
  have hαI_pos := saddleImplicitAlpha_pos zero_lt_one zero_lt_one zero_lt_one
    (by norm_num : (0 : ℝ) < 4)
  have hz_ne : (uStar, pStar) ≠ (0, 0) := fun h ↦ by
    have h0 := congrArg (fun p : E2 × E2 ↦ p.1 0) h; norm_num [uStar] at h0
  have hC₀_pos : 0 < C₀ := by
    rw [hC₀, saddleModifiedLyapunov_def]; dsimp only [id]
    change 0 < _ * (saddleLyapunov 1 1 f g uStar pStar 0 0 0 0 +
      _ * (⟪(0 : E2) - uStar, (0 : E2) - uStar⟫_ℝ + ⟪gradg 0 - gradg pStar, (0 : E2) - pStar⟫_ℝ) -
      _ * ⟪B ((0 : E2) - uStar), (0 : E2) - pStar⟫_ℝ)
    rw [hslya_val, hcg, hcB]; exact mul_pos (inv_pos.mpr hα_pos) (by linarith)
  have hC₀I_pos : 0 < C₀I := by
    rw [hC₀I, saddleImplicitModifiedLyapunov_def]; dsimp only [id]
    change 0 < _ * (saddleLyapunov 1 1 f g uStar pStar 0 0 0 0 +
      _ * (⟪(0 : E2) - uStar, (0 : E2) - uStar⟫_ℝ + ⟪gradg 0 - gradg pStar, (0 : E2) - pStar⟫_ℝ))
    rw [hslya_val, hcg]; exact mul_pos (inv_pos.mpr hαI_pos) (by linarith)
  exact ⟨(uStar, pStar), ⟨rfl, hz_ne, hsad₁, hmin₁, ⟨C₀, hC₀_pos, hrate₁⟩,
    ⟨C₀I, hC₀I_pos, hrate₂⟩⟩, fun z hz ↦ hz.1⟩
end Euclidean2Benchmarks
end Papers.arxiv_2406_09772
end
