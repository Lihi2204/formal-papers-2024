module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Lidard, Haimin Hu, Asher Hancock,
   Zixu Zhang, Albert Gimó Contreras, Vikash Modi, Jonathan DeCastro, Deepak Gopinath, Guy
   Rosman, Naomi Ehrich Leonard, María Santos, Jaime Fernández Fisac, "Blending Data-Driven
   Priors in Dynamic Games", arXiv:2402.14174 (v3), https://arxiv.org/abs/2402.14174. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_14174.MaxEntReduction
public import Papers.arxiv_2402_14174.GlobalNash

import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.Algebra.Order.Field
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Asymptotic Equilibrium Reductions (Corollaries 1–3)

Formalization of `subtex/formulation.tex` (lines 522–540) for Lidard et al., *Blending
Data-Driven Priors in Dynamic Games* (`arXiv:2402.14174v3`):
* **Corollary 1 (lines 522–530)**: Exploratory Entropic Cost Equilibrium (*ECE*) equivalence.
* **Corollary 2 (lines 533–535)**: large-regularization reduction $\lambda^i \to \infty$.
* **Corollary 3 (lines 538–540)**: zero-regularization reduction $\lambda^i \to 0^+$ to LQ FNE.
* **Witness**: joint non-vacuity instantiation on coupled `reductionsWitnessGame`.
## Formalization Notes

Stagewise unique solvability of the unregularized / MaxEnt coupled Riccati operator is stated
explicitly via `ClosedLoopKLLQGGame.HasUniqueMaxEntRiccatiSolution` in Corollaries 1 and 3,
mirroring `HasUniqueRiccatiSolution` in Theorem 1 (see `README.md#formalization-notes`).
-/

public section

open Filter InformationTheory MeasureTheory Matrix ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal MatrixOrder RealInnerProductSpace Topology

namespace Papers.arxiv_2402_14174

local postfix:1024 "ᴸ" => Matrix.toEuclideanLin
local prefix:max "𝔼 " => EuclideanSpace ℝ

/-! ### Shared Algebraic, Integral, and Convergence Helpers -/

private lemma toEuclideanLin_mul_apply {a b c : Type*} [Fintype b] [DecidableEq b] [Fintype c]
    [DecidableEq c] (M : Matrix a b ℝ) (N : Matrix b c ℝ) (x : 𝔼 c) :
    (M * N)ᴸ x = Mᴸ (Nᴸ x) := by simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
private lemma toEuclideanLin_inv_mul_cancel {d : Type*} [Fintype d] [DecidableEq d]
    {M : Matrix d d ℝ} (hM : M.PosDef) (x : 𝔼 d) : M⁻¹ᴸ (Mᴸ x) = x := by
  rw [← toEuclideanLin_mul_apply, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr
    hM.det_pos.ne')]; simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]
private lemma toEuclideanLin_mul_inv_cancel {d : Type*} [Fintype d] [DecidableEq d]
    {M : Matrix d d ℝ} (hM : M.PosDef) (x : 𝔼 d) : Mᴸ (M⁻¹ᴸ x) = x := by
  rw [← toEuclideanLin_mul_apply, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr
    hM.det_pos.ne')]; simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]
private lemma inv_smul_matrix {d : Type*} [Fintype d] [DecidableEq d] {c : ℝ} (hc : c ≠ 0)
    {M : Matrix d d ℝ} (hM : IsUnit M.det) : (c • M)⁻¹ = c⁻¹ • M⁻¹ :=
  Matrix.inv_eq_right_inv (by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    mul_inv_cancel₀ hc, one_smul, Matrix.mul_nonsing_inv M hM])
private lemma tendsto_matrix_mul {α a b c : Type*} [Fintype b] {F : Filter α}
    {A : α → Matrix a b ℝ} {Alim : Matrix a b ℝ} {B : α → Matrix b c ℝ} {Blim : Matrix b c ℝ}
    (hA : Tendsto A F (𝓝 Alim)) (hB : Tendsto B F (𝓝 Blim)) :
    Tendsto (fun k ↦ A k * B k) F (𝓝 (Alim * Blim)) :=
  ((continuous_fst.matrix_mul continuous_snd).tendsto _).comp (hA.prodMk_nhds hB)
private lemma tendsto_mid {α a b c d : Type*} [Fintype b] [Fintype c] {F : Filter α}
    (A : Matrix a b ℝ) {Z : α → Matrix b c ℝ} {Zlim : Matrix b c ℝ} (hZ : Tendsto Z F (𝓝 Zlim))
    (B : Matrix c d ℝ) : Tendsto (fun k ↦ A * Z k * B) F (𝓝 (A * Zlim * B)) :=
  tendsto_matrix_mul (tendsto_matrix_mul tendsto_const_nhds hZ) tendsto_const_nhds
private lemma inner_transpose_toEuclideanLin {a b : Type*} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (A : Matrix a b ℝ) (x : 𝔼 a) (y : 𝔼 b) :
    ⟪Aᵀᴸ x, y⟫ = ⟪x, Aᴸ y⟫ := by
  have h := Matrix.toEuclideanLin_conjTranspose_eq_adjoint (A := A)
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h; rw [h, LinearMap.adjoint_inner_left]
private lemma inner_symm_toEuclideanLin {a : Type*} [Fintype a] [DecidableEq a]
    {M : Matrix a a ℝ} (hM : M.IsHermitian) (x y : 𝔼 a) : ⟪x, Mᴸ y⟫ = ⟪y, Mᴸ x⟫ := by
  have hT : Mᵀ = M := by simpa [Matrix.IsHermitian,
    Matrix.conjTranspose_eq_transpose_of_trivial] using hM
  rw [← inner_transpose_toEuclideanLin M x y, hT, real_inner_comm]
private lemma inner_self_transpose_mul {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b]
    [DecidableEq b] (A : Matrix a b ℝ) (M : Matrix a a ℝ) (x : 𝔼 b) :
    ⟪Aᴸ x, Mᴸ (Aᴸ x)⟫ = ⟪x, (Aᵀ * M * A)ᴸ x⟫ := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.inner_toEuclideanLin_toEuclideanLin A M x
private lemma inner_add_toEuclideanLin_self {a b : Type*} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (M : Matrix a b ℝ) {S : Matrix a a ℝ} (hS : S.IsHermitian)
    (x : 𝔼 b) (c : 𝔼 a) : ⟪Mᴸ x + c, Sᴸ (Mᴸ x + c)⟫ =
      ⟪x, (Mᵀ * S * M)ᴸ x⟫ + 2 * ⟪(Mᵀ * S)ᴸ c, x⟫ + ⟪c, Sᴸ c⟫ := by
  rw [map_add, inner_add_left, inner_add_right, inner_add_right, inner_self_transpose_mul M S x,
    inner_symm_toEuclideanLin hS c (Mᴸ x), (by rw [toEuclideanLin_mul_apply,
      inner_transpose_toEuclideanLin, real_inner_comm] : ⟪Mᴸ x, Sᴸ c⟫ = ⟪(Mᵀ * S)ᴸ c, x⟫)]; ring
private lemma quadraticValue_add {nx : Type*} [Fintype nx] [DecidableEq nx] {Z : Matrix nx nx ℝ}
    (hZ : Z.IsHermitian) (z : 𝔼 nx) (η : ℝ) (w d : 𝔼 nx) :
    quadraticValue Z z η (w + d) = quadraticValue Z (z + Zᴸ w) (quadraticValue Z z η w) d := by
  have hc := (real_inner_comm d (Zᴸ w)).trans (inner_symm_toEuclideanLin hZ d w)
  simp only [quadraticValue_def, map_add, inner_add_left, inner_add_right,
    inner_symm_toEuclideanLin hZ d w, hc]; ring
private lemma integral_quad_of_memLp_two {d : Type*} [Fintype d] [DecidableEq d]
    {P : Measure (𝔼 d)} [IsProbabilityMeasure P] (hP : MemLp id 2 P) {H : Matrix d d ℝ}
    (hH : H.IsHermitian) (g : 𝔼 d) (c : ℝ) : ∫ u, (2⁻¹ * ⟪u, Hᴸ u⟫ + ⟪g, u⟫ + c) ∂P =
      2⁻¹ * ((H * TauCeti.covMatrix P).trace + ⟪∫ u, u ∂P, Hᴸ (∫ u, u ∂P)⟫) +
        ⟪g, ∫ u, u ∂P⟫ + c := by
  have hq : Integrable (fun u ↦ ⟪u, Hᴸ u⟫) P := by
    simpa using integrable_inner_toEuclideanLin_sub_of_memLp_two hP H 0
  have hl : Integrable (fun u ↦ ⟪g, u⟫) P := Integrable.const_inner g (hP.integrable one_le_two)
  have hi : ∫ u, ⟪u, Hᴸ u⟫ ∂P = (H * TauCeti.covMatrix P).trace +
      ⟪∫ u, u ∂P, Hᴸ (∫ u, u ∂P)⟫ := by
    simpa using integral_inner_toEuclideanLin_sub_eq_trace_add hP hH 0
  rw [integral_add (f := fun u ↦ 2⁻¹ * ⟪u, Hᴸ u⟫ + ⟪g, u⟫) ((hq.const_mul 2⁻¹).add hl)
      (integrable_const c), integral_add (f := fun u ↦ 2⁻¹ * ⟪u, Hᴸ u⟫) (hq.const_mul 2⁻¹) hl,
    integral_const_mul, hi, integral_inner (f := fun u ↦ u) (hP.integrable one_le_two) g,
    integral_const, probReal_univ, one_smul]
private lemma tendsto_offset_of_blockOp {α ι : Type*} [Finite ι] {m : ι → Type*}
    [∀ i, Finite (m i)] {F : Filter α} {L : α → (∀ j, 𝔼 (m j)) →ₗ[ℝ] (∀ i, 𝔼 (m i))}
    {Llim : (∀ j, 𝔼 (m j)) →ₗ[ℝ] (∀ i, 𝔼 (m i))}
    (hL : ∀ v i, Tendsto (fun k ↦ L k v i) F (𝓝 (Llim v i))) (hbij : Function.Bijective Llim)
    {κ : α → ∀ j, 𝔼 (m j)} {κlim : ∀ j, 𝔼 (m j)} {b : α → ∀ i, 𝔼 (m i)}
    (hb : ∀ j, Tendsto (fun k ↦ b k j) F (𝓝 (Llim κlim j)))
    (hsol : ∀ᶠ k in F, L k (κ k) = b k) (i : ι) : Tendsto (fun k ↦ κ k i) F (𝓝 (κlim i)) := by
  have hs := ((continuous_apply i).tendsto _).comp (tendsto_blockOp_solve hL hb hbij hsol)
  rwa [hbij.injective ((LinearEquiv.ofBijective Llim hbij).apply_symm_apply _)] at hs
private lemma tendsto_gain_of_blockOp {α ι : Type*} [Finite ι] {nx : Type*} [Fintype nx]
    [DecidableEq nx] {m : ι → Type*} [∀ i, Finite (m i)] {F : Filter α}
    {L : α → (∀ j, 𝔼 (m j)) →ₗ[ℝ] (∀ i, 𝔼 (m i))} {Llim : (∀ j, 𝔼 (m j)) →ₗ[ℝ] (∀ i, 𝔼 (m i))}
    (hL : ∀ v i, Tendsto (fun k ↦ L k v i) F (𝓝 (Llim v i))) (hbij : Function.Bijective Llim)
    {K : α → ∀ j, Matrix (m j) nx ℝ} {Klim : ∀ j, Matrix (m j) nx ℝ} {b : α → nx → ∀ i, 𝔼 (m i)}
    (hb : ∀ r j, Tendsto (fun k ↦ b k r j) F (𝓝 (Llim (fun l ↦ (Klim l)ᴸ
      (EuclideanSpace.single r 1)) j))) (hsol : ∀ r, ∀ᶠ k in F, L k (fun j ↦ (K k j)ᴸ
      (EuclideanSpace.single r 1)) = b k r) (i : ι) : Tendsto (fun k ↦ K k i) F (𝓝 (Klim i)) :=
  tendsto_matrix_of_toEuclideanLin_single fun r ↦
    tendsto_offset_of_blockOp hL hbij (hb r) (hsol r) i

section SharedGameHelpers

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ℕ} {nx : Type*} [Fintype nx]
  [DecidableEq nx] {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]

omit [DecidableEq ι] in
private lemma integrable_joint_quad (G : ClosedLoopKLLQGGame ι T nx m) (i : ι) (t : Fin (T + 1))
    (Z : Matrix nx nx ℝ) (z : 𝔼 nx) (η : ℝ) (x : 𝔼 nx) (pol : ∀ j, Fin (T + 1) →
      Kernel (𝔼 nx) (𝔼 (m j))) (hpol : ∀ j, IsAdmissibleLQGPolicy (pol j)) :
    Integrable (fun p : (∀ j, 𝔼 (m j)) × 𝔼 nx ↦ G.toKLGame.stageCost i t x p.1 +
      quadraticValue Z z η (G.toKLGame.dyn t x p.1 p.2))
      ((jointActionMeasure (fun j ↦ pol j t) x).prod (G.toKLGame.distLaw t)) := by
  have h' j := isAdmissibleLQGPolicy_iff.mp (hpol j)
  have _ j : IsProbabilityMeasure (pol j t x) := ((h' j).1 t).isProbabilityMeasure x
  rw [jointActionMeasure_def]
  exact integrable_stageCost_add_quadraticValue G i t Z z η x _ fun j ↦ (h' j).2.1 t x
omit [DecidableEq ι] in
private lemma tendsto_stepZ_core {α : Type*} {F : Filter α} (G : ClosedLoopKLLQGGame ι T nx m)
    (i : ι) (t : Fin (T + 1)) {Znext : α → Matrix nx nx ℝ} {Zlim : Matrix nx nx ℝ}
    {K : α → ∀ j, Matrix (m j) nx ℝ} {Klim : ∀ j, Matrix (m j) nx ℝ}
    (hZ : Tendsto Znext F (𝓝 Zlim)) (hK : ∀ j, Tendsto (fun k ↦ K k j) F (𝓝 (Klim j))) :
    Tendsto (fun k ↦ G.Q i t + ∑ j, (K k j)ᵀ * G.R i j t * K k j +
        (closedLoopA G t (K k))ᵀ * Znext k * closedLoopA G t (K k)) F
      (𝓝 (G.Q i t + ∑ j, (Klim j)ᵀ * G.R i j t * Klim j +
        (closedLoopA G t Klim)ᵀ * Zlim * closedLoopA G t Klim)) := by
  have hF : Tendsto (fun k ↦ closedLoopA G t (K k)) F (𝓝 (closedLoopA G t Klim)) := by
    simp_rw [closedLoopA_def]; exact tendsto_const_nhds.sub (tendsto_finsetSum Finset.univ
      fun j _ ↦ tendsto_matrix_mul tendsto_const_nhds (hK j))
  have hR := tendsto_finsetSum Finset.univ fun j _ ↦ tendsto_matrix_mul (tendsto_matrix_mul
    ((continuous_id.matrix_transpose.tendsto _).comp (hK j)) (tendsto_const_nhds (x := G.R i j
    t))) (hK j)
  exact (tendsto_const_nhds.add hR).add (tendsto_matrix_mul (tendsto_matrix_mul
    ((continuous_id.matrix_transpose.tendsto _).comp hF) hZ) hF)
private lemma isStageRiccatiSolution_of_bij {α : Type*} {F : Filter α}
    (Gseq : α → ClosedLoopKLLQGGame ι T nx m) (t : Fin (T + 1)) (hev : ∀ᶠ k in F,
      Function.Bijective (coupledRiccatiLin (Gseq k) t (riccatiZ (Gseq k) t.succ))) :
    ∀ᶠ k in F, IsStageRiccatiSolution (Gseq k) t (riccatiZ (Gseq k) t.succ)
      (riccatiz (Gseq k) t.succ) (riccatiGain (Gseq k) t) (riccatiOffset (Gseq k) t) :=
  hev.mono fun k hk ↦ by rw [riccatiGain_def, riccatiOffset_def]; exact
    isStageRiccatiSolution_stageGain_stageOffset _ hk
private lemma playerControlHessian_inv_grad_eq_iff {G : ClosedLoopKLLQGGame ι T nx m}
    (hG : G.WellPosed) (hME : G.HasUniqueMaxEntRiccatiSolution) (r : Fin (T + 1)) (x : 𝔼 nx)
    (mVec : ∀ j, 𝔼 (m j)) : (∀ i, mVec i = -(playerControlHessian G i r (maxEntRiccatiZ G
      r.succ i))⁻¹ᴸ (playerLinearGrad G i r (maxEntRiccatiZ G r.succ i) (maxEntRiccatiz G r.succ
      i) x mVec)) ↔ ∀ j, mVec j = -(maxEntRiccatiGain G r j)ᴸ x - maxEntRiccatiOffset G r j := by
  let Zn := maxEntRiccatiZ G r.succ; let zn := maxEntRiccatiz G r.succ
  have hbij := (ClosedLoopKLLQGGame.hasUniqueMaxEntRiccatiSolution_iff.mp hME) r
  obtain ⟨hK, hκ⟩ := maxEntRiccatiLin_stageGain_stageOffset G zn hbij
  have hpd i := posDef_playerControlHessian (hG.R_diag_pd i r)
    (posSemidef_maxEntRiccatiZ hG r.succ i)
  have hbr (i : ι) : (playerControlHessian G i r (Zn i))ᴸ (mVec i) + playerLinearGrad G i r
      (Zn i) (zn i) x mVec = maxEntRiccatiLin G r Zn mVec i + ((G.B i r)ᵀ * Zn i)ᴸ
      ((G.A r)ᴸ x) + (G.B i r)ᵀᴸ (zn i) := by
    have hsum : ∑ j ∈ Finset.univ.erase i, ((G.B i r)ᵀ * Zn i * G.B j r)ᴸ (mVec j) =
        ((G.B i r)ᵀ * Zn i)ᴸ (∑ j ∈ Finset.univ.erase i, (G.B j r)ᴸ (mVec j)) := by
      rw [map_sum]; exact Finset.sum_congr rfl fun j _ ↦ toEuclideanLin_mul_apply _ _ _
    rw [maxEntRiccatiLin_apply, playerLinearGrad_def, hsum, ← playerControlHessian_def]
    simp only [map_add]; abel
  have hneg : maxEntRiccatiLin G r Zn (fun j ↦ -(maxEntRiccatiGain G r j)ᴸ x -
      maxEntRiccatiOffset G r j) = fun i ↦ -(((G.B i r)ᵀ * Zn i)ᴸ ((G.A r)ᴸ x) +
        (G.B i r)ᵀᴸ (zn i)) := by
    rw [show (fun j ↦ -(maxEntRiccatiGain G r j)ᴸ x - maxEntRiccatiOffset G r j) =
        -(fun j ↦ (maxEntRiccatiGain G r j)ᴸ x) - maxEntRiccatiOffset G r from rfl, map_sub,
      map_neg, maxEntRiccatiGain_def, maxEntRiccatiOffset_def, hK x, hκ]
    funext i; simp only [Pi.sub_apply, Pi.neg_apply, toEuclideanLin_mul_apply]; module
  have hlin : (∀ i, mVec i = -(playerControlHessian G i r (Zn i))⁻¹ᴸ (playerLinearGrad G i r
      (Zn i) (zn i) x mVec)) ↔ maxEntRiccatiLin G r Zn mVec = fun i ↦ -(((G.B i r)ᵀ * Zn i)ᴸ
      ((G.A r)ᴸ x) + (G.B i r)ᵀᴸ (zn i)) := ⟨fun h ↦ funext fun i ↦ by
      have hHm := congrArg (playerControlHessian G i r (Zn i))ᴸ (h i)
      rw [map_neg, toEuclideanLin_mul_inv_cancel (hpd i)] at hHm
      have hi := hbr i; rw [hHm, neg_add_cancel, add_assoc] at hi
      exact eq_neg_of_add_eq_zero_left hi.symm, fun h i ↦ by
      have hi := hbr i; rw [congr_fun h i] at hi
      have hg := congrArg (playerControlHessian G i r (Zn i))⁻¹ᴸ
        (eq_neg_of_add_eq_zero_left (hi.trans (by abel)))
      rwa [toEuclideanLin_inv_mul_cancel (hpd i), map_neg] at hg⟩
  rw [hlin, ← hneg]
  exact ⟨fun h j ↦ congr_fun (hbij.injective h) j, fun h ↦ by rw [show mVec = _ from funext h]⟩
private lemma stage_feedback_equilibrium_and_unique {G : ClosedLoopKLLQGGame ι T nx m}
    (hG : G.WellPosed) (hME : G.HasUniqueMaxEntRiccatiSolution) (step : ι → (∀ j, Fin (T + 1) →
      Kernel (𝔼 nx) (𝔼 (m j))) → Fin (T + 1) → (𝔼 nx → EReal) → 𝔼 nx → EReal) (val : ι →
      (∀ j, Fin (T + 1) → Kernel (𝔼 nx) (𝔼 (m j))) → Fin (T + 2) → 𝔼 nx → EReal) (η : Fin (T + 2)
      → ι → ℝ) (polStar : ∀ i, Fin (T + 1) → Kernel (𝔼 nx) (𝔼 (m i))) (optMeas : ∀ i, Fin (T + 1)
      → 𝔼 (m i) → Measure (𝔼 (m i))) (devKer : ∀ i, Fin (T + 1) → 𝔼 (m i) →
      Kernel (𝔼 nx) (𝔼 (m i))) (lb : ∀ i, Fin (T + 1) → 𝔼 (m i) → ℝ → EReal) (hval_last :
      ∀ i pol x, val i pol (Fin.last (T + 1)) x = 0) (hval_castSucc : ∀ i pol t x, val i pol
      t.castSucc x = step i pol t (val i pol t.succ) x) (hval_congr : ∀ i pol₁ pol₂ s, (∀ j
      (t : Fin (T + 1)), s ≤ t.castSucc → pol₁ j t = pol₂ j t) → val i pol₁ s = val i pol₂ s)
    (hstep_mono : ∀ i pol r Znext znext ηnext (V : 𝔼 nx → EReal) x, (∀ j, IsAdmissibleLQGPolicy
      (pol j)) → (∀ z, (quadraticValue Znext znext ηnext z : EReal) ≤ V z) → step i pol r (fun z ↦
      (quadraticValue Znext znext ηnext z : EReal)) x ≤ step i pol r V x) (hpolStar_adm : ∀ i,
      IsAdmissibleLQGPolicy (polStar i)) (hpolStar_val : ∀ i s x, val i polStar s x =
      (quadraticValue (maxEntRiccatiZ G s i) (maxEntRiccatiz G s i) (η s i) x : EReal))
    (hpolStar_eq : ∀ i r x, polStar i r x = optMeas i r (-(maxEntRiccatiGain G r i)ᴸ x -
      maxEntRiccatiOffset G r i)) (hopt_mean : ∀ i r u, ∫ v, v ∂(optMeas i r u) = u) (hdev_adm :
      ∀ i r u, IsAdmissibleLQGPolicy (fun _ : Fin (T + 1) ↦ devKer i r u)) (hdev_apply : ∀ i r u
      x, devKer i r u x = optMeas i r u) (hvar : ∀ i r znext ηnext x pol, (∀ j,
      IsAdmissibleLQGPolicy (pol j)) →
      let Znext := maxEntRiccatiZ G r.succ i
      let H := playerControlHessian G i r Znext
      let g := playerLinearGrad G i r Znext znext x (fun j ↦ ∫ v, v ∂(pol j r x))
      let c := playerConstTerm G i r Znext znext ηnext x (fun j ↦ pol j r x)
      lb i r g c ≤ step i pol r (fun y ↦ (quadraticValue Znext znext ηnext y : EReal)) x ∧
      (step i pol r (fun y ↦ (quadraticValue Znext znext ηnext y : EReal)) x = lb i r g c ↔
        pol i r x = optMeas i r (-H⁻¹ᴸ g))) :
    let EqP (pol : ∀ i, Fin (T + 1) → Kernel (𝔼 nx) (𝔼 (m i))) : Prop :=
      (∀ i, pol i ∈ admissibleLQGPolicies T nx (m i)) ∧ (∀ i s x, val i pol s x ≠ ⊤ ∧
        val i pol s x ≠ ⊥) ∧ ∀ i, ∀ poli ∈ admissibleLQGPolicies T nx (m i), ∀ (t : Fin (T + 1))
        (x : 𝔼 nx), val i pol t.castSucc x ≤ val i (Function.update pol i poli) t.castSucc x
    EqP polStar ∧ ∀ pol', EqP pol' → pol' = polStar := by
  have hupd_adm {pol : ∀ j, Fin (T + 1) → Kernel (𝔼 nx) (𝔼 (m j))} {i : ι}
      {poli : Fin (T + 1) → Kernel (𝔼 nx) (𝔼 (m i))} (hpol : ∀ j, IsAdmissibleLQGPolicy (pol j))
      (hp : IsAdmissibleLQGPolicy poli) j :
      IsAdmissibleLQGPolicy (Function.update pol i poli j) := by
    by_cases hj : j = i
    · rw [hj, Function.update_self]; exact hp
    · rw [Function.update_of_ne hj]; exact hpol j
  have hvar_upd {pol : ∀ j, Fin (T + 1) → Kernel (𝔼 nx) (𝔼 (m j))} {i : ι}
      {poli : Fin (T + 1) → Kernel (𝔼 nx) (𝔼 (m i))} (hpol : ∀ j, IsAdmissibleLQGPolicy (pol j))
      (hp : IsAdmissibleLQGPolicy poli) (r : Fin (T + 1)) (x : 𝔼 nx) := by
    have h := hvar i r (maxEntRiccatiz G r.succ i) (η r.succ i) x (Function.update pol i poli)
      (hupd_adm hpol hp); dsimp only at h; rwa [playerLinearGrad_congr _ _ _ _ _ _ (mVec₂ :=
      fun j ↦ ∫ v, v ∂(pol j r x)) (fun j hj ↦ by simp [hj]), playerConstTerm_congr _ _ _ _ _ _
      _ (μ₂ := fun j ↦ pol j r x) (fun j hj ↦ by simp [hj])] at h
  refine ⟨⟨fun i ↦ mem_admissibleLQGPolicies_iff.mpr (hpolStar_adm i), fun i s x ↦ by
      rw [hpolStar_val]; exact ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩, fun i poli hpoli t x ↦
      ?_⟩, fun pol' hfbne ↦ ?_⟩
  · suffices hle : ∀ (s : Fin (T + 2)) (y : 𝔼 nx), val i polStar s y ≤ val i (Function.update
        polStar i poli) s y from hle t.castSucc x
    intro s; induction s using Fin.reverseInduction with
    | last => intro y; simp [hval_last]
    | cast r ih =>
      intro y; rw [hval_castSucc, hval_castSucc]; refine le_trans ?_ (hstep_mono i _ r _ _ _ _ y
        (hupd_adm hpolStar_adm (mem_admissibleLQGPolicies_iff.mp hpoli)) fun z ↦
        hpolStar_val i r.succ z ▸ ih z)
      rw [funext (hpolStar_val i r.succ)]; have hme := hvar i r (maxEntRiccatiz G r.succ i)
        (η r.succ i) y polStar hpolStar_adm; dsimp only at hme
      have hm_eq := ((playerControlHessian_inv_grad_eq_iff hG hME r y (fun j ↦ ∫ v, v ∂(polStar j
        r y))).mpr fun j ↦ by rw [hpolStar_eq j r y, hopt_mean]) i
      rw [hpolStar_eq i r y, hopt_mean] at hm_eq
      rw [hme.2.mpr ((hpolStar_eq i r y).trans (congrArg _ hm_eq))]
      exact (hvar_upd hpolStar_adm (mem_admissibleLQGPolicies_iff.mp hpoli) r y).1
  · have hpol_adm j := mem_admissibleLQGPolicies_iff.mp (hfbne.1 j)
    suffices hrec : ∀ (s : Fin (T + 2)) (i : ι) (t : Fin (T + 1)), s ≤ t.castSucc → pol' i t =
        polStar i t from funext fun i ↦ funext fun t ↦ hrec 0 i t (Fin.zero_le _)
    intro s; induction s using Fin.reverseInduction with
    | last => intro i t ht; exact absurd ht (not_le_of_gt t.castSucc_lt_last)
    | cast r ih =>
      let Zn := maxEntRiccatiZ G r.succ; let zn := maxEntRiccatiz G r.succ
      have hnext j y : val j pol' r.succ y = (quadraticValue (Zn j) (zn j) (η r.succ j) y :
          EReal) := (hval_congr j pol' polStar r.succ ih) ▸ hpolStar_val j r.succ y
      have hstage_eq j : pol' j r = polStar j r := by
        have hpol_eq (x : 𝔼 nx) (i : ι) : pol' i r x = optMeas i r (-(playerControlHessian G i r
            (Zn i))⁻¹ᴸ (playerLinearGrad G i r (Zn i) (zn i) x (fun j ↦ ∫ v, v ∂(pol' j r x))))
            := by
          set H := playerControlHessian G i r (Zn i)
          set g := playerLinearGrad G i r (Zn i) (zn i) x (fun j ↦ ∫ v, v ∂(pol' j r x))
          let devPol := Function.update (pol' i) r (devKer i r (-H⁻¹ᴸ g))
          have hdev_adm' := mem_admissibleLQGPolicies_iff.mpr ((hpol_adm i).update (hdev_adm i r
            (-H⁻¹ᴸ g)) r); have hfbne_i := hfbne.2.2 i devPol hdev_adm' r x
          have hv_dev : val i (Function.update pol' i devPol) r.succ = val i pol' r.succ :=
            (hval_congr i _ _ r.succ fun j t' ht' ↦ by
              by_cases hj : j = i
              · subst hj; simp [devPol, ne_of_gt (Fin.lt_def.mpr (Nat.lt_of_succ_le ht'))]
              · simp [hj]).symm
          have hstar := hvar i r (zn i) (η r.succ i) x pol' hpol_adm; dsimp only at hstar
          have hdev := hvar_upd hpol_adm (mem_admissibleLQGPolicies_iff.mp hdev_adm') r x
          rw [hval_castSucc, hval_castSucc, hv_dev, funext (hnext i),
            hdev.2.mpr (by simp [hdev_apply]; rfl)] at hfbne_i
          exact hstar.2.mp (le_antisymm hfbne_i hstar.1)
        refine Kernel.ext fun x ↦ ?_; have hm_j := (playerControlHessian_inv_grad_eq_iff hG hME
          r x (fun k ↦ ∫ v, v ∂(pol' k r x))).mp (fun i ↦ by rw [hpol_eq x i, hopt_mean]) j
        rw [hpol_eq x j, hopt_mean] at hm_j; rw [hpol_eq x j, hm_j, hpolStar_eq j r x]
      intro i t ht; exact (eq_or_lt_of_le ht).elim (fun h ↦ (Fin.castSucc_injective _ h).symm ▸
        hstage_eq i) (fun h ↦ ih i t (Fin.le_def.mpr (Nat.succ_le_of_lt (Fin.lt_def.mp h))))
private lemma backward_riccati_limit {α : Type*} {F : Filter α} (Gseq : α → ClosedLoopKLLQGGame
    ι T nx m) (Zlim : Fin (T + 2) → ι → Matrix nx nx ℝ) (zlim : Fin (T + 2) → ι → 𝔼 nx) (Klim :
    Fin (T + 1) → ∀ i, Matrix (m i) nx ℝ) (κlim : Fin (T + 1) → ∀ i, 𝔼 (m i)) (hZ_last : ∀ i,
    Zlim (Fin.last (T + 1)) i = 0) (hz_last : ∀ i, zlim (Fin.last (T + 1)) i = 0) (hstep : ∀ t :
    Fin (T + 1), (∀ i, Tendsto (fun k ↦ riccatiZ (Gseq k) t.succ i) F (𝓝 (Zlim t.succ i))) → (∀ i,
    Tendsto (fun k ↦ riccatiz (Gseq k) t.succ i) F (𝓝 (zlim t.succ i))) → (∀ᶠ k in F,
    Function.Bijective (coupledRiccatiLin (Gseq k) t (riccatiZ (Gseq k) t.succ))) ∧ (∀ i, Tendsto
    (fun k ↦ riccatiGain (Gseq k) t i) F (𝓝 (Klim t i))) ∧ (∀ i, Tendsto (fun k ↦ riccatiOffset
    (Gseq k) t i) F (𝓝 (κlim t i))) ∧ (∀ i, Tendsto (fun k ↦ riccatiZ (Gseq k) t.castSucc i) F
    (𝓝 (Zlim t.castSucc i))) ∧ (∀ i, Tendsto (fun k ↦ riccatiz (Gseq k) t.castSucc i) F (𝓝 (zlim
    t.castSucc i)))) : (∀ᶠ k in F, (Gseq k).HasUniqueRiccatiSolution) ∧ (∀ s i, Tendsto (fun k ↦
    riccatiZ (Gseq k) s i) F (𝓝 (Zlim s i))) ∧ (∀ s i, Tendsto (fun k ↦ riccatiz (Gseq k) s i) F
    (𝓝 (zlim s i))) ∧ (∀ t i, Tendsto (fun k ↦ riccatiGain (Gseq k) t i) F (𝓝 (Klim t i))) ∧
    (∀ t i, Tendsto (fun k ↦ riccatiOffset (Gseq k) t i) F (𝓝 (κlim t i))) := by
  have hB : ∀ s : Fin (T + 2), (∀ t : Fin (T + 1), s ≤ t.castSucc → (∀ᶠ k in F, Function.Bijective
        (coupledRiccatiLin (Gseq k) t (riccatiZ (Gseq k) t.succ))) ∧ (∀ i, Tendsto (fun k ↦
        riccatiGain (Gseq k) t i) F (𝓝 (Klim t i))) ∧ (∀ i, Tendsto (fun k ↦ riccatiOffset (Gseq
        k) t i) F (𝓝 (κlim t i)))) ∧ (∀ i, Tendsto (fun k ↦ riccatiZ (Gseq k) s i) F (𝓝 (Zlim s
      i))) ∧ (∀ i, Tendsto (fun k ↦ riccatiz (Gseq k) s i) F (𝓝 (zlim s i))) := by
    intro s; induction s using Fin.reverseInduction with
    | last => exact ⟨fun t ht ↦ absurd ht (not_le_of_gt t.castSucc_lt_last), fun i ↦ by
        simp [riccatiZ_last, hZ_last, tendsto_const_nhds], fun i ↦ by
        simp [riccatiz_last, hz_last, tendsto_const_nhds]⟩
    | cast t ih =>
      obtain ⟨ih_t, ihZ, ihz⟩ := ih; obtain ⟨hbij, hK, hκ, hZc, hzc⟩ := hstep t ihZ ihz
      exact ⟨fun r hr ↦ (eq_or_lt_of_le hr).elim (fun heq ↦ (Fin.castSucc_injective _ heq).symm ▸
        ⟨hbij, hK, hκ⟩) (fun hlt ↦ ih_t r (Fin.le_def.mpr (Nat.succ_le_of_lt (Fin.lt_def.mp
        hlt)))), hZc, hzc⟩
  have hsteps := fun t ↦ (hB 0).1 t (Fin.zero_le _)
  have huniq : ∀ᶠ k in F, (Gseq k).HasUniqueRiccatiSolution := by
    simpa [ClosedLoopKLLQGGame.hasUniqueRiccatiSolution_iff] using eventually_all.mpr fun t ↦
      (hsteps t).1
  exact ⟨huniq, fun s i ↦ (hB s).2.1 i, fun s i ↦ (hB s).2.2 i, fun t i ↦ (hsteps t).2.1 i,
    fun t i ↦ (hsteps t).2.2 i⟩

end SharedGameHelpers

/-! ### 1. Exploratory Entropic Cost Equilibrium (ECE) Equivalence (Corollary 1) -/

section EntropyPenaltyAndMaxEntGame

/-- Extended-real differential entropy penalty `-reg * h(μ)` for Exploratory Entropic Cost
Equilibrium (*ECE*): vanishes at `reg = 0`, returns `⊤` when `reg ≠ 0` and `h(μ) = ⊥`, and
equals `-reg * h(μ)` otherwise. -/
noncomputable def entropyPenalty {d : Type*} [Fintype d] (reg : ℝ) (μ : Measure (𝔼 d)) : EReal :=
  if reg = 0 then 0 else if multivariateDiffEntropy μ = ⊥ then ⊤
    else -(reg : EReal) * multivariateDiffEntropy μ
lemma entropyPenalty_def {d : Type*} [Fintype d] (reg : ℝ) (μ : Measure (𝔼 d)) : entropyPenalty
    reg μ = if reg = 0 then 0 else if multivariateDiffEntropy μ = ⊥ then ⊤ else -(reg : EReal) *
      multivariateDiffEntropy μ := by rfl
@[simp] lemma entropyPenalty_zero {d : Type*} [Fintype d] (μ : Measure (𝔼 d)) :
    entropyPenalty 0 μ = 0 := by simp [entropyPenalty]

/-- When `0 < reg` and `μ` has finite differential entropy (`≠ ⊥`, `≠ ⊤`), `entropyPenalty reg μ`
coerces the real value `-reg * (multivariateDiffEntropy μ).toReal`. -/
theorem entropyPenalty_of_pos_ne_bot {d : Type*} [Fintype d] {reg : ℝ} (hreg : 0 < reg)
    {μ : Measure (𝔼 d)} (hbot : multivariateDiffEntropy μ ≠ ⊥)
    (htop : multivariateDiffEntropy μ ≠ ⊤) :
    entropyPenalty reg μ = ((-reg * (multivariateDiffEntropy μ).toReal : ℝ) : EReal) := by
  rw [entropyPenalty_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hreg.ne'), ite_eq_right_iff.mpr
    (fun h ↦ absurd h hbot)]; nth_rw 1 [(EReal.coe_toReal htop hbot).symm]
  rw [← EReal.coe_neg, ← EReal.coe_mul]

/-- When `0 < reg` and `multivariateDiffEntropy μ = ⊥`, `entropyPenalty reg μ = ⊤`. -/
theorem entropyPenalty_eq_top_of_pos {d : Type*} [Fintype d] {reg : ℝ} (hreg : 0 < reg)
    {μ : Measure (𝔼 d)} (hbot : multivariateDiffEntropy μ = ⊥) : entropyPenalty reg μ = ⊤ := by
  rw [entropyPenalty_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hreg.ne'),
    ite_eq_left_iff.mpr (fun h ↦ absurd hbot h)]

/-- Exact differential-entropy penalty of a nondegenerate multivariate Gaussian `N(m, S)`. -/
theorem entropyPenalty_multivariateGaussian {d : Type*} [Fintype d] [DecidableEq d]
    {reg : ℝ} (hreg : 0 ≤ reg) (m : 𝔼 d) {S : Matrix d d ℝ} (hS : S.PosDef) :
    entropyPenalty reg (multivariateGaussian m S) = ((-reg * ((Fintype.card d : ℝ) / 2 *
      Real.log (2 * Real.pi * Real.exp 1) + 2⁻¹ * Real.log S.det) : ℝ) : EReal) := by
  rcases hreg.eq_or_lt with rfl | hpos
  · simp
  · have hent := multivariateDiffEntropy_multivariateGaussian m hS
    rw [entropyPenalty_of_pos_ne_bot hpos (hent ▸ EReal.coe_ne_bot _) (hent ▸ EReal.coe_ne_top _),
      hent, EReal.toReal_coe]

variable {ι : Type*} [Fintype ι] {T : ℕ} {X : Type*} [MeasurableSpace X]
  {m : ι → Type*} [∀ j, Fintype (m j)] {D : Type*} [MeasurableSpace D]

/-- Single-stage Bellman evaluation for the unguided Exploratory Entropic Cost Equilibrium
(*MaxEnt / ECE*) game, replacing KL divergence with `-λ^i h(π_t^i(·|x))`. -/
noncomputable def maxEntStageStep (G : KLGame ι T X (fun i ↦ 𝔼 (m i)) D) (i : ι)
    (pol : ∀ j, Fin (T + 1) → Kernel X (𝔼 (m j))) (t : Fin (T + 1)) (Vnext : X → EReal)
    (x : X) : EReal := by
  classical
  exact if (∀ᵐ p ∂((jointActionMeasure (fun j ↦ pol j t) x).prod (G.distLaw t)), Vnext
      (G.dyn t x p.1 p.2) ≠ ⊤ ∧ Vnext (G.dyn t x p.1 p.2) ≠ ⊥) ∧ Integrable (fun p : (∀ j,
      𝔼 (m j)) × D ↦ G.stageCost i t x p.1 + (Vnext (G.dyn t x p.1 p.2)).toReal)
      ((jointActionMeasure (fun j ↦ pol j t) x).prod (G.distLaw t)) then ((∫ p, (G.stageCost i
      t x p.1 + (Vnext (G.dyn t x p.1 p.2)).toReal) ∂((jointActionMeasure (fun j ↦ pol j t)
      x).prod (G.distLaw t)) : ℝ) : EReal) + entropyPenalty (G.regWeight i) (pol i t x) else ⊤
lemma maxEntStageStep_def (G : KLGame ι T X (fun i ↦ 𝔼 (m i)) D) (i : ι) (pol : ∀ j, Fin (T + 1)
    → Kernel X (𝔼 (m j))) (t : Fin (T + 1)) (Vnext : X → EReal) (x : X) :
    maxEntStageStep G i pol t Vnext x = by
      classical
      exact if (∀ᵐ p ∂((jointActionMeasure (fun j ↦ pol j t) x).prod (G.distLaw t)), Vnext
          (G.dyn t x p.1 p.2) ≠ ⊤ ∧ Vnext (G.dyn t x p.1 p.2) ≠ ⊥) ∧ Integrable (fun p : (∀ j,
          𝔼 (m j)) × D ↦ G.stageCost i t x p.1 + (Vnext (G.dyn t x p.1 p.2)).toReal)
          ((jointActionMeasure (fun j ↦ pol j t) x).prod (G.distLaw t)) then ((∫ p, (G.stageCost
          i t x p.1 + (Vnext (G.dyn t x p.1 p.2)).toReal) ∂((jointActionMeasure (fun j ↦ pol j t)
          x).prod (G.distLaw t)) : ℝ) : EReal) + entropyPenalty (G.regWeight i) (pol i t x) else ⊤
    := by rfl

/-- Evaluation of `maxEntStageStep` on an integrable real-valued continuation function `v`. -/
theorem maxEntStageStep_coe_of_integrable (G : KLGame ι T X (fun i ↦ 𝔼 (m i)) D) (i : ι)
    (pol : ∀ j, Fin (T + 1) → Kernel X (𝔼 (m j))) (t : Fin (T + 1)) (v : X → ℝ) (x : X)
    (hint : Integrable (fun p : (∀ j, 𝔼 (m j)) × D ↦ G.stageCost i t x p.1 +
      v (G.dyn t x p.1 p.2)) ((jointActionMeasure (fun j ↦ pol j t) x).prod (G.distLaw t))) :
    maxEntStageStep G i pol t (fun y ↦ (v y : EReal)) x = ((∫ p, (G.stageCost i t x p.1 +
      v (G.dyn t x p.1 p.2)) ∂((jointActionMeasure (fun j ↦ pol j t) x).prod (G.distLaw t)) :
      ℝ) : EReal) + entropyPenalty (G.regWeight i) (pol i t x) := by
  rw [maxEntStageStep_def]; split_ifs with h
  · simp only [EReal.toReal_coe]
  · exact absurd ⟨ae_of_all _ fun _ ↦ ⟨EReal.coe_ne_top _, EReal.coe_ne_bot _⟩,
      by simpa only [EReal.toReal_coe] using hint⟩ h

/-- Monotonicity of `maxEntStageStep` from an integrable real continuation lower bound. -/
theorem maxEntStageStep_mono_of_coe_le (G : KLGame ι T X (fun i ↦ 𝔼 (m i)) D) (i : ι)
    (pol : ∀ j, Fin (T + 1) → Kernel X (𝔼 (m j))) (t : Fin (T + 1)) {v : X → ℝ}
    {Vnext : X → EReal} (hle : ∀ y, (v y : EReal) ≤ Vnext y) (x : X)
    (hint : Integrable (fun p : (∀ j, 𝔼 (m j)) × D ↦ G.stageCost i t x p.1 +
      v (G.dyn t x p.1 p.2)) ((jointActionMeasure (fun j ↦ pol j t) x).prod (G.distLaw t))) :
    maxEntStageStep G i pol t (fun y ↦ (v y : EReal)) x ≤ maxEntStageStep G i pol t Vnext x := by
  rw [maxEntStageStep_coe_of_integrable G i pol t v x hint, maxEntStageStep_def]
  split_ifs with hV
  · refine add_le_add (EReal.coe_le_coe_iff.mpr (integral_mono_ae hint hV.2 ?_)) le_rfl
    filter_upwards [hV.1] with p hp; have hp_le := hle (G.dyn t x p.1 p.2)
    rw [← EReal.coe_toReal hp.1 hp.2, EReal.coe_le_coe_iff] at hp_le; linarith
  · exact le_top

/-- Stage congruence of `maxEntStageStep`. -/
theorem maxEntStageStep_congr_stage (G : KLGame ι T X (fun i ↦ 𝔼 (m i)) D) (i : ι)
    {pol₁ pol₂ : ∀ j, Fin (T + 1) → Kernel X (𝔼 (m j))} {t : Fin (T + 1)}
    (ht : ∀ j, pol₁ j t = pol₂ j t) {V₁ V₂ : X → EReal} (hV : V₁ = V₂) (x : X) :
    maxEntStageStep G i pol₁ t V₁ x = maxEntStageStep G i pol₂ t V₂ x := by
  have hfun : (fun j ↦ pol₁ j t) = fun j ↦ pol₂ j t := funext ht
  have hent :
      entropyPenalty (G.regWeight i) (pol₁ i t x) =
        entropyPenalty (G.regWeight i) (pol₂ i t x) := by
    rw [ht i]
  subst hV
  rw [maxEntStageStep_def, maxEntStageStep_def, hfun, hent]

/-- Backward dynamic-programming ECE cost-to-go $V_t^{i,\mathrm{ECE}}(\pi, x)$ in `EReal`. -/
noncomputable def maxEntPolicyValue (G : KLGame ι T X (fun i ↦ 𝔼 (m i)) D) (i : ι)
    (pol : ∀ j, Fin (T + 1) → Kernel X (𝔼 (m j))) : Fin (T + 2) → X → EReal :=
  Fin.reverseInduction (fun _ ↦ 0) (fun t Vnext x ↦ maxEntStageStep G i pol t Vnext x)
@[simp] lemma maxEntPolicyValue_last (G : KLGame ι T X (fun i ↦ 𝔼 (m i)) D) (i : ι) (pol : ∀ j,
    Fin (T + 1) → Kernel X (𝔼 (m j))) (x : X) :
    maxEntPolicyValue G i pol (Fin.last (T + 1)) x = 0 :=
  congr_fun (@Fin.reverseInduction_last _ (fun _ ↦ X → EReal) (fun _ ↦ 0)
    (fun t Vnext y ↦ maxEntStageStep G i pol t Vnext y)) x
@[simp] lemma maxEntPolicyValue_castSucc (G : KLGame ι T X (fun i ↦ 𝔼 (m i)) D) (i : ι)
    (pol : ∀ j, Fin (T + 1) → Kernel X (𝔼 (m j))) (t : Fin (T + 1)) (x : X) :
    maxEntPolicyValue G i pol t.castSucc x =
      maxEntStageStep G i pol t (maxEntPolicyValue G i pol t.succ) x :=
  congr_fun (@Fin.reverseInduction_castSucc _ (fun _ ↦ X → EReal) (fun _ ↦ 0)
    (fun s Vnext y ↦ maxEntStageStep G i pol s Vnext y) t) x

/-- If two policy profiles agree at all stages `≥ s`, then their ECE cost-to-go functions agree
at index `s`. -/
theorem maxEntPolicyValue_congr_of_le (G : KLGame ι T X (fun i ↦ 𝔼 (m i)) D) (i : ι)
    {pol₁ pol₂ : ∀ j, Fin (T + 1) → Kernel X (𝔼 (m j))} (s : Fin (T + 2))
    (h : ∀ j (t : Fin (T + 1)), s ≤ t.castSucc → pol₁ j t = pol₂ j t) :
    maxEntPolicyValue G i pol₁ s = maxEntPolicyValue G i pol₂ s := by
  induction s using Fin.reverseInduction with
  | last => ext x; simp
  | cast t ih =>
    ext x; simp only [maxEntPolicyValue_castSucc]; exact maxEntStageStep_congr_stage G i
      (fun j ↦ h j t le_rfl) (ih fun j r hr ↦ h j r (le_trans t.castSucc_le_succ hr)) x

/-- **Exploratory Entropic Cost Equilibrium (ECE)** of the unguided maximum-entropy dynamic game:
`polStar` lies in `adm`, has finite real ECE cost-to-go at every stage and state, and no player
can strictly reduce `maxEntPolicyValue` at any subgame `(t, x)` by deviating in `adm`. -/
def IsMaxEntFeedbackEquilibrium [DecidableEq ι] (G : KLGame ι T X (fun i ↦ 𝔼 (m i)) D)
    (adm : ∀ i, Set (Fin (T + 1) → Kernel X (𝔼 (m i))))
    (polStar : ∀ i, Fin (T + 1) → Kernel X (𝔼 (m i))) : Prop :=
  (∀ i, polStar i ∈ adm i) ∧ (∀ i (s : Fin (T + 2)) (x : X), maxEntPolicyValue G i polStar s x ≠ ⊤
    ∧ maxEntPolicyValue G i polStar s x ≠ ⊥) ∧ ∀ i, ∀ poli ∈ adm i, ∀ (t : Fin (T + 1)) (x : X),
    maxEntPolicyValue G i polStar t.castSucc x ≤
      maxEntPolicyValue G i (Function.update polStar i poli) t.castSucc x
lemma isMaxEntFeedbackEquilibrium_def [DecidableEq ι] (G : KLGame ι T X (fun i ↦ 𝔼 (m i)) D)
    (adm : ∀ i, Set (Fin (T + 1) → Kernel X (𝔼 (m i)))) (polStar : ∀ i, Fin (T + 1) → Kernel X
      (𝔼 (m i))) : IsMaxEntFeedbackEquilibrium G adm polStar = ((∀ i, polStar i ∈ adm i) ∧ (∀ i
      (s : Fin (T + 2)) (x : X), maxEntPolicyValue G i polStar s x ≠ ⊤ ∧ maxEntPolicyValue G i
      polStar s x ≠ ⊥) ∧ ∀ i, ∀ poli ∈ adm i, ∀ (t : Fin (T + 1)) (x : X), maxEntPolicyValue G i
      polStar t.castSucc x ≤ maxEntPolicyValue G i (Function.update polStar i poli) t.castSucc x)
    := by rfl
@[simp] lemma isMaxEntFeedbackEquilibrium_iff [DecidableEq ι] {G : KLGame ι T X (fun i ↦ 𝔼 (m i))
    D} {adm : ∀ i, Set (Fin (T + 1) → Kernel X (𝔼 (m i)))} {polStar : ∀ i, Fin (T + 1) → Kernel X
      (𝔼 (m i))} : IsMaxEntFeedbackEquilibrium G adm polStar ↔ (∀ i, polStar i ∈ adm i) ∧ (∀ i
      (s : Fin (T + 2)) (x : X), maxEntPolicyValue G i polStar s x ≠ ⊤ ∧ maxEntPolicyValue G i
      polStar s x ≠ ⊥) ∧ ∀ i, ∀ poli ∈ adm i, ∀ (t : Fin (T + 1)) (x : X), maxEntPolicyValue G i
      polStar t.castSucc x ≤ maxEntPolicyValue G i (Function.update polStar i poli) t.castSucc x
    := by rfl

end EntropyPenaltyAndMaxEntGame

section MaxEntEquilibrium

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ℕ} {nx : Type*} [Fintype nx]
  [DecidableEq nx] {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]

omit [DecidableEq ι] in
/-- Single-stage backward update of the scalar ECE value constant $\eta_t^{i,\mathrm{ECE}}$. -/
noncomputable def maxEntStepEta (G : ClosedLoopKLLQGGame ι T nx m) (i : ι) (t : Fin (T + 1))
    (Znext : Matrix nx nx ℝ) (znext : 𝔼 nx) (ηnext : ℝ) (κ : ∀ j, 𝔼 (m j))
    (covStar : ∀ j, Matrix (m j) (m j) ℝ) : ℝ :=
  ηnext + 2⁻¹ * ∑ j, ((G.R i j t * covStar j).trace + ⟪κ j, (G.R i j t)ᴸ (κ j)⟫) +
    2⁻¹ * ((Znext * G.distCov).trace + ∑ j, (((G.B j t)ᵀ * Znext * G.B j t) * covStar j).trace +
      ⟪closedLoopDrift G t κ, Znextᴸ (closedLoopDrift G t κ)⟫) + ⟪znext, closedLoopDrift G t κ⟫ -
    G.regWeight i * ((Fintype.card (m i) : ℝ) / 2 * Real.log (2 * Real.pi * Real.exp 1) +
      2⁻¹ * Real.log (covStar i).det)
omit [DecidableEq ι] in
lemma maxEntStepEta_def (G : ClosedLoopKLLQGGame ι T nx m) (i : ι) (t : Fin (T + 1)) (Znext :
    Matrix nx nx ℝ) (znext : 𝔼 nx) (ηnext : ℝ) (κ : ∀ j, 𝔼 (m j)) (covStar : ∀ j, Matrix (m j)
    (m j) ℝ) : maxEntStepEta G i t Znext znext ηnext κ covStar = ηnext + 2⁻¹ * ∑ j, ((G.R i j t *
      covStar j).trace + ⟪κ j, (G.R i j t)ᴸ (κ j)⟫) + 2⁻¹ * ((Znext * G.distCov).trace + ∑ j,
      (((G.B j t)ᵀ * Znext * G.B j t) * covStar j).trace + ⟪closedLoopDrift G t κ, Znextᴸ
      (closedLoopDrift G t κ)⟫) + ⟪znext, closedLoopDrift G t κ⟫ - G.regWeight i *
      ((Fintype.card (m i) : ℝ) / 2 * Real.log (2 * Real.pi * Real.exp 1) + 2⁻¹ * Real.log
      (covStar i).det) := by rfl

/-- Backward ECE scalar value constants $\eta_s^{i,\mathrm{ECE}}$ along `maxEntRiccatiPolicy`. -/
noncomputable def maxEntEta (G : ClosedLoopKLLQGGame ι T nx m) : Fin (T + 2) → ι → ℝ :=
  Fin.reverseInduction 0 fun t ηnext i ↦ maxEntStepEta G i t (maxEntRiccatiZ G t.succ i)
    (maxEntRiccatiz G t.succ i) (ηnext i) (maxEntRiccatiOffset G t) (maxEntRiccatiCov G t)
@[simp] lemma maxEntEta_last (G : ClosedLoopKLLQGGame ι T nx m) (i : ι) :
    maxEntEta G (Fin.last (T + 1)) i = 0 :=
  congr_fun (@Fin.reverseInduction_last _ (fun _ ↦ ι → ℝ) 0 fun t ηnext j ↦
    maxEntStepEta G j t (maxEntRiccatiZ G t.succ j) (maxEntRiccatiz G t.succ j)
      (ηnext j) (maxEntRiccatiOffset G t) (maxEntRiccatiCov G t)) i
@[simp] lemma maxEntEta_castSucc (G : ClosedLoopKLLQGGame ι T nx m) (t : Fin (T + 1)) (i : ι) :
    maxEntEta G t.castSucc i = maxEntStepEta G i t (maxEntRiccatiZ G t.succ i) (maxEntRiccatiz G
      t.succ i) (maxEntEta G t.succ i) (maxEntRiccatiOffset G t) (maxEntRiccatiCov G t) :=
  congr_fun (@Fin.reverseInduction_castSucc _ (fun _ ↦ ι → ℝ) 0 (fun s ηnext j ↦
    maxEntStepEta G j s (maxEntRiccatiZ G s.succ j) (maxEntRiccatiz G s.succ j)
      (ηnext j) (maxEntRiccatiOffset G s) (maxEntRiccatiCov G s)) t) i

/-- Under `G.WellPosed`, `maxEntRiccatiPolicy G i` belongs to `IsAdmissibleLQGPolicy`. -/
theorem isAdmissibleLQGPolicy_maxEntRiccatiPolicy {G : ClosedLoopKLLQGGame ι T nx m}
    (hG : G.WellPosed) (i : ι) : IsAdmissibleLQGPolicy (maxEntRiccatiPolicy G i) :=
  (funext (maxEntRiccatiPolicy_def G i) : maxEntRiccatiPolicy G i = fun t ↦ affineGaussianKernel
    (maxEntRiccatiGain G t i) (maxEntRiccatiOffset G t i) (maxEntRiccatiCov G t i)) ▸
    isAdmissibleLQGPolicy_affineGaussianKernel _ _ _ fun t ↦
      (posDef_maxEntRiccatiCov hG t i).posSemidef

omit [DecidableEq ι] in
private lemma stage_expectation_affineGaussianKernel {G : ClosedLoopKLLQGGame ι T nx m}
    (hG : G.WellPosed) (i : ι) (t : Fin (T + 1)) {Znext : Matrix nx nx ℝ} (hZ : Znext.IsHermitian)
    (znext : 𝔼 nx) (ηnext : ℝ) (K : ∀ j, Matrix (m j) nx ℝ) (κ : ∀ j, 𝔼 (m j)) {covStar : ∀ j,
      Matrix (m j) (m j) ℝ} (hcov : ∀ j, (covStar j).PosDef) (x : 𝔼 nx) :
    ∫ p, (G.toKLGame.stageCost i t x p.1 + quadraticValue Znext znext ηnext
        (G.toKLGame.dyn t x p.1 p.2)) ∂((Measure.pi (fun j ↦ affineGaussianKernel (K j) (κ j)
      (covStar j) x)).prod (G.toKLGame.distLaw t)) = quadraticValue (maxEntStepZ G i t Znext K)
      (maxEntStepz G i t Znext znext K κ) (maxEntStepEta G i t Znext znext ηnext κ covStar +
        G.regWeight i * ((Fintype.card (m i) : ℝ) / 2 * Real.log (2 * Real.pi * Real.exp 1) +
        2⁻¹ * Real.log (covStar i).det)) x := by
  have hfull := stage_expectation_add_klDiv_affineGaussianKernel hG i t hZ znext ηnext K κ hcov x
  rw [ClosedLoopKLLQGGame.toKLGame_refPolicy, affineGaussianKernel_apply,
    affineGaussianKernel_apply, toReal_klDiv_multivariateGaussian _ _ (hcov i) (hG.refCov_pd i t),
    (by rw [map_sub, LinearMap.sub_apply]; abel : (-(G.refGain i t)ᴸ x - G.refOffset i t) -
      (-(K i)ᴸ x - κ i) = (K i - G.refGain i t)ᴸ x + (κ i - G.refOffset i t)),
    inner_add_toEuclideanLin_self (K i - G.refGain i t) (hG.refCov_pd i t).inv.isHermitian x
      (κ i - G.refOffset i t), quadraticValue_def, stepZ_def, stepz_def, stepEta_def] at hfull
  rw [quadraticValue_def, maxEntStepZ_def, maxEntStepz_def, maxEntStepEta_def]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, inner_add_left,
    inner_add_right, real_inner_smul_right, real_inner_smul_left] at hfull ⊢; linarith

/-- Single-stage ECE value identity along `maxEntRiccatiPolicy`. -/
theorem maxEntStageStep_maxEntRiccatiPolicy {G : ClosedLoopKLLQGGame ι T nx m} (hG : G.WellPosed)
    (i : ι) (t : Fin (T + 1)) (x : 𝔼 nx) : maxEntStageStep G.toKLGame i (maxEntRiccatiPolicy G) t
      (fun y ↦ (quadraticValue (maxEntRiccatiZ G t.succ i) (maxEntRiccatiz G t.succ i)
        (maxEntEta G t.succ i) y : EReal)) x = (quadraticValue (maxEntRiccatiZ G t.castSucc i)
      (maxEntRiccatiz G t.castSucc i) (maxEntEta G t.castSucc i) x : EReal) := by
  rw [maxEntStageStep_coe_of_integrable _ _ _ _ _ _ (integrable_joint_quad G i t _ _ _ x
      (maxEntRiccatiPolicy G) (isAdmissibleLQGPolicy_maxEntRiccatiPolicy hG)),
    ClosedLoopKLLQGGame.toKLGame_regWeight, maxEntRiccatiPolicy_apply,
    entropyPenalty_multivariateGaussian (hG.reg_pos i).le _ (posDef_maxEntRiccatiCov hG t i),
    ← EReal.coe_add, EReal.coe_eq_coe_iff]
  simp only [maxEntRiccatiPolicy_def, jointActionMeasure_def]
  rw [stage_expectation_affineGaussianKernel hG i t (posSemidef_maxEntRiccatiZ hG
      t.succ i).isHermitian _ _ _ _ (posDef_maxEntRiccatiCov hG t) x,
    maxEntRiccatiZ_castSucc, maxEntRiccatiz_castSucc, maxEntEta_castSucc]
  simp_rw [quadraticValue_def]; ring

/-- Exact quadratic formula for `maxEntPolicyValue G.toKLGame i (maxEntRiccatiPolicy G) s x`. -/
theorem maxEntPolicyValue_maxEntRiccatiPolicy {G : ClosedLoopKLLQGGame ι T nx m}
    (hG : G.WellPosed) (i : ι) (s : Fin (T + 2)) (x : 𝔼 nx) :
    maxEntPolicyValue G.toKLGame i (maxEntRiccatiPolicy G) s x =
      (quadraticValue (maxEntRiccatiZ G s i) (maxEntRiccatiz G s i) (maxEntEta G s i) x :
        EReal) := by
  induction s using Fin.reverseInduction generalizing x with
  | last => simp
  | cast t ih =>
    rw [maxEntPolicyValue_castSucc, funext ih]; exact maxEntStageStep_maxEntRiccatiPolicy hG i t x

private lemma maxEnt_tilt_cov_eq {d : Type*} [Fintype d] [DecidableEq d] {reg : ℝ}
    (hreg : 0 < reg) {H : Matrix d d ℝ} (hH : H.PosDef) :
    gaussianTiltCov reg ((2 * reg) • H⁻¹) ((2⁻¹ : ℝ) • H) = (reg⁻¹ • H)⁻¹ := by
  rw [gaussianTiltCov_def, inv_smul_matrix (by positivity) (isUnit_iff_ne_zero.mpr
      hH.inv.det_pos.ne'), Matrix.nonsing_inv_nonsing_inv H (isUnit_iff_ne_zero.mpr
      hH.det_pos.ne'), smul_smul, ← add_smul]; congr 2; field_simp [hreg.ne']; ring

/-- **Stage ECE variational decomposition**: using the auxiliary Gaussian
$\gamma_{\mathrm{aux}} = \mathcal{N}(0, 2 \lambda^i H^{-1})$ and half-Hessian
$\tilde{H} = \frac{1}{2} H$, `maxEntStageStep` equals `∫ q dμ_i + entropyPenalty`, is bounded
below by the scaled Gibbs free energy of $(\gamma_{\mathrm{aux}}, \lambda^i, \tilde{q})$, and
attains equality uniquely at $\mathcal{N}(-H^{-1} g, \lambda^i H^{-1})$. -/
theorem maxEntStageStep_quadratic_eq_and_le {G : ClosedLoopKLLQGGame ι T nx m} (hG : G.WellPosed)
    (i : ι) (t : Fin (T + 1)) {Znext : Matrix nx nx ℝ} (hZ : Znext.PosSemidef)
    (znext : 𝔼 nx) (ηnext : ℝ) (x : 𝔼 nx) (pol : ∀ j, Fin (T + 1) → Kernel (𝔼 nx) (𝔼 (m j)))
    (hpol : ∀ j, IsAdmissibleLQGPolicy (pol j)) :
    let μ : ∀ j, Measure (𝔼 (m j)) := fun j ↦ pol j t x
    let H := playerControlHessian G i t Znext
    let g := playerLinearGrad G i t Znext znext x (fun j ↦ ∫ v, v ∂(μ j))
    let c := playerConstTerm G i t Znext znext ηnext x μ
    let q := fun u ↦ 2⁻¹ * ⟪u, Hᴸ u⟫ + ⟪g, u⟫ + c
    let γAux : Measure (𝔼 (m i)) := multivariateGaussian 0 ((2 * G.regWeight i) • H⁻¹)
    let HTilde := (2⁻¹ : ℝ) • H
    let C₀ := G.regWeight i * ((Fintype.card (m i) : ℝ) / 2 * Real.log (2 * Real.pi) +
      2⁻¹ * Real.log ((2 * G.regWeight i) • H⁻¹).det)
    let qTilde := fun u ↦ 2⁻¹ * ⟪u, HTildeᴸ u⟫ + ⟪g, u⟫ + (c - C₀)
    maxEntStageStep G.toKLGame i pol t (fun y ↦ (quadraticValue Znext znext ηnext y : EReal)) x =
      ((∫ u, q u ∂(μ i) : ℝ) : EReal) + entropyPenalty (G.regWeight i) (μ i) ∧
    ((scaledGibbsFreeEnergy γAux (G.regWeight i) qTilde : ℝ) : EReal) ≤
      maxEntStageStep G.toKLGame i pol t
        (fun y ↦ (quadraticValue Znext znext ηnext y : EReal)) x ∧
    (maxEntStageStep G.toKLGame i pol t
        (fun y ↦ (quadraticValue Znext znext ηnext y : EReal)) x =
      ((scaledGibbsFreeEnergy γAux (G.regWeight i) qTilde : ℝ) : EReal) ↔
      μ i = multivariateGaussian (-H⁻¹ᴸ g) (((G.regWeight i)⁻¹ • H)⁻¹)) := by
  intro μ H g c q γAux HTilde C₀ qTilde; have hpol' j := isAdmissibleLQGPolicy_iff.mp (hpol j)
  have _ j : IsProbabilityMeasure (μ j) := ((hpol' j).1 t).isProbabilityMeasure x
  have hmem j : MemLp id 2 (μ j) := (hpol' j).2.1 t x; have hreg := hG.reg_pos i
  have hH := posDef_playerControlHessian (hG.R_diag_pd i t) hZ
  have hcov : ((2 * G.regWeight i) • H⁻¹).PosDef := hH.inv.smul (by positivity)
  have hHT : HTilde.PosDef := hH.smul (by norm_num)
  have hpost : scaledGibbsPosterior γAux (G.regWeight i) qTilde =
      multivariateGaussian (-H⁻¹ᴸ g) (((G.regWeight i)⁻¹ • H)⁻¹) := by
    rw [scaledGibbsPosterior_multivariateGaussian_quad hreg 0 hcov hHT.posSemidef g (c - C₀),
      gaussianTiltMean_def, maxEnt_tilt_cov_eq hreg hH, inv_smul_matrix (inv_ne_zero hreg.ne')
      (isUnit_iff_ne_zero.mpr hH.det_pos.ne'), inv_inv, map_zero, add_zero]
    simp only [map_neg, map_smul, LinearMap.smul_apply, smul_smul, inv_mul_cancel₀ hreg.ne',
      one_smul]; dsimp only [H]
  have heq : maxEntStageStep G.toKLGame i pol t (fun y ↦ (quadraticValue Znext znext ηnext y :
      EReal)) x = ((∫ u, q u ∂(μ i) : ℝ) : EReal) + entropyPenalty (G.regWeight i) (μ i) := by
    rw [maxEntStageStep_coe_of_integrable _ _ _ _ _ _ (integrable_joint_quad G i t Znext znext
      ηnext x pol hpol), ClosedLoopKLLQGGame.toKLGame_regWeight, jointActionMeasure_def,
      stage_expectation_quadraticValue hG i t hZ.isHermitian znext ηnext x μ hmem]
  refine ⟨heq, ?_⟩; by_cases hbot : multivariateDiffEntropy (μ i) = ⊥
  · rw [heq, entropyPenalty_eq_top_of_pos hreg hbot, EReal.coe_add_top]
    exact ⟨le_top, ⟨fun ht ↦ absurd ht (EReal.coe_ne_top _).symm, fun hμ ↦ False.elim
      (EReal.coe_ne_bot _ (hbot ▸ hμ ▸ (multivariateDiffEntropy_multivariateGaussian (-H⁻¹ᴸ g)
        (hH.smul (inv_pos.mpr hreg)).inv).symm))⟩⟩
  · have hkl : klDiv (μ i) γAux ≠ ∞ := fun hk ↦ by
      have hb := klDiv_multivariateGaussian_eq_neg_multivariateDiffEntropy_add (hmem i) 0 hcov
      rw [hk, EReal.coe_ennreal_top] at hb; exact EReal.add_ne_top (fun hn ↦ hbot (by
        simpa using congrArg Neg.neg hn)) (EReal.coe_ne_top _) hb.symm
    have hbr : (∫ u, q u ∂(μ i)) - G.regWeight i * (multivariateDiffEntropy (μ i)).toReal =
        (∫ u, qTilde u ∂(μ i)) + G.regWeight i * (klDiv (μ i) γAux).toReal := by
      rw [klDiv_gaussian_eq_neg_multivariateDiffEntropy_add (hmem i) hbot (G.regWeight i) 0 hcov,
        integral_quad_of_memLp_two (hmem i) hH.isHermitian g c, integral_quad_of_memLp_two
        (hmem i) hHT.isHermitian g (c - C₀), sub_zero, inv_smul_matrix (by positivity)
        (isUnit_iff_ne_zero.mpr hH.inv.det_pos.ne'), Matrix.nonsing_inv_nonsing_inv H
        (isUnit_iff_ne_zero.mpr hH.det_pos.ne')]
      simp only [HTilde, Matrix.smul_mul, Matrix.trace_smul, map_smul, LinearMap.smul_apply,
        real_inner_smul_right, smul_eq_mul]; field_simp [hreg.ne']; ring
    rw [heq, entropyPenalty_of_pos_ne_bot hreg hbot (multivariateDiffEntropy_ne_top_of_memLp_two
      (hmem i)), ← EReal.coe_add, neg_mul, ← sub_eq_add_neg, hbr, ← hpost]
    have hmeas : AEMeasurable qTilde γAux := Continuous.aemeasurable (by fun_prop)
    obtain ⟨M, hM⟩ := bddBelow_quad_of_posDef hHT g (c - C₀)
    have hint : Integrable qTilde (μ i) := (((by simpa using
      integrable_inner_toEuclideanLin_sub_of_memLp_two (hmem i) HTilde 0 : Integrable (fun u :
      𝔼 (m i) ↦ ⟪u, HTildeᴸ u⟫) (μ i)).const_mul _).add (Integrable.const_inner (𝕜 := ℝ) g
      ((hmem i).integrable one_le_two))).add (integrable_const _)
    exact ⟨EReal.coe_le_coe_iff.mpr (scaledGibbsFreeEnergy_le_integral_add_mul_klDiv hreg hmeas
      ⟨M, ae_of_all _ hM⟩ hint hkl), EReal.coe_eq_coe_iff.trans
      (integral_add_mul_klDiv_eq_scaledGibbsFreeEnergy_iff hreg hmeas ⟨M, ae_of_all _ hM⟩ hint
      hkl)⟩

private lemma maxEntRiccati_eq_and_unique {G : ClosedLoopKLLQGGame ι T nx m} (hG : G.WellPosed)
    (hME : G.HasUniqueMaxEntRiccatiSolution) : IsMaxEntFeedbackEquilibrium G.toKLGame (fun i ↦
      admissibleLQGPolicies T nx (m i)) (maxEntRiccatiPolicy G) ∧ ∀ pol',
      IsMaxEntFeedbackEquilibrium G.toKLGame (fun i ↦ admissibleLQGPolicies T nx (m i)) pol' →
      pol' = maxEntRiccatiPolicy G := by
  simpa only [isMaxEntFeedbackEquilibrium_iff] using stage_feedback_equilibrium_and_unique hG hME
    (maxEntStageStep G.toKLGame) (maxEntPolicyValue G.toKLGame) (maxEntEta G)
    (maxEntRiccatiPolicy G) (fun i r u ↦ multivariateGaussian u (maxEntRiccatiCov G r i))
    (fun i r u ↦ constGaussianKernel u (maxEntRiccatiCov G r i)) (fun i r g c ↦
      let H := playerControlHessian G i r (maxEntRiccatiZ G r.succ i)
      let C₀ := G.regWeight i * ((Fintype.card (m i) : ℝ) / 2 * Real.log (2 * Real.pi) +
        2⁻¹ * Real.log ((2 * G.regWeight i) • H⁻¹).det)
      ((scaledGibbsFreeEnergy (multivariateGaussian 0 ((2 * G.regWeight i) • H⁻¹)) (G.regWeight i)
        (fun u ↦ 2⁻¹ * ⟪u, ((2⁻¹ : ℝ) • H)ᴸ u⟫ + ⟪g, u⟫ + (c - C₀)) : ℝ) : EReal))
    (maxEntPolicyValue_last _) (maxEntPolicyValue_castSucc _) (fun i _ _ s h ↦
      maxEntPolicyValue_congr_of_le _ i s h) (fun i pol r Z z η V x hpol hle ↦
      maxEntStageStep_mono_of_coe_le _ i pol r hle x (integrable_joint_quad G i r Z z η x pol
      hpol)) (isAdmissibleLQGPolicy_maxEntRiccatiPolicy hG) (maxEntPolicyValue_maxEntRiccatiPolicy
      hG) (maxEntRiccatiPolicy_apply G) (fun _ _ _ ↦ integral_id_multivariateGaussian) (fun i r u
      ↦ isAdmissibleLQGPolicy_constGaussianKernel (fun _ ↦ u) (fun _ ↦ maxEntRiccatiCov G r i)
      (fun _ ↦ (posDef_maxEntRiccatiCov hG r i).posSemidef)) (fun _ _ _ _ ↦
      constGaussianKernel_apply _ _ _) (fun i r znext ηnext x pol hpol ↦ by simpa only
      [maxEntRiccatiCov_def] using (maxEntStageStep_quadratic_eq_and_le hG i r
      (posSemidef_maxEntRiccatiZ hG r.succ i) znext ηnext x pol hpol).2)

/-- **Corollary 1 (ECE existence & optimality)**: under `G.WellPosed` and
`G.HasUniqueMaxEntRiccatiSolution`, `maxEntRiccatiPolicy G` is an Exploratory Entropic Cost
Equilibrium of `G.toKLGame` over `admissibleLQGPolicies`. -/
theorem closedLoop_maxEntRiccatiPolicy_isMaxEntFeedbackEquilibrium
    {G : ClosedLoopKLLQGGame ι T nx m} (hG : G.WellPosed)
    (hME : G.HasUniqueMaxEntRiccatiSolution) :
    IsMaxEntFeedbackEquilibrium G.toKLGame (fun i ↦ admissibleLQGPolicies T nx (m i))
      (maxEntRiccatiPolicy G) := (maxEntRiccati_eq_and_unique hG hME).1

/-- **Corollary 1 (ECE uniqueness)**: under `G.WellPosed` and `G.HasUniqueMaxEntRiccatiSolution`,
`maxEntRiccatiPolicy G` is the unique Exploratory Entropic Cost Equilibrium of `G.toKLGame` over
`admissibleLQGPolicies`. -/
theorem closedLoop_existsUnique_maxEntFeedbackEquilibrium {G : ClosedLoopKLLQGGame ι T nx m}
    (hG : G.WellPosed) (hME : G.HasUniqueMaxEntRiccatiSolution) :
    ∃! polStar : ∀ i, Fin (T + 1) → Kernel (𝔼 nx) (𝔼 (m i)),
      IsMaxEntFeedbackEquilibrium G.toKLGame (fun i ↦ admissibleLQGPolicies T nx (m i))
        polStar :=
  let h := maxEntRiccati_eq_and_unique hG hME; ⟨maxEntRiccatiPolicy G, h.1, h.2⟩

/-- Open-loop specialization of `closedLoop_existsUnique_maxEntFeedbackEquilibrium` for
Corollary 1. -/
theorem openLoop_existsUnique_maxEntFeedbackEquilibrium {G₀ : KLLQGGame ι T nx m}
    (hG₀ : G₀.WellPosed) (hME : G₀.toClosedLoop.HasUniqueMaxEntRiccatiSolution) :
    ∃! polStar : ∀ i, Fin (T + 1) → Kernel (𝔼 nx) (𝔼 (m i)),
      IsMaxEntFeedbackEquilibrium G₀.toKLGame (fun i ↦ admissibleLQGPolicies T nx (m i))
        polStar := by
  simpa only [KLLQGGame.toKLGame_def] using
    closedLoop_existsUnique_maxEntFeedbackEquilibrium hG₀.toClosedLoop hME

end MaxEntEquilibrium

/-! ### 2. Corollary 2: Large-Regularization Limit `λ^i → ∞` to the Reference Policy -/

section GameWithReg

variable {ι : Type*} {T : ℕ} {nx : Type*} [Fintype nx] [DecidableEq nx]
  {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
  (G : ClosedLoopKLLQGGame ι T nx m) (r : ι → ℝ)

/-- Replace `regWeight` of a `ClosedLoopKLLQGGame` while keeping all other fields unchanged. -/
noncomputable def closedLoopGameWithReg : ClosedLoopKLLQGGame ι T nx m :=
  { G with regWeight := r }
@[simp] lemma closedLoopGameWithReg_initMean :
    (closedLoopGameWithReg G r).initMean = G.initMean := by rfl
@[simp] lemma closedLoopGameWithReg_initCov :
    (closedLoopGameWithReg G r).initCov = G.initCov := by rfl
@[simp] lemma closedLoopGameWithReg_distCov :
    (closedLoopGameWithReg G r).distCov = G.distCov := by rfl
@[simp] lemma closedLoopGameWithReg_A : (closedLoopGameWithReg G r).A = G.A := by rfl
@[simp] lemma closedLoopGameWithReg_B : (closedLoopGameWithReg G r).B = G.B := by rfl
@[simp] lemma closedLoopGameWithReg_Q : (closedLoopGameWithReg G r).Q = G.Q := by rfl
@[simp] lemma closedLoopGameWithReg_R : (closedLoopGameWithReg G r).R = G.R := by rfl
@[simp] lemma closedLoopGameWithReg_regWeight :
    (closedLoopGameWithReg G r).regWeight = r := by rfl
@[simp] lemma closedLoopGameWithReg_refGain :
    (closedLoopGameWithReg G r).refGain = G.refGain := by rfl
@[simp] lemma closedLoopGameWithReg_refOffset :
    (closedLoopGameWithReg G r).refOffset = G.refOffset := by rfl
@[simp] lemma closedLoopGameWithReg_refCov :
    (closedLoopGameWithReg G r).refCov = G.refCov := by rfl
private lemma toKLGame_stageCost_withReg [Fintype ι] :
    (closedLoopGameWithReg G r).toKLGame.stageCost = G.toKLGame.stageCost := by
  ext i t x u; simp [ClosedLoopKLLQGGame.toKLGame_stageCost]
private lemma toKLGame_dyn_withReg [Fintype ι] : (closedLoopGameWithReg G r).toKLGame.dyn =
    G.toKLGame.dyn := by ext t x u d; simp [ClosedLoopKLLQGGame.toKLGame_dyn]
private lemma toKLGame_distLaw_withReg [Fintype ι] : (closedLoopGameWithReg G r).toKLGame.distLaw
    = G.toKLGame.distLaw := by ext t; simp [ClosedLoopKLLQGGame.toKLGame_distLaw]

/-- Updating `regWeight` to a positive vector preserves `ClosedLoopKLLQGGame.WellPosed`. -/
theorem ClosedLoopKLLQGGame.WellPosed.withReg [Fintype ι] {Gbase : ClosedLoopKLLQGGame ι T nx m}
    (hG : Gbase.WellPosed) {reg : ι → ℝ} (hreg : ∀ i, 0 < reg i) :
    (closedLoopGameWithReg Gbase reg).WellPosed := { hG with reg_pos := hreg }

end GameWithReg

section RefPolicyLimit

variable {α ι : Type*} [Fintype ι] {T : ℕ} {nx : Type*} [Fintype nx]
  [DecidableEq nx] {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]

private noncomputable def refRiccatiState (G : ClosedLoopKLLQGGame ι T nx m) :
    Fin (T + 2) → (ι → Matrix nx nx ℝ) × (ι → 𝔼 nx) := Fin.reverseInduction (0, 0) fun t st ↦
    (fun i ↦ maxEntStepZ G i t (st.1 i) (fun j ↦ G.refGain j t), fun i ↦
      maxEntStepz G i t (st.1 i) (st.2 i) (fun j ↦ G.refGain j t) (fun j ↦ G.refOffset j t))

/-- Backward quadratic value matrices evaluated along `(refGain, refOffset)`. -/
noncomputable def refRiccatiZ (G : ClosedLoopKLLQGGame ι T nx m) (s : Fin (T + 2)) :
    ι → Matrix nx nx ℝ := (refRiccatiState G s).1
/-- Backward linear value vectors evaluated along `(refGain, refOffset)`. -/
noncomputable def refRiccatiz (G : ClosedLoopKLLQGGame ι T nx m) (s : Fin (T + 2)) : ι → 𝔼 nx :=
  (refRiccatiState G s).2
@[simp] lemma refRiccatiZ_last (G : ClosedLoopKLLQGGame ι T nx m) (i : ι) :
    refRiccatiZ G (Fin.last (T + 1)) i = 0 := by simp [refRiccatiZ, refRiccatiState]
@[simp] lemma refRiccatiz_last (G : ClosedLoopKLLQGGame ι T nx m) (i : ι) :
    refRiccatiz G (Fin.last (T + 1)) i = 0 := by simp [refRiccatiz, refRiccatiState]
@[simp] lemma refRiccatiZ_castSucc (G : ClosedLoopKLLQGGame ι T nx m) (t : Fin (T + 1)) (i : ι) :
    refRiccatiZ G t.castSucc i = maxEntStepZ G i t (refRiccatiZ G t.succ i)
      (fun j ↦ G.refGain j t) := by simp [refRiccatiZ, refRiccatiState]
@[simp] lemma refRiccatiz_castSucc (G : ClosedLoopKLLQGGame ι T nx m) (t : Fin (T + 1)) (i : ι) :
    refRiccatiz G t.castSucc i = maxEntStepz G i t (refRiccatiZ G t.succ i)
      (refRiccatiz G t.succ i) (fun j ↦ G.refGain j t) (fun j ↦ G.refOffset j t) := by
  simp [refRiccatiz, refRiccatiZ, refRiccatiState]

private lemma tendsto_transpose_sub {a b : Type*} {F : Filter α} {K : α → Matrix a b ℝ}
    {Klim : Matrix a b ℝ} (hK : Tendsto K F (𝓝 Klim)) : Tendsto (fun k ↦ (K k - Klim)ᵀ) F (𝓝 0) :=
  (Matrix.transpose_zero : (0 : Matrix a b ℝ)ᵀ = 0) ▸
    (continuous_id.matrix_transpose.tendsto _).comp (by simpa using hK.sub_const Klim)

/-- **Corollary 2 (Closed-loop large-regularization limit `λ^i → ∞`)**: given well-posed `Gbase`
and `regSeq k i → ∞` along `F`, eventually `HasUniqueRiccatiSolution`, `riccatiZ → refRiccatiZ`,
`riccatiz → refRiccatiz`, `(riccatiGain, riccatiOffset, riccatiCov) → (refGain, refOffset,
refCov)`, and `riccatiPolicy` converges weakly in `ProbabilityMeasure` to the reference policy. -/
theorem closedLoop_tendsto_refPolicy_of_tendsto_reg [DecidableEq ι]
    {F : Filter α} {Gbase : ClosedLoopKLLQGGame ι T nx m} (hGbase : Gbase.WellPosed)
    (regSeq : α → ι → ℝ) (hreg_lim : ∀ i, Tendsto (fun k ↦ regSeq k i) F atTop) :
    let Gseq := fun k ↦ closedLoopGameWithReg Gbase (regSeq k)
    (∀ᶠ k in F, (Gseq k).HasUniqueRiccatiSolution) ∧
    (∀ s i, Tendsto (fun k ↦ riccatiZ (Gseq k) s i) F (𝓝 (refRiccatiZ Gbase s i))) ∧
    (∀ s i, Tendsto (fun k ↦ riccatiz (Gseq k) s i) F (𝓝 (refRiccatiz Gbase s i))) ∧
    (∀ t i, Tendsto (fun k ↦ riccatiGain (Gseq k) t i) F (𝓝 (Gbase.refGain i t))) ∧
    (∀ t i, Tendsto (fun k ↦ riccatiOffset (Gseq k) t i) F (𝓝 (Gbase.refOffset i t))) ∧
    (∀ t i, Tendsto (fun k ↦ riccatiCov (Gseq k) t i) F (𝓝 (Gbase.refCov i t))) ∧
    (∀ i t x, Tendsto (fun k ↦ (riccatiPolicy (Gseq k) i t x).toProbabilityMeasure) F
      (𝓝 ((affineGaussianKernel (Gbase.refGain i t) (Gbase.refOffset i t)
        (Gbase.refCov i t) x).toProbabilityMeasure))) := by
  intro Gseq; have hev_pos : ∀ᶠ k in F, ∀ i, 0 < regSeq k i := eventually_all.mpr fun i ↦
    (hreg_lim i).eventually (eventually_gt_atTop 0)
  have hInvReg (i : ι) : Tendsto (fun k ↦ (regSeq k i)⁻¹) F (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (hreg_lim i)
  obtain ⟨hev_sol, hZ_all, hz_all, hK_all, hκ_all⟩ := backward_riccati_limit Gseq
    (refRiccatiZ Gbase) (refRiccatiz Gbase) (fun t i ↦ Gbase.refGain i t)
    (fun t i ↦ Gbase.refOffset i t) (refRiccatiZ_last Gbase) (refRiccatiz_last Gbase)
    fun t ihZ ihz ↦ by
      let Bt i := (Gbase.B i t)ᵀ; let Cinv i := (Gbase.refCov i t)⁻¹
      let Zs k i := riccatiZ (Gseq k) t.succ i; let zs k i := riccatiz (Gseq k) t.succ i
      let Lscaled k : (∀ j, 𝔼 (m j)) →ₗ[ℝ] (∀ i, 𝔼 (m i)) := LinearMap.pi fun i ↦
        (regSeq k i)⁻¹ • ((LinearMap.proj i).comp (coupledRiccatiLin (Gseq k) t (Zs k)))
      let Llim : (∀ j, 𝔼 (m j)) →ₗ[ℝ] (∀ i, 𝔼 (m i)) :=
        LinearMap.pi fun i ↦ ((Cinv i)ᴸ).comp (LinearMap.proj i)
      have hLs k v j : Lscaled k v j = (regSeq k j)⁻¹ • coupledRiccatiLin (Gseq k) t (Zs k) v j
        := rfl
      have hLl v j : Llim v j = (Cinv j)ᴸ (v j) := rfl
      have hbij_lim : Function.Bijective Llim := Function.bijective_iff_has_inverse.mpr ⟨fun w i ↦
        (Gbase.refCov i t)ᴸ (w i), fun v ↦ funext fun i ↦ toEuclideanLin_mul_inv_cancel
        (hGbase.refCov_pd i t) (v i), fun w ↦ funext fun i ↦ toEuclideanLin_inv_mul_cancel
        (hGbase.refCov_pd i t) (w i)⟩
      have hL v i : Tendsto (fun k ↦ Lscaled k v i) F (𝓝 (Llim v i)) := by
        have ht := (tendsto_const_nhds (x := (Cinv i)ᴸ (v i))).add ((hInvReg i).smul
          ((tendsto_toEuclideanLin_apply (x := v i) ((tendsto_const_nhds (x := Gbase.R i i t)).add
            (tendsto_mid (Bt i) (ihZ i) (Gbase.B i t)))).add (tendsto_finsetSum
            (Finset.univ.erase i) fun j _ ↦ tendsto_toEuclideanLin_apply (x := v j)
            (tendsto_mid (Bt i) (ihZ i) (Gbase.B j t)))))
        rw [zero_smul, add_zero] at ht; refine ht.congr' (hev_pos.mono fun k hk ↦ ?_)
        dsimp only [Gseq, Bt, Cinv, Zs]
        rw [hLs, coupledRiccatiLin_apply, closedLoopGameWithReg_regWeight,
          closedLoopGameWithReg_refCov, closedLoopGameWithReg_R, closedLoopGameWithReg_B,
          add_assoc (regSeq k i • _)]
        simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_add,
          smul_smul, inv_mul_cancel₀ (hk i).ne', one_smul]; abel
      have hev_bij : ∀ᶠ k in F, Function.Bijective (coupledRiccatiLin (Gseq k) t (Zs k)) :=
        (hev_pos.and (tendsto_blockOp_eventually_bijective hL hbij_lim)).mono fun k ⟨hp, hb⟩ ↦
          ⟨fun u v huv ↦ hb.injective (funext fun i ↦ by rw [hLs, hLs, huv]), fun y ↦
            let ⟨x, hx⟩ := hb.surjective fun i ↦ (regSeq k i)⁻¹ • y i
            ⟨x, funext fun i ↦ by
              have h := congrArg (regSeq k i • ·) (congr_fun hx i)
              simp only [hLs, smul_smul, mul_inv_cancel₀ (hp i).ne', one_smul] at h; exact h⟩⟩
      have hsol_k := isStageRiccatiSolution_of_bij Gseq t hev_bij
      have hK_lim := tendsto_gain_of_blockOp hL hbij_lim (K := fun k ↦ riccatiGain (Gseq k) t)
        (Klim := fun j ↦ Gbase.refGain j t) (b := fun k r j ↦ (regSeq k j)⁻¹ • ((Bt j * Zs k j *
          Gbase.A t)ᴸ (EuclideanSpace.single r 1)) + (Cinv j * Gbase.refGain j t)ᴸ
          (EuclideanSpace.single r 1)) (fun r j ↦ by
          rw [hLl, ← toEuclideanLin_mul_apply]; have ht := ((hInvReg j).smul
            (tendsto_toEuclideanLin_apply (x := EuclideanSpace.single r 1) (tendsto_mid (Bt j)
            (ihZ j) (Gbase.A t)))).add (tendsto_const_nhds (x := (Cinv j * Gbase.refGain j t)ᴸ
            (EuclideanSpace.single r 1))); rwa [zero_smul, zero_add] at ht)
        (fun r ↦ (hev_pos.and hsol_k).mono fun k ⟨hp, hst⟩ ↦ funext fun j ↦ by
          have h1 := ((isStageRiccatiSolution_iff_coupledRiccatiLin (Gseq k) t _ _ _ _).mp hst).1
            (EuclideanSpace.single r 1); rw [hLs, congr_fun h1 j, closedLoopGameWithReg_regWeight,
            closedLoopGameWithReg_refCov, closedLoopGameWithReg_refGain, closedLoopGameWithReg_B,
            closedLoopGameWithReg_A, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
            smul_add, smul_smul, inv_mul_cancel₀ (hp j).ne', one_smul, add_comm])
      have hκ_lim := tendsto_offset_of_blockOp hL hbij_lim (κ := fun k ↦ riccatiOffset (Gseq k) t)
        (κlim := fun j ↦ Gbase.refOffset j t) (b := fun k j ↦ (regSeq k j)⁻¹ • ((Bt j)ᴸ
          (zs k j)) + (Cinv j)ᴸ (Gbase.refOffset j t)) (fun j ↦ by
          rw [hLl]; have ht := ((hInvReg j).smul (tendsto_toEuclideanLin_mul (tendsto_const_nhds
            (x := Bt j)) (ihz j))).add (tendsto_const_nhds (x := (Cinv j)ᴸ (Gbase.refOffset j t)))
          rwa [zero_smul, zero_add] at ht) ((hev_pos.and hsol_k).mono fun k ⟨hp, hst⟩ ↦ funext fun
          j ↦ by
          have h2 := ((isStageRiccatiSolution_iff_coupledRiccatiLin (Gseq k) t _ _ _ _).mp hst).2
          rw [hLs, congr_fun h2 j, closedLoopGameWithReg_regWeight, closedLoopGameWithReg_refCov,
            closedLoopGameWithReg_refOffset, closedLoopGameWithReg_B, smul_add, smul_smul,
            inv_mul_cancel₀ (hp j).ne', one_smul, add_comm])
      refine ⟨hev_bij, hK_lim, hκ_lim, fun i ↦ ?_, fun i ↦ ?_⟩
      · simp_rw [riccatiZ_castSucc, stepZ_def]; rw [refRiccatiZ_castSucc, maxEntStepZ_def]
        have hΔK : Tendsto (fun k ↦ regSeq k i • (Cinv i * (riccatiGain (Gseq k) t i -
            Gbase.refGain i t))) F (𝓝 _) := (((tendsto_mid (Bt i) (ihZ i) (Gbase.A t)).sub
          (tendsto_matrix_mul ((tendsto_const_nhds (x := Gbase.R i i t)).add (tendsto_mid (Bt i)
            (ihZ i) (Gbase.B i t))) (hK_lim i))).sub (tendsto_finsetSum (Finset.univ.erase i)
          fun j _ ↦ tendsto_matrix_mul (tendsto_mid (Bt i) (ihZ i) (Gbase.B j t))
            (hK_lim j))).congr' (hsol_k.mono fun k hst ↦ by
            have h1 := (isStageRiccatiSolution_iff.mp hst).1 i
            simp only [Gseq, closedLoopGameWithReg_regWeight, closedLoopGameWithReg_refCov,
              closedLoopGameWithReg_R, closedLoopGameWithReg_B, closedLoopGameWithReg_A,
              closedLoopGameWithReg_refGain] at h1
            rw [add_assoc (regSeq k i • _), Matrix.add_mul, Matrix.smul_mul] at h1
            dsimp only [Gseq, Bt, Cinv, Zs]; rw [Matrix.mul_sub, smul_sub]
            exact eq_sub_of_add_eq (by
              rw [sub_sub, sub_add_eq_add_sub, sub_eq_iff_eq_add, ← h1]; abel))
        simpa [Gseq, closedLoopA_def, Matrix.mul_smul, Matrix.mul_assoc] using
          (tendsto_stepZ_core Gbase i t (ihZ i) hK_lim).add
            (tendsto_matrix_mul (tendsto_transpose_sub (hK_lim i)) hΔK)
      · simp_rw [riccatiz_castSucc, stepz_def]; rw [refRiccatiz_castSucc, maxEntStepz_def]
        have hΔκ : Tendsto (fun k ↦ regSeq k i • (Cinv i)ᴸ (riccatiOffset (Gseq k) t i -
            Gbase.refOffset i t)) F (𝓝 _) := (((tendsto_toEuclideanLin_mul (tendsto_const_nhds
          (x := Bt i)) (ihz i)).sub (tendsto_toEuclideanLin_mul ((tendsto_const_nhds (x :=
          Gbase.R i i t)).add (tendsto_mid (Bt i) (ihZ i) (Gbase.B i t))) (hκ_lim i))).sub
          (tendsto_finsetSum (Finset.univ.erase i) fun j _ ↦ tendsto_toEuclideanLin_mul
          (tendsto_mid (Bt i) (ihZ i) (Gbase.B j t)) (hκ_lim j))).congr' (hsol_k.mono fun k
          hst ↦ by
            have h2 := (isStageRiccatiSolution_iff.mp hst).2 i
            simp only [Gseq, closedLoopGameWithReg_regWeight, closedLoopGameWithReg_refCov,
              closedLoopGameWithReg_R, closedLoopGameWithReg_B,
              closedLoopGameWithReg_refOffset] at h2
            rw [add_assoc (regSeq k i • _), map_add, map_smul, LinearMap.add_apply,
              LinearMap.smul_apply] at h2
            dsimp only [Gseq, Bt, Cinv, Zs, zs]; rw [map_sub, smul_sub]
            exact eq_sub_of_add_eq (by
              rw [sub_sub, sub_add_eq_add_sub, sub_eq_iff_eq_add, ← h2]; abel))
        simpa [Gseq, closedLoopA_def, closedLoopDrift_def, toEuclideanLin_mul_apply, map_smul]
          using (tendsto_stepz_core Gbase i t (ihZ i) (ihz i) hK_lim hκ_lim).add
            (tendsto_toEuclideanLin_mul (tendsto_transpose_sub (hK_lim i)) hΔκ)
  have hCov t i : Tendsto (fun k ↦ riccatiCov (Gseq k) t i) F (𝓝 (Gbase.refCov i t)) := by
    simp_rw [riccatiCov_def, eqCov_def, playerControlHessian_def]
    have ht := ((hInvReg i).smul ((tendsto_const_nhds (x := Gbase.R i i t)).add (tendsto_mid
      (Gbase.B i t)ᵀ (hZ_all t.succ i) (Gbase.B i t)))).add (tendsto_const_nhds (x :=
      (Gbase.refCov i t)⁻¹)); rw [zero_smul, zero_add] at ht
    simpa [Gseq, Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hGbase.refCov_pd i
      t).det_pos.ne')] using tendsto_matrix_inv_of_det_ne_zero ht (hGbase.refCov_pd i
      t).inv.det_pos.ne'
  refine ⟨hev_sol, hZ_all, hz_all, hK_all, hκ_all, hCov, fun i t x ↦ ?_⟩
  classical
  let Scov k := if ∀ j, 0 < regSeq k j then riccatiCov (Gseq k) t i else Gbase.refCov i t
  have hS_psd k : (Scov k).PosSemidef := by
    dsimp only [Scov]; split_ifs with hk; exacts [(posDef_riccatiCov (hGbase.withReg hk) t
      i).posSemidef, (hGbase.refCov_pd i t).posSemidef]
  simp_rw [riccatiPolicy_apply, affineGaussianKernel_apply]
  exact (tendsto_probMeasure_gaussian ((tendsto_toEuclideanLin_apply (x := x)
    (hK_all t i)).neg.sub (hκ_all t i)) ((hCov t i).congr' (hev_pos.mono fun k hk ↦ by
      simp [Scov, hk])) hS_psd (hGbase.refCov_pd i t).posSemidef).congr'
    (hev_pos.mono fun k hk ↦ by simp [Scov, hk])

/-- **Corollary 2 (Open-loop large-regularization limit `λ^i → ∞`)**: specializes
`closedLoop_tendsto_refPolicy_of_tendsto_reg` to open-loop `KLLQGGame`s. -/
theorem openLoop_tendsto_refPolicy_of_tendsto_reg [DecidableEq ι]
    {F : Filter α} {G₀ : KLLQGGame ι T nx m} (hG₀ : G₀.WellPosed)
    (regSeq : α → ι → ℝ) (hreg_lim : ∀ i, Tendsto (fun k ↦ regSeq k i) F atTop) :
    let Gseq := fun k ↦ closedLoopGameWithReg G₀.toClosedLoop (regSeq k)
    (∀ᶠ k in F, (Gseq k).HasUniqueRiccatiSolution) ∧
    (∀ s i, Tendsto (fun k ↦ riccatiZ (Gseq k) s i) F (𝓝 (refRiccatiZ G₀.toClosedLoop s i))) ∧
    (∀ s i, Tendsto (fun k ↦ riccatiz (Gseq k) s i) F (𝓝 (refRiccatiz G₀.toClosedLoop s i))) ∧
    (∀ t i, Tendsto (fun k ↦ riccatiGain (Gseq k) t i) F (𝓝 0)) ∧
    (∀ t i, Tendsto (fun k ↦ riccatiOffset (Gseq k) t i) F (𝓝 (-G₀.refMean i t))) ∧
    (∀ t i, Tendsto (fun k ↦ riccatiCov (Gseq k) t i) F (𝓝 (G₀.refCov i t))) ∧
    (∀ i t x, Tendsto (fun k ↦ (riccatiPolicy (Gseq k) i t x).toProbabilityMeasure) F
      (𝓝 ((constGaussianKernel (G₀.refMean i t) (G₀.refCov i t) x).toProbabilityMeasure))) := by
  simpa only [KLLQGGame.toClosedLoop_refGain, KLLQGGame.toClosedLoop_refOffset,
    KLLQGGame.toClosedLoop_refCov, affineGaussianKernel_zero_neg] using
    closedLoop_tendsto_refPolicy_of_tendsto_reg hG₀.toClosedLoop regSeq hreg_lim

end RefPolicyLimit

/-! ### 3. Corollary 3: Zero-Regularization Reduction `λ^i → 0^+` to Deterministic LQ Game -/

section DeterministicLQEquivalence

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ℕ} {nx : Type*} [Fintype nx]
  [DecidableEq nx] {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]

/-- Deterministic affine-feedback policy $\pi_t^{i,\mathrm{det}}(x) =
\delta_{-K_t^{i,\mathrm{ME}} x - \kappa_t^{i,\mathrm{ME}}}$ at zero KL regularization
($\lambda^i = 0$). -/
noncomputable def detRiccatiPolicy (G : ClosedLoopKLLQGGame ι T nx m) (i : ι) (t : Fin (T + 1)) :
    Kernel (𝔼 nx) (𝔼 (m i)) :=
  affineDiracKernel (maxEntRiccatiGain G t i) (maxEntRiccatiOffset G t i)
lemma detRiccatiPolicy_def (G : ClosedLoopKLLQGGame ι T nx m) (i : ι) (t : Fin (T + 1)) :
    detRiccatiPolicy G i t = affineDiracKernel (maxEntRiccatiGain G t i)
      (maxEntRiccatiOffset G t i) := by rfl
@[simp] lemma detRiccatiPolicy_apply (G : ClosedLoopKLLQGGame ι T nx m) (i : ι) (t : Fin (T + 1))
    (x : 𝔼 nx) : detRiccatiPolicy G i t x = Measure.dirac (-(maxEntRiccatiGain G t i)ᴸ x -
      maxEntRiccatiOffset G t i) := by simp [detRiccatiPolicy]
/-- Stagewise Markov property of `detRiccatiPolicy G i t`. -/
instance instIsMarkovKernelDetRiccatiPolicy (G : ClosedLoopKLLQGGame ι T nx m) (i : ι)
    (t : Fin (T + 1)) : IsMarkovKernel (detRiccatiPolicy G i t) := by
  rw [detRiccatiPolicy_def]; infer_instance
/-- Every deterministic feedback policy `detRiccatiPolicy G i` lies in `IsAdmissibleLQGPolicy`. -/
theorem isAdmissibleLQGPolicy_detRiccatiPolicy (G : ClosedLoopKLLQGGame ι T nx m) (i : ι) :
    IsAdmissibleLQGPolicy (detRiccatiPolicy G i) :=
  (funext (detRiccatiPolicy_def G i) : detRiccatiPolicy G i = fun t ↦ affineDiracKernel
    (maxEntRiccatiGain G t i) (maxEntRiccatiOffset G t i)) ▸
    isAdmissibleLQGPolicy_affineDiracKernel _ _

omit [DecidableEq ι] in
/-- Single-stage backward scalar value update $\eta_t^{i,\mathrm{det}}$ at zero regularization. -/
noncomputable def detStepEta (G : ClosedLoopKLLQGGame ι T nx m) (i : ι) (t : Fin (T + 1))
    (Znext : Matrix nx nx ℝ) (znext : 𝔼 nx) (ηnext : ℝ) (κ : ∀ j, 𝔼 (m j)) : ℝ :=
  ηnext + 2⁻¹ * ∑ j, ⟪κ j, (G.R i j t)ᴸ (κ j)⟫ + 2⁻¹ * ((Znext * G.distCov).trace +
    ⟪closedLoopDrift G t κ, Znextᴸ (closedLoopDrift G t κ)⟫) + ⟪znext, closedLoopDrift G t κ⟫
omit [DecidableEq ι] in
lemma detStepEta_def (G : ClosedLoopKLLQGGame ι T nx m) (i : ι) (t : Fin (T + 1))
    (Znext : Matrix nx nx ℝ) (znext : 𝔼 nx) (ηnext : ℝ) (κ : ∀ j, 𝔼 (m j)) :
    detStepEta G i t Znext znext ηnext κ = ηnext + 2⁻¹ * ∑ j, ⟪κ j, (G.R i j t)ᴸ (κ j)⟫ + 2⁻¹ *
      ((Znext * G.distCov).trace + ⟪closedLoopDrift G t κ, Znextᴸ (closedLoopDrift G t κ)⟫) +
      ⟪znext, closedLoopDrift G t κ⟫ := by rfl
/-- Backward scalar value constants $\eta_s^{i,\mathrm{det}}$ along `detRiccatiPolicy G`. -/
noncomputable def detEta (G : ClosedLoopKLLQGGame ι T nx m) : Fin (T + 2) → ι → ℝ :=
  Fin.reverseInduction 0 fun t ηnext i ↦ detStepEta G i t (maxEntRiccatiZ G t.succ i)
    (maxEntRiccatiz G t.succ i) (ηnext i) (maxEntRiccatiOffset G t)
@[simp] lemma detEta_last (G : ClosedLoopKLLQGGame ι T nx m) (i : ι) :
    detEta G (Fin.last (T + 1)) i = 0 :=
  congr_fun (@Fin.reverseInduction_last _ (fun _ ↦ ι → ℝ) 0 fun t ηnext j ↦
    detStepEta G j t (maxEntRiccatiZ G t.succ j) (maxEntRiccatiz G t.succ j)
      (ηnext j) (maxEntRiccatiOffset G t)) i
@[simp] lemma detEta_castSucc (G : ClosedLoopKLLQGGame ι T nx m) (t : Fin (T + 1)) (i : ι) :
    detEta G t.castSucc i = detStepEta G i t (maxEntRiccatiZ G t.succ i)
      (maxEntRiccatiz G t.succ i) (detEta G t.succ i) (maxEntRiccatiOffset G t) :=
  congr_fun (@Fin.reverseInduction_castSucc _ (fun _ ↦ ι → ℝ) 0 (fun s ηnext j ↦
    detStepEta G j s (maxEntRiccatiZ G s.succ j) (maxEntRiccatiz G s.succ j)
      (ηnext j) (maxEntRiccatiOffset G s)) t) i

omit [DecidableEq ι] in
private lemma stagePolicyStep_zeroReg_coe (G : ClosedLoopKLLQGGame ι T nx m) (i : ι) (t : Fin
    (T + 1)) (Z : Matrix nx nx ℝ) (z : 𝔼 nx) (η : ℝ) (x : 𝔼 nx) {pol : ∀ j, Fin (T + 1) →
    Kernel (𝔼 nx) (𝔼 (m j))} (hpol : ∀ j, IsAdmissibleLQGPolicy (pol j)) : stagePolicyStep
    (closedLoopGameWithReg G 0).toKLGame i pol t (fun y ↦ (quadraticValue Z z η y : EReal)) x =
    ((∫ p, (G.toKLGame.stageCost i t x p.1 + quadraticValue Z z η (G.toKLGame.dyn t x p.1 p.2))
      ∂((Measure.pi (fun j ↦ pol j t x)).prod (G.toKLGame.distLaw t)) : ℝ) : EReal) := by
  have hint := integrable_joint_quad G i t Z z η x pol hpol
  rw [← toKLGame_stageCost_withReg G 0, ← toKLGame_dyn_withReg G 0,
    ← toKLGame_distLaw_withReg G 0] at hint
  rw [stagePolicyStep_coe_of_integrable _ _ _ _ _ _ hint, ClosedLoopKLLQGGame.toKLGame_regWeight,
    closedLoopGameWithReg_regWeight, Pi.zero_apply, klPenalty_zero, add_zero,
    jointActionMeasure_def, toKLGame_stageCost_withReg, toKLGame_dyn_withReg,
    toKLGame_distLaw_withReg]
omit [DecidableEq ι] in
private lemma stage_expectation_affineDiracKernel {G : ClosedLoopKLLQGGame ι T nx m} (hG :
    G.WellPosed) (i : ι) (t : Fin (T + 1)) {Znext : Matrix nx nx ℝ} (hZ : Znext.IsHermitian)
    (znext : 𝔼 nx) (ηnext : ℝ) (K : ∀ j, Matrix (m j) nx ℝ) (κ : ∀ j, 𝔼 (m j)) (x : 𝔼 nx) :
    ∫ p, (G.toKLGame.stageCost i t x p.1 + quadraticValue Znext znext ηnext (G.toKLGame.dyn t x
    p.1 p.2)) ∂((Measure.pi (fun j ↦ affineDiracKernel (K j) (κ j) x)).prod
    (G.toKLGame.distLaw t)) = quadraticValue (maxEntStepZ G i t Znext K) (maxEntStepz G i t Znext
    znext K κ) (detStepEta G i t Znext znext ηnext κ) x := by
  classical
  let μ j := affineDiracKernel (K j) (κ j) x
  have hμ j : μ j = Measure.dirac (-(K j)ᴸ x - κ j) := affineDiracKernel_apply _ _ _
  have _ j : IsProbabilityMeasure (μ j) := (hμ j).symm ▸ Measure.dirac.isProbabilityMeasure
  have hμ_mem j : MemLp id 2 (μ j) := (hμ j).symm ▸ (memLp_two_iff_integrable_sq_norm
    aestronglyMeasurable_id).mpr (integrable_dirac (by simp))
  rw [stage_expectation_quadraticValue hG i t hZ znext ηnext x μ hμ_mem]
  simp only [hμ, playerControlHessian_def, playerLinearGrad_def, playerConstTerm_def,
    integral_dirac]
  simp only [← TauCeti.Probability.multivariateGaussian_zero_right, Matrix.mul_zero,
    TauCeti.Probability.covMatrix_multivariateGaussian _ Matrix.PosSemidef.zero,
    Matrix.trace_zero, Finset.sum_const_zero, zero_add, add_zero]
  let u j := -(K j)ᴸ x - κ j; let w := (G.A t)ᴸ x + ∑ j ∈ Finset.univ.erase i, (G.B j t)ᴸ (u j)
  have hdrift : w + (G.B i t)ᴸ (u i) = closedLoopDrift G t κ + (closedLoopA G t K)ᴸ x := by
    dsimp only [w, u]; rw [add_assoc, Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    simp only [closedLoopDrift_def, closedLoopA_def, sub_eq_add_neg, map_add, map_neg, map_sum,
      LinearMap.add_apply, LinearMap.neg_apply, LinearMap.sum_apply, Finset.sum_add_distrib,
      Finset.sum_neg_distrib, toEuclideanLin_mul_apply]; abel
  have heta : 2⁻¹ * ⟪u i, (G.R i i t + (G.B i t)ᵀ * Znext * G.B i t)ᴸ (u i)⟫ + ⟪((G.B i t)ᵀ *
      Znext)ᴸ w + (G.B i t)ᵀᴸ znext, u i⟫ + quadraticValue Znext znext ηnext w = 2⁻¹ * ⟪u i,
      (G.R i i t)ᴸ (u i)⟫ + quadraticValue Znext znext ηnext (closedLoopDrift G t κ +
      (closedLoopA G t K)ᴸ x) := by
    rw [← hdrift, quadraticValue_add hZ znext ηnext w ((G.B i t)ᴸ (u i))]; simp only
      [quadraticValue_def, map_add, LinearMap.add_apply, inner_add_left, inner_add_right,
      inner_self_transpose_mul (G.B i t) Znext, toEuclideanLin_mul_apply,
      inner_transpose_toEuclideanLin]; ring
  have hsum := congrArg (2⁻¹ * ·) (Finset.sum_erase_add Finset.univ
    (fun j ↦ ⟪u j, (G.R i j t)ᴸ (u j)⟫) (Finset.mem_univ i))
  refine (by linarith [heta, hsum] : _ = 2⁻¹ * ⟪x, (G.Q i t)ᴸ x⟫ + 2⁻¹ * ∑ j, ⟪u j,
    (G.R i j t)ᴸ (u j)⟫ + 2⁻¹ * (Znext * G.distCov).trace + quadraticValue Znext znext ηnext
    (closedLoopDrift G t κ + (closedLoopA G t K)ᴸ x)).trans ?_
  rw [quadraticValue_add hZ znext ηnext (closedLoopDrift G t κ)]
  simp_rw [show ∀ j, ⟪u j, (G.R i j t)ᴸ (u j)⟫ = ⟪x, ((K j)ᵀ * G.R i j t * K j)ᴸ x⟫ + 2 *
      ⟪((K j)ᵀ * G.R i j t)ᴸ (κ j), x⟫ + ⟪κ j, (G.R i j t)ᴸ (κ j)⟫ from fun j ↦ by
    rw [(by dsimp [u]; abel : u j = -((K j)ᴸ x + κ j)), map_neg, inner_neg_left, inner_neg_right,
      neg_neg]; exact inner_add_toEuclideanLin_self (K j) (hG.R_psd i j t).isHermitian x (κ j)]
  simp only [quadraticValue_def, maxEntStepZ_def, maxEntStepz_def, detStepEta_def,
    inner_self_transpose_mul (closedLoopA G t K) Znext x, (inner_transpose_toEuclideanLin
    (closedLoopA G t K) (znext + Znextᴸ (closedLoopDrift G t κ)) x).symm, map_add, map_sum,
    LinearMap.add_apply, LinearMap.sum_apply, inner_add_right, inner_add_left, inner_sum,
    sum_inner, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
private lemma inner_toEuclideanLin_eq_zero_iff {d : Type*} [Fintype d] [DecidableEq d] {H : Matrix
    d d ℝ} (hH : H.PosDef) (v : 𝔼 d) : ⟪v, Hᴸ v⟫ = 0 ↔ v = 0 := by
  refine ⟨fun h0 ↦ by_contra fun hv ↦ ?_, fun hv ↦ by simp [hv]⟩
  have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hH).2 fun h ↦
    hv (by ext k; exact congr_fun h k)
  have heq : star v.ofLp ⬝ᵥ H *ᵥ v.ofLp = ⟪v, Hᴸ v⟫ := by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.inner_apply, dotProduct, mul_comm]
  rw [heq, h0] at hpos; exact lt_irrefl 0 hpos
private lemma inner_toEuclideanLin_nonneg {d : Type*} [Fintype d] [DecidableEq d] {H : Matrix d d
    ℝ} (hH : H.PosDef) (v : 𝔼 d) : 0 ≤ ⟪v, Hᴸ v⟫ := by
  simpa only [Matrix.toLpLin_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    RCLike.re_to_real, star_trivial, dotProduct, mul_comm] using
    hH.posSemidef.re_dotProduct_nonneg v.ofLp
private lemma stage_zeroReg_quadratic_eq_and_le {G : ClosedLoopKLLQGGame ι T nx m} (hG :
    G.WellPosed) (i : ι) (t : Fin (T + 1)) {Znext : Matrix nx nx ℝ} (hZ : Znext.PosSemidef) (znext
    : 𝔼 nx) (ηnext : ℝ) (x : 𝔼 nx) (pol : ∀ j, Fin (T + 1) → Kernel (𝔼 nx) (𝔼 (m j))) (hpol : ∀ j,
    IsAdmissibleLQGPolicy (pol j)) :
    let μ : ∀ j, Measure (𝔼 (m j)) := fun j ↦ pol j t x
    let H := playerControlHessian G i t Znext
    let g := playerLinearGrad G i t Znext znext x (fun j ↦ ∫ v, v ∂(μ j))
    let c := playerConstTerm G i t Znext znext ηnext x μ
    let q := fun u ↦ 2⁻¹ * ⟪u, Hᴸ u⟫ + ⟪g, u⟫ + c
    ((q (-H⁻¹ᴸ g) : ℝ) : EReal) ≤ stagePolicyStep (closedLoopGameWithReg G 0).toKLGame i pol t
        (fun y ↦ (quadraticValue Znext znext ηnext y : EReal)) x ∧
      (stagePolicyStep (closedLoopGameWithReg G 0).toKLGame i pol t (fun y ↦ (quadraticValue Znext
        znext ηnext y : EReal)) x = ((q (-H⁻¹ᴸ g) : ℝ) : EReal) ↔ μ i = Measure.dirac (-H⁻¹ᴸ g))
    := by
  intro μ H g c q; have hpol' j := isAdmissibleLQGPolicy_iff.mp (hpol j)
  have _ j : IsProbabilityMeasure (μ j) := ((hpol' j).1 t).isProbabilityMeasure x
  have hmem j := (hpol' j).2.1 t x; have hH := posDef_playerControlHessian (hG.R_diag_pd i t) hZ
  have heq : stagePolicyStep (closedLoopGameWithReg G 0).toKLGame i pol t (fun y ↦ (quadraticValue
      Znext znext ηnext y : EReal)) x = ((∫ u, q u ∂(μ i) : ℝ) : EReal) :=
    (stagePolicyStep_zeroReg_coe G i t Znext znext ηnext x hpol).trans (EReal.coe_eq_coe_iff.mpr
      (stage_expectation_quadraticValue hG i t hZ.isHermitian znext ηnext x μ hmem))
  set us := -H⁻¹ᴸ g; have hqi := integrable_inner_toEuclideanLin_sub_of_memLp_two (hmem i) H us
  have h1 (v : 𝔼 (m i)) : ⟪v, Hᴸ us⟫ = -⟪g, v⟫ := by
    dsimp only [us]; rw [map_neg, toEuclideanLin_mul_inv_cancel hH, inner_neg_right,
      real_inner_comm]
  have hq_eq u : q u = q us + 2⁻¹ * ⟪u - us, Hᴸ (u - us)⟫ := by
    dsimp only [q]; rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right,
      inner_symm_toEuclideanLin hH.isHermitian us u, h1 u, h1 us]; ring
  have hsp : ∫ u, q u ∂(μ i) = q us + 2⁻¹ * ∫ u, ⟪u - us, Hᴸ (u - us)⟫ ∂(μ i) := by
    rw [integral_congr_ae (ae_of_all _ hq_eq), integral_add (integrable_const _)
      (hqi.const_mul _), integral_const, probReal_univ, one_smul, integral_const_mul]
  have hnn : 0 ≤ ∫ u, ⟪u - us, Hᴸ (u - us)⟫ ∂(μ i) :=
    integral_nonneg fun u ↦ inner_toEuclideanLin_nonneg hH (u - us)
  refine ⟨by rw [heq, EReal.coe_le_coe_iff, hsp]; linarith [hnn], ?_⟩
  rw [heq, EReal.coe_eq_coe_iff, hsp]; refine ⟨fun hEq ↦ ?_, fun hμ ↦ by
    rw [hμ, integral_dirac, sub_self, map_zero, inner_zero_right]; ring⟩
  have hae : ∀ᵐ u ∂(μ i), u = us := ((integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun u ↦
    inner_toEuclideanLin_nonneg hH (u - us)) hqi).mp (by linarith)).mono fun u hu ↦
    sub_eq_zero.mp ((inner_toEuclideanLin_eq_zero_iff hH (u - us)).mp hu)
  ext s hs; have hc : μ i ({us}ᶜ : Set (𝔼 (m i))) = 0 := ae_iff.mp hae; by_cases ha : us ∈ s
  · have hu : μ i s + μ i sᶜ = 1 := by rw [measure_add_measure_compl hs, measure_univ]
    rw [measure_mono_null (Set.compl_subset_compl.mpr (Set.singleton_subset_iff.mpr ha)) hc,
      add_zero] at hu; rw [hu, Measure.dirac_apply' us hs, Set.indicator_of_mem ha]; simp
  · rw [measure_mono_null (Set.subset_compl_singleton_iff.mpr ha) hc, Measure.dirac_apply' us hs,
      Set.indicator_of_notMem ha]
private lemma detRiccati_eq_and_unique {G : ClosedLoopKLLQGGame ι T nx m} (hG : G.WellPosed) (hME
    : G.HasUniqueMaxEntRiccatiSolution) : IsFeedbackNashEquilibrium (closedLoopGameWithReg G
    0).toKLGame (fun i ↦ admissibleLQGPolicies T nx (m i)) (detRiccatiPolicy G) ∧ ∀ pol',
    IsFeedbackNashEquilibrium (closedLoopGameWithReg G 0).toKLGame (fun i ↦ admissibleLQGPolicies
    T nx (m i)) pol' → pol' = detRiccatiPolicy G := by
  have hval i (s : Fin (T + 2)) (x : 𝔼 nx) : policyValue (closedLoopGameWithReg G 0).toKLGame i
      (detRiccatiPolicy G) s x = (quadraticValue (maxEntRiccatiZ G s i) (maxEntRiccatiz G s i)
      (detEta G s i) x : EReal) := by
    induction s using Fin.reverseInduction generalizing x with
    | last => simp
    | cast t ih =>
      rw [policyValue_castSucc, funext ih, stagePolicyStep_zeroReg_coe G i t _ _ _ x
        (isAdmissibleLQGPolicy_detRiccatiPolicy G)]; simp_rw [detRiccatiPolicy_def]
      rw [stage_expectation_affineDiracKernel hG i t (posSemidef_maxEntRiccatiZ hG
        t.succ i).isHermitian _ _ _ _ x, maxEntRiccatiZ_castSucc, maxEntRiccatiz_castSucc,
        detEta_castSucc]
  simpa only [isFeedbackNashEquilibrium_iff] using stage_feedback_equilibrium_and_unique hG hME
    (stagePolicyStep (closedLoopGameWithReg G 0).toKLGame) (policyValue (closedLoopGameWithReg G
    0).toKLGame) (detEta G) (detRiccatiPolicy G) (fun _ _ u ↦ Measure.dirac u) (fun _ _ u ↦
    affineDiracKernel 0 (-u)) (fun i r g c ↦
      let H := playerControlHessian G i r (maxEntRiccatiZ G r.succ i)
      ((2⁻¹ * ⟪-H⁻¹ᴸ g, Hᴸ (-H⁻¹ᴸ g)⟫ + ⟪g, -H⁻¹ᴸ g⟫ + c : ℝ) : EReal)) (policyValue_last _)
    (policyValue_castSucc _) (fun i _ _ s h ↦ policyValue_congr_of_le _ i s h) (fun i pol r Z z η
    V x hpol hle ↦ stagePolicyStep_mono_of_coe_le _ i pol r hle x (by
      rw [toKLGame_stageCost_withReg, toKLGame_dyn_withReg, toKLGame_distLaw_withReg]
      exact integrable_joint_quad G i r Z z η x pol hpol))
    (isAdmissibleLQGPolicy_detRiccatiPolicy G) hval (detRiccatiPolicy_apply G)
    (fun _ _ u ↦ integral_dirac (f := id) u) (fun _ _ u ↦ isAdmissibleLQGPolicy_affineDiracKernel
      (fun _ ↦ 0) (fun _ ↦ -u)) (fun _ _ _ _ ↦ by simp [affineDiracKernel_apply]) (fun i r znext
    ηnext x pol hpol ↦ stage_zeroReg_quadratic_eq_and_le hG i r (posSemidef_maxEntRiccatiZ hG
      r.succ i) znext ηnext x pol hpol)

/-- **Corollary 3 (Deterministic LQ equivalence, existence & optimality)**: at zero KL
regularization `regWeight = 0`, under `G.WellPosed` and `G.HasUniqueMaxEntRiccatiSolution`,
`detRiccatiPolicy G` is a Feedback Nash Equilibrium of `(closedLoopGameWithReg G 0).toKLGame` over
`admissibleLQGPolicies`. -/
theorem detRiccatiPolicy_isFeedbackNashEquilibrium {G : ClosedLoopKLLQGGame ι T nx m}
    (hG : G.WellPosed) (hME : G.HasUniqueMaxEntRiccatiSolution) :
    IsFeedbackNashEquilibrium (closedLoopGameWithReg G 0).toKLGame
      (fun i ↦ admissibleLQGPolicies T nx (m i)) (detRiccatiPolicy G) :=
  (detRiccati_eq_and_unique hG hME).1

/-- **Corollary 3 (Deterministic LQ uniqueness)**: at zero KL regularization `regWeight = 0`,
under `G.WellPosed` and `G.HasUniqueMaxEntRiccatiSolution`, `detRiccatiPolicy G` is the unique
Feedback Nash Equilibrium of `(closedLoopGameWithReg G 0).toKLGame` over
`admissibleLQGPolicies`. -/
theorem detRiccatiPolicy_existsUnique_feedbackNashEquilibrium {G : ClosedLoopKLLQGGame ι T nx m}
    (hG : G.WellPosed) (hME : G.HasUniqueMaxEntRiccatiSolution) :
    ∃! polStar : ∀ i, Fin (T + 1) → Kernel (𝔼 nx) (𝔼 (m i)),
      IsFeedbackNashEquilibrium (closedLoopGameWithReg G 0).toKLGame
        (fun i ↦ admissibleLQGPolicies T nx (m i)) polStar :=
  let h := detRiccati_eq_and_unique hG hME; ⟨detRiccatiPolicy G, h.1, h.2⟩

/-- Open-loop specialization of `detRiccatiPolicy_existsUnique_feedbackNashEquilibrium` for
Corollary 3. -/
theorem openLoop_detRiccatiPolicy_existsUnique_feedbackNashEquilibrium {G₀ : KLLQGGame ι T nx m}
    (hG₀ : G₀.WellPosed) (hME : G₀.toClosedLoop.HasUniqueMaxEntRiccatiSolution) :
    ∃! polStar : ∀ i, Fin (T + 1) → Kernel (𝔼 nx) (𝔼 (m i)),
      IsFeedbackNashEquilibrium (closedLoopGameWithReg G₀.toClosedLoop 0).toKLGame
        (fun i ↦ admissibleLQGPolicies T nx (m i)) polStar :=
  detRiccatiPolicy_existsUnique_feedbackNashEquilibrium hG₀.toClosedLoop hME

end DeterministicLQEquivalence

section DeterministicLQLimit

variable {α ι : Type*} [Fintype ι] [DecidableEq ι] {T : ℕ} {nx : Type*} [Fintype nx]
  [DecidableEq nx] {m : ι → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]

/-- **Corollary 3 (Closed-loop zero-regularization limit `λ^i → 0^+`)**: given well-posed `Gbase`
with `HasUniqueMaxEntRiccatiSolution` and positive `regSeq k i → 0`, along `F` eventually
`HasUniqueRiccatiSolution`, `(riccatiZ, riccatiz, riccatiGain, riccatiOffset)` converge to their
`maxEnt*` limits, `riccatiCov → 0`, and `riccatiPolicy → detRiccatiPolicy` weakly. -/
theorem closedLoop_tendsto_detLQ_of_tendsto_reg_zero {F : Filter α}
    {Gbase : ClosedLoopKLLQGGame ι T nx m} (hGbase : Gbase.WellPosed)
    (hME : Gbase.HasUniqueMaxEntRiccatiSolution) (regSeq : α → ι → ℝ)
    (hreg_pos : ∀ k i, 0 < regSeq k i) (hreg_zero : ∀ i, Tendsto (fun k ↦ regSeq k i) F (𝓝 0)) :
    let Gseq := fun k ↦ closedLoopGameWithReg Gbase (regSeq k)
    (∀ᶠ k in F, (Gseq k).HasUniqueRiccatiSolution) ∧
    (∀ s i, Tendsto (fun k ↦ riccatiZ (Gseq k) s i) F (𝓝 (maxEntRiccatiZ Gbase s i))) ∧
    (∀ s i, Tendsto (fun k ↦ riccatiz (Gseq k) s i) F (𝓝 (maxEntRiccatiz Gbase s i))) ∧
    (∀ t i, Tendsto (fun k ↦ riccatiGain (Gseq k) t i) F (𝓝 (maxEntRiccatiGain Gbase t i))) ∧
    (∀ t i, Tendsto (fun k ↦ riccatiOffset (Gseq k) t i) F (𝓝 (maxEntRiccatiOffset Gbase t i))) ∧
    (∀ t i, Tendsto (fun k ↦ riccatiCov (Gseq k) t i) F (𝓝 0)) ∧
    (∀ i t x, Tendsto (fun k ↦ (riccatiPolicy (Gseq k) i t x).toProbabilityMeasure) F
      (𝓝 ((detRiccatiPolicy Gbase i t x).toProbabilityMeasure))) := by
  intro Gseq; have hGseq : ∀ k, (Gseq k).WellPosed := fun k ↦ hGbase.withReg (hreg_pos k)
  obtain ⟨hev_sol, hZ_all, hz_all, hK_all, hκ_all⟩ := backward_riccati_limit Gseq
    (maxEntRiccatiZ Gbase) (maxEntRiccatiz Gbase) (maxEntRiccatiGain Gbase)
    (maxEntRiccatiOffset Gbase) (maxEntRiccatiZ_last Gbase) (maxEntRiccatiz_last Gbase)
    fun t ihZ ihz ↦ by
      let Bt i := (Gbase.B i t)ᵀ; let Cinv i := (Gbase.refCov i t)⁻¹
      let Zs k i := riccatiZ (Gseq k) t.succ i; let zs k i := riccatiz (Gseq k) t.succ i
      have hL (v : ∀ j, 𝔼 (m j)) (i : ι) : Tendsto (fun k ↦ coupledRiccatiLin (Gseq k) t (Zs k)
          v i) F (𝓝 (maxEntRiccatiLin Gbase t (maxEntRiccatiZ Gbase t.succ) v i)) := by
        dsimp only [Gseq, Zs]; simp_rw [coupledRiccatiLin_apply, closedLoopGameWithReg_regWeight,
          closedLoopGameWithReg_refCov, closedLoopGameWithReg_R, closedLoopGameWithReg_B]
        rw [maxEntRiccatiLin_apply]
        have ht := (((hreg_zero i).smul (tendsto_const_nhds (x := Cinv i))).add
          (tendsto_const_nhds (x := Gbase.R i i t))).add
          (tendsto_mid (Bt i) (ihZ i) (Gbase.B i t))
        rw [zero_smul, zero_add] at ht; exact (tendsto_toEuclideanLin_apply (x := v i) ht).add
          (tendsto_finsetSum (Finset.univ.erase i) fun j _ ↦
            tendsto_toEuclideanLin_apply (x := v j) (tendsto_mid (Bt i) (ihZ i) (Gbase.B j t)))
      have hbij_ME := (ClosedLoopKLLQGGame.hasUniqueMaxEntRiccatiSolution_iff.mp hME) t
      have hev_bij := tendsto_blockOp_eventually_bijective hL hbij_ME
      have hsol_k := isStageRiccatiSolution_of_bij Gseq t hev_bij
      have hME_eq :=
        maxEntRiccatiLin_stageGain_stageOffset Gbase (maxEntRiccatiz Gbase t.succ) hbij_ME
      have hK_lim := tendsto_gain_of_blockOp hL hbij_ME (K := fun k ↦ riccatiGain (Gseq k) t)
        (Klim := maxEntRiccatiGain Gbase t) (b := fun k r j ↦ ((Bt j) * Zs k j * Gbase.A t +
          regSeq k j • (Cinv j * Gbase.refGain j t))ᴸ (EuclideanSpace.single r 1)) (fun r j ↦ by
          rw [maxEntRiccatiGain_def, congr_fun (hME_eq.1 (EuclideanSpace.single r 1)) j]
          have ht := (tendsto_mid (Bt j) (ihZ j) (Gbase.A t)).add ((hreg_zero j).smul
            (tendsto_const_nhds (x := Cinv j * Gbase.refGain j t)))
          rw [zero_smul, add_zero] at ht; exact tendsto_toEuclideanLin_apply ht) (fun r ↦
          hsol_k.mono fun k hst ↦ ((isStageRiccatiSolution_iff_coupledRiccatiLin (Gseq k) t _ _ _
            _).mp hst).1 (EuclideanSpace.single r 1))
      have hκ_lim := tendsto_offset_of_blockOp hL hbij_ME (κ := fun k ↦ riccatiOffset (Gseq k) t)
        (κlim := maxEntRiccatiOffset Gbase t) (b := fun k j ↦ (Bt j)ᴸ (zs k j) + regSeq k j •
          (Cinv j)ᴸ (Gbase.refOffset j t)) (fun j ↦ by
          rw [maxEntRiccatiOffset_def, congr_fun hME_eq.2 j]
          have ht := (tendsto_toEuclideanLin_mul (tendsto_const_nhds (x := Bt j)) (ihz j)).add
            ((hreg_zero j).smul (tendsto_const_nhds (x := (Cinv j)ᴸ (Gbase.refOffset j t))))
          rwa [zero_smul, add_zero] at ht) (hsol_k.mono fun k hst ↦
          ((isStageRiccatiSolution_iff_coupledRiccatiLin (Gseq k) t _ _ _ _).mp hst).2)
      refine ⟨hev_bij, hK_lim, hκ_lim, fun i ↦ ?_, fun i ↦ ?_⟩
      · simp_rw [riccatiZ_castSucc, stepZ_def]; rw [maxEntRiccatiZ_castSucc, maxEntStepZ_def]
        have hd := (hK_lim i).sub (tendsto_const_nhds (x := Gbase.refGain i t))
        simpa [Gseq, closedLoopA_def] using (tendsto_stepZ_core Gbase i t (ihZ i) hK_lim).add
          ((hreg_zero i).smul (tendsto_matrix_mul (tendsto_matrix_mul
          ((continuous_id.matrix_transpose.tendsto _).comp hd) (tendsto_const_nhds (x := Cinv i)))
          hd))
      · simp_rw [riccatiz_castSucc, stepz_def]; rw [maxEntRiccatiz_castSucc, maxEntStepz_def]
        have hdK := (hK_lim i).sub (tendsto_const_nhds (x := Gbase.refGain i t))
        have hdκ := (hκ_lim i).sub (tendsto_const_nhds (x := Gbase.refOffset i t))
        simpa [Gseq, closedLoopA_def, closedLoopDrift_def] using (tendsto_stepz_core Gbase i t
          (ihZ i) (ihz i) hK_lim hκ_lim).add ((hreg_zero i).smul (tendsto_toEuclideanLin_mul
          (tendsto_matrix_mul ((continuous_id.matrix_transpose.tendsto _).comp hdK)
          (tendsto_const_nhds (x := Cinv i))) hdκ))
  have hCov (t : Fin (T + 1)) (i : ι) : Tendsto (fun k ↦ riccatiCov (Gseq k) t i) F (𝓝 0) := by
    let Hk k := playerControlHessian Gbase i t (riccatiZ (Gseq k) t.succ i)
    let Cinv := (Gbase.refCov i t)⁻¹
    have hM : Tendsto (fun k ↦ Hk k + regSeq k i • Cinv) F
        (𝓝 (playerControlHessian Gbase i t (maxEntRiccatiZ Gbase t.succ i))) := by
      rw [playerControlHessian_def]; simp_rw [Hk, playerControlHessian_def]
      have ht := ((tendsto_const_nhds (x := Gbase.R i i t)).add (tendsto_mid (Gbase.B i t)ᵀ
        (hZ_all t.succ i) (Gbase.B i t))).add ((hreg_zero i).smul (tendsto_const_nhds (x :=
        Cinv))); rwa [zero_smul, add_zero] at ht
    have heq_cov k : riccatiCov (Gseq k) t i = regSeq k i • (Hk k + regSeq k i • Cinv)⁻¹ := by
      have hM_pd := (posDef_playerControlHessian (hGbase.R_diag_pd i t) (posSemidef_riccatiZ
        (hGseq k) t.succ i)).add_posSemidef ((hGbase.refCov_pd i t).inv.posSemidef.smul
        (hreg_pos k i).le)
      have hre : ((Gseq k).regWeight i)⁻¹ • ((Gseq k).R i i t + ((Gseq k).B i t)ᵀ * riccatiZ
          (Gseq k) t.succ i * (Gseq k).B i t) + ((Gseq k).refCov i t)⁻¹ = (regSeq k i)⁻¹ • (Hk k +
          regSeq k i • Cinv) := by
        simp [Gseq, Hk, Cinv, playerControlHessian_def, smul_add, smul_smul, (hreg_pos k i).ne']
      rw [riccatiCov_def, eqCov_def, playerControlHessian_def, hre, inv_smul_matrix (inv_ne_zero
        (hreg_pos k i).ne') (isUnit_iff_ne_zero.mpr hM_pd.det_pos.ne'), inv_inv]
    simpa [heq_cov] using (hreg_zero i).smul (tendsto_matrix_inv_of_det_ne_zero hM
      (posDef_playerControlHessian (hGbase.R_diag_pd i t)
        (posSemidef_maxEntRiccatiZ hGbase t.succ i)).det_pos.ne')
  refine ⟨hev_sol, hZ_all, hz_all, hK_all, hκ_all, hCov, fun i t x ↦ ?_⟩
  simp_rw [riccatiPolicy_apply, detRiccatiPolicy_apply,
    ← TauCeti.Probability.multivariateGaussian_zero_right (-(maxEntRiccatiGain Gbase t i)ᴸ x -
      maxEntRiccatiOffset Gbase t i)]
  exact tendsto_probMeasure_gaussian ((tendsto_toEuclideanLin_apply (hK_all t i)).neg.sub
    (hκ_all t i)) (hCov t i) (fun k ↦ (posDef_riccatiCov (hGseq k) t i).posSemidef)
    Matrix.PosSemidef.zero

/-- **Corollary 3 (Open-loop zero-regularization limit `λ^i → 0^+`)**: specializes
`closedLoop_tendsto_detLQ_of_tendsto_reg_zero` to open-loop `KLLQGGame`s. -/
theorem openLoop_tendsto_detLQ_of_tendsto_reg_zero {F : Filter α} {G₀ : KLLQGGame ι T nx m}
    (hG₀ : G₀.WellPosed) (hME : G₀.toClosedLoop.HasUniqueMaxEntRiccatiSolution)
    (regSeq : α → ι → ℝ) (hreg_pos : ∀ k i, 0 < regSeq k i)
    (hreg_zero : ∀ i, Tendsto (fun k ↦ regSeq k i) F (𝓝 0)) :
    let Gseq := fun k ↦ closedLoopGameWithReg G₀.toClosedLoop (regSeq k)
    (∀ᶠ k in F, (Gseq k).HasUniqueRiccatiSolution) ∧
    (∀ s i, Tendsto (fun k ↦ riccatiZ (Gseq k) s i) F (𝓝 (maxEntRiccatiZ G₀.toClosedLoop s i))) ∧
    (∀ s i, Tendsto (fun k ↦ riccatiz (Gseq k) s i) F (𝓝 (maxEntRiccatiz G₀.toClosedLoop s i))) ∧
    (∀ t i, Tendsto (fun k ↦ riccatiGain (Gseq k) t i) F (𝓝 (maxEntRiccatiGain G₀.toClosedLoop
      t i))) ∧ (∀ t i, Tendsto (fun k ↦ riccatiOffset (Gseq k) t i) F (𝓝 (maxEntRiccatiOffset
      G₀.toClosedLoop t i))) ∧ (∀ t i, Tendsto (fun k ↦ riccatiCov (Gseq k) t i) F (𝓝 0)) ∧
    (∀ i t x, Tendsto (fun k ↦ (riccatiPolicy (Gseq k) i t x).toProbabilityMeasure) F
      (𝓝 ((detRiccatiPolicy G₀.toClosedLoop i t x).toProbabilityMeasure))) :=
  closedLoop_tendsto_detLQ_of_tendsto_reg_zero hG₀.toClosedLoop hME regSeq hreg_pos hreg_zero

end DeterministicLQLimit

/-! ### 4. Joint Non-Vacuity Witness for Corollaries 1–3 -/

section Witness

/-- Non-degenerate coupled $N = 2, n_x = 2, m_i = 1, T = 1$ closed-loop KL-LQG witness game
jointly instantiating Corollaries 1–3. -/
noncomputable def reductionsWitnessGame : ClosedLoopKLLQGGame (Fin 2) 1 (Fin 2) (fun _ ↦ Fin 1)
    where
  initMean := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, -1]; initCov := 1; distCov := 1; A _ := 1
  B i _ := if i = 0 then Matrix.of ![![1], ![0]] else Matrix.of ![![0], ![1]]
  Q _ _ := Matrix.of ![![2, 1], ![1, 2]]; R _ _ _ := 1; regWeight _ := 1; refCov _ _ := 1
  refGain i t := if t = 0 then (if i = 0 then Matrix.of ![![1, -1]] else Matrix.of ![![0, 1]])
    else 0
  refOffset i t := if t = 0 then (if i = 0 then EuclideanSpace.single 0 1 else
    EuclideanSpace.single 0 (-1)) else 0

/-- `reductionsWitnessGame` satisfies `ClosedLoopKLLQGGame.WellPosed`. -/
theorem reductionsWitnessGame_wellPosed : reductionsWitnessGame.WellPosed where
  initCov_psd := Matrix.PosSemidef.one; distCov_psd := Matrix.PosSemidef.one
  Q_psd _ _ := by
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 0]]
    have hQ : reductionsWitnessGame.Q 0 0 = (1 : Matrix (Fin 2) (Fin 2) ℝ) + Mᵀ * M := by
      ext a b; fin_cases a <;> fin_cases b <;> simp [reductionsWitnessGame, M, Matrix.mul_apply,
        Fin.sum_univ_two] <;> norm_num
    have hM : (Mᵀ * M).PosSemidef := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.PosSemidef.one (n := Fin 2) (R := ℝ)).conjTranspose_mul_mul_same M
    change (reductionsWitnessGame.Q 0 0).PosSemidef
    exact hQ ▸ (Matrix.PosDef.one.add_posSemidef hM).posSemidef
  R_offDiag_psd _ _ _ _ := Matrix.PosSemidef.one; R_diag_pd _ _ := Matrix.PosDef.one
  reg_pos _ := zero_lt_one; refCov_pd _ _ := Matrix.PosDef.one

/-- Joint verification of `HasUniqueMaxEntRiccatiSolution` on `reductionsWitnessGame`. -/
theorem reductionsWitnessGame_hasUniqueMaxEntRiccatiSolution :
    reductionsWitnessGame.HasUniqueMaxEntRiccatiSolution := by
  set G := reductionsWitnessGame; have hZ2 i : maxEntRiccatiZ G (1 : Fin 2).succ i = 0 :=
    maxEntRiccatiZ_last G i
  have hLin1 (v : ∀ j, 𝔼 (Fin 1)) : maxEntRiccatiLin G 1 (maxEntRiccatiZ G (1 : Fin 2).succ) v = v
      := by funext i; rw [maxEntRiccatiLin_apply, hZ2 i]; simp [G, reductionsWitnessGame]
  have hbij1 := Function.bijective_iff_has_inverse.mpr ⟨id, hLin1, hLin1⟩
  have hK1 : maxEntRiccatiGain G 1 = 0 := funext fun i ↦ by
    obtain ⟨hK, _⟩ := maxEntRiccatiLin_stageGain_stageOffset G (fun _ ↦ 0) hbij1; ext a b
    have hx := hK (EuclideanSpace.single b 1); rw [hLin1] at hx; have hxi := congr_arg (fun f : (∀
      j, 𝔼 (Fin 1)) ↦ (f i) a) hx; rw [hZ2 i] at hxi; simp only [Matrix.mul_zero, Matrix.zero_mul,
      map_zero, LinearMap.zero_apply] at hxi; simpa [maxEntRiccatiGain_def, Matrix.toEuclideanLin,
      Matrix.ofLp_toLpLin, Matrix.mulVec, dotProduct, Pi.single_apply] using hxi
  have hZ1 i : maxEntRiccatiZ G (1 : Fin 2).castSucc i = Matrix.of ![![2, 1], ![1, 2]] := by
    rw [maxEntRiccatiZ_castSucc, maxEntStepZ_def, hZ2 i, hK1]; simp [G, reductionsWitnessGame]
  have hLin0 (v : ∀ j, 𝔼 (Fin 1)) : maxEntRiccatiLin G 0 (maxEntRiccatiZ G (0 : Fin 2).succ) v =
      fun i ↦ (3 : ℝ) • v i + (1 : ℝ) • v (1 - i) := by
    funext i; rw [maxEntRiccatiLin_apply, show (0 : Fin 2).succ = (1 : Fin 2).castSucc from rfl,
      hZ1 i]; ext a; fin_cases i <;> fin_cases a <;> simp [G, reductionsWitnessGame,
      Fin.sum_univ_two, Matrix.toEuclideanLin, Matrix.ofLp_toLpLin, Matrix.mulVec, dotProduct] <;>
      ring
  have hbij0 : Function.Bijective (maxEntRiccatiLin G 0 (maxEntRiccatiZ G (0 : Fin 2).succ)) :=
    Function.bijective_iff_has_inverse.mpr ⟨fun w i ↦ (3 / 8 : ℝ) • w i - (1 / 8 : ℝ) • w (1 -
      i), fun v ↦ by funext i; ext a; rw [hLin0]; fin_cases i <;> fin_cases a <;> simp <;> ring,
      fun w ↦ by funext i; ext a; rw [hLin0]; fin_cases i <;> fin_cases a <;> simp <;> ring⟩
  rw [ClosedLoopKLLQGGame.hasUniqueMaxEntRiccatiSolution_iff]; intro t; fin_cases t <;> assumption

/-- Joint non-vacuity witness instantiating Corollaries 1–3 on `reductionsWitnessGame`. -/
theorem reductionsWitnessGame_reductions_witness :
    reductionsWitnessGame.WellPosed ∧ reductionsWitnessGame.HasUniqueMaxEntRiccatiSolution ∧
      (∃! polStar : ∀ _ : Fin 2, Fin 2 → Kernel (𝔼 (Fin 2)) (𝔼 (Fin 1)),
        IsMaxEntFeedbackEquilibrium reductionsWitnessGame.toKLGame
          (fun _ ↦ admissibleLQGPolicies 1 (Fin 2) (Fin 1)) polStar) ∧
      (∀ (i : Fin 2) (t : Fin 2) (x : 𝔼 (Fin 2)), Tendsto (fun k : ℕ ↦ (riccatiPolicy
        (closedLoopGameWithReg reductionsWitnessGame (fun _ ↦ (k : ℝ) + 1)) i t
          x).toProbabilityMeasure) atTop (𝓝 ((affineGaussianKernel
            (reductionsWitnessGame.refGain i t) (reductionsWitnessGame.refOffset i t)
              (reductionsWitnessGame.refCov i t) x).toProbabilityMeasure))) ∧
      (∃! polStar : ∀ _ : Fin 2, Fin 2 → Kernel (𝔼 (Fin 2)) (𝔼 (Fin 1)),
        IsFeedbackNashEquilibrium (closedLoopGameWithReg reductionsWitnessGame 0).toKLGame
          (fun _ ↦ admissibleLQGPolicies 1 (Fin 2) (Fin 1)) polStar) ∧
      (∀ (i : Fin 2) (t : Fin 2) (x : 𝔼 (Fin 2)), Tendsto (fun k : ℕ ↦ (riccatiPolicy
        (closedLoopGameWithReg reductionsWitnessGame (fun _ ↦ ((k : ℝ) + 1)⁻¹)) i t
          x).toProbabilityMeasure) atTop (𝓝 ((detRiccatiPolicy reductionsWitnessGame i t
            x).toProbabilityMeasure))) := by
  have hwp := reductionsWitnessGame_wellPosed
  have hme := reductionsWitnessGame_hasUniqueMaxEntRiccatiSolution
  have hNatLim : Tendsto (fun k : ℕ ↦ (k : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))
  exact ⟨hwp, hme, closedLoop_existsUnique_maxEntFeedbackEquilibrium hwp hme,
    (closedLoop_tendsto_refPolicy_of_tendsto_reg hwp (fun (k : ℕ) _ ↦ (k : ℝ) + 1)
      (fun _ ↦ hNatLim)).2.2.2.2.2.2, detRiccatiPolicy_existsUnique_feedbackNashEquilibrium hwp
      hme, (closedLoop_tendsto_detLQ_of_tendsto_reg_zero hwp hme (fun (k : ℕ) _ ↦ ((k : ℝ) + 1)⁻¹)
      (fun k _ ↦ by positivity) (fun _ ↦ tendsto_inv_atTop_zero.comp hNatLim)).2.2.2.2.2.2⟩

end Witness

end Papers.arxiv_2402_14174
