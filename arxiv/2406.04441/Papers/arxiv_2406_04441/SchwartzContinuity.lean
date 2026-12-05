module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicola Garofalo, Alessandra Lunardi,
   "Schrödinger semigroups and the Hörmander hypoellipticity condition", arXiv:2406.04441v1,
   https://arxiv.org/abs/2406.04441. Copyright © 2024 Nicola Garofalo, Alessandra Lunardi,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2406_04441.SchwartzSemigroup
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.Inversion

/-!
# Schwartz-Space and $L^2$ Continuity of the Schrödinger Semigroup

This module establishes the Schwartz-space, pointwise, and $L^2$ continuity of the solution
operator `𝒯(t)` at `t = 0` and for all `t : ℝ`, supporting Proposition 2.4 (`\label{P:erwin}`) of
Nicola Garofalo and Alessandra Lunardi, *"Schrödinger semigroups and the Hörmander hypoellipticity
condition"*, `arXiv:2406.04441v1` (2024), under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

* **Schwartz-space continuity**: `continuous_schrodingerSemigroupSchwartz`,
  `tendsto_schrodingerSemigroupSchwartz_nhdsGT_zero_schwartz`.
* **Pointwise continuity**: `tendsto_schrodingerSemigroupSchwartz_nhds_zero`,
  `tendsto_schrodingerSemigroupSchwartz_nhdsGT_zero`.
* **Initial `L²` convergence**:
  `tendsto_integral_norm_sq_schrodingerSemigroupSchwartz_sub_nhdsGT_zero`.
-/

public section

namespace Papers.arxiv_2406_04441

open MeasureTheory Filter Topology
open scoped ContDiff FourierTransform InnerProductSpace Matrix Matrix.Norms.Operator SchwartzMap

attribute [local instance] Matrix.linftyOpTopologicalSpace

private abbrev MatR (m : ℕ) := Matrix (Fin m) (Fin m) ℝ
private abbrev ESp (m : ℕ) := EuclideanSpace ℝ (Fin m)
private abbrev SchwartzC (m : ℕ) := 𝓢(EuclideanSpace ℝ (Fin m), ℂ)

section Helpers

private noncomputable def mkRLM {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E] [FiniteDimensional ℝ E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [ContinuousSMul ℝ F] (f : E → F) (hadd : ∀ x y, f (x + y) = f x + f y)
    (hsmul : ∀ (r : ℝ) x, f (r • x) = r • f x) : E →L[ℝ] F :=
  LinearMap.toContinuousLinearMap { toFun := f, map_add' := hadd, map_smul' := hsmul }

private theorem mkRLM_apply {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E] [FiniteDimensional ℝ E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [ContinuousSMul ℝ F] (f : E → F) (hadd) (hsmul) (x : E) :
    mkRLM f hadd hsmul x = f x := rfl

private noncomputable def coordRLM {m : ℕ} (i : Fin m) : ESp m →L[ℝ] ℝ :=
  mkRLM (fun v ↦ v.ofLp i) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

private theorem coordRLM_apply {m : ℕ} (i : Fin m) (u : ESp m) : coordRLM i u = u.ofLp i := rfl

private noncomputable def mulVecCLM {m : ℕ} (M : MatR m) : ESp m →L[ℝ] ESp m :=
  mkRLM (fun v ↦ WithLp.toLp 2 (M.mulVec v.ofLp))
    (fun _ _ ↦ by ext i; simp [Matrix.mulVec_add])
    (fun _ _ ↦ by ext i; simp [Matrix.mulVec_smul])

private theorem mulVecCLM_apply {m : ℕ} (M : MatR m) (v : ESp m) :
    mulVecCLM M v = WithLp.toLp 2 (M.mulVec v.ofLp) := rfl

private noncomputable def mulVecMatCLM {m : ℕ} : MatR m →L[ℝ] (ESp m →L[ℝ] ESp m) :=
  mkRLM mulVecCLM
    (fun _ _ ↦ by ext v i; simp [mulVecCLM_apply, Matrix.add_mulVec])
    (fun _ _ ↦ by ext v i; simp [mulVecCLM_apply, Matrix.smul_mulVec])

private theorem continuous_exp_smul {m : ℕ} (B : MatR m) :
    Continuous (fun s : ℝ ↦ NormedSpace.exp (s • B)) :=
  continuous_iff_continuousAt.mpr fun t ↦
    ((((Commute.refl B).smul_left t).exp_left).eq ▸ hasDerivAt_exp_smul_const B t).continuousAt

private theorem continuous_covMatrix {m : ℕ} (Q B : MatR m) : Continuous (covMatrix Q B) :=
  continuous_iff_continuousAt.mpr fun t ↦
    (hasDerivAt_covMatrix Q B t).differentiableAt.continuousAt

private noncomputable def schwartzDecayBound {m : ℕ} (k n : ℕ) (ψ : SchwartzC m) : ℝ :=
  2 ^ k * (SchwartzMap.seminorm ℝ 0 n ψ + SchwartzMap.seminorm ℝ k n ψ)

private theorem schwartzDecayBound_nonneg {m : ℕ} (k n : ℕ) (ψ : SchwartzC m) :
    0 ≤ schwartzDecayBound k n ψ :=
  mul_nonneg (by positivity) (add_nonneg (apply_nonneg _ _) (apply_nonneg _ _))

private theorem one_add_pow_mul_iteratedFDeriv_le {m : ℕ} (k n : ℕ) (ψ : SchwartzC m)
    (x : ESp m) :
    (1 + ‖x‖) ^ k * ‖iteratedFDeriv ℝ n ψ x‖ ≤ schwartzDecayBound k n ψ := by
  dsimp only [schwartzDecayBound]
  have h0 : 0 ≤ 2 ^ k * SchwartzMap.seminorm ℝ 0 n ψ :=
    mul_nonneg (by positivity) (apply_nonneg _ _)
  have hk : 0 ≤ 2 ^ k * SchwartzMap.seminorm ℝ k n ψ :=
    mul_nonneg (by positivity) (apply_nonneg _ _)
  by_cases hx : ‖x‖ ≤ 1
  · have h1 : (1 + ‖x‖) ^ k * ‖iteratedFDeriv ℝ n ψ x‖ ≤
        2 ^ k * SchwartzMap.seminorm ℝ 0 n ψ :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) k)
        (by simpa using SchwartzMap.le_seminorm ℝ 0 n ψ x) (norm_nonneg _) (by positivity)
    linarith
  · push Not at hx
    have h1 : (1 + ‖x‖) ^ k ≤ 2 ^ k * ‖x‖ ^ k :=
      (pow_le_pow_left₀ (by positivity) (by linarith) _).trans_eq (mul_pow 2 ‖x‖ k)
    have h12 : (1 + ‖x‖) ^ k * ‖iteratedFDeriv ℝ n ψ x‖ ≤
        2 ^ k * SchwartzMap.seminorm ℝ k n ψ :=
      (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans
        ((mul_assoc _ _ _).le.trans
          (mul_le_mul_of_nonneg_left (SchwartzMap.le_seminorm ℝ k n ψ x) (by positivity)))
    linarith

private theorem one_add_pow_mul_norm_le_seminorm {m : ℕ} (k : ℕ) (ψ : SchwartzC m)
    (x : ESp m) : (1 + ‖x‖) ^ k * ‖ψ x‖ ≤ schwartzDecayBound k 0 ψ := by
  simpa [norm_iteratedFDeriv_zero] using one_add_pow_mul_iteratedFDeriv_le k 0 ψ x

private theorem integrable_rpow_neg_dim_add_one {m : ℕ} (C : ℝ) :
    Integrable (fun x : ESp m ↦ C * (1 + ‖x‖) ^ (-((m + 1 : ℕ) : ℝ))) volume :=
  (integrable_one_add_norm (E := ESp m) (r := (m + 1 : ℕ))
    (by simp [finrank_euclideanSpace])).const_mul C

private theorem continuous_finset_sum_mem {α ι : Type*} [TopologicalSpace α] (s : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  induction s using Finset.cons_induction with
  | empty => simp [continuous_const]
  | cons a s _ ih =>
    simp only [Finset.sum_cons]
    exact (hf a (Finset.mem_cons_self _ _)).add (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

end Helpers

section ContinuityInSchwartz

private theorem schrodingerSemigroupSchwartz_eq_comp {m : ℕ} (Q B : MatR m) (t : ℝ)
    (φ : SchwartzC m) :
    schrodingerSemigroupSchwartz Q B t φ =
      SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (expDriftCLE B t)
        (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
          (LinearIsometryEquiv.neg ℝ (E := ESp m))
          (SchwartzMap.fourierTransformCLM ℂ
            (SchwartzMap.smulLeftCLM ℂ (schrodingerMultiplier Q B t) (𝓕 φ)))) := by
  ext x
  rw [SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
    SchwartzMap.fourierTransformCLM_apply (𝕜 := ℂ), ← SchwartzMap.fourierInv_apply_eq,
    schrodingerSemigroupSchwartz_eq_integral, SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
  refine integral_congr_ae (.of_forall fun η ↦ ?_); dsimp only
  rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_schrodingerMultiplier Q B t),
    smul_eq_mul, SchwartzMap.fourier_coe, smul_eq_mul]
  ring

private noncomputable def multQuadExp {m : ℕ} (M : MatR m) (ξ : ESp m) : ℂ :=
  Complex.exp (-4 * Real.pi ^ 2 * Complex.I * ((star ξ.ofLp ⬝ᵥ M.mulVec ξ.ofLp : ℝ) : ℂ))

private theorem norm_multQuadExp {m : ℕ} (M : MatR m) (ξ : ESp m) : ‖multQuadExp M ξ‖ = 1 := by
  have heq : multQuadExp M ξ = Complex.exp
      (((-4 * Real.pi ^ 2 * (star ξ.ofLp ⬝ᵥ M.mulVec ξ.ofLp) : ℝ) : ℂ) * Complex.I) := by
    simp only [multQuadExp, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat,
      Complex.ofReal_pow]
    congr 1; ring
  rw [heq, Complex.norm_exp_ofReal_mul_I]

private theorem contDiff_multQuadExp {m : ℕ} (M : MatR m) : ContDiff ℝ ∞ (multQuadExp M) :=
  Complex.contDiff_exp.comp (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
    (hasTemperateGrowth_quadForm M).1))

private noncomputable def quadFormFDerivCLM {m : ℕ} (M : MatR m) (η : ESp m) : ESp m →L[ℝ] ℝ :=
  mkRLM (fun v ↦ star η.ofLp ⬝ᵥ M.mulVec v.ofLp + star v.ofLp ⬝ᵥ M.mulVec η.ofLp)
    (fun _ _ ↦ by simp [Matrix.mulVec_add, dotProduct_add]; ring)
    (fun _ _ ↦ by simp only [star_trivial, WithLp.ofLp_smul, smul_eq_mul,
      Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct]; ring)

private theorem quadFormFDerivCLM_apply {m : ℕ} (M : MatR m) (η v : ESp m) :
    quadFormFDerivCLM M η v =
      star η.ofLp ⬝ᵥ M.mulVec v.ofLp + star v.ofLp ⬝ᵥ M.mulVec η.ofLp := rfl

private theorem hasFDerivAt_quadForm {m : ℕ} (M : MatR m) (η : ESp m) :
    HasFDerivAt (fun u : ESp m ↦ star u.ofLp ⬝ᵥ M.mulVec u.ofLp) (quadFormFDerivCLM M η) η := by
  have heq : (fun u : ESp m ↦ star u.ofLp ⬝ᵥ M.mulVec u.ofLp) =
      fun u ↦ ∑ i : Fin m, ∑ j : Fin m, M i j * (coordRLM i u * coordRLM j u) := by
    ext u
    simp only [coordRLM_apply, star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [heq]
  refine (HasFDerivAt.fun_sum fun i _ ↦ HasFDerivAt.fun_sum fun j _ ↦
    ((coordRLM i).hasFDerivAt.mul (coordRLM j).hasFDerivAt).const_mul (M i j)).congr_fderiv ?_
  ext v
  simp only [quadFormFDerivCLM_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply, add_apply,
    coordRLM_apply, smul_eq_mul, star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum,
    mul_add, Finset.sum_add_distrib]
  exact congrArg₂ (· + ·)
    (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring)
    (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring)

private noncomputable def quadDerivMap {m : ℕ} (M : MatR m) : ESp m →L[ℝ] (ESp m →L[ℝ] ℂ) :=
  mkRLM (fun ξ ↦ mkRLM (fun v ↦ (-4 * Real.pi ^ 2 * Complex.I) *
      ((⟪ξ, mulVecCLM M v⟫_ℝ + ⟪v, mulVecCLM M ξ⟫_ℝ : ℝ) : ℂ))
    (fun _ _ ↦ by simp only [map_add, inner_add_right, inner_add_left, Complex.ofReal_add]; ring)
    (fun _ _ ↦ by simp only [map_smul, inner_smul_right, real_inner_smul_left,
      Complex.ofReal_add, Complex.ofReal_mul, Complex.real_smul]; ring))
  (fun _ _ ↦ by ext v; simp only [mkRLM_apply, add_apply, map_add, inner_add_left,
    inner_add_right, Complex.ofReal_add]; ring)
  (fun _ _ ↦ by ext v; simp only [mkRLM_apply, smul_apply, map_smul, real_inner_smul_left,
    inner_smul_right, Complex.ofReal_add, Complex.ofReal_mul, Complex.real_smul]; ring)

private theorem quadDerivMap_apply {m : ℕ} (M : MatR m) (ξ v : ESp m) :
    quadDerivMap M ξ v = (-4 * Real.pi ^ 2 * Complex.I) *
      ((⟪ξ, mulVecCLM M v⟫_ℝ + ⟪v, mulVecCLM M ξ⟫_ℝ : ℝ) : ℂ) := rfl

private theorem quadDerivMap_sub {m : ℕ} (M₁ M₀ : MatR m) :
    quadDerivMap (M₁ - M₀) = quadDerivMap M₁ - quadDerivMap M₀ := by
  ext ξ v
  have hmv : mulVecCLM (M₁ - M₀) = mulVecCLM M₁ - mulVecCLM M₀ := by
    ext u i; simp [mulVecCLM_apply, Matrix.sub_mulVec]
  simp only [quadDerivMap_apply, sub_apply, hmv, inner_sub_right]
  push_cast; ring

private theorem norm_quadDerivMap_le {m : ℕ} (M : MatR m) :
    ‖quadDerivMap M‖ ≤ 8 * Real.pi ^ 2 * ‖mulVecMatCLM (m := m)‖ * ‖M‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ξ ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [quadDerivMap_apply, norm_mul]
  have hpi : ‖-4 * (Real.pi : ℂ) ^ 2 * Complex.I‖ = 4 * Real.pi ^ 2 := by
    rw [show -4 * (Real.pi : ℂ) ^ 2 * Complex.I =
        ((-(4 * Real.pi ^ 2) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_neg,
      abs_of_pos (by positivity)]
  have hM : ‖mulVecCLM M‖ ≤ ‖mulVecMatCLM (m := m)‖ * ‖M‖ := mulVecMatCLM.le_opNorm M
  have h1 : |⟪ξ, mulVecCLM M v⟫_ℝ| ≤ ‖mulVecMatCLM (m := m)‖ * ‖M‖ * ‖ξ‖ * ‖v‖ :=
    calc |⟪ξ, mulVecCLM M v⟫_ℝ| ≤ ‖ξ‖ * ‖mulVecCLM M v‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖ξ‖ * (‖mulVecCLM M‖ * ‖v‖) :=
          mul_le_mul_of_nonneg_left ((mulVecCLM M).le_opNorm v) (norm_nonneg _)
      _ ≤ ‖ξ‖ * (‖mulVecMatCLM (m := m)‖ * ‖M‖ * ‖v‖) := by gcongr
      _ = ‖mulVecMatCLM (m := m)‖ * ‖M‖ * ‖ξ‖ * ‖v‖ := by ring
  have h2 : |⟪v, mulVecCLM M ξ⟫_ℝ| ≤ ‖mulVecMatCLM (m := m)‖ * ‖M‖ * ‖ξ‖ * ‖v‖ :=
    calc |⟪v, mulVecCLM M ξ⟫_ℝ| ≤ ‖v‖ * ‖mulVecCLM M ξ‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖v‖ * (‖mulVecCLM M‖ * ‖ξ‖) :=
          mul_le_mul_of_nonneg_left ((mulVecCLM M).le_opNorm ξ) (norm_nonneg _)
      _ ≤ ‖v‖ * (‖mulVecMatCLM (m := m)‖ * ‖M‖ * ‖ξ‖) := by gcongr
      _ = ‖mulVecMatCLM (m := m)‖ * ‖M‖ * ‖ξ‖ * ‖v‖ := by ring
  rw [hpi, Complex.norm_real, Real.norm_eq_abs]
  calc 4 * Real.pi ^ 2 * |⟪ξ, mulVecCLM M v⟫_ℝ + ⟪v, mulVecCLM M ξ⟫_ℝ|
      ≤ 4 * Real.pi ^ 2 * (|⟪ξ, mulVecCLM M v⟫_ℝ| + |⟪v, mulVecCLM M ξ⟫_ℝ|) :=
        mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)
    _ ≤ 4 * Real.pi ^ 2 * (2 * (‖mulVecMatCLM (m := m)‖ * ‖M‖ * ‖ξ‖ * ‖v‖)) := by
        gcongr; linarith
    _ = 8 * Real.pi ^ 2 * ‖mulVecMatCLM (m := m)‖ * ‖M‖ * ‖ξ‖ * ‖v‖ := by ring

private theorem fderiv_multQuadExp {m : ℕ} (M : MatR m) :
    fderiv ℝ (multQuadExp M) = fun ξ ↦ multQuadExp M ξ • quadDerivMap M ξ := by
  ext ξ v
  have hexp := ((Complex.ofRealCLM.hasFDerivAt.comp ξ
    (hasFDerivAt_quadForm M ξ)).const_mul (-4 * Real.pi ^ 2 * Complex.I)).cexp
  change HasFDerivAt (multQuadExp M) _ ξ at hexp
  rw [hexp.fderiv]
  have h1 : ⟪ξ, mulVecCLM M v⟫_ℝ = star ξ.ofLp ⬝ᵥ M.mulVec v.ofLp := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; rfl
  have h2 : ⟪v, mulVecCLM M ξ⟫_ℝ = star v.ofLp ⬝ᵥ M.mulVec ξ.ofLp := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; rfl
  simp only [smul_apply, ContinuousLinearMap.comp_apply, Function.comp_apply,
    Complex.ofRealCLM_apply, quadFormFDerivCLM_apply, quadDerivMap_apply, multQuadExp,
    h1, h2, smul_eq_mul]

private theorem norm_iteratedFDeriv_clm_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {m : ℕ} (L : ESp m →L[ℝ] F) (i : ℕ) (ξ : ESp m) :
    ‖iteratedFDeriv ℝ i L ξ‖ ≤ ‖L‖ * (1 + ‖ξ‖) := by
  have h1xi : 1 ≤ 1 + ‖ξ‖ := by linarith [norm_nonneg ξ]
  rcases i with _ | _ | i
  · rw [norm_iteratedFDeriv_zero]
    exact (L.le_opNorm ξ).trans (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg L))
  · rw [norm_iteratedFDeriv_one, L.fderiv]; exact le_mul_of_one_le_right (norm_nonneg L) h1xi
  · rw [← norm_iteratedFDeriv_fderiv]
    have hf : fderiv ℝ (fun y : ESp m ↦ L y) = fun _ ↦ L := funext fun y ↦ L.fderiv
    rw [hf, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero i), Pi.zero_apply, norm_zero]
    positivity

private theorem exists_bound_iteratedFDeriv_multQuadExp {m : ℕ} (j : ℕ) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i ≤ j, ∀ M : MatR m, ‖M‖ ≤ R → ∀ ξ : ESp m,
      ‖iteratedFDeriv ℝ i (multQuadExp M) ξ‖ ≤ C * (1 + ‖ξ‖) ^ i := by
  induction j with
  | zero =>
    refine ⟨1, zero_le_one, fun i hi M _ ξ ↦ ?_⟩
    obtain rfl : i = 0 := Nat.le_zero.mp hi
    rw [norm_iteratedFDeriv_zero, norm_multQuadExp, pow_zero, mul_one]
  | succ j ih =>
    obtain ⟨C_ih, hC_ih, hih⟩ := ih
    let B_norm : ℝ := 8 * Real.pi ^ 2 * ‖mulVecMatCLM (m := m)‖ * R
    let C_new : ℝ := ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * C_ih * B_norm
    refine ⟨max C_ih C_new, le_trans hC_ih (le_max_left _ _), fun k hk M hM ξ ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hk) with hk_le | rfl
    · exact (hih k (Nat.lt_succ_iff.mp hk_le) M hM ξ).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    · rw [← norm_iteratedFDeriv_fderiv, fderiv_multQuadExp M]
      refine (norm_iteratedFDeriv_smul_le (𝕜 := ℝ) (𝕜' := ℂ)
        (contDiff_multQuadExp M) (quadDerivMap M).contDiff ξ (mod_cast le_top)).trans ?_
      have h1xi : 1 ≤ 1 + ‖ξ‖ := by linarith [norm_nonneg ξ]
      have hbd : ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
          ‖iteratedFDeriv ℝ i (multQuadExp M) ξ‖ *
          ‖iteratedFDeriv ℝ (j - i) (quadDerivMap M) ξ‖ ≤ C_new * (1 + ‖ξ‖) ^ (j + 1) := by
        dsimp only [C_new]; rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hi_le : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have h_m : ‖iteratedFDeriv ℝ i (multQuadExp M) ξ‖ ≤ C_ih * (1 + ‖ξ‖) ^ j :=
          (hih i hi_le M hM ξ).trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ h1xi hi_le) hC_ih)
        have h_q : ‖iteratedFDeriv ℝ (j - i) (quadDerivMap M) ξ‖ ≤ B_norm * (1 + ‖ξ‖) :=
          (norm_iteratedFDeriv_clm_le (quadDerivMap M) (j - i) ξ).trans
            (mul_le_mul_of_nonneg_right ((norm_quadDerivMap_le M).trans
              (mul_le_mul_of_nonneg_left hM (by positivity))) (by positivity))
        calc (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i (multQuadExp M) ξ‖ *
              ‖iteratedFDeriv ℝ (j - i) (quadDerivMap M) ξ‖
            ≤ (j.choose i : ℝ) * (C_ih * (1 + ‖ξ‖) ^ j) * (B_norm * (1 + ‖ξ‖)) := by gcongr
          _ = (j.choose i : ℝ) * C_ih * B_norm * (1 + ‖ξ‖) ^ (j + 1) := by rw [pow_succ]; ring
      exact hbd.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

private theorem exists_bound_iteratedFDeriv_multQuadExp_sub {m : ℕ} (j : ℕ) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i ≤ j, ∀ M₁ M₀ : MatR m, ‖M₁‖ ≤ R → ‖M₀‖ ≤ R → ∀ ξ : ESp m,
      ‖iteratedFDeriv ℝ i (fun η ↦ multQuadExp M₁ η - multQuadExp M₀ η) ξ‖ ≤
        C * ‖M₁ - M₀‖ * (1 + ‖ξ‖) ^ (i + 2) := by
  let C_q : ℝ := 8 * Real.pi ^ 2 * ‖mulVecMatCLM (m := m)‖
  induction j with
  | zero =>
    refine ⟨4 * Real.pi ^ 2 * ‖mulVecMatCLM (m := m)‖, by positivity,
      fun i hi M₁ M₀ _ _ ξ ↦ ?_⟩
    obtain rfl : i = 0 := Nat.le_zero.mp hi
    rw [norm_iteratedFDeriv_zero]
    let r₁ : ℝ := -4 * Real.pi ^ 2 * (star ξ.ofLp ⬝ᵥ M₁.mulVec ξ.ofLp)
    let r₀ : ℝ := -4 * Real.pi ^ 2 * (star ξ.ofLp ⬝ᵥ M₀.mulVec ξ.ofLp)
    have hcexp_lip : ‖Complex.exp ((r₁ : ℂ) * Complex.I) -
          Complex.exp ((r₀ : ℂ) * Complex.I)‖ ≤ |r₁ - r₀| := by
      have hd : ∀ t : ℝ, HasDerivAt (fun r : ℝ ↦ Complex.exp ((r : ℂ) * Complex.I))
          (Complex.exp ((t : ℂ) * Complex.I) * Complex.I) t := fun t ↦
        (((hasDerivAt_id t).ofReal_comp.mul_const Complex.I).cexp).congr_deriv (by simp)
      exact (convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun t _ ↦ (hd t).hasDerivWithinAt)
        (fun t _ ↦ by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_I, mul_one])
        (Set.mem_univ r₀) (Set.mem_univ r₁)).trans_eq (by simp [Real.norm_eq_abs])
    have hmeq : multQuadExp M₁ ξ - multQuadExp M₀ ξ =
        Complex.exp ((r₁ : ℂ) * Complex.I) - Complex.exp ((r₀ : ℂ) * Complex.I) := by
      simp only [multQuadExp, r₁, r₀]; push_cast; ring_nf
    have hquad_sub : r₁ - r₀ = -4 * Real.pi ^ 2 * ⟪ξ, mulVecCLM (M₁ - M₀) ξ⟫_ℝ := by
      have hin : ⟪ξ, mulVecCLM (M₁ - M₀) ξ⟫_ℝ = star ξ.ofLp ⬝ᵥ (M₁ - M₀).mulVec ξ.ofLp := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; rfl
      rw [hin, Matrix.sub_mulVec, dotProduct_sub]; dsimp only [r₁, r₀]; ring
    have hinner_le : |⟪ξ, mulVecCLM (M₁ - M₀) ξ⟫_ℝ| ≤
        ‖mulVecMatCLM (m := m)‖ * ‖M₁ - M₀‖ * (1 + ‖ξ‖) ^ 2 := by
      have h1 := abs_real_inner_le_norm ξ (mulVecCLM (M₁ - M₀) ξ)
      have h2 : ‖mulVecCLM (M₁ - M₀) ξ‖ ≤ ‖mulVecMatCLM (m := m)‖ * ‖M₁ - M₀‖ * ‖ξ‖ :=
        ((mulVecCLM (M₁ - M₀)).le_opNorm ξ).trans
          (mul_le_mul_of_nonneg_right (mulVecMatCLM.le_opNorm (M₁ - M₀)) (norm_nonneg _))
      have hsq : ‖ξ‖ * ‖ξ‖ ≤ (1 + ‖ξ‖) ^ 2 := by nlinarith [norm_nonneg ξ]
      calc |⟪ξ, mulVecCLM (M₁ - M₀) ξ⟫_ℝ| ≤ ‖ξ‖ * (‖mulVecMatCLM (m := m)‖ * ‖M₁ - M₀‖ * ‖ξ‖) :=
            h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _))
        _ = ‖mulVecMatCLM (m := m)‖ * ‖M₁ - M₀‖ * (‖ξ‖ * ‖ξ‖) := by ring
        _ ≤ ‖mulVecMatCLM (m := m)‖ * ‖M₁ - M₀‖ * (1 + ‖ξ‖) ^ 2 := by gcongr
    have habs : |(-4 : ℝ) * Real.pi ^ 2| = 4 * Real.pi ^ 2 := by
      rw [show (-4 : ℝ) * Real.pi ^ 2 = -(4 * Real.pi ^ 2) by ring, abs_neg,
        abs_of_pos (by positivity)]
    rw [hmeq]
    calc ‖Complex.exp ((r₁ : ℂ) * Complex.I) - Complex.exp ((r₀ : ℂ) * Complex.I)‖
        ≤ |r₁ - r₀| := hcexp_lip
      _ = 4 * Real.pi ^ 2 * |⟪ξ, mulVecCLM (M₁ - M₀) ξ⟫_ℝ| := by rw [hquad_sub, abs_mul, habs]
      _ ≤ 4 * Real.pi ^ 2 * (‖mulVecMatCLM (m := m)‖ * ‖M₁ - M₀‖ * (1 + ‖ξ‖) ^ 2) := by gcongr
      _ = 4 * Real.pi ^ 2 * ‖mulVecMatCLM (m := m)‖ * ‖M₁ - M₀‖ * (1 + ‖ξ‖) ^ (0 + 2) := by ring
  | succ j ih =>
    obtain ⟨C_ih, hC_ih, hih⟩ := ih
    obtain ⟨C_s, hC_s, hs⟩ := exists_bound_iteratedFDeriv_multQuadExp (m := m) j R
    let C₁ : ℝ := ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * C_ih * (C_q * R)
    let C₂ : ℝ := ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * C_s * C_q
    refine ⟨max C_ih (C₁ + C₂), le_trans hC_ih (le_max_left _ _), fun k hk M₁ M₀ hM₁ hM₀ ξ ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hk) with hk_le | rfl
    · exact (hih k (Nat.lt_succ_iff.mp hk_le) M₁ M₀ hM₁ hM₀ ξ).trans
        (by gcongr; exact le_max_left _ _)
    · rw [← norm_iteratedFDeriv_fderiv]
      have hfd_sub : fderiv ℝ (fun η ↦ multQuadExp M₁ η - multQuadExp M₀ η) =
          fun η ↦ (multQuadExp M₁ η - multQuadExp M₀ η) • quadDerivMap M₁ η +
            multQuadExp M₀ η • quadDerivMap (M₁ - M₀) η := by
        ext η v
        rw [fderiv_fun_sub ((contDiff_multQuadExp M₁).differentiable (by simp) η)
          ((contDiff_multQuadExp M₀).differentiable (by simp) η), sub_apply,
          fderiv_multQuadExp M₁, fderiv_multQuadExp M₀, quadDerivMap_sub]
        simp only [smul_apply, add_apply, sub_apply, smul_eq_mul]; ring
      rw [hfd_sub]
      have hf₁ : ContDiff ℝ ∞ (fun η ↦ (multQuadExp M₁ η - multQuadExp M₀ η) • quadDerivMap M₁ η) :=
        ((contDiff_multQuadExp M₁).sub (contDiff_multQuadExp M₀)).smul (quadDerivMap M₁).contDiff
      have hf₂ : ContDiff ℝ ∞ (fun η ↦ multQuadExp M₀ η • quadDerivMap (M₁ - M₀) η) :=
        (contDiff_multQuadExp M₀).smul (quadDerivMap (M₁ - M₀)).contDiff
      have hadd := (iteratedFDeriv_add_apply (𝕜 := ℝ) (hf₁.of_le (mod_cast le_top)).contDiffAt
        (hf₂.of_le (mod_cast le_top)).contDiffAt (i := j) (x := ξ)).symm
      have hnorm_add : ‖iteratedFDeriv ℝ j (fun η ↦ (multQuadExp M₁ η - multQuadExp M₀ η) •
            quadDerivMap M₁ η + multQuadExp M₀ η • quadDerivMap (M₁ - M₀) η) ξ‖ ≤
          ‖iteratedFDeriv ℝ j (fun η ↦ (multQuadExp M₁ η - multQuadExp M₀ η) •
            quadDerivMap M₁ η) ξ‖ +
          ‖iteratedFDeriv ℝ j (fun η ↦ multQuadExp M₀ η • quadDerivMap (M₁ - M₀) η) ξ‖ := by
        rw [show (fun η ↦ (multQuadExp M₁ η - multQuadExp M₀ η) • quadDerivMap M₁ η +
            multQuadExp M₀ η • quadDerivMap (M₁ - M₀) η) = _ + _ from rfl, ← hadd]
        exact norm_add_le _ _
      have h1xi : 1 ≤ 1 + ‖ξ‖ := by linarith [norm_nonneg ξ]
      have hterm1 : ‖iteratedFDeriv ℝ j (fun η ↦ (multQuadExp M₁ η - multQuadExp M₀ η) •
            quadDerivMap M₁ η) ξ‖ ≤ C₁ * ‖M₁ - M₀‖ * (1 + ‖ξ‖) ^ (j + 1 + 2) := by
        refine (norm_iteratedFDeriv_smul_le (𝕜 := ℝ) (𝕜' := ℂ)
          ((contDiff_multQuadExp M₁).sub (contDiff_multQuadExp M₀))
          (quadDerivMap M₁).contDiff ξ (mod_cast le_top)).trans ?_
        dsimp only [C₁]; rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hi_le : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have h_d : ‖iteratedFDeriv ℝ i (fun η ↦ multQuadExp M₁ η - multQuadExp M₀ η) ξ‖ ≤
            C_ih * ‖M₁ - M₀‖ * (1 + ‖ξ‖) ^ (j + 2) :=
          (hih i hi_le M₁ M₀ hM₁ hM₀ ξ).trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ h1xi (by omega)) (by positivity))
        have h_q : ‖iteratedFDeriv ℝ (j - i) (quadDerivMap M₁) ξ‖ ≤ C_q * R * (1 + ‖ξ‖) :=
          (norm_iteratedFDeriv_clm_le (quadDerivMap M₁) (j - i) ξ).trans
            (mul_le_mul_of_nonneg_right
              ((norm_quadDerivMap_le M₁).trans (mul_le_mul_of_nonneg_left hM₁ (by positivity)))
              (by positivity))
        calc (j.choose i : ℝ) *
              ‖iteratedFDeriv ℝ i (fun η ↦ multQuadExp M₁ η - multQuadExp M₀ η) ξ‖ *
              ‖iteratedFDeriv ℝ (j - i) (quadDerivMap M₁) ξ‖
            ≤ (j.choose i : ℝ) * (C_ih * ‖M₁ - M₀‖ * (1 + ‖ξ‖) ^ (j + 2)) *
                (C_q * R * (1 + ‖ξ‖)) := by gcongr
          _ = (j.choose i : ℝ) * C_ih * (C_q * R) * ‖M₁ - M₀‖ * (1 + ‖ξ‖) ^ (j + 1 + 2) := by
              rw [show j + 1 + 2 = (j + 2) + 1 by omega, pow_succ]; ring
      have hterm2 : ‖iteratedFDeriv ℝ j (fun η ↦ multQuadExp M₀ η •
            quadDerivMap (M₁ - M₀) η) ξ‖ ≤ C₂ * ‖M₁ - M₀‖ * (1 + ‖ξ‖) ^ (j + 1 + 2) := by
        refine (norm_iteratedFDeriv_smul_le (𝕜 := ℝ) (𝕜' := ℂ)
          (contDiff_multQuadExp M₀) (quadDerivMap (M₁ - M₀)).contDiff ξ
          (mod_cast le_top)).trans ?_
        dsimp only [C₂]; rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hi_le : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have h_m : ‖iteratedFDeriv ℝ i (multQuadExp M₀) ξ‖ ≤ C_s * (1 + ‖ξ‖) ^ j :=
          (hs i hi_le M₀ hM₀ ξ).trans
            (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1xi hi_le) hC_s)
        have h_q' : ‖iteratedFDeriv ℝ (j - i) (quadDerivMap (M₁ - M₀)) ξ‖ ≤
            C_q * ‖M₁ - M₀‖ * (1 + ‖ξ‖) :=
          (norm_iteratedFDeriv_clm_le (quadDerivMap (M₁ - M₀)) (j - i) ξ).trans
            (mul_le_mul_of_nonneg_right (norm_quadDerivMap_le (M₁ - M₀)) (by positivity))
        have hp : (1 + ‖ξ‖) ^ (j + 1) ≤ (1 + ‖ξ‖) ^ (j + 1 + 2) :=
          pow_le_pow_right₀ h1xi (by omega)
        calc (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i (multQuadExp M₀) ξ‖ *
              ‖iteratedFDeriv ℝ (j - i) (quadDerivMap (M₁ - M₀)) ξ‖
            ≤ (j.choose i : ℝ) * (C_s * (1 + ‖ξ‖) ^ j) *
                (C_q * ‖M₁ - M₀‖ * (1 + ‖ξ‖)) := by gcongr
          _ = (j.choose i : ℝ) * C_s * C_q * ‖M₁ - M₀‖ * (1 + ‖ξ‖) ^ (j + 1) := by
              rw [pow_succ]; ring
          _ ≤ (j.choose i : ℝ) * C_s * C_q * ‖M₁ - M₀‖ * (1 + ‖ξ‖) ^ (j + 1 + 2) := by gcongr
      have hcomb : C₁ * ‖M₁ - M₀‖ * (1 + ‖ξ‖) ^ (j + 1 + 2) +
          C₂ * ‖M₁ - M₀‖ * (1 + ‖ξ‖) ^ (j + 1 + 2) =
          (C₁ + C₂) * ‖M₁ - M₀‖ * (1 + ‖ξ‖) ^ (j + 1 + 2) := by ring
      exact (hnorm_add.trans ((add_le_add hterm1 hterm2).trans_eq hcomb)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
          (norm_nonneg _)) (by positivity))

private theorem continuous_smulLeftCLM_schrodingerMultiplier {m : ℕ} (Q B : MatR m)
    (ψ : SchwartzC m) :
    Continuous (fun t : ℝ ↦ SchwartzMap.smulLeftCLM ℂ (schrodingerMultiplier Q B t) ψ) := by
  rw [continuous_iff_continuousAt]; intro t₀
  rw [ContinuousAt, (schwartz_withSeminorms ℝ (ESp m) ℂ).tendsto_nhds]
  rintro ⟨k, n⟩ ε hε
  have hcov_cont := continuous_covMatrix Q B
  obtain ⟨s_max, _, hs_max⟩ := isCompact_Icc.exists_isMaxOn
    ⟨t₀, ⟨by linarith, by linarith⟩⟩ (hcov_cont.norm.continuousOn (s := Set.Icc (t₀ - 1) (t₀ + 1)))
  let R : ℝ := ‖covMatrix Q B s_max‖
  have hR_bound : ∀ s ∈ Set.Icc (t₀ - 1) (t₀ + 1), ‖covMatrix Q B s‖ ≤ R := fun s hs ↦ hs_max hs
  obtain ⟨C_sub, hC_sub_nn, hC_sub⟩ :=
    exists_bound_iteratedFDeriv_multQuadExp_sub (m := m) n R
  let coeff (j : ℕ) : ℝ := (n.choose j : ℝ) * C_sub * schwartzDecayBound (k + (j + 2)) (n - j) ψ
  let K_tot : ℝ := ∑ j ∈ Finset.range (n + 1), coeff j
  have hK_nn : 0 ≤ K_tot := Finset.sum_nonneg fun j _ ↦
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hC_sub_nn) (schwartzDecayBound_nonneg _ _ _)
  have hsem_bound : ∀ s ∈ Set.Icc (t₀ - 1) (t₀ + 1),
      SchwartzMap.seminorm ℝ k n (SchwartzMap.smulLeftCLM ℂ (schrodingerMultiplier Q B s) ψ -
        SchwartzMap.smulLeftCLM ℂ (schrodingerMultiplier Q B t₀) ψ) ≤
      K_tot * ‖covMatrix Q B s - covMatrix Q B t₀‖ := by
    intro s hs
    refine SchwartzMap.seminorm_le_bound ℝ k n _ (mul_nonneg hK_nn (norm_nonneg _)) fun ξ ↦ ?_
    have heq_fn : ⇑(SchwartzMap.smulLeftCLM ℂ (schrodingerMultiplier Q B s) ψ -
        SchwartzMap.smulLeftCLM ℂ (schrodingerMultiplier Q B t₀) ψ) =
        fun η ↦ (multQuadExp (covMatrix Q B s) η - multQuadExp (covMatrix Q B t₀) η) * ψ η := by
      ext η
      rw [sub_apply,
        SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_schrodingerMultiplier Q B s),
        SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_schrodingerMultiplier Q B t₀),
        smul_eq_mul, smul_eq_mul, schrodingerMultiplier_apply, schrodingerMultiplier_apply,
        ← sub_mul]; rfl
    rw [heq_fn]
    have hmul := norm_iteratedFDeriv_mul_le (𝕜 := ℝ)
      ((contDiff_multQuadExp (covMatrix Q B s)).sub (contDiff_multQuadExp (covMatrix Q B t₀)))
      (ψ.smooth ⊤) ξ (n := n) (mod_cast le_top)
    calc ‖ξ‖ ^ k * ‖iteratedFDeriv ℝ n (fun η ↦
            (multQuadExp (covMatrix Q B s) η - multQuadExp (covMatrix Q B t₀) η) * ψ η) ξ‖
        ≤ ‖ξ‖ ^ k * ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) *
            ‖iteratedFDeriv ℝ j (fun η ↦ multQuadExp (covMatrix Q B s) η -
              multQuadExp (covMatrix Q B t₀) η) ξ‖ * ‖iteratedFDeriv ℝ (n - j) ψ ξ‖ :=
          mul_le_mul_of_nonneg_left hmul (pow_nonneg (norm_nonneg _) k)
      _ = ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) *
            ‖iteratedFDeriv ℝ j (fun η ↦ multQuadExp (covMatrix Q B s) η -
              multQuadExp (covMatrix Q B t₀) η) ξ‖ *
            (‖ξ‖ ^ k * ‖iteratedFDeriv ℝ (n - j) ψ ξ‖) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ ≤ ∑ j ∈ Finset.range (n + 1), coeff j * ‖covMatrix Q B s - covMatrix Q B t₀‖ := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hj_le : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have h1 := hC_sub j hj_le _ _ (hR_bound s hs)
            (hR_bound t₀ ⟨by linarith, by linarith⟩) ξ
          have hxk : ‖ξ‖ ^ k ≤ (1 + ‖ξ‖) ^ k :=
            pow_le_pow_left₀ (norm_nonneg _) (by linarith [norm_nonneg ξ]) k
          have h2 : (1 + ‖ξ‖) ^ (j + 2) * (‖ξ‖ ^ k * ‖iteratedFDeriv ℝ (n - j) ψ ξ‖) ≤
              schwartzDecayBound (k + (j + 2)) (n - j) ψ := by
            calc (1 + ‖ξ‖) ^ (j + 2) * (‖ξ‖ ^ k * ‖iteratedFDeriv ℝ (n - j) ψ ξ‖)
                ≤ (1 + ‖ξ‖) ^ (j + 2) *
                    ((1 + ‖ξ‖) ^ k * ‖iteratedFDeriv ℝ (n - j) ψ ξ‖) := by gcongr
              _ = (1 + ‖ξ‖) ^ (k + (j + 2)) * ‖iteratedFDeriv ℝ (n - j) ψ ξ‖ := by
                  rw [pow_add]; ring
              _ ≤ schwartzDecayBound (k + (j + 2)) (n - j) ψ :=
                  one_add_pow_mul_iteratedFDeriv_le (k + (j + 2)) (n - j) ψ ξ
          calc (n.choose j : ℝ) * ‖iteratedFDeriv ℝ j (fun η ↦ multQuadExp (covMatrix Q B s) η -
                multQuadExp (covMatrix Q B t₀) η) ξ‖ * (‖ξ‖ ^ k * ‖iteratedFDeriv ℝ (n - j) ψ ξ‖)
              ≤ (n.choose j : ℝ) * (C_sub * ‖covMatrix Q B s - covMatrix Q B t₀‖ *
                  (1 + ‖ξ‖) ^ (j + 2)) * (‖ξ‖ ^ k * ‖iteratedFDeriv ℝ (n - j) ψ ξ‖) := by gcongr
            _ = (n.choose j : ℝ) * C_sub * ‖covMatrix Q B s - covMatrix Q B t₀‖ *
                  ((1 + ‖ξ‖) ^ (j + 2) * (‖ξ‖ ^ k * ‖iteratedFDeriv ℝ (n - j) ψ ξ‖)) := by ring
            _ ≤ coeff j * ‖covMatrix Q B s - covMatrix Q B t₀‖ := by
                  dsimp only [coeff]
                  nlinarith [mul_nonneg (Nat.cast_nonneg (n.choose j))
                    (mul_nonneg hC_sub_nn (norm_nonneg (covMatrix Q B s - covMatrix Q B t₀)))]
      _ = K_tot * ‖covMatrix Q B s - covMatrix Q B t₀‖ := by rw [← Finset.sum_mul]
  have hcov_tend := Metric.tendsto_nhds.mp (hcov_cont.continuousAt (x := t₀))
    (ε / (K_tot + 1)) (by positivity)
  filter_upwards [Metric.ball_mem_nhds t₀ zero_lt_one, hcov_tend] with s hs_ball hs_cov
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs_ball
  rw [dist_eq_norm] at hs_cov
  refine (hsem_bound s ⟨by linarith [hs_ball.1], by linarith [hs_ball.2]⟩).trans_lt ?_
  calc K_tot * ‖covMatrix Q B s - covMatrix Q B t₀‖
      < (K_tot + 1) * (ε / (K_tot + 1)) := by
        by_cases h0 : ‖covMatrix Q B s - covMatrix Q B t₀‖ = 0
        · rw [h0, mul_zero]; positivity
        · exact mul_lt_mul' (by linarith) hs_cov (norm_nonneg _) (by positivity)
    _ = ε := mul_div_cancel₀ ε (by positivity)

private theorem continuous_expDriftCLE_clm {m : ℕ} (B : MatR m) :
    Continuous (fun s : ℝ ↦ (expDriftCLE B s).toContinuousLinearMap) := by
  have heq : (fun s : ℝ ↦ (expDriftCLE B s).toContinuousLinearMap) =
      fun s ↦ mulVecMatCLM (NormedSpace.exp (s • B)) := by
    funext s; ext v i
    simp [mulVecMatCLM, mkRLM_apply, mulVecCLM_apply, expDriftCLE_apply]
  rw [heq]; exact mulVecMatCLM.continuous.comp (continuous_exp_smul B)

private theorem seminorm_compCLM_le {m : ℕ} (k n : ℕ) (e : ESp m ≃L[ℝ] ESp m)
    {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (h1 : ‖(e : ESp m →L[ℝ] ESp m)‖ ≤ C₁) (h2 : ‖(e.symm : ESp m →L[ℝ] ESp m)‖ ≤ C₂)
    (ψ : SchwartzC m) :
    SchwartzMap.seminorm ℝ k n (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e ψ) ≤
      C₂ ^ k * C₁ ^ n * SchwartzMap.seminorm ℝ k n ψ := by
  let A : ESp m →L[ℝ] ESp m := e.toContinuousLinearMap
  refine SchwartzMap.seminorm_le_bound ℝ k n _ (by positivity) fun x ↦ ?_
  have hcomp_eq : (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e ψ : ESp m → ℂ) =
      (ψ : ESp m → ℂ) ∘ A := rfl
  rw [hcomp_eq, A.iteratedFDeriv_comp_right (ψ.smooth ⊤) x (mod_cast le_top)]
  have hnorm_deriv : ‖(iteratedFDeriv ℝ n ψ (A x)).compContinuousLinearMap (fun _ ↦ A)‖ ≤
      ‖iteratedFDeriv ℝ n ψ (A x)‖ * C₁ ^ n := by
    refine ((iteratedFDeriv ℝ n ψ (A x)).norm_compContinuousLinearMap_le _).trans ?_
    simp only [Finset.prod_const, Finset.card_fin]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h1 n) (norm_nonneg _)
  have hx_le : ‖x‖ ≤ C₂ * ‖A x‖ := by
    calc ‖x‖ = ‖e.symm (A x)‖ := congrArg norm (e.symm_apply_apply x).symm
      _ ≤ ‖(e.symm : ESp m →L[ℝ] ESp m)‖ * ‖A x‖ := e.symm.toContinuousLinearMap.le_opNorm _
      _ ≤ C₂ * ‖A x‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
  have hxk : ‖x‖ ^ k ≤ C₂ ^ k * ‖A x‖ ^ k :=
    (pow_le_pow_left₀ (norm_nonneg _) hx_le k).trans_eq (mul_pow C₂ ‖A x‖ k)
  calc ‖x‖ ^ k * ‖(iteratedFDeriv ℝ n ψ (A x)).compContinuousLinearMap (fun _ ↦ A)‖
      ≤ (C₂ ^ k * ‖A x‖ ^ k) * (‖iteratedFDeriv ℝ n ψ (A x)‖ * C₁ ^ n) :=
        mul_le_mul hxk hnorm_deriv (norm_nonneg _) (by positivity)
    _ = C₂ ^ k * C₁ ^ n * (‖A x‖ ^ k * ‖iteratedFDeriv ℝ n ψ (A x)‖) := by ring
    _ ≤ C₂ ^ k * C₁ ^ n * SchwartzMap.seminorm ℝ k n ψ :=
        mul_le_mul_of_nonneg_left (SchwartzMap.le_seminorm ℝ k n ψ (A x)) (by positivity)

private theorem norm_mul_iteratedFDeriv_comp_sub_le {m : ℕ} (k n : ℕ) (ψ₀ : SchwartzC m)
    (A₀ A₁ : ESp m →L[ℝ] ESp m) {C_inv C_op : ℝ} (hC_inv : 1 ≤ C_inv) (hC_op : 1 ≤ C_op)
    (hAx₀ : ∀ x : ESp m, ‖x‖ ≤ C_inv * ‖A₀ x‖) (hop₀ : ‖A₀‖ ≤ C_op) (hop₁ : ‖A₁‖ ≤ C_op)
    (hdiff : ‖A₁ - A₀‖ ≤ 1 / (2 * C_inv)) (x : ESp m) :
    ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (fun y ↦ ψ₀ (A₁ y) - ψ₀ (A₀ y)) x‖ ≤
      ((2 * C_inv) ^ (k + 1) * schwartzDecayBound (k + 1) (n + 1) ψ₀ * C_op ^ n +
        C_inv ^ k * SchwartzMap.seminorm ℝ k n ψ₀ * (n : ℝ) * C_op ^ (n - 1)) * ‖A₁ - A₀‖ := by
  have heq_sub : (fun y ↦ ψ₀ (A₁ y) - ψ₀ (A₀ y)) = (⇑ψ₀ ∘ A₁) - (⇑ψ₀ ∘ A₀) := rfl
  rw [heq_sub, iteratedFDeriv_sub_apply
    (((ψ₀.smooth ⊤).comp A₁.contDiff).of_le (mod_cast le_top)).contDiffAt
    (((ψ₀.smooth ⊤).comp A₀.contDiff).of_le (mod_cast le_top)).contDiffAt,
    A₁.iteratedFDeriv_comp_right (ψ₀.smooth ⊤) x (mod_cast le_top),
    A₀.iteratedFDeriv_comp_right (ψ₀.smooth ⊤) x (mod_cast le_top)]
  let L : ESp m → ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ ESp m) ℂ := iteratedFDeriv ℝ n ψ₀
  have hsplit : (L (A₁ x)).compContinuousLinearMap (fun _ ↦ A₁) -
        (L (A₀ x)).compContinuousLinearMap (fun _ ↦ A₀) =
      (L (A₁ x) - L (A₀ x)).compContinuousLinearMap (fun _ ↦ A₁) +
        ((L (A₀ x)).compContinuousLinearMap (fun _ ↦ A₁) -
          (L (A₀ x)).compContinuousLinearMap (fun _ ↦ A₀)) := by
    ext v; simp [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  rw [hsplit]
  have hterm1 : ‖x‖ ^ k * ‖(L (A₁ x) - L (A₀ x)).compContinuousLinearMap (fun _ ↦ A₁)‖ ≤
      (2 * C_inv) ^ (k + 1) * schwartzDecayBound (k + 1) (n + 1) ψ₀ * C_op ^ n * ‖A₁ - A₀‖ := by
    have hcomp_le : ‖(L (A₁ x) - L (A₀ x)).compContinuousLinearMap (fun _ ↦ A₁)‖ ≤
        ‖L (A₁ x) - L (A₀ x)‖ * C_op ^ n := by
      refine ((L (A₁ x) - L (A₀ x)).norm_compContinuousLinearMap_le _).trans ?_
      simp only [Finset.prod_const, Finset.card_fin]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hop₁ n) (norm_nonneg _)
    have hx_seg : ∀ z ∈ segment ℝ (A₀ x) (A₁ x), ‖x‖ ≤ 2 * C_inv * ‖z‖ := by
      rintro z hz; rw [segment_eq_image] at hz; obtain ⟨θ, hθ, rfl⟩ := hz
      have heq_z : A₀ x = ((1 - θ) • A₀ x + θ • A₁ x) - θ • (A₁ - A₀) x := by
        simp only [sub_apply]; module
      have hnorm_d : ‖θ • (A₁ - A₀) x‖ ≤ (1 / 2) * ‖A₀ x‖ := by
        rw [norm_smul, Real.norm_of_nonneg hθ.1]
        calc θ * ‖(A₁ - A₀) x‖ ≤ 1 * (‖A₁ - A₀‖ * ‖x‖) :=
              mul_le_mul hθ.2 ((A₁ - A₀).le_opNorm x) (norm_nonneg _) zero_le_one
          _ ≤ 1 * ((1 / (2 * C_inv)) * (C_inv * ‖A₀ x‖)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul hdiff (hAx₀ x) (norm_nonneg _)
                (by positivity)) zero_le_one
          _ = (1 / 2) * ‖A₀ x‖ := by field_simp
      have hstep : ‖A₀ x‖ ≤ ‖(1 - θ) • A₀ x + θ • A₁ x‖ + (1 / 2) * ‖A₀ x‖ := by
        calc ‖A₀ x‖ = ‖((1 - θ) • A₀ x + θ • A₁ x) - θ • (A₁ - A₀) x‖ := congrArg norm heq_z
          _ ≤ ‖(1 - θ) • A₀ x + θ • A₁ x‖ + ‖θ • (A₁ - A₀) x‖ := norm_sub_le _ _
          _ ≤ ‖(1 - θ) • A₀ x + θ • A₁ x‖ + (1 / 2) * ‖A₀ x‖ := by gcongr
      have hA₀_le : ‖A₀ x‖ ≤ 2 * ‖(1 - θ) • A₀ x + θ • A₁ x‖ := by linarith
      exact (hAx₀ x).trans ((mul_le_mul_of_nonneg_left hA₀_le (by positivity)).trans_eq (by ring))
    have hL_diff : Differentiable ℝ L :=
      (ψ₀.smooth ⊤).differentiable_iteratedFDeriv (mod_cast (WithTop.coe_lt_top n))
    let M_succ : ℝ := schwartzDecayBound (k + 1) (n + 1) ψ₀
    have hfderiv_bound : ∀ z ∈ segment ℝ (A₀ x) (A₁ x),
        ‖fderiv ℝ L z‖ ≤ (2 * C_inv) ^ (k + 1) * M_succ / (1 + ‖x‖) ^ (k + 1) := fun z hz ↦ by
      rw [norm_fderiv_iteratedFDeriv, le_div_iff₀ (by positivity)]
      have h1x_le : 1 + ‖x‖ ≤ 2 * C_inv * (1 + ‖z‖) := by
        have := hx_seg z hz; nlinarith [norm_nonneg z]
      calc ‖iteratedFDeriv ℝ (n + 1) ψ₀ z‖ * (1 + ‖x‖) ^ (k + 1)
          ≤ ‖iteratedFDeriv ℝ (n + 1) ψ₀ z‖ * (2 * C_inv * (1 + ‖z‖)) ^ (k + 1) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1x_le _) (norm_nonneg _)
        _ = (2 * C_inv) ^ (k + 1) * ((1 + ‖z‖) ^ (k + 1) * ‖iteratedFDeriv ℝ (n + 1) ψ₀ z‖) := by
            rw [mul_pow]; ring
        _ ≤ (2 * C_inv) ^ (k + 1) * M_succ :=
            mul_le_mul_of_nonneg_left (one_add_pow_mul_iteratedFDeriv_le (k + 1) (n + 1) ψ₀ z)
              (by positivity)
    have hmvt := (convex_segment (A₀ x) (A₁ x)).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ hL_diff z) hfderiv_bound
      (left_mem_segment ℝ (A₀ x) (A₁ x)) (right_mem_segment ℝ (A₀ x) (A₁ x))
    have hM_nn : 0 ≤ M_succ := schwartzDecayBound_nonneg _ _ _
    have hxk_le : ‖x‖ ^ k * ‖x‖ ≤ (1 + ‖x‖) ^ (k + 1) := by
      rw [← pow_succ]; exact pow_le_pow_left₀ (norm_nonneg _) (by linarith [norm_nonneg x]) _
    have hL_x : ‖x‖ ^ k * ‖L (A₁ x) - L (A₀ x)‖ ≤ (2 * C_inv) ^ (k + 1) * M_succ * ‖A₁ - A₀‖ := by
      calc ‖x‖ ^ k * ‖L (A₁ x) - L (A₀ x)‖
          ≤ ‖x‖ ^ k * (((2 * C_inv) ^ (k + 1) * M_succ / (1 + ‖x‖) ^ (k + 1)) *
              (‖A₁ - A₀‖ * ‖x‖)) :=
            mul_le_mul_of_nonneg_left (hmvt.trans (mul_le_mul_of_nonneg_left ((A₁ - A₀).le_opNorm x)
              (by positivity))) (pow_nonneg (norm_nonneg _) k)
        _ = (2 * C_inv) ^ (k + 1) * M_succ * ‖A₁ - A₀‖ * (‖x‖ ^ k * ‖x‖ / (1 + ‖x‖) ^ (k + 1)) := by
            ring
        _ ≤ (2 * C_inv) ^ (k + 1) * M_succ * ‖A₁ - A₀‖ * 1 := by
            gcongr; rwa [div_le_one (by positivity)]
        _ = (2 * C_inv) ^ (k + 1) * M_succ * ‖A₁ - A₀‖ := mul_one _
    calc ‖x‖ ^ k * ‖(L (A₁ x) - L (A₀ x)).compContinuousLinearMap (fun _ ↦ A₁)‖
        ≤ ‖x‖ ^ k * (‖L (A₁ x) - L (A₀ x)‖ * C_op ^ n) :=
          mul_le_mul_of_nonneg_left hcomp_le (pow_nonneg (norm_nonneg _) k)
      _ = (‖x‖ ^ k * ‖L (A₁ x) - L (A₀ x)‖) * C_op ^ n := by ring
      _ ≤ (2 * C_inv) ^ (k + 1) * M_succ * C_op ^ n * ‖A₁ - A₀‖ := by
          have := mul_le_mul_of_nonneg_right hL_x (by positivity : 0 ≤ C_op ^ n); linarith
  have hterm2 : ‖x‖ ^ k * ‖(L (A₀ x)).compContinuousLinearMap (fun _ ↦ A₁) -
        (L (A₀ x)).compContinuousLinearMap (fun _ ↦ A₀)‖ ≤
      C_inv ^ k * SchwartzMap.seminorm ℝ k n ψ₀ * (n : ℝ) * C_op ^ (n - 1) * ‖A₁ - A₀‖ := by
    have hslot := ((L (A₀ x)).compContinuousLinearMapLRight
      (E := fun _ : Fin n ↦ ESp m)).norm_image_sub_le (fun _ ↦ A₁) (fun _ ↦ A₀)
    have hmax_pi : max ‖(fun _ : Fin n ↦ A₁)‖ ‖(fun _ : Fin n ↦ A₀)‖ ≤ C_op :=
      max_le ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun _ ↦ hop₁)
        ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun _ ↦ hop₀)
    have hdiff_pi : ‖(fun _ : Fin n ↦ A₁) - (fun _ : Fin n ↦ A₀)‖ ≤ ‖A₁ - A₀‖ :=
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun _ ↦ le_rfl
    have hcomp_lip : ‖(L (A₀ x)).compContinuousLinearMap (fun _ ↦ A₁) -
          (L (A₀ x)).compContinuousLinearMap (fun _ ↦ A₀)‖ ≤
        ‖L (A₀ x)‖ * (n : ℝ) * C_op ^ (n - 1) * ‖A₁ - A₀‖ := by
      refine hslot.trans ?_; rw [Fintype.card_fin]; gcongr
      exact (L (A₀ x)).norm_compContinuousLinearMapLRight_le (fun _ ↦ ESp m)
    have hxk_L : ‖x‖ ^ k * ‖L (A₀ x)‖ ≤ C_inv ^ k * SchwartzMap.seminorm ℝ k n ψ₀ := by
      have hxk : ‖x‖ ^ k ≤ C_inv ^ k * ‖A₀ x‖ ^ k :=
        (pow_le_pow_left₀ (norm_nonneg _) (hAx₀ x) k).trans_eq (mul_pow C_inv ‖A₀ x‖ k)
      calc ‖x‖ ^ k * ‖L (A₀ x)‖ ≤ (C_inv ^ k * ‖A₀ x‖ ^ k) * ‖L (A₀ x)‖ :=
            mul_le_mul_of_nonneg_right hxk (norm_nonneg _)
        _ = C_inv ^ k * (‖A₀ x‖ ^ k * ‖iteratedFDeriv ℝ n ψ₀ (A₀ x)‖) := by ring
        _ ≤ C_inv ^ k * SchwartzMap.seminorm ℝ k n ψ₀ :=
            mul_le_mul_of_nonneg_left (SchwartzMap.le_seminorm ℝ k n ψ₀ (A₀ x)) (by positivity)
    calc ‖x‖ ^ k * ‖(L (A₀ x)).compContinuousLinearMap (fun _ ↦ A₁) -
          (L (A₀ x)).compContinuousLinearMap (fun _ ↦ A₀)‖
        ≤ ‖x‖ ^ k * (‖L (A₀ x)‖ * (n : ℝ) * C_op ^ (n - 1) * ‖A₁ - A₀‖) :=
          mul_le_mul_of_nonneg_left hcomp_lip (pow_nonneg (norm_nonneg _) k)
      _ = (‖x‖ ^ k * ‖L (A₀ x)‖) * ((n : ℝ) * C_op ^ (n - 1) * ‖A₁ - A₀‖) := by ring
      _ ≤ C_inv ^ k * SchwartzMap.seminorm ℝ k n ψ₀ * (n : ℝ) * C_op ^ (n - 1) * ‖A₁ - A₀‖ := by
          have := mul_le_mul_of_nonneg_right hxk_L
            (by positivity : 0 ≤ (n : ℝ) * C_op ^ (n - 1) * ‖A₁ - A₀‖); linarith
  calc ‖x‖ ^ k * ‖(L (A₁ x) - L (A₀ x)).compContinuousLinearMap (fun _ ↦ A₁) +
        ((L (A₀ x)).compContinuousLinearMap (fun _ ↦ A₁) -
          (L (A₀ x)).compContinuousLinearMap (fun _ ↦ A₀))‖
      ≤ ‖x‖ ^ k * ‖(L (A₁ x) - L (A₀ x)).compContinuousLinearMap (fun _ ↦ A₁)‖ +
        ‖x‖ ^ k * ‖(L (A₀ x)).compContinuousLinearMap (fun _ ↦ A₁) -
          (L (A₀ x)).compContinuousLinearMap (fun _ ↦ A₀)‖ := by
        rw [← mul_add]; exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
    _ ≤ _ := (add_le_add hterm1 hterm2).trans_eq (by ring)

private theorem seminorm_compCLM_sub_le {m : ℕ} (k n : ℕ) (e₀ e₁ : ESp m ≃L[ℝ] ESp m)
    (ψ₀ : SchwartzC m) {C_inv C_op : ℝ} (hC_inv : 1 ≤ C_inv) (hC_op : 1 ≤ C_op)
    (hinv : ‖(e₀.symm : ESp m →L[ℝ] ESp m)‖ ≤ C_inv)
    (hop₀ : ‖(e₀ : ESp m →L[ℝ] ESp m)‖ ≤ C_op)
    (hop₁ : ‖(e₁ : ESp m →L[ℝ] ESp m)‖ ≤ C_op)
    (hdiff : ‖(e₁ : ESp m →L[ℝ] ESp m) - (e₀ : ESp m →L[ℝ] ESp m)‖ ≤ 1 / (2 * C_inv)) :
    SchwartzMap.seminorm ℝ k n (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e₁ ψ₀ -
        SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e₀ ψ₀) ≤
      ((2 * C_inv) ^ (k + 1) * schwartzDecayBound (k + 1) (n + 1) ψ₀ * C_op ^ n +
        C_inv ^ k * SchwartzMap.seminorm ℝ k n ψ₀ * (n : ℝ) * C_op ^ (n - 1)) *
        ‖(e₁ : ESp m →L[ℝ] ESp m) - (e₀ : ESp m →L[ℝ] ESp m)‖ := by
  have hM_nn : 0 ≤ schwartzDecayBound (k + 1) (n + 1) ψ₀ := schwartzDecayBound_nonneg _ _ _
  refine SchwartzMap.seminorm_le_bound ℝ k n _ (by positivity) fun x ↦ ?_
  have hAx₀ : ∀ y : ESp m, ‖y‖ ≤ C_inv * ‖(e₀ : ESp m →L[ℝ] ESp m) y‖ := fun y ↦ by
    calc ‖y‖ = ‖e₀.symm ((e₀ : ESp m →L[ℝ] ESp m) y)‖ := congrArg norm (e₀.symm_apply_apply y).symm
      _ ≤ ‖(e₀.symm : ESp m →L[ℝ] ESp m)‖ * ‖(e₀ : ESp m →L[ℝ] ESp m) y‖ :=
          e₀.symm.toContinuousLinearMap.le_opNorm _
      _ ≤ C_inv * ‖(e₀ : ESp m →L[ℝ] ESp m) y‖ := mul_le_mul_of_nonneg_right hinv (norm_nonneg _)
  have heq : ⇑(SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e₁ ψ₀ -
      SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e₀ ψ₀) =
      fun y ↦ ψ₀ ((e₁ : ESp m →L[ℝ] ESp m) y) - ψ₀ ((e₀ : ESp m →L[ℝ] ESp m) y) := rfl
  rw [heq]
  exact norm_mul_iteratedFDeriv_comp_sub_le k n ψ₀ e₀.toContinuousLinearMap
    e₁.toContinuousLinearMap hC_inv hC_op hAx₀ hop₀ hop₁ hdiff x

private theorem continuous_compCLM_expDriftCLE {m : ℕ} (B : MatR m) {w : ℝ → SchwartzC m}
    (hw : Continuous w) :
    Continuous (fun t : ℝ ↦
      SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (expDriftCLE B t) (w t)) := by
  rw [continuous_iff_continuousAt]; intro t₀
  rw [ContinuousAt, (schwartz_withSeminorms ℝ (ESp m) ℂ).tendsto_nhds]
  rintro ⟨k, n⟩ ε hε
  obtain ⟨C₁, _, hC₁_bound⟩ := exists_opNorm_expDriftCLE_bound B (by linarith : t₀ - 1 ≤ t₀ + 1)
  obtain ⟨C₂, _, hC₂_bound⟩ := exists_opNorm_expDriftCLE_bound (-B) (by linarith : t₀ - 1 ≤ t₀ + 1)
  have hsymm_bound : ∀ s ∈ Set.Icc (t₀ - 1) (t₀ + 1),
      ‖(expDriftCLE B s).symm.toContinuousLinearMap‖ ≤ C₂ := fun s hs ↦ by
    have heq : (expDriftCLE B s).symm.toContinuousLinearMap =
        (expDriftCLE (-B) s).toContinuousLinearMap := by
      ext x i; simp [expDriftCLE_symm_apply, expDriftCLE_apply, smul_neg, neg_smul]
    rw [heq]; exact hC₂_bound s hs
  let ψ₀ : SchwartzC m := w t₀
  let A₀ : ESp m →L[ℝ] ESp m := (expDriftCLE B t₀).toContinuousLinearMap
  let C_inv : ℝ := max 1 ‖(expDriftCLE B t₀).symm.toContinuousLinearMap‖
  let C_op : ℝ := max 1 (‖A₀‖ + 1)
  have hC_inv : 1 ≤ C_inv := le_max_left _ _
  have hC_op : 1 ≤ C_op := le_max_left _ _
  let K_op : ℝ := (2 * C_inv) ^ (k + 1) * schwartzDecayBound (k + 1) (n + 1) ψ₀ * C_op ^ n +
    C_inv ^ k * SchwartzMap.seminorm ℝ k n ψ₀ * (n : ℝ) * C_op ^ (n - 1)
  have hM_nn : 0 ≤ schwartzDecayBound (k + 1) (n + 1) ψ₀ := schwartzDecayBound_nonneg _ _ _
  have hK_nn : 0 ≤ K_op := by dsimp only [K_op]; positivity
  have hw_tend := ((schwartz_withSeminorms ℝ (ESp m) ℂ).tendsto_nhds w (w t₀)).mp
    (hw.continuousAt (x := t₀)) (k, n) (ε / (2 * (C₂ ^ k * C₁ ^ n))) (by positivity)
  have hA_tend := Metric.tendsto_nhds.mp ((continuous_expDriftCLE_clm B).continuousAt (x := t₀))
    (min (1 / (2 * C_inv)) (ε / (2 * (K_op + 1)))) (by positivity)
  filter_upwards [Metric.ball_mem_nhds t₀ zero_lt_one, hw_tend, hA_tend] with s hs_b hs_w hs_A
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs_b
  rw [dist_eq_norm] at hs_A
  have hs_mem : s ∈ Set.Icc (t₀ - 1) (t₀ + 1) := ⟨by linarith [hs_b.1], by linarith [hs_b.2]⟩
  have hdiff_le : ‖(expDriftCLE B s).toContinuousLinearMap - A₀‖ ≤ 1 / (2 * C_inv) :=
    (lt_min_iff.mp hs_A).1.le
  have hop₀ : ‖A₀‖ ≤ C_op := by dsimp only [C_op]; linarith [le_max_right (1 : ℝ) (‖A₀‖ + 1)]
  have hop₁ : ‖(expDriftCLE B s).toContinuousLinearMap‖ ≤ C_op := by
    have h1 : ‖(expDriftCLE B s).toContinuousLinearMap - A₀‖ ≤ 1 :=
      hdiff_le.trans ((div_le_one (by positivity)).mpr (by linarith))
    have hnorm : ‖(expDriftCLE B s).toContinuousLinearMap‖ ≤
        ‖(expDriftCLE B s).toContinuousLinearMap - A₀‖ + ‖A₀‖ :=
      (congrArg norm (sub_add_cancel
        (expDriftCLE B s).toContinuousLinearMap A₀).symm).trans_le (norm_add_le _ _)
    linarith [le_max_right (1 : ℝ) (‖A₀‖ + 1)]
  have h1 : SchwartzMap.seminorm ℝ k n
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (expDriftCLE B s) (w s - ψ₀)) < ε / 2 := by
    have hsem := seminorm_compCLM_le k n (expDriftCLE B s) (by positivity) (by positivity)
      (hC₁_bound s hs_mem) (hsymm_bound s hs_mem) (w s - ψ₀)
    have hpos : 0 < C₂ ^ k * C₁ ^ n := by positivity
    calc SchwartzMap.seminorm ℝ k n
          (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (expDriftCLE B s) (w s - ψ₀))
        ≤ C₂ ^ k * C₁ ^ n * SchwartzMap.seminorm ℝ k n (w s - ψ₀) := hsem
      _ < C₂ ^ k * C₁ ^ n * (ε / (2 * (C₂ ^ k * C₁ ^ n))) := mul_lt_mul_of_pos_left hs_w hpos
      _ = ε / 2 := by field_simp
  have h2 : SchwartzMap.seminorm ℝ k n
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (expDriftCLE B s) ψ₀ -
        SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (expDriftCLE B t₀) ψ₀) < ε / 2 := by
    have hsem := seminorm_compCLM_sub_le k n (expDriftCLE B t₀) (expDriftCLE B s) ψ₀
      hC_inv hC_op (le_max_right _ _) hop₀ hop₁ hdiff_le
    calc SchwartzMap.seminorm ℝ k n
          (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (expDriftCLE B s) ψ₀ -
            SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (expDriftCLE B t₀) ψ₀)
        ≤ K_op * ‖(expDriftCLE B s).toContinuousLinearMap - A₀‖ := hsem
      _ < (K_op + 1) * (ε / (2 * (K_op + 1))) := by
          by_cases h0 : ‖(expDriftCLE B s).toContinuousLinearMap - A₀‖ = 0
          · rw [h0, mul_zero]; positivity
          · exact mul_lt_mul' (by linarith) (lt_min_iff.mp hs_A).2 (norm_nonneg _) (by positivity)
      _ = ε / 2 := by field_simp
  have hsplit_clm : SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (expDriftCLE B s) (w s) -
        SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (expDriftCLE B t₀) ψ₀ =
      SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (expDriftCLE B s) (w s - ψ₀) +
        (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (expDriftCLE B s) ψ₀ -
          SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (expDriftCLE B t₀) ψ₀) := by
    rw [map_sub]; abel
  calc SchwartzMap.seminorm ℝ k n
        (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (expDriftCLE B s) (w s) -
          SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (expDriftCLE B t₀) (w t₀))
      ≤ SchwartzMap.seminorm ℝ k n
          (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (expDriftCLE B s) (w s - ψ₀)) +
        SchwartzMap.seminorm ℝ k n
          (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (expDriftCLE B s) ψ₀ -
            SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (expDriftCLE B t₀) ψ₀) := by
        change SchwartzMap.seminorm ℝ k n
          (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (expDriftCLE B s) (w s) -
            SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (expDriftCLE B t₀) ψ₀) ≤ _
        rw [hsplit_clm]; exact map_add_le_add _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := add_halves ε

/-- Continuity of `t ↦ schrodingerSemigroupSchwartz Q B t φ` from `ℝ` into `𝓢(ℝ^m, ℂ)`. -/
theorem continuous_schrodingerSemigroupSchwartz {m : ℕ} (Q B : Matrix (Fin m) (Fin m) ℝ)
    (φ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) :
    Continuous (fun t : ℝ ↦ schrodingerSemigroupSchwartz Q B t φ) := by
  let Fneg : SchwartzC m →L[ℂ] SchwartzC m :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (LinearIsometryEquiv.neg ℝ (E := ESp m))
  let w : ℝ → SchwartzC m := fun t ↦
    Fneg (SchwartzMap.fourierTransformCLM ℂ
      (SchwartzMap.smulLeftCLM ℂ (schrodingerMultiplier Q B t) (𝓕 φ)))
  have hw : Continuous w :=
    Fneg.continuous.comp ((SchwartzMap.fourierTransformCLM ℂ).continuous.comp
      (continuous_smulLeftCLM_schrodingerMultiplier Q B (𝓕 φ)))
  have heq : (fun t : ℝ ↦ schrodingerSemigroupSchwartz Q B t φ) =
      fun t ↦ SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (expDriftCLE B t) (w t) :=
    funext fun t ↦ schrodingerSemigroupSchwartz_eq_comp Q B t φ
  rw [heq]
  exact continuous_compCLM_expDriftCLE B hw

/-- Schwartz-space convergence `𝒯(t) φ → φ` in `𝓢(ℝ^m, ℂ)` as `t → 0⁺` (`\label{P:erwin}`). -/
theorem tendsto_schrodingerSemigroupSchwartz_nhdsGT_zero_schwartz {m : ℕ}
    (Q B : Matrix (Fin m) (Fin m) ℝ) (φ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) :
    Tendsto (fun t : ℝ ↦ schrodingerSemigroupSchwartz Q B t φ) (𝓝[>] 0) (𝓝 φ) := by
  have hlim : Tendsto (fun t : ℝ ↦ schrodingerSemigroupSchwartz Q B t φ) (𝓝[>] 0)
      (𝓝 (schrodingerSemigroupSchwartz Q B 0 φ)) :=
    ((continuous_schrodingerSemigroupSchwartz Q B φ).tendsto 0).mono_left nhdsWithin_le_nhds
  rwa [schrodingerSemigroupSchwartz_zero] at hlim

/-- Pointwise continuity at `t = 0`: `𝒯(t) φ x → φ x` as `t → 0`. -/
theorem tendsto_schrodingerSemigroupSchwartz_nhds_zero {m : ℕ} (Q B : Matrix (Fin m) (Fin m) ℝ)
    (φ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) (x : EuclideanSpace ℝ (Fin m)) :
    Tendsto (fun t : ℝ ↦ schrodingerSemigroupSchwartz Q B t φ x) (𝓝 0) (𝓝 (φ x)) := by
  let ev : SchwartzC m →L[ℂ] ℂ := SchwartzMap.mkCLMtoNormedSpace (fun ψ ↦ ψ x)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    ⟨{(0, 0)}, 1, zero_le_one, fun ψ ↦ by
      simpa [Finset.sup_singleton] using SchwartzMap.norm_le_seminorm ℂ ψ x⟩
  exact (ev.continuous.tendsto φ).comp
    (by simpa [schrodingerSemigroupSchwartz_zero] using
      (continuous_schrodingerSemigroupSchwartz Q B φ).tendsto 0)

/-- Pointwise convergence as `t → 0⁺` (`\label{P:erwin}`). -/
theorem tendsto_schrodingerSemigroupSchwartz_nhdsGT_zero {m : ℕ} (Q B : Matrix (Fin m) (Fin m) ℝ)
    (φ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) (x : EuclideanSpace ℝ (Fin m)) :
    Tendsto (fun t : ℝ ↦ schrodingerSemigroupSchwartz Q B t φ x) (𝓝[>] 0) (𝓝 (φ x)) :=
  (tendsto_schrodingerSemigroupSchwartz_nhds_zero Q B φ x).mono_left nhdsWithin_le_nhds

/-- `L²` convergence `∫ ‖𝒯(t) φ x - φ x‖² dx → 0` as `t → 0⁺` (`\label{P:erwin}`). -/
theorem tendsto_integral_norm_sq_schrodingerSemigroupSchwartz_sub_nhdsGT_zero {m : ℕ}
    (Q B : Matrix (Fin m) (Fin m) ℝ) (φ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) :
    Tendsto (fun t : ℝ ↦
      ∫ x : EuclideanSpace ℝ (Fin m), ‖schrodingerSemigroupSchwartz Q B t φ x - φ x‖ ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
  have hplanch : ∀ t : ℝ, (∫ x : ESp m, ‖schrodingerSemigroupSchwartz Q B t φ x - φ x‖ ^ 2) =
      ∫ ξ : ESp m, ‖(𝓕 (schrodingerSemigroupSchwartz Q B t φ)) ξ - (𝓕 φ) ξ‖ ^ 2 := fun t ↦ by
    have hre := congrArg Complex.re (SchwartzMap.integral_inner_fourier_fourier
      (schrodingerSemigroupSchwartz Q B t φ - φ) (schrodingerSemigroupSchwartz Q B t φ - φ))
    have hf_sub : ∀ ξ, (𝓕 (schrodingerSemigroupSchwartz Q B t φ - φ)) ξ =
        (𝓕 (schrodingerSemigroupSchwartz Q B t φ)) ξ - (𝓕 φ) ξ := fun ξ ↦ by
      rw [← SchwartzMap.fourierTransformCLM_apply (𝕜 := ℂ),
        (SchwartzMap.fourierTransformCLM ℂ).map_sub, SchwartzMap.fourierTransformCLM_apply (𝕜 := ℂ),
        SchwartzMap.fourierTransformCLM_apply (𝕜 := ℂ), sub_apply]
    have hre_eq : ∀ g : ESp m → ℝ, (∫ x : ESp m, ((g x : ℂ) ^ 2)).re =
        ∫ x : ESp m, g x ^ 2 := fun g ↦ by
      simp_rw [← Complex.ofReal_pow]
      exact congrArg Complex.re (integral_ofReal (f := fun x ↦ g x ^ 2))
    have h1 := hre_eq (fun ξ ↦ ‖(𝓕 (schrodingerSemigroupSchwartz Q B t φ)) ξ - (𝓕 φ) ξ‖)
    have h2 := hre_eq (fun x ↦ ‖schrodingerSemigroupSchwartz Q B t φ x - φ x‖)
    simp only [sub_apply, hf_sub, inner_self_eq_norm_sq_to_K] at hre
    exact h2.symm.trans (hre.symm.trans h1)
  simp_rw [hplanch]; let S₀ : ℝ := schwartzDecayBound (m + 1) 0 (𝓕 φ)
  have hS₀ := one_add_pow_mul_norm_le_seminorm (m + 1) (𝓕 φ)
  obtain ⟨C_B, hC_B, hC_B_bound⟩ := exists_opNorm_expDriftCLE_bound Bᵀ (by norm_num : (-1 : ℝ) ≤ 1)
  let K : ℝ := 2 * (Real.exp |B.trace| * (C_B ^ (m + 1) * S₀)) ^ 2 + 2 * (C_B ^ (m + 1) * S₀) ^ 2
  let w_ξ : ESp m → ℝ := fun ξ ↦ (1 + ‖ξ‖) ^ (-((m + 1 : ℕ) : ℝ))
  have hlim : Tendsto (fun t : ℝ ↦ ∫ ξ : ESp m,
        ‖(𝓕 (schrodingerSemigroupSchwartz Q B t φ)) ξ - (𝓕 φ) ξ‖ ^ 2)
      (𝓝 0) (𝓝 (∫ _ : ESp m, (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_
      (integrable_rpow_neg_dim_add_one K) ?_
    · filter_upwards with t
      exact ((𝓕 (schrodingerSemigroupSchwartz Q B t φ)).continuous.sub
        (𝓕 φ).continuous).norm.pow 2 |>.aestronglyMeasurable
    · filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with t ht
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt] at ht
      have ht_mem : t ∈ Set.Icc (-1 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
      filter_upwards with ξ
      rw [Real.norm_of_nonneg (sq_nonneg _), fourier_schrodingerSemigroupSchwartz]
      let η : ESp m := WithLp.toLp 2 ((NormedSpace.exp ((-t) • Bᵀ)).mulVec ξ.ofLp)
      let E_t : ℂ := schrodingerMultiplier Q B t η
      have hξ_eq : ξ = expDriftCLE Bᵀ t η := by
        have hη_symm : η = (expDriftCLE Bᵀ t).symm ξ := by simp [η, expDriftCLE_symm_apply]
        rw [hη_symm]; exact ((expDriftCLE Bᵀ t).apply_symm_apply ξ).symm
      have hξ_norm : ‖ξ‖ ≤ C_B * ‖η‖ :=
        (congrArg norm hξ_eq).trans_le (((expDriftCLE Bᵀ t).toContinuousLinearMap.le_opNorm η).trans
          (mul_le_mul_of_nonneg_right (hC_B_bound t ht_mem) (norm_nonneg _)))
      have hdecay : ∀ u : ESp m, 1 + ‖ξ‖ ≤ C_B * (1 + ‖u‖) →
          ‖(𝓕 φ) u‖ ≤ C_B ^ (m + 1) * S₀ * w_ξ ξ := fun u hu ↦ by
        have hpos1 : 0 < 1 + ‖ξ‖ := by positivity
        dsimp only [w_ξ]; rw [Real.rpow_neg hpos1.le, Real.rpow_natCast, ← div_eq_mul_inv,
          le_div_iff₀ (by positivity)]
        calc ‖(𝓕 φ) u‖ * (1 + ‖ξ‖) ^ (m + 1) ≤ ‖(𝓕 φ) u‖ * (C_B * (1 + ‖u‖)) ^ (m + 1) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hpos1.le hu _) (norm_nonneg _)
          _ = C_B ^ (m + 1) * ((1 + ‖u‖) ^ (m + 1) * ‖(𝓕 φ) u‖) := by rw [mul_pow]; ring
          _ ≤ C_B ^ (m + 1) * S₀ := mul_le_mul_of_nonneg_left (hS₀ u) (pow_nonneg (by positivity) _)
      have hsq_rpow : (w_ξ ξ) ^ 2 ≤ w_ξ ξ := by
        dsimp only [w_ξ]; rw [sq]; refine mul_le_of_le_one_left (by positivity)
          (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg ξ]) ?_)
        have hm : (0 : ℝ) ≤ (m + 1 : ℕ) := Nat.cast_nonneg _; linarith
      have hexp_le : Real.exp (-t * B.trace) ≤ Real.exp |B.trace| := Real.exp_le_exp.mpr <|
        (le_abs_self _).trans ((abs_mul _ _).trans_le (by
          rw [abs_neg]
          exact (mul_le_mul_of_nonneg_right (abs_lt.mpr ht).le (abs_nonneg _)).trans_eq
            (one_mul _)))
      have hterm1 : ‖((Real.exp (-t * B.trace) : ℝ) : ℂ) * (𝓕 ⇑φ) η * E_t‖ ≤
          Real.exp |B.trace| * (C_B ^ (m + 1) * S₀ * w_ξ ξ) := by
        rw [norm_mul, norm_mul, norm_schrodingerMultiplier, mul_one, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← SchwartzMap.fourier_coe]
        exact mul_le_mul hexp_le (hdecay η (by nlinarith)) (norm_nonneg _) (Real.exp_pos _).le
      have hterm2 := hdecay ξ (by nlinarith [norm_nonneg ξ])
      have hsub_sq : ∀ a b : ℂ, ‖a - b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := fun a b ↦
        (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le a b) 2).trans
          (by nlinarith [sq_nonneg (‖a‖ - ‖b‖)])
      have hE_eq : Complex.exp (-4 * Real.pi ^ 2 * Complex.I *
          ((star η.ofLp ⬝ᵥ (covMatrix Q B t).mulVec η.ofLp : ℝ) : ℂ)) = E_t :=
        (schrodingerMultiplier_apply Q B t η).symm
      rw [hE_eq]
      calc ‖((Real.exp (-t * B.trace) : ℝ) : ℂ) * (𝓕 ⇑φ) η * E_t - (𝓕 φ) ξ‖ ^ 2
          ≤ 2 * ‖((Real.exp (-t * B.trace) : ℝ) : ℂ) * (𝓕 ⇑φ) η * E_t‖ ^ 2 +
            2 * ‖(𝓕 φ) ξ‖ ^ 2 := hsub_sq _ _
        _ ≤ 2 * (Real.exp |B.trace| * (C_B ^ (m + 1) * S₀ * w_ξ ξ)) ^ 2 +
            2 * (C_B ^ (m + 1) * S₀ * w_ξ ξ) ^ 2 := by gcongr
        _ = K * (w_ξ ξ) ^ 2 := by dsimp only [K]; ring
        _ ≤ K * w_ξ ξ := mul_le_mul_of_nonneg_left hsq_rpow (by positivity)
    · filter_upwards with ξ
      have hcont_t : Continuous (fun t : ℝ ↦
          ‖(𝓕 (schrodingerSemigroupSchwartz Q B t φ)) ξ - (𝓕 φ) ξ‖ ^ 2) := by
        simp_rw [fourier_schrodingerSemigroupSchwartz]
        have hdrift : Continuous (fun t : ℝ ↦
            WithLp.toLp 2 ((NormedSpace.exp ((-t) • Bᵀ)).mulVec ξ.ofLp)) :=
          (continuous_iff_continuousAt.mpr fun s ↦
            (hasDerivAt_expDriftCLE Bᵀ s ξ).continuousAt).comp continuous_neg
        have hF := (𝓕 φ).continuous.comp hdrift
        have hij : ∀ i j : Fin m, Continuous (fun t : ℝ ↦ covMatrix Q B t i j) := fun i j ↦
          (continuous_apply j).comp ((continuous_apply i).comp (continuous_covMatrix Q B))
        have hik : ∀ i k : Fin m, Continuous (fun t : ℝ ↦ NormedSpace.exp ((-t) • Bᵀ) i k) :=
          fun i k ↦ ((continuous_apply k).comp
            ((continuous_apply i).comp (continuous_exp_smul Bᵀ))).comp continuous_neg
        have hquad : Continuous (fun t : ℝ ↦ star ((NormedSpace.exp ((-t) • Bᵀ)).mulVec ξ.ofLp) ⬝ᵥ
              (covMatrix Q B t).mulVec ((NormedSpace.exp ((-t) • Bᵀ)).mulVec ξ.ofLp)) := by
          simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
          exact continuous_finset_sum_mem _ fun i _ ↦ continuous_finset_sum_mem _ fun k _ ↦
            continuous_finset_sum_mem _ fun j _ ↦ continuous_finset_sum_mem _ fun x _ ↦
              ((hik i x).mul continuous_const).mul ((hij i k).mul ((hik k j).mul continuous_const))
        have hexp_tr : Continuous (fun t : ℝ ↦ ((Real.exp (-t * B.trace) : ℝ) : ℂ)) :=
          Complex.continuous_ofReal.comp
            (Real.continuous_exp.comp (continuous_neg.mul continuous_const))
        have hmult_c : Continuous (fun t : ℝ ↦ Complex.exp (-4 * Real.pi ^ 2 * Complex.I *
              ((star ((NormedSpace.exp ((-t) • Bᵀ)).mulVec ξ.ofLp) ⬝ᵥ
                (covMatrix Q B t).mulVec
                  ((NormedSpace.exp ((-t) • Bᵀ)).mulVec ξ.ofLp) : ℝ) : ℂ))) :=
          Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp hquad))
        exact (((hexp_tr.mul hF).mul hmult_c).sub continuous_const).norm.pow 2
      simpa [schrodingerSemigroupSchwartz_zero] using hcont_t.tendsto 0
  simp at hlim; exact hlim.mono_left nhdsWithin_le_nhds

end ContinuityInSchwartz

end Papers.arxiv_2406_04441
