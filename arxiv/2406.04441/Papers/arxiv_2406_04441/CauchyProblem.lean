module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicola Garofalo, Alessandra Lunardi,
   "Schrödinger semigroups and the Hörmander hypoellipticity condition", arXiv:2406.04441v1,
   https://arxiv.org/abs/2406.04441. Copyright © 2024 Nicola Garofalo, Alessandra Lunardi,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2406_04441.SchwartzContinuity
public import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import Papers.arxiv_2406_04441.ModelExamples
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Fourier.Inversion

/-!
# The Schwartz-Space Cauchy Problem for Degenerate Schrödinger Equations

This module formalizes Proposition 2.4 (`\label{P:erwin}`) of Section 2 (`\label{S:erwin}`) of
Nicola Garofalo and Alessandra Lunardi, *"Schrödinger semigroups and the Hörmander hypoellipticity
condition"*, `arXiv:2406.04441v1` (2024), built on `SchwartzContinuity` and `SchwartzSemigroup`,
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* **Time derivative (`\eqref{dt}`)**: `hasDerivAt_schrodingerSemigroupSchwartz` and
  `hasDerivAt_schrodingerSemigroup`.
* **Uniqueness and unified Cauchy problem (`\label{P:erwin}`)**:
  `schrodingerSemigroup_unique_schwartz` (assuming `ContinuousOn f (Set.Ici 0)`),
  `schrodingerSemigroup_cauchyProblem`, and the Ornstein–Uhlenbeck joint non-vacuity witness
  `schrodingerSemigroup_cauchyProblem_nonvacuous_witness`.
-/

public section

namespace Papers.arxiv_2406_04441

open MeasureTheory Filter Topology
open scoped FourierTransform InnerProductSpace Matrix Matrix.Norms.Operator SchwartzMap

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

private noncomputable def quadFormRLM {m : ℕ} (η : ESp m) : MatR m →L[ℝ] ℝ :=
  mkRLM (fun M ↦ star η.ofLp ⬝ᵥ M.mulVec η.ofLp)
    (fun _ _ ↦ by simp [Matrix.add_mulVec, dotProduct_add])
    (fun _ _ ↦ by simp [Matrix.smul_mulVec, dotProduct_smul])

private noncomputable def mulVecCLM {m : ℕ} (M : MatR m) : ESp m →L[ℝ] ESp m :=
  mkRLM (fun v ↦ WithLp.toLp 2 (M.mulVec v.ofLp))
    (fun _ _ ↦ by ext i; simp [Matrix.mulVec_add])
    (fun _ _ ↦ by ext i; simp [Matrix.mulVec_smul])

private theorem continuous_exp_smul {m : ℕ} (B : MatR m) :
    Continuous (fun s : ℝ ↦ NormedSpace.exp (s • B)) :=
  continuous_iff_continuousAt.mpr fun t ↦
    ((((Commute.refl B).smul_left t).exp_left).eq ▸ hasDerivAt_exp_smul_const B t).continuousAt

private theorem exp_smul_comm_mulVec {m : ℕ} (B : MatR m) (t : ℝ) (v : Fin m → ℝ) :
    (NormedSpace.exp (t • B)).mulVec (B.mulVec v) =
      B.mulVec ((NormedSpace.exp (t • B)).mulVec v) := by
  rw [Matrix.mulVec_mulVec, (((Commute.refl B).smul_left t).exp_left).eq, ← Matrix.mulVec_mulVec]

private theorem exp_smul_transpose {m : ℕ} (B : MatR m) (s : ℝ) :
    (NormedSpace.exp (s • B))ᵀ = NormedSpace.exp (s • Bᵀ) :=
  (Matrix.exp_transpose (s • B)).symm.trans (congrArg NormedSpace.exp (Matrix.transpose_smul s B))

private theorem continuous_covMatrix {m : ℕ} (Q B : MatR m) : Continuous (covMatrix Q B) :=
  continuous_iff_continuousAt.mpr fun t ↦
    (hasDerivAt_covMatrix Q B t).differentiableAt.continuousAt

private theorem expDriftCLE_symm_eq {m : ℕ} (B : MatR m) (s : ℝ) :
    (expDriftCLE B s).symm = expDriftCLE B (-s) := by
  ext x i; simp [expDriftCLE_symm_apply, expDriftCLE_apply]

private noncomputable def schwartzDecayBound {m : ℕ} (k n : ℕ) (ψ : SchwartzC m) : ℝ :=
  2 ^ k * (SchwartzMap.seminorm ℝ 0 n ψ + SchwartzMap.seminorm ℝ k n ψ)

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

private theorem integrable_finset_sum_mem {m : ℕ} {ι : Type*} (s : Finset ι) {f : ι → ESp m → ℂ}
    (hf : ∀ i ∈ s, Integrable (f i) volume) :
    Integrable (fun η : ESp m ↦ ∑ i ∈ s, f i η) volume := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    simp only [Finset.sum_cons]
    exact (hf a (Finset.mem_cons_self _ _)).add (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private theorem integral_finset_sum_mem {m : ℕ} {ι : Type*} (s : Finset ι) {f : ι → ESp m → ℂ}
    (hf : ∀ i ∈ s, Integrable (f i) volume) :
    (∫ η : ESp m, ∑ i ∈ s, f i η) = ∑ i ∈ s, ∫ η : ESp m, f i η := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    simp only [Finset.sum_cons]
    rw [integral_add (hf a (Finset.mem_cons_self _ _))
      (integrable_finset_sum_mem s fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)]

end Helpers

section TimeDerivativeAndUniqueness

private theorem le_mul_rpow_neg_dim_add_one {m : ℕ} {x : ESp m} {y M : ℝ}
    (hy : y * (1 + ‖x‖) ^ (m + 1) ≤ M) : y ≤ M * (1 + ‖x‖) ^ (-((m + 1 : ℕ) : ℝ)) := by
  have hpos1 : 0 < 1 + ‖x‖ := by positivity
  rw [Real.rpow_neg hpos1.le, Real.rpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  exact hy

private theorem opNorm_mulVec_expDriftCLE_le {m : ℕ} (M M' : MatR m) {s C : ℝ}
    (hC : ‖(expDriftCLE M' s).toContinuousLinearMap‖ ≤ C) (w : ESp m) :
    ‖mulVecCLM M (expDriftCLE M' s w)‖ ≤ ‖mulVecCLM M‖ * (C * ‖w‖) :=
  ((mulVecCLM M).le_opNorm _).trans (mul_le_mul_of_nonneg_left
    (((expDriftCLE M' s).toContinuousLinearMap.le_opNorm w).trans
      (mul_le_mul_of_nonneg_right hC (norm_nonneg _))) (norm_nonneg _))

private theorem hasDerivAt_cexp_two_pi_I_inner_drift {m : ℕ} (c : ℝ) (B : MatR m)
    (u w : ESp m) (s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ Complex.exp (((c * ⟪u, expDriftCLE B r w⟫_ℝ : ℝ) : ℂ) * Complex.I))
      (Complex.exp (((c * ⟪u, expDriftCLE B s w⟫_ℝ : ℝ) : ℂ) * Complex.I) * ((c : ℂ) * Complex.I *
          (⟪u, WithLp.toLp 2 (B.mulVec (expDriftCLE B s w).ofLp)⟫_ℝ : ℂ))) s := by
  have hd_in : HasDerivAt (fun r : ℝ ↦ ⟪u, expDriftCLE B r w⟫_ℝ)
      ⟪u, WithLp.toLp 2 (B.mulVec (expDriftCLE B s w).ofLp)⟫_ℝ s := by
    simpa [Function.comp_def] using
      (innerSL ℝ u).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_expDriftCLE B s w)
  refine ((((hd_in.const_mul c).ofReal_comp).mul_const Complex.I).cexp).congr_deriv ?_
  push_cast; ring

private theorem norm_real_I_mul_inner_le {m : ℕ} (d : ℝ) (η u : ESp m) :
    ‖(d : ℂ) * Complex.I * (⟪η, u⟫_ℝ : ℂ)‖ ≤ |d| * ‖η‖ * ‖u‖ := by
  have heq : (d : ℂ) * Complex.I * (⟪η, u⟫_ℝ : ℂ) = ((d * ⟪η, u⟫_ℝ : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [heq, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul]
  have hin := abs_real_inner_le_norm η u; nlinarith [abs_nonneg d]

private theorem norm_two_pi_I_mul_inner_le {m : ℕ} (η u : ESp m) :
    ‖2 * (Real.pi : ℂ) * Complex.I * (⟪η, u⟫_ℝ : ℂ)‖ ≤ 2 * Real.pi * ‖η‖ * ‖u‖ := by
  have h := norm_real_I_mul_inner_le (2 * Real.pi) η u
  rw [abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at h
  simpa [Complex.ofReal_mul, Complex.ofReal_ofNat] using h

private theorem integrable_cexp_inner_mul_cont {m : ℕ} (c : ℝ) (z : ESp m) {p : ESp m → ℂ}
    (hp : Continuous p) {g : ESp m → ℂ} (hg0 : Integrable g volume) {b : ESp m → ℝ}
    (hb : Integrable b volume) (hbound : ∀ η, ‖p η‖ * ‖g η‖ ≤ b η) :
    Integrable (fun η : ESp m ↦
      Complex.exp (((c * ⟪η, z⟫_ℝ : ℝ) : ℂ) * Complex.I) * (p η * g η)) volume := by
  refine hb.mono' (((by fun_prop : Continuous fun η : ESp m ↦
    Complex.exp (((c * ⟪η, z⟫_ℝ : ℝ) : ℂ) * Complex.I) * p η).aestronglyMeasurable.mul
    hg0.aestronglyMeasurable).congr (.of_forall fun η ↦ by simp only [Pi.mul_apply, mul_assoc]))
    (.of_forall fun η ↦ ?_)
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul]; exact hbound η

private theorem integrable_cexp_inner_mul {m : ℕ} (c : ℝ) (z : ESp m) {g : ESp m → ℂ}
    (hg : Integrable g volume) : Integrable (fun η : ESp m ↦
      Complex.exp (((c * ⟪η, z⟫_ℝ : ℝ) : ℂ) * Complex.I) * g η) volume := by
  simpa only [one_mul] using integrable_cexp_inner_mul_cont c z (p := fun _ ↦ 1) continuous_const
    hg hg.norm fun η ↦ by simp

private theorem integrable_cexp_inner_mul_inner_mul {m : ℕ} (c d : ℝ) (z u : ESp m)
    {g : ESp m → ℂ} (hg0 : Integrable g volume)
    (hg1 : Integrable (fun η : ESp m ↦ ‖η‖ * ‖g η‖) volume) :
    Integrable (fun η : ESp m ↦ Complex.exp (((c * ⟪η, z⟫_ℝ : ℝ) : ℂ) * Complex.I) *
      ((d : ℂ) * Complex.I * (⟪η, u⟫_ℝ : ℂ) * g η)) volume :=
  integrable_cexp_inner_mul_cont c z (by fun_prop) hg0 (hg1.const_mul (|d| * ‖u‖)) fun η ↦ by
    have h1 := mul_le_mul_of_nonneg_right (norm_real_I_mul_inner_le d η u) (norm_nonneg (g η))
    linarith [show |d| * ‖η‖ * ‖u‖ * ‖g η‖ = |d| * ‖u‖ * (‖η‖ * ‖g η‖) by ring]

private theorem integrable_cexp_inner_mul_inner2_mul {m : ℕ} (c d : ℝ) (z u v : ESp m)
    {g : ESp m → ℂ} (hg0 : Integrable g volume)
    (hg2 : Integrable (fun η : ESp m ↦ ‖η‖ ^ 2 * ‖g η‖) volume) :
    Integrable (fun η : ESp m ↦ Complex.exp (((c * ⟪η, z⟫_ℝ : ℝ) : ℂ) * Complex.I) *
      ((d : ℂ) * Complex.I * (⟪η, u⟫_ℝ : ℂ) *
        ((d : ℂ) * Complex.I * (⟪η, v⟫_ℝ : ℂ) * g η))) volume := by
  simpa only [mul_assoc] using integrable_cexp_inner_mul_cont c z
    (p := fun η ↦
      (d : ℂ) * Complex.I * (⟪η, u⟫_ℝ : ℂ) * ((d : ℂ) * Complex.I * (⟪η, v⟫_ℝ : ℂ)))
    (by fun_prop) hg0 (hg2.const_mul (d ^ 2 * (‖u‖ * ‖v‖))) fun η ↦ by
      rw [norm_mul]; have h1 := mul_le_mul (norm_real_I_mul_inner_le d η u)
        (mul_le_mul_of_nonneg_right (norm_real_I_mul_inner_le d η v) (norm_nonneg (g η)))
        (by positivity) (by positivity)
      rw [← sq_abs d]; linarith [show |d| * ‖η‖ * ‖u‖ * (|d| * ‖η‖ * ‖v‖ * ‖g η‖) =
        |d| ^ 2 * (‖u‖ * ‖v‖) * (‖η‖ ^ 2 * ‖g η‖) by ring]

private theorem fderiv_fourierInv_integral {m : ℕ} {g : ESp m → ℂ} (hg0 : Integrable g volume)
    (hg1 : Integrable (fun η : ESp m ↦ ‖η‖ * ‖g η‖) volume) (y v : ESp m) :
    fderiv ℝ (fun z : ESp m ↦ ∫ η : ESp m,
        Complex.exp (((2 * Real.pi * ⟪η, z⟫_ℝ : ℝ) : ℂ) * Complex.I) * g η) y v =
      ∫ η : ESp m, Complex.exp (((2 * Real.pi * ⟪η, y⟫_ℝ : ℝ) : ℂ) * Complex.I) *
          (2 * Real.pi * Complex.I * (⟪η, v⟫_ℝ : ℂ) * g η) := by
  let F : ESp m → ESp m → ℂ := fun z η ↦
    Complex.exp (((2 * Real.pi * ⟪η, z⟫_ℝ : ℝ) : ℂ) * Complex.I) * g η
  let L : ESp m → ESp m →L[ℝ] ℂ := fun η ↦
    (2 * Real.pi * Complex.I) • (Complex.ofRealCLM ∘L innerSL ℝ η)
  let F' : ESp m → ESp m → ESp m →L[ℝ] ℂ := fun z η ↦ (F z η) • L η
  have hdiff : ∀ (η z : ESp m), HasFDerivAt (fun w ↦ F w η) (F' z η) z := fun η z ↦ by
    have hc : HasFDerivAt (fun w ↦ ((2 * Real.pi * ⟪η, w⟫_ℝ : ℝ) : ℂ) * Complex.I) (L η) z := by
      refine ((Complex.ofRealCLM.hasFDerivAt.comp z
        ((innerSL ℝ η).hasFDerivAt.const_mul (2 * Real.pi))).mul_const Complex.I).congr_fderiv ?_
      ext u; simp [L, smul_eq_mul]; ring
    refine ((hc.cexp).mul_const (g η)).congr_fderiv ?_; ext u; simp [F, F', L, smul_eq_mul]; ring
  have hbound : ∀ (η z : ESp m), ‖F' z η‖ ≤ 2 * Real.pi * (‖η‖ * ‖g η‖) := fun η z ↦ by
    have hFz : ‖F z η‖ = ‖g η‖ := by
      dsimp only [F]; rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    have hL : ‖L η‖ ≤ 2 * Real.pi * ‖η‖ := ContinuousLinearMap.opNorm_le_bound _ (by positivity)
      fun u ↦ by simpa [L, smul_eq_mul] using norm_two_pi_I_mul_inner_le η u
    rw [norm_smul, hFz]; linarith [mul_le_mul_of_nonneg_left hL (norm_nonneg (g η)),
      show ‖g η‖ * (2 * Real.pi * ‖η‖) = 2 * Real.pi * (‖η‖ * ‖g η‖) by ring]
  have hF_int : ∀ z : ESp m, Integrable (F z) volume :=
    fun z ↦ integrable_cexp_inner_mul (2 * Real.pi) z hg0
  have hF'_meas : AEStronglyMeasurable (F' y) volume := by
    let Ψ : ESp m →L[ℝ] (ESp m →L[ℝ] ℂ) := mkRLM L
      (fun _ _ ↦ by ext u; simp [L]) (fun _ _ ↦ by ext u; simp [L]; ring)
    have hΨ_eq : (⇑Ψ : ESp m → ESp m →L[ℝ] ℂ) = L := funext fun η ↦ by simp [Ψ, mkRLM_apply]
    exact (hF_int y).aestronglyMeasurable.smul (hΨ_eq ▸ Ψ.continuous.aestronglyMeasurable)
  have hfderiv := hasFDerivAt_integral_of_dominated_of_fderiv_le Filter.univ_mem
    (.of_forall fun z ↦ (hF_int z).aestronglyMeasurable) (hF_int y) hF'_meas
    (.of_forall fun η z _ ↦ hbound η z) (hg1.const_mul (2 * Real.pi))
    (.of_forall fun η z _ ↦ hdiff η z)
  have hint_F' : Integrable (F' y) volume :=
    (hg1.const_mul (2 * Real.pi)).mono' hF'_meas (.of_forall fun η ↦ hbound η y)
  rw [congrArg (fun M : ESp m →L[ℝ] ℂ ↦ M v) hfderiv.fderiv,
    ContinuousLinearMap.integral_apply hint_F' v]
  refine integral_congr_ae (.of_forall fun η ↦ ?_)
  dsimp only [F', F, L]; simp [smul_eq_mul]; ring

private theorem fderiv_comp_expDriftCLE {m : ℕ} (B : MatR m) (t : ℝ) {f w : ESp m → ℂ}
    (hf_diff : Differentiable ℝ f) (hfw : f = w ∘ expDriftCLE B t) (y v : ESp m) :
    fderiv ℝ f y v = fderiv ℝ w (expDriftCLE B t y) (expDriftCLE B t v) := by
  have hw_diff : DifferentiableAt ℝ w (expDriftCLE B t y) := by
    have heq : w = f ∘ (expDriftCLE B t).symm := by
      ext z; rw [hfw]; dsimp only [Function.comp_apply]; rw [ContinuousLinearEquiv.apply_symm_apply]
    rw [heq]; exact (hf_diff _).comp _ (expDriftCLE B t).symm.differentiableAt
  rw [hfw, fderiv_comp y hw_diff (expDriftCLE B t).differentiableAt,
    ContinuousLinearMap.comp_apply, (expDriftCLE B t).fderiv, ContinuousLinearEquiv.coe_coe]

private theorem hasDerivAt_quadForm_covMatrix {m : ℕ} (Q B : MatR m) (η : ESp m) (s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ star η.ofLp ⬝ᵥ (covMatrix Q B r).mulVec η.ofLp)
      (star (expDriftCLE Bᵀ s η).ofLp ⬝ᵥ Q.mulVec (expDriftCLE Bᵀ s η).ofLp) s := by
  have h1 : HasDerivAt ((quadFormRLM η) ∘ covMatrix Q B)
      ((quadFormRLM η) (NormedSpace.exp (s • B) * Q * NormedSpace.exp (s • Bᵀ))) s :=
    HasFDerivAt.comp_hasDerivAt s (quadFormRLM η).hasFDerivAt (hasDerivAt_covMatrix Q B s)
  refine h1.congr_deriv ?_
  simp only [quadFormRLM, mkRLM_apply, expDriftCLE_apply, star_trivial, ← Matrix.mulVec_mulVec]
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, exp_smul_transpose]

private theorem sum_quad_two_pi_I {m : ℕ} (Q : MatR m) (w : Fin m → ℝ) :
    (∑ i : Fin m, ∑ j : Fin m, (Q i j : ℂ) *
      (2 * Real.pi * Complex.I * (w i : ℂ) * (2 * Real.pi * Complex.I * (w j : ℂ)))) =
    -4 * Real.pi ^ 2 * ((w ⬝ᵥ Q.mulVec w : ℝ) : ℂ) := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Complex.ofReal_sum, Complex.ofReal_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  calc (Q i j : ℂ) * (2 * Real.pi * Complex.I * (w i : ℂ) * (2 * Real.pi * Complex.I * (w j : ℂ)))
      = 4 * Real.pi ^ 2 * Complex.I ^ 2 * ((w i : ℂ) * ((Q i j : ℂ) * (w j : ℂ))) := by ring
    _ = -4 * Real.pi ^ 2 * ((w i : ℂ) * ((Q i j : ℂ) * (w j : ℂ))) := by rw [Complex.I_sq]; ring

/-- Time derivative equation `\eqref{dt}` for `schrodingerSemigroupSchwartz` at any `t : ℝ`. -/
theorem hasDerivAt_schrodingerSemigroupSchwartz {m : ℕ} (Q B : Matrix (Fin m) (Fin m) ℝ)
    (t : ℝ) (φ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) (x : EuclideanSpace ℝ (Fin m)) :
    HasDerivAt (fun s : ℝ ↦ schrodingerSemigroupSchwartz Q B s φ x)
      (schrodingerDriftOp Q B ⇑(schrodingerSemigroupSchwartz Q B t φ) x) t := by
  simp_rw [schrodingerSemigroupSchwartz_eq_integral]
  let F : ℝ → ESp m → ℂ := fun s η ↦
    Complex.exp (((2 * Real.pi * ⟪η, expDriftCLE B s x⟫_ℝ : ℝ) : ℂ) * Complex.I) *
      schrodingerMultiplier Q B s η * (𝓕 φ) η
  let phaseDeriv : ℝ → ESp m → ℂ := fun s η ↦
    2 * Real.pi * Complex.I * (⟪η, WithLp.toLp 2 (B.mulVec (expDriftCLE B s x).ofLp)⟫_ℝ : ℂ) -
    4 * Real.pi ^ 2 * Complex.I *
      ((star (expDriftCLE Bᵀ s η).ofLp ⬝ᵥ Q.mulVec (expDriftCLE Bᵀ s η).ofLp : ℝ) : ℂ)
  let F' : ℝ → ESp m → ℂ := fun s η ↦ phaseDeriv s η * F s η
  have hdiff : ∀ (η : ESp m) (s : ℝ), HasDerivAt (fun r : ℝ ↦ F r η) (F' s η) s := fun η s ↦ by
    have hmult_eq : (fun r : ℝ ↦ Complex.exp (-4 * Real.pi ^ 2 * Complex.I *
        ((star η.ofLp ⬝ᵥ (covMatrix Q B r).mulVec η.ofLp : ℝ) : ℂ))) =
        fun r ↦ schrodingerMultiplier Q B r η :=
      funext fun r ↦ (schrodingerMultiplier_apply Q B r η).symm
    have hmult_deriv := (((hasDerivAt_quadForm_covMatrix Q B η s).ofReal_comp).const_mul
      (-4 * Real.pi ^ 2 * Complex.I)).cexp
    rw [hmult_eq] at hmult_deriv
    refine (((hasDerivAt_cexp_two_pi_I_inner_drift (2 * Real.pi) B η x s).mul
      hmult_deriv).mul_const ((𝓕 φ) η)).congr_deriv ?_
    dsimp only [F', F, phaseDeriv]
    rw [← schrodingerMultiplier_apply Q B s η]
    push_cast; ring
  obtain ⟨M₂, _, hM₂_bound⟩ := exists_opNorm_expDriftCLE_bound B (by linarith : t - 1 ≤ t + 1)
  obtain ⟨M₃, _, hM₃_bound⟩ := exists_opNorm_expDriftCLE_bound Bᵀ (by linarith : t - 1 ≤ t + 1)
  let M₁ : ℝ := ‖mulVecCLM B‖ * (M₂ * ‖x‖)
  let C_bound : ℝ := 2 * Real.pi * M₁ + 4 * Real.pi ^ 2 * (M₃ * (‖mulVecCLM Q‖ * M₃))
  let bound : ESp m → ℝ := fun η ↦ C_bound * (‖η‖ * ‖(𝓕 φ) η‖ + ‖η‖ ^ 2 * ‖(𝓕 φ) η‖)
  have hbound_int : Integrable bound volume :=
    ((((𝓕 φ).integrable_pow_mul volume 1).add ((𝓕 φ).integrable_pow_mul volume 2)).congr
      (.of_forall fun η ↦ by simp only [Pi.add_apply, pow_one])).const_mul C_bound
  have hbound : ∀ (η : ESp m) (s : ℝ), s ∈ Metric.ball t 1 → ‖F' s η‖ ≤ bound η := by
    intro η s hs; rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
    have hs_mem : s ∈ Set.Icc (t - 1) (t + 1) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hFs : ‖F s η‖ = ‖(𝓕 φ) η‖ := by
      dsimp only [F]; rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I,
        norm_schrodingerMultiplier, one_mul, one_mul]
    have hterm1 : ‖2 * Real.pi * Complex.I *
        (⟪η, WithLp.toLp 2 (B.mulVec (expDriftCLE B s x).ofLp)⟫_ℝ : ℂ)‖ ≤
        2 * Real.pi * M₁ * ‖η‖ := by
      have hmv : WithLp.toLp 2 (B.mulVec (expDriftCLE B s x).ofLp) =
          mulVecCLM B (expDriftCLE B s x) := rfl
      rw [hmv]; have h1 := (norm_two_pi_I_mul_inner_le η _).trans
        (mul_le_mul_of_nonneg_left (opNorm_mulVec_expDriftCLE_le B B (hM₂_bound s hs_mem) x)
          (by positivity)); dsimp only [M₁]; linarith
    have hterm2 : ‖4 * Real.pi ^ 2 * Complex.I *
        ((star (expDriftCLE Bᵀ s η).ofLp ⬝ᵥ Q.mulVec (expDriftCLE Bᵀ s η).ofLp : ℝ) : ℂ)‖ ≤
        4 * Real.pi ^ 2 * (M₃ * (‖mulVecCLM Q‖ * M₃)) * ‖η‖ ^ 2 := by
      have hquad_eq : star (expDriftCLE Bᵀ s η).ofLp ⬝ᵥ Q.mulVec (expDriftCLE Bᵀ s η).ofLp =
          ⟪expDriftCLE Bᵀ s η, mulVecCLM Q (expDriftCLE Bᵀ s η)⟫_ℝ := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; rfl
      rw [hquad_eq]; have h1 : ‖expDriftCLE Bᵀ s η‖ ≤ M₃ * ‖η‖ :=
        ((expDriftCLE Bᵀ s).toContinuousLinearMap.le_opNorm η).trans
          (mul_le_mul_of_nonneg_right (hM₃_bound s hs_mem) (norm_nonneg _))
      have h4 := norm_real_I_mul_inner_le (4 * Real.pi ^ 2)
        (expDriftCLE Bᵀ s η) (mulVecCLM Q (expDriftCLE Bᵀ s η))
      simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat] at h4
      rw [abs_of_pos (by positivity : (0 : ℝ) < 4 * Real.pi ^ 2)] at h4
      have h5 := h4.trans (mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity))
        (opNorm_mulVec_expDriftCLE_le Q Bᵀ (hM₃_bound s hs_mem) η) (norm_nonneg _) (by positivity))
      linarith [show 4 * Real.pi ^ 2 * (M₃ * ‖η‖) * (‖mulVecCLM Q‖ * (M₃ * ‖η‖)) =
        4 * Real.pi ^ 2 * (M₃ * (‖mulVecCLM Q‖ * M₃)) * ‖η‖ ^ 2 by ring]
    dsimp only [F', phaseDeriv, bound, C_bound]; rw [norm_mul, hFs]
    have hp : ‖2 * (Real.pi : ℂ) * Complex.I *
          (⟪η, WithLp.toLp 2 (B.mulVec (expDriftCLE B s x).ofLp)⟫_ℝ : ℂ) -
        4 * (Real.pi : ℂ) ^ 2 * Complex.I *
          ((star (expDriftCLE Bᵀ s η).ofLp ⬝ᵥ Q.mulVec (expDriftCLE Bᵀ s η).ofLp : ℝ) : ℂ)‖ ≤
        C_bound * (‖η‖ + ‖η‖ ^ 2) := by
      have hsub := (norm_sub_le _ _).trans (add_le_add hterm1 hterm2)
      have hnn1 : 0 ≤ 2 * Real.pi * M₁ := by positivity
      have hnn2 : 0 ≤ 4 * Real.pi ^ 2 * (M₃ * (‖mulVecCLM Q‖ * M₃)) := by positivity
      dsimp only [C_bound]; nlinarith [norm_nonneg η, sq_nonneg ‖η‖]
    calc _ ≤ C_bound * (‖η‖ + ‖η‖ ^ 2) * ‖(𝓕 φ) η‖ := mul_le_mul_of_nonneg_right hp (norm_nonneg _)
      _ = C_bound * (‖η‖ * ‖(𝓕 φ) η‖ + ‖η‖ ^ 2 * ‖(𝓕 φ) η‖) := by ring
  have hF_meas : ∀ s : ℝ, AEStronglyMeasurable (F s) volume := fun s ↦
    ((by fun_prop : Continuous fun η : ESp m ↦ Complex.exp (((2 * Real.pi *
      ⟪η, expDriftCLE B s x⟫_ℝ : ℝ) : ℂ) * Complex.I)).mul
      (hasTemperateGrowth_schrodingerMultiplier Q B s).1.continuous).aestronglyMeasurable.mul
      (𝓕 φ).integrable.aestronglyMeasurable
  have hF_int : Integrable (F t) volume := (𝓕 φ).integrable.norm.mono' (hF_meas t)
    (.of_forall fun η ↦ by dsimp only [F]; rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I,
      norm_schrodingerMultiplier, one_mul, one_mul])
  have hF'_meas : AEStronglyMeasurable (F' t) volume := by
    have hcont_p : Continuous (phaseDeriv t) := by
      dsimp only [phaseDeriv]; have h1 : Continuous (fun η : ESp m ↦
          ⟪η, WithLp.toLp 2 (B.mulVec (expDriftCLE B t x).ofLp)⟫_ℝ) :=
        continuous_id.inner continuous_const
      have h2 : Continuous (fun η : ESp m ↦
            star (expDriftCLE Bᵀ t η).ofLp ⬝ᵥ Q.mulVec (expDriftCLE Bᵀ t η).ofLp) :=
        (hasTemperateGrowth_quadForm Q).1.continuous.comp (expDriftCLE Bᵀ t).continuous
      fun_prop
    exact hcont_p.aestronglyMeasurable.mul (hF_meas t)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds t zero_lt_one)
    (.of_forall hF_meas) hF_int hF'_meas (.of_forall fun η s hs ↦ hbound η s hs) hbound_int
    (.of_forall fun η s _ ↦ hdiff η s)).2.congr_deriv ?_
  let g : ESp m → ℂ := fun η ↦ schrodingerMultiplier Q B t η * (𝓕 φ) η
  have hg_pow : ∀ k : ℕ, Integrable (fun η : ESp m ↦ ‖η‖ ^ k * ‖g η‖) volume := fun k ↦
    ((𝓕 φ).integrable_pow_mul volume k).congr (.of_forall fun η ↦ by
      dsimp only [g]; rw [norm_mul, norm_schrodingerMultiplier, one_mul])
  have hg0 : Integrable g volume := (𝓕 φ).integrable.norm.mono'
    (((hasTemperateGrowth_schrodingerMultiplier Q B t).1.continuous).aestronglyMeasurable.mul
      (𝓕 φ).integrable.aestronglyMeasurable) (.of_forall fun η ↦ by
        dsimp only [g]; rw [norm_mul, norm_schrodingerMultiplier, one_mul])
  have hg1 : Integrable (fun η : ESp m ↦ ‖η‖ * ‖g η‖) volume := by simpa using hg_pow 1
  let E : ESp m → ℂ := fun η ↦
    Complex.exp (((2 * Real.pi * ⟪η, expDriftCLE B t x⟫_ℝ : ℝ) : ℂ) * Complex.I)
  let u : Fin m → ESp m := fun i ↦ expDriftCLE B t (EuclideanSpace.single i 1)
  let freqMul : ESp m → Fin m → ℂ := fun η i ↦ 2 * Real.pi * Complex.I * (⟪η, u i⟫_ℝ : ℂ)
  let v_t : ESp m → ℂ := fun z ↦ ∫ η : ESp m,
    Complex.exp (((2 * Real.pi * ⟪η, z⟫_ℝ : ℝ) : ℂ) * Complex.I) * g η
  have hv_eq : ⇑(schrodingerSemigroupSchwartz Q B t φ) = v_t ∘ expDriftCLE B t := by
    ext y; rw [schrodingerSemigroupSchwartz_eq_integral]; dsimp only [v_t, g, Function.comp_apply]
    exact integral_congr_ae (.of_forall fun η ↦ by ring)
  have hfderiv1 :=
    fderiv_comp_expDriftCLE B t (schrodingerSemigroupSchwartz Q B t φ).differentiable hv_eq
  have hfderiv2 : ∀ i j : Fin m, fderiv ℝ (fun y ↦ fderiv ℝ
      ⇑(schrodingerSemigroupSchwartz Q B t φ) y (EuclideanSpace.single j 1)) x
      (EuclideanSpace.single i 1) = ∫ η : ESp m, E η * (freqMul η i * (freqMul η j * g η)) := by
    intro i j; let g₂ : ESp m → ℂ := fun η ↦ freqMul η j * g η
    have hg₂_0 : Integrable g₂ volume := by
      simpa only [g₂, freqMul, zero_mul, inner_zero_right, Complex.ofReal_zero, Complex.exp_zero,
        one_mul, Complex.ofReal_mul, Complex.ofReal_ofNat] using
        integrable_cexp_inner_mul_inner_mul 0 (2 * Real.pi) 0 (u j) hg0 hg1
    have hg₂_1 : Integrable (fun η : ESp m ↦ ‖η‖ * ‖g₂ η‖) volume := by
      refine ((hg_pow 2).const_mul (2 * Real.pi * ‖u j‖)).mono'
        (continuous_norm.aestronglyMeasurable.mul hg₂_0.norm.aestronglyMeasurable)
        (.of_forall fun η ↦ ?_)
      have h1 := mul_le_mul_of_nonneg_right (norm_two_pi_I_mul_inner_le η (u j)) (norm_nonneg (g η))
      rw [Real.norm_of_nonneg (by positivity)]; dsimp only [g₂, freqMul]; rw [norm_mul]
      nlinarith [norm_nonneg η, norm_nonneg (g η), Real.pi_pos, norm_nonneg (u j)]
    let w₂ : ESp m → ℂ := fun z ↦ ∫ η : ESp m,
      Complex.exp (((2 * Real.pi * ⟪η, z⟫_ℝ : ℝ) : ℂ) * Complex.I) * g₂ η
    have hw₂_eq : (fun y ↦ fderiv ℝ ⇑(schrodingerSemigroupSchwartz Q B t φ) y
        (EuclideanSpace.single j 1)) = w₂ ∘ expDriftCLE B t := by
      ext y; rw [hfderiv1]; exact fderiv_fourierInv_integral hg0 hg1 (expDriftCLE B t y) (u j)
    have hdiff_j : Differentiable ℝ (fun y ↦ fderiv ℝ ⇑(schrodingerSemigroupSchwartz Q B t φ) y
        (EuclideanSpace.single j 1)) := by
      have heq_p : (fun y ↦ fderiv ℝ ⇑(schrodingerSemigroupSchwartz Q B t φ) y
          (EuclideanSpace.single j 1)) =
          ⇑(partialDerivSchwartz m j (schrodingerSemigroupSchwartz Q B t φ)) :=
        funext fun y ↦ (partialDerivSchwartz_apply m j _ y).symm
      rw [heq_p]; exact (partialDerivSchwartz m j _).differentiable
    rw [fderiv_comp_expDriftCLE B t hdiff_j hw₂_eq]
    exact fderiv_fourierInv_integral hg₂_0 hg₂_1 (expDriftCLE B t x) (u i)
  have hdrift_rhs : ∀ i : Fin m, fderiv ℝ ⇑(schrodingerSemigroupSchwartz Q B t φ) x
      (EuclideanSpace.single i 1) = ∫ η : ESp m, E η * (freqMul η i * g η) := fun i ↦ by
    rw [hfderiv1]; exact fderiv_fourierInv_integral hg0 hg1 (expDriftCLE B t x) (u i)
  rw [schrodingerDriftOp_apply]; simp_rw [hfderiv2, hdrift_rhs]
  have hint_term : ∀ i j : Fin m,
      Integrable (fun η : ESp m ↦ E η * (freqMul η i * (freqMul η j * g η))) volume :=
    fun i j ↦ by
      simpa only [E, freqMul, Complex.ofReal_mul, Complex.ofReal_ofNat] using
        integrable_cexp_inner_mul_inner2_mul (2 * Real.pi) (2 * Real.pi) (expDriftCLE B t x)
          (u i) (u j) hg0 (hg_pow 2)
  have hint_drift : ∀ i : Fin m, Integrable (fun η : ESp m ↦ E η * (freqMul η i * g η)) volume :=
    fun i ↦ by
      simpa only [E, freqMul, Complex.ofReal_mul, Complex.ofReal_ofNat] using
        integrable_cexp_inner_mul_inner_mul (2 * Real.pi) (2 * Real.pi) (expDriftCLE B t x)
          (u i) hg0 hg1
  simp only [← integral_const_mul]
  simp_rw [← integral_finset_sum_mem Finset.univ fun j _ ↦ (hint_term _ j).const_mul _]
  rw [← integral_finset_sum_mem Finset.univ fun i _ ↦
        integrable_finset_sum_mem Finset.univ fun j _ ↦ (hint_term i j).const_mul (Q i j : ℂ),
      ← integral_finset_sum_mem Finset.univ fun i _ ↦
        (hint_drift i).const_mul ((B.mulVec x.ofLp i : ℝ) : ℂ),
      ← integral_const_mul, ← integral_add]
  · refine integral_congr_ae (.of_forall fun η ↦ ?_); dsimp only [F', F, phaseDeriv]
    have hdrift_inner : (∑ i : Fin m, ((B.mulVec x.ofLp i : ℝ) : ℂ) * (⟪η, u i⟫_ℝ : ℂ)) =
        (⟪η, WithLp.toLp 2 (B.mulVec (expDriftCLE B t x).ofLp)⟫_ℝ : ℂ) := by
      simp_rw [← Complex.ofReal_mul]; rw [← Complex.ofReal_sum]; congr 1
      have hvec : (∑ i : Fin m, (B.mulVec x.ofLp i) • u i) =
          WithLp.toLp 2 (B.mulVec (expDriftCLE B t x).ofLp) := by
        dsimp only [u]; simp_rw [← map_smul]; rw [← map_sum]
        have hsum : (∑ i : Fin m, (B.mulVec x.ofLp i) • EuclideanSpace.single i 1) =
            WithLp.toLp 2 (B.mulVec x.ofLp) := by
          ext k; simp [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
            PiLp.ofLp_single, Pi.single_apply]
        rw [hsum, expDriftCLE_apply, WithLp.ofLp_toLp, expDriftCLE_apply, WithLp.ofLp_toLp,
          exp_smul_comm_mulVec]
      rw [← hvec, inner_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [inner_smul_right]
    have hcoord : ∀ i : Fin m, ⟪η, u i⟫_ℝ = (NormedSpace.exp (t • Bᵀ)).mulVec η.ofLp i :=
      fun i ↦ by
        dsimp only [u]
        rw [real_inner_comm, inner_expDriftCLE_left, EuclideanSpace.inner_single_left]
        simp only [starRingEnd_apply, star_one, one_mul, expDriftCLE_apply, WithLp.ofLp_toLp]
    simp_rw [show ∀ i j, (Q i j : ℂ) * (E η * (freqMul η i * (freqMul η j * g η))) =
        E η * g η * ((Q i j : ℂ) * (freqMul η i * freqMul η j)) from fun _ _ ↦ by ring,
      show ∀ i, ((B.mulVec x.ofLp i : ℝ) : ℂ) * (E η * (freqMul η i * g η)) =
        E η * g η *
          (2 * Real.pi * Complex.I * (((B.mulVec x.ofLp i : ℝ) : ℂ) * (⟪η, u i⟫_ℝ : ℂ)))
        from fun _ ↦ by dsimp only [freqMul]; ring, ← Finset.mul_sum, hdrift_inner]
    dsimp only [freqMul]; simp_rw [hcoord]; rw [sum_quad_two_pi_I]
    simp only [expDriftCLE_apply, star_trivial, E, g]; ring
  · exact (integrable_finset_sum_mem Finset.univ fun i _ ↦ integrable_finset_sum_mem Finset.univ
      fun j _ ↦ (hint_term i j).const_mul (Q i j : ℂ)).const_mul Complex.I
  · exact integrable_finset_sum_mem Finset.univ fun i _ ↦
      (hint_drift i).const_mul ((B.mulVec x.ofLp i : ℝ) : ℂ)

/-- Proposition 2.4 (`\eqref{dt}`): time derivative `∂_t (𝒯(t) φ)(x) = 𝓛 (𝒯(t) φ)(x)` for
`t > 0`. -/
theorem hasDerivAt_schrodingerSemigroup {m : ℕ} {Q B : Matrix (Fin m) (Fin m) ℝ}
    (hH : HormanderCondition Q B) {t : ℝ} (ht : 0 < t)
    (φ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) (x : EuclideanSpace ℝ (Fin m)) :
    HasDerivAt (fun s : ℝ ↦ schrodingerSemigroup Q B s ⇑φ x)
      (schrodingerDriftOp Q B (schrodingerSemigroup Q B t ⇑φ) x) t := by
  have hev : (fun s : ℝ ↦ schrodingerSemigroup Q B s ⇑φ x) =ᶠ[𝓝 t]
      fun s : ℝ ↦ schrodingerSemigroupSchwartz Q B s φ x :=
    Filter.Eventually.mono (Ioi_mem_nhds ht) fun s hs ↦
      (schrodingerSemigroupSchwartz_apply hH (le_of_lt hs) φ x).symm
  have heq_t : schrodingerSemigroup Q B t ⇑φ = ⇑(schrodingerSemigroupSchwartz Q B t φ) :=
    funext fun y ↦ (schrodingerSemigroupSchwartz_apply hH ht.le φ y).symm
  rw [heq_t]; exact (hasDerivAt_schrodingerSemigroupSchwartz Q B t φ x).congr_of_eventuallyEq hev

private theorem continuous_eval_schwartz {m : ℕ} :
    Continuous (fun p : SchwartzC m × ESp m ↦ p.1 p.2) := by
  rw [continuous_iff_continuousAt]; rintro ⟨g₀, y₀⟩
  rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
  have hU_mem : {g : SchwartzC m | SchwartzMap.seminorm ℝ 0 0 (g - g₀) < ε / 2} ∈ 𝓝 g₀ :=
    (isOpen_lt (((schwartz_withSeminorms ℝ (ESp m) ℂ).continuous_seminorm (0, 0)).comp
      (continuous_id.sub continuous_const)) continuous_const).mem_nhds (by simp [half_pos hε])
  rw [nhds_prod_eq]; refine Filter.mem_of_superset (Filter.prod_mem_prod hU_mem
    (Metric.tendsto_nhds.mp (g₀.continuous.tendsto y₀) (ε / 2) (half_pos hε))) ?_
  rintro ⟨g, y⟩ ⟨hg, hy⟩; dsimp only at hy; have hg_lt : dist (g y) (g₀ y) < ε / 2 := by
    rw [dist_eq_norm]; exact (SchwartzMap.norm_le_seminorm ℝ (g - g₀) y).trans_lt hg
  exact (dist_triangle (g y) (g₀ y) (g₀ y₀)).trans_lt
    ((add_lt_add hg_lt hy).trans_eq (add_halves ε))

private theorem exists_maxOn_schwartzDecayBound {m : ℕ} (k : ℕ) {a b : ℝ} (hab : a ≤ b)
    {g : ℝ → SchwartzC m} (hg : ContinuousOn g (Set.Icc a b)) :
    ∃ M : ℝ, ∀ r ∈ Set.Icc a b, schwartzDecayBound k 0 (g r) ≤ M := by
  have hsem : ∀ j : ℕ, ContinuousOn (fun r ↦ SchwartzMap.seminorm ℝ j 0 (g r)) (Set.Icc a b) :=
    fun j ↦ ((schwartz_withSeminorms ℝ (ESp m) ℂ).continuous_seminorm (j, 0)).comp_continuousOn hg
  have hcont : ContinuousOn (fun r ↦ schwartzDecayBound k 0 (g r)) (Set.Icc a b) :=
    ((hsem 0).add (hsem k)).const_mul (2 ^ k)
  obtain ⟨r₀, _, hr₀⟩ := isCompact_Icc.exists_isMaxOn ⟨a, ⟨le_rfl, hab⟩⟩ hcont
  exact ⟨schwartzDecayBound k 0 (g r₀), fun r hr ↦ hr₀ hr⟩

private theorem eq_zero_of_continuous_hasDerivAt_zero_Ioo {u : ℝ → ℂ}
    (hu_cont : ContinuousWithinAt u (Set.Ici 0) 0)
    (hu_deriv : ∀ s ∈ Set.Ioi (0 : ℝ), HasDerivAt u 0 s) {T : ℝ} (hT_pos : 0 < T) :
    u T = u 0 := by
  have hconst_pos : ∀ ε ∈ Set.Ioo (0 : ℝ) T, u ε = u T := fun ε hε ↦
    (convex_Icc ε T).is_const_of_fderivWithin_eq_zero
      (fun r hr ↦ (hu_deriv r (lt_of_lt_of_le hε.1 hr.1)).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by simpa using ((hu_deriv s (lt_of_lt_of_le hε.1 hs.1)).hasDerivWithinAt
        ).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc hε.2 s hs))
      ⟨le_rfl, hε.2.le⟩ ⟨hε.2.le, le_rfl⟩
  have hne : (𝓝[Set.Ioo (0 : ℝ) T] 0).NeBot :=
    Filter.NeBot.mono inferInstance (nhdsWithin_le_of_mem (Ioo_mem_nhdsGT hT_pos))
  exact tendsto_nhds_unique (tendsto_const_nhds.congr'
    (eventuallyEq_nhdsWithin_of_eqOn fun ε hε ↦ (hconst_pos ε hε).symm))
    (hu_cont.tendsto.mono_left (nhdsWithin_mono 0 fun _ h ↦ h.1.le))

private theorem fourier_smul_inner_eq {m : ℕ} (g : SchwartzC m) (v ζ : ESp m) :
    -(2 * (Real.pi : ℂ) * Complex.I) *
        (𝓕 (SchwartzMap.smulLeftCLM ℂ (fun x ↦ ⟪x, v⟫_ℝ) g)) ζ =
      fderiv ℝ (fun z ↦ (𝓕 g) z) ζ v := by
  have hline := congrArg (fun h : SchwartzC m ↦ h ζ) (SchwartzMap.lineDerivOp_fourier_eq g v)
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv,
    ← SchwartzMap.fourierTransformCLM_apply (𝕜 := ℂ) (-(2 * (Real.pi : ℂ) * Complex.I) •
      SchwartzMap.smulLeftCLM ℂ (fun x ↦ ⟪x, v⟫_ℝ) g),
    (SchwartzMap.fourierTransformCLM ℂ).map_smul,
    SchwartzMap.fourierTransformCLM_apply (𝕜 := ℂ), smul_apply, smul_eq_mul] at hline
  exact hline.symm

private theorem eq_of_fourier_eq {m : ℕ} {f g : SchwartzC m} (h : 𝓕 f = 𝓕 g) : f = g := by
  calc f = 𝓕⁻ (𝓕 f) := (FourierPair.fourierInv_fourier_eq _).symm
    _ = 𝓕⁻ (𝓕 g) := by rw [h]
    _ = g := FourierPair.fourierInv_fourier_eq _

/-- Uniqueness in Proposition 2.4 (`\label{P:erwin}`): any solution
`f : ℝ → 𝓢(EuclideanSpace ℝ (Fin m), ℂ)` continuous on `[0, ∞)` solving
`∂_t f(x, t) = 𝓛 f(·, t)(x)` for all `t > 0` with `f(0) = φ` coincides with
`schrodingerSemigroupSchwartz Q B t φ` for all `t ≥ 0`. -/
theorem schrodingerSemigroup_unique_schwartz {m : ℕ} {Q B : Matrix (Fin m) (Fin m) ℝ}
    {φ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)} {f : ℝ → 𝓢(EuclideanSpace ℝ (Fin m), ℂ)}
    (hf_cont : ContinuousOn f (Set.Ici 0))
    (hf_deriv : ∀ t : ℝ, 0 < t → ∀ x : EuclideanSpace ℝ (Fin m),
      HasDerivAt (fun s : ℝ ↦ f s x) (schrodingerDriftOp Q B ⇑(f t) x) t)
    (hf_zero : f 0 = φ) {T : ℝ} (hT : 0 ≤ T) :
    f T = schrodingerSemigroupSchwartz Q B T φ := by
  rcases hT.eq_or_lt with rfl | hT_pos
  · rw [hf_zero, schrodingerSemigroupSchwartz_zero]
  · refine eq_of_fourier_eq ?_; ext ξ
    let u : ℝ → ESp m → ℂ := fun s η ↦ Complex.exp (4 * Real.pi ^ 2 * Complex.I *
      ((star η.ofLp ⬝ᵥ (covMatrix Q B s).mulVec η.ofLp : ℝ) : ℂ) + ((s * B.trace : ℝ) : ℂ)) *
      (𝓕 (f s)) (expDriftCLE Bᵀ s η)
    have hu_eq : ∀ η : ESp m, u T η = u 0 η := fun η ↦ by
      refine eq_zero_of_continuous_hasDerivAt_zero_Ioo (u := fun s ↦ u s η) ?_ ?_ hT_pos
      · have h3 : ContinuousOn (fun s : ℝ ↦ (𝓕 (f s)) (expDriftCLE Bᵀ s η)) (Set.Ici 0) :=
          continuous_eval_schwartz.comp_continuousOn
            (((SchwartzMap.fourierTransformCLM ℂ).continuous.comp_continuousOn hf_cont).prodMk
              (continuous_iff_continuousAt.mpr fun s ↦
                (hasDerivAt_expDriftCLE Bᵀ s η).continuousAt).continuousOn)
        have hquad : Continuous (fun s : ℝ ↦ star η.ofLp ⬝ᵥ (covMatrix Q B s).mulVec η.ofLp) := by
          change Continuous ((quadFormRLM η) ∘ covMatrix Q B)
          exact (quadFormRLM η).continuous.comp (continuous_covMatrix Q B)
        have hexp_cont : Continuous (fun s : ℝ ↦ Complex.exp (4 * Real.pi ^ 2 * Complex.I *
            ((star η.ofLp ⬝ᵥ (covMatrix Q B s).mulVec η.ofLp : ℝ) : ℂ) +
              ((s * B.trace : ℝ) : ℂ))) := by fun_prop
        exact (hexp_cont.continuousOn.mul h3) 0 (Set.mem_Ici.mpr le_rfl)
      · intro s hs0; have hs_pos : 0 < s := hs0
        let a : ℝ := s / 2; let b : ℝ := max T s + 1; have ha_pos : 0 < a := half_pos hs_pos
        have hs_mem : s ∈ Set.Ioo a b :=
          ⟨by dsimp [a]; linarith, by dsimp [b]; linarith [le_max_right T s]⟩
        have hab_le : a ≤ b := by linarith [hs_mem.1, hs_mem.2]
        have hsub_ici : Set.Icc a b ⊆ Set.Ici (0 : ℝ) := fun _ hr ↦ ha_pos.le.trans hr.1
        obtain ⟨C_B, _, hC_B_bound⟩ := exists_opNorm_expDriftCLE_bound Bᵀ hab_le
        obtain ⟨M_f, hM_f⟩ := exists_maxOn_schwartzDecayBound (m + 2) hab_le
          (hf_cont.mono hsub_ici)
        obtain ⟨M_Lf, hM_Lf⟩ := exists_maxOn_schwartzDecayBound (m + 1) hab_le
          (((schrodingerDriftOpSchwartz Q B).continuous.comp_continuousOn hf_cont).mono hsub_ici)
        let M_v : ℝ := ‖mulVecCLM Bᵀ‖ * (C_B * ‖η‖); let C_tot : ℝ := 2 * Real.pi * M_v * M_f + M_Lf
        let w_x : ESp m → ℝ := fun x ↦ (1 + ‖x‖) ^ (-((m + 1 : ℕ) : ℝ))
        let E_neg : ℝ → ESp m → ℂ := fun r x ↦
          Complex.exp (((-2 * Real.pi * ⟪x, expDriftCLE Bᵀ r η⟫_ℝ : ℝ) : ℂ) * Complex.I)
        let d_r : ℝ → ESp m := fun r ↦ WithLp.toLp 2 (Bᵀ.mulVec (expDriftCLE Bᵀ r η).ofLp)
        let α_r : ℝ → ESp m → ℂ := fun r x ↦ -2 * Real.pi * Complex.I * (⟪x, d_r r⟫_ℝ : ℂ)
        let Φ : ℝ → ESp m → ℂ := fun r x ↦ E_neg r x * f r x; let Φ' : ℝ → ESp m → ℂ := fun r x ↦
          E_neg r x * (α_r r x * f r x + schrodingerDriftOpSchwartz Q B (f r) x)
        have hΦ_diff : ∀ (x : ESp m) (r : ℝ),
            r ∈ Set.Ioo a b → HasDerivAt (fun ρ : ℝ ↦ Φ ρ x) (Φ' r x) r := fun x r hr ↦ by
          have hd_f : HasDerivAt (fun ρ : ℝ ↦ f ρ x)
              (schrodingerDriftOpSchwartz Q B (f r) x) r := by
            simpa only [schrodingerDriftOpSchwartz_apply] using hf_deriv r (lt_trans ha_pos hr.1) x
          refine ((hasDerivAt_cexp_two_pi_I_inner_drift (-2 * Real.pi) Bᵀ x η r).mul
            hd_f).congr_deriv ?_; dsimp only [Φ, Φ', E_neg, α_r, d_r]; push_cast; ring
        have hΦ_bound : ∀ (x : ESp m) (r : ℝ),
            r ∈ Set.Ioo a b → ‖Φ' r x‖ ≤ C_tot * w_x x := fun x r hr ↦ by
          have hr_mem : r ∈ Set.Icc a b := ⟨hr.1.le, hr.2.le⟩
          have hf_r : ‖x‖ * ‖f r x‖ ≤ M_f * w_x x := le_mul_rpow_neg_dim_add_one <| by
            calc ‖x‖ * ‖f r x‖ * (1 + ‖x‖) ^ (m + 1)
                ≤ (1 + ‖x‖) * ‖f r x‖ * (1 + ‖x‖) ^ (m + 1) := by gcongr; linarith
              _ = (1 + ‖x‖) ^ (m + 2) * ‖f r x‖ := by rw [pow_succ']; ring
              _ ≤ M_f := (one_add_pow_mul_norm_le_seminorm (m + 2) (f r) x).trans (hM_f r hr_mem)
          have hLf_r : ‖schrodingerDriftOpSchwartz Q B (f r) x‖ ≤ M_Lf * w_x x :=
            le_mul_rpow_neg_dim_add_one <| by
              rw [mul_comm]
              exact (one_add_pow_mul_norm_le_seminorm (m + 1) _ x).trans (hM_Lf r hr_mem)
          dsimp only [Φ', E_neg, α_r]; rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
          have h1 : ‖-2 * (Real.pi : ℂ) * Complex.I * (⟪x, d_r r⟫_ℝ : ℂ) * f r x‖ ≤
              2 * Real.pi * M_v * (‖x‖ * ‖f r x‖) := by
            have hmv : d_r r = mulVecCLM Bᵀ (expDriftCLE Bᵀ r η) := rfl
            rw [hmv, norm_mul, show -2 * (Real.pi : ℂ) * Complex.I *
                (⟪x, mulVecCLM Bᵀ (expDriftCLE Bᵀ r η)⟫_ℝ : ℂ) =
                -(2 * (Real.pi : ℂ) * Complex.I *
                  (⟪x, mulVecCLM Bᵀ (expDriftCLE Bᵀ r η)⟫_ℝ : ℂ)) by ring, norm_neg]
            have hin := (norm_two_pi_I_mul_inner_le x _).trans (mul_le_mul_of_nonneg_left
              (opNorm_mulVec_expDriftCLE_le Bᵀ Bᵀ (hC_B_bound r hr_mem) η) (by positivity))
            nlinarith [norm_nonneg (f r x)]
          have hadd := (norm_add_le _ _).trans (add_le_add
            (h1.trans (mul_le_mul_of_nonneg_left hf_r (by positivity))) hLf_r)
          dsimp only [C_tot]; linarith [show 2 * Real.pi * M_v * (M_f * w_x x) + M_Lf * w_x x =
            (2 * Real.pi * M_v * M_f + M_Lf) * w_x x by ring]
        let ζ : ESp m := expDriftCLE Bᵀ s η; let v : ESp m := WithLp.toLp 2 (Bᵀ.mulVec ζ.ofLp)
        have hpart1_int : Integrable (fun x : ESp m ↦
            E_neg s x * ((-2 * Real.pi : ℝ) * Complex.I * (⟪x, v⟫_ℝ : ℂ) * f s x)) volume :=
          integrable_cexp_inner_mul_inner_mul (-2 * Real.pi) (-2 * Real.pi) ζ v
            (f s).integrable (by simpa only [pow_one] using (f s).integrable_pow_mul volume 1)
        have hpart2_int : Integrable (fun x : ESp m ↦
            E_neg s x * schrodingerDriftOpSchwartz Q B (f s) x) volume :=
          integrable_cexp_inner_mul (-2 * Real.pi) ζ
            (schrodingerDriftOpSchwartz Q B (f s)).integrable
        have heq' : Φ' s = fun x ↦ E_neg s x * ((-2 * Real.pi : ℝ) * Complex.I * (⟪x, v⟫_ℝ : ℂ) *
            f s x) + E_neg s x * schrodingerDriftOpSchwartz Q B (f s) x := by
          ext x; dsimp only [Φ', E_neg, α_r, d_r, ζ, v]; push_cast; ring
        have hH_deriv : HasDerivAt (fun r : ℝ ↦ (𝓕 (f r)) (expDriftCLE Bᵀ r η))
            (fderiv ℝ (fun z ↦ (𝓕 (f s)) z) ζ v +
              (𝓕 (schrodingerDriftOpSchwartz Q B (f s))) ζ) s := by
          have h1 : HasDerivAt (fun r : ℝ ↦ (𝓕 (f r)) (expDriftCLE Bᵀ r η)) (∫ x, Φ' s x) s := by
            convert (hasDerivAt_integral_of_dominated_loc_of_deriv_le
              (Ioo_mem_nhds hs_mem.1 hs_mem.2) (.of_forall fun r ↦
                (integrable_cexp_inner_mul (-2 * Real.pi) (expDriftCLE Bᵀ r η)
                  (f r).integrable).aestronglyMeasurable)
              (integrable_cexp_inner_mul (-2 * Real.pi) (expDriftCLE Bᵀ s η) (f s).integrable)
              (heq' ▸ hpart1_int.aestronglyMeasurable.add hpart2_int.aestronglyMeasurable)
              (.of_forall fun x r hr ↦ hΦ_bound x r hr) (integrable_rpow_neg_dim_add_one C_tot)
              (.of_forall fun x r hr ↦ hΦ_diff x r hr)).2 using 1
            ext r; simp only [SchwartzMap.fourier_coe, Real.fourier_eq', smul_eq_mul]
          refine h1.congr_deriv ?_; rw [heq', integral_add hpart1_int hpart2_int]; congr 1
          · have hline := fourier_smul_inner_eq (f s) v ζ
            have hfn : (fun x : ESp m ↦ ⟪x, v⟫_ℝ) = ⇑(innerSL ℝ v) :=
              funext fun x ↦ real_inner_comm v x
            rw [SchwartzMap.fourier_coe, Real.fourier_eq', hfn] at hline
            simp_rw [SchwartzMap.smulLeftCLM_apply_apply (innerSL ℝ v).hasTemperateGrowth] at hline
            simp_rw [smul_eq_mul, ← integral_const_mul, Complex.real_smul] at hline
            refine (integral_congr_ae (.of_forall fun x ↦ ?_)).trans hline
            dsimp only [E_neg, ζ]; simp only [innerSL_apply_apply, real_inner_comm]; push_cast; ring
          · rw [SchwartzMap.fourier_coe, Real.fourier_eq']; simp_rw [smul_eq_mul]; rfl
        have hd_E := ((((hasDerivAt_quadForm_covMatrix Q B η s).ofReal_comp).const_mul
          (4 * Real.pi ^ 2 * Complex.I)).add ((hasDerivAt_id s).mul_const B.trace).ofReal_comp).cexp
        refine (hd_E.mul hH_deriv).congr_deriv ?_
        dsimp only [u]; rw [fourier_schrodingerDriftOpSchwartz Q B (f s) ζ]
        dsimp only [v, ζ]; simp only [Pi.add_apply, id_eq]; push_cast; ring
    let η : ESp m := expDriftCLE Bᵀ (-T) ξ
    have hη_t : expDriftCLE Bᵀ T η = ξ := by
      rw [show η = (expDriftCLE Bᵀ T).symm ξ from by rw [expDriftCLE_symm_eq]]
      exact (expDriftCLE Bᵀ T).apply_symm_apply ξ
    have h0 := hu_eq η
    dsimp only [u] at h0; rw [hη_t, hf_zero, covMatrix_zero, Matrix.zero_mulVec, dotProduct_zero,
      expDriftCLE_zero] at h0
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_add, Complex.exp_zero, one_mul] at h0
    rw [fourier_schrodingerSemigroupSchwartz]; let α_t : ℂ := 4 * Real.pi ^ 2 * Complex.I *
      ((star η.ofLp ⬝ᵥ (covMatrix Q B T).mulVec η.ofLp : ℝ) : ℂ) + ((T * B.trace : ℝ) : ℂ)
    have hmul_inv := congrArg (fun z : ℂ ↦ Complex.exp (-α_t) * z) h0
    rw [← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul] at hmul_inv
    rw [hmul_inv]; dsimp only [α_t, η, expDriftCLE_apply]
    rw [neg_add, Complex.exp_add, ← Complex.ofReal_neg, Complex.ofReal_exp, neg_mul,
      SchwartzMap.fourier_coe, mul_comm (Complex.exp _), mul_right_comm]; congr 2
    let q_T : ℂ := ((star (NormedSpace.exp (-T • Bᵀ)).mulVec ξ.ofLp ⬝ᵥ
      (covMatrix Q B T).mulVec ((NormedSpace.exp (-T • Bᵀ)).mulVec ξ.ofLp) : ℝ) : ℂ)
    change -(4 * ↑Real.pi ^ 2 * Complex.I * q_T) = -4 * ↑Real.pi ^ 2 * Complex.I * q_T; ring

/-- Proposition 2.4 (`\label{P:erwin}`): unified Cauchy problem on Schwartz space. Given `(Q, B)`
satisfying the Hörmander condition and `φ ∈ 𝓢(ℝ^m, ℂ)`, there exists a family
`u : ℝ → 𝓢(ℝ^m, ℂ)` continuous on `[0, ∞)` with `u 0 = φ`, matching `schrodingerSemigroup Q B t ⇑φ`
for all `t ≥ 0`, converging to `φ` both in `𝓢(ℝ^m, ℂ)` and pointwise as `t → 0⁺`, solving the PDE
`\eqref{dt}` for all `t > 0`, and unique on `[0, ∞)` among all `ContinuousOn · (Set.Ici 0)`
Schwartz-valued solutions. -/
theorem schrodingerSemigroup_cauchyProblem {m : ℕ} {Q B : Matrix (Fin m) (Fin m) ℝ}
    (hH : HormanderCondition Q B)
    (φ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ)) :
    ∃ u : ℝ → 𝓢(EuclideanSpace ℝ (Fin m), ℂ),
      ContinuousOn u (Set.Ici 0) ∧
      u 0 = φ ∧
      (∀ t : ℝ, 0 ≤ t → ∀ x : EuclideanSpace ℝ (Fin m),
        u t x = schrodingerSemigroup Q B t ⇑φ x) ∧
      Tendsto u (𝓝[>] 0) (𝓝 φ) ∧
      (∀ x : EuclideanSpace ℝ (Fin m), Tendsto (fun t : ℝ ↦ u t x) (𝓝[>] 0) (𝓝 (φ x))) ∧
      (∀ t : ℝ, 0 < t → ∀ x : EuclideanSpace ℝ (Fin m),
        HasDerivAt (fun s : ℝ ↦ u s x) (schrodingerDriftOp Q B ⇑(u t) x) t) ∧
      (∀ f : ℝ → 𝓢(EuclideanSpace ℝ (Fin m), ℂ),
        ContinuousOn f (Set.Ici 0) →
        (∀ t : ℝ, 0 < t → ∀ x : EuclideanSpace ℝ (Fin m),
          HasDerivAt (fun s : ℝ ↦ f s x) (schrodingerDriftOp Q B ⇑(f t) x) t) →
        f 0 = φ →
        ∀ t : ℝ, 0 ≤ t → f t = u t) :=
  ⟨fun t ↦ schrodingerSemigroupSchwartz Q B t φ,
    (continuous_schrodingerSemigroupSchwartz Q B φ).continuousOn,
    schrodingerSemigroupSchwartz_zero Q B φ,
    fun _ ht x ↦ schrodingerSemigroupSchwartz_apply hH ht φ x,
    tendsto_schrodingerSemigroupSchwartz_nhdsGT_zero_schwartz Q B φ,
    tendsto_schrodingerSemigroupSchwartz_nhdsGT_zero Q B φ,
    fun t _ x ↦ hasDerivAt_schrodingerSemigroupSchwartz Q B t φ x,
    fun _ hf_cont hf_deriv hf_zero _ ht ↦
      schrodingerSemigroup_unique_schwartz hf_cont hf_deriv hf_zero ht⟩

/-- Joint non-vacuity witness for Proposition 2.4 (`\label{P:erwin}`) on the Ornstein–Uhlenbeck
model `(Q, B) = (I_m, -I_m)` with the Gaussian initial datum `φ(x) = exp (-‖x‖²)`
(`φ 0 = 1 ≠ 0`). -/
theorem schrodingerSemigroup_cauchyProblem_nonvacuous_witness (m : ℕ) :
    let Q : Matrix (Fin m) (Fin m) ℝ := 1
    let B : Matrix (Fin m) (Fin m) ℝ := -1
    let φ : 𝓢(EuclideanSpace ℝ (Fin m), ℂ) :=
      SchwartzMap.gaussian (V := EuclideanSpace ℝ (Fin m)) (b := (1 : ℂ)) (by norm_num)
    Q.PosSemidef ∧ HormanderCondition Q B ∧ φ 0 = 1 ∧
      ∃ u : ℝ → 𝓢(EuclideanSpace ℝ (Fin m), ℂ),
        ContinuousOn u (Set.Ici 0) ∧
        u 0 = φ ∧
        (∀ t : ℝ, 0 ≤ t → ∀ x : EuclideanSpace ℝ (Fin m),
          u t x = schrodingerSemigroup Q B t ⇑φ x) ∧
        Tendsto u (𝓝[>] 0) (𝓝 φ) ∧
        (∀ x : EuclideanSpace ℝ (Fin m), Tendsto (fun t : ℝ ↦ u t x) (𝓝[>] 0) (𝓝 (φ x))) ∧
        (∀ t : ℝ, 0 < t → ∀ x : EuclideanSpace ℝ (Fin m),
          HasDerivAt (fun s : ℝ ↦ u s x) (schrodingerDriftOp Q B ⇑(u t) x) t) ∧
        (∀ f : ℝ → 𝓢(EuclideanSpace ℝ (Fin m), ℂ),
          ContinuousOn f (Set.Ici 0) →
          (∀ t : ℝ, 0 < t → ∀ x : EuclideanSpace ℝ (Fin m),
            HasDerivAt (fun s : ℝ ↦ f s x) (schrodingerDriftOp Q B ⇑(f t) x) t) →
          f 0 = φ →
          ∀ t : ℝ, 0 ≤ t → f t = u t) := by
  intro Q B φ
  refine ⟨Matrix.PosSemidef.one, hormanderCondition_ornsteinUhlenbeck m, ?_,
    schrodingerSemigroup_cauchyProblem (hormanderCondition_ornsteinUhlenbeck m) φ⟩
  simp [φ]

end TimeDerivativeAndUniqueness

end Papers.arxiv_2406_04441
