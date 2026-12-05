module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anastasios Papazafeiropoulos, Pandelis
   Kourtessis, Symeon Chatzinotas, "STAR-RIS-Assisted Communication Radar Coexistence: Analysis
   and Optimization", arXiv:2404.16394 (v1), https://arxiv.org/abs/2404.16394. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_16394.StarRisProjections

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.FDeriv.OfReal

/-!
# STAR-RIS Quadratic Trace Derivatives and Sum-SE Gradients

Closed-form Wirtinger and real-coordinate gradients for STAR-RIS passive beamforming in
Proposition 1 (`\label{LemmaGradients}`) and Appendix C (`\label{lem2}`) under standard Lean
axioms (`arXiv:2404.16394v1`).
-/

public section

namespace Papers.arxiv_2404_16394

open Complex Matrix Topology
open scoped Matrix ComplexOrder BigOperators

noncomputable section

/-! ### 1. Quadratic Trace Coupling Derivatives -/

section QuadTrace
variable {N : ℕ}

/-- Auxiliary matrix `\mathbf{A}_u = \mathbf{R}_{\mathrm{RIS}} \mathbf{\Phi}_u
\mathbf{R}_{\mathrm{RIS}}`. -/
def risAuxMatrix (Rris Φu : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Rris * Φu * Rris
theorem risAuxMatrix_def (Rris Φu : Matrix (Fin N) (Fin N) ℂ) :
    risAuxMatrix Rris Φu = Rris * Φu * Rris := by rw [risAuxMatrix]

/-- Scalar signal-power factor `\nu_k = 2 \tilde{\beta}_{BSk}
\mathrm{Re}(\mathrm{tr}(\mathbf{R}_{BSk})) \mathrm{Re}(\mathrm{tr}(\mathbf{R}_{\mathrm{BS}}))`. -/
def nuCoeff {K M : ℕ} (βBSk : Fin K → ℝ) (Rbsi : Fin K → Matrix (Fin M) (Fin M) ℂ)
    (Rbs : Matrix (Fin M) (Fin M) ℂ) (k : Fin K) : ℝ :=
  2 * βBSk k * ((Rbsi k).trace).re * (Rbs.trace).re
theorem nuCoeff_def {K M : ℕ} (βBSk : Fin K → ℝ) (Rbsi : Fin K → Matrix (Fin M) (Fin M) ℂ)
    (Rbs : Matrix (Fin M) (Fin M) ℂ) (k : Fin K) : nuCoeff βBSk Rbsi Rbs k =
      2 * βBSk k * ((Rbsi k).trace).re * (Rbs.trace).re := by rw [nuCoeff]

private def hadamardRisKernel (Rris : Matrix (Fin N) (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun n m ↦ Rris n m * Rris m n
private theorem isHermitian_hadamardRisKernel {Rris : Matrix (Fin N) (Fin N) ℂ}
    (hR : Rris.IsHermitian) : (hadamardRisKernel Rris).IsHermitian := by
  ext n m; simp only [conjTranspose_apply, hadamardRisKernel, of_apply, star_mul]
  rw [← conjTranspose_apply Rris m n, ← conjTranspose_apply Rris n m, hR.eq, mul_comm]
private theorem hadamardRisKernel_mulVec_eq_diag_risAuxMatrix (Rris : Matrix (Fin N) (Fin N) ℂ)
    (β : Fin N → ℝ) (θ : Fin N → ℂ) (n : Fin N) : (hadamardRisKernel Rris *ᵥ fun m ↦ (β m : ℂ) *
      θ m) n = risAuxMatrix Rris (passiveBeamforming β θ) n n := by
  rw [risAuxMatrix_def, passiveBeamforming_def, Matrix.mul_apply]
  simp only [mulVec, dotProduct, hadamardRisKernel, of_apply, Matrix.mul_diagonal]
  exact Finset.sum_congr rfl fun m _ ↦ by ring
private theorem risQuadTrace_eq_re_hadamard (Rris : Matrix (Fin N) (Fin N) ℂ) (β : Fin N → ℝ)
    (θ : Fin N → ℂ) : risQuadTrace Rris (passiveBeamforming β θ) =
      (star (fun n ↦ (β n : ℂ) * θ n) ⬝ᵥ hadamardRisKernel Rris *ᵥ
        fun n ↦ (β n : ℂ) * θ n).re := by
  rw [risQuadTrace_def]; congr 1; rw [passiveBeamforming_conjTranspose, passiveBeamforming_def,
    passiveBeamforming_def]; simp only [Matrix.trace, Matrix.diag, Matrix.mul_diagonal, dotProduct]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hd := hadamardRisKernel_mulVec_eq_diag_risAuxMatrix Rris β θ n
  rw [risAuxMatrix_def, passiveBeamforming_def] at hd
  rw [← hd, Pi.star_apply, star_mul, RCLike.star_def, Complex.conj_ofReal]; ring
private theorem risQuadTrace_eq_re_diagonal_hadamard (Rris : Matrix (Fin N) (Fin N) ℂ)
    (β : Fin N → ℝ) (θ : Fin N → ℂ) :
    let D : Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal fun n ↦ (β n : ℂ)
    risQuadTrace Rris (passiveBeamforming β θ) =
      (star θ ⬝ᵥ (Dᴴ * hadamardRisKernel Rris * D) *ᵥ θ).re := by
  intro D; rw [risQuadTrace_eq_re_hadamard, show (fun n ↦ (β n : ℂ) * θ n) = D *ᵥ θ by
    ext n; simp [D, mulVec_diagonal], Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

/-- `θ ↦ risQuadTrace Rris (passiveBeamforming β θ)` is real-differentiable everywhere. -/
theorem differentiable_risQuadTrace_phase (Rris : Matrix (Fin N) (Fin N) ℂ) (β : Fin N → ℝ) :
    Differentiable ℝ (fun θ : Fin N → ℂ ↦ risQuadTrace Rris (passiveBeamforming β θ)) := by
  simpa only [funext fun θ ↦ risQuadTrace_eq_re_diagonal_hadamard Rris β θ] using
    Complex.differentiable_re_dotProduct_mulVec _

/-- Conjugate Wirtinger gradient of `risQuadTrace` with respect to `\boldsymbol{\theta}`. -/
theorem conjWirtingerGrad_risQuadTrace {Rris : Matrix (Fin N) (Fin N) ℂ} (hRris : Rris.IsHermitian)
    (β : Fin N → ℝ) (θ : Fin N → ℂ) : Complex.conjWirtingerGrad (fun w : Fin N → ℂ ↦
      (risQuadTrace Rris (passiveBeamforming β w) : ℂ)) θ =
      fun n ↦ risAuxMatrix Rris (passiveBeamforming β θ) n n * (β n : ℂ) := by
  let D : Matrix (Fin N) (Fin N) ℂ := Matrix.diagonal fun n ↦ (β n : ℂ)
  have hDH : D.IsHermitian := by ext i j; by_cases hij : i = j <;> simp [D, hij, Ne.symm]
  have hM : (Dᴴ * hadamardRisKernel Rris * D).IsHermitian := by ext i j; simp only
    [conjTranspose_mul, conjTranspose_conjTranspose, (isHermitian_hadamardRisKernel hRris).eq,
      Matrix.mul_assoc]
  rw [show (fun w : Fin N → ℂ ↦ (risQuadTrace Rris (passiveBeamforming β w) : ℂ)) = fun w ↦
      ((star w ⬝ᵥ (Dᴴ * hadamardRisKernel Rris * D) *ᵥ w).re : ℂ) from funext fun w ↦
      congrArg ((↑) : ℝ → ℂ) (risQuadTrace_eq_re_diagonal_hadamard Rris β w),
    Complex.conjWirtingerGrad_ofReal_re_dotProduct_mulVec hM θ]; ext n
  rw [show ((Dᴴ * hadamardRisKernel Rris * D) *ᵥ θ) n = (β n : ℂ) * (hadamardRisKernel Rris *ᵥ
      fun m ↦ (β m : ℂ) * θ m) n by
    have hv : D *ᵥ θ = fun m ↦ (β m : ℂ) * θ m := by ext m; simp [D, mulVec_diagonal]
    simp only [hDH.eq, Matrix.mul_assoc, ← mulVec_mulVec, hv]; simp [D, mulVec_diagonal],
    hadamardRisKernel_mulVec_eq_diag_risAuxMatrix, mul_comm]

/-- Real Fréchet derivative of `β ↦ risQuadTrace Rris (passiveBeamforming β θ)`. -/
theorem hasFDerivAt_risQuadTrace_amplitude {Rris : Matrix (Fin N) (Fin N) ℂ}
    (hRris : Rris.IsHermitian) (θ : Fin N → ℂ) (β : Fin N → ℝ) :
    HasFDerivAt (fun b : Fin N → ℝ ↦ risQuadTrace Rris (passiveBeamforming b θ))
      (∑ n : Fin N, (2 * ((risAuxMatrix Rris (passiveBeamforming β θ))ᴴ n n * θ n).re) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) n) β := by
  let K := hadamardRisKernel Rris; let S n m := (star (θ n) * K n m * θ m).re
  let P : Fin N → (Fin N → ℝ) →L[ℝ] ℝ := fun n ↦ ContinuousLinearMap.proj (R := ℝ) n
  have hsymm n m : S m n = S n m := by
    have hH : star (K m n) = K n m := congrFun (congrFun (isHermitian_hadamardRisKernel hRris).eq
      n) m; have hre := Complex.conj_re (star (θ m) * K m n * θ n)
    rw [← RCLike.star_def, show star (star (θ m) * K m n * θ n) = star (θ n) * K n m * θ m by
      simp only [star_mul, star_star, hH]; ring] at hre; exact hre.symm
  have hraw : HasFDerivAt (fun b : Fin N → ℝ ↦ ∑ n, ∑ m, b n * (S n m * b m))
      (∑ n, ∑ m, ((S n m * β m) • P n + (β n * S n m) • P m)) β :=
    HasFDerivAt.fun_sum fun n _ ↦ HasFDerivAt.fun_sum fun m _ ↦ by
      have hm1 : HasFDerivAt (P n) (P n) β := (P n).hasFDerivAt
      have hm2 : HasFDerivAt (fun b ↦ S n m * P m b) (S n m • P m) β :=
        (P m).hasFDerivAt.const_mul (S n m)
      simpa [P, add_comm, mul_comm, mul_left_comm, mul_assoc, smul_smul] using hm1.fun_mul hm2
  rw [show (fun b : Fin N → ℝ ↦ risQuadTrace Rris (passiveBeamforming b θ)) =
      fun b ↦ ∑ n, ∑ m, b n * (S n m * b m) by
    ext b; rw [risQuadTrace_eq_re_hadamard]; simp only [dotProduct, mulVec, Pi.star_apply,
      Complex.re_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl
      fun m _ ↦ by rw [show star ((b n : ℂ) * θ n) * (K n m * ((b m : ℂ) * θ m)) = ((b n * b m :
        ℝ) : ℂ) * (star (θ n) * K n m * θ m) by simp only [star_mul, RCLike.star_def,
        Complex.conj_ofReal, Complex.ofReal_mul]; ring, Complex.re_ofReal_mul]; dsimp [S]; ring]
  refine hraw.congr_fderiv ?_; ext h; simp only [FunLike.coe_sum, Finset.sum_apply, add_apply,
    smul_apply, P, ContinuousLinearMap.proj_apply, smul_eq_mul, Finset.sum_add_distrib]
  rw [show (∑ x, ∑ y, β x * S x y * h y) = ∑ n, ∑ m, S n m * β m * h n by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦
      by rw [hsymm n m]; ring, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [show (∑ y, S n y * β y * h n) + (∑ m, S n m * β m * h n) = 2 * (∑ m, S n m * β m) * h n by
      rw [← Finset.sum_mul, two_mul, add_mul],
    show ∑ m, S n m * β m = (star (θ n) * (K *ᵥ fun m ↦ (β m : ℂ) * θ m) n).re by
      simp only [S, mulVec, dotProduct, Finset.mul_sum, Complex.re_sum]
      exact Finset.sum_congr rfl fun m _ ↦ by rw [show star (θ n) * (K n m * ((β m : ℂ) * θ m)) =
        (β m : ℂ) * (star (θ n) * K n m * θ m) by ring, Complex.re_ofReal_mul, mul_comm],
    hadamardRisKernel_mulVec_eq_diag_risAuxMatrix, conjTranspose_apply,
    ← Complex.conj_re (star (risAuxMatrix Rris (passiveBeamforming β θ) n n) * θ n)]
  simp [RCLike.star_def, mul_comm]

/-- Real coordinate gradient of `risQuadTrace` with respect to `\boldsymbol{\beta}`. -/
theorem realCoordGrad_risQuadTrace {Rris : Matrix (Fin N) (Fin N) ℂ} (hRris : Rris.IsHermitian)
    (θ : Fin N → ℂ) (β : Fin N → ℝ) :
    realCoordGrad (fun b : Fin N → ℝ ↦ risQuadTrace Rris (passiveBeamforming b θ)) β =
      fun n ↦ 2 * ((risAuxMatrix Rris (passiveBeamforming β θ))ᴴ n n * θ n).re := by
  ext n; rw [realCoordGrad_apply, (hasFDerivAt_risQuadTrace_amplitude hRris θ β).fderiv]
  simp [Pi.single_apply]
end QuadTrace

/-! ### 2. Region-Quadratic Composition Helpers and Signal Power `S_k` Gradients -/

private def covBSFromQuad {K M : ℕ} (βBk βBSk : Fin K → ℝ) (Rbs : Matrix (Fin M) (Fin M) ℂ)
    (w : Fin K → RisRegion) (q : RisRegion → ℝ) (i : Fin K) : Matrix (Fin M) (Fin M) ℂ :=
  ((βBk i + βBSk i * q (w i) : ℝ) : ℂ) • Rbs
private def covRSFromQuad {K Q : ℕ} (βRk βRSk : Fin K → ℝ) (Rr : Matrix (Fin Q) (Fin Q) ℂ)
    (w : Fin K → RisRegion) (q : RisRegion → ℝ) (k : Fin K) : Matrix (Fin Q) (Fin Q) ℂ :=
  ((βRk k + βRSk k * q (w k) : ℝ) : ℂ) • Rr
private def regionQuad {N : ℕ} (Rris : Matrix (Fin N) (Fin N) ℂ) (βt βr : Fin N → ℝ)
    (θt θr : Fin N → ℂ) (u : RisRegion) : ℝ :=
  risQuadTrace Rris (passiveBeamforming (modeSelect βt βr u) (modeSelect θt θr u))
private theorem userCovBSk_eq_covBSFromQuad {K M N : ℕ} (βBk βBSk : Fin K → ℝ)
    (Rbs : Matrix (Fin M) (Fin M) ℂ) (Rris : Matrix (Fin N) (Fin N) ℂ) (w : Fin K → RisRegion)
    (βt βr : Fin N → ℝ) (θt θr : Fin N → ℂ) : userCovBSk βBk βBSk Rbs Rris w βt βr θt θr =
      covBSFromQuad βBk βBSk Rbs w (regionQuad Rris βt βr θt θr) := by
  ext i p q; simp [userCovBSk_def, covBSk_def, covBSFromQuad, regionQuad]
private theorem userCovRSk_eq_covRSFromQuad {K N Q : ℕ} (βRk βRSk : Fin K → ℝ)
    (Rr : Matrix (Fin Q) (Fin Q) ℂ) (Rris : Matrix (Fin N) (Fin N) ℂ) (w : Fin K → RisRegion)
    (βt βr : Fin N → ℝ) (θt θr : Fin N → ℂ) : userCovRSk βRk βRSk Rr Rris w βt βr θt θr =
      covRSFromQuad βRk βRSk Rr w (regionQuad Rris βt βr θt θr) := by
  ext k p q; simp [userCovRSk_def, covRSk_def, covRSFromQuad, regionQuad]
private def RegionGradBundle {N : ℕ} (Rris : Matrix (Fin N) (Fin N) ℂ) (βt βr : Fin N → ℝ)
    (θt θr : Fin N → ℂ) (F : (Fin N → ℝ) → (Fin N → ℝ) → (Fin N → ℂ) → (Fin N → ℂ) → ℝ)
    (T : RisRegion → Matrix (Fin N) (Fin N) ℂ) : Prop :=
  (DifferentiableAt ℝ (fun z ↦ F βt βr z θr) θt ∧ DifferentiableAt ℝ (fun z ↦ F βt βr θt z) θr) ∧
  (Rris.IsHermitian → (DifferentiableAt ℝ (fun b ↦ F b βr θt θr) βt ∧
    DifferentiableAt ℝ (fun b ↦ F βt b θt θr) βr) ∧ (Complex.conjWirtingerGrad (fun z ↦
      (F βt βr z θr : ℂ)) θt = (fun n ↦ T .trans n n * (βt n : ℂ)) ∧ Complex.conjWirtingerGrad
      (fun z ↦ (F βt βr θt z : ℂ)) θr = (fun n ↦ T .refl n n * (βr n : ℂ))) ∧
    (realCoordGrad (fun b ↦ F b βr θt θr) βt = (fun n ↦ 2 * ((T .trans)ᴴ n n * θt n).re) ∧
      realCoordGrad (fun b ↦ F βt b θt θr) βr = (fun n ↦ 2 * ((T .refl)ᴴ n n * θr n).re)))
private theorem comp_regionQuad_bundle {N : ℕ} (Rris : Matrix (Fin N) (Fin N) ℂ)
    (βt βr : Fin N → ℝ) (θt θr : Fin N → ℂ) (Φ : (RisRegion → ℝ) → ℝ) (coeff : RisRegion → ℝ)
    (hΦ : ∀ u, HasDerivAt (fun t : ℝ ↦ Φ (Function.update (regionQuad Rris βt βr θt θr) u t))
      (coeff u) (regionQuad Rris βt βr θt θr u)) :
    RegionGradBundle Rris βt βr θt θr (fun b₁ b₂ z₁ z₂ ↦ Φ (regionQuad Rris b₁ b₂ z₁ z₂))
      (fun u ↦ (coeff u : ℂ) • risAuxMatrix Rris (passiveBeamforming (modeSelect βt βr u)
        (modeSelect θt θr u))) := by
  let q₀ := regionQuad Rris βt βr θt θr; let g (u : RisRegion) t := Φ (Function.update q₀ u t)
  have axis (β : Fin N → ℝ) (θ : Fin N → ℂ) (u : RisRegion) (hg : HasDerivAt (g u) (coeff u)
      (risQuadTrace Rris (passiveBeamforming β θ))) : DifferentiableAt ℝ (g u ∘ fun z ↦
      risQuadTrace Rris (passiveBeamforming β z)) θ ∧ (Rris.IsHermitian → DifferentiableAt ℝ (g u ∘
      fun b ↦ risQuadTrace Rris (passiveBeamforming b θ)) β ∧ Complex.conjWirtingerGrad (fun z ↦
      (g u (risQuadTrace Rris (passiveBeamforming β z)) : ℂ)) θ = (fun n ↦ ((coeff u : ℂ) •
      risAuxMatrix Rris (passiveBeamforming β θ)) n n * (β n : ℂ)) ∧ realCoordGrad (g u ∘ fun b ↦
      risQuadTrace Rris (passiveBeamforming b θ)) β = (fun n ↦ 2 * (((coeff u : ℂ) • risAuxMatrix
      Rris (passiveBeamforming β θ))ᴴ n n * θ n).re)) :=
    ⟨hg.differentiableAt.comp θ (differentiable_risQuadTrace_phase Rris β θ), fun hRris ↦
      ⟨hg.differentiableAt.comp β (hasFDerivAt_risQuadTrace_amplitude hRris θ β).differentiableAt,
        by rw [Complex.conjWirtingerGrad_ofReal_comp (differentiable_risQuadTrace_phase Rris _ _)
              hg.differentiableAt, hg.deriv, conjWirtingerGrad_risQuadTrace hRris]
           ext n; simp [mul_assoc],
        by ext n; rw [realCoordGrad_apply, (hg.comp_hasFDerivAt β
              (hasFDerivAt_risQuadTrace_amplitude hRris θ β)).fderiv]
           simp [Pi.single_apply]; ring⟩⟩
  have heq : (fun z ↦ Φ (regionQuad Rris βt βr z θr)) = g .trans ∘ (fun z ↦ risQuadTrace Rris
      (passiveBeamforming βt z)) ∧ (fun z ↦ Φ (regionQuad Rris βt βr θt z)) = g .refl ∘ (fun z ↦
      risQuadTrace Rris (passiveBeamforming βr z)) ∧ (fun b ↦ Φ (regionQuad Rris b βr θt θr)) =
      g .trans ∘ (fun b ↦ risQuadTrace Rris (passiveBeamforming b θt)) ∧ (fun b ↦ Φ (regionQuad
      Rris βt b θt θr)) = g .refl ∘ (fun b ↦ risQuadTrace Rris (passiveBeamforming b θr)) := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> exact funext fun _ ↦ congrArg Φ (funext fun r ↦ by
      cases r <;> simp [q₀, regionQuad])
  obtain ⟨hz_t, hz_r, hb_t, hb_r⟩ := heq
  have hDt := axis βt θt .trans (by simpa [regionQuad, modeSelect_trans] using hΦ .trans)
  have hDr := axis βr θr .refl (by simpa [regionQuad, modeSelect_refl] using hΦ .refl)
  refine ⟨⟨hz_t ▸ hDt.1, hz_r ▸ hDr.1⟩, fun hRris ↦ ⟨⟨hb_t ▸ (hDt.2 hRris).1,
    hb_r ▸ (hDr.2 hRris).1⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  · simpa only [modeSelect_trans] using congrArg (fun f z ↦ (f z : ℂ)) hz_t ▸ (hDt.2 hRris).2.1
  · simpa only [modeSelect_refl] using congrArg (fun f z ↦ (f z : ℂ)) hz_r ▸ (hDr.2 hRris).2.1
  · simpa only [modeSelect_trans] using hb_t ▸ (hDt.2 hRris).2.2
  · simpa only [modeSelect_refl] using hb_r ▸ (hDr.2 hRris).2.2
private theorem hasDerivAt_update_apply (q : RisRegion → ℝ) (u v : RisRegion) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Function.update q u t v) (if v = u then 1 else 0) t₀ := by
  by_cases hvu : v = u
  · subst hvu; simp only [Function.update_self, ↓reduceIte]; exact hasDerivAt_id t₀
  · simp [hvu, hasDerivAt_const]
private theorem hasDerivAt_sigPower_quad {K M : ℕ} (βBk βBSk : Fin K → ℝ)
    (Rbs : Matrix (Fin M) (Fin M) ℂ) (w : Fin K → RisRegion) (q : RisRegion → ℝ) (k : Fin K)
    (u : RisRegion) : HasDerivAt (fun t : ℝ ↦ sigPower (covBSFromQuad βBk βBSk Rbs w
      (Function.update q u t) k)) (if w k = u then nuCoeff βBSk (covBSFromQuad βBk βBSk Rbs w q)
      Rbs k else 0) (q u) := by
  have hc : HasDerivAt (fun t : ℝ ↦ (βBk k + βBSk k * Function.update q u t (w k)) *
      Rbs.trace.re) ((if w k = u then βBSk k else 0) * Rbs.trace.re) (q u) := by
    simpa [ite_mul, mul_ite] using (((hasDerivAt_update_apply q u (w k) (q u)).const_mul
      (βBSk k)).const_add (βBk k)).mul_const Rbs.trace.re
  rw [show (fun t : ℝ ↦ sigPower (covBSFromQuad βBk βBSk Rbs w (Function.update q u t) k)) =
      fun t ↦ ((βBk k + βBSk k * Function.update q u t (w k)) * Rbs.trace.re) ^ 2 from
      funext fun t ↦ by simp [sigPower_def, covBSFromQuad]]
  refine (hc.pow 2).congr_deriv ?_; simp only [covBSFromQuad, Function.update_eq_self,
    nuCoeff_def, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]; split_ifs <;> ring
private theorem starRisSigPower_grad_aux {K M N : ℕ} {Rris : Matrix (Fin N) (Fin N) ℂ}
    (βBk βBSk : Fin K → ℝ) (Rbs : Matrix (Fin M) (Fin M) ℂ) (w : Fin K → RisRegion)
    (βt βr : Fin N → ℝ) (θt θr : Fin N → ℂ) (k : Fin K) :
    let Rbsi := userCovBSk βBk βBSk Rbs Rris w βt βr θt θr
    RegionGradBundle Rris βt βr θt θr (fun b₁ b₂ z₁ z₂ ↦ starRisSigPower βBk βBSk Rbs Rris w
        b₁ b₂ z₁ z₂ k) (fun u ↦ (if w k = u then (nuCoeff βBSk Rbsi Rbs k : ℂ) else 0) •
        risAuxMatrix Rris (passiveBeamforming (modeSelect βt βr u) (modeSelect θt θr u))) := by
  have heq b₁ b₂ z₁ z₂ : starRisSigPower βBk βBSk Rbs Rris w b₁ b₂ z₁ z₂ k =
      sigPower (covBSFromQuad βBk βBSk Rbs w (regionQuad Rris b₁ b₂ z₁ z₂) k) := by
    rw [starRisSigPower_def, userCovBSk_eq_covBSFromQuad]
  simp_rw [RegionGradBundle, heq]; simpa only [RegionGradBundle, ← userCovBSk_eq_covBSFromQuad,
    apply_ite ((↑) : ℝ → ℂ), Complex.ofReal_zero] using comp_regionQuad_bundle Rris βt βr θt θr
    (fun q ↦ sigPower (covBSFromQuad βBk βBSk Rbs w q k)) _
    (hasDerivAt_sigPower_quad βBk βBSk Rbs w (regionQuad Rris βt βr θt θr) k)

/-- Phase differentiability of `S_k`. -/
theorem differentiableAt_starRisSigPower_phase {K M N : ℕ} (Rris : Matrix (Fin N) (Fin N) ℂ)
    (βBk βBSk : Fin K → ℝ) (Rbs : Matrix (Fin M) (Fin M) ℂ) (w : Fin K → RisRegion)
    (βt βr : Fin N → ℝ) (θt θr : Fin N → ℂ) (k : Fin K) : DifferentiableAt ℝ (fun z : Fin N → ℂ ↦
      starRisSigPower βBk βBSk Rbs Rris w βt βr z θr k) θt ∧ DifferentiableAt ℝ (fun z : Fin N → ℂ
      ↦ starRisSigPower βBk βBSk Rbs Rris w βt βr θt z k) θr :=
  (starRisSigPower_grad_aux (Rris := Rris) βBk βBSk Rbs w βt βr θt θr k).1

section SigPowerHermitian
variable {K M N : ℕ} {Rris : Matrix (Fin N) (Fin N) ℂ} (hRris : Rris.IsHermitian)
  (βBk βBSk : Fin K → ℝ) (Rbs : Matrix (Fin M) (Fin M) ℂ) (w : Fin K → RisRegion)
  (βt βr : Fin N → ℝ) (θt θr : Fin N → ℂ) (k : Fin K)
include hRris
/-- Amplitude differentiability of `S_k`. -/
theorem differentiableAt_starRisSigPower_amplitude :
    DifferentiableAt ℝ (fun b : Fin N → ℝ ↦ starRisSigPower βBk βBSk Rbs Rris w b βr θt θr k)
      βt ∧ DifferentiableAt ℝ (fun b : Fin N → ℝ ↦
        starRisSigPower βBk βBSk Rbs Rris w βt b θt θr k) βr :=
  ((starRisSigPower_grad_aux (Rris := Rris) βBk βBSk Rbs w βt βr θt θr k).2 hRris).1
/-- Conjugate Wirtinger gradient of `S_k` with respect to `\boldsymbol{\theta}^t`. -/
theorem conjWirtingerGrad_starRisSigPower_trans :
    let Rbsi := userCovBSk βBk βBSk Rbs Rris w βt βr θt θr
    Complex.conjWirtingerGrad (fun z : Fin N → ℂ ↦ (starRisSigPower βBk βBSk Rbs Rris w βt βr z
        θr k : ℂ)) θt = if w k = .trans then fun n ↦ (nuCoeff βBSk Rbsi Rbs k : ℂ) *
        risAuxMatrix Rris (passiveBeamforming βt θt) n n * (βt n : ℂ) else 0 := by
  rw [((starRisSigPower_grad_aux (Rris := Rris) βBk βBSk Rbs w βt βr θt θr k).2 hRris).2.1.1]
  by_cases h : w k = .trans <;> ext n <;> simp [h, mul_assoc]
/-- Conjugate Wirtinger gradient of `S_k` with respect to `\boldsymbol{\theta}^r`. -/
theorem conjWirtingerGrad_starRisSigPower_refl :
    let Rbsi := userCovBSk βBk βBSk Rbs Rris w βt βr θt θr
    Complex.conjWirtingerGrad (fun z : Fin N → ℂ ↦ (starRisSigPower βBk βBSk Rbs Rris w βt βr θt
        z k : ℂ)) θr = if w k = .refl then fun n ↦ (nuCoeff βBSk Rbsi Rbs k : ℂ) *
        risAuxMatrix Rris (passiveBeamforming βr θr) n n * (βr n : ℂ) else 0 := by
  rw [((starRisSigPower_grad_aux (Rris := Rris) βBk βBSk Rbs w βt βr θt θr k).2 hRris).2.1.2]
  by_cases h : w k = .refl <;> ext n <;> simp [h, mul_assoc]
/-- Real coordinate gradient of `S_k` with respect to `\boldsymbol{\beta}^t`. -/
theorem realCoordGrad_starRisSigPower_trans :
    let Rbsi := userCovBSk βBk βBSk Rbs Rris w βt βr θt θr
    realCoordGrad (fun b : Fin N → ℝ ↦ starRisSigPower βBk βBSk Rbs Rris w b βr θt θr k) βt =
      if w k = .trans then fun n ↦ 2 * nuCoeff βBSk Rbsi Rbs k *
        ((risAuxMatrix Rris (passiveBeamforming βt θt))ᴴ n n * θt n).re else 0 := by
  rw [((starRisSigPower_grad_aux (Rris := Rris) βBk βBSk Rbs w βt βr θt θr k).2 hRris).2.2.1]
  by_cases h : w k = .trans <;> ext n <;> simp [h, mul_assoc]
/-- Real coordinate gradient of `S_k` with respect to `\boldsymbol{\beta}^r`. -/
theorem realCoordGrad_starRisSigPower_refl :
    let Rbsi := userCovBSk βBk βBSk Rbs Rris w βt βr θt θr
    realCoordGrad (fun b : Fin N → ℝ ↦ starRisSigPower βBk βBSk Rbs Rris w βt b θt θr k) βr =
      if w k = .refl then fun n ↦ 2 * nuCoeff βBSk Rbsi Rbs k *
        ((risAuxMatrix Rris (passiveBeamforming βr θr))ᴴ n n * θr n).re else 0 := by
  rw [((starRisSigPower_grad_aux (Rris := Rris) βBk βBSk Rbs w βt βr θt θr k).2 hRris).2.2.2]
  by_cases h : w k = .refl <;> ext n <;> simp [h, mul_assoc]
end SigPowerHermitian

/-! ### 3. Interference-Plus-Noise `I_k` Gradients and Differentiability -/

section InterfDefs
variable {K M N Q Z : ℕ} (βBSk βRSk : Fin K → ℝ) (Rbsi : Fin K → Matrix (Fin M) (Fin M) ℂ)
  (Rbs : Matrix (Fin M) (Fin M) ℂ) (Rrsk : Fin K → Matrix (Fin Q) (Fin Q) ℂ)
  (Rr : Matrix (Fin Q) (Fin Q) ℂ) (Rris Φu : Matrix (Fin N) (Fin N) ℂ) (uBar : Fin Z → Fin Q → ℂ)
  (w : Fin K → RisRegion) (ρ σcSq : ℝ) (L : ℕ) (k : Fin K) (u : RisRegion)
/-- Exact scalar derivative `\partial I_k^{\mathrm{Gauss}} / \partial q_u`. -/
def interfDerivCoeffGauss : ℝ :=
  (if w k = u then 2 * βBSk k * ((Rbsi k * Rbs).trace).re + (∑ i ∈ Finset.univ.erase k,
      βBSk k * ((Rbs * Rbsi i).trace).re) + ((K : ℝ) / (normFactor Rbsi * ρ * (Z : ℝ) * (L : ℝ)))
      * βRSk k * radarInterfTerm uBar Rr else 0) + (∑ i ∈ (regionUsers w u).erase k, βBSk i *
      ((Rbsi k * Rbs).trace).re) + ((K : ℝ) / ρ) * (∑ i ∈ regionUsers w u, βBSk i *
      (Rbs.trace).re) * (radarInterfTerm uBar (Rrsk k) / ((Z : ℝ) * (L : ℝ)) + σcSq)
theorem interfDerivCoeffGauss_def : interfDerivCoeffGauss βBSk βRSk Rbsi Rbs Rrsk Rr uBar w ρ σcSq
    L k u = (if w k = u then 2 * βBSk k * ((Rbsi k * Rbs).trace).re + (∑ i ∈ Finset.univ.erase k,
      βBSk k * ((Rbs * Rbsi i).trace).re) + ((K : ℝ) / (normFactor Rbsi * ρ * (Z : ℝ) * (L : ℝ)))
      * βRSk k * radarInterfTerm uBar Rr else 0) + (∑ i ∈ (regionUsers w u).erase k, βBSk i *
      ((Rbsi k * Rbs).trace).re) + ((K : ℝ) / ρ) * (∑ i ∈ regionUsers w u, βBSk i *
      (Rbs.trace).re) * (radarInterfTerm uBar (Rrsk k) / ((Z : ℝ) * (L : ℝ)) + σcSq) := by
  rw [interfDerivCoeffGauss]
/-- Exact scalar derivative `\partial I_k^{\mathrm{lit}} / \partial q_u`. -/
def interfDerivCoeffLiteral : ℝ := interfDerivCoeffGauss βBSk βRSk Rbsi Rbs Rrsk Rr uBar w ρ
  σcSq L k u - if w k = u then nuCoeff βBSk Rbsi Rbs k else 0
theorem interfDerivCoeffLiteral_def : interfDerivCoeffLiteral βBSk βRSk Rbsi Rbs Rrsk Rr uBar w ρ
    σcSq L k u = interfDerivCoeffGauss βBSk βRSk Rbsi Rbs Rrsk Rr uBar w ρ σcSq L k u -
      if w k = u then nuCoeff βBSk Rbsi Rbs k else 0 := by rw [interfDerivCoeffLiteral]
/-- Repaired interference gradient matrix `\tilde{\mathbf{A}}_{ku}^{\mathrm{Gauss}}`. -/
def risTildeMatrixGauss : Matrix (Fin N) (Fin N) ℂ :=
  (interfDerivCoeffGauss βBSk βRSk Rbsi Rbs Rrsk Rr uBar w ρ σcSq L k u : ℂ) •
    risAuxMatrix Rris Φu
theorem risTildeMatrixGauss_def : risTildeMatrixGauss βBSk βRSk Rbsi Rbs Rrsk Rr Rris Φu uBar w ρ
    σcSq L k u = (interfDerivCoeffGauss βBSk βRSk Rbsi Rbs Rrsk Rr uBar w ρ σcSq L k u : ℂ) •
      risAuxMatrix Rris Φu := by rw [risTildeMatrixGauss]
/-- Repaired interference gradient matrix `\tilde{\mathbf{A}}_{ku}^{\mathrm{lit}}`. -/
def risTildeMatrixLiteral : Matrix (Fin N) (Fin N) ℂ :=
  (interfDerivCoeffLiteral βBSk βRSk Rbsi Rbs Rrsk Rr uBar w ρ σcSq L k u : ℂ) •
    risAuxMatrix Rris Φu
theorem risTildeMatrixLiteral_def : risTildeMatrixLiteral βBSk βRSk Rbsi Rbs Rrsk Rr Rris Φu uBar w
    ρ σcSq L k u = (interfDerivCoeffLiteral βBSk βRSk Rbsi Rbs Rrsk Rr uBar w ρ σcSq L k u : ℂ) •
      risAuxMatrix Rris Φu := by rw [risTildeMatrixLiteral]
end InterfDefs

private theorem radarInterfTerm_real_smul {Q Z : ℕ} (uBar : Fin Z → Fin Q → ℂ) (r : ℝ)
    (Rr : Matrix (Fin Q) (Fin Q) ℂ) :
    radarInterfTerm uBar ((r : ℂ) • Rr) = r * radarInterfTerm uBar Rr := by
  rw [radarInterfTerm_def, radarInterfTerm_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun z _ ↦ by simp [Matrix.smul_mulVec, dotProduct_smul]
private theorem hasDerivAt_interfPowerGauss_quad {K M Q Z : ℕ} (βBk βBSk βRk βRSk : Fin K → ℝ)
    (Rbs : Matrix (Fin M) (Fin M) ℂ) (Rr : Matrix (Fin Q) (Fin Q) ℂ) (uBar : Fin Z → Fin Q → ℂ)
    (w : Fin K → RisRegion) (ρ σcSq : ℝ) (L : ℕ) (q : RisRegion → ℝ) (k : Fin K) (u : RisRegion)
    (hlam : normFactor (covBSFromQuad βBk βBSk Rbs w q) ≠ 0) (hρ : ρ ≠ 0) (hZ : Z ≠ 0)
    (hL : L ≠ 0) : HasDerivAt (fun t : ℝ ↦
      let Rbsi := covBSFromQuad βBk βBSk Rbs w (Function.update q u t)
      interfPowerGauss Rbsi (covRSFromQuad βRk βRSk Rr w (Function.update q u t) k) uBar
        (normFactor Rbsi) ρ σcSq L k) (interfDerivCoeffGauss βBSk βRSk (covBSFromQuad βBk βBSk
      Rbs w q) Rbs (covRSFromQuad βRk βRSk Rr w q) Rr uBar w ρ σcSq L k u) (q u) := by
  set Rbsi₀ := covBSFromQuad βBk βBSk Rbs w q; set Rrsk₀ := covRSFromQuad βRk βRSk Rr w q
  let c i t := βBk i + βBSk i * Function.update q u t (w i); let T t := ∑ i, c i t * Rbs.trace.re
  let R t := (βRk k + βRSk k * Function.update q u t (w k)) * radarInterfTerm uBar Rr
  have hc i : HasDerivAt (c i) (if w i = u then βBSk i else 0) (q u) := by
    simpa [c, ite_mul, mul_ite] using
      ((hasDerivAt_update_apply q u (w i) (q u)).const_mul (βBSk i)).const_add (βBk i)
  have htr i : ((Rbsi₀ i * Rbs).trace).re = c i (q u) * ((Rbs * Rbs).trace).re ∧
      ((Rbs * Rbsi₀ i).trace).re = c i (q u) * ((Rbs * Rbs).trace).re := by
    simp [Rbsi₀, covBSFromQuad, c, Function.update_eq_self]
  have hnorm q' : normFactor (covBSFromQuad βBk βBSk Rbs w q') =
      (∑ i : Fin K, (βBk i + βBSk i * q' (w i)) * Rbs.trace.re)⁻¹ := by
    rw [normFactor_def]; congr 1; exact Finset.sum_congr rfl fun i _ ↦ by simp [covBSFromQuad]
  have hlam0 : (T (q u))⁻¹ = normFactor Rbsi₀ := by
    rw [hnorm]; congr 1; exact Finset.sum_congr rfl fun i _ ↦ by simp [c, Function.update_eq_self]
  have hT0 : T (q u) ≠ 0 := fun h0 ↦ hlam (by rw [← hlam0, h0, _root_.inv_zero])
  have hT : HasDerivAt T (∑ i ∈ regionUsers w u, βBSk i * Rbs.trace.re) (q u) :=
    (HasDerivAt.fun_sum fun i _ ↦ (hc i).mul_const _).congr_deriv (by
      rw [regionUsers_def, Finset.sum_filter]; exact Finset.sum_congr rfl fun i _ ↦ by
        split_ifs <;> ring)
  have hR0 : R (q u) = radarInterfTerm uBar (Rrsk₀ k) := by
    dsimp [R, Rrsk₀, covRSFromQuad]; rw [Function.update_eq_self]
    exact (radarInterfTerm_real_smul uBar _ Rr).symm
  have hR : HasDerivAt R (if w k = u then βRSk k * radarInterfTerm uBar Rr else 0) (q u) := by
    simpa [R, ite_mul, mul_ite] using (((hasDerivAt_update_apply q u (w k) (q u)).const_mul
      (βRSk k)).const_add (βRk k)).mul_const (radarInterfTerm uBar Rr)
  have hZ0 : (Z : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hZ
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL
  have hd1 : (T (q u))⁻¹ * ρ * (Z : ℝ) * (L : ℝ) ≠ 0 :=
    hlam0.symm ▸ mul_ne_zero (mul_ne_zero (mul_ne_zero hlam hρ) hZ0) hL0
  have hd2 : (T (q u))⁻¹ * ρ ≠ 0 := hlam0.symm ▸ mul_ne_zero hlam hρ
  rw [show (fun t : ℝ ↦ let Rbsi := covBSFromQuad βBk βBSk Rbs w (Function.update q u t)
      interfPowerGauss Rbsi (covRSFromQuad βRk βRSk Rr w (Function.update q u t) k) uBar
        (normFactor Rbsi) ρ σcSq L k) = fun t ↦ c k t ^ 2 * ((Rbs * Rbs).trace).re + (∑ i ∈
        Finset.univ.erase k, c k t * c i t * ((Rbs * Rbs).trace).re) + ((K : ℝ) / ((T t)⁻¹ * ρ *
        (Z : ℝ) * (L : ℝ))) * R t + σcSq * (K : ℝ) / ((T t)⁻¹ * ρ) from funext fun t ↦ by
    have hcov2 i : ((covBSFromQuad βBk βBSk Rbs w (Function.update q u t) k * covBSFromQuad
        βBk βBSk Rbs w (Function.update q u t) i).trace).re = c k t * c i t *
        ((Rbs * Rbs).trace).re := by simp [covBSFromQuad, c]; ring
    rw [interfPowerGauss_def, hnorm _, hcov2 k, sq, show radarInterfTerm uBar (covRSFromQuad βRk
        βRSk Rr w (Function.update q u t) k) = R t from radarInterfTerm_real_smul uBar _ Rr]
    simp only [Finset.sum_congr rfl fun i _ ↦ hcov2 i]; rfl]
  refine ((((((hc k).pow 2).mul_const _).add (HasDerivAt.fun_sum (u := Finset.univ.erase k) fun i
    _ ↦ ((hc k).mul (hc i)).mul_const _)).add (((hasDerivAt_const (q u) (K : ℝ)).fun_div
    ((((hT.inv hT0).mul_const ρ).mul_const (Z : ℝ)).mul_const (L : ℝ)) hd1).mul hR)).add
    ((hasDerivAt_const (q u) (σcSq * (K : ℝ))).fun_div ((hT.inv hT0).mul_const ρ)
      hd2)).congr_deriv ?_
  have hsplit : ∑ i ∈ Finset.univ.erase k, ((if w k = u then βBSk k else 0) * c i (q u) +
      c k (q u) * (if w i = u then βBSk i else 0)) * ((Rbs * Rbs).trace).re = (if w k = u then
      ∑ i ∈ Finset.univ.erase k, βBSk k * ((Rbs * Rbsi₀ i).trace).re else 0) + ∑ i ∈ (regionUsers
      w u).erase k, βBSk i * ((Rbsi₀ k * Rbs).trace).re := by
    have h1 i : ((if w k = u then βBSk k else 0) * c i (q u) + c k (q u) * (if w i = u then βBSk i
        else 0)) * ((Rbs * Rbs).trace).re = (if w k = u then βBSk k * ((Rbs * Rbsi₀ i).trace).re
        else 0) + if w i = u then βBSk i * ((Rbsi₀ k * Rbs).trace).re else 0 := by
      rw [(htr i).2, (htr k).1]; split_ifs <;> ring
    rw [Finset.sum_congr rfl fun i _ ↦ h1 i, Finset.sum_add_distrib]
    refine congrArg₂ (· + ·) (by split_ifs <;> simp) (by rw [← Finset.sum_filter, show
      (Finset.univ.erase k).filter (fun i ↦ w i = u) = (regionUsers w u).erase k by
      ext i; simp [regionUsers_def, and_comm]])
  rw [hsplit, hR0, show T (q u) = (normFactor Rbsi₀)⁻¹ by rw [← hlam0, inv_inv],
    show T⁻¹ (q u) = normFactor Rbsi₀ from hlam0, interfDerivCoeffGauss_def]
  simp only [Nat.reduceSub, pow_one]; set s := ∑ i ∈ regionUsers w u, βBSk i * Rbs.trace.re
  split_ifs with hk
  · rw [(htr k).1]; field_simp [hlam, hρ, hZ0, hL0]; ring
  · have hcomm : ∑ x ∈ (regionUsers w u).erase k, βBSk x * (Rbsi₀ k * Rbs).trace.re =
        ∑ x ∈ (regionUsers w u).erase k, (Rbsi₀ k * Rbs).trace.re * βBSk x :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    field_simp [hlam, hρ, hZ0, hL0]; simp only [hcomm]; ring

section InterfBundlesAndTheorems
variable {K M N Q Z : ℕ} {Rris : Matrix (Fin N) (Fin N) ℂ} (βBk βBSk βRk βRSk : Fin K → ℝ)
  (Rbs : Matrix (Fin M) (Fin M) ℂ) (Rr : Matrix (Fin Q) (Fin Q) ℂ) (uBar : Fin Z → Fin Q → ℂ)
  (w : Fin K → RisRegion) (ρ σcSq : ℝ) (L : ℕ) (βt βr : Fin N → ℝ) (θt θr : Fin N → ℂ)
  (k : Fin K) (hlam : normFactor (userCovBSk βBk βBSk Rbs Rris w βt βr θt θr) ≠ 0) (hρ : ρ ≠ 0)
  (hZ : Z ≠ 0) (hL : L ≠ 0)
private theorem starRisInterf_bundle {starObj : (Fin N → ℝ) → (Fin N → ℝ) → (Fin N → ℂ) →
      (Fin N → ℂ) → ℝ} {quadObj : (Fin K → Matrix (Fin M) (Fin M) ℂ) → Matrix (Fin Q) (Fin Q) ℂ →
      (Fin Z → Fin Q → ℂ) → ℝ → ℝ → ℝ → ℕ → Fin K → ℝ} {coeff : RisRegion → ℝ}
    {T : RisRegion → Matrix (Fin N) (Fin N) ℂ} (hstar : ∀ b₁ b₂ z₁ z₂, starObj b₁ b₂ z₁ z₂ =
      (let Rbsi := userCovBSk βBk βBSk Rbs Rris w b₁ b₂ z₁ z₂
       quadObj Rbsi (userCovRSk βRk βRSk Rr Rris w b₁ b₂ z₁ z₂ k) uBar (normFactor Rbsi) ρ σcSq
         L k))
    (hderiv : ∀ u, HasDerivAt (fun t : ℝ ↦
      (let Rbsi := covBSFromQuad βBk βBSk Rbs w (Function.update (regionQuad Rris βt βr θt θr) u t)
       quadObj Rbsi (covRSFromQuad βRk βRSk Rr w (Function.update (regionQuad Rris βt βr θt θr) u
         t) k) uBar (normFactor Rbsi) ρ σcSq L k)) (coeff u) (regionQuad Rris βt βr θt θr u))
    (hT : ∀ u, T u = (coeff u : ℂ) • risAuxMatrix Rris (passiveBeamforming (modeSelect βt βr u)
      (modeSelect θt θr u))) : RegionGradBundle Rris βt βr θt θr starObj T := by
  have heq b₁ b₂ z₁ z₂ : starObj b₁ b₂ z₁ z₂ = (let q := regionQuad Rris b₁ b₂ z₁ z₂
      let Rbsi := covBSFromQuad βBk βBSk Rbs w q; quadObj Rbsi (covRSFromQuad βRk βRSk Rr w q k)
      uBar (normFactor Rbsi) ρ σcSq L k) := by
    rw [hstar, userCovBSk_eq_covBSFromQuad, userCovRSk_eq_covRSFromQuad]
  simp_rw [RegionGradBundle, heq, hT]; exact comp_regionQuad_bundle Rris βt βr θt θr (fun q ↦
    let Rbsi := covBSFromQuad βBk βBSk Rbs w q
    quadObj Rbsi (covRSFromQuad βRk βRSk Rr w q k) uBar (normFactor Rbsi) ρ σcSq L k) coeff hderiv
include hlam hρ hZ hL
private theorem starRisInterfGauss_bundle :
    let Rbsi := userCovBSk βBk βBSk Rbs Rris w βt βr θt θr
    let Rrsk := userCovRSk βRk βRSk Rr Rris w βt βr θt θr
    RegionGradBundle Rris βt βr θt θr (fun b₁ b₂ z₁ z₂ ↦ starRisInterfGauss βBk βBSk βRk βRSk Rbs
      Rris Rr uBar w ρ σcSq L b₁ b₂ z₁ z₂ k) (fun u ↦ risTildeMatrixGauss βBSk βRSk Rbsi Rbs
      Rrsk Rr Rris (passiveBeamforming (modeSelect βt βr u) (modeSelect θt θr u)) uBar w ρ σcSq L
      k u) :=
  starRisInterf_bundle βBk βBSk βRk βRSk Rbs Rr uBar w ρ σcSq L βt βr θt θr k
    (quadObj := interfPowerGauss) (coeff := interfDerivCoeffGauss βBSk βRSk (covBSFromQuad βBk
      βBSk Rbs w (regionQuad Rris βt βr θt θr)) Rbs (covRSFromQuad βRk βRSk Rr w (regionQuad
      Rris βt βr θt θr)) Rr uBar w ρ σcSq L k) (fun _ _ _ _ ↦ starRisInterfGauss_def ..) (fun u ↦
      hasDerivAt_interfPowerGauss_quad βBk βBSk βRk βRSk Rbs Rr uBar w ρ σcSq L _ k u (by
      rw [← userCovBSk_eq_covBSFromQuad]; exact hlam) hρ hZ hL) (fun _ ↦ by
      simp [risTildeMatrixGauss_def, userCovBSk_eq_covBSFromQuad, userCovRSk_eq_covRSFromQuad])
private theorem starRisInterfLiteral_bundle :
    let Rbsi := userCovBSk βBk βBSk Rbs Rris w βt βr θt θr
    let Rrsk := userCovRSk βRk βRSk Rr Rris w βt βr θt θr
    RegionGradBundle Rris βt βr θt θr (fun b₁ b₂ z₁ z₂ ↦ starRisInterfLiteral βBk βBSk βRk βRSk
      Rbs Rris Rr uBar w ρ σcSq L b₁ b₂ z₁ z₂ k) (fun u ↦ risTildeMatrixLiteral βBSk βRSk Rbsi
      Rbs Rrsk Rr Rris (passiveBeamforming (modeSelect βt βr u) (modeSelect θt θr u)) uBar w ρ
      σcSq L k u) :=
  starRisInterf_bundle βBk βBSk βRk βRSk Rbs Rr uBar w ρ σcSq L βt βr θt θr k
    (quadObj := interfPowerLiteral) (coeff := interfDerivCoeffLiteral βBSk βRSk (covBSFromQuad
      βBk βBSk Rbs w (regionQuad Rris βt βr θt θr)) Rbs (covRSFromQuad βRk βRSk Rr w (regionQuad
      Rris βt βr θt θr)) Rr uBar w ρ σcSq L k) (fun _ _ _ _ ↦ starRisInterfLiteral_def ..)
    (fun u ↦ by
      simpa only [interfPowerLiteral_def, interfDerivCoeffLiteral_def] using
        (hasDerivAt_interfPowerGauss_quad βBk βBSk βRk βRSk Rbs Rr uBar w ρ σcSq L _ k u (by
          rw [← userCovBSk_eq_covBSFromQuad]; exact hlam) hρ hZ hL).fun_sub
          (hasDerivAt_sigPower_quad βBk βBSk Rbs w (regionQuad Rris βt βr θt θr) k u))
    (fun _ ↦ by simp [risTildeMatrixLiteral_def, userCovBSk_eq_covBSFromQuad,
      userCovRSk_eq_covRSFromQuad])
/-- Phase differentiability of `I_k^{\mathrm{Gauss}}`. -/
theorem differentiableAt_starRisInterfGauss_phase :
    DifferentiableAt ℝ (fun z : Fin N → ℂ ↦ starRisInterfGauss βBk βBSk βRk βRSk Rbs Rris Rr uBar
      w ρ σcSq L βt βr z θr k) θt ∧ DifferentiableAt ℝ (fun z : Fin N → ℂ ↦ starRisInterfGauss
      βBk βBSk βRk βRSk Rbs Rris Rr uBar w ρ σcSq L βt βr θt z k) θr :=
  (starRisInterfGauss_bundle βBk βBSk βRk βRSk Rbs Rr uBar w ρ σcSq L βt βr θt θr k hlam hρ hZ
    hL).1
/-- Phase differentiability of `I_k^{\mathrm{lit}}`. -/
theorem differentiableAt_starRisInterfLiteral_phase :
    DifferentiableAt ℝ (fun z : Fin N → ℂ ↦ starRisInterfLiteral βBk βBSk βRk βRSk Rbs Rris Rr
      uBar w ρ σcSq L βt βr z θr k) θt ∧ DifferentiableAt ℝ (fun z : Fin N → ℂ ↦
      starRisInterfLiteral βBk βBSk βRk βRSk Rbs Rris Rr uBar w ρ σcSq L βt βr θt z k) θr :=
  (starRisInterfLiteral_bundle βBk βBSk βRk βRSk Rbs Rr uBar w ρ σcSq L βt βr θt θr k hlam hρ hZ
    hL).1
section InterfHermitian
variable (hRris : Rris.IsHermitian)
include hRris
/-- Amplitude differentiability of `I_k^{\mathrm{Gauss}}`. -/
theorem differentiableAt_starRisInterfGauss_amplitude :
    DifferentiableAt ℝ (fun b : Fin N → ℝ ↦ starRisInterfGauss βBk βBSk βRk βRSk Rbs Rris Rr uBar
      w ρ σcSq L b βr θt θr k) βt ∧ DifferentiableAt ℝ (fun b : Fin N → ℝ ↦ starRisInterfGauss
      βBk βBSk βRk βRSk Rbs Rris Rr uBar w ρ σcSq L βt b θt θr k) βr :=
  ((starRisInterfGauss_bundle βBk βBSk βRk βRSk Rbs Rr uBar w ρ σcSq L βt βr θt θr k hlam hρ hZ
    hL).2 hRris).1
/-- Phase conjugate Wirtinger gradients of `I_k^{\mathrm{Gauss}}`. -/
theorem conjWirtingerGrad_starRisInterfGauss :
    let Rbsi := userCovBSk βBk βBSk Rbs Rris w βt βr θt θr
    let Rrsk := userCovRSk βRk βRSk Rr Rris w βt βr θt θr
    Complex.conjWirtingerGrad (fun z : Fin N → ℂ ↦ (starRisInterfGauss βBk βBSk βRk βRSk Rbs Rris
        Rr uBar w ρ σcSq L βt βr z θr k : ℂ)) θt = (fun n ↦ risTildeMatrixGauss βBSk βRSk Rbsi Rbs
        Rrsk Rr Rris (passiveBeamforming βt θt) uBar w ρ σcSq L k .trans n n * (βt n : ℂ)) ∧
    Complex.conjWirtingerGrad (fun z : Fin N → ℂ ↦ (starRisInterfGauss βBk βBSk βRk βRSk Rbs Rris
        Rr uBar w ρ σcSq L βt βr θt z k : ℂ)) θr = (fun n ↦ risTildeMatrixGauss βBSk βRSk Rbsi Rbs
        Rrsk Rr Rris (passiveBeamforming βr θr) uBar w ρ σcSq L k .refl n n * (βr n : ℂ)) := by
  simpa only [modeSelect_trans, modeSelect_refl] using ((starRisInterfGauss_bundle βBk βBSk βRk
    βRSk Rbs Rr uBar w ρ σcSq L βt βr θt θr k hlam hρ hZ hL).2 hRris).2.1
/-- Amplitude real coordinate gradients of `I_k^{\mathrm{Gauss}}`. -/
theorem realCoordGrad_starRisInterfGauss :
    let Rbsi := userCovBSk βBk βBSk Rbs Rris w βt βr θt θr
    let Rrsk := userCovRSk βRk βRSk Rr Rris w βt βr θt θr
    realCoordGrad (fun b : Fin N → ℝ ↦ starRisInterfGauss βBk βBSk βRk βRSk Rbs Rris Rr uBar w ρ
        σcSq L b βr θt θr k) βt = (fun n ↦ 2 * ((risTildeMatrixGauss βBSk βRSk Rbsi Rbs Rrsk Rr
        Rris (passiveBeamforming βt θt) uBar w ρ σcSq L k .trans)ᴴ n n * θt n).re) ∧
    realCoordGrad (fun b : Fin N → ℝ ↦ starRisInterfGauss βBk βBSk βRk βRSk Rbs Rris Rr uBar w ρ
        σcSq L βt b θt θr k) βr = (fun n ↦ 2 * ((risTildeMatrixGauss βBSk βRSk Rbsi Rbs Rrsk Rr
        Rris (passiveBeamforming βr θr) uBar w ρ σcSq L k .refl)ᴴ n n * θr n).re) := by
  simpa only [modeSelect_trans, modeSelect_refl] using ((starRisInterfGauss_bundle βBk βBSk βRk
    βRSk Rbs Rr uBar w ρ σcSq L βt βr θt θr k hlam hρ hZ hL).2 hRris).2.2
/-- Amplitude differentiability of `I_k^{\mathrm{lit}}`. -/
theorem differentiableAt_starRisInterfLiteral_amplitude :
    DifferentiableAt ℝ (fun b : Fin N → ℝ ↦ starRisInterfLiteral βBk βBSk βRk βRSk Rbs Rris Rr
      uBar w ρ σcSq L b βr θt θr k) βt ∧ DifferentiableAt ℝ (fun b : Fin N → ℝ ↦
      starRisInterfLiteral βBk βBSk βRk βRSk Rbs Rris Rr uBar w ρ σcSq L βt b θt θr k) βr :=
  ((starRisInterfLiteral_bundle βBk βBSk βRk βRSk Rbs Rr uBar w ρ σcSq L βt βr θt θr k hlam hρ hZ
    hL).2 hRris).1
/-- Phase conjugate Wirtinger gradients of `I_k^{\mathrm{lit}}`. -/
theorem conjWirtingerGrad_starRisInterfLiteral :
    let Rbsi := userCovBSk βBk βBSk Rbs Rris w βt βr θt θr
    let Rrsk := userCovRSk βRk βRSk Rr Rris w βt βr θt θr
    Complex.conjWirtingerGrad (fun z : Fin N → ℂ ↦ (starRisInterfLiteral βBk βBSk βRk βRSk Rbs
        Rris Rr uBar w ρ σcSq L βt βr z θr k : ℂ)) θt = (fun n ↦ risTildeMatrixLiteral βBSk βRSk
        Rbsi Rbs Rrsk Rr Rris (passiveBeamforming βt θt) uBar w ρ σcSq L k .trans n n *
        (βt n : ℂ)) ∧ Complex.conjWirtingerGrad (fun z : Fin N → ℂ ↦ (starRisInterfLiteral βBk
        βBSk βRk βRSk Rbs Rris Rr uBar w ρ σcSq L βt βr θt z k : ℂ)) θr = (fun n ↦
        risTildeMatrixLiteral βBSk βRSk Rbsi Rbs Rrsk Rr Rris (passiveBeamforming βr θr) uBar w ρ
        σcSq L k .refl n n * (βr n : ℂ)) := by
  simpa only [modeSelect_trans, modeSelect_refl] using ((starRisInterfLiteral_bundle βBk βBSk βRk
    βRSk Rbs Rr uBar w ρ σcSq L βt βr θt θr k hlam hρ hZ hL).2 hRris).2.1
/-- Amplitude real coordinate gradients of `I_k^{\mathrm{lit}}`. -/
theorem realCoordGrad_starRisInterfLiteral :
    let Rbsi := userCovBSk βBk βBSk Rbs Rris w βt βr θt θr
    let Rrsk := userCovRSk βRk βRSk Rr Rris w βt βr θt θr
    realCoordGrad (fun b : Fin N → ℝ ↦ starRisInterfLiteral βBk βBSk βRk βRSk Rbs Rris Rr uBar w ρ
        σcSq L b βr θt θr k) βt = (fun n ↦ 2 * ((risTildeMatrixLiteral βBSk βRSk Rbsi Rbs Rrsk Rr
        Rris (passiveBeamforming βt θt) uBar w ρ σcSq L k .trans)ᴴ n n * θt n).re) ∧
    realCoordGrad (fun b : Fin N → ℝ ↦ starRisInterfLiteral βBk βBSk βRk βRSk Rbs Rris Rr uBar w ρ
        σcSq L βt b θt θr k) βr = (fun n ↦ 2 * ((risTildeMatrixLiteral βBSk βRSk Rbsi Rbs Rrsk Rr
        Rris (passiveBeamforming βr θr) uBar w ρ σcSq L k .refl)ᴴ n n * θr n).re) := by
  simpa only [modeSelect_trans, modeSelect_refl] using ((starRisInterfLiteral_bundle βBk βBSk βRk
    βRSk Rbs Rr uBar w ρ σcSq L βt βr θt θr k hlam hρ hZ hL).2 hRris).2.2
end InterfHermitian
end InterfBundlesAndTheorems

/-! ### 4. Sum-SE Quotient Chain Rules and Composed Proposition 1 Gradients -/

/-- Quotient-logarithm chain rule for `sumSE` along any differentiable complex phase family. -/
theorem conjWirtingerGrad_sumSE_quotient {K N : ℕ} {τc : ℝ} (hτc : τc ≠ 0)
    {S I : Fin K → (Fin N → ℂ) → ℝ} {z : Fin N → ℂ} (hS : ∀ k, DifferentiableAt ℝ (S k) z)
    (hI : ∀ k, DifferentiableAt ℝ (I k) z) (hI_pos : ∀ k, 0 < I k z)
    (hγ_pos : ∀ k, 0 < 1 + S k z / I k z) :
    Complex.conjWirtingerGrad (fun w : Fin N → ℂ ↦ (sumSE τc (fun k ↦ S k w / I k w) : ℂ)) z =
      fun n ↦ ((1 / (τc * Real.log 2) : ℝ) : ℂ) * ∑ k : Fin K, ((I k z : ℂ) *
        Complex.conjWirtingerGrad (fun w ↦ (S k w : ℂ)) z n - (S k z : ℂ) *
        Complex.conjWirtingerGrad (fun w ↦ (I k w : ℂ)) z n) / (((1 + S k z / I k z : ℝ) : ℂ) *
        (I k z : ℂ) ^ 2) := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have htd k : DifferentiableAt ℝ (fun w : Fin N → ℂ ↦ 1 + S k w / I k w) z :=
    (differentiableAt_const (1 : ℝ)).add ((hS k).fun_mul
      ((hasDerivAt_inv (hI_pos k).ne').differentiableAt.comp z (hI k)))
  have hfun : (fun w : Fin N → ℂ ↦ (sumSE τc (fun k ↦ S k w / I k w) : ℂ)) =
      ((1 / (τc * Real.log 2) : ℝ) : ℂ) • ∑ k : Fin K, (fun w ↦ (Real.log (1 + S k w / I k w) :
        ℂ)) := by
    ext w; simp only [sumSE_def, Real.logb, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
      Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_div, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by field_simp [hτc, hlog2]
  ext n; rw [Complex.conjWirtingerGrad_apply, hfun, Complex.coordConjWirtingerDeriv_const_smul,
    smul_eq_mul, Complex.coordConjWirtingerDeriv_def, show (∑ k : Fin K, fun w : Fin N → ℂ ↦
      (Real.log (1 + S k w / I k w) : ℂ)) = fun w ↦ ∑ k : Fin K, (Real.log (1 + S k w / I k w) :
      ℂ) from funext fun _ ↦ Finset.sum_apply .., TauCeti.conjWirtingerDeriv_fun_sum (fun k _ ↦
    ((htd k).log (hγ_pos k).ne').ofReal_comp), sum_apply]; congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_; have hlog_d := Real.hasDerivAt_log (hγ_pos k).ne'
  have hI_ne : ((I k z : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hI_pos k).ne'
  have hγ_ne : ((1 + S k z / I k z : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hγ_pos k).ne'
  have hdiv_d : DifferentiableAt ℝ (fun w : Fin N → ℂ ↦ (S k w : ℂ) / (I k w : ℂ)) z := by
    simpa only [div_eq_mul_inv] using (hS k).ofReal_comp.fun_mul
      ((hI k).ofReal_comp.fun_inv hI_ne)
  rw [← Complex.coordConjWirtingerDeriv_def, Complex.coordConjWirtingerDeriv_ofReal_comp (htd k)
      hlog_d.differentiableAt n, hlog_d.deriv, show (fun w : Fin N → ℂ ↦ ((1 + S k w / I k w : ℝ)
      : ℂ)) = (fun _ ↦ (1 : ℂ)) + fun w ↦ (S k w : ℂ) / (I k w : ℂ) from funext fun _ ↦ by simp,
    Complex.coordConjWirtingerDeriv_add (differentiableAt_const _) hdiv_d n,
    Complex.coordConjWirtingerDeriv_const, zero_add, Complex.coordConjWirtingerDeriv_div
      (hS k).ofReal_comp (hI k).ofReal_comp hI_ne n]
  simp only [Complex.conjWirtingerGrad_apply, Complex.ofReal_inv]; field_simp [hI_ne, hγ_ne]
/-- Quotient-logarithm chain rule for `sumSE` along any differentiable real amplitude family. -/
theorem realCoordGrad_sumSE_quotient {K N : ℕ} {τc : ℝ} (hτc : τc ≠ 0)
    {S I : Fin K → (Fin N → ℝ) → ℝ} {β : Fin N → ℝ} (hS : ∀ k, DifferentiableAt ℝ (S k) β)
    (hI : ∀ k, DifferentiableAt ℝ (I k) β) (hI_pos : ∀ k, 0 < I k β)
    (hγ_pos : ∀ k, 0 < 1 + S k β / I k β) :
    realCoordGrad (fun b : Fin N → ℝ ↦ sumSE τc (fun k ↦ S k b / I k b)) β = fun n ↦
      (1 / (τc * Real.log 2)) * ∑ k : Fin K, (I k β * realCoordGrad (S k) β n - S k β *
        realCoordGrad (I k) β n) / ((1 + S k β / I k β) * I k β ^ 2) := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hterm k : HasFDerivAt (fun b : Fin N → ℝ ↦ Real.log (1 + S k b / I k b)) ((1 + S k β /
      I k β)⁻¹ • (I k β ^ 2)⁻¹ • (I k β • fderiv ℝ (S k) β - S k β • fderiv ℝ (I k) β)) β := by
    have hinv : HasFDerivAt (fun b ↦ (I k b)⁻¹) ((-(I k β ^ 2)⁻¹) • fderiv ℝ (I k) β) β :=
      ((hasFDerivAt_inv (hI_pos k).ne').comp β (hI k).hasFDerivAt).congr_fderiv
        (by ext v; simp [smul_eq_mul, mul_comm])
    have hq : HasFDerivAt (fun b ↦ S k b / I k b) ((I k β ^ 2)⁻¹ • (I k β • fderiv ℝ (S k) β -
        S k β • fderiv ℝ (I k) β)) β := by
      simpa only [div_eq_mul_inv] using ((hS k).hasFDerivAt.fun_mul hinv).congr_fderiv
        (by ext v; simp; field_simp [(hI_pos k).ne']; ring)
    exact (Real.hasDerivAt_log (hγ_pos k).ne').comp_hasFDerivAt β
      (((hasFDerivAt_const (1 : ℝ) β).fun_add hq).congr_fderiv (zero_add _))
  have hfun : (fun b : Fin N → ℝ ↦ sumSE τc (fun k ↦ S k b / I k b)) = fun b ↦
      (1 / (τc * Real.log 2)) * ∑ k : Fin K, Real.log (1 + S k b / I k b) := by
    ext b; simp only [sumSE_def, Real.logb, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by field_simp [hτc, hlog2]
  ext n; rw [realCoordGrad_apply, hfun, ((HasFDerivAt.fun_sum fun k _ ↦ hterm k).const_mul
    _).fderiv]; simp only [FunLike.coe_smul, Pi.smul_apply, sum_apply, sub_apply, smul_eq_mul,
    realCoordGrad_apply]; congr 1
  exact Finset.sum_congr rfl fun k _ ↦ by field_simp [(hI_pos k).ne', (hγ_pos k).ne']
private theorem starRisSumSE_bundle {K M N : ℕ} {Rris : Matrix (Fin N) (Fin N) ℂ}
    (hRris : Rris.IsHermitian) {τc : ℝ} (hτc : τc ≠ 0) (βBk βBSk : Fin K → ℝ)
    (Rbs : Matrix (Fin M) (Fin M) ℂ) (w : Fin K → RisRegion) (βt βr : Fin N → ℝ)
    (θt θr : Fin N → ℂ) {I : Fin K → (Fin N → ℝ) → (Fin N → ℝ) → (Fin N → ℂ) → (Fin N → ℂ) → ℝ}
    {T : Fin K → RisRegion → Matrix (Fin N) (Fin N) ℂ}
    (hIB : ∀ k, RegionGradBundle Rris βt βr θt θr (I k) (T k))
    (hI_pos : ∀ k, 0 < I k βt βr θt θr)
    (hγ_pos : ∀ k, 0 < 1 + starRisSigPower βBk βBSk Rbs Rris w βt βr θt θr k / I k βt βr θt θr) :
    let Rbsi := userCovBSk βBk βBSk Rbs Rris w βt βr θt θr
    let Sk := starRisSigPower βBk βBSk Rbs Rris w βt βr θt θr
    (Complex.conjWirtingerGrad (fun z : Fin N → ℂ ↦ (sumSE τc fun k ↦ starRisSigPower βBk βBSk Rbs
      Rris w βt βr z θr k / I k βt βr z θr : ℂ)) θt = (fun n ↦ ((1 / (τc * Real.log 2) : ℝ) : ℂ) *
      ∑ k : Fin K, ((I k βt βr θt θr : ℂ) * (if w k = .trans then (nuCoeff βBSk Rbsi Rbs k : ℂ) *
      risAuxMatrix Rris (passiveBeamforming βt θt) n n * (βt n : ℂ) else 0) - (Sk k : ℂ) *
      (T k .trans n n * (βt n : ℂ))) / (((1 + Sk k / I k βt βr θt θr : ℝ) : ℂ) *
      (I k βt βr θt θr : ℂ) ^ 2)) ∧
    Complex.conjWirtingerGrad (fun z : Fin N → ℂ ↦ (sumSE τc fun k ↦ starRisSigPower βBk βBSk Rbs
      Rris w βt βr θt z k / I k βt βr θt z : ℂ)) θr = (fun n ↦ ((1 / (τc * Real.log 2) : ℝ) : ℂ) *
      ∑ k : Fin K, ((I k βt βr θt θr : ℂ) * (if w k = .refl then (nuCoeff βBSk Rbsi Rbs k : ℂ) *
      risAuxMatrix Rris (passiveBeamforming βr θr) n n * (βr n : ℂ) else 0) - (Sk k : ℂ) *
      (T k .refl n n * (βr n : ℂ))) / (((1 + Sk k / I k βt βr θt θr : ℝ) : ℂ) *
      (I k βt βr θt θr : ℂ) ^ 2))) ∧
    (realCoordGrad (fun b : Fin N → ℝ ↦ sumSE τc fun k ↦ starRisSigPower βBk βBSk Rbs Rris w b βr
      θt θr k / I k b βr θt θr) βt = (fun n ↦ (1 / (τc * Real.log 2)) * ∑ k : Fin K, (I k βt βr
      θt θr * (if w k = .trans then 2 * nuCoeff βBSk Rbsi Rbs k * ((risAuxMatrix Rris
      (passiveBeamforming βt θt))ᴴ n n * θt n).re else 0) - Sk k * (2 * ((T k .trans)ᴴ n n *
      θt n).re)) / ((1 + Sk k / I k βt βr θt θr) * I k βt βr θt θr ^ 2)) ∧
    realCoordGrad (fun b : Fin N → ℝ ↦ sumSE τc fun k ↦ starRisSigPower βBk βBSk Rbs Rris w βt b
      θt θr k / I k βt b θt θr) βr = (fun n ↦ (1 / (τc * Real.log 2)) * ∑ k : Fin K, (I k βt βr
      θt θr * (if w k = .refl then 2 * nuCoeff βBSk Rbsi Rbs k * ((risAuxMatrix Rris
      (passiveBeamforming βr θr))ᴴ n n * θr n).re else 0) - Sk k * (2 * ((T k .refl)ᴴ n n *
      θr n).re)) / ((1 + Sk k / I k βt βr θt θr) * I k βt βr θt θr ^ 2))) := by
  have hSt k : Complex.conjWirtingerGrad (fun z ↦ (starRisSigPower βBk βBSk Rbs Rris w βt βr z
      θr k : ℂ)) θt = fun n ↦ if w k = .trans then (nuCoeff βBSk (userCovBSk βBk βBSk Rbs Rris w
      βt βr θt θr) Rbs k : ℂ) * risAuxMatrix Rris (passiveBeamforming βt θt) n n * (βt n : ℂ) else
      0 := by rw [conjWirtingerGrad_starRisSigPower_trans hRris]; split_ifs <;> rfl
  have hSr k : Complex.conjWirtingerGrad (fun z ↦ (starRisSigPower βBk βBSk Rbs Rris w βt βr θt
      z k : ℂ)) θr = fun n ↦ if w k = .refl then (nuCoeff βBSk (userCovBSk βBk βBSk Rbs Rris w
      βt βr θt θr) Rbs k : ℂ) * risAuxMatrix Rris (passiveBeamforming βr θr) n n * (βr n : ℂ) else
      0 := by rw [conjWirtingerGrad_starRisSigPower_refl hRris]; split_ifs <;> rfl
  have hBt k : realCoordGrad (fun b ↦ starRisSigPower βBk βBSk Rbs Rris w b βr θt θr k) βt =
      fun n ↦ if w k = .trans then 2 * nuCoeff βBSk (userCovBSk βBk βBSk Rbs Rris w βt βr θt θr)
      Rbs k * ((risAuxMatrix Rris (passiveBeamforming βt θt))ᴴ n n * θt n).re else 0 := by
    rw [realCoordGrad_starRisSigPower_trans hRris]; split_ifs <;> rfl
  have hBr k : realCoordGrad (fun b ↦ starRisSigPower βBk βBSk Rbs Rris w βt b θt θr k) βr =
      fun n ↦ if w k = .refl then 2 * nuCoeff βBSk (userCovBSk βBk βBSk Rbs Rris w βt βr θt θr)
      Rbs k * ((risAuxMatrix Rris (passiveBeamforming βr θr))ᴴ n n * θr n).re else 0 := by
    rw [realCoordGrad_starRisSigPower_refl hRris]; split_ifs <;> rfl
  refine ⟨⟨by rw [conjWirtingerGrad_sumSE_quotient hτc (fun k ↦
      (differentiableAt_starRisSigPower_phase Rris βBk βBSk Rbs w βt βr θt θr k).1) (fun k ↦
      (hIB k).1.1) hI_pos hγ_pos]; simp_rw [hSt, fun k ↦ ((hIB k).2 hRris).2.1.1],
    by rw [conjWirtingerGrad_sumSE_quotient hτc (fun k ↦
      (differentiableAt_starRisSigPower_phase Rris βBk βBSk Rbs w βt βr θt θr k).2) (fun k ↦
      (hIB k).1.2) hI_pos hγ_pos]; simp_rw [hSr, fun k ↦ ((hIB k).2 hRris).2.1.2]⟩,
   ⟨by rw [realCoordGrad_sumSE_quotient hτc (fun k ↦ (differentiableAt_starRisSigPower_amplitude
      hRris βBk βBSk Rbs w βt βr θt θr k).1) (fun k ↦ ((hIB k).2 hRris).1.1) hI_pos hγ_pos]
       simp_rw [hBt, fun k ↦ ((hIB k).2 hRris).2.2.1],
    by rw [realCoordGrad_sumSE_quotient hτc (fun k ↦ (differentiableAt_starRisSigPower_amplitude
      hRris βBk βBSk Rbs w βt βr θt θr k).2) (fun k ↦ ((hIB k).2 hRris).1.2) hI_pos hγ_pos]
       simp_rw [hBr, fun k ↦ ((hIB k).2 hRris).2.2.2]⟩⟩
section SumSEGradients
variable {K M N Q Z : ℕ} {Rris : Matrix (Fin N) (Fin N) ℂ} (hRris : Rris.IsHermitian)
  (τc : ℝ) (βBk βBSk βRk βRSk : Fin K → ℝ) (Rbs : Matrix (Fin M) (Fin M) ℂ)
  (Rr : Matrix (Fin Q) (Fin Q) ℂ) (uBar : Fin Z → Fin Q → ℂ) (w : Fin K → RisRegion)
  (ρ σcSq : ℝ) (L : ℕ) (βt βr : Fin N → ℝ) (θt θr : Fin N → ℂ) (hτc : τc ≠ 0)
  (hlam : normFactor (userCovBSk βBk βBSk Rbs Rris w βt βr θt θr) ≠ 0) (hρ : ρ ≠ 0)
  (hZ : Z ≠ 0) (hL : L ≠ 0)
private theorem starRisSumSEGauss_eq (b₁ b₂ : Fin N → ℝ) (z₁ z₂ : Fin N → ℂ) :
    starRisSumSEGauss τc βBk βBSk βRk βRSk Rbs Rris Rr uBar w ρ σcSq L b₁ b₂ z₁ z₂ = sumSE τc
      fun k ↦ starRisSigPower βBk βBSk Rbs Rris w b₁ b₂ z₁ z₂ k / starRisInterfGauss βBk βBSk βRk
      βRSk Rbs Rris Rr uBar w ρ σcSq L b₁ b₂ z₁ z₂ k := by
  simp only [starRisSumSEGauss_def, commSINRGauss_def, starRisSigPower_def, starRisInterfGauss_def]
private theorem starRisSumSELiteral_eq (b₁ b₂ : Fin N → ℝ) (z₁ z₂ : Fin N → ℂ) :
    starRisSumSELiteral τc βBk βBSk βRk βRSk Rbs Rris Rr uBar w ρ σcSq L b₁ b₂ z₁ z₂ = sumSE τc
      fun k ↦ starRisSigPower βBk βBSk Rbs Rris w b₁ b₂ z₁ z₂ k / starRisInterfLiteral βBk βBSk
      βRk βRSk Rbs Rris Rr uBar w ρ σcSq L b₁ b₂ z₁ z₂ k := by
  simp only [starRisSumSELiteral_def, commSINRLiteral_def, starRisSigPower_def,
    starRisInterfLiteral_def]
include hRris hτc hlam hρ hZ hL
section SumSEGauss
variable (hI_pos : ∀ k, 0 < starRisInterfGauss βBk βBSk βRk βRSk Rbs Rris Rr uBar w ρ σcSq L
    βt βr θt θr k)
  (hγ_pos : ∀ k, 0 < 1 + starRisSigPower βBk βBSk Rbs Rris w βt βr θt θr k /
    starRisInterfGauss βBk βBSk βRk βRSk Rbs Rris Rr uBar w ρ σcSq L βt βr θt θr k)
include hI_pos hγ_pos
/-- Prop 1 (`\label{LemmaGradients}`): `θ`-Wirtinger gradients of `starRisSumSEGauss`. -/
theorem conjWirtingerGrad_starRisSumSEGauss :
    let Rbsi := userCovBSk βBk βBSk Rbs Rris w βt βr θt θr
    let Rrsk := userCovRSk βRk βRSk Rr Rris w βt βr θt θr
    let Sk := starRisSigPower βBk βBSk Rbs Rris w βt βr θt θr
    let Ik := starRisInterfGauss βBk βBSk βRk βRSk Rbs Rris Rr uBar w ρ σcSq L βt βr θt θr
    Complex.conjWirtingerGrad (fun z : Fin N → ℂ ↦ (starRisSumSEGauss τc βBk βBSk βRk βRSk Rbs
        Rris Rr uBar w ρ σcSq L βt βr z θr : ℂ)) θt = (fun n ↦ ((1 / (τc * Real.log 2) : ℝ) : ℂ) *
        ∑ k : Fin K, ((Ik k : ℂ) * (if w k = .trans then (nuCoeff βBSk Rbsi Rbs k : ℂ) *
        risAuxMatrix Rris (passiveBeamforming βt θt) n n * (βt n : ℂ) else 0) - (Sk k : ℂ) *
        (risTildeMatrixGauss βBSk βRSk Rbsi Rbs Rrsk Rr Rris (passiveBeamforming βt θt) uBar w ρ
        σcSq L k .trans n n * (βt n : ℂ))) / (((1 + Sk k / Ik k : ℝ) : ℂ) * (Ik k : ℂ) ^ 2)) ∧
    Complex.conjWirtingerGrad (fun z : Fin N → ℂ ↦ (starRisSumSEGauss τc βBk βBSk βRk βRSk Rbs
        Rris Rr uBar w ρ σcSq L βt βr θt z : ℂ)) θr = (fun n ↦ ((1 / (τc * Real.log 2) : ℝ) : ℂ) *
        ∑ k : Fin K, ((Ik k : ℂ) * (if w k = .refl then (nuCoeff βBSk Rbsi Rbs k : ℂ) *
        risAuxMatrix Rris (passiveBeamforming βr θr) n n * (βr n : ℂ) else 0) - (Sk k : ℂ) *
        (risTildeMatrixGauss βBSk βRSk Rbsi Rbs Rrsk Rr Rris (passiveBeamforming βr θr) uBar w ρ
        σcSq L k .refl n n * (βr n : ℂ))) / (((1 + Sk k / Ik k : ℝ) : ℂ) * (Ik k : ℂ) ^ 2)) := by
  simp_rw [starRisSumSEGauss_eq]
  simpa only [modeSelect_trans, modeSelect_refl] using (starRisSumSE_bundle hRris hτc βBk βBSk Rbs
    w βt βr θt θr (fun k ↦ starRisInterfGauss_bundle βBk βBSk βRk βRSk Rbs Rr uBar w ρ σcSq L βt
      βr θt θr k hlam hρ hZ hL) hI_pos hγ_pos).1
/-- Prop 1 (`\label{LemmaGradients}`): `β`-coordinate gradients of `starRisSumSEGauss`. -/
theorem realCoordGrad_starRisSumSEGauss :
    let Rbsi := userCovBSk βBk βBSk Rbs Rris w βt βr θt θr
    let Rrsk := userCovRSk βRk βRSk Rr Rris w βt βr θt θr
    let Sk := starRisSigPower βBk βBSk Rbs Rris w βt βr θt θr
    let Ik := starRisInterfGauss βBk βBSk βRk βRSk Rbs Rris Rr uBar w ρ σcSq L βt βr θt θr
    realCoordGrad (fun b : Fin N → ℝ ↦ starRisSumSEGauss τc βBk βBSk βRk βRSk Rbs Rris Rr uBar w
        ρ σcSq L b βr θt θr) βt = (fun n ↦ (1 / (τc * Real.log 2)) * ∑ k : Fin K, (Ik k *
        (if w k = .trans then 2 * nuCoeff βBSk Rbsi Rbs k * ((risAuxMatrix Rris
          (passiveBeamforming βt θt))ᴴ n n * θt n).re else 0) - Sk k * (2 * ((risTildeMatrixGauss
          βBSk βRSk Rbsi Rbs Rrsk Rr Rris (passiveBeamforming βt θt) uBar w ρ σcSq L k .trans)ᴴ n
          n * θt n).re)) / ((1 + Sk k / Ik k) * Ik k ^ 2)) ∧
    realCoordGrad (fun b : Fin N → ℝ ↦ starRisSumSEGauss τc βBk βBSk βRk βRSk Rbs Rris Rr uBar w
        ρ σcSq L βt b θt θr) βr = (fun n ↦ (1 / (τc * Real.log 2)) * ∑ k : Fin K, (Ik k *
        (if w k = .refl then 2 * nuCoeff βBSk Rbsi Rbs k * ((risAuxMatrix Rris
          (passiveBeamforming βr θr))ᴴ n n * θr n).re else 0) - Sk k * (2 * ((risTildeMatrixGauss
          βBSk βRSk Rbsi Rbs Rrsk Rr Rris (passiveBeamforming βr θr) uBar w ρ σcSq L k .refl)ᴴ n n
          * θr n).re)) / ((1 + Sk k / Ik k) * Ik k ^ 2)) := by
  simp_rw [starRisSumSEGauss_eq]
  simpa only [modeSelect_trans, modeSelect_refl] using (starRisSumSE_bundle hRris hτc βBk βBSk Rbs
    w βt βr θt θr (fun k ↦ starRisInterfGauss_bundle βBk βBSk βRk βRSk Rbs Rr uBar w ρ σcSq L βt
      βr θt θr k hlam hρ hZ hL) hI_pos hγ_pos).2
end SumSEGauss
section SumSELit
variable (hI_pos : ∀ k, 0 < starRisInterfLiteral βBk βBSk βRk βRSk Rbs Rris Rr uBar w ρ σcSq L
    βt βr θt θr k)
  (hγ_pos : ∀ k, 0 < 1 + starRisSigPower βBk βBSk Rbs Rris w βt βr θt θr k /
    starRisInterfLiteral βBk βBSk βRk βRSk Rbs Rris Rr uBar w ρ σcSq L βt βr θt θr k)
include hI_pos hγ_pos
/-- Prop 1 (`\label{LemmaGradients}`): `θ`-Wirtinger gradients of `starRisSumSELiteral`. -/
theorem conjWirtingerGrad_starRisSumSELiteral :
    let Rbsi := userCovBSk βBk βBSk Rbs Rris w βt βr θt θr
    let Rrsk := userCovRSk βRk βRSk Rr Rris w βt βr θt θr
    let Sk := starRisSigPower βBk βBSk Rbs Rris w βt βr θt θr
    let Ik := starRisInterfLiteral βBk βBSk βRk βRSk Rbs Rris Rr uBar w ρ σcSq L βt βr θt θr
    Complex.conjWirtingerGrad (fun z : Fin N → ℂ ↦ (starRisSumSELiteral τc βBk βBSk βRk βRSk Rbs
        Rris Rr uBar w ρ σcSq L βt βr z θr : ℂ)) θt = (fun n ↦ ((1 / (τc * Real.log 2) : ℝ) : ℂ) *
        ∑ k : Fin K, ((Ik k : ℂ) * (if w k = .trans then (nuCoeff βBSk Rbsi Rbs k : ℂ) *
        risAuxMatrix Rris (passiveBeamforming βt θt) n n * (βt n : ℂ) else 0) - (Sk k : ℂ) *
        (risTildeMatrixLiteral βBSk βRSk Rbsi Rbs Rrsk Rr Rris (passiveBeamforming βt θt) uBar w ρ
        σcSq L k .trans n n * (βt n : ℂ))) / (((1 + Sk k / Ik k : ℝ) : ℂ) * (Ik k : ℂ) ^ 2)) ∧
    Complex.conjWirtingerGrad (fun z : Fin N → ℂ ↦ (starRisSumSELiteral τc βBk βBSk βRk βRSk Rbs
        Rris Rr uBar w ρ σcSq L βt βr θt z : ℂ)) θr = (fun n ↦ ((1 / (τc * Real.log 2) : ℝ) : ℂ) *
        ∑ k : Fin K, ((Ik k : ℂ) * (if w k = .refl then (nuCoeff βBSk Rbsi Rbs k : ℂ) *
        risAuxMatrix Rris (passiveBeamforming βr θr) n n * (βr n : ℂ) else 0) - (Sk k : ℂ) *
        (risTildeMatrixLiteral βBSk βRSk Rbsi Rbs Rrsk Rr Rris (passiveBeamforming βr θr) uBar w ρ
        σcSq L k .refl n n * (βr n : ℂ))) / (((1 + Sk k / Ik k : ℝ) : ℂ) * (Ik k : ℂ) ^ 2)) := by
  simp_rw [starRisSumSELiteral_eq]
  simpa only [modeSelect_trans, modeSelect_refl] using (starRisSumSE_bundle hRris hτc βBk βBSk Rbs
    w βt βr θt θr (fun k ↦ starRisInterfLiteral_bundle βBk βBSk βRk βRSk Rbs Rr uBar w ρ σcSq L
      βt βr θt θr k hlam hρ hZ hL) hI_pos hγ_pos).1
/-- Prop 1 (`\label{LemmaGradients}`): `β`-coordinate gradients of `starRisSumSELiteral`. -/
theorem realCoordGrad_starRisSumSELiteral :
    let Rbsi := userCovBSk βBk βBSk Rbs Rris w βt βr θt θr
    let Rrsk := userCovRSk βRk βRSk Rr Rris w βt βr θt θr
    let Sk := starRisSigPower βBk βBSk Rbs Rris w βt βr θt θr
    let Ik := starRisInterfLiteral βBk βBSk βRk βRSk Rbs Rris Rr uBar w ρ σcSq L βt βr θt θr
    realCoordGrad (fun b : Fin N → ℝ ↦ starRisSumSELiteral τc βBk βBSk βRk βRSk Rbs Rris Rr uBar w
        ρ σcSq L b βr θt θr) βt = (fun n ↦ (1 / (τc * Real.log 2)) * ∑ k : Fin K, (Ik k *
        (if w k = .trans then 2 * nuCoeff βBSk Rbsi Rbs k * ((risAuxMatrix Rris
          (passiveBeamforming βt θt))ᴴ n n * θt n).re else 0) - Sk k * (2 * ((risTildeMatrixLiteral
          βBSk βRSk Rbsi Rbs Rrsk Rr Rris (passiveBeamforming βt θt) uBar w ρ σcSq L k .trans)ᴴ n
          n * θt n).re)) / ((1 + Sk k / Ik k) * Ik k ^ 2)) ∧
    realCoordGrad (fun b : Fin N → ℝ ↦ starRisSumSELiteral τc βBk βBSk βRk βRSk Rbs Rris Rr uBar w
        ρ σcSq L βt b θt θr) βr = (fun n ↦ (1 / (τc * Real.log 2)) * ∑ k : Fin K, (Ik k *
        (if w k = .refl then 2 * nuCoeff βBSk Rbsi Rbs k * ((risAuxMatrix Rris
          (passiveBeamforming βr θr))ᴴ n n * θr n).re else 0) - Sk k * (2 * ((risTildeMatrixLiteral
          βBSk βRSk Rbsi Rbs Rrsk Rr Rris (passiveBeamforming βr θr) uBar w ρ σcSq L k .refl)ᴴ n n
          * θr n).re)) / ((1 + Sk k / Ik k) * Ik k ^ 2)) := by
  simp_rw [starRisSumSELiteral_eq]
  simpa only [modeSelect_trans, modeSelect_refl] using (starRisSumSE_bundle hRris hτc βBk βBSk Rbs
    w βt βr θt θr (fun k ↦ starRisInterfLiteral_bundle βBk βBSk βRk βRSk Rbs Rr uBar w ρ σcSq L
      βt βr θt θr k hlam hρ hZ hL) hI_pos hγ_pos).2
end SumSELit
end SumSEGradients
end
end Papers.arxiv_2404_16394
