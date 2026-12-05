module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giacomo Albi, Sara Bicego, Dante Kalise,
   "Control of high-dimensional collective dynamics by deep neural feedback laws and kinetic
   modelling", arXiv:2404.02825 (v2, 2025-07-14), https://arxiv.org/abs/2404.02825v2. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2404_02825.BinaryDynamics

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Asymptotic Monte Carlo Splitting and Symmetric Nanbu Schemes

Formalization of Section 3 and Appendix B (`alg:pseudoDSMC`) of Giacomo Albi, Sara Bicego, and
Dante Kalise, *Control of high-dimensional collective dynamics by deep neural feedback laws and
kinetic modelling* (`arXiv:2404.02825v2`, `2025-07-14`), over `PhaseSpace`, `binaryPostVel`,
`boltzmannGain`, `boltzmannOp`, `fullStateBinaryStep`, and `constBinaryVelEquiv` under standard
Lean axioms.

## Main declarations

- **Free transport**: `freeTransportEquiv`, `hasDerivAt_comp_freeTransportEquiv`,
  `hasDerivAt_transportPushforward`, `det_freeTransportEquiv`,
  `measurePreserving_freeTransportEquiv`, `transportPushforward`,
  `integral_transportPushforward_eq`.
- **Boltzmann splitting & Forward Euler preservation**: `boltzmannLoss_eq_totalMass_mul`,
  `inv_eps_mul_boltzmannOp_eq`, `integral_boltzmannGain_eq`, `integral_boltzmannGain_eq_one`,
  `eulerBoltzmannStep`, `eulerBoltzmannStep_eq_forward_euler`, `eulerBoltzmannStep_nonneg`,
  `integral_eulerBoltzmannStep_eq_one`, `eulerBoltzmannStep_isProbDensity`,
  `eulerBoltzmannStep_self`.
- **Symmetric Nanbu DSMC**: `binaryEulerPair`, `pairingPartner`, `nanbuInteractionStep`,
  `nanbuTransportStep`, `nanbuAlgBStep`, `nanbuFullStateStep`, `binaryEulerPair_sum_vel`,
  `binaryEulerPair_sq_dist_eq`, `meanVelocity_nanbuAlgBStep`, `meanVelocity_nanbuFullStateStep`,
  `velocityVariance_nanbuAlgBStep_eq`, `velocityVariance_nanbuAlgBStep_le`,
  `velocityVariance_nanbuFullStateStep_le`.
- **Witnesses**: `witness_constBinary_eulerBoltzmannStep`, `meanVelocity_witnessNanbu4_eq`,
  `velocityVariance_witnessNanbu4_strict_decay`.

## Source correspondence

In `main.tex`:
- Section 3 (`lines 398–459`): `\eqref{splitting}`, `\eqref{transport}`, `\eqref{interaction}`,
  `\eqref{f_evolution}`, `\eqref{binary_euler}`.
- Appendix B (`lines 1305–1323`): `alg:pseudoDSMC` split and simultaneous full-state schemes.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Set
open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2404_02825

/-! ### Section 1: Transport–interaction splitting and free transport -/

section FreeTransport
variable {d : ℕ}

/-- Free-transport shear equivalence `(x, v) ↦ (x + Δt • v, v)` (`\eqref{splitting}`,
`\eqref{transport}`). -/
noncomputable def freeTransportEquiv (Δt : ℝ) : PhaseSpace d ≃L[ℝ] PhaseSpace d where
  toFun z := (z.1 + Δt • z.2, z.2)
  invFun z := (z.1 - Δt • z.2, z.2)
  map_add' z w := Prod.ext (by simp [smul_add]; abel) rfl
  map_smul' r z := Prod.ext (by simp [smul_add, smul_comm r Δt z.2]) rfl
  left_inv z := Prod.ext (by simp) rfl
  right_inv z := Prod.ext (by simp) rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

@[simp, grind =] lemma freeTransportEquiv_apply (Δt : ℝ) (z : PhaseSpace d) :
    freeTransportEquiv Δt z = (z.1 + Δt • z.2, z.2) := rfl
@[simp, grind =] lemma freeTransportEquiv_symm_apply (Δt : ℝ) (z : PhaseSpace d) :
    (freeTransportEquiv Δt).symm z = (z.1 - Δt • z.2, z.2) := rfl
lemma freeTransportEquiv_zero (z : PhaseSpace d) : freeTransportEquiv 0 z = z := by simp
lemma freeTransportEquiv_comp (Δt₁ Δt₂ : ℝ) (z : PhaseSpace d) :
    freeTransportEquiv Δt₂ (freeTransportEquiv Δt₁ z) = freeTransportEquiv (Δt₁ + Δt₂) z := by
  ext i <;> simp [add_smul]; abel
lemma freeTransportEquiv_symm_eq (Δt : ℝ) (z : PhaseSpace d) :
    (freeTransportEquiv Δt).symm z = freeTransportEquiv (-Δt) z := by
  ext i <;> simp [sub_eq_add_neg, neg_smul]

/-- Directional derivative along free-transport characteristics (`\eqref{transport}`). -/
theorem hasDerivAt_comp_freeTransportEquiv {f : PhaseSpace d → ℝ}
    {x v : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hf : DifferentiableAt ℝ f (freeTransportEquiv t (x, v))) :
    HasDerivAt (fun τ ↦ f (freeTransportEquiv τ (x, v)))
      (fderiv ℝ (fun x' ↦ f (x', v)) (x + t • v) v) t := by
  have hx : HasDerivAt (fun τ ↦ x + τ • v) v t := by
    have h0 : HasDerivAt (fun τ ↦ x + τ • v) ((1 : ℝ) • v) t :=
      ((hasDerivAt_id t).smul_const v).const_add x
    rwa [one_smul] at h0
  have hinl : HasFDerivAt (fun x' : EuclideanSpace ℝ (Fin d) ↦ f (x', v))
      ((fderiv ℝ f (x + t • v, v)).comp (ContinuousLinearMap.inl ℝ _ _)) (x + t • v) :=
    hf.hasFDerivAt.comp (x + t • v)
      ((hasFDerivAt_id (x + t • v)).prodMk (hasFDerivAt_const v (x + t • v)))
  rw [hinl.fderiv]
  convert hf.hasFDerivAt.comp_hasDerivAt t (hx.prodMk (hasDerivAt_const t v)) using 1
  · rfl
  · simp [ContinuousLinearMap.inl_apply]

/-- Transport PDE derivative along backward characteristics (`\eqref{splitting}`):
$\partial_t \tilde f + v \cdot \nabla_x \tilde f = 0$ for $\tilde f(t, z) = f(\Phi_t^{-1}(z))$. -/
theorem hasDerivAt_transportPushforward {f : PhaseSpace d → ℝ}
    {x v : EuclideanSpace ℝ (Fin d)} {t : ℝ}
    (hf : DifferentiableAt ℝ f ((freeTransportEquiv t).symm (x, v))) :
    HasDerivAt (fun τ ↦ f ((freeTransportEquiv τ).symm (x, v)))
      (-fderiv ℝ (fun x' ↦ f (x', v)) (x - t • v) v) t := by
  have hf' : DifferentiableAt ℝ f (freeTransportEquiv (-t) (x, v)) := by
    rwa [← freeTransportEquiv_symm_eq]
  have hc := (hasDerivAt_comp_freeTransportEquiv hf').comp t (hasDerivAt_neg t)
  simp only [Function.comp_def, ← freeTransportEquiv_symm_eq, mul_neg, mul_one] at hc
  rwa [show x + (-t) • v = x - t • v by module] at hc

/-- Unit determinant of `freeTransportEquiv Δt`. -/
theorem det_freeTransportEquiv (Δt : ℝ) :
    LinearMap.det (freeTransportEquiv (d := d) Δt : PhaseSpace d →ₗ[ℝ] PhaseSpace d) = 1 := by
  let M : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ :=
    Matrix.fromBlocks (1 : Matrix (Fin d) (Fin d) ℝ) (Δt • (1 : Matrix (Fin d) (Fin d) ℝ)) 0 1
  have hconj : (phaseVecEquiv d : PhaseSpace d →ₗ[ℝ] (Fin d ⊕ Fin d → ℝ)) ∘ₗ
        (freeTransportEquiv (d := d) Δt : PhaseSpace d →ₗ[ℝ] PhaseSpace d) ∘ₗ
        ((phaseVecEquiv d).symm : (Fin d ⊕ Fin d → ℝ) →ₗ[ℝ] PhaseSpace d) = Matrix.toLin' M := by
    apply LinearMap.ext; intro w
    change phaseVecEquiv d (freeTransportEquiv Δt ((phaseVecEquiv d).symm w)) = M *ᵥ w
    have hw : w = Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr) := by ext x; cases x <;> rfl
    conv_rhs => rw [hw]
    simp only [M, Matrix.fromBlocks_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      Matrix.zero_mulVec, zero_add, phaseVecEquiv_symm_apply, freeTransportEquiv_apply,
      phaseVecEquiv_apply]
    ext x; cases x <;> simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [← LinearMap.det_conj _ (phaseVecEquiv d), hconj, LinearMap.det_toLin']
  simp [M, Matrix.det_fromBlocks_zero₂₁]

/-- Unit Jacobian determinant of `freeTransportEquiv Δt` at every point `z`. -/
theorem det_fderiv_freeTransportEquiv (Δt : ℝ) (z : PhaseSpace d) :
    (fderiv ℝ (freeTransportEquiv (d := d) Δt) z).det = 1 := by
  rw [(freeTransportEquiv (d := d) Δt).hasFDerivAt.fderiv]; exact det_freeTransportEquiv Δt

/-- Free transport `freeTransportEquiv Δt` preserves Lebesgue measure on `PhaseSpace d`. -/
theorem measurePreserving_freeTransportEquiv (Δt : ℝ) :
    MeasurePreserving (freeTransportEquiv (d := d) Δt) volume volume := by
  refine ⟨(freeTransportEquiv (d := d) Δt).continuous.measurable, ?_⟩
  have hHaar : (volume : Measure (PhaseSpace d)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure volume volume
  let f : PhaseSpace d →ₗ[ℝ] PhaseSpace d := freeTransportEquiv (d := d) Δt
  have hdet : LinearMap.det f = 1 := det_freeTransportEquiv Δt
  simpa [f, hdet] using Measure.map_linearMap_addHaar_eq_smul_addHaar
    (μ := (volume : Measure (PhaseSpace d))) (f := f) (by rw [hdet]; exact one_ne_zero)

/-- Inverse free transport `(freeTransportEquiv Δt).symm` preserves Lebesgue measure. -/
theorem measurePreserving_freeTransportEquiv_symm (Δt : ℝ) :
    MeasurePreserving (freeTransportEquiv (d := d) Δt).symm volume volume := by
  rw [show ((freeTransportEquiv (d := d) Δt).symm : PhaseSpace d → PhaseSpace d) =
    freeTransportEquiv (-Δt) from funext (freeTransportEquiv_symm_eq Δt)]
  exact measurePreserving_freeTransportEquiv (-Δt)

/-- Density pushforward under free transport: `(x, v) ↦ f (x - Δt • v, v)`. -/
noncomputable def transportPushforward (Δt : ℝ) (f : PhaseSpace d → ℝ) (z : PhaseSpace d) : ℝ :=
  f ((freeTransportEquiv Δt).symm z)
theorem transportPushforward_def (Δt : ℝ) (f : PhaseSpace d → ℝ) :
    transportPushforward Δt f = fun z ↦ f ((freeTransportEquiv Δt).symm z) := rfl
@[simp, grind =] lemma transportPushforward_apply (Δt : ℝ) (f : PhaseSpace d → ℝ)
    (z : PhaseSpace d) : transportPushforward Δt f z = f ((freeTransportEquiv Δt).symm z) := rfl

lemma transportPushforward_nonneg (Δt : ℝ) {f : PhaseSpace d → ℝ} (hf : ∀ z, 0 ≤ f z)
    (z : PhaseSpace d) : 0 ≤ transportPushforward Δt f z := hf _

lemma integrable_transportPushforward (Δt : ℝ) {f : PhaseSpace d → ℝ} (hf : Integrable f) :
    Integrable (transportPushforward Δt f) :=
  ((measurePreserving_freeTransportEquiv_symm (d := d) Δt).integrable_comp_emb
    (freeTransportEquiv Δt).symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding).mpr hf

/-- Mass conservation under free transport (`\eqref{splitting}`). -/
theorem integral_transportPushforward_eq (Δt : ℝ) (f : PhaseSpace d → ℝ) :
    (∫ z : PhaseSpace d, transportPushforward Δt f z) = ∫ z : PhaseSpace d, f z :=
  (measurePreserving_freeTransportEquiv_symm (d := d) Δt).integral_comp
    (freeTransportEquiv Δt).symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding f

end FreeTransport

/-! ### Section 2: Gain–loss Forward Euler scheme and probability density preservation -/

section EulerBoltzmann
variable {d : ℕ}
variable (Ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
  (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ≃
    (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))

/-- The Boltzmann loss operator factors as total mass times `f` (`\eqref{interaction}`). -/
theorem boltzmannLoss_eq_totalMass_mul (f : PhaseSpace d → ℝ) (z : PhaseSpace d) :
    boltzmannLoss f z = (∫ z_star : PhaseSpace d, f z_star) * f z := by
  rw [boltzmannLoss_apply, integral_const_mul, mul_comm]

/-- For unit-mass `f`, `\eqref{interaction}` reduces to $\varepsilon^{-1}(\mathcal{Q}^+ - f)$. -/
theorem inv_eps_mul_boltzmannOp_eq {f : PhaseSpace d → ℝ}
    (hMass : ∫ z_star : PhaseSpace d, f z_star = 1) (ε : ℝ) (z : PhaseSpace d) :
    (1 / ε) * boltzmannOp Ψ f z = (1 / ε) * (boltzmannGain Ψ f z - f z) := by
  rw [boltzmannOp_apply, boltzmannLoss_eq_totalMass_mul, hMass, one_mul]

/-- The Boltzmann gain operator preserves pointwise nonnegativity. -/
lemma boltzmannGain_nonneg {f : PhaseSpace d → ℝ} (hf : ∀ z, 0 ≤ f z) (z : PhaseSpace d) :
    0 ≤ boltzmannGain Ψ f z := by
  rw [boltzmannGain_apply]; refine integral_nonneg fun _ ↦ ?_; dsimp only
  exact mul_nonneg (mul_nonneg (inv_nonneg.mpr (abs_nonneg _)) (hf _)) (hf _)

/-- Integrability of `boltzmannGain Ψ f` from two-particle gain-kernel integrability. -/
lemma integrable_boltzmannGain {f : PhaseSpace d → ℝ}
    (hGain : Integrable (fun p : PhaseSpace d × PhaseSpace d ↦
      let pre := (Ψ p.1.1 p.2.1).symm (p.1.2, p.2.2)
      |(fderiv ℝ (Ψ p.1.1 p.2.1) (pre.1, pre.2)).det|⁻¹ * f (p.1.1, pre.1) * f (p.2.1, pre.2))) :
    Integrable (boltzmannGain Ψ f) := by
  have hGain' : Integrable (fun p : PhaseSpace d × PhaseSpace d ↦
      let pre := (Ψ p.1.1 p.2.1).symm (p.1.2, p.2.2)
      |(fderiv ℝ (Ψ p.1.1 p.2.1) (pre.1, pre.2)).det|⁻¹ * f (p.1.1, pre.1) * f (p.2.1, pre.2))
      (volume.prod volume) := by rwa [← Measure.volume_eq_prod]
  rw [boltzmannGain_def]; exact hGain'.integral_prod_left

private noncomputable def phaseMidSwapEquiv (d : ℕ) : (PhaseSpace d × PhaseSpace d) ≃ᵐ
    ((EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :=
  MeasurableEquiv.prodAssoc.trans (((MeasurableEquiv.refl _).prodCongr
    MeasurableEquiv.prodComm).trans (((MeasurableEquiv.refl _).prodCongr
      MeasurableEquiv.prodAssoc).trans (MeasurableEquiv.prodAssoc.symm.trans
        ((MeasurableEquiv.refl _).prodCongr MeasurableEquiv.prodComm))))

private lemma measurePreserving_phaseMidSwap (d : ℕ) :
    MeasurePreserving (phaseMidSwapEquiv d) volume volume := by
  have hp : ∀ {α β γ : Type} [MeasureSpace α] [MeasureSpace β] [MeasureSpace γ]
      [SigmaFinite (volume : Measure α)] [SigmaFinite (volume : Measure β)]
      [SigmaFinite (volume : Measure γ)] {e : β ≃ᵐ γ}, MeasurePreserving e volume volume →
      MeasurePreserving ((MeasurableEquiv.refl α).prodCongr e) volume volume := by
    intro α β γ _ _ _ _ _ _ e he
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
    exact (MeasurePreserving.id volume).prod he
  exact (hp (α := PhaseSpace d) (e := (MeasurableEquiv.prodComm : PhaseSpace d ≃ᵐ PhaseSpace d))
      Measure.measurePreserving_swap).comp
    (volume_preserving_prodAssoc.symm.comp
      ((hp (α := EuclideanSpace ℝ (Fin d))
          (e := (MeasurableEquiv.prodAssoc : PhaseSpace d × EuclideanSpace ℝ (Fin d) ≃ᵐ _))
          volume_preserving_prodAssoc).comp
        ((hp (α := EuclideanSpace ℝ (Fin d))
            (e := (MeasurableEquiv.prodComm : EuclideanSpace ℝ (Fin d) × PhaseSpace d ≃ᵐ _))
            Measure.measurePreserving_swap).comp volume_preserving_prodAssoc)))

/-- Total mass of `boltzmannGain Ψ f` equals $(\int f)^2$ when `Ψ x x_*` is an everywhere
differentiable equivalence with nonvanishing Jacobian determinant. -/
theorem integral_boltzmannGain_eq {f : PhaseSpace d → ℝ}
    (hDiff : ∀ x x_star p, DifferentiableAt ℝ (Ψ x x_star) p)
    (hDet : ∀ x x_star p, (fderiv ℝ (Ψ x x_star) p).det ≠ 0)
    (hGain : Integrable (fun p : PhaseSpace d × PhaseSpace d ↦
      let pre := (Ψ p.1.1 p.2.1).symm (p.1.2, p.2.2)
      |(fderiv ℝ (Ψ p.1.1 p.2.1) (pre.1, pre.2)).det|⁻¹ * f (p.1.1, pre.1) * f (p.2.1, pre.2)))
    (hf : Integrable f) :
    (∫ z : PhaseSpace d, boltzmannGain Ψ f z) = (∫ z : PhaseSpace d, f z) ^ 2 := by
  let mp := measurePreserving_phaseMidSwap d
  let G : PhaseSpace d × PhaseSpace d → ℝ := fun p ↦
    let pre := (Ψ p.1.1 p.2.1).symm (p.1.2, p.2.2)
    |(fderiv ℝ (Ψ p.1.1 p.2.1) (pre.1, pre.2)).det|⁻¹ * f (p.1.1, pre.1) * f (p.2.1, pre.2)
  let W : PhaseSpace d × PhaseSpace d → ℝ := fun p ↦ f p.1 * f p.2
  have hGain' : Integrable G (volume.prod volume) := by rwa [← Measure.volume_eq_prod]
  have hW : Integrable W := by rw [Measure.volume_eq_prod]; exact hf.mul_prod hf
  have hG_reord : Integrable (fun q ↦ G ((phaseMidSwapEquiv d).symm q)) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (mp.symm.integrable_comp_emb (phaseMidSwapEquiv d).symm.measurableEmbedding).mpr hGain
  have hW_reord : Integrable (fun q ↦ W ((phaseMidSwapEquiv d).symm q)) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (mp.symm.integrable_comp_emb (phaseMidSwapEquiv d).symm.measurableEmbedding).mpr hW
  have hCov (x x_star : EuclideanSpace ℝ (Fin d)) :
      (∫ qv : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        G ((phaseMidSwapEquiv d).symm ((x, x_star), qv))) =
      ∫ pv : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        W ((phaseMidSwapEquiv d).symm ((x, x_star), pv)) := by
    have hHaar : (volume : Measure (EuclideanSpace ℝ (Fin d) ×
        EuclideanSpace ℝ (Fin d))).IsAddHaarMeasure :=
      Measure.prod.instIsAddHaarMeasure volume volume
    have hcov := integral_image_eq_integral_abs_det_fderiv_smul
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))))
      MeasurableSet.univ (fun pv _ ↦ (hDiff x x_star pv).hasFDerivAt.hasFDerivWithinAt)
      (Ψ x x_star).injective.injOn (fun qv ↦ G ((phaseMidSwapEquiv d).symm ((x, x_star), qv)))
    rw [Set.image_univ_of_surjective (Ψ x x_star).surjective, setIntegral_univ, setIntegral_univ]
      at hcov
    rw [hcov]; refine integral_congr_ae (Filter.Eventually.of_forall fun pv ↦ ?_)
    have hsymm_q : ∀ y : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
        (phaseMidSwapEquiv d).symm ((x, x_star), y) = ((x, y.1), (x_star, y.2)) := fun _ ↦ rfl
    dsimp only [G, W]; simp only [smul_eq_mul, hsymm_q, (Ψ x x_star).symm_apply_apply]
    rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ (abs_ne_zero.mpr (hDet x x_star pv)), one_mul]
  calc (∫ z : PhaseSpace d, boltzmannGain Ψ f z)
      = ∫ p : PhaseSpace d × PhaseSpace d, G p := (integral_prod G hGain').symm
    _ = ∫ q, G ((phaseMidSwapEquiv d).symm q) :=
        (mp.symm.integral_comp (phaseMidSwapEquiv d).symm.measurableEmbedding G).symm
    _ = ∫ xx, ∫ qv, G ((phaseMidSwapEquiv d).symm (xx, qv)) := integral_prod _ hG_reord
    _ = ∫ xx, ∫ pv, W ((phaseMidSwapEquiv d).symm (xx, pv)) := by simp_rw [hCov]
    _ = ∫ q, W ((phaseMidSwapEquiv d).symm q) := (integral_prod _ hW_reord).symm
    _ = ∫ p : PhaseSpace d × PhaseSpace d, W p :=
        mp.symm.integral_comp (phaseMidSwapEquiv d).symm.measurableEmbedding W
    _ = (∫ z : PhaseSpace d, f z) ^ 2 := by
      rw [sq, Measure.volume_eq_prod]; exact integral_prod_mul f f

/-- Unit-mass preservation for `boltzmannGain`: if `∫ f = 1`, then `∫ boltzmannGain Ψ f = 1`. -/
theorem integral_boltzmannGain_eq_one {f : PhaseSpace d → ℝ}
    (hDiff : ∀ x x_star p, DifferentiableAt ℝ (Ψ x x_star) p)
    (hDet : ∀ x x_star p, (fderiv ℝ (Ψ x x_star) p).det ≠ 0)
    (hGain : Integrable (fun p : PhaseSpace d × PhaseSpace d ↦
      let pre := (Ψ p.1.1 p.2.1).symm (p.1.2, p.2.2)
      |(fderiv ℝ (Ψ p.1.1 p.2.1) (pre.1, pre.2)).det|⁻¹ * f (p.1.1, pre.1) * f (p.2.1, pre.2)))
    (hf : Integrable f) (hMass : ∫ z : PhaseSpace d, f z = 1) :
    (∫ z : PhaseSpace d, boltzmannGain Ψ f z) = 1 := by
  rw [integral_boltzmannGain_eq Ψ hDiff hDet hGain hf, hMass, one_pow]

/-- Forward Euler collisional update `\eqref{f_evolution}`. -/
noncomputable def eulerBoltzmannStep (Δt ε : ℝ) (f : PhaseSpace d → ℝ) (z : PhaseSpace d) : ℝ :=
  (1 - Δt / ε) * f z + (Δt / ε) * boltzmannGain Ψ f z
theorem eulerBoltzmannStep_def (Δt ε : ℝ) (f : PhaseSpace d → ℝ) :
    eulerBoltzmannStep Ψ Δt ε f = fun z ↦ (1 - Δt / ε) * f z + (Δt / ε) * boltzmannGain Ψ f z :=
  rfl
@[simp, grind =] lemma eulerBoltzmannStep_apply (Δt ε : ℝ) (f : PhaseSpace d → ℝ)
    (z : PhaseSpace d) :
    eulerBoltzmannStep Ψ Δt ε f z = (1 - Δt / ε) * f z + (Δt / ε) * boltzmannGain Ψ f z := rfl

/-- When `∫ f = 1`, Forward Euler on `\eqref{interaction}` equals `eulerBoltzmannStep`. -/
theorem eulerBoltzmannStep_eq_forward_euler {f : PhaseSpace d → ℝ}
    (hMass : ∫ z_star : PhaseSpace d, f z_star = 1) (Δt ε : ℝ) (z : PhaseSpace d) :
    f z + (Δt / ε) * boltzmannOp Ψ f z = eulerBoltzmannStep Ψ Δt ε f z := by
  rw [boltzmannOp_apply, boltzmannLoss_eq_totalMass_mul, hMass, one_mul, eulerBoltzmannStep_apply]
  ring

/-- Nonnegativity preservation for `eulerBoltzmannStep` under `0 ≤ Δt ≤ ε` (`0 < ε`). -/
theorem eulerBoltzmannStep_nonneg {Δt ε : ℝ} (hε : 0 < ε) (hΔt0 : 0 ≤ Δt) (hΔtε : Δt ≤ ε)
    {f : PhaseSpace d → ℝ} (hf : ∀ z, 0 ≤ f z) (z : PhaseSpace d) :
    0 ≤ eulerBoltzmannStep Ψ Δt ε f z := by
  rw [eulerBoltzmannStep_apply]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr ((div_le_one hε).mpr hΔtε)) (hf z))
    (mul_nonneg (div_nonneg hΔt0 hε.le) (boltzmannGain_nonneg Ψ hf z))

lemma integrable_eulerBoltzmannStep (Δt ε : ℝ) {f : PhaseSpace d → ℝ} (hf : Integrable f)
    (hGain : Integrable (fun p : PhaseSpace d × PhaseSpace d ↦
      let pre := (Ψ p.1.1 p.2.1).symm (p.1.2, p.2.2)
      |(fderiv ℝ (Ψ p.1.1 p.2.1) (pre.1, pre.2)).det|⁻¹ * f (p.1.1, pre.1) * f (p.2.1, pre.2))) :
    Integrable (eulerBoltzmannStep Ψ Δt ε f) :=
  (hf.const_mul (1 - Δt / ε)).add ((integrable_boltzmannGain Ψ hGain).const_mul (Δt / ε))

/-- Unit probability mass preservation for `eulerBoltzmannStep` (`\eqref{f_evolution}`). -/
theorem integral_eulerBoltzmannStep_eq_one (Δt ε : ℝ) {f : PhaseSpace d → ℝ}
    (hDiff : ∀ x x_star p, DifferentiableAt ℝ (Ψ x x_star) p)
    (hDet : ∀ x x_star p, (fderiv ℝ (Ψ x x_star) p).det ≠ 0)
    (hGain : Integrable (fun p : PhaseSpace d × PhaseSpace d ↦
      let pre := (Ψ p.1.1 p.2.1).symm (p.1.2, p.2.2)
      |(fderiv ℝ (Ψ p.1.1 p.2.1) (pre.1, pre.2)).det|⁻¹ * f (p.1.1, pre.1) * f (p.2.1, pre.2)))
    (hf : Integrable f) (hMass : ∫ z : PhaseSpace d, f z = 1) :
    (∫ z : PhaseSpace d, eulerBoltzmannStep Ψ Δt ε f z) = 1 := by
  have hg_int := integrable_boltzmannGain Ψ hGain
  have hgain1 := integral_boltzmannGain_eq_one Ψ hDiff hDet hGain hf hMass
  simp only [eulerBoltzmannStep_def]
  rw [integral_add (hf.const_mul _) (hg_int.const_mul _), integral_const_mul,
    integral_const_mul, hMass, hgain1]; ring

/-- Probability-density preservation for `\eqref{f_evolution}` (`0 ≤ Δt ≤ ε`, `0 < ε`). -/
theorem eulerBoltzmannStep_isProbDensity {Δt ε : ℝ} (hε : 0 < ε) (hΔt0 : 0 ≤ Δt) (hΔtε : Δt ≤ ε)
    {f : PhaseSpace d → ℝ} (hDiff : ∀ x x_star p, DifferentiableAt ℝ (Ψ x x_star) p)
    (hDet : ∀ x x_star p, (fderiv ℝ (Ψ x x_star) p).det ≠ 0)
    (hGain : Integrable (fun p : PhaseSpace d × PhaseSpace d ↦
      let pre := (Ψ p.1.1 p.2.1).symm (p.1.2, p.2.2)
      |(fderiv ℝ (Ψ p.1.1 p.2.1) (pre.1, pre.2)).det|⁻¹ * f (p.1.1, pre.1) * f (p.2.1, pre.2)))
    (hf_nn : ∀ z, 0 ≤ f z) (hf : Integrable f) (hMass : ∫ z : PhaseSpace d, f z = 1) :
    (∀ z, 0 ≤ eulerBoltzmannStep Ψ Δt ε f z) ∧ Integrable (eulerBoltzmannStep Ψ Δt ε f) ∧
      (∫ z : PhaseSpace d, eulerBoltzmannStep Ψ Δt ε f z) = 1 :=
  ⟨eulerBoltzmannStep_nonneg Ψ hε hΔt0 hΔtε hf_nn, integrable_eulerBoltzmannStep Ψ Δt ε hf hGain,
    integral_eulerBoltzmannStep_eq_one Ψ Δt ε hDiff hDet hGain hf hMass⟩

/-- At `Δt = ε` (`ε ≠ 0`), `eulerBoltzmannStep` reduces identically to `boltzmannGain`. -/
theorem eulerBoltzmannStep_self {ε : ℝ} (hε : ε ≠ 0) (f : PhaseSpace d → ℝ) :
    eulerBoltzmannStep Ψ ε ε f = boltzmannGain Ψ f := by
  funext z; simp [eulerBoltzmannStep_apply, div_self hε]

end EulerBoltzmann

/-! ### Section 3: Symmetric Nanbu algorithm (`\eqref{binary_euler}`, Appendix B) -/

section NanbuAlgorithm
variable {d : ℕ}

section NanbuDefs
variable (P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
  (u : PhaseSpace d → PhaseSpace d → EuclideanSpace ℝ (Fin d))

/-- Symmetric Forward Euler binary interaction pair update (`\eqref{binary_euler}`). -/
noncomputable def binaryEulerPair (ε : ℝ) (s₁ s₂ : PhaseSpace d) : PhaseSpace d × PhaseSpace d :=
  ((s₁.1, binaryPostVel P u ε s₁ s₂), (s₂.1, binaryPostVel P u ε s₂ s₁))
theorem binaryEulerPair_def (ε : ℝ) : binaryEulerPair P u ε =
    fun s₁ s₂ ↦ ((s₁.1, binaryPostVel P u ε s₁ s₂), (s₂.1, binaryPostVel P u ε s₂ s₁)) := rfl
@[simp, grind =] lemma binaryEulerPair_apply (ε : ℝ) (s₁ s₂ : PhaseSpace d) :
    binaryEulerPair P u ε s₁ s₂ =
      ((s₁.1, binaryPostVel P u ε s₁ s₂), (s₂.1, binaryPostVel P u ε s₂ s₁)) := rfl

/-- Partner index of `a : Fin (2 * M)` under a disjoint pairing `σ : (Fin M × Bool) ≃ Fin (2 * M)`
without repetitions (`alg:pseudoDSMC`, line 1310). -/
def pairingPartner {M : ℕ} (σ : (Fin M × Bool) ≃ Fin (2 * M)) (a : Fin (2 * M)) : Fin (2 * M) :=
  let p := σ.symm a; σ (p.1, !p.2)
theorem pairingPartner_def {M : ℕ} (σ : (Fin M × Bool) ≃ Fin (2 * M)) :
    pairingPartner σ = fun a ↦ let p := σ.symm a; σ (p.1, !p.2) := rfl
@[simp, grind =] lemma pairingPartner_apply {M : ℕ} (σ : (Fin M × Bool) ≃ Fin (2 * M))
    (a : Fin (2 * M)) : pairingPartner σ a = let p := σ.symm a; σ (p.1, !p.2) := rfl
lemma pairingPartner_pair_false {M : ℕ} (σ : (Fin M × Bool) ≃ Fin (2 * M)) (k : Fin M) :
    pairingPartner σ (σ (k, false)) = σ (k, true) := by simp [pairingPartner_apply]
lemma pairingPartner_pair_true {M : ℕ} (σ : (Fin M × Bool) ≃ Fin (2 * M)) (k : Fin M) :
    pairingPartner σ (σ (k, true)) = σ (k, false) := by simp [pairingPartner_apply]
lemma pairingPartner_ne {M : ℕ} (σ : (Fin M × Bool) ≃ Fin (2 * M)) (a : Fin (2 * M)) :
    pairingPartner σ a ≠ a := by
  intro h; have h1 := congr_arg σ.symm h
  simp only [pairingPartner_apply, σ.symm_apply_apply] at h1
  have h2 := congr_arg Prod.snd h1; cases b : (σ.symm a).2 <;> simp [b] at h2

/-- Interaction sub-step of `alg:pseudoDSMC` (lines 1312–1314). -/
noncomputable def nanbuInteractionStep {M : ℕ} (ε : ℝ) (σ : (Fin M × Bool) ≃ Fin (2 * M))
    (state : Fin (2 * M) → PhaseSpace d) (a : Fin (2 * M)) : PhaseSpace d :=
  ((state a).1, binaryPostVel P u ε (state a) (state (pairingPartner σ a)))
theorem nanbuInteractionStep_def {M : ℕ} (ε : ℝ) (σ : (Fin M × Bool) ≃ Fin (2 * M)) :
    nanbuInteractionStep P u ε σ = fun state a ↦
      ((state a).1, binaryPostVel P u ε (state a) (state (pairingPartner σ a))) := rfl
@[simp, grind =] lemma nanbuInteractionStep_apply {M : ℕ} (ε : ℝ)
    (σ : (Fin M × Bool) ≃ Fin (2 * M)) (state : Fin (2 * M) → PhaseSpace d) (a : Fin (2 * M)) :
    nanbuInteractionStep P u ε σ state a =
      ((state a).1, binaryPostVel P u ε (state a) (state (pairingPartner σ a))) := rfl

lemma nanbuInteractionStep_pair_eq {M : ℕ} (ε : ℝ) (σ : (Fin M × Bool) ≃ Fin (2 * M))
    (state : Fin (2 * M) → PhaseSpace d) (k : Fin M) :
    (nanbuInteractionStep P u ε σ state (σ (k, false)),
      nanbuInteractionStep P u ε σ state (σ (k, true))) =
      binaryEulerPair P u ε (state (σ (k, false))) (state (σ (k, true))) := by
  simp [nanbuInteractionStep_apply, binaryEulerPair_apply]

/-- Transport sub-step of `alg:pseudoDSMC` (lines 1315–1317): `\eqref{transport}` on agents. -/
noncomputable def nanbuTransportStep {N : ℕ} (Δt : ℝ) (state : Fin N → PhaseSpace d)
    (a : Fin N) : PhaseSpace d := freeTransportEquiv Δt (state a)
theorem nanbuTransportStep_def {N : ℕ} (Δt : ℝ) : (nanbuTransportStep (d := d) (N := N)) Δt =
    fun state a ↦ freeTransportEquiv Δt (state a) := rfl
@[simp, grind =] lemma nanbuTransportStep_apply {N : ℕ} (Δt : ℝ) (state : Fin N → PhaseSpace d)
    (a : Fin N) : nanbuTransportStep Δt state a = freeTransportEquiv Δt (state a) := rfl

/-- Split step of Appendix B `alg:pseudoDSMC` (lines 1310–1317): `\eqref{binary_euler}` then
`\eqref{transport}`. -/
noncomputable def nanbuAlgBStep {M : ℕ} (Δt ε : ℝ) (σ : (Fin M × Bool) ≃ Fin (2 * M))
    (state : Fin (2 * M) → PhaseSpace d) : Fin (2 * M) → PhaseSpace d :=
  nanbuTransportStep Δt (nanbuInteractionStep P u ε σ state)
theorem nanbuAlgBStep_def {M : ℕ} (Δt ε : ℝ) (σ : (Fin M × Bool) ≃ Fin (2 * M)) :
    nanbuAlgBStep P u Δt ε σ = fun state ↦
      nanbuTransportStep Δt (nanbuInteractionStep P u ε σ state) := rfl
@[simp, grind =] lemma nanbuAlgBStep_apply {M : ℕ} (Δt ε : ℝ) (σ : (Fin M × Bool) ≃ Fin (2 * M))
    (state : Fin (2 * M) → PhaseSpace d) (a : Fin (2 * M)) :
    nanbuAlgBStep P u Δt ε σ state a =
      ((state a).1 + Δt • binaryPostVel P u ε (state a) (state (pairingPartner σ a)),
        binaryPostVel P u ε (state a) (state (pairingPartner σ a))) := rfl

/-- Simultaneous full-state update from Appendix B (line 1322) using `fullStateBinaryStep`. -/
noncomputable def nanbuFullStateStep {M : ℕ} (ε : ℝ) (σ : (Fin M × Bool) ≃ Fin (2 * M))
    (state : Fin (2 * M) → PhaseSpace d) (a : Fin (2 * M)) : PhaseSpace d :=
  fullStateBinaryStep P u ε (state a) (state (pairingPartner σ a))
theorem nanbuFullStateStep_def {M : ℕ} (ε : ℝ) (σ : (Fin M × Bool) ≃ Fin (2 * M)) :
    nanbuFullStateStep P u ε σ =
      fun state a ↦ fullStateBinaryStep P u ε (state a) (state (pairingPartner σ a)) := rfl
@[simp, grind =] lemma nanbuFullStateStep_apply {M : ℕ} (ε : ℝ)
    (σ : (Fin M × Bool) ≃ Fin (2 * M)) (state : Fin (2 * M) → PhaseSpace d) (a : Fin (2 * M)) :
    nanbuFullStateStep P u ε σ state a = ((state a).1 + ε • (state a).2,
      binaryPostVel P u ε (state a) (state (pairingPartner σ a))) := by
  rw [nanbuFullStateStep, fullStateBinaryStep_eq]
lemma nanbuFullStateStep_snd_eq {M : ℕ} (Δt ε : ℝ) (σ : (Fin M × Bool) ≃ Fin (2 * M))
    (state : Fin (2 * M) → PhaseSpace d) (a : Fin (2 * M)) :
    (nanbuFullStateStep P u ε σ state a).2 = (nanbuAlgBStep P u Δt ε σ state a).2 := by
  simp [nanbuFullStateStep_apply, nanbuAlgBStep_apply]

end NanbuDefs

section NanbuProps
variable {P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
  {u : PhaseSpace d → PhaseSpace d → EuclideanSpace ℝ (Fin d)}

/-- Pairwise momentum conservation for `\eqref{binary_euler}` under symmetric `P` and zero-sum
controls (`u s₁ s₂ + u s₂ s₁ = 0`). -/
theorem binaryEulerPair_sum_vel (ε : ℝ) {s₁ s₂ : PhaseSpace d} (hP : P s₁.1 s₂.1 = P s₂.1 s₁.1)
    (hu : u s₁ s₂ + u s₂ s₁ = 0) :
    (binaryEulerPair P u ε s₁ s₂).1.2 + (binaryEulerPair P u ε s₁ s₂).2.2 = s₁.2 + s₂.2 := by
  simp only [binaryEulerPair_apply, binaryPostVel_apply, hP]; ext i
  have hui : u s₁ s₂ i + u s₂ s₁ i = 0 := congr_arg (fun z : EuclideanSpace ℝ (Fin d) ↦ z i) hu
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  linear_combination ε * hui

/-- Exact velocity-difference identity for `\eqref{binary_euler}` under symmetric `P`. -/
theorem binaryEulerPair_sub_vel (ε : ℝ) {s₁ s₂ : PhaseSpace d} (hP : P s₁.1 s₂.1 = P s₂.1 s₁.1) :
    (binaryEulerPair P u ε s₁ s₂).1.2 - (binaryEulerPair P u ε s₁ s₂).2.2 =
      (1 - 2 * ε * P s₁.1 s₂.1) • (s₁.2 - s₂.2) + ε • (u s₁ s₂ - u s₂ s₁) := by
  simp only [binaryEulerPair_apply, binaryPostVel_apply, hP]; ext i
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-- Uncontrolled pairwise contraction of velocity difference under `0 ≤ ε * P ≤ 1`. -/
theorem norm_binaryEulerPair_sub_le (ε : ℝ) {s₁ s₂ : PhaseSpace d}
    (hP : P s₁.1 s₂.1 = P s₂.1 s₁.1) (h0 : 0 ≤ ε * P s₁.1 s₂.1) (h1 : ε * P s₁.1 s₂.1 ≤ 1) :
    ‖(binaryEulerPair P 0 ε s₁ s₂).1.2 - (binaryEulerPair P 0 ε s₁ s₂).2.2‖ ≤ ‖s₁.2 - s₂.2‖ := by
  rw [binaryEulerPair_sub_vel ε hP]
  simp only [Pi.zero_apply, sub_zero, smul_zero, add_zero, norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (abs_le.mpr ⟨by linarith, by linarith⟩)

/-- Strict uncontrolled pairwise contraction when `0 < ε * P < 1` and `s₁.2 ≠ s₂.2`. -/
theorem norm_binaryEulerPair_sub_lt (ε : ℝ) {s₁ s₂ : PhaseSpace d}
    (hP : P s₁.1 s₂.1 = P s₂.1 s₁.1) (h0 : 0 < ε * P s₁.1 s₂.1) (h1 : ε * P s₁.1 s₂.1 < 1)
    (hne : s₁.2 ≠ s₂.2) :
    ‖(binaryEulerPair P 0 ε s₁ s₂).1.2 - (binaryEulerPair P 0 ε s₁ s₂).2.2‖ < ‖s₁.2 - s₂.2‖ := by
  rw [binaryEulerPair_sub_vel ε hP]
  simp only [Pi.zero_apply, sub_zero, smul_zero, add_zero, norm_smul, Real.norm_eq_abs]
  exact mul_lt_of_lt_one_left (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
    (abs_lt.mpr ⟨by linarith, by linarith⟩)

/-- Exact pairwise variance identity around any reference `m` for `\eqref{binary_euler}` with
zero control. -/
theorem binaryEulerPair_sq_dist_eq (ε : ℝ) {s₁ s₂ : PhaseSpace d}
    (hP : P s₁.1 s₂.1 = P s₂.1 s₁.1) (m : EuclideanSpace ℝ (Fin d)) :
    ‖(binaryEulerPair P 0 ε s₁ s₂).1.2 - m‖ ^ 2 +
        ‖(binaryEulerPair P 0 ε s₁ s₂).2.2 - m‖ ^ 2 =
      ‖s₁.2 - m‖ ^ 2 + ‖s₂.2 - m‖ ^ 2 -
        2 * (ε * P s₁.1 s₂.1) * (1 - ε * P s₁.1 s₂.1) * ‖s₁.2 - s₂.2‖ ^ 2 := by
  set v₁' := (binaryEulerPair P 0 ε s₁ s₂).1.2; set v₂' := (binaryEulerPair P 0 ε s₁ s₂).2.2
  set c := ε * P s₁.1 s₂.1
  have hsum : (v₁' - m) + (v₂' - m) = (s₁.2 - m) + (s₂.2 - m) := by
    have hs := binaryEulerPair_sum_vel (u := 0) ε hP (by simp)
    rw [show (v₁' - m) + (v₂' - m) = (v₁' + v₂') - (2 : ℝ) • m by module, hs]; module
  have hdiff : (v₁' - m) - (v₂' - m) = (1 - 2 * c) • (s₁.2 - s₂.2) := by
    have hd := binaryEulerPair_sub_vel (u := 0) ε hP
    simp only [Pi.zero_apply, sub_zero, smul_zero, add_zero] at hd
    rw [show (v₁' - m) - (v₂' - m) = v₁' - v₂' by abel]
    dsimp only [v₁', v₂', c]; rw [hd, mul_assoc]
  have hpar' : 2 * (‖v₁' - m‖ ^ 2 + ‖v₂' - m‖ ^ 2) =
      ‖(v₁' - m) + (v₂' - m)‖ ^ 2 + (1 - 2 * c) ^ 2 * ‖s₁.2 - s₂.2‖ ^ 2 := by
    have hdsq : ‖(v₁' - m) - (v₂' - m)‖ ^ 2 = (1 - 2 * c) ^ 2 * ‖s₁.2 - s₂.2‖ ^ 2 := by
      rw [hdiff, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    linarith [norm_add_sq_real (v₁' - m) (v₂' - m), norm_sub_sq_real (v₁' - m) (v₂' - m)]
  have hpar : 2 * (‖s₁.2 - m‖ ^ 2 + ‖s₂.2 - m‖ ^ 2) =
      ‖(s₁.2 - m) + (s₂.2 - m)‖ ^ 2 + ‖s₁.2 - s₂.2‖ ^ 2 := by
    rw [show s₁.2 - s₂.2 = (s₁.2 - m) - (s₂.2 - m) by abel]
    linarith [norm_add_sq_real (s₁.2 - m) (s₂.2 - m), norm_sub_sq_real (s₁.2 - m) (s₂.2 - m)]
  rw [hsum] at hpar'; linarith

/-- Ensemble momentum and mean-velocity conservation for `nanbuAlgBStep` under symmetric `P`
and zero-sum controls `u s₁ s₂ + u s₂ s₁ = 0`. -/
theorem meanVelocity_nanbuAlgBStep {M : ℕ} (Δt ε : ℝ) (σ : (Fin M × Bool) ≃ Fin (2 * M))
    (state : Fin (2 * M) → PhaseSpace d) (hP : ∀ a b, P a b = P b a)
    (hu : ∀ s₁ s₂, u s₁ s₂ + u s₂ s₁ = 0) :
    (∑ a : Fin (2 * M), (nanbuAlgBStep P u Δt ε σ state a).2 = ∑ a : Fin (2 * M), (state a).2) ∧
      meanVelocity (fun a ↦ (nanbuAlgBStep P u Δt ε σ state a).2) =
        meanVelocity (fun a ↦ (state a).2) := by
  have hsum : (∑ a : Fin (2 * M), (nanbuAlgBStep P u Δt ε σ state a).2) =
      ∑ a : Fin (2 * M), (state a).2 := by
    rw [← Equiv.sum_comp σ (fun a ↦ (nanbuAlgBStep P u Δt ε σ state a).2),
      ← Equiv.sum_comp σ (fun a ↦ (state a).2), Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Fintype.sum_bool, nanbuAlgBStep_apply, pairingPartner_pair_false,
      pairingPartner_pair_true]
    simpa [binaryEulerPair_apply, add_comm] using
      binaryEulerPair_sum_vel (P := P) (u := u) ε (hP _ _) (hu _ _)
  exact ⟨hsum, by simp only [meanVelocity_apply, hsum]⟩

/-- Ensemble momentum and mean-velocity conservation for `nanbuFullStateStep`. -/
theorem meanVelocity_nanbuFullStateStep {M : ℕ} (ε : ℝ) (σ : (Fin M × Bool) ≃ Fin (2 * M))
    (state : Fin (2 * M) → PhaseSpace d) (hP : ∀ a b, P a b = P b a)
    (hu : ∀ s₁ s₂, u s₁ s₂ + u s₂ s₁ = 0) :
    (∑ a : Fin (2 * M), (nanbuFullStateStep P u ε σ state a).2 =
        ∑ a : Fin (2 * M), (state a).2) ∧
      meanVelocity (fun a ↦ (nanbuFullStateStep P u ε σ state a).2) =
        meanVelocity (fun a ↦ (state a).2) := by
  have hvel : (fun a ↦ (nanbuFullStateStep P u ε σ state a).2) =
      fun a ↦ (nanbuAlgBStep P u ε ε σ state a).2 :=
    funext fun a ↦ nanbuFullStateStep_snd_eq P u ε ε σ state a
  simpa [hvel] using meanVelocity_nanbuAlgBStep ε ε σ state hP hu

/-- Exact ensemble velocity-variance dissipation identity for uncontrolled `nanbuAlgBStep`. -/
theorem velocityVariance_nanbuAlgBStep_eq {M : ℕ} (Δt ε : ℝ) (σ : (Fin M × Bool) ≃ Fin (2 * M))
    (state : Fin (2 * M) → PhaseSpace d) (hP : ∀ a b, P a b = P b a) :
    velocityVariance (fun a ↦ (nanbuAlgBStep P 0 Δt ε σ state a).2) =
      velocityVariance (fun a ↦ (state a).2) - 2 * ∑ k : Fin M,
        (ε * P (state (σ (k, false))).1 (state (σ (k, true))).1) *
          (1 - ε * P (state (σ (k, false))).1 (state (σ (k, true))).1) *
          ‖(state (σ (k, false))).2 - (state (σ (k, true))).2‖ ^ 2 := by
  set m := meanVelocity (fun a ↦ (state a).2)
  have hm' : meanVelocity (fun a ↦ (nanbuAlgBStep P 0 Δt ε σ state a).2) = m :=
    (meanVelocity_nanbuAlgBStep Δt ε σ state hP (fun _ _ ↦ by simp)).2
  rw [velocityVariance_apply, velocityVariance_apply, hm',
    ← Equiv.sum_comp σ (fun a ↦ ‖(nanbuAlgBStep P 0 Δt ε σ state a).2 - m‖ ^ 2),
    ← Equiv.sum_comp σ (fun a ↦ ‖(state a).2 - m‖ ^ 2), Fintype.sum_prod_type,
    Fintype.sum_prod_type]
  have hpair (k : Fin M) : (∑ b : Bool, ‖(nanbuAlgBStep P 0 Δt ε σ state (σ (k, b))).2 - m‖ ^ 2) =
      (∑ b : Bool, ‖(state (σ (k, b))).2 - m‖ ^ 2) -
        2 * ((ε * P (state (σ (k, false))).1 (state (σ (k, true))).1) *
          (1 - ε * P (state (σ (k, false))).1 (state (σ (k, true))).1) *
          ‖(state (σ (k, false))).2 - (state (σ (k, true))).2‖ ^ 2) := by
    simp only [Fintype.sum_bool, nanbuAlgBStep_apply, pairingPartner_pair_false,
      pairingPartner_pair_true]
    have hsq := binaryEulerPair_sq_dist_eq (P := P) ε (hP (state (σ (k, false))).1
      (state (σ (k, true))).1) m
    simp only [binaryEulerPair_apply] at hsq; linarith
  simp_rw [hpair, Finset.sum_sub_distrib, ← Finset.mul_sum]

/-- Ensemble velocity-variance non-increase for `nanbuAlgBStep` when `0 ≤ ε * P ≤ 1`
(covering `0 ≤ ε * P ≤ 1 / 2`). -/
theorem velocityVariance_nanbuAlgBStep_le {M : ℕ} (Δt ε : ℝ) (σ : (Fin M × Bool) ≃ Fin (2 * M))
    (state : Fin (2 * M) → PhaseSpace d) (hP : ∀ a b, P a b = P b a)
    (h0 : ∀ k : Fin M, 0 ≤ ε * P (state (σ (k, false))).1 (state (σ (k, true))).1)
    (h1 : ∀ k : Fin M, ε * P (state (σ (k, false))).1 (state (σ (k, true))).1 ≤ 1) :
    velocityVariance (fun a ↦ (nanbuAlgBStep P 0 Δt ε σ state a).2) ≤
      velocityVariance (fun a ↦ (state a).2) := by
  rw [velocityVariance_nanbuAlgBStep_eq Δt ε σ state hP]
  exact sub_le_self _ (mul_nonneg zero_le_two (Finset.sum_nonneg fun k _ ↦
    mul_nonneg (mul_nonneg (h0 k) (sub_nonneg.mpr (h1 k))) (sq_nonneg _)))

/-- Ensemble velocity-variance non-increase for `nanbuFullStateStep`. -/
theorem velocityVariance_nanbuFullStateStep_le {M : ℕ} (ε : ℝ) (σ : (Fin M × Bool) ≃ Fin (2 * M))
    (state : Fin (2 * M) → PhaseSpace d) (hP : ∀ a b, P a b = P b a)
    (h0 : ∀ k : Fin M, 0 ≤ ε * P (state (σ (k, false))).1 (state (σ (k, true))).1)
    (h1 : ∀ k : Fin M, ε * P (state (σ (k, false))).1 (state (σ (k, true))).1 ≤ 1) :
    velocityVariance (fun a ↦ (nanbuFullStateStep P 0 ε σ state a).2) ≤
      velocityVariance (fun a ↦ (state a).2) := by
  rw [show (fun a ↦ (nanbuFullStateStep P 0 ε σ state a).2) =
    fun a ↦ (nanbuAlgBStep P 0 ε ε σ state a).2 from
      funext fun a ↦ nanbuFullStateStep_snd_eq P 0 ε ε σ state a]
  exact velocityVariance_nanbuAlgBStep_le ε ε σ state hP h0 h1

end NanbuProps
end NanbuAlgorithm

/-! ### Section 4: Non-vacuity witnesses on `PhaseSpace 2` -/

section NonVacuityWitnesses

/-- Unnormalized compactly supported continuous bump density on `PhaseSpace 2`. -/
noncomputable def witnessUnnormDensity (z : PhaseSpace 2) : ℝ :=
  max 0 (1 - ‖z.1‖) * max 0 (1 - ‖z.2‖)

/-- Total mass of `witnessUnnormDensity` on `PhaseSpace 2`. -/
noncomputable def witnessUnnormMass : ℝ := ∫ z : PhaseSpace 2, witnessUnnormDensity z
private lemma continuous_witnessUnnormDensity : Continuous witnessUnnormDensity := by
  change Continuous (fun z : PhaseSpace 2 ↦ max 0 (1 - ‖z.1‖) * max 0 (1 - ‖z.2‖)); fun_prop
private lemma witnessUnnormDensity_zero_of_not_mem (z : PhaseSpace 2)
    (hz : z ∉ Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1) : witnessUnnormDensity z = 0 := by
  simp only [Set.mem_prod, Metric.mem_closedBall, dist_zero_right, not_and, not_le] at hz
  by_cases h1 : ‖z.1‖ ≤ 1
  · simp [witnessUnnormDensity, max_eq_left (sub_nonpos.mpr (hz h1).le)]
  · simp [witnessUnnormDensity, max_eq_left (sub_nonpos.mpr (lt_of_not_ge h1).le)]
private lemma integrable_witnessUnnormDensity : Integrable witnessUnnormDensity :=
  continuous_witnessUnnormDensity.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact
      ((isCompact_closedBall 0 1).prod (isCompact_closedBall 0 1))
      fun z hz ↦ by_contra fun hnot ↦ hz (witnessUnnormDensity_zero_of_not_mem z hnot))
lemma witnessUnnormMass_pos : 0 < witnessUnnormMass := by
  have hHaar : (volume : Measure (PhaseSpace 2)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure volume volume
  rw [witnessUnnormMass, integral_pos_iff_support_of_nonneg (f := witnessUnnormDensity)
    (fun z ↦ mul_nonneg (le_max_left _ _) (le_max_left _ _)) integrable_witnessUnnormDensity]
  exact continuous_witnessUnnormDensity.isOpen_support.measure_pos volume
    ⟨0, by simp [witnessUnnormDensity]⟩

/-- Normalized compactly supported continuous unit-mass probability density on `PhaseSpace 2`. -/
noncomputable def witnessUnitDensity (z : PhaseSpace 2) : ℝ :=
  witnessUnnormMass⁻¹ * witnessUnnormDensity z
lemma witnessUnitDensity_nonneg (z : PhaseSpace 2) : 0 ≤ witnessUnitDensity z :=
  mul_nonneg (inv_nonneg.mpr witnessUnnormMass_pos.le)
    (mul_nonneg (le_max_left _ _) (le_max_left _ _))
lemma integrable_witnessUnitDensity : Integrable witnessUnitDensity :=
  integrable_witnessUnnormDensity.const_mul _
/-- Unit mass of `witnessUnitDensity`: `∫ z, witnessUnitDensity z = 1`. -/
theorem integral_witnessUnitDensity_eq_one : (∫ z : PhaseSpace 2, witnessUnitDensity z) = 1 := by
  simp only [witnessUnitDensity]
  rw [integral_const_mul]; exact inv_mul_cancel₀ witnessUnnormMass_pos.ne'

private lemma integrable_witnessGainKernel (p ε : ℝ) (hεp : |1 - 2 * ε * p| ≠ 0)
    (habs : |1 - ε * p| + |ε * p| = 1) :
    let Ψ := fun (_ _ : EuclideanSpace ℝ (Fin 2)) ↦ (constBinaryVelEquiv (d := 2) p ε hεp).toEquiv
    Integrable (fun q : PhaseSpace 2 × PhaseSpace 2 ↦
      let pre := (Ψ q.1.1 q.2.1).symm (q.1.2, q.2.2)
      |(fderiv ℝ (Ψ q.1.1 q.2.1) (pre.1, pre.2)).det|⁻¹ *
        witnessUnitDensity (q.1.1, pre.1) * witnessUnitDensity (q.2.1, pre.2)) := by
  intro Ψ
  have hf_cont : Continuous witnessUnitDensity := continuous_witnessUnnormDensity.const_mul _
  have hsymm : Continuous (fun q : PhaseSpace 2 × PhaseSpace 2 ↦
      (constBinaryVelEquiv (d := 2) p ε hεp).symm (q.1.2, q.2.2)) :=
    (constBinaryVelEquiv (d := 2) p ε hεp).symm.continuous.comp
      (continuous_fst.snd.prodMk continuous_snd.snd)
  have hGain_cont : Continuous (fun q : PhaseSpace 2 × PhaseSpace 2 ↦
      let pre := (Ψ q.1.1 q.2.1).symm (q.1.2, q.2.2)
      |(fderiv ℝ (Ψ q.1.1 q.2.1) (pre.1, pre.2)).det|⁻¹ *
        witnessUnitDensity (q.1.1, pre.1) * witnessUnitDensity (q.2.1, pre.2)) := by
    rw [show (fun q : PhaseSpace 2 × PhaseSpace 2 ↦
          let pre := (Ψ q.1.1 q.2.1).symm (q.1.2, q.2.2)
          |(fderiv ℝ (Ψ q.1.1 q.2.1) (pre.1, pre.2)).det|⁻¹ *
            witnessUnitDensity (q.1.1, pre.1) * witnessUnitDensity (q.2.1, pre.2)) =
        fun q ↦ |(1 - 2 * ε * p) ^ 2|⁻¹ *
          witnessUnitDensity (q.1.1, ((constBinaryVelEquiv p ε hεp).symm (q.1.2, q.2.2)).1) *
          witnessUnitDensity (q.2.1, ((constBinaryVelEquiv p ε hεp).symm (q.1.2, q.2.2)).2) from
        funext fun q ↦ by
          dsimp only [Ψ]
          change |(fderiv ℝ (constBinaryVelEquiv (d := 2) p ε hεp) _).det|⁻¹ * _ * _ = _
          rw [det_fderiv_constBinaryVelEquiv]; rfl]
    exact (continuous_const.mul (hf_cont.comp (continuous_fst.fst.prodMk
      (continuous_fst.comp hsymm)))).mul
      (hf_cont.comp (continuous_snd.fst.prodMk (continuous_snd.comp hsymm)))
  refine hGain_cont.integrable_of_hasCompactSupport (μ := volume)
    (HasCompactSupport.of_support_subset_isCompact
      (((isCompact_closedBall 0 1).prod (isCompact_closedBall 0 1)).prod
        ((isCompact_closedBall 0 1).prod (isCompact_closedBall 0 1))) fun q hq ↦ ?_)
  set pre := (Ψ q.1.1 q.2.1).symm (q.1.2, q.2.2)
  have hmem : ∀ z : PhaseSpace 2, witnessUnitDensity z ≠ 0 →
      z ∈ Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1 := fun z hz ↦ by_contra fun hn ↦
    hz (by simp [witnessUnitDensity, witnessUnnormDensity_zero_of_not_mem z hn])
  have h1 := hmem (q.1.1, pre.1) fun h0 ↦ hq (by dsimp only; rw [h0]; ring)
  have h2 := hmem (q.2.1, pre.2) fun h0 ↦ hq (by dsimp only; rw [h0]; ring)
  have hnorm {a b : ℝ} (hab : |a| + |b| = 1) {u₁ u₂ : EuclideanSpace ℝ (Fin 2)}
      (hu₁ : u₁ ∈ Metric.closedBall 0 1) (hu₂ : u₂ ∈ Metric.closedBall 0 1) :
      a • u₁ + b • u₂ ∈ Metric.closedBall 0 1 := by
    simp only [Metric.mem_closedBall, dist_zero_right] at hu₁ hu₂ ⊢
    have h := norm_add_le (a • u₁) (b • u₂); simp only [norm_smul, Real.norm_eq_abs] at h
    nlinarith [mul_le_mul_of_nonneg_left hu₁ (abs_nonneg a),
      mul_le_mul_of_nonneg_left hu₂ (abs_nonneg b)]
  have happly : ((1 - ε * p) • pre.1 + (ε * p) • pre.2,
      (ε * p) • pre.1 + (1 - ε * p) • pre.2) = (q.1.2, q.2.2) :=
    (constBinaryVelEquiv (d := 2) p ε hεp).apply_symm_apply (q.1.2, q.2.2)
  exact ⟨⟨h1.1, (Prod.mk.inj happly).1 ▸ hnorm habs h1.2 h2.2⟩,
    ⟨h2.1, (Prod.mk.inj happly).2 ▸ hnorm (by linarith) h1.2 h2.2⟩⟩

/-- Concrete non-vacuity witness on `PhaseSpace 2` (`p = 1`, `ε = 1 / 4`, `Δt = 1 / 8`,
`constBinaryVelEquiv`): free transport, `boltzmannGain`, and `eulerBoltzmannStep` preserve
nonnegativity and unit probability mass on `witnessUnitDensity`. -/
theorem witness_constBinary_eulerBoltzmannStep :
    let p : ℝ := 1; let ε : ℝ := 1 / 4; let Δt : ℝ := 1 / 8
    have hεp : |1 - 2 * ε * p| ≠ 0 := by norm_num
    let Ψ := fun (_ _ : EuclideanSpace ℝ (Fin 2)) ↦ (constBinaryVelEquiv (d := 2) p ε hεp).toEquiv
    (∀ z, 0 ≤ transportPushforward Δt witnessUnitDensity z) ∧
      (∫ z : PhaseSpace 2, transportPushforward Δt witnessUnitDensity z) = 1 ∧
      (∀ z, 0 ≤ boltzmannGain Ψ witnessUnitDensity z) ∧
      (∫ z : PhaseSpace 2, boltzmannGain Ψ witnessUnitDensity z) = 1 ∧
      (∀ z, 0 ≤ eulerBoltzmannStep Ψ Δt ε witnessUnitDensity z) ∧
      (∫ z : PhaseSpace 2, eulerBoltzmannStep Ψ Δt ε witnessUnitDensity z) = 1 := by
  intro p ε Δt hεp Ψ
  have hDiff : ∀ x x_star pv, DifferentiableAt ℝ (Ψ x x_star) pv :=
    fun _ _ _ ↦ (constBinaryVelEquiv (d := 2) p ε hεp).differentiableAt
  have hDet : ∀ x x_star pv, (fderiv ℝ (Ψ x x_star) pv).det ≠ 0 := fun _ _ pv ↦ by
    change (fderiv ℝ (constBinaryVelEquiv (d := 2) p ε hεp) pv).det ≠ 0
    rw [det_fderiv_constBinaryVelEquiv]; exact pow_ne_zero 2 (abs_ne_zero.mp hεp)
  have hGain_int := integrable_witnessGainKernel p ε hεp (by norm_num [p, ε])
  refine ⟨transportPushforward_nonneg Δt witnessUnitDensity_nonneg,
    by rw [integral_transportPushforward_eq, integral_witnessUnitDensity_eq_one],
    boltzmannGain_nonneg Ψ witnessUnitDensity_nonneg,
    integral_boltzmannGain_eq_one Ψ hDiff hDet hGain_int integrable_witnessUnitDensity
      integral_witnessUnitDensity_eq_one,
    eulerBoltzmannStep_nonneg Ψ (by norm_num [ε]) (by norm_num [Δt]) (by norm_num [Δt, ε])
      witnessUnitDensity_nonneg,
    integral_eulerBoltzmannStep_eq_one Ψ Δt ε hDiff hDet hGain_int integrable_witnessUnitDensity
      integral_witnessUnitDensity_eq_one⟩

/-- Concrete disjoint pairing of 4 agents into 2 pairs `(0, 1)` and `(2, 3)`. -/
def witnessPairing4 : (Fin 2 × Bool) ≃ Fin 4 where
  toFun | (0, false) => 0 | (0, true) => 1 | (1, false) => 2 | (1, true) => 3
  invFun | 0 => (0, false) | 1 => (0, true) | 2 => (1, false) | 3 => (1, true)
  left_inv p := by rcases p with ⟨k, b⟩; fin_cases k <;> cases b <;> rfl
  right_inv a := by fin_cases a <;> rfl

/-- Explicit 4-agent ensemble in `PhaseSpace 2` with non-zero mean velocity `(1, 3/2)`. -/
noncomputable def witnessAgents4 : Fin 4 → PhaseSpace 2
  | 0 => (WithLp.toLp 2 ![0, 0], WithLp.toLp 2 ![3, 1])
  | 1 => (WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![1, 1])
  | 2 => (WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![0, 3])
  | 3 => (WithLp.toLp 2 ![1, 1], WithLp.toLp 2 ![0, 1])

/-- Momentum conservation witness for 4-agent `nanbuAlgBStep` on `PhaseSpace 2`. -/
theorem meanVelocity_witnessNanbu4_eq :
    let P : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ _ ↦ 1
    let step := nanbuAlgBStep P 0 (1 / 4) (1 / 4) witnessPairing4 witnessAgents4
    meanVelocity (fun a ↦ (step a).2) = meanVelocity (fun a ↦ (witnessAgents4 a).2) ∧
      meanVelocity (fun a ↦ (witnessAgents4 a).2) ≠ 0 := by
  intro P step
  refine ⟨(meanVelocity_nanbuAlgBStep (P := P) (u := 0) (1 / 4) (1 / 4) witnessPairing4
    witnessAgents4 (fun _ _ ↦ rfl) (fun _ _ ↦ by simp)).2, fun h0 ↦ ?_⟩
  have hval : meanVelocity (fun a ↦ (witnessAgents4 a).2) 0 = 1 := by
    simp only [meanVelocity_apply, Fin.sum_univ_four, witnessAgents4]; simp; norm_num
  rw [h0] at hval; simp at hval

/-- Strict variance contraction witness for 4-agent `nanbuAlgBStep` on `PhaseSpace 2`. -/
theorem velocityVariance_witnessNanbu4_strict_decay :
    let P : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ _ ↦ 1
    let step := nanbuAlgBStep P 0 (1 / 4) (1 / 4) witnessPairing4 witnessAgents4
    velocityVariance (fun a ↦ (step a).2) < velocityVariance (fun a ↦ (witnessAgents4 a).2) := by
  intro P step
  rw [velocityVariance_nanbuAlgBStep_eq (P := P) (1 / 4) (1 / 4) witnessPairing4 witnessAgents4
    (fun _ _ ↦ rfl)]
  have hsq (k : Fin 2) : ‖(witnessAgents4 (witnessPairing4 (k, false))).2 -
      (witnessAgents4 (witnessPairing4 (k, true))).2‖ ^ 2 = (4 : ℝ) := by
    fin_cases k
    · change ‖(WithLp.toLp 2 ![3, 1] : EuclideanSpace ℝ (Fin 2)) -
        (WithLp.toLp 2 ![1, 1] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 4
      simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num
    · change ‖(WithLp.toLp 2 ![0, 3] : EuclideanSpace ℝ (Fin 2)) -
        (WithLp.toLp 2 ![0, 1] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 4
      simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num
  refine sub_lt_self _ ?_
  rw [Fin.sum_univ_two]; simp only [Fin.isValue, P, hsq 0, hsq 1]; norm_num

end NonVacuityWitnesses

end Papers.arxiv_2404_02825
