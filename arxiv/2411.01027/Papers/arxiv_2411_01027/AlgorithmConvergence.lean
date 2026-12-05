module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arghya Sinha, Kunal N Chaudhury, "On the
   Strong Convexity of PnP Regularization Using Linear Denoisers", arXiv:2411.01027 (v1),
   https://arxiv.org/abs/2411.01027v1, DOI: https://doi.org/10.1109/LSP.2024.3475913. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.AcceleratedProximal
public import Papers.arxiv_2411_01027.Convergence

import PaperLib.Optimization.VariationalAnalysis.ProximalRescaling

/-!
# Unconditional Convergence of PnP-ISTA and PnP-FISTA (Symmetric Denoisers)

This module formalizes the scaled proximal bridge and unconditional objective and iterate
convergence rates for symmetric PnP-ISTA (`\eqref{eq:pnp-ista}`) and PnP-FISTA from Sections 2,
4, and 5 of Arghya Sinha and Kunal N. Chaudhury, *"On the Strong Convexity
of PnP Regularization Using Linear Denoisers"* (`arXiv:2411.01027v1`) using canonical
`PaperLib` carriers (`Optimization.leastSquaresObj`, `Optimization.convexOn_leastSquaresObj`,
`Optimization.hasLipschitzGrad_matrixLeastSquares`, `VariationalAnalysis.InGamma0.smul_pos`,
`VariationalAnalysis.moreauYosidaResolvent_coe_mul`, `TauCeti.proxGradIter`, `TauCeti.fistaX`, and
`EuclideanSpace.allOnes`).

## Main declarations

- Scaled proximal bridge:
  `Papers.arxiv_2411_01027.inGamma0_inv_smul_symmDenoiserReg`,
  `Papers.arxiv_2411_01027.isProper_inv_smul_symmDenoiserReg`,
  `Papers.arxiv_2411_01027.lowerSemicontinuous_inv_smul_symmDenoiserReg`,
  `Papers.arxiv_2411_01027.convex_epigraph_inv_smul_symmDenoiserReg`,
  `Papers.arxiv_2411_01027.proximalMap_inv_smul_symmDenoiserReg`.
- Symmetric PnP-ISTA (`\eqref{eq:pnp-ista}`): `Papers.arxiv_2411_01027.pnpIstaStep`,
  `Papers.arxiv_2411_01027.pnpIstaIter`, `Papers.arxiv_2411_01027.pnpIstaIter_eq_proxGradIter`,
  `Papers.arxiv_2411_01027.pnpIsta_suboptimality_le` (`O(1 / k)`),
  `Papers.arxiv_2411_01027.pnpIsta_tendsto_obj`, and
  `Papers.arxiv_2411_01027.pnpIsta_tendsto` (plus Corollary 3.1 specializations).
- Symmetric PnP-FISTA: `Papers.arxiv_2411_01027.pnpFistaState`,
  `Papers.arxiv_2411_01027.pnpFistaX`, `Papers.arxiv_2411_01027.pnpFistaY`,
  `Papers.arxiv_2411_01027.pnpFistaX_eq_fistaX`,
  `Papers.arxiv_2411_01027.pnpFista_suboptimality_le` (`O(1 / k^2)`),
  `Papers.arxiv_2411_01027.pnpFista_tendsto_obj`, and
  `Papers.arxiv_2411_01027.pnpFista_tendsto` (plus Corollary 3.1 specializations).

## Source correspondence

- `mansucript.tex`, `\eqref{eq:pnp-ista}` (line 190) and Section 4 (lines 428–438):
  `pnpIstaStep`, `pnpIstaIter`, `pnpFistaState`, `pnpFistaX`, `pnpFistaY`.
- `mansucript.tex`, Theorem 4.1 (`\label{thm:convg}`, lines 430–433) and Conclusion (line 473):
  `pnpIsta_tendsto`, `pnpFista_tendsto`, and inpainting, deblurring, and superresolution
  specializations.

## Formalization Notes

None.
-/

public section

open Filter Set Topology PaperLib
open scoped Matrix Matrix.Norms.L2Operator NNReal InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2411_01027

/-! ### Scaled Proximal Rescaling Bridge and Composite Objective Convergence Helper -/

section ScaledProxAndComposite

variable {n : ℕ}

/-- Scaled symmetric regularizer `γ⁻¹ * φ_W` belongs to `Γ₀(ℝⁿ)` when `W` is a symmetric
contraction and `0 < γ`, via `VariationalAnalysis.InGamma0.smul_pos`. -/
theorem inGamma0_inv_smul_symmDenoiserReg {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsSymmContractionMatrix W) {γ : ℝ≥0} (hγ : 0 < γ) :
    VariationalAnalysis.InGamma0
      (fun z ↦ (((γ : ℝ)⁻¹ : ℝ) : EReal) * symmDenoiserReg W z) :=
  VariationalAnalysis.InGamma0.smul_pos
    ⟨isProperPotential_symmDenoiserReg W, lowerSemicontinuous_symmDenoiserReg W,
      convex_epigraph_symmDenoiserReg hW⟩
    (inv_pos.mpr (NNReal.coe_pos.mpr hγ))

/-- Scaled symmetric regularizer `γ⁻¹ * φ_W` satisfies `TauCeti.IsProper`. -/
theorem isProper_inv_smul_symmDenoiserReg {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsSymmContractionMatrix W) {γ : ℝ≥0} (hγ : 0 < γ) :
    TauCeti.IsProper (fun z ↦ (((γ : ℝ)⁻¹ : ℝ) : EReal) * symmDenoiserReg W z) :=
  let h := inGamma0_inv_smul_symmDenoiserReg hW hγ
  TauCeti.isProper_iff.mpr ⟨h.ne_bot, h.exists_ne_top⟩

/-- Scaled symmetric regularizer `γ⁻¹ * φ_W` is lower semicontinuous when `0 < γ`. -/
theorem lowerSemicontinuous_inv_smul_symmDenoiserReg {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsSymmContractionMatrix W) {γ : ℝ≥0} (hγ : 0 < γ) :
    LowerSemicontinuous (fun z ↦ (((γ : ℝ)⁻¹ : ℝ) : EReal) * symmDenoiserReg W z) :=
  (inGamma0_inv_smul_symmDenoiserReg hW hγ).lowerSemicontinuous

/-- Scaled symmetric regularizer `γ⁻¹ * φ_W` has convex real epigraph when `0 < γ`. -/
theorem convex_epigraph_inv_smul_symmDenoiserReg {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsSymmContractionMatrix W) {γ : ℝ≥0} (hγ : 0 < γ) :
    Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ |
      (((γ : ℝ)⁻¹ : ℝ) : EReal) * symmDenoiserReg W p.1 ≤ (p.2 : EReal)} :=
  (inGamma0_inv_smul_symmDenoiserReg hW hγ).convex_epigraph

/-- **Scaled proximal identity**: for a symmetric contraction matrix `W` and any `0 < γ`,
`prox_{γ (γ⁻¹ φ_W)}(y) = prox_{φ_W}(y) = W y`, via
`VariationalAnalysis.moreauYosidaResolvent_coe_mul`. -/
theorem proximalMap_inv_smul_symmDenoiserReg {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsSymmContractionMatrix W) {γ : ℝ≥0} (hγ : 0 < γ)
    (y : EuclideanSpace ℝ (Fin n)) :
    TauCeti.proximalMap (fun z ↦ (((γ : ℝ)⁻¹ : ℝ) : EReal) * symmDenoiserReg W z) γ y =
      W.toEuclideanLin y := by
  have hg := inGamma0_inv_smul_symmDenoiserReg hW hγ
  have hres : W.toEuclideanLin y ∈
      TauCeti.moreauYosidaResolvent
        (fun z ↦ (((γ : ℝ)⁻¹ : ℝ) : EReal) * symmDenoiserReg W z) γ y := by
    rw [VariationalAnalysis.moreauYosidaResolvent_coe_mul (symmDenoiserReg W)
      (inv_pos.mpr (NNReal.coe_pos.mpr hγ)) hγ y]
    have hmul : γ * Real.toNNReal (γ : ℝ)⁻¹ = 1 := by
      apply NNReal.coe_injective
      rw [NNReal.coe_mul, NNReal.coe_one,
        Real.coe_toNNReal _ (inv_nonneg.mpr (NNReal.coe_nonneg γ)),
        mul_inv_cancel₀ (NNReal.coe_pos.mpr hγ).ne']
    rw [hmul]
    exact mulVec_mem_moreauYosidaResolvent_symmDenoiserReg hW y
  exact ((TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent
    (TauCeti.isProper_iff.mpr ⟨hg.ne_bot, hg.exists_ne_top⟩)
    hg.convex_epigraph hg.lowerSemicontinuous hγ).mpr hres).symm

/-- Generic bridge: if `ψ x ≠ ⊤` eventually along a sequence `u` and the real composite
suboptimality `compositeObj f ψ (u k) - compositeObj f ψ xStar` vanishes at `atTop`, then the
extended-real objective `(f : EReal) + ψ` converges to `f xStar + ψ xStar` in `EReal`. -/
private theorem tendsto_erealCompositeObj_of_tendsto_sub {H : Type*}
    {f : H → ℝ} {ψ : H → EReal} {u : ℕ → H} {xStar : H}
    (hψ : TauCeti.IsProper ψ) (hxStar_dom : ψ xStar ≠ ⊤)
    (hev_dom : ∀ᶠ k in atTop, ψ (u k) ≠ ⊤)
    (hsub : Tendsto (fun k ↦ TauCeti.compositeObj f ψ (u k) - TauCeti.compositeObj f ψ xStar)
      atTop (𝓝 0)) :
    Tendsto (fun k ↦ TauCeti.erealCompositeObj f ψ (u k)) atTop
      (𝓝 (TauCeti.erealCompositeObj f ψ xStar)) := by
  refine tendsto_ereal_of_eventually_ne_top_tendsto_toReal
    (fun k ↦ TauCeti.erealCompositeObj_ne_bot hψ.ne_bot (u k))
    (by
      filter_upwards [hev_dom] with k hk
      simpa [TauCeti.erealCompositeObj_eq_top_iff] using hk)
    (TauCeti.erealCompositeObj_ne_bot hψ.ne_bot xStar)
    (by simpa [TauCeti.erealCompositeObj_eq_top_iff] using hxStar_dom) ?_
  have hreal_x : (TauCeti.erealCompositeObj f ψ xStar).toReal =
      TauCeti.compositeObj f ψ xStar := by
    rw [TauCeti.erealCompositeObj_eq_coe_compositeObj (hψ.ne_bot xStar) hxStar_dom,
      EReal.toReal_coe]
  rw [hreal_x]
  have hlim_real : Tendsto (fun k ↦ TauCeti.compositeObj f ψ (u k)) atTop
      (𝓝 (TauCeti.compositeObj f ψ xStar)) := by
    simpa using hsub.add_const (TauCeti.compositeObj f ψ xStar)
  refine hlim_real.congr' ?_
  filter_upwards [hev_dom] with k hk
  rw [TauCeti.erealCompositeObj_eq_coe_compositeObj (hψ.ne_bot (u k)) hk, EReal.toReal_coe]

end ScaledProxAndComposite

/-! ### PnP-ISTA and PnP-FISTA for Symmetric Denoisers (Sections 2 & 4) -/

section SymmetricAlgorithms

variable {m n : ℕ}

/-- One PnP-ISTA update step (`\eqref{eq:pnp-ista}`):
`x ↦ W (x - γ ∇ℓ_A(x)) = W (x - γ Aᵀ (A x - b))`. -/
noncomputable def pnpIstaStep (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (W : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ≥0)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  W.toEuclideanLin (x - (γ : ℝ) • Aᵀ.toEuclideanLin (A.toEuclideanLin x - b))

/-- Definitional unfolding of `pnpIstaStep`. -/
theorem pnpIstaStep_def (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (W : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ≥0)
    (x : EuclideanSpace ℝ (Fin n)) :
    pnpIstaStep A b W γ x =
      W.toEuclideanLin (x - (γ : ℝ) • Aᵀ.toEuclideanLin (A.toEuclideanLin x - b)) := by
  rfl

/-- Exact identification of `pnpIstaStep` with `TauCeti.proxGradStep`. -/
theorem pnpIstaStep_eq_proxGradStep (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsSymmContractionMatrix W) {γ : ℝ≥0} (hγ : 0 < γ)
    (x : EuclideanSpace ℝ (Fin n)) :
    pnpIstaStep A b W γ x =
      TauCeti.proxGradStep (fun z ↦ Aᵀ.toEuclideanLin (A.toEuclideanLin z - b))
        (fun z ↦ (((γ : ℝ)⁻¹ : ℝ) : EReal) * symmDenoiserReg W z) γ x := by
  rw [TauCeti.proxGradStep_def, proximalMap_inv_smul_symmDenoiserReg hW hγ, pnpIstaStep_def]

/-- PnP-ISTA iterate sequence (`\eqref{eq:pnp-ista}`): `x_{k+1} = W (x_k - γ ∇ℓ_A(x_k))`. -/
noncomputable def pnpIstaIter (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (W : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ≥0)
    (x₀ : EuclideanSpace ℝ (Fin n)) : ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => x₀
  | k + 1 => pnpIstaStep A b W γ (pnpIstaIter A b W γ x₀ k)

/-- Initial PnP-ISTA iterate. -/
@[simp, grind =]
theorem pnpIstaIter_zero (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (W : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ≥0)
    (x₀ : EuclideanSpace ℝ (Fin n)) : pnpIstaIter A b W γ x₀ 0 = x₀ := by
  rfl

/-- Successor step for `pnpIstaIter`. -/
@[simp, grind =]
theorem pnpIstaIter_succ (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (W : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ≥0)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    pnpIstaIter A b W γ x₀ (k + 1) = pnpIstaStep A b W γ (pnpIstaIter A b W γ x₀ k) := by
  rfl

/-- Definitional characterization of `pnpIstaIter`. -/
theorem pnpIstaIter_def (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (W : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ≥0)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    pnpIstaIter A b W γ x₀ k =
      Nat.casesOn k x₀ (fun m ↦ pnpIstaStep A b W γ (pnpIstaIter A b W γ x₀ m)) := by
  cases k <;> rfl

/-- Exact identification `pnpIstaIter = TauCeti.proxGradIter`. -/
theorem pnpIstaIter_eq_proxGradIter (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsSymmContractionMatrix W) {γ : ℝ≥0} (hγ : 0 < γ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    pnpIstaIter A b W γ x₀ k =
      TauCeti.proxGradIter (fun z ↦ Aᵀ.toEuclideanLin (A.toEuclideanLin z - b))
        (fun z ↦ (((γ : ℝ)⁻¹ : ℝ) : EReal) * symmDenoiserReg W z) γ x₀ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pnpIstaIter_succ, TauCeti.proxGradIter_succ, ih, pnpIstaStep_eq_proxGradStep A b hW hγ]

/-- **PnP-ISTA `O(1 / k)` objective convergence rate** against any vector `z ∈ range W`. -/
theorem pnpIsta_suboptimality_le (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsSymmContractionMatrix W) {γ : ℝ≥0} (hγ : 0 < γ)
    (hstep : (γ : ℝ) * ‖A‖ ^ 2 ≤ 1)
    (x₀ : EuclideanSpace ℝ (Fin n)) {z : EuclideanSpace ℝ (Fin n)}
    (hz : symmDenoiserReg W z ≠ ⊤) {k : ℕ} (hk : 1 ≤ k) :
    let ψ : EuclideanSpace ℝ (Fin n) → EReal :=
      fun u ↦ (((γ : ℝ)⁻¹ : ℝ) : EReal) * symmDenoiserReg W u
    TauCeti.compositeObj (Optimization.leastSquaresObj A.toEuclideanLin.toContinuousLinearMap b)
        ψ (pnpIstaIter A b W γ x₀ k) -
        TauCeti.compositeObj
          (Optimization.leastSquaresObj A.toEuclideanLin.toContinuousLinearMap b) ψ z ≤
      ‖x₀ - z‖ ^ 2 / (2 * (γ : ℝ) * k) := by
  intro ψ
  have hzψ : ψ z ≠ ⊤ := by
    intro htop
    dsimp only [ψ] at htop
    rw [← EReal.coe_toReal hz (symmDenoiserReg_ne_bot W z), ← EReal.coe_mul] at htop
    exact EReal.coe_ne_top _ htop
  have hlip := Optimization.hasLipschitzGrad_matrixLeastSquares A b
  have hconv := Optimization.convexOn_leastSquaresObj A.toEuclideanLin.toContinuousLinearMap b
  rw [pnpIstaIter_eq_proxGradIter A b hW hγ]
  exact TauCeti.compositeObj_proxGradIter_sub_le
    (isProper_inv_smul_symmDenoiserReg hW hγ) (lowerSemicontinuous_inv_smul_symmDenoiserReg hW hγ)
    (convex_epigraph_inv_smul_symmDenoiserReg hW hγ) hγ
    hlip.apply_le_add_inner_add_div_norm_sq
    (fun u w ↦ hconv.add_inner_le_of_hasFDerivAt
      (g := fun z ↦ Aᵀ.toEuclideanLin (A.toEuclideanLin z - b)) (hlip.hasFDerivAt u) w)
    hstep x₀ hzψ hk

/-- **Unconditional objective convergence for PnP-ISTA** (`symmPnPObj A b W γ⁻¹ (x_k) → f(x*)`). -/
theorem pnpIsta_tendsto_obj (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsSymmContractionMatrix W) {γ : ℝ≥0} (hγ : 0 < γ)
    (hstep : (γ : ℝ) * ‖A‖ ^ 2 ≤ 1)
    {xStar : EuclideanSpace ℝ (Fin n)}
    (hmin : IsMinOn (symmPnPObj A b W (γ : ℝ)⁻¹) Set.univ xStar)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun k ↦ symmPnPObj A b W (γ : ℝ)⁻¹ (pnpIstaIter A b W γ x₀ k))
      atTop (𝓝 (symmPnPObj A b W (γ : ℝ)⁻¹ xStar)) := by
  let ψ : EuclideanSpace ℝ (Fin n) → EReal :=
    fun u ↦ (((γ : ℝ)⁻¹ : ℝ) : EReal) * symmDenoiserReg W u
  have hγ' : (0 : ℝ) < γ := NNReal.coe_pos.mpr hγ
  have hγinv : (0 : ℝ) < (γ : ℝ)⁻¹ := inv_pos.mpr hγ'
  have hobj_eq : ∀ u, symmPnPObj A b W (γ : ℝ)⁻¹ u =
      TauCeti.erealCompositeObj
        (Optimization.leastSquaresObj A.toEuclideanLin.toContinuousLinearMap b) ψ u :=
    fun _ ↦ rfl
  simp only [hobj_eq]
  have hxStar_dom_W : symmDenoiserReg W xStar ≠ ⊤ := by
    have h0 : symmPnPObj A b W (γ : ℝ)⁻¹ xStar ≤ symmPnPObj A b W (γ : ℝ)⁻¹ 0 := hmin (mem_univ 0)
    rw [symmPnPObj_def, symmPnPObj_def, symmDenoiserReg_zero, mul_zero, add_zero] at h0
    intro htop
    rw [htop, EReal.coe_mul_top_of_pos hγinv, EReal.coe_add_top, top_le_iff] at h0
    exact EReal.coe_ne_top _ h0
  have hxStar_dom : ψ xStar ≠ ⊤ := by
    intro htop
    dsimp only [ψ] at htop
    rw [← EReal.coe_toReal hxStar_dom_W (symmDenoiserReg_ne_bot W xStar), ← EReal.coe_mul] at htop
    exact EReal.coe_ne_top _ htop
  have hψ := isProper_inv_smul_symmDenoiserReg hW hγ
  have hev_dom : ∀ᶠ k in atTop, ψ (pnpIstaIter A b W γ x₀ k) ≠ ⊤ := by
    rw [eventually_atTop]
    refine ⟨1, fun k hk ↦ ?_⟩
    rw [pnpIstaIter_eq_proxGradIter A b hW hγ]
    exact TauCeti.apply_proxGradIter_ne_top _ hψ
      (lowerSemicontinuous_inv_smul_symmDenoiserReg hW hγ)
      (convex_epigraph_inv_smul_symmDenoiserReg hW hγ) hγ x₀ hk
  refine tendsto_erealCompositeObj_of_tendsto_sub hψ hxStar_dom hev_dom ?_
  have hrate : Tendsto (fun k : ℕ ↦ ‖x₀ - xStar‖ ^ 2 / (2 * (γ : ℝ) * k)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity))
  refine squeeze_zero' (eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩)
    (eventually_atTop.mpr ⟨1, fun k hk ↦ pnpIsta_suboptimality_le A b hW hγ hstep x₀ hxStar_dom_W
      hk⟩) hrate
  have hdomk : ψ (pnpIstaIter A b W γ x₀ k) ≠ ⊤ := by
    rw [pnpIstaIter_eq_proxGradIter A b hW hγ]
    exact TauCeti.apply_proxGradIter_ne_top _ hψ
      (lowerSemicontinuous_inv_smul_symmDenoiserReg hW hγ)
      (convex_epigraph_inv_smul_symmDenoiserReg hW hγ) hγ x₀ hk
  have hle : symmPnPObj A b W (γ : ℝ)⁻¹ xStar ≤
      symmPnPObj A b W (γ : ℝ)⁻¹ (pnpIstaIter A b W γ x₀ k) := hmin (mem_univ _)
  rw [hobj_eq, hobj_eq,
    TauCeti.erealCompositeObj_eq_coe_compositeObj (ψ := ψ) (hψ.ne_bot xStar) hxStar_dom,
    TauCeti.erealCompositeObj_eq_coe_compositeObj (ψ := ψ) (hψ.ne_bot _) hdomk,
    EReal.coe_le_coe_iff] at hle
  linarith

/-- **Theorem 4.1 for PnP-ISTA (symmetric denoiser, general case)**:
when `W ∈ 𝕊ⁿ`, `σ(W) ⊂ [0, 1]`, `0 < γ`, `γ ‖A‖² ≤ 1`, and `N(A) ∩ fix(W) = {0}`,
`symmPnPObj A b W γ⁻¹` has a unique global minimizer `x*` and `pnpIstaIter A b W γ x₀ → x*`
for every initial guess `x₀`. -/
theorem pnpIsta_tendsto (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsSymmContractionMatrix W) {γ : ℝ≥0} (hγ : 0 < γ)
    (hstep : (γ : ℝ) * ‖A‖ ^ 2 ≤ 1)
    (hker : LinearMap.ker A.toEuclideanLin ⊓ LinearMap.ker (1 - W).toEuclideanLin = ⊥) :
    (∃! xStar : EuclideanSpace ℝ (Fin n),
        IsMinOn (symmPnPObj A b W (γ : ℝ)⁻¹) Set.univ xStar) ∧
      ∀ {xStar : EuclideanSpace ℝ (Fin n)},
        IsMinOn (symmPnPObj A b W (γ : ℝ)⁻¹) Set.univ xStar →
        ∀ x₀ : EuclideanSpace ℝ (Fin n),
          Tendsto (pnpIstaIter A b W γ x₀) atTop (𝓝 xStar) := by
  have hγinv : (0 : ℝ) < (γ : ℝ)⁻¹ := inv_pos.mpr (NNReal.coe_pos.mpr hγ)
  obtain ⟨hex, hconv⟩ := thm_convg_symm A b hW hγinv hker
  exact ⟨hex, fun hmin x₀ ↦ hconv hmin _ (pnpIsta_tendsto_obj A b hW hγ hstep hmin x₀)⟩

/-- **Theorem 4.1 for PnP-ISTA (symmetric denoiser + Corollary 3.1 forward model)**. -/
theorem pnpIsta_tendsto_of_isIrreducible
    {A : Matrix (Fin m) (Fin n) ℝ}
    (hAe : A.toEuclideanLin (EuclideanSpace.allOnes (Fin n)) ≠ 0)
    (b : EuclideanSpace ℝ (Fin m)) {W : Matrix (Fin n) (Fin n) ℝ}
    (hPSD : W.PosSemidef) (hIrr : W.IsIrreducible)
    (hStoch : W *ᵥ (fun _ : Fin n ↦ (1 : ℝ)) = fun _ : Fin n ↦ (1 : ℝ))
    {γ : ℝ≥0} (hγ : 0 < γ) (hstep : (γ : ℝ) * ‖A‖ ^ 2 ≤ 1) :
    (∃! xStar : EuclideanSpace ℝ (Fin n),
        IsMinOn (symmPnPObj A b W (γ : ℝ)⁻¹) Set.univ xStar) ∧
      ∀ {xStar : EuclideanSpace ℝ (Fin n)},
        IsMinOn (symmPnPObj A b W (γ : ℝ)⁻¹) Set.univ xStar →
        ∀ x₀ : EuclideanSpace ℝ (Fin n),
          Tendsto (pnpIstaIter A b W γ x₀) atTop (𝓝 xStar) := by
  have hγinv : (0 : ℝ) < (γ : ℝ)⁻¹ := inv_pos.mpr (NNReal.coe_pos.mpr hγ)
  have hW := isSymmContractionMatrix_of_posSemidef_nonneg_stochastic hPSD hIrr.nonneg hStoch
  obtain ⟨hex, hconv⟩ := thm_convg_symm_of_isIrreducible hAe b hPSD hIrr hStoch hγinv
  exact ⟨hex, fun hmin x₀ ↦ hconv hmin _ (pnpIsta_tendsto_obj A b hW hγ hstep hmin x₀)⟩

/-- **Theorem 4.1 for PnP-ISTA (symmetric denoiser + inpainting)**. -/
theorem pnpIsta_tendsto_inpainting
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : IsInpaintingMatrix A)
    (b : EuclideanSpace ℝ (Fin m)) {W : Matrix (Fin n) (Fin n) ℝ}
    (hPSD : W.PosSemidef) (hIrr : W.IsIrreducible)
    (hStoch : W *ᵥ (fun _ : Fin n ↦ (1 : ℝ)) = fun _ : Fin n ↦ (1 : ℝ))
    {γ : ℝ≥0} (hγ : 0 < γ) (hstep : (γ : ℝ) * ‖A‖ ^ 2 ≤ 1) :
    (∃! xStar : EuclideanSpace ℝ (Fin n),
        IsMinOn (symmPnPObj A b W (γ : ℝ)⁻¹) Set.univ xStar) ∧
      ∀ {xStar : EuclideanSpace ℝ (Fin n)},
        IsMinOn (symmPnPObj A b W (γ : ℝ)⁻¹) Set.univ xStar →
        ∀ x₀ : EuclideanSpace ℝ (Fin n),
          Tendsto (pnpIstaIter A b W γ x₀) atTop (𝓝 xStar) :=
  pnpIsta_tendsto_of_isIrreducible hA.toEuclideanLin_allOnes_ne_zero b hPSD hIrr hStoch hγ hstep

/-- **Theorem 4.1 for PnP-ISTA (symmetric denoiser + deblurring)**. -/
theorem pnpIsta_tendsto_deblurring [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsDeblurringMatrix A)
    (b : EuclideanSpace ℝ (Fin n)) {W : Matrix (Fin n) (Fin n) ℝ}
    (hPSD : W.PosSemidef) (hIrr : W.IsIrreducible)
    (hStoch : W *ᵥ (fun _ : Fin n ↦ (1 : ℝ)) = fun _ : Fin n ↦ (1 : ℝ))
    {γ : ℝ≥0} (hγ : 0 < γ) (hstep : (γ : ℝ) * ‖A‖ ^ 2 ≤ 1) :
    (∃! xStar : EuclideanSpace ℝ (Fin n),
        IsMinOn (symmPnPObj A b W (γ : ℝ)⁻¹) Set.univ xStar) ∧
      ∀ {xStar : EuclideanSpace ℝ (Fin n)},
        IsMinOn (symmPnPObj A b W (γ : ℝ)⁻¹) Set.univ xStar →
        ∀ x₀ : EuclideanSpace ℝ (Fin n),
          Tendsto (pnpIstaIter A b W γ x₀) atTop (𝓝 xStar) :=
  pnpIsta_tendsto_of_isIrreducible hA.toEuclideanLin_allOnes_ne_zero b hPSD hIrr hStoch hγ hstep

/-- **Theorem 4.1 for PnP-ISTA (symmetric denoiser + superresolution)**. -/
theorem pnpIsta_tendsto_superresolution
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : IsSuperresolutionMatrix A)
    (b : EuclideanSpace ℝ (Fin m)) {W : Matrix (Fin n) (Fin n) ℝ}
    (hPSD : W.PosSemidef) (hIrr : W.IsIrreducible)
    (hStoch : W *ᵥ (fun _ : Fin n ↦ (1 : ℝ)) = fun _ : Fin n ↦ (1 : ℝ))
    {γ : ℝ≥0} (hγ : 0 < γ) (hstep : (γ : ℝ) * ‖A‖ ^ 2 ≤ 1) :
    (∃! xStar : EuclideanSpace ℝ (Fin n),
        IsMinOn (symmPnPObj A b W (γ : ℝ)⁻¹) Set.univ xStar) ∧
      ∀ {xStar : EuclideanSpace ℝ (Fin n)},
        IsMinOn (symmPnPObj A b W (γ : ℝ)⁻¹) Set.univ xStar →
        ∀ x₀ : EuclideanSpace ℝ (Fin n),
          Tendsto (pnpIstaIter A b W γ x₀) atTop (𝓝 xStar) :=
  pnpIsta_tendsto_of_isIrreducible hA.toEuclideanLin_allOnes_ne_zero b hPSD hIrr hStoch hγ hstep

/-- Coupled PnP-FISTA state recursion `(x_k, y_k)` using Nesterov's momentum weights
`TauCeti.nesterovWeight`. -/
noncomputable def pnpFistaState (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (W : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ≥0)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)
  | 0 => (x₀, x₀)
  | k + 1 =>
    let p := pnpFistaState A b W γ x₀ k
    let xNext := pnpIstaStep A b W γ p.2
    (xNext,
      xNext + ((TauCeti.nesterovWeight k - 1) / TauCeti.nesterovWeight (k + 1)) • (xNext - p.1))

/-- Primal iterate `x_k` of PnP-FISTA. -/
noncomputable def pnpFistaX (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (W : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ≥0)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  (pnpFistaState A b W γ x₀ k).1

/-- Extrapolated iterate `y_k` of PnP-FISTA. -/
noncomputable def pnpFistaY (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (W : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ≥0)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) : EuclideanSpace ℝ (Fin n) :=
  (pnpFistaState A b W γ x₀ k).2

/-- Definitional unfolding of `pnpFistaX`. -/
theorem pnpFistaX_def (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (W : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ≥0)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    pnpFistaX A b W γ x₀ k = (pnpFistaState A b W γ x₀ k).1 := by
  rfl

/-- Definitional unfolding of `pnpFistaY`. -/
theorem pnpFistaY_def (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (W : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ≥0)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    pnpFistaY A b W γ x₀ k = (pnpFistaState A b W γ x₀ k).2 := by
  rfl

/-- Initial PnP-FISTA state. -/
@[simp, grind =]
theorem pnpFistaState_zero (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (W : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ≥0)
    (x₀ : EuclideanSpace ℝ (Fin n)) : pnpFistaState A b W γ x₀ 0 = (x₀, x₀) := by
  rfl

/-- Successor PnP-FISTA state. -/
@[simp, grind =]
theorem pnpFistaState_succ (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (W : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ≥0)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    pnpFistaState A b W γ x₀ (k + 1) =
      let p := pnpFistaState A b W γ x₀ k
      let xNext := pnpIstaStep A b W γ p.2
      (xNext,
        xNext + ((TauCeti.nesterovWeight k - 1) / TauCeti.nesterovWeight (k + 1)) •
          (xNext - p.1)) := by
  rfl

/-- Initial primal PnP-FISTA iterate. -/
@[simp, grind =]
theorem pnpFistaX_zero (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (W : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ≥0)
    (x₀ : EuclideanSpace ℝ (Fin n)) : pnpFistaX A b W γ x₀ 0 = x₀ := by
  rfl

/-- Initial extrapolated PnP-FISTA iterate. -/
@[simp, grind =]
theorem pnpFistaY_zero (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (W : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ≥0)
    (x₀ : EuclideanSpace ℝ (Fin n)) : pnpFistaY A b W γ x₀ 0 = x₀ := by
  rfl

/-- Successor primal PnP-FISTA iterate. -/
@[simp, grind =]
theorem pnpFistaX_succ (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (W : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ≥0)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    pnpFistaX A b W γ x₀ (k + 1) = pnpIstaStep A b W γ (pnpFistaY A b W γ x₀ k) := by
  rfl

/-- Successor extrapolated PnP-FISTA iterate. -/
@[simp, grind =]
theorem pnpFistaY_succ (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (W : Matrix (Fin n) (Fin n) ℝ) (γ : ℝ≥0)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    pnpFistaY A b W γ x₀ (k + 1) =
      let xNext := pnpIstaStep A b W γ (pnpFistaY A b W γ x₀ k)
      xNext + ((TauCeti.nesterovWeight k - 1) / TauCeti.nesterovWeight (k + 1)) •
        (xNext - pnpFistaX A b W γ x₀ k) := by
  rfl

/-- Identification of `pnpFistaState` with `TauCeti.fistaState`. -/
theorem pnpFistaState_eq_fistaState (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsSymmContractionMatrix W) {γ : ℝ≥0} (hγ : 0 < γ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    pnpFistaState A b W γ x₀ k =
      TauCeti.fistaState (fun z ↦ Aᵀ.toEuclideanLin (A.toEuclideanLin z - b))
        (fun z ↦ (((γ : ℝ)⁻¹ : ℝ) : EReal) * symmDenoiserReg W z) γ
        TauCeti.nesterovWeight x₀ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [pnpFistaState, TauCeti.fistaState_succ]
    rw [ih, pnpIstaStep_eq_proxGradStep A b hW hγ]

/-- Identification of `pnpFistaX` with `TauCeti.fistaX`. -/
theorem pnpFistaX_eq_fistaX (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsSymmContractionMatrix W) {γ : ℝ≥0} (hγ : 0 < γ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (k : ℕ) :
    pnpFistaX A b W γ x₀ k =
      TauCeti.fistaX (fun z ↦ Aᵀ.toEuclideanLin (A.toEuclideanLin z - b))
        (fun z ↦ (((γ : ℝ)⁻¹ : ℝ) : EReal) * symmDenoiserReg W z) γ
        TauCeti.nesterovWeight x₀ k := by
  rw [pnpFistaX_def, TauCeti.fistaX_def, pnpFistaState_eq_fistaState A b hW hγ]

/-- **PnP-FISTA `O(1 / k^2)` objective convergence rate** against any `z ∈ range W`. -/
theorem pnpFista_suboptimality_le (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsSymmContractionMatrix W) {γ : ℝ≥0} (hγ : 0 < γ)
    (hstep : (γ : ℝ) * ‖A‖ ^ 2 ≤ 1)
    (x₀ : EuclideanSpace ℝ (Fin n)) {z : EuclideanSpace ℝ (Fin n)}
    (hz : symmDenoiserReg W z ≠ ⊤) {k : ℕ} (hk : 1 ≤ k) :
    let ψ : EuclideanSpace ℝ (Fin n) → EReal :=
      fun u ↦ (((γ : ℝ)⁻¹ : ℝ) : EReal) * symmDenoiserReg W u
    TauCeti.compositeObj (Optimization.leastSquaresObj A.toEuclideanLin.toContinuousLinearMap b)
        ψ (pnpFistaX A b W γ x₀ k) -
        TauCeti.compositeObj
          (Optimization.leastSquaresObj A.toEuclideanLin.toContinuousLinearMap b) ψ z ≤
      2 * ‖x₀ - z‖ ^ 2 / ((γ : ℝ) * ((k : ℝ) + 1) ^ 2) := by
  intro ψ
  have hzψ : ψ z ≠ ⊤ := by
    intro htop
    dsimp only [ψ] at htop
    rw [← EReal.coe_toReal hz (symmDenoiserReg_ne_bot W z), ← EReal.coe_mul] at htop
    exact EReal.coe_ne_top _ htop
  have hlip := Optimization.hasLipschitzGrad_matrixLeastSquares A b
  have hconv := Optimization.convexOn_leastSquaresObj A.toEuclideanLin.toContinuousLinearMap b
  have heqX : (pnpFistaX A b W γ x₀) =
      TauCeti.fistaX (fun u ↦ Aᵀ.toEuclideanLin (A.toEuclideanLin u - b)) ψ γ
        TauCeti.nesterovWeight x₀ :=
    funext (pnpFistaX_eq_fistaX A b hW hγ x₀)
  rw [heqX]
  exact TauCeti.compositeObj_sub_le_of_isAcceleratedProxGradSeq_nesterovWeight
    (isProper_inv_smul_symmDenoiserReg hW hγ) (lowerSemicontinuous_inv_smul_symmDenoiserReg hW hγ)
    (convex_epigraph_inv_smul_symmDenoiserReg hW hγ) hγ
    (fun w y ↦ hlip.apply_le_add_inner_add_div_norm_sq y w)
    (fun u w ↦ hconv.add_inner_le_of_hasFDerivAt
      (g := fun z ↦ Aᵀ.toEuclideanLin (A.toEuclideanLin z - b)) (hlip.hasFDerivAt u) w)
    hstep
    (TauCeti.isAcceleratedProxGradSeq_fista _ ψ γ TauCeti.isNesterovWeightSeq_nesterovWeight x₀)
    hzψ hk

/-- **Unconditional objective convergence for PnP-FISTA**
(`symmPnPObj A b W γ⁻¹ (x_k) → f(x*)`). -/
theorem pnpFista_tendsto_obj (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsSymmContractionMatrix W) {γ : ℝ≥0} (hγ : 0 < γ)
    (hstep : (γ : ℝ) * ‖A‖ ^ 2 ≤ 1)
    {xStar : EuclideanSpace ℝ (Fin n)}
    (hmin : IsMinOn (symmPnPObj A b W (γ : ℝ)⁻¹) Set.univ xStar)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun k ↦ symmPnPObj A b W (γ : ℝ)⁻¹ (pnpFistaX A b W γ x₀ k))
      atTop (𝓝 (symmPnPObj A b W (γ : ℝ)⁻¹ xStar)) := by
  let ψ : EuclideanSpace ℝ (Fin n) → EReal :=
    fun u ↦ (((γ : ℝ)⁻¹ : ℝ) : EReal) * symmDenoiserReg W u
  have hγ' : (0 : ℝ) < γ := NNReal.coe_pos.mpr hγ
  have hγinv : (0 : ℝ) < (γ : ℝ)⁻¹ := inv_pos.mpr hγ'
  have hobj_eq : ∀ u, symmPnPObj A b W (γ : ℝ)⁻¹ u =
      TauCeti.erealCompositeObj
        (Optimization.leastSquaresObj A.toEuclideanLin.toContinuousLinearMap b) ψ u :=
    fun _ ↦ rfl
  simp only [hobj_eq]
  have hxStar_dom_W : symmDenoiserReg W xStar ≠ ⊤ := by
    have h0 : symmPnPObj A b W (γ : ℝ)⁻¹ xStar ≤ symmPnPObj A b W (γ : ℝ)⁻¹ 0 := hmin (mem_univ 0)
    rw [symmPnPObj_def, symmPnPObj_def, symmDenoiserReg_zero, mul_zero, add_zero] at h0
    intro htop
    rw [htop, EReal.coe_mul_top_of_pos hγinv, EReal.coe_add_top, top_le_iff] at h0
    exact EReal.coe_ne_top _ h0
  have hxStar_dom : ψ xStar ≠ ⊤ := by
    intro htop
    dsimp only [ψ] at htop
    rw [← EReal.coe_toReal hxStar_dom_W (symmDenoiserReg_ne_bot W xStar), ← EReal.coe_mul] at htop
    exact EReal.coe_ne_top _ htop
  have hψ := isProper_inv_smul_symmDenoiserReg hW hγ
  have htraj :=
    TauCeti.isAcceleratedProxGradSeq_fista (fun u ↦ Aᵀ.toEuclideanLin (A.toEuclideanLin u - b)) ψ γ
      TauCeti.isNesterovWeightSeq_nesterovWeight x₀
  have hev_dom : ∀ᶠ k in atTop, ψ (pnpFistaX A b W γ x₀ k) ≠ ⊤ := by
    rw [eventually_atTop]
    refine ⟨1, fun k hk ↦ ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    rw [pnpFistaX_eq_fistaX A b hW hγ]
    exact TauCeti.apply_x_succ_ne_top_of_isAcceleratedProxGradSeq hψ
      (lowerSemicontinuous_inv_smul_symmDenoiserReg hW hγ)
      (convex_epigraph_inv_smul_symmDenoiserReg hW hγ) hγ htraj m
  refine tendsto_erealCompositeObj_of_tendsto_sub hψ hxStar_dom hev_dom ?_
  have hden : Tendsto (fun k : ℕ ↦ (γ : ℝ) * ((k : ℝ) + 1) ^ 2) atTop atTop :=
    ((tendsto_pow_atTop two_ne_zero).comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).const_mul_atTop hγ'
  have hrate : Tendsto (fun k : ℕ ↦ 2 * ‖x₀ - xStar‖ ^ 2 / ((γ : ℝ) * ((k : ℝ) + 1) ^ 2))
      atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hden
  refine squeeze_zero' (eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩)
    (eventually_atTop.mpr ⟨1, fun k hk ↦ pnpFista_suboptimality_le A b hW hγ hstep x₀ hxStar_dom_W
      hk⟩) hrate
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hdomk : ψ (pnpFistaX A b W γ x₀ (m + 1)) ≠ ⊤ := by
    rw [pnpFistaX_eq_fistaX A b hW hγ]
    exact TauCeti.apply_x_succ_ne_top_of_isAcceleratedProxGradSeq hψ
      (lowerSemicontinuous_inv_smul_symmDenoiserReg hW hγ)
      (convex_epigraph_inv_smul_symmDenoiserReg hW hγ) hγ htraj m
  have hle : symmPnPObj A b W (γ : ℝ)⁻¹ xStar ≤
      symmPnPObj A b W (γ : ℝ)⁻¹ (pnpFistaX A b W γ x₀ (m + 1)) := hmin (mem_univ _)
  rw [hobj_eq, hobj_eq,
    TauCeti.erealCompositeObj_eq_coe_compositeObj (ψ := ψ) (hψ.ne_bot xStar) hxStar_dom,
    TauCeti.erealCompositeObj_eq_coe_compositeObj (ψ := ψ) (hψ.ne_bot _) hdomk,
    EReal.coe_le_coe_iff] at hle
  linarith

/-- **Theorem 4.1 for PnP-FISTA (symmetric denoiser, general case)** — resolves the iterate
convergence of PnP-FISTA highlighted in Section 5 (Conclusion):
when `W ∈ 𝕊ⁿ`, `σ(W) ⊂ [0, 1]`, `0 < γ`, `γ ‖A‖² ≤ 1`, and `N(A) ∩ fix(W) = {0}`,
`pnpFistaX A b W γ x₀ → x*` for every initial guess `x₀`. -/
theorem pnpFista_tendsto (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : IsSymmContractionMatrix W) {γ : ℝ≥0} (hγ : 0 < γ)
    (hstep : (γ : ℝ) * ‖A‖ ^ 2 ≤ 1)
    (hker : LinearMap.ker A.toEuclideanLin ⊓ LinearMap.ker (1 - W).toEuclideanLin = ⊥) :
    (∃! xStar : EuclideanSpace ℝ (Fin n),
        IsMinOn (symmPnPObj A b W (γ : ℝ)⁻¹) Set.univ xStar) ∧
      ∀ {xStar : EuclideanSpace ℝ (Fin n)},
        IsMinOn (symmPnPObj A b W (γ : ℝ)⁻¹) Set.univ xStar →
        ∀ x₀ : EuclideanSpace ℝ (Fin n),
          Tendsto (pnpFistaX A b W γ x₀) atTop (𝓝 xStar) := by
  have hγinv : (0 : ℝ) < (γ : ℝ)⁻¹ := inv_pos.mpr (NNReal.coe_pos.mpr hγ)
  obtain ⟨hex, hconv⟩ := thm_convg_symm A b hW hγinv hker
  exact ⟨hex, fun hmin x₀ ↦ hconv hmin _ (pnpFista_tendsto_obj A b hW hγ hstep hmin x₀)⟩

/-- **Theorem 4.1 for PnP-FISTA (symmetric denoiser + Corollary 3.1 forward model)**. -/
theorem pnpFista_tendsto_of_isIrreducible
    {A : Matrix (Fin m) (Fin n) ℝ}
    (hAe : A.toEuclideanLin (EuclideanSpace.allOnes (Fin n)) ≠ 0)
    (b : EuclideanSpace ℝ (Fin m)) {W : Matrix (Fin n) (Fin n) ℝ}
    (hPSD : W.PosSemidef) (hIrr : W.IsIrreducible)
    (hStoch : W *ᵥ (fun _ : Fin n ↦ (1 : ℝ)) = fun _ : Fin n ↦ (1 : ℝ))
    {γ : ℝ≥0} (hγ : 0 < γ) (hstep : (γ : ℝ) * ‖A‖ ^ 2 ≤ 1) :
    (∃! xStar : EuclideanSpace ℝ (Fin n),
        IsMinOn (symmPnPObj A b W (γ : ℝ)⁻¹) Set.univ xStar) ∧
      ∀ {xStar : EuclideanSpace ℝ (Fin n)},
        IsMinOn (symmPnPObj A b W (γ : ℝ)⁻¹) Set.univ xStar →
        ∀ x₀ : EuclideanSpace ℝ (Fin n),
          Tendsto (pnpFistaX A b W γ x₀) atTop (𝓝 xStar) := by
  have hγinv : (0 : ℝ) < (γ : ℝ)⁻¹ := inv_pos.mpr (NNReal.coe_pos.mpr hγ)
  have hW := isSymmContractionMatrix_of_posSemidef_nonneg_stochastic hPSD hIrr.nonneg hStoch
  obtain ⟨hex, hconv⟩ := thm_convg_symm_of_isIrreducible hAe b hPSD hIrr hStoch hγinv
  exact ⟨hex, fun hmin x₀ ↦ hconv hmin _ (pnpFista_tendsto_obj A b hW hγ hstep hmin x₀)⟩

/-- **Theorem 4.1 for PnP-FISTA (symmetric denoiser + inpainting)**. -/
theorem pnpFista_tendsto_inpainting
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : IsInpaintingMatrix A)
    (b : EuclideanSpace ℝ (Fin m)) {W : Matrix (Fin n) (Fin n) ℝ}
    (hPSD : W.PosSemidef) (hIrr : W.IsIrreducible)
    (hStoch : W *ᵥ (fun _ : Fin n ↦ (1 : ℝ)) = fun _ : Fin n ↦ (1 : ℝ))
    {γ : ℝ≥0} (hγ : 0 < γ) (hstep : (γ : ℝ) * ‖A‖ ^ 2 ≤ 1) :
    (∃! xStar : EuclideanSpace ℝ (Fin n),
        IsMinOn (symmPnPObj A b W (γ : ℝ)⁻¹) Set.univ xStar) ∧
      ∀ {xStar : EuclideanSpace ℝ (Fin n)},
        IsMinOn (symmPnPObj A b W (γ : ℝ)⁻¹) Set.univ xStar →
        ∀ x₀ : EuclideanSpace ℝ (Fin n),
          Tendsto (pnpFistaX A b W γ x₀) atTop (𝓝 xStar) :=
  pnpFista_tendsto_of_isIrreducible hA.toEuclideanLin_allOnes_ne_zero b hPSD hIrr hStoch hγ hstep

/-- **Theorem 4.1 for PnP-FISTA (symmetric denoiser + deblurring)**. -/
theorem pnpFista_tendsto_deblurring [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsDeblurringMatrix A)
    (b : EuclideanSpace ℝ (Fin n)) {W : Matrix (Fin n) (Fin n) ℝ}
    (hPSD : W.PosSemidef) (hIrr : W.IsIrreducible)
    (hStoch : W *ᵥ (fun _ : Fin n ↦ (1 : ℝ)) = fun _ : Fin n ↦ (1 : ℝ))
    {γ : ℝ≥0} (hγ : 0 < γ) (hstep : (γ : ℝ) * ‖A‖ ^ 2 ≤ 1) :
    (∃! xStar : EuclideanSpace ℝ (Fin n),
        IsMinOn (symmPnPObj A b W (γ : ℝ)⁻¹) Set.univ xStar) ∧
      ∀ {xStar : EuclideanSpace ℝ (Fin n)},
        IsMinOn (symmPnPObj A b W (γ : ℝ)⁻¹) Set.univ xStar →
        ∀ x₀ : EuclideanSpace ℝ (Fin n),
          Tendsto (pnpFistaX A b W γ x₀) atTop (𝓝 xStar) :=
  pnpFista_tendsto_of_isIrreducible hA.toEuclideanLin_allOnes_ne_zero b hPSD hIrr hStoch hγ hstep

/-- **Theorem 4.1 for PnP-FISTA (symmetric denoiser + superresolution)**. -/
theorem pnpFista_tendsto_superresolution
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : IsSuperresolutionMatrix A)
    (b : EuclideanSpace ℝ (Fin m)) {W : Matrix (Fin n) (Fin n) ℝ}
    (hPSD : W.PosSemidef) (hIrr : W.IsIrreducible)
    (hStoch : W *ᵥ (fun _ : Fin n ↦ (1 : ℝ)) = fun _ : Fin n ↦ (1 : ℝ))
    {γ : ℝ≥0} (hγ : 0 < γ) (hstep : (γ : ℝ) * ‖A‖ ^ 2 ≤ 1) :
    (∃! xStar : EuclideanSpace ℝ (Fin n),
        IsMinOn (symmPnPObj A b W (γ : ℝ)⁻¹) Set.univ xStar) ∧
      ∀ {xStar : EuclideanSpace ℝ (Fin n)},
        IsMinOn (symmPnPObj A b W (γ : ℝ)⁻¹) Set.univ xStar →
        ∀ x₀ : EuclideanSpace ℝ (Fin n),
          Tendsto (pnpFistaX A b W γ x₀) atTop (𝓝 xStar) :=
  pnpFista_tendsto_of_isIrreducible hA.toEuclideanLin_allOnes_ne_zero b hPSD hIrr hStoch hγ hstep

end SymmetricAlgorithms

end Papers.arxiv_2411_01027
