module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiyong Zheng, Fengxia Liu, Kun Tian, "On
   the MacWilliams Theorem over Codes and Lattices", arXiv:2407.20874,
   https://arxiv.org/abs/2407.20874. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Analysis.Lattice.Dual
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Algebra.Module.ZLattice.Covolume
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.BilinearForm.DualLattice
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence

import CslibFrontier.Foundations.Analysis.Lattice.Covolume
import CslibFrontier.Foundations.Analysis.Lattice.Fourier
import CslibFrontier.Foundations.Analysis.Lattice.Poisson
import Mathlib.Algebra.Module.ZLattice.Summable
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Poisson Summation over Full-Rank Lattices and the Jacobi–Poisson Formula

Formalization of Lemma 4.1 (`main.tex:372-382`) and the Jacobi–Poisson formula for lattice theta
functions (`main.tex:108-122, 384`) from Zheng–Liu–Tian (`arXiv:2407.20874`),
"On the MacWilliams Theorem over Codes and Lattices".

## Main definitions

* `Papers.arxiv_2407_20874.dualLattice`: the Euclidean dual lattice $\Lambda^*$ as
  `LinearMap.BilinForm.dualSubmodule (innerₗ E) L`.
* `Papers.arxiv_2407_20874.latticeTheta`: the lattice theta function
  $\theta_\Lambda(e^{\pi i \tau}) = \sum_{x \in \Lambda} e^{\pi i \tau \|x\|^2}$.

## Main results

* `Papers.arxiv_2407_20874.fourier_eq_integral_exp`: matches Mathlib's `𝓕 f x` with the paper's
  $\mathrm{FT}f(x) = \int f(\xi) e^{-2\pi i \langle x, \xi \rangle} d\xi$ (`main.tex:364`).
* `Papers.arxiv_2407_20874.lattice_poisson_summation` (Lemma 4.1, `main.tex:372-382`, repaired
  with continuity of `f`): under `Continuous f` together with (V1) integrability, (V2) compactly
  uniform convergence of $\sum_{x \in \Lambda} \|f(x + u)\|$, and (V3) absolute summability of
  $\mathcal{F}f$ on $\Lambda^*$,
  $$\sum_{x \in \Lambda} f(x) = \frac{1}{\mathrm{covolume}(\Lambda)}
    \sum_{w \in \Lambda^*} \mathcal{F}f(w).$$
* `Papers.arxiv_2407_20874.lemma_4_1_counterexample_without_continuity`: explicit Case-1
  counterexample showing that `Continuous f` cannot be omitted from Lemma 4.1 (`f = 1_{0}` on `ℤ`).
* `Papers.arxiv_2407_20874.jacobi_poisson_formula` (Eq. 1.5 with the true exponent `n/2`):
  $$\theta_{\Lambda^*}(e^{\pi i \tau}) = \mathrm{covolume}(\Lambda)
    \left(\frac{i}{\tau}\right)^{n/2} \theta_\Lambda(e^{-\pi i / \tau})$$
  for $\mathrm{Im}(\tau) > 0$.
* `Papers.arxiv_2407_20874.eq_1_5_pi_exponent_counterexample`: witnesses that the literal
  exponent `π / 2` printed in Eq. (1.5) (`main.tex:120`) fails for $\Lambda = \mathbb{Z}$,
  $\tau = 2i$.
-/

public section

noncomputable section

namespace Papers.arxiv_2407_20874

open Module MeasureTheory TopologicalSpace Filter Asymptotics
open scoped FourierTransform RealInnerProductSpace Topology

/-! ### Dual Lattice and Fourier Convention -/

/-- The dual lattice $\Lambda^* = \{x \in E \mid \forall y \in \Lambda,\;
\langle x, y \rangle \in \mathbb{Z}\}$ of a $\mathbb{Z}$-lattice $\Lambda \subseteq E$, using
Mathlib's `LinearMap.BilinForm.dualSubmodule`. -/
abbrev dualLattice {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : Submodule ℤ E) : Submodule ℤ E :=
  LinearMap.BilinForm.dualSubmodule (innerₗ E) L

/-- Membership characterization of the Euclidean dual lattice `dualLattice L`. -/
theorem mem_dualLattice {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : Submodule ℤ E} {x : E} :
    x ∈ dualLattice L ↔ ∀ y ∈ L, ⟪x, y⟫ ∈ (1 : Submodule ℤ ℝ) :=
  LinearMap.BilinForm.mem_dualSubmodule (B := innerₗ E)

/-- Mathlib's Fourier transform `𝓕 f x` agrees verbatim with the convention
$\mathrm{FT}f(x) = \int f(\xi) e^{-2\pi i \langle x, \xi \rangle} d\xi$ (`main.tex:364`). -/
theorem fourier_eq_integral_exp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (f : E → ℂ) (x : E) :
    𝓕 f x = ∫ ξ : E, f ξ * Complex.exp (-2 * Real.pi * Complex.I * (⟪x, ξ⟫ : ℂ)) := by
  rw [Real.fourier_eq']
  refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
  dsimp only
  rw [real_inner_comm ξ x, smul_eq_mul, mul_comm]
  congr 2
  push_cast
  ring

/-! ### Lemma 4.1: Poisson Summation Formula over Lattices (`main.tex:372-382`) -/

section LatticePoissonProof

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- From compactly uniform convergence of `∑ x ∈ L, ‖f (x + u)‖` (V2) and continuity of `f`,
the lattice periodization `u ↦ ∑' x : L, f (u + x)` is continuous on `E`. -/
private theorem continuous_tsum_translate_of_V2 [ProperSpace E] (L : Submodule ℤ E)
    {f : E → ℂ} (hcont : Continuous f)
    (hV2 : ∀ K : Set E, IsCompact K →
      TendstoUniformlyOn
        (fun (s : Finset L) (u : E) ↦ ∑ x ∈ s, ‖f ((x : E) + u)‖)
        (fun u : E ↦ ∑' x : L, ‖f ((x : E) + u)‖) atTop K) :
    Continuous (fun u : E ↦ ∑' x : L, f (u + (x : E))) := by
  classical
  have hcomm : (fun u : E ↦ ∑' x : L, f (u + (x : E))) =
      (fun u : E ↦ ∑' x : L, f ((x : E) + u)) := by
    funext u; congr 1 with x; rw [add_comm]
  rw [hcomm, continuous_iff_continuousAt]
  intro u₀
  have hK : IsCompact (Metric.closedBall u₀ 1) := isCompact_closedBall u₀ 1
  have hunif_norm := hV2 (Metric.closedBall u₀ 1) hK
  -- First deduce pointwise absolute summability on the closed ball `K`.
  have hsumm : ∀ u ∈ Metric.closedBall u₀ 1, Summable (fun x : L ↦ ‖f ((x : E) + u)‖) := by
    intro u hu
    exact ⟨∑' x : L, ‖f ((x : E) + u)‖, hunif_norm.tendsto_at hu⟩
  -- Upgrade compactly uniform convergence of the norm series to the complex series itself.
  have hunif :
      TendstoUniformlyOn
        (fun (s : Finset L) (u : E) ↦ ∑ x ∈ s, f ((x : E) + u))
        (fun u : E ↦ ∑' x : L, f ((x : E) + u)) atTop (Metric.closedBall u₀ 1) := by
    rw [Metric.tendstoUniformlyOn_iff] at hunif_norm ⊢
    intro ε hε
    filter_upwards [hunif_norm ε hε] with s hs u hu
    have hsn : Summable (fun x : L ↦ ‖f ((x : E) + u)‖) := hsumm u hu
    have hsc : Summable (fun x : L ↦ f ((x : E) + u)) := hsn.of_norm
    let tail : L → ℂ := fun x ↦ if x ∈ s then 0 else f ((x : E) + u)
    have htail_norm : Summable (fun x : L ↦ ‖tail x‖) := by
      refine hsn.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun x ↦ ?_
      dsimp [tail]; split_ifs <;> simp
    have htail_eq : (∑' x : L, f ((x : E) + u)) - ∑ x ∈ s, f ((x : E) + u) =
        ∑' x : L, tail x := by
      have hdecomp : ∀ x : L, f ((x : E) + u) =
          (if x ∈ s then f ((x : E) + u) else 0) + tail x := fun x ↦ by
        dsimp [tail]; split_ifs <;> simp
      have hfin : Summable (fun x : L ↦ if x ∈ s then f ((x : E) + u) else 0) :=
        summable_of_ne_finset_zero (s := s) fun x hx ↦ ite_eq_right hx
      have htsum_eq : ∑' x : L, f ((x : E) + u) =
          (∑ x ∈ s, f ((x : E) + u)) + ∑' x : L, tail x := by
        calc
          ∑' x : L, f ((x : E) + u)
              = ∑' x : L, ((if x ∈ s then f ((x : E) + u) else 0) + tail x) := by
                congr 1 with x; exact hdecomp x
          _ = (∑' x : L, if x ∈ s then f ((x : E) + u) else 0) + ∑' x : L, tail x :=
                hfin.tsum_add htail_norm.of_norm
          _ = (∑ x ∈ s, f ((x : E) + u)) + ∑' x : L, tail x := by
                rw [tsum_eq_sum (s := s) fun x hx ↦ ite_eq_right hx]
                simp
      exact sub_eq_of_eq_add' htsum_eq
    have htail_norm_eq :
        (∑' x : L, ‖f ((x : E) + u)‖) - ∑ x ∈ s, ‖f ((x : E) + u)‖ =
          ∑' x : L, ‖tail x‖ := by
      have hdecomp : ∀ x : L, ‖f ((x : E) + u)‖ =
          (if x ∈ s then ‖f ((x : E) + u)‖ else 0) + ‖tail x‖ := fun x ↦ by
        dsimp [tail]; split_ifs <;> simp
      have hfin : Summable (fun x : L ↦ if x ∈ s then ‖f ((x : E) + u)‖ else 0) :=
        summable_of_ne_finset_zero (s := s) fun x hx ↦ ite_eq_right hx
      have htsum_eq : ∑' x : L, ‖f ((x : E) + u)‖ =
          (∑ x ∈ s, ‖f ((x : E) + u)‖) + ∑' x : L, ‖tail x‖ := by
        calc
          ∑' x : L, ‖f ((x : E) + u)‖
              = ∑' x : L, ((if x ∈ s then ‖f ((x : E) + u)‖ else 0) + ‖tail x‖) := by
                congr 1 with x; exact hdecomp x
          _ = (∑' x : L, if x ∈ s then ‖f ((x : E) + u)‖ else 0) + ∑' x : L, ‖tail x‖ :=
                hfin.tsum_add htail_norm
          _ = (∑ x ∈ s, ‖f ((x : E) + u)‖) + ∑' x : L, ‖tail x‖ := by
                rw [tsum_eq_sum (s := s) fun x hx ↦ ite_eq_right hx]
                simp
      exact sub_eq_of_eq_add' htsum_eq
    have hdist_le :
        dist (∑' x : L, f ((x : E) + u)) (∑ x ∈ s, f ((x : E) + u)) ≤
          dist (∑' x : L, ‖f ((x : E) + u)‖) (∑ x ∈ s, ‖f ((x : E) + u)‖) := by
      rw [dist_eq_norm, htail_eq, Real.dist_eq, htail_norm_eq,
        abs_of_nonneg (tsum_nonneg fun _ ↦ norm_nonneg _)]
      exact norm_tsum_le_tsum_norm htail_norm
    exact lt_of_le_of_lt hdist_le (hs u hu)
  have hcontOn : ContinuousOn (fun u : E ↦ ∑' x : L, f ((x : E) + u)) (Metric.closedBall u₀ 1) :=
    hunif.continuousOn (Filter.Frequently.of_forall fun s ↦ by fun_prop)
  exact hcontOn.continuousAt (Metric.closedBall_mem_nhds u₀ zero_lt_one)

section BasisReconstruction

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
variable (b : Basis ι ℤ L)

omit [FiniteDimensional ℝ E] in
private theorem inner_nondeg : (innerₗ E).Nondegenerate := by
  constructor <;> intro x hx <;> exact inner_self_eq_zero.mp (hx x)

private def dualRealBasis : Basis ι ℝ E :=
  LinearMap.BilinForm.dualBasis (innerₗ E) inner_nondeg (b.ofZLatticeBasis ℝ)

private theorem dual_span_eq :
    dualLattice L = Submodule.span ℤ (Set.range (dualRealBasis L b)) := by
  conv_lhs => rw [← b.ofZLatticeBasis_span ℝ]
  exact LinearMap.BilinForm.dualSubmodule_span_of_basis (innerₗ E) inner_nondeg _

private def dualIntBasis : Basis ι ℤ (dualLattice L) :=
  ((dualRealBasis L b).restrictScalars ℤ).map (LinearEquiv.ofEq _ _ (dual_span_eq L b).symm)

private def dualIdx : (ι → ℤ) ≃ₗ[ℤ] dualLattice L :=
  (dualIntBasis L b).equivFun.symm

private theorem inner_b_dualIdx (n : ι → ℤ) (i : ι) :
    ⟪(b i : E), (dualIdx L b n : E)⟫ = n i := by
  rw [dualIdx, Basis.equivFun_symm_apply]
  simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, inner_sum,
    ← Int.cast_smul_eq_zsmul ℝ, inner_smul_right]
  have hcoe (j : ι) : (dualIntBasis L b j : E) = dualRealBasis L b j := by simp [dualIntBasis]
  simp_rw [hcoe]
  have h (j : ι) : ⟪(b i : E), dualRealBasis L b j⟫ = if i = j then 1 else 0 := by
    simpa only [dualRealBasis, Basis.ofZLatticeBasis_apply, innerₗ_apply_apply] using
      (LinearMap.BilinForm.apply_dualBasis_right inner_nondeg ⟨fun x y ↦ real_inner_comm y x⟩
        (b.ofZLatticeBasis ℝ) i j)
  simp [h]

private theorem inner_dualIdx (n : ι → ℤ) (x : E) :
    ⟪x, (dualIdx L b n : E)⟫ = ∑ i, (b.ofZLatticeBasis ℝ).equivFun x i * n i := by
  conv_lhs => rw [← (b.ofZLatticeBasis ℝ).sum_repr x]
  simp only [sum_inner, inner_smul_left, RCLike.conj_to_real, Basis.ofZLatticeBasis_apply,
    inner_b_dualIdx, Basis.equivFun_apply]

private theorem mFourier_dualIdx (n : ι → ℤ) (x : E) :
    UnitAddTorus.mFourier n (fun i ↦ ((b.ofZLatticeBasis ℝ).equivFun x i : UnitAddCircle)) =
      (Real.fourierChar ⟪x, (dualIdx L b n : E)⟫ : ℂ) := by
  rw [inner_dualIdx, Real.fourierChar_apply]
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, fourier_coe_apply,
    Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_intCast,
    Finset.mul_sum, Finset.sum_mul, Complex.exp_sum]
  exact Finset.prod_congr rfl fun _ _ ↦ congrArg Complex.exp (by push_cast; ring)

omit [FiniteDimensional ℝ E] [Fintype ι] [DecidableEq ι]
  [DiscreteTopology L] [IsZLattice ℝ L] in
private theorem periodic_mk_basis (i : ι) :
    Function.Periodic (fun t : ℝ ↦ (Submodule.Quotient.mk (t • (b i : E)) : E ⧸ L)) 1 :=
  fun t ↦ by simp [add_smul, (Submodule.Quotient.mk_eq_zero L).mpr (b i).property]

private def torusMap (x : UnitAddTorus ι) : E ⧸ L :=
  ∑ i, (periodic_mk_basis L b i).lift (x i)

omit [DecidableEq ι] in
private theorem torusMap_coe (x : ι → ℝ) :
    torusMap L b (fun i ↦ (x i : UnitAddCircle)) =
      Submodule.Quotient.mk ((b.ofZLatticeBasis ℝ).equivFun.symm x) := by
  simp only [torusMap, Function.Periodic.lift_coe, Basis.equivFun_symm_apply,
    Basis.ofZLatticeBasis_apply]
  exact (map_sum L.mkQ _ _).symm

omit [FiniteDimensional ℝ E] [DecidableEq ι] [DiscreteTopology L] [IsZLattice ℝ L] in
private theorem continuous_torusMap : Continuous (torusMap L b) :=
  continuous_finsetSum _ fun i _ ↦ by
    have hl : Continuous (periodic_mk_basis L b i).lift :=
      isQuotientMap_quotient_mk'.continuous_iff.mpr
        (continuous_quotient_mk'.comp (continuous_id.smul continuous_const))
    exact hl.comp (continuous_apply i)

private def torusPer (f : E → ℂ) (x : UnitAddTorus ι) : ℂ :=
  QuotientAddGroup.automorphize f (torusMap L b x)

omit [DecidableEq ι] in
private theorem torusPer_coe (f : E → ℂ) (x : ι → ℝ) :
    torusPer L b f (fun i ↦ (x i : UnitAddCircle)) =
      ∑' z : L, f ((b.ofZLatticeBasis ℝ).equivFun.symm x + z) := by
  unfold torusPer
  rw [torusMap_coe]
  exact (L.toAddSubgroup.equivOp.tsum_eq
    (fun z ↦ f (z +ᵥ (b.ofZLatticeBasis ℝ).equivFun.symm x))).symm

omit [Fintype ι] [DecidableEq ι] in
private theorem basis_img_fundDom [Finite ι] :
    (b.ofZLatticeBasis ℝ).equivFun '' ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ) =
      Set.pi Set.univ (fun _ : ι ↦ Set.Ico (0 : ℝ) 1) := by
  rw [LinearEquiv.image_eq_preimage_symm]
  ext x
  change (∀ i, (b.ofZLatticeBasis ℝ).repr ((b.ofZLatticeBasis ℝ).equivFun.symm x) i ∈
    Set.Ico 0 1) ↔ _
  simp only [← Basis.equivFun_apply, LinearEquiv.apply_symm_apply, Set.mem_pi,
    Set.mem_univ, forall_const]

variable [MeasurableSpace E] [BorelSpace E]

private theorem mFourierCoeff_torusPer (f : E → ℂ) (hf : Integrable f) (n : ι → ℤ) :
    UnitAddTorus.mFourierCoeff (torusPer L b f) n =
      (ZLattice.covolume L)⁻¹ • 𝓕 f (dualIdx L b n) := by
  let B := (b.ofZLatticeBasis ℝ).equivFun.symm
  let g : E → ℂ := fun x ↦ (Real.fourierChar (-⟪x, (dualIdx L b n : E)⟫) : ℂ) *
    ∑' z : L, f (x + z)
  have hm (u : ι → ℝ) :
      UnitAddTorus.mFourier (-n) (fun i ↦ (u i : UnitAddCircle)) =
        (Real.fourierChar (-⟪B u, (dualIdx L b n : E)⟫) : ℂ) := by
    simpa only [B, LinearEquiv.apply_symm_apply, map_neg, Submodule.coe_neg, inner_neg_right]
      using mFourier_dualIdx L b (-n) (B u)
  rw [UnitAddTorus.mFourierCoeff_eq_integral _ _ 0]
  simp only [Pi.zero_apply, zero_add, hm, torusPer_coe, smul_eq_mul]
  change (∫ u in {u : ι → ℝ | ∀ i, u i ∈ Set.Ioc 0 1}, g (B u)) = _
  have hsets : {u : ι → ℝ | ∀ i, u i ∈ Set.Ioc 0 1} =ᵐ[volume]
      Set.pi Set.univ (fun _ : ι ↦ Set.Ico (0 : ℝ) 1) := by
    have heq : {u : ι → ℝ | ∀ i, u i ∈ Set.Ioc 0 1} =
        Set.pi Set.univ (fun _ : ι ↦ Set.Ioc (0 : ℝ) 1) := by ext; simp
    rw [heq]
    exact
      (Measure.univ_pi_Ioc_ae_eq_Icc (μ := fun _ : ι ↦ (volume : Measure ℝ))
        (f := fun _ ↦ 0) (g := fun _ ↦ 1)).trans
        (Measure.univ_pi_Ico_ae_eq_Icc (μ := fun _ : ι ↦ (volume : Measure ℝ))).symm
  rw [setIntegral_congr_set hsets, ← basis_img_fundDom L b, ZLattice.setIntegral_comp_basis b g]
  congr 1
  exact ZLattice.integral_fourierChar_tsum_translate
    (ZLattice.isAddFundamentalDomain b volume) hf (dualIdx L b n).property

omit [Fintype ι] [DecidableEq ι] in
include b in
private theorem poisson_of_continuous_periodization [Finite ι]
    (f : E → ℂ) (hcontPer : Continuous (fun u : E ↦ ∑' z : L, f (u + z)))
    (hV1 : Integrable f)
    (hV3 : Summable (fun w : dualLattice L ↦ 𝓕 f w)) (x : E) :
    (∑' z : L, f (x + z)) =
      (ZLattice.covolume L : ℂ)⁻¹ *
        ∑' w : dualLattice L, 𝓕 f w * (Real.fourierChar ⟪x, (w : E)⟫ : ℂ) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  have hcontAuto : Continuous (QuotientAddGroup.automorphize f : E ⧸ L.toAddSubgroup → ℂ) := by
    apply isQuotientMap_quotient_mk'.continuous_iff.mpr
    change Continuous (fun u : E ↦ ∑' z : L.toAddSubgroup.op, f (z +ᵥ u))
    have heq : (fun u : E ↦ ∑' z : L.toAddSubgroup.op, f (z +ᵥ u)) =
        (fun u : E ↦ ∑' z : L, f (u + z)) := by
      funext u
      exact (L.toAddSubgroup.equivOp.tsum_eq (fun z ↦ f (z +ᵥ u))).symm
    rwa [heq]
  let P : C(UnitAddTorus ι, ℂ) := ⟨torusPer L b f, hcontAuto.comp (continuous_torusMap L b)⟩
  have hcoeff (n : ι → ℤ) : UnitAddTorus.mFourierCoeff P n =
      (ZLattice.covolume L)⁻¹ • 𝓕 f (dualIdx L b n) :=
    mFourierCoeff_torusPer L b f hV1 n
  have hsum : Summable (UnitAddTorus.mFourierCoeff P) := by
    have h1 := ((dualIdx L b).toEquiv.summable_iff.mpr hV3).const_smul ((ZLattice.covolume L)⁻¹)
    convert h1 using 1
    exact funext hcoeff
  have hval : ∑' z : L, f (x + z) =
      P (fun i ↦ ((b.ofZLatticeBasis ℝ).equivFun x i : UnitAddCircle)) := by
    change ∑' z : L, f (x + z) =
      torusPer L b f (fun i ↦ ((b.ofZLatticeBasis ℝ).equivFun x i : UnitAddCircle))
    simpa only [LinearEquiv.symm_apply_apply] using
      (torusPer_coe L b f ((b.ofZLatticeBasis ℝ).equivFun x)).symm
  rw [hval, ← (UnitAddTorus.hasSum_mFourier_series_apply_of_summable hsum _).tsum_eq]
  simp only [hcoeff, smul_eq_mul, mFourier_dualIdx, Complex.real_smul,
    Complex.ofReal_inv, mul_assoc, tsum_mul_left]
  exact congrArg _ ((dualIdx L b).toEquiv.tsum_eq
    fun w ↦ 𝓕 f w * (Real.fourierChar ⟪x, (w : E)⟫ : ℂ))

end BasisReconstruction

/-- Shifted **Lemma 4.1** (`main.tex:372-382`, repaired with `Continuous f`): Poisson summation
formula for a continuous function $f : E \to \mathbb{C}$ satisfying (V1), (V2), and (V3) over a
full-rank lattice $L \subseteq E$. -/
theorem lattice_poisson_summation_shift [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (f : E → ℂ) (hcont : Continuous f)
    (hV1 : Integrable f)
    (hV2 : ∀ K : Set E, IsCompact K →
      TendstoUniformlyOn
        (fun (s : Finset L) (u : E) ↦ ∑ x ∈ s, ‖f ((x : E) + u)‖)
        (fun u : E ↦ ∑' x : L, ‖f ((x : E) + u)‖) atTop K)
    (hV3 : Summable (fun w : dualLattice L ↦ ‖𝓕 f w‖))
    (u : E) :
    (∑' x : L, f (u + (x : E))) =
      (ZLattice.covolume L : ℂ)⁻¹ *
        ∑' w : dualLattice L, 𝓕 f w * (Real.fourierChar ⟪u, (w : E)⟫ : ℂ) := by
  let b := Module.Free.chooseBasis ℤ L
  exact poisson_of_continuous_periodization L b f
    (continuous_tsum_translate_of_V2 L hcont hV2) hV1 hV3.of_norm u

/-- **Lemma 4.1** (`main.tex:372-382`, repaired with `Continuous f`): Poisson summation formula
over a full-rank lattice $\Lambda \subseteq E$:
$$\sum_{x \in \Lambda} f(x) = \frac{1}{\det(\Lambda)} \sum_{w \in \Lambda^*} \mathrm{FT}f(w),$$
under continuity of $f$ together with (V1), (V2), and (V3). -/
theorem lattice_poisson_summation [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (f : E → ℂ) (hcont : Continuous f)
    (hV1 : Integrable f)
    (hV2 : ∀ K : Set E, IsCompact K →
      TendstoUniformlyOn
        (fun (s : Finset L) (u : E) ↦ ∑ x ∈ s, ‖f ((x : E) + u)‖)
        (fun u : E ↦ ∑' x : L, ‖f ((x : E) + u)‖) atTop K)
    (hV3 : Summable (fun w : dualLattice L ↦ ‖𝓕 f w‖)) :
    (∑' x : L, f x) = (ZLattice.covolume L : ℂ)⁻¹ * ∑' w : dualLattice L, 𝓕 f w := by
  simpa using lattice_poisson_summation_shift L f hcont hV1 hV2 hV3 0

end LatticePoissonProof

/-! ### Case-1 Counterexample for Lemma 4.1 Without Continuity (`main.tex:372-382`) -/

/-- Case-1 counterexample to Lemma 4.1 (`main.tex:372-382`) if `Continuous f` is omitted:
on the rank-1 integer lattice `L = ℤ ⊆ ℝ`, the point indicator `f = 1_{0}` satisfies (V1), (V2),
and (V3), yet `∑_{x ∈ L} f(x) = 1 ≠ 0 = (covolume L)⁻¹ ∑_{w ∈ L*} FTf(w)`. -/
theorem lemma_4_1_counterexample_without_continuity :
    ∃ (L : Submodule ℤ ℝ) (_ : DiscreteTopology L) (_ : IsZLattice ℝ L) (f : ℝ → ℂ),
      Integrable f ∧
      (∀ K : Set ℝ, IsCompact K →
        TendstoUniformlyOn
          (fun (s : Finset L) (u : ℝ) ↦ ∑ x ∈ s, ‖f ((x : ℝ) + u)‖)
          (fun u : ℝ ↦ ∑' x : L, ‖f ((x : ℝ) + u)‖) atTop K) ∧
      Summable (fun w : dualLattice L ↦ ‖𝓕 f w‖) ∧
      (∑' x : L, f x) ≠ (ZLattice.covolume L : ℂ)⁻¹ * ∑' w : dualLattice L, 𝓕 f w := by
  classical
  let b : Basis (Fin 1) ℝ ℝ := Basis.singleton (Fin 1) ℝ
  let L : Submodule ℤ ℝ := Submodule.span ℤ (Set.range b)
  have hdisc : DiscreteTopology L := inferInstance
  have hlat : IsZLattice ℝ L := inferInstance
  let f : ℝ → ℂ := fun x ↦ if x = 0 then 1 else 0
  have hae : f =ᵐ[volume] (0 : ℝ → ℂ) := by
    filter_upwards [ae_iff.mpr (show volume {x : ℝ | ¬x ≠ 0} = 0 by
      simp [Set.ofPred_eq_eq_singleton])] with x hx
    simp [f, hx]
  have hV1 : Integrable f := (integrable_zero ℝ ℂ volume).congr hae.symm
  have hF0 : ∀ w : ℝ, 𝓕 f w = 0 := by
    intro w
    rw [Real.fourier_eq]
    have hae' : (fun ξ : ℝ ↦ Real.fourierChar (-⟪ξ, w⟫) • f ξ) =ᵐ[volume] fun _ ↦ 0 := by
      filter_upwards [hae] with ξ hξ
      simp [hξ]
    rw [integral_congr_ae hae', integral_zero]
  have hV3 : Summable (fun w : dualLattice L ↦ ‖𝓕 f w‖) := by
    simp [hF0]
  have hmemZ : ∀ x : L, ∃ m : ℤ, (x : ℝ) = m := by
    intro ⟨x, hx⟩
    rw [Submodule.mem_span_range_iff_exists_fun] at hx
    obtain ⟨c, hc⟩ := hx
    refine ⟨c 0, ?_⟩
    simpa [b, zsmul_eq_mul] using hc.symm
  have hV2 : ∀ K : Set ℝ, IsCompact K →
      TendstoUniformlyOn
        (fun (s : Finset L) (u : ℝ) ↦ ∑ x ∈ s, ‖f ((x : ℝ) + u)‖)
        (fun u : ℝ ↦ ∑' x : L, ‖f ((x : ℝ) + u)‖) atTop K := by
    intro K hK
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
    let N : ℤ := Int.ceil (max R 0) + 1
    let toL : ℤ → L := fun m ↦ ⟨(m : ℝ), by
      have hm : (m : ℝ) = m • b 0 := by simp [b, zsmul_eq_mul]
      rw [hm]
      exact Submodule.smul_mem L m (Submodule.subset_span ⟨0, rfl⟩)⟩
    let s₀ : Finset L := (Finset.Icc (-N) N).image toL
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    refine Filter.eventually_atTop.mpr ⟨s₀, fun s hs u hu ↦ ?_⟩
    have huR : |u| ≤ max R 0 := by
      have h1 : |u| ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hu
      exact h1.trans (le_max_left _ _)
    have hzero : ∀ x : L, x ∉ s → ‖f ((x : ℝ) + u)‖ = 0 := by
      intro x hx
      obtain ⟨m, hm⟩ := hmemZ x
      have hne : (x : ℝ) + u ≠ 0 := by
        intro h0
        have hmabs : |(m : ℝ)| ≤ max R 0 := by
          have : (m : ℝ) = -u := by linarith
          rw [this, abs_neg]
          exact huR
        have hleN : -N ≤ m ∧ m ≤ N := by
          have h1 : (m : ℝ) ≤ (N : ℝ) := by
            have := (abs_le.mp hmabs).2
            have hceil : max R 0 ≤ (Int.ceil (max R 0) : ℝ) := Int.le_ceil _
            dsimp [N]; push_cast; linarith
          have h2 : (-N : ℝ) ≤ (m : ℝ) := by
            have := (abs_le.mp hmabs).1
            have hceil : max R 0 ≤ (Int.ceil (max R 0) : ℝ) := Int.le_ceil _
            dsimp [N]; push_cast; linarith
          exact ⟨by exact_mod_cast h2, by exact_mod_cast h1⟩
        have hxin : x ∈ s₀ := by
          refine Finset.mem_image.mpr ⟨m, Finset.mem_Icc.mpr hleN, ?_⟩
          ext; exact hm.symm
        exact hx (hs hxin)
      simp [f, hne]
    have htsum_eq : ∑' x : L, ‖f ((x : ℝ) + u)‖ = ∑ x ∈ s, ‖f ((x : ℝ) + u)‖ :=
      tsum_eq_sum hzero
    simpa [htsum_eq] using hε
  have hlhs : (∑' x : L, f x) = 1 := by
    rw [tsum_eq_single (0 : L)]
    · simp [f]
    · intro x hx
      have hne : (x : ℝ) ≠ 0 := by simpa using hx
      simp [f, hne]
  have hrhs : (ZLattice.covolume L : ℂ)⁻¹ * ∑' w : dualLattice L, 𝓕 f w = 0 := by
    simp [hF0]
  refine ⟨L, hdisc, hlat, f, hV1, hV2, hV3, ?_⟩
  rw [hlhs, hrhs]
  exact one_ne_zero

/-! ### Lattice Theta Function and the Jacobi–Poisson Formula (Eq. 1.5, `main.tex:108-122, 384`) -/

/-- The Theta function of a lattice $\Lambda \subseteq E$ evaluated at $q = e^{\pi i \tau}$
(`main.tex:110`):
$$\theta_\Lambda(e^{\pi i \tau}) = \sum_{x \in \Lambda} e^{\pi i \tau \|x\|^2}.$$ -/
def latticeTheta {E : Type*} [NormedAddCommGroup E] (L : Submodule ℤ E) (τ : ℂ) : ℂ :=
  ∑' x : L, Complex.exp (Real.pi * Complex.I * τ * ((‖(x : E)‖ ^ 2 : ℝ) : ℂ))

/-- Expansion of `latticeTheta L τ` as an infinite sum over `L`. -/
theorem latticeTheta_eq_tsum {E : Type*} [NormedAddCommGroup E] (L : Submodule ℤ E) (τ : ℂ) :
    latticeTheta L τ =
      ∑' x : L, Complex.exp (Real.pi * Complex.I * τ * ((‖(x : E)‖ ^ 2 : ℝ) : ℂ)) := by
  rw [latticeTheta]

/-- **Jacobi–Poisson formula** (Eq. 1.5, `main.tex:120, 384`, with the true exponent `n/2`):
for any full-rank lattice $\Lambda \subseteq E$ of dimension $n = \dim_{\mathbb{R}} E$ and any
$\tau \in \mathbb{C}$ with $\mathrm{Im}(\tau) > 0$,
$$\theta_{\Lambda^*}(e^{\pi i \tau}) =
  \mathrm{covolume}(\Lambda) \left(\frac{i}{\tau}\right)^{n / 2}
  \theta_\Lambda\left(e^{-\pi i / \tau}\right).$$ -/
theorem jacobi_poisson_formula {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {τ : ℂ} (hτ : 0 < τ.im) :
    latticeTheta (dualLattice L) τ =
      (ZLattice.covolume L : ℂ) * (Complex.I / τ) ^ ((Module.finrank ℝ E : ℂ) / 2) *
        latticeTheta L (-1 / τ) := by
  have hτ_ne : τ ≠ 0 := by
    intro h0; rw [h0] at hτ; simp at hτ
  let b : ℂ := (Real.pi : ℂ) * (Complex.I / τ)
  have hIdiv_re : 0 < (Complex.I / τ).re := by
    rw [Complex.div_re]
    simp only [Complex.I_re, zero_mul, Complex.I_im, one_mul, zero_div, zero_add]
    exact div_pos hτ (Complex.normSq_pos.mpr hτ_ne)
  have hb_re : 0 < b.re := by
    dsimp [b]
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_pos Real.pi_pos hIdiv_re
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hb_ne : b ≠ 0 := by intro h0; rw [h0] at hb_re; simp at hb_re
  -- Define the Gaussian `f(v) = cexp (-b * ‖v‖^2) = cexp (π * I * (-1/τ) * ‖v‖^2)`.
  let f : C(E, ℂ) :=
    ⟨fun v ↦ Complex.exp (-b * ((‖v‖ ^ 2 : ℝ) : ℂ)),
      Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_norm.pow 2)))⟩
  have hf_exp : ∀ v : E,
      f v = Complex.exp (Real.pi * Complex.I * (-1 / τ) * ((‖v‖ ^ 2 : ℝ) : ℂ)) := by
    intro v; dsimp [f, b]; congr 1; ring
  have hgauss_decay : ∀ (c : ℝ), 0 < c → ∀ (r : ℝ),
      (fun x : E ↦ Complex.exp (-(c : ℂ) * ((‖x‖ ^ 2 : ℝ) : ℂ))) =O[cocompact E]
        (fun x : E ↦ ‖x‖ ^ (-r)) := by
    intro c hc r
    have h1 : (fun t : ℝ ↦ Real.exp (-c * t ^ 2)) =O[atTop] (fun t : ℝ ↦ t ^ (-r)) := by
      have hpow : (fun t : ℝ ↦ t ^ r) =o[atTop] (fun t : ℝ ↦ Real.exp (c * t ^ 2)) := by
        have hsq : (fun t : ℝ ↦ t ^ (r / 2)) =o[atTop] (fun t : ℝ ↦ Real.exp (c * t)) :=
          isLittleO_rpow_exp_pos_mul_atTop (r / 2) hc
        have hcomp := hsq.comp_tendsto
          (tendsto_pow_atTop (show (2 : ℕ) ≠ 0 by norm_num))
        refine hcomp.congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
        simp only [Function.comp_apply, ← Real.rpow_natCast t 2, ← Real.rpow_mul ht.le]
        congr 1; ring
      have hle : ∀ᶠ t : ℝ in atTop, ‖Real.exp (-c * t ^ 2)‖ ≤ 1 * ‖t ^ (-r)‖ := by
        filter_upwards [hpow.bound zero_lt_one, eventually_gt_atTop (0 : ℝ)] with t ht ht0
        rw [Real.norm_of_nonneg (Real.exp_pos _).le,
          Real.norm_of_nonneg (Real.rpow_pos_of_pos ht0 _).le,
          one_mul, Real.rpow_neg ht0.le, neg_mul, Real.exp_neg,
          inv_le_inv₀ (Real.exp_pos _) (Real.rpow_pos_of_pos ht0 _)]
        simpa [Real.norm_of_nonneg (Real.rpow_pos_of_pos ht0 _).le,
          Real.norm_of_nonneg (Real.exp_pos _).le] using ht
      exact Asymptotics.isBigO_iff.mpr ⟨1, hle⟩
    have hcomp := h1.comp_tendsto (tendsto_norm_cocompact_atTop (E := E))
    refine (Asymptotics.IsBigO.of_bound 1 ?_).trans hcomp
    filter_upwards with x
    change ‖Complex.exp (-(c : ℂ) * ((‖x‖ ^ 2 : ℝ) : ℂ))‖ ≤ 1 * ‖Real.exp (-c * ‖x‖ ^ 2)‖
    rw [Complex.norm_exp, one_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hre : (-(c : ℂ) * ((‖x‖ ^ 2 : ℝ) : ℂ)).re = -c * ‖x‖ ^ 2 := by
      rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [hre]
  have hf_norm_eq : ∀ v : E, ‖f v‖ = ‖Complex.exp (-(b.re : ℂ) * ((‖v‖ ^ 2 : ℝ) : ℂ))‖ := by
    intro v
    dsimp [f]
    rw [Complex.norm_exp, Complex.norm_exp]
    have h1 : (-b * ((‖v‖ ^ 2 : ℝ) : ℂ)).re = -b.re * ‖v‖ ^ 2 := by
      rw [neg_mul, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero, neg_mul]
    have h2 : (-(b.re : ℂ) * ((‖v‖ ^ 2 : ℝ) : ℂ)).re = -b.re * ‖v‖ ^ 2 := by
      rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [h1, h2]
  have hf_O : (f : E → ℂ) =O[cocompact E]
      (fun x : E ↦ ‖x‖ ^ (-((Module.finrank ℤ L : ℝ) + 1))) := by
    have h0 := hgauss_decay b.re hb_re ((Module.finrank ℤ L : ℝ) + 1)
    exact (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun v ↦ by
      rw [one_mul, hf_norm_eq v])).trans h0
  have hf_int : Integrable (f : E → ℂ) := by
    simpa [f] using GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := E) hb_re 0 0
  have hF_eval : ∀ w : E,
      𝓕 (f : E → ℂ) w =
        (-Complex.I * τ) ^ ((Module.finrank ℝ E : ℂ) / 2) *
          Complex.exp (Real.pi * Complex.I * τ * ((‖w‖ ^ 2 : ℝ) : ℂ)) := by
    intro w
    have h := fourier_gaussian_innerProductSpace (V := E) hb_re w
    have hdiv : (Real.pi : ℂ) / b = -Complex.I * τ := by
      dsimp [b]
      field_simp [hpi_ne, hτ_ne, Complex.I_ne_zero]
      rw [Complex.I_sq]; ring
    have hexp : -(Real.pi : ℂ) ^ 2 * ((‖w‖ : ℂ) ^ 2) / b =
        Real.pi * Complex.I * τ * ((‖w‖ : ℂ) ^ 2) := by
      dsimp [b]
      field_simp [hpi_ne, hτ_ne, Complex.I_ne_zero]
      rw [Complex.I_sq]; ring
    have hf_fun : (f : E → ℂ) = fun v ↦ Complex.exp (-b * (‖v‖ : ℂ) ^ 2) :=
      funext fun v ↦ by simp [f]
    rw [hf_fun, h, hdiv, hexp, Complex.ofReal_pow]
  have hF_summ : Summable (fun w : dualLattice L ↦ 𝓕 (f : E → ℂ) w) := by
    have _ : DiscreteTopology (dualLattice L) := ZLattice.discreteTopology_dualSubmodule L
    have _ : IsZLattice ℝ (dualLattice L) := ZLattice.isZLattice_dualSubmodule L
    have hclosed : IsClosed (dualLattice L : Set E) :=
      (dualLattice L).toAddSubgroup.isClosed_of_discreteTopology
    have ht : Tendsto ((↑) : dualLattice L → E) cofinite (cocompact E) :=
      tendsto_cofinite_cocompact_of_discrete hclosed.isClosedEmbedding_subtypeVal.tendsto_cocompact
    have hdecay_dual :
        (fun w : E ↦ Complex.exp (Real.pi * Complex.I * τ * ((‖w‖ ^ 2 : ℝ) : ℂ))) =O[cocompact E]
          (fun x : E ↦ ‖x‖ ^ (-((Module.finrank ℤ (dualLattice L) : ℝ) + 1))) := by
      have h0 := hgauss_decay (Real.pi * τ.im) (mul_pos Real.pi_pos hτ)
        ((Module.finrank ℤ (dualLattice L) : ℝ) + 1)
      refine (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun w ↦ ?_)).trans h0
      rw [one_mul, Complex.norm_exp, Complex.norm_exp]
      have hre1 : (Real.pi * Complex.I * τ * ((‖w‖ ^ 2 : ℝ) : ℂ)).re =
          -(Real.pi * τ.im) * ‖w‖ ^ 2 := by
        simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im]
        ring
      have hre2 : (-((Real.pi * τ.im : ℝ) : ℂ) * ((‖w‖ ^ 2 : ℝ) : ℂ)).re =
          -(Real.pi * τ.im) * ‖w‖ ^ 2 := by
        simp only [neg_mul, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          mul_zero, sub_zero]
      rw [hre1, hre2]
    have hs1 : Summable (fun w : dualLattice L ↦
        Complex.exp (Real.pi * Complex.I * τ * ((‖(w : E)‖ ^ 2 : ℝ) : ℂ))) :=
      summable_of_isBigO
        (ZLattice.summable_norm_rpow (dualLattice L) (-((Module.finrank ℤ (dualLattice L) : ℝ) + 1))
          (by linarith))
        (hdecay_dual.comp_tendsto ht)
    have hF_fun : (fun w : dualLattice L ↦ 𝓕 (f : E → ℂ) w) =
        fun w : dualLattice L ↦ (-Complex.I * τ) ^ ((Module.finrank ℝ E : ℂ) / 2) *
          Complex.exp (Real.pi * Complex.I * τ * ((‖(w : E)‖ ^ 2 : ℝ) : ℂ)) :=
      funext fun w ↦ hF_eval w
    rw [hF_fun]
    exact hs1.mul_left _
  have hpois := ZLattice.tsum_eq_tsum_fourier_of_rpow_decay L f
    (r := (Module.finrank ℤ L : ℝ) + 1) (by linarith) hf_O hf_int hF_summ 0
  simp only [zero_add, inner_zero_left, AddChar.map_zero_eq_one, Circle.coe_one, mul_one] at hpois
  have hlhs_eq : (∑' z : L, f (z : E)) = latticeTheta L (-1 / τ) := by
    rw [latticeTheta_eq_tsum]; congr 1 with z; exact hf_exp z
  have hrhs_eq : (∑' w : dualLattice L, 𝓕 (f : E → ℂ) w) =
      (-Complex.I * τ) ^ ((Module.finrank ℝ E : ℂ) / 2) * latticeTheta (dualLattice L) τ := by
    rw [latticeTheta_eq_tsum, ← tsum_mul_left]; congr 1 with w; exact hF_eval w
  rw [hlhs_eq, hrhs_eq] at hpois
  -- Cancel `covolume L` and `(-I * τ)^(n/2) * (I / τ)^(n/2) = 1`.
  have hcov_ne : (ZLattice.covolume L : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ZLattice.covolume_ne_zero L)
  have hcpow_inv :
      (Complex.I / τ) ^ ((Module.finrank ℝ E : ℂ) / 2) *
        (-Complex.I * τ) ^ ((Module.finrank ℝ E : ℂ) / 2) = 1 := by
    have hinv_eq : -Complex.I * τ = (Complex.I / τ)⁻¹ := by
      field_simp [hτ_ne, Complex.I_ne_zero]
      rw [Complex.I_sq]; ring
    have hne : Complex.I / τ ≠ 0 := div_ne_zero Complex.I_ne_zero hτ_ne
    have harg : (Complex.I / τ).arg ≠ Real.pi := by
      intro hpi
      have hre := Complex.cos_arg hne
      rw [hpi, Real.cos_pi] at hre
      have hnorm : 0 < ‖Complex.I / τ‖ := norm_pos_iff.mpr hne
      have hneg : (Complex.I / τ).re = -‖Complex.I / τ‖ := by
        have hmul := (eq_div_iff hnorm.ne').mp hre
        linarith
      linarith
    rw [hinv_eq, Complex.inv_cpow_eq_ite, ite_eq_right harg]
    exact mul_inv_cancel₀ (Complex.cpow_ne_zero_iff.mpr (Or.inl hne))
  rw [hpois]
  have h1 : (ZLattice.covolume L : ℂ) * (Complex.I / τ) ^ ((Module.finrank ℝ E : ℂ) / 2) *
      ((ZLattice.covolume L : ℂ)⁻¹ *
        ((-Complex.I * τ) ^ ((Module.finrank ℝ E : ℂ) / 2) * latticeTheta (dualLattice L) τ)) =
      ((ZLattice.covolume L : ℂ) * (ZLattice.covolume L : ℂ)⁻¹) *
        ((Complex.I / τ) ^ ((Module.finrank ℝ E : ℂ) / 2) *
          (-Complex.I * τ) ^ ((Module.finrank ℝ E : ℂ) / 2)) *
        latticeTheta (dualLattice L) τ := by ring
  rw [h1, mul_inv_cancel₀ hcov_ne, hcpow_inv, one_mul, one_mul]

/-- Witness that the literal exponent `π / 2` printed in Eq. (1.5) (`main.tex:120`) fails for
`L = ℤ ⊆ ℝ` (`n = 1`) at `τ = 2 * I` (confirming the typographical slip from `n / 2`). -/
theorem eq_1_5_pi_exponent_counterexample :
    ∃ (L : Submodule ℤ ℝ) (_ : DiscreteTopology L) (_ : IsZLattice ℝ L) (τ : ℂ),
      0 < τ.im ∧
      latticeTheta (dualLattice L) τ ≠
        (ZLattice.covolume L : ℂ) * (Complex.I / τ) ^ ((Real.pi : ℂ) / 2) *
          latticeTheta L (-1 / τ) := by
  let b : Basis (Fin 1) ℝ ℝ := Basis.singleton (Fin 1) ℝ
  let L : Submodule ℤ ℝ := Submodule.span ℤ (Set.range b)
  refine ⟨L, inferInstance, inferInstance, 2 * Complex.I, by simp, ?_⟩
  have htrue := jacobi_poisson_formula L (τ := 2 * Complex.I) (by simp)
  rw [htrue]
  have htheta_ne : latticeTheta L (-1 / (2 * Complex.I)) ≠ 0 := by
    -- At `τ' = -1 / (2 I) = I / 2`, every term `exp (-π/2 * x^2)` is strictly positive real.
    have hterm : ∀ x : L,
        Complex.exp (Real.pi * Complex.I * (-1 / (2 * Complex.I)) * ((‖(x : ℝ)‖ ^ 2 : ℝ) : ℂ)) =
          ((Real.exp (-(Real.pi / 2) * ‖(x : ℝ)‖ ^ 2) : ℝ) : ℂ) := by
      intro x
      rw [Complex.ofReal_exp]
      congr 1
      push_cast
      field_simp [Complex.I_ne_zero]
    have hre_pos : 0 < (latticeTheta L (-1 / (2 * Complex.I))).re := by
      rw [latticeTheta_eq_tsum]
      simp_rw [hterm]
      have hsumm : Summable (fun x : L ↦ Real.exp (-(Real.pi / 2) * ‖(x : ℝ)‖ ^ 2)) := by
        have hO : (fun x : ℝ ↦ Real.exp (-(Real.pi / 2) * ‖x‖ ^ 2)) =O[cocompact ℝ]
            (fun x : ℝ ↦ ‖x‖ ^ (-((Module.finrank ℤ L : ℝ) + 1))) := by
          have h1 : (fun t : ℝ ↦ t ^ (((Module.finrank ℤ L : ℝ) + 1) / 2)) =o[atTop]
              (fun t : ℝ ↦ Real.exp ((Real.pi / 2) * t)) :=
            isLittleO_rpow_exp_pos_mul_atTop _ (by positivity)
          have hcomp := h1.comp_tendsto (tendsto_pow_atTop (show (2 : ℕ) ≠ 0 by norm_num))
          have h2 : (fun t : ℝ ↦ Real.exp (-(Real.pi / 2) * t ^ 2)) =O[atTop]
              (fun t : ℝ ↦ t ^ (-((Module.finrank ℤ L : ℝ) + 1))) := by
            refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
            filter_upwards [hcomp.bound zero_lt_one, eventually_gt_atTop (0 : ℝ)] with t ht ht0
            rw [Real.norm_of_nonneg (Real.exp_pos _).le,
              Real.norm_of_nonneg (Real.rpow_pos_of_pos ht0 _).le, one_mul,
              Real.rpow_neg ht0.le, neg_mul, Real.exp_neg,
              inv_le_inv₀ (Real.exp_pos _) (Real.rpow_pos_of_pos ht0 _)]
            have hpow : (t ^ 2) ^ (((Module.finrank ℤ L : ℝ) + 1) / 2) =
                t ^ ((Module.finrank ℤ L : ℝ) + 1) := by
              rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht0.le]
              congr 1; ring
            simpa [Function.comp_apply, hpow,
              Real.norm_of_nonneg (Real.rpow_pos_of_pos ht0 _).le,
              Real.norm_of_nonneg (Real.exp_pos _).le] using ht
          exact h2.comp_tendsto (tendsto_norm_cocompact_atTop (E := ℝ))
        have hclosed : IsClosed (L : Set ℝ) := L.toAddSubgroup.isClosed_of_discreteTopology
        have ht : Tendsto ((↑) : L → ℝ) cofinite (cocompact ℝ) :=
          tendsto_cofinite_cocompact_of_discrete
            hclosed.isClosedEmbedding_subtypeVal.tendsto_cocompact
        exact summable_of_isBigO
          (ZLattice.summable_norm_rpow L (-((Module.finrank ℤ L : ℝ) + 1)) (by linarith))
          (hO.comp_tendsto ht)
      rw [← Complex.ofReal_tsum, Complex.ofReal_re]
      exact lt_of_lt_of_le (Real.exp_pos _)
        (hsumm.le_tsum (0 : L) fun x _ ↦ (Real.exp_pos _).le)
    intro h0; rw [h0] at hre_pos; simp at hre_pos
  have hcov_ne : (ZLattice.covolume L : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ZLattice.covolume_ne_zero L)
  have hpow_ne :
      (Complex.I / (2 * Complex.I)) ^ ((Module.finrank ℝ ℝ : ℂ) / 2) ≠
        (Complex.I / (2 * Complex.I)) ^ ((Real.pi : ℂ) / 2) := by
    have hhalf : Complex.I / (2 * Complex.I) = ((1 / 2 : ℝ) : ℂ) := by
      field_simp [Complex.I_ne_zero]; norm_num
    rw [hhalf, Module.finrank_self, Nat.cast_one]
    have h1 : ((1 / 2 : ℝ) : ℂ) ^ ((1 : ℂ) / 2) = (((1 / 2 : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
      rw [show ((1 : ℂ) / 2) = (((1 / 2 : ℝ) : ℝ) : ℂ) by norm_num,
        Complex.ofReal_cpow (by norm_num)]
    have h2 : ((1 / 2 : ℝ) : ℂ) ^ ((Real.pi : ℂ) / 2) =
        (((1 / 2 : ℝ) ^ (Real.pi / 2 : ℝ) : ℝ) : ℂ) := by
      rw [show ((Real.pi : ℂ) / 2) = (((Real.pi / 2 : ℝ) : ℝ) : ℂ) by push_cast; rfl,
        Complex.ofReal_cpow (by norm_num)]
    rw [h1, h2]
    intro heq
    have hr := Complex.ofReal_injective heq
    have hlt : (1 / 2 : ℝ) ^ (Real.pi / 2 : ℝ) < (1 / 2 : ℝ) ^ (1 / 2 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num)
        (by linarith [Real.pi_gt_three])
    linarith
  intro heq
  apply hpow_ne
  exact mul_left_cancel₀ hcov_ne (mul_right_cancel₀ htheta_ne heq)

end Papers.arxiv_2407_20874
