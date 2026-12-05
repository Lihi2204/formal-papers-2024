module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Blau, Donald R. Youmans,
   "$\mathrm{SL}(2,\mathbb{R})$ Gauge Theory, Hyperbolic Geometry and Virasoro Coadjoint
   Orbits", arXiv:2410.01302 (v1), https://arxiv.org/abs/2410.01302. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Instances.AddCircle.Defs
public import Papers.arxiv_2410_01302.GaugeGravity
public import Papers.arxiv_2410_01302.Uniformisation
public import Papers.arxiv_2410_01302.VirasoroClassification
public import Papers.arxiv_2410_01302.VirasoroExoticOrbits
public import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Manifold
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Moebius
public import TauCeti.Geometry.Manifold.SMulGroupoid

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.Instances.ZMultiples
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Topology.IsLocalHomeomorph

/-!
# Virasoro Coadjoint Orbits as Moduli Spaces of Projective Structures (§5.1–5.2)

Formalization of §5.1–§5.2 (`sub:mod1`–`sub:proj`, `main.tex:3787–4162`) of Blau and Youmans
(`arXiv:2410.01302v1`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **§5.1**: `fgExtrinsicCurvature`, `tendsto_fgExtrinsicCurvature_sub_one`,
  `fgExtrinsicCurvature_virasoroAct_asymptotic_eq_iff`, `fgMetricTensor_injective`,
  `fgOrbitMetricEquiv`.
- **§5.2**: `circleU1`, `circleU2`, `circleCPlus`, `circleCMinus`,
  `isLocalHomeomorph_hillPrepotentialProj`, `projChartedSpace`, `hasGroupoid_projChartedSpace`,
  `projTwoChartedSpace`, `hasGroupoid_projTwoChartedSpace`,
  `projTwoChartedSpace_trans_cPlus_cMinus`, `not_injOn_exoticParBasis_Ioo`,
  `exoticParThreeChartedSpace`, `hasGroupoid_exoticParThreeChartedSpace`, `VirDual`,
  `IsProjStructureMap`, `isProjStructureMap_hillPrepotentialProj`, `projectiveSchwarzian`,
  `contDiff_projectiveSchwarzian`, `periodic_projectiveSchwarzian`, `projectiveSchwarzian_smul`,
  `projectiveSchwarzian_hillPrepotentialProj`,
  `exists_psl_smul_hillPrepotentialProj_of_isProjStructureMap`,
  `hillPrepotentialProj_eq_smul_iff_potential_eq`,
  `isProjStructureMap_eq_smul_iff_schwarzian_eq`, `projStructureSetoid`,
  `projStructureQuotientEquivVirDual`, `isProjStructureMap_comp_circleDiffLift`,
  `projectiveSchwarzian_comp_circleDiffLift`.

Hyperbolic structures on $S$, gauge-theoretic bulk gluing, the Main Statement, Table 1, and the
§5.6 Eddington–Finkelstein metric erratum are formalized in
`Papers.arxiv_2410_01302.HyperbolicModuli`.
-/

public section

namespace Papers.arxiv_2410_01302

open Filter Function Matrix Set
open Matrix.SpecialLinearGroup (ellipticModel hyperbolicModel parabolicLowerModel swapConj mapGL)
open scoped ContDiff Manifold MatrixGroups Topology UpperHalfPlane

scoped instance instContinuousConstSMulPSLOnePoint :
    ContinuousConstSMul PSL(2, ℝ) (OnePoint ℝ) :=
  ContMDiffConstSMul.continuousConstSMul (I := 𝓘(ℝ)) ω

scoped instance instContinuousConstSMulPSLUpperHalfPlane :
    ContinuousConstSMul PSL(2, ℝ) UpperHalfPlane :=
  ContMDiffConstSMul.continuousConstSMul (I := 𝓘(ℂ, ℂ)) ∞

/-! ### Private Helpers -/

private lemma pslMk_smul_onePoint (g : SL(2, ℝ)) (x : OnePoint ℝ) :
    (g : PSL(2, ℝ)) • x = mapGL ℝ g • x := by rw [OnePoint.pslMk_smul]; rfl

private lemma hasDerivAt_infty {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (x : ℝ) :
    HasDerivAt f (deriv f x) x := (hf.differentiable (by simp)).differentiableAt.hasDerivAt

private lemma hasDerivAt_deriv_infty {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (x : ℝ) :
    HasDerivAt (deriv f) (iteratedDeriv 2 f x) x := by
  simpa [iteratedDeriv_succ] using hasDerivAt_infty (contDiff_infty_iff_deriv.1 hf).2 x

private lemma smul_add_zsmul {X : Type*} [MulAction PSL(2, ℝ) X] (f : ℝ → X) (M : PSL(2, ℝ))
    (hstep : ∀ x : ℝ, f (x + 2 * Real.pi) = M • f x) (k : ℤ) (φ : ℝ) :
    f (φ + k • (2 * Real.pi)) = M ^ k • f φ := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [show (↑k + 1 : ℤ) = 1 + (↑k : ℤ) by ring, add_zsmul, one_zsmul, _root_.zpow_add,
      zpow_one, mul_smul, ← ih, ← hstep]; congr 1; ring
  | pred k ih =>
    rw [show (-(↑k : ℤ) - 1 : ℤ) = -1 + -(↑k : ℤ) by ring, _root_.zpow_add, _root_.zpow_neg_one,
      mul_smul, eq_inv_smul_iff, ← hstep, add_zsmul, neg_one_zsmul, ← ih]; congr 1; ring

private lemma hillPrepotentialProj_add_zsmul {L : ℝ → ℝ} (Ψ : ODE.HillBasis L)
    (hper : Function.Periodic L (2 * Real.pi)) (k : ℤ) (φ : ℝ) :
    hillPrepotentialProj Ψ (φ + k • (2 * Real.pi)) =
      ((swapConj (Ψ.monodromyMatrix (2 * Real.pi)) : SL(2, ℝ)) : PSL(2, ℝ)) ^ k •
        hillPrepotentialProj Ψ φ :=
  smul_add_zsmul (hillPrepotentialProj Ψ) _
    (fun x ↦ (hillPrepotentialProj_add_period Ψ hper x).trans (pslMk_smul_onePoint _ _).symm) k φ

private lemma uniformisationMap_add_zsmul {L : ℝ → ℝ} (Ψ : ODE.HillBasis L)
    (hper : Function.Periodic L (2 * Real.pi)) (k : ℤ) (p : ℝ × ℝ) :
    uniformisationMap Ψ (p.1, p.2 + k • (2 * Real.pi)) =
      ((swapConj (Ψ.monodromyMatrix (2 * Real.pi)) : SL(2, ℝ)) : PSL(2, ℝ)) ^ k •
        uniformisationMap Ψ p :=
  smul_add_zsmul (fun φ ↦ uniformisationMap Ψ (p.1, φ)) _
    (fun φ ↦ (uniformisationMap_add_period Ψ hper (p.1, φ)).trans
      (UpperHalfPlane.pslMk_smul _ _).symm) k p.2

private lemma addCircle_coe_eq_iff {p x y : ℝ} :
    (x : AddCircle p) = (y : AddCircle p) ↔ y - x ∈ AddSubgroup.zmultiples p := by
  change (QuotientAddGroup.mk x : ℝ ⧸ AddSubgroup.zmultiples p) = QuotientAddGroup.mk y ↔ _
  rw [QuotientAddGroup.eq, neg_add_eq_sub]

private lemma eventuallyEq_add_zsmul_of_coe_eq {α : Type*} [TopologicalSpace α]
    {f₁ f₂ : α → ℝ} {a : α} (hf₁ : ContinuousAt f₁ a) (hf₂ : ContinuousAt f₂ a)
    (hcoe : ∀ᶠ z in 𝓝 a, (f₁ z : AddCircle (2 * Real.pi)) = (f₂ z : AddCircle (2 * Real.pi))) :
    ∃ k : ℤ, f₂ =ᶠ[𝓝 a] fun z ↦ f₁ z + k • (2 * Real.pi) := by
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (addCircle_coe_eq_iff.mp hcoe.self_of_nhds)
  have hlt : ∀ᶠ z in 𝓝 a, |(f₂ z - f₁ z) - k • (2 * Real.pi)| < 2 * Real.pi / 2 :=
    (((hf₂.sub hf₁).sub continuousAt_const).abs).eventually <| Iio_mem_nhds <| by
      change |f₂ a - f₁ a - k • (2 * Real.pi)| < 2 * Real.pi / 2
      rw [sub_eq_zero.mpr hk.symm, abs_zero]; positivity
  refine ⟨k, ?_⟩; filter_upwards [hcoe, hlt] with z hz hzlt
  obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp (addCircle_coe_eq_iff.mp hz)
  rw [← hm, ← sub_smul, zsmul_eq_mul, abs_mul, abs_of_pos Real.two_pi_pos] at hzlt
  push_cast at hzlt
  have hmk : -1 < m - k ∧ m - k < 1 := by
    exact_mod_cast abs_lt.mp (by nlinarith [Real.two_pi_pos] : |(m : ℝ) - k| < 1)
  have : m = k := by omega
  subst this; linarith [hm]

private noncomputable def localHomeoOnToOpenPartialHomeomorph {M X : Type*} [TopologicalSpace M]
    [TopologicalSpace X] [Nonempty M] {f : M → X} {s : Set M} (hs : IsOpen s)
    (hf : IsLocalHomeomorphOn f s) (hinj : Set.InjOn f s) : OpenPartialHomeomorph M X :=
  OpenPartialHomeomorph.ofContinuousOpenRestrict (hinj.toPartialEquiv f s) hf.continuousOn
    (fun u hu ↦ by
      have hloc := (hf.mono (Subtype.coe_image_subset s u)).isOpen_image
        (hs.isOpenMap_subtype_val u hu)
      rwa [show ((hinj.toPartialEquiv f s).source.domRestrict (hinj.toPartialEquiv f s) '' u) =
          f '' (Subtype.val '' u) by
        ext y; simp only [Set.mem_image, Set.domRestrict_apply]
        exact ⟨fun ⟨x, hx, h⟩ ↦ ⟨x.1, ⟨x, hx, rfl⟩, h⟩, fun ⟨_, ⟨x, hx, rfl⟩, h⟩ ↦ ⟨x, hx, h⟩⟩]) hs

private noncomputable def circleSubchart (a : ℝ) (I : Set ℝ) (hI : IsOpen I) :
    OpenPartialHomeomorph ℝ (AddCircle (2 * Real.pi)) :=
  (AddCircle.openPartialHomeomorphCoe (2 * Real.pi) a).restrOpen I hI

private lemma circleSubchart_source {a : ℝ} {I : Set ℝ} (hI : IsOpen I)
    (hsub : I ⊆ Ioo a (a + 2 * Real.pi)) : (circleSubchart a I hI).source = I := by
  simp only [circleSubchart, OpenPartialHomeomorph.restrOpen_source,
    AddCircle.openPartialHomeomorphCoe_source]; exact inter_eq_right.mpr hsub

private lemma circleSubchart_target {a : ℝ} {I : Set ℝ} (hI : IsOpen I)
    (hsub : I ⊆ Ioo a (a + 2 * Real.pi)) :
    (circleSubchart a I hI).target = ((↑) : ℝ → AddCircle (2 * Real.pi)) '' I := by
  rw [← OpenPartialHomeomorph.image_source_eq_target, circleSubchart_source hI hsub]
  ext x; simp [circleSubchart]

private lemma circleSubchart_lifts_eventuallyEq {α : Type*} [TopologicalSpace α]
    {a₁ a₂ : ℝ} {I₁ I₂ : Set ℝ} {hI₁ : IsOpen I₁} {hI₂ : IsOpen I₂}
    {p : α → AddCircle (2 * Real.pi)} {w : α} (hp : ContinuousAt p w)
    (h₁ : p w ∈ (circleSubchart a₁ I₁ hI₁).target)
    (h₂ : p w ∈ (circleSubchart a₂ I₂ hI₂).target) :
    ∃ k : ℤ, ∀ᶠ y in 𝓝 w, (circleSubchart a₂ I₂ hI₂).symm (p y) =
      (circleSubchart a₁ I₁ hI₁).symm (p y) + k • (2 * Real.pi) := by
  let c₁ := circleSubchart a₁ I₁ hI₁; let c₂ := circleSubchart a₂ I₂ hI₂
  refine eventuallyEq_add_zsmul_of_coe_eq
    ((c₁.continuousOn_symm.continuousAt (c₁.open_target.mem_nhds h₁)).comp hp)
    ((c₂.continuousOn_symm.continuousAt (c₂.open_target.mem_nhds h₂)).comp hp) ?_
  filter_upwards [hp.preimage_mem_nhds (c₁.open_target.mem_nhds h₁),
    hp.preimage_mem_nhds (c₂.open_target.mem_nhds h₂)] with y hy₁ hy₂
  exact (c₁.right_inv hy₁).trans (c₂.right_inv hy₂).symm

/-! ### 1. Geometric Moduli $\mathcal{M}_{\mathrm{FG}}(S) \simeq \mathfrak{vir}^*$ (§5.1) -/

/-- Extrinsic curvature $k_\rho(\varphi) = \frac{e^{2\rho} + L(\varphi)}{e^{2\rho} - L(\varphi)}$
of constant-$\rho$ slices in the Fefferman–Graham gauge (`main.tex:3905`, eq. (5.8)). -/
noncomputable def fgExtrinsicCurvature (L : ℝ → ℝ) (ρ φ : ℝ) : ℝ :=
  (Real.exp (2 * ρ) + L φ) / (Real.exp (2 * ρ) - L φ)

theorem fgExtrinsicCurvature_def (L : ℝ → ℝ) (ρ : ℝ) :
    fgExtrinsicCurvature L ρ = fun φ ↦
      (Real.exp (2 * ρ) + L φ) / (Real.exp (2 * ρ) - L φ) := by rfl

@[simp, grind =] theorem fgExtrinsicCurvature_apply (L : ℝ → ℝ) (ρ φ : ℝ) :
    fgExtrinsicCurvature L ρ φ = (Real.exp (2 * ρ) + L φ) / (Real.exp (2 * ρ) - L φ) := by rfl

/-- Asymptotic expansion $e^{2\rho}(k_\rho(\varphi) - 1) \to 2 L(\varphi)$ as $\rho \to \infty$
(`main.tex:3905–3906`, eq. (5.8)). -/
theorem tendsto_fgExtrinsicCurvature_sub_one (L : ℝ → ℝ) (φ : ℝ) :
    Tendsto (fun ρ ↦ Real.exp (2 * ρ) * (fgExtrinsicCurvature L ρ φ - 1))
      atTop (𝓝 (2 * L φ)) := by
  have hexp : Tendsto (fun ρ : ℝ ↦ Real.exp (2 * ρ)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop zero_lt_two)
  have hev : ∀ᶠ ρ in atTop, Real.exp (2 * ρ) * (fgExtrinsicCurvature L ρ φ - 1) =
      2 * L φ / (1 - L φ / Real.exp (2 * ρ)) := by
    filter_upwards [hexp.eventually_gt_atTop (max 0 (L φ))] with ρ hρ
    rw [fgExtrinsicCurvature_apply]
    field_simp [(lt_of_le_of_lt (le_max_left _ _) hρ).ne',
      sub_ne_zero.mpr (lt_of_le_of_lt (le_max_right _ _) hρ).ne']
    ring
  simpa using ((tendsto_const_nhds (x := 2 * L φ)).div
    (by simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hexp))
    one_ne_zero).congr' (hev.mono fun _ h ↦ h.symm)

/-- Uniqueness of asymptotic extrinsic curvature on a Virasoro coadjoint orbit (`main.tex:3910`):
$k_\rho(L^f) \to 1 + 2 e^{-2\rho} L$ iff $L^f = L$, i.e. $f \in \mathrm{Stab}(L)$. -/
theorem fgExtrinsicCurvature_virasoroAct_asymptotic_eq_iff (L : ℝ → ℝ)
    (f : Dynamics.CircleDiffLift (2 * Real.pi)) :
    (∀ φ : ℝ, Tendsto (fun ρ ↦ Real.exp (2 * ρ) *
        (fgExtrinsicCurvature (virasoroAct f L) ρ φ - 1)) atTop (𝓝 (2 * L φ))) ↔
      f ∈ virasoroStab L := by
  rw [mem_virasoroStab_iff, funext_iff]
  exact ⟨fun h φ ↦ by
    linarith [tendsto_nhds_unique (h φ) (tendsto_fgExtrinsicCurvature_sub_one (virasoroAct f L) φ)],
    fun h φ ↦ by simpa [funext h] using tendsto_fgExtrinsicCurvature_sub_one L φ⟩

/-- Injectivity of the Fefferman–Graham metric map $L \mapsto ds^2(L)$, identifying
$\mathcal{M}_{\mathrm{FG}}(S)$ with $\mathfrak{vir}^*$ (`main.tex:3862, 3873`). -/
theorem fgMetricTensor_injective : Function.Injective fgMetricTensor := by
  intro L₁ L₂ h; ext φ
  have h0 : (1 - L₁ φ) ^ 2 = (1 - L₂ φ) ^ 2 := by
    simpa [fgMetricTensor_11, fgMetricGφφ_def, Real.exp_zero] using congrArg (· (0, φ) 1 1) h
  have h1 : (Real.exp 1 - L₁ φ * Real.exp (-1)) ^ 2 =
      (Real.exp 1 - L₂ φ * Real.exp (-1)) ^ 2 := by
    simpa [fgMetricTensor_11, fgMetricGφφ_def] using congrArg (· (1, φ) 1 1) h
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h0 with _ | _
  · linarith
  · rcases sq_eq_sq_iff_eq_or_eq_neg.mp h1 with _ | _
    · exact sub_eq_zero.mp ((mul_eq_zero.mp (by linarith :
        (L₁ φ - L₂ φ) * Real.exp (-1) = 0)).resolve_right (Real.exp_ne_zero _))
    · have hsum : L₁ φ + L₂ φ = 2 := by linarith
      have hprod : (L₁ φ + L₂ φ) * Real.exp (-1) = 2 * Real.exp 1 := by linarith
      rw [hsum] at hprod; linarith [Real.exp_strictMono (by norm_num : (-1 : ℝ) < 1)]

/-- The space of Fefferman–Graham metrics asymptotic to $L^f$ coincides with the coadjoint orbit
$\mathcal{O}_L \simeq \mathrm{Diff}^+(S^1) / \mathrm{Stab}(L)$ (`main.tex:3916–3919`, eq. (5.9)). -/
noncomputable def fgOrbitMetricEquiv (L : ℝ → ℝ) :
    (Dynamics.CircleDiffLift (2 * Real.pi) ⧸ virasoroStab L) ≃
      { g : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ // ∃ L' ∈ coadjointOrbit L, g = fgMetricTensor L' } :=
  (coadjointOrbit_equiv_quotient L).trans
    { toFun := fun ⟨L', hL'⟩ ↦ ⟨fgMetricTensor L', ⟨L', hL', rfl⟩⟩
      invFun := fun ⟨_, hg⟩ ↦ ⟨hg.choose, hg.choose_spec.1⟩
      left_inv := fun ⟨L', hL'⟩ ↦ Subtype.ext <| fgMetricTensor_injective
        (Exists.choose_spec (⟨L', hL', rfl⟩ :
          ∃ L'' ∈ coadjointOrbit L, fgMetricTensor L' = fgMetricTensor L'')).2.symm
      right_inv := fun ⟨_, hg⟩ ↦ Subtype.ext hg.choose_spec.2.symm }

/-! ### 2A. Circle Cover & Projective $(\mathbb{R}P^1, \mathrm{PSL}(2,\mathbb{R}))$-Structures
(§5.2) -/

/-- First standard chart domain $U_1 = \{e^{i\varphi_1} \mid \varphi_1 \in (-\pi, \pi)\}$ on
$S^1 = \mathbb{R} / 2\pi \mathbb{Z}$ (`main.tex:4075`, eq. (5.10)). -/
noncomputable def circleU1 : Set (AddCircle (2 * Real.pi)) :=
  ((↑) : ℝ → AddCircle (2 * Real.pi)) '' Set.Ioo (-Real.pi) Real.pi

theorem circleU1_def :
    circleU1 = ((↑) : ℝ → AddCircle (2 * Real.pi)) '' Set.Ioo (-Real.pi) Real.pi := by rfl

/-- Second standard chart domain $U_2 = \{e^{i\varphi_2} \mid \varphi_2 \in (0, 2\pi)\}$ on
$S^1 = \mathbb{R} / 2\pi \mathbb{Z}$ (`main.tex:4076`, eq. (5.10)). -/
noncomputable def circleU2 : Set (AddCircle (2 * Real.pi)) :=
  ((↑) : ℝ → AddCircle (2 * Real.pi)) '' Set.Ioo 0 (2 * Real.pi)

theorem circleU2_def :
    circleU2 = ((↑) : ℝ → AddCircle (2 * Real.pi)) '' Set.Ioo 0 (2 * Real.pi) := by rfl

/-- Upper open overlap arc $C_+ = \{e^{i\varphi} \mid \varphi \in (0, \pi)\}$ (`main.tex:4081`). -/
noncomputable def circleCPlus : Set (AddCircle (2 * Real.pi)) :=
  ((↑) : ℝ → AddCircle (2 * Real.pi)) '' Set.Ioo 0 Real.pi

theorem circleCPlus_def :
    circleCPlus = ((↑) : ℝ → AddCircle (2 * Real.pi)) '' Set.Ioo 0 Real.pi := by rfl

/-- Lower open overlap arc $C_- = \{e^{i\varphi} \mid \varphi \in (\pi, 2\pi)\}$
(`main.tex:4081`). -/
noncomputable def circleCMinus : Set (AddCircle (2 * Real.pi)) :=
  ((↑) : ℝ → AddCircle (2 * Real.pi)) '' Set.Ioo Real.pi (2 * Real.pi)

theorem circleCMinus_def :
    circleCMinus = ((↑) : ℝ → AddCircle (2 * Real.pi)) '' Set.Ioo Real.pi (2 * Real.pi) := by rfl

private lemma addCircle_coe_eq_zsmul_of_bounds {x y : ℝ} (h : (x : AddCircle (2 * Real.pi)) = y)
    {m a b : ℤ} (ha : (a : ℝ) * (2 * Real.pi) < y - x) (hb : y - x < (b : ℝ) * (2 * Real.pi))
    (hab : ∀ k : ℤ, a < k → k < b → k = m) : y = x + m • (2 * Real.pi) := by
  rcases AddSubgroup.mem_zmultiples_iff.mp (addCircle_coe_eq_iff.mp h) with ⟨k, hk⟩
  have hk' : (k : ℝ) * (2 * Real.pi) = y - x := by rw [← zsmul_eq_mul]; exact hk
  have hkm := hab k (by exact_mod_cast lt_of_mul_lt_mul_right (hk'.symm ▸ ha) Real.two_pi_pos.le)
    (by exact_mod_cast lt_of_mul_lt_mul_right (hk'.symm ▸ hb) Real.two_pi_pos.le)
  linarith [hk, show k • (2 * Real.pi) = m • (2 * Real.pi) from hkm ▸ rfl]

private lemma cos_half_pos (φ : ℝ) (h1 : -Real.pi < φ) (h2 : φ < Real.pi) :
    0 < Real.cos (φ / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩

private lemma cos_half_neg (φ : ℝ) (h1 : Real.pi < φ) (h2 : φ < 3 * Real.pi) :
    Real.cos (φ / 2) < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith)

private lemma sin_half_pos (φ : ℝ) (h1 : 0 < φ) (h2 : φ < 2 * Real.pi) :
    0 < Real.sin (φ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)

private lemma addCircle_image_Ioo_eq_compl (a : ℝ) :
    ((↑) : ℝ → AddCircle (2 * Real.pi)) '' Set.Ioo a (a + 2 * Real.pi) =
      {(a : AddCircle (2 * Real.pi))}ᶜ := by
  have h := (AddCircle.openPartialHomeomorphCoe (2 * Real.pi) a).image_source_eq_target
  rwa [AddCircle.openPartialHomeomorphCoe_source, AddCircle.openPartialHomeomorphCoe_target] at h

private lemma isOpen_addCircle_image_Ioo {a b c : ℝ} (hca : c ≤ a) (hbc : b ≤ c + 2 * Real.pi) :
    IsOpen (((↑) : ℝ → AddCircle (2 * Real.pi)) '' Set.Ioo a b) := by
  have h := (circleSubchart c (Ioo a b) isOpen_Ioo).open_target
  rwa [circleSubchart_target isOpen_Ioo fun _ hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩] at h

theorem circleU1_eq_compl : circleU1 = {((-Real.pi : ℝ) : AddCircle (2 * Real.pi))}ᶜ := by
  rw [circleU1_def, show Ioo (-Real.pi) Real.pi = Ioo (-Real.pi) ((-Real.pi) + 2 * Real.pi) by
    congr 1; ring, addCircle_image_Ioo_eq_compl]

theorem circleU2_eq_compl : circleU2 = {((0 : ℝ) : AddCircle (2 * Real.pi))}ᶜ := by
  rw [circleU2_def, show Ioo 0 (2 * Real.pi) = Ioo 0 (0 + 2 * Real.pi) by simp,
    addCircle_image_Ioo_eq_compl]

theorem isOpen_circleU1 : IsOpen circleU1 := circleU1_eq_compl ▸ isOpen_compl_singleton
theorem isOpen_circleU2 : IsOpen circleU2 := circleU2_eq_compl ▸ isOpen_compl_singleton

theorem isOpen_circleCPlus : IsOpen circleCPlus :=
  isOpen_addCircle_image_Ioo (c := -Real.pi) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])

theorem isOpen_circleCMinus : IsOpen circleCMinus :=
  isOpen_addCircle_image_Ioo (c := 0) Real.pi_pos.le (by linarith [Real.pi_pos])

theorem circleU1_union_circleU2 : circleU1 ∪ circleU2 = Set.univ := by
  have hne : ((-Real.pi : ℝ) : AddCircle (2 * Real.pi)) ≠ ((0 : ℝ) : AddCircle (2 * Real.pi)) :=
    fun h ↦ by
      have h0 := addCircle_coe_eq_zsmul_of_bounds h.symm (m := 0) (a := -1) (b := 1)
        (by norm_num; linarith [Real.pi_pos]) (by norm_num; linarith [Real.pi_pos])
        (fun _ _ _ ↦ by omega)
      simp only [zero_smul, add_zero] at h0; linarith [Real.pi_pos]
  ext x; simp only [mem_union, circleU1_eq_compl, circleU2_eq_compl, mem_compl_iff,
    mem_singleton_iff, mem_univ, iff_true]
  by_contra h; push Not at h; exact hne (h.1.symm.trans h.2)

theorem circleU1_inter_circleU2 : circleU1 ∩ circleU2 = circleCPlus ∪ circleCMinus := by
  ext x; constructor
  · rintro ⟨hx1, φ, hφ, rfl⟩
    rcases lt_trichotomy φ Real.pi with hlt | rfl | hgt
    · exact Or.inl ⟨φ, ⟨hφ.1, hlt⟩, rfl⟩
    · rw [circleU1_eq_compl, mem_compl_iff, mem_singleton_iff, addCircle_coe_eq_iff] at hx1
      exact absurd ⟨-1, by simp; ring⟩ hx1
    · exact Or.inr ⟨φ, ⟨hgt, hφ.2⟩, rfl⟩
  · rintro (⟨φ, hφ, rfl⟩ | ⟨φ, hφ, rfl⟩)
    · exact ⟨⟨φ, ⟨by linarith [Real.pi_pos, hφ.1], hφ.2⟩, rfl⟩,
        ⟨φ, ⟨hφ.1, by linarith [Real.pi_pos, hφ.2]⟩, rfl⟩⟩
    · exact ⟨⟨φ - 2 * Real.pi, ⟨by linarith [hφ.1], by linarith [hφ.2, Real.pi_pos]⟩,
        addCircle_coe_eq_iff.mpr ⟨1, by simp⟩⟩,
        ⟨φ, ⟨by linarith [Real.pi_pos, hφ.1], hφ.2⟩, rfl⟩⟩

theorem circleCPlus_disjoint_circleCMinus : Disjoint circleCPlus circleCMinus := by
  rw [Set.disjoint_iff]; rintro x ⟨⟨φ₁, hφ₁, rfl⟩, ⟨φ₂, hφ₂, h2⟩⟩
  have h0 := addCircle_coe_eq_zsmul_of_bounds h2 (m := 0) (a := -1) (b := 0)
    (by norm_num; linarith [hφ₁.1, hφ₂.2]) (by norm_num; linarith [hφ₁.2, hφ₂.1])
    (fun _ _ _ ↦ by omega)
  simp at h0; linarith [hφ₁.2, hφ₂.1]

private lemma circleU12_lift_eq_or {φ₁ φ₂ : ℝ} (h1 : φ₁ ∈ Ioo (-Real.pi) Real.pi)
    (h2 : φ₂ ∈ Ioo 0 (2 * Real.pi)) (hcoe : (φ₁ : AddCircle (2 * Real.pi)) = φ₂) :
    φ₂ = φ₁ ∨ φ₂ = φ₁ + 2 * Real.pi := by
  rcases AddSubgroup.mem_zmultiples_iff.mp (addCircle_coe_eq_iff.mp hcoe) with ⟨k, hk⟩
  have hk' : (k : ℝ) * (2 * Real.pi) = φ₂ - φ₁ := by rw [← zsmul_eq_mul]; exact hk
  have hk1 : -1 < k := by
    exact_mod_cast lt_of_mul_lt_mul_right (by
      linarith [h1.2, h2.1, hk', Real.pi_pos] : (-1 : ℝ) * (2 * Real.pi) < (k : ℝ) * (2 * Real.pi))
      Real.two_pi_pos.le
  have hk2 : k < 2 := by
    exact_mod_cast lt_of_mul_lt_mul_right (by
      linarith [h1.1, h2.2, hk', Real.pi_pos] : (k : ℝ) * (2 * Real.pi) < (2 : ℝ) * (2 * Real.pi))
      Real.two_pi_pos.le
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> [left; right] <;>
    linarith [hk, zero_smul ℤ (2 * Real.pi), one_smul ℤ (2 * Real.pi)]

theorem circleCPlus_lift_eq {φ₁ φ₂ : ℝ} (h1 : φ₁ ∈ Set.Ioo (-Real.pi) Real.pi)
    (h2 : φ₂ ∈ Set.Ioo 0 (2 * Real.pi))
    (hcoe : (φ₁ : AddCircle (2 * Real.pi)) = (φ₂ : AddCircle (2 * Real.pi)))
    (hc : (φ₁ : AddCircle (2 * Real.pi)) ∈ circleCPlus) : φ₂ = φ₁ := by
  refine (circleU12_lift_eq_or h1 h2 hcoe).resolve_right fun h ↦ ?_
  rcases hc with ⟨φ, hφ, hφeq⟩
  have h0 := addCircle_coe_eq_zsmul_of_bounds hφeq.symm (m := 0) (a := -1) (b := 1)
    (by norm_num; linarith [h1.2, hφ.1, Real.pi_pos]) (by norm_num; linarith [h1.1, hφ.2])
    (fun _ _ _ ↦ by omega)
  simp at h0; linarith [h0, hφ.1, h, h2.2]

theorem circleCMinus_lift_eq {φ₁ φ₂ : ℝ} (h1 : φ₁ ∈ Set.Ioo (-Real.pi) Real.pi)
    (h2 : φ₂ ∈ Set.Ioo 0 (2 * Real.pi))
    (hcoe : (φ₁ : AddCircle (2 * Real.pi)) = (φ₂ : AddCircle (2 * Real.pi)))
    (hc : (φ₁ : AddCircle (2 * Real.pi)) ∈ circleCMinus) : φ₂ = φ₁ + 2 * Real.pi := by
  refine (circleU12_lift_eq_or h1 h2 hcoe).resolve_left fun h ↦ ?_
  rcases hc with ⟨φ, hφ, hφeq⟩
  have h0 := addCircle_coe_eq_zsmul_of_bounds hφeq.symm (m := 1) (a := 0) (b := 2)
    (by norm_num; linarith [h1.2, hφ.1]) (by norm_num; linarith [h1.1, hφ.2, Real.pi_pos])
    (fun _ _ _ ↦ by omega)
  simp at h0; linarith [h0, hφ.2, h, h2.1]

private lemma localHomeo_of_contDiffAt_chart {g : ℝ → ℝ} {F : ℝ → OnePoint ℝ}
    {V : Set ℝ} {φ : ℝ} (hV : IsOpen V) (hφ : φ ∈ V) (hg : ContDiffAt ℝ ∞ g φ)
    (hd : deriv g φ ≠ 0) (c : OpenPartialHomeomorph (OnePoint ℝ) ℝ) (hc : g φ ∈ c.target)
    (heq : ∀ x ∈ V, F x = c.symm (g x)) :
    ∃ e : OpenPartialHomeomorph ℝ (OnePoint ℝ), φ ∈ e.source ∧ ∀ x ∈ e.source, F x = e x := by
  let eL : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.equivOfInverse (deriv g φ • .id ℝ ℝ)
    ((deriv g φ)⁻¹ • .id ℝ ℝ) (fun _ ↦ by simp [hd]) (fun _ ↦ by simp [hd])
  have hf : HasStrictFDerivAt g (eL : ℝ →L[ℝ] ℝ) φ := hg.hasStrictFDerivAt (by
    convert (hg.differentiableAt (by simp)).hasDerivAt.hasFDerivAt using 1
    ext; simp [eL, mul_comm]) (by simp)
  exact ⟨((hf.toOpenPartialHomeomorph g).restrOpen V hV).trans c.symm,
    ⟨⟨hf.mem_toOpenPartialHomeomorph_source, hφ⟩, hc⟩, fun x hx ↦ heq x hx.1.2⟩

/-- The projective prepotential $F_\Psi : \mathbb{R} \to \mathbb{R}P^1$ of any Hill basis is a
local homeomorphism (`main.tex:4092–4107`). -/
theorem isLocalHomeomorph_hillPrepotentialProj {L : ℝ → ℝ} (Ψ : ODE.HillBasis L) :
    IsLocalHomeomorph (hillPrepotentialProj Ψ) := by
  refine IsLocalHomeomorph.mk (hillPrepotentialProj Ψ) fun φ ↦ ?_
  by_cases hψ₁ : Ψ.ψ₁ φ = 0
  · have hψ₂ : Ψ.ψ₂ φ ≠ 0 := (Ψ.not_both_zero φ).resolve_left (not_not.mpr hψ₁)
    let V : Set ℝ := {x | Ψ.ψ₂ x ≠ 0}; let h : ℝ → ℝ := fun x ↦ Ψ.ψ₁ x / Ψ.ψ₂ x
    have hV : IsOpen V := Ψ.contDiff_ψ₂.continuous.isOpen_preimage _ isOpen_ne
    have hdh : HasDerivAt h (-1 / Ψ.ψ₂ φ ^ 2) φ := by
      refine ((hasDerivAt_infty Ψ.contDiff_ψ₁ φ).div
        (hasDerivAt_infty Ψ.contDiff_ψ₂ φ) hψ₂).congr_deriv ?_
      have hw := Ψ.wronskian_eq_one φ; field_simp [hψ₂]; linarith
    refine localHomeo_of_contDiffAt_chart (g := h) hV hψ₂
      ((Ψ.contDiff_ψ₁.contDiffOn.div Ψ.contDiff_ψ₂.contDiffOn fun _ hx ↦ hx).contDiffAt
        (hV.mem_nhds hψ₂))
      (by rw [hdh.deriv]; exact div_ne_zero (by norm_num) (pow_ne_zero 2 hψ₂))
      (OnePoint.invChart (𝕜 := ℝ)) (by simp [OnePoint.invChart_target]) fun x hx ↦ ?_
    change hillPrepotentialProj Ψ x = (OnePoint.invChart (𝕜 := ℝ)).symm (h x)
    rw [hillPrepotentialProj_def]; split_ifs with hx₁
    · simp [h, hx₁, OnePoint.invChart_symm_zero]
    · rw [OnePoint.invChart_symm_of_ne_zero (div_ne_zero hx₁ hx)]; simp
  · let U : Set ℝ := {x | Ψ.ψ₁ x ≠ 0}
    have hU : IsOpen U := Ψ.contDiff_ψ₁.continuous.isOpen_preimage _ isOpen_ne
    have hcd : ContDiffAt ℝ ∞ (hillPrepotentialReal Ψ) φ := by
      rw [show hillPrepotentialReal Ψ = fun x ↦ Ψ.ψ₂ x / Ψ.ψ₁ x from
        funext (hillPrepotentialReal_def Ψ)]
      exact (Ψ.contDiff_ψ₂.contDiffOn.div Ψ.contDiff_ψ₁.contDiffOn fun _ hx ↦ hx).contDiffAt
        (hU.mem_nhds hψ₁)
    refine localHomeo_of_contDiffAt_chart (g := hillPrepotentialReal Ψ) hU hψ₁ hcd
      (by rw [deriv_hillPrepotentialReal Ψ hψ₁]
          exact (one_div_pos.mpr (sq_pos_of_ne_zero hψ₁)).ne')
      (OnePoint.affineChart (𝕜 := ℝ)) (by simp [OnePoint.affineChart_target]) fun x hx ↦ ?_
    change hillPrepotentialProj Ψ x = (OnePoint.affineChart (𝕜 := ℝ)).symm _
    rw [OnePoint.affineChart_symm_apply, hillPrepotentialProj_def, hillPrepotentialReal_def]
    split_ifs with hx₁; exacts [absurd hx₁ hx, rfl]

private noncomputable def circleProjChart {L : ℝ → ℝ} (Ψ : ODE.HillBasis L) (a : ℝ)
    (I : Set ℝ) (hI : IsOpen I) (_hsub : I ⊆ Set.Ioo a (a + 2 * Real.pi))
    (hinj : Set.InjOn (hillPrepotentialProj Ψ) I) :
    OpenPartialHomeomorph (AddCircle (2 * Real.pi)) (OnePoint ℝ) :=
  (circleSubchart a I hI).symm.trans (localHomeoOnToOpenPartialHomeomorph hI
    (isLocalHomeomorph_hillPrepotentialProj Ψ).isLocalHomeomorphOn hinj)

private lemma circleProjChart_source {L : ℝ → ℝ} (Ψ : ODE.HillBasis L) (a : ℝ) {I : Set ℝ}
    (hI : IsOpen I) (hsub : I ⊆ Set.Ioo a (a + 2 * Real.pi))
    (hinj : Set.InjOn (hillPrepotentialProj Ψ) I) :
    (circleProjChart Ψ a I hI hsub hinj).source = ((↑) : ℝ → AddCircle (2 * Real.pi)) '' I := by
  rw [circleProjChart, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
    circleSubchart_target hI hsub]
  exact inter_eq_left.mpr fun z hz ↦ by
    have hm := (circleSubchart a I hI).map_target ((circleSubchart_target hI hsub).symm ▸ hz)
    rwa [circleSubchart_source hI hsub] at hm

private lemma circleProjChart_transition {L : ℝ → ℝ} (Ψ : ODE.HillBasis L)
    (hper : Function.Periodic L (2 * Real.pi)) {a₁ a₂ : ℝ} {I₁ I₂ : Set ℝ}
    (hI₁ : IsOpen I₁) (hI₂ : IsOpen I₂)
    (hsub₁ : I₁ ⊆ Set.Ioo a₁ (a₁ + 2 * Real.pi)) (hsub₂ : I₂ ⊆ Set.Ioo a₂ (a₂ + 2 * Real.pi))
    (hinj₁ : Set.InjOn (hillPrepotentialProj Ψ) I₁)
    (hinj₂ : Set.InjOn (hillPrepotentialProj Ψ) I₂) :
    let e₁ := circleProjChart Ψ a₁ I₁ hI₁ hsub₁ hinj₁
    let e₂ := circleProjChart Ψ a₂ I₂ hI₂ hsub₂ hinj₂
    ∀ w ∈ (e₁.symm ≫ₕ e₂).source, ∃ g : PSL(2, ℝ), e₁.symm ≫ₕ e₂ =ᶠ[𝓝 w] (g • ·) := by
  intro e₁ e₂ w hw; let c₁ := circleSubchart a₁ I₁ hI₁; let c₂ := circleSubchart a₂ I₂ hI₂
  have hz1 : e₁.symm w ∈ c₁.target := by
    have hm := e₁.map_target hw.1
    rwa [circleProjChart_source Ψ a₁ hI₁ hsub₁ hinj₁, ← circleSubchart_target hI₁ hsub₁] at hm
  have hz2 : e₁.symm w ∈ c₂.target := by
    have hw2 : e₁.symm w ∈ e₂.source := hw.2
    rwa [circleProjChart_source Ψ a₂ hI₂ hsub₂ hinj₂, ← circleSubchart_target hI₂ hsub₂] at hw2
  obtain ⟨k, hk⟩ := circleSubchart_lifts_eventuallyEq
    (e₁.continuousOn_symm.continuousAt (e₁.open_target.mem_nhds hw.1)) hz1 hz2
  refine ⟨((swapConj (Ψ.monodromyMatrix (2 * Real.pi)) : SL(2, ℝ)) : PSL(2, ℝ)) ^ k, ?_⟩
  filter_upwards [e₁.open_target.mem_nhds hw.1, hk] with y hy hyk
  change hillPrepotentialProj Ψ (c₂.symm (e₁.symm y)) = _
  rw [hyk, hillPrepotentialProj_add_zsmul Ψ hper k]; congr 1; exact e₁.right_inv hy

private lemma exists_projChart_ball {L : ℝ → ℝ} (Ψ : ODE.HillBasis L)
    (x : AddCircle (2 * Real.pi)) : ∃ θ₀ δ : ℝ, 0 < δ ∧ δ < Real.pi ∧
      Set.InjOn (hillPrepotentialProj Ψ) (Ioo (θ₀ - δ) (θ₀ + δ)) ∧
      x = (θ₀ : AddCircle (2 * Real.pi)) := by
  let θ₀ : ℝ := (AddCircle.equivIco (2 * Real.pi) 0 x : ℝ)
  obtain ⟨e, he0, he⟩ := isLocalHomeomorph_hillPrepotentialProj Ψ θ₀
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.isOpen_iff.mp e.open_source θ₀ he0
  refine ⟨θ₀, min δ₀ (Real.pi / 2), lt_min hδ₀ (half_pos Real.pi_pos),
    lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.pi_pos]), fun a ha b hb h ↦ ?_,
    (AddCircle.coe_equivIco (p := 2 * Real.pi) (a := 0)).symm⟩
  have hm : ∀ z ∈ Ioo (θ₀ - min δ₀ (Real.pi / 2)) (θ₀ + min δ₀ (Real.pi / 2)), z ∈ e.source :=
    fun z hz ↦ hball <| by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      exact ⟨by linarith [hz.1, min_le_left δ₀ (Real.pi / 2)],
        by linarith [hz.2, min_le_left δ₀ (Real.pi / 2)]⟩
  rw [he] at h; exact e.injOn (hm a ha) (hm b hb) h

private lemma projChartAt_sub {L : ℝ → ℝ} (Ψ : ODE.HillBasis L) (x : AddCircle (2 * Real.pi)) :
    let h := exists_projChart_ball Ψ x
    Ioo (h.choose - h.choose_spec.choose) (h.choose + h.choose_spec.choose) ⊆
      Ioo (h.choose - Real.pi) (h.choose - Real.pi + 2 * Real.pi) := fun _ hz ↦
  ⟨by linarith [hz.1, (exists_projChart_ball Ψ x).choose_spec.choose_spec.2.1],
   by linarith [hz.2, (exists_projChart_ball Ψ x).choose_spec.choose_spec.2.1]⟩

/-- Canonical projective $(\mathbb{R}P^1, \mathrm{PSL}(2,\mathbb{R}))$-`ChartedSpace` structure
on $S^1 = \mathrm{AddCircle}(2\pi)$ induced by any Hill basis $\Psi$
(`main.tex:4022–4029, 4092–4107`). -/
@[instance_reducible] noncomputable def projChartedSpace {L : ℝ → ℝ} (Ψ : ODE.HillBasis L) :
    ChartedSpace (OnePoint ℝ) (AddCircle (2 * Real.pi)) where
  atlas := Set.range fun x ↦ let h := exists_projChart_ball Ψ x
    circleProjChart Ψ (h.choose - Real.pi)
      (Ioo (h.choose - h.choose_spec.choose) (h.choose + h.choose_spec.choose))
      isOpen_Ioo (projChartAt_sub Ψ x) h.choose_spec.choose_spec.2.2.1
  chartAt x := let h := exists_projChart_ball Ψ x
    circleProjChart Ψ (h.choose - Real.pi)
      (Ioo (h.choose - h.choose_spec.choose) (h.choose + h.choose_spec.choose))
      isOpen_Ioo (projChartAt_sub Ψ x) h.choose_spec.choose_spec.2.2.1
  chart_mem_atlas x := ⟨x, rfl⟩
  mem_chart_source x := by
    let h := exists_projChart_ball Ψ x; let spec := h.choose_spec.choose_spec
    dsimp only; rw [circleProjChart_source Ψ (h.choose - Real.pi)]
    exact ⟨h.choose, ⟨by linarith [spec.1], by linarith [spec.1]⟩, spec.2.2.2.symm⟩

theorem hasGroupoid_projChartedSpace {L : ℝ → ℝ} (Ψ : ODE.HillBasis L)
    (hper : Function.Periodic L (2 * Real.pi)) :
    let _ : ChartedSpace (OnePoint ℝ) (AddCircle (2 * Real.pi)) := projChartedSpace Ψ
    HasGroupoid (AddCircle (2 * Real.pi)) (TauCeti.smulGroupoid PSL(2, ℝ) (OnePoint ℝ)) := by
  let _ : ChartedSpace (OnePoint ℝ) (AddCircle (2 * Real.pi)) := projChartedSpace Ψ
  rw [TauCeti.hasGroupoid_smulGroupoid_iff]; rintro e ⟨x, rfl⟩ e' ⟨x', rfl⟩ w hw
  exact circleProjChart_transition Ψ hper _ _ (projChartAt_sub Ψ x) (projChartAt_sub Ψ x')
    _ _ w hw

/-- Explicit 2-chart projective structure $\{(U_1, F_1), (U_2, F_2)\}$ on $S^1$ when $F_\Psi$ is
injective on $(-\pi, \pi)$ and $(0, 2\pi)$ (`main.tex:4095–4107`, eq. (5.11)–(5.12)). -/
@[instance_reducible] noncomputable def projTwoChartedSpace {L : ℝ → ℝ} (Ψ : ODE.HillBasis L)
    (hinj1 : Set.InjOn (hillPrepotentialProj Ψ) (Set.Ioo (-Real.pi) Real.pi))
    (hinj2 : Set.InjOn (hillPrepotentialProj Ψ) (Set.Ioo 0 (2 * Real.pi))) :
    ChartedSpace (OnePoint ℝ) (AddCircle (2 * Real.pi)) := by
  classical
  have hsub1 : Ioo (-Real.pi) Real.pi ⊆ Ioo (-Real.pi) (-Real.pi + 2 * Real.pi) :=
    fun _ h ↦ ⟨h.1, by linarith [h.2]⟩
  have hsub2 : Ioo 0 (2 * Real.pi) ⊆ Ioo 0 (0 + 2 * Real.pi) := fun _ h ↦ ⟨h.1, by linarith [h.2]⟩
  let c1 := circleProjChart Ψ (-Real.pi) (Ioo (-Real.pi) Real.pi) isOpen_Ioo hsub1 hinj1
  let c2 := circleProjChart Ψ 0 (Ioo 0 (2 * Real.pi)) isOpen_Ioo hsub2 hinj2
  exact { atlas := {c1, c2}, chartAt := fun x ↦ if x ∈ circleU1 then c1 else c2
          chart_mem_atlas := fun x ↦ by split_ifs <;> simp
          mem_chart_source := fun x ↦ by
            split_ifs with hx
            · dsimp only [c1]; rwa [circleProjChart_source Ψ (-Real.pi) isOpen_Ioo hsub1 hinj1]
            · dsimp only [c2]; rw [circleProjChart_source Ψ 0 isOpen_Ioo hsub2 hinj2]
              exact (circleU1_union_circleU2 ▸ mem_univ x).resolve_left hx }

theorem hasGroupoid_projTwoChartedSpace {L : ℝ → ℝ} (Ψ : ODE.HillBasis L)
    (hper : Function.Periodic L (2 * Real.pi))
    (hinj1 : Set.InjOn (hillPrepotentialProj Ψ) (Set.Ioo (-Real.pi) Real.pi))
    (hinj2 : Set.InjOn (hillPrepotentialProj Ψ) (Set.Ioo 0 (2 * Real.pi))) :
    let _ : ChartedSpace (OnePoint ℝ) (AddCircle (2 * Real.pi)) :=
      projTwoChartedSpace Ψ hinj1 hinj2
    HasGroupoid (AddCircle (2 * Real.pi)) (TauCeti.smulGroupoid PSL(2, ℝ) (OnePoint ℝ)) := by
  let _ : ChartedSpace (OnePoint ℝ) (AddCircle (2 * Real.pi)) := projTwoChartedSpace Ψ hinj1 hinj2
  rw [TauCeti.hasGroupoid_smulGroupoid_iff]
  rintro e (rfl | rfl) e' (rfl | rfl) w hw <;>
    exact circleProjChart_transition Ψ hper _ _ _ _ _ _ w hw

/-- Explicit transition on $C_+$ and $C_-$ for the 2-chart projective atlas (`main.tex:4085–4107`,
eq. (5.12)): identity on $C_+$ and monodromy $M_\Psi \in \mathrm{PSL}(2,\mathbb{R})$ on $C_-$. -/
theorem projTwoChartedSpace_trans_cPlus_cMinus {L : ℝ → ℝ} (Ψ : ODE.HillBasis L)
    (hper : Function.Periodic L (2 * Real.pi))
    (hinj1 : Set.InjOn (hillPrepotentialProj Ψ) (Set.Ioo (-Real.pi) Real.pi))
    (hinj2 : Set.InjOn (hillPrepotentialProj Ψ) (Set.Ioo 0 (2 * Real.pi))) :
    let _ : ChartedSpace (OnePoint ℝ) (AddCircle (2 * Real.pi)) :=
      projTwoChartedSpace Ψ hinj1 hinj2
    let c1 := chartAt (OnePoint ℝ) ((0 : ℝ) : AddCircle (2 * Real.pi))
    let c2 := chartAt (OnePoint ℝ) ((Real.pi : ℝ) : AddCircle (2 * Real.pi))
    (∀ x ∈ circleCPlus, c2 x = c1 x) ∧
    (∀ x ∈ circleCMinus,
      c2 x = ((swapConj (Ψ.monodromyMatrix (2 * Real.pi)) : SL(2, ℝ)) : PSL(2, ℝ)) • c1 x) := by
  classical
  let _ : ChartedSpace (OnePoint ℝ) (AddCircle (2 * Real.pi)) := projTwoChartedSpace Ψ hinj1 hinj2
  have hsub1 : Ioo (-Real.pi) Real.pi ⊆ Ioo (-Real.pi) (-Real.pi + 2 * Real.pi) :=
    fun _ h ↦ ⟨h.1, by linarith [h.2]⟩
  have hsub2 : Ioo 0 (2 * Real.pi) ⊆ Ioo 0 (0 + 2 * Real.pi) := fun _ h ↦ ⟨h.1, by linarith [h.2]⟩
  have hc1_def : chartAt (OnePoint ℝ) ((0 : ℝ) : AddCircle (2 * Real.pi)) =
      circleProjChart Ψ (-Real.pi) (Ioo (-Real.pi) Real.pi) isOpen_Ioo hsub1 hinj1 :=
    ite_eq_left_iff.mpr fun h ↦ absurd ⟨0, ⟨by linarith [Real.pi_pos], Real.pi_pos⟩, rfl⟩ h
  have hc2_def : chartAt (OnePoint ℝ) ((Real.pi : ℝ) : AddCircle (2 * Real.pi)) =
      circleProjChart Ψ 0 (Ioo 0 (2 * Real.pi)) isOpen_Ioo hsub2 hinj2 :=
    ite_eq_right_iff.mpr fun h ↦ absurd (circleU1_eq_compl ▸ h) (by
      rw [mem_compl_iff, not_not, mem_singleton_iff, addCircle_coe_eq_iff]
      exact ⟨-1, by simp; ring⟩)
  let s1 := circleSubchart (-Real.pi) (Ioo (-Real.pi) Real.pi) isOpen_Ioo
  let s2 := circleSubchart 0 (Ioo 0 (2 * Real.pi)) isOpen_Ioo
  have lifts : ∀ x ∈ circleU1 ∩ circleU2,
      s1.symm x ∈ Ioo (-Real.pi) Real.pi ∧ s2.symm x ∈ Ioo 0 (2 * Real.pi) ∧
      (s1.symm x : AddCircle (2 * Real.pi)) = x ∧ (s2.symm x : AddCircle (2 * Real.pi)) = x :=
    fun x hx ↦
      have ht1 : x ∈ s1.target := (circleSubchart_target isOpen_Ioo hsub1).symm ▸ hx.1
      have ht2 : x ∈ s2.target := (circleSubchart_target isOpen_Ioo hsub2).symm ▸ hx.2
      ⟨(circleSubchart_source isOpen_Ioo hsub1) ▸ s1.map_target ht1,
        (circleSubchart_source isOpen_Ioo hsub2) ▸ s2.map_target ht2,
        s1.right_inv ht1, s2.right_inv ht2⟩
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨hm1, hm2, hcoe1, hcoe2⟩ := lifts x (circleU1_inter_circleU2.ge (Or.inl hx))
    have heq := circleCPlus_lift_eq hm1 hm2 (hcoe1.trans hcoe2.symm) (by rwa [hcoe1])
    change (chartAt (OnePoint ℝ) ((Real.pi : ℝ) : AddCircle (2 * Real.pi))) x = _
    rw [hc1_def, hc2_def]; change hillPrepotentialProj Ψ (s2.symm x) = _; rw [heq]; rfl
  · obtain ⟨hm1, hm2, hcoe1, hcoe2⟩ := lifts x (circleU1_inter_circleU2.ge (Or.inr hx))
    have heq := circleCMinus_lift_eq hm1 hm2 (hcoe1.trans hcoe2.symm) (by rwa [hcoe1])
    change (chartAt (OnePoint ℝ) ((Real.pi : ℝ) : AddCircle (2 * Real.pi))) x = _
    rw [hc1_def, hc2_def]; change hillPrepotentialProj Ψ (s2.symm x) = _
    rw [heq, hillPrepotentialProj_add_period Ψ hper, pslMk_smul_onePoint]; rfl

private lemma strictMonoOn_hillPrepotentialReal_of_convex {L : ℝ → ℝ} (Ψ : ODE.HillBasis L)
    {s : Set ℝ} (hs : Convex ℝ s) (hne : ∀ φ ∈ s, Ψ.ψ₁ φ ≠ 0) :
    StrictMonoOn (hillPrepotentialReal Ψ) s :=
  strictMonoOn_of_deriv_pos hs ((show hillPrepotentialReal Ψ = fun x ↦ Ψ.ψ₂ x / Ψ.ψ₁ x from
    funext (hillPrepotentialReal_def Ψ)) ▸
    Ψ.contDiff_ψ₂.continuous.continuousOn.div Ψ.contDiff_ψ₁.continuous.continuousOn hne)
    fun x hx ↦ by
      rw [deriv_hillPrepotentialReal Ψ (hne x (interior_subset hx))]
      exact one_div_pos.mpr (sq_pos_of_ne_zero (hne x (interior_subset hx)))

private lemma hillPrepotentialProj_coe_apply {L : ℝ → ℝ} (Ψ : ODE.HillBasis L) {φ : ℝ}
    (h : Ψ.ψ₁ φ ≠ 0) : hillPrepotentialProj Ψ φ = (hillPrepotentialReal Ψ φ : OnePoint ℝ) := by
  rw [hillPrepotentialProj_def, ite_eq_right_iff.mpr fun h' ↦ absurd h' h, hillPrepotentialReal_def]

private lemma injOn_hillPrepotentialProj_of_ne_zero {L : ℝ → ℝ} (Ψ : ODE.HillBasis L)
    {a b : ℝ} (hne : ∀ φ ∈ Ioo a b, Ψ.ψ₁ φ ≠ 0) :
    Set.InjOn (hillPrepotentialProj Ψ) (Ioo a b) := fun x hx y hy hxy ↦ by
  rw [hillPrepotentialProj_coe_apply Ψ (hne x hx),
    hillPrepotentialProj_coe_apply Ψ (hne y hy)] at hxy
  exact (strictMonoOn_hillPrepotentialReal_of_convex Ψ (convex_Ioo a b) hne).injOn hx hy
    (OnePoint.coe_injective hxy)

private lemma injOn_hillPrepotentialProj_split_zero {L : ℝ → ℝ} (Ψ : ODE.HillBasis L)
    {a c b : ℝ} (hzero : Ψ.ψ₁ c = 0) (hneL : ∀ φ ∈ Ioo a c, Ψ.ψ₁ φ ≠ 0)
    (hneR : ∀ φ ∈ Ioo c b, Ψ.ψ₁ φ ≠ 0) (hposL : ∀ φ ∈ Ioo a c, 0 < hillPrepotentialReal Ψ φ)
    (hnegR : ∀ φ ∈ Ioo c b, hillPrepotentialReal Ψ φ < 0) :
    Set.InjOn (hillPrepotentialProj Ψ) (Ioo a b) := by
  have hinf : hillPrepotentialProj Ψ c = OnePoint.infty := by
    rw [hillPrepotentialProj_def, ite_eq_left_iff.mpr fun h ↦ absurd hzero h]
  have hne : ∀ u ∈ Ioo a b, ∀ v ∈ Ioo a b, u < v →
      hillPrepotentialProj Ψ u ≠ hillPrepotentialProj Ψ v := fun u hu v hv huv hxy ↦ by
    rcases lt_trichotomy u c with huc | rfl | huc
    · rcases lt_trichotomy v c with hvc | rfl | hvc
      · exact huv.ne (injOn_hillPrepotentialProj_of_ne_zero Ψ hneL ⟨hu.1, huc⟩ ⟨hv.1, hvc⟩ hxy)
      · exact OnePoint.coe_ne_infty _
          (hinf ▸ hillPrepotentialProj_coe_apply Ψ (hneL u ⟨hu.1, huc⟩) ▸ hxy)
      · rw [hillPrepotentialProj_coe_apply Ψ (hneL u ⟨hu.1, huc⟩),
          hillPrepotentialProj_coe_apply Ψ (hneR v ⟨hvc, hv.2⟩)] at hxy
        linarith [OnePoint.coe_injective hxy, hposL u ⟨hu.1, huc⟩, hnegR v ⟨hvc, hv.2⟩]
    · exact OnePoint.infty_ne_coe _
        (hinf ▸ hillPrepotentialProj_coe_apply Ψ (hneR v ⟨huv, hv.2⟩) ▸ hxy)
    · exact huv.ne
        (injOn_hillPrepotentialProj_of_ne_zero Ψ hneR ⟨huc, hu.2⟩ ⟨huc.trans huv, hv.2⟩ hxy)
  intro x hx y hy hxy; by_contra hne_xy
  rcases lt_or_gt_of_ne hne_xy with hlt | hlt
  exacts [hne x hx y hy hlt hxy, hne y hy x hx hlt hxy.symm]

private lemma injOn_halfCos_split_zero {L : ℝ → ℝ} (Ψ : ODE.HillBasis L)
    (hcos : ∀ φ, Real.cos (φ / 2) ≠ 0 → Ψ.ψ₁ φ ≠ 0) (hpi : Ψ.ψ₁ Real.pi = 0)
    (hpos : ∀ φ ∈ Ioo 0 Real.pi, 0 < hillPrepotentialReal Ψ φ)
    (hneg : ∀ φ ∈ Ioo Real.pi (2 * Real.pi), hillPrepotentialReal Ψ φ < 0) :
    Set.InjOn (hillPrepotentialProj Ψ) (Ioo (-Real.pi) Real.pi) ∧
    Set.InjOn (hillPrepotentialProj Ψ) (Ioo 0 (2 * Real.pi)) :=
  ⟨injOn_hillPrepotentialProj_of_ne_zero Ψ fun φ hφ ↦ hcos φ (cos_half_pos φ hφ.1 hφ.2).ne',
   injOn_hillPrepotentialProj_split_zero Ψ hpi
     (fun φ hφ ↦ hcos φ (cos_half_pos φ (by linarith [Real.pi_pos, hφ.1]) hφ.2).ne')
     (fun φ hφ ↦ hcos φ (cos_half_neg φ hφ.1 (by linarith [Real.pi_pos, hφ.2])).ne) hpos hneg⟩

private lemma injOn_hillPrepotentialProj_of_all_ne_zero {L : ℝ → ℝ} (Ψ : ODE.HillBasis L)
    (hne : ∀ φ, Ψ.ψ₁ φ ≠ 0) (s : Set ℝ) : Set.InjOn (hillPrepotentialProj Ψ) s :=
  fun x _ y _ hxy ↦ injOn_hillPrepotentialProj_of_ne_zero Ψ (a := min x y - 1) (b := max x y + 1)
    (fun φ _ ↦ hne φ) ⟨by linarith [min_le_left x y], by linarith [le_max_left x y]⟩
    ⟨by linarith [min_le_right x y], by linarith [le_max_right x y]⟩ hxy

theorem injOn_hillPrepotentialProj_hypStdBasis (ℓ : ℝ) (hℓ : 0 < ℓ) (s : Set ℝ) :
    Set.InjOn (hillPrepotentialProj (hypStdBasis ℓ hℓ)) s :=
  injOn_hillPrepotentialProj_of_all_ne_zero _ (fun φ ↦ by rw [hypStdBasis_ψ₁]; positivity) s

theorem injOn_hillPrepotentialProj_parStdBasis (s : Set ℝ) :
    Set.InjOn (hillPrepotentialProj parStdBasis) s :=
  injOn_hillPrepotentialProj_of_all_ne_zero _
    (fun _ ↦ by rw [parStdBasis_ψ₁]; exact (Real.sqrt_pos.mpr Real.two_pi_pos).ne') s

private lemma injOn_projScaledTan_Ioo {c : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1)
    {L : ℝ → ℝ} (Ψ : ODE.HillBasis L) {A : ℝ → ℝ} (hA : ∀ φ, 0 < A φ)
    (hψ₁ : ∀ φ, Ψ.ψ₁ φ = A φ * Real.cos (c * φ / 2))
    (hψ₂ : ∀ φ, Ψ.ψ₂ φ = A φ * Real.sin (c * φ / 2)) :
    Set.InjOn (hillPrepotentialProj Ψ) (Ioo (-Real.pi) Real.pi) ∧
    Set.InjOn (hillPrepotentialProj Ψ) (Ioo 0 (2 * Real.pi)) := by
  have hne : ∀ a b : ℝ, -Real.pi ≤ c * a → c * b ≤ Real.pi → ∀ φ ∈ Ioo a b, Ψ.ψ₁ φ ≠ 0 :=
    fun a b ha hb φ hφ ↦ by
      rw [hψ₁]; exact mul_ne_zero (hA φ).ne' (cos_half_pos (c * φ)
        (lt_of_le_of_lt ha (mul_lt_mul_of_pos_left hφ.1 hc0))
        (lt_of_lt_of_le (mul_lt_mul_of_pos_left hφ.2 hc0) hb)).ne'
  refine ⟨injOn_hillPrepotentialProj_of_ne_zero Ψ (hne (-Real.pi) Real.pi
    (by nlinarith [Real.pi_pos, hc1]) (by nlinarith [Real.pi_pos, hc1])), ?_⟩
  by_cases hc : c ≤ 1 / 2
  · exact injOn_hillPrepotentialProj_of_ne_zero Ψ
      (hne 0 (2 * Real.pi) (by nlinarith [Real.pi_pos, hc0]) (by nlinarith [Real.pi_pos, hc]))
  · push Not at hc
    have hval : ∀ φ, hillPrepotentialReal Ψ φ = Real.sin (c * φ / 2) / Real.cos (c * φ / 2) :=
      fun φ ↦ by rw [hillPrepotentialReal_def, hψ₁, hψ₂, mul_div_mul_left _ _ (hA φ).ne']
    refine injOn_hillPrepotentialProj_split_zero Ψ (c := Real.pi / c)
      (by rw [hψ₁, mul_div_cancel₀ _ hc0.ne', Real.cos_pi_div_two, mul_zero])
      (hne 0 (Real.pi / c) (by nlinarith [Real.pi_pos, hc0]) (by rw [mul_div_cancel₀ _ hc0.ne']))
      (fun φ hφ ↦ by
        rw [hψ₁]; exact mul_ne_zero (hA φ).ne' (cos_half_neg (c * φ)
          ((div_lt_iff₀' hc0).mp hφ.1) (by nlinarith [Real.pi_pos, hφ.2, hc1])).ne)
      (fun φ hφ ↦ by
        rw [hval]; exact div_pos (sin_half_pos (c * φ) (mul_pos hc0 hφ.1)
          (by linarith [(lt_div_iff₀' hc0).mp hφ.2, Real.pi_pos]))
          (cos_half_pos (c * φ) (by linarith [Real.pi_pos, mul_pos hc0 hφ.1])
            ((lt_div_iff₀' hc0).mp hφ.2)))
      (fun φ hφ ↦ by
        rw [hval]; exact div_neg_of_pos_of_neg
          (sin_half_pos (c * φ) (by linarith [Real.pi_pos, (div_lt_iff₀' hc0).mp hφ.1])
            (by nlinarith [Real.pi_pos, hφ.2, hc1]))
          (cos_half_neg (c * φ) ((div_lt_iff₀' hc0).mp hφ.1)
            (by nlinarith [Real.pi_pos, hφ.2, hc1])))

theorem injOn_hillPrepotentialProj_degBasis_one :
    Set.InjOn (hillPrepotentialProj (degBasis 1 le_rfl)) (Ioo (-Real.pi) Real.pi) ∧
    Set.InjOn (hillPrepotentialProj (degBasis 1 le_rfl)) (Ioo 0 (2 * Real.pi)) :=
  injOn_projScaledTan_Ioo one_pos le_rfl (degBasis 1 le_rfl)
    (A := fun _ ↦ (Real.sqrt ((1 : ℝ) / 2))⁻¹) (fun _ ↦ by positivity)
    (fun _ ↦ by simp [degBasis_ψ₁, div_eq_inv_mul, mul_comm])
    (fun _ ↦ by simp [degBasis_ψ₂, div_eq_inv_mul, mul_comm])

theorem injOn_hillPrepotentialProj_ellBasis {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1) :
    Set.InjOn (hillPrepotentialProj (ellBasis α 0 (by simpa using hα.1)))
      (Ioo (-Real.pi) Real.pi) ∧
    Set.InjOn (hillPrepotentialProj (ellBasis α 0 (by simpa using hα.1)))
      (Ioo 0 (2 * Real.pi)) :=
  injOn_projScaledTan_Ioo hα.1 hα.2.le (ellBasis α 0 (by simpa using hα.1))
    (A := fun _ ↦ (Real.sqrt ((α + (0 : ℕ)) / 2))⁻¹)
    (fun _ ↦ inv_pos.mpr (Real.sqrt_pos.mpr (by simp; linarith [hα.1])))
    (fun _ ↦ by simp only [ellBasis_ψ₁, Nat.cast_zero, add_zero, div_eq_inv_mul]; ring_nf)
    (fun _ ↦ by simp only [ellBasis_ψ₂, Nat.cast_zero, add_zero, div_eq_inv_mul]; ring_nf)

theorem injOn_hillPrepotentialProj_exoticHypBasis (ℓ : ℝ) (hℓ : 0 < ℓ) (hℓ1 : ℓ < 1) :
    Set.InjOn (hillPrepotentialProj (exoticHypBasis ℓ 1 le_rfl hℓ (by simpa using hℓ1)))
      (Ioo (-Real.pi) Real.pi) ∧
    Set.InjOn (hillPrepotentialProj (exoticHypBasis ℓ 1 le_rfl hℓ (by simpa using hℓ1)))
      (Ioo 0 (2 * Real.pi)) := by
  let Ψ := exoticHypBasis ℓ 1 le_rfl hℓ (by simpa using hℓ1)
  have hval : ∀ {φ : ℝ}, Real.cos (φ / 2) ≠ 0 →
      hillPrepotentialReal Ψ φ = Real.exp (ℓ * φ) * Real.sin (φ / 2) / Real.cos (φ / 2) :=
    fun {φ} hc ↦ by
      have hden : (0 : ℝ) < (1 + ℓ * Real.sin φ) / 2 := by nlinarith [Real.neg_one_le_sin φ]
      rw [hillPrepotentialReal_def, exoticHypBasis_ψ₁, exoticHypBasis_ψ₂]
      simp only [Nat.cast_one, one_mul]
      rw [div_div_div_cancel_right₀ (Real.sqrt_pos.mpr hden).ne', Real.exp_neg]
      field_simp [hc, Real.exp_ne_zero _]
      rw [← Real.exp_nat_mul, show (2 : ℕ) * (ℓ * φ / 2) = ℓ * φ by ring, mul_comm]
  refine injOn_halfCos_split_zero Ψ
    (fun φ hc ↦ (exoticHypBasis_ψ₁_eq_zero_iff ℓ 1 le_rfl hℓ _ φ).not.mpr (by simpa using hc))
    ((exoticHypBasis_ψ₁_eq_zero_iff ℓ 1 le_rfl hℓ _ Real.pi).mpr (by simp))
    (fun φ hφ ↦ by
      have hc := cos_half_pos φ (by linarith [Real.pi_pos, hφ.1]) hφ.2; rw [hval hc.ne']
      exact div_pos (mul_pos (Real.exp_pos _)
        (sin_half_pos φ hφ.1 (by linarith [Real.pi_pos, hφ.2]))) hc)
    (fun φ hφ ↦ by
      have hc := cos_half_neg φ hφ.1 (by linarith [Real.pi_pos, hφ.2]); rw [hval hc.ne]
      exact div_neg_of_pos_of_neg
        (mul_pos (Real.exp_pos _) (sin_half_pos φ (by linarith [Real.pi_pos, hφ.1]) hφ.2)) hc)

theorem injOn_hillPrepotentialProj_smoothExoticHypBasis (ℓ : ℝ) (hℓ : 0 < ℓ) :
    Set.InjOn (hillPrepotentialProj (smoothExoticHypBasis ℓ 1 le_rfl hℓ))
      (Ioo (-Real.pi) Real.pi) ∧
    Set.InjOn (hillPrepotentialProj (smoothExoticHypBasis ℓ 1 le_rfl hℓ))
      (Ioo 0 (2 * Real.pi)) := by
  let Ψ := smoothExoticHypBasis ℓ 1 le_rfl hℓ
  have hne : ∀ φ, Real.cos (φ / 2) ≠ 0 → Ψ.ψ₁ φ ≠ 0 := fun φ hc ↦
    (smoothExoticHypBasis_ψ₁_eq_zero_iff ℓ 1 le_rfl hℓ φ).not.mpr (by simpa using hc)
  have hzero : ∀ φ, φ = 0 ∨ φ = 2 * Real.pi → Real.cos (φ / 2) ≠ 0 →
      hillPrepotentialReal Ψ φ = 0 := fun φ hφ hc ↦ by
    have hv := (vHyperbolic_smoothExoticHypBasis_zero_iff ℓ 1 le_rfl hℓ φ).mpr
      (by rcases hφ with rfl | rfl <;> simp)
    rw [vHyperbolic_apply, mul_eq_zero] at hv
    rw [hillPrepotentialReal_def, hv.resolve_left (hne φ hc), zero_div]
  refine injOn_halfCos_split_zero Ψ hne
    ((smoothExoticHypBasis_ψ₁_eq_zero_iff ℓ 1 le_rfl hℓ Real.pi).mpr (by simp))
    (fun φ hφ ↦ hzero 0 (Or.inl rfl) (by simp) ▸
      strictMonoOn_hillPrepotentialReal_of_convex Ψ (convex_Ico 0 Real.pi)
        (fun x hx ↦ hne x (cos_half_pos x (by linarith [Real.pi_pos, hx.1]) hx.2).ne')
        ⟨le_rfl, Real.pi_pos⟩ ⟨hφ.1.le, hφ.2⟩ hφ.1)
    (fun φ hφ ↦ hzero (2 * Real.pi) (Or.inr rfl)
      (by rw [show 2 * Real.pi / 2 = Real.pi by ring, Real.cos_pi]; norm_num) ▸
      strictMonoOn_hillPrepotentialReal_of_convex Ψ (convex_Ioc Real.pi (2 * Real.pi))
        (fun x hx ↦ hne x (cos_half_neg x hx.1 (by linarith [Real.pi_pos, hx.2])).ne)
        ⟨hφ.1, hφ.2.le⟩ ⟨by linarith [Real.pi_pos], le_rfl⟩ hφ.2)

private lemma tan_gt_self_Ioo {x : ℝ} (hx0 : 0 < x) (hxpi : x < Real.pi / 2) : x < Real.tan x := by
  have hmono : StrictMonoOn (fun t ↦ Real.tan t - t) (Ico 0 (Real.pi / 2)) :=
    strictMonoOn_of_deriv_pos (convex_Ico 0 (Real.pi / 2))
      (continuousOn_of_forall_continuousAt fun t ht ↦ (Real.continuousAt_tan.mpr
        (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, ht.1], ht.2⟩).ne').sub
        continuousAt_id)
      fun t ht ↦ by
        rw [interior_Ico] at ht
        have hc := (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, ht.1], ht.2⟩).ne'
        rw [((Real.hasDerivAt_tan hc).fun_sub (hasDerivAt_id' t)).deriv, sub_pos,
          one_lt_div (sq_pos_of_ne_zero hc)]
        nlinarith [Real.cos_sq_add_sin_sq t, sq_pos_of_pos
          (Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [Real.pi_pos, ht.2]))]
  simpa using hmono ⟨le_rfl, half_pos Real.pi_pos⟩ ⟨hx0.le, hxpi⟩ hx0

private lemma exoticPar_real_eq {s t : ℝ} (hst : -Real.pi < s * t) {φ : ℝ}
    (hc : Real.cos (φ / 2) ≠ 0) :
    hillPrepotentialReal (exoticParBasis s t 1 le_rfl (by simpa using hst)) φ =
      Real.tan (φ / 2) + s * t / (2 * Real.pi) * φ := by
  have hden := exoticParDenom_pos (n := 1) le_rfl (by simpa using hst) φ
  rw [exoticParDenom_apply, Nat.cast_one, one_mul] at hden
  rw [hillPrepotentialReal_def, exoticParBasis_ψ₁, exoticParBasis_ψ₂]
  simp only [Nat.cast_one, one_mul]
  rw [div_div_div_cancel_right₀ (Real.sqrt_pos.mpr hden).ne', Real.tan_eq_sin_div_cos]
  field_simp [hc]

private lemma exoticPar_ne_zero {s t : ℝ} (hst : -Real.pi < s * t) {φ : ℝ}
    (hc : Real.cos (φ / 2) ≠ 0) : (exoticParBasis s t 1 le_rfl (by simpa using hst)).ψ₁ φ ≠ 0 :=
  (exoticParBasis_ψ₁_eq_zero_iff s t 1 le_rfl _ φ).not.mpr (by simpa using hc)

theorem injOn_hillPrepotentialProj_exoticParBasis {s t : ℝ} (hst : -Real.pi < s * t)
    (hst0 : s * t ≤ 0) :
    Set.InjOn (hillPrepotentialProj (exoticParBasis s t 1 le_rfl (by simpa using hst)))
      (Ioo (-Real.pi) Real.pi) ∧
    Set.InjOn (hillPrepotentialProj (exoticParBasis s t 1 le_rfl (by simpa using hst)))
      (Ioo 0 (2 * Real.pi)) :=
  injOn_halfCos_split_zero _ (fun _ hc ↦ exoticPar_ne_zero hst hc)
    ((exoticParBasis_ψ₁_eq_zero_iff s t 1 le_rfl _ Real.pi).mpr (by simp))
    (fun φ hφ ↦ by
      rw [exoticPar_real_eq hst (cos_half_pos φ (by linarith [Real.pi_pos, hφ.1]) hφ.2).ne']
      have htan := tan_gt_self_Ioo (half_pos hφ.1) (by linarith [hφ.2])
      have hlin : -(φ / 2) < s * t / (2 * Real.pi) * φ := by
        rw [show -(φ / 2) = (-Real.pi) / (2 * Real.pi) * φ by field_simp [Real.pi_pos.ne']]
        gcongr; exact hφ.1
      linarith)
    (fun φ hφ ↦ by
      have hcos := cos_half_neg φ hφ.1 (by linarith [Real.pi_pos, hφ.2])
      rw [exoticPar_real_eq hst hcos.ne, Real.tan_eq_sin_div_cos]
      have hnonpos : s * t / (2 * Real.pi) * φ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
        (div_nonpos_of_nonpos_of_nonneg hst0 Real.two_pi_pos.le) (by linarith [Real.pi_pos, hφ.1])
      linarith [div_neg_of_pos_of_neg (sin_half_pos φ (by linarith [Real.pi_pos, hφ.1]) hφ.2) hcos])

/-- For the exotic parabolic orbit $(s, t, n) = (1, 1, 1)$, the 2-chart domain $I = (0, 2\pi)$ fails
injectivity of $F_\Psi$ (`main.tex:4082`). -/
theorem not_injOn_exoticParBasis_Ioo :
    let Ψ := exoticParBasis 1 1 1 le_rfl (by simp; linarith [Real.pi_pos])
    ¬ Set.InjOn (hillPrepotentialProj Ψ) (Set.Ioo 0 (2 * Real.pi)) := by
  intro Ψ hinj; have hst : -Real.pi < (1 : ℝ) * 1 := by linarith [Real.pi_pos]
  let φ₂ : ℝ := 5 * Real.pi / 3
  have hcos₂ : Real.cos (φ₂ / 2) = -(Real.sqrt 3 / 2) := by
    rw [show φ₂ / 2 = Real.pi - Real.pi / 6 by dsimp [φ₂]; ring, Real.cos_pi_sub,
      Real.cos_pi_div_six]
  have hval₂ : hillPrepotentialReal Ψ φ₂ = 5 / 6 - 1 / Real.sqrt 3 := by
    rw [exoticPar_real_eq hst (by rw [hcos₂]; exact neg_ne_zero.mpr (by positivity)),
      Real.tan_eq_sin_div_cos, hcos₂, show φ₂ / 2 = Real.pi - Real.pi / 6 by dsimp [φ₂]; ring,
      Real.sin_pi_sub, Real.sin_pi_div_six]
    dsimp [φ₂]; field_simp [Real.pi_pos.ne']; ring
  have hsqrt3 : (3 / 2 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hcont : ContinuousOn (hillPrepotentialReal Ψ) (Set.Icc 0 (Real.pi / 2)) :=
    (show hillPrepotentialReal Ψ = fun x ↦ Ψ.ψ₂ x / Ψ.ψ₁ x from
      funext (hillPrepotentialReal_def Ψ)) ▸
      Ψ.contDiff_ψ₂.continuous.continuousOn.div Ψ.contDiff_ψ₁.continuous.continuousOn fun x hx ↦
        exoticPar_ne_zero hst (cos_half_pos x (by linarith [Real.pi_pos, hx.1])
          (by linarith [Real.pi_pos, hx.2])).ne'
  have h0 : hillPrepotentialReal Ψ 0 = 0 := by rw [exoticPar_real_eq hst (by simp)]; simp
  have hpi2 : hillPrepotentialReal Ψ (Real.pi / 2) = 5 / 4 := by
    rw [exoticPar_real_eq hst (cos_half_pos (Real.pi / 2) (by linarith [Real.pi_pos])
        (by linarith [Real.pi_pos])).ne', show (Real.pi / 2) / 2 = Real.pi / 4 by ring,
      Real.tan_pi_div_four]
    field_simp [Real.pi_pos.ne']; ring
  have hmem : hillPrepotentialReal Ψ φ₂ ∈
      Set.Ioo (hillPrepotentialReal Ψ 0) (hillPrepotentialReal Ψ (Real.pi / 2)) := by
    rw [h0, hpi2, hval₂]
    exact ⟨by rw [sub_pos, div_lt_iff₀ (by positivity)]; nlinarith,
      by linarith [show (0 : ℝ) < 1 / Real.sqrt 3 by positivity]⟩
  obtain ⟨φ₁, hφ₁, hφ₁_eq⟩ := intermediate_value_Ioo (half_pos Real.pi_pos).le hcont hmem
  have h1 := exoticPar_ne_zero hst (cos_half_pos φ₁ (by linarith [Real.pi_pos, hφ₁.1])
    (by linarith [Real.pi_pos, hφ₁.2])).ne'
  have h2 := exoticPar_ne_zero hst (by rw [hcos₂]; exact neg_ne_zero.mpr (by positivity))
  exact (by dsimp [φ₂]; linarith [hφ₁.2, Real.pi_pos] : φ₁ ≠ φ₂)
    (hinj ⟨hφ₁.1, by linarith [Real.pi_pos, hφ₁.2]⟩
      ⟨by dsimp [φ₂]; positivity, by dsimp [φ₂]; linarith [Real.pi_pos]⟩
      (by rw [hillPrepotentialProj_coe_apply Ψ h1, hillPrepotentialProj_coe_apply Ψ h2, hφ₁_eq]))

private lemma injOn_exoticPar111_charts :
    let hst : -Real.pi < (1 : ℝ) * 1 := by linarith [Real.pi_pos]
    let Ψ := exoticParBasis 1 1 1 le_rfl (by simpa using hst)
    Set.InjOn (hillPrepotentialProj Ψ) (Ioo (-(Real.pi / 2)) (Real.pi / 2)) ∧
    Set.InjOn (hillPrepotentialProj Ψ) (Ioo (Real.pi / 3) (4 * Real.pi / 3)) ∧
    Set.InjOn (hillPrepotentialProj Ψ) (Ioo (7 * Real.pi / 6) (11 * Real.pi / 6)) := by
  intro hst Ψ
  refine ⟨injOn_hillPrepotentialProj_of_ne_zero Ψ fun φ hφ ↦ exoticPar_ne_zero hst
      (cos_half_pos φ (by linarith [Real.pi_pos, hφ.1]) (by linarith [Real.pi_pos, hφ.2])).ne',
    injOn_hillPrepotentialProj_split_zero Ψ
      ((exoticParBasis_ψ₁_eq_zero_iff 1 1 1 le_rfl _ Real.pi).mpr (by simp))
      (fun φ hφ ↦ exoticPar_ne_zero hst (cos_half_pos φ (by linarith [Real.pi_pos, hφ.1]) hφ.2).ne')
      (fun φ hφ ↦ exoticPar_ne_zero hst (cos_half_neg φ hφ.1 (by linarith [Real.pi_pos, hφ.2])).ne)
      (fun φ hφ ↦ by
        have hc := cos_half_pos φ (by linarith [Real.pi_pos, hφ.1]) hφ.2
        rw [exoticPar_real_eq hst hc.ne', Real.tan_eq_sin_div_cos]
        exact add_pos (div_pos (sin_half_pos φ (by linarith [Real.pi_pos, hφ.1])
          (by linarith [Real.pi_pos, hφ.2])) hc)
          (mul_pos (div_pos (by norm_num : (0 : ℝ) < (1 : ℝ) * 1) Real.two_pi_pos)
            (by linarith [Real.pi_pos, hφ.1])))
      (fun φ hφ ↦ by
        have hc := cos_half_neg φ hφ.1 (by linarith [Real.pi_pos, hφ.2])
        have hcos_gt : -(1 / 2 : ℝ) < Real.cos (φ / 2) := by
          have hanti := Real.strictAntiOn_cos (⟨by linarith [hφ.1, Real.pi_pos],
            by linarith [hφ.2, Real.pi_pos]⟩ : φ / 2 ∈ Icc 0 Real.pi)
            (⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ :
              (2 * Real.pi / 3) ∈ Icc 0 Real.pi) (by linarith [hφ.2])
          rwa [show Real.cos (2 * Real.pi / 3) = -(1 / 2) by
            rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
              Real.cos_pi_div_three]] at hanti
        have hs_pos := sin_half_pos φ (by linarith [Real.pi_pos, hφ.1])
          (by linarith [hφ.2, Real.pi_pos])
        have hsin_gt : 3 / 4 < Real.sin (φ / 2) := by nlinarith [Real.cos_sq_add_sin_sq (φ / 2)]
        have htan_lt : Real.tan (φ / 2) < -(3 / 2) := by
          rw [Real.tan_eq_sin_div_cos, div_lt_iff_of_neg hc]; nlinarith
        have hphi_lt : (1 : ℝ) * 1 / (2 * Real.pi) * φ < 2 / 3 := by
          rw [mul_one, one_div, inv_mul_lt_iff₀ Real.two_pi_pos]; linarith [hφ.2]
        rw [exoticPar_real_eq hst hc.ne]; linarith),
    injOn_hillPrepotentialProj_of_ne_zero Ψ fun φ hφ ↦ exoticPar_ne_zero hst
      (cos_half_neg φ (by linarith [Real.pi_pos, hφ.1]) (by linarith [Real.pi_pos, hφ.2])).ne⟩

/-- Explicit 3-chart good projective atlas on $S^1$ for `exoticParBasis 1 1 1` where the 2-chart
atlas fails injectivity (`main.tex:4082`). -/
@[instance_reducible] noncomputable def exoticParThreeChartedSpace :
    ChartedSpace (OnePoint ℝ) (AddCircle (2 * Real.pi)) := by
  classical
  let Ψ := exoticParBasis 1 1 1 le_rfl (by simp; linarith [Real.pi_pos])
  have hinj := injOn_exoticPar111_charts
  have hsub1 : Ioo (-(Real.pi / 2)) (Real.pi / 2) ⊆ Ioo (-Real.pi) (-Real.pi + 2 * Real.pi) :=
    fun _ h ↦ ⟨by linarith [h.1, Real.pi_pos], by linarith [h.2, Real.pi_pos]⟩
  have hsub2 : Ioo (Real.pi / 3) (4 * Real.pi / 3) ⊆ Ioo 0 (0 + 2 * Real.pi) :=
    fun _ h ↦ ⟨by linarith [h.1, Real.pi_pos], by linarith [h.2, Real.pi_pos]⟩
  have hsub3 : Ioo (7 * Real.pi / 6) (11 * Real.pi / 6) ⊆ Ioo 0 (0 + 2 * Real.pi) :=
    fun _ h ↦ ⟨by linarith [h.1, Real.pi_pos], by linarith [h.2, Real.pi_pos]⟩
  let c1 := circleProjChart Ψ (-Real.pi) _ isOpen_Ioo hsub1 hinj.1
  let c2 := circleProjChart Ψ 0 _ isOpen_Ioo hsub2 hinj.2.1
  let c3 := circleProjChart Ψ 0 _ isOpen_Ioo hsub3 hinj.2.2
  exact { atlas := {c1, c2, c3}, chart_mem_atlas := fun x ↦ by dsimp only; split_ifs <;> simp
          chartAt := fun x ↦ let t : ℝ := AddCircle.equivIco (2 * Real.pi) (-(Real.pi / 3)) x
            if t < Real.pi / 2 then c1 else if t < 4 * Real.pi / 3 then c2 else c3
          mem_chart_source := fun x ↦ by
            let t : ℝ := AddCircle.equivIco (2 * Real.pi) (-(Real.pi / 3)) x
            have ht := (AddCircle.equivIco (2 * Real.pi) (-(Real.pi / 3)) x).2
            have hxt : (t : AddCircle (2 * Real.pi)) = x := AddCircle.coe_equivIco
            dsimp only; split_ifs with h1 h2
            · rw [circleProjChart_source Ψ (-Real.pi) isOpen_Ioo hsub1 hinj.1]
              exact ⟨t, ⟨by linarith [ht.1, Real.pi_pos], h1⟩, hxt⟩
            · rw [circleProjChart_source Ψ 0 isOpen_Ioo hsub2 hinj.2.1]
              exact ⟨t, ⟨by linarith [h1, Real.pi_pos], h2⟩, hxt⟩
            · rw [circleProjChart_source Ψ 0 isOpen_Ioo hsub3 hinj.2.2]
              exact ⟨t, ⟨by linarith [h2, Real.pi_pos], by linarith [ht.2, Real.pi_pos]⟩, hxt⟩ }

theorem hasGroupoid_exoticParThreeChartedSpace :
    let _ : ChartedSpace (OnePoint ℝ) (AddCircle (2 * Real.pi)) := exoticParThreeChartedSpace
    HasGroupoid (AddCircle (2 * Real.pi)) (TauCeti.smulGroupoid PSL(2, ℝ) (OnePoint ℝ)) := by
  let _ : ChartedSpace (OnePoint ℝ) (AddCircle (2 * Real.pi)) := exoticParThreeChartedSpace
  rw [TauCeti.hasGroupoid_smulGroupoid_iff]
  rintro e (rfl | rfl | rfl) e' (rfl | rfl | rfl) w hw <;>
    exact circleProjChart_transition _ (periodic_exoticParPotDeformed 1 1 1) _ _ _ _ _ _ w hw

/-! ### 2B. Equivalence $\mathrm{Proj}(S^1) \simeq \mathfrak{vir}^*$ and $\mathrm{Diff}^+(S^1)$
Equivariance (§5.2) -/

/-- Smooth $2\pi$-periodic Hill potentials $\mathfrak{vir}^* = C^\infty(S^1)$ (`main.tex:4125`). -/
abbrev VirDual : Type :=
  { L : ℝ → ℝ // ContDiff ℝ ∞ L ∧ Function.Periodic L (2 * Real.pi) }

/-- Developing map of an oriented projective $(\mathbb{R}P^1, \mathrm{PSL}(2,\mathbb{R}))$-structure
on $S^1 = \mathbb{R} / 2\pi \mathbb{Z}$ (`main.tex:4022–4029, 4115–4125`). -/
def IsProjStructureMap (F : ℝ → OnePoint ℝ) : Prop :=
  (∀ φ : ℝ, ∃ (S : SL(2, ℝ)) (f : ℝ → ℝ), ContDiffAt ℝ ∞ f φ ∧ 0 < deriv f φ ∧
    ∀ᶠ x in 𝓝 φ, (S : PSL(2, ℝ)) • F x = (f x : OnePoint ℝ)) ∧
  ∃ M : PSL(2, ℝ), ∀ φ : ℝ, F (φ + 2 * Real.pi) = M • F φ

theorem isProjStructureMap_def : IsProjStructureMap = fun F ↦
    (∀ φ : ℝ, ∃ (S : SL(2, ℝ)) (f : ℝ → ℝ), ContDiffAt ℝ ∞ f φ ∧ 0 < deriv f φ ∧
      ∀ᶠ x in 𝓝 φ, (S : PSL(2, ℝ)) • F x = (f x : OnePoint ℝ)) ∧
    ∃ M : PSL(2, ℝ), ∀ φ : ℝ, F (φ + 2 * Real.pi) = M • F φ := by rfl

private lemma sl_smul_coe_eq_moebius {A : SL(2, ℝ)} {x y : ℝ}
    (h : (A : PSL(2, ℝ)) • (x : OnePoint ℝ) = (y : OnePoint ℝ)) :
    A 1 0 * x + A 1 1 ≠ 0 ∧ y = (A 0 0 * x + A 0 1) / (A 1 0 * x + A 1 1) := by
  rw [pslMk_smul_onePoint] at h
  change (mapGL ℝ A : GL (Fin 2) ℝ) • (x : OnePoint ℝ) = (y : OnePoint ℝ) at h
  rw [OnePoint.smul_some_eq_ite] at h; split_ifs at h with hden
  exacts [absurd h.symm (OnePoint.coe_ne_infty y), ⟨hden, (OnePoint.coe_injective h).symm⟩]

private lemma psl_eq_one_of_three_fixed {g : PSL(2, ℝ)} {t₁ t₂ t₃ : ℝ}
    (h12 : t₁ ≠ t₂) (h23 : t₂ ≠ t₃) (h13 : t₁ ≠ t₃) (hf1 : g • (t₁ : OnePoint ℝ) = t₁)
    (hf2 : g • (t₂ : OnePoint ℝ) = t₂) (hf3 : g • (t₃ : OnePoint ℝ) = t₃) : g = 1 := by
  obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective g
  have eq_of : ∀ {t : ℝ}, (A : PSL(2, ℝ)) • (t : OnePoint ℝ) = t →
      A 1 0 * t ^ 2 + (A 1 1 - A 0 0) * t - A 0 1 = 0 := fun ht ↦ by
    obtain ⟨hd, hy⟩ := sl_smul_coe_eq_moebius ht; linarith [(eq_div_iff hd).mp hy]
  have e1 := eq_of hf1; have e2 := eq_of hf2; have e3 := eq_of hf3
  have d12 := (mul_eq_zero.mp (by linear_combination e1 - e2 :
    (t₁ - t₂) * (A 1 0 * (t₁ + t₂) + (A 1 1 - A 0 0)) = 0)).resolve_left (sub_ne_zero.mpr h12)
  have d23 := (mul_eq_zero.mp (by linear_combination e2 - e3 :
    (t₂ - t₃) * (A 1 0 * (t₂ + t₃) + (A 1 1 - A 0 0)) = 0)).resolve_left (sub_ne_zero.mpr h23)
  have hc : A 1 0 = 0 := (mul_eq_zero.mp (by linear_combination d12 - d23 :
    A 1 0 * (t₁ - t₃) = 0)).resolve_right (sub_ne_zero.mpr h13)
  have hd : A 1 1 = A 0 0 := by linear_combination d12 - (t₁ + t₂) * hc
  have hb : A 0 1 = 0 := by linear_combination -e1 + t₁ ^ 2 * hc + t₁ * hd
  have hdet : A 0 0 ^ 2 = 1 := by
    have h := A.prop; rw [Matrix.det_fin_two, hc, hb, hd] at h; linarith
  rcases sq_eq_one_iff.mp hdet with ha | ha <;>
    [rw [show A = 1 from by ext i j; fin_cases i <;> fin_cases j <;> simp [ha, hb, hc, hd]];
     rw [show A = -1 from by ext i j; fin_cases i <;> fin_cases j <;> simp [ha, hb, hc, hd]]] <;>
    simp

private lemma chart_schwarzian_eq {F : ℝ → OnePoint ℝ} {φ₀ : ℝ} {S₁ S₂ : SL(2, ℝ)}
    {f₁ f₂ : ℝ → ℝ} (hf₁ : ContDiffAt ℝ 3 f₁ φ₀)
    (he₁ : ∀ᶠ x in 𝓝 φ₀, (S₁ : PSL(2, ℝ)) • F x = (f₁ x : OnePoint ℝ))
    (he₂ : ∀ᶠ x in 𝓝 φ₀, (S₂ : PSL(2, ℝ)) • F x = (f₂ x : OnePoint ℝ)) :
    Dynamics.schwarzian f₁ φ₀ = Dynamics.schwarzian f₂ φ₀ := by
  let A : SL(2, ℝ) := S₂ * S₁⁻¹
  have hev : ∀ᶠ x in 𝓝 φ₀, (A : PSL(2, ℝ)) • (f₁ x : OnePoint ℝ) = (f₂ x : OnePoint ℝ) := by
    filter_upwards [he₁, he₂] with x hx₁ hx₂
    rw [show (A : PSL(2, ℝ)) = (S₂ : PSL(2, ℝ)) * (S₁ : PSL(2, ℝ))⁻¹ by
      simp [A, QuotientGroup.mk_mul, QuotientGroup.mk_inv], mul_smul, ← hx₁, inv_smul_smul, hx₂]
  have hdet : A 0 0 * A 1 1 - A 0 1 * A 1 0 ≠ 0 := by
    have h := A.prop; rw [Matrix.det_fin_two] at h; rw [h]; exact one_ne_zero
  rw [Dynamics.schwarzian_congr_nhds (hev.mono fun _ hx ↦ (sl_smul_coe_eq_moebius hx).2)]
  exact (Dynamics.schwarzian_moebius_comp hdet hf₁
    (sl_smul_coe_eq_moebius hev.self_of_nhds).1).symm

private lemma hillPrepotentialReal_chart {L : ℝ → ℝ} (Ψ : ODE.HillBasis L) {φ : ℝ}
    (hψ₁ : Ψ.ψ₁ φ ≠ 0) :
    ContDiffAt ℝ ∞ (hillPrepotentialReal Ψ) φ ∧ 0 < deriv (hillPrepotentialReal Ψ) φ ∧
      ∀ᶠ x in 𝓝 φ, hillPrepotentialProj Ψ x = (hillPrepotentialReal Ψ x : OnePoint ℝ) := by
  have hU : IsOpen {x : ℝ | Ψ.ψ₁ x ≠ 0} := Ψ.contDiff_ψ₁.continuous.isOpen_preimage _ isOpen_ne
  refine ⟨?_,
    by rw [deriv_hillPrepotentialReal Ψ hψ₁]; exact one_div_pos.mpr (sq_pos_of_ne_zero hψ₁),
    Filter.eventually_of_mem (hU.mem_nhds hψ₁) fun _ hx ↦ hillPrepotentialProj_coe_apply Ψ hx⟩
  rw [show hillPrepotentialReal Ψ = fun x ↦ Ψ.ψ₂ x / Ψ.ψ₁ x from
    funext (hillPrepotentialReal_def Ψ)]
  exact (Ψ.contDiff_ψ₂.contDiffOn.div Ψ.contDiff_ψ₁.contDiffOn
    fun _ hx ↦ hx).contDiffAt (hU.mem_nhds hψ₁)

/-- Every Hill basis induces a projective structure map $F_\Psi : \mathbb{R} \to \mathbb{R}P^1$
(`main.tex:4092–4107`). -/
theorem isProjStructureMap_hillPrepotentialProj {L : ℝ → ℝ} (Ψ : ODE.HillBasis L)
    (hper : Function.Periodic L (2 * Real.pi)) : IsProjStructureMap (hillPrepotentialProj Ψ) := by
  refine ⟨fun φ ↦ ?_, ((swapConj (Ψ.monodromyMatrix (2 * Real.pi)) : SL(2, ℝ)) : PSL(2, ℝ)),
    fun φ ↦ (hillPrepotentialProj_add_period Ψ hper φ).trans (pslMk_smul_onePoint _ _).symm⟩
  by_cases hψ₁ : Ψ.ψ₁ φ = 0
  · let S : SL(2, ℝ) := ⟨!![0, 1; -1, 0], by norm_num [Matrix.det_fin_two]⟩
    have hψ₁' : (S • Ψ).ψ₁ φ ≠ 0 := by
      rw [ODE.smul_ψ₁]; simpa [S] using (Ψ.not_both_zero φ).resolve_left (not_not.mpr hψ₁)
    obtain ⟨hcd, hd, hev⟩ := hillPrepotentialReal_chart (S • Ψ) hψ₁'
    exact ⟨swapConj S, hillPrepotentialReal (S • Ψ), hcd, hd,
      hev.mono fun x hx ↦ by rw [pslMk_smul_onePoint, ← hillPrepotentialProj_smul, hx]⟩
  · obtain ⟨hcd, hd, hev⟩ := hillPrepotentialReal_chart Ψ hψ₁
    exact ⟨1, hillPrepotentialReal Ψ, hcd, hd,
      by simpa only [QuotientGroup.mk_one, one_smul] using hev⟩

/-- Projective Schwarzian derivative $\frac{1}{2}\mathrm{Sch}(F)$ of a projective structure map on
$S^1$ (`main.tex:4115–4125`). -/
noncomputable def projectiveSchwarzian (F : ℝ → OnePoint ℝ) (φ : ℝ) : ℝ := by
  classical
  exact if h : ∃ (S : SL(2, ℝ)) (f : ℝ → ℝ), ContDiffAt ℝ ∞ f φ ∧ 0 < deriv f φ ∧
      ∀ᶠ x in 𝓝 φ, (S : PSL(2, ℝ)) • F x = (f x : OnePoint ℝ) then
    (1 / 2 : ℝ) * Dynamics.schwarzian h.choose_spec.choose φ else 0

private lemma projectiveSchwarzian_eq_of_chart {F : ℝ → OnePoint ℝ} {φ : ℝ} {S : SL(2, ℝ)}
    {f : ℝ → ℝ} (hf : ContDiffAt ℝ ∞ f φ) (hd : 0 < deriv f φ)
    (he : ∀ᶠ x in 𝓝 φ, (S : PSL(2, ℝ)) • F x = (f x : OnePoint ℝ)) :
    projectiveSchwarzian F φ = (1 / 2 : ℝ) * Dynamics.schwarzian f φ := by
  classical
  have hex : ∃ (S : SL(2, ℝ)) (f : ℝ → ℝ), ContDiffAt ℝ ∞ f φ ∧ 0 < deriv f φ ∧
      ∀ᶠ x in 𝓝 φ, (S : PSL(2, ℝ)) • F x = (f x : OnePoint ℝ) := ⟨S, f, hf, hd, he⟩
  dsimp only [projectiveSchwarzian]; rw [dite_eq_left hex]
  exact congrArg ((1 / 2 : ℝ) * ·) (chart_schwarzian_eq
    (hex.choose_spec.choose_spec.1.of_le (by simp)) hex.choose_spec.choose_spec.2.2 he)

private lemma contDiffOn_deriv_succ {f : ℝ → ℝ} {U : Set ℝ} {m : ℕ}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ((m + 1 : ℕ) : ℕ∞ω) f U) :
    ContDiffOn ℝ (m : ℕ∞ω) (deriv f) U := by
  rw [Nat.cast_add, Nat.cast_one] at hf; exact ((contDiffOn_succ_iff_deriv_of_isOpen hU).mp hf).2.2

private lemma contDiffOn_schwarzian_of_pos {f : ℝ → ℝ} {U : Set ℝ} {n : ℕ}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ((n + 3 : ℕ) : ℕ∞ω) f U)
    (hd : ∀ x ∈ U, deriv f x ≠ 0) : ContDiffOn ℝ n (Dynamics.schwarzian f) U := by
  have hd1 := contDiffOn_deriv_succ hU hf
  have hd2 : ContDiffOn ℝ ((n + 1 : ℕ) : ℕ∞ω) (iteratedDeriv 2 f) U :=
    (show deriv (deriv f) = iteratedDeriv 2 f from funext fun _ ↦ by
      simp [iteratedDeriv_succ, iteratedDeriv_zero]) ▸ contDiffOn_deriv_succ hU hd1
  have hd3 : ContDiffOn ℝ n (iteratedDeriv 3 f) U :=
    (iteratedDeriv_succ (n := 2) (f := f)) ▸ contDiffOn_deriv_succ hU hd2
  rw [show Dynamics.schwarzian f = fun x ↦ iteratedDeriv 3 f x / deriv f x -
      (3 / 2 : ℝ) * (iteratedDeriv 2 f x / deriv f x) ^ 2 from funext (Dynamics.schwarzian_def f)]
  have h1n := hd1.of_le (WithTop.coe_le_coe.mpr (Nat.cast_le.mpr (Nat.le_add_right n 2)))
  have h2n := hd2.of_le (WithTop.coe_le_coe.mpr (Nat.cast_le.mpr (Nat.le_add_right n 1)))
  exact (hd3.div h1n hd).sub ((contDiffOn_const (c := (3 / 2 : ℝ))).mul ((h2n.div h1n hd).pow 2))

private lemma exists_projChart_interval {F : ℝ → OnePoint ℝ} (hF : IsProjStructureMap F) (n : ℕ)
    (φ₀ : ℝ) : ∃ δ > 0, ∃ (S : SL(2, ℝ)) (f : ℝ → ℝ),
      ContDiffOn ℝ ((n + 3 : ℕ) : ℕ∞ω) f (Ioo (φ₀ - δ) (φ₀ + δ)) ∧
      ∀ x ∈ Ioo (φ₀ - δ) (φ₀ + δ), 0 < deriv f x ∧ (S : PSL(2, ℝ)) • F x = (f x : OnePoint ℝ) ∧
        projectiveSchwarzian F x = (1 / 2 : ℝ) * Dynamics.schwarzian f x := by
  obtain ⟨S, f, hf_cd, hf_dpos, hf_ev⟩ := hF.1 φ₀
  obtain ⟨u₁, hu₁_nhds, hu₁_cd⟩ := hf_cd.contDiffOn (m := ((n + 3 : ℕ) : ℕ∞ω))
    (WithTop.coe_le_coe.mpr le_top) fun h ↦ absurd (WithTop.coe_injective h) (ENat.natCast_ne_top _)
  obtain ⟨U₁, hU₁_sub, hU₁_open, hU₁_mem⟩ := mem_nhds_iff.mp hu₁_nhds
  have hf_cdU₁ := hu₁_cd.mono hU₁_sub
  have hd_nhds : {x | 0 < deriv f x} ∈ 𝓝 φ₀ :=
    ((contDiffOn_deriv_succ hU₁_open hf_cdU₁).continuousOn.continuousAt
      (hU₁_open.mem_nhds hU₁_mem)).eventually (lt_mem_nhds hf_dpos)
  obtain ⟨U, hU_sub, hU_open, hU_mem⟩ := mem_nhds_iff.mp
    (Filter.inter_mem (hU₁_open.mem_nhds hU₁_mem) (Filter.inter_mem hd_nhds hf_ev))
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hU_open φ₀ hU_mem
  have hI_sub : Ioo (φ₀ - δ) (φ₀ + δ) ⊆ U := (Real.ball_eq_Ioo φ₀ δ) ▸ hball
  refine ⟨δ, hδ, S, f, hf_cdU₁.mono fun _ hx ↦ (hU_sub (hI_sub hx)).1, fun x hx ↦ ?_⟩
  have hxU := hU_sub (hI_sub hx); refine ⟨hxU.2.1, hxU.2.2, ?_⟩
  obtain ⟨_, fx, hfx_cd, hfx_d, hfx_ev⟩ := hF.1 x
  rw [projectiveSchwarzian_eq_of_chart hfx_cd hfx_d hfx_ev,
    chart_schwarzian_eq (hfx_cd.of_le (by simp)) hfx_ev
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun _ hy ↦ (hU_sub (hI_sub hy)).2.2)]

theorem contDiff_projectiveSchwarzian {F : ℝ → OnePoint ℝ} (hF : IsProjStructureMap F) :
    ContDiff ℝ ∞ (projectiveSchwarzian F) := by
  rw [contDiff_infty]; intro n; rw [contDiff_iff_contDiffAt]; intro φ₀
  obtain ⟨δ, hδ, _, f, hf_cd, hprop⟩ := exists_projChart_interval hF n φ₀
  have hsch := (contDiffOn_const (c := (1 / 2 : ℝ))).mul
    (contDiffOn_schwarzian_of_pos isOpen_Ioo hf_cd fun x hx ↦ (hprop x hx).1.ne')
  have hmem : Ioo (φ₀ - δ) (φ₀ + δ) ∈ 𝓝 φ₀ := isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩
  exact (hsch.contDiffAt hmem).congr_of_eventuallyEq
    (Filter.eventually_of_mem hmem fun _ hx ↦ (hprop _ hx).2.2)

theorem periodic_projectiveSchwarzian {F : ℝ → OnePoint ℝ} (hF : IsProjStructureMap F) :
    Function.Periodic (projectiveSchwarzian F) (2 * Real.pi) := by
  intro φ; obtain ⟨M, hM⟩ := hF.2; obtain ⟨SM, rfl⟩ := QuotientGroup.mk_surjective M
  obtain ⟨S, f, hf_cd, hf_d, hf_ev⟩ := hF.1 (φ + 2 * Real.pi)
  let g : ℝ → ℝ := fun x ↦ f (x + 2 * Real.pi)
  have hg_d : 0 < deriv g φ := by
    have hd := (hf_cd.differentiableAt (by simp)).hasDerivAt.comp φ
      ((hasDerivAt_id φ).add_const (2 * Real.pi))
    change HasDerivAt g (deriv f (φ + 2 * Real.pi) * 1) φ at hd
    rw [hd.deriv, mul_one]; exact hf_d
  have hg_ev : ∀ᶠ x in 𝓝 φ, ((S * SM : SL(2, ℝ)) : PSL(2, ℝ)) • F x = (g x : OnePoint ℝ) := by
    filter_upwards [(continuous_id.add continuous_const).continuousAt.eventually hf_ev] with x hx
    rw [QuotientGroup.mk_mul, mul_smul, ← hM x]; exact hx
  rw [projectiveSchwarzian_eq_of_chart hf_cd hf_d hf_ev, projectiveSchwarzian_eq_of_chart
    (hf_cd.comp φ (contDiffAt_id.add contDiffAt_const) : ContDiffAt ℝ ∞ g φ) hg_d hg_ev]
  have hcomp := Dynamics.schwarzian_comp (f := f) (g := fun x ↦ x + 2 * Real.pi) (x := φ)
    (contDiffAt_id.add contDiffAt_const) (hf_cd.of_le (WithTop.coe_le_coe.mpr le_top)) hf_d.ne'
  have htr : Dynamics.schwarzian (fun x : ℝ ↦ x + 2 * Real.pi) φ = 0 := by
    rw [show (fun x : ℝ ↦ x + 2 * Real.pi) =
        ⇑(Dynamics.CircleDiffLift.translation (2 * Real.pi) (2 * Real.pi)) from
      funext fun _ ↦ (Dynamics.CircleDiffLift.translation_apply _ _ _).symm]
    exact Dynamics.CircleDiffLift.schwarzian_translation _ _ φ
  have hdt : deriv (fun x : ℝ ↦ x + 2 * Real.pi) φ = 1 := by simp
  simp only [Function.comp_def] at hcomp ⊢; rw [htr, hdt] at hcomp; linarith

theorem projectiveSchwarzian_smul (M : PSL(2, ℝ)) (F : ℝ → OnePoint ℝ) (φ : ℝ) :
    projectiveSchwarzian (fun x ↦ M • F x) φ = projectiveSchwarzian F φ := by
  classical
  obtain ⟨SM, rfl⟩ := QuotientGroup.mk_surjective M
  by_cases h : ∃ (S : SL(2, ℝ)) (f : ℝ → ℝ), ContDiffAt ℝ ∞ f φ ∧ 0 < deriv f φ ∧
      ∀ᶠ x in 𝓝 φ, (S : PSL(2, ℝ)) • F x = (f x : OnePoint ℝ)
  · obtain ⟨S, f, hf_cd, hf_d, hf_ev⟩ := h
    rw [projectiveSchwarzian_eq_of_chart hf_cd hf_d (hf_ev.mono fun x hx ↦ by
        rwa [QuotientGroup.mk_mul, QuotientGroup.mk_inv, mul_smul, inv_smul_smul] :
        ∀ᶠ x in 𝓝 φ, ((S * SM⁻¹ : SL(2, ℝ)) : PSL(2, ℝ)) • ((SM : PSL(2, ℝ)) • F x) = _),
      projectiveSchwarzian_eq_of_chart hf_cd hf_d hf_ev]
  · have h' : ¬ ∃ (S : SL(2, ℝ)) (f : ℝ → ℝ), ContDiffAt ℝ ∞ f φ ∧ 0 < deriv f φ ∧
        ∀ᶠ x in 𝓝 φ, (S : PSL(2, ℝ)) • ((SM : PSL(2, ℝ)) • F x) = (f x : OnePoint ℝ) := by
      rintro ⟨S, f, hf_cd, hf_d, hf_ev⟩; refine h ⟨S * SM, f, hf_cd, hf_d, ?_⟩
      filter_upwards [hf_ev] with x hx; rwa [QuotientGroup.mk_mul, mul_smul]
    dsimp only [projectiveSchwarzian]; rw [dite_eq_right h', dite_eq_right h]

private lemma projectiveSchwarzian_hillPrepotentialProj_aux {L : ℝ → ℝ} (Ψ : ODE.HillBasis L)
    {φ : ℝ} (hψ₁ : Ψ.ψ₁ φ ≠ 0) : projectiveSchwarzian (hillPrepotentialProj Ψ) φ = L φ := by
  obtain ⟨hcd, hd, hev⟩ := hillPrepotentialReal_chart Ψ hψ₁
  rw [projectiveSchwarzian_eq_of_chart hcd hd (hev.mono fun _ hx ↦ by
    rwa [QuotientGroup.mk_one, one_smul] :
    ∀ᶠ x in 𝓝 φ, ((1 : SL(2, ℝ)) : PSL(2, ℝ)) • hillPrepotentialProj Ψ x = _)]
  exact schwarzian_hillPrepotentialReal Ψ hψ₁

theorem projectiveSchwarzian_hillPrepotentialProj {L : ℝ → ℝ} (Ψ : ODE.HillBasis L) (φ : ℝ) :
    projectiveSchwarzian (hillPrepotentialProj Ψ) φ = L φ := by
  by_cases hψ₁ : Ψ.ψ₁ φ = 0
  · let S : SL(2, ℝ) := ⟨!![0, 1; -1, 0], by norm_num [Matrix.det_fin_two]⟩
    have hψ₁' : (S • Ψ).ψ₁ φ ≠ 0 := by
      rw [ODE.smul_ψ₁]; simpa [S] using (Ψ.not_both_zero φ).resolve_left (not_not.mpr hψ₁)
    have hsmul : hillPrepotentialProj (S • Ψ) =
        fun x ↦ ((swapConj S : SL(2, ℝ)) : PSL(2, ℝ)) • hillPrepotentialProj Ψ x :=
      funext fun x ↦ by rw [hillPrepotentialProj_smul, pslMk_smul_onePoint]
    rw [← projectiveSchwarzian_smul ((swapConj S : SL(2, ℝ)) : PSL(2, ℝ)), ← hsmul]
    exact projectiveSchwarzian_hillPrepotentialProj_aux (S • Ψ) hψ₁'
  · exact projectiveSchwarzian_hillPrepotentialProj_aux Ψ hψ₁

private lemma hill_wronsk_const {L u ψ : ℝ → ℝ} {φ₀ δ x : ℝ}
    (hx : x ∈ Ioo (φ₀ - δ) (φ₀ + δ))
    (hu : ∀ t ∈ Ioo (φ₀ - δ) (φ₀ + δ), HasDerivAt u (deriv u t) t)
    (hdu : ∀ t ∈ Ioo (φ₀ - δ) (φ₀ + δ), HasDerivAt (deriv u) (-L t * u t) t)
    (hcd : ContDiff ℝ ∞ ψ) (hode : ∀ t, iteratedDeriv 2 ψ t + L t * ψ t = 0) (hδ : 0 < δ) :
    u x * deriv ψ x - deriv u x * ψ x = u φ₀ * deriv ψ φ₀ - deriv u φ₀ * ψ φ₀ := by
  have hd : ∀ t ∈ Ioo (φ₀ - δ) (φ₀ + δ),
      HasDerivAt (fun y ↦ u y * deriv ψ y - deriv u y * ψ y) 0 t := fun t ht ↦
    (((hu t ht).fun_mul ((hasDerivAt_deriv_infty hcd t).congr_deriv
      (show iteratedDeriv 2 ψ t = -L t * ψ t by linarith [hode t]))).fun_sub
      ((hdu t ht).fun_mul (hasDerivAt_infty hcd t))).congr_deriv (by ring)
  exact (convex_Ioo _ _).is_const_of_fderivWithin_eq_zero
    (fun t ht ↦ (hd t ht).differentiableAt.differentiableWithinAt) (fun t ht ↦ by
      rw [(hd t ht).hasFDerivAt.hasFDerivWithinAt.fderivWithin (isOpen_Ioo.uniqueDiffWithinAt ht)]
      ext; simp) hx ⟨by linarith, by linarith⟩

private lemma local_eq_psl_smul_hillPrepotentialProj {F : ℝ → OnePoint ℝ}
    (hF : IsProjStructureMap F) (φ₀ : ℝ) :
    let L := projectiveSchwarzian F
    let Ψ := ODE.canonicalHillBasis L (contDiff_projectiveSchwarzian hF)
    ∃ δ > 0, ∃ g : PSL(2, ℝ), ∀ x ∈ Ioo (φ₀ - δ) (φ₀ + δ), F x = g • hillPrepotentialProj Ψ x := by
  intro L Ψ; obtain ⟨δ, hδ, S, f, hf_cd, hprop⟩ := exists_projChart_interval hF 1 φ₀
  let I := Ioo (φ₀ - δ) (φ₀ + δ); have hf1_cd := contDiffOn_deriv_succ isOpen_Ioo hf_cd
  have heq2 : iteratedDeriv 2 f = deriv (deriv f) :=
    funext fun _ ↦ by simp [iteratedDeriv_succ, iteratedDeriv_zero]
  have hf2_cd : ContDiffOn ℝ ((2 : ℕ) : ℕ∞ω) (iteratedDeriv 2 f) I :=
    heq2 ▸ contDiffOn_deriv_succ isOpen_Ioo hf1_cd
  have hda : ∀ {m : ℕ} {g : ℝ → ℝ}, ContDiffOn ℝ ((m + 1 : ℕ) : ℕ∞ω) g I →
      ∀ x ∈ I, HasDerivAt g (deriv g x) x := fun hg x hx ↦
    ((hg.differentiableOn (by simp) x hx).differentiableAt (isOpen_Ioo.mem_nhds hx)).hasDerivAt
  have hf_at := hda hf_cd; have hf1_at := fun x hx ↦ heq2 ▸ hda hf1_cd x hx
  have hf2_at := fun x hx ↦ congrFun (iteratedDeriv_succ (n := 2) (f := f)) x ▸ hda hf2_cd x hx
  let s : ℝ → ℝ := fun x ↦ √(deriv f x)
  let u₁ : ℝ → ℝ := fun x ↦ (s x)⁻¹; let u₂ : ℝ → ℝ := fun x ↦ f x * (s x)⁻¹
  have hs_pos : ∀ x ∈ I, 0 < s x := fun x hx ↦ Real.sqrt_pos.mpr (hprop x hx).1
  have hu₁_deriv : ∀ x ∈ I, HasDerivAt u₁ (-(1 / 2) * (iteratedDeriv 2 f x / deriv f x) * u₁ x) x :=
    fun x hx ↦ (((hf1_at x hx).sqrt (hprop x hx).1.ne').inv (hs_pos x hx).ne').congr_deriv <| by
      have hsq : s x ^ 2 = deriv f x := Real.sq_sqrt (hprop x hx).1.le
      dsimp [u₁, s] at hsq ⊢; rw [hsq]; field_simp [(hs_pos x hx).ne', (hprop x hx).1.ne']
  have hu₁_d2 : ∀ x ∈ I, HasDerivAt (deriv u₁) (-L x * u₁ x) x := fun x hx ↦
    ((((hf2_at x hx).fun_div (hf1_at x hx) (hprop x hx).1.ne').const_mul
      (-(1 / 2 : ℝ))).fun_mul (hu₁_deriv x hx)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun y hy ↦ (hu₁_deriv y hy).deriv)
      |>.congr_deriv (by
        dsimp only [L]; rw [(hprop x hx).2.2, Dynamics.schwarzian_def]
        field_simp [(hprop x hx).1.ne']; ring)
  have hu₂_deriv : ∀ x ∈ I, HasDerivAt u₂ (s x + f x * deriv u₁ x) x := fun x hx ↦ by
    rw [(hu₁_deriv x hx).deriv]; refine ((hf_at x hx).fun_mul (hu₁_deriv x hx)).congr_deriv ?_
    have hsq : s x ^ 2 = deriv f x := Real.sq_sqrt (hprop x hx).1.le
    dsimp [u₁, s] at hsq ⊢; field_simp [(hs_pos x hx).ne', (hprop x hx).1.ne']; rw [hsq]; ring
  have hu₂_d2 : ∀ x ∈ I, HasDerivAt (deriv u₂) (-L x * u₂ x) x := fun x hx ↦
    ((((hf1_at x hx).sqrt (hprop x hx).1.ne').fun_add
      ((hf_at x hx).fun_mul (hu₁_d2 x hx))).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun y hy ↦ (hu₂_deriv y hy).deriv))
      |>.congr_deriv (by
        rw [(hu₁_deriv x hx).deriv]; dsimp [u₁, u₂, s]
        field_simp [(hs_pos x hx).ne', (hprop x hx).1.ne']; ring)
  let U : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun x ↦ !![u₁ x, deriv u₁ x; u₂ x, deriv u₂ x]
  let W_inv : ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
    fun t ↦ !![deriv Ψ.ψ₂ t, -deriv Ψ.ψ₁ t; -Ψ.ψ₂ t, Ψ.ψ₁ t]
  have hW_eq : ∀ t, W_inv t = ((ODE.wronskianMatrix Ψ t)⁻¹ : SL(2, ℝ)) := fun t ↦ by
    simp only [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [W_inv, ODE.wronskianMatrix_zero_zero, ODE.wronskianMatrix_zero_one,
        ODE.wronskianMatrix_one_zero, ODE.wronskianMatrix_one_one]
  have hconst : ∀ x ∈ I, U x * W_inv x = U φ₀ * W_inv φ₀ := fun x hx ↦ by
    have w12 := hill_wronsk_const hx (fun t ht ↦ (hu₁_deriv t ht).differentiableAt.hasDerivAt)
      hu₁_d2 Ψ.contDiff_ψ₂ Ψ.hill_ψ₂ hδ
    have w11 := hill_wronsk_const hx (fun t ht ↦ (hu₁_deriv t ht).differentiableAt.hasDerivAt)
      hu₁_d2 Ψ.contDiff_ψ₁ Ψ.hill_ψ₁ hδ
    have w22 := hill_wronsk_const hx (fun t ht ↦ (hu₂_deriv t ht).differentiableAt.hasDerivAt)
      hu₂_d2 Ψ.contDiff_ψ₂ Ψ.hill_ψ₂ hδ
    have w21 := hill_wronsk_const hx (fun t ht ↦ (hu₂_deriv t ht).differentiableAt.hasDerivAt)
      hu₂_d2 Ψ.contDiff_ψ₁ Ψ.hill_ψ₁ hδ
    ext i j; simp only [Matrix.mul_apply, Fin.sum_univ_two, U, W_inv, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    fin_cases i <;> fin_cases j <;> simp <;> linarith [w12, w11, w22, w21]
  have hU_det : (U φ₀).det = 1 := by
    have hφ₀ : φ₀ ∈ I := ⟨by linarith, by linarith⟩
    rw [Matrix.det_fin_two]; simp only [U, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, (hu₂_deriv φ₀ hφ₀).deriv]
    dsimp [u₁, u₂]; field_simp [(hs_pos φ₀ hφ₀).ne']; ring
  let A₀ : SL(2, ℝ) := ⟨U φ₀ * W_inv φ₀, by
    rw [Matrix.det_mul, hU_det, one_mul, hW_eq]; exact (ODE.wronskianMatrix Ψ φ₀)⁻¹.prop⟩
  refine ⟨δ, hδ, ((S⁻¹ * swapConj A₀ : SL(2, ℝ)) : PSL(2, ℝ)), fun x hx ↦ ?_⟩
  have hUx : U x = (A₀ : Matrix (Fin 2) (Fin 2) ℝ) *
      (ODE.wronskianMatrix Ψ x : Matrix (Fin 2) (Fin 2) ℝ) := by
    have hWI : W_inv x * (ODE.wronskianMatrix Ψ x : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
      rw [hW_eq, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel]
      exact Matrix.SpecialLinearGroup.coe_one
    rw [← Matrix.mul_one (U x), ← hWI, ← Matrix.mul_assoc, hconst x hx]
  have hψ₁_eq : (A₀ • Ψ).ψ₁ x = u₁ x := by
    simpa [U, ODE.smul_ψ₁, Matrix.mul_apply, Fin.sum_univ_two,
      ODE.wronskianMatrix_zero_zero, ODE.wronskianMatrix_one_zero] using
      congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) hUx.symm
  have hψ₂_eq : (A₀ • Ψ).ψ₂ x = u₂ x := by
    simpa [U, ODE.smul_ψ₂, Matrix.mul_apply, Fin.sum_univ_two,
      ODE.wronskianMatrix_zero_zero, ODE.wronskianMatrix_one_zero] using
      congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 0) hUx.symm
  have hproj : hillPrepotentialProj (A₀ • Ψ) x = (f x : OnePoint ℝ) := by
    rw [hillPrepotentialProj_coe_apply (A₀ • Ψ) (hψ₁_eq ▸ inv_ne_zero (hs_pos x hx).ne'),
      hillPrepotentialReal_def, hψ₁_eq, hψ₂_eq]
    congr 1; dsimp [u₁, u₂]; field_simp [(hs_pos x hx).ne']
  rw [hillPrepotentialProj_smul, ← pslMk_smul_onePoint] at hproj
  rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, mul_smul]
  exact eq_inv_smul_iff.mpr ((hprop x hx).2.1.trans hproj.symm)

private lemma psl_eq_one_of_four_fixed {g : PSL(2, ℝ)} {y : Fin 4 → OnePoint ℝ}
    (hinj : Function.Injective y) (hfix : ∀ i, g • y i = y i) : g = 1 := by
  have fin3 : ∀ i j k : Fin 4, i ≠ j → j ≠ k → i ≠ k →
      y i ≠ OnePoint.infty → y j ≠ OnePoint.infty → y k ≠ OnePoint.infty → g = 1 :=
    fun i j k hij hjk hik hi hj hk ↦ by
      obtain ⟨t₁, ht₁⟩ := OnePoint.ne_infty_iff_exists.mp hi
      obtain ⟨t₂, ht₂⟩ := OnePoint.ne_infty_iff_exists.mp hj
      obtain ⟨t₃, ht₃⟩ := OnePoint.ne_infty_iff_exists.mp hk
      exact psl_eq_one_of_three_fixed (fun h ↦ hij (hinj (ht₁ ▸ ht₂ ▸ congrArg _ h)))
        (fun h ↦ hjk (hinj (ht₂ ▸ ht₃ ▸ congrArg _ h)))
        (fun h ↦ hik (hinj (ht₁ ▸ ht₃ ▸ congrArg _ h)))
        (ht₁ ▸ hfix i) (ht₂ ▸ hfix j) (ht₃ ▸ hfix k)
  have ne_of : ∀ {a b : Fin 4}, a ≠ b → y b = OnePoint.infty → y a ≠ OnePoint.infty :=
    fun hab hb ha ↦ hab (hinj (ha.trans hb.symm))
  by_cases h0 : y 0 = OnePoint.infty
  · exact fin3 1 2 3 (by decide) (by decide) (by decide)
      (ne_of (by decide) h0) (ne_of (by decide) h0) (ne_of (by decide) h0)
  · by_cases h1 : y 1 = OnePoint.infty
    · exact fin3 0 2 3 (by decide) (by decide) (by decide) h0
        (ne_of (by decide) h1) (ne_of (by decide) h1)
    · by_cases h2 : y 2 = OnePoint.infty
      · exact fin3 0 1 3 (by decide) (by decide) (by decide) h0 h1 (ne_of (by decide) h2)
      · exact fin3 0 1 2 (by decide) (by decide) (by decide) h0 h1 h2

/-- Reconstruction theorem (`main.tex:4115–4125`): every projective structure map on $S^1$ equals
the projective prepotential of its projective Schwarzian potential up to global
$\mathrm{PSL}(2,\mathbb{R})$ action. -/
theorem exists_psl_smul_hillPrepotentialProj_of_isProjStructureMap {F : ℝ → OnePoint ℝ}
    (hF : IsProjStructureMap F) :
    let L := projectiveSchwarzian F
    let Ψ := ODE.canonicalHillBasis L (contDiff_projectiveSchwarzian hF)
    ∃ M : PSL(2, ℝ), ∀ φ : ℝ, F φ = M • hillPrepotentialProj Ψ φ := by
  intro L Ψ
  let E : PSL(2, ℝ) → Set ℝ := fun g ↦ {φ | ∀ᶠ x in 𝓝 φ, F x = g • hillPrepotentialProj Ψ x}
  have hE_cov : ∀ φ, ∃ g, φ ∈ E g := fun φ ↦ by
    obtain ⟨δ, hδ, g, hg⟩ := local_eq_psl_smul_hillPrepotentialProj hF φ
    exact ⟨g, Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩) hg⟩
  have hE_disj : ∀ {g₁ g₂ : PSL(2, ℝ)} {φ : ℝ}, φ ∈ E g₁ → φ ∈ E g₂ → g₁ = g₂ := by
    intro g₁ g₂ φ hg₁ hg₂; obtain ⟨e, he0, he⟩ := isLocalHomeomorph_hillPrepotentialProj Ψ φ
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp <|
      Filter.inter_mem (e.open_source.mem_nhds he0) (Filter.inter_mem hg₁ hg₂)
    let x : Fin 4 → ℝ := fun i ↦ φ + (i : ℝ) * (δ / 5)
    have hmem : ∀ i : Fin 4, x i ∈ e.source ∧
        (g₁⁻¹ * g₂) • hillPrepotentialProj Ψ (x i) = hillPrepotentialProj Ψ (x i) := fun i ↦ by
      have hb := hball (by
        rw [Metric.mem_ball, Real.dist_eq, show x i - φ = (i : ℝ) * (δ / 5) by dsimp [x]; ring,
          abs_of_nonneg (by positivity)]
        have hle : (i : ℝ) ≤ 3 := by exact_mod_cast Nat.le_of_lt_succ i.isLt
        nlinarith)
      exact ⟨hb.1, by rw [mul_smul, ← hb.2.2, hb.2.1, inv_smul_smul]⟩
    refine inv_mul_eq_one.mp (psl_eq_one_of_four_fixed (fun i j hEq ↦ ?_) fun i ↦ (hmem i).2)
    have hx_eq := e.injOn (hmem i).1 (hmem j).1 (by simp only [← he]; exact hEq)
    have hx' : (i : ℝ) * (δ / 5) = (j : ℝ) * (δ / 5) := by dsimp [x] at hx_eq; linarith
    exact Fin.ext (Nat.cast_injective (mul_right_cancel₀ (div_ne_zero hδ.ne' (by norm_num)) hx'))
  obtain ⟨g₀, hg₀⟩ := hE_cov 0
  have hclopen : IsClopen (E g₀) := ⟨isOpen_compl_iff.mp (isOpen_iff_mem_nhds.mpr fun φ hφ ↦ by
    obtain ⟨g', hg'⟩ := hE_cov φ
    exact Filter.mem_of_superset (isOpen_setOfPred_eventually_nhds.mem_nhds hg')
      fun x hx hmem ↦ hφ (hE_disj hx hmem ▸ hg')), isOpen_setOfPred_eventually_nhds⟩
  exact ⟨g₀, fun φ ↦ (((isClopen_iff.mp hclopen).resolve_left
    (Set.Nonempty.ne_empty ⟨0, hg₀⟩)).symm ▸ mem_univ φ).self_of_nhds⟩

/-- Two Hill prepotentials agree up to global $\mathrm{PSL}(2,\mathbb{R})$ Möbius action iff their
potentials coincide (`main.tex:4122–4125`). -/
theorem hillPrepotentialProj_eq_smul_iff_potential_eq {L₁ L₂ : ℝ → ℝ}
    (Ψ₁ : ODE.HillBasis L₁) (Ψ₂ : ODE.HillBasis L₂) :
    (∃ M : PSL(2, ℝ), ∀ φ : ℝ, hillPrepotentialProj Ψ₂ φ = M • hillPrepotentialProj Ψ₁ φ) ↔
      L₁ = L₂ := by
  refine ⟨fun ⟨M, hM⟩ ↦ funext fun φ ↦ ?_, fun h ↦ ?_⟩
  · calc L₁ φ = projectiveSchwarzian (hillPrepotentialProj Ψ₁) φ :=
          (projectiveSchwarzian_hillPrepotentialProj Ψ₁ φ).symm
      _ = projectiveSchwarzian (fun x ↦ M • hillPrepotentialProj Ψ₁ x) φ :=
          (projectiveSchwarzian_smul M _ φ).symm
      _ = projectiveSchwarzian (hillPrepotentialProj Ψ₂) φ := by rw [← funext hM]
      _ = L₂ φ := projectiveSchwarzian_hillPrepotentialProj Ψ₂ φ
  · subst h; obtain ⟨S, hS, _⟩ := ODE.existsUnique_smul_eq Ψ₁ Ψ₂
    exact ⟨((swapConj S : SL(2, ℝ)) : PSL(2, ℝ)),
      fun φ ↦ by rw [hS, hillPrepotentialProj_smul, pslMk_smul_onePoint]⟩

/-- Equivalence of projective structure maps up to $\mathrm{PSL}(2,\mathbb{R})$ action equals
equality of projective Schwarzians (`main.tex:4115–4125`). -/
theorem isProjStructureMap_eq_smul_iff_schwarzian_eq {F₁ F₂ : ℝ → OnePoint ℝ}
    (hF₁ : IsProjStructureMap F₁) (hF₂ : IsProjStructureMap F₂) :
    (∃ M : PSL(2, ℝ), ∀ φ : ℝ, F₂ φ = M • F₁ φ) ↔
      projectiveSchwarzian F₁ = projectiveSchwarzian F₂ := by
  refine ⟨fun ⟨M, hM⟩ ↦ funext fun φ ↦ ?_, fun hsch ↦ ?_⟩
  · rw [show F₂ = fun x ↦ M • F₁ x from funext hM, projectiveSchwarzian_smul]
  · obtain ⟨M₁, hM₁⟩ := exists_psl_smul_hillPrepotentialProj_of_isProjStructureMap hF₁
    obtain ⟨M₂, hM₂⟩ := exists_psl_smul_hillPrepotentialProj_of_isProjStructureMap hF₂
    obtain ⟨M₀, hM₀⟩ := (hillPrepotentialProj_eq_smul_iff_potential_eq
      (ODE.canonicalHillBasis (projectiveSchwarzian F₁) (contDiff_projectiveSchwarzian hF₁))
      (ODE.canonicalHillBasis (projectiveSchwarzian F₂) (contDiff_projectiveSchwarzian hF₂))).mpr
      hsch
    exact ⟨M₂ * M₀ * M₁⁻¹, fun φ ↦ by rw [hM₂ φ, hM₀ φ, hM₁ φ, mul_smul, mul_smul, inv_smul_smul]⟩

/-- Setoid of projective structure maps on $S^1$ modulo global $\mathrm{PSL}(2,\mathbb{R})$
action (`main.tex:4022–4029, 4125`). -/
def projStructureSetoid : Setoid {F : ℝ → OnePoint ℝ // IsProjStructureMap F} where
  r F₁ F₂ := ∃ M : PSL(2, ℝ), ∀ φ : ℝ, F₂.1 φ = M • F₁.1 φ
  iseqv :=
    { refl := fun _ ↦ ⟨1, fun _ ↦ (one_smul _ _).symm⟩
      symm := fun ⟨M, hM⟩ ↦ ⟨M⁻¹, fun φ ↦ by rw [hM φ, inv_smul_smul]⟩
      trans := fun ⟨M₁, h₁⟩ ⟨M₂, h₂⟩ ↦ ⟨M₂ * M₁, fun φ ↦ by rw [h₂ φ, h₁ φ, mul_smul]⟩ }

/-- Bijection $\mathrm{Proj}(S^1) \simeq \mathfrak{vir}^*$ identifying $\mathrm{PSL}(2,\mathbb{R})$-
classes of projective structures on $S^1$ with smooth $2\pi$-periodic Hill potentials
(`main.tex:4151`). -/
noncomputable def projStructureQuotientEquivVirDual :
    Quotient projStructureSetoid ≃ VirDual where
  toFun := Quotient.lift (fun F ↦ ⟨projectiveSchwarzian F.1,
      contDiff_projectiveSchwarzian F.2, periodic_projectiveSchwarzian F.2⟩)
    fun F₁ F₂ h ↦ Subtype.ext ((isProjStructureMap_eq_smul_iff_schwarzian_eq F₁.2 F₂.2).mp h)
  invFun L := ⟦⟨hillPrepotentialProj (ODE.canonicalHillBasis L.1 L.2.1),
    isProjStructureMap_hillPrepotentialProj _ L.2.2⟩⟧
  left_inv q := Quotient.inductionOn q fun ⟨_, hF⟩ ↦ Quotient.sound <|
    (isProjStructureMap_eq_smul_iff_schwarzian_eq
      (isProjStructureMap_hillPrepotentialProj _ (periodic_projectiveSchwarzian hF)) hF).mpr <|
      funext fun φ ↦ projectiveSchwarzian_hillPrepotentialProj _ φ
  right_inv L := Subtype.ext <| funext fun φ ↦
    projectiveSchwarzian_hillPrepotentialProj (ODE.canonicalHillBasis L.1 L.2.1) φ

/-- Evaluation of `projStructureQuotientEquivVirDual` on a projective structure class `⟦F⟧`. -/
@[simp] theorem projStructureQuotientEquivVirDual_mk
    (F : {F : ℝ → OnePoint ℝ // IsProjStructureMap F}) :
    (projStructureQuotientEquivVirDual (Quotient.mk projStructureSetoid F)).1 =
      projectiveSchwarzian F.1 := by rfl

/-- Stability of projective structure maps under orientation-preserving circle diffeomorphisms
(`main.tex:4130–4145`, eq. (5.13)). -/
theorem isProjStructureMap_comp_circleDiffLift {F : ℝ → OnePoint ℝ}
    (hF : IsProjStructureMap F) (f : Dynamics.CircleDiffLift (2 * Real.pi)) :
    IsProjStructureMap (F ∘ f) := by
  refine ⟨fun φ ↦ ?_, hF.2.choose, fun φ ↦ ?_⟩
  · obtain ⟨S, g, hg_cd, hg_d, hg_ev⟩ := hF.1 (f φ)
    have hgd := (hg_cd.differentiableAt (by simp)).hasDerivAt.comp φ
      (f.contDiff.differentiable (by simp) |>.differentiableAt.hasDerivAt)
    refine ⟨S, g ∘ f, hg_cd.comp φ f.contDiff.contDiffAt,
      hgd.deriv ▸ mul_pos hg_d (f.deriv_pos φ), f.contDiff.continuous.continuousAt.eventually hg_ev⟩
  · change F (f (φ + 2 * Real.pi)) = _; rw [f.add_period φ, hF.2.choose_spec]; rfl

/-- $\mathrm{Diff}^+(S^1)$-equivariance of the projective Schwarzian: $\mathrm{ProjSch}(F \circ f)
= L^f$ (`main.tex:4130–4145`, eq. (5.13)). -/
theorem projectiveSchwarzian_comp_circleDiffLift {F : ℝ → OnePoint ℝ}
    (hF : IsProjStructureMap F) (f : Dynamics.CircleDiffLift (2 * Real.pi)) (φ : ℝ) :
    projectiveSchwarzian (F ∘ f) φ = virasoroAct f (projectiveSchwarzian F) φ := by
  obtain ⟨M, hM⟩ := exists_psl_smul_hillPrepotentialProj_of_isProjStructureMap hF
  let Ψ := ODE.canonicalHillBasis (projectiveSchwarzian F) (contDiff_projectiveSchwarzian hF)
  have heq : F ∘ f = fun x ↦ M • hillPrepotentialProj (coadjointPullbackBasis Ψ f) x := by
    ext x; change F (f x) = _; rw [hM (f x), hillPrepotentialProj_coadjointPullback]
  rw [heq, projectiveSchwarzian_smul, projectiveSchwarzian_hillPrepotentialProj]

end Papers.arxiv_2410_01302
