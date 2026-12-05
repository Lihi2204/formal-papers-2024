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
public import Papers.arxiv_2410_01302.ModuliSpaces
public import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Manifold
public import TauCeti.Geometry.Manifold.SMulGroupoid

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.Instances.ZMultiples
import TauCeti.Topology.IsLocalHomeomorph

/-!
# Hyperbolic Structures, Bulk Gluing, Main Statement, and EF Metric Erratum (§5.3–5.6)

Formalization of §5.3–§5.6 and Table 1 (`tab:main_statement`) of Blau and Youmans
(`arXiv:2410.01302v1`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **§5.3 (`sub:hs`, `main.tex:4163–4205`)**: local homeomorphism of `uniformisationMap Ψ` on the
  regular Fefferman–Graham locus $L(\varphi) < e^{2\rho}$ (`isLocalHomeomorphOn_uniformisationMap`),
  asymptotic and global $(\mathbb{H}, \mathrm{PSL}(2,\mathbb{R}))$-`ChartedSpace` / `HasGroupoid`
  hyperbolic structures (`hypAsymptoticChartedSpace`, `hasGroupoid_hypAsymptoticChartedSpace`,
  `hypGlobalTwoChartedSpace`, `hasGroupoid_hypGlobalTwoChartedSpace`), and overlap monodromy
  transition agreement with the boundary projective atlas
  (`hypGlobalTwoChartedSpace_trans_cPlus_cMinus`).
- **§5.4 (`sub:hs`, `main.tex:4206–4485`)**: gauge-theoretic bulk gluing via `fgBulkGaugeRel`,
  chart conjugation (`uniformisationMap_eq_conj_fgBulkGaugeRel_smul`), and the orientation-reversed
  cusp gauge field `fgNegCuspConn` / `negCuspGaugeField` gluing $A(L_{-,1})$ to an interior
  orientation-reversed cusp (`fgNegCuspConn_curvature_eq_zero`, `gaugeTransform_fgNegCuspConn`,
  `psl_fgNegCuspRel_add_period`).
- **§5.5 (`sub:modp`, `main.tex:4491–4557`)**: Full glued hyperbolic-structure moduli space
  $\mathcal{M}_{\sigma,n_0}(S)$, Main Statement (`main_statement_coadjoint_orbit_isomorphism`), and
  Table 1 (`table_1_hyperbolic_moduli_summary`) are formalized in `HyperbolicStructures.lean`.
- **§5.6 (`sec:outlook`, `main.tex:4636–4650`)**: Eddington–Finkelstein (EF) Lorentzian metric
  $ds^2_{\mathrm{EF}}(L) = (r^2 - L(\varphi))\,d\varphi^2 + 2\,dr\,d\varphi$, refutation of
  $\tilde f^* ds^2_{\mathrm{EF}}(L) = ds^2_{\mathrm{EF}}(L^f)$ at $c = 1/2$
  (`erratum_efMetric_counterexample`, `not_metricPullback_efMetric_virasoroAct`,
  `not_exists_efGaugePreserving_pullback`), and exact $c = -2$ pullback law
  (`metricPullback_efMetric_eq`).
-/

public section

namespace Papers.arxiv_2410_01302

open Filter Function Matrix Set
open Matrix.SpecialLinearGroup (ellipticModel hyperbolicModel parabolicLowerModel swapConj mapGL)
open scoped ContDiff Manifold MatrixGroups Matrix.Norms.Operator UpperHalfPlane
open scoped Topology

scoped instance instContinuousConstSMulPSLUpperHalfPlaneHyb :
    ContinuousConstSMul PSL(2, ℝ) UpperHalfPlane :=
  ContMDiffConstSMul.continuousConstSMul (I := 𝓘(ℂ, ℂ)) ∞

/-! ### Private Helpers -/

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

private noncomputable def cylSubchart (a : ℝ) (U : Set (ℝ × ℝ)) (hU : IsOpen U) :
    OpenPartialHomeomorph (ℝ × ℝ) (ℝ × AddCircle (2 * Real.pi)) :=
  ((OpenPartialHomeomorph.refl ℝ).prod
    (AddCircle.openPartialHomeomorphCoe (2 * Real.pi) a)).restrOpen U hU

private lemma cylSubchart_source {a : ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hsub : U ⊆ (Set.univ : Set ℝ) ×ˢ Ioo a (a + 2 * Real.pi)) :
    (cylSubchart a U hU).source = U := by
  simp only [cylSubchart, OpenPartialHomeomorph.restrOpen_source,
    OpenPartialHomeomorph.prod_source, OpenPartialHomeomorph.refl_source,
    AddCircle.openPartialHomeomorphCoe_source]
  exact inter_eq_right.mpr hsub

private lemma cylSubchart_target {a : ℝ} {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (hsub : U ⊆ (Set.univ : Set ℝ) ×ˢ Ioo a (a + 2 * Real.pi)) :
    (cylSubchart a U hU).target =
      (fun q : ℝ × ℝ ↦ (q.1, (q.2 : AddCircle (2 * Real.pi)))) '' U := by
  rw [← OpenPartialHomeomorph.image_source_eq_target, cylSubchart_source hU hsub]
  ext x; simp [cylSubchart]

private lemma cylSubchart_lifts_eventuallyEq {α : Type*} [TopologicalSpace α]
    {a₁ a₂ : ℝ} {U₁ U₂ : Set (ℝ × ℝ)} {hU₁ : IsOpen U₁} {hU₂ : IsOpen U₂}
    {p : α → ℝ × AddCircle (2 * Real.pi)} {w : α} (hp : ContinuousAt p w)
    (h₁ : p w ∈ (cylSubchart a₁ U₁ hU₁).target) (h₂ : p w ∈ (cylSubchart a₂ U₂ hU₂).target) :
    ∃ k : ℤ, ∀ᶠ y in 𝓝 w, (cylSubchart a₂ U₂ hU₂).symm (p y) =
      (((cylSubchart a₁ U₁ hU₁).symm (p y)).1,
        ((cylSubchart a₁ U₁ hU₁).symm (p y)).2 + k • (2 * Real.pi)) := by
  let c₁ := cylSubchart a₁ U₁ hU₁; let c₂ := cylSubchart a₂ U₂ hU₂
  have hc₁ := (c₁.continuousOn_symm.continuousAt (c₁.open_target.mem_nhds h₁)).comp hp
  have hc₂ := (c₂.continuousOn_symm.continuousAt (c₂.open_target.mem_nhds h₂)).comp hp
  obtain ⟨k, hk⟩ := eventuallyEq_add_zsmul_of_coe_eq (continuous_snd.continuousAt.comp hc₁)
    (continuous_snd.continuousAt.comp hc₂) <| by
    filter_upwards [hp.preimage_mem_nhds (c₁.open_target.mem_nhds h₁),
      hp.preimage_mem_nhds (c₂.open_target.mem_nhds h₂)] with y hy₁ hy₂
    exact congrArg Prod.snd ((c₁.right_inv hy₁).trans (c₂.right_inv hy₂).symm)
  refine ⟨k, ?_⟩
  filter_upwards [hp.preimage_mem_nhds (c₁.open_target.mem_nhds h₁),
    hp.preimage_mem_nhds (c₂.open_target.mem_nhds h₂), hk] with y hy₁ hy₂ hky
  have hfst : (c₂.symm (p y)).1 = (c₁.symm (p y)).1 := by
    have h1 : (c₁.symm (p y)).1 = (p y).1 := congrArg Prod.fst (c₁.right_inv hy₁)
    have h2 : (c₂.symm (p y)).1 = (p y).1 := congrArg Prod.fst (c₂.right_inv hy₂)
    exact h2.trans h1.symm
  exact Prod.ext hfst hky

private lemma periodic_int_mul {L : ℝ → ℝ} (hper : Function.Periodic L (2 * Real.pi))
    (k : ℤ) (φ : ℝ) : L (φ + (k : ℝ) * (2 * Real.pi)) = L φ := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    push_cast at ih ⊢
    rw [show φ + ((k : ℝ) + 1) * (2 * Real.pi) = (φ + (k : ℝ) * (2 * Real.pi)) + 2 * Real.pi by
      ring, hper, ih]
  | pred k ih =>
    push_cast at ih ⊢
    rw [show φ + (-(k : ℝ) - 1) * (2 * Real.pi) = (φ + -(k : ℝ) * (2 * Real.pi)) - 2 * Real.pi by
      ring, hper.sub_eq, ih]

/-! ### 1. Hyperbolic Structures on the Cylinder (§5.3, `main.tex:4163–4205`) -/

/-- On the regular Fefferman–Graham locus $\{(\rho, \varphi) \in \mathbb{R}^2 \mid L(\varphi) <
e^{2\rho}\}$, the uniformisation map $z_L : \mathbb{R}^2 \to \mathbb{H}$ is a local
homeomorphism (`main.tex:4014–4018, 4176–4180`). -/
theorem isLocalHomeomorphOn_uniformisationMap {L : ℝ → ℝ} (Ψ : ODE.HillBasis L) :
    IsLocalHomeomorphOn (uniformisationMap Ψ) { q : ℝ × ℝ | L q.2 < Real.exp (2 * q.1) } := by
  have hcomp : IsLocalHomeomorphOn (UpperHalfPlane.coe ∘ uniformisationMap Ψ)
      { q : ℝ × ℝ | L q.2 < Real.exp (2 * q.1) } := by
    refine IsLocalHomeomorphOn.mk _ _ fun q hq ↦ ?_
    obtain ⟨e, he⟩ := hasStrictFDerivAt_uniformisationMap Ψ (ne_of_gt hq)
    exact ⟨he.toOpenPartialHomeomorph _, he.mem_toOpenPartialHomeomorph_source, fun _ _ ↦ rfl⟩
  have hcoe : IsLocalHomeomorph (UpperHalfPlane.coe : UpperHalfPlane → ℂ) :=
    UpperHalfPlane.isOpenEmbedding_coe.isLocalHomeomorph
  have hcont : Continuous (uniformisationMap Ψ) :=
    UpperHalfPlane.isOpenEmbedding_coe.isInducing.continuous_iff.mpr
      (contDiff_uniformisationMap Ψ).continuous
  exact hcomp.of_comp_left hcoe.isLocalHomeomorphOn fun x _ ↦ hcont.continuousAt

/-- Regular asymptotic cylinder $S_{\mathrm{asymp}}(L) = \{(\rho, [\varphi]) \in \mathbb{R} \times
S^1 \mid L(\varphi) < e^{2\rho}\}$ where the Fefferman–Graham coordinates are non-degenerate
(`main.tex:4206–4212`). -/
def hypAsymptoticSet (L : ℝ → ℝ) : Set (ℝ × AddCircle (2 * Real.pi)) :=
  { p | ∀ φ : ℝ, (φ : AddCircle (2 * Real.pi)) = p.2 → L φ < Real.exp (2 * p.1) }

theorem mem_hypAsymptoticSet_iff_of_periodic {L : ℝ → ℝ} (hper : Function.Periodic L (2 * Real.pi))
    (ρ φ : ℝ) : (ρ, (φ : AddCircle (2 * Real.pi))) ∈ hypAsymptoticSet L ↔
      L φ < Real.exp (2 * ρ) := by
  refine ⟨fun h ↦ h φ rfl, fun h φ' hcoe ↦ ?_⟩
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (addCircle_coe_eq_iff.mp hcoe.symm)
  have hφ' : φ' = φ + (k : ℝ) * (2 * Real.pi) := by
    have hk' : (k : ℝ) * (2 * Real.pi) = φ' - φ := by rw [← zsmul_eq_mul]; exact hk
    linarith
  rwa [hφ', periodic_int_mul hper]

theorem isOpen_hypAsymptoticSet {L : ℝ → ℝ} (hcont : Continuous L)
    (hper : Function.Periodic L (2 * Real.pi)) : IsOpen (hypAsymptoticSet L) := by
  have heq : hypAsymptoticSet L =
      { p : ℝ × AddCircle (2 * Real.pi) |
        L (AddCircle.equivIco (2 * Real.pi) 0 p.2) < Real.exp (2 * p.1) } := by
    ext p; constructor
    · intro hp; exact hp _ (AddCircle.coe_equivIco (p := 2 * Real.pi) (a := 0))
    · intro hp φ hcoe
      obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (addCircle_coe_eq_iff.mp
        ((AddCircle.coe_equivIco (p := 2 * Real.pi) (a := 0)).trans hcoe.symm))
      have hφ : φ = (AddCircle.equivIco (2 * Real.pi) 0 p.2 : ℝ) + (k : ℝ) * (2 * Real.pi) := by
        have hk' : (k : ℝ) * (2 * Real.pi) = φ - AddCircle.equivIco (2 * Real.pi) 0 p.2 := by
          rw [← zsmul_eq_mul]; exact hk
        linarith
      rwa [hφ, periodic_int_mul hper]
  rw [heq, isOpen_iff_mem_nhds]; rintro ⟨ρ, x⟩ hx
  let θ₀ : ℝ := (AddCircle.equivIco (2 * Real.pi) 0 x : ℝ)
  let c := AddCircle.openPartialHomeomorphCoe (2 * Real.pi) (θ₀ - Real.pi)
  have hθ₀ : θ₀ ∈ c.source := by
    simp only [c, AddCircle.openPartialHomeomorphCoe_source, mem_Ioo]
    exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hx_tgt : x ∈ c.target := by
    rw [← c.image_source_eq_target]; exact ⟨θ₀, hθ₀, AddCircle.coe_equivIco⟩
  have hsymm_x : c.symm x = θ₀ := by
    have h := c.left_inv hθ₀
    have hcoe : c θ₀ = x := AddCircle.coe_equivIco
    rwa [hcoe] at h
  have hopenU : IsOpen { q : ℝ × AddCircle (2 * Real.pi) |
      q.2 ∈ c.target ∧ L (c.symm q.2) < Real.exp (2 * q.1) } := by
    have hcontOn : ContinuousOn (fun q : ℝ × AddCircle (2 * Real.pi) ↦
        Real.exp (2 * q.1) - L (c.symm q.2)) (Prod.snd ⁻¹' c.target) := by
      refine (Real.continuous_exp.comp (continuous_const.mul continuous_fst)).continuousOn.sub ?_
      exact hcont.comp_continuousOn (c.continuousOn_symm.comp continuous_snd.continuousOn
        fun _ hq ↦ hq)
    have hpre := hcontOn.isOpen_inter_preimage (c.open_target.preimage continuous_snd)
      (isOpen_Ioi (a := (0 : ℝ)))
    simpa [Set.inter_def, sub_pos] using hpre
  refine Filter.mem_of_superset (hopenU.mem_nhds ⟨hx_tgt, by simpa [hsymm_x] using hx⟩) ?_
  rintro ⟨r, y⟩ ⟨hy_tgt, hy_lt⟩
  have hy_coe : (c.symm y : AddCircle (2 * Real.pi)) = y := c.right_inv hy_tgt
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (addCircle_coe_eq_iff.mp
    (hy_coe.trans (AddCircle.coe_equivIco (p := 2 * Real.pi) (a := 0)).symm))
  have hdiff : (AddCircle.equivIco (2 * Real.pi) 0 y : ℝ) =
      c.symm y + (k : ℝ) * (2 * Real.pi) := by
    have hk' : (k : ℝ) * (2 * Real.pi) =
        (AddCircle.equivIco (2 * Real.pi) 0 y : ℝ) - c.symm y := by rw [← zsmul_eq_mul]; exact hk
    linarith
  change L (AddCircle.equivIco (2 * Real.pi) 0 y) < Real.exp (2 * r)
  rwa [hdiff, periodic_int_mul hper]

private noncomputable def hypCylChart {L : ℝ → ℝ} (Ψ : ODE.HillBasis L) (a : ℝ)
    (U : Set (ℝ × ℝ)) (hU : IsOpen U) (_hsub : U ⊆ (Set.univ : Set ℝ) ×ˢ Ioo a (a + 2 * Real.pi))
    (hdom : ∀ q ∈ U, L q.2 < Real.exp (2 * q.1))
    (hinj : Set.InjOn (uniformisationMap Ψ) U) :
    OpenPartialHomeomorph (ℝ × AddCircle (2 * Real.pi)) UpperHalfPlane :=
  (cylSubchart a U hU).symm.trans (localHomeoOnToOpenPartialHomeomorph hU
    ((isLocalHomeomorphOn_uniformisationMap Ψ).mono hdom) hinj)

private lemma hypCylChart_source {L : ℝ → ℝ} (Ψ : ODE.HillBasis L) (a : ℝ) {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hsub : U ⊆ (Set.univ : Set ℝ) ×ˢ Ioo a (a + 2 * Real.pi))
    (hdom : ∀ q ∈ U, L q.2 < Real.exp (2 * q.1))
    (hinj : Set.InjOn (uniformisationMap Ψ) U) :
    (hypCylChart Ψ a U hU hsub hdom hinj).source =
      (fun q : ℝ × ℝ ↦ (q.1, (q.2 : AddCircle (2 * Real.pi)))) '' U := by
  rw [hypCylChart, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
    cylSubchart_target hU hsub]
  exact inter_eq_left.mpr fun z hz ↦ by
    have hm := (cylSubchart a U hU).map_target ((cylSubchart_target hU hsub).symm ▸ hz)
    rwa [cylSubchart_source hU hsub] at hm

private lemma hypCylChart_transition {L : ℝ → ℝ} (Ψ : ODE.HillBasis L)
    (hper : Function.Periodic L (2 * Real.pi)) {a₁ a₂ : ℝ} {U₁ U₂ : Set (ℝ × ℝ)}
    (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
    (hsub₁ : U₁ ⊆ (Set.univ : Set ℝ) ×ˢ Ioo a₁ (a₁ + 2 * Real.pi))
    (hsub₂ : U₂ ⊆ (Set.univ : Set ℝ) ×ˢ Ioo a₂ (a₂ + 2 * Real.pi))
    (hdom₁ : ∀ q ∈ U₁, L q.2 < Real.exp (2 * q.1))
    (hdom₂ : ∀ q ∈ U₂, L q.2 < Real.exp (2 * q.1))
    (hinj₁ : Set.InjOn (uniformisationMap Ψ) U₁)
    (hinj₂ : Set.InjOn (uniformisationMap Ψ) U₂) :
    let e₁ := hypCylChart Ψ a₁ U₁ hU₁ hsub₁ hdom₁ hinj₁
    let e₂ := hypCylChart Ψ a₂ U₂ hU₂ hsub₂ hdom₂ hinj₂
    ∀ w ∈ (e₁.symm ≫ₕ e₂).source, ∃ g : PSL(2, ℝ), e₁.symm ≫ₕ e₂ =ᶠ[𝓝 w] (g • ·) := by
  intro e₁ e₂ w hw; let c₁ := cylSubchart a₁ U₁ hU₁; let c₂ := cylSubchart a₂ U₂ hU₂
  have hz1 : e₁.symm w ∈ c₁.target := by
    have hm := e₁.map_target hw.1
    rwa [hypCylChart_source Ψ a₁ hU₁ hsub₁ hdom₁ hinj₁, ← cylSubchart_target hU₁ hsub₁] at hm
  have hz2 : e₁.symm w ∈ c₂.target := by
    have hw2 : e₁.symm w ∈ e₂.source := hw.2
    rwa [hypCylChart_source Ψ a₂ hU₂ hsub₂ hdom₂ hinj₂, ← cylSubchart_target hU₂ hsub₂] at hw2
  obtain ⟨k, hk⟩ := cylSubchart_lifts_eventuallyEq
    (e₁.continuousOn_symm.continuousAt (e₁.open_target.mem_nhds hw.1)) hz1 hz2
  refine ⟨((swapConj (Ψ.monodromyMatrix (2 * Real.pi)) : SL(2, ℝ)) : PSL(2, ℝ)) ^ k, ?_⟩
  filter_upwards [e₁.open_target.mem_nhds hw.1, hk] with y hy hyk
  change uniformisationMap Ψ (c₂.symm (e₁.symm y)) = _
  rw [hyk, uniformisationMap_add_zsmul Ψ hper k]; congr 1; exact e₁.right_inv hy

private lemma exists_hypCylChart_ball {L : ℝ → ℝ} (Ψ : ODE.HillBasis L)
    (p : hypAsymptoticSet L) :
    ∃ (θ₀ δ : ℝ) (_ : 0 < δ) (_ : δ < Real.pi),
      let U : Set (ℝ × ℝ) := Ioo (p.1.1 - δ) (p.1.1 + δ) ×ˢ Ioo (θ₀ - δ) (θ₀ + δ)
      (∀ q ∈ U, L q.2 < Real.exp (2 * q.1)) ∧
      Set.InjOn (uniformisationMap Ψ) U ∧
      p.1 = (p.1.1, (θ₀ : AddCircle (2 * Real.pi))) := by
  let θ₀ : ℝ := (AddCircle.equivIco (2 * Real.pi) 0 p.1.2 : ℝ)
  have hdom0 : L θ₀ < Real.exp (2 * p.1.1) :=
    p.2 θ₀ (AddCircle.coe_equivIco (p := 2 * Real.pi) (a := 0))
  obtain ⟨U₀, hU₀_mem, hU₀_open, _, hU₀_inj⟩ :=
    localDiffeo_uniformisationMap Ψ (p := (p.1.1, θ₀)) (ne_of_gt hdom0)
  have hopenDom : IsOpen { q : ℝ × ℝ | L q.2 < Real.exp (2 * q.1) } :=
    isOpen_lt (Ψ.contDiff_potential.continuous.comp continuous_snd)
      (Real.continuous_exp.comp (continuous_const.mul continuous_fst))
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.isOpen_iff.mp (hU₀_open.inter hopenDom)
    (p.1.1, θ₀) ⟨hU₀_mem, hdom0⟩
  let δ : ℝ := min (δ₀ / 2) (Real.pi / 2)
  have hδ : 0 < δ := lt_min (half_pos hδ₀) (half_pos Real.pi_pos)
  have hδpi : δ < Real.pi := lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.pi_pos])
  let U : Set (ℝ × ℝ) := Ioo (p.1.1 - δ) (p.1.1 + δ) ×ˢ Ioo (θ₀ - δ) (θ₀ + δ)
  have hU_sub : U ⊆ U₀ ∩ { q : ℝ × ℝ | L q.2 < Real.exp (2 * q.1) } := fun q hq ↦ by
    refine hball (Metric.mem_ball.mpr ?_)
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt]
    have h1 := min_le_left (δ₀ / 2) (Real.pi / 2)
    exact ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, ⟨by linarith [hq.2.1],
      by linarith [hq.2.2]⟩⟩
  refine ⟨θ₀, δ, hδ, hδpi, fun q hq ↦ (hU_sub hq).2,
    fun a ha b hb h ↦ hU₀_inj (hU_sub ha).1 (hU_sub hb).1 h,
    Prod.ext rfl (AddCircle.coe_equivIco (p := 2 * Real.pi) (a := 0)).symm⟩

private noncomputable def hypAsymptoticChartAt {L : ℝ → ℝ} (Ψ : ODE.HillBasis L)
    (hper : Function.Periodic L (2 * Real.pi)) (p : hypAsymptoticSet L) :
    OpenPartialHomeomorph (hypAsymptoticSet L) UpperHalfPlane := by
  classical
  let h := exists_hypCylChart_ball Ψ p
  let θ₀ := h.choose; let δ := h.choose_spec.choose
  let _hδ := h.choose_spec.choose_spec.choose
  let hδpi := h.choose_spec.choose_spec.choose_spec.choose
  let U := Ioo (p.1.1 - δ) (p.1.1 + δ) ×ˢ Ioo (θ₀ - δ) (θ₀ + δ)
  have hU : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  have hsub : U ⊆ (Set.univ : Set ℝ) ×ˢ Ioo (θ₀ - Real.pi) (θ₀ - Real.pi + 2 * Real.pi) :=
    fun _ hq ↦ ⟨trivial, ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩⟩
  let e := hypCylChart Ψ (θ₀ - Real.pi) U hU hsub
    h.choose_spec.choose_spec.choose_spec.choose_spec.1
    h.choose_spec.choose_spec.choose_spec.choose_spec.2.1
  have hinv : ∀ z ∈ e.target, e.symm z ∈ hypAsymptoticSet L := fun z hz ↦ by
    have hm : e.symm z ∈ e.source := e.map_target hz
    rw [hypCylChart_source] at hm
    obtain ⟨q, hqU, hqeq⟩ := hm
    rw [← hqeq, mem_hypAsymptoticSet_iff_of_periodic hper]
    exact h.choose_spec.choose_spec.choose_spec.choose_spec.1 q hqU
  exact {
    toFun := fun x ↦ e x.1
    invFun := fun z ↦ if hz : z ∈ e.target then ⟨e.symm z, hinv z hz⟩ else p
    source := Subtype.val ⁻¹' e.source
    target := e.target
    map_source' := fun x hx ↦ e.map_source hx
    map_target' := fun z hz ↦ by simp [hz, e.map_target hz]
    left_inv' := fun x hx ↦ by
      have hmx : e x.1 ∈ e.target := e.map_source hx
      simp only [hmx, ↓reduceDIte]; exact Subtype.ext (e.left_inv hx)
    right_inv' := fun z hz ↦ by simp only [hz, ↓reduceDIte]; exact e.right_inv hz
    open_source := e.open_source.preimage continuous_subtype_val
    open_target := e.open_target
    continuousOn_toFun := e.continuousOn.comp continuous_subtype_val.continuousOn fun _ hx ↦ hx
    continuousOn_invFun :=
      Topology.IsInducing.subtypeVal.continuousOn_iff.mpr <|
        e.continuousOn_symm.congr fun z hz ↦ by simp [hz]
  }

/-- Canonical hyperbolic $(\mathbb{H}, \mathrm{PSL}(2,\mathbb{R}))$-`ChartedSpace` structure
on the regular asymptotic cylinder $S_{\mathrm{asymp}}(L)$ (`main.tex:4176–4195`). -/
@[instance_reducible] noncomputable def hypAsymptoticChartedSpace {L : ℝ → ℝ}
    (Ψ : ODE.HillBasis L) (hper : Function.Periodic L (2 * Real.pi)) :
    ChartedSpace UpperHalfPlane (hypAsymptoticSet L) where
  atlas := Set.range (hypAsymptoticChartAt Ψ hper)
  chartAt p := hypAsymptoticChartAt Ψ hper p
  chart_mem_atlas p := ⟨p, rfl⟩
  mem_chart_source p := by
    let h := exists_hypCylChart_ball Ψ p
    let θ₀ := h.choose; let δ := h.choose_spec.choose
    let hδ := h.choose_spec.choose_spec.choose
    let hδpi := h.choose_spec.choose_spec.choose_spec.choose
    let U := Ioo (p.1.1 - δ) (p.1.1 + δ) ×ˢ Ioo (θ₀ - δ) (θ₀ + δ)
    have hU : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
    have hsub : U ⊆ (Set.univ : Set ℝ) ×ˢ Ioo (θ₀ - Real.pi) (θ₀ - Real.pi + 2 * Real.pi) :=
      fun _ hq ↦ ⟨trivial, ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩⟩
    change p.1 ∈ (hypCylChart Ψ (θ₀ - Real.pi) U hU hsub
      h.choose_spec.choose_spec.choose_spec.choose_spec.1
      h.choose_spec.choose_spec.choose_spec.choose_spec.2.1).source
    rw [hypCylChart_source]
    exact ⟨(p.1.1, θ₀), ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
      h.choose_spec.choose_spec.choose_spec.choose_spec.2.2.symm⟩

theorem hasGroupoid_hypAsymptoticChartedSpace {L : ℝ → ℝ} (Ψ : ODE.HillBasis L)
    (hper : Function.Periodic L (2 * Real.pi)) :
    let _ : ChartedSpace UpperHalfPlane (hypAsymptoticSet L) := hypAsymptoticChartedSpace Ψ hper
    HasGroupoid (hypAsymptoticSet L) (TauCeti.smulGroupoid PSL(2, ℝ) UpperHalfPlane) := by
  classical
  let _ : ChartedSpace UpperHalfPlane (hypAsymptoticSet L) := hypAsymptoticChartedSpace Ψ hper
  rw [TauCeti.hasGroupoid_smulGroupoid_iff]; rintro e ⟨p, rfl⟩ e' ⟨p', rfl⟩ w hw
  rw [OpenPartialHomeomorph.trans_source] at hw
  let h₁ := exists_hypCylChart_ball Ψ p; let h₂ := exists_hypCylChart_ball Ψ p'
  have hδpi₁ := h₁.choose_spec.choose_spec.choose_spec.choose
  have hδpi₂ := h₂.choose_spec.choose_spec.choose_spec.choose
  let c₁ := hypCylChart Ψ (h₁.choose - Real.pi) _ (isOpen_Ioo.prod isOpen_Ioo)
    (fun _ hq ↦ ⟨trivial, ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩⟩)
    h₁.choose_spec.choose_spec.choose_spec.choose_spec.1
    h₁.choose_spec.choose_spec.choose_spec.choose_spec.2.1
  let c₂ := hypCylChart Ψ (h₂.choose - Real.pi) _ (isOpen_Ioo.prod isOpen_Ioo)
    (fun _ hq ↦ ⟨trivial, ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩⟩)
    h₂.choose_spec.choose_spec.choose_spec.choose_spec.1
    h₂.choose_spec.choose_spec.choose_spec.choose_spec.2.1
  have hw1 : w ∈ c₁.target := hw.1
  have hsymm : ((hypAsymptoticChartAt Ψ hper p).symm w : ℝ × AddCircle (2 * Real.pi)) =
      c₁.symm w := by
    change (if hz : w ∈ c₁.target then (⟨c₁.symm w, _⟩ : hypAsymptoticSet L) else p).1 = _
    simp [hw1]
  have hw' : w ∈ (c₁.symm ≫ₕ c₂).source := by
    rw [OpenPartialHomeomorph.trans_source]
    refine ⟨hw1, ?_⟩
    have hm : ((hypAsymptoticChartAt Ψ hper p).symm w : ℝ × AddCircle (2 * Real.pi)) ∈
        c₂.source := hw.2
    change c₁.symm w ∈ c₂.source
    rwa [← hsymm]
  obtain ⟨g, hg⟩ := hypCylChart_transition Ψ hper (isOpen_Ioo.prod isOpen_Ioo)
    (isOpen_Ioo.prod isOpen_Ioo) _ _ _ _ _ _ w hw'
  refine ⟨g, ?_⟩
  filter_upwards [c₁.open_target.mem_nhds hw1, hg] with y hy1 hy_eq
  have hsymm_y : ((hypAsymptoticChartAt Ψ hper p).symm y : ℝ × AddCircle (2 * Real.pi)) =
      c₁.symm y := by
    change (if hz : y ∈ c₁.target then (⟨c₁.symm y, _⟩ : hypAsymptoticSet L) else p).1 = _
    simp [hy1]
  change (hypAsymptoticChartAt Ψ hper p') ((hypAsymptoticChartAt Ψ hper p).symm y) = g • y
  change c₂ ((hypAsymptoticChartAt Ψ hper p).symm y : ℝ × AddCircle (2 * Real.pi)) = g • y
  rw [hsymm_y]; exact hy_eq

/-- Global 2-chart hyperbolic atlas $\{V_1 = \mathbb{R} \times U_1, V_2 = \mathbb{R} \times U_2\}$
on $S = \mathbb{R} \times S^1$ when $L(\varphi) < e^{2\rho}$ holds globally (e.g. for standard
funnel and cusp representatives $L \le 0$; `main.tex:4167–4205`, eqs. (5.14)–(5.15)). -/
@[instance_reducible] noncomputable def hypGlobalTwoChartedSpace {L : ℝ → ℝ} (Ψ : ODE.HillBasis L)
    (hdom : ∀ q : ℝ × ℝ, L q.2 < Real.exp (2 * q.1))
    (hinj1 : Set.InjOn (uniformisationMap Ψ) (Set.univ ×ˢ Set.Ioo (-Real.pi) Real.pi))
    (hinj2 : Set.InjOn (uniformisationMap Ψ) (Set.univ ×ˢ Set.Ioo 0 (2 * Real.pi))) :
    ChartedSpace UpperHalfPlane (ℝ × AddCircle (2 * Real.pi)) := by
  classical
  have hsub1 : (Set.univ : Set ℝ) ×ˢ Ioo (-Real.pi) Real.pi ⊆
      (Set.univ : Set ℝ) ×ˢ Ioo (-Real.pi) (-Real.pi + 2 * Real.pi) :=
    fun _ h ↦ ⟨trivial, ⟨h.2.1, by linarith [h.2.2]⟩⟩
  have hsub2 : (Set.univ : Set ℝ) ×ˢ Ioo 0 (2 * Real.pi) ⊆
      (Set.univ : Set ℝ) ×ˢ Ioo 0 (0 + 2 * Real.pi) :=
    fun _ h ↦ ⟨trivial, ⟨h.2.1, by linarith [h.2.2]⟩⟩
  let c1 := hypCylChart Ψ (-Real.pi) ((Set.univ : Set ℝ) ×ˢ Ioo (-Real.pi) Real.pi)
    (isOpen_univ.prod isOpen_Ioo) hsub1 (fun q _ ↦ hdom q) hinj1
  let c2 := hypCylChart Ψ 0 ((Set.univ : Set ℝ) ×ˢ Ioo 0 (2 * Real.pi))
    (isOpen_univ.prod isOpen_Ioo) hsub2 (fun q _ ↦ hdom q) hinj2
  exact {
    atlas := {c1, c2}
    chartAt := fun x ↦ if x.2 ∈ circleU1 then c1 else c2
    chart_mem_atlas := fun x ↦ by split_ifs <;> simp
    mem_chart_source := fun x ↦ by
      split_ifs with hx
      · dsimp only [c1]; rw [hypCylChart_source]
        rw [circleU1_def] at hx
        obtain ⟨φ, hφ, hcoe⟩ := hx
        exact ⟨(x.1, φ), ⟨trivial, hφ⟩, Prod.ext rfl hcoe⟩
      · dsimp only [c2]; rw [hypCylChart_source]
        have hx2 : x.2 ∈ circleU2 := (circleU1_union_circleU2 ▸ mem_univ x.2).resolve_left hx
        rw [circleU2_def] at hx2
        obtain ⟨φ, hφ, hcoe⟩ := hx2
        exact ⟨(x.1, φ), ⟨trivial, hφ⟩, Prod.ext rfl hcoe⟩
  }

theorem hasGroupoid_hypGlobalTwoChartedSpace {L : ℝ → ℝ} (Ψ : ODE.HillBasis L)
    (hper : Function.Periodic L (2 * Real.pi))
    (hdom : ∀ q : ℝ × ℝ, L q.2 < Real.exp (2 * q.1))
    (hinj1 : Set.InjOn (uniformisationMap Ψ) (Set.univ ×ˢ Set.Ioo (-Real.pi) Real.pi))
    (hinj2 : Set.InjOn (uniformisationMap Ψ) (Set.univ ×ˢ Set.Ioo 0 (2 * Real.pi))) :
    let _ : ChartedSpace UpperHalfPlane (ℝ × AddCircle (2 * Real.pi)) :=
      hypGlobalTwoChartedSpace Ψ hdom hinj1 hinj2
    HasGroupoid (ℝ × AddCircle (2 * Real.pi)) (TauCeti.smulGroupoid PSL(2, ℝ) UpperHalfPlane) := by
  let _ : ChartedSpace UpperHalfPlane (ℝ × AddCircle (2 * Real.pi)) :=
    hypGlobalTwoChartedSpace Ψ hdom hinj1 hinj2
  rw [TauCeti.hasGroupoid_smulGroupoid_iff]
  rintro e (rfl | rfl) e' (rfl | rfl) w hw <;>
    exact hypCylChart_transition Ψ hper _ _ _ _ _ _ _ _ w hw

/-- Explicit overlap transition law (`main.tex:4190–4195`, eq. (5.15)): on $\mathbb{R} \times C_+$
the two charts agree identically, while on $\mathbb{R} \times C_-$ they differ by the
$\mathrm{PSL}(2,\mathbb{R})$ Hill monodromy, matching the boundary projective atlas transition
in `projTwoChartedSpace_trans_cPlus_cMinus`. -/
theorem hypGlobalTwoChartedSpace_trans_cPlus_cMinus {L : ℝ → ℝ} (Ψ : ODE.HillBasis L)
    (hper : Function.Periodic L (2 * Real.pi))
    (hdom : ∀ q : ℝ × ℝ, L q.2 < Real.exp (2 * q.1))
    (hinj1 : Set.InjOn (uniformisationMap Ψ) (Set.univ ×ˢ Set.Ioo (-Real.pi) Real.pi))
    (hinj2 : Set.InjOn (uniformisationMap Ψ) (Set.univ ×ˢ Set.Ioo 0 (2 * Real.pi))) :
    let _ : ChartedSpace UpperHalfPlane (ℝ × AddCircle (2 * Real.pi)) :=
      hypGlobalTwoChartedSpace Ψ hdom hinj1 hinj2
    let c1 := chartAt UpperHalfPlane ((0 : ℝ), ((0 : ℝ) : AddCircle (2 * Real.pi)))
    let c2 := chartAt UpperHalfPlane ((0 : ℝ), ((Real.pi : ℝ) : AddCircle (2 * Real.pi)))
    (∀ x : ℝ × AddCircle (2 * Real.pi), x.2 ∈ circleCPlus → c2 x = c1 x) ∧
    (∀ x : ℝ × AddCircle (2 * Real.pi), x.2 ∈ circleCMinus →
      c2 x = ((swapConj (Ψ.monodromyMatrix (2 * Real.pi)) : SL(2, ℝ)) : PSL(2, ℝ)) • c1 x) := by
  classical
  let _ : ChartedSpace UpperHalfPlane (ℝ × AddCircle (2 * Real.pi)) :=
    hypGlobalTwoChartedSpace Ψ hdom hinj1 hinj2
  have hsub1 : (Set.univ : Set ℝ) ×ˢ Ioo (-Real.pi) Real.pi ⊆
      (Set.univ : Set ℝ) ×ˢ Ioo (-Real.pi) (-Real.pi + 2 * Real.pi) :=
    fun _ h ↦ ⟨trivial, ⟨h.2.1, by linarith [h.2.2]⟩⟩
  have hsub2 : (Set.univ : Set ℝ) ×ˢ Ioo 0 (2 * Real.pi) ⊆
      (Set.univ : Set ℝ) ×ˢ Ioo 0 (0 + 2 * Real.pi) :=
    fun _ h ↦ ⟨trivial, ⟨h.2.1, by linarith [h.2.2]⟩⟩
  have hc1_def : chartAt UpperHalfPlane ((0 : ℝ), ((0 : ℝ) : AddCircle (2 * Real.pi))) =
      hypCylChart Ψ (-Real.pi) ((Set.univ : Set ℝ) ×ˢ Ioo (-Real.pi) Real.pi)
        (isOpen_univ.prod isOpen_Ioo) hsub1 (fun q _ ↦ hdom q) hinj1 :=
    ite_eq_left_iff.mpr fun h ↦ absurd
      (circleU1_def ▸ ⟨0, ⟨by linarith [Real.pi_pos], Real.pi_pos⟩, rfl⟩) h
  have hc2_def : chartAt UpperHalfPlane ((0 : ℝ), ((Real.pi : ℝ) : AddCircle (2 * Real.pi))) =
      hypCylChart Ψ 0 ((Set.univ : Set ℝ) ×ˢ Ioo 0 (2 * Real.pi))
        (isOpen_univ.prod isOpen_Ioo) hsub2 (fun q _ ↦ hdom q) hinj2 :=
    ite_eq_right_iff.mpr fun h ↦ absurd (circleU1_eq_compl ▸ h) (by
      rw [mem_compl_iff, not_not, mem_singleton_iff, addCircle_coe_eq_iff]
      exact ⟨-1, by simp; ring⟩)
  let s1 := cylSubchart (-Real.pi) ((Set.univ : Set ℝ) ×ˢ Ioo (-Real.pi) Real.pi)
    (isOpen_univ.prod isOpen_Ioo)
  let s2 := cylSubchart 0 ((Set.univ : Set ℝ) ×ˢ Ioo 0 (2 * Real.pi))
    (isOpen_univ.prod isOpen_Ioo)
  have lifts : ∀ x : ℝ × AddCircle (2 * Real.pi), x.2 ∈ circleU1 ∩ circleU2 →
      s1.symm x ∈ (Set.univ : Set ℝ) ×ˢ Ioo (-Real.pi) Real.pi ∧
      s2.symm x ∈ (Set.univ : Set ℝ) ×ˢ Ioo 0 (2 * Real.pi) ∧
      (s1.symm x).1 = x.1 ∧ (s2.symm x).1 = x.1 ∧
      ((s1.symm x).2 : AddCircle (2 * Real.pi)) = x.2 ∧
      ((s2.symm x).2 : AddCircle (2 * Real.pi)) = x.2 := fun x hx ↦ by
    have ht1 : x ∈ s1.target := by
      rw [cylSubchart_target _ hsub1]
      have hx1 := hx.1; rw [circleU1_def] at hx1
      obtain ⟨φ, hφ, hcoe⟩ := hx1
      exact ⟨(x.1, φ), ⟨trivial, hφ⟩, Prod.ext rfl hcoe⟩
    have ht2 : x ∈ s2.target := by
      rw [cylSubchart_target _ hsub2]
      have hx2 := hx.2; rw [circleU2_def] at hx2
      obtain ⟨φ, hφ, hcoe⟩ := hx2
      exact ⟨(x.1, φ), ⟨trivial, hφ⟩, Prod.ext rfl hcoe⟩
    have hm1 : s1.symm x ∈ (Set.univ : Set ℝ) ×ˢ Ioo (-Real.pi) Real.pi := by
      rw [← cylSubchart_source _ hsub1]; exact s1.map_target ht1
    have hm2 : s2.symm x ∈ (Set.univ : Set ℝ) ×ˢ Ioo 0 (2 * Real.pi) := by
      rw [← cylSubchart_source _ hsub2]; exact s2.map_target ht2
    exact ⟨hm1, hm2, congrArg Prod.fst (s1.right_inv ht1), congrArg Prod.fst (s2.right_inv ht2),
      congrArg Prod.snd (s1.right_inv ht1), congrArg Prod.snd (s2.right_inv ht2)⟩
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨hm1, hm2, hf1, hf2, hc1, hc2⟩ := lifts x (circleU1_inter_circleU2.ge (Or.inl hx))
    have hphi := circleCPlus_lift_eq hm1.2 hm2.2 (hc1.trans hc2.symm) (by rwa [hc1])
    have hq : s2.symm x = s1.symm x := Prod.ext (hf2.trans hf1.symm) hphi
    change (chartAt UpperHalfPlane ((0 : ℝ), ((Real.pi : ℝ) : AddCircle (2 * Real.pi)))) x = _
    rw [hc1_def, hc2_def]; change uniformisationMap Ψ (s2.symm x) = _; rw [hq]; rfl
  · obtain ⟨hm1, hm2, hf1, hf2, hc1, hc2⟩ := lifts x (circleU1_inter_circleU2.ge (Or.inr hx))
    have hphi := circleCMinus_lift_eq hm1.2 hm2.2 (hc1.trans hc2.symm) (by rwa [hc1])
    have hq : s2.symm x = ((s1.symm x).1, (s1.symm x).2 + 2 * Real.pi) :=
      Prod.ext (hf2.trans hf1.symm) hphi
    change (chartAt UpperHalfPlane ((0 : ℝ), ((Real.pi : ℝ) : AddCircle (2 * Real.pi)))) x = _
    rw [hc1_def, hc2_def]; change uniformisationMap Ψ (s2.symm x) = _
    rw [hq, uniformisationMap_add_period Ψ hper, UpperHalfPlane.pslMk_smul]; rfl

/-- Explicit $2 \times 2$ real matrix constructor $\begin{pmatrix} a & b \\ c & d \end{pmatrix}$
with definitional entry access. -/
@[expose] def mat2H (a b c d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦ if i = 0 then (if j = 0 then a else b) else (if j = 0 then c else d)

@[simp] theorem mat2H_00 (a b c d : ℝ) : mat2H a b c d 0 0 = a := by rfl
@[simp] theorem mat2H_01 (a b c d : ℝ) : mat2H a b c d 0 1 = b := by rfl
@[simp] theorem mat2H_10 (a b c d : ℝ) : mat2H a b c d 1 0 = c := by rfl
@[simp] theorem mat2H_11 (a b c d : ℝ) : mat2H a b c d 1 1 = d := by rfl

/-! ### 2. Gauge-Theoretic Bulk Gluing and Orientation-Reversed Cusp (§5.4, `main.tex:4206–4485`) -/

/-- Gauge conjugation law between two uniformisation maps (`main.tex:4404–4405`, eq. (5.23)):
$z_{L_1}(\rho, \varphi) = \bigl(g_{\Psi_0}(\rho, \varphi)\,h_{L_0 L_1}(\rho, \varphi)\,
g_{\Psi_0}(\rho, \varphi)^{-1}\bigr) \cdot z_{L_0}(\rho, \varphi)$. -/
theorem uniformisationMap_eq_conj_fgBulkGaugeRel_smul {L₀ L₁ : ℝ → ℝ}
    (Ψ₀ : ODE.HillBasis L₀) (Ψ₁ : ODE.HillBasis L₁) (p : ℝ × ℝ) :
    uniformisationMap Ψ₁ p =
      Matrix.SpecialLinearGroup.swapConj
        (hillGaugeField Ψ₀ p * fgBulkGaugeRel Ψ₀ Ψ₁ p * (hillGaugeField Ψ₀ p)⁻¹) •
          uniformisationMap Ψ₀ p := by
  have hg : hillGaugeField Ψ₀ p * fgBulkGaugeRel Ψ₀ Ψ₁ p * (hillGaugeField Ψ₀ p)⁻¹ =
      hillGaugeField Ψ₁ p * (hillGaugeField Ψ₀ p)⁻¹ := by
    rw [fgBulkGaugeRel_def, mul_inv_cancel_left]
  rw [hg]
  exact uniformisationMap_eq_swapConj_smul Ψ₀ Ψ₁ p

/-- Orientation-reversed standard cusp connection (`main.tex:4316–4318`, eq. (5.22)):
$A_-(0) = \begin{pmatrix} \frac{1}{2}\,d\rho & 0 \\ -e^\rho\,d\varphi & -\frac{1}{2}\,d\rho
\end{pmatrix}$, obtained from $A(L_{+,0} = 0)$ by reversing the orientation of $S^1$. -/
noncomputable def fgNegCuspConn : ConnForm where
  rhoPart _ := mat2H (1 / 2) 0 0 (-(1 / 2))
  phiPart p := mat2H 0 0 (-Real.exp p.1) 0

@[simp] theorem fgNegCuspConn_rhoPart (p : ℝ × ℝ) :
    fgNegCuspConn.rhoPart p = mat2H (1 / 2) 0 0 (-(1 / 2)) := by rfl

@[simp] theorem fgNegCuspConn_phiPart (p : ℝ × ℝ) :
    fgNegCuspConn.phiPart p = mat2H 0 0 (-Real.exp p.1) 0 := by rfl

/-- Zero curvature (flatness) of the orientation-reversed cusp connection `fgNegCuspConn`. -/
theorem fgNegCuspConn_curvature_eq_zero : fgNegCuspConn.curvature = 0 := by
  ext p i j
  have hrho : partialRho fgNegCuspConn.phiPart p = mat2H 0 0 (-Real.exp p.1) 0 := by
    rw [partialRho_def]
    have hfun : (fun r : ℝ ↦ fgNegCuspConn.phiPart (r, p.2)) =
        fun r ↦ (-Real.exp r) • mat2H 0 0 1 0 :=
      funext fun r ↦ by ext i' j'; fin_cases i' <;> fin_cases j' <;> simp [fgNegCuspConn_phiPart]
    rw [hfun]
    have hd : HasDerivAt (fun r : ℝ ↦ (-Real.exp r) • mat2H 0 0 1 0)
        ((-Real.exp p.1) • mat2H 0 0 1 0) p.1 :=
      (Real.hasDerivAt_exp p.1).neg.smul_const (mat2H 0 0 1 0)
    rw [hd.deriv]
    ext i' j'; fin_cases i' <;> fin_cases j' <;> simp
  have hphi : partialPhi fgNegCuspConn.rhoPart p = 0 := by
    rw [partialPhi_def]
    have hd : HasDerivAt (fun φ : ℝ ↦ fgNegCuspConn.rhoPart (p.1, φ)) 0 p.2 :=
      hasDerivAt_const p.2 _
    exact hd.deriv
  simp only [ConnForm.curvature_def, Pi.zero_apply, Matrix.zero_apply, Matrix.add_apply,
    Matrix.sub_apply]
  rw [hrho, hphi]
  fin_cases i <;> fin_cases j
  · simp [fgNegCuspConn_rhoPart, fgNegCuspConn_phiPart, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [fgNegCuspConn_rhoPart, fgNegCuspConn_phiPart, Matrix.mul_apply, Fin.sum_univ_two]
  · simp [fgNegCuspConn_rhoPart, fgNegCuspConn_phiPart, Matrix.mul_apply, Fin.sum_univ_two]; ring
  · simp [fgNegCuspConn_rhoPart, fgNegCuspConn_phiPart, Matrix.mul_apply, Fin.sum_univ_two]

/-- Pure-gauge $\mathrm{SL}(2,\mathbb{R})$ field $g_-(0)(\rho, \varphi) =
\begin{pmatrix} \sqrt{2\pi}\,e^{\rho/2} & 0 \\ -\frac{\varphi}{\sqrt{2\pi}}\,e^{\rho/2} &
\frac{1}{\sqrt{2\pi}}\,e^{-\rho/2} \end{pmatrix}$ generating `fgNegCuspConn` with holonomy
$M_- = M_+^{-1} = \mathtt{parabolicLowerModel}(-1)$. -/
noncomputable def negCuspGaugeField (p : ℝ × ℝ) : SL(2, ℝ) :=
  ⟨mat2H (Real.sqrt (2 * Real.pi) * Real.exp (p.1 / 2)) 0
      (-p.2 / Real.sqrt (2 * Real.pi) * Real.exp (p.1 / 2))
      (Real.exp (-(p.1 / 2)) / Real.sqrt (2 * Real.pi)), by
    rw [Matrix.det_fin_two]
    simp only [mat2H_00, mat2H_01, mat2H_10, mat2H_11, zero_mul, sub_zero]
    have hsqrt : Real.sqrt (2 * Real.pi) ≠ 0 := Real.sqrt_ne_zero'.mpr Real.two_pi_pos
    have hexp : Real.exp (p.1 / 2) * Real.exp (-(p.1 / 2)) = 1 := by rw [← Real.exp_add]; simp
    calc
      Real.sqrt (2 * Real.pi) * Real.exp (p.1 / 2) *
          (Real.exp (-(p.1 / 2)) / Real.sqrt (2 * Real.pi))
        = (Real.sqrt (2 * Real.pi) / Real.sqrt (2 * Real.pi)) *
            (Real.exp (p.1 / 2) * Real.exp (-(p.1 / 2))) := by ring
      _ = 1 := by rw [div_self hsqrt, hexp, one_mul]⟩

@[simp] theorem negCuspGaugeField_00 (p : ℝ × ℝ) :
    negCuspGaugeField p 0 0 = Real.sqrt (2 * Real.pi) * Real.exp (p.1 / 2) := by rfl
@[simp] theorem negCuspGaugeField_01 (p : ℝ × ℝ) :
    negCuspGaugeField p 0 1 = 0 := by rfl
@[simp] theorem negCuspGaugeField_10 (p : ℝ × ℝ) :
    negCuspGaugeField p 1 0 = -p.2 / Real.sqrt (2 * Real.pi) * Real.exp (p.1 / 2) := by rfl
@[simp] theorem negCuspGaugeField_11 (p : ℝ × ℝ) :
    negCuspGaugeField p 1 1 = Real.exp (-(p.1 / 2)) / Real.sqrt (2 * Real.pi) := by rfl

private lemma coe_inv_negCuspGaugeField (p : ℝ × ℝ) :
    (((negCuspGaugeField p)⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
      mat2H (Real.exp (-(p.1 / 2)) / Real.sqrt (2 * Real.pi)) 0
        (p.2 / Real.sqrt (2 * Real.pi) * Real.exp (p.1 / 2))
        (Real.sqrt (2 * Real.pi) * Real.exp (p.1 / 2)) := by
  have hsqrt : Real.sqrt (2 * Real.pi) ≠ 0 := Real.sqrt_ne_zero'.mpr Real.two_pi_pos
  have hexp : Real.exp (p.1 / 2) * Real.exp (-(p.1 / 2)) = 1 := by rw [← Real.exp_add]; simp
  have hexp' : Real.exp (-(p.1 / 2)) * Real.exp (p.1 / 2) = 1 := by rw [← Real.exp_add]; simp
  have hmul : (negCuspGaugeField p : Matrix (Fin 2) (Fin 2) ℝ) *
      mat2H (Real.exp (-(p.1 / 2)) / Real.sqrt (2 * Real.pi)) 0
        (p.2 / Real.sqrt (2 * Real.pi) * Real.exp (p.1 / 2))
        (Real.sqrt (2 * Real.pi) * Real.exp (p.1 / 2)) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
      field_simp [hsqrt]; exact hexp
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
      field_simp [hsqrt]; linear_combination p.2 * hexp' - p.2 * hexp
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
      field_simp [hsqrt]; exact hexp'
  have hcoe : (((negCuspGaugeField p)⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *
      (negCuspGaugeField p : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
  calc
    (((negCuspGaugeField p)⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ)
      = (((negCuspGaugeField p)⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *
          ((negCuspGaugeField p : Matrix (Fin 2) (Fin 2) ℝ) *
            mat2H (Real.exp (-(p.1 / 2)) / Real.sqrt (2 * Real.pi)) 0
              (p.2 / Real.sqrt (2 * Real.pi) * Real.exp (p.1 / 2))
              (Real.sqrt (2 * Real.pi) * Real.exp (p.1 / 2))) := by rw [hmul, mul_one]
    _ = ((((negCuspGaugeField p)⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *
          (negCuspGaugeField p : Matrix (Fin 2) (Fin 2) ℝ)) *
          mat2H (Real.exp (-(p.1 / 2)) / Real.sqrt (2 * Real.pi)) 0
            (p.2 / Real.sqrt (2 * Real.pi) * Real.exp (p.1 / 2))
            (Real.sqrt (2 * Real.pi) * Real.exp (p.1 / 2)) := (Matrix.mul_assoc _ _ _).symm
    _ = mat2H (Real.exp (-(p.1 / 2)) / Real.sqrt (2 * Real.pi)) 0
          (p.2 / Real.sqrt (2 * Real.pi) * Real.exp (p.1 / 2))
          (Real.sqrt (2 * Real.pi) * Real.exp (p.1 / 2)) := by rw [hcoe, one_mul]

/-- `negCuspGaugeField` satisfies the Maurer–Cartan equation
$g_-(0)^{-1} dg_-(0) = A_-(0) = \mathtt{fgNegCuspConn}$. -/
theorem pureGauge_negCuspGaugeField :
    ConnForm.pureGauge negCuspGaugeField = fgNegCuspConn := by
  have hsqrt : Real.sqrt (2 * Real.pi) ≠ 0 := Real.sqrt_ne_zero'.mpr Real.two_pi_pos
  ext p i j
  · have hd1 : HasDerivAt (fun r : ℝ ↦ Real.exp (r / 2))
        ((1 / 2 : ℝ) * Real.exp (p.1 / 2)) p.1 :=
      (((hasDerivAt_id' p.1).div_const 2).exp).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun r : ℝ ↦ Real.exp (-(r / 2)))
        (-(1 / 2 : ℝ) * Real.exp (-(p.1 / 2))) p.1 := by
      have hfun : (fun r : ℝ ↦ Real.exp (-(r / 2))) = fun r ↦ Real.exp (-(1 / 2 : ℝ) * r) :=
        funext fun r ↦ by ring_nf
      rw [hfun]
      exact (((hasDerivAt_id' p.1).const_mul (-(1 / 2 : ℝ))).exp).congr_deriv (by ring_nf)
    let M1 : Matrix (Fin 2) (Fin 2) ℝ :=
      mat2H (Real.sqrt (2 * Real.pi)) 0 (-p.2 / Real.sqrt (2 * Real.pi)) 0
    let M2 : Matrix (Fin 2) (Fin 2) ℝ := mat2H 0 0 0 (1 / Real.sqrt (2 * Real.pi))
    have hfun : (fun r : ℝ ↦ (negCuspGaugeField (r, p.2) : Matrix (Fin 2) (Fin 2) ℝ)) =
        fun r ↦ Real.exp (r / 2) • M1 + Real.exp (-(r / 2)) • M2 :=
      funext fun r ↦ by
        ext a b; fin_cases a <;> fin_cases b
        · simp [M1, M2, negCuspGaugeField_00]; ring
        · simp [M1, M2, negCuspGaugeField_01]
        · simp [M1, M2, negCuspGaugeField_10]; ring
        · simp [M1, M2, negCuspGaugeField_11]; ring
    have hder : partialRho (fun q ↦ (negCuspGaugeField q : Matrix (Fin 2) (Fin 2) ℝ)) p =
        ((1 / 2 : ℝ) * Real.exp (p.1 / 2)) • M1 +
          (-(1 / 2 : ℝ) * Real.exp (-(p.1 / 2))) • M2 := by
      rw [partialRho_def, hfun]
      exact ((hd1.smul_const M1).add (hd2.smul_const M2)).deriv
    simp only [ConnForm.pureGauge_rhoPart, fgNegCuspConn_rhoPart]
    rw [hder, coe_inv_negCuspGaugeField]
    fin_cases i <;> fin_cases j
    · simp [Matrix.mul_apply, Fin.sum_univ_two, M1, M2]
      field_simp [hsqrt]; rw [← Real.exp_add]; simp
    · simp [Matrix.mul_apply, Fin.sum_univ_two, M1, M2]
    · simp [Matrix.mul_apply, Fin.sum_univ_two, M1, M2]
      field_simp [hsqrt]; ring
    · simp [Matrix.mul_apply, Fin.sum_univ_two, M1, M2]
      field_simp [hsqrt]; rw [← Real.exp_add]; simp
  · let M3 : Matrix (Fin 2) (Fin 2) ℝ :=
      mat2H 0 0 (-Real.exp (p.1 / 2) / Real.sqrt (2 * Real.pi)) 0
    let M4 : Matrix (Fin 2) (Fin 2) ℝ :=
      mat2H (Real.sqrt (2 * Real.pi) * Real.exp (p.1 / 2)) 0 0
        (Real.exp (-(p.1 / 2)) / Real.sqrt (2 * Real.pi))
    have hfun : (fun φ : ℝ ↦ (negCuspGaugeField (p.1, φ) : Matrix (Fin 2) (Fin 2) ℝ)) =
        fun φ ↦ φ • M3 + M4 :=
      funext fun φ ↦ by
        ext a b; fin_cases a <;> fin_cases b
        · simp [M3, M4, negCuspGaugeField_00]
        · simp [M3, M4, negCuspGaugeField_01]
        · simp [M3, M4, negCuspGaugeField_10]; ring
        · simp [M3, M4, negCuspGaugeField_11]
    have hder : partialPhi (fun q ↦ (negCuspGaugeField q : Matrix (Fin 2) (Fin 2) ℝ)) p = M3 := by
      rw [partialPhi_def, hfun]
      have hd := ((hasDerivAt_id' p.2).smul_const M3).add (hasDerivAt_const p.2 M4)
      simpa using hd.deriv
    simp only [ConnForm.pureGauge_phiPart, fgNegCuspConn_phiPart]
    rw [hder, coe_inv_negCuspGaugeField]
    have hexp : Real.exp (p.1 / 2) ^ 2 = Real.exp p.1 := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    fin_cases i <;> fin_cases j
    · simp [Matrix.mul_apply, Fin.sum_univ_two, M3]
    · simp [Matrix.mul_apply, Fin.sum_univ_two, M3]
    · simp [Matrix.mul_apply, Fin.sum_univ_two, M3]
      field_simp [hsqrt]; rw [hexp]
    · simp [Matrix.mul_apply, Fin.sum_univ_two, M3]

/-- Large gauge transformation $h_{-}(p) = g_-(0)(p)^{-1} g_{\Psi_{-,1}}(p)$ gluing the
orientation-reversed cusp connection `fgNegCuspConn` to the exotic cusp connection
$A(L_{-,1})$ (`main.tex:4308–4322`). -/
noncomputable def fgNegCuspRel (t : ℝ) (hst : -(Real.pi * (1 : ℕ)) < (-1 : ℝ) * t)
    (p : ℝ × ℝ) : SL(2, ℝ) :=
  (negCuspGaugeField p)⁻¹ * hillGaugeField (exoticParBasis (-1) t 1 le_rfl hst) p

theorem fgNegCuspRel_def (t : ℝ) (hst : -(Real.pi * (1 : ℕ)) < (-1 : ℝ) * t) (p : ℝ × ℝ) :
    fgNegCuspRel t hst p =
      (negCuspGaugeField p)⁻¹ * hillGaugeField (exoticParBasis (-1) t 1 le_rfl hst) p := by rfl

/-- Gauge-transformation gluing identity $A_-(0)^{h_-} = A(L_{-,1})$ (`main.tex:4319–4321`). -/
theorem gaugeTransform_fgNegCuspConn (t : ℝ) (hst : -(Real.pi * (1 : ℕ)) < (-1 : ℝ) * t) :
    fgNegCuspConn.gaugeTransform (fgNegCuspRel t hst) =
      fgConn (exoticParPotDeformed (-1) t 1) := by
  have dfst : ∀ q : ℝ × ℝ, DifferentiableAt ℝ (fun x : ℝ × ℝ ↦ x.1) q :=
    fun _ ↦ differentiableAt_fst
  have dsnd : ∀ q : ℝ × ℝ, DifferentiableAt ℝ (fun x : ℝ × ℝ ↦ x.2) q :=
    fun _ ↦ differentiableAt_snd
  have hexp_half : ∀ q : ℝ × ℝ, DifferentiableAt ℝ (fun x : ℝ × ℝ ↦ Real.exp (x.1 / 2)) q :=
    fun q ↦ ((hasDerivAt_id' q.1).div_const (2 : ℝ)).exp.differentiableAt.comp q (dfst q)
  have hexp_nhalf : ∀ q : ℝ × ℝ, DifferentiableAt ℝ (fun x : ℝ × ℝ ↦ Real.exp (-(x.1 / 2))) q :=
    fun q ↦ ((hasDerivAt_id' q.1).div_const (2 : ℝ)).neg.exp.differentiableAt.comp q (dfst q)
  have hg1 : Differentiable ℝ (fun q : ℝ × ℝ ↦
      (negCuspGaugeField q : Matrix (Fin 2) (Fin 2) ℝ)) := by
    intro q
    have h00 : DifferentiableAt ℝ (fun x : ℝ × ℝ ↦
        Real.sqrt (2 * Real.pi) * Real.exp (x.1 / 2)) q :=
      (hexp_half q).const_mul (Real.sqrt (2 * Real.pi))
    have h10 : DifferentiableAt ℝ (fun x : ℝ × ℝ ↦
        -x.2 / Real.sqrt (2 * Real.pi) * Real.exp (x.1 / 2)) q :=
      (((dsnd q).neg.mul_const (Real.sqrt (2 * Real.pi))⁻¹).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x ↦ div_eq_mul_inv _ _)).mul (hexp_half q)
    have h11 : DifferentiableAt ℝ (fun x : ℝ × ℝ ↦
        Real.exp (-(x.1 / 2)) / Real.sqrt (2 * Real.pi)) q :=
      ((hexp_nhalf q).mul_const (Real.sqrt (2 * Real.pi))⁻¹).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun x ↦ div_eq_mul_inv _ _)
    refine differentiableAt_pi.mpr fun i ↦ differentiableAt_pi.mpr fun j ↦ ?_
    fin_cases i <;> fin_cases j
    · simpa [negCuspGaugeField_00] using h00
    · simp [negCuspGaugeField_01]
    · simpa [negCuspGaugeField_10] using h10
    · simpa [negCuspGaugeField_11] using h11
  have hg2 : Differentiable ℝ (fun q : ℝ × ℝ ↦
      (hillGaugeField (exoticParBasis (-1) t 1 le_rfl hst) q : Matrix (Fin 2) (Fin 2) ℝ)) := by
    let Ψ := exoticParBasis (-1) t 1 le_rfl hst
    intro q
    have hψ1 : DifferentiableAt ℝ (fun x : ℝ × ℝ ↦ Ψ.ψ₁ x.2) q :=
      (Ψ.contDiff_ψ₁.differentiable (by simp)).differentiableAt.comp q (dsnd q)
    have hdψ1 : DifferentiableAt ℝ (fun x : ℝ × ℝ ↦ deriv Ψ.ψ₁ x.2) q :=
      ((contDiff_infty_iff_deriv.mp Ψ.contDiff_ψ₁).2.differentiable
        (by simp)).differentiableAt.comp q (dsnd q)
    have hψ2 : DifferentiableAt ℝ (fun x : ℝ × ℝ ↦ Ψ.ψ₂ x.2) q :=
      (Ψ.contDiff_ψ₂.differentiable (by simp)).differentiableAt.comp q (dsnd q)
    have hdψ2 : DifferentiableAt ℝ (fun x : ℝ × ℝ ↦ deriv Ψ.ψ₂ x.2) q :=
      ((contDiff_infty_iff_deriv.mp Ψ.contDiff_ψ₂).2.differentiable
        (by simp)).differentiableAt.comp q (dsnd q)
    have h00 : DifferentiableAt ℝ (fun x : ℝ × ℝ ↦ Real.exp (x.1 / 2) * Ψ.ψ₁ x.2) q :=
      (hexp_half q).mul hψ1
    have h01 : DifferentiableAt ℝ (fun x : ℝ × ℝ ↦ Real.exp (-(x.1 / 2)) * deriv Ψ.ψ₁ x.2) q :=
      (hexp_nhalf q).mul hdψ1
    have h10 : DifferentiableAt ℝ (fun x : ℝ × ℝ ↦ Real.exp (x.1 / 2) * Ψ.ψ₂ x.2) q :=
      (hexp_half q).mul hψ2
    have h11 : DifferentiableAt ℝ (fun x : ℝ × ℝ ↦ Real.exp (-(x.1 / 2)) * deriv Ψ.ψ₂ x.2) q :=
      (hexp_nhalf q).mul hdψ2
    refine differentiableAt_pi.mpr fun i ↦ differentiableAt_pi.mpr fun j ↦ ?_
    fin_cases i <;> fin_cases j
    · simpa [hillGaugeField_00, Ψ] using h00
    · simpa [hillGaugeField_01, Ψ] using h01
    · simpa [hillGaugeField_10, Ψ] using h10
    · simpa [hillGaugeField_11, Ψ] using h11
  have hh : Differentiable ℝ (fun q : ℝ × ℝ ↦
      (fgNegCuspRel t hst q : Matrix (Fin 2) (Fin 2) ℝ)) := by
    intro q
    have hinv : DifferentiableAt ℝ (fun x : ℝ × ℝ ↦
        (((negCuspGaugeField x)⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ)) q := by
      have h00 : DifferentiableAt ℝ (fun x : ℝ × ℝ ↦
          Real.exp (-(x.1 / 2)) / Real.sqrt (2 * Real.pi)) q :=
        ((hexp_nhalf q).mul_const (Real.sqrt (2 * Real.pi))⁻¹).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun x ↦ div_eq_mul_inv _ _)
      have h10 : DifferentiableAt ℝ (fun x : ℝ × ℝ ↦
          x.2 / Real.sqrt (2 * Real.pi) * Real.exp (x.1 / 2)) q :=
        (((dsnd q).mul_const (Real.sqrt (2 * Real.pi))⁻¹).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun x ↦ div_eq_mul_inv _ _)).mul (hexp_half q)
      have h11 : DifferentiableAt ℝ (fun x : ℝ × ℝ ↦
          Real.sqrt (2 * Real.pi) * Real.exp (x.1 / 2)) q :=
        (hexp_half q).const_mul (Real.sqrt (2 * Real.pi))
      refine differentiableAt_pi.mpr fun i ↦ differentiableAt_pi.mpr fun j ↦ ?_
      simp only [coe_inv_negCuspGaugeField]
      fin_cases i <;> fin_cases j
      · simpa using h00
      · simp
      · simpa using h10
      · simpa using h11
    have hmul : (fun x : ℝ × ℝ ↦ (fgNegCuspRel t hst x : Matrix (Fin 2) (Fin 2) ℝ)) =
        fun x ↦ (((negCuspGaugeField x)⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *
          (hillGaugeField (exoticParBasis (-1) t 1 le_rfl hst) x : Matrix (Fin 2) (Fin 2) ℝ) :=
      funext fun x ↦ Matrix.SpecialLinearGroup.coe_mul _ _
    rw [hmul]; exact DifferentiableAt.mul hinv (hg2 q)
  rw [← pureGauge_negCuspGaugeField, pureGauge_gaugeTransform_eq hg1 hh,
    show (fun p ↦ negCuspGaugeField p * fgNegCuspRel t hst p) =
      hillGaugeField (exoticParBasis (-1) t 1 le_rfl hst) from
      funext fun p ↦ by rw [fgNegCuspRel_def, mul_inv_cancel_left],
    pureGauge_hillGaugeField]

/-- For $t = 1$ (the canonical exotic cusp parameter for $L_{-,1}$), shifting $\varphi \mapsto
\varphi + 2\pi$ leaves the gluing gauge transformation `fgNegCuspRel 1` $2\pi$-periodic in
$\mathrm{PSL}(2,\mathbb{R})$ (`main.tex:4314–4322`, eq. (3.57)), since `negCuspGaugeField` and
`exoticParBasis (-1) 1 1` have matching $\mathrm{PSL}(2,\mathbb{R})$ parabolic monodromy
$[\mathtt{parabolicLowerModel}(-1)]$. -/
theorem psl_fgNegCuspRel_add_period
    (hst : -(Real.pi * (1 : ℕ)) < (-1 : ℝ) * 1) (p : ℝ × ℝ) :
    ((fgNegCuspRel 1 hst (p.1, p.2 + 2 * Real.pi) : SL(2, ℝ)) : PSL(2, ℝ)) =
      ((fgNegCuspRel 1 hst p : SL(2, ℝ)) : PSL(2, ℝ)) := by
  have hneg_step : negCuspGaugeField (p.1, p.2 + 2 * Real.pi) =
      parabolicLowerModel (-1) * negCuspGaugeField p := by
    ext i j
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    have hsqrt : Real.sqrt (2 * Real.pi) ≠ 0 := Real.sqrt_ne_zero'.mpr Real.two_pi_pos
    fin_cases i <;> fin_cases j <;> simp [negCuspGaugeField_00, negCuspGaugeField_01,
      negCuspGaugeField_10, negCuspGaugeField_11]
    field_simp [hsqrt]
    rw [show (Real.sqrt 2) ^ 2 = 2 by norm_num, Real.sq_sqrt Real.pi_pos.le]
  have hhill_step : hillGaugeField (exoticParBasis (-1) 1 1 le_rfl hst)
      (p.1, p.2 + 2 * Real.pi) =
      ((-1 : SL(2, ℝ)) * parabolicLowerModel (-1)) *
        hillGaugeField (exoticParBasis (-1) 1 1 le_rfl hst) p := by
    rw [hillGaugeField_add_period _ (periodic_exoticParPotDeformed (-1) 1 1),
      monodromyMatrix_exoticParBasis]
    simp [pow_one]
  rw [fgNegCuspRel_def, fgNegCuspRel_def, hneg_step, hhill_step, _root_.mul_inv_rev]
  simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv,
    show ((-1 : SL(2, ℝ)) : PSL(2, ℝ)) = 1 by simp, one_mul, mul_assoc]
  rw [← mul_assoc ((parabolicLowerModel (-1) : SL(2, ℝ)) : PSL(2, ℝ))⁻¹
      ((parabolicLowerModel (-1) : SL(2, ℝ)) : PSL(2, ℝ)), inv_mul_cancel, one_mul]

/-! ### 3. Outlook: Eddington–Finkelstein (EF) Lorentzian Metric Erratum (§5.6,
  `main.tex:4636–4650`) -/

/-- Lorentzian Eddington–Finkelstein (EF) metric $ds^2_{\mathrm{EF}}(L) =
(r^2 - L(\varphi))\,d\varphi^2 + 2\,dr\,d\varphi$ (`main.tex:4644`, eq. (5.26)). -/
def efMetric (L : ℝ → ℝ) (p : ℝ × ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  mat2H 0 1 1 (p.1 ^ 2 - L p.2)

@[simp] theorem efMetric_00 (L : ℝ → ℝ) (p : ℝ × ℝ) : efMetric L p 0 0 = 0 := by rfl
@[simp] theorem efMetric_01 (L : ℝ → ℝ) (p : ℝ × ℝ) : efMetric L p 0 1 = 1 := by rfl
@[simp] theorem efMetric_10 (L : ℝ → ℝ) (p : ℝ × ℝ) : efMetric L p 1 0 = 1 := by rfl
@[simp] theorem efMetric_11 (L : ℝ → ℝ) (p : ℝ × ℝ) :
    efMetric L p 1 1 = p.1 ^ 2 - L p.2 := by rfl

/-- Unique EF-gauge-preserving bulk extension $\tilde f_{\mathrm{EF}}(r, \varphi) =
\bigl(\frac{r}{f'(\varphi)} + \frac{f''(\varphi)}{f'(\varphi)^2},\, f(\varphi)\bigr)$ of a
boundary circle diffeomorphism $f \in \mathrm{Diff}^+(S^1)$ (`main.tex:4646–4648`). -/
noncomputable def efPullback (f : ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 / deriv f p.2 + iteratedDeriv 2 f p.2 / deriv f p.2 ^ 2, f p.2)

theorem efPullback_def (f : ℝ → ℝ) (p : ℝ × ℝ) :
    efPullback f p = (p.1 / deriv f p.2 + iteratedDeriv 2 f p.2 / deriv f p.2 ^ 2, f p.2) := by rfl

/-- Exact pullback of `efMetric L` under `efPullback f` (sharp repair of `main.tex:4648`):
$\tilde f_{\mathrm{EF}}^* ds^2_{\mathrm{EF}}(L) =
ds^2_{\mathrm{EF}}\bigl(f'^2 L(f) - 2\,\mathrm{Sch}(f)\bigr) = ds^2_{\mathrm{EF}}(f \star_{-2} L)$,
transforming in the Virasoro coadjoint representation at central charge $c = -2$ ($t = -24$)
rather than the Euclidean FG value $c = 1/2$ ($t = 6$). -/
theorem metricPullback_efMetric_eq (L : ℝ → ℝ) (f : Dynamics.CircleDiffLift (2 * Real.pi))
    (p : ℝ × ℝ) :
    metricPullback (efPullback f) (efMetric L) p =
      efMetric (Dynamics.virasoroCoadjointAction (-2) f L) p := by
  have hd : deriv f p.2 ≠ 0 := (f.deriv_pos p.2).ne'
  have hr0_r : partialRho (fun q ↦ (efPullback f q).1) p = (deriv f p.2)⁻¹ := by
    rw [partialRho_def]
    exact ((((hasDerivAt_id' p.1).div_const (deriv f p.2)).add_const
      (iteratedDeriv 2 f p.2 / deriv f p.2 ^ 2)).congr_deriv (by ring)).deriv
  have hr0_p : partialPhi (fun q ↦ (efPullback f q).1) p =
      -p.1 * iteratedDeriv 2 f p.2 / deriv f p.2 ^ 2 +
        (iteratedDeriv 3 f p.2 * deriv f p.2 - 2 * iteratedDeriv 2 f p.2 ^ 2) /
          deriv f p.2 ^ 3 := by
    rw [partialPhi_def]
    have hd1 : HasDerivAt (deriv f) (iteratedDeriv 2 f p.2) p.2 :=
      hasDerivAt_deriv_infty f.contDiff p.2
    have hd2 : HasDerivAt (iteratedDeriv 2 f) (iteratedDeriv 3 f p.2) p.2 := by
      have hcd2 : ContDiff ℝ ∞ (iteratedDeriv 2 f) := by
        rw [show iteratedDeriv 2 f = deriv (deriv f) from funext fun _ ↦ by
          simp [iteratedDeriv_succ, iteratedDeriv_zero]]
        exact (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp f.contDiff).2).2
      simpa [iteratedDeriv_succ] using hasDerivAt_infty hcd2 p.2
    have h1 : HasDerivAt (fun φ ↦ p.1 / deriv f φ)
        (-p.1 * iteratedDeriv 2 f p.2 / deriv f p.2 ^ 2) p.2 := by
      refine ((hasDerivAt_const p.2 p.1).div hd1 hd).congr_deriv ?_; ring
    have h2 : HasDerivAt (fun φ ↦ iteratedDeriv 2 f φ / deriv f φ ^ 2)
        ((iteratedDeriv 3 f p.2 * deriv f p.2 - 2 * iteratedDeriv 2 f p.2 ^ 2) /
          deriv f p.2 ^ 3) p.2 := by
      have hpow : HasDerivAt (fun φ ↦ deriv f φ ^ 2)
        (2 * deriv f p.2 * iteratedDeriv 2 f p.2) p.2 :=
        (hd1.pow 2).congr_deriv (by ring)
      refine (hd2.div hpow (pow_ne_zero 2 hd)).congr_deriv ?_
      field_simp [hd]
    exact (h1.add h2).deriv
  have hp0_r : partialRho (fun q ↦ (efPullback f q).2) p = 0 := by
    rw [partialRho_def]; exact (hasDerivAt_const p.1 (f p.2)).deriv
  have hp0_p : partialPhi (fun q ↦ (efPullback f q).2) p = deriv f p.2 := by
    rw [partialPhi_def]; exact (hasDerivAt_infty f.contDiff p.2).deriv
  have h00 : metricPullback (efPullback f) (efMetric L) p 0 0 =
      efMetric (Dynamics.virasoroCoadjointAction (-2) f L) p 0 0 := by
    simp only [metricPullback_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, hr0_r, hr0_p, hp0_r, hp0_p,
      efMetric_00, efMetric_01, efMetric_10, efMetric_11]
    ring
  have h01 : metricPullback (efPullback f) (efMetric L) p 0 1 =
      efMetric (Dynamics.virasoroCoadjointAction (-2) f L) p 0 1 := by
    simp only [metricPullback_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, hr0_r, hr0_p, hp0_r, hp0_p,
      efMetric_00, efMetric_01, efMetric_10, efMetric_11]
    field_simp [hd]; ring
  have h10 : metricPullback (efPullback f) (efMetric L) p 1 0 =
      efMetric (Dynamics.virasoroCoadjointAction (-2) f L) p 1 0 := by
    simp only [metricPullback_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, hr0_r, hr0_p, hp0_r, hp0_p,
      efMetric_00, efMetric_01, efMetric_10, efMetric_11]
    field_simp [hd]; ring
  have h11 : metricPullback (efPullback f) (efMetric L) p 1 1 =
      efMetric (Dynamics.virasoroCoadjointAction (-2) f L) p 1 1 := by
    simp only [metricPullback_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, hr0_r, hr0_p, hp0_r, hp0_p,
      efMetric_00, efMetric_01, efMetric_10, efMetric_11]
    simp only [efPullback_def, Dynamics.virasoroCoadjointAction_apply, Dynamics.schwarzian_def]
    field_simp [hd]; ring
  ext i j
  fin_cases i <;> fin_cases j
  · exact h00
  · exact h01
  · exact h10
  · exact h11

/-- **Erratum counterexample for §5.6 eq. (5.26) (`main.tex:4644–4648`)**: for $L = 0$,
$f = \mathtt{sinHalfDiffLift}$, and $p = (0, 0)$, the EF-gauge-preserving pullback gives
$g_{\varphi\varphi} = 2\,\mathrm{Sch}(f)(0) = 1$, whereas $ds^2_{\mathrm{EF}}(0^f)$ gives
$g_{\varphi\varphi} = -\frac{1}{2}\mathrm{Sch}(f)(0) = -\frac{1}{4}$. -/
theorem erratum_efMetric_counterexample :
    metricPullback (efPullback Dynamics.sinHalfDiffLift) (efMetric (fun _ ↦ 0)) (0, 0) 1 1 ≠
      efMetric (virasoroAct Dynamics.sinHalfDiffLift (fun _ ↦ 0)) (0, 0) 1 1 := by
  rw [metricPullback_efMetric_eq, efMetric_11, efMetric_11,
    Dynamics.virasoroCoadjointAction_apply, virasoroAct_apply,
    Dynamics.schwarzian_sinHalfDiffLift_zero]
  norm_num

/-- Negation of the literal §5.6 claim $\tilde f_{\mathrm{EF}}^* ds^2_{\mathrm{EF}}(L) =
ds^2_{\mathrm{EF}}(L^f)$ at $c = 1/2$ (`main.tex:4648`). -/
theorem not_metricPullback_efMetric_virasoroAct :
    ¬ ∀ (L : ℝ → ℝ) (f : Dynamics.CircleDiffLift (2 * Real.pi)) (p : ℝ × ℝ),
      metricPullback (efPullback f) (efMetric L) p = efMetric (virasoroAct f L) p :=
  fun h ↦ erratum_efMetric_counterexample
    (congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 1)
      (h (fun _ ↦ 0) Dynamics.sinHalfDiffLift (0, 0)))

/-- **No bulk diffeomorphism preserves the EF gauge and implements $ds^2_{\mathrm{EF}}(L) \mapsto
ds^2_{\mathrm{EF}}(L^f)$**: if $\tilde f(r, \varphi) = (r_0(r, \varphi), f(\varphi))$ pulls back
$ds^2_{\mathrm{EF}}(L)$ to $ds^2_{\mathrm{EF}}(L^f)$ for all $r \in \mathbb{R}$ and
$f = \mathtt{sinHalfDiffLift}$, the gauge equations $g_{r\varphi} = 1$ and
$\partial_r g_{\varphi\varphi} = 0$ force $\tilde f = \tilde f_{\mathrm{EF}}$, contradicting
`erratum_efMetric_counterexample`. -/
theorem not_exists_efGaugePreserving_pullback :
    ¬ ∃ r₀ : ℝ × ℝ → ℝ,
      ContDiff ℝ 2 r₀ ∧
      ∀ p : ℝ × ℝ,
        metricPullback (fun q ↦ (r₀ q, Dynamics.sinHalfDiffLift q.2))
          (efMetric (fun _ ↦ 0)) p =
        efMetric (virasoroAct Dynamics.sinHalfDiffLift (fun _ ↦ 0)) p := by
  rintro ⟨r₀, hr₀_cd, hpull⟩
  let f := Dynamics.sinHalfDiffLift
  have hd : ∀ φ : ℝ, deriv f φ ≠ 0 := fun φ ↦ (f.deriv_pos φ).ne'
  have hr₀_r_deriv : ∀ p : ℝ × ℝ, HasDerivAt (fun r ↦ r₀ (r, p.2)) ((deriv f p.2)⁻¹) p.1 :=
    fun p ↦ by
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) (hpull p)
    simp only [metricPullback_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, efMetric_00, efMetric_01,
      efMetric_10, efMetric_11] at h01
    have hp0_r : partialRho (fun q : ℝ × ℝ ↦ f q.2) p = 0 := by
      rw [partialRho_def]; exact (hasDerivAt_const p.1 (f p.2)).deriv
    have hp0_p : partialPhi (fun q : ℝ × ℝ ↦ f q.2) p = deriv f p.2 := by
      rw [partialPhi_def]
    rw [hp0_r, hp0_p] at h01
    have hpr : partialRho r₀ p = (deriv f p.2)⁻¹ :=
      eq_inv_of_mul_eq_one_left (by linarith)
    rw [partialRho_def] at hpr
    have hdiff : DifferentiableAt ℝ (fun r ↦ r₀ (r, p.2)) p.1 :=
      ((hr₀_cd.differentiable (by decide)).comp
        (differentiable_id.prodMk (differentiable_const p.2))).differentiableAt
    exact hpr ▸ hdiff.hasDerivAt
  have hr₀_lin : ∀ r φ : ℝ, r₀ (r, φ) = r / deriv f φ + r₀ (0, φ) := fun r φ ↦ by
    have hlin : ∀ t : ℝ, HasDerivAt (fun s ↦ r₀ (s, φ) - s / deriv f φ) 0 t := fun t ↦ by
      refine ((hr₀_r_deriv (t, φ)).sub ((hasDerivAt_id' t).div_const (deriv f φ))).congr_deriv ?_
      ring
    have hconst := is_const_of_deriv_eq_zero
      (fun t ↦ (hlin t).differentiableAt) (fun t ↦ (hlin t).deriv) r 0
    simp only [zero_div, sub_zero] at hconst; linarith
  let b : ℝ → ℝ := fun φ ↦ r₀ (0, φ)
  have hb_cd : ContDiff ℝ 2 b := hr₀_cd.comp (contDiff_const.prodMk contDiff_id)
  have hb_deriv : ∀ φ : ℝ, HasDerivAt b (deriv b φ) φ := fun φ ↦
    ((hb_cd.differentiable (by decide)).differentiableAt).hasDerivAt
  have hb_eq : ∀ φ : ℝ, b φ = iteratedDeriv 2 f φ / deriv f φ ^ 2 := fun φ ↦ by
    have h1 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 1) (hpull (1, φ))
    have h0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 1) (hpull (0, φ))
    have hp0_p : partialPhi (fun q : ℝ × ℝ ↦ f q.2) (1, φ) = deriv f φ := by
      rw [partialPhi_def]
    have hp0_p0 : partialPhi (fun q : ℝ × ℝ ↦ f q.2) (0, φ) = deriv f φ := by
      rw [partialPhi_def]
    have hr0_p1 : partialPhi r₀ (1, φ) =
        -iteratedDeriv 2 f φ / deriv f φ ^ 2 + deriv b φ := by
      rw [partialPhi_def, show (fun x ↦ r₀ (1, x)) = fun x ↦ (1 : ℝ) / deriv f x + b x from
        funext fun x ↦ hr₀_lin 1 x]
      have hd1 : HasDerivAt (deriv f) (iteratedDeriv 2 f φ) φ :=
        hasDerivAt_deriv_infty f.contDiff φ
      exact (((hasDerivAt_const φ (1 : ℝ)).div hd1 (hd φ)).add (hb_deriv φ)).congr_deriv
        (by ring) |>.deriv
    have hr0_p0 : partialPhi r₀ (0, φ) = deriv b φ := by
      rw [partialPhi_def]
    simp only [metricPullback_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, efMetric_00, efMetric_01,
      efMetric_10, efMetric_11] at h1 h0
    rw [hp0_p, hr0_p1, hr₀_lin 1 φ] at h1
    rw [hp0_p0, hr0_p0, hr₀_lin 0 φ, zero_div, zero_add] at h0
    have hlin_r : (1 / deriv f φ + b φ) ^ 2 * deriv f φ ^ 2 - b φ ^ 2 * deriv f φ ^ 2 +
        2 * (-iteratedDeriv 2 f φ / deriv f φ ^ 2 + deriv b φ) * deriv f φ -
        2 * deriv b φ * deriv f φ = 1 := by linarith
    have hcancel : b φ * deriv f φ = iteratedDeriv 2 f φ / deriv f φ := by
      field_simp [hd φ] at hlin_r ⊢; linarith
    rw [eq_div_iff (pow_ne_zero 2 (hd φ))]
    have := congrArg (· * deriv f φ) hcancel
    field_simp [hd φ] at this ⊢; linarith
  have hr₀_eq : ∀ q : ℝ × ℝ, r₀ q = (efPullback f q).1 := fun q ↦ by
    rw [hr₀_lin q.1 q.2, show r₀ (0, q.2) = b q.2 from rfl, hb_eq q.2, efPullback_def]
  have heq_f : (fun q : ℝ × ℝ ↦ (r₀ q, f q.2)) = efPullback f :=
    funext fun q ↦ Prod.ext (hr₀_eq q) rfl
  have h00 := hpull (0, 0)
  rw [heq_f] at h00
  exact erratum_efMetric_counterexample (congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 1 1) h00)

/-- Non-vacuity witness for the projective structure predicate and coadjoint orbit quotient: the
vacuum potential $L_{0,1}(\varphi) = 1/4$ is smooth and $2\pi$-periodic, `degBasis 1 le_rfl` yields
a genuine `IsProjStructureMap`, and `coadjointOrbit_equiv_quotient` is bijective. -/
theorem nonvacuity_coadjointOrbit_and_projStructure :
    ContDiff ℝ ∞ (fun _ : ℝ ↦ (1 / 4 : ℝ)) ∧
    Function.Periodic (fun _ : ℝ ↦ (1 / 4 : ℝ)) (2 * Real.pi) ∧
    IsProjStructureMap (hillPrepotentialProj (degBasis 1 le_rfl)) ∧
    Function.Bijective (coadjointOrbit_equiv_quotient (fun _ : ℝ ↦ (1 / 4 : ℝ))) :=
  ⟨contDiff_const, fun _ ↦ rfl,
    isProjStructureMap_hillPrepotentialProj (degBasis 1 le_rfl) (fun _ ↦ rfl),
    (coadjointOrbit_equiv_quotient _).bijective⟩

end Papers.arxiv_2410_01302
