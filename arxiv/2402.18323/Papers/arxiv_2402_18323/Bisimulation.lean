module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vadim K. Weinstein and Steven M. LaValle, "Equivalent Environments and Covering Spaces for Robots",
arXiv:2402.18323 (v1), https://arxiv.org/abs/2402.18323. Original paper copyright (c) 2024 Vadim K.
Weinstein and Steven M. LaValle, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2402.18323/README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Group.Circle
public import Papers.arxiv_2402_18323.CoveringEnvironments
public import Papers.arxiv_2402_18323.LocalBranchingDegree

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.CantorSet
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Topology.TietzeExtension

/-!
# Equivalence Characterization and Bisimulation (`sec:Bisim`)

Formalizes Section `sec:Bisim` (`main.tex` L1792–1891, `arXiv:2402.18323v1`):
1. Example 1 (`Circle` vs `Circle × I`): `Prod.fst` homomorphism, local degrees, and
   `no_common_covering_circle_prod_I` / `no_common_quotient_circle_prod_I`.
2. Example 2 (Kite $\Delta \lor I$): embedded `KiteSpace`, Peano surjection disproving
   `main.tex` L1829–1830 (`exists_surjective_continuous_kite_commuting`), topological repair
   (`not_continuous_bijection_kite_commuting`), and `exists_fullyReachable_histEquiv_kite`.
3. Bisimulation (`def:Bisimulation` & `thm:Bisimulation`): `IsBisimulation`, equivalence with
   `HistEquiv` and `IEquiv` under `ClosedUnderAppend`, and
   `exists_bisimulation_without_homomorphism`.

## Formalization notes
- `main.tex` L1829–1830 claims no continuous surjection `f : KiteSpace → KiteSpace` satisfies
  `h' ∘ f = h`; `exists_surjective_continuous_kite_commuting` constructs one, and
  `not_continuous_bijection_kite_commuting` proves no continuous bijection exists.
- `def:Bisimulation` (`main.tex` L1848, L1849, L1873) writes $h(x)=h(x')$ and $p(\bar u, x')$
  for $h(x)=h'(x')$ and $p'(\bar u, x')$.
-/

public section

open Filter Set Topology
open scoped NNReal Topology unitInterval

namespace Papers.arxiv_2402_18323

universe u𝒰 u₁ u₂

/-! ### Example 1: $S^1$ vs $S^1 \times [0, 1]$ projection homomorphism and local degree -/

section CircleVsCylinder

/-- Sinusoidal sensor $h(e^{i\theta}) = \sin(\theta)$ on `Circle`. -/
def circleSinSensor (z : Circle) : ℝ := (z : ℂ).im
@[simp] theorem circleSinSensor_apply (z : Circle) : circleSinSensor z = (z : ℂ).im := by rfl
theorem circleSinSensor_exp (θ : ℝ) : circleSinSensor (Circle.exp θ) = Real.sin θ := by
  simp [circleSinSensor, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
theorem measurable_circleSinSensor : Measurable circleSinSensor :=
  Complex.continuous_im.measurable.comp Circle.measurable_coe

/-- Sinusoidal sensor $h'(e^{i\theta}, t) = \sin(\theta)$ on `Circle × I`. -/
def cylSinSensor (p : Circle × I) : ℝ := (p.1 : ℂ).im
@[simp] theorem cylSinSensor_apply (p : Circle × I) : cylSinSensor p = (p.1 : ℂ).im := by rfl
theorem cylSinSensor_exp (θ : ℝ) (t : I) : cylSinSensor (Circle.exp θ, t) = Real.sin θ := by
  simp [cylSinSensor, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
theorem measurable_cylSinSensor : Measurable cylSinSensor :=
  measurable_circleSinSensor.comp measurable_fst

private noncomputable def circleEquivUnitCircle : Circle ≃ₜ ↥(unitCircleAt 0) where
  toFun z := ⟨((z : ℂ).re, (z : ℂ).im), by
    rw [mem_unitCircleAt_iff, sub_zero]
    simpa [Complex.normSq_apply, pow_two] using z.normSq_coe⟩
  invFun p := ⟨⟨p.1.1, p.1.2⟩, show (⟨p.1.1, p.1.2⟩ : ℂ) ∈ Metric.sphere (0 : ℂ) 1 by
    have hp := p.2; rw [mem_unitCircleAt_iff, sub_zero] at hp
    rw [Metric.mem_sphere, dist_zero_right, Complex.norm_eq_sqrt_sq_add_sq, hp, Real.sqrt_one]⟩
  left_inv _ := Subtype.ext (Complex.ext rfl rfl); right_inv _ := rfl
  continuous_toFun := Continuous.subtype_mk ((Complex.continuous_re.comp
    continuous_subtype_val).prodMk (Complex.continuous_im.comp continuous_subtype_val)) fun z ↦ by
    dsimp; rw [mem_unitCircleAt_iff, sub_zero]
    simpa [Complex.normSq_apply, pow_two] using Circle.normSq_coe z
  continuous_invFun := (((Complex.continuous_ofReal.comp
    (continuous_fst.comp continuous_subtype_val)).add ((Complex.continuous_ofReal.comp
      (continuous_snd.comp continuous_subtype_val)).mul_const Complex.I)).congr fun _ ↦
    Complex.ext (by simp) (by simp)).subtype_mk _

/-- Environment $(S^1, x_0, \sin, p)$ on `Circle`. -/
@[expose] noncomputable def circleSinEnv {𝒰 : Type u𝒰} [TopologicalSpace 𝒰] [ControlSpace 𝒰]
    (x₀ : Circle) (p : InitPathAction 𝒰 Circle x₀) : Environment.{0} 𝒰 ℝ :=
  let _ : PolishSpace Circle := show PolishSpace (Submonoid.unitSphere ℂ) from
    (Metric.isClosed_sphere (x := (0 : ℂ)) (ε := 1)).polishSpace
  ⟨Circle, x₀, circleSinSensor, measurable_circleSinSensor, p⟩

/-- Environment $(S^1 \times I, (x_0, t_0), \sin \circ \mathrm{pr}_1, p')$ on `Circle × I`. -/
@[expose] noncomputable def cylSinEnv {𝒰 : Type u𝒰} [TopologicalSpace 𝒰] [ControlSpace 𝒰]
    (x₀ : Circle) (t₀ : I) (p' : InitPathAction 𝒰 (Circle × I) (x₀, t₀)) :
    Environment.{0} 𝒰 ℝ :=
  let _ : PolishSpace Circle := show PolishSpace (Submonoid.unitSphere ℂ) from
    (Metric.isClosed_sphere (x := (0 : ℂ)) (ε := 1)).polishSpace
  let _ : PolishSpace I := isClosed_Icc.polishSpace
  ⟨Circle × I, (x₀, t₀), cylSinSensor, measurable_cylSinSensor, p'⟩

section
variable {𝒰 : Type u𝒰} [TopologicalSpace 𝒰] [ControlSpace 𝒰] {x₀ : Circle} {t₀ : I}
  {p : InitPathAction 𝒰 Circle x₀} {p' : InitPathAction 𝒰 (Circle × I) (x₀, t₀)}
/-- First-coordinate projection `Prod.fst` is an environment homomorphism from `cylSinEnv` to
`circleSinEnv` whenever `Prod.fst ∘ p' = p` (`main.tex` L1811–1815). -/
def cylProjHomomorphism (hp : Prod.fst ∘ p' = p) :
    EnvHomomorphism (cylSinEnv x₀ t₀ p') (circleSinEnv x₀ p) where
  toFun := Prod.fst; continuous_toFun := continuous_fst; map_init := rfl
  map_act u := congrFun hp u; map_sensor _ := rfl
@[simp] theorem cylProjHomomorphism_apply (hp : Prod.fst ∘ p' = p) (q : Circle × I) :
    cylProjHomomorphism hp q = q.1 := by rfl
theorem cylProj_histEquiv (hp : Prod.fst ∘ p' = p) :
    HistEquiv (circleSinEnv x₀ p) (cylSinEnv x₀ t₀ p') := (cylProjHomomorphism hp).histEquiv
theorem cylProj_iEquiv (hp : Prod.fst ∘ p' = p) :
    IEquiv (circleSinEnv x₀ p) (cylSinEnv x₀ t₀ p') := (cylProjHomomorphism hp).iEquiv
end

/-- Concrete non-vacuity witness for Example 1 (`Circle` vs `Circle × I`). -/
theorem exists_cylProj_histEquiv :
    ∃ (𝒰 : Type) (_ : TopologicalSpace 𝒰) (_ : ControlSpace 𝒰)
      (x₀ : Circle) (t₀ : I) (p : InitPathAction 𝒰 Circle x₀)
      (p' : InitPathAction 𝒰 (Circle × I) (x₀, t₀)),
      Prod.fst ∘ p' = p ∧ HistEquiv (circleSinEnv x₀ p) (cylSinEnv x₀ t₀ p') ∧
        IEquiv (circleSinEnv x₀ p) (cylSinEnv x₀ t₀ p') := by
  let 𝒰 := (TopoSignalSubspace.univSubspace Bool).Elem
  let d : 𝒰 → ℝ := fun u ↦ (ControlSpace.duration u : ℝ)
  have hd : Continuous d := NNReal.continuous_coe.comp ControlSpace.continuous_duration
  let p : InitPathAction 𝒰 Circle 1 :=
    ⟨fun u ↦ Circle.exp (d u), Circle.exp.continuous.comp hd, by simp [d]⟩
  let p' : InitPathAction 𝒰 (Circle × I) (1, 0) :=
    ⟨fun u ↦ (p u, ⟨min (d u) 1, le_min (NNReal.coe_nonneg _) zero_le_one, min_le_right _ _⟩),
      p.continuous_toFun.prodMk ((hd.min continuous_const).subtype_mk _),
      Prod.ext p.apply_empty (Subtype.ext (by simp [d]))⟩
  exact ⟨𝒰, inferInstance, inferInstance, 1, 0, p, p', rfl,
    cylProj_histEquiv rfl, cylProj_iEquiv rfl⟩

theorem hasLocalDegree_circle_iff (z : Circle) (k : ℕ) : HasLocalDegree Circle z k ↔ k = 2 :=
  (HasLocalDegree.iff_of_isLocalHomeomorph
    circleEquivUnitCircle.isOpenEmbedding.isLocalHomeomorph z k).symm.trans
    (hasLocalDegree_unitCircleAt 0 (circleEquivUnitCircle z) k)

private lemma rightCircleChart_mem (p : ↥{p : ↥(unitCircleAt 0) | 0 < p.1.1}) :
    p.1.1.2 ∈ Set.Ioo (-1 : ℝ) 1 := by
  have hc := p.1.2; rw [mem_unitCircleAt_iff, sub_zero] at hc
  constructor <;> nlinarith [sq_pos_iff.2 (show 0 < p.1.1.1 from p.2).ne']
private noncomputable def rightCircleChart :
    ↥{p : ↥(unitCircleAt 0) | 0 < p.1.1} ≃ₜ Set.Ioo (-1 : ℝ) 1 where
  toFun p := ⟨p.1.1.2, rightCircleChart_mem p⟩
  invFun y := ⟨⟨(√(1 - y.1 ^ 2), y.1), by
    rw [mem_unitCircleAt_iff, sub_zero, Real.sq_sqrt (by nlinarith [y.2.1, y.2.2])]; ring⟩,
    Real.sqrt_pos.2 (by nlinarith [y.2.1, y.2.2])⟩
  left_inv p := by
    have hc := p.1.2; rw [mem_unitCircleAt_iff, sub_zero] at hc
    refine Subtype.ext <| Subtype.ext <| Prod.ext ?_ rfl
    dsimp; rw [show 1 - p.1.1.2 ^ 2 = p.1.1.1 ^ 2 by linarith,
      Real.sqrt_sq (show 0 < p.1.1.1 from p.2).le]
  right_inv _ := rfl
  continuous_toFun := Continuous.subtype_mk (by fun_prop) rightCircleChart_mem
  continuous_invFun := Continuous.subtype_mk (Continuous.subtype_mk
    ((Real.continuous_sqrt.comp (by fun_prop)).prodMk continuous_subtype_val) fun y ↦ by
      dsimp; rw [mem_unitCircleAt_iff, sub_zero, Real.sq_sqrt (by nlinarith [y.2.1, y.2.2])]
      ring) fun y ↦ Real.sqrt_pos.2 (by dsimp; nlinarith [y.2.1, y.2.2])
private lemma isConnected_punctured_rect {a b c d : ℝ} {t₀ : I}
    (ha : a < 0) (hb : 0 < b) (hc : c < (t₀ : ℝ)) (hd : (t₀ : ℝ) < d) :
    let B : Set (ℝ × I) := Set.Ioo a b ×ˢ (Subtype.val ⁻¹' Set.Ioo c d)
    IsOpen B ∧ (0, t₀) ∈ B ∧ IsConnected (B \ {(0, t₀)}) := by
  intro B; let seg (u v : ℝ) (s : I) : ℝ := (1 - (s : ℝ)) * u + s * v
  have hseg {u v x₁ x₂ : ℝ} (s : I) (h1 : x₁ ∈ Set.Ioo u v) (h2 : x₂ ∈ Set.Ioo u v) :
      seg x₁ x₂ s ∈ Set.Ioo u v :=
    eq_or_lt_of_le s.2.1 |>.elim (fun h0 ↦ by simp [seg, ← h0, h1]) fun _ ↦
      ⟨by dsimp [seg]; nlinarith [h1.1, h2.1, s.2.2],
       by dsimp [seg]; nlinarith [h1.2, h2.2, s.2.2]⟩
  have hhor {x₁ x₂ : ℝ} {t : I} (hx1 : x₁ ∈ Set.Ioo a b) (hx2 : x₂ ∈ Set.Ioo a b)
      (ht : (t : ℝ) ∈ Set.Ioo c d) (hne : t ≠ t₀) : JoinedIn (B \ {(0, t₀)}) (x₁, t) (x₂, t) :=
    ⟨⟨⟨fun s ↦ (seg x₁ x₂ s, t), by fun_prop⟩, by simp [seg], by simp [seg]⟩,
      fun s ↦ ⟨⟨hseg s hx1 hx2, ht⟩, fun h ↦ hne (congrArg Prod.snd h)⟩⟩
  have hver {x : ℝ} {t₁ t₂ : I} (hx : x ∈ Set.Ioo a b) (hx0 : x ≠ 0)
      (ht1 : (t₁ : ℝ) ∈ Set.Ioo c d) (ht2 : (t₂ : ℝ) ∈ Set.Ioo c d) :
      JoinedIn (B \ {(0, t₀)}) (x, t₁) (x, t₂) :=
    ⟨⟨⟨fun s ↦ (x, ⟨seg t₁ t₂ s, by constructor <;> nlinarith [s.2.1, s.2.2, t₁.2.1, t₁.2.2,
        t₂.2.1, t₂.2.2]⟩), by fun_prop⟩, Prod.ext rfl (Subtype.ext (by simp [seg])),
      Prod.ext rfl (Subtype.ext (by simp [seg]))⟩,
      fun s ↦ ⟨⟨hx, hseg s ht1 ht2⟩, fun h ↦ hx0 (congrArg Prod.fst h)⟩⟩
  obtain ⟨t₁, ht₁, hne₁⟩ : ∃ t₁ : I, (t₁ : ℝ) ∈ Set.Ioo c d ∧ t₁ ≠ t₀ := by
    rcases eq_or_lt_of_le t₀.2.1 with h0 | h0
    · have hlt := lt_min (h0 ▸ hd) zero_lt_one
      exact ⟨⟨min d 1 / 2, by linarith, by linarith [min_le_right d 1]⟩,
        ⟨by linarith, by linarith [min_le_left d 1]⟩,
        fun h ↦ by linarith [congrArg Subtype.val h]⟩
    · have hlt := max_lt hc h0
      exact ⟨⟨(max c 0 + t₀) / 2, by linarith [le_max_right c 0], by linarith [t₀.2.2]⟩,
        ⟨by linarith [le_max_left c 0], by linarith⟩,
        fun h ↦ by linarith [congrArg Subtype.val h]⟩
  have hxl : a / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  have hjoin : ∀ r ∈ B \ {(0, t₀)}, JoinedIn (B \ {(0, t₀)}) (a / 2, t₁) r := by
    rintro ⟨x, t⟩ ⟨⟨hx, ht⟩, hne0⟩; by_cases hx0 : x = 0
    · exact (hver hxl (by linarith) ht₁ ht).trans (hhor hxl hx ht fun h ↦ hne0 (Prod.ext hx0 h))
    · exact (hhor hxl hx ht₁ hne₁).trans (hver hx hx0 ht₁ ht)
  exact ⟨isOpen_Ioo.prod (isOpen_Ioo.preimage continuous_subtype_val), ⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩,
    IsPathConnected.isConnected (isPathConnected_iff.2 ⟨⟨(a / 2, t₁), ⟨⟨hxl, ht₁⟩,
      fun h ↦ by linarith [congrArg Prod.fst h]⟩⟩,
      fun p hp q hq ↦ (hjoin p hp).symm.trans (hjoin q hq)⟩)⟩
private lemma not_openPartialHomeomorph_real_prod_I (t₀ : I)
    (φ : OpenPartialHomeomorph (ℝ × I) ℝ) (hsrc : (0, t₀) ∈ φ.source) : False := by
  let ψ := φ.trans (Homeomorph.addRight (-φ (0, t₀))).toOpenPartialHomeomorph
  have hψ0 : ψ (0, t₀) = 0 := add_neg_cancel _
  obtain ⟨U₁, U₂, hU₁, hU₂, h0U₁, ht₀U₂, hsub⟩ :=
    isOpen_prod_iff.1 ψ.open_source 0 t₀ ⟨hsrc, trivial⟩
  obtain ⟨ε, hε, hball₁⟩ := Metric.isOpen_iff.1 hU₁ 0 h0U₁
  obtain ⟨δ, hδ, hball₂⟩ := Metric.isOpen_iff.1 hU₂ t₀ ht₀U₂
  let B : Set (ℝ × I) := Set.Ioo (-ε) ε ×ˢ (Subtype.val ⁻¹' Set.Ioo ((t₀ : ℝ) - δ) (t₀ + δ))
  have hBsub : B ⊆ ψ.source := fun p hp ↦ hsub
    ⟨hball₁ (by simpa [Metric.mem_ball, Real.dist_eq, abs_lt] using hp.1),
     hball₂ (Metric.mem_ball.2 <| by
       rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
       exact ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩)⟩
  obtain ⟨hBo, h0B, hBc⟩ := isConnected_punctured_rect (neg_lt_zero.2 hε) hε
    (sub_lt_self _ hδ) (lt_add_of_pos_right _ hδ)
  obtain ⟨r, hr, hrS⟩ :=
    Metric.isOpen_iff.1 (ψ.isOpen_image_of_subset_source hBo hBsub) 0 ⟨(0, t₀), h0B, hψ0⟩
  have hmem (s : ℝ) (hs : |s| < r) (hs0 : s ≠ 0) : s ∈ ψ '' (B \ {(0, t₀)}) :=
    let ⟨p, hp, hpy⟩ := hrS (Metric.mem_ball.2 (by simpa using hs))
    ⟨p, ⟨hp, fun h ↦ hs0 (hpy.symm.trans (h ▸ hψ0))⟩, hpy⟩
  obtain ⟨y, _, hy1, hy2⟩ := (hBc.isPreconnected.image ψ
    (ψ.continuousOn.mono (Set.sdiff_subset.trans hBsub))) {x | x < 0} {x | 0 < x}
    (isOpen_lt continuous_id continuous_const) (isOpen_lt continuous_const continuous_id)
    (fun _ ⟨p, hp, hy⟩ ↦ lt_or_gt_of_ne fun h0 ↦ hp.2 <|
      ψ.injOn (hBsub hp.1) (hBsub h0B) ((hy.trans h0).trans hψ0.symm))
    ⟨-(r / 2), hmem _ (by rw [abs_neg, abs_of_pos (half_pos hr)]; exact half_lt_self hr)
      (neg_ne_zero.2 (half_pos hr).ne'), neg_lt_zero.2 (half_pos hr)⟩
    ⟨r / 2, hmem _ (by rw [abs_of_pos (half_pos hr)]; exact half_lt_self hr)
      (half_pos hr).ne', half_pos hr⟩
  exact lt_asymm (show y < 0 from hy1) (show 0 < y from hy2)
private noncomputable def IooChart : OpenPartialHomeomorph (Set.Ioo (-1 : ℝ) 1) ℝ :=
  @Topology.IsOpenEmbedding.toOpenPartialHomeomorph _ _ _ _ _
    isOpen_Ioo.isOpenEmbedding_subtypeVal ⟨⟨0, by norm_num, by norm_num⟩⟩
private noncomputable def circleChart (z : Circle) : OpenPartialHomeomorph ℝ Circle :=
  let rot := (Homeomorph.mulLeft z⁻¹).trans circleEquivUnitCircle
  IooChart.symm.trans (@Topology.IsOpenEmbedding.toOpenPartialHomeomorph _ _ _ _ _
    ((rot.symm.isOpenEmbedding.comp (isOpen_lt continuous_const
      (continuous_fst.comp continuous_subtype_val)).isOpenEmbedding_subtypeVal).comp
      rightCircleChart.symm.isOpenEmbedding) ⟨⟨0, by norm_num, by norm_num⟩⟩)
private lemma circleChart_zero (z : Circle) :
    (0 : ℝ) ∈ (circleChart z).source ∧ circleChart z 0 = z := by
  let x₀ : Set.Ioo (-1 : ℝ) 1 := ⟨0, by norm_num, by norm_num⟩
  have h0 : (0 : ℝ) ∈ IooChart.symm.source := by
    rw [OpenPartialHomeomorph.symm_source, IooChart,
      Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target]; exact ⟨x₀, rfl⟩
  have hu : (rightCircleChart.symm x₀).1 = circleEquivUnitCircle 1 := Subtype.ext <| Prod.ext
    (by change √(1 - (0 : ℝ) ^ 2) = ((1 : Circle) : ℂ).re; simp)
    (by change (0 : ℝ) = ((1 : Circle) : ℂ).im; simp)
  refine ⟨⟨h0, trivial⟩, ?_⟩
  change ((Homeomorph.mulLeft z⁻¹).trans circleEquivUnitCircle).symm
    (rightCircleChart.symm (IooChart.symm 0)).1 = z
  have hinv : IooChart.symm 0 = x₀ := by
    simpa [IooChart] using IooChart.left_inv (x := x₀) trivial
  rw [hinv, hu, Homeomorph.symm_trans_apply, circleEquivUnitCircle.symm_apply_apply,
    Homeomorph.symm_apply_eq]; exact (inv_mul_cancel z).symm
private lemma not_openPartialHomeomorph_circle_prod_I
    (e : OpenPartialHomeomorph (Circle × I) Circle) (p : Circle × I) (hp : p ∈ e.source) :
    False := by
  obtain ⟨h01, hpt⟩ := circleChart_zero p.1; obtain ⟨h0e, hpe⟩ := circleChart_zero (e p)
  have hmem : e (circleChart p.1 0, p.2) ∈ (circleChart (e p)).symm.source := by
    have hm := (circleChart (e p)).map_source h0e; rw [hpt]; rwa [hpe] at hm
  exact not_openPartialHomeomorph_real_prod_I p.2
    (((circleChart p.1).prod (OpenPartialHomeomorph.refl I)).trans
      (e.trans (circleChart (e p)).symm))
    ⟨⟨h01, trivial⟩, ⟨by change (circleChart p.1 0, p.2) ∈ e.source; rw [hpt]; exact hp, hmem⟩⟩
private lemma hasLocalDegree_of_openPartial {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y]
    (φ : OpenPartialHomeomorph X Y) {x : X} (hx : x ∈ φ.source) (k : ℕ) :
    HasLocalDegree X x k ↔ HasLocalDegree Y (φ x) k :=
  (HasLocalDegree.iff_of_isLocalHomeomorph
    φ.open_source.isOpenEmbedding_subtypeVal.isLocalHomeomorph ⟨x, hx⟩ k).trans <|
    (HasLocalDegree.iff_of_isLocalHomeomorph
      φ.toHomeomorphSourceTarget.isOpenEmbedding.isLocalHomeomorph ⟨x, hx⟩ k).symm.trans
      (HasLocalDegree.iff_of_isLocalHomeomorph
        φ.open_target.isOpenEmbedding_subtypeVal.isLocalHomeomorph ⟨φ x, φ.map_source hx⟩ k).symm

private lemma hasLocalDegree_real_prod_I_iff (t₀ : I) (k : ℕ) :
    HasLocalDegree (ℝ × I) (0, t₀) k ↔ k = 1 := by
  rw [hasLocalDegree_iff]
  have hrect : ∀ W ∈ 𝓝 ((0 : ℝ), t₀), ∃ ε > 0, ∃ δ > 0,
      Set.Ioo (-ε) ε ×ˢ (Subtype.val ⁻¹' Set.Ioo ((t₀ : ℝ) - δ) (t₀ + δ)) ⊆ W := by
    intro W hW; obtain ⟨V, hVW, hVo, hxV⟩ := mem_nhds_iff.1 hW
    obtain ⟨U₁, U₂, hU₁, hU₂, h0U₁, ht₀U₂, hsub⟩ := isOpen_prod_iff.1 hVo 0 t₀ hxV
    obtain ⟨ε, hε, hball₁⟩ := Metric.isOpen_iff.1 hU₁ 0 h0U₁
    obtain ⟨δ, hδ, hball₂⟩ := Metric.isOpen_iff.1 hU₂ t₀ ht₀U₂
    refine ⟨ε, hε, δ, hδ, fun p hp ↦ hVW (hsub ⟨hball₁ (by simpa [Metric.mem_ball,
      Real.dist_eq, abs_lt] using hp.1), hball₂ (Metric.mem_ball.2 <| by
        rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
        exact ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩)⟩)⟩
  constructor
  · intro hk; obtain ⟨U, hUo, hUp, hxU, _, ⟨e⟩⟩ := hk Set.univ Filter.univ_mem
    obtain ⟨ε, hε, δ, hδ, hBU⟩ := hrect U (hUo.mem_nhds hxU)
    let B : Set (ℝ × I) :=
      Set.Ioo (-ε) ε ×ˢ (Subtype.val ⁻¹' Set.Ioo ((t₀ : ℝ) - δ) (t₀ + δ))
    obtain ⟨hBo, h0B, hBc⟩ := isConnected_punctured_rect (neg_lt_zero.2 hε) hε
      (sub_lt_self _ hδ) (lt_add_of_pos_right _ hδ)
    have hpre : IsPreconnected (U \ {((0 : ℝ), t₀)}) := by
      intro A₁ A₂ hA₁ hA₂ hcov ⟨y₁, hy₁U, hy₁A₁⟩ ⟨y₂, hy₂U, hy₂A₂⟩
      by_contra hdisj
      have hBdisj : ¬ ((B \ {((0 : ℝ), t₀)}) ∩ (A₁ ∩ A₂)).Nonempty :=
        fun ⟨z, hzB, hzA⟩ ↦ hdisj ⟨z, ⟨hBU hzB.1, hzB.2⟩, hzA⟩
      have hstep : ∀ C₁ C₂ : Set (ℝ × I), IsOpen C₁ → IsOpen C₂ →
          U \ {((0 : ℝ), t₀)} ⊆ C₁ ∪ C₂ → (∃ y ∈ U \ {((0 : ℝ), t₀)}, y ∈ C₁) →
          ¬ ((U \ {((0 : ℝ), t₀)}) ∩ (C₁ ∩ C₂)).Nonempty →
          ¬ ((B \ {((0 : ℝ), t₀)}) ∩ C₁).Nonempty → False := by
        intro C₁ C₂ hC₁ hC₂ hCcov ⟨y, hyU, hyC₁⟩ hCdisj hBC₁
        obtain ⟨z, hzU, hz1, hz2⟩ := hUp (C₁ \ {((0 : ℝ), t₀)}) (C₂ ∪ B)
          (hC₁.sdiff isClosed_singleton) (hC₂.union hBo)
          (fun w hwU ↦ if hw0 : w = (0, t₀) then Or.inr (Or.inr (hw0 ▸ h0B))
            else (hCcov ⟨hwU, hw0⟩).elim (fun h ↦ Or.inl ⟨h, hw0⟩) fun h ↦ Or.inr (Or.inl h))
          ⟨y, hyU.1, hyC₁, hyU.2⟩ ⟨(0, t₀), hxU, Or.inr h0B⟩
        rcases hz2 with hzC₂ | hzB
        · exact hCdisj ⟨z, ⟨hzU, hz1.2⟩, hz1.1, hzC₂⟩
        · exact hBC₁ ⟨z, ⟨hzB, hz1.2⟩, hz1.1⟩
      by_cases hB1 : ((B \ {((0 : ℝ), t₀)}) ∩ A₁).Nonempty
      · refine hstep A₂ A₁ hA₂ hA₁ (fun w hw ↦ (hcov hw).symm) ⟨y₂, hy₂U, hy₂A₂⟩
          (fun ⟨z, hzU, hz2, hz1⟩ ↦ hdisj ⟨z, hzU, hz1, hz2⟩) fun ⟨z, hzB, hzA₂⟩ ↦ ?_
        obtain ⟨w, hwB, hwA⟩ := hBc.isPreconnected A₁ A₂ hA₁ hA₂
          (fun x hx ↦ hcov ⟨hBU hx.1, hx.2⟩) hB1 ⟨z, hzB, hzA₂⟩
        exact hBdisj ⟨w, hwB, hwA⟩
      · exact hstep A₁ A₂ hA₁ hA₂ hcov ⟨y₁, hy₁U, hy₁A₁⟩ hdisj hB1
    have hconn : IsConnected (U \ {((0 : ℝ), t₀)}) :=
      ⟨hBc.nonempty.mono (Set.sdiff_subset_sdiff_left hBU), hpre⟩
    have : ConnectedSpace ↥(U \ {((0 : ℝ), t₀)}) := isConnected_iff_connectedSpace.1 hconn
    have : Nonempty (Fin k) :=
      ⟨e (ConnectedComponents.mk ⟨hconn.nonempty.some, hconn.nonempty.some_mem⟩)⟩
    have : Subsingleton (Fin k) := e.symm.injective.subsingleton
    have hpos : 0 < k := Fin.pos_iff_nonempty.2 inferInstance
    have hle1 : k ≤ 1 := by
      by_contra hgt
      have h01 : (⟨0, hpos⟩ : Fin k) = ⟨1, by omega⟩ := Subsingleton.elim _ _
      exact absurd (congrArg Fin.val h01) Nat.zero_ne_one
    exact le_antisymm hle1 hpos
  · rintro rfl W hW; obtain ⟨ε, hε, δ, hδ, hBW⟩ := hrect W hW
    let B : Set (ℝ × I) :=
      Set.Ioo (-ε) ε ×ˢ (Subtype.val ⁻¹' Set.Ioo ((t₀ : ℝ) - δ) (t₀ + δ))
    obtain ⟨hBo, h0B, hBc⟩ := isConnected_punctured_rect (neg_lt_zero.2 hε) hε
      (sub_lt_self _ hδ) (lt_add_of_pos_right _ hδ)
    have hBp : IsPreconnected B := by
      refine (IsPathConnected.isConnected
        (isPathConnected_iff.2 ⟨⟨(0, t₀), h0B⟩, ?_⟩)).isPreconnected
      intro x hx y hy
      refine ⟨⟨⟨fun s ↦ ((1 - (s : ℝ)) * x.1 + s * y.1,
        ⟨(1 - (s : ℝ)) * x.2 + s * y.2,
          have hs0 : 0 ≤ (s : ℝ) := unitInterval.nonneg s
          have hs1 : (s : ℝ) ≤ 1 := unitInterval.le_one s
          ⟨by nlinarith [x.2.2.1, y.2.2.1], by nlinarith [x.2.2.2, y.2.2.2]⟩⟩), by fun_prop⟩,
        by ext <;> simp, by ext <;> simp⟩, fun s ↦ ?_⟩
      have hs0 : 0 ≤ (s : ℝ) := unitInterval.nonneg s
      have hs1 : (s : ℝ) ≤ 1 := unitInterval.le_one s
      rcases eq_or_lt_of_le hs0 with h0 | hs
      · simpa [← h0] using hx
      · refine ⟨⟨by dsimp; nlinarith [hx.1.1, hy.1.1], by dsimp; nlinarith [hx.1.2, hy.1.2]⟩,
          ⟨by dsimp; nlinarith [hx.2.1, hy.2.1], by dsimp; nlinarith [hx.2.2, hy.2.2]⟩⟩
    have : ConnectedSpace ↥(B \ {((0 : ℝ), t₀)}) := isConnected_iff_connectedSpace.1 hBc
    have : Unique (ConnectedComponents ↥(B \ {((0 : ℝ), t₀)})) :=
      ⟨⟨ConnectedComponents.mk ⟨hBc.nonempty.some, hBc.nonempty.some_mem⟩⟩,
        fun _ ↦ Subsingleton.elim _ _⟩
    exact ⟨B, hBo, hBp, h0B, hBW,
      ⟨⟨fun _ ↦ 0, fun _ ↦ default, fun _ ↦ Subsingleton.elim _ _,
        fun i ↦ (Fin.eq_zero i).symm⟩⟩⟩

theorem hasLocalDegree_circle_prod_I_iff (p : Circle × I) (k : ℕ) :
    HasLocalDegree (Circle × I) p k ↔ k = 1 := by
  obtain ⟨h0, hp1⟩ := circleChart_zero p.1
  rw [← show ((circleChart p.1).prod (OpenPartialHomeomorph.refl I)) (0, p.2) = p from
      Prod.ext hp1 rfl,
    ← hasLocalDegree_of_openPartial ((circleChart p.1).prod (OpenPartialHomeomorph.refl I))
      ⟨h0, trivial⟩ k]
  exact hasLocalDegree_real_prod_I_iff p.2 k
theorem hasLocalDegree_circle_prod_I_one (p : Circle × I) : HasLocalDegree (Circle × I) p 1 :=
  (hasLocalDegree_circle_prod_I_iff p 1).2 rfl

/-- No space `(X̃, x̃₀)` admits local homeomorphisms to both `Circle` and `Circle × I`. -/
theorem no_common_localHomeomorph_circle_prod_I :
    ¬ ∃ (Xtilde : Type u₁) (_ : TopologicalSpace Xtilde) (_xtilde₀ : Xtilde)
      (f : Xtilde → Circle) (f' : Xtilde → Circle × I),
      IsLocalHomeomorph f ∧ IsLocalHomeomorph f' := by
  rintro ⟨Xtilde, _, xtilde₀, f, f', hf, hf'⟩
  obtain ⟨e₁, hx₁, rfl⟩ := hf xtilde₀; obtain ⟨e₂, hx₂, rfl⟩ := hf' xtilde₀
  exact not_openPartialHomeomorph_circle_prod_I (e₂.symm.trans e₁) (e₂ xtilde₀)
    ⟨e₂.map_source hx₂, by simpa [e₂.left_inv hx₂] using hx₁⟩
/-- No common covering `(X̃, x̃₀)` exists for `Circle` and `Circle × I` (`main.tex` L1816). -/
theorem no_common_covering_circle_prod_I (x₀ : Circle) (x'₀ : Circle × I) :
    ¬ ∃ (Xtilde : Type u₁) (_ : TopologicalSpace Xtilde) (xtilde₀ : Xtilde)
      (f : Xtilde → Circle) (f' : Xtilde → Circle × I),
      IsPointedCoveringMap f xtilde₀ x₀ ∧ IsPointedCoveringMap f' xtilde₀ x'₀ :=
  fun ⟨X, _, x, f, f', hf, hf'⟩ ↦ no_common_localHomeomorph_circle_prod_I ⟨X, inferInstance, x, f,
    f', hf.isCoveringMap.isLocalHomeomorph, hf'.isCoveringMap.isLocalHomeomorph⟩
/-- No `(X̂, x̂₀)` admits pointed local homeomorphisms from both `Circle` and `Circle × I`. -/
theorem no_common_quotient_localHomeomorph_circle_prod_I (x₀ : Circle) (x'₀ : Circle × I) :
    ¬ ∃ (Xhat : Type u₁) (_ : TopologicalSpace Xhat) (xhat₀ : Xhat)
      (f : Circle → Xhat) (f' : Circle × I → Xhat),
      IsLocalHomeomorph f ∧ IsLocalHomeomorph f' ∧ f x₀ = xhat₀ ∧ f' x'₀ = xhat₀ := by
  rintro ⟨Xhat, _, xhat₀, f, f', hf, hf', h0, h0'⟩
  obtain ⟨e₁, hx₁, rfl⟩ := hf x₀; obtain ⟨e₂, hx₂, rfl⟩ := hf' x'₀
  exact not_openPartialHomeomorph_circle_prod_I (e₂.trans e₁.symm) x'₀
    ⟨hx₂, show e₂ x'₀ ∈ e₁.symm.source by rw [h0', ← h0]; exact e₁.map_source hx₁⟩
/-- No common covered quotient `(X̂, x̂₀)` exists for `Circle` and `Circle × I`. -/
theorem no_common_quotient_circle_prod_I (x₀ : Circle) (x'₀ : Circle × I) :
    ¬ ∃ (Xhat : Type u₁) (_ : TopologicalSpace Xhat) (xhat₀ : Xhat)
      (f : Circle → Xhat) (f' : Circle × I → Xhat),
      IsPointedCoveringMap f x₀ xhat₀ ∧ IsPointedCoveringMap f' x'₀ xhat₀ :=
  fun ⟨X, _, x, f, f', hf, hf'⟩ ↦ no_common_quotient_localHomeomorph_circle_prod_I x₀ x'₀
    ⟨X, inferInstance, x, f, f', hf.isCoveringMap.isLocalHomeomorph,
      hf'.isCoveringMap.isLocalHomeomorph, hf.map_init, hf'.map_init⟩

end CircleVsCylinder

/-! ### Example 2: Kite $\Delta \lor I$, continuous surjection erratum, and reachability -/

section KiteExample

/-- Closed 2-simplex $\Delta = \{(x, y) : -1 \le x \le 0, |y| \le -x\}$ in $\mathbb{R}^2$. -/
def kiteDeltaSet : Set (ℝ × ℝ) := {p | -1 ≤ p.1 ∧ p.1 ≤ 0 ∧ |p.2| ≤ -p.1}
@[simp] theorem mem_kiteDeltaSet_iff (p : ℝ × ℝ) :
    p ∈ kiteDeltaSet ↔ -1 ≤ p.1 ∧ p.1 ≤ 0 ∧ |p.2| ≤ -p.1 := Iff.rfl
/-- Closed 1-simplex tail $I = [(0, 0), (1, 0)] \subseteq \mathbb{R}^2$. -/
def kiteTailSet : Set (ℝ × ℝ) := segAt 0 1
@[simp] theorem mem_kiteTailSet_iff (p : ℝ × ℝ) :
    p ∈ kiteTailSet ↔ p.1 ∈ Set.Icc (0 : ℝ) 1 ∧ p.2 = 0 := mem_segAt_iff 0 1 p
/-- Embedded planar kite $\Delta \lor I$ (`main.tex` L1823–1825). -/
abbrev KiteSpace : Type := ↥(kiteDeltaSet ∪ kiteTailSet)
/-- Wedge gluing point $(0, 0)$ of $\Delta \lor I$. -/
def kiteOrigin : KiteSpace :=
  ⟨(0, 0), Or.inr ((mem_kiteTailSet_iff _).2 ⟨⟨le_rfl, zero_le_one⟩, rfl⟩)⟩
@[simp] theorem kiteOrigin_val : kiteOrigin.1 = (0, 0) := by rfl

private lemma isClosed_kiteSet : IsClosed (kiteDeltaSet ∪ kiteTailSet) :=
  ((isClosed_le continuous_const continuous_fst).inter ((isClosed_le continuous_fst
    continuous_const).inter (isClosed_le continuous_snd.abs continuous_fst.neg))).union
    (isClosed_segAt 0 1)
instance instCompactSpaceKiteSpace : CompactSpace KiteSpace :=
  isCompact_iff_compactSpace.1 <| (isCompact_closedBall (0 : ℝ × ℝ) 1).of_isClosed_subset
    isClosed_kiteSet fun p hp ↦ by
      rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
      rcases hp with ⟨h1, _, hy⟩ | hp
      · exact max_le (abs_le.2 ⟨h1, by linarith⟩) (hy.trans (by linarith))
      · rw [mem_kiteTailSet_iff] at hp
        exact max_le (abs_le.2 ⟨by linarith [hp.1.1], hp.1.2⟩) (by simp [hp.2])
instance instPolishSpaceKiteSpace : PolishSpace KiteSpace := isClosed_kiteSet.polishSpace

/-- Sensor $h : \Delta \lor I \to \{-1, 0, 1\}$. -/
noncomputable def kiteH (x : KiteSpace) : ℝ :=
  if x.1.1 < 0 then -1 else if 0 < x.1.1 then 1 else 0
/-- Flipped sensor $h' = -h$ (`main.tex` L1828–1829). -/
noncomputable def kiteH' (x : KiteSpace) : ℝ := -kiteH x
@[simp] theorem kiteH_apply (x : KiteSpace) :
    kiteH x = if x.1.1 < 0 then -1 else if 0 < x.1.1 then 1 else 0 := by rfl
@[simp] theorem kiteH'_apply (x : KiteSpace) : kiteH' x = -kiteH x := by rfl
theorem kiteH_origin : kiteH kiteOrigin = 0 := by simp [kiteH]
theorem kiteH'_origin : kiteH' kiteOrigin = 0 := by rw [kiteH'_apply, kiteH_origin, neg_zero]
theorem kiteH_of_neg {x : KiteSpace} (hx : x.1.1 < 0) : kiteH x = -1 := by simp [kiteH, hx]
theorem kiteH_of_pos {x : KiteSpace} (hx : 0 < x.1.1) : kiteH x = 1 := by
  simp [kiteH, hx.not_gt, hx]
theorem kiteH_eq_zero_iff (x : KiteSpace) : kiteH x = 0 ↔ x = kiteOrigin := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ kiteH_origin⟩
  have hx0 : x.1.1 = 0 := by_contra fun hne ↦ by
    rcases lt_or_gt_of_ne hne with h | h <;>
      [rw [kiteH_of_neg h] at h0; rw [kiteH_of_pos h] at h0] <;> norm_num at h0
  exact Subtype.ext <| Prod.ext hx0 <| x.2.elim
    (fun h ↦ abs_nonpos_iff.1 (by simpa [hx0] using h.2.2))
    fun h ↦ ((mem_kiteTailSet_iff _).1 h).2
theorem measurable_kiteH : Measurable kiteH :=
  have hc : Measurable (fun x : KiteSpace ↦ x.1.1) :=
    (continuous_fst.comp continuous_subtype_val).measurable
  .ite (hc measurableSet_Iio) measurable_const
    (.ite (hc measurableSet_Ioi) measurable_const measurable_const)
theorem measurable_kiteH' : Measurable kiteH' := measurable_kiteH.neg

private def clampI (r : ℝ) : I :=
  ⟨max 0 (min 1 r), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
private lemma continuous_clampI {α : Type*} [TopologicalSpace α] {f : α → ℝ} (hf : Continuous f) :
    Continuous (fun x ↦ clampI (f x)) :=
  (continuous_const.max (continuous_const.min hf)).subtype_mk _
private lemma clampI_of_mem {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) : (clampI r : ℝ) = r := by
  dsimp [clampI]; rw [min_eq_right h1, max_eq_right h0]
private lemma clampI_of_nonpos {r : ℝ} (h : r ≤ 0) : clampI r = 0 :=
  Subtype.ext <| by dsimp [clampI]; rw [min_eq_right (h.trans zero_le_one), max_eq_left h]
private lemma clampI_pos_iff {r : ℝ} : 0 < (clampI r : ℝ) ↔ 0 < r := by simp [clampI, lt_min_iff]

private lemma one_mem_cantorSet : (1 : ℝ) ∈ cantorSet :=
  (Real.ofDigits_const_last_eq_one 2).symm ▸
    ofDigits_bool_to_fin_three_mem_cantorSet (fun _ ↦ true)
private noncomputable def cantorPairMap (x : cantorSet) : ℝ × ℝ :=
  let b := cantorSetHomeomorphNatToBool x
  (Real.ofDigits (fun k ↦ if b (2 * k) then (1 : Fin 2) else 0),
    Real.ofDigits (fun k ↦ if b (2 * k + 1) then (1 : Fin 2) else 0))
private lemma continuous_cantorPairMap : Continuous cantorPairMap :=
  let hp (o : ℕ) : Continuous fun b : ℕ → Bool ↦
      Real.ofDigits (fun k ↦ if b (2 * k + o) then (1 : Fin 2) else 0) :=
    Real.continuous_ofDigits.comp <| continuous_pi fun k ↦
      (continuous_of_discreteTopology (f := fun c : Bool ↦ if c then (1 : Fin 2) else 0)).comp
        (continuous_apply (2 * k + o))
  ((hp 0).comp cantorSetHomeomorphNatToBool.continuous).prodMk
    ((hp 1).comp cantorSetHomeomorphNatToBool.continuous)
private noncomputable def peanoRaw : C(ℝ, ℝ × ℝ) :=
  (ContinuousMap.exists_restrict_eq isClosed_cantorSet
    ⟨cantorPairMap, continuous_cantorPairMap⟩).choose
private lemma peanoRaw_restrict (x : cantorSet) : peanoRaw x.1 = cantorPairMap x :=
  DFunLike.congr_fun (ContinuousMap.exists_restrict_eq isClosed_cantorSet
    ⟨cantorPairMap, continuous_cantorPairMap⟩).choose_spec x
private noncomputable def peano (t : ℝ) : I × I := (clampI (peanoRaw t).1, clampI (peanoRaw t).2)
private lemma continuous_peano : Continuous peano :=
  (continuous_clampI (continuous_fst.comp peanoRaw.continuous)).prodMk
    (continuous_clampI (continuous_snd.comp peanoRaw.continuous))
private lemma cantorHomeo_const (b : Bool) (r : ℝ) (hr : r ∈ cantorSet)
    (h : Real.ofDigits (fun _ ↦ cond b (2 : Fin 3) 0) = r) :
    cantorSetHomeomorphNatToBool ⟨r, hr⟩ = fun _ ↦ b := by
  rw [← show cantorSetHomeomorphNatToBool.symm (fun _ ↦ b) = ⟨r, hr⟩ from Subtype.ext h,
    cantorSetHomeomorphNatToBool.apply_symm_apply]
private lemma peano_zero : peano 0 = (0, 0) := by
  have h0 := cantorHomeo_const false 0 zero_mem_cantorSet
    (by simp [Real.ofDigits, Real.ofDigitsTerm])
  have h : peanoRaw (⟨0, zero_mem_cantorSet⟩ : cantorSet).1 = (0, 0) := by
    rw [peanoRaw_restrict]; simp [cantorPairMap, h0, Real.ofDigits, Real.ofDigitsTerm]
  simp [peano, h, clampI]
private lemma peano_one : peano 1 = (1, 1) := by
  have h1c := cantorHomeo_const true 1 one_mem_cantorSet
    (by simpa using Real.ofDigits_const_last_eq_one 2)
  have h : peanoRaw (⟨1, one_mem_cantorSet⟩ : cantorSet).1 = (1, 1) := by
    rw [peanoRaw_restrict]; refine Prod.ext ?_ ?_ <;>
      simpa [cantorPairMap, h1c] using Real.ofDigits_const_last_eq_one 1
  simp [peano, h, clampI]
private lemma peano_surjective (a b : ℝ) (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) : ∃ t : I, ((peano t).1 : ℝ) = a ∧ ((peano t).2 : ℝ) = b := by
  obtain ⟨da, _, hda⟩ := Real.ofDigits_SurjOn (b := 2) (by norm_num) ha
  obtain ⟨db, _, hdb⟩ := Real.ofDigits_SurjOn (b := 2) (by norm_num) hb
  let seq : ℕ → Bool := fun m ↦
    if m % 2 = 0 then decide (da (m / 2) = 1) else decide (db (m / 2) = 1)
  have hfin : ∀ c : Fin 2, (if c = 1 then (1 : Fin 2) else 0) = c := by decide
  have h1s : (fun k ↦ if seq (2 * k) then (1 : Fin 2) else 0) = da := funext fun k ↦ by
    simpa [seq, show 2 * k / 2 = k by omega] using hfin (da k)
  have h2s : (fun k ↦ if seq (2 * k + 1) then (1 : Fin 2) else 0) = db := funext fun k ↦ by
    simpa [seq, show (2 * k + 1) / 2 = k by omega] using hfin (db k)
  let x := cantorSetHomeomorphNatToBool.symm seq
  have hraw : peanoRaw x.1 = (a, b) := by
    rw [peanoRaw_restrict]; dsimp [cantorPairMap]
    rw [cantorSetHomeomorphNatToBool.apply_symm_apply, h1s, h2s, hda, hdb]
  exact ⟨⟨x.1, cantorSet_subset_unitInterval x.2⟩, by simp [peano, hraw, clampI_of_mem ha.1
    ha.2], by simp [peano, hraw, clampI_of_mem hb.1 hb.2]⟩

private lemma two_pow_mul_half (n : ℕ) : (2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n = 1 := by
  rw [← mul_pow]; norm_num
private lemma two_pow_succ_mul_half (n : ℕ) : (2 : ℝ) ^ (n + 1) * (1 / 2 : ℝ) ^ n = 2 := by
  rw [pow_succ', mul_assoc, two_pow_mul_half, mul_one]
private noncomputable def kiteShellMap (n : ℕ) (s : ℝ) : ℝ × ℝ :=
  let uv := peano (clampI ((2 : ℝ) ^ (n + 1) * s - 1))
  (-((1 / 2 : ℝ) ^ (n + 1) * (1 + uv.1)),
    (1 / 2 : ℝ) ^ (n + 1) * (1 + uv.1) * Real.sin (2 * Real.pi * uv.2))
private lemma continuous_kiteShellMap (n : ℕ) : Continuous (kiteShellMap n) :=
  have hp := continuous_peano.comp (continuous_subtype_val.comp
    (continuous_clampI (f := fun s : ℝ ↦ (2 : ℝ) ^ (n + 1) * s - 1) (by fun_prop)))
  have hu := continuous_const.mul (continuous_const.add (continuous_subtype_val.comp hp.fst))
  hu.neg.prodMk (hu.mul (Real.continuous_sin.comp
    (continuous_const.mul (continuous_subtype_val.comp hp.snd))))
private lemma kiteShellMap_left (n : ℕ) :
    kiteShellMap n ((1 / 2 : ℝ) ^ (n + 1)) = (-((1 / 2 : ℝ) ^ (n + 1)), 0) := by
  dsimp only [kiteShellMap]; rw [show (2 : ℝ) ^ (n + 1) * (1 / 2 : ℝ) ^ (n + 1) - 1 = 0 by
    rw [two_pow_mul_half, sub_self], clampI_of_nonpos le_rfl, Icc.coe_zero, peano_zero]; simp
private lemma kiteShellMap_right (n : ℕ) :
    kiteShellMap n ((1 / 2 : ℝ) ^ n) = (-((1 / 2 : ℝ) ^ n), 0) := by
  dsimp only [kiteShellMap]; rw [show (2 : ℝ) ^ (n + 1) * (1 / 2 : ℝ) ^ n - 1 = 1 by
    rw [two_pow_succ_mul_half]; norm_num,
    show (clampI 1 : ℝ) = 1 from clampI_of_mem zero_le_one le_rfl, peano_one]
  simp [Real.sin_two_pi, pow_succ']; ring
private lemma kiteShellMap_mem_delta {n : ℕ} (s : ℝ) :
    kiteShellMap n s ∈ kiteDeltaSet ∧ (kiteShellMap n s).1 ≤ -((1 / 2 : ℝ) ^ (n + 1)) ∧
      -((1 / 2 : ℝ) ^ n) ≤ (kiteShellMap n s).1 := by
  dsimp only [kiteShellMap]; set uv := peano (clampI ((2 : ℝ) ^ (n + 1) * s - 1))
  have hu := uv.1.2; have hp : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 1) := by positivity
  have hnn : 0 ≤ (1 / 2 : ℝ) ^ (n + 1) * (1 + (uv.1 : ℝ)) := by nlinarith [hu.1]
  have hle : (1 / 2 : ℝ) ^ (n + 1) * (1 + (uv.1 : ℝ)) ≤ (1 / 2 : ℝ) ^ n := by
    rw [show (1 / 2 : ℝ) ^ n = (1 / 2 : ℝ) ^ (n + 1) * 2 by rw [pow_succ]; ring]; nlinarith [hu.2]
  have h1 : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  refine ⟨⟨by linarith, by linarith, ?_⟩, by nlinarith [hu.1], by linarith⟩
  rw [neg_neg, abs_mul, abs_of_nonneg hnn]
  exact mul_le_of_le_one_right hnn (Real.abs_sin_le_one _)
private lemma exists_half_pow_le {s : ℝ} (hs : 0 < s) : ∃ n : ℕ, (1 / 2 : ℝ) ^ (n + 1) ≤ s :=
  ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
    (tendsto_add_atTop_nat 1) |>.eventually (eventually_le_nhds hs)).exists
private lemma find_half_pow_bounds {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    let n := Nat.find (exists_half_pow_le hs)
    (1 / 2 : ℝ) ^ (n + 1) ≤ s ∧ s ≤ (1 / 2 : ℝ) ^ n := by
  classical refine ⟨Nat.find_spec (exists_half_pow_le hs), ?_⟩
  match hn : Nat.find (exists_half_pow_le hs) with
  | 0 => simpa using hs1
  | m + 1 => exact (not_le.1 (Nat.find_min (exists_half_pow_le hs) (hn ▸ m.lt_succ_self))).le
private noncomputable def kiteCurve (s : I) : ℝ × ℝ := by
  classical exact if hs : 0 < (s : ℝ) then
    kiteShellMap (Nat.find (exists_half_pow_le hs)) s else (0, 0)
private lemma kiteCurve_zero : kiteCurve 0 = (0, 0) := by classical simp [kiteCurve]
private lemma kiteCurve_eq_kiteShellMap {n : ℕ} {s : I} (hs1 : (1 / 2 : ℝ) ^ (n + 1) ≤ (s : ℝ))
    (hs2 : (s : ℝ) ≤ (1 / 2 : ℝ) ^ n) : kiteCurve s = kiteShellMap n s := by
  have hs : 0 < (s : ℝ) := lt_of_lt_of_le (by positivity) hs1
  classical dsimp only [kiteCurve]; simp only [hs, ↓reduceDIte]
  let k := Nat.find (exists_half_pow_le hs)
  have hk1 : (1 / 2 : ℝ) ^ (k + 1) ≤ s := Nat.find_spec (exists_half_pow_le hs)
  rcases eq_or_lt_of_le (Nat.find_min' (exists_half_pow_le hs) hs1) with rfl | hklt; · rfl
  have hseq : (s : ℝ) = (1 / 2 : ℝ) ^ n :=
    le_antisymm hs2 ((pow_le_pow_of_le_one (by norm_num) (by norm_num) hklt).trans hk1)
  have hnk : n = k + 1 := by_contra fun hne ↦ (not_lt.2 hk1) <| hseq ▸
    pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (lt_of_le_of_ne hklt (Ne.symm hne))
  subst n; change kiteShellMap k (s : ℝ) = kiteShellMap (k + 1) (s : ℝ)
  rw [congrArg (kiteShellMap k) hseq, congrArg (kiteShellMap (k + 1)) hseq,
    kiteShellMap_left, kiteShellMap_right]
private lemma kiteCurve_one : kiteCurve 1 = (-1, 0) :=
  (kiteCurve_eq_kiteShellMap (n := 0) (s := 1) (by norm_num) (by norm_num)).trans
    (by simpa using kiteShellMap_right 0)
private lemma kiteCurve_mem_delta (s : I) :
    kiteCurve s ∈ kiteDeltaSet ∧ ((0 : ℝ) < s → (kiteCurve s).1 < 0) ∧
      |(kiteCurve s).1| ≤ 2 * (s : ℝ) ∧ |(kiteCurve s).2| ≤ 2 * (s : ℝ) := by
  by_cases hs : 0 < (s : ℝ)
  · classical obtain ⟨hn1, hn2⟩ := find_half_pow_bounds hs s.2.2
    obtain ⟨hm, hx2, hx1⟩ := kiteShellMap_mem_delta (n := Nat.find (exists_half_pow_le hs)) s
    rw [← kiteCurve_eq_kiteShellMap hn1 hn2] at hm hx2 hx1
    have hxneg : (kiteCurve s).1 < 0 := lt_of_le_of_lt hx2 (neg_lt_zero.2 (by positivity))
    have habx : |(kiteCurve s).1| ≤ 2 * (s : ℝ) := by
      rw [pow_succ] at hn1; rw [abs_of_neg hxneg]; linarith
    exact ⟨hm, fun _ ↦ hxneg, habx, hm.2.2.trans ((abs_of_neg hxneg).symm.le.trans habx)⟩
  · rw [show s = 0 from Subtype.ext (le_antisymm (not_lt.1 hs) s.2.1)]; simp [kiteCurve_zero]
private lemma continuous_kiteCurve : Continuous kiteCurve := by
  rw [continuous_iff_continuousAt]; intro s₀; by_cases hs₀ : (s₀ : ℝ) = 0
  · rw [show s₀ = 0 from Subtype.ext hs₀, Metric.continuousAt_iff]
    refine fun ε hε ↦ ⟨ε / 4, by positivity, fun s hd ↦ ?_⟩
    obtain ⟨_, _, hax, hay⟩ := kiteCurve_mem_delta s
    have : (s : ℝ) < ε / 4 := by
      simpa [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg s.2.1] using hd
    rw [kiteCurve_zero, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero]
    exact max_lt (hax.trans_lt (by linarith)) (hay.trans_lt (by linarith))
  · have hpos : 0 < (s₀ : ℝ) := lt_of_le_of_ne s₀.2.1 (Ne.symm hs₀)
    classical let n := Nat.find (exists_half_pow_le hpos)
    let g : ℝ → ℝ × ℝ := fun r ↦
      if r ≤ (1 / 2 : ℝ) ^ (n + 1) then kiteShellMap (n + 1) r else kiteShellMap n r
    have hg : Continuous g := Continuous.if_le (continuous_kiteShellMap (n + 1))
      (continuous_kiteShellMap n) continuous_id continuous_const fun r hr ↦ by
      rw [hr, kiteShellMap_right, kiteShellMap_left]
    let hi : ℝ := if n = 0 then 2 else (1 / 2 : ℝ) ^ n
    have hsU : (s₀ : ℝ) ∈ Set.Ioo ((1 / 2 : ℝ) ^ (n + 2)) hi := ⟨by
      rw [pow_succ']; linarith [(find_half_pow_bounds hpos s₀.2.2).1,
        show (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 1) from by positivity], by
      cases hn : n with
      | zero => simp only [hi, hn, ↓reduceIte]; linarith [s₀.2.2]
      | succ m => simpa [hi, hn] using not_le.1 (Nat.find_min (exists_half_pow_le hpos)
          (by rw [← show n = Nat.find _ from rfl, hn]; exact Nat.lt_succ_self m))⟩
    refine (hg.comp continuous_subtype_val).continuousAt.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_Ioo.preimage continuous_subtype_val).mem_nhds hsU] with s ⟨hsA, hsB⟩
    dsimp only [Function.comp_apply, g]; split_ifs with hle
    · exact kiteCurve_eq_kiteShellMap hsA.le hle
    · refine kiteCurve_eq_kiteShellMap (not_le.1 hle).le ?_
      cases hn0 : n with
      | zero => simpa [hn0] using s.2.2
      | succ _ => simpa [hi, hn0] using hsB.le
private lemma kiteCurve_surj {p : ℝ × ℝ} (hp : p ∈ kiteDeltaSet) (hp0 : p ≠ (0, 0)) :
    ∃ s : I, 0 < (s : ℝ) ∧ kiteCurve s = p := by
  have hxneg : p.1 < 0 := lt_of_le_of_ne hp.2.1 fun h ↦
    hp0 (Prod.ext h (abs_nonpos_iff.1 (by simpa [h] using hp.2.2)))
  have hpos : 0 < -p.1 := neg_pos.2 hxneg
  classical let n := Nat.find (exists_half_pow_le hpos)
  obtain ⟨hn1, hn2⟩ := find_half_pow_bounds hpos (by linarith [hp.1])
  let a : ℝ := (2 : ℝ) ^ (n + 1) * (-p.1) - 1
  have ha : a ∈ Set.Icc (0 : ℝ) 1 := by
    have h1 := mul_le_mul_of_nonneg_left hn1 (by positivity : (0 : ℝ) ≤ 2 ^ (n + 1))
    have h2 := mul_le_mul_of_nonneg_left hn2 (by positivity : (0 : ℝ) ≤ 2 ^ (n + 1))
    rw [two_pow_mul_half] at h1; rw [two_pow_succ_mul_half] at h2; constructor <;> linarith
  have hq : p.2 / (-p.1) ∈ Set.Icc (-1 : ℝ) 1 :=
    abs_le.1 <| by rw [abs_div, abs_of_pos hpos, div_le_one hpos]; exact hp.2.2
  obtain ⟨b, hbI, hbsin⟩ := intermediate_value_Icc' (by norm_num : (1 / 4 : ℝ) ≤ 3 / 4)
    (by fun_prop : Continuous fun v : ℝ ↦ Real.sin (2 * Real.pi * v)).continuousOn (by
      rw [show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring,
        show 2 * Real.pi * (3 / 4 : ℝ) = Real.pi / 2 + Real.pi by ring]
      simpa [Real.sin_pi_div_two, Real.sin_add_pi] using hq)
  obtain ⟨t, htx, hty⟩ := peano_surjective a b ha ⟨by linarith [hbI.1], by linarith [hbI.2]⟩
  let sVal : ℝ := (1 / 2 : ℝ) ^ (n + 1) * (1 + (t : ℝ))
  have hp2 : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 1) := by positivity
  have hs1 : (1 / 2 : ℝ) ^ (n + 1) ≤ sVal := by dsimp [sVal]; nlinarith [t.2.1]
  have hs2 : sVal ≤ (1 / 2 : ℝ) ^ n := by
    have h2p : (1 / 2 : ℝ) ^ (n + 1) * 2 = (1 / 2 : ℝ) ^ n := by rw [pow_succ]; ring
    dsimp [sVal]; nlinarith [t.2.2]
  refine ⟨⟨sVal, hp2.le.trans hs1, hs2.trans (pow_le_one₀ (by norm_num) (by norm_num))⟩,
    lt_of_lt_of_le hp2 hs1, ?_⟩
  have hc : clampI ((2 : ℝ) ^ (n + 1) * sVal - 1) = t := Subtype.ext <| by
    rw [show (2 : ℝ) ^ (n + 1) * sVal - 1 = (t : ℝ) by
      dsimp [sVal]; linear_combination (1 + (t : ℝ)) * two_pow_mul_half n]
    exact clampI_of_mem t.2.1 t.2.2
  have hxp : (1 / 2 : ℝ) ^ (n + 1) * (1 + a) = -p.1 := by
    dsimp [a]; linear_combination (-p.1) * two_pow_mul_half n
  rw [kiteCurve_eq_kiteShellMap hs1 hs2]; dsimp only [kiteShellMap]; rw [hc, htx, hty, hxp]
  exact Prod.ext (by ring) (by
    change (-p.1) * Real.sin (2 * Real.pi * b) = p.2
    dsimp only at hbsin; rw [hbsin, mul_div_cancel₀ _ hpos.ne'])

/-- Erratum disproof (`main.tex` L1829–1830): there exists a continuous surjection
`f : KiteSpace → KiteSpace` commuting with the opposite sensors (`kiteH' (f x) = kiteH x`). -/
theorem exists_surjective_continuous_kite_commuting :
    ∃ f : KiteSpace → KiteSpace,
      Continuous f ∧ Function.Surjective f ∧ ∀ x : KiteSpace, kiteH' (f x) = kiteH x := by
  let fVal : KiteSpace → ℝ × ℝ := fun x ↦
    if x.1.1 ≤ 0 then (-x.1.1, 0) else kiteCurve (clampI x.1.1)
  have hfVal : Continuous fVal := Continuous.if_le
    ((continuous_fst.comp continuous_subtype_val).neg.prodMk continuous_const)
    (continuous_kiteCurve.comp (continuous_clampI (continuous_fst.comp continuous_subtype_val)))
    (continuous_fst.comp continuous_subtype_val) continuous_const fun x hx ↦ by
    rw [clampI_of_nonpos hx.le, kiteCurve_zero, show (-x.1.1 = 0) by linarith]
  have hfmem (x : KiteSpace) : fVal x ∈ kiteDeltaSet ∪ kiteTailSet := by
    dsimp only [fVal]; split_ifs
    · refine Or.inr ((mem_kiteTailSet_iff _).2 ⟨⟨by linarith, x.2.elim (fun h ↦ by
        linarith [h.1]) fun h ↦ by rw [mem_kiteTailSet_iff] at h; linarith [h.1.1]⟩, rfl⟩)
    · exact Or.inl (kiteCurve_mem_delta (clampI x.1.1)).1
  let f : KiteSpace → KiteSpace := fun x ↦ ⟨fVal x, hfmem x⟩
  refine ⟨f, hfVal.subtype_mk hfmem, fun y ↦ ?_, fun x ↦ ?_⟩
  · by_cases hy0 : y = kiteOrigin
    · exact ⟨kiteOrigin, Subtype.ext (by subst hy0; simp [f, fVal])⟩
    rcases y.2 with hyD | hyT
    · obtain ⟨s, hspos, hse⟩ := kiteCurve_surj hyD fun h ↦ hy0 (Subtype.ext h)
      exact ⟨⟨(s, 0), Or.inr ((mem_kiteTailSet_iff _).2 ⟨s.2, rfl⟩)⟩, Subtype.ext <| by
        simpa [f, fVal, not_le.2 hspos, Subtype.ext (clampI_of_mem s.2.1 s.2.2)] using hse⟩
    · rw [mem_kiteTailSet_iff] at hyT
      exact ⟨⟨(-y.1.1, 0), Or.inl ⟨by linarith [hyT.1.2], by linarith [hyT.1.1],
        by simp [hyT.1.1]⟩⟩, Subtype.ext <| by
        dsimp only [f, fVal]; rw [ite_eq_left_iff.2 (fun h ↦ (h (by linarith [hyT.1.1])).elim)]
        exact Prod.ext (neg_neg _) hyT.2.symm⟩
  · rcases lt_trichotomy x.1.1 0 with hlt | heq | hgt
    · rw [kiteH_of_neg hlt, kiteH'_apply,
        kiteH_of_pos (by simpa [f, fVal, hlt.le] using neg_pos.2 hlt)]
    · rw [(kiteH_eq_zero_iff x).1 (by simp [kiteH, heq])]; simp [kiteH, f, fVal]
    · rw [kiteH_of_pos hgt, kiteH'_apply, kiteH_of_neg (by
        simpa [f, fVal, not_le.2 hgt] using (kiteCurve_mem_delta (clampI x.1.1)).2.1
          (clampI_pos_iff.2 hgt))]; ring

private lemma isPathConnected_kiteDeltaPunctured (y₀ : ↥(kiteDeltaSet \ {(0, 0)})) :
    IsPathConnected (Set.univ \ {y₀} : Set ↥(kiteDeltaSet \ {(0, 0)})) := by
  have hmemD {p : ℝ × ℝ} (h1 : -1 ≤ p.1) (h0 : p.1 < 0) (hy : |p.2| ≤ -p.1) :
      p ∈ kiteDeltaSet \ {(0, 0)} := ⟨⟨h1, h0.le, hy⟩, fun h ↦ by linarith [congrArg Prod.fst h]⟩
  have hplt (p : ↥(kiteDeltaSet \ {(0, 0)})) : p.1.1 < 0 := lt_of_le_of_ne p.2.1.2.1 fun h0 ↦
    p.2.2 (Prod.ext h0 (abs_nonpos_iff.1 (by simpa [h0] using p.2.1.2.2)))
  let det (p q : ℝ × ℝ) : ℝ := (p.1 - y₀.1.1) * (q.2 - y₀.1.2) - (p.2 - y₀.1.2) * (q.1 - y₀.1.1)
  have hjoin {a b : ↥(kiteDeltaSet \ {(0, 0)})} (hnc : det a.1 b.1 ≠ 0) :
      a ≠ y₀ ∧ b ≠ y₀ ∧ JoinedIn (Set.univ \ {y₀}) a b := by
    let γ : Path a b := ⟨⟨fun s ↦ ⟨(1 - (s : ℝ)) • a.1 + (s : ℝ) • b.1, hmemD
      (by dsimp; nlinarith [a.2.1.1, b.2.1.1, s.2.1, s.2.2])
      (by dsimp; rcases eq_or_lt_of_le s.2.1 with h0 | hp; · rw [← h0]; simpa using hplt a
          linarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 s.2.2) (hplt a).le,
            mul_neg_of_pos_of_neg hp (hplt b)])
      (by dsimp; have ha := abs_le.1 a.2.1.2.2; have hb := abs_le.1 b.2.1.2.2
          exact abs_le.2 ⟨by nlinarith [s.2.1, s.2.2], by nlinarith [s.2.1, s.2.2]⟩)⟩,
      Continuous.subtype_mk (by fun_prop) _⟩, Subtype.ext (by simp), Subtype.ext (by simp)⟩
    refine ⟨fun h ↦ hnc (by rw [h]; dsimp [det]; ring),
      fun h ↦ hnc (by rw [h]; dsimp [det]; ring), ⟨γ, fun s ↦ ⟨trivial, fun heq ↦ hnc (by
        have ⟨hx, hy⟩ := Prod.ext_iff.1 (congrArg Subtype.val heq)
        dsimp [γ, det] at hx hy ⊢
        linear_combination -(a.1.2 - b.1.2) * hx + (a.1.1 - b.1.1) * hy)⟩⟩⟩
  let c₁ : ↥(kiteDeltaSet \ {(0, 0)}) := ⟨(-1, -1), hmemD le_rfl (by norm_num) (by norm_num)⟩
  let c₂ : ↥(kiteDeltaSet \ {(0, 0)}) := ⟨(-1, 1), hmemD le_rfl (by norm_num) (by norm_num)⟩
  let c₃ : ↥(kiteDeltaSet \ {(0, 0)}) :=
    ⟨(-1 / 2, 0), hmemD (by norm_num) (by norm_num) (by norm_num)⟩
  have htriple (p : ℝ × ℝ) (hpy : p ≠ y₀.1) :
      det p c₁.1 ≠ 0 ∨ det p c₂.1 ≠ 0 ∨ det p c₃.1 ≠ 0 := by
    by_contra h; push Not at h; dsimp [det, c₁, c₂, c₃] at h
    have hx : p.1 = y₀.1.1 := by linarith
    exact hpy (Prod.ext hx (by rw [hx] at h; linarith))
  obtain ⟨v₀, w, hv₀w⟩ : ∃ v₀ w : ↥(kiteDeltaSet \ {(0, 0)}), det v₀.1 w.1 ≠ 0 := by
    by_cases h1 : c₁ = y₀
    · exact ⟨c₂, c₃, fun hd ↦ by dsimp [det, c₂, c₃] at hd; rw [← h1] at hd; norm_num [c₁] at hd⟩
    · rcases htriple c₁.1 (fun h ↦ h1 (Subtype.ext h)) with h | h | h
      · exact absurd (by dsimp [det]; ring) h
      exacts [⟨c₁, c₂, h⟩, ⟨c₁, c₃, h⟩]
  have hvw := hjoin hv₀w
  have hto (u : ↥(kiteDeltaSet \ {(0, 0)})) (hu : u ≠ y₀) : JoinedIn (Set.univ \ {y₀}) v₀ u := by
    by_cases huv : det u.1 v₀.1 ≠ 0; · exact (hjoin huv).2.2.symm
    exact hvw.2.2.trans (hjoin fun h0 ↦ by
      push Not at huv; dsimp [det] at huv h0 hv₀w
      exact hu (Subtype.ext (Prod.ext
        (mul_right_cancel₀ hv₀w <| by
          linear_combination (v₀.1.1 - y₀.1.1) * h0 - (w.1.1 - y₀.1.1) * huv)
        (mul_right_cancel₀ hv₀w <| by
          linear_combination (v₀.1.2 - y₀.1.2) * h0 - (w.1.2 - y₀.1.2) * huv)))).2.2.symm
  exact isPathConnected_iff.2 ⟨⟨v₀, trivial, hvw.1⟩,
    fun a ha b hb ↦ (hto a ha.2).symm.trans (hto b hb.2)⟩

/-- Topological repair (`main.tex` L1829–1830): no continuous bijection on `KiteSpace` satisfies
`kiteH' ∘ f = kiteH`. -/
theorem not_continuous_bijection_kite_commuting :
    ¬ ∃ f : KiteSpace → KiteSpace,
      Continuous f ∧ Function.Bijective f ∧ ∀ x : KiteSpace, kiteH' (f x) = kiteH x := by
  rintro ⟨f, hf, hbij, hcomm⟩
  let e : KiteSpace ≃ₜ KiteSpace :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hbij) hf
  let PTail : Type := ↥{x : KiteSpace | 0 < x.1.1}
  let PDelta : Type := ↥(kiteDeltaSet \ {(0, 0)})
  have hH_neg {q : KiteSpace} (hq : kiteH q = -1) : q.1.1 < 0 := by_contra fun h ↦ by
    simp [kiteH, not_lt.1 h] at hq; split_ifs at hq <;> norm_num at hq
  have hH_pos {q : KiteSpace} (hq : kiteH q = 1) : 0 < q.1.1 := by_contra fun h ↦ by
    simp [kiteH, h] at hq; split_ifs at hq <;> norm_num at hq
  have he_delta (x : PTail) : (e x.1).1 ∈ kiteDeltaSet \ {(0, 0)} :=
    have hlt : (e x.1).1.1 < 0 := hH_neg (by
      have h : kiteH' (e x.1) = kiteH x.1 := hcomm x.1
      linarith [h, kiteH_of_pos x.2, kiteH'_apply (e x.1)])
    (e x.1).2.elim (fun hd ↦ ⟨hd, fun h ↦ by linarith [congrArg Prod.fst h]⟩)
      fun ht ↦ by rw [mem_kiteTailSet_iff] at ht; linarith [ht.1.1]
  have hdelta_pos (y : PDelta) : 0 < (e.symm ⟨y.1, Or.inl y.2.1⟩).1.1 := by
    have hyneg : y.1.1 < 0 := lt_of_le_of_ne y.2.1.2.1 fun h0 ↦
      y.2.2 (Prod.ext h0 (abs_nonpos_iff.1 (by simpa [h0] using y.2.1.2.2)))
    refine hH_pos <| by
      have h := hcomm (e.symm ⟨y.1, Or.inl y.2.1⟩)
      rw [show f (e.symm _) = e (e.symm _) from rfl, e.apply_symm_apply, kiteH'_apply,
        kiteH_of_neg hyneg] at h; linarith
  let φ : PTail ≃ₜ PDelta :=
    ⟨⟨fun x ↦ ⟨(e x.1).1, he_delta x⟩, fun y ↦ ⟨e.symm ⟨y.1, Or.inl y.2.1⟩, hdelta_pos y⟩,
        fun x ↦ Subtype.ext (e.symm_apply_apply x.1), fun y ↦ Subtype.ext
          (congrArg (fun p : KiteSpace ↦ p.1) (e.apply_symm_apply ⟨y.1, Or.inl y.2.1⟩))⟩,
      (continuous_subtype_val.comp (e.continuous.comp continuous_subtype_val)).subtype_mk _,
      (e.symm.continuous.comp (continuous_subtype_val.subtype_mk _)).subtype_mk _⟩
  let mkTail (r : ℝ) (hr : 0 < r ∧ r ≤ 1) : PTail :=
    ⟨⟨(r, 0), Or.inr ((mem_kiteTailSet_iff _).2 ⟨⟨hr.1.le, hr.2⟩, rfl⟩)⟩, hr.1⟩
  let x₁ := mkTail (1 / 2) (by norm_num)
  have hpre_tail : IsPreconnected (Set.univ \ {x₁} : Set PTail) := by
    have him : φ.symm '' (Set.univ \ {φ x₁}) = Set.univ \ {x₁} := by
      rw [Set.image_sdiff φ.symm.injective, Set.image_univ, φ.symm.surjective.range_eq,
        Set.image_singleton, φ.symm_apply_apply]
    exact him ▸ (isPathConnected_kiteDeltaPunctured (φ x₁)).isConnected.isPreconnected.image
      φ.symm φ.symm.continuous.continuousOn
  have hsub : (Set.univ \ {x₁} : Set PTail) ⊆ {x | x.1.1.1 < 1 / 2} ∪ {x | 1 / 2 < x.1.1.1} := by
    intro x hx
    rcases lt_or_gt_of_ne (fun h : x.1.1.1 = 1 / 2 ↦ hx.2 <| Subtype.ext <| Subtype.ext <|
      Prod.ext h <| x.1.2.elim (fun hd ↦ absurd (show 0 < x.1.1.1 from x.2) (not_lt.2 hd.2.1))
        fun ht ↦ ((mem_kiteTailSet_iff _).1 ht).2) with h | h <;> [exact Or.inl h; exact Or.inr h]
  have hmk (r : ℝ) (hr : 0 < r ∧ r ≤ 1) (hne : r ≠ 1 / 2) : mkTail r hr ∈ Set.univ \ {x₁} :=
    ⟨trivial, fun h ↦ hne (congrArg (fun p : PTail ↦ p.1.1.1) h)⟩
  have hfst : Continuous (fun x : PTail ↦ x.1.1.1) :=
    continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)
  obtain ⟨x, _, h1, h2⟩ := hpre_tail {x | x.1.1.1 < 1 / 2} {x | 1 / 2 < x.1.1.1}
    (isOpen_lt hfst continuous_const) (isOpen_lt continuous_const hfst) hsub
    ⟨mkTail (1 / 4) (by norm_num), hmk _ (by norm_num) (by norm_num), by norm_num [mkTail]⟩
    ⟨mkTail (3 / 4) (by norm_num), hmk _ (by norm_num) (by norm_num), by norm_num [mkTail]⟩
  exact lt_asymm (show x.1.1.1 < 1 / 2 from h1) (show 1 / 2 < x.1.1.1 from h2)

/-- No homeomorphism `e : KiteSpace ≃ₜ KiteSpace` commutes with the opposite sensors
(`kiteH' ∘ e = kiteH`). -/
theorem not_homeomorph_kite_commuting :
    ¬ ∃ e : KiteSpace ≃ₜ KiteSpace, ∀ x : KiteSpace, kiteH' (e x) = kiteH x :=
  fun ⟨e, hc⟩ ↦ not_continuous_bijection_kite_commuting ⟨e, e.continuous, e.bijective, hc⟩

private noncomputable def kiteWalkPt (f g : I → ℝ × ℝ) (r : ℝ) : ℝ × ℝ :=
  if r ≤ 2 then f (clampI (1 - |r - 1|)) else g (clampI (r - 2))
private lemma continuous_kiteWalkPt {f g : I → ℝ × ℝ} (hf : Continuous f) (hg : Continuous g)
    (hf0 : f 0 = (0, 0)) (hg0 : g 0 = (0, 0)) : Continuous (kiteWalkPt f g) :=
  Continuous.if_le (hf.comp (continuous_clampI (α := ℝ) (by fun_prop)))
    (hg.comp (continuous_clampI (α := ℝ) (by fun_prop))) continuous_id continuous_const
    fun _ h ↦ by rw [clampI_of_nonpos (by rw [h]; norm_num),
      clampI_of_nonpos (by rw [h]; norm_num), hf0, hg0]
private lemma kiteWalkPt_first {f g : I → ℝ × ℝ} {r : ℝ} (s : I) (hrs : (s : ℝ) = r) :
    kiteWalkPt f g r = f s := by
  subst hrs; dsimp [kiteWalkPt]
  rw [ite_eq_left_iff.2 (fun h ↦ (h (s.2.2.trans (by norm_num))).elim),
    show clampI (1 - |(s : ℝ) - 1|) = s from Subtype.ext <| by
      rw [show 1 - |(s : ℝ) - 1| = (s : ℝ) by rw [abs_of_nonpos (sub_nonpos.2 s.2.2)]; ring]
      exact clampI_of_mem s.2.1 s.2.2]
private lemma kiteWalkPt_second {f g : I → ℝ × ℝ} {r : ℝ} (s : I) (hs : 0 < (s : ℝ))
    (hrs : 2 + (s : ℝ) = r) : kiteWalkPt f g r = g s := by
  subst hrs; dsimp [kiteWalkPt]
  rw [ite_eq_right_iff.2 (fun h ↦ (not_lt.2 h (by linarith)).elim),
    show clampI (2 + (s : ℝ) - 2) = s from Subtype.ext <| by
      rw [add_sub_cancel_left]; exact clampI_of_mem s.2.1 s.2.2]

/-- Equivalent, fully reachable environments on `KiteSpace` with sensors `kiteH` and `kiteH'`
admitting no `EnvHomomorphism` in either direction (`main.tex` L1830–1833). -/
theorem exists_fullyReachable_histEquiv_kite :
    ∃ (𝒰 : Type) (_ : TopologicalSpace 𝒰) (_ : ControlSpace 𝒰)
      (E E' : Environment.{0} 𝒰 ℝ),
      E.X = KiteSpace ∧ E'.X = KiteSpace ∧ E.IsFullyReachable ∧ E'.IsFullyReachable ∧
        HistEquiv E E' ∧ IEquiv E E' ∧
        ¬ Nonempty (EnvHomomorphism E E') ∧ ¬ Nonempty (EnvHomomorphism E' E) := by
  let 𝒰 := (TopoSignalSubspace.univSubspace Bool).Elem
  let tailCurve : I → ℝ × ℝ := fun s ↦ ((s : ℝ), 0)
  have hD (s : I) : kiteCurve s ∈ kiteDeltaSet ∪ kiteTailSet := Or.inl (kiteCurve_mem_delta s).1
  have hT (s : I) : tailCurve s ∈ kiteDeltaSet ∪ kiteTailSet :=
    Or.inr ((mem_kiteTailSet_iff _).2 ⟨s.2, rfl⟩)
  let dur : 𝒰 → ℝ := fun u ↦ (ControlSpace.duration u : ℝ)
  let mkAct (f g : I → ℝ × ℝ) (hf : ∀ s, f s ∈ kiteDeltaSet ∪ kiteTailSet)
      (hg : ∀ s, g s ∈ kiteDeltaSet ∪ kiteTailSet) (hfc : Continuous f) (hgc : Continuous g)
      (hf0 : f 0 = (0, 0)) (hg0 : g 0 = (0, 0)) : InitPathAction 𝒰 KiteSpace kiteOrigin :=
    have hm (r : ℝ) : kiteWalkPt f g r ∈ kiteDeltaSet ∪ kiteTailSet := by
      dsimp [kiteWalkPt]; split_ifs <;> [exact hf _; exact hg _]
    ⟨fun u ↦ ⟨kiteWalkPt f g (dur u), hm (dur u)⟩, ((continuous_kiteWalkPt hfc hgc hf0
      hg0).subtype_mk hm).comp (NNReal.continuous_coe.comp ControlSpace.continuous_duration),
      Subtype.ext ((kiteWalkPt_first (0 : I) (by simp [dur])).trans hf0)⟩
  let p := mkAct kiteCurve tailCurve hD hT continuous_kiteCurve
    (continuous_subtype_val.prodMk continuous_const) kiteCurve_zero rfl
  let p' := mkAct tailCurve kiteCurve hT hD (continuous_subtype_val.prodMk continuous_const)
    continuous_kiteCurve (by simp [tailCurve]) kiteCurve_zero
  let E : Environment.{0} 𝒰 ℝ := ⟨KiteSpace, kiteOrigin, kiteH, measurable_kiteH, p⟩
  let E' : Environment.{0} 𝒰 ℝ := ⟨KiteSpace, kiteOrigin, kiteH', measurable_kiteH', p'⟩
  obtain ⟨b, _⟩ := ControlSpace.exists_branch_extending (ControlSpace.empty : 𝒰)
  have hdur_at (r : ℝ) (hr : 0 ≤ r) : ∃ u : 𝒰, dur u = r :=
    ⟨b.prefixAt ⟨r, hr⟩, congrArg NNReal.toReal (b.duration_prefixAt ⟨r, hr⟩)⟩
  have hpt1 {f g : I → ℝ × ℝ} (s : I) {u : 𝒰} (h : dur u = s) :
      kiteWalkPt f g (dur u) = f s := kiteWalkPt_first s h.symm
  have hpt2 {f g : I → ℝ × ℝ} (s : I) {u : 𝒰} (hs : 0 < (s : ℝ)) (h : dur u = 2 + s) :
      kiteWalkPt f g (dur u) = g s := kiteWalkPt_second s hs h.symm
  have hx_param (x : KiteSpace) (hx0 : x ≠ kiteOrigin) :
      (∃ s : I, 0 < (s : ℝ) ∧ kiteCurve s = x.1) ∨
      (∃ s : I, 0 < (s : ℝ) ∧ tailCurve s = x.1) :=
    x.2.elim (fun hxD ↦ Or.inl (kiteCurve_surj hxD fun h ↦ hx0 (Subtype.ext h)))
      fun hxT ↦ by rw [mem_kiteTailSet_iff] at hxT; exact Or.inr ⟨⟨x.1.1, hxT.1⟩,
        lt_of_le_of_ne hxT.1.1 fun h ↦ hx0 (Subtype.ext (Prod.ext h.symm hxT.2)),
        Prod.ext rfl hxT.2.symm⟩
  have hReach {f g : I → ℝ × ℝ} (p₀ : InitPathAction 𝒰 KiteSpace kiteOrigin)
      (hp₀ : ∀ u : 𝒰, (p₀ u).1 = kiteWalkPt f g (dur u))
      (hcov : ∀ x ≠ kiteOrigin, (∃ s : I, 0 < (s : ℝ) ∧ f s = x.1) ∨
        (∃ s : I, 0 < (s : ℝ) ∧ g s = x.1)) : ∀ x : KiteSpace, ∃ u : 𝒰, p₀ u = x := fun x ↦ by
    by_cases hx0 : x = kiteOrigin; · exact ⟨ControlSpace.empty, hx0 ▸ p₀.apply_empty⟩
    rcases hcov x hx0 with ⟨s, _, hs⟩ | ⟨s, hsp, hs⟩
    · obtain ⟨u, hu⟩ := hdur_at s s.2.1
      exact ⟨u, Subtype.ext ((hp₀ u).trans ((hpt1 s hu).trans hs))⟩
    · obtain ⟨u, hu⟩ := hdur_at (2 + s) (by linarith [s.2.1])
      exact ⟨u, Subtype.ext ((hp₀ u).trans ((hpt2 s hsp hu).trans hs))⟩
  have hReachE : E.IsFullyReachable :=
    (Environment.isFullyReachable_iff E).2 (hReach p (fun _ ↦ rfl) hx_param)
  have hReachE' : E'.IsFullyReachable := (Environment.isFullyReachable_iff E').2
    (hReach p' (fun _ ↦ rfl) fun x hx ↦ (hx_param x hx).symm)
  have hSens : E.h ∘ E.p = E'.h ∘ E'.p := funext fun u ↦ by
    set r := dur u; let s : I := if r ≤ 2 then clampI (1 - |r - 1|) else clampI (r - 2)
    have hW (f g : I → ℝ × ℝ) : kiteWalkPt f g r = if r ≤ 2 then f s else g s := by
      dsimp [s, kiteWalkPt]; split_ifs <;> rfl
    have hWp : (p u).1 = if r ≤ 2 then kiteCurve s else tailCurve s := hW _ _
    have hWp' : (p' u).1 = if r ≤ 2 then tailCurve s else kiteCurve s := hW _ _
    change kiteH (p u) = kiteH' (p' u)
    rcases eq_or_lt_of_le s.2.1 with hs0 | hspos
    · have hs : s = 0 := Subtype.ext hs0.symm
      rw [show p u = kiteOrigin from Subtype.ext (by
          rw [hWp, hs]; split_ifs <;> simp [kiteCurve_zero, tailCurve]),
        show p' u = kiteOrigin from Subtype.ext (by
          rw [hWp', hs]; split_ifs <;> simp [kiteCurve_zero, tailCurve]),
        kiteH_origin, kiteH'_origin]
    · by_cases hr : r ≤ 2
      · rw [kiteH_of_neg (by rw [hWp]; simp [hr, (kiteCurve_mem_delta s).2.1 hspos]),
          kiteH'_apply, kiteH_of_pos (by rw [hWp']; simp [hr, tailCurve, hspos])]
      · rw [kiteH_of_pos (by rw [hWp]; simp [hr, tailCurve, hspos]), kiteH'_apply,
          kiteH_of_neg (by rw [hWp']; simp [hr, (kiteCurve_mem_delta s).2.1 hspos])]; ring
  have hHist : HistEquiv E E' := (histEquiv_iff_sensor_comp_eq E E').2 hSens
  obtain ⟨t₁, htx, hty⟩ := peano_surjective 1 0 ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩
  let s₀ : I := ⟨1 / 2 + (t₁ : ℝ) / 2, by linarith [t₁.2.1], by linarith [t₁.2.2]⟩
  have hs₀_hi : (s₀ : ℝ) < 1 := by
    have : (t₁ : ℝ) < 1 := lt_of_le_of_ne t₁.2.2 fun h ↦ by
      have ht1 : t₁ = 1 := Subtype.ext h; subst ht1; simp [peano_one] at hty
    dsimp [s₀]; linarith
  have hcurve_eq : kiteCurve s₀ = kiteCurve 1 := by
    rw [kiteCurve_eq_kiteShellMap (n := 0) (by dsimp [s₀]; linarith [t₁.2.1])
      (by simpa using hs₀_hi.le), kiteCurve_one]; dsimp only [kiteShellMap]
    rw [show clampI ((2 : ℝ) ^ 1 * s₀ - 1) = t₁ from Subtype.ext (by
      rw [show (2 : ℝ) ^ 1 * (s₀ : ℝ) - 1 = (t₁ : ℝ) by dsimp [s₀]; ring]
      exact clampI_of_mem t₁.2.1 t₁.2.2), htx, hty]; norm_num
  have hno {A B : Environment.{0} 𝒰 ℝ} (u₁ u₂ : 𝒰) :
      A.p u₁ = A.p u₂ → B.p u₁ ≠ B.p u₂ → ¬ Nonempty (EnvHomomorphism A B) :=
    fun hA hB ⟨f⟩ ↦ hB (by rw [← f.map_act u₁, ← f.map_act u₂, hA])
  obtain ⟨u₁, hu₁⟩ := hdur_at s₀ s₀.2.1; obtain ⟨u₂, hu₂⟩ := hdur_at 1 zero_le_one
  obtain ⟨v₁, hv₁⟩ := hdur_at (2 + s₀) (by linarith [s₀.2.1])
  obtain ⟨v₂, hv₂⟩ := hdur_at 3 (by norm_num)
  refine ⟨𝒰, inferInstance, inferInstance, E, E', rfl, rfl, hReachE, hReachE', hHist,
    (equivEquiv E E').2 hHist,
    hno u₁ u₂ (Subtype.ext <| (hpt1 s₀ hu₁).trans (hcurve_eq.trans (hpt1 1 (by simp [hu₂])).symm))
      fun heq ↦ hs₀_hi.ne <| by
      simpa [E', p', mkAct, tailCurve, s₀, hpt1 s₀ hu₁, hpt1 (u := u₂) 1 (by simp [hu₂])]
        using congrArg (fun q : KiteSpace ↦ q.1.1) heq,
    hno v₁ v₂ (Subtype.ext <| (hpt2 s₀ (by dsimp [s₀]; linarith [t₁.2.1]) hv₁).trans
      (hcurve_eq.trans (hpt2 1 zero_lt_one (by norm_num [hv₂])).symm)) fun heq ↦ hs₀_hi.ne <| by
      simpa [E, p, mkAct, tailCurve, s₀, hpt2 s₀ (by dsimp [s₀]; linarith [t₁.2.1]) hv₁,
        hpt2 (u := v₂) 1 zero_lt_one (by norm_num [hv₂])]
        using congrArg (fun q : KiteSpace ↦ q.1.1) heq⟩
end KiteExample

/-! ### Bisimulation (`def:Bisimulation`, `thm:Bisimulation`) -/
section BisimulationTheorem
variable {𝒰 : Type u𝒰} {Y : Type*} [TopologicalSpace 𝒰] [ControlSpace 𝒰] [MeasurableSpace Y]

/-- A bisimulation relation $R \subseteq X \times X'$ between full environments $E$ and $E'$
(`def:Bisimulation`, fixing the $h(x)=h(x')$ and $p(\bar u, x')$ typos in `main.tex`
L1848–1849). -/
def IsBisimulation (E : FullEnvironment.{u₁} 𝒰 Y) (E' : FullEnvironment.{u₂} 𝒰 Y)
    (R : E.X → E'.X → Prop) : Prop :=
  R E.x₀ E'.x₀ ∧ ∀ x x', R x x' → E.h x = E'.h x' ∧ ∀ u : 𝒰, R (E.p u x) (E'.p u x')
theorem isBisimulation_def (E : FullEnvironment.{u₁} 𝒰 Y) (E' : FullEnvironment.{u₂} 𝒰 Y)
    (R : E.X → E'.X → Prop) : IsBisimulation E E' R ↔ R E.x₀ E'.x₀ ∧
      ∀ x x', R x x' → E.h x = E'.h x' ∧ ∀ u : 𝒰, R (E.p u x) (E'.p u x') := Iff.rfl
theorem IsBisimulation.rel_init {E : FullEnvironment.{u₁} 𝒰 Y} {E' : FullEnvironment.{u₂} 𝒰 Y}
    {R : E.X → E'.X → Prop} (hR : IsBisimulation E E' R) : R E.x₀ E'.x₀ := hR.1
theorem IsBisimulation.rel_sensor {E : FullEnvironment.{u₁} 𝒰 Y} {E' : FullEnvironment.{u₂} 𝒰 Y}
    {R : E.X → E'.X → Prop} (hR : IsBisimulation E E' R) {x : E.X} {x' : E'.X}
    (hxx' : R x x') : E.h x = E'.h x' := (hR.2 x x' hxx').1
theorem IsBisimulation.rel_act {E : FullEnvironment.{u₁} 𝒰 Y} {E' : FullEnvironment.{u₂} 𝒰 Y}
    {R : E.X → E'.X → Prop} (hR : IsBisimulation E E' R) {x : E.X} {x' : E'.X}
    (hxx' : R x x') (u : 𝒰) : R (E.p u x) (E'.p u x') := (hR.2 x x' hxx').2 u

/-- Full environments are historically equivalent iff there exists a bisimulation between them
(`thm:Bisimulation`). -/
theorem histEquiv_iff_exists_bisimulation [ClosedUnderAppend 𝒰]
    (E : FullEnvironment.{u₁} 𝒰 Y) (E' : FullEnvironment.{u₂} 𝒰 Y) :
    HistEquiv E.toEnvironment E'.toEnvironment ↔
      ∃ R : E.X → E'.X → Prop, IsBisimulation E E' R := by
  rw [histEquiv_iff_sensor_comp_eq]; refine ⟨fun hEq ↦ ?_, fun ⟨R, hR⟩ ↦ funext fun u ↦ ?_⟩
  · refine ⟨fun x x' ↦ ∃ u : 𝒰, x = E.p u E.x₀ ∧ x' = E'.p u E'.x₀,
      ⟨ControlSpace.empty, (E.p.apply_empty E.x₀).symm, (E'.p.apply_empty E'.x₀).symm⟩, ?_⟩
    rintro x x' ⟨u, rfl, rfl⟩
    refine ⟨?_, fun u₁ ↦ ⟨ClosedUnderAppend.append u u₁, (E.p.apply_append u u₁ E.x₀).symm,
      (E'.p.apply_append u u₁ E'.x₀).symm⟩⟩
    have hcon := congrFun hEq u
    change E.h (E.toEnvironment.p u) = E'.h (E'.toEnvironment.p u) at hcon
    rwa [FullEnvironment.toEnvironment_p_apply, FullEnvironment.toEnvironment_p_apply] at hcon
  · change E.h (E.toEnvironment.p u) = E'.h (E'.toEnvironment.p u)
    rw [FullEnvironment.toEnvironment_p_apply, FullEnvironment.toEnvironment_p_apply]
    exact hR.rel_sensor (hR.rel_act hR.rel_init u)

/-- Full environments are $\mathcal{I}$-equivalent iff there exists a bisimulation between them
(`thm:Bisimulation`). -/
theorem iEquiv_iff_exists_bisimulation [ClosedUnderAppend 𝒰]
    (E : FullEnvironment.{u₁} 𝒰 Y) (E' : FullEnvironment.{u₂} 𝒰 Y) :
    IEquiv E.toEnvironment E'.toEnvironment ↔ ∃ R : E.X → E'.X → Prop, IsBisimulation E E' R :=
  (equivEquiv E.toEnvironment E'.toEnvironment).trans (histEquiv_iff_exists_bisimulation E E')

private local instance instControlSpaceNNReal : ControlSpace ℝ≥0 where
  empty := 0; duration u := u; take u t := min t u; drop u t := u - t
  duration_empty := rfl; eq_empty_of_duration_eq_zero h := h; duration_take _ _ := rfl
  duration_drop _ _ := rfl; drop_zero := tsub_zero; take_of_ge ht := min_eq_right ht
  take_take _ _ _ := (min_assoc _ _ _).symm
  exists_extension u := ⟨u + 1, le_rfl, min_eq_left le_self_add⟩
  continuous_duration := continuous_id; continuous_take := continuous_snd.min continuous_fst
private local instance instClosedUnderAppendNNReal : ClosedUnderAppend ℝ≥0 where
  append := (· + ·); duration_append _ _ := rfl; take_append_left _ _ := min_eq_left le_self_add
  drop_append_left _ _ := add_tsub_cancel_left _ _
  take_append_drop u t := by
    change min t u + (u - t) = u
    rcases le_total t u with h | h; · simp [min_eq_left h, add_tsub_cancel_of_le h]
    · simp [min_eq_right h, tsub_eq_zero_of_le h]

/-- Non-vacuity witness: a bisimulation between full environments on `Fin 2` where neither
direction admits a `FullEnvHomomorphism`. -/
theorem exists_bisimulation_without_homomorphism :
    ∃ (𝒰 : Type) (_ : TopologicalSpace 𝒰) (_ : ControlSpace 𝒰) (_ : ClosedUnderAppend 𝒰)
      (E E' : FullEnvironment.{0} 𝒰 ℝ) (R : E.X → E'.X → Prop),
      IsBisimulation E E' R ∧ HistEquiv E.toEnvironment E'.toEnvironment ∧
        IEquiv E.toEnvironment E'.toEnvironment ∧
        ¬ Nonempty (FullEnvHomomorphism E E') ∧ ¬ Nonempty (FullEnvHomomorphism E' E) := by
  let E : FullEnvironment.{0} ℝ≥0 ℝ :=
    ⟨Fin 2, 0, fun x ↦ if x = 0 then 0 else 1, .of_discrete, PathAction.trivial ℝ≥0 _⟩
  let E' : FullEnvironment.{0} ℝ≥0 ℝ :=
    ⟨Fin 2, 0, fun x ↦ if x = 0 then 0 else 2, .of_discrete, PathAction.trivial ℝ≥0 _⟩
  let R : E.X → E'.X → Prop := fun x x' ↦ x = 0 ∧ x' = 0
  have hBis : IsBisimulation E E' R := ⟨⟨rfl, rfl⟩, fun x x' ⟨hx, hx'⟩ ↦
    ⟨by simp [E, E', hx, hx'], fun _ ↦ ⟨by simp [E, PathAction.trivial_apply, hx],
      by simp [E', PathAction.trivial_apply, hx']⟩⟩⟩
  have hno {A B : FullEnvironment.{0} ℝ≥0 ℝ} (x : A.X) (hd : ∀ y : B.X, A.h x ≠ B.h y) :
      ¬ Nonempty (FullEnvHomomorphism A B) := fun ⟨f⟩ ↦ hd (f x) (f.map_sensor x)
  refine ⟨ℝ≥0, inferInstance, inferInstance, inferInstance, E, E', R, hBis,
    (histEquiv_iff_exists_bisimulation E E').2 ⟨R, hBis⟩,
    (equivEquiv E.toEnvironment E'.toEnvironment).2
      ((histEquiv_iff_exists_bisimulation E E').2 ⟨R, hBis⟩),
    hno 1 fun y ↦ by fin_cases y <;> norm_num [E, E'],
    hno 1 fun y ↦ by fin_cases y <;> norm_num [E, E']⟩

end BisimulationTheorem
end Papers.arxiv_2402_18323
