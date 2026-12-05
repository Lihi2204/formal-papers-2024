module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Rodríguez-Arenas, Jochen
   Wengenroth, "Smirnov-decompositions of vector fields", arXiv:2405.13406,
   https://arxiv.org/abs/2405.13406. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_13406.CurveMeasurability
public import Papers.arxiv_2405_13406.SignedMeasureProd

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Smirnov Decompositions of Vector Fields: Vertical Strip Geometry of Lifted Curves

Analysis of the $1$-Lipschitz curves $\gamma \in K_\ell^+$ appearing in the Smirnov decomposition
of the lifted $(n+1)$-dimensional divergence-free charge $\mu^+ = (\mu \otimes (\delta_0 -
\delta_\ell), -\sigma \otimes \lambda^1|_{[0,\ell]})$ from Section 4 of `arXiv:2405.13406`
(Alberto Rodríguez-Arenas and Jochen Wengenroth, *Smirnov-decompositions of vector fields*), proved
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2405_13406.piProjCurve`: continuous projection $K_\ell(\mathbb{R}^{n+1}) \to
  K_\ell(\mathbb{R}^n)$ sending $\gamma \mapsto \pi \circ \gamma$.
* `Papers.arxiv_2405_13406.HasStripVerticalSlope`: vertical-slope and strip-confinement condition
  satisfied by $\nu^+$-almost every lifted curve $\gamma \in K_\ell^+$.
* `Papers.arxiv_2405_13406.stripBaseDomain`: measurable domain $D \subseteq K_\ell^+$ of curves
  meeting the base hyperplane $\mathbb{R}^n \times \{0\}$ positively.
* `Papers.arxiv_2405_13406.baseZeroSet_ordConnected`,
  `Papers.arxiv_2405_13406.piProj_curveExt_const_off_baseZeroSet`: characterization of
  $\gamma^{-1}(\mathbb{R}^n \times \{0\})$ as an interval $[\alpha(\gamma), \beta(\gamma)]$,
  outside which $\pi \circ \gamma$ is locally constant (so $\pi \circ \gamma$ coincides with its
  clamped reparametrization).
* `Papers.arxiv_2405_13406.chargePair_curveCharge_piProjCurve_eq_baseIndicator`,
  `Papers.arxiv_2405_13406.curveLength_piProjCurve_le_baseVariation`: exact base-slice pairing
  identity and length-variation inequality used in Theorem 2.2.

## Source correspondence

* Section 4 (`SmirnovDecomposition-arxiv.tex`, lines 1211–1336): verticality of $\nu^+$-almost
  every curve in $S = \mathbb{R}^n \times (0, \ell)$, convexity of
  $\gamma^{-1}(\mathbb{R}^n \times \{0\}) = [\alpha(\gamma), \beta(\gamma)]$, identification of
  $\pi \circ \gamma$ with the clamped curve $\tilde{\gamma}$, and reduction of the base integral on
  $D$.

## Formalization Notes

None.
-/

public section

open scoped ENNReal InnerProductSpace MeasureTheory NNReal Topology
open Filter MeasureTheory Set

namespace Papers.arxiv_2405_13406

/-! ### Projection of Curves from $\mathbb{R}^{n+1}$ to $\mathbb{R}^n$ -/

section Projection

/-- Continuous projection $K_\ell(\mathbb{R}^{n+1}) \to K_\ell(\mathbb{R}^n)$ sending
$\gamma \mapsto \pi \circ \gamma$, where $\pi : \mathbb{R}^{n+1} \to \mathbb{R}^n$ drops the
$(n+1)$-th coordinate. -/
noncomputable def piProjCurve {n : ℕ} {ℓ : ℝ} (_hℓ : 0 < ℓ)
    (γ : CurveSpace (n + 1) ℓ) : CurveSpace n ℓ where
  val := ⟨fun t ↦ piProj n (γ.1 t), (piProj_cont n).comp γ.1.continuous⟩
  property := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro s t
    simp only [NNReal.coe_one, one_mul, ContinuousMap.coe_mk, dist_eq_norm, ← map_sub]
    exact (norm_piProj_le n _).trans (by
      simpa [dist_eq_norm] using lipschitzWith_iff_dist_le_mul.mp γ.2 s t)

@[simp]
theorem piProjCurve_apply {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ) (γ : CurveSpace (n + 1) ℓ)
    (t : Icc (0 : ℝ) ℓ) :
    (piProjCurve hℓ γ).1 t = piProj n (γ.1 t) := by
  unfold piProjCurve; rfl

@[simp]
theorem curveExt_piProjCurve {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ) (γ : CurveSpace (n + 1) ℓ) (t : ℝ) :
    curveExt hℓ (piProjCurve hℓ γ) t = piProj n (curveExt hℓ γ t) := by
  simp [curveExt_def, piProjCurve]

@[continuity, fun_prop]
theorem continuous_piProjCurve {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ) :
    Continuous (piProjCurve (n := n) hℓ) := by
  rw [Metric.continuous_iff]
  intro γ₁ ε hε
  refine ⟨ε, hε, fun {γ₂} hdist ↦ ?_⟩
  rw [Subtype.dist_eq, ContinuousMap.dist_lt_iff hε] at hdist ⊢
  intro t
  calc dist ((piProjCurve hℓ γ₂).1 t) ((piProjCurve hℓ γ₁).1 t)
    _ = ‖piProj n (γ₂.1 t - γ₁.1 t)‖ := by simp [dist_eq_norm, map_sub]
    _ ≤ ‖γ₂.1 t - γ₁.1 t‖ := norm_piProj_le n _
    _ = dist (γ₂.1 t) (γ₁.1 t) := (dist_eq_norm _ _).symm
    _ < ε := hdist t

theorem measurable_piProjCurve {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ) :
    Measurable (piProjCurve (n := n) hℓ) :=
  (continuous_piProjCurve hℓ).measurable

end Projection

/-! ### Strip Verticality, Base-Zero Convexity, and Reduction Identities -/

section StripGeometry

private lemma norm_deriv_curveExt_le {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ) (γ : CurveSpace n ℓ)
    (t : ℝ) : ‖deriv (curveExt hℓ γ) t‖ ≤ 1 := by
  simpa using norm_deriv_le_of_lipschitz (curveExt_lipschitzWith hℓ γ)

private lemma piProj_lipschitzWith (n : ℕ) : LipschitzWith 1 (piProj n) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  simp only [NNReal.coe_one, one_mul, dist_eq_norm, ← map_sub]
  exact norm_piProj_le n (x - y)

private lemma lastProj_lipschitzWith (n : ℕ) : LipschitzWith 1 (lastProj n) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  simp only [NNReal.coe_one, one_mul, Real.dist_eq, ← map_sub]
  exact abs_lastProj_le n (x - y)

private lemma piProj_curveExt_lipschitzWith {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    (γ : CurveSpace (n + 1) ℓ) :
    LipschitzWith 1 (fun t ↦ piProj n (curveExt hℓ γ t)) :=
  LipschitzWith.mk_one fun s t ↦ by
    rw [dist_eq_norm, ← map_sub]
    exact (norm_piProj_le n _).trans (by
      simpa [dist_eq_norm] using lipschitzWith_iff_dist_le_mul.mp (curveExt_lipschitzWith hℓ γ) s t)

private lemma lastProj_curveExt_lipschitzWith {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    (γ : CurveSpace (n + 1) ℓ) :
    LipschitzWith 1 (fun t ↦ lastProj n (curveExt hℓ γ t)) :=
  LipschitzWith.mk_one fun s t ↦ by
    rw [Real.dist_eq, ← map_sub]
    exact (abs_lastProj_le n _).trans (by
      simpa [dist_eq_norm] using lipschitzWith_iff_dist_le_mul.mp (curveExt_lipschitzWith hℓ γ) s t)

private lemma ae_deriv_piProj_and_lastProj {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    (γ : CurveSpace (n + 1) ℓ) :
    ∀ᵐ t : ℝ,
      deriv (fun s ↦ piProj n (curveExt hℓ γ s)) t = piProj n (deriv (curveExt hℓ γ) t) ∧
        deriv (fun s ↦ lastProj n (curveExt hℓ γ s)) t = lastProj n (deriv (curveExt hℓ γ) t) := by
  filter_upwards [(curveExt_lipschitzWith hℓ γ).ae_differentiableAt] with t ht
  exact ⟨((piProj n).hasFDerivAt.comp_hasDerivAt t ht.hasDerivAt).deriv,
    ((lastProj n).hasFDerivAt.comp_hasDerivAt t ht.hasDerivAt).deriv⟩

/-- Vertical-slope and strip-confinement hypotheses satisfied by $\nu^+$-almost every curve
$\gamma \in K_\ell^+$ with respect to a Hahn decomposition set $P \subseteq \mathbb{R}^n$
for $\mathrm{div}(\mu)$. -/
structure HasStripVerticalSlope {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    (P : Set (EuclideanSpace ℝ (Fin n))) (γ : CurveSpace (n + 1) ℓ) : Prop where
  /-- The $(n+1)$-th coordinate of $\gamma$ stays in $[0, \ell]$. -/
  lastProj_mem_Icc : ∀ t : Icc (0 : ℝ) ℓ, lastProj n (γ.1 t) ∈ Icc (0 : ℝ) ℓ
  /-- On $P \times (0, \ell)$, the vertical derivative is $+1$ a.e. -/
  pos_ae : ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) ℓ)),
    curveExt hℓ γ t ∈ splitCLE n ⁻¹' (P ×ˢ Ioo 0 ℓ) →
      lastProj n (deriv (curveExt hℓ γ) t) = 1
  /-- On $P^c \times (0, \ell)$, the vertical derivative is $-1$ a.e. -/
  neg_ae : ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) ℓ)),
    curveExt hℓ γ t ∈ splitCLE n ⁻¹' (Pᶜ ×ˢ Ioo 0 ℓ) →
      lastProj n (deriv (curveExt hℓ γ) t) = -1

/-- Measurable subset $D \subseteq K_\ell^+$ of curves starting in
$(\mathbb{R}^n \times \{0\}) \cup (P^c \times (0, \ell))$, matching line 1313 of
`arXiv:2405.13406`. -/
def stripBaseDomain {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    (P : Set (EuclideanSpace ℝ (Fin n))) : Set (CurveSpace (n + 1) ℓ) :=
  { γ : CurveSpace (n + 1) ℓ |
    lastProj n (γ.1 ⟨0, left_mem_Icc.mpr hℓ.le⟩) = 0 ∨
      (piProj n (γ.1 ⟨0, left_mem_Icc.mpr hℓ.le⟩) ∈ Pᶜ ∧
        lastProj n (γ.1 ⟨0, left_mem_Icc.mpr hℓ.le⟩) ∈ Ioo 0 ℓ) }

theorem stripBaseDomain_def {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    (P : Set (EuclideanSpace ℝ (Fin n))) :
    stripBaseDomain hℓ P =
      { γ : CurveSpace (n + 1) ℓ |
        lastProj n (γ.1 ⟨0, left_mem_Icc.mpr hℓ.le⟩) = 0 ∨
          (piProj n (γ.1 ⟨0, left_mem_Icc.mpr hℓ.le⟩) ∈ Pᶜ ∧
            lastProj n (γ.1 ⟨0, left_mem_Icc.mpr hℓ.le⟩) ∈ Ioo 0 ℓ) } := by
  unfold stripBaseDomain; rfl

theorem measurableSet_stripBaseDomain {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    {P : Set (EuclideanSpace ℝ (Fin n))} (hP : MeasurableSet P) :
    MeasurableSet (stripBaseDomain hℓ P) := by
  let t₀ : Icc (0 : ℝ) ℓ := ⟨0, left_mem_Icc.mpr hℓ.le⟩
  have hev : Measurable (fun γ : CurveSpace (n + 1) ℓ ↦ γ.1 t₀) :=
    ((continuous_eval_const t₀).comp continuous_subtype_val).measurable
  have h1 : MeasurableSet { γ : CurveSpace (n + 1) ℓ | lastProj n (γ.1 t₀) = 0 } :=
    ((lastProj_cont n).measurable.comp hev) (measurableSet_singleton 0)
  have h2 : MeasurableSet { γ : CurveSpace (n + 1) ℓ | piProj n (γ.1 t₀) ∈ Pᶜ } :=
    ((piProj_cont n).measurable.comp hev) hP.compl
  have h3 : MeasurableSet { γ : CurveSpace (n + 1) ℓ | lastProj n (γ.1 t₀) ∈ Ioo 0 ℓ } :=
    ((lastProj_cont n).measurable.comp hev) measurableSet_Ioo
  exact h1.union (h2.inter h3)

/-- Time set $\{t \in [0, \ell] : \gamma_{n+1}(t) = 0\}$ where a lifted curve meets the base
hyperplane $\mathbb{R}^n \times \{0\}$. -/
def baseZeroSet {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ) (γ : CurveSpace (n + 1) ℓ) : Set ℝ :=
  { t ∈ Icc (0 : ℝ) ℓ | lastProj n (curveExt hℓ γ t) = 0 }

theorem baseZeroSet_def {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ) (γ : CurveSpace (n + 1) ℓ) :
    baseZeroSet hℓ γ = { t ∈ Icc (0 : ℝ) ℓ | lastProj n (curveExt hℓ γ t) = 0 } := by
  unfold baseZeroSet; rfl

theorem isClosed_baseZeroSet {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ) (γ : CurveSpace (n + 1) ℓ) :
    IsClosed (baseZeroSet hℓ γ) :=
  isClosed_Icc.inter (isClosed_eq
    ((lastProj_cont n).comp (curveExt_lipschitzWith hℓ γ).continuous) continuous_const)

theorem baseZeroSet_eq_inter_preimage_base {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    (γ : CurveSpace (n + 1) ℓ) :
    baseZeroSet hℓ γ =
      Icc (0 : ℝ) ℓ ∩ curveExt hℓ γ ⁻¹' (splitCLE n ⁻¹' (univ ×ˢ {0})) := by
  ext t
  simp [baseZeroSet_def]

private lemma lastProj_curveExt_mem_Icc {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    {P : Set (EuclideanSpace ℝ (Fin n))} {γ : CurveSpace (n + 1) ℓ}
    (hstrip : HasStripVerticalSlope hℓ P γ) (t : ℝ) :
    lastProj n (curveExt hℓ γ t) ∈ Icc (0 : ℝ) ℓ := by
  rw [curveExt_def]
  exact hstrip.lastProj_mem_Icc _

private lemma ae_deriv_horiz_zero_on_strip {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    {P : Set (EuclideanSpace ℝ (Fin n))} {γ : CurveSpace (n + 1) ℓ}
    (hstrip : HasStripVerticalSlope hℓ P γ) :
    ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) ℓ)),
      lastProj n (curveExt hℓ γ t) ∈ Ioo 0 ℓ →
        deriv (fun s ↦ piProj n (curveExt hℓ γ s)) t = 0 := by
  have hae_d : ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) ℓ)),
      deriv (fun s ↦ piProj n (curveExt hℓ γ s)) t = piProj n (deriv (curveExt hℓ γ) t) ∧
        deriv (fun s ↦ lastProj n (curveExt hℓ γ s)) t = lastProj n (deriv (curveExt hℓ γ) t) :=
    ae_restrict_of_ae (ae_deriv_piProj_and_lastProj hℓ γ)
  filter_upwards [hae_d, hstrip.pos_ae, hstrip.neg_ae] with t ⟨hdx, _⟩ hpos hneg hz
  have hlast_sq : (lastProj n (deriv (curveExt hℓ γ) t)) ^ 2 = 1 := by
    by_cases hx : piProj n (curveExt hℓ γ t) ∈ P
    · have hmem : curveExt hℓ γ t ∈ splitCLE n ⁻¹' (P ×ˢ Ioo 0 ℓ) := by
        rw [Set.mem_preimage, splitCLE_apply]
        exact ⟨hx, hz⟩
      rw [hpos hmem]; norm_num
    · have hmem : curveExt hℓ γ t ∈ splitCLE n ⁻¹' (Pᶜ ×ˢ Ioo 0 ℓ) := by
        rw [Set.mem_preimage, splitCLE_apply]
        exact ⟨hx, hz⟩
      rw [hneg hmem]; norm_num
  have hsq_sum : ‖piProj n (deriv (curveExt hℓ γ) t)‖ ^ 2 +
      (lastProj n (deriv (curveExt hℓ γ) t)) ^ 2 = ‖deriv (curveExt hℓ γ) t‖ ^ 2 := by
    rw [← norm_sq_snocVec, snocVec_piProj_lastProj]
  have hnorm_le : ‖deriv (curveExt hℓ γ) t‖ ^ 2 ≤ 1 := by
    nlinarith [norm_deriv_curveExt_le hℓ γ t, norm_nonneg (deriv (curveExt hℓ γ) t)]
  have hzero_sq : ‖piProj n (deriv (curveExt hℓ γ) t)‖ ^ 2 ≤ 0 := by linarith
  have hzero_norm : ‖piProj n (deriv (curveExt hℓ γ) t)‖ = 0 := by
    nlinarith [norm_nonneg (piProj n (deriv (curveExt hℓ γ) t))]
  rw [hdx, norm_eq_zero.mp hzero_norm]

private lemma ae_deriv_horiz_zero_and_vert_slope_on_Ioo {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    {P : Set (EuclideanSpace ℝ (Fin n))} {γ : CurveSpace (n + 1) ℓ}
    (hstrip : HasStripVerticalSlope hℓ P γ) {a b : ℝ} (ha0 : 0 ≤ a) (hbℓ : b ≤ ℓ)
    (hstrip_sub : ∀ t ∈ Ioo a b, lastProj n (curveExt hℓ γ t) ∈ Ioo 0 ℓ) :
    (∀ t ∈ Icc a b, piProj n (curveExt hℓ γ t) = piProj n (curveExt hℓ γ a)) ∧
      ((piProj n (curveExt hℓ γ a) ∈ P →
          ∀ t ∈ Icc a b,
            lastProj n (curveExt hℓ γ t) = lastProj n (curveExt hℓ γ a) + (t - a)) ∧
        (piProj n (curveExt hℓ γ a) ∉ P →
          ∀ t ∈ Icc a b,
            lastProj n (curveExt hℓ γ t) = lastProj n (curveExt hℓ γ a) - (t - a))) := by
  let x : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ piProj n (curveExt hℓ γ t)
  let z : ℝ → ℝ := fun t ↦ lastProj n (curveExt hℓ γ t)
  have hx_lip : LipschitzWith 1 x := piProj_curveExt_lipschitzWith hℓ γ
  have hz_lip : LipschitzWith 1 z := lastProj_curveExt_lipschitzWith hℓ γ
  have hx_const : ∀ t ∈ Icc a b, x t = x a := by
    intro t ht
    have hIoo_sub : Ioo a t ⊆ Icc (0 : ℝ) ℓ := fun s hs ↦
      ⟨ha0.trans hs.1.le, (hs.2.le.trans ht.2).trans hbℓ⟩
    have hae_x : ∀ᵐ s ∂(volume.restrict (Ioo a t)), deriv x s = 0 := by
      have hae_sub := ae_restrict_of_ae_restrict_of_subset hIoo_sub
        (ae_deriv_horiz_zero_on_strip hℓ hstrip)
      refine (ae_restrict_iff' measurableSet_Ioo).mpr ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hae_sub] with s hs_imp hs
      exact hs_imp hs (hstrip_sub s ⟨hs.1, hs.2.trans_le ht.2⟩)
    ext j
    have hj_lip : LipschitzWith 1 (fun s ↦ x s j) :=
      LipschitzWith.mk_one fun s₁ s₂ ↦ by
        rw [Real.dist_eq, ← PiLp.sub_apply]
        exact (PiLp.norm_apply_le (x s₁ - x s₂) j).trans (by
          simpa [dist_eq_norm] using lipschitzWith_iff_dist_le_mul.mp hx_lip s₁ s₂)
    have hae_dj : ∀ᵐ s ∂(volume.restrict (Ioo a t)), deriv (fun r ↦ x r j) s = (deriv x s) j := by
      refine ae_restrict_of_ae ?_
      filter_upwards [hx_lip.ae_differentiableAt] with s hs
      have hcomp : (fun r ↦ x r j) = (coordCLM n j) ∘ x := by ext r; simp
      rw [hcomp]
      simpa using ((coordCLM n j).hasFDerivAt.comp_hasDerivAt s hs.hasDerivAt).deriv
    have hae_j0 : ∀ᵐ s ∂(volume.restrict (Ioo a t)), deriv (fun r ↦ x r j) s = 0 := by
      filter_upwards [hae_dj, hae_x] with s h1 h2
      rw [h1, h2]; rfl
    have hderiv_int : ∫ s in a..t, deriv (fun r ↦ x r j) s = 0 := by
      rw [intervalIntegral.integral_of_le ht.1, ← MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc]
      exact integral_eq_zero_of_ae hae_j0
    have hftc : ∫ s in a..t, deriv (fun r ↦ x r j) s = x t j - x a j :=
      (hj_lip.lipschitzOnWith (s := uIcc a t)).absolutelyContinuousOnInterval.integral_deriv_eq_sub
    rw [hderiv_int] at hftc
    linarith
  refine ⟨hx_const, ?_, ?_⟩
  · intro hxP t ht
    have hIoo_sub : Ioo a t ⊆ Icc (0 : ℝ) ℓ := fun s hs ↦
      ⟨ha0.trans hs.1.le, (hs.2.le.trans ht.2).trans hbℓ⟩
    have hae_d : ∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) ℓ)),
        deriv z s = lastProj n (deriv (curveExt hℓ γ) s) :=
      (ae_restrict_of_ae (ae_deriv_piProj_and_lastProj hℓ γ)).mono fun _ h ↦ h.2
    have hae_z : ∀ᵐ s ∂(volume.restrict (Ioo a t)), deriv z s = 1 := by
      have h1 := ae_restrict_of_ae_restrict_of_subset hIoo_sub hae_d
      have h2 := ae_restrict_of_ae_restrict_of_subset hIoo_sub hstrip.pos_ae
      refine (ae_restrict_iff' measurableSet_Ioo).mpr ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp h1,
        (ae_restrict_iff' measurableSet_Ioo).mp h2] with s hdz hpos hs
      rw [hdz hs]
      refine hpos hs ?_
      have hs_ab : s ∈ Ioo a b := ⟨hs.1, hs.2.trans_le ht.2⟩
      have hxs : x s = x a := hx_const s ⟨hs.1.le, hs_ab.2.le⟩
      simp only [Set.mem_preimage, splitCLE_apply, Set.mem_prod, Set.mem_Ioo]
      exact ⟨by simpa [x, hxs] using hxP, by simpa [lastProj_apply] using hstrip_sub s hs_ab⟩
    have hderiv_int : ∫ s in a..t, deriv z s = t - a := by
      rw [intervalIntegral.integral_of_le ht.1, ← MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc,
        integral_congr_ae hae_z, setIntegral_const, smul_eq_mul, mul_one,
        measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr ht.1)]
    have hftc : ∫ s in a..t, deriv z s = z t - z a :=
      (hz_lip.lipschitzOnWith (s := uIcc a t)).absolutelyContinuousOnInterval.integral_deriv_eq_sub
    rw [hderiv_int] at hftc
    linarith
  · intro hxPc t ht
    have hIoo_sub : Ioo a t ⊆ Icc (0 : ℝ) ℓ := fun s hs ↦
      ⟨ha0.trans hs.1.le, (hs.2.le.trans ht.2).trans hbℓ⟩
    have hae_d : ∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) ℓ)),
        deriv z s = lastProj n (deriv (curveExt hℓ γ) s) :=
      (ae_restrict_of_ae (ae_deriv_piProj_and_lastProj hℓ γ)).mono fun _ h ↦ h.2
    have hae_z : ∀ᵐ s ∂(volume.restrict (Ioo a t)), deriv z s = -1 := by
      have h1 := ae_restrict_of_ae_restrict_of_subset hIoo_sub hae_d
      have h2 := ae_restrict_of_ae_restrict_of_subset hIoo_sub hstrip.neg_ae
      refine (ae_restrict_iff' measurableSet_Ioo).mpr ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp h1,
        (ae_restrict_iff' measurableSet_Ioo).mp h2] with s hdz hneg hs
      rw [hdz hs]
      refine hneg hs ?_
      have hs_ab : s ∈ Ioo a b := ⟨hs.1, hs.2.trans_le ht.2⟩
      have hxs : x s = x a := hx_const s ⟨hs.1.le, hs_ab.2.le⟩
      simp only [Set.mem_preimage, splitCLE_apply, Set.mem_prod, Set.mem_compl_iff, Set.mem_Ioo]
      exact ⟨by simpa [x, hxs] using hxPc, by simpa [lastProj_apply] using hstrip_sub s hs_ab⟩
    have hderiv_int : ∫ s in a..t, deriv z s = -(t - a) := by
      rw [intervalIntegral.integral_of_le ht.1, ← MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc,
        integral_congr_ae hae_z, setIntegral_const, smul_eq_mul,
        measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr ht.1)]
      ring
    have hftc : ∫ s in a..t, deriv z s = z t - z a :=
      (hz_lip.lipschitzOnWith (s := uIcc a t)).absolutelyContinuousOnInterval.integral_deriv_eq_sub
    rw [hderiv_int] at hftc
    linarith

/-- For a curve $\gamma$ with vertical slopes in the open strip, the base contact set
$\{t \in [0, \ell] : \gamma_{n+1}(t) = 0\}$ is order-connected (an interval). -/
theorem baseZeroSet_ordConnected {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    {P : Set (EuclideanSpace ℝ (Fin n))} {γ : CurveSpace (n + 1) ℓ}
    (hstrip : HasStripVerticalSlope hℓ P γ) :
    Set.OrdConnected (baseZeroSet hℓ γ) := by
  rw [Set.ordConnected_iff]
  intro t₁ ht₁ t₂ ht₂ ht₁₂ t ht
  refine ⟨⟨ht₁.1.1.trans ht.1, ht.2.trans ht₂.1.2⟩, ?_⟩
  by_contra hne
  have ht_lt₁ : t₁ < t := lt_of_le_of_ne ht.1 fun h ↦ hne (h ▸ ht₁.2)
  have ht_lt₂ : t < t₂ := lt_of_le_of_ne ht.2 fun h ↦ hne (h.symm ▸ ht₂.2)
  let z : ℝ → ℝ := fun s ↦ lastProj n (curveExt hℓ γ s)
  have hz_cont : Continuous z := (lastProj_cont n).comp (curveExt_lipschitzWith hℓ γ).continuous
  let A₁ : Set ℝ := { s ∈ Icc t₁ t | z s = 0 }
  let A₂ : Set ℝ := { s ∈ Icc t t₂ | z s = 0 }
  have hA₁_closed : IsClosed A₁ := isClosed_Icc.inter (isClosed_eq hz_cont continuous_const)
  have hA₂_closed : IsClosed A₂ := isClosed_Icc.inter (isClosed_eq hz_cont continuous_const)
  have hA₁_ne : A₁.Nonempty := ⟨t₁, ⟨le_rfl, ht.1⟩, ht₁.2⟩
  have hA₂_ne : A₂.Nonempty := ⟨t₂, ⟨ht.2, le_rfl⟩, ht₂.2⟩
  let a : ℝ := sSup A₁
  let b : ℝ := sInf A₂
  have hA₁_sub : A₁ ⊆ Icc t₁ t := fun _ h ↦ h.1
  have hA₂_sub : A₂ ⊆ Icc t t₂ := fun _ h ↦ h.1
  have ha_mem : a ∈ A₁ := hA₁_closed.csSup_mem hA₁_ne (bddAbove_Icc.mono hA₁_sub)
  have hb_mem : b ∈ A₂ := hA₂_closed.csInf_mem hA₂_ne (bddBelow_Icc.mono hA₂_sub)
  have ha_lt_t : a < t := lt_of_le_of_ne ha_mem.1.2 fun h ↦ hne (h ▸ ha_mem.2)
  have ht_lt_b : t < b := lt_of_le_of_ne hb_mem.1.1 fun h ↦ hne (h.symm ▸ hb_mem.2)
  have hab : a < b := ha_lt_t.trans ht_lt_b
  have ha0 : 0 ≤ a := ht₁.1.1.trans ha_mem.1.1
  have hbℓ : b ≤ ℓ := hb_mem.1.2.trans ht₂.1.2
  have hz_lip : LipschitzWith 1 z := lastProj_curveExt_lipschitzWith hℓ γ
  have hstrip_ab : ∀ s ∈ Ioo a b, z s ∈ Ioo 0 ℓ := by
    intro s hs
    have hs_ne0 : z s ≠ 0 := by
      intro hzs0
      rcases le_total s t with hst | hts
      · have hsA₁ : s ∈ A₁ := ⟨⟨ha_mem.1.1.trans hs.1.le, hst⟩, hzs0⟩
        exact absurd (le_csSup (bddAbove_Icc.mono hA₁_sub) hsA₁) (not_le.mpr hs.1)
      · have hsA₂ : s ∈ A₂ := ⟨⟨hts, hs.2.le.trans hb_mem.1.2⟩, hzs0⟩
        exact absurd (csInf_le (bddBelow_Icc.mono hA₂_sub) hsA₂) (not_le.mpr hs.2)
    have hs_Icc : z s ∈ Icc 0 ℓ := lastProj_curveExt_mem_Icc hℓ hstrip s
    have hs_pos : 0 < z s := lt_of_le_of_ne hs_Icc.1 (Ne.symm hs_ne0)
    have hdist_le := lipschitzWith_iff_dist_le_mul.mp hz_lip s a
    simp only [NNReal.coe_one, one_mul, Real.dist_eq, ha_mem.2, sub_zero,
      abs_of_nonneg (sub_nonneg.mpr hs.1.le)] at hdist_le
    have hs_lt_ℓ : z s < ℓ := by
      have h1 : z s ≤ |z s| := le_abs_self _
      linarith [hs.2, ha0, hbℓ]
    exact ⟨hs_pos, hs_lt_ℓ⟩
  obtain ⟨_, hpos_eq, hneg_eq⟩ := ae_deriv_horiz_zero_and_vert_slope_on_Ioo hℓ hstrip
    ha0 hbℓ hstrip_ab
  by_cases hxP : piProj n (curveExt hℓ γ a) ∈ P
  · have hzb := hpos_eq hxP b ⟨hab.le, le_rfl⟩
    change z b = z a + (b - a) at hzb
    linarith [ha_mem.2, hb_mem.2]
  · have hzb := hneg_eq hxP b ⟨hab.le, le_rfl⟩
    change z b = z a - (b - a) at hzb
    linarith [ha_mem.2, hb_mem.2]

/-- If $\gamma \in D$ satisfies the vertical strip condition, then $\gamma$ meets
$\mathbb{R}^n \times \{0\}$ at some time $t \in [0, \ell]$. -/
theorem baseZeroSet_nonempty_of_mem_stripBaseDomain {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    {P : Set (EuclideanSpace ℝ (Fin n))} {γ : CurveSpace (n + 1) ℓ}
    (hstrip : HasStripVerticalSlope hℓ P γ) (hD : γ ∈ stripBaseDomain hℓ P) :
    (baseZeroSet hℓ γ).Nonempty := by
  let z : ℝ → ℝ := fun s ↦ lastProj n (curveExt hℓ γ s)
  have hz_cont : Continuous z := (lastProj_cont n).comp (curveExt_lipschitzWith hℓ γ).continuous
  have hz0 : z 0 = lastProj n (γ.1 ⟨0, left_mem_Icc.mpr hℓ.le⟩) := by
    simp [z, curveExt_of_mem_Icc hℓ γ (left_mem_Icc.mpr hℓ.le)]
  have hx0 : piProj n (curveExt hℓ γ 0) = piProj n (γ.1 ⟨0, left_mem_Icc.mpr hℓ.le⟩) := by
    simp [curveExt_of_mem_Icc hℓ γ (left_mem_Icc.mpr hℓ.le)]
  rcases hD with h0 | ⟨hxPc, hz0_Ioo⟩
  · exact ⟨0, left_mem_Icc.mpr hℓ.le, by
      simpa [z, curveExt_of_mem_Icc hℓ γ (left_mem_Icc.mpr hℓ.le)] using h0⟩
  · by_contra hZ_empty
    rw [Set.not_nonempty_iff_eq_empty] at hZ_empty
    have hz_ne0 : ∀ s ∈ Icc (0 : ℝ) ℓ, z s ≠ 0 := fun s hs hzs ↦ by
      have hsZ : s ∈ baseZeroSet hℓ γ := ⟨hs, hzs⟩
      rw [hZ_empty] at hsZ; exact hsZ
    have hz_neℓ : ∀ s ∈ Ioo (0 : ℝ) ℓ, z s ≠ ℓ := by
      by_contra hex
      push Not at hex
      let B : Set ℝ := { s ∈ Icc (0 : ℝ) ℓ | z s = ℓ }
      have hB_sub : B ⊆ Icc (0 : ℝ) ℓ := fun _ h ↦ h.1
      have hB_closed : IsClosed B := isClosed_Icc.inter (isClosed_eq hz_cont continuous_const)
      have hB_ne : B.Nonempty := by
        obtain ⟨s, hs, hzs⟩ := hex
        exact ⟨s, Ioo_subset_Icc_self hs, hzs⟩
      let b : ℝ := sInf B
      have hb_mem : b ∈ B := hB_closed.csInf_mem hB_ne (bddBelow_Icc.mono hB_sub)
      have hb_pos : 0 < b := lt_of_le_of_ne hb_mem.1.1 fun h ↦ by
        rw [← h] at hb_mem
        rw [hb_mem.2] at hz0
        linarith [hz0_Ioo.2]
      have hstrip_0b : ∀ s ∈ Ioo 0 b, z s ∈ Ioo 0 ℓ := fun s hs ↦ by
        have hs_Icc := lastProj_curveExt_mem_Icc hℓ hstrip s
        have hs0 : 0 < z s := lt_of_le_of_ne hs_Icc.1 (Ne.symm (hz_ne0 s
          ⟨hs.1.le, hs.2.le.trans hb_mem.1.2⟩))
        have hsℓ : z s < ℓ := lt_of_le_of_ne hs_Icc.2 fun hzs ↦ by
          have hsB : s ∈ B := ⟨⟨hs.1.le, hs.2.le.trans hb_mem.1.2⟩, hzs⟩
          exact absurd (csInf_le (bddBelow_Icc.mono hB_sub) hsB) (not_le.mpr hs.2)
        exact ⟨hs0, hsℓ⟩
      obtain ⟨_, _, hneg_eq⟩ := ae_deriv_horiz_zero_and_vert_slope_on_Ioo hℓ hstrip
        le_rfl hb_mem.1.2 hstrip_0b
      have hzb := hneg_eq (by simpa [hx0] using hxPc) b ⟨hb_pos.le, le_rfl⟩
      change z b = z 0 - (b - 0) at hzb
      rw [hb_mem.2, hz0] at hzb
      linarith [hz0_Ioo.2, hb_pos]
    have hstrip_0ℓ : ∀ s ∈ Ioo 0 ℓ, z s ∈ Ioo 0 ℓ := fun s hs ↦
      ⟨lt_of_le_of_ne (lastProj_curveExt_mem_Icc hℓ hstrip s).1
          (Ne.symm (hz_ne0 s (Ioo_subset_Icc_self hs))),
        lt_of_le_of_ne (lastProj_curveExt_mem_Icc hℓ hstrip s).2 (hz_neℓ s hs)⟩
    obtain ⟨_, _, hneg_eq⟩ := ae_deriv_horiz_zero_and_vert_slope_on_Ioo hℓ hstrip
      le_rfl le_rfl hstrip_0ℓ
    have hhit := hneg_eq (by simpa [hx0] using hxPc) (z 0)
      (by rw [hz0]; exact Ioo_subset_Icc_self hz0_Ioo)
    change z (z 0) = z 0 - (z 0 - 0) at hhit
    have hhit0 : z (z 0) = 0 := by linarith
    exact hz_ne0 (z 0) (by rw [hz0]; exact Ioo_subset_Icc_self hz0_Ioo) hhit0

/-- For $\gamma \in D$ satisfying the vertical strip condition, let $\alpha = \inf Z$ and
$\beta = \sup Z$ where $Z = \gamma^{-1}(\mathbb{R}^n \times \{0\})$. Then $Z = [\alpha, \beta]$,
$\pi \circ \gamma$ is constant on $[0, \alpha]$ and on $[\beta, \ell]$, and
$\pi \circ \gamma$ agrees identically with its $[\alpha, \beta]$-clamping
$t \mapsto \pi(\gamma(\max(\alpha, \min(t, \beta))))$. -/
theorem piProj_curveExt_const_off_baseZeroSet {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    {P : Set (EuclideanSpace ℝ (Fin n))} {γ : CurveSpace (n + 1) ℓ}
    (hstrip : HasStripVerticalSlope hℓ P γ) (hD : γ ∈ stripBaseDomain hℓ P) :
    let Z := baseZeroSet hℓ γ
    let α := sInf Z
    let β := sSup Z
    0 ≤ α ∧ α ≤ β ∧ β ≤ ℓ ∧ Z = Icc α β ∧
      (∀ t ∈ Icc (0 : ℝ) α, piProj n (curveExt hℓ γ t) = piProj n (curveExt hℓ γ α)) ∧
      (∀ t ∈ Icc β ℓ, piProj n (curveExt hℓ γ t) = piProj n (curveExt hℓ γ β)) ∧
      (∀ t : Icc (0 : ℝ) ℓ,
        (piProjCurve hℓ γ).1 t = piProj n (curveExt hℓ γ (max α (min t.1 β)))) := by
  intro Z α β
  have hZ_ne : Z.Nonempty := baseZeroSet_nonempty_of_mem_stripBaseDomain hℓ hstrip hD
  have hZ_closed : IsClosed Z := isClosed_baseZeroSet hℓ γ
  have hZ_bddAbove : BddAbove Z := bddAbove_Icc.mono fun _ h ↦ h.1
  have hZ_bddBelow : BddBelow Z := bddBelow_Icc.mono fun _ h ↦ h.1
  have hα_mem : α ∈ Z := hZ_closed.csInf_mem hZ_ne hZ_bddBelow
  have hβ_mem : β ∈ Z := hZ_closed.csSup_mem hZ_ne hZ_bddAbove
  have hα0 : 0 ≤ α := hα_mem.1.1
  have hαβ : α ≤ β := csInf_le hZ_bddBelow hβ_mem
  have hβℓ : β ≤ ℓ := hβ_mem.1.2
  have hZ_eq : Z = Icc α β := by
    refine subset_antisymm (fun t ht ↦ ⟨csInf_le hZ_bddBelow ht, le_csSup hZ_bddAbove ht⟩) ?_
    intro t ht
    exact (baseZeroSet_ordConnected hℓ hstrip).out hα_mem hβ_mem ht
  have hz_lip : LipschitzWith 1 (fun s ↦ lastProj n (curveExt hℓ γ s)) :=
    lastProj_curveExt_lipschitzWith hℓ γ
  have hleft : ∀ t ∈ Icc (0 : ℝ) α, piProj n (curveExt hℓ γ t) = piProj n (curveExt hℓ γ α) := by
    rcases eq_or_lt_of_le hα0 with h0 | h0
    · intro t ht
      have ht_eq : t = α := le_antisymm ht.2 (h0 ▸ ht.1)
      rw [ht_eq]
    · have hstrip_0α : ∀ s ∈ Ioo 0 α, lastProj n (curveExt hℓ γ s) ∈ Ioo 0 ℓ := by
        intro s hs
        have hs_Icc := lastProj_curveExt_mem_Icc hℓ hstrip s
        have hs_ne0 : lastProj n (curveExt hℓ γ s) ≠ 0 := fun hzs ↦ by
          have hsZ : s ∈ Z := ⟨⟨hs.1.le, hs.2.le.trans hα_mem.1.2⟩, hzs⟩
          exact absurd (csInf_le hZ_bddBelow hsZ) (not_le.mpr hs.2)
        have hdist_le := lipschitzWith_iff_dist_le_mul.mp hz_lip s α
        simp only [NNReal.coe_one, one_mul, Real.dist_eq, hα_mem.2, sub_zero,
          abs_of_nonpos (sub_nonpos.mpr hs.2.le), neg_sub] at hdist_le
        have hs_lt_ℓ : lastProj n (curveExt hℓ γ s) < ℓ := by
          have h1 : lastProj n (curveExt hℓ γ s) ≤ |lastProj n (curveExt hℓ γ s)| := le_abs_self _
          linarith [hs.1, hα_mem.1.2]
        exact ⟨lt_of_le_of_ne hs_Icc.1 (Ne.symm hs_ne0), hs_lt_ℓ⟩
      obtain ⟨hx_const, _, _⟩ := ae_deriv_horiz_zero_and_vert_slope_on_Ioo hℓ hstrip
        le_rfl hα_mem.1.2 hstrip_0α
      intro t ht
      rw [hx_const t ht, hx_const α ⟨h0.le, le_rfl⟩]
  have hright : ∀ t ∈ Icc β ℓ, piProj n (curveExt hℓ γ t) = piProj n (curveExt hℓ γ β) := by
    rcases eq_or_lt_of_le hβℓ with hℓ_eq | hℓ_lt
    · intro t ht
      have ht_eq : t = β := le_antisymm (ht.2.trans_eq hℓ_eq.symm) ht.1
      rw [ht_eq]
    · have hstrip_βℓ : ∀ s ∈ Ioo β ℓ, lastProj n (curveExt hℓ γ s) ∈ Ioo 0 ℓ := by
        intro s hs
        have hs_Icc := lastProj_curveExt_mem_Icc hℓ hstrip s
        have hs_ne0 : lastProj n (curveExt hℓ γ s) ≠ 0 := fun hzs ↦ by
          have hsZ : s ∈ Z := ⟨⟨hβ_mem.1.1.trans hs.1.le, hs.2.le⟩, hzs⟩
          exact absurd (le_csSup hZ_bddAbove hsZ) (not_le.mpr hs.1)
        have hdist_le := lipschitzWith_iff_dist_le_mul.mp hz_lip s β
        simp only [NNReal.coe_one, one_mul, Real.dist_eq, hβ_mem.2, sub_zero,
          abs_of_nonneg (sub_nonneg.mpr hs.1.le)] at hdist_le
        have hs_lt_ℓ : lastProj n (curveExt hℓ γ s) < ℓ := by
          have h1 : lastProj n (curveExt hℓ γ s) ≤ |lastProj n (curveExt hℓ γ s)| := le_abs_self _
          linarith [hβ_mem.1.1, hs.2]
        exact ⟨lt_of_le_of_ne hs_Icc.1 (Ne.symm hs_ne0), hs_lt_ℓ⟩
      obtain ⟨hx_const, _, _⟩ := ae_deriv_horiz_zero_and_vert_slope_on_Ioo hℓ hstrip
        hβ_mem.1.1 le_rfl hstrip_βℓ
      intro t ht
      rw [hx_const t ht]
  refine ⟨hα0, hαβ, hβℓ, hZ_eq, hleft, hright, ?_⟩
  intro t
  rw [piProjCurve_apply, ← curveExt_of_mem_Icc hℓ γ t.2]
  rcases le_total t.1 α with htα | hαt
  · have hclamp : max α (min t.1 β) = α := by
      rw [min_eq_left (htα.trans hαβ), max_eq_left htα]
    rw [hclamp]
    exact hleft t.1 ⟨t.2.1, htα⟩
  · rcases le_total t.1 β with htβ | hβt
    · have hclamp : max α (min t.1 β) = t.1 := by
        rw [min_eq_left htβ, max_eq_right hαt]
      rw [hclamp]
    · have hclamp : max α (min t.1 β) = β := by
        rw [min_eq_right hβt, max_eq_right hαβ]
      rw [hclamp]
      exact hright t.1 ⟨hβt, t.2.2⟩

/-- For $\gamma \notin D$ satisfying the vertical strip condition, $\gamma$ misses the open time
interval $[0, \ell)$ on $\mathbb{R}^n \times \{0\}$, so $\mathrm{vol}(\gamma^{-1}(\mathbb{R}^n
\times \{0\})) = 0$. -/
theorem volume_baseZeroSet_eq_zero_of_notMem_stripBaseDomain {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    {P : Set (EuclideanSpace ℝ (Fin n))} {γ : CurveSpace (n + 1) ℓ}
    (hstrip : HasStripVerticalSlope hℓ P γ) (hnD : γ ∉ stripBaseDomain hℓ P) :
    volume (baseZeroSet hℓ γ) = 0 := by
  let z : ℝ → ℝ := fun s ↦ lastProj n (curveExt hℓ γ s)
  have hz_cont : Continuous z := (lastProj_cont n).comp (curveExt_lipschitzWith hℓ γ).continuous
  have hz0 : z 0 = lastProj n (γ.1 ⟨0, left_mem_Icc.mpr hℓ.le⟩) := by
    simp [z, curveExt_of_mem_Icc hℓ γ (left_mem_Icc.mpr hℓ.le)]
  have hx0 : piProj n (curveExt hℓ γ 0) = piProj n (γ.1 ⟨0, left_mem_Icc.mpr hℓ.le⟩) := by
    simp [curveExt_of_mem_Icc hℓ γ (left_mem_Icc.mpr hℓ.le)]
  have hz0_Icc : z 0 ∈ Icc 0 ℓ := lastProj_curveExt_mem_Icc hℓ hstrip 0
  have hsub : baseZeroSet hℓ γ ⊆ {ℓ} := by
    intro t ht
    by_contra ht_ne
    have ht_lt : t < ℓ := lt_of_le_of_ne ht.1.2 ht_ne
    simp only [stripBaseDomain_def, Set.mem_ofPred_eq, not_or, not_and] at hnD
    have hz0_ne0 : z 0 ≠ 0 := by simpa [hz0] using hnD.1
    rcases eq_or_lt_of_le hz0_Icc.2 with h0_eq_ℓ | hz0_lt_ℓ
    · have hz_lip : LipschitzWith 1 z := lastProj_curveExt_lipschitzWith hℓ γ
      have hdist := lipschitzWith_iff_dist_le_mul.mp hz_lip t 0
      simp only [NNReal.coe_one, one_mul, Real.dist_eq, sub_zero, abs_of_nonneg ht.1.1] at hdist
      have hzt0 : z t = 0 := ht.2
      rw [hzt0, h0_eq_ℓ, zero_sub, abs_neg, abs_of_nonneg hℓ.le] at hdist
      linarith
    · have hz0_Ioo : z 0 ∈ Ioo 0 ℓ := ⟨lt_of_le_of_ne hz0_Icc.1 (Ne.symm hz0_ne0), hz0_lt_ℓ⟩
      have hx0P : piProj n (curveExt hℓ γ 0) ∈ P := by
        by_contra hx0Pc
        exact hnD.2 (by simpa [hx0] using hx0Pc) (by simpa [hz0] using hz0_Ioo)
      let B : Set ℝ := baseZeroSet hℓ γ
      have hB_sub : B ⊆ Icc (0 : ℝ) ℓ := fun _ h ↦ h.1
      have hB_closed : IsClosed B := isClosed_baseZeroSet hℓ γ
      have hB_ne : B.Nonempty := ⟨t, ht⟩
      let b : ℝ := sInf B
      have hb_mem : b ∈ B := hB_closed.csInf_mem hB_ne (bddBelow_Icc.mono hB_sub)
      have hb_pos : 0 < b := lt_of_le_of_ne hb_mem.1.1 fun h ↦ hz0_ne0 (h ▸ hb_mem.2)
      have hz_lip : LipschitzWith 1 z := lastProj_curveExt_lipschitzWith hℓ γ
      have hstrip_0b : ∀ s ∈ Ioo 0 b, z s ∈ Ioo 0 ℓ := fun s hs ↦ by
        have hs_Icc := lastProj_curveExt_mem_Icc hℓ hstrip s
        have hs_ne0 : z s ≠ 0 := fun hzs ↦ by
          have hsB : s ∈ B := ⟨⟨hs.1.le, hs.2.le.trans hb_mem.1.2⟩, hzs⟩
          exact absurd (csInf_le (bddBelow_Icc.mono hB_sub) hsB) (not_le.mpr hs.2)
        have hdist := lipschitzWith_iff_dist_le_mul.mp hz_lip s b
        simp only [NNReal.coe_one, one_mul, Real.dist_eq,
          show z b = 0 from hb_mem.2, sub_zero,
          abs_of_nonpos (sub_nonpos.mpr hs.2.le), neg_sub] at hdist
        have hs_lt_ℓ : z s < ℓ := by
          have h1 : z s ≤ |z s| := le_abs_self _
          linarith [hb_mem.1.2, hs.1]
        exact ⟨lt_of_le_of_ne hs_Icc.1 (Ne.symm hs_ne0), hs_lt_ℓ⟩
      obtain ⟨_, hpos_eq, _⟩ := ae_deriv_horiz_zero_and_vert_slope_on_Ioo hℓ hstrip
        le_rfl hb_mem.1.2 hstrip_0b
      have hzb := hpos_eq hx0P b ⟨hb_pos.le, le_rfl⟩
      change z b = z 0 + (b - 0) at hzb
      have hzb0 : z b = 0 := hb_mem.2
      linarith [hzb0, hz0_Ioo.1, hb_pos]
  exact measure_mono_null hsub Real.volume_singleton

private lemma ae_deriv_horiz_zero_off_baseZeroSet {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    {P : Set (EuclideanSpace ℝ (Fin n))} {γ : CurveSpace (n + 1) ℓ}
    (hstrip : HasStripVerticalSlope hℓ P γ) (hD : γ ∈ stripBaseDomain hℓ P) :
    ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) ℓ \ baseZeroSet hℓ γ)),
      deriv (fun s ↦ piProj n (curveExt hℓ γ s)) t = 0 := by
  obtain ⟨t₀, ht₀⟩ := baseZeroSet_nonempty_of_mem_stripBaseDomain hℓ hstrip hD
  have hsub_null : ((Icc (0 : ℝ) ℓ \ baseZeroSet hℓ γ) \
      (Ioo (0 : ℝ) ℓ \ baseZeroSet hℓ γ)) ⊆ ({0, ℓ} : Set ℝ) := by
    rintro t ⟨⟨ht_Icc, ht_not_Z⟩, ht_not⟩
    by_contra hne
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hne
    exact ht_not ⟨⟨lt_of_le_of_ne ht_Icc.1 (Ne.symm hne.1),
      lt_of_le_of_ne ht_Icc.2 hne.2⟩, ht_not_Z⟩
  have hdiff_null : volume ((Icc (0 : ℝ) ℓ \ baseZeroSet hℓ γ) \
      (Ioo (0 : ℝ) ℓ \ baseZeroSet hℓ γ)) = 0 :=
    measure_mono_null hsub_null ((Set.Finite.measure_zero (by simp) volume))
  have hcongr_set : (Ioo (0 : ℝ) ℓ \ baseZeroSet hℓ γ) =ᵐ[volume]
      (Icc (0 : ℝ) ℓ \ baseZeroSet hℓ γ) :=
    MeasureTheory.ae_eq_set.mpr
      ⟨by rw [Set.sdiff_eq_empty.mpr (Set.sdiff_subset_sdiff_left Ioo_subset_Icc_self),
          measure_empty], hdiff_null⟩
  rw [← Measure.restrict_congr_set hcongr_set]
  have hz_lip : LipschitzWith 1 (fun s ↦ lastProj n (curveExt hℓ γ s)) :=
    lastProj_curveExt_lipschitzWith hℓ γ
  have hIoo_sub : Ioo (0 : ℝ) ℓ \ baseZeroSet hℓ γ ⊆ Icc (0 : ℝ) ℓ :=
    Set.sdiff_subset.trans Ioo_subset_Icc_self
  have hae_sub := ae_restrict_of_ae_restrict_of_subset hIoo_sub
    (ae_deriv_horiz_zero_on_strip hℓ hstrip)
  have hmeas_dom : MeasurableSet (Ioo (0 : ℝ) ℓ \ baseZeroSet hℓ γ) :=
    measurableSet_Ioo.diff (isClosed_baseZeroSet hℓ γ).measurableSet
  refine (ae_restrict_iff' hmeas_dom).mpr ?_
  filter_upwards [(ae_restrict_iff' hmeas_dom).mp hae_sub] with t ht_imp ht
  refine ht_imp ht ?_
  have ht_Icc : lastProj n (curveExt hℓ γ t) ∈ Icc 0 ℓ := lastProj_curveExt_mem_Icc hℓ hstrip t
  have ht_ne0 : lastProj n (curveExt hℓ γ t) ≠ 0 := fun hzt ↦
    ht.2 ⟨Ioo_subset_Icc_self ht.1, hzt⟩
  have hdist := lipschitzWith_iff_dist_le_mul.mp hz_lip t t₀
  simp only [NNReal.coe_one, one_mul, Real.dist_eq, show lastProj n (curveExt hℓ γ t₀) = 0 from
    ht₀.2, sub_zero] at hdist
  have htdiff_lt : |t - t₀| < ℓ := by
    rw [abs_lt]
    exact ⟨by linarith [ht.1.1, ht₀.1.2], by linarith [ht.1.2, ht₀.1.1]⟩
  have ht_lt_ℓ : lastProj n (curveExt hℓ γ t) < ℓ := by
    have h1 : lastProj n (curveExt hℓ γ t) ≤ |lastProj n (curveExt hℓ γ t)| := le_abs_self _
    linarith
  exact ⟨lt_of_le_of_ne ht_Icc.1 (Ne.symm ht_ne0), ht_lt_ℓ⟩

private lemma inner_embedHoriz_left {n : ℕ} (v : EuclideanSpace ℝ (Fin n))
    (w : EuclideanSpace ℝ (Fin (n + 1))) :
    ⟪embedHoriz n v, w⟫_ℝ = ⟪v, piProj n w⟫_ℝ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_castSucc]
  simp only [embedHoriz_apply, snocVec_castSucc, snocVec_last, RCLike.inner_apply, conj_trivial,
    mul_zero, add_zero, piProj_apply]

/-- For $\gamma \notin D$ satisfying the vertical strip condition, $[\gamma]$ assigns zero
variation and zero base-slice pairing to $H_0 = \mathbb{R}^n \times \{0\}$. -/
theorem curveCharge_baseSlice_eq_zero_of_notMem_stripBaseDomain {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    {P : Set (EuclideanSpace ℝ (Fin n))} {γ : CurveSpace (n + 1) ℓ}
    (hstrip : HasStripVerticalSlope hℓ P γ) (hnD : γ ∉ stripBaseDomain hℓ P) :
    (curveCharge hℓ γ).variation (splitCLE n ⁻¹' (univ ×ˢ {0})) = 0 ∧
      ∀ (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
        Measurable φ → Bornology.IsBounded (Set.range φ) →
        chargePair (curveCharge hℓ γ)
          ((splitCLE n ⁻¹' (univ ×ˢ {0})).indicator
            (fun p ↦ embedHoriz n (φ (piProj n p)))) = 0 := by
  let H₀ : Set (EuclideanSpace ℝ (Fin (n + 1))) := splitCLE n ⁻¹' (univ ×ˢ {0})
  have hH₀ : MeasurableSet H₀ :=
    (splitCLE n).continuous.measurable (MeasurableSet.univ.prod (measurableSet_singleton 0))
  have hvol0 : volume (Icc (0 : ℝ) ℓ ∩ curveExt hℓ γ ⁻¹' H₀) = 0 := by
    rw [← baseZeroSet_eq_inter_preimage_base]
    exact volume_baseZeroSet_eq_zero_of_notMem_stripBaseDomain hℓ hstrip hnD
  refine ⟨?_, ?_⟩
  · have hle := curveCharge_variation_le hℓ γ hH₀
    have hzero : ∫⁻ t in Icc (0 : ℝ) ℓ ∩ curveExt hℓ γ ⁻¹' H₀,
        ‖deriv (curveExt hℓ γ) t‖ₑ = 0 := by
      have hm : volume.restrict (Icc (0 : ℝ) ℓ ∩ curveExt hℓ γ ⁻¹' H₀) = 0 :=
        Measure.restrict_eq_zero.mpr hvol0
      simp [hm]
    exact le_antisymm (hle.trans_eq hzero) bot_le
  · intro φ hφm hφb
    let φPlus : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) :=
      H₀.indicator (fun p ↦ embedHoriz n (φ (piProj n p)))
    have hφPlus_m : Measurable φPlus :=
      ((embedHoriz n).continuous.measurable.comp
        (hφm.comp (piProj_cont n).measurable)).indicator hH₀
    have hφPlus_b : Bornology.IsBounded (Set.range φPlus) := by
      obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hφb
      refine isBounded_iff_forall_norm_le.mpr ⟨max C 0, ?_⟩
      rintro _ ⟨p, rfl⟩
      by_cases hp : p ∈ H₀
      · simp only [φPlus, hp, Set.indicator_of_mem, norm_embedHoriz]
        exact (hC _ ⟨piProj n p, rfl⟩).trans (le_max_left _ _)
      · simp [φPlus, hp]
    rw [chargePair_curveCharge hℓ γ hφPlus_m hφPlus_b, intervalIntegral.integral_of_le hℓ.le,
      ← integral_Icc_eq_integral_Ioc]
    have hae0 : ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) ℓ)),
        ⟪φPlus (curveExt hℓ γ t), deriv (curveExt hℓ γ) t⟫_ℝ = 0 := by
      have hae_not : ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) ℓ)), curveExt hℓ γ t ∉ H₀ := by
        rw [ae_iff, show {t | ¬curveExt hℓ γ t ∉ H₀} = curveExt hℓ γ ⁻¹' H₀ from
          by ext t; simp, Measure.restrict_apply
            ((curveExt_lipschitzWith hℓ γ).continuous.measurable hH₀), Set.inter_comm]
        exact hvol0
      filter_upwards [hae_not] with t ht
      simp [φPlus, ht]
    exact integral_eq_zero_of_ae hae0

/-- For $\gamma \in D$ satisfying the vertical strip condition, the pairing of $[\pi \circ \gamma]$
with any bounded Borel field $\varphi : \mathbb{R}^n \to \mathbb{R}^n$ equals the pairing of
$[\gamma]$ with the base-slice lifted field
$\mathbf{1}_{\mathbb{R}^n \times \{0\}} \cdot (\varphi \circ \pi, 0)$. -/
theorem chargePair_curveCharge_piProjCurve_eq_baseIndicator {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    {P : Set (EuclideanSpace ℝ (Fin n))} {γ : CurveSpace (n + 1) ℓ}
    (hstrip : HasStripVerticalSlope hℓ P γ) (hD : γ ∈ stripBaseDomain hℓ P)
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hφm : Measurable φ) (hφb : Bornology.IsBounded (Set.range φ)) :
    chargePair (curveCharge hℓ (piProjCurve hℓ γ)) φ =
      chargePair (curveCharge hℓ γ)
        ((splitCLE n ⁻¹' (univ ×ˢ {0})).indicator
          (fun p ↦ embedHoriz n (φ (piProj n p)))) := by
  let H₀ : Set (EuclideanSpace ℝ (Fin (n + 1))) := splitCLE n ⁻¹' (univ ×ˢ {0})
  have hH₀ : MeasurableSet H₀ :=
    (splitCLE n).continuous.measurable (MeasurableSet.univ.prod (measurableSet_singleton 0))
  let φPlus : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)) :=
    H₀.indicator (fun p ↦ embedHoriz n (φ (piProj n p)))
  have hφPlus_m : Measurable φPlus :=
    ((embedHoriz n).continuous.measurable.comp
      (hφm.comp (piProj_cont n).measurable)).indicator hH₀
  have hφPlus_b : Bornology.IsBounded (Set.range φPlus) := by
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hφb
    refine isBounded_iff_forall_norm_le.mpr ⟨max C 0, ?_⟩
    rintro _ ⟨p, rfl⟩
    by_cases hp : p ∈ H₀
    · simp only [φPlus, hp, Set.indicator_of_mem, norm_embedHoriz]
      exact (hC _ ⟨piProj n p, rfl⟩).trans (le_max_left _ _)
    · simp [φPlus, hp]
  rw [chargePair_curveCharge hℓ (piProjCurve hℓ γ) hφm hφb,
    chargePair_curveCharge hℓ γ hφPlus_m hφPlus_b,
    intervalIntegral.integral_of_le hℓ.le, intervalIntegral.integral_of_le hℓ.le,
    ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc]
  let Z : Set ℝ := baseZeroSet hℓ γ
  have hZ_meas : MeasurableSet Z := (isClosed_baseZeroSet hℓ γ).measurableSet
  have hZ_sub : Z ⊆ Icc (0 : ℝ) ℓ := fun _ ht ↦ ht.1
  have hZ_union : Z ∪ (Icc (0 : ℝ) ℓ \ Z) = Icc (0 : ℝ) ℓ := Set.union_sdiff_cancel hZ_sub
  have hZ_disj : Disjoint Z (Icc (0 : ℝ) ℓ \ Z) := disjoint_sdiff_self_right
  have hint_lhs : IntegrableOn
      (fun t ↦ ⟪φ (curveExt hℓ (piProjCurve hℓ γ) t),
        deriv (curveExt hℓ (piProjCurve hℓ γ)) t⟫_ℝ) (Icc (0 : ℝ) ℓ) := by
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hφb
    have hm : Measurable (fun t ↦ ⟪φ (curveExt hℓ (piProjCurve hℓ γ) t),
        deriv (curveExt hℓ (piProjCurve hℓ γ)) t⟫_ℝ) :=
      continuous_inner.measurable.comp
        ((hφm.comp (curveExt_lipschitzWith hℓ (piProjCurve hℓ γ)).continuous.measurable).prodMk
          (measurable_deriv _))
    refine Integrable.mono' (g := fun _ ↦ max C 0) (integrableOn_const (by simp))
      hm.aestronglyMeasurable (Filter.Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul ((hC _ ⟨_, rfl⟩).trans (le_max_left C 0))
        (norm_deriv_curveExt_le hℓ (piProjCurve hℓ γ) t)
        (norm_nonneg _) (le_max_right C 0)).trans_eq (mul_one _))
  have hint_rhs : IntegrableOn
      (fun t ↦ ⟪φPlus (curveExt hℓ γ t), deriv (curveExt hℓ γ) t⟫_ℝ) (Icc (0 : ℝ) ℓ) := by
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hφPlus_b
    have hm : Measurable (fun t ↦ ⟪φPlus (curveExt hℓ γ t), deriv (curveExt hℓ γ) t⟫_ℝ) :=
      continuous_inner.measurable.comp
        ((hφPlus_m.comp (curveExt_lipschitzWith hℓ γ).continuous.measurable).prodMk
          (measurable_deriv _))
    refine Integrable.mono' (g := fun _ ↦ max C 0) (integrableOn_const (by simp))
      hm.aestronglyMeasurable (Filter.Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans
      ((mul_le_mul ((hC _ ⟨_, rfl⟩).trans (le_max_left C 0))
        (norm_deriv_curveExt_le hℓ γ t)
        (norm_nonneg _) (le_max_right C 0)).trans_eq (mul_one _))
  rw [← hZ_union]
  rw [setIntegral_union hZ_disj (measurableSet_Icc.diff hZ_meas)
      (hint_lhs.mono_set hZ_sub) (hint_lhs.mono_set Set.sdiff_subset),
    setIntegral_union hZ_disj (measurableSet_Icc.diff hZ_meas)
      (hint_rhs.mono_set hZ_sub) (hint_rhs.mono_set Set.sdiff_subset)]
  have hderiv_fun : deriv (curveExt hℓ (piProjCurve hℓ γ)) =
      deriv (fun s ↦ piProj n (curveExt hℓ γ s)) :=
    congrArg deriv (funext fun s ↦ curveExt_piProjCurve hℓ γ s)
  have hZ_eq_int :
      (∫ t in Z, ⟪φ (curveExt hℓ (piProjCurve hℓ γ) t),
          deriv (curveExt hℓ (piProjCurve hℓ γ)) t⟫_ℝ) =
        ∫ t in Z, ⟪φPlus (curveExt hℓ γ t), deriv (curveExt hℓ γ) t⟫_ℝ := by
    refine setIntegral_congr_ae hZ_meas ?_
    have hae_d := (ae_deriv_piProj_and_lastProj hℓ γ).mono fun _ h ↦ h.1
    filter_upwards [hae_d] with t hdx htZ
    have hmem_H₀ : curveExt hℓ γ t ∈ H₀ := by
      rw [Set.mem_preimage, splitCLE_apply]
      exact ⟨Set.mem_univ _, htZ.2⟩
    rw [curveExt_piProjCurve, hderiv_fun, hdx]
    simp only [φPlus, hmem_H₀, Set.indicator_of_mem, inner_embedHoriz_left]
  have hdiff_lhs0 :
      (∫ t in Icc (0 : ℝ) ℓ \ Z, ⟪φ (curveExt hℓ (piProjCurve hℓ γ) t),
          deriv (curveExt hℓ (piProjCurve hℓ γ)) t⟫_ℝ) = 0 := by
    refine integral_eq_zero_of_ae ?_
    rw [hderiv_fun]
    filter_upwards [ae_deriv_horiz_zero_off_baseZeroSet hℓ hstrip hD] with t hdt0
    simp [hdt0]
  have hdiff_rhs0 :
      (∫ t in Icc (0 : ℝ) ℓ \ Z, ⟪φPlus (curveExt hℓ γ t), deriv (curveExt hℓ γ) t⟫_ℝ) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
    have hnot_H₀ : curveExt hℓ γ t ∉ H₀ := fun hmem ↦ by
      rw [Set.mem_preimage, splitCLE_apply] at hmem
      exact ht.2 ⟨ht.1, hmem.2⟩
    simp [φPlus, hnot_H₀]
  rw [hZ_eq_int, hdiff_lhs0, hdiff_rhs0]

/-- For $\gamma \in D$ satisfying the vertical strip condition and length saturation
$\mathrm{var}([\gamma]) = L(\gamma)$, the projected curve satisfies
$L(\pi \circ \gamma) \le \lvert\!\lvert[\gamma]\rvert\!\rvert(\mathbb{R}^n \times \{0\})$. -/
theorem curveLength_piProjCurve_le_baseVariation {n : ℕ} {ℓ : ℝ} (hℓ : 0 < ℓ)
    {P : Set (EuclideanSpace ℝ (Fin n))} {γ : CurveSpace (n + 1) ℓ}
    (hstrip : HasStripVerticalSlope hℓ P γ) (hD : γ ∈ stripBaseDomain hℓ P)
    (heom : totalVar (curveCharge hℓ γ) = curveLength hℓ γ) :
    ENNReal.ofReal (curveLength hℓ (piProjCurve hℓ γ)) ≤
      (curveCharge hℓ γ).variation (splitCLE n ⁻¹' (univ ×ˢ {0})) := by
  let H₀ : Set (EuclideanSpace ℝ (Fin (n + 1))) := splitCLE n ⁻¹' (univ ×ˢ {0})
  have hH₀ : MeasurableSet H₀ :=
    (splitCLE n).continuous.measurable (MeasurableSet.univ.prod (measurableSet_singleton 0))
  have hvar_eq := (totalVar_curveCharge_eq_curveLength_iff hℓ γ).mp heom H₀ hH₀
  rw [hvar_eq, ← baseZeroSet_eq_inter_preimage_base]
  let Z : Set ℝ := baseZeroSet hℓ γ
  have hZ_meas : MeasurableSet Z := (isClosed_baseZeroSet hℓ γ).measurableSet
  have hZ_sub : Z ⊆ Icc (0 : ℝ) ℓ := fun _ ht ↦ ht.1
  have hZ_union : Z ∪ (Icc (0 : ℝ) ℓ \ Z) = Icc (0 : ℝ) ℓ := Set.union_sdiff_cancel hZ_sub
  have hZ_disj : Disjoint Z (Icc (0 : ℝ) ℓ \ Z) := disjoint_sdiff_self_right
  have hint_deriv : IntegrableOn (fun t ↦ deriv (curveExt hℓ (piProjCurve hℓ γ)) t)
      (Icc (0 : ℝ) ℓ) :=
    Integrable.mono' (g := fun _ ↦ (1 : ℝ)) (integrableOn_const (by simp))
      (aestronglyMeasurable_deriv _ _).restrict
      (Filter.Eventually.of_forall fun t ↦ norm_deriv_curveExt_le hℓ (piProjCurve hℓ γ) t)
  rw [curveLength_def, intervalIntegral.integral_of_le hℓ.le, ← integral_Icc_eq_integral_Ioc,
    ofReal_integral_norm_eq_lintegral_eNorm hint_deriv, ← hZ_union,
    Measure.restrict_union hZ_disj (measurableSet_Icc.diff hZ_meas), lintegral_add_measure]
  have hderiv_fun : deriv (curveExt hℓ (piProjCurve hℓ γ)) =
      deriv (fun s ↦ piProj n (curveExt hℓ γ s)) :=
    congrArg deriv (funext fun s ↦ curveExt_piProjCurve hℓ γ s)
  have hdiff0 : (∫⁻ t in Icc (0 : ℝ) ℓ \ Z, ‖deriv (curveExt hℓ (piProjCurve hℓ γ)) t‖ₑ) = 0 := by
    rw [hderiv_fun]
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [ae_deriv_horiz_zero_off_baseZeroSet hℓ hstrip hD] with t hdt0
    simp [hdt0]
  have hZ_le : (∫⁻ t in Z, ‖deriv (curveExt hℓ (piProjCurve hℓ γ)) t‖ₑ) ≤
      ∫⁻ t in Z, ‖deriv (curveExt hℓ γ) t‖ₑ := by
    refine lintegral_mono_ae ?_
    have hae_d : ∀ᵐ t ∂(volume.restrict Z),
        deriv (fun s ↦ piProj n (curveExt hℓ γ s)) t = piProj n (deriv (curveExt hℓ γ) t) ∧
          deriv (fun s ↦ lastProj n (curveExt hℓ γ s)) t = lastProj n (deriv (curveExt hℓ γ) t) :=
      ae_restrict_of_ae (ae_deriv_piProj_and_lastProj hℓ γ)
    rw [hderiv_fun]
    refine hae_d.mono fun t ⟨hdx, _⟩ ↦ ?_
    rw [hdx, ← ofReal_norm, ← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (norm_piProj_le n _)
  rw [hdiff0, add_zero]
  exact hZ_le

end StripGeometry

end Papers.arxiv_2405_13406
