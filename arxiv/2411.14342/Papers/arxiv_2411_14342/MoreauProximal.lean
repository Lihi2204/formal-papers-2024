module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yao Yao, Qihang Lin, and Tianbao Yang,
   "A Note on Complexity for Two Classes of Structured Non-Smooth Non-Convex Compositional
   Optimization", arXiv:2411.14342 (v1), https://arxiv.org/abs/2411.14342. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5
   of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Analysis.Variational.MoreauDecomposition
public import Papers.arxiv_2411_14342.Subdifferential
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Real-Valued Moreau Envelope, Proximal Set, and Uniform Index Sampling

This module develops the real-valued Moreau envelope `realMoreauEnvelope` and proximal mapping
set `realProximalSet` on top of `TauCeti.moreauYosida`, `TauCeti.moreauEnvelope`, and
`TauCeti.moreauYosidaResolvent`, together with uniform discrete sampling over `Fin K` for
randomized iterate output rules.

## Main declarations

- `Papers.arxiv_2411_14342.realMoreauEnvelope`: real-valued Moreau envelope `f_μ(x)`.
- `Papers.arxiv_2411_14342.realProximalSet`: proximal mapping set `prox_{μ f}(x)`.
- `Papers.arxiv_2411_14342.mem_realProximalSet_iff`: quadratic minimizer characterization of
  `v ∈ realProximalSet f μ x`.
- `Papers.arxiv_2411_14342.norm_sub_le_of_mem_realProximalSet_of_lipschitz`: `‖v - x‖ ≤ 2 * μ * L`
  for `L`-Lipschitz `f`.
- `Papers.arxiv_2411_14342.smul_sub_mem_realLimitingSubdiff_of_mem_realProximalSet`: proximal
  Fermat inclusion `(1 / μ) • (x - v) ∈ realLimitingSubdiff f v`.
- `Papers.arxiv_2411_14342.nonempty_realProximalSet_of_continuous_bddBelow`: finite-dimensional
  proximal nonemptiness for continuous lower-bounded functions.
- `Papers.arxiv_2411_14342.IsUniformFinSample` and `Papers.arxiv_2411_14342.uniformFinMeasure`:
  uniform random index selection over `Fin K` and its expectation and Cauchy–Schwarz bounds.

## Source correspondence

Anchored to Yao Yao, Qihang Lin, and Tianbao Yang, *A Note on Complexity for Two Classes of
Structured Non-Smooth Non-Convex Compositional Optimization*, `arXiv:2411.14342v1`:

- Section 3 (*Notations and Preliminaries*, lines 163–174) and Section 4 (Lemma 4.2,
  lines 209–215): `realMoreauEnvelope`, `realProximalSet`, `mem_realProximalSet_iff`,
  `realMoreauEnvelope_eq_of_mem_realProximalSet`, `csInf_range_le_realMoreauEnvelope`,
  `realMoreauEnvelope_le_self`, `smul_sub_mem_realFrechetSubdiff_of_mem_realProximalSet`,
  `smul_sub_mem_realLimitingSubdiff_of_mem_realProximalSet`.
- Sections 4 and 5 (uniform output sampling in Algorithm 1 and Algorithm 2):
  `IsUniformFinSample`, `integral_comp_of_isUniformFinSample`, `fin_avg_le_sqrt_fin_avg_sq`,
  `uniformFinMeasure`.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology InnerProductSpace

namespace Papers.arxiv_2411_14342

/-! ### 1. Real-Valued Moreau Envelope and Proximal Mapping Set -/

section MoreauAndProximalPseudoEMetric

variable {E : Type*} [PseudoEMetricSpace E]

/-- The real-valued Moreau envelope `f_μ(x)` of `f : E → ℝ` with parameter `μ : ℝ` at `x : E`,
defined as `(TauCeti.moreauYosida (fun y ↦ (f y : EReal)) μ.toNNReal x).toReal`. -/
noncomputable def realMoreauEnvelope (f : E → ℝ) (μ : ℝ) (x : E) : ℝ :=
  (TauCeti.moreauYosida (fun y ↦ (f y : EReal)) μ.toNNReal x).toReal

/-- Definitional unfolding of `realMoreauEnvelope`. -/
theorem realMoreauEnvelope_def (f : E → ℝ) (μ : ℝ) (x : E) :
    realMoreauEnvelope f μ x =
      (TauCeti.moreauYosida (fun y ↦ (f y : EReal)) μ.toNNReal x).toReal := rfl

@[simp]
theorem realMoreauEnvelope_const (c μ : ℝ) (x : E) :
    realMoreauEnvelope (fun _ ↦ c) μ x = c := by
  have hle : TauCeti.moreauYosida (fun _ : E ↦ (c : EReal)) μ.toNNReal x ≤ (c : EReal) :=
    TauCeti.moreauYosida_le_self _ _ x
  have hge : (c : EReal) ≤ TauCeti.moreauYosida (fun _ : E ↦ (c : EReal)) μ.toNNReal x :=
    TauCeti.le_moreauYosida_iff.2 fun _ _ ↦ le_add_of_nonneg_right (EReal.coe_ennreal_nonneg _)
  rw [realMoreauEnvelope_def, le_antisymm hle hge, EReal.toReal_coe]

/-- The proximal mapping set `prox_{μ f}(x)` of `f : E → ℝ` with parameter `μ : ℝ` at `x : E`,
defined via `TauCeti.moreauYosidaResolvent (fun y ↦ (f y : EReal)) μ.toNNReal x`. -/
def realProximalSet (f : E → ℝ) (μ : ℝ) (x : E) : Set E :=
  TauCeti.moreauYosidaResolvent (fun y ↦ (f y : EReal)) μ.toNNReal x

/-- Definitional unfolding of `realProximalSet`. -/
theorem realProximalSet_def (f : E → ℝ) (μ : ℝ) (x : E) :
    realProximalSet f μ x =
      TauCeti.moreauYosidaResolvent (fun y ↦ (f y : EReal)) μ.toNNReal x := rfl

/-- Bridge characterization between `realProximalSet` and `TauCeti.moreauYosidaResolvent`. -/
theorem mem_realProximalSet_iff_mem_moreauYosidaResolvent {f : E → ℝ} {μ : ℝ} {x v : E} :
    v ∈ realProximalSet f μ x ↔
      v ∈ TauCeti.moreauYosidaResolvent (fun y ↦ (f y : EReal)) μ.toNNReal x := Iff.rfl

end MoreauAndProximalPseudoEMetric

section MoreauAndProximalEMetric

variable {E : Type*} [EMetricSpace E]

@[simp, grind =]
theorem realMoreauEnvelope_zero (f : E → ℝ) (x : E) :
    realMoreauEnvelope f 0 x = f x := by
  have hle : TauCeti.moreauYosida (fun y ↦ (f y : EReal)) (0 : ℝ).toNNReal x ≤ (f x : EReal) :=
    TauCeti.moreauYosida_le_self _ _ x
  have hge : (f x : EReal) ≤ TauCeti.moreauYosida (fun y ↦ (f y : EReal)) (0 : ℝ).toNNReal x := by
    rw [Real.toNNReal_zero, TauCeti.le_moreauYosida_iff]
    intro y _
    by_cases hxy : y = x
    · subst hxy; simp
    · have hed : edist x y ^ 2 ≠ 0 := pow_ne_zero 2 (mt edist_eq_zero.1 (Ne.symm hxy))
      rw [ENNReal.coe_zero, mul_zero, ENNReal.div_zero hed, EReal.coe_ennreal_top,
        EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
      exact le_top
  rw [realMoreauEnvelope_def, le_antisymm hle hge, EReal.toReal_coe]

@[simp, grind =]
theorem realProximalSet_zero (f : E → ℝ) (x : E) :
    realProximalSet f 0 x = {x} := by
  ext v
  rw [realProximalSet_def, Real.toNNReal_zero, TauCeti.mem_moreauYosidaResolvent_iff,
    Set.mem_singleton_iff]
  refine ⟨fun ⟨_, hv⟩ ↦ ?_, fun hvx ↦ ?_⟩
  · by_contra hvx
    have hed : edist x v ^ 2 ≠ 0 := pow_ne_zero 2 (mt edist_eq_zero.1 (Ne.symm hvx))
    have hx := hv x (by simp)
    rw [ENNReal.coe_zero, mul_zero, ENNReal.div_zero hed, EReal.coe_ennreal_top,
      EReal.add_top_of_ne_bot (EReal.coe_ne_bot _), edist_self, zero_pow two_ne_zero,
      ENNReal.zero_div, EReal.coe_ennreal_zero, add_zero, top_le_iff] at hx
    exact EReal.coe_ne_top _ hx
  · subst hvx
    refine ⟨by simp, fun z _ ↦ ?_⟩
    by_cases hzx : z = v
    · subst hzx; exact le_rfl
    · have hed : edist v z ^ 2 ≠ 0 := pow_ne_zero 2 (mt edist_eq_zero.1 (Ne.symm hzx))
      rw [ENNReal.coe_zero, mul_zero, ENNReal.div_zero hed, EReal.coe_ennreal_top,
        EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
      exact le_top

end MoreauAndProximalEMetric

section MoreauAndProximalNormed

variable {E : Type*} [NormedAddCommGroup E]

/-- On any normed additive commutative group, `realMoreauEnvelope` agrees with
`TauCeti.moreauEnvelope` applied to the `EReal` coercion of `f`. -/
theorem realMoreauEnvelope_eq_moreauEnvelope (f : E → ℝ) (μ : ℝ) (x : E) :
    realMoreauEnvelope f μ x =
      TauCeti.moreauEnvelope (fun y ↦ (f y : EReal)) μ.toNNReal x := by
  rw [realMoreauEnvelope_def, TauCeti.moreauEnvelope_def]

private lemma coe_edist_penalty_eq {μ : ℝ} (hμ : 0 < μ) (x y : E) :
    ((edist x y ^ 2 / (2 * (μ.toNNReal : ℝ≥0∞)) : ℝ≥0∞) : EReal) =
      (((1 / (2 * μ)) * ‖y - x‖ ^ 2 : ℝ) : EReal) := by
  have hτ : 0 < μ.toNNReal := Real.toNNReal_pos.2 hμ
  rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ x y, dist_comm x y, dist_eq_norm,
    Real.coe_toNNReal μ hμ.le, EReal.coe_eq_coe_iff]
  ring

/-- Real quadratic minimizer characterization of `realProximalSet` for `μ > 0`:
`v ∈ realProximalSet f μ x` if and only if
`f v + (1 / (2 * μ)) * ‖v - x‖ ^ 2 ≤ f y + (1 / (2 * μ)) * ‖y - x‖ ^ 2` for all `y : E`. -/
@[grind =]
theorem mem_realProximalSet_iff {f : E → ℝ} {μ : ℝ} (hμ : 0 < μ) {x v : E} :
    v ∈ realProximalSet f μ x ↔
      ∀ y, f v + (1 / (2 * μ)) * ‖v - x‖ ^ 2 ≤ f y + (1 / (2 * μ)) * ‖y - x‖ ^ 2 := by
  rw [realProximalSet_def, TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff]
  refine forall_congr' fun y ↦ ?_
  rw [coe_edist_penalty_eq hμ x v, coe_edist_penalty_eq hμ x y, ← EReal.coe_add, ← EReal.coe_add,
    EReal.coe_le_coe_iff]

/-- Attainment formula for `realMoreauEnvelope`: for `μ > 0` and any proximal point
`v ∈ realProximalSet f μ x`, `realMoreauEnvelope f μ x = f v + (1 / (2 * μ)) * ‖v - x‖ ^ 2`. -/
theorem realMoreauEnvelope_eq_of_mem_realProximalSet {f : E → ℝ} {μ : ℝ} (hμ : 0 < μ) {x v : E}
    (hv : v ∈ realProximalSet f μ x) :
    realMoreauEnvelope f μ x = f v + (1 / (2 * μ)) * ‖v - x‖ ^ 2 := by
  have heq := (TauCeti.mem_moreauYosidaResolvent_iff_eq_moreauYosida.1
    (mem_realProximalSet_iff_mem_moreauYosidaResolvent.1 hv)).2
  rw [coe_edist_penalty_eq hμ x v, ← EReal.coe_add] at heq
  rw [realMoreauEnvelope_def, ← heq, EReal.toReal_coe]

/-- One-step energy decrease for a proximal point: if `0 < μ` and `v ∈ realProximalSet f μ x`,
then `f v + (1 / (2 * μ)) * ‖v - x‖ ^ 2 ≤ f x`. -/
theorem add_norm_sub_sq_le_self_of_mem_realProximalSet {f : E → ℝ} {μ : ℝ} (hμ : 0 < μ) {x v : E}
    (hv : v ∈ realProximalSet f μ x) :
    f v + (1 / (2 * μ)) * ‖v - x‖ ^ 2 ≤ f x := by
  simpa using (mem_realProximalSet_iff hμ).1 hv x

/-- Proximal step-length bound for globally `L`-Lipschitz functions: if `0 < μ`, `0 ≤ L`,
`∀ y z, |f y - f z| ≤ L * ‖y - z‖`, and `v ∈ realProximalSet f μ x`, then `‖v - x‖ ≤ 2 * μ * L`. -/
theorem norm_sub_le_of_mem_realProximalSet_of_lipschitz {f : E → ℝ} {μ L : ℝ} (hμ : 0 < μ)
    (hL : 0 ≤ L) (hlip : ∀ y z, |f y - f z| ≤ L * ‖y - z‖) {x v : E}
    (hv : v ∈ realProximalSet f μ x) :
    ‖v - x‖ ≤ 2 * μ * L := by
  have hdec := add_norm_sub_sq_le_self_of_mem_realProximalSet hμ hv
  have hdiff : f x - f v ≤ L * ‖v - x‖ := by
    simpa [norm_sub_rev] using (le_abs_self _).trans (hlip x v)
  have hsq : (1 / (2 * μ)) * ‖v - x‖ ^ 2 ≤ L * ‖v - x‖ := by linarith
  by_cases h0 : ‖v - x‖ = 0
  · rw [h0]; positivity
  · have hpos : 0 < ‖v - x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    have hmul : ‖v - x‖ ^ 2 ≤ (2 * μ * L) * ‖v - x‖ := by
      have h1 := mul_le_mul_of_nonneg_left hsq (show (0 : ℝ) ≤ 2 * μ by positivity)
      calc ‖v - x‖ ^ 2 = (2 * μ) * ((1 / (2 * μ)) * ‖v - x‖ ^ 2) := by field_simp [hμ.ne']
        _ ≤ (2 * μ) * (L * ‖v - x‖) := h1
        _ = (2 * μ * L) * ‖v - x‖ := by ring
    nlinarith

/-- Lower bound for `realMoreauEnvelope` from a uniform lower bound on the penalized objective:
if `0 < μ` and `b ≤ f y + (1 / (2 * μ)) * ‖y - x‖ ^ 2` for all `y : E`, then
`b ≤ realMoreauEnvelope f μ x`. -/
theorem le_realMoreauEnvelope_of_forall_le_add {f : E → ℝ} {μ b : ℝ} {x : E} (hμ : 0 < μ)
    (hb : ∀ y, b ≤ f y + (1 / (2 * μ)) * ‖y - x‖ ^ 2) :
    b ≤ realMoreauEnvelope f μ x := by
  have hge : (b : EReal) ≤ TauCeti.moreauYosida (fun y ↦ (f y : EReal)) μ.toNNReal x := by
    rw [TauCeti.le_moreauYosida_iff]
    intro y _
    rw [coe_edist_penalty_eq hμ x y, ← EReal.coe_add, EReal.coe_le_coe_iff]
    exact hb y
  have htop : TauCeti.moreauYosida (fun y ↦ (f y : EReal)) μ.toNNReal x ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.coe_ne_top _) (TauCeti.moreauYosida_le_self _ _ x)
  rw [realMoreauEnvelope_def, ← EReal.toReal_coe b]
  exact EReal.toReal_le_toReal hge (EReal.coe_ne_bot _) htop

/-- Lower bound for `realMoreauEnvelope` from a global lower bound on `f`: if `0 < μ` and
`∀ y, b ≤ f y`, then `b ≤ realMoreauEnvelope f μ x`. -/
theorem le_realMoreauEnvelope_of_forall_le {f : E → ℝ} {μ b : ℝ} {x : E} (hμ : 0 < μ)
    (hb : ∀ y, b ≤ f y) :
    b ≤ realMoreauEnvelope f μ x :=
  le_realMoreauEnvelope_of_forall_le_add hμ fun y ↦
    le_add_of_le_of_nonneg (hb y) (by positivity)

/-- Global infimum lower bound for `realMoreauEnvelope`: on a normed group `E`, if `Set.range f`
is bounded below and `0 < μ`, then `sInf (Set.range f) ≤ realMoreauEnvelope f μ x` for every
`x : E`. -/
theorem csInf_range_le_realMoreauEnvelope {f : E → ℝ} (hbdd : BddBelow (Set.range f))
    {μ : ℝ} (hμ : 0 < μ) (x : E) :
    sInf (Set.range f) ≤ realMoreauEnvelope f μ x :=
  le_realMoreauEnvelope_of_forall_le hμ fun y ↦ csInf_le hbdd ⟨y, rfl⟩

/-- Penalized upper bound for `realMoreauEnvelope`: if `0 < μ` and the penalized objective at `x`
is bounded below by some real number, then
`realMoreauEnvelope f μ x ≤ f y + (1 / (2 * μ)) * ‖y - x‖ ^ 2` for every `y : E`. -/
theorem realMoreauEnvelope_le_add_of_bddBelow_penalized {f : E → ℝ} {μ : ℝ} {x : E} (hμ : 0 < μ)
    (hb : ∃ b : ℝ, ∀ z, b ≤ f z + (1 / (2 * μ)) * ‖z - x‖ ^ 2) (y : E) :
    realMoreauEnvelope f μ x ≤ f y + (1 / (2 * μ)) * ‖y - x‖ ^ 2 := by
  obtain ⟨b, hbz⟩ := hb
  have hge : (b : EReal) ≤ TauCeti.moreauYosida (fun z ↦ (f z : EReal)) μ.toNNReal x := by
    rw [TauCeti.le_moreauYosida_iff]
    intro z _
    rw [coe_edist_penalty_eq hμ x z, ← EReal.coe_add, EReal.coe_le_coe_iff]
    exact hbz z
  have hbot : TauCeti.moreauYosida (fun z ↦ (f z : EReal)) μ.toNNReal x ≠ ⊥ :=
    fun h ↦ EReal.coe_ne_bot b (le_bot_iff.1 (h ▸ hge))
  have hle : TauCeti.moreauYosida (fun z ↦ (f z : EReal)) μ.toNNReal x ≤
      (((f y + (1 / (2 * μ)) * ‖y - x‖ ^ 2 : ℝ) : EReal)) := by
    have h1 := TauCeti.moreauYosida_le (fun z ↦ (f z : EReal)) μ.toNNReal (edist_ne_top x y)
    rwa [coe_edist_penalty_eq hμ x y, ← EReal.coe_add] at h1
  rw [realMoreauEnvelope_def, ← EReal.toReal_coe (f y + (1 / (2 * μ)) * ‖y - x‖ ^ 2)]
  exact EReal.toReal_le_toReal hle hbot (EReal.coe_ne_top _)

/-- Penalized upper bound for `realMoreauEnvelope` of a lower-bounded function: if `0 < μ` and
`∃ b, ∀ z, b ≤ f z`, then `realMoreauEnvelope f μ x ≤ f y + (1 / (2 * μ)) * ‖y - x‖ ^ 2` for
every `x y : E`. -/
theorem realMoreauEnvelope_le_add {f : E → ℝ} {μ : ℝ} (hμ : 0 < μ)
    (hb : ∃ b : ℝ, ∀ z, b ≤ f z) (x y : E) :
    realMoreauEnvelope f μ x ≤ f y + (1 / (2 * μ)) * ‖y - x‖ ^ 2 :=
  let ⟨b, hbz⟩ := hb
  realMoreauEnvelope_le_add_of_bddBelow_penalized hμ
    ⟨b, fun z ↦ le_add_of_le_of_nonneg (hbz z) (by positivity)⟩ y

/-- Pointwise dominance of `realMoreauEnvelope` by `f`: if `0 < μ` and `∃ b, ∀ y, b ≤ f y`, then
`realMoreauEnvelope f μ x ≤ f x`. -/
theorem realMoreauEnvelope_le_self {f : E → ℝ} {μ : ℝ} (hμ : 0 < μ) (hb : ∃ b : ℝ, ∀ y, b ≤ f y)
    (x : E) :
    realMoreauEnvelope f μ x ≤ f x := by
  simpa using realMoreauEnvelope_le_add hμ hb x x

end MoreauAndProximalNormed

section MoreauAndProximalInnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Proximal Fermat inclusion for `realFrechetSubdiff`: if `0 < μ` and
`v ∈ realProximalSet f μ x`, then `(1 / μ) • (x - v) ∈ realFrechetSubdiff f v`. -/
theorem smul_sub_mem_realFrechetSubdiff_of_mem_realProximalSet {f : E → ℝ} {μ : ℝ} (hμ : 0 < μ)
    {x v : E} (hv : v ∈ realProximalSet f μ x) :
    (1 / μ) • (x - v) ∈ realFrechetSubdiff f v := by
  have hmin : IsMinOn (fun y ↦ f y + (1 / (2 * μ)) * ‖y - x‖ ^ 2) Set.univ v :=
    isMinOn_univ_iff.2 ((mem_realProximalSet_iff hμ).1 hv)
  have h0 := zero_mem_realFrechetSubdiff_of_isMinOn_univ hmin
  have hfd : HasFDerivAt (fun y : E ↦ (1 / (2 * μ)) * ‖y - x‖ ^ 2)
      (innerSL ℝ ((1 / μ) • (v - x))) v := by
    have h1 := (((hasFDerivAt_id v).sub_const x).norm_sq).const_mul (1 / (2 * μ))
    refine h1.congr_fderiv ?_
    ext w
    simp only [smul_apply, ContinuousLinearMap.comp_id, id_eq, innerSL_apply_apply,
      real_inner_smul_left, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
    field_simp [hμ.ne']
  have hmem := (mem_realFrechetSubdiff_add_iff_of_hasFDerivAt hfd).1 h0
  rwa [zero_sub, ← smul_neg, neg_sub] at hmem

/-- Proximal Fermat inclusion for `realLimitingSubdiff`: if `0 < μ` and
`v ∈ realProximalSet f μ x`, then `(1 / μ) • (x - v) ∈ realLimitingSubdiff f v`. -/
theorem smul_sub_mem_realLimitingSubdiff_of_mem_realProximalSet {f : E → ℝ} {μ : ℝ} (hμ : 0 < μ)
    {x v : E} (hv : v ∈ realProximalSet f μ x) :
    (1 / μ) • (x - v) ∈ realLimitingSubdiff f v :=
  realFrechetSubdiff_subset_realLimitingSubdiff f v
    (smul_sub_mem_realFrechetSubdiff_of_mem_realProximalSet hμ hv)

/-- Finite-dimensional nonemptiness of `realProximalSet` for continuous lower-bounded functions:
on a finite-dimensional real inner product space `E`, if `f : E → ℝ` is continuous,
`∀ y, b ≤ f y`, and `0 < μ`, then `(realProximalSet f μ x).Nonempty` for every `x : E`. -/
theorem nonempty_realProximalSet_of_continuous_bddBelow [FiniteDimensional ℝ E] {f : E → ℝ}
    {b μ : ℝ} (hf : Continuous f) (hb : ∀ y, b ≤ f y) (hμ : 0 < μ) (x : E) :
    (realProximalSet f μ x).Nonempty := by
  let R : ℝ := Real.sqrt (2 * μ * (f x - b))
  have hR_nn : 0 ≤ R := Real.sqrt_nonneg _
  have hrad_nn : 0 ≤ 2 * μ * (f x - b) := mul_nonneg (by positivity) (sub_nonneg.2 (hb x))
  let Φ : E → ℝ := fun y ↦ f y + (1 / (2 * μ)) * ‖y - x‖ ^ 2
  have hΦ_cont : Continuous Φ :=
    hf.add (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2))
  obtain ⟨v, hv_ball, hv_min⟩ := (isCompact_closedBall x R).exists_isMinOn
    ⟨x, Metric.mem_closedBall_self hR_nn⟩ hΦ_cont.continuousOn
  refine ⟨v, (mem_realProximalSet_iff hμ).2 fun y ↦ ?_⟩
  by_cases hy : y ∈ Metric.closedBall x R
  · exact isMinOn_iff.1 hv_min y hy
  · have hlt_R : R < ‖y - x‖ := by
      simpa [Metric.mem_closedBall, dist_eq_norm, not_le] using hy
    have hR_sq : R ^ 2 < ‖y - x‖ ^ 2 := sq_lt_sq.2 (by rwa [abs_of_nonneg hR_nn, abs_norm])
    rw [Real.sq_sqrt hrad_nn] at hR_sq
    have hpen : f x - b < (1 / (2 * μ)) * ‖y - x‖ ^ 2 := by
      have hmul := mul_lt_mul_of_pos_left hR_sq (show (0 : ℝ) < 1 / (2 * μ) by positivity)
      rwa [show (1 / (2 * μ)) * (2 * μ * (f x - b)) = f x - b by field_simp [hμ.ne']] at hmul
    have hv_le_fx : Φ v ≤ f x := by
      simpa [Φ] using isMinOn_iff.1 hv_min x (Metric.mem_closedBall_self hR_nn)
    dsimp only [Φ] at hv_le_fx
    linarith [hb y]

end MoreauAndProximalInnerProduct

/-! ### 2. Uniform Discrete Sampling over `Fin K` -/

section UniformFinSample

/-- `IsUniformFinSample ℙ τ` states that `τ : Ω → Fin K` is measurable and assigns equal measure
`(K : ℝ≥0∞)⁻¹` to every singleton fiber `τ ⁻¹' {k}` (`k : Fin K`). -/
def IsUniformFinSample {Ω : Type*} [MeasurableSpace Ω] {K : ℕ} (ℙ : Measure Ω)
    (τ : Ω → Fin K) : Prop :=
  Measurable τ ∧ ∀ k : Fin K, ℙ (τ ⁻¹' {k}) = (K : ℝ≥0∞)⁻¹

/-- Definitional unfolding of `IsUniformFinSample`. -/
theorem isUniformFinSample_def {Ω : Type*} [MeasurableSpace Ω] {K : ℕ} (ℙ : Measure Ω)
    (τ : Ω → Fin K) :
    IsUniformFinSample ℙ τ = (Measurable τ ∧ ∀ k : Fin K, ℙ (τ ⁻¹' {k}) = (K : ℝ≥0∞)⁻¹) := rfl

@[simp, grind =]
theorem isUniformFinSample_iff {Ω : Type*} [MeasurableSpace Ω] {K : ℕ} {ℙ : Measure Ω}
    {τ : Ω → Fin K} :
    IsUniformFinSample ℙ τ ↔ Measurable τ ∧ ∀ k : Fin K, ℙ (τ ⁻¹' {k}) = (K : ℝ≥0∞)⁻¹ := Iff.rfl

/-- Bochner integrability of any real-valued function composed with a measurable `Fin K`-valued
sample `τ` under a probability measure `ℙ`. -/
theorem integrable_comp_of_isUniformFinSample {Ω : Type*} [MeasurableSpace Ω] {K : ℕ}
    {ℙ : Measure Ω} [IsProbabilityMeasure ℙ] {τ : Ω → Fin K} (hτ : IsUniformFinSample ℙ τ)
    (ψ : Fin K → ℝ) :
    Integrable (fun ω ↦ ψ (τ ω)) ℙ := by
  have hmeas : Measurable (fun ω ↦ ψ (τ ω)) := (measurable_of_countable ψ).comp hτ.1
  refine Integrable.of_bound hmeas.aestronglyMeasurable (∑ k : Fin K, |ψ k|)
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (fun k _ ↦ abs_nonneg (ψ k)) (Finset.mem_univ (τ ω))

/-- Expectation identity for uniform discrete sampling over `Fin K`: for `1 ≤ K`, a probability
measure `ℙ`, and `IsUniformFinSample ℙ τ`, `(∫ ω, ψ (τ ω) ∂ℙ) = (1 / (K : ℝ)) * ∑ k : Fin K, ψ k`.
-/
theorem integral_comp_of_isUniformFinSample {Ω : Type*} [MeasurableSpace Ω] {K : ℕ}
    {ℙ : Measure Ω} [IsProbabilityMeasure ℙ] (hK : 1 ≤ K) {τ : Ω → Fin K}
    (hτ : IsUniformFinSample ℙ τ) (ψ : Fin K → ℝ) :
    (∫ ω, ψ (τ ω) ∂ℙ) = (1 / (K : ℝ)) * ∑ k : Fin K, ψ k := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K from hK)
  have hint_map : Integrable ψ (Measure.map τ ℙ) :=
    (integrable_map_measure (measurable_of_countable ψ).aestronglyMeasurable hτ.1.aemeasurable).2
      (integrable_comp_of_isUniformFinSample hτ ψ)
  rw [← integral_map hτ.1.aemeasurable (measurable_of_countable ψ).aestronglyMeasurable,
    integral_fintype hint_map]
  have hsum : ∑ k : Fin K, (Measure.map τ ℙ).real {k} • ψ k =
      ∑ k : Fin K, (1 / (K : ℝ)) * ψ k := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hinv : ((K : ℝ≥0∞)⁻¹).toReal = 1 / (K : ℝ) := by
      rw [ENNReal.toReal_inv, ENNReal.toReal_natCast]
      field_simp [hK_pos.ne']
    rw [smul_eq_mul, Measure.real, Measure.map_apply hτ.1 (measurableSet_singleton k), hτ.2 k, hinv]
  rw [hsum, ← Finset.mul_sum]

/-- Finite-average Cauchy–Schwarz inequality over `Fin K`: for `1 ≤ K` and `ψ : Fin K → ℝ`,
`(1 / (K : ℝ)) * ∑ k : Fin K, ψ k ≤ Real.sqrt ((1 / (K : ℝ)) * ∑ k : Fin K, (ψ k) ^ 2)`. -/
theorem fin_avg_le_sqrt_fin_avg_sq {K : ℕ} (hK : 1 ≤ K) (ψ : Fin K → ℝ) :
    (1 / (K : ℝ)) * ∑ k : Fin K, ψ k ≤
      Real.sqrt ((1 / (K : ℝ)) * ∑ k : Fin K, (ψ k) ^ 2) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K from hK)
  let μ : ℝ := (1 / (K : ℝ)) * ∑ k : Fin K, ψ k
  refine Real.le_sqrt_of_sq_le ?_
  have hsum_nn : 0 ≤ ∑ k : Fin K, (ψ k - μ) ^ 2 := Finset.sum_nonneg fun k _ ↦ sq_nonneg _
  have hexpand : ∑ k : Fin K, (ψ k - μ) ^ 2 =
      (∑ k : Fin K, (ψ k) ^ 2) - (K : ℝ) * μ ^ 2 := by
    have h1 : ∑ k : Fin K, (ψ k - μ) ^ 2 =
        (∑ k : Fin K, (ψ k) ^ 2) - 2 * μ * (∑ k : Fin K, ψ k) + (K : ℝ) * μ ^ 2 := by
      calc ∑ k : Fin K, (ψ k - μ) ^ 2
          = ∑ k : Fin K, ((ψ k) ^ 2 - 2 * μ * ψ k + μ ^ 2) :=
            Finset.sum_congr rfl fun k _ ↦ by ring
        _ = (∑ k : Fin K, (ψ k) ^ 2) - (∑ k : Fin K, 2 * μ * ψ k) + ∑ _k : Fin K, μ ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
        _ = (∑ k : Fin K, (ψ k) ^ 2) - 2 * μ * (∑ k : Fin K, ψ k) + (K : ℝ) * μ ^ 2 := by
            rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul]
    have hsum_eq : ∑ k : Fin K, ψ k = (K : ℝ) * μ := by
      dsimp only [μ]
      field_simp [hK_pos.ne']
    rw [h1, hsum_eq]
    ring
  have hmul : (K : ℝ) * μ ^ 2 ≤ ∑ k : Fin K, (ψ k) ^ 2 := by linarith
  have hdiv := mul_le_mul_of_nonneg_left hmul (show (0 : ℝ) ≤ 1 / (K : ℝ) by positivity)
  rwa [show (1 / (K : ℝ)) * ((K : ℝ) * μ ^ 2) = μ ^ 2 by field_simp [hK_pos.ne']] at hdiv

/-- `L²`-to-`L¹` expectation bound for uniform discrete sampling over `Fin K`: for `1 ≤ K`, a
probability measure `ℙ`, `IsUniformFinSample ℙ τ`, and `ψ : Fin K → ℝ`,
`(∫ ω, ψ (τ ω) ∂ℙ) ≤ Real.sqrt (∫ ω, (ψ (τ ω)) ^ 2 ∂ℙ)`. -/
theorem integral_comp_le_sqrt_integral_sq_of_isUniformFinSample {Ω : Type*} [MeasurableSpace Ω]
    {K : ℕ} {ℙ : Measure Ω} [IsProbabilityMeasure ℙ] (hK : 1 ≤ K) {τ : Ω → Fin K}
    (hτ : IsUniformFinSample ℙ τ) (ψ : Fin K → ℝ) :
    (∫ ω, ψ (τ ω) ∂ℙ) ≤ Real.sqrt (∫ ω, (ψ (τ ω)) ^ 2 ∂ℙ) := by
  rw [integral_comp_of_isUniformFinSample hK hτ ψ,
    integral_comp_of_isUniformFinSample hK hτ (fun k ↦ (ψ k) ^ 2)]
  exact fin_avg_le_sqrt_fin_avg_sq hK ψ

/-- The canonical uniform discrete measure `(K : ℝ≥0∞)⁻¹ • Measure.count` on `Fin K` (a probability
measure whenever `1 ≤ K`). -/
noncomputable def uniformFinMeasure (K : ℕ) : Measure (Fin K) :=
  (K : ℝ≥0∞)⁻¹ • Measure.count

/-- Definitional unfolding of `uniformFinMeasure`. -/
theorem uniformFinMeasure_def (K : ℕ) :
    uniformFinMeasure K = (K : ℝ≥0∞)⁻¹ • Measure.count := rfl

@[simp, grind =]
theorem uniformFinMeasure_singleton {K : ℕ} (k : Fin K) :
    uniformFinMeasure K {k} = (K : ℝ≥0∞)⁻¹ := by
  rw [uniformFinMeasure_def, smul_apply, Measure.count_singleton, smul_eq_mul, mul_one]

/-- Whenever `1 ≤ K`, `uniformFinMeasure K` is a probability measure on `Fin K`. -/
theorem isProbabilityMeasure_uniformFinMeasure {K : ℕ} (hK : 1 ≤ K) :
    IsProbabilityMeasure (uniformFinMeasure K) := by
  refine ⟨?_⟩
  have hK_ne : (K : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (show 0 < K from hK).ne'
  rw [uniformFinMeasure_def, smul_apply, Measure.count_univ, ENat.card_eq_coe_fintype_card,
    Fintype.card_fin, ENat.toENNReal_coe, smul_eq_mul, ENNReal.inv_mul_cancel hK_ne
      (ENNReal.natCast_ne_top K)]

/-- For `1 ≤ K`, the identity map `id : Fin K → Fin K` is a uniform `Fin K`-sample under
`uniformFinMeasure K`. -/
theorem isUniformFinSample_uniformFinMeasure_id {K : ℕ} (hK : 1 ≤ K) :
    IsUniformFinSample (uniformFinMeasure K) id := by
  have hK_ne : (K : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (show 0 < K from hK).ne'
  refine ⟨measurable_id, fun k ↦
    (ENNReal.mul_left_inj hK_ne (ENNReal.natCast_ne_top K)).1 ?_⟩
  change uniformFinMeasure K {k} * (K : ℝ≥0∞) = (K : ℝ≥0∞)⁻¹ * (K : ℝ≥0∞)
  rw [uniformFinMeasure_singleton]

end UniformFinSample

end Papers.arxiv_2411_14342
