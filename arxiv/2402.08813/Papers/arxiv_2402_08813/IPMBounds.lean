module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Berk Bozkurt, Aditya Mahajan, Ashutosh
   Nayyar, Yi Ouyang, "Model approximation in MDPs with unbounded per-step cost",
   arXiv:2402.08813, https://arxiv.org/abs/2402.08813. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_08813.AffineBounds
public import Papers.arxiv_2402_08813.IPMMetrics

import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# IPM-Based Approximation Bounds (`lem:mismatch_bounds` and `thm:weighted_IPM`)

Integral-probability-metric (IPM) bounds on affine Bellman mismatch functionals
(`lem:mismatch_bounds`) and weighted IPM approximation theorems (`thm:weighted_IPM`). For the
total-variation / Wasserstein-1 / weighted TV specializations (`cor:AIS_sup`) and Section 5.4
certainty-equivalence bounds (`eq:CE-bound`), see `Papers.arxiv_2402_08813.CEAndAISBounds`.

## Main declarations

* `Papers.arxiv_2402_08813.IsPolicyStable.{policyNextKernel_mem_probWeightedSet,
  openLoop_kernel_mem_probWeightedSet}`, `minkowskiRel_smul_of_pos`:
  `w`-moment membership and positive homogeneity of the Minkowski functional.
* `Papers.arxiv_2402_08813.ofReal_bellmanMismatchPairAlpha_le_ipm`,
  `bellmanMismatchPairAlpha_le_ipm`, `bellmanOptMismatchERealAlpha_{hatOptVal,origOptVal}_le_ipm`,
  `bellmanMaxMismatchAlpha_le_ipm`: `lem:mismatch_bounds` parts 1–4.
* `Papers.arxiv_2402_08813.thm_weighted_IPM_part{1_hat,1_orig,2,3,4_hat,4_orig}`:
  `thm:weighted_IPM` parts 1–4 (in `ℝ≥0∞` and finite `ℝ`).

All declarations use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

Corresponds to `main.tex` (`arXiv:2402.08813`, Section 5.3 and
Appendix D): `lem:mismatch_bounds` (`1095-1123`, `1848-1884`) and `thm:weighted_IPM`
(`1128-1179`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal NNReal

namespace Papers.arxiv_2402_08813

/-! ### 1. Core IPM Bridges and `Lemma \ref{lem:mismatch_bounds}` -/

section ArithmeticHelpers

private lemma coe_smul_weightedSupFun {S : Type*} {w : S → ℝ} (α₁ : ℝ)
    (v : WeightedSupFun S w) : (⇑(α₁ • v : WeightedSupFun S w) : S → ℝ) = α₁ • (v : S → ℝ) :=
  funext fun _ ↦ by rw [WeightedSupFun.coe_smul]; rfl

private lemma coe_smul_measurableSub {S : Type*} [MeasurableSpace S] {w : S → ℝ} (α₁ : ℝ)
    (v : measurableWeightedSubmodule S w) :
    ((α₁ • v : measurableWeightedSubmodule S w) : S → ℝ) = α₁ • (v : S → ℝ) :=
  funext fun _ ↦ by rw [Submodule.coe_smul_of_tower, WeightedSupFun.coe_smul]; rfl

private lemma ofReal_toReal_le_of_eq_ofReal {x y : ℝ≥0∞} {r : ℝ} (heq : x = ENNReal.ofReal r)
    (hle : x ≤ y) : ENNReal.ofReal x.toReal ≤ y := by
  rwa [ENNReal.ofReal_toReal (heq ▸ ENNReal.ofReal_ne_top)]

private lemma ofReal_norm_le_of_pointwise {S : Type*} {w : S → ℝ} (hw : ∀ s, 1 ≤ w s)
    (f : WeightedSupFun S w) {R : ℝ≥0∞} (hpt : ∀ s, ENNReal.ofReal (|f s| / w s) ≤ R) :
    ENNReal.ofReal ‖f‖ ≤ R := by
  have : IsPosWeight w := isPosWeight_of_one_le hw
  by_cases hR : R = ⊤
  · rw [hR]; exact le_top
  · refine (ENNReal.ofReal_le_iff_le_toReal hR).mpr ((WeightedSupFun.norm_le_iff
      ENNReal.toReal_nonneg).mpr fun s ↦ (div_le_iff₀ (zero_lt_one.trans_le (hw s))).mp
        ((ENNReal.ofReal_le_iff_le_toReal hR).mp (hpt s)))

private lemma toReal_le_of_ofReal_le_mul_add {r : ℝ} {k a b c d : ℝ≥0∞}
    (hle : ENNReal.ofReal r ≤ k * (a + b * c * d)) (hk : k ≠ ⊤) (ha : a ≠ ⊤) (hb : b ≠ ⊤)
    (hc : c ≠ ⊤) (hd : d ≠ ⊤) :
    r ≤ k.toReal * (a.toReal + b.toReal * c.toReal * d.toReal) := by
  have hmul := ENNReal.mul_ne_top (ENNReal.mul_ne_top hb hc) hd
  have h1 := (ENNReal.ofReal_le_iff_le_toReal
    (ENNReal.mul_ne_top hk (ENNReal.add_ne_top.mpr ⟨ha, hmul⟩))).mp hle
  simp only [ENNReal.toReal_mul, ENNReal.toReal_add ha hmul] at h1; exact h1

private lemma toReal_le_of_ofReal_le_add_mul3 {r : ℝ} {a b c d : ℝ≥0∞}
    (hle : ENNReal.ofReal r ≤ a + b * c * d) (ha : a ≠ ⊤) (hb : b ≠ ⊤) (hc : c ≠ ⊤) (hd : d ≠ ⊤) :
    r ≤ a.toReal + b.toReal * c.toReal * d.toReal := by
  have h := toReal_le_of_ofReal_le_mul_add (by simpa only [one_mul] using hle)
    ENNReal.one_ne_top ha hb hc hd
  rwa [ENNReal.toReal_one, one_mul] at h

private lemma toReal_cor_AIS_sup_of_ofReal {r α₁ γ κ : ℝ} (hα₁ : 0 < α₁) (hγ : 0 ≤ γ)
    (hγκ : γ * κ < 1) {e m k : ℝ≥0∞} (hle : ENNReal.ofReal r ≤
      ENNReal.ofReal (2 / (α₁ * (1 - γ * κ))) * (e + ENNReal.ofReal γ * m * k))
    (he : e ≠ ⊤) (hm : m ≠ ⊤) (hk : k ≠ ⊤) :
    r ≤ (2 / (α₁ * (1 - γ * κ))) * (e.toReal + γ * m.toReal * k.toReal) := by
  have h := toReal_le_of_ofReal_le_mul_add hle ENNReal.ofReal_ne_top he ENNReal.ofReal_ne_top hm hk
  rwa [ENNReal.toReal_ofReal (div_nonneg zero_le_two (mul_pos hα₁ (sub_pos.mpr hγκ)).le),
    ENNReal.toReal_ofReal hγ] at h

private lemma toReal_weighted_ipm_hat_sum {r c γ : ℝ} (hc : 0 ≤ c) (hγ : 0 ≤ γ)
    {e₁ e₂ m k₁ k₂ : ℝ≥0∞}
    (hle : ENNReal.ofReal r ≤ ENNReal.ofReal c * (e₁ + e₂ + ENNReal.ofReal γ * m * (k₁ + k₂)))
    (he₁ : e₁ ≠ ⊤) (he₂ : e₂ ≠ ⊤) (hm : m ≠ ⊤) (hk₁ : k₁ ≠ ⊤) (hk₂ : k₂ ≠ ⊤) :
    r ≤ c * (e₁.toReal + e₂.toReal + γ * m.toReal * (k₁.toReal + k₂.toReal)) := by
  have he := ENNReal.add_ne_top.mpr ⟨he₁, he₂⟩
  have hmk := ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := γ)) hm)
    (ENNReal.add_ne_top.mpr ⟨hk₁, hk₂⟩)
  have h1 := (ENNReal.ofReal_le_iff_le_toReal (ENNReal.mul_ne_top
    (ENNReal.ofReal_ne_top (r := c)) (ENNReal.add_ne_top.mpr ⟨he, hmk⟩))).mp hle
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc, ENNReal.toReal_add he hmk,
    ENNReal.toReal_add he₁ he₂, ENNReal.toReal_ofReal hγ, ENNReal.toReal_add hk₁ hk₂] at h1
  exact h1

private lemma toReal_weighted_ipm_orig_branch {r α₁ γ κ : ℝ} (hα₁ : 0 < α₁) (hγ : 0 ≤ γ)
    (hκ : 0 ≤ κ) (hγκ : γ * κ < 1) {e₁ e₂ mink k₁ k₂ : ℝ≥0∞}
    (hle : ENNReal.ofReal r ≤ ENNReal.ofReal (1 / (α₁ * (1 - γ * κ))) *
        (e₁ + ENNReal.ofReal α₁ * ENNReal.ofReal γ * mink * k₁) +
      ENNReal.ofReal ((1 + γ * κ) / (α₁ * (1 - γ * κ) ^ 2)) *
        (e₂ + ENNReal.ofReal α₁ * ENNReal.ofReal γ * mink * k₂))
    (he₁ : e₁ ≠ ⊤) (he₂ : e₂ ≠ ⊤) (hmink : mink ≠ ⊤) (hk₁ : k₁ ≠ ⊤) (hk₂ : k₂ ≠ ⊤) :
    r ≤ (1 / (α₁ * (1 - γ * κ))) * (e₁.toReal + α₁ * γ * mink.toReal * k₁.toReal) +
      ((1 + γ * κ) / (α₁ * (1 - γ * κ) ^ 2)) * (e₂.toReal + α₁ * γ * mink.toReal * k₂.toReal) := by
  have h1γ := sub_pos.mpr hγκ
  have hc1 : 0 ≤ 1 / (α₁ * (1 - γ * κ)) := div_nonneg zero_le_one (mul_pos hα₁ h1γ).le
  have hc2 : 0 ≤ (1 + γ * κ) / (α₁ * (1 - γ * κ) ^ 2) :=
    div_nonneg (by linarith [mul_nonneg hγ hκ]) (mul_pos hα₁ (sq_pos_of_pos h1γ)).le
  have hs := ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := α₁)) (ENNReal.ofReal_ne_top (r := γ))) hmink
  have hb₁ := ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := 1 / (α₁ * (1 - γ * κ))))
    (ENNReal.add_ne_top.mpr ⟨he₁, ENNReal.mul_ne_top hs hk₁⟩)
  have hb₂ := ENNReal.mul_ne_top
    (ENNReal.ofReal_ne_top (r := (1 + γ * κ) / (α₁ * (1 - γ * κ) ^ 2)))
    (ENNReal.add_ne_top.mpr ⟨he₂, ENNReal.mul_ne_top hs hk₂⟩)
  have h1 := (ENNReal.ofReal_le_iff_le_toReal (ENNReal.add_ne_top.mpr ⟨hb₁, hb₂⟩)).mp hle
  rw [ENNReal.toReal_add hb₁ hb₂] at h1
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_add he₁ (ENNReal.mul_ne_top hs hk₁),
    ENNReal.toReal_add he₂ (ENNReal.mul_ne_top hs hk₂), ENNReal.toReal_ofReal hc1,
    ENNReal.toReal_ofReal hc2, ENNReal.toReal_ofReal hα₁.le, ENNReal.toReal_ofReal hγ] using h1

private lemma weighted_ipm_orig_ofReal_combine {r α₁ γ κ d₁ d₂ : ℝ} (hα₁ : 0 < α₁) (hγ : 0 ≤ γ)
    (hκ : 0 ≤ κ) (hγκ : γ * κ < 1) (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂)
    (hr : r ≤ (1 / (α₁ * (1 - γ * κ))) * d₁ + ((1 + γ * κ) / (α₁ * (1 - γ * κ) ^ 2)) * d₂)
    {e₁ e₂ : ℝ≥0∞} (hb₁ : ENNReal.ofReal d₁ ≤ e₁) (hb₂ : ENNReal.ofReal d₂ ≤ e₂) :
    ENNReal.ofReal r ≤ ENNReal.ofReal (1 / (α₁ * (1 - γ * κ))) * e₁ +
      ENNReal.ofReal ((1 + γ * κ) / (α₁ * (1 - γ * κ) ^ 2)) * e₂ := by
  set c₁ := 1 / (α₁ * (1 - γ * κ)); set c₂ := (1 + γ * κ) / (α₁ * (1 - γ * κ) ^ 2)
  have hc₁ : 0 ≤ c₁ := div_nonneg zero_le_one (mul_pos hα₁ (sub_pos.mpr hγκ)).le
  have hc₂ : 0 ≤ c₂ :=
    div_nonneg (by linarith [mul_nonneg hγ hκ]) (mul_pos hα₁ (sq_pos_of_pos (sub_pos.mpr hγκ))).le
  calc ENNReal.ofReal r ≤ ENNReal.ofReal (c₁ * d₁ + c₂ * d₂) := ENNReal.ofReal_le_ofReal hr
    _ = ENNReal.ofReal c₁ * ENNReal.ofReal d₁ + ENNReal.ofReal c₂ * ENNReal.ofReal d₂ := by
        rw [ENNReal.ofReal_add (mul_nonneg hc₁ hd₁) (mul_nonneg hc₂ hd₂),
          ENNReal.ofReal_mul hc₁, ENNReal.ofReal_mul hc₂]
    _ ≤ ENNReal.ofReal c₁ * e₁ + ENNReal.ofReal c₂ * e₂ := add_le_add (by gcongr) (by gcongr)

private lemma weighted_ipm_hat_ofReal_combine {r c d₁ d₂ : ℝ} (hc : 0 ≤ c) (hd₁ : 0 ≤ d₁)
    (hd₂ : 0 ≤ d₂) (hr : r ≤ c * (d₁ + d₂)) {e₁ e₂ g k₁ k₂ : ℝ≥0∞}
    (hb₁ : ENNReal.ofReal d₁ ≤ e₁ + g * k₁) (hb₂ : ENNReal.ofReal d₂ ≤ e₂ + g * k₂) :
    ENNReal.ofReal r ≤ ENNReal.ofReal c * (e₁ + e₂ + g * (k₁ + k₂)) := by
  refine (ENNReal.ofReal_le_ofReal hr).trans ?_
  rw [ENNReal.ofReal_mul hc, ENNReal.ofReal_add hd₁ hd₂]
  exact mul_le_mul_of_nonneg_left ((add_le_add hb₁ hb₂).trans_eq (by rw [mul_add]; ac_rfl)) zero_le

end ArithmeticHelpers

section MismatchCore

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]

/-- Optimal value function `\hat V^\star` bundled in `measurableWeightedSubmodule S w`. -/
abbrev AssmDPSolvable.hatOptValSub {M Mhat : MDP S A} {w : S → ℝ}
    (hDP : AssmDPSolvable M Mhat w) : measurableWeightedSubmodule S w :=
  ⟨hDP.hatOptVal,
    mem_measurableWeightedSubmodule_iff.mpr (mem_valueSet_iff.mp hDP.hatOptVal_mem).1⟩

/-- Optimal value function `V^\star` bundled in `measurableWeightedSubmodule S w`. -/
abbrev AssmDPSolvable.origOptValSub {M Mhat : MDP S A} {w : S → ℝ}
    (hDP : AssmDPSolvable M Mhat w) : measurableWeightedSubmodule S w :=
  ⟨hDP.origOptVal,
    mem_measurableWeightedSubmodule_iff.mpr (mem_valueSet_iff.mp hDP.origOptVal_mem).1⟩

/-- If `π` is `(κ, w)`-stable in `M`, then `policyNextKernel M π s ∈ probWeightedSet S w`. -/
theorem IsPolicyStable.policyNextKernel_mem_probWeightedSet {M : MDP S A} {κ : ℝ} {w : S → ℝ}
    {π : Kernel S A} [IsMarkovKernel π] (hπ : IsPolicyStable M κ w π) (s : S) :
    policyNextKernel M π s ∈ probWeightedSet S w := by
  have : IsMarkovKernel (policyNextKernel M π) := isMarkovKernel_policyNextKernel M π
  exact mem_probWeightedSet_iff.mpr ⟨inferInstance, hπ.integrable_weight s⟩

/-- If `openLoopPolicy a` is `(κ, w)`-stable in `M`, then
`M.kernel (s, a) ∈ probWeightedSet S w`. -/
theorem IsPolicyStable.openLoop_kernel_mem_probWeightedSet {M : MDP S A} {κ : ℝ} {w : S → ℝ}
    {a : A} (hπ : IsPolicyStable M κ w (openLoopPolicy a)) (s : S) :
    M.kernel (s, a) ∈ probWeightedSet S w := by
  simpa [policyNextKernel_openLoopPolicy] using hπ.policyNextKernel_mem_probWeightedSet s

private lemma minkowskiRel_smul_le_of_pos {w : S → ℝ} (F : Set (measurableWeightedSubmodule S w))
    {α : ℝ} (hα : 0 < α) (f : measurableWeightedSubmodule S w) :
    minkowskiRel F (α • f) ≤ ENNReal.ofReal α * minkowskiRel F f := by
  let a : ℝ≥0 := ⟨α, hα.le⟩
  have ha_ne0 : (a : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr (ne_of_gt hα)
  rw [show ENNReal.ofReal α = (a : ℝ≥0∞) from ENNReal.ofReal_coe_nnreal (p := a)]
  refine (ENNReal.inv_mul_le_iff ha_ne0 ENNReal.coe_ne_top).mp ?_
  rw [minkowskiRel_def F f]
  refine le_iInf fun ρ ↦ le_iInf fun hρ ↦ le_iInf fun hmem ↦
    (ENNReal.inv_mul_le_iff ha_ne0 ENNReal.coe_ne_top).mpr ?_
  have hcoef : ((a * ρ : ℝ≥0) : ℝ)⁻¹ * α = (ρ : ℝ)⁻¹ := by
    change (α * (ρ : ℝ))⁻¹ * α = (ρ : ℝ)⁻¹; field_simp [hα.ne']
  have hmem' : (((a * ρ)⁻¹ : ℝ≥0) : ℝ) • (α • f) ∈ F := by rwa [smul_smul, NNReal.coe_inv, hcoef]
  rw [minkowskiRel_def F (α • f), ← ENNReal.coe_mul]
  exact (iInf_le _ (a * ρ)).trans <| (iInf_le _ (mul_pos hα hρ)).trans (iInf_le _ hmem')

/-- Positive homogeneity of `minkowskiRel`: for `0 < α`,
`minkowskiRel F (α • f) = ENNReal.ofReal α * minkowskiRel F f`. -/
theorem minkowskiRel_smul_of_pos {w : S → ℝ} (F : Set (measurableWeightedSubmodule S w)) {α : ℝ}
    (hα : 0 < α) (f : measurableWeightedSubmodule S w) :
    minkowskiRel F (α • f) = ENNReal.ofReal α * minkowskiRel F f := by
  refine le_antisymm (minkowskiRel_smul_le_of_pos F hα f) ?_
  have h2 := minkowskiRel_smul_le_of_pos F (inv_pos.mpr hα) (α • f)
  rw [smul_smul, inv_mul_cancel₀ hα.ne', one_smul, ENNReal.ofReal_inv_of_pos hα] at h2
  calc ENNReal.ofReal α * minkowskiRel F f
      ≤ ENNReal.ofReal α * ((ENNReal.ofReal α)⁻¹ * minkowskiRel F (α • f)) := by gcongr
    _ = minkowskiRel F (α • f) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hα).ne'
          ENNReal.ofReal_ne_top, one_mul]

private lemma ipm_bound_of_const_vanish {w : S → ℝ} {F : Set (measurableWeightedSubmodule S w)}
    {v : measurableWeightedSubmodule S w}
    (h_zero : minkowskiRel F v = 0 → ∀ {ν₁ ν₂ : Measure S}, ν₁ ∈ probWeightedSet S w →
      ν₂ ∈ probWeightedSet S w → ∫ s, (v : S → ℝ) s ∂ν₁ = ∫ s, (v : S → ℝ) s ∂ν₂)
    (h_top : minkowskiRel F v = ⊤ → ∀ {ν₁ ν₂ : Measure S}, ν₁ ∈ probWeightedSet S w →
      ν₂ ∈ probWeightedSet S w → ipmDist F ν₁ ν₂ = 0 →
      ∫ s, (v : S → ℝ) s ∂ν₁ = ∫ s, (v : S → ℝ) s ∂ν₂) :
    ∀ {ν₁ ν₂ : Measure S}, ν₁ ∈ probWeightedSet S w → ν₂ ∈ probWeightedSet S w →
      ENNReal.ofReal |∫ s, (v : S → ℝ) s ∂ν₁ - ∫ s, (v : S → ℝ) s ∂ν₂| ≤
        minkowskiRel F v * ipmDist F ν₁ ν₂ :=
  fun hν₁ hν₂ ↦ eq_IPM_main_of_const_vanish (fun h0 ↦ h_zero h0 hν₁ hν₂)
    (fun htop hd0 ↦ h_top htop hν₁ hν₂ hd0)

private lemma ipmDist_ne_top_of_div_le {w : S → ℝ} {F : Set (measurableWeightedSubmodule S w)}
    {ν₁ ν₂ : Measure S} {B : ℝ≥0∞} {s : S} (hws : 0 < w s) (hB : B ≠ ⊤)
    (hle : ipmDist F ν₁ ν₂ / ENNReal.ofReal (w s) ≤ B) :
    ipmDist F ν₁ ν₂ ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top hB ENNReal.ofReal_ne_top)
    ((ENNReal.div_le_iff_le_mul (Or.inl (ENNReal.ofReal_pos.mpr hws).ne')
      (Or.inl ENNReal.ofReal_ne_top)).mp hle)

private lemma ipm_bound_of_pair_ne_top {M Mhat : MDP S A} {w : S → ℝ} (hw : ∀ s, 1 ≤ w s)
    {F : Set (measurableWeightedSubmodule S w)} {π πhat : Kernel S A}
    (v : measurableWeightedSubmodule S w) (hmink : minkowskiRel F v ≠ ⊤)
    (hker : modelKernelDistPair M Mhat w F π πhat ≠ ⊤) (s : S) :
    ENNReal.ofReal |∫ s', (v : S → ℝ) s' ∂(policyNextKernel M π s) -
        ∫ s', (v : S → ℝ) s' ∂(policyNextKernel Mhat πhat s)| ≤
      minkowskiRel F v * ipmDist F (policyNextKernel M π s) (policyNextKernel Mhat πhat s) := by
  have hd : ipmDist F (policyNextKernel M π s) (policyNextKernel Mhat πhat s) ≠ ⊤ :=
    ipmDist_ne_top_of_div_le (zero_lt_one.trans_le (hw s)) hker <|
      (modelKernelDistPair_def M Mhat w F π πhat).symm ▸ le_iSup (fun s' ↦
        ipmDist F (policyNextKernel M π s') (policyNextKernel Mhat πhat s') /
          ENNReal.ofReal (w s')) s
  exact eq_IPM_main_of_ne_top (Or.inl hd) (Or.inl hmink)

private lemma ipm_bound_of_max_ne_top {M Mhat : MDP S A} {w : S → ℝ} (hw : ∀ s, 1 ≤ w s)
    {F : Set (measurableWeightedSubmodule S w)} (v : measurableWeightedSubmodule S w)
    (hmink : minkowskiRel F v ≠ ⊤) (hker : modelKernelDistMax M Mhat w F ≠ ⊤) (s : S) (a : A) :
    ENNReal.ofReal |∫ s', (v : S → ℝ) s' ∂(M.kernel (s, a)) -
        ∫ s', (v : S → ℝ) s' ∂(Mhat.kernel (s, a))| ≤
      minkowskiRel F v * ipmDist F (M.kernel (s, a)) (Mhat.kernel (s, a)) := by
  have hd : ipmDist F (M.kernel (s, a)) (Mhat.kernel (s, a)) ≠ ⊤ :=
    ipmDist_ne_top_of_div_le (zero_lt_one.trans_le (hw s)) hker <|
      (modelKernelDistMax_def M Mhat w F).symm ▸ le_iSup₂ (f := fun s' a' ↦
        ipmDist F (M.kernel (s', a')) (Mhat.kernel (s', a')) / ENNReal.ofReal (w s')) s a
  exact eq_IPM_main_of_ne_top (Or.inl hd) (Or.inl hmink)

private lemma bellmanMismatchPairAlpha_nonneg (M Mhat : MDP S A) (α₁ α₂ : ℝ) (hα₁ : 0 < α₁)
    {w : S → ℝ} (hw : ∀ s, 1 ≤ w s) {κ κhat : ℝ} {π πhat : Kernel S A} [IsMarkovKernel π]
    [IsMarkovKernel πhat] (hπ : IsPolicyStable M κ w π) (hπhat : IsPolicyStable Mhat κhat w πhat)
    (v : WeightedSupFun S w) (hv : Measurable v) :
    0 ≤ bellmanMismatchPairAlpha M Mhat α₁ α₂ hα₁ hw hπ hπhat v hv := by
  rw [bellmanMismatchPairAlpha_def]; exact bellmanMismatchPair_nonneg _ _ _ _ _ _ _

private lemma bellmanMismatchPolicyAlpha_nonneg (M Mhat : MDP S A) (α₁ α₂ : ℝ) (hα₁ : 0 < α₁)
    {w : S → ℝ} (hw : ∀ s, 1 ≤ w s) {κ κhat : ℝ} {π : Kernel S A} [IsMarkovKernel π]
    (hπ : IsPolicyStable M κ w π) (hπhat : IsPolicyStable Mhat κhat w π) (v : WeightedSupFun S w)
    (hv : Measurable v) :
    0 ≤ bellmanMismatchPolicyAlpha M Mhat α₁ α₂ hα₁ hw hπ hπhat v hv := by
  rw [bellmanMismatchPolicyAlpha_def]; exact bellmanMismatchPolicy_nonneg _ _ _ _ _ _ _

private lemma bellmanMismatchPolicyAlpha_eq_pair {M Mhat : MDP S A} {α₁ α₂ : ℝ} (hα₁ : 0 < α₁)
    {w : S → ℝ} (hw : ∀ s, 1 ≤ w s) {κ κhat : ℝ} {π : Kernel S A} [IsMarkovKernel π]
    (hπ : IsPolicyStable M κ w π) (hπhat : IsPolicyStable Mhat κhat w π) (v : WeightedSupFun S w)
    (hv : Measurable v) :
    bellmanMismatchPolicyAlpha M Mhat α₁ α₂ hα₁ hw hπ hπhat v hv =
      bellmanMismatchPairAlpha M Mhat α₁ α₂ hα₁ hw hπ hπhat v hv := by
  rw [bellmanMismatchPolicyAlpha_def, bellmanMismatchPolicy_eq_pair, bellmanMismatchPairAlpha_def]

private lemma ofReal_bellmanMismatchPairAlpha_le_of_kernel_bound (M Mhat : MDP S A)
    (hγ : Mhat.γ = M.γ) (α₁ α₂ : ℝ) (hα₁ : 0 < α₁) {w : S → ℝ} (hw : ∀ s, 1 ≤ w s) {κ κhat : ℝ}
    {π πhat : Kernel S A} [IsMarkovKernel π] [IsMarkovKernel πhat] (hπ : IsPolicyStable M κ w π)
    (_ : IsPolicyStable Mhat κhat w πhat) (v : measurableWeightedSubmodule S w) (C : ℝ≥0∞)
    (D : S → ℝ≥0∞)
    (hk : ∀ s, ENNReal.ofReal |∫ s', (v : S → ℝ) s' ∂(policyNextKernel M π s) -
        ∫ s', (v : S → ℝ) s' ∂(policyNextKernel Mhat πhat s)| ≤ C * D s) :
    ENNReal.ofReal (bellmanMismatchPairAlpha M Mhat α₁ α₂ hα₁ hw hπ ‹_›
        (v : WeightedSupFun S w) (mem_measurableWeightedSubmodule_iff.mp v.2)) ≤
      modelCostDistPair M Mhat α₁ α₂ w π πhat +
        ENNReal.ofReal M.γ * C * ⨆ s : S, D s / ENNReal.ofReal (w s) := by
  rw [bellmanMismatchPairAlpha_def, bellmanMismatchPair_def]
  refine ofReal_norm_le_of_pointwise hw _ fun s ↦ ?_
  have hws : 0 < w s := zero_lt_one.trans_le (hw s)
  rw [WeightedSupFun.coe_sub, bellmanOpSub_apply, bellmanOpSub_apply, bellmanOpReal_def,
    bellmanOpReal_def, policyCost_affineMDP M α₁ α₂ hα₁ π (hπ.integrable_cost s), affineMDP_γ,
    policyNextKernel_affineMDP, hγ]
  set dc := α₁ * policyCost M π s + α₂ - policyCost Mhat πhat s
  set di := ∫ s', (v : S → ℝ) s' ∂(policyNextKernel M π s) -
    ∫ s', (v : S → ℝ) s' ∂(policyNextKernel Mhat πhat s)
  have htri : |dc + M.γ * di| ≤ |dc| + M.γ * |di| := by
    simpa [abs_mul, abs_of_nonneg M.γ_nonneg] using abs_add_le dc (M.γ * di)
  rw [show (α₁ * policyCost M π s + α₂ + M.γ * ∫ s', (v : S → ℝ) s' ∂(policyNextKernel M π s)) -
    (policyCost Mhat πhat s + M.γ * ∫ s', (v : S → ℝ) s' ∂(policyNextKernel Mhat πhat s)) =
    dc + M.γ * di by dsimp only [dc, di]; ring]
  have h1 : ENNReal.ofReal (|dc| / w s) ≤ modelCostDistPair M Mhat α₁ α₂ w π πhat :=
    (modelCostDistPair_def M Mhat α₁ α₂ w π πhat).symm ▸ le_iSup (fun s' ↦
      ENNReal.ofReal (|α₁ * policyCost M π s' + α₂ - policyCost Mhat πhat s'| / w s')) s
  have h2 : ENNReal.ofReal (M.γ * (|di| / w s)) ≤
      ENNReal.ofReal M.γ * C * ⨆ s' : S, D s' / ENNReal.ofReal (w s') := by
    rw [ENNReal.ofReal_mul M.γ_nonneg, ENNReal.ofReal_div_of_pos hws, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((ENNReal.div_le_div_right (hk s) _).trans ?_) zero_le
    rw [mul_div_assoc]; gcongr; exact le_iSup (fun s' ↦ D s' / ENNReal.ofReal (w s')) s
  exact (ENNReal.ofReal_le_ofReal ((div_le_div_of_nonneg_right htri hws.le).trans_eq
    (by ring))).trans <| (ENNReal.ofReal_add (div_nonneg (abs_nonneg _) hws.le)
      (mul_nonneg M.γ_nonneg (div_nonneg (abs_nonneg _) hws.le))).le.trans (add_le_add h1 h2)

private lemma bellmanMaxMismatchAlpha_le_of_kernel_bound (M Mhat : MDP S A) (hγ : Mhat.γ = M.γ)
    (α₁ α₂ : ℝ) (hα₁ : 0 < α₁) {w : S → ℝ} (hw : ∀ s, 1 ≤ w s) {κ κhat : ℝ}
    (h1 : ∀ a : A, IsPolicyStable M κ w (openLoopPolicy a))
    (h2 : ∀ a : A, IsPolicyStable Mhat κhat w (openLoopPolicy a))
    (v : measurableWeightedSubmodule S w) (C : ℝ≥0∞) (D : S → A → ℝ≥0∞)
    (hk : ∀ s a, ENNReal.ofReal |∫ s', (v : S → ℝ) s' ∂(M.kernel (s, a)) -
        ∫ s', (v : S → ℝ) s' ∂(Mhat.kernel (s, a))| ≤ C * D s a) :
    bellmanMaxMismatchAlpha M Mhat α₁ α₂ hα₁ w (v : WeightedSupFun S w) ≤
      modelCostDistMax M Mhat α₁ α₂ w +
        ENNReal.ofReal M.γ * C * ⨆ (s : S) (a : A), D s a / ENNReal.ofReal (w s) := by
  have h1_α : ∀ a : A, IsPolicyStable (affineMDP M α₁ α₂ hα₁) κ w (openLoopPolicy a) :=
    fun a ↦ (isPolicyStable_affineMDP_iff hw α₁ α₂ hα₁ (openLoopPolicy a)).mpr (h1 a)
  rw [bellmanMaxMismatchAlpha_def,
    bellmanMaxMismatch_eq_iSup_openLoop hw h1_α h2 (mem_measurableWeightedSubmodule_iff.mp v.2)]
  refine iSup_le fun a ↦ ?_
  have hpair := ofReal_bellmanMismatchPairAlpha_le_of_kernel_bound M Mhat hγ α₁ α₂ hα₁ hw
    (h1 a) (h2 a) v C (fun s ↦ D s a) fun s ↦ by
      simpa only [policyNextKernel_openLoopPolicy] using hk s a
  rw [bellmanMismatchPairAlpha_def, ← bellmanMismatchPolicy_eq_pair] at hpair
  refine hpair.trans (add_le_add ?_ (by
    gcongr; exact le_iSup (fun b ↦ D _ b / ENNReal.ofReal _) a))
  rw [modelCostDistPair_def, modelCostDistMax_def]
  exact iSup_le fun s ↦ by
    simp only [policyCost_openLoopPolicy]
    exact le_iSup₂ (f := fun s a ↦
      ENNReal.ofReal (|α₁ * M.cost (s, a) + α₂ - Mhat.cost (s, a)| / w s)) s a

private lemma ipm_bound_smul_of_pos_pt {w : S → ℝ} {F : Set (measurableWeightedSubmodule S w)}
    {α : ℝ} (hα : 0 < α) {v : measurableWeightedSubmodule S w} {ν₁ ν₂ : Measure S}
    (hpt : ENNReal.ofReal |∫ s, (v : S → ℝ) s ∂ν₁ - ∫ s, (v : S → ℝ) s ∂ν₂| ≤
      minkowskiRel F v * ipmDist F ν₁ ν₂) :
    ENNReal.ofReal |∫ s, ((α • v : measurableWeightedSubmodule S w) : S → ℝ) s ∂ν₁ -
        ∫ s, ((α • v : measurableWeightedSubmodule S w) : S → ℝ) s ∂ν₂| ≤
      minkowskiRel F (α • v) * ipmDist F ν₁ ν₂ := by
  have hsmul (ν : Measure S) : ∫ s, ((α • v : measurableWeightedSubmodule S w) : S → ℝ) s ∂ν =
      α * ∫ s, (v : S → ℝ) s ∂ν := by rw [coe_smul_measurableSub]; exact integral_const_mul α _
  rw [hsmul _, hsmul _, ← mul_sub, abs_mul, abs_of_pos hα, ENNReal.ofReal_mul hα.le,
    minkowskiRel_smul_of_pos F hα v, mul_assoc]
  gcongr

private lemma ofReal_bellmanMismatchPairAlpha_le_ipm_aux (M Mhat : MDP S A) (hγ : Mhat.γ = M.γ)
    (α₁ α₂ : ℝ) (hα₁ : 0 < α₁) {w : S → ℝ} (hw : ∀ s, 1 ≤ w s) {κ κhat : ℝ}
    {π πhat : Kernel S A} [IsMarkovKernel π] [IsMarkovKernel πhat] (hπ : IsPolicyStable M κ w π)
    (hπhat : IsPolicyStable Mhat κhat w πhat) (F : Set (measurableWeightedSubmodule S w))
    (v : measurableWeightedSubmodule S w)
    (hk : ∀ s, ENNReal.ofReal |∫ s', (v : S → ℝ) s' ∂(policyNextKernel M π s) -
        ∫ s', (v : S → ℝ) s' ∂(policyNextKernel Mhat πhat s)| ≤
      minkowskiRel F v * ipmDist F (policyNextKernel M π s) (policyNextKernel Mhat πhat s)) :
    ENNReal.ofReal (bellmanMismatchPairAlpha M Mhat α₁ α₂ hα₁ hw hπ hπhat (v : WeightedSupFun S w)
        (mem_measurableWeightedSubmodule_iff.mp v.2)) ≤ modelCostDistPair M Mhat α₁ α₂ w π πhat +
      ENNReal.ofReal M.γ * minkowskiRel F v * modelKernelDistPair M Mhat w F π πhat := by
  rw [modelKernelDistPair_def]
  exact ofReal_bellmanMismatchPairAlpha_le_of_kernel_bound M Mhat hγ α₁ α₂ hα₁ hw hπ hπhat v _ _ hk

private lemma bellmanMaxMismatchAlpha_le_ipm_aux (M Mhat : MDP S A) (α₁ α₂ : ℝ) (hα₁ : 0 < α₁)
    {w : S → ℝ} (hw : ∀ s, 1 ≤ w s) {κ : ℝ} (hDP : AssmDPSolvable M Mhat w)
    (hopen : AssmOpenloop M Mhat κ w hDP) (F : Set (measurableWeightedSubmodule S w))
    (v : measurableWeightedSubmodule S w)
    (hk : ∀ s a, ENNReal.ofReal |∫ s', (v : S → ℝ) s' ∂(M.kernel (s, a)) -
        ∫ s', (v : S → ℝ) s' ∂(Mhat.kernel (s, a))| ≤
      minkowskiRel F v * ipmDist F (M.kernel (s, a)) (Mhat.kernel (s, a))) :
    bellmanMaxMismatchAlpha M Mhat α₁ α₂ hα₁ w (v : WeightedSupFun S w) ≤ modelCostDistMax M Mhat
      α₁ α₂ w + ENNReal.ofReal M.γ * minkowskiRel F v * modelKernelDistMax M Mhat w F := by
  rw [modelKernelDistMax_def]
  exact bellmanMaxMismatchAlpha_le_of_kernel_bound M Mhat hDP.γ_eq α₁ α₂ hα₁ hw
    hopen.openLoop_orig hopen.openLoop_hat v _ _ hk

end MismatchCore

section MismatchBounds

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]

/-- `Lemma \ref{lem:mismatch_bounds}`, part 1 (`main.tex:1099-1102`) in `ℝ≥0∞`. -/
theorem ofReal_bellmanMismatchPairAlpha_le_ipm (M Mhat : MDP S A) (hγ : Mhat.γ = M.γ) (α₁ α₂ : ℝ)
    (hα₁ : 0 < α₁) {w : S → ℝ} (hw : ∀ s, 1 ≤ w s) {κ κhat : ℝ} {π πhat : Kernel S A}
    [IsMarkovKernel π] [IsMarkovKernel πhat] (hπ : IsPolicyStable M κ w π)
    (hπhat : IsPolicyStable Mhat κhat w πhat) (F : Set (measurableWeightedSubmodule S w))
    (v : measurableWeightedSubmodule S w)
    (h_zero : minkowskiRel F v = 0 → ∀ {ν₁ ν₂ : Measure S}, ν₁ ∈ probWeightedSet S w →
      ν₂ ∈ probWeightedSet S w → ∫ s, (v : S → ℝ) s ∂ν₁ = ∫ s, (v : S → ℝ) s ∂ν₂)
    (h_top : minkowskiRel F v = ⊤ → ∀ {ν₁ ν₂ : Measure S}, ν₁ ∈ probWeightedSet S w →
      ν₂ ∈ probWeightedSet S w → ipmDist F ν₁ ν₂ = 0 →
      ∫ s, (v : S → ℝ) s ∂ν₁ = ∫ s, (v : S → ℝ) s ∂ν₂) :
    ENNReal.ofReal (bellmanMismatchPairAlpha M Mhat α₁ α₂ hα₁ hw hπ hπhat (v : WeightedSupFun S w)
        (mem_measurableWeightedSubmodule_iff.mp v.2)) ≤ modelCostDistPair M Mhat α₁ α₂ w π πhat +
      ENNReal.ofReal M.γ * minkowskiRel F v * modelKernelDistPair M Mhat w F π πhat :=
  ofReal_bellmanMismatchPairAlpha_le_ipm_aux M Mhat hγ α₁ α₂ hα₁ hw hπ hπhat F v fun s ↦
    ipm_bound_of_const_vanish h_zero h_top (hπ.policyNextKernel_mem_probWeightedSet s)
      (hπhat.policyNextKernel_mem_probWeightedSet s)

/-- `Lemma \ref{lem:mismatch_bounds}`, part 1 when `minkowskiRel F v ≠ ⊤`. -/
theorem ofReal_bellmanMismatchPairAlpha_le_ipm_of_minkowski_ne_top (M Mhat : MDP S A)
    (hγ : Mhat.γ = M.γ) (α₁ α₂ : ℝ) (hα₁ : 0 < α₁) {w : S → ℝ} (hw : ∀ s, 1 ≤ w s) {κ κhat : ℝ}
    {π πhat : Kernel S A} [IsMarkovKernel π] [IsMarkovKernel πhat] (hπ : IsPolicyStable M κ w π)
    (hπhat : IsPolicyStable Mhat κhat w πhat) (F : Set (measurableWeightedSubmodule S w))
    (v : measurableWeightedSubmodule S w) (h_ne_top : minkowskiRel F v ≠ ⊤)
    (h_zero : minkowskiRel F v = 0 → ∀ {ν₁ ν₂ : Measure S}, ν₁ ∈ probWeightedSet S w →
      ν₂ ∈ probWeightedSet S w → ∫ s, (v : S → ℝ) s ∂ν₁ = ∫ s, (v : S → ℝ) s ∂ν₂) :
    ENNReal.ofReal (bellmanMismatchPairAlpha M Mhat α₁ α₂ hα₁ hw hπ hπhat (v : WeightedSupFun S w)
        (mem_measurableWeightedSubmodule_iff.mp v.2)) ≤ modelCostDistPair M Mhat α₁ α₂ w π πhat +
      ENNReal.ofReal M.γ * minkowskiRel F v * modelKernelDistPair M Mhat w F π πhat :=
  ofReal_bellmanMismatchPairAlpha_le_ipm M Mhat hγ α₁ α₂ hα₁ hw hπ hπhat F v h_zero
    fun htop _ _ _ ↦ absurd htop h_ne_top

/-- `Lemma \ref{lem:mismatch_bounds}`, part 1 (`main.tex:1099-1102`) in finite `ℝ` form. -/
theorem bellmanMismatchPairAlpha_le_ipm (M Mhat : MDP S A) (hγ : Mhat.γ = M.γ) (α₁ α₂ : ℝ)
    (hα₁ : 0 < α₁) {w : S → ℝ} (hw : ∀ s, 1 ≤ w s) {κ κhat : ℝ} {π πhat : Kernel S A}
    [IsMarkovKernel π] [IsMarkovKernel πhat] (hπ : IsPolicyStable M κ w π)
    (hπhat : IsPolicyStable Mhat κhat w πhat) (F : Set (measurableWeightedSubmodule S w))
    (v : measurableWeightedSubmodule S w)
    (hcost : modelCostDistPair M Mhat α₁ α₂ w π πhat ≠ ⊤) (hmink : minkowskiRel F v ≠ ⊤)
    (hker : modelKernelDistPair M Mhat w F π πhat ≠ ⊤) :
    bellmanMismatchPairAlpha M Mhat α₁ α₂ hα₁ hw hπ hπhat (v : WeightedSupFun S w)
        (mem_measurableWeightedSubmodule_iff.mp v.2) ≤
      (modelCostDistPair M Mhat α₁ α₂ w π πhat).toReal +
        M.γ * (minkowskiRel F v).toReal * (modelKernelDistPair M Mhat w F π πhat).toReal := by
  have h := toReal_le_of_ofReal_le_add_mul3
    (ofReal_bellmanMismatchPairAlpha_le_ipm_aux M Mhat hγ α₁ α₂ hα₁ hw hπ hπhat F v
      (ipm_bound_of_pair_ne_top hw v hmink hker))
    hcost ENNReal.ofReal_ne_top hmink hker
  rwa [ENNReal.toReal_ofReal M.γ_nonneg] at h

private lemma bellmanOptMismatchERealAlpha_hatOptVal_eq_ofReal_pair {M Mhat : MDP S A} (α₁ α₂ : ℝ)
    (hα₁ : 0 < α₁) {w : S → ℝ} (hw : ∀ s, 1 ≤ w s) {κ κhat : ℝ} (hDP : AssmDPSolvable M Mhat w)
    {μstar πhatstar : Kernel S A} [IsMarkovKernel μstar] [IsMarkovKernel πhatstar]
    (hμ_gr : μstar ∈ greedySet (affineMDP M α₁ α₂ hα₁) hDP.hatOptVal)
    (hμ_st : IsPolicyStable M κ w μstar) (hπhat_gr : πhatstar ∈ greedySet Mhat hDP.hatOptVal)
    (hπhat_st : IsPolicyStable Mhat κhat w πhatstar) :
    bellmanOptMismatchERealAlpha M Mhat α₁ α₂ hα₁ w hDP.hatOptVal =
      ENNReal.ofReal (bellmanMismatchPairAlpha M Mhat α₁ α₂ hα₁ hw hμ_st hπhat_st
        hDP.hatOptVal (mem_valueSet_iff.mp hDP.hatOptVal_mem).1) := by
  have hμ_α := (isPolicyStable_affineMDP_iff hw α₁ α₂ hα₁ μstar).mpr hμ_st
  rw [bellmanOptMismatchERealAlpha_def, bellmanOptMismatchEReal_eq_ofReal_pair_of_greedy
    (affineMDP M α₁ α₂ hα₁) Mhat hw hμ_α hπhat_st (mem_valueSet_iff.mp hDP.hatOptVal_mem).1
    hμ_gr hπhat_gr, ← bellmanMismatchPairAlpha_def]

/-- `Lemma \ref{lem:mismatch_bounds}`, part 2 (`main.tex:1104-1109`) in `ℝ≥0∞`. -/
theorem bellmanOptMismatchERealAlpha_hatOptVal_le_ipm (M Mhat : MDP S A) (α₁ α₂ : ℝ)
    (hα₁ : 0 < α₁) {w : S → ℝ} (hw : ∀ s, 1 ≤ w s) {κ κhat : ℝ} (hDP : AssmDPSolvable M Mhat w)
    {μstar πhatstar : Kernel S A} [IsMarkovKernel μstar] [IsMarkovKernel πhatstar]
    (hμ_gr : μstar ∈ greedySet (affineMDP M α₁ α₂ hα₁) hDP.hatOptVal)
    (hμ_st : IsPolicyStable M κ w μstar) (hπhat_gr : πhatstar ∈ greedySet Mhat hDP.hatOptVal)
    (hπhat_st : IsPolicyStable Mhat κhat w πhatstar) (F : Set (measurableWeightedSubmodule S w))
    (h_zero : minkowskiRel F hDP.hatOptValSub = 0 → ∀ {ν₁ ν₂ : Measure S},
      ν₁ ∈ probWeightedSet S w → ν₂ ∈ probWeightedSet S w →
      ∫ s, (hDP.hatOptVal : S → ℝ) s ∂ν₁ = ∫ s, (hDP.hatOptVal : S → ℝ) s ∂ν₂)
    (h_top : minkowskiRel F hDP.hatOptValSub = ⊤ → ∀ {ν₁ ν₂ : Measure S},
      ν₁ ∈ probWeightedSet S w → ν₂ ∈ probWeightedSet S w → ipmDist F ν₁ ν₂ = 0 →
      ∫ s, (hDP.hatOptVal : S → ℝ) s ∂ν₁ = ∫ s, (hDP.hatOptVal : S → ℝ) s ∂ν₂) :
    bellmanOptMismatchERealAlpha M Mhat α₁ α₂ hα₁ w hDP.hatOptVal ≤
      modelCostDistPair M Mhat α₁ α₂ w μstar πhatstar +
        ENNReal.ofReal M.γ * minkowskiRel F hDP.hatOptValSub *
          modelKernelDistPair M Mhat w F μstar πhatstar := by
  rw [bellmanOptMismatchERealAlpha_hatOptVal_eq_ofReal_pair α₁ α₂ hα₁ hw hDP hμ_gr hμ_st hπhat_gr
    hπhat_st]
  exact ofReal_bellmanMismatchPairAlpha_le_ipm M Mhat hDP.γ_eq α₁ α₂ hα₁ hw hμ_st hπhat_st F
    hDP.hatOptValSub h_zero h_top

/-- `Lemma \ref{lem:mismatch_bounds}`, part 2 (`main.tex:1104-1109`) in finite `ℝ` form. -/
theorem toReal_bellmanOptMismatchERealAlpha_hatOptVal_le_ipm (M Mhat : MDP S A) (α₁ α₂ : ℝ)
    (hα₁ : 0 < α₁) {w : S → ℝ} (hw : ∀ s, 1 ≤ w s) {κ κhat : ℝ} (hDP : AssmDPSolvable M Mhat w)
    {μstar πhatstar : Kernel S A} [IsMarkovKernel μstar] [IsMarkovKernel πhatstar]
    (hμ_gr : μstar ∈ greedySet (affineMDP M α₁ α₂ hα₁) hDP.hatOptVal)
    (hμ_st : IsPolicyStable M κ w μstar) (hπhat_gr : πhatstar ∈ greedySet Mhat hDP.hatOptVal)
    (hπhat_st : IsPolicyStable Mhat κhat w πhatstar) (F : Set (measurableWeightedSubmodule S w))
    (hcost : modelCostDistPair M Mhat α₁ α₂ w μstar πhatstar ≠ ⊤)
    (hmink : minkowskiRel F hDP.hatOptValSub ≠ ⊤)
    (hker : modelKernelDistPair M Mhat w F μstar πhatstar ≠ ⊤) :
    (bellmanOptMismatchERealAlpha M Mhat α₁ α₂ hα₁ w hDP.hatOptVal).toReal ≤
      (modelCostDistPair M Mhat α₁ α₂ w μstar πhatstar).toReal +
        M.γ * (minkowskiRel F hDP.hatOptValSub).toReal *
          (modelKernelDistPair M Mhat w F μstar πhatstar).toReal := by
  have h1 := ofReal_bellmanMismatchPairAlpha_le_ipm_aux M Mhat hDP.γ_eq α₁ α₂ hα₁ hw hμ_st
    hπhat_st F hDP.hatOptValSub (ipm_bound_of_pair_ne_top hw hDP.hatOptValSub hmink hker)
  have h := toReal_le_of_ofReal_le_add_mul3 (ofReal_toReal_le_of_eq_ofReal
    (bellmanOptMismatchERealAlpha_hatOptVal_eq_ofReal_pair α₁ α₂ hα₁ hw hDP hμ_gr hμ_st hπhat_gr
      hπhat_st) (by rwa [bellmanOptMismatchERealAlpha_hatOptVal_eq_ofReal_pair α₁ α₂ hα₁ hw hDP
        hμ_gr hμ_st hπhat_gr hπhat_st])) hcost ENNReal.ofReal_ne_top hmink hker
  rwa [ENNReal.toReal_ofReal M.γ_nonneg] at h

private lemma greedySet_smul_add_const_aux {M' M Mhat : MDP S A} {w : S → ℝ} (α₁ α₂ : ℝ)
    (hα₁ : 0 < α₁) (hDP : AssmDPSolvable M Mhat w) {π : Kernel S A}
    (hgr : π ∈ greedySet M' (fun s ↦ (α₁ • hDP.origOptVal : WeightedSupFun S w) s +
      α₂ / (1 - M.γ))) : π ∈ greedySet M' (α₁ • hDP.origOptVal : WeightedSupFun S w) := by
  have hm : Measurable (α₁ • hDP.origOptVal : WeightedSupFun S w) :=
    (mem_valueSet_iff.mp hDP.origOptVal_mem).1.const_smul α₁
  have hlb : ∀ s', α₁ * M.cMinDiv ≤ (α₁ • hDP.origOptVal : WeightedSupFun S w) s' :=
    fun s' ↦ mul_le_mul_of_nonneg_left ((mem_valueSet_iff.mp hDP.origOptVal_mem).2 s') hα₁.le
  rwa [greedySet_add_const M' hm hlb] at hgr

private lemma bellmanOptMismatchERealAlpha_origOptVal_eq_ofReal_pair {M Mhat : MDP S A}
    (α₁ α₂ : ℝ) (hα₁ : 0 < α₁) {w : S → ℝ} (hw : ∀ s, 1 ≤ w s) {κ κhat : ℝ}
    (hDP : AssmDPSolvable M Mhat w) {πstar μhatstar : Kernel S A} [IsMarkovKernel πstar]
    [IsMarkovKernel μhatstar] (hπ_gr : πstar ∈ greedySet M hDP.origOptVal)
    (hπ_st : IsPolicyStable M κ w πstar)
    (hμhat_gr : μhatstar ∈ greedySet Mhat (fun s ↦ α₁ * hDP.origOptVal s + α₂ / (1 - M.γ)))
    (hμhat_st : IsPolicyStable Mhat κhat w μhatstar) :
    bellmanOptMismatchERealAlpha M Mhat α₁ α₂ hα₁ w (α₁ • hDP.origOptVal) =
      ENNReal.ofReal (bellmanMismatchPairAlpha M Mhat α₁ α₂ hα₁ hw hπ_st hμhat_st
        (α₁ • hDP.origOptVal) ((mem_valueSet_iff.mp hDP.origOptVal_mem).1.const_smul α₁)) := by
  have hπ_α := (isPolicyStable_affineMDP_iff hw α₁ α₂ hα₁ πstar).mpr hπ_st
  have hm_smul : Measurable (α₁ • hDP.origOptVal : WeightedSupFun S w) :=
    (mem_valueSet_iff.mp hDP.origOptVal_mem).1.const_smul α₁
  have hgr_α : πstar ∈ greedySet (affineMDP M α₁ α₂ hα₁)
      (fun s' ↦ (α₁ • hDP.origOptVal : WeightedSupFun S w) s' + α₂ / (1 - M.γ)) := by
    rw [← show (⇑(assmDPSolvable_affineMDP hw α₁ α₂ hα₁ hDP).origOptVal : S → ℝ) = fun s' ↦
        (α₁ • hDP.origOptVal : WeightedSupFun S w) s' + α₂ / (1 - M.γ) from funext fun _ ↦ by
      rw [AssmDPSolvable.origOptVal_def, optValueFun_affineMDP hw α₁ α₂ hα₁ hDP.origDP,
        hDP.origOptVal_def, WeightedSupFun.coe_add, WeightedSupFun.coe_smul,
        constWeightedSupFun_apply], greedySet_affineMDP_origOptVal hw α₁ α₂ hα₁ hDP]
    exact hπ_gr
  have hgr_hat : μhatstar ∈ greedySet Mhat (fun s ↦
      (α₁ • hDP.origOptVal : WeightedSupFun S w) s + α₂ / (1 - M.γ)) := by
    simpa only [WeightedSupFun.coe_smul] using hμhat_gr
  rw [bellmanOptMismatchERealAlpha_def, ← coe_smul_weightedSupFun α₁ hDP.origOptVal,
    bellmanOptMismatchEReal_eq_ofReal_pair_of_greedy (affineMDP M α₁ α₂ hα₁) Mhat hw hπ_α
      hμhat_st hm_smul (greedySet_smul_add_const_aux α₁ α₂ hα₁ hDP hgr_α)
      (greedySet_smul_add_const_aux α₁ α₂ hα₁ hDP hgr_hat), ← bellmanMismatchPairAlpha_def]

private lemma ofReal_bellmanMismatchPairAlpha_origSmul_le_ipm (M Mhat : MDP S A) (α₁ α₂ : ℝ)
    (hα₁ : 0 < α₁) {w : S → ℝ} (hw : ∀ s, 1 ≤ w s) {κ κhat : ℝ} (hDP : AssmDPSolvable M Mhat w)
    {π πhat : Kernel S A} [IsMarkovKernel π] [IsMarkovKernel πhat] (hπ : IsPolicyStable M κ w π)
    (hπhat : IsPolicyStable Mhat κhat w πhat) (F : Set (measurableWeightedSubmodule S w))
    (hk : ∀ s, ENNReal.ofReal |∫ s', (hDP.origOptVal : S → ℝ) s' ∂(policyNextKernel M π s) -
        ∫ s', (hDP.origOptVal : S → ℝ) s' ∂(policyNextKernel Mhat πhat s)| ≤
      minkowskiRel F hDP.origOptValSub *
        ipmDist F (policyNextKernel M π s) (policyNextKernel Mhat πhat s)) :
    ENNReal.ofReal (bellmanMismatchPairAlpha M Mhat α₁ α₂ hα₁ hw hπ hπhat
        (α₁ • hDP.origOptVal) ((mem_valueSet_iff.mp hDP.origOptVal_mem).1.const_smul α₁)) ≤
      modelCostDistPair M Mhat α₁ α₂ w π πhat +
        ENNReal.ofReal α₁ * ENNReal.ofReal M.γ * minkowskiRel F hDP.origOptValSub *
          modelKernelDistPair M Mhat w F π πhat := by
  have h1 := ofReal_bellmanMismatchPairAlpha_le_ipm_aux M Mhat hDP.γ_eq α₁ α₂ hα₁ hw hπ hπhat F
    (α₁ • hDP.origOptValSub) fun s ↦ ipm_bound_smul_of_pos_pt hα₁ (hk s)
  rw [minkowskiRel_smul_of_pos F hα₁ hDP.origOptValSub] at h1
  refine h1.trans_eq ?_; congr 1; simp only [mul_assoc]
  rw [mul_left_comm (ENNReal.ofReal M.γ) (ENNReal.ofReal α₁)]

/-- `Lemma \ref{lem:mismatch_bounds}`, part 3 (`main.tex:1110-1115`) in `ℝ≥0∞`. -/
theorem bellmanOptMismatchERealAlpha_origOptVal_le_ipm (M Mhat : MDP S A) (α₁ α₂ : ℝ)
    (hα₁ : 0 < α₁) {w : S → ℝ} (hw : ∀ s, 1 ≤ w s) {κ κhat : ℝ} (hDP : AssmDPSolvable M Mhat w)
    {πstar μhatstar : Kernel S A} [IsMarkovKernel πstar] [IsMarkovKernel μhatstar]
    (hπ_gr : πstar ∈ greedySet M hDP.origOptVal) (hπ_st : IsPolicyStable M κ w πstar)
    (hμhat_gr : μhatstar ∈ greedySet Mhat (fun s ↦ α₁ * hDP.origOptVal s + α₂ / (1 - M.γ)))
    (hμhat_st : IsPolicyStable Mhat κhat w μhatstar) (F : Set (measurableWeightedSubmodule S w))
    (h_zero : minkowskiRel F hDP.origOptValSub = 0 → ∀ {ν₁ ν₂ : Measure S},
      ν₁ ∈ probWeightedSet S w → ν₂ ∈ probWeightedSet S w →
      ∫ s, (hDP.origOptVal : S → ℝ) s ∂ν₁ = ∫ s, (hDP.origOptVal : S → ℝ) s ∂ν₂)
    (h_top : minkowskiRel F hDP.origOptValSub = ⊤ → ∀ {ν₁ ν₂ : Measure S},
      ν₁ ∈ probWeightedSet S w → ν₂ ∈ probWeightedSet S w → ipmDist F ν₁ ν₂ = 0 →
      ∫ s, (hDP.origOptVal : S → ℝ) s ∂ν₁ = ∫ s, (hDP.origOptVal : S → ℝ) s ∂ν₂) :
    bellmanOptMismatchERealAlpha M Mhat α₁ α₂ hα₁ w (α₁ • hDP.origOptVal) ≤
      modelCostDistPair M Mhat α₁ α₂ w πstar μhatstar +
        ENNReal.ofReal α₁ * ENNReal.ofReal M.γ * minkowskiRel F hDP.origOptValSub *
          modelKernelDistPair M Mhat w F πstar μhatstar := by
  rw [bellmanOptMismatchERealAlpha_origOptVal_eq_ofReal_pair α₁ α₂ hα₁ hw hDP hπ_gr hπ_st
    hμhat_gr hμhat_st]
  exact ofReal_bellmanMismatchPairAlpha_origSmul_le_ipm M Mhat α₁ α₂ hα₁ hw hDP hπ_st hμhat_st F
    fun s ↦ ipm_bound_of_const_vanish h_zero h_top (hπ_st.policyNextKernel_mem_probWeightedSet s)
      (hμhat_st.policyNextKernel_mem_probWeightedSet s)

/-- `Lemma \ref{lem:mismatch_bounds}`, part 3 (`main.tex:1110-1115`) in finite `ℝ` form. -/
theorem toReal_bellmanOptMismatchERealAlpha_origOptVal_le_ipm (M Mhat : MDP S A) (α₁ α₂ : ℝ)
    (hα₁ : 0 < α₁) {w : S → ℝ} (hw : ∀ s, 1 ≤ w s) {κ κhat : ℝ} (hDP : AssmDPSolvable M Mhat w)
    {πstar μhatstar : Kernel S A} [IsMarkovKernel πstar] [IsMarkovKernel μhatstar]
    (hπ_gr : πstar ∈ greedySet M hDP.origOptVal) (hπ_st : IsPolicyStable M κ w πstar)
    (hμhat_gr : μhatstar ∈ greedySet Mhat (fun s ↦ α₁ * hDP.origOptVal s + α₂ / (1 - M.γ)))
    (hμhat_st : IsPolicyStable Mhat κhat w μhatstar) (F : Set (measurableWeightedSubmodule S w))
    (hcost : modelCostDistPair M Mhat α₁ α₂ w πstar μhatstar ≠ ⊤)
    (hmink : minkowskiRel F hDP.origOptValSub ≠ ⊤)
    (hker : modelKernelDistPair M Mhat w F πstar μhatstar ≠ ⊤) :
    (bellmanOptMismatchERealAlpha M Mhat α₁ α₂ hα₁ w (α₁ • hDP.origOptVal)).toReal ≤
      (modelCostDistPair M Mhat α₁ α₂ w πstar μhatstar).toReal +
        α₁ * M.γ * (minkowskiRel F hDP.origOptValSub).toReal *
          (modelKernelDistPair M Mhat w F πstar μhatstar).toReal := by
  have h1 := ofReal_bellmanMismatchPairAlpha_origSmul_le_ipm M Mhat α₁ α₂ hα₁ hw hDP hπ_st
    hμhat_st F (ipm_bound_of_pair_ne_top hw hDP.origOptValSub hmink hker)
  have h := toReal_le_of_ofReal_le_add_mul3 (ofReal_toReal_le_of_eq_ofReal
    (bellmanOptMismatchERealAlpha_origOptVal_eq_ofReal_pair α₁ α₂ hα₁ hw hDP hπ_gr hπ_st hμhat_gr
      hμhat_st) (by rwa [bellmanOptMismatchERealAlpha_origOptVal_eq_ofReal_pair α₁ α₂ hα₁ hw hDP
        hπ_gr hπ_st hμhat_gr hμhat_st]))
    hcost (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hmink hker
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hα₁.le, ENNReal.toReal_ofReal M.γ_nonneg] at h

/-- `Lemma \ref{lem:mismatch_bounds}`, part 4 (`main.tex:1117-1121`) in `ℝ≥0∞`. -/
theorem bellmanMaxMismatchAlpha_le_ipm (M Mhat : MDP S A) (α₁ α₂ : ℝ) (hα₁ : 0 < α₁) {w : S → ℝ}
    (hw : ∀ s, 1 ≤ w s) {κ : ℝ} (hDP : AssmDPSolvable M Mhat w)
    (hopen : AssmOpenloop M Mhat κ w hDP) (F : Set (measurableWeightedSubmodule S w))
    (v : measurableWeightedSubmodule S w)
    (h_zero : minkowskiRel F v = 0 → ∀ {ν₁ ν₂ : Measure S}, ν₁ ∈ probWeightedSet S w →
      ν₂ ∈ probWeightedSet S w → ∫ s, (v : S → ℝ) s ∂ν₁ = ∫ s, (v : S → ℝ) s ∂ν₂)
    (h_top : minkowskiRel F v = ⊤ → ∀ {ν₁ ν₂ : Measure S}, ν₁ ∈ probWeightedSet S w →
      ν₂ ∈ probWeightedSet S w → ipmDist F ν₁ ν₂ = 0 →
      ∫ s, (v : S → ℝ) s ∂ν₁ = ∫ s, (v : S → ℝ) s ∂ν₂) :
    bellmanMaxMismatchAlpha M Mhat α₁ α₂ hα₁ w (v : WeightedSupFun S w) ≤ modelCostDistMax M Mhat
      α₁ α₂ w + ENNReal.ofReal M.γ * minkowskiRel F v * modelKernelDistMax M Mhat w F :=
  bellmanMaxMismatchAlpha_le_ipm_aux M Mhat α₁ α₂ hα₁ hw hDP hopen F v fun s a ↦
    ipm_bound_of_const_vanish h_zero h_top
      ((hopen.openLoop_orig a).openLoop_kernel_mem_probWeightedSet s)
      ((hopen.openLoop_hat a).openLoop_kernel_mem_probWeightedSet s)

/-- `Lemma \ref{lem:mismatch_bounds}`, part 4 when `minkowskiRel F v ≠ ⊤`. -/
theorem bellmanMaxMismatchAlpha_le_ipm_of_minkowski_ne_top (M Mhat : MDP S A) (α₁ α₂ : ℝ)
    (hα₁ : 0 < α₁) {w : S → ℝ} (hw : ∀ s, 1 ≤ w s) {κ : ℝ} (hDP : AssmDPSolvable M Mhat w)
    (hopen : AssmOpenloop M Mhat κ w hDP) (F : Set (measurableWeightedSubmodule S w))
    (v : measurableWeightedSubmodule S w) (h_ne_top : minkowskiRel F v ≠ ⊤)
    (h_zero : minkowskiRel F v = 0 → ∀ {ν₁ ν₂ : Measure S}, ν₁ ∈ probWeightedSet S w →
      ν₂ ∈ probWeightedSet S w → ∫ s, (v : S → ℝ) s ∂ν₁ = ∫ s, (v : S → ℝ) s ∂ν₂) :
    bellmanMaxMismatchAlpha M Mhat α₁ α₂ hα₁ w (v : WeightedSupFun S w) ≤ modelCostDistMax M Mhat
      α₁ α₂ w + ENNReal.ofReal M.γ * minkowskiRel F v * modelKernelDistMax M Mhat w F :=
  bellmanMaxMismatchAlpha_le_ipm M Mhat α₁ α₂ hα₁ hw hDP hopen F v h_zero
    fun htop _ _ _ ↦ absurd htop h_ne_top

/-- `Lemma \ref{lem:mismatch_bounds}`, part 4 (`main.tex:1117-1121`) in finite `ℝ` form. -/
theorem toReal_bellmanMaxMismatchAlpha_le_ipm (M Mhat : MDP S A) (α₁ α₂ : ℝ) (hα₁ : 0 < α₁)
    {w : S → ℝ} (hw : ∀ s, 1 ≤ w s) {κ : ℝ} (hDP : AssmDPSolvable M Mhat w)
    (hopen : AssmOpenloop M Mhat κ w hDP) (F : Set (measurableWeightedSubmodule S w))
    (v : measurableWeightedSubmodule S w) (hcost : modelCostDistMax M Mhat α₁ α₂ w ≠ ⊤)
    (hmink : minkowskiRel F v ≠ ⊤) (hker : modelKernelDistMax M Mhat w F ≠ ⊤) :
    (bellmanMaxMismatchAlpha M Mhat α₁ α₂ hα₁ w (v : WeightedSupFun S w)).toReal ≤
      (modelCostDistMax M Mhat α₁ α₂ w).toReal +
        M.γ * (minkowskiRel F v).toReal * (modelKernelDistMax M Mhat w F).toReal := by
  have h1 := bellmanMaxMismatchAlpha_le_ipm_aux M Mhat α₁ α₂ hα₁ hw hDP hopen F v
    (ipm_bound_of_max_ne_top hw v hmink hker)
  have hmax : bellmanMaxMismatchAlpha M Mhat α₁ α₂ hα₁ w (v : WeightedSupFun S w) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hcost, ENNReal.mul_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hmink) hker⟩) h1
  have h := toReal_le_of_ofReal_le_add_mul3 ((ENNReal.ofReal_toReal hmax).symm ▸ h1)
    hcost ENNReal.ofReal_ne_top hmink hker
  rwa [ENNReal.toReal_ofReal M.γ_nonneg] at h

end MismatchBounds

/-! ### 2. Weighted IPM Approximation Bounds (`Theorem \ref{thm:weighted_IPM}`) -/

section WeightedIPMTheorem

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]

private lemma mem_pss {M : MDP S A} {κ : ℝ} {w : S → ℝ} {π : Kernel S A} [IsMarkovKernel π]
    (h : IsPolicyStable M κ w π) : π ∈ policyStableSet M κ w :=
  mem_policyStableSet_iff.mpr ⟨inferInstance, h⟩

private lemma thm_weighted_IPM_part1_hat_aux {M Mhat : MDP S A} {w : S → ℝ} (hw : ∀ s, 1 ≤ w s)
    (α₁ α₂ : ℝ) (hα₁ : 0 < α₁) {κ : ℝ} (hDP : AssmDPSolvable M Mhat w)
    {πstar πhatstar : Kernel S A} [IsMarkovKernel πstar] [IsMarkovKernel πhatstar]
    (hπstar_gr : πstar ∈ greedySet M hDP.origOptVal) (hπstar_st : IsPolicyStable M κ w πstar)
    (hπhat_gr : πhatstar ∈ greedySet Mhat hDP.hatOptVal)
    (hπhat_stM : IsPolicyStable M κ w πhatstar) (hπhat_stH : IsPolicyStable Mhat κ w πhatstar)
    (F : Set (measurableWeightedSubmodule S w))
    (hk1 : ∀ s, ENNReal.ofReal |∫ s', (hDP.hatOptVal : S → ℝ) s' ∂(policyNextKernel M πhatstar s) -
        ∫ s', (hDP.hatOptVal : S → ℝ) s' ∂(policyNextKernel Mhat πhatstar s)| ≤
      minkowskiRel F hDP.hatOptValSub *
        ipmDist F (policyNextKernel M πhatstar s) (policyNextKernel Mhat πhatstar s))
    (hk2 : ∀ s, ENNReal.ofReal |∫ s', (hDP.hatOptVal : S → ℝ) s' ∂(policyNextKernel M πstar s) -
        ∫ s', (hDP.hatOptVal : S → ℝ) s' ∂(policyNextKernel Mhat πhatstar s)| ≤
      minkowskiRel F hDP.hatOptValSub *
        ipmDist F (policyNextKernel M πstar s) (policyNextKernel Mhat πhatstar s)) :
    ENNReal.ofReal ‖policyValueFun M hw hπhat_stM - hDP.origOptVal‖ ≤
      ENNReal.ofReal (1 / (α₁ * (1 - M.γ * κ))) * (modelCostDistPair M Mhat α₁ α₂ w πhatstar
        πhatstar + modelCostDistPair M Mhat α₁ α₂ w πstar πhatstar + ENNReal.ofReal M.γ *
          minkowskiRel F hDP.hatOptValSub * (modelKernelDistPair M Mhat w F πhatstar πhatstar +
            modelKernelDistPair M Mhat w F πstar πhatstar)) :=
  weighted_ipm_hat_ofReal_combine (div_nonneg zero_le_one (mul_pos hα₁
      (sub_pos.mpr hπhat_stM.γ_mul_κ_lt_one)).le)
    (bellmanMismatchPolicyAlpha_nonneg _ _ _ _ _ _ _ _ _ _)
    (bellmanMismatchPairAlpha_nonneg _ _ _ _ _ _ _ _ _ _)
    (thm_alpha_beta_part1_hat hw α₁ α₂ hα₁ hDP hπstar_gr hπstar_st hπhat_gr hπhat_stM hπhat_stH)
    (by rw [bellmanMismatchPolicyAlpha_eq_pair]; exact ofReal_bellmanMismatchPairAlpha_le_ipm_aux M
          Mhat hDP.γ_eq α₁ α₂ hα₁ hw hπhat_stM hπhat_stH F hDP.hatOptValSub hk1)
    (ofReal_bellmanMismatchPairAlpha_le_ipm_aux M Mhat hDP.γ_eq α₁ α₂ hα₁ hw hπstar_st hπhat_stH F
      hDP.hatOptValSub hk2)

/-- `Theorem \ref{thm:weighted_IPM}`, part 1, `\hat V^\star` (`main.tex:1133-1137`) in `ℝ≥0∞`. -/
theorem thm_weighted_IPM_part1_hat {M Mhat : MDP S A} {w : S → ℝ} (hw : ∀ s, 1 ≤ w s) (α₁ α₂ : ℝ)
    (hα₁ : 0 < α₁) {κ : ℝ} (hDP : AssmDPSolvable M Mhat w) {πstar πhatstar : Kernel S A}
    [IsMarkovKernel πstar] [IsMarkovKernel πhatstar]
    (hπstar_gr : πstar ∈ greedySet M hDP.origOptVal) (hπstar_st : IsPolicyStable M κ w πstar)
    (hπhat_gr : πhatstar ∈ greedySet Mhat hDP.hatOptVal)
    (hπhat_stM : IsPolicyStable M κ w πhatstar) (hπhat_stH : IsPolicyStable Mhat κ w πhatstar)
    (F : Set (measurableWeightedSubmodule S w))
    (h_zero : minkowskiRel F hDP.hatOptValSub = 0 → ∀ {ν₁ ν₂ : Measure S},
      ν₁ ∈ probWeightedSet S w → ν₂ ∈ probWeightedSet S w →
      ∫ s, (hDP.hatOptVal : S → ℝ) s ∂ν₁ = ∫ s, (hDP.hatOptVal : S → ℝ) s ∂ν₂)
    (h_top : minkowskiRel F hDP.hatOptValSub = ⊤ → ∀ {ν₁ ν₂ : Measure S},
      ν₁ ∈ probWeightedSet S w → ν₂ ∈ probWeightedSet S w → ipmDist F ν₁ ν₂ = 0 →
      ∫ s, (hDP.hatOptVal : S → ℝ) s ∂ν₁ = ∫ s, (hDP.hatOptVal : S → ℝ) s ∂ν₂) :
    ENNReal.ofReal ‖policyValueFun M hw hπhat_stM - hDP.origOptVal‖ ≤
      ENNReal.ofReal (1 / (α₁ * (1 - M.γ * κ))) * (modelCostDistPair M Mhat α₁ α₂ w πhatstar
        πhatstar + modelCostDistPair M Mhat α₁ α₂ w πstar πhatstar + ENNReal.ofReal M.γ *
          minkowskiRel F hDP.hatOptValSub * (modelKernelDistPair M Mhat w F πhatstar πhatstar +
            modelKernelDistPair M Mhat w F πstar πhatstar)) :=
  thm_weighted_IPM_part1_hat_aux hw α₁ α₂ hα₁ hDP hπstar_gr hπstar_st hπhat_gr hπhat_stM hπhat_stH
    F (fun s ↦ ipm_bound_of_const_vanish h_zero h_top
        (hπhat_stM.policyNextKernel_mem_probWeightedSet s)
        (hπhat_stH.policyNextKernel_mem_probWeightedSet s))
    fun s ↦ ipm_bound_of_const_vanish h_zero h_top
      (hπstar_st.policyNextKernel_mem_probWeightedSet s)
      (hπhat_stH.policyNextKernel_mem_probWeightedSet s)

/-- `Theorem \ref{thm:weighted_IPM}`, part 1 (`\hat V^\star` form) in finite `ℝ`. -/
theorem thm_weighted_IPM_part1_hat_of_ne_top {M Mhat : MDP S A} {w : S → ℝ} (hw : ∀ s, 1 ≤ w s)
    (α₁ α₂ : ℝ) (hα₁ : 0 < α₁) {κ : ℝ} (hDP : AssmDPSolvable M Mhat w)
    {πstar πhatstar : Kernel S A} [IsMarkovKernel πstar] [IsMarkovKernel πhatstar]
    (hπstar_gr : πstar ∈ greedySet M hDP.origOptVal) (hπstar_st : IsPolicyStable M κ w πstar)
    (hπhat_gr : πhatstar ∈ greedySet Mhat hDP.hatOptVal)
    (hπhat_stM : IsPolicyStable M κ w πhatstar) (hπhat_stH : IsPolicyStable Mhat κ w πhatstar)
    (F : Set (measurableWeightedSubmodule S w))
    (hc1 : modelCostDistPair M Mhat α₁ α₂ w πhatstar πhatstar ≠ ⊤)
    (hc2 : modelCostDistPair M Mhat α₁ α₂ w πstar πhatstar ≠ ⊤)
    (hmink : minkowskiRel F hDP.hatOptValSub ≠ ⊤)
    (hk1 : modelKernelDistPair M Mhat w F πhatstar πhatstar ≠ ⊤)
    (hk2 : modelKernelDistPair M Mhat w F πstar πhatstar ≠ ⊤) :
    ‖policyValueFun M hw hπhat_stM - hDP.origOptVal‖ ≤
      (1 / (α₁ * (1 - M.γ * κ))) * ((modelCostDistPair M Mhat α₁ α₂ w πhatstar πhatstar).toReal +
        (modelCostDistPair M Mhat α₁ α₂ w πstar πhatstar).toReal + M.γ *
          (minkowskiRel F hDP.hatOptValSub).toReal * ((modelKernelDistPair M Mhat w F πhatstar
            πhatstar).toReal + (modelKernelDistPair M Mhat w F πstar πhatstar).toReal)) :=
  toReal_weighted_ipm_hat_sum (div_nonneg zero_le_one (mul_pos hα₁
      (sub_pos.mpr hπhat_stM.γ_mul_κ_lt_one)).le) M.γ_nonneg
    (thm_weighted_IPM_part1_hat_aux hw α₁ α₂ hα₁ hDP hπstar_gr hπstar_st hπhat_gr hπhat_stM
      hπhat_stH F (ipm_bound_of_pair_ne_top hw hDP.hatOptValSub hmink hk1)
      (ipm_bound_of_pair_ne_top hw hDP.hatOptValSub hmink hk2))
    hc1 hc2 hmink hk1 hk2

private lemma thm_weighted_IPM_part1_orig_aux {M Mhat : MDP S A} {w : S → ℝ} (hw : ∀ s, 1 ≤ w s)
    (α₁ α₂ : ℝ) (hα₁ : 0 < α₁) {κ : ℝ} (hDP : AssmDPSolvable M Mhat w)
    {πstar πhatstar : Kernel S A} [IsMarkovKernel πstar] [IsMarkovKernel πhatstar]
    (hπstar_gr : πstar ∈ greedySet M hDP.origOptVal) (hπstar_st : IsPolicyStable M κ w πstar)
    (hπhat_gr : πhatstar ∈ greedySet Mhat hDP.hatOptVal)
    (hπhat_stM : IsPolicyStable M κ w πhatstar) (hπhat_stH : IsPolicyStable Mhat κ w πhatstar)
    (F : Set (measurableWeightedSubmodule S w))
    (hk1 : ∀ s,
      ENNReal.ofReal |∫ s', (hDP.origOptVal : S → ℝ) s' ∂(policyNextKernel M πhatstar s) -
        ∫ s', (hDP.origOptVal : S → ℝ) s' ∂(policyNextKernel Mhat πhatstar s)| ≤
      minkowskiRel F hDP.origOptValSub *
        ipmDist F (policyNextKernel M πhatstar s) (policyNextKernel Mhat πhatstar s))
    (hk2 : ∀ s, ENNReal.ofReal |∫ s', (hDP.origOptVal : S → ℝ) s' ∂(policyNextKernel M πstar s) -
        ∫ s', (hDP.origOptVal : S → ℝ) s' ∂(policyNextKernel Mhat πhatstar s)| ≤
      minkowskiRel F hDP.origOptValSub *
        ipmDist F (policyNextKernel M πstar s) (policyNextKernel Mhat πhatstar s)) :
    ENNReal.ofReal ‖policyValueFun M hw hπhat_stM - hDP.origOptVal‖ ≤
      ENNReal.ofReal (1 / (α₁ * (1 - M.γ * κ))) * (modelCostDistPair M Mhat α₁ α₂ w πhatstar
        πhatstar + ENNReal.ofReal α₁ * ENNReal.ofReal M.γ * minkowskiRel F hDP.origOptValSub *
          modelKernelDistPair M Mhat w F πhatstar πhatstar) +
        ENNReal.ofReal ((1 + M.γ * κ) / (α₁ * (1 - M.γ * κ) ^ 2)) * (modelCostDistPair M Mhat α₁
          α₂ w πstar πhatstar + ENNReal.ofReal α₁ * ENNReal.ofReal M.γ *
            minkowskiRel F hDP.origOptValSub * modelKernelDistPair M Mhat w F πstar πhatstar) :=
  weighted_ipm_orig_ofReal_combine hα₁ M.γ_nonneg hπhat_stM.κ_pos.le hπhat_stM.γ_mul_κ_lt_one
    (bellmanMismatchPolicyAlpha_nonneg _ _ _ _ _ _ _ _ _ _)
    (bellmanMismatchPairAlpha_nonneg _ _ _ _ _ _ _ _ _ _)
    (thm_alpha_beta_part1_orig hw α₁ α₂ hα₁ hDP hπstar_gr hπstar_st hπhat_gr hπhat_stM hπhat_stH)
    (by rw [bellmanMismatchPolicyAlpha_eq_pair]; exact
          ofReal_bellmanMismatchPairAlpha_origSmul_le_ipm M Mhat α₁ α₂ hα₁ hw hDP hπhat_stM
            hπhat_stH F hk1)
    (ofReal_bellmanMismatchPairAlpha_origSmul_le_ipm M Mhat α₁ α₂ hα₁ hw hDP hπstar_st hπhat_stH
      F hk2)

/-- `Theorem \ref{thm:weighted_IPM}`, part 1, `V^\star` (`main.tex:1141-1146`) in `ℝ≥0∞`. -/
theorem thm_weighted_IPM_part1_orig {M Mhat : MDP S A} {w : S → ℝ} (hw : ∀ s, 1 ≤ w s) (α₁ α₂ : ℝ)
    (hα₁ : 0 < α₁) {κ : ℝ} (hDP : AssmDPSolvable M Mhat w) {πstar πhatstar : Kernel S A}
    [IsMarkovKernel πstar] [IsMarkovKernel πhatstar]
    (hπstar_gr : πstar ∈ greedySet M hDP.origOptVal) (hπstar_st : IsPolicyStable M κ w πstar)
    (hπhat_gr : πhatstar ∈ greedySet Mhat hDP.hatOptVal)
    (hπhat_stM : IsPolicyStable M κ w πhatstar) (hπhat_stH : IsPolicyStable Mhat κ w πhatstar)
    (F : Set (measurableWeightedSubmodule S w))
    (h_zero : minkowskiRel F hDP.origOptValSub = 0 → ∀ {ν₁ ν₂ : Measure S},
      ν₁ ∈ probWeightedSet S w → ν₂ ∈ probWeightedSet S w →
      ∫ s, (hDP.origOptVal : S → ℝ) s ∂ν₁ = ∫ s, (hDP.origOptVal : S → ℝ) s ∂ν₂)
    (h_top : minkowskiRel F hDP.origOptValSub = ⊤ → ∀ {ν₁ ν₂ : Measure S},
      ν₁ ∈ probWeightedSet S w → ν₂ ∈ probWeightedSet S w → ipmDist F ν₁ ν₂ = 0 →
      ∫ s, (hDP.origOptVal : S → ℝ) s ∂ν₁ = ∫ s, (hDP.origOptVal : S → ℝ) s ∂ν₂) :
    ENNReal.ofReal ‖policyValueFun M hw hπhat_stM - hDP.origOptVal‖ ≤
      ENNReal.ofReal (1 / (α₁ * (1 - M.γ * κ))) * (modelCostDistPair M Mhat α₁ α₂ w πhatstar
        πhatstar + ENNReal.ofReal α₁ * ENNReal.ofReal M.γ * minkowskiRel F hDP.origOptValSub *
          modelKernelDistPair M Mhat w F πhatstar πhatstar) +
        ENNReal.ofReal ((1 + M.γ * κ) / (α₁ * (1 - M.γ * κ) ^ 2)) * (modelCostDistPair M Mhat α₁
          α₂ w πstar πhatstar + ENNReal.ofReal α₁ * ENNReal.ofReal M.γ *
            minkowskiRel F hDP.origOptValSub * modelKernelDistPair M Mhat w F πstar πhatstar) :=
  thm_weighted_IPM_part1_orig_aux hw α₁ α₂ hα₁ hDP hπstar_gr hπstar_st hπhat_gr hπhat_stM hπhat_stH
    F (fun s ↦ ipm_bound_of_const_vanish h_zero h_top
        (hπhat_stM.policyNextKernel_mem_probWeightedSet s)
        (hπhat_stH.policyNextKernel_mem_probWeightedSet s))
    fun s ↦ ipm_bound_of_const_vanish h_zero h_top
      (hπstar_st.policyNextKernel_mem_probWeightedSet s)
      (hπhat_stH.policyNextKernel_mem_probWeightedSet s)

/-- `Theorem \ref{thm:weighted_IPM}`, part 1 (`V^\star` form) in finite `ℝ`. -/
theorem thm_weighted_IPM_part1_orig_of_ne_top {M Mhat : MDP S A} {w : S → ℝ} (hw : ∀ s, 1 ≤ w s)
    (α₁ α₂ : ℝ) (hα₁ : 0 < α₁) {κ : ℝ} (hDP : AssmDPSolvable M Mhat w)
    {πstar πhatstar : Kernel S A} [IsMarkovKernel πstar] [IsMarkovKernel πhatstar]
    (hπstar_gr : πstar ∈ greedySet M hDP.origOptVal) (hπstar_st : IsPolicyStable M κ w πstar)
    (hπhat_gr : πhatstar ∈ greedySet Mhat hDP.hatOptVal)
    (hπhat_stM : IsPolicyStable M κ w πhatstar) (hπhat_stH : IsPolicyStable Mhat κ w πhatstar)
    (F : Set (measurableWeightedSubmodule S w))
    (hc1 : modelCostDistPair M Mhat α₁ α₂ w πhatstar πhatstar ≠ ⊤)
    (hc2 : modelCostDistPair M Mhat α₁ α₂ w πstar πhatstar ≠ ⊤)
    (hmink : minkowskiRel F hDP.origOptValSub ≠ ⊤)
    (hk1 : modelKernelDistPair M Mhat w F πhatstar πhatstar ≠ ⊤)
    (hk2 : modelKernelDistPair M Mhat w F πstar πhatstar ≠ ⊤) :
    ‖policyValueFun M hw hπhat_stM - hDP.origOptVal‖ ≤
      (1 / (α₁ * (1 - M.γ * κ))) * ((modelCostDistPair M Mhat α₁ α₂ w πhatstar πhatstar).toReal +
        α₁ * M.γ * (minkowskiRel F hDP.origOptValSub).toReal *
          (modelKernelDistPair M Mhat w F πhatstar πhatstar).toReal) +
        ((1 + M.γ * κ) / (α₁ * (1 - M.γ * κ) ^ 2)) * ((modelCostDistPair M Mhat α₁ α₂ w πstar
          πhatstar).toReal + α₁ * M.γ * (minkowskiRel F hDP.origOptValSub).toReal *
            (modelKernelDistPair M Mhat w F πstar πhatstar).toReal) :=
  toReal_weighted_ipm_orig_branch hα₁ M.γ_nonneg hπhat_stM.κ_pos.le hπhat_stM.γ_mul_κ_lt_one
    (thm_weighted_IPM_part1_orig_aux hw α₁ α₂ hα₁ hDP hπstar_gr hπstar_st hπhat_gr hπhat_stM
      hπhat_stH F (ipm_bound_of_pair_ne_top hw hDP.origOptValSub hmink hk1)
      (ipm_bound_of_pair_ne_top hw hDP.origOptValSub hmink hk2))
    hc1 hc2 hmink hk1 hk2

private lemma thm_weighted_IPM_part2_aux {M Mhat : MDP S A} {w : S → ℝ} (hw : ∀ s, 1 ≤ w s)
    (α₁ α₂ : ℝ) (hα₁ : 0 < α₁) {κ : ℝ} (hDP : AssmDPSolvable M Mhat w)
    (hStab : AssmStability M Mhat κ w hDP) {μstar πhatstar : Kernel S A} [IsMarkovKernel μstar]
    [IsMarkovKernel πhatstar] (hμ_gr : μstar ∈ greedySet (affineMDP M α₁ α₂ hα₁) hDP.hatOptVal)
    (hμ_st : IsPolicyStable M κ w μstar) (hπhat_gr : πhatstar ∈ greedySet Mhat hDP.hatOptVal)
    (hπhat_stM : IsPolicyStable M κ w πhatstar) (hπhat_stH : IsPolicyStable Mhat κ w πhatstar)
    (F : Set (measurableWeightedSubmodule S w))
    (hk1 : ∀ s, ENNReal.ofReal |∫ s', (hDP.hatOptVal : S → ℝ) s' ∂(policyNextKernel M πhatstar s) -
        ∫ s', (hDP.hatOptVal : S → ℝ) s' ∂(policyNextKernel Mhat πhatstar s)| ≤
      minkowskiRel F hDP.hatOptValSub *
        ipmDist F (policyNextKernel M πhatstar s) (policyNextKernel Mhat πhatstar s))
    (hk2 : ∀ s, ENNReal.ofReal |∫ s', (hDP.hatOptVal : S → ℝ) s' ∂(policyNextKernel M μstar s) -
        ∫ s', (hDP.hatOptVal : S → ℝ) s' ∂(policyNextKernel Mhat πhatstar s)| ≤
      minkowskiRel F hDP.hatOptValSub *
        ipmDist F (policyNextKernel M μstar s) (policyNextKernel Mhat πhatstar s)) :
    ENNReal.ofReal ‖policyValueFun M hw hπhat_stM - hDP.origOptVal‖ ≤
      ENNReal.ofReal (1 / (α₁ * (1 - M.γ * κ))) * (modelCostDistPair M Mhat α₁ α₂ w πhatstar
        πhatstar + modelCostDistPair M Mhat α₁ α₂ w μstar πhatstar + ENNReal.ofReal M.γ *
          minkowskiRel F hDP.hatOptValSub * (modelKernelDistPair M Mhat w F πhatstar πhatstar +
            modelKernelDistPair M Mhat w F μstar πhatstar)) :=
  weighted_ipm_hat_ofReal_combine (div_nonneg zero_le_one (mul_pos hα₁
      (sub_pos.mpr hπhat_stM.γ_mul_κ_lt_one)).le)
    (bellmanMismatchPolicyAlpha_nonneg _ _ _ _ _ _ _ _ _ _) ENNReal.toReal_nonneg
    (thm_alpha_beta_part2 hw α₁ α₂ hα₁ hDP hStab ((assmN1Alt_iff M Mhat α₁ α₂ κ hα₁ w hDP).mpr
      ⟨μstar, hμ_gr, mem_pss hμ_st⟩) hπhat_gr hπhat_stM hπhat_stH)
    (by rw [bellmanMismatchPolicyAlpha_eq_pair]; exact ofReal_bellmanMismatchPairAlpha_le_ipm_aux M
          Mhat hDP.γ_eq α₁ α₂ hα₁ hw hπhat_stM hπhat_stH F hDP.hatOptValSub hk1)
    (ofReal_toReal_le_of_eq_ofReal (bellmanOptMismatchERealAlpha_hatOptVal_eq_ofReal_pair α₁ α₂ hα₁
        hw hDP hμ_gr hμ_st hπhat_gr hπhat_stH) (by
      rw [bellmanOptMismatchERealAlpha_hatOptVal_eq_ofReal_pair α₁ α₂ hα₁ hw hDP hμ_gr hμ_st
        hπhat_gr hπhat_stH]
      exact ofReal_bellmanMismatchPairAlpha_le_ipm_aux M Mhat hDP.γ_eq α₁ α₂ hα₁ hw hμ_st hπhat_stH
        F hDP.hatOptValSub hk2))

/-- `Theorem \ref{thm:weighted_IPM}`, part 2 (`main.tex:1148-1155`) in `ℝ≥0∞`. -/
theorem thm_weighted_IPM_part2 {M Mhat : MDP S A} {w : S → ℝ} (hw : ∀ s, 1 ≤ w s) (α₁ α₂ : ℝ)
    (hα₁ : 0 < α₁) {κ : ℝ} (hDP : AssmDPSolvable M Mhat w) (hStab : AssmStability M Mhat κ w hDP)
    {μstar πhatstar : Kernel S A} [IsMarkovKernel μstar] [IsMarkovKernel πhatstar]
    (hμ_gr : μstar ∈ greedySet (affineMDP M α₁ α₂ hα₁) hDP.hatOptVal)
    (hμ_st : IsPolicyStable M κ w μstar) (hπhat_gr : πhatstar ∈ greedySet Mhat hDP.hatOptVal)
    (hπhat_stM : IsPolicyStable M κ w πhatstar) (hπhat_stH : IsPolicyStable Mhat κ w πhatstar)
    (F : Set (measurableWeightedSubmodule S w))
    (h_zero : minkowskiRel F hDP.hatOptValSub = 0 → ∀ {ν₁ ν₂ : Measure S},
      ν₁ ∈ probWeightedSet S w → ν₂ ∈ probWeightedSet S w →
      ∫ s, (hDP.hatOptVal : S → ℝ) s ∂ν₁ = ∫ s, (hDP.hatOptVal : S → ℝ) s ∂ν₂)
    (h_top : minkowskiRel F hDP.hatOptValSub = ⊤ → ∀ {ν₁ ν₂ : Measure S},
      ν₁ ∈ probWeightedSet S w → ν₂ ∈ probWeightedSet S w → ipmDist F ν₁ ν₂ = 0 →
      ∫ s, (hDP.hatOptVal : S → ℝ) s ∂ν₁ = ∫ s, (hDP.hatOptVal : S → ℝ) s ∂ν₂) :
    ENNReal.ofReal ‖policyValueFun M hw hπhat_stM - hDP.origOptVal‖ ≤
      ENNReal.ofReal (1 / (α₁ * (1 - M.γ * κ))) * (modelCostDistPair M Mhat α₁ α₂ w πhatstar
        πhatstar + modelCostDistPair M Mhat α₁ α₂ w μstar πhatstar + ENNReal.ofReal M.γ *
          minkowskiRel F hDP.hatOptValSub * (modelKernelDistPair M Mhat w F πhatstar πhatstar +
            modelKernelDistPair M Mhat w F μstar πhatstar)) :=
  thm_weighted_IPM_part2_aux hw α₁ α₂ hα₁ hDP hStab hμ_gr hμ_st hπhat_gr hπhat_stM hπhat_stH F
    (fun s ↦ ipm_bound_of_const_vanish h_zero h_top
      (hπhat_stM.policyNextKernel_mem_probWeightedSet s)
      (hπhat_stH.policyNextKernel_mem_probWeightedSet s))
    fun s ↦ ipm_bound_of_const_vanish h_zero h_top (hμ_st.policyNextKernel_mem_probWeightedSet s)
      (hπhat_stH.policyNextKernel_mem_probWeightedSet s)

/-- `Theorem \ref{thm:weighted_IPM}`, part 2 (`main.tex:1148-1155`) in finite `ℝ`. -/
theorem thm_weighted_IPM_part2_of_ne_top {M Mhat : MDP S A} {w : S → ℝ} (hw : ∀ s, 1 ≤ w s)
    (α₁ α₂ : ℝ) (hα₁ : 0 < α₁) {κ : ℝ} (hDP : AssmDPSolvable M Mhat w)
    (hStab : AssmStability M Mhat κ w hDP) {μstar πhatstar : Kernel S A} [IsMarkovKernel μstar]
    [IsMarkovKernel πhatstar] (hμ_gr : μstar ∈ greedySet (affineMDP M α₁ α₂ hα₁) hDP.hatOptVal)
    (hμ_st : IsPolicyStable M κ w μstar) (hπhat_gr : πhatstar ∈ greedySet Mhat hDP.hatOptVal)
    (hπhat_stM : IsPolicyStable M κ w πhatstar) (hπhat_stH : IsPolicyStable Mhat κ w πhatstar)
    (F : Set (measurableWeightedSubmodule S w))
    (hc1 : modelCostDistPair M Mhat α₁ α₂ w πhatstar πhatstar ≠ ⊤)
    (hc2 : modelCostDistPair M Mhat α₁ α₂ w μstar πhatstar ≠ ⊤)
    (hmink : minkowskiRel F hDP.hatOptValSub ≠ ⊤)
    (hk1 : modelKernelDistPair M Mhat w F πhatstar πhatstar ≠ ⊤)
    (hk2 : modelKernelDistPair M Mhat w F μstar πhatstar ≠ ⊤) :
    ‖policyValueFun M hw hπhat_stM - hDP.origOptVal‖ ≤
      (1 / (α₁ * (1 - M.γ * κ))) * ((modelCostDistPair M Mhat α₁ α₂ w πhatstar πhatstar).toReal +
        (modelCostDistPair M Mhat α₁ α₂ w μstar πhatstar).toReal + M.γ *
          (minkowskiRel F hDP.hatOptValSub).toReal * ((modelKernelDistPair M Mhat w F πhatstar
            πhatstar).toReal + (modelKernelDistPair M Mhat w F μstar πhatstar).toReal)) :=
  toReal_weighted_ipm_hat_sum (div_nonneg zero_le_one (mul_pos hα₁
      (sub_pos.mpr hπhat_stM.γ_mul_κ_lt_one)).le) M.γ_nonneg
    (thm_weighted_IPM_part2_aux hw α₁ α₂ hα₁ hDP hStab hμ_gr hμ_st hπhat_gr hπhat_stM hπhat_stH F
      (ipm_bound_of_pair_ne_top hw hDP.hatOptValSub hmink hk1)
      (ipm_bound_of_pair_ne_top hw hDP.hatOptValSub hmink hk2))
    hc1 hc2 hmink hk1 hk2

private lemma thm_weighted_IPM_part3_aux {M Mhat : MDP S A} {w : S → ℝ} (hw : ∀ s, 1 ≤ w s)
    (α₁ α₂ : ℝ) (hα₁ : 0 < α₁) {κ : ℝ} (hDP : AssmDPSolvable M Mhat w)
    {πstar πhatstar μhatstar : Kernel S A} [IsMarkovKernel πstar] [IsMarkovKernel πhatstar]
    [IsMarkovKernel μhatstar] (hπstar_gr : πstar ∈ greedySet M hDP.origOptVal)
    (hπstar_st : IsPolicyStable M κ w πstar) (hπhat_gr : πhatstar ∈ greedySet Mhat hDP.hatOptVal)
    (hπhat_stM : IsPolicyStable M κ w πhatstar) (hπhat_stH : IsPolicyStable Mhat κ w πhatstar)
    (hμhat_gr : μhatstar ∈ greedySet Mhat (fun s ↦ α₁ * hDP.origOptVal s + α₂ / (1 - M.γ)))
    (hμhat_st : IsPolicyStable Mhat κ w μhatstar) (F : Set (measurableWeightedSubmodule S w))
    (hk1 : ∀ s,
      ENNReal.ofReal |∫ s', (hDP.origOptVal : S → ℝ) s' ∂(policyNextKernel M πhatstar s) -
        ∫ s', (hDP.origOptVal : S → ℝ) s' ∂(policyNextKernel Mhat πhatstar s)| ≤
      minkowskiRel F hDP.origOptValSub *
        ipmDist F (policyNextKernel M πhatstar s) (policyNextKernel Mhat πhatstar s))
    (hk2 : ∀ s, ENNReal.ofReal |∫ s', (hDP.origOptVal : S → ℝ) s' ∂(policyNextKernel M πstar s) -
        ∫ s', (hDP.origOptVal : S → ℝ) s' ∂(policyNextKernel Mhat μhatstar s)| ≤
      minkowskiRel F hDP.origOptValSub *
        ipmDist F (policyNextKernel M πstar s) (policyNextKernel Mhat μhatstar s)) :
    ENNReal.ofReal ‖policyValueFun M hw hπhat_stM - hDP.origOptVal‖ ≤
      ENNReal.ofReal (1 / (α₁ * (1 - M.γ * κ))) * (modelCostDistPair M Mhat α₁ α₂ w πhatstar
        πhatstar + ENNReal.ofReal α₁ * ENNReal.ofReal M.γ * minkowskiRel F hDP.origOptValSub *
          modelKernelDistPair M Mhat w F πhatstar πhatstar) +
        ENNReal.ofReal ((1 + M.γ * κ) / (α₁ * (1 - M.γ * κ) ^ 2)) * (modelCostDistPair M Mhat α₁
          α₂ w πstar μhatstar + ENNReal.ofReal α₁ * ENNReal.ofReal M.γ *
            minkowskiRel F hDP.origOptValSub * modelKernelDistPair M Mhat w F πstar μhatstar) :=
  weighted_ipm_orig_ofReal_combine hα₁ M.γ_nonneg hπhat_stM.κ_pos.le hπhat_stM.γ_mul_κ_lt_one
    (bellmanMismatchPolicyAlpha_nonneg _ _ _ _ _ _ _ _ _ _) ENNReal.toReal_nonneg
    (thm_alpha_beta_part3 hw α₁ α₂ hα₁ hDP ⟨⟨πstar, hπstar_gr, mem_pss hπstar_st⟩, ⟨πhatstar,
        ⟨hπhat_gr, mem_pss hπhat_stM⟩, mem_pss hπhat_stH⟩⟩
      ((assmN2Alt_iff M Mhat α₁ α₂ κ w hDP).mpr ⟨μhatstar, hμhat_gr, mem_pss hμhat_st⟩)
      hπhat_gr hπhat_stM hπhat_stH)
    (by rw [bellmanMismatchPolicyAlpha_eq_pair]; exact
          ofReal_bellmanMismatchPairAlpha_origSmul_le_ipm M Mhat α₁ α₂ hα₁ hw hDP hπhat_stM
            hπhat_stH F hk1)
    (ofReal_toReal_le_of_eq_ofReal (bellmanOptMismatchERealAlpha_origOptVal_eq_ofReal_pair α₁ α₂
        hα₁ hw hDP hπstar_gr hπstar_st hμhat_gr hμhat_st) (by
      rw [bellmanOptMismatchERealAlpha_origOptVal_eq_ofReal_pair α₁ α₂ hα₁ hw hDP hπstar_gr
        hπstar_st hμhat_gr hμhat_st]
      exact ofReal_bellmanMismatchPairAlpha_origSmul_le_ipm M Mhat α₁ α₂ hα₁ hw hDP hπstar_st
        hμhat_st F hk2))

/-- `Theorem \ref{thm:weighted_IPM}`, part 3 (`main.tex:1156-1166`) in `ℝ≥0∞`. -/
theorem thm_weighted_IPM_part3 {M Mhat : MDP S A} {w : S → ℝ} (hw : ∀ s, 1 ≤ w s) (α₁ α₂ : ℝ)
    (hα₁ : 0 < α₁) {κ : ℝ} (hDP : AssmDPSolvable M Mhat w) {πstar πhatstar μhatstar : Kernel S A}
    [IsMarkovKernel πstar] [IsMarkovKernel πhatstar] [IsMarkovKernel μhatstar]
    (hπstar_gr : πstar ∈ greedySet M hDP.origOptVal) (hπstar_st : IsPolicyStable M κ w πstar)
    (hπhat_gr : πhatstar ∈ greedySet Mhat hDP.hatOptVal)
    (hπhat_stM : IsPolicyStable M κ w πhatstar) (hπhat_stH : IsPolicyStable Mhat κ w πhatstar)
    (hμhat_gr : μhatstar ∈ greedySet Mhat (fun s ↦ α₁ * hDP.origOptVal s + α₂ / (1 - M.γ)))
    (hμhat_st : IsPolicyStable Mhat κ w μhatstar) (F : Set (measurableWeightedSubmodule S w))
    (h_zero : minkowskiRel F hDP.origOptValSub = 0 → ∀ {ν₁ ν₂ : Measure S},
      ν₁ ∈ probWeightedSet S w → ν₂ ∈ probWeightedSet S w →
      ∫ s, (hDP.origOptVal : S → ℝ) s ∂ν₁ = ∫ s, (hDP.origOptVal : S → ℝ) s ∂ν₂)
    (h_top : minkowskiRel F hDP.origOptValSub = ⊤ → ∀ {ν₁ ν₂ : Measure S},
      ν₁ ∈ probWeightedSet S w → ν₂ ∈ probWeightedSet S w → ipmDist F ν₁ ν₂ = 0 →
      ∫ s, (hDP.origOptVal : S → ℝ) s ∂ν₁ = ∫ s, (hDP.origOptVal : S → ℝ) s ∂ν₂) :
    ENNReal.ofReal ‖policyValueFun M hw hπhat_stM - hDP.origOptVal‖ ≤
      ENNReal.ofReal (1 / (α₁ * (1 - M.γ * κ))) * (modelCostDistPair M Mhat α₁ α₂ w πhatstar
        πhatstar + ENNReal.ofReal α₁ * ENNReal.ofReal M.γ * minkowskiRel F hDP.origOptValSub *
          modelKernelDistPair M Mhat w F πhatstar πhatstar) +
        ENNReal.ofReal ((1 + M.γ * κ) / (α₁ * (1 - M.γ * κ) ^ 2)) * (modelCostDistPair M Mhat α₁
          α₂ w πstar μhatstar + ENNReal.ofReal α₁ * ENNReal.ofReal M.γ *
            minkowskiRel F hDP.origOptValSub * modelKernelDistPair M Mhat w F πstar μhatstar) :=
  thm_weighted_IPM_part3_aux hw α₁ α₂ hα₁ hDP hπstar_gr hπstar_st hπhat_gr hπhat_stM hπhat_stH
    hμhat_gr hμhat_st F
    (fun s ↦ ipm_bound_of_const_vanish h_zero h_top
      (hπhat_stM.policyNextKernel_mem_probWeightedSet s)
      (hπhat_stH.policyNextKernel_mem_probWeightedSet s))
    fun s ↦ ipm_bound_of_const_vanish h_zero h_top
      (hπstar_st.policyNextKernel_mem_probWeightedSet s)
      (hμhat_st.policyNextKernel_mem_probWeightedSet s)

/-- `Theorem \ref{thm:weighted_IPM}`, part 3 (`main.tex:1156-1166`) in finite `ℝ`. -/
theorem thm_weighted_IPM_part3_of_ne_top {M Mhat : MDP S A} {w : S → ℝ} (hw : ∀ s, 1 ≤ w s)
    (α₁ α₂ : ℝ) (hα₁ : 0 < α₁) {κ : ℝ} (hDP : AssmDPSolvable M Mhat w)
    {πstar πhatstar μhatstar : Kernel S A} [IsMarkovKernel πstar] [IsMarkovKernel πhatstar]
    [IsMarkovKernel μhatstar] (hπstar_gr : πstar ∈ greedySet M hDP.origOptVal)
    (hπstar_st : IsPolicyStable M κ w πstar) (hπhat_gr : πhatstar ∈ greedySet Mhat hDP.hatOptVal)
    (hπhat_stM : IsPolicyStable M κ w πhatstar) (hπhat_stH : IsPolicyStable Mhat κ w πhatstar)
    (hμhat_gr : μhatstar ∈ greedySet Mhat (fun s ↦ α₁ * hDP.origOptVal s + α₂ / (1 - M.γ)))
    (hμhat_st : IsPolicyStable Mhat κ w μhatstar) (F : Set (measurableWeightedSubmodule S w))
    (hc1 : modelCostDistPair M Mhat α₁ α₂ w πhatstar πhatstar ≠ ⊤)
    (hc2 : modelCostDistPair M Mhat α₁ α₂ w πstar μhatstar ≠ ⊤)
    (hmink : minkowskiRel F hDP.origOptValSub ≠ ⊤)
    (hk1 : modelKernelDistPair M Mhat w F πhatstar πhatstar ≠ ⊤)
    (hk2 : modelKernelDistPair M Mhat w F πstar μhatstar ≠ ⊤) :
    ‖policyValueFun M hw hπhat_stM - hDP.origOptVal‖ ≤
      (1 / (α₁ * (1 - M.γ * κ))) * ((modelCostDistPair M Mhat α₁ α₂ w πhatstar πhatstar).toReal +
        α₁ * M.γ * (minkowskiRel F hDP.origOptValSub).toReal *
          (modelKernelDistPair M Mhat w F πhatstar πhatstar).toReal) +
        ((1 + M.γ * κ) / (α₁ * (1 - M.γ * κ) ^ 2)) * ((modelCostDistPair M Mhat α₁ α₂ w πstar
          μhatstar).toReal + α₁ * M.γ * (minkowskiRel F hDP.origOptValSub).toReal *
            (modelKernelDistPair M Mhat w F πstar μhatstar).toReal) :=
  toReal_weighted_ipm_orig_branch hα₁ M.γ_nonneg hπhat_stM.κ_pos.le hπhat_stM.γ_mul_κ_lt_one
    (thm_weighted_IPM_part3_aux hw α₁ α₂ hα₁ hDP hπstar_gr hπstar_st hπhat_gr hπhat_stM hπhat_stH
      hμhat_gr hμhat_st F (ipm_bound_of_pair_ne_top hw hDP.origOptValSub hmink hk1)
      (ipm_bound_of_pair_ne_top hw hDP.origOptValSub hmink hk2))
    hc1 hc2 hmink hk1 hk2

private lemma thm_weighted_IPM_part4_hat_aux {M Mhat : MDP S A} {w : S → ℝ} (hw : ∀ s, 1 ≤ w s)
    (α₁ α₂ : ℝ) (hα₁ : 0 < α₁) {κ : ℝ} (hDP : AssmDPSolvable M Mhat w)
    (hStab : AssmStability M Mhat κ w hDP) (hopen : AssmOpenloop M Mhat κ w hDP)
    {πhatstar : Kernel S A} [IsMarkovKernel πhatstar]
    (hπhat_gr : πhatstar ∈ greedySet Mhat hDP.hatOptVal)
    (hπhat_stM : IsPolicyStable M κ w πhatstar) (hπhat_stH : IsPolicyStable Mhat κ w πhatstar)
    (F : Set (measurableWeightedSubmodule S w))
    (hk : ∀ s a, ENNReal.ofReal |∫ s', (hDP.hatOptVal : S → ℝ) s' ∂(M.kernel (s, a)) -
        ∫ s', (hDP.hatOptVal : S → ℝ) s' ∂(Mhat.kernel (s, a))| ≤
      minkowskiRel F hDP.hatOptValSub * ipmDist F (M.kernel (s, a)) (Mhat.kernel (s, a))) :
    ENNReal.ofReal ‖policyValueFun M hw hπhat_stM - hDP.origOptVal‖ ≤
      ENNReal.ofReal (2 / (α₁ * (1 - M.γ * κ))) * (modelCostDistMax M Mhat α₁ α₂ w +
        ENNReal.ofReal M.γ * minkowskiRel F hDP.hatOptValSub * modelKernelDistMax M Mhat w F) := by
  refine (thm_alpha_beta_openloop_hat hw α₁ α₂ hα₁ hDP hStab hopen hπhat_gr hπhat_stM
    hπhat_stH).trans ?_
  gcongr
  exact bellmanMaxMismatchAlpha_le_ipm_aux M Mhat α₁ α₂ hα₁ hw hDP hopen F hDP.hatOptValSub hk

/-- `Theorem \ref{thm:weighted_IPM}`, part 4, `\hat V^\star` (`main.tex:1168-1171`) in `ℝ≥0∞`. -/
theorem thm_weighted_IPM_part4_hat {M Mhat : MDP S A} {w : S → ℝ} (hw : ∀ s, 1 ≤ w s) (α₁ α₂ : ℝ)
    (hα₁ : 0 < α₁) {κ : ℝ} (hDP : AssmDPSolvable M Mhat w) (hStab : AssmStability M Mhat κ w hDP)
    (hopen : AssmOpenloop M Mhat κ w hDP) {πhatstar : Kernel S A} [IsMarkovKernel πhatstar]
    (hπhat_gr : πhatstar ∈ greedySet Mhat hDP.hatOptVal)
    (hπhat_stM : IsPolicyStable M κ w πhatstar) (hπhat_stH : IsPolicyStable Mhat κ w πhatstar)
    (F : Set (measurableWeightedSubmodule S w))
    (h_zero : minkowskiRel F hDP.hatOptValSub = 0 → ∀ {ν₁ ν₂ : Measure S},
      ν₁ ∈ probWeightedSet S w → ν₂ ∈ probWeightedSet S w →
      ∫ s, (hDP.hatOptVal : S → ℝ) s ∂ν₁ = ∫ s, (hDP.hatOptVal : S → ℝ) s ∂ν₂)
    (h_top : minkowskiRel F hDP.hatOptValSub = ⊤ → ∀ {ν₁ ν₂ : Measure S},
      ν₁ ∈ probWeightedSet S w → ν₂ ∈ probWeightedSet S w → ipmDist F ν₁ ν₂ = 0 →
      ∫ s, (hDP.hatOptVal : S → ℝ) s ∂ν₁ = ∫ s, (hDP.hatOptVal : S → ℝ) s ∂ν₂) :
    ENNReal.ofReal ‖policyValueFun M hw hπhat_stM - hDP.origOptVal‖ ≤
      ENNReal.ofReal (2 / (α₁ * (1 - M.γ * κ))) * (modelCostDistMax M Mhat α₁ α₂ w +
        ENNReal.ofReal M.γ * minkowskiRel F hDP.hatOptValSub * modelKernelDistMax M Mhat w F) :=
  thm_weighted_IPM_part4_hat_aux hw α₁ α₂ hα₁ hDP hStab hopen hπhat_gr hπhat_stM hπhat_stH F
    fun s a ↦ ipm_bound_of_const_vanish h_zero h_top
      ((hopen.openLoop_orig a).openLoop_kernel_mem_probWeightedSet s)
      ((hopen.openLoop_hat a).openLoop_kernel_mem_probWeightedSet s)

/-- `Theorem \ref{thm:weighted_IPM}`, part 4 (`\hat V^\star` form) in finite `ℝ`. -/
theorem thm_weighted_IPM_part4_hat_of_ne_top {M Mhat : MDP S A} {w : S → ℝ} (hw : ∀ s, 1 ≤ w s)
    (α₁ α₂ : ℝ) (hα₁ : 0 < α₁) {κ : ℝ} (hDP : AssmDPSolvable M Mhat w)
    (hStab : AssmStability M Mhat κ w hDP) (hopen : AssmOpenloop M Mhat κ w hDP)
    {πhatstar : Kernel S A} [IsMarkovKernel πhatstar]
    (hπhat_gr : πhatstar ∈ greedySet Mhat hDP.hatOptVal)
    (hπhat_stM : IsPolicyStable M κ w πhatstar) (hπhat_stH : IsPolicyStable Mhat κ w πhatstar)
    (F : Set (measurableWeightedSubmodule S w))
    (hcost : modelCostDistMax M Mhat α₁ α₂ w ≠ ⊤) (hmink : minkowskiRel F hDP.hatOptValSub ≠ ⊤)
    (hker : modelKernelDistMax M Mhat w F ≠ ⊤) :
    ‖policyValueFun M hw hπhat_stM - hDP.origOptVal‖ ≤
      (2 / (α₁ * (1 - M.γ * κ))) * ((modelCostDistMax M Mhat α₁ α₂ w).toReal +
        M.γ * (minkowskiRel F hDP.hatOptValSub).toReal * (modelKernelDistMax M Mhat w F).toReal) :=
  toReal_cor_AIS_sup_of_ofReal hα₁ M.γ_nonneg hπhat_stM.γ_mul_κ_lt_one
    (thm_weighted_IPM_part4_hat_aux hw α₁ α₂ hα₁ hDP hStab hopen hπhat_gr hπhat_stM hπhat_stH F
      (ipm_bound_of_max_ne_top hw hDP.hatOptValSub hmink hker))
    hcost hmink hker

private lemma thm_weighted_IPM_part4_orig_aux {M Mhat : MDP S A} {w : S → ℝ} (hw : ∀ s, 1 ≤ w s)
    (α₁ α₂ : ℝ) (hα₁ : 0 < α₁) {κ : ℝ} (hDP : AssmDPSolvable M Mhat w)
    (hStab : AssmStability M Mhat κ w hDP) (hopen : AssmOpenloop M Mhat κ w hDP)
    {πhatstar : Kernel S A} [IsMarkovKernel πhatstar]
    (hπhat_gr : πhatstar ∈ greedySet Mhat hDP.hatOptVal)
    (hπhat_stM : IsPolicyStable M κ w πhatstar) (hπhat_stH : IsPolicyStable Mhat κ w πhatstar)
    (F : Set (measurableWeightedSubmodule S w))
    (hk : ∀ s a, ENNReal.ofReal |∫ s', (hDP.origOptVal : S → ℝ) s' ∂(M.kernel (s, a)) -
        ∫ s', (hDP.origOptVal : S → ℝ) s' ∂(Mhat.kernel (s, a))| ≤
      minkowskiRel F hDP.origOptValSub * ipmDist F (M.kernel (s, a)) (Mhat.kernel (s, a))) :
    ENNReal.ofReal ‖policyValueFun M hw hπhat_stM - hDP.origOptVal‖ ≤
      ENNReal.ofReal (2 / (α₁ * (1 - M.γ * κ) ^ 2)) * (modelCostDistMax M Mhat α₁ α₂ w +
        ENNReal.ofReal α₁ * ENNReal.ofReal M.γ * minkowskiRel F hDP.origOptValSub *
          modelKernelDistMax M Mhat w F) := by
  have h1 := thm_alpha_beta_openloop_orig hw α₁ α₂ hα₁ hDP hStab hopen hπhat_gr hπhat_stM hπhat_stH
  have h2 := bellmanMaxMismatchAlpha_le_ipm_aux M Mhat α₁ α₂ hα₁ hw hDP hopen F
    (α₁ • hDP.origOptValSub) fun s a ↦ ipm_bound_smul_of_pos_pt hα₁ (hk s a)
  rw [minkowskiRel_smul_of_pos F hα₁ hDP.origOptValSub, coe_smul_measurableSub] at h2
  refine h1.trans (mul_le_mul_of_nonneg_left (h2.trans_eq ?_) zero_le)
  congr 1; simp only [mul_assoc]; rw [mul_left_comm (ENNReal.ofReal M.γ) (ENNReal.ofReal α₁)]

/-- `Theorem \ref{thm:weighted_IPM}`, part 4, `V^\star` (`main.tex:1173-1176`) in `ℝ≥0∞`. -/
theorem thm_weighted_IPM_part4_orig {M Mhat : MDP S A} {w : S → ℝ} (hw : ∀ s, 1 ≤ w s) (α₁ α₂ : ℝ)
    (hα₁ : 0 < α₁) {κ : ℝ} (hDP : AssmDPSolvable M Mhat w) (hStab : AssmStability M Mhat κ w hDP)
    (hopen : AssmOpenloop M Mhat κ w hDP) {πhatstar : Kernel S A} [IsMarkovKernel πhatstar]
    (hπhat_gr : πhatstar ∈ greedySet Mhat hDP.hatOptVal)
    (hπhat_stM : IsPolicyStable M κ w πhatstar) (hπhat_stH : IsPolicyStable Mhat κ w πhatstar)
    (F : Set (measurableWeightedSubmodule S w))
    (h_zero : minkowskiRel F hDP.origOptValSub = 0 → ∀ {ν₁ ν₂ : Measure S},
      ν₁ ∈ probWeightedSet S w → ν₂ ∈ probWeightedSet S w →
      ∫ s, (hDP.origOptVal : S → ℝ) s ∂ν₁ = ∫ s, (hDP.origOptVal : S → ℝ) s ∂ν₂)
    (h_top : minkowskiRel F hDP.origOptValSub = ⊤ → ∀ {ν₁ ν₂ : Measure S},
      ν₁ ∈ probWeightedSet S w → ν₂ ∈ probWeightedSet S w → ipmDist F ν₁ ν₂ = 0 →
      ∫ s, (hDP.origOptVal : S → ℝ) s ∂ν₁ = ∫ s, (hDP.origOptVal : S → ℝ) s ∂ν₂) :
    ENNReal.ofReal ‖policyValueFun M hw hπhat_stM - hDP.origOptVal‖ ≤
      ENNReal.ofReal (2 / (α₁ * (1 - M.γ * κ) ^ 2)) * (modelCostDistMax M Mhat α₁ α₂ w +
        ENNReal.ofReal α₁ * ENNReal.ofReal M.γ * minkowskiRel F hDP.origOptValSub *
          modelKernelDistMax M Mhat w F) :=
  thm_weighted_IPM_part4_orig_aux hw α₁ α₂ hα₁ hDP hStab hopen hπhat_gr hπhat_stM hπhat_stH F
    fun s a ↦ ipm_bound_of_const_vanish h_zero h_top
      ((hopen.openLoop_orig a).openLoop_kernel_mem_probWeightedSet s)
      ((hopen.openLoop_hat a).openLoop_kernel_mem_probWeightedSet s)

/-- `Theorem \ref{thm:weighted_IPM}`, part 4 (`V^\star` form) in finite `ℝ`. -/
theorem thm_weighted_IPM_part4_orig_of_ne_top {M Mhat : MDP S A} {w : S → ℝ} (hw : ∀ s, 1 ≤ w s)
    (α₁ α₂ : ℝ) (hα₁ : 0 < α₁) {κ : ℝ} (hDP : AssmDPSolvable M Mhat w)
    (hStab : AssmStability M Mhat κ w hDP) (hopen : AssmOpenloop M Mhat κ w hDP)
    {πhatstar : Kernel S A} [IsMarkovKernel πhatstar]
    (hπhat_gr : πhatstar ∈ greedySet Mhat hDP.hatOptVal)
    (hπhat_stM : IsPolicyStable M κ w πhatstar) (hπhat_stH : IsPolicyStable Mhat κ w πhatstar)
    (F : Set (measurableWeightedSubmodule S w))
    (hcost : modelCostDistMax M Mhat α₁ α₂ w ≠ ⊤) (hmink : minkowskiRel F hDP.origOptValSub ≠ ⊤)
    (hker : modelKernelDistMax M Mhat w F ≠ ⊤) :
    ‖policyValueFun M hw hπhat_stM - hDP.origOptVal‖ ≤
      (2 / (α₁ * (1 - M.γ * κ) ^ 2)) * ((modelCostDistMax M Mhat α₁ α₂ w).toReal + α₁ * M.γ *
        (minkowskiRel F hDP.origOptValSub).toReal * (modelKernelDistMax M Mhat w F).toReal) := by
  have h := toReal_le_of_ofReal_le_mul_add
    (thm_weighted_IPM_part4_orig_aux hw α₁ α₂ hα₁ hDP hStab hopen hπhat_gr hπhat_stM hπhat_stH F
      (ipm_bound_of_max_ne_top hw hDP.origOptValSub hmink hker))
    ENNReal.ofReal_ne_top hcost (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    hmink hker
  rwa [ENNReal.toReal_ofReal (div_nonneg zero_le_two (mul_pos hα₁
      (sq_pos_of_pos (sub_pos.mpr hπhat_stM.γ_mul_κ_lt_one))).le), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hα₁.le, ENNReal.toReal_ofReal M.γ_nonneg] at h

end WeightedIPMTheorem

end Papers.arxiv_2402_08813

end
