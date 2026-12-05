module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Trí Minh Lê and Sebastián Tapia-García, "On (discounted) global Eikonal equations in metric
spaces", arXiv:2410.00530 (v1), https://arxiv.org/abs/2410.00530. Original paper copyright (c)
2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/


public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2410_00530.Integration
public import TauCeti.Analysis.Convex.Subdifferential

import PaperLib.Analysis.Convex.FenchelRockafellar

/-!
# Rockafellar Subdifferential Determination and Locally Bounded Data Uniqueness

This module establishes the convex subdifferential norm representation of the global slope on real
normed spaces, deduces Rockafellar's determination theorem for proper lower semicontinuous bounded-
from-below convex functions on Banach spaces, and treats local Lipschitz regularity, uniqueness,
existence under `(H₀)`, and the discrete-squares counterexample without `(H₀)` for locally bounded
real data, following Sections 3.3 and 6.2 of Lê and Tapia-García (`arXiv:2410.00530v1`) under
standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2410.00530».globalSlope_eq_iInf_subdifferential`,
  `Papers.«arxiv-2410.00530».rockafellar_determination`: subdifferential norm formula for the
  global slope of convex functions and Rockafellar's determination theorem on Banach spaces.
- `Papers.«arxiv-2410.00530».locallyLipschitz_of_isRealSubsolution_zero`,
  `Papers.«arxiv-2410.00530».eq_of_isRealSolution_zero`,
  `Papers.«arxiv-2410.00530».subsingleton_and_continuous_isRealSolution_zero`,
  `Papers.«arxiv-2410.00530».existsUnique_continuous_isRealSolution_zero`: local Lipschitz
  regularity, uniqueness, and sharp existence under `(H₀)` for locally bounded real data.
- `Papers.«arxiv-2410.00530».SqNatSet`, `Papers.«arxiv-2410.00530».sqNatData`,
  `Papers.«arxiv-2410.00530».not_exists_isRealSolution_zero_sqNat`: closed discrete-squares
  counterexample showing that locally bounded continuous positive data with infimum `0` need not
  admit a solution without `(H₀)`.

## Source correspondence

Formalizes `main.tex` (`arXiv:2410.00530v1`):
- Section 3.3 (`\label{sec: uni}`): Corollary 3.11 (`\label{cor: TZDSL}`, lines 889–892).
- Section 6.2 (`\label{subsec: integration}`): Remark 6.11 (lines 2051–2056) and Corollary 6.12
  (`\label{corol.rocka}`, lines 2060–2068).
-/

public section

open Filter Set Topology
open scoped ENNReal NNReal Pointwise

namespace Papers.arxiv_2410_00530

section PrivateHelpers

private lemma summable_of_tsum_ofReal_ne_top {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n)
    (h : (∑' n, ENNReal.ofReal (f n)) ≠ ⊤) : Summable f := by
  refine summable_of_sum_le hf (c := (∑' n, ENNReal.ofReal (f n)).toReal) fun s ↦ ?_
  have hle : ENNReal.ofReal (∑ n ∈ s, f n) ≤ ∑' n, ENNReal.ofReal (f n) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun n _ ↦ hf n]
    exact CompleteLattice.summable.sum_le_tsum s fun _ _ ↦ zero_le
  exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).1
    (hle.trans_eq (ENNReal.ofReal_toReal h).symm)

private lemma lowerSemicontinuous_coe_real {X : Type*} [TopologicalSpace X] {u : X → ℝ}
    (hu : LowerSemicontinuous u) : LowerSemicontinuous (fun y ↦ (u y : EReal)) := by
  rw [lowerSemicontinuous_iff]; intro x; rw [lowerSemicontinuousAt_iff]; intro a ha
  induction a using EReal.rec with
  | bot => exact Eventually.of_forall fun _ ↦ EReal.bot_lt_coe _
  | top => exact absurd ha (not_lt_of_ge le_top)
  | coe r =>
    filter_upwards [(lowerSemicontinuousAt_iff.1 (lowerSemicontinuous_iff.1 hu x)) r
      (EReal.coe_lt_coe_iff.1 ha)] with y hy
    exact EReal.coe_lt_coe_iff.2 hy

end PrivateHelpers

section RockafellarDetermination

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Convex subdifferential representation of the global slope and Rockafellar determination -/

/-- On a real normed space, for `f : E → EReal` with convex real epigraph avoiding `⊥`, the
global slope at `x` equals the infimum of dual norms over the convex subdifferential `∂f(x)`
(`⊤` when `∂f(x) = ∅`). -/
theorem globalSlope_eq_iInf_subdifferential {f : E → EReal}
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2}) (hf_bot : ∀ z, f z ≠ ⊥) (x : E) :
    globalSlope f x =
      ⨅ ξ ∈ TauCeti.subdifferential (topDualPairing ℝ E).flip f x, (‖ξ‖₊ : ℝ≥0∞) := by
  refine le_antisymm (le_iInf₂ fun ξ hξ ↦ ?_) ?_
  · have hfx_top := TauCeti.ne_top_of_mem_subdifferential (topDualPairing ℝ E).flip hξ
    rw [globalSlope_le_iff hfx_top]; intro y
    by_cases hfy : f y = ⊤
    · simp [hfy, sub_eq_add_neg]
    · have hsub := TauCeti.toReal_add_le_toReal_of_mem_subdifferential
        (topDualPairing ℝ E).flip hξ hfy
      simp only [LinearMap.flip_apply, topDualPairing_apply] at hsub
      have hdiff : (f x).toReal - (f y).toReal ≤ ‖ξ‖ * dist x y := by
        have h1 : (f x).toReal - (f y).toReal ≤ ξ (x - y) := by
          have : ξ (y - x) = -ξ (x - y) := by rw [← map_neg, neg_sub]
          linarith
        exact h1.trans ((le_abs_self _).trans ((ξ.le_opNorm (x - y)).trans_eq
          (by rw [dist_eq_norm])))
      rw [← EReal.coe_toReal hfx_top (hf_bot x), ← EReal.coe_toReal hfy (hf_bot y),
        ← EReal.coe_sub, EReal.real_coe_toENNReal, edist_dist,
        ← ENNReal.ofReal_coe_nnreal, coe_nnNorm, ← ENNReal.ofReal_mul (norm_nonneg ξ)]
      exact ENNReal.ofReal_le_ofReal hdiff
  · by_cases htop : globalSlope f x = ⊤
    · rw [htop]; exact le_top
    · have hfx_top : f x ≠ ⊤ := ne_top_of_globalSlope_ne_top htop
      set M : ℝ := (globalSlope f x).toReal
      have hM0 : 0 ≤ M := ENNReal.toReal_nonneg
      let u : E → ℝ := fun z ↦ M * ‖z - x‖
      have hu_conv : ConvexOn ℝ univ u := by
        refine ⟨convex_univ, fun y₁ _ y₂ _ a b ha hb hab ↦ ?_⟩
        have hcomb : a • y₁ + b • y₂ - x = a • (y₁ - x) + b • (y₂ - x) := by
          calc a • y₁ + b • y₂ - x = a • y₁ + b • y₂ - (a + b) • x := by rw [hab, one_smul]
            _ = a • (y₁ - x) + b • (y₂ - x) := by rw [add_smul, smul_sub, smul_sub]; abel
        have hnorm : ‖a • y₁ + b • y₂ - x‖ ≤ a * ‖y₁ - x‖ + b * ‖y₂ - x‖ := by
          rw [hcomb]; exact (norm_add_le _ _).trans_eq
            (by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
        dsimp only [u, smul_eq_mul]; nlinarith
      have hu_cont : Continuous u :=
        continuous_const.mul (continuous_id.sub continuous_const).norm
      have h0_mem : (0 : StrongDual ℝ E) ∈ TauCeti.subdifferential (topDualPairing ℝ E).flip
          (fun z ↦ f z + (u z : EReal)) x := by
        have hsum_bot (z : E) : f z + (u z : EReal) ≠ ⊥ :=
          EReal.add_ne_bot_iff.2 ⟨hf_bot z, EReal.coe_ne_bot _⟩
        have hsum_x_top : f x + (u x : EReal) ≠ ⊤ := by simp [u, hfx_top]
        refine (TauCeti.mem_subdifferential_iff_forall_toReal_add_le (topDualPairing ℝ E).flip
          hsum_bot hsum_x_top).2 fun z hz ↦ ?_
        have hfz_top : f z ≠ ⊤ := fun ht ↦ hz (ht ▸ EReal.top_add_of_ne_bot (EReal.coe_ne_bot _))
        have hsl := (globalSlope_le_iff hfx_top).1 le_rfl z
        rw [← EReal.coe_toReal hfx_top (hf_bot x), ← EReal.coe_toReal hfz_top (hf_bot z),
          ← EReal.coe_sub, EReal.real_coe_toENNReal, ← ENNReal.ofReal_toReal htop, edist_dist,
          dist_comm, dist_eq_norm, ← ENNReal.ofReal_mul hM0] at hsl
        have hreal := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hM0 (norm_nonneg _))).1 hsl
        have hux0 : u x = 0 := by simp [u]
        have htoReal_z : (f z + (u z : EReal)).toReal = (f z).toReal + u z := by
          conv_lhs => rw [← EReal.coe_toReal hfz_top (hf_bot z), ← EReal.coe_add, EReal.toReal_coe]
        rw [hux0, EReal.coe_zero, add_zero, htoReal_z, map_zero]; dsimp only [u]; linarith
      rw [TauCeti.subdifferential_add_coe_of_continuousAt hf hf_bot hfx_top hu_conv
        hu_cont.continuousAt x] at h0_mem
      obtain ⟨ξ, hξ, η, hη, hξη⟩ := h0_mem
      have hη_bound : ‖η‖ ≤ M := ContinuousLinearMap.opNorm_le_bound η hM0 fun v ↦ by
        have hη_ineq := (TauCeti.mem_subdifferential_coe_iff (topDualPairing ℝ E).flip u).1 hη
        have h1 := hη_ineq (x + v); have h2 := hη_ineq (x - v)
        simp only [u, sub_self, norm_zero, mul_zero, zero_add, LinearMap.flip_apply,
          topDualPairing_apply, add_sub_cancel_left, sub_sub_cancel_left, map_neg,
          LinearMap.neg_apply, norm_neg] at h1 h2
        rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith, h1⟩
      have hξ_eq : ξ = -η := eq_neg_of_add_eq_zero_left hξη
      have hξ_norm : (‖ξ‖₊ : ℝ≥0∞) ≤ globalSlope f x := by
        rw [← ENNReal.ofReal_toReal htop, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm, hξ_eq, norm_neg]
        exact ENNReal.ofReal_le_ofReal hη_bound
      exact (iInf₂_le ξ hξ).trans hξ_norm

/-- Rockafellar's determination theorem on real Banach spaces: if `f, g : E → EReal` are proper,
lower semicontinuous, bounded below by real constants, have convex real epigraphs, and satisfy
`∂f(x) = ∂g(x)` for all `x : E`, then `f` and `g` differ by a real constant. -/
theorem rockafellar_determination [CompleteSpace E] {f g : E → EReal}
    (hf_conv : Convex ℝ {p : E × ℝ | f p.1 ≤ p.2})
    (hg_conv : Convex ℝ {p : E × ℝ | g p.1 ≤ p.2})
    (hf_lsc : LowerSemicontinuous f) (hg_lsc : LowerSemicontinuous g)
    (hf_proper : ∃ x, f x ≠ ⊤) (hg_proper : ∃ x, g x ≠ ⊤)
    (hf_bdd : ∃ m : ℝ, ∀ x, (m : EReal) ≤ f x) (hg_bdd : ∃ m : ℝ, ∀ x, (m : EReal) ≤ g x)
    (hsub : ∀ x, TauCeti.subdifferential (topDualPairing ℝ E).flip f x =
      TauCeti.subdifferential (topDualPairing ℝ E).flip g x) :
    ∃ c : ℝ, ∀ x, f x = g x + (c : EReal) := by
  obtain ⟨mf, hmf⟩ := hf_bdd; obtain ⟨mg, hmg⟩ := hg_bdd
  have hf_bot (x : E) : f x ≠ ⊥ := ((EReal.bot_lt_coe mf).trans_le (hmf x)).ne'
  have hg_bot (x : E) : g x ≠ ⊥ := ((EReal.bot_lt_coe mg).trans_le (hmg x)).ne'
  refine (globalSlope_eq_iff_eq_add_const hf_lsc hf_proper hf_bot hg_lsc hg_proper ⟨mg, hmg⟩).1
    fun x ↦ ?_
  rw [globalSlope_eq_iInf_subdifferential hf_conv hf_bot x,
    globalSlope_eq_iInf_subdifferential hg_conv hg_bot x, hsub x]

end RockafellarDetermination

section LocallyBoundedRealData

variable {X : Type*} [MetricSpace X]

/-! ### Continuity, uniqueness, sharp repair, and counterexample for locally bounded real data -/

/-- Any real-valued subsolution of `G[u] ≤ ℓ` with locally bounded `ℓ : X → ℝ` is locally
Lipschitz. -/
theorem locallyLipschitz_of_isRealSubsolution_zero {ℓ u : X → ℝ}
    (hℓ_loc : ∀ x, ∃ U ∈ 𝓝 x, ∃ M : ℝ, ∀ y ∈ U, ℓ y ≤ M)
    (hu : IsRealSubsolution 0 ℓ u) : LocallyLipschitz u := by
  refine locallyLipschitz_of_locallyBounded_globalSlope fun x ↦ ?_
  obtain ⟨U, hU, M, hM⟩ := hℓ_loc x
  let Mnn : ℝ≥0 := ⟨max M 0, le_max_right M 0⟩
  refine ⟨U, hU, Mnn, fun y hy ↦ ?_⟩
  have h1 := (isRealSubsolution_iff.1 hu).2 y
  simp only [zero_mul, ENNReal.ofReal_zero, zero_add] at h1
  refine h1.trans ?_
  rw [← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal ((hM y hy).trans (le_max_left M 0))

/-- On a complete metric space, any two finite real-valued solutions of the undiscounted global
Eikonal equation `IsRealSolution 0 ℓ` coincide. -/
theorem eq_of_isRealSolution_zero [CompleteSpace X] {ℓ u₁ u₂ : X → ℝ}
    (hu₁ : IsRealSolution 0 ℓ u₁) (hu₂ : IsRealSolution 0 ℓ u₂) : u₁ = u₂ := by
  have hu₁_sub := (isRealSolution_iff.1 hu₁).1
  have : Nonempty X := hu₁_sub.nonempty
  have hiInf {u : X → ℝ} (hu : IsRealSolution 0 ℓ u) : (⨅ x, (u x : EReal)) = 0 := by
    have hsub := (isRealSolution_iff.1 hu).1
    refine le_antisymm ?_ (le_iInf fun x ↦ EReal.coe_nonneg.2 (hsub.nonneg x))
    refine le_of_forall_lt_imp_le_of_dense fun b hb ↦ ?_
    induction b using EReal.rec with
    | bot => exact bot_le
    | top =>
      obtain ⟨x₀⟩ := ‹Nonempty X›
      exact absurd (hb.trans_le (iInf_le _ x₀)) (not_lt_of_ge le_top)
    | coe r =>
      have hlb : r ∈ lowerBounds (range u) := by
        rintro _ ⟨x, rfl⟩; exact EReal.coe_le_coe_iff.1 (hb.le.trans (iInf_le _ x))
      exact EReal.coe_le_coe_iff.2 ((isRealSubsolution_iff.1 hsub).1.2 hlb)
  obtain ⟨hu₁_lsc, _, heq₁⟩ := isRealSolution_iff_eq.1 hu₁
  obtain ⟨hu₂_lsc, _, heq₂⟩ := isRealSolution_iff_eq.1 hu₂
  have hsl (x : X) : globalSlope (fun y ↦ (u₁ y : EReal)) x =
      globalSlope (fun y ↦ (u₂ y : EReal)) x := by
    have h1 := heq₁ x; have h2 := heq₂ x
    simp only [zero_mul, ENNReal.ofReal_zero, zero_add] at h1 h2
    exact h1.trans h2.symm
  funext x
  have h1 :=
    coe_lscEnvelopeENN_slopeIntegral_eq (lowerSemicontinuous_coe_real hu₁_lsc) (hiInf hu₁) x
  have h2 :=
    coe_lscEnvelopeENN_slopeIntegral_eq (lowerSemicontinuous_coe_real hu₂_lsc) (hiInf hu₂) x
  have hsint : slopeIntegral (fun y ↦ (u₁ y : EReal)) =
      slopeIntegral (fun y ↦ (u₂ y : EReal)) := by
    funext z; rw [slopeIntegral_def, slopeIntegral_def, funext hsl]
  exact EReal.coe_eq_coe_iff.1 (h1.symm.trans (hsint ▸ h2))

/-- For locally bounded data `ℓ : X → ℝ` on a complete metric space, every solution of
`IsRealSolution 0 ℓ` is locally Lipschitz (hence continuous), and at most one solution exists. -/
theorem subsingleton_and_continuous_isRealSolution_zero [CompleteSpace X] {ℓ : X → ℝ}
    (hℓ_loc : ∀ x, ∃ U ∈ 𝓝 x, ∃ M : ℝ, ∀ y ∈ U, ℓ y ≤ M) :
    (∀ u, IsRealSolution 0 ℓ u → LocallyLipschitz u ∧ Continuous u) ∧
      ∀ u₁ u₂, IsRealSolution 0 ℓ u₁ → IsRealSolution 0 ℓ u₂ → u₁ = u₂ :=
  ⟨fun _ hu ↦
    let hlip := locallyLipschitz_of_isRealSubsolution_zero hℓ_loc (isRealSolution_iff.1 hu).1
    ⟨hlip, hlip.continuous⟩,
   fun _ _ hu₁ hu₂ ↦ eq_of_isRealSolution_zero hu₁ hu₂⟩

/-- For locally bounded lower semicontinuous data `ℓ : X → ℝ` with `IsGLB (range ℓ) 0` and
`HasCriticalDecaySeq ℓ` on a complete metric space, the undiscounted global Eikonal equation admits
a unique continuous real-valued solution (and a unique real-valued solution without a priori
continuity). -/
theorem existsUnique_continuous_isRealSolution_zero [CompleteSpace X] {ℓ : X → ℝ}
    (hℓ_lsc : LowerSemicontinuous ℓ)
    (hℓ_loc : ∀ x, ∃ U ∈ 𝓝 x, ∃ M : ℝ, ∀ y ∈ U, ℓ y ≤ M)
    (hℓ_glb : IsGLB (range ℓ) 0) (hH : HasCriticalDecaySeq ℓ) :
    (∃! u : X → ℝ, Continuous u ∧ IsRealSolution 0 ℓ u) ∧
      (∃! u : X → ℝ, IsRealSolution 0 ℓ u) := by
  have hℓ0 (x : X) : 0 ≤ ℓ x := hℓ_glb.1 (mem_range_self x)
  have hsol := isRealSolution_zero_seriesSolution hℓ_lsc hℓ0 hH
  have hcont :=
    (locallyLipschitz_of_isRealSubsolution_zero hℓ_loc (isRealSolution_iff.1 hsol).1).continuous
  exact ⟨⟨seriesSolution ℓ, ⟨hcont, hsol⟩, fun _ hu ↦ eq_of_isRealSolution_zero hu.2 hsol⟩,
    ⟨seriesSolution ℓ, hsol, fun _ hu ↦ eq_of_isRealSolution_zero hu hsol⟩⟩

/-- Closed discrete subset `{n ^ 2 : n ∈ ℕ} ⊆ ℝ` used as a complete metric space on which locally
bounded continuous positive data with infimum `0` violates `HasCriticalDecaySeq`. -/
def SqNatSet : Set ℝ :=
  {x : ℝ | ∃ n : ℕ, x = (n : ℝ) ^ 2}

theorem sqNatSet_def : SqNatSet = {x : ℝ | ∃ n : ℕ, x = (n : ℝ) ^ 2} := by rfl

@[simp, grind =]
theorem mem_sqNatSet_iff {x : ℝ} : x ∈ SqNatSet ↔ ∃ n : ℕ, x = (n : ℝ) ^ 2 := Iff.rfl

/-- `SqNatSet` is a closed subset of `ℝ`. -/
theorem isClosed_sqNatSet : IsClosed SqNatSet := by
  refine IsSeqClosed.isClosed fun u x hu hlim ↦ ?_
  choose m hm using fun k ↦ mem_sqNatSet_iff.1 (hu k)
  obtain ⟨K, hK⟩ := eventually_atTop.1
    (hlim.eventually (gt_mem_nhds ((le_max_left x 0).trans_lt (lt_add_one (max x 0)))))
  let B : ℕ := Nat.ceil (max x 0 + 1)
  have hB_ge : max x 0 + 1 ≤ (B : ℝ) := Nat.le_ceil _
  have hm_lt (k : ℕ) (hk : K ≤ k) : m k < B := by
    by_contra! hge
    have h1 : (1 : ℝ) ≤ (B : ℝ) := by have := le_max_right x 0; linarith
    have hB_cast : (B : ℝ) ≤ (m k : ℝ) := Nat.cast_le.2 hge
    have hsq : (B : ℝ) ≤ (m k : ℝ) ^ 2 := by nlinarith
    linarith [hK k hk, hm k]
  let F : Finset ℝ := (Finset.range B).image fun n : ℕ ↦ (n : ℝ) ^ 2
  have hxF : x ∈ (F : Set ℝ) := F.finite_toSet.isClosed.mem_of_tendsto hlim
    (eventually_atTop.2 ⟨K, fun k hk ↦ Finset.mem_coe.2
      (hm k ▸ Finset.mem_image_of_mem _ (Finset.mem_range.2 (hm_lt k hk)))⟩)
  obtain ⟨n, _, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hxF)
  exact mem_sqNatSet_iff.2 ⟨n, rfl⟩

/-- Complete metric space instance on the closed subset `SqNatSet ⊆ ℝ`. -/
instance instCompleteSpaceSqNatSet : CompleteSpace SqNatSet :=
  isClosed_sqNatSet.isComplete.completeSpace_coe

/-- Continuous bounded weight `x ↦ 1 / (√x + 1)` on the complete metric space `SqNatSet`. -/
noncomputable def sqNatData (x : SqNatSet) : ℝ :=
  1 / (Real.sqrt x.1 + 1)

theorem sqNatData_def (x : SqNatSet) : sqNatData x = 1 / (Real.sqrt x.1 + 1) := by rfl

/-- `sqNatData` is continuous, positive, bounded above by `1`, and has greatest lower bound `0`,
yet violates `HasCriticalDecaySeq` and admits no solution to `G[u] = sqNatData` on the complete
metric space `SqNatSet`. -/
theorem not_exists_isRealSolution_zero_sqNat :
    IsClosed SqNatSet ∧ CompleteSpace SqNatSet ∧ Continuous sqNatData ∧
      LowerSemicontinuous sqNatData ∧ (∀ x, 0 < sqNatData x ∧ sqNatData x ≤ 1) ∧
      (∀ x, ∃ U ∈ 𝓝 x, ∃ M : ℝ, ∀ y ∈ U, sqNatData y ≤ M) ∧ IsGLB (range sqNatData) 0 ∧
      ¬ HasCriticalDecaySeq sqNatData ∧ ¬ ∃ u : SqNatSet → ℝ, IsRealSolution 0 sqNatData u := by
  have hcont : Continuous sqNatData :=
    continuous_const.div ((Real.continuous_sqrt.comp continuous_subtype_val).add continuous_const)
      fun x ↦ by have := Real.sqrt_nonneg x.1; positivity
  have hbds (x : SqNatSet) : 0 < sqNatData x ∧ sqNatData x ≤ 1 := by
    rw [sqNatData_def]; have h0 := Real.sqrt_nonneg x.1
    exact ⟨by positivity, div_le_one_of_le₀ (by linarith) (by positivity)⟩
  have hglb : IsGLB (range sqNatData) 0 := by
    refine ⟨by rintro _ ⟨x, rfl⟩; exact (hbds x).1.le, fun b hb ↦ ?_⟩
    by_contra! hb0
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / b)
    let xn : SqNatSet := ⟨(n : ℝ) ^ 2, mem_sqNatSet_iff.2 ⟨n, rfl⟩⟩
    have hval : sqNatData xn = 1 / ((n : ℝ) + 1) := by
      rw [sqNatData_def, Real.sqrt_sq (Nat.cast_nonneg n)]
    have hlt : sqNatData xn < b := by
      rw [hval, div_lt_iff₀ (by positivity), mul_comm]
      exact (div_lt_iff₀ hb0).1 (hn.trans (lt_add_one (n : ℝ)))
    linarith [hb (mem_range_self xn)]
  have hnotH : ¬ HasCriticalDecaySeq sqNatData := by
    intro hH
    obtain ⟨z, hz_enn, hz_lim⟩ := hasCriticalDecaySeq_iff.1 hH
    have hz_sum : Summable (fun k ↦ sqNatData (z k) * dist (z k) (z (k + 1))) := by
      refine summable_of_tsum_ofReal_ne_top (fun k ↦ mul_nonneg (hbds _).1.le dist_nonneg) ?_
      have heq : (∑' k, ENNReal.ofReal (sqNatData (z k) * dist (z k) (z (k + 1)))) =
          ∑' k, ENNReal.ofReal (sqNatData (z k)) * edist (z k) (z (k + 1)) := by
        congr 1 with k; rw [edist_dist, ENNReal.ofReal_mul (hbds _).1.le]
      exact heq ▸ hz_enn.ne
    obtain ⟨η, _, hanti, hη_lim, hη_sum, _⟩ :=
      exists_antitone_decay_path_le (fun x ↦ (hbds x).1.le) hz_lim hz_sum
    choose m hm using fun k ↦ mem_sqNatSet_iff.1 (η k).2
    have hη_val (k : ℕ) : sqNatData (η k) = 1 / ((m k : ℝ) + 1) := by
      rw [sqNatData_def, hm k, Real.sqrt_sq (Nat.cast_nonneg _)]
    have hm_mono (k : ℕ) : m k ≤ m (k + 1) := by
      have hle := hanti (Nat.le_succ k)
      simp only [Function.comp_apply, hη_val] at hle
      have hcast : ((m k : ℝ) + 1) ≤ (m (k + 1) : ℝ) + 1 :=
        (one_div_le_one_div (by positivity) (by positivity)).1 hle
      exact (Nat.cast_le (α := ℝ)).1 (by linarith)
    obtain ⟨K, hK⟩ := eventually_atTop.1
      (hη_sum.tendsto_atTop_zero.eventually (gt_mem_nhds zero_lt_one))
    have hm_const : ∀ k ≥ K, m k = m K := fun k hk ↦ by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
      induction d with
      | zero => rfl
      | succ d ih =>
        have hd : K ≤ K + d := Nat.le_add_right K d
        suffices m (K + d + 1) = m (K + d) by rw [Nat.add_succ, this, ih hd]
        rcases eq_or_lt_of_le (hm_mono (K + d)) with heq | hlt
        · exact heq.symm
        · exfalso
          have hstep := hK (K + d) hd
          have hm1 : (m (K + d) : ℝ) + 1 ≤ (m (K + d + 1) : ℝ) := by exact_mod_cast hlt
          have hdist : dist (η (K + d)) (η (K + d + 1)) =
              ((m (K + d + 1) : ℝ) + (m (K + d) : ℝ)) *
                ((m (K + d + 1) : ℝ) - (m (K + d) : ℝ)) := by
            rw [Subtype.dist_eq, Real.dist_eq, hm (K + d), hm (K + d + 1), abs_sub_comm,
              abs_of_nonneg (by nlinarith [Nat.cast_nonneg (α := ℝ) (m (K + d))])]
            ring
          have hge1 : 1 ≤ sqNatData (η (K + d)) * dist (η (K + d)) (η (K + d + 1)) := by
            rw [hη_val, hdist]
            have hq : 1 ≤ ((m (K + d + 1) : ℝ) + (m (K + d) : ℝ)) / ((m (K + d) : ℝ) + 1) :=
              (le_div_iff₀ (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) (m (K + d))])
            have hd1 : 1 ≤ (m (K + d + 1) : ℝ) - (m (K + d) : ℝ) := by linarith
            calc (1 : ℝ) = 1 * 1 := (mul_one 1).symm
              _ ≤ (((m (K + d + 1) : ℝ) + (m (K + d) : ℝ)) / ((m (K + d) : ℝ) + 1)) *
                    ((m (K + d + 1) : ℝ) - (m (K + d) : ℝ)) :=
                  mul_le_mul hq hd1 zero_le_one (by linarith)
              _ = (1 / ((m (K + d) : ℝ) + 1)) * (((m (K + d + 1) : ℝ) + (m (K + d) : ℝ)) *
                    ((m (K + d + 1) : ℝ) - (m (K + d) : ℝ))) := by ring
          linarith
    have hlim_const : Tendsto (sqNatData ∘ η) atTop (𝓝 (sqNatData (η K))) :=
      tendsto_const_nhds.congr' (eventually_atTop.2 ⟨K, fun k hk ↦ by
        simp only [Function.comp_apply, hη_val, hm_const k hk]⟩)
    linarith [(hbds (η K)).1, tendsto_nhds_unique hlim_const hη_lim]
  exact ⟨isClosed_sqNatSet, inferInstance, hcont, hcont.lowerSemicontinuous, hbds,
    fun _ ↦ ⟨univ, univ_mem, 1, fun y _ ↦ (hbds y).2⟩, hglb, hnotH,
    fun ⟨_, hu⟩ ↦ hnotH (hu.hasCriticalDecaySeq fun x ↦ (hbds x).1.le)⟩

end LocallyBoundedRealData

end Papers.arxiv_2410_00530
