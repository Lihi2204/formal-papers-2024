module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Broderius, Alastair Fletcher, "An
   analogue of Green's Functions for Quasiregular Maps", arXiv:2408.11256v1,
   https://arxiv.org/abs/2408.11256v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_11256.Equipotentials
public import PaperLib.Topology.JordanCurve.JordanDomainCover

import PaperLib.Analysis.CoronaCauchyBeltrami.GlobalStoilow
import PaperLib.Analysis.CoronaCauchyBeltrami.WirtingerCalculus
import PaperLib.Topology.Covering.Section
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Topology.Compactification.OnePoint.Sphere
import TauCeti.Analysis.Complex.Conformal.Biholomorph
import TauCeti.Analysis.Complex.Conformal.Jordan.Schoenflies
import TauCeti.Analysis.Complex.RiemannSurface.LocalNormalForm
import TauCeti.Geometry.Manifold.Instances.OnePoint.Basic
import TauCeti.Topology.Covering.Proper

/-!
# Riemann Sphere Extension and Local Power Structure of $H_{K,\theta,c}^m$

Formalizes the continuous proper extension `onePointQrQuadIterate` of $H_{K,\theta,c}^m$ to the
Riemann sphere $\mathbb{C}_\infty = \mathrm{OnePoint}\ \mathbb{C}$ fixing $\infty$, together with
the local power structure `IsLocalPowerAt (onePointQrQuadIterate K θ c m) ∞ (2 ^ m)` at $\infty$
used in the Riemann–Hurwitz analysis of Lemmas 4.5–4.6 (`\label{lem:mandel}`,
`\label{lem:notmandel}`) and Theorem 1.2 (`\label{thm:conn}`) of Broderius and Fletcher, *An
analogue of Green's functions for quasiregular maps* (`arXiv:2408.11256`), under standard Lean
axioms.

## Main declarations

- `onePointQrQuad` & `onePointQrQuadIterate`: continuous proper extensions of $H_{K,\theta,c}$ and
  $H_{K,\theta,c}^m$ to the Riemann sphere $\mathbb{C}_\infty = \mathrm{OnePoint}\ \mathbb{C}$,
  fixing $\infty$.
- `continuous_onePointQrQuadIterate`, `isProperMap_onePointQrQuadIterate`,
  `surjective_onePointQrQuadIterate`: topological and mapping properties on $\mathbb{C}_\infty$.
- `isLocalPowerAt_onePointQrQuadIterate_infty`: local degree $2^m$ at $\infty$ via Stoïlow
  factorization and removable singularity at $\infty$.
-/

public section

namespace Papers.arxiv_2408_11256

open Set Filter Topology Metric OnePoint TauCeti
open scoped Manifold

/-! ### 1. Riemann Sphere Extension and Local Power Structure of $H_{K,\theta,c}^m$ -/

/-- Extension of $H_{K,\theta,c}$ to the Riemann sphere $\mathbb{C}_\infty = \mathrm{OnePoint}\
\mathbb{C}$ fixing $\infty$. -/
@[expose] noncomputable def onePointQrQuad (K θ : ℝ) (c : ℂ) : OnePoint ℂ → OnePoint ℂ
  | ∞ => ∞
  | OnePoint.some z => OnePoint.some (qrQuad K θ c z)

/-- Extension of the $m$-fold iterate $H_{K,\theta,c}^m$ to $\mathbb{C}_\infty$ fixing $\infty$. -/
@[expose] noncomputable def onePointQrQuadIterate (K θ : ℝ) (c : ℂ) (m : ℕ) :
    OnePoint ℂ → OnePoint ℂ
  | ∞ => ∞
  | OnePoint.some z => OnePoint.some ((qrQuad K θ c)^[m] z)

@[simp] lemma onePointQrQuad_infty (K θ : ℝ) (c : ℂ) : onePointQrQuad K θ c ∞ = ∞ := rfl

@[simp] lemma onePointQrQuad_coe (K θ : ℝ) (c z : ℂ) :
    onePointQrQuad K θ c (z : OnePoint ℂ) = ((qrQuad K θ c z : ℂ) : OnePoint ℂ) := rfl

@[simp] lemma onePointQrQuadIterate_infty (K θ : ℝ) (c : ℂ) (m : ℕ) :
    onePointQrQuadIterate K θ c m ∞ = ∞ := rfl

@[simp] lemma onePointQrQuadIterate_coe (K θ : ℝ) (c : ℂ) (m : ℕ) (z : ℂ) :
    onePointQrQuadIterate K θ c m (z : OnePoint ℂ) =
      (((qrQuad K θ c)^[m] z : ℂ) : OnePoint ℂ) := rfl

lemma onePointQrQuadIterate_zero (K θ : ℝ) (c : ℂ) :
    onePointQrQuadIterate K θ c 0 = id := by
  ext x; induction x using OnePoint.rec <;> rfl

lemma onePointQrQuadIterate_succ (K θ : ℝ) (c : ℂ) (m : ℕ) (x : OnePoint ℂ) :
    onePointQrQuadIterate K θ c (m + 1) x =
      onePointQrQuad K θ c (onePointQrQuadIterate K θ c m x) := by
  induction x using OnePoint.rec with
  | infty => rfl
  | coe z => simp [Function.iterate_succ_apply']

/-- On `ℂ`, `coclosedCompact ℂ` coincides with `Bornology.cobounded ℂ`. -/
private lemma coclosedCompact_complex_eq_cobounded :
    coclosedCompact ℂ = Bornology.cobounded ℂ := by
  rw [coclosedCompact_eq_cocompact]
  exact le_antisymm
    ((Metric.hasBasis_cobounded_compl_closedBall (0 : ℂ)).ge_iff.mpr fun R _ ↦
      Filter.mem_cocompact.mpr ⟨Metric.closedBall 0 R, isCompact_closedBall 0 R, Subset.rfl⟩)
    (Filter.hasBasis_cocompact.ge_iff.mpr fun K hK ↦ by
      obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
      exact Filter.mem_of_superset
        ((Metric.hasBasis_cobounded_compl_closedBall (0 : ℂ)).mem_of_mem (i := R) trivial)
        (compl_subset_compl.mpr hR))

/-- Any continuous planar map tending to `∞` on `cobounded ℂ` extends continuously to `OnePoint ℂ`
fixing `∞`. -/
private lemma continuous_onePointMap {f : ℂ → ℂ} (hf_cont : Continuous f)
    (hf_cob : Tendsto (fun z : ℂ ↦ ‖f z‖) (Bornology.cobounded ℂ) atTop) :
    Continuous (OnePoint.rec ∞ (fun z ↦ OnePoint.some (f z)) : OnePoint ℂ → OnePoint ℂ) := by
  let F : OnePoint ℂ → OnePoint ℂ := OnePoint.rec ∞ (fun z ↦ OnePoint.some (f z))
  rw [continuous_iff_continuousAt]; intro x
  induction x using OnePoint.rec with
  | infty =>
    change Tendsto F (𝓝 ∞) (𝓝 ∞)
    rw [OnePoint.nhds_infty_eq, Filter.tendsto_sup]
    refine ⟨?_, le_sup_of_le_right (tendsto_pure_pure F ∞)⟩
    apply le_sup_of_le_left
    change Filter.map F (Filter.map OnePoint.some (coclosedCompact ℂ)) ≤
      Filter.map OnePoint.some (coclosedCompact ℂ)
    rw [Filter.map_map]
    have hcomp : F ∘ OnePoint.some = OnePoint.some ∘ f := funext fun _ ↦ rfl
    rw [hcomp, ← Filter.map_map]
    refine Filter.map_mono ?_
    change Tendsto f (coclosedCompact ℂ) (coclosedCompact ℂ)
    rw [coclosedCompact_complex_eq_cobounded, ← tendsto_norm_atTop_iff_cobounded]
    exact hf_cob
  | coe z =>
    have hcont : ContinuousAt (fun w : ℂ ↦ OnePoint.some (f w)) z :=
      OnePoint.continuous_coe.continuousAt.comp hf_cont.continuousAt
    exact (OnePoint.isOpenEmbedding_coe.continuousAt_iff).mp hcont

/-- Continuity of `onePointQrQuadIterate K θ c m` on $\mathbb{C}_\infty$. -/
theorem continuous_onePointQrQuadIterate {K : ℝ} (hK : 1 < K) (θ : ℝ) (c : ℂ) (m : ℕ) :
    Continuous (onePointQrQuadIterate K θ c m) := by
  have heq : onePointQrQuadIterate K θ c m =
      OnePoint.rec ∞ (fun z ↦ OnePoint.some ((qrQuad K θ c)^[m] z)) := by
    ext x; induction x using OnePoint.rec <;> rfl
  rw [heq]
  refine continuous_onePointMap ((continuous_qrQuad K θ c).iterate m) ?_
  have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
  refine tendsto_atTop_mono' (Bornology.cobounded ℂ) ?_
    (tendsto_norm_atTop_iff_cobounded.mpr tendsto_id)
  filter_upwards [(Metric.hasBasis_cobounded_compl_closedBall (0 : ℂ)).mem_of_mem
    (i := max (max ‖c‖ 2) 4) trivial] with z hz
  rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hz
  have hge := norm_iterate_qrQuad_ge hK θ c z hz.le m
  change ‖z‖ ≤ ‖(qrQuad K θ c)^[m] z‖
  nlinarith [norm_nonneg z]

/-- Properness of `onePointQrQuadIterate K θ c m` on $\mathbb{C}_\infty$. -/
theorem isProperMap_onePointQrQuadIterate {K : ℝ} (hK : 1 < K) (θ : ℝ) (c : ℂ) (m : ℕ) :
    IsProperMap (onePointQrQuadIterate K θ c m) :=
  (continuous_onePointQrQuadIterate hK θ c m).isProperMap

/-- Surjectivity of `onePointQrQuadIterate K θ c m` on $\mathbb{C}_\infty$. -/
theorem surjective_onePointQrQuadIterate {K : ℝ} (hK : 1 < K) (θ : ℝ) (c : ℂ) (m : ℕ) :
    Function.Surjective (onePointQrQuadIterate K θ c m) := by
  have hsurj : Function.Surjective (qrQuad K θ c) := by
    intro w; obtain ⟨u, hu⟩ := IsAlgClosed.isSquare (w - c)
    refine ⟨(stretchHomeomorph (zero_lt_one.trans hK) θ).symm u, ?_⟩
    rw [qrQuad_apply, quadPoly_apply, stretchHomeomorph_symm_apply,
      stretchMap_stretchMap_inv (zero_lt_one.trans hK).ne', sq, ← hu, sub_add_cancel]
  intro y
  induction y using OnePoint.rec with
  | infty => exact ⟨∞, rfl⟩
  | coe w =>
    obtain ⟨z, rfl⟩ := hsurj.iterate m w
    exact ⟨(z : OnePoint ℂ), rfl⟩

/-- Away from $0$, $H_{K,\theta,c}$ is a local homeomorphism (`IsLocalHomeomorphOn`). -/
private lemma isLocalHomeomorphOn_qrQuad_compl_zero {K : ℝ} (hK : 1 < K) (θ : ℝ) (c : ℂ) :
    IsLocalHomeomorphOn (qrQuad K θ c) ({(0 : ℂ)} : Set ℂ)ᶜ := by
  have hsq_loc : IsLocalHomeomorphOn (fun u : ℂ ↦ u ^ 2 + c) ({(0 : ℂ)} : Set ℂ)ᶜ := by
    intro u hu
    have hu0 : u ≠ 0 := hu
    let U : Set ℂ := {w : ℂ | 0 < (w / u).re}
    have hU_open : IsOpen U :=
      isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_id.div_const u))
    have hu_U : u ∈ U := by simp [U, hu0]
    have hU_inj : InjOn (fun w : ℂ ↦ w ^ 2 + c) U := by
      intro w₁ hw₁ w₂ hw₂ heq
      have hsq : w₁ ^ 2 = w₂ ^ 2 := by linear_combination heq
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h1 | h2
      · exact h1
      · exfalso
        have h1 : 0 < (w₁ / u).re := hw₁
        have h2' : 0 < (w₂ / u).re := hw₂
        rw [h2, neg_div, Complex.neg_re] at h1
        linarith
    have hdiff : DifferentiableOn ℂ (fun w : ℂ ↦ w ^ 2 + c) U :=
      ((differentiable_pow 2).add_const c).differentiableOn
    exact ⟨hdiff.toOpenPartialHomeomorph hU_open hU_inj,
      ⟨(hdiff.toOpenPartialHomeomorph_source hU_open hU_inj).symm ▸ hu_U,
        (hdiff.toOpenPartialHomeomorph_coe hU_open hU_inj).symm⟩⟩
  intro z hz
  have hstretch_ne : stretchHomeomorph (zero_lt_one.trans hK) θ z ≠ 0 := by
    intro h0
    apply hz
    apply (stretchHomeomorph (zero_lt_one.trans hK) θ).injective
    rw [h0, stretchHomeomorph_apply, stretchMap_apply]
    simp
  obtain ⟨e, he_src, he_eq⟩ := hsq_loc _ hstretch_ne
  refine ⟨(stretchHomeomorph (zero_lt_one.trans hK) θ).transOpenPartialHomeomorph e, he_src, ?_⟩
  ext w
  simp only [Homeomorph.transOpenPartialHomeomorph_apply, qrQuad_apply, quadPoly_apply]
  exact congrFun he_eq (stretchMap K θ w)

/-- At $0$, $H_{K,\theta,c}$ is locally a quadratic power map
(`IsLocalPowerAt (qrQuad K θ c) 0 2`). -/
private lemma isLocalPowerAt_qrQuad_zero {K : ℝ} (hK : 1 < K) (θ : ℝ) (c : ℂ) :
    IsLocalPowerAt (qrQuad K θ c) 0 2 := by
  rw [isLocalPowerAt_iff]
  refine ⟨(stretchHomeomorph (zero_lt_one.trans hK) θ).toOpenPartialHomeomorph,
    (Homeomorph.subRight c).toOpenPartialHomeomorph, trivial, fun _ _ ↦ trivial, ?_, ?_, ?_⟩
  · simp [stretchMap_apply]
  · simp [qrQuad_apply, quadPoly_apply, stretchMap_apply]
  · intro u _
    simp only [Homeomorph.toOpenPartialHomeomorph_apply,
      Homeomorph.toOpenPartialHomeomorph_symm_apply, Homeomorph.subRight_apply, qrQuad_apply,
      quadPoly_apply, stretchHomeomorph_symm_apply,
      stretchMap_stretchMap_inv (zero_lt_one.trans hK).ne', add_sub_cancel_right]

/-- Conjugating `IsLocalPowerAt` on the right by an `OpenPartialHomeomorph` on the source. -/
private lemma isLocalPowerAt_comp_openPartialHomeomorph {W X Y : Type*}
    [TopologicalSpace W] [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} {e : ℕ} (χ' : OpenPartialHomeomorph W X) {w : W}
    (hw : w ∈ χ'.source) (hf : IsLocalPowerAt f (χ' w) e) :
    IsLocalPowerAt (f ∘ χ') w e := by
  rw [isLocalPowerAt_iff] at hf ⊢
  obtain ⟨φ, ψ, hxφ, hmaps, hφx, hψfx, hpow⟩ := hf
  refine ⟨χ'.trans φ, ψ, ⟨hw, hxφ⟩, fun _ ⟨_, hw'φ⟩ ↦ hmaps hw'φ, ?_, hψfx, ?_⟩
  · simp [OpenPartialHomeomorph.trans_apply, hφx]
  · intro u hu
    have hu_mem : u ∈ φ.target ∩ φ.symm ⁻¹' χ'.target := hu
    change ψ (f (χ' (χ'.symm (φ.symm u)))) = u ^ e
    rw [χ'.right_inv hu_mem.2]
    exact hpow u hu_mem.1

/-- Conjugating `IsLocalPowerAt` on the left by an `OpenPartialHomeomorph` on the target. -/
private lemma isLocalPowerAt_of_openPartialHomeomorph_comp {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {f : X → Y} {x : X} {e : ℕ} (hf : IsLocalPowerAt f x e)
    (χ : OpenPartialHomeomorph Y Z) (hy : f x ∈ χ.source) :
    IsLocalPowerAt (χ ∘ f) x e := by
  rw [isLocalPowerAt_iff] at hf ⊢
  obtain ⟨φ, ψ, hxφ, hmaps, hφx, hψfx, hpow⟩ := hf
  have hf_eq : ∀ z ∈ φ.source, f z = ψ.symm ((φ z) ^ e) := fun z hz ↦ by
    have h1 := hpow (φ z) (φ.map_source hz)
    rw [φ.left_inv hz] at h1
    rw [← h1, ψ.left_inv (hmaps hz)]
  have hf_cont : ContinuousOn f φ.source := by
    refine ContinuousOn.congr ?_ hf_eq
    exact ψ.symm.continuousOn.comp
      ((continuous_pow e).continuousOn.comp φ.continuousOn (mapsTo_univ _ _))
      fun z hz ↦ by
        have h1 := hpow (φ z) (φ.map_source hz)
        rw [φ.left_inv hz] at h1
        exact h1 ▸ ψ.map_source (hmaps hz)
  let U : Set X := φ.source ∩ f ⁻¹' χ.source
  have hU_open : IsOpen U := hf_cont.isOpen_inter_preimage φ.open_source χ.open_source
  let φ' : OpenPartialHomeomorph X ℂ := φ.restr U
  have hφ'_src : φ'.source = U := by
    rw [OpenPartialHomeomorph.restr_source, hU_open.interior_eq]
    exact inter_eq_right.mpr inter_subset_left
  refine ⟨φ', χ.symm.trans ψ, hφ'_src ▸ ⟨hxφ, hy⟩, ?_, ?_, ?_, ?_⟩
  · rintro z hz
    rw [hφ'_src] at hz
    simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      mem_inter_iff, mem_preimage, Function.comp_apply, χ.left_inv hz.2]
    exact ⟨χ.map_source hz.2, hmaps hz.1⟩
  · simp [φ', hφx]
  · simp [OpenPartialHomeomorph.trans_apply, χ.left_inv hy, hψfx]
  · intro u hu
    rw [OpenPartialHomeomorph.restr_target, hU_open.interior_eq] at hu
    have hzU : φ.symm u ∈ U := hu.2
    simp only [φ', OpenPartialHomeomorph.restr_symm_apply, Function.comp_apply,
      OpenPartialHomeomorph.trans_apply, χ.left_inv hzU.2]
    exact hpow u hu.1

/-- Smoothness of the $m$-fold iterate $H_{K,\theta,c}^m$. -/
private lemma contDiff_iterate_qrQuad (K θ : ℝ) (c : ℂ) (m : ℕ) :
    ContDiff ℝ ⊤ ((qrQuad K θ c)^[m]) := by
  induction m with
  | zero => exact contDiff_id
  | succ m ih => exact Function.iterate_succ' (qrQuad K θ c) m ▸ (contDiff_qrQuad K θ c).comp ih

/-- Pointwise Wirtinger distortion bound for the $m$-th iterate $H_{K,\theta,c}^m$. -/
private lemma norm_planarWirtingerDerivBar_iterate_le {K : ℝ} (hK : 1 ≤ K) (θ : ℝ) (c : ℂ)
    (m : ℕ) (z : ℂ) :
    ‖Complex.planarWirtingerDerivBar ((qrQuad K θ c)^[m]) z‖ ≤
      Complex.beltramiEccentricity (K ^ m) *
        ‖Complex.planarWirtingerDeriv ((qrQuad K θ c)^[m]) z‖ := by
  induction m with
  | zero =>
    simp [Complex.beltramiEccentricity_def]
  | succ m ih =>
    have hK_pos : 0 < K := zero_lt_one.trans_le hK
    have hKm : 1 ≤ K ^ m := one_le_pow₀ hK
    have hKm_pos : 0 < K ^ m := zero_lt_one.trans_le hKm
    let g := qrQuad K θ c
    let F := (qrQuad K θ c)^[m]
    have hg_diff : DifferentiableAt ℝ g (F z) :=
      ((contDiff_qrQuad K θ c).differentiable (by simp)) (F z)
    have hF_diff : DifferentiableAt ℝ F z :=
      ((contDiff_iterate_qrQuad K θ c m).differentiable (by simp)) z
    have hstep : (qrQuad K θ c)^[m + 1] = g ∘ F := Function.iterate_succ' (qrQuad K θ c) m
    rw [hstep, Complex.planarWirtingerDerivBar_comp hg_diff hF_diff,
      Complex.planarWirtingerDeriv_comp hg_diff hF_diff]
    set dzg := Complex.planarWirtingerDeriv g (F z)
    set dbzg := Complex.planarWirtingerDerivBar g (F z)
    set dzF := Complex.planarWirtingerDeriv F z
    set dbzF := Complex.planarWirtingerDerivBar F z
    set k₁ := Complex.beltramiEccentricity K
    set k₂ := Complex.beltramiEccentricity (K ^ m)
    have hk₁_eq : k₁ = (K - 1) / (K + 1) := Complex.beltramiEccentricity_def K
    have hk₂_eq : k₂ = (K ^ m - 1) / (K ^ m + 1) := Complex.beltramiEccentricity_def (K ^ m)
    have hk₁_nonneg : 0 ≤ k₁ := by rw [hk₁_eq]; exact div_nonneg (sub_nonneg.mpr hK) (by linarith)
    have hk₂_nonneg : 0 ≤ k₂ := by
      rw [hk₂_eq]; exact div_nonneg (sub_nonneg.mpr hKm) (by linarith)
    have hk₁_lt_one : k₁ < 1 := by
      rw [hk₁_eq, div_lt_one (by linarith)]; linarith
    have hk₂_lt_one : k₂ < 1 := by
      rw [hk₂_eq, div_lt_one (by linarith)]; linarith
    have hg_eq : ‖dbzg‖ = k₁ * ‖dzg‖ := by
      dsimp [dbzg, dzg, g, k₁]
      rw [planarWirtingerDerivBar_qrQuad, planarWirtingerDeriv_qrQuad,
        Complex.beltramiEccentricity_def]
      simp only [norm_mul, Complex.norm_exp,
        show (2 * Complex.I * (θ : ℂ)).re = 0 by simp, Real.exp_zero, one_mul,
        Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by linarith : 0 ≤ (K - 1) / 2),
        abs_of_pos (by linarith : 0 < (K + 1) / 2)]
      field_simp [show K + 1 ≠ 0 by linarith]
    have h_ecc_id : Complex.beltramiEccentricity (K ^ (m + 1)) * (1 + k₁ * k₂) = k₁ + k₂ := by
      rw [Complex.beltramiEccentricity_def, hk₁_eq, hk₂_eq, pow_succ]
      set P := K ^ m
      field_simp [show K + 1 ≠ 0 by linarith, show P + 1 ≠ 0 by positivity,
        show P * K + 1 ≠ 0 by positivity]
      ring
    have hecc_succ_nn : 0 ≤ Complex.beltramiEccentricity (K ^ (m + 1)) := by
      rw [Complex.beltramiEccentricity_def]
      exact div_nonneg (sub_nonneg.mpr (one_le_pow₀ hK)) (by positivity)
    by_cases hdzg0 : dzg = 0
    · have hdbzg0 : dbzg = 0 := norm_le_zero_iff.mp (by rw [hg_eq, hdzg0, norm_zero, mul_zero])
      simp [hdzg0, hdbzg0]
    by_cases hdzF0 : dzF = 0
    · have hdbzF0 : dbzF = 0 := norm_le_zero_iff.mp (by
        have hle : ‖dbzF‖ ≤ k₂ * ‖dzF‖ := ih
        rwa [hdzF0, norm_zero, mul_zero] at hle)
      simp [hdzF0, hdbzF0]
    set u : ℂ := dbzg / dzg
    set v : ℂ := dbzF / starRingEnd ℂ dzF
    have hu_norm : ‖u‖ = k₁ := by
      rw [norm_div, hg_eq, mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hdzg0)]
    have hv_norm : ‖v‖ ≤ k₂ := by
      rw [norm_div, Complex.norm_conj, div_le_iff₀ (norm_pos_iff.mpr hdzF0)]
      exact ih
    have hv_nn : 0 ≤ ‖v‖ := norm_nonneg v
    have hmob : (1 + k₁ * k₂) ^ 2 * Complex.normSq (u + v) ≤
        (k₁ + k₂) ^ 2 * Complex.normSq (1 + u * starRingEnd ℂ v) := by
      have hid : Complex.normSq (1 + u * starRingEnd ℂ v) - Complex.normSq (u + v) =
          (1 - Complex.normSq u) * (1 - Complex.normSq v) := by
        simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
          Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im]
        ring
      have hnsq_u : Complex.normSq u = k₁ ^ 2 := by
        rw [Complex.normSq_eq_norm_sq, hu_norm]
      have hnsq_v : Complex.normSq v ≤ k₂ ^ 2 := by
        rw [Complex.normSq_eq_norm_sq]
        nlinarith
      rw [hnsq_u] at hid
      have hk1_sq : 0 < 1 - k₁ ^ 2 := by nlinarith
      have hk2_sq : 0 < 1 - k₂ ^ 2 := by nlinarith
      have h1 : 0 < (1 - k₁ ^ 2) * (1 - k₂ ^ 2) := mul_pos hk1_sq hk2_sq
      have h2 : 0 ≤ Complex.normSq (u + v) := Complex.normSq_nonneg _
      have h3 : (1 - k₁ ^ 2) * (1 - k₂ ^ 2) ≤ (1 - k₁ ^ 2) * (1 - Complex.normSq v) :=
        mul_le_mul_of_nonneg_left (by linarith) hk1_sq.le
      have hnsq_pos : 0 < Complex.normSq (1 + u * starRingEnd ℂ v) := by linarith
      have h1uv_le : Complex.normSq (1 + u * starRingEnd ℂ v) ≤ (1 + k₁ * k₂) ^ 2 := by
        rw [Complex.normSq_eq_norm_sq]
        have htri : ‖1 + u * starRingEnd ℂ v‖ ≤ 1 + k₁ * k₂ := by
          calc ‖1 + u * starRingEnd ℂ v‖
            _ ≤ ‖(1 : ℂ)‖ + ‖u * starRingEnd ℂ v‖ := norm_add_le _ _
            _ = 1 + ‖u‖ * ‖v‖ := by simp
            _ ≤ 1 + k₁ * k₂ := by rw [hu_norm]; gcongr
        nlinarith [norm_nonneg (1 + u * starRingEnd ℂ v)]
      have h_id_alg : (1 + k₁ * k₂) ^ 2 - (k₁ + k₂) ^ 2 = (1 - k₁ ^ 2) * (1 - k₂ ^ 2) := by ring
      nlinarith
    have hmob_norm : (1 + k₁ * k₂) * ‖u + v‖ ≤ (k₁ + k₂) * ‖1 + u * starRingEnd ℂ v‖ := by
      have hsq : ((1 + k₁ * k₂) * ‖u + v‖) ^ 2 ≤ ((k₁ + k₂) * ‖1 + u * starRingEnd ℂ v‖) ^ 2 := by
        rw [mul_pow, mul_pow, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
        exact hmob
      have hmul_nn1 : 0 ≤ (1 + k₁ * k₂) * ‖u + v‖ := by positivity
      have hmul_nn2 : 0 ≤ (k₁ + k₂) * ‖1 + u * starRingEnd ℂ v‖ := by positivity
      nlinarith
    have hnum_eq : dzg * dbzF + dbzg * starRingEnd ℂ dzF =
        (dzg * starRingEnd ℂ dzF) * (u + v) := by
      dsimp [u, v]
      field_simp [hdzg0, hdzF0, star_ne_zero.mpr hdzF0]
      ring
    have hden_eq : dzg * dzF + dbzg * starRingEnd ℂ dbzF =
        (dzg * dzF) * (1 + u * starRingEnd ℂ v) := by
      dsimp [u, v]
      rw [map_div₀, RingHomCompTriple.comp_apply, RingHom.id_apply]
      field_simp [hdzg0, hdzF0]
    have h_one_add_pos : 0 < 1 + k₁ * k₂ := by nlinarith
    rw [hnum_eq, hden_eq, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_conj]
    calc (‖dzg‖ * ‖dzF‖) * ‖u + v‖
      _ = (‖dzg‖ * ‖dzF‖) * (((1 + k₁ * k₂) * ‖u + v‖) / (1 + k₁ * k₂)) := by
          field_simp [h_one_add_pos.ne']
      _ ≤ (‖dzg‖ * ‖dzF‖) * (((k₁ + k₂) * ‖1 + u * starRingEnd ℂ v‖) / (1 + k₁ * k₂)) := by
          gcongr
      _ = Complex.beltramiEccentricity (K ^ (m + 1)) *
            ((‖dzg‖ * ‖dzF‖) * ‖1 + u * starRingEnd ℂ v‖) := by
          rw [← h_ecc_id]
          field_simp [h_one_add_pos.ne']

/-- For $m \ge 0$ and $K \ge 1$, the $m$-th iterate $H_{K,\theta,c}^m$ is $K^m$-quasiregular on
$\mathbb{C}$. -/
lemma isKQuasiregularOn_iterate_qrQuad {K : ℝ} (hK : 1 < K) (θ : ℝ) (c : ℂ) (m : ℕ) :
    Complex.IsKQuasiregularOn (K ^ m) ((qrQuad K θ c)^[m]) Set.univ := by
  have hKm : 1 ≤ K ^ m := one_le_pow₀ hK.le
  have hcd : ContDiff ℝ ⊤ ((qrQuad K θ c)^[m]) := contDiff_iterate_qrQuad K θ c m
  refine ⟨hKm, hcd.continuous.continuousOn,
    Complex.isACLOn_of_contDiffOn (hcd.of_le le_top).contDiffOn,
    ((continuous_norm.comp ((hcd.of_le le_top).continuous_fderiv one_ne_zero)).pow 2
      ).locallyIntegrable.locallyIntegrableOn _,
    Eventually.of_forall fun z ↦ (hcd.differentiable (by simp)) z,
    Eventually.of_forall fun z ↦ ?_,
    Eventually.of_forall fun z ↦ norm_planarWirtingerDerivBar_iterate_le hK.le θ c m z⟩
  rw [Complex.complexJacobian_apply]
  have hbel := norm_planarWirtingerDerivBar_iterate_le hK.le θ c m z
  have hKm_sub : 0 ≤ K ^ m - 1 := sub_nonneg.mpr hKm
  have hKm_add : 0 < K ^ m + 1 := by linarith
  have hk_lt : Complex.beltramiEccentricity (K ^ m) < 1 := by
    rw [Complex.beltramiEccentricity_def, div_lt_one hKm_add]
    linarith
  have hk_nonneg : 0 ≤ Complex.beltramiEccentricity (K ^ m) := by
    rw [Complex.beltramiEccentricity_def]
    exact div_nonneg hKm_sub hKm_add.le
  have hk_sq : Complex.beltramiEccentricity (K ^ m) ^ 2 < 1 := by nlinarith
  have hdz_nn : 0 ≤ ‖Complex.planarWirtingerDeriv ((qrQuad K θ c)^[m]) z‖ := norm_nonneg _
  have hdbz_nn : 0 ≤ ‖Complex.planarWirtingerDerivBar ((qrQuad K θ c)^[m]) z‖ := norm_nonneg _
  nlinarith

/-- Any homeomorphism `h : ℂ ≃ₜ ℂ` tends to `∞` along `Bornology.cobounded ℂ`. -/
private lemma tendsto_norm_homeomorph_cobounded (h : ℂ ≃ₜ ℂ) :
    Tendsto (fun z : ℂ ↦ ‖h z‖) (Bornology.cobounded ℂ) atTop := by
  rw [Filter.tendsto_atTop]
  intro R
  obtain ⟨B, hB⟩ := (h.isProperMap.isCompact_preimage
    (isCompact_closedBall (0 : ℂ) (max R 0))).isBounded.subset_closedBall 0
  filter_upwards [(Metric.hasBasis_cobounded_compl_closedBall (0 : ℂ)).mem_of_mem
    (i := max B 0) trivial] with z hz
  rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hz
  by_contra hlt
  push Not at hlt
  have hmem : z ∈ h ⁻¹' Metric.closedBall (0 : ℂ) (max R 0) := by
    rw [mem_preimage, Metric.mem_closedBall, dist_zero_right]
    exact hlt.le.trans (le_max_left R 0)
  have hle := hB hmem
  rw [Metric.mem_closedBall, dist_zero_right] at hle
  linarith [le_max_left B 0]

/-- Extend a homeomorphism `h : ℂ ≃ₜ ℂ` to `OnePoint ℂ ≃ₜ OnePoint ℂ` fixing `∞`. -/
private noncomputable def onePointHomeomorphOfHomeomorph (h : ℂ ≃ₜ ℂ) :
    OnePoint ℂ ≃ₜ OnePoint ℂ where
  toFun := OnePoint.rec ∞ fun z ↦ OnePoint.some (h z)
  invFun := OnePoint.rec ∞ fun w ↦ OnePoint.some (h.symm w)
  left_inv x := by
    induction x using OnePoint.rec with
    | infty => rfl
    | coe z =>
      change OnePoint.some (h.symm (h z)) = OnePoint.some z
      rw [h.symm_apply_apply]
  right_inv y := by
    induction y using OnePoint.rec with
    | infty => rfl
    | coe w =>
      change OnePoint.some (h (h.symm w)) = OnePoint.some w
      rw [h.apply_symm_apply]
  continuous_toFun := continuous_onePointMap h.continuous (tendsto_norm_homeomorph_cobounded h)
  continuous_invFun := continuous_onePointMap h.symm.continuous
    (tendsto_norm_homeomorph_cobounded h.symm)

/-- At $\infty \in \mathbb{C}_\infty$, $H_{K,\theta,c}^m$ ($m \ge 1$) is locally a complex power map
`w ↦ w ^ (2 ^ m)` (`IsLocalPowerAt (onePointQrQuadIterate K θ c m) ∞ (2 ^ m)`). -/
theorem isLocalPowerAt_onePointQrQuadIterate_infty {K : ℝ} (hK : 1 < K) (θ : ℝ) (c : ℂ)
    {m : ℕ} (hm : 1 ≤ m) :
    IsLocalPowerAt (onePointQrQuadIterate K θ c m) ∞ (2 ^ m) := by
  have hKm : 1 ≤ K ^ m := one_le_pow₀ hK.le
  obtain ⟨h, g, _, hg_diff, hfg⟩ :=
    Complex.stoilow_decomposition hKm (isKQuasiregularOn_iterate_qrQuad hK θ c m)
  let h_inf : OnePoint ℂ ≃ₜ OnePoint ℂ := onePointHomeomorphOfHomeomorph h
  let g_inf : OnePoint ℂ → OnePoint ℂ := OnePoint.rec ∞ fun u ↦ OnePoint.some (g u)
  have hg_tend_infty : Tendsto (fun u : ℂ ↦ ‖g u‖) (Bornology.cobounded ℂ) atTop := by
    have h1 : Tendsto (fun z : ℂ ↦ ‖(qrQuad K θ c)^[m] z‖) (Bornology.cobounded ℂ) atTop := by
      have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
      refine tendsto_atTop_mono' (Bornology.cobounded ℂ) ?_
        (tendsto_norm_atTop_iff_cobounded.mpr tendsto_id)
      filter_upwards [(Metric.hasBasis_cobounded_compl_closedBall (0 : ℂ)).mem_of_mem
        (i := max (max ‖c‖ 2) 4) trivial] with z hz
      rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hz
      have hge := norm_iterate_qrQuad_ge hK θ c z hz.le m
      change ‖z‖ ≤ ‖(qrQuad K θ c)^[m] z‖
      nlinarith [norm_nonneg z]
    have hcomp := h1.comp
      (tendsto_norm_atTop_iff_cobounded.mp (tendsto_norm_homeomorph_cobounded h.symm))
    refine hcomp.congr fun u ↦ ?_
    dsimp [Function.comp]
    rw [hfg (h.symm u), h.apply_symm_apply]
  have hcomp_eq : onePointQrQuadIterate K θ c m = g_inf ∘ h_inf := by
    ext x; induction x using OnePoint.rec with
    | infty => rfl
    | coe z => exact congrArg OnePoint.some (hfg z)
  rw [hcomp_eq]
  have hh_infty : h_inf ∞ = ∞ := rfl
  suffices hg_pow : IsLocalPowerAt g_inf (h_inf ∞) (2 ^ m) from hg_pow.comp_homeomorph h_inf
  rw [hh_infty]
  obtain ⟨R₀, hR₀_pos, hR₀_sub⟩ : ∃ R₀ > 0, ∀ u : ℂ, R₀ < ‖u‖ → 1 < ‖g u‖ := by
    have hev := hg_tend_infty (Filter.Ioi_mem_atTop 1)
    rw [← coclosedCompact_complex_eq_cobounded, coclosedCompact_eq_cocompact] at hev
    obtain ⟨K_c, hK_c, hK_sub⟩ := Filter.mem_cocompact.mp hev
    obtain ⟨R₁, hR₁⟩ := hK_c.isBounded.subset_closedBall 0
    refine ⟨max R₁ 0 + 1, by positivity, fun u hu ↦ hK_sub ?_⟩
    intro huK
    have hle := hR₁ huK; rw [Metric.mem_closedBall, dist_zero_right] at hle
    linarith [le_max_left R₁ 0]
  let r₀ : ℝ := R₀⁻¹
  have hr₀_pos : 0 < r₀ := inv_pos.mpr hR₀_pos
  let G : ℂ → ℂ := fun w ↦ if w = 0 then 0 else (g w⁻¹)⁻¹
  have hG_diff_punct : DifferentiableOn ℂ G (Metric.ball (0 : ℂ) r₀ \ {0}) := by
    intro w ⟨hw_ball, hw0⟩
    have hw_ne : w ≠ 0 := hw0
    have hnorm_inv : R₀ < ‖w⁻¹‖ := by
      rw [Metric.mem_ball, dist_zero_right] at hw_ball
      rw [norm_inv]; exact (lt_inv_comm₀ (norm_pos_iff.mpr hw_ne) hR₀_pos).mp hw_ball
    have hg_ne : g w⁻¹ ≠ 0 := by
      intro h0; have := hR₀_sub w⁻¹ hnorm_inv; rw [h0, norm_zero] at this; linarith
    have hev : G =ᶠ[𝓝 w] fun u : ℂ ↦ (g u⁻¹)⁻¹ := by
      filter_upwards [isOpen_ne.mem_nhds hw_ne] with u hu; simp [G, hu]
    exact (((hg_diff.differentiableAt.comp w
      (differentiableAt_inv hw_ne)).inv hg_ne).congr_of_eventuallyEq hev).differentiableWithinAt
  have hG_bdd : BddAbove (norm ∘ G '' (Metric.ball (0 : ℂ) r₀ \ {0})) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨w, ⟨hw_ball, hw0⟩, rfl⟩
    have hw_ne : w ≠ 0 := hw0
    have hnorm_inv : R₀ < ‖w⁻¹‖ := by
      rw [Metric.mem_ball, dist_zero_right] at hw_ball
      rw [norm_inv]; exact (lt_inv_comm₀ (norm_pos_iff.mpr hw_ne) hR₀_pos).mp hw_ball
    simp only [Function.comp_apply, G, hw_ne, ↓reduceIte, norm_inv]
    exact inv_le_one_of_one_le₀ (hR₀_sub w⁻¹ hnorm_inv).le
  have hG_tend0 : Tendsto G (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨Rε, hRε_pos, hRε_sub⟩ : ∃ Rε > 0, ∀ u : ℂ, Rε < ‖u‖ → ε⁻¹ < ‖g u‖ := by
      have hev := hg_tend_infty (Filter.Ioi_mem_atTop ε⁻¹)
      rw [← coclosedCompact_complex_eq_cobounded, coclosedCompact_eq_cocompact] at hev
      obtain ⟨K_c, hK_c, hK_sub⟩ := Filter.mem_cocompact.mp hev
      obtain ⟨R₁, hR₁⟩ := hK_c.isBounded.subset_closedBall 0
      refine ⟨max R₁ 0 + 1, by positivity, fun u hu ↦ hK_sub ?_⟩
      intro huK
      have hle := hR₁ huK; rw [Metric.mem_closedBall, dist_zero_right] at hle
      linarith [le_max_left R₁ 0]
    refine ⟨Rε⁻¹, inv_pos.mpr hRε_pos, fun w hw0 hdist ↦ ?_⟩
    rw [dist_zero_right] at hdist ⊢
    have hnorm_inv : Rε < ‖w⁻¹‖ := by
      rw [norm_inv]; exact (lt_inv_comm₀ (norm_pos_iff.mpr hw0) hRε_pos).mp hdist
    have hw_ne : w ≠ 0 := hw0
    have hgw_pos : 0 < ‖g w⁻¹‖ := by
      have := hRε_sub w⁻¹ hnorm_inv
      linarith [inv_pos.mpr hε]
    dsimp [G]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hw_ne, norm_inv]
    exact (inv_lt_comm₀ hε hgw_pos).mp (hRε_sub w⁻¹ hnorm_inv)
  have hG_diff_ball : DifferentiableOn ℂ G (Metric.ball (0 : ℂ) r₀) := by
    have hupd := Complex.differentiableOn_update_limUnder_of_bddAbove
      (Metric.ball_mem_nhds 0 hr₀_pos) hG_diff_punct hG_bdd
    have heq_upd : Function.update G 0 (limUnder (𝓝[≠] (0 : ℂ)) G) = G := by
      ext w; by_cases hw : w = 0 <;> simp [hw, hG_tend0.limUnder_eq, G]
    rwa [heq_upd] at hupd
  have hg_inf_cont : Continuous g_inf := continuous_onePointMap hg_diff.continuous hg_tend_infty
  have hg_inf_mdiff : ∀ᶠ x in 𝓝 (∞ : OnePoint ℂ), MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g_inf x := by
    have hnhds : OnePoint.some '' {u : ℂ | R₀ < ‖u‖} ∪ {∞} ∈ 𝓝 (∞ : OnePoint ℂ) := by
      rw [OnePoint.nhds_infty_eq, Filter.mem_sup]
      refine ⟨Filter.mem_map.mpr ?_, by simp⟩
      rw [coclosedCompact_complex_eq_cobounded]
      filter_upwards [(Metric.hasBasis_cobounded_compl_closedBall (0 : ℂ)).mem_of_mem
        (i := R₀) trivial] with u hu
      rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hu
      exact Or.inl ⟨u, hu, rfl⟩
    filter_upwards [hnhds] with x hx
    rcases hx with ⟨u, hu, rfl⟩ | rfl
    · have hgu_ne : g_inf (u : OnePoint ℂ) ≠ ∞ := OnePoint.coe_ne_infty (g u)
      rw [OnePoint.mdifferentiableAt_iff_of_ne_infty hgu_ne]
      refine ⟨hg_inf_cont.continuousAt, ?_⟩
      have hev : (OnePoint.affineChart ∘ g_inf) =ᶠ[𝓝 (u : OnePoint ℂ)]
          (g ∘ OnePoint.affineChart) := by
        filter_upwards [OnePoint.isOpenEmbedding_coe.isOpen_range.mem_nhds ⟨u, rfl⟩] with
          y ⟨w, hw_eq⟩
        subst hw_eq
        change OnePoint.affineChart (OnePoint.some (g w)) =
          g (OnePoint.affineChart (OnePoint.some w))
        rw [OnePoint.affineChart_coe, OnePoint.affineChart_coe]
      have hg_at : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g (OnePoint.affineChart (u : OnePoint ℂ)) := by
        rw [OnePoint.affineChart_coe]
        exact hg_diff.differentiableAt.mdifferentiableAt
      have haff_at : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
          (OnePoint.affineChart : OpenPartialHomeomorph (OnePoint ℂ) ℂ) (u : OnePoint ℂ) :=
        mdifferentiableAt_atlas (I := 𝓘(ℂ)) (OnePoint.mem_atlas_iff.mpr (Or.inl rfl))
          (by simp [OnePoint.affineChart_source])
      exact (hg_at.comp (u : OnePoint ℂ) haff_at).congr_of_eventuallyEq hev
    · rw [OnePoint.mdifferentiableAt_iff_of_eq_infty rfl]
      refine ⟨hg_inf_cont.continuousAt, ?_⟩
      have hev : (OnePoint.invChart ∘ g_inf) =ᶠ[𝓝 (∞ : OnePoint ℂ)] (G ∘ OnePoint.invChart) := by
        filter_upwards [hnhds] with y hy
        rcases hy with ⟨u, hu, rfl⟩ | rfl
        · have hu_gt : R₀ < ‖u‖ := hu
          have hu0 : u ≠ 0 := by intro h0; subst h0; simp at hu_gt; linarith
          change OnePoint.invChart (OnePoint.some (g u)) = G (OnePoint.invChart (OnePoint.some u))
          dsimp [G]
          rw [OnePoint.invChart_coe, OnePoint.invChart_coe,
            ite_eq_right_iff.mpr fun h ↦ absurd h (inv_ne_zero hu0), inv_inv]
        · change OnePoint.invChart ∞ = G (OnePoint.invChart ∞)
          simp [G, OnePoint.invChart_infty]
      have hG_at0 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) G (OnePoint.invChart (∞ : OnePoint ℂ)) := by
        rw [OnePoint.invChart_infty]
        exact ((hG_diff_ball 0 (Metric.mem_ball_self hr₀_pos)).differentiableAt
          (Metric.ball_mem_nhds 0 hr₀_pos)).mdifferentiableAt
      have hchart_at : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
          (OnePoint.invChart : OpenPartialHomeomorph (OnePoint ℂ) ℂ) ∞ :=
        mdifferentiableAt_atlas (I := 𝓘(ℂ)) (OnePoint.mem_atlas_iff.mpr (Or.inr rfl))
          (by simp [OnePoint.invChart_source])
      exact (hG_at0.comp ∞ hchart_at).congr_of_eventuallyEq hev
  have hg_inf_not_const : ¬ EventuallyConst g_inf (𝓝 (∞ : OnePoint ℂ)) := by
    intro hconst
    rw [eventuallyConst_iff_exists_eventuallyEq] at hconst
    obtain ⟨c₀, hc₀⟩ := hconst
    have hc₀_eq : g_inf ∞ = c₀ := hc₀.self_of_nhds
    rw [Filter.EventuallyEq, OnePoint.nhds_infty_eq, Filter.eventually_sup] at hc₀
    have hleft := hc₀.1
    rw [Filter.eventually_map, coclosedCompact_complex_eq_cobounded] at hleft
    obtain ⟨u, hu⟩ := (hleft.and ((Metric.hasBasis_cobounded_compl_closedBall (0 : ℂ)).mem_of_mem
      (i := 0) trivial)).exists
    have hgu : OnePoint.some (g u) = ∞ := hu.1.trans hc₀_eq.symm
    exact OnePoint.coe_ne_infty _ hgu
  let d : ℕ := RiemannSurface.localMultiplicity g_inf ∞
  have hg_pow_d : IsLocalPowerAt g_inf ∞ d :=
    RiemannSurface.isLocalPowerAt_localMultiplicity hg_inf_mdiff hg_inf_not_const
  have hf_pow_d : IsLocalPowerAt (g_inf ∘ h_inf) ∞ d := hg_pow_d.comp_homeomorph h_inf
  obtain ⟨V, _, hV_open, hinf_V, hev_card⟩ :=
    hf_pow_d.exists_ncard_inter_preimage_eq (N := ({OnePoint.some (0 : ℂ)} : Set (OnePoint ℂ))ᶜ)
      (isClosed_singleton.isOpen_compl.mem_nhds (by simp))
  have hV_cob : OnePoint.some ⁻¹' V ∈ Bornology.cobounded ℂ := by
    have hV_nhds : V ∈ 𝓝 (∞ : OnePoint ℂ) := hV_open.mem_nhds hinf_V
    rw [OnePoint.nhds_infty_eq, Filter.mem_sup] at hV_nhds
    have h1 := Filter.mem_map.mp hV_nhds.1
    rwa [coclosedCompact_complex_eq_cobounded] at h1
  obtain ⟨R_V, hRV_sub⟩ : ∃ R_V > 0, {z : ℂ | R_V < ‖z‖} ⊆ OnePoint.some ⁻¹' V := by
    rw [← coclosedCompact_complex_eq_cobounded, coclosedCompact_eq_cocompact] at hV_cob
    obtain ⟨K_V, hKV_comp, hKV_sub⟩ := Filter.mem_cocompact.mp hV_cob
    obtain ⟨R₁, hR₁⟩ := hKV_comp.isBounded.subset_closedBall 0
    refine ⟨max R₁ 0 + 1, by positivity, fun z hz ↦ hKV_sub ?_⟩
    intro hzK
    have hz' : max R₁ 0 + 1 < ‖z‖ := hz
    have hle := hR₁ hzK; rw [Metric.mem_closedBall, dist_zero_right] at hle
    linarith [le_max_left R₁ 0]
  have h_card_2m : ∀ (k : ℕ) (w : ℂ),
      (∀ j < k, (qrQuad K θ c)^[j + 1] 0 ≠ w) →
      (((qrQuad K θ c)^[k]) ⁻¹' {w}).ncard = 2 ^ k := by
    intro k
    induction k with
    | zero => intro w _; simp
    | succ k ih =>
      intro w hw_not_cv
      have hw_ne_c : w ≠ c := by
        have h0 := hw_not_cv 0 (Nat.zero_lt_succ k)
        simpa [qrQuad_apply, quadPoly_apply, stretchMap_apply] using h0.symm
      obtain ⟨u, hu⟩ := IsAlgClosed.isSquare (w - c)
      have hu_ne : u ≠ 0 := fun h0 ↦ hw_ne_c (sub_eq_zero.mp (by rw [hu, h0, zero_mul]))
      have hu_sq : u ^ 2 + c = w := by linear_combination -hu + sq u
      let e_st := stretchHomeomorph (zero_lt_one.trans hK) θ
      let p₁ : ℂ := e_st.symm u
      let p₂ : ℂ := e_st.symm (-u)
      have hp_ne : p₁ ≠ p₂ := fun h ↦ by
        have hinj : u = -u := e_st.symm.injective h
        have : (2 : ℂ) * u = 0 := by linear_combination hinj
        exact mul_ne_zero two_ne_zero hu_ne this
      have hp₁_eval : qrQuad K θ c p₁ = w := by
        rw [qrQuad_apply, quadPoly_apply]
        change (e_st p₁) ^ 2 + c = w
        rw [e_st.apply_symm_apply]
        exact hu_sq
      have hp₂_eval : qrQuad K θ c p₂ = w := by
        rw [qrQuad_apply, quadPoly_apply]
        change (e_st p₂) ^ 2 + c = w
        rw [e_st.apply_symm_apply, neg_sq]
        exact hu_sq
      have hpre1 : qrQuad K θ c ⁻¹' {w} = {p₁, p₂} := by
        ext z; simp only [mem_preimage, mem_singleton_iff, mem_insert_iff]
        constructor
        · intro hz
          have hsq : (e_st z) ^ 2 = u ^ 2 := by
            change (stretchMap K θ z) ^ 2 = u ^ 2
            rw [qrQuad_apply, quadPoly_apply] at hz
            linear_combination hz - hu_sq
          rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h1 | h2
          · left; exact e_st.injective (by rwa [e_st.apply_symm_apply])
          · right; exact e_st.injective (by rwa [e_st.apply_symm_apply])
        · rintro (rfl | rfl)
          · exact hp₁_eval
          · exact hp₂_eval
      have hpre_split : ((qrQuad K θ c)^[k + 1]) ⁻¹' {w} =
          (((qrQuad K θ c)^[k]) ⁻¹' {p₁}) ∪ (((qrQuad K θ c)^[k]) ⁻¹' {p₂}) := by
        have hpair : ({p₁, p₂} : Set ℂ) = {p₁} ∪ {p₂} := by ext z; simp [or_comm]
        rw [Function.iterate_succ', preimage_comp, hpre1, hpair, preimage_union]
      have hdisj : Disjoint (((qrQuad K θ c)^[k]) ⁻¹' {p₁}) (((qrQuad K θ c)^[k]) ⁻¹' {p₂}) :=
        disjoint_left.mpr fun z hz1 hz2 ↦ hp_ne (hz1.symm.trans hz2)
      have hp1_not : ∀ j < k, (qrQuad K θ c)^[j + 1] 0 ≠ p₁ := by
        intro j hj heq
        apply hw_not_cv (j + 1) (Nat.succ_lt_succ hj)
        rw [Function.iterate_succ_apply', heq, hp₁_eval]
      have hp2_not : ∀ j < k, (qrQuad K θ c)^[j + 1] 0 ≠ p₂ := by
        intro j hj heq
        apply hw_not_cv (j + 1) (Nat.succ_lt_succ hj)
        rw [Function.iterate_succ_apply', heq, hp₂_eval]
      have hfin1 : (((qrQuad K θ c)^[k]) ⁻¹' {p₁}).Finite :=
        Set.finite_of_ncard_ne_zero (by rw [ih p₁ hp1_not]; positivity)
      have hfin2 : (((qrQuad K θ c)^[k]) ⁻¹' {p₂}).Finite :=
        Set.finite_of_ncard_ne_zero (by rw [ih p₂ hp2_not]; positivity)
      rw [hpre_split, Set.ncard_union_eq hdisj hfin1 hfin2, ih p₁ hp1_not, ih p₂ hp2_not, pow_succ]
      ring
  let M_cv : ℝ := (Finset.range m).sup' ⟨0, Finset.mem_range.mpr hm⟩
    fun j ↦ ‖(qrQuad K θ c)^[j + 1] 0‖
  obtain ⟨B_V, hBV⟩ := ((isCompact_closedBall (0 : ℂ) R_V).image
    ((continuous_qrQuad K θ c).iterate m)).isBounded.subset_closedBall 0
  let R_big : ℝ := max (max B_V M_cv) 0 + 1
  have h_large_nhds : ∀ᶠ y in 𝓝[≠] (∞ : OnePoint ℂ),
      ∃ w : ℂ, y = OnePoint.some w ∧ R_big < ‖w‖ := by
    rw [nhdsWithin, Filter.eventually_inf]
    refine ⟨OnePoint.some '' {w : ℂ | R_big < ‖w‖} ∪ {∞}, ?_, {(∞ : OnePoint ℂ)}ᶜ,
      Filter.mem_principal_self _, ?_⟩
    · rw [OnePoint.nhds_infty_eq, Filter.mem_sup]
      refine ⟨Filter.mem_map.mpr ?_, by simp⟩
      rw [coclosedCompact_complex_eq_cobounded]
      filter_upwards [(Metric.hasBasis_cobounded_compl_closedBall (0 : ℂ)).mem_of_mem
        (i := R_big) trivial] with w hw
      rw [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hw
      exact Or.inl ⟨w, hw, rfl⟩
    · rintro y ⟨⟨w, hw, rfl⟩ | rfl, hy_ne⟩
      · exact ⟨w, rfl, hw⟩
      · exact absurd rfl hy_ne
  obtain ⟨y, hy_card, w, rfl, hw_gt⟩ := (hev_card.and h_large_nhds).exists
  have hw_not_cv : ∀ j < m, (qrQuad K θ c)^[j + 1] 0 ≠ w := by
    intro j hj heq
    have hle : ‖(qrQuad K θ c)^[j + 1] 0‖ ≤ M_cv :=
      Finset.le_sup' (fun i ↦ ‖(qrQuad K θ c)^[i + 1] 0‖) (Finset.mem_range.mpr hj)
    rw [heq] at hle
    dsimp [R_big] at hw_gt
    linarith [le_max_left (max B_V M_cv) 0, le_max_right B_V M_cv]
  have hpre_sub_V : (g_inf ∘ h_inf) ⁻¹' {OnePoint.some w} ⊆ V := by
    intro x hx
    rw [← hcomp_eq] at hx
    induction x using OnePoint.rec with
    | infty => simp at hx
    | coe z =>
      have hz_eq : (qrQuad K θ c)^[m] z = w := OnePoint.coe_injective hx
      have hz_gt_RV : R_V < ‖z‖ := by
        by_contra hle_RV; push Not at hle_RV
        have hw_mem : w ∈ ((qrQuad K θ c)^[m]) '' Metric.closedBall (0 : ℂ) R_V :=
          ⟨z, by simpa [Metric.mem_closedBall, dist_zero_right] using hle_RV, hz_eq⟩
        have hle := hBV hw_mem
        rw [Metric.mem_closedBall, dist_zero_right] at hle
        dsimp [R_big] at hw_gt
        linarith [le_max_left (max B_V M_cv) 0, le_max_left B_V M_cv]
      exact hRV_sub.2 hz_gt_RV
  have hinter_eq : V ∩ (g_inf ∘ h_inf) ⁻¹' {OnePoint.some w} =
      OnePoint.some '' (((qrQuad K θ c)^[m]) ⁻¹' {w}) := by
    rw [inter_eq_right.mpr hpre_sub_V, ← hcomp_eq]
    ext x; induction x using OnePoint.rec <;> simp
  have hd_eq : 2 ^ m = d := by
    rw [← hy_card, hinter_eq, Set.ncard_image_of_injective _ OnePoint.coe_injective,
      h_card_2m m w hw_not_cv]
  exact hd_eq ▸ hg_pow_d

end Papers.arxiv_2408_11256
