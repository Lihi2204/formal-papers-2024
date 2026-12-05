module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nir Lev, "Completeness of uniformly
   discrete translates in $L^p(\mathbb{R})$", arXiv:2401.15588,
   https://arxiv.org/abs/2401.15588. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_15588.WeightedExponentials

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Metrizable.Uniformity

/-!
# Residual and Glued Weighted Exponential Completeness in $I_0(\mathbb{R})$

This module formalizes Section 4 of Nir Lev, *Completeness of uniformly discrete translates in
$L^p(\mathbb{R})$* (`arXiv:2401.15588v2`), establishing residual completeness of weighted
exponentials along Landau sequences in the flat Schwartz subspace $I_0(\mathbb{R})$ and the
inductive gluing construction yielding tail-complete weighted exponentials with asymptotically
integer frequencies $\lambda_n = n + o(1)$, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2401_15588.weightedExpI0`: the weighted exponential element
  $t \mapsto \varphi(t) e^{2\pi i \lambda t}$ in $I_0(\mathbb{R})$ for
  $\varphi \in I_0(\mathbb{R})$ and $\lambda \in \mathbb{R}$, together with continuity and
  Fourier shift properties.
* `Papers.arxiv_2401_15588.residual_weighted_exponentials_landau`: for any $\varepsilon > 0$,
  the set of weights $\varphi \in I_0(\mathbb{R})$ whose weighted exponentials along Landau's
  sequence $\{\lambda_n\}$ have dense linear span in $I_0(\mathbb{R})$ for every tail $n > N$ is
  residual in $I_0(\mathbb{R})$.
* `Papers.arxiv_2401_15588.exists_weighted_exponentials_landau`: existence of a weight
  $\varphi \in I_0(\mathbb{R})$ with tail-complete weighted exponentials along Landau's sequence.
* `Papers.arxiv_2401_15588.exists_complete_weighted_exponentials_I0`: existence of a real
  sequence $\{\lambda_n\}$ with $\lambda_n - n \to 0$ and a weight $\varphi \in I_0(\mathbb{R})$
  such that $\{\varphi(t) e^{2\pi i \lambda_n t}\}_{n > N}$ has dense linear span in
  $I_0(\mathbb{R})$ for every $N \in \mathbb{N}$.
-/

public section

noncomputable section

open Complex Filter FourierTransform MeasureTheory Metric Real Set TopologicalSpace Topology
open scoped BigOperators ComplexConjugate ContDiff Distributions FourierTransform SchwartzMap
  TemperedDistribution Topology

namespace Papers.arxiv_2401_15588

/-! ### Weighted exponentials in $I_0(\mathbb{R})$ -/

/-- The weighted exponential element `t ↦ φ(t) exp(2π i λ t)` in `I0` associated to a weight
`φ : I0` and frequency `lam : ℝ`. -/
def weightedExpI0 (φ : I0) (lam : ℝ) : I0 :=
  ⟨SchwartzMap.smulLeftCLM ℂ (expBasis lam) φ.1, smulLeftCLM_mem_I0 (expBasis lam) φ.2⟩

/-- Unapplied definitional equality for `weightedExpI0`. -/
theorem weightedExpI0_def (φ : I0) (lam : ℝ) :
    weightedExpI0 φ lam =
      ⟨SchwartzMap.smulLeftCLM ℂ (expBasis lam) φ.1, smulLeftCLM_mem_I0 (expBasis lam) φ.2⟩ := by
  rfl

/-- Coercion of `weightedExpI0 φ lam` to `𝓢(ℝ, ℂ)` as left multiplication by `expBasis lam`. -/
theorem weightedExpI0_coe (φ : I0) (lam : ℝ) :
    (weightedExpI0 φ lam).1 = SchwartzMap.smulLeftCLM ℂ (expBasis lam) φ.1 := by
  rfl

@[simp, grind =]
theorem weightedExpI0_apply (φ : I0) (lam t : ℝ) :
    (weightedExpI0 φ lam).1 t = expBasis lam t * φ.1 t := by
  rw [weightedExpI0_coe, SchwartzMap.smulLeftCLM_apply_apply (expBasis_hasTemperateGrowth lam),
    smul_eq_mul]

/-- Continuity of `weightedExpI0` in the weight `φ : I0` for a fixed frequency `lam : ℝ`. -/
theorem continuous_weightedExpI0_left (lam : ℝ) :
    Continuous fun φ : I0 ↦ weightedExpI0 φ lam := by
  refine Continuous.subtype_mk ?_ _
  exact (SchwartzMap.smulLeftCLM ℂ (expBasis lam)).continuous.comp continuous_subtype_val

/-- Continuity of multiplying `φ : I0` by a finite linear combination of exponentials. -/
theorem continuous_sum_smul_weightedExpI0 {ι : Type*} (s : Finset ι) (c : ι → ℂ) (lam : ι → ℝ) :
    Continuous fun φ : I0 ↦ ∑ i ∈ s, c i • weightedExpI0 φ (lam i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact Continuous.add ((continuous_weightedExpI0_left (lam a)).const_smul (c a)) ih

/-- Fourier transform of `(weightedExpI0 φ lam).1` evaluated at `x` equals `(𝓕 φ.1) (x - lam)`. -/
theorem fourier_weightedExpI0_apply (φ : I0) (lam x : ℝ) :
    𝓕 (weightedExpI0 φ lam).1 x = (𝓕 φ.1) (x - lam) :=
  fourier_smulLeftCLM_expBasis lam φ.1 x

/-- Fourier transform of `(weightedExpI0 φ lam).1` as a shifted Schwartz function via
`SchwartzMap.compSubConstCLM`. -/
theorem fourier_weightedExpI0 (φ : I0) (lam : ℝ) :
    𝓕 (weightedExpI0 φ lam).1 = SchwartzMap.compSubConstCLM ℂ lam (𝓕 φ.1) := by
  ext x
  rw [fourier_weightedExpI0_apply, SchwartzMap.compSubConstCLM_apply]

/-! ### Auxiliary lemmas for multi-interval cutoffs and smooth quotients -/

private lemma exists_nat_and_gap_of_mem_J0 {χ₀ f₀ : 𝓢(ℝ, ℂ)} (hχ₀ : χ₀ ∈ J0) (hf₀ : f₀ ∈ J0) :
    ∃ (K : ℕ) (h : ℝ), 0 < h ∧ h < 1 / 4 ∧
      tsupport (χ₀ : ℝ → ℂ) ⊆ Set.Icc (-(K : ℝ)) (K : ℝ) ∧
      tsupport (f₀ : ℝ → ℂ) ⊆ Set.Icc (-(K : ℝ)) (K : ℝ) ∧
      Disjoint (tsupport (χ₀ : ℝ → ℂ))
        (⋃ k : ℤ, Set.Ioo ((k : ℝ) - 2 * h) ((k : ℝ) + 2 * h)) ∧
      Disjoint (tsupport (f₀ : ℝ → ℂ))
        (⋃ k : ℤ, Set.Ioo ((k : ℝ) - 2 * h) ((k : ℝ) + 2 * h)) := by
  rw [mem_J0_iff] at hχ₀ hf₀
  let S : Set ℝ := tsupport (χ₀ : ℝ → ℂ) ∪ tsupport (f₀ : ℝ → ℂ)
  have hS_comp : IsCompact S := hχ₀.1.isCompact.union hf₀.1.isCompact
  obtain ⟨R, hR⟩ := hS_comp.isBounded.subset_closedBall (0 : ℝ)
  let K : ℕ := ⌈max R 0⌉₊ + 1
  have hS_Icc : S ⊆ Set.Icc (-(K : ℝ)) (K : ℝ) := fun t ht ↦ by
    have hmem := hR ht
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hmem
    have habs : |t| ≤ (K : ℝ) :=
      hmem.trans ((le_max_left R 0).trans
        ((Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)))
    exact abs_le.mp habs
  have hS_disj : Disjoint S (Set.range (Int.cast : ℤ → ℝ)) := Disjoint.union_left hχ₀.2 hf₀.2
  obtain ⟨δ, hδ_pos, hδ_disj⟩ := hS_disj.exists_thickenings hS_comp isClosed_range_intCast
  let h : ℝ := min (δ / 3) (1 / 8)
  have hh_pos : 0 < h := lt_min (by positivity) (by positivity)
  have hh_lt : h < 1 / 4 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hU_sub : (⋃ k : ℤ, Set.Ioo ((k : ℝ) - 2 * h) ((k : ℝ) + 2 * h)) ⊆
      Metric.thickening δ (Set.range (Int.cast : ℤ → ℝ)) := by
    intro t ht
    rcases Set.mem_iUnion.mp ht with ⟨k, hk⟩
    rw [Metric.mem_thickening_iff]
    refine ⟨(k : ℝ), ⟨k, rfl⟩, ?_⟩
    rw [Real.dist_eq]
    have h2h : 2 * h < δ := by
      have : h ≤ δ / 3 := min_le_left _ _
      linarith
    exact (abs_lt.mpr ⟨by linarith [hk.1], by linarith [hk.2]⟩).trans h2h
  have hS_disj_h : Disjoint S (⋃ k : ℤ, Set.Ioo ((k : ℝ) - 2 * h) ((k : ℝ) + 2 * h)) :=
    Disjoint.mono_right hU_sub
      (Disjoint.mono_left (Metric.self_subset_thickening hδ_pos S) hδ_disj)
  exact ⟨K, h, hh_pos, hh_lt, Set.subset_union_left.trans hS_Icc,
    Set.subset_union_right.trans hS_Icc,
    Disjoint.mono_left Set.subset_union_left hS_disj_h,
    Disjoint.mono_left Set.subset_union_right hS_disj_h⟩

private def intervalBump {h : ℝ} (hh0 : 0 < h) (hh4 : h < 1 / 4) (k : ℤ) :
    ContDiffBump ((k : ℝ) + 1 / 2) :=
  ⟨1 / 2 - 2 * h, 1 / 2 - h, by linarith, by linarith⟩

private lemma exists_landauDomain_cutoff {h : ℝ} (hh0 : 0 < h) (hh4 : h < 1 / 4) (K : ℕ) :
    ∃ η : 𝓢(ℝ, ℂ),
      HasCompactSupport (η : ℝ → ℂ) ∧
      tsupport (η : ℝ → ℂ) ⊆ Fourier.landauDomain h K ∧
      ∀ t ∈ Set.Icc (-(K : ℝ)) (K : ℝ) \
        (⋃ k : ℤ, Set.Ioo ((k : ℝ) - 2 * h) ((k : ℝ) + 2 * h)), η t = 1 := by
  let I_K : Finset ℤ := Finset.Icc (-(K : ℤ)) (K : ℤ)
  let f_k : ℤ → ℝ → ℂ := fun k t ↦ ((intervalBump hh0 hh4 k t : ℝ) : ℂ)
  let f : ℝ → ℂ := fun t ↦ ∑ k ∈ I_K, f_k k t
  have hfk_cd : ∀ k : ℤ, ContDiff ℝ ∞ (f_k k) := fun k ↦
    Complex.ofRealCLM.contDiff.comp (intervalBump hh0 hh4 k).contDiff
  have hfk_cs : ∀ k : ℤ, HasCompactSupport (f_k k) := fun k ↦
    (intervalBump hh0 hh4 k).hasCompactSupport.comp_left Complex.ofReal_zero
  have hf_cd : ContDiff ℝ ∞ f := ContDiff.sum fun k _ ↦ hfk_cd k
  have hf_cs : HasCompactSupport f := by
    have : f = ∑ k ∈ I_K, f_k k := funext fun t ↦ (Finset.sum_apply t I_K f_k).symm
    rw [this]
    exact HasCompactSupport.finset_sum fun k _ ↦ hfk_cs k
  let η : 𝓢(ℝ, ℂ) := hf_cs.toSchwartzMap hf_cd
  have hη_apply : ∀ t : ℝ, η t = f t := fun _ ↦ rfl
  have hη_coe : (η : ℝ → ℂ) = f := rfl
  have hsupp_f : Function.support f ⊆ Fourier.landauDomain h K := by
    intro t ht
    rw [Function.mem_support] at ht
    obtain ⟨k, hk_mem, hfk_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero ht
    rw [Finset.mem_Icc] at hk_mem
    refine Fourier.mem_landauDomain_iff.mpr ⟨k, hk_mem.1, hk_mem.2, ?_⟩
    have hdist_lt : dist t ((k : ℝ) + 1 / 2) < (intervalBump hh0 hh4 k).rOut := by
      by_contra hge
      push Not at hge
      apply hfk_ne
      dsimp only [f_k]
      rw [(intervalBump hh0 hh4 k).zero_of_le_dist hge, Complex.ofReal_zero]
    rw [Real.dist_eq] at hdist_lt
    have habs := abs_lt.mp hdist_lt
    change -(1 / 2 - h) < t - ((k : ℝ) + 1 / 2) ∧ t - ((k : ℝ) + 1 / 2) < 1 / 2 - h at habs
    exact ⟨by linarith [habs.1], by linarith [habs.2]⟩
  have htsupp : tsupport (η : ℝ → ℂ) ⊆ Fourier.landauDomain h K := by
    rw [hη_coe]
    exact closure_minimal hsupp_f (Fourier.isClosed_landauDomain h K)
  refine ⟨η, hf_cs, htsupp, fun t ⟨ht_Icc, ht_not⟩ ↦ ?_⟩
  rw [hη_apply]
  let k₀ : ℤ := ⌊t⌋
  have hk₀_le : (k₀ : ℝ) ≤ t := Int.floor_le t
  have ht_lt_k₀ : t < (k₀ : ℝ) + 1 := Int.lt_floor_add_one t
  have ht_not_k₀ : t ∉ Set.Ioo ((k₀ : ℝ) - 2 * h) ((k₀ : ℝ) + 2 * h) := fun hm ↦
    ht_not (Set.mem_iUnion.mpr ⟨k₀, hm⟩)
  have ht_not_succ : t ∉ Set.Ioo (((k₀ + 1 : ℤ) : ℝ) - 2 * h) (((k₀ + 1 : ℤ) : ℝ) + 2 * h) :=
    fun hm ↦ ht_not (Set.mem_iUnion.mpr ⟨k₀ + 1, hm⟩)
  have ht_ge : (k₀ : ℝ) + 2 * h ≤ t := by
    by_contra hlt
    push Not at hlt
    exact ht_not_k₀ ⟨by linarith, hlt⟩
  have ht_le : t ≤ (k₀ : ℝ) + 1 - 2 * h := by
    by_contra hgt
    push Not at hgt
    apply ht_not_succ
    push_cast
    exact ⟨by linarith, by linarith⟩
  have hk₀_mem : k₀ ∈ I_K := by
    rw [Finset.mem_Icc]
    have h1 : -(K : ℝ) < (k₀ : ℝ) + 1 := lt_of_le_of_lt ht_Icc.1 ht_lt_k₀
    have h2 : (k₀ : ℝ) < (K : ℝ) := lt_of_lt_of_le (by linarith : (k₀ : ℝ) < t) ht_Icc.2
    have h1z : -(K : ℤ) < k₀ + 1 := by exact_mod_cast h1
    have h2z : k₀ < (K : ℤ) := by exact_mod_cast h2
    omega
  dsimp only [f]
  rw [Finset.sum_eq_single k₀]
  · dsimp only [f_k]
    have hcb : t ∈ Metric.closedBall ((k₀ : ℝ) + 1 / 2) (intervalBump hh0 hh4 k₀).rIn := by
      rw [Metric.mem_closedBall, Real.dist_eq]
      change |t - ((k₀ : ℝ) + 1 / 2)| ≤ 1 / 2 - 2 * h
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    rw [(intervalBump hh0 hh4 k₀).one_of_mem_closedBall hcb, Complex.ofReal_one]
  · intro k _ hk_ne
    dsimp only [f_k]
    have hdist : (intervalBump hh0 hh4 k).rOut ≤ dist t ((k : ℝ) + 1 / 2) := by
      rw [Real.dist_eq]
      change 1 / 2 - h ≤ |t - ((k : ℝ) + 1 / 2)|
      rcases lt_or_gt_of_ne hk_ne with hlt | hgt
      · have hkle : (k : ℝ) + 1 ≤ (k₀ : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
        rw [abs_of_nonneg (by linarith)]
        linarith
      · have hkge : (k₀ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
        rw [abs_of_nonpos (by linarith)]
        linarith
    rw [(intervalBump hh0 hh4 k).zero_of_le_dist hdist, Complex.ofReal_zero]
  · intro hk_abs
    exact (hk_abs hk₀_mem).elim

private lemma exists_schwartz_mul_eq_of_ne_zero_on_tsupport {χ₀ φ : 𝓢(ℝ, ℂ)}
    (hχ₀ : HasCompactSupport (χ₀ : ℝ → ℂ))
    (hne : ∀ t ∈ tsupport (χ₀ : ℝ → ℂ), φ t ≠ 0) :
    ∃ g : 𝓢(ℝ, ℂ), schwartzMul φ g = χ₀ := by
  let q : ℝ → ℂ := fun t ↦ χ₀ t / φ t
  have hq_supp : Function.support q ⊆ tsupport (χ₀ : ℝ → ℂ) := fun t ht ↦
    subset_tsupport _ (Function.mem_support.mpr fun h0 ↦ ht (by simp [q, h0]))
  have hq_cs : HasCompactSupport q :=
    HasCompactSupport.of_support_subset_isCompact hχ₀.isCompact hq_supp
  have hq_cd : ContDiff ℝ ∞ q := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ tsupport (χ₀ : ℝ → ℂ)
    · change ContDiffAt ℝ ∞ (fun t ↦ χ₀ t * (φ : ℝ → ℂ)⁻¹ t) x
      exact ((χ₀.smooth ⊤).contDiffAt).mul (((φ.smooth ⊤).contDiffAt).inv (hne x hx))
    · have hev : q =ᶠ[𝓝 x] 0 :=
        Filter.eventually_of_mem ((isClosed_tsupport _).isOpen_compl.mem_nhds hx) fun y hy ↦ by
          dsimp only [q]
          rw [image_eq_zero_of_notMem_tsupport hy, zero_div]
          rfl
      exact contDiffAt_const.congr_of_eventuallyEq hev
  let g : 𝓢(ℝ, ℂ) := hq_cs.toSchwartzMap hq_cd
  refine ⟨g, ?_⟩
  ext t
  rw [schwartzMul_apply]
  change φ t * (χ₀ t / φ t) = χ₀ t
  by_cases ht : t ∈ tsupport (χ₀ : ℝ → ℂ)
  · exact mul_div_cancel₀ (χ₀ t) (hne t ht)
  · rw [image_eq_zero_of_notMem_tsupport ht, zero_div, mul_zero]

private lemma mem_closure_submodule_of_strongDual_vanish {S : Submodule ℂ 𝓢(ℝ, ℂ)} {x : 𝓢(ℝ, ℂ)}
    (hann : ∀ L : StrongDual ℂ 𝓢(ℝ, ℂ), (∀ y ∈ S, L y = 0) → L x = 0) :
    x ∈ closure (S : Set 𝓢(ℝ, ℂ)) := by
  by_contra hx
  have hcl_conv : Convex ℝ (closure (S : Set 𝓢(ℝ, ℂ))) :=
    (S.restrictScalars ℝ).convex.closure
  obtain ⟨L, u, hLu, huL⟩ :=
    RCLike.geometric_hahn_banach_closed_point (𝕜 := ℂ) hcl_conv isClosed_closure hx
  have h0_lt_u : 0 < u := by
    simpa using hLu 0 (subset_closure S.zero_mem)
  have hL_zero_on_S : ∀ y ∈ S, L y = 0 := fun y hy ↦ by
    by_contra hy0
    let c : ℂ := ((u / ‖L y‖ ^ 2 : ℝ) : ℂ) * conj (L y)
    have hcy_mem : c • y ∈ closure (S : Set 𝓢(ℝ, ℂ)) := subset_closure (S.smul_mem c hy)
    have hre : RCLike.re (L (c • y)) = u := by
      rw [map_smul, smul_eq_mul]
      have hmul : c * L y = ((u : ℝ) : ℂ) := by
        dsimp only [c]
        rw [mul_assoc, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul,
          div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hy0))]
      rw [hmul]
      simp
    exact (lt_irrefl u) (hre ▸ hLu (c • y) hcy_mem)
  have hLx : L x = 0 := hann L hL_zero_on_S
  rw [hLx, map_zero] at huL
  linarith

/-! ### Residual completeness of weighted exponentials along Landau sequences -/

private def landauOpenApproximant (ε : ℝ) (N : ℕ) (U : Set I0) : Set I0 :=
  {φ : I0 | ∃ (c : {n : ℕ // N < n} →₀ ℂ),
    (c.sum fun n a ↦ a • weightedExpI0 φ (Fourier.landauSeq ε n.1)) ∈ U}

private lemma isOpen_landauOpenApproximant (ε : ℝ) (N : ℕ) {U : Set I0} (hU : IsOpen U) :
    IsOpen (landauOpenApproximant ε N U) := by
  have heq : landauOpenApproximant ε N U =
      ⋃ c : {n : ℕ // N < n} →₀ ℂ,
        (fun φ : I0 ↦
          ∑ n ∈ c.support, c n • weightedExpI0 φ (Fourier.landauSeq ε n.1)) ⁻¹' U := by
    ext φ
    simp [landauOpenApproximant, Finsupp.sum]
  rw [heq]
  exact isOpen_iUnion fun c ↦
    hU.preimage (continuous_sum_smul_weightedExpI0 c.support (fun n ↦ c n)
      (fun n ↦ Fourier.landauSeq ε n.1))

private lemma mem_closure_landauSpan_of_ne_zero {ε h : ℝ} (hε : 0 < ε) (hh0 : 0 < h)
    (hh1 : h < 1 / 2) (K N : ℕ) {χ₀ : I0} (hχ₀_cs : HasCompactSupport (χ₀.1 : ℝ → ℂ))
    {φ : I0} (hφ_cs : HasCompactSupport (φ.1 : ℝ → ℂ))
    (hφ_supp : tsupport (φ.1 : ℝ → ℂ) ⊆ Fourier.landauDomain h K)
    (hne : ∀ t ∈ tsupport (χ₀.1 : ℝ → ℂ), φ.1 t ≠ 0) :
    χ₀ ∈ closure (Submodule.span ℂ
      (Set.range fun n : {n : ℕ // N < n} ↦ weightedExpI0 φ (Fourier.landauSeq ε n.1)) :
      Set I0) := by
  let S_I0 : Submodule ℂ I0 := Submodule.span ℂ
    (Set.range fun n : {n : ℕ // N < n} ↦ weightedExpI0 φ (Fourier.landauSeq ε n.1))
  let S_S : Submodule ℂ 𝓢(ℝ, ℂ) := S_I0.map I0.subtype
  rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image, Set.mem_preimage]
  change (χ₀ : 𝓢(ℝ, ℂ)) ∈ closure (S_S : Set 𝓢(ℝ, ℂ))
  refine mem_closure_submodule_of_strongDual_vanish fun L hL ↦ ?_
  let α : 𝓢'(ℝ, ℂ) := ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (.id ℂ) 𝓢(ℝ, ℂ) ℂ L
  let β : 𝓢'(ℝ, ℂ) := TemperedDistribution.smulLeftCLM ℂ (φ.1 : ℝ → ℂ) α
  have hβ_supp : Distribution.dsupport β ⊆ Fourier.landauDomain h K :=
    (dsupport_tempered_smulLeftCLM_subset_inter φ.1.hasTemperateGrowth α).trans
      (Set.inter_subset_left.trans hφ_supp)
  have hβ_zero : ∀ n : ℕ, N < n → compactFourierEval β (-Fourier.landauSeq ε n) = 0 := by
    intro n hn
    rw [compactFourierEval_smulLeftCLM_of_hasCompactSupport hφ_cs α (-Fourier.landauSeq ε n),
      neg_neg]
    change L (SchwartzMap.smulLeftCLM ℂ (expBasis (Fourier.landauSeq ε n)) φ.1) = 0
    apply hL
    exact ⟨weightedExpI0 φ (Fourier.landauSeq ε n),
      Submodule.subset_span ⟨⟨n, hn⟩, rfl⟩, rfl⟩
  have hβ_eq : β = 0 := landau_temperedDistribution_eq_zero hε hh0 hh1 K N β hβ_supp hβ_zero
  obtain ⟨g, hg⟩ := exists_schwartz_mul_eq_of_ne_zero_on_tsupport hχ₀_cs hne
  have hβg : β g = 0 := by rw [hβ_eq]; rfl
  rw [← hg, schwartzMul_def]
  exact hβg

private lemma dense_landauOpenApproximant {ε : ℝ} (hε : 0 < ε) (N : ℕ) {U : Set I0}
    (hU_open : IsOpen U) (hU_ne : U.Nonempty) :
    Dense (landauOpenApproximant ε N U) := by
  rw [dense_iff_inter_open]
  intro V hV_open ⟨f, hfV⟩
  obtain ⟨χ₀, hχ₀U, hχ₀J⟩ :=
    dense_iff_inter_open.mp dense_J0_I0 U hU_open hU_ne
  obtain ⟨f₀, hf₀V, hf₀J⟩ :=
    dense_iff_inter_open.mp dense_J0_I0 V hV_open ⟨f, hfV⟩
  obtain ⟨K, h, hh0, hh4, hχ₀_Icc, hf₀_Icc, hχ₀_disj, hf₀_disj⟩ :=
    exists_nat_and_gap_of_mem_J0 hχ₀J hf₀J
  obtain ⟨η, hη_cs, hη_supp, hη_one⟩ := exists_landauDomain_cutoff hh0 hh4 K
  have hV_nhds : V ∈ 𝓝 f₀ := hV_open.mem_nhds hf₀V
  rw [nhds_induced, Filter.mem_comap] at hV_nhds
  obtain ⟨W, hW_nhds, hWV⟩ := hV_nhds
  obtain ⟨q, hqW, hq_ne⟩ := exists_schwartz_ne_zero_on_Icc hf₀_Icc hf₀_disj hη_one hW_nhds
  have hφ_J0 : schwartzMul q η ∈ J0 := by
    rw [mem_J0_iff]
    have hmul_coe : (schwartzMul q η : ℝ → ℂ) = (q : ℝ → ℂ) * (η : ℝ → ℂ) :=
      funext (schwartzMul_apply q η)
    have hcs : HasCompactSupport (schwartzMul q η : ℝ → ℂ) := by
      rw [hmul_coe]; exact hη_cs.mul_left
    refine ⟨hcs, Set.disjoint_left.mpr fun t ht ⟨m, hm⟩ ↦ ?_⟩
    subst hm
    have ht_Ω := hη_supp ((tsupport_schwartzMul_subset q η ht).2)
    obtain ⟨k, _, _, hk1, hk2⟩ := Fourier.mem_landauDomain_iff.mp ht_Ω
    rcases le_or_gt m k with hmk | hkm
    · have : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast hmk
      linarith
    · have : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hkm
      linarith
  let φ : I0 := ⟨schwartzMul q η, J0_subset_I0 hφ_J0⟩
  have hφV : φ ∈ V := hWV hqW
  have hφ_supp : tsupport (φ.1 : ℝ → ℂ) ⊆ Fourier.landauDomain h K :=
    fun t ht ↦ hη_supp ((tsupport_schwartzMul_subset q η ht).2)
  have hφ_ne : ∀ t ∈ tsupport (χ₀.1 : ℝ → ℂ), φ.1 t ≠ 0 := fun t ht ↦ by
    change schwartzMul q η t ≠ 0
    rw [schwartzMul_apply, hη_one t ⟨hχ₀_Icc ht, Set.disjoint_left.mp hχ₀_disj ht⟩, mul_one]
    exact hq_ne t (hχ₀_Icc ht)
  have hχ₀_cl := mem_closure_landauSpan_of_ne_zero hε hh0 (by linarith : h < 1 / 2) K N
    (mem_J0_iff χ₀.1 |>.mp hχ₀J).1 (mem_J0_iff φ.1 |>.mp hφ_J0).1 hφ_supp hφ_ne
  obtain ⟨y, hyU, hy_span⟩ := mem_closure_iff.mp hχ₀_cl U hU_open hχ₀U
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hy_span
  exact ⟨φ, hφV, c, hyU⟩

/-- For any `ε > 0`, the set of weights `φ ∈ I0` whose weighted exponentials along Landau's
sequence `Fourier.landauSeq ε` have dense linear span in `I0` for every tail `n > N` is residual
in `I0`. -/
theorem residual_weighted_exponentials_landau {ε : ℝ} (hε : 0 < ε) :
    {φ : I0 | ∀ N : ℕ, Dense (Submodule.span ℂ
      (Set.range fun n : {n : ℕ // N < n} ↦ weightedExpI0 φ (Fourier.landauSeq ε n.1)) :
      Set I0)} ∈ residual I0 := by
  have := secondCountableTopology_I0
  let B : Set (Set I0) := TopologicalSpace.countableBasis I0
  have hB_basis : TopologicalSpace.IsTopologicalBasis B :=
    TopologicalSpace.isBasis_countableBasis I0
  have hB_count : B.Countable := TopologicalSpace.countable_countableBasis I0
  have h_inter_mem :
      (⋂ U, ⋂ (_ : U ∈ B), ⋂ (_ : U.Nonempty), ⋂ N : ℕ, landauOpenApproximant ε N U) ∈
        residual I0 := by
    rw [countable_bInter_mem hB_count]
    intro U hUB
    by_cases hUne : U.Nonempty
    · simp only [hUne, iInter_true]
      rw [countable_iInter_mem]
      intro N
      have hU_open : IsOpen U := TopologicalSpace.isOpen_of_mem_countableBasis hUB
      exact residual_of_dense_open
        (isOpen_landauOpenApproximant ε N hU_open)
        (dense_landauOpenApproximant hε N hU_open hUne)
    · simp [hUne]
  refine Filter.mem_of_superset h_inter_mem fun φ hφ N ↦ ?_
  rw [hB_basis.dense_iff]
  intro U hUB hUne
  have hmem : φ ∈ landauOpenApproximant ε N U := by
    simp only [Set.mem_iInter] at hφ
    exact hφ U hUB hUne N
  obtain ⟨c, hcU⟩ := hmem
  exact ⟨c.sum fun n a ↦ a • weightedExpI0 φ (Fourier.landauSeq ε n.1), hcU,
    Finsupp.mem_span_range_iff_exists_finsupp.mpr ⟨c, rfl⟩⟩

/-- For any `ε > 0`, there exists a weight `φ ∈ I0` whose weighted exponentials along Landau's
sequence `Fourier.landauSeq ε` have dense linear span in `I0` for every tail `n > N`. -/
theorem exists_weighted_exponentials_landau {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : I0, ∀ N : ℕ, Dense (Submodule.span ℂ
      (Set.range fun n : {n : ℕ // N < n} ↦ weightedExpI0 φ (Fourier.landauSeq ε n.1)) :
      Set I0) := by
  have := baireSpace_I0
  exact (dense_of_mem_residual (residual_weighted_exponentials_landau hε)).nonempty

/-! ### Inductive gluing construction and asymptotically integer frequencies -/

private abbrev GluingStage : Type := I0 × ℕ × (ℕ → ℂ) × (ℕ → ℝ)

private def evalGluingPoly (φ : I0) (N M : ℕ) (c : ℕ → ℂ) (lam : ℕ → ℝ) : I0 :=
  ∑ n ∈ Finset.Ioo N M, c n • weightedExpI0 φ (lam n)

private lemma continuous_evalGluingPoly (N M : ℕ) (c : ℕ → ℂ) (lam : ℕ → ℝ) :
    Continuous fun φ : I0 ↦ evalGluingPoly φ N M c lam :=
  continuous_sum_smul_weightedExpI0 (Finset.Ioo N M) c lam

/-- Existence of a real sequence `{λ_n}` with `λ_n = n + o(1)` and a weight `φ ∈ I0` such that for
every `N : ℕ`, the weighted exponential system `{φ(t) exp(2π i λ_n t)}_{n > N}` has dense linear
span in `I0`. -/
theorem exists_complete_weighted_exponentials_I0 :
    ∃ (lam : ℕ → ℝ) (φ : I0),
      Filter.Tendsto (fun n : ℕ ↦ lam n - (n : ℝ)) Filter.atTop (𝓝 0) ∧
      ∀ N : ℕ, Dense (Submodule.span ℂ
        (Set.range fun n : {n : ℕ // N < n} ↦ weightedExpI0 φ (lam n.1)) :
        Set I0) := by
  classical
  have := isFrechetSpace_I0.isUniformAddGroup
  have := isFrechetSpace_I0.firstCountableTopology
  have := isFrechetSpace_I0.t2Space
  have : (uniformity I0).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  let _ : MetricSpace I0 := UniformSpace.metricSpace I0
  have := completeSpace_I0
  have := separableSpace_I0
  have := baireSpace_I0
  obtain ⟨χ₀, hχ₀_dense⟩ := TopologicalSpace.exists_dense_seq I0
  let χ : ℕ → I0 := fun k ↦ χ₀ (Nat.unpair k).1
  have h_step : ∀ (k : ℕ) (prev : Fin (k + 1) → GluingStage),
      ∃ (φ_next : I0) (M : ℕ) (c_next : ℕ → ℂ),
        let prev_last := prev (Fin.last k)
        let lam_k := Fourier.landauSeq (1 / ((k : ℝ) + 1))
        prev_last.2.1 < M ∧
        dist (evalGluingPoly φ_next prev_last.2.1 M c_next lam_k) (χ k) < 1 / ((k : ℝ) + 1) ∧
        dist prev_last.1 φ_next ≤ (1 / 2 : ℝ) / (2 : ℝ) ^ k ∧
        ∀ j : Fin k,
          dist
            (evalGluingPoly prev_last.1 (prev j.castSucc).2.1 (prev j.succ).2.1
              (prev j.succ).2.2.1 (prev j.succ).2.2.2)
            (evalGluingPoly φ_next (prev j.castSucc).2.1 (prev j.succ).2.1
              (prev j.succ).2.2.1 (prev j.succ).2.2.2) ≤
          (1 / ((j.1 : ℝ) + 1)) * ((1 / 2 : ℝ) / (2 : ℝ) ^ k) := by
    intro k prev
    let prev_last := prev (Fin.last k)
    let ε_k : ℝ := 1 / ((k : ℝ) + 1)
    have hε_k : 0 < ε_k := by positivity
    let lam_k : ℕ → ℝ := Fourier.landauSeq ε_k
    let r₀ : ℝ := (1 / 2 : ℝ) / (2 : ℝ) ^ k
    have hr₀ : 0 < r₀ := by positivity
    have hU₀ : Metric.ball prev_last.1 r₀ ∈ 𝓝 prev_last.1 := Metric.ball_mem_nhds _ hr₀
    have hU_inter : (⋂ j : Fin k,
        (fun ψ : I0 ↦ evalGluingPoly ψ (prev j.castSucc).2.1 (prev j.succ).2.1
          (prev j.succ).2.2.1 (prev j.succ).2.2.2) ⁻¹'
          Metric.ball
            (evalGluingPoly prev_last.1 (prev j.castSucc).2.1 (prev j.succ).2.1
              (prev j.succ).2.2.1 (prev j.succ).2.2.2)
            ((1 / ((j.1 : ℝ) + 1)) * r₀)) ∈ 𝓝 prev_last.1 := by
      rw [Filter.iInter_mem]
      intro j
      have hrj : 0 < (1 / ((j.1 : ℝ) + 1)) * r₀ := by positivity
      exact (continuous_evalGluingPoly _ _ _ _).continuousAt.preimage_mem_nhds
        (Metric.ball_mem_nhds _ hrj)
    obtain ⟨W, hW_sub, hW_open, hprev_W⟩ := _root_.mem_nhds_iff.mp (Filter.inter_mem hU₀ hU_inter)
    have hres_dense := dense_of_mem_residual (residual_weighted_exponentials_landau hε_k)
    obtain ⟨φ_next, hφ_W, hφ_comp⟩ :=
      dense_iff_inter_open.mp hres_dense W hW_open ⟨prev_last.1, hprev_W⟩
    obtain ⟨hφ_ball, hφ_poly⟩ := hW_sub hφ_W
    have hχ_mem : χ k ∈ closure (Submodule.span ℂ
        (Set.range fun n : {n : ℕ // prev_last.2.1 < n} ↦ weightedExpI0 φ_next (lam_k n.1)) :
        Set I0) := hφ_comp prev_last.2.1 (χ k)
    obtain ⟨y, hy_span, hy_dist⟩ := Metric.mem_closure_iff.mp hχ_mem ε_k hε_k
    rw [dist_comm] at hy_dist
    obtain ⟨c₀, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hy_span
    let M : ℕ := max (prev_last.2.1 + 1) ((c₀.support.sup fun n ↦ n.1) + 1)
    have hN_lt_M : prev_last.2.1 < M :=
      lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
    let c_next : ℕ → ℂ := fun n ↦ if h : prev_last.2.1 < n then c₀ ⟨n, h⟩ else 0
    have hsum_eq : (c₀.sum fun n a ↦ a • weightedExpI0 φ_next (lam_k n.1)) =
        evalGluingPoly φ_next prev_last.2.1 M c_next lam_k := by
      dsimp only [Finsupp.sum, evalGluingPoly]
      refine Finset.sum_bij_ne_zero (fun n _ _ ↦ n.1) ?_ ?_ ?_ ?_
      · intro n hn _
        rw [Finset.mem_Ioo]
        refine ⟨n.2, lt_of_lt_of_le ?_ (le_max_right _ _)⟩
        exact Nat.lt_succ_of_le
          (Finset.le_sup (f := fun m : {m : ℕ // prev_last.2.1 < m} ↦ m.1) hn)
      · intro n₁ _ _ n₂ _ _ h
        exact Subtype.ext h
      · intro m hm hg_ne
        rw [Finset.mem_Ioo] at hm
        have hcm : c₀ ⟨m, hm.1⟩ ≠ 0 := fun h0 ↦ hg_ne (by simp [c_next, hm.1, h0])
        refine ⟨⟨m, hm.1⟩, Finsupp.mem_support_iff.mpr hcm, ?_, rfl⟩
        simpa [c_next, hm.1] using hg_ne
      · intro n _ _
        simp [c_next, n.2]
    refine ⟨φ_next, M, c_next, hN_lt_M, ?_, ?_, ?_⟩
    · rwa [← hsum_eq]
    · rw [dist_comm]
      exact le_of_lt (Metric.mem_ball.mp hφ_ball)
    · intro j
      have hj_mem : evalGluingPoly φ_next (prev j.castSucc).2.1 (prev j.succ).2.1
          (prev j.succ).2.2.1 (prev j.succ).2.2.2 ∈
          Metric.ball
            (evalGluingPoly prev_last.1 (prev j.castSucc).2.1 (prev j.succ).2.1
              (prev j.succ).2.2.1 (prev j.succ).2.2.2)
            ((1 / ((j.1 : ℝ) + 1)) * r₀) := by
        simpa using Set.mem_iInter.mp hφ_poly j
      rw [dist_comm]
      exact le_of_lt (Metric.mem_ball.mp hj_mem)
  choose step_φ step_M step_c hstep_spec using h_step
  let hist : ∀ k : ℕ, Fin (k + 1) → GluingStage :=
    Nat.rec
      (fun _ ↦ (0, 0, fun _ ↦ 0, fun n ↦ (n : ℝ)))
      (fun k prev ↦ Fin.snoc prev
        (step_φ k prev, step_M k prev, step_c k prev, Fourier.landauSeq (1 / ((k : ℝ) + 1))))
  have hhist_succ_cast : ∀ (k : ℕ) (i : Fin (k + 1)),
      hist (k + 1) i.castSucc = hist k i := fun k i ↦ Fin.snoc_castSucc _ _ i
  have hhist_succ_last : ∀ k : ℕ,
      hist (k + 1) (Fin.last (k + 1)) =
        (step_φ k (hist k), step_M k (hist k), step_c k (hist k),
          Fourier.landauSeq (1 / ((k : ℝ) + 1))) := fun k ↦ Fin.snoc_last _ _
  have hhist_le : ∀ {a b : ℕ} (hab : a ≤ b) (i : Fin (a + 1)),
      hist b (Fin.castLE (Nat.add_le_add_right hab 1) i) = hist a i := by
    intro a b hab
    induction hab with
    | refl => intro i; rfl
    | @step m hm ih =>
      intro i
      have hcast : Fin.castLE (Nat.add_le_add_right (Nat.le_succ_of_le hm) 1) i =
          (Fin.castLE (Nat.add_le_add_right hm 1) i).castSucc := by
        ext; rfl
      rw [hcast, hhist_succ_cast, ih i]
  let S : ℕ → GluingStage := fun k ↦ hist k (Fin.last k)
  have hhist_eq_S : ∀ (k : ℕ) (i : Fin (k + 1)), hist k i = S i.1 := by
    intro k i
    have hle : i.1 ≤ k := Nat.le_of_lt_succ i.2
    have hi_eq : i = Fin.castLE (Nat.add_le_add_right hle 1) (Fin.last i.1) := by
      ext; rfl
    conv_lhs => rw [hi_eq]
    exact hhist_le hle (Fin.last i.1)
  have hS_succ : ∀ k : ℕ,
      S (k + 1) =
        (step_φ k (hist k), step_M k (hist k), step_c k (hist k),
          Fourier.landauSeq (1 / ((k : ℝ) + 1))) := hhist_succ_last
  let φ_seq : ℕ → I0 := fun k ↦ (S k).1
  let N_seq : ℕ → ℕ := fun k ↦ (S k).2.1
  let P_eval : ℕ → I0 → I0 := fun k ψ ↦
    evalGluingPoly ψ (N_seq k) (N_seq (k + 1)) (S (k + 1)).2.2.1 (S (k + 1)).2.2.2
  have hstep_S : ∀ k : ℕ,
      N_seq k < N_seq (k + 1) ∧
      dist (P_eval k (φ_seq (k + 1))) (χ k) < 1 / ((k : ℝ) + 1) ∧
      dist (φ_seq k) (φ_seq (k + 1)) ≤ (1 / 2 : ℝ) / (2 : ℝ) ^ k ∧
      ∀ l : ℕ, l < k →
        dist (P_eval l (φ_seq k)) (P_eval l (φ_seq (k + 1))) ≤
          (1 / ((l : ℝ) + 1)) * ((1 / 2 : ℝ) / (2 : ℝ) ^ k) := by
    intro k
    obtain ⟨h1, h2, h3, h4⟩ := hstep_spec k (hist k)
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa only [N_seq, S, hS_succ k] using h1
    · simpa only [P_eval, N_seq, φ_seq, S, hS_succ k] using h2
    · simpa only [φ_seq, S, hS_succ k] using h3
    · intro l hlk
      let j : Fin k := ⟨l, hlk⟩
      have hj1 : hist k j.castSucc = S l := hhist_eq_S k j.castSucc
      have hj2 : hist k j.succ = S (l + 1) := hhist_eq_S k j.succ
      have hj_last : hist k (Fin.last k) = S k := rfl
      have h4j := h4 j
      rw [hj1, hj2, hj_last] at h4j
      simpa only [P_eval, N_seq, φ_seq, S, hS_succ k, j] using h4j
  have hN_strict : StrictMono N_seq := strictMono_nat_of_lt_succ fun k ↦ (hstep_S k).1
  have hφ_cauchy : CauchySeq φ_seq :=
    cauchySeq_of_le_geometric_two (C := 1) fun k ↦ (hstep_S k).2.2.1
  obtain ⟨φ, hφ_lim⟩ := cauchySeq_tendsto_of_complete hφ_cauchy
  have hP_approx : ∀ k : ℕ, dist (P_eval k φ) (χ k) < 2 / ((k : ℝ) + 1) := by
    intro k
    have hP_lim : Tendsto (fun m : ℕ ↦ P_eval k (φ_seq (k + 1 + m))) atTop (𝓝 (P_eval k φ)) := by
      have hshift : Tendsto (fun m : ℕ ↦ φ_seq (k + 1 + m)) atTop (𝓝 φ) := by
        have hcomp := hφ_lim.comp (tendsto_add_atTop_nat (k + 1))
        simpa only [Function.comp_def, Nat.add_comm (k + 1)] using hcomp
      exact ((continuous_evalGluingPoly _ _ _ _).tendsto φ).comp hshift
    have hP_step : ∀ m : ℕ,
        dist (P_eval k (φ_seq (k + 1 + m))) (P_eval k (φ_seq (k + 1 + (m + 1)))) ≤
          ((1 / ((k : ℝ) + 1)) / (2 : ℝ) ^ (k + 1)) / 2 / (2 : ℝ) ^ m := by
      intro m
      have hlt : k < k + 1 + m := by omega
      have hbd := (hstep_S (k + 1 + m)).2.2.2 k hlt
      have heq : (1 / ((k : ℝ) + 1)) * ((1 / 2 : ℝ) / (2 : ℝ) ^ (k + 1 + m)) =
          ((1 / ((k : ℝ) + 1)) / (2 : ℝ) ^ (k + 1)) / 2 / (2 : ℝ) ^ m := by
        rw [pow_add]
        ring
      exact hbd.trans_eq heq
    have hdist_tail : dist (P_eval k (φ_seq (k + 1))) (P_eval k φ) ≤
        ((1 / ((k : ℝ) + 1)) / (2 : ℝ) ^ (k + 1)) / (2 : ℝ) ^ 0 :=
      dist_le_of_le_geometric_two_of_tendsto hP_step hP_lim 0
    have htail_lt : dist (P_eval k (φ_seq (k + 1))) (P_eval k φ) ≤ 1 / ((k : ℝ) + 1) := by
      refine hdist_tail.trans ?_
      rw [pow_zero, div_one]
      have h2pow : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := one_le_pow₀ (by norm_num)
      exact div_le_self (by positivity) h2pow
    calc dist (P_eval k φ) (χ k)
        ≤ dist (P_eval k φ) (P_eval k (φ_seq (k + 1))) +
            dist (P_eval k (φ_seq (k + 1))) (χ k) := dist_triangle _ _ _
      _ = dist (P_eval k (φ_seq (k + 1))) (P_eval k φ) +
            dist (P_eval k (φ_seq (k + 1))) (χ k) := by rw [dist_comm]
      _ < 1 / ((k : ℝ) + 1) + 1 / ((k : ℝ) + 1) :=
          add_lt_add_of_le_of_lt htail_lt (hstep_S k).2.1
      _ = 2 / ((k : ℝ) + 1) := by ring
  let inInterval : ℕ → Prop := fun n ↦ ∃ k : ℕ, N_seq k < n ∧ n < N_seq (k + 1)
  let lam : ℕ → ℝ := fun n ↦
    if h : inInterval n then (S (Classical.choose h + 1)).2.2.2 n else (n : ℝ)
  have hlam_eq_on : ∀ {k n : ℕ}, N_seq k < n → n < N_seq (k + 1) →
      lam n = (S (k + 1)).2.2.2 n := by
    intro k n hlo hhi
    have hex : inInterval n := ⟨k, hlo, hhi⟩
    have h_eq : lam n = (S (Classical.choose hex + 1)).2.2.2 n := by
      dsimp only [lam]
      exact dite_eq_left_of_eq_true (eq_true hex)
    obtain ⟨hlo', hhi'⟩ := Classical.choose_spec hex
    have hk_eq : Classical.choose hex = k := by
      rcases lt_trichotomy (Classical.choose hex) k with hlt | heq | hgt
      · have hle : N_seq (Classical.choose hex + 1) ≤ N_seq k :=
          hN_strict.monotone (Nat.succ_le_of_lt hlt)
        omega
      · exact heq
      · have hle : N_seq (k + 1) ≤ N_seq (Classical.choose hex) :=
          hN_strict.monotone (Nat.succ_le_of_lt hgt)
        omega
    rw [h_eq, hk_eq]
  have hlam_tendsto : Tendsto (fun n : ℕ ↦ lam n - (n : ℝ)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨K, hK⟩ := exists_nat_gt (1 / ε)
    refine ⟨N_seq K, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero]
    by_cases hex : inInterval n
    · obtain ⟨k, hlo, hhi⟩ := hex
      have hK_le_k : K ≤ k := by
        by_contra hlt
        push Not at hlt
        have hle : N_seq (k + 1) ≤ N_seq K := hN_strict.monotone (Nat.succ_le_of_lt hlt)
        omega
      rw [hlam_eq_on hlo hhi]
      have hSlam : (S (k + 1)).2.2.2 = Fourier.landauSeq (1 / ((k : ℝ) + 1)) := by
        rw [hS_succ k]
      rw [hSlam]
      have habs := Fourier.abs_landauSeq_sub_lt (by positivity : 0 < 1 / ((k : ℝ) + 1)) n
      refine habs.trans ?_
      have hεK : 1 < (K : ℝ) * ε := (div_lt_iff₀ hε).mp hK
      have hkK : (K : ℝ) < (k : ℝ) + 1 := by
        have : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hK_le_k
        linarith
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    · have h_eq : lam n = (n : ℝ) := dite_eq_right_iff.mpr fun h ↦ (hex h).elim
      rw [h_eq, sub_self, abs_zero]
      exact hε
  refine ⟨lam, φ, hlam_tendsto, fun N ↦ ?_⟩
  intro f
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨_, ⟨j, rfl⟩, hj_dist⟩ := Metric.mem_closure_iff.mp (hχ₀_dense f) (ε / 2) (half_pos hε)
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (4 / ε)
  let m : ℕ := max (N + 1) M₀
  let k : ℕ := Nat.pair j m
  have hm_le_k : m ≤ k := Nat.right_le_pair j m
  have hN_lt_k : N < k := lt_of_lt_of_le (Nat.lt_succ_self N) ((le_max_left _ _).trans hm_le_k)
  have hM₀_le_k : M₀ ≤ k := (le_max_right _ _).trans hm_le_k
  have hN_lt_Nk : N < N_seq k := lt_of_lt_of_le hN_lt_k (hN_strict.id_le k)
  have hχ_k : χ k = χ₀ j := by
    dsimp only [χ, k]
    rw [Nat.unpair_pair]
  have hPk_eq : P_eval k φ =
      ∑ n ∈ Finset.Ioo (N_seq k) (N_seq (k + 1)),
        (S (k + 1)).2.2.1 n • weightedExpI0 φ (lam n) := by
    dsimp only [P_eval, evalGluingPoly]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [Finset.mem_Ioo] at hn
    rw [hlam_eq_on hn.1 hn.2]
  have hPk_mem : P_eval k φ ∈ Submodule.span ℂ
      (Set.range fun n : {n : ℕ // N < n} ↦ weightedExpI0 φ (lam n.1)) := by
    rw [hPk_eq]
    refine Submodule.sum_mem _ fun n hn ↦ Submodule.smul_mem _ _ ?_
    rw [Finset.mem_Ioo] at hn
    exact Submodule.subset_span ⟨⟨n, lt_trans hN_lt_Nk hn.1⟩, rfl⟩
  have h2k_lt : 2 / ((k : ℝ) + 1) < ε / 2 := by
    have h4_lt : 4 < (M₀ : ℝ) * ε := (div_lt_iff₀ hε).mp hM₀
    have hM₀_k : (M₀ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hM₀_le_k
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  refine ⟨P_eval k φ, hPk_mem, ?_⟩
  calc dist f (P_eval k φ)
      ≤ dist f (χ₀ j) + dist (χ₀ j) (P_eval k φ) := dist_triangle _ _ _
    _ = dist f (χ₀ j) + dist (P_eval k φ) (χ k) := by rw [← hχ_k, dist_comm (χ k)]
    _ < ε / 2 + 2 / ((k : ℝ) + 1) := add_lt_add hj_dist (hP_approx k)
    _ < ε / 2 + ε / 2 := add_lt_add_right h2k_lt _
    _ = ε := add_halves ε

end Papers.arxiv_2401_15588
