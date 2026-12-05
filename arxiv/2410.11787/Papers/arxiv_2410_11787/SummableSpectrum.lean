module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valery V. Ryzhikov, "Non-recurrence and
   divergent $\bf ({p(n)},{q(n)})$-averages for deterministic automorphisms", arXiv:2410.11787,
   https://arxiv.org/abs/2410.11787. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.LectureErgodicTransformations.Mixing
public import PaperLib.Analysis.Spectral.LebesgueDecomposition.Basic
public import PaperLib.Analysis.Spectral.LebesgueDecomposition.Decomposition
public import PaperLib.Dynamics.Ergodic.KoopmanSpectrum
public import PaperLib.Dynamics.KoopmanOperator.Basic
public import PaperLib.Dynamics.KoopmanOperator.SpectralMeasure
public import Papers.arxiv_2410_11787.PoissonMixing
public import Papers.arxiv_2410_11787.UnitarySpectrum

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.Representation.DiagonalMeasure
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv

/-!
# Summable Spectral Correlations, Power/Conjugacy Transfer, and Product $L^2$ Helpers

Formalizes Section 4 spectral tools for `arXiv:2410.11787`:
1. Fejér $\ell^1$ summability criterion (`mem_absolutelyContinuousSubspace_of_summable_inner`) and
   strictly diagonally dominant mutual absolute continuity with Lebesgue measure on `(-π, π]`
   (`mutualAC_restrict_Ioc_of_summable_diag_dominant`).
2. Positive-power and unitary-conjugacy transfer (`unitarySpectralPVM_pow_diag`,
   `mem_continuousSubspace_pow_of_mem`, `mem_singularSubspace_pow_of_mem`,
   `mem_singularContinuousSubspace_pow_of_mem`, `unitarySpectralPVM_angle_diag_conj`).
3. General zero-mean subspace `zeroMeanSubspace`, `zeroMeanOp`, weak-mixing continuous spectrum, and
   measurable conjugacy `equivZeroMeanL2`.
4. Product $L^2$ coordinate-1 lift (`lpLiftFst`) and pure tensor product (`lpProd`) helpers.

## Main declarations

- `Papers.«arxiv-2410.11787».mem_absolutelyContinuousSubspace_of_summable_inner`,
  `Papers.«arxiv-2410.11787».mutualAC_restrict_Ioc_of_summable_diag_dominant`: $\ell^1$ Fejér
  criteria for absolute continuity and mutual equivalence with Lebesgue measure on `(-π, π]`.
- `Papers.«arxiv-2410.11787».mem_singularContinuousSubspace_pow_of_mem`,
  `Papers.«arxiv-2410.11787».zeroMeanSubspace`, `Papers.«arxiv-2410.11787».zeroMeanOp`,
  `Papers.«arxiv-2410.11787».equivZeroMeanL2`, `Papers.«arxiv-2410.11787».lpLiftFst`,
  `Papers.«arxiv-2410.11787».lpProd`.

## Source correspondence

Supports the spectral part of Section 4 (`main.tex` lines 43, 180–210) of `arXiv:2410.11787`.
-/

public section
noncomputable section
open Complex Filter Function MeasureTheory ProbabilityTheory Set TauCeti
open scoped ComplexConjugate ENNReal InnerProductSpace Topology
namespace Papers.arxiv_2410_11787
private abbrev S1 := Metric.sphere (0 : ℂ) 1

/-! ### 1. Fejér $\ell^1$ Summability Implies Absolutely Continuous Spectrum -/
section FejerAbsoluteContinuity
private lemma sphere_coe_ne_zero (z : S1) : (z : ℂ) ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp z.2]; exact one_ne_zero)
private lemma sphere_coe_inv_eq_star (z : S1) : (z : ℂ)⁻¹ = star (z : ℂ) := by
  rw [Complex.inv_def, Complex.normSq_eq_norm_sq, mem_sphere_zero_iff_norm.mp z.2]; simp
private lemma norm_exp_I_int_mul (m : ℤ) (θ : ℝ) : ‖exp (I * (m : ℂ) * θ)‖ = 1 := by
  rw [show I * (m : ℂ) * θ = ((m * θ : ℝ) : ℂ) * I by push_cast; ring, norm_exp_ofReal_mul_I]
private def circlePt (θ : ℝ) : S1 := ⟨exp (I * θ), by simp⟩
private def circleZPow (k : ℤ) : C(S1, ℂ) :=
  ⟨fun z ↦ (z : ℂ) ^ k, continuous_subtype_val.zpow₀ k fun z ↦ Or.inl (sphere_coe_ne_zero z)⟩
private lemma integrable_sphere {g : S1 → ℂ} (hg : Continuous g) (m : Measure S1)
    [IsFiniteMeasure m] : Integrable g m := hg.integrable_of_hasCompactSupport (.of_compactSpace _)
private lemma intervalIntegral_exp_I_int_mul (n : ℤ) : ∫ θ in (-Real.pi)..Real.pi,
    exp (I * (n : ℂ) * θ) = if n = 0 then (2 * Real.pi : ℂ) else 0 := by
  have h := intervalIntegral_spectralDensityApprox (fun _ ↦ 1) (fun j ↦ if j = n then 1 else 0)
    n.natAbs
  simp only [spectralDensityApprox_def, ofReal_one, one_mul, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_Icc, show -(n.natAbs : ℤ) ≤ n ∧ n ≤ n.natAbs by omega,
    and_self, ite_true, mul_one] at h; simpa [eq_comm] using h
private lemma sum_fejer_product (N : ℕ) (z : S1) (θ : ℝ) : ((‖∑ k ∈ Finset.range (N + 1),
    (z : ℂ) ^ k * exp (-I * (k : ℂ) * θ)‖ ^ 2 : ℝ) : ℂ) = ∑ m ∈ Finset.Icc (-(N : ℤ)) N,
      ((N + 1 - m.natAbs : ℕ) : ℂ) * (z : ℂ) ^ (-m) * exp (I * (m : ℂ) * θ) := by
  let f : ℤ → ℂ := fun m ↦ (z : ℂ) ^ (-m) * exp (I * (m : ℂ) * θ)
  have hterm (k l : ℕ) : ((z : ℂ) ^ k * exp (-I * (k : ℂ) * θ)) * star ((z : ℂ) ^ l *
      exp (-I * (l : ℂ) * θ)) = f ((l : ℤ) - k) := by
    rw [star_mul, star_pow, ← sphere_coe_inv_eq_star z, inv_pow, ← zpow_natCast _ l, ← zpow_neg,
      star_def, ← exp_conj]; simp only [map_mul, map_neg, conj_I, map_natCast, conj_ofReal,
      neg_neg]; rw [mul_comm (exp _), ← zpow_natCast _ k, mul_mul_mul_comm,
      ← zpow_add₀ (sphere_coe_ne_zero z), ← exp_add]; congr 2 <;> push_cast <;> ring
  rw [ofReal_pow, ← mul_conj', ← star_def, star_sum, Finset.sum_mul]; simp_rw [Finset.mul_sum,
    hterm]; rw [← Finset.sum_product', ← Finset.sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ ↦
      (p.2 : ℤ) - p.1) (t := Finset.Icc (-(N : ℤ)) N) fun _ hp ↦ by
      simp only [Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hp ⊢; omega]
  refine Finset.sum_congr rfl fun m hm ↦ ?_; rw [Finset.mem_Icc] at hm
  rw [Finset.sum_congr rfl fun _ hi ↦ congrArg f (Finset.mem_filter.mp hi).2, Finset.sum_const,
    nsmul_eq_mul, mul_assoc]; congr 2; rw [← Finset.card_range (N + 1 - m.natAbs)]
  refine Finset.card_nbij' (fun p ↦ min p.1 p.2) (fun i ↦ if 0 ≤ m then (i, i + m.natAbs) else
    (i + m.natAbs, i)) ?_ ?_ ?_ ?_ <;> intro _ hx <;> simp only [Finset.mem_coe,
      Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hx ⊢ <;>
    (try split_ifs) <;> (try dsimp only) <;> first | omega | (ext <;> omega)
private lemma sphere_measure_eq_of_zpow (m₁ m₂ : Measure S1) [IsFiniteMeasure m₁]
    [IsFiniteMeasure m₂] (hz : ∀ k : ℤ, ∫ z, circleZPow k z ∂m₁ = ∫ z, circleZPow k z ∂m₂) :
    m₁ = m₂ := by
  let V := Submodule.span ℂ (Set.range circleZPow)
  have h1 : (1 : C(S1, ℂ)) = circleZPow 0 := ContinuousMap.ext fun _ ↦ by simp [circleZPow]
  have hmul : V * V ≤ V := by
    rw [Submodule.span_mul_span, Submodule.span_le]; rintro _ ⟨_, ⟨k, rfl⟩, _, ⟨l, rfl⟩, rfl⟩
    dsimp only; rw [show circleZPow k * circleZPow l = circleZPow (k + l) from ContinuousMap.ext
      fun z ↦ (zpow_add₀ (sphere_coe_ne_zero z) k l).symm]; exact Submodule.subset_span ⟨_, rfl⟩
  let A : StarSubalgebra ℂ C(S1, ℂ) :=
    { carrier := (V : Set _), one_mem' := h1 ▸ Submodule.subset_span ⟨0, rfl⟩
      add_mem' := V.add_mem, zero_mem' := V.zero_mem
      mul_mem' := fun ha hb ↦ hmul (Submodule.mul_mem_mul ha hb)
      algebraMap_mem' := fun c ↦ (Algebra.algebraMap_eq_smul_one (A := C(S1, ℂ)) c).symm ▸
        h1 ▸ V.smul_mem c (Submodule.subset_span ⟨0, rfl⟩)
      star_mem' := fun {f} hf ↦ Submodule.span_induction (p := fun g _ ↦ star g ∈ V) (fun _ h ↦ by
        obtain ⟨k, rfl⟩ := h; exact (ContinuousMap.ext fun z ↦ by
          change star ((z : ℂ) ^ k) = (z : ℂ) ^ (-k)
          rw [star_zpow₀, ← sphere_coe_inv_eq_star z, inv_zpow, zpow_neg] :
          star (circleZPow k) = circleZPow (-k)) ▸ Submodule.subset_span ⟨-k, rfl⟩)
        (by simp) (fun _ _ _ _ a b ↦ by rw [star_add]; exact V.add_mem a b)
        (fun c _ _ a ↦ by rw [star_smul]; exact V.smul_mem (star c) a) hf }
  have htop := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A
    fun _ _ hne ↦ ⟨⇑(circleZPow 1), ⟨circleZPow 1, Submodule.subset_span ⟨1, rfl⟩, rfl⟩,
      fun h ↦ hne (Subtype.ext (by simpa [circleZPow] using h))⟩
  let I (m : Measure S1) [IsFiniteMeasure m] : C(S1, ℂ) →L[ℂ] ℂ := LinearMap.mkContinuous
    { toFun := fun g ↦ ∫ z, g z ∂m, map_smul' := fun c _ ↦ integral_smul c _
      map_add' := fun g₁ g₂ ↦ integral_add (integrable_sphere g₁.continuous m)
        (integrable_sphere g₂.continuous m) } (m.real Set.univ) fun g ↦
    (norm_integral_le_of_norm_le_const (.of_forall g.norm_coe_le_norm)).trans_eq (mul_comm _ _)
  have hker : V.topologicalClosure ≤ (I m₁ - I m₂).ker := Submodule.topologicalClosure_minimal _
    (Submodule.span_le.mpr <| by rintro _ ⟨k, rfl⟩; exact sub_eq_zero.mpr (hz k))
    (I m₁ - I m₂).isClosed_ker
  exact ext_of_forall_integral_eq_of_IsFiniteMeasure fun g ↦ by
    let gc : C(S1, ℂ) := ⟨fun z ↦ (g z : ℂ), continuous_ofReal.comp g.continuous⟩
    simpa [I, gc, integral_complex_ofReal] using congrArg Complex.re <| sub_eq_zero.mp <| hker
      (show gc ∈ (A.topologicalClosure : Set _) by rw [htop]; trivial)

private lemma diag_eq_withDensity_of_summable_inner {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H))
    (ξ : H) (hsum : Summable fun n : ℕ ↦ ‖⟪(U ^ n) ξ, ξ⟫_ℂ‖) :
    ∃ h : ℝ → ℝ, Continuous h ∧ (∀ θ : ℝ, 0 ≤ h θ) ∧
      (∀ θ : ℝ, (2 * Real.pi)⁻¹ * (‖ξ‖ ^ 2 - 2 * ∑' k : ℕ, ‖⟪(U ^ (k + 1)) ξ, ξ⟫_ℂ‖) ≤ h θ) ∧
      ((unitarySpectralPVM U hU).map circleArg measurable_circleArg).diag ξ =
        (volume.restrict (Set.Ioc (-Real.pi) Real.pi)).withDensity
          fun θ ↦ ENNReal.ofReal (h θ) := by
  let μS := (unitarySpectralPVM U hU).diag ξ
  let a : ℤ → ℂ := fun m ↦ ∫ z : S1, (z : ℂ) ^ (-m) ∂μS
  have ha_pos (n : ℕ) : ‖a (n : ℤ)‖ = ‖⟪(U ^ n) ξ, ξ⟫_ℂ‖ := by
    dsimp only [a, μS]
    simp_rw [zpow_neg, zpow_natCast, ← inv_pow, sphere_coe_inv_eq_star,
      ← inner_unitary_pow_left U hU n ξ]
  have ha_neg (n : ℕ) : ‖a (-(n : ℤ))‖ = ‖⟪(U ^ n) ξ, ξ⟫_ℂ‖ := by
    dsimp only [a, μS]
    simp_rw [neg_neg, zpow_natCast, ← inner_unitary_pow_right U hU n ξ, norm_inner_symm]
  have ha_sum : Summable fun m : ℤ ↦ ‖a m‖ := summable_int_iff_summable_nat_and_neg.mpr
    ⟨hsum.congr fun n ↦ (ha_pos n).symm, hsum.congr fun n ↦ (ha_neg n).symm⟩
  let σ : ℕ → ℝ → ℝ := fun N θ ↦ (2 * Real.pi * (N + 1 : ℝ))⁻¹ * ∫ z : S1,
    ‖∑ k ∈ Finset.range (N + 1), (z : ℂ) ^ k * exp (-I * (k : ℂ) * θ)‖ ^ 2 ∂μS
  have hσ_eq (N : ℕ) (θ : ℝ) : ((σ N θ : ℝ) : ℂ) = (2 * Real.pi : ℂ)⁻¹ * ∑ m ∈ Finset.Icc
      (-(N : ℤ)) N, ((1 - (m.natAbs : ℝ) / (N + 1 : ℝ) : ℝ) : ℂ) * a m *
      exp (I * (m : ℂ) * θ) := by
    simp only [σ, ofReal_mul, ofReal_inv, ofReal_ofNat, ofReal_add, ofReal_natCast, ofReal_one]
    rw [mul_inv, mul_assoc]; congr 1; rw [← integral_complex_ofReal]; simp_rw [sum_fejer_product]
    rw [integral_finsetSum (Finset.Icc (-(N : ℤ)) N) (f := fun m (z : S1) ↦ ((N + 1 - m.natAbs :
      ℕ) : ℂ) * (z : ℂ) ^ (-m) * exp (I * (m : ℂ) * θ)) fun m _ ↦ integrable_sphere
      (((circleZPow (-m)).continuous.const_mul _).mul_const _) μS, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_; rw [Finset.mem_Icc] at hm
    simp_rw [mul_assoc, integral_const_mul, ← mul_assoc]; rw [integral_mul_const, ← mul_assoc]
    dsimp only [a]; rw [Nat.cast_sub (by omega)]; push_cast
    field_simp [Nat.cast_add_one_ne_zero N]
  let hℂ : ℝ → ℂ := fun θ ↦ (2 * Real.pi : ℂ)⁻¹ * ∑' m : ℤ, a m * exp (I * (m : ℂ) * θ)
  have htend_σ (θ : ℝ) : Tendsto (fun N ↦ ((σ N θ : ℝ) : ℂ)) atTop (𝓝 (hℂ θ)) := by
    let c : ℕ → ℤ → ℂ := fun N m ↦
      ((1 - (m.natAbs : ℝ) / (N + 1 : ℝ) : ℝ) : ℂ) * a m * exp (I * (m : ℂ) * θ)
    let F : ℕ → ℤ → ℂ := fun N m ↦ if m ∈ Finset.Icc (-(N : ℤ)) N then c N m else 0
    have hlim (m : ℤ) : Tendsto (fun N ↦ c N m) atTop (𝓝 (a m * exp (I * (m : ℂ) * θ))) := by
      have hr : Tendsto (fun N : ℕ ↦ (1 : ℝ) - m.natAbs / ((N : ℝ) + 1)) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_const_nhds (x :=
          (m.natAbs : ℝ))).div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      simpa [c] using (((continuous_ofReal.tendsto 1).comp hr).mul tendsto_const_nhds).mul
        tendsto_const_nhds
    refine (tendsto_const_nhds.mul (tendsto_tsum_of_dominated_convergence (f := F) ha_sum
      (fun m ↦ (hlim m).congr' ((eventually_atTop.mpr ⟨m.natAbs, fun _ hN ↦ Finset.mem_Icc.mpr
        ⟨by omega, by omega⟩⟩).mono fun _ hN ↦ (ite_eq_left_iff.mpr fun h ↦ absurd hN h).symm))
      (.of_forall fun N m ↦ by
        dsimp only [F, c]; split_ifs with hm
        · rw [Finset.mem_Icc] at hm; rw [norm_mul, norm_mul, norm_real, norm_exp_I_int_mul,
            mul_one, Real.norm_of_nonneg (sub_nonneg.mpr <| div_le_one_of_le₀ (by exact_mod_cast
            (by omega : m.natAbs ≤ N + 1)) (by positivity))]
          exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (by positivity))
        · simp))).congr fun N ↦ ?_
    rw [hσ_eq N θ, tsum_eq_sum (s := Finset.Icc (-(N : ℤ)) N) fun _ hm ↦ ite_eq_right_iff.mpr
      fun h ↦ absurd h hm]
    exact congrArg _ (Finset.sum_congr rfl fun _ hm ↦ ite_eq_left_iff.mpr fun h ↦ absurd hm h)
  let h : ℝ → ℝ := fun θ ↦ (hℂ θ).re
  have hh_cont : Continuous h := continuous_re.comp <| continuous_const.mul <| continuous_tsum
    (fun _ ↦ by fun_prop) ha_sum fun _ _ ↦ by rw [norm_mul, norm_exp_I_int_mul, mul_one]
  have hh_nonneg (θ : ℝ) : 0 ≤ h θ := ge_of_tendsto ((continuous_re.tendsto _).comp (htend_σ θ))
    (.of_forall fun _ ↦ mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _))
  have hh_low (θ : ℝ) : (2 * Real.pi)⁻¹ * (‖ξ‖ ^ 2 -
      2 * ∑' k : ℕ, ‖⟪(U ^ (k + 1)) ξ, ξ⟫_ℂ‖) ≤ h θ := by
    refine ge_of_tendsto ((continuous_re.tendsto _).comp (htend_σ θ)) (.of_forall fun N ↦ ?_)
    dsimp only [Function.comp_def]; rw [ofReal_re]
    let S := Finset.Icc (-(N : ℤ)) N
    let g : ℤ → ℂ := fun m ↦ ((1 - (m.natAbs : ℝ) / (N + 1 : ℝ) : ℝ) : ℂ) * a m *
      exp (I * (m : ℂ) * θ)
    have ha0 : a 0 = ((‖ξ‖ ^ 2 : ℝ) : ℂ) := by
      have h0 := inner_unitary_pow_right U hU 0 ξ
      simp only [pow_zero, one_apply_eq_self] at h0
      dsimp only [a, μS]
      rw [show (fun z : S1 ↦ (z : ℂ) ^ (-(0 : ℤ))) = fun _ : S1 ↦ (1 : ℂ) from
        funext fun _ ↦ by simp, ← h0, inner_self_eq_norm_sq_to_K, ofReal_pow]
      simp
    have h0S : (0 : ℤ) ∈ S := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hg0 : g 0 = ((‖ξ‖ ^ 2 : ℝ) : ℂ) := by simp [g, ha0]
    have hsumS : ∑ m ∈ S, g m = ((‖ξ‖ ^ 2 : ℝ) : ℂ) + ∑ m ∈ S.erase 0, g m := by
      rw [← Finset.add_sum_erase S g h0S, hg0]
    have hσ_re : σ N θ = (2 * Real.pi)⁻¹ * (∑ m ∈ S, g m).re := by
      have hc := congrArg Complex.re (hσ_eq N θ)
      rwa [ofReal_re, show (2 * Real.pi : ℂ)⁻¹ = (((2 * Real.pi : ℝ)⁻¹ : ℝ) : ℂ) from
        (by push_cast; rfl), re_ofReal_mul] at hc
    have hre_bnd : -(∑ m ∈ S.erase 0, g m).re ≤ ‖∑ m ∈ S.erase 0, g m‖ :=
      (neg_le_abs _).trans (abs_re_le_norm _)
    have hnorm_sum : ‖∑ m ∈ S.erase 0, g m‖ ≤ ∑ m ∈ S.erase 0, ‖a m‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_)
      have hmS := Finset.mem_Icc.mp (Finset.mem_of_mem_erase hm)
      dsimp only [g]
      rw [norm_mul, norm_mul, norm_real, norm_exp_I_int_mul, mul_one,
        Real.norm_of_nonneg (sub_nonneg.mpr <| div_le_one_of_le₀ (by exact_mod_cast
          (by omega : m.natAbs ≤ N + 1)) (by positivity))]
      exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (by positivity))
    have ha_erase : ∑ m ∈ S.erase 0, ‖a m‖ ≤ 2 * ∑' k : ℕ, ‖⟪(U ^ (k + 1)) ξ, ξ⟫_ℂ‖ := by
      let s₁ := (Finset.range N).image fun k : ℕ ↦ ((k + 1 : ℕ) : ℤ)
      let s₂ := (Finset.range N).image fun k : ℕ ↦ -((k + 1 : ℕ) : ℤ)
      have hsub : S.erase 0 ⊆ s₁ ∪ s₂ := by
        intro m hm
        obtain ⟨hm0, hmS⟩ := Finset.mem_erase.mp hm
        rw [Finset.mem_Icc] at hmS; rw [Finset.mem_union]
        by_cases hpos : 0 < m
        · left; refine Finset.mem_image.mpr ⟨m.natAbs - 1, Finset.mem_range.mpr (by omega), ?_⟩
          omega
        · right; refine Finset.mem_image.mpr ⟨m.natAbs - 1, Finset.mem_range.mpr (by omega), ?_⟩
          omega
      have hdisj : Disjoint s₁ s₂ := Finset.disjoint_left.mpr fun m h1 h2 ↦ by
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨_, _, h2'⟩ := Finset.mem_image.mp h2
        omega
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ norm_nonneg _).trans ?_
      rw [Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h ↦ by omega),
        Finset.sum_image (fun _ _ _ _ h ↦ by omega)]
      simp_rw [ha_pos, ha_neg]
      rw [← two_mul]
      exact mul_le_mul_of_nonneg_left (((summable_nat_add_iff 1).mpr hsum).sum_le_tsum
        (Finset.range N) fun _ _ ↦ norm_nonneg _) (by positivity)
    rw [hσ_re, hsumS, add_re, ofReal_re]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hh_coe (θ : ℝ) : (h θ : ℂ) = hℂ θ := Complex.ext rfl <| by
    rw [ofReal_im]; exact (tendsto_nhds_unique ((continuous_im.tendsto _).comp (htend_σ θ))
      (by simp [comp_def])).symm
  let J := Set.Ioc (-Real.pi) Real.pi
  have hmoments (k : ℤ) : ∫ θ in J, (h θ : ℂ) * exp (I * (k : ℂ) * θ) =
      ∫ z : S1, (z : ℂ) ^ k ∂μS := by
    let F : ℤ → ℝ → ℂ := fun m θ ↦ a m * exp (I * ((m + k : ℤ) : ℂ) * θ)
    have hF_sum : Summable fun m : ℤ ↦ ∫ θ in J, ‖F m θ‖ := by
      simp_rw [show ∀ m θ, ‖F m θ‖ = ‖a m‖ from fun _ _ ↦ by
        dsimp only [F]; rw [norm_mul, norm_exp_I_int_mul, mul_one], integral_const, smul_eq_mul]
      exact ha_sum.mul_left _
    simp_rw [show ∀ θ : ℝ, (h θ : ℂ) * exp (I * (k : ℂ) * θ) = (2 * Real.pi : ℂ)⁻¹ *
      ∑' m : ℤ, F m θ from fun θ ↦ by
        rw [hh_coe θ]; dsimp only [hℂ, F]; rw [mul_assoc, ← tsum_mul_right]
        exact congrArg _ (tsum_congr fun m ↦ by rw [show I * ((m + k : ℤ) : ℂ) * θ =
          I * (m : ℂ) * θ + I * (k : ℂ) * θ by push_cast; ring, exp_add]; ring)]
    rw [integral_const_mul, ← integral_tsum_of_summable_integral_norm (fun m ↦
      (Continuous.integrableOn_Icc (by dsimp only [F]; fun_prop)).mono_set Ioc_subset_Icc_self)
      hF_sum, tsum_congr fun m ↦ show ∫ θ in J, F m θ = if m = -k then (2 * Real.pi : ℂ) *
        a (-k) else 0 from by
      dsimp only [F]; rw [integral_const_mul, ← intervalIntegral.integral_of_le (by
        linarith [Real.pi_pos]), intervalIntegral_exp_I_int_mul]
      split_ifs with h1 h2 <;> first | omega | (subst h2; ring) | simp,
      tsum_ite_eq, inv_mul_cancel_left₀ (by simp [Real.pi_ne_zero])]; dsimp only [a]; rw [neg_neg]
  let ν : Measure ℝ := (volume.restrict J).withDensity fun θ ↦ ENNReal.ofReal (h θ)
  have hν_fin : IsFiniteMeasure ν := ⟨by
    dsimp only [ν]; rw [withDensity_apply _ .univ, Measure.restrict_univ]
    simp_rw [← Real.eNorm_of_nonneg (hh_nonneg _)]
    exact (hh_cont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).2⟩
  have hφ_cont : Continuous circlePt := Continuous.subtype_mk (by fun_prop) _
  have hmap_eq : Measure.map circlePt ν = μS := sphere_measure_eq_of_zpow _ _ fun k ↦ by
    rw [integral_map hφ_cont.measurable.aemeasurable (circleZPow k).continuous.aestronglyMeasurable]
    dsimp only [ν, circleZPow, ContinuousMap.coe_mk]
    rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop) (.of_forall fun _ ↦
      ENNReal.ofReal_lt_top), ← hmoments k]; refine integral_congr_ae (.of_forall fun θ ↦ ?_)
    dsimp only; rw [ENNReal.toReal_ofReal (hh_nonneg θ), real_smul]
    change _ * (exp (I * θ)) ^ k = _; rw [← exp_int_mul]; congr 2; ring
  have hae : ∀ᵐ θ ∂ν, θ ∈ J := (Measure.ae_le_iff_absolutelyContinuous.mpr
    (withDensity_absolutelyContinuous _ _)) (ae_restrict_mem measurableSet_Ioc)
  refine ⟨h, hh_cont, hh_nonneg, hh_low, ?_⟩
  rw [ProjValMeasure.map_diag]
  change Measure.map circleArg μS = ν
  rw [← hmap_eq, Measure.map_map measurable_circleArg hφ_cont.measurable, Measure.map_congr
    (hae.mono fun θ hθ ↦ by
      change circleArg (circlePt θ) = θ; rw [circleArg_def, show (circlePt θ : ℂ) = exp ((θ : ℂ)
        * I) by simp [circlePt, mul_comm], arg_exp_mul_I]
      exact (toIocMod_eq_self Real.two_pi_pos).mpr (by simpa [J, two_mul] using hθ)),
    Measure.map_id']

/-- **Fejér $\ell^1$ summability criterion**: `∑ n, ‖⟪(U ^ n) ξ, ξ⟫_ℂ‖ < ∞` implies `ξ` is in the
absolutely continuous spectral subspace of `((unitarySpectralPVM U hU).map circleArg _)`. -/
theorem mem_absolutelyContinuousSubspace_of_summable_inner {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H))
    (ξ : H) (hsum : Summable fun n : ℕ ↦ ‖⟪(U ^ n) ξ, ξ⟫_ℂ‖) : ξ ∈ ((unitarySpectralPVM U hU).map
      circleArg measurable_circleArg).absolutelyContinuousSubspace := by
  obtain ⟨h, _, _, _, hdiag⟩ := diag_eq_withDensity_of_summable_inner U hU ξ hsum
  rw [ProjValMeasure.mem_absolutelyContinuousSubspace_iff, hdiag]
  exact (withDensity_absolutelyContinuous _ _).trans Measure.restrict_le_self.absolutelyContinuous

/-- Strictly diagonally dominant $\ell^1$ correlations yield a spectral measure mutually
absolutely continuous with Lebesgue measure on `(-π, π]`. -/
theorem mutualAC_restrict_Ioc_of_summable_diag_dominant {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H))
    (ξ : H) (hsum : Summable fun n : ℕ ↦ ‖⟪(U ^ n) ξ, ξ⟫_ℂ‖)
    (hdom : 2 * ∑' k : ℕ, ‖⟪(U ^ (k + 1)) ξ, ξ⟫_ℂ‖ < ‖ξ‖ ^ 2) :
    let Pa := (unitarySpectralPVM U hU).map circleArg measurable_circleArg
    ξ ∈ Pa.absolutelyContinuousSubspace ∧
      Pa.diag ξ ≪ volume.restrict (Set.Ioc (-Real.pi) Real.pi) ∧
      volume.restrict (Set.Ioc (-Real.pi) Real.pi) ≪ Pa.diag ξ := by
  obtain ⟨h, hh_cont, _, hh_low, hdiag⟩ := diag_eq_withDensity_of_summable_inner U hU ξ hsum
  refine ⟨mem_absolutelyContinuousSubspace_of_summable_inner U hU ξ hsum,
    hdiag ▸ withDensity_absolutelyContinuous _ _, fun s hs ↦ ?_⟩
  let t := toMeasurable (((unitarySpectralPVM U hU).map circleArg measurable_circleArg).diag ξ) s
  have hst : s ⊆ t := subset_toMeasurable _ s
  have ht : MeasurableSet t := measurableSet_toMeasurable _ s
  have hdt : (((unitarySpectralPVM U hU).map circleArg measurable_circleArg).diag ξ) t = 0 := by
    rwa [measure_toMeasurable]
  rw [hdiag, withDensity_apply _ ht, setLIntegral_eq_zero_iff ht
    (by fun_prop : Measurable fun θ ↦ ENNReal.ofReal (h θ))] at hdt
  have hpos (θ : ℝ) : 0 < h θ := lt_of_lt_of_le (mul_pos (by positivity) (sub_pos.mpr hdom))
    (hh_low θ)
  have hvt : (volume.restrict (Set.Ioc (-Real.pi) Real.pi)) t = 0 := by
    simpa using ae_iff.mp <| hdt.mono fun θ hθ htmem ↦
      (ENNReal.ofReal_pos.mpr (hpos θ)).ne' (hθ htmem)
  exact measure_mono_null hst hvt
end FejerAbsoluteContinuity

/-! ### 2. Positive-Power and Unitary-Conjugacy Spectral Subspace Transfer -/
section PowerAndConjugacyTransfer
variable {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
private def circlePowMap (m : ℕ) : C(S1, S1) := ⟨fun z ↦ ⟨(z : ℂ) ^ m,
  mem_sphere_zero_iff_norm.mpr (by rw [norm_pow, mem_sphere_zero_iff_norm.mp z.2, one_pow])⟩,
  Continuous.subtype_mk (continuous_subtype_val.pow m) _⟩
private lemma continuous_unitaryCircleRep {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (U : E →L[ℂ] E) (hU : U ∈ unitary (E →L[ℂ] E)) :
    Continuous fun k : C(S1, ℂ) ↦ unitaryCircleRep U hU k := by
  simp_rw [← unitarySpectralPVM_integral_continuous]; exact (unitarySpectralPVM U
    hU).continuous_integral.comp BoundedBorelFunction.isometry_ofContinuousMap.continuous
private lemma map_circleArg_diag_eq_of_isometry (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H))
    (V : H' →L[ℂ] H') (hV : V ∈ unitary (H' →L[ℂ] H')) (ι : H' →ₗᵢ[ℂ] H)
    (hU_conj : ∀ x : H', U (ι x) = ι (V x)) (hstar_conj : ∀ x : H', star U (ι x) = ι (star V x))
    (x : H') : ((unitarySpectralPVM U hU).map circleArg measurable_circleArg).diag (ι x) =
      ((unitarySpectralPVM V hV).map circleArg measurable_circleArg).diag x := by
  have hint (g : C(S1, ℂ)) (y : H') :
      unitaryCircleRep U hU g (ι y) = ι (unitaryCircleRep V hV g y) := by
    have hid : ContinuousMap.restrict S1 (.id ℂ) = ⟨Subtype.val, continuous_subtype_val⟩ := rfl
    induction g using ContinuousMap.induction_on_of_compact generalizing y with
    | const r =>
      simp [show ContinuousMap.const S1 r = algebraMap ℂ _ r from rfl,
        Algebra.algebraMap_eq_smul_one]
    | id => rw [hid, unitaryCircleRep_id, unitaryCircleRep_id, hU_conj]
    | star_id => rw [map_star, map_star, hid, unitaryCircleRep_id, unitaryCircleRep_id, hstar_conj]
    | add _ _ ih₁ ih₂ => simp only [map_add, add_apply, ih₁, ih₂]
    | mul _ _ ih₁ ih₂ => simp only [map_mul, mul_apply_eq_comp, ih₂, ih₁]
    | frequently _ hfreq =>
      exact (isClosed_eq ((ContinuousLinearMap.apply ℂ _ (ι y)).continuous.comp
        (continuous_unitaryCircleRep U hU)) (ι.continuous.comp ((ContinuousLinearMap.apply ℂ _
        y).continuous.comp (continuous_unitaryCircleRep V hV)))).closure_subset
        (mem_closure_iff_frequently.mpr (hfreq.mono fun _ hk ↦ hk y))
  simp only [ProjValMeasure.map_diag, unitarySpectralPVM_diag]; congr 1
  refine ((unitaryCircleRep V hV).eq_representationDiagMeasure_iff x _).2 fun g ↦ ?_
  simpa [BoundedBorelFunction.ofContinuousMap_apply, unitarySpectralPVM_integral_continuous,
    unitarySpectralPVM_diag, hint g x, ι.inner_map_map] using
    (unitarySpectralPVM U hU).integral_diag_eq_inner_integral (.ofContinuousMap g) (ι x)

/-- Scalar spectral measure of `U ^ m` equals the pushforward of `diag U` under `z ↦ z ^ m`. -/
theorem unitarySpectralPVM_pow_diag (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H)) (m : ℕ)
    (hUm : U ^ m ∈ unitary (H →L[ℂ] H)) (ξ : H) : (unitarySpectralPVM (U ^ m) hUm).diag ξ =
      Measure.map (fun z : Metric.sphere (0 : ℂ) 1 ↦ ⟨(z : ℂ) ^ m, mem_sphere_zero_iff_norm.mpr
        (by rw [norm_pow, mem_sphere_zero_iff_norm.mp z.2, one_pow])⟩)
        ((unitarySpectralPVM U hU).diag ξ) := by
  have hrep (g : C(S1, ℂ)) : unitaryCircleRep U hU (g.comp (circlePowMap m)) =
      unitaryCircleRep (U ^ m) hUm g := by
    have hid : ContinuousMap.restrict S1 (.id ℂ) = ⟨Subtype.val, continuous_subtype_val⟩ := rfl
    induction g using ContinuousMap.induction_on_of_compact with
    | const r => exact (AlgHomClass.commutes _ r).trans (AlgHomClass.commutes _ r).symm
    | id =>
      rw [show (ContinuousMap.restrict S1 (.id ℂ)).comp (circlePowMap m) = ⟨Subtype.val,
        continuous_subtype_val⟩ ^ m from rfl, map_pow, hid, unitaryCircleRep_id,
        unitaryCircleRep_id]
    | star_id =>
      rw [show (star (ContinuousMap.restrict S1 (.id ℂ))).comp (circlePowMap m) = star
        (⟨Subtype.val, continuous_subtype_val⟩ ^ m) from rfl, map_star, map_pow, hid, map_star,
        unitaryCircleRep_id, unitaryCircleRep_id]
    | add _ _ ih₁ ih₂ => simp only [ContinuousMap.add_comp, map_add, ih₁, ih₂]
    | mul _ _ ih₁ ih₂ => simp only [ContinuousMap.mul_comp, map_mul, ih₁, ih₂]
    | frequently _ hfreq =>
      exact (isClosed_eq ((continuous_unitaryCircleRep U hU).comp
        (ContinuousMap.continuous_precomp (circlePowMap m))) (continuous_unitaryCircleRep (U ^ m)
        hUm)).closure_subset (mem_closure_iff_frequently.mpr hfreq)
  change _ = Measure.map (circlePowMap m) ((unitarySpectralPVM U hU).diag ξ)
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g ↦ ofReal_injective <| by
    let gc : C(S1, ℂ) := ⟨fun z ↦ (g z : ℂ), continuous_ofReal.comp g.continuous⟩
    rw [← integral_complex_ofReal, ← integral_complex_ofReal]
    change ∫ z, gc z ∂((unitarySpectralPVM (U ^ m) hUm).diag ξ) =
      ∫ z, gc z ∂(Measure.map (circlePowMap m) ((unitarySpectralPVM U hU).diag ξ))
    rw [unitarySpectralPVM_diag, StarAlgHom.integral_representationDiagMeasure, ← hrep gc,
      ← StarAlgHom.integral_representationDiagMeasure, ← unitarySpectralPVM_diag, integral_map
      (circlePowMap m).continuous.measurable.aemeasurable gc.continuous.aestronglyMeasurable]; rfl
/-- Membership in the continuous spectral subspace transfers to positive powers `U ^ m`. -/
theorem mem_continuousSubspace_pow_of_mem (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H)) {m : ℕ}
    (hm : 1 ≤ m) (hUm : U ^ m ∈ unitary (H →L[ℂ] H)) {ξ : H}
    (hξ : ξ ∈ ((unitarySpectralPVM U hU).map circleArg measurable_circleArg).continuousSubspace) :
    ξ ∈ ((unitarySpectralPVM (U ^ m) hUm).map circleArg
      measurable_circleArg).continuousSubspace := by
  rw [ProjValMeasure.mem_continuousSubspace_iff] at hξ ⊢; intro θ; rw [ProjValMeasure.map_diag,
    Measure.map_apply measurable_circleArg (measurableSet_singleton θ)]
  refine measure_mono_null (t := {circlePt θ}) (fun η (hη : circleArg η = θ) ↦ Subtype.ext
    (by rw [← exp_I_mul_circleArg η, hη]; rfl)) ?_
  rw [unitarySpectralPVM_pow_diag U hU m hUm ξ, show (fun z : S1 ↦ (⟨(z : ℂ) ^ m, _⟩ : S1)) =
      circlePowMap m from rfl, Measure.map_apply (circlePowMap m).continuous.measurable
      (measurableSet_singleton _)]
  have himg : (Subtype.val '' (circlePowMap m ⁻¹' {circlePt θ})).Finite :=
    (Polynomial.X ^ m - Polynomial.C (circlePt θ : ℂ)).roots.finite_toSet.subset fun _ ⟨z, hz,
      hzx⟩ ↦ (Polynomial.mem_roots (Polynomial.X_pow_sub_C_ne_zero hm _)).mpr <| by
        simpa [circlePowMap, Polynomial.IsRoot, ← hzx, sub_eq_zero] using
          (congrArg Subtype.val hz : ((circlePowMap m z : S1) : ℂ) = (circlePt θ : ℂ))
  rw [← Set.biUnion_of_singleton (_ ⁻¹' _), measure_biUnion_null_iff
    (himg.of_finite_image Subtype.coe_injective.injOn).countable]
  exact fun z _ ↦ measure_mono_null (t := circleArg ⁻¹' {circleArg z}) (fun _ h ↦ by
    rw [Set.mem_singleton_iff.mp h]; rfl) <| by
    simpa [ProjValMeasure.map_diag, Measure.map_apply measurable_circleArg
      (measurableSet_singleton _)] using hξ (circleArg z)
/-- Membership in the singular spectral subspace transfers to positive powers `U ^ m`. -/
theorem mem_singularSubspace_pow_of_mem (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H)) {m : ℕ}
    (hm : 1 ≤ m) (hUm : U ^ m ∈ unitary (H →L[ℂ] H)) {ξ : H}
    (hξ : ξ ∈ ((unitarySpectralPVM U hU).map circleArg measurable_circleArg).singularSubspace) :
    ξ ∈ ((unitarySpectralPVM (U ^ m) hUm).map circleArg
      measurable_circleArg).singularSubspace := by
  rw [ProjValMeasure.mem_singularSubspace_iff] at hξ ⊢; obtain ⟨E, hEm, hEP, hEv⟩ := hξ
  let F : Set ℝ := Eᶜ ∩ Set.Ioc (-Real.pi) Real.pi
  let ks : Finset ℤ := Finset.Icc (-(m : ℤ) - 1) ((m : ℤ) + 1)
  let S : Set ℝ := ⋃ k ∈ ks, (fun y : ℝ ↦ (y + 2 * Real.pi * k) / m) ⁻¹' F
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hSm : MeasurableSet Sᶜ := (MeasurableSet.biUnion ks.countable_toSet fun _ _ ↦
    (by fun_prop : Measurable _) (hEm.compl.inter measurableSet_Ioc)).compl
  refine ⟨Sᶜ, hSm, ?_, by
    simpa [S, measure_biUnion_null_iff ks.countable_toSet] using fun k _ ↦ by
      rw [show (fun y : ℝ ↦ (y + 2 * Real.pi * k) / m) ⁻¹' F = (fun y : ℝ ↦ y + 2 * Real.pi * k)
          ⁻¹' ((fun u : ℝ ↦ (m : ℝ)⁻¹ * u) ⁻¹' F) from Set.ext fun y ↦ by simp [div_eq_inv_mul],
        measure_preimage_add_right volume _ _, Real.volume_preimage_mul_left (inv_ne_zero hm0) F,
        measure_mono_null inter_subset_left hEv, mul_zero]⟩
  rw [ProjValMeasure.map_diag, Measure.map_apply measurable_circleArg hSm,
    unitarySpectralPVM_pow_diag U hU m hUm ξ, show (fun z : S1 ↦ (⟨(z : ℂ) ^ m, _⟩ : S1)) =
      circlePowMap m from rfl, Measure.map_apply (circlePowMap m).continuous.measurable
      (measurable_circleArg hSm)]
  refine measure_mono_null (fun z hz ↦ ?_) <| by
    simpa [ProjValMeasure.map_diag, Measure.map_apply measurable_circleArg hEm] using hEP
  change circleArg (circlePowMap m z) ∈ Sᶜ at hz; by_contra hzE
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.mp <| show exp (I * (circleArg (circlePowMap m z) :
      ℂ)) = exp (I * ((m : ℕ) : ℂ) * (circleArg z : ℂ)) from by
    rw [exp_I_mul_circleArg]; change (z : ℂ) ^ m = _; rw [← exp_I_mul_circleArg z, ← exp_nat_mul]
    congr 1; ring
  have hy : circleArg (circlePowMap m z) = (m : ℝ) * circleArg z + (n : ℝ) * (2 * Real.pi) :=
    ofReal_injective <| mul_left_cancel₀ I_ne_zero <| by push_cast; rw [hn]; ring
  have h1 := circleArg_mem_Ioc z; have h2 := circleArg_mem_Ioc (circlePowMap m z)
  have hnr : ((-(m : ℤ) - 1 : ℤ) : ℝ) ≤ (-n : ℤ) ∧ ((-n : ℤ) : ℝ) ≤ ((m : ℤ) + 1 : ℤ) := by
    push_cast; constructor <;> nlinarith [Real.pi_pos, h1.1, h1.2, h2.1, h2.2]
  refine hz (Set.mem_biUnion (Finset.mem_Icc.mpr ⟨by exact_mod_cast hnr.1,
    by exact_mod_cast hnr.2⟩) ?_)
  change (circleArg (circlePowMap m z) + 2 * Real.pi * ((-n : ℤ) : ℝ)) / m ∈ F
  rw [show (circleArg (circlePowMap m z) + 2 * Real.pi * ((-n : ℤ) : ℝ)) / m = circleArg z by
    push_cast; rw [hy]; field_simp [hm0]; ring]; exact ⟨hzE, h1⟩
/-- Membership in the singular continuous subspace transfers to positive powers `U ^ m`. -/
theorem mem_singularContinuousSubspace_pow_of_mem (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H))
    {m : ℕ} (hm : 1 ≤ m) (hUm : U ^ m ∈ unitary (H →L[ℂ] H)) {ξ : H}
    (hξ : ξ ∈ ((unitarySpectralPVM U hU).map circleArg
      measurable_circleArg).singularContinuousSubspace) : ξ ∈ ((unitarySpectralPVM (U ^ m)
      hUm).map circleArg measurable_circleArg).singularContinuousSubspace := by
  rw [ProjValMeasure.singularContinuousSubspace_def, Submodule.mem_inf] at hξ ⊢
  exact ⟨mem_continuousSubspace_pow_of_mem U hU hm hUm hξ.1,
    mem_singularSubspace_pow_of_mem U hU hm hUm hξ.2⟩
/-- Angle spectral diagonal measures coincide under unitary conjugation. -/
theorem unitarySpectralPVM_angle_diag_conj (U : H →L[ℂ] H) (hU : U ∈ unitary (H →L[ℂ] H))
    (V : H' →L[ℂ] H') (hV : V ∈ unitary (H' →L[ℂ] H')) (W : H ≃ₗᵢ[ℂ] H')
    (hconj : ∀ x : H, V (W x) = W (U x)) (x : H) :
    ((unitarySpectralPVM V hV).map circleArg measurable_circleArg).diag (W x) =
      ((unitarySpectralPVM U hU).map circleArg measurable_circleArg).diag x := by
  simp only [ProjValMeasure.map_diag, unitarySpectralPVM_diag_conj U hU V hV W hconj x]
/-- Singular continuous membership transfers across equal diagonal spectral measures. -/
theorem mem_singularContinuousSubspace_of_diag_eq (P : TauCeti.ProjValMeasure ℝ H)
    (Q : TauCeti.ProjValMeasure ℝ H') {x : H} {y : H'} (hdiag : Q.diag y = P.diag x)
    (hx : x ∈ P.singularContinuousSubspace) : y ∈ Q.singularContinuousSubspace := by
  simpa [ProjValMeasure.mem_singularContinuousSubspace_iff, hdiag] using hx
/-- Absolutely continuous membership transfers across equal diagonal spectral measures. -/
theorem mem_absolutelyContinuousSubspace_of_diag_eq (P : TauCeti.ProjValMeasure ℝ H)
    (Q : TauCeti.ProjValMeasure ℝ H') {x : H} {y : H'} (hdiag : Q.diag y = P.diag x)
    (hx : x ∈ P.absolutelyContinuousSubspace) : y ∈ Q.absolutelyContinuousSubspace := by
  simpa [ProjValMeasure.mem_absolutelyContinuousSubspace_iff, hdiag] using hx
end PowerAndConjugacyTransfer

/-! ### 3. General Zero-Mean Subspace, Weak Mixing, and Measurable Conjugation -/
section ZeroMeanBasic
variable {Ω : Type*} [MeasurableSpace Ω]
/-- Orthogonal complement of constant functions in `Lp ℂ 2 μ`. -/
def zeroMeanSubspace (μ : Measure Ω) [IsFiniteMeasure μ] : Submodule ℂ (Lp ℂ 2 μ) :=
  (Submodule.span ℂ {constOneLp μ})ᗮ
lemma zeroMeanSubspace_def (μ : Measure Ω) [IsFiniteMeasure μ] :
    zeroMeanSubspace μ = (Submodule.span ℂ {constOneLp μ})ᗮ := by rfl
/-- Membership characterization of `zeroMeanSubspace`. -/
@[simp, grind =] theorem mem_zeroMeanSubspace_iff {μ : Measure Ω} [IsFiniteMeasure μ]
    (f : Lp ℂ 2 μ) : f ∈ zeroMeanSubspace μ ↔ ⟪constOneLp μ, f⟫_ℂ = 0 :=
  (Submodule.mem_orthogonal _ f).trans ⟨fun h ↦ h _ (Submodule.subset_span rfl), fun h _ hu ↦ by
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu; rw [inner_smul_left, h, mul_zero]⟩
/-- `zeroMeanSubspace μ` is closed in `Lp ℂ 2 μ`. -/
instance instIsClosedZeroMeanSubspace (μ : Measure Ω) [IsFiniteMeasure μ] :
    IsClosed (zeroMeanSubspace μ : Set (Lp ℂ 2 μ)) := Submodule.isClosed_orthogonal _
/-- `zeroMeanSubspace μ` is complete. -/
instance instCompleteSpaceZeroMeanSubspace (μ : Measure Ω) [IsFiniteMeasure μ] :
    CompleteSpace (zeroMeanSubspace μ) := (instIsClosedZeroMeanSubspace μ).completeSpace_coe
variable {μ : Measure Ω} [IsFiniteMeasure μ] (T : Ω ≃ᵐ Ω) (hT : MeasurePreserving T μ μ)
private lemma koopmanL2CLM_constOneLp : koopmanL2CLM T hT (constOneLp μ) = constOneLp μ :=
  Lp.ext <| by
    filter_upwards [coeFn_koopmanL2 T hT (constOneLp μ), hT.quasiMeasurePreserving.ae_eq_comp
      (constOneLp_coeFn μ), constOneLp_coeFn μ] with _ h1 h2 h3
    rw [koopmanL2CLM_apply, h1, h2, Function.comp_apply, h3]; rfl
/-- Restriction of the Koopman operator `koopmanL2CLM T hT` to `zeroMeanSubspace μ`. -/
def zeroMeanOp : zeroMeanSubspace μ →L[ℂ] zeroMeanSubspace μ := LinearMap.mkContinuous
  { toFun := fun f ↦ ⟨koopmanL2CLM T hT f.1, (mem_zeroMeanSubspace_iff _).mpr <| by
      rw [← inner_koopmanL2CLM_left_eq_right (hT.symm T) hT (.of_forall T.symm_apply_apply),
        koopmanL2CLM_constOneLp]; exact (mem_zeroMeanSubspace_iff f.1).mp f.2⟩
    map_add' := fun x y ↦ Subtype.ext (map_add _ x.1 y.1)
    map_smul' := fun c x ↦ Subtype.ext (map_smul _ c x.1) } 1 fun f ↦
  (norm_koopmanL2CLM_apply T hT f.1).le.trans_eq (one_mul _).symm
@[simp] lemma coe_zeroMeanOp_apply (f : zeroMeanSubspace μ) :
    (zeroMeanOp T hT f : Lp ℂ 2 μ) = koopmanL2CLM T hT f.1 := by rfl
@[simp] lemma coe_zeroMeanOp_pow_apply (n : ℕ) (f : zeroMeanSubspace μ) :
    ((zeroMeanOp T hT ^ n) f : Lp ℂ 2 μ) = (koopmanL2CLM T hT ^ n) f.1 := by
  induction n generalizing f <;> simp [pow_succ', mul_apply_eq_comp, *]
/-- Iterates of `zeroMeanOp T hT` act as `zeroMeanOp` of `measurableEquivIterate T n`. -/
theorem zeroMeanOp_pow_apply (n : ℕ) (f : zeroMeanSubspace μ) : (zeroMeanOp T hT ^ n) f =
    zeroMeanOp (measurableEquivIterate T n) (measurePreserving_measurableEquivIterate hT n) f :=
  Subtype.ext <| by simp [koopmanL2CLM_pow_apply, koopmanL2CLM_apply]
/-- The adjoint of `zeroMeanOp T hT` is `zeroMeanOp T.symm (hT.symm T)`. -/
theorem star_zeroMeanOp : star (zeroMeanOp T hT) = zeroMeanOp T.symm (hT.symm T) := by
  rw [ContinuousLinearMap.star_eq_adjoint]; exact ((ContinuousLinearMap.eq_adjoint_iff
    (zeroMeanOp T.symm (hT.symm T)) (zeroMeanOp T hT)).mpr fun x y ↦
    inner_koopmanL2CLM_left_eq_right (hT.symm T) hT (.of_forall T.symm_apply_apply) x.1 y.1).symm
/-- `zeroMeanOp T hT` is unitary on `zeroMeanSubspace μ`. -/
theorem zeroMeanOp_mem_unitary :
    zeroMeanOp T hT ∈ unitary (zeroMeanSubspace μ →L[ℂ] zeroMeanSubspace μ) := by
  refine ⟨?_, ?_⟩ <;> refine ContinuousLinearMap.ext fun f ↦ Subtype.ext ?_ <;>
    simp only [mul_apply_eq_comp, star_zeroMeanOp, coe_zeroMeanOp_apply, one_apply_eq_self] <;>
    rw [← mul_apply_eq_comp] <;> simp [adjoint_mul_koopmanL2CLM hT (hT.symm T)
      (.of_forall T.apply_symm_apply), koopmanL2CLM_mul_adjoint hT (hT.symm T)
      (.of_forall T.apply_symm_apply)]
/-- Any weakly mixing automorphism has purely continuous spectrum on `zeroMeanSubspace μ`. -/
theorem zeroMeanOp_continuousSubspace_eq_top_of_weaklyMixing (hwm : IsWeaklyMixing T μ) :
    ((unitarySpectralPVM (zeroMeanOp T hT) (zeroMeanOp_mem_unitary T hT)).map circleArg
      measurable_circleArg).continuousSubspace = ⊤ := by
  let V := zeroMeanOp T hT; let hV := zeroMeanOp_mem_unitary T hT
  let P := unitarySpectralPVM V hV; let Pa := P.map circleArg measurable_circleArg
  rw [Pa.continuousSubspace_eq_purePointSubspace_orthogonal, Submodule.orthogonal_eq_top_iff,
    Pa.purePointSubspace_eq_topologicalClosure_iSup_range]
  refine (congrArg Submodule.topologicalClosure <| iSup_eq_bot.mpr fun θ ↦ eq_bot_iff.mpr
    ?_).trans isClosed_singleton.submodule_topologicalClosure_eq
  rintro _ ⟨g, rfl⟩; let w := Pa.proj {θ} (measurableSet_singleton θ) g
  rw [Submodule.mem_bot]; by_contra hw0
  have hdiag : P.diag w (circleArg ⁻¹' {θ})ᶜ = 0 := by
    simpa [Pa, ProjValMeasure.map_diag, Measure.map_apply measurable_circleArg
      (measurableSet_singleton θ).compl] using (Pa.proj_apply_eq_self_iff_diag_compl_eq_zero
      (measurableSet_singleton θ) w).mp (Pa.proj_apply_proj {θ} (measurableSet_singleton θ) g)
  have hVw_eq : V w = (circlePt θ : ℂ) • w := sub_eq_zero.mp <| by
    let fd : C(S1, ℂ) := ⟨Subtype.val, continuous_subtype_val⟩ - algebraMap ℂ _ (circlePt θ : ℂ)
    have hsq : ‖unitaryCircleRep V hV fd w‖ ^ 2 = 0 := by
      rw [← unitarySpectralPVM_integral_continuous V hV fd, P.norm_sq_integral_apply]
      exact integral_eq_zero_of_ae ((ae_iff.mpr hdiag).mono fun η (hη : circleArg η = θ) ↦ by
        simp [fd, BoundedBorelFunction.ofContinuousMap_apply, ← exp_I_mul_circleArg η, hη,
          circlePt])
    simpa [fd, map_sub, unitaryCircleRep_id, AlgHomClass.commutes,
      Algebra.algebraMap_eq_smul_one] using norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  have hw1_ne : w.1 ≠ 0 := fun h ↦ hw0 (Subtype.ext h)
  obtain ⟨_, a, _, hae⟩ := hwm.eq_one_and_ae_eq_const_of_isKoopmanEigenfunction <|
    hT.isKoopmanEigenfunction_of_koopman_smul hw1_ne (by
      simpa [V, coe_zeroMeanOp_apply, koopmanL2CLM_apply, koopmanL2_def] using
        congrArg Subtype.val hVw_eq)
  have hw_const : w.1 = a • constOneLp μ := Lp.ext <| by
    filter_upwards [hae, Lp.coeFn_smul a (constOneLp μ), constOneLp_coeFn μ] with _ h1 h2 h3
    simp only [Function.const_apply, Pi.smul_apply, smul_eq_mul] at *; rw [h1, h2, h3, mul_one]
  exact hw1_ne <| inner_self_eq_zero.mp <| by
    nth_rw 2 [hw_const]; rw [inner_smul_right, ← inner_conj_symm w.1 (constOneLp μ),
      (mem_zeroMeanSubspace_iff w.1).mp w.2, map_zero, mul_zero]
/-- Angle spectral diagonal measures of `zeroMeanOp T hT` and `koopmanL2CLM T hT` coincide. -/
theorem zeroMeanOp_unitarySpectralPVM_diag_eq (f : zeroMeanSubspace μ) :
    ((unitarySpectralPVM (zeroMeanOp T hT) (zeroMeanOp_mem_unitary T hT)).map circleArg
      measurable_circleArg).diag f = ((unitarySpectralPVM (koopmanL2CLM T hT)
      (koopmanL2CLM_mem_unitary hT (hT.symm T) (.of_forall T.apply_symm_apply))).map circleArg
      measurable_circleArg).diag f.1 := (map_circleArg_diag_eq_of_isometry _ _ _ _
  (zeroMeanSubspace μ).subtypeₗᵢ (fun _ ↦ rfl) (fun y ↦ by rw [star_zeroMeanOp,
    adjoint_koopmanL2CLM hT (hT.symm T) (.of_forall T.apply_symm_apply)]; rfl) f).symm
/-- Singular continuous membership on `Lp ℂ 2 μ` descends to `zeroMeanOp T hT`. -/
theorem mem_singularContinuousSubspace_zeroMeanOp_of_coe {f : zeroMeanSubspace μ}
    (hf : f.1 ∈ ((unitarySpectralPVM (koopmanL2CLM T hT) (koopmanL2CLM_mem_unitary hT (hT.symm T)
      (.of_forall T.apply_symm_apply))).map circleArg
        measurable_circleArg).singularContinuousSubspace) : f ∈ ((unitarySpectralPVM
      (zeroMeanOp T hT) (zeroMeanOp_mem_unitary T hT)).map circleArg
      measurable_circleArg).singularContinuousSubspace :=
  mem_singularContinuousSubspace_of_diag_eq _ _ (zeroMeanOp_unitarySpectralPVM_diag_eq T hT f) hf
/-- Absolutely continuous membership on `Lp ℂ 2 μ` descends to `zeroMeanOp T hT`. -/
theorem mem_absolutelyContinuousSubspace_zeroMeanOp_of_coe {f : zeroMeanSubspace μ}
    (hf : f.1 ∈ ((unitarySpectralPVM (koopmanL2CLM T hT) (koopmanL2CLM_mem_unitary hT (hT.symm T)
      (.of_forall T.apply_symm_apply))).map circleArg
        measurable_circleArg).absolutelyContinuousSubspace) : f ∈ ((unitarySpectralPVM
      (zeroMeanOp T hT) (zeroMeanOp_mem_unitary T hT)).map circleArg
      measurable_circleArg).absolutelyContinuousSubspace :=
  mem_absolutelyContinuousSubspace_of_diag_eq _ _
    (zeroMeanOp_unitarySpectralPVM_diag_eq T hT f) hf
end ZeroMeanBasic

section MeasurableConjugacy
variable {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {μ₁ : Measure Ω₁}
  {μ₂ : Measure Ω₂} (e : Ω₁ ≃ᵐ Ω₂) (he : MeasurePreserving e μ₁ μ₂)
/-- Linear isometry equivalence `Lp ℂ 2 μ₂ ≃ₗᵢ[ℂ] Lp ℂ 2 μ₁` induced by `e : Ω₁ ≃ᵐ Ω₂`. -/
def equivL2 : Lp ℂ 2 μ₂ ≃ₗᵢ[ℂ] Lp ℂ 2 μ₁ :=
  Lp.compMeasurePreservingₗᵢEquiv ℂ he (he.symm e) (.of_forall e.apply_symm_apply)
lemma equivL2_def : equivL2 e he = Lp.compMeasurePreservingₗᵢEquiv ℂ he (he.symm e)
    (.of_forall e.apply_symm_apply) := by rfl
lemma equivL2_apply (f : Lp ℂ 2 μ₂) : equivL2 e he f = Lp.compMeasurePreserving e he f :=
  Lp.compMeasurePreservingₗᵢEquiv_apply ℂ he (he.symm e) (.of_forall e.apply_symm_apply) f
lemma equivL2_symm_apply (f : Lp ℂ 2 μ₁) : (equivL2 e he).symm f = Lp.compMeasurePreserving
    e.symm (he.symm e) f := Lp.compMeasurePreservingₗᵢEquiv_symm_apply ℂ he (he.symm e)
  (.of_forall e.apply_symm_apply) f
/-- `equivL2 e he` intertwines Koopman operators of `e`-conjugate automorphisms. -/
theorem koopmanL2CLM_equivL2 (T₁ : Ω₁ ≃ᵐ Ω₁) (hT₁ : MeasurePreserving T₁ μ₁ μ₁) (T₂ : Ω₂ ≃ᵐ Ω₂)
    (hT₂ : MeasurePreserving T₂ μ₂ μ₂) (hconj : ∀ x : Ω₁, e (T₁ x) = T₂ (e x)) (f : Lp ℂ 2 μ₂) :
    koopmanL2CLM T₁ hT₁ (equivL2 e he f) = equivL2 e he (koopmanL2CLM T₂ hT₂ f) := Lp.ext <| by
  filter_upwards [coeFn_koopmanL2 T₁ hT₁ (equivL2 e he f), hT₁.quasiMeasurePreserving.ae_eq_comp
    (equivL2_apply e he f ▸ Lp.coeFn_compMeasurePreserving f he), equivL2_apply e he _ ▸
    Lp.coeFn_compMeasurePreserving (koopmanL2CLM T₂ hT₂ f) he,
    he.quasiMeasurePreserving.ae_eq_comp (coeFn_koopmanL2 T₂ hT₂ f)] with x h1 h2 h3 h4
  simp only [koopmanL2CLM_apply, Function.comp_apply] at *; rw [h1, h2, h3, h4, hconj]
variable [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
/-- `equivL2 e he` sends `constOneLp μ₂` to `constOneLp μ₁`. -/
theorem equivL2_constOneLp : equivL2 e he (constOneLp μ₂) = constOneLp μ₁ := Lp.ext <| by
  filter_upwards [equivL2_apply e he (constOneLp μ₂) ▸ Lp.coeFn_compMeasurePreserving
    (constOneLp μ₂) he, he.quasiMeasurePreserving.ae_eq_comp (constOneLp_coeFn μ₂),
    constOneLp_coeFn μ₁] with _ h1 h2 h3; rw [h1, h2, Function.comp_apply, h3]; rfl
/-- `equivL2 e he` preserves membership in `zeroMeanSubspace`. -/
theorem equivL2_mem_zeroMeanSubspace_iff (f : Lp ℂ 2 μ₂) : equivL2 e he f ∈ zeroMeanSubspace μ₁ ↔
    f ∈ zeroMeanSubspace μ₂ := by rw [mem_zeroMeanSubspace_iff, mem_zeroMeanSubspace_iff,
  ← equivL2_constOneLp e he, (equivL2 e he).inner_map_map]
/-- Restriction of `equivL2 e he` to a unitary equivalence of zero-mean subspaces. -/
def equivZeroMeanL2 : zeroMeanSubspace μ₂ ≃ₗᵢ[ℂ] zeroMeanSubspace μ₁ :=
  { toFun := fun f ↦ ⟨equivL2 e he f.1, (equivL2_mem_zeroMeanSubspace_iff e he f.1).mpr f.2⟩
    invFun := fun g ↦ ⟨(equivL2 e he).symm g.1, (equivL2_mem_zeroMeanSubspace_iff e he _).mp
      (by simp)⟩, map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _), map_smul' := fun _ _ ↦
      Subtype.ext (map_smul _ _ _), left_inv := fun x ↦ Subtype.ext ((equivL2 e he).left_inv x.1)
    right_inv := fun y ↦ Subtype.ext ((equivL2 e he).right_inv y.1)
    norm_map' := fun x ↦ (equivL2 e he).norm_map x.1 }
@[simp] lemma coe_equivZeroMeanL2_apply (f : zeroMeanSubspace μ₂) :
    ((equivZeroMeanL2 e he f : zeroMeanSubspace μ₁) : Lp ℂ 2 μ₁) = equivL2 e he f.1 := by rfl
@[simp] lemma coe_equivZeroMeanL2_symm_apply (g : zeroMeanSubspace μ₁) :
    (((equivZeroMeanL2 e he).symm g : zeroMeanSubspace μ₂) : Lp ℂ 2 μ₂) =
      (equivL2 e he).symm g.1 := by rfl
/-- `equivZeroMeanL2 e he` intertwines `zeroMeanOp` for `e`-conjugate automorphisms. -/
theorem zeroMeanOp_equivZeroMeanL2 (T₁ : Ω₁ ≃ᵐ Ω₁) (hT₁ : MeasurePreserving T₁ μ₁ μ₁)
    (T₂ : Ω₂ ≃ᵐ Ω₂) (hT₂ : MeasurePreserving T₂ μ₂ μ₂) (hconj : ∀ x : Ω₁, e (T₁ x) = T₂ (e x))
    (f : zeroMeanSubspace μ₂) : zeroMeanOp T₁ hT₁ (equivZeroMeanL2 e he f) =
      equivZeroMeanL2 e he (zeroMeanOp T₂ hT₂ f) :=
  Subtype.ext (koopmanL2CLM_equivL2 e he T₁ hT₁ T₂ hT₂ hconj f.1)
/-- Spectral angle diagonal measures of `zeroMeanOp` are preserved by measurable conjugacy. -/
theorem zeroMeanOp_angle_diag_conj (T₁ : Ω₁ ≃ᵐ Ω₁) (hT₁ : MeasurePreserving T₁ μ₁ μ₁)
    (T₂ : Ω₂ ≃ᵐ Ω₂) (hT₂ : MeasurePreserving T₂ μ₂ μ₂) (hconj : ∀ x : Ω₁, e (T₁ x) = T₂ (e x))
    (f : zeroMeanSubspace μ₂) : ((unitarySpectralPVM (zeroMeanOp T₁ hT₁)
      (zeroMeanOp_mem_unitary T₁ hT₁)).map circleArg measurable_circleArg).diag
      (equivZeroMeanL2 e he f) = ((unitarySpectralPVM (zeroMeanOp T₂ hT₂)
      (zeroMeanOp_mem_unitary T₂ hT₂)).map circleArg measurable_circleArg).diag f :=
  unitarySpectralPVM_angle_diag_conj _ _ _ _ (equivZeroMeanL2 e he)
    (zeroMeanOp_equivZeroMeanL2 e he T₁ hT₁ T₂ hT₂ hconj) f
end MeasurableConjugacy

/-! ### 4. Product $L^2$ Coordinate-1 Lift and Pure Tensor Helpers -/
section ProductL2
variable {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
section LiftFst
variable (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂) [IsProbabilityMeasure μ₂]
/-- Isometric lift `Lp ℂ 2 μ₁ →ₗᵢ[ℂ] Lp ℂ 2 (μ₁.prod μ₂)` via the first projection `Prod.fst`. -/
def lpLiftFst : Lp ℂ 2 μ₁ →ₗᵢ[ℂ] Lp ℂ 2 (μ₁.prod μ₂) :=
  Lp.compMeasurePreservingₗᵢ ℂ Prod.fst measurePreserving_fst
lemma lpLiftFst_def : lpLiftFst μ₁ μ₂ = Lp.compMeasurePreservingₗᵢ ℂ Prod.fst
    measurePreserving_fst := by rfl
@[simp] lemma lpLiftFst_apply (f : Lp ℂ 2 μ₁) : lpLiftFst μ₁ μ₂ f = Lp.compMeasurePreserving
    Prod.fst measurePreserving_fst f := Lp.compMeasurePreservingₗᵢ_apply ℂ measurePreserving_fst f
/-- Almost-everywhere evaluation of `lpLiftFst μ₁ μ₂ f`. -/
theorem lpLiftFst_coeFn_ae (f : Lp ℂ 2 μ₁) : (⇑(lpLiftFst μ₁ μ₂ f) : Ω₁ × Ω₂ → ℂ) =ᵐ[μ₁.prod μ₂]
    fun q ↦ f q.1 := lpLiftFst_apply μ₁ μ₂ f ▸ Lp.coeFn_compMeasurePreserving f
  measurePreserving_fst
/-- `lpLiftFst μ₁ μ₂` maps `constOneLp μ₁` to `constOneLp (μ₁.prod μ₂)`. -/
theorem lpLiftFst_constOneLp [IsFiniteMeasure μ₁] :
    lpLiftFst μ₁ μ₂ (constOneLp μ₁) = constOneLp (μ₁.prod μ₂) := Lp.ext <| by
  filter_upwards [lpLiftFst_coeFn_ae μ₁ μ₂ _,
    measurePreserving_fst.quasiMeasurePreserving.ae_eq_comp (constOneLp_coeFn μ₁),
    constOneLp_coeFn (μ₁.prod μ₂)] with _ h1 h2 h3
  simp only [Function.comp_apply, Function.const_apply] at h2 h3; rw [h1, h2, h3]
end LiftFst
section LiftFstDynamics
variable {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₂]
/-- `lpLiftFst μ₁ μ₂` maps `zeroMeanSubspace μ₁` into `zeroMeanSubspace (μ₁.prod μ₂)`. -/
theorem lpLiftFst_mem_zeroMeanSubspace [IsFiniteMeasure μ₁] {f : Lp ℂ 2 μ₁}
    (hf : f ∈ zeroMeanSubspace μ₁) : lpLiftFst μ₁ μ₂ f ∈ zeroMeanSubspace (μ₁.prod μ₂) := by
  rw [mem_zeroMeanSubspace_iff, ← lpLiftFst_constOneLp μ₁ μ₂, (lpLiftFst μ₁ μ₂).inner_map_map]
  exact (mem_zeroMeanSubspace_iff f).mp hf
variable [SFinite μ₁] (T₁ : Ω₁ ≃ᵐ Ω₁) (hT₁ : MeasurePreserving T₁ μ₁ μ₁) (T₂ : Ω₂ ≃ᵐ Ω₂)
  (hT₂ : MeasurePreserving T₂ μ₂ μ₂)
/-- `lpLiftFst` intertwines the product Koopman operator with `koopmanL2CLM T₁ hT₁`. -/
theorem koopmanL2CLM_prod_lpLiftFst (f : Lp ℂ 2 μ₁) :
    koopmanL2CLM (measurableEquivProd T₁ T₂) (measurePreserving_measurableEquivProd hT₁ hT₂)
        (lpLiftFst μ₁ μ₂ f) = lpLiftFst μ₁ μ₂ (koopmanL2CLM T₁ hT₁ f) := Lp.ext <| by
  let hTp := measurePreserving_measurableEquivProd hT₁ hT₂
  filter_upwards [coeFn_koopmanL2 _ hTp _, hTp.quasiMeasurePreserving.ae_eq_comp
    (lpLiftFst_coeFn_ae μ₁ μ₂ f), lpLiftFst_coeFn_ae μ₁ μ₂ _,
    measurePreserving_fst.quasiMeasurePreserving.ae_eq_comp (coeFn_koopmanL2 T₁ hT₁ f)]
    with q h1 h2 h3 h4; simp only [koopmanL2CLM_apply, Function.comp_apply,
    measurableEquivProd_apply] at *; rw [h1, h2, h3, h4]
/-- Iterates of the product Koopman operator intertwine `lpLiftFst`. -/
theorem koopmanL2CLM_prod_pow_lpLiftFst (n : ℕ) (f : Lp ℂ 2 μ₁) :
    (koopmanL2CLM (measurableEquivProd T₁ T₂) (measurePreserving_measurableEquivProd hT₁ hT₂) ^ n)
        (lpLiftFst μ₁ μ₂ f) = lpLiftFst μ₁ μ₂ ((koopmanL2CLM T₁ hT₁ ^ n) f) := by
  induction n <;> simp only [pow_succ', pow_zero, one_apply_eq_self, mul_apply_eq_comp, *,
    koopmanL2CLM_prod_lpLiftFst T₁ hT₁ T₂ hT₂]
/-- Angle spectral diagonal measures are preserved by `lpLiftFst μ₁ μ₂`. -/
theorem diag_lpLiftFst (f : Lp ℂ 2 μ₁) : ((unitarySpectralPVM (koopmanL2CLM
    (measurableEquivProd T₁ T₂) (measurePreserving_measurableEquivProd hT₁ hT₂))
    (koopmanL2CLM_mem_unitary (measurePreserving_measurableEquivProd hT₁ hT₂)
      ((measurePreserving_measurableEquivProd hT₁ hT₂).symm (measurableEquivProd T₁ T₂))
      (.of_forall (measurableEquivProd T₁ T₂).apply_symm_apply))).map circleArg
      measurable_circleArg).diag (lpLiftFst μ₁ μ₂ f) = ((unitarySpectralPVM (koopmanL2CLM T₁ hT₁)
      (koopmanL2CLM_mem_unitary hT₁ (hT₁.symm T₁) (.of_forall T₁.apply_symm_apply))).map circleArg
      measurable_circleArg).diag f := by
  refine map_circleArg_diag_eq_of_isometry _ _ _ _ (lpLiftFst μ₁ μ₂)
    (koopmanL2CLM_prod_lpLiftFst T₁ hT₁ T₂ hT₂) (fun y ↦ ?_) f
  rw [adjoint_koopmanL2CLM hT₁ (hT₁.symm T₁) (.of_forall T₁.apply_symm_apply),
    adjoint_koopmanL2CLM (measurePreserving_measurableEquivProd hT₁ hT₂)
      (measurePreserving_measurableEquivProd (hT₁.symm T₁) (hT₂.symm T₂)) (.of_forall fun ⟨_, _⟩
      ↦ by simp)]
  exact koopmanL2CLM_prod_lpLiftFst T₁.symm (hT₁.symm T₁) T₂.symm (hT₂.symm T₂) y
/-- Singular continuous spectrum transfers from `T₁` to `measurableEquivProd T₁ T₂`. -/
theorem lpLiftFst_mem_singularContinuousSubspace {f : Lp ℂ 2 μ₁}
    (hf : f ∈ ((unitarySpectralPVM (koopmanL2CLM T₁ hT₁) (koopmanL2CLM_mem_unitary hT₁
      (hT₁.symm T₁) (.of_forall T₁.apply_symm_apply))).map circleArg
        measurable_circleArg).singularContinuousSubspace) :
    lpLiftFst μ₁ μ₂ f ∈ ((unitarySpectralPVM (koopmanL2CLM (measurableEquivProd T₁ T₂)
        (measurePreserving_measurableEquivProd hT₁ hT₂)) (koopmanL2CLM_mem_unitary
      (measurePreserving_measurableEquivProd hT₁ hT₂) ((measurePreserving_measurableEquivProd hT₁
        hT₂).symm (measurableEquivProd T₁ T₂)) (.of_forall (measurableEquivProd T₁
        T₂).apply_symm_apply))).map circleArg measurable_circleArg).singularContinuousSubspace :=
  mem_singularContinuousSubspace_of_diag_eq _ _ (diag_lpLiftFst T₁ hT₁ T₂ hT₂ f) hf
end LiftFstDynamics
section ProdTensor
variable {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
private lemma lpProd_memLp (f : Lp ℂ 2 μ₁) (g : Lp ℂ 2 μ₂) :
    MemLp (fun q : Ω₁ × Ω₂ ↦ f q.1 * g q.2) 2 (μ₁.prod μ₂) := by
  have hasm : AEStronglyMeasurable (fun q : Ω₁ × Ω₂ ↦ f q.1 * g q.2) (μ₁.prod μ₂) :=
    ((Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul
      ((Lp.aestronglyMeasurable g).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  rw [← memLp_norm_iff hasm, memLp_two_iff_integrable_sq hasm.norm]
  exact ((Lp.memLp f).norm.integrable_sq.mul_prod (Lp.memLp g).norm.integrable_sq).congr
    (.of_forall fun _ ↦ by simp [mul_pow])
/-- Pure tensor product `(x, y) ↦ f x * g y` in `Lp ℂ 2 (μ₁.prod μ₂)`. -/
def lpProd (f : Lp ℂ 2 μ₁) (g : Lp ℂ 2 μ₂) : Lp ℂ 2 (μ₁.prod μ₂) := (lpProd_memLp f g).toLp _
/-- Almost-everywhere evaluation of `lpProd f g`. -/
theorem lpProd_coeFn_ae (f : Lp ℂ 2 μ₁) (g : Lp ℂ 2 μ₂) : (⇑(lpProd f g) : Ω₁ × Ω₂ → ℂ)
    =ᵐ[μ₁.prod μ₂] fun q ↦ f q.1 * g q.2 := (lpProd_memLp f g).coeFn_toLp
section SFiniteProd
variable [SFinite μ₁] [SFinite μ₂]
/-- Inner product of pure tensors `lpProd f₁ g₁` and `lpProd f₂ g₂` factors multiplicatively. -/
theorem inner_lpProd (f₁ f₂ : Lp ℂ 2 μ₁) (g₁ g₂ : Lp ℂ 2 μ₂) :
    ⟪lpProd f₁ g₁, lpProd f₂ g₂⟫_ℂ = ⟪f₁, f₂⟫_ℂ * ⟪g₁, g₂⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def, L2.inner_def]; refine (integral_congr_ae ?_).trans
    (integral_prod_mul (fun x ↦ ⟪f₁ x, f₂ x⟫_ℂ) (fun y ↦ ⟪g₁ y, g₂ y⟫_ℂ))
  filter_upwards [lpProd_coeFn_ae f₁ g₁, lpProd_coeFn_ae f₂ g₂] with q h1 h2
  rw [h1, h2]; simp only [RCLike.inner_apply, map_mul]; ring
/-- Norm of `lpProd f g` equals `‖f‖ * ‖g‖`. -/
theorem norm_lpProd (f : Lp ℂ 2 μ₁) (g : Lp ℂ 2 μ₂) : ‖lpProd f g‖ = ‖f‖ * ‖g‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp <| by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), inner_lpProd, inner_self_eq_norm_sq_to_K,
      inner_self_eq_norm_sq_to_K]; simp [← ofReal_pow, mul_pow]
/-- Product Koopman operator acts factorwise on pure tensors `lpProd f g`. -/
theorem koopmanL2CLM_prod_lpProd (T₁ : Ω₁ ≃ᵐ Ω₁) (hT₁ : MeasurePreserving T₁ μ₁ μ₁)
    (T₂ : Ω₂ ≃ᵐ Ω₂) (hT₂ : MeasurePreserving T₂ μ₂ μ₂) (f : Lp ℂ 2 μ₁) (g : Lp ℂ 2 μ₂) :
    koopmanL2CLM (measurableEquivProd T₁ T₂) (measurePreserving_measurableEquivProd hT₁ hT₂)
        (lpProd f g) = lpProd (koopmanL2CLM T₁ hT₁ f) (koopmanL2CLM T₂ hT₂ g) := Lp.ext <| by
  let hTp := measurePreserving_measurableEquivProd hT₁ hT₂
  filter_upwards [coeFn_koopmanL2 _ hTp _, hTp.quasiMeasurePreserving.ae_eq_comp
    (lpProd_coeFn_ae f g), lpProd_coeFn_ae _ _, Measure.quasiMeasurePreserving_fst.ae_eq_comp
    (coeFn_koopmanL2 T₁ hT₁ f), Measure.quasiMeasurePreserving_snd.ae_eq_comp
    (coeFn_koopmanL2 T₂ hT₂ g)] with q h1 h2 h3 h4 h5; simp only [koopmanL2CLM_apply,
    Function.comp_apply, measurableEquivProd_apply] at *; rw [h1, h2, h3, h4, h5]
/-- Iterates of the product Koopman operator act factorwise on pure tensors `lpProd f g`. -/
theorem koopmanL2CLM_prod_pow_lpProd (T₁ : Ω₁ ≃ᵐ Ω₁) (hT₁ : MeasurePreserving T₁ μ₁ μ₁)
    (T₂ : Ω₂ ≃ᵐ Ω₂) (hT₂ : MeasurePreserving T₂ μ₂ μ₂) (n : ℕ) (f : Lp ℂ 2 μ₁)
    (g : Lp ℂ 2 μ₂) : (koopmanL2CLM (measurableEquivProd T₁ T₂)
      (measurePreserving_measurableEquivProd hT₁ hT₂) ^ n) (lpProd f g) =
      lpProd ((koopmanL2CLM T₁ hT₁ ^ n) f) ((koopmanL2CLM T₂ hT₂ ^ n) g) := by
  induction n <;> simp only [pow_succ', pow_zero, one_apply_eq_self, mul_apply_eq_comp, *,
    koopmanL2CLM_prod_lpProd T₁ hT₁ T₂ hT₂]
end SFiniteProd
/-- `lpProd` of constant `1` functions is `constOneLp (μ₁.prod μ₂)`. -/
theorem lpProd_constOneLp (μ₁ : Measure Ω₁) (μ₂ : Measure Ω₂)
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] :
    lpProd (constOneLp μ₁) (constOneLp μ₂) = constOneLp (μ₁.prod μ₂) := Lp.ext <| by
  filter_upwards [lpProd_coeFn_ae (constOneLp μ₁) (constOneLp μ₂),
    Measure.quasiMeasurePreserving_fst.ae_eq_comp (constOneLp_coeFn μ₁),
    Measure.quasiMeasurePreserving_snd.ae_eq_comp (constOneLp_coeFn μ₂),
    constOneLp_coeFn (μ₁.prod μ₂)] with _ h1 h2 h3 h4
  simp only [Function.comp_apply, Function.const_apply] at *; rw [h1, h2, h3, h4, mul_one]
/-- Pure tensor `lpProd f g` has zero mean whenever `f` has zero mean. -/
theorem lpProd_mem_zeroMeanSubspace_left [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    {f : Lp ℂ 2 μ₁} (hf : f ∈ zeroMeanSubspace μ₁) (g : Lp ℂ 2 μ₂) :
    lpProd f g ∈ zeroMeanSubspace (μ₁.prod μ₂) := by rw [mem_zeroMeanSubspace_iff,
  ← lpProd_constOneLp μ₁ μ₂, inner_lpProd, (mem_zeroMeanSubspace_iff f).mp hf, zero_mul]
/-- Pure tensor `lpProd f g` has zero mean whenever `g` has zero mean. -/
theorem lpProd_mem_zeroMeanSubspace_right [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (f : Lp ℂ 2 μ₁) {g : Lp ℂ 2 μ₂} (hg : g ∈ zeroMeanSubspace μ₂) :
    lpProd f g ∈ zeroMeanSubspace (μ₁.prod μ₂) := by rw [mem_zeroMeanSubspace_iff,
  ← lpProd_constOneLp μ₁ μ₂, inner_lpProd, (mem_zeroMeanSubspace_iff g).mp hg, mul_zero]
end ProdTensor
end ProductL2
end Papers.arxiv_2410_11787
