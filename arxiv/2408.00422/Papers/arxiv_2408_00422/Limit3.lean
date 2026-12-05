module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Edith J. Zhang, James Scott, Qiang Du, Mason A. Porter,
"Ginzburg--Landau Functionals in the Large-Graph Limit", arXiv:2408.00422 (v8),
https://arxiv.org/abs/2408.00422. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.CalculusOfVariations.FilterGamma
public import Papers.arxiv_2408_00422.Limit2
public import Papers.arxiv_2408_00422.Limit4
public import Papers.arxiv_2408_00422.ValadierRecovery

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Limit (3): Large-Graph Ginzburg--Landau Limit `GL^{W_n}_ε →_Γ GL^W_ε`

This module formalizes Section 6.1.2 ("Limit (3): `GL^{W_n}_ε →_Γ GL^W_ε`", lines 811–985) and
the corresponding minimizer convergence framework (Section 7 setup, lines 1102–1128) of
Zhang--Scott--Du--Porter (*Ginzburg--Landau Functionals in the Large-Graph Limit*,
`arXiv:2408.00422v8`), establishing:

1. **Precompactness and narrow-limit boundedness**:
   - `isBoundedYoungMeasure_of_tendstoNarrowly` and
     `isBoundedYoungMeasure_of_tendstoNarrowly_dirac`: narrow limits of uniformly `L^∞`-bounded
     Young measures remain bounded with the same radius `R`.
   - `limit3_precompact_of_Linf_bdd` and `limit3_precompact_stepGraphFunction`: sequential
     narrow precompactness in both `BoundedYoungMeasure ℝ unitMeasure R` and
     `YoungMeasureSpace ℝ unitMeasure`.
2. **Pointwise convergence**:
   - `limit3_pointwise`, `limit3_pointwise_boundedYoungMeasure`,
     `limit3_pointwise_of_boundedYoungMeasure`, `limit3_pointwise_nonneg`,
     `limit3_pointwise_stepGraphFunction`, and `limit3_pointwise_stepGraphFunction_nonneg`.
3. **Dirichlet energy convergence**:
   - `dirichlet_tendsto_of_bounded`, `dirichlet_tendsto_of_bounded_nonneg`,
     `dirichlet_tendsto_of_Linf_bdd`, `dirichlet_tendsto_of_Linf_bdd_nonneg`,
     `dirichlet_tendsto_of_stepGraphFunction`, and
     `dirichlet_tendsto_of_stepGraphFunction_nonneg`.
4. **Dirichlet `Γ`-convergence**:
   - `stepDirichletEreal` on `BoundedYoungMeasure ℝ unitMeasure R` together with
     `tendstoGamma_stepDirichlet`, `tendstoGammaFilter_stepDirichlet`,
     `tendstoGamma_stepDirichlet_nonneg`, `tendstoGammaFilter_stepDirichlet_nonneg`, and
     continuum `tendstoGamma_graphonDirichlet_bounded`.
5. **Double-well convergence**:
   - `doubleWell_tendsto_of_tendstoNarrowly` (`Φ : ℝ →ᵇ ℝ`),
     `doubleWell_tendsto_of_stepGraphFunction`, `doubleWell_tendsto_of_boundedYoungMeasure`
     (any continuous `Φ : ℝ → ℝ`), and `continuous_graphonDoubleWell_boundedYoungMeasure`.
6. **Ginzburg--Landau `Γ`-convergence**:
   - `stepGLEreal` and `stepGLEreal_eq_add`, plus `tendstoGamma_stepGL`,
     `tendstoGammaFilter_stepGL`, `tendstoGamma_stepGL_nonneg`, `tendstoGammaFilter_stepGL_nonneg`,
     and continuum `tendstoGamma_graphonGL_bounded_stepW`.
7. **Variational minimizer convergence**:
   - `exists_isMinOn_graphGL`, `isMinOn_stepGLEreal_of_isMinOn_graphGL`,
     `limit3_minimizer_subseq`, `limit3_isMinOn_of_tendsto`, `limit3_tendsto_iInf`,
     `limit3_tendsto_iInf_real`, and `limit3_tendsto_of_isMinOn`.

## Source correspondence

Corresponds to `GL-reformatted-v8-clean-arXiv.tex`
(`arXiv:2408.00422v8`), Section 6.1.2 (`\label{sec: limit (3)}`, lines 811–985) and Section 7
setup (lines 1102–1128).

## Source notes

- Lemma `\label{lemma: limit 3 pointwise}` in the source text states `W_n ∈ L^p((0, 1)^2)` and
  `W_n →_□ W`, while its proof (line 877) invokes uniform `L¹` boundedness of `W_n` (`∀ n,
  ∫ |W_n| ≤ C_W`, which follows automatically when `W_n ≥ 0` a.e. by
  `l1_bdd_of_tendstoCutNorm_nonneg`); both the uniform `L¹`-bounded and nonnegative-kernel
  formulations are provided.
- Theorem `\label{thm: dirichlet gamma convergence}` and Corollary `\label{cor: gl gamma
  convergence}` are formulated on `BoundedYoungMeasure ℝ unitMeasure R`, matching the uniform
  `L^∞` bound `sup_n ‖u_n‖_∞ < ∞` in `\label{lemma: limit 3 pointwise}` and
  `\label{cor: dirichlet convergence}`, and allowing unbounded continuous integrands such as
  `(s - t)^2` and `doubleWell`.
-/

@[expose] public section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped BoundedContinuousFunction ENNReal Topology

namespace Papers.arxiv_2408_00422

/-! ### 1. Precompactness and Narrow-Limit Boundedness -/

section Precompactness

private noncomputable def tailBumpBCF (R : ℝ) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t : ℝ ↦ min (1 : ℝ) (max (0 : ℝ) (|t| - R)))
    (continuous_const.min (continuous_const.max (continuous_abs.sub continuous_const)))
    1 fun t ↦ by
      have h0 : 0 ≤ min (1 : ℝ) (max (0 : ℝ) (|t| - R)) := le_min zero_le_one (le_max_left _ _)
      have h1 : min (1 : ℝ) (max (0 : ℝ) (|t| - R)) ≤ 1 := min_le_left _ _
      rw [Real.norm_eq_abs, abs_of_nonneg h0]
      exact h1

private lemma tailBumpBCF_apply (R t : ℝ) :
    tailBumpBCF R t = min (1 : ℝ) (max (0 : ℝ) (|t| - R)) := rfl

private lemma tailBumpBCF_nonneg (R t : ℝ) : 0 ≤ tailBumpBCF R t := by
  rw [tailBumpBCF_apply]
  exact le_min zero_le_one (le_max_left _ _)

private lemma tailBumpBCF_eq_zero_of_mem_Icc {R t : ℝ} (ht : t ∈ Set.Icc (-R) R) :
    tailBumpBCF R t = 0 := by
  rw [tailBumpBCF_apply]
  have habs : |t| ≤ R := abs_le.mpr ht
  rw [max_eq_left (sub_nonpos.mpr habs), min_eq_right zero_le_one]

private lemma tailBumpBCF_pos_of_not_mem_Icc {R t : ℝ} (ht : t ∉ Set.Icc (-R) R) :
    0 < tailBumpBCF R t := by
  rw [tailBumpBCF_apply]
  have hgt : R < |t| := by
    by_contra! hle
    exact ht (abs_le.mp hle)
  exact lt_min zero_lt_one (lt_max_of_lt_right (sub_pos.mpr hgt))

/-- Any narrow limit in `YoungMeasureSpace ℝ unitMeasure` of bounded Young measures of radius `R`
remains a bounded Young measure of radius `R`. -/
theorem isBoundedYoungMeasure_of_tendstoNarrowly {η : ℕ → ℝ → Measure ℝ} {R : ℝ}
    (hη : ∀ n, IsBoundedYoungMeasure unitMeasure (η n) R)
    {ν₀ : YoungMeasureSpace ℝ unitMeasure} (hlim : TendstoNarrowly unitMeasure η ν₀.toFun) :
    IsBoundedYoungMeasure unitMeasure ν₀.toFun R := by
  have hR : 0 ≤ R := (hη 0).nonneg
  have hzero_n : ∀ n, ∫ x, youngPairing (η n x) (tailBumpBCF R) * (1 : ℝ) ∂unitMeasure = 0 := by
    intro n
    have hae : (fun x ↦ youngPairing (η n x) (tailBumpBCF R) * (1 : ℝ)) =ᵐ[unitMeasure] 0 := by
      filter_upwards [(hη n).ae_mem_Icc] with x hx
      have := (hη n).isYoungMeasure.isProbabilityMeasure x
      have hsub : (fun t ↦ tailBumpBCF R t) =ᵐ[η n x] 0 :=
        hx.mono fun t ht ↦ tailBumpBCF_eq_zero_of_mem_Icc ht
      simp only [Pi.zero_apply, mul_one, youngPairing_apply]
      rw [integral_congr_ae hsub]
      simp
    rw [integral_congr_ae hae]
    simp
  have htend := hlim (tailBumpBCF R) (fun _ ↦ 1) (integrable_const 1)
  simp_rw [hzero_n] at htend
  have hint_eq : ∫ x, youngPairing (ν₀.toFun x) (tailBumpBCF R) * (1 : ℝ) ∂unitMeasure = 0 :=
    tendsto_nhds_unique htend tendsto_const_nhds
  simp_rw [mul_one] at hint_eq
  have hint_tail : Integrable (fun x ↦ youngPairing (ν₀.toFun x) (tailBumpBCF R)) unitMeasure :=
    Integrable.of_bound
      (ν₀.isYoung.stronglyMeasurable_youngPairing
        (tailBumpBCF R).continuous.stronglyMeasurable).aestronglyMeasurable
      ‖tailBumpBCF R‖
      (.of_forall fun x ↦ by
        have := ν₀.isYoung.isProbabilityMeasure x
        rw [Real.norm_eq_abs]
        exact abs_youngPairing_boundedContinuousFunction_le _ _)
  have hnn_outer : ∀ x, 0 ≤ youngPairing (ν₀.toFun x) (tailBumpBCF R) := fun x ↦ by
    rw [youngPairing_apply]
    exact integral_nonneg (tailBumpBCF_nonneg R)
  have hae_x : (fun x ↦ youngPairing (ν₀.toFun x) (tailBumpBCF R)) =ᵐ[unitMeasure] 0 :=
    (integral_eq_zero_iff_of_nonneg hnn_outer hint_tail).mp hint_eq
  refine ⟨ν₀.isYoung, hR, hae_x.mono fun x hx ↦ ?_⟩
  have := ν₀.isYoung.isProbabilityMeasure x
  have hae_t : (fun t ↦ tailBumpBCF R t) =ᵐ[ν₀.toFun x] 0 :=
    (integral_eq_zero_iff_of_nonneg (tailBumpBCF_nonneg R)
      ((tailBumpBCF R).integrable (ν₀.toFun x))).mp hx
  change ∀ᵐ t ∂(ν₀.toFun x), tailBumpBCF R t = 0 at hae_t
  refine measure_mono_null (fun t ht ↦ ?_) (ae_iff.mp hae_t)
  exact (tailBumpBCF_pos_of_not_mem_Icc ht).ne'

/-- Narrow-limit boundedness for Dirac Young measures generated by a uniformly bounded sequence
of measurable functions `|u n x| ≤ R`. -/
theorem isBoundedYoungMeasure_of_tendstoNarrowly_dirac {u : ℕ → ℝ → ℝ}
    (hu_meas : ∀ n, Measurable (u n)) {R : ℝ} (hu_bdd : ∀ n x, |u n x| ≤ R)
    {ν₀ : YoungMeasureSpace ℝ unitMeasure}
    (hlim : TendstoNarrowly unitMeasure (fun n x ↦ Measure.dirac (u n x)) ν₀.toFun) :
    IsBoundedYoungMeasure unitMeasure ν₀.toFun R := by
  have hR : 0 ≤ R := (abs_nonneg (u 0 0)).trans (hu_bdd 0 0)
  exact isBoundedYoungMeasure_of_tendstoNarrowly
    (fun n ↦ IsBoundedYoungMeasure.dirac hR (hu_meas n) (.of_forall (hu_bdd n))) hlim

/-- **Limit (3) Precompactness (`L^∞`-bounded sequences)**: any uniformly bounded sequence of
measurable functions `u n : ℝ → ℝ` (`∀ n x, |u n x| ≤ R`) generates Dirac Young measures that are
sequentially precompact in both `BoundedYoungMeasure ℝ unitMeasure R` and
`YoungMeasureSpace ℝ unitMeasure`. -/
theorem limit3_precompact_of_Linf_bdd {u : ℕ → ℝ → ℝ} (hu_meas : ∀ n, Measurable (u n))
    {R : ℝ} (hu_bdd : ∀ n x, |u n x| ≤ R) :
    ∃ (φ : ℕ → ℕ) (ν₀ : BoundedYoungMeasure ℝ unitMeasure R),
      StrictMono φ ∧
      TendstoNarrowly unitMeasure (fun k x ↦ Measure.dirac (u (φ k) x)) ν₀.toFun ∧
      (∃ hb : ∀ n, IsBoundedYoungMeasure unitMeasure (fun x ↦ Measure.dirac (u n x)) R,
        Tendsto (fun k ↦ (⟨fun x ↦ Measure.dirac (u (φ k) x), hb (φ k)⟩ :
          BoundedYoungMeasure ℝ unitMeasure R)) atTop (𝓝 ν₀)) ∧
      Tendsto (fun k ↦ (⟨fun x ↦ Measure.dirac (u (φ k) x),
        isYoungMeasure_dirac (hu_meas (φ k))⟩ : YoungMeasureSpace ℝ unitMeasure))
        atTop (𝓝 ν₀.toYoungMeasureSpace) := by
  have hR : 0 ≤ R := (abs_nonneg (u 0 0)).trans (hu_bdd 0 0)
  have hb : ∀ n, IsBoundedYoungMeasure unitMeasure (fun x ↦ Measure.dirac (u n x)) R :=
    fun n ↦ IsBoundedYoungMeasure.dirac hR (hu_meas n) (.of_forall (hu_bdd n))
  obtain ⟨φ, η, hφ, hη, hlim⟩ :=
    exists_subseq_tendsto_youngMeasure_of_sigmaFinite (μ := unitMeasure) hb
  have hnarrow : TendstoNarrowly unitMeasure (fun k x ↦ Measure.dirac (u (φ k) x)) η :=
    fun f g hg ↦ hlim f f.continuous g hg
  let ν₀ : BoundedYoungMeasure ℝ unitMeasure R := ⟨η, hη⟩
  refine ⟨φ, ν₀, hφ, hnarrow, ⟨hb, ?_⟩, ?_⟩
  · exact BoundedYoungMeasure.tendsto_iff_tendstoNarrowly.mpr hnarrow
  · exact YoungMeasureSpace.tendsto_iff_tendstoNarrowly.mpr hnarrow

/-- Specialization of `limit3_precompact_of_Linf_bdd` to sequences of discrete step graph
functions `stepGraphFunction (m n) (u n)` with `0 < m n` and `|u n i| ≤ R`. -/
theorem limit3_precompact_stepGraphFunction {m : ℕ → ℕ} (hm : ∀ n, 0 < m n)
    (u : ∀ n, Fin (m n) → ℝ) {R : ℝ} (hu_bdd : ∀ n i, |u n i| ≤ R) :
    ∃ (φ : ℕ → ℕ) (ν₀ : BoundedYoungMeasure ℝ unitMeasure R),
      StrictMono φ ∧
      TendstoNarrowly unitMeasure
        (fun k x ↦ Measure.dirac (stepGraphFunction (m (φ k)) (u (φ k)) x)) ν₀.toFun ∧
      (∃ hb : ∀ n, IsBoundedYoungMeasure unitMeasure
          (fun x ↦ Measure.dirac (stepGraphFunction (m n) (u n) x)) R,
        Tendsto (fun k ↦ (⟨fun x ↦ Measure.dirac (stepGraphFunction (m (φ k)) (u (φ k)) x),
          hb (φ k)⟩ : BoundedYoungMeasure ℝ unitMeasure R)) atTop (𝓝 ν₀)) ∧
      Tendsto (fun k ↦ (⟨fun x ↦ Measure.dirac (stepGraphFunction (m (φ k)) (u (φ k)) x),
        isYoungMeasure_dirac (measurable_stepGraphFunction (m (φ k)) (u (φ k)))⟩ :
          YoungMeasureSpace ℝ unitMeasure))
        atTop (𝓝 ν₀.toYoungMeasureSpace) := by
  have hR : 0 ≤ R := (abs_nonneg (u 0 ⟨0, hm 0⟩)).trans (hu_bdd 0 ⟨0, hm 0⟩)
  exact limit3_precompact_of_Linf_bdd (fun n ↦ measurable_stepGraphFunction (m n) (u n))
    (fun n x ↦ abs_stepGraphFunction_le hR (hu_bdd n) x)

end Precompactness

/-! ### 2. Pointwise Convergence -/

section PointwiseLimit3

private lemma integral_abs_stepGraphonFn {m : ℕ} (hm : 0 < m) (A : Fin m → Fin m → ℝ) :
    ∫ p, |stepGraphonFn m A p.1 p.2| ∂unitProdMeasure =
      (1 / (m : ℝ) ^ 2) * ∑ i : Fin m, ∑ j : Fin m, |A i j| := by
  have heq := integral_stepGraphonFn_mul_comp hm (fun i j ↦ |A i j|) (fun _ ↦ (1 : ℝ))
    (fun _ ↦ (1 : ℝ))
  have hae : ∀ᵐ p : ℝ × ℝ ∂unitProdMeasure,
      p.1 ∈ unitOpenInterval ∧ p.2 ∈ unitOpenInterval :=
    ((Measure.quasiMeasurePreserving_fst (μ := unitMeasure) (ν := unitMeasure)).ae
      ae_mem_unitOpenInterval).and
      ((Measure.quasiMeasurePreserving_snd (μ := unitMeasure) (ν := unitMeasure)).ae
        ae_mem_unitOpenInterval)
  have hkern : (fun p : ℝ × ℝ ↦ stepGraphonFn m (fun i j ↦ |A i j|) p.1 p.2 * 1) =ᵐ[
      unitProdMeasure] fun p ↦ |stepGraphonFn m A p.1 p.2| := by
    refine hae.mono fun p ⟨hp1, hp2⟩ ↦ ?_
    rw [← iUnion_stepInterval_eq_unitOpenInterval hm, Set.mem_iUnion] at hp1 hp2
    obtain ⟨i, hi⟩ := hp1
    obtain ⟨j, hj⟩ := hp2
    dsimp only
    rw [stepGraphonFn_apply_of_mem (fun i j ↦ |A i j|) hi hj, stepGraphonFn_apply_of_mem A hi hj,
      mul_one]
  rw [← integral_congr_ae hkern]
  simpa only [mul_one] using heq

private lemma stepGraphonFn_nonneg {m : ℕ} {A : Fin m → Fin m → ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (x y : ℝ) : 0 ≤ stepGraphonFn m A x y := by
  rw [stepGraphonFn_def]
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    Set.indicator_nonneg (fun _ _ ↦ hA i j) _

/-- Evaluating `graphonFunctional (stepGraphonFn m A) f` on the Dirac Young measure of
`stepGraphFunction m u` recovers `(1 / m^2) * ∑ i, ∑ j, A i j * f (u i, u j)` for `0 < m`. -/
theorem graphonFunctional_dirac_stepGraphFunction {m : ℕ} (hm : 0 < m)
    (A : Fin m → Fin m → ℝ) (f : ℝ × ℝ → ℝ) (u : Fin m → ℝ) :
    graphonFunctional (stepGraphonFn m A) f
        (fun x ↦ Measure.dirac (stepGraphFunction m u x)) =
      (1 / (m : ℝ) ^ 2) * ∑ i : Fin m, ∑ j : Fin m, A i j * f (u i, u j) := by
  rw [graphonFunctional_dirac]
  exact integral_stepGraphonFn_mul_comp hm A u f

/-- **Lemma:** under `W_n →_□ W`, `W ∈ L¹(unitProdMeasure)`,
`W_n n ∈ L¹(unitProdMeasure)` with uniform `L¹` bound `∫ |W_n n| ≤ C_W`, and `|u n x| ≤ R`,
any subsequence `δ_{u (φ k)} → ν₀` narrowly in `YoungMeasureSpace ℝ unitMeasure` satisfies
`graphonFunctional (W_n (φ k)) f (δ_{u (φ k)}) → graphonFunctional W f ν₀.toFun` for every
`f : ℝ × ℝ →ᵇ ℝ`. -/
theorem limit3_pointwise {W_n : ℕ → ℝ → ℝ → ℝ} {W : ℝ → ℝ → ℝ}
    (hcut : TendstoCutNorm W_n W) (hW_int : Integrable (Function.uncurry W) unitProdMeasure)
    (hW_n_int : ∀ n, Integrable (Function.uncurry (W_n n)) unitProdMeasure)
    {C_W : ℝ} (hW_n_L1 : ∀ n, ∫ p, |W_n n p.1 p.2| ∂unitProdMeasure ≤ C_W)
    (f : ℝ × ℝ →ᵇ ℝ) {u : ℕ → ℝ → ℝ} (hu_meas : ∀ n, Measurable (u n))
    {R : ℝ} (hu_bdd : ∀ n x, |u n x| ≤ R)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {ν₀ : YoungMeasureSpace ℝ unitMeasure}
    (hν : Tendsto (fun k ↦ (⟨fun x ↦ Measure.dirac (u (φ k) x),
      isYoungMeasure_dirac (hu_meas (φ k))⟩ : YoungMeasureSpace ℝ unitMeasure))
      atTop (𝓝 ν₀)) :
    Tendsto (fun k ↦ graphonFunctional (W_n (φ k)) f (fun x ↦ Measure.dirac (u (φ k) x)))
      atTop (𝓝 (graphonFunctional W f ν₀.toFun)) := by
  have hR : 0 ≤ R := (abs_nonneg (u 0 0)).trans (hu_bdd 0 0)
  have hnarrow : TendstoNarrowly unitMeasure (fun k x ↦ Measure.dirac (u (φ k) x)) ν₀.toFun :=
    YoungMeasureSpace.tendsto_iff_tendstoNarrowly.mp hν
  have hν₀_bdd : IsBoundedYoungMeasure unitMeasure ν₀.toFun R :=
    isBoundedYoungMeasure_of_tendstoNarrowly_dirac (fun k ↦ hu_meas (φ k))
      (fun k x ↦ hu_bdd (φ k) x) hnarrow
  let η : ℕ → BoundedYoungMeasure ℝ unitMeasure R := fun k ↦
    ⟨fun x ↦ Measure.dirac (u (φ k) x),
      IsBoundedYoungMeasure.dirac hR (hu_meas (φ k)) (.of_forall (hu_bdd (φ k)))⟩
  let η₀ : BoundedYoungMeasure ℝ unitMeasure R := ⟨ν₀.toFun, hν₀_bdd⟩
  have hη : Tendsto η atTop (𝓝 η₀) := BoundedYoungMeasure.tendsto_iff_tendstoNarrowly.mpr hnarrow
  have hcut_φ : TendstoCutNorm (fun k ↦ W_n (φ k)) W :=
    (tendstoCutNorm_iff.mp hcut).comp hφ
  exact graphonFunctional_tendsto_of_boundedYoungMeasure hcut_φ hW_int (fun k ↦ hW_n_int (φ k))
    (fun k ↦ hW_n_L1 (φ k)) f hη

/-- Bounded Young measure subsequence form of `limit3_pointwise` in
`BoundedYoungMeasure ℝ unitMeasure R`. -/
theorem limit3_pointwise_boundedYoungMeasure {W_n : ℕ → ℝ → ℝ → ℝ} {W : ℝ → ℝ → ℝ}
    (hcut : TendstoCutNorm W_n W) (hW_int : Integrable (Function.uncurry W) unitProdMeasure)
    (hW_n_int : ∀ n, Integrable (Function.uncurry (W_n n)) unitProdMeasure)
    {C_W : ℝ} (hW_n_L1 : ∀ n, ∫ p, |W_n n p.1 p.2| ∂unitProdMeasure ≤ C_W)
    (f : ℝ × ℝ →ᵇ ℝ) {R : ℝ} {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {ν : ℕ → BoundedYoungMeasure ℝ unitMeasure R} {ν₀ : BoundedYoungMeasure ℝ unitMeasure R}
    (hν : Tendsto (fun k ↦ ν (φ k)) atTop (𝓝 ν₀)) :
    Tendsto (fun k ↦ graphonFunctional (W_n (φ k)) f (ν (φ k)).toFun) atTop
      (𝓝 (graphonFunctional W f ν₀.toFun)) :=
  graphonFunctional_tendsto_of_boundedYoungMeasure ((tendstoCutNorm_iff.mp hcut).comp hφ)
    hW_int (fun k ↦ hW_n_int (φ k)) (fun k ↦ hW_n_L1 (φ k)) f hν

/-- Direct non-subsequence `BoundedYoungMeasure` form of `limit3_pointwise`. -/
theorem limit3_pointwise_of_boundedYoungMeasure {W_n : ℕ → ℝ → ℝ → ℝ} {W : ℝ → ℝ → ℝ}
    (hcut : TendstoCutNorm W_n W) (hW_int : Integrable (Function.uncurry W) unitProdMeasure)
    (hW_n_int : ∀ n, Integrable (Function.uncurry (W_n n)) unitProdMeasure)
    {C_W : ℝ} (hW_n_L1 : ∀ n, ∫ p, |W_n n p.1 p.2| ∂unitProdMeasure ≤ C_W)
    (f : ℝ × ℝ →ᵇ ℝ) {R : ℝ}
    {ν : ℕ → BoundedYoungMeasure ℝ unitMeasure R} {ν₀ : BoundedYoungMeasure ℝ unitMeasure R}
    (hν : Tendsto ν atTop (𝓝 ν₀)) :
    Tendsto (fun n ↦ graphonFunctional (W_n n) f (ν n).toFun) atTop
      (𝓝 (graphonFunctional W f ν₀.toFun)) :=
  graphonFunctional_tendsto_of_boundedYoungMeasure hcut hW_int hW_n_int hW_n_L1 f hν

/-- Nonnegative-kernel variant of `limit3_pointwise`, deriving the uniform `L¹` bound from
`0 ≤ W_n n` a.e. and cut-norm convergence. -/
theorem limit3_pointwise_nonneg {W_n : ℕ → ℝ → ℝ → ℝ} {W : ℝ → ℝ → ℝ}
    (hcut : TendstoCutNorm W_n W) (hW_nn : ∀ n, ∀ᵐ p ∂unitProdMeasure, 0 ≤ W_n n p.1 p.2)
    (hW_n_int : ∀ n, Integrable (Function.uncurry (W_n n)) unitProdMeasure)
    (hW_int : Integrable (Function.uncurry W) unitProdMeasure)
    (f : ℝ × ℝ →ᵇ ℝ) {u : ℕ → ℝ → ℝ} (hu_meas : ∀ n, Measurable (u n))
    {R : ℝ} (hu_bdd : ∀ n x, |u n x| ≤ R)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {ν₀ : YoungMeasureSpace ℝ unitMeasure}
    (hν : Tendsto (fun k ↦ (⟨fun x ↦ Measure.dirac (u (φ k) x),
      isYoungMeasure_dirac (hu_meas (φ k))⟩ : YoungMeasureSpace ℝ unitMeasure))
      atTop (𝓝 ν₀)) :
    Tendsto (fun k ↦ graphonFunctional (W_n (φ k)) f (fun x ↦ Measure.dirac (u (φ k) x)))
      atTop (𝓝 (graphonFunctional W f ν₀.toFun)) := by
  obtain ⟨_, C_W, hC_W⟩ := l1_bdd_of_tendstoCutNorm_nonneg hW_nn hW_n_int hW_int hcut
  exact limit3_pointwise hcut hW_int hW_n_int hC_W f hu_meas hu_bdd hφ hν

/-- Discrete step-graph-function version of `limit3_pointwise`. -/
theorem limit3_pointwise_stepGraphFunction {m : ℕ → ℕ} (hm : ∀ n, 0 < m n)
    {A : ∀ n, Fin (m n) → Fin (m n) → ℝ} {W : ℝ → ℝ → ℝ}
    (hcut : TendstoCutNorm (fun n ↦ stepGraphonFn (m n) (A n)) W)
    (hW_int : Integrable (Function.uncurry W) unitProdMeasure)
    {C_W : ℝ} (hA_L1 : ∀ n, (1 / (m n : ℝ) ^ 2) * ∑ i, ∑ j, |A n i j| ≤ C_W)
    (f : ℝ × ℝ →ᵇ ℝ) {u : ∀ n, Fin (m n) → ℝ} {R : ℝ} (hu_bdd : ∀ n i, |u n i| ≤ R)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {ν₀ : YoungMeasureSpace ℝ unitMeasure}
    (hν : Tendsto (fun k ↦ (⟨fun x ↦ Measure.dirac
      (stepGraphFunction (m (φ k)) (u (φ k)) x),
      isYoungMeasure_dirac (measurable_stepGraphFunction (m (φ k)) (u (φ k)))⟩ :
        YoungMeasureSpace ℝ unitMeasure)) atTop (𝓝 ν₀)) :
    Tendsto (fun k ↦ graphonFunctional (stepGraphonFn (m (φ k)) (A (φ k))) f
        (fun x ↦ Measure.dirac (stepGraphFunction (m (φ k)) (u (φ k)) x)))
      atTop (𝓝 (graphonFunctional W f ν₀.toFun)) := by
  have hR : 0 ≤ R := (abs_nonneg (u 0 ⟨0, hm 0⟩)).trans (hu_bdd 0 ⟨0, hm 0⟩)
  have hW_n_int : ∀ n, Integrable (Function.uncurry (stepGraphonFn (m n) (A n)))
      unitProdMeasure := fun n ↦ integrable_uncurry_stepGraphonFn (m n) (A n)
  have hW_n_L1 : ∀ n, ∫ p, |stepGraphonFn (m n) (A n) p.1 p.2| ∂unitProdMeasure ≤ C_W := fun n ↦ by
    rw [integral_abs_stepGraphonFn (hm n) (A n)]
    exact hA_L1 n
  exact limit3_pointwise hcut hW_int hW_n_int hW_n_L1 f
    (fun n ↦ measurable_stepGraphFunction (m n) (u n))
    (fun n x ↦ abs_stepGraphFunction_le hR (hu_bdd n) x) hφ hν

/-- Nonnegative-weight discrete step-graph-function version of `limit3_pointwise`. -/
theorem limit3_pointwise_stepGraphFunction_nonneg {m : ℕ → ℕ} (hm : ∀ n, 0 < m n)
    {A : ∀ n, Fin (m n) → Fin (m n) → ℝ} (hA_nn : ∀ n i j, 0 ≤ A n i j) {W : ℝ → ℝ → ℝ}
    (hcut : TendstoCutNorm (fun n ↦ stepGraphonFn (m n) (A n)) W)
    (hW_int : Integrable (Function.uncurry W) unitProdMeasure)
    (f : ℝ × ℝ →ᵇ ℝ) {u : ∀ n, Fin (m n) → ℝ} {R : ℝ} (hu_bdd : ∀ n i, |u n i| ≤ R)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {ν₀ : YoungMeasureSpace ℝ unitMeasure}
    (hν : Tendsto (fun k ↦ (⟨fun x ↦ Measure.dirac
      (stepGraphFunction (m (φ k)) (u (φ k)) x),
      isYoungMeasure_dirac (measurable_stepGraphFunction (m (φ k)) (u (φ k)))⟩ :
        YoungMeasureSpace ℝ unitMeasure)) atTop (𝓝 ν₀)) :
    Tendsto (fun k ↦ graphonFunctional (stepGraphonFn (m (φ k)) (A (φ k))) f
        (fun x ↦ Measure.dirac (stepGraphFunction (m (φ k)) (u (φ k)) x)))
      atTop (𝓝 (graphonFunctional W f ν₀.toFun)) := by
  have hR : 0 ≤ R := (abs_nonneg (u 0 ⟨0, hm 0⟩)).trans (hu_bdd 0 ⟨0, hm 0⟩)
  exact limit3_pointwise_nonneg hcut
    (fun n ↦ .of_forall fun p ↦ stepGraphonFn_nonneg (hA_nn n) p.1 p.2)
    (fun n ↦ integrable_uncurry_stepGraphonFn (m n) (A n)) hW_int f
    (fun n ↦ measurable_stepGraphFunction (m n) (u n))
    (fun n x ↦ abs_stepGraphFunction_le hR (hu_bdd n) x) hφ hν

end PointwiseLimit3

/-! ### 3. Dirichlet Energy Convergence -/

section DirichletConvergence

private lemma continuous_sq_sub : Continuous (fun q : ℝ × ℝ ↦ (q.1 - q.2) ^ 2) := by
  fun_prop

/-- **Corollary (`\label{cor: dirichlet convergence}`, bounded Young measures):** under
`W_n →_□ W`, `W ∈ L¹`, `W_n n ∈ L¹` with uniform `L¹` bound `∫ |W_n n| ≤ C_W`, and
`ν n → ν₀` in `BoundedYoungMeasure ℝ unitMeasure R`, `graphonDirichlet (W_n n) (ν n).toFun`
converges to `graphonDirichlet W ν₀.toFun`. -/
theorem dirichlet_tendsto_of_bounded {W_n : ℕ → ℝ → ℝ → ℝ} {W : ℝ → ℝ → ℝ}
    (hcut : TendstoCutNorm W_n W) (hW_int : Integrable (Function.uncurry W) unitProdMeasure)
    (hW_n_int : ∀ n, Integrable (Function.uncurry (W_n n)) unitProdMeasure)
    {C_W : ℝ} (hW_n_L1 : ∀ n, ∫ p, |W_n n p.1 p.2| ∂unitProdMeasure ≤ C_W)
    {R : ℝ} {ν : ℕ → BoundedYoungMeasure ℝ unitMeasure R}
    {ν₀ : BoundedYoungMeasure ℝ unitMeasure R} (hν : Tendsto ν atTop (𝓝 ν₀)) :
    Tendsto (fun n ↦ graphonDirichlet (W_n n) (ν n).toFun) atTop
      (𝓝 (graphonDirichlet W ν₀.toFun)) :=
  graphonFunctional_tendsto_of_boundedYoungMeasure_continuous hcut hW_int hW_n_int hW_n_L1
    continuous_sq_sub hν

/-- Nonnegative-kernel variant of `dirichlet_tendsto_of_bounded`. -/
theorem dirichlet_tendsto_of_bounded_nonneg {W_n : ℕ → ℝ → ℝ → ℝ} {W : ℝ → ℝ → ℝ}
    (hcut : TendstoCutNorm W_n W) (hW_nn : ∀ n, ∀ᵐ p ∂unitProdMeasure, 0 ≤ W_n n p.1 p.2)
    (hW_n_int : ∀ n, Integrable (Function.uncurry (W_n n)) unitProdMeasure)
    (hW_int : Integrable (Function.uncurry W) unitProdMeasure)
    {R : ℝ} {ν : ℕ → BoundedYoungMeasure ℝ unitMeasure R}
    {ν₀ : BoundedYoungMeasure ℝ unitMeasure R} (hν : Tendsto ν atTop (𝓝 ν₀)) :
    Tendsto (fun n ↦ graphonDirichlet (W_n n) (ν n).toFun) atTop
      (𝓝 (graphonDirichlet W ν₀.toFun)) :=
  graphonFunctional_tendsto_of_boundedYoungMeasure_continuous_nonneg hcut hW_nn hW_n_int hW_int
    continuous_sq_sub hν

/-- `YoungMeasureSpace` version of `dirichlet_tendsto_of_bounded` for uniformly `L^∞`-bounded
measurable functions `|u n x| ≤ R` along a narrowly convergent subsequence `δ_{u (φ k)} → ν₀`. -/
theorem dirichlet_tendsto_of_Linf_bdd {W_n : ℕ → ℝ → ℝ → ℝ} {W : ℝ → ℝ → ℝ}
    (hcut : TendstoCutNorm W_n W) (hW_int : Integrable (Function.uncurry W) unitProdMeasure)
    (hW_n_int : ∀ n, Integrable (Function.uncurry (W_n n)) unitProdMeasure)
    {C_W : ℝ} (hW_n_L1 : ∀ n, ∫ p, |W_n n p.1 p.2| ∂unitProdMeasure ≤ C_W)
    {u : ℕ → ℝ → ℝ} (hu_meas : ∀ n, Measurable (u n)) {R : ℝ} (hu_bdd : ∀ n x, |u n x| ≤ R)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {ν₀ : YoungMeasureSpace ℝ unitMeasure}
    (hν : Tendsto (fun k ↦ (⟨fun x ↦ Measure.dirac (u (φ k) x),
      isYoungMeasure_dirac (hu_meas (φ k))⟩ : YoungMeasureSpace ℝ unitMeasure))
      atTop (𝓝 ν₀)) :
    Tendsto (fun k ↦ graphonDirichlet (W_n (φ k)) (fun x ↦ Measure.dirac (u (φ k) x)))
      atTop (𝓝 (graphonDirichlet W ν₀.toFun)) := by
  have hR : 0 ≤ R := (abs_nonneg (u 0 0)).trans (hu_bdd 0 0)
  have hnarrow : TendstoNarrowly unitMeasure (fun k x ↦ Measure.dirac (u (φ k) x)) ν₀.toFun :=
    YoungMeasureSpace.tendsto_iff_tendstoNarrowly.mp hν
  have hν₀_bdd : IsBoundedYoungMeasure unitMeasure ν₀.toFun R :=
    isBoundedYoungMeasure_of_tendstoNarrowly_dirac (fun k ↦ hu_meas (φ k))
      (fun k x ↦ hu_bdd (φ k) x) hnarrow
  let η : ℕ → BoundedYoungMeasure ℝ unitMeasure R := fun k ↦
    ⟨fun x ↦ Measure.dirac (u (φ k) x),
      IsBoundedYoungMeasure.dirac hR (hu_meas (φ k)) (.of_forall (hu_bdd (φ k)))⟩
  let η₀ : BoundedYoungMeasure ℝ unitMeasure R := ⟨ν₀.toFun, hν₀_bdd⟩
  have hη : Tendsto η atTop (𝓝 η₀) := BoundedYoungMeasure.tendsto_iff_tendstoNarrowly.mpr hnarrow
  exact dirichlet_tendsto_of_bounded ((tendstoCutNorm_iff.mp hcut).comp hφ) hW_int
    (fun k ↦ hW_n_int (φ k)) (fun k ↦ hW_n_L1 (φ k)) hη

/-- Nonnegative-kernel `YoungMeasureSpace` version of `dirichlet_tendsto_of_Linf_bdd`. -/
theorem dirichlet_tendsto_of_Linf_bdd_nonneg {W_n : ℕ → ℝ → ℝ → ℝ} {W : ℝ → ℝ → ℝ}
    (hcut : TendstoCutNorm W_n W) (hW_nn : ∀ n, ∀ᵐ p ∂unitProdMeasure, 0 ≤ W_n n p.1 p.2)
    (hW_n_int : ∀ n, Integrable (Function.uncurry (W_n n)) unitProdMeasure)
    (hW_int : Integrable (Function.uncurry W) unitProdMeasure)
    {u : ℕ → ℝ → ℝ} (hu_meas : ∀ n, Measurable (u n)) {R : ℝ} (hu_bdd : ∀ n x, |u n x| ≤ R)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {ν₀ : YoungMeasureSpace ℝ unitMeasure}
    (hν : Tendsto (fun k ↦ (⟨fun x ↦ Measure.dirac (u (φ k) x),
      isYoungMeasure_dirac (hu_meas (φ k))⟩ : YoungMeasureSpace ℝ unitMeasure))
      atTop (𝓝 ν₀)) :
    Tendsto (fun k ↦ graphonDirichlet (W_n (φ k)) (fun x ↦ Measure.dirac (u (φ k) x)))
      atTop (𝓝 (graphonDirichlet W ν₀.toFun)) := by
  obtain ⟨_, C_W, hC_W⟩ := l1_bdd_of_tendstoCutNorm_nonneg hW_nn hW_n_int hW_int hcut
  exact dirichlet_tendsto_of_Linf_bdd hcut hW_int hW_n_int hC_W hu_meas hu_bdd hφ hν

/-- Discrete step-graph-function Dirichlet convergence:
`graphDirichlet (m (φ k)) (A (φ k)) (u (φ k)) → graphonDirichlet W ν₀.toFun`. -/
theorem dirichlet_tendsto_of_stepGraphFunction {m : ℕ → ℕ} (hm : ∀ n, 0 < m n)
    {A : ∀ n, Fin (m n) → Fin (m n) → ℝ} {W : ℝ → ℝ → ℝ}
    (hcut : TendstoCutNorm (fun n ↦ stepGraphonFn (m n) (A n)) W)
    (hW_int : Integrable (Function.uncurry W) unitProdMeasure)
    {C_W : ℝ} (hA_L1 : ∀ n, (1 / (m n : ℝ) ^ 2) * ∑ i, ∑ j, |A n i j| ≤ C_W)
    {u : ∀ n, Fin (m n) → ℝ} {R : ℝ} (hu_bdd : ∀ n i, |u n i| ≤ R)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {ν₀ : YoungMeasureSpace ℝ unitMeasure}
    (hν : Tendsto (fun k ↦ (⟨fun x ↦ Measure.dirac
      (stepGraphFunction (m (φ k)) (u (φ k)) x),
      isYoungMeasure_dirac (measurable_stepGraphFunction (m (φ k)) (u (φ k)))⟩ :
        YoungMeasureSpace ℝ unitMeasure)) atTop (𝓝 ν₀)) :
    Tendsto (fun k ↦ graphDirichlet (m (φ k)) (A (φ k)) (u (φ k))) atTop
      (𝓝 (graphonDirichlet W ν₀.toFun)) := by
  have hR : 0 ≤ R := (abs_nonneg (u 0 ⟨0, hm 0⟩)).trans (hu_bdd 0 ⟨0, hm 0⟩)
  have hW_n_L1 : ∀ n, ∫ p, |stepGraphonFn (m n) (A n) p.1 p.2| ∂unitProdMeasure ≤ C_W := fun n ↦ by
    rw [integral_abs_stepGraphonFn (hm n) (A n)]
    exact hA_L1 n
  have hlim := dirichlet_tendsto_of_Linf_bdd hcut hW_int
    (fun n ↦ integrable_uncurry_stepGraphonFn (m n) (A n)) hW_n_L1
    (fun n ↦ measurable_stepGraphFunction (m n) (u n))
    (fun n x ↦ abs_stepGraphFunction_le hR (hu_bdd n) x) hφ hν
  have heq : (fun k ↦ graphDirichlet (m (φ k)) (A (φ k)) (u (φ k))) =
      fun k ↦ graphonDirichlet (stepGraphonFn (m (φ k)) (A (φ k)))
        (fun x ↦ Measure.dirac (stepGraphFunction (m (φ k)) (u (φ k)) x)) :=
    funext fun k ↦ (graphonDirichlet_dirac_stepGraphFunction (hm (φ k)) (A (φ k)) (u (φ k))).symm
  rw [heq]
  exact hlim

/-- Nonnegative-weight discrete step-graph-function Dirichlet convergence. -/
theorem dirichlet_tendsto_of_stepGraphFunction_nonneg {m : ℕ → ℕ} (hm : ∀ n, 0 < m n)
    {A : ∀ n, Fin (m n) → Fin (m n) → ℝ} (hA_nn : ∀ n i j, 0 ≤ A n i j) {W : ℝ → ℝ → ℝ}
    (hcut : TendstoCutNorm (fun n ↦ stepGraphonFn (m n) (A n)) W)
    (hW_int : Integrable (Function.uncurry W) unitProdMeasure)
    {u : ∀ n, Fin (m n) → ℝ} {R : ℝ} (hu_bdd : ∀ n i, |u n i| ≤ R)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {ν₀ : YoungMeasureSpace ℝ unitMeasure}
    (hν : Tendsto (fun k ↦ (⟨fun x ↦ Measure.dirac
      (stepGraphFunction (m (φ k)) (u (φ k)) x),
      isYoungMeasure_dirac (measurable_stepGraphFunction (m (φ k)) (u (φ k)))⟩ :
        YoungMeasureSpace ℝ unitMeasure)) atTop (𝓝 ν₀)) :
    Tendsto (fun k ↦ graphDirichlet (m (φ k)) (A (φ k)) (u (φ k))) atTop
      (𝓝 (graphonDirichlet W ν₀.toFun)) := by
  have hW_nn : ∀ n, ∀ᵐ p ∂unitProdMeasure, 0 ≤ stepGraphonFn (m n) (A n) p.1 p.2 := fun n ↦
    .of_forall fun p ↦ stepGraphonFn_nonneg (hA_nn n) p.1 p.2
  have hW_n_int : ∀ n, Integrable (Function.uncurry (stepGraphonFn (m n) (A n)))
      unitProdMeasure := fun n ↦ integrable_uncurry_stepGraphonFn (m n) (A n)
  obtain ⟨_, C_W, hC_W⟩ := l1_bdd_of_tendstoCutNorm_nonneg hW_nn hW_n_int hW_int hcut
  have hA_L1 : ∀ n, (1 / (m n : ℝ) ^ 2) * ∑ i, ∑ j, |A n i j| ≤ C_W := fun n ↦ by
    rw [← integral_abs_stepGraphonFn (hm n) (A n)]
    exact hC_W n
  exact dirichlet_tendsto_of_stepGraphFunction hm hcut hW_int hA_L1 hu_bdd hφ hν

end DirichletConvergence

/-! ### 4. Dirichlet `Γ`-Convergence -/

section DirichletGamma

/-- Extended-real discrete step-graph Dirichlet energy on `BoundedYoungMeasure ℝ unitMeasure R`,
equal to `(graphDirichlet m A u : EReal)` when `ν.toFun` is the Dirac Young measure of
`stepGraphFunction m u` and `⊤` otherwise. -/
noncomputable def stepDirichletEreal {R : ℝ} (m : ℕ) (A : Fin m → Fin m → ℝ)
    (ν : BoundedYoungMeasure ℝ unitMeasure R) : EReal := by
  classical
  exact if h : ∃ u : Fin m → ℝ, ν.toFun = fun x ↦ Measure.dirac (stepGraphFunction m u x) then
    (graphDirichlet m A h.choose : EReal)
  else ⊤

/-- Evaluation of `stepDirichletEreal` at the Dirac Young measure of `stepGraphFunction m u`. -/
theorem stepDirichletEreal_eq_graphDirichlet {R : ℝ} {m : ℕ} (A : Fin m → Fin m → ℝ)
    {ν : BoundedYoungMeasure ℝ unitMeasure R} {u : Fin m → ℝ}
    (hν : ν.toFun = fun x ↦ Measure.dirac (stepGraphFunction m u x)) :
    stepDirichletEreal m A ν = (graphDirichlet m A u : EReal) := by
  have hex : ∃ u' : Fin m → ℝ, ν.toFun = fun x ↦ Measure.dirac (stepGraphFunction m u' x) :=
    ⟨u, hν⟩
  unfold stepDirichletEreal
  split_ifs
  congr 1
  exact congrArg (graphDirichlet m A)
    (stepGraphFunction_dirac_injective m (hex.choose_spec.symm.trans hν))

/-- Outside the step-graph Dirac locus, `stepDirichletEreal` evaluates to `⊤`. -/
theorem stepDirichletEreal_of_not_exists {R : ℝ} {m : ℕ} (A : Fin m → Fin m → ℝ)
    {ν : BoundedYoungMeasure ℝ unitMeasure R}
    (h : ¬ ∃ u : Fin m → ℝ, ν.toFun = fun x ↦ Measure.dirac (stepGraphFunction m u x)) :
    stepDirichletEreal m A ν = ⊤ := by
  unfold stepDirichletEreal
  split_ifs
  rfl

/-- On the step-graph Dirac locus for `0 < m`, `stepDirichletEreal m A ν` agrees with
`(graphonDirichlet (stepGraphonFn m A) ν.toFun : EReal)`. -/
theorem stepDirichletEreal_eq_graphonDirichlet {R : ℝ} {m : ℕ} (hm : 0 < m)
    (A : Fin m → Fin m → ℝ) {ν : BoundedYoungMeasure ℝ unitMeasure R} {u : Fin m → ℝ}
    (hν : ν.toFun = fun x ↦ Measure.dirac (stepGraphFunction m u x)) :
    stepDirichletEreal m A ν = (graphonDirichlet (stepGraphonFn m A) ν.toFun : EReal) := by
  rw [stepDirichletEreal_eq_graphDirichlet A hν, ← graphonDirichlet_dirac_stepGraphFunction hm A u,
    hν]

private lemma graphonDirichlet_le_stepDirichletEreal {R : ℝ} {m : ℕ} (hm : 0 < m)
    (A : Fin m → Fin m → ℝ) (ν : BoundedYoungMeasure ℝ unitMeasure R) :
    (graphonDirichlet (stepGraphonFn m A) ν.toFun : EReal) ≤ stepDirichletEreal m A ν := by
  by_cases hex : ∃ u : Fin m → ℝ, ν.toFun = fun x ↦ Measure.dirac (stepGraphFunction m u x)
  · obtain ⟨u, hu⟩ := hex
    rw [stepDirichletEreal_eq_graphonDirichlet hm A hu]
  · rw [stepDirichletEreal_of_not_exists A hex]
    exact le_top

/-- **Theorem (`\label{thm: dirichlet gamma convergence}`, discrete step-graph Dirichlet):** for
any `R : ℝ`, `m n > 0` with `m n → ∞`, `stepGraphonFn (m n) (A n) →_□ W ∈ L¹(unitProdMeasure)`,
and uniform discrete `L¹` bound `(1 / m n^2) ∑_{i, j} |A n i j| ≤ C_W`, `stepDirichletEreal`
`Γ`-converges to `graphonDirichlet W` on `BoundedYoungMeasure ℝ unitMeasure R`. -/
theorem tendstoGamma_stepDirichlet {m : ℕ → ℕ} (hm : ∀ n, 0 < m n)
    (hm_top : Tendsto m atTop atTop) (A : ∀ n, Fin (m n) → Fin (m n) → ℝ)
    {W : ℝ → ℝ → ℝ} (hcut : TendstoCutNorm (fun n ↦ stepGraphonFn (m n) (A n)) W)
    (hW_int : Integrable (Function.uncurry W) unitProdMeasure)
    {C_W : ℝ} (hA_L1 : ∀ n, (1 / (m n : ℝ) ^ 2) * ∑ i, ∑ j, |A n i j| ≤ C_W)
    (R : ℝ) :
    TauCeti.TendstoGamma
      (fun n (ν : BoundedYoungMeasure ℝ unitMeasure R) ↦ stepDirichletEreal (m n) (A n) ν)
      (fun ν ↦ (graphonDirichlet W ν.toFun : EReal)) := by
  have hW_n_int : ∀ n, Integrable (Function.uncurry (stepGraphonFn (m n) (A n)))
      unitProdMeasure := fun n ↦ integrable_uncurry_stepGraphonFn (m n) (A n)
  have hW_n_L1 : ∀ n, ∫ p, |stepGraphonFn (m n) (A n) p.1 p.2| ∂unitProdMeasure ≤ C_W := fun n ↦ by
    rw [integral_abs_stepGraphonFn (hm n) (A n)]
    exact hA_L1 n
  refine ⟨fun ν₀ ν hν ↦ ?_, fun ν₀ ↦ ?_⟩
  · have hpt := dirichlet_tendsto_of_bounded hcut hW_int hW_n_int hW_n_L1 hν
    have hlim : Tendsto (fun n ↦ (graphonDirichlet (stepGraphonFn (m n) (A n)) (ν n).toFun :
        EReal)) atTop (𝓝 (graphonDirichlet W ν₀.toFun : EReal)) :=
      (continuous_coe_real_ereal.tendsto _).comp hpt
    rw [← hlim.liminf_eq]
    exact liminf_le_liminf
      (.of_forall fun n ↦ graphonDirichlet_le_stepDirichletEreal (hm n) (A n) (ν n))
  · obtain ⟨u, _, hu_bdd, hlim⟩ :=
      exists_stepGraphFunction_tendsto_boundedYoungMeasure ν₀.isBounded.nonneg ν₀ hm hm_top
    let ν_rec : ℕ → BoundedYoungMeasure ℝ unitMeasure R := fun n ↦
      ⟨fun x ↦ Measure.dirac (stepGraphFunction (m n) (u n) x), hu_bdd n⟩
    refine ⟨ν_rec, hlim, ?_⟩
    have hpt := dirichlet_tendsto_of_bounded hcut hW_int hW_n_int hW_n_L1 hlim
    have heq : ∀ n, stepDirichletEreal (m n) (A n) (ν_rec n) =
        (graphonDirichlet (stepGraphonFn (m n) (A n)) (ν_rec n).toFun : EReal) := fun n ↦
      stepDirichletEreal_eq_graphonDirichlet (hm n) (A n) rfl
    simp_rw [heq]
    have hlim_ereal : Tendsto (fun n ↦ (graphonDirichlet (stepGraphonFn (m n) (A n))
        (ν_rec n).toFun : EReal)) atTop (𝓝 (graphonDirichlet W ν₀.toFun : EReal)) :=
      (continuous_coe_real_ereal.tendsto _).comp hpt
    rw [hlim_ereal.limsup_eq]

/-- Filter-indexed version of `tendstoGamma_stepDirichlet` along `atTop`. -/
theorem tendstoGammaFilter_stepDirichlet {m : ℕ → ℕ} (hm : ∀ n, 0 < m n)
    (hm_top : Tendsto m atTop atTop) (A : ∀ n, Fin (m n) → Fin (m n) → ℝ)
    {W : ℝ → ℝ → ℝ} (hcut : TendstoCutNorm (fun n ↦ stepGraphonFn (m n) (A n)) W)
    (hW_int : Integrable (Function.uncurry W) unitProdMeasure)
    {C_W : ℝ} (hA_L1 : ∀ n, (1 / (m n : ℝ) ^ 2) * ∑ i, ∑ j, |A n i j| ≤ C_W)
    (R : ℝ) :
    TauCeti.TendstoGammaFilter atTop
      (fun n (ν : BoundedYoungMeasure ℝ unitMeasure R) ↦ stepDirichletEreal (m n) (A n) ν)
      (fun ν ↦ (graphonDirichlet W ν.toFun : EReal)) :=
  PaperLib.Analysis.CalculusOfVariations.TendstoGamma.tendstoGammaFilter
    (tendstoGamma_stepDirichlet hm hm_top A hcut hW_int hA_L1 R)

/-- Nonnegative-weight variant of `tendstoGamma_stepDirichlet`, deriving the uniform `L¹` bound
automatically from `0 ≤ A n i j` and cut-norm convergence. -/
theorem tendstoGamma_stepDirichlet_nonneg {m : ℕ → ℕ} (hm : ∀ n, 0 < m n)
    (hm_top : Tendsto m atTop atTop) {A : ∀ n, Fin (m n) → Fin (m n) → ℝ}
    (hA_nn : ∀ n i j, 0 ≤ A n i j) {W : ℝ → ℝ → ℝ}
    (hcut : TendstoCutNorm (fun n ↦ stepGraphonFn (m n) (A n)) W)
    (hW_int : Integrable (Function.uncurry W) unitProdMeasure) (R : ℝ) :
    TauCeti.TendstoGamma
      (fun n (ν : BoundedYoungMeasure ℝ unitMeasure R) ↦ stepDirichletEreal (m n) (A n) ν)
      (fun ν ↦ (graphonDirichlet W ν.toFun : EReal)) := by
  have hW_nn : ∀ n, ∀ᵐ p ∂unitProdMeasure, 0 ≤ stepGraphonFn (m n) (A n) p.1 p.2 := fun n ↦
    .of_forall fun p ↦ stepGraphonFn_nonneg (hA_nn n) p.1 p.2
  have hW_n_int : ∀ n, Integrable (Function.uncurry (stepGraphonFn (m n) (A n)))
      unitProdMeasure := fun n ↦ integrable_uncurry_stepGraphonFn (m n) (A n)
  obtain ⟨_, C_W, hC_W⟩ := l1_bdd_of_tendstoCutNorm_nonneg hW_nn hW_n_int hW_int hcut
  have hA_L1 : ∀ n, (1 / (m n : ℝ) ^ 2) * ∑ i, ∑ j, |A n i j| ≤ C_W := fun n ↦ by
    rw [← integral_abs_stepGraphonFn (hm n) (A n)]
    exact hC_W n
  exact tendstoGamma_stepDirichlet hm hm_top A hcut hW_int hA_L1 R

/-- Filter-indexed nonnegative-weight variant of `tendstoGamma_stepDirichlet` along `atTop`. -/
theorem tendstoGammaFilter_stepDirichlet_nonneg {m : ℕ → ℕ} (hm : ∀ n, 0 < m n)
    (hm_top : Tendsto m atTop atTop) {A : ∀ n, Fin (m n) → Fin (m n) → ℝ}
    (hA_nn : ∀ n i j, 0 ≤ A n i j) {W : ℝ → ℝ → ℝ}
    (hcut : TendstoCutNorm (fun n ↦ stepGraphonFn (m n) (A n)) W)
    (hW_int : Integrable (Function.uncurry W) unitProdMeasure) (R : ℝ) :
    TauCeti.TendstoGammaFilter atTop
      (fun n (ν : BoundedYoungMeasure ℝ unitMeasure R) ↦ stepDirichletEreal (m n) (A n) ν)
      (fun ν ↦ (graphonDirichlet W ν.toFun : EReal)) :=
  PaperLib.Analysis.CalculusOfVariations.TendstoGamma.tendstoGammaFilter
    (tendstoGamma_stepDirichlet_nonneg hm hm_top hA_nn hcut hW_int R)

/-- Continuum Dirichlet `Γ`-convergence on `BoundedYoungMeasure ℝ unitMeasure R`: under
`W_n →_□ W`, `W ∈ L¹`, `W_n n ∈ L¹`, and `sup_n ‖W_n n‖₁ ≤ C_W`, `graphonDirichlet (W_n n)`
`Γ`-converges sequentially to `graphonDirichlet W`. -/
theorem tendstoGamma_graphonDirichlet_bounded {W_n : ℕ → ℝ → ℝ → ℝ} {W : ℝ → ℝ → ℝ}
    (hcut : TendstoCutNorm W_n W) (hW_int : Integrable (Function.uncurry W) unitProdMeasure)
    (hW_n_int : ∀ n, Integrable (Function.uncurry (W_n n)) unitProdMeasure)
    {C_W : ℝ} (hW_n_L1 : ∀ n, ∫ p, |W_n n p.1 p.2| ∂unitProdMeasure ≤ C_W) (R : ℝ) :
    TauCeti.TendstoGamma
      (fun n (ν : BoundedYoungMeasure ℝ unitMeasure R) ↦
        (graphonDirichlet (W_n n) ν.toFun : EReal))
      (fun ν ↦ (graphonDirichlet W ν.toFun : EReal)) where
  le_liminf ν₀ ν hν := by
    have hlim : Tendsto (fun n ↦ (graphonDirichlet (W_n n) (ν n).toFun : EReal)) atTop
        (𝓝 (graphonDirichlet W ν₀.toFun : EReal)) :=
      (continuous_coe_real_ereal.tendsto _).comp
        (dirichlet_tendsto_of_bounded hcut hW_int hW_n_int hW_n_L1 hν)
    rw [hlim.liminf_eq]
  exists_tendsto_limsup_le ν₀ := by
    refine ⟨fun _ ↦ ν₀, tendsto_const_nhds, ?_⟩
    have hlim : Tendsto (fun n ↦ (graphonDirichlet (W_n n) ν₀.toFun : EReal)) atTop
        (𝓝 (graphonDirichlet W ν₀.toFun : EReal)) :=
      (continuous_coe_real_ereal.tendsto _).comp
        (dirichlet_tendsto_of_bounded hcut hW_int hW_n_int hW_n_L1 tendsto_const_nhds)
    rw [hlim.limsup_eq]

end DirichletGamma

/-! ### 5. Double-Well Convergence -/

section DoubleWellConvergence

/-- **Proposition (`\label{prop: double-well convergence}`, general narrow convergence):** for any
bounded continuous potential `Φ : ℝ →ᵇ ℝ`, narrow convergence `ν n → ν₀` implies
`graphonDoubleWell Φ (ν n) → graphonDoubleWell Φ ν₀` (with no `L^∞` bound needed). -/
theorem doubleWell_tendsto_of_tendstoNarrowly (Φ : ℝ →ᵇ ℝ)
    {ν : ℕ → ℝ → Measure ℝ} {ν₀ : ℝ → Measure ℝ}
    (hν : TendstoNarrowly unitMeasure ν ν₀) :
    Tendsto (fun n ↦ graphonDoubleWell Φ (ν n)) atTop (𝓝 (graphonDoubleWell Φ ν₀)) := by
  have h1 := hν Φ (fun _ ↦ 1) (integrable_const 1)
  simpa only [mul_one, graphonDoubleWell_def] using h1

/-- Topological continuity of `ν ↦ graphonDoubleWell Φ ν.toFun` on
`YoungMeasureSpace ℝ unitMeasure` for any bounded continuous `Φ : ℝ →ᵇ ℝ`. -/
theorem continuous_graphonDoubleWell_youngMeasureSpace (Φ : ℝ →ᵇ ℝ) :
    Continuous (fun ν : YoungMeasureSpace ℝ unitMeasure ↦ graphonDoubleWell Φ ν.toFun) := by
  have heq : (fun ν : YoungMeasureSpace ℝ unitMeasure ↦ graphonDoubleWell Φ ν.toFun) =
      fun ν ↦ youngMeasurePairingMap unitMeasure ν (Φ, ⟨fun _ ↦ 1, integrable_const 1⟩) :=
    funext fun ν ↦ by
      rw [graphonDoubleWell_def]
      exact (integral_congr_ae (.of_forall fun _ ↦ mul_one _)).symm
  rw [heq]
  exact (continuous_apply (Φ, ⟨fun _ ↦ 1, integrable_const 1⟩)).comp
    (continuous_induced_dom (f := youngMeasurePairingMap unitMeasure))

/-- Discrete step-graph-function version of `\label{prop: double-well convergence}` for bounded
continuous `Φ : ℝ →ᵇ ℝ`: `(1 / m n) * ∑ i, Φ (u n i) → graphonDoubleWell Φ ν₀.toFun`. -/
theorem doubleWell_tendsto_of_stepGraphFunction (Φ : ℝ →ᵇ ℝ) {m : ℕ → ℕ} (hm : ∀ n, 0 < m n)
    (u : ∀ n, Fin (m n) → ℝ) {ν₀ : YoungMeasureSpace ℝ unitMeasure}
    (hν : TendstoNarrowly unitMeasure
      (fun n x ↦ Measure.dirac (stepGraphFunction (m n) (u n) x)) ν₀.toFun) :
    Tendsto (fun n ↦ (1 / (m n : ℝ)) * ∑ i : Fin (m n), Φ (u n i))
      atTop (𝓝 (graphonDoubleWell Φ ν₀.toFun)) := by
  have hlim := doubleWell_tendsto_of_tendstoNarrowly Φ hν
  have heq : (fun n ↦ (1 / (m n : ℝ)) * ∑ i : Fin (m n), Φ (u n i)) =
      fun n ↦ graphonDoubleWell Φ (fun x ↦ Measure.dirac (stepGraphFunction (m n) (u n) x)) :=
    funext fun n ↦ (graphonDoubleWell_dirac_stepGraphFunction (hm n) Φ (u n)).symm
  rw [heq]
  exact hlim

/-- Sequential convergence of `graphonDoubleWell Φ` on `BoundedYoungMeasure ℝ unitMeasure R` for
any continuous (possibly unbounded) potential `Φ : ℝ → ℝ`, including `doubleWell`. -/
theorem doubleWell_tendsto_of_boundedYoungMeasure {Φ : ℝ → ℝ} (hΦ : Continuous Φ) {R : ℝ}
    {ν : ℕ → BoundedYoungMeasure ℝ unitMeasure R} {ν₀ : BoundedYoungMeasure ℝ unitMeasure R}
    (hν : Tendsto ν atTop (𝓝 ν₀)) :
    Tendsto (fun n ↦ graphonDoubleWell Φ (ν n).toFun) atTop
      (𝓝 (graphonDoubleWell Φ ν₀.toFun)) := by
  have h1 := BoundedYoungMeasure.tendsto_pairing_continuous hν hΦ (fun _ ↦ 1) (integrable_const 1)
  simpa only [mul_one, graphonDoubleWell_def] using h1

/-- Topological continuity of `ν ↦ graphonDoubleWell Φ ν.toFun` on
`BoundedYoungMeasure ℝ unitMeasure R` in the narrow topology, for every continuous `Φ : ℝ → ℝ`
(including `doubleWell`). -/
theorem continuous_graphonDoubleWell_boundedYoungMeasure {Φ : ℝ → ℝ} (hΦ : Continuous Φ)
    (R : ℝ) :
    Continuous (fun ν : BoundedYoungMeasure ℝ unitMeasure R ↦ graphonDoubleWell Φ ν.toFun) := by
  by_cases hR : 0 ≤ R
  · have heq : (fun ν : BoundedYoungMeasure ℝ unitMeasure R ↦ graphonDoubleWell Φ ν.toFun) =
        fun ν ↦ graphonDoubleWell (clampToBCF hR hΦ) ν.toYoungMeasureSpace.toFun :=
      funext fun ν ↦ by
      rw [graphonDoubleWell_def, graphonDoubleWell_def]
      refine integral_congr_ae (ν.isBounded.ae_mem_Icc.mono fun x hx ↦ ?_)
      dsimp only
      rw [youngPairing_apply, youngPairing_apply]
      exact integral_congr_ae (hx.mono fun t ht ↦ (clampToBCF_eq_of_mem_Icc hR hΦ ht).symm)
    rw [heq]
    exact (continuous_graphonDoubleWell_youngMeasureSpace (clampToBCF hR hΦ)).comp
      BoundedYoungMeasure.continuous_toYoungMeasureSpace
  · rw [continuous_iff_continuousAt]
    intro ν
    exact absurd ν.isBounded.nonneg hR

end DoubleWellConvergence

/-! ### 6. Ginzburg--Landau `Γ`-Convergence -/

section GLGamma

/-- Extended-real discrete step-graph Ginzburg--Landau functional on
`BoundedYoungMeasure ℝ unitMeasure R`, equal to `(graphGL m A ε u : EReal)` when `ν.toFun` is the
Dirac Young measure of `stepGraphFunction m u` and `⊤` otherwise. -/
noncomputable def stepGLEreal {R : ℝ} (m : ℕ) (A : Fin m → Fin m → ℝ) (ε : ℝ)
    (ν : BoundedYoungMeasure ℝ unitMeasure R) : EReal := by
  classical
  exact if h : ∃ u : Fin m → ℝ, ν.toFun = fun x ↦ Measure.dirac (stepGraphFunction m u x) then
    (graphGL m A ε h.choose : EReal)
  else ⊤

/-- Evaluation of `stepGLEreal` at the Dirac Young measure of `stepGraphFunction m u`. -/
theorem stepGLEreal_eq_graphGL {R : ℝ} {m : ℕ} (A : Fin m → Fin m → ℝ) (ε : ℝ)
    {ν : BoundedYoungMeasure ℝ unitMeasure R} {u : Fin m → ℝ}
    (hν : ν.toFun = fun x ↦ Measure.dirac (stepGraphFunction m u x)) :
    stepGLEreal m A ε ν = (graphGL m A ε u : EReal) := by
  have hex : ∃ u' : Fin m → ℝ, ν.toFun = fun x ↦ Measure.dirac (stepGraphFunction m u' x) :=
    ⟨u, hν⟩
  unfold stepGLEreal
  split_ifs
  congr 1
  exact congrArg (graphGL m A ε)
    (stepGraphFunction_dirac_injective m (hex.choose_spec.symm.trans hν))

/-- Outside the step-graph Dirac locus, `stepGLEreal` evaluates to `⊤`. -/
theorem stepGLEreal_of_not_exists {R : ℝ} {m : ℕ} (A : Fin m → Fin m → ℝ) (ε : ℝ)
    {ν : BoundedYoungMeasure ℝ unitMeasure R}
    (h : ¬ ∃ u : Fin m → ℝ, ν.toFun = fun x ↦ Measure.dirac (stepGraphFunction m u x)) :
    stepGLEreal m A ε ν = ⊤ := by
  unfold stepGLEreal
  split_ifs
  rfl

/-- On the step-graph Dirac locus for `0 < m`, `stepGLEreal m A ε ν` agrees with
`(graphonGL (stepGraphonFn m A) ε ν.toFun : EReal)`. -/
theorem stepGLEreal_eq_graphonGL {R : ℝ} {m : ℕ} (hm : 0 < m)
    (A : Fin m → Fin m → ℝ) (ε : ℝ) {ν : BoundedYoungMeasure ℝ unitMeasure R} {u : Fin m → ℝ}
    (hν : ν.toFun = fun x ↦ Measure.dirac (stepGraphFunction m u x)) :
    stepGLEreal m A ε ν = (graphonGL (stepGraphonFn m A) ε ν.toFun : EReal) := by
  rw [stepGLEreal_eq_graphGL A ε hν, ← graphonGL_dirac_stepGraphFunction hm A ε u, hν]

/-- Everywhere on `BoundedYoungMeasure ℝ unitMeasure R` (for `0 < m`), `stepGLEreal` decomposes
as `stepDirichletEreal` plus the continuous double-well energy `(1 / ε) * graphonDoubleWell`. -/
theorem stepGLEreal_eq_add {R : ℝ} {m : ℕ} (hm : 0 < m) (A : Fin m → Fin m → ℝ) (ε : ℝ)
    (ν : BoundedYoungMeasure ℝ unitMeasure R) :
    stepGLEreal m A ε ν =
      stepDirichletEreal m A ν +
        (((1 / ε) * graphonDoubleWell doubleWell ν.toFun : ℝ) : EReal) := by
  by_cases hex : ∃ u : Fin m → ℝ, ν.toFun = fun x ↦ Measure.dirac (stepGraphFunction m u x)
  · obtain ⟨u, hu⟩ := hex
    rw [stepGLEreal_eq_graphGL A ε hu, stepDirichletEreal_eq_graphDirichlet A hu, hu,
      graphGL_def, graphonDoubleWell_dirac_stepGraphFunction hm doubleWell u, ← EReal.coe_add]
    congr 1
    ring
  · rw [stepGLEreal_of_not_exists A ε hex, stepDirichletEreal_of_not_exists A hex,
      EReal.top_add_coe]

/-- Filter-indexed **Corollary:** `stepGLEreal (m n) (A n) ε`
`Γ`-converges along `atTop` to `graphonGLBoundedEreal W ε` on `BoundedYoungMeasure ℝ unitMeasure R`
for any `R : ℝ` and `ε : ℝ`. -/
theorem tendstoGammaFilter_stepGL {m : ℕ → ℕ} (hm : ∀ n, 0 < m n)
    (hm_top : Tendsto m atTop atTop) (A : ∀ n, Fin (m n) → Fin (m n) → ℝ)
    {W : ℝ → ℝ → ℝ} (hcut : TendstoCutNorm (fun n ↦ stepGraphonFn (m n) (A n)) W)
    (hW_int : Integrable (Function.uncurry W) unitProdMeasure)
    {C_W : ℝ} (hA_L1 : ∀ n, (1 / (m n : ℝ) ^ 2) * ∑ i, ∑ j, |A n i j| ≤ C_W)
    (ε R : ℝ) :
    TauCeti.TendstoGammaFilter atTop
      (fun n (ν : BoundedYoungMeasure ℝ unitMeasure R) ↦ stepGLEreal (m n) (A n) ε ν)
      (graphonGLBoundedEreal (R := R) W ε) := by
  have hg : Continuous (fun ν : BoundedYoungMeasure ℝ unitMeasure R ↦
      (1 / ε) * graphonDoubleWell doubleWell ν.toFun) :=
    continuous_const.mul (continuous_graphonDoubleWell_boundedYoungMeasure continuous_doubleWell R)
  convert (tendstoGammaFilter_stepDirichlet hm hm_top A hcut hW_int hA_L1 R).add_continuous hg
    using 1
  · ext n ν
    exact stepGLEreal_eq_add (hm n) (A n) ε ν
  · ext ν
    rw [graphonGLBoundedEreal_eq_add W ε ν, doubleWellBoundedEreal_def, add_comm]

/-- Sequential **Corollary** for `stepGLEreal`. -/
theorem tendstoGamma_stepGL {m : ℕ → ℕ} (hm : ∀ n, 0 < m n)
    (hm_top : Tendsto m atTop atTop) (A : ∀ n, Fin (m n) → Fin (m n) → ℝ)
    {W : ℝ → ℝ → ℝ} (hcut : TendstoCutNorm (fun n ↦ stepGraphonFn (m n) (A n)) W)
    (hW_int : Integrable (Function.uncurry W) unitProdMeasure)
    {C_W : ℝ} (hA_L1 : ∀ n, (1 / (m n : ℝ) ^ 2) * ∑ i, ∑ j, |A n i j| ≤ C_W)
    (ε R : ℝ) :
    TauCeti.TendstoGamma
      (fun n (ν : BoundedYoungMeasure ℝ unitMeasure R) ↦ stepGLEreal (m n) (A n) ε ν)
      (graphonGLBoundedEreal (R := R) W ε) :=
  (tendstoGammaFilter_stepGL hm hm_top A hcut hW_int hA_L1 ε R).tendstoGamma

/-- Filter-indexed nonnegative-weight variant of `tendstoGammaFilter_stepGL`. -/
theorem tendstoGammaFilter_stepGL_nonneg {m : ℕ → ℕ} (hm : ∀ n, 0 < m n)
    (hm_top : Tendsto m atTop atTop) {A : ∀ n, Fin (m n) → Fin (m n) → ℝ}
    (hA_nn : ∀ n i j, 0 ≤ A n i j) {W : ℝ → ℝ → ℝ}
    (hcut : TendstoCutNorm (fun n ↦ stepGraphonFn (m n) (A n)) W)
    (hW_int : Integrable (Function.uncurry W) unitProdMeasure) (ε R : ℝ) :
    TauCeti.TendstoGammaFilter atTop
      (fun n (ν : BoundedYoungMeasure ℝ unitMeasure R) ↦ stepGLEreal (m n) (A n) ε ν)
      (graphonGLBoundedEreal (R := R) W ε) := by
  have hg : Continuous (fun ν : BoundedYoungMeasure ℝ unitMeasure R ↦
      (1 / ε) * graphonDoubleWell doubleWell ν.toFun) :=
    continuous_const.mul (continuous_graphonDoubleWell_boundedYoungMeasure continuous_doubleWell R)
  convert (tendstoGammaFilter_stepDirichlet_nonneg hm hm_top hA_nn hcut hW_int R).add_continuous hg
    using 1
  · ext n ν
    exact stepGLEreal_eq_add (hm n) (A n) ε ν
  · ext ν
    rw [graphonGLBoundedEreal_eq_add W ε ν, doubleWellBoundedEreal_def, add_comm]

/-- Sequential nonnegative-weight variant of `tendstoGamma_stepGL`. -/
theorem tendstoGamma_stepGL_nonneg {m : ℕ → ℕ} (hm : ∀ n, 0 < m n)
    (hm_top : Tendsto m atTop atTop) {A : ∀ n, Fin (m n) → Fin (m n) → ℝ}
    (hA_nn : ∀ n i j, 0 ≤ A n i j) {W : ℝ → ℝ → ℝ}
    (hcut : TendstoCutNorm (fun n ↦ stepGraphonFn (m n) (A n)) W)
    (hW_int : Integrable (Function.uncurry W) unitProdMeasure) (ε R : ℝ) :
    TauCeti.TendstoGamma
      (fun n (ν : BoundedYoungMeasure ℝ unitMeasure R) ↦ stepGLEreal (m n) (A n) ε ν)
      (graphonGLBoundedEreal (R := R) W ε) :=
  (tendstoGammaFilter_stepGL_nonneg hm hm_top hA_nn hcut hW_int ε R).tendstoGamma

/-- Continuum `Γ`-convergence of `graphonGLBoundedEreal (W_n n) ε` to
`graphonGLBoundedEreal W ε` on `BoundedYoungMeasure ℝ unitMeasure R` as `W_n →_□ W`. -/
theorem tendstoGamma_graphonGL_bounded_stepW {W_n : ℕ → ℝ → ℝ → ℝ} {W : ℝ → ℝ → ℝ}
    (hcut : TendstoCutNorm W_n W) (hW_int : Integrable (Function.uncurry W) unitProdMeasure)
    (hW_n_int : ∀ n, Integrable (Function.uncurry (W_n n)) unitProdMeasure)
    {C_W : ℝ} (hW_n_L1 : ∀ n, ∫ p, |W_n n p.1 p.2| ∂unitProdMeasure ≤ C_W) (ε R : ℝ) :
    TauCeti.TendstoGamma
      (fun n (ν : BoundedYoungMeasure ℝ unitMeasure R) ↦ graphonGLBoundedEreal (R := R) (W_n n) ε ν)
      (graphonGLBoundedEreal (R := R) W ε) := by
  have hg : Continuous (fun ν : BoundedYoungMeasure ℝ unitMeasure R ↦
      (1 / ε) * graphonDoubleWell doubleWell ν.toFun) :=
    continuous_const.mul (continuous_graphonDoubleWell_boundedYoungMeasure continuous_doubleWell R)
  have hD := PaperLib.Analysis.CalculusOfVariations.TendstoGamma.tendstoGammaFilter
    (tendstoGamma_graphonDirichlet_bounded hcut hW_int hW_n_int hW_n_L1 R)
  convert (hD.add_continuous hg).tendstoGamma using 1
  · ext n ν
    rw [graphonGLBoundedEreal_eq_add (W_n n) ε ν, doubleWellBoundedEreal_def, add_comm]
  · ext ν
    rw [graphonGLBoundedEreal_eq_add W ε ν, doubleWellBoundedEreal_def, add_comm]

end GLGamma

/-! ### 7. Fundamental Variational and Minimizer Convergence Corollaries -/

section MinimizerConvergence

private lemma continuous_graphGL (n : ℕ) (A : Fin n → Fin n → ℝ) (ε : ℝ) :
    Continuous (graphGL n A ε) := by
  have heq : graphGL n A ε = fun u : Fin n → ℝ ↦
      (1 / (n : ℝ) ^ 2) * ∑ i : Fin n, ∑ j : Fin n, A i j * (u i - u j) ^ 2 +
        (1 / (ε * (n : ℝ))) * ∑ i : Fin n, (u i ^ 2 - 1) ^ 2 :=
    funext fun u ↦ by rw [graphGL_def, graphDirichlet_def]; rfl
  rw [heq]
  fun_prop

/-- Existence of a global minimizer of `graphGL n A ε` for nonnegative weights `A` and `0 < ε`. -/
theorem exists_isMinOn_graphGL {n : ℕ} {A : Fin n → Fin n → ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ u : Fin n → ℝ, IsMinOn (graphGL n A ε) Set.univ u := by
  let K : Set (Fin n → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (-1 : ℝ) 1
  have hK_compact : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hK_ne : K.Nonempty := ⟨fun _ ↦ 0, fun _ _ ↦ ⟨by norm_num, by norm_num⟩⟩
  obtain ⟨u, _, hu_min⟩ := hK_compact.exists_isMinOn hK_ne (continuous_graphGL n A ε).continuousOn
  refine ⟨u, fun v _ ↦ ?_⟩
  let v' : Fin n → ℝ := fun i ↦ max (-1 : ℝ) (min 1 (v i))
  have hv'_mem : v' ∈ K := fun i _ ↦ ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  exact (hu_min hv'_mem).trans (graphGL_truncation_le hA hε le_rfl v)

/-- Any global minimizer `u` of `graphGL m A ε` (with `0 < m`, `A ≥ 0`, `0 < ε`) lifts to a global
minimizer of `stepGLEreal m A ε` on `BoundedYoungMeasure ℝ unitMeasure R` for every `1 ≤ R`. -/
theorem isMinOn_stepGLEreal_of_isMinOn_graphGL {R : ℝ} (hR : 1 ≤ R) {m : ℕ} (hm : 0 < m)
    {A : Fin m → Fin m → ℝ} (hA : ∀ i j, 0 ≤ A i j) {ε : ℝ} (hε : 0 < ε) {u : Fin m → ℝ}
    (hmin : IsMinOn (graphGL m A ε) Set.univ u) :
    ∃ hb : IsBoundedYoungMeasure unitMeasure
        (fun x ↦ Measure.dirac (stepGraphFunction m u x)) R,
      IsMinOn (stepGLEreal m A ε) Set.univ
        (⟨fun x ↦ Measure.dirac (stepGraphFunction m u x), hb⟩ :
          BoundedYoungMeasure ℝ unitMeasure R) := by
  have hu_bdd : ∀ i, |u i| ≤ R := fun i ↦
    (abs_le_one_of_isMinOn_graphGL hm hA hε hmin i).trans hR
  have hb : IsBoundedYoungMeasure unitMeasure
      (fun x ↦ Measure.dirac (stepGraphFunction m u x)) R :=
    isBoundedYoungMeasure_dirac_stepGraphFunction (zero_le_one.trans hR) hu_bdd
  refine ⟨hb, fun η _ ↦ ?_⟩
  change stepGLEreal m A ε ⟨fun x ↦ Measure.dirac (stepGraphFunction m u x), hb⟩ ≤
    stepGLEreal m A ε η
  rw [stepGLEreal_eq_graphGL A ε rfl]
  by_cases hex : ∃ v : Fin m → ℝ, η.toFun = fun x ↦ Measure.dirac (stepGraphFunction m v x)
  · obtain ⟨v, hv⟩ := hex
    rw [stepGLEreal_eq_graphGL A ε hv]
    exact EReal.coe_le_coe_iff.mpr (hmin (Set.mem_univ v))
  · rw [stepGLEreal_of_not_exists A ε hex]
    exact le_top

private lemma iInf_stepGLEreal_eq_graphGL {R : ℝ} (hR : 1 ≤ R) {m : ℕ} (hm : 0 < m)
    {A : Fin m → Fin m → ℝ} (hA : ∀ i j, 0 ≤ A i j) {ε : ℝ} (hε : 0 < ε) {u : Fin m → ℝ}
    (hmin : IsMinOn (graphGL m A ε) Set.univ u) :
    (⨅ η : BoundedYoungMeasure ℝ unitMeasure R, stepGLEreal m A ε η) =
      (graphGL m A ε u : EReal) := by
  obtain ⟨hb, hmin_E⟩ := isMinOn_stepGLEreal_of_isMinOn_graphGL hR hm hA hε hmin
  let ν : BoundedYoungMeasure ℝ unitMeasure R :=
    ⟨fun x ↦ Measure.dirac (stepGraphFunction m u x), hb⟩
  refine le_antisymm ?_ (le_iInf fun η ↦ ?_)
  · exact (iInf_le (stepGLEreal (R := R) m A ε) ν).trans_eq (stepGLEreal_eq_graphGL A ε rfl)
  · exact (stepGLEreal_eq_graphGL A ε rfl).symm.trans_le (hmin_E (Set.mem_univ η))

private lemma tendsto_of_subseq_tendsto_top {X : Type*} [TopologicalSpace X]
    {a : ℕ → X} {L : X}
    (hsub : ∀ ψ : ℕ → ℕ, StrictMono ψ →
      ∃ θ : ℕ → ℕ, StrictMono θ ∧ Tendsto (fun k ↦ a (ψ (θ k))) atTop (𝓝 L)) :
    Tendsto a atTop (𝓝 L) := by
  by_contra hnot
  rw [Filter.tendsto_def] at hnot
  push Not at hnot
  obtain ⟨V, hV, hnot_ev⟩ := hnot
  have hfreq : ∀ N : ℕ, ∃ n ≥ N, a n ∉ V := by
    intro N
    by_contra! hall
    exact hnot_ev (eventually_atTop.mpr ⟨N, hall⟩)
  choose g hg using hfreq
  let ψ : ℕ → ℕ := Nat.rec (g 0) fun _ prev ↦ g (prev + 1)
  have hψ_strict : StrictMono ψ := strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self (ψ k)) (hg (ψ k + 1)).1
  have hψ_not : ∀ k, a (ψ k) ∉ V := fun k ↦ by
    cases k with
    | zero => exact (hg 0).2
    | succ k => exact (hg (ψ k + 1)).2
  obtain ⟨θ, _, hθ_lim⟩ := hsub ψ hψ_strict
  obtain ⟨K, hK⟩ := eventually_atTop.1 (hθ_lim.eventually hV)
  exact hψ_not (θ K) (hK K le_rfl)

/-- **Minimizer cluster-point convergence (subsequence extraction):** if `u n` minimizes
`graphGL (m n) (A n) ε` for all `n` (`0 < m n`, `m n → ∞`, `0 ≤ A n i j`, `0 < ε`,
`stepGraphonFn (m n) (A n) →_□ W ∈ L¹`), then `|u n i| ≤ 1` and `{δ_{stepGraphFunction (m n)
(u n)}}` admits a subsequence converging in `BoundedYoungMeasure ℝ unitMeasure 1` and
`YoungMeasureSpace ℝ unitMeasure` to a limit `ν₀` whose radius-`R` lift minimizes `graphonGL W ε`
on `BoundedYoungMeasure ℝ unitMeasure R` for every `1 ≤ R`, with energy convergence
`graphGL (m (φ k)) (A (φ k)) ε (u (φ k)) → graphonGL W ε ν₀.toFun`. -/
theorem limit3_minimizer_subseq {m : ℕ → ℕ} (hm : ∀ n, 0 < m n)
    (hm_top : Tendsto m atTop atTop) {A : ∀ n, Fin (m n) → Fin (m n) → ℝ}
    (hA_nn : ∀ n i j, 0 ≤ A n i j) {W : ℝ → ℝ → ℝ}
    (hcut : TendstoCutNorm (fun n ↦ stepGraphonFn (m n) (A n)) W)
    (hW_int : Integrable (Function.uncurry W) unitProdMeasure) {ε : ℝ} (hε : 0 < ε)
    {u : ∀ n, Fin (m n) → ℝ} (hmin : ∀ n, IsMinOn (graphGL (m n) (A n) ε) Set.univ (u n)) :
    (∀ n i, |u n i| ≤ 1) ∧
      ∃ (φ : ℕ → ℕ) (ν₀ : BoundedYoungMeasure ℝ unitMeasure 1),
        StrictMono φ ∧
        TendstoNarrowly unitMeasure
          (fun k x ↦ Measure.dirac (stepGraphFunction (m (φ k)) (u (φ k)) x)) ν₀.toFun ∧
        (∃ hb : ∀ n, IsBoundedYoungMeasure unitMeasure
            (fun x ↦ Measure.dirac (stepGraphFunction (m n) (u n) x)) 1,
          Tendsto (fun k ↦ (⟨fun x ↦ Measure.dirac (stepGraphFunction (m (φ k)) (u (φ k)) x),
            hb (φ k)⟩ : BoundedYoungMeasure ℝ unitMeasure 1)) atTop (𝓝 ν₀)) ∧
        Tendsto (fun k ↦ (⟨fun x ↦ Measure.dirac (stepGraphFunction (m (φ k)) (u (φ k)) x),
          isYoungMeasure_dirac (measurable_stepGraphFunction (m (φ k)) (u (φ k)))⟩ :
            YoungMeasureSpace ℝ unitMeasure))
          atTop (𝓝 ν₀.toYoungMeasureSpace) ∧
        (∀ {R : ℝ} (hR : 1 ≤ R),
          IsMinOn (fun η : BoundedYoungMeasure ℝ unitMeasure R ↦ graphonGL W ε η.toFun)
            Set.univ ⟨ν₀.toFun, ν₀.isBounded.mono hR⟩) ∧
        Tendsto (fun k ↦ graphGL (m (φ k)) (A (φ k)) ε (u (φ k))) atTop
          (𝓝 (graphonGL W ε ν₀.toFun)) := by
  have hu_bdd : ∀ n i, |u n i| ≤ 1 := fun n i ↦
    abs_le_one_of_isMinOn_graphGL (hm n) (hA_nn n) hε (hmin n) i
  obtain ⟨φ, ν₀, hφ, hnarrow, ⟨hb1, hlim1⟩, hlim_ym⟩ :=
    limit3_precompact_stepGraphFunction hm u hu_bdd
  have hmin_R : ∀ {R : ℝ} (hR : 1 ≤ R),
      IsMinOn (fun η : BoundedYoungMeasure ℝ unitMeasure R ↦ graphonGL W ε η.toFun)
        Set.univ ⟨ν₀.toFun, ν₀.isBounded.mono hR⟩ ∧
      Tendsto (fun k ↦ graphGL (m (φ k)) (A (φ k)) ε (u (φ k))) atTop
        (𝓝 (graphonGL W ε ν₀.toFun)) := by
    intro R hR
    let ν_R : ℕ → BoundedYoungMeasure ℝ unitMeasure R := fun k ↦
      ⟨fun x ↦ Measure.dirac (stepGraphFunction (m (φ k)) (u (φ k)) x),
        isBoundedYoungMeasure_dirac_stepGraphFunction (zero_le_one.trans hR)
          fun i ↦ (hu_bdd (φ k) i).trans hR⟩
    let ν₀_R : BoundedYoungMeasure ℝ unitMeasure R := ⟨ν₀.toFun, ν₀.isBounded.mono hR⟩
    have hlim_R : Tendsto ν_R atTop (𝓝 ν₀_R) :=
      BoundedYoungMeasure.tendsto_iff_tendstoNarrowly.mpr hnarrow
    have hgamma := tendstoGammaFilter_stepGL_nonneg (fun k ↦ hm (φ k))
      (hm_top.comp hφ.tendsto_atTop) (fun k ↦ hA_nn (φ k))
      ((tendstoCutNorm_iff.mp hcut).comp hφ.tendsto_atTop) hW_int ε R
    have hmin_E : ∀ k, stepGLEreal (m (φ k)) (A (φ k)) ε (ν_R k) ≤
        ⨅ η : BoundedYoungMeasure ℝ unitMeasure R,
          stepGLEreal (m (φ k)) (A (φ k)) ε η := fun k ↦ by
      obtain ⟨hb', hmin'⟩ := isMinOn_stepGLEreal_of_isMinOn_graphGL hR (hm (φ k))
        (hA_nn (φ k)) hε (hmin (φ k))
      exact le_iInf fun η ↦ hmin' (Set.mem_univ η)
    have hopt := hgamma.isMinOn_univ_of_tendsto hlim_R (.of_forall hmin_E)
    have heval := hgamma.tendsto_apply_of_tendsto hlim_R (.of_forall hmin_E)
    have heq_k : ∀ k, stepGLEreal (m (φ k)) (A (φ k)) ε (ν_R k) =
        (graphGL (m (φ k)) (A (φ k)) ε (u (φ k)) : EReal) := fun k ↦
      stepGLEreal_eq_graphGL (A (φ k)) ε rfl
    simp_rw [heq_k, graphonGLBoundedEreal_def] at heval
    refine ⟨fun η _ ↦ ?_, EReal.tendsto_coe.mp heval⟩
    exact EReal.coe_le_coe_iff.mp (hopt (Set.mem_univ η))
  exact ⟨hu_bdd, φ, ν₀, hφ, hnarrow, ⟨hb1, hlim1⟩, hlim_ym,
    fun hR ↦ (hmin_R hR).1, (hmin_R le_rfl).2⟩

/-- **Minimizer cluster-point optimality:** any narrow cluster point `ν₀` in
`BoundedYoungMeasure ℝ unitMeasure R` (`1 ≤ R`) of a subsequence of discrete minimizers `u (φ k)`
minimizes `graphonGL W ε` on `BoundedYoungMeasure ℝ unitMeasure R`, and the corresponding
energies converge to both `graphonGL W ε ν₀.toFun` and the continuum infimum. -/
theorem limit3_isMinOn_of_tendsto {m : ℕ → ℕ} (hm : ∀ n, 0 < m n)
    (hm_top : Tendsto m atTop atTop) {A : ∀ n, Fin (m n) → Fin (m n) → ℝ}
    (hA_nn : ∀ n i j, 0 ≤ A n i j) {W : ℝ → ℝ → ℝ}
    (hcut : TendstoCutNorm (fun n ↦ stepGraphonFn (m n) (A n)) W)
    (hW_int : Integrable (Function.uncurry W) unitProdMeasure) {ε : ℝ} (hε : 0 < ε)
    {R : ℝ} (hR : 1 ≤ R) {u : ∀ n, Fin (m n) → ℝ}
    (hmin : ∀ n, IsMinOn (graphGL (m n) (A n) ε) Set.univ (u n))
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {ν₀ : BoundedYoungMeasure ℝ unitMeasure R}
    (hlim : TendstoNarrowly unitMeasure
      (fun k x ↦ Measure.dirac (stepGraphFunction (m (φ k)) (u (φ k)) x)) ν₀.toFun) :
    IsMinOn (fun η : BoundedYoungMeasure ℝ unitMeasure R ↦ graphonGL W ε η.toFun) Set.univ ν₀ ∧
      Tendsto (fun k ↦ graphGL (m (φ k)) (A (φ k)) ε (u (φ k))) atTop
        (𝓝 (graphonGL W ε ν₀.toFun)) ∧
      Tendsto (fun k ↦ (graphGL (m (φ k)) (A (φ k)) ε (u (φ k)) : EReal)) atTop
        (𝓝 (⨅ η : BoundedYoungMeasure ℝ unitMeasure R, graphonGLBoundedEreal (R := R) W ε η)) := by
  have hu_bdd : ∀ n i, |u n i| ≤ R := fun n i ↦
    (abs_le_one_of_isMinOn_graphGL (hm n) (hA_nn n) hε (hmin n) i).trans hR
  let ν_R : ℕ → BoundedYoungMeasure ℝ unitMeasure R := fun k ↦
    ⟨fun x ↦ Measure.dirac (stepGraphFunction (m (φ k)) (u (φ k)) x),
      isBoundedYoungMeasure_dirac_stepGraphFunction (zero_le_one.trans hR) (hu_bdd (φ k))⟩
  have hlim_R : Tendsto ν_R atTop (𝓝 ν₀) :=
    BoundedYoungMeasure.tendsto_iff_tendstoNarrowly.mpr hlim
  have hgamma := tendstoGammaFilter_stepGL_nonneg (fun k ↦ hm (φ k)) (hm_top.comp hφ)
    (fun k ↦ hA_nn (φ k)) ((tendstoCutNorm_iff.mp hcut).comp hφ) hW_int ε R
  have hmin_E : ∀ k, stepGLEreal (m (φ k)) (A (φ k)) ε (ν_R k) ≤
      ⨅ η : BoundedYoungMeasure ℝ unitMeasure R,
        stepGLEreal (m (φ k)) (A (φ k)) ε η := fun k ↦ by
    obtain ⟨_, hmin'⟩ := isMinOn_stepGLEreal_of_isMinOn_graphGL hR (hm (φ k))
      (hA_nn (φ k)) hε (hmin (φ k))
    exact le_iInf fun η ↦ hmin' (Set.mem_univ η)
  have hopt := hgamma.isMinOn_univ_of_tendsto hlim_R (.of_forall hmin_E)
  have heval := hgamma.tendsto_apply_of_tendsto hlim_R (.of_forall hmin_E)
  have hiInf := hgamma.tendsto_iInf_of_tendsto hlim_R (.of_forall hmin_E)
  have heq_k : ∀ k, stepGLEreal (m (φ k)) (A (φ k)) ε (ν_R k) =
      (graphGL (m (φ k)) (A (φ k)) ε (u (φ k)) : EReal) := fun k ↦
    stepGLEreal_eq_graphGL (A (φ k)) ε rfl
  have hiInf_eq : ∀ k, (⨅ η : BoundedYoungMeasure ℝ unitMeasure R,
        stepGLEreal (m (φ k)) (A (φ k)) ε η) =
      (graphGL (m (φ k)) (A (φ k)) ε (u (φ k)) : EReal) := fun k ↦
    iInf_stepGLEreal_eq_graphGL hR (hm (φ k)) (hA_nn (φ k)) hε (hmin (φ k))
  simp_rw [heq_k, graphonGLBoundedEreal_def] at heval
  simp_rw [hiInf_eq] at hiInf
  exact ⟨fun η _ ↦ EReal.coe_le_coe_iff.mp (hopt (Set.mem_univ η)),
    EReal.tendsto_coe.mp heval, hiInf⟩

private lemma iInf_eq_of_isMinOn {ι : Type*} {f : ι → ℝ} {a : ι} (h : IsMinOn f Set.univ a) :
    (⨅ x, f x) = f a :=
  let hbdd : BddBelow (Set.range f) := ⟨f a, Set.forall_mem_range.mpr fun x ↦ h (Set.mem_univ x)⟩
  le_antisymm (csInf_le hbdd ⟨a, rfl⟩)
    (le_csInf ⟨_, a, rfl⟩ (Set.forall_mem_range.mpr fun x ↦ h (Set.mem_univ x)))

/-- Full-sequence convergence of minimum energies for discrete minimizers `u n` to the continuum
infimum on `BoundedYoungMeasure ℝ unitMeasure R` (`1 ≤ R`). -/
theorem limit3_tendsto_of_isMinOn {m : ℕ → ℕ} (hm : ∀ n, 0 < m n)
    (hm_top : Tendsto m atTop atTop) {A : ∀ n, Fin (m n) → Fin (m n) → ℝ}
    (hA_nn : ∀ n i j, 0 ≤ A n i j) {W : ℝ → ℝ → ℝ}
    (hcut : TendstoCutNorm (fun n ↦ stepGraphonFn (m n) (A n)) W)
    (hW_int : Integrable (Function.uncurry W) unitProdMeasure) {ε : ℝ} (hε : 0 < ε)
    {R : ℝ} (hR : 1 ≤ R) {u : ∀ n, Fin (m n) → ℝ}
    (hmin : ∀ n, IsMinOn (graphGL (m n) (A n) ε) Set.univ (u n)) :
    Tendsto (fun n ↦ graphGL (m n) (A n) ε (u n)) atTop
      (𝓝 (⨅ η : BoundedYoungMeasure ℝ unitMeasure R, graphonGL W ε η.toFun)) := by
  obtain ⟨_, _, ν₀, _, _, _, _, hmin₀, _⟩ :=
    limit3_minimizer_subseq hm hm_top hA_nn hcut hW_int hε hmin
  let ν₀_R : BoundedYoungMeasure ℝ unitMeasure R := ⟨ν₀.toFun, ν₀.isBounded.mono hR⟩
  have hmin₀_R : IsMinOn (fun η : BoundedYoungMeasure ℝ unitMeasure R ↦ graphonGL W ε η.toFun)
      Set.univ ν₀_R := hmin₀ hR
  have hL_eq : (⨅ η : BoundedYoungMeasure ℝ unitMeasure R, graphonGL W ε η.toFun) =
      graphonGL W ε ν₀_R.toFun := iInf_eq_of_isMinOn hmin₀_R
  refine tendsto_of_subseq_tendsto_top fun ψ hψ ↦ ?_
  obtain ⟨_, θ, ν₁, hθ, _, _, _, hmin₁, hlim₁⟩ :=
    limit3_minimizer_subseq (fun k ↦ hm (ψ k)) (hm_top.comp hψ.tendsto_atTop)
      (fun k ↦ hA_nn (ψ k)) ((tendstoCutNorm_iff.mp hcut).comp hψ.tendsto_atTop) hW_int hε
      (fun k ↦ hmin (ψ k))
  let ν₁_R : BoundedYoungMeasure ℝ unitMeasure R := ⟨ν₁.toFun, ν₁.isBounded.mono hR⟩
  have hmin₁_R : IsMinOn (fun η : BoundedYoungMeasure ℝ unitMeasure R ↦ graphonGL W ε η.toFun)
      Set.univ ν₁_R := hmin₁ hR
  have heq_val : graphonGL W ε ν₁.toFun =
      ⨅ η : BoundedYoungMeasure ℝ unitMeasure R, graphonGL W ε η.toFun := by
    rw [hL_eq]
    exact le_antisymm (hmin₁_R (Set.mem_univ ν₀_R)) (hmin₀_R (Set.mem_univ ν₁_R))
  rw [heq_val] at hlim₁
  exact ⟨θ, hθ, hlim₁⟩

/-- Full-sequence convergence of discrete `graphGL` real infima to the continuum `graphonGL`
infimum on `BoundedYoungMeasure ℝ unitMeasure R` (`1 ≤ R`). -/
theorem limit3_tendsto_iInf_real {m : ℕ → ℕ} (hm : ∀ n, 0 < m n)
    (hm_top : Tendsto m atTop atTop) {A : ∀ n, Fin (m n) → Fin (m n) → ℝ}
    (hA_nn : ∀ n i j, 0 ≤ A n i j) {W : ℝ → ℝ → ℝ}
    (hcut : TendstoCutNorm (fun n ↦ stepGraphonFn (m n) (A n)) W)
    (hW_int : Integrable (Function.uncurry W) unitProdMeasure) {ε : ℝ} (hε : 0 < ε)
    {R : ℝ} (hR : 1 ≤ R) :
    Tendsto (fun n ↦ ⨅ v : Fin (m n) → ℝ, graphGL (m n) (A n) ε v) atTop
      (𝓝 (⨅ η : BoundedYoungMeasure ℝ unitMeasure R, graphonGL W ε η.toFun)) := by
  choose u hu_min using fun n ↦ exists_isMinOn_graphGL (hA_nn n) hε
  have heq : (fun n ↦ ⨅ v : Fin (m n) → ℝ, graphGL (m n) (A n) ε v) =
      fun n ↦ graphGL (m n) (A n) ε (u n) :=
    funext fun n ↦ iInf_eq_of_isMinOn (hu_min n)
  rw [heq]
  exact limit3_tendsto_of_isMinOn hm hm_top hA_nn hcut hW_int hε hR hu_min

/-- Full-sequence convergence of `stepGLEreal` infima to `graphonGLBoundedEreal` infimum on
`BoundedYoungMeasure ℝ unitMeasure R` (`1 ≤ R`). -/
theorem limit3_tendsto_iInf {m : ℕ → ℕ} (hm : ∀ n, 0 < m n)
    (hm_top : Tendsto m atTop atTop) {A : ∀ n, Fin (m n) → Fin (m n) → ℝ}
    (hA_nn : ∀ n i j, 0 ≤ A n i j) {W : ℝ → ℝ → ℝ}
    (hcut : TendstoCutNorm (fun n ↦ stepGraphonFn (m n) (A n)) W)
    (hW_int : Integrable (Function.uncurry W) unitProdMeasure) {ε : ℝ} (hε : 0 < ε)
    {R : ℝ} (hR : 1 ≤ R) :
    Tendsto (fun n ↦ ⨅ η : BoundedYoungMeasure ℝ unitMeasure R, stepGLEreal (m n) (A n) ε η)
      atTop
      (𝓝 (⨅ η : BoundedYoungMeasure ℝ unitMeasure R, graphonGLBoundedEreal (R := R) W ε η)) := by
  choose u hu_min using fun n ↦ exists_isMinOn_graphGL (hA_nn n) hε
  obtain ⟨_, _, ν₀, _, _, _, _, hmin₀, _⟩ :=
    limit3_minimizer_subseq hm hm_top hA_nn hcut hW_int hε hu_min
  let ν₀_R : BoundedYoungMeasure ℝ unitMeasure R := ⟨ν₀.toFun, ν₀.isBounded.mono hR⟩
  have hmin₀_R : IsMinOn (fun η : BoundedYoungMeasure ℝ unitMeasure R ↦ graphonGL W ε η.toFun)
      Set.univ ν₀_R := hmin₀ hR
  have hL_eq : (⨅ η : BoundedYoungMeasure ℝ unitMeasure R, graphonGLBoundedEreal (R := R) W ε η) =
      ((⨅ η : BoundedYoungMeasure ℝ unitMeasure R, graphonGL W ε η.toFun : ℝ) : EReal) := by
    rw [iInf_eq_of_isMinOn hmin₀_R]
    refine le_antisymm ((iInf_le (graphonGLBoundedEreal (R := R) W ε) ν₀_R).trans_eq rfl)
      (le_iInf fun η ↦ ?_)
    rw [graphonGLBoundedEreal_def]
    exact EReal.coe_le_coe_iff.mpr (hmin₀_R (Set.mem_univ η))
  have hlhs_eq : (fun n ↦ ⨅ η : BoundedYoungMeasure ℝ unitMeasure R,
        stepGLEreal (m n) (A n) ε η) =
      fun n ↦ (graphGL (m n) (A n) ε (u n) : EReal) :=
    funext fun n ↦ iInf_stepGLEreal_eq_graphGL hR (hm n) (hA_nn n) hε (hu_min n)
  rw [hlhs_eq, hL_eq]
  exact EReal.tendsto_coe.mpr (limit3_tendsto_of_isMinOn hm hm_top hA_nn hcut hW_int hε hR hu_min)

end MinimizerConvergence

end Papers.arxiv_2408_00422
