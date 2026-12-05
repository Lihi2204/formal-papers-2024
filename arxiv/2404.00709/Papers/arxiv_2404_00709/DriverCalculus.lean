module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Morfe, Felix Otto, Christian Wagner,
   "The Gaussian free-field as a stream function: continuum version of the scale-by-scale
   homogenization result", arXiv:2404.00709, https://arxiv.org/abs/2404.00709. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticCalculus.ItoFormula.MultiItoProcess.LocalizedFormula
public import PaperLib.Probability.StochasticCalculus.MultiItoExpectation
public import Papers.arxiv_2404_00709.GeometryAndAlgebra

import TauCeti.Analysis.ODE.Gronwall

/-!
# Multi-Brownian Itô Helpers and White-Noise Driver Covariations

Develops the stochastic-calculus and stationary/isotropic driver foundations for Sections 1 and 2
(`\label{sec:r-sde}`) of Morfe–Otto–Wagner:
1. Polarization Itô product rule `isMultiLocalItoProcess_mul`, the `IsMultiItoProcess` bridge
   `isMultiLocalItoProcess_to_isMultiItoProcess`, the `ℝ≥0` to `ℝ` interval-integral conversion
   `setIntegral_Ioc_nnvolume_eq_intervalIntegral`, and $L^2$ Grönwall uniqueness
   `indist_zero_matrix_of_linear_sde` for $2 \times 2$ linear matrix SDEs.
2. White-noise driver predicates `IsHelmholtzDriver` (`\label{wr01}`) and
   `IsStationaryIsotropicDriver` (`\label{wr31}`, `\label{wr13}`, `\label{cw14}`), proving the
   elliptic/Helmholtz trace identities (`\label{wr30}`, `\label{wr24}`, `\label{wr21}`) and
   identifying `[dψ ∇dφ] = -J ds / (2 λ̃)` (`\label{wr14}`).

## Main declarations

* `Papers.«arxiv-2404.00709».isMultiLocalItoProcess_mul`,
  `Papers.«arxiv-2404.00709».isMultiLocalItoProcess_to_isMultiItoProcess`,
  `Papers.«arxiv-2404.00709».setIntegral_Ioc_nnvolume_eq_intervalIntegral`,
  `Papers.«arxiv-2404.00709».indist_zero_matrix_of_linear_sde`.
* `Papers.«arxiv-2404.00709».covRate`, `Papers.«arxiv-2404.00709».IsHelmholtzDriver`,
  `Papers.«arxiv-2404.00709».IsStationaryIsotropicDriver`,
  `Papers.«arxiv-2404.00709».helmholtz_trace_gradDφ_eq_zero`,
  `Papers.«arxiv-2404.00709».helmholtz_trace_gradDφ_mul_rot90`,
  `Papers.«arxiv-2404.00709».covRate_dψ_gradDφ_eq`.

## Source correspondence

* `7009527.tex`: Section 1 (`\label{wr08}`, `\label{wr01}`) and
  Section 2 (`\label{wr11}`, `\label{wr13}`, `\label{cw14a}`, `\label{cw14}`, `\label{wr21}`,
  `\label{wr30}`, `\label{wr24}`, `\label{wr31}`, `\label{wr14}`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset Matrix TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2404_00709

/-! ### 1. Multi-Brownian Itô product rule, time-integral conversion, and Grönwall uniqueness -/

section MultiItoHelpers

/-- Squaring rule for localized multi-Brownian Itô processes via
`IsMultiLocalItoProcess.comp_contDiff`. -/
theorem isMultiLocalItoProcess_sq {κ : Type*} [Fintype κ]
    {X : ℝ≥0 → MultiWienerSpace κ → ℝ} {X₀ : MultiWienerSpace κ → ℝ}
    {a : ℝ≥0 → MultiWienerSpace κ → ℝ} {b : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hX : IsMultiLocalItoProcess X X₀ a b) :
    IsMultiLocalItoProcess (fun t ω ↦ (X t ω) ^ 2) (fun ω ↦ (X₀ ω) ^ 2)
      (fun t ω ↦ 2 * X t ω * a t ω + ∑ k : κ, (b k t ω) ^ 2)
      (fun k t ω ↦ 2 * X t ω * b k t ω) := by
  have hcomp := hX.comp_contDiff (show ContDiff ℝ 2 (fun x : ℝ ↦ x ^ 2) by
    simpa only [id_eq] using (contDiff_id (𝕜 := ℝ) (E := ℝ)).pow 2)
  have hd1 : deriv (fun x : ℝ ↦ x ^ 2) = fun x : ℝ ↦ 2 * x := by ext x; simp [pow_one, mul_comm]
  have hd2 : deriv (deriv (fun x : ℝ ↦ x ^ 2)) = fun _ : ℝ ↦ (2 : ℝ) := by rw [hd1]; ext x; simp
  have hsum_pred : IsStronglyPredictable (multiWienerFiltration κ)
      (fun t ω ↦ ∑ k : κ, (b k t ω) ^ 2) := by
    change StronglyMeasurable[(multiWienerFiltration κ).predictable] _
    rw [show Function.uncurry (fun t ω ↦ ∑ k : κ, (b k t ω) ^ 2) =
        ∑ k : κ, Function.uncurry (fun t ω ↦ (b k t ω) ^ 2) by ext ⟨t, ω⟩; simp]
    exact Finset.stronglyMeasurable_sum Finset.univ fun k _ ↦
      (hX.locallyBrownianIntegrable_diff k).isStronglyPredictable.pow 2
  refine hcomp.congr_ae hcomp.isStronglyPredictable_X
    (((hX.isStronglyPredictable_X.const_mul 2).mul hX.isStronglyPredictable_drift).add hsum_pred)
    (fun k ↦ (hX.isStronglyPredictable_X.const_mul 2).mul
      (hX.locallyBrownianIntegrable_diff k).isStronglyPredictable)
    (.of_forall fun _ _ ↦ rfl) (.of_forall fun _ ↦ rfl)
    (fun _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by rw [hd2, hd1]; ring)
    (fun _ _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by rw [hd1])

/-- **Multi-Brownian Itô product rule** for general localized multi-Brownian Itô processes on
`MultiWienerSpace κ`, proved by polarization from `isMultiLocalItoProcess_sq`. -/
theorem isMultiLocalItoProcess_mul {κ : Type*} [Fintype κ]
    {X Y : ℝ≥0 → MultiWienerSpace κ → ℝ} {X₀ Y₀ : MultiWienerSpace κ → ℝ}
    {a c : ℝ≥0 → MultiWienerSpace κ → ℝ} {b d : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hX : IsMultiLocalItoProcess X X₀ a b) (hY : IsMultiLocalItoProcess Y Y₀ c d) :
    IsMultiLocalItoProcess (fun t ω ↦ X t ω * Y t ω) (fun ω ↦ X₀ ω * Y₀ ω)
      (fun t ω ↦ X t ω * c t ω + Y t ω * a t ω + ∑ k : κ, b k t ω * d k t ω)
      (fun k t ω ↦ X t ω * d k t ω + Y t ω * b k t ω) := by
  let ℱ := multiWienerFiltration κ
  have hsum_pred : IsStronglyPredictable ℱ
      (fun t ω ↦ ∑ k : κ, b k t ω * d k t ω) := by
    change StronglyMeasurable[ℱ.predictable] _
    rw [show Function.uncurry (fun t ω ↦ ∑ k : κ, b k t ω * d k t ω) =
        ∑ k : κ, Function.uncurry (fun t ω ↦ b k t ω * d k t ω) by ext ⟨t, ω⟩; simp]
    exact Finset.stronglyMeasurable_sum Finset.univ fun k _ ↦
      (hX.locallyBrownianIntegrable_diff k).isStronglyPredictable.mul
        (hY.locallyBrownianIntegrable_diff k).isStronglyPredictable
  have hpol := (((isMultiLocalItoProcess_sq (hX.add hY)).sub (isMultiLocalItoProcess_sq hX)).sub
    (isMultiLocalItoProcess_sq hY)).smul (1 / 2)
  refine hpol.congr_ae
    (hX.isStronglyPredictable_X.mul hY.isStronglyPredictable_X)
    (((hX.isStronglyPredictable_X.mul hY.isStronglyPredictable_drift).add
      (hY.isStronglyPredictable_X.mul hX.isStronglyPredictable_drift)).add hsum_pred)
    (fun k ↦ (hX.isStronglyPredictable_X.mul
      (hY.locallyBrownianIntegrable_diff k).isStronglyPredictable).add
      (hY.isStronglyPredictable_X.mul
        (hX.locallyBrownianIntegrable_diff k).isStronglyPredictable))
    (.of_forall fun _ _ ↦ by dsimp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply]; ring)
    (.of_forall fun _ ↦ by dsimp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply]; ring)
    (fun _ ↦ .of_forall fun ω ↦ .of_forall fun t ↦ by
      dsimp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply]
      have hsub1 : (∑ k : κ, (b k t ω + d k t ω) ^ 2) - (∑ k : κ, (b k t ω) ^ 2) -
          (∑ k : κ, (d k t ω) ^ 2) = 2 * ∑ k : κ, (b k t ω * d k t ω) := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      linarith [hsub1])
    (fun _ _ ↦ .of_forall fun _ ↦ .of_forall fun _ ↦ by
      dsimp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]; ring)

/-- Bridge from `IsMultiLocalItoProcess` to `IsMultiItoProcess` when the process and coefficients
satisfy global `L²` / `BrownianIntegrable` integrability on `MultiWienerSpace κ`. -/
theorem isMultiLocalItoProcess_to_isMultiItoProcess {κ : Type*} [Fintype κ]
    {X : ℝ≥0 → MultiWienerSpace κ → ℝ} {X₀ : MultiWienerSpace κ → ℝ}
    {a : ℝ≥0 → MultiWienerSpace κ → ℝ} {b : κ → ℝ≥0 → MultiWienerSpace κ → ℝ}
    (hX : IsMultiLocalItoProcess X X₀ a b)
    (hX₀_sm : StronglyMeasurable[(multiWienerFiltration κ) 0] X₀)
    (hX₀_lp : MemLp X₀ 2 (multiWienerMeasure κ))
    (hX_lp : ∀ t : ℝ≥0, MemLp (X t) 2 (multiWienerMeasure κ))
    (ha_bi : BrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ) a)
    (hb_bi : ∀ k : κ, BrownianIntegrable (multiWienerFiltration κ) (multiWienerMeasure κ) (b k)) :
    IsMultiItoProcess (multiWienerFiltration κ) (multiWienerCoord (κ := κ))
      (multiWienerMeasure κ) (fun k ↦ isFilteredPreBrownianReal_multiWienerCoord k) X X₀ a b := by
  refine isMultiItoProcess_iff.mpr ⟨hX₀_sm, hX₀_lp, hX.isStronglyPredictable_X,
    hX.ae_continuous_X, hX_lp, ha_bi, hb_bi, fun t ↦ ?_⟩
  have hloc := multiWienerLocalItoIntegral_eq_multiItoIntegral (κ := κ) hb_bi
  filter_upwards [hX.eq_indist, hloc] with ω h1 h2
  have h1t := h1 t
  have h2t := h2 t
  simp only [multiWienerLocalItoIntegral_apply, multiItoIntegral_apply] at h1t h2t
  linarith

/-- Convert a set integral over `Set.Ioc 0 s` in `ℝ≥0` against `nnvolume` to a real interval
integral `∫ x in (0 : ℝ)..(s : ℝ), g x` for a function continuous on `[0, s]`. -/
theorem setIntegral_Ioc_nnvolume_eq_intervalIntegral (s : ℝ≥0) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc (0 : ℝ) (s : ℝ))) :
    (∫ v in Set.Ioc 0 s, g (v : ℝ) ∂nnvolume) = ∫ x in (0 : ℝ)..(s : ℝ), g x := by
  let gtilde : ℝ → ℝ := fun x ↦ g (max 0 (min x (s : ℝ)))
  have hgtilde_cont : Continuous gtilde :=
    hg.comp_continuous (continuous_const.max (continuous_id.min continuous_const)) fun x ↦
      ⟨le_max_left 0 _, max_le s.coe_nonneg (min_le_right x (s : ℝ))⟩
  have hgtilde_eq : ∀ x ∈ Set.Icc (0 : ℝ) (s : ℝ), gtilde x = g x := fun x hx ↦ by
    dsimp only [gtilde]
    rw [min_eq_left hx.2, max_eq_right hx.1]
  have hsub : Set.Ioc (0 : ℝ) (s : ℝ) ⊆ Set.Ici (0 : ℝ) := fun _ hr ↦ hr.1.le
  have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Set.Ioc (0 : ℝ) (s : ℝ) = Set.Ioc 0 s := by
    ext v; simp [Set.mem_Ioc]
  have h1 : ∫ r in Set.Ioc (0 : ℝ) (s : ℝ), gtilde r =
      ∫ r in Set.Ioc (0 : ℝ) (s : ℝ), gtilde r ∂(nnvolume.map ((↑) : ℝ≥0 → ℝ)) := by
    rw [map_coe_nnvolume, Measure.restrict_restrict measurableSet_Ioc, Set.inter_eq_left.mpr hsub]
  have hmap := setIntegral_map (μ := nnvolume) (g := ((↑) : ℝ≥0 → ℝ)) (f := gtilde)
    (s := Set.Ioc (0 : ℝ) (s : ℝ)) measurableSet_Ioc
    hgtilde_cont.aestronglyMeasurable NNReal.continuous_coe.aemeasurable
  rw [hpre] at hmap
  calc (∫ v in Set.Ioc 0 s, g (v : ℝ) ∂nnvolume)
      = ∫ v in Set.Ioc 0 s, gtilde (v : ℝ) ∂nnvolume :=
        setIntegral_congr_fun measurableSet_Ioc fun v hv ↦
          (hgtilde_eq (v : ℝ) ⟨v.coe_nonneg, NNReal.coe_le_coe.mpr hv.2⟩).symm
    _ = ∫ r in Set.Ioc (0 : ℝ) (s : ℝ), gtilde r ∂(nnvolume.map ((↑) : ℝ≥0 → ℝ)) := hmap.symm
    _ = ∫ r in Set.Ioc (0 : ℝ) (s : ℝ), gtilde r := h1.symm
    _ = ∫ r in Set.Ioc (0 : ℝ) (s : ℝ), g r :=
        setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ hgtilde_eq r (Set.Ioc_subset_Icc_self hr)
    _ = ∫ x in (0 : ℝ)..(s : ℝ), g x := (intervalIntegral.integral_of_le s.coe_nonneg).symm

/-- **$L^2$ Grönwall uniqueness for homogeneous $2 \times 2$ linear matrix SDEs**: if
$r_{ab}(s) = \varepsilon \sum_{k} \int_0^s (r_u B_k(u))_{ab}\,dW^{(k)}_u$ with $r_0 = 0$ and
deterministic locally bounded $B_k(u) \in \mathrm{Mat}_{2\times 2}(\mathbb{R})$, then
$r_t = 0$ almost surely for every $t \ge 0$. -/
theorem indist_zero_matrix_of_linear_sde {κ : Type*} [Fintype κ]
    {ε : ℝ} {r : ℝ≥0 → MultiWienerSpace κ → Matrix (Fin 2) (Fin 2) ℝ}
    {B : κ → ℝ≥0 → Matrix (Fin 2) (Fin 2) ℝ}
    (hB_bdd : ∀ T : ℝ≥0, ∃ M : ℝ, 0 ≤ M ∧ ∀ k : κ, ∀ s ≤ T, ∀ i j : Fin 2, |B k s i j| ≤ M)
    (hr : ∀ i j : Fin 2, IsMultiItoProcess (multiWienerFiltration κ) (multiWienerCoord (κ := κ))
      (multiWienerMeasure κ) (fun k ↦ isFilteredPreBrownianReal_multiWienerCoord k)
      (fun t ω ↦ r t ω i j) (fun _ ↦ 0) (fun _ _ ↦ 0)
      (fun k t ω ↦ ε * (r t ω * B k t) i j))
    (t : ℝ≥0) :
    (fun ω ↦ r t ω) =ᵐ[multiWienerMeasure κ] fun _ ↦ 0 := by
  let P := multiWienerMeasure κ
  let hW := fun k : κ ↦ isFilteredPreBrownianReal_multiWienerCoord (κ := κ) k
  have hW_cont (k : κ) : ∀ᵐ ω ∂P, Continuous (fun s ↦ multiWienerCoord k s ω) :=
    .of_forall (continuous_multiWienerCoord k)
  have hW_orth : IsCrossOrthogonalBrownian (multiWienerFiltration κ)
      (multiWienerCoord (κ := κ)) P hW := isCrossOrthogonalBrownian_multiWienerCoord
  obtain ⟨M, hM0, hM⟩ := hB_bdd t
  have hfrob_sum (A : Matrix (Fin 2) (Fin 2) ℝ) :
      frobNormSq A = ∑ i : Fin 2, ∑ j : Fin 2, (A i j) ^ 2 := by
    simp only [frobNormSq_apply, Fin.sum_univ_two]; ring
  let φ (u : ℝ) : ℝ := ∫ ω, frobNormSq (r u.toNNReal ω) ∂P
  have hφ_sum (v : ℝ≥0) :
      ∫ ω, frobNormSq (r v ω) ∂P = ∑ i : Fin 2, ∑ j : Fin 2, ∫ ω, (r v ω i j) ^ 2 ∂P := by
    simp_rw [hfrob_sum]
    rw [integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ ((hr i j).memLp_X v).integrable_sq]
    exact Finset.sum_congr rfl fun i _ ↦
      integral_finsetSum Finset.univ fun j _ ↦ ((hr i j).memLp_X v).integrable_sq
  have hφ_cont : ContinuousOn φ (Icc 0 (t : ℝ)) := by
    have hsum : φ = fun u : ℝ ↦ ∑ i : Fin 2, ∑ j : Fin 2, ∫ ω, (r u.toNNReal ω i j) ^ 2 ∂P := by
      ext u; exact hφ_sum u.toNNReal
    rw [hsum]
    have hc (i j : Fin 2) :
        ContinuousOn (fun u : ℝ ↦ ∫ ω, (r u.toNNReal ω i j) ^ 2 ∂P) (Icc 0 (t : ℝ)) := by
      let S (ω : MultiWienerSpace κ) : ℝ :=
        sSup ((fun s ↦ |r s ω i j|) '' Icc 0 t)
      rw [continuousOn_iff_continuous_domRestrict]
      refine continuous_of_dominated (bound := fun ω ↦ (S ω) ^ 2)
        (fun u ↦ ((hr i j).memLp_X u.1.toNNReal).integrable_sq.aestronglyMeasurable)
        (fun u ↦ ?_) ((hr i j).memLp_sSup_abs_Icc hW_cont t).integrable_sq ?_
      · filter_upwards [(hr i j).ae_continuous_X] with ω hω
        have hu_le : u.1.toNNReal ≤ t := by
          rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ u.2.1]; exact u.2.2
        have hle : |r u.1.toNNReal ω i j| ≤ S ω :=
          le_csSup (isCompact_Icc.image hω.abs).bddAbove ⟨u.1.toNNReal, ⟨zero_le, hu_le⟩, rfl⟩
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (r u.1.toNNReal ω i j)]
        exact pow_le_pow_left₀ (abs_nonneg _) hle 2
      · filter_upwards [(hr i j).ae_continuous_X] with ω hω
        exact (hω.comp (continuous_real_toNNReal.comp continuous_subtype_val)).pow 2
    exact continuousOn_finsetSum Finset.univ fun i _ ↦
      continuousOn_finsetSum Finset.univ fun j _ ↦ hc i j
  let K : ℝ := 4 * ε ^ 2 * (Fintype.card κ : ℝ) * M ^ 2
  have hK0 : 0 ≤ K := by positivity
  have hφ_ineq : ∀ u ∈ Icc (0 : ℝ) (t : ℝ), φ u ≤ 0 + K * ∫ s in (0 : ℝ)..u, φ s := by
    intro u hu
    let s : ℝ≥0 := u.toNNReal
    have hs_coe : (s : ℝ) = u := Real.coe_toNNReal u hu.1
    have hst : s ≤ t := by rw [← NNReal.coe_le_coe, hs_coe]; exact hu.2
    have hiw_term (i j : Fin 2) (k : κ) (v : ℝ≥0) :
        Integrable (fun ω ↦ (ε * (r v ω * B k v) i j) ^ 2) P := by
      have hm0 : MemLp (fun ω ↦ r v ω i 0 * B k v 0 j) 2 P :=
        ((hr i 0).memLp_X v).mul_const (B k v 0 j)
      have hm1 : MemLp (fun ω ↦ r v ω i 1 * B k v 1 j) 2 P :=
        ((hr i 1).memLp_X v).mul_const (B k v 1 j)
      have hlin : MemLp (fun ω ↦ ε * (r v ω * B k v) i j) 2 P := by
        convert (hm0.add hm1).const_mul ε using 1
        ext ω
        simp only [Pi.add_apply, Matrix.mul_apply, Fin.sum_univ_two]
      exact hlin.integrable_sq
    have hidp (i j : Fin 2) :
        ∫ ω, (r s ω i j) ^ 2 ∂P =
          ∫ v in Ioc 0 s, (∫ ω, ∑ k : κ, (ε * (r v ω * B k v) i j) ^ 2 ∂P) ∂nnvolume := by
      have hibp := (hr i j).integral_mul_sub_eq_time_omega hW_cont hW_orth (hr i j) s
      simp only [integral_zero, sub_zero, mul_zero, add_zero, zero_add] at hibp
      simpa only [sq] using hibp
    have hsum_eq : φ u = ∫ v in Ioc 0 s,
        (∫ ω, ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : κ, (ε * (r v ω * B k v) i j) ^ 2 ∂P) ∂nnvolume := by
      change ∫ ω, frobNormSq (r s ω) ∂P = _
      have hd_int (i j : Fin 2) :
          Integrable (fun v ↦ ∫ ω, ∑ k : κ, (ε * (r v ω * B k v) i j) ^ 2 ∂P)
            (nnvolume.restrict (Ioc 0 s)) := by
        rw [← timeMeasure_eq_nnvolume_restrict]
        exact (integrable_finsetSum Finset.univ fun k _ ↦
          (((hr i j).brownianIntegrable_diff k).memLp_timeMeasure
            s).integrable_sq).integral_prod_left
      have hstep1 :
          (∑ i : Fin 2, ∑ j : Fin 2,
            ∫ v in Ioc 0 s, (∫ ω, ∑ k : κ, (ε * (r v ω * B k v) i j) ^ 2 ∂P) ∂nnvolume) =
          ∫ v in Ioc 0 s,
            (∑ i : Fin 2, ∑ j : Fin 2,
              ∫ ω, ∑ k : κ, (ε * (r v ω * B k v) i j) ^ 2 ∂P) ∂nnvolume :=
        calc (∑ i : Fin 2, ∑ j : Fin 2,
              ∫ v in Ioc 0 s, (∫ ω, ∑ k : κ, (ε * (r v ω * B k v) i j) ^ 2 ∂P) ∂nnvolume)
            = ∑ i : Fin 2, ∫ v in Ioc 0 s,
                (∑ j : Fin 2, ∫ ω, ∑ k : κ, (ε * (r v ω * B k v) i j) ^ 2 ∂P) ∂nnvolume :=
              Finset.sum_congr rfl fun i _ ↦
                (integral_finsetSum Finset.univ fun j _ ↦ hd_int i j).symm
          _ = ∫ v in Ioc 0 s,
                (∑ i : Fin 2, ∑ j : Fin 2,
                  ∫ ω, ∑ k : κ, (ε * (r v ω * B k v) i j) ^ 2 ∂P) ∂nnvolume :=
              (integral_finsetSum Finset.univ fun i _ ↦
                integrable_finsetSum Finset.univ fun j _ ↦ hd_int i j).symm
      rw [hφ_sum s]
      simp_rw [hidp]
      rw [hstep1]
      refine setIntegral_congr_fun measurableSet_Ioc fun v _ ↦ ?_
      have hiw (i j : Fin 2) :
          Integrable (fun ω ↦ ∑ k : κ, (ε * (r v ω * B k v) i j) ^ 2) P :=
        integrable_finsetSum Finset.univ fun k _ ↦ hiw_term i j k v
      calc (∑ i : Fin 2, ∑ j : Fin 2, ∫ ω, ∑ k : κ, (ε * (r v ω * B k v) i j) ^ 2 ∂P)
          = ∑ i : Fin 2, ∫ ω, (∑ j : Fin 2, ∑ k : κ, (ε * (r v ω * B k v) i j) ^ 2) ∂P :=
            Finset.sum_congr rfl fun i _ ↦
              (integral_finsetSum Finset.univ fun j _ ↦ hiw i j).symm
        _ = ∫ ω, ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : κ, (ε * (r v ω * B k v) i j) ^ 2 ∂P :=
            (integral_finsetSum Finset.univ fun i _ ↦
              integrable_finsetSum Finset.univ fun j _ ↦ hiw i j).symm
    have hpt_bd : ∀ v ∈ Ioc 0 s,
        (∫ ω, ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : κ, (ε * (r v ω * B k v) i j) ^ 2 ∂P) ≤
          K * φ (v : ℝ) := by
      intro v hv
      have hvt : v ≤ t := hv.2.trans hst
      have hω_bd : ∀ ω,
          ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : κ, (ε * (r v ω * B k v) i j) ^ 2 ≤
            K * frobNormSq (r v ω) := by
        intro ω
        have h1 (i j : Fin 2) (k : κ) :
            (ε * (r v ω * B k v) i j) ^ 2 ≤
              2 * ε ^ 2 * M ^ 2 * ((r v ω i 0) ^ 2 + (r v ω i 1) ^ 2) := by
          simp only [Matrix.mul_apply, Fin.sum_univ_two]
          have hb0 : (B k v 0 j) ^ 2 ≤ M ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hM k v hvt 0 j) 2
          have hb1 : (B k v 1 j) ^ 2 ≤ M ^ 2 := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hM k v hvt 1 j) 2
          have hcs : (r v ω i 0 * B k v 0 j + r v ω i 1 * B k v 1 j) ^ 2 ≤
              2 * ((r v ω i 0) ^ 2 * (B k v 0 j) ^ 2 + (r v ω i 1) ^ 2 * (B k v 1 j) ^ 2) := by
            nlinarith [sq_nonneg (r v ω i 0 * B k v 0 j - r v ω i 1 * B k v 1 j)]
          have hmul_b : (r v ω i 0) ^ 2 * (B k v 0 j) ^ 2 + (r v ω i 1) ^ 2 * (B k v 1 j) ^ 2 ≤
              M ^ 2 * ((r v ω i 0) ^ 2 + (r v ω i 1) ^ 2) := by
            nlinarith [sq_nonneg (r v ω i 0), sq_nonneg (r v ω i 1)]
          calc (ε * (r v ω i 0 * B k v 0 j + r v ω i 1 * B k v 1 j)) ^ 2
              = ε ^ 2 * (r v ω i 0 * B k v 0 j + r v ω i 1 * B k v 1 j) ^ 2 := by ring
            _ ≤ ε ^ 2 * (2 * (M ^ 2 * ((r v ω i 0) ^ 2 + (r v ω i 1) ^ 2))) := by
                  gcongr; linarith
            _ = 2 * ε ^ 2 * M ^ 2 * ((r v ω i 0) ^ 2 + (r v ω i 1) ^ 2) := by ring
        calc ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : κ, (ε * (r v ω * B k v) i j) ^ 2
            ≤ ∑ i : Fin 2, ∑ j : Fin 2, ∑ _k : κ,
                2 * ε ^ 2 * M ^ 2 * ((r v ω i 0) ^ 2 + (r v ω i 1) ^ 2) := by
              gcongr with i _ j _ k _; exact h1 i j k
          _ = K * frobNormSq (r v ω) := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat,
                nsmul_eq_mul, Fin.sum_univ_two, frobNormSq_apply, K]
              ring
      have hint_lhs : Integrable
          (fun ω ↦ ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : κ, (ε * (r v ω * B k v) i j) ^ 2) P :=
        integrable_finsetSum Finset.univ fun i _ ↦
          integrable_finsetSum Finset.univ fun j _ ↦
            integrable_finsetSum Finset.univ fun k _ ↦ hiw_term i j k v
      have hint_rhs : Integrable (fun ω ↦ K * frobNormSq (r v ω)) P := by
        simp_rw [hfrob_sum]
        exact (integrable_finsetSum Finset.univ fun i _ ↦
          integrable_finsetSum Finset.univ fun j _ ↦ ((hr i j).memLp_X v).integrable_sq).const_mul K
      calc (∫ ω, ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : κ, (ε * (r v ω * B k v) i j) ^ 2 ∂P)
          ≤ ∫ ω, K * frobNormSq (r v ω) ∂P := integral_mono hint_lhs hint_rhs hω_bd
        _ = K * φ (v : ℝ) := by
          rw [integral_const_mul]
          simp only [φ, Real.toNNReal_coe]
    have hd_all : Integrable (fun v ↦
        ∫ ω, ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : κ, (ε * (r v ω * B k v) i j) ^ 2 ∂P)
        (nnvolume.restrict (Ioc 0 s)) := by
      rw [← timeMeasure_eq_nnvolume_restrict]
      exact (integrable_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦
          integrable_finsetSum Finset.univ fun k _ ↦
            (((hr i j).brownianIntegrable_diff k).memLp_timeMeasure
              s).integrable_sq).integral_prod_left
    have hφ_int : Integrable (fun v : ℝ≥0 ↦ K * φ (v : ℝ)) (nnvolume.restrict (Ioc 0 s)) := by
      let φtilde : ℝ → ℝ := fun x ↦ K * φ (max 0 (min x (t : ℝ)))
      have hφtilde_cont : Continuous φtilde :=
        continuous_const.mul (hφ_cont.comp_continuous
          (continuous_const.max (continuous_id.min continuous_const)) fun x ↦
            ⟨le_max_left 0 _, max_le t.coe_nonneg (min_le_right x (t : ℝ))⟩)
      have hφtilde_int : IntegrableOn (fun v : ℝ≥0 ↦ φtilde (v : ℝ)) (Ioc 0 s) nnvolume :=
        (hφtilde_cont.comp NNReal.continuous_coe).integrableOn_Ioc
      refine hφtilde_int.congr_fun (fun v hv ↦ ?_) measurableSet_Ioc
      have hvt : (v : ℝ) ≤ (t : ℝ) := NNReal.coe_le_coe.mpr (hv.2.trans hst)
      dsimp only [φtilde]
      rw [min_eq_left hvt, max_eq_right v.coe_nonneg]
    rw [hsum_eq, zero_add]
    calc (∫ v in Ioc 0 s,
            (∫ ω, ∑ i : Fin 2, ∑ j : Fin 2, ∑ k : κ, (ε * (r v ω * B k v) i j) ^ 2 ∂P) ∂nnvolume)
        ≤ ∫ v in Ioc 0 s, K * φ (v : ℝ) ∂nnvolume :=
          setIntegral_mono_on hd_all hφ_int measurableSet_Ioc hpt_bd
      _ = K * ∫ v in (0 : ℝ)..u, φ v := by
          rw [integral_const_mul, setIntegral_Ioc_nnvolume_eq_intervalIntegral s
            (hφ_cont.mono (Icc_subset_Icc_right (NNReal.coe_le_coe.mpr hst))), hs_coe]
  have hgr := TauCeti.le_mul_exp_of_le_add_mul_integral hφ_cont hK0 hφ_ineq
    (t : ℝ) ⟨t.coe_nonneg, le_rfl⟩
  rw [zero_mul] at hgr
  have hφ_nn : 0 ≤ φ (t : ℝ) := by
    dsimp only [φ]; rw [Real.toNNReal_coe]
    exact integral_nonneg fun ω ↦ frobNormSq_nonneg (r t ω)
  have hφ0 : ∫ ω, frobNormSq (r t ω) ∂P = 0 := by
    have : φ (t : ℝ) = 0 := le_antisymm hgr hφ_nn
    simpa only [φ, Real.toNNReal_coe] using this
  have hint_fn : Integrable (fun ω ↦ frobNormSq (r t ω)) P := by
    simp_rw [hfrob_sum]
    exact integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦ ((hr i j).memLp_X t).integrable_sq
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun ω ↦ frobNormSq_nonneg _) hint_fn).mp hφ0]
    with ω hω
  exact frobNormSq_eq_zero_iff.mp hω

end MultiItoHelpers

/-! ### 2. White-noise driver predicates, elliptic relations, and driver covariations -/

section DriverCalculus

/-- Instantaneous quadratic covariation rate $\sum_{k \in \kappa} \alpha_k(s) \beta_k(s)$
between two martingale differentials $dX = \sum_k \alpha_k(s)\,dW^{(k)}_s$ and
$dY = \sum_k \beta_k(s)\,dW^{(k)}_s$. -/
def covRate {κ : Type*} [Fintype κ] (α β : κ → ℝ≥0 → ℝ) (s : ℝ≥0) : ℝ :=
  ∑ k : κ, α k s * β k s

/-- Definitional unfolding for `covRate`. -/
theorem covRate_def {κ : Type*} [Fintype κ] (α β : κ → ℝ≥0 → ℝ) (s : ℝ≥0) :
    covRate α β s = ∑ k : κ, α k s * β k s := rfl

/-- Pointwise evaluation for `covRate`. -/
@[simp, grind =]
theorem covRate_apply {κ : Type*} [Fintype κ] (α β : κ → ℝ≥0 → ℝ) (s : ℝ≥0) :
    covRate α β s = ∑ k : κ, α k s * β k s := rfl

/-- Symmetry of `covRate`. -/
theorem covRate_comm {κ : Type*} [Fintype κ] (α β : κ → ℝ≥0 → ℝ) (s : ℝ≥0) :
    covRate α β s = covRate β α s := by
  simp only [covRate_apply]; exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

/-- Nonnegativity of `covRate α α`. -/
theorem covRate_self_nonneg {κ : Type*} [Fintype κ] (α : κ → ℝ≥0 → ℝ) (s : ℝ≥0) :
    0 ≤ covRate α α s :=
  Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

/-- **Helmholtz decomposition & spectral-shell condition (`\label{wr01}`, `\label{wr24}`)** for the
stationary white-noise drivers $d\psi, d\phi, d\sigma$:
1. $\tilde\lambda(s) \nabla d\phi + d\psi\,J = J \nabla d\sigma$ (`\label{wr01}`),
2. $\tilde\lambda(s) \Delta \nabla d\phi = -\nabla^2 d\psi\,J$ (`\label{wr24}`),
3. $\nabla^2 d\psi$ is symmetric with $\mathrm{tr}(\nabla^2 d\psi) = -L(s)^{-2} d\psi$,
4. Spectral shell $-\Delta \nabla d\phi = L(s)^{-2} \nabla d\phi$. -/
def IsHelmholtzDriver {κ : Type*} (ε : ℝ)
    (dψ : κ → ℝ≥0 → ℝ)
    (hessDψ : κ → ℝ≥0 → Matrix (Fin 2) (Fin 2) ℝ)
    (gradDφ : κ → ℝ≥0 → Matrix (Fin 2) (Fin 2) ℝ)
    (lapGradDφ : κ → ℝ≥0 → Matrix (Fin 2) (Fin 2) ℝ)
    (gradDσ : κ → ℝ≥0 → Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  ∀ (k : κ) (s : ℝ≥0),
    effDiffProxy ε (s : ℝ) • gradDφ k s + dψ k s • rot90 = rot90 * gradDσ k s ∧
    effDiffProxy ε (s : ℝ) • lapGradDφ k s = -(hessDψ k s * rot90) ∧
    (hessDψ k s)ᵀ = hessDψ k s ∧
    Matrix.trace (hessDψ k s) = -((scaleL (s : ℝ)) ^ 2)⁻¹ * dψ k s ∧
    -lapGradDφ k s = ((scaleL (s : ℝ)) ^ 2)⁻¹ • gradDφ k s

/-- Definitional `↔` characterization of `IsHelmholtzDriver`. -/
@[simp, grind =]
theorem isHelmholtzDriver_iff {κ : Type*} {ε : ℝ} {dψ : κ → ℝ≥0 → ℝ}
    {hessDψ gradDφ lapGradDφ gradDσ : κ → ℝ≥0 → Matrix (Fin 2) (Fin 2) ℝ} :
    IsHelmholtzDriver ε dψ hessDψ gradDφ lapGradDφ gradDσ ↔
      ∀ (k : κ) (s : ℝ≥0),
        effDiffProxy ε (s : ℝ) • gradDφ k s + dψ k s • rot90 = rot90 * gradDσ k s ∧
        effDiffProxy ε (s : ℝ) • lapGradDφ k s = -(hessDψ k s * rot90) ∧
        (hessDψ k s)ᵀ = hessDψ k s ∧
        Matrix.trace (hessDψ k s) = -((scaleL (s : ℝ)) ^ 2)⁻¹ * dψ k s ∧
        -lapGradDφ k s = ((scaleL (s : ℝ)) ^ 2)⁻¹ • gradDφ k s :=
  Iff.rfl

/-- **Solenoidality of `∇dφ` (`\label{wr21}`, first identity)**: from
$\tilde\lambda \Delta \nabla d\phi = -\nabla^2 d\psi\,J$ and symmetry of $\nabla^2 d\psi$,
$\mathrm{tr}(\nabla d\phi) = 0$. -/
theorem helmholtz_trace_gradDφ_eq_zero {κ : Type*} {ε : ℝ} {dψ : κ → ℝ≥0 → ℝ}
    {hessDψ gradDφ lapGradDφ gradDσ : κ → ℝ≥0 → Matrix (Fin 2) (Fin 2) ℝ}
    (hH : IsHelmholtzDriver ε dψ hessDψ gradDφ lapGradDφ gradDσ) (k : κ) (s : ℝ≥0) :
    Matrix.trace (gradDφ k s) = 0 := by
  obtain ⟨_, hlap, hsymm, _, hshell⟩ := hH k s
  have htr_lap : Matrix.trace (lapGradDφ k s) = 0 := by
    have hmul := congrArg Matrix.trace hlap
    rw [Matrix.trace_smul, Matrix.trace_neg, trace_mul_rot90_of_isSymm hsymm, neg_zero,
      smul_eq_mul] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left (effDiffProxy_ne_zero s.coe_nonneg)
  have htr_sh := congrArg Matrix.trace hshell
  rw [Matrix.trace_neg, htr_lap, neg_zero, Matrix.trace_smul, smul_eq_mul] at htr_sh
  have hL_ne : ((scaleL (s : ℝ)) ^ 2)⁻¹ ≠ 0 :=
    inv_ne_zero (pow_ne_zero 2 (scaleL_pos (s : ℝ)).ne')
  exact ((mul_eq_zero.mp htr_sh.symm).resolve_left hL_ne)

/-- **Rotational trace identity for `∇dφ` (`\label{wr21}`, second identity)**: from
$\tilde\lambda \Delta \nabla d\phi = -\nabla^2 d\psi\,J$, $J^2 = -I$, and
$\mathrm{tr}(\nabla^2 d\psi) = -L^{-2} d\psi$, we have
$\tilde\lambda\,\mathrm{tr}(\nabla d\phi\,J) = d\psi$. -/
theorem helmholtz_trace_gradDφ_mul_rot90 {κ : Type*} {ε : ℝ} {dψ : κ → ℝ≥0 → ℝ}
    {hessDψ gradDφ lapGradDφ gradDσ : κ → ℝ≥0 → Matrix (Fin 2) (Fin 2) ℝ}
    (hH : IsHelmholtzDriver ε dψ hessDψ gradDφ lapGradDφ gradDσ) (k : κ) (s : ℝ≥0) :
    effDiffProxy ε (s : ℝ) * Matrix.trace (gradDφ k s * rot90) = dψ k s := by
  obtain ⟨_, hlap, _, htr_hess, hshell⟩ := hH k s
  have hmulJ : effDiffProxy ε (s : ℝ) * Matrix.trace (lapGradDφ k s * rot90) =
      -((scaleL (s : ℝ)) ^ 2)⁻¹ * dψ k s := by
    have h1 := congrArg (fun M ↦ Matrix.trace (M * rot90)) hlap
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Matrix.neg_mul, Matrix.mul_assoc,
      rot90_mul_rot90, Matrix.mul_neg, Matrix.mul_one, neg_neg, htr_hess] at h1
    exact h1
  have hshJ : -Matrix.trace (lapGradDφ k s * rot90) =
      ((scaleL (s : ℝ)) ^ 2)⁻¹ * Matrix.trace (gradDφ k s * rot90) := by
    have h2 := congrArg (fun M ↦ Matrix.trace (M * rot90)) hshell
    rw [Matrix.neg_mul, Matrix.trace_neg, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul] at h2
    exact h2
  have hL_ne : ((scaleL (s : ℝ)) ^ 2)⁻¹ ≠ 0 :=
    inv_ne_zero (pow_ne_zero 2 (scaleL_pos (s : ℝ)).ne')
  have hcomb : ((scaleL (s : ℝ)) ^ 2)⁻¹ *
      (effDiffProxy ε (s : ℝ) * Matrix.trace (gradDφ k s * rot90)) =
      ((scaleL (s : ℝ)) ^ 2)⁻¹ * dψ k s := by
    calc ((scaleL (s : ℝ)) ^ 2)⁻¹ *
          (effDiffProxy ε (s : ℝ) * Matrix.trace (gradDφ k s * rot90))
        = effDiffProxy ε (s : ℝ) *
            (((scaleL (s : ℝ)) ^ 2)⁻¹ * Matrix.trace (gradDφ k s * rot90)) := by ring
      _ = effDiffProxy ε (s : ℝ) * (-Matrix.trace (lapGradDφ k s * rot90)) := by rw [← hshJ]
      _ = -(effDiffProxy ε (s : ℝ) * Matrix.trace (lapGradDφ k s * rot90)) := by ring
      _ = ((scaleL (s : ℝ)) ^ 2)⁻¹ * dψ k s := by rw [hmulJ]; ring
  exact mul_left_cancel₀ hL_ne hcomb

/-- **Stationarity, parity, and $SO(2)$-isotropy (`\label{wr31}`, `\label{wr13}`, `\label{cw14}`)**
of the Gaussian white-noise drivers:
1. White-noise normalization `[dψ dψ] = ds` (`\label{wr31}`),
2. Point-reflection parity orthogonality `[dψ ∇∂_i dφ] = 0` (`\label{wr13}`), `[dφ ∂_i dφ] = 0`,
   `[∇dφ (∇∂_i dφ)*] = 0`, `[∇dφ (J∇dψ ⊗ e_i)*] = 0`, `[dψ dσ] = 0`,
3. $SO(2)$ conjugation invariance $J B(s) J^T = B(s)$ of the driver covariation matrix
   $B_{ab}(s) := [d\psi \, (\nabla d\phi)_{ab}] / ds$ (`\label{cw14}`). -/
def IsStationaryIsotropicDriver {κ : Type*} [Fintype κ]
    (dψ : κ → ℝ≥0 → ℝ)
    (gradDψ : Fin 2 → κ → ℝ≥0 → ℝ)
    (dφ : Fin 2 → κ → ℝ≥0 → ℝ)
    (gradDφ : κ → ℝ≥0 → Matrix (Fin 2) (Fin 2) ℝ)
    (gradPartialDφ : Fin 2 → κ → ℝ≥0 → Matrix (Fin 2) (Fin 2) ℝ)
    (dσ : Fin 2 → κ → ℝ≥0 → ℝ) : Prop :=
  ∀ s : ℝ≥0,
    covRate dψ dψ s = 1 ∧
    (∀ i a b : Fin 2, covRate dψ (fun k u ↦ gradPartialDφ i k u a b) s = 0) ∧
    (∀ i m j : Fin 2, covRate (dφ i) (fun k u ↦ gradDφ k u m j) s = 0) ∧
    (∀ i a b c d : Fin 2,
      covRate (fun k u ↦ gradDφ k u a b) (fun k u ↦ gradPartialDφ i k u c d) s = 0) ∧
    (∀ i a b c d : Fin 2,
      covRate (fun k u ↦ gradDφ k u a b)
        (fun k u ↦ (Matrix.vecMulVec (rot90.mulVec (fun m ↦ gradDψ m k u))
          (Pi.single i 1)) c d) s = 0) ∧
    (∀ j : Fin 2, covRate dψ (dσ j) s = 0) ∧
    let B : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun a b ↦ covRate dψ (fun k u ↦ gradDφ k u a b) s
    rot90 * B * rot90ᵀ = B

/-- Definitional `↔` characterization of `IsStationaryIsotropicDriver`. -/
@[simp, grind =]
theorem isStationaryIsotropicDriver_iff {κ : Type*} [Fintype κ] {dψ : κ → ℝ≥0 → ℝ}
    {gradDψ dφ dσ : Fin 2 → κ → ℝ≥0 → ℝ}
    {gradDφ : κ → ℝ≥0 → Matrix (Fin 2) (Fin 2) ℝ}
    {gradPartialDφ : Fin 2 → κ → ℝ≥0 → Matrix (Fin 2) (Fin 2) ℝ} :
    IsStationaryIsotropicDriver dψ gradDψ dφ gradDφ gradPartialDφ dσ ↔
      ∀ s : ℝ≥0,
        covRate dψ dψ s = 1 ∧
        (∀ i a b : Fin 2, covRate dψ (fun k u ↦ gradPartialDφ i k u a b) s = 0) ∧
        (∀ i m j : Fin 2, covRate (dφ i) (fun k u ↦ gradDφ k u m j) s = 0) ∧
        (∀ i a b c d : Fin 2,
          covRate (fun k u ↦ gradDφ k u a b) (fun k u ↦ gradPartialDφ i k u c d) s = 0) ∧
        (∀ i a b c d : Fin 2,
          covRate (fun k u ↦ gradDφ k u a b)
            (fun k u ↦ (Matrix.vecMulVec (rot90.mulVec (fun m ↦ gradDψ m k u))
              (Pi.single i 1)) c d) s = 0) ∧
        (∀ j : Fin 2, covRate dψ (dσ j) s = 0) ∧
        let B : Matrix (Fin 2) (Fin 2) ℝ :=
          Matrix.of fun a b ↦ covRate dψ (fun k u ↦ gradDφ k u a b) s
        rot90 * B * rot90ᵀ = B :=
  Iff.rfl

/-- **Identification of `[dψ ∇dφ] = -J ds / (2 λ̃)` (`\label{wr14}`)**: from the Helmholtz
decomposition (`\label{wr01}`), white-noise normalization (`\label{wr31}`), and $SO(2)$-isotropy
(`\label{cw14}`), the covariation matrix
$B_{ab}(s) = \sum_k \dot\psi_k(s) (\nabla\dot\phi)_{ab,k}(s)$
satisfies $B(s) = -\frac{1}{2\tilde\lambda(s)} J$. -/
theorem covRate_dψ_gradDφ_eq {κ : Type*} [Fintype κ] {ε : ℝ} {dψ : κ → ℝ≥0 → ℝ}
    {gradDψ dφ dσ : Fin 2 → κ → ℝ≥0 → ℝ}
    {hessDψ gradDφ lapGradDφ gradDσ : κ → ℝ≥0 → Matrix (Fin 2) (Fin 2) ℝ}
    {gradPartialDφ : Fin 2 → κ → ℝ≥0 → Matrix (Fin 2) (Fin 2) ℝ}
    (hH : IsHelmholtzDriver ε dψ hessDψ gradDφ lapGradDφ gradDσ)
    (hIso : IsStationaryIsotropicDriver dψ gradDψ dφ gradDφ gradPartialDφ dσ)
    (s : ℝ≥0) :
    (Matrix.of fun a b ↦ covRate dψ (fun k u ↦ gradDφ k u a b) s) =
      (-(1 / (2 * effDiffProxy ε (s : ℝ)))) • rot90 := by
  let B : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun a b ↦ covRate dψ (fun k u ↦ gradDφ k u a b) s
  obtain ⟨hnorm, _, _, _, _, _, hconj⟩ := hIso s
  have hB_decomp : B =
      ((1 / 2) * Matrix.trace B) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
      (-(1 / 2) * Matrix.trace (B * rot90)) • rot90 :=
    eq_smul_one_add_smul_rot90_of_conj_rot90 hconj
  have htrB : Matrix.trace B = 0 := by
    simp only [B, Matrix.trace, Matrix.diag, Matrix.of_apply, covRate_apply]
    rw [← Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [← Finset.mul_sum]
    have htrk := helmholtz_trace_gradDφ_eq_zero hH k s
    simp only [Matrix.trace, Matrix.diag] at htrk
    rw [htrk, mul_zero]
  have htrBJ : effDiffProxy ε (s : ℝ) * Matrix.trace (B * rot90) = 1 := by
    have hsum : Matrix.trace (B * rot90) =
        ∑ k : κ, dψ k s * Matrix.trace (gradDφ k s * rot90) := by
      simp only [B, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply, covRate_apply]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      calc (∑ i : Fin 2, ∑ j : Fin 2, ∑ k : κ, dψ k s * gradDφ k s i j * rot90 j i)
          = ∑ i : Fin 2, ∑ k : κ, ∑ j : Fin 2, dψ k s * gradDφ k s i j * rot90 j i :=
            Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
        _ = ∑ k : κ, ∑ i : Fin 2, ∑ j : Fin 2, dψ k s * gradDφ k s i j * rot90 j i :=
            Finset.sum_comm
        _ = ∑ k : κ, ∑ i : Fin 2, ∑ j : Fin 2, dψ k s * (gradDφ k s i j * rot90 j i) :=
            Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦
              Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum, Finset.mul_sum]
    have hterm : ∑ k : κ, effDiffProxy ε (s : ℝ) * (dψ k s * Matrix.trace (gradDφ k s * rot90)) =
        ∑ k : κ, dψ k s * dψ k s := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk := helmholtz_trace_gradDφ_mul_rot90 hH k s
      calc effDiffProxy ε (s : ℝ) * (dψ k s * Matrix.trace (gradDφ k s * rot90))
          = dψ k s * (effDiffProxy ε (s : ℝ) * Matrix.trace (gradDφ k s * rot90)) := by ring
        _ = dψ k s * dψ k s := by rw [hk]
    rw [hterm]
    simpa only [covRate_apply] using hnorm
  have htrBJ_val : Matrix.trace (B * rot90) = (effDiffProxy ε (s : ℝ))⁻¹ :=
    eq_inv_of_mul_eq_one_right htrBJ
  change B = _
  rw [hB_decomp, htrB, htrBJ_val]
  simp only [mul_zero, zero_smul, zero_add]
  congr 1
  ring

end DriverCalculus

end Papers.arxiv_2404_00709
