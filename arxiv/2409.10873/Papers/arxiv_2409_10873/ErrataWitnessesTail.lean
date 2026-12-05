module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingxuan Zhang, "Spectral localization
   estimates for abstract linear Schr\"odinger equations", arXiv:2409.10873,
   https://arxiv.org/abs/2409.10873. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_10873.ErrataTailModel
public import Papers.arxiv_2409_10873.NonlocalApplications
public import TauCeti.MeasureTheory.Function.Lp.Translation

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Counterexamples for Linear `‖ψ₀‖` RHS in `(locEstL2)` and `(tailEst)`

This module constructs concrete, compiling counterexamples on `L²(ℝ)` (`EuclideanSpace ℝ (Fin 1)`)
showing that Section 1 Eqs. `(locEstL2)` and `(tailEst)` in Jingxuan Zhang, *"Spectral
localization estimates for abstract linear Schrödinger equations"*, `arXiv:2409.10873v1`, cannot
hold with a linear right-hand side `C ‖ψ₀‖_{L²}` in Lean with standard axioms (see
`locEstL2_sharp` and `tailEst_sharp` in `NonlocalApplications.lean` for the sharp quadratic
`C ‖ψ₀‖_{L²}²` bounds, and `ErrataTailModel.lean` for the underlying box-kernel model):

1. **Linear-RHS failure in `(locEstL2)` (`MVENonLoc7.tex`, line 476):**
   for `d = 1`, `n = 1`, `J(z) = 1_{[-2, 2]}(z) / 2`, `K(x, y) = J(x - y)`,
   `H₀ = nonlocalPMap 0 K`, compact `X₀ = closedBall 0 1`, `c = 5 > κ`, and `t₀ = 1 / 100`, the
   evolved state `U₀(t₀) 1_{[-1, 1]}` has strictly positive mass on `[5 / 4, 3 / 2] ⊆ X₀_{c|t₀|}^c`,
   so rescaling `ψ₀ = λ 1_{[-1, 1]}` scales the left-hand side quadratically as `λ²` and beats
   `C ‖ψ₀‖ = C λ √2` for every `C > 0`.
2. **Linear-RHS failure in `(tailEst)` (`MVENonLoc7.tex`, line 487):**
   using widely separated translates of a fixed multiple `φ₀ = 20000 • 1_{[-1, 1]}` supported in a
   fixed subset `X = ⋃ k, closedBall (centerVec k) 1` and translation equivariance of `U₀(t₀)`,
   summing `N` disjoint initial profiles gives `‖ψ_N‖ = √N ‖φ₀‖` while tail interference on each
   shifted region `E_k ⊆ X_{c|t₀|}^c` stays bounded, keeping `{x ∈ X_{c|t₀|}^c | |t₀|⁻¹ ≤
   ‖U₀(t₀) ψ_N(x)‖²}` of measure `≥ N μ₀ / 2`, beating `C ‖ψ_N‖` for large `N`.

## Main declarations

* `erratum_locEstL2_not_linear`
* `erratum_tailEst_not_linear`

## Source correspondence

* `MVENonLoc7.tex`, Section 1, Eqs. `(locEstL2)` (lines 475–477) and `(tailEst)` (lines 486–490).
-/

public section

noncomputable section

namespace Papers.arxiv_2409_10873

open Complex Filter Function MeasureTheory Set Topology TauCeti
open scoped InnerProductSpace LinearPMap ENNReal NNReal ContDiff BigOperators Interval

/-! ### 1. Refutation of Linear-RHS `(locEstL2)` (`MVENonLoc7.tex`, line 476) -/

section Erratum7LocEstL2

/-- **Erratum #7a (Section 1, `MVENonLoc7.tex`, Eq. `(locEstL2)`, line 476):**
for `d = 1`, `n = 1`, `J(z) = 1_{[-2, 2]}(z) / 2`, `K(x, y) = J(x - y)`, `H₀ = nonlocalPMap 0 K`,
`X = closedBall 0 1`, and `c = 5 > κ`, every radial moment and commutator assumption of
`locEstL2_sharp` holds, yet there is no `C > 0` satisfying `|t|^1 ∫_{X_{c|t|}^c} |U₀(t) ψ₀|² ≤
C ‖ψ₀‖` linearly in `‖ψ₀‖` (rescaling `ψ₀ = λ 1_{[-1, 1]}` scales the left-hand side as `λ²`). -/
theorem erratum_locEstL2_not_linear :
    let J : EuclideanSpace ℝ (Fin 1) → ℂ :=
      fun z ↦ if |z 0| ≤ 2 then ((1 / 2 : ℝ) : ℂ) else 0
    let K : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℂ := fun x y ↦ J (x - y)
    let X : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
    let c : ℝ := 5
    (∀ m ∈ Finset.Icc 0 (1 + 1),
      Integrable (fun z : EuclideanSpace ℝ (Fin 1) ↦ ‖z‖ ^ m * ‖J z‖) volume) ∧
    (∫ z : EuclideanSpace ℝ (Fin 1), ‖z‖ * ‖J z‖ ∂volume < c) ∧
    (∃ (hK₀ : AEStronglyMeasurable (uncurry K) (volume.prod volume)) (A₀ B₀ : ℝ≥0)
      (hA₀ : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 1))), ∫⁻ y, ‖K x y‖ₑ ∂volume ≤ A₀)
      (hB₀ : ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin 1))), ∫⁻ x, ‖K x y‖ₑ ∂volume ≤ B₀),
      IsSelfAdjoint (nonlocalPMap
        (0 : Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin 1)))) K hK₀ hA₀ hB₀)) ∧
    ∀ (hK₀ : AEStronglyMeasurable (uncurry K) (volume.prod volume)) {A₀ B₀ : ℝ≥0}
      (hA₀ : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 1))), ∫⁻ y, ‖K x y‖ₑ ∂volume ≤ A₀)
      (hB₀ : ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin 1))), ∫⁻ x, ‖K x y‖ₑ ∂volume ≤ B₀)
      (hH₀ : IsSelfAdjoint (nonlocalPMap
        (0 : Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin 1)))) K hK₀ hA₀ hB₀)),
      let H₀ := nonlocalPMap
        (0 : Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin 1)))) K hK₀ hA₀ hB₀
      ∀ C : ℝ, 0 < C → ∃ (ψ₀ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1)))) (t : ℝ),
        t ≠ 0 ∧
        (∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 1))),
          x ∉ X → (ψ₀ : EuclideanSpace ℝ (Fin 1) → ℂ) x = 0) ∧
        C * ‖ψ₀‖ < |t| ^ 1 * ∫ x in exteriorSet X (c * |t|),
          ‖(LinearPMap.freePropagator H₀ hH₀ t ψ₀ :
            EuclideanSpace ℝ (Fin 1) → ℂ) x‖ ^ 2 ∂volume := by
  intro J K X c
  have hJ_eq : J = boxJ := boxJ_eq.symm
  have hK_eq : K = boxK := by dsimp only [K]; rw [hJ_eq]; exact boxK_eq.symm
  rw [hJ_eq, hK_eq]
  let H₀_box := nonlocalPMap (0 : Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin 1)))) boxK
    aestronglyMeasurable_boxK boxK_schur_row boxK_schur_col
  have hH₀_box : IsSelfAdjoint H₀_box := isSelfAdjoint_nonlocalPMap (by simp)
    aestronglyMeasurable_boxK boxK_schur_row boxK_schur_col boxK_symm
  have hκ_lt : ∫ z : EuclideanSpace ℝ (Fin 1), ‖z‖ * ‖boxJ z‖ ∂volume < c := by
    have h1 : ∫ z : EuclideanSpace ℝ (Fin 1), ‖z‖ * ‖boxJ z‖ ∂volume ≤ 4 := by
      simpa only [pow_one] using boxJ_moment_one_le
    dsimp only [c]
    linarith
  refine ⟨boxJ_moments, hκ_lt,
    ⟨aestronglyMeasurable_boxK, 2, 2, boxK_schur_row, boxK_schur_col, hH₀_box⟩,
    fun hK₀ {A₀ B₀} hA₀ hB₀ hH₀ C hC ↦ ?_⟩
  let H₀ := nonlocalPMap (0 : Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin 1)))) boxK
    hK₀ hA₀ hB₀
  have hH_eq : H₀ = H₀_box := nonlocalPMap_proof_indep _ _
  have hprop_eq : LinearPMap.freePropagator H₀ hH₀ = LinearPMap.freePropagator H₀_box hH₀_box :=
    freePropagator_eq_of_eq H₀ H₀_box hH_eq hH₀ hH₀_box
  let t₀ : ℝ := 1 / 100
  let ψ₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1))) := coordLp (-1) 1
  have hm0 : (1 / 1000000 : ℝ) <
      ∫ x in coordIcc (5 / 4) (3 / 2),
        ‖(LinearPMap.freePropagator H₀_box hH₀_box t₀ ψ₁ :
          EuclideanSpace ℝ (Fin 1) → ℂ) x‖ ^ 2 ∂volume := by
    simpa [H₀_box, hH₀_box, ψ₁, t₀] using tailWitness_lower_bound
  have hX_eq : X = coordIcc (-1) 1 := by
    dsimp only [X]
    simpa [centerVec_zero, sub_zero, zero_add] using closedBall_centerVec_eq_coordIcc 0 1
  have hsub_ext : coordIcc (5 / 4) (3 / 2) ⊆ exteriorSet X (c * |t₀|) := by
    intro x hx
    rw [mem_coordIcc_iff, Set.mem_Icc] at hx
    rw [exteriorSet_def, Set.mem_ofPred_eq]
    have hX_ne : X.Nonempty := ⟨0, Metric.mem_closedBall_self (by norm_num)⟩
    have hct : c * |t₀| < 1 / 4 := by norm_num [c, t₀]
    refine hct.trans_le ((Metric.le_infDist hX_ne).mpr fun y hy ↦ ?_)
    have hy_mem : y ∈ coordIcc (-1) 1 := hX_eq ▸ hy
    rw [mem_coordIcc_iff, Set.mem_Icc] at hy_mem
    rw [dist_eq_norm, norm_euclidOne, PiLp.sub_apply]
    calc (1 / 4 : ℝ) ≤ x 0 - y 0 := by linarith [hx.1, hy_mem.2]
      _ ≤ |x 0 - y 0| := le_abs_self _
  have hm0_ext : (1 / 1000000 : ℝ) <
      ∫ x in exteriorSet X (c * |t₀|),
        ‖(LinearPMap.freePropagator H₀_box hH₀_box t₀ ψ₁ :
          EuclideanSpace ℝ (Fin 1) → ℂ) x‖ ^ 2 ∂volume :=
    hm0.trans_le <| setIntegral_mono_set
      (Lp.memLp (LinearPMap.freePropagator H₀_box hH₀_box t₀ ψ₁)).norm.integrable_sq.integrableOn
      (.of_forall fun _ ↦ sq_nonneg _) hsub_ext.eventuallySubset
  set lam : ℝ := (100000000 * (C * ‖ψ₁‖ + 1)) + 1
  have hlam_pos : 0 < lam := by positivity
  let ψ₀ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1))) := ((lam : ℝ) : ℂ) • ψ₁
  refine ⟨ψ₀, t₀, by norm_num [t₀], ?_, ?_⟩
  · filter_upwards [coeFn_coordLp (-1) 1, Lp.coeFn_smul ((lam : ℝ) : ℂ) ψ₁] with x hx1 hxsm hnx
    have hnot : x ∉ coordIcc (-1) 1 := fun hm ↦ hnx (hX_eq.symm ▸ hm)
    have hψ₁0 : (ψ₁ : EuclideanSpace ℝ (Fin 1) → ℂ) x = 0 := by
      dsimp only [ψ₁]
      rw [hx1, Set.indicator_of_notMem hnot]
    rw [hxsm, Pi.smul_apply, smul_eq_mul, hψ₁0, mul_zero]
  · have hprop_smul : LinearPMap.freePropagator H₀ hH₀ t₀ ψ₀ =
        ((lam : ℝ) : ℂ) • LinearPMap.freePropagator H₀_box hH₀_box t₀ ψ₁ := by
      rw [hprop_eq]
      exact (LinearPMap.freePropagator H₀_box hH₀_box t₀).map_smul ((lam : ℝ) : ℂ) ψ₁
    have hint_scale :
        ∫ x in exteriorSet X (c * |t₀|),
          ‖(LinearPMap.freePropagator H₀ hH₀ t₀ ψ₀ :
            EuclideanSpace ℝ (Fin 1) → ℂ) x‖ ^ 2 ∂volume =
        lam ^ 2 * ∫ x in exteriorSet X (c * |t₀|),
          ‖(LinearPMap.freePropagator H₀_box hH₀_box t₀ ψ₁ :
            EuclideanSpace ℝ (Fin 1) → ℂ) x‖ ^ 2 ∂volume := by
      rw [← integral_const_mul]
      refine setIntegral_congr_ae (measurableSet_exteriorSet X _) ?_
      filter_upwards
        [Lp.coeFn_smul ((lam : ℝ) : ℂ) (LinearPMap.freePropagator H₀_box hH₀_box t₀ ψ₁)]
        with x hx _
      rw [hprop_smul, hx, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hlam_pos.le, mul_pow]
    have hψ₀_norm : ‖ψ₀‖ = lam * ‖ψ₁‖ := by
      simp only [ψ₀, norm_smul, Complex.norm_real, Real.norm_of_nonneg hlam_pos.le]
    have ht0 : |t₀| = (1 / 100 : ℝ) := by norm_num [t₀]
    have hlow : lam ^ 2 * (1 / 100000000 : ℝ) <
        |t₀| ^ 1 * (lam ^ 2 * ∫ x in exteriorSet X (c * |t₀|),
          ‖(LinearPMap.freePropagator H₀_box hH₀_box t₀ ψ₁ :
            EuclideanSpace ℝ (Fin 1) → ℂ) x‖ ^ 2 ∂volume) := by
      rw [pow_one, ht0]
      nlinarith [sq_pos_of_pos hlam_pos]
    have hlam_gt : 100000000 * (C * ‖ψ₁‖) < lam := by
      dsimp only [lam]; linarith
    have hcmp : C * (lam * ‖ψ₁‖) < lam ^ 2 * (1 / 100000000 : ℝ) := by
      have hmul := mul_lt_mul_of_pos_right hlam_gt hlam_pos
      nlinarith
    rw [hψ₀_norm, hint_scale]
    exact hcmp.trans hlow

end Erratum7LocEstL2

/-! ### 2. Refutation of Linear-RHS `(tailEst)` (`MVENonLoc7.tex`, line 487) -/

section Erratum7TailEst

private lemma exists_radius_tail_sq (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1))))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, 2 ≤ R ∧
      ∫ x in (coordIcc (-R) R)ᶜ, ‖(g : EuclideanSpace ℝ (Fin 1) → ℂ) x‖ ^ 2 ∂volume ≤ ε := by
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ ‖(g : EuclideanSpace ℝ (Fin 1) → ℂ) x‖ ^ 2
  have hf : Integrable f volume := (Lp.memLp g).norm.integrable_sq
  let S : ℕ → Set (EuclideanSpace ℝ (Fin 1)) :=
    fun N ↦ coordIcc (-((N + 2 : ℕ) : ℝ)) ((N + 2 : ℕ) : ℝ)
  have htend : Tendsto (fun N : ℕ ↦ ∫ x, (S N).indicator f x ∂volume) atTop
      (𝓝 (∫ x, f x ∂volume)) := by
    refine tendsto_integral_of_dominated_convergence f
      (fun N ↦ hf.aestronglyMeasurable.indicator (measurableSet_coordIcc _ _)) hf
      (fun N ↦ .of_forall fun x ↦ ?_) (.of_forall fun x ↦ ?_)
    · by_cases hmem : x ∈ S N
      · rw [Set.indicator_of_mem hmem, Real.norm_of_nonneg (sq_nonneg _)]
      · rw [Set.indicator_of_notMem hmem, norm_zero]; exact sq_nonneg _
    · obtain ⟨N₀, hN₀⟩ := exists_nat_gt |x 0|
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N₀] with N hN
      have hle : |x 0| ≤ ((N + 2 : ℕ) : ℝ) := by
        have : (N₀ : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
        have hle' : (N : ℝ) ≤ ((N + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right N 2
        linarith
      have hx_mem : x ∈ S N := mem_coordIcc_iff.mpr (abs_le.mp hle)
      rw [Set.indicator_of_mem hx_mem]
  have htend_compl : Tendsto (fun N : ℕ ↦ ∫ x in (S N)ᶜ, f x ∂volume) atTop (𝓝 0) := by
    have heq : (fun N : ℕ ↦ ∫ x in (S N)ᶜ, f x ∂volume) =
        fun N ↦ (∫ x, f x ∂volume) - ∫ x, (S N).indicator f x ∂volume := by
      ext N
      rw [integral_indicator (measurableSet_coordIcc _ _)]
      have hadd := integral_add_compl (measurableSet_coordIcc (-((N + 2 : ℕ) : ℝ))
        ((N + 2 : ℕ) : ℝ)) hf
      linarith
    rw [heq]
    simpa [sub_self] using (tendsto_const_nhds (x := ∫ x, f x ∂volume)).sub htend
  obtain ⟨N, hN⟩ := (htend_compl.eventually (Iio_mem_nhds hε)).exists
  refine ⟨((N + 2 : ℕ) : ℝ), by exact_mod_cast (by omega : 2 ≤ N + 2), ?_⟩
  exact hN.le

private lemma sum_half_pow_le_one (N : ℕ) :
    ∑ j ∈ Finset.range N, (1 / 2 : ℝ) ^ (j + 1) ≤ 1 := by
  have heq : ∀ M : ℕ, ∑ j ∈ Finset.range M, (1 / 2 : ℝ) ^ (j + 1) = 1 - (1 / 2 : ℝ) ^ M := by
    intro M
    induction M with
    | zero => simp
    | succ M ih => rw [Finset.sum_range_succ, ih]; ring
  rw [heq N]
  have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ N := by positivity
  linarith

/-- **Erratum #7b (Section 1, `MVENonLoc7.tex`, Eq. `(tailEst)`, line 487):**
for `d = 1`, `n = 1`, `J(z) = 1_{[-2, 2]}(z) / 2`, `K(x, y) = J(x - y)`, `H₀ = nonlocalPMap 0 K`,
`c = 5 > κ`, and a fixed locally finite union of unit balls `X = ⋃ k, closedBall (centerVec k) 1`,
there is no `C > 0` satisfying `volume {x ∈ X_{c|t|}^c | |t|⁻¹ ≤ |U₀(t) ψ₀(x)|²} ≤ C ‖ψ₀‖`
linearly in `‖ψ₀‖`: taking `N` widely separated compactly supported translates of a fixed initial
profile `φ₀` gives `‖ψ_N‖ = √N ‖φ₀‖` while the exterior superlevel measure grows linearly as
`N μ₀ / 2`. -/
theorem erratum_tailEst_not_linear :
    let J : EuclideanSpace ℝ (Fin 1) → ℂ :=
      fun z ↦ if |z 0| ≤ 2 then ((1 / 2 : ℝ) : ℂ) else 0
    let K : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℂ := fun x y ↦ J (x - y)
    let c : ℝ := 5
    ∃ X : Set (EuclideanSpace ℝ (Fin 1)),
      (∀ m ∈ Finset.Icc 0 (1 + 1),
        Integrable (fun z : EuclideanSpace ℝ (Fin 1) ↦ ‖z‖ ^ m * ‖J z‖) volume) ∧
      (∫ z : EuclideanSpace ℝ (Fin 1), ‖z‖ * ‖J z‖ ∂volume < c) ∧
      (∃ (hK₀ : AEStronglyMeasurable (uncurry K) (volume.prod volume)) (A₀ B₀ : ℝ≥0)
        (hA₀ : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 1))), ∫⁻ y, ‖K x y‖ₑ ∂volume ≤ A₀)
        (hB₀ : ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin 1))), ∫⁻ x, ‖K x y‖ₑ ∂volume ≤ B₀),
        IsSelfAdjoint (nonlocalPMap
          (0 : Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin 1)))) K hK₀ hA₀ hB₀)) ∧
      ∀ (hK₀ : AEStronglyMeasurable (uncurry K) (volume.prod volume)) {A₀ B₀ : ℝ≥0}
        (hA₀ : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 1))), ∫⁻ y, ‖K x y‖ₑ ∂volume ≤ A₀)
        (hB₀ : ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin 1))), ∫⁻ x, ‖K x y‖ₑ ∂volume ≤ B₀)
        (hH₀ : IsSelfAdjoint (nonlocalPMap
          (0 : Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin 1)))) K hK₀ hA₀ hB₀)),
        let H₀ := nonlocalPMap
          (0 : Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin 1)))) K hK₀ hA₀ hB₀
        ∀ C : ℝ, 0 < C → ∃ (ψ₀ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1)))) (t : ℝ),
          t ≠ 0 ∧
          (∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 1))),
            x ∉ X → (ψ₀ : EuclideanSpace ℝ (Fin 1) → ℂ) x = 0) ∧
          ENNReal.ofReal (C * ‖ψ₀‖) <
            volume {x ∈ exteriorSet X (c * |t|) |
              (|t|⁻¹) ^ 1 ≤
                ‖(LinearPMap.freePropagator H₀ hH₀ t ψ₀ :
                  EuclideanSpace ℝ (Fin 1) → ℂ) x‖ ^ 2} := by
  intro J K c
  have hJ_eq : J = boxJ := boxJ_eq.symm
  have hK_eq : K = boxK := by dsimp only [K]; rw [hJ_eq]; exact boxK_eq.symm
  rw [hJ_eq, hK_eq]
  let H₀_box := nonlocalPMap (0 : Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin 1)))) boxK
    aestronglyMeasurable_boxK boxK_schur_row boxK_schur_col
  have hH₀_box : IsSelfAdjoint H₀_box := isSelfAdjoint_nonlocalPMap (by simp)
    aestronglyMeasurable_boxK boxK_schur_row boxK_schur_col boxK_symm
  have hκ_lt : ∫ z : EuclideanSpace ℝ (Fin 1), ‖z‖ * ‖boxJ z‖ ∂volume < c := by
    have h1 : ∫ z : EuclideanSpace ℝ (Fin 1), ‖z‖ * ‖boxJ z‖ ∂volume ≤ 4 := by
      simpa only [pow_one] using boxJ_moment_one_le
    dsimp only [c]; linarith
  let t₀ : ℝ := 1 / 100
  let ψ₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1))) := coordLp (-1) 1
  let φ₀ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1))) := ((20000 : ℝ) : ℂ) • ψ₁
  let φ_t : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1))) :=
    LinearPMap.freePropagator H₀_box hH₀_box t₀ φ₀
  let S₁ : Set (EuclideanSpace ℝ (Fin 1)) := coordIcc (5 / 4) (3 / 2)
  have hS₁_meas : MeasurableSet S₁ := measurableSet_coordIcc (5 / 4) (3 / 2)
  have hφ_int_gt : (400 : ℝ) < ∫ x in S₁, ‖(φ_t : EuclideanSpace ℝ (Fin 1) → ℂ) x‖ ^ 2 ∂volume := by
    have hm0 : (1 / 1000000 : ℝ) <
        ∫ x in S₁, ‖(LinearPMap.freePropagator H₀_box hH₀_box t₀ ψ₁ :
          EuclideanSpace ℝ (Fin 1) → ℂ) x‖ ^ 2 ∂volume := by
      simpa [H₀_box, hH₀_box, ψ₁, t₀, S₁] using tailWitness_lower_bound
    have hφ_t_eq :
        φ_t = ((20000 : ℝ) : ℂ) • LinearPMap.freePropagator H₀_box hH₀_box t₀ ψ₁ := by
      simp [φ_t, φ₀, map_smul]
    have hint_eq : ∫ x in S₁, ‖(φ_t : EuclideanSpace ℝ (Fin 1) → ℂ) x‖ ^ 2 ∂volume =
        (400000000 : ℝ) * ∫ x in S₁,
          ‖(LinearPMap.freePropagator H₀_box hH₀_box t₀ ψ₁ :
            EuclideanSpace ℝ (Fin 1) → ℂ) x‖ ^ 2 ∂volume := by
      rw [← integral_const_mul]
      refine setIntegral_congr_ae hS₁_meas ?_
      filter_upwards [Lp.coeFn_smul ((20000 : ℝ) : ℂ)
        (LinearPMap.freePropagator H₀_box hH₀_box t₀ ψ₁)] with x hx _
      rw [hφ_t_eq, hx, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by norm_num), mul_pow]
      norm_num
    rw [hint_eq]; linarith
  let E₀ : Set (EuclideanSpace ℝ (Fin 1)) :=
    S₁ ∩ {x | 4 * |t₀|⁻¹ ≤ ‖(φ_t : EuclideanSpace ℝ (Fin 1) → ℂ) x‖ ^ 2}
  have hφ_meas : Measurable (fun x : EuclideanSpace ℝ (Fin 1) ↦
      ‖(φ_t : EuclideanSpace ℝ (Fin 1) → ℂ) x‖ ^ 2) :=
    ((Lp.stronglyMeasurable φ_t).measurable.norm.pow_const 2)
  have hE₀_meas : MeasurableSet E₀ := hS₁_meas.inter (measurableSet_le measurable_const hφ_meas)
  have hE₀_sub : E₀ ⊆ S₁ := Set.inter_subset_left
  have hE₀_fin : volume E₀ ≠ ⊤ :=
    ((measure_mono hE₀_sub).trans_lt (volume_coordIcc_ne_top (5 / 4) (3 / 2)).lt_top).ne
  have hE₀_pos : 0 < volume E₀ := by
    by_contra h0
    have hnull : volume E₀ = 0 := le_zero_iff.mp (not_lt.mp h0)
    have hae_le : ∀ᵐ x ∂(volume.restrict S₁),
        ‖(φ_t : EuclideanSpace ℝ (Fin 1) → ℂ) x‖ ^ 2 ≤ 4 * |t₀|⁻¹ := by
      rw [ae_restrict_iff' hS₁_meas]
      have hsub_null : volume {x | ¬ (x ∈ S₁ →
          ‖(φ_t : EuclideanSpace ℝ (Fin 1) → ℂ) x‖ ^ 2 ≤ 4 * |t₀|⁻¹)} = 0 := by
        refine measure_mono_null (fun x hx ↦ ?_) hnull
        simp only [Set.mem_ofPred_eq, not_imp, not_le] at hx
        exact ⟨hx.1, hx.2.le⟩
      exact ae_iff.mpr hsub_null
    have hupper : ∫ x in S₁, ‖(φ_t : EuclideanSpace ℝ (Fin 1) → ℂ) x‖ ^ 2 ∂volume ≤
        ∫ _ in S₁, (4 * |t₀|⁻¹ : ℝ) ∂volume :=
      setIntegral_mono_ae_restrict (Lp.memLp φ_t).norm.integrable_sq.integrableOn
        (integrableOn_const (volume_coordIcc_ne_top (5 / 4) (3 / 2)) eNorm_ne_top) hae_le
    have hconst_val : ∫ _ in S₁, (4 * |t₀|⁻¹ : ℝ) ∂volume = 100 := by
      rw [setIntegral_const, smul_eq_mul, show S₁ = coordIcc (5 / 4) (3 / 2) from rfl,
        volumeReal_coordIcc, ENNReal.toReal_ofReal (by norm_num),
        (by norm_num [t₀] : |t₀|⁻¹ = 100)]
      norm_num
    linarith
  let μ₀ : ℝ := (volume E₀).toReal
  have hμ₀_pos : 0 < μ₀ := ENNReal.toReal_pos hE₀_pos.ne' hE₀_fin
  let α : ℝ := Real.sqrt (μ₀ * |t₀|⁻¹ / 2)
  have hα_pos : 0 < α := Real.sqrt_pos.mpr (by positivity)
  have hR_spec : ∀ m : ℕ, ∃ R : ℝ, 2 ≤ R ∧
      ∫ x in (coordIcc (-R) R)ᶜ, ‖(φ_t : EuclideanSpace ℝ (Fin 1) → ℂ) x‖ ^ 2 ∂volume ≤
        α ^ 2 / 4 ^ (m + 1) :=
    fun m ↦ exists_radius_tail_sq φ_t (by positivity)
  let R : ℕ → ℝ := fun m ↦ Classical.choose (hR_spec m)
  have hR_ge (m : ℕ) : 2 ≤ R m := (Classical.choose_spec (hR_spec m)).1
  have hR_int (m : ℕ) :
      ∫ x in (coordIcc (-R m) (R m))ᶜ, ‖(φ_t : EuclideanSpace ℝ (Fin 1) → ℂ) x‖ ^ 2 ∂volume ≤
        α ^ 2 / 4 ^ (m + 1) := (Classical.choose_spec (hR_spec m)).2
  let center : ℕ → ℝ := Nat.rec 0 (fun i acc ↦ acc + R i + R (i + 1) + 10)
  have hcenter_step (i : ℕ) : center (i + 1) = center i + R i + R (i + 1) + 10 := rfl
  have hcenter_mono : Monotone center := monotone_nat_of_le_succ fun i ↦ by
    rw [hcenter_step]; linarith [hR_ge i, hR_ge (i + 1)]
  have hcenter_gap_left {j k : ℕ} (hjk : j < k) : R j + 12 ≤ center k - center j := by
    have h1 : center (j + 1) ≤ center k := hcenter_mono hjk
    have h2 : 2 ≤ R (j + 1) := hR_ge (j + 1)
    rw [hcenter_step] at h1
    linarith
  have hcenter_gap_right {j k : ℕ} (hkj : k < j) : R j + 12 ≤ center j - center k := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hkj
    have hle : center k ≤ center (k + m) := hcenter_mono (Nat.le_add_right k m)
    have hstep : center (k + m + 1) = center (k + m) + R (k + m) + R (k + m + 1) + 10 :=
      hcenter_step (k + m)
    have hm : 2 ≤ R (k + m) := hR_ge (k + m)
    rw [show k + m + 1 = k + (m + 1) by ring] at hstep
    linarith
  let X : Set (EuclideanSpace ℝ (Fin 1)) :=
    ⋃ j : ℕ, Metric.closedBall (centerVec (center j)) 1
  refine ⟨X, boxJ_moments, hκ_lt,
    ⟨aestronglyMeasurable_boxK, 2, 2, boxK_schur_row, boxK_schur_col, hH₀_box⟩,
    fun hK₀ {A₀ B₀} hA₀ hB₀ hH₀ C hC ↦ ?_⟩
  let H₀ := nonlocalPMap (0 : Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin 1)))) boxK
    hK₀ hA₀ hB₀
  have hH_eq : H₀ = H₀_box := nonlocalPMap_proof_indep _ _
  have hprop_eq : LinearPMap.freePropagator H₀ hH₀ = LinearPMap.freePropagator H₀_box hH₀_box :=
    freePropagator_eq_of_eq H₀ H₀_box hH_eq hH₀ hH₀_box
  let E : ℕ → Set (EuclideanSpace ℝ (Fin 1)) :=
    fun k ↦ (fun x ↦ x - centerVec (center k)) ⁻¹' E₀
  have hE_meas (k : ℕ) : MeasurableSet (E k) :=
    hE₀_meas.preimage (continuous_id.sub continuous_const).measurable
  have hE_vol (k : ℕ) : volume (E k) = volume E₀ := by
    have heq : E k = (fun x ↦ x + (-centerVec (center k))) ⁻¹' E₀ := by
      ext x; simp [E, sub_eq_add_neg]
    rw [heq]
    exact (measurePreserving_add_right (volume : Measure (EuclideanSpace ℝ (Fin 1)))
      (-centerVec (center k))).measure_preimage hE₀_meas.nullMeasurableSet
  have hE_volReal (k : ℕ) : (volume : Measure (EuclideanSpace ℝ (Fin 1))).real (E k) = μ₀ := by
    rw [Measure.real_def, hE_vol]
  have hE_fin (k : ℕ) : volume (E k) ≠ ⊤ := by rw [hE_vol]; exact hE₀_fin
  have hE_x_range {k : ℕ} {x : EuclideanSpace ℝ (Fin 1)} (hx : x ∈ E k) :
      center k + 5 / 4 ≤ x 0 ∧ x 0 ≤ center k + 3 / 2 := by
    have hx' := hE₀_sub hx
    rw [mem_coordIcc_iff] at hx'
    simp only [PiLp.sub_apply, centerVec_apply, Set.mem_Icc] at hx'
    exact ⟨by linarith [hx'.1], by linarith [hx'.2]⟩
  have hE_disj : Pairwise fun j k ↦ Disjoint (E j) (E k) := by
    intro j k hjk
    rw [Set.disjoint_left]
    intro x hxj hxk
    rcases lt_or_gt_of_ne hjk with hlt | hgt
    · have hg := hcenter_gap_left hlt
      have h1 := hE_x_range hxj
      have h2 := hE_x_range hxk
      linarith [hR_ge j]
    · have hg := hcenter_gap_right hgt
      have h1 := hE_x_range hxj
      have h2 := hE_x_range hxk
      linarith [hR_ge j]
  have hE_ext {k : ℕ} {x : EuclideanSpace ℝ (Fin 1)} (hx : x ∈ E k) :
      x ∈ exteriorSet X (c * |t₀|) := by
    rw [exteriorSet_def, Set.mem_ofPred_eq]
    have hX_ne : X.Nonempty := ⟨centerVec (center 0),
      Set.mem_iUnion.mpr ⟨0, Metric.mem_closedBall_self (by norm_num)⟩⟩
    have hct : c * |t₀| < 1 / 4 := by norm_num [c, t₀]
    refine hct.trans_le ((Metric.le_infDist hX_ne).mpr fun y hy ↦ ?_)
    obtain ⟨j, hyj⟩ := Set.mem_iUnion.mp hy
    rw [closedBall_centerVec_eq_coordIcc (center j), mem_coordIcc_iff, Set.mem_Icc] at hyj
    have hxr := hE_x_range hx
    rw [dist_eq_norm, norm_euclidOne, PiLp.sub_apply]
    rcases eq_or_ne j k with rfl | hjk
    · calc (1 / 4 : ℝ) ≤ x 0 - y 0 := by linarith [hxr.1, hyj.2]
        _ ≤ |x 0 - y 0| := le_abs_self _
    · rcases lt_or_gt_of_ne hjk with hlt | hgt
      · have hg := hcenter_gap_left hlt
        calc (1 / 4 : ℝ) ≤ x 0 - y 0 := by linarith [hxr.1, hyj.2, hR_ge j]
          _ ≤ |x 0 - y 0| := le_abs_self _
      · have hg := hcenter_gap_right hgt
        calc (1 / 4 : ℝ) ≤ y 0 - x 0 := by linarith [hxr.2, hyj.1, hR_ge j]
          _ = -(x 0 - y 0) := by ring
          _ ≤ |x 0 - y 0| := neg_le_abs _
  let N : ℕ := Nat.ceil ((2 * C * ‖φ₀‖ / μ₀) ^ 2) + 1
  have hN_pos : 0 < N := Nat.succ_pos _
  let tr : ℕ → Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1))) :=
    fun j ↦ Measure.translateLp volume 2 (-centerVec (center j)) φ₀
  let ψ_N : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1))) :=
    ∑ j ∈ Finset.range N, tr j
  have htr_supp (j : ℕ) :
      ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 1))),
        x ∉ Metric.closedBall (centerVec (center j)) 1 →
          (tr j : EuclideanSpace ℝ (Fin 1) → ℂ) x = 0 := by
    have hφ₀_supp : ∀ᵐ u ∂(volume : Measure (EuclideanSpace ℝ (Fin 1))),
        u ∉ coordIcc (-1) 1 → (φ₀ : EuclideanSpace ℝ (Fin 1) → ℂ) u = 0 := by
      filter_upwards [Lp.coeFn_smul ((20000 : ℝ) : ℂ) ψ₁, coeFn_coordLp (-1) 1] with
        u hsm h1 hnu
      rw [hsm, Pi.smul_apply, smul_eq_mul, show (ψ₁ : _ → ℂ) u = _ from h1,
        Set.indicator_of_notMem hnu, mul_zero]
    have hcomp' : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 1))),
        x + (-centerVec (center j)) ∉ coordIcc (-1) 1 →
          (φ₀ : EuclideanSpace ℝ (Fin 1) → ℂ) (x + (-centerVec (center j))) = 0 :=
      (measurePreserving_add_right (volume : Measure (EuclideanSpace ℝ (Fin 1)))
        (-centerVec (center j))).quasiMeasurePreserving.tendsto_ae.eventually hφ₀_supp
    filter_upwards [Measure.coeFn_translateLp (-centerVec (center j)) φ₀, hcomp'] with
      x hx hsupp hx_not
    rw [hx, Function.comp_apply]
    refine hsupp fun hm ↦ hx_not ?_
    rw [closedBall_centerVec_eq_coordIcc (center j), mem_coordIcc_iff, Set.mem_Icc]
    rw [mem_coordIcc_iff, Set.mem_Icc] at hm
    simp only [PiLp.add_apply, PiLp.neg_apply, centerVec_apply] at hm
    exact ⟨by linarith [hm.1], by linarith [hm.2]⟩
  have hcoe_sum : ∀ (s : Finset ℕ) (f : ℕ → Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1)))),
      ⇑(∑ j ∈ s, f j) =ᵐ[volume] fun x ↦ ∑ j ∈ s, (f j : EuclideanSpace ℝ (Fin 1) → ℂ) x := by
    intro s f
    classical
    induction s using Finset.induction with
    | empty =>
      filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1)))] with x hx
      simp
    | @insert a s' ha ih =>
      filter_upwards [Lp.coeFn_add (f a) (∑ j ∈ s', f j), ih] with x hadd hih
      rw [Finset.sum_insert ha, Finset.sum_insert ha, hadd, Pi.add_apply, hih]
  have hψ_supp : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin 1))),
      x ∉ X → (ψ_N : EuclideanSpace ℝ (Fin 1) → ℂ) x = 0 := by
    filter_upwards [hcoe_sum (Finset.range N) tr, ae_all_iff.mpr htr_supp] with x hx_sum hall hnx
    rw [hx_sum]
    refine Finset.sum_eq_zero fun j _ ↦ hall j fun hj ↦ hnx (Set.mem_iUnion.mpr ⟨j, hj⟩)
  have htr_orth : ∀ j k : ℕ, j ≠ k → ⟪tr j, tr k⟫_ℂ = 0 := by
    intro j k hjk
    rw [L2.inner_def]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [htr_supp j, htr_supp k] with x hxj hxk
    rw [Pi.zero_apply]
    by_cases hm : x ∈ Metric.closedBall (centerVec (center j)) 1
    · have hnot : x ∉ Metric.closedBall (centerVec (center k)) 1 := by
        rw [closedBall_centerVec_eq_coordIcc (center j), mem_coordIcc_iff, Set.mem_Icc] at hm
        rw [closedBall_centerVec_eq_coordIcc (center k), mem_coordIcc_iff, Set.mem_Icc]
        intro hmk
        rcases lt_or_gt_of_ne hjk with hlt | hgt
        · have hg := hcenter_gap_left hlt
          linarith [hm.2, hmk.1, hR_ge j]
        · have hg := hcenter_gap_right hgt
          linarith [hm.1, hmk.2, hR_ge j]
      rw [hxk hnot, inner_zero_right]
    · rw [hxj hm, inner_zero_left]
  have hψ_norm : ‖ψ_N‖ = Real.sqrt (N : ℝ) * ‖φ₀‖ := by
    have hsq : ((‖ψ_N‖ ^ 2 : ℝ) : ℂ) = (((N : ℝ) * ‖φ₀‖ ^ 2 : ℝ) : ℂ) := by
      calc ((‖ψ_N‖ ^ 2 : ℝ) : ℂ)
          = ⟪ψ_N, ψ_N⟫_ℂ := by simp [inner_self_eq_norm_sq_to_K]
        _ = ∑ j ∈ Finset.range N, ⟪tr j, ψ_N⟫_ℂ := sum_inner _ _ _
        _ = ∑ j ∈ Finset.range N, ∑ k ∈ Finset.range N, ⟪tr j, tr k⟫_ℂ := by
            congr 1; ext j; exact inner_sum _ _ _
        _ = ∑ j ∈ Finset.range N, ⟪tr j, tr j⟫_ℂ := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            rw [Finset.sum_eq_single j (fun k _ hkj ↦ htr_orth j k (Ne.symm hkj))
              (fun hnj ↦ absurd hj hnj)]
        _ = ∑ _ ∈ Finset.range N, ((‖φ₀‖ ^ 2 : ℝ) : ℂ) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have hnt : ‖tr j‖ = ‖φ₀‖ :=
              (Measure.translateLp volume 2 (-centerVec (center j))).norm_map φ₀
            simp [inner_self_eq_norm_sq_to_K, hnt]
        _ = (((N : ℝ) * ‖φ₀‖ ^ 2 : ℝ) : ℂ) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Complex.ofReal_mul,
              Complex.ofReal_natCast, Complex.ofReal_pow]
    have hsq_r : ‖ψ_N‖ ^ 2 = (Real.sqrt (N : ℝ) * ‖φ₀‖) ^ 2 := by
      have h1 := Complex.ofReal_injective hsq
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
      exact h1
    have h_eq := congrArg Real.sqrt hsq_r
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at h_eq
  let tr_t : ℕ → Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1))) :=
    fun j ↦ Measure.translateLp volume 2 (-centerVec (center j)) φ_t
  let ψ_t : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1))) :=
    LinearPMap.freePropagator H₀_box hH₀_box t₀ ψ_N
  have hψ_t_eq : ψ_t = ∑ j ∈ Finset.range N, tr_t j := by
    simp only [ψ_t, ψ_N, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simpa [tr, tr_t, φ_t, H₀_box, hH₀_box] using
      freePropagator_translateLp t₀ (-centerVec (center j)) φ₀
  let B : ℕ → Set (EuclideanSpace ℝ (Fin 1)) := fun k ↦
    E k ∩ {x | (|t₀|⁻¹) ^ 1 ≤ ‖(ψ_t : EuclideanSpace ℝ (Fin 1) → ℂ) x‖ ^ 2}
  have hB_meas (k : ℕ) : MeasurableSet (B k) :=
    (hE_meas k).inter (measurableSet_le measurable_const
      ((Lp.stronglyMeasurable ψ_t).measurable.norm.pow_const 2))
  have hB_vol (k : ℕ) (hk : k ∈ Finset.range N) : ENNReal.ofReal (μ₀ / 2) ≤ volume (B k) := by
    let err : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1))) :=
      ∑ j ∈ (Finset.range N).erase k, tr_t j
    have herr_sq : ∫ x in E k, ‖(err : EuclideanSpace ℝ (Fin 1) → ℂ) x‖ ^ 2 ∂volume ≤ α ^ 2 := by
      have hcut_norm : ‖cutLp (E k) (hE_meas k) err‖ ≤ α := by
        calc ‖cutLp (E k) (hE_meas k) err‖
            = ‖∑ j ∈ (Finset.range N).erase k, cutLp (E k) (hE_meas k) (tr_t j)‖ := by
              dsimp only [err]; rw [cutLp_sum]
          _ ≤ ∑ j ∈ (Finset.range N).erase k, ‖cutLp (E k) (hE_meas k) (tr_t j)‖ :=
              norm_sum_le _ _
          _ ≤ ∑ j ∈ (Finset.range N).erase k, α * (1 / 2 : ℝ) ^ (j + 1) := by
              refine Finset.sum_le_sum fun j hj ↦ ?_
              have hjk : j ≠ k := (Finset.mem_erase.mp hj).1
              have hterm_sq : ‖cutLp (E k) (hE_meas k) (tr_t j)‖ ^ 2 ≤ α ^ 2 / 4 ^ (j + 1) := by
                rw [norm_cutLp]
                have hcongr : ∫ x in E k, ‖(tr_t j : EuclideanSpace ℝ (Fin 1) → ℂ) x‖ ^ 2 ∂volume =
                    ∫ x, (E k).indicator (fun w ↦
                      ‖(φ_t : EuclideanSpace ℝ (Fin 1) → ℂ) (w + -centerVec (center j))‖ ^ 2) x
                      ∂volume := by
                  rw [integral_indicator (hE_meas k)]
                  refine setIntegral_congr_ae (hE_meas k) ?_
                  filter_upwards [Measure.coeFn_translateLp (-centerVec (center j)) φ_t] with
                    x hx _
                  rw [hx, Function.comp_apply]
                have hind_shift :
                    (fun u : EuclideanSpace ℝ (Fin 1) ↦
                      (E k).indicator (fun w ↦
                        ‖(φ_t : EuclideanSpace ℝ (Fin 1) → ℂ) (w + -centerVec (center j))‖ ^ 2)
                        (u + centerVec (center j))) =
                    ((fun u ↦ u + centerVec (center j)) ⁻¹' (E k)).indicator
                      fun u ↦ ‖(φ_t : EuclideanSpace ℝ (Fin 1) → ℂ) u‖ ^ 2 := by
                  ext u
                  by_cases hu : u ∈ (fun u ↦ u + centerVec (center j)) ⁻¹' (E k)
                  · have hu' : u + centerVec (center j) ∈ E k := hu
                    simp [Set.indicator_of_mem hu, Set.indicator_of_mem hu']
                  · have hu' : u + centerVec (center j) ∉ E k := hu
                    simp [Set.indicator_of_notMem hu, Set.indicator_of_notMem hu']
                have hshift : ∫ x in E k, ‖(tr_t j : EuclideanSpace ℝ (Fin 1) → ℂ) x‖ ^ 2 ∂volume =
                    ∫ u in (fun u ↦ u + centerVec (center j)) ⁻¹' (E k),
                      ‖(φ_t : EuclideanSpace ℝ (Fin 1) → ℂ) u‖ ^ 2 ∂volume := by
                  rw [hcongr, ← integral_add_right_eq_self _ (centerVec (center j)), hind_shift]
                  exact integral_indicator
                    ((hE_meas k).preimage (continuous_add_const (centerVec (center j))).measurable)
                have hsub_compl : (fun u ↦ u + centerVec (center j)) ⁻¹' (E k) ⊆
                    (coordIcc (-R j) (R j))ᶜ := by
                  intro u hu hm
                  have hx_range := hE_x_range hu
                  simp only [PiLp.add_apply, centerVec_apply] at hx_range
                  rw [mem_coordIcc_iff, Set.mem_Icc] at hm
                  rcases lt_or_gt_of_ne hjk with hlt | hgt
                  · have hg := hcenter_gap_left hlt; linarith [hx_range.1, hm.2]
                  · have hg := hcenter_gap_right hgt; linarith [hx_range.2, hm.1]
                rw [hshift]
                exact (setIntegral_mono_set (Lp.memLp φ_t).norm.integrable_sq.integrableOn
                  (.of_forall fun _ ↦ sq_nonneg _) hsub_compl.eventuallySubset).trans (hR_int j)
              have hsqrt_le := Real.sqrt_le_sqrt hterm_sq
              have hpow4 : (4 : ℝ) ^ (j + 1) = ((2 : ℝ) ^ (j + 1)) ^ 2 := by
                rw [← pow_mul, mul_comm (j + 1) 2, pow_mul]; norm_num
              rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_div (sq_nonneg α),
                Real.sqrt_sq hα_pos.le, hpow4, Real.sqrt_sq (by positivity)] at hsqrt_le
              simpa [div_eq_mul_inv, one_div, inv_pow] using hsqrt_le
          _ ≤ ∑ j ∈ Finset.range N, α * (1 / 2 : ℝ) ^ (j + 1) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ ↦ by
                positivity
          _ = α * ∑ j ∈ Finset.range N, (1 / 2 : ℝ) ^ (j + 1) := (Finset.mul_sum _ _ _).symm
          _ ≤ α * 1 := mul_le_mul_of_nonneg_left (sum_half_pow_le_one N) hα_pos.le
          _ = α := mul_one α
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hcut_norm 2
      rwa [norm_cutLp] at hsq
    let A_k : Set (EuclideanSpace ℝ (Fin 1)) := E k \ B k
    have hA_meas : MeasurableSet A_k := (hE_meas k).diff (hB_meas k)
    have hA_sub : A_k ⊆ E k := Set.sdiff_subset
    have hsplit_sum : ψ_t = tr_t k + err := by
      rw [hψ_t_eq, ← Finset.add_sum_erase _ _ hk]
    have hae_A : ∀ᵐ x ∂(volume.restrict A_k),
        |t₀|⁻¹ ≤ ‖(err : EuclideanSpace ℝ (Fin 1) → ℂ) x‖ ^ 2 := by
      rw [ae_restrict_iff' hA_meas]
      filter_upwards [Lp.coeFn_add (tr_t k) err,
        Measure.coeFn_translateLp (-centerVec (center k)) φ_t] with x hx_add hx_tr hxA
      have hxE : x ∈ E k := hA_sub hxA
      have hx_notB : x ∉ B k := hxA.2
      have hlt_sq : ‖(ψ_t : EuclideanSpace ℝ (Fin 1) → ℂ) x‖ ^ 2 < |t₀|⁻¹ := by
        by_contra hge
        exact hx_notB ⟨hxE, by simpa using not_lt.mp hge⟩
      have hlt_norm : ‖(ψ_t : EuclideanSpace ℝ (Fin 1) → ℂ) x‖ < Real.sqrt |t₀|⁻¹ := by
        have := Real.sqrt_lt_sqrt (sq_nonneg _) hlt_sq
        rwa [Real.sqrt_sq (norm_nonneg _)] at this
      have hxE₀ : x + -centerVec (center k) ∈ E₀ := by
        simpa [E, sub_eq_add_neg] using hxE
      have htr_sq : 4 * |t₀|⁻¹ ≤ ‖(tr_t k : EuclideanSpace ℝ (Fin 1) → ℂ) x‖ ^ 2 := by
        rw [hx_tr, Function.comp_apply]
        exact hxE₀.2
      have htr_norm : 2 * Real.sqrt |t₀|⁻¹ ≤ ‖(tr_t k : EuclideanSpace ℝ (Fin 1) → ℂ) x‖ := by
        have := Real.sqrt_le_sqrt htr_sq
        have hsqrt4 : Real.sqrt 4 = 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (by norm_num), hsqrt4] at this
        exact this
      have hψx : (ψ_t : EuclideanSpace ℝ (Fin 1) → ℂ) x =
          (tr_t k : EuclideanSpace ℝ (Fin 1) → ℂ) x + (err : EuclideanSpace ℝ (Fin 1) → ℂ) x := by
        rw [hsplit_sum, hx_add, Pi.add_apply]
      have htri : ‖(tr_t k : EuclideanSpace ℝ (Fin 1) → ℂ) x‖ ≤
          ‖(ψ_t : EuclideanSpace ℝ (Fin 1) → ℂ) x‖ + ‖(err : EuclideanSpace ℝ (Fin 1) → ℂ) x‖ := by
        calc ‖(tr_t k : EuclideanSpace ℝ (Fin 1) → ℂ) x‖
            = ‖(ψ_t : EuclideanSpace ℝ (Fin 1) → ℂ) x -
                (err : EuclideanSpace ℝ (Fin 1) → ℂ) x‖ := by
              rw [hψx, add_sub_cancel_right]
          _ ≤ ‖(ψ_t : EuclideanSpace ℝ (Fin 1) → ℂ) x‖ +
              ‖(err : EuclideanSpace ℝ (Fin 1) → ℂ) x‖ := norm_sub_le _ _
      have herr_ge : Real.sqrt |t₀|⁻¹ ≤ ‖(err : EuclideanSpace ℝ (Fin 1) → ℂ) x‖ := by linarith
      have herr_sq := pow_le_pow_left₀ (Real.sqrt_nonneg _) herr_ge 2
      rwa [Real.sq_sqrt (by positivity)] at herr_sq
    have hA_fin : volume A_k ≠ ⊤ := ((measure_mono hA_sub).trans_lt (hE_fin k).lt_top).ne
    have hA_int_bd : |t₀|⁻¹ * (volume : Measure (EuclideanSpace ℝ (Fin 1))).real A_k ≤
        μ₀ * |t₀|⁻¹ / 2 := by
      have hconst : ∫ _ in A_k, (|t₀|⁻¹ : ℝ) ∂volume =
          |t₀|⁻¹ * (volume : Measure (EuclideanSpace ℝ (Fin 1))).real A_k := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
      calc |t₀|⁻¹ * (volume : Measure (EuclideanSpace ℝ (Fin 1))).real A_k
          = ∫ _ in A_k, (|t₀|⁻¹ : ℝ) ∂volume := hconst.symm
        _ ≤ ∫ x in A_k, ‖(err : EuclideanSpace ℝ (Fin 1) → ℂ) x‖ ^ 2 ∂volume :=
            setIntegral_mono_ae_restrict (integrableOn_const hA_fin eNorm_ne_top)
              (Lp.memLp err).norm.integrable_sq.integrableOn hae_A
        _ ≤ ∫ x in E k, ‖(err : EuclideanSpace ℝ (Fin 1) → ℂ) x‖ ^ 2 ∂volume :=
            setIntegral_mono_set (Lp.memLp err).norm.integrable_sq.integrableOn
              (.of_forall fun _ ↦ sq_nonneg _) hA_sub.eventuallySubset
        _ ≤ α ^ 2 := herr_sq
        _ = μ₀ * |t₀|⁻¹ / 2 := by
            dsimp only [α]; exact Real.sq_sqrt (by positivity)
    have hA_real_le : (volume : Measure (EuclideanSpace ℝ (Fin 1))).real A_k ≤ μ₀ / 2 := by
      have ht_pos : (0 : ℝ) < |t₀|⁻¹ := by norm_num [t₀]
      nlinarith
    have hB_fin : volume (B k) ≠ ⊤ :=
      ((measure_mono (Set.inter_subset_left : B k ⊆ E k)).trans_lt (hE_fin k).lt_top).ne
    have hdiff_real : (volume : Measure (EuclideanSpace ℝ (Fin 1))).real A_k =
        (volume : Measure (EuclideanSpace ℝ (Fin 1))).real (E k) -
          (volume : Measure (EuclideanSpace ℝ (Fin 1))).real (B k) := by
      dsimp only [A_k]
      rw [Measure.real_def, Measure.real_def, Measure.real_def,
        measure_sdiff Set.inter_subset_left (hB_meas k).nullMeasurableSet hB_fin,
        ENNReal.toReal_sub_of_le (measure_mono Set.inter_subset_left) (hE_fin k)]
    have hB_real_ge : μ₀ / 2 ≤ (volume : Measure (EuclideanSpace ℝ (Fin 1))).real (B k) := by
      linarith [hE_volReal k]
    calc ENNReal.ofReal (μ₀ / 2)
        ≤ ENNReal.ofReal ((volume : Measure (EuclideanSpace ℝ (Fin 1))).real (B k)) :=
          ENNReal.ofReal_le_ofReal hB_real_ge
      _ = volume (B k) := by
          rw [Measure.real_def, ENNReal.ofReal_toReal hB_fin]
  refine ⟨ψ_N, t₀, by norm_num [t₀], hψ_supp, ?_⟩
  let Tail : Set (EuclideanSpace ℝ (Fin 1)) :=
    {x ∈ exteriorSet X (c * |t₀|) |
      (|t₀|⁻¹) ^ 1 ≤ ‖(ψ_t : EuclideanSpace ℝ (Fin 1) → ℂ) x‖ ^ 2}
  have hU_sub : (⋃ k ∈ Finset.range N, B k) ⊆ Tail := by
    intro x hx
    obtain ⟨k, _, hxk⟩ := Set.mem_iUnion₂.mp hx
    exact ⟨hE_ext hxk.1, hxk.2⟩
  have hB_disj : (↑(Finset.range N) : Set ℕ).PairwiseDisjoint B := fun j _ k _ hjk ↦
    (hE_disj hjk).mono Set.inter_subset_left Set.inter_subset_left
  have hvol_ge : (N : ℝ≥0∞) * ENNReal.ofReal (μ₀ / 2) ≤ volume Tail := by
    calc (N : ℝ≥0∞) * ENNReal.ofReal (μ₀ / 2)
        = ∑ _ ∈ Finset.range N, ENNReal.ofReal (μ₀ / 2) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ k ∈ Finset.range N, volume (B k) :=
          Finset.sum_le_sum fun k hk ↦ hB_vol k hk
      _ = volume (⋃ k ∈ Finset.range N, B k) :=
          (measure_biUnion_finset hB_disj fun k _ ↦ hB_meas k).symm
      _ ≤ volume Tail := measure_mono hU_sub
  have hN_gt : (2 * C * ‖φ₀‖ / μ₀) ^ 2 < (N : ℝ) := by
    have hceil : (2 * C * ‖φ₀‖ / μ₀) ^ 2 ≤ (Nat.ceil ((2 * C * ‖φ₀‖ / μ₀) ^ 2) : ℝ) :=
      Nat.le_ceil _
    have hN_eq : (N : ℝ) = (Nat.ceil ((2 * C * ‖φ₀‖ / μ₀) ^ 2) : ℝ) + 1 := by
      dsimp only [N]; push_cast; ring
    linarith
  have hsqrt_gt : 2 * C * ‖φ₀‖ / μ₀ < Real.sqrt (N : ℝ) := by
    have h1 := Real.sqrt_lt_sqrt (sq_nonneg _) hN_gt
    rwa [Real.sqrt_sq (by positivity)] at h1
  have hlin_lt : C * ‖ψ_N‖ < (N : ℝ) * (μ₀ / 2) := by
    rw [hψ_norm]
    have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN_pos)
    have hmul : 2 * C * ‖φ₀‖ < Real.sqrt (N : ℝ) * μ₀ := (div_lt_iff₀ hμ₀_pos).mp hsqrt_gt
    have hmul2 :
        2 * C * (Real.sqrt (N : ℝ) * ‖φ₀‖) < Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) * μ₀ := by
      nlinarith
    rw [Real.mul_self_sqrt (Nat.cast_nonneg N)] at hmul2
    linarith
  have henn_lt : ENNReal.ofReal (C * ‖ψ_N‖) < (N : ℝ≥0∞) * ENNReal.ofReal (μ₀ / 2) := by
    calc ENNReal.ofReal (C * ‖ψ_N‖)
        < ENNReal.ofReal ((N : ℝ) * (μ₀ / 2)) :=
          ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr hlin_lt
      _ = ENNReal.ofReal (N • (μ₀ / 2)) := by rw [nsmul_eq_mul]
      _ = (N : ℝ≥0∞) * ENNReal.ofReal (μ₀ / 2) := by
          rw [ENNReal.ofReal_nsmul, nsmul_eq_mul]
  have hgoal_eq :
      LinearPMap.freePropagator
        (nonlocalPMap (0 : Lp ℂ ∞ (volume : Measure (EuclideanSpace ℝ (Fin 1)))) boxK
          hK₀ hA₀ hB₀)
        hH₀ t₀ ψ_N = ψ_t := by
    change LinearPMap.freePropagator H₀ hH₀ t₀ ψ_N = _
    rw [hprop_eq]
  dsimp only [Tail] at hvol_ge
  rw [← hgoal_eq] at hvol_ge
  exact henn_lt.trans_le hvol_ge

end Erratum7TailEst

end Papers.arxiv_2409_10873

end
