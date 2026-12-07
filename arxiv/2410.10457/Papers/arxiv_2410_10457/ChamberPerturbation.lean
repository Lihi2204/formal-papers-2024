module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minh-Thang Do, Hoang-Long Ngo, Dai Taguchi,
   "Strong solution and approximation of time-dependent radial Dunkl processes with
   multiplicative noise", arXiv:2410.10457 (v1), https://arxiv.org/abs/2410.10457. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_10457.ChamberProjection
public import Papers.arxiv_2410_10457.ThetaSchemeTheorem

import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
import PaperLib.Probability.StochasticCalculus.ItoIntegral.DoobMaximal
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.MultiIto
import PaperLib.Probability.StochasticIntegration.Elementary

/-!
# Truncated $\theta$-Scheme Measurability, $L^2$, and Projection Perturbation (`arXiv:2410.10457`)

This module establishes adaptedness, $L^2(P)$ integrability, and the uniform $O(n^{-1/2})$
$L^2$-supremum perturbation bound comparing the truncated $\theta$-scheme for the chamber-projected
coefficients `(bProj, sigmaProj)` against that for `(b, σ)` under `Assump1` alone.
-/

open scoped ENNReal NNReal InnerProductSpace RealInnerProductSpace Topology
open MeasureTheory ProbabilityTheory Filter Set Finset EuclideanRootSystem
  TauCeti TauCeti.Finance TauCeti.Probability

namespace Papers.arxiv_2410_10457

public section

variable {d r : ℕ}

private lemma memLp_brownianIncr {Ω : Type*} [MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {P : Measure Ω}
    {B : Fin r → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω)) (T : ℝ≥0) (n ℓ : ℕ) :
    MemLp (brownianIncr B T n ℓ) 2 P := by
  have := hB.isProbabilityMeasure
  have hcoord (j : Fin r) : MemLp (fun ω ↦ (brownianIncr B T n ℓ ω).ofLp j) 2 P := by
    have hW := hB.coord_isFilteredPreBrownianReal j
    have h1 := hW.memLp_itoIntegral (hc j)
      ((brownianIntegrable_const_iff (P := P)).mpr ⟨stronglyMeasurable_const, memLp_const (1 : ℝ)⟩)
    have heq : (fun ω ↦ (brownianIncr B T n ℓ ω).ofLp j) =
        fun ω ↦ B j (gridTime T n (ℓ + 1)) ω - B j (gridTime T n ℓ) ω :=
      funext fun ω ↦ brownianIncr_ofLp B T n ℓ ω j
    rw [heq]
    exact ((h1 _).ae_eq ((hW.itoIntegral_one_indist (hc j)).ae_eq_eval _)).sub
      ((h1 _).ae_eq ((hW.itoIntegral_one_indist (hc j)).ae_eq_eval _))
  have hasm : AEStronglyMeasurable (brownianIncr B T n ℓ) P :=
    ((PiLp.continuous_toLp 2 (fun _ : Fin r ↦ ℝ)).measurable.comp_aemeasurable
      (AEMeasurable.of_eval fun j ↦
        (hcoord j).aestronglyMeasurable.aemeasurable)).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hasm,
    show (fun ω ↦ ‖brownianIncr B T n ℓ ω‖ ^ 2) = fun ω ↦ ∑ j : Fin r,
      (brownianIncr B T n ℓ ω).ofLp j ^ 2 from funext fun ω ↦ by
        rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]]
  exact integrable_finsetSum Finset.univ fun j _ ↦ (hcoord j).integrable_sq

private lemma memLp_two_toLp_of_coord {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Fin d → Ω → ℝ} (hf : ∀ i, MemLp (f i) 2 P) :
    MemLp (fun ω ↦ WithLp.toLp 2 fun i : Fin d ↦ f i ω) 2 P := by
  have hasm : AEStronglyMeasurable (fun ω ↦ WithLp.toLp 2 fun i : Fin d ↦ f i ω) P :=
    ((PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable.comp_aemeasurable
      (AEMeasurable.of_eval fun i ↦
        (hf i).aestronglyMeasurable.aemeasurable)).aestronglyMeasurable
  rw [memLp_two_iff_integrable_sq_norm hasm,
    show (fun ω ↦ ‖WithLp.toLp 2 fun i : Fin d ↦ f i ω‖ ^ 2) = fun ω ↦ ∑ i : Fin d, f i ω ^ 2 from
      funext fun ω ↦ by rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]]
  exact integrable_finsetSum Finset.univ fun i _ ↦ (hf i).integrable_sq

private lemma discrete_gronwall_sum_exp {n : ℕ} {u : ℕ → ℝ} {A B : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hrec : ∀ m ≤ n, u m ≤ A + B * ∑ i ∈ Finset.range m, u i) :
    ∀ m ≤ n, u m ≤ A * Real.exp (B * (m : ℝ)) := by
  have hpow : ∀ m ≤ n, u m ≤ A * (1 + B) ^ m ∧
      A + B * ∑ i ∈ Finset.range m, u i ≤ A * (1 + B) ^ m := by
    intro m; induction m with
    | zero =>
      intro _; simp only [Finset.range_zero, Finset.sum_empty, mul_zero, add_zero, pow_zero,
        mul_one]
      exact ⟨by simpa using hrec 0 (Nat.zero_le n), le_rfl⟩
    | succ k ih =>
      intro hk
      obtain ⟨huk, _⟩ := ih (Nat.le_of_succ_le hk)
      have hsum : A + B * ∑ i ∈ Finset.range (k + 1), u i ≤ A * (1 + B) ^ (k + 1) := by
        rw [Finset.sum_range_succ, mul_add, ← add_assoc, pow_succ]
        nlinarith [mul_le_mul_of_nonneg_left huk hB]
      exact ⟨(hrec (k + 1) hk).trans hsum, hsum⟩
  intro m hm
  have h1 : (1 + B) ^ m ≤ (Real.exp B) ^ m :=
    pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp B]) m
  rw [← Real.exp_nat_mul, mul_comm (m : ℝ) B] at h1
  exact (hpow m hm).1.trans (mul_le_mul_of_nonneg_left h1 hA)

private lemma integral_mul_itoIntegral_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {s t : ℝ≥0} (hst : s ≤ t) {Z : Ω → ℝ} {H : ℝ≥0 → Ω → ℝ}
    (hZ_sm : StronglyMeasurable[ℱ s] Z) (hZ_lp : MemLp Z 2 P)
    (hH_bi : BrownianIntegrable ℱ P H) (hH_zero : ∀ u ω, u ≤ s → H u ω = 0) :
    ∫ ω, Z ω * hW.itoIntegral H t ω ∂P = 0 := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hMt_lp := hW.memLp_itoIntegral hc hH_bi t
  have hZM := hZ_lp.integrable_mul hMt_lp
  have hce : P[Z * hW.itoIntegral H t | ℱ s] =ᵐ[P] 0 := by
    have h1 := condExp_mul_of_stronglyMeasurable_left hZ_sm hZM (hMt_lp.integrable one_le_two)
    have h2 := (hW.martingale_itoIntegral hc hH_bi).condExp_ae_eq hst
    have h3 := itoIntegral_eq_zero_of_vanish_le hW hc hH_bi hH_zero
    filter_upwards [h1, h2, h3] with ω hω1 hω2 hω3
    simp only [Pi.mul_apply, Pi.zero_apply] at hω1 hω2 hω3 ⊢
    rw [hω1, hω2, hω3, mul_zero]
  have h0 : ∫ ω, P[Z * hW.itoIntegral H t | ℱ s] ω ∂P = 0 := by
    rw [integral_congr_ae hce]; simp
  simpa [Pi.mul_apply] using (integral_condExp (ℱ.le s)).symm.trans h0

private lemma brownianIntegrable_finset_sum {Ω : Type*} [MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {P : Measure Ω} {ι : Type*}
    (s : Finset ι) {H : ι → ℝ≥0 → Ω → ℝ} (hH : ∀ k ∈ s, BrownianIntegrable ℱ P (H k)) :
    BrownianIntegrable ℱ P (fun t ω ↦ ∑ k ∈ s, H k t ω) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨stronglyMeasurable_const, fun _ ↦ MemLp.zero⟩
  | insert a s ha ih =>
    have heq : (fun t ω ↦ ∑ k ∈ insert a s, H k t ω) =
        fun t ω ↦ H a t ω + ∑ k ∈ s, H k t ω := by
      ext t ω; exact Finset.sum_insert ha
    rw [heq]
    exact (hH a (Finset.mem_insert_self a s)).add
      (ih fun k hk ↦ hH k (Finset.mem_insert_of_mem hk))

private lemma itoIntegral_finset_sum {Ω : Type*} [MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {ι : Type*} (s : Finset ι) {H : ι → ℝ≥0 → Ω → ℝ}
    (hH : ∀ k ∈ s, BrownianIntegrable ℱ P (H k)) (t : ℝ≥0) :
    hW.itoIntegral (fun u ω ↦ ∑ k ∈ s, H k u ω) t =ᵐ[P]
      fun ω ↦ ∑ k ∈ s, hW.itoIntegral (H k) t ω := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact (hW.itoIntegral_zero_indist hc).ae_eq_eval t
  | insert a s ha ih =>
    have heq : (fun u ω ↦ ∑ k ∈ insert a s, H k u ω) =
        H a + fun u ω ↦ ∑ k ∈ s, H k u ω := by
      ext u ω; exact Finset.sum_insert ha
    rw [heq]
    have hadd := (hW.itoIntegral_add_indist hc (hH a (Finset.mem_insert_self a s))
      (brownianIntegrable_finset_sum s fun k hk ↦ hH k (Finset.mem_insert_of_mem hk))).ae_eq_eval t
    filter_upwards [hadd, ih fun k hk ↦ hH k (Finset.mem_insert_of_mem hk)] with ω hω1 hω2
    simp only [Pi.add_apply] at hω1
    rw [hω1, hω2, Finset.sum_insert ha]

private lemma setIntegral_Ioc_indicator (a b t : ℝ≥0) (hbt : b ≤ t) (f : ℝ≥0 → ℝ) :
    ∫ s in Set.Ioc (0 : ℝ≥0) t, (if a < s ∧ s ≤ b then f s else 0) ∂nnvolume =
      ∫ s in Set.Ioc a b, f s ∂nnvolume := by
  have hsub : Set.Ioc a b ⊆ Set.Ioc (0 : ℝ≥0) t := Set.Ioc_subset_Ioc zero_le hbt
  have hEq : (fun s ↦ if a < s ∧ s ≤ b then f s else 0) = (Set.Ioc a b).indicator f := by
    ext s; simp [Set.indicator_apply, Set.mem_Ioc]
  rw [hEq, setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr hsub]

private lemma setIntegral_Ioc_indicator_sq (a b t : ℝ≥0) (hbt : b ≤ t) (f : ℝ≥0 → ℝ) :
    ∫ s in Set.Ioc (0 : ℝ≥0) t, (if a < s ∧ s ≤ b then f s else 0) ^ 2 ∂nnvolume =
      ∫ s in Set.Ioc a b, (f s) ^ 2 ∂nnvolume := by
  have hsub : Set.Ioc a b ⊆ Set.Ioc (0 : ℝ≥0) t := Set.Ioc_subset_Ioc zero_le hbt
  have hEq : (fun s ↦ (if a < s ∧ s ≤ b then f s else 0) ^ 2) =
      (Set.Ioc a b).indicator (fun s ↦ f s ^ 2) := by
    ext s; by_cases hs : a < s ∧ s ≤ b <;> simp [hs]
  rw [hEq, setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr hsub]

private lemma stronglyMeasurable_finset_sup' {Ω : Type*} [MeasurableSpace Ω] {ι : Type*}
    (S : Finset ι) (hS : S.Nonempty) {f : ι → Ω → ℝ}
    (hf : ∀ i ∈ S, StronglyMeasurable (f i)) :
    StronglyMeasurable (fun ω ↦ S.sup' hS (fun i ↦ f i ω)) := by
  classical
  induction S using Finset.cons_induction with
  | empty => exact False.elim (Finset.not_nonempty_empty hS)
  | cons a s ha ih =>
    by_cases hs : s.Nonempty
    · have heq : (fun ω ↦ (Finset.cons a s ha).sup' hS (fun i ↦ f i ω)) =
          fun ω ↦ max (f a ω) (s.sup' hs (fun i ↦ f i ω)) := by
        ext ω; exact Finset.sup'_cons hs _
      rw [heq]
      exact (hf a (Finset.mem_cons_self a s)).sup
        (ih hs fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))
    · obtain rfl : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
      simpa using hf a (Finset.mem_cons_self a _)

private lemma norm_sum3_sq_le {E : Type*} [NormedAddCommGroup E] (v₁ v₂ v₃ : E) :
    ‖v₁ + v₂ + v₃‖ ^ 2 ≤ 3 * (‖v₁‖ ^ 2 + ‖v₂‖ ^ 2 + ‖v₃‖ ^ 2) := by
  have h1 : ‖v₁ + v₂ + v₃‖ ≤ ‖v₁‖ + ‖v₂‖ + ‖v₃‖ :=
    (norm_add_le (v₁ + v₂) v₃).trans (add_le_add (norm_add_le v₁ v₂) le_rfl)
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [sq_nonneg (‖v₁‖ - ‖v₂‖), sq_nonneg (‖v₂‖ - ‖v₃‖), sq_nonneg (‖v₃‖ - ‖v₁‖)]

private lemma multiItoQuadVar_piecewise_le {Ω : Type*} (T : ℝ≥0) (n : ℕ) (Mσ : ℝ)
    (e : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (Z_coeff : ℕ → Fin d → Fin r → Ω → ℝ)
    (K_step : ℕ → Fin d → Fin r → ℝ≥0 → Ω → ℝ) (H : Fin r → ℝ≥0 → Ω → ℝ)
    (hH_def : ∀ j s ω,
      H j s ω = ∑ m ∈ Finset.range n, ∑ i : Fin d, (e m ω).ofLp i * K_step m i j s ω)
    (hK_step_if : ∀ m i j s ω, K_step m i j s ω =
      if gridTime T n m < s ∧ s ≤ gridTime T n (m + 1) then Z_coeff m i j ω else 0)
    (hK_bdd : ∀ m < n, ∀ i j s ω, |K_step m i j s ω| ≤ 2 * Mσ)
    (E_max : Ω → ℝ) (hE_le : ∀ m < n, ∀ ω, ‖e m ω‖ ^ 2 ≤ E_max ω) (ω : Ω) :
    multiItoQuadVar H T ω ≤ E_max ω *
      ∑ m ∈ Finset.range n, gridStep T n * ∑ i : Fin d, ∑ j : Fin r, (Z_coeff m i j ω) ^ 2 := by
  have hfinT : nnvolume (Set.Ioc (0 : ℝ≥0) T) < ⊤ := by rw [nnvolume_Ioc]; exact ENNReal.coe_lt_top
  have hH_meas (j : Fin r) : Measurable (fun s ↦ (H j s ω) ^ 2) := by
    have hKm (m : ℕ) (i : Fin d) : Measurable (fun s ↦ K_step m i j s ω) := by
      simp_rw [fun s ↦ hK_step_if m i j s ω]
      exact Measurable.ite ((measurableSet_lt measurable_const measurable_id).inter
        (measurableSet_le measurable_id measurable_const)) measurable_const measurable_const
    simp_rw [hH_def]
    exact (Finset.measurable_sum _ fun m _ ↦ Finset.measurable_sum _ fun i _ ↦
      measurable_const.mul (hKm m i)).pow_const 2
  have hH_on (j : Fin r) : IntegrableOn (fun s ↦ (H j s ω) ^ 2) (Set.Ioc 0 T) nnvolume := by
    refine IntegrableOn.of_bound hfinT (hH_meas j).aestronglyMeasurable
      ((∑ m ∈ Finset.range n, ∑ i : Fin d, ‖(e m ω).ofLp i‖ * (2 * Mσ)) ^ 2)
      (.of_forall fun s ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs, hH_def]
    refine pow_le_pow_left₀ (abs_nonneg _) ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun m hm ↦ (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ ↦ ?_))) 2
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hK_bdd m (Finset.mem_range.mp hm) i j s ω) (abs_nonneg _)
  let G_m (m : ℕ) (s : ℝ≥0) : ℝ :=
    if gridTime T n m < s ∧ s ≤ gridTime T n (m + 1) then
      ∑ j : Fin r, (∑ i : Fin d, (e m ω).ofLp i * Z_coeff m i j ω) ^ 2 else 0
  have hGm_on (m : ℕ) : IntegrableOn (G_m m) (Set.Ioc 0 T) nnvolume := by
    have hm1 : Measurable (G_m m) :=
      Measurable.ite ((measurableSet_lt measurable_const measurable_id).inter
        (measurableSet_le measurable_id measurable_const)) measurable_const measurable_const
    refine IntegrableOn.of_bound hfinT hm1.aestronglyMeasurable
      (∑ j : Fin r, (∑ i : Fin d, (e m ω).ofLp i * Z_coeff m i j ω) ^ 2) (.of_forall fun s ↦ ?_)
    dsimp only [G_m]; split_ifs
    · rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    · rw [norm_zero]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsum_s (s : ℝ≥0) : ∑ j : Fin r, (H j s ω) ^ 2 = ∑ m ∈ Finset.range n, G_m m s := by
    have hdisj : ∀ m₁ ∈ Finset.range n, ∀ m₂ ∈ Finset.range n, m₁ ≠ m₂ →
        ¬ ((gridTime T n m₁ < s ∧ s ≤ gridTime T n (m₁ + 1)) ∧
          (gridTime T n m₂ < s ∧ s ≤ gridTime T n (m₂ + 1))) := fun m₁ _ m₂ _ hne h ↦ by
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact not_lt_of_ge (h.1.2.trans (gridTime_mono T n (Nat.succ_le_of_lt hlt))) h.2.1
      · exact not_lt_of_ge (h.2.2.trans (gridTime_mono T n (Nat.succ_le_of_lt hlt))) h.1.1
    have hterm_j (j : Fin r) : (H j s ω) ^ 2 = ∑ m ∈ Finset.range n,
        if gridTime T n m < s ∧ s ≤ gridTime T n (m + 1) then
          (∑ i : Fin d, (e m ω).ofLp i * Z_coeff m i j ω) ^ 2 else 0 := by
      have hH_eq : H j s ω = ∑ m ∈ Finset.range n,
          if gridTime T n m < s ∧ s ≤ gridTime T n (m + 1) then
            ∑ i : Fin d, (e m ω).ofLp i * Z_coeff m i j ω else 0 := by
        rw [hH_def]; refine Finset.sum_congr rfl fun m _ ↦ ?_
        simp_rw [hK_step_if]; split_ifs <;> simp
      rw [hH_eq]
      by_cases hex : ∃ m ∈ Finset.range n, gridTime T n m < s ∧ s ≤ gridTime T n (m + 1)
      · obtain ⟨m₀, hm₀, hsm₀⟩ := hex
        rw [Finset.sum_eq_single m₀ (fun m hm hne ↦ ite_eq_right fun h ↦
            hdisj m₀ hm₀ m hm hne.symm ⟨hsm₀, h⟩) (fun h ↦ False.elim (h hm₀)),
          Finset.sum_eq_single m₀ (fun m hm hne ↦ ite_eq_right fun h ↦
            hdisj m₀ hm₀ m hm hne.symm ⟨hsm₀, h⟩) (fun h ↦ False.elim (h hm₀)),
          ite_eq_left hsm₀, ite_eq_left hsm₀]
      · have hnone : ∀ m ∈ Finset.range n, ¬(gridTime T n m < s ∧ s ≤ gridTime T n (m + 1)) :=
          fun m hm h ↦ hex ⟨m, hm, h⟩
        rw [Finset.sum_eq_zero fun m hm ↦ ite_eq_right (hnone m hm),
          Finset.sum_eq_zero fun m hm ↦ ite_eq_right (hnone m hm), sq, mul_zero]
    simp_rw [hterm_j]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun m _ ↦ by dsimp only [G_m]; split_ifs <;> simp
  have hqv_eq : multiItoQuadVar H T ω = ∑ m ∈ Finset.range n,
      gridStep T n * ∑ j : Fin r, (∑ i : Fin d, (e m ω).ofLp i * Z_coeff m i j ω) ^ 2 := by
    simp_rw [multiItoQuadVar_apply, itoQuadVar_apply]
    rw [← integral_finsetSum _ fun j _ ↦ hH_on j]; simp_rw [hsum_s]
    rw [integral_finsetSum _ fun m _ ↦ hGm_on m]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_lt : m < n := Finset.mem_range.mp hm
    have htm_le : gridTime T n m ≤ gridTime T n (m + 1) := gridTime_mono T n (Nat.le_succ m)
    rw [setIntegral_Ioc_indicator (gridTime T n m) (gridTime T n (m + 1)) T (gridTime_le_T hm_lt) _,
      setIntegral_const, Measure.real, nnvolume_Ioc, ENNReal.coe_toReal, NNReal.coe_sub htm_le,
      gridTime_succ_sub, smul_eq_mul]
  rw [hqv_eq, Finset.mul_sum]; refine Finset.sum_le_sum fun m hm ↦ ?_
  have hm_lt : m < n := Finset.mem_range.mp hm
  have hcs : ∑ j : Fin r, (∑ i : Fin d, (e m ω).ofLp i * Z_coeff m i j ω) ^ 2 ≤
      ‖e m ω‖ ^ 2 * ∑ i : Fin d, ∑ j : Fin r, (Z_coeff m i j ω) ^ 2 := by
    rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
    have h1 : ∑ i : Fin d, (e m ω).ofLp i * Z_coeff m i j ω =
        ⟪e m ω, WithLp.toLp 2 fun i : Fin d ↦ Z_coeff m i j ω⟫_ℝ := by
      rw [PiLp.inner_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [RCLike.inner_apply, conj_trivial, mul_comm]
    rw [h1]
    have h2 := pow_le_pow_left₀ (abs_nonneg _)
      (abs_real_inner_le_norm (e m ω) (WithLp.toLp 2 fun i : Fin d ↦ Z_coeff m i j ω)) 2
    have hnorm2 : ‖WithLp.toLp 2 fun i : Fin d ↦ Z_coeff m i j ω‖ ^ 2 =
        ∑ i : Fin d, (Z_coeff m i j ω) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
    rw [sq_abs, mul_pow, hnorm2] at h2; exact h2
  have hle := hcs.trans (mul_le_mul_of_nonneg_right (hE_le m hm_lt ω)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  exact (mul_le_mul_of_nonneg_left hle (gridStep_nonneg T n)).trans_eq (by ring)

private lemma step_multiIto_grid_eq {Ω : Type*} [MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {P : Measure Ω}
    {B : Fin r → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω)) (T : ℝ≥0) (n : ℕ) (Mσ : ℝ) (hMσ : 0 ≤ Mσ)
    (e Mincr : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (Z_coeff : ℕ → Fin d → Fin r → Ω → ℝ) (K_step : ℕ → Fin d → Fin r → ℝ≥0 → Ω → ℝ)
    (H : Fin r → ℝ≥0 → Ω → ℝ)
    (hH_def : H = fun j s ω ↦ ∑ m ∈ Finset.range n, ∑ i : Fin d, (e m ω).ofLp i * K_step m i j s ω)
    (hK_step_if : ∀ m i j s ω, K_step m i j s ω =
      if gridTime T n m < s ∧ s ≤ gridTime T n (m + 1) then Z_coeff m i j ω else 0)
    (he_sm : ∀ m ≤ n, ∀ i, StronglyMeasurable[ℱ (gridTime T n m)] (fun ω ↦ (e m ω).ofLp i))
    (he_lp : ∀ m ≤ n, ∀ i, MemLp (fun ω ↦ (e m ω).ofLp i) 2 P)
    (hK_bi : ∀ m < n, ∀ i j, BrownianIntegrable ℱ P (K_step m i j))
    (hK_supp : ∀ m i j s ω, K_step m i j s ω ≠ 0 → gridTime T n m < s ∧ s ≤ gridTime T n (m + 1))
    (hK_bdd : ∀ m < n, ∀ i j s ω, |K_step m i j s ω| ≤ 2 * Mσ)
    (hterm_bi : ∀ m < n, ∀ i j,
      BrownianIntegrable ℱ P (fun s ω ↦ (e m ω).ofLp i * K_step m i j s ω))
    (hMincr_ae : ∀ m < n, ∀ i,
      (fun ω ↦ (Mincr m ω).ofLp i) =ᵐ[P] indepMultiIto hB (K_step m i) (gridTime T n (m + 1)))
    (ℓ : ℕ) (hℓ : ℓ ≤ n) :
    indepMultiIto hB H (gridTime T n ℓ) =ᵐ[P]
      fun ω ↦ ∑ m ∈ Finset.range ℓ, ⟪e m ω, Mincr m ω⟫_ℝ := by
  set tℓ := gridTime T n ℓ
  have hcoord (j : Fin r) :
      (hB.coord_isFilteredPreBrownianReal j).itoIntegral (H j) tℓ =ᵐ[P]
        fun ω ↦ ∑ m ∈ Finset.range ℓ, ∑ i : Fin d, (e m ω).ofLp i *
          (hB.coord_isFilteredPreBrownianReal j).itoIntegral
            (K_step m i j) (gridTime T n (m + 1)) ω := by
    let hW := hB.coord_isFilteredPreBrownianReal j
    have hsum1 := itoIntegral_finset_sum hW (hc j) (Finset.range n)
      (fun m hm ↦ brownianIntegrable_finset_sum Finset.univ
        fun i _ ↦ hterm_bi m (Finset.mem_range.mp hm) i j) tℓ
    have hsum2 (m : ℕ) (hm : m < n) := itoIntegral_finset_sum hW (hc j) Finset.univ
      (fun i _ ↦ hterm_bi m hm i j) tℓ
    have hlt (m : ℕ) (hm : m < ℓ) (i : Fin d) :
        hW.itoIntegral (fun s ω ↦ (e m ω).ofLp i * K_step m i j s ω) tℓ =ᵐ[P]
          fun ω ↦ (e m ω).ofLp i * hW.itoIntegral (K_step m i j) (gridTime T n (m + 1)) ω := by
      have hmn : m < n := hm.trans_le hℓ
      have hmul := itoIntegral_mul_of_stronglyMeasurable_Ioc hW (hc j)
        (gridTime_mono T n (Nat.le_succ m)) (he_sm m hmn.le i) (he_lp m hmn.le i)
        (hK_bi m hmn i j) (hK_supp m i j) (by positivity) (hK_bdd m hmn i j) tℓ
      have hhor := itoIntegral_eq_at_horizon_of_vanish_gt hW (hc j) (hK_bi m hmn i j) (fun s ω hs ↦
        by rw [hK_step_if]; exact ite_eq_right fun h ↦ absurd hs (not_lt_of_ge h.2)) tℓ
      rw [min_eq_right (gridTime_mono T n hm)] at hhor
      filter_upwards [hmul, hhor] with ω h1 h2; rw [h1, h2]
    have hge (m : ℕ) (hm : m < n) (hmℓ : ¬ m < ℓ) (i : Fin d) :
        hW.itoIntegral (fun s ω ↦ (e m ω).ofLp i * K_step m i j s ω) tℓ =ᵐ[P] 0 :=
      itoIntegral_eq_zero_of_vanish_le hW (hc j) (hterm_bi m hm i j) fun u ω hu ↦ by
        have hu' : u ≤ gridTime T n m := hu.trans (gridTime_mono T n (le_of_not_gt hmℓ))
        rw [hK_step_if, ite_eq_right fun h ↦ absurd (hu'.trans_lt h.1) (lt_irrefl _), mul_zero]
    have hall_m : ∀ᵐ ω ∂P, ∀ m < n,
        hW.itoIntegral (fun u ω' ↦ ∑ i : Fin d, (e m ω').ofLp i * K_step m i j u ω') tℓ ω =
          if m < ℓ then ∑ i : Fin d, (e m ω).ofLp i *
            hW.itoIntegral (K_step m i j) (gridTime T n (m + 1)) ω else 0 := by
      rw [ae_all_iff]; intro m
      by_cases hmn : m < n
      · by_cases hmℓ : m < ℓ
        · filter_upwards [hsum2 m hmn, ae_all_iff.mpr (hlt m hmℓ)] with ω hs hi _
          rw [ite_eq_left hmℓ, hs]; exact Finset.sum_congr rfl fun i _ ↦ hi i
        · filter_upwards [hsum2 m hmn, ae_all_iff.mpr (hge m hmn hmℓ)] with ω hs hi _
          rw [ite_eq_right hmℓ, hs]; exact Finset.sum_eq_zero fun i _ ↦ hi i
      · exact .of_forall fun ω h ↦ False.elim (hmn h)
    filter_upwards [hsum1, hall_m] with ω hs1 hm_eq
    change hW.itoIntegral (H j) tℓ ω = _
    rw [hH_def]; dsimp only
    rw [hs1, Finset.sum_congr rfl fun m hm ↦ hm_eq m (Finset.mem_range.mp hm), ← Finset.sum_filter,
      show (Finset.range n).filter (· < ℓ) = Finset.range ℓ from
        Finset.ext fun m ↦ by simp only [Finset.mem_filter, Finset.mem_range]; omega]
  have hstep_ae : ∀ m i, ∀ᵐ ω ∂P, m < n →
      indepMultiIto hB (K_step m i) (gridTime T n (m + 1)) ω = (Mincr m ω).ofLp i := fun m i ↦
    if hm : m < n then (hMincr_ae m hm i).symm.mono fun _ hω _ ↦ hω
    else .of_forall fun _ h ↦ False.elim (hm h)
  filter_upwards [ae_all_iff.mpr hcoord,
    ae_all_iff.mpr fun m ↦ ae_all_iff.mpr (hstep_ae m)] with ω hj hstep
  simp only [indepMultiIto_apply]
  rw [Finset.sum_congr rfl fun j _ ↦ hj j, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmn : m < n := (Finset.mem_range.mp hm).trans_le hℓ
  rw [Finset.sum_comm, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.mul_sum, RCLike.inner_apply, conj_trivial, mul_comm]
  congr 1; simpa [indepMultiIto_apply] using hstep m i hmn

private lemma bdg_quadVar_comb_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {E_max S_mart Dsum Q T_qv : Ω → ℝ}
    (hE_int : Integrable E_max P) (hQ_int : Integrable Q P) (hqv_int : Integrable T_qv P)
    (hE_nn : ∀ ω, 0 ≤ E_max ω) (hQ_nn : ∀ ω, 0 ≤ Q ω)
    (hqv_le : ∀ ω, T_qv ω ≤ E_max ω * Q ω)
    (hbdg : ∫ ω, S_mart ω ∂P ≤ 9 * ∫ ω, Real.sqrt (T_qv ω) ∂P)
    (hE_le_SD : ∫ ω, E_max ω ∂P ≤ 2 * ∫ ω, S_mart ω ∂P + ∫ ω, Dsum ω ∂P) :
    ∫ ω, E_max ω ∂P ≤ 2 * ∫ ω, Dsum ω ∂P + 324 * ∫ ω, Q ω ∂P := by
  have hyoung_ae : (fun ω ↦ 18 * Real.sqrt (T_qv ω)) ≤ᵐ[P]
      fun ω ↦ (1 / 2) * E_max ω + 162 * Q ω := .of_forall fun ω ↦ by
    have hsqrt_le : Real.sqrt (T_qv ω) ≤ Real.sqrt (E_max ω) * Real.sqrt (Q ω) := by
      rw [← Real.sqrt_mul (hE_nn ω)]; exact Real.sqrt_le_sqrt (hqv_le ω)
    have hsq : 0 ≤ (Real.sqrt (E_max ω) - 18 * Real.sqrt (Q ω)) ^ 2 := sq_nonneg _
    have hpow : (Real.sqrt (E_max ω) - 18 * Real.sqrt (Q ω)) ^ 2 =
        E_max ω + 324 * Q ω - 36 * (Real.sqrt (E_max ω) * Real.sqrt (Q ω)) := by
      rw [sub_sq, Real.sq_sqrt (hE_nn ω), mul_pow, Real.sq_sqrt (hQ_nn ω)]; ring
    linarith only [hsqrt_le, hsq, hpow]
  have h1E := hE_int.const_mul (1 / 2)
  have h1Q := hQ_int.const_mul 162
  have hqv_sqrt_int : Integrable (fun ω ↦ Real.sqrt (T_qv ω)) P :=
    ((h1E.add h1Q).div_const 18).mono' (Real.continuous_sqrt.comp_aestronglyMeasurable
      hqv_int.aestronglyMeasurable) (hyoung_ae.mono fun ω hω ↦ by
        rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        dsimp only [Pi.add_apply]; linarith only [hω])
  have h1 := integral_mono_ae (hqv_sqrt_int.const_mul 18) (h1E.add h1Q) hyoung_ae
  dsimp only [Pi.add_apply] at h1
  rw [integral_const_mul, integral_add h1E h1Q, integral_const_mul, integral_const_mul] at h1
  linarith only [h1, hbdg, hE_le_SD]

/-- Implicit step equation for the truncated $\theta$-scheme under `Assump1` alone. -/
lemma thetaScheme_truncated_eq {Ω : Type*} {B : Fin r → ℝ≥0 → Ω → ℝ}
    {Rpos : Finset (EuclideanSpace ℝ (Fin d))} {T : ℝ≥0} (hT : 0 < T)
    {b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {k : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ}
    (hA : Assump1 Rpos T b σ k) {ε : ℝ} (hε : 0 < ε)
    (ξ : EuclideanSpace ℝ (Fin d)) {n : ℕ} (hn : 1 ≤ n)
    (hh : gridStep T n < ε ^ 2 / LK Rpos T k)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1 / 2) {ℓ : ℕ} (hℓ : ℓ < n) (ω : Ω) :
    thetaScheme B T Set.univ b σ (fKEps Rpos k ε) ξ n θ (ℓ + 1) ω =
      thetaScheme B T Set.univ b σ (fKEps Rpos k ε) ξ n θ ℓ ω +
        WithLp.toLp 2 ((σ (gridTime T n ℓ)
          (thetaScheme B T Set.univ b σ (fKEps Rpos k ε) ξ n θ ℓ ω)).mulVec
            (brownianIncr B T n ℓ ω).ofLp) +
        gridStep T n • b (gridTime T n ℓ)
          (thetaScheme B T Set.univ b σ (fKEps Rpos k ε) ξ n θ ℓ ω) +
        (θ * gridStep T n) • fKEps Rpos k ε (gridTime T n ℓ)
          (thetaScheme B T Set.univ b σ (fKEps Rpos k ε) ξ n θ ℓ ω) +
        ((1 - θ) * gridStep T n) • fKEps Rpos k ε (gridTime T n (ℓ + 1))
          (thetaScheme B T Set.univ b σ (fKEps Rpos k ε) ξ n θ (ℓ + 1) ω) := by
  have hpos : 0 < (1 - θ) * gridStep T n := mul_pos (by linarith) (gridStep_pos hT hn)
  have hlt : (1 - θ) * gridStep T n < ε ^ 2 / LK Rpos T k :=
    (mul_le_of_le_one_left (gridStep_nonneg T n) (by linarith)).trans_lt hh
  let xprev :=
    thetaScheme B T Set.univ b σ (fKEps Rpos k ε) ξ n θ ℓ ω +
      WithLp.toLp 2 ((σ (gridTime T n ℓ)
        (thetaScheme B T Set.univ b σ (fKEps Rpos k ε) ξ n θ ℓ ω)).mulVec
          (brownianIncr B T n ℓ ω).ofLp) +
      gridStep T n • b (gridTime T n ℓ)
        (thetaScheme B T Set.univ b σ (fKEps Rpos k ε) ξ n θ ℓ ω) +
      (θ * gridStep T n) • fKEps Rpos k ε (gridTime T n ℓ)
        (thetaScheme B T Set.univ b σ (fKEps Rpos k ε) ξ n θ ℓ ω)
  have hex := existsUnique_truncatedImplicit_eq hA hε (gridTime_le_T hℓ) hpos hlt xprev
  have hex_univ : ∃! y, y ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin d))) ∧
      y = xprev + ((1 - θ) * gridStep T n) • fKEps Rpos k ε (gridTime T n (ℓ + 1)) y := by
    obtain ⟨y, hy, hyu⟩ := hex
    exact ⟨y, ⟨Set.mem_univ y, hy⟩, fun z hz ↦ hyu z hz.2⟩
  rw [thetaScheme_succ]
  exact implicitStepSol_eq hex_univ

/-- Adaptedness of the truncated $\theta$-scheme under `Assump1` alone (without global
time-Hölder continuity). -/
theorem thetaScheme_truncated_stronglyMeasurable {Ω : Type*} [MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {P : Measure Ω}
    {B : Fin r → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    {Rpos : Finset (EuclideanSpace ℝ (Fin d))} {T : ℝ≥0} (hT : 0 < T)
    {b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {k : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ}
    (hA : Assump1 Rpos T b σ k) {ε : ℝ} (hε : 0 < ε)
    (ξ : EuclideanSpace ℝ (Fin d)) {n : ℕ} (hn : 1 ≤ n)
    (hh : gridStep T n < ε ^ 2 / LK Rpos T k)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1 / 2) :
    ∀ ℓ ≤ n, StronglyMeasurable[ℱ (gridTime T n ℓ)]
      (thetaScheme B T Set.univ b σ (fKEps Rpos k ε) ξ n θ ℓ) := by
  intro ℓ hℓ
  induction ℓ with
  | zero =>
    rw [show thetaScheme B T Set.univ b σ (fKEps Rpos k ε) ξ n θ 0 = fun _ ↦ ξ from
      funext (thetaScheme_zero B T Set.univ b σ (fKEps Rpos k ε) ξ n θ)]
    exact stronglyMeasurable_const
  | succ m ih =>
    have hm_le : m ≤ n := Nat.le_of_succ_le hℓ
    have hprev_sm : StronglyMeasurable[ℱ (gridTime T n (m + 1))]
        (thetaScheme B T Set.univ b σ (fKEps Rpos k ε) ξ n θ m) :=
      (ih hm_le).mono (ℱ.mono (gridTime_mono T n (Nat.le_succ m)))
    have hpos : 0 < (1 - θ) * gridStep T n := mul_pos (by linarith) (gridStep_pos hT hn)
    have hlt : (1 - θ) * gridStep T n < ε ^ 2 / LK Rpos T k :=
      (mul_le_of_le_one_left (gridStep_nonneg T n) (by linarith)).trans_lt hh
    have himp_m : Measurable (implicitStepSol Set.univ (fKEps Rpos k ε) (gridTime T n (m + 1))
        ((1 - θ) * gridStep T n)) :=
      measurable_implicitStepSol hpos.le
        (fun u _ v _ ↦ inner_sub_fKEps_nonpos hA hε (gridTime_le_T hℓ) u v)
        fun x ↦ by
          obtain ⟨y, hy, hyu⟩ :=
            existsUnique_truncatedImplicit_eq hA hε (gridTime_le_T hℓ) hpos hlt x
          exact ⟨y, ⟨Set.mem_univ y, hy⟩, fun z hz ↦ hyu z hz.2⟩
    have hB_sm (j : Fin r) : StronglyMeasurable[ℱ (gridTime T n (m + 1))]
        (fun ω ↦ (brownianIncr B T n m ω).ofLp j) := by
      have hW := hB.coord_isFilteredPreBrownianReal j
      have heq : (fun ω ↦ (brownianIncr B T n m ω).ofLp j) =
          fun ω ↦ B j (gridTime T n (m + 1)) ω - B j (gridTime T n m) ω :=
        funext fun ω ↦ brownianIncr_ofLp B T n m ω j
      rw [heq]
      exact (hW.adapted (gridTime T n (m + 1))).stronglyMeasurable.sub
        (((hW.adapted (gridTime T n m)).mono
          (ℱ.mono (gridTime_mono T n (Nat.le_succ m))) le_rfl).stronglyMeasurable)
    let _ : MeasurableSpace Ω := ℱ (gridTime T n (m + 1))
    have hprev_m : Measurable (thetaScheme B T Set.univ b σ (fKEps Rpos k ε) ξ n θ m) :=
      hprev_sm.measurable
    have hb_m : Measurable (fun ω ↦ b (gridTime T n m)
        (thetaScheme B T Set.univ b σ (fKEps Rpos k ε) ξ n θ m ω)) :=
      (hA.b_meas.comp (measurable_const.prodMk measurable_id)).comp hprev_m
    have hg_m : Measurable (fun ω ↦ fKEps Rpos k ε (gridTime T n m)
        (thetaScheme B T Set.univ b σ (fKEps Rpos k ε) ξ n θ m ω)) :=
      ((measurable_fKEps hA.k_meas ε).comp (measurable_const.prodMk measurable_id)).comp hprev_m
    have hmul_m : Measurable (fun ω ↦ WithLp.toLp 2 ((σ (gridTime T n m)
        (thetaScheme B T Set.univ b σ (fKEps Rpos k ε) ξ n θ m ω)).mulVec
          (brownianIncr B T n m ω).ofLp)) := by
      refine (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable.comp
        (Measurable.of_eval fun i ↦ ?_)
      change Measurable (fun ω ↦ ∑ j : Fin r,
        σ (gridTime T n m) (thetaScheme B T Set.univ b σ (fKEps Rpos k ε) ξ n θ m ω) i j *
          (brownianIncr B T n m ω).ofLp j)
      exact Finset.measurable_sum Finset.univ fun j _ ↦
        (((hA.sigma_meas i j).comp (measurable_const.prodMk measurable_id)).comp hprev_m).mul
          (hB_sm j).measurable
    have hcomp_eq : thetaScheme B T Set.univ b σ (fKEps Rpos k ε) ξ n θ (m + 1) =
        fun ω ↦ implicitStepSol Set.univ (fKEps Rpos k ε) (gridTime T n (m + 1))
          ((1 - θ) * gridStep T n)
          (thetaScheme B T Set.univ b σ (fKEps Rpos k ε) ξ n θ m ω +
            WithLp.toLp 2 ((σ (gridTime T n m)
              (thetaScheme B T Set.univ b σ (fKEps Rpos k ε) ξ n θ m ω)).mulVec
                (brownianIncr B T n m ω).ofLp) +
            gridStep T n • b (gridTime T n m)
              (thetaScheme B T Set.univ b σ (fKEps Rpos k ε) ξ n θ m ω) +
            (θ * gridStep T n) • fKEps Rpos k ε (gridTime T n m)
              (thetaScheme B T Set.univ b σ (fKEps Rpos k ε) ξ n θ m ω)) :=
      funext (thetaScheme_succ B T Set.univ b σ (fKEps Rpos k ε) ξ n θ m)
    rw [hcomp_eq]
    exact (himp_m.comp (((hprev_m.add hmul_m).add (hb_m.const_smul (gridStep T n))).add
      (hg_m.const_smul (θ * gridStep T n)))).stronglyMeasurable

private lemma thetaScheme_truncated_memLp_both {Ω : Type*} [MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {P : Measure Ω}
    {B : Fin r → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    {Rpos : Finset (EuclideanSpace ℝ (Fin d))} {T : ℝ≥0} (hT : 0 < T)
    {b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {k : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ}
    (hne : Rpos.Nonempty) (hA : Assump1 Rpos T b σ k) {ε : ℝ} (hε : 0 < ε)
    (ξ : EuclideanSpace ℝ (Fin d)) {n : ℕ} (hn : 1 ≤ n)
    (hh : gridStep T n < ε ^ 2 / LK Rpos T k)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1 / 2) :
    ∀ ℓ ≤ n, MemLp (thetaScheme B T Set.univ b σ (fKEps Rpos k ε) ξ n θ ℓ) 2 P ∧
      MemLp (fun ω ↦ fKEps Rpos k ε (gridTime T n ℓ)
        (thetaScheme B T Set.univ b σ (fKEps Rpos k ε) ξ n θ ℓ ω)) 2 P := by
  have := hB.isProbabilityMeasure
  rcases hA.b_linear_growth with ⟨Cb_lin, hCb_lin_nn, hCb_lin⟩
  rcases hA.frobNorm_sigma_bdd hne with ⟨Mσ, hMσ_nn, hMσ⟩
  let K : ℝ := (∑ α ∈ Rpos, kSup T k α) + 1
  have hKg : ∀ t ≤ T, ∀ y : EuclideanSpace ℝ (Fin d),
      ⟪y, fKEps Rpos k ε t y⟫_ℝ ≤ K := fun t ht y ↦ by
    linarith [inner_self_fKEps_le hA hε ht y]
  intro ℓ hℓ
  induction ℓ with
  | zero =>
    rw [show thetaScheme B T Set.univ b σ (fKEps Rpos k ε) ξ n θ 0 = fun _ ↦ ξ from
      funext (thetaScheme_zero B T Set.univ b σ (fKEps Rpos k ε) ξ n θ)]
    exact ⟨memLp_const ξ, memLp_const _⟩
  | succ m ih =>
    have hm_le : m ≤ n := Nat.le_of_succ_le hℓ
    obtain ⟨hVm, hgm⟩ := ih hm_le
    have htm_le : gridTime T n m ≤ T := gridTime_le_T hm_le
    have htm1_le : gridTime T n (m + 1) ≤ T := gridTime_le_T hℓ
    have hVm_sm : StronglyMeasurable
        (thetaScheme B T Set.univ b σ (fKEps Rpos k ε) ξ n θ m) :=
      (thetaScheme_truncated_stronglyMeasurable hB hT hA hε ξ hn hh hθ0 hθ1 m hm_le).mono
        (ℱ.le _)
    have hVm1_sm : StronglyMeasurable
        (thetaScheme B T Set.univ b σ (fKEps Rpos k ε) ξ n θ (m + 1)) :=
      (thetaScheme_truncated_stronglyMeasurable hB hT hA hε ξ hn hh hθ0 hθ1 (m + 1) hℓ).mono
        (ℱ.le _)
    have hbm : MemLp (fun ω ↦ b (gridTime T n m)
        (thetaScheme B T Set.univ b σ (fKEps Rpos k ε) ξ n θ m ω)) 2 P := by
      have hbm_sm : StronglyMeasurable (fun ω ↦ b (gridTime T n m)
          (thetaScheme B T Set.univ b σ (fKEps Rpos k ε) ξ n θ m ω)) :=
        ((hA.b_meas.comp (measurable_const.prodMk measurable_id)).comp
          hVm_sm.measurable).stronglyMeasurable
      have hdom : MemLp (fun ω ↦ Cb_lin + Cb_lin *
          ‖thetaScheme B T Set.univ b σ (fKEps Rpos k ε) ξ n θ m ω‖) 2 P :=
        (memLp_const _).add (hVm.norm.const_mul Cb_lin)
      refine hdom.mono hbm_sm.aestronglyMeasurable (.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact (hCb_lin _ htm_le _).trans_eq (by ring)
    have hmul : MemLp (fun ω ↦ WithLp.toLp 2 ((σ (gridTime T n m)
        (thetaScheme B T Set.univ b σ (fKEps Rpos k ε) ξ n θ m ω)).mulVec
          (brownianIncr B T n m ω).ofLp)) 2 P := by
      have hmul_sm : StronglyMeasurable (fun ω ↦ WithLp.toLp 2 ((σ (gridTime T n m)
          (thetaScheme B T Set.univ b σ (fKEps Rpos k ε) ξ n θ m ω)).mulVec
            (brownianIncr B T n m ω).ofLp)) := by
        refine ((PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable.comp
          (Measurable.of_eval fun i ↦ ?_)).stronglyMeasurable
        change Measurable (fun ω ↦ ∑ j : Fin r,
          σ (gridTime T n m) (thetaScheme B T Set.univ b σ (fKEps Rpos k ε) ξ n θ m ω) i j *
            (brownianIncr B T n m ω).ofLp j)
        refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
        have hσij : Measurable (fun ω ↦ σ (gridTime T n m)
            (thetaScheme B T Set.univ b σ (fKEps Rpos k ε) ξ n θ m ω) i j) :=
          ((hA.sigma_meas i j).comp
            (measurable_const.prodMk measurable_id)).comp hVm_sm.measurable
        have hBj : Measurable (fun ω ↦ (brownianIncr B T n m ω).ofLp j) := by
          have heq : (fun ω ↦ (brownianIncr B T n m ω).ofLp j) =
              fun ω ↦ B j (gridTime T n (m + 1)) ω - B j (gridTime T n m) ω :=
            funext fun ω ↦ brownianIncr_ofLp B T n m ω j
          rw [heq]
          exact (((hB.coord_isFilteredPreBrownianReal j).adapted (gridTime T n (m + 1))).mono
              (ℱ.le _) le_rfl).sub
            (((hB.coord_isFilteredPreBrownianReal j).adapted (gridTime T n m)).mono
              (ℱ.le _) le_rfl)
        exact hσij.mul hBj
      refine ((memLp_brownianIncr hB hc T n m).norm.const_mul Mσ).mono
        hmul_sm.aestronglyMeasurable (.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hMσ_nn (norm_nonneg _))]
      exact (norm_mulVec_le _ _).trans
        (mul_le_mul_of_nonneg_right (hMσ _ htm_le _) (norm_nonneg _))
    let Xm : Ω → EuclideanSpace ℝ (Fin d) := fun ω ↦
      thetaScheme B T Set.univ b σ (fKEps Rpos k ε) ξ n θ m ω +
        WithLp.toLp 2 ((σ (gridTime T n m)
          (thetaScheme B T Set.univ b σ (fKEps Rpos k ε) ξ n θ m ω)).mulVec
            (brownianIncr B T n m ω).ofLp) +
        gridStep T n • b (gridTime T n m)
          (thetaScheme B T Set.univ b σ (fKEps Rpos k ε) ξ n θ m ω) +
        (θ * gridStep T n) • fKEps Rpos k ε (gridTime T n m)
          (thetaScheme B T Set.univ b σ (fKEps Rpos k ε) ξ n θ m ω)
    have hXm : MemLp Xm 2 P :=
      ((hVm.add hmul).add (hbm.const_smul (gridStep T n))).add
        (hgm.const_smul (θ * gridStep T n))
    have hpos : 0 < (1 - θ) * gridStep T n := mul_pos (by linarith) (gridStep_pos hT hn)
    have hlt : (1 - θ) * gridStep T n < ε ^ 2 / LK Rpos T k :=
      (mul_le_of_le_one_left (gridStep_nonneg T n) (by linarith)).trans_lt hh
    have hVm1 : MemLp (thetaScheme B T Set.univ b σ (fKEps Rpos k ε) ξ n θ (m + 1)) 2 P := by
      rw [memLp_two_iff_integrable_sq_norm hVm1_sm.aestronglyMeasurable]
      refine (hXm.norm.integrable_sq.add
          (integrable_const (2 * ((1 - θ) * gridStep T n) * K))).mono'
        (hVm1_sm.norm.pow 2).aestronglyMeasurable (.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have hex := existsUnique_truncatedImplicit_eq hA hε htm1_le hpos hlt (Xm ω)
      have hex_univ : ∃! y, y ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin d))) ∧
          y = Xm ω + ((1 - θ) * gridStep T n) • fKEps Rpos k ε (gridTime T n (m + 1)) y := by
        obtain ⟨y, hy, hyu⟩ := hex
        exact ⟨y, ⟨Set.mem_univ y, hy⟩, fun z hz ↦ hyu z hz.2⟩
      have heq_succ : thetaScheme B T Set.univ b σ (fKEps Rpos k ε) ξ n θ (m + 1) ω =
          implicitStepSol Set.univ (fKEps Rpos k ε) (gridTime T n (m + 1))
            ((1 - θ) * gridStep T n) (Xm ω) :=
        thetaScheme_succ B T Set.univ b σ (fKEps Rpos k ε) ξ n θ m ω
      rw [heq_succ]
      exact norm_sq_implicitStepSol_le hpos.le (fun y _ ↦ hKg _ htm1_le y) hex_univ
    have hgm1 : MemLp (fun ω ↦ fKEps Rpos k ε (gridTime T n (m + 1))
        (thetaScheme B T Set.univ b σ (fKEps Rpos k ε) ξ n θ (m + 1) ω)) 2 P := by
      have heq : (fun ω ↦ fKEps Rpos k ε (gridTime T n (m + 1))
          (thetaScheme B T Set.univ b σ (fKEps Rpos k ε) ξ n θ (m + 1) ω)) =
          ((1 - θ) * gridStep T n)⁻¹ •
            (thetaScheme B T Set.univ b σ (fKEps Rpos k ε) ξ n θ (m + 1) - Xm) := by
        funext ω
        have hm_lt : m < n := hℓ
        have hstep := thetaScheme_truncated_eq (B := B) hT hA hε ξ hn hh hθ0 hθ1 hm_lt ω
        have hsub : thetaScheme B T Set.univ b σ (fKEps Rpos k ε) ξ n θ (m + 1) ω - Xm ω =
            ((1 - θ) * gridStep T n) • fKEps Rpos k ε (gridTime T n (m + 1))
              (thetaScheme B T Set.univ b σ (fKEps Rpos k ε) ξ n θ (m + 1) ω) := by
          dsimp only [Xm]; nth_rw 1 [hstep]; exact add_sub_cancel_left _ _
        change _ = ((1 - θ) * gridStep T n)⁻¹ •
          (thetaScheme B T Set.univ b σ (fKEps Rpos k ε) ξ n θ (m + 1) ω - Xm ω)
        rw [hsub, inv_smul_smul₀ hpos.ne']
      rw [heq]; exact (hVm1.sub hXm).const_smul _
    exact ⟨hVm1, hgm1⟩

/-- $L^2(P)$ integrability of the truncated $\theta$-scheme under `Assump1` alone. -/
theorem thetaScheme_truncated_memLp_two {Ω : Type*} [MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {P : Measure Ω}
    {B : Fin r → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    {Rpos : Finset (EuclideanSpace ℝ (Fin d))} {T : ℝ≥0} (hT : 0 < T)
    {b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {k : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ}
    (hne : Rpos.Nonempty) (hA : Assump1 Rpos T b σ k) {ε : ℝ} (hε : 0 < ε)
    (ξ : EuclideanSpace ℝ (Fin d)) {n : ℕ} (hn : 1 ≤ n)
    (hh : gridStep T n < ε ^ 2 / LK Rpos T k)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1 / 2) :
    ∀ ℓ ≤ n, MemLp (thetaScheme B T Set.univ b σ (fKEps Rpos k ε) ξ n θ ℓ) 2 P :=
  fun ℓ hℓ ↦ (thetaScheme_truncated_memLp_both hB hc hT hne hA hε ξ hn hh hθ0 hθ1 ℓ hℓ).1

/-- $L^2(P)$ integrability of `fKEps` evaluated along the truncated $\theta$-scheme. -/
theorem thetaScheme_truncated_fKEps_memLp_two {Ω : Type*} [MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {P : Measure Ω}
    {B : Fin r → ℝ≥0 → Ω → ℝ} (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    {Rpos : Finset (EuclideanSpace ℝ (Fin d))} {T : ℝ≥0} (hT : 0 < T)
    {b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {k : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ}
    (hne : Rpos.Nonempty) (hA : Assump1 Rpos T b σ k) {ε : ℝ} (hε : 0 < ε)
    (ξ : EuclideanSpace ℝ (Fin d)) {n : ℕ} (hn : 1 ≤ n)
    (hh : gridStep T n < ε ^ 2 / LK Rpos T k)
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1 / 2) :
    ∀ ℓ ≤ n, MemLp (fun ω ↦ fKEps Rpos k ε (gridTime T n ℓ)
      (thetaScheme B T Set.univ b σ (fKEps Rpos k ε) ξ n θ ℓ ω)) 2 P :=
  fun ℓ hℓ ↦ (thetaScheme_truncated_memLp_both hB hc hT hne hA hε ξ hn hh hθ0 hθ1 ℓ hℓ).2

/-- Uniform $O(n^{-1/2})$ $L^2$-supremum perturbation bound comparing the truncated $\theta$-scheme
for `(bProj, sigmaProj)` against that for `(b, σ)` under `Assump1` alone. -/
theorem truncatedScheme_proj_diff_sup_L2_le
    {Ω : Type*} [MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
    {P : Measure Ω} {B : Fin r → ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t ↦ B j t ω))
    {Rpos : Finset (EuclideanSpace ℝ (Fin d))} {T : ℝ≥0} (hT : 0 < T)
    {b : ℝ≥0 → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin r) ℝ}
    {k : ℝ≥0 → EuclideanSpace ℝ (Fin d) → ℝ}
    (hne : Rpos.Nonempty) (hA : Assump1 Rpos T b σ k)
    {ξ : EuclideanSpace ℝ (Fin d)} (hξ : ξ ∈ openWeylChamber Rpos)
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)}
    (hX : IsRadialDunklSolution hB Rpos T b σ k ξ X)
    {c : ℝ} (hc1 : 1 < c) {θ₀ : ℝ} (hθ₀ : θ₀ ∈ Set.Ico 0 (1 / 2))
    {C₂ : ℝ} (hC₂ : 0 ≤ C₂)
    (hY'_err : ∀ n : ℕ, 1 ≤ n → ∀ θ ∈ Set.Icc 0 θ₀, ∀ ℓ ≤ n,
      let εn := c * Real.sqrt (LK Rpos T k * gridStep T n)
      ∫ ω, ‖X (gridTime T n ℓ) ω -
        thetaScheme B T Set.univ (bProj Rpos ξ b) (sigmaProj Rpos ξ σ)
          (fKEps Rpos k εn) ξ n θ ℓ ω‖ ^ 2 ∂P ≤ C₂ / (n : ℝ)) :
    ∃ C > 0, ∀ n : ℕ, ∀ hn : 1 ≤ n, ∀ θ ∈ Set.Icc 0 θ₀,
      let εn := c * Real.sqrt (LK Rpos T k * gridStep T n)
      let Y' := thetaScheme B T Set.univ (bProj Rpos ξ b) (sigmaProj Rpos ξ σ)
        (fKEps Rpos k εn) ξ n θ
      let Y := thetaScheme B T Set.univ b σ (fKEps Rpos k εn) ξ n θ
      Integrable (fun ω ↦ (Finset.Icc 1 n).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩
        (fun ℓ ↦ ‖Y' ℓ ω - Y ℓ ω‖ ^ 2)) P ∧
      Real.sqrt (∫ ω, (Finset.Icc 1 n).sup' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩
        (fun ℓ ↦ ‖Y' ℓ ω - Y ℓ ω‖ ^ 2) ∂P) ≤ C / Real.sqrt n := by
  have := hB.isProbabilityMeasure
  have hA' := assump1_proj hA hξ
  obtain ⟨hX_ch, hX_sde⟩ := (isRadialDunklSolution_iff hB Rpos T b σ k ξ X).mp hX
  rcases hA.b_lip with ⟨Lb, hLb_nn, hLb⟩
  rcases hA.sigma_lip with ⟨Lσ, hLσ_nn, hLσ⟩
  rcases hA.frobNorm_sigma_bdd hne with ⟨Mσ, hMσ_nn, hMσ⟩
  have hLK_pos : 0 < LK Rpos T k := by
    obtain ⟨α₀, hα₀⟩ := hne
    have hα₀_ne : α₀ ≠ 0 := fun h0 ↦ by
      have hp := (mem_openWeylChamber_iff.mp hξ) α₀ hα₀
      rw [h0, inner_zero_left] at hp; exact lt_irrefl 0 hp
    exact hA.LK_pos ⟨α₀, hα₀, hα₀_ne⟩
  let b' := bProj Rpos ξ b
  let σ' := sigmaProj Rpos ξ σ
  let α_rate : ℝ := (2 * Lb + 1) + 3 * thetaYoungFactor θ₀ * (Lb ^ 2 * (T : ℝ) + 2 * Lσ ^ 2)
  let β_force : ℝ := 3 * thetaYoungFactor θ₀ * (Lb ^ 2 * (T : ℝ) + 2 * Lσ ^ 2) + Lb ^ 2
  let K_pt : ℝ := (T : ℝ) * β_force * C₂ * Real.exp (α_rate * (T : ℝ))
  let K_sup : ℝ := 2 * (α_rate * (T : ℝ) * K_pt + (T : ℝ) * β_force * C₂) +
    324 * (2 * Lσ ^ 2 * (T : ℝ) * (K_pt + C₂))
  let C : ℝ := Real.sqrt (2 * K_sup) + 1
  have hα_nn : 0 ≤ α_rate := by have h1 := one_le_thetaYoungFactor hθ₀.2; positivity
  have hβ_nn : 0 ≤ β_force := by have h1 := one_le_thetaYoungFactor hθ₀.2; positivity
  have hKpt_nn : 0 ≤ K_pt := by positivity
  have hKsup_nn : 0 ≤ K_sup := by positivity
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, fun n hn θ hθ ↦ ?_⟩
  set εn : ℝ := c * Real.sqrt (LK Rpos T k * gridStep T n)
  set Δt : ℝ := gridStep T n
  have hΔt_pos : 0 < Δt := gridStep_pos hT hn
  have hc0 : 0 < c := by linarith
  have hεn_pos : 0 < εn := mul_pos hc0 (Real.sqrt_pos.mpr (mul_pos hLK_pos hΔt_pos))
  have hh : Δt < εn ^ 2 / LK Rpos T k := by
    have hεn_sq : εn ^ 2 = c ^ 2 * (LK Rpos T k * Δt) := by
      dsimp only [εn, Δt]; rw [mul_pow, Real.sq_sqrt (mul_pos hLK_pos hΔt_pos).le]
    rw [hεn_sq, lt_div_iff₀ hLK_pos]
    have hc2 : 1 < c ^ 2 := by nlinarith
    nlinarith [mul_pos hLK_pos hΔt_pos]
  have hθ0 : 0 ≤ θ := hθ.1
  have hθ_le : θ ≤ θ₀ := hθ.2
  have hθ1 : θ < 1 / 2 := hθ_le.trans_lt hθ₀.2
  have hn_pos_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hT_eq : (n : ℝ) * Δt = (T : ℝ) := by
    dsimp only [Δt]; rw [gridStep_def, mul_div_cancel₀ _ hn_pos_r.ne']
  let Y' : ℕ → Ω → EuclideanSpace ℝ (Fin d) :=
    thetaScheme B T Set.univ b' σ' (fKEps Rpos k εn) ξ n θ
  let Y : ℕ → Ω → EuclideanSpace ℝ (Fin d) :=
    thetaScheme B T Set.univ b σ (fKEps Rpos k εn) ξ n θ
  let e : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun ℓ ω ↦ Y' ℓ ω - Y ℓ ω
  let Rg : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun ℓ ω ↦
    Δt • (fKEps Rpos k εn (gridTime T n ℓ) (Y' ℓ ω) -
      fKEps Rpos k εn (gridTime T n ℓ) (Y ℓ ω))
  let Rb : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun m ω ↦
    Δt • (b (gridTime T n m) (Y' m ω) - b (gridTime T n m) (Y m ω))
  let δb : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun m ω ↦
    Δt • (b' (gridTime T n m) (Y' m ω) - b (gridTime T n m) (Y' m ω))
  let Mincr : ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun m ω ↦
    WithLp.toLp 2 ((σ' (gridTime T n m) (Y' m ω) - σ (gridTime T n m) (Y m ω)).mulVec
      (brownianIncr B T n m ω).ofLp)
  have hY'_sm (ℓ : ℕ) (hℓ : ℓ ≤ n) : StronglyMeasurable[ℱ (gridTime T n ℓ)] (Y' ℓ) :=
    thetaScheme_truncated_stronglyMeasurable hB hT hA' hεn_pos ξ hn hh hθ0 hθ1 ℓ hℓ
  have hY_sm (ℓ : ℕ) (hℓ : ℓ ≤ n) : StronglyMeasurable[ℱ (gridTime T n ℓ)] (Y ℓ) :=
    thetaScheme_truncated_stronglyMeasurable hB hT hA hεn_pos ξ hn hh hθ0 hθ1 ℓ hℓ
  have he_sm (ℓ : ℕ) (hℓ : ℓ ≤ n) : StronglyMeasurable[ℱ (gridTime T n ℓ)] (e ℓ) :=
    (hY'_sm ℓ hℓ).sub (hY_sm ℓ hℓ)
  have hY'_lp (ℓ : ℕ) (hℓ : ℓ ≤ n) : MemLp (Y' ℓ) 2 P :=
    thetaScheme_truncated_memLp_two hB hc hT hne hA' hεn_pos ξ hn hh hθ0 hθ1 ℓ hℓ
  have hY_lp (ℓ : ℕ) (hℓ : ℓ ≤ n) : MemLp (Y ℓ) 2 P :=
    thetaScheme_truncated_memLp_two hB hc hT hne hA hεn_pos ξ hn hh hθ0 hθ1 ℓ hℓ
  have he_lp (ℓ : ℕ) (hℓ : ℓ ≤ n) : MemLp (e ℓ) 2 P := (hY'_lp ℓ hℓ).sub (hY_lp ℓ hℓ)
  have he_sq_int (ℓ : ℕ) (hℓ : ℓ ≤ n) : Integrable (fun ω ↦ ‖e ℓ ω‖ ^ 2) P :=
    (he_lp ℓ hℓ).norm.integrable_sq
  have he_coord_sm (m : ℕ) (hm : m ≤ n) (i : Fin d) :
      StronglyMeasurable[ℱ (gridTime T n m)] (fun ω ↦ (e m ω).ofLp i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).comp_stronglyMeasurable (he_sm m hm)
  have he_coord_lp (m : ℕ) (hm : m ≤ n) (i : Fin d) :
      MemLp (fun ω ↦ (e m ω).ofLp i) 2 P :=
    (he_lp m hm).norm.mono ((he_coord_sm m hm i).mono (ℱ.le _)).aestronglyMeasurable
      (.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, Real.norm_of_nonneg (norm_nonneg _)]
        exact PiLp.norm_apply_le (e m ω) i)
  have hRg_lp (ℓ : ℕ) (hℓ : ℓ ≤ n) : MemLp (Rg ℓ) 2 P :=
    ((thetaScheme_truncated_fKEps_memLp_two hB hc hT hne hA' hεn_pos ξ hn hh hθ0 hθ1 ℓ hℓ).sub
      (thetaScheme_truncated_fKEps_memLp_two hB hc hT hne hA hεn_pos ξ hn hh hθ0 hθ1
        ℓ hℓ)).const_smul Δt
  have hIcc0_ne : (Finset.Icc 0 n).Nonempty := ⟨0, Finset.left_mem_Icc.mpr (Nat.zero_le n)⟩
  have hIcc1_ne : (Finset.Icc 1 n).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩
  have hE_int : Integrable (fun ω ↦ (Finset.Icc 0 n).sup' hIcc0_ne (fun ℓ ↦ ‖e ℓ ω‖ ^ 2)) P :=
    (integrable_finsetSum (Finset.Icc 0 n) fun ℓ hℓ ↦
      he_sq_int ℓ (Finset.mem_Icc.mp hℓ).2).mono'
      (stronglyMeasurable_finset_sup' (Finset.Icc 0 n) hIcc0_ne fun ℓ hℓ ↦
        ((he_sm ℓ (Finset.mem_Icc.mp hℓ).2).mono (ℱ.le _)).norm.pow 2).aestronglyMeasurable
      (.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg ((sq_nonneg _).trans (Finset.le_sup' (fun ℓ ↦ ‖e ℓ ω‖ ^ 2)
          (Finset.left_mem_Icc.mpr (Nat.zero_le n))))]
        exact Finset.sup'_le hIcc0_ne _ fun ℓ hℓ ↦
          Finset.single_le_sum (fun m _ ↦ sq_nonneg (‖e m ω‖)) hℓ)
  have hE1_int : Integrable (fun ω ↦ (Finset.Icc 1 n).sup' hIcc1_ne (fun ℓ ↦ ‖e ℓ ω‖ ^ 2)) P :=
    hE_int.mono' (stronglyMeasurable_finset_sup' (Finset.Icc 1 n) hIcc1_ne fun ℓ hℓ ↦
        ((he_sm ℓ (Finset.mem_Icc.mp hℓ).2).mono (ℱ.le _)).norm.pow 2).aestronglyMeasurable
      (.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg ((sq_nonneg _).trans (Finset.le_sup' (fun ℓ ↦ ‖e ℓ ω‖ ^ 2)
          (Finset.mem_Icc.mpr ⟨le_rfl, hn⟩)))]
        exact Finset.sup'_le hIcc1_ne _ fun ℓ hℓ ↦ Finset.le_sup' (fun ℓ ↦ ‖e ℓ ω‖ ^ 2)
          (Finset.mem_Icc.mpr ⟨Nat.zero_le ℓ, (Finset.mem_Icc.mp hℓ).2⟩))
  have hE1_le_E0 : ∫ ω, (Finset.Icc 1 n).sup' hIcc1_ne (fun ℓ ↦ ‖e ℓ ω‖ ^ 2) ∂P ≤
      ∫ ω, (Finset.Icc 0 n).sup' hIcc0_ne (fun ℓ ↦ ‖e ℓ ω‖ ^ 2) ∂P :=
    integral_mono hE1_int hE_int fun ω ↦ Finset.sup'_le hIcc1_ne _ fun ℓ hℓ ↦
      Finset.le_sup' (fun ℓ ↦ ‖e ℓ ω‖ ^ 2)
        (Finset.mem_Icc.mpr ⟨Nat.zero_le ℓ, (Finset.mem_Icc.mp hℓ).2⟩)
  have he0 : ∀ ω, e 0 ω = 0 := fun ω ↦ by simp [e, Y', Y, thetaScheme_zero]
  have hRg0 : ∀ ω, Rg 0 ω = 0 := fun ω ↦ by simp [Rg, Y', Y, thetaScheme_zero]
  have hX_Y'_int (m : ℕ) (hm : m ≤ n) :
      Integrable (fun ω ↦ ‖X (gridTime T n m) ω - Y' m ω‖ ^ 2) P := by
    have hX_lp : MemLp (X (gridTime T n m)) 2 P := by
      have hX_mom := radialDunkl_moment_bound hB hc hA hne hX (by norm_num : (0 : ℝ) < 2)
      have hm_sm : StronglyMeasurable (X (gridTime T n m)) :=
        ((hX_sde.isStronglyPredictable.stronglyAdapted (gridTime T n m)).mono
          (ℱ.le _)).measurable.stronglyMeasurable
      rw [memLp_two_iff_integrable_sq_norm hm_sm.aestronglyMeasurable]
      refine hX_mom.mono' (hm_sm.norm.pow 2).aestronglyMeasurable ?_
      filter_upwards [hX_sde.ae_continuous] with ω hcX
      rw [Real.norm_of_nonneg (sq_nonneg _), ← Real.rpow_two]
      have hbdd : BddAbove ((fun t ↦ ‖X t ω‖) '' Set.Icc 0 T) :=
        (isCompact_Icc.image hcX.norm).bddAbove
      have hle := le_csSup hbdd ⟨gridTime T n m, ⟨zero_le, gridTime_le_T hm⟩, rfl⟩
      exact Real.rpow_le_rpow (norm_nonneg _) hle (by norm_num)
    exact (hX_lp.sub (hY'_lp m hm)).norm.integrable_sq
  have hX_Y'_err_bd (m : ℕ) (hm : m ≤ n) :
      ∫ ω, ‖X (gridTime T n m) ω - Y' m ω‖ ^ 2 ∂P ≤ C₂ / (n : ℝ) :=
    hY'_err n hn θ hθ m hm
  have hfrob_diff_ae (m : ℕ) (hm : m < n) : ∀ᵐ ω ∂P,
      frobNorm (σ' (gridTime T n m) (Y' m ω) - σ (gridTime T n m) (Y m ω)) ^ 2 ≤
        2 * Lσ ^ 2 * ‖X (gridTime T n m) ω - Y' m ω‖ ^ 2 + 2 * Lσ ^ 2 * ‖e m ω‖ ^ 2 := by
    filter_upwards [hX_ch] with ω hω_ch
    have htm : gridTime T n m ≤ T := gridTime_le_T hm.le
    have hXmem : X (gridTime T n m) ω ∈ closedWeylChamber Rpos :=
      openWeylChamber_subset_closedWeylChamber Rpos (hω_ch (gridTime T n m) htm)
    have h1 : frobNorm (σ' (gridTime T n m) (Y' m ω) - σ (gridTime T n m) (Y' m ω)) ≤
        Lσ * ‖X (gridTime T n m) ω - Y' m ω‖ := by
      dsimp only [σ']
      rw [sigmaProj_apply]
      have hlip := hLσ (gridTime T n m) htm (chamberProj Rpos ξ (Y' m ω)) (Y' m ω)
      have hproj := chamberProj_norm_sub_le hξ (Y' m ω) hXmem
      rw [norm_sub_rev (Y' m ω)] at hproj
      rw [norm_sub_rev (X (gridTime T n m) ω)]
      exact hlip.trans (mul_le_mul_of_nonneg_left hproj hLσ_nn)
    have h2 : frobNorm (σ (gridTime T n m) (Y' m ω) - σ (gridTime T n m) (Y m ω)) ≤
        Lσ * ‖e m ω‖ :=
      hLσ (gridTime T n m) htm (Y' m ω) (Y m ω)
    have hsplit : σ' (gridTime T n m) (Y' m ω) - σ (gridTime T n m) (Y m ω) =
        (σ' (gridTime T n m) (Y' m ω) - σ (gridTime T n m) (Y' m ω)) +
          (σ (gridTime T n m) (Y' m ω) - σ (gridTime T n m) (Y m ω)) := by
      ext i j; simp only [Matrix.sub_apply, Matrix.add_apply]; ring
    have htri : frobNorm (σ' (gridTime T n m) (Y' m ω) - σ (gridTime T n m) (Y m ω)) ≤
        Lσ * ‖X (gridTime T n m) ω - Y' m ω‖ + Lσ * ‖e m ω‖ := by
      rw [hsplit]; exact (frobNorm_add_le _ _).trans (add_le_add h1 h2)
    have hsq := pow_le_pow_left₀ (frobNorm_nonneg _) htri 2
    nlinarith [sq_nonneg (Lσ * ‖X (gridTime T n m) ω - Y' m ω‖ - Lσ * ‖e m ω‖)]
  have hδb_ae (m : ℕ) (hm : m < n) : ∀ᵐ ω ∂P,
      ‖δb m ω‖ ^ 2 ≤ Lb ^ 2 * Δt ^ 2 * ‖X (gridTime T n m) ω - Y' m ω‖ ^ 2 := by
    filter_upwards [hX_ch] with ω hω_ch
    have htm : gridTime T n m ≤ T := gridTime_le_T hm.le
    have hXmem : X (gridTime T n m) ω ∈ closedWeylChamber Rpos :=
      openWeylChamber_subset_closedWeylChamber Rpos (hω_ch (gridTime T n m) htm)
    have h1 : ‖b' (gridTime T n m) (Y' m ω) - b (gridTime T n m) (Y' m ω)‖ ≤
        Lb * ‖X (gridTime T n m) ω - Y' m ω‖ := by
      dsimp only [b']
      rw [bProj_apply]
      have hlip := hLb (gridTime T n m) htm (chamberProj Rpos ξ (Y' m ω)) (Y' m ω)
      have hproj := chamberProj_norm_sub_le hξ (Y' m ω) hXmem
      rw [norm_sub_rev (Y' m ω)] at hproj
      rw [norm_sub_rev (X (gridTime T n m) ω)]
      exact hlip.trans (mul_le_mul_of_nonneg_left hproj hLb_nn)
    have h2 : ‖δb m ω‖ ≤ Δt * (Lb * ‖X (gridTime T n m) ω - Y' m ω‖) := by
      dsimp only [δb]
      rw [norm_smul, Real.norm_of_nonneg hΔt_pos.le]
      exact mul_le_mul_of_nonneg_left h1 hΔt_pos.le
    exact (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans_eq (by ring)
  let Z_coeff (m : ℕ) (i : Fin d) (j : Fin r) (ω : Ω) : ℝ :=
    σ' (gridTime T n m) (Y' m ω) i j - σ (gridTime T n m) (Y m ω) i j
  let τ_step (m k : ℕ) : ℝ≥0 := if k = 0 then gridTime T n m else gridTime T n (m + 1)
  let K_step (m : ℕ) (i : Fin d) (j : Fin r) : ℝ≥0 → Ω → ℝ :=
    simpleHolding (τ_step m) 1 (fun _ ↦ Z_coeff m i j)
  have hK_step_if (m : ℕ) (i : Fin d) (j : Fin r) (s : ℝ≥0) (ω : Ω) :
      K_step m i j s ω =
        if gridTime T n m < s ∧ s ≤ gridTime T n (m + 1) then Z_coeff m i j ω else 0 := by
    simp [K_step, simpleHolding_def, τ_step, Set.indicator_apply, Set.mem_Ioc]
  have hZ_sm_lp (m : ℕ) (hm : m < n) (i : Fin d) (j : Fin r) :
      StronglyMeasurable[ℱ (gridTime T n m)] (Z_coeff m i j) ∧ MemLp (Z_coeff m i j) 2 P := by
    let tm := gridTime T n m
    have hsm : StronglyMeasurable[ℱ tm] (Z_coeff m i j) := by
      let _ : MeasurableSpace Ω := ℱ tm
      have hm1 : Measurable (fun ω ↦ σ' tm (Y' m ω) i j) :=
        ((hA'.sigma_meas i j).comp (measurable_const.prodMk measurable_id)).comp
          (hY'_sm m hm.le).measurable
      have hm2 : Measurable (fun ω ↦ σ tm (Y m ω) i j) :=
        ((hA.sigma_meas i j).comp (measurable_const.prodMk measurable_id)).comp
          (hY_sm m hm.le).measurable
      exact (hm1.sub hm2).stronglyMeasurable
    have hlp : MemLp (Z_coeff m i j) 2 P := by
      refine (memLp_const (2 * Mσ)).mono (hsm.mono (ℱ.le tm)).aestronglyMeasurable
        (.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs]
      have h1 : |σ' tm (Y' m ω) i j| ≤ Mσ := by
        dsimp only [σ']
        rw [sigmaProj_apply]
        exact (abs_entry_le_frobNorm _ i j).trans (hMσ tm (gridTime_le_T hm.le) _)
      have h2 : |σ tm (Y m ω) i j| ≤ Mσ :=
        (abs_entry_le_frobNorm _ i j).trans (hMσ tm (gridTime_le_T hm.le) _)
      calc |Z_coeff m i j ω|
          ≤ |σ' tm (Y' m ω) i j| + |σ tm (Y m ω) i j| := abs_sub _ _
        _ ≤ Mσ + Mσ := add_le_add h1 h2
        _ = 2 * Mσ := by ring
        _ = ‖2 * Mσ‖ := (Real.norm_of_nonneg (by positivity)).symm
    exact ⟨hsm, hlp⟩
  have hK_step_bi (m : ℕ) (hm : m < n) (i : Fin d) (j : Fin r) :
      BrownianIntegrable ℱ P (K_step m i j) := by
    obtain ⟨hsm, hlp⟩ := hZ_sm_lp m hm i j
    exact brownianIntegrable_simpleHolding
      (fun k hk ↦ by rw [Nat.lt_one_iff.mp hk]; exact hsm) (fun _ _ ↦ hlp)
  have hRb_lp (m : ℕ) (hm : m < n) :
      MemLp (Rb m) 2 P ∧ ∫ ω, ‖Rb m ω‖ ^ 2 ∂P ≤ Lb ^ 2 * Δt ^ 2 * ∫ ω, ‖e m ω‖ ^ 2 ∂P := by
    have hRb_sm : StronglyMeasurable (Rb m) := by
      let _ : MeasurableSpace Ω := ℱ (gridTime T n m)
      have h1 : Measurable (fun ω ↦ b (gridTime T n m) (Y' m ω)) :=
        (hA.b_meas.comp (measurable_const.prodMk measurable_id)).comp (hY'_sm m hm.le).measurable
      have h2 : Measurable (fun ω ↦ b (gridTime T n m) (Y m ω)) :=
        (hA.b_meas.comp (measurable_const.prodMk measurable_id)).comp (hY_sm m hm.le).measurable
      exact (((h1.sub h2).const_smul Δt).stronglyMeasurable).mono (ℱ.le _)
    have hpw (ω : Ω) : ‖Rb m ω‖ ≤ Δt * Lb * ‖e m ω‖ := by
      dsimp only [Rb]
      rw [norm_smul, Real.norm_of_nonneg hΔt_pos.le, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hLb (gridTime T n m) (gridTime_le_T hm.le) _ _) hΔt_pos.le
    have hlp : MemLp (Rb m) 2 P :=
      ((he_lp m hm.le).norm.const_mul (Δt * Lb)).mono hRb_sm.aestronglyMeasurable
        (.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg hΔt_pos.le hLb_nn)
            (norm_nonneg _))]
          exact hpw ω)
    have hbd : ∫ ω, ‖Rb m ω‖ ^ 2 ∂P ≤ Lb ^ 2 * Δt ^ 2 * ∫ ω, ‖e m ω‖ ^ 2 ∂P := by
      refine (integral_mono hlp.norm.integrable_sq
        ((he_sq_int m hm.le).const_mul (Lb ^ 2 * Δt ^ 2)) fun ω ↦ ?_).trans_eq
          (integral_const_mul _ _)
      exact (pow_le_pow_left₀ (norm_nonneg _) (hpw ω) 2).trans_eq (by ring)
    exact ⟨hlp, hbd⟩
  have hδb_lp (m : ℕ) (hm : m < n) :
      MemLp (δb m) 2 P ∧ ∫ ω, ‖δb m ω‖ ^ 2 ∂P ≤ Lb ^ 2 * Δt ^ 2 * (C₂ / (n : ℝ)) := by
    have hδb_sm : StronglyMeasurable (δb m) := by
      let _ : MeasurableSpace Ω := ℱ (gridTime T n m)
      have h1 : Measurable (fun ω ↦ b' (gridTime T n m) (Y' m ω)) :=
        (hA'.b_meas.comp (measurable_const.prodMk measurable_id)).comp (hY'_sm m hm.le).measurable
      have h2 : Measurable (fun ω ↦ b (gridTime T n m) (Y' m ω)) :=
        (hA.b_meas.comp (measurable_const.prodMk measurable_id)).comp (hY'_sm m hm.le).measurable
      exact (((h1.sub h2).const_smul Δt).stronglyMeasurable).mono (ℱ.le _)
    have hdom : Integrable (fun ω ↦ Lb ^ 2 * Δt ^ 2 * ‖X (gridTime T n m) ω - Y' m ω‖ ^ 2) P :=
      (hX_Y'_int m hm.le).const_mul (Lb ^ 2 * Δt ^ 2)
    have hsq_int : Integrable (fun ω ↦ ‖δb m ω‖ ^ 2) P :=
      hdom.mono' (hδb_sm.norm.pow 2).aestronglyMeasurable ((hδb_ae m hm).mono fun ω hω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hω)
    have hlp : MemLp (δb m) 2 P :=
      (memLp_two_iff_integrable_sq_norm hδb_sm.aestronglyMeasurable).mpr hsq_int
    have hbd : ∫ ω, ‖δb m ω‖ ^ 2 ∂P ≤ Lb ^ 2 * Δt ^ 2 * (C₂ / (n : ℝ)) :=
      ((integral_mono_ae hsq_int hdom (hδb_ae m hm)).trans_eq (integral_const_mul _ _)).trans
        (mul_le_mul_of_nonneg_left (hX_Y'_err_bd m hm.le) (by positivity))
    exact ⟨hlp, hbd⟩
  have hMincr_ae (m : ℕ) (hm : m < n) (i : Fin d) :
      (fun ω ↦ (Mincr m ω).ofLp i) =ᵐ[P]
        indepMultiIto hB (K_step m i) (gridTime T n (m + 1)) := by
    set tm := gridTime T n m; set tm1 := gridTime T n (m + 1)
    have htm_le : tm ≤ tm1 := gridTime_mono T n (Nat.le_succ m)
    have hch (j : Fin r) :
        (hB.coord_isFilteredPreBrownianReal j).itoIntegral (K_step m i j) tm1 =ᵐ[P]
          fun ω ↦ Z_coeff m i j ω * (B j tm1 ω - B j tm ω) := by
      let hW := hB.coord_isFilteredPreBrownianReal j
      obtain ⟨hsm, hlp⟩ := hZ_sm_lp m hm i j
      filter_upwards [(hW.itoIntegral_simpleHolding_indist (hc j) (τ := τ_step m) (n := 1)
        (a := fun _ ↦ Z_coeff m i j) (fun _ _ _ _ hab ↦ by
          dsimp only [τ_step]; split_ifs <;> first | exact le_rfl | exact htm_le | (exfalso; omega))
        (fun k hk ↦ by rw [Nat.lt_one_iff.mp hk]; exact hsm)
        (fun _ _ ↦ hlp)).ae_eq_eval tm1] with ω hsg
      rw [hsg]; simp [simpleGains_def, τ_step, min_eq_left htm_le, tm, tm1]
    filter_upwards [ae_all_iff.mpr hch] with ω hω
    simp only [indepMultiIto_apply, Mincr, Matrix.mulVec, dotProduct, brownianIncr_ofLp,
      Matrix.sub_apply]
    exact Finset.sum_congr rfl fun j _ ↦ (hω j).symm
  have hMincr_lp (m : ℕ) (hm : m < n) :
      MemLp (Mincr m) 2 P ∧
      ∫ ω, ‖Mincr m ω‖ ^ 2 ∂P ≤
        Δt * (2 * Lσ ^ 2 * (C₂ / (n : ℝ)) + 2 * Lσ ^ 2 * ∫ ω, ‖e m ω‖ ^ 2 ∂P) := by
    set tm := gridTime T n m; set tm1 := gridTime T n (m + 1)
    have htm_le : tm ≤ tm1 := gridTime_mono T n (Nat.le_succ m)
    have hMi_lp (i : Fin d) : MemLp (indepMultiIto hB (K_step m i) tm1) 2 P :=
      hB.memLp_indepMultiIto hc (hK_step_bi m hm i) tm1
    have hM_lp : MemLp (Mincr m) 2 P :=
      memLp_two_toLp_of_coord fun i ↦ (hMi_lp i).ae_eq (hMincr_ae m hm i).symm
    refine ⟨hM_lp, ?_⟩
    have hito_eq (i : Fin d) (j : Fin r) (ω : Ω) :
        itoQuadVar (K_step m i j) tm1 ω = Δt * (Z_coeff m i j ω) ^ 2 := by
      rw [itoQuadVar_apply, show (fun s ↦ (K_step m i j s ω) ^ 2) =
        fun s ↦ (if tm < s ∧ s ≤ tm1 then Z_coeff m i j ω else 0) ^ 2 from funext fun s ↦ by
          rw [hK_step_if],
        setIntegral_Ioc_indicator_sq tm tm1 tm1 le_rfl, setIntegral_const, Measure.real,
        nnvolume_Ioc, ENNReal.coe_toReal, NNReal.coe_sub htm_le, gridTime_succ_sub, smul_eq_mul]
    have hint_z (i : Fin d) (j : Fin r) : Integrable (fun ω ↦ Δt * (Z_coeff m i j ω) ^ 2) P :=
      (hZ_sm_lp m hm i j).2.integrable_sq.const_mul Δt
    have hnorm_eq : ∫ ω, ‖Mincr m ω‖ ^ 2 ∂P =
        ∫ ω, Δt * frobNorm (σ' tm (Y' m ω) - σ tm (Y m ω)) ^ 2 ∂P := by
      have h1 : (fun ω ↦ ‖Mincr m ω‖ ^ 2) = fun ω ↦ ∑ i : Fin d, (Mincr m ω).ofLp i ^ 2 :=
        funext fun ω ↦ by rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
      rw [h1, integral_finsetSum _ fun i _ ↦
        ((hMi_lp i).ae_eq (hMincr_ae m hm i).symm).integrable_sq]
      have hsum_eq : ∑ i : Fin d, ∫ ω, (Mincr m ω).ofLp i ^ 2 ∂P =
          ∫ ω, ∑ i : Fin d, ∑ j : Fin r, Δt * (Z_coeff m i j ω) ^ 2 ∂P := by
        rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_z i j]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hsq_eq : (fun ω ↦ (Mincr m ω).ofLp i ^ 2) =ᵐ[P]
            fun ω ↦ indepMultiIto hB (K_step m i) tm1 ω ^ 2 :=
          (hMincr_ae m hm i).mono fun ω hω ↦ by simp only; dsimp only at hω; rw [hω]
        rw [integral_congr_ae hsq_eq, hB.integral_sq_indepMultiIto hc (hK_step_bi m hm i) tm1]
        exact integral_congr_ae (.of_forall fun ω ↦ by simp only [multiItoQuadVar_apply, hito_eq])
      rw [hsum_eq]; refine integral_congr_ae (.of_forall fun ω ↦ ?_)
      dsimp only; rw [frobNorm_sq, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [Finset.mul_sum]; simp only [Z_coeff, Matrix.sub_apply]; rfl
    rw [hnorm_eq]
    have hdom1 : Integrable (fun ω ↦ 2 * Lσ ^ 2 * ‖X tm ω - Y' m ω‖ ^ 2) P :=
      (hX_Y'_int m hm.le).const_mul (2 * Lσ ^ 2)
    have hdom2 : Integrable (fun ω ↦ 2 * Lσ ^ 2 * ‖e m ω‖ ^ 2) P :=
      (he_sq_int m hm.le).const_mul (2 * Lσ ^ 2)
    have hdom : Integrable (fun ω ↦
        Δt * (2 * Lσ ^ 2 * ‖X tm ω - Y' m ω‖ ^ 2 + 2 * Lσ ^ 2 * ‖e m ω‖ ^ 2)) P :=
      (hdom1.add hdom2).const_mul Δt
    have hint_lhs : Integrable (fun ω ↦ Δt * frobNorm (σ' tm (Y' m ω) - σ tm (Y m ω)) ^ 2) P :=
      (integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_z i j).congr
        (.of_forall fun ω ↦ by
          dsimp only; rw [frobNorm_sq, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by
            rw [Finset.mul_sum]; simp only [Z_coeff, Matrix.sub_apply]; rfl)
    refine (integral_mono_ae hint_lhs hdom ((hfrob_diff_ae m hm).mono fun ω hω ↦
      mul_le_mul_of_nonneg_left hω hΔt_pos.le)).trans ?_
    rw [integral_const_mul, integral_add hdom1 hdom2, integral_const_mul, integral_const_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left
      (hX_Y'_err_bd m hm.le) (mul_nonneg zero_le_two (sq_nonneg Lσ))) le_rfl) hΔt_pos.le
  have hM_ortho (m : ℕ) (hm : m < n) : ∫ ω, ⟪e m ω, Mincr m ω⟫_ℝ ∂P = 0 := by
    set tm1 := gridTime T n (m + 1)
    have hterm (i : Fin d) (j : Fin r) :
        ∫ ω, (e m ω).ofLp i * (hB.coord_isFilteredPreBrownianReal j).itoIntegral
          (K_step m i j) tm1 ω ∂P = 0 :=
      integral_mul_itoIntegral_eq_zero (hB.coord_isFilteredPreBrownianReal j) (hc j)
        (gridTime_mono T n (Nat.le_succ m)) (he_coord_sm m hm.le i) (he_coord_lp m hm.le i)
        (hK_step_bi m hm i j) fun u ω hu ↦ by
          rw [hK_step_if m i j u ω]
          exact ite_eq_right fun h ↦ absurd (hu.trans_lt h.1) (lt_irrefl _)
    have hint_coord (i : Fin d) : Integrable (fun ω ↦ (e m ω).ofLp i * (Mincr m ω).ofLp i) P :=
      (he_coord_lp m hm.le i).integrable_mul
        ((hB.memLp_indepMultiIto hc (hK_step_bi m hm i) tm1).ae_eq (hMincr_ae m hm i).symm)
    have hinner_eq : (fun ω ↦ ⟪e m ω, Mincr m ω⟫_ℝ) =
        fun ω ↦ ∑ i : Fin d, (e m ω).ofLp i * (Mincr m ω).ofLp i := by
      ext ω; rw [PiLp.inner_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [RCLike.inner_apply, conj_trivial, mul_comm]
    rw [hinner_eq, integral_finsetSum _ fun i _ ↦ hint_coord i]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hint_j (j : Fin r) : Integrable (fun ω ↦ (e m ω).ofLp i *
        (hB.coord_isFilteredPreBrownianReal j).itoIntegral (K_step m i j) tm1 ω) P :=
      (he_coord_lp m hm.le i).integrable_mul
        ((hB.coord_isFilteredPreBrownianReal j).memLp_itoIntegral (hc j)
          (hK_step_bi m hm i j) tm1)
    have hae_i : (fun ω ↦ (e m ω).ofLp i * (Mincr m ω).ofLp i) =ᵐ[P]
        fun ω ↦ ∑ j : Fin r, (e m ω).ofLp i *
          (hB.coord_isFilteredPreBrownianReal j).itoIntegral (K_step m i j) tm1 ω := by
      filter_upwards [hMincr_ae m hm i] with ω hω
      rw [hω, indepMultiIto_apply, Finset.mul_sum]
    rw [integral_congr_ae hae_i, integral_finsetSum _ fun j _ ↦ hint_j j]
    exact Finset.sum_eq_zero fun j _ ↦ hterm i j
  let rem (m : ℕ) (ω : Ω) : ℝ :=
    (2 * Lb + 1) * Δt * ‖e m ω‖ ^ 2 +
      3 * thetaYoungFactor θ₀ * (‖Mincr m ω‖ ^ 2 + ‖Rb m ω‖ ^ 2 + ‖δb m ω‖ ^ 2) +
      Δt⁻¹ * ‖δb m ω‖ ^ 2
  have hrem_nn (m : ℕ) (ω : Ω) : 0 ≤ rem m ω := by
    have hY0 := zero_le_one.trans (one_le_thetaYoungFactor hθ₀.2)
    dsimp only [rem]; positivity
  have hrem_int (m : ℕ) (hm : m < n) : Integrable (rem m) P := by
    have h1 := (he_sq_int m hm.le).const_mul ((2 * Lb + 1) * Δt)
    have h2 := ((hMincr_lp m hm).1.norm.integrable_sq.add
      ((hRb_lp m hm).1.norm.integrable_sq.add (hδb_lp m hm).1.norm.integrable_sq)).const_mul
      (3 * thetaYoungFactor θ₀)
    have h3 := (hδb_lp m hm).1.norm.integrable_sq.const_mul Δt⁻¹
    have heq : rem m =
        (fun ω ↦ (2 * Lb + 1) * Δt * ‖e m ω‖ ^ 2) +
        ((fun ω ↦ 3 * thetaYoungFactor θ₀ * (‖Mincr m ω‖ ^ 2 +
          (‖Rb m ω‖ ^ 2 + ‖δb m ω‖ ^ 2))) + fun ω ↦ Δt⁻¹ * ‖δb m ω‖ ^ 2) := by
      ext ω; simp only [rem, Pi.add_apply]; ring
    rw [heq]; exact h1.add (h2.add h3)
  have hrem_int_le (m : ℕ) (hm : m < n) :
      ∫ ω, rem m ω ∂P ≤ α_rate * Δt * ∫ ω, ‖e m ω‖ ^ 2 ∂P + β_force * Δt * (C₂ / (n : ℝ)) := by
    have hint_eq : ∫ ω, rem m ω ∂P =
        (2 * Lb + 1) * Δt * ∫ ω, ‖e m ω‖ ^ 2 ∂P +
          3 * thetaYoungFactor θ₀ *
            (∫ ω, ‖Mincr m ω‖ ^ 2 ∂P + ∫ ω, ‖Rb m ω‖ ^ 2 ∂P + ∫ ω, ‖δb m ω‖ ^ 2 ∂P) +
          Δt⁻¹ * ∫ ω, ‖δb m ω‖ ^ 2 ∂P := by
      have hm_int := (hMincr_lp m hm).1.norm.integrable_sq
      have hr_int := (hRb_lp m hm).1.norm.integrable_sq
      have hd_int := (hδb_lp m hm).1.norm.integrable_sq
      have hheq : ∀ ω, rem m ω = (2 * Lb + 1) * Δt * ‖e m ω‖ ^ 2 +
          (3 * thetaYoungFactor θ₀ * (‖Mincr m ω‖ ^ 2 + (‖Rb m ω‖ ^ 2 + ‖δb m ω‖ ^ 2)) +
            Δt⁻¹ * ‖δb m ω‖ ^ 2) := fun ω ↦ by simp only [rem]; ring
      have h1 : Integrable (fun ω ↦ (2 * Lb + 1) * Δt * ‖e m ω‖ ^ 2) P :=
        (he_sq_int m hm.le).const_mul _
      have hr_d : Integrable (fun ω ↦ ‖Rb m ω‖ ^ 2 + ‖δb m ω‖ ^ 2) P := hr_int.add hd_int
      have hm_rd : Integrable (fun ω ↦ ‖Mincr m ω‖ ^ 2 + (‖Rb m ω‖ ^ 2 + ‖δb m ω‖ ^ 2)) P :=
        hm_int.add hr_d
      have h2 : Integrable (fun ω ↦ 3 * thetaYoungFactor θ₀ *
          (‖Mincr m ω‖ ^ 2 + (‖Rb m ω‖ ^ 2 + ‖δb m ω‖ ^ 2))) P := hm_rd.const_mul _
      have h3 : Integrable (fun ω ↦ Δt⁻¹ * ‖δb m ω‖ ^ 2) P := hd_int.const_mul _
      have h23 : Integrable (fun ω ↦ 3 * thetaYoungFactor θ₀ *
          (‖Mincr m ω‖ ^ 2 + (‖Rb m ω‖ ^ 2 + ‖δb m ω‖ ^ 2)) + Δt⁻¹ * ‖δb m ω‖ ^ 2) P := h2.add h3
      simp_rw [hheq]
      rw [integral_add h1 h23, integral_add h2 h3, integral_const_mul, integral_const_mul,
        integral_const_mul, integral_add hm_int hr_d, integral_add hr_int hd_int]; ring
    have bM := (hMincr_lp m hm).2
    have hdt_T : Δt ≤ (T : ℝ) := gridStep_le hn
    have bRb : ∫ ω, ‖Rb m ω‖ ^ 2 ∂P ≤ Lb ^ 2 * (T : ℝ) * Δt * ∫ ω, ‖e m ω‖ ^ 2 ∂P := by
      have hnn : 0 ≤ Lb ^ 2 * Δt * ∫ ω, ‖e m ω‖ ^ 2 ∂P :=
        mul_nonneg (mul_nonneg (sq_nonneg Lb) hΔt_pos.le) (integral_nonneg fun _ ↦ sq_nonneg _)
      calc ∫ ω, ‖Rb m ω‖ ^ 2 ∂P
          ≤ Lb ^ 2 * Δt ^ 2 * ∫ ω, ‖e m ω‖ ^ 2 ∂P := (hRb_lp m hm).2
        _ = (Lb ^ 2 * Δt * ∫ ω, ‖e m ω‖ ^ 2 ∂P) * Δt := by ring
        _ ≤ (Lb ^ 2 * Δt * ∫ ω, ‖e m ω‖ ^ 2 ∂P) * (T : ℝ) :=
            mul_le_mul_of_nonneg_left hdt_T hnn
        _ = Lb ^ 2 * (T : ℝ) * Δt * ∫ ω, ‖e m ω‖ ^ 2 ∂P := by ring
    have bδb := (hδb_lp m hm).2
    have bδb_T : ∫ ω, ‖δb m ω‖ ^ 2 ∂P ≤ Lb ^ 2 * (T : ℝ) * Δt * (C₂ / (n : ℝ)) := by
      calc ∫ ω, ‖δb m ω‖ ^ 2 ∂P
          ≤ Lb ^ 2 * Δt ^ 2 * (C₂ / (n : ℝ)) := bδb
        _ = (Lb ^ 2 * Δt * (C₂ / (n : ℝ))) * Δt := by ring
        _ ≤ (Lb ^ 2 * Δt * (C₂ / (n : ℝ))) * (T : ℝ) :=
            mul_le_mul_of_nonneg_left hdt_T (by positivity)
        _ = Lb ^ 2 * (T : ℝ) * Δt * (C₂ / (n : ℝ)) := by ring
    have bδb_inv : Δt⁻¹ * ∫ ω, ‖δb m ω‖ ^ 2 ∂P ≤ Lb ^ 2 * Δt * (C₂ / (n : ℝ)) := by
      refine (mul_le_mul_of_nonneg_left bδb (inv_nonneg.mpr hΔt_pos.le)).trans_eq ?_
      field_simp [hΔt_pos.ne']
    rw [hint_eq]
    have hmul3 : 3 * thetaYoungFactor θ₀ *
        (∫ ω, ‖Mincr m ω‖ ^ 2 ∂P + ∫ ω, ‖Rb m ω‖ ^ 2 ∂P + ∫ ω, ‖δb m ω‖ ^ 2 ∂P) ≤
        3 * thetaYoungFactor θ₀ *
          (Δt * (2 * Lσ ^ 2 * (C₂ / (n : ℝ)) + 2 * Lσ ^ 2 * ∫ ω, ‖e m ω‖ ^ 2 ∂P) +
            Lb ^ 2 * (T : ℝ) * Δt * ∫ ω, ‖e m ω‖ ^ 2 ∂P +
            Lb ^ 2 * (T : ℝ) * Δt * (C₂ / (n : ℝ))) :=
      mul_le_mul_of_nonneg_left (add_le_add (add_le_add bM bRb) bδb_T)
        (mul_nonneg (by norm_num) (zero_le_one.trans (one_le_thetaYoungFactor hθ₀.2)))
    dsimp only [α_rate, β_force]; linarith
  have hstep_pw (m : ℕ) (hm : m < n) (ω : Ω) :
      ‖e (m + 1) ω‖ ^ 2 + (1 - θ) ^ 2 * ‖Rg (m + 1) ω‖ ^ 2 ≤
        ‖e m ω‖ ^ 2 + (1 - θ) ^ 2 * ‖Rg m ω‖ ^ 2 +
          2 * ⟪e m ω, Mincr m ω⟫_ℝ + rem m ω := by
    have hY'_eq := thetaScheme_truncated_eq (B := B) hT hA' hεn_pos ξ hn hh hθ0 hθ1 hm ω
    have hY_eq := thetaScheme_truncated_eq (B := B) hT hA hεn_pos ξ hn hh hθ0 hθ1 hm ω
    set S_err : EuclideanSpace ℝ (Fin d) := Mincr m ω + Rb m ω + δb m ω
    have hrec_eq : e (m + 1) ω - (1 - θ) • Rg (m + 1) ω = e m ω + (θ • Rg m ω + S_err) := by
      have hmv : WithLp.toLp 2 ((σ' (gridTime T n m) (Y' m ω)).mulVec
            (brownianIncr B T n m ω).ofLp) -
          WithLp.toLp 2 ((σ (gridTime T n m) (Y m ω)).mulVec
            (brownianIncr B T n m ω).ofLp) = Mincr m ω := by
        ext i
        simp only [Mincr, PiLp.sub_apply, Matrix.mulVec, dotProduct, Matrix.sub_apply, sub_mul,
          Finset.sum_sub_distrib]
      have hb_diff : Δt • b' (gridTime T n m) (Y' m ω) - Δt • b (gridTime T n m) (Y m ω) =
          δb m ω + Rb m ω := by
        rw [← smul_sub, ← smul_add]; congr 1; abel
      have hRg1_eq : ((1 - θ) * Δt) • fKEps Rpos k εn (gridTime T n (m + 1)) (Y' (m + 1) ω) -
          ((1 - θ) * Δt) • fKEps Rpos k εn (gridTime T n (m + 1)) (Y (m + 1) ω) =
          (1 - θ) • Rg (m + 1) ω := by
        simp only [Rg, smul_sub, mul_smul]
      have hRg0_eq : (θ * Δt) • fKEps Rpos k εn (gridTime T n m) (Y' m ω) -
          (θ * Δt) • fKEps Rpos k εn (gridTime T n m) (Y m ω) = θ • Rg m ω := by
        simp only [Rg, smul_sub, mul_smul]
      have hdiff : e (m + 1) ω = e m ω + Mincr m ω + (δb m ω + Rb m ω) +
          θ • Rg m ω + (1 - θ) • Rg (m + 1) ω := by
        dsimp only [e, Y', Y]; rw [hY'_eq, hY_eq]
        rw [← hmv, ← hb_diff, ← hRg0_eq, ← hRg1_eq]; abel
      rw [hdiff]; dsimp only [S_err]; abel
    have hRg_sign : ∀ ℓ ≤ n, ⟪e ℓ ω, Rg ℓ ω⟫_ℝ ≤ 0 := fun ℓ hℓ ↦ by
      dsimp only [e, Rg]; rw [real_inner_smul_right]
      exact mul_nonpos_of_nonneg_of_nonpos hΔt_pos.le
        (inner_sub_fKEps_nonpos hA hεn_pos (gridTime_le_T hℓ) (Y' ℓ ω) (Y ℓ ω))
    have hL : ‖e (m + 1) ω‖ ^ 2 + (1 - θ) ^ 2 * ‖Rg (m + 1) ω‖ ^ 2 ≤
        ‖e (m + 1) ω - (1 - θ) • Rg (m + 1) ω‖ ^ 2 := by
      conv_rhs => rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (by linarith),
        real_inner_smul_right]
      have hCross : 2 * ((1 - θ) * ⟪e (m + 1) ω, Rg (m + 1) ω⟫_ℝ) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by norm_num)
          (mul_nonpos_of_nonneg_of_nonpos (by linarith) (hRg_sign (m + 1) hm))
      linarith
    have hY_Rg : 2 * θ * ⟪Rg m ω, S_err⟫_ℝ ≤
        (1 - 2 * θ) * ‖Rg m ω‖ ^ 2 + (θ ^ 2 / (1 - 2 * θ)) * ‖S_err‖ ^ 2 := by
      have h12θ : 0 < 1 - 2 * θ := by linarith
      have h1 : 2 * θ * ⟪Rg m ω, S_err⟫_ℝ ≤ 2 * θ * (‖Rg m ω‖ * ‖S_err‖) :=
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans (abs_real_inner_le_norm _ _))
          (by linarith)
      have h2 : 0 ≤ ((1 - 2 * θ) * ‖Rg m ω‖ - θ * ‖S_err‖) ^ 2 / (1 - 2 * θ) :=
        div_nonneg (sq_nonneg _) h12θ.le
      have h3 : ((1 - 2 * θ) * ‖Rg m ω‖ - θ * ‖S_err‖) ^ 2 / (1 - 2 * θ) =
          (1 - 2 * θ) * ‖Rg m ω‖ ^ 2 + (θ ^ 2 / (1 - 2 * θ)) * ‖S_err‖ ^ 2 -
            2 * θ * (‖Rg m ω‖ * ‖S_err‖) := by field_simp [h12θ.ne']; ring
      linarith
    have hR : ‖e m ω + (θ • Rg m ω + S_err)‖ ^ 2 ≤
        ‖e m ω‖ ^ 2 + (1 - θ) ^ 2 * ‖Rg m ω‖ ^ 2 + 2 * ⟪e m ω, S_err⟫_ℝ +
          thetaYoungFactor θ₀ * ‖S_err‖ ^ 2 := by
      conv_lhs => rw [norm_add_sq_real, inner_add_right, real_inner_smul_right,
        norm_add_sq_real, norm_smul, Real.norm_of_nonneg hθ0, real_inner_smul_left]
      have hCross : 2 * (θ * ⟪e m ω, Rg m ω⟫_ℝ) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by norm_num)
          (mul_nonpos_of_nonneg_of_nonpos hθ0 (hRg_sign m hm.le))
      have hY_mul := mul_le_mul_of_nonneg_right
        (one_add_sq_div_le_thetaYoungFactor hθ0 hθ_le hθ₀.2) (sq_nonneg ‖S_err‖)
      have hθ_sq : θ ^ 2 * ‖Rg m ω‖ ^ 2 + (1 - 2 * θ) * ‖Rg m ω‖ ^ 2 =
          (1 - θ) ^ 2 * ‖Rg m ω‖ ^ 2 := by ring
      have hS_split : (1 + θ ^ 2 / (1 - 2 * θ)) * ‖S_err‖ ^ 2 =
          (θ ^ 2 / (1 - 2 * θ)) * ‖S_err‖ ^ 2 + ‖S_err‖ ^ 2 := by ring
      linarith
    have hRb_in : 2 * ⟪e m ω, Rb m ω⟫_ℝ ≤ 2 * Lb * Δt * ‖e m ω‖ ^ 2 := by
      have h1 : ‖Rb m ω‖ ≤ Lb * Δt * ‖e m ω‖ := by
        dsimp only [Rb, e]; rw [norm_smul, Real.norm_of_nonneg hΔt_pos.le]
        have hlip := hLb (gridTime T n m) (gridTime_le_T hm.le) (Y' m ω) (Y m ω)
        exact (mul_le_mul_of_nonneg_left hlip hΔt_pos.le).trans_eq (by ring)
      have hcs : ⟪e m ω, Rb m ω⟫_ℝ ≤ ‖e m ω‖ * ‖Rb m ω‖ :=
        (le_abs_self _).trans (abs_real_inner_le_norm (e m ω) (Rb m ω))
      have h2 : ‖e m ω‖ * ‖Rb m ω‖ ≤ Lb * Δt * ‖e m ω‖ ^ 2 :=
        (mul_le_mul_of_nonneg_left h1 (norm_nonneg (e m ω))).trans_eq (by ring)
      linarith
    have hδb_in : 2 * ⟪e m ω, δb m ω⟫_ℝ ≤ Δt * ‖e m ω‖ ^ 2 + Δt⁻¹ * ‖δb m ω‖ ^ 2 := by
      have hsq : 0 ≤ (Δt * ‖e m ω‖ - ‖δb m ω‖) ^ 2 * Δt⁻¹ :=
        mul_nonneg (sq_nonneg _) (inv_nonneg.mpr hΔt_pos.le)
      have hid : (Δt * ‖e m ω‖ - ‖δb m ω‖) ^ 2 * Δt⁻¹ =
          Δt * ‖e m ω‖ ^ 2 + Δt⁻¹ * ‖δb m ω‖ ^ 2 - 2 * (‖e m ω‖ * ‖δb m ω‖) := by
        field_simp [hΔt_pos.ne']; ring
      linarith [(le_abs_self _).trans (abs_real_inner_le_norm (e m ω) (δb m ω))]
    have hinner_split : 2 * ⟪e m ω, S_err⟫_ℝ =
        2 * ⟪e m ω, Mincr m ω⟫_ℝ + 2 * ⟪e m ω, Rb m ω⟫_ℝ + 2 * ⟪e m ω, δb m ω⟫_ℝ := by
      dsimp only [S_err]; rw [inner_add_right, inner_add_right]; ring
    have hY_S : thetaYoungFactor θ₀ * ‖S_err‖ ^ 2 ≤
        3 * thetaYoungFactor θ₀ * (‖Mincr m ω‖ ^ 2 + ‖Rb m ω‖ ^ 2 + ‖δb m ω‖ ^ 2) := by
      have hY0 := zero_le_one.trans (one_le_thetaYoungFactor hθ₀.2)
      exact (mul_le_mul_of_nonneg_left
        (norm_sum3_sq_le (Mincr m ω) (Rb m ω) (δb m ω)) hY0).trans_eq (by ring)
    have hmain := hL.trans ((congrArg (‖·‖ ^ 2) hrec_eq).trans_le hR)
    dsimp only [rem] at *; linarith
  have htel_pw (ℓ : ℕ) (hℓ : ℓ ≤ n) (ω : Ω) :
      ‖e ℓ ω‖ ^ 2 + (1 - θ) ^ 2 * ‖Rg ℓ ω‖ ^ 2 ≤
        2 * ∑ m ∈ Finset.range ℓ, ⟪e m ω, Mincr m ω⟫_ℝ + ∑ m ∈ Finset.range ℓ, rem m ω := by
    induction ℓ with
    | zero => simp [he0, hRg0]
    | succ m ih =>
      have h1 := ih (Nat.le_of_succ_le hℓ)
      have h2 := hstep_pw m hℓ ω
      rw [Finset.sum_range_succ, Finset.sum_range_succ]; linarith
  let u : ℕ → ℝ := fun m ↦ ∫ ω, ‖e m ω‖ ^ 2 ∂P
  have hu_le (ℓ : ℕ) (hℓ : ℓ ≤ n) : u ℓ ≤ K_pt / (n : ℝ) := by
    have hA_gron_nn : 0 ≤ (T : ℝ) * β_force * C₂ / (n : ℝ) := by positivity
    have hB_gron_nn : 0 ≤ α_rate * Δt := mul_nonneg hα_nn hΔt_pos.le
    have hrec : ∀ m ≤ n, u m ≤ (T : ℝ) * β_force * C₂ / (n : ℝ) +
        (α_rate * Δt) * ∑ k ∈ Finset.range m, u k := by
      intro m hm
      have hRg_int : Integrable (fun ω ↦ (1 - θ) ^ 2 * ‖Rg m ω‖ ^ 2) P :=
        (hRg_lp m hm).norm.integrable_sq.const_mul ((1 - θ) ^ 2)
      have hint_mart (k : ℕ) (hk : k < n) : Integrable (fun ω ↦ ⟪e k ω, Mincr k ω⟫_ℝ) P :=
        @MemLp.integrable_inner d Ω _ P _ _ (he_lp k hk.le) (hMincr_lp k hk).1
      have hmart_sum := integrable_finsetSum (Finset.range m) fun k hk ↦
        hint_mart k ((Finset.mem_range.mp hk).trans_le hm)
      have hrem_sum := integrable_finsetSum (Finset.range m) fun k hk ↦
        hrem_int k ((Finset.mem_range.mp hk).trans_le hm)
      have hE := integral_mono ((he_sq_int m hm).add hRg_int)
        ((hmart_sum.const_mul 2).add hrem_sum) (htel_pw m hm)
      have hadd_lhs := integral_add (he_sq_int m hm) hRg_int
      have hadd_rhs := integral_add (hmart_sum.const_mul 2) hrem_sum
      simp only [Pi.add_apply] at hE hadd_lhs hadd_rhs
      have hRg_nn : 0 ≤ (1 - θ) ^ 2 * ∫ ω, ‖Rg m ω‖ ^ 2 ∂P :=
        mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)
      have h0 : ∑ k ∈ Finset.range m, ∫ ω, ⟪e k ω, Mincr k ω⟫_ℝ ∂P = 0 :=
        Finset.sum_eq_zero fun k hk ↦ hM_ortho k ((Finset.mem_range.mp hk).trans_le hm)
      have hE_rhs_eq : ∫ ω, (2 * ∑ k ∈ Finset.range m, ⟪e k ω, Mincr k ω⟫_ℝ +
          ∑ k ∈ Finset.range m, rem k ω) ∂P = ∑ k ∈ Finset.range m, ∫ ω, rem k ω ∂P := by
        rw [hadd_rhs, integral_const_mul, integral_finsetSum _ fun k hk ↦
          hint_mart k ((Finset.mem_range.mp hk).trans_le hm),
          integral_finsetSum _ fun k hk ↦ hrem_int k ((Finset.mem_range.mp hk).trans_le hm),
          h0, mul_zero, zero_add]
      have hsum_rem : ∑ k ∈ Finset.range m, ∫ ω, rem k ω ∂P ≤
          ∑ k ∈ Finset.range m, (α_rate * Δt * u k + β_force * Δt * (C₂ / (n : ℝ))) :=
        Finset.sum_le_sum fun k hk ↦
          hrem_int_le k ((Finset.mem_range.mp hk).trans_le hm)
      have hconst_sum : ∑ _k ∈ Finset.range m, β_force * Δt * (C₂ / (n : ℝ)) ≤
          (T : ℝ) * β_force * C₂ / (n : ℝ) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have hm_le : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hm
        have h1 : (m : ℝ) * (β_force * Δt * (C₂ / (n : ℝ))) ≤
            (n : ℝ) * (β_force * Δt * (C₂ / (n : ℝ))) :=
          mul_le_mul_of_nonneg_right hm_le (by positivity)
        refine h1.trans_eq ?_
        calc (n : ℝ) * (β_force * Δt * (C₂ / (n : ℝ)))
            = ((n : ℝ) * Δt) * β_force * C₂ / (n : ℝ) := by ring
          _ = (T : ℝ) * β_force * C₂ / (n : ℝ) := by rw [hT_eq]
      rw [hadd_lhs, integral_const_mul, hE_rhs_eq] at hE
      rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_rem
      linarith
    have hgron := discrete_gronwall_sum_exp hA_gron_nn hB_gron_nn hrec ℓ hℓ
    have hexp_le : Real.exp (α_rate * Δt * (ℓ : ℝ)) ≤ Real.exp (α_rate * (T : ℝ)) := by
      refine Real.exp_le_exp.mpr ?_
      have hℓ_le : (ℓ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hℓ
      have h1 : Δt * (ℓ : ℝ) ≤ Δt * (n : ℝ) := mul_le_mul_of_nonneg_left hℓ_le hΔt_pos.le
      rw [mul_comm Δt (n : ℝ), hT_eq] at h1
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h1 hα_nn
    refine hgron.trans ((mul_le_mul_of_nonneg_left hexp_le hA_gron_nn).trans_eq ?_)
    dsimp only [K_pt]; ring
  -- Continuous-time martingale & BDG supremum bound
  let H (j : Fin r) (s : ℝ≥0) (ω : Ω) : ℝ :=
    ∑ m ∈ Finset.range n, ∑ i : Fin d, (e m ω).ofLp i * K_step m i j s ω
  have hK_supp (m : ℕ) (i : Fin d) (j : Fin r) (s : ℝ≥0) (ω : Ω) :
      K_step m i j s ω ≠ 0 → gridTime T n m < s ∧ s ≤ gridTime T n (m + 1) := by
    rw [hK_step_if]; intro hne; by_contra hnot; exact hne (ite_eq_right hnot)
  have hK_bdd (m : ℕ) (hm : m < n) (i : Fin d) (j : Fin r) (s : ℝ≥0) (ω : Ω) :
      |K_step m i j s ω| ≤ 2 * Mσ := by
    rw [hK_step_if]; split_ifs with hs
    · have h1 : |σ' (gridTime T n m) (Y' m ω) i j| ≤ Mσ := by
        dsimp only [σ']; rw [sigmaProj_apply]
        exact (abs_entry_le_frobNorm _ i j).trans (hMσ _ (gridTime_le_T hm.le) _)
      have h2 : |σ (gridTime T n m) (Y m ω) i j| ≤ Mσ :=
        (abs_entry_le_frobNorm _ i j).trans (hMσ _ (gridTime_le_T hm.le) _)
      exact (abs_sub _ _).trans (by linarith)
    · simpa using (by positivity : 0 ≤ 2 * Mσ)
  have hterm_bi (m : ℕ) (hm : m < n) (i : Fin d) (j : Fin r) :
      BrownianIntegrable ℱ P (fun s ω ↦ (e m ω).ofLp i * K_step m i j s ω) :=
    brownianIntegrable_mul_of_stronglyMeasurable_Ioc (gridTime_mono T n (Nat.le_succ m))
      (he_coord_sm m hm.le i) (he_coord_lp m hm.le i) (hK_step_bi m hm i j)
      (hK_supp m i j) (by positivity) (hK_bdd m hm i j)
  have hH_bi (j : Fin r) : BrownianIntegrable ℱ P (H j) :=
    brownianIntegrable_finset_sum (Finset.range n) fun m hm ↦
      brownianIntegrable_finset_sum Finset.univ fun i _ ↦ hterm_bi m (Finset.mem_range.mp hm) i j
  have hM_grid_ae (ℓ : ℕ) (hℓ : ℓ ≤ n) :
      indepMultiIto hB H (gridTime T n ℓ) =ᵐ[P]
        fun ω ↦ ∑ m ∈ Finset.range ℓ, ⟪e m ω, Mincr m ω⟫_ℝ :=
    step_multiIto_grid_eq hB hc T n Mσ hMσ_nn e Mincr Z_coeff K_step H rfl hK_step_if
      he_coord_sm he_coord_lp hK_step_bi hK_supp hK_bdd hterm_bi hMincr_ae ℓ hℓ
  let E_max (ω : Ω) : ℝ := (Finset.Icc 0 n).sup' hIcc0_ne (fun ℓ ↦ ‖e ℓ ω‖ ^ 2)
  let S_mart (ω : Ω) : ℝ := sSup ((fun t ↦ |indepMultiIto hB H t ω|) '' Set.Icc 0 T)
  let Dsum (ω : Ω) : ℝ := ∑ m ∈ Finset.range n, rem m ω
  have hS_int : Integrable S_mart P :=
    ((hB.martingale_indepMultiIto hc hH_bi).memLp_sSup_abs_Icc
      (hB.ae_continuous_indepMultiIto hc hH_bi) T
      (hB.memLp_indepMultiIto hc hH_bi T)).mono_exponent one_le_two |>.integrable le_rfl
  have hD_int : Integrable Dsum P :=
    integrable_finsetSum (Finset.range n) fun m hm ↦ hrem_int m (Finset.mem_range.mp hm)
  have hae_mart : ∀ᵐ ω ∂P, ∀ ℓ ≤ n,
      indepMultiIto hB H (gridTime T n ℓ) ω = ∑ m ∈ Finset.range ℓ, ⟪e m ω, Mincr m ω⟫_ℝ := by
    rw [ae_all_iff]; intro ℓ
    by_cases hℓ : ℓ ≤ n
    · exact (hM_grid_ae ℓ hℓ).mono fun ω hω _ ↦ hω
    · exact .of_forall fun ω h ↦ False.elim (hℓ h)
  have hdom_ae : E_max ≤ᵐ[P] fun ω ↦ 2 * S_mart ω + Dsum ω := by
    filter_upwards [hae_mart, hB.ae_continuous_indepMultiIto hc hH_bi] with ω hmart hcont
    refine Finset.sup'_le hIcc0_ne _ fun ℓ hℓ ↦ ?_
    have hℓ_le : ℓ ≤ n := (Finset.mem_Icc.mp hℓ).2
    have hRg_nn : 0 ≤ (1 - θ) ^ 2 * ‖Rg ℓ ω‖ ^ 2 := by positivity
    have htel := htel_pw ℓ hℓ_le ω
    have hbdd : BddAbove ((fun t ↦ |indepMultiIto hB H t ω|) '' Set.Icc 0 T) :=
      (isCompact_Icc.image (continuous_abs.comp hcont)).bddAbove
    have hM_le : ∑ m ∈ Finset.range ℓ, ⟪e m ω, Mincr m ω⟫_ℝ ≤ S_mart ω := by
      rw [← hmart ℓ hℓ_le]
      exact (le_abs_self _).trans (le_csSup hbdd ⟨gridTime T n ℓ, ⟨zero_le, gridTime_le_T hℓ_le⟩,
        rfl⟩)
    have hrem_le : ∑ m ∈ Finset.range ℓ, rem m ω ≤ Dsum ω :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hℓ_le) fun m _ _ ↦ hrem_nn m ω
    linarith
  have hE_le_SD : ∫ ω, E_max ω ∂P ≤ 2 * ∫ ω, S_mart ω ∂P + ∫ ω, Dsum ω ∂P := by
    refine (integral_mono_ae hE_int ((hS_int.const_mul 2).add hD_int) hdom_ae).trans_eq ?_
    dsimp only [Pi.add_apply]; rw [integral_add (hS_int.const_mul 2) hD_int, integral_const_mul]
  have hD_le : ∫ ω, Dsum ω ∂P ≤
      (α_rate * (T : ℝ) * K_pt + (T : ℝ) * β_force * C₂) / (n : ℝ) := by
    rw [show ∫ ω, Dsum ω ∂P = ∑ m ∈ Finset.range n, ∫ ω, rem m ω ∂P from
      integral_finsetSum _ fun m hm ↦ hrem_int m (Finset.mem_range.mp hm)]
    refine (Finset.sum_le_sum fun m hm ↦ (hrem_int_le m (Finset.mem_range.mp hm)).trans
      (add_le_add (mul_le_mul_of_nonneg_left (hu_le m (Finset.mem_range.mp hm).le)
        (mul_nonneg hα_nn hΔt_pos.le)) le_rfl)).trans_eq ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    calc (n : ℝ) * (α_rate * Δt * (K_pt / (n : ℝ)) + β_force * Δt * (C₂ / (n : ℝ)))
        = (α_rate * ((n : ℝ) * Δt) * K_pt + ((n : ℝ) * Δt) * β_force * C₂) / (n : ℝ) := by ring
      _ = (α_rate * (T : ℝ) * K_pt + (T : ℝ) * β_force * C₂) / (n : ℝ) := by rw [hT_eq]
  let Q (ω : Ω) : ℝ := ∑ m ∈ Finset.range n, Δt * ∑ i : Fin d, ∑ j : Fin r, (Z_coeff m i j ω) ^ 2
  have hQ_m (m : ℕ) (hm : m ∈ Finset.range n) :
      Integrable (fun ω ↦ Δt * ∑ i : Fin d, ∑ j : Fin r, (Z_coeff m i j ω) ^ 2) P :=
    (integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      (hZ_sm_lp m (Finset.mem_range.mp hm) i j).2.integrable_sq).const_mul Δt
  have hQ_int : Integrable Q P := integrable_finsetSum (Finset.range n) hQ_m
  have hQ_le : ∫ ω, Q ω ∂P ≤ 2 * Lσ ^ 2 * (T : ℝ) * (K_pt + C₂) / (n : ℝ) := by
    rw [integral_finsetSum _ hQ_m]
    have hterm_le (m : ℕ) (hm : m ∈ Finset.range n) :
        ∫ ω, Δt * ∑ i : Fin d, ∑ j : Fin r, (Z_coeff m i j ω) ^ 2 ∂P ≤
          Δt * (2 * Lσ ^ 2 * (C₂ / (n : ℝ)) + 2 * Lσ ^ 2 * (K_pt / (n : ℝ))) := by
      have hm_lt : m < n := Finset.mem_range.mp hm
      have hdom1 : Integrable (fun ω ↦ 2 * Lσ ^ 2 * ‖X (gridTime T n m) ω - Y' m ω‖ ^ 2) P :=
        (hX_Y'_int m hm_lt.le).const_mul (2 * Lσ ^ 2)
      have hdom2 : Integrable (fun ω ↦ 2 * Lσ ^ 2 * ‖e m ω‖ ^ 2) P :=
        (he_sq_int m hm_lt.le).const_mul (2 * Lσ ^ 2)
      have hdom12 : Integrable (fun ω ↦ 2 * Lσ ^ 2 * ‖X (gridTime T n m) ω - Y' m ω‖ ^ 2 +
          2 * Lσ ^ 2 * ‖e m ω‖ ^ 2) P := hdom1.add hdom2
      have hae : (fun ω ↦ Δt * ∑ i : Fin d, ∑ j : Fin r, (Z_coeff m i j ω) ^ 2) ≤ᵐ[P]
          fun ω ↦ Δt * (2 * Lσ ^ 2 * ‖X (gridTime T n m) ω - Y' m ω‖ ^ 2 +
            2 * Lσ ^ 2 * ‖e m ω‖ ^ 2) := (hfrob_diff_ae m hm_lt).mono fun ω hω ↦ by
        have hfeq : ∑ i : Fin d, ∑ j : Fin r, (Z_coeff m i j ω) ^ 2 =
            frobNorm (σ' (gridTime T n m) (Y' m ω) - σ (gridTime T n m) (Y m ω)) ^ 2 := by
          rw [frobNorm_sq]; rfl
        dsimp only; rw [hfeq]; exact mul_le_mul_of_nonneg_left hω hΔt_pos.le
      refine (integral_mono_ae (hQ_m m hm) (hdom12.const_mul Δt) hae).trans ?_
      rw [integral_const_mul, integral_add hdom1 hdom2, integral_const_mul, integral_const_mul]
      have h2L : 0 ≤ 2 * Lσ ^ 2 := mul_nonneg zero_le_two (sq_nonneg Lσ)
      exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left
        (hX_Y'_err_bd m hm_lt.le) h2L) (mul_le_mul_of_nonneg_left (hu_le m hm_lt.le) h2L))
        hΔt_pos.le
    refine (Finset.sum_le_sum hterm_le).trans_eq ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    calc (n : ℝ) * (Δt * (2 * Lσ ^ 2 * (C₂ / (n : ℝ)) + 2 * Lσ ^ 2 * (K_pt / (n : ℝ))))
        = 2 * Lσ ^ 2 * ((n : ℝ) * Δt) * (K_pt + C₂) / (n : ℝ) := by ring
      _ = 2 * Lσ ^ 2 * (T : ℝ) * (K_pt + C₂) / (n : ℝ) := by rw [hT_eq]
  have hqv_pw (ω : Ω) : multiItoQuadVar H T ω ≤ E_max ω * Q ω :=
    multiItoQuadVar_piecewise_le T n Mσ e Z_coeff K_step H (fun _ _ _ ↦ rfl)
      hK_step_if hK_bdd E_max (fun m hm ω ↦ Finset.le_sup' (fun ℓ ↦ ‖e ℓ ω‖ ^ 2)
        (Finset.mem_Icc.mpr ⟨Nat.zero_le m, hm.le⟩)) ω
  have hE_le : ∫ ω, E_max ω ∂P ≤ K_sup / (n : ℝ) := by
    have hcomb := bdg_quadVar_comb_le hE_int hQ_int (hB.integrable_multiItoQuadVar hc hH_bi T)
      (fun ω ↦ (sq_nonneg _).trans
        (Finset.le_sup' (fun ℓ ↦ ‖e ℓ ω‖ ^ 2) (Finset.left_mem_Icc.mpr (Nat.zero_le n))))
      (fun ω ↦ Finset.sum_nonneg fun _ _ ↦ mul_nonneg hΔt_pos.le
        (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      hqv_pw (hB.integral_sSup_abs_indepMultiIto_le_bdg hc hH_bi T) hE_le_SD
    refine hcomb.trans ((add_le_add (mul_le_mul_of_nonneg_left hD_le (by norm_num))
      (mul_le_mul_of_nonneg_left hQ_le (by norm_num))).trans_eq ?_)
    dsimp only [K_sup]; ring
  have hE1_le : ∫ ω, (Finset.Icc 1 n).sup' hIcc1_ne (fun ℓ ↦ ‖e ℓ ω‖ ^ 2) ∂P ≤
      (2 * K_sup) / (n : ℝ) :=
    (hE1_le_E0.trans hE_le).trans
      (div_le_div_of_nonneg_right (le_mul_of_one_le_left hKsup_nn one_le_two) hn_pos_r.le)
  refine ⟨hE1_int, ?_⟩
  calc Real.sqrt (∫ ω, (Finset.Icc 1 n).sup' hIcc1_ne (fun ℓ ↦ ‖Y' ℓ ω - Y ℓ ω‖ ^ 2) ∂P)
      ≤ Real.sqrt ((2 * K_sup) / (n : ℝ)) := Real.sqrt_le_sqrt hE1_le
    _ = Real.sqrt (2 * K_sup) / Real.sqrt n := Real.sqrt_div (mul_nonneg zero_le_two hKsup_nn) _
    _ ≤ C / Real.sqrt n := div_le_div_of_nonneg_right
        (by dsimp only [C]; exact le_add_of_nonneg_right zero_le_one) (Real.sqrt_nonneg _)
end
end Papers.arxiv_2410_10457
