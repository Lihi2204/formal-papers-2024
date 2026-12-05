module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Padilla-Garza, Luke Peilen, Eric
   Thoma, "Emergence of a Poisson process in weakly interacting particle systems",
   arXiv:2405.02625, https://arxiv.org/abs/2405.02625. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_02625.PartitionAsymptotics
public import Papers.arxiv_2405_02625.PointProcessAppendix
public import Papers.arxiv_2405_02625.SymmetricCorrelation
public import Papers.arxiv_2405_02625.ThermalMicroscopic

import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Main Theorems: Emergence of a Poisson Point Process and Confinement

Formalizes Section 2 and Section 6 of Padilla-Garza, Peilen, and Thoma (`arXiv:2405.02625`):
- **Theorem 1 / Theorem 2.5** (`convergence_to_poisson_process_of_summable`,
  `convergence_to_poisson_process_subseq`, `tendstoInMeasure_pointProcessLaplace`,
  `\label{teo:poisson}`): when `g` is weakly interacting, `V` is admissible, `ent[μ_V] < ∞`, and
  `N⁻¹ ≪ β_N ≪ N⁻¹/²`, for Lebesgue almost every `x* ∈ ℝ^d` (along any subsequence with
  `L^1`-summable thermal densities, and hence for every sequence `N → ∞` up to extracting a
  subsequence, with full-sequence convergence in Lebesgue measure of the Laplace functional) the
  rescaled local point process `Ξ_N = ∑_{i=1}^N δ_{N^{1/d}(x_i - x*)}` converges weakly (in the
  sense of Laplace functionals on continuous compactly supported test functions) to a Poisson
  point process on `ℝ^d` with constant intensity `μ_V(x*)`.
- **Corollary 2.5** (`firstMarginalDensity_asymptotic` and `confinement_outside_compact`,
  `\label{eq:marginal}`): asymptotic representation `ρ(x) = M''_N(x) μ_θ(x) + A''_N(x)` of the
  first marginal density of the Gibbs measure, together with exponential confinement outside any
  compact set `K ⊂ ℝ^d` on which `h^{μ_V}(x) + V(x)/2 - c_∞ ≥ δ > 0`.

## Main declarations

- `Papers.«arxiv-2405.02625».localPointProcessCorrelation_tendsto_L1_ae_of_summable`: Section 6
  Step 3.1 `L^1_{loc}` convergence of rescaled correlation functions.
- `Papers.«arxiv-2405.02625».convergence_to_poisson_process_of_summable`: Theorem 1 along
  `L^1`-summable subsequences.
- `Papers.«arxiv-2405.02625».convergence_to_poisson_process_subseq`: Theorem 1 subsequence
  extraction for arbitrary `N⁻¹ ≪ β_N ≪ N⁻¹/²`.
- `Papers.«arxiv-2405.02625».tendstoInMeasure_pointProcessLaplace`: full-sequence convergence in
  measure of the local point process Laplace functional.
- `Papers.«arxiv-2405.02625».firstMarginalDensity_asymptotic`: Corollary 2.5 first-marginal
  asymptotic (`\label{eq:marginal}`).
- `Papers.«arxiv-2405.02625».confinement_outside_compact`: Corollary 2.5 exponential particle
  confinement outside `K`.

## Source correspondence

- `main.tex` (`arXiv:2405.02625`, Section 2 and Section 6):
  - Theorem 1 / Theorem 2.5 (`\label{teo:poisson}`, `\label{eq:corrfunc}`, `\label{eq:error'}`,
    `\label{eq:ratio}`): `localPointProcessCorrelation_tendsto_L1_ae_of_summable`,
    `convergence_to_poisson_process_of_summable`, `convergence_to_poisson_process_subseq`,
    `tendstoInMeasure_pointProcessLaplace`.
  - Corollary 2.5 (`\label{eq:marginal}`): `firstMarginalDensity_asymptotic`,
    `confinement_outside_compact`.
-/

@[expose] public section

noncomputable section

open Bornology Filter InformationTheory MeasureTheory Metric Real Set Topology
open scoped BoundedContinuousFunction ENNReal Finset NNReal Pointwise RealInnerProductSpace

namespace Papers.arxiv_2405_02625

section MainResults

variable {d : ℕ}

private lemma abs_finset_prod_sub_le {k : ℕ} (a b : Fin k → ℝ) :
    |∏ i : Fin k, a i - ∏ i : Fin k, b i| ≤
      ∑ i : Fin k,
        |a i - b i| * ∏ j ∈ Finset.univ.erase i, max |a j| |b j| := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_succ]
    have hid : a 0 * (∏ i : Fin k, a i.succ) - b 0 * (∏ i : Fin k, b i.succ) =
        (a 0 - b 0) * (∏ i : Fin k, a i.succ) +
          b 0 * (∏ i : Fin k, a i.succ - ∏ i : Fin k, b i.succ) := by
      ring
    rw [hid]
    have h1 : |(a 0 - b 0) * (∏ i : Fin k, a i.succ)| ≤
        |a 0 - b 0| * ∏ j ∈ Finset.univ.erase (0 : Fin (k + 1)), max |a j| |b j| := by
      rw [abs_mul, Finset.abs_prod]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have herase : ∏ j ∈ Finset.univ.erase (0 : Fin (k + 1)), max |a j| |b j| =
          ∏ i : Fin k, max |a i.succ| |b i.succ| := by
        symm
        refine Finset.prod_bij (fun (i : Fin k) _ ↦ i.succ) ?_ ?_ ?_ ?_
        · intro i _; simp [Fin.succ_ne_zero]
        · intro i₁ _ i₂ _ h; exact Fin.succ_injective k h
        · intro j hj
          simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj
          obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr hj
          exact ⟨i, Finset.mem_univ i, rfl⟩
        · intro i _; rfl
      rw [herase]
      exact Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) (fun _ _ ↦ le_max_left _ _)
    have h2 : |b 0 * (∏ i : Fin k, a i.succ - ∏ i : Fin k, b i.succ)| ≤
        ∑ i : Fin k, |a i.succ - b i.succ| *
          ∏ j ∈ Finset.univ.erase i.succ, max |a j| |b j| := by
      rw [abs_mul]
      calc |b 0| * |∏ i : Fin k, a i.succ - ∏ i : Fin k, b i.succ|
          ≤ max |a 0| |b 0| *
              ∑ i : Fin k, |a i.succ - b i.succ| *
                ∏ j ∈ Finset.univ.erase i, max |a j.succ| |b j.succ| :=
            mul_le_mul (le_max_right _ _) (ih (fun i ↦ a i.succ) (fun i ↦ b i.succ))
              (abs_nonneg _) (le_trans (abs_nonneg _) (le_max_right _ _))
        _ = ∑ i : Fin k, |a i.succ - b i.succ| *
              (max |a 0| |b 0| * ∏ j ∈ Finset.univ.erase i, max |a j.succ| |b j.succ|) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = ∑ i : Fin k, |a i.succ - b i.succ| *
              ∏ j ∈ Finset.univ.erase i.succ, max |a j| |b j| := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            congr 1
            have herase : Finset.univ.erase i.succ =
                insert (0 : Fin (k + 1))
                  ((Finset.univ.erase i).map ⟨Fin.succ, Fin.succ_injective k⟩) := by
              ext j
              simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_insert,
                Finset.mem_map, Function.Embedding.coeFn_mk]
              rcases eq_or_ne j 0 with rfl | hj0
              · simp [Fin.succ_ne_zero, eq_comm]
              · obtain ⟨r, rfl⟩ := Fin.exists_succ_eq.mpr hj0
                simp [Fin.succ_inj]
            have hnot0 : (0 : Fin (k + 1)) ∉
                (Finset.univ.erase i).map ⟨Fin.succ, Fin.succ_injective k⟩ := by
              simp [Fin.succ_ne_zero]
            rw [herase, Finset.prod_insert hnot0, Finset.prod_map]
            rfl
    calc |(a 0 - b 0) * (∏ i : Fin k, a i.succ) +
            b 0 * (∏ i : Fin k, a i.succ - ∏ i : Fin k, b i.succ)|
        ≤ |(a 0 - b 0) * (∏ i : Fin k, a i.succ)| +
            |b 0 * (∏ i : Fin k, a i.succ - ∏ i : Fin k, b i.succ)| := abs_add_le _ _
      _ ≤ _ := add_le_add h1 h2

private lemma hamiltonian_comp_perm {N : ℕ} (g V : Space d → ℝ)
    (σ : Equiv.Perm (Fin N)) (W : Fin N → Space d) :
    hamiltonian g V (W ∘ σ) = hamiltonian g V W := by
  simp only [hamiltonian_def, Function.comp_apply]
  congr 1
  · calc ∑ i, ∑ j ∈ Finset.univ.erase i, g (W (σ i) - W (σ j))
        = ∑ i, ∑ j ∈ Finset.univ.erase (σ i), g (W (σ i) - W j) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          refine Finset.sum_bij (fun j _ ↦ σ j) ?_ ?_ ?_ ?_
          · intro j hj
            exact Finset.mem_erase.mpr
              ⟨σ.injective.ne (Finset.ne_of_mem_erase hj), Finset.mem_univ _⟩
          · intro j₁ _ j₂ _ h; exact σ.injective h
          · intro j hj
            refine ⟨σ.symm j, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, σ.apply_symm_apply j⟩
            intro h
            exact Finset.ne_of_mem_erase hj (by simpa using congrArg σ h)
          · intro _ _; rfl
      _ = ∑ i, ∑ j ∈ Finset.univ.erase i, g (W i - W j) :=
          Equiv.sum_comp σ (fun i ↦ ∑ j ∈ Finset.univ.erase i, g (W i - W j))
  · congr 1
    exact Equiv.sum_comp σ (fun i ↦ V (W i))

private lemma integrable_finset_sum_fn {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : Measure α) (f : ι → α → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hrew : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hrew]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_fn {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : Measure α) (f : ι → α → ℝ)
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hrew : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hrew, integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_fn s μ f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      Finset.sum_insert ha, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma descFactorial_div_pow_tendsto_one {k : ℕ} {φ : ℕ → ℕ}
    (hφ_mono : StrictMono φ) (hφ_k : ∀ n, k ≤ φ n) :
    Tendsto
      (fun n : ℕ ↦
        (((φ n).factorial / (φ n - k).factorial : ℕ) : ℝ) * (((φ n : ℝ) ^ k)⁻¹))
      atTop (𝓝 1) := by
  have h_id : ∀ n,
      (((φ n).factorial / (φ n - k).factorial : ℕ) : ℝ) * (((φ n : ℝ) ^ k)⁻¹) =
      ∏ j ∈ Finset.range k, (1 - (j : ℝ) / (φ n : ℝ)) := by
    intro n
    have hkn : k ≤ φ n := hφ_k n
    have h_dvd : (φ n - k).factorial ∣ (φ n).factorial :=
      Nat.factorial_dvd_factorial (Nat.sub_le _ _)
    have h_nat : ((φ n).factorial / (φ n - k).factorial : ℕ) * (φ n - k).factorial =
        (φ n).factorial := Nat.div_mul_cancel h_dvd
    have h_desc : (φ n).factorial =
        (∏ j ∈ Finset.range k, (φ n - j)) * (φ n - k).factorial := by
      clear h_dvd h_nat hφ_k
      induction k with
      | zero => simp
      | succ m ihm =>
        rw [Finset.prod_range_succ, mul_assoc,
          show φ n - (m + 1) = φ n - m - 1 by omega,
          Nat.mul_factorial_pred (by omega : φ n - m ≠ 0)]
        exact ihm (by omega)
    have h1 : (((φ n).factorial / (φ n - k).factorial : ℕ) : ℝ) *
        ((φ n - k).factorial : ℝ) = ((φ n).factorial : ℝ) := by exact_mod_cast h_nat
    have h2 : ((φ n).factorial : ℝ) =
        (∏ j ∈ Finset.range k, ((φ n : ℝ) - (j : ℝ))) * ((φ n - k).factorial : ℝ) := by
      have h3 : ((φ n).factorial : ℝ) =
          (((∏ j ∈ Finset.range k, (φ n - j)) * (φ n - k).factorial : ℕ) : ℝ) := by
        exact_mod_cast h_desc
      rw [h3, Nat.cast_mul, Nat.cast_prod]
      congr 1
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      exact Nat.cast_sub (by omega)
    have h_cast : (((φ n).factorial / (φ n - k).factorial : ℕ) : ℝ) =
        ∏ j ∈ Finset.range k, ((φ n : ℝ) - (j : ℝ)) :=
      mul_right_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) (h1.trans h2)
    have hpow_prod : ((φ n : ℝ) ^ k)⁻¹ = ∏ _ ∈ Finset.range k, ((φ n : ℝ))⁻¹ := by simp
    rw [h_cast, hpow_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have hφ_pos : (φ n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hφ_pos]
  simp_rw [h_id]
  clear h_id
  have h_each : ∀ j : ℕ, Tendsto (fun n : ℕ ↦ 1 - (j : ℝ) / (φ n : ℝ)) atTop (𝓝 1) := by
    intro j
    have hdiv_zero : Tendsto (fun n : ℕ ↦ (j : ℝ) / (φ n : ℝ)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_const_nhds (x := (j : ℝ))).mul (tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop))
    simpa using tendsto_const_nhds.sub hdiv_zero
  induction k with
  | zero => simp
  | succ m ihm =>
    simp only [Finset.prod_range_succ]
    simpa using (ihm (fun n ↦ Nat.le_of_succ_le (hφ_k n))).mul (h_each m)

private lemma setIntegral_affineZoom_le_ball_average [NeZero d] {N : ℕ} (hN : 1 ≤ N)
    (xStar : Space d) {K : Set (Space d)} (hK : IsCompact K) {R_K : ℝ} (hRK : 0 < R_K)
    (hK_sub : K ⊆ Metric.ball (0 : Space d) R_K) {f : Space d → ℝ}
    (hf_int : IntegrableOn f (Metric.ball xStar (R_K * (N : ℝ) ^ (-((1 : ℝ) / (d : ℝ))))) volume)
    (hf_nn : ∀ s, 0 ≤ f s) :
    (∫ y : Space d in K, f (xStar + (N : ℝ) ^ (-((1 : ℝ) / (d : ℝ))) • y) ∂volume) ≤
      volume.real (Metric.ball (0 : Space d) R_K) *
        ⨍ s in Metric.ball xStar (R_K * (N : ℝ) ^ (-((1 : ℝ) / (d : ℝ)))), f s ∂volume := by
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  let c : ℝ := (N : ℝ) ^ (-((1 : ℝ) / (d : ℝ)))
  have hc_pos : 0 < c := Real.rpow_pos_of_pos hN_pos _
  let e : Space d ≃ᵐ Space d :=
    (Homeomorph.smulOfNeZero c hc_pos.ne').toMeasurableEquiv.trans
      (Homeomorph.addLeft xStar).toMeasurableEquiv
  have he_apply : ∀ y : Space d, e y = xStar + c • y := fun _ ↦ rfl
  have hjac : |c| ^ Module.finrank ℝ (Space d) = (N : ℝ)⁻¹ := by
    rw [abs_of_pos hc_pos, finrank_euclideanSpace_fin, ← Real.rpow_natCast]
    dsimp only [c]
    rw [← Real.rpow_mul hN_pos.le]
    have hexp : -((1 : ℝ) / (d : ℝ)) * (d : ℝ) = -1 := by field_simp [hd_pos.ne']
    rw [hexp, Real.rpow_neg_one]
  have hmap : Measure.map e volume = ENNReal.ofReal (N : ℝ) • volume := by
    ext s hs
    rw [Measure.map_apply e.measurable hs, smul_apply, smul_eq_mul]
    have hpre : e ⁻¹' s =
        (fun y : Space d ↦ c • y) ⁻¹' ((fun z : Space d ↦ xStar + z) ⁻¹' s) := rfl
    rw [hpre, Measure.addHaar_preimage_smul volume hc_pos.ne'
        ((fun z : Space d ↦ xStar + z) ⁻¹' s),
      measure_preimage_add volume xStar s, abs_inv, abs_pow, hjac, inv_inv]
  have hK_meas : MeasurableSet K := hK.isClosed.measurableSet
  have heK_meas : MeasurableSet (e '' K) := e.measurableEmbedding.measurableSet_image.mpr hK_meas
  have hchange :
      (∫ y : Space d in K, f (e y) ∂volume) =
        (N : ℝ) * ∫ s : Space d in e '' K, f s ∂volume := by
    rw [← integral_indicator hK_meas, ← integral_indicator heK_meas]
    have hind_comp : (K.indicator fun y ↦ f (e y)) =
        fun y ↦ ((e '' K).indicator f) (e y) := by
      ext y
      by_cases hy : y ∈ K
      · simp [hy, e.injective.mem_set_image]
      · simp [hy, e.injective.mem_set_image]
    rw [hind_comp, ← e.measurableEmbedding.integral_map, hmap, integral_smul_measure,
      ENNReal.toReal_ofReal hN_pos.le, smul_eq_mul]
  have himg_sub : e '' K ⊆ Metric.ball xStar (R_K * c) := by
    rintro _ ⟨y, hy, rfl⟩
    rw [he_apply, Metric.mem_ball, dist_self_add_left, norm_smul, Real.norm_of_nonneg hc_pos.le,
      mul_comm]
    have hy_norm : ‖y‖ < R_K := by simpa [Metric.mem_ball] using hK_sub hy
    exact mul_lt_mul_of_pos_right hy_norm hc_pos
  have hball_vol : volume (Metric.ball xStar (R_K * c)) =
      ENNReal.ofReal ((N : ℝ)⁻¹) * volume (Metric.ball (0 : Space d) R_K) := by
    rw [Measure.addHaar_ball_center volume xStar, mul_comm R_K c,
      Measure.addHaar_ball_mul_of_pos volume (0 : Space d) hc_pos, finrank_euclideanSpace_fin]
    dsimp only [c]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]
    have hexp : -((1 : ℝ) / (d : ℝ)) * (d : ℝ) = -1 := by field_simp [hd_pos.ne']
    rw [hexp, Real.rpow_neg_one]
  simp_rw [he_apply] at hchange
  dsimp only [c] at hchange himg_sub hball_vol ⊢
  rw [hchange, setAverage_eq, smul_eq_mul]
  have hset_le : (∫ s in e '' K, f s ∂volume) ≤
      ∫ s in Metric.ball xStar (R_K * (N : ℝ) ^ (-((1 : ℝ) / (d : ℝ)))), f s ∂volume :=
    setIntegral_mono_set hf_int (ae_of_all _ hf_nn) himg_sub.eventuallySubset
  have hvol_real :
      (volume (Metric.ball xStar (R_K * (N : ℝ) ^ (-((1 : ℝ) / (d : ℝ)))))).toReal =
      (N : ℝ)⁻¹ * volume.real (Metric.ball (0 : Space d) R_K) := by
    rw [hball_vol, ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr hN_pos.le),
      measureReal_def]
  have hvol0_pos : 0 < volume.real (Metric.ball (0 : Space d) R_K) := by
    rw [measureReal_def]
    exact ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : Space d) hRK).ne'
      measure_ball_lt_top.ne
  calc (N : ℝ) * ∫ s in e '' K, f s ∂volume
      ≤ (N : ℝ) *
          ∫ s in Metric.ball xStar (R_K * (N : ℝ) ^ (-((1 : ℝ) / (d : ℝ)))), f s ∂volume :=
        mul_le_mul_of_nonneg_left hset_le hN_pos.le
    _ = volume.real (Metric.ball (0 : Space d) R_K) *
          ((volume (Metric.ball xStar (R_K * (N : ℝ) ^ (-((1 : ℝ) / (d : ℝ)))))).toReal⁻¹ *
            ∫ s in Metric.ball xStar (R_K * (N : ℝ) ^ (-((1 : ℝ) / (d : ℝ)))), f s ∂volume) := by
        rw [hvol_real, mul_inv, inv_inv]
        field_simp [hvol0_pos.ne']

private lemma thermalDensity_le_inv_normalization {g V : Space d → ℝ} {α₀ : ℝ}
    (hg : IsWeaklyInteracting g) (hV : IsAdmissiblePotential V α₀)
    {θ : ℝ} (hθ : α₀ < θ) (x : Space d) :
    thermalDensity hg hV hθ x ≤ (thermalNormalization hg hV hθ)⁻¹ := by
  have hθ_pos : 0 < θ := lt_trans hV.alpha_pos hθ
  have hL_pos : 0 < thermalNormalization hg hV hθ := thermalNormalization_pos hg hV hθ
  rw [thermalDensity_def]
  have hexp_le : Real.exp (-θ * (2 * potentialField g
      (thermalEquilibriumMeasure hg hV hθ : Measure (Space d)) x + V x)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have hh_nn : 0 ≤ potentialField g
        (thermalEquilibriumMeasure hg hV hθ : Measure (Space d)) x := by
      rw [potentialField_def]; exact integral_nonneg fun y ↦ hg.nonneg _
    have hV_nn : 0 ≤ V x := hV.nonneg x
    nlinarith
  calc (thermalNormalization hg hV hθ)⁻¹ *
        Real.exp (-θ * (2 * potentialField g
          (thermalEquilibriumMeasure hg hV hθ : Measure (Space d)) x + V x))
      ≤ (thermalNormalization hg hV hθ)⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left hexp_le (inv_nonneg.mpr hL_pos.le)
    _ = (thermalNormalization hg hV hθ)⁻¹ := mul_one _

private lemma integrableOn_thermalDensity_affineZoom {g V : Space d → ℝ} {α₀ : ℝ}
    (hg : IsWeaklyInteracting g) (hV : IsAdmissiblePotential V α₀)
    {θ : ℝ} (hθ : α₀ < θ) (xStar : Space d) (c : ℝ) {K : Set (Space d)} (hK : IsCompact K) :
    IntegrableOn (fun y : Space d ↦ thermalDensity hg hV hθ (xStar + c • y)) K volume := by
  have hL_pos : 0 < thermalNormalization hg hV hθ := thermalNormalization_pos hg hV hθ
  have hmeas : Measurable (fun y : Space d ↦ thermalDensity hg hV hθ (xStar + c • y)) :=
    (measurable_thermalDensity hg hV hθ).comp (by fun_prop)
  refine IntegrableOn.of_bound hK.measure_lt_top hmeas.aestronglyMeasurable
    ((thermalNormalization hg hV hθ)⁻¹) (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (thermalDensity_pos hg hV hθ _).le]
  exact thermalDensity_le_inv_normalization hg hV hθ _

private lemma integrableOn_prod_thermalDensity_affineZoom {g V : Space d → ℝ} {α₀ : ℝ}
    (hg : IsWeaklyInteracting g) (hV : IsAdmissiblePotential V α₀)
    {θ : ℝ} (hθ : α₀ < θ) (xStar : Space d) (c : ℝ) {K : Set (Space d)} (hK : IsCompact K)
    (k : ℕ) :
    IntegrableOn
      (fun Y : Fin k → Space d ↦ ∏ i : Fin k, thermalDensity hg hV hθ (xStar + c • Y i))
      (Set.pi Set.univ (fun _ : Fin k ↦ K)) (Measure.pi (fun _ ↦ volume)) := by
  have h1 := integrableOn_thermalDensity_affineZoom hg hV hθ xStar c hK
  have hL_pos : 0 < thermalNormalization hg hV hθ := thermalNormalization_pos hg hV hθ
  let B : ℝ := (thermalNormalization hg hV hθ)⁻¹
  have hB_nn : 0 ≤ B := inv_nonneg.mpr hL_pos.le
  have hK_meas : MeasurableSet K := hK.isClosed.measurableSet
  have hmeas : Measurable
      (fun Y : Fin k → Space d ↦ ∏ i : Fin k, thermalDensity hg hV hθ (xStar + c • Y i)) :=
    Finset.measurable_prod Finset.univ fun i _ ↦
      (measurable_thermalDensity hg hV hθ).comp (by fun_prop)
  have hpi_fin : Measure.pi (fun _ : Fin k ↦ (volume : Measure (Space d)))
      (Set.pi Set.univ (fun _ : Fin k ↦ K)) < ⊤ := by
    rw [Measure.pi_pi]
    exact ENNReal.prod_lt_top fun _ _ ↦ hK.measure_lt_top
  refine IntegrableOn.of_bound hpi_fin hmeas.aestronglyMeasurable (B ^ k) (ae_of_all _ fun Y ↦ ?_)
  rw [Real.norm_eq_abs, Finset.abs_prod]
  calc ∏ i : Fin k, |thermalDensity hg hV hθ (xStar + c • Y i)|
      ≤ ∏ _ : Fin k, B := by
        refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ ?_
        rw [abs_of_nonneg (thermalDensity_pos hg hV hθ _).le]
        exact thermalDensity_le_inv_normalization hg hV hθ _
    _ = B ^ k := by simp

private lemma setIntegral_pi_univ_erase_prod {k : ℕ} (K : Set (Space d)) (hK : MeasurableSet K)
    (f : Space d → ℝ) (hf : IntegrableOn f K volume) (i₀ : Fin k) :
    (∫ Y : Fin k → Space d in Set.pi Set.univ (fun _ : Fin k ↦ K),
      ∏ j ∈ Finset.univ.erase i₀, f (Y j) ∂Measure.pi (fun _ ↦ volume)) =
      volume.real K * (∫ x : Space d in K, f x ∂volume) ^ (k - 1) := by
  cases k with
  | zero => exact Fin.elim0 i₀
  | succ m =>
    have hpi_rest : (Measure.pi (fun _ : Fin (m + 1) ↦ (volume : Measure (Space d)))).restrict
        (Set.pi Set.univ (fun _ : Fin (m + 1) ↦ K)) =
        Measure.pi (fun _ : Fin (m + 1) ↦ volume.restrict K) := by
      rw [Measure.restrict_pi_pi]
    rw [hpi_rest]
    have hmp := MeasureTheory.measurePreserving_piFinSuccAbove
      (fun _ : Fin (m + 1) ↦ volume.restrict K) i₀
    rw [← hmp.symm.integral_comp']
    have hrew : (fun p : Space d × (Fin m → Space d) ↦
        ∏ j ∈ Finset.univ.erase i₀,
          f ((MeasurableEquiv.piFinSuccAbove (fun _ ↦ Space d) i₀).symm p j)) =
        fun p : Space d × (Fin m → Space d) ↦ (1 : ℝ) * ∏ r : Fin m, f (p.2 r) := by
      ext p
      rw [one_mul]
      symm
      refine Finset.prod_bij (fun (r : Fin m) _ ↦ i₀.succAbove r) ?_ ?_ ?_ ?_
      · intro r _; simp [Fin.succAbove_ne]
      · intro r₁ _ r₂ _ h; exact Fin.succAbove_right_injective h
      · intro j hj
        simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj
        obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hj
        exact ⟨r, Finset.mem_univ r, rfl⟩
      · intro r _; simp
    rw [hrew, integral_prod_mul (fun _ : Space d ↦ (1 : ℝ))
      (fun Y : Fin m → Space d ↦ ∏ r : Fin m, f (Y r)), integral_const]
    have huniv : (volume.restrict K).real Set.univ = volume.real K := by
      simp [measureReal_def]
    rw [huniv, smul_eq_mul, mul_one, Nat.add_sub_cancel]
    congr 1
    rw [← Measure.restrict_pi_pi, setIntegral_pi_univ_pi_prod K hK f hf]

/-- **Section 6 Step 3.1 (`\label{eq:corrfunc}`, `L^1_{loc}` convergence along `L^1`-summable
sequences)**: for any fixed `k ≥ 1` and compact `K ⊂ ℝ^d` (`1 ≤ d`), if
`∑' n, ‖μ_{(φ n - k) β_{φ n}} - μ_V‖_{L^1} < ∞` for a strictly increasing sequence `φ : ℕ → ℕ`,
then for Lebesgue almost every `x* ∈ ℝ^d`, `R_k^{φ n}(Y) → (μ_V(x*))^k` in `L^1(K^k)` as `n → ∞`. -/
theorem localPointProcessCorrelation_tendsto_L1_ae_of_summable [NeZero d]
    {g V : Space d → ℝ} {α₀ : ℝ}
    (hg : IsWeaklyInteracting g) (hV : IsAdmissiblePotential V α₀)
    (hent : boltzmannEntropy (equilibriumMeasure hg hV : Measure (Space d)) < ⊤)
    {β : ℕ → ℝ} (hβ_pos : ∀ N, 0 < β N)
    (hNβ_top : Tendsto (fun N : ℕ ↦ (N : ℝ) * β N) atTop atTop)
    (hNβ_half : Tendsto (fun N : ℕ ↦ Real.sqrt (N : ℝ) * β N) atTop (𝓝 0))
    {k : ℕ} (hk : 1 ≤ k) {φ : ℕ → ℕ} (hφ_mono : StrictMono φ)
    (hφ_k : ∀ n, k < φ n)
    (hφ_θ : ∀ n, α₀ < ((φ n - k : ℕ) : ℝ) * β (φ n))
    (hsumm : Summable (fun n ↦ ∫ s : Space d,
      |thermalDensity hg (isAdmissiblePotential_tiltedPotential hV (hφ_k n)) (hφ_θ n) s -
        equilibriumDensity hg hV s| ∂volume))
    (K : Set (Space d)) (hK : IsCompact K) :
    ∀ᵐ xStar ∂volume,
      Tendsto
        (fun n : ℕ ↦
          ∫ Y : Fin k → Space d in Set.pi Set.univ (fun _ : Fin k ↦ K),
            |localPointProcessCorrelation d (φ n) xStar
                (fun W ↦ Real.exp (-(β (φ n)) * hamiltonian g V W) /
                  partitionFunction g V (φ n) (β (φ n)))
                k Y -
              (equilibriumDensity hg hV xStar) ^ k|
            ∂Measure.pi (fun _ ↦ volume))
        atTop (𝓝 0) := by
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hK_meas : MeasurableSet K := hK.isClosed.measurableSet
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_ball (0 : Space d)
  let R_K : ℝ := max R₀ 1
  have hRK_pos : 0 < R_K := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  have hK_sub : K ⊆ Metric.ball (0 : Space d) R_K :=
    hR₀.trans (Metric.ball_subset_ball (le_max_left R₀ 1))
  let δ_seq : ℕ → ℝ := fun n ↦ R_K * (φ n : ℝ) ^ (-((1 : ℝ) / (d : ℝ)))
  have hδ_pos : ∀ n, 0 < δ_seq n := fun n ↦ by
    have hφ_pos : (0 : ℝ) < (φ n : ℝ) := Nat.cast_pos.mpr (by have := hφ_k n; omega)
    positivity
  have hδ_zero : Tendsto δ_seq atTop (𝓝 0) := by
    have hexp_neg : -((1 : ℝ) / (d : ℝ)) < 0 := neg_lt_zero.mpr (by positivity)
    have hpow : Tendsto (fun n : ℕ ↦ (φ n : ℝ) ^ (-((1 : ℝ) / (d : ℝ)))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by positivity)).comp
        (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop)
    simpa [δ_seq] using hpow.const_mul R_K
  have hae_ball := ae_tendsto_ball_average_of_summable_densities hg hV hent
    (fun n ↦ integrable_thermalDensity hg (isAdmissiblePotential_tiltedPotential hV (hφ_k n))
      (hφ_θ n))
    hδ_pos hδ_zero hsumm
  have hβ_zero : Tendsto β atTop (𝓝 0) := by
    have hrew : ∀ᶠ N : ℕ in atTop, β N = (Real.sqrt (N : ℝ) * β N) * (Real.sqrt (N : ℝ))⁻¹ := by
      filter_upwards [eventually_gt_atTop 0] with N hN
      have hs : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)).ne'
      field_simp [hs]
    refine Tendsto.congr' (hrew.mono fun _ h ↦ h.symm) ?_
    have hinv : Tendsto (fun N : ℕ ↦ (Real.sqrt (N : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    simpa using hNβ_half.mul hinv
  have hθM_top : Tendsto (fun n : ℕ ↦ ((φ n - k : ℕ) : ℝ) * β (φ n)) atTop atTop := by
    have hθ_full : Tendsto (fun N : ℕ ↦ ((N - k : ℕ) : ℝ) * β N) atTop atTop := by
      have hge : ∀ᶠ N : ℕ in atTop, (1 / 2 : ℝ) * ((N : ℝ) * β N) ≤ ((N - k : ℕ) : ℝ) * β N := by
        filter_upwards [eventually_ge_atTop (2 * k)] with N hN
        have hsub : (N : ℝ) / 2 ≤ ((N - k : ℕ) : ℝ) := by
          have h1 : (N : ℝ) = ((N - k : ℕ) : ℝ) + (k : ℝ) := by
            exact_mod_cast (Nat.sub_add_cancel (by omega : k ≤ N)).symm
          have h2 : 2 * (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
          linarith
        nlinarith [hβ_pos N]
      exact tendsto_atTop_mono' atTop hge (hNβ_top.const_mul_atTop (by norm_num))
    exact hθ_full.comp hφ_mono.tendsto_atTop
  have hC_tend := descFactorial_div_pow_tendsto_one hφ_mono (fun n ↦ (hφ_k n).le)
  have hB_zero : Tendsto (fun n : ℕ ↦
      4 * Real.sqrt ((k : ℝ) + 1) * (k : ℝ) * Real.sqrt ((φ n - k : ℕ) : ℝ) * β (φ n) * g 0)
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using ((hNβ_half.comp hφ_mono.tendsto_atTop).const_mul
        (4 * Real.sqrt ((k : ℝ) + 1) * (k : ℝ) * g 0)))
      (fun n ↦ mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
        (Real.sqrt_nonneg _)) (Nat.cast_nonneg _)) (Real.sqrt_nonneg _))
        (hβ_pos (φ n)).le) hg.zero_pos.le)
      (fun n ↦ ?_)
    have hsq : Real.sqrt ((φ n - k : ℕ) : ℝ) ≤ Real.sqrt (φ n : ℝ) :=
      Real.sqrt_le_sqrt (Nat.cast_le.mpr (Nat.sub_le _ _))
    have hc : 0 ≤ 4 * Real.sqrt ((k : ℝ) + 1) * (k : ℝ) * β (φ n) * g 0 := by
      have := (hβ_pos (φ n)).le; have := hg.zero_pos.le; positivity
    calc 4 * Real.sqrt ((k : ℝ) + 1) * (k : ℝ) * Real.sqrt ((φ n - k : ℕ) : ℝ) * β (φ n) * g 0
        = (4 * Real.sqrt ((k : ℝ) + 1) * (k : ℝ) * β (φ n) * g 0) *
            Real.sqrt ((φ n - k : ℕ) : ℝ) := by ring
      _ ≤ (4 * Real.sqrt ((k : ℝ) + 1) * (k : ℝ) * β (φ n) * g 0) * Real.sqrt (φ n : ℝ) :=
          mul_le_mul_of_nonneg_left hsq hc
      _ = 4 * Real.sqrt ((k : ℝ) + 1) * (k : ℝ) * g 0 * (Real.sqrt (φ n : ℝ) * β (φ n)) := by ring
  have htail_zero : Tendsto (fun n : ℕ ↦
      Real.exp (-((2 * (k : ℝ) + 3) * (((φ n - k : ℕ) : ℝ) * β (φ n)) * g 0)) *
        (1 + Real.exp (4 * Real.sqrt ((k : ℝ) + 1) * (k : ℝ) *
          Real.sqrt ((φ n - k : ℕ) : ℝ) * β (φ n) * g 0)))
      atTop (𝓝 0) := by
    have harg : Tendsto (fun n : ℕ ↦
        -((2 * (k : ℝ) + 3) * (((φ n - k : ℕ) : ℝ) * β (φ n)) * g 0)) atTop atBot := by
      have hpos_c : 0 < (2 * (k : ℝ) + 3) * g 0 := by have := hg.zero_pos; positivity
      have hprod := hθM_top.const_mul_atTop hpos_c
      have hrew : (fun n : ℕ ↦ -((2 * (k : ℝ) + 3) * (((φ n - k : ℕ) : ℝ) * β (φ n)) * g 0)) =
          fun n ↦ -(((2 * (k : ℝ) + 3) * g 0) * (((φ n - k : ℕ) : ℝ) * β (φ n))) := by
        ext n; ring
      rw [hrew]
      exact tendsto_neg_atTop_atBot.comp hprod
    have h1 := Real.tendsto_exp_atBot.comp harg
    have h2 : Tendsto (fun n : ℕ ↦ 1 + Real.exp (4 * Real.sqrt ((k : ℝ) + 1) * (k : ℝ) *
        Real.sqrt ((φ n - k : ℕ) : ℝ) * β (φ n) * g 0)) atTop (𝓝 2) := by
      have := (Real.continuous_exp.tendsto 0).comp hB_zero
      rw [Real.exp_zero] at this
      simpa [one_add_one_eq_two] using (tendsto_const_nhds (x := (1 : ℝ))).add this
    simpa using h1.mul h2
  let hV_tilde (n : ℕ) : IsAdmissiblePotential (tiltedPotential V (φ n) k) α₀ :=
    isAdmissiblePotential_tiltedPotential hV (hφ_k n)
  filter_upwards [hae_ball] with xStar hx_ball
  let ρV : Space d → ℝ := equilibriumDensity hg hV
  have hρV_nn : 0 ≤ ρV xStar := ENNReal.toReal_nonneg
  have hρV_int : Integrable ρV volume := integrable_equilibriumDensity hg hV
  let Δ_seq : ℕ → ℝ := fun n ↦
    ∫ y : Space d in K,
      |thermalDensity hg (hV_tilde n) (hφ_θ n) (xStar + (φ n : ℝ) ^ (-((1 : ℝ) / (d : ℝ))) • y) -
        ρV xStar| ∂volume
  have hΔ_zero : Tendsto Δ_seq atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hx_ball.const_mul (volume.real (Metric.ball (0 : Space d) R_K)))
      (fun _ ↦ setIntegral_nonneg hK_meas fun _ _ ↦ abs_nonneg _) (fun n ↦ ?_)
    have hφ_ge1 : 1 ≤ φ n := by have := hφ_k n; omega
    exact setIntegral_affineZoom_le_ball_average hφ_ge1 xStar hK hRK_pos hK_sub
      ((integrable_thermalDensity hg (hV_tilde n) (hφ_θ n)).integrableOn.sub
        (integrableOn_const measure_ball_lt_top.ne)).abs
      (fun _ ↦ abs_nonneg _)
  let I_K : ℕ → ℝ := fun n ↦
    ∫ y : Space d in K,
      thermalDensity hg (hV_tilde n) (hφ_θ n) (xStar + (φ n : ℝ) ^ (-((1 : ℝ) / (d : ℝ))) • y)
      ∂volume
  have hIK_tend : Tendsto I_K atTop (𝓝 (volume.real K * ρV xStar)) := by
    have hdiff_le : ∀ n, |I_K n - volume.real K * ρV xStar| ≤ Δ_seq n := by
      intro n
      have hconst_int : (∫ _ in K, ρV xStar ∂volume) = volume.real K * ρV xStar := by
        rw [setIntegral_const, smul_eq_mul]
      have h1_int := integrableOn_thermalDensity_affineZoom hg (hV_tilde n) (hφ_θ n) xStar
        ((φ n : ℝ) ^ (-((1 : ℝ) / (d : ℝ)))) hK
      have h2_int : IntegrableOn (fun _ : Space d ↦ ρV xStar) K volume :=
        integrableOn_const hK.measure_lt_top.ne
      rw [← hconst_int, ← integral_sub h1_int h2_int]
      exact norm_integral_le_integral_norm
        (fun y : Space d ↦
          thermalDensity hg (hV_tilde n) (hφ_θ n)
            (xStar + (φ n : ℝ) ^ (-((1 : ℝ) / (d : ℝ))) • y) - ρV xStar)
    refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    simp_rw [Real.norm_eq_abs]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hΔ_zero
      (fun _ ↦ abs_nonneg _) hdiff_le
  -- Bound the `L^1(K^k)` distance between `R_k^{φ n}` and `(ρV xStar)^k` via `ε`-`N`
  rw [Metric.tendsto_atTop]
  intro ε hε
  let M_K : ℝ := volume.real K * ρV xStar + 1
  have hMK_pos : 0 < M_K := by positivity
  have hMK_pow_pos : 0 < M_K ^ k := pow_pos hMK_pos k
  have hev_IK : ∀ᶠ n in atTop, I_K n ≤ M_K :=
    hIK_tend.eventually_le_const
      (by have hM : M_K = volume.real K * ρV xStar + 1 := rfl; linarith)
  let η₀ : ℝ := min (1 / 2) (ε / (18 * M_K ^ k))
  have hη₀_pos : 0 < η₀ := by positivity
  have hev_ratio_η := hφ_mono.tendsto_atTop.eventually
    (partitionFunction_ratio_asymptotic hg hV hβ_pos hNβ_top hNβ_half hk hη₀_pos)
  have hC_abs_zero : Tendsto (fun n ↦
      |(((φ n).factorial / (φ n - k).factorial : ℕ) : ℝ) * (((φ n : ℝ) ^ k)⁻¹) - 1|)
      atTop (𝓝 0) := by
    simpa [Real.norm_eq_abs] using tendsto_iff_norm_sub_tendsto_zero.mp hC_tend
  have hB_exp_zero : Tendsto (fun n ↦
      Real.exp (4 * Real.sqrt ((k : ℝ) + 1) * (k : ℝ) *
        Real.sqrt ((φ n - k : ℕ) : ℝ) * β (φ n) * g 0) - 1) atTop (𝓝 0) := by
    have h1 := (Real.continuous_exp.tendsto 0).comp hB_zero
    rw [Real.exp_zero] at h1
    simpa using h1.sub (tendsto_const_nhds (x := (1 : ℝ)))
  have hg_pair_zero : Tendsto (fun n ↦ 1 - Real.exp (-(β (φ n)) * ((k : ℝ) ^ 2 * g 0)))
      atTop (𝓝 0) := by
    have harg : Tendsto (fun n ↦ -(β (φ n)) * ((k : ℝ) ^ 2 * g 0)) atTop (𝓝 0) := by
      simpa using ((hβ_zero.comp hφ_mono.tendsto_atTop).neg).mul_const ((k : ℝ) ^ 2 * g 0)
    have h1 := (Real.continuous_exp.tendsto 0).comp harg
    rw [Real.exp_zero] at h1
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h1
  have hT2_zero : Tendsto (fun n ↦
      (k : ℝ) * Δ_seq n * (M_K + volume.real K * ρV xStar) ^ (k - 1)) atTop (𝓝 0) := by
    simpa using (hΔ_zero.const_mul (k : ℝ)).mul_const ((M_K + volume.real K * ρV xStar) ^ (k - 1))
  have hT3_zero : Tendsto (fun n ↦
      4 * M_K ^ k *
        (Real.exp (-((2 * (k : ℝ) + 3) * (((φ n - k : ℕ) : ℝ) * β (φ n)) * g 0)) *
          (1 + Real.exp (4 * Real.sqrt ((k : ℝ) + 1) * (k : ℝ) *
            Real.sqrt ((φ n - k : ℕ) : ℝ) * β (φ n) * g 0))))
      atTop (𝓝 0) := by
    simpa using htail_zero.const_mul (4 * M_K ^ k)
  have hev_all :=
    (((((hev_IK.and hev_ratio_η).and
      (hC_abs_zero.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < min (1 / 4) η₀)))).and
      (hB_exp_zero.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < min (1 / 4) η₀)))).and
      (hg_pair_zero.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < min (1 / 4) η₀)))).and
      ((hT2_zero.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 3))).and
        (hT3_zero.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 3)))))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev_all
  refine ⟨N₀, fun n hn ↦ ?_⟩
  obtain ⟨⟨⟨⟨⟨hIK_le, hk_lt', hθM', R_ratio, hR_pos, hZ_eq, hR_err⟩,
    hC_err⟩, hB_err⟩, hg_err⟩, hT2_err, hT3_err⟩ := hN₀ n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (setIntegral_nonneg
    (MeasurableSet.univ_pi fun _ ↦ hK_meas) fun _ _ ↦ abs_nonneg _)]
  set N : ℕ := φ n
  set M : ℕ := φ n - k
  set θ_M : ℝ := (M : ℝ) * β N
  set V_tilde : Space d → ℝ := tiltedPotential V N k
  set L_M : ℝ := thermalNormalization hg (hV_tilde n) (hφ_θ n)
  set ρ_M : Space d → ℝ := thermalDensity hg (hV_tilde n) (hφ_θ n)
  set μ_M : Measure (Space d) :=
    (thermalEquilibriumMeasure hg (hV_tilde n) (hφ_θ n) : Measure (Space d))
  set C_Nk : ℝ := ((N.factorial / M.factorial : ℕ) : ℝ) * ((N : ℝ) ^ k)⁻¹
  set c_N : ℝ := (N : ℝ) ^ (-((1 : ℝ) / (d : ℝ)))
  have hL_pos : 0 < L_M := thermalNormalization_pos hg (hV_tilde n) (hφ_θ n)
  have hθM_pos : 0 < θ_M := lt_trans hV.alpha_pos (hφ_θ n)
  have hC_nn : 0 ≤ C_Nk := by positivity
  have hC_le2 : C_Nk ≤ 2 := by
    have := (abs_sub_lt_iff.mp hC_err).1
    have : η₀ ≤ 1 / 2 := min_le_left _ _
    linarith [min_le_right (1 / 4 : ℝ) η₀]
  have hR_le2 : R_ratio ≤ 2 := by
    have := (abs_le.mp hR_err).2
    have : η₀ ≤ 1 / 2 := min_le_left _ _
    linarith
  let B_n : ℝ := 4 * Real.sqrt ((k : ℝ) + 1) * (k : ℝ) * Real.sqrt (M : ℝ) * β N * g 0
  have hBn_nn : 0 ≤ B_n := by
    have := (hβ_pos N).le; have := hg.zero_pos.le; positivity
  let tail_n : ℝ := Real.exp (-((2 * (k : ℝ) + 3) * θ_M * g 0)) * (1 + Real.exp B_n)
  have htail_nn : 0 ≤ tail_n := by positivity
  have hpt : ∀ Y : Fin k → Space d,
      let X_Y : Fin k → Space d := fun i ↦ xStar + c_N • Y i
      |localPointProcessCorrelation d N xStar
          (fun W ↦ Real.exp (-(β N) * hamiltonian g V W) / partitionFunction g V N (β N)) k Y -
        (ρV xStar) ^ k| ≤
        (6 * η₀) * (∏ i : Fin k, ρ_M (X_Y i)) +
        |∏ i : Fin k, ρ_M (X_Y i) - (ρV xStar) ^ k| +
        4 * tail_n * (∏ i : Fin k, ρ_M (X_Y i)) := by
    intro Y
    dsimp only
    set X_Y : Fin k → Space d := fun i ↦ xStar + c_N • Y i
    rw [localPointProcessCorrelation_eq_gibbsExpectation hg hV (hφ_k n) (hβ_pos N) (hφ_θ n)
      xStar Y]
    obtain ⟨C_M, E_M, hCM_pos, hlap_eq, hCM_log, hEM_bnd⟩ :=
      laplace_double_potentialField_asymptotic hg (hV_tilde n) (by have := hφ_k n; omega : 1 ≤ M)
        (hβ_pos N) (hφ_θ n) hk X_Y
    have hlap_eq' :
        (∫ Z : Fin M → Space d,
          Real.exp (-2 * (M : ℝ) * β N *
            ∑ i : Fin k, potentialField g (empiricalMeasure Z) (X_Y i))
          ∂gibbsMeasure g V_tilde M (β N)) =
        C_M * Real.exp (-2 * θ_M * ∑ i : Fin k, potentialField g μ_M (X_Y i)) + E_M := by
      dsimp only [θ_M]; simpa [mul_assoc] using hlap_eq
    rw [hlap_eq', hZ_eq]
    have hθ_tilt_V : ∀ i : Fin k, θ_M * V_tilde (X_Y i) = (N : ℝ) * β N * V (X_Y i) := by
      intro i
      have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hMN : ((N - k : ℕ) : ℝ) = (M : ℝ) := rfl
      dsimp only [θ_M, V_tilde]
      rw [tiltedPotential_def, hMN]
      field_simp [hM_ne]
    have hprod_def : (∏ i : Fin k, ρ_M (X_Y i)) =
        (L_M ^ k)⁻¹ *
          Real.exp (-θ_M * ∑ i : Fin k, (2 * potentialField g μ_M (X_Y i) + V_tilde (X_Y i))) := by
      simp_rw [ρ_M, thermalDensity_def, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_univ, Fintype.card_fin, inv_pow, ← Real.exp_sum, Finset.mul_sum]
      rfl
    have hprod_ρ :
        (thermalNormalization hg (isAdmissiblePotential_tiltedPotential hV hk_lt') hθM') ^
            (-(k : ℤ)) *
          Real.exp (-(β N) * ((N : ℝ) * ∑ i : Fin k, V (X_Y i))) *
          Real.exp (-2 * θ_M * ∑ i : Fin k, potentialField g μ_M (X_Y i)) =
        ∏ i : Fin k, ρ_M (X_Y i) := by
      have hL_eq :
          thermalNormalization hg (isAdmissiblePotential_tiltedPotential hV hk_lt') hθM' = L_M :=
        rfl
      rw [hL_eq, zpow_neg, zpow_natCast, hprod_def, mul_assoc (L_M ^ k)⁻¹, ← Real.exp_add]
      congr 2
      have hrhs : -θ_M * ∑ i : Fin k, (2 * potentialField g μ_M (X_Y i) + V_tilde (X_Y i)) =
          -2 * θ_M * ∑ i : Fin k, potentialField g μ_M (X_Y i) -
            (N : ℝ) * β N * ∑ i : Fin k, V (X_Y i) := by
        rw [Finset.mul_sum]
        simp_rw [mul_add, neg_mul, hθ_tilt_V]
        rw [Finset.sum_add_distrib]
        simp_rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
        ring
      rw [hrhs]
      ring
    have hCM_sub : |C_M - 1| ≤ η₀ := by
      have hlo : Real.exp (-B_n) ≤ C_M := by
        have := (abs_le.mp hCM_log).1
        calc Real.exp (-B_n) ≤ Real.exp (Real.log C_M) := Real.exp_le_exp.mpr this
          _ = C_M := Real.exp_log hCM_pos
      have hhi : C_M ≤ Real.exp B_n := by
        have := (abs_le.mp hCM_log).2
        calc C_M = Real.exp (Real.log C_M) := (Real.exp_log hCM_pos).symm
          _ ≤ Real.exp B_n := Real.exp_le_exp.mpr this
      have hexp_lo : 1 - B_n ≤ Real.exp (-B_n) := by
        have := Real.add_one_le_exp (-B_n); linarith only [this]
      have hB_le_exp : B_n ≤ Real.exp B_n - 1 := by
        have := Real.add_one_le_exp B_n; linarith only [this]
      have hBe : Real.exp B_n - 1 ≤ η₀ :=
        le_of_lt (lt_of_lt_of_le hB_err (min_le_right _ _))
      rw [abs_le]
      constructor <;> linarith only [hlo, hhi, hexp_lo, hB_le_exp, hBe]
    let g_fac : ℝ := Real.exp (-(β N) * ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, g (X_Y i - X_Y j))
    have hg_fac_pos : 0 < g_fac := Real.exp_pos _
    have hg_fac_le1 : g_fac ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have hsum_nn : 0 ≤ ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, g (X_Y i - X_Y j) :=
        Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hg.nonneg _
      nlinarith only [hβ_pos N, hsum_nn]
    have hg_fac_lo : 1 - η₀ ≤ g_fac := by
      have hsum_le : ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, g (X_Y i - X_Y j) ≤
          (k : ℝ) ^ 2 * g 0 := by
        calc ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, g (X_Y i - X_Y j)
            ≤ ∑ _ : Fin k, ∑ _ : Fin k, g 0 := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              calc ∑ j ∈ Finset.univ.erase i, g (X_Y i - X_Y j)
                  ≤ ∑ j : Fin k, g (X_Y i - X_Y j) :=
                    Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
                      fun _ _ _ ↦ hg.nonneg _
                _ ≤ ∑ _ : Fin k, g 0 := Finset.sum_le_sum fun j _ ↦ hg.le_zero _
          _ = (k : ℝ) ^ 2 * g 0 := by simp [sq]; ring
      have hexp_ge : Real.exp (-(β N) * ((k : ℝ) ^ 2 * g 0)) ≤ g_fac := by
        refine Real.exp_le_exp.mpr ?_
        nlinarith only [hβ_pos N, hsum_le]
      have hge1 : 1 - η₀ ≤ Real.exp (-(β N) * ((k : ℝ) ^ 2 * g 0)) := by
        have := lt_of_lt_of_le hg_err (min_le_right _ _)
        linarith only [this]
      linarith only [hexp_ge, hge1]
    have hα_err : |C_Nk * R_ratio * C_M * g_fac - 1| ≤ 6 * η₀ := by
      have hid : C_Nk * R_ratio * C_M * g_fac - 1 =
          (C_Nk - 1) * (R_ratio * C_M * g_fac) + (R_ratio - 1) * (C_M * g_fac) +
            (C_M - 1) * g_fac + (g_fac - 1) := by ring
      have hC_sub_le : |C_Nk - 1| ≤ η₀ :=
        le_of_lt (lt_of_lt_of_le hC_err (min_le_right _ _))
      have hR_le15 : R_ratio ≤ 3 / 2 := by
        have := (abs_le.mp hR_err).2; have : η₀ ≤ 1 / 2 := min_le_left _ _
        linarith only [this, ‹R_ratio - 1 ≤ η₀›]
      have hCM_le15 : C_M ≤ 3 / 2 := by
        have := (abs_le.mp hCM_sub).2; have : η₀ ≤ 1 / 2 := min_le_left _ _
        linarith only [this, ‹C_M - 1 ≤ η₀›]
      have h1' : |(C_Nk - 1) * (R_ratio * C_M * g_fac)| ≤ (9 / 4 : ℝ) * η₀ := by
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ R_ratio * C_M * g_fac)]
        have hRC : R_ratio * C_M ≤ 9 / 4 := by
          nlinarith only [hR_le15, hCM_le15, hR_pos, hCM_pos]
        have hRCg : R_ratio * C_M * g_fac ≤ 9 / 4 :=
          (mul_le_of_le_one_right (by positivity) hg_fac_le1).trans hRC
        calc |C_Nk - 1| * (R_ratio * C_M * g_fac) ≤ η₀ * (9 / 4 : ℝ) :=
              mul_le_mul hC_sub_le hRCg (by positivity) (by linarith only [hη₀_pos])
          _ = (9 / 4 : ℝ) * η₀ := by ring
      have h2' : |(R_ratio - 1) * (C_M * g_fac)| ≤ (3 / 2 : ℝ) * η₀ := by
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ C_M * g_fac)]
        have hCg : C_M * g_fac ≤ 3 / 2 :=
          (mul_le_of_le_one_right hCM_pos.le hg_fac_le1).trans hCM_le15
        calc |R_ratio - 1| * (C_M * g_fac) ≤ η₀ * (3 / 2 : ℝ) :=
              mul_le_mul hR_err hCg (by positivity) (by linarith only [hη₀_pos])
          _ = (3 / 2 : ℝ) * η₀ := by ring
      have h3 : |(C_M - 1) * g_fac| ≤ η₀ := by
        rw [abs_mul, abs_of_nonneg hg_fac_pos.le]
        calc |C_M - 1| * g_fac ≤ η₀ * 1 :=
              mul_le_mul hCM_sub hg_fac_le1 hg_fac_pos.le (by linarith only [hη₀_pos])
          _ = η₀ := mul_one _
      have h4 : |g_fac - 1| ≤ η₀ := by
        rw [abs_le]; constructor <;> linarith only [hg_fac_le1, hg_fac_lo]
      calc |C_Nk * R_ratio * C_M * g_fac - 1|
          ≤ |(C_Nk - 1) * (R_ratio * C_M * g_fac)| + |(R_ratio - 1) * (C_M * g_fac)| +
              |(C_M - 1) * g_fac| + |g_fac - 1| := by
            rw [hid]
            calc _ ≤ |(C_Nk - 1) * (R_ratio * C_M * g_fac) + (R_ratio - 1) * (C_M * g_fac) +
                    (C_M - 1) * g_fac| + |g_fac - 1| := abs_add_le _ _
              _ ≤ |(C_Nk - 1) * (R_ratio * C_M * g_fac) + (R_ratio - 1) * (C_M * g_fac)| +
                    |(C_M - 1) * g_fac| + |g_fac - 1| := by
                  linarith [abs_add_le
                    ((C_Nk - 1) * (R_ratio * C_M * g_fac) + (R_ratio - 1) * (C_M * g_fac))
                    ((C_M - 1) * g_fac)]
              _ ≤ _ := by
                  linarith [abs_add_le
                    ((C_Nk - 1) * (R_ratio * C_M * g_fac)) ((R_ratio - 1) * (C_M * g_fac))]
        _ ≤ (9 / 4 : ℝ) * η₀ + (3 / 2 : ℝ) * η₀ + η₀ + η₀ := by linarith
        _ ≤ 6 * η₀ := by linarith
    have hρ_prod_nn : 0 ≤ ∏ i : Fin k, ρ_M (X_Y i) :=
      Finset.prod_nonneg fun i _ ↦ (thermalDensity_pos hg (hV_tilde n) (hφ_θ n) _).le
    -- Split the total expression into main term + `T₃`
    let T₃ : ℝ := C_Nk * R_ratio *
      (thermalNormalization hg (isAdmissiblePotential_tiltedPotential hV hk_lt') hθM') ^
        (-(k : ℤ)) *
      Real.exp (-(β N) * ((∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, g (X_Y i - X_Y j)) +
        (N : ℝ) * ∑ i : Fin k, V (X_Y i))) * E_M
    have hdecomp :
        C_Nk * (R_ratio *
          (thermalNormalization hg (isAdmissiblePotential_tiltedPotential hV hk_lt') hθM') ^
            (-(k : ℤ))) *
          Real.exp (-(β N) * ((∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, g (X_Y i - X_Y j)) +
            (N : ℝ) * ∑ i : Fin k, V (X_Y i))) *
          (C_M * Real.exp (-2 * θ_M * ∑ i : Fin k, potentialField g μ_M (X_Y i)) + E_M) -
        (ρV xStar) ^ k =
        (C_Nk * R_ratio * C_M * g_fac - 1) * (∏ i : Fin k, ρ_M (X_Y i)) +
          (∏ i : Fin k, ρ_M (X_Y i) - (ρV xStar) ^ k) + T₃ := by
      have hexp_split :
          Real.exp (-(β N) * ((∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, g (X_Y i - X_Y j)) +
            (N : ℝ) * ∑ i : Fin k, V (X_Y i))) =
          g_fac * Real.exp (-(β N) * ((N : ℝ) * ∑ i : Fin k, V (X_Y i))) := by
        rw [mul_add, Real.exp_add]
      have hmain :
          C_Nk * (R_ratio *
            (thermalNormalization hg (isAdmissiblePotential_tiltedPotential hV hk_lt') hθM') ^
              (-(k : ℤ))) *
            Real.exp (-(β N) * ((∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, g (X_Y i - X_Y j)) +
              (N : ℝ) * ∑ i : Fin k, V (X_Y i))) *
            (C_M * Real.exp (-2 * θ_M * ∑ i : Fin k, potentialField g μ_M (X_Y i))) =
          (C_Nk * R_ratio * C_M * g_fac) * (∏ i : Fin k, ρ_M (X_Y i)) := by
        calc _ = (C_Nk * R_ratio * C_M * g_fac) *
              ((thermalNormalization hg (isAdmissiblePotential_tiltedPotential hV hk_lt') hθM') ^
                  (-(k : ℤ)) *
                Real.exp (-(β N) * ((N : ℝ) * ∑ i : Fin k, V (X_Y i))) *
                Real.exp (-2 * θ_M * ∑ i : Fin k, potentialField g μ_M (X_Y i))) := by
              rw [hexp_split]; ring
          _ = (C_Nk * R_ratio * C_M * g_fac) * (∏ i : Fin k, ρ_M (X_Y i)) := by
              rw [hprod_ρ]
      calc _ = C_Nk * (R_ratio *
              (thermalNormalization hg (isAdmissiblePotential_tiltedPotential hV hk_lt') hθM') ^
                (-(k : ℤ))) *
              Real.exp (-(β N) * ((∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, g (X_Y i - X_Y j)) +
                (N : ℝ) * ∑ i : Fin k, V (X_Y i))) *
              (C_M * Real.exp (-2 * θ_M * ∑ i : Fin k, potentialField g μ_M (X_Y i))) +
            T₃ - (ρV xStar) ^ k := by dsimp only [T₃]; ring
        _ = (C_Nk * R_ratio * C_M * g_fac) * (∏ i : Fin k, ρ_M (X_Y i)) +
              T₃ - (ρV xStar) ^ k := by rw [hmain]
        _ = _ := by ring
    have hT3_le : |T₃| ≤ 4 * tail_n * (∏ i : Fin k, ρ_M (X_Y i)) := by
      have hL_eq :
          thermalNormalization hg (isAdmissiblePotential_tiltedPotential hV hk_lt') hθM' = L_M :=
        rfl
      have hV_exp_le :
          (L_M ^ k)⁻¹ * Real.exp (-(β N) * ((N : ℝ) * ∑ i : Fin k, V (X_Y i))) ≤
          Real.exp (2 * (k : ℝ) * θ_M * g 0) * (∏ i : Fin k, ρ_M (X_Y i)) := by
        rw [hprod_def, mul_left_comm _ (L_M ^ k)⁻¹, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        have hpot_le : ∑ i : Fin k, potentialField g μ_M (X_Y i) ≤ (k : ℝ) * g 0 := by
          have h1 : ∀ i : Fin k, potentialField g μ_M (X_Y i) ≤ g 0 := fun i ↦ by
            rw [potentialField_def]
            have hint : Integrable (fun y : Space d ↦ g (X_Y i - y)) μ_M :=
              Integrable.of_bound
                (hg.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
                (g 0) (ae_of_all _ fun y ↦ by
                  rw [Real.norm_eq_abs, abs_of_nonneg (hg.nonneg _)]; exact hg.le_zero _)
            calc ∫ y : Space d, g (X_Y i - y) ∂μ_M
                ≤ ∫ _ : Space d, g 0 ∂μ_M :=
                  integral_mono hint (integrable_const _) fun y ↦ hg.le_zero _
              _ = g 0 := by simp
          calc ∑ i : Fin k, potentialField g μ_M (X_Y i)
              ≤ ∑ _ : Fin k, g 0 := Finset.sum_le_sum fun i _ ↦ h1 i
            _ = (k : ℝ) * g 0 := by simp [nsmul_eq_mul]
        have hrhs : -θ_M * ∑ i : Fin k, (2 * potentialField g μ_M (X_Y i) + V_tilde (X_Y i)) =
            -2 * θ_M * ∑ i : Fin k, potentialField g μ_M (X_Y i) -
              (N : ℝ) * β N * ∑ i : Fin k, V (X_Y i) := by
          rw [Finset.mul_sum]
          simp_rw [mul_add, neg_mul, hθ_tilt_V]
          rw [Finset.sum_add_distrib]
          simp_rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
          ring
        rw [hrhs]
        nlinarith only [hθM_pos, hpot_le]
      have hexp_gV_le :
          Real.exp (-(β N) * ((∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, g (X_Y i - X_Y j)) +
            (N : ℝ) * ∑ i : Fin k, V (X_Y i))) ≤
          Real.exp (-(β N) * ((N : ℝ) * ∑ i : Fin k, V (X_Y i))) := by
        rw [mul_add, Real.exp_add]
        exact mul_le_of_le_one_left (Real.exp_pos _).le hg_fac_le1
      have hEM_tail : Real.exp (2 * (k : ℝ) * θ_M * g 0) * |E_M| ≤ tail_n := by
        have hEM_bnd' : |E_M| ≤
            Real.exp (-((4 * (k : ℝ) + 3) * θ_M * g 0)) * (1 + Real.exp B_n) := by
          dsimp only [θ_M, B_n]
          simpa [mul_assoc] using hEM_bnd
        calc Real.exp (2 * (k : ℝ) * θ_M * g 0) * |E_M|
            ≤ Real.exp (2 * (k : ℝ) * θ_M * g 0) *
                (Real.exp (-((4 * (k : ℝ) + 3) * θ_M * g 0)) * (1 + Real.exp B_n)) :=
              mul_le_mul_of_nonneg_left hEM_bnd' (Real.exp_pos _).le
          _ = (Real.exp (2 * (k : ℝ) * θ_M * g 0) *
                Real.exp (-((4 * (k : ℝ) + 3) * θ_M * g 0))) * (1 + Real.exp B_n) := by ring
          _ = tail_n := by
              rw [← Real.exp_add]
              dsimp only [tail_n]
              congr 2; ring
      dsimp only [T₃]
      rw [hL_eq, zpow_neg, zpow_natCast, abs_mul, abs_mul, abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ C_Nk * R_ratio),
        abs_of_nonneg (by positivity : 0 ≤ (L_M ^ k)⁻¹),
        abs_of_pos (Real.exp_pos _)]
      calc C_Nk * R_ratio * (L_M ^ k)⁻¹ *
            Real.exp (-(β N) * ((∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, g (X_Y i - X_Y j)) +
              (N : ℝ) * ∑ i : Fin k, V (X_Y i))) * |E_M|
          ≤ 4 * ((L_M ^ k)⁻¹ * Real.exp (-(β N) * ((N : ℝ) * ∑ i : Fin k, V (X_Y i)))) *
              |E_M| := by
            have hCR : C_Nk * R_ratio ≤ 4 := by
              nlinarith only [hC_le2, hR_le2, hC_nn, hR_pos]
            have hnn1 : 0 ≤ (L_M ^ k)⁻¹ *
                Real.exp (-(β N) * ((∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, g (X_Y i - X_Y j)) +
                  (N : ℝ) * ∑ i : Fin k, V (X_Y i))) := by positivity
            have hstep1 : C_Nk * R_ratio * ((L_M ^ k)⁻¹ *
                Real.exp (-(β N) * ((∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, g (X_Y i - X_Y j)) +
                  (N : ℝ) * ∑ i : Fin k, V (X_Y i)))) ≤
                4 * ((L_M ^ k)⁻¹ * Real.exp (-(β N) * ((N : ℝ) * ∑ i : Fin k, V (X_Y i)))) :=
              mul_le_mul hCR (mul_le_mul_of_nonneg_left hexp_gV_le (by positivity)) hnn1
                (by norm_num)
            calc _ = C_Nk * R_ratio * ((L_M ^ k)⁻¹ *
                  Real.exp (-(β N) * ((∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, g (X_Y i - X_Y j)) +
                    (N : ℝ) * ∑ i : Fin k, V (X_Y i)))) * |E_M| := by ring
              _ ≤ _ := mul_le_mul_of_nonneg_right hstep1 (abs_nonneg _)
        _ ≤ 4 * (Real.exp (2 * (k : ℝ) * θ_M * g 0) * (∏ i : Fin k, ρ_M (X_Y i))) * |E_M| := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hV_exp_le (by norm_num))
              (abs_nonneg _)
        _ = 4 * (Real.exp (2 * (k : ℝ) * θ_M * g 0) * |E_M|) * (∏ i : Fin k, ρ_M (X_Y i)) := by
            ring
        _ ≤ 4 * tail_n * (∏ i : Fin k, ρ_M (X_Y i)) := by
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hEM_tail (by norm_num))
              hρ_prod_nn
    rw [hdecomp]
    have h1 : |(C_Nk * R_ratio * C_M * g_fac - 1) * (∏ i : Fin k, ρ_M (X_Y i))| ≤
        (6 * η₀) * (∏ i : Fin k, ρ_M (X_Y i)) := by
      rw [abs_mul, abs_of_nonneg hρ_prod_nn]
      exact mul_le_mul_of_nonneg_right hα_err hρ_prod_nn
    calc |(C_Nk * R_ratio * C_M * g_fac - 1) * (∏ i : Fin k, ρ_M (X_Y i)) +
            (∏ i : Fin k, ρ_M (X_Y i) - (ρV xStar) ^ k) + T₃|
        ≤ |(C_Nk * R_ratio * C_M * g_fac - 1) * (∏ i : Fin k, ρ_M (X_Y i)) +
            (∏ i : Fin k, ρ_M (X_Y i) - (ρV xStar) ^ k)| + |T₃| := abs_add_le _ _
      _ ≤ |(C_Nk * R_ratio * C_M * g_fac - 1) * (∏ i : Fin k, ρ_M (X_Y i))| +
            |∏ i : Fin k, ρ_M (X_Y i) - (ρV xStar) ^ k| + |T₃| := by
          linarith [abs_add_le
            ((C_Nk * R_ratio * C_M * g_fac - 1) * (∏ i : Fin k, ρ_M (X_Y i)))
            (∏ i : Fin k, ρ_M (X_Y i) - (ρV xStar) ^ k)]
      _ ≤ _ := by linarith
  -- Integrate `hpt` over `Ωk := Set.pi Set.univ (fun _ : Fin k ↦ K)`
  let Ωk : Set (Fin k → Space d) := Set.pi Set.univ (fun _ : Fin k ↦ K)
  have hΩk_meas : MeasurableSet Ωk := MeasurableSet.univ_pi fun _ ↦ hK_meas
  have hΩk_comp : IsCompact Ωk := isCompact_univ_pi fun _ ↦ hK
  let μpi : Measure (Fin k → Space d) := Measure.pi (fun _ ↦ volume)
  have hρ_zoom_int : IntegrableOn (fun y : Space d ↦ ρ_M (xStar + c_N • y)) K volume :=
    integrableOn_thermalDensity_affineZoom hg (hV_tilde n) (hφ_θ n) xStar c_N hK
  have hprod_int : IntegrableOn (fun Y : Fin k → Space d ↦ ∏ i : Fin k, ρ_M (xStar + c_N • Y i))
      Ωk μpi :=
    integrableOn_prod_thermalDensity_affineZoom hg (hV_tilde n) (hφ_θ n) xStar c_N hK k
  have hprod_eval :
      (∫ Y : Fin k → Space d in Ωk, ∏ i : Fin k, ρ_M (xStar + c_N • Y i) ∂μpi) =
      (I_K n) ^ k :=
    setIntegral_pi_univ_pi_prod K hK_meas (fun y ↦ ρ_M (xStar + c_N • y)) hρ_zoom_int
  have hIK_nn : 0 ≤ I_K n :=
    setIntegral_nonneg hK_meas fun _ _ ↦ (thermalDensity_pos hg (hV_tilde n) (hφ_θ n) _).le
  have hIK_pow_le : (I_K n) ^ k ≤ M_K ^ k := pow_le_pow_left₀ hIK_nn hIK_le k
  -- Integrability of LHS (`localPointProcessCorrelation`) on `Ωk`
  have hcorr_int : IntegrableOn
      (fun Y : Fin k → Space d ↦
        |localPointProcessCorrelation d N xStar
            (fun W ↦ Real.exp (-(β N) * hamiltonian g V W) / partitionFunction g V N (β N)) k Y -
          (ρV xStar) ^ k|)
      Ωk μpi := by
    have hdens_meas : Measurable (fun W : Fin N → Space d ↦
        Real.exp (-(β N) * hamiltonian g V W) / partitionFunction g V N (β N)) :=
      ((measurable_const.mul (measurable_hamiltonian hg hV N)).exp).div_const _
    have hdens_nn : ∀ W : Fin N → Space d,
        0 ≤ Real.exp (-(β N) * hamiltonian g V W) / partitionFunction g V N (β N) :=
      fun W : Fin N → Space d ↦
        div_nonneg (Real.exp_pos _).le (partitionFunction_pos hg hV (hβ_pos N)
        (by
          have h1 : ((N - k : ℕ) : ℝ) * β N ≤ (N : ℝ) * β N :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le N k)) (hβ_pos N).le
          exact (hφ_θ n).le.trans h1)).le
    have hdens_int : Integrable (fun W : Fin N → Space d ↦
        Real.exp (-(β N) * hamiltonian g V W) / partitionFunction g V N (β N))
        (Measure.pi (fun _ ↦ volume)) := by
      have h_int : Integrable (fun W : Fin N → Space d ↦
          Real.exp (-(β N) * hamiltonian g V W)) (Measure.pi (fun _ ↦ volume)) := by
        by_contra hnot
        have hpos := partitionFunction_pos hg hV (hβ_pos N) (by
          have h1 : ((N - k : ℕ) : ℝ) * β N ≤ (N : ℝ) * β N :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le N k)) (hβ_pos N).le
          exact (hφ_θ n).le.trans h1)
        rw [partitionFunction_def, integral_undef hnot] at hpos
        exact lt_irrefl 0 hpos
      exact h_int.div_const _
    have hdens_prob : ∫ W : Fin N → Space d,
        Real.exp (-(β N) * hamiltonian g V W) / partitionFunction g V N (β N)
        ∂Measure.pi (fun _ ↦ volume) = 1 := by
      rw [integral_div, ← partitionFunction_def,
        div_self (partitionFunction_pos hg hV (hβ_pos N) (by
          have h1 : ((N - k : ℕ) : ℝ) * β N ≤ (N : ℝ) * β N :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le N k)) (hβ_pos N).le
          exact (hφ_θ n).le.trans h1)).ne']
    have hdens_symm : ∀ (σ : Equiv.Perm (Fin N)) (W : Fin N → Space d),
        Real.exp (-(β N) * hamiltonian g V (W ∘ σ)) / partitionFunction g V N (β N) =
        Real.exp (-(β N) * hamiltonian g V W) / partitionFunction g V N (β N) := by
      intro σ W; rw [hamiltonian_comp_perm]
    have hloc := (localPointProcess_hasCorrelationFunctions (by have := hφ_k n; omega) hd xStar
      hdens_meas hdens_nn hdens_int hdens_prob hdens_symm).locallyIntegrable k
    exact ((hloc.integrableOn_isCompact hΩk_comp).sub
      (integrableOn_const hΩk_comp.measure_lt_top.ne)).norm
  -- Bound the product-difference integral `∫_{Ωk} |∏ ρ_M - (ρV xStar)^k| dY < ε / 3`
  have hprod_diff_int :
      (∫ Y in Ωk, |∏ i : Fin k, ρ_M (xStar + c_N • Y i) - (ρV xStar) ^ k| ∂μpi) < ε / 3 := by
    have hconst_pow : (ρV xStar) ^ k = ∏ _ : Fin k, ρV xStar := by simp
    have hpt_prod : ∀ Y : Fin k → Space d,
        |∏ i : Fin k, ρ_M (xStar + c_N • Y i) - (ρV xStar) ^ k| ≤
        ∑ i : Fin k, |ρ_M (xStar + c_N • Y i) - ρV xStar| *
          ∏ j ∈ Finset.univ.erase i, (ρ_M (xStar + c_N • Y j) + ρV xStar) := by
      intro Y
      rw [hconst_pow]
      refine (abs_finset_prod_sub_le (fun i ↦ ρ_M (xStar + c_N • Y i))
        (fun _ ↦ ρV xStar)).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀
        (fun _ _ ↦ le_trans (abs_nonneg _) (le_max_left _ _))
        fun j _ ↦ ?_) (abs_nonneg _)
      rw [abs_of_nonneg (thermalDensity_pos hg (hV_tilde n) (hφ_θ n) _).le, abs_of_nonneg hρV_nn]
      exact max_le (le_add_of_nonneg_right hρV_nn)
        (le_add_of_nonneg_left (thermalDensity_pos hg (hV_tilde n) (hφ_θ n) _).le)
    let S_sum : ℝ := volume.real K * ρV xStar
    have hS_sum_nn : 0 ≤ S_sum := mul_nonneg measureReal_nonneg hρV_nn
    have hsum_zoom_int : IntegrableOn (fun y : Space d ↦ ρ_M (xStar + c_N • y) + ρV xStar)
        K volume :=
      hρ_zoom_int.add (integrableOn_const hK.measure_lt_top.ne)
    have hsum_zoom_eval : (∫ y in K, (ρ_M (xStar + c_N • y) + ρV xStar) ∂volume) =
        I_K n + S_sum := by
      rw [integral_add hρ_zoom_int (integrableOn_const hK.measure_lt_top.ne), setIntegral_const,
        smul_eq_mul]
    have hterm_i_int (i : Fin k) : IntegrableOn
        (fun Y : Fin k → Space d ↦ |ρ_M (xStar + c_N • Y i) - ρV xStar| *
          ∏ j ∈ Finset.univ.erase i, (ρ_M (xStar + c_N • Y j) + ρV xStar)) Ωk μpi := by
      let B' : ℝ := L_M⁻¹ + ρV xStar
      have hB'_nn : 0 ≤ B' := add_nonneg (inv_nonneg.mpr hL_pos.le) hρV_nn
      have hΩk_fin : μpi Ωk < ⊤ := by
        rw [Measure.pi_pi]; exact ENNReal.prod_lt_top fun _ _ ↦ hK.measure_lt_top
      have hmeas_i : Measurable (fun Y : Fin k → Space d ↦
          |ρ_M (xStar + c_N • Y i) - ρV xStar| *
            ∏ j ∈ Finset.univ.erase i, (ρ_M (xStar + c_N • Y j) + ρV xStar)) :=
        (((measurable_thermalDensity hg (hV_tilde n) (hφ_θ n)).comp (by fun_prop)).sub
          measurable_const).norm.mul
          (Finset.measurable_prod _ fun j _ ↦
            ((measurable_thermalDensity hg (hV_tilde n) (hφ_θ n)).comp (by fun_prop)).add
              measurable_const)
      refine IntegrableOn.of_bound hΩk_fin hmeas_i.aestronglyMeasurable (B' ^ k)
        (ae_of_all _ fun Y ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_abs, Finset.abs_prod]
      have h1 : |ρ_M (xStar + c_N • Y i) - ρV xStar| ≤ B' := by
        have hlo : -B' ≤ ρ_M (xStar + c_N • Y i) - ρV xStar := by
          have := (thermalDensity_pos hg (hV_tilde n) (hφ_θ n) (xStar + c_N • Y i)).le
          have := inv_nonneg.mpr hL_pos.le
          dsimp only [B']; linarith
        have hhi : ρ_M (xStar + c_N • Y i) - ρV xStar ≤ B' := by
          have := thermalDensity_le_inv_normalization hg (hV_tilde n) (hφ_θ n)
            (xStar + c_N • Y i)
          dsimp only [B']; linarith
        exact abs_le.mpr ⟨hlo, hhi⟩
      have h2 : (∏ j ∈ Finset.univ.erase i, |ρ_M (xStar + c_N • Y j) + ρV xStar|) ≤
          B' ^ (k - 1) := by
        calc _ ≤ ∏ _ ∈ Finset.univ.erase i, B' := by
              refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun j _ ↦ ?_
              rw [abs_of_nonneg (add_nonneg (thermalDensity_pos hg (hV_tilde n) (hφ_θ n) _).le
                hρV_nn)]
              have := thermalDensity_le_inv_normalization hg (hV_tilde n) (hφ_θ n)
                (xStar + c_N • Y j)
              dsimp only [B']; linarith
          _ = B' ^ (Finset.univ.erase i).card := Finset.prod_const B'
          _ = B' ^ (k - 1) := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      calc _ ≤ B' * B' ^ (k - 1) :=
        mul_le_mul h1 h2 (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) hB'_nn
        _ = B' ^ k := by
            conv_rhs => rw [← Nat.sub_add_cancel hk, pow_succ']
    have hterm_i_eval (i : Fin k) :
        (∫ Y in Ωk, |ρ_M (xStar + c_N • Y i) - ρV xStar| *
          ∏ j ∈ Finset.univ.erase i, (ρ_M (xStar + c_N • Y j) + ρV xStar) ∂μpi) =
        Δ_seq n * (I_K n + S_sum) ^ (k - 1) := by
      cases k with
      | zero => exact Fin.elim0 i
      | succ m =>
        have hpi_rest : μpi.restrict Ωk = Measure.pi (fun _ : Fin (m + 1) ↦ volume.restrict K) := by
          dsimp only [μpi, Ωk]; rw [Measure.restrict_pi_pi]
        rw [hpi_rest]
        have hmp := MeasureTheory.measurePreserving_piFinSuccAbove
          (fun _ : Fin (m + 1) ↦ volume.restrict K) i
        rw [← hmp.symm.integral_comp']
        have hrew : (fun p : Space d × (Fin m → Space d) ↦
            |ρ_M (xStar + c_N • (MeasurableEquiv.piFinSuccAbove (fun _ ↦ Space d) i).symm p i) -
                ρV xStar| *
              ∏ j ∈ Finset.univ.erase i,
                (ρ_M (xStar + c_N •
                  (MeasurableEquiv.piFinSuccAbove (fun _ ↦ Space d) i).symm p j) + ρV xStar)) =
            fun p : Space d × (Fin m → Space d) ↦
              |ρ_M (xStar + c_N • p.1) - ρV xStar| *
                ∏ r : Fin m, (ρ_M (xStar + c_N • p.2 r) + ρV xStar) := by
          ext p
          congr 1
          · simp
          · symm
            refine Finset.prod_bij (fun (r : Fin m) _ ↦ i.succAbove r) ?_ ?_ ?_ ?_
            · intro r _; simp [Fin.succAbove_ne]
            · intro r₁ _ r₂ _ h; exact Fin.succAbove_right_injective h
            · intro j hj
              simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj
              obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hj
              exact ⟨r, Finset.mem_univ r, rfl⟩
            · intro r _; simp
        rw [hrew,
          integral_prod_mul
            (fun y : Space d ↦ |ρ_M (xStar + c_N • y) - ρV xStar|)
            (fun Y : Fin m → Space d ↦ ∏ r : Fin m, (ρ_M (xStar + c_N • Y r) + ρV xStar)),
          Nat.add_sub_cancel]
        congr 1
        rw [← Measure.restrict_pi_pi,
          setIntegral_pi_univ_pi_prod K hK_meas
            (fun y : Space d ↦ ρ_M (xStar + c_N • y) + ρV xStar) hsum_zoom_int,
          hsum_zoom_eval]
    calc (∫ Y in Ωk, |∏ i : Fin k, ρ_M (xStar + c_N • Y i) - (ρV xStar) ^ k| ∂μpi)
        ≤ ∫ Y in Ωk, ∑ i : Fin k, |ρ_M (xStar + c_N • Y i) - ρV xStar| *
            ∏ j ∈ Finset.univ.erase i, (ρ_M (xStar + c_N • Y j) + ρV xStar) ∂μpi :=
          setIntegral_mono_on
            ((hprod_int.sub (integrableOn_const hΩk_comp.measure_lt_top.ne)).norm)
            (integrable_finset_sum_fn (Finset.univ : Finset (Fin k)) (μpi.restrict Ωk) _
              fun i _ ↦ hterm_i_int i)
            hΩk_meas fun Y _ ↦ hpt_prod Y
      _ = ∑ i : Fin k, ∫ Y in Ωk, |ρ_M (xStar + c_N • Y i) - ρV xStar| *
            ∏ j ∈ Finset.univ.erase i, (ρ_M (xStar + c_N • Y j) + ρV xStar) ∂μpi :=
          integral_finset_sum_fn (Finset.univ : Finset (Fin k)) (μpi.restrict Ωk) _
            fun i _ ↦ hterm_i_int i
      _ = (k : ℝ) * Δ_seq n * (I_K n + S_sum) ^ (k - 1) := by
          simp only [hterm_i_eval, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
          ring
      _ ≤ (k : ℝ) * Δ_seq n * (M_K + S_sum) ^ (k - 1) := by
          refine mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (add_nonneg hIK_nn hS_sum_nn) (by linarith) (k - 1))
            (by positivity)
      _ < ε / 3 := hT2_err
  -- Combine all three integrated bounds
  have hRHS_int : IntegrableOn (fun Y : Fin k → Space d ↦
      (6 * η₀) * (∏ i : Fin k, ρ_M (xStar + c_N • Y i)) +
      |∏ i : Fin k, ρ_M (xStar + c_N • Y i) - (ρV xStar) ^ k| +
      4 * tail_n * (∏ i : Fin k, ρ_M (xStar + c_N • Y i))) Ωk μpi :=
    ((hprod_int.const_mul (6 * η₀)).add
      ((hprod_int.sub (integrableOn_const hΩk_comp.measure_lt_top.ne)).norm)).add
      (hprod_int.const_mul (4 * tail_n))
  have hint_mono := setIntegral_mono_on hcorr_int hRHS_int hΩk_meas fun Y _ ↦ hpt Y
  have hint_split :
      (∫ Y in Ωk,
        ((6 * η₀) * (∏ i : Fin k, ρ_M (xStar + c_N • Y i)) +
          |∏ i : Fin k, ρ_M (xStar + c_N • Y i) - (ρV xStar) ^ k| +
          4 * tail_n * (∏ i : Fin k, ρ_M (xStar + c_N • Y i))) ∂μpi) =
      (6 * η₀) * (I_K n) ^ k +
        (∫ Y in Ωk, |∏ i : Fin k, ρ_M (xStar + c_N • Y i) - (ρV xStar) ^ k| ∂μpi) +
        (4 * tail_n) * (I_K n) ^ k := by
    rw [integral_add
        (f := fun Y : Fin k → Space d ↦
          (6 * η₀) * (∏ i : Fin k, ρ_M (xStar + c_N • Y i)) +
            |∏ i : Fin k, ρ_M (xStar + c_N • Y i) - (ρV xStar) ^ k|)
        (g := fun Y : Fin k → Space d ↦
          4 * tail_n * (∏ i : Fin k, ρ_M (xStar + c_N • Y i)))
        ((hprod_int.const_mul (6 * η₀)).add
          ((hprod_int.sub (integrableOn_const hΩk_comp.measure_lt_top.ne)).norm))
        (hprod_int.const_mul (4 * tail_n)),
      integral_add
        (f := fun Y : Fin k → Space d ↦
          (6 * η₀) * (∏ i : Fin k, ρ_M (xStar + c_N • Y i)))
        (g := fun Y : Fin k → Space d ↦
          |∏ i : Fin k, ρ_M (xStar + c_N • Y i) - (ρV xStar) ^ k|)
        (hprod_int.const_mul (6 * η₀))
        ((hprod_int.sub (integrableOn_const hΩk_comp.measure_lt_top.ne)).norm),
      integral_const_mul, integral_const_mul, hprod_eval]
  rw [hint_split] at hint_mono
  have hbnd1 : (6 * η₀) * (I_K n) ^ k ≤ ε / 3 := by
    calc (6 * η₀) * (I_K n) ^ k ≤ (6 * η₀) * M_K ^ k :=
          mul_le_mul_of_nonneg_left hIK_pow_le (by positivity)
      _ ≤ (6 * (ε / (18 * M_K ^ k))) * M_K ^ k :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)) hMK_pow_pos.le
      _ = ε / 3 := by field_simp [hMK_pow_pos.ne']; norm_num
  have hbnd4 : (4 * tail_n) * (I_K n) ^ k < ε / 3 := by
    calc (4 * tail_n) * (I_K n) ^ k ≤ (4 * tail_n) * M_K ^ k :=
          mul_le_mul_of_nonneg_left hIK_pow_le (by positivity)
      _ = 4 * M_K ^ k * tail_n := by ring
      _ < ε / 3 := hT3_err
  linarith

end MainResults

end Papers.arxiv_2405_02625
