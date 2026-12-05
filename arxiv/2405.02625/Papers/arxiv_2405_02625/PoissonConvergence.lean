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

public import Papers.arxiv_2405_02625.CorrelationConvergence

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
    `\label{eq:ratio}`): `convergence_to_poisson_process_of_summable`,
    `convergence_to_poisson_process_subseq`, `tendstoInMeasure_pointProcessLaplace`.
  - Corollary 2.5 (`\label{eq:marginal}`): `firstMarginalDensity_asymptotic`,
    `confinement_outside_compact`.
-/

@[expose] public section

noncomputable section

open Bornology Filter InformationTheory MeasureTheory Metric Real Set Topology
open scoped BoundedContinuousFunction ENNReal Finset NNReal RealInnerProductSpace

namespace Papers.arxiv_2405_02625

section MainResults

variable {d : ℕ}

private lemma lintegral_finset_sum_dirac {ι : Type*} (s : Finset ι) (g : ι → Space d)
    {f : Space d → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ y : Space d, f y ∂(∑ i ∈ s, Measure.dirac (g i))) = ∑ i ∈ s, f (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, lintegral_add_measure, lintegral_dirac' _ hf, ih,
      Finset.sum_insert ha]

private lemma integral_finset_sum_dirac {ι : Type*} (s : Finset ι) (g : ι → Space d)
    {f : Space d → ℝ} (hf : StronglyMeasurable f) :
    (∫ y : Space d, f y ∂(∑ i ∈ s, Measure.dirac (g i))) = ∑ i ∈ s, f (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfin : (∫⁻ y : Space d, ‖f y‖ₑ ∂(∑ i ∈ s, Measure.dirac (g i))) < ∞ := by
      rw [lintegral_finset_sum_dirac s g hf.eNorm]
      exact ENNReal.sum_lt_top.mpr fun _ _ ↦ eNorm_lt_top
    have hint_s : Integrable f (∑ i ∈ s, Measure.dirac (g i)) := ⟨hf.aestronglyMeasurable, hfin⟩
    rw [Finset.sum_insert ha, integral_add_measure (integrable_dirac eNorm_lt_top) hint_s,
      integral_dirac' _ _ hf, ih, Finset.sum_insert ha]

private lemma measurable_localPointProcess (d : ℕ) (xStar : Space d) {N : ℕ} :
    Measurable (localPointProcess d xStar : (Fin N → Space d) → Measure (Space d)) := by
  change Measurable fun X : Fin N → Space d ↦
    ∑ i : Fin N, Measure.dirac (((N : ℕ) : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (X i - xStar))
  refine Finset.measurable_sum Finset.univ fun i _ ↦ Measure.measurable_dirac.comp ?_
  have hc : Continuous (fun X : Fin N → Space d ↦
      ((N : ℕ) : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (X i - xStar)) := by fun_prop
  exact hc.measurable

private lemma pointProcessLaplace_map_eq {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) {N : Ω → Measure (Space d)} (hN : Measurable N)
    {f : Space d → ℝ≥0} (hf : Measurable f) :
    pointProcessLaplace (Measure.map N P) id f = pointProcessLaplace P N f := by
  rw [pointProcessLaplace_def, pointProcessLaplace_def]
  have hlint : Measurable (fun μ : Measure (Space d) ↦ ∫⁻ x : Space d, (f x : ℝ≥0∞) ∂μ) :=
    Measure.measurable_lintegral hf.coe_nnreal_ennreal
  have hm : StronglyMeasurable
      (fun μ : Measure (Space d) ↦ (ENNReal.expNeg (∫⁻ x : Space d, (f x : ℝ≥0∞) ∂μ) : ℝ)) :=
    (ENNReal.measurable_expNeg.comp hlint).coe_nnreal_real.stronglyMeasurable
  exact integral_map hN.aemeasurable hm.aestronglyMeasurable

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

private lemma integral_elemSymm_localPointProcess {N : ℕ} (hN : 1 ≤ N) (hd : 1 ≤ d)
    (xStar : Space d) {p : (Fin N → Space d) → ℝ}
    (hp_meas : Measurable p) (hp_nonneg : ∀ X, 0 ≤ p X)
    (hp_int : Integrable p (Measure.pi (fun _ ↦ volume)))
    (hp_prob : ∫ X : Fin N → Space d, p X ∂Measure.pi (fun _ ↦ volume) = 1)
    (hp_symm : ∀ (σ : Equiv.Perm (Fin N)) (X : Fin N → Space d), p (X ∘ σ) = p X)
    (f : Space d → ℝ≥0) (hf : Continuous f) (hsupp : HasCompactSupport f) (m : ℕ) :
    let P_N : Measure (Fin N → Space d) :=
      (Measure.pi (fun _ : Fin N ↦ (volume : Measure (Space d)))).withDensity
        fun X ↦ ENNReal.ofReal (p X)
    let v : (Fin N → Space d) → Fin N → ℝ := fun X i ↦
      1 - Real.exp (-(f ((N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (X i - xStar)) : ℝ))
    (∫ X : Fin N → Space d, elemSymm (v X) m ∂P_N) =
      if m = 0 then 1
      else (m.factorial : ℝ)⁻¹ *
        ∫ Y : Fin m → Space d,
          (∏ i : Fin m, (1 - Real.exp (-(f (Y i) : ℝ)))) *
            localPointProcessCorrelation d N xStar p m Y ∂Measure.pi (fun _ ↦ volume) := by
  dsimp only
  set P_N : Measure (Fin N → Space d) :=
    (Measure.pi (fun _ : Fin N ↦ (volume : Measure (Space d)))).withDensity
      fun X ↦ ENNReal.ofReal (p X)
  have _ : IsProbabilityMeasure P_N :=
    ⟨by
      rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
      have hlint := ofReal_integral_eq_lintegral_ofReal hp_int (ae_of_all _ hp_nonneg)
      rw [← hlint, hp_prob, ENNReal.ofReal_one]⟩
  set φ : Space d → Space d := fun x ↦ (N : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (x - xStar)
  have hφ_meas : Measurable φ := by unfold φ; fun_prop
  set v : (Fin N → Space d) → Fin N → ℝ := fun X i ↦ 1 - Real.exp (-(f (φ (X i)) : ℝ))
  have hv_meas (i : Fin N) : Measurable (fun X : Fin N → Space d ↦ v X i) := by
    have hf_real : Measurable (fun x : Space d ↦ (f x : ℝ)) := by fun_prop
    exact measurable_const.sub (Measurable.exp (Measurable.neg
      (hf_real.comp (hφ_meas.comp (measurable_pi_apply i)))))
  have hv_nn (X : Fin N → Space d) (i : Fin N) : 0 ≤ v X i := by
    dsimp only [v]
    rw [sub_nonneg, Real.exp_le_one_iff, Left.neg_nonpos_iff]
    exact NNReal.coe_nonneg _
  have hv_lt1 (X : Fin N → Space d) (i : Fin N) : v X i < 1 := by
    dsimp only [v]; linarith [Real.exp_pos (-(f (φ (X i)) : ℝ))]
  have helem_int (j : ℕ) : Integrable (fun X : Fin N → Space d ↦ elemSymm (v X) j) P_N := by
    simp_rw [elemSymm_def]
    refine integrable_finset_sum_fn _ P_N _ fun s _ ↦ ?_
    refine Integrable.of_bound ?_ 1 (ae_of_all _ fun X ↦ ?_)
    · exact (Finset.measurable_prod s fun i _ ↦ hv_meas i).aestronglyMeasurable
    · rw [Real.norm_eq_abs, Finset.abs_prod]
      refine Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ ?_
      rw [abs_of_nonneg (hv_nn X i)]; exact (hv_lt1 X i).le
  let c₁ (j : ℕ) : ℝ := ∫ X : Fin N → Space d, elemSymm (v X) j ∂P_N
  let c₂ (r : ℕ) : ℝ := ((r + 1).factorial : ℝ)⁻¹ *
    ∫ Y : Fin (r + 1) → Space d,
      (∏ i : Fin (r + 1), (1 - Real.exp (-(f (Y i) : ℝ)))) *
        localPointProcessCorrelation d N xStar p (r + 1) Y ∂Measure.pi (fun _ ↦ volume)
  let P₁ : Polynomial ℝ := ∑ j ∈ Finset.range (N + 1), Polynomial.C (c₁ j) * Polynomial.X ^ j
  let P₂ : Polynomial ℝ := Polynomial.C 1 +
    ∑ r ∈ Finset.range N, Polynomial.C (c₂ r) * Polynomial.X ^ (r + 1)
  have hcorr := localPointProcess_hasCorrelationFunctions hN hd xStar hp_meas hp_nonneg hp_int
    hp_prob hp_symm
  have heval_eq : ∀ s ∈ Set.Ioo (-1 : ℝ) 0, P₁.eval s = P₂.eval s := by
    intro s hs
    let t : ℝ := -s
    have ht_pos : 0 < t := by dsimp only [t]; linarith [hs.2]
    have ht_lt1 : t < 1 := by dsimp only [t]; linarith [hs.1]
    have hs_eq : s = -t := by dsimp only [t]; ring
    let f_t : Space d → ℝ≥0 := fun y ↦
      Real.toNNReal (-Real.log (1 - t * (1 - Real.exp (-(f y : ℝ)))))
    have hbase_pos (y : Space d) : 0 < 1 - t * (1 - Real.exp (-(f y : ℝ))) := by
      have h1 : 0 ≤ 1 - Real.exp (-(f y : ℝ)) := by
        rw [sub_nonneg, Real.exp_le_one_iff, Left.neg_nonpos_iff]; exact NNReal.coe_nonneg _
      have h2 : 1 - Real.exp (-(f y : ℝ)) < 1 := by linarith [Real.exp_pos (-(f y : ℝ))]
      nlinarith
    have hbase_le1 (y : Space d) : 1 - t * (1 - Real.exp (-(f y : ℝ))) ≤ 1 := by
      have h1 : 0 ≤ 1 - Real.exp (-(f y : ℝ)) := by
        rw [sub_nonneg, Real.exp_le_one_iff, Left.neg_nonpos_iff]; exact NNReal.coe_nonneg _
      nlinarith
    have hlog_nn (y : Space d) : 0 ≤ -Real.log (1 - t * (1 - Real.exp (-(f y : ℝ)))) :=
      neg_nonneg.mpr (Real.log_nonpos (hbase_pos y).le (hbase_le1 y))
    have hft_one_sub (y : Space d) :
        1 - Real.exp (-(f_t y : ℝ)) = t * (1 - Real.exp (-(f y : ℝ))) := by
      dsimp only [f_t]
      rw [Real.coe_toNNReal _ (hlog_nn y), neg_neg, Real.exp_log (hbase_pos y)]
      ring
    have hft_cont : Continuous f_t :=
      continuous_real_toNNReal.comp
        (Continuous.neg (Continuous.log (by fun_prop) fun y ↦ (hbase_pos y).ne'))
    have hft_supp : HasCompactSupport f_t := by
      refine hsupp.mono' fun y hy ↦ ?_
      by_contra hy_not
      have hfy : f y = 0 := image_eq_zero_of_notMem_tsupport hy_not
      simp [f_t, hfy] at hy
    -- Evaluate `pointProcessLaplace P_N (localPointProcess d xStar) f_t` in two ways
    have hfin_ft : ∀ᵐ X ∂P_N,
        (∫⁻ y : Space d, (f_t y : ℝ≥0∞) ∂(localPointProcess d xStar X)) ≠ ∞ := by
      refine ae_of_all _ fun X ↦ ne_of_lt ?_
      change (∫⁻ y : Space d, (f_t y : ℝ≥0∞) ∂(∑ i : Fin N, Measure.dirac (φ (X i)))) < ∞
      rw [lintegral_finset_sum_dirac _ _ hft_cont.measurable.coe_nnreal_ennreal]
      exact ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.coe_lt_top
    have hlap_lhs : pointProcessLaplace P_N (localPointProcess d xStar) f_t = P₁.eval s := by
      rw [pointProcessLaplace_eq_integral_exp P_N hft_cont.measurable hfin_ft]
      have hprod_eq : ∀ X : Fin N → Space d,
          Real.exp (-∫ y, (f_t y : ℝ) ∂localPointProcess d xStar X) =
          ∑ j ∈ Finset.range (N + 1), s ^ j * elemSymm (v X) j := by
        intro X
        have hint_sum : (∫ y, (f_t y : ℝ) ∂localPointProcess d xStar X) =
            ∑ i : Fin N, (f_t (φ (X i)) : ℝ) := by
          change (∫ y, (f_t y : ℝ) ∂(∑ i : Fin N, Measure.dirac (φ (X i)))) = _
          exact integral_finset_sum_dirac _ _ (by fun_prop)
        rw [hint_sum]
        have hexp_prod : Real.exp (-∑ i : Fin N, (f_t (φ (X i)) : ℝ)) =
            ∏ i : Fin N, (1 - t * v X i) := by
          rw [← Finset.sum_neg_distrib, Real.exp_sum]
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          linarith [hft_one_sub (φ (X i))]
        rw [hexp_prod]
        have hrem0 : elemSymm (fun i ↦ t * v X i) (N + 1) = 0 := by
          rw [elemSymm_def]
          have hemp : ((Finset.univ : Finset (Fin N)).powersetCard (N + 1)) = ∅ := by
            ext u; simp only [Finset.mem_powersetCard, Finset.notMem_empty, iff_false, not_and]
            intro _ hc; have := Finset.card_le_univ u; simp at this; omega
          rw [hemp, Finset.sum_empty]
        have habs := abs_prod_one_sub_sub_altPartialSum_le (fun i ↦ t * v X i)
          (fun i ↦ mul_nonneg ht_pos.le (hv_nn X i))
          (fun i ↦ by nlinarith [hv_lt1 X i]) N
        rw [hrem0, abs_nonpos_iff, sub_eq_zero] at habs
        rw [habs, altPartialSum_def]
        simp_rw [elemSymm_def]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hs_eq, neg_pow]
        have hprod_t : ∀ u ∈ (Finset.univ : Finset (Fin N)).powersetCard j,
            (∏ i ∈ u, t * v X i) = t ^ j * ∏ i ∈ u, v X i := by
          intro u hu
          rw [Finset.prod_mul_distrib, Finset.prod_const, (Finset.mem_powersetCard.mp hu).2]
        rw [Finset.sum_congr rfl hprod_t, ← Finset.mul_sum]
        ring_nf
      simp_rw [hprod_eq]
      rw [integral_finset_sum_fn _ P_N _ fun j _ ↦ (helem_int j).const_mul (s ^ j)]
      dsimp only [P₁, c₁]
      rw [← Polynomial.coe_evalRingHom, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X, integral_const_mul, mul_comm]
    have hlap_rhs : pointProcessLaplace P_N (localPointProcess d xStar) f_t = P₂.eval s := by
      rw [(hcorr.laplace_eq f_t hft_cont hft_supp).2]
      have hvanish : ∀ r : ℕ, N < r + 1 →
          ((r + 1).factorial : ℝ)⁻¹ *
            ∫ Y : Fin (r + 1) → Space d,
              (∏ i : Fin (r + 1), (Real.exp (-(f_t (Y i) : ℝ)) - 1)) *
                localPointProcessCorrelation d N xStar p (r + 1) Y
              ∂Measure.pi (fun _ ↦ volume) = 0 := by
        intro r hr
        have hnot : ¬(r + 1 ≤ N) := not_le.mpr hr
        simp [localPointProcessCorrelation_def, hnot]
      rw [tsum_eq_sum (s := Finset.range N) fun r hr ↦ hvanish r (by
        rw [Finset.mem_range, not_lt] at hr; omega)]
      dsimp only [P₂, c₂]
      rw [Polynomial.eval_add, Polynomial.eval_C, ← Polynomial.coe_evalRingHom, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X]
      have hprod_s : ∀ Y : Fin (r + 1) → Space d,
          (∏ i : Fin (r + 1), (Real.exp (-(f_t (Y i) : ℝ)) - 1)) =
          s ^ (r + 1) * ∏ i : Fin (r + 1), (1 - Real.exp (-(f (Y i) : ℝ))) := by
        intro Y
        have heq_i : ∀ i : Fin (r + 1),
            Real.exp (-(f_t (Y i) : ℝ)) - 1 = s * (1 - Real.exp (-(f (Y i) : ℝ))) := fun i ↦ by
          rw [hs_eq]; linarith [hft_one_sub (Y i)]
        simp_rw [heq_i, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin]
      simp_rw [hprod_s, mul_assoc, integral_const_mul]
      ring
    rw [← hlap_lhs, ← hlap_rhs]
  have hpoly_eq : P₁ = P₂ :=
    Polynomial.eq_of_infinite_eval_eq P₁ P₂ ((Set.Ioo_infinite (by norm_num)).mono heval_eq)
  have hcoeff_sum : ∀ (S : Finset ℕ) (g : ℕ → Polynomial ℝ) (k : ℕ),
      (∑ i ∈ S, g i).coeff k = ∑ i ∈ S, (g i).coeff k := by
    intro S g k
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih => simp [Finset.sum_insert ha]
  have hcoeff := congr_arg (fun P : Polynomial ℝ ↦ P.coeff m) hpoly_eq
  dsimp only [P₁, P₂] at hcoeff
  rw [Polynomial.coeff_add, hcoeff_sum, hcoeff_sum] at hcoeff
  simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at hcoeff
  split_ifs with hm0
  · subst hm0
    simp [elemSymm_def]
  · by_cases hmN : m ≤ N
    · have hlhs : (∑ j ∈ Finset.range (N + 1), c₁ j * if m = j then 1 else 0) = c₁ m := by
        rw [Finset.sum_eq_single m]
        · simp
        · intro j _ hjm; simp [Ne.symm hjm]
        · intro hm_not; exact absurd (Finset.mem_range.mpr (by omega)) hm_not
      have hrhs : (Polynomial.C (1 : ℝ)).coeff m +
          ∑ r ∈ Finset.range N, c₂ r * (if m = r + 1 then 1 else 0) = c₂ (m - 1) := by
        rw [Polynomial.coeff_C, ite_eq_right_iff.mpr (fun h ↦ absurd h hm0), zero_add,
          Finset.sum_eq_single (m - 1)]
        · have hsub : m - 1 + 1 = m := by omega
          simp only [hsub, ↓reduceIte, mul_one]
        · intro r _ hr
          have : m ≠ r + 1 := by omega
          simp [this]
        · intro hm_not; exact absurd (Finset.mem_range.mpr (by omega)) hm_not
      rw [hlhs, hrhs] at hcoeff
      have hm_sub : m - 1 + 1 = m := by omega
      dsimp only [c₁, c₂] at hcoeff
      rw [hm_sub] at hcoeff
      exact hcoeff
    · have hemp : ((Finset.univ : Finset (Fin N)).powersetCard m) = ∅ := by
        ext u; simp only [Finset.mem_powersetCard, Finset.notMem_empty, iff_false, not_and]
        intro _ hc; have := Finset.card_le_univ u; simp at this; omega
      simp [elemSymm_def, hemp, localPointProcessCorrelation_def, hmN]

/-- **Theorem 1 / Theorem 2.5 (`\label{teo:poisson}`, along `L^1`-summable subsequences)**:
for `1 ≤ d`, `g` weakly interacting, `V` admissible with `ent[μ_V] < ∞`, `N⁻¹ ≪ β_N ≪ N⁻¹/²`, and
any strictly increasing sequence `φ : ℕ → ℕ` along which `‖μ_{(φ n - k) β_{φ n}} - μ_V‖_{L^1}` is
summable for each `k ≥ 1`, for Lebesgue almost every `x* ∈ ℝ^d` the local point process
`Ξ_{φ n}` converges weakly (in Laplace functionals) to a Poisson point process with constant
intensity `μ_V(x*)`. -/
theorem convergence_to_poisson_process_of_summable [NeZero d]
    {g V : Space d → ℝ} {α₀ : ℝ}
    (hg : IsWeaklyInteracting g) (hV : IsAdmissiblePotential V α₀)
    (hent : boltzmannEntropy (equilibriumMeasure hg hV : Measure (Space d)) < ⊤)
    {β : ℕ → ℝ} (hβ_pos : ∀ N, 0 < β N)
    (hNβ_top : Tendsto (fun N : ℕ ↦ (N : ℝ) * β N) atTop atTop)
    (hNβ_half : Tendsto (fun N : ℕ ↦ Real.sqrt (N : ℝ) * β N) atTop (𝓝 0))
    {φ : ℕ → ℕ} (hφ_mono : StrictMono φ)
    (hφ_k : ∀ (k : ℕ), 1 ≤ k → ∀ n, k ≤ n + 1 → k < φ n)
    (hφ_θ : ∀ (k : ℕ), 1 ≤ k → ∀ n, k ≤ n + 1 → α₀ < ((φ n - k : ℕ) : ℝ) * β (φ n))
    (hsumm : ∀ (k : ℕ) (hk : 1 ≤ k), Summable (fun r : ℕ ↦ ∫ s : Space d,
      |thermalDensity hg (isAdmissiblePotential_tiltedPotential hV (hφ_k k hk (r + k) (by omega)))
          (hφ_θ k hk (r + k) (by omega)) s -
        equilibriumDensity hg hV s| ∂volume)) :
    ∀ᵐ xStar ∂volume,
      TendstoPointProcessWeakly
        (fun n : ℕ ↦ Measure.map (localPointProcess d xStar) (gibbsMeasure g V (φ n) (β (φ n))))
        (fun _ : ℕ ↦ id)
        (Measure.poissonLaw (constIntensityMeasure d (equilibriumDensity hg hV xStar).toNNReal))
        id := by
  have hd : 1 ≤ d := Nat.pos_of_ne_zero (NeZero.ne d)
  let B_ball (m : ℕ) : Set (Space d) := Metric.closedBall (0 : Space d) ((m : ℝ) + 1)
  have hB_comp (m : ℕ) : IsCompact (B_ball m) := isCompact_closedBall _ _
  have hae_all : ∀ᵐ xStar ∂volume, ∀ (k : ℕ) (hk : 1 ≤ k) (m : ℕ),
      Tendsto
        (fun n : ℕ ↦
          ∫ Y : Fin k → Space d in Set.pi Set.univ (fun _ : Fin k ↦ B_ball m),
            |localPointProcessCorrelation d (φ n) xStar
                (fun W ↦ Real.exp (-(β (φ n)) * hamiltonian g V W) /
                  partitionFunction g V (φ n) (β (φ n)))
                k Y -
              (equilibriumDensity hg hV xStar) ^ k|
            ∂Measure.pi (fun _ ↦ volume))
        atTop (𝓝 0) := by
    rw [ae_all_iff]
    intro k
    rw [ae_all_iff]
    intro hk
    rw [ae_all_iff]
    intro m
    have hshift := localPointProcessCorrelation_tendsto_L1_ae_of_summable hg hV hent hβ_pos hNβ_top
      hNβ_half hk (hφ_mono.comp (strictMono_id.add_const k)) (fun r ↦ hφ_k k hk (r + k) (by omega))
      (fun r ↦ hφ_θ k hk (r + k) (by omega)) (hsumm k hk) (B_ball m) (hB_comp m)
    filter_upwards [hshift] with xStar hx
    exact (tendsto_add_atTop_iff_nat k).mp hx
  filter_upwards [hae_all] with xStar hxStar
  intro f hf hsupp
  simp_rw [pointProcessLaplace_map_eq _ (measurable_localPointProcess d xStar) hf.measurable]
  let K : Set (Space d) := tsupport f
  have hK : IsCompact K := hsupp
  have hK_meas : MeasurableSet K := hK.isClosed.measurableSet
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_ball (0 : Space d)
  obtain ⟨m₀, hm₀⟩ := exists_nat_ge R₀
  have hK_sub_B : K ⊆ B_ball m₀ := fun y hy ↦ by
    have h1 : dist y 0 < R₀ := hR₀ hy
    rw [Metric.mem_closedBall]
    linarith
  have hL1_K : ∀ (k : ℕ), 1 ≤ k →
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
    intro k hk
    have hsub_pi : Set.pi Set.univ (fun _ : Fin k ↦ K) ⊆
        Set.pi Set.univ (fun _ : Fin k ↦ B_ball m₀) :=
      Set.pi_mono fun _ _ ↦ hK_sub_B
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hxStar k hk m₀)
      (Eventually.of_forall fun _ ↦
        setIntegral_nonneg (MeasurableSet.univ_pi fun _ ↦ hK_meas) fun _ _ ↦ abs_nonneg _)
      (eventually_atTop.mpr ⟨k, fun n hn ↦ ?_⟩)
    have hdens_meas : Measurable (fun W : Fin (φ n) → Space d ↦
        Real.exp (-(β (φ n)) * hamiltonian g V W) / partitionFunction g V (φ n) (β (φ n))) :=
      ((measurable_const.mul (measurable_hamiltonian hg hV (φ n))).exp).div_const _
    have hθ_full : α₀ ≤ ((φ n : ℕ) : ℝ) * β (φ n) := by
      have h1 : (((φ n - k : ℕ) : ℝ) * β (φ n)) ≤ ((φ n : ℕ) : ℝ) * β (φ n) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) (hβ_pos (φ n)).le
      exact (hφ_θ k hk n (by omega)).le.trans h1
    have hdens_nn : ∀ W : Fin (φ n) → Space d,
        0 ≤ Real.exp (-(β (φ n)) * hamiltonian g V W) / partitionFunction g V (φ n) (β (φ n)) :=
      fun W ↦ div_nonneg (Real.exp_pos _).le (partitionFunction_pos hg hV (hβ_pos (φ n)) hθ_full).le
    have hdens_int : Integrable (fun W : Fin (φ n) → Space d ↦
        Real.exp (-(β (φ n)) * hamiltonian g V W) / partitionFunction g V (φ n) (β (φ n)))
        (Measure.pi (fun _ ↦ volume)) := by
      have h_int : Integrable (fun W : Fin (φ n) → Space d ↦
          Real.exp (-(β (φ n)) * hamiltonian g V W)) (Measure.pi (fun _ ↦ volume)) := by
        by_contra hnot
        have hpos := partitionFunction_pos hg hV (hβ_pos (φ n)) hθ_full
        rw [partitionFunction_def, integral_undef hnot] at hpos
        exact lt_irrefl 0 hpos
      exact h_int.div_const _
    have hdens_prob : ∫ W : Fin (φ n) → Space d,
        Real.exp (-(β (φ n)) * hamiltonian g V W) / partitionFunction g V (φ n) (β (φ n))
        ∂Measure.pi (fun _ ↦ volume) = 1 := by
      rw [integral_div, ← partitionFunction_def,
        div_self (partitionFunction_pos hg hV (hβ_pos (φ n)) hθ_full).ne']
    have hdens_symm : ∀ (σ : Equiv.Perm (Fin (φ n))) (W : Fin (φ n) → Space d),
        Real.exp (-(β (φ n)) * hamiltonian g V (W ∘ σ)) / partitionFunction g V (φ n) (β (φ n)) =
        Real.exp (-(β (φ n)) * hamiltonian g V W) / partitionFunction g V (φ n) (β (φ n)) := by
      intro σ W; rw [hamiltonian_comp_perm]
    have hloc := (localPointProcess_hasCorrelationFunctions
      (by have := hφ_k k hk n (by omega); omega) hd
      xStar hdens_meas hdens_nn hdens_int hdens_prob hdens_symm).locallyIntegrable k
    have hint_B := ((hloc.integrableOn_isCompact (isCompact_univ_pi fun _ ↦ hB_comp m₀)).sub
      (integrableOn_const (C := (equilibriumDensity hg hV xStar) ^ k)
        (isCompact_univ_pi fun _ ↦ hB_comp m₀).measure_lt_top.ne)).norm
    exact setIntegral_mono_set hint_B (ae_of_all _ fun _ ↦ abs_nonneg _) hsub_pi.eventuallySubset
  -- Use alternating inclusion-exclusion (`abs_prod_one_sub_sub_altPartialSum_le`)
  let ρV_x : ℝ := equilibriumDensity hg hV xStar
  have hρV_nn : 0 ≤ ρV_x := equilibriumDensity_nonneg hg hV xStar
  let u_f : Space d → ℝ := fun y ↦ 1 - Real.exp (-(f y : ℝ))
  have huf_cont : Continuous u_f :=
    continuous_const.sub (Real.continuous_exp.comp (Continuous.neg (NNReal.continuous_coe.comp hf)))
  have huf_nn (y : Space d) : 0 ≤ u_f y := by
    dsimp only [u_f]; rw [sub_nonneg, Real.exp_le_one_iff, Left.neg_nonpos_iff]
    exact NNReal.coe_nonneg _
  have huf_le1 (y : Space d) : u_f y ≤ 1 := by
    dsimp only [u_f]; linarith [Real.exp_pos (-(f y : ℝ))]
  have huf_vanish {y : Space d} (hy : y ∉ K) : u_f y = 0 := by
    have : f y = 0 := image_eq_zero_of_notMem_tsupport hy
    simp [u_f, this]
  have huf_int : Integrable u_f volume := by
    refine (IntegrableOn.integrable_indicator (huf_cont.continuousOn.integrableOn_compact hK)
      hK_meas).congr (ae_of_all _ fun y ↦ ?_)
    by_cases hy : y ∈ K
    · simp [hy]
    · simp [hy, huf_vanish hy]
  let Λ : ℝ := ρV_x * ∫ y : Space d, u_f y ∂volume
  have hΛ_nn : 0 ≤ Λ := mul_nonneg hρV_nn (integral_nonneg huf_nn)
  have hpois_eq :
      pointProcessLaplace
        (Measure.poissonLaw
          (constIntensityMeasure d (equilibriumDensity hg hV xStar).toNNReal)) id f =
      Real.exp (-Λ) := by
    rw [poissonLaw_laplaceFunctional_real (equilibriumDensity hg hV xStar).toNNReal hf hsupp]
    dsimp only [Λ, ρV_x, u_f]
    congr 1
    rw [← integral_const_mul, ← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    simp only [Real.coe_toNNReal _ (equilibriumDensity_nonneg hg hV xStar)]
    ring
  rw [hpois_eq, Metric.tendsto_atTop]
  intro ε hε
  -- Choose truncation order `M` so `(Λ ^ (M + 1)) / (M + 1)! < ε / 6` and
  -- `|∑_{m=0}^M (-Λ)^m / m! - exp(-Λ)| < ε / 6`
  have hseries : Tendsto (fun M : ℕ ↦ ∑ m ∈ Finset.range (M + 1), (-Λ) ^ m / (m.factorial : ℝ))
      atTop (𝓝 (Real.exp (-Λ))) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    exact (Real.summable_pow_div_factorial (-Λ)).hasSum.tendsto_sum_nat.comp
      (tendsto_add_atTop_nat 1)
  have hterm_zero : Tendsto (fun M : ℕ ↦ Λ ^ (M + 1) / ((M + 1).factorial : ℝ)) atTop (𝓝 0) := by
    have ht := (Real.summable_pow_div_factorial Λ).tendsto_atTop_zero
    exact ht.comp (tendsto_add_atTop_nat 1)
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    ((hseries.eventually (Metric.ball_mem_nhds _ (by positivity : (0 : ℝ) < ε / 6))).and
      (hterm_zero.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 6))))
  obtain ⟨hM_series, hM_term⟩ := hM M le_rfl
  have hM_s :
      |∑ m ∈ Finset.range (M + 1), (-Λ) ^ m / (m.factorial : ℝ) - Real.exp (-Λ)| < ε / 6 := by
    simpa [Real.dist_eq] using hM_series
  have hM_t : Λ ^ (M + 1) / ((M + 1).factorial : ℝ) < ε / 6 := hM_term
  -- For fixed `M`, each `m ∈ {1, …, M + 1}` has `𝔼_{φ n}[elemSymm (v X) m] → Λ^m / m!`
  have hm_tend (m : ℕ) (hm : 1 ≤ m) :
      Tendsto
        (fun n : ℕ ↦
          ∫ X : Fin (φ n) → Space d,
            elemSymm (fun i ↦ u_f ((φ n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (X i - xStar))) m
            ∂gibbsMeasure g V (φ n) (β (φ n)))
        atTop (𝓝 (Λ ^ m / (m.factorial : ℝ))) := by
    have hrewrite (n : ℕ) :
        (∫ X : Fin (φ n) → Space d,
          elemSymm (fun i ↦ u_f ((φ n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (X i - xStar))) m
          ∂gibbsMeasure g V (φ n) (β (φ n))) =
        (m.factorial : ℝ)⁻¹ *
          ∫ Y : Fin m → Space d in Set.pi Set.univ (fun _ : Fin m ↦ K),
            (∏ i : Fin m, u_f (Y i)) *
              localPointProcessCorrelation d (φ n) xStar
                (fun W ↦ Real.exp (-(β (φ n)) * hamiltonian g V W) /
                  partitionFunction g V (φ n) (β (φ n))) m Y
            ∂Measure.pi (fun _ ↦ volume) := by
      have hθ_full : α₀ ≤ ((φ n : ℕ) : ℝ) * β (φ n) := by
        have h1 : (((φ n - 1 : ℕ) : ℝ) * β (φ n)) ≤ ((φ n : ℕ) : ℝ) * β (φ n) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) (hβ_pos (φ n)).le
        exact (hφ_θ 1 le_rfl n (by omega)).le.trans h1
      have hdens_meas : Measurable (fun W : Fin (φ n) → Space d ↦
          Real.exp (-(β (φ n)) * hamiltonian g V W) / partitionFunction g V (φ n) (β (φ n))) :=
        ((measurable_const.mul (measurable_hamiltonian hg hV (φ n))).exp).div_const _
      have hdens_nn : ∀ W : Fin (φ n) → Space d,
          0 ≤ Real.exp (-(β (φ n)) * hamiltonian g V W) / partitionFunction g V (φ n) (β (φ n)) :=
        fun W ↦
          div_nonneg (Real.exp_pos _).le (partitionFunction_pos hg hV (hβ_pos (φ n)) hθ_full).le
      have hdens_int : Integrable (fun W : Fin (φ n) → Space d ↦
          Real.exp (-(β (φ n)) * hamiltonian g V W) / partitionFunction g V (φ n) (β (φ n)))
          (Measure.pi (fun _ ↦ volume)) := by
        have h_int : Integrable (fun W : Fin (φ n) → Space d ↦
            Real.exp (-(β (φ n)) * hamiltonian g V W)) (Measure.pi (fun _ ↦ volume)) := by
          by_contra hnot
          have hpos := partitionFunction_pos hg hV (hβ_pos (φ n)) hθ_full
          rw [partitionFunction_def, integral_undef hnot] at hpos
          exact lt_irrefl 0 hpos
        exact h_int.div_const _
      have hdens_prob : ∫ W : Fin (φ n) → Space d,
          Real.exp (-(β (φ n)) * hamiltonian g V W) / partitionFunction g V (φ n) (β (φ n))
          ∂Measure.pi (fun _ ↦ volume) = 1 := by
        rw [integral_div, ← partitionFunction_def,
          div_self (partitionFunction_pos hg hV (hβ_pos (φ n)) hθ_full).ne']
      have hdens_symm : ∀ (σ : Equiv.Perm (Fin (φ n))) (W : Fin (φ n) → Space d),
          Real.exp (-(β (φ n)) * hamiltonian g V (W ∘ σ)) / partitionFunction g V (φ n) (β (φ n)) =
          Real.exp (-(β (φ n)) * hamiltonian g V W) / partitionFunction g V (φ n) (β (φ n)) := by
        intro σ W; rw [hamiltonian_comp_perm]
      have h1 := integral_elemSymm_localPointProcess
        (by have := hφ_k 1 le_rfl n (by omega); omega) hd xStar
        hdens_meas hdens_nn hdens_int hdens_prob hdens_symm f hf hsupp m
      dsimp only at h1
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)] at h1
      have hG_eq : gibbsMeasure g V (φ n) (β (φ n)) =
          (Measure.pi (fun _ : Fin (φ n) ↦ (volume : Measure (Space d)))).withDensity
            fun W ↦ ENNReal.ofReal (Real.exp (-(β (φ n)) * hamiltonian g V W) /
              partitionFunction g V (φ n) (β (φ n))) := by
        rw [gibbsMeasure_def]
      rw [hG_eq, h1]
      congr 1
      rw [← integral_indicator (MeasurableSet.univ_pi fun _ ↦ hK_meas)]
      congr 1 with Y
      by_cases hY : Y ∈ Set.pi Set.univ (fun _ : Fin m ↦ K)
      · simp [hY, u_f]
      · have hnot_pi : Y ∉ Set.pi Set.univ (fun _ : Fin m ↦ K) := hY
        simp only [Set.mem_pi, Set.mem_univ, forall_true_left, not_forall] at hY
        obtain ⟨i, hi⟩ := hY
        have h0 : u_f (Y i) = 0 := huf_vanish hi
        have hp0 : (∏ j : Fin m, u_f (Y j)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) h0
        simp only [u_f] at hp0
        rw [Set.indicator_of_notMem hnot_pi]
        simp [hp0]
    simp_rw [hrewrite]
    have hlim_eq : Λ ^ m / (m.factorial : ℝ) =
        (m.factorial : ℝ)⁻¹ *
          ∫ Y : Fin m → Space d in Set.pi Set.univ (fun _ : Fin m ↦ K),
            (∏ i : Fin m, u_f (Y i)) * ρV_x ^ m ∂Measure.pi (fun _ ↦ volume) := by
      have hprod_int_K :
          (∫ Y : Fin m → Space d in Set.pi Set.univ (fun _ : Fin m ↦ K),
            ∏ i : Fin m, u_f (Y i) ∂Measure.pi (fun _ ↦ volume)) =
          (∫ y : Space d in K, u_f y ∂volume) ^ m :=
        setIntegral_pi_univ_pi_prod K hK_meas u_f huf_int.integrableOn
      have hK_eq_univ : (∫ y : Space d in K, u_f y ∂volume) = ∫ y : Space d, u_f y ∂volume := by
        rw [← integral_indicator hK_meas]
        congr 1 with y
        by_cases hy : y ∈ K
        · simp [hy]
        · simp [hy, huf_vanish hy]
      rw [integral_mul_const, hprod_int_K, hK_eq_univ]
      dsimp only [Λ]
      rw [mul_pow, mul_comm (ρV_x ^ m), div_eq_inv_mul]
    rw [hlim_eq]
    refine tendsto_const_nhds.mul ?_
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hdiff_le (n : ℕ) :
        ‖(∫ Y : Fin m → Space d in Set.pi Set.univ (fun _ : Fin m ↦ K),
            (∏ i : Fin m, u_f (Y i)) *
              localPointProcessCorrelation d (φ n) xStar
                (fun W ↦ Real.exp (-(β (φ n)) * hamiltonian g V W) /
                  partitionFunction g V (φ n) (β (φ n))) m Y
            ∂Measure.pi (fun _ ↦ volume)) -
          ∫ Y : Fin m → Space d in Set.pi Set.univ (fun _ : Fin m ↦ K),
            (∏ i : Fin m, u_f (Y i)) * ρV_x ^ m ∂Measure.pi (fun _ ↦ volume)‖ ≤
        ∫ Y : Fin m → Space d in Set.pi Set.univ (fun _ : Fin m ↦ K),
          |localPointProcessCorrelation d (φ n) xStar
              (fun W ↦ Real.exp (-(β (φ n)) * hamiltonian g V W) /
                partitionFunction g V (φ n) (β (φ n))) m Y - ρV_x ^ m|
          ∂Measure.pi (fun _ ↦ volume) := by
      have hΩm : IsCompact (Set.pi Set.univ (fun _ : Fin m ↦ K)) := isCompact_univ_pi fun _ ↦ hK
      have hprod_cont : Continuous (fun Y : Fin m → Space d ↦ ∏ i : Fin m, u_f (Y i)) := by
        fun_prop
      have hprod_le1 : ∀ Y : Fin m → Space d, |∏ i : Fin m, u_f (Y i)| ≤ 1 := fun Y ↦ by
        rw [Finset.abs_prod]
        exact Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ by
          rw [abs_of_nonneg (huf_nn _)]; exact huf_le1 _
      have hint2 : IntegrableOn
          (fun Y : Fin m → Space d ↦ (∏ i : Fin m, u_f (Y i)) * ρV_x ^ m)
          (Set.pi Set.univ (fun _ : Fin m ↦ K)) (Measure.pi (fun _ ↦ volume)) :=
        ((hprod_cont.continuousOn.integrableOn_compact hΩm).mul_const _)
      have hint1 : IntegrableOn
          (fun Y : Fin m → Space d ↦ (∏ i : Fin m, u_f (Y i)) *
            localPointProcessCorrelation d (φ n) xStar
              (fun W ↦ Real.exp (-(β (φ n)) * hamiltonian g V W) /
                partitionFunction g V (φ n) (β (φ n))) m Y)
          (Set.pi Set.univ (fun _ : Fin m ↦ K)) (Measure.pi (fun _ ↦ volume)) := by
        have hθ_full : α₀ ≤ ((φ n : ℕ) : ℝ) * β (φ n) := by
          have h1 : (((φ n - 1 : ℕ) : ℝ) * β (φ n)) ≤ ((φ n : ℕ) : ℝ) * β (φ n) :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) (hβ_pos (φ n)).le
          exact (hφ_θ 1 le_rfl n (by omega)).le.trans h1
        have hdens_meas : Measurable (fun W : Fin (φ n) → Space d ↦
            Real.exp (-(β (φ n)) * hamiltonian g V W) / partitionFunction g V (φ n) (β (φ n))) :=
          ((measurable_const.mul (measurable_hamiltonian hg hV (φ n))).exp).div_const _
        have hdens_nn : ∀ W : Fin (φ n) → Space d,
            0 ≤ Real.exp (-(β (φ n)) * hamiltonian g V W) / partitionFunction g V (φ n) (β (φ n)) :=
          fun W ↦ div_nonneg (Real.exp_pos _).le
            (partitionFunction_pos hg hV (hβ_pos (φ n)) hθ_full).le
        have hdens_int : Integrable (fun W : Fin (φ n) → Space d ↦
            Real.exp (-(β (φ n)) * hamiltonian g V W) / partitionFunction g V (φ n) (β (φ n)))
            (Measure.pi (fun _ ↦ volume)) := by
          have h_int : Integrable (fun W : Fin (φ n) → Space d ↦
              Real.exp (-(β (φ n)) * hamiltonian g V W)) (Measure.pi (fun _ ↦ volume)) := by
            by_contra hnot
            have hpos := partitionFunction_pos hg hV (hβ_pos (φ n)) hθ_full
            rw [partitionFunction_def, integral_undef hnot] at hpos
            exact lt_irrefl 0 hpos
          exact h_int.div_const _
        have hdens_prob : ∫ W : Fin (φ n) → Space d,
            Real.exp (-(β (φ n)) * hamiltonian g V W) / partitionFunction g V (φ n) (β (φ n))
            ∂Measure.pi (fun _ ↦ volume) = 1 := by
          rw [integral_div, ← partitionFunction_def,
            div_self (partitionFunction_pos hg hV (hβ_pos (φ n)) hθ_full).ne']
        have hdens_symm : ∀ (σ : Equiv.Perm (Fin (φ n))) (W : Fin (φ n) → Space d),
            Real.exp (-(β (φ n)) * hamiltonian g V (W ∘ σ)) /
              partitionFunction g V (φ n) (β (φ n)) =
            Real.exp (-(β (φ n)) * hamiltonian g V W) / partitionFunction g V (φ n) (β (φ n)) := by
          intro σ W; rw [hamiltonian_comp_perm]
        have hloc := (localPointProcess_hasCorrelationFunctions
          (by have := hφ_k 1 le_rfl n (by omega); omega) hd
          xStar hdens_meas hdens_nn hdens_int hdens_prob hdens_symm).locallyIntegrable m
        exact (hloc.integrableOn_isCompact hΩm).bdd_mul hprod_cont.aestronglyMeasurable
          (ae_of_all _ fun Y ↦ by rw [Real.norm_eq_abs]; exact hprod_le1 Y)
      have hθ_full : α₀ ≤ ((φ n : ℕ) : ℝ) * β (φ n) := by
        have h1 : (((φ n - 1 : ℕ) : ℝ) * β (φ n)) ≤ ((φ n : ℕ) : ℝ) * β (φ n) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) (hβ_pos (φ n)).le
        exact (hφ_θ 1 le_rfl n (by omega)).le.trans h1
      have hdens_meas : Measurable (fun W : Fin (φ n) → Space d ↦
          Real.exp (-(β (φ n)) * hamiltonian g V W) / partitionFunction g V (φ n) (β (φ n))) :=
        ((measurable_const.mul (measurable_hamiltonian hg hV (φ n))).exp).div_const _
      have hdens_nn : ∀ W : Fin (φ n) → Space d,
          0 ≤ Real.exp (-(β (φ n)) * hamiltonian g V W) / partitionFunction g V (φ n) (β (φ n)) :=
        fun W ↦ div_nonneg (Real.exp_pos _).le
          (partitionFunction_pos hg hV (hβ_pos (φ n)) hθ_full).le
      have hdens_int : Integrable (fun W : Fin (φ n) → Space d ↦
          Real.exp (-(β (φ n)) * hamiltonian g V W) / partitionFunction g V (φ n) (β (φ n)))
          (Measure.pi (fun _ ↦ volume)) := by
        have h_int : Integrable (fun W : Fin (φ n) → Space d ↦
            Real.exp (-(β (φ n)) * hamiltonian g V W)) (Measure.pi (fun _ ↦ volume)) := by
          by_contra hnot
          have hpos := partitionFunction_pos hg hV (hβ_pos (φ n)) hθ_full
          rw [partitionFunction_def, integral_undef hnot] at hpos
          exact lt_irrefl 0 hpos
        exact h_int.div_const _
      have hdens_prob : ∫ W : Fin (φ n) → Space d,
          Real.exp (-(β (φ n)) * hamiltonian g V W) / partitionFunction g V (φ n) (β (φ n))
          ∂Measure.pi (fun _ ↦ volume) = 1 := by
        rw [integral_div, ← partitionFunction_def,
          div_self (partitionFunction_pos hg hV (hβ_pos (φ n)) hθ_full).ne']
      have hdens_symm : ∀ (σ : Equiv.Perm (Fin (φ n))) (W : Fin (φ n) → Space d),
          Real.exp (-(β (φ n)) * hamiltonian g V (W ∘ σ)) / partitionFunction g V (φ n) (β (φ n)) =
          Real.exp (-(β (φ n)) * hamiltonian g V W) / partitionFunction g V (φ n) (β (φ n)) := by
        intro σ W; rw [hamiltonian_comp_perm]
      have hloc := (localPointProcess_hasCorrelationFunctions
        (by have := hφ_k 1 le_rfl n (by omega); omega) hd
        xStar hdens_meas hdens_nn hdens_int hdens_prob hdens_symm).locallyIntegrable m
      have hint_abs := ((hloc.integrableOn_isCompact hΩm).sub
        (integrableOn_const (C := ρV_x ^ m) hΩm.measure_lt_top.ne)).norm
      rw [← integral_sub hint1 hint2]
      refine (norm_integral_le_integral_norm _).trans (setIntegral_mono_on (hint1.sub hint2).norm
        hint_abs (MeasurableSet.univ_pi fun _ ↦ hK_meas) fun Y _ ↦ ?_)
      rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (hprod_le1 Y)
    refine squeeze_zero (fun _ ↦ norm_nonneg _) hdiff_le (hL1_K m hm)
  -- Assemble `|pointProcessLaplace_n f - exp(-Λ)| < ε` for sufficiently large `n`
  have hsum_finite :
      Tendsto
        (fun n : ℕ ↦
          ∑ m ∈ Finset.range (M + 1),
            (-1 : ℝ) ^ m *
              ∫ X : Fin (φ n) → Space d,
                elemSymm (fun i ↦ u_f ((φ n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (X i - xStar))) m
                ∂gibbsMeasure g V (φ n) (β (φ n)))
        atTop (𝓝 (∑ m ∈ Finset.range (M + 1), (-Λ) ^ m / (m.factorial : ℝ))) := by
    have hterm_tend (m : ℕ) :
        Tendsto
          (fun n : ℕ ↦
            (-1 : ℝ) ^ m *
              ∫ X : Fin (φ n) → Space d,
                elemSymm (fun i ↦ u_f ((φ n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (X i - xStar))) m
                ∂gibbsMeasure g V (φ n) (β (φ n)))
          atTop (𝓝 ((-Λ) ^ m / (m.factorial : ℝ))) := by
      cases m with
      | zero =>
        simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, div_one, elemSymm_def,
          Finset.powersetCard_zero, Finset.sum_singleton, Finset.prod_empty, integral_const,
          smul_eq_mul, mul_one]
        have hprob_seq : ∀ n, (gibbsMeasure g V (φ n) (β (φ n))).real Set.univ = 1 := fun n ↦ by
          have hθ_full : α₀ ≤ ((φ n : ℕ) : ℝ) * β (φ n) := by
            have h1 : (((φ n - 1 : ℕ) : ℝ) * β (φ n)) ≤ ((φ n : ℕ) : ℝ) * β (φ n) :=
              mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) (hβ_pos (φ n)).le
            exact (hφ_θ 1 le_rfl n (by omega)).le.trans h1
          have hp := isProbabilityMeasure_gibbsMeasure hg hV (hβ_pos (φ n)) hθ_full
          simp [Measure.real, hp.measure_univ]
        simp_rw [hprob_seq]
        exact tendsto_const_nhds
      | succ r =>
        have hrew_lim : (-Λ) ^ (r + 1) / ((r + 1).factorial : ℝ) =
            (-1 : ℝ) ^ (r + 1) * (Λ ^ (r + 1) / ((r + 1).factorial : ℝ)) := by
          rw [neg_eq_neg_one_mul Λ, mul_pow, mul_div_assoc]
        rw [hrew_lim]
        exact (hm_tend (r + 1) (Nat.succ_pos r)).const_mul _
    induction (Finset.range (M + 1)) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hterm_tend a).add ih
  have hev_fin := hsum_finite.eventually (Metric.ball_mem_nhds _ (by positivity : (0 : ℝ) < ε / 6))
  have hev_rem := (hm_tend (M + 1) (Nat.succ_pos M)).eventually
    (Metric.ball_mem_nhds _ (by positivity : (0 : ℝ) < ε / 6))
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hev_fin.and hev_rem)
  refine ⟨N₀, fun n hn ↦ ?_⟩
  obtain ⟨hfin_n, hrem_n⟩ := hN₀ n hn
  rw [Real.dist_eq] at hfin_n hrem_n ⊢
  have hθ_full : α₀ ≤ ((φ n : ℕ) : ℝ) * β (φ n) := by
    have h1 : (((φ n - 1 : ℕ) : ℝ) * β (φ n)) ≤ ((φ n : ℕ) : ℝ) * β (φ n) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) (hβ_pos (φ n)).le
    exact (hφ_θ 1 le_rfl n (by omega)).le.trans h1
  have _ : IsProbabilityMeasure (gibbsMeasure g V (φ n) (β (φ n))) :=
    isProbabilityMeasure_gibbsMeasure hg hV (hβ_pos (φ n)) hθ_full
  have hfin_f : ∀ᵐ X ∂gibbsMeasure g V (φ n) (β (φ n)),
      (∫⁻ y : Space d, (f y : ℝ≥0∞) ∂(localPointProcess d xStar X)) ≠ ∞ := by
    refine ae_of_all _ fun X ↦ ne_of_lt ?_
    change (∫⁻ y : Space d, (f y : ℝ≥0∞) ∂(∑ i : Fin (φ n),
      Measure.dirac ((φ n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (X i - xStar)))) < ∞
    rw [lintegral_finset_sum_dirac _ _ hf.measurable.coe_nnreal_ennreal]
    exact ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.coe_lt_top
  rw [pointProcessLaplace_eq_integral_exp
    (gibbsMeasure g V (φ n) (β (φ n))) hf.measurable hfin_f]
  have hprod_id : ∀ X : Fin (φ n) → Space d,
      Real.exp (-∫ y, (f y : ℝ) ∂localPointProcess d xStar X) =
      ∏ i : Fin (φ n), (1 - u_f ((φ n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (X i - xStar))) := by
    intro X
    have hint_sum : (∫ y, (f y : ℝ) ∂localPointProcess d xStar X) =
        ∑ i : Fin (φ n), (f ((φ n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (X i - xStar)) : ℝ) := by
      change (∫ y, (f y : ℝ) ∂(∑ i : Fin (φ n),
        Measure.dirac ((φ n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (X i - xStar)))) = _
      exact integral_finset_sum_dirac _ _ (by fun_prop)
    rw [hint_sum, ← Finset.sum_neg_distrib, Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    dsimp only [u_f]; ring
  simp_rw [hprod_id]
  let v_n (X : Fin (φ n) → Space d) (i : Fin (φ n)) : ℝ :=
    u_f ((φ n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (X i - xStar))
  have hv_meas (i : Fin (φ n)) : Measurable (fun X : Fin (φ n) → Space d ↦ v_n X i) := by
    have hc : Continuous (fun X : Fin (φ n) → Space d ↦ v_n X i) := by unfold v_n; fun_prop
    exact hc.measurable
  have helem_int (j : ℕ) : Integrable (fun X : Fin (φ n) → Space d ↦ elemSymm (v_n X) j)
      (gibbsMeasure g V (φ n) (β (φ n))) := by
    simp_rw [elemSymm_def]
    refine integrable_finset_sum_fn _ (gibbsMeasure g V (φ n) (β (φ n))) _ fun s _ ↦ ?_
    refine Integrable.of_bound ?_ 1 (ae_of_all _ fun X ↦ ?_)
    · exact (Finset.measurable_prod s fun i _ ↦ hv_meas i).aestronglyMeasurable
    · rw [Real.norm_eq_abs, Finset.abs_prod]
      refine Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ ?_
      rw [abs_of_nonneg (huf_nn _)]; exact huf_le1 _
  have hprod_int : Integrable (fun X : Fin (φ n) → Space d ↦ ∏ i : Fin (φ n), (1 - v_n X i))
      (gibbsMeasure g V (φ n) (β (φ n))) := by
    refine Integrable.of_bound ?_ 1 (ae_of_all _ fun X ↦ ?_)
    · exact (Finset.measurable_prod Finset.univ fun i _ ↦
        measurable_const.sub (hv_meas i)).aestronglyMeasurable
    · rw [Real.norm_eq_abs, Finset.abs_prod]
      refine Finset.prod_le_one₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ ?_
      rw [abs_of_nonneg (sub_nonneg.mpr (huf_le1 _))]
      linarith [huf_nn ((φ n : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (X i - xStar))]
  have halt_int : Integrable (fun X : Fin (φ n) → Space d ↦ altPartialSum (v_n X) M)
      (gibbsMeasure g V (φ n) (β (φ n))) := by
    simp_rw [altPartialSum_def]
    exact integrable_finset_sum_fn _ (gibbsMeasure g V (φ n) (β (φ n))) _
      fun m _ ↦ (helem_int m).const_mul _
  have hdiff_alt :
      |(∫ X : Fin (φ n) → Space d, ∏ i : Fin (φ n), (1 - v_n X i)
          ∂gibbsMeasure g V (φ n) (β (φ n))) -
        ∑ m ∈ Finset.range (M + 1),
          (-1 : ℝ) ^ m * ∫ X : Fin (φ n) → Space d, elemSymm (v_n X) m
            ∂gibbsMeasure g V (φ n) (β (φ n))| ≤
      ∫ X : Fin (φ n) → Space d, elemSymm (v_n X) (M + 1)
        ∂gibbsMeasure g V (φ n) (β (φ n)) := by
    have halt_eval :
        (∫ X : Fin (φ n) → Space d, altPartialSum (v_n X) M
          ∂gibbsMeasure g V (φ n) (β (φ n))) =
        ∑ m ∈ Finset.range (M + 1),
          (-1 : ℝ) ^ m * ∫ X : Fin (φ n) → Space d, elemSymm (v_n X) m
            ∂gibbsMeasure g V (φ n) (β (φ n)) := by
      simp_rw [altPartialSum_def]
      rw [integral_finset_sum_fn _ (gibbsMeasure g V (φ n) (β (φ n))) _
        fun m _ ↦ (helem_int m).const_mul _]
      refine Finset.sum_congr rfl fun m _ ↦ integral_const_mul _ _
    rw [← halt_eval, ← integral_sub hprod_int halt_int]
    refine (norm_integral_le_integral_norm _).trans (integral_mono (hprod_int.sub halt_int).norm
      (helem_int (M + 1)) fun X ↦ ?_)
    rw [Real.norm_eq_abs]
    exact abs_prod_one_sub_sub_altPartialSum_le (v_n X) (fun i ↦ huf_nn _) (fun i ↦ huf_le1 _) M
  have hrem_upper :
      (∫ X : Fin (φ n) → Space d, elemSymm (v_n X) (M + 1)
        ∂gibbsMeasure g V (φ n) (β (φ n))) < ε / 3 := by
    have hnn_lim : 0 ≤ Λ ^ (M + 1) / ((M + 1).factorial : ℝ) := by positivity
    have hlt := (abs_lt.mp hrem_n).2
    linarith
  calc |(∫ X : Fin (φ n) → Space d, ∏ i : Fin (φ n), (1 - v_n X i)
          ∂gibbsMeasure g V (φ n) (β (φ n))) - Real.exp (-Λ)|
      ≤ |(∫ X : Fin (φ n) → Space d, ∏ i : Fin (φ n), (1 - v_n X i)
            ∂gibbsMeasure g V (φ n) (β (φ n))) -
          ∑ m ∈ Finset.range (M + 1),
            (-1 : ℝ) ^ m * ∫ X : Fin (φ n) → Space d, elemSymm (v_n X) m
              ∂gibbsMeasure g V (φ n) (β (φ n))| +
        |(∑ m ∈ Finset.range (M + 1),
            (-1 : ℝ) ^ m * ∫ X : Fin (φ n) → Space d, elemSymm (v_n X) m
              ∂gibbsMeasure g V (φ n) (β (φ n))) -
          ∑ m ∈ Finset.range (M + 1), (-Λ) ^ m / (m.factorial : ℝ)| +
        |∑ m ∈ Finset.range (M + 1), (-Λ) ^ m / (m.factorial : ℝ) - Real.exp (-Λ)| := by
        have hid : ∀ a b c e : ℝ, a - e = (a - b) + (b - c) + (c - e) := fun _ _ _ _ ↦ by ring
        rw [hid _ (∑ m ∈ Finset.range (M + 1),
            (-1 : ℝ) ^ m * ∫ X : Fin (φ n) → Space d, elemSymm (v_n X) m
              ∂gibbsMeasure g V (φ n) (β (φ n)))
          (∑ m ∈ Finset.range (M + 1), (-Λ) ^ m / (m.factorial : ℝ)) _]
        linarith [abs_add_le
          ((∫ X : Fin (φ n) → Space d, ∏ i : Fin (φ n), (1 - v_n X i)
              ∂gibbsMeasure g V (φ n) (β (φ n))) -
            ∑ m ∈ Finset.range (M + 1),
              (-1 : ℝ) ^ m * ∫ X : Fin (φ n) → Space d, elemSymm (v_n X) m
                ∂gibbsMeasure g V (φ n) (β (φ n)) +
            ((∑ m ∈ Finset.range (M + 1),
              (-1 : ℝ) ^ m * ∫ X : Fin (φ n) → Space d, elemSymm (v_n X) m
                ∂gibbsMeasure g V (φ n) (β (φ n))) -
              ∑ m ∈ Finset.range (M + 1), (-Λ) ^ m / (m.factorial : ℝ)))
          (∑ m ∈ Finset.range (M + 1), (-Λ) ^ m / (m.factorial : ℝ) - Real.exp (-Λ)),
          abs_add_le
            ((∫ X : Fin (φ n) → Space d, ∏ i : Fin (φ n), (1 - v_n X i)
                ∂gibbsMeasure g V (φ n) (β (φ n))) -
              ∑ m ∈ Finset.range (M + 1),
                (-1 : ℝ) ^ m * ∫ X : Fin (φ n) → Space d, elemSymm (v_n X) m
                  ∂gibbsMeasure g V (φ n) (β (φ n)))
            ((∑ m ∈ Finset.range (M + 1),
              (-1 : ℝ) ^ m * ∫ X : Fin (φ n) → Space d, elemSymm (v_n X) m
                ∂gibbsMeasure g V (φ n) (β (φ n))) -
              ∑ m ∈ Finset.range (M + 1), (-Λ) ^ m / (m.factorial : ℝ))]
    _ < ε / 3 + ε / 6 + ε / 6 := by linarith
    _ < ε := by linarith

/-- **Theorem 1 / Theorem 2.5 (`\label{teo:poisson}`, subsequence extraction for arbitrary
`N⁻¹ ≪ β_N ≪ N⁻¹/²`)**: along any strictly increasing sequence `ψ : ℕ → ℕ`, there exists a
further strictly increasing subsequence `χ : ℕ → ℕ` such that for Lebesgue almost every
`x* ∈ ℝ^d`, the rescaled local point process `Ξ_{ψ (χ n)}` converges weakly (in Laplace
functionals) to a Poisson point process with constant intensity `μ_V(x*)`. -/
theorem convergence_to_poisson_process_subseq [NeZero d]
    {g V : Space d → ℝ} {α₀ : ℝ}
    (hg : IsWeaklyInteracting g) (hV : IsAdmissiblePotential V α₀)
    (hent : boltzmannEntropy (equilibriumMeasure hg hV : Measure (Space d)) < ⊤)
    {β : ℕ → ℝ} (hβ_pos : ∀ N, 0 < β N)
    (hNβ_top : Tendsto (fun N : ℕ ↦ (N : ℝ) * β N) atTop atTop)
    (hNβ_half : Tendsto (fun N : ℕ ↦ Real.sqrt (N : ℝ) * β N) atTop (𝓝 0))
    {ψ : ℕ → ℕ} (hψ_mono : StrictMono ψ) :
    ∃ χ : ℕ → ℕ, StrictMono χ ∧
      ∀ᵐ xStar ∂volume,
        TendstoPointProcessWeakly
          (fun n : ℕ ↦
            Measure.map (localPointProcess d xStar) (gibbsMeasure g V (ψ (χ n)) (β (ψ (χ n)))))
          (fun _ : ℕ ↦ id)
          (Measure.poissonLaw (constIntensityMeasure d (equilibriumDensity hg hV xStar).toNNReal))
          id := by
  have hβ_zero : Tendsto β atTop (𝓝 0) := by
    have hrew : ∀ᶠ N : ℕ in atTop, β N = (Real.sqrt (N : ℝ) * β N) * (Real.sqrt (N : ℝ))⁻¹ := by
      filter_upwards [eventually_gt_atTop 0] with N hN
      have hs : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)).ne'
      field_simp [hs]
    refine Tendsto.congr' (hrew.mono fun _ h ↦ h.symm) ?_
    have hinv : Tendsto (fun N : ℕ ↦ (Real.sqrt (N : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    simpa using hNβ_half.mul hinv
  have hθ_top (k : ℕ) : Tendsto (fun N : ℕ ↦ ((N - k : ℕ) : ℝ) * β N) atTop atTop := by
    have hge : ∀ᶠ N : ℕ in atTop, (1 / 2 : ℝ) * ((N : ℝ) * β N) ≤ ((N - k : ℕ) : ℝ) * β N := by
      filter_upwards [eventually_ge_atTop (2 * k)] with N hN
      have hsub : (N : ℝ) / 2 ≤ ((N - k : ℕ) : ℝ) := by
        have h1 : (N : ℝ) = ((N - k : ℕ) : ℝ) + (k : ℝ) := by
          exact_mod_cast (Nat.sub_add_cancel (by omega : k ≤ N)).symm
        have h2 : 2 * (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        linarith
      nlinarith [hβ_pos N]
    exact tendsto_atTop_mono' atTop hge (hNβ_top.const_mul_atTop (by norm_num))
  -- For each `n : ℕ`, there exists `M ≥ n` such that for all `k ≤ n + 1`, `k < ψ M`,
  -- `α₀ < (ψ M - k) * β (ψ M)` and `‖μ_{(ψ M - k) β_{ψ M}}^{Ṽ} - μ_V‖_{L^1} < (1/2)^n`.
  have hex_step : ∀ (n bound : ℕ), ∃ M : ℕ, bound ≤ M ∧
      ∀ k ∈ Finset.range (n + 2),
        ∃ (hk_lt : k < ψ M) (hθ_ge : α₀ < ((ψ M - k : ℕ) : ℝ) * β (ψ M)),
          (∫ s : Space d,
            |thermalDensity hg (isAdmissiblePotential_tiltedPotential hV hk_lt) hθ_ge s -
              equilibriumDensity hg hV s| ∂volume) <
          (1 / 2 : ℝ) ^ n := by
    intro n bound
    have hev_k : ∀ k ∈ Finset.range (n + 2), ∀ᶠ M in atTop,
        ∃ (hk_lt : k < ψ M) (hθ_ge : α₀ < ((ψ M - k : ℕ) : ℝ) * β (ψ M)),
          (∫ s : Space d,
            |thermalDensity hg (isAdmissiblePotential_tiltedPotential hV hk_lt) hθ_ge s -
              equilibriumDensity hg hV s| ∂volume) <
          (1 / 2 : ℝ) ^ n := by
      intro k _
      have h1 : ∀ᶠ M in atTop, k < ψ M :=
        (hψ_mono.tendsto_atTop.eventually (eventually_gt_atTop k))
      have h2 : ∀ᶠ M in atTop, α₀ < ((ψ M - k : ℕ) : ℝ) * β (ψ M) :=
        (hθ_top k).comp hψ_mono.tendsto_atTop |>.eventually_gt_atTop α₀
      obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp (h1.and h2)
      let θ_sub : ℕ → ℝ := fun r ↦ ((ψ (r + M₁) : ℕ) : ℝ) * β (ψ (r + M₁))
      have hθ_sub_ge : ∀ r, α₀ < θ_sub r := fun r ↦ by
        have hlt := (hM₁ (r + M₁) (Nat.le_add_left M₁ r)).2
        have hle : ((ψ (r + M₁) - k : ℕ) : ℝ) * β (ψ (r + M₁)) ≤ θ_sub r :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _))
            (hβ_pos (ψ (r + M₁))).le
        exact lt_of_lt_of_le hlt hle
      have hθ_sub_top : Tendsto θ_sub atTop atTop :=
        (hNβ_top.comp hψ_mono.tendsto_atTop).comp (tendsto_add_atTop_nat M₁)
      have hL1 := tendsto_thermalDensity_L1 hg hV hent hθ_sub_ge hθ_sub_top
      obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp
        (hL1.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 1))))
      have htilt_zero : Tendsto (fun M : ℕ ↦ 4 * Real.sqrt ((k : ℝ) * β (ψ M) * g 0))
          atTop (𝓝 0) := by
        have harg : Tendsto (fun M : ℕ ↦ (k : ℝ) * β (ψ M) * g 0) atTop (𝓝 0) := by
          simpa using ((hβ_zero.comp hψ_mono.tendsto_atTop).const_mul (k : ℝ)).mul_const (g 0)
        have hsq := (Real.continuous_sqrt.tendsto 0).comp harg
        rw [Real.sqrt_zero] at hsq
        simpa using hsq.const_mul 4
      obtain ⟨M₂, hM₂⟩ := eventually_atTop.mp
        (htilt_zero.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 1))))
      refine eventually_atTop.mpr ⟨max (M₁ + R₀) M₂, fun M hM ↦ ?_⟩
      obtain ⟨hk_lt, hθ_ge⟩ := hM₁ M (by omega)
      have hθ_full : α₀ < ((ψ M : ℕ) : ℝ) * β (ψ M) := by
        have hsub_le : ((ψ M - k : ℕ) : ℝ) * β (ψ M) ≤ ((ψ M : ℕ) : ℝ) * β (ψ M) :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) (hβ_pos (ψ M)).le
        exact lt_of_lt_of_le hθ_ge hsub_le
      have hL1_r := hR₀ (M - M₁) (by omega)
      have hsub_eq : M - M₁ + M₁ = M := Nat.sub_add_cancel (by omega)
      have hθ_eq : θ_sub (M - M₁) = ((ψ M : ℕ) : ℝ) * β (ψ M) := by
        dsimp only [θ_sub]; rw [hsub_eq]
      have hint_eq :
          (∫ s : Space d, |thermalDensity hg hV hθ_full s - equilibriumDensity hg hV s| ∂volume) =
          ∫ s : Space d, |thermalDensity hg hV (hθ_sub_ge (M - M₁)) s -
            equilibriumDensity hg hV s| ∂volume := by
        congr 1 with s
        have : thermalDensity hg hV hθ_full s = thermalDensity hg hV (hθ_sub_ge (M - M₁)) s := by
          rw [thermalDensity_def, thermalDensity_def]
          congr 1
          · congr 1
            rw [thermalNormalization_def, thermalNormalization_def]
            simp_rw [hθ_eq]
          · simp_rw [hθ_eq]
        rw [this]
      have huntilted_lt :
          (∫ s : Space d, |thermalDensity hg hV hθ_full s - equilibriumDensity hg hV s| ∂volume) <
          (1 / 2 : ℝ) ^ (n + 1) := by
        rw [hint_eq]; exact hL1_r
      refine ⟨hk_lt, hθ_ge, ?_⟩
      rcases Nat.eq_zero_or_pos k with rfl | hk1
      · have hV0 : tiltedPotential V (ψ M) 0 = V := by
          ext x
          have hψ_ne : ((ψ M : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk_lt.ne'
          simp [tiltedPotential_def, hψ_ne]
        have hsub0 : ((ψ M - 0 : ℕ) : ℝ) * β (ψ M) = ((ψ M : ℕ) : ℝ) * β (ψ M) := by simp
        have htd0 : thermalDensity hg (isAdmissiblePotential_tiltedPotential hV hk_lt) hθ_ge =
            thermalDensity hg hV hθ_full := by
          ext s
          rw [thermalDensity_def, thermalDensity_def]
          congr 1
          · congr 1
            rw [thermalNormalization_def, thermalNormalization_def]
            simp_rw [hV0, hsub0]
          · simp_rw [hV0, hsub0]
        rw [htd0]
        have hhalf_lt : (1 / 2 : ℝ) ^ (n + 1) < (1 / 2 : ℝ) ^ n :=
          pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (Nat.lt_succ_self n)
        linarith
      · have htilt_le := thermalDensity_tilted_L1_sub_le hg hV hk1 hk_lt (hβ_pos (ψ M))
          hθ_ge hθ_full
        have htilt_lt :
            (∫ s : Space d,
              |thermalDensity hg (isAdmissiblePotential_tiltedPotential hV hk_lt) hθ_ge s -
                thermalDensity hg hV hθ_full s| ∂volume) <
            (1 / 2 : ℝ) ^ (n + 1) :=
          lt_of_le_of_lt htilt_le (hM₂ M (le_of_max_le_right hM))
        have htri :
            (∫ s : Space d,
              |thermalDensity hg (isAdmissiblePotential_tiltedPotential hV hk_lt) hθ_ge s -
                equilibriumDensity hg hV s| ∂volume) ≤
            (∫ s : Space d,
              |thermalDensity hg (isAdmissiblePotential_tiltedPotential hV hk_lt) hθ_ge s -
                thermalDensity hg hV hθ_full s| ∂volume) +
            (∫ s : Space d,
              |thermalDensity hg hV hθ_full s - equilibriumDensity hg hV s| ∂volume) := by
          have h1_int : Integrable (fun s : Space d ↦
              |thermalDensity hg (isAdmissiblePotential_tiltedPotential hV hk_lt) hθ_ge s -
                thermalDensity hg hV hθ_full s|) volume :=
            ((integrable_thermalDensity hg (isAdmissiblePotential_tiltedPotential hV hk_lt)
              hθ_ge).sub (integrable_thermalDensity hg hV hθ_full)).abs
          have h2_int : Integrable (fun s : Space d ↦
              |thermalDensity hg hV hθ_full s - equilibriumDensity hg hV s|) volume :=
            ((integrable_thermalDensity hg hV hθ_full).sub
              (integrable_equilibriumDensity hg hV)).abs
          rw [← integral_add h1_int h2_int]
          refine integral_mono (((integrable_thermalDensity hg
            (isAdmissiblePotential_tiltedPotential hV hk_lt) hθ_ge).sub
            (integrable_equilibriumDensity hg hV)).abs) (h1_int.add h2_int) fun s ↦ ?_
          exact abs_sub_le _ _ _
        have hpow_add : (1 / 2 : ℝ) ^ (n + 1) + (1 / 2 : ℝ) ^ (n + 1) = (1 / 2 : ℝ) ^ n := by
          rw [pow_succ']; ring
        linarith
    have hev_all := (Filter.eventually_all_finset (Finset.range (n + 2))).mpr hev_k
    obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (hev_all.and (eventually_ge_atTop bound))
    exact ⟨M₀, (hM₀ M₀ le_rfl).2, (hM₀ M₀ le_rfl).1⟩
  choose step hstep_ge hstep_prop using hex_step
  let χ : ℕ → ℕ := Nat.rec (step 0 0) (fun n prev ↦ step (n + 1) (prev + 1))
  have hχ_mono : StrictMono χ := strictMono_nat_of_lt_succ fun n ↦ by
    change χ n < step (n + 1) (χ n + 1)
    exact Nat.lt_of_succ_le (hstep_ge (n + 1) (χ n + 1))
  have hφ_mono : StrictMono (ψ ∘ χ) := hψ_mono.comp hχ_mono
  have hφ_k : ∀ (k : ℕ), 1 ≤ k → ∀ n, k ≤ n + 1 → k < (ψ ∘ χ) n := by
    intro k hk n hkn
    rcases n with _ | m
    · exact (hstep_prop 0 0 k (Finset.mem_range.mpr (by omega))).1
    · exact (hstep_prop (m + 1) (χ m + 1) k (Finset.mem_range.mpr (by omega))).1
  have hφ_θ : ∀ (k : ℕ), 1 ≤ k → ∀ n, k ≤ n + 1 →
      α₀ < (((ψ ∘ χ) n - k : ℕ) : ℝ) * β ((ψ ∘ χ) n) := by
    intro k hk n hkn
    rcases n with _ | m
    · exact (hstep_prop 0 0 k (Finset.mem_range.mpr (by omega))).2.1
    · exact (hstep_prop (m + 1) (χ m + 1) k (Finset.mem_range.mpr (by omega))).2.1
  have hsumm : ∀ (k : ℕ) (hk : 1 ≤ k), Summable (fun r : ℕ ↦ ∫ s : Space d,
      |thermalDensity hg
          (isAdmissiblePotential_tiltedPotential hV (hφ_k k hk (r + k) (by omega)))
          (hφ_θ k hk (r + k) (by omega)) s -
        equilibriumDensity hg hV s| ∂volume) := by
    intro k hk
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) (fun r ↦ ?_)
      (summable_geometric_two.comp_injective (add_left_injective k))
    have hprop := (hstep_prop (r + k) (if r + k = 0 then 0 else χ (r + k - 1) + 1) k
      (Finset.mem_range.mpr (by omega))).2.2
    have hχ_eq : χ (r + k) = step (r + k) (if r + k = 0 then 0 else χ (r + k - 1) + 1) := by
      rcases h : r + k with _ | m
      · omega
      · simp [χ]
    have hdens_eq :
        (∫ s : Space d, |thermalDensity hg
          (isAdmissiblePotential_tiltedPotential hV (hφ_k k hk (r + k) (by omega)))
          (hφ_θ k hk (r + k) (by omega)) s -
          equilibriumDensity hg hV s| ∂volume) =
        ∫ s : Space d, |thermalDensity hg
          (isAdmissiblePotential_tiltedPotential hV
            ((hstep_prop (r + k) (if r + k = 0 then 0 else χ (r + k - 1) + 1) k
              (Finset.mem_range.mpr (by omega))).1))
          ((hstep_prop (r + k) (if r + k = 0 then 0 else χ (r + k - 1) + 1) k
            (Finset.mem_range.mpr (by omega))).2.1) s -
          equilibriumDensity hg hV s| ∂volume := by
      congr 1 with s
      have htd_eq : thermalDensity hg
          (isAdmissiblePotential_tiltedPotential hV (hφ_k k hk (r + k) (by omega)))
          (hφ_θ k hk (r + k) (by omega)) s =
          thermalDensity hg
            (isAdmissiblePotential_tiltedPotential hV
              ((hstep_prop (r + k) (if r + k = 0 then 0 else χ (r + k - 1) + 1) k
                (Finset.mem_range.mpr (by omega))).1))
            ((hstep_prop (r + k) (if r + k = 0 then 0 else χ (r + k - 1) + 1) k
              (Finset.mem_range.mpr (by omega))).2.1) s := by
        have h_eq_nat : ∀ (m₁ m₂ : ℕ) (hm : m₁ = m₂) (hk₁ : k < ψ m₁) (hk₂ : k < ψ m₂)
            (hθ₁ : α₀ < ((ψ m₁ - k : ℕ) : ℝ) * β (ψ m₁))
            (hθ₂ : α₀ < ((ψ m₂ - k : ℕ) : ℝ) * β (ψ m₂)),
            thermalDensity hg (isAdmissiblePotential_tiltedPotential hV hk₁) hθ₁ s =
              thermalDensity hg (isAdmissiblePotential_tiltedPotential hV hk₂) hθ₂ s := by
          rintro m₁ m₂ rfl hk₁ hk₂ hθ₁ hθ₂; rfl
        exact h_eq_nat _ _ hχ_eq (hφ_k k hk (r + k) (by omega))
          ((hstep_prop (r + k) (if r + k = 0 then 0 else χ (r + k - 1) + 1) k
            (Finset.mem_range.mpr (by omega))).1)
          (hφ_θ k hk (r + k) (by omega))
          ((hstep_prop (r + k) (if r + k = 0 then 0 else χ (r + k - 1) + 1) k
            (Finset.mem_range.mpr (by omega))).2.1)
      rw [htd_eq]
    rw [hdens_eq]
    exact hprop.le
  exact ⟨χ, hχ_mono,
    convergence_to_poisson_process_of_summable hg hV hent hβ_pos hNβ_top hNβ_half
      hφ_mono hφ_k hφ_θ hsumm⟩

/-- **Theorem 1 / Theorem 2.5 (`\label{teo:poisson}`, full-sequence convergence in Lebesgue
measure)**: for every continuous compactly supported test function `f : Space d → ℝ≥0` and every
compact set `K ⊂ ℝ^d`, the local point process Laplace functional
`x* ↦ pointProcessLaplace (gibbsMeasure g V N (β N)) (localPointProcess d x*) f` converges in
measure (with respect to `volume.restrict K`) along the full sequence `N → ∞` to the Poisson
Laplace functional
`x* ↦ pointProcessLaplace (Measure.poissonLaw (constIntensityMeasure (μ_V x*))) id f`. -/
theorem tendstoInMeasure_pointProcessLaplace [NeZero d]
    {g V : Space d → ℝ} {α₀ : ℝ}
    (hg : IsWeaklyInteracting g) (hV : IsAdmissiblePotential V α₀)
    (hent : boltzmannEntropy (equilibriumMeasure hg hV : Measure (Space d)) < ⊤)
    {β : ℕ → ℝ} (hβ_pos : ∀ N, 0 < β N)
    (hNβ_top : Tendsto (fun N : ℕ ↦ (N : ℝ) * β N) atTop atTop)
    (hNβ_half : Tendsto (fun N : ℕ ↦ Real.sqrt (N : ℝ) * β N) atTop (𝓝 0))
    (f : Space d → ℝ≥0) (hf : Continuous f) (hsupp : HasCompactSupport f)
    (K : Set (Space d)) (hK : IsCompact K) :
    TendstoInMeasure (volume.restrict K)
      (fun N : ℕ ↦ fun xStar : Space d ↦
        pointProcessLaplace (gibbsMeasure g V N (β N)) (localPointProcess d xStar) f)
      atTop
      (fun xStar : Space d ↦
        pointProcessLaplace
          (Measure.poissonLaw
            (constIntensityMeasure d (equilibriumDensity hg hV xStar).toNNReal)) id f) := by
  have _ : IsFiniteMeasure (volume.restrict K) := ⟨by simp [hK.measure_lt_top]⟩
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  rw [ENNReal.tendsto_nhds_zero]
  by_contra! hnot
  obtain ⟨δ₀, hδ₀_pos, hnot_ev⟩ := hnot
  by_cases hδ₀_top : δ₀ = ⊤
  · subst hδ₀_top
    obtain ⟨_, hN_gt⟩ := hnot_ev.exists
    exact not_lt.mpr le_top hN_gt
  set δ : ℝ := δ₀.toReal
  have hδ : 0 < δ := ENNReal.toReal_pos hδ₀_pos.ne' hδ₀_top
  have hfreq : ∃ᶠ N in atTop,
      δ ≤ ((volume.restrict K) {xStar : Space d |
        ε ≤ ‖pointProcessLaplace (gibbsMeasure g V N (β N)) (localPointProcess d xStar) f -
          pointProcessLaplace
            (Measure.poissonLaw
              (constIntensityMeasure d
                (equilibriumDensity hg hV xStar).toNNReal)) id f‖}).toReal := by
    refine hnot_ev.mono fun N hN_gt ↦ ?_
    have hfin_N : ((volume.restrict K) {xStar : Space d |
        ε ≤ ‖pointProcessLaplace (gibbsMeasure g V N (β N)) (localPointProcess d xStar) f -
          pointProcessLaplace
            (Measure.poissonLaw
              (constIntensityMeasure d
                (equilibriumDensity hg hV xStar).toNNReal)) id f‖}) ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt (measure_mono (Set.subset_univ _))
        (by simp [hK.measure_lt_top]))
    exact (ENNReal.toReal_le_toReal hδ₀_top hfin_N).mpr hN_gt.le
  obtain ⟨ψ, hψ_mono, hψ_prop⟩ := extraction_of_frequently_atTop hfreq
  obtain ⟨χ, hχ_mono, hae_sub⟩ :=
    convergence_to_poisson_process_subseq hg hV hent hβ_pos hNβ_top hNβ_half hψ_mono
  have hae_K : ∀ᵐ xStar ∂(volume.restrict K),
      Tendsto
        (fun n : ℕ ↦
          pointProcessLaplace (gibbsMeasure g V (ψ (χ n)) (β (ψ (χ n))))
            (localPointProcess d xStar) f)
        atTop
        (𝓝 (pointProcessLaplace
          (Measure.poissonLaw
            (constIntensityMeasure d (equilibriumDensity hg hV xStar).toNNReal)) id f)) := by
    refine ae_restrict_of_ae ?_
    filter_upwards [hae_sub] with xStar hx
    simpa only [pointProcessLaplace_map_eq _ (measurable_localPointProcess d xStar)
      hf.measurable] using hx f hf hsupp
  have hmeas_seq : ∀ n : ℕ,
      AEStronglyMeasurable
        (fun xStar : Space d ↦
          pointProcessLaplace (gibbsMeasure g V (ψ (χ n)) (β (ψ (χ n))))
            (localPointProcess d xStar) f)
        (volume.restrict K) := by
    intro n
    have hjoint_meas : Measurable (fun p : Space d × (Fin (ψ (χ n)) → Space d) ↦
        Real.exp (-∑ i : Fin (ψ (χ n)),
          (f (((ψ (χ n) : ℕ) : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (p.2 i - p.1)) : ℝ))) := by
      refine Measurable.exp (Measurable.neg (Finset.measurable_sum Finset.univ fun i _ ↦ ?_))
      refine (hf.measurable.comp ?_).coe_nnreal_real
      have hc : Continuous (fun p : Space d × (Fin (ψ (χ n)) → Space d) ↦
          ((ψ (χ n) : ℕ) : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (p.2 i - p.1)) := by fun_prop
      exact hc.measurable
    have heq_int : (fun xStar : Space d ↦
        pointProcessLaplace (gibbsMeasure g V (ψ (χ n)) (β (ψ (χ n))))
          (localPointProcess d xStar) f) =
        fun xStar : Space d ↦
          ∫ X : Fin (ψ (χ n)) → Space d,
            Real.exp (-∑ i : Fin (ψ (χ n)),
              (f (((ψ (χ n) : ℕ) : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (X i - xStar)) : ℝ))
            ∂gibbsMeasure g V (ψ (χ n)) (β (ψ (χ n))) := by
      ext xStar
      simp only [pointProcessLaplace_def]
      congr 1
      ext X
      have hsum_lint : (∫⁻ y : Space d, (f y : ℝ≥0∞) ∂(localPointProcess d xStar X)) =
          ∑ i : Fin (ψ (χ n)),
            (f (((ψ (χ n) : ℕ) : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (X i - xStar)) : ℝ≥0∞) :=
        lintegral_finset_sum_dirac _ _ hf.measurable.coe_nnreal_ennreal
      have hcoe : (∑ i : Fin (ψ (χ n)),
            (f (((ψ (χ n) : ℕ) : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (X i - xStar)) : ℝ≥0∞)) =
          ENNReal.ofNNReal (∑ i : Fin (ψ (χ n)),
            f (((ψ (χ n) : ℕ) : ℝ) ^ ((1 : ℝ) / (d : ℝ)) • (X i - xStar))) := by
        induction (Finset.univ : Finset (Fin (ψ (χ n)))) using Finset.induction_on with
        | empty => simp
        | insert a s ha _ => simp [Finset.sum_insert ha]
      rw [hsum_lint, hcoe, ENNReal.expNeg_coe, Real.coe_toNNReal _ (Real.exp_nonneg _),
        NNReal.coe_sum]
    rw [heq_int, gibbsMeasure_def]
    exact (StronglyMeasurable.integral_prod_right'
      hjoint_meas.stronglyMeasurable).aestronglyMeasurable
  have hmeas_lim : AEStronglyMeasurable
      (fun xStar : Space d ↦
        pointProcessLaplace
          (Measure.poissonLaw
            (constIntensityMeasure d (equilibriumDensity hg hV xStar).toNNReal)) id f)
      (volume.restrict K) := by
    have heq_lim : (fun xStar : Space d ↦
        pointProcessLaplace
          (Measure.poissonLaw
            (constIntensityMeasure d (equilibriumDensity hg hV xStar).toNNReal)) id f) =
        fun xStar : Space d ↦
          Real.exp (-(equilibriumDensity hg hV xStar) *
            ∫ y : Space d, (1 - Real.exp (-(f y : ℝ))) ∂volume) := by
      ext xStar
      rw [poissonLaw_laplaceFunctional_real (equilibriumDensity hg hV xStar).toNNReal hf hsupp]
      congr 1
      rw [← integral_const_mul]
      congr 1 with y
      simp only [Real.coe_toNNReal _ (equilibriumDensity_nonneg hg hV xStar)]
      ring
    rw [heq_lim]
    exact ((measurable_equilibriumDensity hg hV).neg.mul_const _).exp.aestronglyMeasurable
  have htim := tendstoInMeasure_of_tendsto_ae hmeas_seq hae_K
  rw [tendstoInMeasure_iff_norm] at htim
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp ((htim ε hε).eventually (gt_mem_nhds hδ₀_pos))
  have h1 := hn₀ n₀ le_rfl
  have hfin_n₀ : ((volume.restrict K) {xStar : Space d |
      ε ≤ ‖pointProcessLaplace (gibbsMeasure g V (ψ (χ n₀)) (β (ψ (χ n₀))))
          (localPointProcess d xStar) f -
        pointProcessLaplace
          (Measure.poissonLaw
            (constIntensityMeasure d
              (equilibriumDensity hg hV xStar).toNNReal)) id f‖}) ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (measure_mono (Set.subset_univ _))
      (by simp [hK.measure_lt_top]))
  have h1_real : ((volume.restrict K) {xStar : Space d |
      ε ≤ ‖pointProcessLaplace (gibbsMeasure g V (ψ (χ n₀)) (β (ψ (χ n₀))))
          (localPointProcess d xStar) f -
        pointProcessLaplace
          (Measure.poissonLaw
            (constIntensityMeasure d
              (equilibriumDensity hg hV xStar).toNNReal)) id f‖}).toReal < δ :=
    (ENNReal.toReal_lt_toReal hfin_n₀ hδ₀_top).mpr h1
  have h2 := hψ_prop (χ n₀)
  linarith

end MainResults

end Papers.arxiv_2405_02625
