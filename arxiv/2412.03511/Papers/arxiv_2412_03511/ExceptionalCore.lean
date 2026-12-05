module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed El Alaoui, "Near-optimal shattering
   in the Ising pure p -spin and rarity of solutions returned by stable algorithms",
   arXiv:2412.03511, https://arxiv.org/abs/2412.03511, DOI:
   https://doi.org/10.1016/j.spa.2025.104792. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_03511.SoftOGP

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Exceptional Sets, Lemma 5.1, and Radial Projection

Core definitions, measurability, Gibbs-mass exponential bounds (Lemma 5.1, `lem:almostall`),
and Hilbert-space radial projection for Section 5 (`sec:exceptional`) of Ahmed El Alaoui,
*Near-optimal shattering in the Ising pure $p$-spin and rarity of solutions returned by stable
algorithms* (`arXiv:2412.03511`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2412_03511.exceptionalSliceSetOf`,
  `Papers.arxiv_2412_03511.exceptionalSetOf`:
  generic slice and discretized union exceptional subsets.
- `Papers.arxiv_2412_03511.exceptionalSliceSet`, `Papers.arxiv_2412_03511.exceptionalSet`:
  Eq. (5.1)–(5.2) sets $E_\tau(\mathbf{G})$ and $E(\mathbf{G}) \subseteq S_{\beta'}(\mathbf{G})$.
- `Papers.arxiv_2412_03511.exceptionalNearSliceSet`,
  `Papers.arxiv_2412_03511.exceptionalNearSet`:
  Remark 1.3 near-level-set exceptional slices and union
  $E_{\mathrm{near}}(\mathbf{G}) \subseteq S_{\beta, \varepsilon}(\mathbf{G})$.
- `Papers.arxiv_2412_03511.expected_gibbsMeasure_exceptionalSliceSet_le`,
  `Papers.arxiv_2412_03511.exceptionalSliceSet_one_eq_empty`,
  `Papers.arxiv_2412_03511.exceptionalSliceSet_almostall`:
  Lemma 5.1 (`lem:almostall`), $\mathbb{E}\mu_{\beta, \mathbf{G}}(E_\tau(\mathbf{G})) \le
  e^{-cN/2}$ and $E_{\tau=1}(\mathbf{G}) = \emptyset$.
- `Papers.arxiv_2412_03511.expected_gibbsMeasure_exceptionalSet_le`,
  `Papers.arxiv_2412_03511.exists_exponential_absorb_const`,
  `Papers.arxiv_2412_03511.exists_exponential_gibbsMeasure_exceptionalSet_le`:
  union Gibbs-mass bounds $\le K e^{-cN/2}$ and $\le e^{-(c/4) N}$ for large $N$.
- `Papers.arxiv_2412_03511.radialProj`, `Papers.arxiv_2412_03511.norm_radialProj_le`,
  `Papers.arxiv_2412_03511.radialProj_eq_self`,
  `Papers.arxiv_2412_03511.lipschitzWith_one_radialProj`:
  $1$-Lipschitz radial projection onto a closed ball in a real inner product space, eliminating
  the bounded-output hypothesis $\sup_{\mathbf{G}} \|\mathcal{A}(\mathbf{G})\| \le \sqrt{B N}$
  in Theorem 1.2 and Remark 1.3.

## Source correspondence

- `main.tex` (`arXiv:2412.03511`):
  - Section 5, Eq. (5.1)–(5.2) & Lemma 5.1 (`lem:almostall`), lines 487–516:
    `exceptionalSliceSet`, `exceptionalSet`, `expected_gibbsMeasure_exceptionalSliceSet_le`,
    `exceptionalSliceSet_one_eq_empty`, `exceptionalSliceSet_almostall`,
    `expected_gibbsMeasure_exceptionalSet_le`,
    `exists_exponential_gibbsMeasure_exceptionalSet_le`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2412_03511

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### Hypercube image embedding, index nonemptiness, and measurability helpers -/

/-- Membership in `spinVec '' S`: there exists `σ ∈ S` with `spinVec σ = v`. -/
lemma mem_spinVec_image_iff {N : ℕ} {S : Set (Fin N → Bool)} {v : EuclideanSpace ℝ (Fin N)} :
    v ∈ spinVec '' S ↔ ∃ σ ∈ S, spinVec σ = v := by rfl

/-- The image `spinVec '' S` of any subset `S ⊆ (Fin N → Bool)` in `EuclideanSpace ℝ (Fin N)` is
measurable (in fact finite). -/
theorem measurableSet_spinVec_image {N : ℕ} (S : Set (Fin N → Bool)) :
    MeasurableSet (spinVec '' S) :=
  (Set.toFinite (spinVec '' S)).measurableSet

/-- For measurable `mA` and spin-wise measurable `S`, `{G | mA G ∈ spinVec '' S G}` is
measurable. -/
theorem measurableSet_preimage_spinVec_image {N P : ℕ}
    {S : DisorderSpace N P → Set (Fin N → Bool)}
    (hS : ∀ σ : Fin N → Bool, MeasurableSet {G : DisorderSpace N P | σ ∈ S G})
    {mA : DisorderSpace N P → EuclideanSpace ℝ (Fin N)} (hmA : Measurable mA) :
    MeasurableSet {G : DisorderSpace N P | mA G ∈ spinVec '' S G} := by
  have heq : {G | mA G ∈ spinVec '' S G} =
      ⋃ σ : Fin N → Bool, {G | σ ∈ S G} ∩ (mA ⁻¹' {spinVec σ}) := by
    ext G
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_preimage,
      Set.mem_singleton_iff, Set.mem_image]
    exact ⟨fun ⟨σ, h1, h2⟩ ↦ ⟨σ, h1, h2.symm⟩, fun ⟨σ, h1, h2⟩ ↦ ⟨σ, h1, h2.symm⟩⟩
  rw [heq]
  exact MeasurableSet.iUnion fun σ ↦ (hS σ).inter (hmA (MeasurableSet.singleton (spinVec σ)))

/-- `DisorderIndex N P` is nonempty whenever `1 ≤ N` and `2 ≤ P`. -/
lemma nonempty_disorderIndex {N P : ℕ} (hN : 1 ≤ N) (hP : 2 ≤ P) :
    Nonempty (DisorderIndex N P) :=
  ⟨⟨⟨0, by omega⟩, fun _ ↦ ⟨0, hN⟩⟩⟩

lemma integrable_of_nonneg_le_one {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] {f : α → ℝ} (hf : Measurable f) (h0 : ∀ x, 0 ≤ f x)
    (h1 : ∀ x, f x ≤ 1) : Integrable f μ :=
  (integrable_const (1 : ℝ)).mono' hf.aestronglyMeasurable
    (ae_of_all μ fun x ↦ by rw [Real.norm_of_nonneg (h0 x)]; exact h1 x)

private lemma continuous_partitionFn {N P : ℕ} (γ : ℕ → ℝ) (β : ℝ) :
    Continuous (partitionFn (N := N) (P := P) γ β) := by
  have heq : partitionFn (N := N) (P := P) γ β =
      fun G ↦ ∑ σ : Fin N → Bool, Real.exp (β * ⟪spinFeature (P := P) γ σ, G⟫) := by
    funext G; simp [partitionFn_def, hamiltonian_eq_inner_spinFeature]
  rw [heq]
  exact continuous_finsetSum _ fun σ _ ↦
    Real.continuous_exp.comp
      (continuous_const.mul (innerSL ℝ (spinFeature (P := P) γ σ)).continuous)

lemma measurable_gibbsMeasure_singleton {N P : ℕ} (γ : ℕ → ℝ) (β : ℝ)
    (σ : Fin N → Bool) :
    Measurable (fun G : DisorderSpace N P ↦ (gibbsMeasure γ β G).real {σ}) := by
  simp_rw [gibbsMeasure_real_singleton, hamiltonian_eq_inner_spinFeature]
  exact Measurable.div (Real.measurable_exp.comp
    (measurable_const.mul (innerSL ℝ (spinFeature (P := P) γ σ)).continuous.measurable))
    (continuous_partitionFn γ β).measurable

lemma measurableSet_mem_energySuperLevelSet {N P : ℕ} (γ : ℕ → ℝ) (θ : ℝ)
    (σ : Fin N → Bool) :
    MeasurableSet {G : DisorderSpace N P | σ ∈ energySuperLevelSet γ θ G} := by
  simp_rw [mem_energySuperLevelSet_iff, hamiltonian_eq_inner_spinFeature]
  exact measurableSet_le measurable_const
    (innerSL ℝ (spinFeature (P := P) γ σ)).continuous.measurable

lemma measurableSet_mem_energyNearLevelSet' {N P : ℕ} (γ : ℕ → ℝ) (β ε : ℝ)
    (σ : Fin N → Bool) :
    MeasurableSet {G : DisorderSpace N P | σ ∈ energyNearLevelSet γ β ε G} := by
  simp_rw [mem_energyNearLevelSet_iff, hamiltonian_eq_inner_spinFeature]
  exact measurableSet_le ((((innerSL ℝ (spinFeature (P := P) γ σ)).continuous.div_const
    ((N : ℝ) * pSpinCovSeries γ 1 * β)).sub continuous_const).abs.measurable) measurable_const

lemma measurableSet_prod_exists_overlap {N P : ℕ}
    (S : DisorderSpace N P → Set (Fin N → Bool))
    (hS : ∀ σ : Fin N → Bool, MeasurableSet {G : DisorderSpace N P | σ ∈ S G})
    (R : (Fin N → Bool) → (Fin N → Bool) → Prop) (τ : ℝ) (σ : Fin N → Bool) :
    MeasurableSet {p : DisorderSpace N P × DisorderSpace N P |
      ∃ σ' ∈ S (gaussianCorrInterp τ p.1 p.2), R σ σ'} := by
  classical
  have heq : {p : DisorderSpace N P × DisorderSpace N P |
      ∃ σ' ∈ S (gaussianCorrInterp τ p.1 p.2), R σ σ'} =
      ⋃ σ' ∈ Finset.univ.filter (R σ), (fun p : DisorderSpace N P × DisorderSpace N P ↦
        gaussianCorrInterp τ p.1 p.2) ⁻¹' {G | σ' ∈ S G} := by
    ext p; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage, Finset.mem_filter,
      Finset.mem_univ, true_and, exists_prop]
    exact ⟨fun ⟨σ', h1, h2⟩ ↦ ⟨σ', h2, h1⟩, fun ⟨σ', h1, h2⟩ ↦ ⟨σ', h2, h1⟩⟩
  rw [heq]
  exact Finset.measurableSet_biUnion _ fun σ' _ ↦ (measurable_gaussianCorrInterp τ) (hS σ')

private lemma measurable_gibbsMeasure_real_pred' {N P : ℕ} (γ : ℕ → ℝ) (β : ℝ)
    (S : DisorderSpace N P → Set (Fin N → Bool))
    (hS : ∀ σ : Fin N → Bool, MeasurableSet {G : DisorderSpace N P | σ ∈ S G}) :
    Measurable (fun G : DisorderSpace N P ↦ (gibbsMeasure γ β G).real (S G)) := by
  classical
  have hsum : (fun G : DisorderSpace N P ↦ (gibbsMeasure γ β G).real (S G)) =
      fun G ↦ ∑ σ : Fin N → Bool, if σ ∈ S G then (gibbsMeasure γ β G).real {σ} else 0 := by
    ext G; rw [gibbsMeasure_real_apply, Finset.sum_div]
    exact Finset.sum_congr rfl fun σ _ ↦ by by_cases hmem : σ ∈ S G <;> simp [hmem]
  rw [hsum]
  exact Finset.measurable_sum _ fun σ _ ↦
    Measurable.ite (hS σ) (measurable_gibbsMeasure_singleton γ β σ) measurable_const

lemma integrable_gibbsMeasure_real_pred' {N P : ℕ} (γ : ℕ → ℝ) (β : ℝ)
    (S : DisorderSpace N P → Set (Fin N → Bool))
    (hS : ∀ σ : Fin N → Bool, MeasurableSet {G : DisorderSpace N P | σ ∈ S G}) :
    Integrable (fun G : DisorderSpace N P ↦ (gibbsMeasure γ β G).real (S G))
      (stdGaussian (DisorderSpace N P)) :=
  integrable_of_nonneg_le_one _ (measurable_gibbsMeasure_real_pred' γ β S hS)
    (fun _ ↦ measureReal_nonneg) (fun _ ↦ measureReal_le_one)

private lemma integrable_gibbsMeasure_prod_overlap {N P : ℕ} (γ : ℕ → ℝ) (β τ : ℝ)
    (S : DisorderSpace N P → Set (Fin N → Bool))
    (hS : ∀ σ : Fin N → Bool, MeasurableSet {G : DisorderSpace N P | σ ∈ S G})
    (R : (Fin N → Bool) → (Fin N → Bool) → Prop) :
    Integrable (fun p : DisorderSpace N P × DisorderSpace N P ↦
      (gibbsMeasure γ β p.1).real
        {σ : Fin N → Bool | ∃ σ' ∈ S (gaussianCorrInterp τ p.1 p.2), R σ σ'})
      ((stdGaussian (DisorderSpace N P)).prod (stdGaussian (DisorderSpace N P))) := by
  classical
  have hsum : (fun p : DisorderSpace N P × DisorderSpace N P ↦
      (gibbsMeasure γ β p.1).real
        {σ | ∃ σ' ∈ S (gaussianCorrInterp τ p.1 p.2), R σ σ'}) =
      fun p ↦ ∑ σ : Fin N → Bool, if ∃ σ' ∈ S (gaussianCorrInterp τ p.1 p.2), R σ σ' then
        (gibbsMeasure γ β p.1).real {σ} else 0 := by
    ext p; rw [gibbsMeasure_real_apply, Finset.sum_div]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    by_cases hmem : ∃ σ' ∈ S (gaussianCorrInterp τ p.1 p.2), R σ σ' <;>
      simp [hmem, gibbsMeasure_real_singleton]
  have hmeas : Measurable (fun p : DisorderSpace N P × DisorderSpace N P ↦
      (gibbsMeasure γ β p.1).real
        {σ | ∃ σ' ∈ S (gaussianCorrInterp τ p.1 p.2), R σ σ'}) := by
    rw [hsum]
    exact Finset.measurable_sum _ fun σ _ ↦
      Measurable.ite (measurableSet_prod_exists_overlap S hS R τ σ)
        ((measurable_gibbsMeasure_singleton γ β σ).comp measurable_fst) measurable_const
  exact integrable_of_nonneg_le_one _ hmeas
    (fun _ ↦ measureReal_nonneg) (fun _ ↦ measureReal_le_one)

lemma measureReal_prod_eq_integral {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {s : Set (α × β)} (hs : MeasurableSet s) :
    (μ.prod ν).real s = ∫ x : α, ν.real {y : β | (x, y) ∈ s} ∂μ := by
  have h1 : (μ.prod ν).real s = ∫ p : α × β, s.indicator (fun _ ↦ (1 : ℝ)) p ∂(μ.prod ν) := by
    rw [integral_indicator hs, setIntegral_const, smul_eq_mul, mul_one]
  rw [h1, integral_prod _ ((integrable_const (1 : ℝ)).indicator hs)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  have hx : MeasurableSet {y : β | (x, y) ∈ s} := measurable_prodMk_left hs
  have h2 : (fun y ↦ s.indicator (fun _ ↦ (1 : ℝ)) (x, y)) =
      ({y : β | (x, y) ∈ s}).indicator (fun _ ↦ (1 : ℝ)) := by ext y; simp [Set.indicator]
  rw [h2, integral_indicator hx, setIntegral_const, smul_eq_mul, mul_one]

lemma sq_integral_le_integral_sq_of_bounded {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {g : α → ℝ} (hg_meas : Measurable g)
    {M : ℝ} (hg_bdd : ∀ x, |g x| ≤ M) :
    (∫ x, g x ∂μ) ^ 2 ≤ ∫ x, (g x) ^ 2 ∂μ := by
  let m : ℝ := ∫ x, g x ∂μ
  have hg_int := Integrable.of_bound hg_meas.aestronglyMeasurable M (ae_of_all μ hg_bdd)
  have hg2_int : Integrable (fun x ↦ (g x) ^ 2) μ :=
    Integrable.of_bound (hg_meas.pow_const 2).aestronglyMeasurable (M ^ 2) (ae_of_all μ fun x ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hg_bdd x) 2)
  have h0 : 0 ≤ ∫ x, (g x - m) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hadd := integral_add (hg2_int.sub (hg_int.const_mul (2 * m))) (integrable_const (m ^ 2))
  have hsub := integral_sub hg2_int (hg_int.const_mul (2 * m))
  rw [show (fun x ↦ (g x - m) ^ 2) = fun x ↦ (g x) ^ 2 - 2 * m * g x + m ^ 2 by ext x; ring] at h0
  simp only [Pi.sub_apply] at hadd hsub
  rw [hadd, hsub, integral_const_mul, integral_const, probReal_univ, one_smul] at h0
  change 0 ≤ (∫ x, (g x) ^ 2 ∂μ) - 2 * m * m + m ^ 2 at h0; linarith

lemma measurable_ncard_pred {N P : ℕ} (T : DisorderSpace N P → Set (Fin N → Bool))
    (hT : ∀ σ : Fin N → Bool, MeasurableSet {G : DisorderSpace N P | σ ∈ T G}) :
    Measurable (fun G : DisorderSpace N P ↦ ((T G).ncard : ℝ)) := by
  classical
  have heq : (fun G ↦ ((T G).ncard : ℝ)) =
      fun G ↦ ∑ σ : Fin N → Bool, if σ ∈ T G then (1 : ℝ) else 0 := by
    ext G; rw [Set.ncard_eq_toFinset_card (T G) (Set.toFinite _)]
    have hfc : (Set.toFinite (T G)).toFinset.card =
        ∑ σ : Fin N → Bool, if σ ∈ T G then 1 else 0 := by
      rw [Finset.card_eq_sum_ones, ← Finset.sum_filter]
      exact Finset.sum_congr (by ext σ; simp) fun _ _ ↦ rfl
    rw [hfc]; push_cast; rfl
  rw [heq]
  exact Finset.measurable_sum _ fun σ _ ↦ Measurable.ite (hT σ) measurable_const measurable_const

lemma eventually_two_exp_absorb {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : c ≤ min (a / 2) (b / 2)) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      A * Real.exp (-a * (N : ℝ)) + B * Real.exp (-b * (N : ℝ)) ≤ Real.exp (-c * (N : ℝ)) := by
  have hlim_exp {r : ℝ} (hr : 0 < r) :
      Tendsto (fun N : ℕ ↦ Real.exp (-r * (N : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (tendsto_const_nhds.neg_mul_atTop (neg_lt_zero.mpr hr) tendsto_natCast_atTop_atTop)
  have hlim : Tendsto (fun N : ℕ ↦
      A * Real.exp (-(a / 2) * (N : ℝ)) + B * Real.exp (-(b / 2) * (N : ℝ))) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := A)).mul (hlim_exp (half_pos ha))).add
      ((tendsto_const_nhds (x := B)).mul (hlim_exp (half_pos hb)))
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds zero_lt_one))
  refine ⟨max N₁ 1, le_max_right _ _, fun N hN ↦ ?_⟩
  have hle1 : A * Real.exp (-(a / 2) * (N : ℝ)) + B * Real.exp (-(b / 2) * (N : ℝ)) ≤ 1 :=
    (hN₁ N ((le_max_left _ _).trans hN)).le
  have hNnn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hsa : Real.exp (-a * (N : ℝ)) =
      Real.exp (-(a / 2) * (N : ℝ)) * Real.exp (-(a / 2) * (N : ℝ)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hsb : Real.exp (-b * (N : ℝ)) =
      Real.exp (-(b / 2) * (N : ℝ)) * Real.exp (-(b / 2) * (N : ℝ)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hca := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (neg_le_neg (hc.trans (min_le_left _ _))) hNnn)
  have hcb := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (neg_le_neg (hc.trans (min_le_right _ _))) hNnn)
  calc A * Real.exp (-a * (N : ℝ)) + B * Real.exp (-b * (N : ℝ))
      = A * Real.exp (-(a / 2) * (N : ℝ)) * Real.exp (-(a / 2) * (N : ℝ)) +
          B * Real.exp (-(b / 2) * (N : ℝ)) * Real.exp (-(b / 2) * (N : ℝ)) := by
          rw [hsa, hsb]; ring
    _ ≤ A * Real.exp (-(a / 2) * (N : ℝ)) * Real.exp (-c * (N : ℝ)) +
          B * Real.exp (-(b / 2) * (N : ℝ)) * Real.exp (-c * (N : ℝ)) := by gcongr
    _ = (A * Real.exp (-(a / 2) * (N : ℝ)) + B * Real.exp (-(b / 2) * (N : ℝ))) *
          Real.exp (-c * (N : ℝ)) := by ring
    _ ≤ 1 * Real.exp (-c * (N : ℝ)) := mul_le_mul_of_nonneg_right hle1 (Real.exp_pos _).le
    _ = Real.exp (-c * (N : ℝ)) := one_mul _

/-! ### Exceptional slice sets (Eq. 5.1–5.2), generic framework, and Lemma 5.1 -/

/-- Generic exceptional slice subset of `S G` at interpolation parameter $\tau \in [0, 1]$. -/
def exceptionalSliceSetOf {N P : ℕ} (S : DisorderSpace N P → Set (Fin N → Bool))
    (lbq ubq c τ : ℝ) (G : DisorderSpace N P) : Set (Fin N → Bool) :=
  {σ ∈ S G | Real.exp (-c * (N : ℝ) / 2) ≤ (stdGaussian (DisorderSpace N P)).real
    {G' | ∃ σ' ∈ S (gaussianCorrInterp τ G G'), pSpinOverlap σ σ' ∈ Ioo lbq ubq}}

lemma exceptionalSliceSetOf_def {N P : ℕ} (S : DisorderSpace N P → Set (Fin N → Bool))
    (lbq ubq c τ : ℝ) (G : DisorderSpace N P) :
    exceptionalSliceSetOf S lbq ubq c τ G = {σ ∈ S G | Real.exp (-c * (N : ℝ) / 2) ≤
      (stdGaussian (DisorderSpace N P)).real
        {G' | ∃ σ' ∈ S (gaussianCorrInterp τ G G'), pSpinOverlap σ σ' ∈ Ioo lbq ubq}} := by rfl

@[simp, grind =] lemma mem_exceptionalSliceSetOf_iff {N P : ℕ}
    {S : DisorderSpace N P → Set (Fin N → Bool)} {lbq ubq c τ : ℝ}
    {G : DisorderSpace N P} {σ : Fin N → Bool} :
    σ ∈ exceptionalSliceSetOf S lbq ubq c τ G ↔ σ ∈ S G ∧ Real.exp (-c * (N : ℝ) / 2) ≤
      (stdGaussian (DisorderSpace N P)).real
        {G' | ∃ σ' ∈ S (gaussianCorrInterp τ G G'), pSpinOverlap σ σ' ∈ Ioo lbq ubq} := by rfl

/-- Generic discretized exceptional set $\bigcup_{k=0}^{K-1} E_{k/K}(\mathbf{G})$. -/
def exceptionalSetOf {N P : ℕ} (S : DisorderSpace N P → Set (Fin N → Bool))
    (lbq ubq c : ℝ) (K : ℕ) (G : DisorderSpace N P) : Set (Fin N → Bool) :=
  ⋃ k ∈ Finset.range K, exceptionalSliceSetOf S lbq ubq c ((k : ℝ) / (K : ℝ)) G

lemma exceptionalSetOf_def {N P : ℕ} (S : DisorderSpace N P → Set (Fin N → Bool))
    (lbq ubq c : ℝ) (K : ℕ) (G : DisorderSpace N P) :
    exceptionalSetOf S lbq ubq c K G = ⋃ k ∈ Finset.range K,
      exceptionalSliceSetOf S lbq ubq c ((k : ℝ) / (K : ℝ)) G := by rfl

@[simp, grind =] lemma mem_exceptionalSetOf_iff {N P : ℕ}
    {S : DisorderSpace N P → Set (Fin N → Bool)} {lbq ubq c : ℝ} {K : ℕ}
    {G : DisorderSpace N P} {σ : Fin N → Bool} :
    σ ∈ exceptionalSetOf S lbq ubq c K G ↔ ∃ k ∈ Finset.range K,
      σ ∈ exceptionalSliceSetOf S lbq ubq c ((k : ℝ) / (K : ℝ)) G := by
  simp only [exceptionalSetOf_def, Set.mem_iUnion, exists_prop]

/-- Exceptional $\tau$-slice set $E_\tau(\mathbf{G}) \subseteq S_{\beta'}(\mathbf{G})$
(Eq. 5.1). -/
def exceptionalSliceSet {N P : ℕ} (γ : ℕ → ℝ) (β' lbq ubq c τ : ℝ)
    (G : DisorderSpace N P) : Set (Fin N → Bool) :=
  exceptionalSliceSetOf (energySuperLevelSet γ β') lbq ubq c τ G

lemma exceptionalSliceSet_def {N P : ℕ} (γ : ℕ → ℝ) (β' lbq ubq c τ : ℝ)
    (G : DisorderSpace N P) :
    exceptionalSliceSet γ β' lbq ubq c τ G = {σ ∈ energySuperLevelSet γ β' G |
      Real.exp (-c * (N : ℝ) / 2) ≤ (stdGaussian (DisorderSpace N P)).real
        {G' | ∃ σ' ∈ energySuperLevelSet γ β' (gaussianCorrInterp τ G G'),
          pSpinOverlap σ σ' ∈ Ioo lbq ubq}} := by rfl

@[simp, grind =] lemma mem_exceptionalSliceSet_iff {N P : ℕ} {γ : ℕ → ℝ}
    {β' lbq ubq c τ : ℝ} {G : DisorderSpace N P} {σ : Fin N → Bool} :
    σ ∈ exceptionalSliceSet γ β' lbq ubq c τ G ↔ σ ∈ energySuperLevelSet γ β' G ∧
      Real.exp (-c * (N : ℝ) / 2) ≤ (stdGaussian (DisorderSpace N P)).real
        {G' | ∃ σ' ∈ energySuperLevelSet γ β' (gaussianCorrInterp τ G G'),
          pSpinOverlap σ σ' ∈ Ioo lbq ubq} := by rfl

/-- Discretized exceptional set $E(\mathbf{G}) = \bigcup_{k=0}^{K-1} E_{k/K}(\mathbf{G})
\subseteq S_{\beta'}(\mathbf{G})$ (Eq. 5.2). -/
def exceptionalSet {N P : ℕ} (γ : ℕ → ℝ) (β' lbq ubq c : ℝ) (K : ℕ)
    (G : DisorderSpace N P) : Set (Fin N → Bool) :=
  exceptionalSetOf (energySuperLevelSet γ β') lbq ubq c K G

lemma exceptionalSet_def {N P : ℕ} (γ : ℕ → ℝ) (β' lbq ubq c : ℝ) (K : ℕ)
    (G : DisorderSpace N P) :
    exceptionalSet γ β' lbq ubq c K G = ⋃ k ∈ Finset.range K,
      exceptionalSliceSet γ β' lbq ubq c ((k : ℝ) / (K : ℝ)) G := by rfl

@[simp, grind =] lemma mem_exceptionalSet_iff {N P : ℕ} {γ : ℕ → ℝ}
    {β' lbq ubq c : ℝ} {K : ℕ} {G : DisorderSpace N P} {σ : Fin N → Bool} :
    σ ∈ exceptionalSet γ β' lbq ubq c K G ↔ ∃ k ∈ Finset.range K,
      σ ∈ exceptionalSliceSet γ β' lbq ubq c ((k : ℝ) / (K : ℝ)) G := by
  simp only [exceptionalSet_def, Set.mem_iUnion, exists_prop]

/-- Near-level-set exceptional $\tau$-slice $E_\tau^{\mathrm{near}}(\mathbf{G}) \subseteq
S_{\beta, \varepsilon}(\mathbf{G})$ for Remark 1.3. -/
def exceptionalNearSliceSet {N P : ℕ} (γ : ℕ → ℝ) (β ε lbq ubq c τ : ℝ)
    (G : DisorderSpace N P) : Set (Fin N → Bool) :=
  exceptionalSliceSetOf (energyNearLevelSet γ β ε) lbq ubq c τ G

lemma exceptionalNearSliceSet_def {N P : ℕ} (γ : ℕ → ℝ) (β ε lbq ubq c τ : ℝ)
    (G : DisorderSpace N P) :
    exceptionalNearSliceSet γ β ε lbq ubq c τ G = {σ ∈ energyNearLevelSet γ β ε G |
      Real.exp (-c * (N : ℝ) / 2) ≤ (stdGaussian (DisorderSpace N P)).real
        {G' | ∃ σ' ∈ energyNearLevelSet γ β ε (gaussianCorrInterp τ G G'),
          pSpinOverlap σ σ' ∈ Ioo lbq ubq}} := by rfl

@[simp, grind =] lemma mem_exceptionalNearSliceSet_iff {N P : ℕ} {γ : ℕ → ℝ}
    {β ε lbq ubq c τ : ℝ} {G : DisorderSpace N P} {σ : Fin N → Bool} :
    σ ∈ exceptionalNearSliceSet γ β ε lbq ubq c τ G ↔ σ ∈ energyNearLevelSet γ β ε G ∧
      Real.exp (-c * (N : ℝ) / 2) ≤ (stdGaussian (DisorderSpace N P)).real
        {G' | ∃ σ' ∈ energyNearLevelSet γ β ε (gaussianCorrInterp τ G G'),
          pSpinOverlap σ σ' ∈ Ioo lbq ubq} := by rfl

/-- Near-level-set exceptional union $E_{\mathrm{near}}(\mathbf{G}) = \bigcup_{k=0}^{K-1}
E_{k/K}^{\mathrm{near}}(\mathbf{G}) \subseteq S_{\beta, \varepsilon}(\mathbf{G})$. -/
def exceptionalNearSet {N P : ℕ} (γ : ℕ → ℝ) (β ε lbq ubq c : ℝ) (K : ℕ)
    (G : DisorderSpace N P) : Set (Fin N → Bool) :=
  exceptionalSetOf (energyNearLevelSet γ β ε) lbq ubq c K G

lemma exceptionalNearSet_def {N P : ℕ} (γ : ℕ → ℝ) (β ε lbq ubq c : ℝ) (K : ℕ)
    (G : DisorderSpace N P) :
    exceptionalNearSet γ β ε lbq ubq c K G = ⋃ k ∈ Finset.range K,
      exceptionalNearSliceSet γ β ε lbq ubq c ((k : ℝ) / (K : ℝ)) G := by rfl

@[simp, grind =] lemma mem_exceptionalNearSet_iff {N P : ℕ} {γ : ℕ → ℝ}
    {β ε lbq ubq c : ℝ} {K : ℕ} {G : DisorderSpace N P} {σ : Fin N → Bool} :
    σ ∈ exceptionalNearSet γ β ε lbq ubq c K G ↔ ∃ k ∈ Finset.range K,
      σ ∈ exceptionalNearSliceSet γ β ε lbq ubq c ((k : ℝ) / (K : ℝ)) G := by
  simp only [exceptionalNearSet_def, Set.mem_iUnion, exists_prop]

theorem exceptionalSliceSet_subset_energySuperLevelSet {N P : ℕ} (γ : ℕ → ℝ)
    (β' lbq ubq c τ : ℝ) (G : DisorderSpace N P) :
    exceptionalSliceSet γ β' lbq ubq c τ G ⊆ energySuperLevelSet γ β' G := fun _ h ↦ h.1

theorem exceptionalSet_subset_energySuperLevelSet {N P : ℕ} (γ : ℕ → ℝ)
    (β' lbq ubq c : ℝ) (K : ℕ) (G : DisorderSpace N P) :
    exceptionalSet γ β' lbq ubq c K G ⊆ energySuperLevelSet γ β' G := by
  intro σ hσ; obtain ⟨_, _, hk⟩ := mem_exceptionalSet_iff.mp hσ; exact hk.1

theorem exceptionalNearSliceSet_subset_energyNearLevelSet {N P : ℕ} (γ : ℕ → ℝ)
    (β ε lbq ubq c τ : ℝ) (G : DisorderSpace N P) :
    exceptionalNearSliceSet γ β ε lbq ubq c τ G ⊆ energyNearLevelSet γ β ε G := fun _ h ↦ h.1

theorem exceptionalNearSet_subset_energyNearLevelSet {N P : ℕ} (γ : ℕ → ℝ)
    (β ε lbq ubq c : ℝ) (K : ℕ) (G : DisorderSpace N P) :
    exceptionalNearSet γ β ε lbq ubq c K G ⊆ energyNearLevelSet γ β ε G := by
  intro σ hσ; obtain ⟨_, _, hk⟩ := mem_exceptionalNearSet_iff.mp hσ; exact hk.1

lemma measurableSet_mem_exceptionalSliceSetOf {N P : ℕ}
    (S : DisorderSpace N P → Set (Fin N → Bool))
    (hS : ∀ σ : Fin N → Bool, MeasurableSet {G : DisorderSpace N P | σ ∈ S G})
    (lbq ubq c τ : ℝ) (σ : Fin N → Bool) :
    MeasurableSet {G : DisorderSpace N P | σ ∈ exceptionalSliceSetOf S lbq ubq c τ G} := by
  have heq : {G | σ ∈ exceptionalSliceSetOf S lbq ubq c τ G} =
      {G | σ ∈ S G} ∩ {G | Real.exp (-c * (N : ℝ) / 2) ≤ (stdGaussian (DisorderSpace N P)).real
        {G' | ∃ σ' ∈ S (gaussianCorrInterp τ G G'), pSpinOverlap σ σ' ∈ Ioo lbq ubq}} := rfl
  rw [heq]
  exact (hS σ).inter (measurableSet_le measurable_const (measurable_measure_prodMk_left
    (measurableSet_prod_exists_overlap S hS (fun a b ↦ pSpinOverlap a b ∈ Ioo lbq ubq)
      τ σ)).ennreal_toReal)

lemma measurableSet_mem_exceptionalSetOf {N P : ℕ}
    (S : DisorderSpace N P → Set (Fin N → Bool))
    (hS : ∀ σ : Fin N → Bool, MeasurableSet {G : DisorderSpace N P | σ ∈ S G})
    (lbq ubq c : ℝ) (K : ℕ) (σ : Fin N → Bool) :
    MeasurableSet {G : DisorderSpace N P | σ ∈ exceptionalSetOf S lbq ubq c K G} := by
  have heq : {G | σ ∈ exceptionalSetOf S lbq ubq c K G} = ⋃ k ∈ Finset.range K,
      {G | σ ∈ exceptionalSliceSetOf S lbq ubq c ((k : ℝ) / (K : ℝ)) G} := by
    ext G; simp only [Set.mem_ofPred_eq, mem_exceptionalSetOf_iff, Set.mem_iUnion, exists_prop]
  rw [heq]
  exact Finset.measurableSet_biUnion _ fun k _ ↦
    measurableSet_mem_exceptionalSliceSetOf S hS lbq ubq c ((k : ℝ) / (K : ℝ)) σ

private lemma expected_gibbsMeasure_exceptionalSliceSetOf_le {N P : ℕ} (γ : ℕ → ℝ)
    (β : ℝ) (S : DisorderSpace N P → Set (Fin N → Bool))
    (hS : ∀ σ : Fin N → Bool, MeasurableSet {G : DisorderSpace N P | σ ∈ S G})
    {lbq ubq c τ : ℝ}
    (hogp :
      ∫ p : DisorderSpace N P × DisorderSpace N P, (gibbsMeasure γ β p.1).real
        {σ | ∃ σ' ∈ S (gaussianCorrInterp τ p.1 p.2), pSpinOverlap σ σ' ∈ Ioo lbq ubq}
        ∂((stdGaussian (DisorderSpace N P)).prod (stdGaussian (DisorderSpace N P))) ≤
        Real.exp (-c * (N : ℝ))) :
    ∫ G : DisorderSpace N P, (gibbsMeasure γ β G).real (exceptionalSliceSetOf S lbq ubq c τ G)
      ∂stdGaussian (DisorderSpace N P) ≤ Real.exp (-c * (N : ℝ) / 2) := by
  classical
  let γM := stdGaussian (DisorderSpace N P)
  let condP : (Fin N → Bool) → DisorderSpace N P → ℝ := fun σ G ↦
    γM.real {G' | ∃ σ' ∈ S (gaussianCorrInterp τ G G'), pSpinOverlap σ σ' ∈ Ioo lbq ubq}
  have hcond_int (σ : Fin N → Bool) :
      Integrable (fun G ↦ condP σ G * (gibbsMeasure γ β G).real {σ}) γM :=
    integrable_of_nonneg_le_one _ (((measurable_measure_prodMk_left
      (measurableSet_prod_exists_overlap S hS (fun a b ↦ pSpinOverlap a b ∈ Ioo lbq ubq)
        τ σ)).ennreal_toReal).mul (measurable_gibbsMeasure_singleton γ β σ))
      (fun _ ↦ mul_nonneg measureReal_nonneg measureReal_nonneg)
      (fun _ ↦ (mul_le_of_le_one_left measureReal_nonneg measureReal_le_one).trans
        measureReal_le_one)
  have hpt (G : DisorderSpace N P) :
      (gibbsMeasure γ β G).real (exceptionalSliceSetOf S lbq ubq c τ G) ≤
        Real.exp (c * (N : ℝ) / 2) *
          ∑ σ : Fin N → Bool, condP σ G * (gibbsMeasure γ β G).real {σ} := by
    have hsplit : (gibbsMeasure γ β G).real (exceptionalSliceSetOf S lbq ubq c τ G) =
        ∑ σ : Fin N → Bool,
          (if σ ∈ exceptionalSliceSetOf S lbq ubq c τ G then (1 : ℝ) else 0) *
            (gibbsMeasure γ β G).real {σ} := by
      rw [gibbsMeasure_real_apply, Finset.sum_div]
      exact Finset.sum_congr rfl fun σ _ ↦ by
        by_cases hmem : σ ∈ exceptionalSliceSetOf S lbq ubq c τ G <;>
          simp [hmem, gibbsMeasure_real_singleton]
    rw [hsplit, Finset.mul_sum]; refine Finset.sum_le_sum fun σ _ ↦ ?_
    rw [← mul_assoc]; refine mul_le_mul_of_nonneg_right ?_ measureReal_nonneg
    by_cases hmem : σ ∈ exceptionalSliceSetOf S lbq ubq c τ G
    · simp only [hmem, ↓reduceIte]
      have hexp_mul : Real.exp (c * (N : ℝ) / 2) * Real.exp (-c * (N : ℝ) / 2) = 1 := by
        rw [← Real.exp_add]; convert Real.exp_zero; ring
      exact hexp_mul.symm.le.trans (mul_le_mul_of_nonneg_left
        (mem_exceptionalSliceSetOf_iff.mp hmem).2 (Real.exp_pos _).le)
    · simp only [hmem, ↓reduceIte]; exact mul_nonneg (Real.exp_pos _).le measureReal_nonneg
  have hstep1 := integral_mono (integrable_gibbsMeasure_real_pred' γ β _
    (measurableSet_mem_exceptionalSliceSetOf S hS lbq ubq c τ))
    ((integrable_finsetSum _ fun σ _ ↦ hcond_int σ).const_mul _) hpt
  rw [integral_const_mul, integral_finsetSum _ fun σ _ ↦ hcond_int σ] at hstep1
  let A_set : (Fin N → Bool) → Set (DisorderSpace N P × DisorderSpace N P) := fun σ ↦
    {p | ∃ σ' ∈ S (gaussianCorrInterp τ p.1 p.2), pSpinOverlap σ σ' ∈ Ioo lbq ubq}
  have hA_meas (σ : Fin N → Bool) := measurableSet_prod_exists_overlap S hS
    (fun a b ↦ pSpinOverlap a b ∈ Ioo lbq ubq) τ σ
  have hterm_int (σ : Fin N → Bool) :
      Integrable ((A_set σ).indicator (fun p ↦ (gibbsMeasure γ β p.1).real {σ})) (γM.prod γM) :=
    integrable_of_nonneg_le_one _
      (((measurable_gibbsMeasure_singleton γ β σ).comp measurable_fst).indicator (hA_meas σ))
      (fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ measureReal_nonneg) _)
      (fun _ ↦ (Set.indicator_le_self' (fun _ _ ↦ measureReal_nonneg) _).trans measureReal_le_one)
  have hfubini (σ : Fin N → Bool) :
      ∫ G, condP σ G * (gibbsMeasure γ β G).real {σ} ∂γM =
        ∫ p, (A_set σ).indicator (fun p ↦ (gibbsMeasure γ β p.1).real {σ}) p ∂(γM.prod γM) := by
    rw [integral_prod _ (hterm_int σ)]
    refine integral_congr_ae (ae_of_all _ fun G ↦ ?_); dsimp only
    have hx : MeasurableSet {G' | (G, G') ∈ A_set σ} := measurable_prodMk_left (hA_meas σ)
    have hrew : (fun G' ↦ (A_set σ).indicator (fun p ↦ (gibbsMeasure γ β p.1).real {σ}) (G, G')) =
        ({G' | (G, G') ∈ A_set σ}).indicator (fun _ ↦ (gibbsMeasure γ β G).real {σ}) := by
      ext G'; simp [Set.indicator]
    rw [hrew, integral_indicator hx, setIntegral_const, smul_eq_mul]; rfl
  have hprod_sum :
      (∑ σ : Fin N → Bool,
        ∫ p, (A_set σ).indicator (fun p ↦ (gibbsMeasure γ β p.1).real {σ}) p ∂(γM.prod γM)) =
      ∫ p : DisorderSpace N P × DisorderSpace N P, (gibbsMeasure γ β p.1).real
        {σ | ∃ σ' ∈ S (gaussianCorrInterp τ p.1 p.2), pSpinOverlap σ σ' ∈ Ioo lbq ubq}
        ∂(γM.prod γM) := by
    rw [← integral_finsetSum _ fun σ _ ↦ hterm_int σ]
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    dsimp only; rw [gibbsMeasure_real_apply, Finset.sum_div]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    by_cases hp : p ∈ A_set σ
    · simp only [A_set, Set.mem_ofPred_eq] at hp
      rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp, gibbsMeasure_real_singleton]
    · simp only [A_set, Set.mem_ofPred_eq] at hp
      rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp, zero_div]
  simp_rw [hfubini] at hstep1; rw [hprod_sum] at hstep1
  have hexp_simp : Real.exp (c * (N : ℝ) / 2) * Real.exp (-c * (N : ℝ)) =
      Real.exp (-c * (N : ℝ) / 2) := by rw [← Real.exp_add]; congr 1; ring
  exact hstep1.trans ((mul_le_mul_of_nonneg_left hogp (Real.exp_pos _).le).trans_eq hexp_simp)

lemma expected_gibbsMeasure_exceptionalSetOf_le {N P : ℕ} (γ : ℕ → ℝ) (β : ℝ)
    (S : DisorderSpace N P → Set (Fin N → Bool))
    (hS : ∀ σ : Fin N → Bool, MeasurableSet {G : DisorderSpace N P | σ ∈ S G})
    {lbq ubq c : ℝ} (K : ℕ)
    (hogp : ∀ τ ∈ Icc (0 : ℝ) 1,
      ∫ p : DisorderSpace N P × DisorderSpace N P, (gibbsMeasure γ β p.1).real
        {σ | ∃ σ' ∈ S (gaussianCorrInterp τ p.1 p.2), pSpinOverlap σ σ' ∈ Ioo lbq ubq}
        ∂((stdGaussian (DisorderSpace N P)).prod (stdGaussian (DisorderSpace N P))) ≤
        Real.exp (-c * (N : ℝ))) :
    ∫ G : DisorderSpace N P, (gibbsMeasure γ β G).real (exceptionalSetOf S lbq ubq c K G)
      ∂stdGaussian (DisorderSpace N P) ≤ (K : ℝ) * Real.exp (-c * (N : ℝ) / 2) := by
  let γM := stdGaussian (DisorderSpace N P)
  have hint_k (k : ℕ) := integrable_gibbsMeasure_real_pred' γ β _
    (measurableSet_mem_exceptionalSliceSetOf S hS lbq ubq c ((k : ℝ) / (K : ℝ)))
  have hmono := integral_mono (integrable_gibbsMeasure_real_pred' γ β _
    (measurableSet_mem_exceptionalSetOf S hS lbq ubq c K))
    (integrable_finsetSum _ fun k _ ↦ hint_k k) fun G ↦ by
    rw [exceptionalSetOf_def]; exact measureReal_biUnion_finset_le (Finset.range K) _
  rw [integral_finsetSum _ fun k _ ↦ hint_k k] at hmono
  have hsum_le : ∑ k ∈ Finset.range K, ∫ G, (gibbsMeasure γ β G).real
      (exceptionalSliceSetOf S lbq ubq c ((k : ℝ) / (K : ℝ)) G) ∂γM ≤
      ∑ _k ∈ Finset.range K, Real.exp (-c * (N : ℝ) / 2) := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr (by rw [Finset.mem_range] at hk; omega)
    exact expected_gibbsMeasure_exceptionalSliceSetOf_le γ β S hS (hogp _ ⟨div_nonneg
      (Nat.cast_nonneg k) hKpos.le,
      (div_le_one hKpos).mpr (by exact_mod_cast (Finset.mem_range.mp hk).le)⟩)
  exact hmono.trans (hsum_le.trans_eq (by
    simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]))

lemma ogp_prod_integral_mono {N P : ℕ} (γ : ℕ → ℝ) (β θ lbq ubq c τ : ℝ)
    (S : DisorderSpace N P → Set (Fin N → Bool))
    (hS : ∀ σ : Fin N → Bool, MeasurableSet {G : DisorderSpace N P | σ ∈ S G})
    (hS_sub : ∀ G : DisorderSpace N P, S G ⊆ energySuperLevelSet γ θ G)
    (hogp :
      ∫ p : DisorderSpace N P × DisorderSpace N P, (gibbsMeasure γ β p.1).real
        {σ | ∃ σ' ∈ energySuperLevelSet γ θ (gaussianCorrInterp τ p.1 p.2),
          lbq ≤ pSpinOverlap σ σ' ∧ pSpinOverlap σ σ' ≤ ubq}
        ∂((stdGaussian (DisorderSpace N P)).prod (stdGaussian (DisorderSpace N P))) ≤
        Real.exp (-c * (N : ℝ))) :
    ∫ p : DisorderSpace N P × DisorderSpace N P, (gibbsMeasure γ β p.1).real
      {σ | ∃ σ' ∈ S (gaussianCorrInterp τ p.1 p.2), pSpinOverlap σ σ' ∈ Ioo lbq ubq}
      ∂((stdGaussian (DisorderSpace N P)).prod (stdGaussian (DisorderSpace N P))) ≤
      Real.exp (-c * (N : ℝ)) := by
  refine (integral_mono (integrable_gibbsMeasure_prod_overlap (N := N) (P := P) γ β τ S hS
      (fun a b ↦ pSpinOverlap a b ∈ Ioo lbq ubq))
    (integrable_gibbsMeasure_prod_overlap (N := N) (P := P) γ β τ
      (energySuperLevelSet γ θ) (measurableSet_mem_energySuperLevelSet γ θ)
      (fun a b ↦ lbq ≤ pSpinOverlap a b ∧ pSpinOverlap a b ≤ ubq))
    fun p ↦ measureReal_mono ?_ (measure_ne_top _ _)).trans hogp
  rintro σ ⟨σ', hσ', hov⟩; exact ⟨σ', hS_sub _ hσ', hov.1.le, hov.2.le⟩

/-- **Lemma 5.1 (`lem:almostall`, expected Gibbs mass)**: under the soft-OGP bound at $\tau \in
[0, 1]$, $\mathbb{E}\mu_{\beta, \mathbf{G}}(E_\tau(\mathbf{G})) \le e^{-cN/2}$. -/
theorem expected_gibbsMeasure_exceptionalSliceSet_le {N P : ℕ} {γ : ℕ → ℝ}
    (hγ : IsFiniteMixture P γ) {β ε β' lbq ubq c τ : ℝ}
    (hβ' : β' ∈ Icc ((1 - ε) * β) β)
    (hogp :
      ∫ p : DisorderSpace N P × DisorderSpace N P, (gibbsMeasure γ β p.1).real
        {σ | ∃ σ' ∈ energySuperLevelSet γ ((1 - ε) * β) (gaussianCorrInterp τ p.1 p.2),
          lbq ≤ pSpinOverlap σ σ' ∧ pSpinOverlap σ σ' ≤ ubq}
        ∂((stdGaussian (DisorderSpace N P)).prod (stdGaussian (DisorderSpace N P))) ≤
        Real.exp (-c * (N : ℝ))) :
    ∫ G : DisorderSpace N P,
      (gibbsMeasure γ β G).real (exceptionalSliceSet γ β' lbq ubq c τ G)
      ∂stdGaussian (DisorderSpace N P) ≤ Real.exp (-c * (N : ℝ) / 2) :=
  expected_gibbsMeasure_exceptionalSliceSetOf_le γ β (energySuperLevelSet γ β')
    (measurableSet_mem_energySuperLevelSet γ β')
    (ogp_prod_integral_mono γ β ((1 - ε) * β) lbq ubq c τ (energySuperLevelSet γ β')
      (measurableSet_mem_energySuperLevelSet γ β')
      (fun G ↦ energySuperLevelSet_anti hγ.covSeries_one_pos.le hβ'.1 G) hogp)

/-- **Lemma 5.1 (`lem:almostall`, $\tau = 1$ emptiness)**: for $N \ge 1$ and $c > 0$,
$E_{\tau=1}(\mathbf{G}) = \emptyset$ under the unplanted soft-OGP tail bound (Eq. 3.2). -/
theorem exceptionalSliceSet_one_eq_empty {N P : ℕ} (hN : 1 ≤ N) (γ : ℕ → ℝ) (β' lbq ubq : ℝ)
    {c : ℝ} (hc : 0 < c)
    (hunp : ∀ σ₀ : Fin N → Bool, (stdGaussian (DisorderSpace N P)).real
      {G' | ∃ σ' ∈ energySuperLevelSet γ β' G', lbq ≤ pSpinOverlap σ₀ σ'} ≤
      Real.exp (-c * (N : ℝ)))
    (G : DisorderSpace N P) :
    exceptionalSliceSet γ β' lbq ubq c 1 G = ∅ := by
  ext σ
  simp only [mem_exceptionalSliceSet_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro _ hle
  have hsub : {G' | ∃ σ' ∈ energySuperLevelSet γ β' (gaussianCorrInterp 1 G G'),
      pSpinOverlap σ σ' ∈ Ioo lbq ubq} ⊆
      {G' | ∃ σ' ∈ energySuperLevelSet γ β' G', lbq ≤ pSpinOverlap σ σ'} := by
    rintro G' ⟨σ', hσ', hov⟩; rw [gaussianCorrInterp_one] at hσ'; exact ⟨σ', hσ', hov.1.le⟩
  have hbd := (measureReal_mono hsub (measure_ne_top _ _)).trans (hunp σ)
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  linarith [Real.exp_lt_exp.mpr (by linarith [mul_pos hc hNpos] : -c * (N : ℝ) < -c * (N : ℝ) / 2)]

/-- **Lemma 5.1 (`lem:almostall`, full statement)**: for $\beta \in (\bar{\beta}_d, \beta_c)$,
every $\beta' \in [(1-\varepsilon)\beta, \beta]$, $\tau \in [0, 1]$, and $N \ge N_0 \ge 1$
satisfies $\mathbb{E}\mu_{\beta, \mathbf{G}}(E_\tau(\mathbf{G})) \le e^{-cN/2}$ and
$E_{\tau=1}(\mathbf{G}) = \emptyset$. -/
theorem exceptionalSliceSet_almostall {P : ℕ} {γ : ℕ → ℝ} (hγ : IsFiniteMixture P γ)
    {β : ℝ} (hβ_lo : upperDynThreshold γ < β) (hβ_hi : β < criticalInvTemp P γ) :
    ∃ ε ∈ Ioo (0 : ℝ) (1 / 2), ∃ c > 0, ∃ lbq ubq : ℝ,
      0 < lbq ∧ lbq < ubq ∧ ubq < 1 ∧ ∃ N₀ : ℕ, 1 ≤ N₀ ∧
        ∀ β' ∈ Icc ((1 - ε) * β) β, ∀ N : ℕ, N₀ ≤ N →
          (∀ τ ∈ Icc (0 : ℝ) 1,
            ∫ G : DisorderSpace N P,
              (gibbsMeasure γ β G).real (exceptionalSliceSet γ β' lbq ubq c τ G)
              ∂stdGaussian (DisorderSpace N P) ≤ Real.exp (-c * (N : ℝ) / 2)) ∧
          (∀ G : DisorderSpace N P, exceptionalSliceSet γ β' lbq ubq c 1 G = ∅) := by
  obtain ⟨ε, hε0, hε1, c, hc, lbq, ubq, hlbq0, hlbq_ubq, hubq1, N₀, hN₀, hτ_bd, hunp_bd⟩ :=
    soft_ogp_general hγ hβ_lo hβ_hi
  refine ⟨ε, ⟨hε0, hε1⟩, c, hc, lbq, ubq, hlbq0, hlbq_ubq, hubq1, N₀, hN₀,
    fun β' hβ' N hN ↦ ⟨fun τ hτ ↦ expected_gibbsMeasure_exceptionalSliceSet_le hγ hβ'
      (hτ_bd τ hτ N hN), fun G ↦ exceptionalSliceSet_one_eq_empty (hN₀.trans hN) γ β' lbq ubq
      hc (hunp_bd N hN β' hβ') G⟩⟩

/-- Union Gibbs-mass bound for $E(\mathbf{G}) = \bigcup_{k=0}^{K-1} E_{k/K}(\mathbf{G})$:
$\mathbb{E}\mu_{\beta, \mathbf{G}}(E(\mathbf{G})) \le K e^{-cN/2}$. -/
theorem expected_gibbsMeasure_exceptionalSet_le {N P : ℕ} {γ : ℕ → ℝ}
    (hγ : IsFiniteMixture P γ) {β ε β' lbq ubq c : ℝ}
    (hβ' : β' ∈ Icc ((1 - ε) * β) β) (K : ℕ)
    (hogp : ∀ τ ∈ Icc (0 : ℝ) 1,
      ∫ p : DisorderSpace N P × DisorderSpace N P, (gibbsMeasure γ β p.1).real
        {σ | ∃ σ' ∈ energySuperLevelSet γ ((1 - ε) * β) (gaussianCorrInterp τ p.1 p.2),
          lbq ≤ pSpinOverlap σ σ' ∧ pSpinOverlap σ σ' ≤ ubq}
        ∂((stdGaussian (DisorderSpace N P)).prod (stdGaussian (DisorderSpace N P))) ≤
        Real.exp (-c * (N : ℝ))) :
    ∫ G : DisorderSpace N P,
      (gibbsMeasure γ β G).real (exceptionalSet γ β' lbq ubq c K G)
      ∂stdGaussian (DisorderSpace N P) ≤ (K : ℝ) * Real.exp (-c * (N : ℝ) / 2) :=
  expected_gibbsMeasure_exceptionalSetOf_le γ β (energySuperLevelSet γ β')
    (measurableSet_mem_energySuperLevelSet γ β') K fun τ hτ ↦
    ogp_prod_integral_mono γ β ((1 - ε) * β) lbq ubq c τ (energySuperLevelSet γ β')
      (measurableSet_mem_energySuperLevelSet γ β')
      (fun G ↦ energySuperLevelSet_anti hγ.covSeries_one_pos.le hβ'.1 G) (hogp τ hτ)

/-- Exponential absorption for $M e^{-cN/2} \le e^{-(c/4) N}$ for all sufficiently large $N$. -/
theorem exists_exponential_absorb_const {c : ℝ} (hc : 0 < c) (M : ℝ) :
    ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      M * Real.exp (-c * (N : ℝ) / 2) ≤ Real.exp (-(c / 4) * (N : ℝ)) := by
  obtain ⟨N₀, hN₀, hbd⟩ := eventually_two_exp_absorb (a := c / 2) (b := c / 2) (c := c / 4)
    (half_pos hc) (half_pos hc) (by rw [min_self]; linarith) (A := max M 0) (B := 0)
    (le_max_right M 0) le_rfl
  refine ⟨N₀, hN₀, fun N hN ↦ ?_⟩
  have hle : M * Real.exp (-c * (N : ℝ) / 2) ≤
      max M 0 * Real.exp (-(c / 2) * (N : ℝ)) + 0 * Real.exp (-(c / 2) * (N : ℝ)) := by
    rw [zero_mul, add_zero, show -c * (N : ℝ) / 2 = -(c / 2) * (N : ℝ) by ring]
    exact mul_le_mul_of_nonneg_right (le_max_left M 0) (Real.exp_pos _).le
  exact hle.trans (hbd N hN)

/-- Exponentially small Gibbs mass $\mathbb{E}\mu_{\beta, \mathbf{G}}(E(\mathbf{G})) \le
e^{-(c/4) N}$ for all sufficiently large $N$. -/
theorem exists_exponential_gibbsMeasure_exceptionalSet_le {P : ℕ} {γ : ℕ → ℝ}
    (hγ : IsFiniteMixture P γ) {β ε β' lbq ubq c : ℝ} (hc : 0 < c)
    (hβ' : β' ∈ Icc ((1 - ε) * β) β) (K : ℕ) {N_ogp : ℕ} (hN_ogp : 1 ≤ N_ogp)
    (hogp : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ N : ℕ, N_ogp ≤ N →
      ∫ p : DisorderSpace N P × DisorderSpace N P, (gibbsMeasure γ β p.1).real
        {σ | ∃ σ' ∈ energySuperLevelSet γ ((1 - ε) * β) (gaussianCorrInterp τ p.1 p.2),
          lbq ≤ pSpinOverlap σ σ' ∧ pSpinOverlap σ σ' ≤ ubq}
        ∂((stdGaussian (DisorderSpace N P)).prod (stdGaussian (DisorderSpace N P))) ≤
        Real.exp (-c * (N : ℝ))) :
    ∃ N₀ : ℕ, N_ogp ≤ N₀ ∧ 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∫ G : DisorderSpace N P,
        (gibbsMeasure γ β G).real (exceptionalSet γ β' lbq ubq c K G)
        ∂stdGaussian (DisorderSpace N P) ≤ Real.exp (-(c / 4) * (N : ℝ)) := by
  obtain ⟨N₁, _, hN₁⟩ := exists_exponential_absorb_const hc (K : ℝ)
  refine ⟨max N_ogp N₁, le_max_left _ _, hN_ogp.trans (le_max_left _ _), fun N hN ↦ ?_⟩
  exact (expected_gibbsMeasure_exceptionalSet_le hγ hβ' K fun τ hτ ↦
    hogp τ hτ N ((le_max_left _ _).trans hN)).trans (hN₁ N ((le_max_right _ _).trans hN))

/-! ### 1-Lipschitz Hilbert-space radial projection -/

/-- Radial projection onto the closed ball of radius $R$ around $0$ in a real inner product
space. -/
def radialProj {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (R : ℝ) (x : E) : E :=
  if ‖x‖ ≤ R then x else (R / ‖x‖) • x

lemma radialProj_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (R : ℝ) (x : E) :
    radialProj R x = if ‖x‖ ≤ R then x else (R / ‖x‖) • x := by rfl

lemma radialProj_eq_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {R : ℝ} {x : E} (hx : ‖x‖ ≤ R) : radialProj R x = x := by
  simp [radialProj_def, hx]

theorem norm_radialProj_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {R : ℝ} (hR : 0 ≤ R) (x : E) : ‖radialProj R x‖ ≤ R := by
  rw [radialProj_def]
  split_ifs with hx
  · exact hx
  · have hx_pos : 0 < ‖x‖ := lt_of_le_of_lt hR (lt_of_not_ge hx)
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hR hx_pos.le),
      div_mul_cancel₀ _ hx_pos.ne']

private lemma norm_radialProj_sub_le_of_le_gt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {R : ℝ} (hR : 0 ≤ R) {x y : E} (hx : ‖x‖ ≤ R) (hy : R < ‖y‖) :
    ‖x - (R / ‖y‖) • y‖ ≤ ‖x - y‖ := by
  have hy_pos : 0 < ‖y‖ := lt_of_le_of_lt hR hy
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq_real, norm_sub_sq_real,
    real_inner_smul_right, norm_smul, Real.norm_of_nonneg (div_nonneg hR hy_pos.le),
    div_mul_cancel₀ _ hy_pos.ne']
  have hcs : ⟪x, y⟫ ≤ R * ‖y‖ :=
    (le_abs_self _).trans ((abs_real_inner_le_norm x y).trans
      (mul_le_mul_of_nonneg_right hx (norm_nonneg y)))
  have h1mr_pos : 0 < 1 - R / ‖y‖ := sub_pos.mpr ((div_lt_one hy_pos).mpr hy)
  have hdiff_eq : (‖x‖ ^ 2 - 2 * ⟪x, y⟫ + ‖y‖ ^ 2) -
      (‖x‖ ^ 2 - 2 * (R / ‖y‖ * ⟪x, y⟫) + R ^ 2) =
      (1 - R / ‖y‖) * ((‖y‖ ^ 2 + R * ‖y‖) - 2 * ⟪x, y⟫) := by
    field_simp [hy_pos.ne']
    ring
  have hinner_bd : 0 ≤ (‖y‖ ^ 2 + R * ‖y‖) - 2 * ⟪x, y⟫ := by nlinarith
  linarith [mul_nonneg h1mr_pos.le hinner_bd]

/-- For every $R \ge 0$, radial projection onto the closed ball of radius $R$ is $1$-Lipschitz. -/
theorem lipschitzWith_one_radialProj {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {R : ℝ} (hR : 0 ≤ R) : LipschitzWith 1 (radialProj (E := E) R) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simp only [NNReal.coe_one, one_mul, dist_eq_norm, radialProj_def]
  split_ifs with hx hy hy
  · exact le_rfl
  · exact norm_radialProj_sub_le_of_le_gt hR hx (lt_of_not_ge hy)
  · rw [norm_sub_rev, norm_sub_rev x y]
    exact norm_radialProj_sub_le_of_le_gt hR hy (lt_of_not_ge hx)
  · have hx_gt : R < ‖x‖ := lt_of_not_ge hx
    have hy_gt : R < ‖y‖ := lt_of_not_ge hy
    have hx_pos : 0 < ‖x‖ := lt_of_le_of_lt hR hx_gt
    have hy_pos : 0 < ‖y‖ := lt_of_le_of_lt hR hy_gt
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq_real, norm_sub_sq_real,
      norm_smul, norm_smul, Real.norm_of_nonneg (div_nonneg hR hx_pos.le),
      Real.norm_of_nonneg (div_nonneg hR hy_pos.le),
      div_mul_cancel₀ _ hx_pos.ne', div_mul_cancel₀ _ hy_pos.ne',
      real_inner_smul_left, real_inner_smul_right]
    have hcs : ⟪x, y⟫ ≤ ‖x‖ * ‖y‖ := (le_abs_self _).trans (abs_real_inner_le_norm x y)
    have hnonneg : 0 ≤ 1 - ⟪x, y⟫ / (‖x‖ * ‖y‖) :=
      sub_nonneg.mpr ((div_le_one (mul_pos hx_pos hy_pos)).mpr hcs)
    have hR2_le : R ^ 2 ≤ ‖x‖ * ‖y‖ :=
      (pow_two R).symm ▸ mul_le_mul hx_gt.le hy_gt.le hR hx_pos.le
    have hlhs : R ^ 2 - 2 * (R / ‖x‖ * (R / ‖y‖ * ⟪x, y⟫)) + R ^ 2 =
        2 * R ^ 2 * (1 - ⟪x, y⟫ / (‖x‖ * ‖y‖)) := by
      field_simp [hx_pos.ne', hy_pos.ne']
      ring
    have hrhs : ‖x‖ ^ 2 - 2 * ⟪x, y⟫ + ‖y‖ ^ 2 =
        (‖x‖ - ‖y‖) ^ 2 + 2 * (‖x‖ * ‖y‖) * (1 - ⟪x, y⟫ / (‖x‖ * ‖y‖)) := by
      field_simp [hx_pos.ne', hy_pos.ne']
      ring
    rw [hlhs, hrhs]
    nlinarith [sq_nonneg (‖x‖ - ‖y‖)]

end Papers.arxiv_2412_03511
