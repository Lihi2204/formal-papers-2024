module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukasz Stettner, "Stability of long run
   functionals with respect to stationary Markov controls", arXiv:2412.00587,
   https://arxiv.org/abs/2412.00587. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated
public import Papers.arxiv_2412_00587.Defs
public import Papers.arxiv_2412_00587.TotalVariation
public import Papers.arxiv_2412_00587.EmbeddedRenewal

import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.Probability.Process.PathLaw.Filtration

/-!
# Stability of Embedded Return Chains and Cycle-Sum Expectations

Formalizes the total-variation stability results for the embedded renewal chain and expected
cycle sums from Section 4 of Lukasz Stettner, *Stability of long run functionals with respect to
stationary Markov controls* (`arXiv:2412.00587`), under `(EC)`, `(ER)`, and `(m1)`:
* Finite-horizon path prefix laws `prefixProj k` converge in total variation under `(m1)`.
* Proposition 4: total-variation convergence `Π^{u_n}(x, ·) → Π^u(x, ·)` on `R`.
* Corollaries 3 and 4: `k`-step embedded return kernel convergence and
  total-variation convergence of embedded invariant measures `μ^{u_n} → μ^u`.
* Proposition 5: convergence of expected cycle sums and cycle lengths for `x ∈ R`,
  plus uniform-over-measurable-sets convergence for cycle-occupation indicator sums.

## Main declarations

* `Papers.arxiv_2412_00587.prefixProj`,
  `Papers.arxiv_2412_00587.measurable_prefixProj`,
  `Papers.arxiv_2412_00587.tendsto_prefixLaw_tvDist`: finite-prefix projection and stability
  of finite-dimensional path laws under `(m1)`.
* `Papers.arxiv_2412_00587.tendsto_embeddedReturnMeasure_tvDist`,
  `Papers.arxiv_2412_00587.tendsto_iter_embeddedReturnKernel_tvDist`,
  `Papers.arxiv_2412_00587.tendsto_embeddedInvariantMeasure_tvDist`: Proposition 4, Corollary 3,
  and Corollary 4.
* `Papers.arxiv_2412_00587.tendsto_cycleSum_integral`,
  `Papers.arxiv_2412_00587.abs_cycleSum_indicator_sub_le`,
  `Papers.arxiv_2412_00587.tendsto_cycleSum_iSup_abs_indicator`,
  `Papers.arxiv_2412_00587.tendsto_cycleLength_integral`: Proposition 5 and its uniform
  indicator-sum and cycle-length specializations.

## Source correspondence

`main.tex` (`arXiv:2412.00587`), Section 4 (lines 414–470):
* Lines 414–434 (`Proposition 4`): `tendsto_embeddedReturnMeasure_tvDist`.
* Lines 439–452 (`Corollaries 3–4`): `tendsto_iter_embeddedReturnKernel_tvDist`,
  `tendsto_embeddedInvariantMeasure_tvDist`.
* Lines 455–470 (`Proposition 5`): `tendsto_cycleSum_integral`,
  `abs_cycleSum_indicator_sub_le`, `tendsto_cycleSum_iSup_abs_indicator`,
  `tendsto_cycleLength_integral`.

## Formalization Notes

In Proposition 5 (`main.tex` lines 455–459), condition `(EC)` bounds second moments
of return times `τ_R` only for initial states `x ∈ R` (rather than arbitrary `x ∈ E`), so
Proposition 5 (`tendsto_cycleSum_integral`, `tendsto_cycleSum_iSup_abs_indicator`, and
`tendsto_cycleLength_integral`) is stated for `x ∈ R`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2412_00587

/-! ### Proposition 4, Corollary 3, and Corollary 4 (`main.tex` lines 414–452) -/

section EmbeddedTVStability

variable {E U : Type*} [MeasurableSpace E] [MeasurableSpace U]

private lemma compProd_real_apply {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [IsProbabilityMeasure μ] (κ : Kernel α β) [IsMarkovKernel κ]
    {s : Set (α × β)} (hs : MeasurableSet s) :
    (μ ⊗ₘ κ).real s = ∫ a, (κ a).real (Prod.mk a ⁻¹' s) ∂μ := by
  rw [Measure.real, Measure.compProd_apply hs]
  have hint_eq : ∫⁻ a, κ a (Prod.mk a ⁻¹' s) ∂μ =
      ∫⁻ a, ENNReal.ofReal ((κ a).real (Prod.mk a ⁻¹' s)) ∂μ :=
    lintegral_congr fun a ↦ by rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [hint_eq]
  have hmeas : Measurable (fun a : α ↦ (κ a).real (Prod.mk a ⁻¹' s)) :=
    (Kernel.measurable_kernel_prodMk_left hs).ennreal_toReal
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ measureReal_nonneg)
    hmeas.aestronglyMeasurable]

private lemma half_tvDist_compProd_comap_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace.CountablyGenerated β]
    (μ₁ μ₂ : Measure α) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (η₁ η₂ : Kernel β β) [IsMarkovKernel η₁] [IsMarkovKernel η₂]
    {f : α → β} (hf : Measurable f) :
    tvDist (μ₁ ⊗ₘ η₁.comap f hf) (μ₂ ⊗ₘ η₂.comap f hf) / 2 ≤
      (∫ a, tvDist (η₁ (f a)) (η₂ (f a)) / 2 ∂μ₂) + tvDist μ₁ μ₂ / 2 := by
  rw [tvDist_eq_two_mul_iSup_abs_probReal, mul_div_cancel_left₀ _ two_ne_zero]
  refine ciSup_le fun s ↦ ?_
  rw [compProd_real_apply μ₁ (η₁.comap f hf) s.2, compProd_real_apply μ₂ (η₂.comap f hf) s.2]
  let g₁ : α → ℝ := fun a ↦ (η₁ (f a)).real (Prod.mk a ⁻¹' s.1)
  let g₂ : α → ℝ := fun a ↦ (η₂ (f a)).real (Prod.mk a ⁻¹' s.1)
  have hg₁_m : Measurable g₁ :=
    (Kernel.measurable_kernel_prodMk_left (κ := η₁.comap f hf) s.2).ennreal_toReal
  have hg₂_m : Measurable g₂ :=
    (Kernel.measurable_kernel_prodMk_left (κ := η₂.comap f hf) s.2).ennreal_toReal
  have hg₁_int : Integrable g₁ μ₂ :=
    Integrable.of_bound hg₁_m.aestronglyMeasurable 1
      (Eventually.of_forall fun a ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  have hg₂_int : Integrable g₂ μ₂ :=
    Integrable.of_bound hg₂_m.aestronglyMeasurable 1
      (Eventually.of_forall fun a ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
  have htv_m : Measurable (fun a : α ↦ tvDist (η₁ (f a)) (η₂ (f a)) / 2) :=
    ((measurable_tvDist_kernel η₁ η₂).comp hf).div_const 2
  have htv_int : Integrable (fun a : α ↦ tvDist (η₁ (f a)) (η₂ (f a)) / 2) μ₂ :=
    Integrable.of_bound htv_m.aestronglyMeasurable 1
      (Eventually.of_forall fun a ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg tvDist_nonneg zero_le_two)]
        have h2 : tvDist (η₁ (f a)) (η₂ (f a)) ≤ 2 :=
          tvDist_le_add.trans_eq (by norm_num [Measure.real, measure_univ])
        linarith)
  have h1 : |∫ a, g₁ a ∂μ₁ - ∫ a, g₁ a ∂μ₂| ≤ tvDist μ₁ μ₂ / 2 := by
    have h := abs_integral_sub_integral_le_of_mem_Icc μ₁ μ₂ hg₁_m zero_le_one
      fun a ↦ ⟨measureReal_nonneg, measureReal_le_one⟩
    simpa using h
  have h2 : |∫ a, g₁ a ∂μ₂ - ∫ a, g₂ a ∂μ₂| ≤ ∫ a, tvDist (η₁ (f a)) (η₂ (f a)) / 2 ∂μ₂ := by
    rw [← integral_sub hg₁_int hg₂_int]
    refine abs_integral_le_integral_abs.trans
      (integral_mono (hg₁_int.sub hg₂_int).abs htv_int fun a ↦ ?_)
    rw [tvDist_eq_two_mul_iSup_abs_probReal, mul_div_cancel_left₀ _ two_ne_zero]
    have hbdd : BddAbove (Set.range fun B : {B : Set β // MeasurableSet B} ↦
        |(η₁ (f a)).real B.1 - (η₂ (f a)).real B.1|) := ⟨1, fun _ ⟨B, hB⟩ ↦ hB ▸ abs_sub_le_iff.mpr
      ⟨by linarith [measureReal_le_one (μ := η₁ (f a)) (s := B.1),
            measureReal_nonneg (μ := η₂ (f a)) (s := B.1)],
       by linarith [measureReal_le_one (μ := η₂ (f a)) (s := B.1),
            measureReal_nonneg (μ := η₁ (f a)) (s := B.1)]⟩⟩
    exact le_ciSup hbdd ⟨Prod.mk a ⁻¹' s.1, s.2.preimage measurable_prodMk_left⟩
  have htri : |∫ a, g₁ a ∂μ₁ - ∫ a, g₂ a ∂μ₂| ≤
      |∫ a, g₁ a ∂μ₁ - ∫ a, g₁ a ∂μ₂| + |∫ a, g₁ a ∂μ₂ - ∫ a, g₂ a ∂μ₂| := by
    have hrew : ∫ a, g₁ a ∂μ₁ - ∫ a, g₂ a ∂μ₂ =
        (∫ a, g₁ a ∂μ₁ - ∫ a, g₁ a ∂μ₂) + (∫ a, g₁ a ∂μ₂ - ∫ a, g₂ a ∂μ₂) := by ring
    rw [hrew]
    exact abs_add_le _ _
  change |∫ a, g₁ a ∂μ₁ - ∫ a, g₂ a ∂μ₂| ≤ _
  linarith

private lemma tvDist_map_measurableEquiv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (e : α ≃ᵐ β) :
    tvDist (μ.map e) (ν.map e) = tvDist μ ν := by
  rw [tvDist_eq_two_mul_iSup_abs_probReal, tvDist_eq_two_mul_iSup_abs_probReal]
  congr 1
  have hbdd1 : BddAbove (Set.range fun B : {B : Set β // MeasurableSet B} ↦
      |(μ.map e).real B.1 - (ν.map e).real B.1|) := ⟨1, fun _ ⟨B, hB⟩ ↦ hB ▸ abs_sub_le_iff.mpr
    ⟨by linarith [measureReal_le_one (μ := μ.map e) (s := B.1),
          measureReal_nonneg (μ := ν.map e) (s := B.1)],
     by linarith [measureReal_le_one (μ := ν.map e) (s := B.1),
          measureReal_nonneg (μ := μ.map e) (s := B.1)]⟩⟩
  have hbdd2 : BddAbove (Set.range fun A : {A : Set α // MeasurableSet A} ↦
      |μ.real A.1 - ν.real A.1|) := ⟨1, fun _ ⟨A, hA⟩ ↦ hA ▸ abs_sub_le_iff.mpr
    ⟨by linarith [measureReal_le_one (μ := μ) (s := A.1), measureReal_nonneg (μ := ν) (s := A.1)],
     by linarith [measureReal_le_one (μ := ν) (s := A.1), measureReal_nonneg (μ := μ) (s := A.1)]⟩⟩
  refine le_antisymm (ciSup_le fun B ↦ ?_) (ciSup_le fun A ↦ ?_)
  · rw [map_measureReal_apply e.measurable B.2, map_measureReal_apply e.measurable B.2]
    exact le_ciSup hbdd2 ⟨e ⁻¹' B.1, B.2.preimage e.measurable⟩
  · have hA_eq : A.1 = e ⁻¹' (e '' A.1) := (e.preimage_image A.1).symm
    have hB_m : MeasurableSet (e '' A.1) := e.measurableSet_image.mpr A.2
    have hle := le_ciSup hbdd1 ⟨e '' A.1, hB_m⟩
    rwa [map_measureReal_apply e.measurable hB_m, map_measureReal_apply e.measurable hB_m,
      ← hA_eq] at hle

/-- Restriction of a path `ω : ℕ → E` to its first `k + 1` coordinates `0, …, k`. -/
def prefixProj (k : ℕ) (ω : ℕ → E) : Fin (k + 1) → E := fun i ↦ ω i.1

omit [MeasurableSpace E] in
theorem prefixProj_def (k : ℕ) :
    prefixProj (E := E) k = fun ω (i : Fin (k + 1)) ↦ ω i.1 := by
  rfl

omit [MeasurableSpace E] in
@[simp]
theorem prefixProj_apply (k : ℕ) (ω : ℕ → E) (i : Fin (k + 1)) :
    prefixProj k ω i = ω i.1 := by
  rfl

/-- Coordinate prefix projection `prefixProj k : (ℕ → E) → (Fin (k + 1) → E)` is measurable. -/
theorem measurable_prefixProj (k : ℕ) : Measurable (prefixProj (E := E) k) := by
  rw [prefixProj_def]
  exact measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.1

/-- Under `(m1)`, the finite-dimensional prefix path laws `(P_x^{u_n}).map (prefixProj k)`
converge in total variation to `(P_x^u).map (prefixProj k)` for every `k : ℕ` and `x : E`. -/
theorem tendsto_prefixLaw_tvDist [MeasurableSpace.CountablyGenerated E]
    (P : Kernel (E × U) E) [IsMarkovKernel P]
    (u_n : ℕ → E → U) (hu_n : ∀ n, Measurable (u_n n)) (u : E → U) (hu : Measurable u)
    (hconv : ControlKernelConverges P u_n hu_n u hu) (k : ℕ) (x : E) :
    Tendsto
      (fun n ↦ tvDist ((controlledChainLaw P (u_n n) (hu_n n) x).map (prefixProj k))
        ((controlledChainLaw P u hu x).map (prefixProj k)) / 2)
      atTop (𝓝 0) := by
  induction k with
  | zero =>
    have hconst : ∀ (v : E → U) (hv : Measurable v),
        (controlledChainLaw P v hv x).map (prefixProj 0) =
          (Measure.dirac x).map (fun y : E ↦ fun _ : Fin 1 ↦ y) := by
      intro v hv
      have hm_c : Measurable (fun y : E ↦ fun _ : Fin 1 ↦ y) :=
        measurable_pi_iff.mpr fun _ ↦ measurable_id
      have hcomp : prefixProj (E := E) 0 =
          (fun y : E ↦ fun _ : Fin 1 ↦ y) ∘ (fun ω : ℕ → E ↦ ω 0) :=
        funext fun ω ↦ funext fun i ↦ by fin_cases i; exact prefixProj_apply 0 ω 0
      rw [hcomp, ← Measure.map_map hm_c (measurable_pi_apply 0),
        controlledChainLaw_def, markovChainLaw_map_eval_zero]
    simp [hconst]
  | succ k ih =>
    let e : (Fin (k + 2) → E) ≃ᵐ (Fin (k + 1) → E) × E :=
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 2) ↦ E) (Fin.last (k + 1))).trans
        (MeasurableEquiv.prodComm)
    have hmap_e : ∀ (v : E → U) (hv : Measurable v),
        ((controlledChainLaw P v hv x).map (prefixProj (k + 1))).map e =
          ((controlledChainLaw P v hv x).map (prefixProj k)) ⊗ₘ
            (controlledKernel P v hv).comap (fun w : Fin (k + 1) → E ↦ w (Fin.last k))
              (measurable_pi_apply _) := by
      intro v hv
      have hcomp : e ∘ prefixProj (E := E) (k + 1) =
          fun ω : ℕ → E ↦ (prefixProj k ω, ω (k + 1)) := by
        ext ω
        · change (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 2) ↦ E)
            (Fin.last (k + 1)) (prefixProj (k + 1) ω)).2 _ = prefixProj k ω _
          simp [Fin.init, prefixProj_apply]
        · change (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 2) ↦ E)
            (Fin.last (k + 1)) (prefixProj (k + 1) ω)).1 = ω (k + 1)
          simp [prefixProj_apply]
      rw [Measure.map_map e.measurable (measurable_prefixProj (k + 1)), hcomp,
        controlledChainLaw_def]
      have hcomp' : (fun ω : ℕ → E ↦ (prefixProj k ω, ω (k + 1))) =
          fun x : ℕ → E ↦ ((fun i : Fin (k + 1) ↦ x i.1), x (k + 1)) := by
        ext ω i <;> simp [prefixProj_apply]
      have hpref' : prefixProj (E := E) k = fun x : ℕ → E ↦ fun i : Fin (k + 1) ↦ x i.1 :=
        prefixProj_def k
      rw [hcomp', hpref']
      exact markovChainLaw_map_prefix_succ_eq_compProd (Measure.dirac x) (controlledKernel P v hv) k
    have htv_eq : ∀ n,
        tvDist ((controlledChainLaw P (u_n n) (hu_n n) x).map (prefixProj (k + 1)))
          ((controlledChainLaw P u hu x).map (prefixProj (k + 1))) / 2 =
        tvDist (((controlledChainLaw P (u_n n) (hu_n n) x).map (prefixProj k)) ⊗ₘ
            (controlledKernel P (u_n n) (hu_n n)).comap
              (fun w : Fin (k + 1) → E ↦ w (Fin.last k)) (measurable_pi_apply _))
          (((controlledChainLaw P u hu x).map (prefixProj k)) ⊗ₘ
            (controlledKernel P u hu).comap
              (fun w : Fin (k + 1) → E ↦ w (Fin.last k)) (measurable_pi_apply _)) / 2 := by
      intro n
      rw [← tvDist_map_measurableEquiv _ _ e, hmap_e (u_n n) (hu_n n), hmap_e u hu]
    simp_rw [htv_eq]
    have hdom : Tendsto (fun n ↦ ∫ w : Fin (k + 1) → E,
        tvDist (controlledKernel P (u_n n) (hu_n n) (w (Fin.last k)))
          (controlledKernel P u hu (w (Fin.last k))) / 2
          ∂((controlledChainLaw P u hu x).map (prefixProj k))) atTop (𝓝 0) := by
      have h0 : (∫ _ : Fin (k + 1) → E, (0 : ℝ)
          ∂((controlledChainLaw P u hu x).map (prefixProj k))) = 0 := integral_zero _ _
      rw [← h0]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun n ↦ (((measurable_tvDist_kernel _ _).comp (measurable_pi_apply (Fin.last k))).div_const
          2).aestronglyMeasurable)
        (integrable_const 1)
        (fun n ↦ Eventually.of_forall fun w ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg tvDist_nonneg zero_le_two)]
          have h2 : tvDist (controlledKernel P (u_n n) (hu_n n) (w (Fin.last k)))
              (controlledKernel P u hu (w (Fin.last k))) ≤ 2 :=
            tvDist_le_add.trans_eq (by norm_num [Measure.real, measure_univ])
          linarith)
        (Eventually.of_forall fun w ↦ (controlKernelConverges_iff.mp hconv) (w (Fin.last k)))
    have hmaj : Tendsto (fun n ↦
        (∫ w : Fin (k + 1) → E,
          tvDist (controlledKernel P (u_n n) (hu_n n) (w (Fin.last k)))
            (controlledKernel P u hu (w (Fin.last k))) / 2
            ∂((controlledChainLaw P u hu x).map (prefixProj k))) +
        tvDist ((controlledChainLaw P (u_n n) (hu_n n) x).map (prefixProj k))
          ((controlledChainLaw P u hu x).map (prefixProj k)) / 2) atTop (𝓝 0) := by
      simpa using hdom.add ih
    refine squeeze_zero (fun _ ↦ div_nonneg tvDist_nonneg zero_le_two) (fun n ↦ ?_) hmaj
    exact half_tvDist_compProd_comap_le _ _ _ _ (measurable_pi_apply (Fin.last k))

private lemma abs_embeddedReturnMeasure_real_sub_le (P : Kernel (E × U) E) [IsMarkovKernel P]
    {R R₁ : Set E} (hR : MeasurableSet R) (hR₁ : MeasurableSet R₁)
    {M₂ : ℝ} (hEC : EmbeddedCycleBound P R R₁ M₂)
    (v₁ : E → U) (hv₁ : Measurable v₁) (v₂ : E → U) (hv₂ : Measurable v₂)
    (x : R) {B : Set R} (hB : MeasurableSet B) {N : ℕ} (hN : 1 ≤ N) :
    |(embeddedReturnMeasure P R R₁ v₁ hv₁ x).real B -
      (embeddedReturnMeasure P R R₁ v₂ hv₂ x).real B| ≤
      2 * (M₂ / (N : ℝ)) +
        tvDist ((controlledChainLaw P v₁ hv₁ x.1).map (prefixProj N))
          ((controlledChainLaw P v₂ hv₂ x.1).map (prefixProj N)) / 2 := by
  have hB_E : MeasurableSet (Subtype.val '' B) :=
    (MeasurableEmbedding.subtype_coe hR).measurableSet_image.mpr hB
  let E_lt : Set (ℕ → E) :=
    {ω : ℕ → E | returnTimeAfterExit R R₁ ω < (N : ℕ∞)} ∩
      {ω : ℕ → E | ω (returnTimeAfterExit R R₁ ω).toNat ∈ Subtype.val '' B}
  let E_ge : Set (ℕ → E) :=
    {ω : ℕ → E | (N : ℕ∞) ≤ returnTimeAfterExit R R₁ ω} ∩
      ({ω : ℕ → E | returnTimeAfterExit R R₁ ω ≠ ⊤} ∩
        {ω : ℕ → E | ω (returnTimeAfterExit R R₁ ω).toNat ∈ Subtype.val '' B})
  have hE_lt_piLE : MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ E) N] E_lt := by
    have heq : E_lt = ⋃ m ∈ Finset.range N,
        ({ω : ℕ → E | returnTimeAfterExit R R₁ ω = (m : ℕ∞)} ∩
          {ω : ℕ → E | ω m ∈ Subtype.val '' B}) := by
      ext ω
      simp only [E_lt, mem_inter_iff, mem_ofPred_eq, Finset.mem_range, mem_iUnion]
      constructor
      · rintro ⟨hlt, hmem⟩
        have htop : returnTimeAfterExit R R₁ ω ≠ ⊤ := fun h ↦ by simp [h] at hlt
        lift returnTimeAfterExit R R₁ ω to ℕ using htop with m hm
        rw [ENat.toNat_natCast] at hmem
        exact ⟨m, Nat.cast_lt.mp hlt, rfl, hmem⟩
      · rintro ⟨m, hm_lt, hm, hmem⟩
        rw [hm, ENat.toNat_natCast]
        exact ⟨Nat.cast_lt.mpr hm_lt, hmem⟩
    rw [heq]
    refine Finset.measurableSet_biUnion _ fun m hm ↦ ?_
    have hm_le : m ≤ N := le_of_lt (Finset.mem_range.mp hm)
    have h1 : MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ E) N]
        {ω : ℕ → E | returnTimeAfterExit R R₁ ω = (m : ℕ∞)} :=
      (Filtration.piLE (X := fun _ : ℕ ↦ E)).mono hm_le _
        ((isStoppingTime_returnTimeAfterExit hR hR₁).measurableSet_eq_of_countable m)
    have h2 : MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ E) N]
        {ω : ℕ → E | ω m ∈ Subtype.val '' B} :=
      (Filtration.piLE (X := fun _ : ℕ ↦ E)).mono hm_le _
        (Filtration.adapted_piLE m hB_E)
    exact h1.inter h2
  have hE_lt_m : MeasurableSet E_lt :=
    (Filtration.piLE (X := fun _ : ℕ ↦ E)).le N _ hE_lt_piLE
  have hE_ge_m : MeasurableSet E_ge := by
    have h1 : MeasurableSet {ω : ℕ → E | (N : ℕ∞) ≤ returnTimeAfterExit R R₁ ω} :=
      (measurable_returnTimeAfterExit hR hR₁) (t := Set.Ici (N : ℕ∞)) trivial
    have h2 : MeasurableSet {ω : ℕ → E | returnTimeAfterExit R R₁ ω ≠ ⊤} :=
      ((measurableSet_singleton ⊤).preimage (measurable_returnTimeAfterExit hR hR₁)).compl
    have h3 : MeasurableSet {ω : ℕ → E | ω (returnTimeAfterExit R R₁ ω).toNat ∈ Subtype.val '' B} :=
      (measurable_eval_returnTimeAfterExit hR hR₁) hB_E
    exact h1.inter (h2.inter h3)
  have hdecomp : ∀ (v : E → U) (hv : Measurable v),
      (embeddedReturnMeasure P R R₁ v hv x).real B =
        (controlledChainLaw P v hv x.1).real E_lt + (controlledChainLaw P v hv x.1).real E_ge := by
    intro v hv
    rw [embeddedReturnMeasure_def, Measure.real,
      Measure.comap_apply Subtype.val Subtype.val_injective
        (fun _ hs ↦ (MeasurableEmbedding.subtype_coe hR).measurableSet_image.mpr hs) _ hB,
      Measure.map_apply (measurable_eval_returnTimeAfterExit hR hR₁) hB_E,
      Measure.restrict_apply ((measurable_eval_returnTimeAfterExit hR hR₁) hB_E)]
    have hunion : (fun ω : ℕ → E ↦ ω (returnTimeAfterExit R R₁ ω).toNat) ⁻¹' (Subtype.val '' B) ∩
        {ω : ℕ → E | returnTimeAfterExit R R₁ ω ≠ ⊤} = E_lt ∪ E_ge := by
      ext ω
      simp only [E_lt, E_ge, mem_inter_iff, mem_preimage, mem_ofPred_eq, mem_union]
      constructor
      · rintro ⟨hmem, hfin⟩
        rcases lt_or_ge (returnTimeAfterExit R R₁ ω) (N : ℕ∞) with hlt | hge
        · exact Or.inl ⟨hlt, hmem⟩
        · exact Or.inr ⟨hge, hfin, hmem⟩
      · rintro (⟨hlt, hmem⟩ | ⟨_, hfin, hmem⟩)
        · exact ⟨hmem, fun h ↦ by simp [h] at hlt⟩
        · exact ⟨hmem, hfin⟩
    have hdisj : Disjoint E_lt E_ge := by
      rw [Set.disjoint_left]
      intro ω h1 h2
      have h1' : returnTimeAfterExit R R₁ ω < (N : ℕ∞) := h1.1
      have h2' : (N : ℕ∞) ≤ returnTimeAfterExit R R₁ ω := h2.1
      exact not_lt_of_ge h2' h1'
    rw [hunion, measure_union hdisj hE_ge_m,
      ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
    rfl
  have hge_bound : ∀ (v : E → U) (hv : Measurable v),
      0 ≤ (controlledChainLaw P v hv x.1).real E_ge ∧
        (controlledChainLaw P v hv x.1).real E_ge ≤ M₂ / (N : ℝ) := by
    intro v hv
    refine ⟨measureReal_nonneg, ?_⟩
    exact (measureReal_mono Set.inter_subset_left).trans
      (probReal_returnTimeAfterExit_ge_le P hR hR₁ hEC v hv x.2 hN)
  have hlt_bound :
      |(controlledChainLaw P v₁ hv₁ x.1).real E_lt -
        (controlledChainLaw P v₂ hv₂ x.1).real E_lt| ≤
        tvDist ((controlledChainLaw P v₁ hv₁ x.1).map (prefixProj N))
          ((controlledChainLaw P v₂ hv₂ x.1).map (prefixProj N)) / 2 := by
    rw [Filtration.piLE_eq_comap_prefix] at hE_lt_piLE
    obtain ⟨S, hS, hS_eq⟩ := hE_lt_piLE
    have hE_eq : E_lt = (prefixProj N) ⁻¹' S := by
      rw [← hS_eq, prefixProj_def]
    rw [hE_eq, ← map_measureReal_apply (measurable_prefixProj N) hS,
      ← map_measureReal_apply (measurable_prefixProj N) hS]
    let μ₁' := (controlledChainLaw P v₁ hv₁ x.1).map (prefixProj N)
    let μ₂' := (controlledChainLaw P v₂ hv₂ x.1).map (prefixProj N)
    have h := tvDist_eq_two_mul_iSup_abs_probReal μ₁' μ₂'
    have hbdd : BddAbove (Set.range fun A : {A : Set (Fin (N + 1) → E) // MeasurableSet A} ↦
        |μ₁'.real A.1 - μ₂'.real A.1|) :=
      ⟨1, fun _ ⟨A, hA⟩ ↦ hA ▸ abs_sub_le_iff.mpr
        ⟨by linarith [measureReal_le_one (μ := μ₁') (s := A.1),
              measureReal_nonneg (μ := μ₂') (s := A.1)],
         by linarith [measureReal_le_one (μ := μ₂') (s := A.1),
              measureReal_nonneg (μ := μ₁') (s := A.1)]⟩⟩
    have hsup : |μ₁'.real S - μ₂'.real S| ≤
        ⨆ A : {A : Set (Fin (N + 1) → E) // MeasurableSet A}, |μ₁'.real A.1 - μ₂'.real A.1| :=
      le_ciSup hbdd ⟨S, hS⟩
    linarith
  rw [hdecomp v₁ hv₁, hdecomp v₂ hv₂]
  obtain ⟨hge1_0, hge1_le⟩ := hge_bound v₁ hv₁
  obtain ⟨hge2_0, hge2_le⟩ := hge_bound v₂ hv₂
  rw [abs_le] at hlt_bound ⊢
  constructor <;> linarith

/-- **Proposition 4** (`main.tex` lines 414–434): under `(EC)` and `(m1)`, the
embedded return transition measures converge in total variation for every `x ∈ R`. -/
theorem tendsto_embeddedReturnMeasure_tvDist [MeasurableSpace.CountablyGenerated E]
    (P : Kernel (E × U) E) [IsMarkovKernel P]
    {R R₁ : Set E} (hR : MeasurableSet R) (hR₁ : MeasurableSet R₁) (hsub : R ⊆ R₁)
    {M₂ : ℝ} (hEC : EmbeddedCycleBound P R R₁ M₂)
    (u_n : ℕ → E → U) (hu_n : ∀ n, Measurable (u_n n)) (u : E → U) (hu : Measurable u)
    (hconv : ControlKernelConverges P u_n hu_n u hu) (x : R) :
    Tendsto
      (fun n ↦ tvDist (embeddedReturnMeasure P R R₁ (u_n n) (hu_n n) x)
        (embeddedReturnMeasure P R R₁ u hu x) / 2)
      atTop (𝓝 0) := by
  let _ : ∀ n, IsProbabilityMeasure (embeddedReturnMeasure P R R₁ (u_n n) (hu_n n) x) :=
    fun n ↦ by
      rw [← embeddedReturnKernel_apply P R R₁ hR hR₁ (u_n n) (hu_n n) x]
      exact (isMarkovKernel_embeddedReturnKernel P R R₁ hR hR₁ hsub (u_n n) (hu_n n)
        hEC).isProbabilityMeasure x
  let _ : IsProbabilityMeasure (embeddedReturnMeasure P R R₁ u hu x) := by
    rw [← embeddedReturnKernel_apply P R R₁ hR hR₁ u hu x]
    exact (isMarkovKernel_embeddedReturnKernel P R R₁ hR hR₁ hsub u hu hEC).isProbabilityMeasure x
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N0, hN0⟩ := exists_nat_gt (4 * M₂ / ε)
  let N := max N0 1
  have hN : 1 ≤ N := le_max_right N0 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have hM2_pos : 0 < M₂ := (embeddedCycleBound_iff.mp hEC).1
  have htail_lt : 2 * (M₂ / (N : ℝ)) < ε / 2 := by
    have hlt : 4 * M₂ / ε < (N : ℝ) :=
      lt_of_lt_of_le hN0 (Nat.cast_le.mpr (le_max_left N0 1))
    have h1 : 4 * M₂ < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hlt
    rw [← mul_div_assoc, div_lt_div_iff₀ hN_pos zero_lt_two]
    linarith
  have hpref := tendsto_prefixLaw_tvDist P u_n hu_n u hu hconv N x.1
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hpref) (ε / 2) (div_pos hε zero_lt_two)
  refine ⟨K, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg tvDist_nonneg zero_le_two)]
  have hpref_n : tvDist ((controlledChainLaw P (u_n n) (hu_n n) x.1).map (prefixProj N))
      ((controlledChainLaw P u hu x.1).map (prefixProj N)) / 2 < ε / 2 := by
    have h1 := hK n hn
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg tvDist_nonneg zero_le_two)] at h1
  rw [tvDist_eq_two_mul_iSup_abs_probReal, mul_div_cancel_left₀ _ two_ne_zero]
  have hsup_le : (⨆ B : {B : Set R // MeasurableSet B},
      |(embeddedReturnMeasure P R R₁ (u_n n) (hu_n n) x).real B.1 -
        (embeddedReturnMeasure P R R₁ u hu x).real B.1|) ≤
      2 * (M₂ / (N : ℝ)) +
        tvDist ((controlledChainLaw P (u_n n) (hu_n n) x.1).map (prefixProj N))
          ((controlledChainLaw P u hu x.1).map (prefixProj N)) / 2 :=
    ciSup_le fun B ↦ abs_embeddedReturnMeasure_real_sub_le P hR hR₁ hEC (u_n n) (hu_n n) u hu
      x B.2 hN
  linarith

/-- **Corollary 3** (`main.tex` lines 439–443): under `(EC)` and `(m1)`, the
`k`-step embedded return kernels converge in total variation for every `x ∈ R` and `k : ℕ`. -/
theorem tendsto_iter_embeddedReturnKernel_tvDist [MeasurableSpace.CountablyGenerated E]
    (P : Kernel (E × U) E) [IsMarkovKernel P]
    {R R₁ : Set E} (hR : MeasurableSet R) (hR₁ : MeasurableSet R₁) (hsub : R ⊆ R₁)
    {M₂ : ℝ} (hEC : EmbeddedCycleBound P R R₁ M₂)
    (u_n : ℕ → E → U) (hu_n : ∀ n, Measurable (u_n n)) (u : E → U) (hu : Measurable u)
    (hconv : ControlKernelConverges P u_n hu_n u hu) (k : ℕ) (x : R) :
    Tendsto
      (fun n ↦ tvDist ((embeddedReturnKernel P R R₁ hR hR₁ (u_n n) (hu_n n) ^ k : Kernel R R) x)
        ((embeddedReturnKernel P R R₁ hR hR₁ u hu ^ k : Kernel R R) x) / 2)
      atTop (𝓝 0) := by
  let _ : ∀ n, IsMarkovKernel (embeddedReturnKernel P R R₁ hR hR₁ (u_n n) (hu_n n)) :=
    fun n ↦ isMarkovKernel_embeddedReturnKernel P R R₁ hR hR₁ hsub (u_n n) (hu_n n) hEC
  let _ : IsMarkovKernel (embeddedReturnKernel P R R₁ hR hR₁ u hu) :=
    isMarkovKernel_embeddedReturnKernel P R R₁ hR hR₁ hsub u hu hEC
  induction k generalizing x with
  | zero => simp [Kernel.one_def]
  | succ k ih =>
    have hstep_le : ∀ n,
        tvDist ((embeddedReturnKernel P R R₁ hR hR₁ (u_n n) (hu_n n) ^ (k + 1) : Kernel R R) x)
          ((embeddedReturnKernel P R R₁ hR hR₁ u hu ^ (k + 1) : Kernel R R) x) / 2 ≤
          (∫ y : R,
            tvDist (embeddedReturnKernel P R R₁ hR hR₁ (u_n n) (hu_n n) y)
              (embeddedReturnKernel P R R₁ hR hR₁ u hu y) / 2
            ∂((embeddedReturnKernel P R R₁ hR hR₁ u hu ^ k : Kernel R R) x)) +
          tvDist ((embeddedReturnKernel P R R₁ hR hR₁ (u_n n) (hu_n n) ^ k : Kernel R R) x)
            ((embeddedReturnKernel P R R₁ hR hR₁ u hu ^ k : Kernel R R) x) / 2 := by
      intro n
      let κ₁ := embeddedReturnKernel P R R₁ hR hR₁ (u_n n) (hu_n n)
      let κ₂ := embeddedReturnKernel P R R₁ hR hR₁ u hu
      let μ₁ := (κ₁ ^ k : Kernel R R) x
      let μ₂ := (κ₂ ^ k : Kernel R R) x
      have hbind_le : tvDist (μ₁.bind κ₁) (μ₂.bind κ₂) / 2 ≤
          tvDist (μ₁ ⊗ₘ κ₁.comap id measurable_id) (μ₂ ⊗ₘ κ₂.comap id measurable_id) / 2 := by
        rw [tvDist_eq_two_mul_iSup_abs_probReal, tvDist_eq_two_mul_iSup_abs_probReal,
          mul_div_cancel_left₀ _ two_ne_zero, mul_div_cancel_left₀ _ two_ne_zero]
        refine ciSup_le fun B ↦ ?_
        have hcomp_eq : ∀ (μ : Measure R) [IsProbabilityMeasure μ] (κ : Kernel R R)
            [IsMarkovKernel κ], (μ.bind κ).real B.1 =
              (μ ⊗ₘ κ.comap id measurable_id).real (Set.univ ×ˢ B.1) := by
          intro μ _ κ _
          rw [Measure.real, Measure.bind_apply B.2 κ.aemeasurable, compProd_real_apply μ _
            (MeasurableSet.univ.prod B.2)]
          have hint_eq : ∫⁻ y : R, κ y B.1 ∂μ =
              ∫⁻ y : R, ENNReal.ofReal ((κ y).real B.1) ∂μ :=
            lintegral_congr fun y ↦ by rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
          have hmeas_real : Measurable (fun a : R ↦ (κ a).real B.1) :=
            (κ.measurable_coe B.2).ennreal_toReal
          have hpre_eq : ∀ a : R,
              ((κ.comap id measurable_id) a).real (Prod.mk a ⁻¹' (Set.univ ×ˢ B.1)) =
                (κ a).real B.1 := fun a ↦ by
            have hpre : Prod.mk a ⁻¹' (Set.univ ×ˢ B.1) = B.1 := by ext z; simp
            rw [Kernel.comap_apply, id_eq, hpre]
          rw [hint_eq, ← integral_eq_lintegral_of_nonneg_ae
            (Eventually.of_forall fun _ ↦ measureReal_nonneg) hmeas_real.aestronglyMeasurable]
          exact integral_congr_ae (Eventually.of_forall fun y ↦ (hpre_eq y).symm)
        rw [hcomp_eq μ₁ κ₁, hcomp_eq μ₂ κ₂]
        have hbdd : BddAbove (Set.range fun s : {s : Set (R × R) // MeasurableSet s} ↦
            |(μ₁ ⊗ₘ κ₁.comap id measurable_id).real s.1 -
              (μ₂ ⊗ₘ κ₂.comap id measurable_id).real s.1|) :=
          ⟨1, fun _ ⟨s, hs⟩ ↦ hs ▸ abs_sub_le_iff.mpr
            ⟨by linarith [measureReal_le_one (μ := μ₁ ⊗ₘ κ₁.comap id measurable_id) (s := s.1),
                  measureReal_nonneg (μ := μ₂ ⊗ₘ κ₂.comap id measurable_id) (s := s.1)],
             by linarith [measureReal_le_one (μ := μ₂ ⊗ₘ κ₂.comap id measurable_id) (s := s.1),
                  measureReal_nonneg (μ := μ₁ ⊗ₘ κ₁.comap id measurable_id) (s := s.1)]⟩⟩
        exact le_ciSup hbdd ⟨Set.univ ×ˢ B.1, MeasurableSet.univ.prod B.2⟩
      have hpow_eq : ∀ (κ : Kernel R R) [IsMarkovKernel κ],
          (κ ^ (k + 1) : Kernel R R) x = ((κ ^ k : Kernel R R) x).bind κ := fun κ _ ↦ by
        rw [show k + 1 = 1 + k by omega, Kernel.pow_add, pow_one, Kernel.comp_apply]
      rw [hpow_eq κ₁, hpow_eq κ₂]
      refine hbind_le.trans ?_
      simpa [κ₁, κ₂, μ₁, μ₂] using half_tvDist_compProd_comap_le μ₁ μ₂ κ₁ κ₂ measurable_id
    have hdom : Tendsto (fun n ↦ ∫ y : R,
        tvDist (embeddedReturnKernel P R R₁ hR hR₁ (u_n n) (hu_n n) y)
          (embeddedReturnKernel P R R₁ hR hR₁ u hu y) / 2
          ∂((embeddedReturnKernel P R R₁ hR hR₁ u hu ^ k : Kernel R R) x)) atTop (𝓝 0) := by
      have h0 : (∫ _ : R, (0 : ℝ)
          ∂((embeddedReturnKernel P R R₁ hR hR₁ u hu ^ k : Kernel R R) x)) = 0 := integral_zero _ _
      rw [← h0]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun n ↦ ((measurable_tvDist_kernel _ _).div_const 2).aestronglyMeasurable)
        (integrable_const 1)
        (fun n ↦ Eventually.of_forall fun y ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg tvDist_nonneg zero_le_two)]
          have h2 : tvDist (embeddedReturnKernel P R R₁ hR hR₁ (u_n n) (hu_n n) y)
              (embeddedReturnKernel P R R₁ hR hR₁ u hu y) ≤ 2 := by
            have hprob1 := (isMarkovKernel_embeddedReturnKernel P R R₁ hR hR₁ hsub (u_n n) (hu_n n)
              hEC).isProbabilityMeasure y
            have hprob2 := (isMarkovKernel_embeddedReturnKernel P R R₁ hR hR₁ hsub u hu
              hEC).isProbabilityMeasure y
            calc
              tvDist (embeddedReturnKernel P R R₁ hR hR₁ (u_n n) (hu_n n) y)
                  (embeddedReturnKernel P R R₁ hR hR₁ u hu y)
                ≤ (embeddedReturnKernel P R R₁ hR hR₁ (u_n n) (hu_n n) y).real univ +
                    (embeddedReturnKernel P R R₁ hR hR₁ u hu y).real univ := tvDist_le_add
              _ = 2 := by rw [probReal_univ, probReal_univ]; norm_num
          linarith)
        (Eventually.of_forall fun y ↦ by
          simp_rw [embeddedReturnKernel_apply]
          exact tendsto_embeddedReturnMeasure_tvDist P hR hR₁ hsub hEC u_n hu_n u hu hconv y)
    have hmaj : Tendsto (fun n ↦
        (∫ y : R,
          tvDist (embeddedReturnKernel P R R₁ hR hR₁ (u_n n) (hu_n n) y)
            (embeddedReturnKernel P R R₁ hR hR₁ u hu y) / 2
            ∂((embeddedReturnKernel P R R₁ hR hR₁ u hu ^ k : Kernel R R) x)) +
        tvDist ((embeddedReturnKernel P R R₁ hR hR₁ (u_n n) (hu_n n) ^ k : Kernel R R) x)
          ((embeddedReturnKernel P R R₁ hR hR₁ u hu ^ k : Kernel R R) x) / 2) atTop (𝓝 0) := by
      simpa using hdom.add (ih x)
    exact squeeze_zero (fun _ ↦ div_nonneg tvDist_nonneg zero_le_two) hstep_le hmaj

/-- **Corollary 4** (`main.tex` lines 448–452): under `(EC)`, `(ER)`, and `(m1)`, the invariant
probability measures `μ^{u_n}` on `R` converge in total variation to `μ^u`. -/
theorem tendsto_embeddedInvariantMeasure_tvDist [MeasurableSpace.CountablyGenerated E]
    (P : Kernel (E × U) E) [IsMarkovKernel P]
    (R R₁ : Set E) (hR : MeasurableSet R) (hR₁ : MeasurableSet R₁) (hsub : R ⊆ R₁) [Nonempty R]
    {M₂ Δ_R : ℝ} (hEC : EmbeddedCycleBound P R R₁ M₂) (hER : EmbeddedUniformErgodic P R R₁ Δ_R)
    (u_n : ℕ → E → U) (hu_n : ∀ n, Measurable (u_n n)) (u : E → U) (hu : Measurable u)
    (hconv : ControlKernelConverges P u_n hu_n u hu) :
    Tendsto
      (fun n ↦ tvDist (embeddedInvariantMeasure P R R₁ hR hR₁ hsub (u_n n) (hu_n n) hEC hER)
        (embeddedInvariantMeasure P R R₁ hR hR₁ hsub u hu hEC hER) / 2)
      atTop (𝓝 0) := by
  let _ : ∀ n, IsMarkovKernel (embeddedReturnKernel P R R₁ hR hR₁ (u_n n) (hu_n n)) :=
    fun n ↦ isMarkovKernel_embeddedReturnKernel P R R₁ hR hR₁ hsub (u_n n) (hu_n n) hEC
  let _ : IsMarkovKernel (embeddedReturnKernel P R R₁ hR hR₁ u hu) :=
    isMarkovKernel_embeddedReturnKernel P R R₁ hR hR₁ hsub u hu hEC
  obtain ⟨x₀⟩ := ‹Nonempty R›
  have hΔ0 : 0 ≤ Δ_R := (embeddedUniformErgodic_iff.mp hER).1
  have hΔ1 : Δ_R < 1 := (embeddedUniformErgodic_iff.mp hER).2.1
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hε (by norm_num : (0 : ℝ) < 4)) hΔ1
  have hcor3 := tendsto_iter_embeddedReturnKernel_tvDist P hR hR₁ hsub hEC u_n hu_n u hu hconv k x₀
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hcor3) (ε / 2) (div_pos hε zero_lt_two)
  refine ⟨K, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg tvDist_nonneg zero_le_two)]
  have hcor3_n :
      tvDist ((embeddedReturnKernel P R R₁ hR hR₁ (u_n n) (hu_n n) ^ k : Kernel R R) x₀)
        ((embeddedReturnKernel P R R₁ hR hR₁ u hu ^ k : Kernel R R) x₀) / 2 < ε / 2 := by
    have h1 := hK n hn
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg tvDist_nonneg zero_le_two)] at h1
  rw [tvDist_eq_two_mul_iSup_abs_probReal, mul_div_cancel_left₀ _ two_ne_zero]
  have hsup_le : (⨆ B : {B : Set R // MeasurableSet B},
      |(embeddedInvariantMeasure P R R₁ hR hR₁ hsub (u_n n) (hu_n n) hEC hER).real B.1 -
        (embeddedInvariantMeasure P R R₁ hR hR₁ hsub u hu hEC hER).real B.1|) ≤
      2 * Δ_R ^ k +
        tvDist ((embeddedReturnKernel P R R₁ hR hR₁ (u_n n) (hu_n n) ^ k : Kernel R R) x₀)
          ((embeddedReturnKernel P R R₁ hR hR₁ u hu ^ k : Kernel R R) x₀) / 2 := by
    refine ciSup_le fun B ↦ ?_
    have h1 := abs_pow_sub_embeddedInvariantMeasure_le P R R₁ hR hR₁ hsub (u_n n) (hu_n n)
      hEC hER x₀ k B.2
    have h2 := abs_pow_sub_embeddedInvariantMeasure_le P R R₁ hR hR₁ hsub u hu hEC hER x₀ k B.2
    let ν₁ := (embeddedReturnKernel P R R₁ hR hR₁ (u_n n) (hu_n n) ^ k : Kernel R R) x₀
    let ν₂ := (embeddedReturnKernel P R R₁ hR hR₁ u hu ^ k : Kernel R R) x₀
    have h3 : |ν₁.real B.1 - ν₂.real B.1| ≤ tvDist ν₁ ν₂ / 2 := by
      rw [tvDist_eq_two_mul_iSup_abs_probReal, mul_div_cancel_left₀ _ two_ne_zero]
      have hbdd : BddAbove (Set.range fun A : {A : Set R // MeasurableSet A} ↦
          |ν₁.real A.1 - ν₂.real A.1|) := ⟨1, fun _ ⟨A, hA⟩ ↦ hA ▸ abs_sub_le_iff.mpr
        ⟨by linarith [measureReal_le_one (μ := ν₁) (s := A.1),
              measureReal_nonneg (μ := ν₂) (s := A.1)],
         by linarith [measureReal_le_one (μ := ν₂) (s := A.1),
              measureReal_nonneg (μ := ν₁) (s := A.1)]⟩⟩
      exact le_ciSup hbdd B
    rw [abs_le] at h1 h2 h3 ⊢
    constructor <;> linarith
  linarith

end EmbeddedTVStability

/-! ### Proposition 5: Cycle-Sum Stability (`\label{os1}`, `main.tex` lines 455–470) -/

section CycleSumStability

variable {E U : Type*} [MeasurableSpace E] [MeasurableSpace U]

private lemma measurable_finset_range_sum_real {T : (ℕ → E) → ℕ} (hT : Measurable T)
    {h : ℕ → (ℕ → E) → ℝ} (hh : ∀ k, Measurable (h k)) :
    Measurable (fun ω : ℕ → E ↦ ∑ i ∈ Finset.range (T ω), h i ω) := by
  intro s hs
  have heq : (fun ω : ℕ → E ↦ ∑ i ∈ Finset.range (T ω), h i ω) ⁻¹' s =
      ⋃ m : ℕ, {ω : ℕ → E | T ω = m} ∩
        {ω : ℕ → E | (∑ i ∈ Finset.range m, h i ω) ∈ s} := by
    ext ω
    simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq, exists_eq_left']
  rw [heq]
  exact MeasurableSet.iUnion fun m ↦
    ((measurableSet_singleton m).preimage hT).inter
      ((Finset.measurable_sum _ fun i _ ↦ hh i) hs)

private lemma measurable_cycleSum_real {R R₁ : Set E}
    (hR : MeasurableSet R) (hR₁ : MeasurableSet R₁)
    {g : E → ℝ} (hg : Measurable g) :
    Measurable (fun ω : ℕ → E ↦
      ∑ i ∈ Finset.range (returnTimeAfterExit R R₁ ω).toNat, g (ω i)) :=
  measurable_finset_range_sum_real
    ((measurable_of_countable ENat.toNat).comp (measurable_returnTimeAfterExit hR hR₁))
    fun i ↦ hg.comp (measurable_pi_apply i)

omit [MeasurableSpace E] in
private lemma abs_cycleSum_le {R R₁ : Set E} {g : E → ℝ} {M : ℝ} (hM : ∀ y, |g y| ≤ M)
    (ω : ℕ → E) :
    |∑ i ∈ Finset.range (returnTimeAfterExit R R₁ ω).toNat, g (ω i)| ≤
      ((returnTimeAfterExit R R₁ ω).toNat : ℝ) * M :=
  (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun i _ ↦ hM (ω i)).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul]))

private lemma integrable_cycleSum_of_EC (P : Kernel (E × U) E) [IsMarkovKernel P]
    {R R₁ : Set E} (hR : MeasurableSet R) (hR₁ : MeasurableSet R₁)
    {M₂ : ℝ} (hEC : EmbeddedCycleBound P R R₁ M₂)
    (v : E → U) (hv : Measurable v) {x : E} (hx : x ∈ R)
    {g : E → ℝ} (hg : Measurable g) {M : ℝ} (hM : ∀ y, |g y| ≤ M) :
    Integrable (fun ω : ℕ → E ↦
      ∑ i ∈ Finset.range (returnTimeAfterExit R R₁ ω).toNat, g (ω i))
      (controlledChainLaw P v hv x) := by
  have hM0 : 0 ≤ M := (abs_nonneg (g x)).trans (hM x)
  have hsum_m := measurable_cycleSum_real hR hR₁ hg
  refine ⟨hsum_m.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_norm]
  have hfin : ∫⁻ ω, ENNReal.ofReal
      ‖∑ i ∈ Finset.range (returnTimeAfterExit R R₁ ω).toNat, g (ω i)‖
      ∂(controlledChainLaw P v hv x) ≤ ENNReal.ofReal (M₂ * M) := by
    calc
      ∫⁻ ω, ENNReal.ofReal
          ‖∑ i ∈ Finset.range (returnTimeAfterExit R R₁ ω).toNat, g (ω i)‖
          ∂(controlledChainLaw P v hv x)
        ≤ ∫⁻ ω, ((returnTimeAfterExit R R₁ ω).toNat : ℝ≥0∞) * ENNReal.ofReal M
            ∂(controlledChainLaw P v hv x) := by
          refine lintegral_mono fun ω ↦ ?_
          rw [Real.norm_eq_abs]
          refine (ENNReal.ofReal_le_ofReal (abs_cycleSum_le hM ω)).trans_eq ?_
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ = (∫⁻ ω, ((returnTimeAfterExit R R₁ ω).toNat : ℝ≥0∞)
            ∂(controlledChainLaw P v hv x)) * ENNReal.ofReal M := by
          refine lintegral_mul_const _ ?_
          exact (measurable_of_countable _).comp
            ((measurable_of_countable ENat.toNat).comp (measurable_returnTimeAfterExit hR hR₁))
      _ ≤ ENNReal.ofReal M₂ * ENNReal.ofReal M := by
          gcongr
          exact lintegral_toNat_returnTimeAfterExit_le P hEC v hv hx
      _ = ENNReal.ofReal (M₂ * M) := (ENNReal.ofReal_mul (embeddedCycleBound_iff.mp hEC).1.le).symm
  exact lt_of_le_of_lt hfin ENNReal.ofReal_lt_top

private lemma abs_setIntegral_cycleSum_ge_le (P : Kernel (E × U) E) [IsMarkovKernel P]
    {R R₁ : Set E} (hR : MeasurableSet R) (hR₁ : MeasurableSet R₁)
    {M₂ : ℝ} (hEC : EmbeddedCycleBound P R R₁ M₂)
    (v : E → U) (hv : Measurable v) {x : E} (hx : x ∈ R)
    {g : E → ℝ} (hg : Measurable g) {M : ℝ} (hM : ∀ y, |g y| ≤ M)
    {N : ℕ} (hN : 1 ≤ N) :
    |∫ ω in {ω : ℕ → E | (N : ℕ∞) ≤ returnTimeAfterExit R R₁ ω},
        ∑ i ∈ Finset.range (returnTimeAfterExit R R₁ ω).toNat, g (ω i)
        ∂(controlledChainLaw P v hv x)| ≤ M * (M₂ / (N : ℝ)) := by
  have hM0 : 0 ≤ M := (abs_nonneg (g x)).trans (hM x)
  have hM2_0 : 0 ≤ M₂ := (embeddedCycleBound_iff.mp hEC).1.le
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  let A_N : Set (ℕ → E) := {ω : ℕ → E | (N : ℕ∞) ≤ returnTimeAfterExit R R₁ ω}
  have hS_m : Measurable (fun ω : ℕ → E ↦
      ∑ i ∈ Finset.range (returnTimeAfterExit R R₁ ω).toNat, g (ω i)) :=
    measurable_cycleSum_real hR hR₁ hg
  have h1 : |∫ ω in A_N,
        ∑ i ∈ Finset.range (returnTimeAfterExit R R₁ ω).toNat, g (ω i)
        ∂(controlledChainLaw P v hv x)| ≤
      ∫ ω in A_N,
        |∑ i ∈ Finset.range (returnTimeAfterExit R R₁ ω).toNat, g (ω i)|
        ∂(controlledChainLaw P v hv x) :=
    abs_integral_le_integral_abs
  have h2 : ∫ ω in A_N,
        |∑ i ∈ Finset.range (returnTimeAfterExit R R₁ ω).toNat, g (ω i)|
        ∂(controlledChainLaw P v hv x) =
      (∫⁻ ω in A_N, ENNReal.ofReal
        |∑ i ∈ Finset.range (returnTimeAfterExit R R₁ ω).toNat, g (ω i)|
        ∂(controlledChainLaw P v hv x)).toReal :=
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ abs_nonneg _)
      (continuous_abs.measurable.comp hS_m).aestronglyMeasurable
  have h3 : ∫⁻ ω in A_N, ENNReal.ofReal
        |∑ i ∈ Finset.range (returnTimeAfterExit R R₁ ω).toNat, g (ω i)|
        ∂(controlledChainLaw P v hv x) ≤
      ENNReal.ofReal (M * (M₂ / (N : ℝ))) := by
    calc
      ∫⁻ ω in A_N, ENNReal.ofReal
          |∑ i ∈ Finset.range (returnTimeAfterExit R R₁ ω).toNat, g (ω i)|
          ∂(controlledChainLaw P v hv x)
        ≤ ∫⁻ ω in A_N, ENat.toENNReal (returnTimeAfterExit R R₁ ω) * ENNReal.ofReal M
            ∂(controlledChainLaw P v hv x) := by
          refine setLIntegral_mono_ae ?_ (Eventually.of_forall fun ω _ ↦ ?_)
          · exact (((measurable_of_countable _).comp
              (measurable_returnTimeAfterExit hR hR₁)).mul_const _).aemeasurable
          · refine (ENNReal.ofReal_le_ofReal (abs_cycleSum_le hM ω)).trans ?_
            rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
            gcongr
            cases returnTimeAfterExit R R₁ ω with
            | top => simp
            | coe k => simp
      _ = (∫⁻ ω in A_N, ENat.toENNReal (returnTimeAfterExit R R₁ ω)
            ∂(controlledChainLaw P v hv x)) * ENNReal.ofReal M := by
          refine lintegral_mul_const _ ?_
          exact (measurable_of_countable _).comp (measurable_returnTimeAfterExit hR hR₁)
      _ ≤ ENNReal.ofReal (M₂ / (N : ℝ)) * ENNReal.ofReal M := by
          gcongr
          exact setLIntegral_returnTimeAfterExit_ge_le P hR hR₁ hEC v hv hx hN
      _ = ENNReal.ofReal (M * (M₂ / (N : ℝ))) := by
          rw [mul_comm (ENNReal.ofReal (M₂ / (N : ℝ))), ← ENNReal.ofReal_mul hM0]
  have h4 : (∫⁻ ω in A_N, ENNReal.ofReal
        |∑ i ∈ Finset.range (returnTimeAfterExit R R₁ ω).toNat, g (ω i)|
        ∂(controlledChainLaw P v hv x)).toReal ≤ M * (M₂ / (N : ℝ)) := by
    rw [← ENNReal.toReal_ofReal (mul_nonneg hM0 (div_nonneg hM2_0 hN_pos.le))]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top h3
  exact h1.trans (h2.trans_le h4)

private lemma exists_cyclePrefixPartition {R R₁ : Set E}
    (hR : MeasurableSet R) (hR₁ : MeasurableSet R₁) (N : ℕ) :
    ∃ T : Fin N → Set (Fin (N + 1) → E),
      (∀ m : Fin N, MeasurableSet (T m)) ∧
      Pairwise (Function.onFun Disjoint T) ∧
      ∀ m : Fin N,
        prefixProj N ⁻¹' T m = {ω : ℕ → E | returnTimeAfterExit R R₁ ω = (m.1 : ℕ∞)} := by
  have hex : ∀ m : Fin N, ∃ S : Set (Fin (N + 1) → E),
      MeasurableSet S ∧
        prefixProj N ⁻¹' S = {ω : ℕ → E | returnTimeAfterExit R R₁ ω = (m.1 : ℕ∞)} := by
    intro m
    have hpi : MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ E) N]
        {ω : ℕ → E | returnTimeAfterExit R R₁ ω = (m.1 : ℕ∞)} :=
      (Filtration.piLE (X := fun _ : ℕ ↦ E)).mono (le_of_lt m.2) _
        ((isStoppingTime_returnTimeAfterExit hR hR₁).measurableSet_eq_of_countable m.1)
    rw [Filtration.piLE_eq_comap_prefix] at hpi
    obtain ⟨S, hS, hS_eq⟩ := hpi
    refine ⟨S, hS, ?_⟩
    rw [← hS_eq, prefixProj_def]
  choose S hS_m hS_pre using hex
  let T : Fin N → Set (Fin (N + 1) → E) := fun m ↦
    S m \ ⋃ k ∈ (Finset.univ.filter fun k : Fin N ↦ k.1 < m.1), S k
  refine ⟨T, fun m ↦ ?_, fun m₁ m₂ hne ↦ ?_, fun m ↦ ?_⟩
  · exact (hS_m m).diff (Finset.measurableSet_biUnion _ fun k _ ↦ hS_m k)
  · change Disjoint (T m₁) (T m₂)
    rw [Set.disjoint_left]
    intro w hw₁ hw₂
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · have hw₂' : w ∉ ⋃ k ∈ (Finset.univ.filter fun k : Fin N ↦ k.1 < m₂.1), S k := hw₂.2
      apply hw₂'
      exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ m₁, hlt⟩) hw₁.1
    · have hw₁' : w ∉ ⋃ k ∈ (Finset.univ.filter fun k : Fin N ↦ k.1 < m₁.1), S k := hw₁.2
      apply hw₁'
      exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ m₂, hlt⟩) hw₂.1
  · ext ω
    simp only [T, mem_preimage, Set.mem_sdiff, mem_iUnion, Finset.mem_filter, Finset.mem_univ,
      true_and, not_exists, exists_prop, mem_ofPred_eq]
    constructor
    · rintro ⟨hw, _⟩
      have hω : ω ∈ prefixProj N ⁻¹' S m := hw
      rw [hS_pre m] at hω
      exact hω
    · intro hω
      refine ⟨by rw [← mem_preimage, hS_pre m]; exact hω, fun k ⟨hkm, hk⟩ ↦ ?_⟩
      have hk' : ω ∈ prefixProj N ⁻¹' S k := hk
      rw [hS_pre k, mem_ofPred_eq] at hk'
      rw [hω] at hk'
      have heq : m.1 = k.1 := Nat.cast_injective hk'
      omega

private def cycleTruncFn {N : ℕ} (T : Fin N → Set (Fin (N + 1) → E)) (g : E → ℝ)
    (w : Fin (N + 1) → E) : ℝ :=
  ∑ m : Fin N, (T m).indicator
    (fun w' ↦ ∑ i : Fin m.1, g (w' (Fin.castLE (Nat.le_succ_of_le m.2.le) i))) w

private lemma measurable_cycleTruncFn {N : ℕ} {T : Fin N → Set (Fin (N + 1) → E)}
    (hT : ∀ m : Fin N, MeasurableSet (T m)) {g : E → ℝ} (hg : Measurable g) :
    Measurable (cycleTruncFn T g) := by
  refine Finset.measurable_sum Finset.univ fun m _ ↦ ?_
  refine Measurable.indicator ?_ (hT m)
  exact Finset.measurable_sum Finset.univ fun i _ ↦ hg.comp (measurable_pi_apply _)

omit [MeasurableSpace E] in
private lemma cycleTruncFn_prefixProj {R R₁ : Set E} {N : ℕ}
    {T : Fin N → Set (Fin (N + 1) → E)}
    (hT_pre : ∀ m : Fin N,
      prefixProj N ⁻¹' T m = {ω : ℕ → E | returnTimeAfterExit R R₁ ω = (m.1 : ℕ∞)})
    (g : E → ℝ) (ω : ℕ → E) :
    cycleTruncFn T g (prefixProj N ω) =
      {ω' : ℕ → E | returnTimeAfterExit R R₁ ω' < (N : ℕ∞)}.indicator
        (fun ω' ↦ ∑ i ∈ Finset.range (returnTimeAfterExit R R₁ ω').toNat, g (ω' i)) ω := by
  by_cases hlt : returnTimeAfterExit R R₁ ω < (N : ℕ∞)
  · have htop : returnTimeAfterExit R R₁ ω ≠ ⊤ := fun h ↦ by simp [h] at hlt
    have hk_lt : (returnTimeAfterExit R R₁ ω).toNat < N := by
      rw [← ENat.natCast_toNat htop] at hlt
      exact Nat.cast_lt.mp hlt
    let m₀ : Fin N := ⟨(returnTimeAfterExit R R₁ ω).toNat, hk_lt⟩
    have hm₀_mem : prefixProj N ω ∈ T m₀ := by
      rw [← mem_preimage, hT_pre m₀, mem_ofPred_eq]
      exact (ENat.natCast_toNat htop).symm
    have hother : ∀ m : Fin N, m ≠ m₀ → prefixProj N ω ∉ T m := by
      intro m hne hmem
      rw [← mem_preimage, hT_pre m, mem_ofPred_eq] at hmem
      apply hne
      ext
      have h1 : (returnTimeAfterExit R R₁ ω).toNat = m.1 := by
        rw [hmem, ENat.toNat_natCast]
      exact h1.symm
    rw [Set.indicator_of_mem hlt, cycleTruncFn,
      Finset.sum_eq_single m₀ (fun m _ hne ↦ Set.indicator_of_notMem (hother m hne) _)
        (fun h ↦ absurd (Finset.mem_univ m₀) h),
      Set.indicator_of_mem hm₀_mem]
    have hsum : (∑ i : Fin m₀.1,
          g (prefixProj N ω (Fin.castLE (Nat.le_succ_of_le m₀.2.le) i))) =
        ∑ i : Fin m₀.1, g (ω i.1) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [prefixProj_apply]
      rfl
    rw [hsum, Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ g (ω i))]
  · have hge : (N : ℕ∞) ≤ returnTimeAfterExit R R₁ ω := not_lt.mp hlt
    rw [Set.indicator_of_notMem hlt, cycleTruncFn]
    refine Finset.sum_eq_zero fun m _ ↦ Set.indicator_of_notMem ?_ _
    intro hmem
    rw [← mem_preimage, hT_pre m, mem_ofPred_eq] at hmem
    have hlt_m : (m.1 : ℕ∞) < (N : ℕ∞) := Nat.cast_lt.mpr m.2
    rw [← hmem] at hlt_m
    exact not_lt_of_ge hge hlt_m

omit [MeasurableSpace E] in
private lemma abs_cycleTruncFn_le {N : ℕ} {T : Fin N → Set (Fin (N + 1) → E)}
    (hT_disj : Pairwise (Function.onFun Disjoint T))
    {g : E → ℝ} {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ y, |g y| ≤ M) (w : Fin (N + 1) → E) :
    |cycleTruncFn T g w| ≤ (N : ℝ) * M := by
  by_cases hex : ∃ m₀ : Fin N, w ∈ T m₀
  · obtain ⟨m₀, hm₀⟩ := hex
    have hother : ∀ m : Fin N, m ≠ m₀ → w ∉ T m := fun m hne hmem ↦
      Set.disjoint_left.mp (hT_disj hne) hmem hm₀
    rw [cycleTruncFn, Finset.sum_eq_single m₀
        (fun m _ hne ↦ Set.indicator_of_notMem (hother m hne) _)
        (fun h ↦ absurd (Finset.mem_univ m₀) h),
      Set.indicator_of_mem hm₀]
    calc
      |∑ i : Fin m₀.1, g (w (Fin.castLE (Nat.le_succ_of_le m₀.2.le) i))|
        ≤ ∑ i : Fin m₀.1, |g (w (Fin.castLE (Nat.le_succ_of_le m₀.2.le) i))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin m₀.1, M := Finset.sum_le_sum fun i _ ↦ hM _
      _ = (m₀.1 : ℝ) * M := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N : ℝ) * M := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr m₀.2.le) hM0
  · push Not at hex
    have h0 : cycleTruncFn T g w = 0 :=
      Finset.sum_eq_zero fun m _ ↦ Set.indicator_of_notMem (hex m) _
    rw [h0, abs_zero]
    exact mul_nonneg (Nat.cast_nonneg N) hM0

omit [MeasurableSpace E] in
private lemma cycleTruncFn_mem_Icc_zero {N : ℕ} {T : Fin N → Set (Fin (N + 1) → E)}
    (hT_disj : Pairwise (Function.onFun Disjoint T))
    {g : E → ℝ} (hg01 : ∀ y, g y ∈ Set.Icc (0 : ℝ) 1) (w : Fin (N + 1) → E) :
    cycleTruncFn T g w ∈ Set.Icc (0 : ℝ) (N : ℝ) := by
  by_cases hex : ∃ m₀ : Fin N, w ∈ T m₀
  · obtain ⟨m₀, hm₀⟩ := hex
    have hother : ∀ m : Fin N, m ≠ m₀ → w ∉ T m := fun m hne hmem ↦
      Set.disjoint_left.mp (hT_disj hne) hmem hm₀
    rw [cycleTruncFn, Finset.sum_eq_single m₀
        (fun m _ hne ↦ Set.indicator_of_notMem (hother m hne) _)
        (fun h ↦ absurd (Finset.mem_univ m₀) h),
      Set.indicator_of_mem hm₀]
    refine ⟨Finset.sum_nonneg fun i _ ↦ (hg01 _).1, ?_⟩
    calc
      ∑ i : Fin m₀.1, g (w (Fin.castLE (Nat.le_succ_of_le m₀.2.le) i))
        ≤ ∑ _ : Fin m₀.1, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ (hg01 _).2
      _ = (m₀.1 : ℝ) := by simp [Finset.sum_const]
      _ ≤ (N : ℝ) := Nat.cast_le.mpr m₀.2.le
  · push Not at hex
    have h0 : cycleTruncFn T g w = 0 :=
      Finset.sum_eq_zero fun m _ ↦ Set.indicator_of_notMem (hex m) _
    rw [h0]
    exact ⟨le_rfl, Nat.cast_nonneg N⟩

omit [MeasurableSpace E] in
private lemma tendsto_cycleTruncFn {N : ℕ} (T : Fin N → Set (Fin (N + 1) → E))
    {f_n : ℕ → E → ℝ} {f : E → ℝ}
    (hf_tendsto : ∀ y, Tendsto (fun n ↦ f_n n y) atTop (𝓝 (f y))) (w : Fin (N + 1) → E) :
    Tendsto (fun n ↦ cycleTruncFn T (f_n n) w) atTop (𝓝 (cycleTruncFn T f w)) := by
  simp only [cycleTruncFn]
  refine tendsto_finsetSum Finset.univ fun m _ ↦ ?_
  by_cases hw : w ∈ T m
  · simp only [Set.indicator_of_mem hw]
    exact tendsto_finsetSum Finset.univ fun i _ ↦ hf_tendsto _
  · simp [Set.indicator_of_notMem hw]

private lemma integral_cycleSum_split (P : Kernel (E × U) E) [IsMarkovKernel P]
    {R R₁ : Set E} (hR : MeasurableSet R) (hR₁ : MeasurableSet R₁)
    {M₂ : ℝ} (hEC : EmbeddedCycleBound P R R₁ M₂)
    (v : E → U) (hv : Measurable v) {x : E} (hx : x ∈ R)
    {N : ℕ} {T : Fin N → Set (Fin (N + 1) → E)}
    (hT_m : ∀ m : Fin N, MeasurableSet (T m))
    (hT_pre : ∀ m : Fin N,
      prefixProj N ⁻¹' T m = {ω : ℕ → E | returnTimeAfterExit R R₁ ω = (m.1 : ℕ∞)})
    {g : E → ℝ} (hg : Measurable g) {M : ℝ} (hM : ∀ y, |g y| ≤ M) :
    ∫ ω, ∑ i ∈ Finset.range (returnTimeAfterExit R R₁ ω).toNat, g (ω i)
        ∂(controlledChainLaw P v hv x) =
      (∫ w, cycleTruncFn T g w ∂((controlledChainLaw P v hv x).map (prefixProj N))) +
        ∫ ω in {ω : ℕ → E | (N : ℕ∞) ≤ returnTimeAfterExit R R₁ ω},
          ∑ i ∈ Finset.range (returnTimeAfterExit R R₁ ω).toNat, g (ω i)
          ∂(controlledChainLaw P v hv x) := by
  let μ := controlledChainLaw P v hv x
  let S : (ℕ → E) → ℝ := fun ω ↦
    ∑ i ∈ Finset.range (returnTimeAfterExit R R₁ ω).toNat, g (ω i)
  let B_N : Set (ℕ → E) := {ω : ℕ → E | returnTimeAfterExit R R₁ ω < (N : ℕ∞)}
  let A_N : Set (ℕ → E) := {ω : ℕ → E | (N : ℕ∞) ≤ returnTimeAfterExit R R₁ ω}
  have hS_int : Integrable S μ := integrable_cycleSum_of_EC P hR hR₁ hEC v hv hx hg hM
  have hA_m : MeasurableSet A_N :=
    (measurable_returnTimeAfterExit hR hR₁) (t := Set.Ici (N : ℕ∞)) trivial
  have hB_m : MeasurableSet B_N := by
    have hcomp : B_N = A_Nᶜ := by ext ω; simp [B_N, A_N]
    rw [hcomp]
    exact hA_m.compl
  have hsplit : S = fun ω ↦ B_N.indicator S ω + A_N.indicator S ω := by
    ext ω
    by_cases hlt : returnTimeAfterExit R R₁ ω < (N : ℕ∞)
    · have hnot : ω ∉ A_N := not_le.mpr hlt
      rw [Set.indicator_of_mem (show ω ∈ B_N from hlt), Set.indicator_of_notMem hnot, add_zero]
    · have hmem : ω ∈ A_N := not_lt.mp hlt
      rw [Set.indicator_of_notMem (show ω ∉ B_N from hlt), Set.indicator_of_mem hmem, zero_add]
  have hsum_int : ∫ ω, S ω ∂μ =
      (∫ ω, B_N.indicator S ω ∂μ) + (∫ ω, A_N.indicator S ω ∂μ) := by
    conv_lhs => rw [hsplit]
    exact integral_add (hS_int.indicator hB_m) (hS_int.indicator hA_m)
  have hB_eq : ∫ ω, B_N.indicator S ω ∂μ =
      ∫ w, cycleTruncFn T g w ∂(μ.map (prefixProj N)) := by
    have hcomp_eq : B_N.indicator S = fun ω ↦ cycleTruncFn T g (prefixProj N ω) :=
      funext fun ω ↦ (cycleTruncFn_prefixProj hT_pre g ω).symm
    rw [hcomp_eq]
    exact (integral_map (measurable_prefixProj N).aemeasurable
      (measurable_cycleTruncFn hT_m hg).aestronglyMeasurable).symm
  have hA_eq : ∫ ω, A_N.indicator S ω ∂μ = ∫ ω in A_N, S ω ∂μ := integral_indicator hA_m
  rw [hsum_int, hB_eq, hA_eq]

/-- **Proposition 5** (`main.tex` lines 455–470): under `(EC)` and `(m1)`, if
`f_n` is a uniformly bounded sequence of measurable functions converging pointwise to `f`, then
for every `x ∈ R`,
`E_x^{u_n}[∑_{i < τ_R} f_n(X_i^{u_n})] → E_x^u[∑_{i < τ_R} f(X_i^u)]`. -/
theorem tendsto_cycleSum_integral [MeasurableSpace.CountablyGenerated E]
    (P : Kernel (E × U) E) [IsMarkovKernel P]
    {R R₁ : Set E} (hR : MeasurableSet R) (hR₁ : MeasurableSet R₁)
    {M₂ : ℝ} (hEC : EmbeddedCycleBound P R R₁ M₂)
    (u_n : ℕ → E → U) (hu_n : ∀ n, Measurable (u_n n)) (u : E → U) (hu : Measurable u)
    (hconv : ControlKernelConverges P u_n hu_n u hu)
    (f_n : ℕ → E → ℝ) (f : E → ℝ) {M_f : ℝ}
    (hf_meas : ∀ n, Measurable (f_n n)) (hf_bdd : ∀ n y, |f_n n y| ≤ M_f)
    (hf_tendsto : ∀ y, Tendsto (fun n ↦ f_n n y) atTop (𝓝 (f y)))
    {x : E} (hx : x ∈ R) :
    Tendsto
      (fun n ↦ ∫ ω, ∑ i ∈ Finset.range (returnTimeAfterExit R R₁ ω).toNat, f_n n (ω i)
        ∂(controlledChainLaw P (u_n n) (hu_n n) x))
      atTop
      (𝓝 (∫ ω, ∑ i ∈ Finset.range (returnTimeAfterExit R R₁ ω).toNat, f (ω i)
        ∂(controlledChainLaw P u hu x))) := by
  have hf_lim_meas : Measurable f :=
    measurable_of_tendsto_metrizable hf_meas (tendsto_pi_nhds.mpr hf_tendsto)
  have hf_lim_bdd : ∀ y, |f y| ≤ M_f := fun y ↦
    le_of_tendsto (hf_tendsto y).abs (Eventually.of_forall fun n ↦ hf_bdd n y)
  have hM_f0 : 0 ≤ M_f := (abs_nonneg (f x)).trans (hf_lim_bdd x)
  have hM2_pos : 0 < M₂ := (embeddedCycleBound_iff.mp hEC).1
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N0, hN0⟩ := exists_nat_gt (4 * (M_f + 1) * M₂ / ε)
  let N := max N0 1
  have hN : 1 ≤ N := le_max_right N0 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have htail_lt : M_f * (M₂ / (N : ℝ)) < ε / 4 := by
    have hlt : 4 * (M_f + 1) * M₂ / ε < (N : ℝ) :=
      lt_of_lt_of_le hN0 (Nat.cast_le.mpr (le_max_left N0 1))
    have h1 : 4 * (M_f + 1) * M₂ < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hlt
    have h2 : M_f * M₂ < (M_f + 1) * M₂ := mul_lt_mul_of_pos_right (by linarith) hM2_pos
    rw [← mul_div_assoc, div_lt_div_iff₀ hN_pos (by norm_num : (0 : ℝ) < 4)]
    linarith
  obtain ⟨T, hT_m, hT_disj, hT_pre⟩ := exists_cyclePrefixPartition (E := E) hR hR₁ N
  let μ_n : ℕ → Measure (Fin (N + 1) → E) := fun n ↦
    (controlledChainLaw P (u_n n) (hu_n n) x).map (prefixProj N)
  let μ : Measure (Fin (N + 1) → E) := (controlledChainLaw P u hu x).map (prefixProj N)
  have hpref : Tendsto (fun n ↦ tvDist (μ_n n) μ / 2) atTop (𝓝 0) :=
    tendsto_prefixLaw_tvDist P u_n hu_n u hu hconv N x
  have htrunc_lim : Tendsto (fun n ↦ ∫ w, cycleTruncFn T (f_n n) w ∂(μ_n n)) atTop
      (𝓝 (∫ w, cycleTruncFn T f w ∂μ)) :=
    tendsto_integral_of_tendsto_tvDist μ_n μ hpref
      (fun n ↦ cycleTruncFn T (f_n n)) (cycleTruncFn T f) ((N : ℝ) * M_f)
      (fun n ↦ measurable_cycleTruncFn hT_m (hf_meas n))
      (fun n w ↦ abs_cycleTruncFn_le hT_disj hM_f0 (hf_bdd n) w)
      (fun w ↦ tendsto_cycleTruncFn T hf_tendsto w)
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp htrunc_lim) (ε / 2) (div_pos hε zero_lt_two)
  refine ⟨K, fun n hn ↦ ?_⟩
  rw [Real.dist_eq]
  have htrunc_n : |∫ w, cycleTruncFn T (f_n n) w ∂(μ_n n) - ∫ w, cycleTruncFn T f w ∂μ| <
      ε / 2 := by
    have h1 := hK n hn
    rwa [Real.dist_eq] at h1
  have hsp_n := integral_cycleSum_split P hR hR₁ hEC (u_n n) (hu_n n) hx hT_m hT_pre
    (hf_meas n) (hf_bdd n)
  have hsp_u := integral_cycleSum_split P hR hR₁ hEC u hu hx hT_m hT_pre hf_lim_meas hf_lim_bdd
  have htail_n := abs_setIntegral_cycleSum_ge_le P hR hR₁ hEC (u_n n) (hu_n n) hx
    (hf_meas n) (hf_bdd n) hN
  have htail_u := abs_setIntegral_cycleSum_ge_le P hR hR₁ hEC u hu hx
    hf_lim_meas hf_lim_bdd hN
  rw [hsp_n, hsp_u]
  let A_n := ∫ w, cycleTruncFn T (f_n n) w ∂(μ_n n)
  let A_u := ∫ w, cycleTruncFn T f w ∂μ
  let R_n := ∫ ω in {ω : ℕ → E | (N : ℕ∞) ≤ returnTimeAfterExit R R₁ ω},
    ∑ i ∈ Finset.range (returnTimeAfterExit R R₁ ω).toNat, f_n n (ω i)
    ∂(controlledChainLaw P (u_n n) (hu_n n) x)
  let R_u := ∫ ω in {ω : ℕ → E | (N : ℕ∞) ≤ returnTimeAfterExit R R₁ ω},
    ∑ i ∈ Finset.range (returnTimeAfterExit R R₁ ω).toNat, f (ω i)
    ∂(controlledChainLaw P u hu x)
  have htri : |(A_n + R_n) - (A_u + R_u)| ≤ |A_n - A_u| + (|R_n| + |R_u|) := by
    have hrew : (A_n + R_n) - (A_u + R_u) = (A_n - A_u) + (R_n - R_u) := by ring
    rw [hrew]
    exact (abs_add_le _ _).trans (add_le_add le_rfl (abs_sub _ _))
  change |(A_n + R_n) - (A_u + R_u)| < ε
  linarith

/-- Quantitative prefix-truncation total-variation bound for cycle-occupation indicator sums under
`(EC)`: for any controls `v₁, v₂`, `x ∈ R`, measurable set `B`, and horizon `1 ≤ N`, the
difference of expected cycle-occupation counts is bounded by
`2 * (M₂ / N) + N * tvDist ((P_x^{v₁}).map (prefixProj N)) ((P_x^{v₂}).map (prefixProj N)) / 2`. -/
theorem abs_cycleSum_indicator_sub_le
    (P : Kernel (E × U) E) [IsMarkovKernel P]
    {R R₁ : Set E} (hR : MeasurableSet R) (hR₁ : MeasurableSet R₁)
    {M₂ : ℝ} (hEC : EmbeddedCycleBound P R R₁ M₂)
    (v₁ : E → U) (hv₁ : Measurable v₁) (v₂ : E → U) (hv₂ : Measurable v₂)
    {x : E} (hx : x ∈ R) {B : Set E} (hB : MeasurableSet B) {N : ℕ} (hN : 1 ≤ N) :
    |∫ ω, ∑ i ∈ Finset.range (returnTimeAfterExit R R₁ ω).toNat,
        B.indicator (fun _ ↦ (1 : ℝ)) (ω i) ∂(controlledChainLaw P v₁ hv₁ x) -
      ∫ ω, ∑ i ∈ Finset.range (returnTimeAfterExit R R₁ ω).toNat,
        B.indicator (fun _ ↦ (1 : ℝ)) (ω i) ∂(controlledChainLaw P v₂ hv₂ x)| ≤
      2 * (M₂ / (N : ℝ)) +
        (N : ℝ) * (tvDist ((controlledChainLaw P v₁ hv₁ x).map (prefixProj N))
          ((controlledChainLaw P v₂ hv₂ x).map (prefixProj N)) / 2) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  obtain ⟨T, hT_m, hT_disj, hT_pre⟩ := exists_cyclePrefixPartition (E := E) hR hR₁ N
  let μ₁ : Measure (Fin (N + 1) → E) := (controlledChainLaw P v₁ hv₁ x).map (prefixProj N)
  let μ₂ : Measure (Fin (N + 1) → E) := (controlledChainLaw P v₂ hv₂ x).map (prefixProj N)
  let g : E → ℝ := B.indicator (fun _ ↦ (1 : ℝ))
  have hg_m : Measurable g := (measurable_const (a := (1 : ℝ))).indicator hB
  have hg01 : ∀ y, g y ∈ Set.Icc (0 : ℝ) 1 := fun y ↦ by
    by_cases hy : y ∈ B <;> simp [g, hy]
  have hg_bdd : ∀ y, |g y| ≤ (1 : ℝ) := fun y ↦ by
    rw [abs_le]
    exact ⟨by linarith [(hg01 y).1], (hg01 y).2⟩
  have hsp₁ := integral_cycleSum_split P hR hR₁ hEC v₁ hv₁ hx hT_m hT_pre hg_m hg_bdd
  have hsp₂ := integral_cycleSum_split P hR hR₁ hEC v₂ hv₂ hx hT_m hT_pre hg_m hg_bdd
  have htail₁ := abs_setIntegral_cycleSum_ge_le P hR hR₁ hEC v₁ hv₁ hx hg_m hg_bdd hN
  have htail₂ := abs_setIntegral_cycleSum_ge_le P hR hR₁ hEC v₂ hv₂ hx hg_m hg_bdd hN
  have htrunc := abs_integral_sub_integral_le_of_mem_Icc μ₁ μ₂
    (measurable_cycleTruncFn hT_m hg_m) hN_pos.le (cycleTruncFn_mem_Icc_zero hT_disj hg01)
  rw [sub_zero] at htrunc
  rw [hsp₁, hsp₂]
  let A₁ := ∫ w, cycleTruncFn T g w ∂μ₁
  let A₂ := ∫ w, cycleTruncFn T g w ∂μ₂
  let R₁_tail := ∫ ω in {ω : ℕ → E | (N : ℕ∞) ≤ returnTimeAfterExit R R₁ ω},
    ∑ i ∈ Finset.range (returnTimeAfterExit R R₁ ω).toNat, g (ω i)
    ∂(controlledChainLaw P v₁ hv₁ x)
  let R₂_tail := ∫ ω in {ω : ℕ → E | (N : ℕ∞) ≤ returnTimeAfterExit R R₁ ω},
    ∑ i ∈ Finset.range (returnTimeAfterExit R R₁ ω).toNat, g (ω i)
    ∂(controlledChainLaw P v₂ hv₂ x)
  have htri : |(A₁ + R₁_tail) - (A₂ + R₂_tail)| ≤ |A₁ - A₂| + (|R₁_tail| + |R₂_tail|) := by
    have hrew : (A₁ + R₁_tail) - (A₂ + R₂_tail) = (A₁ - A₂) + (R₁_tail - R₂_tail) := by ring
    rw [hrew]
    exact (abs_add_le _ _).trans (add_le_add le_rfl (abs_sub _ _))
  change |(A₁ + R₁_tail) - (A₂ + R₂_tail)| ≤ _
  linarith

/-- Uniform-over-measurable-sets convergence of expected cycle-occupation indicator sums under
`(EC)` and `(m1)` (`main.tex` lines 455–470). -/
theorem tendsto_cycleSum_iSup_abs_indicator [MeasurableSpace.CountablyGenerated E]
    (P : Kernel (E × U) E) [IsMarkovKernel P]
    {R R₁ : Set E} (hR : MeasurableSet R) (hR₁ : MeasurableSet R₁)
    {M₂ : ℝ} (hEC : EmbeddedCycleBound P R R₁ M₂)
    (u_n : ℕ → E → U) (hu_n : ∀ n, Measurable (u_n n)) (u : E → U) (hu : Measurable u)
    (hconv : ControlKernelConverges P u_n hu_n u hu)
    {x : E} (hx : x ∈ R) :
    Tendsto
      (fun n ↦ ⨆ B : {B : Set E // MeasurableSet B},
        |∫ ω, ∑ i ∈ Finset.range (returnTimeAfterExit R R₁ ω).toNat,
            B.1.indicator (fun _ ↦ (1 : ℝ)) (ω i) ∂(controlledChainLaw P (u_n n) (hu_n n) x) -
          ∫ ω, ∑ i ∈ Finset.range (returnTimeAfterExit R R₁ ω).toNat,
            B.1.indicator (fun _ ↦ (1 : ℝ)) (ω i) ∂(controlledChainLaw P u hu x)|)
      atTop (𝓝 0) := by
  have hM2_pos : 0 < M₂ := (embeddedCycleBound_iff.mp hEC).1
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N0, hN0⟩ := exists_nat_gt (4 * M₂ / ε)
  let N := max N0 1
  have hN : 1 ≤ N := le_max_right N0 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have htail_lt : 2 * (M₂ / (N : ℝ)) < ε / 2 := by
    have hlt : 4 * M₂ / ε < (N : ℝ) :=
      lt_of_lt_of_le hN0 (Nat.cast_le.mpr (le_max_left N0 1))
    have h1 : 4 * M₂ < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hlt
    rw [← mul_div_assoc, div_lt_div_iff₀ hN_pos zero_lt_two]
    linarith
  let μ_n : ℕ → Measure (Fin (N + 1) → E) := fun n ↦
    (controlledChainLaw P (u_n n) (hu_n n) x).map (prefixProj N)
  let μ : Measure (Fin (N + 1) → E) := (controlledChainLaw P u hu x).map (prefixProj N)
  have hpref : Tendsto (fun n ↦ (N : ℝ) * (tvDist (μ_n n) μ / 2)) atTop (𝓝 0) := by
    simpa using (tendsto_prefixLaw_tvDist P u_n hu_n u hu hconv N x).const_mul (N : ℝ)
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hpref) (ε / 2) (div_pos hε zero_lt_two)
  refine ⟨K, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.iSup_nonneg fun _ ↦ abs_nonneg _)]
  have hpref_n : (N : ℝ) * (tvDist (μ_n n) μ / 2) < ε / 2 := by
    have h1 := hK n hn
    rwa [Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg hN_pos.le (div_nonneg tvDist_nonneg zero_le_two))] at h1
  have hsup_le : (⨆ B : {B : Set E // MeasurableSet B},
      |∫ ω, ∑ i ∈ Finset.range (returnTimeAfterExit R R₁ ω).toNat,
          B.1.indicator (fun _ ↦ (1 : ℝ)) (ω i) ∂(controlledChainLaw P (u_n n) (hu_n n) x) -
        ∫ ω, ∑ i ∈ Finset.range (returnTimeAfterExit R R₁ ω).toNat,
          B.1.indicator (fun _ ↦ (1 : ℝ)) (ω i) ∂(controlledChainLaw P u hu x)|) ≤
      2 * (M₂ / (N : ℝ)) + (N : ℝ) * (tvDist (μ_n n) μ / 2) :=
    ciSup_le fun B ↦
      abs_cycleSum_indicator_sub_le P hR hR₁ hEC (u_n n) (hu_n n) u hu hx B.2 hN
  linarith

/-- Specialization of Proposition 5 (`f_n = f ≡ 1`): expected cycle lengths converge for every
`x ∈ R` under `(EC)` and `(m1)`. -/
theorem tendsto_cycleLength_integral [MeasurableSpace.CountablyGenerated E]
    (P : Kernel (E × U) E) [IsMarkovKernel P]
    {R R₁ : Set E} (hR : MeasurableSet R) (hR₁ : MeasurableSet R₁)
    {M₂ : ℝ} (hEC : EmbeddedCycleBound P R R₁ M₂)
    (u_n : ℕ → E → U) (hu_n : ∀ n, Measurable (u_n n)) (u : E → U) (hu : Measurable u)
    (hconv : ControlKernelConverges P u_n hu_n u hu)
    {x : E} (hx : x ∈ R) :
    Tendsto
      (fun n ↦ ∫ ω, ((returnTimeAfterExit R R₁ ω).toNat : ℝ)
        ∂(controlledChainLaw P (u_n n) (hu_n n) x))
      atTop
      (𝓝 (∫ ω, ((returnTimeAfterExit R R₁ ω).toNat : ℝ) ∂(controlledChainLaw P u hu x))) := by
  have h := tendsto_cycleSum_integral P hR hR₁ hEC u_n hu_n u hu hconv
    (fun _ _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ)) (M_f := 1)
    (fun _ ↦ measurable_const) (fun _ _ ↦ by norm_num) (fun _ ↦ tendsto_const_nhds) hx
  simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] using h

end CycleSumStability

end Papers.arxiv_2412_00587
