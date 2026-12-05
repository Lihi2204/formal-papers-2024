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

public import Papers.arxiv_2412_00587.Defs
public import Papers.arxiv_2412_00587.RiskSensitiveBellman

import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Exponential-Sum Stability under Control Kernel Convergence (Proposition 3)

Formalizes Proposition 3 from Section 3 of Lukasz Stettner,
*Stability of long run functionals with respect to stationary Markov controls* (`arXiv:2412.00587`),
proving inductive convergence of finite-horizon exponential sums and uniform-in-`B` log-ratio
convergence under pointwise total-variation convergence `(m1)` of the controlled transition
kernels.

## Main declarations

* `Papers.arxiv_2412_00587.tendsto_integral_exp_sum`: Proposition 3 (inductive exponential-sum
  convergence under `(m1)`).
* `Papers.arxiv_2412_00587.tendsto_iSup_log_event_exp_ratio`: uniform-in-`B` log-ratio
  convergence.

## Source correspondence

`main.tex` (`arXiv:2412.00587`), Section 3:
* Proposition 3 (lines 325–347): `tendsto_integral_exp_sum`,
  `tendsto_iSup_log_event_exp_ratio`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2412_00587

/-! ### Proposition 3: Inductive Exponential-Sum Convergence under `(m1)` -/

private def BoundedTuple (E : Type*) [MeasurableSpace E] (k : ℕ) (r : ℝ) :
    Set (ℕ → E → ℝ) :=
  {g | ∀ i < k, Measurable (g i) ∧ ∀ y, |g i y| ≤ r}

private lemma integrable_of_meas_abs_le {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] {f : α → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ x, |f x| ≤ C) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C (Eventually.of_forall hC)

section PropositionThree

variable {E U : Type*} [MeasurableSpace E] [MeasurableSpace U]

private lemma tendsto_integral_eval_control_converges
    [MeasurableSpace.CountableOrCountablyGenerated E E]
    (P : Kernel (E × U) E) [IsMarkovKernel P]
    {u_n : ℕ → E → U} {hu_n : ∀ n, Measurable (u_n n)} {u : E → U} {hu : Measurable u}
    (hConv : ControlKernelConverges P u_n hu_n u hu)
    {δ_n : ℕ → E → ℝ} (hδ_meas : ∀ n, Measurable (δ_n n))
    (hδ_nonneg : ∀ n y, 0 ≤ δ_n n y) (hδ_le : ∀ n y, δ_n n y ≤ 1)
    (hδ_lim : ∀ y, Tendsto (fun n ↦ δ_n n y) atTop (𝓝 0))
    (j : ℕ) (x : E) :
    Tendsto (fun n ↦ ∫ ω, δ_n n (ω j) ∂(controlledChainLaw P (u_n n) (hu_n n) x)) atTop (𝓝 0) := by
  have hConv' := controlKernelConverges_iff.mp hConv
  induction j generalizing δ_n with
  | zero =>
    have heq : ∀ n, ∫ ω, δ_n n (ω 0) ∂(controlledChainLaw P (u_n n) (hu_n n) x) = δ_n n x := by
      intro n
      rw [← integral_map (φ := fun ω : ℕ → E ↦ ω 0) (f := δ_n n)
        (measurable_pi_apply 0).aemeasurable (hδ_meas n).aestronglyMeasurable,
        controlledChainLaw_def, markovChainLaw_map_eval_zero,
        integral_dirac_of_meas x (hδ_meas n)]
    simp_rw [heq]
    exact hδ_lim x
  | succ j ih =>
    have hstep : ∀ n, ∫ ω, δ_n n (ω (j + 1)) ∂(controlledChainLaw P (u_n n) (hu_n n) x) =
        ∫ ω, (∫ z, δ_n n z ∂(controlledKernel P (u_n n) (hu_n n) (ω j)))
          ∂(controlledChainLaw P (u_n n) (hu_n n) x) := by
      intro n
      set κ := controlledKernel P (u_n n) (hu_n n)
      have hpair := TauCeti.Probability.markovChainLaw_map_pair_succ (Measure.dirac x) κ j
      have hmeas_snd : Measurable (fun p : E × E ↦ δ_n n p.2) := (hδ_meas n).comp measurable_snd
      have hint_pair : Integrable (fun p : E × E ↦ δ_n n p.2)
          (((markovChainLaw (Measure.dirac x) κ).map fun ω ↦ ω j) ⊗ₘ κ) :=
        integrable_of_meas_abs_le _ hmeas_snd fun p ↦ by
          rw [abs_of_nonneg (hδ_nonneg n p.2)]; exact hδ_le n p.2
      rw [controlledChainLaw_def,
        ← integral_map (φ := fun ω : ℕ → E ↦ (ω j, ω (j + 1)))
          (f := fun p : E × E ↦ δ_n n p.2)
          ((measurable_pi_apply j).prodMk (measurable_pi_apply (j + 1))).aemeasurable
          hmeas_snd.aestronglyMeasurable,
        hpair, Measure.integral_compProd hint_pair,
        integral_map (φ := fun ω : ℕ → E ↦ ω j) (f := fun y ↦ ∫ z, δ_n n z ∂(κ y))
          (measurable_pi_apply j).aemeasurable
          (measurable_integral_kernel κ (hδ_meas n)).aestronglyMeasurable]
    let η_n : ℕ → E → ℝ := fun n y ↦ ∫ z, δ_n n z ∂(controlledKernel P u hu y)
    have hη_meas : ∀ n, Measurable (η_n n) := fun n ↦
      measurable_integral_kernel (controlledKernel P u hu) (hδ_meas n)
    have hη_nonneg : ∀ n y, 0 ≤ η_n n y := fun n y ↦ integral_nonneg fun z ↦ hδ_nonneg n z
    have hη_le : ∀ n y, η_n n y ≤ 1 := fun n y ↦ by
      calc ∫ z, δ_n n z ∂(controlledKernel P u hu y)
          ≤ ∫ _ : E, (1 : ℝ) ∂(controlledKernel P u hu y) :=
            integral_mono (integrable_of_meas_abs_le _ (hδ_meas n) fun z ↦ by
              rw [abs_of_nonneg (hδ_nonneg n z)]; exact hδ_le n z)
              (integrable_const 1) (hδ_le n)
        _ = 1 := by simp
    have hη_lim : ∀ y, Tendsto (fun n ↦ η_n n y) atTop (𝓝 0) := by
      intro y
      have hdom : Tendsto (fun n ↦ ∫ z, δ_n n z ∂(controlledKernel P u hu y)) atTop
          (𝓝 (∫ _ : E, (0 : ℝ) ∂(controlledKernel P u hu y))) :=
        tendsto_integral_of_dominated_convergence (fun _ : E ↦ (1 : ℝ))
          (fun n ↦ (hδ_meas n).aestronglyMeasurable) (integrable_const 1)
          (fun n ↦ Eventually.of_forall fun z ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (hδ_nonneg n z)]; exact hδ_le n z)
          (Eventually.of_forall fun z ↦ hδ_lim z)
      simpa [η_n] using hdom
    let tv_n : ℕ → E → ℝ := fun n y ↦
      tvDist (controlledKernel P (u_n n) (hu_n n) y) (controlledKernel P u hu y) / 2
    have htv_meas : ∀ n, Measurable (tv_n n) := fun n ↦
      (measurable_tvDist_kernels (controlledKernel P (u_n n) (hu_n n))
        (controlledKernel P u hu)).div_const 2
    have htv_nonneg : ∀ n y, 0 ≤ tv_n n y := fun _ _ ↦ div_nonneg tvDist_nonneg zero_le_two
    have htv_le : ∀ n y, tv_n n y ≤ 1 := fun n y ↦ by
      have h1 := tvDist_le_add
        (μ := controlledKernel P (u_n n) (hu_n n) y) (ν := controlledKernel P u hu y)
      have hu1 : (controlledKernel P (u_n n) (hu_n n) y).real Set.univ = 1 := probReal_univ
      have hu2 : (controlledKernel P u hu y).real Set.univ = 1 := probReal_univ
      dsimp [tv_n]; linarith
    have hdom_bound : ∀ (n : ℕ) (ω : ℕ → E),
        ∫ z, δ_n n z ∂(controlledKernel P (u_n n) (hu_n n) (ω j)) ≤
          2 * tv_n n (ω j) + η_n n (ω j) := by
      intro n ω
      have h1 := abs_integral_sub_le_mul_tvDist
        (controlledKernel P (u_n n) (hu_n n) (ω j)) (controlledKernel P u hu (ω j))
        (hδ_meas n) (C := 1) fun z ↦ by
          rw [abs_of_nonneg (hδ_nonneg n z)]; exact hδ_le n z
      have h2 := (abs_le.mp h1).2
      dsimp [tv_n, η_n] at h2 ⊢
      linarith
    have hlim_sum : Tendsto
        (fun n ↦ 2 * ∫ ω, tv_n n (ω j) ∂(controlledChainLaw P (u_n n) (hu_n n) x) +
          ∫ ω, η_n n (ω j) ∂(controlledChainLaw P (u_n n) (hu_n n) x)) atTop (𝓝 0) := by
      have h1 := (ih htv_meas htv_nonneg htv_le hConv').const_mul 2
      have h2 := ih hη_meas hη_nonneg hη_le hη_lim
      simpa using h1.add h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_sum
      (fun n ↦ integral_nonneg fun ω ↦ hδ_nonneg n (ω (j + 1))) fun n ↦ ?_
    rw [hstep n]
    have hint1 : Integrable (fun ω ↦ ∫ z, δ_n n z ∂(controlledKernel P (u_n n) (hu_n n) (ω j)))
        (controlledChainLaw P (u_n n) (hu_n n) x) :=
      integrable_of_meas_abs_le (controlledChainLaw P (u_n n) (hu_n n) x)
        ((measurable_integral_kernel (controlledKernel P (u_n n) (hu_n n)) (hδ_meas n)).comp
          (measurable_pi_apply j))
        (C := 1) fun ω ↦ by
          rw [abs_of_nonneg (integral_nonneg fun z ↦ hδ_nonneg n z)]
          calc ∫ z, δ_n n z ∂(controlledKernel P (u_n n) (hu_n n) (ω j))
              ≤ ∫ _ : E, (1 : ℝ) ∂(controlledKernel P (u_n n) (hu_n n) (ω j)) :=
                integral_mono (integrable_of_meas_abs_le _ (hδ_meas n) fun z ↦ by
                  rw [abs_of_nonneg (hδ_nonneg n z)]; exact hδ_le n z)
                  (integrable_const 1) (hδ_le n)
            _ = 1 := by simp
    have htv_int : Integrable (fun ω ↦ tv_n n (ω j))
        (controlledChainLaw P (u_n n) (hu_n n) x) :=
      integrable_of_meas_abs_le (controlledChainLaw P (u_n n) (hu_n n) x)
        ((htv_meas n).comp (measurable_pi_apply j)) (C := 1) fun ω ↦ by
          rw [abs_of_nonneg (htv_nonneg n _)]; exact htv_le n _
    have hη_int : Integrable (fun ω ↦ η_n n (ω j))
        (controlledChainLaw P (u_n n) (hu_n n) x) :=
      integrable_of_meas_abs_le (controlledChainLaw P (u_n n) (hu_n n) x)
        ((hη_meas n).comp (measurable_pi_apply j)) (C := 1) fun ω ↦ by
          rw [abs_of_nonneg (hη_nonneg n _)]; exact hη_le n _
    have hint2 : Integrable (fun ω ↦ 2 * tv_n n (ω j) + η_n n (ω j))
        (controlledChainLaw P (u_n n) (hu_n n) x) :=
      (htv_int.const_mul 2).add hη_int
    calc ∫ ω, (∫ z, δ_n n z ∂(controlledKernel P (u_n n) (hu_n n) (ω j)))
          ∂(controlledChainLaw P (u_n n) (hu_n n) x)
        ≤ ∫ ω, (2 * tv_n n (ω j) + η_n n (ω j))
            ∂(controlledChainLaw P (u_n n) (hu_n n) x) :=
          integral_mono hint1 hint2 (hdom_bound n)
      _ = 2 * ∫ ω, tv_n n (ω j) ∂(controlledChainLaw P (u_n n) (hu_n n) x) +
            ∫ ω, η_n n (ω j) ∂(controlledChainLaw P (u_n n) (hu_n n) x) := by
          rw [integral_add (htv_int.const_mul 2) hη_int, integral_const_mul]

private lemma boundedTuple_iSup_bddAbove
    (μ₁ μ₂ : Measure (ℕ → E)) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (k : ℕ) (r : ℝ) :
    BddAbove (Set.range fun g : ℕ → E → ℝ ↦
      ⨆ (_ : g ∈ BoundedTuple E k r),
        |∫ ω, Real.exp (∑ i ∈ Finset.range k, g i (ω i)) ∂μ₁ -
          ∫ ω, Real.exp (∑ i ∈ Finset.range k, g i (ω i)) ∂μ₂|) := by
  refine ⟨2 * Real.exp ((k : ℝ) * r), ?_⟩
  rintro _ ⟨g, rfl⟩
  by_cases hg : g ∈ BoundedTuple E k r
  · simp only [ciSup_pos hg]
    have hbound_int : ∀ μ : Measure (ℕ → E), [IsProbabilityMeasure μ] →
        |∫ ω, Real.exp (∑ i ∈ Finset.range k, g i (ω i)) ∂μ| ≤ Real.exp ((k : ℝ) * r) := by
      intro μ _
      have hb := integral_exp_finset_sum_bounds μ k
        (fun i hi ↦ (hg i hi).1) (fun i hi ↦ (hg i hi).2)
      rw [abs_of_pos (integral_exp_pos hb.1)]
      exact hb.2.2
    calc |∫ ω, Real.exp (∑ i ∈ Finset.range k, g i (ω i)) ∂μ₁ -
            ∫ ω, Real.exp (∑ i ∈ Finset.range k, g i (ω i)) ∂μ₂|
        ≤ |∫ ω, Real.exp (∑ i ∈ Finset.range k, g i (ω i)) ∂μ₁| +
          |∫ ω, Real.exp (∑ i ∈ Finset.range k, g i (ω i)) ∂μ₂| := abs_sub _ _
      _ ≤ 2 * Real.exp ((k : ℝ) * r) := by linarith [hbound_int μ₁, hbound_int μ₂]
  · simp only [ciSup_neg hg, Real.sSup_empty]
    exact mul_nonneg two_pos.le (Real.exp_nonneg _)

private lemma exp_sum_reduction_step
    (P : Kernel (E × U) E) [IsMarkovKernel P] (v : E → U) (hv : Measurable v)
    {k : ℕ} (hk : 1 ≤ k) {g : ℕ → E → ℝ} {r : ℝ} (hg : g ∈ BoundedTuple E (k + 1) r) (x : E) :
    ∫ ω, Real.exp (∑ i ∈ Finset.range (k + 1), g i (ω i)) ∂(controlledChainLaw P v hv x) =
      ∫ ω, Real.exp (∑ i ∈ Finset.range (k - 1), g i (ω i) +
        (g (k - 1) (ω (k - 1)) +
          Real.log (∫ z, Real.exp (g k z) ∂(controlledKernel P v hv (ω (k - 1))))))
        ∂(controlledChainLaw P v hv x) := by
  have hr : 0 ≤ r := le_trans (abs_nonneg _) ((hg 0 (by omega)).2 x)
  set κ := controlledKernel P v hv
  set m := k - 1
  have hmk : m + 1 = k := Nat.sub_add_cancel hk
  have hshift := Measure.markovChainLaw_map_prefix_shift_iterate_eq_compProd (Measure.dirac x) κ m
  have hgk_meas : Measurable (g k) := (hg k (Nat.lt_succ_self k)).1
  have hgk_bdd : ∀ z, |g k z| ≤ r := (hg k (Nat.lt_succ_self k)).2
  have hsum_split : ∀ ω : ℕ → E,
      ∑ i ∈ Finset.range (k + 1), g i (ω i) =
        ∑ i ∈ Finset.range m, g i (ω i) + (g m (ω m) + g k ((shift E)^[m] ω 1)) := by
    intro ω
    have h1 : (shift E)^[m] ω 1 = ω k := by simp [shift_iterate_apply]; congr 1; omega
    rw [h1, ← hmk, Finset.sum_range_succ, Finset.sum_range_succ]
    ring
  let Ψ : (Fin (m + 1) → E) × (ℕ → E) → ℝ := fun p ↦
    Real.exp ((∑ i : Fin m, g i.1 (p.1 i.castSucc)) + (g m (p.1 (Fin.last m)) + g k (p.2 1)))
  have hΨ_meas : Measurable Ψ := by
    refine Real.measurable_exp.comp (((Finset.measurable_sum Finset.univ fun (i : Fin m) _ ↦
      (hg i.1 (by omega)).1.comp ((measurable_pi_apply i.castSucc).comp measurable_fst))).add ?_)
    exact ((hg m (by omega)).1.comp ((measurable_pi_apply (Fin.last m)).comp measurable_fst)).add
      (hgk_meas.comp ((measurable_pi_apply 1).comp measurable_snd))
  have hΨ_bdd : ∀ p : (Fin (m + 1) → E) × (ℕ → E), |Ψ p| ≤ Real.exp (((k + 1 : ℕ) : ℝ) * r) := by
    intro p
    rw [abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.mpr ?_
    calc (∑ i : Fin m, g i.1 (p.1 i.castSucc)) + (g m (p.1 (Fin.last m)) + g k (p.2 1))
        ≤ (∑ i : Fin m, |g i.1 (p.1 i.castSucc)|) + (|g m (p.1 (Fin.last m))| + |g k (p.2 1)|) :=
          add_le_add (Finset.sum_le_sum fun _ _ ↦ le_abs_self _)
            (add_le_add (le_abs_self _) (le_abs_self _))
      _ ≤ (∑ _ : Fin m, r) + (r + r) :=
          add_le_add (Finset.sum_le_sum fun i _ ↦ (hg i.1 (by omega)).2 _)
            (add_le_add ((hg m (by omega)).2 _) (hgk_bdd _))
      _ = ((k + 1 : ℕ) : ℝ) * r := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hmkR : (m : ℝ) + 1 = (k : ℝ) := by exact_mod_cast hmk
          push_cast; nlinarith
  have hcomp_eq : (fun ω : ℕ → E ↦ Real.exp (∑ i ∈ Finset.range (k + 1), g i (ω i))) =
      fun ω : ℕ → E ↦ Ψ ((fun i : Fin (m + 1) ↦ ω i.1), (shift E)^[m] ω) := by
    ext ω
    dsimp [Ψ]
    rw [hsum_split, Fin.sum_univ_eq_sum_range (fun i ↦ g i (ω i)) m]
  rw [controlledChainLaw_def, hcomp_eq]
  rw [← integral_map
      (φ := fun ω : ℕ → E ↦ ((fun i : Fin (m + 1) ↦ ω i.1), (shift E)^[m] ω)) (f := Ψ)
      ((measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _).prodMk
        (measurable_shift_iterate m)).aemeasurable hΨ_meas.aestronglyMeasurable,
    hshift, Measure.integral_compProd (integrable_of_meas_abs_le _ hΨ_meas hΨ_bdd)]
  simp only [Kernel.comap_apply, Kernel.markovChainKernel_apply]
  have hinner_eval : ∀ w : Fin (m + 1) → E,
      ∫ ω', Ψ (w, ω') ∂(markovChainLaw (Measure.dirac (w (Fin.last m))) κ) =
        Real.exp ((∑ i : Fin m, g i.1 (w i.castSucc)) +
          (g m (w (Fin.last m)) +
            Real.log (∫ z, Real.exp (g k z) ∂(κ (w (Fin.last m)))))) := by
    intro w
    set y := w (Fin.last m)
    have hcongr : ∫ ω', Ψ (w, ω') ∂(markovChainLaw (Measure.dirac y) κ) =
        ∫ ω', Real.exp ((∑ i : Fin m, g i.1 (w i.castSucc)) + g m y) *
          Real.exp (g k (ω' 1)) ∂(markovChainLaw (Measure.dirac y) κ) := by
      refine integral_congr_ae (Eventually.of_forall fun ω' ↦ ?_)
      dsimp [Ψ, y]
      rw [← Real.exp_add]
      congr 1; ring
    rw [hcongr, integral_const_mul]
    have hmap1 : (markovChainLaw (Measure.dirac y) κ).map (fun ω' : ℕ → E ↦ ω' 1) = κ y := by
      rw [Measure.markovChainLaw_map_eval, pow_one, Measure.dirac_bind κ.measurable y]
    have hint1 : ∫ ω', Real.exp (g k (ω' 1)) ∂(markovChainLaw (Measure.dirac y) κ) =
        ∫ z, Real.exp (g k z) ∂(κ y) := by
      rw [← integral_map (φ := fun ω' : ℕ → E ↦ ω' 1) (f := fun z ↦ Real.exp (g k z))
        (measurable_pi_apply 1).aemeasurable
        (Real.measurable_exp.comp hgk_meas).aestronglyMeasurable, hmap1]
    rw [hint1]
    have hpos1 : 0 < ∫ z, Real.exp (g k z) ∂(κ y) := by
      simpa using integral_exp_pos (integrable_exp_mul (κ y) 1 hgk_meas hgk_bdd)
    conv_lhs => rhs; rw [← Real.exp_log hpos1]
    rw [← Real.exp_add]
    congr 1; ring
  simp_rw [hinner_eval]
  let Θ : (Fin (m + 1) → E) → ℝ := fun w ↦
    Real.exp ((∑ i : Fin m, g i.1 (w i.castSucc)) +
      (g m (w (Fin.last m)) + Real.log (∫ z, Real.exp (g k z) ∂(κ (w (Fin.last m))))))
  have hΘ_meas : Measurable Θ := by
    refine Real.measurable_exp.comp (((Finset.measurable_sum Finset.univ fun (i : Fin m) _ ↦
      (hg i.1 (by omega)).1.comp (measurable_pi_apply i.castSucc))).add ?_)
    exact ((hg m (by omega)).1.comp (measurable_pi_apply (Fin.last m))).add
      ((measurable_integral_kernel κ (Real.measurable_exp.comp hgk_meas)).log.comp
        (measurable_pi_apply (Fin.last m)))
  change ∫ w, Θ w ∂((markovChainLaw (Measure.dirac x) κ).map fun ω (i : Fin (m + 1)) ↦ ω i.1) = _
  rw [integral_map (φ := fun ω : ℕ → E ↦ fun i : Fin (m + 1) ↦ ω i.1) (f := Θ)
    (measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _).aemeasurable
    hΘ_meas.aestronglyMeasurable]
  congr with ω
  dsimp [Θ]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ g i (ω i)) m, ← hmk]

private lemma tendsto_iSup_integral_exp_sum
    [MeasurableSpace.CountableOrCountablyGenerated E E]
    (P : Kernel (E × U) E) [IsMarkovKernel P]
    {u_n : ℕ → E → U} {hu_n : ∀ n, Measurable (u_n n)} {u : E → U} {hu : Measurable u}
    (hConv : ControlKernelConverges P u_n hu_n u hu)
    {k : ℕ} (hk : 1 ≤ k) {r : ℝ} (hr : 0 ≤ r) (x : E) :
    Tendsto
      (fun n ↦
        ⨆ (g : ℕ → E → ℝ) (_ : g ∈ BoundedTuple E k r),
          |∫ ω, Real.exp (∑ i ∈ Finset.range k, g i (ω i))
              ∂(controlledChainLaw P (u_n n) (hu_n n) x) -
            ∫ ω, Real.exp (∑ i ∈ Finset.range k, g i (ω i))
              ∂(controlledChainLaw P u hu x)|)
      atTop (𝓝 0) := by
  induction k, hk using Nat.le_induction generalizing r with
  | base =>
    have hzero : ∀ n,
        (⨆ (g : ℕ → E → ℝ) (_ : g ∈ BoundedTuple E 1 r),
          |∫ ω, Real.exp (∑ i ∈ Finset.range 1, g i (ω i))
              ∂(controlledChainLaw P (u_n n) (hu_n n) x) -
            ∫ ω, Real.exp (∑ i ∈ Finset.range 1, g i (ω i))
              ∂(controlledChainLaw P u hu x)|) = 0 := by
      intro n
      have h0 : ∀ g ∈ BoundedTuple E 1 r,
          |∫ ω, Real.exp (∑ i ∈ Finset.range 1, g i (ω i))
              ∂(controlledChainLaw P (u_n n) (hu_n n) x) -
            ∫ ω, Real.exp (∑ i ∈ Finset.range 1, g i (ω i))
              ∂(controlledChainLaw P u hu x)| = 0 := by
        intro g hg
        simp only [Finset.range_one, Finset.sum_singleton]
        have hmeas0 : Measurable (fun y : E ↦ Real.exp (g 0 y)) :=
          Real.measurable_exp.comp (hg 0 zero_lt_one).1
        have hev : ∀ (v : E → U) (hv : Measurable v),
            ∫ ω, Real.exp (g 0 (ω 0)) ∂(controlledChainLaw P v hv x) = Real.exp (g 0 x) := by
          intro v hv
          rw [← integral_map (φ := fun ω : ℕ → E ↦ ω 0) (f := fun y ↦ Real.exp (g 0 y))
            (measurable_pi_apply 0).aemeasurable hmeas0.aestronglyMeasurable,
            controlledChainLaw_def, markovChainLaw_map_eval_zero,
            integral_dirac_of_meas x hmeas0]
        rw [hev (u_n n) (hu_n n), hev u hu, sub_self, abs_zero]
      refine le_antisymm (ciSup_le fun g ↦ ?_) (Real.iSup_nonneg fun g ↦ ?_)
      · by_cases hg : g ∈ BoundedTuple E 1 r
        · rw [ciSup_pos hg, h0 g hg]
        · rw [ciSup_neg hg, Real.sSup_empty]
      · by_cases hg : g ∈ BoundedTuple E 1 r
        · rw [ciSup_pos hg, h0 g hg]
        · rw [ciSup_neg hg, Real.sSup_empty]
    simp_rw [hzero]
    exact tendsto_const_nhds
  | succ k hk ih =>
    set m := k - 1
    have hmk : m + 1 = k := Nat.sub_add_cancel hk
    let tv_n : ℕ → E → ℝ := fun n y ↦
      tvDist (controlledKernel P (u_n n) (hu_n n) y) (controlledKernel P u hu y) / 2
    have htv_meas : ∀ n, Measurable (tv_n n) := fun n ↦
      (measurable_tvDist_kernels (controlledKernel P (u_n n) (hu_n n))
        (controlledKernel P u hu)).div_const 2
    have htv_nonneg : ∀ n y, 0 ≤ tv_n n y := fun _ _ ↦ div_nonneg tvDist_nonneg zero_le_two
    have htv_le : ∀ n y, tv_n n y ≤ 1 := fun n y ↦ by
      have h1 := tvDist_le_add
        (μ := controlledKernel P (u_n n) (hu_n n) y) (ν := controlledKernel P u hu y)
      have hu1 : (controlledKernel P (u_n n) (hu_n n) y).real Set.univ = 1 := probReal_univ
      have hu2 : (controlledKernel P u hu y).real Set.univ = 1 := probReal_univ
      dsimp [tv_n]; linarith
    have htv_lim := tendsto_integral_eval_control_converges P hConv htv_meas htv_nonneg htv_le
      (controlKernelConverges_iff.mp hConv) m x
    let C₁ : ℝ := Real.exp ((k : ℝ) * (2 * r)) * (2 * Real.exp (2 * r))
    have hC₁_nonneg : 0 ≤ C₁ :=
      mul_nonneg (Real.exp_nonneg _) (mul_nonneg two_pos.le (Real.exp_nonneg _))
    have hbound_n : ∀ n,
        (⨆ (g : ℕ → E → ℝ) (_ : g ∈ BoundedTuple E (k + 1) r),
          |∫ ω, Real.exp (∑ i ∈ Finset.range (k + 1), g i (ω i))
              ∂(controlledChainLaw P (u_n n) (hu_n n) x) -
            ∫ ω, Real.exp (∑ i ∈ Finset.range (k + 1), g i (ω i))
              ∂(controlledChainLaw P u hu x)|) ≤
        C₁ * (∫ ω, tv_n n (ω m) ∂(controlledChainLaw P (u_n n) (hu_n n) x)) +
          (⨆ (g' : ℕ → E → ℝ) (_ : g' ∈ BoundedTuple E k (2 * r)),
            |∫ ω, Real.exp (∑ i ∈ Finset.range k, g' i (ω i))
                ∂(controlledChainLaw P (u_n n) (hu_n n) x) -
              ∫ ω, Real.exp (∑ i ∈ Finset.range k, g' i (ω i))
                ∂(controlledChainLaw P u hu x)|) := by
      intro n
      have hIH_bdd := boundedTuple_iSup_bddAbove
        (controlledChainLaw P (u_n n) (hu_n n) x) (controlledChainLaw P u hu x) k (2 * r)
      refine ciSup_le fun g ↦ ?_
      by_cases hg : g ∈ BoundedTuple E (k + 1) r
      · simp only [ciSup_pos hg]
        rw [exp_sum_reduction_step P (u_n n) (hu_n n) hk hg x,
          exp_sum_reduction_step P u hu hk hg x]
        let gn : ℕ → E → ℝ := fun i y ↦ if i = m then
          g m y + Real.log (∫ z, Real.exp (g k z) ∂(controlledKernel P (u_n n) (hu_n n) y))
          else g i y
        let g₀ : ℕ → E → ℝ := fun i y ↦ if i = m then
          g m y + Real.log (∫ z, Real.exp (g k z) ∂(controlledKernel P u hu y))
          else g i y
        have hgk_meas := (hg k (Nat.lt_succ_self k)).1
        have hgk_bdd := (hg k (Nat.lt_succ_self k)).2
        have hlog_ker_mem : ∀ (v : E → U) (hv : Measurable v),
            (fun i y ↦ if i = m then
              g m y + Real.log (∫ z, Real.exp (g k z) ∂(controlledKernel P v hv y)) else g i y) ∈
              BoundedTuple E k (2 * r) := by
          intro v hv i hi
          dsimp only
          split_ifs with him
          · subst him
            refine ⟨(hg m (by omega)).1.add
              ((measurable_integral_kernel (controlledKernel P v hv)
                (Real.measurable_exp.comp hgk_meas)).log), fun y ↦ ?_⟩
            have ⟨hlo, hhi⟩ := log_integral_exp_bounds
              (controlledKernel P v hv y) 1 hgk_meas hgk_bdd
            simp only [abs_one, one_mul] at hlo hhi
            have hlog_abs : |Real.log (∫ z, Real.exp (g k z) ∂(controlledKernel P v hv y))| ≤ r :=
              abs_le.mpr ⟨by linarith, hhi⟩
            calc |g m y + Real.log (∫ z, Real.exp (g k z) ∂(controlledKernel P v hv y))|
                ≤ |g m y| + |Real.log (∫ z, Real.exp (g k z) ∂(controlledKernel P v hv y))| :=
                  abs_add_le _ _
              _ ≤ r + r := add_le_add ((hg m (by omega)).2 y) hlog_abs
              _ = 2 * r := by ring
          · exact ⟨(hg i (by omega)).1, fun y ↦ le_trans ((hg i (by omega)).2 y) (by linarith)⟩
        have hg₀_mem : g₀ ∈ BoundedTuple E k (2 * r) := hlog_ker_mem u hu
        have hgn_mem : gn ∈ BoundedTuple E k (2 * r) := hlog_ker_mem (u_n n) (hu_n n)
        have hsum_ker_eq : ∀ (v : E → U) (hv : Measurable v) (ω : ℕ → E),
            ∑ i ∈ Finset.range k, (if i = m then
              g m (ω i) + Real.log (∫ z, Real.exp (g k z) ∂(controlledKernel P v hv (ω i)))
              else g i (ω i)) =
            ∑ i ∈ Finset.range (k - 1), g i (ω i) +
              (g (k - 1) (ω (k - 1)) +
                Real.log (∫ z, Real.exp (g k z) ∂(controlledKernel P v hv (ω (k - 1))))) := by
          intro v hv ω
          rw [show Finset.range k = Finset.range (m + 1) by rw [hmk], Finset.sum_range_succ,
            Finset.sum_congr rfl fun i hi ↦ ite_eq_right_iff.mpr fun h ↦
              absurd h (Finset.mem_range.mp hi).ne,
            ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        have hsum_gn : ∀ ω : ℕ → E, ∑ i ∈ Finset.range k, gn i (ω i) =
            ∑ i ∈ Finset.range (k - 1), g i (ω i) +
              (g (k - 1) (ω (k - 1)) +
                Real.log (∫ z, Real.exp (g k z)
                  ∂(controlledKernel P (u_n n) (hu_n n) (ω (k - 1))))) :=
          hsum_ker_eq (u_n n) (hu_n n)
        have hsum_g₀ : ∀ ω : ℕ → E, ∑ i ∈ Finset.range k, g₀ i (ω i) =
            ∑ i ∈ Finset.range (k - 1), g i (ω i) +
              (g (k - 1) (ω (k - 1)) +
                Real.log (∫ z, Real.exp (g k z) ∂(controlledKernel P u hu (ω (k - 1))))) :=
          hsum_ker_eq u hu
        simp_rw [← hsum_gn, ← hsum_g₀]
        have hdiff_pt : ∀ y, |gn m y - g₀ m y| ≤ (2 * Real.exp (2 * r)) * tv_n n y := by
          intro y
          dsimp [gn, g₀]
          rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
            add_sub_add_left_eq_sub]
          set A := ∫ z, Real.exp (g k z) ∂(controlledKernel P (u_n n) (hu_n n) y)
          set B := ∫ z, Real.exp (g k z) ∂(controlledKernel P u hu y)
          have hA_lo : Real.exp (-r) ≤ A := by
            have h := (log_integral_exp_bounds (controlledKernel P (u_n n) (hu_n n) y)
              1 hgk_meas hgk_bdd).1
            simp only [abs_one, one_mul, neg_mul] at h
            have hpos := integral_exp_pos
              (integrable_exp_mul (controlledKernel P (u_n n) (hu_n n) y) 1 hgk_meas hgk_bdd)
            simp only [one_mul] at hpos
            dsimp [A]
            rw [← Real.exp_log hpos]
            exact Real.exp_le_exp.mpr h
          have hB_lo : Real.exp (-r) ≤ B := by
            have h := (log_integral_exp_bounds (controlledKernel P u hu y) 1 hgk_meas hgk_bdd).1
            simp only [abs_one, one_mul, neg_mul] at h
            have hpos := integral_exp_pos
              (integrable_exp_mul (controlledKernel P u hu y) 1 hgk_meas hgk_bdd)
            simp only [one_mul] at hpos
            dsimp [B]
            rw [← Real.exp_log hpos]
            exact Real.exp_le_exp.mpr h
          have hAB : |A - B| ≤ Real.exp r * (2 * tv_n n y) := by
            have h1 := abs_integral_sub_le_mul_tvDist
              (controlledKernel P (u_n n) (hu_n n) y) (controlledKernel P u hu y)
              (Real.measurable_exp.comp hgk_meas) (C := Real.exp r) fun z ↦ by
                dsimp
                rw [abs_of_pos (Real.exp_pos _)]
                exact Real.exp_le_exp.mpr (le_trans (le_abs_self _) (hgk_bdd z))
            dsimp [A, B, tv_n] at h1 ⊢
            linarith
          have hlog := abs_log_sub_le_of_lower_bound (Real.exp_pos (-r)) hA_lo hB_lo
          rw [one_div, ← Real.exp_neg, neg_neg] at hlog
          calc |Real.log A - Real.log B| ≤ Real.exp r * |A - B| := hlog
            _ ≤ Real.exp r * (Real.exp r * (2 * tv_n n y)) :=
                mul_le_mul_of_nonneg_left hAB (Real.exp_nonneg _)
            _ = (2 * Real.exp (2 * r)) * tv_n n y := by
                rw [show 2 * r = r + r by ring, Real.exp_add]; ring
        have hterm1 : |∫ ω, Real.exp (∑ i ∈ Finset.range k, gn i (ω i))
              ∂(controlledChainLaw P (u_n n) (hu_n n) x) -
            ∫ ω, Real.exp (∑ i ∈ Finset.range k, g₀ i (ω i))
              ∂(controlledChainLaw P (u_n n) (hu_n n) x)| ≤
            C₁ * ∫ ω, tv_n n (ω m) ∂(controlledChainLaw P (u_n n) (hu_n n) x) := by
          have hint_gn := (integral_exp_finset_sum_bounds
            (controlledChainLaw P (u_n n) (hu_n n) x) k
            (fun i hi ↦ (hgn_mem i hi).1) (fun i hi ↦ (hgn_mem i hi).2)).1
          have hint_g₀ := (integral_exp_finset_sum_bounds
            (controlledChainLaw P (u_n n) (hu_n n) x) k
            (fun i hi ↦ (hg₀_mem i hi).1) (fun i hi ↦ (hg₀_mem i hi).2)).1
          rw [← integral_sub hint_gn hint_g₀]
          calc |∫ ω, (Real.exp (∑ i ∈ Finset.range k, gn i (ω i)) -
                  Real.exp (∑ i ∈ Finset.range k, g₀ i (ω i)))
                ∂(controlledChainLaw P (u_n n) (hu_n n) x)|
              ≤ ∫ ω, |Real.exp (∑ i ∈ Finset.range k, gn i (ω i)) -
                  Real.exp (∑ i ∈ Finset.range k, g₀ i (ω i))|
                ∂(controlledChainLaw P (u_n n) (hu_n n) x) :=
                abs_integral_le_integral_abs
            _ ≤ ∫ ω, C₁ * tv_n n (ω m) ∂(controlledChainLaw P (u_n n) (hu_n n) x) := by
                refine integral_mono (hint_gn.sub hint_g₀).abs
                  ((integrable_of_meas_abs_le (controlledChainLaw P (u_n n) (hu_n n) x)
                    ((htv_meas n).comp (measurable_pi_apply m)) (C := 1) fun ω ↦ by
                      dsimp; rw [abs_of_nonneg (htv_nonneg n _)]; exact htv_le n _).const_mul C₁)
                  fun ω ↦ ?_
                set S₁ := ∑ i ∈ Finset.range k, gn i (ω i)
                set S₂ := ∑ i ∈ Finset.range k, g₀ i (ω i)
                have hS₁ : S₁ ≤ (k : ℝ) * (2 * r) := le_trans (le_abs_self _)
                  (abs_finset_sum_eval_le k (fun i hi ↦ (hgn_mem i hi).2) ω)
                have hS₂ : S₂ ≤ (k : ℝ) * (2 * r) := le_trans (le_abs_self _)
                  (abs_finset_sum_eval_le k (fun i hi ↦ (hg₀_mem i hi).2) ω)
                have hS_diff : |S₁ - S₂| ≤ (2 * Real.exp (2 * r)) * tv_n n (ω m) := by
                  dsimp [S₁, S₂]
                  rw [← hmk, Finset.sum_range_succ, Finset.sum_range_succ]
                  have heq_init : ∑ i ∈ Finset.range m, gn i (ω i) =
                      ∑ i ∈ Finset.range m, g₀ i (ω i) :=
                    Finset.sum_congr rfl fun i hi ↦ by
                      dsimp [gn, g₀]
                      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (Finset.mem_range.mp hi).ne),
                        ite_eq_right_iff.mpr (fun h ↦ absurd h (Finset.mem_range.mp hi).ne)]
                  rw [heq_init, add_sub_add_left_eq_sub]
                  exact hdiff_pt (ω m)
                have hexp_lip_gen : ∀ a b : ℝ, a ≤ (k : ℝ) * (2 * r) → b ≤ (k : ℝ) * (2 * r) →
                    |Real.exp a - Real.exp b| ≤ Real.exp ((k : ℝ) * (2 * r)) * |a - b| := by
                  intro a b ha hb
                  wlog hle : a ≤ b generalizing a b
                  · rw [abs_sub_comm (Real.exp a), abs_sub_comm a]
                    exact this b a hb ha (le_of_not_ge hle)
                  rw [abs_sub_comm (Real.exp a),
                    abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hle)),
                    abs_sub_comm a b, abs_of_nonneg (sub_nonneg.mpr hle)]
                  have h1 := Real.add_one_le_exp (-(b - a))
                  have h2 : 1 - Real.exp (-(b - a)) ≤ b - a := by linarith
                  have hmul := mul_le_mul_of_nonneg_left h2 (Real.exp_pos b).le
                  have hid : Real.exp b * (1 - Real.exp (-(b - a))) = Real.exp b - Real.exp a := by
                    rw [mul_sub, mul_one, ← Real.exp_add]
                    congr 1; ring_nf
                  rw [hid] at hmul
                  exact hmul.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hb)
                    (sub_nonneg.mpr hle))
                have hexp_lip := hexp_lip_gen S₁ S₂ hS₁ hS₂
                dsimp [C₁]
                calc |Real.exp S₁ - Real.exp S₂|
                    ≤ Real.exp ((k : ℝ) * (2 * r)) * |S₁ - S₂| := hexp_lip
                  _ ≤ Real.exp ((k : ℝ) * (2 * r)) * ((2 * Real.exp (2 * r)) * tv_n n (ω m)) :=
                      mul_le_mul_of_nonneg_left hS_diff (Real.exp_nonneg _)
                  _ = Real.exp ((k : ℝ) * (2 * r)) * (2 * Real.exp (2 * r)) *
                      tv_n n (ω m) := by ring
            _ = C₁ * ∫ ω, tv_n n (ω m) ∂(controlledChainLaw P (u_n n) (hu_n n) x) :=
                integral_const_mul _ _
        have hterm2 : |∫ ω, Real.exp (∑ i ∈ Finset.range k, g₀ i (ω i))
              ∂(controlledChainLaw P (u_n n) (hu_n n) x) -
            ∫ ω, Real.exp (∑ i ∈ Finset.range k, g₀ i (ω i))
              ∂(controlledChainLaw P u hu x)| ≤
            ⨆ (g' : ℕ → E → ℝ) (_ : g' ∈ BoundedTuple E k (2 * r)),
              |∫ ω, Real.exp (∑ i ∈ Finset.range k, g' i (ω i))
                  ∂(controlledChainLaw P (u_n n) (hu_n n) x) -
                ∫ ω, Real.exp (∑ i ∈ Finset.range k, g' i (ω i))
                  ∂(controlledChainLaw P u hu x)| := by
          have hle := le_ciSup hIH_bdd g₀
          simpa only [ciSup_pos hg₀_mem] using hle
        calc |∫ ω, Real.exp (∑ i ∈ Finset.range k, gn i (ω i))
                ∂(controlledChainLaw P (u_n n) (hu_n n) x) -
              ∫ ω, Real.exp (∑ i ∈ Finset.range k, g₀ i (ω i))
                ∂(controlledChainLaw P u hu x)|
            ≤ |∫ ω, Real.exp (∑ i ∈ Finset.range k, gn i (ω i))
                  ∂(controlledChainLaw P (u_n n) (hu_n n) x) -
                ∫ ω, Real.exp (∑ i ∈ Finset.range k, g₀ i (ω i))
                  ∂(controlledChainLaw P (u_n n) (hu_n n) x)| +
              |∫ ω, Real.exp (∑ i ∈ Finset.range k, g₀ i (ω i))
                  ∂(controlledChainLaw P (u_n n) (hu_n n) x) -
                ∫ ω, Real.exp (∑ i ∈ Finset.range k, g₀ i (ω i))
                  ∂(controlledChainLaw P u hu x)| := abs_sub_le _ _ _
          _ ≤ C₁ * (∫ ω, tv_n n (ω m) ∂(controlledChainLaw P (u_n n) (hu_n n) x)) +
                ⨆ (g' : ℕ → E → ℝ) (_ : g' ∈ BoundedTuple E k (2 * r)),
                  |∫ ω, Real.exp (∑ i ∈ Finset.range k, g' i (ω i))
                      ∂(controlledChainLaw P (u_n n) (hu_n n) x) -
                    ∫ ω, Real.exp (∑ i ∈ Finset.range k, g' i (ω i))
                      ∂(controlledChainLaw P u hu x)| := add_le_add hterm1 hterm2
      · simp only [ciSup_neg hg, Real.sSup_empty]
        refine add_nonneg (mul_nonneg hC₁_nonneg (integral_nonneg fun ω ↦ htv_nonneg n (ω m)))
          (Real.iSup_nonneg fun g' ↦ ?_)
        by_cases hg' : g' ∈ BoundedTuple E k (2 * r)
        · simp only [ciSup_pos hg']; exact abs_nonneg _
        · simp only [ciSup_neg hg', Real.sSup_empty]; exact le_rfl
    have hlim_rhs : Tendsto (fun n ↦
        C₁ * (∫ ω, tv_n n (ω m) ∂(controlledChainLaw P (u_n n) (hu_n n) x)) +
          ⨆ (g' : ℕ → E → ℝ) (_ : g' ∈ BoundedTuple E k (2 * r)),
            |∫ ω, Real.exp (∑ i ∈ Finset.range k, g' i (ω i))
                ∂(controlledChainLaw P (u_n n) (hu_n n) x) -
              ∫ ω, Real.exp (∑ i ∈ Finset.range k, g' i (ω i))
                ∂(controlledChainLaw P u hu x)|) atTop (𝓝 0) := by
      simpa using (htv_lim.const_mul C₁).add (ih (mul_nonneg two_pos.le hr))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_rhs
      (fun n ↦ Real.iSup_nonneg fun g ↦ ?_) hbound_n
    by_cases hg : g ∈ BoundedTuple E (k + 1) r
    · simp only [ciSup_pos hg]; exact abs_nonneg _
    · simp only [ciSup_neg hg, Real.sSup_empty]; exact le_rfl

/-- **Proposition 3 (Part 1, Inductive Exponential-Sum Convergence under `(m1)`):**
Under `ControlKernelConverges P u_n hu_n u hu`, for any `k ≥ 1`, `r ≥ 0`, and uniformly bounded
measurable sequences `f_n i n → f i` pointwise,
`E_x^{u_n}[exp(∑_{i<k} f_i^n(X_i^{u_n}))] → E_x^u[exp(∑_{i<k} f_i(X_i^u))]` as `n → ∞`. -/
theorem tendsto_integral_exp_sum
    [MeasurableSpace.CountableOrCountablyGenerated E E]
    (P : Kernel (E × U) E) [IsMarkovKernel P]
    {u_n : ℕ → E → U} {hu_n : ∀ n, Measurable (u_n n)} {u : E → U} {hu : Measurable u}
    (hConv : ControlKernelConverges P u_n hu_n u hu)
    {k : ℕ} (hk : 1 ≤ k) {r : ℝ} (hr : 0 ≤ r)
    {f_n : ℕ → ℕ → E → ℝ} {f : ℕ → E → ℝ}
    (hf_n_meas : ∀ i n, Measurable (f_n i n))
    (hf_n_bdd : ∀ i n y, |f_n i n y| ≤ r)
    (hf_lim : ∀ i y, Tendsto (fun n ↦ f_n i n y) atTop (𝓝 (f i y))) (x : E) :
    Tendsto
      (fun n ↦
        ∫ ω, Real.exp (∑ i ∈ Finset.range k, f_n i n (ω i))
          ∂(controlledChainLaw P (u_n n) (hu_n n) x))
      atTop
      (𝓝
        (∫ ω, Real.exp (∑ i ∈ Finset.range k, f i (ω i))
          ∂(controlledChainLaw P u hu x))) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hunif := tendsto_iSup_integral_exp_sum P hConv hk hr x
  have hsum_lim : ∀ (m : ℕ) (ω : ℕ → E),
      Tendsto (fun n ↦ ∑ i ∈ Finset.range m, f_n i n (ω i)) atTop
        (𝓝 (∑ i ∈ Finset.range m, f i (ω i))) := by
    intro m ω
    induction m with
    | zero => simp
    | succ m ih_sum =>
      simp_rw [Finset.sum_range_succ]
      exact ih_sum.add (hf_lim m (ω m))
  have hfixed_lim : Tendsto
      (fun n ↦
        ∫ ω, Real.exp (∑ i ∈ Finset.range k, f_n i n (ω i))
          ∂(controlledChainLaw P u hu x))
      atTop
      (𝓝
        (∫ ω, Real.exp (∑ i ∈ Finset.range k, f i (ω i))
          ∂(controlledChainLaw P u hu x))) :=
    tendsto_integral_of_dominated_convergence (fun _ : ℕ → E ↦ Real.exp ((k : ℝ) * r))
      (fun n ↦ (Real.measurable_exp.comp
        (Finset.measurable_sum (Finset.range k) fun i _ ↦
          (hf_n_meas i n).comp (measurable_pi_apply i))).aestronglyMeasurable)
      (integrable_const _)
      (fun n ↦ Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr
          (le_trans (le_abs_self _) (abs_finset_sum_eval_le k (fun i _ ↦ hf_n_bdd i n) ω)))
      (Eventually.of_forall fun ω ↦ (Real.continuous_exp.tendsto _).comp (hsum_lim k ω))
  rw [tendsto_iff_dist_tendsto_zero] at hfixed_lim
  have hsum := hunif.add hfixed_lim
  rw [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ ↦ dist_nonneg) fun n ↦ ?_
  rw [Real.dist_eq, Real.dist_eq]
  have hmem_n : (fun i y ↦ f_n i n y) ∈ BoundedTuple E k r :=
    fun i _ ↦ ⟨hf_n_meas i n, hf_n_bdd i n⟩
  have hBDD := boundedTuple_iSup_bddAbove
    (controlledChainLaw P (u_n n) (hu_n n) x) (controlledChainLaw P u hu x) k r
  have hle1 : |∫ ω, Real.exp (∑ i ∈ Finset.range k, f_n i n (ω i))
        ∂(controlledChainLaw P (u_n n) (hu_n n) x) -
      ∫ ω, Real.exp (∑ i ∈ Finset.range k, f_n i n (ω i))
        ∂(controlledChainLaw P u hu x)| ≤
      ⨆ (g : ℕ → E → ℝ) (_ : g ∈ BoundedTuple E k r),
        |∫ ω, Real.exp (∑ i ∈ Finset.range k, g i (ω i))
            ∂(controlledChainLaw P (u_n n) (hu_n n) x) -
          ∫ ω, Real.exp (∑ i ∈ Finset.range k, g i (ω i))
            ∂(controlledChainLaw P u hu x)| := by
    have h := le_ciSup hBDD (fun i y ↦ f_n i n y)
    simpa only [ciSup_pos hmem_n] using h
  calc |∫ ω, Real.exp (∑ i ∈ Finset.range k, f_n i n (ω i))
          ∂(controlledChainLaw P (u_n n) (hu_n n) x) -
        ∫ ω, Real.exp (∑ i ∈ Finset.range k, f i (ω i))
          ∂(controlledChainLaw P u hu x)|
      ≤ |∫ ω, Real.exp (∑ i ∈ Finset.range k, f_n i n (ω i))
            ∂(controlledChainLaw P (u_n n) (hu_n n) x) -
          ∫ ω, Real.exp (∑ i ∈ Finset.range k, f_n i n (ω i))
            ∂(controlledChainLaw P u hu x)| +
        |∫ ω, Real.exp (∑ i ∈ Finset.range k, f_n i n (ω i))
            ∂(controlledChainLaw P u hu x) -
          ∫ ω, Real.exp (∑ i ∈ Finset.range k, f i (ω i))
            ∂(controlledChainLaw P u hu x)| := abs_sub_le _ _ _
    _ ≤ _ := add_le_add hle1 le_rfl

/-- **Proposition 3 (Part 2, Uniform-in-`B` Log-Ratio Convergence under `(m1)`):**
Under `ControlKernelConverges P u_n hu_n u hu`, for any `k ≥ 1`, `α : ℝ`, and `x : E`,
`sup_{B ∈ ℰ} |ln (E_x^{u_n}[exp(α ∑_{i<k} 1_B(X_i^{u_n}))] / E_x^u[exp(α ∑_{i<k} 1_B(X_i^u))])|`
converges to `0` as `n → ∞`. -/
theorem tendsto_iSup_log_event_exp_ratio
    [MeasurableSpace.CountableOrCountablyGenerated E E]
    (P : Kernel (E × U) E) [IsMarkovKernel P]
    {u_n : ℕ → E → U} {hu_n : ∀ n, Measurable (u_n n)} {u : E → U} {hu : Measurable u}
    (hConv : ControlKernelConverges P u_n hu_n u hu)
    {k : ℕ} (hk : 1 ≤ k) (α : ℝ) (x : E) :
    Tendsto
      (fun n ↦
        ⨆ (B : Set E) (_ : MeasurableSet B),
          |Real.log
            ((∫ ω, Real.exp (α * ∑ i ∈ Finset.range k, B.indicator (fun _ ↦ (1 : ℝ)) (ω i))
                ∂(controlledChainLaw P (u_n n) (hu_n n) x)) /
              (∫ ω, Real.exp (α * ∑ i ∈ Finset.range k, B.indicator (fun _ ↦ (1 : ℝ)) (ω i))
                ∂(controlledChainLaw P u hu x)))|)
      atTop (𝓝 0) := by
  have hunif := tendsto_iSup_integral_exp_sum P hConv hk (abs_nonneg α) x
  have hscale := hunif.const_mul (Real.exp ((k : ℝ) * |α|))
  rw [mul_zero] at hscale
  have hbound : ∀ n,
      0 ≤ (⨆ (B : Set E) (_ : MeasurableSet B),
            |Real.log
              ((∫ ω, Real.exp (α * ∑ i ∈ Finset.range k, B.indicator (fun _ ↦ (1 : ℝ)) (ω i))
                  ∂(controlledChainLaw P (u_n n) (hu_n n) x)) /
                (∫ ω, Real.exp (α * ∑ i ∈ Finset.range k, B.indicator (fun _ ↦ (1 : ℝ)) (ω i))
                  ∂(controlledChainLaw P u hu x)))|) ∧
      (⨆ (B : Set E) (_ : MeasurableSet B),
          |Real.log
            ((∫ ω, Real.exp (α * ∑ i ∈ Finset.range k, B.indicator (fun _ ↦ (1 : ℝ)) (ω i))
                ∂(controlledChainLaw P (u_n n) (hu_n n) x)) /
              (∫ ω, Real.exp (α * ∑ i ∈ Finset.range k, B.indicator (fun _ ↦ (1 : ℝ)) (ω i))
                ∂(controlledChainLaw P u hu x)))|) ≤
        Real.exp ((k : ℝ) * |α|) *
          ⨆ (g : ℕ → E → ℝ) (_ : g ∈ BoundedTuple E k |α|),
            |∫ ω, Real.exp (∑ i ∈ Finset.range k, g i (ω i))
                ∂(controlledChainLaw P (u_n n) (hu_n n) x) -
              ∫ ω, Real.exp (∑ i ∈ Finset.range k, g i (ω i))
                ∂(controlledChainLaw P u hu x)| := by
    intro n
    have hsup_nonneg : 0 ≤ ⨆ (g : ℕ → E → ℝ) (_ : g ∈ BoundedTuple E k |α|),
        |∫ ω, Real.exp (∑ i ∈ Finset.range k, g i (ω i))
            ∂(controlledChainLaw P (u_n n) (hu_n n) x) -
          ∫ ω, Real.exp (∑ i ∈ Finset.range k, g i (ω i))
            ∂(controlledChainLaw P u hu x)| := by
      refine Real.iSup_nonneg fun g ↦ ?_
      by_cases hg : g ∈ BoundedTuple E k |α|
      · rw [ciSup_pos hg]; exact abs_nonneg _
      · rw [ciSup_neg hg, Real.sSup_empty]
    refine ciSup_measurableSet_le (mul_nonneg (Real.exp_nonneg _) hsup_nonneg) fun B hB ↦ ?_
    refine ⟨abs_nonneg _, ?_⟩
    let gB : ℕ → E → ℝ := fun _ y ↦ α * B.indicator (fun _ ↦ (1 : ℝ)) y
    have hgB_mem : gB ∈ BoundedTuple E k |α| := by
      intro i _
      refine ⟨measurable_const.mul (measurable_const.indicator hB), fun y ↦ ?_⟩
      rw [abs_mul]
      by_cases hy : y ∈ B <;> simp [hy]
    have hsum_eq : ∀ ω : ℕ → E,
        α * ∑ i ∈ Finset.range k, B.indicator (fun _ ↦ (1 : ℝ)) (ω i) =
          ∑ i ∈ Finset.range k, gB i (ω i) := fun ω ↦ by
      dsimp [gB]; rw [Finset.mul_sum]
    have hbA := integral_exp_finset_sum_bounds
      (controlledChainLaw P (u_n n) (hu_n n) x) k
      (fun i hi ↦ (hgB_mem i hi).1) (fun i hi ↦ (hgB_mem i hi).2)
    have hbC := integral_exp_finset_sum_bounds
      (controlledChainLaw P u hu x) k
      (fun i hi ↦ (hgB_mem i hi).1) (fun i hi ↦ (hgB_mem i hi).2)
    simp_rw [hsum_eq]
    rw [Real.log_div (lt_of_lt_of_le (Real.exp_pos _) hbA.2.1).ne'
      (lt_of_lt_of_le (Real.exp_pos _) hbC.2.1).ne']
    have hlog := abs_log_sub_le_of_lower_bound (Real.exp_pos _) hbA.2.1 hbC.2.1
    rw [one_div, ← Real.exp_neg, neg_neg] at hlog
    have hBDD := boundedTuple_iSup_bddAbove
      (controlledChainLaw P (u_n n) (hu_n n) x) (controlledChainLaw P u hu x) k |α|
    have hsup := le_ciSup hBDD gB
    simp only [ciSup_pos hgB_mem] at hsup
    exact le_trans hlog (mul_le_mul_of_nonneg_left hsup (Real.exp_nonneg _))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hscale
    (fun n ↦ (hbound n).1) (fun n ↦ (hbound n).2)

end PropositionThree

end Papers.arxiv_2412_00587
