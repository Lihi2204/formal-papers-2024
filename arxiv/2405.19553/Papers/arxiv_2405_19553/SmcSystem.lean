module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Holden Lee, Matheau Santana-Gijzen,
   "Convergence Bounds for Sequential Monte Carlo on Multimodal Distributions using Soft
   Decomposition", arXiv:2405.19553, https://arxiv.org/abs/2405.19553. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticOrder.ConvexOrder.Kellerer
public import PaperLib.Probability.MarkovProcess.PoissonSemigroup
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Sequential Monte Carlo System, Operators, and Trajectory Law

Formalizes the Sequential Monte Carlo (SMC) particle system of Algorithm 1,
the empirical measure `\eta_k^N`, the weighted unnormalized measure `\nu_k^N`, the forward
and backward transition operators `q_{j,k}` and `\hat q_{j,k}` (`§1.2`), the particle-chain
trajectory measure `smcTrajectory`, and basic measurability/boundedness properties.

## Main declarations

- `Papers.arxiv_2405_19553.smcStepKernel`: one resampling-and-mutation SMC transition kernel
  on `Fin N → E`.
- `Papers.arxiv_2405_19553.smcTrajectory`: the Ionescu–Tulcea joint law of the SMC particle
  chain on `ℕ → Fin N → E`.
- `Papers.arxiv_2405_19553.etaN`, `Papers.arxiv_2405_19553.nuN`: empirical and unnormalized
  weighted empirical functionals.
- `Papers.arxiv_2405_19553.qOp`, `Papers.arxiv_2405_19553.qHatOp`: multi-step transfer
  operators `q_{j,k}` and `\hat q_{j,k}`.

## Source correspondence

- `main.tex` (`arXiv:2405.19553v2`), Algorithm 1,
  and Notation (`§1.2`). First- and second-moment recursions and Schweizer's MSE comparison lemma
  (`Lemma \ref{l:2.2}`) reside in `Papers.arxiv_2405_19553.SmcMoments`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset Preorder
open PaperLib.ProbabilityTheory (kellererTrajectoryMeasure)
open scoped ENNReal BigOperators

namespace Papers.arxiv_2405_19553

section ResamplingAlgebra

variable {E : Type*}

/-- Normalized multinomial resampling weight for particle `j` given density ratio `g` and
current particle cloud `ξ : Fin N → E`, defaulting to uniform `1 / N` on the zero-weight event. -/
def resampleWeight {N : ℕ} (g : E → ℝ) (ξ : Fin N → E) (j : Fin N) : ℝ :=
  if 0 < ∑ m : Fin N, g (ξ m) then g (ξ j) / ∑ m : Fin N, g (ξ m) else (1 : ℝ) / N

lemma resampleWeight_def {N : ℕ} (g : E → ℝ) (ξ : Fin N → E) (j : Fin N) :
    resampleWeight g ξ j =
      if 0 < ∑ m : Fin N, g (ξ m) then g (ξ j) / ∑ m : Fin N, g (ξ m) else (1 : ℝ) / N := by
  rfl

lemma resampleWeight_nonneg {N : ℕ} {g : E → ℝ} (hg : ∀ x, 0 ≤ g x)
    (ξ : Fin N → E) (j : Fin N) : 0 ≤ resampleWeight g ξ j := by
  rw [resampleWeight_def]
  split_ifs with h
  · exact div_nonneg (hg _) h.le
  · positivity

lemma sum_resampleWeight {N : ℕ} [NeZero N] (g : E → ℝ) (ξ : Fin N → E) :
    ∑ j : Fin N, resampleWeight g ξ j = 1 := by
  simp only [resampleWeight_def]
  split_ifs with h
  · rw [← Finset.sum_div, div_self h.ne']
  · simp [NeZero.ne N]

end ResamplingAlgebra

section ResamplingKernel

variable {E : Type*} [MeasurableSpace E]

lemma measurable_resampleWeight {N : ℕ} {g : E → ℝ} (hg : Measurable g) (j : Fin N) :
    Measurable (fun ξ : Fin N → E ↦ resampleWeight g ξ j) := by
  simp_rw [resampleWeight_def]
  have hsum : Measurable (fun ξ : Fin N → E ↦ ∑ m : Fin N, g (ξ m)) :=
    Finset.measurable_sum Finset.univ fun m _ ↦ hg.comp (measurable_pi_apply m)
  exact Measurable.ite (measurableSet_lt measurable_const hsum)
    ((hg.comp (measurable_pi_apply j)).div hsum) measurable_const

/-- One-particle post-resampling and Markov-mutation distribution given particle cloud `ξ`. -/
def smcOneParticleMeasure {N : ℕ} (g : E → ℝ) (P : Kernel E E) (ξ : Fin N → E) : Measure E :=
  ∑ j : Fin N, ENNReal.ofReal (resampleWeight g ξ j) • P (ξ j)

lemma smcOneParticleMeasure_def {N : ℕ} (g : E → ℝ) (P : Kernel E E) (ξ : Fin N → E) :
    smcOneParticleMeasure g P ξ =
      ∑ j : Fin N, ENNReal.ofReal (resampleWeight g ξ j) • P (ξ j) := by
  rfl

lemma smcOneParticleMeasure_apply {N : ℕ} (g : E → ℝ) (P : Kernel E E) (ξ : Fin N → E)
    (s : Set E) :
    smcOneParticleMeasure g P ξ s =
      ∑ j : Fin N, ENNReal.ofReal (resampleWeight g ξ j) * P (ξ j) s := by
  simp [smcOneParticleMeasure_def]

lemma isProbabilityMeasure_smcOneParticleMeasure {N : ℕ} [NeZero N] {g : E → ℝ}
    (hg : ∀ x, 0 ≤ g x) (P : Kernel E E) [IsMarkovKernel P] (ξ : Fin N → E) :
    IsProbabilityMeasure (smcOneParticleMeasure g P ξ) := by
  refine ⟨?_⟩
  rw [smcOneParticleMeasure_apply]
  simp_rw [measure_univ, mul_one,
    ← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ resampleWeight_nonneg hg ξ j),
    sum_resampleWeight, ENNReal.ofReal_one]

lemma measurable_smcOneParticleMeasure {N : ℕ} {g : E → ℝ} (hg : Measurable g)
    (P : Kernel E E) : Measurable (smcOneParticleMeasure (N := N) g P) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  simp_rw [smcOneParticleMeasure_apply]
  exact Finset.measurable_sum Finset.univ fun j _ ↦
    (ENNReal.measurable_ofReal.comp (measurable_resampleWeight hg j)).mul
      ((P.measurable_coe hs).comp (measurable_pi_apply j))

private lemma measurable_pi_family {α : Type*} [MeasurableSpace α] {N : ℕ}
    {μ : α → Measure E} (hμ : Measurable μ) (hprob : ∀ x, IsProbabilityMeasure (μ x)) :
    Measurable (fun x ↦ Measure.pi (fun _ : Fin N ↦ μ x)) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  refine MeasurableSpace.induction_on_inter
    (generateFrom_pi (α := fun _ : Fin N ↦ E)).symm
    (isPiSystem_pi (α := fun _ : Fin N ↦ E)) (by simp) ?_ ?_ ?_ s hs
  · rintro _ ⟨t, ht, rfl⟩
    have houter : ∀ x, Measure.pi (fun _ : Fin N ↦ μ x) (Set.univ.pi t) =
        ∏ i : Fin N, μ x (t i) := fun x ↦ by
      have := hprob x
      exact Measure.pi_pi (fun _ : Fin N ↦ μ x) t
    simp_rw [houter]
    exact Finset.measurable_prod Finset.univ fun i _ ↦
      (Measure.measurable_coe (ht i (Set.mem_univ i))).comp hμ
  · intro t ht htm
    have hcomp : ∀ x, Measure.pi (fun _ : Fin N ↦ μ x) tᶜ =
        1 - Measure.pi (fun _ : Fin N ↦ μ x) t := fun x ↦ by
      have := hprob x
      rw [measure_compl ht (measure_ne_top _ _), measure_univ]
    simp_rw [hcomp]
    exact measurable_const.sub htm
  · intro f hf_disj hf_meas hfm
    have hunion : ∀ x, Measure.pi (fun _ : Fin N ↦ μ x) (⋃ i, f i) =
        ∑' i, Measure.pi (fun _ : Fin N ↦ μ x) (f i) :=
      fun x ↦ measure_iUnion hf_disj hf_meas
    simp_rw [hunion]
    exact Measurable.tsum hfm

/-- Single SMC particle-cloud Markov kernel `ξ ↦ (smcOneParticleMeasure g P ξ)^⊗N` on
`Fin N → E`. -/
def smcStepKernel {N : ℕ} [NeZero N] {g : E → ℝ} (hg_nn : ∀ x, 0 ≤ g x) (hg : Measurable g)
    (P : Kernel E E) [IsMarkovKernel P] : Kernel (Fin N → E) (Fin N → E) where
  toFun ξ := Measure.pi (fun _ : Fin N ↦ smcOneParticleMeasure g P ξ)
  measurable' := measurable_pi_family (measurable_smcOneParticleMeasure hg P)
    (isProbabilityMeasure_smcOneParticleMeasure hg_nn P)

lemma smcStepKernel_apply {N : ℕ} [NeZero N] {g : E → ℝ} (hg_nn : ∀ x, 0 ≤ g x)
    (hg : Measurable g) (P : Kernel E E) [IsMarkovKernel P] (ξ : Fin N → E) :
    smcStepKernel hg_nn hg P ξ =
      Measure.pi (fun _ : Fin N ↦ smcOneParticleMeasure g P ξ) := by
  rfl

instance instIsMarkovKernelSmcStepKernel {N : ℕ} [NeZero N] {g : E → ℝ} (hg_nn : ∀ x, 0 ≤ g x)
    (hg : Measurable g) (P : Kernel E E) [IsMarkovKernel P] :
    IsMarkovKernel (smcStepKernel (N := N) hg_nn hg P) :=
  ⟨fun ξ ↦ have := isProbabilityMeasure_smcOneParticleMeasure hg_nn P ξ
    Measure.pi.instIsProbabilityMeasure _⟩

lemma integral_smcOneParticleMeasure {N : ℕ} {g : E → ℝ} (hg_nn : ∀ x, 0 ≤ g x)
    (P : Kernel E E) [IsMarkovKernel P] (ξ : Fin N → E) {f : E → ℝ}
    (hf : IsBoundedMeasurable f) :
    ∫ y, f y ∂(smcOneParticleMeasure g P ξ) =
      ∑ j : Fin N, resampleWeight g ξ j * ∫ z, f z ∂(P (ξ j)) := by
  rw [smcOneParticleMeasure_def, integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_smul_measure, ENNReal.toReal_ofReal (resampleWeight_nonneg hg_nn ξ j),
      smul_eq_mul]
  · intro j _
    exact (hf.integrable_finite).smul_measure ENNReal.ofReal_ne_top

lemma integral_smcStepKernel_coord {N : ℕ} [NeZero N] {g : E → ℝ} (hg_nn : ∀ x, 0 ≤ g x)
    (hg : Measurable g) (P : Kernel E E) [IsMarkovKernel P] (ξ : Fin N → E) (i : Fin N)
    {f : E → ℝ} (hf : IsBoundedMeasurable f) :
    ∫ y : Fin N → E, f (y i) ∂(smcStepKernel hg_nn hg P ξ) =
      ∫ z, f z ∂(smcOneParticleMeasure g P ξ) := by
  have := isProbabilityMeasure_smcOneParticleMeasure hg_nn P ξ
  rw [smcStepKernel_apply]
  have hmap : Measure.map (Function.eval i)
      (Measure.pi (fun _ : Fin N ↦ smcOneParticleMeasure g P ξ)) =
      smcOneParticleMeasure g P ξ :=
    (measurePreserving_eval _ i).map_eq
  calc ∫ y : Fin N → E, f (y i)
        ∂(Measure.pi (fun _ : Fin N ↦ smcOneParticleMeasure g P ξ))
      = ∫ z, f z ∂(Measure.map (Function.eval i)
          (Measure.pi (fun _ : Fin N ↦ smcOneParticleMeasure g P ξ))) :=
        (integral_map (measurable_pi_apply i).aemeasurable
          hf.measurable.aestronglyMeasurable).symm
    _ = ∫ z, f z ∂(smcOneParticleMeasure g P ξ) := by rw [hmap]

lemma integral_smcStepKernel_coord_mul {N : ℕ} [NeZero N] {g : E → ℝ} (hg_nn : ∀ x, 0 ≤ g x)
    (hg : Measurable g) (P : Kernel E E) [IsMarkovKernel P] (ξ : Fin N → E) {i j : Fin N}
    (hij : i ≠ j) {a b : E → ℝ} (ha : IsBoundedMeasurable a) (hb : IsBoundedMeasurable b) :
    ∫ y : Fin N → E, a (y i) * b (y j) ∂(smcStepKernel hg_nn hg P ξ) =
      (∫ z, a z ∂(smcOneParticleMeasure g P ξ)) *
        (∫ z, b z ∂(smcOneParticleMeasure g P ξ)) := by
  have := isProbabilityMeasure_smcOneParticleMeasure hg_nn P ξ
  rw [smcStepKernel_apply]
  let φ : (Fin N → E) → E × E := fun y ↦ (y i, y j)
  have hφ_meas : Measurable φ := (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  have hmap : (Measure.pi (fun _ : Fin N ↦ smcOneParticleMeasure g P ξ)).map φ =
      (smcOneParticleMeasure g P ξ).prod (smcOneParticleMeasure g P ξ) := by
    refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
    rw [Measure.map_apply hφ_meas (hs.prod ht)]
    have hpre : φ ⁻¹' (s ×ˢ t) =
        Set.univ.pi (fun k : Fin N ↦ if k = i then s else if k = j then t else Set.univ) := by
      ext y
      simp only [φ, Set.mem_preimage, Set.mem_prod, Set.mem_univ_pi]
      constructor
      · rintro ⟨h1, h2⟩ k
        split_ifs with hki hkj
        · subst hki; exact h1
        · subst hkj; exact h2
        · trivial
      · intro h
        refine ⟨?_, ?_⟩
        · simpa using h i
        · have hj := h j
          simpa [hij.symm] using hj
    rw [hpre, Measure.pi_pi,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase (Finset.univ.erase i) _
        (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
    simp only [ite_true, hij.symm, ite_false]
    have hrest : (∏ k ∈ (Finset.univ.erase i).erase j, (smcOneParticleMeasure g P ξ)
        (if k = i then s else if k = j then t else Set.univ)) = 1 := by
      refine Finset.prod_eq_one fun k hk ↦ ?_
      have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      simp [hki, hkj, measure_univ]
    rw [hrest, mul_one]
  have hint_prod : ∫ p : E × E, a p.1 * b p.2
      ∂((Measure.pi (fun _ : Fin N ↦ smcOneParticleMeasure g P ξ)).map φ) =
      ∫ y : Fin N → E, a (y i) * b (y j)
        ∂(Measure.pi (fun _ : Fin N ↦ smcOneParticleMeasure g P ξ)) :=
    integral_map hφ_meas.aemeasurable
      ((ha.measurable.comp measurable_fst).mul
        (hb.measurable.comp measurable_snd)).aestronglyMeasurable
  rw [← hint_prod, hmap, integral_prod_mul]

end ResamplingKernel

section SmcOperators

variable {E : Type*} [MeasurableSpace E]

/-- Single-step forward operator `q_{k, k+1}(f)(x) = g(x) * ∫ f(y) P(x, dy)`. -/
def qStep (g : E → ℝ) (P : Kernel E E) (f : E → ℝ) (x : E) : ℝ :=
  g x * ∫ y, f y ∂(P x)

lemma qStep_def (g : E → ℝ) (P : Kernel E E) (f : E → ℝ) :
    qStep g P f = fun x ↦ g x * ∫ y, f y ∂(P x) := by rfl

@[simp, grind =]
lemma qStep_apply (g : E → ℝ) (P : Kernel E E) (f : E → ℝ) (x : E) :
    qStep g P f x = g x * ∫ y, f y ∂(P x) := by rfl

lemma qStep_one (g : E → ℝ) (P : Kernel E E) [IsMarkovKernel P] (x : E) :
    qStep g P 1 x = g x := by
  simp [qStep_apply]

lemma qStep_nonneg {g : E → ℝ} (hg : ∀ x, 0 ≤ g x) (P : Kernel E E)
    {f : E → ℝ} (hf : ∀ x, 0 ≤ f x) (x : E) : 0 ≤ qStep g P f x := by
  rw [qStep_apply]
  exact mul_nonneg (hg x) (integral_nonneg hf)

lemma isBoundedMeasurable_qStep {g : E → ℝ} (hg : IsBoundedMeasurable g) (P : Kernel E E)
    [IsMarkovKernel P] {f : E → ℝ} (hf : IsBoundedMeasurable f) :
    IsBoundedMeasurable (qStep g P f) := by
  have heq : qStep g P f = g * markovStepOp P f := by
    ext x
    simp [qStep_apply, markovStepOp_apply]
  rw [heq]
  exact hg.mul (isBoundedMeasurable_markovStepOp P hf)

/-- Single-step backward operator `\hat q_{k, k+1}(f)(x) = ∫ g(y) f(y) P(x, dy)`. -/
def qHatStep (g : E → ℝ) (P : Kernel E E) (f : E → ℝ) (x : E) : ℝ :=
  ∫ y, g y * f y ∂(P x)

lemma qHatStep_def (g : E → ℝ) (P : Kernel E E) (f : E → ℝ) :
    qHatStep g P f = fun x ↦ ∫ y, g y * f y ∂(P x) := by rfl

@[simp, grind =]
lemma qHatStep_apply (g : E → ℝ) (P : Kernel E E) (f : E → ℝ) (x : E) :
    qHatStep g P f x = ∫ y, g y * f y ∂(P x) := by rfl

lemma isBoundedMeasurable_qHatStep {g : E → ℝ} (hg : IsBoundedMeasurable g) (P : Kernel E E)
    [IsMarkovKernel P] {f : E → ℝ} (hf : IsBoundedMeasurable f) :
    IsBoundedMeasurable (qHatStep g P f) := by
  have heq : qHatStep g P f = markovStepOp P (g * f) := by
    ext x
    simp [qHatStep_apply, markovStepOp_apply]
  rw [heq]
  exact isBoundedMeasurable_markovStepOp P (hg.mul hf)

/-- Auxiliary `d`-step forward transfer operator `q_{j, j+d}` along `gBar`, `P`. -/
def qOpLen {steps : ℕ} (gBar : Fin steps → E → ℝ) (P : Fin (steps + 1) → Kernel E E) :
    ℕ → ℕ → (E → ℝ) → (E → ℝ)
  | _, 0, f => f
  | j, d + 1, f =>
    if h : j < steps then
      qStep (gBar ⟨j, h⟩) (P ⟨j + 1, Nat.succ_lt_succ h⟩) (qOpLen gBar P (j + 1) d f)
    else f

/-- Multi-step forward operator `q_{j, k}` (`j ≤ k ≤ steps`). -/
def qOp {steps : ℕ} (gBar : Fin steps → E → ℝ) (P : Fin (steps + 1) → Kernel E E)
    (j k : ℕ) (f : E → ℝ) : E → ℝ :=
  qOpLen gBar P j (k - j) f

/-- Auxiliary `d`-step backward transfer operator `\hat q_{j, j+d}` along `gBar`, `P`. -/
def qHatOpLen {steps : ℕ} (gBar : Fin steps → E → ℝ) (P : Fin (steps + 1) → Kernel E E) :
    ℕ → ℕ → (E → ℝ) → (E → ℝ)
  | _, 0, f => f
  | j, d + 1, f =>
    if h : j < steps then
      qHatStep (gBar ⟨j, h⟩) (P ⟨j, Nat.lt_succ_of_lt h⟩) (qHatOpLen gBar P (j + 1) d f)
    else f

/-- Multi-step backward operator `\hat q_{j, k}` (`j ≤ k ≤ steps`). -/
def qHatOp {steps : ℕ} (gBar : Fin steps → E → ℝ) (P : Fin (steps + 1) → Kernel E E)
    (j k : ℕ) (f : E → ℝ) : E → ℝ :=
  qHatOpLen gBar P j (k - j) f

@[simp]
lemma qOp_self {steps : ℕ} (gBar : Fin steps → E → ℝ) (P : Fin (steps + 1) → Kernel E E)
    (j : ℕ) (f : E → ℝ) : qOp gBar P j j f = f := by
  simp [qOp, qOpLen]

@[simp]
lemma qHatOp_self {steps : ℕ} (gBar : Fin steps → E → ℝ) (P : Fin (steps + 1) → Kernel E E)
    (j : ℕ) (f : E → ℝ) : qHatOp gBar P j j f = f := by
  simp [qHatOp, qHatOpLen]

lemma qOpLen_add {steps : ℕ} (gBar : Fin steps → E → ℝ) (P : Fin (steps + 1) → Kernel E E)
    (j a b : ℕ) (hjab : j + a + b ≤ steps) (f : E → ℝ) :
    qOpLen gBar P j (a + b) f = qOpLen gBar P j a (qOpLen gBar P (j + a) b f) := by
  induction a generalizing j with
  | zero => simp [qOpLen]
  | succ a ih =>
    have hj : j < steps := by omega
    rw [Nat.succ_add, qOpLen, qOpLen]
    split_ifs
    have hsub : j + 1 + a + b ≤ steps := by omega
    rw [ih (j + 1) hsub, show j + 1 + a = j + (a + 1) by omega]

lemma qHatOpLen_add {steps : ℕ} (gBar : Fin steps → E → ℝ) (P : Fin (steps + 1) → Kernel E E)
    (j a b : ℕ) (hjab : j + a + b ≤ steps) (f : E → ℝ) :
    qHatOpLen gBar P j (a + b) f = qHatOpLen gBar P j a (qHatOpLen gBar P (j + a) b f) := by
  induction a generalizing j with
  | zero => simp [qHatOpLen]
  | succ a ih =>
    have hj : j < steps := by omega
    rw [Nat.succ_add, qHatOpLen, qHatOpLen]
    split_ifs
    have hsub : j + 1 + a + b ≤ steps := by omega
    rw [ih (j + 1) hsub, show j + 1 + a = j + (a + 1) by omega]

lemma qOp_comp {steps : ℕ} (gBar : Fin steps → E → ℝ) (P : Fin (steps + 1) → Kernel E E)
    {j m k : ℕ} (hjm : j ≤ m) (hmk : m ≤ k) (hk : k ≤ steps) (f : E → ℝ) :
    qOp gBar P j m (qOp gBar P m k f) = qOp gBar P j k f := by
  simp only [qOp]
  have hsum : (m - j) + (k - m) = k - j := by omega
  have hba : j + (m - j) + (k - m) ≤ steps := by omega
  rw [← hsum, qOpLen_add gBar P j (m - j) (k - m) hba, show j + (m - j) = m by omega]

lemma qHatOp_comp {steps : ℕ} (gBar : Fin steps → E → ℝ) (P : Fin (steps + 1) → Kernel E E)
    {j m k : ℕ} (hjm : j ≤ m) (hmk : m ≤ k) (hk : k ≤ steps) (f : E → ℝ) :
    qHatOp gBar P j m (qHatOp gBar P m k f) = qHatOp gBar P j k f := by
  simp only [qHatOp]
  have hsum : (m - j) + (k - m) = k - j := by omega
  have hba : j + (m - j) + (k - m) ≤ steps := by omega
  rw [← hsum, qHatOpLen_add gBar P j (m - j) (k - m) hba, show j + (m - j) = m by omega]

lemma qOp_succ_left {steps : ℕ} (gBar : Fin steps → E → ℝ) (P : Fin (steps + 1) → Kernel E E)
    {j k : ℕ} (hjk : j < k) (hk : k ≤ steps) (f : E → ℝ) :
    qOp gBar P j k f =
      qStep (gBar ⟨j, lt_of_lt_of_le hjk hk⟩)
        (P ⟨j + 1, Nat.succ_lt_succ (lt_of_lt_of_le hjk hk)⟩)
        (qOp gBar P (j + 1) k f) := by
  rw [← qOp_comp gBar P (Nat.le_succ j) hjk hk f]
  have hj : j < steps := lt_of_lt_of_le hjk hk
  simp [qOp, qOpLen, hj]

lemma qHatOp_succ_left {steps : ℕ} (gBar : Fin steps → E → ℝ) (P : Fin (steps + 1) → Kernel E E)
    {j k : ℕ} (hjk : j < k) (hk : k ≤ steps) (f : E → ℝ) :
    qHatOp gBar P j k f =
      qHatStep (gBar ⟨j, lt_of_lt_of_le hjk hk⟩)
        (P ⟨j, Nat.lt_succ_of_lt (lt_of_lt_of_le hjk hk)⟩)
        (qHatOp gBar P (j + 1) k f) := by
  rw [← qHatOp_comp gBar P (Nat.le_succ j) hjk hk f]
  have hj : j < steps := lt_of_lt_of_le hjk hk
  simp [qHatOp, qHatOpLen, hj]

lemma isBoundedMeasurable_qOpLen {steps : ℕ} {gBar : Fin steps → E → ℝ}
    (hg : ∀ i, IsBoundedMeasurable (gBar i)) (P : Fin (steps + 1) → Kernel E E)
    [∀ k, IsMarkovKernel (P k)] (j d : ℕ) {f : E → ℝ} (hf : IsBoundedMeasurable f) :
    IsBoundedMeasurable (qOpLen gBar P j d f) := by
  induction d generalizing j with
  | zero => exact hf
  | succ d ih =>
    rw [qOpLen]
    split_ifs with h
    · exact isBoundedMeasurable_qStep (hg ⟨j, h⟩) _ (ih (j + 1))
    · exact hf

lemma isBoundedMeasurable_qOp {steps : ℕ} {gBar : Fin steps → E → ℝ}
    (hg : ∀ i, IsBoundedMeasurable (gBar i)) (P : Fin (steps + 1) → Kernel E E)
    [∀ k, IsMarkovKernel (P k)] (j k : ℕ) {f : E → ℝ} (hf : IsBoundedMeasurable f) :
    IsBoundedMeasurable (qOp gBar P j k f) :=
  isBoundedMeasurable_qOpLen hg P j (k - j) hf

lemma isBoundedMeasurable_qHatOpLen {steps : ℕ} {gBar : Fin steps → E → ℝ}
    (hg : ∀ i, IsBoundedMeasurable (gBar i)) (P : Fin (steps + 1) → Kernel E E)
    [∀ k, IsMarkovKernel (P k)] (j d : ℕ) {f : E → ℝ} (hf : IsBoundedMeasurable f) :
    IsBoundedMeasurable (qHatOpLen gBar P j d f) := by
  induction d generalizing j with
  | zero => exact hf
  | succ d ih =>
    rw [qHatOpLen]
    split_ifs with h
    · exact isBoundedMeasurable_qHatStep (hg ⟨j, h⟩) _ (ih (j + 1))
    · exact hf

lemma isBoundedMeasurable_qHatOp {steps : ℕ} {gBar : Fin steps → E → ℝ}
    (hg : ∀ i, IsBoundedMeasurable (gBar i)) (P : Fin (steps + 1) → Kernel E E)
    [∀ k, IsMarkovKernel (P k)] (j k : ℕ) {f : E → ℝ} (hf : IsBoundedMeasurable f) :
    IsBoundedMeasurable (qHatOp gBar P j k f) :=
  isBoundedMeasurable_qHatOpLen hg P j (k - j) hf

private lemma qOpLen_succ_eq_qStep_qHatOpLen {steps : ℕ} (gBar : Fin steps → E → ℝ)
    (P : Fin (steps + 1) → Kernel E E) (d j : ℕ) (hjd : j + d + 1 ≤ steps)
    (f : E → ℝ) (x : E) :
    qOpLen gBar P j (d + 1) f x =
      gBar ⟨j, by omega⟩ x *
        qHatOpLen gBar P (j + 1) d (fun y ↦ ∫ z, f z ∂(P ⟨j + d + 1, by omega⟩ y)) x := by
  induction d generalizing j f with
  | zero =>
    have hj : j < steps := by omega
    simp only [qOpLen, hj, ↓reduceDIte, qStep_apply, qHatOpLen]
  | succ d ih =>
    have hj1 : j + d + 1 < steps := by omega
    have hadd := qOpLen_add gBar P j (d + 1) 1 (by omega) f
    rw [← Nat.add_assoc j d 1] at hadd
    rw [show d + 1 + 1 = (d + 1) + 1 by rfl, hadd,
      ih j (by omega) (qOpLen gBar P (j + d + 1) 1 f)]
    congr 1
    have hq1 : qOpLen gBar P (j + d + 1) 1 f =
        qStep (gBar ⟨j + d + 1, hj1⟩) (P ⟨j + d + 2, by omega⟩) f := by
      simp only [qOpLen, hj1, ↓reduceDIte]
    have hhadd := qHatOpLen_add gBar P (j + 1) d 1 (by omega)
      (fun y ↦ ∫ z, f z ∂(P ⟨j + (d + 1) + 1, by omega⟩ y))
    rw [show j + 1 + d = j + d + 1 by omega] at hhadd
    rw [hhadd]
    congr 1
    ext y
    simp only [hq1, qHatOpLen, hj1, ↓reduceDIte, qHatStep_apply, qStep_apply]
    rfl

lemma qOp_eq_mul_qHatOp_markovStepOp {steps : ℕ} (gBar : Fin steps → E → ℝ)
    (P : Fin (steps + 1) → Kernel E E) {j k : ℕ} (hjk : j < k) (hk : k ≤ steps)
    (f : E → ℝ) (x : E) :
    qOp gBar P j k f x =
      gBar ⟨j, lt_of_lt_of_le hjk hk⟩ x *
        qHatOp gBar P (j + 1) k (fun y ↦ ∫ z, f z ∂(P ⟨k, Nat.lt_succ_of_le hk⟩ y)) x := by
  have hk_sub : k - j = (k - (j + 1)) + 1 := by omega
  have hlen := qOpLen_succ_eq_qStep_qHatOpLen gBar P (k - (j + 1)) j (by omega) f x
  have hfin : (⟨j + (k - (j + 1)) + 1, by omega⟩ : Fin (steps + 1)) =
      ⟨k, Nat.lt_succ_of_le hk⟩ := Fin.ext (by dsimp; omega)
  simpa [qOp, qHatOp, hk_sub, hfin] using hlen

end SmcOperators

section ParticleAlgebra

variable {E : Type*}

/-- Empirical mean functional `\eta_k^N(f)(\omega) = (1/N) \sum_i f(\omega_k(i))`. -/
def etaN {N : ℕ} (k : ℕ) (f : E → ℝ) (ω : ℕ → Fin N → E) : ℝ :=
  (∑ i : Fin N, f (ω k i)) / N

lemma etaN_def {N : ℕ} (k : ℕ) (f : E → ℝ) (ω : ℕ → Fin N → E) :
    etaN k f ω = (∑ i : Fin N, f (ω k i)) / N := by
  rfl

lemma etaN_one {N : ℕ} [NeZero N] (k : ℕ) (ω : ℕ → Fin N → E) :
    etaN k 1 ω = 1 := by
  simp [etaN_def, NeZero.ne N]

lemma etaN_const {N : ℕ} [NeZero N] (k : ℕ) (c : ℝ) (ω : ℕ → Fin N → E) :
    etaN k (fun _ ↦ c) ω = c := by
  simp [etaN_def, NeZero.ne N]

lemma etaN_sub {N : ℕ} (k : ℕ) (f g : E → ℝ) (ω : ℕ → Fin N → E) :
    etaN k (fun x ↦ f x - g x) ω = etaN k f ω - etaN k g ω := by
  simp [etaN_def, Finset.sum_sub_distrib, sub_div]

lemma abs_etaN_le {N : ℕ} [NeZero N] (k : ℕ) {f : E → ℝ} {M : ℝ} (hM : ∀ x, |f x| ≤ M)
    (ω : ℕ → Fin N → E) : |etaN k f ω| ≤ M := by
  rw [etaN_def, abs_div, Nat.abs_cast]
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  rw [div_le_iff₀ hN]
  calc |∑ i : Fin N, f (ω k i)| ≤ ∑ i : Fin N, |f (ω k i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin N, M := Finset.sum_le_sum fun i _ ↦ hM _
    _ = M * N := by simp [mul_comm]

/-- Likelihood weight product `\varphi_k = \prod_{j=0}^{k-1} \eta_j^N(\bar g_{j,j+1})`. -/
def phiWeight {steps N : ℕ} (gBar : Fin steps → E → ℝ) : ℕ → (ℕ → Fin N → E) → ℝ
  | 0, _ => 1
  | k + 1, ω =>
    if h : k < steps then phiWeight gBar k ω * etaN k (gBar ⟨k, h⟩) ω else phiWeight gBar k ω

lemma phiWeight_zero {steps N : ℕ} (gBar : Fin steps → E → ℝ) (ω : ℕ → Fin N → E) :
    phiWeight gBar 0 ω = 1 := by
  rfl

lemma phiWeight_succ {steps N : ℕ} (gBar : Fin steps → E → ℝ) {k : ℕ} (hk : k < steps)
    (ω : ℕ → Fin N → E) :
    phiWeight gBar (k + 1) ω = phiWeight gBar k ω * etaN k (gBar ⟨k, hk⟩) ω := by
  rw [phiWeight]
  split_ifs
  rfl

lemma phiWeight_succ_of_not_lt {steps N : ℕ} (gBar : Fin steps → E → ℝ) {k : ℕ} (hk : ¬ k < steps)
    (ω : ℕ → Fin N → E) :
    phiWeight gBar (k + 1) ω = phiWeight gBar k ω := by
  rw [phiWeight]
  split_ifs
  rfl

lemma phiWeight_nonneg {steps N : ℕ} {gBar : Fin steps → E → ℝ}
    (hg_nn : ∀ j x, 0 ≤ gBar j x) (k : ℕ) (ω : ℕ → Fin N → E) :
    0 ≤ phiWeight gBar k ω := by
  induction k with
  | zero => simp [phiWeight_zero]
  | succ k ih =>
    rw [phiWeight]
    split_ifs with hk
    · exact mul_nonneg ih (div_nonneg (Finset.sum_nonneg fun _ _ ↦ hg_nn _ _) (Nat.cast_nonneg _))
    · exact ih

/-- Unnormalized weighted empirical measure `\nu_k^N(f) = \varphi_k \eta_k^N(f)`. -/
def nuN {steps N : ℕ} (gBar : Fin steps → E → ℝ) (k : ℕ) (f : E → ℝ) (ω : ℕ → Fin N → E) : ℝ :=
  phiWeight gBar k ω * etaN k f ω

lemma nuN_def {steps N : ℕ} (gBar : Fin steps → E → ℝ) (k : ℕ) (f : E → ℝ)
    (ω : ℕ → Fin N → E) :
    nuN gBar k f ω = phiWeight gBar k ω * etaN k f ω := by
  rfl

lemma nuN_one {steps N : ℕ} [NeZero N] (gBar : Fin steps → E → ℝ) (k : ℕ)
    (ω : ℕ → Fin N → E) :
    nuN gBar k 1 ω = phiWeight gBar k ω := by
  simp [nuN_def, etaN_one]

lemma nuN_sub {steps N : ℕ} (gBar : Fin steps → E → ℝ) (k : ℕ) (f g : E → ℝ)
    (ω : ℕ → Fin N → E) :
    nuN gBar k (fun x ↦ f x - g x) ω = nuN gBar k f ω - nuN gBar k g ω := by
  rw [nuN_def, nuN_def, nuN_def, etaN_sub, mul_sub]

lemma nuN_sub_const {steps N : ℕ} [NeZero N] (gBar : Fin steps → E → ℝ) (k : ℕ) (f : E → ℝ)
    (c : ℝ) (ω : ℕ → Fin N → E) :
    nuN gBar k (fun x ↦ f x - c) ω = nuN gBar k f ω - c * nuN gBar k 1 ω := by
  rw [nuN_sub, nuN_def (f := fun _ ↦ c), etaN_const, nuN_one, nuN_def]
  ring

lemma nuN_succ_eq_phiWeight {steps N : ℕ} (gBar : Fin steps → E → ℝ)
    {k : ℕ} (hk : k < steps) (f : E → ℝ) (ω : ℕ → Fin N → E) :
    nuN gBar (k + 1) f ω = phiWeight gBar k ω * etaN k (gBar ⟨k, hk⟩) ω * etaN (k + 1) f ω := by
  rw [nuN_def, phiWeight_succ gBar hk]

lemma etaN_sub_eq_nuN_add {steps N : ℕ} [NeZero N] (gBar : Fin steps → E → ℝ) (k : ℕ)
    (f : E → ℝ) (m : ℝ) (ω : ℕ → Fin N → E) :
    etaN k f ω - m =
      nuN gBar k (fun x ↦ f x - m) ω + (1 - nuN gBar k 1 ω) * (etaN k f ω - m) := by
  rw [nuN_one, nuN_def, etaN_sub, etaN_const]
  ring

end ParticleAlgebra

section SmcTrajectoryAndMoments

variable {E : Type*} [MeasurableSpace E]

/-- Sequence of particle Markov kernels extending the SMC transitions to `ℕ`. -/
def smcStepSeq {steps N : ℕ} [NeZero N] (P : Fin (steps + 1) → Kernel E E)
    [∀ k, IsMarkovKernel (P k)] {gBar : Fin steps → E → ℝ}
    (hg_nn : ∀ j x, 0 ≤ gBar j x) (hg_meas : ∀ j, Measurable (gBar j)) (k : ℕ) :
    Kernel (Fin N → E) (Fin N → E) :=
  if h : k < steps then
    smcStepKernel (hg_nn ⟨k, h⟩) (hg_meas ⟨k, h⟩) (P ⟨k + 1, Nat.succ_lt_succ h⟩)
  else Kernel.id

instance instIsMarkovKernelSmcStepSeq {steps N : ℕ} [NeZero N]
    (P : Fin (steps + 1) → Kernel E E) [∀ k, IsMarkovKernel (P k)] {gBar : Fin steps → E → ℝ}
    (hg_nn : ∀ j x, 0 ≤ gBar j x) (hg_meas : ∀ j, Measurable (gBar j)) (k : ℕ) :
    IsMarkovKernel (smcStepSeq (N := N) P hg_nn hg_meas k) := by
  rw [smcStepSeq]
  split_ifs <;> infer_instance

lemma smcStepSeq_of_lt {steps N : ℕ} [NeZero N] (P : Fin (steps + 1) → Kernel E E)
    [∀ k, IsMarkovKernel (P k)] {gBar : Fin steps → E → ℝ}
    (hg_nn : ∀ j x, 0 ≤ gBar j x) (hg_meas : ∀ j, Measurable (gBar j)) {k : ℕ} (hk : k < steps) :
    smcStepSeq (N := N) P hg_nn hg_meas k =
      smcStepKernel (hg_nn ⟨k, hk⟩) (hg_meas ⟨k, hk⟩) (P ⟨k + 1, Nat.succ_lt_succ hk⟩) := by
  rw [smcStepSeq]
  split_ifs
  rfl

/-- Joint trajectory law of the SMC particle algorithm on `ℕ → Fin N → E`. -/
def smcTrajectory {steps N : ℕ} [NeZero N] (μ₀ : Measure E)
    (P : Fin (steps + 1) → Kernel E E) [∀ k, IsMarkovKernel (P k)] {gBar : Fin steps → E → ℝ}
    (hg_nn : ∀ j x, 0 ≤ gBar j x) (hg_meas : ∀ j, Measurable (gBar j)) :
    Measure (ℕ → Fin N → E) :=
  kellererTrajectoryMeasure (Measure.pi (fun _ : Fin N ↦ μ₀))
    (smcStepSeq (N := N) P hg_nn hg_meas)

lemma smcTrajectory_def {steps N : ℕ} [NeZero N] (μ₀ : Measure E)
    (P : Fin (steps + 1) → Kernel E E) [∀ k, IsMarkovKernel (P k)] {gBar : Fin steps → E → ℝ}
    (hg_nn : ∀ j x, 0 ≤ gBar j x) (hg_meas : ∀ j, Measurable (gBar j)) :
    smcTrajectory (N := N) μ₀ P hg_nn hg_meas =
      kellererTrajectoryMeasure (Measure.pi (fun _ : Fin N ↦ μ₀))
        (smcStepSeq (N := N) P hg_nn hg_meas) := by
  rw [smcTrajectory]

instance instIsProbabilityMeasureSmcTrajectory {steps N : ℕ} [NeZero N]
    (μ₀ : Measure E) [IsProbabilityMeasure μ₀]
    (P : Fin (steps + 1) → Kernel E E) [∀ k, IsMarkovKernel (P k)] {gBar : Fin steps → E → ℝ}
    (hg_nn : ∀ j x, 0 ≤ gBar j x) (hg_meas : ∀ j, Measurable (gBar j)) :
    IsProbabilityMeasure (smcTrajectory (N := N) μ₀ P hg_nn hg_meas) := by
  dsimp only [smcTrajectory]
  infer_instance

/-- Measurability of `phiWeight k` on path space. -/
lemma measurable_phiWeight {steps N : ℕ} {gBar : Fin steps → E → ℝ}
    (hg_meas : ∀ j, Measurable (gBar j)) (k : ℕ) :
    Measurable (phiWeight (N := N) gBar k) := by
  induction k with
  | zero =>
    have h0 : phiWeight (N := N) gBar 0 = fun _ ↦ (1 : ℝ) := funext (phiWeight_zero gBar)
    rw [h0]
    exact measurable_const
  | succ k ih =>
    have hs : phiWeight (N := N) gBar (k + 1) =
        fun ω ↦ if h : k < steps then phiWeight gBar k ω * etaN k (gBar ⟨k, h⟩) ω
          else phiWeight gBar k ω := by
      ext ω
      rw [phiWeight]
    rw [hs]
    split_ifs with hk
    · refine ih.mul ((Finset.measurable_sum Finset.univ fun i _ ↦ ?_).div_const _)
      exact (hg_meas ⟨k, hk⟩).comp ((measurable_pi_apply i).comp (measurable_pi_apply k))
    · exact ih

lemma measurable_etaN {N : ℕ} (k : ℕ) {f : E → ℝ} (hf : Measurable f) :
    Measurable (etaN (N := N) k f) :=
  (Finset.measurable_sum Finset.univ fun i _ ↦
    hf.comp ((measurable_pi_apply i).comp (measurable_pi_apply k))).div_const _

lemma measurable_nuN {steps N : ℕ} {gBar : Fin steps → E → ℝ}
    (hg_meas : ∀ j, Measurable (gBar j)) (k : ℕ) {f : E → ℝ} (hf : Measurable f) :
    Measurable (nuN (N := N) gBar k f) :=
  (measurable_phiWeight hg_meas k).mul (measurable_etaN k hf)

lemma isBoundedMeasurable_etaN {N : ℕ} [NeZero N] (k : ℕ) {f : E → ℝ}
    (hf : IsBoundedMeasurable f) :
    IsBoundedMeasurable (etaN (N := N) k f) := by
  refine ⟨measurable_etaN k hf.measurable, ?_⟩
  rcases hf.exists_abs_le with ⟨M, hM⟩
  exact ⟨M, abs_etaN_le k hM⟩

lemma isBoundedMeasurable_phiWeight {steps N : ℕ} [NeZero N] {gBar : Fin steps → E → ℝ}
    (hg : ∀ j, IsBoundedMeasurable (gBar j)) (k : ℕ) :
    IsBoundedMeasurable (phiWeight (N := N) gBar k) := by
  induction k with
  | zero =>
    have h0 : phiWeight (N := N) gBar 0 = fun _ ↦ (1 : ℝ) := funext (phiWeight_zero gBar)
    rw [h0]
    exact isBoundedMeasurable_const 1
  | succ k ih =>
    by_cases hk : k < steps
    · have hs : phiWeight (N := N) gBar (k + 1) =
          phiWeight gBar k * etaN k (gBar ⟨k, hk⟩) := by
        ext ω
        exact phiWeight_succ gBar hk ω
      rw [hs]
      exact ih.mul (isBoundedMeasurable_etaN k (hg ⟨k, hk⟩))
    · have hs : phiWeight (N := N) gBar (k + 1) = phiWeight gBar k := by
        ext ω
        rw [phiWeight]
        split_ifs
        rfl
      rw [hs]
      exact ih

lemma isBoundedMeasurable_nuN {steps N : ℕ} [NeZero N] {gBar : Fin steps → E → ℝ}
    (hg : ∀ j, IsBoundedMeasurable (gBar j)) (k : ℕ) {f : E → ℝ} (hf : IsBoundedMeasurable f) :
    IsBoundedMeasurable (nuN (N := N) gBar k f) :=
  (isBoundedMeasurable_phiWeight hg k).mul (isBoundedMeasurable_etaN k hf)

lemma memLp_two_of_isBoundedMeasurable {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} (hf : IsBoundedMeasurable f) : MemLp f 2 μ := by
  rcases hf.exists_abs_le with ⟨M, hM⟩
  exact MemLp.of_bound hf.measurable.aestronglyMeasurable M
    (ae_of_all μ fun x ↦ by simpa [Real.norm_eq_abs] using hM x)

/-- Key algebraic identity:
`etaN k g * ∫ y, f y ∂(smcOneParticleMeasure g P ξ) = etaN k (qStep g P f)`. -/
lemma sum_resampleWeight_mul_eq_etaN_qStep {N : ℕ} {g : E → ℝ}
    (hg : ∀ x, 0 ≤ g x) (P : Kernel E E) (f : E → ℝ) (ξ : Fin N → E) :
    ((∑ i : Fin N, g (ξ i)) / N) *
        (∑ j : Fin N, resampleWeight g ξ j * ∫ z, f z ∂(P (ξ j))) =
      (∑ j : Fin N, g (ξ j) * ∫ z, f z ∂(P (ξ j))) / N := by
  by_cases hpos : 0 < ∑ m : Fin N, g (ξ m)
  · simp only [resampleWeight_def, hpos, ↓reduceIte]
    have hmul : ∑ j : Fin N, (g (ξ j) / ∑ m : Fin N, g (ξ m)) * ∫ z, f z ∂(P (ξ j)) =
        (∑ j : Fin N, g (ξ j) * ∫ z, f z ∂(P (ξ j))) / ∑ m : Fin N, g (ξ m) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hmul, div_mul_div_comm, mul_comm (∑ i : Fin N, g (ξ i)), ← div_mul_div_comm,
      div_self hpos.ne', mul_one]
  · have hzero : ∑ m : Fin N, g (ξ m) = 0 :=
      le_antisymm (not_lt.mp hpos) (Finset.sum_nonneg fun m _ ↦ hg _)
    have hpt : ∀ m ∈ (Finset.univ : Finset (Fin N)), g (ξ m) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun m _ ↦ hg _).mp hzero
    simp [hpt]


end SmcTrajectoryAndMoments

end Papers.arxiv_2405_19553
