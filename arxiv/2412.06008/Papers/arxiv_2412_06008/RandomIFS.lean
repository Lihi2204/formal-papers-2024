module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Balázs Bárány, Michał Rams, "Smoothness of
   random self-similar measures on the line and the existence of interior points",
   arXiv:2412.06008, https://arxiv.org/abs/2412.06008. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.IteratedFunctionSystem.ExponentialSeparation
public import Mathlib.Probability.Distributions.Gaussian.Real

import PaperLib.Analysis.Bochner.PlancherelDensity
import Mathlib.Probability.Independence.CharacteristicFunction
import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# Random Self-Similar Iterated Function Systems and Perturbation Laws (`arXiv:2412.06008`, §1)

Foundational symbolic, topological, and probabilistic definitions and theorems for Section 1 of
Balázs Bárány and Michał Rams, *Smoothness of random self-similar measures on the line and the
existence of interior points* (`internalpoints_revision_M.tex`,
lines 152–255):

1. **Random coding map, random attractor, projected measure, and tree perturbation law**:
   `Papers.arxiv_2412_06008.randomCodingTerm`, `Papers.arxiv_2412_06008.randomCodingMap`
   ($\Pi_{\underline{\Theta}}$), `Papers.arxiv_2412_06008.randomAttractor`
   ($\Lambda_{\underline{\Theta}}$), `Papers.arxiv_2412_06008.randomProjMeasure`
   ($\nu_{\underline{\Theta}} = (\Pi_{\underline{\Theta}})_* \mu$), and
   `Papers.arxiv_2412_06008.treePerturbMeasure` ($\mathbb{P}$ on $\mathbb{R}^{\Omega^*}$), together
   with exact reduction to `Dynamics.affineSimCodingMap` at zero perturbation, summability,
   partial-sum convergence, and perturbed tree equivariance.
2. **Uniformly bounded perturbation space and deterministic enclosing interval**:
   `Papers.arxiv_2412_06008.BoundedPerturbSpace` ($\mathbb{T} = [-B, B]^{\Omega^*}$),
   `Papers.arxiv_2412_06008.coeBoundedPerturb`, `Papers.arxiv_2412_06008.randomSupportRadius`,
   `Papers.arxiv_2412_06008.randomSupportInterval`, joint continuity
   `Papers.arxiv_2412_06008.continuous_uncurry_randomCodingMap_bounded`, compactness of
   $\Lambda_{\underline{\Theta}}$, support confinement of $\nu_{\underline{\Theta}}$, and the
   compact tree law `Papers.arxiv_2412_06008.boundedTreeMeasure` with pushforward identity,
   full-measure range, almost-everywhere transfer
   `Papers.arxiv_2412_06008.ae_treePerturbMeasure_of_ae_boundedTreeMeasure`, and coordinate
   characteristic-function identity `Papers.arxiv_2412_06008.integral_exp_comap_Icc_eq_charFun`.
3. **Symbolic Frostman local dimension and Fourier power decay with non-vacuity witnesses**:
   `Papers.arxiv_2412_06008.HasSymbolicLocalDimGt` (`\eqref{eq:assume}`), finiteness, atomlessness,
   almost-sure injectivity of $p$-tuples, Moran's upper bound $s' \le s$
   (`Papers.arxiv_2412_06008.HasSymbolicLocalDimGt.le_similarityDim`), the natural Bernoulli
   similarity-dimension witness, `Papers.arxiv_2412_06008.HasCompactSupportLaw`,
   `Papers.arxiv_2412_06008.HasFourierPowerDecay` (`\eqref{eq:assfourier}`), Plancherel $L^2$
   absolute continuity, and the cardinal B-spline $k$-fold uniform sum witness
   `Papers.arxiv_2412_06008.uniformSumLaw` establishing
   `Papers.arxiv_2412_06008.exists_hasCompactSupportLaw_and_hasFourierPowerDecay` for arbitrary
   $M > 0$.

## Main declarations

- `Papers.arxiv_2412_06008.randomCodingTerm`, `Papers.arxiv_2412_06008.randomCodingMap`,
  `Papers.arxiv_2412_06008.randomCodingMap_zero_perturb`,
  `Papers.arxiv_2412_06008.summable_randomCodingTerm`,
  `Papers.arxiv_2412_06008.tendsto_sum_randomCodingTerm`,
  `Papers.arxiv_2412_06008.randomAttractor`, `Papers.arxiv_2412_06008.randomProjMeasure`,
  `Papers.arxiv_2412_06008.treePerturbMeasure`.
- `Papers.arxiv_2412_06008.BoundedPerturbSpace`, `Papers.arxiv_2412_06008.coeBoundedPerturb`,
  `Papers.arxiv_2412_06008.measurableEmbedding_coeBoundedPerturb`,
  `Papers.arxiv_2412_06008.randomSupportRadius`,
  `Papers.arxiv_2412_06008.randomSupportInterval`,
  `Papers.arxiv_2412_06008.abs_randomCodingMap_le_randomSupportRadius`,
  `Papers.arxiv_2412_06008.randomAttractor_subset_Ioo_randomSupportRadius_add_one`,
  `Papers.arxiv_2412_06008.continuous_uncurry_randomCodingMap_bounded`,
  `Papers.arxiv_2412_06008.boundedTreeMeasure`,
  `Papers.arxiv_2412_06008.boundedTreeMeasure_map_coeBoundedPerturb`,
  `Papers.arxiv_2412_06008.ae_treePerturbMeasure_of_ae_boundedTreeMeasure`,
  `Papers.arxiv_2412_06008.integral_exp_comap_Icc_eq_charFun`.
- `Papers.arxiv_2412_06008.HasSymbolicLocalDimGt`,
  `Papers.arxiv_2412_06008.HasSymbolicLocalDimGt.measure_pi_not_injective_eq_zero`,
  `Papers.arxiv_2412_06008.HasSymbolicLocalDimGt.le_similarityDim`,
  `Papers.arxiv_2412_06008.hasSymbolicLocalDimGt_bernoulliSymMeasure_similarityDim`,
  `Papers.arxiv_2412_06008.HasCompactSupportLaw`, `Papers.arxiv_2412_06008.HasFourierPowerDecay`,
  `Papers.arxiv_2412_06008.uniformSumLaw`,
  `Papers.arxiv_2412_06008.exists_hasCompactSupportLaw_and_hasFourierPowerDecay`.

## Source correspondence

`internalpoints_revision_M.tex`, Section 1 (ll. 152–255):
- Similarity dimension `\eqref{eq:simdim}` (l. 161) and natural Bernoulli measure (l. 184):
  reused via `Dynamics.similarityDim` and `Dynamics.bernoulliSymMeasure`, bridged to
  `\eqref{eq:assume}` in
  `Papers.arxiv_2412_06008.hasSymbolicLocalDimGt_bernoulliSymMeasure_similarityDim`.
- Fourier decay assumption `\eqref{eq:assfourier}` (ll. 203–206):
  `Papers.arxiv_2412_06008.HasCompactSupportLaw`, `Papers.arxiv_2412_06008.HasFourierPowerDecay`,
  and `Papers.arxiv_2412_06008.exists_hasCompactSupportLaw_and_hasFourierPowerDecay`.
- Tree perturbation space $\mathbb{T}$, law $\mathbb{P}$, random coding map
  $\Pi_{\underline{\Theta}}$ (l. 213), random attractor $\Lambda_{\underline{\Theta}}$ (l. 211),
  and projected measure $\nu_{\underline{\Theta}}$ (l. 217):
  `Papers.arxiv_2412_06008.BoundedPerturbSpace`, `Papers.arxiv_2412_06008.treePerturbMeasure`,
  `Papers.arxiv_2412_06008.boundedTreeMeasure`, `Papers.arxiv_2412_06008.randomCodingMap`,
  `Papers.arxiv_2412_06008.randomAttractor`, `Papers.arxiv_2412_06008.randomProjMeasure`.
- Symbolic Frostman local dimension `\eqref{eq:assume}` (l. 227) and the necessary bound $s' \le s$
  (l. 229): `Papers.arxiv_2412_06008.HasSymbolicLocalDimGt` and
  `Papers.arxiv_2412_06008.HasSymbolicLocalDimGt.le_similarityDim`.
-/

@[expose] public section

open Dynamics Filter Function MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2412_06008

/-! ### Section 1: Random Coding Map, Attractor, Projected Measure, and Tree Law -/

section RandomCoding
variable {ι : Type*}

/-- The $j$-th summand $\left(\prod_{i < j} r_{\omega_i}\right) (t_{\omega_j} + \Theta_{\omega^j})$
of the random symbolic coding series $\Pi_{\underline{\Theta}}(\omega)$. -/
def randomCodingTerm (r t : ι → ℝ) (Θ : Word ι → ℝ) (ω : ℕ → ι) (j : ℕ) : ℝ :=
  (∏ i ∈ Finset.range j, r (ω i)) * (t (ω j) + Θ (seqRestrict ω j))

lemma randomCodingTerm_def (r t : ι → ℝ) (Θ : Word ι → ℝ) (ω : ℕ → ι) (j : ℕ) :
    randomCodingTerm r t Θ ω j =
      (∏ i ∈ Finset.range j, r (ω i)) * (t (ω j) + Θ (seqRestrict ω j)) := rfl

@[simp, grind =]
lemma randomCodingTerm_zero (r t : ι → ℝ) (Θ : Word ι → ℝ) (ω : ℕ → ι) :
    randomCodingTerm r t Θ ω 0 = t (ω 0) + Θ [] := by
  simp [randomCodingTerm_def]

@[simp, grind =]
lemma randomCodingTerm_zero_perturb (r t : ι → ℝ) (ω : ℕ → ι) (j : ℕ) :
    randomCodingTerm r t 0 ω j = (∏ i ∈ Finset.range j, r (ω i)) * t (ω j) := by
  simp [randomCodingTerm_def]

private lemma wordProd_seqRestrict_eq_prod (r : ι → ℝ) (ω : ℕ → ι) (j : ℕ) :
    wordProd r (seqRestrict ω j) = ∏ i ∈ Finset.range j, r (ω i) := by
  induction j generalizing ω with
  | zero => simp
  | succ j ih =>
    rw [seqRestrict_succ, wordProd_cons, ih, Finset.prod_range_succ']
    simp [mul_comm]

/-- Rewriting the contraction prefactor of `Dynamics.randomCodingTerm` as `Dynamics.wordProd`. -/
theorem randomCodingTerm_eq_wordProd_mul (r t : ι → ℝ) (Θ : Word ι → ℝ) (ω : ℕ → ι) (j : ℕ) :
    randomCodingTerm r t Θ ω j =
      wordProd r (seqRestrict ω j) * (t (ω j) + Θ (seqRestrict ω j)) := by
  rw [randomCodingTerm_def, wordProd_seqRestrict_eq_prod]

/-- Shift-prepend recursion for `Dynamics.randomCodingTerm` at index $j + 1$. -/
theorem randomCodingTerm_seqPrepend_succ (r t : ι → ℝ) (Θ : Word ι → ℝ) (a : ι) (ω : ℕ → ι)
    (j : ℕ) :
    randomCodingTerm r t Θ (seqPrepend a ω) (j + 1) =
      r a * randomCodingTerm r t (fun w ↦ Θ (a :: w)) ω j := by
  rw [randomCodingTerm_def, randomCodingTerm_def, Finset.prod_range_succ',
    seqRestrict_seqPrepend_succ]
  simp only [seqPrepend_zero, seqPrepend_succ]
  ring

/-- The random symbolic coding map
$\Pi_{\underline{\Theta}}(\omega) = \sum_{j = 0}^{\infty} \lambda_{\omega^j} (t_{\omega_j} +
\Theta_{\omega^j})$. -/
noncomputable def randomCodingMap (r t : ι → ℝ) (Θ : Word ι → ℝ) (ω : ℕ → ι) : ℝ :=
  ∑' j : ℕ, randomCodingTerm r t Θ ω j

lemma randomCodingMap_def (r t : ι → ℝ) (Θ : Word ι → ℝ) (ω : ℕ → ι) :
    randomCodingMap r t Θ ω = ∑' j : ℕ, randomCodingTerm r t Θ ω j := rfl

/-- At zero perturbation, `Dynamics.randomCodingMap` reduces identically to
`Dynamics.affineSimCodingMap`. -/
@[simp, grind =]
theorem randomCodingMap_zero_perturb (r t : ι → ℝ) :
    randomCodingMap r t 0 = affineSimCodingMap r t := by
  ext ω
  rw [randomCodingMap_def, affineSimCodingMap_def]
  exact tsum_congr fun j ↦ by rw [randomCodingTerm_zero_perturb, mul_comm]

private lemma sup_toNNReal_lt_one [Fintype ι] {r : ι → ℝ} (hr1 : ∀ i, r i < 1) :
    ((Finset.univ.sup fun i : ι ↦ Real.toNNReal (r i) : ℝ≥0) : ℝ) < 1 :=
  NNReal.coe_lt_one.mpr <| (Finset.sup_lt_iff (bot_lt_iff_ne_bot.mpr one_ne_zero)).mpr
    fun i _ ↦ Real.toNNReal_lt_one.mpr (hr1 i)

private lemma norm_randomCodingTerm_le [Fintype ι] {r t : ι → ℝ} {Θ : Word ι → ℝ} {B : ℝ}
    (hr0 : ∀ i, 0 < r i) (hΘ : ∀ w, |Θ w| ≤ B) (ω : ℕ → ι) (j : ℕ) :
    ‖randomCodingTerm r t Θ ω j‖ ≤
      ((∑ i : ι, |t i|) + max 0 B) *
        ((Finset.univ.sup fun i : ι ↦ Real.toNNReal (r i) : ℝ≥0) : ℝ) ^ j := by
  set ρ : ℝ := ((Finset.univ.sup fun i : ι ↦ Real.toNNReal (r i) : ℝ≥0) : ℝ)
  have hle_ρ : ∀ i : ι, r i ≤ ρ := fun i ↦ (Real.coe_toNNReal _ (hr0 i).le).symm.trans_le
    (NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun k ↦ Real.toNNReal (r k)) (Finset.mem_univ i)))
  have hprod_nn : 0 ≤ ∏ i ∈ Finset.range j, r (ω i) :=
    Finset.prod_nonneg fun i _ ↦ (hr0 (ω i)).le
  have hprod_le : ∏ i ∈ Finset.range j, r (ω i) ≤ ρ ^ j :=
    (Finset.prod_le_prod₀ (fun i _ ↦ (hr0 (ω i)).le) (fun i _ ↦ hle_ρ (ω i))).trans_eq (by simp)
  have htrans_le : |t (ω j) + Θ (seqRestrict ω j)| ≤ (∑ i : ι, |t i|) + max 0 B := by
    have ht_le : |t (ω j)| ≤ ∑ i : ι, |t i| :=
      Finset.single_le_sum (fun i _ ↦ abs_nonneg (t i)) (Finset.mem_univ (ω j))
    have hΘ_le : |Θ (seqRestrict ω j)| ≤ max 0 B := (hΘ (seqRestrict ω j)).trans (le_max_right 0 B)
    exact (abs_add_le _ _).trans (add_le_add ht_le hΘ_le)
  rw [randomCodingTerm_def, Real.norm_eq_abs, abs_mul, abs_of_nonneg hprod_nn, mul_comm]
  exact mul_le_mul htrans_le hprod_le hprod_nn
    (add_nonneg (Finset.sum_nonneg fun i _ ↦ abs_nonneg (t i)) (le_max_left 0 B))

/-- Summability of `Dynamics.randomCodingTerm` for any uniformly bounded perturbation on a finite
contracting IFS. -/
theorem summable_randomCodingTerm [Finite ι] {r t : ι → ℝ} {Θ : Word ι → ℝ} {B : ℝ}
    (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1) (hΘ : ∀ w, |Θ w| ≤ B) (ω : ℕ → ι) :
    Summable (randomCodingTerm r t Θ ω) := by
  cases nonempty_fintype ι
  exact Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (NNReal.coe_nonneg _) (sup_toNNReal_lt_one hr1)).mul_left _)
    (norm_randomCodingTerm_le hr0 hΘ ω)

/-- Finite partial sums of `Dynamics.randomCodingTerm` converge to `Dynamics.randomCodingMap`. -/
theorem tendsto_sum_randomCodingTerm [Finite ι] {r t : ι → ℝ} {Θ : Word ι → ℝ} {B : ℝ}
    (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1) (hΘ : ∀ w, |Θ w| ≤ B) (ω : ℕ → ι) :
    Tendsto (fun n : ℕ ↦ ∑ j ∈ Finset.range n, randomCodingTerm r t Θ ω j) atTop
      (𝓝 (randomCodingMap r t Θ ω)) := by
  rw [randomCodingMap_def]
  exact (summable_randomCodingTerm hr0 hr1 hΘ ω).hasSum.tendsto_sum_nat

/-- Perturbed tree self-similarity: $\Pi_{\underline{\Theta}}(a\omega) =
r_a \Pi_{\underline{\Theta}^{(a)}}(\omega) + t_a + \Theta_{\emptyset}$. -/
theorem randomCodingMap_seqPrepend [Finite ι] {r t : ι → ℝ} {Θ : Word ι → ℝ} {B : ℝ}
    (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1) (hΘ : ∀ w, |Θ w| ≤ B) (a : ι) (ω : ℕ → ι) :
    randomCodingMap r t Θ (seqPrepend a ω) =
      r a * randomCodingMap r t (fun w ↦ Θ (a :: w)) ω + t a + Θ [] := by
  rw [randomCodingMap_def,
    (summable_randomCodingTerm hr0 hr1 hΘ (seqPrepend a ω)).tsum_eq_zero_add]
  simp only [randomCodingTerm_zero, seqPrepend_zero, randomCodingTerm_seqPrepend_succ,
    tsum_mul_left, ← randomCodingMap_def]
  ring

/-- The random self-similar attractor
$\Lambda_{\underline{\Theta}} = \Pi_{\underline{\Theta}}(\Omega) \subseteq \mathbb{R}$. -/
noncomputable def randomAttractor (r t : ι → ℝ) (Θ : Word ι → ℝ) : Set ℝ :=
  Set.range (randomCodingMap r t Θ)

lemma randomAttractor_def (r t : ι → ℝ) (Θ : Word ι → ℝ) :
    randomAttractor r t Θ = Set.range (randomCodingMap r t Θ) := rfl

@[simp, grind =]
lemma mem_randomAttractor_iff {r t : ι → ℝ} {Θ : Word ι → ℝ} {x : ℝ} :
    x ∈ randomAttractor r t Θ ↔ ∃ ω : ℕ → ι, randomCodingMap r t Θ ω = x := Iff.rfl

@[simp, grind =]
lemma randomAttractor_zero_perturb (r t : ι → ℝ) :
    randomAttractor r t 0 = Set.range (affineSimCodingMap r t) := by
  rw [randomAttractor_def, randomCodingMap_zero_perturb]

/-- The random projected measure
$\nu_{\underline{\Theta}} = (\Pi_{\underline{\Theta}})_* \mu$ on $\mathbb{R}$. -/
noncomputable def randomProjMeasure [MeasurableSpace ι] (r t : ι → ℝ) (μ : Measure (ℕ → ι))
    (Θ : Word ι → ℝ) : Measure ℝ :=
  μ.map (randomCodingMap r t Θ)

lemma randomProjMeasure_def [MeasurableSpace ι] (r t : ι → ℝ) (μ : Measure (ℕ → ι))
    (Θ : Word ι → ℝ) :
    randomProjMeasure r t μ Θ = μ.map (randomCodingMap r t Θ) := rfl

@[simp, grind =]
lemma randomProjMeasure_zero_perturb [MeasurableSpace ι] (r t : ι → ℝ) (μ : Measure (ℕ → ι)) :
    randomProjMeasure r t μ 0 = μ.map (affineSimCodingMap r t) := by
  rw [randomProjMeasure_def, randomCodingMap_zero_perturb]

/-- The i.i.d. tree perturbation law $\mathbb{P}$ on $\mathbb{R}^{\Omega^*}$, assigning independent
copies of `θLaw` to every finite word $w \in \mathrm{Word}\,\iota$. -/
noncomputable def treePerturbMeasure (ι : Type*) (θLaw : Measure ℝ) : Measure (Word ι → ℝ) :=
  Measure.infinitePi fun _ : Word ι ↦ θLaw

lemma treePerturbMeasure_def (ι : Type*) (θLaw : Measure ℝ) :
    treePerturbMeasure ι θLaw = Measure.infinitePi fun _ : Word ι ↦ θLaw := rfl

/-- When `θLaw` is a probability measure on $\mathbb{R}$, `Dynamics.treePerturbMeasure ι θLaw` is a
probability measure on $\mathbb{R}^{\Omega^*}$. -/
instance isProbabilityMeasure_treePerturbMeasure (ι : Type*) (θLaw : Measure ℝ)
    [IsProbabilityMeasure θLaw] : IsProbabilityMeasure (treePerturbMeasure ι θLaw) := by
  rw [treePerturbMeasure_def]
  infer_instance

end RandomCoding

/-! ### Section 2: Uniformly Bounded Perturbation Space and Deterministic Support Interval -/

section BoundedPerturbSpace

/-- The compact product space $\mathbb{T} = [-B, B]^{\Omega^*}$ of tree perturbations uniformly
bounded by $B$ across all finite words. -/
abbrev BoundedPerturbSpace (ι : Type*) (B : ℝ) := Word ι → Set.Icc (-B) B

/-- For $B \ge 0$, `Dynamics.BoundedPerturbSpace ι B` is nonempty. -/
theorem nonempty_boundedPerturbSpace (ι : Type*) {B : ℝ} (hB : 0 ≤ B) :
    Nonempty (BoundedPerturbSpace ι B) :=
  ⟨fun _ ↦ ⟨0, neg_nonpos.mpr hB, hB⟩⟩

/-- Canonical coordinatewise inclusion of `Dynamics.BoundedPerturbSpace ι B` into
$\mathbb{R}^{\Omega^*}$. -/
def coeBoundedPerturb {ι : Type*} {B : ℝ} (Θ : BoundedPerturbSpace ι B) : Word ι → ℝ :=
  fun w ↦ (Θ w : ℝ)

lemma coeBoundedPerturb_def {ι : Type*} {B : ℝ} (Θ : BoundedPerturbSpace ι B) :
    coeBoundedPerturb Θ = fun w ↦ (Θ w : ℝ) := rfl

@[simp, grind =]
lemma coeBoundedPerturb_apply {ι : Type*} {B : ℝ} (Θ : BoundedPerturbSpace ι B) (w : Word ι) :
    coeBoundedPerturb Θ w = (Θ w : ℝ) := rfl

/-- Every coordinate of `Dynamics.coeBoundedPerturb Θ` lies in $[-B, B]$. -/
theorem coeBoundedPerturb_mem_Icc {ι : Type*} {B : ℝ} (Θ : BoundedPerturbSpace ι B) (w : Word ι) :
    coeBoundedPerturb Θ w ∈ Set.Icc (-B) B := (Θ w).2

/-- Uniform coordinate bound $|\Theta_w| \le B$ on `Dynamics.BoundedPerturbSpace ι B`. -/
theorem abs_coeBoundedPerturb_le {ι : Type*} {B : ℝ} (Θ : BoundedPerturbSpace ι B) (w : Word ι) :
    |coeBoundedPerturb Θ w| ≤ B := abs_le.mpr (Θ w).2

/-- Injectivity of `Dynamics.coeBoundedPerturb`. -/
theorem coeBoundedPerturb_injective {ι : Type*} {B : ℝ} :
    Function.Injective (coeBoundedPerturb (ι := ι) (B := B)) := by
  intro Θ₁ Θ₂ h
  ext w
  exact congrFun h w

/-- Continuity of `Dynamics.coeBoundedPerturb` for the product topologies. -/
theorem continuous_coeBoundedPerturb {ι : Type*} {B : ℝ} :
    Continuous (coeBoundedPerturb (ι := ι) (B := B)) :=
  continuous_pi fun w ↦ continuous_subtype_val.comp (continuous_apply w)

/-- `Dynamics.coeBoundedPerturb` is a closed topological embedding into $\mathbb{R}^{\Omega^*}$. -/
theorem isClosedEmbedding_coeBoundedPerturb {ι : Type*} {B : ℝ} :
    Topology.IsClosedEmbedding (coeBoundedPerturb (ι := ι) (B := B)) :=
  continuous_coeBoundedPerturb.isClosedEmbedding coeBoundedPerturb_injective

/-- Product-$\sigma$-algebra measurability of `Dynamics.coeBoundedPerturb`. -/
theorem measurable_coeBoundedPerturb {ι : Type*} {B : ℝ} :
    Measurable (coeBoundedPerturb (ι := ι) (B := B)) :=
  Measurable.of_eval fun w ↦ measurable_subtype_coe.comp (measurable_pi_apply w)

/-- Over a countable alphabet, `Dynamics.coeBoundedPerturb` is a Borel measurable embedding. -/
theorem measurableEmbedding_coeBoundedPerturb {ι : Type*} [Countable ι] (B : ℝ) :
    MeasurableEmbedding (coeBoundedPerturb (ι := ι) (B := B)) :=
  isClosedEmbedding_coeBoundedPerturb.measurableEmbedding

/-- The range of `Dynamics.coeBoundedPerturb` consists of all real trees uniformly bounded in
$[-B, B]$. -/
theorem range_coeBoundedPerturb (ι : Type*) (B : ℝ) :
    Set.range (coeBoundedPerturb (ι := ι) (B := B)) =
      {Θ : Word ι → ℝ | ∀ w, Θ w ∈ Set.Icc (-B) B} := by
  ext Θ
  simp only [Set.mem_range, Set.mem_ofPred_eq]
  exact ⟨fun ⟨Θ₀, h⟩ w ↦ h ▸ (Θ₀ w).2, fun h ↦ ⟨fun w ↦ ⟨Θ w, h w⟩, rfl⟩⟩

/-- Over a countable alphabet, `Set.range coeBoundedPerturb` is measurable in
$\mathbb{R}^{\Omega^*}$. -/
theorem measurableSet_range_coeBoundedPerturb {ι : Type*} [Countable ι] (B : ℝ) :
    MeasurableSet (Set.range (coeBoundedPerturb (ι := ι) (B := B))) :=
  (measurableEmbedding_coeBoundedPerturb B).measurableSet_range

end BoundedPerturbSpace

section SupportAndContinuity
variable {ι : Type*}

/-- Deterministic radius $R = \frac{\sum_i |t_i| + \max(0, B)}{1 - \max_i r_i}$ uniformly bounding
$|\Pi_{\underline{\Theta}}(\omega)|$ for all $|\Theta_w| \le B$. -/
noncomputable def randomSupportRadius [Fintype ι] (r t : ι → ℝ) (B : ℝ) : ℝ :=
  ((∑ i : ι, |t i|) + max 0 B) /
    (1 - ((Finset.univ.sup fun i : ι ↦ Real.toNNReal (r i) : ℝ≥0) : ℝ))

lemma randomSupportRadius_def [Fintype ι] (r t : ι → ℝ) (B : ℝ) :
    randomSupportRadius r t B =
      ((∑ i : ι, |t i|) + max 0 B) /
        (1 - ((Finset.univ.sup fun i : ι ↦ Real.toNNReal (r i) : ℝ≥0) : ℝ)) := rfl

/-- Deterministic compact enclosing interval $[-(R + 1), R + 1]$ strictly containing
$\Lambda_{\underline{\Theta}}$ in its interior for all perturbations bounded by $B$. -/
noncomputable def randomSupportInterval [Fintype ι] (r t : ι → ℝ) (B : ℝ) : Set ℝ :=
  Set.Icc (-(randomSupportRadius r t B + 1)) (randomSupportRadius r t B + 1)

lemma randomSupportInterval_def [Fintype ι] (r t : ι → ℝ) (B : ℝ) :
    randomSupportInterval r t B =
      Set.Icc (-(randomSupportRadius r t B + 1)) (randomSupportRadius r t B + 1) := rfl

@[simp, grind =]
lemma mem_randomSupportInterval_iff [Fintype ι] {r t : ι → ℝ} {B x : ℝ} :
    x ∈ randomSupportInterval r t B ↔
      -(randomSupportRadius r t B + 1) ≤ x ∧ x ≤ randomSupportRadius r t B + 1 := Iff.rfl

/-- `Dynamics.randomSupportInterval` is compact. -/
theorem isCompact_randomSupportInterval [Fintype ι] (r t : ι → ℝ) (B : ℝ) :
    IsCompact (randomSupportInterval r t B) := isCompact_Icc

/-- Under $r_i < 1$, `Dynamics.randomSupportRadius r t B` is nonnegative (with positive
denominator $1 - \max_i r_i > 0$). -/
theorem randomSupportRadius_nonneg [Fintype ι] {r : ι → ℝ} (t : ι → ℝ) (B : ℝ)
    (hr1 : ∀ i, r i < 1) :
    0 ≤ randomSupportRadius r t B := by
  rw [randomSupportRadius_def]
  exact div_nonneg
    (add_nonneg (Finset.sum_nonneg fun i _ ↦ abs_nonneg (t i)) (le_max_left 0 B))
    (sub_pos.mpr (sup_toNNReal_lt_one hr1)).le

/-- Under $r_i < 1$, `Dynamics.randomSupportInterval r t B` is nonempty. -/
theorem nonempty_randomSupportInterval [Fintype ι] {r : ι → ℝ} (t : ι → ℝ) (B : ℝ)
    (hr1 : ∀ i, r i < 1) :
    (randomSupportInterval r t B).Nonempty := by
  rw [randomSupportInterval_def, Set.nonempty_Icc]
  linarith [randomSupportRadius_nonneg t B hr1]

/-- Uniform deterministic bound $|\Pi_{\underline{\Theta}}(\omega)| \le R$ for any perturbation
tree satisfying $\forall w,\, |\Theta_w| \le B$. -/
theorem abs_randomCodingMap_le_randomSupportRadius [Fintype ι] {r t : ι → ℝ} {Θ : Word ι → ℝ}
    {B : ℝ} (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1) (hΘ : ∀ w, |Θ w| ≤ B) (ω : ℕ → ι) :
    |randomCodingMap r t Θ ω| ≤ randomSupportRadius r t B := by
  set ρ : ℝ := ((Finset.univ.sup fun i : ι ↦ Real.toNNReal (r i) : ℝ≥0) : ℝ)
  set M : ℝ := (∑ i : ι, |t i|) + max 0 B
  have hρ0 : 0 ≤ ρ := NNReal.coe_nonneg _
  have hρ1 : ρ < 1 := sup_toNNReal_lt_one hr1
  have hgeom : Summable (fun j : ℕ ↦ M * ρ ^ j) :=
    (summable_geometric_of_lt_one hρ0 hρ1).mul_left M
  calc |randomCodingMap r t Θ ω|
      = ‖∑' j : ℕ, randomCodingTerm r t Θ ω j‖ := by
        rw [randomCodingMap_def, Real.norm_eq_abs]
    _ ≤ ∑' j : ℕ, ‖randomCodingTerm r t Θ ω j‖ :=
        norm_tsum_le_tsum_norm (summable_randomCodingTerm hr0 hr1 hΘ ω).norm
    _ ≤ ∑' j : ℕ, M * ρ ^ j :=
        (summable_randomCodingTerm hr0 hr1 hΘ ω).norm.tsum_le_tsum
          (norm_randomCodingTerm_le hr0 hΘ ω) hgeom
    _ = randomSupportRadius r t B := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one hρ0 hρ1, randomSupportRadius_def,
          div_eq_mul_inv]

/-- Every uniformly bounded perturbation places $\Lambda_{\underline{\Theta}}$ inside $[-R, R]$. -/
theorem randomAttractor_subset_Icc_randomSupportRadius [Fintype ι] {r t : ι → ℝ}
    {Θ : Word ι → ℝ} {B : ℝ} (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1) (hΘ : ∀ w, |Θ w| ≤ B) :
    randomAttractor r t Θ ⊆ Set.Icc (-randomSupportRadius r t B) (randomSupportRadius r t B) := by
  rintro _ ⟨ω, rfl⟩
  exact abs_le.mp (abs_randomCodingMap_le_randomSupportRadius hr0 hr1 hΘ ω)

/-- Every uniformly bounded perturbation places $\Lambda_{\underline{\Theta}}$ strictly inside the
open interval $(-(R + 1), R + 1)$. -/
theorem randomAttractor_subset_Ioo_randomSupportRadius_add_one [Fintype ι] {r t : ι → ℝ}
    {Θ : Word ι → ℝ} {B : ℝ} (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1) (hΘ : ∀ w, |Θ w| ≤ B) :
    randomAttractor r t Θ ⊆
      Set.Ioo (-(randomSupportRadius r t B + 1)) (randomSupportRadius r t B + 1) := by
  intro x hx
  obtain ⟨h1, h2⟩ := randomAttractor_subset_Icc_randomSupportRadius hr0 hr1 hΘ hx
  exact ⟨by linarith, by linarith⟩

/-- Every uniformly bounded perturbation places $\Lambda_{\underline{\Theta}}$ inside
`Dynamics.randomSupportInterval r t B`. -/
theorem randomAttractor_subset_randomSupportInterval [Fintype ι] {r t : ι → ℝ}
    {Θ : Word ι → ℝ} {B : ℝ} (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1) (hΘ : ∀ w, |Θ w| ≤ B) :
    randomAttractor r t Θ ⊆ randomSupportInterval r t B :=
  (randomAttractor_subset_Ioo_randomSupportRadius_add_one hr0 hr1 hΘ).trans Set.Ioo_subset_Icc_self

private lemma seqRestrict_eq_ofFn (ω : ℕ → ι) (j : ℕ) :
    seqRestrict ω j = List.ofFn (fun k : Fin j ↦ ω k) := by
  induction j generalizing ω with
  | zero => simp
  | succ j ih =>
    rw [seqRestrict_succ, ih (seqShift ω), List.ofFn_succ]
    rfl

/-- Joint continuity of $(\omega, \underline{\Theta}) \mapsto \Pi_{\underline{\Theta}}(\omega)$ on
$\Omega \times \mathbb{T}$. -/
theorem continuous_uncurry_randomCodingMap_bounded [Finite ι] [TopologicalSpace ι]
    [DiscreteTopology ι] {r t : ι → ℝ} {B : ℝ} (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1) :
    Continuous (fun p : (ℕ → ι) × BoundedPerturbSpace ι B ↦
      randomCodingMap r t (coeBoundedPerturb p.2) p.1) := by
  cases nonempty_fintype ι
  classical
  refine continuous_tsum (fun j ↦ ?_)
    ((summable_geometric_of_lt_one (NNReal.coe_nonneg _) (sup_toNNReal_lt_one hr1)).mul_left
      ((∑ i : ι, |t i|) + max 0 B))
    (fun j p ↦ norm_randomCodingTerm_le hr0 (abs_coeBoundedPerturb_le p.2) p.1 j)
  have hprod : Continuous (fun p : (ℕ → ι) × BoundedPerturbSpace ι B ↦
      ∏ i ∈ Finset.range j, r (p.1 i)) :=
    continuous_finsetProd _ fun i _ ↦
      continuous_of_discreteTopology.comp ((continuous_apply i).comp continuous_fst)
  have ht : Continuous (fun p : (ℕ → ι) × BoundedPerturbSpace ι B ↦ t (p.1 j)) :=
    continuous_of_discreteTopology.comp ((continuous_apply j).comp continuous_fst)
  have hΘ_eval : Continuous (fun p : (ℕ → ι) × BoundedPerturbSpace ι B ↦
      coeBoundedPerturb p.2 (seqRestrict p.1 j)) := by
    have hproj : Continuous (fun ω : ℕ → ι ↦ fun k : Fin j ↦ ω k) :=
      continuous_pi fun k ↦ continuous_apply k.1
    have heq : (fun p : (ℕ → ι) × BoundedPerturbSpace ι B ↦
        coeBoundedPerturb p.2 (seqRestrict p.1 j)) =
        fun p ↦ ∑ u : Fin j → ι,
          (if (fun k : Fin j ↦ p.1 k) = u then (1 : ℝ) else 0) * (p.2 (List.ofFn u) : ℝ) := by
      ext p
      rw [coeBoundedPerturb_apply, seqRestrict_eq_ofFn]
      simp
    rw [heq]
    exact continuous_finsetSum _ fun u _ ↦
      ((continuous_of_discreteTopology (f := fun v : Fin j → ι ↦
        if v = u then (1 : ℝ) else 0)).comp (hproj.comp continuous_fst)).mul
        (continuous_subtype_val.comp ((continuous_apply (List.ofFn u)).comp continuous_snd))
  simp_rw [randomCodingTerm_def]
  exact hprod.mul (ht.add hΘ_eval)

/-- Continuity of $\omega \mapsto \Pi_{\underline{\Theta}}(\omega)$ on the discrete symbolic
product space for any uniformly bounded perturbation $\underline{\Theta}$. -/
theorem continuous_randomCodingMap_of_bdd [Finite ι] [TopologicalSpace ι] [DiscreteTopology ι]
    {r t : ι → ℝ} {Θ : Word ι → ℝ} {B : ℝ} (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1)
    (hΘ : ∀ w, |Θ w| ≤ B) :
    Continuous (randomCodingMap r t Θ) := by
  let Θ₀ : BoundedPerturbSpace ι B := fun w ↦ ⟨Θ w, abs_le.mp (hΘ w)⟩
  have heq : randomCodingMap r t Θ = fun ω ↦ randomCodingMap r t (coeBoundedPerturb Θ₀) ω := rfl
  rw [heq]
  exact (continuous_uncurry_randomCodingMap_bounded hr0 hr1).comp
    (continuous_id.prodMk continuous_const)

/-- Measurability of $\omega \mapsto \Pi_{\underline{\Theta}}(\omega)$ on the discrete symbolic
measurable space for any uniformly bounded perturbation $\underline{\Theta}$. -/
theorem measurable_randomCodingMap_of_bdd [Finite ι] [MeasurableSpace ι]
    [DiscreteMeasurableSpace ι] {r t : ι → ℝ} {Θ : Word ι → ℝ} {B : ℝ}
    (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1) (hΘ : ∀ w, |Θ w| ≤ B) :
    Measurable (randomCodingMap r t Θ) := by
  refine measurable_of_tendsto_metrizable
    (f := fun n ω ↦ ∑ j ∈ Finset.range n, randomCodingTerm r t Θ ω j) (fun n ↦ ?_)
    (tendsto_pi_nhds.mpr fun ω ↦ tendsto_sum_randomCodingTerm hr0 hr1 hΘ ω)
  refine Finset.measurable_sum _ fun j _ ↦ ?_
  have hprod : Measurable (fun ω : ℕ → ι ↦ ∏ i ∈ Finset.range j, r (ω i)) :=
    Finset.measurable_prod _ fun i _ ↦ Measurable.of_discrete.comp (measurable_pi_apply i)
  have ht : Measurable (fun ω : ℕ → ι ↦ t (ω j)) :=
    Measurable.of_discrete.comp (measurable_pi_apply j)
  have hΘ_eval : Measurable (fun ω : ℕ → ι ↦ Θ (seqRestrict ω j)) := by
    simp_rw [seqRestrict_eq_ofFn]
    exact (Measurable.of_discrete (f := fun v : Fin j → ι ↦ Θ (List.ofFn v))).comp
      (Measurable.of_eval fun k : Fin j ↦ measurable_pi_apply k.1)
  simp_rw [randomCodingTerm_def]
  exact hprod.mul (ht.add hΘ_eval)

/-- The random attractor $\Lambda_{\underline{\Theta}}$ is compact for every uniformly bounded
perturbation $\underline{\Theta}$. -/
theorem isCompact_randomAttractor_of_bdd [Finite ι] {r t : ι → ℝ} {Θ : Word ι → ℝ} {B : ℝ}
    (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1) (hΘ : ∀ w, |Θ w| ≤ B) :
    IsCompact (randomAttractor r t Θ) := by
  let _ : TopologicalSpace ι := ⊥
  have _ : DiscreteTopology ι := ⟨rfl⟩
  exact isCompact_range (continuous_randomCodingMap_of_bdd hr0 hr1 hΘ)

/-- Over a nonempty alphabet, $\Lambda_{\underline{\Theta}}$ is nonempty. -/
theorem randomAttractor_nonempty [Nonempty ι] (r t : ι → ℝ) (Θ : Word ι → ℝ) :
    (randomAttractor r t Θ).Nonempty :=
  Set.range_nonempty _

/-- When $\mu$ is a symbolic probability measure and $\underline{\Theta}$ is uniformly bounded,
$\nu_{\underline{\Theta}}$ is a Borel probability measure on $\mathbb{R}$. -/
theorem isProbabilityMeasure_randomProjMeasure_of_bdd [Finite ι] [MeasurableSpace ι]
    [DiscreteMeasurableSpace ι] {r t : ι → ℝ} {μ : Measure (ℕ → ι)} [IsProbabilityMeasure μ]
    {Θ : Word ι → ℝ} {B : ℝ} (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1)
    (hΘ : ∀ w, |Θ w| ≤ B) :
    IsProbabilityMeasure (randomProjMeasure r t μ Θ) := by
  rw [randomProjMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_randomCodingMap_of_bdd hr0 hr1 hΘ).aemeasurable).mpr inferInstance

/-- The random projected measure $\nu_{\underline{\Theta}}$ assigns zero mass to the complement of
$\Lambda_{\underline{\Theta}}$. -/
theorem randomProjMeasure_compl_randomAttractor_eq_zero [Finite ι] [MeasurableSpace ι]
    [DiscreteMeasurableSpace ι] {r t : ι → ℝ} (μ : Measure (ℕ → ι)) {Θ : Word ι → ℝ} {B : ℝ}
    (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1) (hΘ : ∀ w, |Θ w| ≤ B) :
    randomProjMeasure r t μ Θ (randomAttractor r t Θ)ᶜ = 0 := by
  rw [randomProjMeasure_def, Measure.map_apply (measurable_randomCodingMap_of_bdd hr0 hr1 hΘ)
    (isCompact_randomAttractor_of_bdd hr0 hr1 hΘ).isClosed.measurableSet.compl,
    randomAttractor_def, show randomCodingMap r t Θ ⁻¹' (Set.range (randomCodingMap r t Θ))ᶜ = ∅
      by ext ω; simp,
    measure_empty]

/-- For every perturbation bounded by $B$, $\nu_{\underline{\Theta}}$ assigns zero mass outside
$[-R, R]$. -/
theorem randomProjMeasure_compl_Icc_randomSupportRadius_eq_zero [Fintype ι] [MeasurableSpace ι]
    [DiscreteMeasurableSpace ι] {r t : ι → ℝ} (μ : Measure (ℕ → ι)) {Θ : Word ι → ℝ} {B : ℝ}
    (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1) (hΘ : ∀ w, |Θ w| ≤ B) :
    randomProjMeasure r t μ Θ
      (Set.Icc (-randomSupportRadius r t B) (randomSupportRadius r t B))ᶜ = 0 :=
  measure_mono_null
    (Set.compl_subset_compl.mpr (randomAttractor_subset_Icc_randomSupportRadius hr0 hr1 hΘ))
    (randomProjMeasure_compl_randomAttractor_eq_zero μ hr0 hr1 hΘ)

/-- For every perturbation bounded by $B$, $\nu_{\underline{\Theta}}$ assigns zero mass outside
`Dynamics.randomSupportInterval r t B`. -/
theorem randomProjMeasure_compl_randomSupportInterval_eq_zero [Fintype ι] [MeasurableSpace ι]
    [DiscreteMeasurableSpace ι] {r t : ι → ℝ} (μ : Measure (ℕ → ι)) {Θ : Word ι → ℝ} {B : ℝ}
    (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1) (hΘ : ∀ w, |Θ w| ≤ B) :
    randomProjMeasure r t μ Θ (randomSupportInterval r t B)ᶜ = 0 :=
  measure_mono_null
    (Set.compl_subset_compl.mpr (randomAttractor_subset_randomSupportInterval hr0 hr1 hΘ))
    (randomProjMeasure_compl_randomAttractor_eq_zero μ hr0 hr1 hΘ)

end SupportAndContinuity

section BoundedTreeMeasure

/-- The i.i.d. tree perturbation law restricted to the compact space
$\mathbb{T} = [-B, B]^{\Omega^*}$. -/
noncomputable def boundedTreeMeasure (ι : Type*) {B : ℝ} (θLaw : Measure ℝ) :
    Measure (BoundedPerturbSpace ι B) :=
  Measure.infinitePi fun _ : Word ι ↦ θLaw.comap Subtype.val

lemma boundedTreeMeasure_def (ι : Type*) {B : ℝ} (θLaw : Measure ℝ) :
    boundedTreeMeasure (B := B) ι θLaw =
      Measure.infinitePi fun _ : Word ι ↦ θLaw.comap Subtype.val := rfl

/-- Any nonzero measure on $\mathbb{R}$ vanishing outside $[-B, B]$ forces $B \ge 0$. -/
theorem nonneg_of_measure_compl_Icc_eq_zero {B : ℝ} {θLaw : Measure ℝ} (hθ : θLaw ≠ 0)
    (hsupp : θLaw (Set.Icc (-B) B)ᶜ = 0) : 0 ≤ B := by
  by_contra hlt
  push Not at hlt
  have hempty : Set.Icc (-B) B = ∅ := Set.Icc_eq_empty (by linarith)
  rw [hempty, Set.compl_empty, Measure.measure_univ_eq_zero] at hsupp
  exact hθ hsupp

/-- Pulling back a probability measure `θLaw` supported on $[-B, B]$ along `Subtype.val` yields a
probability measure on `Set.Icc (-B) B`. -/
theorem isProbabilityMeasure_comap_Icc {B : ℝ} {θLaw : Measure ℝ} [IsProbabilityMeasure θLaw]
    (hsupp : θLaw (Set.Icc (-B) B)ᶜ = 0) :
    IsProbabilityMeasure (θLaw.comap (Subtype.val : Set.Icc (-B) B → ℝ)) := by
  refine ⟨?_⟩
  rw [comap_subtype_coe_apply measurableSet_Icc, Set.image_univ, Subtype.range_coe]
  exact (prob_compl_eq_zero_iff measurableSet_Icc).mp hsupp

/-- When `θLaw` is a probability measure supported on $[-B, B]$,
`Dynamics.boundedTreeMeasure ι θLaw` is a probability measure on $\mathbb{T}$. -/
theorem isProbabilityMeasure_boundedTreeMeasure (ι : Type*) {B : ℝ} {θLaw : Measure ℝ}
    [IsProbabilityMeasure θLaw] (hsupp : θLaw (Set.Icc (-B) B)ᶜ = 0) :
    IsProbabilityMeasure (boundedTreeMeasure (B := B) ι θLaw) := by
  have hprob : IsProbabilityMeasure (θLaw.comap (Subtype.val : Set.Icc (-B) B → ℝ)) :=
    isProbabilityMeasure_comap_Icc hsupp
  rw [boundedTreeMeasure_def]
  infer_instance

/-- Pushing `Dynamics.boundedTreeMeasure` forward along `Dynamics.coeBoundedPerturb` recovers
`Dynamics.treePerturbMeasure` (`Measure.eq_infinitePi`). -/
theorem boundedTreeMeasure_map_coeBoundedPerturb (ι : Type*) {B : ℝ} {θLaw : Measure ℝ}
    [IsProbabilityMeasure θLaw] (hsupp : θLaw (Set.Icc (-B) B)ᶜ = 0) :
    (boundedTreeMeasure (B := B) ι θLaw).map coeBoundedPerturb = treePerturbMeasure ι θLaw := by
  have hprob : IsProbabilityMeasure (θLaw.comap (Subtype.val : Set.Icc (-B) B → ℝ)) :=
    isProbabilityMeasure_comap_Icc hsupp
  have hmap_coord : (θLaw.comap (Subtype.val : Set.Icc (-B) B → ℝ)).map Subtype.val = θLaw := by
    rw [map_comap_subtype_coe measurableSet_Icc, Measure.restrict_eq_self_of_ae_mem]
    rwa [ae_iff]
  rw [boundedTreeMeasure_def, treePerturbMeasure_def]
  refine Measure.eq_infinitePi _ fun s u hu ↦ ?_
  rw [Measure.map_apply measurable_coeBoundedPerturb (.pi s.countable_toSet fun i _ ↦ hu i)]
  have hpre : coeBoundedPerturb (ι := ι) (B := B) ⁻¹' ((s : Set (Word ι)).pi u) =
      (s : Set (Word ι)).pi (fun w ↦ Subtype.val ⁻¹' u w) := by
    ext Θ
    simp [coeBoundedPerturb_apply]
  rw [hpre, Measure.infinitePi_pi _ (fun w _ ↦ measurable_subtype_coe (hu w))]
  refine Finset.prod_congr rfl fun w _ ↦ ?_
  rw [← Measure.map_apply measurable_subtype_coe (hu w), hmap_coord]

/-- Over a countable alphabet, `Dynamics.treePerturbMeasure` concentrates on
`Set.range coeBoundedPerturb`. -/
theorem treePerturbMeasure_compl_range_coeBoundedPerturb_eq_zero (ι : Type*) [Countable ι]
    {B : ℝ} {θLaw : Measure ℝ} [IsProbabilityMeasure θLaw]
    (hsupp : θLaw (Set.Icc (-B) B)ᶜ = 0) :
    treePerturbMeasure ι θLaw (Set.range (coeBoundedPerturb (ι := ι) (B := B)))ᶜ = 0 := by
  rw [← boundedTreeMeasure_map_coeBoundedPerturb ι hsupp,
    Measure.map_apply measurable_coeBoundedPerturb (measurableSet_range_coeBoundedPerturb B).compl,
    show coeBoundedPerturb (ι := ι) (B := B) ⁻¹'
      (Set.range (coeBoundedPerturb (ι := ι) (B := B)))ᶜ = ∅ by ext Θ; simp,
    measure_empty]

/-- Exact equivalence between almost-everywhere statements on `Dynamics.boundedTreeMeasure` and on
`Dynamics.treePerturbMeasure` for arbitrary (not necessarily measurable) predicates $P$. -/
theorem ae_treePerturbMeasure_iff_ae_boundedTreeMeasure {ι : Type*} [Countable ι] {B : ℝ}
    {θLaw : Measure ℝ} [IsProbabilityMeasure θLaw] (hsupp : θLaw (Set.Icc (-B) B)ᶜ = 0)
    {P : (Word ι → ℝ) → Prop} :
    (∀ᵐ Θ ∂treePerturbMeasure ι θLaw, P Θ) ↔
      (∀ᵐ Θ ∂boundedTreeMeasure (B := B) ι θLaw, P (coeBoundedPerturb Θ)) := by
  rw [← boundedTreeMeasure_map_coeBoundedPerturb ι hsupp,
    (measurableEmbedding_coeBoundedPerturb B).ae_map_iff]

/-- Unconditional transfer of almost-everywhere properties from the compact space
`Dynamics.boundedTreeMeasure` to the ambient law `Dynamics.treePerturbMeasure` for any predicate
$P : (\mathrm{Word}\,\iota \to \mathbb{R}) \to \mathrm{Prop}$. -/
theorem ae_treePerturbMeasure_of_ae_boundedTreeMeasure {ι : Type*} [Countable ι] {B : ℝ}
    {θLaw : Measure ℝ} [IsProbabilityMeasure θLaw] (hsupp : θLaw (Set.Icc (-B) B)ᶜ = 0)
    {P : (Word ι → ℝ) → Prop}
    (hP : ∀ᵐ Θ ∂boundedTreeMeasure (B := B) ι θLaw, P (coeBoundedPerturb Θ)) :
    ∀ᵐ Θ ∂treePerturbMeasure ι θLaw, P Θ :=
  (ae_treePerturbMeasure_iff_ae_boundedTreeMeasure hsupp).mpr hP

/-- Coordinate characteristic-function identity on `Set.Icc (-B) B` under `θLaw.comap Subtype.val`.
-/
theorem integral_exp_comap_Icc_eq_charFun {B : ℝ} {θLaw : Measure ℝ}
    (hsupp : θLaw (Set.Icc (-B) B)ᶜ = 0) (ξ : ℝ) :
    ∫ x : Set.Icc (-B) B, Complex.exp (↑ξ * ↑(x : ℝ) * Complex.I) ∂(θLaw.comap Subtype.val) =
      charFun θLaw ξ := by
  have hs : MeasurableSet (Set.Icc (-B) B) := measurableSet_Icc
  have hmap : (θLaw.comap (Subtype.val : Set.Icc (-B) B → ℝ)).map Subtype.val = θLaw := by
    rw [map_comap_subtype_coe hs, Measure.restrict_eq_self_of_ae_mem]
    rwa [ae_iff]
  rw [charFun_apply_real]
  conv_rhs => rw [← hmap]
  exact ((MeasurableEmbedding.subtype_coe hs).integral_map
    (fun y : ℝ ↦ Complex.exp (↑ξ * ↑y * Complex.I))).symm

end BoundedTreeMeasure

/-! ### Section 3: Symbolic Frostman Local Dimension and Perturbation Fourier Decay -/

section SymbolicFrostman
variable {ι : Type*}

/-- Symbolic Frostman local-dimension bound: $0 < K$, $1 < s'$, and
$\mu([w]) \le K r_w^{s'}$ for every finite word $w \in \Omega^*$. -/
def HasSymbolicLocalDimGt [MeasurableSpace ι] (r : ι → ℝ) (K s' : ℝ)
    (μ : Measure (ℕ → ι)) : Prop :=
  0 < K ∧ 1 < s' ∧ ∀ w : Word ι,
    μ (PiNat.wordCylinder w) ≤ ENNReal.ofReal (K * (wordProd r w) ^ s')

lemma hasSymbolicLocalDimGt_def [MeasurableSpace ι] (r : ι → ℝ) (K s' : ℝ)
    (μ : Measure (ℕ → ι)) :
    HasSymbolicLocalDimGt r K s' μ =
      (0 < K ∧ 1 < s' ∧ ∀ w : Word ι,
        μ (PiNat.wordCylinder w) ≤ ENNReal.ofReal (K * (wordProd r w) ^ s')) := rfl

@[simp, grind =]
lemma hasSymbolicLocalDimGt_iff [MeasurableSpace ι] {r : ι → ℝ} {K s' : ℝ}
    {μ : Measure (ℕ → ι)} :
    HasSymbolicLocalDimGt r K s' μ ↔
      0 < K ∧ 1 < s' ∧ ∀ w : Word ι,
        μ (PiNat.wordCylinder w) ≤ ENNReal.ofReal (K * (wordProd r w) ^ s') := Iff.rfl

lemma HasSymbolicLocalDimGt.const_pos [MeasurableSpace ι] {r : ι → ℝ} {K s' : ℝ}
    {μ : Measure (ℕ → ι)} (h : HasSymbolicLocalDimGt r K s' μ) : 0 < K := h.1

lemma HasSymbolicLocalDimGt.one_lt [MeasurableSpace ι] {r : ι → ℝ} {K s' : ℝ}
    {μ : Measure (ℕ → ι)} (h : HasSymbolicLocalDimGt r K s' μ) : 1 < s' := h.2.1

lemma HasSymbolicLocalDimGt.measure_wordCylinder_le [MeasurableSpace ι] {r : ι → ℝ} {K s' : ℝ}
    {μ : Measure (ℕ → ι)} (h : HasSymbolicLocalDimGt r K s' μ) (w : Word ι) :
    μ (PiNat.wordCylinder w) ≤ ENNReal.ofReal (K * (wordProd r w) ^ s') := h.2.2 w

/-- Evaluating `HasSymbolicLocalDimGt` on the empty word bounds the total mass $\mu(\Omega) \le K$.
-/
theorem HasSymbolicLocalDimGt.measure_univ_le [MeasurableSpace ι] {r : ι → ℝ} {K s' : ℝ}
    {μ : Measure (ℕ → ι)} (h : HasSymbolicLocalDimGt r K s' μ) :
    μ Set.univ ≤ ENNReal.ofReal K := by
  simpa using h.measure_wordCylinder_le []

/-- Any measure satisfying `Dynamics.HasSymbolicLocalDimGt` is finite. -/
theorem HasSymbolicLocalDimGt.isFiniteMeasure [MeasurableSpace ι] {r : ι → ℝ} {K s' : ℝ}
    {μ : Measure (ℕ → ι)} (h : HasSymbolicLocalDimGt r K s' μ) :
    IsFiniteMeasure μ :=
  ⟨h.measure_univ_le.trans_lt ENNReal.ofReal_lt_top⟩

private lemma mem_wordCylinder_seqRestrict (ω : ℕ → ι) (n : ℕ) :
    ω ∈ PiNat.wordCylinder (seqRestrict ω n) := by
  induction n generalizing ω with
  | zero => simp
  | succ n ih =>
    rw [PiNat.mem_wordCylinder_iff]
    intro i hi
    cases i with
    | zero => rfl
    | succ k =>
      exact PiNat.mem_wordCylinder_iff.mp (ih (seqShift ω)) k (Nat.lt_of_succ_lt_succ hi)

private lemma wordProd_rpow_eq {r : ι → ℝ} (hr0 : ∀ i, 0 < r i) (s : ℝ) (w : Word ι) :
    (wordProd r w) ^ s = wordProd (fun i ↦ (r i) ^ s) w := by
  induction w with
  | nil => simp
  | cons a u ih =>
    rw [wordProd_cons, wordProd_cons, Real.mul_rpow (hr0 a).le (wordProd_pos hr0 u).le, ih]

private lemma measure_wordCylinder_le_geometric [Fintype ι] [MeasurableSpace ι]
    {r : ι → ℝ} {K s' : ℝ} {μ : Measure (ℕ → ι)}
    (hr0 : ∀ i, 0 < r i) (h : HasSymbolicLocalDimGt r K s' μ)
    {w : Word ι} {n : ℕ} (hw : w.length = n) :
    μ (PiNat.wordCylinder w) ≤
      ENNReal.ofReal
        (K * (((Finset.univ.sup fun i : ι ↦ Real.toNNReal (r i) : ℝ≥0) : ℝ) ^ s') ^ n) := by
  set ρ : ℝ := ((Finset.univ.sup fun i : ι ↦ Real.toNNReal (r i) : ℝ≥0) : ℝ)
  have hle_ρ : ∀ i : ι, r i ≤ ρ := fun i ↦ (Real.coe_toNNReal _ (hr0 i).le).symm.trans_le
    (NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun k ↦ Real.toNNReal (r k)) (Finset.mem_univ i)))
  have hwp_le : wordProd r w ≤ ρ ^ n := by
    subst hw
    induction w with
    | nil => simp
    | cons a u ih =>
      rw [wordProd_cons, List.length_cons, pow_succ']
      exact mul_le_mul (hle_ρ a) ih (wordProd_pos hr0 u).le (NNReal.coe_nonneg _)
  refine (h.measure_wordCylinder_le w).trans (ENNReal.ofReal_le_ofReal ?_)
  have hs0 : 0 ≤ s' := by linarith [h.one_lt]
  have hrpow : (wordProd r w) ^ s' ≤ (ρ ^ s') ^ n := by
    calc (wordProd r w) ^ s'
        ≤ (ρ ^ n) ^ s' := Real.rpow_le_rpow (wordProd_pos hr0 w).le hwp_le hs0
      _ = (ρ ^ s') ^ n := by
        rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (NNReal.coe_nonneg _),
          ← Real.rpow_mul (NNReal.coe_nonneg _), mul_comm]
  exact mul_le_mul_of_nonneg_left hrpow h.const_pos.le

/-- Any measure satisfying `Dynamics.HasSymbolicLocalDimGt` on a finite contracting IFS is atomless
(`μ {ω} = 0`). -/
theorem HasSymbolicLocalDimGt.measure_singleton_eq_zero [Finite ι] [MeasurableSpace ι]
    {r : ι → ℝ} {K s' : ℝ} {μ : Measure (ℕ → ι)} (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1)
    (h : HasSymbolicLocalDimGt r K s' μ) (ω : ℕ → ι) :
    μ {ω} = 0 := by
  cases nonempty_fintype ι
  set ρ : ℝ := ((Finset.univ.sup fun i : ι ↦ Real.toNNReal (r i) : ℝ≥0) : ℝ)
  have hρs_lt : ρ ^ s' < 1 :=
    Real.rpow_lt_one (NNReal.coe_nonneg _) (sup_toNNReal_lt_one hr1) (by linarith [h.one_lt])
  have hρs_nn : 0 ≤ ρ ^ s' := Real.rpow_nonneg (NNReal.coe_nonneg _) _
  have htend : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (K * (ρ ^ s') ^ n)) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρs_nn hρs_lt).const_mul K)
  refine nonpos_iff_eq_zero.mp (le_of_tendsto_of_tendsto' tendsto_const_nhds htend fun n ↦ ?_)
  exact (measure_mono (Set.singleton_subset_iff.mpr (mem_wordCylinder_seqRestrict ω n))).trans
    (measure_wordCylinder_le_geometric hr0 h (length_seqRestrict ω n))

private lemma measurableSet_wordCylinder [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    (w : Word ι) : MeasurableSet (PiNat.wordCylinder w) := by
  have hcyl : PiNat.wordCylinder w =
      (Finset.range w.length : Set ℕ).pi
        (fun k ↦ (w[k]?.map fun a ↦ ({a} : Set ι)).getD Set.univ) := by
    ext ω
    simp only [PiNat.mem_wordCylinder_iff, Set.mem_pi, Finset.mem_coe, Finset.mem_range]
    exact ⟨fun h k hk ↦ by simp [List.getElem?_eq_getElem hk, h k hk],
      fun h k hk ↦ by simpa [List.getElem?_eq_getElem hk] using h k hk⟩
  rw [hcyl]
  exact MeasurableSet.pi (Finset.countable_toSet _) fun _ _ ↦ MeasurableSet.of_discrete

private lemma sum_wordsOfLengthFinset_measure_wordCylinder [Fintype ι] [MeasurableSpace ι]
    [DiscreteMeasurableSpace ι] (μ : Measure (ℕ → ι)) (n : ℕ) :
    ∑ w ∈ wordsOfLengthFinset ι n, μ (PiNat.wordCylinder w) = μ Set.univ := by
  have huniv : (⋃ w ∈ wordsOfLengthFinset ι n, PiNat.wordCylinder w) = Set.univ := by
    ext ω
    simp only [Set.mem_iUnion, mem_wordsOfLengthFinset_iff, Set.mem_univ, iff_true]
    exact ⟨seqRestrict ω n, length_seqRestrict ω n, mem_wordCylinder_seqRestrict ω n⟩
  have hdisj : Set.PairwiseDisjoint (wordsOfLengthFinset ι n : Set (Word ι)) PiNat.wordCylinder :=
      by
    intro u hu v hv huv
    rw [Function.onFun, Set.disjoint_left]
    intro ω hωu hωv
    have hul : u.length = n := mem_wordsOfLengthFinset_iff.mp hu
    have hvl : v.length = n := mem_wordsOfLengthFinset_iff.mp hv
    exact huv (List.ext_getElem (hul.trans hvl.symm) fun k hk₁ hk₂ ↦
      (PiNat.mem_wordCylinder_iff.mp hωu k hk₁).symm.trans
        (PiNat.mem_wordCylinder_iff.mp hωv k hk₂))
  rw [← huniv, measure_biUnion_finset hdisj (fun w _ ↦ measurableSet_wordCylinder w)]

/-- Under `Dynamics.HasSymbolicLocalDimGt`, for $\mu^p$-almost every $p$-tuple
$(\omega^{(1)}, \ldots, \omega^{(p)})$ the coordinates are pairwise distinct. -/
theorem HasSymbolicLocalDimGt.measure_pi_not_injective_eq_zero [Finite ι] [MeasurableSpace ι]
    [DiscreteMeasurableSpace ι] {r : ι → ℝ} {K s' : ℝ} {μ : Measure (ℕ → ι)}
    (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1) (h : HasSymbolicLocalDimGt r K s' μ) (p : ℕ) :
    (Measure.pi fun _ : Fin p ↦ μ) {ω : Fin p → (ℕ → ι) | ¬ Function.Injective ω} = 0 := by
  cases nonempty_fintype ι
  classical
  have hfin : IsFiniteMeasure μ := h.isFiniteMeasure
  have hcov : {ω : Fin p → (ℕ → ι) | ¬ Function.Injective ω} ⊆
      ⋃ i : Fin p, ⋃ j : Fin p, ⋃ (_ : i ≠ j), {ω : Fin p → (ℕ → ι) | ω i = ω j} := by
    intro ω hω
    obtain ⟨i, j, heq, hne⟩ := Function.not_injective_iff.mp hω
    exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hne, heq⟩⟩⟩
  refine measure_mono_null hcov (measure_iUnion_null fun i ↦ measure_iUnion_null fun j ↦
    measure_iUnion_null fun hij ↦ ?_)
  set ρ : ℝ := ((Finset.univ.sup fun a : ι ↦ Real.toNNReal (r a) : ℝ≥0) : ℝ)
  have hρs_lt : ρ ^ s' < 1 :=
    Real.rpow_lt_one (NNReal.coe_nonneg _) (sup_toNNReal_lt_one hr1) (by linarith [h.one_lt])
  have hρs_nn : 0 ≤ ρ ^ s' := Real.rpow_nonneg (NNReal.coe_nonneg _) _
  let M : ℝ≥0∞ := ∏ _k ∈ (Finset.univ.erase i).erase j, μ Set.univ
  have hM_ne_top : μ Set.univ * M ≠ ⊤ :=
    ENNReal.mul_ne_top (measure_ne_top μ Set.univ)
      (ENNReal.prod_ne_top fun _ _ ↦ measure_ne_top μ Set.univ)
  have htend0 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (K * (ρ ^ s') ^ n)) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρs_nn hρs_lt).const_mul K)
  have htend : Tendsto (fun n : ℕ ↦ (μ Set.univ * M) * ENNReal.ofReal (K * (ρ ^ s') ^ n))
      atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul htend0 (Or.inr hM_ne_top)
  refine nonpos_iff_eq_zero.mp (le_of_tendsto_of_tendsto' tendsto_const_nhds htend fun n ↦ ?_)
  let box : Word ι → Set (Fin p → (ℕ → ι)) := fun w ↦
    Set.univ.pi fun k : Fin p ↦ if k = i ∨ k = j then PiNat.wordCylinder w else Set.univ
  have hsub_n : {ω : Fin p → (ℕ → ι) | ω i = ω j} ⊆
      ⋃ w ∈ wordsOfLengthFinset ι n, box w := by
    intro ω hω
    have heq : ω i = ω j := hω
    refine Set.mem_biUnion (mem_wordsOfLengthFinset_iff.mpr (length_seqRestrict (ω i) n)) ?_
    intro k _
    dsimp only [box]
    split_ifs with hk
    · rcases hk with rfl | rfl
      · exact mem_wordCylinder_seqRestrict (ω k) n
      · rw [← heq]; exact mem_wordCylinder_seqRestrict (ω i) n
    · trivial
  have hbox_meas (w : Word ι) : (Measure.pi fun _ : Fin p ↦ μ) (box w) =
      μ (PiNat.wordCylinder w) * (μ (PiNat.wordCylinder w) * M) := by
    dsimp only [box]
    rw [Measure.pi_pi]
    have hi_mem : i ∈ (Finset.univ : Finset (Fin p)) := Finset.mem_univ i
    have hj_mem : j ∈ (Finset.univ : Finset (Fin p)).erase i :=
      Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [← Finset.mul_prod_erase Finset.univ _ hi_mem,
      ← Finset.mul_prod_erase (Finset.univ.erase i) _ hj_mem]
    simp only [true_or, or_true, ↓reduceIte]
    congr 2
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
    have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    simp [hki, hkj]
  calc (Measure.pi fun _ : Fin p ↦ μ) {ω : Fin p → (ℕ → ι) | ω i = ω j}
      ≤ (Measure.pi fun _ : Fin p ↦ μ) (⋃ w ∈ wordsOfLengthFinset ι n, box w) :=
        measure_mono hsub_n
    _ ≤ ∑ w ∈ wordsOfLengthFinset ι n, (Measure.pi fun _ : Fin p ↦ μ) (box w) :=
        measure_biUnion_finset_le _ _
    _ = ∑ w ∈ wordsOfLengthFinset ι n,
          μ (PiNat.wordCylinder w) * (μ (PiNat.wordCylinder w) * M) := by
        simp_rw [hbox_meas]
    _ ≤ ∑ w ∈ wordsOfLengthFinset ι n,
          μ (PiNat.wordCylinder w) * (ENNReal.ofReal (K * (ρ ^ s') ^ n) * M) := by
        refine Finset.sum_le_sum fun w hw ↦ ?_
        have hle := measure_wordCylinder_le_geometric hr0 h (mem_wordsOfLengthFinset_iff.mp hw)
        gcongr
    _ = (μ Set.univ * M) * ENNReal.ofReal (K * (ρ ^ s') ^ n) := by
        rw [← Finset.sum_mul, sum_wordsOfLengthFinset_measure_wordCylinder]
        ac_rfl

/-- Any nonzero measure satisfying `Dynamics.HasSymbolicLocalDimGt` has exponent bounded above by
Moran's similarity dimension: $s' \le \mathrm{similarityDim}(r)$. -/
theorem HasSymbolicLocalDimGt.le_similarityDim [Fintype ι] [Nonempty ι] [MeasurableSpace ι]
    {r : ι → ℝ} {K s' : ℝ} {μ : Measure (ℕ → ι)} (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1)
    (hμ_ne : μ ≠ 0) (h : HasSymbolicLocalDimGt r K s' μ) :
    s' ≤ similarityDim r := by
  by_contra hlt
  push Not at hlt
  have hsum_lt : ∑ i : ι, (r i) ^ s' < 1 := by
    calc ∑ i : ι, (r i) ^ s'
        < ∑ i : ι, (r i) ^ similarityDim r :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦
            Real.rpow_lt_rpow_of_exponent_gt (hr0 i) (hr1 i) hlt
      _ = 1 := sum_rpow_similarityDim_eq_one hr0 hr1
  set q : ℝ := ∑ i : ι, (r i) ^ s'
  have hq0 : 0 ≤ q := Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (hr0 i).le _
  have htend : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (K * q ^ n)) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hsum_lt).const_mul K)
  have huniv_le : ∀ n : ℕ, μ Set.univ ≤ ENNReal.ofReal (K * q ^ n) := fun n ↦ by
    have hcov : (Set.univ : Set (ℕ → ι)) ⊆
        ⋃ w ∈ wordsOfLengthFinset ι n, PiNat.wordCylinder w := fun ω _ ↦
      Set.mem_biUnion (mem_wordsOfLengthFinset_iff.mpr (length_seqRestrict ω n))
        (mem_wordCylinder_seqRestrict ω n)
    calc μ Set.univ
        ≤ ∑ w ∈ wordsOfLengthFinset ι n, μ (PiNat.wordCylinder w) :=
          (measure_mono hcov).trans (measure_biUnion_finset_le _ _)
      _ ≤ ∑ w ∈ wordsOfLengthFinset ι n, ENNReal.ofReal (K * (wordProd r w) ^ s') :=
          Finset.sum_le_sum fun w _ ↦ h.measure_wordCylinder_le w
      _ = ENNReal.ofReal (∑ w ∈ wordsOfLengthFinset ι n, K * (wordProd r w) ^ s') := by
          rw [ENNReal.ofReal_sum_of_nonneg fun w _ ↦
            mul_nonneg h.const_pos.le (Real.rpow_nonneg (wordProd_pos hr0 w).le _)]
      _ = ENNReal.ofReal (K * q ^ n) := by
          simp_rw [wordProd_rpow_eq hr0 s', ← Finset.mul_sum, sum_wordsOfLengthFinset_wordProd]
          rfl
  have hzero : μ Set.univ = 0 :=
    nonpos_iff_eq_zero.mp (le_of_tendsto_of_tendsto' tendsto_const_nhds htend huniv_le)
  exact hμ_ne (Measure.measure_univ_eq_zero.mp hzero)

/-- Whenever a nonzero measure satisfies `Dynamics.HasSymbolicLocalDimGt`, the deterministic IFS
necessarily satisfies $1 < \mathrm{similarityDim}(r)$. -/
theorem HasSymbolicLocalDimGt.one_lt_similarityDim [Fintype ι] [Nonempty ι] [MeasurableSpace ι]
    {r : ι → ℝ} {K s' : ℝ} {μ : Measure (ℕ → ι)} (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1)
    (hμ_ne : μ ≠ 0) (h : HasSymbolicLocalDimGt r K s' μ) :
    1 < similarityDim r :=
  h.one_lt.trans_le (h.le_similarityDim hr0 hr1 hμ_ne)

/-- When $1 < \mathrm{similarityDim}(r)$, the natural Bernoulli measure with weights
$p_i = r_i^s$ ($s = \mathrm{similarityDim}(r)$) is a probability measure satisfying
`Dynamics.HasSymbolicLocalDimGt r 1 (similarityDim r)`. -/
theorem hasSymbolicLocalDimGt_bernoulliSymMeasure_similarityDim [Fintype ι] [MeasurableSpace ι]
    [DiscreteMeasurableSpace ι] {r : ι → ℝ} (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1)
    (hs : 1 < similarityDim r) :
    IsProbabilityMeasure (bernoulliSymMeasure (fun i ↦ (r i) ^ similarityDim r)) ∧
      HasSymbolicLocalDimGt r 1 (similarityDim r)
        (bernoulliSymMeasure (fun i ↦ (r i) ^ similarityDim r)) := by
  have hne : Nonempty ι := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    have hs0 : similarityDim r = 0 := by
      classical
      rw [similarityDim_def, dite_eq_right]
      rintro ⟨⟨i, -⟩, -⟩
      exact IsEmpty.false i
    linarith
  have hp0 : ∀ i : ι, 0 ≤ (r i) ^ similarityDim r := fun i ↦ Real.rpow_nonneg (hr0 i).le _
  have hp1 : ∑ i : ι, (r i) ^ similarityDim r = 1 := sum_rpow_similarityDim_eq_one hr0 hr1
  have hprob : IsProbabilityMeasure (bernoulliSymMeasure (fun i ↦ (r i) ^ similarityDim r)) :=
    ⟨by rw [← PiNat.wordCylinder_nil, bernoulliSymMeasure_wordCylinder hp0 hp1]; simp⟩
  refine ⟨hprob, zero_lt_one, hs, fun w ↦ ?_⟩
  rw [bernoulliSymMeasure_wordCylinder hp0 hp1 w, ← wordProd_rpow_eq hr0 (similarityDim r) w,
    one_mul]

/-- Negative witness: no Dirac point mass `Measure.dirac ω₀` satisfies
`Dynamics.HasSymbolicLocalDimGt` on a finite contracting IFS. -/
theorem not_hasSymbolicLocalDimGt_dirac [Finite ι] [MeasurableSpace ι] {r : ι → ℝ}
    (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1) (ω₀ : ℕ → ι) (K s' : ℝ) :
    ¬ HasSymbolicLocalDimGt r K s' (Measure.dirac ω₀) := by
  intro h
  have h0 := h.measure_singleton_eq_zero hr0 hr1 ω₀
  simp at h0

/-- Concrete non-vacuity witness on $\mathrm{Fin}\,3$: the homogeneous $3$-branch contraction
$r_i = 1 / 2$ has $s = \log 3 / \log 2 > 1$ and natural Bernoulli probability measure satisfying
`Dynamics.HasSymbolicLocalDimGt`. -/
theorem exists_hasSymbolicLocalDimGt :
    ∃ (r : Fin 3 → ℝ) (K s' : ℝ) (μ : Measure (ℕ → Fin 3)),
      (∀ i, 0 < r i) ∧ (∀ i, r i < 1) ∧ IsProbabilityMeasure μ ∧
        HasSymbolicLocalDimGt r K s' μ := by
  let r : Fin 3 → ℝ := fun _ ↦ 1 / 2
  have hr0 : ∀ i : Fin 3, 0 < r i := fun _ ↦ by norm_num [r]
  have hr1 : ∀ i : Fin 3, r i < 1 := fun _ ↦ by norm_num [r]
  have hs : 1 < similarityDim r := by
    rw [similarityDim_const (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)]
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog_inv : -Real.log (1 / 2 : ℝ) = Real.log 2 := by rw [one_div, Real.log_inv, neg_neg]
    rw [Fintype.card_fin, Nat.cast_ofNat, hlog_inv, one_lt_div hlog2]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  obtain ⟨hprob, hdim⟩ := hasSymbolicLocalDimGt_bernoulliSymMeasure_similarityDim hr0 hr1 hs
  exact ⟨r, 1, similarityDim r, bernoulliSymMeasure (fun i ↦ (r i) ^ similarityDim r),
    hr0, hr1, hprob, hdim⟩

/-- Concrete negative witness on $\mathrm{Fin}\,3$: a probability measure failing
`Dynamics.HasSymbolicLocalDimGt` for all $K, s'$. -/
theorem exists_not_hasSymbolicLocalDimGt :
    ∃ (r : Fin 3 → ℝ) (μ : Measure (ℕ → Fin 3)),
      (∀ i, 0 < r i) ∧ (∀ i, r i < 1) ∧ IsProbabilityMeasure μ ∧
        ∀ K s' : ℝ, ¬ HasSymbolicLocalDimGt r K s' μ :=
  ⟨fun _ ↦ 1 / 2, Measure.dirac (fun _ ↦ 0), fun _ ↦ by norm_num, fun _ ↦ by norm_num,
    inferInstance, not_hasSymbolicLocalDimGt_dirac (fun _ ↦ by norm_num) (fun _ ↦ by norm_num) _⟩

end SymbolicFrostman

section PerturbFourierDecay

/-- Compactly supported perturbation probability law on $\mathbb{R}$: `IsProbabilityMeasure θLaw`
together with a symmetric support bound $[-B, B]$ ($B \ge 0$). -/
def HasCompactSupportLaw (θLaw : Measure ℝ) : Prop :=
  IsProbabilityMeasure θLaw ∧ ∃ B : ℝ, 0 ≤ B ∧ θLaw (Set.Icc (-B) B)ᶜ = 0

lemma hasCompactSupportLaw_def (θLaw : Measure ℝ) :
    HasCompactSupportLaw θLaw =
      (IsProbabilityMeasure θLaw ∧ ∃ B : ℝ, 0 ≤ B ∧ θLaw (Set.Icc (-B) B)ᶜ = 0) := rfl

@[simp, grind =]
lemma hasCompactSupportLaw_iff {θLaw : Measure ℝ} :
    HasCompactSupportLaw θLaw ↔
      IsProbabilityMeasure θLaw ∧ ∃ B : ℝ, 0 ≤ B ∧ θLaw (Set.Icc (-B) B)ᶜ = 0 := Iff.rfl

lemma HasCompactSupportLaw.isProbabilityMeasure {θLaw : Measure ℝ}
    (h : HasCompactSupportLaw θLaw) : IsProbabilityMeasure θLaw := h.1

lemma HasCompactSupportLaw.exists_Icc_compl_eq_zero {θLaw : Measure ℝ}
    (h : HasCompactSupportLaw θLaw) : ∃ B : ℝ, 0 ≤ B ∧ θLaw (Set.Icc (-B) B)ᶜ = 0 := h.2

/-- Every Dirac point mass `Measure.dirac x` satisfies `Dynamics.HasCompactSupportLaw`. -/
theorem hasCompactSupportLaw_dirac (x : ℝ) : HasCompactSupportLaw (Measure.dirac x) := by
  refine ⟨inferInstance, |x|, abs_nonneg x, ?_⟩
  rw [Measure.dirac_apply' _ measurableSet_Icc.compl]
  have hx : x ∈ Set.Icc (-|x|) |x| := abs_le.mp le_rfl
  simp [hx]

/-- The zero measure fails `Dynamics.HasCompactSupportLaw`. -/
theorem not_hasCompactSupportLaw_zero : ¬ HasCompactSupportLaw (0 : Measure ℝ) := by
  rintro ⟨hprob, -⟩
  have h1 := hprob.measure_univ
  simp at h1

/-- Negative probability-measure witness: the standard Gaussian `gaussianReal 0 1` fails
`Dynamics.HasCompactSupportLaw` because its density is strictly positive on all of $\mathbb{R}$. -/
theorem not_hasCompactSupportLaw_gaussianReal_one :
    ¬ HasCompactSupportLaw (gaussianReal 0 1) := by
  rintro ⟨-, B, -, hsupp⟩
  have hvol : (volume : Measure ℝ) (Set.Icc (-B) B)ᶜ = 0 :=
    gaussianReal_absolutelyContinuous' 0 one_ne_zero hsupp
  have hsub : Set.Ioo B (B + 1) ⊆ (Set.Icc (-B) B)ᶜ := by
    intro x hx
    simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le]
    exact Or.inr hx.1
  have hIoo : (volume : Measure ℝ) (Set.Ioo B (B + 1)) = 0 := measure_mono_null hsub hvol
  rw [Real.volume_Ioo] at hIoo
  norm_num at hIoo

/-- Algebraic Fourier decay condition: $0 < C$, $0 < M$, and
$\|\widehat{\Theta}(\xi)\| \le C / (1 + |\xi|)^M$ for all $\xi \in \mathbb{R}$. -/
def HasFourierPowerDecay (C M : ℝ) (θLaw : Measure ℝ) : Prop :=
  0 < C ∧ 0 < M ∧ ∀ ξ : ℝ, ‖charFun θLaw ξ‖ ≤ C / (1 + |ξ|) ^ M

lemma hasFourierPowerDecay_def (C M : ℝ) (θLaw : Measure ℝ) :
    HasFourierPowerDecay C M θLaw =
      (0 < C ∧ 0 < M ∧ ∀ ξ : ℝ, ‖charFun θLaw ξ‖ ≤ C / (1 + |ξ|) ^ M) := rfl

@[simp, grind =]
lemma hasFourierPowerDecay_iff {C M : ℝ} {θLaw : Measure ℝ} :
    HasFourierPowerDecay C M θLaw ↔
      0 < C ∧ 0 < M ∧ ∀ ξ : ℝ, ‖charFun θLaw ξ‖ ≤ C / (1 + |ξ|) ^ M := Iff.rfl

lemma HasFourierPowerDecay.const_pos {C M : ℝ} {θLaw : Measure ℝ}
    (h : HasFourierPowerDecay C M θLaw) : 0 < C := h.1

lemma HasFourierPowerDecay.exponent_pos {C M : ℝ} {θLaw : Measure ℝ}
    (h : HasFourierPowerDecay C M θLaw) : 0 < M := h.2.1

lemma HasFourierPowerDecay.norm_charFun_le {C M : ℝ} {θLaw : Measure ℝ}
    (h : HasFourierPowerDecay C M θLaw) (ξ : ℝ) :
    ‖charFun θLaw ξ‖ ≤ C / (1 + |ξ|) ^ M := h.2.2 ξ

/-- Downward monotonicity of `Dynamics.HasFourierPowerDecay` in the decay exponent $M' \le M$. -/
theorem HasFourierPowerDecay.of_le {C M M' : ℝ} {θLaw : Measure ℝ}
    (h : HasFourierPowerDecay C M θLaw) (hM'0 : 0 < M') (hMM' : M' ≤ M) :
    HasFourierPowerDecay C M' θLaw := by
  refine ⟨h.const_pos, hM'0, fun ξ ↦ (h.norm_charFun_le ξ).trans ?_⟩
  have h1 : 1 ≤ 1 + |ξ| := le_add_of_nonneg_right (abs_nonneg ξ)
  exact div_le_div_of_nonneg_left h.const_pos.le
    (Real.rpow_pos_of_pos (by positivity) M')
    (Real.rpow_le_rpow_of_exponent_le h1 hMM')

/-- Upward monotonicity of `Dynamics.HasFourierPowerDecay` in the multiplicative constant
$C \le C'$. -/
theorem HasFourierPowerDecay.mono_const {C C' M : ℝ} {θLaw : Measure ℝ}
    (h : HasFourierPowerDecay C M θLaw) (hCC' : C ≤ C') :
    HasFourierPowerDecay C' M θLaw :=
  ⟨h.const_pos.trans_le hCC', h.exponent_pos, fun ξ ↦
    (h.norm_charFun_le ξ).trans
      (div_le_div_of_nonneg_right hCC' (Real.rpow_nonneg (by positivity) M))⟩

/-- When $M > 1 / 2$, any finite Borel measure satisfying `Dynamics.HasFourierPowerDecay C M` has
square-integrable characteristic function `MemLp (charFun θLaw) 2 volume`. -/
theorem HasFourierPowerDecay.memLp_charFun_two {C M : ℝ} {θLaw : Measure ℝ} [IsFiniteMeasure θLaw]
    (h : HasFourierPowerDecay C M θLaw) (hM : 1 / 2 < M) :
    MemLp (charFun θLaw) 2 (volume : Measure ℝ) :=
  memLp_charFun_two_of_norm_le_div_one_add_abs_rpow ⟨C, h.const_pos.le, M, hM, h.norm_charFun_le⟩

/-- When $M > 1 / 2$, any finite Borel measure satisfying `Dynamics.HasFourierPowerDecay C M` is
automatically absolutely continuous with respect to Lebesgue measure (`PlancherelDensity`). -/
theorem HasFourierPowerDecay.absolutelyContinuous {C M : ℝ} {θLaw : Measure ℝ}
    [IsFiniteMeasure θLaw] (h : HasFourierPowerDecay C M θLaw) (hM : 1 / 2 < M) :
    θLaw ≪ volume :=
  (absolutelyContinuous_and_memLp_rnDeriv_of_norm_le_div_one_add_abs_rpow
    ⟨C, h.const_pos.le, M, hM, h.norm_charFun_le⟩).1

/-- When $M > 1 / 2$, any finite Borel measure satisfying `Dynamics.HasFourierPowerDecay C M` has
square-integrable Radon–Nikodym density with respect to Lebesgue measure (`PlancherelDensity`). -/
theorem HasFourierPowerDecay.memLp_rnDeriv_two {C M : ℝ} {θLaw : Measure ℝ}
    [IsFiniteMeasure θLaw] (h : HasFourierPowerDecay C M θLaw) (hM : 1 / 2 < M) :
    MemLp (fun x : ℝ ↦ (θLaw.rnDeriv volume x).toReal) 2 volume :=
  (absolutelyContinuous_and_memLp_rnDeriv_of_norm_le_div_one_add_abs_rpow
    ⟨C, h.const_pos.le, M, hM, h.norm_charFun_le⟩).2

/-- Negative witness: `Measure.dirac 0` fails `Dynamics.HasFourierPowerDecay C M` for all
$C, M \in \mathbb{R}$. -/
theorem not_hasFourierPowerDecay_dirac_zero (C M : ℝ) :
    ¬ HasFourierPowerDecay C M (Measure.dirac (0 : ℝ)) := by
  rintro ⟨hC, hM, hbound⟩
  let ξ : ℝ := (C + 1) ^ M⁻¹
  have hξ_pos : 0 < ξ := Real.rpow_pos_of_pos (by linarith) M⁻¹
  have h1 : ‖charFun (Measure.dirac (0 : ℝ)) ξ‖ = 1 := by simp [charFun_dirac]
  have hlt : C + 1 < (1 + |ξ|) ^ M := by
    have hbase : ξ < 1 + |ξ| := by rw [abs_of_pos hξ_pos]; linarith
    calc C + 1
        = ξ ^ M := by
          dsimp only [ξ]
          rw [← Real.rpow_mul (by linarith), inv_mul_cancel₀ hM.ne', Real.rpow_one]
      _ < (1 + |ξ|) ^ M := Real.rpow_lt_rpow hξ_pos.le hbase hM
  have hle := hbound ξ
  rw [h1, le_div_iff₀ (Real.rpow_pos_of_pos (by positivity) M), one_mul] at hle
  linarith

/-! ### Cardinal B-Spline Witness (`uniformSumLaw`) -/

/-- Distribution of the $k$-fold sum $\sum_{j \in \mathrm{Fin}\,k} X_j$ of independent uniform
$[-1, 1]$ random variables (cardinal B-spline law supported on $[-k, k]$). -/
noncomputable def uniformSumLaw (k : ℕ) : Measure ℝ :=
  (Measure.pi fun _ : Fin k ↦
    (2 : ℝ≥0∞)⁻¹ • (volume : Measure ℝ).restrict (Set.Icc (-1 : ℝ) 1)).map
    (fun x : Fin k → ℝ ↦ ∑ j : Fin k, x j)

lemma uniformSumLaw_def (k : ℕ) :
    uniformSumLaw k =
      (Measure.pi fun _ : Fin k ↦
        (2 : ℝ≥0∞)⁻¹ • (volume : Measure ℝ).restrict (Set.Icc (-1 : ℝ) 1)).map
        (fun x : Fin k → ℝ ↦ ∑ j : Fin k, x j) := rfl

private lemma half_smul_restrict_Icc_eq_uniformMeasure :
    (2 : ℝ≥0∞)⁻¹ • (volume : Measure ℝ).restrict (Set.Icc (-1 : ℝ) 1) =
      TauCeti.Probability.uniformMeasure (-1) 1 := by
  rw [TauCeti.Probability.uniformMeasure_eq_smul, restrict_Ioc_eq_restrict_Icc]
  norm_num

private lemma norm_charFun_half_smul_restrict_Icc_le (ξ : ℝ) :
    ‖charFun ((2 : ℝ≥0∞)⁻¹ • (volume : Measure ℝ).restrict (Set.Icc (-1 : ℝ) 1)) ξ‖ ≤
      2 / (1 + |ξ|) := by
  let μ₀ : Measure ℝ := (2 : ℝ≥0∞)⁻¹ • (volume : Measure ℝ).restrict (Set.Icc (-1 : ℝ) 1)
  have hprob : IsProbabilityMeasure μ₀ := isProbabilityMeasure_half_smul_restrict_Icc
  by_cases hξ : |ξ| ≤ 1
  · calc ‖charFun μ₀ ξ‖
        ≤ 1 := norm_charFun_le_one ξ
      _ ≤ 2 / (1 + |ξ|) := by
        rw [le_div_iff₀ (by positivity)]
        linarith
  · push Not at hξ
    have hξ_ne : ξ ≠ 0 := fun h0 ↦ by norm_num [h0] at hξ
    change ‖charFun μ₀ ξ‖ ≤ 2 / (1 + |ξ|)
    rw [show μ₀ = TauCeti.Probability.uniformMeasure (-1) 1 from
      half_smul_restrict_Icc_eq_uniformMeasure,
      TauCeti.Probability.charFun_uniformMeasure (by norm_num : (-1 : ℝ) < 1) hξ_ne, norm_div]
    have hnum : ‖Complex.exp (Complex.I * ↑(1 : ℝ) * ↑ξ) -
        Complex.exp (Complex.I * ↑(-1 : ℝ) * ↑ξ)‖ ≤ 2 := by
      have he1 : Complex.exp (Complex.I * ↑(1 : ℝ) * ↑ξ) = Complex.exp (↑ξ * Complex.I) := by
        congr 1; simp [mul_comm]
      have he2 : Complex.exp (Complex.I * ↑(-1 : ℝ) * ↑ξ) = Complex.exp (↑(-ξ) * Complex.I) := by
        congr 1; simp [mul_comm]
      rw [he1, he2]
      calc ‖Complex.exp (↑ξ * Complex.I) - Complex.exp (↑(-ξ) * Complex.I)‖
          ≤ ‖Complex.exp (↑ξ * Complex.I)‖ + ‖Complex.exp (↑(-ξ) * Complex.I)‖ :=
            norm_sub_le _ _
        _ = 2 := by
            rw [Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I]
            norm_num
    have hden : ‖Complex.I * ↑((1 : ℝ) - -1) * (ξ : ℂ)‖ = 2 * |ξ| := by
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs]
      norm_num
    rw [hden]
    calc ‖Complex.exp (Complex.I * ↑(1 : ℝ) * ↑ξ) -
          Complex.exp (Complex.I * ↑(-1 : ℝ) * ↑ξ)‖ / (2 * |ξ|)
        ≤ 2 / (2 * |ξ|) := div_le_div_of_nonneg_right hnum (by positivity)
      _ ≤ 2 / (1 + |ξ|) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)

/-- `Dynamics.uniformSumLaw k` is a Borel probability measure on $\mathbb{R}$ for every
$k \in \mathbb{N}$. -/
instance isProbabilityMeasure_uniformSumLaw (k : ℕ) :
    IsProbabilityMeasure (uniformSumLaw k) := by
  have hprob : IsProbabilityMeasure
      ((2 : ℝ≥0∞)⁻¹ • (volume : Measure ℝ).restrict (Set.Icc (-1 : ℝ) 1)) :=
    isProbabilityMeasure_half_smul_restrict_Icc
  rw [uniformSumLaw_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (continuous_finsetSum _ fun j _ ↦ continuous_apply j).measurable.aemeasurable).mpr inferInstance

/-- `Dynamics.uniformSumLaw k` vanishes outside $[-k, k]$. -/
theorem uniformSumLaw_compl_Icc_eq_zero (k : ℕ) :
    uniformSumLaw k (Set.Icc (-(k : ℝ)) (k : ℝ))ᶜ = 0 := by
  let μ₀ : Measure ℝ := (2 : ℝ≥0∞)⁻¹ • (volume : Measure ℝ).restrict (Set.Icc (-1 : ℝ) 1)
  have hprob : IsProbabilityMeasure μ₀ := isProbabilityMeasure_half_smul_restrict_Icc
  have hμ₀_Icc : μ₀ (Set.Icc (-1 : ℝ) 1) = 1 := by
    rw [show μ₀ (Set.Icc (-1 : ℝ) 1) =
      (2 : ℝ≥0∞)⁻¹ * (volume : Measure ℝ).restrict (Set.Icc (-1 : ℝ) 1) (Set.Icc (-1 : ℝ) 1)
      from rfl, Measure.restrict_apply_self, Real.volume_Icc]
    norm_num
    exact ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top
  have hcube_compl :
      (Measure.pi fun _ : Fin k ↦ μ₀) (Set.univ.pi fun _ : Fin k ↦ Set.Icc (-1 : ℝ) 1)ᶜ = 0 := by
    rw [prob_compl_eq_zero_iff (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc),
      Measure.pi_pi]
    simp [hμ₀_Icc]
  have hmeas_sum : Measurable (fun x : Fin k → ℝ ↦ ∑ j : Fin k, x j) :=
    (continuous_finsetSum _ fun j _ ↦ continuous_apply j).measurable
  rw [uniformSumLaw_def, Measure.map_apply hmeas_sum measurableSet_Icc.compl]
  refine measure_mono_null (fun x hx ↦ ?_) hcube_compl
  intro hmem
  apply hx
  simp only [Set.mem_Icc]
  refine ⟨?_, ?_⟩
  · calc -(k : ℝ)
        = ∑ _j : Fin k, (-1 : ℝ) := by simp
      _ ≤ ∑ j : Fin k, x j := Finset.sum_le_sum fun j _ ↦ (hmem j trivial).1
  · calc ∑ j : Fin k, x j
        ≤ ∑ _j : Fin k, (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ (hmem j trivial).2
      _ = (k : ℝ) := by simp

/-- `Dynamics.uniformSumLaw k` satisfies `Dynamics.HasCompactSupportLaw` for every
$k \in \mathbb{N}$. -/
theorem hasCompactSupportLaw_uniformSumLaw (k : ℕ) :
    HasCompactSupportLaw (uniformSumLaw k) :=
  ⟨inferInstance, k, Nat.cast_nonneg k, uniformSumLaw_compl_Icc_eq_zero k⟩

/-- Characteristic function of `Dynamics.uniformSumLaw k`:
$\widehat{\nu_k}(\xi) = \widehat{\mu_0}(\xi)^k$. -/
theorem charFun_uniformSumLaw (k : ℕ) (ξ : ℝ) :
    charFun (uniformSumLaw k) ξ =
      (charFun ((2 : ℝ≥0∞)⁻¹ • (volume : Measure ℝ).restrict (Set.Icc (-1 : ℝ) 1)) ξ) ^ k := by
  have hprob : IsProbabilityMeasure
      ((2 : ℝ≥0∞)⁻¹ • (volume : Measure ℝ).restrict (Set.Icc (-1 : ℝ) 1)) :=
    isProbabilityMeasure_half_smul_restrict_Icc
  have hfn := congrFun (charFun_map_sum_pi_eq_prod
    (fun _ : Fin k ↦ (2 : ℝ≥0∞)⁻¹ • (volume : Measure ℝ).restrict (Set.Icc (-1 : ℝ) 1))) ξ
  simpa [uniformSumLaw_def] using hfn

/-- For every $k \ge 1$, `Dynamics.uniformSumLaw k` satisfies
`Dynamics.HasFourierPowerDecay (2 ^ k) k`. -/
theorem hasFourierPowerDecay_uniformSumLaw {k : ℕ} (hk : 1 ≤ k) :
    HasFourierPowerDecay ((2 : ℝ) ^ k) (k : ℝ) (uniformSumLaw k) := by
  refine ⟨by positivity, by exact_mod_cast hk, fun ξ ↦ ?_⟩
  rw [charFun_uniformSumLaw, norm_pow, Real.rpow_natCast, ← div_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_charFun_half_smul_restrict_Icc_le ξ) k

/-- For any prescribed decay exponent $M > 0$, there exists a Borel probability law `θLaw` on
$\mathbb{R}$ and constant $C > 0$ satisfying both `Dynamics.HasCompactSupportLaw θLaw` and
`Dynamics.HasFourierPowerDecay C M θLaw` (witnessed by `Dynamics.uniformSumLaw (⌈M⌉₊ + 1)`). -/
theorem exists_hasCompactSupportLaw_and_hasFourierPowerDecay {M : ℝ} (hM : 0 < M) :
    ∃ (θLaw : Measure ℝ) (C : ℝ), HasCompactSupportLaw θLaw ∧ HasFourierPowerDecay C M θLaw := by
  let k : ℕ := ⌈M⌉₊ + 1
  have hk1 : 1 ≤ k := Nat.le_add_left 1 ⌈M⌉₊
  have hMk : M ≤ (k : ℝ) := (Nat.le_ceil M).trans (by exact_mod_cast Nat.le_succ ⌈M⌉₊)
  exact ⟨uniformSumLaw k, (2 : ℝ) ^ k, hasCompactSupportLaw_uniformSumLaw k,
    (hasFourierPowerDecay_uniformSumLaw hk1).of_le hM hMk⟩

end PerturbFourierDecay

end Papers.arxiv_2412_06008
