module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jake A. Soloff, Rina Foygel Barber, Rebecca Willett, "Building a stable classifier with the
inflated argmax", arXiv:2405.14064 (v1), https://arxiv.org/abs/2405.14064. Original paper
copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Uniform
public import Papers.arxiv_2405_14064.BaggingStability
public import Papers.arxiv_2405_14064.CompatibilityAndOptimality
public import Papers.arxiv_2405_14064.StabilityFramework

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Probability.Distributions.Uniform.Finite
import TauCeti.Probability.Moments.Chebyshev
import TauCeti.Probability.Moments.SampleMean

/-!
# Finite-$B$ Monte Carlo Bagging and Non-Vacuity Witnesses (Appendix C)

Formalizes Appendix C of Soloff, Barber, and Willett (`arXiv:2405.14064v1`) together with
intended-domain joint satisfiability witnesses.

## Main declarations

- `finiteBootstrapBagging`, `finiteSubbagging`, `randFiniteBootstrapLearner`,
  `randFiniteSubbaggingLearner`: finite-$B$ Monte Carlo bootstrap bagging and without-replacement
  subbagging and their induced randomized learners.
- `uniformBootstrapBagsLaw`, `uniformSubbaggingBagsLaw`, `canonicalBootstrapBagFamily`,
  `canonicalSubbaggingBagFamily`: canonical product uniform $B$-bag laws and product-seed bag
  selectors on `Fin m → Fin k`.
- `hasRandTailStability_finiteBootstrapBagging`, `hasRandTailStability_finiteSubbagging`,
  `hasRandTailStability_uniform_finiteBootstrapBagging`,
  `hasRandTailStability_uniform_finiteSubbagging`: finite-$B$ randomized tail stability under
  general pairwise-independent uniform $B$-bag draws and under the canonical product laws.
- `hasRandSelectionStability_inflatedArgmax_finiteBootstrapBagging`,
  `hasRandSelectionStability_inflatedArgmax_finiteSubbagging`,
  `hasRandSelectionStability_uniform_inflatedArgmax_finiteBootstrapBagging`,
  `hasRandSelectionStability_uniform_inflatedArgmax_finiteSubbagging`: finite-$B$ randomized
  selection stability of $\argmax^\varepsilon \circ \widetilde{\mathcal{A}}_m$.
- `empiricalFreqLearner`, `featureAwareFreqLearner`, `featureAwareFreqLearner_nonconst_dataset`,
  `featureAwareFreqLearner_nonconst_feature`, `exists_joint_witness_main_bagging_theorems`:
  non-degenerate intended-domain joint satisfiability witnesses on `EuclideanSpace ℝ (Fin 2)`.

## Source correspondence

Source: `arXiv:2405.14064v1` (`src/appendix.tex`).

- Theorem 16 (`\label{thm:bagging-stability_finite-B}`, Appendix C `\label{sec:finite_B}`):
  `finiteBootstrapBagging`, `finiteSubbagging`, `randFiniteBootstrapLearner`,
  `randFiniteSubbaggingLearner`, `hasRandTailStability_finiteBootstrapBagging`,
  `hasRandTailStability_finiteSubbagging`, `hasRandTailStability_uniform_finiteBootstrapBagging`,
  `hasRandTailStability_uniform_finiteSubbagging`.
- Theorem 17 (`\label{thm:main_finite-B}`, Appendix C `\label{sec:finite_B}`, Eq. 8):
  `uniformBootstrapBagsLaw`, `uniformSubbaggingBagsLaw`, `canonicalBootstrapBagFamily`,
  `canonicalSubbaggingBagFamily`,
  `hasRandSelectionStability_inflatedArgmax_finiteBootstrapBagging`,
  `hasRandSelectionStability_inflatedArgmax_finiteSubbagging`,
  `hasRandSelectionStability_uniform_inflatedArgmax_finiteBootstrapBagging`,
  `hasRandSelectionStability_uniform_inflatedArgmax_finiteSubbagging`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2405_14064

private lemma measurable_finset_sum_euclid {Ω ι : Type*} [MeasurableSpace Ω] {L : ℕ}
    (s : Finset ι) (f : ι → Ω → EuclideanSpace ℝ (Fin L)) (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable fun ω ↦ ∑ i ∈ s, f i ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [measurable_const]
  | insert a s ha ih =>
    have h1 : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω :=
      funext fun ω ↦ Finset.sum_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma map_coe_uniformOn_emb {m k : ℕ} :
    let _ : MeasurableSpace (Fin m ↪ Fin k) := ⊤
    let _ : MeasurableSingletonClass (Fin m ↪ Fin k) := ⟨fun _ ↦ trivial⟩
    (uniformOn (Set.univ : Set (Fin m ↪ Fin k))).map (fun e : Fin m ↪ Fin k ↦ (e : Fin m → Fin k)) =
      uniformOn {r : Fin m → Fin k | Function.Injective r} := by
  let _ : MeasurableSpace (Fin m ↪ Fin k) := ⊤
  let _ : MeasurableSingletonClass (Fin m ↪ Fin k) := ⟨fun _ ↦ trivial⟩
  have hbij : Set.BijOn (fun e : Fin m ↪ Fin k ↦ (e : Fin m → Fin k)) Set.univ
      {r : Fin m → Fin k | Function.Injective r} :=
    ⟨fun e _ ↦ e.injective, fun _ _ _ _ h12 ↦ DFunLike.coe_injective h12,
      fun r hr ↦ ⟨⟨r, hr⟩, Set.mem_univ _, rfl⟩⟩
  exact hbij.map_uniformOn

private lemma isProbabilityMeasure_uniformOn_injective {m k : ℕ} (hmk : m ≤ k) :
    IsProbabilityMeasure (uniformOn {r : Fin m → Fin k | Function.Injective r}) := by
  let _ : MeasurableSpace (Fin m ↪ Fin k) := ⊤
  let _ : MeasurableSingletonClass (Fin m ↪ Fin k) := ⟨fun _ ↦ trivial⟩
  let _ : Nonempty (Fin m ↪ Fin k) := ⟨⟨Fin.castLE hmk, Fin.castLE_injective hmk⟩⟩
  rw [← map_coe_uniformOn_emb]
  exact (Measure.isProbabilityMeasure_map_iff (measurable_of_finite _).aemeasurable).mpr
    inferInstance

private lemma integral_uniformOn_injective {m k : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] (φ : (Fin m → Fin k) → E) :
    ∫ r, φ r ∂(uniformOn {r : Fin m → Fin k | Function.Injective r}) =
      ((Fintype.card (Fin m ↪ Fin k) : ℝ))⁻¹ • ∑ e : Fin m ↪ Fin k, φ e := by
  let _ : MeasurableSpace (Fin m ↪ Fin k) := ⊤
  let _ : MeasurableSingletonClass (Fin m ↪ Fin k) := ⟨fun _ ↦ trivial⟩
  rw [← map_coe_uniformOn_emb, integral_map (measurable_of_finite _).aemeasurable
    (measurable_of_finite φ).aestronglyMeasurable, TauCeti.Probability.integral_uniformOn_univ]

/-! ### Finite-$B$ Monte Carlo bagging (Appendix C, `sec:finite_B`, Theorems 16 and 17) -/

section FiniteBBagging

/-- Finite-$B$ Monte Carlo bootstrap-bagged learning algorithm
$\widetilde{\mathcal{A}}_m(\mathcal{D}; (r_1, \dots, r_B))(x) =
\frac{1}{B} \sum_{b=1}^B \mathcal{A}(\mathcal{D}^{r_b})(x)$. -/
noncomputable def finiteBootstrapBagging {𝒳 : Type*} {L : ℕ}
    (A : ∀ m : ℕ, (Fin m → 𝒳 × Fin L) → 𝒳 → Convexity.StdSimplex ℝ (Fin L))
    (m B n : ℕ) (D : Fin n → 𝒳 × Fin L) (x : 𝒳)
    (bags : Fin B → (Fin m → Fin n)) : Convexity.StdSimplex ℝ (Fin L) :=
  if h : 0 < n ∧ 0 < B then
    let _ : Nonempty (Fin B) := ⟨⟨0, h.2⟩⟩
    simplexAverage fun b : Fin B ↦ A m (bagDataset D (bags b)) x
  else
    A n D x

/-- Unfolding formula for `finiteBootstrapBagging` when `0 < n` and `0 < B`. -/
theorem finiteBootstrapBagging_of_pos {𝒳 : Type*} {L : ℕ}
    (A : ∀ m : ℕ, (Fin m → 𝒳 × Fin L) → 𝒳 → Convexity.StdSimplex ℝ (Fin L))
    (m : ℕ) {n B : ℕ} (hn : 0 < n) (hB : 0 < B) (D : Fin n → 𝒳 × Fin L) (x : 𝒳)
    (bags : Fin B → (Fin m → Fin n)) :
    let _ : Nonempty (Fin B) := ⟨⟨0, hB⟩⟩
    finiteBootstrapBagging A m B n D x bags =
      simplexAverage fun b : Fin B ↦ A m (bagDataset D (bags b)) x := by
  simp [finiteBootstrapBagging, hn, hB]

/-- Finite-$B$ Monte Carlo subbagged learning algorithm
$\widetilde{\mathcal{A}}_m(\mathcal{D}; (r_1, \dots, r_B))(x) =
\frac{1}{B} \sum_{b=1}^B \mathcal{A}(\mathcal{D}^{r_b})(x)$ over $m$-element bags
$(r_1, \dots, r_B)$ drawn without replacement. -/
noncomputable def finiteSubbagging {𝒳 : Type*} {L : ℕ}
    (A : ∀ m : ℕ, (Fin m → 𝒳 × Fin L) → 𝒳 → Convexity.StdSimplex ℝ (Fin L))
    (m B n : ℕ) (D : Fin n → 𝒳 × Fin L) (x : 𝒳)
    (bags : Fin B → (Fin m → Fin n)) : Convexity.StdSimplex ℝ (Fin L) :=
  if h : m ≤ n ∧ 0 < B then
    let _ : Nonempty (Fin B) := ⟨⟨0, h.2⟩⟩
    simplexAverage fun b : Fin B ↦ A m (bagDataset D (bags b)) x
  else
    A n D x

/-- Unfolding formula for `finiteSubbagging` when `m ≤ n` and `0 < B`. -/
theorem finiteSubbagging_of_le {𝒳 : Type*} {L : ℕ}
    (A : ∀ m : ℕ, (Fin m → 𝒳 × Fin L) → 𝒳 → Convexity.StdSimplex ℝ (Fin L))
    {m n B : ℕ} (hmn : m ≤ n) (hB : 0 < B) (D : Fin n → 𝒳 × Fin L) (x : 𝒳)
    (bags : Fin B → (Fin m → Fin n)) :
    let _ : Nonempty (Fin B) := ⟨⟨0, hB⟩⟩
    finiteSubbagging A m B n D x bags =
      simplexAverage fun b : Fin B ↦ A m (bagDataset D (bags b)) x := by
  simp [finiteSubbagging, hmn, hB]

/-- Randomized learner induced by finite-$B$ bootstrap bagging over a family of $B$-bag draws
`bags k hk` for sample sizes `0 < k`. -/
noncomputable def randFiniteBootstrapLearner {𝒳 Ω : Type*} {L : ℕ}
    (A : ∀ m : ℕ, (Fin m → 𝒳 × Fin L) → 𝒳 → Convexity.StdSimplex ℝ (Fin L))
    (m B : ℕ) (bags : ∀ k : ℕ, 0 < k → Ω → Fin B → (Fin m → Fin k))
    (k : ℕ) (D : Fin k → 𝒳 × Fin L) (x : 𝒳) (ω : Ω) : Convexity.StdSimplex ℝ (Fin L) :=
  if hk : 0 < k then
    finiteBootstrapBagging A m B k D x (bags k hk ω)
  else
    A k D x

/-- Randomized learner induced by finite-$B$ subbagging over a family of $B$-bag draws
`bags k hk` for sample sizes `m ≤ k`. -/
noncomputable def randFiniteSubbaggingLearner {𝒳 Ω : Type*} {L : ℕ}
    (A : ∀ m : ℕ, (Fin m → 𝒳 × Fin L) → 𝒳 → Convexity.StdSimplex ℝ (Fin L))
    (m B : ℕ) (bags : ∀ k : ℕ, m ≤ k → Ω → Fin B → (Fin m → Fin k))
    (k : ℕ) (D : Fin k → 𝒳 × Fin L) (x : 𝒳) (ω : Ω) : Convexity.StdSimplex ℝ (Fin L) :=
  if hk : m ≤ k then
    finiteSubbagging A m B k D x (bags k hk ω)
  else
    A k D x

/-- Canonical product uniform probability law on $B$ bootstrap bags
$(r_1, \dots, r_B) \in ([n]^m)^B$. -/
noncomputable def uniformBootstrapBagsLaw (B m n : ℕ) :
    Measure (Fin B → (Fin m → Fin n)) :=
  Measure.pi fun _ : Fin B ↦ uniformOn (Set.univ : Set (Fin m → Fin n))

/-- Canonical product uniform probability law on $B$ without-replacement subbagging bags
$(r_1, \dots, r_B) \in ([n]^m)^B$, where each bag is drawn uniformly from
`{r : Fin m → Fin n | Function.Injective r}`. -/
noncomputable def uniformSubbaggingBagsLaw (B m n : ℕ) :
    Measure (Fin B → (Fin m → Fin n)) :=
  Measure.pi fun _ : Fin B ↦ uniformOn {r : Fin m → Fin n | Function.Injective r}

/-- For $n \ge 1$, `uniformBootstrapBagsLaw B m n` is a probability measure. -/
theorem isProbabilityMeasure_uniformBootstrapBagsLaw (B m : ℕ) {n : ℕ} (hn : 0 < n) :
    IsProbabilityMeasure (uniformBootstrapBagsLaw B m n) := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  unfold uniformBootstrapBagsLaw
  infer_instance

/-- For $m \le n$, `uniformSubbaggingBagsLaw B m n` is a probability measure. -/
theorem isProbabilityMeasure_uniformSubbaggingBagsLaw (B : ℕ) {m n : ℕ} (hmn : m ≤ n) :
    IsProbabilityMeasure (uniformSubbaggingBagsLaw B m n) := by
  have : IsProbabilityMeasure (uniformOn {r : Fin m → Fin n | Function.Injective r}) :=
    isProbabilityMeasure_uniformOn_injective hmn
  unfold uniformSubbaggingBagsLaw
  infer_instance

private lemma integral_add_const_left_norm_sq {Ω E : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (c : E) {Y : Ω → E} (hY : MemLp Y 2 P) (hmean : ∫ ω, Y ω ∂P = 0) :
    ∫ ω, ‖c + Y ω‖ ^ 2 ∂P = ‖c‖ ^ 2 + ∫ ω, ‖Y ω‖ ^ 2 ∂P := by
  have hint_inner : Integrable (fun ω ↦ 2 * ⟪c, Y ω⟫) P :=
    ((hY.integrable one_le_two).const_inner c).const_mul (2 : ℝ)
  have hint_sq : Integrable (fun ω ↦ ‖Y ω‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm hY.aestronglyMeasurable).mp hY
  have h1 : (fun ω ↦ ‖c + Y ω‖ ^ 2) =
      fun ω ↦ (‖c‖ ^ 2 + 2 * ⟪c, Y ω⟫) + ‖Y ω‖ ^ 2 := by
    ext ω
    rw [norm_add_sq_real c (Y ω)]
  rw [h1]
  have hfirst : ∫ ω, (‖c‖ ^ 2 + 2 * ⟪c, Y ω⟫) ∂P = ‖c‖ ^ 2 :=
    (integral_add (integrable_const (‖c‖ ^ 2)) hint_inner).trans (by
      rw [integral_const, probReal_univ, one_smul, integral_const_mul,
        integral_inner (hY.integrable one_le_two), hmean, inner_zero_right, mul_zero, add_zero])
  exact (integral_add ((integrable_const (‖c‖ ^ 2)).add hint_inner) hint_sq).trans
    (congrArg (· + ∫ ω, ‖Y ω‖ ^ 2 ∂P) hfirst)

private lemma norm_sub_sq_le_two_mul_add {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (u v : E) :
    ‖u - v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  have hpar := parallelogram_law_with_norm ℝ u v
  have hnonneg : 0 ≤ ‖u + v‖ ^ 2 := sq_nonneg _
  linarith

private lemma four_le_sixteen_mul_exp_two : (4 : ℝ) ≤ 16 * Real.exp 2 := by
  have hexp : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
  linarith

private lemma finiteMean_simplex_mse_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {L B : ℕ} [NeZero L] (hB : 0 < B)
    {R : Type*} [Fintype R] [Nonempty R] [MeasurableSpace R] [MeasurableSingletonClass R]
    (g : R → Convexity.StdSimplex ℝ (Fin L))
    (draw : Fin B → Ω → R)
    (hdraw_meas : ∀ b : Fin B, Measurable (draw b))
    (hindep : Pairwise fun b₁ b₂ : Fin B ↦ (draw b₁) ⟂ᵢ[P] (draw b₂))
    (hlaw : ∀ b : Fin B, P.map (draw b) = uniformOn (Set.univ : Set R)) :
    let _ : Nonempty (Fin B) := ⟨⟨0, hB⟩⟩
    let μ : EuclideanSpace ℝ (Fin L) :=
      ((Fintype.card R : ℝ))⁻¹ • ∑ r : R, simplexToEuclidean (g r)
    ∫ ω, ‖((B : ℝ)⁻¹ • ∑ b : Fin B, simplexToEuclidean (g (draw b ω))) - μ‖ ^ 2 ∂P ≤
      (1 - (1 : ℝ) / (L : ℝ)) / (B : ℝ) := by
  intro _ μ
  let φ : R → EuclideanSpace ℝ (Fin L) := fun r ↦ simplexToEuclidean (g r)
  let X : Fin B → Ω → EuclideanSpace ℝ (Fin L) := fun b ω ↦ φ (draw b ω)
  have hφ_meas : Measurable φ := measurable_of_finite φ
  have hX_meas : ∀ b : Fin B, Measurable (X b) := fun b ↦ hφ_meas.comp (hdraw_meas b)
  have hX_memLp : ∀ b : Fin B, MemLp (X b) 2 P := by
    intro b
    refine MemLp.of_bound (hX_meas b).aestronglyMeasurable 1 ?_
    refine Filter.Eventually.of_forall fun ω ↦ ?_
    have h1 := norm_sq_simplexToEuclidean_le (g (draw b ω))
    nlinarith [norm_nonneg (X b ω)]
  have hX_mean : ∀ b : Fin B, ∫ ω, X b ω ∂P = μ := by
    intro b
    dsimp [X, μ]
    rw [← integral_map (hdraw_meas b).aemeasurable hφ_meas.aestronglyMeasurable, hlaw b,
      TauCeti.Probability.integral_uniformOn_univ]
  have hX_indep : Pairwise fun b₁ b₂ : Fin B ↦ (X b₁) ⟂ᵢ[P] (X b₂) :=
    fun _ _ hne ↦ (hindep hne).comp hφ_meas hφ_meas
  have hX_var : ∀ b : Fin B, ∫ ω, ‖X b ω - μ‖ ^ 2 ∂P ≤ 1 - (1 : ℝ) / (L : ℝ) := by
    intro b
    have heq_int : ∫ ω, ‖X b ω - μ‖ ^ 2 ∂P = ∫ r : R, ‖φ r - μ‖ ^ 2 ∂(P.map (draw b)) :=
      (integral_map (hdraw_meas b).aemeasurable
        ((continuous_norm.pow 2).measurable.comp
          (hφ_meas.sub measurable_const)).aestronglyMeasurable).symm
    rw [heq_int, hlaw b, TauCeti.Probability.integral_uniformOn_univ]
    have hμ_eq : μ = simplexToEuclidean (simplexAverage g) :=
      (simplexToEuclidean_simplexAverage g).symm
    rw [hμ_eq]
    simpa only [φ, simplexToEuclidean_simplexAverage, smul_eq_mul] using
      average_norm_sub_sq_simplex_le g
  have hmse := TauCeti.integral_norm_finiteMean_sub_sq_le_of_forall_le
    (μ := P) (X := X) (m := μ) hX_memLp hX_mean hX_indep hX_var
  have h_eq : (fun ω ↦ ‖((B : ℝ)⁻¹ • ∑ b : Fin B, simplexToEuclidean (g (draw b ω))) - μ‖ ^ 2) =
      fun ω ↦ ‖(TauCeti.finiteMean ℝ fun x ↦ X x ω) - μ‖ ^ 2 := by
    ext ω
    simp [TauCeti.finiteMean_eq_inv_smul_sum, X, φ]
  rw [h_eq]
  calc
    ∫ ω, ‖(TauCeti.finiteMean ℝ fun x ↦ X x ω) - μ‖ ^ 2 ∂P
      ≤ (1 - (1 : ℝ) / (L : ℝ)) / (Fintype.card (Fin B) : ℝ) := hmse
    _ = (1 - (1 : ℝ) / (L : ℝ)) / (B : ℝ) := by rw [Fintype.card_fin]

/-- For $n \ge 2$, $L \ge 1$, $B \ge 1$, $\varepsilon > 0$, any base learner $\mathcal{A}$, and
any pairwise-independent uniform $B$-bag draws at sample sizes $n$ and $n - 1$, the finite-$B$
bootstrap-bagged learner satisfies randomized tail stability $(\varepsilon, \delta)$ with
$$\delta = \varepsilon^{-2} \cdot (1 - 1/L)
\left(\frac{1}{n - 1} \cdot \frac{p_{n,m}^{\mathrm{boot}}}{1 - p_{n,m}^{\mathrm{boot}}} +
\frac{16 e^2}{B}\right).$$ -/
theorem hasRandTailStability_finiteBootstrapBagging {𝒳 Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {L m B n : ℕ} [NeZero L]
    (hn : 2 ≤ n) (hB : 0 < B)
    (A : ∀ k : ℕ, (Fin k → 𝒳 × Fin L) → 𝒳 → Convexity.StdSimplex ℝ (Fin L))
    (bags : ∀ k : ℕ, 0 < k → Ω → Fin B → (Fin m → Fin k))
    (hbags_meas : ∀ (k : ℕ) (hk : 0 < k), k = n ∨ k = n - 1 → ∀ b : Fin B,
      Measurable fun ω ↦ bags k hk ω b)
    (hbags_indep : ∀ (k : ℕ) (hk : 0 < k), k = n ∨ k = n - 1 → Pairwise fun b₁ b₂ : Fin B ↦
      (fun ω ↦ bags k hk ω b₁) ⟂ᵢ[P] (fun ω ↦ bags k hk ω b₂))
    (hbags_law : ∀ (k : ℕ) (hk : 0 < k), k = n ∨ k = n - 1 → ∀ b : Fin B,
      P.map (fun ω ↦ bags k hk ω b) = uniformOn (Set.univ : Set (Fin m → Fin k)))
    {ε : ℝ} (hε : 0 < ε) :
    HasRandTailStability P (randFiniteBootstrapLearner A m B bags) n ε
      ((ε ^ 2)⁻¹ * (1 - (1 : ℝ) / (L : ℝ)) *
        (((n : ℝ) - 1)⁻¹ *
            (bootstrapInclusionProb n m / (1 - bootstrapInclusionProb n m)) +
          16 * Real.exp 2 / (B : ℝ))) := by
  rw [hasRandTailStability_def]
  intro D x
  have hn_pos : 0 < n := lt_of_lt_of_le (by norm_num) hn
  have hn1_pos : 0 < n - 1 := by omega
  have hn_cast : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  let _ : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
  let _ : Nonempty (Fin (n - 1)) := ⟨⟨0, hn1_pos⟩⟩
  let _ : Nonempty (Fin B) := ⟨⟨0, hB⟩⟩
  let pbar : EuclideanSpace ℝ (Fin L) := simplexToEuclidean (bootstrapBagging A m n D x)
  let pbarLoo : Fin n → EuclideanSpace ℝ (Fin L) := fun i ↦
    simplexToEuclidean (bootstrapBagging A m (n - 1) (dropIth D i) x)
  let pB : Ω → EuclideanSpace ℝ (Fin L) := fun ω ↦
    simplexToEuclidean (randFiniteBootstrapLearner A m B bags n D x ω)
  let pBLoo : Fin n → Ω → EuclideanSpace ℝ (Fin L) := fun i ω ↦
    simplexToEuclidean (randFiniteBootstrapLearner A m B bags (n - 1) (dropIth D i) x ω)
  have hpB_eq : ∀ ω : Ω, pB ω =
      (B : ℝ)⁻¹ • ∑ b : Fin B, simplexToEuclidean (A m (bagDataset D (bags n hn_pos ω b)) x) := by
    intro ω
    simp only [pB, randFiniteBootstrapLearner]
    split_ifs
    rw [finiteBootstrapBagging_of_pos A m hn_pos hB D x (bags n hn_pos ω),
      simplexToEuclidean_simplexAverage, Fintype.card_fin]
  have hpBLoo_eq : ∀ (i : Fin n) (ω : Ω), pBLoo i ω =
      (B : ℝ)⁻¹ • ∑ b : Fin B,
        simplexToEuclidean (A m (bagDataset (dropIth D i) (bags (n - 1) hn1_pos ω b)) x) := by
    intro i ω
    simp only [pBLoo, randFiniteBootstrapLearner]
    split_ifs
    rw [finiteBootstrapBagging_of_pos A m hn1_pos hB (dropIth D i) x (bags (n - 1) hn1_pos ω),
      simplexToEuclidean_simplexAverage, Fintype.card_fin]
  have hpB_meas : Measurable pB := by
    let φ : (Fin m → Fin n) → EuclideanSpace ℝ (Fin L) := fun r ↦
      simplexToEuclidean (A m (bagDataset D r) x)
    have heq : pB = fun ω ↦ (B : ℝ)⁻¹ • ∑ b : Fin B, φ (bags n hn_pos ω b) := funext hpB_eq
    rw [heq]
    exact (measurable_finset_sum_euclid Finset.univ (fun b ω ↦ φ (bags n hn_pos ω b)) fun b _ ↦
      (measurable_of_finite φ).comp (hbags_meas n hn_pos (Or.inl rfl) b)).const_smul ((B : ℝ)⁻¹)
  have hpBLoo_meas : ∀ i : Fin n, Measurable (pBLoo i) := by
    intro i
    let φ : (Fin m → Fin (n - 1)) → EuclideanSpace ℝ (Fin L) := fun r ↦
      simplexToEuclidean (A m (bagDataset (dropIth D i) r) x)
    have heq : pBLoo i = fun ω ↦ (B : ℝ)⁻¹ • ∑ b : Fin B, φ (bags (n - 1) hn1_pos ω b) :=
      funext (hpBLoo_eq i)
    rw [heq]
    exact (measurable_finset_sum_euclid Finset.univ (fun b ω ↦ φ (bags (n - 1) hn1_pos ω b))
      fun b _ ↦ (measurable_of_finite φ).comp
        (hbags_meas (n - 1) hn1_pos (Or.inr rfl) b)).const_smul ((B : ℝ)⁻¹)
  have hpB_memLp : MemLp pB 2 P := by
    refine MemLp.of_bound hpB_meas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω ↦ ?_)
    have h1 := norm_sq_simplexToEuclidean_le (randFiniteBootstrapLearner A m B bags n D x ω)
    nlinarith [norm_nonneg (pB ω)]
  have hpBLoo_memLp : ∀ i : Fin n, MemLp (pBLoo i) 2 P := by
    intro i
    refine MemLp.of_bound (hpBLoo_meas i).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    have h1 := norm_sq_simplexToEuclidean_le
      (randFiniteBootstrapLearner A m B bags (n - 1) (dropIth D i) x ω)
    nlinarith [norm_nonneg (pBLoo i ω)]
  have hpB_mean : ∫ ω, pB ω ∂P = pbar := by
    let φ : (Fin m → Fin n) → EuclideanSpace ℝ (Fin L) := fun r ↦
      simplexToEuclidean (A m (bagDataset D r) x)
    have hint_b : ∀ b ∈ (Finset.univ : Finset (Fin B)),
        Integrable (fun ω ↦ φ (bags n hn_pos ω b)) P := fun b _ ↦
      Integrable.of_bound
        ((measurable_of_finite φ).comp (hbags_meas n hn_pos (Or.inl rfl) b)).aestronglyMeasurable
        1 (Filter.Eventually.of_forall fun ω ↦ by
          dsimp only [Function.comp_apply, φ]
          have h1 := norm_sq_simplexToEuclidean_le (A m (bagDataset D (bags n hn_pos ω b)) x)
          nlinarith [norm_nonneg (simplexToEuclidean (A m (bagDataset D (bags n hn_pos ω b)) x))])
    simp_rw [hpB_eq]
    rw [integral_smul, integral_finsetSum Finset.univ hint_b]
    have hb_int : ∀ b : Fin B, ∫ ω, φ (bags n hn_pos ω b) ∂P = pbar := by
      intro b
      rw [← integral_map (hbags_meas n hn_pos (Or.inl rfl) b).aemeasurable
        (measurable_of_finite φ).aestronglyMeasurable,
        hbags_law n hn_pos (Or.inl rfl) b, TauCeti.Probability.integral_uniformOn_univ]
      simp only [pbar, φ]
      rw [bootstrapBagging_of_pos A m hn_pos D x, simplexToEuclidean_simplexAverage]
    simp_rw [hb_int, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      inv_mul_cancel₀ ((Nat.cast_ne_zero (R := ℝ)).mpr hB.ne'), one_smul]
  have hpBLoo_mean : ∀ i : Fin n, ∫ ω, pBLoo i ω ∂P = pbarLoo i := by
    intro i
    let φ : (Fin m → Fin (n - 1)) → EuclideanSpace ℝ (Fin L) := fun r ↦
      simplexToEuclidean (A m (bagDataset (dropIth D i) r) x)
    have hint_b : ∀ b ∈ (Finset.univ : Finset (Fin B)),
        Integrable (fun ω ↦ φ (bags (n - 1) hn1_pos ω b)) P := fun b _ ↦
      Integrable.of_bound
        ((measurable_of_finite φ).comp
          (hbags_meas (n - 1) hn1_pos (Or.inr rfl) b)).aestronglyMeasurable
        1 (Filter.Eventually.of_forall fun ω ↦ by
          dsimp only [Function.comp_apply, φ]
          have h1 := norm_sq_simplexToEuclidean_le
            (A m (bagDataset (dropIth D i) (bags (n - 1) hn1_pos ω b)) x)
          nlinarith [norm_nonneg
            (simplexToEuclidean (A m (bagDataset (dropIth D i) (bags (n - 1) hn1_pos ω b)) x))])
    simp_rw [hpBLoo_eq i]
    rw [integral_smul, integral_finsetSum Finset.univ hint_b]
    have hb_int : ∀ b : Fin B, ∫ ω, φ (bags (n - 1) hn1_pos ω b) ∂P = pbarLoo i := by
      intro b
      rw [← integral_map (hbags_meas (n - 1) hn1_pos (Or.inr rfl) b).aemeasurable
        (measurable_of_finite φ).aestronglyMeasurable,
        hbags_law (n - 1) hn1_pos (Or.inr rfl) b, TauCeti.Probability.integral_uniformOn_univ]
      simp only [pbarLoo, φ]
      rw [bootstrapBagging_of_pos A m hn1_pos (dropIth D i) x, simplexToEuclidean_simplexAverage]
    simp_rw [hb_int, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      inv_mul_cancel₀ ((Nat.cast_ne_zero (R := ℝ)).mpr hB.ne'), one_smul]
  have hpB_mse : ∫ ω, ‖pB ω - pbar‖ ^ 2 ∂P ≤ (1 - (1 : ℝ) / (L : ℝ)) / (B : ℝ) := by
    have hpbar_eq : pbar =
        ((Fintype.card (Fin m → Fin n) : ℝ))⁻¹ •
          ∑ r : Fin m → Fin n, simplexToEuclidean (A m (bagDataset D r) x) := by
      simp only [pbar]
      rw [bootstrapBagging_of_pos A m hn_pos D x, simplexToEuclidean_simplexAverage]
    simp_rw [hpB_eq, hpbar_eq]
    exact finiteMean_simplex_mse_le P hB (fun r ↦ A m (bagDataset D r) x)
      (fun b ω ↦ bags n hn_pos ω b) (hbags_meas n hn_pos (Or.inl rfl))
      (hbags_indep n hn_pos (Or.inl rfl)) (hbags_law n hn_pos (Or.inl rfl))
  have hpBLoo_mse : ∀ i : Fin n,
      ∫ ω, ‖pBLoo i ω - pbarLoo i‖ ^ 2 ∂P ≤ (1 - (1 : ℝ) / (L : ℝ)) / (B : ℝ) := by
    intro i
    have hpbar_eq : pbarLoo i =
        ((Fintype.card (Fin m → Fin (n - 1)) : ℝ))⁻¹ •
          ∑ r : Fin m → Fin (n - 1), simplexToEuclidean (A m (bagDataset (dropIth D i) r) x) := by
      simp only [pbarLoo]
      rw [bootstrapBagging_of_pos A m hn1_pos (dropIth D i) x, simplexToEuclidean_simplexAverage]
    simp_rw [hpBLoo_eq i, hpbar_eq]
    exact finiteMean_simplex_mse_le P hB (fun r ↦ A m (bagDataset (dropIth D i) r) x)
      (fun b ω ↦ bags (n - 1) hn1_pos ω b) (hbags_meas (n - 1) hn1_pos (Or.inr rfl))
      (hbags_indep (n - 1) hn1_pos (Or.inr rfl)) (hbags_law (n - 1) hn1_pos (Or.inr rfl))
  have hmse_i : ∀ i : Fin n,
      ∫ ω, ‖pB ω - pBLoo i ω‖ ^ 2 ∂P ≤
        ‖pbar - pbarLoo i‖ ^ 2 + 4 * ((1 - (1 : ℝ) / (L : ℝ)) / (B : ℝ)) := by
    intro i
    let Y : Ω → EuclideanSpace ℝ (Fin L) := fun ω ↦ (pB ω - pbar) - (pBLoo i ω - pbarLoo i)
    have hY_memLp : MemLp Y 2 P :=
      (hpB_memLp.sub (memLp_const pbar)).sub ((hpBLoo_memLp i).sub (memLp_const (pbarLoo i)))
    have hY_mean : ∫ ω, Y ω ∂P = 0 := by
      have h1 : ∫ ω, (pB ω - pbar) ∂P = 0 := by
        rw [integral_sub (hpB_memLp.integrable one_le_two) (integrable_const pbar),
          integral_const, probReal_univ, one_smul, hpB_mean, sub_self]
      have h2 : ∫ ω, (pBLoo i ω - pbarLoo i) ∂P = 0 := by
        rw [integral_sub ((hpBLoo_memLp i).integrable one_le_two) (integrable_const (pbarLoo i)),
          integral_const, probReal_univ, one_smul, hpBLoo_mean i, sub_self]
      exact (integral_sub ((hpB_memLp.sub (memLp_const pbar)).integrable one_le_two)
        (((hpBLoo_memLp i).sub (memLp_const (pbarLoo i))).integrable one_le_two)).trans
        (sub_eq_zero.mpr (h1.trans h2.symm))
    have hdecomp : ∀ ω, pB ω - pBLoo i ω = (pbar - pbarLoo i) + Y ω := fun ω ↦ by
      dsimp [Y]; abel
    simp_rw [hdecomp]
    rw [integral_add_const_left_norm_sq P (pbar - pbarLoo i) hY_memLp hY_mean]
    have hpar_int : ∫ ω, ‖Y ω‖ ^ 2 ∂P ≤
        2 * ∫ ω, ‖pB ω - pbar‖ ^ 2 ∂P + 2 * ∫ ω, ‖pBLoo i ω - pbarLoo i‖ ^ 2 ∂P := by
      have hint1 : Integrable (fun ω ↦ ‖pB ω - pbar‖ ^ 2) P :=
        (memLp_two_iff_integrable_sq_norm
          (hpB_memLp.sub (memLp_const pbar)).aestronglyMeasurable).mp
          (hpB_memLp.sub (memLp_const pbar))
      have hint2 : Integrable (fun ω ↦ ‖pBLoo i ω - pbarLoo i‖ ^ 2) P :=
        (memLp_two_iff_integrable_sq_norm
          ((hpBLoo_memLp i).sub (memLp_const (pbarLoo i))).aestronglyMeasurable).mp
          ((hpBLoo_memLp i).sub (memLp_const (pbarLoo i)))
      have hintY : Integrable (fun ω ↦ ‖Y ω‖ ^ 2) P :=
        (memLp_two_iff_integrable_sq_norm hY_memLp.aestronglyMeasurable).mp hY_memLp
      calc
        ∫ ω, ‖Y ω‖ ^ 2 ∂P ≤ ∫ ω, (2 * ‖pB ω - pbar‖ ^ 2 + 2 * ‖pBLoo i ω - pbarLoo i‖ ^ 2) ∂P :=
          integral_mono hintY ((hint1.const_mul 2).add (hint2.const_mul 2))
            fun ω ↦ norm_sub_sq_le_two_mul_add _ _
        _ = 2 * ∫ ω, ‖pB ω - pbar‖ ^ 2 ∂P + 2 * ∫ ω, ‖pBLoo i ω - pbarLoo i‖ ^ 2 ∂P := by
          rw [integral_add (hint1.const_mul 2) (hint2.const_mul 2), integral_const_mul,
            integral_const_mul]
    linarith [hpBLoo_mse i]
  let d : Fin n → Ω → ℝ := fun i ω ↦ dist (pB ω) (pBLoo i ω)
  have hcheb_i : ∀ i : Fin n,
      P.real {ω | ε ≤ d i ω} ≤
        (ε ^ 2)⁻¹ * (‖pbar - pbarLoo i‖ ^ 2 + 4 * ((1 - (1 : ℝ) / (L : ℝ)) / (B : ℝ))) := by
    intro i
    have hint_di : Integrable (fun ω ↦ ‖pB ω - pBLoo i ω‖ ^ 2) P :=
      (memLp_two_iff_integrable_sq_norm (hpB_memLp.sub (hpBLoo_memLp i)).aestronglyMeasurable).mp
        (hpB_memLp.sub (hpBLoo_memLp i))
    have hset : {ω | ε ≤ d i ω} = {ω | ε ≤ ‖pB ω - pBLoo i ω‖} := by
      ext ω
      simp [d, dist_eq_norm]
    rw [hset]
    have hmeas_le := TauCeti.meas_ge_le_integral_norm_sq_div_sq hint_di hε
    rw [measureReal_def]
    have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas_le
    rw [ENNReal.toReal_ofReal] at htoReal
    · rw [div_eq_inv_mul] at htoReal
      exact htoReal.trans
        (mul_le_mul_of_nonneg_left (hmse_i i) (inv_nonneg.mpr (sq_nonneg ε)))
    · exact div_nonneg (integral_nonneg fun ω ↦ sq_nonneg _) (sq_nonneg ε)
  have hsum_loo : ∑ i : Fin n, ‖pbar - pbarLoo i‖ ^ 2 ≤
      ((n : ℝ) / ((n : ℝ) - 1)) * (1 - (1 : ℝ) / (L : ℝ)) *
        (bootstrapInclusionProb n m / (1 - bootstrapInclusionProb n m)) := by
    simpa only [pbar, pbarLoo, dist_eq_norm] using
      sum_dist_sq_bootstrapBagging_le (m := m) hn A D x
  have hB_pos : (0 : ℝ) < B := Nat.cast_pos.mpr hB
  have hL_nonneg : 0 ≤ 1 - (1 : ℝ) / (L : ℝ) := by
    have hL1 : (1 : ℝ) ≤ L := Nat.one_le_cast.mpr (NeZero.one_le)
    rw [sub_nonneg, div_le_one (by positivity)]
    exact hL1
  have h4_le : 4 * ((1 - (1 : ℝ) / (L : ℝ)) / (B : ℝ)) ≤
      (1 - (1 : ℝ) / (L : ℝ)) * (16 * Real.exp 2 / (B : ℝ)) := by
    have h1 : 4 / (B : ℝ) ≤ 16 * Real.exp 2 / (B : ℝ) :=
      div_le_div_of_nonneg_right four_le_sixteen_mul_exp_two hB_pos.le
    calc
      4 * ((1 - (1 : ℝ) / (L : ℝ)) / (B : ℝ))
        = (1 - (1 : ℝ) / (L : ℝ)) * (4 / (B : ℝ)) := by ring
      _ ≤ (1 - (1 : ℝ) / (L : ℝ)) * (16 * Real.exp 2 / (B : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 hL_nonneg
  let p := bootstrapInclusionProb n m
  change (n : ℝ)⁻¹ * ∑ i : Fin n, P.real {ω | ε ≤ d i ω} ≤
    (ε ^ 2)⁻¹ * (1 - (1 : ℝ) / (L : ℝ)) *
      (((n : ℝ) - 1)⁻¹ * (p / (1 - p)) + 16 * Real.exp 2 / (B : ℝ))
  calc
    (n : ℝ)⁻¹ * ∑ i : Fin n, P.real {ω | ε ≤ d i ω}
      ≤ (n : ℝ)⁻¹ * ∑ i : Fin n,
          ((ε ^ 2)⁻¹ * (‖pbar - pbarLoo i‖ ^ 2 + 4 * ((1 - (1 : ℝ) / (L : ℝ)) / (B : ℝ)))) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hcheb_i i)
          (inv_nonneg.mpr hn_cast.le)
    _ = (ε ^ 2)⁻¹ * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖pbar - pbarLoo i‖ ^ 2 +
          4 * ((1 - (1 : ℝ) / (L : ℝ)) / (B : ℝ))) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        field_simp [hn_cast.ne']
    _ ≤ (ε ^ 2)⁻¹ * ((1 - (1 : ℝ) / (L : ℝ)) *
          (((n : ℝ) - 1)⁻¹ * (p / (1 - p)) + 16 * Real.exp 2 / (B : ℝ))) := by
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (sq_nonneg ε))
        have hterm1 : (n : ℝ)⁻¹ * ∑ i : Fin n, ‖pbar - pbarLoo i‖ ^ 2 ≤
            (1 - (1 : ℝ) / (L : ℝ)) * (((n : ℝ) - 1)⁻¹ * (p / (1 - p))) := by
          calc
            (n : ℝ)⁻¹ * ∑ i : Fin n, ‖pbar - pbarLoo i‖ ^ 2
              ≤ (n : ℝ)⁻¹ *
                  (((n : ℝ) / ((n : ℝ) - 1)) * (1 - (1 : ℝ) / (L : ℝ)) * (p / (1 - p))) :=
                mul_le_mul_of_nonneg_left hsum_loo (inv_nonneg.mpr hn_cast.le)
            _ = (1 - (1 : ℝ) / (L : ℝ)) * (((n : ℝ) - 1)⁻¹ * (p / (1 - p))) := by
                field_simp [hn_cast.ne', (show (n : ℝ) - 1 ≠ 0 by linarith)]
        linarith
    _ = (ε ^ 2)⁻¹ * (1 - (1 : ℝ) / (L : ℝ)) *
          (((n : ℝ) - 1)⁻¹ * (p / (1 - p)) + 16 * Real.exp 2 / (B : ℝ)) := by ring

/-- Combining finite-$B$ bootstrap bagging with `inflatedArgmax` yields randomized selection
stability $\delta$ with
$$\delta = \varepsilon^{-2} \cdot (1 - 1/L)
\left(\frac{1}{n - 1} \cdot \frac{p_{n,m}^{\mathrm{boot}}}{1 - p_{n,m}^{\mathrm{boot}}} +
\frac{16 e^2}{B}\right).$$ -/
theorem hasRandSelectionStability_inflatedArgmax_finiteBootstrapBagging {𝒳 Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {L m B n : ℕ} [NeZero L]
    (hn : 2 ≤ n) (hB : 0 < B)
    (A : ∀ k : ℕ, (Fin k → 𝒳 × Fin L) → 𝒳 → Convexity.StdSimplex ℝ (Fin L))
    (bags : ∀ k : ℕ, 0 < k → Ω → Fin B → (Fin m → Fin k))
    (hbags_meas : ∀ (k : ℕ) (hk : 0 < k), k = n ∨ k = n - 1 → ∀ b : Fin B,
      Measurable fun ω ↦ bags k hk ω b)
    (hbags_indep : ∀ (k : ℕ) (hk : 0 < k), k = n ∨ k = n - 1 → Pairwise fun b₁ b₂ : Fin B ↦
      (fun ω ↦ bags k hk ω b₁) ⟂ᵢ[P] (fun ω ↦ bags k hk ω b₂))
    (hbags_law : ∀ (k : ℕ) (hk : 0 < k), k = n ∨ k = n - 1 → ∀ b : Fin B,
      P.map (fun ω ↦ bags k hk ω b) = uniformOn (Set.univ : Set (Fin m → Fin k)))
    {ε : ℝ} (hε : 0 < ε) :
    HasRandSelectionStability P
      (randTwoStageClassifier (fun w ↦ inflatedArgmax ε (simplexToEuclidean w))
        (randFiniteBootstrapLearner A m B bags))
      n
      ((ε ^ 2)⁻¹ * (1 - (1 : ℝ) / (L : ℝ)) *
        (((n : ℝ) - 1)⁻¹ *
            (bootstrapInclusionProb n m / (1 - bootstrapInclusionProb n m)) +
          16 * Real.exp 2 / (B : ℝ))) :=
  hasRandSelectionStability_randTwoStageClassifier P
    (hasRandTailStability_finiteBootstrapBagging P hn hB A bags hbags_meas hbags_indep hbags_law hε)
    (isEpsCompatible_inflatedArgmax hε)

private lemma finiteMean_injective_simplex_mse_le {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {L m k B : ℕ} [NeZero L] (hmk : m ≤ k) (hB : 0 < B)
    (g : (Fin m → Fin k) → Convexity.StdSimplex ℝ (Fin L))
    (draw : Fin B → Ω → (Fin m → Fin k))
    (hdraw_meas : ∀ b : Fin B, Measurable (draw b))
    (hindep : Pairwise fun b₁ b₂ : Fin B ↦ (draw b₁) ⟂ᵢ[P] (draw b₂))
    (hlaw : ∀ b : Fin B, P.map (draw b) = uniformOn {r : Fin m → Fin k | Function.Injective r}) :
    let _ : Nonempty (Fin B) := ⟨⟨0, hB⟩⟩
    let μ : EuclideanSpace ℝ (Fin L) :=
      ((Fintype.card (Fin m ↪ Fin k) : ℝ))⁻¹ •
        ∑ e : Fin m ↪ Fin k, simplexToEuclidean (g e)
    ∫ ω, ‖((B : ℝ)⁻¹ • ∑ b : Fin B, simplexToEuclidean (g (draw b ω))) - μ‖ ^ 2 ∂P ≤
      (1 - (1 : ℝ) / (L : ℝ)) / (B : ℝ) := by
  intro _ μ
  let _ : Nonempty (Fin m ↪ Fin k) := ⟨⟨Fin.castLE hmk, Fin.castLE_injective hmk⟩⟩
  let φ : (Fin m → Fin k) → EuclideanSpace ℝ (Fin L) := fun r ↦ simplexToEuclidean (g r)
  let X : Fin B → Ω → EuclideanSpace ℝ (Fin L) := fun b ω ↦ φ (draw b ω)
  have hφ_meas : Measurable φ := measurable_of_finite φ
  have hX_meas : ∀ b : Fin B, Measurable (X b) := fun b ↦ hφ_meas.comp (hdraw_meas b)
  have hX_memLp : ∀ b : Fin B, MemLp (X b) 2 P := by
    intro b
    refine MemLp.of_bound (hX_meas b).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    have h1 := norm_sq_simplexToEuclidean_le (g (draw b ω))
    nlinarith [norm_nonneg (X b ω)]
  have hX_mean : ∀ b : Fin B, ∫ ω, X b ω ∂P = μ := by
    intro b
    dsimp [X, μ]
    rw [← integral_map (hdraw_meas b).aemeasurable hφ_meas.aestronglyMeasurable, hlaw b,
      integral_uniformOn_injective]
  have hX_indep : Pairwise fun b₁ b₂ : Fin B ↦ (X b₁) ⟂ᵢ[P] (X b₂) :=
    fun _ _ hne ↦ (hindep hne).comp hφ_meas hφ_meas
  have hX_var : ∀ b : Fin B, ∫ ω, ‖X b ω - μ‖ ^ 2 ∂P ≤ 1 - (1 : ℝ) / (L : ℝ) := by
    intro b
    have heq_int : ∫ ω, ‖X b ω - μ‖ ^ 2 ∂P =
        ∫ r : Fin m → Fin k, ‖φ r - μ‖ ^ 2 ∂(P.map (draw b)) :=
      (integral_map (hdraw_meas b).aemeasurable
        ((continuous_norm.pow 2).measurable.comp
          (hφ_meas.sub measurable_const)).aestronglyMeasurable).symm
    rw [heq_int, hlaw b, integral_uniformOn_injective]
    let gEmb : (Fin m ↪ Fin k) → Convexity.StdSimplex ℝ (Fin L) := fun e ↦ g e
    have hμ_eq : μ = simplexToEuclidean (simplexAverage gEmb) :=
      (simplexToEuclidean_simplexAverage gEmb).symm
    rw [hμ_eq]
    simpa only [φ, gEmb, simplexToEuclidean_simplexAverage, smul_eq_mul] using
      average_norm_sub_sq_simplex_le gEmb
  have hmse := TauCeti.integral_norm_finiteMean_sub_sq_le_of_forall_le
    (μ := P) (X := X) (m := μ) hX_memLp hX_mean hX_indep hX_var
  have h_eq : (fun ω ↦ ‖((B : ℝ)⁻¹ • ∑ b : Fin B, simplexToEuclidean (g (draw b ω))) - μ‖ ^ 2) =
      fun ω ↦ ‖(TauCeti.finiteMean ℝ fun x ↦ X x ω) - μ‖ ^ 2 := by
    ext ω
    simp [TauCeti.finiteMean_eq_inv_smul_sum, X, φ]
  rw [h_eq]
  calc
    ∫ ω, ‖(TauCeti.finiteMean ℝ fun x ↦ X x ω) - μ‖ ^ 2 ∂P
      ≤ (1 - (1 : ℝ) / (L : ℝ)) / (Fintype.card (Fin B) : ℝ) := hmse
    _ = (1 - (1 : ℝ) / (L : ℝ)) / (B : ℝ) := by rw [Fintype.card_fin]

/-- For $n \ge 2$, $m < n$, $L \ge 1$, $B \ge 1$, $\varepsilon > 0$, any base learner $\mathcal{A}$,
and any pairwise-independent uniform $B$-bag draws without replacement at sample sizes $n$ and
$n - 1$, finite-$B$ subbagging satisfies randomized tail stability $(\varepsilon, \delta)$ with
$$\delta = \varepsilon^{-2} \cdot (1 - 1/L)
\left(\frac{1}{n - 1} \cdot \frac{p_{n,m}^{\mathrm{sub}}}{1 - p_{n,m}^{\mathrm{sub}}} +
\frac{16 e^2}{B}\right).$$ -/
theorem hasRandTailStability_finiteSubbagging {𝒳 Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {L m B n : ℕ} [NeZero L]
    (hn : 2 ≤ n) (hmn : m < n) (hB : 0 < B)
    (A : ∀ k : ℕ, (Fin k → 𝒳 × Fin L) → 𝒳 → Convexity.StdSimplex ℝ (Fin L))
    (bags : ∀ k : ℕ, m ≤ k → Ω → Fin B → (Fin m → Fin k))
    (hbags_meas : ∀ (k : ℕ) (hk : m ≤ k), k = n ∨ k = n - 1 → ∀ b : Fin B,
      Measurable fun ω ↦ bags k hk ω b)
    (hbags_indep : ∀ (k : ℕ) (hk : m ≤ k), k = n ∨ k = n - 1 → Pairwise fun b₁ b₂ : Fin B ↦
      (fun ω ↦ bags k hk ω b₁) ⟂ᵢ[P] (fun ω ↦ bags k hk ω b₂))
    (hbags_law : ∀ (k : ℕ) (hk : m ≤ k), k = n ∨ k = n - 1 → ∀ b : Fin B,
      P.map (fun ω ↦ bags k hk ω b) = uniformOn {r : Fin m → Fin k | Function.Injective r})
    {ε : ℝ} (hε : 0 < ε) :
    HasRandTailStability P (randFiniteSubbaggingLearner A m B bags) n ε
      ((ε ^ 2)⁻¹ * (1 - (1 : ℝ) / (L : ℝ)) *
        (((n : ℝ) - 1)⁻¹ *
            (subbaggingInclusionProb n m / (1 - subbaggingInclusionProb n m)) +
          16 * Real.exp 2 / (B : ℝ))) := by
  rw [hasRandTailStability_def]
  intro D x
  have hn_pos : 0 < n := lt_of_lt_of_le (by norm_num) hn
  have hmn1 : m ≤ n - 1 := Nat.le_pred_of_lt hmn
  have hn_cast : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  let _ : Nonempty (Fin m ↪ Fin n) := ⟨⟨Fin.castLE hmn.le, Fin.castLE_injective hmn.le⟩⟩
  let _ : Nonempty (Fin m ↪ Fin (n - 1)) := ⟨⟨Fin.castLE hmn1, Fin.castLE_injective hmn1⟩⟩
  let _ : Nonempty (Fin B) := ⟨⟨0, hB⟩⟩
  let pbar : EuclideanSpace ℝ (Fin L) := simplexToEuclidean (subbagging A m n D x)
  let pbarLoo : Fin n → EuclideanSpace ℝ (Fin L) := fun i ↦
    simplexToEuclidean (subbagging A m (n - 1) (dropIth D i) x)
  let pB : Ω → EuclideanSpace ℝ (Fin L) := fun ω ↦
    simplexToEuclidean (randFiniteSubbaggingLearner A m B bags n D x ω)
  let pBLoo : Fin n → Ω → EuclideanSpace ℝ (Fin L) := fun i ω ↦
    simplexToEuclidean (randFiniteSubbaggingLearner A m B bags (n - 1) (dropIth D i) x ω)
  have hpB_eq : ∀ ω : Ω, pB ω =
      (B : ℝ)⁻¹ • ∑ b : Fin B, simplexToEuclidean (A m (bagDataset D (bags n hmn.le ω b)) x) := by
    intro ω
    simp only [pB, randFiniteSubbaggingLearner]
    split_ifs with hk
    · rw [finiteSubbagging_of_le A hmn.le hB D x (bags n hmn.le ω),
        simplexToEuclidean_simplexAverage, Fintype.card_fin]
    · exact absurd hmn.le hk
  have hpBLoo_eq : ∀ (i : Fin n) (ω : Ω), pBLoo i ω =
      (B : ℝ)⁻¹ • ∑ b : Fin B,
        simplexToEuclidean (A m (bagDataset (dropIth D i) (bags (n - 1) hmn1 ω b)) x) := by
    intro i ω
    simp only [pBLoo, randFiniteSubbaggingLearner]
    split_ifs
    rw [finiteSubbagging_of_le A hmn1 hB (dropIth D i) x (bags (n - 1) hmn1 ω),
      simplexToEuclidean_simplexAverage, Fintype.card_fin]
  have hpB_meas : Measurable pB := by
    let φ : (Fin m → Fin n) → EuclideanSpace ℝ (Fin L) := fun r ↦
      simplexToEuclidean (A m (bagDataset D r) x)
    have heq : pB = fun ω ↦ (B : ℝ)⁻¹ • ∑ b : Fin B, φ (bags n hmn.le ω b) := funext hpB_eq
    rw [heq]
    exact (measurable_finset_sum_euclid Finset.univ (fun b ω ↦ φ (bags n hmn.le ω b)) fun b _ ↦
      (measurable_of_finite φ).comp (hbags_meas n hmn.le (Or.inl rfl) b)).const_smul ((B : ℝ)⁻¹)
  have hpBLoo_meas : ∀ i : Fin n, Measurable (pBLoo i) := by
    intro i
    let φ : (Fin m → Fin (n - 1)) → EuclideanSpace ℝ (Fin L) := fun r ↦
      simplexToEuclidean (A m (bagDataset (dropIth D i) r) x)
    have heq : pBLoo i = fun ω ↦ (B : ℝ)⁻¹ • ∑ b : Fin B, φ (bags (n - 1) hmn1 ω b) :=
      funext (hpBLoo_eq i)
    rw [heq]
    exact (measurable_finset_sum_euclid Finset.univ (fun b ω ↦ φ (bags (n - 1) hmn1 ω b))
      fun b _ ↦ (measurable_of_finite φ).comp
        (hbags_meas (n - 1) hmn1 (Or.inr rfl) b)).const_smul ((B : ℝ)⁻¹)
  have hpB_memLp : MemLp pB 2 P := by
    refine MemLp.of_bound hpB_meas.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω ↦ ?_)
    have h1 := norm_sq_simplexToEuclidean_le (randFiniteSubbaggingLearner A m B bags n D x ω)
    nlinarith [norm_nonneg (pB ω)]
  have hpBLoo_memLp : ∀ i : Fin n, MemLp (pBLoo i) 2 P := by
    intro i
    refine MemLp.of_bound (hpBLoo_meas i).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    have h1 := norm_sq_simplexToEuclidean_le
      (randFiniteSubbaggingLearner A m B bags (n - 1) (dropIth D i) x ω)
    nlinarith [norm_nonneg (pBLoo i ω)]
  have hpB_mean : ∫ ω, pB ω ∂P = pbar := by
    let φ : (Fin m → Fin n) → EuclideanSpace ℝ (Fin L) := fun r ↦
      simplexToEuclidean (A m (bagDataset D r) x)
    have hint_b : ∀ b ∈ (Finset.univ : Finset (Fin B)),
        Integrable (fun ω ↦ φ (bags n hmn.le ω b)) P := fun b _ ↦
      Integrable.of_bound
        ((measurable_of_finite φ).comp (hbags_meas n hmn.le (Or.inl rfl) b)).aestronglyMeasurable
        1 (Filter.Eventually.of_forall fun ω ↦ by
          dsimp only [Function.comp_apply, φ]
          have h1 := norm_sq_simplexToEuclidean_le (A m (bagDataset D (bags n hmn.le ω b)) x)
          nlinarith [norm_nonneg (simplexToEuclidean (A m (bagDataset D (bags n hmn.le ω b)) x))])
    simp_rw [hpB_eq]
    rw [integral_smul, integral_finsetSum Finset.univ hint_b]
    have hb_int : ∀ b : Fin B, ∫ ω, φ (bags n hmn.le ω b) ∂P = pbar := by
      intro b
      rw [← integral_map (hbags_meas n hmn.le (Or.inl rfl) b).aemeasurable
        (measurable_of_finite φ).aestronglyMeasurable,
        hbags_law n hmn.le (Or.inl rfl) b, integral_uniformOn_injective]
      simp only [pbar, φ]
      rw [subbagging_of_le A hmn.le D x, simplexToEuclidean_simplexAverage]
    simp_rw [hb_int, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      inv_mul_cancel₀ ((Nat.cast_ne_zero (R := ℝ)).mpr hB.ne'), one_smul]
  have hpBLoo_mean : ∀ i : Fin n, ∫ ω, pBLoo i ω ∂P = pbarLoo i := by
    intro i
    let φ : (Fin m → Fin (n - 1)) → EuclideanSpace ℝ (Fin L) := fun r ↦
      simplexToEuclidean (A m (bagDataset (dropIth D i) r) x)
    have hint_b : ∀ b ∈ (Finset.univ : Finset (Fin B)),
        Integrable (fun ω ↦ φ (bags (n - 1) hmn1 ω b)) P := fun b _ ↦
      Integrable.of_bound
        ((measurable_of_finite φ).comp
          (hbags_meas (n - 1) hmn1 (Or.inr rfl) b)).aestronglyMeasurable
        1 (Filter.Eventually.of_forall fun ω ↦ by
          dsimp only [Function.comp_apply, φ]
          have h1 := norm_sq_simplexToEuclidean_le
            (A m (bagDataset (dropIth D i) (bags (n - 1) hmn1 ω b)) x)
          nlinarith [norm_nonneg
            (simplexToEuclidean (A m (bagDataset (dropIth D i) (bags (n - 1) hmn1 ω b)) x))])
    simp_rw [hpBLoo_eq i]
    rw [integral_smul, integral_finsetSum Finset.univ hint_b]
    have hb_int : ∀ b : Fin B, ∫ ω, φ (bags (n - 1) hmn1 ω b) ∂P = pbarLoo i := by
      intro b
      rw [← integral_map (hbags_meas (n - 1) hmn1 (Or.inr rfl) b).aemeasurable
        (measurable_of_finite φ).aestronglyMeasurable,
        hbags_law (n - 1) hmn1 (Or.inr rfl) b, integral_uniformOn_injective]
      simp only [pbarLoo, φ]
      rw [subbagging_of_le A hmn1 (dropIth D i) x, simplexToEuclidean_simplexAverage]
    simp_rw [hb_int, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      inv_mul_cancel₀ ((Nat.cast_ne_zero (R := ℝ)).mpr hB.ne'), one_smul]
  have hpB_mse : ∫ ω, ‖pB ω - pbar‖ ^ 2 ∂P ≤ (1 - (1 : ℝ) / (L : ℝ)) / (B : ℝ) := by
    have hpbar_eq : pbar =
        ((Fintype.card (Fin m ↪ Fin n) : ℝ))⁻¹ •
          ∑ r : Fin m ↪ Fin n, simplexToEuclidean (A m (bagDataset D r) x) := by
      simp only [pbar]
      rw [subbagging_of_le A hmn.le D x, simplexToEuclidean_simplexAverage]
    simp_rw [hpB_eq, hpbar_eq]
    exact finiteMean_injective_simplex_mse_le P hmn.le hB (fun r ↦ A m (bagDataset D r) x)
      (fun b ω ↦ bags n hmn.le ω b) (hbags_meas n hmn.le (Or.inl rfl))
      (hbags_indep n hmn.le (Or.inl rfl)) (hbags_law n hmn.le (Or.inl rfl))
  have hpBLoo_mse : ∀ i : Fin n,
      ∫ ω, ‖pBLoo i ω - pbarLoo i‖ ^ 2 ∂P ≤ (1 - (1 : ℝ) / (L : ℝ)) / (B : ℝ) := by
    intro i
    have hpbar_eq : pbarLoo i =
        ((Fintype.card (Fin m ↪ Fin (n - 1)) : ℝ))⁻¹ •
          ∑ r : Fin m ↪ Fin (n - 1), simplexToEuclidean (A m (bagDataset (dropIth D i) r) x) := by
      simp only [pbarLoo]
      rw [subbagging_of_le A hmn1 (dropIth D i) x, simplexToEuclidean_simplexAverage]
    simp_rw [hpBLoo_eq i, hpbar_eq]
    exact finiteMean_injective_simplex_mse_le P hmn1 hB
      (fun r ↦ A m (bagDataset (dropIth D i) r) x)
      (fun b ω ↦ bags (n - 1) hmn1 ω b) (hbags_meas (n - 1) hmn1 (Or.inr rfl))
      (hbags_indep (n - 1) hmn1 (Or.inr rfl)) (hbags_law (n - 1) hmn1 (Or.inr rfl))
  have hmse_i : ∀ i : Fin n,
      ∫ ω, ‖pB ω - pBLoo i ω‖ ^ 2 ∂P ≤
        ‖pbar - pbarLoo i‖ ^ 2 + 4 * ((1 - (1 : ℝ) / (L : ℝ)) / (B : ℝ)) := by
    intro i
    let Y : Ω → EuclideanSpace ℝ (Fin L) := fun ω ↦ (pB ω - pbar) - (pBLoo i ω - pbarLoo i)
    have hY_memLp : MemLp Y 2 P :=
      (hpB_memLp.sub (memLp_const pbar)).sub ((hpBLoo_memLp i).sub (memLp_const (pbarLoo i)))
    have hY_mean : ∫ ω, Y ω ∂P = 0 := by
      have h1 : ∫ ω, (pB ω - pbar) ∂P = 0 := by
        rw [integral_sub (hpB_memLp.integrable one_le_two) (integrable_const pbar),
          integral_const, probReal_univ, one_smul, hpB_mean, sub_self]
      have h2 : ∫ ω, (pBLoo i ω - pbarLoo i) ∂P = 0 := by
        rw [integral_sub ((hpBLoo_memLp i).integrable one_le_two) (integrable_const (pbarLoo i)),
          integral_const, probReal_univ, one_smul, hpBLoo_mean i, sub_self]
      exact (integral_sub ((hpB_memLp.sub (memLp_const pbar)).integrable one_le_two)
        (((hpBLoo_memLp i).sub (memLp_const (pbarLoo i))).integrable one_le_two)).trans
        (sub_eq_zero.mpr (h1.trans h2.symm))
    have hdecomp : ∀ ω, pB ω - pBLoo i ω = (pbar - pbarLoo i) + Y ω := fun ω ↦ by
      dsimp [Y]; abel
    simp_rw [hdecomp]
    rw [integral_add_const_left_norm_sq P (pbar - pbarLoo i) hY_memLp hY_mean]
    have hpar_int : ∫ ω, ‖Y ω‖ ^ 2 ∂P ≤
        2 * ∫ ω, ‖pB ω - pbar‖ ^ 2 ∂P + 2 * ∫ ω, ‖pBLoo i ω - pbarLoo i‖ ^ 2 ∂P := by
      have hint1 : Integrable (fun ω ↦ ‖pB ω - pbar‖ ^ 2) P :=
        (memLp_two_iff_integrable_sq_norm
          (hpB_memLp.sub (memLp_const pbar)).aestronglyMeasurable).mp
          (hpB_memLp.sub (memLp_const pbar))
      have hint2 : Integrable (fun ω ↦ ‖pBLoo i ω - pbarLoo i‖ ^ 2) P :=
        (memLp_two_iff_integrable_sq_norm
          ((hpBLoo_memLp i).sub (memLp_const (pbarLoo i))).aestronglyMeasurable).mp
          ((hpBLoo_memLp i).sub (memLp_const (pbarLoo i)))
      have hintY : Integrable (fun ω ↦ ‖Y ω‖ ^ 2) P :=
        (memLp_two_iff_integrable_sq_norm hY_memLp.aestronglyMeasurable).mp hY_memLp
      calc
        ∫ ω, ‖Y ω‖ ^ 2 ∂P ≤ ∫ ω, (2 * ‖pB ω - pbar‖ ^ 2 + 2 * ‖pBLoo i ω - pbarLoo i‖ ^ 2) ∂P :=
          integral_mono hintY ((hint1.const_mul 2).add (hint2.const_mul 2))
            fun ω ↦ norm_sub_sq_le_two_mul_add _ _
        _ = 2 * ∫ ω, ‖pB ω - pbar‖ ^ 2 ∂P + 2 * ∫ ω, ‖pBLoo i ω - pbarLoo i‖ ^ 2 ∂P := by
          rw [integral_add (hint1.const_mul 2) (hint2.const_mul 2), integral_const_mul,
            integral_const_mul]
    linarith [hpBLoo_mse i]
  let d : Fin n → Ω → ℝ := fun i ω ↦ dist (pB ω) (pBLoo i ω)
  have hcheb_i : ∀ i : Fin n,
      P.real {ω | ε ≤ d i ω} ≤
        (ε ^ 2)⁻¹ * (‖pbar - pbarLoo i‖ ^ 2 + 4 * ((1 - (1 : ℝ) / (L : ℝ)) / (B : ℝ))) := by
    intro i
    have hint_di : Integrable (fun ω ↦ ‖pB ω - pBLoo i ω‖ ^ 2) P :=
      (memLp_two_iff_integrable_sq_norm (hpB_memLp.sub (hpBLoo_memLp i)).aestronglyMeasurable).mp
        (hpB_memLp.sub (hpBLoo_memLp i))
    have hset : {ω | ε ≤ d i ω} = {ω | ε ≤ ‖pB ω - pBLoo i ω‖} := by
      ext ω
      simp [d, dist_eq_norm]
    rw [hset]
    have hmeas_le := TauCeti.meas_ge_le_integral_norm_sq_div_sq hint_di hε
    rw [measureReal_def]
    have htoReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmeas_le
    rw [ENNReal.toReal_ofReal] at htoReal
    · rw [div_eq_inv_mul] at htoReal
      exact htoReal.trans
        (mul_le_mul_of_nonneg_left (hmse_i i) (inv_nonneg.mpr (sq_nonneg ε)))
    · exact div_nonneg (integral_nonneg fun ω ↦ sq_nonneg _) (sq_nonneg ε)
  have hsum_loo : ∑ i : Fin n, ‖pbar - pbarLoo i‖ ^ 2 ≤
      ((n : ℝ) / ((n : ℝ) - 1)) * (1 - (1 : ℝ) / (L : ℝ)) *
        (subbaggingInclusionProb n m / (1 - subbaggingInclusionProb n m)) := by
    simpa only [pbar, pbarLoo, dist_eq_norm] using
      sum_dist_sq_subbagging_le (m := m) hn hmn A D x
  have hB_pos : (0 : ℝ) < B := Nat.cast_pos.mpr hB
  have hL_nonneg : 0 ≤ 1 - (1 : ℝ) / (L : ℝ) := by
    have hL1 : (1 : ℝ) ≤ L := Nat.one_le_cast.mpr (NeZero.one_le)
    rw [sub_nonneg, div_le_one (by positivity)]
    exact hL1
  have h4_le : 4 * ((1 - (1 : ℝ) / (L : ℝ)) / (B : ℝ)) ≤
      (1 - (1 : ℝ) / (L : ℝ)) * (16 * Real.exp 2 / (B : ℝ)) := by
    have h1 : 4 / (B : ℝ) ≤ 16 * Real.exp 2 / (B : ℝ) :=
      div_le_div_of_nonneg_right four_le_sixteen_mul_exp_two hB_pos.le
    calc
      4 * ((1 - (1 : ℝ) / (L : ℝ)) / (B : ℝ))
        = (1 - (1 : ℝ) / (L : ℝ)) * (4 / (B : ℝ)) := by ring
      _ ≤ (1 - (1 : ℝ) / (L : ℝ)) * (16 * Real.exp 2 / (B : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 hL_nonneg
  let p := subbaggingInclusionProb n m
  change (n : ℝ)⁻¹ * ∑ i : Fin n, P.real {ω | ε ≤ d i ω} ≤
    (ε ^ 2)⁻¹ * (1 - (1 : ℝ) / (L : ℝ)) *
      (((n : ℝ) - 1)⁻¹ * (p / (1 - p)) + 16 * Real.exp 2 / (B : ℝ))
  calc
    (n : ℝ)⁻¹ * ∑ i : Fin n, P.real {ω | ε ≤ d i ω}
      ≤ (n : ℝ)⁻¹ * ∑ i : Fin n,
          ((ε ^ 2)⁻¹ * (‖pbar - pbarLoo i‖ ^ 2 + 4 * ((1 - (1 : ℝ) / (L : ℝ)) / (B : ℝ)))) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hcheb_i i)
          (inv_nonneg.mpr hn_cast.le)
    _ = (ε ^ 2)⁻¹ * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖pbar - pbarLoo i‖ ^ 2 +
          4 * ((1 - (1 : ℝ) / (L : ℝ)) / (B : ℝ))) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        field_simp [hn_cast.ne']
    _ ≤ (ε ^ 2)⁻¹ * ((1 - (1 : ℝ) / (L : ℝ)) *
          (((n : ℝ) - 1)⁻¹ * (p / (1 - p)) + 16 * Real.exp 2 / (B : ℝ))) := by
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (sq_nonneg ε))
        have hterm1 : (n : ℝ)⁻¹ * ∑ i : Fin n, ‖pbar - pbarLoo i‖ ^ 2 ≤
            (1 - (1 : ℝ) / (L : ℝ)) * (((n : ℝ) - 1)⁻¹ * (p / (1 - p))) := by
          calc
            (n : ℝ)⁻¹ * ∑ i : Fin n, ‖pbar - pbarLoo i‖ ^ 2
              ≤ (n : ℝ)⁻¹ *
                  (((n : ℝ) / ((n : ℝ) - 1)) * (1 - (1 : ℝ) / (L : ℝ)) * (p / (1 - p))) :=
                mul_le_mul_of_nonneg_left hsum_loo (inv_nonneg.mpr hn_cast.le)
            _ = (1 - (1 : ℝ) / (L : ℝ)) * (((n : ℝ) - 1)⁻¹ * (p / (1 - p))) := by
                field_simp [hn_cast.ne', (show (n : ℝ) - 1 ≠ 0 by linarith)]
        linarith
    _ = (ε ^ 2)⁻¹ * (1 - (1 : ℝ) / (L : ℝ)) *
          (((n : ℝ) - 1)⁻¹ * (p / (1 - p)) + 16 * Real.exp 2 / (B : ℝ)) := by ring

/-- Combining finite-$B$ subbagging with `inflatedArgmax` yields randomized selection stability
$\delta$ with
$$\delta = \varepsilon^{-2} \cdot (1 - 1/L)
\left(\frac{1}{n - 1} \cdot \frac{p_{n,m}^{\mathrm{sub}}}{1 - p_{n,m}^{\mathrm{sub}}} +
\frac{16 e^2}{B}\right).$$ -/
theorem hasRandSelectionStability_inflatedArgmax_finiteSubbagging {𝒳 Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {L m B n : ℕ} [NeZero L]
    (hn : 2 ≤ n) (hmn : m < n) (hB : 0 < B)
    (A : ∀ k : ℕ, (Fin k → 𝒳 × Fin L) → 𝒳 → Convexity.StdSimplex ℝ (Fin L))
    (bags : ∀ k : ℕ, m ≤ k → Ω → Fin B → (Fin m → Fin k))
    (hbags_meas : ∀ (k : ℕ) (hk : m ≤ k), k = n ∨ k = n - 1 → ∀ b : Fin B,
      Measurable fun ω ↦ bags k hk ω b)
    (hbags_indep : ∀ (k : ℕ) (hk : m ≤ k), k = n ∨ k = n - 1 → Pairwise fun b₁ b₂ : Fin B ↦
      (fun ω ↦ bags k hk ω b₁) ⟂ᵢ[P] (fun ω ↦ bags k hk ω b₂))
    (hbags_law : ∀ (k : ℕ) (hk : m ≤ k), k = n ∨ k = n - 1 → ∀ b : Fin B,
      P.map (fun ω ↦ bags k hk ω b) = uniformOn {r : Fin m → Fin k | Function.Injective r})
    {ε : ℝ} (hε : 0 < ε) :
    HasRandSelectionStability P
      (randTwoStageClassifier (fun w ↦ inflatedArgmax ε (simplexToEuclidean w))
        (randFiniteSubbaggingLearner A m B bags))
      n
      ((ε ^ 2)⁻¹ * (1 - (1 : ℝ) / (L : ℝ)) *
        (((n : ℝ) - 1)⁻¹ *
            (subbaggingInclusionProb n m / (1 - subbaggingInclusionProb n m)) +
          16 * Real.exp 2 / (B : ℝ))) :=
  hasRandSelectionStability_randTwoStageClassifier P
    (hasRandTailStability_finiteSubbagging P hn hmn hB A bags hbags_meas hbags_indep hbags_law hε)
    (isEpsCompatible_inflatedArgmax hε)

private lemma indepFun_pi_fst {B : ℕ} {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Fin B → Measure α) [∀ b, IsProbabilityMeasure (μ b)]
    (ν : Measure β) [IsProbabilityMeasure ν] {b₁ b₂ : Fin B} (hne : b₁ ≠ b₂) :
    (fun ω : (Fin B → α) × β ↦ ω.1 b₁) ⟂ᵢ[(Measure.pi μ).prod ν]
      (fun ω : (Fin B → α) × β ↦ ω.1 b₂) := by
  let P := (Measure.pi μ).prod ν
  have hind : (fun f : Fin B → α ↦ f b₁) ⟂ᵢ[Measure.pi μ] (fun f : Fin B → α ↦ f b₂) :=
    (iIndepFun_pi (μ := μ) fun _ ↦ measurable_id.aemeasurable).indepFun hne
  have hm1 : Measurable fun ω : (Fin B → α) × β ↦ ω.1 b₁ :=
    (measurable_pi_apply b₁).comp measurable_fst
  have hm2 : Measurable fun ω : (Fin B → α) × β ↦ ω.1 b₂ :=
    (measurable_pi_apply b₂).comp measurable_fst
  rw [indepFun_iff_map_prod_eq_prod_map_map hm1.aemeasurable hm2.aemeasurable]
  rw [indepFun_iff_map_prod_eq_prod_map_map
    (measurable_pi_apply b₁).aemeasurable (measurable_pi_apply b₂).aemeasurable] at hind
  have hfst : P.map Prod.fst = Measure.pi μ := by simp [P, Measure.map_fst_prod]
  have hmap12 : P.map (fun ω : (Fin B → α) × β ↦ (ω.1 b₁, ω.1 b₂)) =
      (Measure.pi μ).map (fun f ↦ (f b₁, f b₂)) := by
    rw [← hfst, Measure.map_map ((measurable_pi_apply b₁).prodMk (measurable_pi_apply b₂))
      measurable_fst]
    rfl
  have hmap1 : P.map (fun ω : (Fin B → α) × β ↦ ω.1 b₁) = (Measure.pi μ).map (fun f ↦ f b₁) := by
    rw [← hfst, Measure.map_map (measurable_pi_apply b₁) measurable_fst]
    rfl
  have hmap2 : P.map (fun ω : (Fin B → α) × β ↦ ω.1 b₂) = (Measure.pi μ).map (fun f ↦ f b₂) := by
    rw [← hfst, Measure.map_map (measurable_pi_apply b₂) measurable_fst]
    rfl
  rw [hmap12, hmap1, hmap2]
  exact hind

private lemma indepFun_pi_snd {B : ℕ} {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ν : Measure α) [IsProbabilityMeasure ν]
    (μ : Fin B → Measure β) [∀ b, IsProbabilityMeasure (μ b)] {b₁ b₂ : Fin B} (hne : b₁ ≠ b₂) :
    (fun ω : α × (Fin B → β) ↦ ω.2 b₁) ⟂ᵢ[ν.prod (Measure.pi μ)]
      (fun ω : α × (Fin B → β) ↦ ω.2 b₂) := by
  let P := ν.prod (Measure.pi μ)
  have hind : (fun f : Fin B → β ↦ f b₁) ⟂ᵢ[Measure.pi μ] (fun f : Fin B → β ↦ f b₂) :=
    (iIndepFun_pi (μ := μ) fun _ ↦ measurable_id.aemeasurable).indepFun hne
  have hm1 : Measurable fun ω : α × (Fin B → β) ↦ ω.2 b₁ :=
    (measurable_pi_apply b₁).comp measurable_snd
  have hm2 : Measurable fun ω : α × (Fin B → β) ↦ ω.2 b₂ :=
    (measurable_pi_apply b₂).comp measurable_snd
  rw [indepFun_iff_map_prod_eq_prod_map_map hm1.aemeasurable hm2.aemeasurable]
  rw [indepFun_iff_map_prod_eq_prod_map_map
    (measurable_pi_apply b₁).aemeasurable (measurable_pi_apply b₂).aemeasurable] at hind
  have hsnd : P.map Prod.snd = Measure.pi μ := by simp [P, Measure.map_snd_prod]
  have hmap12 : P.map (fun ω : α × (Fin B → β) ↦ (ω.2 b₁, ω.2 b₂)) =
      (Measure.pi μ).map (fun f ↦ (f b₁, f b₂)) := by
    rw [← hsnd, Measure.map_map ((measurable_pi_apply b₁).prodMk (measurable_pi_apply b₂))
      measurable_snd]
    rfl
  have hmap1 : P.map (fun ω : α × (Fin B → β) ↦ ω.2 b₁) = (Measure.pi μ).map (fun f ↦ f b₁) := by
    rw [← hsnd, Measure.map_map (measurable_pi_apply b₁) measurable_snd]
    rfl
  have hmap2 : P.map (fun ω : α × (Fin B → β) ↦ ω.2 b₂) = (Measure.pi μ).map (fun f ↦ f b₂) := by
    rw [← hsnd, Measure.map_map (measurable_pi_apply b₂) measurable_snd]
    rfl
  rw [hmap12, hmap1, hmap2]
  exact hind

/-- Canonical product-seed bag selector for bootstrap bagging at sample sizes `n` and `n - 1`. -/
def canonicalBootstrapBagFamily (m B n : ℕ) (k : ℕ) (hk : 0 < k)
    (ω : (Fin B → (Fin m → Fin n)) × (Fin B → (Fin m → Fin (n - 1)))) :
    Fin B → (Fin m → Fin k) :=
  if hkn : k = n then
    hkn ▸ ω.1
  else if hkn1 : k = n - 1 then
    hkn1 ▸ ω.2
  else
    fun _ _ ↦ ⟨0, hk⟩

/-- Under the canonical product uniform law
`(uniformBootstrapBagsLaw B m n).prod (uniformBootstrapBagsLaw B m (n - 1))` on $B$ i.i.d.
bootstrap bags, the finite-$B$ bootstrap-bagged learner satisfies randomized tail stability
$(\varepsilon, \delta)$ with
$$\delta = \varepsilon^{-2} \cdot (1 - 1/L)
\left(\frac{1}{n - 1} \cdot \frac{p_{n,m}^{\mathrm{boot}}}{1 - p_{n,m}^{\mathrm{boot}}} +
\frac{16 e^2}{B}\right).$$ -/
theorem hasRandTailStability_uniform_finiteBootstrapBagging {𝒳 : Type*}
    {L m B n : ℕ} [NeZero L] (hn : 2 ≤ n) (hB : 0 < B)
    (A : ∀ k : ℕ, (Fin k → 𝒳 × Fin L) → 𝒳 → Convexity.StdSimplex ℝ (Fin L))
    {ε : ℝ} (hε : 0 < ε) :
    HasRandTailStability
      ((uniformBootstrapBagsLaw B m n).prod (uniformBootstrapBagsLaw B m (n - 1)))
      (randFiniteBootstrapLearner A m B (canonicalBootstrapBagFamily m B n))
      n ε
      ((ε ^ 2)⁻¹ * (1 - (1 : ℝ) / (L : ℝ)) *
        (((n : ℝ) - 1)⁻¹ *
            (bootstrapInclusionProb n m / (1 - bootstrapInclusionProb n m)) +
          16 * Real.exp 2 / (B : ℝ))) := by
  have hn_pos : 0 < n := lt_of_lt_of_le (by norm_num) hn
  have hn1_pos : 0 < n - 1 := by omega
  let _ : Nonempty (Fin n) := ⟨⟨0, hn_pos⟩⟩
  let _ : Nonempty (Fin (n - 1)) := ⟨⟨0, hn1_pos⟩⟩
  have : IsProbabilityMeasure (uniformBootstrapBagsLaw B m n) :=
    isProbabilityMeasure_uniformBootstrapBagsLaw B m hn_pos
  have : IsProbabilityMeasure (uniformBootstrapBagsLaw B m (n - 1)) :=
    isProbabilityMeasure_uniformBootstrapBagsLaw B m hn1_pos
  let P := (uniformBootstrapBagsLaw B m n).prod (uniformBootstrapBagsLaw B m (n - 1))
  have hmeas : ∀ (k : ℕ) (hk : 0 < k), k = n ∨ k = n - 1 → ∀ b : Fin B,
      Measurable fun ω ↦ canonicalBootstrapBagFamily m B n k hk ω b := by
    intro k hk hk_cases b
    rcases hk_cases with rfl | rfl
    · have heq : (fun ω : (Fin B → (Fin m → Fin k)) × (Fin B → (Fin m → Fin (k - 1))) ↦
          canonicalBootstrapBagFamily m B k k hk ω b) = fun ω ↦ ω.1 b := by
        ext ω
        simp [canonicalBootstrapBagFamily]
      rw [heq]
      exact (measurable_pi_apply b).comp measurable_fst
    · have hne : n - 1 ≠ n := by omega
      have heq : (fun ω : (Fin B → (Fin m → Fin n)) × (Fin B → (Fin m → Fin (n - 1))) ↦
          canonicalBootstrapBagFamily m B n (n - 1) hk ω b) = fun ω ↦ ω.2 b := by
        ext ω
        simp [canonicalBootstrapBagFamily, hne]
      rw [heq]
      exact (measurable_pi_apply b).comp measurable_snd
  have hindep : ∀ (k : ℕ) (hk : 0 < k), k = n ∨ k = n - 1 → Pairwise fun b₁ b₂ : Fin B ↦
      (fun ω ↦ canonicalBootstrapBagFamily m B n k hk ω b₁) ⟂ᵢ[P]
        (fun ω ↦ canonicalBootstrapBagFamily m B n k hk ω b₂) := by
    intro k hk hk_cases b₁ b₂ hne
    rcases hk_cases with rfl | rfl
    · have heq1 : (fun ω : (Fin B → (Fin m → Fin k)) × (Fin B → (Fin m → Fin (k - 1))) ↦
          canonicalBootstrapBagFamily m B k k hk ω b₁) = fun ω ↦ ω.1 b₁ := by
        ext ω; simp [canonicalBootstrapBagFamily]
      have heq2 : (fun ω : (Fin B → (Fin m → Fin k)) × (Fin B → (Fin m → Fin (k - 1))) ↦
          canonicalBootstrapBagFamily m B k k hk ω b₂) = fun ω ↦ ω.1 b₂ := by
        ext ω; simp [canonicalBootstrapBagFamily]
      rw [heq1, heq2]
      exact indepFun_pi_fst (fun _ : Fin B ↦ uniformOn (Set.univ : Set (Fin m → Fin k)))
        (uniformBootstrapBagsLaw B m (k - 1)) hne
    · have hne_n : n - 1 ≠ n := by omega
      have heq1 : (fun ω : (Fin B → (Fin m → Fin n)) × (Fin B → (Fin m → Fin (n - 1))) ↦
          canonicalBootstrapBagFamily m B n (n - 1) hk ω b₁) = fun ω ↦ ω.2 b₁ := by
        ext ω; simp [canonicalBootstrapBagFamily, hne_n]
      have heq2 : (fun ω : (Fin B → (Fin m → Fin n)) × (Fin B → (Fin m → Fin (n - 1))) ↦
          canonicalBootstrapBagFamily m B n (n - 1) hk ω b₂) = fun ω ↦ ω.2 b₂ := by
        ext ω; simp [canonicalBootstrapBagFamily, hne_n]
      rw [heq1, heq2]
      exact indepFun_pi_snd (uniformBootstrapBagsLaw B m n)
        (fun _ : Fin B ↦ uniformOn (Set.univ : Set (Fin m → Fin (n - 1)))) hne
  have hlaw : ∀ (k : ℕ) (hk : 0 < k), k = n ∨ k = n - 1 → ∀ b : Fin B,
      P.map (fun ω ↦ canonicalBootstrapBagFamily m B n k hk ω b) =
        uniformOn (Set.univ : Set (Fin m → Fin k)) := by
    intro k hk hk_cases b
    rcases hk_cases with rfl | rfl
    · have heq : (fun ω : (Fin B → (Fin m → Fin k)) × (Fin B → (Fin m → Fin (k - 1))) ↦
          canonicalBootstrapBagFamily m B k k hk ω b) = (Function.eval b) ∘ Prod.fst := by
        ext ω; simp [canonicalBootstrapBagFamily]
      rw [heq, ← Measure.map_map (measurable_pi_apply b) measurable_fst, Measure.map_fst_prod,
        measure_univ, one_smul]
      exact (measurePreserving_eval _ b).map_eq
    · have hne_n : n - 1 ≠ n := by omega
      have heq : (fun ω : (Fin B → (Fin m → Fin n)) × (Fin B → (Fin m → Fin (n - 1))) ↦
          canonicalBootstrapBagFamily m B n (n - 1) hk ω b) = (Function.eval b) ∘ Prod.snd := by
        ext ω; simp [canonicalBootstrapBagFamily, hne_n]
      rw [heq, ← Measure.map_map (measurable_pi_apply b) measurable_snd, Measure.map_snd_prod,
        measure_univ, one_smul]
      exact (measurePreserving_eval _ b).map_eq
  exact hasRandTailStability_finiteBootstrapBagging
    P hn hB A (canonicalBootstrapBagFamily m B n) hmeas hindep hlaw hε

/-- Under the canonical product uniform law
`(uniformBootstrapBagsLaw B m n).prod (uniformBootstrapBagsLaw B m (n - 1))` on $B$ i.i.d.
bootstrap bags, combining finite-$B$ bootstrap bagging with `inflatedArgmax` yields randomized
selection stability $\delta$ with
$$\delta = \varepsilon^{-2} \cdot (1 - 1/L)
\left(\frac{1}{n - 1} \cdot \frac{p_{n,m}^{\mathrm{boot}}}{1 - p_{n,m}^{\mathrm{boot}}} +
\frac{16 e^2}{B}\right).$$ -/
theorem hasRandSelectionStability_uniform_inflatedArgmax_finiteBootstrapBagging {𝒳 : Type*}
    {L m B n : ℕ} [NeZero L] (hn : 2 ≤ n) (hB : 0 < B)
    (A : ∀ k : ℕ, (Fin k → 𝒳 × Fin L) → 𝒳 → Convexity.StdSimplex ℝ (Fin L))
    {ε : ℝ} (hε : 0 < ε) :
    HasRandSelectionStability
      ((uniformBootstrapBagsLaw B m n).prod (uniformBootstrapBagsLaw B m (n - 1)))
      (randTwoStageClassifier (fun w ↦ inflatedArgmax ε (simplexToEuclidean w))
        (randFiniteBootstrapLearner A m B (canonicalBootstrapBagFamily m B n)))
      n
      ((ε ^ 2)⁻¹ * (1 - (1 : ℝ) / (L : ℝ)) *
        (((n : ℝ) - 1)⁻¹ *
            (bootstrapInclusionProb n m / (1 - bootstrapInclusionProb n m)) +
          16 * Real.exp 2 / (B : ℝ))) := by
  have : IsProbabilityMeasure (uniformBootstrapBagsLaw B m n) :=
    isProbabilityMeasure_uniformBootstrapBagsLaw B m (by omega)
  have : IsProbabilityMeasure (uniformBootstrapBagsLaw B m (n - 1)) :=
    isProbabilityMeasure_uniformBootstrapBagsLaw B m (by omega)
  exact hasRandSelectionStability_randTwoStageClassifier
    ((uniformBootstrapBagsLaw B m n).prod (uniformBootstrapBagsLaw B m (n - 1)))
    (hasRandTailStability_uniform_finiteBootstrapBagging hn hB A hε)
    (isEpsCompatible_inflatedArgmax hε)

/-- Canonical product-seed bag selector for without-replacement subbagging at sample sizes `n` and
`n - 1`. -/
def canonicalSubbaggingBagFamily (m B n : ℕ) (k : ℕ) (hmk : m ≤ k)
    (ω : (Fin B → (Fin m → Fin n)) × (Fin B → (Fin m → Fin (n - 1)))) :
    Fin B → (Fin m → Fin k) :=
  if hk : k = n then
    hk ▸ ω.1
  else if hk1 : k = n - 1 then
    hk1 ▸ ω.2
  else
    fun _ ↦ Fin.castLE hmk

/-- Under the canonical product uniform law
`(uniformSubbaggingBagsLaw B m n).prod (uniformSubbaggingBagsLaw B m (n - 1))` on $B$ i.i.d.
without-replacement subbagging bags, finite-$B$ subbagging satisfies randomized tail stability
$(\varepsilon, \delta)$ with
$$\delta = \varepsilon^{-2} \cdot (1 - 1/L)
\left(\frac{1}{n - 1} \cdot \frac{p_{n,m}^{\mathrm{sub}}}{1 - p_{n,m}^{\mathrm{sub}}} +
\frac{16 e^2}{B}\right).$$ -/
theorem hasRandTailStability_uniform_finiteSubbagging {𝒳 : Type*}
    {L m B n : ℕ} [NeZero L] (hn : 2 ≤ n) (hmn : m < n) (hB : 0 < B)
    (A : ∀ k : ℕ, (Fin k → 𝒳 × Fin L) → 𝒳 → Convexity.StdSimplex ℝ (Fin L))
    {ε : ℝ} (hε : 0 < ε) :
    HasRandTailStability
      ((uniformSubbaggingBagsLaw B m n).prod (uniformSubbaggingBagsLaw B m (n - 1)))
      (randFiniteSubbaggingLearner A m B (canonicalSubbaggingBagFamily m B n))
      n ε
      ((ε ^ 2)⁻¹ * (1 - (1 : ℝ) / (L : ℝ)) *
        (((n : ℝ) - 1)⁻¹ *
            (subbaggingInclusionProb n m / (1 - subbaggingInclusionProb n m)) +
          16 * Real.exp 2 / (B : ℝ))) := by
  have hmn1 : m ≤ n - 1 := Nat.le_pred_of_lt hmn
  have : IsProbabilityMeasure (uniformOn {r : Fin m → Fin n | Function.Injective r}) :=
    isProbabilityMeasure_uniformOn_injective hmn.le
  have : IsProbabilityMeasure (uniformOn {r : Fin m → Fin (n - 1) | Function.Injective r}) :=
    isProbabilityMeasure_uniformOn_injective hmn1
  have : IsProbabilityMeasure (uniformSubbaggingBagsLaw B m n) :=
    isProbabilityMeasure_uniformSubbaggingBagsLaw B hmn.le
  have : IsProbabilityMeasure (uniformSubbaggingBagsLaw B m (n - 1)) :=
    isProbabilityMeasure_uniformSubbaggingBagsLaw B hmn1
  let P := (uniformSubbaggingBagsLaw B m n).prod (uniformSubbaggingBagsLaw B m (n - 1))
  have hmeas : ∀ (k : ℕ) (hk : m ≤ k), k = n ∨ k = n - 1 → ∀ b : Fin B,
      Measurable fun ω ↦ canonicalSubbaggingBagFamily m B n k hk ω b := by
    intro k hk hk_cases b
    rcases hk_cases with rfl | rfl
    · have heq : (fun ω : (Fin B → (Fin m → Fin k)) × (Fin B → (Fin m → Fin (k - 1))) ↦
          canonicalSubbaggingBagFamily m B k k hk ω b) = fun ω ↦ ω.1 b := by
        ext ω; simp [canonicalSubbaggingBagFamily]
      rw [heq]
      exact (measurable_pi_apply b).comp measurable_fst
    · have hne : n - 1 ≠ n := by omega
      have heq : (fun ω : (Fin B → (Fin m → Fin n)) × (Fin B → (Fin m → Fin (n - 1))) ↦
          canonicalSubbaggingBagFamily m B n (n - 1) hk ω b) = fun ω ↦ ω.2 b := by
        ext ω; simp [canonicalSubbaggingBagFamily, hne]
      rw [heq]
      exact (measurable_pi_apply b).comp measurable_snd
  have hindep : ∀ (k : ℕ) (hk : m ≤ k), k = n ∨ k = n - 1 → Pairwise fun b₁ b₂ : Fin B ↦
      (fun ω ↦ canonicalSubbaggingBagFamily m B n k hk ω b₁) ⟂ᵢ[P]
        (fun ω ↦ canonicalSubbaggingBagFamily m B n k hk ω b₂) := by
    intro k hk hk_cases b₁ b₂ hne
    rcases hk_cases with rfl | rfl
    · have heq1 : (fun ω : (Fin B → (Fin m → Fin k)) × (Fin B → (Fin m → Fin (k - 1))) ↦
          canonicalSubbaggingBagFamily m B k k hk ω b₁) = fun ω ↦ ω.1 b₁ := by
        ext ω; simp [canonicalSubbaggingBagFamily]
      have heq2 : (fun ω : (Fin B → (Fin m → Fin k)) × (Fin B → (Fin m → Fin (k - 1))) ↦
          canonicalSubbaggingBagFamily m B k k hk ω b₂) = fun ω ↦ ω.1 b₂ := by
        ext ω; simp [canonicalSubbaggingBagFamily]
      rw [heq1, heq2]
      exact indepFun_pi_fst
        (fun _ : Fin B ↦ uniformOn {r : Fin m → Fin k | Function.Injective r})
        (uniformSubbaggingBagsLaw B m (k - 1)) hne
    · have hne_n : n - 1 ≠ n := by omega
      have heq1 : (fun ω : (Fin B → (Fin m → Fin n)) × (Fin B → (Fin m → Fin (n - 1))) ↦
          canonicalSubbaggingBagFamily m B n (n - 1) hk ω b₁) = fun ω ↦ ω.2 b₁ := by
        ext ω; simp [canonicalSubbaggingBagFamily, hne_n]
      have heq2 : (fun ω : (Fin B → (Fin m → Fin n)) × (Fin B → (Fin m → Fin (n - 1))) ↦
          canonicalSubbaggingBagFamily m B n (n - 1) hk ω b₂) = fun ω ↦ ω.2 b₂ := by
        ext ω; simp [canonicalSubbaggingBagFamily, hne_n]
      rw [heq1, heq2]
      exact indepFun_pi_snd (uniformSubbaggingBagsLaw B m n)
        (fun _ : Fin B ↦ uniformOn {r : Fin m → Fin (n - 1) | Function.Injective r}) hne
  have hlaw : ∀ (k : ℕ) (hk : m ≤ k), k = n ∨ k = n - 1 → ∀ b : Fin B,
      P.map (fun ω ↦ canonicalSubbaggingBagFamily m B n k hk ω b) =
        uniformOn {r : Fin m → Fin k | Function.Injective r} := by
    intro k hk hk_cases b
    rcases hk_cases with rfl | rfl
    · have : IsProbabilityMeasure (uniformOn {r : Fin m → Fin k | Function.Injective r}) :=
        isProbabilityMeasure_uniformOn_injective hk
      have heq : (fun ω : (Fin B → (Fin m → Fin k)) × (Fin B → (Fin m → Fin (k - 1))) ↦
          canonicalSubbaggingBagFamily m B k k hk ω b) = (Function.eval b) ∘ Prod.fst := by
        ext ω; simp [canonicalSubbaggingBagFamily]
      rw [heq, ← Measure.map_map (measurable_pi_apply b) measurable_fst, Measure.map_fst_prod,
        measure_univ, one_smul]
      exact (measurePreserving_eval _ b).map_eq
    · have : IsProbabilityMeasure (uniformOn {r : Fin m → Fin (n - 1) | Function.Injective r}) :=
        isProbabilityMeasure_uniformOn_injective hk
      have hne_n : n - 1 ≠ n := by omega
      have heq : (fun ω : (Fin B → (Fin m → Fin n)) × (Fin B → (Fin m → Fin (n - 1))) ↦
          canonicalSubbaggingBagFamily m B n (n - 1) hk ω b) = (Function.eval b) ∘ Prod.snd := by
        ext ω; simp [canonicalSubbaggingBagFamily, hne_n]
      rw [heq, ← Measure.map_map (measurable_pi_apply b) measurable_snd, Measure.map_snd_prod,
        measure_univ, one_smul]
      exact (measurePreserving_eval _ b).map_eq
  exact hasRandTailStability_finiteSubbagging
    P hn hmn hB A (canonicalSubbaggingBagFamily m B n) hmeas hindep hlaw hε

/-- Under the canonical product uniform law
`(uniformSubbaggingBagsLaw B m n).prod (uniformSubbaggingBagsLaw B m (n - 1))` on $B$ i.i.d.
without-replacement subbagging bags, combining finite-$B$ subbagging with `inflatedArgmax` yields
randomized selection stability $\delta$ with
$$\delta = \varepsilon^{-2} \cdot (1 - 1/L)
\left(\frac{1}{n - 1} \cdot \frac{p_{n,m}^{\mathrm{sub}}}{1 - p_{n,m}^{\mathrm{sub}}} +
\frac{16 e^2}{B}\right).$$ -/
theorem hasRandSelectionStability_uniform_inflatedArgmax_finiteSubbagging {𝒳 : Type*}
    {L m B n : ℕ} [NeZero L] (hn : 2 ≤ n) (hmn : m < n) (hB : 0 < B)
    (A : ∀ k : ℕ, (Fin k → 𝒳 × Fin L) → 𝒳 → Convexity.StdSimplex ℝ (Fin L))
    {ε : ℝ} (hε : 0 < ε) :
    HasRandSelectionStability
      ((uniformSubbaggingBagsLaw B m n).prod (uniformSubbaggingBagsLaw B m (n - 1)))
      (randTwoStageClassifier (fun w ↦ inflatedArgmax ε (simplexToEuclidean w))
        (randFiniteSubbaggingLearner A m B (canonicalSubbaggingBagFamily m B n)))
      n
      ((ε ^ 2)⁻¹ * (1 - (1 : ℝ) / (L : ℝ)) *
        (((n : ℝ) - 1)⁻¹ *
            (subbaggingInclusionProb n m / (1 - subbaggingInclusionProb n m)) +
          16 * Real.exp 2 / (B : ℝ))) := by
  have : IsProbabilityMeasure (uniformSubbaggingBagsLaw B m n) :=
    isProbabilityMeasure_uniformSubbaggingBagsLaw B hmn.le
  have : IsProbabilityMeasure (uniformSubbaggingBagsLaw B m (n - 1)) :=
    isProbabilityMeasure_uniformSubbaggingBagsLaw B (Nat.le_pred_of_lt hmn)
  exact hasRandSelectionStability_randTwoStageClassifier
    ((uniformSubbaggingBagsLaw B m n).prod (uniformSubbaggingBagsLaw B m (n - 1)))
    (hasRandTailStability_uniform_finiteSubbagging hn hmn hB A hε)
    (isEpsCompatible_inflatedArgmax hε)

end FiniteBBagging

/-! ### Non-degenerate intended-domain joint satisfiability witnesses -/

section NonVacuityWitnesses

/-- Concrete multiclass base learning algorithm returning the empirical class-frequency vector in
$\Delta_{L-1}$ (averaging one-hot simplex vertices `Convexity.StdSimplex.single y_r`). -/
noncomputable def empiricalFreqLearner {𝒳 : Type*} {L : ℕ} [NeZero L]
    (k : ℕ) (D : Fin k → 𝒳 × Fin L) (_x : 𝒳) : Convexity.StdSimplex ℝ (Fin L) :=
  if hk : 0 < k then
    let _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    simplexAverage fun r : Fin k ↦ Convexity.StdSimplex.single (D r).2
  else
    Convexity.StdSimplex.single 0

/-- Feature- and dataset-dependent multiclass base learning algorithm on
`EuclideanSpace ℝ (Fin 2)`: returns the empirical class-frequency vector on the half-space
`0 ≤ x 0` and swaps classes `0` and `1` on `x 0 < 0` when `2 ≤ L`. -/
noncomputable def featureAwareFreqLearner {L : ℕ} [NeZero L]
    (k : ℕ) (D : Fin k → EuclideanSpace ℝ (Fin 2) × Fin L) (x : EuclideanSpace ℝ (Fin 2)) :
    Convexity.StdSimplex ℝ (Fin L) :=
  let w := empiricalFreqLearner k D x
  if hL : 2 ≤ L then
    if 0 ≤ x 0 then
      w
    else
      permuteSimplex (Equiv.swap ⟨0, by omega⟩ ⟨1, hL⟩) w
  else
    w

/-- `featureAwareFreqLearner` is genuinely dataset-dependent on `EuclideanSpace ℝ (Fin 2)`: for
$L = 3$ classes and $k = 2$ training samples, pure-class-0 and pure-class-1 datasets yield distinct
simplex predictions at test point `0`. -/
theorem featureAwareFreqLearner_nonconst_dataset :
    let D₀ : Fin 2 → EuclideanSpace ℝ (Fin 2) × Fin 3 := fun _ ↦ (0, 0)
    let D₁ : Fin 2 → EuclideanSpace ℝ (Fin 2) × Fin 3 := fun _ ↦ (0, 1)
    featureAwareFreqLearner (L := 3) 2 D₀ 0 ≠ featureAwareFreqLearner (L := 3) 2 D₁ 0 := by
  intro D₀ D₁ h
  have h0 : simplexToEuclidean (featureAwareFreqLearner (L := 3) 2 D₀ 0) 0 =
      simplexToEuclidean (featureAwareFreqLearner (L := 3) 2 D₁ 0) 0 :=
    congrArg (fun w ↦ simplexToEuclidean w 0) h
  dsimp only [D₀, D₁, featureAwareFreqLearner, empiricalFreqLearner] at h0
  simp only [Nat.reduceLeDiff, ↓reduceDIte, PiLp.zero_apply, le_refl, ↓reduceIte,
    Nat.ofNat_pos, simplexToEuclidean_simplexAverage, Fintype.card_fin, Fin.sum_univ_two,
    PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, simplexToEuclidean_apply,
    Convexity.StdSimplex.weights_single, Finsupp.single_apply, Fin.isValue, one_ne_zero] at h0
  norm_num at h0

/-- `featureAwareFreqLearner` is genuinely feature-dependent on `EuclideanSpace ℝ (Fin 2)`: for
$L = 3$ classes and a pure-class-0 dataset of size $k = 2$, test points `(1, 0)` and `(-1, 0)`
yield distinct simplex predictions. -/
theorem featureAwareFreqLearner_nonconst_feature :
    let D₀ : Fin 2 → EuclideanSpace ℝ (Fin 2) × Fin 3 := fun _ ↦ (0, 0)
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let x₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 0]
    featureAwareFreqLearner (L := 3) 2 D₀ x₀ ≠ featureAwareFreqLearner (L := 3) 2 D₀ x₁ := by
  intro D₀ x₀ x₁ h
  have h0 : (featureAwareFreqLearner (L := 3) 2 D₀ x₀).weights 0 =
      (featureAwareFreqLearner (L := 3) 2 D₀ x₁).weights 0 :=
    congrArg (fun w ↦ w.weights 0) h
  have hx₀ : 0 ≤ x₀ 0 := by simp [x₀]
  have hx₁ : ¬ (0 ≤ x₁ 0) := by simp [x₁]
  simp only [featureAwareFreqLearner, Nat.reduceLeDiff, ↓reduceDIte, hx₀, hx₁, ↓reduceIte,
    permuteSimplex_apply] at h0
  have hswap : (Equiv.swap (⟨0, by decide⟩ : Fin 3) ⟨1, by decide⟩) 0 = 1 := by decide
  rw [hswap] at h0
  have hw0 : (empiricalFreqLearner (L := 3) 2 D₀ x₀).weights 0 =
      simplexToEuclidean (empiricalFreqLearner (L := 3) 2 D₀ x₀) 0 := rfl
  have hw1 : (empiricalFreqLearner (L := 3) 2 D₀ x₁).weights 1 =
      simplexToEuclidean (empiricalFreqLearner (L := 3) 2 D₀ x₁) 1 := rfl
  rw [hw0, hw1] at h0
  dsimp only [D₀, empiricalFreqLearner] at h0
  simp only [Nat.ofNat_pos, ↓reduceDIte, simplexToEuclidean_simplexAverage, Fintype.card_fin,
    Fin.sum_univ_two, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, simplexToEuclidean_apply,
    Convexity.StdSimplex.weights_single, Finsupp.single_apply, Fin.isValue, zero_ne_one,
    ↓reduceIte] at h0
  norm_num at h0

/-- For $L = 3$ classes, sample size $n = 4$, bag size $m = 2$, $B = 10$ Monte Carlo bags, margin
$\varepsilon = 1/2$, and the feature- and dataset-dependent base learner `featureAwareFreqLearner`
on `EuclideanSpace ℝ (Fin 2)`, all hypotheses of the derandomized and finite-$B$ bootstrap bagging
and subbagging stability theorems hold jointly with nontrivial stability bounds
$\delta_{\mathrm{boot}} = 56/81 < 1$ and $\delta_{\mathrm{sub}} = 8/9 < 1$. -/
theorem exists_joint_witness_main_bagging_theorems :
    ∃ (L n m B : ℕ) (_ : NeZero L) (ε : ℝ)
      (A : ∀ k : ℕ, (Fin k → EuclideanSpace ℝ (Fin 2) × Fin L) → EuclideanSpace ℝ (Fin 2) →
        Convexity.StdSimplex ℝ (Fin L)),
      2 ≤ n ∧ m < n ∧ 0 < B ∧ 0 < ε ∧
      (∃ (D₀ D₁ : Fin 2 → EuclideanSpace ℝ (Fin 2) × Fin L) (x : EuclideanSpace ℝ (Fin 2)),
        A 2 D₀ x ≠ A 2 D₁ x) ∧
      (∃ (D : Fin 2 → EuclideanSpace ℝ (Fin 2) × Fin L) (x₀ x₁ : EuclideanSpace ℝ (Fin 2)),
        A 2 D x₀ ≠ A 2 D x₁) ∧
      HasSelectionStability
        (twoStageClassifier (fun w ↦ inflatedArgmax ε (simplexToEuclidean w))
          (bootstrapBagging A m))
        n ((56 : ℝ) / 81) ∧
      HasSelectionStability
        (twoStageClassifier (fun w ↦ inflatedArgmax ε (simplexToEuclidean w))
          (subbagging A m))
        n ((8 : ℝ) / 9) ∧
      HasRandSelectionStability
        ((uniformBootstrapBagsLaw B m n).prod (uniformBootstrapBagsLaw B m (n - 1)))
        (randTwoStageClassifier (fun w ↦ inflatedArgmax ε (simplexToEuclidean w))
          (randFiniteBootstrapLearner A m B (canonicalBootstrapBagFamily m B n)))
        n
        ((ε ^ 2)⁻¹ * (1 - (1 : ℝ) / (L : ℝ)) *
          (((n : ℝ) - 1)⁻¹ *
              (bootstrapInclusionProb n m / (1 - bootstrapInclusionProb n m)) +
            16 * Real.exp 2 / (B : ℝ))) ∧
      HasRandSelectionStability
        ((uniformSubbaggingBagsLaw B m n).prod (uniformSubbaggingBagsLaw B m (n - 1)))
        (randTwoStageClassifier (fun w ↦ inflatedArgmax ε (simplexToEuclidean w))
          (randFiniteSubbaggingLearner A m B (canonicalSubbaggingBagFamily m B n)))
        n
        ((ε ^ 2)⁻¹ * (1 - (1 : ℝ) / (L : ℝ)) *
          (((n : ℝ) - 1)⁻¹ *
              (subbaggingInclusionProb n m / (1 - subbaggingInclusionProb n m)) +
            16 * Real.exp 2 / (B : ℝ))) := by
  refine ⟨3, 4, 2, 10, inferInstance, 1 / 2, featureAwareFreqLearner,
    by decide, by decide, by decide, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨fun _ ↦ (0, 0), fun _ ↦ (0, 1), 0, featureAwareFreqLearner_nonconst_dataset⟩
  · exact ⟨fun _ ↦ (0, 0), WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![-1, 0],
      featureAwareFreqLearner_nonconst_feature⟩
  · have hthm := hasSelectionStability_inflatedArgmax_bootstrapBagging (m := 2)
      (by decide : 2 ≤ 4) (featureAwareFreqLearner (L := 3))
      (by norm_num : (0 : ℝ) < 1 / 2)
    have hval : (((1 / 2 : ℝ) ^ 2)⁻¹ * ((1 - (1 : ℝ) / ((3 : ℕ) : ℝ)) / (((4 : ℕ) : ℝ) - 1)) *
        (bootstrapInclusionProb 4 2 / (1 - bootstrapInclusionProb 4 2))) = (56 : ℝ) / 81 := by
      rw [bootstrapInclusionProb_def]
      norm_num
    rwa [hval] at hthm
  · have hthm := hasSelectionStability_inflatedArgmax_subbagging
      (by decide : 2 ≤ 4) (by decide : 2 < 4) (featureAwareFreqLearner (L := 3))
      (by norm_num : (0 : ℝ) < 1 / 2)
    have hval : (((1 / 2 : ℝ) ^ 2)⁻¹ * ((1 - (1 : ℝ) / ((3 : ℕ) : ℝ)) / (((4 : ℕ) : ℝ) - 1)) *
        (subbaggingInclusionProb 4 2 / (1 - subbaggingInclusionProb 4 2))) = (8 : ℝ) / 9 := by
      rw [subbaggingInclusionProb_def]
      norm_num
    rwa [hval] at hthm
  · exact hasRandSelectionStability_uniform_inflatedArgmax_finiteBootstrapBagging
      (by decide : 2 ≤ 4) (by decide : 0 < 10)
      (featureAwareFreqLearner (L := 3)) (by norm_num : (0 : ℝ) < 1 / 2)
  · exact hasRandSelectionStability_uniform_inflatedArgmax_finiteSubbagging
      (by decide : 2 ≤ 4) (by decide : 2 < 4) (by decide : 0 < 10)
      (featureAwareFreqLearner (L := 3)) (by norm_num : (0 : ℝ) < 1 / 2)

end NonVacuityWitnesses

end Papers.arxiv_2405_14064
