module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Bate, "Qualitative Lipschitz to
   bi-Lipschitz decomposition", arXiv:2404.01310, https://arxiv.org/abs/2404.01310. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.MetricSpace.BiLipschitz
public import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# Hausdorff Densities, David Condition, and Bi-Lipschitz Maps

Core definitions and foundational API for David Bate's qualitative Lipschitz-to-bi-Lipschitz
decomposition (`arXiv:2404.01310`), formalized under standard Lean axioms:

1. **Hausdorff densities**: the $s$-dimensional upper and lower Hausdorff densities
   $\Theta^{*,s}(S, x) = \limsup_{r \to 0^+} \mathcal{H}^s(B(x, r) \cap S) / (2r)^s$ and
   $\Theta_*^s(S, x) = \liminf_{r \to 0^+} \mathcal{H}^s(B(x, r) \cap S) / (2r)^s$ on metric
   Borel spaces, with empty-set evaluation, monotonicity, the inequality $\Theta_*^s \le
   \Theta^{*,s}$, and vanishing from closed-ball density convergence.
2. **David condition**: the quantitative scale-localized covering condition $D(\lambda, \kappa,
   \xi)$ for a map $f : X \to Y$ on $S \subseteq V \subseteq X$, together with subset
   monotonicity.
3. **Unbundled bi-Lipschitz predicates**: `IsBiLipschitzOn f S` and `IsBiLipschitz f`,
   including `Set.univ` reduction, injectivity, subset monotonicity, closure extension under
   continuity, and characterization on metric spaces via injectivity and Lipschitz continuity of
   both `f` and `Function.invFunOn f S`.

## Main declarations

- `Papers.arxiv_2404_01310.upperHausdorffDensity`,
  `Papers.arxiv_2404_01310.lowerHausdorffDensity`,
  `Papers.arxiv_2404_01310.upperHausdorffDensity_def`,
  `Papers.arxiv_2404_01310.lowerHausdorffDensity_def`,
  `Papers.arxiv_2404_01310.upperHausdorffDensity_empty`,
  `Papers.arxiv_2404_01310.lowerHausdorffDensity_empty`,
  `Papers.arxiv_2404_01310.upperHausdorffDensity_mono`,
  `Papers.arxiv_2404_01310.lowerHausdorffDensity_mono`,
  `Papers.arxiv_2404_01310.lowerHausdorffDensity_le_upperHausdorffDensity`,
  `Papers.arxiv_2404_01310.upperHausdorffDensity_eq_zero_of_tendsto_closedBall`.
- `Papers.arxiv_2404_01310.DavidCondition`,
  `Papers.arxiv_2404_01310.davidCondition_def`,
  `Papers.arxiv_2404_01310.davidCondition_iff`,
  `Papers.arxiv_2404_01310.DavidCondition.mono`.
- `Papers.arxiv_2404_01310.IsBiLipschitzOn`,
  `Papers.arxiv_2404_01310.IsBiLipschitz`,
  `Papers.arxiv_2404_01310.isBiLipschitzOn_def`,
  `Papers.arxiv_2404_01310.isBiLipschitzOn_iff`,
  `Papers.arxiv_2404_01310.isBiLipschitz_def`,
  `Papers.arxiv_2404_01310.isBiLipschitz_iff`,
  `Papers.arxiv_2404_01310.isBiLipschitzOn_univ`,
  `Papers.arxiv_2404_01310.IsBiLipschitzOn.injOn`,
  `Papers.arxiv_2404_01310.IsBiLipschitzOn.mono`,
  `Papers.arxiv_2404_01310.IsBiLipschitzOn.closure`,
  `Papers.arxiv_2404_01310.isBiLipschitzOn_iff_exists_inverse_lipschitz`.

## Source correspondence

- David Bate, *Qualitative Lipschitz to bi-Lipschitz decomposition*, `arXiv:2404.01310`:
  preliminary definitions of bi-Lipschitz maps, upper and lower $s$-dimensional Hausdorff
  densities $\Theta^{*,s}(S, x)$ and $\Theta_*^s(S, x)$, and the scale-localized David condition
  $D(\lambda, \kappa, \xi)$ on a subset $S \subseteq V$.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2404_01310

/-! ### Hausdorff Densities -/

section HausdorffDensity

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- The $s$-dimensional upper Hausdorff density of a subset `S : Set X` at `x : X`:
$\Theta^{*,s}(S, x) = \limsup_{r \to 0^+} \mathcal{H}^s(B(x, r) \cap S) / (2r)^s$. -/
noncomputable def upperHausdorffDensity (s : ℝ) (S : Set X) (x : X) : ℝ≥0∞ :=
  limsup (fun r : ℝ ↦ μH[s] (Metric.ball x r ∩ S) / ENNReal.ofReal (2 * r) ^ s) (𝓝[>] 0)

/-- The $s$-dimensional lower Hausdorff density of a subset `S : Set X` at `x : X`:
$\Theta_*^s(S, x) = \liminf_{r \to 0^+} \mathcal{H}^s(B(x, r) \cap S) / (2r)^s$. -/
noncomputable def lowerHausdorffDensity (s : ℝ) (S : Set X) (x : X) : ℝ≥0∞ :=
  liminf (fun r : ℝ ↦ μH[s] (Metric.ball x r ∩ S) / ENNReal.ofReal (2 * r) ^ s) (𝓝[>] 0)

/-- Definitional unfolding of `upperHausdorffDensity`. -/
theorem upperHausdorffDensity_def (s : ℝ) (S : Set X) (x : X) :
    upperHausdorffDensity s S x =
      limsup (fun r : ℝ ↦ μH[s] (Metric.ball x r ∩ S) / ENNReal.ofReal (2 * r) ^ s)
        (𝓝[>] 0) :=
  rfl

/-- Definitional unfolding of `lowerHausdorffDensity`. -/
theorem lowerHausdorffDensity_def (s : ℝ) (S : Set X) (x : X) :
    lowerHausdorffDensity s S x =
      liminf (fun r : ℝ ↦ μH[s] (Metric.ball x r ∩ S) / ENNReal.ofReal (2 * r) ^ s)
        (𝓝[>] 0) :=
  rfl

/-- The $s$-dimensional upper Hausdorff density of the empty set is `0` at every point. -/
@[simp, grind =]
theorem upperHausdorffDensity_empty (s : ℝ) (x : X) :
    upperHausdorffDensity s (∅ : Set X) x = 0 := by
  simp [upperHausdorffDensity_def]

/-- The $s$-dimensional lower Hausdorff density of the empty set is `0` at every point. -/
@[simp, grind =]
theorem lowerHausdorffDensity_empty (s : ℝ) (x : X) :
    lowerHausdorffDensity s (∅ : Set X) x = 0 := by
  simp [lowerHausdorffDensity_def]

/-- Subset monotonicity of `upperHausdorffDensity`: if `S ⊆ T`, then
`upperHausdorffDensity s S x ≤ upperHausdorffDensity s T x`. -/
@[gcongr]
theorem upperHausdorffDensity_mono {s : ℝ} {S T : Set X} (hST : S ⊆ T) {x : X} :
    upperHausdorffDensity s S x ≤ upperHausdorffDensity s T x :=
  limsup_le_limsup
    (Eventually.of_forall fun _ ↦
      ENNReal.div_le_div_right (measure_mono (inter_subset_inter_right _ hST)) _)

/-- Subset monotonicity of `lowerHausdorffDensity`: if `S ⊆ T`, then
`lowerHausdorffDensity s S x ≤ lowerHausdorffDensity s T x`. -/
@[gcongr]
theorem lowerHausdorffDensity_mono {s : ℝ} {S T : Set X} (hST : S ⊆ T) {x : X} :
    lowerHausdorffDensity s S x ≤ lowerHausdorffDensity s T x :=
  liminf_le_liminf
    (Eventually.of_forall fun _ ↦
      ENNReal.div_le_div_right (measure_mono (inter_subset_inter_right _ hST)) _)

/-- The $s$-dimensional lower Hausdorff density never exceeds the upper Hausdorff density. -/
theorem lowerHausdorffDensity_le_upperHausdorffDensity (s : ℝ) (S : Set X) (x : X) :
    lowerHausdorffDensity s S x ≤ upperHausdorffDensity s S x :=
  liminf_le_limsup

/-- If the closed-ball Hausdorff density quotient of `S` at `x` tends to `0` as `r → 0⁺`, then
`upperHausdorffDensity s S x = 0`. -/
theorem upperHausdorffDensity_eq_zero_of_tendsto_closedBall {s : ℝ} {S : Set X} {x : X}
    (htend : Tendsto
      (fun r : ℝ ↦ μH[s] (S ∩ Metric.closedBall x r) / ENNReal.ofReal (2 * r) ^ s)
      (𝓝[>] 0) (𝓝 0)) :
    upperHausdorffDensity s S x = 0 := by
  rw [upperHausdorffDensity_def]
  refine Tendsto.limsup_eq
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend (fun _ ↦ zero_le)
      fun r ↦ ENNReal.div_le_div_right (measure_mono (inter_comm (Metric.closedBall x r) S ▸
        inter_subset_inter_left S Metric.ball_subset_closedBall)) _)

end HausdorffDensity

/-! ### The David Condition -/

section DavidCondition

/-- David's quantitative non-degenerate covering condition $D(\lambda, \kappa, \xi)$ at dimension
`s` for `f : X → Y` on `S ⊆ V`: `0 < kap < lam ≤ 1`, `0 < xi < 1`, `S ⊆ V`, and for all `x ∈ S`
and `0 < r` with `ENNReal.ofReal r < Metric.ediam S`, the complement of `f '' (V ∩ B(x, r))`
inside `B(f x, lam * r)` has $\mathcal{H}^s$-measure strictly less than
`(1 / 2) * ENNReal.ofReal xi * μH[s] (B(f x, kap * r))`. -/
def DavidCondition {X Y : Type*} [PseudoMetricSpace X] [MetricSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] (s lam kap xi : ℝ) (f : X → Y) (V S : Set X) : Prop :=
  0 < kap ∧ kap < lam ∧ lam ≤ 1 ∧ 0 < xi ∧ xi < 1 ∧ S ⊆ V ∧
    ∀ x ∈ S, ∀ r : ℝ, 0 < r → ENNReal.ofReal r < Metric.ediam S →
      μH[s] (Metric.ball (f x) (lam * r) \ f '' (V ∩ Metric.ball x r)) <
        (1 / 2 : ℝ≥0∞) * ENNReal.ofReal xi * μH[s] (Metric.ball (f x) (kap * r))

/-- Definitional unfolding of `DavidCondition`. -/
theorem davidCondition_def {X Y : Type*} [PseudoMetricSpace X] [MetricSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] (s lam kap xi : ℝ) (f : X → Y) (V S : Set X) :
    DavidCondition s lam kap xi f V S =
      (0 < kap ∧ kap < lam ∧ lam ≤ 1 ∧ 0 < xi ∧ xi < 1 ∧ S ⊆ V ∧
        ∀ x ∈ S, ∀ r : ℝ, 0 < r → ENNReal.ofReal r < Metric.ediam S →
          μH[s] (Metric.ball (f x) (lam * r) \ f '' (V ∩ Metric.ball x r)) <
            (1 / 2 : ℝ≥0∞) * ENNReal.ofReal xi * μH[s] (Metric.ball (f x) (kap * r))) :=
  rfl

/-- Characterization of `DavidCondition` in simplified normal form. -/
@[simp, grind =]
theorem davidCondition_iff {X Y : Type*} [PseudoMetricSpace X] [MetricSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] (s lam kap xi : ℝ) (f : X → Y) (V S : Set X) :
    DavidCondition s lam kap xi f V S ↔
      0 < kap ∧ kap < lam ∧ lam ≤ 1 ∧ 0 < xi ∧ xi < 1 ∧ S ⊆ V ∧
        ∀ x ∈ S, ∀ r : ℝ, 0 < r → ENNReal.ofReal r < Metric.ediam S →
          μH[s] (Metric.ball (f x) (lam * r) \ f '' (V ∩ Metric.ball x r)) <
            (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal xi * μH[s] (Metric.ball (f x) (kap * r)) := by
  simp [DavidCondition]

/-- Subset monotonicity of `DavidCondition` in the target subset `S`: if `f` satisfies
`DavidCondition s lam kap xi f V T` and `S ⊆ T`, then `f` satisfies
`DavidCondition s lam kap xi f V S`. -/
theorem DavidCondition.mono {X Y : Type*} [PseudoMetricSpace X] [MetricSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] {s lam kap xi : ℝ} {f : X → Y} {V S T : Set X}
    (h : DavidCondition s lam kap xi f V T) (hST : S ⊆ T) :
    DavidCondition s lam kap xi f V S := by
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, hST.trans h.2.2.2.2.2.1,
    fun x hx r hr hrd ↦ ?_⟩
  exact h.2.2.2.2.2.2 x (hST hx) r hr (hrd.trans_le (Metric.ediam_mono hST))

end DavidCondition

/-! ### Unbundled Bi-Lipschitz Predicates -/

section BiLipschitz

/-- A map `f : X → Y` between extended pseudometric spaces is bi-Lipschitz on `S : Set X` if
there exist constants `K₁ K₂ : ℝ≥0` such that `BiLipschitzOnWith K₁ K₂ f S`. -/
def IsBiLipschitzOn {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    (f : X → Y) (S : Set X) : Prop :=
  ∃ K₁ K₂ : ℝ≥0, BiLipschitzOnWith K₁ K₂ f S

/-- A map `f : X → Y` between extended pseudometric spaces is globally bi-Lipschitz if there
exist constants `K₁ K₂ : ℝ≥0` such that `BiLipschitzWith K₁ K₂ f`. -/
def IsBiLipschitz {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    (f : X → Y) : Prop :=
  ∃ K₁ K₂ : ℝ≥0, BiLipschitzWith K₁ K₂ f

/-- Definitional unfolding of `IsBiLipschitzOn`. -/
theorem isBiLipschitzOn_def {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    (f : X → Y) (S : Set X) :
    IsBiLipschitzOn f S = ∃ K₁ K₂ : ℝ≥0, BiLipschitzOnWith K₁ K₂ f S :=
  rfl

/-- Existential characterization of `IsBiLipschitzOn`. -/
@[simp, grind =]
theorem isBiLipschitzOn_iff {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    (f : X → Y) (S : Set X) :
    IsBiLipschitzOn f S ↔ ∃ K₁ K₂ : ℝ≥0, BiLipschitzOnWith K₁ K₂ f S :=
  Iff.rfl

/-- Definitional unfolding of `IsBiLipschitz`. -/
theorem isBiLipschitz_def {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    (f : X → Y) :
    IsBiLipschitz f = ∃ K₁ K₂ : ℝ≥0, BiLipschitzWith K₁ K₂ f :=
  rfl

/-- Characterization of `IsBiLipschitz` via existence of antilipschitz and Lipschitz constants. -/
@[simp, grind =]
theorem isBiLipschitz_iff {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    (f : X → Y) :
    IsBiLipschitz f ↔
      (∃ K₁ : ℝ≥0, AntilipschitzWith K₁ f) ∧ ∃ K₂ : ℝ≥0, LipschitzWith K₂ f := by
  simp [IsBiLipschitz]

/-- A map is bi-Lipschitz on `Set.univ` if and only if it is globally bi-Lipschitz. -/
@[grind =]
theorem isBiLipschitzOn_univ {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    (f : X → Y) :
    IsBiLipschitzOn f Set.univ ↔ IsBiLipschitz f := by
  simp [IsBiLipschitzOn, IsBiLipschitz]

/-- Any map from an extended metric space that is bi-Lipschitz on `S` is injective on `S`. -/
theorem IsBiLipschitzOn.injOn {X Y : Type*} [EMetricSpace X] [PseudoEMetricSpace Y]
    {f : X → Y} {S : Set X} (hf : IsBiLipschitzOn f S) : S.InjOn f := by
  obtain ⟨_, _, hK⟩ := hf
  exact hK.injOn

/-- Subset monotonicity of `IsBiLipschitzOn`: if `f` is bi-Lipschitz on `T` and `S ⊆ T`, then
`f` is bi-Lipschitz on `S`. -/
@[gcongr]
protected theorem IsBiLipschitzOn.mono {X Y : Type*} [PseudoEMetricSpace X]
    [PseudoEMetricSpace Y] {f : X → Y} {S T : Set X} (hf : IsBiLipschitzOn f T) (hST : S ⊆ T) :
    IsBiLipschitzOn f S := by
  obtain ⟨K₁, K₂, hK⟩ := hf
  exact ⟨K₁, K₂, hK.mono hST⟩

/-- Closure extension for `IsBiLipschitzOn`: if `f` is bi-Lipschitz on `S` and continuous on
`closure S`, then `f` is bi-Lipschitz on `closure S`. -/
protected theorem IsBiLipschitzOn.closure {X Y : Type*} [PseudoEMetricSpace X]
    [PseudoEMetricSpace Y] {f : X → Y} {S : Set X} (hf : IsBiLipschitzOn f S)
    (hcont : ContinuousOn f (closure S)) : IsBiLipschitzOn f (closure S) := by
  obtain ⟨K₁, K₂, hK⟩ := hf
  exact ⟨K₁, K₂, hK.closure hcont⟩

/-- Characterization of `IsBiLipschitzOn f S` on metric spaces via injectivity on `S`, Lipschitz
continuity on `S`, and Lipschitz continuity of the inverse `Function.invFunOn f S` on
`f '' S`. -/
theorem isBiLipschitzOn_iff_exists_inverse_lipschitz {X Y : Type*} [MetricSpace X]
    [MetricSpace Y] [Nonempty X] (f : X → Y) (S : Set X) :
    IsBiLipschitzOn f S ↔
      S.InjOn f ∧ (∃ K₂ : ℝ≥0, LipschitzOnWith K₂ f S) ∧
        (∃ K₁ : ℝ≥0, LipschitzOnWith K₁ (Function.invFunOn f S) (f '' S)) := by
  refine ⟨fun hf ↦ ?_, fun ⟨hinj, ⟨K₂, hK₂⟩, ⟨K₁, hK₁⟩⟩ ↦ ?_⟩
  · have hinj : S.InjOn f := hf.injOn
    obtain ⟨K₁, K₂, hanti, hlip⟩ := hf
    refine ⟨hinj, ⟨K₂, hlip⟩, ⟨K₁, fun y₁ hy₁ y₂ hy₂ ↦ ?_⟩⟩
    obtain ⟨x₁, hx₁, rfl⟩ := hy₁
    obtain ⟨x₂, hx₂, rfl⟩ := hy₂
    rw [hinj.leftInvOn_invFunOn hx₁, hinj.leftInvOn_invFunOn hx₂]
    exact hanti hx₁ hx₂
  · refine ⟨K₁, K₂, fun x₁ hx₁ x₂ hx₂ ↦ ?_, hK₂⟩
    have hinv₁ : Function.invFunOn f S (f x₁) = x₁ := hinj.leftInvOn_invFunOn hx₁
    have hinv₂ : Function.invFunOn f S (f x₂) = x₂ := hinj.leftInvOn_invFunOn hx₂
    calc
      edist x₁ x₂ = edist (Function.invFunOn f S (f x₁)) (Function.invFunOn f S (f x₂)) := by
        rw [hinv₁, hinv₂]
      _ ≤ K₁ * edist (f x₁) (f x₂) :=
        hK₁ (mem_image_of_mem f hx₁) (mem_image_of_mem f hx₂)

end BiLipschitz

end Papers.arxiv_2404_01310
