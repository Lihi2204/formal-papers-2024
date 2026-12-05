module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Megha Pandey, Mrinal Kanti Roychowdhury,
   "Constrained quantization for the Cantor distribution with a family of constraints",
   arXiv:2401.01958, https://arxiv.org/abs/2401.01958. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Constructions.CantorMeasure

/-!
# Definitions for Constrained Quantization of the Cantor Distribution

Core definitions and foundational structural lemmas for constrained quantization of the classical
Cantor probability distribution on $\mathbb{R}^2$ with respect to the line-segment constraint
family $S_j = \{ (x, y) \in \mathbb{R}^2 : -1/j \le x \le 1 \text{ and } y = x + 1/j \}$, together
with one-dimensional unconstrained quantization on $\mathbb{R}$, the orthogonal-projection affine
bijections $U_j$, finite binary similarity words, conditional means on basic Cantor intervals, and
dyadic constrained and unconstrained codebooks.

## Main declarations

- `planarDistortion`, `admissibleCodebooks`, `constrainedQuantizationError`,
  `IsConstrainedOptimalSet`, `HasConstrainedQuantizationLimit`, `HasConstrainedQuantizationDim`,
  `constrainedQuantizationCoeffSeq`, `HasConstrainedQuantizationCoeff`
- `realDistortion`, `unconstrainedAdmissible`, `unconstrainedQuantizationError`,
  `IsUnconstrainedOptimalSet`
- `cantorAxisEmbed`, `euclideanFst`, `cantorPlanarSqDist`, `planarVoronoiRegion`,
  `realVoronoiRegion`
- `cantorConstraintSeg`, `cantorConstraintFwd`, `cantorConstraintInv`,
  `cantorPlanarSqDist_cantorConstraintInv`
- `cantorProbMeasure`, `planarCantorMeasure`, `planarDistortion_planarCantorMeasure`
- `cantorSim₁`, `cantorSim₁_def`, `cantorSim₂`, `cantorSim₂_def`, `cantorWordsOfLen`,
  `cantorWordMap`, `cantorWordToFin`, `cantorWordsOfLenEquivFin`, `cantorBasicInterval`,
  `cantorBasicInterval_eq_cantorCylinder`
- `cantorVariance`, `cantorCondMean`, `cantorWordMean`, `cantorDyadicLevel`,
  `cantorUnconstrainedCodebook`, `cantorConstrainedCodebook`, `cantorOffsetTerm`

## Source correspondence

- Section 1 (`arXiv:2401.01958`): Definition 1 (`Eq. (1)`), constrained quantization dimension and
  $\kappa$-dimensional constrained quantization coefficient (`Eq. (2)`), constraint family $S_j$
  (`Eq. (3)`), and Cantor iterated function system $T_1, T_2$.
- Section 2 (`arXiv:2401.01958`): Voronoi regions $M(a \mid \alpha)$, axis-to-plane squared
  distance $\rho$ (`Eq. (4)`), projection $\pi$, conditional expectation $a(\sigma)$, constraint
  bijections $U_j$ (`Eq. (6)`, `Eq. (7)`), Definition 7, and offset sum $A$ in Proposition 7.
-/

@[expose] public section

namespace Papers.arxiv_2401_01958

open Filter MeasureTheory Metric Real Set
open scoped ENNReal NNReal Topology

/-! ### Planar Constrained Quantization -/

section PlanarConstrainedQuantization

/-- Distortion error $V(\mu; \alpha) = \int \min_{a \in \alpha} d(z, a)^2 \, d\mu(z)$ of a
measure $\mu$ on $\mathbb{R}^2$ with respect to a finite codebook $\alpha \subseteq \mathbb{R}^2$,
assigned $0$ when $\alpha$ is empty. -/
noncomputable def planarDistortion (μ : Measure (EuclideanSpace ℝ (Fin 2)))
    (α : Finset (EuclideanSpace ℝ (Fin 2))) : ℝ :=
  if hα : α.Nonempty then ∫ z, α.inf' hα (fun a ↦ dist z a ^ 2) ∂μ else 0

/-- Definitional unfolding of `MeasureTheory.planarDistortion`. -/
theorem planarDistortion_def (μ : Measure (EuclideanSpace ℝ (Fin 2)))
    (α : Finset (EuclideanSpace ℝ (Fin 2))) :
    planarDistortion μ α =
      if hα : α.Nonempty then ∫ z, α.inf' hα (fun a ↦ dist z a ^ 2) ∂μ else 0 := rfl

@[simp, grind =] theorem planarDistortion_of_nonempty (μ : Measure (EuclideanSpace ℝ (Fin 2)))
    {α : Finset (EuclideanSpace ℝ (Fin 2))} (hα : α.Nonempty) :
    planarDistortion μ α = ∫ z, α.inf' hα (fun a ↦ dist z a ^ 2) ∂μ := by
  simp [planarDistortion_def, hα]

@[simp, grind =] theorem planarDistortion_empty (μ : Measure (EuclideanSpace ℝ (Fin 2))) :
    planarDistortion μ ∅ = 0 := by
  simp [planarDistortion_def]

@[simp high, grind =] theorem planarDistortion_singleton (μ : Measure (EuclideanSpace ℝ (Fin 2)))
    (a : EuclideanSpace ℝ (Fin 2)) :
    planarDistortion μ {a} = ∫ z, dist z a ^ 2 ∂μ := by
  simp

/-- Planar distortion is nonnegative for every measure and finite codebook. -/
theorem planarDistortion_nonneg (μ : Measure (EuclideanSpace ℝ (Fin 2)))
    (α : Finset (EuclideanSpace ℝ (Fin 2))) :
    0 ≤ planarDistortion μ α := by
  by_cases hα : α.Nonempty
  · rw [planarDistortion_of_nonempty μ hα]
    exact integral_nonneg fun z ↦ (Finset.le_inf'_iff hα _).mpr fun a _ ↦ sq_nonneg (dist z a)
  · simp [planarDistortion_def, hα]

/-- Admissible finite codebooks $\alpha \subseteq \bigcup_{j=1}^n S_j$ with $1 \le |\alpha| \le n$
for level-$n$ planar constrained quantization with constraint family $S$. -/
def admissibleCodebooks (S : ℕ → Set (EuclideanSpace ℝ (Fin 2))) (n : ℕ) :
    Set (Finset (EuclideanSpace ℝ (Fin 2))) :=
  {α : Finset (EuclideanSpace ℝ (Fin 2)) |
    (↑α : Set (EuclideanSpace ℝ (Fin 2))) ⊆ (⋃ j ∈ Finset.Icc 1 n, S j) ∧
      1 ≤ α.card ∧ α.card ≤ n}

/-- Definitional unfolding of `MeasureTheory.admissibleCodebooks`. -/
theorem admissibleCodebooks_def (S : ℕ → Set (EuclideanSpace ℝ (Fin 2))) (n : ℕ) :
    admissibleCodebooks S n =
      {α : Finset (EuclideanSpace ℝ (Fin 2)) |
        (↑α : Set (EuclideanSpace ℝ (Fin 2))) ⊆ (⋃ j ∈ Finset.Icc 1 n, S j) ∧
          1 ≤ α.card ∧ α.card ≤ n} := rfl

@[simp, grind =]
theorem mem_admissibleCodebooks_iff {S : ℕ → Set (EuclideanSpace ℝ (Fin 2))} {n : ℕ}
    {α : Finset (EuclideanSpace ℝ (Fin 2))} :
    α ∈ admissibleCodebooks S n ↔
      (↑α : Set (EuclideanSpace ℝ (Fin 2))) ⊆ (⋃ j ∈ Finset.Icc 1 n, S j) ∧
        1 ≤ α.card ∧ α.card ≤ n := Iff.rfl

/-- Every admissible codebook is nonempty. -/
theorem nonempty_of_mem_admissibleCodebooks {S : ℕ → Set (EuclideanSpace ℝ (Fin 2))} {n : ℕ}
    {α : Finset (EuclideanSpace ℝ (Fin 2))} (hα : α ∈ admissibleCodebooks S n) :
    α.Nonempty :=
  Finset.card_pos.mp hα.2.1

/-- When $S_1$ is nonempty and $1 \le n$, the set of level-$n$ admissible codebooks is nonempty. -/
theorem admissibleCodebooks_nonempty {S : ℕ → Set (EuclideanSpace ℝ (Fin 2))} {n : ℕ}
    (hS₁ : (S 1).Nonempty) (hn : 1 ≤ n) :
    (admissibleCodebooks S n).Nonempty := by
  obtain ⟨p, hp⟩ := hS₁
  refine ⟨{p}, ?_⟩
  rw [mem_admissibleCodebooks_iff]
  refine ⟨?_, by simp, by simpa using hn⟩
  rw [Finset.coe_singleton, Set.singleton_subset_iff, Set.mem_iUnion₂]
  exact ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩, hp⟩

/-- Admissible codebooks are monotone in the quantization level. -/
theorem admissibleCodebooks_mono {S : ℕ → Set (EuclideanSpace ℝ (Fin 2))} {n₁ n₂ : ℕ}
    (h : n₁ ≤ n₂) :
    admissibleCodebooks S n₁ ⊆ admissibleCodebooks S n₂ := by
  intro α hα
  rw [mem_admissibleCodebooks_iff] at hα ⊢
  refine ⟨hα.1.trans ?_, hα.2.1, hα.2.2.trans h⟩
  exact Set.biUnion_mono (Finset.Icc_subset_Icc_right h) fun _ _ ↦ Subset.rfl

/-- The $n$th constrained quantization error $V_n(\mu)$ of a planar measure $\mu$ over codebooks
$\alpha \subseteq \bigcup_{j=1}^n S_j$ with $1 \le |\alpha| \le n$. -/
noncomputable def constrainedQuantizationError (μ : Measure (EuclideanSpace ℝ (Fin 2)))
    (S : ℕ → Set (EuclideanSpace ℝ (Fin 2))) (n : ℕ) : ℝ :=
  sInf (planarDistortion μ '' admissibleCodebooks S n)

/-- Definitional unfolding of `MeasureTheory.constrainedQuantizationError`. -/
theorem constrainedQuantizationError_def (μ : Measure (EuclideanSpace ℝ (Fin 2)))
    (S : ℕ → Set (EuclideanSpace ℝ (Fin 2))) (n : ℕ) :
    constrainedQuantizationError μ S n = sInf (planarDistortion μ '' admissibleCodebooks S n) := rfl

/-- Any image set of planar distortion values is bounded below by $0$. -/
theorem bddBelow_image_planarDistortion (μ : Measure (EuclideanSpace ℝ (Fin 2)))
    (A : Set (Finset (EuclideanSpace ℝ (Fin 2)))) :
    BddBelow (planarDistortion μ '' A) :=
  ⟨0, Set.forall_mem_image.mpr fun α _ ↦ planarDistortion_nonneg μ α⟩

/-- The $n$th constrained quantization error is nonnegative. -/
theorem constrainedQuantizationError_nonneg (μ : Measure (EuclideanSpace ℝ (Fin 2)))
    (S : ℕ → Set (EuclideanSpace ℝ (Fin 2))) (n : ℕ) :
    0 ≤ constrainedQuantizationError μ S n :=
  Real.sInf_nonneg (Set.forall_mem_image.mpr fun α _ ↦ planarDistortion_nonneg μ α)

/-- The $n$th constrained quantization error is at most the distortion of any level-$n$ admissible
codebook. -/
theorem constrainedQuantizationError_le_of_mem (μ : Measure (EuclideanSpace ℝ (Fin 2)))
    {S : ℕ → Set (EuclideanSpace ℝ (Fin 2))} {n : ℕ}
    {α : Finset (EuclideanSpace ℝ (Fin 2))} (hα : α ∈ admissibleCodebooks S n) :
    constrainedQuantizationError μ S n ≤ planarDistortion μ α :=
  csInf_le (bddBelow_image_planarDistortion μ _) (Set.mem_image_of_mem _ hα)

/-- A real number $c$ is a lower bound for $V_n(\mu)$ whenever $S_1$ is nonempty, $1 \le n$, and
$c \le V(\mu; \alpha)$ for every level-$n$ admissible codebook $\alpha$. -/
theorem le_constrainedQuantizationError {μ : Measure (EuclideanSpace ℝ (Fin 2))}
    {S : ℕ → Set (EuclideanSpace ℝ (Fin 2))} {n : ℕ} {c : ℝ}
    (hS₁ : (S 1).Nonempty) (hn : 1 ≤ n)
    (hc : ∀ α ∈ admissibleCodebooks S n, c ≤ planarDistortion μ α) :
    c ≤ constrainedQuantizationError μ S n :=
  le_csInf ((admissibleCodebooks_nonempty hS₁ hn).image _) (Set.forall_mem_image.mpr hc)

/-- Constrained quantization error is antitone in the level $n \ge 1$ when $S_1$ is nonempty. -/
theorem constrainedQuantizationError_anti {μ : Measure (EuclideanSpace ℝ (Fin 2))}
    {S : ℕ → Set (EuclideanSpace ℝ (Fin 2))} {m n : ℕ}
    (hm : 1 ≤ m) (hmn : m ≤ n) (hS₁ : (S 1).Nonempty) :
    constrainedQuantizationError μ S n ≤ constrainedQuantizationError μ S m :=
  csInf_le_csInf (bddBelow_image_planarDistortion μ _)
    ((admissibleCodebooks_nonempty hS₁ hm).image _)
    (Set.image_mono (admissibleCodebooks_mono hmn))

/-- Predicate asserting that $\alpha$ is a constrained optimal set of $n$-points for $\mu$ with
respect to the constraint family $S$. -/
def IsConstrainedOptimalSet (μ : Measure (EuclideanSpace ℝ (Fin 2)))
    (S : ℕ → Set (EuclideanSpace ℝ (Fin 2))) (n : ℕ)
    (α : Finset (EuclideanSpace ℝ (Fin 2))) : Prop :=
  α ∈ admissibleCodebooks S n ∧ planarDistortion μ α = constrainedQuantizationError μ S n

/-- Definitional unfolding of `MeasureTheory.IsConstrainedOptimalSet`. -/
theorem isConstrainedOptimalSet_def (μ : Measure (EuclideanSpace ℝ (Fin 2)))
    (S : ℕ → Set (EuclideanSpace ℝ (Fin 2))) (n : ℕ)
    (α : Finset (EuclideanSpace ℝ (Fin 2))) :
    IsConstrainedOptimalSet μ S n α =
      (α ∈ admissibleCodebooks S n ∧ planarDistortion μ α = constrainedQuantizationError μ S n) :=
  rfl

@[simp, grind =] theorem isConstrainedOptimalSet_iff {μ : Measure (EuclideanSpace ℝ (Fin 2))}
    {S : ℕ → Set (EuclideanSpace ℝ (Fin 2))} {n : ℕ}
    {α : Finset (EuclideanSpace ℝ (Fin 2))} :
    IsConstrainedOptimalSet μ S n α ↔
      α ∈ admissibleCodebooks S n ∧ planarDistortion μ α = constrainedQuantizationError μ S n :=
  Iff.rfl

/-- An admissible codebook $\alpha$ is constrained optimal at level $n$ if and only if its
distortion does not exceed that of any level-$n$ admissible codebook. -/
theorem isConstrainedOptimalSet_iff_forall_le {μ : Measure (EuclideanSpace ℝ (Fin 2))}
    {S : ℕ → Set (EuclideanSpace ℝ (Fin 2))} {n : ℕ}
    {α : Finset (EuclideanSpace ℝ (Fin 2))} (hα : α ∈ admissibleCodebooks S n) :
    IsConstrainedOptimalSet μ S n α ↔
      ∀ β ∈ admissibleCodebooks S n, planarDistortion μ α ≤ planarDistortion μ β := by
  rw [isConstrainedOptimalSet_iff]
  refine ⟨fun ⟨_, heq⟩ β hβ ↦ heq ▸ constrainedQuantizationError_le_of_mem μ hβ, fun hle ↦ ⟨hα, ?_⟩⟩
  exact le_antisymm
    (le_csInf ⟨_, Set.mem_image_of_mem _ hα⟩ (Set.forall_mem_image.mpr hle))
    (constrainedQuantizationError_le_of_mem μ hα)

/-- Predicate asserting that the constrained quantization error $V_n(\mu)$ converges to $v_\infty$
as $n \to \infty$. -/
def HasConstrainedQuantizationLimit (μ : Measure (EuclideanSpace ℝ (Fin 2)))
    (S : ℕ → Set (EuclideanSpace ℝ (Fin 2))) (vInf : ℝ) : Prop :=
  Filter.Tendsto (constrainedQuantizationError μ S) Filter.atTop (nhds vInf)

/-- Definitional unfolding of `MeasureTheory.HasConstrainedQuantizationLimit`. -/
theorem hasConstrainedQuantizationLimit_def (μ : Measure (EuclideanSpace ℝ (Fin 2)))
    (S : ℕ → Set (EuclideanSpace ℝ (Fin 2))) (vInf : ℝ) :
    HasConstrainedQuantizationLimit μ S vInf =
      Filter.Tendsto (constrainedQuantizationError μ S) Filter.atTop (nhds vInf) := rfl

@[simp, grind =]
theorem hasConstrainedQuantizationLimit_iff {μ : Measure (EuclideanSpace ℝ (Fin 2))}
    {S : ℕ → Set (EuclideanSpace ℝ (Fin 2))} {vInf : ℝ} :
    HasConstrainedQuantizationLimit μ S vInf ↔
      Filter.Tendsto (constrainedQuantizationError μ S) Filter.atTop (nhds vInf) := Iff.rfl

/-- Predicate asserting that $V_n(\mu) \to v_\infty$ and the constrained quantization dimension
$\lim_{n \to \infty} \frac{2 \log n}{-\log(V_n(\mu) - v_\infty)}$ exists and equals $d$. -/
def HasConstrainedQuantizationDim (μ : Measure (EuclideanSpace ℝ (Fin 2)))
    (S : ℕ → Set (EuclideanSpace ℝ (Fin 2))) (vInf d : ℝ) : Prop :=
  HasConstrainedQuantizationLimit μ S vInf ∧
    Filter.Tendsto
      (fun n : ℕ ↦ 2 * Real.log (n : ℝ) / -Real.log (constrainedQuantizationError μ S n - vInf))
      Filter.atTop (nhds d)

/-- Definitional unfolding of `MeasureTheory.HasConstrainedQuantizationDim`. -/
theorem hasConstrainedQuantizationDim_def (μ : Measure (EuclideanSpace ℝ (Fin 2)))
    (S : ℕ → Set (EuclideanSpace ℝ (Fin 2))) (vInf d : ℝ) :
    HasConstrainedQuantizationDim μ S vInf d =
      (HasConstrainedQuantizationLimit μ S vInf ∧
        Filter.Tendsto
          (fun n : ℕ ↦
            2 * Real.log (n : ℝ) / -Real.log (constrainedQuantizationError μ S n - vInf))
          Filter.atTop (nhds d)) := rfl

@[simp, grind =] theorem hasConstrainedQuantizationDim_iff {μ : Measure (EuclideanSpace ℝ (Fin 2))}
    {S : ℕ → Set (EuclideanSpace ℝ (Fin 2))} {vInf d : ℝ} :
    HasConstrainedQuantizationDim μ S vInf d ↔
      HasConstrainedQuantizationLimit μ S vInf ∧
        Filter.Tendsto
          (fun n : ℕ ↦
            2 * Real.log (n : ℝ) / -Real.log (constrainedQuantizationError μ S n - vInf))
          Filter.atTop (nhds d) := Iff.rfl

/-- Sequence $n^{2/\kappa} (V_n(\mu) - v_\infty)$ whose limit defines the $\kappa$-dimensional
constrained quantization coefficient. -/
noncomputable def constrainedQuantizationCoeffSeq (μ : Measure (EuclideanSpace ℝ (Fin 2)))
    (S : ℕ → Set (EuclideanSpace ℝ (Fin 2))) (vInf κ : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) ^ (2 / κ) * (constrainedQuantizationError μ S n - vInf)

/-- Definitional unfolding of `MeasureTheory.constrainedQuantizationCoeffSeq`. -/
theorem constrainedQuantizationCoeffSeq_def (μ : Measure (EuclideanSpace ℝ (Fin 2)))
    (S : ℕ → Set (EuclideanSpace ℝ (Fin 2))) (vInf κ : ℝ) (n : ℕ) :
    constrainedQuantizationCoeffSeq μ S vInf κ n =
      (n : ℝ) ^ (2 / κ) * (constrainedQuantizationError μ S n - vInf) := rfl

@[simp, grind =]
theorem constrainedQuantizationCoeffSeq_apply (μ : Measure (EuclideanSpace ℝ (Fin 2)))
    (S : ℕ → Set (EuclideanSpace ℝ (Fin 2))) (vInf κ : ℝ) (n : ℕ) :
    constrainedQuantizationCoeffSeq μ S vInf κ n =
      (n : ℝ) ^ (2 / κ) * (constrainedQuantizationError μ S n - vInf) := rfl

/-- Predicate asserting that $\kappa > 0$, $V_n(\mu) \to v_\infty$, and the $\kappa$-dimensional
constrained quantization coefficient $\lim_{n \to \infty} n^{2/\kappa} (V_n(\mu) - v_\infty)$
exists as a finite real number $c$. -/
def HasConstrainedQuantizationCoeff (μ : Measure (EuclideanSpace ℝ (Fin 2)))
    (S : ℕ → Set (EuclideanSpace ℝ (Fin 2))) (vInf κ c : ℝ) : Prop :=
  0 < κ ∧ HasConstrainedQuantizationLimit μ S vInf ∧
    Filter.Tendsto (constrainedQuantizationCoeffSeq μ S vInf κ) Filter.atTop (nhds c)

/-- Definitional unfolding of `MeasureTheory.HasConstrainedQuantizationCoeff`. -/
theorem hasConstrainedQuantizationCoeff_def (μ : Measure (EuclideanSpace ℝ (Fin 2)))
    (S : ℕ → Set (EuclideanSpace ℝ (Fin 2))) (vInf κ c : ℝ) :
    HasConstrainedQuantizationCoeff μ S vInf κ c =
      (0 < κ ∧ HasConstrainedQuantizationLimit μ S vInf ∧
        Filter.Tendsto (constrainedQuantizationCoeffSeq μ S vInf κ) Filter.atTop (nhds c)) := rfl

@[simp, grind =]
theorem hasConstrainedQuantizationCoeff_iff {μ : Measure (EuclideanSpace ℝ (Fin 2))}
    {S : ℕ → Set (EuclideanSpace ℝ (Fin 2))} {vInf κ c : ℝ} :
    HasConstrainedQuantizationCoeff μ S vInf κ c ↔
      0 < κ ∧ HasConstrainedQuantizationLimit μ S vInf ∧
        Filter.Tendsto (constrainedQuantizationCoeffSeq μ S vInf κ) Filter.atTop (nhds c) := Iff.rfl

end PlanarConstrainedQuantization

/-! ### One-Dimensional Unconstrained Quantization -/

section RealUnconstrainedQuantization

/-- One-dimensional distortion error $V(\mu; \beta) = \int \min_{a \in \beta} (x - a)^2 \, d\mu(x)$
of a measure $\mu$ on $\mathbb{R}$ with respect to a finite codebook $\beta \subseteq \mathbb{R}$,
assigned $0$ when $\beta$ is empty. -/
noncomputable def realDistortion (μ : Measure ℝ) (β : Finset ℝ) : ℝ :=
  if hβ : β.Nonempty then ∫ x, β.inf' hβ (fun a ↦ (x - a) ^ 2) ∂μ else 0

/-- Definitional unfolding of `MeasureTheory.realDistortion`. -/
theorem realDistortion_def (μ : Measure ℝ) (β : Finset ℝ) : realDistortion μ β =
      if hβ : β.Nonempty then ∫ x, β.inf' hβ (fun a ↦ (x - a) ^ 2) ∂μ else 0 := rfl

@[simp, grind =]
theorem realDistortion_of_nonempty (μ : Measure ℝ) {β : Finset ℝ} (hβ : β.Nonempty) :
    realDistortion μ β = ∫ x, β.inf' hβ (fun a ↦ (x - a) ^ 2) ∂μ := by
  simp [realDistortion_def, hβ]

@[simp, grind =] theorem realDistortion_empty (μ : Measure ℝ) :
    realDistortion μ ∅ = 0 := by
  simp [realDistortion_def]

@[simp high, grind =] theorem realDistortion_singleton (μ : Measure ℝ) (a : ℝ) :
    realDistortion μ {a} = ∫ x, (x - a) ^ 2 ∂μ := by
  simp

/-- One-dimensional distortion is nonnegative for every measure and finite codebook. -/
theorem realDistortion_nonneg (μ : Measure ℝ) (β : Finset ℝ) : 0 ≤ realDistortion μ β := by
  by_cases hβ : β.Nonempty
  · rw [realDistortion_of_nonempty μ hβ]
    exact integral_nonneg fun x ↦ (Finset.le_inf'_iff hβ _).mpr fun a _ ↦ sq_nonneg (x - a)
  · simp [realDistortion_def, hβ]

/-- Admissible finite codebooks $\beta \subseteq \mathbb{R}$ with $1 \le |\beta| \le n$ for
level-$n$ unconstrained quantization on $\mathbb{R}$. -/
def unconstrainedAdmissible (n : ℕ) : Set (Finset ℝ) :=
  {β : Finset ℝ | 1 ≤ β.card ∧ β.card ≤ n}

/-- Definitional unfolding of `MeasureTheory.unconstrainedAdmissible`. -/
theorem unconstrainedAdmissible_def (n : ℕ) :
    unconstrainedAdmissible n = {β : Finset ℝ | 1 ≤ β.card ∧ β.card ≤ n} := rfl

@[simp, grind =] theorem mem_unconstrainedAdmissible_iff {n : ℕ} {β : Finset ℝ} :
    β ∈ unconstrainedAdmissible n ↔ 1 ≤ β.card ∧ β.card ≤ n := Iff.rfl

/-- Every unconstrained admissible codebook is nonempty. -/
theorem nonempty_of_mem_unconstrainedAdmissible {n : ℕ} {β : Finset ℝ}
    (hβ : β ∈ unconstrainedAdmissible n) : β.Nonempty :=
  Finset.card_pos.mp hβ.1

/-- For $1 \le n$, the set of level-$n$ unconstrained admissible codebooks is nonempty. -/
theorem unconstrainedAdmissible_nonempty {n : ℕ} (hn : 1 ≤ n) :
    (unconstrainedAdmissible n).Nonempty :=
  ⟨{0}, by simp [hn]⟩

/-- Unconstrained admissible codebooks are monotone in the quantization level. -/
theorem unconstrainedAdmissible_mono {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) :
    unconstrainedAdmissible n₁ ⊆ unconstrainedAdmissible n₂ :=
  fun _ ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂.trans h⟩

/-- The $n$th unconstrained quantization error
$V_n(\mu) = \inf \{ V(\mu; \beta) : 1 \le |\beta| \le n \}$ of a measure $\mu$ on $\mathbb{R}$. -/
noncomputable def unconstrainedQuantizationError (μ : Measure ℝ) (n : ℕ) : ℝ :=
  sInf (realDistortion μ '' unconstrainedAdmissible n)

/-- Definitional unfolding of `MeasureTheory.unconstrainedQuantizationError`. -/
theorem unconstrainedQuantizationError_def (μ : Measure ℝ) (n : ℕ) :
    unconstrainedQuantizationError μ n = sInf (realDistortion μ '' unconstrainedAdmissible n) := rfl

/-- Any image set of one-dimensional distortion values is bounded below by $0$. -/
theorem bddBelow_image_realDistortion (μ : Measure ℝ) (A : Set (Finset ℝ)) :
    BddBelow (realDistortion μ '' A) :=
  ⟨0, Set.forall_mem_image.mpr fun β _ ↦ realDistortion_nonneg μ β⟩

/-- The $n$th unconstrained quantization error is nonnegative. -/
theorem unconstrainedQuantizationError_nonneg (μ : Measure ℝ) (n : ℕ) :
    0 ≤ unconstrainedQuantizationError μ n :=
  Real.sInf_nonneg (Set.forall_mem_image.mpr fun β _ ↦ realDistortion_nonneg μ β)

/-- The $n$th unconstrained quantization error is at most the distortion of any level-$n$
admissible codebook. -/
theorem unconstrainedQuantizationError_le_of_mem (μ : Measure ℝ) {n : ℕ} {β : Finset ℝ}
    (hβ : β ∈ unconstrainedAdmissible n) :
    unconstrainedQuantizationError μ n ≤ realDistortion μ β :=
  csInf_le (bddBelow_image_realDistortion μ _) (Set.mem_image_of_mem _ hβ)

/-- A real number $c$ is a lower bound for the $n$th unconstrained quantization error whenever
$1 \le n$ and $c \le V(\mu; \beta)$ for every level-$n$ admissible codebook $\beta$. -/
theorem le_unconstrainedQuantizationError {μ : Measure ℝ} {n : ℕ} {c : ℝ} (hn : 1 ≤ n)
    (hc : ∀ β ∈ unconstrainedAdmissible n, c ≤ realDistortion μ β) :
    c ≤ unconstrainedQuantizationError μ n :=
  le_csInf ((unconstrainedAdmissible_nonempty hn).image _) (Set.forall_mem_image.mpr hc)

/-- Unconstrained quantization error is antitone in the level $n \ge 1$. -/
theorem unconstrainedQuantizationError_anti {μ : Measure ℝ} {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    unconstrainedQuantizationError μ n ≤ unconstrainedQuantizationError μ m :=
  csInf_le_csInf (bddBelow_image_realDistortion μ _)
    ((unconstrainedAdmissible_nonempty hm).image _)
    (Set.image_mono (unconstrainedAdmissible_mono hmn))

/-- Predicate asserting that $\beta$ is an unconstrained optimal set of $n$-means for $\mu$ on
$\mathbb{R}$. -/
def IsUnconstrainedOptimalSet (μ : Measure ℝ) (n : ℕ) (β : Finset ℝ) : Prop :=
  β ∈ unconstrainedAdmissible n ∧ realDistortion μ β = unconstrainedQuantizationError μ n

/-- Definitional unfolding of `MeasureTheory.IsUnconstrainedOptimalSet`. -/
theorem isUnconstrainedOptimalSet_def (μ : Measure ℝ) (n : ℕ) (β : Finset ℝ) :
    IsUnconstrainedOptimalSet μ n β =
      (β ∈ unconstrainedAdmissible n ∧ realDistortion μ β = unconstrainedQuantizationError μ n) :=
  rfl

@[simp, grind =] theorem isUnconstrainedOptimalSet_iff {μ : Measure ℝ} {n : ℕ} {β : Finset ℝ} :
    IsUnconstrainedOptimalSet μ n β ↔
      β ∈ unconstrainedAdmissible n ∧ realDistortion μ β = unconstrainedQuantizationError μ n :=
  Iff.rfl

/-- An admissible codebook $\beta$ is unconstrained optimal at level $n$ if and only if its
distortion does not exceed that of any level-$n$ admissible codebook. -/
theorem isUnconstrainedOptimalSet_iff_forall_le {μ : Measure ℝ} {n : ℕ} {β : Finset ℝ}
    (hβ : β ∈ unconstrainedAdmissible n) :
    IsUnconstrainedOptimalSet μ n β ↔
      ∀ γ ∈ unconstrainedAdmissible n, realDistortion μ β ≤ realDistortion μ γ := by
  rw [isUnconstrainedOptimalSet_iff]
  refine ⟨fun ⟨_, heq⟩ γ hγ ↦ heq ▸ unconstrainedQuantizationError_le_of_mem μ hγ,
    fun hle ↦ ⟨hβ, ?_⟩⟩
  exact le_antisymm
    (le_csInf ⟨_, Set.mem_image_of_mem _ hβ⟩ (Set.forall_mem_image.mpr hle))
    (unconstrainedQuantizationError_le_of_mem μ hβ)

end RealUnconstrainedQuantization

/-! ### Planar Embedding, Voronoi Regions, Constraint Segments, and Affine Bijections -/

section PlanarGeometryAndConstraints

private lemma euclidean_dist_sq_eq (p q : EuclideanSpace ℝ (Fin 2)) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

/-- Isometric horizontal-axis embedding $x \mapsto (x, 0)$ of $\mathbb{R}$ into $\mathbb{R}^2$. -/
noncomputable def cantorAxisEmbed (x : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x, 0]

/-- Definitional unfolding of `MeasureTheory.cantorAxisEmbed`. -/
theorem cantorAxisEmbed_def (x : ℝ) : cantorAxisEmbed x = WithLp.toLp 2 ![x, 0] := rfl

@[simp, grind =] theorem cantorAxisEmbed_apply_zero (x : ℝ) : cantorAxisEmbed x 0 = x := rfl

@[simp, grind =] theorem cantorAxisEmbed_apply_one (x : ℝ) : cantorAxisEmbed x 1 = 0 := rfl

/-- Squared Euclidean distance $\rho(x, (a, b)) = (x - a)^2 + b^2$ between $(x, 0)$ on the
horizontal axis and $p = (a, b) \in \mathbb{R}^2$. -/
def cantorPlanarSqDist (x : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (x - p 0) ^ 2 + (p 1) ^ 2

/-- Definitional unfolding of `MeasureTheory.cantorPlanarSqDist`. -/
theorem cantorPlanarSqDist_def (x : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    cantorPlanarSqDist x p = (x - p 0) ^ 2 + (p 1) ^ 2 := rfl

@[simp, grind =] theorem cantorPlanarSqDist_apply (x : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    cantorPlanarSqDist x p = (x - p 0) ^ 2 + (p 1) ^ 2 := rfl

/-- The axis-to-plane squared distance $\rho(x, p)$ is nonnegative. -/
theorem cantorPlanarSqDist_nonneg (x : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ cantorPlanarSqDist x p := by
  rw [cantorPlanarSqDist_def]; positivity

@[simp, grind =] theorem dist_cantorAxisEmbed_sq (x : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    dist (cantorAxisEmbed x) p ^ 2 = cantorPlanarSqDist x p := by
  rw [euclidean_dist_sq_eq, cantorAxisEmbed_apply_zero, cantorAxisEmbed_apply_one,
    cantorPlanarSqDist_def]
  ring

/-- The horizontal-axis embedding $\mathbb{R} \hookrightarrow \mathbb{R}^2$ is an isometry. -/
theorem isometry_cantorAxisEmbed : Isometry cantorAxisEmbed := by
  refine Isometry.of_dist_eq fun x y ↦ (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ?_
  rw [dist_cantorAxisEmbed_sq, cantorPlanarSqDist_def, cantorAxisEmbed_apply_zero,
    cantorAxisEmbed_apply_one, Real.dist_eq, sq_abs]
  ring

/-- The horizontal-axis embedding is continuous. -/
@[fun_prop] theorem continuous_cantorAxisEmbed : Continuous cantorAxisEmbed :=
  isometry_cantorAxisEmbed.continuous

/-- The horizontal-axis embedding is Borel measurable. -/
@[fun_prop] theorem measurable_cantorAxisEmbed : Measurable cantorAxisEmbed :=
  continuous_cantorAxisEmbed.measurable

/-- The horizontal-axis embedding is a measurable embedding of $\mathbb{R}$ into $\mathbb{R}^2$. -/
theorem measurableEmbedding_cantorAxisEmbed : MeasurableEmbedding cantorAxisEmbed :=
  isometry_cantorAxisEmbed.isClosedEmbedding.measurableEmbedding

/-- First-coordinate projection $\pi(a, b) = a$ from $\mathbb{R}^2$ to $\mathbb{R}$. -/
def euclideanFst (p : EuclideanSpace ℝ (Fin 2)) : ℝ := p 0

/-- Definitional unfolding of `MeasureTheory.euclideanFst`. -/
theorem euclideanFst_def (p : EuclideanSpace ℝ (Fin 2)) : euclideanFst p = p 0 := rfl

@[simp, grind =]
theorem euclideanFst_apply (p : EuclideanSpace ℝ (Fin 2)) : euclideanFst p = p 0 := rfl

/-- First-coordinate projection on $\mathbb{R}^2$ is continuous. -/
@[fun_prop] theorem continuous_euclideanFst : Continuous euclideanFst :=
  PiLp.continuous_apply 2 _ 0

/-- First-coordinate projection on $\mathbb{R}^2$ is Borel measurable. -/
@[fun_prop] theorem measurable_euclideanFst : Measurable euclideanFst :=
  continuous_euclideanFst.measurable

/-- Closed Voronoi region $M(a \mid \alpha) = \{ z \in \mathbb{R}^2 : \forall b \in \alpha,\;
d(z, a) \le d(z, b) \}$ of $a \in \mathbb{R}^2$ with respect to $\alpha \subseteq \mathbb{R}^2$. -/
def planarVoronoiRegion (α : Set (EuclideanSpace ℝ (Fin 2)))
    (a : EuclideanSpace ℝ (Fin 2)) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | ∀ b ∈ α, dist z a ≤ dist z b}

/-- Definitional unfolding of `MeasureTheory.planarVoronoiRegion`. -/
theorem planarVoronoiRegion_def (α : Set (EuclideanSpace ℝ (Fin 2)))
    (a : EuclideanSpace ℝ (Fin 2)) :
    planarVoronoiRegion α a = {z | ∀ b ∈ α, dist z a ≤ dist z b} := rfl

@[simp, grind =] theorem mem_planarVoronoiRegion_iff {α : Set (EuclideanSpace ℝ (Fin 2))}
    {a z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ planarVoronoiRegion α a ↔ ∀ b ∈ α, dist z a ≤ dist z b := Iff.rfl

private lemma continuous_euclidean_dist_const (a : EuclideanSpace ℝ (Fin 2)) :
    Continuous (fun z : EuclideanSpace ℝ (Fin 2) ↦ dist z a) := by
  have h0 : Continuous (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) := PiLp.continuous_apply 2 _ 0
  have h1 : Continuous (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) := PiLp.continuous_apply 2 _ 1
  have heq : (fun z : EuclideanSpace ℝ (Fin 2) ↦ dist z a) =
      fun z ↦ √((z 0 - a 0) ^ 2 + (z 1 - a 1) ^ 2) := by
    funext z
    rw [← euclidean_dist_sq_eq z a, Real.sqrt_sq dist_nonneg]
  rw [heq]
  exact Real.continuous_sqrt.comp (((h0.sub continuous_const).pow 2).add
    ((h1.sub continuous_const).pow 2))

/-- Every planar Voronoi region is closed. -/
theorem isClosed_planarVoronoiRegion (α : Set (EuclideanSpace ℝ (Fin 2)))
    (a : EuclideanSpace ℝ (Fin 2)) :
    IsClosed (planarVoronoiRegion α a) := by
  have h : planarVoronoiRegion α a = ⋂ b ∈ α, {z | dist z a ≤ dist z b} := by
    ext z; simp
  rw [h]
  exact isClosed_biInter fun b _ ↦
    isClosed_le (continuous_euclidean_dist_const a) (continuous_euclidean_dist_const b)

/-- Every planar Voronoi region is Borel measurable. -/
theorem measurableSet_planarVoronoiRegion (α : Set (EuclideanSpace ℝ (Fin 2)))
    (a : EuclideanSpace ℝ (Fin 2)) :
    MeasurableSet (planarVoronoiRegion α a) :=
  (isClosed_planarVoronoiRegion α a).measurableSet

/-- Closed Voronoi region $M(a \mid \beta) = \{ x \in \mathbb{R} : \forall b \in \beta,\;
|x - a| \le |x - b| \}$ of $a \in \mathbb{R}$ with respect to $\beta \subseteq \mathbb{R}$. -/
def realVoronoiRegion (β : Set ℝ) (a : ℝ) : Set ℝ :=
  {x | ∀ b ∈ β, |x - a| ≤ |x - b|}

/-- Definitional unfolding of `MeasureTheory.realVoronoiRegion`. -/
theorem realVoronoiRegion_def (β : Set ℝ) (a : ℝ) :
    realVoronoiRegion β a = {x | ∀ b ∈ β, |x - a| ≤ |x - b|} := rfl

@[simp, grind =] theorem mem_realVoronoiRegion_iff {β : Set ℝ} {a x : ℝ} :
    x ∈ realVoronoiRegion β a ↔ ∀ b ∈ β, |x - a| ≤ |x - b| := Iff.rfl

/-- Every one-dimensional Voronoi region is closed. -/
theorem isClosed_realVoronoiRegion (β : Set ℝ) (a : ℝ) : IsClosed (realVoronoiRegion β a) := by
  have h : realVoronoiRegion β a = ⋂ b ∈ β, {x | |x - a| ≤ |x - b|} := by
    ext x; simp
  rw [h]
  exact isClosed_biInter fun b _ ↦
    isClosed_le (continuous_id.sub continuous_const).abs (continuous_id.sub continuous_const).abs

/-- Every one-dimensional Voronoi region is Borel measurable. -/
theorem measurableSet_realVoronoiRegion (β : Set ℝ) (a : ℝ) :
    MeasurableSet (realVoronoiRegion β a) :=
  (isClosed_realVoronoiRegion β a).measurableSet

/-- The $j$th constraint line segment
$S_j = \{ (x, y) \in \mathbb{R}^2 : -1/j \le x \le 1 \text{ and } y = x + 1/j \}$. -/
def cantorConstraintSeg (j : ℕ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | -(1 / (j : ℝ)) ≤ p 0 ∧ p 0 ≤ 1 ∧ p 1 = p 0 + 1 / (j : ℝ)}

/-- Definitional unfolding of `MeasureTheory.cantorConstraintSeg`. -/
theorem cantorConstraintSeg_def (j : ℕ) : cantorConstraintSeg j =
      {p | -(1 / (j : ℝ)) ≤ p 0 ∧ p 0 ≤ 1 ∧ p 1 = p 0 + 1 / (j : ℝ)} := rfl

@[simp, grind =] theorem mem_cantorConstraintSeg_iff {j : ℕ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ cantorConstraintSeg j ↔
      -(1 / (j : ℝ)) ≤ p 0 ∧ p 0 ≤ 1 ∧ p 1 = p 0 + 1 / (j : ℝ) := Iff.rfl

/-- Each constraint segment $S_j$ is closed in $\mathbb{R}^2$. -/
theorem isClosed_cantorConstraintSeg (j : ℕ) : IsClosed (cantorConstraintSeg j) := by
  have h0 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) := PiLp.continuous_apply 2 _ 0
  have h1 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) := PiLp.continuous_apply 2 _ 1
  have hset : cantorConstraintSeg j =
      {p | -(1 / (j : ℝ)) ≤ p 0} ∩ ({p | p 0 ≤ 1} ∩ {p | p 1 = p 0 + 1 / (j : ℝ)}) := by
    ext p; simp [Set.mem_inter_iff]
  rw [hset]
  exact (isClosed_le continuous_const h0).inter
    ((isClosed_le h0 continuous_const).inter (isClosed_eq h1 (h0.add continuous_const)))

/-- Distinct positive-indexed constraint segments $S_i$ and $S_j$ are disjoint. -/
theorem disjoint_cantorConstraintSeg {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hne : i ≠ j) :
    Disjoint (cantorConstraintSeg i) (cantorConstraintSeg j) := by
  refine Set.disjoint_left.mpr fun p hpi hpj ↦ ?_
  have hi0 : (i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hi)
  have hj0 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hj)
  have hdiv : (1 : ℝ) / (i : ℝ) = 1 / (j : ℝ) := by linarith [hpi.2.2, hpj.2.2]
  have hij : (j : ℝ) = (i : ℝ) := by simpa using (div_eq_div_iff hi0 hj0).mp hdiv
  exact hne (Nat.cast_injective hij.symm)

/-- Forward affine map $U_j(a, b) = 2a + 1/j$ mapping a point on $S_j$ to the horizontal intercept
of the perpendicular to $S_j$ through $(a, b)$. -/
noncomputable def cantorConstraintFwd (j : ℕ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  2 * p 0 + 1 / (j : ℝ)

/-- Definitional unfolding of `MeasureTheory.cantorConstraintFwd`. -/
theorem cantorConstraintFwd_def (j : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    cantorConstraintFwd j p = 2 * p 0 + 1 / (j : ℝ) := rfl

@[simp, grind =] theorem cantorConstraintFwd_apply (j : ℕ) (p : EuclideanSpace ℝ (Fin 2)) :
    cantorConstraintFwd j p = 2 * p 0 + 1 / (j : ℝ) := rfl

/-- Inverse affine map $U_j^{-1}(y) = ((y - 1/j)/2,\; (y - 1/j)/2 + 1/j)$ parametrizing the line
containing $S_j$. -/
noncomputable def cantorConstraintInv (j : ℕ) (y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(y - 1 / (j : ℝ)) / 2, (y - 1 / (j : ℝ)) / 2 + 1 / (j : ℝ)]

/-- Definitional unfolding of `MeasureTheory.cantorConstraintInv`. -/
theorem cantorConstraintInv_def (j : ℕ) (y : ℝ) : cantorConstraintInv j y =
      WithLp.toLp 2 ![(y - 1 / (j : ℝ)) / 2, (y - 1 / (j : ℝ)) / 2 + 1 / (j : ℝ)] := rfl

@[simp, grind =] theorem cantorConstraintInv_apply_zero (j : ℕ) (y : ℝ) :
    cantorConstraintInv j y 0 = (y - 1 / (j : ℝ)) / 2 := rfl

@[simp, grind =] theorem cantorConstraintInv_apply_one (j : ℕ) (y : ℝ) :
    cantorConstraintInv j y 1 = (y - 1 / (j : ℝ)) / 2 + 1 / (j : ℝ) := rfl

@[simp high, grind =] theorem cantorConstraintFwd_inv (j : ℕ) (y : ℝ) :
    cantorConstraintFwd j (cantorConstraintInv j y) = y := by
  rw [cantorConstraintFwd_def, cantorConstraintInv_apply_zero]; ring

/-- On the line $p_1 = p_0 + 1/j$, the composition $U_j^{-1}(U_j(p))$ recovers $p$. -/
theorem cantorConstraintInv_fwd {j : ℕ} {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p 1 = p 0 + 1 / (j : ℝ)) :
    cantorConstraintInv j (cantorConstraintFwd j p) = p := by
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, cantorConstraintInv_apply_zero, cantorConstraintFwd_def]; ring
  · simp only [Fin.mk_one, cantorConstraintInv_apply_one, cantorConstraintFwd_def, hp]; ring

/-- The affine parametrization $U_j^{-1} : \mathbb{R} \to \mathbb{R}^2$ is injective. -/
theorem cantorConstraintInv_injective (j : ℕ) : Function.Injective (cantorConstraintInv j) :=
  Function.LeftInverse.injective (cantorConstraintFwd_inv j)

/-- A parametrized point $U_j^{-1}(y)$ belongs to $S_j$ if and only if
$-1/j \le y \le 2 + 1/j$. -/
theorem cantorConstraintInv_mem_seg_iff {j : ℕ} {y : ℝ} :
    cantorConstraintInv j y ∈ cantorConstraintSeg j ↔
      -(1 / (j : ℝ)) ≤ y ∧ y ≤ 2 + 1 / (j : ℝ) := by
  simp only [mem_cantorConstraintSeg_iff, cantorConstraintInv_apply_zero,
    cantorConstraintInv_apply_one, and_true]
  constructor <;> intro ⟨h₁, h₂⟩ <;> exact ⟨by linarith, by linarith⟩

/-- For $1 \le j$ and $y \in [0, 1]$, the point $U_j^{-1}(y)$ belongs to the constraint segment
$S_j$. -/
theorem cantorConstraintInv_mem_seg_of_mem_Icc {j : ℕ} (hj : 1 ≤ j) {y : ℝ} (hy : y ∈ Set.Icc 0 1) :
    cantorConstraintInv j y ∈ cantorConstraintSeg j := by
  rw [cantorConstraintInv_mem_seg_iff]
  have hdiv : 0 ≤ 1 / (j : ℝ) := (one_div_pos.mpr (Nat.cast_pos.mpr hj)).le
  exact ⟨(neg_nonpos.mpr hdiv).trans hy.1,
    hy.2.trans (by linarith : (1 : ℝ) ≤ 2 + 1 / (j : ℝ))⟩

/-- Every constraint segment $S_j$ with $1 \le j$ is nonempty. -/
theorem cantorConstraintSeg_nonempty {j : ℕ} (hj : 1 ≤ j) : (cantorConstraintSeg j).Nonempty :=
  ⟨cantorConstraintInv j 0, cantorConstraintInv_mem_seg_of_mem_Icc hj ⟨le_rfl, zero_le_one⟩⟩

/-- The forward map $U_j$ is a bijection from $S_j$ onto $[-1/j,\; 2 + 1/j]$. -/
theorem bijOn_cantorConstraintFwd_seg (j : ℕ) :
    Set.BijOn (cantorConstraintFwd j) (cantorConstraintSeg j)
      (Set.Icc (-(1 / (j : ℝ))) (2 + 1 / (j : ℝ))) := by
  refine ⟨fun p hp ↦ ?_, fun p hp q hq heq ↦ ?_, fun y hy ↦ ?_⟩
  · rw [mem_cantorConstraintSeg_iff] at hp
    rw [Set.mem_Icc, cantorConstraintFwd_def]
    exact ⟨by linarith [hp.1], by linarith [hp.2.1]⟩
  · rw [← cantorConstraintInv_fwd hp.2.2, ← cantorConstraintInv_fwd hq.2.2, heq]
  · exact ⟨cantorConstraintInv j y, cantorConstraintInv_mem_seg_iff.mpr hy,
      cantorConstraintFwd_inv j y⟩

/-- For $1 \le j$, the forward map $U_j$ restricts to a bijection from
$\{ p \in S_j : -1/(2j) \le p_0 \le 1/2 - 1/(2j) \}$ onto $[0, 1]$. -/
theorem bijOn_cantorConstraintFwd_unitInterval {j : ℕ} (hj : 1 ≤ j) :
    Set.BijOn (cantorConstraintFwd j)
      {p ∈ cantorConstraintSeg j | -(1 / (2 * (j : ℝ))) ≤ p 0 ∧ p 0 ≤ 1 / 2 - 1 / (2 * (j : ℝ))}
      (Set.Icc 0 1) := by
  have hhalf : 1 / (2 * (j : ℝ)) = (1 / (j : ℝ)) / 2 := by ring
  refine ⟨fun p hp ↦ ?_, (bijOn_cantorConstraintFwd_seg j).injOn.mono (Set.sep_subset _ _),
    fun y hy ↦ ?_⟩
  · rcases hp with ⟨_, hlo, hhi⟩
    rw [hhalf] at hlo hhi
    rw [Set.mem_Icc, cantorConstraintFwd_def]
    exact ⟨by linarith, by linarith⟩
  · refine ⟨cantorConstraintInv j y, ⟨cantorConstraintInv_mem_seg_of_mem_Icc hj hy, ?_⟩,
      cantorConstraintFwd_inv j y⟩
    rw [cantorConstraintInv_apply_zero, hhalf]
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩

/-- Parallelogram identity along the $j$th constraint line: for all $x, y \in \mathbb{R}$,
$\rho(x, U_j^{-1}(y)) = \frac{(x - y)^2 + (x + 1/j)^2}{2}$. -/
theorem cantorPlanarSqDist_cantorConstraintInv (j : ℕ) (x y : ℝ) :
    cantorPlanarSqDist x (cantorConstraintInv j y) =
      ((x - y) ^ 2 + (x + 1 / (j : ℝ)) ^ 2) / 2 := by
  simp only [cantorPlanarSqDist_apply, cantorConstraintInv_apply_zero,
    cantorConstraintInv_apply_one]
  ring

/-- Specialization of the parallelogram identity at $y = x$:
$\rho(x, U_j^{-1}(x)) = (x + 1/j)^2 / 2$. -/
theorem cantorPlanarSqDist_cantorConstraintInv_self (j : ℕ) (x : ℝ) :
    cantorPlanarSqDist x (cantorConstraintInv j x) = (x + 1 / (j : ℝ)) ^ 2 / 2 := by
  rw [cantorPlanarSqDist_cantorConstraintInv]; ring

end PlanarGeometryAndConstraints

/-! ### Cantor Distribution, Similarity Words, and Dyadic Codebooks -/

section CantorDistributionAndCodebooks

/-- The classical Cantor probability distribution on $\mathbb{R}$, realized as the
Lebesgue--Stieltjes measure of the Cantor--Lebesgue function. -/
noncomputable def cantorProbMeasure : Measure ℝ :=
  TauCeti.cantorStieltjesFunction.measure

/-- Definitional unfolding of `MeasureTheory.cantorProbMeasure`. -/
theorem cantorProbMeasure_def : cantorProbMeasure = TauCeti.cantorStieltjesFunction.measure := rfl

/-- The Cantor distribution on $\mathbb{R}$ is a probability measure. -/
instance instIsProbabilityMeasureCantorProbMeasure : IsProbabilityMeasure cantorProbMeasure := by
  rw [cantorProbMeasure_def]; infer_instance

/-- The Cantor distribution on $\mathbb{R}$ is atomless. -/
instance instNullSingletonClassCantorProbMeasure : NullSingletonClass cantorProbMeasure := by
  rw [cantorProbMeasure_def]; infer_instance

@[simp, grind =] theorem cantorProbMeasure_cantorSet : cantorProbMeasure cantorSet = 1 :=
  cantorMeasure_cantorSet

@[simp, grind =] theorem cantorProbMeasure_compl_cantorSet : cantorProbMeasure cantorSetᶜ = 0 :=
  TauCeti.cantorStieltjesFunction_measure_compl_cantorSet

@[simp, grind =] theorem cantorProbMeasure_inter_cantorSet (s : Set ℝ) :
    cantorProbMeasure (cantorSet ∩ s) = cantorProbMeasure s :=
  cantorMeasure_inter_cantorSet s

@[simp, grind =] theorem cantorProbMeasure_cantorCylinder {k : ℕ} (w : Fin k → Bool) :
    cantorProbMeasure (cantorCylinder w) = ((2 : ℝ≥0∞) ^ k)⁻¹ :=
  cantorMeasure_cantorCylinder w

@[simp, grind =] theorem cantorProbMeasureReal_cantorCylinder {k : ℕ} (w : Fin k → Bool) :
    cantorProbMeasure.real (cantorCylinder w) = ((2 : ℝ) ^ k)⁻¹ :=
  cantorMeasureReal_cantorCylinder w

/-- Pushforward of the Cantor probability measure to $\mathbb{R} \times \{0\} \subseteq
\mathbb{R}^2$. -/
noncomputable def planarCantorMeasure : Measure (EuclideanSpace ℝ (Fin 2)) :=
  cantorProbMeasure.map cantorAxisEmbed

/-- Definitional unfolding of `MeasureTheory.planarCantorMeasure`. -/
theorem planarCantorMeasure_def : planarCantorMeasure = cantorProbMeasure.map cantorAxisEmbed := rfl

/-- The planar Cantor distribution is a probability measure on $\mathbb{R}^2$. -/
instance instIsProbabilityMeasurePlanarCantorMeasure :
    IsProbabilityMeasure planarCantorMeasure where
  measure_univ := by
    rw [planarCantorMeasure_def, Measure.map_apply measurable_cantorAxisEmbed MeasurableSet.univ,
      Set.preimage_univ, measure_univ]

/-- Evaluation of `planarCantorMeasure` on Borel measurable subsets of $\mathbb{R}^2$ via preimage
under the horizontal-axis embedding. -/
theorem planarCantorMeasure_apply {s : Set (EuclideanSpace ℝ (Fin 2))} (hs : MeasurableSet s) :
    planarCantorMeasure s = cantorProbMeasure (cantorAxisEmbed ⁻¹' s) :=
  Measure.map_apply measurable_cantorAxisEmbed hs

/-- For any nonempty finite codebook $\alpha \subseteq \mathbb{R}^2$, the planar distortion of
`planarCantorMeasure` equals $\int \min_{a \in \alpha} \rho(x, a) \, dP(x)$. -/
theorem planarDistortion_planarCantorMeasure {α : Finset (EuclideanSpace ℝ (Fin 2))}
    (hα : α.Nonempty) :
    planarDistortion planarCantorMeasure α =
      ∫ x, α.inf' hα (fun a ↦ cantorPlanarSqDist x a) ∂cantorProbMeasure := by
  rw [planarDistortion_of_nonempty _ hα, planarCantorMeasure_def]
  have hcont :
      Continuous (fun z : EuclideanSpace ℝ (Fin 2) ↦ α.inf' hα (fun a ↦ dist z a ^ 2)) := by
    induction hα using Finset.Nonempty.cons_induction with
    | singleton a =>
      have heq : (fun z : EuclideanSpace ℝ (Fin 2) ↦ ({a} : Finset _).inf'
          (Finset.singleton_nonempty a) (fun b ↦ dist z b ^ 2)) = fun z ↦ dist z a ^ 2 := by
        funext z; exact Finset.inf'_singleton _
      rw [heq]
      exact (continuous_euclidean_dist_const a).pow 2
    | cons a s ha hs ih =>
      have heq : (fun z : EuclideanSpace ℝ (Fin 2) ↦ (Finset.cons a s ha).inf'
          (Finset.cons_nonempty ha) (fun b ↦ dist z b ^ 2)) =
          fun z ↦ min (dist z a ^ 2) (s.inf' hs (fun b ↦ dist z b ^ 2)) := by
        funext z; exact Finset.inf'_cons hs _
      rw [heq]
      exact ((continuous_euclidean_dist_const a).pow 2).min ih
  rw [integral_map measurable_cantorAxisEmbed.aemeasurable hcont.aestronglyMeasurable]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  congr 1 with a
  exact dist_cantorAxisEmbed_sq x a

/-- Left contractive similarity $T_1(x) = x / 3$ generating the middle-thirds Cantor set. -/
noncomputable def cantorSim₁ (x : ℝ) : ℝ := x / 3

/-- Definitional unfolding of `MeasureTheory.cantorSim₁`. -/
theorem cantorSim₁_def (x : ℝ) : cantorSim₁ x = x / 3 := rfl

@[simp, grind =] theorem cantorSim₁_apply (x : ℝ) : cantorSim₁ x = x / 3 := rfl

/-- The left Cantor similarity $T_1$ is continuous. -/
@[fun_prop] theorem continuous_cantorSim₁ : Continuous cantorSim₁ := continuous_id.div_const 3

/-- The left Cantor similarity $T_1$ is Borel measurable. -/
@[fun_prop]
theorem measurable_cantorSim₁ : Measurable cantorSim₁ := continuous_cantorSim₁.measurable

/-- Right contractive similarity $T_2(x) = x / 3 + 2 / 3$ generating the middle-thirds Cantor
set. -/
noncomputable def cantorSim₂ (x : ℝ) : ℝ := x / 3 + 2 / 3

/-- Definitional unfolding of `MeasureTheory.cantorSim₂`. -/
theorem cantorSim₂_def (x : ℝ) : cantorSim₂ x = x / 3 + 2 / 3 := rfl

@[simp, grind =] theorem cantorSim₂_apply (x : ℝ) : cantorSim₂ x = x / 3 + 2 / 3 := rfl

/-- The right Cantor similarity $T_2$ is continuous. -/
@[fun_prop] theorem continuous_cantorSim₂ : Continuous cantorSim₂ :=
  (continuous_id.div_const 3).add continuous_const

/-- The right Cantor similarity $T_2$ is Borel measurable. -/
@[fun_prop]
theorem measurable_cantorSim₂ : Measurable cantorSim₂ := continuous_cantorSim₂.measurable

/-- Finite set of all binary words in `List Bool` of length $k$, where `false` encodes symbol $1$
and `true` encodes symbol $2$. -/
def cantorWordsOfLen : ℕ → Finset (List Bool)
  | 0 => {[]}
  | k + 1 =>
    (cantorWordsOfLen k).map ⟨List.cons false, List.cons_injective⟩ ∪
      (cantorWordsOfLen k).map ⟨List.cons true, List.cons_injective⟩

/-- Unfolding of `cantorWordsOfLen` at length $0$. -/
theorem cantorWordsOfLen_zero : cantorWordsOfLen 0 = {[]} := rfl

/-- Recursive unfolding of `cantorWordsOfLen` at length $k + 1$. -/
theorem cantorWordsOfLen_succ (k : ℕ) : cantorWordsOfLen (k + 1) =
      (cantorWordsOfLen k).map ⟨List.cons false, List.cons_injective⟩ ∪
        (cantorWordsOfLen k).map ⟨List.cons true, List.cons_injective⟩ := rfl

@[simp, grind =] theorem mem_cantorWordsOfLen_iff {k : ℕ} {σ : List Bool} :
    σ ∈ cantorWordsOfLen k ↔ σ.length = k := by
  induction k generalizing σ with
  | zero => simp [cantorWordsOfLen_zero]
  | succ k ih =>
    rw [cantorWordsOfLen_succ, Finset.mem_union, Finset.mem_map, Finset.mem_map]
    cases σ with
    | nil => simp
    | cons b τ => cases b <;> simp [ih]

@[simp, grind =] theorem card_cantorWordsOfLen (k : ℕ) : (cantorWordsOfLen k).card = 2 ^ k := by
  induction k with
  | zero => simp [cantorWordsOfLen_zero]
  | succ k ih =>
    rw [cantorWordsOfLen_succ, Finset.card_union_of_disjoint]
    · simp only [Finset.card_map, ih]; ring
    · rw [Finset.disjoint_left]
      intro σ h₁ h₂
      rcases Finset.mem_map.mp h₁ with ⟨τ₁, _, hτ₁⟩
      rcases Finset.mem_map.mp h₂ with ⟨τ₂, _, hτ₂⟩
      exact Bool.false_ne_true (List.cons.inj (hτ₁.trans hτ₂.symm)).1

/-- Iterated similarity map $T_\sigma : \mathbb{R} \to \mathbb{R}$ associated with a finite binary
word $\sigma$. -/
noncomputable def cantorWordMap : List Bool → ℝ → ℝ
  | [] => id
  | false :: σ => cantorSim₁ ∘ cantorWordMap σ
  | true :: σ => cantorSim₂ ∘ cantorWordMap σ

@[simp, grind =] theorem cantorWordMap_nil (x : ℝ) : cantorWordMap [] x = x := rfl

@[simp, grind =] theorem cantorWordMap_cons_false (σ : List Bool) (x : ℝ) :
    cantorWordMap (false :: σ) x = cantorSim₁ (cantorWordMap σ x) := rfl

@[simp, grind =] theorem cantorWordMap_cons_true (σ : List Bool) (x : ℝ) :
    cantorWordMap (true :: σ) x = cantorSim₂ (cantorWordMap σ x) := rfl

@[simp, grind =] theorem cantorWordMap_append (σ τ : List Bool) (x : ℝ) :
    cantorWordMap (σ ++ τ) x = cantorWordMap σ (cantorWordMap τ x) := by
  induction σ with
  | nil => rfl
  | cons b σ ih => cases b <;> simp [ih]

/-- For every binary word $\sigma$, the iterated similarity $T_\sigma$ is continuous. -/
@[fun_prop] theorem continuous_cantorWordMap (σ : List Bool) : Continuous (cantorWordMap σ) := by
  induction σ with
  | nil => exact continuous_id
  | cons b σ ih =>
    cases b
    · exact continuous_cantorSim₁.comp ih
    · exact continuous_cantorSim₂.comp ih

/-- For every binary word $\sigma$, the iterated similarity $T_\sigma$ is Borel measurable. -/
@[fun_prop] theorem measurable_cantorWordMap (σ : List Bool) : Measurable (cantorWordMap σ) :=
  (continuous_cantorWordMap σ).measurable

/-- Indexing function `Fin σ.length → Bool` reading the letters of a binary word $\sigma$. -/
def cantorWordToFin (σ : List Bool) : Fin σ.length → Bool := fun i ↦ σ.get i

/-- Definitional unfolding of `MeasureTheory.cantorWordToFin`. -/
theorem cantorWordToFin_def (σ : List Bool) : cantorWordToFin σ = fun i ↦ σ.get i := rfl

@[simp, grind =] theorem cantorWordToFin_apply (σ : List Bool) (i : Fin σ.length) :
    cantorWordToFin σ i = σ.get i := rfl

/-- Canonical equivalence between the subtype of binary words of length $k$ in `cantorWordsOfLen k`
and functions `Fin k → Bool`. -/
def cantorWordsOfLenEquivFin (k : ℕ) : {σ // σ ∈ cantorWordsOfLen k} ≃ (Fin k → Bool) where
  toFun := fun ⟨σ, hσ⟩ i ↦ σ.get (i.cast (mem_cantorWordsOfLen_iff.mp hσ).symm)
  invFun := fun w ↦ ⟨List.ofFn w, mem_cantorWordsOfLen_iff.mpr List.length_ofFn⟩
  left_inv := fun ⟨σ, hσ⟩ ↦ by
    ext1
    have hlen : σ.length = k := mem_cantorWordsOfLen_iff.mp hσ
    refine List.ext_get (by simp [hlen]) fun n hn₁ hn₂ ↦ ?_
    simp
  right_inv := fun w ↦ by funext i; simp

@[simp, grind =]
theorem cantorWordsOfLenEquivFin_apply (k : ℕ) (σ : {σ // σ ∈ cantorWordsOfLen k}) (i : Fin k) :
    cantorWordsOfLenEquivFin k σ i =
      σ.1.get (i.cast (mem_cantorWordsOfLen_iff.mp σ.2).symm) := rfl

@[simp, grind =] theorem coe_cantorWordsOfLenEquivFin_symm_apply (k : ℕ) (w : Fin k → Bool) :
    ((cantorWordsOfLenEquivFin k).symm w : List Bool) = List.ofFn w := rfl

private lemma cantorWordVal_cantorWordToFin_cons (b : Bool) (σ : List Bool) :
    cantorWordVal (cantorWordToFin (b :: σ)) =
      (if b then (2 : ℝ) else 0) / 3 + cantorWordVal (cantorWordToFin σ) / 3 := by
  rw [cantorWordVal_def, cantorWordVal_def]
  dsimp only [List.length_cons]
  rw [Fin.sum_univ_succ]
  congr 1
  · simp only [cantorWordToFin_apply, Fin.val_zero, zero_add, pow_one]
    rfl
  · rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [cantorWordToFin_apply, Fin.val_succ, pow_succ, div_div]
    rfl

/-- Explicit affine formula $T_\sigma(x) = \mathrm{cantorWordVal}(\sigma) + x / 3^{|\sigma|}$ for
the iterated Cantor similarity map. -/
theorem cantorWordMap_eq_cantorWordVal_add (σ : List Bool) (x : ℝ) :
    cantorWordMap σ x = cantorWordVal (cantorWordToFin σ) + x / (3 : ℝ) ^ σ.length := by
  induction σ with
  | nil => simp
  | cons b σ ih =>
    rw [cantorWordVal_cantorWordToFin_cons]
    cases b <;> simp only [cantorWordMap_cons_false, cantorWordMap_cons_true, cantorSim₁_apply,
      cantorSim₂_apply, ih, List.length_cons, pow_succ, Bool.false_eq_true, ↓reduceIte] <;> ring

/-- Basic Cantor interval $J_\sigma = T_\sigma([0, 1])$ at word $\sigma$. -/
noncomputable def cantorBasicInterval (σ : List Bool) : Set ℝ :=
  cantorWordMap σ '' Set.Icc 0 1

/-- Definitional unfolding of `MeasureTheory.cantorBasicInterval`. -/
theorem cantorBasicInterval_def (σ : List Bool) :
    cantorBasicInterval σ = cantorWordMap σ '' Set.Icc 0 1 := rfl

/-- Every basic Cantor interval $J_\sigma$ coincides with the ternary cylinder
`cantorCylinder (cantorWordToFin σ)`. -/
theorem cantorBasicInterval_eq_cantorCylinder (σ : List Bool) :
    cantorBasicInterval σ = cantorCylinder (cantorWordToFin σ) := by
  ext x
  rw [cantorBasicInterval_def, cantorCylinder_def, Set.mem_image, Set.mem_Icc]
  have hpow : (0 : ℝ) < (3 : ℝ) ^ σ.length := by positivity
  constructor
  · rintro ⟨t, ⟨ht₀, ht₁⟩, rfl⟩
    rw [cantorWordMap_eq_cantorWordVal_add]
    refine ⟨le_add_of_nonneg_right (div_nonneg ht₀ hpow.le), add_le_add_right ?_ _⟩
    simpa only [one_div] using div_le_div_of_nonneg_right ht₁ hpow.le
  · rintro ⟨hlo, hhi⟩
    refine ⟨(x - cantorWordVal (cantorWordToFin σ)) * (3 : ℝ) ^ σ.length, ⟨?_, ?_⟩, ?_⟩
    · exact mul_nonneg (sub_nonneg.mpr hlo) hpow.le
    · have hsub : x - cantorWordVal (cantorWordToFin σ) ≤ ((3 : ℝ) ^ σ.length)⁻¹ := by linarith
      calc (x - cantorWordVal (cantorWordToFin σ)) * (3 : ℝ) ^ σ.length
          ≤ ((3 : ℝ) ^ σ.length)⁻¹ * (3 : ℝ) ^ σ.length :=
            mul_le_mul_of_nonneg_right hsub hpow.le
        _ = 1 := inv_mul_cancel₀ hpow.ne'
    · rw [cantorWordMap_eq_cantorWordVal_add, mul_div_cancel_right₀ _ hpow.ne', add_sub_cancel]

@[simp, grind =] theorem cantorBasicInterval_nil : cantorBasicInterval [] = Set.Icc 0 1 := by
  ext x; simp [cantorBasicInterval_def]

/-- Every basic Cantor interval $J_\sigma$ is Borel measurable. -/
theorem measurableSet_cantorBasicInterval (σ : List Bool) :
    MeasurableSet (cantorBasicInterval σ) := by
  rw [cantorBasicInterval_eq_cantorCylinder]
  exact measurableSet_cantorCylinder _

@[simp, grind =] theorem cantorProbMeasure_cantorBasicInterval (σ : List Bool) :
    cantorProbMeasure (cantorBasicInterval σ) = ((2 : ℝ≥0∞) ^ σ.length)⁻¹ := by
  rw [cantorBasicInterval_eq_cantorCylinder, cantorProbMeasure_cantorCylinder]

@[simp, grind =] theorem cantorProbMeasureReal_cantorBasicInterval (σ : List Bool) :
    cantorProbMeasure.real (cantorBasicInterval σ) = ((2 : ℝ) ^ σ.length)⁻¹ := by
  rw [cantorBasicInterval_eq_cantorCylinder, cantorProbMeasureReal_cantorCylinder]

/-- For a word $\sigma$ of length $k$, the ternary cylinder of `cantorWordToFin σ` equals that of
`cantorWordsOfLenEquivFin k ⟨σ, hσ⟩`. -/
theorem cantorCylinder_cantorWordsOfLenEquivFin {k : ℕ} {σ : List Bool}
    (hσ : σ ∈ cantorWordsOfLen k) :
    cantorCylinder (cantorWordToFin σ) =
      cantorCylinder (cantorWordsOfLenEquivFin k ⟨σ, hσ⟩) := by
  have hlen : σ.length = k := mem_cantorWordsOfLen_iff.mp hσ
  subst hlen
  rfl

/-- Distinct words of the same length $k$ have disjoint basic Cantor intervals. -/
theorem disjoint_cantorBasicInterval_of_ne {k : ℕ} {σ τ : List Bool}
    (hσ : σ ∈ cantorWordsOfLen k) (hτ : τ ∈ cantorWordsOfLen k) (hne : σ ≠ τ) :
    Disjoint (cantorBasicInterval σ) (cantorBasicInterval τ) := by
  rw [cantorBasicInterval_eq_cantorCylinder, cantorBasicInterval_eq_cantorCylinder,
    cantorCylinder_cantorWordsOfLenEquivFin hσ, cantorCylinder_cantorWordsOfLenEquivFin hτ]
  refine disjoint_cantorCylinder_of_ne fun heq ↦ hne ?_
  exact congrArg Subtype.val ((cantorWordsOfLenEquivFin k).injective heq)

/-- Variance $V = \int (x - 1/2)^2 \, dP(x)$ of the Cantor probability distribution. -/
noncomputable def cantorVariance : ℝ :=
  ∫ x, (x - 1 / 2) ^ 2 ∂cantorProbMeasure

/-- Definitional unfolding of `MeasureTheory.cantorVariance`. -/
theorem cantorVariance_def : cantorVariance = ∫ x, (x - 1 / 2) ^ 2 ∂cantorProbMeasure := rfl

/-- Conditional expectation $E(X \mid X \in A) = P(A)^{-1} \int_A x \, dP(x)$ of the Cantor
distribution on a set $A \subseteq \mathbb{R}$. -/
noncomputable def cantorCondMean (A : Set ℝ) : ℝ :=
  (cantorProbMeasure.real A)⁻¹ * ∫ x in A, x ∂cantorProbMeasure

/-- Definitional unfolding of `MeasureTheory.cantorCondMean`. -/
theorem cantorCondMean_def (A : Set ℝ) :
    cantorCondMean A = (cantorProbMeasure.real A)⁻¹ * ∫ x in A, x ∂cantorProbMeasure := rfl

/-- Conditional mean $a(\sigma) = E(X \mid X \in J_\sigma)$ of the Cantor distribution on the basic
interval $J_\sigma$. -/
noncomputable def cantorWordMean (σ : List Bool) : ℝ :=
  cantorCondMean (cantorBasicInterval σ)

/-- Definitional unfolding of `MeasureTheory.cantorWordMean`. -/
theorem cantorWordMean_def (σ : List Bool) :
    cantorWordMean σ = cantorCondMean (cantorBasicInterval σ) := rfl

/-- Dyadic level $\ell(n) = \lfloor \log_2 n \rfloor$ satisfying $2^{\ell(n)} \le n < 2^{\ell(n)+1}$
for $n \ge 1$. -/
def cantorDyadicLevel (n : ℕ) : ℕ := Nat.log 2 n

/-- Definitional unfolding of `MeasureTheory.cantorDyadicLevel`. -/
theorem cantorDyadicLevel_def (n : ℕ) : cantorDyadicLevel n = Nat.log 2 n := rfl

/-- For every $n \ge 1$, the dyadic level $\ell(n)$ satisfies
$2^{\ell(n)} \le n < 2^{\ell(n)+1}$. -/
theorem two_pow_cantorDyadicLevel_le_and_lt {n : ℕ} (hn : 1 ≤ n) :
    2 ^ cantorDyadicLevel n ≤ n ∧ n < 2 ^ (cantorDyadicLevel n + 1) :=
  ⟨Nat.pow_log_le_self 2 (Nat.one_le_iff_ne_zero.mp hn),
    Nat.lt_pow_succ_log_self Nat.one_lt_two n⟩

/-- For every $n \ge 2$, the dyadic level satisfies $1 \le \ell(n)$. -/
theorem one_le_cantorDyadicLevel {n : ℕ} (hn : 2 ≤ n) : 1 ≤ cantorDyadicLevel n :=
  Nat.le_log_of_pow_le Nat.one_lt_two (by simpa using hn)

@[simp, grind =] theorem cantorDyadicLevel_two_pow (k : ℕ) : cantorDyadicLevel (2 ^ k) = k :=
  Nat.log_pow Nat.one_lt_two k

/-- Unconstrained Cantor codebook at level $n$ associated with a refined subset $I$ of words of
length $\ell(n)$, obtained by replacing each $\sigma \in I$ with its two children $\sigma 0$ and
$\sigma 1$. -/
noncomputable def cantorUnconstrainedCodebook (n : ℕ) (I : Finset (List Bool)) : Finset ℝ :=
  ((cantorWordsOfLen (cantorDyadicLevel n) \ I).image cantorWordMean) ∪
    (I.image fun σ ↦ cantorWordMean (σ ++ [false])) ∪
    (I.image fun σ ↦ cantorWordMean (σ ++ [true]))

/-- Definitional unfolding of `MeasureTheory.cantorUnconstrainedCodebook`. -/
theorem cantorUnconstrainedCodebook_def (n : ℕ) (I : Finset (List Bool)) :
    cantorUnconstrainedCodebook n I =
      ((cantorWordsOfLen (cantorDyadicLevel n) \ I).image cantorWordMean) ∪
        (I.image fun σ ↦ cantorWordMean (σ ++ [false])) ∪
        (I.image fun σ ↦ cantorWordMean (σ ++ [true])) := rfl

@[simp, grind =] theorem cantorUnconstrainedCodebook_empty (n : ℕ) :
    cantorUnconstrainedCodebook n ∅ =
      (cantorWordsOfLen (cantorDyadicLevel n)).image cantorWordMean := by
  simp [cantorUnconstrainedCodebook_def]

/-- Constrained Cantor codebook $\alpha_n(I) = U_n^{-1}(\mathrm{cantorUnconstrainedCodebook}(n, I))$
lying on the $n$th constraint segment $S_n$. -/
noncomputable def cantorConstrainedCodebook (n : ℕ) (I : Finset (List Bool)) :
    Finset (EuclideanSpace ℝ (Fin 2)) :=
  (cantorUnconstrainedCodebook n I).image (cantorConstraintInv n)

/-- Definitional unfolding of `MeasureTheory.cantorConstrainedCodebook`. -/
theorem cantorConstrainedCodebook_def (n : ℕ) (I : Finset (List Bool)) :
    cantorConstrainedCodebook n I =
      (cantorUnconstrainedCodebook n I).image (cantorConstraintInv n) := rfl

@[simp, grind =] theorem image_fwd_cantorConstrainedCodebook (n : ℕ) (I : Finset (List Bool)) :
    (cantorConstrainedCodebook n I).image (cantorConstraintFwd n) =
      cantorUnconstrainedCodebook n I := by
  rw [cantorConstrainedCodebook_def, Finset.image_image]
  have hcomp : cantorConstraintFwd n ∘ cantorConstraintInv n = id :=
    funext (cantorConstraintFwd_inv n)
  rw [hcomp, Finset.image_id]

/-- The constrained codebook $\alpha_n(I)$ has the same cardinality as the corresponding
unconstrained codebook. -/
@[simp, grind =] theorem card_cantorConstrainedCodebook (n : ℕ) (I : Finset (List Bool)) :
    (cantorConstrainedCodebook n I).card = (cantorUnconstrainedCodebook n I).card :=
  Finset.card_image_of_injective _ (cantorConstraintInv_injective n)

/-- Constraint-offset distortion sum separating constrained and unconstrained distortion for
$\alpha_n(I)$ across unrefined words in $\{0, 1\}^{\ell(n)} \setminus I$ and child pairs of words
in $I$. -/
noncomputable def cantorOffsetTerm (n : ℕ) (I : Finset (List Bool)) : ℝ :=
  (∑ σ ∈ cantorWordsOfLen (cantorDyadicLevel n) \ I,
      (1 / (2 : ℝ) ^ cantorDyadicLevel n) *
        cantorPlanarSqDist (cantorWordMean σ) (cantorConstraintInv n (cantorWordMean σ))) +
    ∑ σ ∈ I,
      (1 / (2 : ℝ) ^ (cantorDyadicLevel n + 1)) *
        (cantorPlanarSqDist (cantorWordMean (σ ++ [false]))
            (cantorConstraintInv n (cantorWordMean (σ ++ [false]))) +
          cantorPlanarSqDist (cantorWordMean (σ ++ [true]))
            (cantorConstraintInv n (cantorWordMean (σ ++ [true]))))

/-- Definitional unfolding of `MeasureTheory.cantorOffsetTerm`. -/
theorem cantorOffsetTerm_def (n : ℕ) (I : Finset (List Bool)) : cantorOffsetTerm n I =
      (∑ σ ∈ cantorWordsOfLen (cantorDyadicLevel n) \ I,
          (1 / (2 : ℝ) ^ cantorDyadicLevel n) *
            cantorPlanarSqDist (cantorWordMean σ) (cantorConstraintInv n (cantorWordMean σ))) +
        ∑ σ ∈ I,
          (1 / (2 : ℝ) ^ (cantorDyadicLevel n + 1)) *
            (cantorPlanarSqDist (cantorWordMean (σ ++ [false]))
                (cantorConstraintInv n (cantorWordMean (σ ++ [false]))) +
              cantorPlanarSqDist (cantorWordMean (σ ++ [true]))
                (cantorConstraintInv n (cantorWordMean (σ ++ [true])))) := rfl

@[simp, grind =] theorem cantorOffsetTerm_empty (n : ℕ) :
    cantorOffsetTerm n ∅ =
      ∑ σ ∈ cantorWordsOfLen (cantorDyadicLevel n),
        (1 / (2 : ℝ) ^ cantorDyadicLevel n) *
          cantorPlanarSqDist (cantorWordMean σ) (cantorConstraintInv n (cantorWordMean σ)) := by
  simp [cantorOffsetTerm_def]

end CantorDistributionAndCodebooks

end Papers.arxiv_2401_01958
