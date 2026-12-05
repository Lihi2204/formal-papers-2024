module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Swathi Shetty, B. R. Rakshith, Sayinath
   Udupa N. V., "On the $\mathcal{ABS}$ spectrum and energy of graphs", arXiv:2409.03287v1,
   https://arxiv.org/abs/2409.03287v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Lie.Generation
public import PaperLib.Combinatorics.Domination.Product
public import PaperLib.Combinatorics.TopologicalIndex.AtomBondConnectivity
public import PaperLib.Combinatorics.WeightedSpectrum.DegreeWeighted
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Star

import PaperLib.Combinatorics.SimpleGraph.DiamCritical
import PaperLib.Combinatorics.SimpleGraph.DistinctEigenvalues
import PaperLib.Combinatorics.TopologicalIndex.Ratio
import PaperLib.Combinatorics.WeightedSpectrum.Multipartite
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Spectrum

/-!
# $\mathcal{ABS}$ Matrix, Spectrum, Energy, Disjoint Unions, and Spectral Moments

Definitions and basic spectral theory (under standard Lean axioms) for the atom-bond
sum-connectivity ($\mathcal{ABS}$) matrix, topological indices, spectrum, energy, disjoint-union
graph families, connected-component decompositions, canonical graph family evaluations, and first/
second spectral moments.

## Main declarations

- **Degree-based weights**: `harmonicWeight`, `sumConnectivityWeight`, `absWeight`, with `_def`,
  `*_comm`, `*_nonneg`, positivity, monotonicity (`absWeight_le_of_le`, `absWeight_lt_of_lt`), and
  `absWeight_eq_sqrt_mul_sumConnectivityWeight`.
- **Graph invariants**: `harmonicIndex`, `sumConnectivityIndex`, `absIndex` (alongside upstream
  `SimpleGraph.abcIndex` and `SimpleGraph.randicIndex`), `absMatrix`, `sumConnectivityMatrix`,
  `abcMatrix`, `absEigenvalues`, `abcEigenvalues`, `absSpectralRadius`,
  `sumConnectivitySpectralRadius`, `absEnergy`, `abcEnergy`, `absEigenvalueFinset`, with `Iso.*`
  invariance and regular-graph scaling.
- **Disjoint-union families and decompositions**: `disjointCopies`, `pK2UnionqK1`,
  `pStarUnionqK2UnionrK1`, `pBipartiteUnionqK2UnionrK1`, binary sum and `disjointCopies` spectral
  formulas, and connected-component decomposition
  (`roots_charpoly_absMatrix_eq_sum_connectedComponents`).
- **Canonical family evaluations**: `⊥`, `⊤ : SimpleGraph (Fin n)` ($K_n$), `pK2UnionqK1`,
  `completeBipartiteGraph (Fin n₁) (Fin n₂)`, `SimpleGraph.starGraph (0 : Fin (d + 1))`,
  `SimpleGraph.pathGraph 3`, `pStarUnionqK2UnionrK1`, and `pBipartiteUnionqK2UnionrK1`.
- **First and second spectral moments**: `sum_absEigenvalues_eq_zero`,
  `sum_absEigenvalues_sq_eq`, `sum_lt_absEigenvalues_mul_eq`.

## Source correspondence

Corresponds to `abse.tex`:
- Section 1 (`\label{sec1}`): harmonic, sum-connectivity, $\mathcal{ABC}$, and $\mathcal{ABS}$
  weights, topological indices, matrices, eigenvalues, spectral radii, and energies.
- Section 2 (`\label{sec3}`), Proposition 2.1 (`\label{ABS prop1}`):
  `sum_absEigenvalues_eq_zero`, `sum_absEigenvalues_sq_eq`, and `sum_lt_absEigenvalues_mul_eq`.
-/

@[expose] public section

open scoped Matrix Polynomial

namespace Papers.arxiv_2409_03287

open SimpleGraph

/-! ### 0. Decidable Adjacency Instances -/

/-- Decidable adjacency instance for `SimpleGraph.sigmaGraph`. -/
scoped instance instDecidableRelSigmaGraphAdj {ι : Type*} {W : ι → Type*} [DecidableEq ι]
    (G : ∀ i, SimpleGraph (W i)) [∀ i, DecidableRel (G i).Adj] :
    DecidableRel (SimpleGraph.sigmaGraph G).Adj
  | ⟨i, u⟩, ⟨j, v⟩ =>
    if hij : i = j then
      by
        subst hij
        exact decidable_of_iff ((G i).Adj u v) (sigmaGraph_adj_mk_mk G u v).symm
    else
      isFalse (sigmaGraph_adj_of_fst_ne G hij)

/-- Decidable adjacency instance for `completeBipartiteGraph`. -/
scoped instance instDecidableRelCompleteBipartiteGraphAdj (V W : Type*) :
    DecidableRel (completeBipartiteGraph V W).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u.isLeft ∧ v.isRight ∨ u.isRight ∧ v.isLeft))

/-! ### 1. Degree-Based Weight Functions -/

section Weights

/-- The harmonic degree weight $\phi_H(x, y) = \frac{2}{x + y}$. -/
noncomputable def harmonicWeight (x y : ℝ) : ℝ := 2 / (x + y)

theorem harmonicWeight_def (x y : ℝ) : harmonicWeight x y = 2 / (x + y) := rfl

theorem harmonicWeight_comm (x y : ℝ) : harmonicWeight x y = harmonicWeight y x := by
  rw [harmonicWeight_def, harmonicWeight_def, add_comm]

theorem harmonicWeight_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ harmonicWeight x y := by
  rw [harmonicWeight_def]; positivity

theorem harmonicWeight_pos {x y : ℝ} (h : 0 < x + y) : 0 < harmonicWeight x y := by
  rw [harmonicWeight_def]; positivity

@[simp]
theorem harmonicWeight_self (d : ℝ) : harmonicWeight d d = 1 / d := by
  rw [harmonicWeight_def]
  by_cases hd : d = 0
  · subst hd; simp
  · rw [show d + d = 2 * d by ring]; field_simp [hd]

/-- The sum-connectivity degree weight $\phi_\chi(x, y) = \frac{1}{\sqrt{x + y}}$. -/
noncomputable def sumConnectivityWeight (x y : ℝ) : ℝ := 1 / Real.sqrt (x + y)

theorem sumConnectivityWeight_def (x y : ℝ) :
    sumConnectivityWeight x y = 1 / Real.sqrt (x + y) := rfl

theorem sumConnectivityWeight_comm (x y : ℝ) :
    sumConnectivityWeight x y = sumConnectivityWeight y x := by
  rw [sumConnectivityWeight_def, sumConnectivityWeight_def, add_comm]

theorem sumConnectivityWeight_nonneg (x y : ℝ) : 0 ≤ sumConnectivityWeight x y := by
  rw [sumConnectivityWeight_def]; positivity

theorem sumConnectivityWeight_pos {x y : ℝ} (h : 0 < x + y) : 0 < sumConnectivityWeight x y := by
  rw [sumConnectivityWeight_def]
  exact one_div_pos.mpr (Real.sqrt_pos.mpr h)

/-- The atom-bond sum-connectivity ($\mathcal{ABS}$) degree weight
$\phi_{\mathrm{ABS}}(x, y) = \sqrt{\frac{x + y - 2}{x + y}}$. -/
noncomputable def absWeight (x y : ℝ) : ℝ := Real.sqrt ((x + y - 2) / (x + y))

theorem absWeight_def (x y : ℝ) : absWeight x y = Real.sqrt ((x + y - 2) / (x + y)) := rfl

theorem absWeight_comm (x y : ℝ) : absWeight x y = absWeight y x := by
  rw [absWeight_def, absWeight_def, add_comm]

theorem absWeight_nonneg (x y : ℝ) : 0 ≤ absWeight x y :=
  Real.sqrt_nonneg _

theorem absWeight_pos {x y : ℝ} (h : 2 < x + y) : 0 < absWeight x y := by
  rw [absWeight_def]
  exact Real.sqrt_pos.mpr (div_pos (by linarith) (by linarith))

@[simp]
theorem absWeight_eq_zero_of_add_eq_two {x y : ℝ} (h : x + y = 2) : absWeight x y = 0 := by
  rw [absWeight_def, h]; simp

theorem absWeight_one_one : absWeight 1 1 = 0 :=
  absWeight_eq_zero_of_add_eq_two (by norm_num)

@[simp]
theorem absWeight_self (d : ℝ) : absWeight d d = Real.sqrt ((d - 1) / d) := by
  rw [absWeight_def]
  by_cases hd : d = 0
  · subst hd; simp
  · rw [show d + d - 2 = 2 * (d - 1) by ring, show d + d = 2 * d by ring,
      mul_div_mul_left _ _ two_ne_zero]

theorem absWeight_sq_of_two_le {x y : ℝ} (h : 2 ≤ x + y) :
    absWeight x y ^ 2 = (x + y - 2) / (x + y) := by
  rw [absWeight_def]
  exact Real.sq_sqrt (div_nonneg (by linarith) (by linarith))

theorem absWeight_sq_eq_one_sub_harmonicWeight {x y : ℝ} (h : 2 ≤ x + y) :
    absWeight x y ^ 2 = 1 - harmonicWeight x y := by
  rw [absWeight_sq_of_two_le h, harmonicWeight_def]
  have hpos : x + y ≠ 0 := by linarith
  field_simp [hpos]

theorem absWeight_le_one {x y : ℝ} (h : 0 ≤ x + y) : absWeight x y ≤ 1 := by
  rw [absWeight_def, Real.sqrt_le_one]
  rcases eq_or_lt_of_le h with h0 | hpos
  · rw [← h0, div_zero]; norm_num
  · rw [div_le_one hpos]; linarith

theorem absWeight_lt_one {x y : ℝ} (h : 0 < x + y) : absWeight x y < 1 := by
  rw [absWeight_def, Real.sqrt_lt' one_pos, one_pow, div_lt_one h]
  linarith

private lemma sub_two_div_le_of_pos {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    (s - 2) / s ≤ (t - 2) / t := by
  have ht : 0 < t := lt_of_lt_of_le hs hst
  rw [div_le_div_iff₀ hs ht]
  nlinarith

private lemma sub_two_div_lt_of_pos {s t : ℝ} (hs : 0 < s) (hst : s < t) :
    (s - 2) / s < (t - 2) / t := by
  have ht : 0 < t := hs.trans hst
  rw [div_lt_div_iff₀ hs ht]
  nlinarith

theorem absWeight_le_of_le {a b c d : ℝ} (hab : 0 < a + b) (hle : a + b ≤ c + d) :
    absWeight a b ≤ absWeight c d := by
  rw [absWeight_def, absWeight_def]
  exact Real.sqrt_le_sqrt (sub_two_div_le_of_pos hab hle)

theorem absWeight_lt_of_lt {a b c d : ℝ} (hab : 2 ≤ a + b) (hlt : a + b < c + d) :
    absWeight a b < absWeight c d := by
  rw [absWeight_def, absWeight_def]
  exact Real.sqrt_lt_sqrt (div_nonneg (by linarith) (by linarith))
    (sub_two_div_lt_of_pos (by linarith) hlt)

theorem absWeight_eq_sqrt_mul_sumConnectivityWeight {x y : ℝ} (h : 0 ≤ x + y) :
    absWeight x y = Real.sqrt (x + y - 2) * sumConnectivityWeight x y := by
  rw [absWeight_def, sumConnectivityWeight_def, Real.sqrt_div' _ h, one_div, div_eq_mul_inv]

end Weights

/-! ### 2. Graph Topological Indices, Weighted Matrices, Spectra, and Energies -/

section GraphInvariants

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The **harmonic index** $H(G) = \sum_{uv \in E(G)} \frac{2}{d_u + d_v}$. -/
noncomputable def harmonicIndex : ℝ := G.degreeTopologicalIndex harmonicWeight

/-- The **sum-connectivity index** $\chi(G) = \sum_{uv \in E(G)} \frac{1}{\sqrt{d_u + d_v}}$. -/
noncomputable def sumConnectivityIndex : ℝ := G.degreeTopologicalIndex sumConnectivityWeight

/-- The **atom-bond sum-connectivity ($\mathcal{ABS}$) index**
$\mathcal{ABS}(G) = \sum_{uv \in E(G)} \sqrt{\frac{d_u + d_v - 2}{d_u + d_v}}$. -/
noncomputable def absIndex : ℝ := G.degreeTopologicalIndex absWeight

theorem harmonicIndex_def : harmonicIndex G = G.degreeTopologicalIndex harmonicWeight := rfl

theorem sumConnectivityIndex_def :
    sumConnectivityIndex G = G.degreeTopologicalIndex sumConnectivityWeight := rfl

theorem absIndex_def : absIndex G = G.degreeTopologicalIndex absWeight := rfl

theorem harmonicIndex_nonneg : 0 ≤ harmonicIndex G := by
  rw [harmonicIndex_def, degreeTopologicalIndex_def]
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ ?_)
  split_ifs
  · exact harmonicWeight_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · exact le_rfl

theorem sumConnectivityIndex_nonneg : 0 ≤ sumConnectivityIndex G := by
  rw [sumConnectivityIndex_def, degreeTopologicalIndex_def]
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ ?_)
  split_ifs <;> [exact sumConnectivityWeight_nonneg _ _; exact le_rfl]

theorem absIndex_nonneg : 0 ≤ absIndex G := by
  rw [absIndex_def, degreeTopologicalIndex_def]
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ ?_)
  split_ifs <;> [exact absWeight_nonneg _ _; exact le_rfl]

theorem harmonicIndex_eq_sum_edgeFinset :
    harmonicIndex G =
      ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v ↦ harmonicWeight (G.degree u) (G.degree v),
        fun _ _ ↦ harmonicWeight_comm _ _⟩ e :=
  G.degreeTopologicalIndex_eq_sum_edgeFinset harmonicWeight harmonicWeight_comm

theorem absIndex_eq_sum_edgeFinset :
    absIndex G =
      ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v ↦ absWeight (G.degree u) (G.degree v),
        fun _ _ ↦ absWeight_comm _ _⟩ e :=
  G.degreeTopologicalIndex_eq_sum_edgeFinset absWeight absWeight_comm

theorem harmonicIndex_eq_of_isRegularOfDegree {d : ℕ} (hreg : G.IsRegularOfDegree d) :
    harmonicIndex G = (G.edgeFinset.card : ℝ) * harmonicWeight d d :=
  G.degreeTopologicalIndex_eq_card_edgeFinset_mul_of_isRegularOfDegree harmonicWeight hreg

theorem absIndex_eq_of_isRegularOfDegree {d : ℕ} (hreg : G.IsRegularOfDegree d) :
    absIndex G = (G.edgeFinset.card : ℝ) * absWeight d d :=
  G.degreeTopologicalIndex_eq_card_edgeFinset_mul_of_isRegularOfDegree absWeight hreg

/-- The **$\mathcal{ABS}$ matrix** $\mathcal{AS}(G)$ of a finite simple graph `G`. -/
noncomputable def absMatrix : Matrix V V ℝ := G.weightedAdjMatrix absWeight

/-- The **sum-connectivity matrix** $\mathcal{S}(G)$ of a finite simple graph `G`. -/
noncomputable def sumConnectivityMatrix : Matrix V V ℝ :=
  G.weightedAdjMatrix sumConnectivityWeight

/-- The **$\mathcal{ABC}$ matrix** of a finite simple graph `G`. -/
noncomputable def abcMatrix : Matrix V V ℝ := G.weightedAdjMatrix SimpleGraph.abcWeight

theorem absMatrix_def : absMatrix G = G.weightedAdjMatrix absWeight := rfl

theorem sumConnectivityMatrix_def :
    sumConnectivityMatrix G = G.weightedAdjMatrix sumConnectivityWeight := rfl

theorem abcMatrix_def : abcMatrix G = G.weightedAdjMatrix SimpleGraph.abcWeight := rfl

@[simp, grind =]
theorem absMatrix_apply (u v : V) :
    absMatrix G u v = if G.Adj u v then absWeight (G.degree u) (G.degree v) else 0 := rfl

@[simp, grind =]
theorem sumConnectivityMatrix_apply (u v : V) :
    sumConnectivityMatrix G u v =
      if G.Adj u v then sumConnectivityWeight (G.degree u) (G.degree v) else 0 := rfl

@[simp, grind =]
theorem abcMatrix_apply (u v : V) :
    abcMatrix G u v =
      if G.Adj u v then SimpleGraph.abcWeight (G.degree u) (G.degree v) else 0 := rfl

theorem absMatrix_apply_self (u : V) : absMatrix G u u = 0 := by simp

@[simp]
theorem trace_absMatrix : (absMatrix G).trace = 0 :=
  G.trace_weightedAdjMatrix absWeight

theorem isSymm_absMatrix : (absMatrix G).IsSymm :=
  G.isSymm_weightedAdjMatrix absWeight absWeight_comm

theorem isHermitian_absMatrix : (absMatrix G).IsHermitian :=
  G.isHermitian_weightedAdjMatrix absWeight absWeight_comm

theorem isHermitian_sumConnectivityMatrix : (sumConnectivityMatrix G).IsHermitian :=
  G.isHermitian_weightedAdjMatrix sumConnectivityWeight sumConnectivityWeight_comm

theorem isHermitian_abcMatrix : (abcMatrix G).IsHermitian :=
  G.isHermitian_weightedAdjMatrix SimpleGraph.abcWeight SimpleGraph.abcWeight_comm

theorem absMatrix_eq_smul_adjMatrix_of_isRegularOfDegree {d : ℕ}
    (hreg : G.IsRegularOfDegree d) :
    absMatrix G = absWeight d d • G.adjMatrix ℝ :=
  G.weightedAdjMatrix_eq_smul_adjMatrix_of_isRegularOfDegree absWeight hreg

section SpectrumAndEnergy

variable [DecidableEq V]

/-- The ordered real eigenvalues $\eta_1 \ge \eta_2 \ge \cdots \ge \eta_n$ of $\mathcal{AS}(G)$. -/
noncomputable def absEigenvalues : Fin (Fintype.card V) → ℝ :=
  G.weightedAdjEigenvalues absWeight absWeight_comm

/-- The ordered real eigenvalues of the $\mathcal{ABC}$ matrix of `G`. -/
noncomputable def abcEigenvalues : Fin (Fintype.card V) → ℝ :=
  G.weightedAdjEigenvalues SimpleGraph.abcWeight SimpleGraph.abcWeight_comm

/-- The **$\mathcal{ABS}$ spectral radius** $\eta_1(G)$ of a nonempty finite simple graph `G`. -/
noncomputable def absSpectralRadius [Nonempty V] : ℝ :=
  G.weightedSpectralRadius absWeight absWeight_comm

/-- The spectral radius of the sum-connectivity matrix $\mathcal{S}(G)$. -/
noncomputable def sumConnectivitySpectralRadius [Nonempty V] : ℝ :=
  G.weightedSpectralRadius sumConnectivityWeight sumConnectivityWeight_comm

/-- The **$\mathcal{ABS}$ energy** $\mathcal{E}_{\mathcal{ABS}}(G) = \sum_{i=1}^n |\eta_i|$. -/
noncomputable def absEnergy : ℝ := G.degreeWeightedEnergy absWeight

/-- The **$\mathcal{ABC}$ energy** $\mathcal{E}_{\mathcal{ABC}}(G)$. -/
noncomputable def abcEnergy : ℝ := G.degreeWeightedEnergy SimpleGraph.abcWeight

/-- The finite set of distinct real $\mathcal{ABS}$ eigenvalues of `G`. -/
noncomputable def absEigenvalueFinset : Finset ℝ := (absMatrix G).charpoly.roots.toFinset

theorem absEigenvalues_def :
    absEigenvalues G = G.weightedAdjEigenvalues absWeight absWeight_comm := rfl

theorem abcEigenvalues_def :
    abcEigenvalues G =
      G.weightedAdjEigenvalues SimpleGraph.abcWeight SimpleGraph.abcWeight_comm := rfl

theorem absSpectralRadius_def [Nonempty V] :
    absSpectralRadius G = G.weightedSpectralRadius absWeight absWeight_comm := rfl

theorem sumConnectivitySpectralRadius_def [Nonempty V] :
    sumConnectivitySpectralRadius G =
      G.weightedSpectralRadius sumConnectivityWeight sumConnectivityWeight_comm := rfl

theorem absEnergy_def : absEnergy G = G.degreeWeightedEnergy absWeight := rfl

theorem abcEnergy_def : abcEnergy G = G.degreeWeightedEnergy SimpleGraph.abcWeight := rfl

theorem absEigenvalueFinset_def :
    absEigenvalueFinset G = (absMatrix G).charpoly.roots.toFinset := rfl

theorem absEigenvalues_antitone : Antitone (absEigenvalues G) :=
  G.weightedAdjEigenvalues_antitone absWeight absWeight_comm

theorem roots_charpoly_absMatrix :
    (absMatrix G).charpoly.roots = Multiset.map (absEigenvalues G) Finset.univ.val :=
  G.roots_charpoly_weightedAdjMatrix absWeight absWeight_comm

theorem charpoly_absMatrix_eq_prod :
    (absMatrix G).charpoly =
      ∏ i : Fin (Fintype.card V), (Polynomial.X - Polynomial.C (absEigenvalues G i)) :=
  G.charpoly_weightedAdjMatrix_eq_prod absWeight absWeight_comm

theorem absEigenvalues_le_absSpectralRadius [Nonempty V] (i : Fin (Fintype.card V)) :
    absEigenvalues G i ≤ absSpectralRadius G :=
  G.weightedAdjEigenvalues_le_weightedSpectralRadius absWeight absWeight_comm i

theorem absSpectralRadius_nonneg [Nonempty V] : 0 ≤ absSpectralRadius G :=
  G.weightedSpectralRadius_nonneg absWeight absWeight_comm

theorem sumConnectivitySpectralRadius_nonneg [Nonempty V] :
    0 ≤ sumConnectivitySpectralRadius G :=
  G.weightedSpectralRadius_nonneg sumConnectivityWeight sumConnectivityWeight_comm

theorem absEnergy_nonneg : 0 ≤ absEnergy G :=
  G.degreeWeightedEnergy_nonneg absWeight

theorem abcEnergy_nonneg : 0 ≤ abcEnergy G :=
  G.degreeWeightedEnergy_nonneg SimpleGraph.abcWeight

theorem absEnergy_eq_sum_absEigenvalues :
    absEnergy G = ∑ i : Fin (Fintype.card V), |absEigenvalues G i| :=
  G.weightedEnergy_eq_sum_weightedAdjEigenvalues absWeight absWeight_comm

theorem abcEnergy_eq_sum_abcEigenvalues :
    abcEnergy G = ∑ i : Fin (Fintype.card V), |abcEigenvalues G i| :=
  G.weightedEnergy_eq_sum_weightedAdjEigenvalues SimpleGraph.abcWeight SimpleGraph.abcWeight_comm

theorem abs_absEigenvalues_le_absSpectralRadius [Nonempty V] (i : Fin (Fintype.card V)) :
    |absEigenvalues G i| ≤ absSpectralRadius G :=
  G.abs_weightedAdjEigenvalues_le_weightedSpectralRadius absWeight absWeight_comm
    (fun _ _ _ ↦ absWeight_nonneg _ _) i

@[simp, grind =]
theorem mem_absEigenvalueFinset_iff {μ : ℝ} :
    μ ∈ absEigenvalueFinset G ↔ μ ∈ (absMatrix G).charpoly.roots := by
  rw [absEigenvalueFinset_def, Multiset.mem_toFinset]

theorem mem_absEigenvalueFinset_iff_exists {μ : ℝ} :
    μ ∈ absEigenvalueFinset G ↔ ∃ i : Fin (Fintype.card V), absEigenvalues G i = μ := by
  rw [mem_absEigenvalueFinset_iff, roots_charpoly_absMatrix]
  simp

theorem absEnergy_eq_of_isRegularOfDegree {d : ℕ} (hreg : G.IsRegularOfDegree d) :
    absEnergy G = absWeight d d * G.energy := by
  rw [absEnergy_def, G.weightedEnergy_eq_abs_mul_energy_of_isRegularOfDegree absWeight hreg,
    abs_of_nonneg (absWeight_nonneg _ _)]

end SpectrumAndEnergy

end GraphInvariants

section IsoInvariance

variable {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
  [DecidableRel G.Adj] [DecidableRel H.Adj]

private lemma iso_degreeTopologicalIndex_eq (e : G ≃g H) (φ : ℝ → ℝ → ℝ) :
    G.degreeTopologicalIndex φ = H.degreeTopologicalIndex φ := by
  rw [degreeTopologicalIndex_def, degreeTopologicalIndex_def]
  congr 1
  refine Fintype.sum_equiv e.toEquiv _ _ fun u ↦ ?_
  refine Fintype.sum_equiv e.toEquiv _ _ fun v ↦ ?_
  simp only [RelIso.coe_fn_toEquiv, e.map_adj_iff, e.degree_eq]

theorem Iso.absIndex_eq (e : G ≃g H) : absIndex G = absIndex H :=
  iso_degreeTopologicalIndex_eq e absWeight

theorem Iso.harmonicIndex_eq (e : G ≃g H) : harmonicIndex G = harmonicIndex H :=
  iso_degreeTopologicalIndex_eq e harmonicWeight

theorem Iso.sumConnectivityIndex_eq (e : G ≃g H) :
    sumConnectivityIndex G = sumConnectivityIndex H :=
  iso_degreeTopologicalIndex_eq e sumConnectivityWeight

theorem Iso.absMatrix_reindex (e : G ≃g H) :
    Matrix.reindex e.toEquiv e.toEquiv (absMatrix G) = absMatrix H :=
  e.weightedAdjMatrix_reindex absWeight

section DecEqIso

variable [DecidableEq V] [DecidableEq W]

theorem Iso.charpoly_absMatrix_eq (e : G ≃g H) :
    (absMatrix G).charpoly = (absMatrix H).charpoly :=
  e.charpoly_weightedAdjMatrix_eq absWeight

theorem Iso.absEigenvalues_eq (e : G ≃g H) :
    absEigenvalues G = absEigenvalues H ∘ finCongr (Fintype.card_congr e.toEquiv) :=
  e.weightedAdjEigenvalues_eq absWeight absWeight_comm

theorem Iso.absSpectralRadius_eq [Nonempty V] [Nonempty W] (e : G ≃g H) :
    absSpectralRadius G = absSpectralRadius H :=
  e.weightedSpectralRadius_eq absWeight absWeight_comm

theorem Iso.sumConnectivitySpectralRadius_eq [Nonempty V] [Nonempty W] (e : G ≃g H) :
    sumConnectivitySpectralRadius G = sumConnectivitySpectralRadius H :=
  e.weightedSpectralRadius_eq sumConnectivityWeight sumConnectivityWeight_comm

theorem Iso.absEnergy_eq (e : G ≃g H) : absEnergy G = absEnergy H :=
  e.weightedEnergy_eq absWeight

theorem Iso.abcEnergy_eq (e : G ≃g H) : abcEnergy G = abcEnergy H :=
  e.weightedEnergy_eq SimpleGraph.abcWeight

theorem Iso.absEigenvalueFinset_eq (e : G ≃g H) :
    absEigenvalueFinset G = absEigenvalueFinset H := by
  rw [absEigenvalueFinset_def, absEigenvalueFinset_def, Iso.charpoly_absMatrix_eq e]

end DecEqIso

end IsoInvariance

/-! ### 3. Disjoint-Union Graph Families and Spectral Decompositions -/

section DisjointFamilies

/-- The disjoint union $p H$ of `p` isomorphic copies of a simple graph `H`. -/
abbrev disjointCopies (p : ℕ) {W : Type*} (H : SimpleGraph W) : SimpleGraph (Σ _ : Fin p, W) :=
  SimpleGraph.sigmaGraph (fun _ : Fin p ↦ H)

theorem disjointCopies_def (p : ℕ) {W : Type*} (H : SimpleGraph W) :
    disjointCopies p H = SimpleGraph.sigmaGraph (fun _ : Fin p ↦ H) := rfl

/-- The disjoint union $p K_2 \cup q K_1$. -/
abbrev pK2UnionqK1 (p q : ℕ) : SimpleGraph ((Σ _ : Fin p, Fin 2) ⊕ Fin q) :=
  disjointCopies p (⊤ : SimpleGraph (Fin 2)) ⊕g (⊥ : SimpleGraph (Fin q))

theorem pK2UnionqK1_def (p q : ℕ) :
    pK2UnionqK1 p q = disjointCopies p (⊤ : SimpleGraph (Fin 2)) ⊕g (⊥ : SimpleGraph (Fin q)) := rfl

theorem pK2UnionqK1_adj_inl_inl (p q : ℕ) (a b : Σ _ : Fin p, Fin 2) :
    (pK2UnionqK1 p q).Adj (.inl a) (.inl b) ↔ a.1 = b.1 ∧ a.2 ≠ b.2 := by
  rcases a with ⟨i, u⟩
  rcases b with ⟨j, v⟩
  rw [pK2UnionqK1_def, SimpleGraph.sum_adj, disjointCopies_def]
  dsimp only
  rw [sigmaGraph_adj_mk]
  simp [top_adj]

theorem pK2UnionqK1_adj_inl_inr (p q : ℕ) (a : Σ _ : Fin p, Fin 2) (b : Fin q) :
    ¬ (pK2UnionqK1 p q).Adj (.inl a) (.inr b) := by
  rw [pK2UnionqK1_def]; simp

theorem pK2UnionqK1_adj_inr_inl (p q : ℕ) (a : Fin q) (b : Σ _ : Fin p, Fin 2) :
    ¬ (pK2UnionqK1 p q).Adj (.inr a) (.inl b) := by
  rw [pK2UnionqK1_def]; simp

theorem pK2UnionqK1_adj_inr_inr (p q : ℕ) (a b : Fin q) :
    ¬ (pK2UnionqK1 p q).Adj (.inr a) (.inr b) := by
  rw [pK2UnionqK1_def]; simp

/-- The disjoint union $p K_{1,d} \cup q K_2 \cup r K_1$. -/
abbrev pStarUnionqK2UnionrK1 (p d q r : ℕ) :
    SimpleGraph ((Σ _ : Fin p, Fin (d + 1)) ⊕ ((Σ _ : Fin q, Fin 2) ⊕ Fin r)) :=
  disjointCopies p (SimpleGraph.starGraph (0 : Fin (d + 1))) ⊕g pK2UnionqK1 q r

theorem pStarUnionqK2UnionrK1_def (p d q r : ℕ) :
    pStarUnionqK2UnionrK1 p d q r =
      disjointCopies p (SimpleGraph.starGraph (0 : Fin (d + 1))) ⊕g pK2UnionqK1 q r := rfl

theorem pStarUnionqK2UnionrK1_adj_inl_inl (p d q r : ℕ) (a b : Σ _ : Fin p, Fin (d + 1)) :
    (pStarUnionqK2UnionrK1 p d q r).Adj (.inl a) (.inl b) ↔
      a.1 = b.1 ∧ (SimpleGraph.starGraph (0 : Fin (d + 1))).Adj a.2 b.2 := by
  rcases a with ⟨i, u⟩
  rcases b with ⟨j, v⟩
  rw [pStarUnionqK2UnionrK1_def, SimpleGraph.sum_adj, disjointCopies_def]
  dsimp only
  rw [sigmaGraph_adj_mk]
  constructor
  · rintro ⟨rfl, hadj⟩; exact ⟨rfl, hadj⟩
  · rintro ⟨rfl, hadj⟩; exact ⟨rfl, hadj⟩

theorem pStarUnionqK2UnionrK1_adj_inl_inr (p d q r : ℕ) (a : Σ _ : Fin p, Fin (d + 1))
    (b : (Σ _ : Fin q, Fin 2) ⊕ Fin r) :
    ¬ (pStarUnionqK2UnionrK1 p d q r).Adj (.inl a) (.inr b) := by
  rw [pStarUnionqK2UnionrK1_def]; simp

theorem pStarUnionqK2UnionrK1_adj_inr_inl (p d q r : ℕ)
    (a : (Σ _ : Fin q, Fin 2) ⊕ Fin r) (b : Σ _ : Fin p, Fin (d + 1)) :
    ¬ (pStarUnionqK2UnionrK1 p d q r).Adj (.inr a) (.inl b) := by
  rw [pStarUnionqK2UnionrK1_def]; simp

theorem pStarUnionqK2UnionrK1_adj_inr_inr (p d q r : ℕ)
    (a b : (Σ _ : Fin q, Fin 2) ⊕ Fin r) :
    (pStarUnionqK2UnionrK1 p d q r).Adj (.inr a) (.inr b) ↔ (pK2UnionqK1 q r).Adj a b := by
  rw [pStarUnionqK2UnionrK1_def, SimpleGraph.sum_adj]

/-- The disjoint union $p K_{n_1,n_2} \cup q K_2 \cup r K_1$. -/
abbrev pBipartiteUnionqK2UnionrK1 (p n₁ n₂ q r : ℕ) :
    SimpleGraph ((Σ _ : Fin p, Fin n₁ ⊕ Fin n₂) ⊕ ((Σ _ : Fin q, Fin 2) ⊕ Fin r)) :=
  disjointCopies p (completeBipartiteGraph (Fin n₁) (Fin n₂)) ⊕g pK2UnionqK1 q r

theorem pBipartiteUnionqK2UnionrK1_def (p n₁ n₂ q r : ℕ) :
    pBipartiteUnionqK2UnionrK1 p n₁ n₂ q r =
      disjointCopies p (completeBipartiteGraph (Fin n₁) (Fin n₂)) ⊕g pK2UnionqK1 q r := rfl

theorem pBipartiteUnionqK2UnionrK1_adj_inl_inl (p n₁ n₂ q r : ℕ)
    (a b : Σ _ : Fin p, Fin n₁ ⊕ Fin n₂) :
    (pBipartiteUnionqK2UnionrK1 p n₁ n₂ q r).Adj (.inl a) (.inl b) ↔
      a.1 = b.1 ∧ (completeBipartiteGraph (Fin n₁) (Fin n₂)).Adj a.2 b.2 := by
  rcases a with ⟨i, u⟩
  rcases b with ⟨j, v⟩
  rw [pBipartiteUnionqK2UnionrK1_def, SimpleGraph.sum_adj, disjointCopies_def]
  dsimp only
  rw [sigmaGraph_adj_mk]
  constructor
  · rintro ⟨rfl, hadj⟩; exact ⟨rfl, hadj⟩
  · rintro ⟨rfl, hadj⟩; exact ⟨rfl, hadj⟩

theorem pBipartiteUnionqK2UnionrK1_adj_inl_inr (p n₁ n₂ q r : ℕ)
    (a : Σ _ : Fin p, Fin n₁ ⊕ Fin n₂) (b : (Σ _ : Fin q, Fin 2) ⊕ Fin r) :
    ¬ (pBipartiteUnionqK2UnionrK1 p n₁ n₂ q r).Adj (.inl a) (.inr b) := by
  rw [pBipartiteUnionqK2UnionrK1_def]; simp

theorem pBipartiteUnionqK2UnionrK1_adj_inr_inl (p n₁ n₂ q r : ℕ)
    (a : (Σ _ : Fin q, Fin 2) ⊕ Fin r) (b : Σ _ : Fin p, Fin n₁ ⊕ Fin n₂) :
    ¬ (pBipartiteUnionqK2UnionrK1 p n₁ n₂ q r).Adj (.inr a) (.inl b) := by
  rw [pBipartiteUnionqK2UnionrK1_def]; simp

theorem pBipartiteUnionqK2UnionrK1_adj_inr_inr (p n₁ n₂ q r : ℕ)
    (a b : (Σ _ : Fin q, Fin 2) ⊕ Fin r) :
    (pBipartiteUnionqK2UnionrK1 p n₁ n₂ q r).Adj (.inr a) (.inr b) ↔ (pK2UnionqK1 q r).Adj a b := by
  rw [pBipartiteUnionqK2UnionrK1_def, SimpleGraph.sum_adj]

end DisjointFamilies

section SumDecomposition

variable {V W : Type*} [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
  [DecidableRel G.Adj] [DecidableRel H.Adj]

private lemma degree_sum_inl (u : V) : (G ⊕g H).degree (.inl u) = G.degree u := by
  classical
  rw [← (G ⊕g H).card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
  refine (Finset.card_bij (fun v _ ↦ Sum.inl v)
    (fun v hv ↦ by simpa [mem_neighborFinset] using hv)
    (fun _ _ _ _ h ↦ Sum.inl.inj h) ?_).symm
  rintro (v | v) hv
  · exact ⟨v, by simpa [mem_neighborFinset] using hv, rfl⟩
  · simp [mem_neighborFinset] at hv

private lemma degree_sum_inr (w : W) : (G ⊕g H).degree (.inr w) = H.degree w := by
  classical
  rw [← (G ⊕g H).card_neighborFinset_eq_degree, ← H.card_neighborFinset_eq_degree]
  refine (Finset.card_bij (fun v _ ↦ Sum.inr v)
    (fun v hv ↦ by simpa [mem_neighborFinset] using hv)
    (fun _ _ _ _ h ↦ Sum.inr.inj h) ?_).symm
  rintro (v | v) hv
  · simp [mem_neighborFinset] at hv
  · exact ⟨v, by simpa [mem_neighborFinset] using hv, rfl⟩

theorem absMatrix_sum :
    absMatrix (G ⊕g H) = Matrix.fromBlocks (absMatrix G) 0 0 (absMatrix H) := by
  ext (u | u) (v | v) <;> simp [degree_sum_inl, degree_sum_inr]

section DecEqSum

variable [DecidableEq V] [DecidableEq W]

theorem charpoly_absMatrix_sum :
    (absMatrix (G ⊕g H)).charpoly = (absMatrix G).charpoly * (absMatrix H).charpoly := by
  rw [absMatrix_sum, Matrix.charpoly_fromBlocks_zero₁₂]

theorem roots_charpoly_absMatrix_sum :
    (absMatrix (G ⊕g H)).charpoly.roots =
      (absMatrix G).charpoly.roots + (absMatrix H).charpoly.roots := by
  rw [charpoly_absMatrix_sum,
    Polynomial.roots_mul (mul_ne_zero (absMatrix G).charpoly_monic.ne_zero
      (absMatrix H).charpoly_monic.ne_zero)]

theorem absEnergy_sum : absEnergy (G ⊕g H) = absEnergy G + absEnergy H := by
  simp only [absEnergy_def, degreeWeightedEnergy_def, ← absMatrix_def]
  rw [Matrix.charpolyEnergy_eq_add_of_charpoly_eq_charpoly_mul
      (absMatrix H).charpoly_monic.ne_zero (charpoly_absMatrix_sum G H),
    ← Matrix.charpolyEnergy_def]

end DecEqSum

end SumDecomposition

section SigmaDecomposition

private lemma degree_sigmaGraph {ι : Type*} {W : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (W i)] (G : ∀ i, SimpleGraph (W i)) [∀ i, DecidableRel (G i).Adj]
    (i : ι) (u : W i) :
    (SimpleGraph.sigmaGraph G).degree ⟨i, u⟩ = (G i).degree u := by
  classical
  rw [← (SimpleGraph.sigmaGraph G).card_neighborFinset_eq_degree,
    ← (G i).card_neighborFinset_eq_degree]
  refine (Finset.card_bij (fun (v : W i) _ ↦ (⟨i, v⟩ : Σ j, W j))
    (fun v hv ↦ by simpa [mem_neighborFinset, sigmaGraph_adj_mk_mk] using hv)
    (fun _ _ _ _ h ↦ sigma_mk_injective h) ?_).symm
  rintro ⟨j, v⟩ hv
  rw [mem_neighborFinset, sigmaGraph_adj_mk] at hv
  obtain ⟨rfl, hadj⟩ := hv
  exact ⟨v, (G i).mem_neighborFinset u v |>.mpr hadj, rfl⟩

private lemma absMatrix_sigmaGraph {ι : Type*} {W : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (W i)] (G : ∀ i, SimpleGraph (W i)) [∀ i, DecidableRel (G i).Adj] :
    absMatrix (SimpleGraph.sigmaGraph G) = Matrix.blockDiagonal' (fun i ↦ absMatrix (G i)) := by
  ext ⟨i, u⟩ ⟨j, v⟩
  by_cases hij : i = j
  · subst hij
    simp [Matrix.blockDiagonal'_apply_eq, sigmaGraph_adj_mk_mk, degree_sigmaGraph]
  · have hnadj : ¬ (SimpleGraph.sigmaGraph G).Adj ⟨i, u⟩ ⟨j, v⟩ :=
      sigmaGraph_adj_of_fst_ne G (x := ⟨i, u⟩) (y := ⟨j, v⟩) hij
    simp [Matrix.blockDiagonal'_apply_ne _ u v hij, hnadj]

theorem absMatrix_disjointCopies (p : ℕ) {W : Type*} [Fintype W] (H : SimpleGraph W)
    [DecidableRel H.Adj] :
    absMatrix (disjointCopies p H) = Matrix.blockDiagonal' (fun _ : Fin p ↦ absMatrix H) :=
  absMatrix_sigmaGraph (fun _ : Fin p ↦ H)

theorem charpoly_absMatrix_disjointCopies (p : ℕ) {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] :
    (absMatrix (disjointCopies p H)).charpoly = (absMatrix H).charpoly ^ p := by
  rw [absMatrix_disjointCopies, Matrix.charpoly_blockDiagonal', Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

theorem roots_charpoly_absMatrix_disjointCopies (p : ℕ) {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] :
    (absMatrix (disjointCopies p H)).charpoly.roots = p • (absMatrix H).charpoly.roots := by
  rw [absMatrix_disjointCopies, Matrix.roots_charpoly_blockDiagonal', Finset.sum_const,
    Finset.card_univ, Fintype.card_fin]

theorem absEnergy_disjointCopies (p : ℕ) {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] :
    absEnergy (disjointCopies p H) = (p : ℝ) * absEnergy H := by
  rw [absEnergy_def, absEnergy_def, degreeWeightedEnergy_def, degreeWeightedEnergy_def,
    ← absMatrix_def, ← absMatrix_def, Matrix.charpolyEnergy_def, Matrix.charpolyEnergy_def,
    roots_charpoly_absMatrix_disjointCopies, Multiset.map_nsmul, Multiset.sum_nsmul, nsmul_eq_mul]

private lemma sum_map_abs_multiset_sum {ι : Type*} (s : Finset ι) (m : ι → Multiset ℝ) :
    ((∑ i ∈ s, m i).map abs).sum = ∑ i ∈ s, ((m i).map abs).sum := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Multiset.map_add, Multiset.sum_add, ih, Finset.sum_insert hi]

theorem absMatrix_toSimpleGraph_apply {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (c : G.ConnectedComponent) [Fintype c]
    [DecidableRel c.toSimpleGraph.Adj] (u v : c) :
    absMatrix c.toSimpleGraph u v = absMatrix G u.1 v.1 := by
  simp only [absMatrix_apply, c.toSimpleGraph_adj u.2 v.2,
    ConnectedComponent.degree_toSimpleGraph_eq]

theorem roots_charpoly_absMatrix_eq_sum_connectedComponents {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    [Fintype G.ConnectedComponent] [∀ c : G.ConnectedComponent, Fintype c]
    [∀ c : G.ConnectedComponent, DecidableRel c.toSimpleGraph.Adj] :
    (absMatrix G).charpoly.roots =
      ∑ c : G.ConnectedComponent, (absMatrix c.toSimpleGraph).charpoly.roots := by
  classical
  rw [Iso.charpoly_absMatrix_eq G.connectedComponentSigmaIso, absMatrix_sigmaGraph,
    Matrix.roots_charpoly_blockDiagonal']

theorem absEnergy_eq_sum_connectedComponents {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    [Fintype G.ConnectedComponent] [∀ c : G.ConnectedComponent, Fintype c]
    [∀ c : G.ConnectedComponent, DecidableRel c.toSimpleGraph.Adj] :
    absEnergy G = ∑ c : G.ConnectedComponent, absEnergy c.toSimpleGraph := by
  classical
  rw [absEnergy_def, degreeWeightedEnergy_def, ← absMatrix_def, Matrix.charpolyEnergy_def,
    roots_charpoly_absMatrix_eq_sum_connectedComponents, sum_map_abs_multiset_sum]
  rfl

end SigmaDecomposition

/-! ### 4. Exact $\mathcal{ABS}$ Spectra and Energies of Canonical Graph Families -/

section CanonicalFamilies

/-! #### Edgeless graphs -/

section BotGraph

variable {V : Type*} [Fintype V] [DecidableRel (⊥ : SimpleGraph V).Adj]

@[simp]
theorem absIndex_bot : absIndex (⊥ : SimpleGraph V) = 0 :=
  degreeTopologicalIndex_bot absWeight

@[simp]
theorem harmonicIndex_bot : harmonicIndex (⊥ : SimpleGraph V) = 0 :=
  degreeTopologicalIndex_bot harmonicWeight

@[simp]
theorem absMatrix_bot : absMatrix (⊥ : SimpleGraph V) = 0 :=
  weightedAdjMatrix_bot absWeight

section DecEqBot

variable [DecidableEq V]

theorem charpoly_absMatrix_bot :
    (absMatrix (⊥ : SimpleGraph V)).charpoly = Polynomial.X ^ Fintype.card V := by
  rw [absMatrix_bot, Matrix.charpoly_zero]

theorem roots_charpoly_absMatrix_bot :
    (absMatrix (⊥ : SimpleGraph V)).charpoly.roots = Multiset.replicate (Fintype.card V) 0 := by
  rw [charpoly_absMatrix_bot, Polynomial.roots_X_pow, Multiset.nsmul_singleton]

@[simp]
theorem absEigenvalues_bot (i : Fin (Fintype.card V)) :
    absEigenvalues (⊥ : SimpleGraph V) i = 0 := by
  have hmem : absEigenvalues (⊥ : SimpleGraph V) i ∈
      (absMatrix (⊥ : SimpleGraph V)).charpoly.roots := by
    rw [roots_charpoly_absMatrix]
    exact Multiset.mem_map.mpr ⟨i, Finset.mem_val.mpr (Finset.mem_univ i), rfl⟩
  rw [roots_charpoly_absMatrix_bot, Multiset.mem_replicate] at hmem
  exact hmem.2

@[simp]
theorem absSpectralRadius_bot [Nonempty V] : absSpectralRadius (⊥ : SimpleGraph V) = 0 := by
  rw [absSpectralRadius_def, weightedSpectralRadius_def]
  exact absEigenvalues_bot _

@[simp]
theorem absEnergy_bot : absEnergy (⊥ : SimpleGraph V) = 0 :=
  degreeWeightedEnergy_bot absWeight

end DecEqBot

end BotGraph

/-! #### Complete graphs $K_n$ -/

section CompleteGraph

private lemma absWeight_nat_sub_one {n : ℕ} (hn : 1 ≤ n) :
    absWeight ((n - 1 : ℕ) : ℝ) ((n - 1 : ℕ) : ℝ) =
      Real.sqrt (((n : ℝ) - 2) / ((n : ℝ) - 1)) := by
  rw [absWeight_self, Nat.cast_sub hn, Nat.cast_one]
  congr 2
  ring

theorem absMatrix_top (n : ℕ) :
    absMatrix (⊤ : SimpleGraph (Fin n)) =
      absWeight ((n - 1 : ℕ) : ℝ) ((n - 1 : ℕ) : ℝ) • Matrix.onesSubOne (Fin n) ℝ :=
  weightedAdjMatrix_top_eq_smul_onesSubOne n absWeight

theorem absMatrix_top_of_one_le {n : ℕ} (hn : 1 ≤ n) :
    absMatrix (⊤ : SimpleGraph (Fin n)) =
      Real.sqrt (((n : ℝ) - 2) / ((n : ℝ) - 1)) • Matrix.onesSubOne (Fin n) ℝ := by
  rw [absMatrix_top, absWeight_nat_sub_one hn]

theorem charpoly_absMatrix_top {n : ℕ} (hn : 1 ≤ n) :
    (absMatrix (⊤ : SimpleGraph (Fin n))).charpoly =
      (Polynomial.X -
        Polynomial.C (((n : ℝ) - 1) * Real.sqrt (((n : ℝ) - 2) / ((n : ℝ) - 1)))) *
        (Polynomial.X + Polynomial.C (Real.sqrt (((n : ℝ) - 2) / ((n : ℝ) - 1)))) ^ (n - 1) := by
  rw [absMatrix_def, charpoly_weightedAdjMatrix_top hn absWeight, absWeight_nat_sub_one hn,
    Nat.cast_sub hn, Nat.cast_one]

theorem roots_charpoly_absMatrix_top {n : ℕ} (hn : 1 ≤ n) :
    (absMatrix (⊤ : SimpleGraph (Fin n))).charpoly.roots =
      {((n : ℝ) - 1) * Real.sqrt (((n : ℝ) - 2) / ((n : ℝ) - 1))} +
        Multiset.replicate (n - 1) (-Real.sqrt (((n : ℝ) - 2) / ((n : ℝ) - 1))) := by
  rw [absMatrix_def, roots_charpoly_weightedAdjMatrix_top hn absWeight, absWeight_nat_sub_one hn,
    Nat.cast_sub hn, Nat.cast_one]

theorem absSpectralRadius_top {n : ℕ} (hn : 1 ≤ n) [Nonempty (Fin n)] :
    absSpectralRadius (⊤ : SimpleGraph (Fin n)) =
      ((n : ℝ) - 1) * Real.sqrt (((n : ℝ) - 2) / ((n : ℝ) - 1)) := by
  let _ : NeZero n := ⟨by omega⟩
  rw [absSpectralRadius_def,
    weightedSpectralRadius_top absWeight absWeight_comm (absWeight_nonneg _ _),
    absWeight_nat_sub_one hn, Nat.cast_sub hn, Nat.cast_one]

theorem absEigenvalues_top_zero {n : ℕ} (hn : 1 ≤ n) :
    absEigenvalues (⊤ : SimpleGraph (Fin n)) ⟨0, by simp; omega⟩ =
      ((n : ℝ) - 1) * Real.sqrt (((n : ℝ) - 2) / ((n : ℝ) - 1)) := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  simpa [absSpectralRadius_def, weightedSpectralRadius_def, absEigenvalues_def] using
    absSpectralRadius_top hn

theorem absEigenvalues_top_of_pos {n : ℕ} {i : Fin (Fintype.card (Fin n))} (hi : 0 < i.val) :
    absEigenvalues (⊤ : SimpleGraph (Fin n)) i =
      -Real.sqrt (((n : ℝ) - 2) / ((n : ℝ) - 1)) := by
  have hn : 2 ≤ n := by have := i.isLt; simp at this; omega
  let c : ℝ := Real.sqrt (((n : ℝ) - 2) / ((n : ℝ) - 1))
  have hc_nn : 0 ≤ c := Real.sqrt_nonneg _
  by_cases hn2 : n = 2
  · subst hn2
    have hmem : absEigenvalues (⊤ : SimpleGraph (Fin 2)) i ∈
        (absMatrix (⊤ : SimpleGraph (Fin 2))).charpoly.roots := by
      rw [roots_charpoly_absMatrix]; exact Multiset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
    rw [roots_charpoly_absMatrix_top (by omega)] at hmem
    simpa [c] using hmem
  · have hn3 : 3 ≤ n := by omega
    have hn3_real : (3 : ℝ) ≤ n := by exact_mod_cast hn3
    have hc_pos : 0 < c :=
      Real.sqrt_pos.mpr (div_pos (by linarith) (by linarith))
    have hmem : ∀ k : Fin (Fintype.card (Fin n)),
        absEigenvalues (⊤ : SimpleGraph (Fin n)) k = ((n : ℝ) - 1) * c ∨
          absEigenvalues (⊤ : SimpleGraph (Fin n)) k = -c := fun k ↦ by
      have hk : absEigenvalues (⊤ : SimpleGraph (Fin n)) k ∈
          (absMatrix (⊤ : SimpleGraph (Fin n))).charpoly.roots := by
        rw [roots_charpoly_absMatrix]; exact Multiset.mem_map.mpr ⟨k, Finset.mem_univ k, rfl⟩
      rw [roots_charpoly_absMatrix_top (by omega), Multiset.mem_add, Multiset.mem_singleton,
        Multiset.mem_replicate] at hk
      exact hk.elim Or.inl fun ⟨_, h⟩ ↦ Or.inr h
    rcases hmem i with hi_top | hi_bot
    · exfalso
      let i0 : Fin (Fintype.card (Fin n)) := ⟨0, by simp; omega⟩
      have hi0_ne : i0 ≠ i := fun h ↦ by
        have := congrArg Fin.val h; simp [i0] at this; omega
      have hi0_val : absEigenvalues (⊤ : SimpleGraph (Fin n)) i0 = ((n : ℝ) - 1) * c :=
        absEigenvalues_top_zero (by omega)
      have hge : ∀ k : Fin (Fintype.card (Fin n)),
          -c ≤ absEigenvalues (⊤ : SimpleGraph (Fin n)) k := fun k ↦ by
        rcases hmem k with h | h
        · rw [h]; nlinarith
        · rw [h]
      have hsum_zero : ∑ k : Fin (Fintype.card (Fin n)),
          absEigenvalues (⊤ : SimpleGraph (Fin n)) k = 0 :=
        (⊤ : SimpleGraph (Fin n)).sum_weightedAdjEigenvalues_eq_zero absWeight absWeight_comm
      let rest := (Finset.univ.erase i0).erase i
      have hi_mem : i ∈ Finset.univ.erase i0 :=
        Finset.mem_erase.mpr ⟨hi0_ne.symm, Finset.mem_univ i⟩
      have hsplit :
          ∑ k : Fin (Fintype.card (Fin n)), absEigenvalues (⊤ : SimpleGraph (Fin n)) k =
            absEigenvalues (⊤ : SimpleGraph (Fin n)) i0 +
              absEigenvalues (⊤ : SimpleGraph (Fin n)) i +
              ∑ k ∈ rest, absEigenvalues (⊤ : SimpleGraph (Fin n)) k := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i0),
          ← Finset.add_sum_erase (Finset.univ.erase i0) _ hi_mem, add_assoc]
      have hrest_ge : ((n - 2 : ℕ) : ℝ) * (-c) ≤
          ∑ k ∈ rest, absEigenvalues (⊤ : SimpleGraph (Fin n)) k := by
        have hcard : rest.card = n - 2 := by
          rw [Finset.card_erase_of_mem hi_mem, Finset.card_erase_of_mem (Finset.mem_univ i0),
            Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
          omega
        calc
          ((n - 2 : ℕ) : ℝ) * (-c) = ∑ _k ∈ rest, (-c) := by
            rw [Finset.sum_const, hcard, nsmul_eq_mul]
          _ ≤ ∑ k ∈ rest, absEigenvalues (⊤ : SimpleGraph (Fin n)) k :=
            Finset.sum_le_sum fun k _ ↦ hge k
      have hcast : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by rw [Nat.cast_sub hn, Nat.cast_ofNat]
      rw [hcast] at hrest_ge
      rw [hsplit, hi0_val, hi_top] at hsum_zero
      nlinarith
    · exact hi_bot

theorem absEnergy_top {n : ℕ} (hn : 1 ≤ n) :
    absEnergy (⊤ : SimpleGraph (Fin n)) =
      2 * ((n : ℝ) - 1) * Real.sqrt (((n : ℝ) - 2) / ((n : ℝ) - 1)) := by
  rw [absEnergy_def, weightedEnergy_top_of_nonneg hn absWeight (absWeight_nonneg _ _),
    absWeight_nat_sub_one hn, Nat.cast_sub hn, Nat.cast_one]

end CompleteGraph

/-! #### Disjoint unions $p K_2 \cup q K_1$ -/

section PK2UnionQK1

@[simp]
theorem absMatrix_top_fin_two : absMatrix (⊤ : SimpleGraph (Fin 2)) = 0 := by
  rw [absMatrix_top]
  simp

@[simp]
theorem absEnergy_top_fin_two : absEnergy (⊤ : SimpleGraph (Fin 2)) = 0 := by
  rw [absEnergy_top (by omega)]
  norm_num

@[simp]
theorem absMatrix_pK2UnionqK1 (p q : ℕ) : absMatrix (pK2UnionqK1 p q) = 0 := by
  dsimp only [pK2UnionqK1]
  rw [absMatrix_sum, absMatrix_disjointCopies, absMatrix_top_fin_two, absMatrix_bot]
  ext (a | a) (b | b) <;> simp [Matrix.blockDiagonal'_apply]

theorem charpoly_absMatrix_pK2UnionqK1 (p q : ℕ) :
    (absMatrix (pK2UnionqK1 p q)).charpoly = Polynomial.X ^ (2 * p + q) := by
  rw [absMatrix_pK2UnionqK1, Matrix.charpoly_zero, Fintype.card_sum, Fintype.card_sigma,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
    smul_eq_mul, mul_comm p 2]

theorem roots_charpoly_absMatrix_pK2UnionqK1 (p q : ℕ) :
    (absMatrix (pK2UnionqK1 p q)).charpoly.roots = Multiset.replicate (2 * p + q) 0 := by
  rw [charpoly_absMatrix_pK2UnionqK1, Polynomial.roots_X_pow, Multiset.nsmul_singleton]

@[simp]
theorem absEigenvalues_pK2UnionqK1 (p q : ℕ)
    (i : Fin (Fintype.card ((Σ _ : Fin p, Fin 2) ⊕ Fin q))) :
    absEigenvalues (pK2UnionqK1 p q) i = 0 := by
  have hmem : absEigenvalues (pK2UnionqK1 p q) i ∈
      (absMatrix (pK2UnionqK1 p q)).charpoly.roots := by
    rw [roots_charpoly_absMatrix]
    exact Multiset.mem_map.mpr ⟨i, Finset.mem_val.mpr (Finset.mem_univ i), rfl⟩
  rw [roots_charpoly_absMatrix_pK2UnionqK1, Multiset.mem_replicate] at hmem
  exact hmem.2

@[simp]
theorem absSpectralRadius_pK2UnionqK1 (p q : ℕ)
    [Nonempty ((Σ _ : Fin p, Fin 2) ⊕ Fin q)] :
    absSpectralRadius (pK2UnionqK1 p q) = 0 := by
  rw [absSpectralRadius_def, weightedSpectralRadius_def]
  exact absEigenvalues_pK2UnionqK1 p q _

@[simp]
theorem absEnergy_pK2UnionqK1 (p q : ℕ) : absEnergy (pK2UnionqK1 p q) = 0 := by
  dsimp only [pK2UnionqK1]
  rw [absEnergy_sum, absEnergy_disjointCopies, absEnergy_top_fin_two,
    absEnergy_bot, mul_zero, add_zero]

end PK2UnionQK1

/-! #### Complete bipartite graphs $K_{n_1,n_2}$, stars $K_{1,d}$, and $P_3$ -/

section BipartiteStarsAndPaths

private def completeBipartiteIsoMultipartiteFin (n₁ n₂ : ℕ) :
    completeBipartiteGraph (Fin n₁) (Fin n₂) ≃g completeMultipartiteGraphFin ![n₁, n₂] where
  toFun
    | .inl a => ⟨0, a⟩
    | .inr b => ⟨1, b⟩
  invFun
    | ⟨⟨0, _⟩, a⟩ => .inl a
    | ⟨⟨1, _⟩, b⟩ => .inr b
  left_inv
    | .inl _ => rfl
    | .inr _ => rfl
  right_inv
    | ⟨⟨0, _⟩, _⟩ => rfl
    | ⟨⟨1, _⟩, _⟩ => rfl
  map_rel_iff' := by
    rintro (a | a) (b | b) <;> simp [completeBipartiteGraph_adj]

private lemma sqrt_mul_absWeight_eq {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) :
    Real.sqrt ((n₁ : ℝ) * (n₂ : ℝ)) * absWeight (n₂ : ℝ) (n₁ : ℝ) =
      Real.sqrt ((n₁ : ℝ) * (n₂ : ℝ) * (((n₁ : ℝ) + (n₂ : ℝ) - 2) / ((n₁ : ℝ) + (n₂ : ℝ)))) := by
  rw [absWeight_comm, absWeight_def, ← Real.sqrt_mul (by positivity), add_comm]

theorem absMatrix_completeBipartiteGraph (n₁ n₂ : ℕ) :
    absMatrix (completeBipartiteGraph (Fin n₁) (Fin n₂)) =
      absWeight (n₁ : ℝ) (n₂ : ℝ) •
        (completeBipartiteGraph (Fin n₁) (Fin n₂)).adjMatrix ℝ := by
  ext (u | u) (v | v) <;>
    simp [absMatrix_apply, adjMatrix_apply, completeBipartiteGraph_adj,
      degree_completeBipartiteGraph_inl, degree_completeBipartiteGraph_inr, absWeight_comm]

theorem charpoly_absMatrix_completeBipartiteGraph {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) :
    (absMatrix (completeBipartiteGraph (Fin n₁) (Fin n₂))).charpoly =
      (Polynomial.X - Polynomial.C (Real.sqrt ((n₁ : ℝ) * (n₂ : ℝ) *
          (((n₁ : ℝ) + (n₂ : ℝ) - 2) / ((n₁ : ℝ) + (n₂ : ℝ)))))) *
        (Polynomial.X + Polynomial.C (Real.sqrt ((n₁ : ℝ) * (n₂ : ℝ) *
          (((n₁ : ℝ) + (n₂ : ℝ) - 2) / ((n₁ : ℝ) + (n₂ : ℝ)))))) *
        Polynomial.X ^ (n₁ + n₂ - 2) := by
  rw [Iso.charpoly_absMatrix_eq (completeBipartiteIsoMultipartiteFin n₁ n₂), absMatrix_def,
    charpoly_weightedAdjMatrix_completeBipartiteFin hn₁ hn₂ absWeight absWeight_comm,
    sqrt_mul_absWeight_eq hn₁ hn₂]

theorem roots_charpoly_absMatrix_completeBipartiteGraph {n₁ n₂ : ℕ}
    (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) :
    (absMatrix (completeBipartiteGraph (Fin n₁) (Fin n₂))).charpoly.roots =
      {Real.sqrt ((n₁ : ℝ) * (n₂ : ℝ) *
          (((n₁ : ℝ) + (n₂ : ℝ) - 2) / ((n₁ : ℝ) + (n₂ : ℝ))))} +
        {-Real.sqrt ((n₁ : ℝ) * (n₂ : ℝ) *
          (((n₁ : ℝ) + (n₂ : ℝ) - 2) / ((n₁ : ℝ) + (n₂ : ℝ))))} +
        Multiset.replicate (n₁ + n₂ - 2) 0 := by
  let r : ℝ := Real.sqrt
    ((n₁ : ℝ) * (n₂ : ℝ) * (((n₁ : ℝ) + (n₂ : ℝ) - 2) / ((n₁ : ℝ) + (n₂ : ℝ))))
  rw [charpoly_absMatrix_completeBipartiteGraph hn₁ hn₂]
  have h1 : Polynomial.X - Polynomial.C r ≠ 0 := Polynomial.X_sub_C_ne_zero r
  have h2 : Polynomial.X + Polynomial.C r ≠ 0 := (Polynomial.monic_X_add_C r).ne_zero
  have h3 : (Polynomial.X : ℝ[X]) ^ (n₁ + n₂ - 2) ≠ 0 := (Polynomial.monic_X_pow _).ne_zero
  have hadd : Polynomial.X + Polynomial.C r = Polynomial.X - Polynomial.C (-r) := by
    rw [map_neg, sub_neg_eq_add]
  rw [Polynomial.roots_mul (mul_ne_zero (mul_ne_zero h1 h2) h3),
    Polynomial.roots_mul (mul_ne_zero h1 h2), Polynomial.roots_X_sub_C, hadd,
    Polynomial.roots_X_sub_C, Polynomial.roots_X_pow, Multiset.nsmul_singleton]

theorem absSpectralRadius_completeBipartiteGraph {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂)
    [Nonempty (Fin n₁ ⊕ Fin n₂)] :
    absSpectralRadius (completeBipartiteGraph (Fin n₁) (Fin n₂)) =
      Real.sqrt ((n₁ : ℝ) * (n₂ : ℝ) *
        (((n₁ : ℝ) + (n₂ : ℝ) - 2) / ((n₁ : ℝ) + (n₂ : ℝ)))) := by
  let G := completeBipartiteGraph (Fin n₁) (Fin n₂)
  let r : ℝ := Real.sqrt
    ((n₁ : ℝ) * (n₂ : ℝ) * (((n₁ : ℝ) + (n₂ : ℝ) - 2) / ((n₁ : ℝ) + (n₂ : ℝ))))
  have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
  apply le_antisymm
  · have hmem : absSpectralRadius G ∈ (absMatrix G).charpoly.roots := by
      rw [roots_charpoly_absMatrix, absSpectralRadius_def, weightedSpectralRadius_def]
      exact Multiset.mem_map.mpr
        ⟨⟨0, Fintype.card_pos⟩, Finset.mem_val.mpr (Finset.mem_univ _), rfl⟩
    rw [roots_charpoly_absMatrix_completeBipartiteGraph hn₁ hn₂] at hmem
    simp only [Multiset.mem_add, Multiset.mem_singleton, Multiset.mem_replicate] at hmem
    rcases hmem with (h | h) | ⟨_, h⟩ <;> linarith
  · have hmem : r ∈ (absMatrix G).charpoly.roots := by
      rw [roots_charpoly_absMatrix_completeBipartiteGraph hn₁ hn₂]
      exact Multiset.mem_add.mpr
        (Or.inl (Multiset.mem_add.mpr (Or.inl (Multiset.mem_singleton_self _))))
    rw [roots_charpoly_absMatrix] at hmem
    obtain ⟨i, -, hi⟩ := Multiset.mem_map.mp hmem
    have hle := absEigenvalues_le_absSpectralRadius G i
    rwa [hi] at hle

theorem absEnergy_completeBipartiteGraph {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) :
    absEnergy (completeBipartiteGraph (Fin n₁) (Fin n₂)) =
      2 * Real.sqrt ((n₁ : ℝ) * (n₂ : ℝ) *
        (((n₁ : ℝ) + (n₂ : ℝ) - 2) / ((n₁ : ℝ) + (n₂ : ℝ)))) := by
  rw [Iso.absEnergy_eq (completeBipartiteIsoMultipartiteFin n₁ n₂), absEnergy_def,
    weightedEnergy_completeBipartiteFin hn₁ hn₂ absWeight absWeight_comm,
    abs_of_nonneg (absWeight_nonneg _ _), mul_assoc, sqrt_mul_absWeight_eq hn₁ hn₂]

theorem absEigenvalues_completeBipartiteGraph_zero {n₁ n₂ : ℕ}
    (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) :
    absEigenvalues (completeBipartiteGraph (Fin n₁) (Fin n₂)) ⟨0, by simp; omega⟩ =
      Real.sqrt ((n₁ : ℝ) * (n₂ : ℝ) *
        (((n₁ : ℝ) + (n₂ : ℝ) - 2) / ((n₁ : ℝ) + (n₂ : ℝ)))) := by
  let _ : Nonempty (Fin n₁ ⊕ Fin n₂) := ⟨Sum.inl ⟨0, hn₁⟩⟩
  simpa [absSpectralRadius_def, weightedSpectralRadius_def, absEigenvalues_def] using
    absSpectralRadius_completeBipartiteGraph hn₁ hn₂

theorem absEigenvalues_completeBipartiteGraph_last {n₁ n₂ : ℕ}
    (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) :
    absEigenvalues (completeBipartiteGraph (Fin n₁) (Fin n₂)) ⟨n₁ + n₂ - 1, by simp; omega⟩ =
      -Real.sqrt ((n₁ : ℝ) * (n₂ : ℝ) *
        (((n₁ : ℝ) + (n₂ : ℝ) - 2) / ((n₁ : ℝ) + (n₂ : ℝ)))) := by
  let G := completeBipartiteGraph (Fin n₁) (Fin n₂)
  let r : ℝ := Real.sqrt
    ((n₁ : ℝ) * (n₂ : ℝ) * (((n₁ : ℝ) + (n₂ : ℝ) - 2) / ((n₁ : ℝ) + (n₂ : ℝ))))
  let last : Fin (Fintype.card (Fin n₁ ⊕ Fin n₂)) := ⟨n₁ + n₂ - 1, by simp; omega⟩
  have hge : ∀ k : Fin (Fintype.card (Fin n₁ ⊕ Fin n₂)), -r ≤ absEigenvalues G k := fun k ↦ by
    have hk : absEigenvalues G k ∈ (absMatrix G).charpoly.roots := by
      rw [roots_charpoly_absMatrix]; exact Multiset.mem_map.mpr ⟨k, Finset.mem_univ k, rfl⟩
    rw [roots_charpoly_absMatrix_completeBipartiteGraph hn₁ hn₂] at hk
    simp only [Multiset.mem_add, Multiset.mem_singleton, Multiset.mem_replicate] at hk
    have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
    rcases hk with (h | h) | ⟨_, h⟩ <;> linarith
  have hmem : -r ∈ (absMatrix G).charpoly.roots := by
    rw [roots_charpoly_absMatrix_completeBipartiteGraph hn₁ hn₂]
    exact Multiset.mem_add.mpr
      (Or.inl (Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self _))))
  rw [roots_charpoly_absMatrix] at hmem
  obtain ⟨j, -, hj⟩ := Multiset.mem_map.mp hmem
  have hj_le : j ≤ last := by
    have hj_lt := j.isLt
    simp only [Fintype.card_sum, Fintype.card_fin] at hj_lt
    exact Fin.mk_le_mk.mpr (by omega)
  exact le_antisymm (hj ▸ absEigenvalues_antitone G hj_le) (hge last)

theorem absEigenvalues_completeBipartiteGraph_mid {n₁ n₂ : ℕ}
    (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂)
    {i : Fin (Fintype.card (Fin n₁ ⊕ Fin n₂))} (hi0 : 0 < i.val)
    (hiLast : i.val < n₁ + n₂ - 1) :
    absEigenvalues (completeBipartiteGraph (Fin n₁) (Fin n₂)) i = 0 := by
  let G := completeBipartiteGraph (Fin n₁) (Fin n₂)
  let r : ℝ := Real.sqrt
    ((n₁ : ℝ) * (n₂ : ℝ) * (((n₁ : ℝ) + (n₂ : ℝ) - 2) / ((n₁ : ℝ) + (n₂ : ℝ))))
  have hr_pos : 0 < r := by
    refine Real.sqrt_pos.mpr (mul_pos (mul_pos (by exact_mod_cast hn₁) (by exact_mod_cast hn₂))
      (div_pos ?_ ?_))
    · have : (1 : ℝ) ≤ n₁ := by exact_mod_cast hn₁
      have : (1 : ℝ) ≤ n₂ := by exact_mod_cast hn₂
      have : (3 : ℝ) ≤ (n₁ : ℝ) + (n₂ : ℝ) := by exact_mod_cast (show 3 ≤ n₁ + n₂ by omega)
      linarith
    · have : (2 : ℝ) ≤ (n₁ : ℝ) + (n₂ : ℝ) := by exact_mod_cast (show 2 ≤ n₁ + n₂ by omega)
      linarith
  have hmem : absEigenvalues G i = r ∨ absEigenvalues G i = -r ∨ absEigenvalues G i = 0 := by
    have hi : absEigenvalues G i ∈ (absMatrix G).charpoly.roots := by
      rw [roots_charpoly_absMatrix]; exact Multiset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩
    rw [roots_charpoly_absMatrix_completeBipartiteGraph hn₁ hn₂] at hi
    simp only [Multiset.mem_add, Multiset.mem_singleton, Multiset.mem_replicate] at hi
    rcases hi with (h | h) | ⟨_, h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have hsum_sq :
      ∑ k : Fin (Fintype.card (Fin n₁ ⊕ Fin n₂)), absEigenvalues G k ^ 2 = 2 * r ^ 2 := by
    have h1 : ∑ k : Fin (Fintype.card (Fin n₁ ⊕ Fin n₂)), absEigenvalues G k ^ 2 =
        ((absMatrix G).charpoly.roots.map (· ^ 2)).sum := by
      rw [roots_charpoly_absMatrix, Multiset.map_map, ← Finset.sum_eq_multiset_sum]
      rfl
    rw [h1, roots_charpoly_absMatrix_completeBipartiteGraph hn₁ hn₂]
    simp [r, two_mul]
  let i0 : Fin (Fintype.card (Fin n₁ ⊕ Fin n₂)) := ⟨0, by simp; omega⟩
  let iL : Fin (Fintype.card (Fin n₁ ⊕ Fin n₂)) := ⟨n₁ + n₂ - 1, by simp; omega⟩
  have hi0_ne : i0 ≠ i := fun h ↦ by have := congrArg Fin.val h; simp [i0] at this; omega
  have hiL_ne : iL ≠ i := fun h ↦ by have := congrArg Fin.val h; simp [iL] at this; omega
  have hi0L_ne : i0 ≠ iL := fun h ↦ by have := congrArg Fin.val h; simp [i0, iL] at this; omega
  have h3_le : absEigenvalues G i0 ^ 2 + absEigenvalues G iL ^ 2 + absEigenvalues G i ^ 2 ≤
      ∑ k : Fin (Fintype.card (Fin n₁ ⊕ Fin n₂)), absEigenvalues G k ^ 2 := by
    let s : Finset (Fin (Fintype.card (Fin n₁ ⊕ Fin n₂))) := {i0, iL, i}
    have hs1 : i0 ∉ ({iL, i} : Finset _) := by simp [hi0L_ne, hi0_ne]
    have hs2 : iL ∉ ({i} : Finset _) := by simp [hiL_ne]
    calc
      absEigenvalues G i0 ^ 2 + absEigenvalues G iL ^ 2 + absEigenvalues G i ^ 2
          = ∑ k ∈ s, absEigenvalues G k ^ 2 := by
            rw [Finset.sum_insert hs1, Finset.sum_insert hs2, Finset.sum_singleton, add_assoc]
      _ ≤ ∑ k : Fin (Fintype.card (Fin n₁ ⊕ Fin n₂)), absEigenvalues G k ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
  rw [absEigenvalues_completeBipartiteGraph_zero hn₁ hn₂,
    absEigenvalues_completeBipartiteGraph_last hn₁ hn₂, hsum_sq] at h3_le
  rcases hmem with h | h | h
  · rw [h] at h3_le; nlinarith [sq_pos_of_pos hr_pos]
  · rw [h] at h3_le; nlinarith [sq_pos_of_pos hr_pos]
  · exact h

private def starGraphIsoCompleteBipartite (d : ℕ) :
    SimpleGraph.starGraph (0 : Fin (d + 1)) ≃g completeBipartiteGraph (Fin 1) (Fin d) where
  toFun x := if hx : x = 0 then .inl 0 else .inr ⟨x.val - 1, by have := x.isLt; omega⟩
  invFun
    | .inl _ => 0
    | .inr k => k.succ
  left_inv x := by
    by_cases hx : x = 0
    · simp only [hx, ↓reduceDIte]
    · simp only [hx, ↓reduceDIte]
      ext
      simp only [Fin.val_succ]
      have hx0 : x.val ≠ 0 := fun h ↦ hx (Fin.ext h)
      omega
  right_inv
    | .inl a => by simp [Fin.eq_zero a]
    | .inr k => by simp [Fin.succ_ne_zero k]
  map_rel_iff' := by
    intro x y
    by_cases hx : x = 0 <;> by_cases hy : y = 0
    · simp [hx, hy]
    · simp [hx, hy, completeBipartiteGraph_adj, Ne.symm hy]
    · simp [hx, hy, completeBipartiteGraph_adj]
    · simp [hx, hy, completeBipartiteGraph_adj, starGraph_adj]

private lemma star_sqrt_eq (d : ℕ) :
    Real.sqrt ((1 : ℝ) * (d : ℝ) * (((1 : ℝ) + (d : ℝ) - 2) / ((1 : ℝ) + (d : ℝ)))) =
      Real.sqrt ((d : ℝ) * ((d : ℝ) - 1) / ((d : ℝ) + 1)) := by
  congr 1; ring

theorem charpoly_absMatrix_starGraph {d : ℕ} (hd : 1 ≤ d) :
    (absMatrix (SimpleGraph.starGraph (0 : Fin (d + 1)))).charpoly =
      (Polynomial.X - Polynomial.C (Real.sqrt ((d : ℝ) * ((d : ℝ) - 1) / ((d : ℝ) + 1)))) *
        (Polynomial.X + Polynomial.C (Real.sqrt ((d : ℝ) * ((d : ℝ) - 1) / ((d : ℝ) + 1)))) *
        Polynomial.X ^ (d - 1) := by
  rw [Iso.charpoly_absMatrix_eq (starGraphIsoCompleteBipartite d),
    charpoly_absMatrix_completeBipartiteGraph le_rfl hd, Nat.cast_one, star_sqrt_eq,
    show 1 + d - 2 = d - 1 by omega]

theorem roots_charpoly_absMatrix_starGraph {d : ℕ} (hd : 1 ≤ d) :
    (absMatrix (SimpleGraph.starGraph (0 : Fin (d + 1)))).charpoly.roots =
      {Real.sqrt ((d : ℝ) * ((d : ℝ) - 1) / ((d : ℝ) + 1))} +
        {-Real.sqrt ((d : ℝ) * ((d : ℝ) - 1) / ((d : ℝ) + 1))} +
        Multiset.replicate (d - 1) 0 := by
  rw [Iso.charpoly_absMatrix_eq (starGraphIsoCompleteBipartite d),
    roots_charpoly_absMatrix_completeBipartiteGraph le_rfl hd, Nat.cast_one, star_sqrt_eq,
    show 1 + d - 2 = d - 1 by omega]

theorem absSpectralRadius_starGraph (d : ℕ) :
    absSpectralRadius (SimpleGraph.starGraph (0 : Fin (d + 1))) =
      Real.sqrt ((d : ℝ) * ((d : ℝ) - 1) / ((d : ℝ) + 1)) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · let e : SimpleGraph.starGraph (0 : Fin 1) ≃g (⊥ : SimpleGraph (Fin 1)) :=
      { toEquiv := Equiv.refl _
        map_rel_iff' := by intro u v; fin_cases u; fin_cases v; simp }
    rw [Iso.absSpectralRadius_eq e, absSpectralRadius_bot]; norm_num
  · rw [Iso.absSpectralRadius_eq (starGraphIsoCompleteBipartite d),
      absSpectralRadius_completeBipartiteGraph le_rfl hd, Nat.cast_one, star_sqrt_eq]

theorem absEnergy_starGraph (d : ℕ) :
    absEnergy (SimpleGraph.starGraph (0 : Fin (d + 1))) =
      2 * Real.sqrt ((d : ℝ) * ((d : ℝ) - 1) / ((d : ℝ) + 1)) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · let e : SimpleGraph.starGraph (0 : Fin 1) ≃g (⊥ : SimpleGraph (Fin 1)) :=
      { toEquiv := Equiv.refl _
        map_rel_iff' := by intro u v; fin_cases u; fin_cases v; simp }
    rw [Iso.absEnergy_eq e, absEnergy_bot]; norm_num
  · rw [Iso.absEnergy_eq (starGraphIsoCompleteBipartite d),
      absEnergy_completeBipartiteGraph le_rfl hd, Nat.cast_one, star_sqrt_eq]

private def pathGraphThreeIsoStarGraph :
    SimpleGraph.pathGraph 3 ≃g SimpleGraph.starGraph (0 : Fin 3) where
  toEquiv := Equiv.swap 0 1
  map_rel_iff' := by
    intro u v
    fin_cases u <;> fin_cases v <;> decide

theorem charpoly_absMatrix_pathGraph_three :
    (absMatrix (SimpleGraph.pathGraph 3)).charpoly =
      (Polynomial.X - Polynomial.C (Real.sqrt (2 / 3))) *
        (Polynomial.X + Polynomial.C (Real.sqrt (2 / 3))) * Polynomial.X := by
  rw [Iso.charpoly_absMatrix_eq pathGraphThreeIsoStarGraph, charpoly_absMatrix_starGraph (by omega)]
  norm_num

theorem roots_charpoly_absMatrix_pathGraph_three :
    (absMatrix (SimpleGraph.pathGraph 3)).charpoly.roots =
      {Real.sqrt (2 / 3)} + {-Real.sqrt (2 / 3)} + {0} := by
  rw [Iso.charpoly_absMatrix_eq pathGraphThreeIsoStarGraph,
    roots_charpoly_absMatrix_starGraph (by omega)]
  norm_num

theorem absSpectralRadius_pathGraph_three :
    absSpectralRadius (SimpleGraph.pathGraph 3) = Real.sqrt (2 / 3) := by
  rw [Iso.absSpectralRadius_eq pathGraphThreeIsoStarGraph, absSpectralRadius_starGraph]
  norm_num

theorem absEnergy_pathGraph_three :
    absEnergy (SimpleGraph.pathGraph 3) = 2 * Real.sqrt (2 / 3) := by
  rw [Iso.absEnergy_eq pathGraphThreeIsoStarGraph, absEnergy_starGraph]
  norm_num

theorem absEigenvalues_pathGraph_three_zero :
    absEigenvalues (SimpleGraph.pathGraph 3) 0 = Real.sqrt (2 / 3) := by
  simpa [absSpectralRadius_def, weightedSpectralRadius_def, absEigenvalues_def] using
    absSpectralRadius_pathGraph_three

theorem absEigenvalues_pathGraph_three_one :
    absEigenvalues (SimpleGraph.pathGraph 3) 1 = 0 := by
  have heq := congrFun (Iso.absEigenvalues_eq pathGraphThreeIsoStarGraph) 1
  have heq' := congrFun (Iso.absEigenvalues_eq (starGraphIsoCompleteBipartite 2))
    (finCongr (by simp : Fintype.card (Fin 3) = Fintype.card (Fin (2 + 1))) 1)
  dsimp only [Function.comp_apply] at heq heq'
  rw [heq, heq']
  exact absEigenvalues_completeBipartiteGraph_mid le_rfl (by omega)
    (i := finCongr (by simp)
      (finCongr (by simp : Fintype.card (Fin 3) = Fintype.card (Fin (2 + 1)))
        (1 : Fin (Fintype.card (Fin 3)))))
    (by decide) (by decide)

theorem absEigenvalues_pathGraph_three_two :
    absEigenvalues (SimpleGraph.pathGraph 3) 2 = -Real.sqrt (2 / 3) := by
  have heq := congrFun (Iso.absEigenvalues_eq pathGraphThreeIsoStarGraph) 2
  have heq' := congrFun (Iso.absEigenvalues_eq (starGraphIsoCompleteBipartite 2))
    (finCongr (by simp : Fintype.card (Fin 3) = Fintype.card (Fin (2 + 1))) 2)
  dsimp only [Function.comp_apply] at heq heq'
  rw [heq, heq']
  have hlast := absEigenvalues_completeBipartiteGraph_last (n₁ := 1) (n₂ := 2) le_rfl (by omega)
  have hidx : finCongr (by simp)
      (finCongr (by simp : Fintype.card (Fin 3) = Fintype.card (Fin (2 + 1)))
        (2 : Fin (Fintype.card (Fin 3)))) =
      (⟨1 + 2 - 1, by simp⟩ : Fin (Fintype.card (Fin 1 ⊕ Fin 2))) := by
    ext; simp
  rw [hidx, hlast]
  congr 2
  norm_num

theorem absEnergy_pStarUnionqK2UnionrK1 (p d q r : ℕ) :
    absEnergy (pStarUnionqK2UnionrK1 p d q r) =
      (p : ℝ) * (2 * Real.sqrt ((d : ℝ) * ((d : ℝ) - 1) / ((d : ℝ) + 1))) := by
  dsimp only [pStarUnionqK2UnionrK1]
  rw [absEnergy_sum, absEnergy_disjointCopies, absEnergy_starGraph,
    absEnergy_pK2UnionqK1, add_zero]

theorem absEnergy_pBipartiteUnionqK2UnionrK1 {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂)
    (p q r : ℕ) :
    absEnergy (pBipartiteUnionqK2UnionrK1 p n₁ n₂ q r) =
      (p : ℝ) * (2 * Real.sqrt ((n₁ : ℝ) * (n₂ : ℝ) *
        (((n₁ : ℝ) + (n₂ : ℝ) - 2) / ((n₁ : ℝ) + (n₂ : ℝ))))) := by
  dsimp only [pBipartiteUnionqK2UnionrK1]
  rw [absEnergy_sum, absEnergy_disjointCopies,
    absEnergy_completeBipartiteGraph hn₁ hn₂, absEnergy_pK2UnionqK1, add_zero]

end BipartiteStarsAndPaths

end CanonicalFamilies

/-! ### 5. First and Second Spectral Moments -/

section SpectralMoments

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The sum of all $\mathcal{ABS}$ eigenvalues of a finite simple graph vanishes. -/
theorem sum_absEigenvalues_eq_zero :
    ∑ i : Fin (Fintype.card V), absEigenvalues G i = 0 :=
  G.sum_weightedAdjEigenvalues_eq_zero absWeight absWeight_comm

/-- The sum of squares of the $\mathcal{ABS}$ eigenvalues of `G` equals $2(m - H(G))$. -/
theorem sum_absEigenvalues_sq_eq :
    ∑ i : Fin (Fintype.card V), absEigenvalues G i ^ 2 =
      2 * ((G.edgeFinset.card : ℝ) - harmonicIndex G) := by
  have hH : (absMatrix G).IsHermitian := isHermitian_absMatrix G
  have hsum : ∑ i : Fin (Fintype.card V), absEigenvalues G i ^ 2 =
      ∑ v : V, hH.eigenvalues v ^ 2 := by
    refine Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))) _ _
      fun i ↦ ?_
    rw [absEigenvalues_def, weightedAdjEigenvalues_def]
    exact congrArg (· ^ 2) (Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hH i).symm
  have htr : ((absMatrix G) ^ 2).trace = ∑ v : V, hH.eigenvalues v ^ 2 := by
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using
      Matrix.IsHermitian.trace_pow_eq_sum_eigenvalues_pow hH 2
  have hmat : ((absMatrix G) ^ 2).trace =
      (∑ u : V, ∑ v : V, (if G.Adj u v then (1 : ℝ) else 0)) -
        (∑ u : V, ∑ v : V,
          if G.Adj u v then harmonicWeight (G.degree u) (G.degree v) else 0) := by
    rw [sq, Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases huv : G.Adj u v
    · have hdu : 1 ≤ G.degree u := by
        rw [← G.card_neighborFinset_eq_degree]
        exact Finset.one_le_card.mpr ⟨v, (G.mem_neighborFinset u v).mpr huv⟩
      have hdv : 1 ≤ G.degree v := by
        rw [← G.card_neighborFinset_eq_degree]
        exact Finset.one_le_card.mpr ⟨u, (G.mem_neighborFinset v u).mpr huv.symm⟩
      have hdeg2 : (2 : ℝ) ≤ (G.degree u : ℝ) + (G.degree v : ℝ) := by
        exact_mod_cast (show 2 ≤ G.degree u + G.degree v by omega)
      simp only [absMatrix_apply, huv, huv.symm, ↓reduceIte, absWeight_comm (G.degree v), ← sq,
        absWeight_sq_eq_one_sub_harmonicWeight hdeg2]
    · simp [absMatrix_apply, huv, G.adj_comm]
  have hedge : ∑ u : V, ∑ v : V, (if G.Adj u v then (1 : ℝ) else 0) =
      2 * (G.edgeFinset.card : ℝ) := by
    have h1 := G.degreeTopologicalIndex_adjWeight_eq_card_edgeFinset
    rw [degreeTopologicalIndex_def] at h1
    simp only [adjWeight_def] at h1
    linarith
  have hharm : ∑ u : V, ∑ v : V,
      (if G.Adj u v then harmonicWeight (G.degree u) (G.degree v) else 0) =
      2 * harmonicIndex G := by
    rw [harmonicIndex_def, degreeTopologicalIndex_def]
    ring
  rw [hsum, ← htr, hmat, hedge, hharm]
  ring

/-- The sum of pairwise products $\sum_{i < j} \eta_i \eta_j$ equals $H(G) - m$. -/
theorem sum_lt_absEigenvalues_mul_eq :
    ∑ i : Fin (Fintype.card V), ∑ j ∈ Finset.univ.filter (fun j ↦ i < j),
        absEigenvalues G i * absEigenvalues G j =
      harmonicIndex G - (G.edgeFinset.card : ℝ) := by
  let f : Fin (Fintype.card V) → ℝ := absEigenvalues G
  have hsplit : (∑ i, f i) ^ 2 =
      (∑ i, f i ^ 2) +
        2 * ∑ i, ∑ j ∈ Finset.univ.filter (fun j ↦ i < j), f i * f j := by
    rw [sq, Finset.sum_mul_sum]
    have htri : ∑ i, ∑ j, f i * f j =
        (∑ i, f i ^ 2) +
          (∑ i, ∑ j, (if i < j then f i * f j else 0)) +
          (∑ i, ∑ j, (if j < i then f i * f j else 0)) := by
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hdiag : f i ^ 2 = ∑ j, if j = i then f i * f j else 0 := by
        simp [sq]
      rw [hdiag, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rcases lt_trichotomy i j with hij | rfl | hji
      · simp [hij, hij.ne', hij.asymm]
      · simp
      · simp [hji, hji.ne, hji.asymm]
    have hswap : ∑ i, ∑ j, (if j < i then f i * f j else 0) =
        ∑ i, ∑ j, (if i < j then f i * f j else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp [mul_comm]
    rw [htri, hswap]
    simp_rw [← Finset.sum_filter]
    ring
  have h0 := sum_absEigenvalues_eq_zero G
  have h2 := sum_absEigenvalues_sq_eq G
  change ∑ i, f i = 0 at h0
  change ∑ i, f i ^ 2 = 2 * ((G.edgeFinset.card : ℝ) - harmonicIndex G) at h2
  rw [h0, zero_pow two_ne_zero, h2] at hsplit
  linarith

end SpectralMoments

end Papers.arxiv_2409_03287
