module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sathyanarayanan Rengaswami, Theodora
   Bourni, Vasileios Maroulas, "On the Relation between Graph Ricci Curvature and Community
   Structure", arXiv:2407.06197 (v1), https://arxiv.org/abs/2407.06197. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_06197.Defs

/-!
# Section 2.3: The $\alpha$-Ollivier–Ricci Curvature, Remark 2.3, and Complete Graph Curvature

This module formalizes Subsection 2.3 of Bourni–Maroulas–Rengaswami (`arXiv:2407.06197v1`):

1. **The $\alpha$-Lazy Random Walk and $\alpha$-Ollivier–Ricci Curvature**:
   - `lazyNeighborWeight G α x` and `lazyNeighborMeasure G α x`: the $\alpha$-lazy random walk
     probability distribution $m_x^\alpha$.
   - `lazyOllivierRicci G α x y`: the $\alpha$-Ollivier–Ricci curvature
     $\kappa^\alpha(e) = 1 - W(m_x^\alpha, m_y^\alpha)/d(x, y)$ (Equation (3)) and its
     unit-edge reduction $\kappa^\alpha(e) = 1 - W(m_x^\alpha, m_y^\alpha)$ (Equation (4)).
   - Compatibility `lazyOllivierRicci G 0 x y = G.ollivierRicci x y` at $\alpha = 0$.
2. **Remark 2.3 (General Curvature Proof Strategy)**:
   - Upper bound from any `1`-Lipschitz potential `f` (`lazyOllivierRicci_le_of_lipschitz`).
   - Lower bound from any transference plan `W` (`le_lazyOllivierRicci_of_isDiscreteCoupling`),
     together with reusable equivalence (`equivCoupling`) and involution (`involutionCoupling`)
     transference-plan constructors.
   - Sandwich equality (`lazyOllivierRicci_eq_of_le_of_ge`) and complementary-slackness certificate
     (`lazyOllivierRicci_eq_of_lipschitz_and_coupling`).
3. **Example 2.3(b) (Complete Graph $K_n$)**:
   - Exact curvature formula $\kappa^\alpha(u, v) = 1 - |\alpha - \frac{1-\alpha}{n-1}|$ on $K_n$
     for all $\alpha \in [0, 1]$ (`completeGraph_lazyOllivierRicci`), reducing for
     $\alpha \in [\frac{1}{n}, 1]$ to the paper's formula $\kappa^\alpha(u, v) =
     \frac{n(1-\alpha)}{n-1} > 0$ (`example_completeGraph_lazyOllivierRicci` and
     `example_completeGraph_lazyOllivierRicci_pos`) and for $\alpha \in [0, \frac{1}{n}]$ to
     $\kappa^\alpha(u, v) = \frac{n - 2 + n\alpha}{n - 1}$
     (`completeGraph_lazyOllivierRicci_small_alpha`).
   - Errata refutations for $\alpha \in [0, \frac{1}{n})$, $\alpha = 0$ (including $K_2$), and
     $\alpha = 1$ (`errata_completeGraph_small_alpha`, `errata_completeGraph_alpha_zero`,
     `errata_completeGraph_two_alpha_zero`, `errata_completeGraph_alpha_one`), together with sharp
     positivity repairs (`completeGraph_lazyOllivierRicci_pos_of_three_le`,
     `completeGraph_lazyOllivierRicci_pos_of_alpha_pos`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2407_06197

open MeasureTheory SimpleGraph Set
open scoped BigOperators ENNReal NNReal Sym2

variable {V : Type*}

/-! ### 1. The $\alpha$-Lazy Random Walk and $\alpha$-Ollivier–Ricci Curvature -/

section LazyOllivierRicci

variable (G : SimpleGraph V) [G.LocallyFinite]

/-- The $\alpha$-lazy random walk probability weight $m_x^\alpha(z)$ at node $x$
(Subsection 2.3, p. 4):
$$m_x^\alpha(z) = \begin{cases}
  \alpha, & z = x,\\
  \frac{1-\alpha}{d_x}, & (zx) \in \mathcal{E},\\
  0, & \text{otherwise.}
\end{cases}$$ -/
noncomputable def lazyNeighborWeight (α : ℝ) (x z : V) : ℝ := by
  classical
  exact if z = x then α
    else if G.Adj x z then (1 - α) / (G.degree x : ℝ)
    else 0

/-- Definitional unfolding of `lazyNeighborWeight`. -/
theorem lazyNeighborWeight_def [DecidableEq V] [DecidableRel G.Adj] (α : ℝ) (x z : V) :
    lazyNeighborWeight G α x z =
      if z = x then α else if G.Adj x z then (1 - α) / (G.degree x : ℝ) else 0 := by
  unfold lazyNeighborWeight
  split_ifs <;> rfl

/-- At `z = x`, $m_x^\alpha(x) = \alpha$. -/
@[simp]
theorem lazyNeighborWeight_self (α : ℝ) (x : V) :
    lazyNeighborWeight G α x x = α := by
  classical
  simp [lazyNeighborWeight]

/-- At an adjacent vertex `G.Adj x z`, $m_x^\alpha(z) = (1 - \alpha) / d_x$. -/
theorem lazyNeighborWeight_of_adj (α : ℝ) {x z : V} (hxz : G.Adj x z) :
    lazyNeighborWeight G α x z = (1 - α) / (G.degree x : ℝ) := by
  classical
  simp [lazyNeighborWeight, hxz.ne.symm, hxz]

/-- At a vertex `z ≠ x` not adjacent to `x`, $m_x^\alpha(z) = 0$. -/
theorem lazyNeighborWeight_of_not_adj (α : ℝ) {x z : V}
    (hne : z ≠ x) (hnadj : ¬ G.Adj x z) :
    lazyNeighborWeight G α x z = 0 := by
  classical
  simp [lazyNeighborWeight, hne, hnadj]

private lemma sum_erase_eq_sum_neighborFinset [Fintype V] [DecidableEq V]
    {M : Type*} [AddCommMonoid M] (α : ℝ) (x : V) (φ : ℝ → V → M)
    (hzero : ∀ z, φ 0 z = 0) :
    (∑ z ∈ Finset.univ.erase x, φ (lazyNeighborWeight G α x z) z) =
      ∑ z ∈ G.neighborFinset x, φ ((1 - α) / (G.degree x : ℝ)) z := by
  have hsub : G.neighborFinset x ⊆ Finset.univ.erase x := fun z hz ↦
    Finset.mem_erase.2 ⟨((G.mem_neighborFinset x z).1 hz).ne.symm, Finset.mem_univ z⟩
  rw [← Finset.sum_subset hsub (fun z hz hnot ↦ by
    have hne : z ≠ x := (Finset.mem_erase.1 hz).1
    have hnadj : ¬ G.Adj x z := fun h ↦ hnot ((G.mem_neighborFinset x z).2 h)
    rw [lazyNeighborWeight_of_not_adj G α hne hnadj, hzero])]
  refine Finset.sum_congr rfl fun z hz ↦ ?_
  rw [lazyNeighborWeight_of_adj G α ((G.mem_neighborFinset x z).1 hz)]

/-- For $\alpha \in [0, 1]$ and $d_x > 0$, `lazyNeighborWeight G α x` is a valid probability
weight vector summing to `1`. -/
theorem isWeightVec_lazyNeighborWeight [Fintype V] {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) {x : V} (hdeg : 0 < G.degree x) :
    MeasureTheory.IsWeightVec (lazyNeighborWeight G α x) := by
  classical
  refine ⟨fun z ↦ ?_, ?_⟩
  · dsimp only [lazyNeighborWeight]
    split_ifs
    · exact hα₀
    · exact div_nonneg (sub_nonneg.2 hα₁) (Nat.cast_nonneg _)
    · exact le_refl 0
  · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x), lazyNeighborWeight_self,
      sum_erase_eq_sum_neighborFinset G α x (fun w _ ↦ w) (fun _ ↦ rfl),
      Finset.sum_const, G.card_neighborFinset_eq_degree,
      nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hdeg.ne'), add_sub_cancel]

/-- Summing `f z * lazyNeighborWeight G α x z` over `z : V` decomposes into
`α * f x + ((1 - α) / d_x) * ∑ z ∈ G.neighborFinset x, f z`. -/
theorem sum_mul_lazyNeighborWeight [Fintype V] (α : ℝ) (x : V) (f : V → ℝ) :
    (∑ z : V, f z * lazyNeighborWeight G α x z) =
      α * f x + ((1 - α) / (G.degree x : ℝ)) * ∑ z ∈ G.neighborFinset x, f z := by
  classical
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x), lazyNeighborWeight_self,
    mul_comm (f x) α,
    sum_erase_eq_sum_neighborFinset G α x (fun w z ↦ f z * w) (fun _ ↦ mul_zero _),
    Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun z _ ↦ mul_comm _ _

/-- The $\alpha$-lazy random walk measure $m_x^\alpha$ on `G.WithGraphMetric`. -/
def lazyNeighborMeasure (α : ℝ) (x : V) : Measure (G.WithGraphMetric) :=
  ENNReal.ofReal α • Measure.dirac (G.toGraphMetric x) +
    ENNReal.ofReal (1 - α) • G.neighborUniformMeasure x

/-- Definitional equation for `lazyNeighborMeasure`. -/
theorem lazyNeighborMeasure_def (α : ℝ) (x : V) :
    lazyNeighborMeasure G α x =
      ENNReal.ofReal α • Measure.dirac (G.toGraphMetric x) +
        ENNReal.ofReal (1 - α) • G.neighborUniformMeasure x := rfl

/-- At $\alpha = 0$, `lazyNeighborMeasure G 0 x` equals `G.neighborUniformMeasure x`. -/
@[simp]
theorem lazyNeighborMeasure_zero (x : V) :
    lazyNeighborMeasure G 0 x = G.neighborUniformMeasure x := by
  simp [lazyNeighborMeasure]

/-- On a finite graph with $\alpha \le 1$ and $d_x > 0$, `lazyNeighborMeasure G α x` agrees
with `graphMeasure G (lazyNeighborWeight G α x)`. -/
theorem lazyNeighborMeasure_eq_graphMeasure [Fintype V] {α : ℝ}
    (hα₁ : α ≤ 1) {x : V} (hdeg : 0 < G.degree x) :
    lazyNeighborMeasure G α x = graphMeasure G (lazyNeighborWeight G α x) := by
  classical
  rw [graphMeasure_def, MeasureTheory.finiteProbMeasure_def,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x), lazyNeighborWeight_self,
    lazyNeighborMeasure_def,
    sum_erase_eq_sum_neighborFinset G α x
      (fun w z ↦ ENNReal.ofReal w • Measure.dirac (G.toGraphMetric z)) (fun _ ↦ by simp)]
  congr 1
  rw [G.neighborUniformMeasure_def, smul_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [div_eq_mul_inv, ENNReal.ofReal_mul (sub_nonneg.2 hα₁),
    ENNReal.ofReal_inv_of_pos (Nat.cast_pos.2 hdeg), ENNReal.ofReal_natCast]

/-- The **$\alpha$-Ollivier–Ricci curvature** $\kappa^\alpha(x, y) = 1 - W(m_x^\alpha, m_y^\alpha)
/ d(x, y)$ (Subsection 2.3, Equation (3)). -/
def lazyOllivierRicci (α : ℝ) (x y : V) : ℝ :=
  1 - (TauCeti.wassersteinEDist 1
      (lazyNeighborMeasure G α x) (lazyNeighborMeasure G α y)).toReal / (G.dist x y : ℝ)

/-- Definitional equation for `lazyOllivierRicci`. -/
theorem lazyOllivierRicci_def (α : ℝ) (x y : V) :
    lazyOllivierRicci G α x y =
      1 - (TauCeti.wassersteinEDist 1
        (lazyNeighborMeasure G α x) (lazyNeighborMeasure G α y)).toReal / (G.dist x y : ℝ) :=
  rfl

/-- At $\alpha = 0$, `lazyOllivierRicci G 0 x y` coincides with the standard non-lazy
`G.ollivierRicci x y` from `PaperLib.Combinatorics.GraphCurvature.OllivierRicci`. -/
@[simp]
theorem lazyOllivierRicci_zero (x y : V) :
    lazyOllivierRicci G 0 x y = G.ollivierRicci x y := by
  simp [lazyOllivierRicci, SimpleGraph.ollivierRicci_def]

/-- On an edge `G.Adj x y` ($d(x, y) = 1$), $\kappa^\alpha(x, y) = 1 - W(m_x^\alpha, m_y^\alpha)$
(Subsection 2.3, Equation (4)). -/
theorem lazyOllivierRicci_of_adj (α : ℝ) {x y : V} (hxy : G.Adj x y) :
    lazyOllivierRicci G α x y =
      1 - (TauCeti.wassersteinEDist 1
        (lazyNeighborMeasure G α x) (lazyNeighborMeasure G α y)).toReal := by
  rw [lazyOllivierRicci_def, SimpleGraph.dist_eq_one_iff_adj.2 hxy, Nat.cast_one, div_one]

/-- On a finite graph with $\alpha \le 1$ and `G.Adj x y`,
$\kappa^\alpha(x, y) = 1 - W(m_x^\alpha, m_y^\alpha)$ in terms of `graphWasserstein`. -/
theorem lazyOllivierRicci_eq_one_sub_graphWasserstein [Fintype V] {α : ℝ}
    (hα₁ : α ≤ 1) {x y : V} (hxy : G.Adj x y) :
    lazyOllivierRicci G α x y =
      1 - graphWasserstein G (lazyNeighborWeight G α x) (lazyNeighborWeight G α y) := by
  rw [lazyOllivierRicci_of_adj G α hxy, graphWasserstein_def,
    lazyNeighborMeasure_eq_graphMeasure G hα₁ (G.degree_pos_of_adj hxy),
    lazyNeighborMeasure_eq_graphMeasure G hα₁ (G.degree_pos_of_adj hxy.symm)]

/-- Every vertex in the support of $m_x^\alpha$ and every vertex in the support of $m_y^\alpha$
are mutually reachable across an edge `G.Adj x y`. -/
theorem reachable_of_lazyNeighborWeight_pos {α : ℝ} {x y u v : V}
    (hxy : G.Adj x y) (hu : 0 < lazyNeighborWeight G α x u)
    (hv : 0 < lazyNeighborWeight G α y v) :
    G.Reachable u v := by
  have hux : G.Reachable x u := by
    by_cases h1 : u = x
    · subst h1; exact Reachable.refl _
    · by_cases h2 : G.Adj x u
      · exact h2.reachable
      · rw [lazyNeighborWeight_of_not_adj G α h1 h2] at hu
        exact absurd hu (lt_irrefl 0)
  have hvy : G.Reachable y v := by
    by_cases h1 : v = y
    · subst h1; exact Reachable.refl _
    · by_cases h2 : G.Adj y v
      · exact h2.reachable
      · rw [lazyNeighborWeight_of_not_adj G α h1 h2] at hv
        exact absurd hv (lt_irrefl 0)
  exact hux.symm.trans (hxy.reachable.trans hvy)

/-- Symmetry of `lazyOllivierRicci` on finite graphs for $\alpha \in [0, 1]$ across an edge. -/
theorem lazyOllivierRicci_comm_of_adj [Finite V] {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) {x y : V} (hxy : G.Adj x y) :
    lazyOllivierRicci G α x y = lazyOllivierRicci G α y x := by
  cases nonempty_fintype V
  rw [lazyOllivierRicci_eq_one_sub_graphWasserstein G hα₁ hxy,
    lazyOllivierRicci_eq_one_sub_graphWasserstein G hα₁ hxy.symm,
    graphWasserstein_comm G
      (isWeightVec_lazyNeighborWeight G hα₀ hα₁ (G.degree_pos_of_adj hxy))
      (isWeightVec_lazyNeighborWeight G hα₀ hα₁ (G.degree_pos_of_adj hxy.symm))
      (fun u v hu hv ↦ reachable_of_lazyNeighborWeight_pos G hxy hu hv)]

/-! ### 2. Remark 2.3: General Strategy for Curvature Bounds and Exact Evaluations -/

/-- **Remark 2.3 (1) — Potential Upper Bound**: For any edge `G.Adj x y`, $\alpha \in [0, 1]$, and
`1`-Lipschitz potential function `f : V → ℝ`,
$$\kappa^\alpha(x, y) \le 1 - \sum_{z \in G} f(z)(m_x^\alpha(z) - m_y^\alpha(z)).$$ -/
theorem lazyOllivierRicci_le_of_lipschitz [Fintype V] {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) {x y : V} (hxy : G.Adj x y) {f : V → ℝ}
    (hf : ∀ a b, G.Adj a b → |f a - f b| ≤ 1) :
    lazyOllivierRicci G α x y ≤
      1 - ∑ z : V, f z * (lazyNeighborWeight G α x z - lazyNeighborWeight G α y z) := by
  rw [lazyOllivierRicci_eq_one_sub_graphWasserstein G hα₁ hxy]
  linarith [sum_mul_sub_le_graphWasserstein G
    (isWeightVec_lazyNeighborWeight G hα₀ hα₁ (G.degree_pos_of_adj hxy))
    (isWeightVec_lazyNeighborWeight G hα₀ hα₁ (G.degree_pos_of_adj hxy.symm))
    (fun u v hu hv ↦ reachable_of_lazyNeighborWeight_pos G hxy hu hv) hf]

/-- **Remark 2.3 (2) — Transference Plan Lower Bound**: For any edge `G.Adj x y`,
$\alpha \in [0, 1]$, and transference plan `W` between $m_x^\alpha$ and $m_y^\alpha$,
$$1 - \sum_{u,v} W_{uv} d(u,v) \le \kappa^\alpha(x, y).$$ -/
theorem le_lazyOllivierRicci_of_isDiscreteCoupling [Fintype V] {α : ℝ}
    (hα₁ : α ≤ 1) {x y : V} (hxy : G.Adj x y) {W : V → V → ℝ}
    (hW : MeasureTheory.IsDiscreteCoupling
      (lazyNeighborWeight G α x) (lazyNeighborWeight G α y) W) :
    1 - planCost G W ≤ lazyOllivierRicci G α x y := by
  rw [lazyOllivierRicci_eq_one_sub_graphWasserstein G hα₁ hxy]
  linarith [graphWasserstein_le_planCost G hW
    (fun u v hu hv ↦ reachable_of_lazyNeighborWeight_pos G hxy hu hv)]

/-- **Remark 2.3 (3) — Sandwich Principle**: If $\kappa^\alpha(x, y) \le C$ and
$C \le \kappa^\alpha(x, y)$, then $\kappa^\alpha(x, y) = C$. -/
theorem lazyOllivierRicci_eq_of_le_of_ge (α : ℝ) (x y : V) {C : ℝ}
    (hub : lazyOllivierRicci G α x y ≤ C) (hlb : C ≤ lazyOllivierRicci G α x y) :
    lazyOllivierRicci G α x y = C :=
  le_antisymm hub hlb

/-- **Exact Curvature Certificate**: If `f : V → ℝ` is `1`-Lipschitz and `W` is a transference plan
between $m_x^\alpha$ and $m_y^\alpha$ satisfying `(G.dist u v : ℝ) ≤ f u - f v` wherever
`W u v ≠ 0`, then
$$\kappa^\alpha(x, y) = 1 - \sum_{z \in G} f(z)(m_x^\alpha(z) - m_y^\alpha(z)).$$ -/
theorem lazyOllivierRicci_eq_of_lipschitz_and_coupling [Fintype V] {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) {x y : V} (hxy : G.Adj x y) {f : V → ℝ}
    (hf : ∀ a b, G.Adj a b → |f a - f b| ≤ 1) {W : V → V → ℝ}
    (hW : MeasureTheory.IsDiscreteCoupling
      (lazyNeighborWeight G α x) (lazyNeighborWeight G α y) W)
    (hdist : ∀ u v, W u v ≠ 0 → (G.dist u v : ℝ) ≤ f u - f v) :
    lazyOllivierRicci G α x y =
      1 - ∑ z : V, f z * (lazyNeighborWeight G α x z - lazyNeighborWeight G α y z) := by
  refine lazyOllivierRicci_eq_of_le_of_ge G α x y
    (lazyOllivierRicci_le_of_lipschitz G hα₀ hα₁ hxy hf) ?_
  linarith [le_lazyOllivierRicci_of_isDiscreteCoupling G hα₁ hxy hW,
    planCost_le_sum_mul_sub_of_dist_le G hW hdist]

end LazyOllivierRicci

section CouplingConstructors

/-- Deterministic transference plan pushing `μ : V → ℝ` forward along an equivalence `τ : V ≃ V`. -/
noncomputable def equivCoupling (τ : V ≃ V) (μ : V → ℝ) (u v : V) : ℝ := by
  classical
  exact if v = τ u then μ u else 0

/-- Diagonal evaluation of `equivCoupling` at `(u, τ u)`. -/
@[simp]
theorem equivCoupling_apply_self (τ : V ≃ V) (μ : V → ℝ) (u : V) :
    equivCoupling τ μ u (τ u) = μ u := by
  classical
  simp [equivCoupling]

/-- Off-diagonal vanishing of `equivCoupling` when `v ≠ τ u`. -/
theorem equivCoupling_apply_of_ne (τ : V ≃ V) (μ : V → ℝ) {u v : V} (hv : v ≠ τ u) :
    equivCoupling τ μ u v = 0 := by
  classical
  simp [equivCoupling, hv]

/-- `equivCoupling τ μ` is a valid discrete coupling between `μ` and `ν` whenever `μ ≥ 0` and
`ν (τ u) = μ u` for all `u`. -/
theorem isDiscreteCoupling_equivCoupling [Fintype V] (τ : V ≃ V) (μ ν : V → ℝ)
    (hμ : ∀ u, 0 ≤ μ u) (hν : ∀ u, ν (τ u) = μ u) :
    MeasureTheory.IsDiscreteCoupling μ ν (equivCoupling τ μ) := by
  classical
  refine ⟨fun u v ↦ ?_, fun u ↦ by simp [equivCoupling], fun v ↦ ?_⟩
  · dsimp only [equivCoupling]; split_ifs
    · exact hμ u
    · exact le_refl 0
  · have hrew : ∀ u : V, (if v = τ u then μ u else 0) = if u = τ.symm v then μ u else 0 :=
      fun u ↦ by
        by_cases h : v = τ u
        · rw [h]; simp
        · have h' : u ≠ τ.symm v := fun heq ↦ h (by simp [heq])
          simp [h, h']
    simp only [equivCoupling, hrew, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have := hν (τ.symm v)
    simpa using this.symm

/-- The transportation cost of `equivCoupling τ μ` is `∑ u, μ u * d(u, τ u)`. -/
theorem planCost_equivCoupling [Fintype V] (G : SimpleGraph V) (τ : V ≃ V) (μ : V → ℝ) :
    planCost G (equivCoupling τ μ) = ∑ u : V, μ u * (G.dist u (τ u) : ℝ) := by
  classical
  rw [planCost_def]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  simp [equivCoupling]

/-- Involution transference plan between `μ` and `ν` keeping `min (μ x) (μ y)` stationary at `x`
and `y` and transporting all other mass along an involution `σ : V ≃ V` swapping `x` and `y`. -/
noncomputable def involutionCoupling (σ : V ≃ V) (x y : V) (μ : V → ℝ) (u v : V) : ℝ := by
  classical
  let c := min (μ x) (μ y)
  exact if u = x then
    if v = x then c else if v = y then μ x - c else 0
  else if u = y then
    if v = y then c else if v = x then μ y - c else 0
  else if v = σ u then μ u else 0

/-- `involutionCoupling σ x y μ` is a valid discrete coupling when `σ` is an involution swapping
`x ≠ y` and satisfying `ν (σ u) = μ u`. -/
theorem isDiscreteCoupling_involutionCoupling [Fintype V] (σ : V ≃ V) {x y : V} (hxy : x ≠ y)
    (hσx : σ x = y) (hσy : σ y = x) (hinv : ∀ u, σ (σ u) = u) (μ ν : V → ℝ)
    (hμ : ∀ u, 0 ≤ μ u) (hν : ∀ u, ν (σ u) = μ u) :
    MeasureTheory.IsDiscreteCoupling μ ν (involutionCoupling σ x y μ) := by
  classical
  set c := min (μ x) (μ y)
  have hc_nonneg : 0 ≤ c := le_min (hμ x) (hμ y)
  have hcx : 0 ≤ μ x - c := sub_nonneg.2 (min_le_left _ _)
  have hcy : 0 ≤ μ y - c := sub_nonneg.2 (min_le_right _ _)
  refine ⟨fun u v ↦ ?_, fun u ↦ ?_, fun v ↦ ?_⟩
  · dsimp only [involutionCoupling]
    split_ifs <;> first | exact hc_nonneg | exact hcx | exact hcy | exact hμ u | exact le_refl 0
  · by_cases hux : u = x
    · rw [hux]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x),
        ← Finset.add_sum_erase (Finset.univ.erase x) _
          (Finset.mem_erase.2 ⟨hxy.symm, Finset.mem_univ y⟩)]
      have hz : ∑ v ∈ (Finset.univ.erase x).erase y, involutionCoupling σ x y μ x v = 0 :=
        Finset.sum_eq_zero fun v hv ↦ by
          have hvy : v ≠ y := (Finset.mem_erase.1 hv).1
          have hvx : v ≠ x := (Finset.mem_erase.1 (Finset.mem_of_mem_erase hv)).1
          simp [involutionCoupling, hvx, hvy]
      rw [hz, add_zero]
      simp [involutionCoupling, hxy.symm]
    · by_cases huy : u = y
      · rw [huy]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ y),
          ← Finset.add_sum_erase (Finset.univ.erase y) _
            (Finset.mem_erase.2 ⟨hxy, Finset.mem_univ x⟩)]
        have hz : ∑ v ∈ (Finset.univ.erase y).erase x, involutionCoupling σ x y μ y v = 0 :=
          Finset.sum_eq_zero fun v hv ↦ by
            have hvx : v ≠ x := (Finset.mem_erase.1 hv).1
            have hvy : v ≠ y := (Finset.mem_erase.1 (Finset.mem_of_mem_erase hv)).1
            simp [involutionCoupling, hxy.symm, hvx, hvy]
        rw [hz, add_zero]
        simp [involutionCoupling, hxy, hxy.symm]
      · simp [involutionCoupling, hux, huy]
  · by_cases hvx : v = x
    · rw [hvx]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x),
        ← Finset.add_sum_erase (Finset.univ.erase x) _
          (Finset.mem_erase.2 ⟨hxy.symm, Finset.mem_univ y⟩)]
      have hz : ∑ u ∈ (Finset.univ.erase x).erase y, involutionCoupling σ x y μ u x = 0 :=
        Finset.sum_eq_zero fun u hu ↦ by
          have huy : u ≠ y := (Finset.mem_erase.1 hu).1
          have hux : u ≠ x := (Finset.mem_erase.1 (Finset.mem_of_mem_erase hu)).1
          have hσu : x ≠ σ u := fun h ↦ huy (by rw [← hinv u, ← h, hσx])
          simp [involutionCoupling, hux, huy, hσu]
      rw [hz, add_zero]
      have hνx : ν x = μ y := by rw [← hσy, hν y]
      simp [involutionCoupling, hxy, hxy.symm, hνx]
    · by_cases hvy : v = y
      · rw [hvy]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x),
          ← Finset.add_sum_erase (Finset.univ.erase x) _
            (Finset.mem_erase.2 ⟨hxy.symm, Finset.mem_univ y⟩)]
        have hz : ∑ u ∈ (Finset.univ.erase x).erase y, involutionCoupling σ x y μ u y = 0 :=
          Finset.sum_eq_zero fun u hu ↦ by
            have huy : u ≠ y := (Finset.mem_erase.1 hu).1
            have hux : u ≠ x := (Finset.mem_erase.1 (Finset.mem_of_mem_erase hu)).1
            have hσu : y ≠ σ u := fun h ↦ hux (by rw [← hinv u, ← h, hσy])
            simp [involutionCoupling, hux, huy, hσu]
        rw [hz, add_zero]
        have hνy : ν y = μ x := by rw [← hσx, hν x]
        simp [involutionCoupling, hxy.symm, hνy]
      · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (σ v))]
        have hσvx : σ v ≠ x := fun h ↦ hvy (by rw [← hinv v, h, hσx])
        have hσvy : σ v ≠ y := fun h ↦ hvx (by rw [← hinv v, h, hσy])
        have hz : ∑ u ∈ Finset.univ.erase (σ v), involutionCoupling σ x y μ u v = 0 :=
          Finset.sum_eq_zero fun u hu ↦ by
            have huσ : u ≠ σ v := (Finset.mem_erase.1 hu).1
            have hvσ : v ≠ σ u := fun h ↦ huσ (by rw [h, hinv u])
            by_cases hux : u = x
            · rw [hux]; simp [involutionCoupling, hvx, hvy]
            · by_cases huy : u = y
              · rw [huy]; simp [involutionCoupling, hxy.symm, hvx, hvy]
              · simp [involutionCoupling, hux, huy, hvσ]
        rw [hz, add_zero]
        have hνv : ν v = μ (σ v) := by conv_lhs => rw [← hinv v, hν (σ v)]
        simp [involutionCoupling, hσvx, hσvy, hinv v, hνv]

/-- On an edge `G.Adj x y`, the transportation cost of `involutionCoupling σ x y μ` equals
`(μ x + μ y - 2 * min (μ x) (μ y)) + ∑ u ∈ (Finset.univ.erase x).erase y, μ u * d(u, σ u)`. -/
theorem planCost_involutionCoupling [Fintype V] [DecidableEq V] (G : SimpleGraph V) (σ : V ≃ V)
    {x y : V} (hxy : G.Adj x y) (μ : V → ℝ) :
    planCost G (involutionCoupling σ x y μ) =
      (μ x + μ y - 2 * min (μ x) (μ y)) +
        ∑ u ∈ (Finset.univ.erase x).erase y, μ u * (G.dist u (σ u) : ℝ) := by
  rw [planCost_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x),
    ← Finset.add_sum_erase (Finset.univ.erase x) _
      (Finset.mem_erase.2 ⟨hxy.ne.symm, Finset.mem_univ y⟩)]
  have hrow_x : (∑ v : V, involutionCoupling σ x y μ x v * (G.dist x v : ℝ)) =
      μ x - min (μ x) (μ y) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x),
      ← Finset.add_sum_erase (Finset.univ.erase x) _
        (Finset.mem_erase.2 ⟨hxy.ne.symm, Finset.mem_univ y⟩)]
    have hz : ∑ v ∈ (Finset.univ.erase x).erase y,
        involutionCoupling σ x y μ x v * (G.dist x v : ℝ) = 0 :=
      Finset.sum_eq_zero fun v hv ↦ by
        have hvy : v ≠ y := (Finset.mem_erase.1 hv).1
        have hvx : v ≠ x := (Finset.mem_erase.1 (Finset.mem_of_mem_erase hv)).1
        simp [involutionCoupling, hvx, hvy]
    rw [hz, add_zero]
    simp [involutionCoupling, hxy.ne.symm, SimpleGraph.dist_eq_one_iff_adj.2 hxy]
  have hrow_y : (∑ v : V, involutionCoupling σ x y μ y v * (G.dist y v : ℝ)) =
      μ y - min (μ x) (μ y) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ y),
      ← Finset.add_sum_erase (Finset.univ.erase y) _
        (Finset.mem_erase.2 ⟨hxy.ne, Finset.mem_univ x⟩)]
    have hz : ∑ v ∈ (Finset.univ.erase y).erase x,
        involutionCoupling σ x y μ y v * (G.dist y v : ℝ) = 0 :=
      Finset.sum_eq_zero fun v hv ↦ by
        have hvx : v ≠ x := (Finset.mem_erase.1 hv).1
        have hvy : v ≠ y := (Finset.mem_erase.1 (Finset.mem_of_mem_erase hv)).1
        simp [involutionCoupling, hxy.ne.symm, hvx, hvy]
    rw [hz, add_zero]
    simp [involutionCoupling, hxy.ne, hxy.ne.symm, SimpleGraph.dist_eq_one_iff_adj.2 hxy.symm]
  have hrest : (∑ u ∈ (Finset.univ.erase x).erase y,
      ∑ v : V, involutionCoupling σ x y μ u v * (G.dist u v : ℝ)) =
      ∑ u ∈ (Finset.univ.erase x).erase y, μ u * (G.dist u (σ u) : ℝ) :=
    Finset.sum_congr rfl fun u hu ↦ by
      have huy : u ≠ y := (Finset.mem_erase.1 hu).1
      have hux : u ≠ x := (Finset.mem_erase.1 (Finset.mem_of_mem_erase hu)).1
      simp [involutionCoupling, hux, huy]
  rw [hrow_x, hrow_y, hrest]
  ring

end CouplingConstructors

/-! ### 3. Example 2.3(b): Complete Graph $K_n$ -/

/-- **Example 2.3(b) (General $\alpha \in [0, 1]$)**: On the complete graph $K_n$
(`⊤ : SimpleGraph V` with $n = |V| \ge 2$), every edge $u \neq v$ has
$$\kappa^\alpha(u, v) = 1 - \left|\alpha - \frac{1-\alpha}{n-1}\right|.$$ -/
theorem completeGraph_lazyOllivierRicci [Fintype V] [(⊤ : SimpleGraph V).LocallyFinite]
    {u v : V} (hcard : 2 ≤ Fintype.card V) (hne : u ≠ v) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    lazyOllivierRicci (⊤ : SimpleGraph V) α u v =
      1 - |α - (1 - α) / ((Fintype.card V : ℝ) - 1)| := by
  classical
  have huv : (⊤ : SimpleGraph V).Adj u v := hne
  have hdeg : ∀ w : V, ((⊤ : SimpleGraph V).degree w : ℝ) = (Fintype.card V : ℝ) - 1 :=
    SimpleGraph.top_degree_real (by omega)
  have hw_eq : ∀ z : V, z ≠ u → z ≠ v →
      lazyNeighborWeight (⊤ : SimpleGraph V) α u z =
        lazyNeighborWeight (⊤ : SimpleGraph V) α v z := fun z hzu hzv ↦ by
    rw [lazyNeighborWeight_of_adj (⊤ : SimpleGraph V) α hzu.symm,
      lazyNeighborWeight_of_adj (⊤ : SimpleGraph V) α hzv.symm, hdeg u, hdeg v]
  have hwu : lazyNeighborWeight (⊤ : SimpleGraph V) α u u = α :=
    lazyNeighborWeight_self (⊤ : SimpleGraph V) α u
  have hwv : lazyNeighborWeight (⊤ : SimpleGraph V) α v v = α :=
    lazyNeighborWeight_self (⊤ : SimpleGraph V) α v
  have hwuv : lazyNeighborWeight (⊤ : SimpleGraph V) α u v =
      (1 - α) / ((Fintype.card V : ℝ) - 1) := by
    rw [lazyNeighborWeight_of_adj (⊤ : SimpleGraph V) α huv, hdeg u]
  have hwvu : lazyNeighborWeight (⊤ : SimpleGraph V) α v u =
      (1 - α) / ((Fintype.card V : ℝ) - 1) := by
    rw [lazyNeighborWeight_of_adj (⊤ : SimpleGraph V) α huv.symm, hdeg v]
  have hsum : ∀ f : V → ℝ,
      (∑ z : V, f z * (lazyNeighborWeight (⊤ : SimpleGraph V) α u z -
        lazyNeighborWeight (⊤ : SimpleGraph V) α v z)) =
        (α - (1 - α) / ((Fintype.card V : ℝ) - 1)) * (f u - f v) := fun f ↦ by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u),
      ← Finset.add_sum_erase (Finset.univ.erase u) _
        (Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ v⟩)]
    have hzero : ∑ z ∈ (Finset.univ.erase u).erase v,
        f z * (lazyNeighborWeight (⊤ : SimpleGraph V) α u z -
          lazyNeighborWeight (⊤ : SimpleGraph V) α v z) = 0 :=
      Finset.sum_eq_zero fun z hz ↦ by
        have hzv : z ≠ v := (Finset.mem_erase.1 hz).1
        have hzu : z ≠ u := (Finset.mem_erase.1 (Finset.mem_of_mem_erase hz)).1
        rw [hw_eq z hzu hzv, sub_self, mul_zero]
    rw [hzero, add_zero, hwu, hwv, hwuv, hwvu]
    ring
  refine lazyOllivierRicci_eq_of_le_of_ge (⊤ : SimpleGraph V) α u v ?_ ?_
  · rcases le_total 0 (α - (1 - α) / ((Fintype.card V : ℝ) - 1)) with hδ | hδ
    · rw [abs_of_nonneg hδ]
      let f : V → ℝ := fun z ↦ if z = u then 1 else 0
      have hle := lazyOllivierRicci_le_of_lipschitz (⊤ : SimpleGraph V) hα₀ hα₁ huv
        (f := f) (fun _ _ _ ↦ by dsimp only [f]; split_ifs <;> norm_num)
      have hfu : f u - f v = 1 := by simp [f, hne.symm]
      rw [hsum f, hfu, mul_one] at hle
      exact hle
    · rw [abs_of_nonpos hδ]
      let f : V → ℝ := fun z ↦ if z = v then 1 else 0
      have hle := lazyOllivierRicci_le_of_lipschitz (⊤ : SimpleGraph V) hα₀ hα₁ huv
        (f := f) (fun _ _ _ ↦ by dsimp only [f]; split_ifs <;> norm_num)
      have hfv : f u - f v = -1 := by simp [f, hne]
      rw [hsum f, hfv] at hle
      linarith
  · let σ : V ≃ V := Equiv.swap u v
    have hμ : MeasureTheory.IsWeightVec (lazyNeighborWeight (⊤ : SimpleGraph V) α u) :=
      isWeightVec_lazyNeighborWeight (⊤ : SimpleGraph V) hα₀ hα₁
        ((⊤ : SimpleGraph V).degree_pos_of_adj huv)
    have hW := isDiscreteCoupling_involutionCoupling σ hne (Equiv.swap_apply_left u v)
      (Equiv.swap_apply_right u v) (Equiv.swap_apply_self u v)
      (lazyNeighborWeight (⊤ : SimpleGraph V) α u)
      (lazyNeighborWeight (⊤ : SimpleGraph V) α v) hμ.nonneg (fun z ↦ by
        by_cases hzu : z = u
        · rw [hzu, show σ u = v from Equiv.swap_apply_left u v, hwv, hwu]
        · by_cases hzv : z = v
          · rw [hzv, show σ v = u from Equiv.swap_apply_right u v, hwvu, hwuv]
          · rw [show σ z = z from Equiv.swap_apply_of_ne_of_ne hzu hzv, hw_eq z hzu hzv])
    have hlb := le_lazyOllivierRicci_of_isDiscreteCoupling (⊤ : SimpleGraph V) hα₁ huv hW
    rw [planCost_involutionCoupling (⊤ : SimpleGraph V) σ huv] at hlb
    have hrest : ∑ z ∈ (Finset.univ.erase u).erase v,
        lazyNeighborWeight (⊤ : SimpleGraph V) α u z *
          ((⊤ : SimpleGraph V).dist z (σ z) : ℝ) = 0 :=
      Finset.sum_eq_zero fun z hz ↦ by
        have hzv : z ≠ v := (Finset.mem_erase.1 hz).1
        have hzu : z ≠ u := (Finset.mem_erase.1 (Finset.mem_of_mem_erase hz)).1
        simp [σ, Equiv.swap_apply_of_ne_of_ne hzu hzv]
    rw [hrest, add_zero, hwu, hwuv] at hlb
    have habs : α + (1 - α) / ((Fintype.card V : ℝ) - 1) -
        2 * min α ((1 - α) / ((Fintype.card V : ℝ) - 1)) =
        |α - (1 - α) / ((Fintype.card V : ℝ) - 1)| := by
      rcases le_total α ((1 - α) / ((Fintype.card V : ℝ) - 1)) with h | h
      · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.2 h)]; ring
      · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.2 h)]; ring
    linarith

/-- **Example 2.3(b) (Paper Formula, p. 5)**: On the complete graph $K_n$ (`⊤ : SimpleGraph V`
with $n = |V| \ge 2$), for $\alpha \in [\frac{1}{n}, 1]$, every edge $u \neq v$ has curvature
$$\kappa^\alpha(u, v) = \frac{n(1-\alpha)}{n-1},$$
which is strictly positive for $\alpha < 1$. -/
theorem example_completeGraph_lazyOllivierRicci [Fintype V] [(⊤ : SimpleGraph V).LocallyFinite]
    {u v : V} (hcard : 2 ≤ Fintype.card V) (hne : u ≠ v) {α : ℝ}
    (hα : (Fintype.card V : ℝ)⁻¹ ≤ α) (hα₁ : α ≤ 1) :
    lazyOllivierRicci (⊤ : SimpleGraph V) α u v =
      (Fintype.card V : ℝ) * (1 - α) / ((Fintype.card V : ℝ) - 1) := by
  have hn : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hcard
  have hn1 : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by linarith
  have hn0 : (0 : ℝ) < Fintype.card V := by linarith
  have hα₀ : 0 ≤ α := le_trans (by positivity) hα
  rw [completeGraph_lazyOllivierRicci hcard hne hα₀ hα₁]
  have hδ : 0 ≤ α - (1 - α) / ((Fintype.card V : ℝ) - 1) := by
    rw [sub_nonneg, div_le_iff₀ hn1]
    have hmul : 1 ≤ α * (Fintype.card V : ℝ) := by
      have := mul_le_mul_of_nonneg_right hα hn0.le
      rwa [inv_mul_cancel₀ hn0.ne'] at this
    linarith
  rw [abs_of_nonneg hδ]
  field_simp [hn1.ne']
  ring

/-- On $K_n$ ($n \ge 2$) with $\alpha \in [\frac{1}{n}, 1)$, every edge has strictly positive
curvature $\kappa^\alpha(u, v) > 0$. -/
theorem example_completeGraph_lazyOllivierRicci_pos [Fintype V]
    [(⊤ : SimpleGraph V).LocallyFinite] {u v : V} (hcard : 2 ≤ Fintype.card V) (hne : u ≠ v)
    {α : ℝ} (hα : (Fintype.card V : ℝ)⁻¹ ≤ α) (hα₁ : α < 1) :
    0 < lazyOllivierRicci (⊤ : SimpleGraph V) α u v := by
  rw [example_completeGraph_lazyOllivierRicci hcard hne hα hα₁.le]
  have hn : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hcard
  exact div_pos (mul_pos (by linarith) (sub_pos.2 hα₁)) (by linarith)

/-- On the complete graph $K_n$ ($n \ge 2$) with $\alpha \in [0, \frac{1}{n}]$, every edge
$u \neq v$ has curvature
$$\kappa^\alpha(u, v) = \frac{n - 2 + n\alpha}{n - 1}.$$ -/
theorem completeGraph_lazyOllivierRicci_small_alpha [Fintype V]
    [(⊤ : SimpleGraph V).LocallyFinite] {u v : V} (hcard : 2 ≤ Fintype.card V) (hne : u ≠ v)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα : α ≤ (Fintype.card V : ℝ)⁻¹) :
    lazyOllivierRicci (⊤ : SimpleGraph V) α u v =
      ((Fintype.card V : ℝ) - 2 + (Fintype.card V : ℝ) * α) / ((Fintype.card V : ℝ) - 1) := by
  have hn : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hcard
  have hn1 : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by linarith
  have hn0 : (0 : ℝ) < Fintype.card V := by linarith
  have hα₁ : α ≤ 1 := hα.trans (inv_le_one_of_one_le₀ (by linarith))
  rw [completeGraph_lazyOllivierRicci hcard hne hα₀ hα₁]
  have hδ : α - (1 - α) / ((Fintype.card V : ℝ) - 1) ≤ 0 := by
    rw [sub_nonpos, le_div_iff₀ hn1]
    have hmul : α * (Fintype.card V : ℝ) ≤ 1 := by
      have := mul_le_mul_of_nonneg_right hα hn0.le
      rwa [inv_mul_cancel₀ hn0.ne'] at this
    linarith
  rw [abs_of_nonpos hδ]
  field_simp [hn1.ne']
  ring

/-- **Errata counterexample**: On $K_n$ ($n \ge 2$), for every $\alpha \in [0, \frac{1}{n})$,
the true curvature $\kappa^\alpha(u, v)$ is strictly smaller than the claimed formula
$\frac{n(1-\alpha)}{n-1}$. -/
theorem errata_completeGraph_small_alpha [Fintype V] [(⊤ : SimpleGraph V).LocallyFinite]
    {u v : V} (hcard : 2 ≤ Fintype.card V) (hne : u ≠ v) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα : α < (Fintype.card V : ℝ)⁻¹) :
    lazyOllivierRicci (⊤ : SimpleGraph V) α u v <
      (Fintype.card V : ℝ) * (1 - α) / ((Fintype.card V : ℝ) - 1) := by
  rw [completeGraph_lazyOllivierRicci_small_alpha hcard hne hα₀ hα.le]
  have hn : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hcard
  have hn1 : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by linarith
  have hn0 : (0 : ℝ) < Fintype.card V := by linarith
  have hmul : α * (Fintype.card V : ℝ) < 1 := by
    have := mul_lt_mul_of_pos_right hα hn0
    rwa [inv_mul_cancel₀ hn0.ne'] at this
  rw [div_lt_div_iff_of_pos_right hn1]
  linarith

/-- **Errata counterexample ($\alpha = 0$)**: At $\alpha = 0$ on $K_n$ ($n \ge 2$), the non-lazy
Ollivier–Ricci curvature equals $\frac{n - 2}{n - 1}$ and therefore disagrees with
$\frac{n}{n - 1}$. -/
theorem errata_completeGraph_alpha_zero [Fintype V] [(⊤ : SimpleGraph V).LocallyFinite]
    {u v : V} (hcard : 2 ≤ Fintype.card V) (hne : u ≠ v) :
    (⊤ : SimpleGraph V).ollivierRicci u v =
      ((Fintype.card V : ℝ) - 2) / ((Fintype.card V : ℝ) - 1) ∧
    (⊤ : SimpleGraph V).ollivierRicci u v ≠
      (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 1) := by
  have hn : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hcard
  have hn0 : (0 : ℝ) < Fintype.card V := by linarith
  have hinv_pos : (0 : ℝ) < (Fintype.card V : ℝ)⁻¹ := inv_pos.2 hn0
  have hval : (⊤ : SimpleGraph V).ollivierRicci u v =
      ((Fintype.card V : ℝ) - 2) / ((Fintype.card V : ℝ) - 1) := by
    rw [← lazyOllivierRicci_zero,
      completeGraph_lazyOllivierRicci_small_alpha hcard hne le_rfl hinv_pos.le]
    ring
  refine ⟨hval, ?_⟩
  have hlt := errata_completeGraph_small_alpha hcard hne le_rfl hinv_pos
  rw [lazyOllivierRicci_zero, sub_zero, mul_one] at hlt
  exact ne_of_lt hlt

/-- **Errata counterexample ($K_2$, $\alpha = 0$)**: On $K_2$ at $\alpha = 0$, the curvature
vanishes, refuting strict positivity $\kappa > 0$. -/
theorem errata_completeGraph_two_alpha_zero [Fintype V] [(⊤ : SimpleGraph V).LocallyFinite]
    {u v : V} (hcard : Fintype.card V = 2) (hne : u ≠ v) :
    (⊤ : SimpleGraph V).ollivierRicci u v = 0 := by
  have h := (errata_completeGraph_alpha_zero (by omega : 2 ≤ Fintype.card V) hne).1
  rw [h, hcard]
  norm_num

/-- **Errata counterexample ($\alpha = 1$)**: At $\alpha = 1$ on $K_n$ ($n \ge 2$), the lazy
curvature vanishes, refuting strict positivity $\kappa > 0$. -/
theorem errata_completeGraph_alpha_one [Fintype V] [(⊤ : SimpleGraph V).LocallyFinite]
    {u v : V} (hcard : 2 ≤ Fintype.card V) (hne : u ≠ v) :
    lazyOllivierRicci (⊤ : SimpleGraph V) 1 u v = 0 := by
  have hn : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hcard
  have hinv : (Fintype.card V : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  rw [example_completeGraph_lazyOllivierRicci hcard hne hinv le_rfl]
  simp

/-- **Sharp positivity repair ($n \ge 3$)**: On $K_n$ with $n \ge 3$, every edge has strictly
positive curvature $\kappa^\alpha(u, v) > 0$ for all $\alpha \in [0, 1)$. -/
theorem completeGraph_lazyOllivierRicci_pos_of_three_le [Fintype V]
    [(⊤ : SimpleGraph V).LocallyFinite] {u v : V} (hcard : 3 ≤ Fintype.card V) (hne : u ≠ v)
    {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1) :
    0 < lazyOllivierRicci (⊤ : SimpleGraph V) α u v := by
  rcases le_or_gt ((Fintype.card V : ℝ)⁻¹) α with hα | hα
  · exact example_completeGraph_lazyOllivierRicci_pos (by omega) hne hα hα₁
  · rw [completeGraph_lazyOllivierRicci_small_alpha (by omega) hne hα₀ hα.le]
    have hn : (3 : ℝ) ≤ Fintype.card V := by exact_mod_cast hcard
    exact div_pos (by nlinarith) (by linarith)

/-- **Sharp positivity repair ($\alpha > 0$)**: On $K_n$ with $n \ge 2$, every edge has strictly
positive curvature $\kappa^\alpha(u, v) > 0$ for all $\alpha \in (0, 1)$. -/
theorem completeGraph_lazyOllivierRicci_pos_of_alpha_pos [Fintype V]
    [(⊤ : SimpleGraph V).LocallyFinite] {u v : V} (hcard : 2 ≤ Fintype.card V) (hne : u ≠ v)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    0 < lazyOllivierRicci (⊤ : SimpleGraph V) α u v := by
  rcases le_or_gt ((Fintype.card V : ℝ)⁻¹) α with hα | hα
  · exact example_completeGraph_lazyOllivierRicci_pos hcard hne hα hα₁
  · rw [completeGraph_lazyOllivierRicci_small_alpha hcard hne hα₀.le hα.le]
    have hn : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hcard
    exact div_pos (by nlinarith) (by linarith)

end Papers.arxiv_2407_06197
