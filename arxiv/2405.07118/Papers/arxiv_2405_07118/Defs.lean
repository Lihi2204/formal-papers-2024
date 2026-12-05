module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi C. Huang, "A two-point generalisation of
   the Agmon estimate for Schrödinger operators on connected graphs", arXiv:2405.07118v1,
   https://arxiv.org/abs/2405.07118. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.WeightedGraph.Laplacian
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Two-Point Discrete Agmon Estimates (`arXiv:2405.07118v1`)

Foundational definitions and API lemmas for Yi C. Huang, *"A two-point generalisation of the Agmon
estimate for Schrödinger operators on connected graphs"* (`arXiv:2405.07118v1`), Section 1:

1. **Discrete Laplacian and Schrödinger equation**:
   - `Papers.arxiv_2405_07118.discreteLaplacian`: the combinatorial graph Laplacian
     $(L\phi)(v) = \mathrm{deg}(v)\phi(v) - \sum_{w \sim v} \phi(w)$ on a finite simple graph,
     bridged directly to `SimpleGraph.lapMatrix` and `SimpleGraph.formalSchrodinger`.
   - `Papers.arxiv_2405_07118.IsSchrodingerSolution`: the stationary Schrödinger eigenvalue
     equation $L\phi + W\phi = E\phi$.
2. **Allowed and forbidden regions**:
   - `Papers.arxiv_2405_07118.allowedRegion`: the classically allowed region
     $\mathcal{A}_V = \{v \in V : W(v) \le E\}$.
   - `Papers.arxiv_2405_07118.forbiddenRegion`: the classically forbidden region
     $\mathcal{F}_V = V \setminus \mathcal{A}_V = \{v \in V : E < W(v)\}$.
3. **Discrete Agmon distance and $\ell^\infty$ norms**:
   - `Papers.arxiv_2405_07118.agmonRatio`, `Papers.arxiv_2405_07118.agmonVertexWeight`,
     `Papers.arxiv_2405_07118.walkVertexSum`, `Papers.arxiv_2405_07118.agmonWalkCost`,
     `Papers.arxiv_2405_07118.agmonDirectedDist₁`,
     `Papers.arxiv_2405_07118.agmonDirectedDist₂`,
     `Papers.arxiv_2405_07118.agmonDist`: the directed Agmon distances $\rho_1, \rho_2$ and the
     symmetric two-point Agmon distance $\rho$ vanishing on $\mathcal{A}_V \times \mathcal{A}_V$.
   - `Papers.arxiv_2405_07118.correctedAgmonDist`: the repaired two-point Agmon distance
     extending the two-point decay estimate across $\mathcal{F}_V \times \mathcal{F}_V$ while
     agreeing identically with $\rho$ whenever at least one endpoint lies in $\mathcal{A}_V$.
   - `Papers.arxiv_2405_07118.linfNormOn`, `Papers.arxiv_2405_07118.linfNorm`: subset and
     global $\ell^\infty$ norms $\|\phi\|_{\ell^\infty(S)}$ and $\|\phi\|_{\ell^\infty(V)}$.

## Main declarations

* `Papers.arxiv_2405_07118.discreteLaplacian`,
  `Papers.arxiv_2405_07118.discreteLaplacian_eq_lapMatrix_mulVec`,
  `Papers.arxiv_2405_07118.discreteLaplacian_add_eq_formalSchrodinger`,
  `Papers.arxiv_2405_07118.IsSchrodingerSolution`
* `Papers.arxiv_2405_07118.allowedRegion`, `Papers.arxiv_2405_07118.forbiddenRegion`
* `Papers.arxiv_2405_07118.agmonRatio`, `Papers.arxiv_2405_07118.agmonVertexWeight`,
  `Papers.arxiv_2405_07118.walkVertexSum`, `Papers.arxiv_2405_07118.agmonWalkCost`,
  `Papers.arxiv_2405_07118.agmonDirectedDist₁`,
  `Papers.arxiv_2405_07118.agmonDirectedDist₂`,
  `Papers.arxiv_2405_07118.agmonDist`, `Papers.arxiv_2405_07118.correctedAgmonDist`
* `Papers.arxiv_2405_07118.linfNormOn`, `Papers.arxiv_2405_07118.linfNorm`

## Source correspondence

Corresponds to `Hua-AgmonTwoPoint.ltx` (`arXiv:2405.07118v1`), Section 1:

* Discrete Laplacian $L\phi$: `Papers.arxiv_2405_07118.discreteLaplacian`
* Stationary Schrödinger equation ($L\phi + W\phi = E\phi$):
  `Papers.arxiv_2405_07118.IsSchrodingerSolution`
* Allowed and forbidden regions $\mathcal{A}_V, \mathcal{F}_V$:
  `Papers.arxiv_2405_07118.allowedRegion`, `Papers.arxiv_2405_07118.forbiddenRegion`
* Directed and two-point Agmon distances $\rho_1, \rho_2, \rho$:
  `Papers.arxiv_2405_07118.agmonDirectedDist₁`,
  `Papers.arxiv_2405_07118.agmonDirectedDist₂`, `Papers.arxiv_2405_07118.agmonDist`

See `README.md#formalization-notes` and `Papers.arxiv_2405_07118.Errata` for discussion of the
two-point estimate on $\mathcal{F}_V \times \mathcal{F}_V$.
-/

@[expose] public section

open Finset Matrix SimpleGraph

namespace Papers.arxiv_2405_07118

section DiscreteLaplacian

variable {V : Type*} (G : SimpleGraph V) [Fintype V]

/-- The discrete combinatorial Laplacian $(L\phi)(v) = \mathrm{deg}(v)\phi(v) -
\sum_{w \sim v} \phi(w)$ acting on functions $\phi : V \to \mathbb{R}$. -/
noncomputable def discreteLaplacian (φ : V → ℝ) (v : V) : ℝ := by
  classical
  exact (G.degree v : ℝ) * φ v - ∑ w ∈ G.neighborFinset v, φ w

lemma discreteLaplacian_def [DecidableRel G.Adj] (φ : V → ℝ) (v : V) :
    discreteLaplacian G φ v = (G.degree v : ℝ) * φ v - ∑ w ∈ G.neighborFinset v, φ w := by
  rw [discreteLaplacian]
  congr 1
  · congr 1
    convert rfl
  · exact Finset.sum_congr (by ext w; simp) fun _ _ ↦ rfl

@[simp, grind =]
lemma discreteLaplacian_zero (v : V) : discreteLaplacian G 0 v = 0 := by
  classical
  simp [discreteLaplacian_def]

@[simp, grind =]
lemma discreteLaplacian_add (φ ψ : V → ℝ) (v : V) :
    discreteLaplacian G (φ + ψ) v = discreteLaplacian G φ v + discreteLaplacian G ψ v := by
  classical
  simp only [discreteLaplacian_def, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  ring

@[simp, grind =]
lemma discreteLaplacian_smul (c : ℝ) (φ : V → ℝ) (v : V) :
    discreteLaplacian G (c • φ) v = c * discreteLaplacian G φ v := by
  classical
  simp only [discreteLaplacian_def, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  ring

@[simp, grind =]
lemma discreteLaplacian_neg (φ : V → ℝ) (v : V) :
    discreteLaplacian G (-φ) v = -discreteLaplacian G φ v := by
  classical
  simp only [discreteLaplacian_def, Pi.neg_apply, Finset.sum_neg_distrib]
  ring

/-- The discrete Laplacian vanishes on constant functions. -/
lemma discreteLaplacian_const (c : ℝ) (v : V) :
    discreteLaplacian G (fun _ ↦ c) v = 0 := by
  classical
  rw [discreteLaplacian_def, Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree,
    nsmul_eq_mul, sub_self]

/-- Edge-difference form $(L\phi)(v) = \sum_{w \sim v} (\phi(v) - \phi(w))$. -/
lemma discreteLaplacian_eq_sum_sub [DecidableRel G.Adj] (φ : V → ℝ) (v : V) :
    discreteLaplacian G φ v = ∑ w ∈ G.neighborFinset v, (φ v - φ w) := by
  rw [discreteLaplacian_def, Finset.sum_sub_distrib, Finset.sum_const,
    SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul]

/-- Identification of `discreteLaplacian` with `SimpleGraph.lapMatrix` multiplication. -/
theorem discreteLaplacian_eq_lapMatrix_mulVec [DecidableEq V] [DecidableRel G.Adj]
    (φ : V → ℝ) (v : V) :
    discreteLaplacian G φ v = (G.lapMatrix ℝ *ᵥ φ) v := by
  rw [discreteLaplacian_def, G.lapMatrix_mulVec_apply]

/-- Identification of the discrete Schrödinger action $L\phi + W\phi$ with
`SimpleGraph.formalSchrodinger`. -/
theorem discreteLaplacian_add_eq_formalSchrodinger [DecidableRel G.Adj]
    (W φ : V → ℝ) (v : V) :
    discreteLaplacian G φ v + W v * φ v = G.formalSchrodinger (fun _ _ ↦ 1) W φ v := by
  rw [discreteLaplacian_eq_sum_sub, G.formalSchrodinger_def]
  simp only [one_mul]

/-- The stationary discrete Schrödinger equation $L\phi + W\phi = E\phi$ on $G$. -/
def IsSchrodingerSolution (W : V → ℝ) (E : ℝ) (φ : V → ℝ) : Prop :=
  ∀ v : V, discreteLaplacian G φ v + W v * φ v = E * φ v

lemma isSchrodingerSolution_def (W : V → ℝ) (E : ℝ) (φ : V → ℝ) :
    IsSchrodingerSolution G W E φ ↔
      ∀ v : V, discreteLaplacian G φ v + W v * φ v = E * φ v :=
  Iff.rfl

@[simp, grind =]
lemma isSchrodingerSolution_iff (W : V → ℝ) (E : ℝ) (φ : V → ℝ) :
    IsSchrodingerSolution G W E φ ↔
      ∀ v : V, discreteLaplacian G φ v + W v * φ v = E * φ v :=
  Iff.rfl

lemma isSchrodingerSolution_zero (W : V → ℝ) (E : ℝ) :
    IsSchrodingerSolution G W E 0 := by
  intro v
  simp

lemma IsSchrodingerSolution.add {W : V → ℝ} {E : ℝ} {φ ψ : V → ℝ}
    (hφ : IsSchrodingerSolution G W E φ) (hψ : IsSchrodingerSolution G W E ψ) :
    IsSchrodingerSolution G W E (φ + ψ) := by
  intro v
  have hv1 := hφ v
  have hv2 := hψ v
  simp only [Pi.add_apply, discreteLaplacian_add]
  linear_combination hv1 + hv2

lemma IsSchrodingerSolution.smul {W : V → ℝ} {E : ℝ} (c : ℝ) {φ : V → ℝ}
    (hφ : IsSchrodingerSolution G W E φ) :
    IsSchrodingerSolution G W E (c • φ) := by
  intro v
  have hv := hφ v
  simp only [Pi.smul_apply, smul_eq_mul, discreteLaplacian_smul]
  linear_combination c * hv

lemma IsSchrodingerSolution.neg {W : V → ℝ} {E : ℝ} {φ : V → ℝ}
    (hφ : IsSchrodingerSolution G W E φ) :
    IsSchrodingerSolution G W E (-φ) := by
  intro v
  have hv := hφ v
  simp only [Pi.neg_apply, discreteLaplacian_neg]
  linear_combination -hv

end DiscreteLaplacian

section Regions

variable {V : Type*}

/-- The classically allowed region $\mathcal{A}_V = \{v \in V : W(v) \le E\}$. -/
def allowedRegion (W : V → ℝ) (E : ℝ) : Set V :=
  {v : V | W v ≤ E}

lemma allowedRegion_def (W : V → ℝ) (E : ℝ) :
    allowedRegion W E = {v : V | W v ≤ E} :=
  rfl

@[simp, grind =]
lemma mem_allowedRegion_iff (W : V → ℝ) (E : ℝ) (v : V) :
    v ∈ allowedRegion W E ↔ W v ≤ E :=
  Iff.rfl

/-- The classically forbidden region $\mathcal{F}_V = V \setminus \mathcal{A}_V$. -/
def forbiddenRegion (W : V → ℝ) (E : ℝ) : Set V :=
  (allowedRegion W E)ᶜ

lemma forbiddenRegion_def (W : V → ℝ) (E : ℝ) :
    forbiddenRegion W E = (allowedRegion W E)ᶜ :=
  rfl

@[simp, grind =]
lemma mem_forbiddenRegion_iff (W : V → ℝ) (E : ℝ) (v : V) :
    v ∈ forbiddenRegion W E ↔ E < W v := by
  rw [forbiddenRegion, Set.mem_compl_iff, mem_allowedRegion_iff, not_le]

lemma notMem_allowedRegion_iff (W : V → ℝ) (E : ℝ) (v : V) :
    v ∉ allowedRegion W E ↔ v ∈ forbiddenRegion W E :=
  Iff.rfl

lemma notMem_forbiddenRegion_iff (W : V → ℝ) (E : ℝ) (v : V) :
    v ∉ forbiddenRegion W E ↔ v ∈ allowedRegion W E :=
  not_not

end Regions

section WalkSum

variable {V : Type*}

/-- Sum of a vertex function $f$ over the starting and intermediate vertices $v_1, \dots, v_\ell$
of a walk $v_1 \sim \cdots \sim v_\ell \sim v_{\ell+1}$ (`0` for the empty walk). -/
def walkVertexSum {G : SimpleGraph V} (f : V → ℝ) : ∀ {a b : V}, G.Walk a b → ℝ
  | _, _, .nil => 0
  | a, _, .cons _ q => f a + walkVertexSum f q

@[simp, grind =]
lemma walkVertexSum_nil {G : SimpleGraph V} (f : V → ℝ) (a : V) :
    walkVertexSum f (.nil : G.Walk a a) = 0 :=
  rfl

@[simp, grind =]
lemma walkVertexSum_cons {G : SimpleGraph V} (f : V → ℝ) {a b c : V}
    (h : G.Adj a b) (q : G.Walk b c) :
    walkVertexSum f (.cons h q) = f a + walkVertexSum f q :=
  rfl

lemma walkVertexSum_append {G : SimpleGraph V} (f : V → ℝ) {a b c : V}
    (p : G.Walk a b) (q : G.Walk b c) :
    walkVertexSum f (p.append q) = walkVertexSum f p + walkVertexSum f q := by
  induction p with
  | nil => simp
  | cons h p ih => simp [ih, add_assoc]

lemma walkVertexSum_nonneg {G : SimpleGraph V} {f : V → ℝ} (hf : ∀ x, 0 ≤ f x)
    {a b : V} (p : G.Walk a b) : 0 ≤ walkVertexSum f p := by
  induction p with
  | nil => simp
  | cons h p ih => exact add_nonneg (hf _) ih

lemma le_walkVertexSum_of_not_nil {G : SimpleGraph V} {f : V → ℝ} (hf : ∀ x, 0 ≤ f x)
    {a b : V} {p : G.Walk a b} (hp : ¬ p.Nil) : f a ≤ walkVertexSum f p := by
  cases p with
  | nil => exact (hp .nil).elim
  | cons h q => exact le_add_of_nonneg_right (walkVertexSum_nonneg hf q)

end WalkSum

section AgmonMetric

variable {V : Type*} (G : SimpleGraph V) [Fintype V]

/-- The excess potential-to-degree ratio $(W(v) - E)_+ / \mathrm{deg}(v)$ at vertex $v$. -/
noncomputable def agmonRatio (W : V → ℝ) (E : ℝ) (v : V) : ℝ := by
  classical
  exact max (W v - E) 0 / (G.degree v : ℝ)

lemma agmonRatio_def [DecidableRel G.Adj] (W : V → ℝ) (E : ℝ) (v : V) :
    agmonRatio G W E v = max (W v - E) 0 / (G.degree v : ℝ) := by
  rw [agmonRatio]
  congr 2
  convert rfl

lemma agmonRatio_nonneg (W : V → ℝ) (E : ℝ) (v : V) :
    0 ≤ agmonRatio G W E v := by
  classical
  rw [agmonRatio_def]
  positivity

@[simp, grind =]
lemma agmonRatio_eq_zero_of_mem_allowedRegion {W : V → ℝ} {E : ℝ} {v : V}
    (hv : v ∈ allowedRegion W E) : agmonRatio G W E v = 0 := by
  classical
  rw [agmonRatio_def, max_eq_right (sub_nonpos.mpr ((mem_allowedRegion_iff W E v).mp hv)), zero_div]

lemma agmonRatio_pos_of_mem_forbiddenRegion [DecidableRel G.Adj] {W : V → ℝ} {E : ℝ} {v : V}
    (hv : v ∈ forbiddenRegion W E) (hdeg : 0 < G.degree v) :
    0 < agmonRatio G W E v := by
  rw [agmonRatio_def]
  have hsub : 0 < W v - E := sub_pos.mpr ((mem_forbiddenRegion_iff W E v).mp hv)
  have hpos : 0 < max (W v - E) 0 := lt_of_lt_of_le hsub (le_max_left _ _)
  have hdegR : (0 : ℝ) < G.degree v := Nat.cast_pos.mpr hdeg
  exact div_pos hpos hdegR

lemma agmonRatio_eq_sub_div_of_mem_forbiddenRegion [DecidableRel G.Adj] {W : V → ℝ} {E : ℝ} {v : V}
    (hv : v ∈ forbiddenRegion W E) :
    agmonRatio G W E v = (W v - E) / (G.degree v : ℝ) := by
  rw [agmonRatio_def, max_eq_left (sub_pos.mpr ((mem_forbiddenRegion_iff W E v).mp hv)).le]

/-- Single-step logarithmic Agmon weight $\log\bigl(1 + (W(v) - E)_+ / \mathrm{deg}(v)\bigr)$. -/
noncomputable def agmonVertexWeight (W : V → ℝ) (E : ℝ) (v : V) : ℝ :=
  Real.log (1 + agmonRatio G W E v)

lemma agmonVertexWeight_def (W : V → ℝ) (E : ℝ) (v : V) :
    agmonVertexWeight G W E v = Real.log (1 + agmonRatio G W E v) :=
  rfl

lemma agmonVertexWeight_nonneg (W : V → ℝ) (E : ℝ) (v : V) :
    0 ≤ agmonVertexWeight G W E v := by
  rw [agmonVertexWeight_def]
  exact Real.log_nonneg (by linarith [agmonRatio_nonneg G W E v])

@[simp, grind =]
lemma agmonVertexWeight_eq_zero_of_mem_allowedRegion {W : V → ℝ} {E : ℝ} {v : V}
    (hv : v ∈ allowedRegion W E) : agmonVertexWeight G W E v = 0 := by
  rw [agmonVertexWeight_def, agmonRatio_eq_zero_of_mem_allowedRegion G hv, add_zero, Real.log_one]

lemma one_add_agmonRatio_pos (W : V → ℝ) (E : ℝ) (v : V) :
    0 < 1 + agmonRatio G W E v := by
  linarith [agmonRatio_nonneg G W E v]

lemma exp_agmonVertexWeight (W : V → ℝ) (E : ℝ) (v : V) :
    Real.exp (agmonVertexWeight G W E v) = 1 + agmonRatio G W E v :=
  Real.exp_log (one_add_agmonRatio_pos G W E v)

lemma exp_neg_agmonVertexWeight (W : V → ℝ) (E : ℝ) (v : V) :
    Real.exp (-agmonVertexWeight G W E v) = (1 + agmonRatio G W E v)⁻¹ := by
  rw [Real.exp_neg, exp_agmonVertexWeight]

/-- Agmon objective along a walk $u = v_1 \sim \cdots \sim v_\ell \sim v_{\ell+1} = w$ with
target reference vertex $v$:
$\log\bigl(1 + (W(v) - E)_+ / \mathrm{deg}(v)\bigr) +
\sum_{i=1}^\ell \log\bigl(1 + (W(v_i) - E)_+ / \mathrm{deg}(v_i)\bigr)$. -/
noncomputable def agmonWalkCost (W : V → ℝ) (E : ℝ) {u w : V} (p : G.Walk u w) (v : V) : ℝ :=
  agmonVertexWeight G W E v + walkVertexSum (agmonVertexWeight G W E) p

lemma agmonWalkCost_def (W : V → ℝ) (E : ℝ) {u w : V} (p : G.Walk u w) (v : V) :
    agmonWalkCost G W E p v =
      agmonVertexWeight G W E v + walkVertexSum (agmonVertexWeight G W E) p :=
  rfl

lemma agmonWalkCost_nonneg (W : V → ℝ) (E : ℝ) {u w : V} (p : G.Walk u w) (v : V) :
    0 ≤ agmonWalkCost G W E p v :=
  add_nonneg (agmonVertexWeight_nonneg G W E v)
    (walkVertexSum_nonneg (agmonVertexWeight_nonneg G W E) p)

lemma agmonVertexWeight_add_le_agmonWalkCost (W : V → ℝ) (E : ℝ) {u w : V}
    {p : G.Walk u w} (hp : ¬ p.Nil) (v : V) :
    agmonVertexWeight G W E v + agmonVertexWeight G W E u ≤ agmonWalkCost G W E p v :=
  add_le_add_right (le_walkVertexSum_of_not_nil (agmonVertexWeight_nonneg G W E) hp) _

/-- First directed Agmon distance $\rho_1(u, v)$: infimum of `agmonWalkCost G W E p v` over
non-trivial walks $u = v_1 \sim \cdots \sim v_\ell \sim v_{\ell+1} = w$ ($\ell \ge 1$) with
$(W(w) - E)_+ / \mathrm{deg}(w) \ge (W(v) - E)_+ / \mathrm{deg}(v)$. -/
noncomputable def agmonDirectedDist₁ (W : V → ℝ) (E : ℝ) (u v : V) : ℝ :=
  sInf {r : ℝ | ∃ (w : V) (p : G.Walk u w),
    ¬ p.Nil ∧ agmonRatio G W E v ≤ agmonRatio G W E w ∧ r = agmonWalkCost G W E p v}

lemma agmonDirectedDist₁_def (W : V → ℝ) (E : ℝ) (u v : V) :
    agmonDirectedDist₁ G W E u v =
      sInf {r : ℝ | ∃ (w : V) (p : G.Walk u w),
        ¬ p.Nil ∧ agmonRatio G W E v ≤ agmonRatio G W E w ∧ r = agmonWalkCost G W E p v} :=
  rfl

/-- Second directed Agmon distance $\rho_2(u, v) = \rho_1(v, u)$: infimum over non-trivial walks
$v = v_1 \sim \cdots \sim v_\ell \sim v_{\ell+1} = w$ ($\ell \ge 1$) with
$(W(w) - E)_+ / \mathrm{deg}(w) \ge (W(u) - E)_+ / \mathrm{deg}(u)$. -/
noncomputable def agmonDirectedDist₂ (W : V → ℝ) (E : ℝ) (u v : V) : ℝ :=
  sInf {r : ℝ | ∃ (w : V) (p : G.Walk v w),
    ¬ p.Nil ∧ agmonRatio G W E u ≤ agmonRatio G W E w ∧ r = agmonWalkCost G W E p u}

lemma agmonDirectedDist₂_def (W : V → ℝ) (E : ℝ) (u v : V) :
    agmonDirectedDist₂ G W E u v =
      sInf {r : ℝ | ∃ (w : V) (p : G.Walk v w),
        ¬ p.Nil ∧ agmonRatio G W E u ≤ agmonRatio G W E w ∧ r = agmonWalkCost G W E p u} :=
  rfl

@[simp]
lemma agmonDirectedDist₂_eq (W : V → ℝ) (E : ℝ) (u v : V) :
    agmonDirectedDist₂ G W E u v = agmonDirectedDist₁ G W E v u :=
  rfl

lemma agmonDirectedDist₁_nonneg (W : V → ℝ) (E : ℝ) (u v : V) :
    0 ≤ agmonDirectedDist₁ G W E u v := by
  refine Real.sInf_nonneg fun r hr ↦ ?_
  rcases hr with ⟨w, p, _, _, rfl⟩
  exact agmonWalkCost_nonneg G W E p v

lemma agmonDirectedDist₂_nonneg (W : V → ℝ) (E : ℝ) (u v : V) :
    0 ≤ agmonDirectedDist₂ G W E u v :=
  agmonDirectedDist₁_nonneg G W E v u

lemma agmonDirectedDist₁_le_of_walk {W : V → ℝ} {E : ℝ} {u v w : V}
    (p : G.Walk u w) (hp : ¬ p.Nil) (hr : agmonRatio G W E v ≤ agmonRatio G W E w) :
    agmonDirectedDist₁ G W E u v ≤ agmonWalkCost G W E p v := by
  refine csInf_le ⟨0, fun r hmem ↦ ?_⟩ ⟨w, p, hp, hr, rfl⟩
  rcases hmem with ⟨w', p', _, _, rfl⟩
  exact agmonWalkCost_nonneg G W E p' v

lemma agmonDirectedDist₂_le_of_walk {W : V → ℝ} {E : ℝ} {u v w : V}
    (p : G.Walk v w) (hp : ¬ p.Nil) (hr : agmonRatio G W E u ≤ agmonRatio G W E w) :
    agmonDirectedDist₂ G W E u v ≤ agmonWalkCost G W E p u :=
  agmonDirectedDist₁_le_of_walk G p hp hr

lemma exists_walk_agmonDirectedDist₁_nonempty (hconn : G.Connected) [Nontrivial V]
    (W : V → ℝ) (E : ℝ) (u v : V) :
    {r : ℝ | ∃ (w : V) (p : G.Walk u w),
      ¬ p.Nil ∧ agmonRatio G W E v ≤ agmonRatio G W E w ∧
      r = agmonWalkCost G W E p v}.Nonempty := by
  classical
  obtain ⟨w₀, _, hw₀⟩ :=
    Finset.exists_max_image (Finset.univ : Finset V) (agmonRatio G W E) Finset.univ_nonempty
  have hratio : agmonRatio G W E v ≤ agmonRatio G W E w₀ := hw₀ v (Finset.mem_univ v)
  by_cases huw : u = w₀
  · subst huw
    obtain ⟨x, hux⟩ := exists_ne u
    obtain ⟨q⟩ := hconn u x
    refine ⟨agmonWalkCost G W E (q.append q.reverse) v, u, q.append q.reverse, ?_, hratio, rfl⟩
    cases q with
    | nil => exact (hux rfl).elim
    | cons h q' => simp
  · obtain ⟨p⟩ := hconn u w₀
    exact ⟨agmonWalkCost G W E p v, w₀, p, Walk.not_nil_of_ne huw, hratio, rfl⟩

lemma agmonVertexWeight_add_le_agmonDirectedDist₁ (hconn : G.Connected) [Nontrivial V]
    (W : V → ℝ) (E : ℝ) (u v : V) :
    agmonVertexWeight G W E v + agmonVertexWeight G W E u ≤ agmonDirectedDist₁ G W E u v := by
  refine le_csInf (exists_walk_agmonDirectedDist₁_nonempty G hconn W E u v) fun r hr ↦ ?_
  rcases hr with ⟨w, p, hp, _, rfl⟩
  exact agmonVertexWeight_add_le_agmonWalkCost G W E hp v

/-- Two-point discrete Agmon distance $\rho(u, v)$, defined as $\min\{\rho_1(u, v), \rho_2(u, v)\}$
off $\mathcal{A}_V \times \mathcal{A}_V$ and $0$ on $\mathcal{A}_V \times \mathcal{A}_V$. -/
noncomputable def agmonDist (W : V → ℝ) (E : ℝ) (u v : V) : ℝ := by
  classical
  exact if u ∈ allowedRegion W E ∧ v ∈ allowedRegion W E then 0
    else min (agmonDirectedDist₁ G W E u v) (agmonDirectedDist₂ G W E u v)

@[simp]
lemma agmonDist_eq_zero_of_mem_allowedRegion {W : V → ℝ} {E : ℝ} {u v : V}
    (hu : u ∈ allowedRegion W E) (hv : v ∈ allowedRegion W E) :
    agmonDist G W E u v = 0 := by
  classical
  rw [agmonDist]
  split_ifs <;> simp_all

lemma agmonDist_eq_min_of_not_mem {W : V → ℝ} {E : ℝ} {u v : V}
    (huv : ¬ (u ∈ allowedRegion W E ∧ v ∈ allowedRegion W E)) :
    agmonDist G W E u v =
      min (agmonDirectedDist₁ G W E u v) (agmonDirectedDist₂ G W E u v) := by
  classical
  rw [agmonDist]
  split_ifs; simp_all

lemma agmonDist_nonneg (W : V → ℝ) (E : ℝ) (u v : V) :
    0 ≤ agmonDist G W E u v := by
  classical
  by_cases huv : u ∈ allowedRegion W E ∧ v ∈ allowedRegion W E
  · rw [agmonDist_eq_zero_of_mem_allowedRegion G huv.1 huv.2]
  · rw [agmonDist_eq_min_of_not_mem G huv]
    exact le_min (agmonDirectedDist₁_nonneg G W E u v) (agmonDirectedDist₂_nonneg G W E u v)

lemma agmonDist_comm (W : V → ℝ) (E : ℝ) (u v : V) :
    agmonDist G W E u v = agmonDist G W E v u := by
  classical
  by_cases huv : u ∈ allowedRegion W E ∧ v ∈ allowedRegion W E
  · rw [agmonDist_eq_zero_of_mem_allowedRegion G huv.1 huv.2,
      agmonDist_eq_zero_of_mem_allowedRegion G huv.2 huv.1]
  · have hvu : ¬ (v ∈ allowedRegion W E ∧ u ∈ allowedRegion W E) := fun h ↦ huv ⟨h.2, h.1⟩
    rw [agmonDist_eq_min_of_not_mem G huv, agmonDist_eq_min_of_not_mem G hvu]
    simp only [agmonDirectedDist₂_eq]
    exact min_comm _ _

lemma agmonDist_le_agmonDirectedDist₁ (W : V → ℝ) (E : ℝ) (u v : V) :
    agmonDist G W E u v ≤ agmonDirectedDist₁ G W E u v := by
  by_cases huv : u ∈ allowedRegion W E ∧ v ∈ allowedRegion W E
  · rw [agmonDist_eq_zero_of_mem_allowedRegion G huv.1 huv.2]
    exact agmonDirectedDist₁_nonneg G W E u v
  · rw [agmonDist_eq_min_of_not_mem G huv]
    exact min_le_left _ _

lemma agmonDist_le_agmonDirectedDist₂ (W : V → ℝ) (E : ℝ) (u v : V) :
    agmonDist G W E u v ≤ agmonDirectedDist₂ G W E u v := by
  by_cases huv : u ∈ allowedRegion W E ∧ v ∈ allowedRegion W E
  · rw [agmonDist_eq_zero_of_mem_allowedRegion G huv.1 huv.2]
    exact agmonDirectedDist₂_nonneg G W E u v
  · rw [agmonDist_eq_min_of_not_mem G huv]
    exact min_le_right _ _

lemma agmonVertexWeight_add_le_agmonDist (hconn : G.Connected) [Nontrivial V]
    {W : V → ℝ} {E : ℝ} {u v : V}
    (huv : ¬ (u ∈ allowedRegion W E ∧ v ∈ allowedRegion W E)) :
    agmonVertexWeight G W E u + agmonVertexWeight G W E v ≤ agmonDist G W E u v := by
  rw [agmonDist_eq_min_of_not_mem G huv]
  refine le_min ?_ ?_
  · rw [add_comm]
    exact agmonVertexWeight_add_le_agmonDirectedDist₁ G hconn W E u v
  · exact agmonVertexWeight_add_le_agmonDirectedDist₁ G hconn W E v u

/-- Repaired walk cost for the corrected two-point Agmon distance: uses the terminal weight
$\min\{\mathrm{weight}(v), \mathrm{weight}(w)\}$ so that walks terminating in $\mathcal{A}_V$
incur zero terminal penalty while walks terminating at high-barrier vertices $w \in \mathcal{F}_V$
incur $\mathrm{weight}(v)$. -/
noncomputable def correctedAgmonWalkCost (W : V → ℝ) (E : ℝ)
    {u w : V} (p : G.Walk u w) (v : V) : ℝ :=
  min (agmonVertexWeight G W E v) (agmonVertexWeight G W E w) +
    walkVertexSum (agmonVertexWeight G W E) p

lemma correctedAgmonWalkCost_def (W : V → ℝ) (E : ℝ) {u w : V} (p : G.Walk u w) (v : V) :
    correctedAgmonWalkCost G W E p v =
      min (agmonVertexWeight G W E v) (agmonVertexWeight G W E w) +
        walkVertexSum (agmonVertexWeight G W E) p :=
  rfl

lemma correctedAgmonWalkCost_nonneg (W : V → ℝ) (E : ℝ) {u w : V} (p : G.Walk u w) (v : V) :
    0 ≤ correctedAgmonWalkCost G W E p v :=
  add_nonneg
    (le_min (agmonVertexWeight_nonneg G W E v) (agmonVertexWeight_nonneg G W E w))
    (walkVertexSum_nonneg (agmonVertexWeight_nonneg G W E) p)

/-- Repaired first directed Agmon distance, permitting termination either upon entering
$\mathcal{A}_V$ or upon reaching a vertex $w$ with
$(W(w) - E)_+ / \mathrm{deg}(w) \ge (W(v) - E)_+ / \mathrm{deg}(v)$. -/
noncomputable def correctedAgmonDirectedDist₁ (W : V → ℝ) (E : ℝ) (u v : V) : ℝ :=
  sInf {r : ℝ | ∃ (w : V) (p : G.Walk u w),
    ¬ p.Nil ∧ (w ∈ allowedRegion W E ∨ agmonRatio G W E v ≤ agmonRatio G W E w) ∧
    r = correctedAgmonWalkCost G W E p v}

lemma correctedAgmonDirectedDist₁_def (W : V → ℝ) (E : ℝ) (u v : V) :
    correctedAgmonDirectedDist₁ G W E u v =
      sInf {r : ℝ | ∃ (w : V) (p : G.Walk u w),
        ¬ p.Nil ∧ (w ∈ allowedRegion W E ∨ agmonRatio G W E v ≤ agmonRatio G W E w) ∧
        r = correctedAgmonWalkCost G W E p v} :=
  rfl

lemma correctedAgmonDirectedDist₁_nonneg (W : V → ℝ) (E : ℝ) (u v : V) :
    0 ≤ correctedAgmonDirectedDist₁ G W E u v := by
  refine Real.sInf_nonneg fun r hr ↦ ?_
  rcases hr with ⟨w, p, _, _, rfl⟩
  exact correctedAgmonWalkCost_nonneg G W E p v

lemma correctedAgmonDirectedDist₁_le_of_walk {W : V → ℝ} {E : ℝ} {u v w : V}
    (p : G.Walk u w) (hp : ¬ p.Nil)
    (hstop : w ∈ allowedRegion W E ∨ agmonRatio G W E v ≤ agmonRatio G W E w) :
    correctedAgmonDirectedDist₁ G W E u v ≤ correctedAgmonWalkCost G W E p v := by
  refine csInf_le ⟨0, fun r hmem ↦ ?_⟩ ⟨w, p, hp, hstop, rfl⟩
  rcases hmem with ⟨w', p', _, _, rfl⟩
  exact correctedAgmonWalkCost_nonneg G W E p' v

/-- Repaired symmetric two-point Agmon distance $\tilde{\rho}(u, v)$: agrees with $\rho(u, v)$
whenever at least one of $u, v$ belongs to $\mathcal{A}_V$, and uses the repaired directed
distances when both $u, v \in \mathcal{F}_V$. -/
noncomputable def correctedAgmonDist (W : V → ℝ) (E : ℝ) (u v : V) : ℝ := by
  classical
  exact if u ∈ forbiddenRegion W E ∧ v ∈ forbiddenRegion W E then
    min (correctedAgmonDirectedDist₁ G W E u v) (correctedAgmonDirectedDist₁ G W E v u)
  else agmonDist G W E u v

lemma correctedAgmonDist_eq_min_of_mem_forbidden {W : V → ℝ} {E : ℝ} {u v : V}
    (hu : u ∈ forbiddenRegion W E) (hv : v ∈ forbiddenRegion W E) :
    correctedAgmonDist G W E u v =
      min (correctedAgmonDirectedDist₁ G W E u v) (correctedAgmonDirectedDist₁ G W E v u) := by
  classical
  rw [correctedAgmonDist]
  split_ifs <;> simp_all

lemma correctedAgmonDist_eq_agmonDist_of_not_mem_forbidden {W : V → ℝ} {E : ℝ} {u v : V}
    (huv : ¬ (u ∈ forbiddenRegion W E ∧ v ∈ forbiddenRegion W E)) :
    correctedAgmonDist G W E u v = agmonDist G W E u v := by
  classical
  rw [correctedAgmonDist]
  split_ifs; simp_all

lemma correctedAgmonDist_eq_agmonDist_of_mem_allowedRegion {W : V → ℝ} {E : ℝ} {u v : V}
    (huv : u ∈ allowedRegion W E ∨ v ∈ allowedRegion W E) :
    correctedAgmonDist G W E u v = agmonDist G W E u v := by
  refine correctedAgmonDist_eq_agmonDist_of_not_mem_forbidden G ?_
  rcases huv with hu | hv
  · exact fun ⟨hfu, _⟩ ↦ hfu hu
  · exact fun ⟨_, hfv⟩ ↦ hfv hv

lemma correctedAgmonDist_nonneg (W : V → ℝ) (E : ℝ) (u v : V) :
    0 ≤ correctedAgmonDist G W E u v := by
  by_cases huv : u ∈ forbiddenRegion W E ∧ v ∈ forbiddenRegion W E
  · rw [correctedAgmonDist_eq_min_of_mem_forbidden G huv.1 huv.2]
    exact le_min
      (correctedAgmonDirectedDist₁_nonneg G W E u v)
      (correctedAgmonDirectedDist₁_nonneg G W E v u)
  · rw [correctedAgmonDist_eq_agmonDist_of_not_mem_forbidden G huv]
    exact agmonDist_nonneg G W E u v

lemma correctedAgmonDist_comm (W : V → ℝ) (E : ℝ) (u v : V) :
    correctedAgmonDist G W E u v = correctedAgmonDist G W E v u := by
  by_cases huv : u ∈ forbiddenRegion W E ∧ v ∈ forbiddenRegion W E
  · rw [correctedAgmonDist_eq_min_of_mem_forbidden G huv.1 huv.2,
      correctedAgmonDist_eq_min_of_mem_forbidden G huv.2 huv.1]
    exact min_comm _ _
  · have hvu : ¬ (v ∈ forbiddenRegion W E ∧ u ∈ forbiddenRegion W E) := fun h ↦ huv ⟨h.2, h.1⟩
    rw [correctedAgmonDist_eq_agmonDist_of_not_mem_forbidden G huv,
      correctedAgmonDist_eq_agmonDist_of_not_mem_forbidden G hvu]
    exact agmonDist_comm G W E u v

end AgmonMetric

section LinfNorm

variable {V : Type*}

/-- Subset $\ell^\infty$ norm $\|\phi\|_{\ell^\infty(S)} = \sup_{v \in S} |\phi(v)|$
(`0` when $S = \emptyset$). -/
noncomputable def linfNormOn (S : Set V) (φ : V → ℝ) : ℝ :=
  sSup ((fun v ↦ |φ v|) '' S)

lemma linfNormOn_def (S : Set V) (φ : V → ℝ) :
    linfNormOn S φ = sSup ((fun v ↦ |φ v|) '' S) :=
  rfl

/-- Global $\ell^\infty$ norm $\|\phi\|_{\ell^\infty(V)} = \sup_{v \in V} |\phi(v)|$. -/
noncomputable def linfNorm (φ : V → ℝ) : ℝ :=
  linfNormOn Set.univ φ

lemma linfNorm_def (φ : V → ℝ) :
    linfNorm φ = linfNormOn Set.univ φ :=
  rfl

private lemma bddAbove_abs_image [Finite V] (S : Set V) (φ : V → ℝ) :
    BddAbove ((fun v ↦ |φ v|) '' S) :=
  ((Set.toFinite S).image fun v ↦ |φ v|).bddAbove

lemma linfNormOn_nonneg (S : Set V) (φ : V → ℝ) :
    0 ≤ linfNormOn S φ := by
  refine Real.sSup_nonneg fun r hr ↦ ?_
  rcases hr with ⟨v, _, rfl⟩
  exact abs_nonneg (φ v)

lemma linfNorm_nonneg (φ : V → ℝ) :
    0 ≤ linfNorm φ :=
  linfNormOn_nonneg Set.univ φ

lemma abs_le_linfNormOn [Finite V] {S : Set V} {φ : V → ℝ} {v : V} (hv : v ∈ S) :
    |φ v| ≤ linfNormOn S φ :=
  le_csSup (bddAbove_abs_image S φ) (Set.mem_image_of_mem _ hv)

lemma abs_le_linfNorm [Finite V] (φ : V → ℝ) (v : V) :
    |φ v| ≤ linfNorm φ :=
  abs_le_linfNormOn (Set.mem_univ v)

lemma linfNormOn_mono [Finite V] {S T : Set V} (hST : S ⊆ T) (φ : V → ℝ) :
    linfNormOn S φ ≤ linfNormOn T φ := by
  rcases Set.eq_empty_or_nonempty S with rfl | hS
  · rw [linfNormOn_def, Set.image_empty, Real.sSup_empty]
    exact linfNormOn_nonneg T φ
  · exact csSup_le_csSup (bddAbove_abs_image T φ) (hS.image _) (Set.image_mono hST)

lemma exists_mem_abs_eq_linfNormOn [Finite V] {S : Set V} (hS : S.Nonempty) (φ : V → ℝ) :
    ∃ v ∈ S, |φ v| = linfNormOn S φ := by
  classical
  let sFin : Finset V := (Set.toFinite S).toFinset
  have hsFin : sFin.Nonempty := by
    obtain ⟨v, hv⟩ := hS
    exact ⟨v, (Set.Finite.mem_toFinset _).mpr hv⟩
  obtain ⟨v, hv, hmax⟩ := Finset.exists_max_image sFin (fun x ↦ |φ x|) hsFin
  have hvS : v ∈ S := (Set.Finite.mem_toFinset _).mp hv
  refine ⟨v, hvS, le_antisymm (abs_le_linfNormOn hvS) ?_⟩
  refine csSup_le (hS.image _) fun r hr ↦ ?_
  rcases hr with ⟨x, hx, rfl⟩
  exact hmax x ((Set.Finite.mem_toFinset _).mpr hx)

lemma exists_abs_eq_linfNorm [Finite V] [Nonempty V] (φ : V → ℝ) :
    ∃ v : V, |φ v| = linfNorm φ := by
  obtain ⟨v, _, hv⟩ := exists_mem_abs_eq_linfNormOn (Set.univ_nonempty (α := V)) φ
  exact ⟨v, hv⟩

end LinfNorm

end Papers.arxiv_2405_07118
