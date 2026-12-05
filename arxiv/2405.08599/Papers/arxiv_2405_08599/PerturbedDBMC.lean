module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanqiu Mo, He Wang, "The distributed
   biased min-consensus protocol revisited: pre-specified finite time control strategies and
   small-gain based analysis", arXiv:2405.08599 (v1), https://arxiv.org/abs/2405.08599. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Analysis.ODE.ControlBarrier
public import PaperLib.Analysis.ODE.NonautonomousFlow
public import PaperLib.Analysis.Real.DiniDeriv
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Combinatorics.SimpleGraph.Dart
public import Papers.arxiv_2405_08599.CaratheodoryFlow
public import Papers.arxiv_2405_08599.ErrorEnvelope

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Perturbed DBMC Protocol, Error Dynamics, and eISS Definitions

This module formalizes the time-varying edge-weight perturbed distributed biased min-consensus
(DBMC) protocol, its reformulation as an input-driven nonlinear error dynamical system with edge
perturbation carrier `G.Dart → ℝ` ($\mathbb{R}^{2|E|}$), the absolute-value neighbor protocol and
its finite-time nonnegativity reduction, and the Carathéodory global exponential input-to-state
stability (expISS) and eISS Lyapunov predicates from Section IV and the
Appendix of Yuanqiu Mo and He Wang, *"The distributed biased min-consensus protocol revisited:
pre-specified finite time control strategies and small-gain based analysis"* (`arXiv:2405.08599v1`),
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2405_08599.IsPerturbedEdgeWeight`: uniform positive lower and upper bounds
  $0 < w_{\min} \le w_{ij}(t) \le w_{\max}$ on time-varying edge weights Eq. (35).
- `Papers.arxiv_2405_08599.IsNonnegInit`: componentwise nonnegative initial-state condition
  $x_i(0) \ge 0$ (Assumption 3).
- `Papers.arxiv_2405_08599.perturbedDbmcVecField`,
  `Papers.arxiv_2405_08599.norm_perturbedDbmcVecField_sub_le`: perturbed DBMC vector field
  Eq. (34) and its global $2|\eta|$-Lipschitz bound.
- `Papers.arxiv_2405_08599.edgeWeightDeviation`,
  `Papers.arxiv_2405_08599.deviatedWeight`,
  `Papers.arxiv_2405_08599.SupNormBoundedInput`,
  `Papers.arxiv_2405_08599.inputSupNorm`,
  `IsLInfInput`: directed-edge weight deviation Eq. (36) in `G.Dart → ℝ`, deviated weight
  matrix, $\ell^\infty$ sup-norm, and
  bounded measurable input predicate `IsLInfInput`.
- `Papers.arxiv_2405_08599.perturbedErrorVecField`,
  `Papers.arxiv_2405_08599.perturbedErrorVecField_eq_perturbedDbmcVecField`,
  `Papers.arxiv_2405_08599.perturbedErrorVecField_zero`,
  `Papers.arxiv_2405_08599.norm_perturbedErrorVecField_sub_le`,
  `Papers.arxiv_2405_08599.perturbedErrorVecField_lipschitz`,
  `Papers.arxiv_2405_08599.norm_perturbedErrorVecField_zero_le`,
  `Papers.arxiv_2405_08599.continuous_perturbedErrorVecField`,
  `Papers.arxiv_2405_08599.aestronglyMeasurable_perturbedErrorVecField`,
  `forwardComplete_perturbedErrorVecField`: error dynamics Eqs. (37)–(39), equilibrium at $(0, 0)$,
  Lipschitz, growth, continuity, and measurability estimates, and Carathéodory forward completeness
  for all `IsLInfInput` perturbations.
- `Papers.arxiv_2405_08599.absDbmcVecField`, `Papers.arxiv_2405_08599.absErrorVecField`,
  `Papers.arxiv_2405_08599.forwardComplete_absErrorVecField`,
  `Papers.arxiv_2405_08599.absDbmcNonnegTime`,
  `Papers.arxiv_2405_08599.exp_lower_bound_absDbmc`,
  `Papers.arxiv_2405_08599.nonneg_of_absDbmc_of_isNonnegInit`,
  `Papers.arxiv_2405_08599.nonneg_of_absDbmc_of_ge_nonnegTime`,
  `Papers.arxiv_2405_08599.absDbmcVecField_eq_perturbedDbmcVecField_of_ge_nonnegTime`:
  absolute-value protocol Eq. (43), error reformulation, Carathéodory
  forward completeness, and finite-time nonnegativity reduction (Remark 6).
- `Papers.arxiv_2405_08599.IsExpISSOn`, `Papers.arxiv_2405_08599.IsGloballyExpISS`,
  `Papers.arxiv_2405_08599.IsExpISSLyapunovClarke`,
  `Papers.arxiv_2405_08599.IsExpISSLyapunovDini`,
  `Papers.arxiv_2405_08599.dissipative_implies_implication_eISSLyapunov`,
  `Papers.arxiv_2405_08599.isExpISSOn_of_isExpISSLyapunovDini_of_lipschitz`:
  Carathéodory expISS (Definition 4, Eq. (40) `\label{eq:expISS}`), Clarke
  and Dini implication-form eISS Lyapunov predicates (Definition 5,
  Eqs. (41)–(42) `\label{eq:radial}`), dissipative-to-implication reduction
  (Remark 5), and Lyapunov-to-expISS bridge.

## Source correspondence

Corresponds to `manuscript.tex`:
- Perturbed DBMC protocol Eq. (34) and edge-weight bounds Eq. (35): lines 702–713.
- Edge-weight deviation Eq. (36) and error dynamics Eqs. (37)–(39): lines 716–735.
- Global expISS Definition 4 (`\label{def:expISS}`, Eq. (40) `\label{eq:expISS}`), eISS Lyapunov
  function Definition 5 (`\label{def:eISS}`, Eqs. (41)–(42) `\label{eq:radial}`),
  and Remark 5: lines 736–762.
- Assumption 3, Remark 6, absolute-value protocol Eq. (43), and finite-time nonnegativity proof
  (Appendix `\label{eq:abs}`):
  lines 764–777 and 1125–1135. (Eq. (44) `\label{eq:zeta1}` is formalized in `ParentLayers.lean`.)
-/

public section

namespace Papers.arxiv_2405_08599

open SimpleGraph

section PerturbedProtocol

variable {V : Type*}

/-- Uniform positive lower and upper bounds $0 < w_{\min} \le w_{ij}(t) \le w_{\max}$ for all
$t \ge 0$ and adjacent vertices $i, j$ (Eq. (35)). Asymmetric
perturbations $w_{ij}(t) \neq w_{ji}(t)$ are permitted. -/
def IsPerturbedEdgeWeight (G : SimpleGraph V) (wMin wMax : ℝ) (wPert : ℝ → V → V → ℝ) : Prop :=
  0 < wMin ∧ wMin ≤ wMax ∧
    ∀ t ≥ 0, ∀ i j : V, G.Adj i j → wMin ≤ wPert t i j ∧ wPert t i j ≤ wMax

@[grind =]
lemma isPerturbedEdgeWeight_iff (G : SimpleGraph V) (wMin wMax : ℝ) (wPert : ℝ → V → V → ℝ) :
    IsPerturbedEdgeWeight G wMin wMax wPert ↔
      0 < wMin ∧ wMin ≤ wMax ∧
        ∀ t ≥ 0, ∀ i j : V, G.Adj i j → wMin ≤ wPert t i j ∧ wPert t i j ≤ wMax := by
  exact Iff.rfl

lemma IsPerturbedEdgeWeight.wMin_pos {G : SimpleGraph V} {wMin wMax : ℝ}
    {wPert : ℝ → V → V → ℝ} (hw : IsPerturbedEdgeWeight G wMin wMax wPert) : 0 < wMin := hw.1

lemma IsPerturbedEdgeWeight.wMin_le_wMax {G : SimpleGraph V} {wMin wMax : ℝ}
    {wPert : ℝ → V → V → ℝ} (hw : IsPerturbedEdgeWeight G wMin wMax wPert) : wMin ≤ wMax :=
  hw.2.1

lemma IsPerturbedEdgeWeight.le_weight {G : SimpleGraph V} {wMin wMax : ℝ}
    {wPert : ℝ → V → V → ℝ} (hw : IsPerturbedEdgeWeight G wMin wMax wPert)
    {t : ℝ} (ht : 0 ≤ t) {i j : V} (hadj : G.Adj i j) : wMin ≤ wPert t i j :=
  (hw.2.2 t ht i j hadj).1

lemma IsPerturbedEdgeWeight.weight_le {G : SimpleGraph V} {wMin wMax : ℝ}
    {wPert : ℝ → V → V → ℝ} (hw : IsPerturbedEdgeWeight G wMin wMax wPert)
    {t : ℝ} (ht : 0 ≤ t) {i j : V} (hadj : G.Adj i j) : wPert t i j ≤ wMax :=
  (hw.2.2 t ht i j hadj).2

lemma IsPerturbedEdgeWeight.weight_pos {G : SimpleGraph V} {wMin wMax : ℝ}
    {wPert : ℝ → V → V → ℝ} (hw : IsPerturbedEdgeWeight G wMin wMax wPert)
    {t : ℝ} (ht : 0 ≤ t) {i j : V} (hadj : G.Adj i j) : 0 < wPert t i j :=
  lt_of_lt_of_le hw.wMin_pos (hw.le_weight ht hadj)

/-- Componentwise nonnegative initial-state assumption $x_i(0) \ge 0$ for all $i \in V$
(Assumption 3). -/
def IsNonnegInit (x₀ : V → ℝ) : Prop := ∀ i : V, 0 ≤ x₀ i

@[grind =]
lemma isNonnegInit_iff (x₀ : V → ℝ) :
    IsNonnegInit x₀ ↔ ∀ i : V, 0 ≤ x₀ i := by exact Iff.rfl

/-- Perturbed continuous-time DBMC vector field Eq. (34):
$\dot{x}_i = 0$ for $i \in S$ and
$\dot{x}_i = -\eta (x_i - \min_{j \in \mathcal{N}(i)} (x_j + w_{ij}(t)))$ for $i \notin S$. -/
def perturbedDbmcVecField [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (wPert : V → V → ℝ) (S : Set V) [DecidablePred (· ∈ S)] (η : ℝ) (x : V → ℝ) (i : V) : ℝ :=
  if i ∈ S then 0 else -η * (x i - dbmcNeighborMin G wPert x i)

@[simp, grind =]
lemma perturbedDbmcVecField_of_mem [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (wPert : V → V → ℝ) (S : Set V) [DecidablePred (· ∈ S)] (η : ℝ) (x : V → ℝ)
    {i : V} (hi : i ∈ S) :
    perturbedDbmcVecField G wPert S η x i = 0 := by simp [perturbedDbmcVecField, hi]

@[simp, grind =]
lemma perturbedDbmcVecField_of_notMem [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (wPert : V → V → ℝ) (S : Set V) [DecidablePred (· ∈ S)] (η : ℝ) (x : V → ℝ)
    {i : V} (hi : i ∉ S) :
    perturbedDbmcVecField G wPert S η x i = -η * (x i - dbmcNeighborMin G wPert x i) := by
  simp [perturbedDbmcVecField, hi]

private lemma dbmcNeighborMin_sub_le_aux [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w₁ w₂ : V → V → ℝ) (x₁ x₂ : V → ℝ) (i : V) {c : ℝ}
    (hw : ∀ j, G.Adj i j → w₁ i j - w₂ i j ≤ c) (hc : 0 ≤ c) :
    dbmcNeighborMin G w₁ x₁ i - dbmcNeighborMin G w₂ x₂ i ≤ ‖x₁ - x₂‖ + c := by
  by_cases hne : (G.neighborFinset i).Nonempty
  · rw [dbmcNeighborMin_of_nonempty G w₂ x₂ hne]
    obtain ⟨j, hj, hj_eq⟩ := Finset.exists_mem_eq_inf' hne (fun k ↦ x₂ k + w₂ i k)
    have hadj := (G.mem_neighborFinset i j).mp hj
    have hx := dbmcNeighborMin_le_add_weight G w₁ x₁ hadj
    have hxy : x₁ j - x₂ j ≤ ‖x₁ - x₂‖ :=
      (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (x₁ - x₂) j)
    rw [hj_eq]
    linarith [hw j hadj]
  · simp only [dbmcNeighborMin_def, dite_eq_right hne]
    exact ((le_abs_self _).trans
      (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (x₁ - x₂) i)).trans
      (le_add_of_nonneg_right hc)

private lemma abs_dbmcNeighborMin_sub_le_norm [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (wPert : V → V → ℝ) (x y : V → ℝ) (i : V) :
    |dbmcNeighborMin G wPert x i - dbmcNeighborMin G wPert y i| ≤ ‖x - y‖ := by
  refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
  · simpa using dbmcNeighborMin_sub_le_aux G wPert wPert x y i (fun _ _ ↦ by simp) le_rfl
  · rw [norm_sub_rev x y]
    simpa using dbmcNeighborMin_sub_le_aux G wPert wPert y x i (fun _ _ ↦ by simp) le_rfl

private lemma norm_dbmcField_sub_le [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (wPert : V → V → ℝ) (S : Set V) [DecidablePred (· ∈ S)] (η : ℝ)
    (g : (V → ℝ) → (V → ℝ)) (hg : ∀ x y, ‖g x - g y‖ ≤ ‖x - y‖) (x y : V → ℝ) :
    ‖(fun i ↦ if i ∈ S then 0 else -η * (x i - dbmcNeighborMin G wPert (g x) i)) -
      (fun i ↦ if i ∈ S then 0 else -η * (y i - dbmcNeighborMin G wPert (g y) i))‖ ≤
      2 * |η| * ‖x - y‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
  by_cases hi : i ∈ S
  · rw [Pi.sub_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hi h),
      ite_eq_left_iff.mpr (fun h ↦ absurd hi h), sub_self, norm_zero]
    positivity
  · have hdiff : (if i ∈ S then 0 else -η * (x i - dbmcNeighborMin G wPert (g x) i)) -
        (if i ∈ S then 0 else -η * (y i - dbmcNeighborMin G wPert (g y) i)) =
        -η * ((x i - y i) - (dbmcNeighborMin G wPert (g x) i -
          dbmcNeighborMin G wPert (g y) i)) := by
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hi)]
      ring
    have h1 : |x i - y i| ≤ ‖x - y‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (x - y) i
    have h2 : |dbmcNeighborMin G wPert (g x) i - dbmcNeighborMin G wPert (g y) i| ≤ ‖x - y‖ :=
      (abs_dbmcNeighborMin_sub_le_norm G wPert (g x) (g y) i).trans (hg x y)
    rw [Pi.sub_apply, Real.norm_eq_abs, hdiff, abs_mul, abs_neg]
    calc |η| * |(x i - y i) - (dbmcNeighborMin G wPert (g x) i -
            dbmcNeighborMin G wPert (g y) i)|
        ≤ |η| * (|x i - y i| + |dbmcNeighborMin G wPert (g x) i -
            dbmcNeighborMin G wPert (g y) i|) := by gcongr; exact abs_sub _ _
      _ ≤ |η| * (‖x - y‖ + ‖x - y‖) := by gcongr
      _ = 2 * |η| * ‖x - y‖ := by ring

/-- Global `2 * |η|`-Lipschitz bound in the `ℓ_∞` norm for `perturbedDbmcVecField G wPert S η`,
valid for arbitrary (possibly asymmetric) edge weights `wPert`. -/
theorem norm_perturbedDbmcVecField_sub_le [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (wPert : V → V → ℝ) (S : Set V) [DecidablePred (· ∈ S)]
    (η : ℝ) (x y : V → ℝ) :
    ‖perturbedDbmcVecField G wPert S η x - perturbedDbmcVecField G wPert S η y‖ ≤
      2 * |η| * ‖x - y‖ :=
  norm_dbmcField_sub_le G wPert S η id (fun _ _ ↦ le_rfl) x y

/-- Under `IsDBMCGraph`, the minimum in `dbmcNeighborMin` for any weight `wPert` is attained at
some adjacent vertex `j`. -/
theorem exists_adj_dbmcNeighborMin_perturbed_eq [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {w : V → V → ℝ} {S : Set V} (hG : IsDBMCGraph G w S)
    (wPert : V → V → ℝ) (x : V → ℝ) (i : V) :
    ∃ j, G.Adj i j ∧ dbmcNeighborMin G wPert x i = x j + wPert i j := by
  have hne := hG.neighborFinset_nonempty i
  rw [dbmcNeighborMin_of_nonempty G wPert x hne]
  obtain ⟨j, hj, heq⟩ := Finset.exists_mem_eq_inf' hne (fun k ↦ x k + wPert i k)
  exact ⟨j, (G.mem_neighborFinset i j).mp hj, heq⟩

/-- Under `IsDBMCGraph`, every non-source node `i ∉ S` has at least one current perturbed parent
node `j ∈ curParents G wPert S x i` at any state `x`. -/
theorem curParents_perturbed_nonempty_of_notMem [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {w : V → V → ℝ} {S : Set V} (hG : IsDBMCGraph G w S)
    (wPert : V → V → ℝ) (x : V → ℝ) {i : V} (hi : i ∉ S) :
    (curParents G wPert S x i).Nonempty := by
  obtain ⟨j, hadj, heq⟩ := exists_adj_dbmcNeighborMin_perturbed_eq hG wPert x i
  exact ⟨j, (mem_curParents_iff G wPert S x i j).mpr ⟨hi, hadj, heq⟩⟩

end PerturbedProtocol

section InputCarrierAndNorms

variable {V : Type*}

private lemma finset_inf'_eq_of_eq {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {f g : ι → ℝ} (h : ∀ j ∈ s, f j = g j) : s.inf' hs f = s.inf' hs g :=
  le_antisymm
    (Finset.le_inf' _ _ fun j hj ↦ (Finset.inf'_le f hj).trans_eq (h j hj))
    (Finset.le_inf' _ _ fun j hj ↦ (Finset.inf'_le g hj).trans_eq (h j hj).symm)

/-- Edge-weight deviation $u_{ij} = w_{ij}(t) - w_{ij}$ on directed edges `d : G.Dart`
(Eq. (36)), matching the canonical input space $\mathbb{R}^{2|E|}$. -/
def edgeWeightDeviation (G : SimpleGraph V) (w wPert : V → V → ℝ) (d : G.Dart) : ℝ :=
  wPert d.fst d.snd - w d.fst d.snd

@[grind =]
lemma edgeWeightDeviation_apply (G : SimpleGraph V) (w wPert : V → V → ℝ) (d : G.Dart) :
    edgeWeightDeviation G w wPert d = wPert d.fst d.snd - w d.fst d.snd := by rfl

/-- Deviated edge-weight matrix induced by a nominal weight matrix `w` and directed-edge
perturbation `u : G.Dart → ℝ`, returning `w i j + u ⟨(i, j), h⟩` on adjacent pairs and `0`
otherwise. -/
def deviatedWeight (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → V → ℝ)
    (u : G.Dart → ℝ) (i j : V) : ℝ :=
  if h : G.Adj i j then w i j + u ⟨(i, j), h⟩ else 0

@[simp, grind =]
lemma deviatedWeight_of_adj (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → V → ℝ)
    (u : G.Dart → ℝ) {i j : V} (h : G.Adj i j) :
    deviatedWeight G w u i j = w i j + u ⟨(i, j), h⟩ := by simp [deviatedWeight, h]

@[simp, grind =]
lemma deviatedWeight_of_not_adj (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → V → ℝ)
    (u : G.Dart → ℝ) {i j : V} (h : ¬ G.Adj i j) :
    deviatedWeight G w u i j = 0 := by simp [deviatedWeight, h]

@[grind =]
lemma deviatedWeight_edgeWeightDeviation (G : SimpleGraph V) [DecidableRel G.Adj]
    (w wPert : V → V → ℝ) {i j : V} (h : G.Adj i j) :
    deviatedWeight G w (edgeWeightDeviation G w wPert) i j = wPert i j := by
  simp [deviatedWeight, edgeWeightDeviation, h]

@[simp, grind =]
lemma edgeWeightDeviation_deviatedWeight (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → V → ℝ) (u : G.Dart → ℝ) :
    edgeWeightDeviation G w (deviatedWeight G w u) = u := by
  ext d; simp [edgeWeightDeviation, deviatedWeight, d.adj]

lemma dbmcNeighborMin_deviatedWeight_edgeWeightDeviation [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w wPert : V → V → ℝ) (x : V → ℝ) (i : V) :
    dbmcNeighborMin G (deviatedWeight G w (edgeWeightDeviation G w wPert)) x i =
      dbmcNeighborMin G wPert x i := by
  by_cases hne : (G.neighborFinset i).Nonempty
  · rw [dbmcNeighborMin_of_nonempty G _ x hne, dbmcNeighborMin_of_nonempty G _ x hne]
    exact finset_inf'_eq_of_eq hne fun j hj ↦ by
      rw [deviatedWeight_edgeWeightDeviation G w wPert ((G.mem_neighborFinset i j).mp hj)]
  · simp [dbmcNeighborMin_def, hne]

@[simp, grind =]
lemma dbmcNeighborMin_deviatedWeight_zero [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V → V → ℝ) (x : V → ℝ) (i : V) :
    dbmcNeighborMin G (deviatedWeight G w 0) x i = dbmcNeighborMin G w x i := by
  by_cases hne : (G.neighborFinset i).Nonempty
  · rw [dbmcNeighborMin_of_nonempty G _ x hne, dbmcNeighborMin_of_nonempty G _ x hne]
    exact finset_inf'_eq_of_eq hne fun j hj ↦ by
      rw [deviatedWeight_of_adj G w 0 ((G.mem_neighborFinset i j).mp hj), Pi.zero_apply, add_zero]
  · simp [dbmcNeighborMin_def, hne]

/-- Uniform boundedness $u \in \ell^\infty$ on $t \ge 0$ for time-varying normed-space inputs
`u : ℝ → U` (Section II line 361 and Definition 4). -/
def SupNormBoundedInput {U : Type*} [NormedAddCommGroup U] (u : ℝ → U) : Prop :=
  ∃ M : ℝ, ∀ t ≥ 0, ‖u t‖ ≤ M

@[grind =]
lemma supNormBoundedInput_iff {U : Type*} [NormedAddCommGroup U] (u : ℝ → U) :
    SupNormBoundedInput u ↔ ∃ M : ℝ, ∀ t ≥ 0, ‖u t‖ ≤ M := by exact Iff.rfl

@[grind =]
theorem supNormBoundedInput_dart_iff [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (u : ℝ → G.Dart → ℝ) :
    SupNormBoundedInput u ↔ ∃ M : ℝ, ∀ t ≥ 0, ∀ d : G.Dart, |u t d| ≤ M := by
  constructor
  · rintro ⟨M, hM⟩
    exact ⟨M, fun t ht d ↦
      (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (u t) d : |u t d| ≤ ‖u t‖).trans
        (hM t ht)⟩
  · rintro ⟨M, hM⟩
    refine ⟨max M 0, fun t ht ↦ (pi_norm_le_iff_of_nonneg (le_max_right M 0)).mpr fun d ↦ ?_⟩
    rw [Real.norm_eq_abs]
    exact (hM t ht d).trans (le_max_left M 0)

/-- Any time-varying weight family satisfying `IsPerturbedEdgeWeight` on a finite graph yields a
sup-norm bounded edge-weight deviation `t ↦ edgeWeightDeviation G w (wPert t)`. -/
theorem IsPerturbedEdgeWeight.supNormBoundedInput_edgeWeightDeviation [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (w : V → V → ℝ) {wMin wMax : ℝ}
    {wPert : ℝ → V → V → ℝ} (hwPert : IsPerturbedEdgeWeight G wMin wMax wPert) :
    SupNormBoundedInput (fun t ↦ edgeWeightDeviation G w (wPert t)) := by
  let W : ℝ := ∑ d : G.Dart, |w d.fst d.snd|
  refine (supNormBoundedInput_dart_iff _).mpr ⟨wMax + W, fun t ht d ↦ ?_⟩
  have h1 := hwPert.weight_pos ht d.adj
  have h2 := hwPert.weight_le ht d.adj
  have hwp : |wPert t d.fst d.snd| ≤ wMax := abs_le.mpr ⟨by linarith, h2⟩
  have hw_le : |w d.fst d.snd| ≤ W :=
    Finset.single_le_sum (f := fun d' : G.Dart ↦ |w d'.fst d'.snd|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ d)
  rw [edgeWeightDeviation_apply]
  exact (abs_sub _ _).trans (add_le_add hwp hw_le)

/-- Supremum norm $\|u\|_\infty = \sup_{t \ge 0} \|u(t)\|$ of a time-varying input `u : ℝ → U`
(Section II line 361 and Eq. (40)). -/
noncomputable def inputSupNorm {U : Type*} [NormedAddCommGroup U] (u : ℝ → U) : ℝ :=
  sSup {r : ℝ | ∃ t ≥ 0, r = ‖u t‖}

lemma inputSupNorm_def {U : Type*} [NormedAddCommGroup U] (u : ℝ → U) :
    inputSupNorm u = sSup {r : ℝ | ∃ t ≥ 0, r = ‖u t‖} := by rfl

/-- Pointwise norm bound `‖u t‖ ≤ inputSupNorm u` for `t ≥ 0` under `SupNormBoundedInput u`. -/
theorem norm_le_inputSupNorm {U : Type*} [NormedAddCommGroup U] {u : ℝ → U}
    (hu : SupNormBoundedInput u) {t : ℝ} (ht : 0 ≤ t) :
    ‖u t‖ ≤ inputSupNorm u := by
  obtain ⟨M, hM⟩ := hu
  exact le_csSup ⟨M, fun _ ⟨s, hs, hr⟩ ↦ hr ▸ hM s hs⟩ ⟨t, ht, rfl⟩

/-- Nonnegativity `0 ≤ inputSupNorm u` for any `SupNormBoundedInput u` (valid even when the edge
set of `G` is empty). -/
theorem inputSupNorm_nonneg {U : Type*} [NormedAddCommGroup U] {u : ℝ → U}
    (hu : SupNormBoundedInput u) : 0 ≤ inputSupNorm u :=
  (norm_nonneg (u 0)).trans (norm_le_inputSupNorm hu le_rfl)

/-- Upper bound `inputSupNorm u ≤ M` from `∀ t ≥ 0, ‖u t‖ ≤ M`. -/
theorem inputSupNorm_le {U : Type*} [NormedAddCommGroup U] {u : ℝ → U} {M : ℝ}
    (hu : ∀ t ≥ 0, ‖u t‖ ≤ M) : inputSupNorm u ≤ M := by
  refine csSup_le ⟨‖u 0‖, 0, le_rfl, rfl⟩ ?_
  rintro _ ⟨t, ht, rfl⟩
  exact hu t ht

/-- Every directed-edge entry `|u t d|` (`t ≥ 0`, `d : G.Dart`) is bounded above by
`inputSupNorm u` when `SupNormBoundedInput u`. -/
theorem abs_dart_le_inputSupNorm [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {u : ℝ → G.Dart → ℝ} (hu : SupNormBoundedInput u) {t : ℝ} (ht : 0 ≤ t) (d : G.Dart) :
    |u t d| ≤ inputSupNorm u :=
  (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (u t) d : |u t d| ≤ ‖u t‖).trans
    (norm_le_inputSupNorm hu ht)

@[simp]
theorem inputSupNorm_zero {U : Type*} [NormedAddCommGroup U] :
    inputSupNorm (0 : ℝ → U) = 0 :=
  le_antisymm (inputSupNorm_le fun _ _ ↦ by simp)
    (inputSupNorm_nonneg ⟨0, fun _ _ ↦ by simp⟩)

@[simp]
theorem inputSupNorm_const {U : Type*} [NormedAddCommGroup U] (u₀ : U) :
    inputSupNorm (fun _ : ℝ ↦ u₀) = ‖u₀‖ :=
  le_antisymm (inputSupNorm_le fun _ _ ↦ le_rfl)
    (norm_le_inputSupNorm ⟨‖u₀‖, fun _ _ ↦ le_rfl⟩ le_rfl)

theorem inputSupNorm_shift_le {U : Type*} [NormedAddCommGroup U] {u : ℝ → U}
    (hu : SupNormBoundedInput u) {T₀ : ℝ} (hT₀ : 0 ≤ T₀) :
    inputSupNorm (fun s ↦ u (s + T₀)) ≤ inputSupNorm u :=
  inputSupNorm_le fun _ hs ↦ norm_le_inputSupNorm hu (add_nonneg hs hT₀)

/-- Bounded Lebesgue-measurable inputs $u \in \ell^\infty([0, \infty), U)$: uniform sup-norm
boundedness on `[0, ∞)` together with `AEStronglyMeasurable` w.r.t. Lebesgue measure restricted
to `Set.Ici 0`. -/
def IsLInfInput {U : Type*} [NormedAddCommGroup U] (u : ℝ → U) : Prop :=
  SupNormBoundedInput u ∧
    MeasureTheory.AEStronglyMeasurable u (MeasureTheory.volume.restrict (Set.Ici 0))

@[grind =]
lemma isLInfInput_iff {U : Type*} [NormedAddCommGroup U] (u : ℝ → U) :
    IsLInfInput u ↔
      SupNormBoundedInput u ∧
        MeasureTheory.AEStronglyMeasurable u (MeasureTheory.volume.restrict (Set.Ici 0)) := by
  exact Iff.rfl

lemma IsLInfInput.supNormBoundedInput {U : Type*} [NormedAddCommGroup U] {u : ℝ → U}
    (hu : IsLInfInput u) : SupNormBoundedInput u := hu.1

lemma IsLInfInput.aestronglyMeasurable {U : Type*} [NormedAddCommGroup U] {u : ℝ → U}
    (hu : IsLInfInput u) :
    MeasureTheory.AEStronglyMeasurable u (MeasureTheory.volume.restrict (Set.Ici 0)) := hu.2

lemma IsLInfInput.const {U : Type*} [NormedAddCommGroup U] (u₀ : U) :
    IsLInfInput (fun _ : ℝ ↦ u₀) :=
  ⟨⟨‖u₀‖, fun _ _ ↦ le_rfl⟩, MeasureTheory.aestronglyMeasurable_const⟩

lemma IsLInfInput.zero {U : Type*} [NormedAddCommGroup U] : IsLInfInput (0 : ℝ → U) :=
  IsLInfInput.const 0

theorem IsLInfInput.of_continuousOn {U : Type*} [NormedAddCommGroup U] {u : ℝ → U}
    (hb : SupNormBoundedInput u) (hc : ContinuousOn u (Set.Ici 0)) : IsLInfInput u :=
  ⟨hb, hc.aestronglyMeasurable measurableSet_Ici⟩

theorem IsLInfInput.shift {U : Type*} [NormedAddCommGroup U] {u : ℝ → U}
    (hu : IsLInfInput u) {T₀ : ℝ} (hT₀ : 0 ≤ T₀) :
    IsLInfInput (fun s ↦ u (s + T₀)) := by
  obtain ⟨M, hM⟩ := hu.supNormBoundedInput
  refine ⟨⟨M, fun s hs ↦ hM (s + T₀) (add_nonneg hs hT₀)⟩, ?_⟩
  have hqmp : MeasureTheory.QuasiMeasurePreserving (fun s : ℝ ↦ s + T₀)
      (MeasureTheory.volume.restrict (Set.Ici 0))
      (MeasureTheory.volume.restrict (Set.Ici 0)) := by
    refine ⟨(measurable_add_const T₀).aemeasurable, ?_⟩
    refine MeasureTheory.Measure.AbsolutelyContinuous.mk fun s hs hs0 ↦ ?_
    rw [MeasureTheory.Measure.map_apply (measurable_add_const T₀) hs,
      MeasureTheory.Measure.restrict_apply (measurable_add_const T₀ hs)]
    rw [MeasureTheory.Measure.restrict_apply hs] at hs0
    have hsub : (fun x : ℝ ↦ x + T₀) ⁻¹' s ∩ Set.Ici 0 ⊆
        (fun x : ℝ ↦ x + T₀) ⁻¹' (s ∩ Set.Ici 0) :=
      fun x hx ↦ ⟨hx.1, add_nonneg hx.2 hT₀⟩
    have hmp := (MeasureTheory.measurePreserving_add_right MeasureTheory.volume T₀).measure_preimage
      (hs.inter (measurableSet_Ici (a := (0 : ℝ)))).nullMeasurableSet
    exact MeasureTheory.measure_mono_null hsub (hmp.trans hs0)
  exact hu.aestronglyMeasurable.comp_quasiMeasurePreserving hqmp

end InputCarrierAndNorms

section SharedVectorFieldHelpers

private lemma abs_dbmcNeighborMin_deviatedWeight_sub_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → V → ℝ) (x₁ x₂ : V → ℝ)
    (u₁ u₂ : G.Dart → ℝ) (i : V) :
    |dbmcNeighborMin G (deviatedWeight G w u₁) x₁ i -
      dbmcNeighborMin G (deviatedWeight G w u₂) x₂ i| ≤ ‖x₁ - x₂‖ + ‖u₁ - u₂‖ := by
  have h1 : ∀ a b : G.Dart → ℝ, ∀ j, G.Adj i j →
      deviatedWeight G w a i j - deviatedWeight G w b i j ≤ ‖a - b‖ := fun a b j hadj ↦ by
    rw [deviatedWeight_of_adj G w a hadj, deviatedWeight_of_adj G w b hadj, add_sub_add_left_eq_sub]
    exact (le_abs_self _).trans
      (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (a - b) ⟨(i, j), hadj⟩)
  refine abs_sub_le_iff.mpr
    ⟨dbmcNeighborMin_sub_le_aux G _ _ x₁ x₂ i (h1 u₁ u₂) (norm_nonneg _), ?_⟩
  rw [norm_sub_rev x₁ x₂, norm_sub_rev u₁ u₂]
  exact dbmcNeighborMin_sub_le_aux G _ _ x₂ x₁ i (h1 u₂ u₁) (norm_nonneg _)

private lemma norm_errorField_sub_norm_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V → V → ℝ) (S : Set V) [DecidablePred (· ∈ S)] (η : ℝ)
    (g : (V → ℝ) → (V → ℝ)) (hg : ∀ e₁ e₂, ‖g e₁ - g e₂‖ ≤ ‖e₁ - e₂‖)
    (e₁ e₂ : V → ℝ) (u₁ u₂ : G.Dart → ℝ) :
    ‖(fun i ↦ if i ∈ S then 0
        else -η * (sourceDist G w S i + e₁ i -
          dbmcNeighborMin G (deviatedWeight G w u₁) (g e₁) i)) -
      (fun i ↦ if i ∈ S then 0
        else -η * (sourceDist G w S i + e₂ i -
          dbmcNeighborMin G (deviatedWeight G w u₂) (g e₂) i))‖ ≤
      2 * |η| * ‖e₁ - e₂‖ + |η| * ‖u₁ - u₂‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
  by_cases hi : i ∈ S
  · rw [Pi.sub_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hi h),
      ite_eq_left_iff.mpr (fun h ↦ absurd hi h), sub_self, norm_zero]
    positivity
  · have hdiff : (if i ∈ S then 0
          else -η * (sourceDist G w S i + e₁ i -
            dbmcNeighborMin G (deviatedWeight G w u₁) (g e₁) i)) -
        (if i ∈ S then 0
          else -η * (sourceDist G w S i + e₂ i -
            dbmcNeighborMin G (deviatedWeight G w u₂) (g e₂) i)) =
        -η * ((e₁ i - e₂ i) - (dbmcNeighborMin G (deviatedWeight G w u₁) (g e₁) i -
          dbmcNeighborMin G (deviatedWeight G w u₂) (g e₂) i)) := by
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hi)]
      ring
    have h1 : |e₁ i - e₂ i| ≤ ‖e₁ - e₂‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (e₁ - e₂) i
    have h2 : |dbmcNeighborMin G (deviatedWeight G w u₁) (g e₁) i -
        dbmcNeighborMin G (deviatedWeight G w u₂) (g e₂) i| ≤ ‖e₁ - e₂‖ + ‖u₁ - u₂‖ :=
      (abs_dbmcNeighborMin_deviatedWeight_sub_le G w (g e₁) (g e₂) u₁ u₂ i).trans
        (add_le_add (hg e₁ e₂) le_rfl)
    rw [Pi.sub_apply, Real.norm_eq_abs, hdiff, abs_mul, abs_neg]
    calc |η| * |(e₁ i - e₂ i) - (dbmcNeighborMin G (deviatedWeight G w u₁) (g e₁) i -
            dbmcNeighborMin G (deviatedWeight G w u₂) (g e₂) i)|
        ≤ |η| * (|e₁ i - e₂ i| + |dbmcNeighborMin G (deviatedWeight G w u₁) (g e₁) i -
            dbmcNeighborMin G (deviatedWeight G w u₂) (g e₂) i|) := by
          gcongr; exact abs_sub _ _
      _ ≤ |η| * (‖e₁ - e₂‖ + (‖e₁ - e₂‖ + ‖u₁ - u₂‖)) := by gcongr
      _ = 2 * |η| * ‖e₁ - e₂‖ + |η| * ‖u₁ - u₂‖ := by ring

private lemma norm_zero_le_of_joint_lip {E U : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup U] (F : E → U → E) {c : ℝ}
    (hsub : ∀ u : U, ‖F 0 u - F 0 0‖ ≤ c * ‖u‖) (u : U) :
    ‖F 0 u‖ ≤ ‖F 0 0‖ + c * ‖u‖ := by
  calc ‖F 0 u‖ = ‖(F 0 u - F 0 0) + F 0 0‖ := by rw [sub_add_cancel]
    _ ≤ ‖F 0 u - F 0 0‖ + ‖F 0 0‖ := norm_add_le _ _
    _ ≤ c * ‖u‖ + ‖F 0 0‖ := add_le_add (hsub u) le_rfl
    _ = ‖F 0 0‖ + c * ‖u‖ := add_comm _ _

private lemma continuous_of_joint_lip {E U : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup U] (F : E → U → E) (η : ℝ)
    (h : ∀ e₁ e₂ u₁ u₂, ‖F e₁ u₁ - F e₂ u₂‖ ≤ 2 * |η| * ‖e₁ - e₂‖ + |η| * ‖u₁ - u₂‖) :
    Continuous (fun p : E × U ↦ F p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  intro p
  rw [Metric.continuousAt_iff]
  intro ε hε
  let K : ℝ := 3 * |η| + 1
  have hK : 0 < K := by positivity
  refine ⟨ε / K, div_pos hε hK, fun {q} hq ↦ ?_⟩
  rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm] at hq
  rw [dist_eq_norm]
  have h1 : 2 * |η| * ‖q.1 - p.1‖ + |η| * ‖q.2 - p.2‖ ≤
      (3 * |η|) * max ‖q.1 - p.1‖ ‖q.2 - p.2‖ := by
    have hle1 : ‖q.1 - p.1‖ ≤ max ‖q.1 - p.1‖ ‖q.2 - p.2‖ := le_max_left _ _
    have hle2 : ‖q.2 - p.2‖ ≤ max ‖q.1 - p.1‖ ‖q.2 - p.2‖ := le_max_right _ _
    nlinarith [abs_nonneg η]
  have h2 : (3 * |η|) * max ‖q.1 - p.1‖ ‖q.2 - p.2‖ < ε := by
    have hlt : 3 * |η| < K := by dsimp [K]; linarith
    have hmax : max ‖q.1 - p.1‖ ‖q.2 - p.2‖ < ε / K := max_lt hq.1 hq.2
    calc (3 * |η|) * max ‖q.1 - p.1‖ ‖q.2 - p.2‖
        ≤ (3 * |η|) * (ε / K) := mul_le_mul_of_nonneg_left hmax.le (by positivity)
      _ < K * (ε / K) := mul_lt_mul_of_pos_right hlt (div_pos hε hK)
      _ = ε := mul_div_cancel₀ ε hK.ne'
  exact ((h q.1 p.1 q.2 p.2).trans h1).trans_lt h2

private lemma aestronglyMeasurable_comp₂_uIoc {E U : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup U] {F : E → U → E} (hCont : Continuous (fun p : E × U ↦ F p.1 p.2))
    {f : ℝ → E} (hf : ContinuousOn f (Set.Ici 0)) {u : ℝ → U} (hu : IsLInfInput u)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    MeasureTheory.AEStronglyMeasurable (fun s ↦ F (f s) (u s))
      (MeasureTheory.volume.restrict (Set.uIoc a b)) := by
  have hsub : Set.uIoc a b ⊆ Set.Ici 0 := by
    rw [Set.uIoc_of_le hab]
    exact fun _ hs ↦ ha.trans hs.1.le
  exact hCont.comp_aestronglyMeasurable₂
    ((hf.aestronglyMeasurable measurableSet_Ici).mono_set hsub)
    (hu.aestronglyMeasurable.mono_set hsub)

private lemma forwardComplete_of_lip_zero_meas {E U : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup U] (F : E → U → E) (η : ℝ)
    (hLip : ∀ x y u, ‖F x u - F y u‖ ≤ 2 * |η| * ‖x - y‖)
    (hZero : ∀ u, ‖F 0 u‖ ≤ ‖F 0 0‖ + |η| * ‖u‖)
    (hCont : Continuous (fun p : E × U ↦ F p.1 p.2))
    (e₀ : E) {u : ℝ → U} (hu : IsLInfInput u) :
    (∃ e : ℝ → E, IsCaratheodorySol F u e₀ e) ∧
    (∀ e₁ e₂ : ℝ → E, IsCaratheodorySol F u e₀ e₁ → IsCaratheodorySol F u e₀ e₂ →
      Set.EqOn e₁ e₂ (Set.Ici 0)) := by
  obtain ⟨M, hM⟩ := hu.supNormBoundedInput
  let M₀ : ℝ := ‖F 0 0‖ + |η| * max M 0
  refine ⟨exists_isCaratheodorySol F u (L := 2 * |η|) (M := M₀) (by positivity)
    (fun t _ x y ↦ hLip x y (u t))
    (fun t ht ↦ (hZero (u t)).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left ((hM t ht).trans (le_max_left M 0))
        (abs_nonneg η))))
    (fun f hf a b ha hab ↦ aestronglyMeasurable_comp₂_uIoc hCont hf hu ha hab) e₀,
    fun e₁ e₂ he₁ he₂ ↦ eqOn_of_isCaratheodorySol (by positivity)
      (fun t _ x y ↦ hLip x y (u t)) he₁ he₂⟩

private lemma isCaratheodorySol_of_lip_zero_hasDerivWithinAt {E U : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup U] {F : E → U → E} (η : ℝ)
    (hLip : ∀ x y u, ‖F x u - F y u‖ ≤ 2 * |η| * ‖x - y‖)
    (hZero : ∀ u, ‖F 0 u‖ ≤ ‖F 0 0‖ + |η| * ‖u‖)
    (hCont : Continuous (fun p : E × U ↦ F p.1 p.2))
    {u : ℝ → U} (hu : IsLInfInput u) {e : ℝ → E}
    (he : ∀ t ≥ 0, HasDerivWithinAt e (F (e t) (u t)) (Set.Ici 0) t) :
    IsCaratheodorySol F u (e 0) e := by
  have he_cont : ContinuousOn e (Set.Ici 0) := fun t ht ↦ (he t ht).continuousWithinAt
  obtain ⟨M, hM⟩ := hu.supNormBoundedInput
  refine isCaratheodorySol_of_hasDerivWithinAt he fun t ht ↦ ?_
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := t)).exists_bound_of_continuousOn
    (he_cont.mono Set.Icc_subset_Ici_self)
  rw [intervalIntegrable_iff]
  refine MeasureTheory.IntegrableOn.of_bound measure_Ioc_lt_top
    (aestronglyMeasurable_comp₂_uIoc hCont he_cont hu le_rfl ht)
    (2 * |η| * C + (‖F 0 0‖ + |η| * max M 0)) ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_uIoc] with s hs
  rw [min_eq_left ht, max_eq_right ht] at hs
  have hs_icc : s ∈ Set.Icc 0 t := ⟨hs.1.le, hs.2⟩
  have h1 := hLip (e s) 0 (u s)
  rw [sub_zero] at h1
  have hu_le : ‖u s‖ ≤ max M 0 := (hM s hs_icc.1).trans (le_max_left M 0)
  calc ‖F (e s) (u s)‖
      = ‖(F (e s) (u s) - F 0 (u s)) + F 0 (u s)‖ := by rw [sub_add_cancel]
    _ ≤ ‖F (e s) (u s) - F 0 (u s)‖ + ‖F 0 (u s)‖ := norm_add_le _ _
    _ ≤ 2 * |η| * ‖e s‖ + (‖F 0 0‖ + |η| * ‖u s‖) := add_le_add h1 (hZero (u s))
    _ ≤ 2 * |η| * C + (‖F 0 0‖ + |η| * max M 0) := by gcongr; exact hC s hs_icc

end SharedVectorFieldHelpers

section ErrorDynamicsReformulation

variable {V : Type*}

/-- Input-driven nonlinear error vector field $F(e, u)$ reformulating the perturbed DBMC
protocol (Eqs. (37)–(39)):
$F_i(e, u) = 0$ for $i \in S$ and
$F_i(e, u) = -\eta(x_i^* + e_i - \min_{j \in \mathcal{N}(i)} \{x_j^* + e_j + w_{ij} + u_{ij}\})$
for $i \notin S$, with perturbation input `u : G.Dart → ℝ` ($\mathbb{R}^{2|E|}$). -/
noncomputable def perturbedErrorVecField [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → V → ℝ) (S : Set V) [DecidablePred (· ∈ S)] (η : ℝ)
    (e : V → ℝ) (u : G.Dart → ℝ) (i : V) : ℝ :=
  if i ∈ S then 0
  else -η * (sourceDist G w S i + e i -
    dbmcNeighborMin G (deviatedWeight G w u) (fun j ↦ sourceDist G w S j + e j) i)

@[simp, grind =] lemma perturbedErrorVecField_of_mem [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V → V → ℝ) (S : Set V) [DecidablePred (· ∈ S)] (η : ℝ)
    (e : V → ℝ) (u : G.Dart → ℝ) {i : V} (hi : i ∈ S) :
    perturbedErrorVecField G w S η e u i = 0 := by simp [perturbedErrorVecField, hi]

@[simp, grind =] lemma perturbedErrorVecField_of_notMem [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V → V → ℝ) (S : Set V) [DecidablePred (· ∈ S)] (η : ℝ)
    (e : V → ℝ) (u : G.Dart → ℝ) {i : V} (hi : i ∉ S) :
    perturbedErrorVecField G w S η e u i =
      -η * (sourceDist G w S i + e i -
        dbmcNeighborMin G (deviatedWeight G w u) (fun j ↦ sourceDist G w S j + e j) i) := by
  simp [perturbedErrorVecField, hi]

/-- Under `e = errorVec G w S x` and `u = edgeWeightDeviation G w wPert`, `perturbedErrorVecField`
equals `perturbedDbmcVecField` (Eq. (37)). -/
theorem perturbedErrorVecField_eq_perturbedDbmcVecField [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w wPert : V → V → ℝ) (S : Set V) [DecidablePred (· ∈ S)]
    (η : ℝ) (x : V → ℝ) :
    perturbedErrorVecField G w S η (errorVec G w S x) (edgeWeightDeviation G w wPert) =
      perturbedDbmcVecField G wPert S η x := by
  ext i
  by_cases hi : i ∈ S <;>
    simp [hi, errorVec_apply, dbmcNeighborMin_deviatedWeight_edgeWeightDeviation]

/-- Along any classical solution `x` to the perturbed DBMC dynamics on `Set.Ici 0`, the state
error `e t := errorVec G w S (x t)` solves `e'(t) = perturbedErrorVecField G w S η (e t) (u t)`. -/
theorem hasDerivWithinAt_errorVec_of_perturbedDbmc [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V → V → ℝ) (wPert : ℝ → V → V → ℝ)
    (S : Set V) [DecidablePred (· ∈ S)] (η : ℝ) {x : ℝ → V → ℝ} {t : ℝ}
    (hx : HasDerivWithinAt x (perturbedDbmcVecField G (wPert t) S η (x t)) (Set.Ici 0) t) :
    HasDerivWithinAt (fun s ↦ errorVec G w S (x s))
      (perturbedErrorVecField G w S η (errorVec G w S (x t))
        (edgeWeightDeviation G w (wPert t))) (Set.Ici 0) t := by
  have heq : (fun s ↦ errorVec G w S (x s)) = fun s ↦ x s - sourceDist G w S := by
    ext s i; simp [errorVec_apply]
  rw [heq, perturbedErrorVecField_eq_perturbedDbmcVecField]
  exact hx.sub_const (sourceDist G w S)

/-- Along any Carathéodory solution `x` to the perturbed DBMC dynamics on `[0, ∞)`, the state
error `s ↦ errorVec G w S (x s)` is a Carathéodory solution to `perturbedErrorVecField` with
input `s ↦ edgeWeightDeviation G w (wPert s)`. -/
theorem isCaratheodorySol_errorVec_of_perturbedDbmc [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V → V → ℝ) (wPert : ℝ → V → V → ℝ)
    (S : Set V) [DecidablePred (· ∈ S)] (η : ℝ) {x₀ : V → ℝ} {x : ℝ → V → ℝ}
    (hx : IsCaratheodorySol (fun y p ↦ perturbedDbmcVecField G p S η y) wPert x₀ x) :
    IsCaratheodorySol (perturbedErrorVecField G w S η)
      (fun s ↦ edgeWeightDeviation G w (wPert s)) (errorVec G w S x₀)
      (fun s ↦ errorVec G w S (x s)) := by
  have heq_fun : (fun s ↦ errorVec G w S (x s)) = fun s ↦ x s - sourceDist G w S := by
    ext s i; simp [errorVec_apply]
  have hvec : (fun s ↦ perturbedErrorVecField G w S η (errorVec G w S (x s))
      (edgeWeightDeviation G w (wPert s))) =
      fun s ↦ perturbedDbmcVecField G (wPert s) S η (x s) := by
    ext s i
    exact congr_fun (perturbedErrorVecField_eq_perturbedDbmcVecField G w (wPert s) S η (x s)) i
  refine ⟨?_, fun {t} ht ↦ ?_, fun {t} ht ↦ ?_⟩
  · rw [heq_fun]; exact hx.continuousOn.sub continuousOn_const
  · rw [hvec]; exact hx.intervalIntegrable ht
  · rw [hvec]; ext i
    have hxi := congr_fun (hx.eq_add_integral ht) i
    simp only [errorVec_apply, Pi.add_apply] at hxi ⊢
    have hproj := ContinuousLinearMap.intervalIntegral_comp_comm
      (ContinuousLinearMap.proj (R := ℝ) i) (hx.intervalIntegrable ht)
    change (∫ s in (0 : ℝ)..t, perturbedDbmcVecField G (wPert s) S η (x s) i) =
      (∫ s in (0 : ℝ)..t, perturbedDbmcVecField G (wPert s) S η (x s)) i at hproj
    rw [← hproj] at hxi
    linarith

/-- The origin `(e, u) = (0, 0)` is an equilibrium of `perturbedErrorVecField` under
`IsDBMCGraph` (line 733, $F(0, 0) = 0$). -/
@[simp, grind =]
theorem perturbedErrorVecField_zero [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : V → V → ℝ} {S : Set V} [DecidablePred (· ∈ S)] (hG : IsDBMCGraph G w S) (η : ℝ) :
    perturbedErrorVecField G w S η 0 0 = 0 := by
  ext i; by_cases hi : i ∈ S <;> simp [hi, dbmcNeighborMin_sourceDist_eq hG]

/-- Joint Lipschitz bound for `perturbedErrorVecField G w S η` in `(e, u)`. -/
theorem norm_perturbedErrorVecField_sub_norm_le [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V → V → ℝ) (S : Set V) [DecidablePred (· ∈ S)] (η : ℝ)
    (e₁ e₂ : V → ℝ) (u₁ u₂ : G.Dart → ℝ) :
    ‖perturbedErrorVecField G w S η e₁ u₁ - perturbedErrorVecField G w S η e₂ u₂‖ ≤
      2 * |η| * ‖e₁ - e₂‖ + |η| * ‖u₁ - u₂‖ := by
  refine norm_errorField_sub_norm_le G w S η (fun e j ↦ sourceDist G w S j + e j)
    (fun a b ↦ (pi_norm_le_iff_of_nonneg (norm_nonneg (a - b))).mpr fun j ↦ by
      simpa [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (a - b) j)
    e₁ e₂ u₁ u₂

/-- Global `2 * |η|`-Lipschitz continuity of `perturbedErrorVecField G w S η · u` in `e` for every
fixed input `u : G.Dart → ℝ` (line 735). -/
theorem norm_perturbedErrorVecField_sub_le [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V → V → ℝ) (S : Set V) [DecidablePred (· ∈ S)]
    (η : ℝ) (e₁ e₂ : V → ℝ) (u : G.Dart → ℝ) :
    ‖perturbedErrorVecField G w S η e₁ u - perturbedErrorVecField G w S η e₂ u‖ ≤
      2 * |η| * ‖e₁ - e₂‖ := by
  simpa using norm_perturbedErrorVecField_sub_norm_le G w S η e₁ e₂ u u

/-- `LipschitzWith` formulation of global `2 * |η|`-Lipschitz continuity of
`perturbedErrorVecField G w S η · u`. -/
theorem perturbedErrorVecField_lipschitz [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V → V → ℝ) (S : Set V) [DecidablePred (· ∈ S)]
    (η : ℝ) (u : G.Dart → ℝ) :
    LipschitzWith ⟨2 * |η|, by positivity⟩ (fun e ↦ perturbedErrorVecField G w S η e u) :=
  LipschitzWith.of_dist_le_mul fun e₁ e₂ ↦ by
    rw [dist_eq_norm]
    exact norm_perturbedErrorVecField_sub_le G w S η e₁ e₂ u

/-- Uniform zero-state growth bound for `perturbedErrorVecField G w S η 0 u`. -/
theorem norm_perturbedErrorVecField_zero_le [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V → V → ℝ) (S : Set V) [DecidablePred (· ∈ S)]
    (η : ℝ) (u : G.Dart → ℝ) :
    ‖perturbedErrorVecField G w S η 0 u‖ ≤
      ‖perturbedErrorVecField G w S η 0 0‖ + |η| * ‖u‖ :=
  norm_zero_le_of_joint_lip (perturbedErrorVecField G w S η) (fun v ↦ by
    simpa using norm_perturbedErrorVecField_sub_norm_le G w S η 0 0 v 0) u

theorem norm_perturbedErrorVecField_zero_le_of_isDBMCGraph [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {w : V → V → ℝ} {S : Set V} [DecidablePred (· ∈ S)]
    (hG : IsDBMCGraph G w S) (η : ℝ) (u : G.Dart → ℝ) :
    ‖perturbedErrorVecField G w S η 0 u‖ ≤ |η| * ‖u‖ := by
  simpa [perturbedErrorVecField_zero hG η] using norm_perturbedErrorVecField_zero_le G w S η u

/-- Joint continuity of `(e, u) ↦ perturbedErrorVecField G w S η e u` on
`(V → ℝ) × (G.Dart → ℝ)` (line 735). -/
theorem continuous_perturbedErrorVecField [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V → V → ℝ) (S : Set V) [DecidablePred (· ∈ S)] (η : ℝ) :
    Continuous (fun p : (V → ℝ) × (G.Dart → ℝ) ↦ perturbedErrorVecField G w S η p.1 p.2) :=
  continuous_of_joint_lip (perturbedErrorVecField G w S η) η
    (norm_perturbedErrorVecField_sub_norm_le G w S η)

/-- Measurability of `s ↦ perturbedErrorVecField G w S η (f s) (u s)` on `Set.uIoc a b` for any
continuous trajectory `f` on `[0, ∞)` and `IsLInfInput` input `u`. -/
theorem aestronglyMeasurable_perturbedErrorVecField [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V → V → ℝ) (S : Set V) [DecidablePred (· ∈ S)] (η : ℝ)
    {f : ℝ → V → ℝ} (hf : ContinuousOn f (Set.Ici 0)) {u : ℝ → G.Dart → ℝ} (hu : IsLInfInput u)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    MeasureTheory.AEStronglyMeasurable (fun s ↦ perturbedErrorVecField G w S η (f s) (u s))
      (MeasureTheory.volume.restrict (Set.uIoc a b)) :=
  aestronglyMeasurable_comp₂_uIoc (continuous_perturbedErrorVecField G w S η) hf hu ha hab

/-- Global forward completeness (Carathéodory existence and uniqueness on `[0, ∞)`) of
`perturbedErrorVecField G w S η` for every initial error `e₀ : V → ℝ` and every bounded
measurable input `u` satisfying `IsLInfInput u` (first clause of Definition 4). -/
theorem forwardComplete_perturbedErrorVecField [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V → V → ℝ) (S : Set V) [DecidablePred (· ∈ S)] (η : ℝ)
    (e₀ : V → ℝ) {u : ℝ → G.Dart → ℝ} (hu : IsLInfInput u) :
    (∃ e : ℝ → V → ℝ, IsCaratheodorySol (perturbedErrorVecField G w S η) u e₀ e) ∧
    (∀ e₁ e₂ : ℝ → V → ℝ,
      IsCaratheodorySol (perturbedErrorVecField G w S η) u e₀ e₁ →
      IsCaratheodorySol (perturbedErrorVecField G w S η) u e₀ e₂ →
      Set.EqOn e₁ e₂ (Set.Ici 0)) :=
  forwardComplete_of_lip_zero_meas (perturbedErrorVecField G w S η) η
    (norm_perturbedErrorVecField_sub_le G w S η)
    (norm_perturbedErrorVecField_zero_le G w S η)
    (continuous_perturbedErrorVecField G w S η) e₀ hu

/-- Every classical `HasDerivWithinAt` solution to `perturbedErrorVecField` driven by an
`IsLInfInput` perturbation `u` is a Carathéodory solution. -/
theorem isCaratheodorySol_perturbedError_of_hasDerivWithinAt [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V → V → ℝ) (S : Set V) [DecidablePred (· ∈ S)] (η : ℝ)
    {u : ℝ → G.Dart → ℝ} (hu : IsLInfInput u) {e : ℝ → V → ℝ}
    (he : ∀ t ≥ 0, HasDerivWithinAt e (perturbedErrorVecField G w S η (e t) (u t)) (Set.Ici 0) t) :
    IsCaratheodorySol (perturbedErrorVecField G w S η) u (e 0) e :=
  isCaratheodorySol_of_lip_zero_hasDerivWithinAt η (norm_perturbedErrorVecField_sub_le G w S η)
    (norm_perturbedErrorVecField_zero_le G w S η) (continuous_perturbedErrorVecField G w S η) hu he

/-- Global existence and classical differentiability on `ℝ` of `ODE.nonautFlowGlobal` for the
perturbed error dynamics driven by any continuous input `u : ℝ → G.Dart → ℝ`. -/
theorem hasDerivAt_perturbedError_nonautFlowGlobal [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V → V → ℝ) (S : Set V) [DecidablePred (· ∈ S)] (η : ℝ)
    {u : ℝ → G.Dart → ℝ} (hu : Continuous u) (e₀ : V → ℝ) (t : ℝ) :
    HasDerivAt
      (ODE.nonautFlowGlobal (fun s e ↦ perturbedErrorVecField G w S η e (u s)) 0 e₀)
      (perturbedErrorVecField G w S η
        (ODE.nonautFlowGlobal (fun s e ↦ perturbedErrorVecField G w S η e (u s)) 0 e₀ t)
        (u t)) t := by
  have hcont : Continuous (Function.uncurry
      (fun s (e : V → ℝ) ↦ perturbedErrorVecField G w S η e (u s))) :=
    (continuous_perturbedErrorVecField G w S η).comp
      (continuous_snd.prodMk (hu.comp continuous_fst))
  exact ODE.hasDerivAt_nonautFlowGlobal hcont
    (fun s e₁ e₂ ↦ norm_perturbedErrorVecField_sub_le G w S η e₁ e₂ (u s)) 0 e₀ t

/-- Global uniqueness on `Set.Ici 0` of any classical solution `e` to the perturbed error dynamics
driven by a continuous input `u : ℝ → G.Dart → ℝ`. -/
theorem eq_perturbedError_nonautFlowGlobal_of_hasDerivWithinAt_Ici [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → V → ℝ) (S : Set V)
    [DecidablePred (· ∈ S)] (η : ℝ) {u : ℝ → G.Dart → ℝ} (hu : Continuous u)
    {e₀ : V → ℝ} {e : ℝ → V → ℝ} (he₀ : e 0 = e₀)
    (he_deriv : ∀ t ≥ 0,
      HasDerivWithinAt e (perturbedErrorVecField G w S η (e t) (u t)) (Set.Ici 0) t)
    {t : ℝ} (ht : 0 ≤ t) :
    e t = ODE.nonautFlowGlobal (fun s y ↦ perturbedErrorVecField G w S η y (u s)) 0 e₀ t := by
  have hcont_un : Continuous (Function.uncurry
      (fun s (y : V → ℝ) ↦ perturbedErrorVecField G w S η y (u s))) :=
    (continuous_perturbedErrorVecField G w S η).comp
      (continuous_snd.prodMk (hu.comp continuous_fst))
  have he_cont : ContinuousOn e (Set.Ici 0) := fun s hs ↦ (he_deriv s hs).continuousWithinAt
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) t := ⟨le_rfl, ht⟩
  have ht_mem : t ∈ Set.Icc (0 : ℝ) t := ⟨ht, le_rfl⟩
  exact (ODE.eq_nonautFlow_of_hasDerivWithinAt (a := 0) (b := t) (K := 2 * |η|) h0_mem
    hcont_un.continuousOn (fun s _ y₁ y₂ ↦ norm_perturbedErrorVecField_sub_le G w S η y₁ y₂ (u s))
    (he_cont.mono Set.Icc_subset_Ici_self) he₀
    (fun s hs ↦ (he_deriv s hs.1).mono Set.Icc_subset_Ici_self) ht_mem).trans
    (ODE.nonautFlowGlobal_eq_nonautFlow (a := 0) (b := t) (K := 2 * |η|) h0_mem ht_mem
      hcont_un.continuousOn
      (fun s _ y₁ y₂ ↦ norm_perturbedErrorVecField_sub_le G w S η y₁ y₂ (u s)) e₀).symm

end ErrorDynamicsReformulation

section AbsoluteValueProtocol

variable {V : Type*}

/-- Absolute-value neighbor DBMC vector field Eq. (43):
$\dot{x}_i = 0$ for $i \in S$ and
$\dot{x}_i = -\eta (x_i - \min_{j \in \mathcal{N}(i)} \{|x_j| + w_{ij}(t)\})$ for $i \notin S$. -/
def absDbmcVecField [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (wPert : V → V → ℝ) (S : Set V) [DecidablePred (· ∈ S)] (η : ℝ) (x : V → ℝ) (i : V) : ℝ :=
  if i ∈ S then 0 else -η * (x i - dbmcNeighborMin G wPert (fun j ↦ |x j|) i)

@[simp, grind =] lemma absDbmcVecField_of_mem [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (wPert : V → V → ℝ) (S : Set V) [DecidablePred (· ∈ S)] (η : ℝ) (x : V → ℝ)
    {i : V} (hi : i ∈ S) :
    absDbmcVecField G wPert S η x i = 0 := by simp [absDbmcVecField, hi]

@[simp, grind =] lemma absDbmcVecField_of_notMem [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (wPert : V → V → ℝ) (S : Set V) [DecidablePred (· ∈ S)] (η : ℝ)
    (x : V → ℝ) {i : V} (hi : i ∉ S) :
    absDbmcVecField G wPert S η x i = -η * (x i - dbmcNeighborMin G wPert (fun j ↦ |x j|) i) := by
  simp [absDbmcVecField, hi]

/-- Global `2 * |η|`-Lipschitz bound in the `ℓ_∞` norm for `absDbmcVecField G wPert S η`. -/
theorem norm_absDbmcVecField_sub_le [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (wPert : V → V → ℝ) (S : Set V) [DecidablePred (· ∈ S)]
    (η : ℝ) (x y : V → ℝ) :
    ‖absDbmcVecField G wPert S η x - absDbmcVecField G wPert S η y‖ ≤ 2 * |η| * ‖x - y‖ :=
  norm_dbmcField_sub_le G wPert S η (fun z j ↦ |z j|)
    (fun a b ↦ (pi_norm_le_iff_of_nonneg (norm_nonneg (a - b))).mpr fun j ↦ by
      rw [Pi.sub_apply, Real.norm_eq_abs]
      exact (abs_abs_sub_abs_le_abs_sub (a j) (b j)).trans
        (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (a - b) j)) x y

/-- Whenever every state component is nonnegative (`∀ j, 0 ≤ x j`), `absDbmcVecField` coincides
identically with `perturbedDbmcVecField` (Remark 6). -/
theorem absDbmcVecField_eq_perturbedDbmcVecField_of_nonneg [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (wPert : V → V → ℝ) (S : Set V) [DecidablePred (· ∈ S)]
    (η : ℝ) {x : V → ℝ} (hx : ∀ j : V, 0 ≤ x j) :
    absDbmcVecField G wPert S η x = perturbedDbmcVecField G wPert S η x := by
  ext i
  have habs : (fun j ↦ |x j|) = x := by ext j; exact abs_of_nonneg (hx j)
  by_cases hi : i ∈ S <;> simp [hi, habs]

/-- Error-coordinate reformulation of the absolute-value neighbor DBMC vector field Eq. (43)
driven by directed-edge perturbations `u : G.Dart → ℝ`. -/
noncomputable def absErrorVecField [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → V → ℝ) (S : Set V) [DecidablePred (· ∈ S)] (η : ℝ)
    (e : V → ℝ) (u : G.Dart → ℝ) (i : V) : ℝ :=
  if i ∈ S then 0
  else -η * (sourceDist G w S i + e i -
    dbmcNeighborMin G (deviatedWeight G w u) (fun j ↦ |sourceDist G w S j + e j|) i)

@[simp, grind =] lemma absErrorVecField_of_mem [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V → V → ℝ) (S : Set V) [DecidablePred (· ∈ S)] (η : ℝ)
    (e : V → ℝ) (u : G.Dart → ℝ) {i : V} (hi : i ∈ S) :
    absErrorVecField G w S η e u i = 0 := by simp [absErrorVecField, hi]

@[simp, grind =] lemma absErrorVecField_of_notMem [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V → V → ℝ) (S : Set V) [DecidablePred (· ∈ S)] (η : ℝ)
    (e : V → ℝ) (u : G.Dart → ℝ) {i : V} (hi : i ∉ S) :
    absErrorVecField G w S η e u i =
      -η * (sourceDist G w S i + e i -
        dbmcNeighborMin G (deviatedWeight G w u) (fun j ↦ |sourceDist G w S j + e j|) i) := by
  simp [absErrorVecField, hi]

theorem absErrorVecField_eq_absDbmcVecField [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w wPert : V → V → ℝ) (S : Set V) [DecidablePred (· ∈ S)]
    (η : ℝ) (x : V → ℝ) :
    absErrorVecField G w S η (errorVec G w S x) (edgeWeightDeviation G w wPert) =
      absDbmcVecField G wPert S η x := by
  ext i
  by_cases hi : i ∈ S <;>
    simp [hi, errorVec_apply, dbmcNeighborMin_deviatedWeight_edgeWeightDeviation]

theorem absErrorVecField_eq_perturbedErrorVecField_of_nonneg [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V → V → ℝ) (S : Set V) [DecidablePred (· ∈ S)] (η : ℝ)
    {e : V → ℝ} (he : ∀ j : V, 0 ≤ sourceDist G w S j + e j) (u : G.Dart → ℝ) :
    absErrorVecField G w S η e u = perturbedErrorVecField G w S η e u := by
  ext i
  have habs : (fun j ↦ |sourceDist G w S j + e j|) = fun j ↦ sourceDist G w S j + e j := by
    ext j; exact abs_of_nonneg (he j)
  by_cases hi : i ∈ S <;> simp [hi, habs]

@[simp, grind =]
theorem absErrorVecField_zero [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : V → V → ℝ} {S : Set V} [DecidablePred (· ∈ S)] (hG : IsDBMCGraph G w S) (η : ℝ) :
    absErrorVecField G w S η 0 0 = 0 := by
  rw [absErrorVecField_eq_perturbedErrorVecField_of_nonneg G w S η
    (fun j ↦ by simpa using sourceDist_nonneg hG j) 0, perturbedErrorVecField_zero hG η]

/-- Joint Lipschitz bound for `absErrorVecField G w S η` in `(e, u)`. -/
theorem norm_absErrorVecField_sub_norm_le [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V → V → ℝ) (S : Set V) [DecidablePred (· ∈ S)] (η : ℝ)
    (e₁ e₂ : V → ℝ) (u₁ u₂ : G.Dart → ℝ) :
    ‖absErrorVecField G w S η e₁ u₁ - absErrorVecField G w S η e₂ u₂‖ ≤
      2 * |η| * ‖e₁ - e₂‖ + |η| * ‖u₁ - u₂‖ := by
  refine norm_errorField_sub_norm_le G w S η (fun e j ↦ |sourceDist G w S j + e j|)
    (fun a b ↦ (pi_norm_le_iff_of_nonneg (norm_nonneg (a - b))).mpr fun j ↦ by
      rw [Pi.sub_apply, Real.norm_eq_abs]
      calc |(|sourceDist G w S j + a j| - |sourceDist G w S j + b j|)|
          ≤ |(sourceDist G w S j + a j) - (sourceDist G w S j + b j)| :=
            abs_abs_sub_abs_le_abs_sub _ _
        _ = |a j - b j| := by ring_nf
        _ ≤ ‖a - b‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm (a - b) j)
    e₁ e₂ u₁ u₂

/-- Global `2 * |η|`-Lipschitz continuity of `absErrorVecField G w S η · u` in `e`. -/
theorem norm_absErrorVecField_sub_le [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → V → ℝ) (S : Set V) [DecidablePred (· ∈ S)] (η : ℝ)
    (e₁ e₂ : V → ℝ) (u : G.Dart → ℝ) :
    ‖absErrorVecField G w S η e₁ u - absErrorVecField G w S η e₂ u‖ ≤ 2 * |η| * ‖e₁ - e₂‖ := by
  simpa using norm_absErrorVecField_sub_norm_le G w S η e₁ e₂ u u

/-- `LipschitzWith` formulation of global `2 * |η|`-Lipschitz continuity of
`absErrorVecField G w S η · u`. -/
theorem absErrorVecField_lipschitz [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → V → ℝ) (S : Set V) [DecidablePred (· ∈ S)] (η : ℝ) (u : G.Dart → ℝ) :
    LipschitzWith ⟨2 * |η|, by positivity⟩ (fun e ↦ absErrorVecField G w S η e u) :=
  LipschitzWith.of_dist_le_mul fun e₁ e₂ ↦ by
    rw [dist_eq_norm]
    exact norm_absErrorVecField_sub_le G w S η e₁ e₂ u

/-- Uniform zero-state growth bound for `absErrorVecField G w S η 0 u`. -/
theorem norm_absErrorVecField_zero_le [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → V → ℝ) (S : Set V) [DecidablePred (· ∈ S)] (η : ℝ) (u : G.Dart → ℝ) :
    ‖absErrorVecField G w S η 0 u‖ ≤ ‖absErrorVecField G w S η 0 0‖ + |η| * ‖u‖ :=
  norm_zero_le_of_joint_lip (absErrorVecField G w S η) (fun v ↦ by
    simpa using norm_absErrorVecField_sub_norm_le G w S η 0 0 v 0) u

theorem norm_absErrorVecField_zero_le_of_isDBMCGraph [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {w : V → V → ℝ} {S : Set V} [DecidablePred (· ∈ S)]
    (hG : IsDBMCGraph G w S) (η : ℝ) (u : G.Dart → ℝ) :
    ‖absErrorVecField G w S η 0 u‖ ≤ |η| * ‖u‖ := by
  simpa [absErrorVecField_zero hG η] using norm_absErrorVecField_zero_le G w S η u

/-- Joint continuity of `(e, u) ↦ absErrorVecField G w S η e u` on `(V → ℝ) × (G.Dart → ℝ)`. -/
theorem continuous_absErrorVecField [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → V → ℝ) (S : Set V) [DecidablePred (· ∈ S)] (η : ℝ) :
    Continuous (fun p : (V → ℝ) × (G.Dart → ℝ) ↦ absErrorVecField G w S η p.1 p.2) :=
  continuous_of_joint_lip (absErrorVecField G w S η) η
    (norm_absErrorVecField_sub_norm_le G w S η)

/-- Measurability of `s ↦ absErrorVecField G w S η (f s) (u s)` on `Set.uIoc a b` for any
continuous trajectory `f` on `[0, ∞)` and `IsLInfInput` input `u`. -/
theorem aestronglyMeasurable_absErrorVecField [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V → V → ℝ) (S : Set V) [DecidablePred (· ∈ S)] (η : ℝ)
    {f : ℝ → V → ℝ} (hf : ContinuousOn f (Set.Ici 0)) {u : ℝ → G.Dart → ℝ} (hu : IsLInfInput u)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    MeasureTheory.AEStronglyMeasurable (fun s ↦ absErrorVecField G w S η (f s) (u s))
      (MeasureTheory.volume.restrict (Set.uIoc a b)) :=
  aestronglyMeasurable_comp₂_uIoc (continuous_absErrorVecField G w S η) hf hu ha hab

/-- Global forward completeness (Carathéodory existence and uniqueness on `[0, ∞)`) of
`absErrorVecField G w S η` for every initial error `e₀ : V → ℝ` and every bounded measurable
input `u` satisfying `IsLInfInput u`. -/
theorem forwardComplete_absErrorVecField [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → V → ℝ) (S : Set V) [DecidablePred (· ∈ S)] (η : ℝ)
    (e₀ : V → ℝ) {u : ℝ → G.Dart → ℝ} (hu : IsLInfInput u) :
    (∃ e : ℝ → V → ℝ, IsCaratheodorySol (absErrorVecField G w S η) u e₀ e) ∧
    (∀ e₁ e₂ : ℝ → V → ℝ,
      IsCaratheodorySol (absErrorVecField G w S η) u e₀ e₁ →
      IsCaratheodorySol (absErrorVecField G w S η) u e₀ e₂ →
      Set.EqOn e₁ e₂ (Set.Ici 0)) :=
  forwardComplete_of_lip_zero_meas (absErrorVecField G w S η) η
    (norm_absErrorVecField_sub_le G w S η)
    (norm_absErrorVecField_zero_le G w S η)
    (continuous_absErrorVecField G w S η) e₀ hu

/-- Every classical `HasDerivWithinAt` solution to `absErrorVecField` driven by an
`IsLInfInput` perturbation `u` is a Carathéodory solution. -/
theorem isCaratheodorySol_absError_of_hasDerivWithinAt [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V → V → ℝ) (S : Set V) [DecidablePred (· ∈ S)] (η : ℝ)
    {u : ℝ → G.Dart → ℝ} (hu : IsLInfInput u) {e : ℝ → V → ℝ}
    (he : ∀ t ≥ 0, HasDerivWithinAt e (absErrorVecField G w S η (e t) (u t)) (Set.Ici 0) t) :
    IsCaratheodorySol (absErrorVecField G w S η) u (e 0) e :=
  isCaratheodorySol_of_lip_zero_hasDerivWithinAt η (norm_absErrorVecField_sub_le G w S η)
    (norm_absErrorVecField_zero_le G w S η) (continuous_absErrorVecField G w S η) hu he

/-- Under `IsDBMCGraph` and `IsPerturbedEdgeWeight`, the biased neighbor minimum in Eq. (43) is
bounded below by `wMin` at every `t ≥ 0` and every state `x`
(Appendix `\label{eq:abs}`, line 1129). -/
theorem wMin_le_dbmcNeighborMin_abs [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : V → V → ℝ} {S : Set V} (hG : IsDBMCGraph G w S)
    {wMin wMax : ℝ} {wPert : ℝ → V → V → ℝ} (hwPert : IsPerturbedEdgeWeight G wMin wMax wPert)
    {t : ℝ} (ht : 0 ≤ t) (x : V → ℝ) (i : V) :
    wMin ≤ dbmcNeighborMin G (wPert t) (fun j ↦ |x j|) i := by
  obtain ⟨j, hadj, heq⟩ := exists_adj_dbmcNeighborMin_perturbed_eq hG (wPert t) (fun k ↦ |x k|) i
  rw [heq]; linarith [hwPert.le_weight ht hadj, abs_nonneg (x j)]

/-- Along any solution `x` to Eq. (43) on `Set.Ici 0`, every source node `i ∈ S` with `x 0 i = 0`
remains `x t i = 0` for all `t ≥ 0`. -/
theorem eq_zero_of_mem_sources_of_absDbmc [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (wPert : ℝ → V → V → ℝ) (S : Set V) [DecidablePred (· ∈ S)] (η : ℝ) {x : ℝ → V → ℝ}
    (hx : ∀ t ≥ 0, HasDerivWithinAt x (absDbmcVecField G (wPert t) S η (x t)) (Set.Ici 0) t)
    {i : V} (hi : i ∈ S) (hx0 : x 0 i = 0) {t : ℝ} (ht : 0 ≤ t) :
    x t i = 0 := by
  rcases ht.eq_or_lt with rfl | hpos
  · exact hx0
  · let projI : (V → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) i
    have hcoord : ∀ s ≥ 0,
        HasDerivWithinAt (fun r ↦ x r i) (absDbmcVecField G (wPert s) S η (x s) i) (Set.Ici 0) s :=
      fun s hs ↦ (projI.hasFDerivAt).comp_hasDerivWithinAt s (hx s hs)
    have hcont : ContinuousOn (fun s ↦ x s i) (Set.Icc 0 t) :=
      fun s hs ↦ (hcoord s hs.1).continuousWithinAt.mono Set.Icc_subset_Ici_self
    have hderiv : ∀ s ∈ Set.Ioo (0 : ℝ) t, HasDerivAt (fun r ↦ x r i) 0 s := fun s hs ↦ by
      have h1 : HasDerivWithinAt (fun r ↦ x r i) (absDbmcVecField G (wPert s) S η (x s) i)
          (Set.Icc 0 t) s := (hcoord s hs.1.le).mono Set.Icc_subset_Ici_self
      rw [absDbmcVecField_of_mem G (wPert s) S η (x s) hi] at h1
      exact h1.hasDerivAt (Icc_mem_nhds hs.1 hs.2)
    obtain ⟨_, _, hc⟩ :=
      exists_hasDerivAt_eq_slope (fun r ↦ x r i) (fun _ ↦ (0 : ℝ)) hpos hcont hderiv
    rw [hx0, sub_zero, sub_zero, eq_comm, div_eq_zero_iff] at hc
    exact hc.resolve_right hpos.ne'

/-- Exponential lower bound for non-source nodes under the absolute-value protocol Eq. (43)
(Appendix lines 1130–1133): $x_i(t) \ge e^{-\eta t}(x_i(0) - w_{\min}) + w_{\min}$. -/
theorem exp_lower_bound_absDbmc [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : V → V → ℝ} {S : Set V} [DecidablePred (· ∈ S)] (hG : IsDBMCGraph G w S)
    {wMin wMax : ℝ} {wPert : ℝ → V → V → ℝ} (hwPert : IsPerturbedEdgeWeight G wMin wMax wPert)
    {η : ℝ} (hη : 0 < η) {x : ℝ → V → ℝ}
    (hx : ∀ t ≥ 0, HasDerivWithinAt x (absDbmcVecField G (wPert t) S η (x t)) (Set.Ici 0) t)
    {i : V} (hi : i ∉ S) {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-η * t) * (x 0 i - wMin) + wMin ≤ x t i := by
  let projI : (V → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) i
  have hcoord : ∀ s ≥ 0,
      HasDerivWithinAt (fun r ↦ x r i) (absDbmcVecField G (wPert s) S η (x s) i) (Set.Ici 0) s :=
    fun s hs ↦ (projI.hasFDerivAt).comp_hasDerivWithinAt s (hx s hs)
  have hcont0 : ContinuousOn (fun s ↦ x s i) (Set.Ici 0) :=
    fun s hs ↦ (hcoord s hs).continuousWithinAt
  have hcont : ContinuousOn (fun s ↦ -x s i) (Set.Ici 0) := hcont0.neg
  let V' : ℝ → ℝ := fun s ↦ -absDbmcVecField G (wPert s) S η (x s) i
  have hVd : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivWithinAt (fun r ↦ -x r i) (V' s) (Set.Ici s) s :=
    fun s hs ↦ ((hcoord s hs).mono (Set.Ici_subset_Ici.mpr hs)).neg
  have hle : ∀ s ∈ Set.Ici (0 : ℝ), V' s ≤ -η * (-x s i) + (-η * wMin) := fun s hs ↦ by
    have hmin := wMin_le_dbmcNeighborMin_abs hG hwPert hs (x s) i
    have hfield : V' s = η * (x s i - dbmcNeighborMin G (wPert s) (fun j ↦ |x s j|) i) := by
      simp [V', absDbmcVecField_of_notMem G (wPert s) S η (x s) hi]
    rw [hfield]; nlinarith
  have hbound := ODE.le_affine_exp_of_hasDerivWithinAt_le_nonneg hη hcont hVd hle ht
  have hdiv : (-η * wMin) / η = -wMin := by field_simp [hη.ne']
  rw [hdiv] at hbound; linarith

/-- Forward invariance of componentwise nonnegativity under Eq. (43): if `IsNonnegInit (x 0)` and
`x 0 i = 0` on `S`, then `0 ≤ x t i` for all `t ≥ 0` and `i : V` (Appendix line 1134). -/
theorem nonneg_of_absDbmc_of_isNonnegInit [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : V → V → ℝ} {S : Set V} [DecidablePred (· ∈ S)] (hG : IsDBMCGraph G w S)
    {wMin wMax : ℝ} {wPert : ℝ → V → V → ℝ} (hwPert : IsPerturbedEdgeWeight G wMin wMax wPert)
    {η : ℝ} (hη : 0 < η) {x : ℝ → V → ℝ}
    (hx : ∀ t ≥ 0, HasDerivWithinAt x (absDbmcVecField G (wPert t) S η (x t)) (Set.Ici 0) t)
    (hxS : ∀ i ∈ S, x 0 i = 0) (hx₀ : IsNonnegInit (x 0)) {t : ℝ} (ht : 0 ≤ t) (i : V) :
    0 ≤ x t i := by
  by_cases hi : i ∈ S
  · rw [eq_zero_of_mem_sources_of_absDbmc G wPert S η hx hi (hxS i hi) ht]
  · have hlow := exp_lower_bound_absDbmc hG hwPert hη hx hi ht
    have hexp_le : Real.exp (-η * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    nlinarith [Real.exp_pos (-η * t), hx₀ i, hwPert.wMin_pos,
      show Real.exp (-η * t) * (x 0 i - wMin) + wMin =
        Real.exp (-η * t) * x 0 i + wMin * (1 - Real.exp (-η * t)) by ring]

/-- Finite settling time $T_{\mathrm{nonneg}} = \max\{0, \max_{i : x_i(0) < 0}
\frac{1}{\eta}\ln\frac{w_{\min} - x_i(0)}{w_{\min}}\}$ after which all states of Eq. (43) are
nonnegative (Remark 6, Appendix line 1134). -/
noncomputable def absDbmcNonnegTime [Fintype V] (hNe : (Finset.univ : Finset V).Nonempty)
    (wMin η : ℝ) (x₀ : V → ℝ) : ℝ :=
  max 0 (Finset.univ.sup' hNe
    (fun i ↦ if x₀ i < 0 then (1 / η) * Real.log ((wMin - x₀ i) / wMin) else 0))

lemma absDbmcNonnegTime_def [Fintype V] (hNe : (Finset.univ : Finset V).Nonempty)
    (wMin η : ℝ) (x₀ : V → ℝ) :
    absDbmcNonnegTime hNe wMin η x₀ =
      max 0 (Finset.univ.sup' hNe
        (fun i ↦ if x₀ i < 0 then (1 / η) * Real.log ((wMin - x₀ i) / wMin) else 0)) := by rfl

lemma absDbmcNonnegTime_nonneg [Fintype V] (hNe : (Finset.univ : Finset V).Nonempty)
    (wMin η : ℝ) (x₀ : V → ℝ) :
    0 ≤ absDbmcNonnegTime hNe wMin η x₀ := le_max_left _ _

/-- Finite-time componentwise nonnegativity for Eq. (43) from arbitrary initial states with
`x 0 i = 0` on `S`: for all `t ≥ absDbmcNonnegTime _ wMin η (x 0)` and all `i : V`, `0 ≤ x t i`
(Remark 6, Appendix line 1134). -/
theorem nonneg_of_absDbmc_of_ge_nonnegTime [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {w : V → V → ℝ} {S : Set V} [DecidablePred (· ∈ S)] (hG : IsDBMCGraph G w S)
    {wMin wMax : ℝ} {wPert : ℝ → V → V → ℝ} (hwPert : IsPerturbedEdgeWeight G wMin wMax wPert)
    {η : ℝ} (hη : 0 < η) {x : ℝ → V → ℝ}
    (hx : ∀ t ≥ 0, HasDerivWithinAt x (absDbmcVecField G (wPert t) S η (x t)) (Set.Ici 0) t)
    (hxS : ∀ i ∈ S, x 0 i = 0)
    {t : ℝ} (ht : absDbmcNonnegTime (@Finset.univ_nonempty V _ hG.nonempty) wMin η (x 0) ≤ t)
    (i : V) :
    0 ≤ x t i := by
  let hNe : (Finset.univ : Finset V).Nonempty := @Finset.univ_nonempty V _ hG.nonempty
  have ht0 : 0 ≤ t := (absDbmcNonnegTime_nonneg hNe wMin η (x 0)).trans ht
  by_cases hi : i ∈ S
  · rw [eq_zero_of_mem_sources_of_absDbmc G wPert S η hx hi (hxS i hi) ht0]
  · have hlow := exp_lower_bound_absDbmc hG hwPert hη hx hi ht0
    by_cases hneg : x 0 i < 0
    · have hw : 0 < wMin := hwPert.wMin_pos
      have hnum : 0 < wMin - x 0 i := by linarith
      have ht_ge : (1 / η) * Real.log ((wMin - x 0 i) / wMin) ≤ t := by
        have h1 := Finset.le_sup' (s := Finset.univ)
          (f := fun j ↦ if x 0 j < 0 then (1 / η) * Real.log ((wMin - x 0 j) / wMin) else 0)
          (Finset.mem_univ i)
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hneg h)] at h1
        exact (h1.trans (le_max_right _ _)).trans ht
      have hlog_le : Real.log ((wMin - x 0 i) / wMin) ≤ η * t := by
        have hmul := mul_le_mul_of_nonneg_left ht_ge hη.le
        rwa [← mul_assoc, mul_one_div_cancel hη.ne', one_mul] at hmul
      have hexp_le : Real.exp (-η * t) ≤ wMin / (wMin - x 0 i) := by
        calc Real.exp (-η * t) ≤ Real.exp (-Real.log ((wMin - x 0 i) / wMin)) :=
              Real.exp_le_exp.mpr (by linarith)
          _ = (Real.exp (Real.log ((wMin - x 0 i) / wMin)))⁻¹ :=
              Real.exp_neg (Real.log ((wMin - x 0 i) / wMin))
          _ = wMin / (wMin - x 0 i) := by rw [Real.exp_log (by positivity), inv_div]
      have hmul2 : Real.exp (-η * t) * (wMin - x 0 i) ≤ wMin :=
        (mul_le_mul_of_nonneg_right hexp_le hnum.le).trans_eq (div_mul_cancel₀ wMin hnum.ne')
      linarith [show Real.exp (-η * t) * (x 0 i - wMin) =
        -(Real.exp (-η * t) * (wMin - x 0 i)) by ring]
    · push Not at hneg
      have hexp_le : Real.exp (-η * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      nlinarith [Real.exp_pos (-η * t), hwPert.wMin_pos,
        show Real.exp (-η * t) * (x 0 i - wMin) + wMin =
          Real.exp (-η * t) * x 0 i + wMin * (1 - Real.exp (-η * t)) by ring]

/-- For all `t ≥ absDbmcNonnegTime _ wMin η (x 0)`, the absolute-value vector field Eq. (43)
reduces identically to the perturbed DBMC vector field Eq. (34) (Remark 6). -/
theorem absDbmcVecField_eq_perturbedDbmcVecField_of_ge_nonnegTime [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {w : V → V → ℝ} {S : Set V}
    [DecidablePred (· ∈ S)] (hG : IsDBMCGraph G w S)
    {wMin wMax : ℝ} {wPert : ℝ → V → V → ℝ} (hwPert : IsPerturbedEdgeWeight G wMin wMax wPert)
    {η : ℝ} (hη : 0 < η) {x : ℝ → V → ℝ}
    (hx : ∀ t ≥ 0, HasDerivWithinAt x (absDbmcVecField G (wPert t) S η (x t)) (Set.Ici 0) t)
    (hxS : ∀ i ∈ S, x 0 i = 0)
    {t : ℝ} (ht : absDbmcNonnegTime (@Finset.univ_nonempty V _ hG.nonempty) wMin η (x 0) ≤ t) :
    absDbmcVecField G (wPert t) S η (x t) = perturbedDbmcVecField G (wPert t) S η (x t) :=
  absDbmcVecField_eq_perturbedDbmcVecField_of_nonneg G (wPert t) S η
    (nonneg_of_absDbmc_of_ge_nonnegTime hG hwPert hη hx hxS ht)

end AbsoluteValueProtocol

section ExpISSAndLyapunovDefinitions

/-- Domain-restricted exponential input-to-state stability (expISS) of Carathéodory solutions
for $\dot{e} = F(e, u)$ on `Dom` with bounded measurable inputs `IsLInfInput u`
(Definition 4, Eq. (40)). -/
def IsExpISSOn {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] (F : E → U → E) (Dom : Set E) : Prop :=
  (∀ e₀ ∈ Dom, ∀ u : ℝ → U, IsLInfInput u →
    (∃ e : ℝ → E, IsCaratheodorySol F u e₀ e) ∧
    (∀ e₁ e₂ : ℝ → E, IsCaratheodorySol F u e₀ e₁ → IsCaratheodorySol F u e₀ e₂ →
      Set.EqOn e₁ e₂ (Set.Ici 0))) ∧
  ∃ c > 0, ∃ p > 0, ∃ lamU : ℝ → ℝ, ODE.IsClassK lamU ∧
    ∀ e₀ ∈ Dom, ∀ u : ℝ → U, IsLInfInput u →
      ∀ e : ℝ → E, IsCaratheodorySol F u e₀ e → (∀ t ≥ 0, e t ∈ Dom) →
        ∀ t ≥ 0, ‖e t‖ ≤ c * Real.exp (-p * t) * ‖e₀‖ + lamU (inputSupNorm u)

@[grind =]
lemma isExpISSOn_iff {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] (F : E → U → E) (Dom : Set E) :
    IsExpISSOn F Dom ↔
      (∀ e₀ ∈ Dom, ∀ u : ℝ → U, IsLInfInput u →
        (∃ e : ℝ → E, IsCaratheodorySol F u e₀ e) ∧
        (∀ e₁ e₂ : ℝ → E, IsCaratheodorySol F u e₀ e₁ → IsCaratheodorySol F u e₀ e₂ →
          Set.EqOn e₁ e₂ (Set.Ici 0))) ∧
      ∃ c > 0, ∃ p > 0, ∃ lamU : ℝ → ℝ, ODE.IsClassK lamU ∧
        ∀ e₀ ∈ Dom, ∀ u : ℝ → U, IsLInfInput u →
          ∀ e : ℝ → E, IsCaratheodorySol F u e₀ e → (∀ t ≥ 0, e t ∈ Dom) →
            ∀ t ≥ 0, ‖e t‖ ≤ c * Real.exp (-p * t) * ‖e₀‖ + lamU (inputSupNorm u) := by
  exact Iff.rfl

/-- Global exponential input-to-state stability (expISS) of $\dot{e} = F(e, u)$ for all
initial states `e₀` and all bounded measurable inputs `u ∈ ℓ^∞` (`IsLInfInput u`)
(Definition 4, Eq. (40)). -/
def IsGloballyExpISS {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] (F : E → U → E) : Prop :=
  (∀ e₀ : E, ∀ u : ℝ → U, IsLInfInput u →
    (∃ e : ℝ → E, IsCaratheodorySol F u e₀ e) ∧
    (∀ e₁ e₂ : ℝ → E, IsCaratheodorySol F u e₀ e₁ → IsCaratheodorySol F u e₀ e₂ →
      Set.EqOn e₁ e₂ (Set.Ici 0))) ∧
  ∃ c > 0, ∃ p > 0, ∃ lamU : ℝ → ℝ, ODE.IsClassK lamU ∧
    ∀ e₀ : E, ∀ u : ℝ → U, IsLInfInput u →
      ∀ e : ℝ → E, IsCaratheodorySol F u e₀ e →
        ∀ t ≥ 0, ‖e t‖ ≤ c * Real.exp (-p * t) * ‖e₀‖ + lamU (inputSupNorm u)

@[grind =]
lemma isGloballyExpISS_iff {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] (F : E → U → E) :
    IsGloballyExpISS F ↔
      (∀ e₀ : E, ∀ u : ℝ → U, IsLInfInput u →
        (∃ e : ℝ → E, IsCaratheodorySol F u e₀ e) ∧
        (∀ e₁ e₂ : ℝ → E, IsCaratheodorySol F u e₀ e₁ → IsCaratheodorySol F u e₀ e₂ →
          Set.EqOn e₁ e₂ (Set.Ici 0))) ∧
      ∃ c > 0, ∃ p > 0, ∃ lamU : ℝ → ℝ, ODE.IsClassK lamU ∧
        ∀ e₀ : E, ∀ u : ℝ → U, IsLInfInput u →
          ∀ e : ℝ → E, IsCaratheodorySol F u e₀ e →
            ∀ t ≥ 0, ‖e t‖ ≤ c * Real.exp (-p * t) * ‖e₀‖ + lamU (inputSupNorm u) := by
  exact Iff.rfl

theorem isExpISSOn_univ_iff {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] (F : E → U → E) :
    IsExpISSOn F Set.univ ↔ IsGloballyExpISS F := by
  simp [IsExpISSOn, IsGloballyExpISS]

/-- Implication-form exponential ISS Lyapunov function in the Clarke generalized gradient sense
on domain `Dom` (Definition 5, Eqs. (41)–(42)). -/
def IsExpISSLyapunovClarke {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] (F : E → U → E) (Dom : Set E) (Vlyap : E → ℝ) : Prop :=
  Continuous Vlyap ∧ (∀ x : E, 0 ≤ Vlyap x) ∧
    ∃ underlineOmega > 0, ∃ barOmega > 0, ∃ b > (0 : ℝ), ∃ kappa > 0, ∃ chi : ℝ → ℝ,
      ODE.IsClassKInf chi ∧
      (∀ x ∈ Dom, underlineOmega * ‖x‖ ^ b ≤ Vlyap x ∧ Vlyap x ≤ barOmega * ‖x‖ ^ b) ∧
      (∀ x ∈ Dom, ∀ u : ℝ → U, IsLInfInput u → ∀ t ≥ 0,
        chi (inputSupNorm u) ≤ Vlyap x →
        ∀ φ : E →L[ℝ] ℝ,
          φ ∈ convexHull ℝ {ψ : E →L[ℝ] ℝ |
            ∃ seq : ℕ → E,
              (∀ k : ℕ, DifferentiableAt ℝ Vlyap (seq k)) ∧
              Filter.Tendsto seq Filter.atTop (nhds x) ∧
              Filter.Tendsto (fun k ↦ fderiv ℝ Vlyap (seq k)) Filter.atTop (nhds ψ)} →
          φ (F x (u t)) ≤ -kappa * Vlyap x)

@[grind =]
lemma isExpISSLyapunovClarke_iff {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] (F : E → U → E) (Dom : Set E) (Vlyap : E → ℝ) :
    IsExpISSLyapunovClarke F Dom Vlyap ↔
      Continuous Vlyap ∧ (∀ x : E, 0 ≤ Vlyap x) ∧
        ∃ underlineOmega > 0, ∃ barOmega > 0, ∃ b > (0 : ℝ), ∃ kappa > 0, ∃ chi : ℝ → ℝ,
          ODE.IsClassKInf chi ∧
          (∀ x ∈ Dom, underlineOmega * ‖x‖ ^ b ≤ Vlyap x ∧ Vlyap x ≤ barOmega * ‖x‖ ^ b) ∧
          (∀ x ∈ Dom, ∀ u : ℝ → U, IsLInfInput u → ∀ t ≥ 0,
            chi (inputSupNorm u) ≤ Vlyap x →
            ∀ φ : E →L[ℝ] ℝ,
              φ ∈ convexHull ℝ {ψ : E →L[ℝ] ℝ |
                ∃ seq : ℕ → E,
                  (∀ k : ℕ, DifferentiableAt ℝ Vlyap (seq k)) ∧
                  Filter.Tendsto seq Filter.atTop (nhds x) ∧
                  Filter.Tendsto (fun k ↦ fderiv ℝ Vlyap (seq k)) Filter.atTop (nhds ψ)} →
              φ (F x (u t)) ≤ -kappa * Vlyap x) := by
  exact Iff.rfl

/-- Pointwise-input characterization of `IsExpISSLyapunovClarke`, equivalent to the `IsLInfInput`
trajectory formulation via constant inputs and monotonicity of `chi`. -/
theorem isExpISSLyapunovClarke_iff_pointwise {E U : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup U] (F : E → U → E) (Dom : Set E)
    (Vlyap : E → ℝ) :
    IsExpISSLyapunovClarke F Dom Vlyap ↔
      Continuous Vlyap ∧ (∀ x : E, 0 ≤ Vlyap x) ∧
        ∃ underlineOmega > 0, ∃ barOmega > 0, ∃ b > (0 : ℝ), ∃ kappa > 0, ∃ chi : ℝ → ℝ,
          ODE.IsClassKInf chi ∧
          (∀ x ∈ Dom, underlineOmega * ‖x‖ ^ b ≤ Vlyap x ∧ Vlyap x ≤ barOmega * ‖x‖ ^ b) ∧
          (∀ x ∈ Dom, ∀ u₀ : U, chi ‖u₀‖ ≤ Vlyap x →
            ∀ φ : E →L[ℝ] ℝ,
              φ ∈ convexHull ℝ {ψ : E →L[ℝ] ℝ |
                ∃ seq : ℕ → E,
                  (∀ k : ℕ, DifferentiableAt ℝ Vlyap (seq k)) ∧
                  Filter.Tendsto seq Filter.atTop (nhds x) ∧
                  Filter.Tendsto (fun k ↦ fderiv ℝ Vlyap (seq k)) Filter.atTop (nhds ψ)} →
              φ (F x u₀) ≤ -kappa * Vlyap x) := by
  constructor
  · rintro ⟨hC, hnn, uO, huO, bO, hbO, b, hb, k, hk, chi, hchi, hrad, himp⟩
    refine ⟨hC, hnn, uO, huO, bO, hbO, b, hb, k, hk, chi, hchi, hrad, fun x hx u₀ hle φ hφ ↦ ?_⟩
    have hle' : chi (inputSupNorm (fun _ : ℝ ↦ u₀)) ≤ Vlyap x := by rwa [inputSupNorm_const]
    exact himp x hx (fun _ ↦ u₀) (IsLInfInput.const u₀) 0 le_rfl hle' φ hφ
  · rintro ⟨hC, hnn, uO, huO, bO, hbO, b, hb, k, hk, chi, hchi, hrad, himp⟩
    refine ⟨hC, hnn, uO, huO, bO, hbO, b, hb, k, hk, chi, hchi, hrad,
      fun x hx u hu t ht hle φ hφ ↦ ?_⟩
    have hnorm : ‖u t‖ ≤ inputSupNorm u := norm_le_inputSupNorm hu.supNormBoundedInput ht
    have hchi_le : chi ‖u t‖ ≤ chi (inputSupNorm u) :=
      hchi.isClassK.monotoneOn (norm_nonneg _) (inputSupNorm_nonneg hu.supNormBoundedInput) hnorm
    exact himp x hx (u t) (hchi_le.trans hle) φ hφ

/-- Implication-form exponential ISS Lyapunov function in the upper-right Dini derivative sense
along Carathéodory solutions on domain `Dom` (Remark 5). -/
def IsExpISSLyapunovDini {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] (F : E → U → E) (Dom : Set E) (Vlyap : E → ℝ) : Prop :=
  Continuous Vlyap ∧ (∀ x : E, 0 ≤ Vlyap x) ∧
    ∃ underlineOmega > 0, ∃ barOmega > 0, ∃ b > (0 : ℝ), ∃ kappa > 0, ∃ chi : ℝ → ℝ,
      ODE.IsClassKInf chi ∧
      (∀ x ∈ Dom, underlineOmega * ‖x‖ ^ b ≤ Vlyap x ∧ Vlyap x ≤ barOmega * ‖x‖ ^ b) ∧
      (∀ e₀ ∈ Dom, ∀ u : ℝ → U, IsLInfInput u →
        ∀ e : ℝ → E, IsCaratheodorySol F u e₀ e → (∀ t ≥ 0, e t ∈ Dom) →
          ∀ T ≥ 0, ∀ᵐ t ∂MeasureTheory.volume, t ∈ Set.Ioo 0 T →
            chi (inputSupNorm u) ≤ Vlyap (e t) →
              Real.upperRightDini (fun s ↦ Vlyap (e s)) t ≤
                ((-kappa * Vlyap (e t) : ℝ) : EReal))

@[grind =]
lemma isExpISSLyapunovDini_iff {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] (F : E → U → E) (Dom : Set E) (Vlyap : E → ℝ) :
    IsExpISSLyapunovDini F Dom Vlyap ↔
      Continuous Vlyap ∧ (∀ x : E, 0 ≤ Vlyap x) ∧
        ∃ underlineOmega > 0, ∃ barOmega > 0, ∃ b > (0 : ℝ), ∃ kappa > 0, ∃ chi : ℝ → ℝ,
          ODE.IsClassKInf chi ∧
          (∀ x ∈ Dom, underlineOmega * ‖x‖ ^ b ≤ Vlyap x ∧ Vlyap x ≤ barOmega * ‖x‖ ^ b) ∧
          (∀ e₀ ∈ Dom, ∀ u : ℝ → U, IsLInfInput u →
            ∀ e : ℝ → E, IsCaratheodorySol F u e₀ e → (∀ t ≥ 0, e t ∈ Dom) →
              ∀ T ≥ 0, ∀ᵐ t ∂MeasureTheory.volume, t ∈ Set.Ioo 0 T →
                chi (inputSupNorm u) ≤ Vlyap (e t) →
                  Real.upperRightDini (fun s ↦ Vlyap (e s)) t ≤
                    ((-kappa * Vlyap (e t) : ℝ) : EReal)) := by
  exact Iff.rfl

/-- Remark 5: a dissipative-form decay bound
$\dot{V} \le -\varepsilon V + \gamma(\|u\|_\infty)$ with $\varepsilon > 0$ and
$\gamma \in \mathcal{K}_\infty$ implies the implication-form bound
$V \ge \chi(\|u\|_\infty) \implies \dot{V} \le -\kappa V$ with $\kappa = \varepsilon / 2 > 0$
and $\chi(r) = (2 / \varepsilon)\gamma(r) \in \mathcal{K}_\infty$. -/
theorem dissipative_implies_implication_eISSLyapunov {ε : ℝ} (hε : 0 < ε)
    {γ : ℝ → ℝ} (hγ : ODE.IsClassKInf γ) :
    0 < ε / 2 ∧ ODE.IsClassKInf (fun r ↦ (2 / ε) * γ r) ∧
      ∀ v vDot uNorm : ℝ, vDot ≤ -ε * v + γ uNorm → (2 / ε) * γ uNorm ≤ v →
        vDot ≤ -(ε / 2) * v := by
  refine ⟨half_pos hε, hγ.const_mul (div_pos two_pos hε), fun v vDot uNorm hdiss himp ↦ ?_⟩
  have hmul := mul_le_mul_of_nonneg_left himp (half_pos hε).le
  have hcancel : (ε / 2) * ((2 / ε) * γ uNorm) = γ uNorm := by field_simp [hε.ne']
  linarith

/-- Any forward-complete system admitting a globally Lipschitz Dini implication-form eISS
Lyapunov function on `Dom` satisfies `IsExpISSOn F Dom` for Carathéodory solutions. -/
theorem isExpISSOn_of_isExpISSLyapunovDini_of_lipschitz {E U : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup U] {F : E → U → E} {Dom : Set E}
    {Vlyap : E → ℝ} {K : NNReal}
    (hFC : ∀ e₀ ∈ Dom, ∀ u : ℝ → U, IsLInfInput u →
      (∃ e : ℝ → E, IsCaratheodorySol F u e₀ e) ∧
      (∀ e₁ e₂ : ℝ → E, IsCaratheodorySol F u e₀ e₁ → IsCaratheodorySol F u e₀ e₂ →
        Set.EqOn e₁ e₂ (Set.Ici 0)))
    (hLip : LipschitzWith K Vlyap) (hDini : IsExpISSLyapunovDini F Dom Vlyap) :
    IsExpISSOn F Dom := by
  rcases hDini with
    ⟨hCont, hnn, underlineOmega, huO, barOmega, hbO, b, hb, kappa, hkap, chi, hchi, hrad, hdini⟩
  let q : ℝ := 1 / b
  have hq : 0 < q := one_div_pos.mpr hb
  let c : ℝ := (2 * (barOmega / underlineOmega)) ^ q
  let p : ℝ := kappa / b
  let lamU : ℝ → ℝ := fun r ↦ (2 / underlineOmega) ^ q * (chi r) ^ q
  have hc : 0 < c := Real.rpow_pos_of_pos (by positivity) q
  have hp : 0 < p := div_pos hkap hb
  have hrpowK : ODE.IsClassK (fun r : ℝ ↦ r ^ q) :=
    ⟨continuousOn_id.rpow_const (fun _ _ ↦ Or.inr hq.le), Real.zero_rpow hq.ne',
      fun _ ha _ _ hab ↦ Real.rpow_lt_rpow ha hab hq⟩
  have hlamU : ODE.IsClassK lamU :=
    (hrpowK.comp hchi.isClassK).const_mul (Real.rpow_pos_of_pos (by positivity) q)
  refine ⟨hFC, c, hc, p, hp, lamU, hlamU, fun e₀ he₀ u hu e he heDom t ht ↦ ?_⟩
  let B : ℝ := chi (inputSupNorm u)
  have hB : 0 ≤ B := hchi.isClassK.nonneg (inputSupNorm_nonneg hu.supNormBoundedInput)
  have hV_decay : Vlyap (e t) ≤ Vlyap (e 0) * Real.exp (-kappa * t) + B := by
    refine le_mul_exp_add_of_ac_imp hkap hB (hnn (e 0))
      (hCont.comp_continuousOn he.continuousOn)
      (fun a c ha hac ↦ he.absolutelyContinuousOnInterval_comp_lipschitz hLip ha hac)
      (fun T hT ↦ ?_) t ht
    filter_upwards [he.ae_hasDerivAt_comp_lipschitz hLip hT,
      hdini e₀ he₀ u hu e he heDom T hT] with s hs_deriv hs_dini hs_oo hB_le
    have h_eq : ((deriv (Vlyap ∘ e) s : ℝ) : EReal) = Real.upperRightDini (Vlyap ∘ e) s :=
      (Real.hasDerivWithinAt_Ioi_iff_dini.mp (hs_deriv hs_oo).hasDerivWithinAt).1.symm
    exact EReal.coe_le_coe_iff.mp (h_eq.trans_le (hs_dini hs_oo hB_le))
  have hVt_low := (hrad (e t) (heDom t ht)).1
  have hV0_high := (hrad e₀ he₀).2
  rw [he.init] at hV_decay
  let A : ℝ := (barOmega / underlineOmega) * Real.exp (-kappa * t) * ‖e₀‖ ^ b
  let B' : ℝ := (1 / underlineOmega) * B
  have hA : 0 ≤ A := by positivity
  have hB' : 0 ≤ B' := by positivity
  have hpow_le : ‖e t‖ ^ b ≤ A + B' := by
    have hmul := mul_le_mul_of_nonneg_left
      (hV_decay.trans (add_le_add
        (mul_le_mul_of_nonneg_right hV0_high (Real.exp_pos _).le) le_rfl))
      (one_div_nonneg.mpr huO.le)
    have hL : (1 / underlineOmega) * (underlineOmega * ‖e t‖ ^ b) = ‖e t‖ ^ b := by
      field_simp [huO.ne']
    have hR : (1 / underlineOmega) * (barOmega * ‖e₀‖ ^ b * Real.exp (-kappa * t) + B) =
        A + B' := by dsimp [A, B']; ring
    calc ‖e t‖ ^ b = (1 / underlineOmega) * (underlineOmega * ‖e t‖ ^ b) := hL.symm
      _ ≤ (1 / underlineOmega) * Vlyap (e t) :=
          mul_le_mul_of_nonneg_left hVt_low (one_div_nonneg.mpr huO.le)
      _ ≤ (1 / underlineOmega) * (barOmega * ‖e₀‖ ^ b * Real.exp (-kappa * t) + B) := hmul
      _ = A + B' := hR
  have het_eq : (‖e t‖ ^ b) ^ q = ‖e t‖ := by
    rw [← Real.rpow_mul (norm_nonneg (e t)), mul_one_div_cancel hb.ne', Real.rpow_one]
  have hrpow_step : (A + B') ^ q ≤ 2 ^ q * (A ^ q + B' ^ q) := by
    have hmax_le : A + B' ≤ 2 * max A B' := by linarith [le_max_left A B', le_max_right A B']
    calc (A + B') ^ q ≤ (2 * max A B') ^ q :=
          Real.rpow_le_rpow (add_nonneg hA hB') hmax_le hq.le
      _ = 2 ^ q * (max A B') ^ q := Real.mul_rpow (by positivity) (le_max_of_le_left hA)
      _ ≤ 2 ^ q * (A ^ q + B' ^ q) := by
          gcongr
          rcases le_total A B' with hle | hle
          · rw [max_eq_right hle]; exact le_add_of_nonneg_left (Real.rpow_nonneg hA q)
          · rw [max_eq_left hle]; exact le_add_of_nonneg_right (Real.rpow_nonneg hB' q)
  have hAq : 2 ^ q * A ^ q = c * Real.exp (-p * t) * ‖e₀‖ := by
    have hA_eq : A ^ q = (barOmega / underlineOmega) ^ q *
        ((Real.exp (-kappa * t)) ^ q * (‖e₀‖ ^ b) ^ q) := by
      dsimp [A]
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (Real.exp_pos _).le, mul_assoc]
    have hexpq : (Real.exp (-kappa * t)) ^ q = Real.exp (-p * t) := by
      rw [← Real.exp_mul]; congr 1; dsimp [p, q]; ring
    have he0q : (‖e₀‖ ^ b) ^ q = ‖e₀‖ := by
      rw [← Real.rpow_mul (norm_nonneg e₀), mul_one_div_cancel hb.ne', Real.rpow_one]
    have hc_eq : 2 ^ q * (barOmega / underlineOmega) ^ q = c := by
      dsimp [c]; rw [← Real.mul_rpow (by positivity) (by positivity)]
    rw [hA_eq, hexpq, he0q, ← mul_assoc, ← mul_assoc, hc_eq]
  have hBq : 2 ^ q * B' ^ q = lamU (inputSupNorm u) := by
    dsimp [B', lamU, B]
    rw [Real.mul_rpow (by positivity) hB, ← mul_assoc,
      ← Real.mul_rpow (by positivity) (by positivity),
      show (2 : ℝ) * (1 / underlineOmega) = 2 / underlineOmega by ring]
  calc ‖e t‖ = (‖e t‖ ^ b) ^ q := het_eq.symm
    _ ≤ (A + B') ^ q := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hpow_le hq.le
    _ ≤ 2 ^ q * (A ^ q + B' ^ q) := hrpow_step
    _ = 2 ^ q * A ^ q + 2 ^ q * B' ^ q := by ring
    _ = c * Real.exp (-p * t) * ‖e₀‖ + lamU (inputSupNorm u) := by rw [hAq, hBq]

end ExpISSAndLyapunovDefinitions

end Papers.arxiv_2405_08599
