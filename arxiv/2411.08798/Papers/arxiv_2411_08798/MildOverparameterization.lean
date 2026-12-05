module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Berfin Şimşek, Amire Bendjeddou, Daniel
   Hsu, "Learning Gaussian Multi-Index Models with Gradient Flow: Time Complexity and
   Directional Convergence", arXiv:2411.08798 (v1), https://arxiv.org/abs/2411.08798v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Papers.arxiv_2411_08798.DirectionalConvergence
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import PaperLib.Probability.Distributions.GaussianSign
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Mild Overparameterization for Orthonormal Multi-Index Gradient Flow

Formalizes Section 2.3 ("Mild Overparameterization Works") of
Şimşek–Bendjeddou–Hsu (`arXiv:2411.08798v1`) under standard Lean axioms.

## Main declarations

* `IsCollected`, `IsAbsCollected`: coupon-collecting initialization conditions
  $\langle v_{j'}, w \rangle < \langle v_j, w \rangle$ (`j' ≠ j`) and
  $|\langle v_{j'}, w \rangle| < |\langle v_j, w \rangle|$ (`j' ≠ j`).
* `collectedSet`, `sphereCollectedSet`, `absCollectedSet`, `sphereAbsCollectedSet`,
  `absCollectedNonzeroSet`, `sphereAbsCollectedNonzeroSet`, `posOrthantCollectedSet`,
  `spherePosOrthantCollectedSet`: single-neuron collection events in $E$ and on
  `Metric.sphere (0 : E) 1`.
* `uncollectedAllSet`, `sphereUncollectedAllSet`, `absUncollectedAllSet`,
  `sphereAbsUncollectedAllSet`, `absNonzeroUncollectedAllSet`,
  `sphereAbsNonzeroUncollectedAllSet`: $n$-neuron failure events.
* `uniformSphereMeasure_E`: ambient uniform probability measure on $E$ supported on the unit
  sphere (`(uniformSphereMeasure E).map Subtype.val`).
* `prob_collect_eq_inv_card`, `prob_collect_ambient_eq_inv_card`,
  `prob_absCollect_eq_inv_card`, `prob_absCollect_ambient_eq_inv_card`,
  `prob_absCollect_nonzero_eq_inv_card`, `prob_absCollect_nonzero_ambient_eq_inv_card`:
  the uniform sphere probability of collecting $v_j$ (signed or magnitude-based) equals $1 / k$.
* `prob_collect_posOrthant_eq`, `prob_collect_posOrthant_ambient_eq`: restricting `IsCollected`
  to the positive orthant $\forall j', 0 < \langle v_{j'}, w \rangle$ reduces single-neuron
  probability to $1 / (k \cdot 2^k) < 1 / k$.
* `prob_uncollected_le`, `prob_uncollected_ambient_le`, `prob_absUncollected_le`,
  `prob_absUncollected_ambient_le`, `prob_absNonzeroUncollected_le`,
  `prob_absNonzeroUncollected_ambient_le`: union-bound and exponential upper bounds
  $\le k(1 - 1/k)^n \le k e^{-n/k}$, strictly below $k^{-\varepsilon}$ for
  $n \ge (1 + \varepsilon) k \ln k$.
* `prob_uncollected_ge_and_tendsto`, `prob_uncollected_ambient_ge_and_tendsto`,
  `prob_absUncollected_ge_and_tendsto`, `prob_absUncollected_ambient_ge_and_tendsto`,
  `prob_absNonzeroUncollected_ge_and_tendsto`, `prob_absNonzeroUncollected_ambient_ge_and_tendsto`,
  `tendsto_one_sub_inv_pow_of_tendsto_div`: single-direction lower bound $(1 - 1/k)^n$ and
  proportional limit $(1 - 1/k)^{n(k)} \to e^{-\gamma}$ when $n(k) / k \to \gamma$.
* `mildOverparam_directional_convergence`: dynamical corollary combining positive-orthant
  `IsCollected` and `IsAbsCollected` with `prop_dir_converge` across $n$ decoupled neurons.

## Source correspondence

`aistats.tex` (`arXiv:2411.08798v1`): Section 2.3
(`\label{sec:gflow-mild-OP}`, lines 415–449). Note that `aistats.tex:427` omits the positive
orthant hypothesis needed for `IsCollected` alone; see `README.md#formalization-notes` §6 and
`Errata.lean`, whereas
`IsAbsCollected` with $\langle v_j, W_0(i) \rangle \neq 0$ retains probability $1 / k$.
-/

public section

namespace Papers.arxiv_2411_08798

open MeasureTheory ProbabilityTheory Filter Function TauCeti TauCeti.Probability
open scoped InnerProductSpace RealInnerProductSpace Topology ENNReal

/-! ### Coupon-Collecting Predicates and Events -/

section CollectionDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Index direction $v_j$ is collected by neuron $w$ when $w$ has strictly larger inner product
with $v_j$ than with every other direction $v_{j'}$ ($j' \neq j$). -/
def IsCollected {k : ℕ} (v : Fin k → E) (j : Fin k) (w : E) : Prop :=
  ∀ j' : Fin k, j' ≠ j → ⟪v j', w⟫_ℝ < ⟪v j, w⟫_ℝ

/-- Definitional expansion of `IsCollected`. -/
theorem isCollected_def {k : ℕ} (v : Fin k → E) (j : Fin k) :
    IsCollected v j = fun w ↦ ∀ j' : Fin k, j' ≠ j → ⟪v j', w⟫_ℝ < ⟪v j, w⟫_ℝ := by rfl

/-- Logical characterization of `IsCollected`. -/
@[simp, grind =]
theorem isCollected_iff {k : ℕ} {v : Fin k → E} {j : Fin k} {w : E} :
    IsCollected v j w ↔ ∀ j' : Fin k, j' ≠ j → ⟪v j', w⟫_ℝ < ⟪v j, w⟫_ℝ := by rfl

/-- Magnitude collection predicate $|\langle v_{j'}, w \rangle| < |\langle v_j, w \rangle|$ for
$j' \neq j$, used for even target activations $\sigma^*$. -/
def IsAbsCollected {k : ℕ} (v : Fin k → E) (j : Fin k) (w : E) : Prop :=
  ∀ j' : Fin k, j' ≠ j → |⟪v j', w⟫_ℝ| < |⟪v j, w⟫_ℝ|

/-- Definitional expansion of `IsAbsCollected`. -/
theorem isAbsCollected_def {k : ℕ} (v : Fin k → E) (j : Fin k) :
    IsAbsCollected v j = fun w ↦ ∀ j' : Fin k, j' ≠ j → |⟪v j', w⟫_ℝ| < |⟪v j, w⟫_ℝ| := by rfl

/-- Logical characterization of `IsAbsCollected`. -/
@[simp, grind =]
theorem isAbsCollected_iff {k : ℕ} {v : Fin k → E} {j : Fin k} {w : E} :
    IsAbsCollected v j w ↔ ∀ j' : Fin k, j' ≠ j → |⟪v j', w⟫_ℝ| < |⟪v j, w⟫_ℝ| := by rfl

/-- Ambient single-neuron event where $w \in E$ collects $v_j$. -/
def collectedSet {k : ℕ} (v : Fin k → E) (j : Fin k) : Set E := {w | IsCollected v j w}

/-- Definitional expansion of `collectedSet`. -/
theorem collectedSet_def {k : ℕ} (v : Fin k → E) (j : Fin k) :
    collectedSet v j = {w | IsCollected v j w} := by rfl

/-- Membership characterization for `collectedSet`. -/
@[simp, grind =]
theorem mem_collectedSet_iff {k : ℕ} {v : Fin k → E} {j : Fin k} {w : E} :
    w ∈ collectedSet v j ↔ IsCollected v j w := by rfl

/-- Single-neuron collection event on `Metric.sphere (0 : E) 1`. -/
def sphereCollectedSet {k : ℕ} (v : Fin k → E) (j : Fin k) : Set (Metric.sphere (0 : E) 1) :=
  ((↑) : Metric.sphere (0 : E) 1 → E) ⁻¹' collectedSet v j

/-- Definitional expansion of `sphereCollectedSet`. -/
theorem sphereCollectedSet_def {k : ℕ} (v : Fin k → E) (j : Fin k) :
    sphereCollectedSet v j = ((↑) : Metric.sphere (0 : E) 1 → E) ⁻¹' collectedSet v j := by rfl

/-- Membership characterization for `sphereCollectedSet`. -/
@[simp, grind =]
theorem mem_sphereCollectedSet_iff {k : ℕ} {v : Fin k → E} {j : Fin k}
    {w : Metric.sphere (0 : E) 1} :
    w ∈ sphereCollectedSet v j ↔ IsCollected v j (w : E) := by simp [sphereCollectedSet]

/-- Ambient single-neuron magnitude-collection event `{w | IsAbsCollected v j w}`. -/
def absCollectedSet {k : ℕ} (v : Fin k → E) (j : Fin k) : Set E := {w | IsAbsCollected v j w}

/-- Definitional expansion of `absCollectedSet`. -/
theorem absCollectedSet_def {k : ℕ} (v : Fin k → E) (j : Fin k) :
    absCollectedSet v j = {w | IsAbsCollected v j w} := by rfl

/-- Membership characterization for `absCollectedSet`. -/
@[simp, grind =]
theorem mem_absCollectedSet_iff {k : ℕ} {v : Fin k → E} {j : Fin k} {w : E} :
    w ∈ absCollectedSet v j ↔ IsAbsCollected v j w := by rfl

/-- Single-neuron magnitude-collection event on `Metric.sphere (0 : E) 1`. -/
def sphereAbsCollectedSet {k : ℕ} (v : Fin k → E) (j : Fin k) : Set (Metric.sphere (0 : E) 1) :=
  ((↑) : Metric.sphere (0 : E) 1 → E) ⁻¹' absCollectedSet v j

/-- Definitional expansion of `sphereAbsCollectedSet`. -/
theorem sphereAbsCollectedSet_def {k : ℕ} (v : Fin k → E) (j : Fin k) :
    sphereAbsCollectedSet v j =
      ((↑) : Metric.sphere (0 : E) 1 → E) ⁻¹' absCollectedSet v j := by rfl

/-- Membership characterization for `sphereAbsCollectedSet`. -/
@[simp, grind =]
theorem mem_sphereAbsCollectedSet_iff {k : ℕ} {v : Fin k → E} {j : Fin k}
    {w : Metric.sphere (0 : E) 1} :
    w ∈ sphereAbsCollectedSet v j ↔ IsAbsCollected v j (w : E) := by simp [sphereAbsCollectedSet]

/-- Ambient single-neuron magnitude-collection event with non-orthogonal leading inner product:
`{w | IsAbsCollected v j w ∧ ⟪v j, w⟫_ℝ ≠ 0}`. -/
def absCollectedNonzeroSet {k : ℕ} (v : Fin k → E) (j : Fin k) : Set E :=
  {w | IsAbsCollected v j w ∧ ⟪v j, w⟫_ℝ ≠ 0}

/-- Definitional expansion of `absCollectedNonzeroSet`. -/
theorem absCollectedNonzeroSet_def {k : ℕ} (v : Fin k → E) (j : Fin k) :
    absCollectedNonzeroSet v j = {w | IsAbsCollected v j w ∧ ⟪v j, w⟫_ℝ ≠ 0} := by rfl

/-- Membership characterization for `absCollectedNonzeroSet`. -/
@[simp, grind =]
theorem mem_absCollectedNonzeroSet_iff {k : ℕ} {v : Fin k → E} {j : Fin k} {w : E} :
    w ∈ absCollectedNonzeroSet v j ↔ IsAbsCollected v j w ∧ ⟪v j, w⟫_ℝ ≠ 0 := by rfl

/-- Unit-sphere preimage of `absCollectedNonzeroSet`. -/
def sphereAbsCollectedNonzeroSet {k : ℕ} (v : Fin k → E) (j : Fin k) :
    Set (Metric.sphere (0 : E) 1) :=
  ((↑) : Metric.sphere (0 : E) 1 → E) ⁻¹' absCollectedNonzeroSet v j

/-- Definitional expansion of `sphereAbsCollectedNonzeroSet`. -/
theorem sphereAbsCollectedNonzeroSet_def {k : ℕ} (v : Fin k → E) (j : Fin k) :
    sphereAbsCollectedNonzeroSet v j =
      ((↑) : Metric.sphere (0 : E) 1 → E) ⁻¹' absCollectedNonzeroSet v j := by rfl

/-- Membership characterization for `sphereAbsCollectedNonzeroSet`. -/
@[simp, grind =]
theorem mem_sphereAbsCollectedNonzeroSet_iff {k : ℕ} {v : Fin k → E} {j : Fin k}
    {w : Metric.sphere (0 : E) 1} :
    w ∈ sphereAbsCollectedNonzeroSet v j ↔ IsAbsCollected v j (w : E) ∧ ⟪v j, (w : E)⟫_ℝ ≠ 0 := by
  simp [sphereAbsCollectedNonzeroSet]

/-- For $k \ge 2$, `IsAbsCollected v j w` automatically implies $\langle v_j, w \rangle \neq 0$,
so `absCollectedNonzeroSet v j = absCollectedSet v j`. -/
theorem absCollectedNonzeroSet_eq_absCollectedSet_of_two_le {k : ℕ} (hk : 2 ≤ k)
    (v : Fin k → E) (j : Fin k) :
    absCollectedNonzeroSet v j = absCollectedSet v j := by
  ext w
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
  let j' : Fin k := ⟨(j.val + 1) % k, Nat.mod_lt _ (by omega)⟩
  have hj'_ne : j' ≠ j := fun heq ↦ by
    have hval := congrArg Fin.val heq
    dsimp [j'] at hval
    have hlt := j.isLt
    by_cases hwrap : j.val + 1 < k
    · rw [Nat.mod_eq_of_lt hwrap] at hval; omega
    · have hj_last : j.val + 1 = k := by omega
      rw [hj_last, Nat.mod_self] at hval; omega
  exact abs_pos.mp ((abs_nonneg _).trans_lt (h j' hj'_ne))

/-- Ambient positive-orthant collection event
`{w | IsCollected v j w ∧ ∀ j', 0 < ⟪v j', w⟫_ℝ}`. -/
def posOrthantCollectedSet {k : ℕ} (v : Fin k → E) (j : Fin k) : Set E :=
  {w | IsCollected v j w ∧ ∀ j' : Fin k, 0 < ⟪v j', w⟫_ℝ}

/-- Definitional expansion of `posOrthantCollectedSet`. -/
theorem posOrthantCollectedSet_def {k : ℕ} (v : Fin k → E) (j : Fin k) :
    posOrthantCollectedSet v j = {w | IsCollected v j w ∧ ∀ j' : Fin k, 0 < ⟪v j', w⟫_ℝ} := by rfl

/-- Membership characterization for `posOrthantCollectedSet`. -/
@[simp, grind =]
theorem mem_posOrthantCollectedSet_iff {k : ℕ} {v : Fin k → E} {j : Fin k} {w : E} :
    w ∈ posOrthantCollectedSet v j ↔ IsCollected v j w ∧ ∀ j' : Fin k, 0 < ⟪v j', w⟫_ℝ := by
  rfl

/-- Unit-sphere preimage of `posOrthantCollectedSet`. -/
def spherePosOrthantCollectedSet {k : ℕ} (v : Fin k → E) (j : Fin k) :
    Set (Metric.sphere (0 : E) 1) :=
  ((↑) : Metric.sphere (0 : E) 1 → E) ⁻¹' posOrthantCollectedSet v j

/-- Definitional expansion of `spherePosOrthantCollectedSet`. -/
theorem spherePosOrthantCollectedSet_def {k : ℕ} (v : Fin k → E) (j : Fin k) :
    spherePosOrthantCollectedSet v j =
      ((↑) : Metric.sphere (0 : E) 1 → E) ⁻¹' posOrthantCollectedSet v j := by rfl

/-- Membership characterization for `spherePosOrthantCollectedSet`. -/
@[simp, grind =]
theorem mem_spherePosOrthantCollectedSet_iff {k : ℕ} {v : Fin k → E} {j : Fin k}
    {w : Metric.sphere (0 : E) 1} :
    w ∈ spherePosOrthantCollectedSet v j ↔
      IsCollected v j (w : E) ∧ ∀ j' : Fin k, 0 < ⟪v j', (w : E)⟫_ℝ := by
  simp [spherePosOrthantCollectedSet]

/-- Failure event in $E^n$ where at least one index direction $v_j$ is not collected by any of the
$n$ neurons $W_0, \dots, W_{n-1}$. -/
def uncollectedAllSet (n k : ℕ) (v : Fin k → E) : Set (Fin n → E) :=
  {W | ∃ j : Fin k, ∀ i : Fin n, ¬ IsCollected v j (W i)}

/-- Definitional expansion of `uncollectedAllSet`. -/
theorem uncollectedAllSet_def (n k : ℕ) (v : Fin k → E) :
    uncollectedAllSet n k v = {W | ∃ j : Fin k, ∀ i : Fin n, ¬ IsCollected v j (W i)} := by rfl

/-- Membership characterization for `uncollectedAllSet`. -/
@[simp, grind =]
theorem mem_uncollectedAllSet_iff {n k : ℕ} {v : Fin k → E} {W : Fin n → E} :
    W ∈ uncollectedAllSet n k v ↔ ∃ j : Fin k, ∀ i : Fin n, ¬ IsCollected v j (W i) := by rfl

/-- Failure event on `(Metric.sphere (0 : E) 1)^n` where at least one index direction $v_j$ is not
collected by any of the $n$ unit-sphere neurons. -/
def sphereUncollectedAllSet (n k : ℕ) (v : Fin k → E) :
    Set (Fin n → Metric.sphere (0 : E) 1) :=
  (fun W i ↦ (W i : E)) ⁻¹' uncollectedAllSet n k v

/-- Definitional expansion of `sphereUncollectedAllSet`. -/
theorem sphereUncollectedAllSet_def (n k : ℕ) (v : Fin k → E) :
    sphereUncollectedAllSet n k v = (fun W i ↦ (W i : E)) ⁻¹' uncollectedAllSet n k v := by rfl

/-- Membership characterization for `sphereUncollectedAllSet`. -/
@[simp, grind =]
theorem mem_sphereUncollectedAllSet_iff {n k : ℕ} {v : Fin k → E}
    {W : Fin n → Metric.sphere (0 : E) 1} :
    W ∈ sphereUncollectedAllSet n k v ↔
      ∃ j : Fin k, ∀ i : Fin n, ¬ IsCollected v j (W i : E) := by simp [sphereUncollectedAllSet]

/-- Failure event in $E^n$ where at least one $v_j$ is not magnitude-collected (`IsAbsCollected`)
by any of the $n$ neurons. -/
def absUncollectedAllSet (n k : ℕ) (v : Fin k → E) : Set (Fin n → E) :=
  {W | ∃ j : Fin k, ∀ i : Fin n, ¬ IsAbsCollected v j (W i)}

/-- Definitional expansion of `absUncollectedAllSet`. -/
theorem absUncollectedAllSet_def (n k : ℕ) (v : Fin k → E) :
    absUncollectedAllSet n k v = {W | ∃ j : Fin k, ∀ i : Fin n, ¬ IsAbsCollected v j (W i)} := by
  rfl

/-- Membership characterization for `absUncollectedAllSet`. -/
@[simp, grind =]
theorem mem_absUncollectedAllSet_iff {n k : ℕ} {v : Fin k → E} {W : Fin n → E} :
    W ∈ absUncollectedAllSet n k v ↔
      ∃ j : Fin k, ∀ i : Fin n, ¬ IsAbsCollected v j (W i) := by rfl

/-- Unit-sphere preimage of `absUncollectedAllSet`. -/
def sphereAbsUncollectedAllSet (n k : ℕ) (v : Fin k → E) :
    Set (Fin n → Metric.sphere (0 : E) 1) :=
  (fun W i ↦ (W i : E)) ⁻¹' absUncollectedAllSet n k v

/-- Definitional expansion of `sphereAbsUncollectedAllSet`. -/
theorem sphereAbsUncollectedAllSet_def (n k : ℕ) (v : Fin k → E) :
    sphereAbsUncollectedAllSet n k v =
      (fun W i ↦ (W i : E)) ⁻¹' absUncollectedAllSet n k v := by rfl

/-- Membership characterization for `sphereAbsUncollectedAllSet`. -/
@[simp, grind =]
theorem mem_sphereAbsUncollectedAllSet_iff {n k : ℕ} {v : Fin k → E}
    {W : Fin n → Metric.sphere (0 : E) 1} :
    W ∈ sphereAbsUncollectedAllSet n k v ↔
      ∃ j : Fin k, ∀ i : Fin n, ¬ IsAbsCollected v j (W i : E) := by
  simp [sphereAbsUncollectedAllSet]

/-- Failure event in $E^n$ where at least one $v_j$ fails `IsAbsCollected v j (W i) ∧
⟪v j, W i⟫_ℝ ≠ 0` across all $n$ neurons (identical to `absUncollectedAllSet` for $k \ge 2$). -/
def absNonzeroUncollectedAllSet (n k : ℕ) (v : Fin k → E) : Set (Fin n → E) :=
  {W | ∃ j : Fin k, ∀ i : Fin n, ¬ (IsAbsCollected v j (W i) ∧ ⟪v j, W i⟫_ℝ ≠ 0)}

/-- Definitional expansion of `absNonzeroUncollectedAllSet`. -/
theorem absNonzeroUncollectedAllSet_def (n k : ℕ) (v : Fin k → E) :
    absNonzeroUncollectedAllSet n k v =
      {W | ∃ j : Fin k, ∀ i : Fin n, ¬ (IsAbsCollected v j (W i) ∧ ⟪v j, W i⟫_ℝ ≠ 0)} := by rfl

/-- Membership characterization for `absNonzeroUncollectedAllSet`. -/
@[simp, grind =]
theorem mem_absNonzeroUncollectedAllSet_iff {n k : ℕ} {v : Fin k → E} {W : Fin n → E} :
    W ∈ absNonzeroUncollectedAllSet n k v ↔
      ∃ j : Fin k, ∀ i : Fin n, ¬ (IsAbsCollected v j (W i) ∧ ⟪v j, W i⟫_ℝ ≠ 0) := by rfl

/-- Unit-sphere preimage of `absNonzeroUncollectedAllSet`. -/
def sphereAbsNonzeroUncollectedAllSet (n k : ℕ) (v : Fin k → E) :
    Set (Fin n → Metric.sphere (0 : E) 1) :=
  (fun W i ↦ (W i : E)) ⁻¹' absNonzeroUncollectedAllSet n k v

/-- Definitional expansion of `sphereAbsNonzeroUncollectedAllSet`. -/
theorem sphereAbsNonzeroUncollectedAllSet_def (n k : ℕ) (v : Fin k → E) :
    sphereAbsNonzeroUncollectedAllSet n k v =
      (fun W i ↦ (W i : E)) ⁻¹' absNonzeroUncollectedAllSet n k v := by rfl

/-- Membership characterization for `sphereAbsNonzeroUncollectedAllSet`. -/
@[simp, grind =]
theorem mem_sphereAbsNonzeroUncollectedAllSet_iff {n k : ℕ} {v : Fin k → E}
    {W : Fin n → Metric.sphere (0 : E) 1} :
    W ∈ sphereAbsNonzeroUncollectedAllSet n k v ↔
      ∃ j : Fin k, ∀ i : Fin n,
        ¬ (IsAbsCollected v j (W i : E) ∧ ⟪v j, (W i : E)⟫_ℝ ≠ 0) := by
  simp [sphereAbsNonzeroUncollectedAllSet]

variable (E) in
/-- Ambient uniform probability measure on $E$ supported on the unit sphere, obtained by pushing
forward `uniformSphereMeasure E` along `Subtype.val : Metric.sphere (0 : E) 1 → E`. -/
noncomputable def uniformSphereMeasure_E [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] : Measure E :=
  (uniformSphereMeasure E).map ((↑) : Metric.sphere (0 : E) 1 → E)

/-- Definitional expansion of `uniformSphereMeasure_E`. -/
theorem uniformSphereMeasure_E_def [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    uniformSphereMeasure_E E =
      (uniformSphereMeasure E).map ((↑) : Metric.sphere (0 : E) 1 → E) := by rfl

instance isProbabilityMeasure_uniformSphereMeasure_E [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] [Nontrivial E] :
    IsProbabilityMeasure (uniformSphereMeasure_E E) where
  measure_univ := by
    rw [uniformSphereMeasure_E_def,
      Measure.map_apply continuous_subtype_val.measurable MeasurableSet.univ]
    exact measure_univ

/-- `collectedSet v j` is an open subset of $E$. -/
theorem isOpen_collectedSet {k : ℕ} (v : Fin k → E) (j : Fin k) :
    IsOpen (collectedSet v j) := by
  have h : collectedSet v j =
      ⋂ j' ∈ (Finset.univ.erase j : Set (Fin k)), {w : E | ⟪v j', w⟫_ℝ < ⟪v j, w⟫_ℝ} := by
    ext w; simp [collectedSet, IsCollected]
  rw [h]
  exact (Finset.univ.erase j).finite_toSet.isOpen_biInter fun _ _ ↦
    isOpen_lt (continuous_const.inner continuous_id) (continuous_const.inner continuous_id)

/-- `collectedSet v j` is measurable in any topological space with `OpensMeasurableSpace`. -/
theorem measurableSet_collectedSet [MeasurableSpace E] [OpensMeasurableSpace E] {k : ℕ}
    (v : Fin k → E) (j : Fin k) : MeasurableSet (collectedSet v j) :=
  (isOpen_collectedSet v j).measurableSet

/-- `sphereCollectedSet v j` is measurable on `Metric.sphere (0 : E) 1`. -/
theorem measurableSet_sphereCollectedSet [MeasurableSpace E] [BorelSpace E] {k : ℕ}
    (v : Fin k → E) (j : Fin k) : MeasurableSet (sphereCollectedSet v j) :=
  continuous_subtype_val.measurable (measurableSet_collectedSet v j)

/-- `absCollectedSet v j` is an open subset of $E$. -/
theorem isOpen_absCollectedSet {k : ℕ} (v : Fin k → E) (j : Fin k) :
    IsOpen (absCollectedSet v j) := by
  have h : absCollectedSet v j =
      ⋂ j' ∈ (Finset.univ.erase j : Set (Fin k)), {w : E | |⟪v j', w⟫_ℝ| < |⟪v j, w⟫_ℝ|} := by
    ext w; simp [absCollectedSet, IsAbsCollected]
  rw [h]
  exact (Finset.univ.erase j).finite_toSet.isOpen_biInter fun _ _ ↦
    isOpen_lt (continuous_abs.comp (continuous_const.inner continuous_id))
      (continuous_abs.comp (continuous_const.inner continuous_id))

/-- `absCollectedSet v j` is measurable. -/
theorem measurableSet_absCollectedSet [MeasurableSpace E] [OpensMeasurableSpace E] {k : ℕ}
    (v : Fin k → E) (j : Fin k) : MeasurableSet (absCollectedSet v j) :=
  (isOpen_absCollectedSet v j).measurableSet

/-- `sphereAbsCollectedSet v j` is measurable on `Metric.sphere (0 : E) 1`. -/
theorem measurableSet_sphereAbsCollectedSet [MeasurableSpace E] [BorelSpace E] {k : ℕ}
    (v : Fin k → E) (j : Fin k) : MeasurableSet (sphereAbsCollectedSet v j) :=
  continuous_subtype_val.measurable (measurableSet_absCollectedSet v j)

/-- `absCollectedNonzeroSet v j` is an open subset of $E$. -/
theorem isOpen_absCollectedNonzeroSet {k : ℕ} (v : Fin k → E) (j : Fin k) :
    IsOpen (absCollectedNonzeroSet v j) := by
  have h : absCollectedNonzeroSet v j =
      absCollectedSet v j ∩ {w : E | ⟪v j, w⟫_ℝ ≠ 0} := by
    ext w; simp [absCollectedNonzeroSet, absCollectedSet]
  rw [h]
  exact (isOpen_absCollectedSet v j).inter
    ((isOpen_ne (x := (0 : ℝ))).preimage (continuous_const.inner continuous_id))

/-- `absCollectedNonzeroSet v j` is measurable. -/
theorem measurableSet_absCollectedNonzeroSet [MeasurableSpace E] [OpensMeasurableSpace E] {k : ℕ}
    (v : Fin k → E) (j : Fin k) : MeasurableSet (absCollectedNonzeroSet v j) :=
  (isOpen_absCollectedNonzeroSet v j).measurableSet

/-- `sphereAbsCollectedNonzeroSet v j` is measurable on `Metric.sphere (0 : E) 1`. -/
theorem measurableSet_sphereAbsCollectedNonzeroSet [MeasurableSpace E] [BorelSpace E] {k : ℕ}
    (v : Fin k → E) (j : Fin k) : MeasurableSet (sphereAbsCollectedNonzeroSet v j) :=
  continuous_subtype_val.measurable (measurableSet_absCollectedNonzeroSet v j)

/-- `posOrthantCollectedSet v j` is an open subset of $E$. -/
theorem isOpen_posOrthantCollectedSet {k : ℕ} (v : Fin k → E) (j : Fin k) :
    IsOpen (posOrthantCollectedSet v j) := by
  have h : posOrthantCollectedSet v j =
      collectedSet v j ∩ ⋂ j' : Fin k, {w : E | 0 < ⟪v j', w⟫_ℝ} := by
    ext w; simp [posOrthantCollectedSet, collectedSet]
  rw [h]
  exact (isOpen_collectedSet v j).inter (isOpen_iInter_of_finite fun _ ↦
    isOpen_lt continuous_const (continuous_const.inner continuous_id))

/-- `posOrthantCollectedSet v j` is measurable. -/
theorem measurableSet_posOrthantCollectedSet [MeasurableSpace E] [OpensMeasurableSpace E] {k : ℕ}
    (v : Fin k → E) (j : Fin k) : MeasurableSet (posOrthantCollectedSet v j) :=
  (isOpen_posOrthantCollectedSet v j).measurableSet

/-- `spherePosOrthantCollectedSet v j` is measurable on `Metric.sphere (0 : E) 1`. -/
theorem measurableSet_spherePosOrthantCollectedSet [MeasurableSpace E] [BorelSpace E] {k : ℕ}
    (v : Fin k → E) (j : Fin k) : MeasurableSet (spherePosOrthantCollectedSet v j) :=
  continuous_subtype_val.measurable (measurableSet_posOrthantCollectedSet v j)

/-- Distinct directions have disjoint collection events in $E$. -/
theorem pairwise_disjoint_collectedSet {k : ℕ} (v : Fin k → E) :
    Pairwise (Disjoint on collectedSet v) :=
  fun j₁ j₂ hne ↦ Set.disjoint_left.mpr fun _ hw₁ hw₂ ↦
    lt_asymm ((mem_collectedSet_iff.mp hw₁) j₂ hne.symm) ((mem_collectedSet_iff.mp hw₂) j₁ hne)

/-- Distinct directions have disjoint collection events on the unit sphere. -/
theorem pairwise_disjoint_sphereCollectedSet {k : ℕ} (v : Fin k → E) :
    Pairwise (Disjoint on sphereCollectedSet v) :=
  fun _ _ hne ↦ (pairwise_disjoint_collectedSet v hne).preimage _

/-- Distinct directions have disjoint magnitude-collection events in $E$. -/
theorem pairwise_disjoint_absCollectedSet {k : ℕ} (v : Fin k → E) :
    Pairwise (Disjoint on absCollectedSet v) :=
  fun j₁ j₂ hne ↦ Set.disjoint_left.mpr fun _ hw₁ hw₂ ↦
    lt_asymm ((mem_absCollectedSet_iff.mp hw₁) j₂ hne.symm)
      ((mem_absCollectedSet_iff.mp hw₂) j₁ hne)

/-- Distinct directions have disjoint magnitude-collection events on the unit sphere. -/
theorem pairwise_disjoint_sphereAbsCollectedSet {k : ℕ} (v : Fin k → E) :
    Pairwise (Disjoint on sphereAbsCollectedSet v) :=
  fun _ _ hne ↦ (pairwise_disjoint_absCollectedSet v hne).preimage _

/-- Distinct directions have disjoint non-orthogonal magnitude-collection events on the sphere. -/
theorem pairwise_disjoint_sphereAbsCollectedNonzeroSet {k : ℕ} (v : Fin k → E) :
    Pairwise (Disjoint on sphereAbsCollectedNonzeroSet v) :=
  fun j₁ j₂ hne ↦ Set.disjoint_left.mpr fun _ hw₁ hw₂ ↦
    lt_asymm ((mem_sphereAbsCollectedNonzeroSet_iff.mp hw₁).1 j₂ hne.symm)
      ((mem_sphereAbsCollectedNonzeroSet_iff.mp hw₂).1 j₁ hne)

end CollectionDefs

/-! ### Signed Permutation Isometries and Single-Neuron Probabilities -/

section SingleNeuronProbability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma inner_sum_smul_orth {k : ℕ} {v : Fin k → E} (hv : Orthonormal ℝ v)
    (a : Fin k → ℝ) (i : Fin k) : ⟪v i, ∑ j : Fin k, a j • v j⟫_ℝ = a i := by
  rw [inner_sum]
  have hterm : ∀ j : Fin k, ⟪v i, a j • v j⟫_ℝ = if i = j then a j else 0 := fun j ↦ by
    rw [real_inner_smul_right]
    by_cases hij : i = j <;> [simp [hij, hv.1]; simp [hij, hv.2 hij]]
  simp_rw [hterm]; simp

private lemma norm_sq_sum_smul_orth {k : ℕ} {v : Fin k → E} (hv : Orthonormal ℝ v)
    (a : Fin k → ℝ) : ‖∑ j : Fin k, a j • v j‖ ^ 2 = ∑ j : Fin k, a j ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [real_inner_smul_left, inner_sum_smul_orth hv a i, sq]

private lemma starProjection_span_orthonormal {k : ℕ} {v : Fin k → E} (hv : Orthonormal ℝ v)
    [(Submodule.span ℝ (Set.range v)).HasOrthogonalProjection] (x : E) :
    (Submodule.span ℝ (Set.range v)).starProjection x = ∑ j : Fin k, ⟪v j, x⟫_ℝ • v j := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
    fun w hw ↦ ?_
  refine Submodule.span_induction (p := fun w _ ↦ ⟪x - ∑ j : Fin k, ⟪v j, x⟫_ℝ • v j, w⟫_ℝ = 0)
    (fun y hy ↦ ?_) (by simp)
    (fun _ _ _ _ hx₁ hx₂ ↦ by rw [inner_add_right, hx₁, hx₂, add_zero])
    (fun _ _ _ hx₁ ↦ by rw [real_inner_smul_right, hx₁, mul_zero]) hw
  rcases hy with ⟨i, rfl⟩
  rw [real_inner_comm, inner_sub_right, inner_sum_smul_orth hv (fun j ↦ ⟪v j, x⟫_ℝ) i, sub_self]

private noncomputable def signedPermOrthonormalLinearMap [FiniteDimensional ℝ E] {k : ℕ}
    (v : Fin k → E) (σ : Equiv.Perm (Fin k)) (ε : Fin k → ℝ) : E →ₗ[ℝ] E :=
  ((Submodule.span ℝ (Set.range v))ᗮ.starProjection : E →ₗ[ℝ] E) +
    ∑ j : Fin k, (innerSL ℝ (v j) : E →ₗ[ℝ] ℝ).smulRight ((ε j) • v (σ j))

private lemma signedPermOrthonormalLinearMap_apply [FiniteDimensional ℝ E] {k : ℕ}
    (v : Fin k → E) (σ : Equiv.Perm (Fin k)) (ε : Fin k → ℝ) (x : E) :
    signedPermOrthonormalLinearMap v σ ε x =
      (Submodule.span ℝ (Set.range v))ᗮ.starProjection x +
        ∑ j : Fin k, (ε j * ⟪v j, x⟫_ℝ) • v (σ j) := by
  simp only [signedPermOrthonormalLinearMap, LinearMap.add_apply, LinearMap.sum_apply,
    LinearMap.smulRight_apply, smul_smul]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  change (⟪v j, x⟫_ℝ * ε j) • v (σ j) = (ε j * ⟪v j, x⟫_ℝ) • v (σ j)
  rw [mul_comm]

private lemma signedPermOrthonormalLinearMap_basis [FiniteDimensional ℝ E] {k : ℕ}
    {v : Fin k → E} (hv : Orthonormal ℝ v) (σ : Equiv.Perm (Fin k)) (ε : Fin k → ℝ) (i : Fin k) :
    signedPermOrthonormalLinearMap v σ ε (v i) = (ε i) • v (σ i) := by
  rw [signedPermOrthonormalLinearMap_apply, Submodule.starProjection_orthogonal_val,
    starProjection_span_orthonormal hv]
  have hterm : ∀ (f : Fin k → E) (j : Fin k),
      ⟪v j, v i⟫_ℝ • f j = if j = i then f i else 0 := fun f j ↦ by
    by_cases hji : j = i <;> [simp [hji, hv.1]; simp [hji, hv.2 hji]]
  have hterm' : ∀ j : Fin k, (ε j * ⟪v j, v i⟫_ℝ) • v (σ j) =
      if j = i then (ε i) • v (σ i) else 0 := fun j ↦ by
    by_cases hji : j = i <;> [simp [hji, hv.1]; simp [hji, hv.2 hji]]
  simp_rw [hterm v, hterm']; simp

private lemma signedPermOrthonormalLinearMap_comp [FiniteDimensional ℝ E] {k : ℕ}
    {v : Fin k → E} (hv : Orthonormal ℝ v) (σ τ : Equiv.Perm (Fin k)) (ε δ : Fin k → ℝ)
    (x : E) :
    signedPermOrthonormalLinearMap v σ ε (signedPermOrthonormalLinearMap v τ δ x) =
      signedPermOrthonormalLinearMap v (σ * τ) (fun j ↦ ε (τ j) * δ j) x := by
  let K : Submodule ℝ E := Submodule.span ℝ (Set.range v)
  have horth_mem : Kᗮ.starProjection x ∈ Kᗮ := Submodule.starProjection_apply_mem Kᗮ x
  have horth_inner : ∀ i : Fin k, ⟪v i, Kᗮ.starProjection x⟫_ℝ = 0 := fun i ↦ by
    have h := (Submodule.mem_orthogonal' K (Kᗮ.starProjection x)).mp horth_mem (v i)
      (Submodule.subset_span ⟨i, rfl⟩)
    rwa [real_inner_comm]
  rw [signedPermOrthonormalLinearMap_apply v τ δ x, map_add, map_sum]
  have hfirst : signedPermOrthonormalLinearMap v σ ε (Kᗮ.starProjection x) =
      Kᗮ.starProjection x := by
    rw [signedPermOrthonormalLinearMap_apply]
    have hproj0 : K.starProjection (Kᗮ.starProjection x) = 0 := by
      rw [starProjection_span_orthonormal hv]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [horth_inner i, zero_smul]
    have horth_idem : Kᗮ.starProjection (Kᗮ.starProjection x) = Kᗮ.starProjection x := by
      rw [Submodule.starProjection_orthogonal_val (K := K) (Kᗮ.starProjection x), hproj0,
        sub_zero]
    rw [horth_idem, Finset.sum_eq_zero fun j _ ↦ by rw [horth_inner j, mul_zero, zero_smul],
      add_zero]
  rw [hfirst, signedPermOrthonormalLinearMap_apply v (σ * τ) (fun j ↦ ε (τ j) * δ j) x]
  refine congrArg _ (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [map_smul, signedPermOrthonormalLinearMap_basis hv σ ε (τ j), smul_smul,
    Equiv.Perm.mul_apply]
  congr 1; ring

private lemma signedPermOrthonormalLinearMap_norm [FiniteDimensional ℝ E] {k : ℕ}
    {v : Fin k → E} (hv : Orthonormal ℝ v) (σ : Equiv.Perm (Fin k)) {ε : Fin k → ℝ}
    (hε : ∀ j : Fin k, ε j = 1 ∨ ε j = -1) (x : E) :
    ‖signedPermOrthonormalLinearMap v σ ε x‖ = ‖x‖ := by
  let K : Submodule ℝ E := Submodule.span ℝ (Set.range v)
  have hdecomp : x = Kᗮ.starProjection x + K.starProjection x := by
    rw [Submodule.starProjection_orthogonal_val, sub_add_cancel]
  have hmem1 : Kᗮ.starProjection x ∈ Kᗮ := Submodule.starProjection_apply_mem Kᗮ x
  have hmem2 : ∑ j : Fin k, (ε j * ⟪v j, x⟫_ℝ) • v (σ j) ∈ K :=
    Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨σ j, rfl⟩)
  have horth12 : ⟪Kᗮ.starProjection x, ∑ j : Fin k, (ε j * ⟪v j, x⟫_ℝ) • v (σ j)⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal' K _).mp hmem1 _ hmem2
  have horth13 : ⟪Kᗮ.starProjection x, K.starProjection x⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal' K _).mp hmem1 _ (Submodule.starProjection_apply_mem K x)
  have hnorm_perm_sq : ‖∑ j : Fin k, (ε j * ⟪v j, x⟫_ℝ) • v (σ j)‖ ^ 2 =
      ‖K.starProjection x‖ ^ 2 := by
    rw [show (∑ j : Fin k, (ε j * ⟪v j, x⟫_ℝ) • v (σ j)) =
        ∑ j : Fin k, (ε j * ⟪v j, x⟫_ℝ) • (v ∘ σ) j from rfl,
      norm_sq_sum_smul_orth (hv.comp σ σ.injective), starProjection_span_orthonormal hv x,
      norm_sq_sum_smul_orth hv]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_pow, sq_eq_one_iff.mpr (hε j), one_mul]
  have hsq : ‖signedPermOrthonormalLinearMap v σ ε x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [signedPermOrthonormalLinearMap_apply,
      norm_add_sq_real (Kᗮ.starProjection x) (∑ j : Fin k, (ε j * ⟪v j, x⟫_ℝ) • v (σ j)),
      horth12, mul_zero, add_zero, hnorm_perm_sq]
    conv_rhs => rw [hdecomp]
    rw [norm_add_sq_real (Kᗮ.starProjection x) (K.starProjection x), horth13, mul_zero, add_zero]
  nlinarith [norm_nonneg (signedPermOrthonormalLinearMap v σ ε x), norm_nonneg x]

/-- Signed permutation linear isometry $U_{\sigma, \varepsilon} : E \simeq_{\ell_i} E$ mapping
$v_j \mapsto \varepsilon_j v_{\sigma(j)}$ ($\varepsilon_j \in \{\pm 1\}$) and fixing
$\mathrm{span}(v)^\perp$. -/
private noncomputable def signedPermOrthonormalLIE [FiniteDimensional ℝ E] {k : ℕ}
    {v : Fin k → E} (hv : Orthonormal ℝ v) (σ : Equiv.Perm (Fin k)) {ε : Fin k → ℝ}
    (hε : ∀ j : Fin k, ε j = 1 ∨ ε j = -1) : E ≃ₗᵢ[ℝ] E where
  toLinearEquiv := LinearEquiv.ofLinearMap
    (signedPermOrthonormalLinearMap v σ ε)
    (signedPermOrthonormalLinearMap v σ⁻¹ (fun i ↦ ε (σ⁻¹ i)))
    (LinearMap.ext fun x ↦ by
      rw [LinearMap.comp_apply, signedPermOrthonormalLinearMap_comp hv, mul_inv_cancel]
      simp only [signedPermOrthonormalLinearMap_apply, Equiv.Perm.one_apply,
        Submodule.starProjection_orthogonal_val, starProjection_span_orthonormal hv]
      have hsq1 : ∀ j : Fin k, ε (σ⁻¹ j) * ε (σ⁻¹ j) * ⟪v j, x⟫_ℝ = ⟪v j, x⟫_ℝ := fun j ↦ by
        rw [← sq, sq_eq_one_iff.mpr (hε (σ⁻¹ j)), one_mul]
      simp_rw [hsq1]; exact sub_add_cancel _ _)
    (LinearMap.ext fun x ↦ by
      rw [LinearMap.comp_apply, signedPermOrthonormalLinearMap_comp hv, inv_mul_cancel]
      simp only [signedPermOrthonormalLinearMap_apply, Equiv.Perm.one_apply,
        Submodule.starProjection_orthogonal_val, starProjection_span_orthonormal hv]
      have hsq1 : ∀ j : Fin k, ε (σ⁻¹ (σ j)) * ε j * ⟪v j, x⟫_ℝ = ⟪v j, x⟫_ℝ := fun j ↦ by
        rw [show σ⁻¹ (σ j) = j from by
          rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply],
          ← sq, sq_eq_one_iff.mpr (hε j), one_mul]
      simp_rw [hsq1]; exact sub_add_cancel _ _)
  norm_map' := signedPermOrthonormalLinearMap_norm hv σ hε

private lemma inner_signedPermOrthonormalLIE [FiniteDimensional ℝ E] {k : ℕ} {v : Fin k → E}
    (hv : Orthonormal ℝ v) (σ : Equiv.Perm (Fin k)) {ε : Fin k → ℝ}
    (hε : ∀ j : Fin k, ε j = 1 ∨ ε j = -1) (j : Fin k) (w : E) :
    ⟪v (σ j), signedPermOrthonormalLIE hv σ hε w⟫_ℝ = ε j * ⟪v j, w⟫_ℝ := by
  have hb : signedPermOrthonormalLIE hv σ hε (v j) = (ε j) • v (σ j) :=
    signedPermOrthonormalLinearMap_basis hv σ ε j
  have hunit : v (σ j) = (ε j) • signedPermOrthonormalLIE hv σ hε (v j) := by
    rw [hb, smul_smul, ← sq, sq_eq_one_iff.mpr (hε j), one_smul]
  rw [hunit, real_inner_smul_left, LinearIsometryEquiv.inner_map_map]

private lemma uniformSphereMeasure_swap_eq [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {k : ℕ} {v : Fin k → E} (hv : Orthonormal ℝ v)
    (S : Fin k → Set E) (hS_meas : ∀ j : Fin k, MeasurableSet (S j))
    (hS_pre : ∀ (j₁ j₂ : Fin k),
      (signedPermOrthonormalLIE hv (Equiv.swap j₁ j₂) (ε := fun _ ↦ 1)
        (fun _ ↦ Or.inl rfl)) ⁻¹' S j₂ = S j₁)
    (j₁ j₂ : Fin k) :
    uniformSphereMeasure E (((↑) : Metric.sphere (0 : E) 1 → E) ⁻¹' S j₁) =
      uniformSphereMeasure E (((↑) : Metric.sphere (0 : E) 1 → E) ⁻¹' S j₂) := by
  let U : E ≃ₗᵢ[ℝ] E := signedPermOrthonormalLIE hv (Equiv.swap j₁ j₂) (fun _ ↦ Or.inl rfl)
  let f : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1 :=
    Subtype.map U fun x hx ↦ by simpa using hx
  have hpre : f ⁻¹' (((↑) : Metric.sphere (0 : E) 1 → E) ⁻¹' S j₂) =
      ((↑) : Metric.sphere (0 : E) 1 → E) ⁻¹' S j₁ := by
    ext x
    have hset := Set.ext_iff.mp (hS_pre j₁ j₂) (x : E)
    simpa [show (f x : E) = U (x : E) from rfl] using hset
  rw [← hpre, ← Measure.map_apply (U.continuous.measurable.subtype_map _)
    (continuous_subtype_val.measurable (hS_meas j₂)), U.map_uniformSphereMeasure]

private lemma uniformSphereMeasure_ae_of_stdGaussian_cone [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {k : ℕ} (hk : 1 ≤ k) {v : Fin k → E}
    (hv : Orthonormal ℝ v) {P : E → Prop} (hP_meas : MeasurableSet {x : E | P x})
    (hscale : ∀ c : ℝ, 0 < c → ∀ x : E, P x → P (c • x))
    (hae : ∀ᵐ g ∂(stdGaussian E), P g) :
    ∀ᵐ w : Metric.sphere (0 : E) 1 ∂(uniformSphereMeasure E), P w.1 := by
  let j₀ : Fin k := ⟨0, hk⟩
  let e₀ : Metric.sphere (0 : E) 1 := ⟨v j₀, mem_sphere_zero_iff_norm.mpr (hv.1 j₀)⟩
  have hmeas_compl : MeasurableSet {w : Metric.sphere (0 : E) 1 | ¬ P w.1} :=
    (continuous_subtype_val.measurable hP_meas).compl
  have hv_ne : v j₀ ≠ 0 := fun h0 ↦ by
    have h1 := hv.1 j₀; rw [h0, norm_zero] at h1; norm_num at h1
  have hnz : ∀ᵐ g ∂(stdGaussian E), g ≠ 0 := by
    filter_upwards [ae_inner_ne_zero_stdGaussian hv_ne] with g hg h0
    subst h0; simp at hg
  have hae_sph : ∀ᵐ g ∂(stdGaussian E), P (sphereDirection e₀ g : E) := by
    filter_upwards [hnz, hae] with g hg hPg
    rw [coe_sphereDirection_of_ne_zero e₀ hg, NormedSpace.normalize]
    exact hscale ‖g‖⁻¹ (inv_pos.mpr (norm_pos_iff.mpr hg)) g hPg
  rw [ae_iff] at hae_sph ⊢
  rw [← stdGaussian_map_sphereDirection e₀,
    Measure.map_apply (measurable_sphereDirection e₀) hmeas_compl]
  exact hae_sph

private lemma ae_inner_ne_zero_all_stdGaussian [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {k : ℕ} {v : Fin k → E} (hv : Orthonormal ℝ v) :
    ∀ᵐ g ∂(stdGaussian E), ∀ m : Fin k, ⟪v m, g⟫_ℝ ≠ 0 :=
  ae_all_iff.mpr fun m ↦ ae_inner_ne_zero_stdGaussian fun h0 ↦ by
    have h1 := hv.1 m; rw [h0, norm_zero] at h1; norm_num at h1

private lemma ae_inner_ne_zero_all_uniformSphere [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {k : ℕ} (hk : 1 ≤ k) {v : Fin k → E} (hv : Orthonormal ℝ v) :
    ∀ᵐ w : Metric.sphere (0 : E) 1 ∂(uniformSphereMeasure E), ∀ m : Fin k, ⟪v m, w.1⟫_ℝ ≠ 0 := by
  have hmeas : MeasurableSet {x : E | ∀ m : Fin k, ⟪v m, x⟫_ℝ ≠ 0} := by
    have hopen : IsOpen (⋂ m : Fin k, {x : E | ⟪v m, x⟫_ℝ ≠ 0}) :=
      isOpen_iInter_of_finite fun m ↦
        (isOpen_ne (x := (0 : ℝ))).preimage (continuous_const.inner continuous_id)
    simpa [Set.iInter_ofPred] using hopen.measurableSet
  refine uniformSphereMeasure_ae_of_stdGaussian_cone hk hv hmeas (fun c hc x hx m ↦ ?_)
    (ae_inner_ne_zero_all_stdGaussian hv)
  rw [real_inner_smul_right]; exact mul_ne_zero hc.ne' (hx m)

private lemma ae_exists_isCollected_stdGaussian [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {k : ℕ} (hk : 1 ≤ k) {v : Fin k → E} (hv : Orthonormal ℝ v) :
    ∀ᵐ g ∂(stdGaussian E), ∃ j : Fin k, IsCollected v j g := by
  have hpair : ∀ p : Fin k × Fin k, p.1 ≠ p.2 →
      ∀ᵐ g ∂(stdGaussian E), ⟪v p.1, g⟫_ℝ ≠ ⟪v p.2, g⟫_ℝ := fun p hp ↦ by
    have hdiff_ne : v p.1 - v p.2 ≠ 0 := fun h0 ↦ by
      have h1 : ⟪v p.1, v p.2⟫_ℝ = 1 := by
        rw [← sub_eq_zero.mp h0, real_inner_self_eq_norm_sq, hv.1, one_pow]
      linarith [hv.2 hp]
    filter_upwards [ae_inner_ne_zero_stdGaussian hdiff_ne] with g hg heq
    exact hg (by rw [inner_sub_left, heq, sub_self])
  have hall_p : ∀ᵐ g ∂(stdGaussian E),
      ∀ p : Fin k × Fin k, p.1 ≠ p.2 → ⟪v p.1, g⟫_ℝ ≠ ⟪v p.2, g⟫_ℝ :=
    ae_all_iff.mpr fun p ↦ by
      by_cases hp : p.1 = p.2
      · exact Eventually.of_forall fun _ hne ↦ absurd hp hne
      · exact (hpair p hp).mono fun _ h _ ↦ h
  have hall : ∀ᵐ g ∂(stdGaussian E), ∀ j₁ j₂ : Fin k, j₁ ≠ j₂ → ⟪v j₁, g⟫_ℝ ≠ ⟪v j₂, g⟫_ℝ :=
    hall_p.mono fun _ hg j₁ j₂ hne ↦ hg (j₁, j₂) hne
  filter_upwards [hall] with g hg
  obtain ⟨j, _, hj_max⟩ := Finset.exists_max_image Finset.univ (fun j' ↦ ⟪v j', g⟫_ℝ)
    ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  exact ⟨j, fun j' hj' ↦ lt_of_le_of_ne (hj_max j' (Finset.mem_univ j')) (hg j' j hj')⟩

private lemma ae_exists_isAbsCollectedNonzero_stdGaussian [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {k : ℕ} (hk : 1 ≤ k) {v : Fin k → E}
    (hv : Orthonormal ℝ v) :
    ∀ᵐ g ∂(stdGaussian E), ∃ j : Fin k, IsAbsCollected v j g ∧ ⟪v j, g⟫_ℝ ≠ 0 := by
  have hpair : ∀ p : Fin k × Fin k, p.1 ≠ p.2 →
      ∀ᵐ g ∂(stdGaussian E), |⟪v p.1, g⟫_ℝ| ≠ |⟪v p.2, g⟫_ℝ| := fun p hp ↦ by
    have hdiff_ne : v p.1 - v p.2 ≠ 0 := fun h0 ↦ by
      have h1 : ⟪v p.1, v p.2⟫_ℝ = 1 := by
        rw [← sub_eq_zero.mp h0, real_inner_self_eq_norm_sq, hv.1, one_pow]
      linarith [hv.2 hp]
    have hadd_ne : v p.1 + v p.2 ≠ 0 := fun h0 ↦ by
      have h1 : ⟪v p.1, v p.2⟫_ℝ = -1 := by
        have h := congrArg (fun x ↦ ⟪v p.1, x⟫_ℝ) h0
        rw [inner_add_right, real_inner_self_eq_norm_sq, hv.1, inner_zero_right] at h; linarith
      linarith [hv.2 hp]
    filter_upwards [ae_inner_ne_zero_stdGaussian hdiff_ne,
      ae_inner_ne_zero_stdGaussian hadd_ne] with g hdm hap heq
    rcases abs_eq_abs.mp heq with h | h
    · exact hdm (by rw [inner_sub_left, h, sub_self])
    · exact hap (by rw [inner_add_left, h, neg_add_cancel])
  have hall_p : ∀ᵐ g ∂(stdGaussian E),
      ∀ p : Fin k × Fin k, p.1 ≠ p.2 → |⟪v p.1, g⟫_ℝ| ≠ |⟪v p.2, g⟫_ℝ| :=
    ae_all_iff.mpr fun p ↦ by
      by_cases hp : p.1 = p.2
      · exact Eventually.of_forall fun _ hne ↦ absurd hp hne
      · exact (hpair p hp).mono fun _ h _ ↦ h
  have hall : ∀ᵐ g ∂(stdGaussian E), ∀ j₁ j₂ : Fin k, j₁ ≠ j₂ →
      |⟪v j₁, g⟫_ℝ| ≠ |⟪v j₂, g⟫_ℝ| :=
    hall_p.mono fun _ hg j₁ j₂ hne ↦ hg (j₁, j₂) hne
  filter_upwards [hall, ae_inner_ne_zero_all_stdGaussian hv] with g hg hnz
  obtain ⟨j, _, hj_max⟩ := Finset.exists_max_image Finset.univ (fun j' ↦ |⟪v j', g⟫_ℝ|)
    ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  exact ⟨j, fun j' hj' ↦ lt_of_le_of_ne (hj_max j' (Finset.mem_univ j')) (hg j' j hj'), hnz j⟩

private lemma nontrivial_of_orthonormal {k : ℕ} (hk : 1 ≤ k) {v : Fin k → E}
    (hv : Orthonormal ℝ v) : Nontrivial E :=
  ⟨⟨v ⟨0, hk⟩, 0, fun h0 ↦ by have h1 := hv.1 ⟨0, hk⟩; rw [h0, norm_zero] at h1; norm_num at h1⟩⟩

private lemma prob_eq_inv_card_of_disjoint_symm [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {k : ℕ} (hk : 1 ≤ k) {v : Fin k → E} (hv : Orthonormal ℝ v)
    (S : Fin k → Set E) (hS_meas : ∀ j : Fin k, MeasurableSet (S j))
    (hS_disj : Pairwise (Disjoint on fun j ↦ ((↑) : Metric.sphere (0 : E) 1 → E) ⁻¹' S j))
    (hS_pre : ∀ (j₁ j₂ : Fin k),
      (signedPermOrthonormalLIE hv (Equiv.swap j₁ j₂) (ε := fun _ ↦ 1)
        (fun _ ↦ Or.inl rfl)) ⁻¹' S j₂ = S j₁)
    (hunion : uniformSphereMeasure E
      (⋃ j : Fin k, ((↑) : Metric.sphere (0 : E) 1 → E) ⁻¹' S j) = 1) (j : Fin k) :
    uniformSphereMeasure E (((↑) : Metric.sphere (0 : E) 1 → E) ⁻¹' S j) =
        ENNReal.ofReal ((k : ℝ)⁻¹) ∧
      (uniformSphereMeasure E
        (((↑) : Metric.sphere (0 : E) 1 → E) ⁻¹' S j)).toReal = (k : ℝ)⁻¹ := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  rw [measure_iUnion hS_disj (fun i ↦ continuous_subtype_val.measurable (hS_meas i)),
    tsum_fintype, Finset.sum_congr rfl fun i _ ↦
      uniformSphereMeasure_swap_eq hv S hS_meas hS_pre i j] at hunion
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hunion
  have hval : uniformSphereMeasure E (((↑) : Metric.sphere (0 : E) 1 → E) ⁻¹' S j) =
      (k : ℝ≥0∞)⁻¹ := by
    rw [← one_mul (uniformSphereMeasure E _),
      ← ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top k),
      mul_assoc, hunion, mul_one]
  rw [hval, ENNReal.ofReal_inv_of_pos hk_pos, ENNReal.ofReal_natCast]
  exact ⟨rfl, by rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos hk_pos,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hk_pos.le)]⟩

private lemma inner_perm_one_eq [FiniteDimensional ℝ E] {k : ℕ} {v : Fin k → E}
    (hv : Orthonormal ℝ v) (σ : Equiv.Perm (Fin k)) (j : Fin k) (w : E) :
    ⟪v (σ j), signedPermOrthonormalLIE hv σ (fun _ ↦ Or.inl rfl) w⟫_ℝ = ⟪v j, w⟫_ℝ := by
  simpa using inner_signedPermOrthonormalLIE hv σ (fun _ ↦ Or.inl rfl) j w

/-- **Single-neuron collection probability ($P_{\mathrm{collect}} = 1 / k$)**: for any orthonormal
family $v : \mathrm{Fin}\; k \to E$ ($k \ge 1$) in a finite-dimensional real inner product space,
the probability under `uniformSphereMeasure E` that a unit neuron collects $v_j$ is $1 / k$. -/
theorem prob_collect_eq_inv_card [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {k : ℕ} (hk : 1 ≤ k) {v : Fin k → E} (hv : Orthonormal ℝ v) (j : Fin k) :
    uniformSphereMeasure E (sphereCollectedSet v j) = ENNReal.ofReal ((k : ℝ)⁻¹) ∧
      (uniformSphereMeasure E (sphereCollectedSet v j)).toReal = (k : ℝ)⁻¹ := by
  let _ : Nontrivial E := nontrivial_of_orthonormal hk hv
  have hunion_ae :
      ∀ᵐ w : Metric.sphere (0 : E) 1 ∂(uniformSphereMeasure E),
        ∃ i : Fin k, IsCollected v i w.1 := by
    refine uniformSphereMeasure_ae_of_stdGaussian_cone hk hv
      (by rw [show {x : E | ∃ i : Fin k, IsCollected v i x} = ⋃ i : Fin k, collectedSet v i by
            ext; simp]
          exact MeasurableSet.iUnion fun i ↦ measurableSet_collectedSet v i)
      (fun c hc x ⟨i, hi⟩ ↦ ⟨i, fun j' hj' ↦ ?_⟩) (ae_exists_isCollected_stdGaussian hk hv)
    rw [real_inner_smul_right, real_inner_smul_right]
    exact mul_lt_mul_of_pos_left (hi j' hj') hc
  have hcompl0 : uniformSphereMeasure E (⋃ i : Fin k, sphereCollectedSet v i)ᶜ = 0 := by
    rw [ae_iff] at hunion_ae
    rwa [show (⋃ i : Fin k, sphereCollectedSet v i)ᶜ = {w | ¬ ∃ i : Fin k, IsCollected v i w.1} by
      ext w; simp [sphereCollectedSet]]
  have hunion : uniformSphereMeasure E (⋃ i : Fin k, sphereCollectedSet v i) = 1 := by
    rw [prob_compl_eq_one_sub (MeasurableSet.iUnion fun i ↦ measurableSet_sphereCollectedSet v i)]
      at hcompl0
    exact le_antisymm prob_le_one (tsub_eq_zero_iff_le.mp hcompl0)
  refine prob_eq_inv_card_of_disjoint_symm hk hv (collectedSet v)
    (measurableSet_collectedSet v) (pairwise_disjoint_sphereCollectedSet v)
    (fun j₁ j₂ ↦ ?_) hunion j
  ext w; simp only [Set.mem_preimage, mem_collectedSet_iff, isCollected_iff]
  let σ : Equiv.Perm (Fin k) := Equiv.swap j₁ j₂
  have hperm_j1 :
      ⟪v j₂, signedPermOrthonormalLIE hv σ (fun _ ↦ Or.inl rfl) w⟫_ℝ = ⟪v j₁, w⟫_ℝ := by
    have h := inner_perm_one_eq hv σ j₁ w
    rwa [show σ j₁ = j₂ from Equiv.swap_apply_left j₁ j₂] at h
  refine ⟨fun h j' hj' ↦ ?_, fun h j' hj' ↦ ?_⟩
  · have hlt := h (σ j') (by simpa [σ] using σ.injective.ne hj')
    rw [inner_perm_one_eq hv σ j' w, hperm_j1] at hlt; exact hlt
  · obtain ⟨m, rfl⟩ := σ.surjective j'
    have hlt := h m (fun hmj ↦ hj' (by simpa [σ, Equiv.swap_apply_left] using congrArg σ hmj))
    rw [inner_perm_one_eq hv σ m w, hperm_j1]; exact hlt

/-- Ambient version of `prob_collect_eq_inv_card` for `collectedSet v j : Set E`. -/
theorem prob_collect_ambient_eq_inv_card [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {k : ℕ} (hk : 1 ≤ k) {v : Fin k → E} (hv : Orthonormal ℝ v) (j : Fin k) :
    uniformSphereMeasure_E E (collectedSet v j) = ENNReal.ofReal ((k : ℝ)⁻¹) ∧
      (uniformSphereMeasure_E E (collectedSet v j)).toReal = (k : ℝ)⁻¹ := by
  rw [uniformSphereMeasure_E_def,
    Measure.map_apply continuous_subtype_val.measurable (measurableSet_collectedSet v j),
    ← sphereCollectedSet_def]
  exact prob_collect_eq_inv_card hk hv j

/-- **Single-neuron non-orthogonal magnitude collection probability ($P = 1 / k$)**: for all
$k \ge 1$ and orthonormal $v : \mathrm{Fin}\; k \to E$, the event
`IsAbsCollected v j w ∧ ⟪v j, w⟫_ℝ ≠ 0` has uniform sphere probability $1 / k$. -/
theorem prob_absCollect_nonzero_eq_inv_card [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {k : ℕ} (hk : 1 ≤ k) {v : Fin k → E} (hv : Orthonormal ℝ v) (j : Fin k) :
    uniformSphereMeasure E (sphereAbsCollectedNonzeroSet v j) = ENNReal.ofReal ((k : ℝ)⁻¹) ∧
      (uniformSphereMeasure E (sphereAbsCollectedNonzeroSet v j)).toReal = (k : ℝ)⁻¹ := by
  let _ : Nontrivial E := nontrivial_of_orthonormal hk hv
  have hunion_ae :
      ∀ᵐ w : Metric.sphere (0 : E) 1 ∂(uniformSphereMeasure E),
        ∃ i : Fin k, IsAbsCollected v i w.1 ∧ ⟪v i, w.1⟫_ℝ ≠ 0 := by
    refine uniformSphereMeasure_ae_of_stdGaussian_cone hk hv
      (by rw [show {x : E | ∃ i : Fin k, IsAbsCollected v i x ∧ ⟪v i, x⟫_ℝ ≠ 0} =
            ⋃ i : Fin k, absCollectedNonzeroSet v i by ext; simp]
          exact MeasurableSet.iUnion fun i ↦ measurableSet_absCollectedNonzeroSet v i)
      (fun c hc x ⟨i, hi1, hi2⟩ ↦ ⟨i, fun j' hj' ↦ ?_, ?_⟩)
      (ae_exists_isAbsCollectedNonzero_stdGaussian hk hv)
    · rw [real_inner_smul_right, real_inner_smul_right, abs_mul, abs_mul, abs_of_pos hc]
      exact mul_lt_mul_of_pos_left (hi1 j' hj') hc
    · rw [real_inner_smul_right]; exact mul_ne_zero hc.ne' hi2
  have hcompl0 : uniformSphereMeasure E (⋃ i : Fin k, sphereAbsCollectedNonzeroSet v i)ᶜ = 0 := by
    rw [ae_iff] at hunion_ae
    rwa [show (⋃ i : Fin k, sphereAbsCollectedNonzeroSet v i)ᶜ =
        {w | ¬ ∃ i : Fin k, IsAbsCollected v i w.1 ∧ ⟪v i, w.1⟫_ℝ ≠ 0} by
      ext w; simp [sphereAbsCollectedNonzeroSet]]
  have hunion : uniformSphereMeasure E (⋃ i : Fin k, sphereAbsCollectedNonzeroSet v i) = 1 := by
    rw [prob_compl_eq_one_sub
      (MeasurableSet.iUnion fun i ↦ measurableSet_sphereAbsCollectedNonzeroSet v i)] at hcompl0
    exact le_antisymm prob_le_one (tsub_eq_zero_iff_le.mp hcompl0)
  refine prob_eq_inv_card_of_disjoint_symm hk hv (absCollectedNonzeroSet v)
    (measurableSet_absCollectedNonzeroSet v) (pairwise_disjoint_sphereAbsCollectedNonzeroSet v)
    (fun j₁ j₂ ↦ ?_) hunion j
  ext w; simp only [Set.mem_preimage, mem_absCollectedNonzeroSet_iff, isAbsCollected_iff]
  let σ : Equiv.Perm (Fin k) := Equiv.swap j₁ j₂
  have hperm_j1 :
      ⟪v j₂, signedPermOrthonormalLIE hv σ (fun _ ↦ Or.inl rfl) w⟫_ℝ = ⟪v j₁, w⟫_ℝ := by
    have h := inner_perm_one_eq hv σ j₁ w
    rwa [show σ j₁ = j₂ from Equiv.swap_apply_left j₁ j₂] at h
  refine ⟨fun ⟨h, hne⟩ ↦ ⟨fun j' hj' ↦ ?_, ?_⟩, fun ⟨h, hne⟩ ↦ ⟨fun j' hj' ↦ ?_, ?_⟩⟩
  · have hlt := h (σ j') (by simpa [σ] using σ.injective.ne hj')
    rw [inner_perm_one_eq hv σ j' w, hperm_j1] at hlt; exact hlt
  · rwa [hperm_j1] at hne
  · obtain ⟨m, rfl⟩ := σ.surjective j'
    have hlt := h m (fun hmj ↦ hj' (by simpa [σ, Equiv.swap_apply_left] using congrArg σ hmj))
    rw [inner_perm_one_eq hv σ m w, hperm_j1]; exact hlt
  · rwa [hperm_j1]

/-- Ambient version of `prob_absCollect_nonzero_eq_inv_card`. -/
theorem prob_absCollect_nonzero_ambient_eq_inv_card [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {k : ℕ} (hk : 1 ≤ k) {v : Fin k → E} (hv : Orthonormal ℝ v) (j : Fin k) :
    uniformSphereMeasure_E E (absCollectedNonzeroSet v j) = ENNReal.ofReal ((k : ℝ)⁻¹) ∧
      (uniformSphereMeasure_E E (absCollectedNonzeroSet v j)).toReal = (k : ℝ)⁻¹ := by
  rw [uniformSphereMeasure_E_def,
    Measure.map_apply continuous_subtype_val.measurable (measurableSet_absCollectedNonzeroSet v j),
    ← sphereAbsCollectedNonzeroSet_def]
  exact prob_absCollect_nonzero_eq_inv_card hk hv j

/-- **Single-neuron magnitude collection probability ($P_{\mathrm{abs}} = 1 / k$)**: for all
$k \ge 1$ and orthonormal $v : \mathrm{Fin}\; k \to E$, `IsAbsCollected v j w` has uniform sphere
probability $1 / k$. -/
theorem prob_absCollect_eq_inv_card [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {k : ℕ} (hk : 1 ≤ k) {v : Fin k → E} (hv : Orthonormal ℝ v) (j : Fin k) :
    uniformSphereMeasure E (sphereAbsCollectedSet v j) = ENNReal.ofReal ((k : ℝ)⁻¹) ∧
      (uniformSphereMeasure E (sphereAbsCollectedSet v j)).toReal = (k : ℝ)⁻¹ := by
  have hae : sphereAbsCollectedSet v j =ᵐ[uniformSphereMeasure E]
      sphereAbsCollectedNonzeroSet v j := by
    filter_upwards [ae_inner_ne_zero_all_uniformSphere hk hv] with w hnz
    exact ⟨fun h ↦ ⟨h, hnz j⟩, fun h ↦ h.1⟩
  rw [measure_congr hae]; exact prob_absCollect_nonzero_eq_inv_card hk hv j

/-- Ambient version of `prob_absCollect_eq_inv_card`. -/
theorem prob_absCollect_ambient_eq_inv_card [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {k : ℕ} (hk : 1 ≤ k) {v : Fin k → E} (hv : Orthonormal ℝ v) (j : Fin k) :
    uniformSphereMeasure_E E (absCollectedSet v j) = ENNReal.ofReal ((k : ℝ)⁻¹) ∧
      (uniformSphereMeasure_E E (absCollectedSet v j)).toReal = (k : ℝ)⁻¹ := by
  rw [uniformSphereMeasure_E_def,
    Measure.map_apply continuous_subtype_val.measurable (measurableSet_absCollectedSet v j),
    ← sphereAbsCollectedSet_def]
  exact prob_absCollect_eq_inv_card hk hv j

/-- **Positive-orthant collection probability ($P_+ = 1 / (k \cdot 2^k) < 1 / k$)**: adding the
positive-orthant condition $\forall j', 0 < \langle v_{j'}, w \rangle$ needed for `IsCollected`
directional convergence in odd-$p^*$ models reduces single-neuron probability from $1 / k$ to
$1 / (k \cdot 2^k)$. -/
theorem prob_collect_posOrthant_eq [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {k : ℕ} (hk : 1 ≤ k) {v : Fin k → E} (hv : Orthonormal ℝ v) (j : Fin k) :
    uniformSphereMeasure E (spherePosOrthantCollectedSet v j) =
        ENNReal.ofReal (((k : ℝ) * 2 ^ k)⁻¹) ∧
      (uniformSphereMeasure E (spherePosOrthantCollectedSet v j)).toReal =
        ((k : ℝ) * 2 ^ k)⁻¹ ∧
      ((k : ℝ) * 2 ^ k)⁻¹ < (k : ℝ)⁻¹ := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hpow_gt : (1 : ℝ) < 2 ^ k := one_lt_pow₀ (by norm_num) (by omega)
  have hlt_inv : ((k : ℝ) * 2 ^ k)⁻¹ < (k : ℝ)⁻¹ :=
    inv_strictAnti₀ hk_pos (lt_mul_of_one_lt_right hk_pos hpow_gt)
  let signChoice (f : Fin k → Bool) : Fin k → ℝ := fun m ↦ if f m then 1 else -1
  have hsignChoice : ∀ f m, signChoice f m = 1 ∨ signChoice f m = -1 := fun f m ↦ by
    dsimp only [signChoice]; cases f m <;> simp
  let U (f : Fin k → Bool) : E ≃ₗᵢ[ℝ] E :=
    signedPermOrthonormalLIE hv (Equiv.refl _) (hsignChoice f)
  let mapSph (f : Fin k → Bool) : Metric.sphere (0 : E) 1 → Metric.sphere (0 : E) 1 :=
    Subtype.map (U f) fun x hx ↦ by simpa using hx
  let B (f : Fin k → Bool) : Set (Metric.sphere (0 : E) 1) :=
    (mapSph f) ⁻¹' spherePosOrthantCollectedSet v j
  have hB_meas' : ∀ f, MeasurableSet (B f) := fun f ↦
    (measurableSet_spherePosOrthantCollectedSet v j).preimage
      ((U f).continuous.measurable.subtype_map _)
  have hB_eq : ∀ f, uniformSphereMeasure E (B f) =
      uniformSphereMeasure E (spherePosOrthantCollectedSet v j) := fun f ↦ by
    rw [← Measure.map_apply ((U f).continuous.measurable.subtype_map _)
      (measurableSet_spherePosOrthantCollectedSet v j), (U f).map_uniformSphereMeasure]
  have hB_mem : ∀ f (w : Metric.sphere (0 : E) 1), w ∈ B f ↔
      (∀ j' : Fin k, j' ≠ j →
        signChoice f j' * ⟪v j', (w : E)⟫_ℝ < signChoice f j * ⟪v j, (w : E)⟫_ℝ) ∧
      (∀ m : Fin k, 0 < signChoice f m * ⟪v m, (w : E)⟫_ℝ) := fun f w ↦ by
    simp only [B, Set.mem_preimage, mem_spherePosOrthantCollectedSet_iff, isCollected_iff]
    change (∀ j' : Fin k, j' ≠ j →
        ⟪v j', U f (w : E)⟫_ℝ < ⟪v j, U f (w : E)⟫_ℝ) ∧
      (∀ m : Fin k, 0 < ⟪v m, U f (w : E)⟫_ℝ) ↔ _
    simp_rw [show ∀ m : Fin k, ⟪v m, U f (w : E)⟫_ℝ = signChoice f m * ⟪v m, (w : E)⟫_ℝ from
      fun m ↦ inner_signedPermOrthonormalLIE hv (Equiv.refl _) (hsignChoice f) m (w : E)]
  have hB_disj : Pairwise (Disjoint on B) := fun f₁ f₂ hne ↦ Set.disjoint_left.mpr fun w h₁ h₂ ↦
      hne <| funext fun m ↦ by
    have h1 := ((hB_mem f₁ w).mp h₁).2 m
    have h2 := ((hB_mem f₂ w).mp h₂).2 m
    cases hfm₁ : f₁ m <;> cases hfm₂ : f₂ m <;> simp_all [signChoice] <;> linarith
  have hae_union : (⋃ f : Fin k → Bool, B f) =ᵐ[uniformSphereMeasure E]
      sphereAbsCollectedNonzeroSet v j := by
    filter_upwards [ae_inner_ne_zero_all_uniformSphere hk hv] with w hnz
    refine ⟨?_, ?_⟩
    · rintro ⟨S, ⟨f, rfl⟩, hwS⟩
      obtain ⟨hcoll, hpos⟩ := (hB_mem f w).mp hwS
      have habs : ∀ m : Fin k, signChoice f m * ⟪v m, (w : E)⟫_ℝ = |⟪v m, (w : E)⟫_ℝ| := fun m ↦ by
        rcases hsignChoice f m with h1 | hm1
        · have hm := hpos m; rw [h1, one_mul] at hm; rw [h1, one_mul, abs_of_pos hm]
        · have hm := hpos m; rw [hm1, neg_one_mul] at hm
          rw [hm1, neg_one_mul, abs_of_neg (neg_pos.mp hm)]
      exact mem_sphereAbsCollectedNonzeroSet_iff.mpr
        ⟨fun j' hj' ↦ by simpa [habs] using hcoll j' hj', hnz j⟩
    · intro hw
      obtain ⟨habs, _⟩ := mem_sphereAbsCollectedNonzeroSet_iff.mp hw
      let f : Fin k → Bool := fun m ↦ decide (0 < ⟪v m, (w : E)⟫_ℝ)
      have hpos : ∀ m : Fin k, signChoice f m * ⟪v m, (w : E)⟫_ℝ = |⟪v m, (w : E)⟫_ℝ| := fun m ↦ by
        by_cases hm : 0 < ⟪v m, (w : E)⟫_ℝ
        · simp [f, signChoice, hm, abs_of_pos hm]
        · simp [f, signChoice, hm, abs_of_neg (lt_of_le_of_ne (not_lt.mp hm) (hnz m))]
      refine Set.mem_iUnion.mpr ⟨f, (hB_mem f w).mpr ⟨fun j' hj' ↦ ?_, fun m ↦ ?_⟩⟩
      · simpa [hpos] using habs j' hj'
      · rw [hpos m]; exact abs_pos.mpr (hnz m)
  have hsum_eq : (2 ^ k : ℝ≥0∞) * uniformSphereMeasure E (spherePosOrthantCollectedSet v j) =
      ENNReal.ofReal ((k : ℝ)⁻¹) := by
    calc (2 ^ k : ℝ≥0∞) * uniformSphereMeasure E (spherePosOrthantCollectedSet v j)
        = ∑ _f : Fin k → Bool, uniformSphereMeasure E (spherePosOrthantCollectedSet v j) := by simp
      _ = ∑ f : Fin k → Bool, uniformSphereMeasure E (B f) :=
            Finset.sum_congr rfl fun f _ ↦ (hB_eq f).symm
      _ = uniformSphereMeasure E (⋃ f : Fin k → Bool, B f) :=
            (tsum_fintype _).symm.trans (measure_iUnion hB_disj hB_meas').symm
      _ = uniformSphereMeasure E (sphereAbsCollectedNonzeroSet v j) := measure_congr hae_union
      _ = ENNReal.ofReal ((k : ℝ)⁻¹) := (prob_absCollect_nonzero_eq_inv_card hk hv j).1
  have hval : uniformSphereMeasure E (spherePosOrthantCollectedSet v j) =
      ENNReal.ofReal (((k : ℝ) * 2 ^ k)⁻¹) := by
    rw [← one_mul (uniformSphereMeasure E _),
      ← ENNReal.inv_mul_cancel (by positivity : (2 ^ k : ℝ≥0∞) ≠ 0) (by finiteness),
      mul_assoc, hsum_eq, show (2 : ℝ≥0∞) ^ k = ((2 ^ k : ℕ) : ℝ≥0∞) from by norm_cast,
      ← ENNReal.ofReal_natCast (2 ^ k), Nat.cast_pow, Nat.cast_ofNat,
      ← ENNReal.ofReal_inv_of_pos (by positivity : (0 : ℝ) < 2 ^ k),
      ← ENNReal.ofReal_mul (by positivity), mul_inv, mul_comm ((2 ^ k : ℝ)⁻¹)]
  exact ⟨hval, by rw [hval, ENNReal.toReal_ofReal (by positivity)], hlt_inv⟩

/-- Ambient version of `prob_collect_posOrthant_eq`. -/
theorem prob_collect_posOrthant_ambient_eq [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {k : ℕ} (hk : 1 ≤ k) {v : Fin k → E} (hv : Orthonormal ℝ v) (j : Fin k) :
    uniformSphereMeasure_E E (posOrthantCollectedSet v j) =
        ENNReal.ofReal (((k : ℝ) * 2 ^ k)⁻¹) ∧
      (uniformSphereMeasure_E E (posOrthantCollectedSet v j)).toReal =
        ((k : ℝ) * 2 ^ k)⁻¹ ∧
      ((k : ℝ) * 2 ^ k)⁻¹ < (k : ℝ)⁻¹ := by
  rw [uniformSphereMeasure_E_def,
    Measure.map_apply continuous_subtype_val.measurable (measurableSet_posOrthantCollectedSet v j),
    ← spherePosOrthantCollectedSet_def]
  exact prob_collect_posOrthant_eq hk hv j

end SingleNeuronProbability

/-! ### Multi-Neuron Coupon-Collecting Bounds -/

section MultiNeuronBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma measurable_coe_pi_sphere {X : Type*} [NormedAddCommGroup X] [MeasurableSpace X]
    [BorelSpace X] (n : ℕ) :
    Measurable (fun W : Fin n → Metric.sphere (0 : X) 1 ↦ fun i : Fin n ↦ (W i : X)) :=
  Measurable.of_eval fun i ↦ continuous_subtype_val.measurable.comp (measurable_pi_apply i)

section WithBorel

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private lemma map_coe_pi_uniformSphereMeasure [Nontrivial E] (n : ℕ) :
    (Measure.pi fun _ : Fin n ↦ uniformSphereMeasure E).map (fun W i ↦ (W i : E)) =
      Measure.pi fun _ : Fin n ↦ uniformSphereMeasure_E E := by
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply (measurable_coe_pi_sphere n) (MeasurableSet.univ_pi hs),
    show (fun W : Fin n → Metric.sphere (0 : E) 1 ↦ fun i ↦ (W i : E)) ⁻¹' Set.pi Set.univ s =
      Set.pi Set.univ fun i ↦ ((↑) : Metric.sphere (0 : E) 1 → E) ⁻¹' s i by ext W; simp,
    Measure.pi_pi]
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [uniformSphereMeasure_E_def, Measure.map_apply continuous_subtype_val.measurable (hs i)]

private lemma measure_pi_uncollected_single_of_eq [Nontrivial E] {n k : ℕ} (hk : 1 ≤ k)
    {S : Fin k → Set (Metric.sphere (0 : E) 1)} (hS_meas : ∀ j : Fin k, MeasurableSet (S j))
    (hS_prob : ∀ j : Fin k, uniformSphereMeasure E (S j) = ENNReal.ofReal ((k : ℝ)⁻¹))
    (j : Fin k) :
    ((Measure.pi fun _ : Fin n ↦ uniformSphereMeasure E)
      (Set.pi Set.univ fun _ : Fin n ↦ (S j)ᶜ)).toReal = (1 - (k : ℝ)⁻¹) ^ n := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hsingle : ∀ _ : Fin n, (uniformSphereMeasure E (S j)ᶜ).toReal = 1 - (k : ℝ)⁻¹ := fun _ ↦ by
    rw [prob_compl_eq_one_sub (hS_meas j), hS_prob j,
      ENNReal.toReal_sub_of_le (ENNReal.ofReal_le_one.mpr
        (inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr hk))) ENNReal.one_ne_top,
      ENNReal.toReal_one, ENNReal.toReal_ofReal (inv_nonneg.mpr hk_pos.le)]
  rw [Measure.pi_pi, ENNReal.toReal_prod, Finset.prod_congr rfl fun i _ ↦ hsingle i,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private lemma coupon_collect_upper_of_eq_inv_card {n k : ℕ} (hk : 1 ≤ k) {v : Fin k → E}
    (hv : Orthonormal ℝ v) {S : Fin k → Set (Metric.sphere (0 : E) 1)}
    (hS_meas : ∀ j : Fin k, MeasurableSet (S j))
    (hS_prob : ∀ j : Fin k, uniformSphereMeasure E (S j) = ENNReal.ofReal ((k : ℝ)⁻¹))
    (F : Set (Fin n → Metric.sphere (0 : E) 1))
    (hF : F = ⋃ j : Fin k, Set.pi Set.univ fun _ : Fin n ↦ (S j)ᶜ) :
    let μ_prod := Measure.pi fun _ : Fin n ↦ uniformSphereMeasure E
    (μ_prod F).toReal ≤ (k : ℝ) * (1 - (k : ℝ)⁻¹) ^ n ∧
      (k : ℝ) * (1 - (k : ℝ)⁻¹) ^ n ≤ (k : ℝ) * Real.exp (-(n : ℝ) / (k : ℝ)) ∧
      (μ_prod F).toReal ≤ (k : ℝ) * Real.exp (-(n : ℝ) / (k : ℝ)) ∧
      (2 ≤ k → ∀ {ε : ℝ}, 0 < ε → (1 + ε) * (k : ℝ) * Real.log (k : ℝ) ≤ (n : ℝ) →
        (μ_prod F).toReal < (k : ℝ) ^ (-ε)) := by
  intro μ_prod
  let _ : Nontrivial E := nontrivial_of_orthonormal hk hv
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have h1m_nn : 0 ≤ 1 - (k : ℝ)⁻¹ :=
    sub_nonneg.mpr (inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr hk))
  have hub_enn : μ_prod F ≤ ∑ j : Fin k, μ_prod (Set.pi Set.univ fun _ : Fin n ↦ (S j)ᶜ) := by
    rw [hF]; exact (measure_iUnion_le _).trans_eq (tsum_fintype _)
  have hsum_fin : (∑ j : Fin k, μ_prod (Set.pi Set.univ fun _ : Fin n ↦ (S j)ᶜ)) ≠ ∞ :=
    ENNReal.sum_lt_top.mpr (fun j _ ↦ measure_lt_top _ _) |>.ne
  have hub : (μ_prod F).toReal ≤ (k : ℝ) * (1 - (k : ℝ)⁻¹) ^ n := by
    refine (ENNReal.toReal_mono hsum_fin hub_enn).trans_eq ?_
    rw [ENNReal.toReal_sum fun j _ ↦ measure_ne_top _ _,
      Finset.sum_congr rfl fun j _ ↦ measure_pi_uncollected_single_of_eq hk hS_meas hS_prob j,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hexp : (k : ℝ) * (1 - (k : ℝ)⁻¹) ^ n ≤ (k : ℝ) * Real.exp (-(n : ℝ) / (k : ℝ)) := by
    refine mul_le_mul_of_nonneg_left ?_ hk_pos.le
    exact (pow_le_pow_left₀ h1m_nn (Real.one_sub_le_exp_neg _) n).trans_eq
      (by rw [← Real.exp_nat_mul]; congr 1; ring)
  refine ⟨hub, hexp, hub.trans hexp, fun hk2 {ε} hε hn ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · have hlog_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast hk2)
    have hpos_lhs : 0 < (1 + ε) * (k : ℝ) * Real.log (k : ℝ) := by positivity
    rw [Nat.cast_zero] at hn; linarith
  · have hstrict_1m : 1 - (k : ℝ)⁻¹ < Real.exp (-(k : ℝ)⁻¹) := by
      linarith [Real.add_one_lt_exp (neg_ne_zero.mpr (inv_ne_zero hk_pos.ne'))]
    have hstrict_pow : (1 - (k : ℝ)⁻¹) ^ n < Real.exp (-(n : ℝ) / (k : ℝ)) :=
      (pow_lt_pow_left₀ hstrict_1m h1m_nn hn_pos.ne').trans_eq
        (by rw [← Real.exp_nat_mul]; congr 1; ring)
    have hdiv_le : -(n : ℝ) / (k : ℝ) ≤ -(1 + ε) * Real.log (k : ℝ) := by
      rw [div_le_iff₀ hk_pos]; linarith
    have hrpow_eq : (k : ℝ) * Real.exp (-(1 + ε) * Real.log (k : ℝ)) = (k : ℝ) ^ (-ε) := by
      rw [show -(1 + ε) * Real.log (k : ℝ) =
          -Real.log (k : ℝ) + Real.log (k : ℝ) * (-ε) by ring,
        Real.exp_add, Real.exp_neg, Real.exp_log hk_pos, ← mul_assoc,
        mul_inv_cancel₀ hk_pos.ne', one_mul, ← Real.rpow_def_of_pos hk_pos]
    exact hub.trans_lt ((mul_lt_mul_of_pos_left hstrict_pow hk_pos).trans_le
      ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hdiv_le) hk_pos.le).trans_eq hrpow_eq))

private lemma coupon_collect_lower_of_eq_inv_card {n k : ℕ} (hk : 1 ≤ k) {v : Fin k → E}
    (hv : Orthonormal ℝ v) {S : Fin k → Set (Metric.sphere (0 : E) 1)}
    (hS_meas : ∀ j : Fin k, MeasurableSet (S j))
    (hS_prob : ∀ j : Fin k, uniformSphereMeasure E (S j) = ENNReal.ofReal ((k : ℝ)⁻¹))
    (F : Set (Fin n → Metric.sphere (0 : E) 1))
    (hF : (Set.pi Set.univ fun _ : Fin n ↦ (S ⟨0, hk⟩)ᶜ) ⊆ F) :
    (1 - (k : ℝ)⁻¹) ^ n ≤
      ((Measure.pi fun _ : Fin n ↦ uniformSphereMeasure E) F).toReal := by
  let _ : Nontrivial E := nontrivial_of_orthonormal hk hv
  have hle := ENNReal.toReal_mono
    (measure_ne_top (Measure.pi fun _ : Fin n ↦ uniformSphereMeasure E) _) (measure_mono hF)
  rwa [measure_pi_uncollected_single_of_eq hk hS_meas hS_prob ⟨0, hk⟩] at hle

private lemma measure_pi_ambient_preimage_eq {n k : ℕ} (hk : 1 ≤ k) {v : Fin k → E}
    (hv : Orthonormal ℝ v) {A : Fin k → Set E} (hA_meas : ∀ j : Fin k, MeasurableSet (A j))
    (FA : Set (Fin n → E)) (hFA : FA = ⋃ j : Fin k, Set.pi Set.univ fun _ : Fin n ↦ (A j)ᶜ) :
    (Measure.pi fun _ : Fin n ↦ uniformSphereMeasure_E E) FA =
      (Measure.pi fun _ : Fin n ↦ uniformSphereMeasure E) ((fun W i ↦ (W i : E)) ⁻¹' FA) := by
  let _ : Nontrivial E := nontrivial_of_orthonormal hk hv
  have hmeas_FA : MeasurableSet FA :=
    hFA ▸ MeasurableSet.iUnion fun j ↦ MeasurableSet.univ_pi fun _ ↦ (hA_meas j).compl
  rw [← map_coe_pi_uniformSphereMeasure n, Measure.map_apply (measurable_coe_pi_sphere n) hmeas_FA]

/-- **Mild overparameterization upper bound** (Section 2.3, lines 432–438): for $n$ i.i.d.
unit-sphere neurons under `Measure.pi (fun _ : Fin n ↦ uniformSphereMeasure E)` and orthonormal
index vectors $v : \mathrm{Fin}\; k \to E$ ($k \ge 1$),
$\Pr[\exists j,\; \forall i,\; \neg\mathrm{IsCollected}\; v\; j\; (W_i)] \le k(1 - 1/k)^n \le
k \exp(-n/k)$, strictly below $k^{-\varepsilon}$ whenever $n \ge (1 + \varepsilon) k \ln k$. -/
theorem prob_uncollected_le {n k : ℕ} (hk : 1 ≤ k) {v : Fin k → E}
    (hv : Orthonormal ℝ v) :
    let μ_prod := Measure.pi fun _ : Fin n ↦ uniformSphereMeasure E
    (μ_prod (sphereUncollectedAllSet n k v)).toReal ≤ (k : ℝ) * (1 - (k : ℝ)⁻¹) ^ n ∧
      (k : ℝ) * (1 - (k : ℝ)⁻¹) ^ n ≤ (k : ℝ) * Real.exp (-(n : ℝ) / (k : ℝ)) ∧
      (μ_prod (sphereUncollectedAllSet n k v)).toReal ≤
        (k : ℝ) * Real.exp (-(n : ℝ) / (k : ℝ)) ∧
      (2 ≤ k → ∀ {ε : ℝ}, 0 < ε → (1 + ε) * (k : ℝ) * Real.log (k : ℝ) ≤ (n : ℝ) →
        (μ_prod (sphereUncollectedAllSet n k v)).toReal < (k : ℝ) ^ (-ε)) :=
  coupon_collect_upper_of_eq_inv_card hk hv (measurableSet_sphereCollectedSet v)
    (fun j ↦ (prob_collect_eq_inv_card hk hv j).1) (sphereUncollectedAllSet n k v)
    (by ext W; simp [sphereUncollectedAllSet, sphereCollectedSet])

/-- Ambient version of `prob_uncollected_le` for `uncollectedAllSet n k v : Set (Fin n → E)`. -/
theorem prob_uncollected_ambient_le {n k : ℕ} (hk : 1 ≤ k) {v : Fin k → E}
    (hv : Orthonormal ℝ v) :
    let μ_amb := Measure.pi fun _ : Fin n ↦ uniformSphereMeasure_E E
    (μ_amb (uncollectedAllSet n k v)).toReal ≤ (k : ℝ) * (1 - (k : ℝ)⁻¹) ^ n ∧
      (k : ℝ) * (1 - (k : ℝ)⁻¹) ^ n ≤ (k : ℝ) * Real.exp (-(n : ℝ) / (k : ℝ)) ∧
      (μ_amb (uncollectedAllSet n k v)).toReal ≤
        (k : ℝ) * Real.exp (-(n : ℝ) / (k : ℝ)) ∧
      (2 ≤ k → ∀ {ε : ℝ}, 0 < ε → (1 + ε) * (k : ℝ) * Real.log (k : ℝ) ≤ (n : ℝ) →
        (μ_amb (uncollectedAllSet n k v)).toReal < (k : ℝ) ^ (-ε)) := by
  intro μ_amb
  rw [show μ_amb (uncollectedAllSet n k v) = _ from measure_pi_ambient_preimage_eq hk hv
    (measurableSet_collectedSet v) (uncollectedAllSet n k v)
    (by ext W; simp [uncollectedAllSet, collectedSet]), ← sphereUncollectedAllSet_def]
  exact prob_uncollected_le hk hv

/-- Upper coupon-collecting bounds for `sphereAbsUncollectedAllSet n k v` (`IsAbsCollected`). -/
theorem prob_absUncollected_le {n k : ℕ} (hk : 1 ≤ k) {v : Fin k → E} (hv : Orthonormal ℝ v) :
    let μ_prod := Measure.pi fun _ : Fin n ↦ uniformSphereMeasure E
    (μ_prod (sphereAbsUncollectedAllSet n k v)).toReal ≤ (k : ℝ) * (1 - (k : ℝ)⁻¹) ^ n ∧
      (k : ℝ) * (1 - (k : ℝ)⁻¹) ^ n ≤ (k : ℝ) * Real.exp (-(n : ℝ) / (k : ℝ)) ∧
      (μ_prod (sphereAbsUncollectedAllSet n k v)).toReal ≤
        (k : ℝ) * Real.exp (-(n : ℝ) / (k : ℝ)) ∧
      (2 ≤ k → ∀ {ε : ℝ}, 0 < ε → (1 + ε) * (k : ℝ) * Real.log (k : ℝ) ≤ (n : ℝ) →
        (μ_prod (sphereAbsUncollectedAllSet n k v)).toReal < (k : ℝ) ^ (-ε)) :=
  coupon_collect_upper_of_eq_inv_card hk hv (measurableSet_sphereAbsCollectedSet v)
    (fun j ↦ (prob_absCollect_eq_inv_card hk hv j).1) (sphereAbsUncollectedAllSet n k v)
    (by ext W; simp [sphereAbsUncollectedAllSet, sphereAbsCollectedSet])

/-- Ambient version of `prob_absUncollected_le` for `absUncollectedAllSet n k v`. -/
theorem prob_absUncollected_ambient_le {n k : ℕ} (hk : 1 ≤ k) {v : Fin k → E}
    (hv : Orthonormal ℝ v) :
    let μ_amb := Measure.pi fun _ : Fin n ↦ uniformSphereMeasure_E E
    (μ_amb (absUncollectedAllSet n k v)).toReal ≤ (k : ℝ) * (1 - (k : ℝ)⁻¹) ^ n ∧
      (k : ℝ) * (1 - (k : ℝ)⁻¹) ^ n ≤ (k : ℝ) * Real.exp (-(n : ℝ) / (k : ℝ)) ∧
      (μ_amb (absUncollectedAllSet n k v)).toReal ≤
        (k : ℝ) * Real.exp (-(n : ℝ) / (k : ℝ)) ∧
      (2 ≤ k → ∀ {ε : ℝ}, 0 < ε → (1 + ε) * (k : ℝ) * Real.log (k : ℝ) ≤ (n : ℝ) →
        (μ_amb (absUncollectedAllSet n k v)).toReal < (k : ℝ) ^ (-ε)) := by
  intro μ_amb
  rw [show μ_amb (absUncollectedAllSet n k v) = _ from measure_pi_ambient_preimage_eq hk hv
    (measurableSet_absCollectedSet v) (absUncollectedAllSet n k v)
    (by ext W; simp [absUncollectedAllSet, absCollectedSet]), ← sphereAbsUncollectedAllSet_def]
  exact prob_absUncollected_le hk hv

/-- Upper coupon-collecting bounds for `sphereAbsNonzeroUncollectedAllSet n k v`
(`IsAbsCollected ∧ ⟪v j, w⟫_ℝ ≠ 0`), connecting the $1 / k$ bound directly to the hypotheses of
even-$\sigma^*$ convergence in `mildOverparam_directional_convergence`. -/
theorem prob_absNonzeroUncollected_le {n k : ℕ} (hk : 1 ≤ k) {v : Fin k → E}
    (hv : Orthonormal ℝ v) :
    let μ_prod := Measure.pi fun _ : Fin n ↦ uniformSphereMeasure E
    (μ_prod (sphereAbsNonzeroUncollectedAllSet n k v)).toReal ≤ (k : ℝ) * (1 - (k : ℝ)⁻¹) ^ n ∧
      (k : ℝ) * (1 - (k : ℝ)⁻¹) ^ n ≤ (k : ℝ) * Real.exp (-(n : ℝ) / (k : ℝ)) ∧
      (μ_prod (sphereAbsNonzeroUncollectedAllSet n k v)).toReal ≤
        (k : ℝ) * Real.exp (-(n : ℝ) / (k : ℝ)) ∧
      (2 ≤ k → ∀ {ε : ℝ}, 0 < ε → (1 + ε) * (k : ℝ) * Real.log (k : ℝ) ≤ (n : ℝ) →
        (μ_prod (sphereAbsNonzeroUncollectedAllSet n k v)).toReal < (k : ℝ) ^ (-ε)) :=
  coupon_collect_upper_of_eq_inv_card hk hv (measurableSet_sphereAbsCollectedNonzeroSet v)
    (fun j ↦ (prob_absCollect_nonzero_eq_inv_card hk hv j).1)
    (sphereAbsNonzeroUncollectedAllSet n k v)
    (by ext W; simp [sphereAbsNonzeroUncollectedAllSet, sphereAbsCollectedNonzeroSet])

/-- Ambient version of `prob_absNonzeroUncollected_le`. -/
theorem prob_absNonzeroUncollected_ambient_le {n k : ℕ} (hk : 1 ≤ k) {v : Fin k → E}
    (hv : Orthonormal ℝ v) :
    let μ_amb := Measure.pi fun _ : Fin n ↦ uniformSphereMeasure_E E
    (μ_amb (absNonzeroUncollectedAllSet n k v)).toReal ≤ (k : ℝ) * (1 - (k : ℝ)⁻¹) ^ n ∧
      (k : ℝ) * (1 - (k : ℝ)⁻¹) ^ n ≤ (k : ℝ) * Real.exp (-(n : ℝ) / (k : ℝ)) ∧
      (μ_amb (absNonzeroUncollectedAllSet n k v)).toReal ≤
        (k : ℝ) * Real.exp (-(n : ℝ) / (k : ℝ)) ∧
      (2 ≤ k → ∀ {ε : ℝ}, 0 < ε → (1 + ε) * (k : ℝ) * Real.log (k : ℝ) ≤ (n : ℝ) →
        (μ_amb (absNonzeroUncollectedAllSet n k v)).toReal < (k : ℝ) ^ (-ε)) := by
  intro μ_amb
  rw [show μ_amb (absNonzeroUncollectedAllSet n k v) = _ from measure_pi_ambient_preimage_eq hk hv
    (measurableSet_absCollectedNonzeroSet v) (absNonzeroUncollectedAllSet n k v)
    (by ext W; simp [absNonzeroUncollectedAllSet, absCollectedNonzeroSet]),
    ← sphereAbsNonzeroUncollectedAllSet_def]
  exact prob_absNonzeroUncollected_le hk hv

end WithBorel

/-- Proportional-regime limit $(1 - 1/k)^{n(k)} \to e^{-\gamma}$ as $k \to \infty$ whenever
$n(k) / k \to \gamma$ (Section 2.3, line 445). -/
theorem tendsto_one_sub_inv_pow_of_tendsto_div {n : ℕ → ℕ} {γ : ℝ}
    (hγ : Tendsto (fun k : ℕ ↦ (n k : ℝ) / (k : ℝ)) atTop (𝓝 γ)) :
    Tendsto (fun k : ℕ ↦ (1 - (k : ℝ)⁻¹) ^ (n k)) atTop (𝓝 (Real.exp (-γ))) := by
  have hlog : Tendsto (fun k : ℕ ↦ (n k : ℝ) * Real.log (1 - (k : ℝ)⁻¹)) atTop (𝓝 (-γ)) := by
    have hderiv : HasDerivAt (fun x : ℝ ↦ Real.log (1 - x)) (-1) 0 := by
      simpa using ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id 0)).log (by norm_num)
    have hinv0 : Tendsto (fun k : ℕ ↦ (k : ℝ)⁻¹) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
        ((eventually_gt_atTop 0).mono fun k hk ↦ inv_ne_zero (Nat.cast_ne_zero.mpr hk.ne'))
    have hprod := hγ.mul (hderiv.tendsto_slope_zero.comp hinv0)
    rw [mul_neg_one] at hprod
    refine hprod.congr' ((eventually_gt_atTop 1).mono fun k hk ↦ ?_)
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [Function.comp_apply, Real.log_one, zero_add, sub_zero, smul_eq_mul]
    field_simp [hk_ne]
  refine (Real.continuous_exp.continuousAt.tendsto.comp hlog).congr'
    ((eventually_gt_atTop 1).mono fun k hk ↦ ?_)
  have hpos : 0 < 1 - (k : ℝ)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ (by exact_mod_cast hk))
  simp only [Function.comp_apply]
  rw [← Real.rpow_natCast (1 - (k : ℝ)⁻¹) (n k), Real.rpow_def_of_pos hpos, mul_comm]

/-- **Single-direction lower bound and proportional limit** (Section 2.3, lines 441–448):
$(1 - 1/k)^n \le \Pr[\exists j,\; \forall i,\; \neg\mathrm{IsCollected}\; v\; j\; (W_i)]$, and in
the proportional scaling $n(k) / k \to \gamma$ as $k \to \infty$, the lower bound converges to
$\exp(-\gamma)$. -/
theorem prob_uncollected_ge_and_tendsto [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] :
    (∀ {n k : ℕ} (_hk : 1 ≤ k) {v : Fin k → E} (_hv : Orthonormal ℝ v),
      (1 - (k : ℝ)⁻¹) ^ n ≤
        ((Measure.pi fun _ : Fin n ↦ uniformSphereMeasure E)
          (sphereUncollectedAllSet n k v)).toReal) ∧
    (∀ {n : ℕ → ℕ} {γ : ℝ},
      Tendsto (fun k : ℕ ↦ (n k : ℝ) / (k : ℝ)) atTop (𝓝 γ) →
      Tendsto (fun k : ℕ ↦ (1 - (k : ℝ)⁻¹) ^ (n k)) atTop (𝓝 (Real.exp (-γ)))) :=
  ⟨fun {n k} hk {v} hv ↦ coupon_collect_lower_of_eq_inv_card hk hv
      (measurableSet_sphereCollectedSet v) (fun j ↦ (prob_collect_eq_inv_card hk hv j).1)
      (sphereUncollectedAllSet n k v)
      (fun _ hW ↦ mem_sphereUncollectedAllSet_iff.mpr ⟨⟨0, hk⟩, fun i ↦ hW i (Set.mem_univ i)⟩),
   fun hγ ↦ tendsto_one_sub_inv_pow_of_tendsto_div hγ⟩

/-- Ambient version of `prob_uncollected_ge_and_tendsto` for `uncollectedAllSet n k v`. -/
theorem prob_uncollected_ambient_ge_and_tendsto [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {n k : ℕ} (hk : 1 ≤ k) {v : Fin k → E} (hv : Orthonormal ℝ v) :
    (1 - (k : ℝ)⁻¹) ^ n ≤
      ((Measure.pi fun _ : Fin n ↦ uniformSphereMeasure_E E)
        (uncollectedAllSet n k v)).toReal := by
  rw [measure_pi_ambient_preimage_eq hk hv (measurableSet_collectedSet v)
    (uncollectedAllSet n k v) (by ext W; simp [uncollectedAllSet, collectedSet]),
    ← sphereUncollectedAllSet_def]
  exact (prob_uncollected_ge_and_tendsto (E := E)).1 hk hv

/-- Lower bound and proportional limit for `sphereAbsUncollectedAllSet n k v` (`IsAbsCollected`). -/
theorem prob_absUncollected_ge_and_tendsto [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] :
    (∀ {n k : ℕ} (_hk : 1 ≤ k) {v : Fin k → E} (_hv : Orthonormal ℝ v),
      (1 - (k : ℝ)⁻¹) ^ n ≤
        ((Measure.pi fun _ : Fin n ↦ uniformSphereMeasure E)
          (sphereAbsUncollectedAllSet n k v)).toReal) ∧
    (∀ {n : ℕ → ℕ} {γ : ℝ},
      Tendsto (fun k : ℕ ↦ (n k : ℝ) / (k : ℝ)) atTop (𝓝 γ) →
      Tendsto (fun k : ℕ ↦ (1 - (k : ℝ)⁻¹) ^ (n k)) atTop (𝓝 (Real.exp (-γ)))) :=
  ⟨fun {n k} hk {v} hv ↦ coupon_collect_lower_of_eq_inv_card hk hv
      (measurableSet_sphereAbsCollectedSet v) (fun j ↦ (prob_absCollect_eq_inv_card hk hv j).1)
      (sphereAbsUncollectedAllSet n k v)
      (fun _ hW ↦ mem_sphereAbsUncollectedAllSet_iff.mpr
        ⟨⟨0, hk⟩, fun i ↦ hW i (Set.mem_univ i)⟩),
   fun hγ ↦ tendsto_one_sub_inv_pow_of_tendsto_div hγ⟩

/-- Ambient version of `prob_absUncollected_ge_and_tendsto` for `absUncollectedAllSet n k v`. -/
theorem prob_absUncollected_ambient_ge_and_tendsto [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] {n k : ℕ} (hk : 1 ≤ k) {v : Fin k → E} (hv : Orthonormal ℝ v) :
    (1 - (k : ℝ)⁻¹) ^ n ≤
      ((Measure.pi fun _ : Fin n ↦ uniformSphereMeasure_E E)
        (absUncollectedAllSet n k v)).toReal := by
  rw [measure_pi_ambient_preimage_eq hk hv (measurableSet_absCollectedSet v)
    (absUncollectedAllSet n k v) (by ext W; simp [absUncollectedAllSet, absCollectedSet]),
    ← sphereAbsUncollectedAllSet_def]
  exact (prob_absUncollected_ge_and_tendsto (E := E)).1 hk hv

/-- Lower bound and proportional limit for `sphereAbsNonzeroUncollectedAllSet n k v`. -/
theorem prob_absNonzeroUncollected_ge_and_tendsto [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] :
    (∀ {n k : ℕ} (_hk : 1 ≤ k) {v : Fin k → E} (_hv : Orthonormal ℝ v),
      (1 - (k : ℝ)⁻¹) ^ n ≤
        ((Measure.pi fun _ : Fin n ↦ uniformSphereMeasure E)
          (sphereAbsNonzeroUncollectedAllSet n k v)).toReal) ∧
    (∀ {n : ℕ → ℕ} {γ : ℝ},
      Tendsto (fun k : ℕ ↦ (n k : ℝ) / (k : ℝ)) atTop (𝓝 γ) →
      Tendsto (fun k : ℕ ↦ (1 - (k : ℝ)⁻¹) ^ (n k)) atTop (𝓝 (Real.exp (-γ)))) :=
  ⟨fun {n k} hk {v} hv ↦ coupon_collect_lower_of_eq_inv_card hk hv
      (measurableSet_sphereAbsCollectedNonzeroSet v)
      (fun j ↦ (prob_absCollect_nonzero_eq_inv_card hk hv j).1)
      (sphereAbsNonzeroUncollectedAllSet n k v)
      (fun _ hW ↦ mem_sphereAbsNonzeroUncollectedAllSet_iff.mpr
        ⟨⟨0, hk⟩, fun i ↦ hW i (Set.mem_univ i)⟩),
   fun hγ ↦ tendsto_one_sub_inv_pow_of_tendsto_div hγ⟩

/-- Ambient version of `prob_absNonzeroUncollected_ge_and_tendsto`. -/
theorem prob_absNonzeroUncollected_ambient_ge_and_tendsto [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {n k : ℕ} (hk : 1 ≤ k) {v : Fin k → E}
    (hv : Orthonormal ℝ v) :
    (1 - (k : ℝ)⁻¹) ^ n ≤
      ((Measure.pi fun _ : Fin n ↦ uniformSphereMeasure_E E)
        (absNonzeroUncollectedAllSet n k v)).toReal := by
  rw [measure_pi_ambient_preimage_eq hk hv (measurableSet_absCollectedNonzeroSet v)
    (absNonzeroUncollectedAllSet n k v)
    (by ext W; simp [absNonzeroUncollectedAllSet, absCollectedNonzeroSet]),
    ← sphereAbsNonzeroUncollectedAllSet_def]
  exact (prob_absNonzeroUncollected_ge_and_tendsto (E := E)).1 hk hv

end MultiNeuronBounds

/-! ### Dynamical Corollary: Decoupled Multi-Neuron Directional Convergence -/

section DynamicalCorollary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma filter_val_lt_one_eq_singleton {k : ℕ} (hk0 : 0 < k) :
    (Finset.univ.filter (fun m : Fin k ↦ m.val < 1)) = {⟨0, hk0⟩} := by
  ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  exact ⟨fun hm ↦ Fin.ext (by simp; omega), fun hm ↦ by subst hm; simp⟩

private lemma single_neuron_converge_of_isCollected {k p_star : ℕ} (hp : 3 ≤ p_star)
    {v : Fin k → E} (hv : Orthonormal ℝ v) (C : ℝ) {w₀ : E} (hw₀ : ‖w₀‖ = 1) {j : Fin k}
    (hcoll : IsCollected v j w₀) {σ : ℝ → ℝ}
    (hc_pos : 0 < corrCoeff σ (normHermite p_star) p_star)
    (hu₀_nn : ∀ j' : Fin k, 0 ≤ ⟪v j', w₀⟫_ℝ) (hu₀_pos : 0 < ⟪v j, w₀⟫_ℝ) {w : ℝ → E}
    (hflow : IsSphericalGradientFlow (dualSphereLoss σ (normHermite p_star) v C) w₀ w) :
    Tendsto w atTop (𝓝 (v j)) := by
  have hk0 : 0 < k := Nat.zero_lt_of_lt j.isLt
  let zero_k : Fin k := ⟨0, hk0⟩
  let τ : Equiv.Perm (Fin k) := Equiv.swap zero_k j
  let v' : Fin k → E := fun m ↦ v (τ m)
  have hloss_eq : dualSphereLoss σ (normHermite p_star) v' C =
      dualSphereLoss σ (normHermite p_star) v C := by
    ext x; simp only [dualSphereLoss_apply, v']
    rw [Equiv.sum_comp τ (fun m ↦ dualActivation σ (normHermite p_star) ⟪v m, x⟫_ℝ)]
  have hu₀'_lt : ∀ m : Fin k, 1 ≤ m.val → ⟪v' m, w₀⟫_ℝ < ⟪v' zero_k, w₀⟫_ℝ := fun m hm ↦ by
    have hτ_ne : τ m ≠ j := by
      rw [← show τ zero_k = j by simp [τ]]
      exact τ.injective.ne fun h ↦ by have hv0 := congrArg Fin.val h; simp [zero_k] at hv0; omega
    simpa [v', zero_k, τ] using hcoll (τ m) hτ_ne
  have hlim := ((prop_dir_converge hp le_rfl hk0 (hv.comp τ τ.injective) C hw₀).1 hc_pos
    (fun m ↦ hu₀_nn (τ m)) (by simpa [v', zero_k, τ] using hu₀_pos)
    (fun m hm ↦ by rw [show m = zero_k from Fin.ext (by simp [zero_k]; omega)])
    hu₀'_lt (hloss_eq.symm ▸ hflow)).2.2
  rw [filter_val_lt_one_eq_singleton hk0, Finset.sum_singleton, Nat.cast_one, Real.sqrt_one,
    inv_one, one_smul] at hlim
  simpa [zero_k, τ] using hlim

private lemma single_neuron_converge_of_isAbsCollected {k p_star : ℕ} (hp : 3 ≤ p_star)
    {v : Fin k → E} (hv : Orthonormal ℝ v) (C : ℝ) {w₀ : E} (hw₀ : ‖w₀‖ = 1) {j : Fin k}
    (hcoll : IsAbsCollected v j w₀) (hne0 : ⟪v j, w₀⟫_ℝ ≠ 0)
    {σ σ_star : ℝ → ℝ} {lam_max : ℝ} (hlam : 1 < lam_max)
    (hp_exp : HasInformationExponent σ_star p_star) (heven : Function.Even σ_star)
    (hc : AssumpHermiteCoeff σ σ_star p_star) (hc_pos : AssumpPosInitCoeff σ σ_star p_star)
    (hconv_ser : AssumpSeriesConvergence σ σ_star p_star lam_max) {w : ℝ → E}
    (hflow : IsSphericalGradientFlow (dualSphereLoss σ σ_star v C) w₀ w) :
    Tendsto w atTop (𝓝 (Real.sign ⟪v j, w₀⟫_ℝ • v j)) := by
  have hk0 : 0 < k := Nat.zero_lt_of_lt j.isLt
  let zero_k : Fin k := ⟨0, hk0⟩
  let τ : Equiv.Perm (Fin k) := Equiv.swap zero_k j
  let v' : Fin k → E := fun m ↦ v (τ m)
  have hloss_eq : dualSphereLoss σ σ_star v' C = dualSphereLoss σ σ_star v C := by
    ext x; simp only [dualSphereLoss_apply, v']
    rw [Equiv.sum_comp τ (fun m ↦ dualActivation σ σ_star ⟪v m, x⟫_ℝ)]
  have hu₀'_lt : ∀ m : Fin k, 1 ≤ m.val → |⟪v' m, w₀⟫_ℝ| < |⟪v' zero_k, w₀⟫_ℝ| := fun m hm ↦ by
    have hτ_ne : τ m ≠ j := by
      rw [← show τ zero_k = j by simp [τ]]
      exact τ.injective.ne fun h ↦ by have hv0 := congrArg Fin.val h; simp [zero_k] at hv0; omega
    simpa [v', zero_k, τ] using hcoll (τ m) hτ_ne
  have hlim := ((prop_dir_converge hp le_rfl hk0 (hv.comp τ τ.injective) C hw₀).2 hlam hp_exp
    heven hc hc_pos hconv_ser (by simpa [v', zero_k, τ] using hne0)
    (fun m hm ↦ by rw [show m = zero_k from Fin.ext (by simp [zero_k]; omega)])
    hu₀'_lt (hloss_eq.symm ▸ hflow)).2.2
  rw [filter_val_lt_one_eq_singleton hk0, Finset.sum_singleton, Nat.cast_one, Real.sqrt_one,
    inv_one, one_smul] at hlim
  simpa [zero_k, τ] using hlim

/-- **Dynamical corollary (`sec:gflow-mild-OP`, lines 427–439)**: on $n$ decoupled unit-sphere
neurons evolving under spherical gradient flow of `dualSphereLoss`,
1. for $\sigma^* = h_{p^*}$ ($p^* \ge 3$, $c_{p^*} > 0$), if every direction $v_j$ is collected
   by some neuron $W_0(i)$ with non-negative initial dot products and
   $\langle v_j, W_0(i) \rangle > 0$ (in particular if
   $W_0(i) \in \mathrm{posOrthantCollectedSet}\;v\;j$, see `README.md#formalization-notes` §6 and
   `prob_collect_posOrthant_eq`), then that neuron converges directionally to $v_j$ as
   $t \to \infty$;
2. for any even target activation $\sigma^*$ under the standing Hermite assumptions ($p^* \ge 3$),
   if $W_0(i)$ magnitude-collects $v_j$ with $\langle v_j, W_0(i) \rangle \neq 0$
   (`W₀ i ∈ absCollectedNonzeroSet v j`, matching the $1 / k$ coupon-collecting probability of
   `prob_absCollect_nonzero_eq_inv_card` and `prob_absNonzeroUncollected_le`), then
   $W_i(t) \to \mathrm{sgn}\langle v_j, W_0(i) \rangle v_j$ as $t \to \infty$. -/
theorem mildOverparam_directional_convergence {n k p_star : ℕ} (hp : 3 ≤ p_star)
    {v : Fin k → E} (hv : Orthonormal ℝ v) (C : ℝ) {W₀ : Fin n → E}
    (hW₀ : ∀ i : Fin n, ‖W₀ i‖ = 1) :
    (∀ {σ : ℝ → ℝ} (_hc_pos : 0 < corrCoeff σ (normHermite p_star) p_star)
        {W : Fin n → ℝ → E}
        (_hflow : ∀ i : Fin n,
          IsSphericalGradientFlow (dualSphereLoss σ (normHermite p_star) v C) (W₀ i) (W i)),
      (∀ (i : Fin n) (j : Fin k),
        IsCollected v j (W₀ i) → (∀ j' : Fin k, 0 ≤ ⟪v j', W₀ i⟫_ℝ) → 0 < ⟪v j, W₀ i⟫_ℝ →
          Tendsto (W i) atTop (𝓝 (v j))) ∧
      ((∀ j : Fin k, ∃ i : Fin n,
          IsCollected v j (W₀ i) ∧ (∀ j' : Fin k, 0 < ⟪v j', W₀ i⟫_ℝ)) →
        ∀ j : Fin k, ∃ i : Fin n, Tendsto (W i) atTop (𝓝 (v j)))) ∧
    (∀ {σ σ_star : ℝ → ℝ} {lam_max : ℝ} (_hlam : 1 < lam_max)
        (_hp_exp : HasInformationExponent σ_star p_star) (_heven : Function.Even σ_star)
        (_hc : AssumpHermiteCoeff σ σ_star p_star) (_hc_pos : AssumpPosInitCoeff σ σ_star p_star)
        (_hconv : AssumpSeriesConvergence σ σ_star p_star lam_max)
        {W : Fin n → ℝ → E}
        (_hflow : ∀ i : Fin n,
          IsSphericalGradientFlow (dualSphereLoss σ σ_star v C) (W₀ i) (W i)),
      (∀ (i : Fin n) (j : Fin k),
        IsAbsCollected v j (W₀ i) → ⟪v j, W₀ i⟫_ℝ ≠ 0 →
          Tendsto (W i) atTop (𝓝 (Real.sign ⟪v j, W₀ i⟫_ℝ • v j))) ∧
      ((∀ j : Fin k, ∃ i : Fin n, IsAbsCollected v j (W₀ i) ∧ ⟪v j, W₀ i⟫_ℝ ≠ 0) →
        ∀ j : Fin k, ∃ (i : Fin n) (ξ : ℝ),
          (ξ = 1 ∨ ξ = -1) ∧ Tendsto (W i) atTop (𝓝 (ξ • v j)))) := by
  refine ⟨fun {σ} hc_pos {W} hflow ↦ ?_, fun {σ σ_star lam_max} hlam hp_exp heven hc hc_pos
      hconv {W} hflow ↦ ?_⟩
  · have hsingle : ∀ i j, IsCollected v j (W₀ i) → (∀ j', 0 ≤ ⟪v j', W₀ i⟫_ℝ) →
        0 < ⟪v j, W₀ i⟫_ℝ → Tendsto (W i) atTop (𝓝 (v j)) := fun i j hcoll hnn hpos ↦
      single_neuron_converge_of_isCollected hp hv C (hW₀ i) hcoll hc_pos hnn hpos (hflow i)
    exact ⟨hsingle, fun hall j ↦ let ⟨i, hc, hp_all⟩ := hall j
      ⟨i, hsingle i j hc (fun j' ↦ (hp_all j').le) (hp_all j)⟩⟩
  · have hsingle : ∀ i j, IsAbsCollected v j (W₀ i) → ⟪v j, W₀ i⟫_ℝ ≠ 0 →
        Tendsto (W i) atTop (𝓝 (Real.sign ⟪v j, W₀ i⟫_ℝ • v j)) := fun i j hcoll hne0 ↦
      single_neuron_converge_of_isAbsCollected hp hv C (hW₀ i) hcoll hne0 hlam hp_exp heven hc
        hc_pos hconv (hflow i)
    refine ⟨hsingle, fun hall j ↦ ?_⟩
    obtain ⟨i, hcoll, hne0⟩ := hall j
    have hsgn : Real.sign ⟪v j, W₀ i⟫_ℝ = 1 ∨ Real.sign ⟪v j, W₀ i⟫_ℝ = -1 := by
      rcases lt_trichotomy ⟪v j, W₀ i⟫_ℝ 0 with hlt | h0 | hgt
      · exact Or.inr (Real.sign_of_neg hlt)
      · exact absurd h0 hne0
      · exact Or.inl (Real.sign_of_pos hgt)
    exact ⟨i, Real.sign ⟪v j, W₀ i⟫_ℝ, hsgn, hsingle i j hcoll hne0⟩

end DynamicalCorollary

end Papers.arxiv_2411_08798
