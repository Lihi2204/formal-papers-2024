module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bhargav Karamched, Jack Schmidt, David
   Murrugarra, "Observability of complex systems via conserved quantities", arXiv:2408.00143v2,
   https://arxiv.org/abs/2408.00143v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Combinatorics.Digraph.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Foundations of Nonlinear Observability, Conserved Quantities, and Inference Digraphs

This module establishes the foundational mathematical definitions and general lemmas for
Bhargav Karamched, Jack Schmidt, and David Murrugarra, *"Observability of complex systems via
conserved quantities"* (`arXiv:2408.00143v2`, Section 1):

1. **Trajectories and observability (`IsTrajectory`, `IsObservableOn`, `IsLocallyObservableAt`)**:
   forward-time and global solutions of autonomous differential equations $\dot{x}(t) = f(x(t))$,
   non-negative-time output trajectories $t \mapsto g(x(t))$ ($t \ge 0$), observability on a set
   $\Omega_0$ characterized equivalently via injectivity and bijection onto the trajectory image,
   and local observability at a state $x_0$.
2. **Conserved quantities (`IsConservedQuantity`, `IsConservedByFDeriv`)**:
   invariance of an observable $H$ along forward-time trajectories and its differential criterion
   $DH(z)(f(z)) = 0$ (and coordinate gradient orthogonality $\nabla H \cdot f = 0$).
3. **Inference / reaction directed graphs (`inferenceDigraph`, `isSourceNode`, `sourceNodes`)**:
   the dependency digraph on state coordinates where $i \to j$ holds when $f_i$ depends on $x_j$,
   together with source-node characterizations (zero incoming edges).
4. **Lie derivatives and differential embeddings (`lieDeriv`, `diffEmbedding`)**:
   iterated Lie derivatives along a vector field $f$, their agreement with higher-order time
   derivatives along trajectories, and observability from injectivity of a differential embedding.

## Main declarations

- `IsTrajectory`, `IsGlobalTrajectory`, `nonnegOutputTrajectory`, `IsObservableOn`,
  `isObservableOn_iff_bijOn_range`, `IsLocallyObservableAt`.
- `IsConservedQuantity`, `IsConservedByFDeriv`, `isConservedQuantity_of_isConservedByFDeriv`,
  `isConservedQuantity_of_grad_sum_zero`.
- `inferenceDigraph`, `isSourceNode`, `sourceNodes`, `isSourceNode_inferenceDigraph_iff`.
- `lieDeriv`, `diffEmbedding`, `iteratedDeriv_comp_eq_lieDeriv`,
  `isObservableOn_of_injOn_diffEmbedding`.

## Source correspondence

Compiled source `revision.tex` (`arXiv:2408.00143v2`):
- Section 1, Eq. (1) and Definition 1: `IsTrajectory`, `nonnegOutputTrajectory`,
  `IsObservableOn`, `isObservableOn_iff_bijOn_range`, `IsLocallyObservableAt`.
- Section 1, Eq. (2): `lieDeriv`, `diffEmbedding`, `iteratedDeriv_comp_eq_lieDeriv`,
  `isObservableOn_of_injOn_diffEmbedding`.
- Section 1, line 122 (graphical approach): `inferenceDigraph`, `isSourceNode`, `sourceNodes`.
- Section 1, Definition 2 and Eq. (3): `IsConservedQuantity`, `IsConservedByFDeriv`,
  `isConservedQuantity_of_isConservedByFDeriv`, `isConservedQuantity_of_grad_sum_zero`.
-/

@[expose] public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2408_00143

/-! ### Trajectories and observability -/

section Trajectories

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A curve `x : ℝ → E` is a forward-time trajectory of the autonomous vector field `f : E → E`
if `HasDerivAt x (f (x t)) t` holds for all `t ≥ 0`. -/
def IsTrajectory (f : E → E) (x : ℝ → E) : Prop :=
  ∀ t ≥ (0 : ℝ), HasDerivAt x (f (x t)) t

/-- A curve `x : ℝ → E` is a global trajectory of `f : E → E` if `HasDerivAt x (f (x t)) t` holds
for all `t : ℝ`. -/
def IsGlobalTrajectory (f : E → E) (x : ℝ → E) : Prop :=
  ∀ t : ℝ, HasDerivAt x (f (x t)) t

/-- Every global trajectory is a forward-time trajectory. -/
theorem IsGlobalTrajectory.isTrajectory {f : E → E} {x : ℝ → E} (hx : IsGlobalTrajectory f x) :
    IsTrajectory f x :=
  fun t _ ↦ hx t

end Trajectories

section Observability

variable {E Y : Type*}

/-- The non-negative-time output trajectory `t ↦ g (sol x₀ t)` (`t ≥ 0`) associated with initial
state `x₀`, solution flow `sol : E → ℝ → E`, and observation map `g : E → Y`. -/
def nonnegOutputTrajectory (sol : E → ℝ → E) (g : E → Y) (x₀ : E) (t : {t : ℝ // 0 ≤ t}) : Y :=
  g (sol x₀ t.1)

@[simp]
theorem nonnegOutputTrajectory_apply (sol : E → ℝ → E) (g : E → Y) (x₀ : E)
    (t : {t : ℝ // 0 ≤ t}) :
    nonnegOutputTrajectory sol g x₀ t = g (sol x₀ t.1) :=
  rfl

/-- A system with solution family `sol : E → ℝ → E` and observation map `g : E → Y` is observable
on `Ω₀ : Set E` if the non-negative-time output trajectory map `x₀ ↦ (t ↦ g (sol x₀ t))` (`t ≥ 0`)
is injective on `Ω₀`. -/
def IsObservableOn (sol : E → ℝ → E) (g : E → Y) (Ω₀ : Set E) : Prop :=
  Set.InjOn (nonnegOutputTrajectory sol g) Ω₀

/-- Observability on `Ω₀` is equivalent to the existence of a bijection between `Ω₀` and the image
set of non-negative-time output trajectories. -/
theorem isObservableOn_iff_bijOn_range (sol : E → ℝ → E) (g : E → Y) (Ω₀ : Set E) :
    IsObservableOn sol g Ω₀ ↔
      Set.BijOn (nonnegOutputTrajectory sol g) Ω₀ (nonnegOutputTrajectory sol g '' Ω₀) :=
  ⟨fun h ↦ h.bijOn_image, fun h ↦ h.injOn⟩

/-- Observability on `Ω₀` restricts to any subset `Ω₁ ⊆ Ω₀`. -/
theorem IsObservableOn.mono {sol : E → ℝ → E} {g : E → Y} {Ω₀ Ω₁ : Set E}
    (hsub : Ω₁ ⊆ Ω₀) (hobs : IsObservableOn sol g Ω₀) :
    IsObservableOn sol g Ω₁ :=
  fun _ hx₁ _ hx₂ heq ↦ hobs (hsub hx₁) (hsub hx₂) heq

/-- If two observation maps agree along all forward-time trajectories starting in `Ω₀`, then they
induce identical observability on `Ω₀`. -/
theorem isObservableOn_congr {sol : E → ℝ → E} {g₁ g₂ : E → Y} {Ω₀ : Set E}
    (hcongr : ∀ x₀ ∈ Ω₀, ∀ t ≥ (0 : ℝ), g₁ (sol x₀ t) = g₂ (sol x₀ t)) :
    IsObservableOn sol g₁ Ω₀ ↔ IsObservableOn sol g₂ Ω₀ := by
  constructor
  · intro hobs x₁ hx₁ x₂ hx₂ heq
    apply hobs hx₁ hx₂
    ext ⟨t, ht⟩
    rw [nonnegOutputTrajectory_apply, nonnegOutputTrajectory_apply, hcongr x₁ hx₁ t ht,
      hcongr x₂ hx₂ t ht]
    exact congrFun heq ⟨t, ht⟩
  · intro hobs x₁ hx₁ x₂ hx₂ heq
    apply hobs hx₁ hx₂
    ext ⟨t, ht⟩
    rw [nonnegOutputTrajectory_apply, nonnegOutputTrajectory_apply, ← hcongr x₁ hx₁ t ht,
      ← hcongr x₂ hx₂ t ht]
    exact congrFun heq ⟨t, ht⟩

/-- A system is locally observable at `x₀` if there is an open neighborhood `Ω₀` of `x₀` on which
the system is observable. -/
def IsLocallyObservableAt [TopologicalSpace E] (sol : E → ℝ → E) (g : E → Y) (x₀ : E) : Prop :=
  ∃ Ω₀ : Set E, IsOpen Ω₀ ∧ x₀ ∈ Ω₀ ∧ IsObservableOn sol g Ω₀

end Observability

/-! ### Conserved quantities -/

section ConservedQuantities

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A function `H : E → F` is a conserved quantity of `f : E → E` if `H (x t) = H (x 0)` for every
forward-time trajectory `x` of `f` and every `t ≥ 0`. -/
def IsConservedQuantity (f : E → E) (H : E → F) : Prop :=
  ∀ x : ℝ → E, IsTrajectory f x → ∀ t ≥ (0 : ℝ), H (x t) = H (x 0)

/-- Differential invariance condition `fderiv ℝ H z (f z) = 0` for all `z : E`. -/
def IsConservedByFDeriv [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → E) (H : E → F) : Prop :=
  ∀ z : E, fderiv ℝ H z (f z) = 0

/-- If `H` is everywhere differentiable and `fderiv ℝ H z (f z) = 0` for all `z`, then `H` is a
conserved quantity of `f`. -/
theorem isConservedQuantity_of_isConservedByFDeriv [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → E} {H : E → F}
    (hdiff : ∀ z : E, DifferentiableAt ℝ H z) (horth : IsConservedByFDeriv f H) :
    IsConservedQuantity f H := by
  intro x hx t ht
  rcases eq_or_lt_of_le ht with rfl | hlt
  · rfl
  · have hderiv : ∀ s ∈ Icc (0 : ℝ) t, HasDerivAt (H ∘ x) 0 s := by
      intro s hs
      have hxs : HasDerivAt x (f (x s)) s := hx s hs.1
      have hHs : HasFDerivAt H (fderiv ℝ H (x s)) (x s) := (hdiff (x s)).hasFDerivAt
      simpa [Function.comp_def, horth (x s)] using HasFDerivAt.comp_hasDerivAt s hHs hxs
    have hdiffOn : DifferentiableOn ℝ (H ∘ x) (Icc (0 : ℝ) t) :=
      fun s hs ↦ (hderiv s hs).differentiableAt.differentiableWithinAt
    exact (convex_Icc (0 : ℝ) t).is_const_of_fderivWithin_eq_zero hdiffOn
      (fun s hs ↦ by
        rw [(hderiv s hs).hasFDerivAt.hasFDerivWithinAt.fderivWithin
          (uniqueDiffOn_Icc hlt s hs)]
        simp)
      (right_mem_Icc.mpr ht) (left_mem_Icc.mpr ht)

/-- On finite-dimensional coordinate space `Fin n → ℝ`, if `H : (Fin n → ℝ) → ℝ` is everywhere
differentiable and its coordinate gradient is orthogonal to `f` everywhere, then `H` is a
conserved quantity of `f`. -/
theorem isConservedQuantity_of_grad_sum_zero {n : ℕ}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {H : (Fin n → ℝ) → ℝ}
    (hdiff : ∀ z, DifferentiableAt ℝ H z)
    (horth : ∀ z, ∑ i : Fin n, fderiv ℝ H z (Pi.single i 1) * f z i = 0) :
    IsConservedQuantity f H := by
  refine isConservedQuantity_of_isConservedByFDeriv hdiff fun z ↦ ?_
  have hdecomp : f z = ∑ i : Fin n, f z i • Pi.single i (1 : ℝ) := by
    ext j
    simp [Pi.single_apply]
  rw [hdecomp, map_sum]
  simp only [map_smul, smul_eq_mul, mul_comm (f z _)]
  exact horth z

end ConservedQuantities

/-! ### Inference / reaction directed graphs -/

section InferenceDigraph

/-- The inference (reaction) directed graph associated with an ODE vector field
`f : (Fin n → ℝ) → (Fin n → ℝ)`: there is a directed edge `i ⟶ j` if coordinate `j` appears
nontrivially in the `i`-th differential equation `dx_i/dt = f_i(x)`. -/
def inferenceDigraph {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ)) : Digraph (Fin n) where
  Adj i j := ∃ (x : Fin n → ℝ) (v : ℝ), f (Function.update x j v) i ≠ f x i

/-- A vertex `v` in a digraph `D` is a source node if it has no incoming edges. -/
def isSourceNode {V : Type*} (D : Digraph V) (v : V) : Prop :=
  ∀ u : V, ¬ D.Adj u v

/-- The set of source nodes (vertices of in-degree zero) of a digraph `D`. -/
def sourceNodes {V : Type*} (D : Digraph V) : Set V :=
  {v | isSourceNode D v}

@[simp]
theorem mem_sourceNodes_iff {V : Type*} {D : Digraph V} {v : V} :
    v ∈ sourceNodes D ↔ isSourceNode D v :=
  Iff.rfl

/-- Witness lemma for an edge `i ⟶ j` in `inferenceDigraph f`. -/
theorem inferenceDigraph_adj_of_ne {n : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {i j : Fin n} (x : Fin n → ℝ) (v : ℝ) (hne : f (Function.update x j v) i ≠ f x i) :
    (inferenceDigraph f).Adj i j :=
  ⟨x, v, hne⟩

/-- Non-adjacency `¬ (inferenceDigraph f).Adj i j` when `f_i` is independent of coordinate `j`. -/
theorem not_inferenceDigraph_adj_of_indep {n : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    {i j : Fin n} (hindep : ∀ (x : Fin n → ℝ) (v : ℝ), f (Function.update x j v) i = f x i) :
    ¬ (inferenceDigraph f).Adj i j := by
  rintro ⟨x, v, hne⟩
  exact hne (hindep x v)

/-- Characterization of source nodes of `inferenceDigraph f`: coordinate `j` is a source node if and
only if no component `f_i` depends on `x_j`. -/
theorem isSourceNode_inferenceDigraph_iff {n : ℕ}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {j : Fin n} :
    isSourceNode (inferenceDigraph f) j ↔
      ∀ (i : Fin n) (x : Fin n → ℝ) (v : ℝ), f (Function.update x j v) i = f x i := by
  constructor
  · intro hj i x v
    by_contra hne
    exact hj i ⟨x, v, hne⟩
  · intro hall i ⟨x, v, hne⟩
    exact hne (hall i x v)

end InferenceDigraph

/-! ### Lie derivatives and differential embeddings -/

section DifferentialEmbeddings

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The `k`-th Lie derivative of `g : E → Y` along the vector field `f : E → E`. -/
noncomputable def lieDeriv (f : E → E) : ℕ → (E → Y) → (E → Y)
  | 0, g => g
  | k + 1, g => fun x ↦ fderiv ℝ (lieDeriv f k g) x (f x)

@[simp]
theorem lieDeriv_zero (f : E → E) (g : E → Y) :
    lieDeriv f 0 g = g :=
  rfl

@[simp]
theorem lieDeriv_succ (f : E → E) (k : ℕ) (g : E → Y) (x : E) :
    lieDeriv f (k + 1) g x = fderiv ℝ (lieDeriv f k g) x (f x) :=
  rfl

/-- The `k`-th order differential embedding `x ↦ (g(x), L_f g(x), …, L_f^k g(x))`. -/
noncomputable def diffEmbedding (f : E → E) (g : E → Y) (k : ℕ) (x : E) : Fin (k + 1) → Y :=
  fun i ↦ lieDeriv f i g x

@[simp]
theorem diffEmbedding_apply (f : E → E) (g : E → Y) (k : ℕ) (x : E) (i : Fin (k + 1)) :
    diffEmbedding f g k x i = lieDeriv f i g x :=
  rfl

/-- Along any forward-time trajectory `x` of `f`, the `m`-th iterated derivative of `g ∘ x` at any
`t > 0` equals the `m`-th Lie derivative `lieDeriv f m g (x t)`. -/
theorem iteratedDeriv_comp_eq_lieDeriv {f : E → E} {g : E → Y} {x : ℝ → E}
    (hx : IsTrajectory f x) {k : ℕ}
    (hsmooth : ∀ m ≤ k, Differentiable ℝ (lieDeriv f m g)) :
    ∀ m ≤ k, ∀ t > (0 : ℝ), iteratedDeriv m (g ∘ x) t = lieDeriv f m g (x t) := by
  intro m
  induction m with
  | zero =>
    intro _ t _
    simp [iteratedDeriv_zero]
  | succ m ih =>
    intro hm t ht
    rw [iteratedDeriv_succ]
    have hderiv_at : ∀ s > (0 : ℝ),
        HasDerivAt (iteratedDeriv m (g ∘ x)) (lieDeriv f (m + 1) g (x s)) s := by
      intro s hs
      have h_eq : Set.EqOn (iteratedDeriv m (g ∘ x)) (fun r ↦ lieDeriv f m g (x r)) (Ioi 0) :=
        fun r hr ↦ ih (Nat.le_of_succ_le hm) r hr
      have h_rhs : HasDerivAt (fun r ↦ lieDeriv f m g (x r)) (lieDeriv f (m + 1) g (x s)) s := by
        have hdiff_m := (hsmooth m (Nat.le_of_succ_le hm) (x s)).hasFDerivAt
        simpa [Function.comp_def, lieDeriv_succ] using
          HasFDerivAt.comp_hasDerivAt s hdiff_m (hx s (le_of_lt hs))
      exact h_rhs.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hs) h_eq)
    exact (hderiv_at t ht).deriv

/-- If the `k`-th order differential embedding `diffEmbedding f g k` is injective on `Ω₀` and
the Lie derivatives up to order `k` are continuous and differentiable, then the system is
observable on `Ω₀`. -/
theorem isObservableOn_of_injOn_diffEmbedding {f : E → E} {g : E → Y} {sol : E → ℝ → E}
    {Ω₀ : Set E} {k : ℕ}
    (hinit : ∀ x₀ ∈ Ω₀, sol x₀ 0 = x₀)
    (htraj : ∀ x₀ ∈ Ω₀, IsTrajectory f (sol x₀))
    (hsmooth : ∀ m ≤ k, Differentiable ℝ (lieDeriv f m g))
    (hcont : ∀ m ≤ k, Continuous (lieDeriv f m g))
    (hinj : Set.InjOn (diffEmbedding f g k) Ω₀) :
    IsObservableOn sol g Ω₀ := by
  intro x₁ hx₁ x₂ hx₂ heq
  apply hinj hx₁ hx₂
  ext ⟨m, hm⟩
  have hm_le : m ≤ k := Nat.le_of_lt_succ hm
  have h_eq_Ioi :
      Set.EqOn (iteratedDeriv m (g ∘ sol x₁)) (iteratedDeriv m (g ∘ sol x₂)) (Ioi 0) := by
    intro t ht
    refine Filter.EventuallyEq.iteratedDeriv_eq m ?_
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact congrFun heq ⟨s, le_of_lt hs⟩
  have h_lim₁ : Tendsto (fun t : ℝ ↦ lieDeriv f m g (sol x₁ t)) (𝓝[>] 0)
      (𝓝 (lieDeriv f m g x₁)) := by
    have h0 : Tendsto (sol x₁) (𝓝[>] 0) (𝓝 (sol x₁ 0)) :=
      (htraj x₁ hx₁ 0 le_rfl).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    rw [hinit x₁ hx₁] at h0
    exact (hcont m hm_le).continuousAt.tendsto.comp h0
  have h_lim₂ : Tendsto (fun t : ℝ ↦ lieDeriv f m g (sol x₂ t)) (𝓝[>] 0)
      (𝓝 (lieDeriv f m g x₂)) := by
    have h0 : Tendsto (sol x₂) (𝓝[>] 0) (𝓝 (sol x₂ 0)) :=
      (htraj x₂ hx₂ 0 le_rfl).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    rw [hinit x₂ hx₂] at h0
    exact (hcont m hm_le).continuousAt.tendsto.comp h0
  have h_lim₁' : Tendsto (iteratedDeriv m (g ∘ sol x₁)) (𝓝[>] 0)
      (𝓝 (lieDeriv f m g x₁)) :=
    h_lim₁.congr' (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun t ht ↦
      (iteratedDeriv_comp_eq_lieDeriv (htraj x₁ hx₁) hsmooth m hm_le t ht).symm)
  have h_lim₂' : Tendsto (iteratedDeriv m (g ∘ sol x₂)) (𝓝[>] 0)
      (𝓝 (lieDeriv f m g x₂)) :=
    h_lim₂.congr' (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun t ht ↦
      (iteratedDeriv_comp_eq_lieDeriv (htraj x₂ hx₂) hsmooth m hm_le t ht).symm)
  have h_lim₁'' : Tendsto (iteratedDeriv m (g ∘ sol x₁)) (𝓝[>] 0)
      (𝓝 (lieDeriv f m g x₂)) :=
    h_lim₂'.congr' (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun t ht ↦ (h_eq_Ioi ht).symm)
  exact tendsto_nhds_unique h_lim₁' h_lim₁''

end DifferentialEmbeddings

end Papers.arxiv_2408_00143
