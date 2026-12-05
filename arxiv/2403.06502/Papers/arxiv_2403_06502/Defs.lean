module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kananart Kuwaranancharoen, Lei Xin, Shreyas
   Sundaram, "Scalable Distributed Optimization of Multi-Dimensional Functions Despite Byzantine
   Adversaries", arXiv:2403.06502 (v1), https://arxiv.org/abs/2403.06502v1, DOI:
   https://doi.org/10.1109/TSIPN.2024.3379844. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Set.Card
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import TauCeti.Analysis.Convex.Subdifferential
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Graph Robustness, Problem Formulation, Trimming Operators, and Assumptions

This module formalizes the graph-theoretic resilience definitions, distributed optimization
objectives, scalar trimming predicates, standing convex/subgradient/step-size assumptions, and
auxiliary extremum quantities of Kuwaranancharoen, Xin, and Sundaram, *Scalable Distributed
Optimization of Multi-Dimensional Functions Despite Byzantine Adversaries* (`arXiv:2403.06502v1`).

## Main declarations

- `Papers.arxiv_2403_06502.euclideanSubdiff`: convex subdifferential on `EuclideanSpace ℝ (Fin d)`
  defined via `TauCeti.subdifferential`.
- `Papers.arxiv_2403_06502.IsRootedAt`, `Papers.arxiv_2403_06502.IsRooted`,
  `Papers.arxiv_2403_06502.IsRReachable`, `Papers.arxiv_2403_06502.IsRRobust`:
  rootedness, `r`-reachability, and `r`-robustness of directed graphs (`Digraph V`).
- `Papers.arxiv_2403_06502.IsFLocal`, `Papers.arxiv_2403_06502.globalObjective`,
  `Papers.arxiv_2403_06502.regularObjective`: `F`-local Byzantine adversary model and distributed
  optimization objectives.
- `Papers.arxiv_2403_06502.IsUpperTrim`, `Papers.arxiv_2403_06502.IsLowerTrim`:
  upper and lower `F`-trimming predicates with arbitrary tie-breaking.
- `Papers.arxiv_2403_06502.HasConvexBoundedArgmin`,
  `Papers.arxiv_2403_06502.HasBoundedSubgradients`,
  `Papers.arxiv_2403_06502.IsHarmonicStepSize`: standing convex, subgradient, and step-size
  assumptions together with positivity, strict monotonicity, vanishing limit, and non-summability.

## Source correspondence

- `contents/sec-notation_problem.tex`: rooted graphs, `r`-reachable sets, `r`-robust graphs,
  `F`-local sets, and optimization problems `\eqref{prob: min_all_f}` and
  `\eqref{prob: regular node}`.
- `contents/sec-result.tex`: `asm: convex`, `asm: gradient_bound`, `asm: step-size`
  (`\eqref{eqn: step-size}` and `\eqref{eqn: step-size limit}`), `asm: robust`, and auxiliary
  quantities `M^{(\ell)}[k]`, `m^{(\ell)}[k]`, `D^{(\ell)}[k]`, `\boldsymbol{D}[k]`, `\alpha`,
  `\beta`, `\gamma`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2403_06502

open Filter Topology

/-! ### Subdifferential on Euclidean space -/

/-- The convex subdifferential `∂f(x)` of a real-valued function `f : EuclideanSpace ℝ (Fin d) → ℝ`
at `x`, realized as `TauCeti.subdifferential` with respect to the Euclidean inner product. -/
noncomputable abbrev euclideanSubdiff {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d)) :=
  TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin d))) (fun z ↦ (f z : EReal)) x

/-- Characterization of Euclidean subgradients via the first-order subgradient inequality
`f(x) + ⟪y - x, g⟫ ≤ f(y)` for all `y`. -/
theorem mem_euclideanSubdiff_iff {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x g : EuclideanSpace ℝ (Fin d)} :
    g ∈ euclideanSubdiff f x ↔ ∀ y : EuclideanSpace ℝ (Fin d), f x + inner ℝ (y - x) g ≤ f y := by
  rw [euclideanSubdiff, TauCeti.mem_subdifferential_coe_iff]
  simp only [innerₗ_apply_apply]

/-- Fermat's optimality rule for global minimizers on `EuclideanSpace ℝ (Fin d)`: `x` minimizes `f`
globally if and only if `0 ∈ ∂f(x)`. -/
theorem isMinOn_univ_iff_zero_mem_euclideanSubdiff {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} :
    IsMinOn f Set.univ x ↔ (0 : EuclideanSpace ℝ (Fin d)) ∈ euclideanSubdiff f x := by
  rw [mem_euclideanSubdiff_iff, isMinOn_iff]
  simp only [Set.mem_univ, inner_zero_right, add_zero, forall_const]

/-! ### Directed graph rootedness, `r`-reachability, and `r`-robustness -/

section GraphDefs

variable {V : Type*}

/-- A directed graph `G` is rooted at vertex `i` if for every vertex `j ≠ i`, there is a directed
path of positive length from `i` to `j`. -/
def IsRootedAt (G : Digraph V) (i : V) : Prop :=
  ∀ j : V, j ≠ i → Relation.TransGen G.Adj i j

lemma isRootedAt_def (G : Digraph V) (i : V) :
    IsRootedAt G i = ∀ j : V, j ≠ i → Relation.TransGen G.Adj i j := by rfl

@[simp]
theorem isRootedAt_iff {G : Digraph V} {i : V} :
    IsRootedAt G i ↔ ∀ j : V, j ≠ i → Relation.TransGen G.Adj i j := by rfl

/-- Equivalent characterization of `IsRootedAt` via reflexive-transitive directed reachability. -/
theorem isRootedAt_iff_reflTransGen {G : Digraph V} {i : V} :
    IsRootedAt G i ↔ ∀ j : V, Relation.ReflTransGen G.Adj i j := by
  constructor
  · intro h j
    rcases eq_or_ne j i with rfl | hne
    · exact Relation.ReflTransGen.refl
    · exact (h j hne).to_reflTransGen
  · intro h j hne
    rcases Relation.reflTransGen_iff_eq_or_transGen.mp (h j) with rfl | htr
    · exact absurd rfl hne.symm
    · exact htr

/-- A directed graph `G` is rooted if it is rooted at some vertex `i : V`. -/
def IsRooted (G : Digraph V) : Prop :=
  ∃ i : V, IsRootedAt G i

lemma isRooted_def (G : Digraph V) : IsRooted G = ∃ i : V, IsRootedAt G i := by rfl

@[simp]
theorem isRooted_iff {G : Digraph V} : IsRooted G ↔ ∃ i : V, IsRootedAt G i := by rfl

/-- A subset of vertices `S ⊆ V` is `r`-reachable in `G` if some vertex `i ∈ S` has at least `r`
in-neighbors outside `S`. -/
def IsRReachable (G : Digraph V) (r : ℕ) (S : Set V) : Prop :=
  ∃ i ∈ S, r ≤ (G.inNeighborSet i \ S).ncard

lemma isRReachable_def (G : Digraph V) (r : ℕ) (S : Set V) :
    IsRReachable G r S = ∃ i ∈ S, r ≤ (G.inNeighborSet i \ S).ncard := by rfl

@[simp]
theorem isRReachable_iff {G : Digraph V} {r : ℕ} {S : Set V} :
    IsRReachable G r S ↔ ∃ i ∈ S, r ≤ (G.inNeighborSet i \ S).ncard := by rfl

/-- Monotonicity of `IsRReachable` in the parameter `r`. -/
theorem IsRReachable.mono {G : Digraph V} {r₁ r₂ : ℕ} {S : Set V} (hr : r₁ ≤ r₂)
    (h : IsRReachable G r₂ S) : IsRReachable G r₁ S := by
  rcases h with ⟨i, hi, hcard⟩
  exact ⟨i, hi, hr.trans hcard⟩

/-- A directed graph `G` is `r`-robust if for every pair of disjoint nonempty subsets `S₁, S₂` of
`V`, at least one of `S₁` or `S₂` is `r`-reachable in `G`. -/
def IsRRobust (G : Digraph V) (r : ℕ) : Prop :=
  ∀ S₁ S₂ : Set V, Disjoint S₁ S₂ → S₁.Nonempty → S₂.Nonempty →
    IsRReachable G r S₁ ∨ IsRReachable G r S₂

lemma isRRobust_def (G : Digraph V) (r : ℕ) :
    IsRRobust G r = ∀ S₁ S₂ : Set V, Disjoint S₁ S₂ → S₁.Nonempty → S₂.Nonempty →
      IsRReachable G r S₁ ∨ IsRReachable G r S₂ := by rfl

@[simp]
theorem isRRobust_iff {G : Digraph V} {r : ℕ} :
    IsRRobust G r ↔ ∀ S₁ S₂ : Set V, Disjoint S₁ S₂ → S₁.Nonempty → S₂.Nonempty →
      IsRReachable G r S₁ ∨ IsRReachable G r S₂ := by rfl

/-- Monotonicity of `IsRRobust` in the robustness parameter `r`. -/
theorem IsRRobust.mono {G : Digraph V} {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) (h : IsRRobust G r₂) :
    IsRRobust G r₁ := fun S₁ S₂ hdisj h₁ h₂ ↦
  (h S₁ S₂ hdisj h₁ h₂).imp (IsRReachable.mono hr) (IsRReachable.mono hr)

/-- Closed in-neighborhood `𝒩_i^{\mathrm{in}} ∪ {i}` of vertex `i` in `G`. -/
def inClosedNeighborhood (G : Digraph V) (i : V) : Set V :=
  insert i (G.inNeighborSet i)

lemma inClosedNeighborhood_def (G : Digraph V) (i : V) :
    inClosedNeighborhood G i = insert i (G.inNeighborSet i) := by rfl

@[simp]
theorem mem_inClosedNeighborhood_iff {G : Digraph V} {i j : V} :
    j ∈ inClosedNeighborhood G i ↔ j = i ∨ G.Adj j i := by
  simp [inClosedNeighborhood, Digraph.inNeighborSet_def]

theorem self_mem_inClosedNeighborhood (G : Digraph V) (i : V) :
    i ∈ inClosedNeighborhood G i :=
  mem_inClosedNeighborhood_iff.mpr (Or.inl rfl)

/-! ### Adversarial `F`-local model, objectives, and scalar trimming -/

/-- A subset of Byzantine adversaries `A ⊆ V` is `F`-local in `G` if every regular agent `i ∈ Aᶜ`
has at most `F` Byzantine in-neighbors. -/
def IsFLocal (G : Digraph V) (A : Set V) (F : ℕ) : Prop :=
  ∀ i ∈ Aᶜ, (G.inNeighborSet i ∩ A).ncard ≤ F

lemma isFLocal_def (G : Digraph V) (A : Set V) (F : ℕ) :
    IsFLocal G A F = ∀ i ∈ Aᶜ, (G.inNeighborSet i ∩ A).ncard ≤ F := by rfl

@[simp]
theorem isFLocal_iff {G : Digraph V} {A : Set V} {F : ℕ} :
    IsFLocal G A F ↔ ∀ i ∈ Aᶜ, (G.inNeighborSet i ∩ A).ncard ≤ F := by rfl

/-- Nominal network-wide average objective `(1 / |V|) ∑_{i ∈ V} f_i(x)`. -/
noncomputable def globalObjective [Fintype V] {d : ℕ}
    (f : V → EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (Fintype.card V : ℝ)⁻¹ * ∑ i : V, f i x

lemma globalObjective_def [Fintype V] {d : ℕ}
    (f : V → EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    globalObjective f x = (Fintype.card V : ℝ)⁻¹ * ∑ i : V, f i x := by rfl

@[simp]
theorem globalObjective_apply [Fintype V] {d : ℕ}
    (f : V → EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    globalObjective f x = (Fintype.card V : ℝ)⁻¹ * ∑ i : V, f i x := by rfl

/-- Regular-agent average objective `(1 / |ℛ|) ∑_{i ∈ ℛ} f_i(x)` where `ℛ = Aᶜ`. -/
noncomputable def regularObjective {d : ℕ} (A : Set V)
    (f : V → EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (Aᶜ.ncard : ℝ)⁻¹ * ∑ᶠ i ∈ Aᶜ, f i x

lemma regularObjective_def {d : ℕ} (A : Set V)
    (f : V → EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    regularObjective A f x = (Aᶜ.ncard : ℝ)⁻¹ * ∑ᶠ i ∈ Aᶜ, f i x := by rfl

@[simp]
theorem regularObjective_apply {d : ℕ} (A : Set V)
    (f : V → EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    regularObjective A f x = (Aᶜ.ncard : ℝ)⁻¹ * ∑ᶠ i ∈ Aᶜ, f i x := by rfl

/-- Upper `F`-trimming predicate on `U` relative to `val i` with arbitrary tie-breaking. -/
def IsUpperTrim (U : Set V) (val : V → ℝ) (i : V) (F : ℕ) (rem : Set V) : Prop :=
  rem ⊆ {j ∈ U | val i < val j} ∧
    rem.ncard ≤ F ∧
    (rem.ncard < F → {j ∈ U | val i < val j} ⊆ rem) ∧
    ∀ j ∈ rem, ∀ q ∈ U \ rem, val q ≤ val j

lemma isUpperTrim_def (U : Set V) (val : V → ℝ) (i : V) (F : ℕ) (rem : Set V) :
    IsUpperTrim U val i F rem =
      (rem ⊆ {j ∈ U | val i < val j} ∧
        rem.ncard ≤ F ∧
        (rem.ncard < F → {j ∈ U | val i < val j} ⊆ rem) ∧
        ∀ j ∈ rem, ∀ q ∈ U \ rem, val q ≤ val j) := by rfl

@[simp]
theorem isUpperTrim_iff {U : Set V} {val : V → ℝ} {i : V} {F : ℕ} {rem : Set V} :
    IsUpperTrim U val i F rem ↔
      rem ⊆ {j ∈ U | val i < val j} ∧
        rem.ncard ≤ F ∧
        (rem.ncard < F → {j ∈ U | val i < val j} ⊆ rem) ∧
        ∀ j ∈ rem, ∀ q ∈ U \ rem, val q ≤ val j := by rfl

theorem IsUpperTrim.notMem_self {U : Set V} {val : V → ℝ} {i : V} {F : ℕ} {rem : Set V}
    (h : IsUpperTrim U val i F rem) : i ∉ rem := fun hi ↦
  (lt_irrefl (val i)) (h.1 hi).2

theorem IsUpperTrim.subset_diff_singleton {U : Set V} {val : V → ℝ} {i : V} {F : ℕ} {rem : Set V}
    (h : IsUpperTrim U val i F rem) : rem ⊆ U \ {i} := fun _hj hmem ↦
  ⟨(h.1 hmem).1, fun hji ↦ h.notMem_self (hji ▸ hmem)⟩

/-- Lower `F`-trimming predicate on `U` relative to `val i` with arbitrary tie-breaking. -/
def IsLowerTrim (U : Set V) (val : V → ℝ) (i : V) (F : ℕ) (rem : Set V) : Prop :=
  rem ⊆ {j ∈ U | val j < val i} ∧
    rem.ncard ≤ F ∧
    (rem.ncard < F → {j ∈ U | val j < val i} ⊆ rem) ∧
    ∀ j ∈ rem, ∀ q ∈ U \ rem, val j ≤ val q

lemma isLowerTrim_def (U : Set V) (val : V → ℝ) (i : V) (F : ℕ) (rem : Set V) :
    IsLowerTrim U val i F rem =
      (rem ⊆ {j ∈ U | val j < val i} ∧
        rem.ncard ≤ F ∧
        (rem.ncard < F → {j ∈ U | val j < val i} ⊆ rem) ∧
        ∀ j ∈ rem, ∀ q ∈ U \ rem, val j ≤ val q) := by rfl

@[simp]
theorem isLowerTrim_iff {U : Set V} {val : V → ℝ} {i : V} {F : ℕ} {rem : Set V} :
    IsLowerTrim U val i F rem ↔
      rem ⊆ {j ∈ U | val j < val i} ∧
        rem.ncard ≤ F ∧
        (rem.ncard < F → {j ∈ U | val j < val i} ⊆ rem) ∧
        ∀ j ∈ rem, ∀ q ∈ U \ rem, val j ≤ val q := by rfl

/-- Duality between lower `F`-trimming of `val` and upper `F`-trimming of `-val`. -/
theorem isLowerTrim_iff_isUpperTrim_neg {U : Set V} {val : V → ℝ} {i : V} {F : ℕ} {rem : Set V} :
    IsLowerTrim U val i F rem ↔ IsUpperTrim U (fun j ↦ -val j) i F rem := by
  simp [IsLowerTrim, IsUpperTrim, neg_lt_neg_iff, neg_le_neg_iff]

theorem IsLowerTrim.notMem_self {U : Set V} {val : V → ℝ} {i : V} {F : ℕ} {rem : Set V}
    (h : IsLowerTrim U val i F rem) : i ∉ rem :=
  (isLowerTrim_iff_isUpperTrim_neg.mp h).notMem_self

theorem IsLowerTrim.subset_diff_singleton {U : Set V} {val : V → ℝ} {i : V} {F : ℕ} {rem : Set V}
    (h : IsLowerTrim U val i F rem) : rem ⊆ U \ {i} :=
  (isLowerTrim_iff_isUpperTrim_neg.mp h).subset_diff_singleton

theorem IsUpperTrim.disjoint_isLowerTrim {U : Set V} {val : V → ℝ} {i : V} {F : ℕ}
    {remHi remLo : Set V} (hHi : IsUpperTrim U val i F remHi)
    (hLo : IsLowerTrim U val i F remLo) : Disjoint remHi remLo :=
  Set.disjoint_left.mpr fun _ hjHi hjLo ↦
    lt_asymm (hHi.1 hjHi).2 (hLo.1 hjLo).2

end GraphDefs

/-! ### Standing convex, subgradient, and harmonic step-size assumptions -/

section Assumptions

variable {V : Type*} {d : ℕ}

/-- Standing convexity and bounded-minimizer assumption (`asm: convex`): for every `i : V`, `f_i`
is convex on `ℝ^d` and its set of global minimizers `argmin f_i` is nonempty and bounded. -/
def HasConvexBoundedArgmin (f : V → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ i : V, ConvexOn ℝ Set.univ (f i) ∧
    {x : EuclideanSpace ℝ (Fin d) | IsMinOn (f i) Set.univ x}.Nonempty ∧
    Bornology.IsBounded {x : EuclideanSpace ℝ (Fin d) | IsMinOn (f i) Set.univ x}

lemma hasConvexBoundedArgmin_def (f : V → EuclideanSpace ℝ (Fin d) → ℝ) :
    HasConvexBoundedArgmin f =
      ∀ i : V, ConvexOn ℝ Set.univ (f i) ∧
        {x : EuclideanSpace ℝ (Fin d) | IsMinOn (f i) Set.univ x}.Nonempty ∧
        Bornology.IsBounded {x : EuclideanSpace ℝ (Fin d) | IsMinOn (f i) Set.univ x} := by rfl

@[simp]
theorem hasConvexBoundedArgmin_iff {f : V → EuclideanSpace ℝ (Fin d) → ℝ} :
    HasConvexBoundedArgmin f ↔
      ∀ i : V, ConvexOn ℝ Set.univ (f i) ∧
        {x : EuclideanSpace ℝ (Fin d) | IsMinOn (f i) Set.univ x}.Nonempty ∧
        Bornology.IsBounded {x : EuclideanSpace ℝ (Fin d) | IsMinOn (f i) Set.univ x} := by rfl

/-- Uniform subgradient norm bound assumption (`asm: gradient_bound`): `L > 0` and every
subgradient `g ∈ ∂f_i(x)` satisfies `‖g‖ ≤ L`. -/
def HasBoundedSubgradients (f : V → EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ) : Prop :=
  0 < L ∧ ∀ (i : V) (x g : EuclideanSpace ℝ (Fin d)), g ∈ euclideanSubdiff (f i) x → ‖g‖ ≤ L

lemma hasBoundedSubgradients_def (f : V → EuclideanSpace ℝ (Fin d) → ℝ) (L : ℝ) :
    HasBoundedSubgradients f L =
      (0 < L ∧ ∀ (i : V) (x g : EuclideanSpace ℝ (Fin d)),
        g ∈ euclideanSubdiff (f i) x → ‖g‖ ≤ L) := by rfl

@[simp]
theorem hasBoundedSubgradients_iff {f : V → EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ} :
    HasBoundedSubgradients f L ↔
      0 < L ∧ ∀ (i : V) (x g : EuclideanSpace ℝ (Fin d)),
        g ∈ euclideanSubdiff (f i) x → ‖g‖ ≤ L := by rfl

/-- Harmonic step-size schedule (`asm: step-size`): `η[k] = c₁ / (k + c₂)` for positive constants
`c₁, c₂ > 0`. -/
def IsHarmonicStepSize (η : ℕ → ℝ) : Prop :=
  ∃ c₁ > 0, ∃ c₂ > 0, ∀ k : ℕ, η k = c₁ / ((k : ℝ) + c₂)

lemma isHarmonicStepSize_def (η : ℕ → ℝ) :
    IsHarmonicStepSize η = ∃ c₁ > 0, ∃ c₂ > 0, ∀ k : ℕ, η k = c₁ / ((k : ℝ) + c₂) := by rfl

@[simp]
theorem isHarmonicStepSize_iff {η : ℕ → ℝ} :
    IsHarmonicStepSize η ↔ ∃ c₁ > 0, ∃ c₂ > 0, ∀ k : ℕ, η k = c₁ / ((k : ℝ) + c₂) := by rfl

/-- Every harmonic step-size `η[k] = c₁ / (k + c₂)` is strictly positive. -/
theorem IsHarmonicStepSize.pos {η : ℕ → ℝ} (hη : IsHarmonicStepSize η) (k : ℕ) : 0 < η k := by
  rcases hη with ⟨c₁, hc₁, c₂, hc₂, hform⟩
  rw [hform k]
  exact div_pos hc₁ (by positivity)

/-- Every harmonic step-size `η[k] = c₁ / (k + c₂)` is strictly decreasing (`η[k + 1] < η[k]`). -/
theorem IsHarmonicStepSize.strictAnti {η : ℕ → ℝ} (hη : IsHarmonicStepSize η) :
    StrictAnti η := by
  rcases hη with ⟨c₁, hc₁, c₂, hc₂, hform⟩
  intro a b hab
  rw [hform a, hform b]
  have ha : (0 : ℝ) < (a : ℝ) + c₂ := by positivity
  have hab' : (a : ℝ) + c₂ < (b : ℝ) + c₂ := add_lt_add_left (Nat.cast_lt.mpr hab) c₂
  exact div_lt_div_of_pos_left hc₁ ha hab'

theorem IsHarmonicStepSize.antitone {η : ℕ → ℝ} (hη : IsHarmonicStepSize η) : Antitone η :=
  hη.strictAnti.antitone

/-- A harmonic step-size schedule converges to `0` as `k → ∞` (`\eqref{eqn: step-size limit}`). -/
theorem IsHarmonicStepSize.tendsto_zero {η : ℕ → ℝ} (hη : IsHarmonicStepSize η) :
    Tendsto η atTop (𝓝 0) := by
  rcases hη with ⟨c₁, _, c₂, _, hform⟩
  have h1 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + c₂)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have h2 : Tendsto (fun k : ℕ ↦ c₁ * ((k : ℝ) + c₂)⁻¹) atTop (𝓝 (c₁ * 0)) :=
    tendsto_const_nhds.mul h1
  rw [mul_zero] at h2
  refine h2.congr fun k ↦ ?_
  rw [hform k, div_eq_mul_inv]

/-- A harmonic step-size schedule is not summable (`∑_{k=0}^∞ η[k] = ∞`,
`\eqref{eqn: step-size limit}`). -/
theorem IsHarmonicStepSize.not_summable {η : ℕ → ℝ} (hη : IsHarmonicStepSize η) :
    ¬ Summable η := by
  rcases hη with ⟨c₁, hc₁, c₂, hc₂, hform⟩
  intro hsum
  have hbase : ¬ Summable (fun k : ℕ ↦ 1 / |(k : ℝ) + c₂| ^ (1 : ℝ)) := by
    rw [Real.summable_one_div_nat_add_rpow c₂ 1]
    exact lt_irrefl 1
  apply hbase
  have hsmul : Summable (fun k : ℕ ↦ c₁⁻¹ * η k) := hsum.mul_left c₁⁻¹
  refine hsmul.congr fun k ↦ ?_
  have hpos : 0 < (k : ℝ) + c₂ := by positivity
  rw [hform k, abs_of_pos hpos, Real.rpow_one]
  field_simp [hc₁.ne', hpos.ne']

end Assumptions

/-! ### Auxiliary extremum and exponential contraction quantities -/

section AuxQuantities

variable {V : Type*} {d : ℕ}

/-- Maximum regular auxiliary coordinate `M^{(ℓ)}[k] := sup_{i ∈ ℛ} y_i^{(ℓ)}[k]`. -/
noncomputable def auxMax (A : Set V) (y : ℕ → V → EuclideanSpace ℝ (Fin d))
    (k : ℕ) (ℓ : Fin d) : ℝ :=
  sSup ((fun i : V ↦ (y k i).ofLp ℓ) '' Aᶜ)

lemma auxMax_def (A : Set V) (y : ℕ → V → EuclideanSpace ℝ (Fin d)) (k : ℕ) (ℓ : Fin d) :
    auxMax A y k ℓ = sSup ((fun i : V ↦ (y k i).ofLp ℓ) '' Aᶜ) := by rfl

@[simp]
theorem auxMax_apply (A : Set V) (y : ℕ → V → EuclideanSpace ℝ (Fin d)) (k : ℕ) (ℓ : Fin d) :
    auxMax A y k ℓ = sSup ((fun i : V ↦ (y k i).ofLp ℓ) '' Aᶜ) := by rfl

/-- Minimum regular auxiliary coordinate `m^{(ℓ)}[k] := inf_{i ∈ ℛ} y_i^{(ℓ)}[k]`. -/
noncomputable def auxMin (A : Set V) (y : ℕ → V → EuclideanSpace ℝ (Fin d))
    (k : ℕ) (ℓ : Fin d) : ℝ :=
  sInf ((fun i : V ↦ (y k i).ofLp ℓ) '' Aᶜ)

lemma auxMin_def (A : Set V) (y : ℕ → V → EuclideanSpace ℝ (Fin d)) (k : ℕ) (ℓ : Fin d) :
    auxMin A y k ℓ = sInf ((fun i : V ↦ (y k i).ofLp ℓ) '' Aᶜ) := by rfl

@[simp]
theorem auxMin_apply (A : Set V) (y : ℕ → V → EuclideanSpace ℝ (Fin d)) (k : ℕ) (ℓ : Fin d) :
    auxMin A y k ℓ = sInf ((fun i : V ↦ (y k i).ofLp ℓ) '' Aᶜ) := by rfl

/-- Coordinate spread `D^{(ℓ)}[k] := M^{(ℓ)}[k] - m^{(ℓ)}[k]`. -/
noncomputable def auxDiamCoord (A : Set V) (y : ℕ → V → EuclideanSpace ℝ (Fin d))
    (k : ℕ) (ℓ : Fin d) : ℝ :=
  auxMax A y k ℓ - auxMin A y k ℓ

lemma auxDiamCoord_def (A : Set V) (y : ℕ → V → EuclideanSpace ℝ (Fin d)) (k : ℕ) (ℓ : Fin d) :
    auxDiamCoord A y k ℓ = auxMax A y k ℓ - auxMin A y k ℓ := by rfl

@[simp]
theorem auxDiamCoord_apply (A : Set V) (y : ℕ → V → EuclideanSpace ℝ (Fin d))
    (k : ℕ) (ℓ : Fin d) :
    auxDiamCoord A y k ℓ = auxMax A y k ℓ - auxMin A y k ℓ := by rfl

/-- Vector of coordinate spreads `𝐃[k] = [D^{(1)}[k], …, D^{(d)}[k]]^T` in
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def auxDiamVec (A : Set V) (y : ℕ → V → EuclideanSpace ℝ (Fin d))
    (k : ℕ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun ℓ : Fin d ↦ auxDiamCoord A y k ℓ)

lemma auxDiamVec_def (A : Set V) (y : ℕ → V → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    auxDiamVec A y k = WithLp.toLp 2 (fun ℓ : Fin d ↦ auxDiamCoord A y k ℓ) := by rfl

@[simp]
theorem auxDiamVec_ofLp (A : Set V) (y : ℕ → V → EuclideanSpace ℝ (Fin d))
    (k : ℕ) (ℓ : Fin d) :
    (auxDiamVec A y k).ofLp ℓ = auxDiamCoord A y k ℓ := by rfl

/-- Multi-step contraction factor `γ := 1 - ω^{|ℛ| - 1} / 2` in `prop: aux convergence`. -/
noncomputable def auxContraction (A : Set V) (ω : ℝ) : ℝ :=
  1 - ω ^ (Aᶜ.ncard - 1) / 2

lemma auxContraction_def (A : Set V) (ω : ℝ) :
    auxContraction A ω = 1 - ω ^ (Aᶜ.ncard - 1) / 2 := by rfl

/-- Exponential decay rate `α := (1 / (|ℛ| - 1)) log(1 / γ)` in `prop: aux convergence`. -/
noncomputable def auxRate (A : Set V) (ω : ℝ) : ℝ :=
  ((Aᶜ.ncard : ℝ) - 1)⁻¹ * Real.log (1 / auxContraction A ω)

lemma auxRate_def (A : Set V) (ω : ℝ) :
    auxRate A ω = ((Aᶜ.ncard : ℝ) - 1)⁻¹ * Real.log (1 / auxContraction A ω) := by rfl

/-- Exponential decay prefactor `β := (1 / γ) ‖𝐃[0]‖` in `prop: aux convergence`. -/
noncomputable def auxPrefactor (A : Set V) (y : ℕ → V → EuclideanSpace ℝ (Fin d)) (ω : ℝ) : ℝ :=
  (auxContraction A ω)⁻¹ * ‖auxDiamVec A y 0‖

lemma auxPrefactor_def (A : Set V) (y : ℕ → V → EuclideanSpace ℝ (Fin d)) (ω : ℝ) :
    auxPrefactor A y ω = (auxContraction A ω)⁻¹ * ‖auxDiamVec A y 0‖ := by rfl

end AuxQuantities

end Papers.arxiv_2403_06502
