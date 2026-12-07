module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faical Yacine Issaka, Murad Özkoç,
   "Topologies derived from the old one via ideals", arXiv:2407.17612,
   https://arxiv.org/abs/2407.17612. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_17612.SharpTopology
public import Papers.arxiv_2407_17612.QuotientAnnihilator
public import PaperLib.Topology.Sets.IdealTopology.LocalFunction
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.Topology.Instances.Irrational

import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Decomposition of Continuity and Applications of the Sharp Operator

This module formalizes the continuity decompositions via the ideal topology $\tau^*(\mathcal{I})$
and the sharp topology $\tau^\sharp(\mathcal{I})$, together with applications of the sharp
operator on Euclidean $\mathbb{R}$ and general spaces, from Issaka and Özkoç (`arXiv:2407.17612`,
Sections 7 and 8).

## Main declarations

- `Papers.arxiv_2407_17612.IsStarContinuous`, `isStarContinuous_def`, `isStarContinuous_iff`,
  `Papers.arxiv_2407_17612.IsSharpContinuous`, `isSharpContinuous_def`, `isSharpContinuous_iff`:
  $*$-continuity and $\sharp$-continuity of a map $f : (X, \tau, \mathcal{I}) \to (Y, \sigma)$.
- `Papers.arxiv_2407_17612.isStarContinuous_iff_continuous`,
  `Papers.arxiv_2407_17612.isSharpContinuous_iff_continuous`: characterization of $*$- and
  $\sharp$-continuity as ordinary continuity with domain topology $\tau^*(\mathcal{I})$ or
  $\tau^\sharp(\mathcal{I})$.
- `Papers.arxiv_2407_17612.Continuous.isStarContinuous`,
  `Papers.arxiv_2407_17612.example_starContinuous_not_continuous`,
  `Papers.arxiv_2407_17612.Continuous.isSharpContinuous`,
  `Papers.arxiv_2407_17612.example_sharpContinuous_not_continuous`: continuous functions are both
  $*$-continuous and $\sharp$-continuous, together with counterexamples on $\mathbb{R}$ showing that
  neither converse holds in general.
- `Papers.arxiv_2407_17612.continuous_iff_isStarContinuous_and_isSharpContinuous`,
  `Papers.arxiv_2407_17612.continuous_iff_continuous_idealTopology_and_sharpTopology`:
  decomposition of continuity into $*$-continuity and $\sharp$-continuity.
- `Papers.arxiv_2407_17612.isHayashiSamuel_annihilatorSingleton_rat`,
  `Papers.arxiv_2407_17612.dense_rat_via_sharp`: proof of density of $\mathbb{Q}$ in Euclidean
  $\mathbb{R}$ via the Hayashi–Samuel characterization
  `dense_iff_isHayashiSamuel_annihilatorSingleton`.
- `Papers.arxiv_2407_17612.t2Space_sharpTopology`: preservation of the Hausdorff separation
  property under passing to $\tau^\sharp(\mathcal{I})$.
- `Papers.arxiv_2407_17612.example_t2_rat_dense_irrational_not_dense`,
  `Papers.arxiv_2407_17612.example_t2_rat_clopen`: Hausdorff topologies on $\mathbb{R}$ via
  sharp topologies in which $\mathbb{Q}$ is dense while $\mathbb{R} \setminus \mathbb{Q}$ is not
  dense, or in which $\mathbb{Q}$ is clopen.
- `Papers.arxiv_2407_17612.not_connectedSpace_sharpTopology_principal_of_isClosed`,
  `Papers.arxiv_2407_17612.example_t2_disconnected_real`: disconnectedness of
  $(X, \tau^\sharp(\mathcal{I}(F)))$ for a nonempty proper closed subset $F \subseteq X$, and the
  resulting disconnected Hausdorff topology on $\mathbb{R}$ generated via $\mathcal{I}(\mathbb{N})$.

## Source correspondence

- Decomposition of continuity (Section 7): `IsStarContinuous`, `IsSharpContinuous`,
  `isStarContinuous_iff_continuous`, `isSharpContinuous_iff_continuous`,
  `Continuous.isStarContinuous`, `example_starContinuous_not_continuous`,
  `Continuous.isSharpContinuous`, `example_sharpContinuous_not_continuous`,
  `continuous_iff_isStarContinuous_and_isSharpContinuous`, and
  `continuous_iff_continuous_idealTopology_and_sharpTopology`.
- Applications of the sharp operator (Section 8): `isHayashiSamuel_annihilatorSingleton_rat`,
  `dense_rat_via_sharp`, `t2Space_sharpTopology`, `example_t2_rat_dense_irrational_not_dense`,
  `example_t2_rat_clopen`, `not_connectedSpace_sharpTopology_principal_of_isClosed`, and
  `example_t2_disconnected_real`.
-/

public section

namespace Papers.arxiv_2407_17612

open Set PaperLib

section ContinuityDecomposition

/-- A function $f : (X, \tau, \mathcal{I}) \to (Y, \sigma)$ is **$*$-continuous** if the
preimage $f^{-1}(V)$ of every open subset $V \subseteq Y$ is open in the ideal topology
$\tau^*(\mathcal{I})$. -/
def IsStarContinuous {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (I : Order.Ideal (Set X)) (f : X → Y) : Prop :=
  ∀ V : Set Y, IsOpen V → @IsOpen X (TopologicalSpace.idealTopology I) (f ⁻¹' V)

/-- Definitional equality unfolding `IsStarContinuous`. -/
lemma isStarContinuous_def {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (I : Order.Ideal (Set X)) (f : X → Y) :
    IsStarContinuous I f =
      (∀ V : Set Y, IsOpen V → @IsOpen X (TopologicalSpace.idealTopology I) (f ⁻¹' V)) := by
  rfl

/-- Characterization of `IsStarContinuous` via preimage openness in `idealTopology`. -/
@[grind =]
lemma isStarContinuous_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {I : Order.Ideal (Set X)} {f : X → Y} :
    IsStarContinuous I f ↔
      ∀ V : Set Y, IsOpen V → @IsOpen X (TopologicalSpace.idealTopology I) (f ⁻¹' V) := by
  rfl

/-- A function $f : (X, \tau, \mathcal{I}) \to (Y, \sigma)$ is **$\sharp$-continuous** if the
preimage $f^{-1}(V)$ of every open subset $V \subseteq Y$ is open in the sharp topology
$\tau^\sharp(\mathcal{I})$. -/
def IsSharpContinuous {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (I : Order.Ideal (Set X)) (f : X → Y) : Prop :=
  ∀ V : Set Y, IsOpen V → @IsOpen X (sharpTopology I) (f ⁻¹' V)

/-- Definitional equality unfolding `IsSharpContinuous`. -/
lemma isSharpContinuous_def {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (I : Order.Ideal (Set X)) (f : X → Y) :
    IsSharpContinuous I f =
      (∀ V : Set Y, IsOpen V → @IsOpen X (sharpTopology I) (f ⁻¹' V)) := by
  rfl

/-- Characterization of `IsSharpContinuous` via preimage openness in `sharpTopology`. -/
@[grind =]
lemma isSharpContinuous_iff {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {I : Order.Ideal (Set X)} {f : X → Y} :
    IsSharpContinuous I f ↔
      ∀ V : Set Y, IsOpen V → @IsOpen X (sharpTopology I) (f ⁻¹' V) := by
  rfl

/-- A function $f : (X, \tau, \mathcal{I}) \to (Y, \sigma)$ is $*$-continuous if and only if
$f : (X, \tau^*(\mathcal{I})) \to (Y, \sigma)$ is continuous. -/
theorem isStarContinuous_iff_continuous {X Y : Type*} [TopologicalSpace X]
    [tY : TopologicalSpace Y] {I : Order.Ideal (Set X)} {f : X → Y} :
    IsStarContinuous I f ↔ @Continuous X Y (TopologicalSpace.idealTopology I) tY f := by
  exact (@continuous_def X Y (TopologicalSpace.idealTopology I) tY f).symm

/-- A function $f : (X, \tau, \mathcal{I}) \to (Y, \sigma)$ is $\sharp$-continuous if and only if
$f : (X, \tau^\sharp(\mathcal{I})) \to (Y, \sigma)$ is continuous. -/
theorem isSharpContinuous_iff_continuous {X Y : Type*} [TopologicalSpace X]
    [tY : TopologicalSpace Y] {I : Order.Ideal (Set X)} {f : X → Y} :
    IsSharpContinuous I f ↔ @Continuous X Y (sharpTopology I) tY f := by
  exact (@continuous_def X Y (sharpTopology I) tY f).symm

/-- Every continuous function $f : (X, \tau) \to (Y, \sigma)$ is $*$-continuous with respect to
any ideal $\mathcal{I}$ on $X$. -/
theorem Continuous.isStarContinuous {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {I : Order.Ideal (Set X)} {f : X → Y} (hf : Continuous f) : IsStarContinuous I f := by
  exact fun _ hV ↦ TopologicalSpace.IsOpen.isOpen_idealTopology (hf.isOpen_preimage _ hV)

/-- The converse of `Continuous.isStarContinuous` fails in general: on Euclidean $\mathbb{R}$ with
the countable ideal `Order.Ideal.countable ℝ` and codomain topology $\sigma$ generated by
$\mathbb{R} \setminus \mathbb{Q}$, the identity map $\mathrm{id} : \mathbb{R} \to \mathbb{R}$ is
$*$-continuous yet fails to be Euclidean continuous. -/
theorem example_starContinuous_not_continuous :
    let t : TopologicalSpace ℝ := inferInstance
    let σ : TopologicalSpace ℝ := TopologicalSpace.generateFrom {(Set.range ((↑) : ℚ → ℝ))ᶜ}
    let I : Order.Ideal (Set ℝ) := Order.Ideal.countable ℝ
    @IsStarContinuous ℝ ℝ t σ I id ∧
      ¬ @Continuous ℝ ℝ t σ id := by
  intro t σ I
  constructor
  · intro V hV
    change TopologicalSpace.GenerateOpen {(Set.range ((↑) : ℚ → ℝ))ᶜ} V at hV
    rw [Set.preimage_id]
    induction hV with
    | basic s hs =>
      rw [Set.mem_singleton_iff] at hs
      subst hs
      exact TopologicalSpace.isOpen_idealTopology_countable_compl_rat_real
    | univ => exact @isOpen_univ ℝ (@TopologicalSpace.idealTopology ℝ t I)
    | inter s t' _ _ ihs iht =>
      exact @IsOpen.inter ℝ (@TopologicalSpace.idealTopology ℝ t I) _ _ ihs iht
    | sUnion S _ ih =>
      exact @isOpen_sUnion ℝ (@TopologicalSpace.idealTopology ℝ t I) _ fun s hs ↦ ih s hs
  · intro hcont
    have hopen_σ : @IsOpen ℝ σ (Set.range ((↑) : ℚ → ℝ))ᶜ :=
      TopologicalSpace.isOpen_generateFrom_of_mem (Set.mem_singleton _)
    rw [@continuous_def] at hcont
    have hopen_R : @IsOpen ℝ t ((Set.range ((↑) : ℚ → ℝ))ᶜ) := by
      simpa only [Set.preimage_id] using hcont _ hopen_σ
    exact TopologicalSpace.not_isOpen_compl_rat_real hopen_R

/-- Every continuous function $f : (X, \tau) \to (Y, \sigma)$ is $\sharp$-continuous with respect
to any ideal $\mathcal{I}$ on $X$. -/
theorem Continuous.isSharpContinuous {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {I : Order.Ideal (Set X)} {f : X → Y} (hf : Continuous f) : IsSharpContinuous I f := by
  exact fun _ hV ↦ IsOpen.isOpen_sharpTopology (hf.isOpen_preimage _ hV)

/-- The converse of `Continuous.isSharpContinuous` fails in general: on Euclidean $\mathbb{R}$
with $\mathcal{I} = \mathcal{I}(\{0\}) = \{\emptyset, \{0\}\}$ and codomain topology
$\tau_0 = \{A \subseteq \mathbb{R} \mid 0 \in A\} \cup \{\emptyset\}$, the identity map
$\mathrm{id} : \mathbb{R} \to \mathbb{R}$ is $\sharp$-continuous yet fails to be Euclidean
continuous because $\{0\}$ is open in $\tau_0$ but not Euclidean open. -/
theorem example_sharpContinuous_not_continuous :
    let t : TopologicalSpace ℝ := inferInstance
    let I : Order.Ideal (Set ℝ) := Order.Ideal.principal ({0} : Set ℝ)
    let τ₀ : TopologicalSpace ℝ := TopologicalSpace.generateFrom {A : Set ℝ | (0 : ℝ) ∈ A}
    (I : Set (Set ℝ)) = {∅, ({0} : Set ℝ)} ∧
      (∀ A : Set ℝ, @IsOpen ℝ τ₀ A ↔ (0 : ℝ) ∈ A ∨ A = ∅) ∧
      @IsSharpContinuous ℝ ℝ t τ₀ I id ∧
      ¬ @Continuous ℝ ℝ t τ₀ id := by
  intro t I τ₀
  have hI_eq : (I : Set (Set ℝ)) = {∅, ({0} : Set ℝ)} := by
    ext A
    simp only [I, SetLike.mem_coe, Order.Ideal.mem_principal, Set.subset_singleton_iff_eq,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  have hτ₀_iff : ∀ A : Set ℝ, @IsOpen ℝ τ₀ A ↔ (0 : ℝ) ∈ A ∨ A = ∅ := by
    intro A
    constructor
    · intro hA
      change TopologicalSpace.GenerateOpen {A : Set ℝ | (0 : ℝ) ∈ A} A at hA
      induction hA with
      | basic s hs => exact Or.inl hs
      | univ => exact Or.inl (Set.mem_univ 0)
      | inter s t' _ _ ihs iht =>
        rcases ihs with h0s | rfl
        · rcases iht with h0t | rfl
          · exact Or.inl ⟨h0s, h0t⟩
          · exact Or.inr (Set.inter_empty s)
        · exact Or.inr (Set.empty_inter t')
      | sUnion S _ ih =>
        by_cases hne : ∃ s ∈ S, (0 : ℝ) ∈ s
        · obtain ⟨s, hsS, h0s⟩ := hne
          exact Or.inl (Set.mem_sUnion.mpr ⟨s, hsS, h0s⟩)
        · push Not at hne
          right
          ext x
          simp only [Set.mem_sUnion, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
          intro s hsS hx
          rcases ih s hsS with h0s | rfl
          · exact hne s hsS h0s
          · exact hx
    · rintro (h0 | rfl)
      · exact TopologicalSpace.isOpen_generateFrom_of_mem h0
      · exact @isOpen_empty ℝ τ₀
  have hsharp_cont : @IsSharpContinuous ℝ ℝ t τ₀ I id := by
    intro A hA
    rcases (hτ₀_iff A).mp hA with h0A | rfl
    · have hcompl_ann : Aᶜ ∈ annihilator (I : Set (Set ℝ)) := by
        rw [annihilator_principal_eq_annihilatorSingleton, mem_annihilatorSingleton_iff]
        ext x
        simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_singleton_iff,
          Set.mem_empty_iff_false, iff_false, not_and]
        rintro hxAc rfl
        exact hxAc h0A
      have hsharp_empty : @sharpFunction ℝ t I Aᶜ = ∅ :=
        @sharpFunction_eq_empty_of_mem_annihilator ℝ t I Aᶜ hcompl_ann
      rw [Set.preimage_id, @isOpen_sharpTopology_iff ℝ t I A, hsharp_empty]
      exact Set.empty_subset Aᶜ
    · rw [Set.preimage_empty]
      exact @isOpen_empty ℝ (@sharpTopology ℝ t I)
  have hnot_cont : ¬ @Continuous ℝ ℝ t τ₀ id := by
    intro hcont
    have h0_τ₀ : @IsOpen ℝ τ₀ ({0} : Set ℝ) := (hτ₀_iff {0}).mpr (Or.inl rfl)
    rw [@continuous_def] at hcont
    have h0_R : @IsOpen ℝ t ({0} : Set ℝ) := by
      simpa only [Set.preimage_id] using hcont _ h0_τ₀
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp h0_R 0 (Set.mem_singleton (0 : ℝ))
    have hmem : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
      exact half_lt_self hε
    have hzero : ε / 2 = 0 := hball hmem
    linarith
  exact ⟨hI_eq, hτ₀_iff, hsharp_cont, hnot_cont⟩

/-- Decomposition of continuity: a function $f : (X, \tau, \mathcal{I}) \to (Y, \sigma)$ is
continuous if and only if it is both $*$-continuous and $\sharp$-continuous. -/
theorem continuous_iff_isStarContinuous_and_isSharpContinuous {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {I : Order.Ideal (Set X)} {f : X → Y} :
    Continuous f ↔ IsStarContinuous I f ∧ IsSharpContinuous I f := by
  constructor
  · intro hf
    exact ⟨Continuous.isStarContinuous hf, Continuous.isSharpContinuous hf⟩
  · rintro ⟨hstar, hsharp⟩
    rw [continuous_def]
    intro V hV
    exact isOpen_iff_idealTopology_and_sharpTopology.mpr ⟨hstar V hV, hsharp V hV⟩

/-- Continuity of $f : (X, \tau) \to (Y, \sigma)$ is equivalent to continuity with respect to
both $\tau^*(\mathcal{I})$ and $\tau^\sharp(\mathcal{I})$. -/
theorem continuous_iff_continuous_idealTopology_and_sharpTopology {X Y : Type*}
    [TopologicalSpace X] [tY : TopologicalSpace Y] {I : Order.Ideal (Set X)} {f : X → Y} :
    Continuous f ↔
      @Continuous X Y (TopologicalSpace.idealTopology I) tY f ∧
        @Continuous X Y (sharpTopology I) tY f := by
  simpa only [isStarContinuous_iff_continuous, isSharpContinuous_iff_continuous] using
    (continuous_iff_isStarContinuous_and_isSharpContinuous (I := I) (f := f))

end ContinuityDecomposition

section SharpApplications

/-- Euclidean $\mathbb{R}$ equipped with the singleton annihilator $\mathrm{Ann}_{\mathbb{Q}}$
is a Hayashi–Samuel space, because every nonempty open set contains an open interval and hence a
rational point. -/
theorem isHayashiSamuel_annihilatorSingleton_rat :
    IsHayashiSamuel ℝ (annihilatorSingleton (Set.range ((↑) : ℚ → ℝ))) := by
  rw [isHayashiSamuel_iff]
  intro U hU hUann
  rw [mem_annihilatorSingleton_iff] at hUann
  by_contra hne
  obtain ⟨x, hxU⟩ := Set.nonempty_iff_ne_empty.mpr hne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU x hxU
  obtain ⟨q, hlt, hgt⟩ := exists_rat_btwn (show x - ε < x + ε by linarith)
  have hq_ball : (q : ℝ) ∈ Metric.ball x ε := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hq_inter : (q : ℝ) ∈ U ∩ Set.range ((↑) : ℚ → ℝ) :=
    ⟨hball hq_ball, ⟨q, rfl⟩⟩
  rw [hUann] at hq_inter
  exact hq_inter

/-- Density of $\mathbb{Q}$ in Euclidean $\mathbb{R}$, deduced from
`dense_iff_isHayashiSamuel_annihilatorSingleton`. -/
theorem dense_rat_via_sharp : Dense (Set.range ((↑) : ℚ → ℝ)) :=
  dense_iff_isHayashiSamuel_annihilatorSingleton.mpr isHayashiSamuel_annihilatorSingleton_rat

/-- The sharp topology $\tau^\sharp(\mathcal{I})$ on a Hausdorff space $(X, \tau)$ is again
Hausdorff, since $\tau \subseteq \tau^\sharp(\mathcal{I})$. -/
theorem t2Space_sharpTopology {X : Type*} [TopologicalSpace X] [T2Space X]
    (I : Order.Ideal (Set X)) : @T2Space X (sharpTopology I) := by
  refine @T2Space.mk X (sharpTopology I) fun {x y} hxy ↦ ?_
  obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := t2_separation hxy
  exact ⟨U, V, IsOpen.isOpen_sharpTopology hU, IsOpen.isOpen_sharpTopology hV, hxU, hyV, hUV⟩

/-- With $\mathcal{I} = \mathcal{I}(\mathbb{Q})$ on Euclidean $\mathbb{R}$, the sharp-topology
space $(\mathbb{R}, \mathcal{U}^\sharp)$ is Hausdorff and $\mathbb{Q}$ is dense in it, whereas
the set of irrational numbers $\mathbb{R} \setminus \mathbb{Q}$ is not dense in
$(\mathbb{R}, \mathcal{U}^\sharp)$. -/
theorem example_t2_rat_dense_irrational_not_dense :
    let I : Order.Ideal (Set ℝ) := Order.Ideal.principal (Set.range ((↑) : ℚ → ℝ))
    @T2Space ℝ (sharpTopology I) ∧
      @Dense ℝ (sharpTopology I) (Set.range ((↑) : ℚ → ℝ)) ∧
      ¬ @Dense ℝ (sharpTopology I) {x : ℝ | Irrational x} := by
  intro I
  let Q : Set ℝ := Set.range ((↑) : ℚ → ℝ)
  have ht2 : @T2Space ℝ (sharpTopology I) := t2Space_sharpTopology I
  have hdQ : @Dense ℝ (sharpTopology I) Q := by
    rw [@dense_iff_closure_eq ℝ (sharpTopology I) Q, closure_sharpTopology_eq, sharpClosure_def,
      sharpFunction_eq_closure_of_mem (Order.Ideal.mem_principal_self : Q ∈ I),
      dense_rat_via_sharp.closure_eq, Set.union_univ]
  have hndI : ¬ @Dense ℝ (sharpTopology I) {x : ℝ | Irrational x} := by
    intro hdense
    have hIrr_eq : ({x : ℝ | Irrational x} : Set ℝ) = Qᶜ := rfl
    have hIrr_ann : ({x : ℝ | Irrational x} : Set ℝ) ∈ annihilator (I : Set (Set ℝ)) := by
      rw [hIrr_eq, annihilator_principal_eq_annihilatorSingleton, mem_annihilatorSingleton_iff]
      exact Set.compl_inter_self Q
    have hcl_eq :
        @closure ℝ (sharpTopology I) {x : ℝ | Irrational x} = {x : ℝ | Irrational x} := by
      rw [closure_sharpTopology_eq, sharpClosure_def,
        sharpFunction_eq_empty_of_mem_annihilator hIrr_ann, Set.union_empty]
    have huniv : ({x : ℝ | Irrational x} : Set ℝ) = Set.univ := by
      rw [← hcl_eq]
      exact (@dense_iff_closure_eq ℝ (sharpTopology I) {x : ℝ | Irrational x}).mp hdense
    have h0 : (0 : ℝ) ∈ ({x : ℝ | Irrational x} : Set ℝ) := huniv ▸ Set.mem_univ (0 : ℝ)
    exact h0 ⟨0, Rat.cast_zero⟩
  exact ⟨ht2, hdQ, hndI⟩

/-- With $\mathcal{I} = \mathcal{I}(\{0\})$ on Euclidean $\mathbb{R}$, the sharp-topology space
$(\mathbb{R}, \mathcal{U}^\sharp)$ is Hausdorff, satisfies $A^\sharp = \{0\}$ (with $A^* =
\overline{A}$ or $A^* = \overline{A} \setminus \{0\}$) whenever $0 \in A$ and $A^\sharp =
\emptyset$ (with $A^* = \overline{A}$) whenever $0 \notin A$, and makes $\mathbb{Q}$ clopen. -/
theorem example_t2_rat_clopen :
    let I : Order.Ideal (Set ℝ) := Order.Ideal.principal ({0} : Set ℝ)
    @T2Space ℝ (sharpTopology I) ∧
      (∀ A : Set ℝ, (0 : ℝ) ∈ A →
        sharpFunction I A = {0} ∧
          (TopologicalSpace.localFunction I A = closure A ∨
            TopologicalSpace.localFunction I A = closure A \ {0})) ∧
      (∀ A : Set ℝ, (0 : ℝ) ∉ A →
        sharpFunction I A = ∅ ∧ TopologicalSpace.localFunction I A = closure A) ∧
      @IsClopen ℝ (sharpTopology I) (Set.range ((↑) : ℚ → ℝ)) := by
  intro I
  have ht2 : @T2Space ℝ (sharpTopology I) := t2Space_sharpTopology I
  have hsharp_eq : ∀ A : Set ℝ, sharpFunction I A = closure (A ∩ ({0} : Set ℝ)) := by
    intro A
    rw [sharpFunction_eq_localFunction_annihilator, annihilator_principal_eq_complPrincipal,
      complPrincipal_eq_principal_compl, TopologicalSpace.localFunction_principal,
      Set.sdiff_compl]
  have hmem_case : ∀ A : Set ℝ, (0 : ℝ) ∈ A →
      sharpFunction I A = {0} ∧
        (TopologicalSpace.localFunction I A = closure A ∨
          TopologicalSpace.localFunction I A = closure A \ {0}) := by
    intro A h0A
    have hsharp0 : sharpFunction I A = {0} := by
      rw [hsharp_eq]
      have hinter : A ∩ ({0} : Set ℝ) = {0} := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_singleton_iff, and_iff_right_iff_imp]
        rintro rfl
        exact h0A
      rw [hinter, isClosed_singleton.closure_eq]
    refine ⟨hsharp0, ?_⟩
    rw [TopologicalSpace.localFunction_principal]
    have hsub_cl : closure (A \ {0}) ⊆ closure A := closure_mono Set.sdiff_subset
    have hcl_sdiff : closure A \ {0} ⊆ closure (A \ {0}) := by
      intro x ⟨hx_cl, hx0⟩
      rw [mem_closure_iff] at hx_cl ⊢
      intro U hU hxU
      obtain ⟨y, ⟨hyU, hy0⟩, hyA⟩ :=
        hx_cl (U \ {0}) (hU.sdiff isClosed_singleton) ⟨hxU, hx0⟩
      exact ⟨y, hyU, hyA, hy0⟩
    by_cases h0_cl : (0 : ℝ) ∈ closure (A \ {0})
    · refine Or.inl (Set.Subset.antisymm hsub_cl fun x hx ↦ ?_)
      by_cases hx0 : x = 0
      · exact hx0 ▸ h0_cl
      · exact hcl_sdiff ⟨hx, hx0⟩
    · exact Or.inr (Set.Subset.antisymm
        (fun x hx ↦ ⟨hsub_cl hx, fun hx0 ↦ h0_cl (hx0 ▸ hx)⟩) hcl_sdiff)
  have hnot_case : ∀ A : Set ℝ, (0 : ℝ) ∉ A →
      sharpFunction I A = ∅ ∧ TopologicalSpace.localFunction I A = closure A := by
    intro A h0A
    have hsharp_empty : sharpFunction I A = ∅ := by
      rw [hsharp_eq]
      have hinter : A ∩ ({0} : Set ℝ) = ∅ := by
        ext x
        simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false,
          not_and]
        rintro hxA rfl
        exact h0A hxA
      rw [hinter, closure_empty]
    have hloc_cl : TopologicalSpace.localFunction I A = closure A := by
      rw [TopologicalSpace.localFunction_principal]
      have hsdiff : A \ ({0} : Set ℝ) = A := by
        ext x
        simp only [Set.mem_sdiff, Set.mem_singleton_iff, and_iff_left_iff_imp]
        rintro hxA rfl
        exact h0A hxA
      rw [hsdiff]
    exact ⟨hsharp_empty, hloc_cl⟩
  have hQ_clopen : @IsClopen ℝ (sharpTopology I) (Set.range ((↑) : ℚ → ℝ)) := by
    let Q : Set ℝ := Set.range ((↑) : ℚ → ℝ)
    have h0Q : (0 : ℝ) ∈ Q := ⟨0, Rat.cast_zero⟩
    have hQ_closed : @IsClosed ℝ (sharpTopology I) Q := by
      rw [isClosed_sharpTopology_iff, (hmem_case Q h0Q).1, Set.singleton_subset_iff]
      exact h0Q
    have hQ_open : @IsOpen ℝ (sharpTopology I) Q := by
      rw [isOpen_sharpTopology_iff, (hnot_case Qᶜ (Set.notMem_compl_iff.mpr h0Q)).1]
      exact Set.empty_subset Qᶜ
    exact ⟨hQ_closed, hQ_open⟩
  exact ⟨ht2, hmem_case, hnot_case, hQ_clopen⟩

/-- If $F$ is a nonempty proper closed subset of $(X, \tau)$, then
$(X, \tau^\sharp(\mathcal{I}(F)))$ is disconnected. -/
theorem not_connectedSpace_sharpTopology_principal_of_isClosed {X : Type*} [TopologicalSpace X]
    {F : Set X} (hF : IsClosed F) (hF_ne : F ≠ ∅) (hF_univ : F ≠ Set.univ) :
    ¬ @ConnectedSpace X (sharpTopology (Order.Ideal.principal F)) := by
  let I : Order.Ideal (Set X) := Order.Ideal.principal F
  have hFc_open : @IsOpen X (sharpTopology I) Fᶜ :=
    IsOpen.isOpen_sharpTopology hF.isOpen_compl
  have hFc_ann : Fᶜ ∈ annihilator (I : Set (Set X)) := by
    rw [annihilator_principal_eq_annihilatorSingleton, mem_annihilatorSingleton_iff]
    exact Set.compl_inter_self F
  have hFc_closed : @IsClosed X (sharpTopology I) Fᶜ := by
    rw [isClosed_sharpTopology_iff, sharpFunction_eq_empty_of_mem_annihilator hFc_ann]
    exact Set.empty_subset Fᶜ
  have hFc_clopen : @IsClopen X (sharpTopology I) Fᶜ := ⟨hFc_closed, hFc_open⟩
  have hFc_ne : Fᶜ ≠ ∅ := fun h ↦ hF_univ (Set.compl_empty_iff.mp h)
  have hFc_univ : Fᶜ ≠ Set.univ := fun h ↦ hF_ne (Set.compl_univ_iff.mp h)
  intro hconn
  rcases ((@connectedSpace_iff_clopen X (sharpTopology I)).mp hconn).2 Fᶜ hFc_clopen with
    h | h
  · exact hFc_ne h
  · exact hFc_univ h

/-- With $\mathcal{I} = \mathcal{I}(\mathbb{N})$ on Euclidean $\mathbb{R}$, $\mathbb{N}$ is
closed in $\mathbb{R}$ and $(\mathbb{R}, \mathcal{U}^\sharp(\mathcal{I}(\mathbb{N})))$ is a
disconnected Hausdorff space. -/
theorem example_t2_disconnected_real :
    let I : Order.Ideal (Set ℝ) := Order.Ideal.principal (Set.range ((↑) : ℕ → ℝ))
    IsClosed (Set.range ((↑) : ℕ → ℝ)) ∧
      @T2Space ℝ (sharpTopology I) ∧
      ¬ @ConnectedSpace ℝ (sharpTopology I) := by
  intro I
  have hN_closed : IsClosed (Set.range ((↑) : ℕ → ℝ)) := by
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro x hx
    by_cases hneg : x < 0
    · refine ⟨Set.Iio 0, fun y hy ⟨n, hn⟩ ↦ ?_, isOpen_Iio, hneg⟩
      have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have hlt : (n : ℝ) < 0 := hn ▸ hy
      linarith
    · push Not at hneg
      let n : ℕ := Nat.floor x
      have hn_le : (n : ℝ) ≤ x := Nat.floor_le hneg
      have hx_lt : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
      have hn_lt : (n : ℝ) < x := lt_of_le_of_ne hn_le fun heq ↦ hx ⟨n, heq⟩
      refine ⟨Set.Ioo (n : ℝ) ((n : ℝ) + 1), fun y hy ⟨m, hm⟩ ↦ ?_, isOpen_Ioo, hn_lt, hx_lt⟩
      have hm1 : (n : ℝ) < m := hm ▸ hy.1
      have hm2 : (m : ℝ) < (n : ℝ) + 1 := hm ▸ hy.2
      have hmn1 : n < m := by exact_mod_cast hm1
      have hmn2 : m < n + 1 := by exact_mod_cast hm2
      omega
  have hN_ne : Set.range ((↑) : ℕ → ℝ) ≠ ∅ :=
    Set.Nonempty.ne_empty ⟨0, 0, Nat.cast_zero⟩
  have hN_univ : Set.range ((↑) : ℕ → ℝ) ≠ Set.univ := by
    intro h
    have hmem : (1 / 2 : ℝ) ∈ Set.range ((↑) : ℕ → ℝ) := h ▸ Set.mem_univ (1 / 2 : ℝ)
    obtain ⟨n, hn⟩ := hmem
    have h2 : (2 * n : ℕ) = 1 := by
      exact_mod_cast (show (2 : ℝ) * n = 1 by linarith)
    omega
  exact ⟨hN_closed, t2Space_sharpTopology I,
    not_connectedSpace_sharpTopology_principal_of_isClosed hN_closed hN_ne hN_univ⟩

end SharpApplications

end Papers.arxiv_2407_17612
