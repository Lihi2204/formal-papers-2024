module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgios Bakirtzis, Michail Savvas, Ruihan
   Zhao, Sandeep Chinchali, Ufuk Topcu, "Reduce, Reuse, Recycle: Categories for Compositional
   Reinforcement Learning", arXiv:2408.13376 (v1), https://arxiv.org/abs/2408.13376, DOI:
   https://doi.org/10.3233/faia240797. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2408.13376/README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Terminal
public import Mathlib.CategoryTheory.Limits.Types.Pullbacks
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Category of Markov Decision Processes and Subprocesses

Formalizes Markov decision processes, morphisms, the category $\mathsf{MDP}$, terminal object
analysis, subprocesses, full subprocesses, and the canonical maximal subprocess factorization
theorem from Section 3 of Bakirtzis, Savvas, Zhao, Chinchali, and Topcu (`arXiv:2408.13376v1`).

## Main declarations

- `Papers.arxiv_2408_13376.MDP`: Markov decision process $(S, A, \psi, T, R)$ on a measurable
  state space $S$.
- `Papers.arxiv_2408_13376.MDP.Hom`, `Papers.arxiv_2408_13376.MDP.instCategoryMDP`:
  morphisms of MDPs and the `CategoryTheory.Category` instance.
- `Papers.arxiv_2408_13376.ptMDP`, `Papers.arxiv_2408_13376.ptMDP_not_isTerminal`,
  `Papers.arxiv_2408_13376.ptMDP_unique_of_const_reward`,
  `Papers.arxiv_2408_13376.terminalMDP`, `Papers.arxiv_2408_13376.isTerminal_terminalMDP`:
  refutation of the one-point terminal claim under strict reward preservation, constant-reward
  qualification, and the actual terminal object $(*, \mathbb{R})$.
- `Papers.arxiv_2408_13376.IsSubprocessMor`, `Papers.arxiv_2408_13376.IsSubprocess`,
  `Papers.arxiv_2408_13376.IsFullSubprocessMor`,
  `Papers.arxiv_2408_13376.IsFullSubprocess`: subprocess and full (cartesian) subprocess
  predicates.
- `Papers.arxiv_2408_13376.canonicalSubprocess`,
  `Papers.arxiv_2408_13376.canonicalSubprocessMor`,
  `Papers.arxiv_2408_13376.canonicalSubprocess_unique_factor`: canonical maximal subprocess on a
  state subset $S_1 \subseteq S_2$ and unique factorization.

## Source correspondence

Corresponds to `manuscript.tex` (`arXiv:2408.13376v1`):
- `\label{def:mdp}`: `Papers.arxiv_2408_13376.MDP`.
- Definition (Category of MDPs): `Papers.arxiv_2408_13376.MDP.Hom`, `MDP.instCategoryMDP`.
- L253 terminal object claim: `ptMDP`, `ptMDP_not_isTerminal`, `ptMDP_unique_of_const_reward`,
  `terminalMDP`, `isTerminal_terminalMDP`.
- `\label{subprocess}`: `IsSubprocessMor`, `IsSubprocess`, `IsFullSubprocessMor`,
  `IsFullSubprocess`.
- L268, L270-275 (`\label{def of A_1}`), and Proposition 1 (`subprocessprop`):
  `subprocess_measure_disjoint_range_eq_zero`, `canonicalSubprocess`,
  `canonicalSubprocessMor`, `canonicalSubprocess_unique_factor`.
-/

public section

namespace Papers.arxiv_2408_13376

open CategoryTheory MeasureTheory

universe u v

section ProbabilityMapHelpers

/-- Pushing a probability measure forward along `id` leaves it unchanged. -/
lemma probabilityMeasure_map_id {α : Type*} [MeasurableSpace α]
    (μ : ProbabilityMeasure α) : μ.map id = μ := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map, Measure.map_id]

/-- Pushing a probability measure forward commutes with composition of measurable maps. -/
lemma probabilityMeasure_map_comp {α β γ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] (μ : ProbabilityMeasure α)
    {f : α → β} {g : β → γ} (hf : Measurable f) (hg : Measurable g) :
    (μ.map f).map g = μ.map (g ∘ f) := by
  apply ProbabilityMeasure.toMeasure_injective
  simp only [ProbabilityMeasure.toMeasure_map, Measure.map_map hg hf]

/-- Pushforward along `Subtype.val : S → α` is injective on `ProbabilityMeasure S` equipped
with the subspace $\sigma$-algebra, even when $S$ is not measurable in $\alpha$. -/
theorem probabilityMeasure_map_subtypeVal_injective {α : Type*} [MeasurableSpace α]
    (S : Set α) :
    Function.Injective (fun μ : ProbabilityMeasure S ↦ μ.map Subtype.val) := by
  intro μ ν h
  apply ProbabilityMeasure.toMeasure_injective
  refine Measure.ext fun B hB ↦ ?_
  obtain ⟨E, hE, rfl⟩ := hB
  have hmeas : Measurable (Subtype.val : S → α) := measurable_subtype_coe
  have h_eq := congrArg (fun ρ : ProbabilityMeasure α ↦ (ρ : Measure α) E) h
  simpa only [ProbabilityMeasure.toMeasure_map, Measure.map_apply hmeas hE] using h_eq

private lemma probMeasure_dirac_eq_map_const {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : ProbabilityMeasure α) (b : β) :
    (⟨Measure.dirac b, Measure.dirac.isProbabilityMeasure⟩ : ProbabilityMeasure β) =
      μ.map (fun _ ↦ b) := by
  classical
  apply ProbabilityMeasure.toMeasure_injective
  refine Measure.ext fun s hs ↦ ?_
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply measurable_const hs]
  change Measure.dirac b s = (μ : Measure α) ((fun _ ↦ b) ⁻¹' s)
  rw [Measure.dirac_apply' _ hs, Set.indicator_apply]
  by_cases hb : b ∈ s <;> simp [hb]

end ProbabilityMapHelpers

/-- A Markov decision process $\mathcal{M} = (S, A, \psi, T, R)$ consisting of a measurable state
space $S$, a state-action space $A$, a state projection $\psi \colon A \to S$, a transition kernel
$T \colon A \to \mathcal{P}_S$, and a reward function $R \colon A \to \mathbb{R}$. -/
structure MDP : Type (max u v + 1) where
  /-- State space $S$. -/
  S : Type u
  /-- Fixed $\sigma$-algebra on $S$. -/
  [measS : MeasurableSpace S]
  /-- Total state-action space $A$. -/
  A : Type v
  /-- Projection $\psi \colon A \to S$ mapping each action to its state. -/
  ψ : A → S
  /-- Transition probability assignment $T \colon A \to \mathcal{P}_S$. -/
  T : A → ProbabilityMeasure S
  /-- Reward function $R \colon A \to \mathbb{R}$. -/
  R : A → ℝ

attribute [local instance] MDP.measS

namespace MDP

/-- A morphism $m = (f, g) \colon \mathcal{M}_1 \to \mathcal{M}_2$ in $\mathsf{MDP}$ consists of
a measurable state map $f \colon S_1 \to S_2$ and an action map $g \colon A_1 \to A_2$ compatible
with $\psi$, transition probabilities $T$, and rewards $R$. -/
@[ext]
structure Hom (M₁ M₂ : MDP.{u, v}) : Type (max u v) where
  /-- Measurable map on state spaces $f \colon S_1 \to S_2$. -/
  f : M₁.S → M₂.S
  /-- Map on state-action spaces $g \colon A_1 \to A_2$. -/
  g : M₁.A → M₂.A
  /-- Measurability of $f$. -/
  measurable_f : Measurable f
  /-- Action-state compatibility $\psi_2 \circ g = f \circ \psi_1$. -/
  compat_ψ : M₂.ψ ∘ g = f ∘ M₁.ψ
  /-- Transition-probability compatibility $T_2 \circ g = f_* \circ T_1$. -/
  compat_T : ∀ a : M₁.A, M₂.T (g a) = (M₁.T a).map f
  /-- Reward compatibility $R_1 = R_2 \circ g$. -/
  compat_R : M₁.R = M₂.R ∘ g

/-- Category structure on Markov decision processes $\mathsf{MDP}$. -/
@[instance_reducible]
instance instCategoryMDP : CategoryTheory.Category (MDP.{u, v}) where
  Hom M₁ M₂ := Hom M₁ M₂
  id M :=
    { f := id
      g := id
      measurable_f := measurable_id
      compat_ψ := rfl
      compat_T := fun a ↦ (probabilityMeasure_map_id (M.T a)).symm
      compat_R := rfl }
  comp {M₁ M₂ M₃} m₁ m₂ :=
    { f := m₂.f ∘ m₁.f
      g := m₂.g ∘ m₁.g
      measurable_f := m₂.measurable_f.comp m₁.measurable_f
      compat_ψ := by
        funext a
        exact (congr_fun m₂.compat_ψ (m₁.g a)).trans
          (congrArg m₂.f (congr_fun m₁.compat_ψ a))
      compat_T := fun a ↦ by
        change M₃.T (m₂.g (m₁.g a)) = (M₁.T a).map (m₂.f ∘ m₁.f)
        rw [m₂.compat_T (m₁.g a), m₁.compat_T a,
          probabilityMeasure_map_comp _ m₁.measurable_f m₂.measurable_f]
      compat_R := by
        rw [m₁.compat_R, m₂.compat_R]
        rfl }
  id_comp _ := Hom.ext rfl rfl
  comp_id _ := Hom.ext rfl rfl
  assoc _ _ _ := Hom.ext rfl rfl

/-- Extensionality for morphisms in `MDP`. -/
@[ext]
theorem hom_ext {M₁ M₂ : MDP.{u, v}} {m₁ m₂ : M₁ ⟶ M₂}
    (hf : m₁.f = m₂.f) (hg : m₁.g = m₂.g) : m₁ = m₂ :=
  Hom.ext hf hg

/-- Underlying state-space map of the identity morphism. -/
lemma id_f (M : MDP.{u, v}) : (𝟙 M : M ⟶ M).f = id := rfl

/-- Pointwise evaluation of the state-space map of the identity morphism. -/
@[simp] lemma id_f_apply (M : MDP.{u, v}) (s : M.S) : (𝟙 M : M ⟶ M).f s = s := rfl

/-- Underlying action-space map of the identity morphism. -/
lemma id_g (M : MDP.{u, v}) : (𝟙 M : M ⟶ M).g = id := rfl

/-- Pointwise evaluation of the action-space map of the identity morphism. -/
@[simp] lemma id_g_apply (M : MDP.{u, v}) (a : M.A) : (𝟙 M : M ⟶ M).g a = a := rfl

/-- Underlying state-space map of a composite morphism. -/
lemma comp_f {M₁ M₂ M₃ : MDP.{u, v}} (m₁ : M₁ ⟶ M₂) (m₂ : M₂ ⟶ M₃) :
    (m₁ ≫ m₂).f = m₂.f ∘ m₁.f := rfl

/-- Pointwise evaluation of the state-space map of a composite morphism. -/
@[simp] lemma comp_f_apply {M₁ M₂ M₃ : MDP.{u, v}} (m₁ : M₁ ⟶ M₂) (m₂ : M₂ ⟶ M₃) (s : M₁.S) :
    (m₁ ≫ m₂).f s = m₂.f (m₁.f s) := rfl

/-- Underlying action-space map of a composite morphism. -/
lemma comp_g {M₁ M₂ M₃ : MDP.{u, v}} (m₁ : M₁ ⟶ M₂) (m₂ : M₂ ⟶ M₃) :
    (m₁ ≫ m₂).g = m₂.g ∘ m₁.g := rfl

/-- Pointwise evaluation of the action-space map of a composite morphism. -/
@[simp] lemma comp_g_apply {M₁ M₂ M₃ : MDP.{u, v}} (m₁ : M₁ ⟶ M₂) (m₂ : M₂ ⟶ M₃) (a : M₁.A) :
    (m₁ ≫ m₂).g a = m₂.g (m₁.g a) := rfl

/-- Pointwise action-state compatibility of a morphism. -/
@[simp] lemma compat_ψ_apply {M₁ M₂ : MDP.{u, v}} (m : M₁ ⟶ M₂) (a : M₁.A) :
    M₂.ψ (m.g a) = m.f (M₁.ψ a) :=
  congr_fun m.compat_ψ a

/-- Pointwise reward compatibility of a morphism. -/
@[simp] lemma compat_R_apply {M₁ M₂ : MDP.{u, v}} (m : M₁ ⟶ M₂) (a : M₁.A) :
    M₂.R (m.g a) = M₁.R a :=
  (congr_fun m.compat_R a).symm

/-- An isomorphism in `MDP` induces a bijection on state spaces. -/
theorem bijective_f_of_isIso {M₁ M₂ : MDP.{u, v}} (m : M₁ ⟶ M₂) [IsIso m] :
    Function.Bijective m.f := by
  refine ⟨fun x y h ↦ ?_, fun y ↦ ⟨(inv m).f y, ?_⟩⟩
  · have hcomp := congrArg (fun k : M₁ ⟶ M₁ ↦ k.f) (IsIso.hom_inv_id m)
    have hx := congr_fun hcomp x
    have hy := congr_fun hcomp y
    simp only [comp_f_apply, id_f_apply] at hx hy
    rw [← hx, ← hy, h]
  · exact congr_fun (congrArg (fun k : M₂ ⟶ M₂ ↦ k.f) (IsIso.inv_hom_id m)) y

/-- An isomorphism in `MDP` induces a bijection on action spaces. -/
theorem bijective_g_of_isIso {M₁ M₂ : MDP.{u, v}} (m : M₁ ⟶ M₂) [IsIso m] :
    Function.Bijective m.g := by
  refine ⟨fun x y h ↦ ?_, fun y ↦ ⟨(inv m).g y, ?_⟩⟩
  · have hcomp := congrArg (fun k : M₁ ⟶ M₁ ↦ k.g) (IsIso.hom_inv_id m)
    have hx := congr_fun hcomp x
    have hy := congr_fun hcomp y
    simp only [comp_g_apply, id_g_apply] at hx hy
    rw [← hx, ← hy, h]
  · exact congr_fun (congrArg (fun k : M₂ ⟶ M₂ ↦ k.g) (IsIso.inv_hom_id m)) y

end MDP

section TerminalObject

/-- One-point MDP $\mathsf{pt}(c)$ with singleton state and action spaces and constant reward
$c \in \mathbb{R}$. -/
@[expose] noncomputable def ptMDP (c : ℝ) : MDP.{u, v} where
  S := PUnit
  measS := ⊤
  A := PUnit
  ψ := fun _ ↦ PUnit.unit
  T := fun _ ↦ ⟨Measure.dirac PUnit.unit, Measure.dirac.isProbabilityMeasure⟩
  R := fun _ ↦ c

/-- For any constant reward $c$, the one-point MDP $\mathsf{pt}(c)$ is **not** terminal in
$\mathsf{MDP}$: any MDP with an action of reward $c + 1$ has no morphism to $\mathsf{pt}(c)$. -/
theorem ptMDP_not_isTerminal (c : ℝ) :
    ¬ Nonempty (Limits.IsTerminal (ptMDP.{u, v} c)) := by
  rintro ⟨ht⟩
  let M : MDP.{u, v} :=
    { S := PUnit
      measS := ⊤
      A := PUnit
      ψ := fun _ ↦ PUnit.unit
      T := fun _ ↦ ⟨Measure.dirac PUnit.unit, Measure.dirac.isProbabilityMeasure⟩
      R := fun _ ↦ c + 1 }
  let m : M ⟶ ptMDP.{u, v} c := ht.from M
  have hR := MDP.compat_R_apply m PUnit.unit
  have hval : (ptMDP.{u, v} c).R (m.g PUnit.unit) = c := rfl
  have hM : M.R PUnit.unit = c + 1 := rfl
  linarith

/-- Among MDPs whose reward function is constant equal to $c$, there is a unique morphism to
$\mathsf{pt}(c)$. -/
@[instance_reducible]
def ptMDP_unique_of_const_reward (c : ℝ) (M : MDP.{u, v}) (hR : ∀ a, M.R a = c) :
    Unique (M ⟶ ptMDP.{u, v} c) where
  default :=
    { f := fun _ ↦ PUnit.unit
      g := fun _ ↦ PUnit.unit
      measurable_f := measurable_const
      compat_ψ := rfl
      compat_T := fun a ↦ probMeasure_dirac_eq_map_const (M.T a) PUnit.unit
      compat_R := funext fun a ↦ hR a }
  uniq m := by
    ext x <;> rfl

/-- The genuine terminal object in $\mathsf{MDP}$: one state $S = \{*\}$ and action space
$\mathbb{R}$ (lifted to universe $v$) with reward $R(r) = r$. -/
@[expose] noncomputable def terminalMDP : MDP.{u, v} where
  S := PUnit
  measS := ⊤
  A := ULift.{v} ℝ
  ψ := fun _ ↦ PUnit.unit
  T := fun _ ↦ ⟨Measure.dirac PUnit.unit, Measure.dirac.isProbabilityMeasure⟩
  R := ULift.down

/-- `terminalMDP` is a terminal object in $\mathsf{MDP}$. -/
noncomputable def isTerminal_terminalMDP : Limits.IsTerminal (terminalMDP.{u, v}) :=
  Limits.IsTerminal.ofUniqueHom
    (fun M ↦
      { f := fun _ ↦ PUnit.unit
        g := fun a ↦ ULift.up (M.R a)
        measurable_f := measurable_const
        compat_ψ := rfl
        compat_T := fun a ↦ probMeasure_dirac_eq_map_const (M.T a) PUnit.unit
        compat_R := rfl })
    fun M m ↦ by
      ext x
      · rfl
      · change m.g x = ULift.up (M.R x)
        apply ULift.ext
        exact MDP.compat_R_apply m x

end TerminalObject

section Subprocesses

/-- A morphism $m = (f, g) \colon \mathcal{M}_1 \to \mathcal{M}_2$ is a subprocess morphism if
both $f$ and $g$ are injective. -/
def IsSubprocessMor {M₁ M₂ : MDP.{u, v}} (m : M₁ ⟶ M₂) : Prop :=
  Function.Injective m.f ∧ Function.Injective m.g

/-- Definitional unfolding of `IsSubprocessMor`. -/
lemma isSubprocessMor_def {M₁ M₂ : MDP.{u, v}} (m : M₁ ⟶ M₂) :
    IsSubprocessMor m = (Function.Injective m.f ∧ Function.Injective m.g) := by
  unfold IsSubprocessMor; rfl

/-- Characterization of `IsSubprocessMor`. -/
@[simp, grind =] lemma isSubprocessMor_iff {M₁ M₂ : MDP.{u, v}} {m : M₁ ⟶ M₂} :
    IsSubprocessMor m ↔ Function.Injective m.f ∧ Function.Injective m.g := by
  unfold IsSubprocessMor; rfl

/-- Composition of subprocess morphisms is a subprocess morphism. -/
lemma IsSubprocessMor.comp {M₁ M₂ M₃ : MDP.{u, v}} {m₁ : M₁ ⟶ M₂} {m₂ : M₂ ⟶ M₃}
    (h₁ : IsSubprocessMor m₁) (h₂ : IsSubprocessMor m₂) : IsSubprocessMor (m₁ ≫ m₂) :=
  ⟨h₂.1.comp h₁.1, h₂.2.comp h₁.2⟩

/-- $\mathcal{M}_1$ is a subprocess of $\mathcal{M}_2$ if there exists a subprocess morphism
$\mathcal{M}_1 \to \mathcal{M}_2$. -/
def IsSubprocess (M₁ M₂ : MDP.{u, v}) : Prop :=
  ∃ m : M₁ ⟶ M₂, IsSubprocessMor m

/-- Definitional unfolding of `IsSubprocess`. -/
lemma isSubprocess_def (M₁ M₂ : MDP.{u, v}) :
    IsSubprocess M₁ M₂ = (∃ m : M₁ ⟶ M₂, IsSubprocessMor m) := by
  unfold IsSubprocess; rfl

/-- Characterization of `IsSubprocess`. -/
@[simp, grind =] lemma isSubprocess_iff {M₁ M₂ : MDP.{u, v}} :
    IsSubprocess M₁ M₂ ↔ ∃ m : M₁ ⟶ M₂, Function.Injective m.f ∧ Function.Injective m.g := by
  unfold IsSubprocess IsSubprocessMor; rfl

/-- A morphism $m = (f, g) \colon \mathcal{M}_1 \to \mathcal{M}_2$ is a full subprocess morphism
if it is a subprocess morphism and the action-state square is cartesian (a pullback in `Type`). -/
def IsFullSubprocessMor {M₁ M₂ : MDP.{u, v}} (m : M₁ ⟶ M₂) : Prop :=
  IsSubprocessMor m ∧
    CategoryTheory.IsPullback
      (↾(fun a : ULift.{u} M₁.A ↦ ULift.up.{u} (m.g a.down)) :
        ULift.{u} M₁.A ⟶ ULift.{u} M₂.A)
      (↾(fun a : ULift.{u} M₁.A ↦ ULift.up.{v} (M₁.ψ a.down)) :
        ULift.{u} M₁.A ⟶ ULift.{v} M₁.S)
      (↾(fun a : ULift.{u} M₂.A ↦ ULift.up.{v} (M₂.ψ a.down)) :
        ULift.{u} M₂.A ⟶ ULift.{v} M₂.S)
      (↾(fun s : ULift.{v} M₁.S ↦ ULift.up.{v} (m.f s.down)) :
        ULift.{v} M₁.S ⟶ ULift.{v} M₂.S)

/-- Elementary characterization of `IsFullSubprocessMor`: $m$ is injective on states and actions,
and every action in $\mathcal{M}_2$ at a state $f(s_1)$ lies in the image of $g$. -/
@[simp, grind =] lemma isFullSubprocessMor_iff {M₁ M₂ : MDP.{u, v}} {m : M₁ ⟶ M₂} :
    IsFullSubprocessMor m ↔
      (Function.Injective m.f ∧ Function.Injective m.g) ∧
        ∀ (a₂ : M₂.A) (s₁ : M₁.S), M₂.ψ a₂ = m.f s₁ → ∃ a₁ : M₁.A, m.g a₁ = a₂ := by
  unfold IsFullSubprocessMor IsSubprocessMor
  rw [Limits.Types.isPullback_iff]
  constructor
  · rintro ⟨hm, _, _, hsurj⟩
    refine ⟨hm, fun a₂ s₁ h ↦ ?_⟩
    obtain ⟨⟨a₁⟩, ha₁, _⟩ := hsurj (ULift.up a₂) (ULift.up s₁) (congrArg ULift.up h)
    exact ⟨a₁, congrArg ULift.down ha₁⟩
  · rintro ⟨hm, hsurj⟩
    refine ⟨hm, ?_, ?_, ?_⟩
    · ext ⟨a⟩
      exact MDP.compat_ψ_apply m a
    · rintro ⟨a₁⟩ ⟨b₁⟩ ⟨hg, _⟩
      exact congrArg ULift.up (hm.2 (congrArg ULift.down hg))
    · rintro ⟨a₂⟩ ⟨s₁⟩ h
      obtain ⟨a₁, ha₁⟩ := hsurj a₂ s₁ (congrArg ULift.down h)
      refine ⟨ULift.up a₁, congrArg ULift.up ha₁, congrArg ULift.up ?_⟩
      apply hm.1
      rw [← MDP.compat_ψ_apply m a₁, ha₁]
      exact congrArg ULift.down h

/-- Composition of full subprocess morphisms is a full subprocess morphism. -/
lemma IsFullSubprocessMor.comp {M₁ M₂ M₃ : MDP.{u, v}} {m₁ : M₁ ⟶ M₂} {m₂ : M₂ ⟶ M₃}
    (h₁ : IsFullSubprocessMor m₁) (h₂ : IsFullSubprocessMor m₂) :
    IsFullSubprocessMor (m₁ ≫ m₂) := by
  rw [isFullSubprocessMor_iff] at h₁ h₂ ⊢
  refine ⟨⟨h₂.1.1.comp h₁.1.1, h₂.1.2.comp h₁.1.2⟩, fun a₃ s₁ h ↦ ?_⟩
  rw [MDP.comp_f_apply] at h
  obtain ⟨a₂, ha₂⟩ := h₂.2 a₃ (m₁.f s₁) h
  have hψ₂ : M₂.ψ a₂ = m₁.f s₁ := h₂.1.1 (by rw [← MDP.compat_ψ_apply m₂ a₂, ha₂, h])
  obtain ⟨a₁, ha₁⟩ := h₁.2 a₂ s₁ hψ₂
  exact ⟨a₁, by rw [MDP.comp_g_apply, ha₁, ha₂]⟩

/-- $\mathcal{M}_1$ is a full subprocess of $\mathcal{M}_2$ if there exists a full subprocess
morphism $\mathcal{M}_1 \to \mathcal{M}_2$. -/
def IsFullSubprocess (M₁ M₂ : MDP.{u, v}) : Prop :=
  ∃ m : M₁ ⟶ M₂, IsFullSubprocessMor m

/-- Definitional unfolding of `IsFullSubprocess`. -/
lemma isFullSubprocess_def (M₁ M₂ : MDP.{u, v}) :
    IsFullSubprocess M₁ M₂ = (∃ m : M₁ ⟶ M₂, IsFullSubprocessMor m) := by
  unfold IsFullSubprocess; rfl

/-- For any full subprocess morphism $m \colon \mathcal{M}_1 \to \mathcal{M}_2$, any action
$a_2 \in A_2$ available at $f(s_1)$ assigns zero measure to every measurable set disjoint from
the range of $f$ (so transitions stay inside $S_1$). -/
theorem subprocess_measure_disjoint_range_eq_zero {M₁ M₂ : MDP.{u, v}} {m : M₁ ⟶ M₂}
    (hm : IsFullSubprocessMor m) {s₁ : M₁.S} {a₂ : M₂.A} (hψ : M₂.ψ a₂ = m.f s₁)
    {E : Set M₂.S} (hE : MeasurableSet E) (hdisj : Disjoint E (Set.range m.f)) :
    (M₂.T a₂ : Measure M₂.S) E = 0 := by
  obtain ⟨a₁, rfl⟩ := (isFullSubprocessMor_iff.mp hm).2 a₂ s₁ hψ
  rw [m.compat_T a₁, ProbabilityMeasure.toMeasure_map, Measure.map_apply m.measurable_f hE]
  have hpre : m.f ⁻¹' E = ∅ := by
    ext x
    simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
    intro hx
    exact hdisj.le_bot ⟨hx, x, rfl⟩
  rw [hpre, measure_empty]

end Subprocesses

section CanonicalSubprocess

/-- Canonical action set $A_1 = \psi_2^{-1}(S_1) \cap T_2^{-1}(f_\star(\mathcal{P}_{S_1}))$
on a state subset $S_1 \subseteq S_2$ of $\mathcal{M}_2$. -/
@[expose] def canonicalSubprocessAction (M₂ : MDP.{u, v}) (S₁ : Set M₂.S) : Set M₂.A :=
  { a | M₂.ψ a ∈ S₁ ∧ ∃ μ : ProbabilityMeasure S₁, μ.map Subtype.val = M₂.T a }

/-- Membership characterization for `canonicalSubprocessAction`. -/
@[simp, grind =] lemma mem_canonicalSubprocessAction_iff {M₂ : MDP.{u, v}} {S₁ : Set M₂.S}
    {a : M₂.A} :
    a ∈ canonicalSubprocessAction M₂ S₁ ↔
      M₂.ψ a ∈ S₁ ∧ ∃ μ : ProbabilityMeasure S₁, μ.map Subtype.val = M₂.T a :=
  Iff.rfl

/-- The canonical maximal subprocess $\mathcal{M}_1$ of $\mathcal{M}_2$ with state space
$S_1 \subseteq S_2$ (equipped with the subspace $\sigma$-algebra). -/
@[expose] noncomputable def canonicalSubprocess (M₂ : MDP.{u, v}) (S₁ : Set M₂.S) :
    MDP.{u, v} where
  S := S₁
  measS := Subtype.instMeasurableSpace
  A := canonicalSubprocessAction M₂ S₁
  ψ a := ⟨M₂.ψ a.1, a.2.1⟩
  T a := Classical.choose a.2.2
  R a := M₂.R a.1

/-- Canonical inclusion morphism $\mathcal{M}_1 \to \mathcal{M}_2$. -/
noncomputable def canonicalSubprocessMor (M₂ : MDP.{u, v}) (S₁ : Set M₂.S) :
    canonicalSubprocess M₂ S₁ ⟶ M₂ where
  f := Subtype.val
  g := Subtype.val
  measurable_f := measurable_subtype_coe
  compat_ψ := rfl
  compat_T a := (Classical.choose_spec a.2.2).symm
  compat_R := rfl

@[simp] lemma canonicalSubprocessMor_f (M₂ : MDP.{u, v}) (S₁ : Set M₂.S) (s : S₁) :
    (canonicalSubprocessMor M₂ S₁).f s = s.1 := by
  unfold canonicalSubprocessMor; rfl

@[simp] lemma canonicalSubprocessMor_g (M₂ : MDP.{u, v}) (S₁ : Set M₂.S)
    (a : canonicalSubprocessAction M₂ S₁) :
    (canonicalSubprocessMor M₂ S₁).g a = a.1 := by
  unfold canonicalSubprocessMor; rfl

/-- The canonical inclusion $\mathcal{M}_1 \to \mathcal{M}_2$ is a subprocess morphism. -/
theorem isSubprocessMor_canonicalSubprocessMor (M₂ : MDP.{u, v}) (S₁ : Set M₂.S) :
    IsSubprocessMor (canonicalSubprocessMor M₂ S₁) :=
  ⟨Subtype.val_injective, Subtype.val_injective⟩

/-- Any morphism $m' \colon \mathcal{M}_1' \to \mathcal{M}_2$ whose state map takes values in
$S_1 \subseteq S_2$ factors uniquely through the canonical subprocess $\mathcal{M}_1 \to
\mathcal{M}_2$. -/
theorem canonicalSubprocess_unique_factor {M₂ : MDP.{u, v}} (S₁ : Set M₂.S)
    {M₁' : MDP.{u, v}} (m' : M₁' ⟶ M₂) (hm' : ∀ s : M₁'.S, m'.f s ∈ S₁) :
    ∃! h : M₁' ⟶ canonicalSubprocess M₂ S₁, h ≫ canonicalSubprocessMor M₂ S₁ = m' := by
  let hf : M₁'.S → S₁ := fun s ↦ ⟨m'.f s, hm' s⟩
  have hmeas_f : Measurable hf := m'.measurable_f.subtype_mk
  have hg_mem : ∀ a : M₁'.A, m'.g a ∈ canonicalSubprocessAction M₂ S₁ := fun a ↦ by
    refine ⟨?_, (M₁'.T a).map hf, ?_⟩
    · rw [MDP.compat_ψ_apply]
      exact hm' (M₁'.ψ a)
    · rw [probabilityMeasure_map_comp _ hmeas_f measurable_subtype_coe]
      exact (m'.compat_T a).symm
  let h : M₁' ⟶ canonicalSubprocess M₂ S₁ :=
    { f := hf
      g := fun a ↦ ⟨m'.g a, hg_mem a⟩
      measurable_f := hmeas_f
      compat_ψ := funext fun a ↦ Subtype.ext (MDP.compat_ψ_apply m' a)
      compat_T := fun a ↦ by
        apply probabilityMeasure_map_subtypeVal_injective S₁
        have hspec : M₂.T (m'.g a) =
            ((canonicalSubprocess M₂ S₁).T ⟨m'.g a, hg_mem a⟩).map Subtype.val :=
          (canonicalSubprocessMor M₂ S₁).compat_T ⟨m'.g a, hg_mem a⟩
        have hcomp : ((M₁'.T a).map hf).map Subtype.val = M₂.T (m'.g a) := by
          rw [probabilityMeasure_map_comp _ hmeas_f measurable_subtype_coe]
          exact (m'.compat_T a).symm
        exact hspec.symm.trans hcomp.symm
      compat_R := m'.compat_R }
  refine ⟨h, ?_, fun k hk ↦ ?_⟩
  · ext x <;> simp [canonicalSubprocessMor, h, hf]
  · ext x
    · exact Subtype.ext (congr_fun (congrArg MDP.Hom.f hk) x)
    · exact Subtype.ext (congr_fun (congrArg MDP.Hom.g hk) x)

/-- If in addition $m' \colon \mathcal{M}_1' \to \mathcal{M}_2$ is a subprocess morphism with
state values in $S_1$, its unique factorization through `canonicalSubprocess M₂ S₁` is also a
subprocess morphism. -/
theorem canonicalSubprocess_unique_factor_subprocess {M₂ : MDP.{u, v}} (S₁ : Set M₂.S)
    {M₁' : MDP.{u, v}} (m' : M₁' ⟶ M₂) (hsub : IsSubprocessMor m')
    (hm' : ∀ s : M₁'.S, m'.f s ∈ S₁) :
    ∃! h : M₁' ⟶ canonicalSubprocess M₂ S₁,
      h ≫ canonicalSubprocessMor M₂ S₁ = m' ∧ IsSubprocessMor h := by
  obtain ⟨h, hh, huniq⟩ := canonicalSubprocess_unique_factor S₁ m' hm'
  refine ⟨h, ⟨hh, ?_⟩, fun k ⟨hk, _⟩ ↦ huniq k hk⟩
  refine ⟨fun s₁ s₂ hs ↦ hsub.1 ?_, fun a₁ a₂ ha ↦ hsub.2 ?_⟩
  · have h1 := congr_fun (congrArg MDP.Hom.f hh) s₁
    have h2 := congr_fun (congrArg MDP.Hom.f hh) s₂
    rw [← h1, ← h2]
    exact congrArg (canonicalSubprocessMor M₂ S₁).f hs
  · have h1 := congr_fun (congrArg MDP.Hom.g hh) a₁
    have h2 := congr_fun (congrArg MDP.Hom.g hh) a₂
    rw [← h1, ← h2]
    exact congrArg (canonicalSubprocessMor M₂ S₁).g ha

end CanonicalSubprocess

end Papers.arxiv_2408_13376
