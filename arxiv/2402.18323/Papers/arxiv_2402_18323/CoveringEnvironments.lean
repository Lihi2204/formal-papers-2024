module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vadim K. Weinstein and Steven M. LaValle, "Equivalent Environments and Covering Spaces for Robots",
arXiv:2402.18323 (v1), https://arxiv.org/abs/2402.18323. Original paper copyright (c) 2024 Vadim K.
Weinstein and Steven M. LaValle, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2402.18323/README.md. -/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Covering.AddCircle
public import Mathlib.Topology.Covering.Basic
public import Mathlib.Topology.IsLocalHomeomorph
public import Papers.arxiv_2402_18323.HistoryEquivalence

import Mathlib.Topology.Homotopy.Lifting

/-!
# Homomorphisms, Covering Maps, and Strong Indistinguishability of Environments

Formalizes environment homomorphisms (`def:Homomorphism`, `thm:Homomorphism`), reachability and
pointed covering maps (`ssec:Covering`), an erratum counterexample `(0, 2) → ℝ / ℤ` failing path
lifting, unique lifting and `thm:Lift` (`lemma:Unique`, omitting redundant reachability),
`thm:CoveringEquiv`, and strong indistinguishability (`ssec:Strongly`) under standard Lean axioms
(`main.tex` L1541–1790, `arXiv:2402.18323v1`). See `FigureEightObstruction.lean` for
`ex:ApplicationToTop` (`csr5.png`).

## Formalization notes

- `ssec:Covering` (`main.tex` L1623–1624) defines a covering map as a surjective local
  homeomorphism; `erratumCoverMap` witnesses that `(0, 2) → ℝ / ℤ` is a surjective local
  homeomorphism yet fails path lifting and `IsCoveringMap`.
- `thm:CoveringEquiv` Case (A) (`main.tex` L1729) writes $h \circ f = h' \circ f$ for
  $h \circ f = h' \circ f'$, and Case (B) (`main.tex` L1749) writes $f \circ p'$ for
  $f' \circ p'$; both theorems formalize the corrected compositions.
- `lemma:Unique` and `thm:Lift` omit `IsFullyReachable` as redundant.
-/

public section

open Filter Set Topology
open scoped NNReal Topology unitInterval

namespace Papers.arxiv_2402_18323

universe u𝒰 uY u₁ u₂ u₃

/-! ### Environment homomorphisms (`def:Homomorphism`, `thm:Homomorphism`) -/

section Homomorphisms
variable {𝒰 : Type u𝒰} {Y : Type uY} [TopologicalSpace 𝒰] [ControlSpace 𝒰] [MeasurableSpace Y]

/-- Environment homomorphism $f : E' \to E$ (`def:Homomorphism`). -/
structure EnvHomomorphism (E' : Environment.{u₁} 𝒰 Y) (E : Environment.{u₂} 𝒰 Y) where
  /-- Underlying state map. -/ toFun : E'.X → E.X
  /-- Continuity of `toFun`. -/ continuous_toFun : Continuous toFun
  /-- Preserves initial state `(HOM1)`. -/ map_init : toFun E'.x₀ = E.x₀
  /-- Commutes with path action `(HOM2)`. -/ map_act : ∀ u : 𝒰, toFun (E'.p u) = E.p u
  /-- Preserves sensor values `(HOM3)`. -/ map_sensor : ∀ x' : E'.X, E'.h x' = E.h (toFun x')

namespace EnvHomomorphism
instance {E' : Environment.{u₁} 𝒰 Y} {E : Environment.{u₂} 𝒰 Y} :
    CoeFun (EnvHomomorphism E' E) (fun _ ↦ E'.X → E.X) where coe := toFun

@[ext] theorem ext {E' : Environment.{u₁} 𝒰 Y} {E : Environment.{u₂} 𝒰 Y}
    {f₁ f₂ : EnvHomomorphism E' E} (h : ∀ x', f₁ x' = f₂ x') : f₁ = f₂ := by
  rcases f₁ with ⟨g₁, _⟩; rcases f₂ with ⟨g₂, _⟩; cases (funext h : g₁ = g₂); rfl

/-- Identity environment homomorphism. -/
def id (E : Environment.{u₁} 𝒰 Y) : EnvHomomorphism E E :=
  ⟨_root_.id, continuous_id, rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩
@[simp] theorem id_apply (E : Environment.{u₁} 𝒰 Y) (x : E.X) : id E x = x := by rfl

/-- Composition of environment homomorphisms. -/
def comp {E'' : Environment.{u₃} 𝒰 Y} {E' : Environment.{u₂} 𝒰 Y} {E : Environment.{u₁} 𝒰 Y}
    (g : EnvHomomorphism E' E) (f : EnvHomomorphism E'' E') : EnvHomomorphism E'' E :=
  ⟨g ∘ f, g.continuous_toFun.comp f.continuous_toFun, by simp [f.map_init, g.map_init],
    fun u ↦ by simp [f.map_act, g.map_act], fun x ↦ by simp [f.map_sensor, g.map_sensor]⟩
@[simp] theorem comp_apply {E'' : Environment.{u₃} 𝒰 Y} {E' : Environment.{u₂} 𝒰 Y}
    {E : Environment.{u₁} 𝒰 Y} (g : EnvHomomorphism E' E) (f : EnvHomomorphism E'' E')
    (x : E''.X) : g.comp f x = g (f x) := by rfl

/-- Existence of $f : E' \to E$ implies $E \equiv E'$ (`thm:Homomorphism`). -/
theorem histEquiv {E' : Environment.{u₁} 𝒰 Y} {E : Environment.{u₂} 𝒰 Y}
    (f : EnvHomomorphism E' E) : HistEquiv E E' :=
  (histEquiv_iff_sensor_comp_eq E E').2 <| funext fun u ↦ by simp [f.map_sensor, f.map_act]

/-- Existence of $f : E' \to E$ implies $E \equiv^{\mathcal{I}} E'$ (`thm:Homomorphism`). -/
theorem iEquiv {E' : Environment.{u₁} 𝒰 Y} {E : Environment.{u₂} 𝒰 Y}
    (f : EnvHomomorphism E' E) : IEquiv E E' := (equivEquiv E E').2 f.histEquiv
end EnvHomomorphism

/-- Equivariant homomorphism $f : E' \to E$ between full environments (`def:Homomorphism`). -/
structure FullEnvHomomorphism (E' : FullEnvironment.{u₁} 𝒰 Y)
    (E : FullEnvironment.{u₂} 𝒰 Y) where
  /-- Underlying state map. -/ toFun : E'.X → E.X
  /-- Continuity of `toFun`. -/ continuous_toFun : Continuous toFun
  /-- Preserves initial state `(HOM1)`. -/ map_init : toFun E'.x₀ = E.x₀
  /-- Full equivariance `(HOM2)'`. -/
  map_act : ∀ (u : 𝒰) (x' : E'.X), toFun (E'.p u x') = E.p u (toFun x')
  /-- Preserves sensor values `(HOM3)`. -/ map_sensor : ∀ x' : E'.X, E'.h x' = E.h (toFun x')

namespace FullEnvHomomorphism
instance {E' : FullEnvironment.{u₁} 𝒰 Y} {E : FullEnvironment.{u₂} 𝒰 Y} :
    CoeFun (FullEnvHomomorphism E' E) (fun _ ↦ E'.X → E.X) where coe := toFun

@[ext] theorem ext {E' : FullEnvironment.{u₁} 𝒰 Y} {E : FullEnvironment.{u₂} 𝒰 Y}
    {f₁ f₂ : FullEnvHomomorphism E' E} (h : ∀ x', f₁ x' = f₂ x') : f₁ = f₂ := by
  rcases f₁ with ⟨g₁, _⟩; rcases f₂ with ⟨g₂, _⟩; cases (funext h : g₁ = g₂); rfl

/-- Restrict a full-environment homomorphism to initialized environments. -/
def toEnvHomomorphism {E' : FullEnvironment.{u₁} 𝒰 Y} {E : FullEnvironment.{u₂} 𝒰 Y}
    (f : FullEnvHomomorphism E' E) : EnvHomomorphism E'.toEnvironment E.toEnvironment :=
  ⟨f, f.continuous_toFun, f.map_init,
    fun u ↦ by simp [FullEnvironment.toEnvironment_p_apply, f.map_act, f.map_init]; rfl,
    f.map_sensor⟩
@[simp] theorem toEnvHomomorphism_apply {E' : FullEnvironment.{u₁} 𝒰 Y}
    {E : FullEnvironment.{u₂} 𝒰 Y} (f : FullEnvHomomorphism E' E) (x' : E'.X) :
    f.toEnvHomomorphism x' = f x' := by rfl

/-- Full-environment homomorphisms induce historical equivalence (`thm:Homomorphism`). -/
theorem histEquiv {E' : FullEnvironment.{u₁} 𝒰 Y} {E : FullEnvironment.{u₂} 𝒰 Y}
    (f : FullEnvHomomorphism E' E) : HistEquiv E.toEnvironment E'.toEnvironment :=
  f.toEnvHomomorphism.histEquiv

/-- Full-environment homomorphisms induce $\mathcal{I}$-equivalence (`thm:Homomorphism`). -/
theorem iEquiv {E' : FullEnvironment.{u₁} 𝒰 Y} {E : FullEnvironment.{u₂} 𝒰 Y}
    (f : FullEnvHomomorphism E' E) : IEquiv E.toEnvironment E'.toEnvironment :=
  f.toEnvHomomorphism.iEquiv
end FullEnvHomomorphism
end Homomorphisms

/-! ### Reachability, pointed covering maps, and source erratum (`ssec:Covering`) -/

section ReachabilityAndCovering
variable {𝒰 : Type u𝒰} {Y : Type uY} [TopologicalSpace 𝒰] [ControlSpace 𝒰] [MeasurableSpace Y]

/-- Subset reachability in environment $E$ (`ssec:Covering`). -/
def Environment.IsReachable (E : Environment.{u₁} 𝒰 Y) (A : Set E.X) : Prop :=
  ∀ a ∈ A, ∃ u : 𝒰, E.p u = a
theorem Environment.isReachable_def (E : Environment.{u₁} 𝒰 Y) (A : Set E.X) :
    E.IsReachable A ↔ ∀ a ∈ A, ∃ u : 𝒰, E.p u = a := Iff.rfl

/-- Full reachability of an environment (`ssec:Covering`). -/
def Environment.IsFullyReachable (E : Environment.{u₁} 𝒰 Y) : Prop := E.IsReachable Set.univ
theorem Environment.isFullyReachable_iff (E : Environment.{u₁} 𝒰 Y) :
    E.IsFullyReachable ↔ ∀ x : E.X, ∃ u : 𝒰, E.p u = x := by
  simp [Environment.IsFullyReachable, Environment.IsReachable]

/-- Pointed covering map $f : (X', x'_0) \to (X, x_0)$ using Mathlib's `IsCoveringMap`. -/
def IsPointedCoveringMap {X' : Type u₁} {X : Type u₂} [TopologicalSpace X'] [TopologicalSpace X]
    (f : X' → X) (x'₀ : X') (x₀ : X) : Prop := IsCoveringMap f ∧ f x'₀ = x₀
theorem isPointedCoveringMap_iff {X' : Type u₁} {X : Type u₂} [TopologicalSpace X']
    [TopologicalSpace X] (f : X' → X) (x'₀ : X') (x₀ : X) :
    IsPointedCoveringMap f x'₀ x₀ ↔ IsCoveringMap f ∧ f x'₀ = x₀ := Iff.rfl
theorem IsPointedCoveringMap.mk {X' : Type u₁} {X : Type u₂} [TopologicalSpace X']
    [TopologicalSpace X] {f : X' → X} {x'₀ : X'} {x₀ : X}
    (hcov : IsCoveringMap f) (h0 : f x'₀ = x₀) : IsPointedCoveringMap f x'₀ x₀ := ⟨hcov, h0⟩
theorem IsPointedCoveringMap.isCoveringMap {X' : Type u₁} {X : Type u₂} [TopologicalSpace X']
    [TopologicalSpace X] {f : X' → X} {x'₀ : X'} {x₀ : X}
    (hf : IsPointedCoveringMap f x'₀ x₀) : IsCoveringMap f := hf.1
theorem IsPointedCoveringMap.map_init {X' : Type u₁} {X : Type u₂} [TopologicalSpace X']
    [TopologicalSpace X] {f : X' → X} {x'₀ : X'} {x₀ : X}
    (hf : IsPointedCoveringMap f x'₀ x₀) : f x'₀ = x₀ := hf.2

/-- Erratum witness `(0, 2) → ℝ / ℤ` showing a surjective local homeomorphism need not lift paths
or be a covering map (`main.tex` L1623–1624). -/
def erratumCoverMap (x : Set.Ioo (0 : ℝ) 2) : AddCircle (1 : ℝ) := (x.1 : AddCircle (1 : ℝ))
@[simp] theorem erratumCoverMap_apply (x : Set.Ioo (0 : ℝ) 2) :
    erratumCoverMap x = (x.1 : AddCircle (1 : ℝ)) := by rfl

theorem erratumCoverMap_surjective : Function.Surjective erratumCoverMap := by
  intro z; let t := AddCircle.equivIco (1 : ℝ) 0 z
  rcases eq_or_lt_of_le t.2.1 with h0 | hpos
  · refine ⟨⟨1, by norm_num, by norm_num⟩, ?_⟩
    have hz : z = (0 : AddCircle (1 : ℝ)) := by
      rw [← (AddCircle.equivIco (1 : ℝ) 0).symm_apply_apply z]
      change ((t : ℝ) : AddCircle (1 : ℝ)) = 0; rw [← h0, QuotientAddGroup.mk_zero]
    rw [hz, erratumCoverMap_apply]; exact AddCircle.coe_period (1 : ℝ)
  · exact ⟨⟨t, hpos, lt_trans (by simpa using t.2.2) (by norm_num)⟩, by simp [erratumCoverMap, t]⟩

theorem erratumCoverMap_isLocalHomeomorph : IsLocalHomeomorph erratumCoverMap :=
  (AddCircle.isCoveringMap_coe (1 : ℝ)).isLocalHomeomorph.comp
    isOpen_Ioo.isOpenEmbedding_subtypeVal.isLocalHomeomorph

theorem erratumCoverMap_no_path_lift :
    ∃ γ : Path (0 : AddCircle (1 : ℝ)) 0, ¬ ∃ Γ : C(I, Set.Ioo (0 : ℝ) 2),
      Γ 0 = ⟨1, by norm_num, by norm_num⟩ ∧ erratumCoverMap ∘ Γ = γ := by
  let γ : Path (0 : AddCircle (1 : ℝ)) 0 :=
    ⟨⟨fun s ↦ ((s : ℝ) : AddCircle (1 : ℝ)), continuous_quotient_mk'.comp continuous_subtype_val⟩,
      by simp, by simp⟩
  refine ⟨γ, ?_⟩; rintro ⟨Γ, hΓ0, hcomp⟩
  let g₁ : C(I, ℝ) := ⟨fun s ↦ (Γ s).1, continuous_subtype_val.comp Γ.continuous⟩
  let g₂ : C(I, ℝ) := ⟨fun s ↦ 1 + (s : ℝ), continuous_const.add continuous_subtype_val⟩
  have hco : (((↑) : ℝ → AddCircle (1 : ℝ)) ∘ g₁) = (((↑) : ℝ → AddCircle (1 : ℝ)) ∘ g₂) := by
    ext s; exact (congrFun hcomp s).trans (by
      change γ s = ((1 + (s : ℝ) : ℝ) : AddCircle (1 : ℝ))
      rw [QuotientAddGroup.mk_add, AddCircle.coe_period, zero_add]; rfl)
  have heq : ⇑g₁ = ⇑g₂ := (AddCircle.isCoveringMap_coe (1 : ℝ)).eq_of_comp_eq
    g₁.continuous g₂.continuous hco 0 (by simp [g₁, g₂, hΓ0])
  have hlt : g₁ 1 < 2 := (Γ 1).2.2
  have h2 : g₂ 1 = 2 := by simp [g₂]; norm_num
  linarith [congrFun heq 1]

theorem erratumCoverMap_not_isCoveringMap : ¬ IsCoveringMap erratumCoverMap := by
  intro hcov; obtain ⟨γ, hno⟩ := erratumCoverMap_no_path_lift
  obtain ⟨Γ, hcomp, hΓ0⟩ := hcov.exists_path_lifts γ (e := ⟨1, by norm_num, by norm_num⟩) (by
    change γ 0 = erratumCoverMap ⟨1, by norm_num, by norm_num⟩
    rw [γ.source, erratumCoverMap_apply]; exact (AddCircle.coe_period (1 : ℝ)).symm)
  exact hno ⟨Γ, hΓ0, hcomp⟩
end ReachabilityAndCovering

/-! ### Unique lifting and `thm:Lift` (`lemma:Unique`, `thm:Lift`) -/

section UniqueAndLift
variable {𝒰 : Type u𝒰} {Y : Type uY} [TopologicalSpace 𝒰] [ControlSpace 𝒰]
  [LocallyPathConnectedSpace 𝒰] [MeasurableSpace Y]

/-- Unique lifting of an initialized path action (`lemma:Unique`, omitting reachability). -/
theorem existsUnique_lift_initPathAction (E : Environment.{u₁} 𝒰 Y) {X' : Type u₂}
    [TopologicalSpace X'] (x'₀ : X') (f : X' → E.X) (hf : IsPointedCoveringMap f x'₀ E.x₀) :
    ∃! p' : InitPathAction 𝒰 X' x'₀, ∀ u : 𝒰, f (p' u) = E.p u := by
  let _ : SimplyConnectedSpace 𝒰 := ControlSpace.simplyConnectedSpace
  obtain ⟨F, ⟨hF0, hFcomp⟩, hFuniq⟩ := hf.1.existsUnique_continuousMap_lifts
    ⟨E.p, E.p.continuous_toFun⟩ ControlSpace.empty x'₀ (hf.2.trans E.p.apply_empty.symm)
  refine ⟨⟨F, F.continuous, hF0⟩, fun u ↦ congrFun hFcomp u, fun q hq ↦ ?_⟩
  ext u; exact congrFun (congrArg DFunLike.coe
    (hFuniq ⟨q, q.continuous_toFun⟩ ⟨q.apply_empty, funext hq⟩)) u

/-- Unique lifting of the full sensorimotor structure `(h, p)` (`lemma:Unique`). -/
theorem existsUnique_lift_sensorimotor (E : Environment.{u₁} 𝒰 Y) {X' : Type u₂}
    [TopologicalSpace X'] [MeasurableSpace X'] [BorelSpace X'] (x'₀ : X')
    (f : X' → E.X) (hf : IsPointedCoveringMap f x'₀ E.x₀) :
    ∃! S : SensorimotorStructure 𝒰 X' Y x'₀, S.h = E.h ∘ f ∧ ∀ u : 𝒰, f (S.p u) = E.p u := by
  obtain ⟨p', hp', hp'_uniq⟩ := existsUnique_lift_initPathAction E x'₀ f hf
  refine ⟨⟨E.h ∘ f, E.measurable_h.comp hf.1.continuous.measurable, p'⟩, ⟨rfl, hp'⟩, ?_⟩
  rintro ⟨h', hh', q'⟩ ⟨rfl, hq'⟩; rw [hp'_uniq q' hq']

/-- Canonical lifted initialized path action (`lemma:Unique`). -/
noncomputable def liftInitPathAction (E : Environment.{u₁} 𝒰 Y) {X' : Type u₂}
    [TopologicalSpace X'] (x'₀ : X') (f : X' → E.X) (hf : IsPointedCoveringMap f x'₀ E.x₀) :
    InitPathAction 𝒰 X' x'₀ := (existsUnique_lift_initPathAction E x'₀ f hf).choose

theorem liftInitPathAction_comp (E : Environment.{u₁} 𝒰 Y) {X' : Type u₂} [TopologicalSpace X']
    (x'₀ : X') (f : X' → E.X) (hf : IsPointedCoveringMap f x'₀ E.x₀) (u : 𝒰) :
    f (liftInitPathAction E x'₀ f hf u) = E.p u :=
  (existsUnique_lift_initPathAction E x'₀ f hf).choose_spec.1 u

theorem liftInitPathAction_unique (E : Environment.{u₁} 𝒰 Y) {X' : Type u₂} [TopologicalSpace X']
    (x'₀ : X') (f : X' → E.X) (hf : IsPointedCoveringMap f x'₀ E.x₀)
    (q : InitPathAction 𝒰 X' x'₀) (hq : ∀ u : 𝒰, f (q u) = E.p u) :
    q = liftInitPathAction E x'₀ f hf :=
  (existsUnique_lift_initPathAction E x'₀ f hf).choose_spec.2 q hq

section LiftedEnvironment
variable (E : Environment.{u₁} 𝒰 Y) {X' : Type u₂} [TopologicalSpace X'] [PolishSpace X']
  [MeasurableSpace X'] [BorelSpace X'] (x'₀ : X') (f : X' → E.X)
  (hf : IsPointedCoveringMap f x'₀ E.x₀)

/-- Lifted environment $E' = (X', x'_0, h \circ f, p')$ on a covering space (`thm:Lift`). -/
noncomputable def liftEnvironment : Environment.{u₂} 𝒰 Y :=
  ⟨X', x'₀, E.h ∘ f, E.measurable_h.comp hf.1.continuous.measurable, liftInitPathAction E x'₀ f hf⟩

/-- Pointed covering map `f` as an `EnvHomomorphism` (`thm:Lift`). -/
noncomputable def liftHomomorphism : EnvHomomorphism (liftEnvironment E x'₀ f hf) E :=
  ⟨f, hf.1.continuous, hf.2, liftInitPathAction_comp E x'₀ f hf, fun _ ↦ rfl⟩

theorem liftEnvironment_histEquiv : HistEquiv E (liftEnvironment E x'₀ f hf) :=
  (liftHomomorphism E x'₀ f hf).histEquiv
theorem liftEnvironment_iEquiv : IEquiv E (liftEnvironment E x'₀ f hf) :=
  (liftHomomorphism E x'₀ f hf).iEquiv

/-- Lifting theorem (`thm:Lift`, omitting redundant reachability). -/
theorem exists_liftEnvironment_histEquiv (f : X' → E.X) (hf : IsPointedCoveringMap f x'₀ E.x₀) :
    ∃ (h' : X' → Y) (hh' : Measurable h') (p' : InitPathAction 𝒰 X' x'₀),
      HistEquiv E (Environment.ofStructure x'₀ ⟨h', hh', p'⟩) :=
  ⟨E.h ∘ f, E.measurable_h.comp hf.1.continuous.measurable, liftInitPathAction E x'₀ f hf,
    liftEnvironment_histEquiv E x'₀ f hf⟩
end LiftedEnvironment
end UniqueAndLift

/-! ### Covering-space equivalence criterion (`thm:CoveringEquiv`) -/

section CoveringEquivalence
variable {𝒰 : Type u𝒰} {Y : Type uY} [TopologicalSpace 𝒰] [ControlSpace 𝒰] [MeasurableSpace Y]

/-- Case (A) of `thm:CoveringEquiv` via a shared lifted action `p̃`. -/
theorem histEquiv_of_common_covering_action {E : Environment.{u₁} 𝒰 Y} {E' : Environment.{u₂} 𝒰 Y}
    {Xtilde : Type u₃} [TopologicalSpace Xtilde] {xtilde₀ : Xtilde} {f : Xtilde → E.X}
    {f' : Xtilde → E'.X} (_hf : IsPointedCoveringMap f xtilde₀ E.x₀)
    (_hf' : IsPointedCoveringMap f' xtilde₀ E'.x₀) (ptilde : InitPathAction 𝒰 Xtilde xtilde₀)
    (hp : f ∘ ptilde = E.p) (hp' : f' ∘ ptilde = E'.p) (hh : E.h ∘ f = E'.h ∘ f') :
    HistEquiv E E' :=
  (histEquiv_iff_sensor_comp_eq E E').2 <| funext fun u ↦ by
    change E.h (E.p u) = E'.h (E'.p u); rw [← congrFun hp u, ← congrFun hp' u]
    exact congrFun hh (ptilde u)

/-- Case (A) of `thm:CoveringEquiv`: common covering space with identical canonical lifts. -/
theorem histEquiv_of_common_covering [LocallyPathConnectedSpace 𝒰]
    {E : Environment.{u₁} 𝒰 Y} {E' : Environment.{u₂} 𝒰 Y}
    {Xtilde : Type u₃} [TopologicalSpace Xtilde] {xtilde₀ : Xtilde} {f : Xtilde → E.X}
    {f' : Xtilde → E'.X} (hf : IsPointedCoveringMap f xtilde₀ E.x₀)
    (hf' : IsPointedCoveringMap f' xtilde₀ E'.x₀)
    (hlifts : liftInitPathAction E xtilde₀ f hf = liftInitPathAction E' xtilde₀ f' hf')
    (hh : E.h ∘ f = E'.h ∘ f') : HistEquiv E E' :=
  histEquiv_of_common_covering_action hf hf' (liftInitPathAction E xtilde₀ f hf)
    (funext (liftInitPathAction_comp E xtilde₀ f hf))
    (funext fun u ↦ by rw [hlifts]; exact liftInitPathAction_comp E' xtilde₀ f' hf' u) hh

theorem iEquiv_of_common_covering [LocallyPathConnectedSpace 𝒰]
    {E : Environment.{u₁} 𝒰 Y} {E' : Environment.{u₂} 𝒰 Y}
    {Xtilde : Type u₃} [TopologicalSpace Xtilde] {xtilde₀ : Xtilde} {f : Xtilde → E.X}
    {f' : Xtilde → E'.X} (hf : IsPointedCoveringMap f xtilde₀ E.x₀)
    (hf' : IsPointedCoveringMap f' xtilde₀ E'.x₀)
    (hlifts : liftInitPathAction E xtilde₀ f hf = liftInitPathAction E' xtilde₀ f' hf')
    (hh : E.h ∘ f = E'.h ∘ f') : IEquiv E E' :=
  (equivEquiv E E').2 (histEquiv_of_common_covering hf hf' hlifts hh)

/-- Case (B) of `thm:CoveringEquiv`: common covered space $(\hat X, \hat x_0)$. -/
theorem histEquiv_of_common_quotient {E : Environment.{u₁} 𝒰 Y} {E' : Environment.{u₂} 𝒰 Y}
    {Xhat : Type u₃} [TopologicalSpace Xhat] [MeasurableSpace Xhat] {xhat₀ : Xhat}
    {f : E.X → Xhat} {f' : E'.X → Xhat} (_hf : IsPointedCoveringMap f E.x₀ xhat₀)
    (_hf' : IsPointedCoveringMap f' E'.x₀ xhat₀) (hp : f ∘ E.p = f' ∘ E'.p) {hhat : Xhat → Y}
    (_hh_meas : Measurable hhat) (hh : E.h = hhat ∘ f) (hh' : E'.h = hhat ∘ f') :
    HistEquiv E E' :=
  (histEquiv_iff_sensor_comp_eq E E').2 <| funext fun u ↦ by
    change E.h (E.p u) = E'.h (E'.p u); rw [hh, hh']; exact congrArg hhat (congrFun hp u)

theorem iEquiv_of_common_quotient {E : Environment.{u₁} 𝒰 Y} {E' : Environment.{u₂} 𝒰 Y}
    {Xhat : Type u₃} [TopologicalSpace Xhat] [MeasurableSpace Xhat] {xhat₀ : Xhat}
    {f : E.X → Xhat} {f' : E'.X → Xhat} (hf : IsPointedCoveringMap f E.x₀ xhat₀)
    (hf' : IsPointedCoveringMap f' E'.x₀ xhat₀) (hp : f ∘ E.p = f' ∘ E'.p) {hhat : Xhat → Y}
    (hh_meas : Measurable hhat) (hh : E.h = hhat ∘ f) (hh' : E'.h = hhat ∘ f') : IEquiv E E' :=
  (equivEquiv E E').2 (histEquiv_of_common_quotient hf hf' hp hh_meas hh hh')
end CoveringEquivalence

/-! ### Strong indistinguishability (`ssec:Strongly`) -/

section StronglyIndistinguishable

/-- Pointed space $(X, x_0)$ is strongly indistinguishable from $(X', x'_0)$ (`ssec:Strongly`). -/
def StrongIndistinguishable (𝒰 : Type u𝒰) (Y : Type uY) [TopologicalSpace 𝒰] [ControlSpace 𝒰]
    [MeasurableSpace Y] (X : Type u₁) [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X]
    [BorelSpace X] (x₀ : X) (X' : Type u₂) [TopologicalSpace X'] [PolishSpace X']
    [MeasurableSpace X'] [BorelSpace X'] (x'₀ : X') : Prop :=
  ∀ S : SensorimotorStructure 𝒰 X Y x₀, ∃ S' : SensorimotorStructure 𝒰 X' Y x'₀,
    HistEquiv (Environment.ofStructure x₀ S) (Environment.ofStructure x'₀ S')

theorem strongIndistinguishable_iff (𝒰 : Type u𝒰) (Y : Type uY) [TopologicalSpace 𝒰]
    [ControlSpace 𝒰] [MeasurableSpace Y] (X : Type u₁) [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] (x₀ : X) (X' : Type u₂) [TopologicalSpace X']
    [PolishSpace X'] [MeasurableSpace X'] [BorelSpace X'] (x'₀ : X') :
    StrongIndistinguishable 𝒰 Y X x₀ X' x'₀ ↔
      ∀ S : SensorimotorStructure 𝒰 X Y x₀, ∃ S' : SensorimotorStructure 𝒰 X' Y x'₀,
        HistEquiv (Environment.ofStructure x₀ S) (Environment.ofStructure x'₀ S') := Iff.rfl

theorem strongIndistinguishable_refl (𝒰 : Type u𝒰) (Y : Type uY) [TopologicalSpace 𝒰]
    [ControlSpace 𝒰] [MeasurableSpace Y] (X : Type u₁) [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] (x₀ : X) :
    StrongIndistinguishable 𝒰 Y X x₀ X x₀ := fun S ↦ ⟨S, histEquiv_refl _⟩

theorem strongIndistinguishable_trans (𝒰 : Type u𝒰) (Y : Type uY) [TopologicalSpace 𝒰]
    [ControlSpace 𝒰] [MeasurableSpace Y] {X : Type u₁} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] {x₀ : X} {X' : Type u₂} [TopologicalSpace X']
    [PolishSpace X'] [MeasurableSpace X'] [BorelSpace X'] {x'₀ : X'} {X'' : Type u₃}
    [TopologicalSpace X''] [PolishSpace X''] [MeasurableSpace X''] [BorelSpace X''] {x''₀ : X''}
    (h₁ : StrongIndistinguishable 𝒰 Y X x₀ X' x'₀)
    (h₂ : StrongIndistinguishable 𝒰 Y X' x'₀ X'' x''₀) :
    StrongIndistinguishable 𝒰 Y X x₀ X'' x''₀ := fun S ↦ by
  obtain ⟨S', hS'⟩ := h₁ S; obtain ⟨S'', hS''⟩ := h₂ S'
  exact ⟨S'', histEquiv_trans hS' hS''⟩

theorem strongIndistinguishable_of_isPointedCoveringMap (𝒰 : Type u𝒰) (Y : Type uY)
    [TopologicalSpace 𝒰] [ControlSpace 𝒰] [LocallyPathConnectedSpace 𝒰] [MeasurableSpace Y]
    {X : Type u₁} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X] {x₀ : X}
    {X' : Type u₂} [TopologicalSpace X'] [PolishSpace X'] [MeasurableSpace X'] [BorelSpace X']
    {x'₀ : X'} (f : X' → X) (hf : IsPointedCoveringMap f x'₀ x₀) :
    StrongIndistinguishable 𝒰 Y X x₀ X' x'₀ := fun S ↦ by
  obtain ⟨h', hh', p', hEq⟩ :=
    exists_liftEnvironment_histEquiv (Environment.ofStructure x₀ S) x'₀ f hf
  exact ⟨⟨h', hh', p'⟩, hEq⟩

/-- Strong indistinguishability is not symmetric (`ssec:Strongly`). -/
theorem exists_not_strongIndistinguishable_symm :
    ∃ (𝒰 : Type) (_ : TopologicalSpace 𝒰) (_ : ControlSpace 𝒰)
      (X : Type) (_ : TopologicalSpace X) (_ : PolishSpace X) (_ : MeasurableSpace X)
      (_ : BorelSpace X) (x₀ : X)
      (X' : Type) (_ : TopologicalSpace X') (_ : PolishSpace X') (_ : MeasurableSpace X')
      (_ : BorelSpace X') (x'₀ : X'),
      StrongIndistinguishable 𝒰 ℝ X x₀ X' x'₀ ∧
        ¬ StrongIndistinguishable 𝒰 ℝ X' x'₀ X x₀ := by
  let 𝒰 := (TopoSignalSubspace.univSubspace PUnit).Elem
  let x₀ : PUnit := PUnit.unit
  let x'₀ : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  refine ⟨𝒰, inferInstance, inferInstance, PUnit, inferInstance, inferInstance, inferInstance,
    inferInstance, x₀, Set.Icc (0 : ℝ) 1, inferInstance, isClosed_Icc.polishSpace, inferInstance,
    inferInstance, x'₀, ?_, ?_⟩
  · intro S
    refine ⟨⟨fun _ ↦ S.h x₀, measurable_const, ⟨fun _ ↦ x'₀, continuous_const, rfl⟩⟩, ?_⟩
    rw [histEquiv_iff_sensor_comp_eq]; ext u; rfl
  · intro hstrong
    let p : InitPathAction 𝒰 (Set.Icc (0 : ℝ) 1) x'₀ :=
      ⟨fun u ↦ ⟨min (ControlSpace.duration u : ℝ) 1,
        le_min (NNReal.coe_nonneg _) zero_le_one, min_le_right _ _⟩,
        Continuous.subtype_mk ((NNReal.continuous_coe.comp ControlSpace.continuous_duration).min
          continuous_const) _, by ext; simp [x'₀]⟩
    obtain ⟨S', hEq⟩ := hstrong ⟨Subtype.val, continuous_subtype_val.measurable, p⟩
    rw [histEquiv_iff_sensor_comp_eq] at hEq
    obtain ⟨u₁, _, hlen⟩ := ControlSpace.exists_strictPrefix (ControlSpace.empty : 𝒰)
    have h0 := congrFun hEq ControlSpace.empty
    have h1 := congrFun hEq u₁
    have hpe : S'.p ControlSpace.empty = S'.p u₁ := Subsingleton.elim _ _
    change (p ControlSpace.empty : ℝ) = S'.h (S'.p ControlSpace.empty) at h0
    change (p u₁ : ℝ) = S'.h (S'.p u₁) at h1
    have hp01 : (p ControlSpace.empty : ℝ) = (p u₁ : ℝ) :=
      (h0.trans (congrArg S'.h hpe)).trans h1.symm
    have hpe0 : (p ControlSpace.empty : ℝ) = 0 := congrArg Subtype.val p.apply_empty
    have hle1 : (1 : ℝ) ≤ ControlSpace.duration u₁ := by simpa using hlen
    have hu1 : (p u₁ : ℝ) = 1 := by
      change min (ControlSpace.duration u₁ : ℝ) 1 = 1
      exact min_eq_right hle1
    rw [hpe0, hu1] at hp01; norm_num at hp01

end StronglyIndistinguishable

end Papers.arxiv_2402_18323
