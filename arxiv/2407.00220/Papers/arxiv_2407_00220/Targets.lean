module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Eberl, "A Reflection Principle for
   Potential Infinite Models of Type Theory", arXiv:2407.00220 (v1),
   https://arxiv.org/abs/2407.00220. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.WithBot
public import Papers.arxiv_2407_00220.FactorSystem

/-!
# Targets, Top-Compactifications, and Universal Limits

This module formalizes Section 2.3 of Matthias Eberl,
*A Reflection Principle for Potential Infinite Models of Type Theory* (`arXiv:2407.00220v1`),
developing targets extending stage-indexed systems at `⊤ : WithTop I`, top-compactifications
of systems, prefactor systems, and factor systems, canonical projections, universe-lifting of
targets, and universal limit properties with uniqueness up to equivalence.

## Main declarations

- `Target`, `Target.definedSet`, `Target.ext`, `Target.ulift`, `compactify`: targets extending a
  system `M` at `⊤ : WithTop I`, their defined-stage sets `I_a`, stage-indexed extensions `Ext(a)`,
  universe lifts, and top-compactifications `M_{I ∪ {⊤}}`.
- `PrefactorTarget`, `PrefactorTarget.ulift`, `compactifyPrefactor`,
  `compactify_isPrefactorSystem_iff`: prefactor targets satisfying predecessor coherence and the
  iff characterization of prefactor compactifications.
- `TargetWithEmb`, `compactifyPrefactorWithEmb`, `TargetWithProj`, `compactifyPrefactorWithProj`:
  targets equipped with coherent embeddings or projections and their compactifications.
- `FactorTarget`, `FactorTarget.toTargetWithEmb`, `FactorTarget.toTargetWithProj`,
  `FactorTarget.ulift`, `compactifyFactorSystem`: factor targets and factor-system
  top-compactifications over `WithTop I`.
- `projOfTarget`, `projOfTarget_consistent`, `projOfTarget_proj`, `pmap_projOfTarget`,
  `projOfTarget_Emb_consistent`, `PrefactorTarget.toTargetWithProj`: canonical stage projections
  constructed from filter-many predecessors and coherence with target embeddings.
- `IsLimit`, `IsPrefactorLimit`, `IsFactorLimit`, `IsPrefactorLimit.uniqueEquivOfMax`,
  `pmap_uniqueEquivOfMax_iff`, `IsFactorLimit.uniqueEquivOfMax`: universal properties of limits
  and single-universe uniqueness equivalences preserving `pmap`.

## Source correspondence

- Section 2.3: `Target`, `Target.definedSet`, `Target.ext`, `compactify`,
  `compactify_consistent_top_iff`.
- Equation `(\ref{ppmapeq})`: `PrefactorTarget`, `compactifyPrefactor`,
  `compactify_isPrefactorSystem_iff`.
- Equation `(\ref{embtareq})`: `TargetWithEmb`, `compactifyPrefactorWithEmb`.
- Equation `(\ref{projtareq})`: `TargetWithProj`, `compactifyPrefactorWithProj`.
- Factor compactification (Section 2.3): `FactorTarget`, `compactifyFactorSystem`.
- Equations `(\ref{Projdef})` and `(\ref{Projprop})`: `projOfTarget`, `projOfTarget_consistent`,
  `projOfTarget_proj`, `pmap_projOfTarget`, `projOfTarget_Emb_consistent`,
  `PrefactorTarget.toTargetWithProj`.
- Universal limits (Section 2.3): `IsLimit`, `IsLimit.uniqueEquiv`, `IsPrefactorLimit`,
  `IsPrefactorLimit.uniqueEquiv`, `IsPrefactorLimit.uniqueEquivOfMax`,
  `pmap_uniqueEquivOfMax_iff`, `IsFactorLimit`, `IsFactorLimit.uniqueEquivOfMax`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2407_00220

universe u v w w₁ w₂

/-! ### Targets and Top-Compactifications -/

/-- A *target* `(N, pmap)` for a system `M` over a stage filter `D` extends `M` at `⊤` with a
carrier type `carrier` and predecessor relation `pmap a i a_i` defined on `D`-many stages
for every `a : carrier`. -/
structure Target {I : Type u} [Preorder I] (M : System.{u, v} I) (D : PotentialFilter I) where
  /-- The carrier type of the target. -/
  carrier : Type w
  /-- The predecessor relation `a ↦ a_i` between `a : carrier` and `a_i : M.carrier i`. -/
  pmap : carrier → ∀ i : I, M.carrier i → Prop
  /-- For every `a : carrier`, the set of stages at which `a` has a predecessor belongs to `D`. -/
  definedSet_mem : ∀ a : carrier, {i : I | ∃ a_i : M.carrier i, pmap a i a_i} ∈ D

namespace Target

variable {I : Type u} [Preorder I] {M : System.{u, v} I} {D : PotentialFilter I}
  (N : Target.{u, v, w} M D)

/-- The set `I_a` of stages `i : I` at which `a : N.carrier` has at least one predecessor. -/
def definedSet (a : N.carrier) : Set I :=
  {i : I | ∃ a_i : M.carrier i, N.pmap a i a_i}

/-- For every `a : N.carrier`, `N.definedSet a` belongs to `D`. -/
theorem definedSet_mem' (a : N.carrier) : N.definedSet a ∈ D :=
  N.definedSet_mem a

/-- The extension `Ext(a)` of `a : N.carrier` as a stage-indexed family of subsets. -/
def ext (a : N.carrier) (i : I) : Set (M.carrier i) :=
  {a_i : M.carrier i | N.pmap a i a_i}

@[simp]
theorem mem_ext_iff {a : N.carrier} {i : I} {a_i : M.carrier i} :
    a_i ∈ N.ext a i ↔ N.pmap a i a_i :=
  Iff.of_eq Set.mem_ofPred_eq

end Target

/-- Universe lift of a `Target` lifting `carrier : Type w₀` to
`ULift.{w'} N.carrier : Type (max w₀ w')`. -/
def Target.ulift.{w', u₀, v₀, w₀} {I : Type u₀} [Preorder I] {M : System.{u₀, v₀} I}
    {D : PotentialFilter I} (N : Target.{u₀, v₀, w₀} M D) :
    Target.{u₀, v₀, max w₀ w'} M D where
  carrier := ULift.{w'} N.carrier
  pmap a i a_i := N.pmap a.down i a_i
  definedSet_mem a := N.definedSet_mem a.down

@[simp]
theorem Target.ulift_pmap.{w', u₀, v₀, w₀} {I : Type u₀} [Preorder I] {M : System.{u₀, v₀} I}
    {D : PotentialFilter I} (N : Target.{u₀, v₀, w₀} M D)
    (a : (N.ulift.{w'}).carrier) (i : I) (a_i : M.carrier i) :
    (N.ulift.{w'}).pmap a i a_i ↔ N.pmap a.down i a_i :=
  Iff.rfl

/-- Stage-indexed carrier of the top-compactification `M_{I ∪ {⊤}}` of `M` by a target `N`. -/
def compactifyCarrier {I : Type u} [Preorder I] {M : System.{u, v} I}
    {D : PotentialFilter I} (N : Target.{u, v, w} M D) : WithTop I → Type (max v w)
  | ⊤ => ULift.{v} N.carrier
  | (i : I) => ULift.{w} (M.carrier i)

/-- Predecessor relation of the top-compactification of `M` by `N`, equal to `=` on `⊤` and
`N.pmap` from `⊤` to stages `i : I`. -/
def compactifyPmap {I : Type u} [Preorder I] {M : System.{u, v} I}
    {D : PotentialFilter I} (N : Target.{u, v, w} M D) :
    ∀ {y x : WithTop I}, x ≤ y → compactifyCarrier N y → compactifyCarrier N x → Prop
  | ⊤, ⊤, _, a', a => a' = a
  | ⊤, (i : I), _, a', a => N.pmap a'.down i a.down
  | (i : I), ⊤, h, _, _ => False.elim (WithTop.not_top_le_coe i h)
  | (i' : I), (i : I), h, a', a => M.pmap (WithTop.coe_le_coe.mp h) a'.down a.down

/-- The top-compactification `M_{I ∪ {⊤}}` of a system `M` by a target `N`. -/
def compactify {I : Type u} [Preorder I] {M : System.{u, v} I}
    {D : PotentialFilter I} (N : Target.{u, v, w} M D) : System (WithTop I) where
  carrier := compactifyCarrier N
  pmap := compactifyPmap N
  pmap_refl
    | ⊤, _ => rfl
    | (i : I), a => M.pmap_refl i a.down

/-- On the top stage `⊤ : WithTop I` of `compactify N`, consistency coincides with equality. -/
theorem compactify_consistent_top_iff {I : Type u} [Preorder I] {M : System.{u, v} I}
    {D : PotentialFilter I} (N : Target.{u, v, w} M D) (a b : compactifyCarrier N ⊤) :
    (compactify N).Consistent (i := ⊤) (j := ⊤) a b ↔ a = b := by
  refine ⟨fun hab => ?_, fun hab => hab ▸ (compactify N).consistent_refl (i := ⊤) a⟩
  obtain ⟨z, hza, _, c, hca, hcb⟩ :=
    ((compactify N).consistent_def (i := ⊤) (j := ⊤) a b).mp hab
  cases z with
  | top => exact hca.symm.trans hcb
  | coe k => exact False.elim (WithTop.not_top_le_coe k hza)

/-- Stage consistency in `M` pushes forward to consistency in `compactify N`. -/
theorem compactify_consistent_of_coe {I : Type u} [Preorder I] {M : System.{u, v} I}
    {D : PotentialFilter I} (N : Target.{u, v, w} M D) {i j : I}
    {a : M.carrier i} {b : M.carrier j} (hab : M.Consistent a b) :
    (compactify N).Consistent (i := (i : WithTop I)) (j := (j : WithTop I)) ⟨a⟩ ⟨b⟩ := by
  obtain ⟨k, hka, hkb, c, hca, hcb⟩ := (M.consistent_def a b).mp hab
  exact ((compactify N).consistent_def _ _).mpr
    ⟨k, WithTop.coe_le_coe.mpr hka, WithTop.coe_le_coe.mpr hkb,
      (⟨c⟩ : compactifyCarrier N k), hca, hcb⟩

/-! ### Prefactor, Embedding, Projection, and Factor Targets -/

/-- A target for a prefactor system `M` whose compactification satisfies `(Factor)`, i.e.
`a ↦ a_{i'}` and `a ↦ a_i` imply `a_{i'} ↦ a_i` whenever `i ≤ i'`. -/
structure PrefactorTarget {I : Type u} [Preorder I] (M : PrefactorSystem.{u, v} I)
    (D : PotentialFilter I) extends Target.{u, v, w} M.toSystem D where
  /-- Predecessors of the same target element at comparable stages are `pmap`-related. -/
  pmap_of_pmap : ∀ {a : carrier} {i' i : I} (h : i ≤ i')
    {a' : M.carrier i'} {a_i : M.carrier i}, pmap a i' a' → pmap a i a_i → M.pmap h a' a_i

/-- Universe lift of a `PrefactorTarget` lifting `carrier : Type w₀` to `Type (max w₀ w')`. -/
def PrefactorTarget.ulift.{w', u₀, v₀, w₀} {I : Type u₀} [Preorder I]
    {M : PrefactorSystem.{u₀, v₀} I} {D : PotentialFilter I}
    (N : PrefactorTarget.{u₀, v₀, w₀} M D) :
    PrefactorTarget.{u₀, v₀, max w₀ w'} M D where
  carrier := ULift.{w'} N.carrier
  pmap a i a_i := N.pmap a.down i a_i
  definedSet_mem a := N.definedSet_mem a.down
  pmap_of_pmap {_ _ _} h {_ _} ha' ha := N.pmap_of_pmap h ha' ha

/-- The top-compactification of a prefactor system `M` by a `PrefactorTarget` is a
`PrefactorSystem` over `WithTop I`. -/
def compactifyPrefactor {I : Type u} [Preorder I] {M : PrefactorSystem.{u, v} I}
    {D : PotentialFilter I} (N : PrefactorTarget.{u, v, w} M D) :
    PrefactorSystem (WithTop I) where
  toSystem := compactify N.toTarget
  consistent_iff_pmap {y x} h a' a := by
    refine ⟨fun hc => ?_, fun hp => (compactify N.toTarget).consistent_of_pmap hp⟩
    obtain ⟨z, hyz, hxz, c, hca', hca⟩ := ((compactify N.toTarget).consistent_def a' a).mp hc
    match y, x, z with
    | ⊤, ⊤, ⊤ => exact hca'.symm.trans hca
    | ⊤, (i : I), ⊤ => exact hca' ▸ hca
    | ⊤, _, (k : I) => exact False.elim (WithTop.not_top_le_coe k hyz)
    | (i' : I), ⊤, _ => exact False.elim (WithTop.not_top_le_coe i' h)
    | (i' : I), (i : I), ⊤ => exact N.pmap_of_pmap (WithTop.coe_le_coe.mp h) hca' hca
    | (i' : I), (i : I), (k : I) =>
      exact (M.consistent_iff_pmap (WithTop.coe_le_coe.mp h) a'.down a.down).mp
        ((M.consistent_def a'.down a.down).mpr
          ⟨k, WithTop.coe_le_coe.mp hyz, WithTop.coe_le_coe.mp hxz, c.down, hca', hca⟩)

/-- Elements from stages `i, j : I` are consistent in `compactify N.toTarget` iff they are
consistent in `M`. -/
theorem compactifyPrefactor_consistent_coe_iff {I : Type u} [Preorder I]
    {M : PrefactorSystem.{u, v} I} {D : PotentialFilter I}
    (N : PrefactorTarget.{u, v, w} M D) {i j : I} (a : M.carrier i) (b : M.carrier j) :
    (compactify N.toTarget).Consistent (i := (i : WithTop I)) (j := (j : WithTop I)) ⟨a⟩ ⟨b⟩ ↔
      M.Consistent a b := by
  refine ⟨fun hc => ?_, compactify_consistent_of_coe N.toTarget⟩
  obtain ⟨z, hza, hzb, c, hca, hcb⟩ :=
    ((compactify N.toTarget).consistent_def (i := (i : WithTop I)) (j := (j : WithTop I))
      ⟨a⟩ ⟨b⟩).mp hc
  cases z with
  | top =>
    let _ : Nonempty I := ⟨i⟩
    obtain ⟨k, ⟨⟨a_k, hpk⟩, hi⟩, hj⟩ := D.nonempty_of_mem
      (D.inter_mem (D.inter_mem (N.definedSet_mem c.down) (D.ici_mem i)) (D.ici_mem j))
    exact (M.consistent_def a b).mpr
      ⟨k, hi, hj, a_k, N.pmap_of_pmap hi hpk hca, N.pmap_of_pmap hj hpk hcb⟩
  | coe k =>
    exact (M.consistent_def a b).mpr
      ⟨k, WithTop.coe_le_coe.mp hza, WithTop.coe_le_coe.mp hzb, c.down, hca, hcb⟩

/-- The compactification of a target `N` extends to a `PrefactorSystem (WithTop I)` with the same
underlying `System` iff `N` satisfies predecessor coherence across comparable stages. -/
theorem compactify_isPrefactorSystem_iff {I : Type u} [Preorder I] {M : PrefactorSystem.{u, v} I}
    {D : PotentialFilter I} (N : Target.{u, v, w} M.toSystem D) :
    (∃ P : PrefactorSystem (WithTop I), P.toSystem = compactify N) ↔
      ∀ {a : N.carrier} {i' i : I} (h : i ≤ i') {a' : M.carrier i'} {a_i : M.carrier i},
        N.pmap a i' a' → N.pmap a i a_i → M.pmap h a' a_i := by
  refine ⟨?_, fun h => ⟨compactifyPrefactor ⟨N, h⟩, rfl⟩⟩
  rintro ⟨⟨sys, hconsP⟩, hP⟩ a i' i h a' a_i ha' ha
  subst hP
  have hcons : (compactify N).Consistent (i := (i' : WithTop I)) (j := (i : WithTop I))
      ⟨a'⟩ ⟨a_i⟩ :=
    ((compactify N).consistent_def (i := (i' : WithTop I)) (j := (i : WithTop I))
      ⟨a'⟩ ⟨a_i⟩).mpr
      ⟨⊤, le_top, le_top, (⟨a⟩ : compactifyCarrier N ⊤), ha', ha⟩
  exact (hconsP (WithTop.coe_le_coe.mpr h)
    (⟨a'⟩ : compactifyCarrier N i') (⟨a_i⟩ : compactifyCarrier N i)).mp hcons

/-- A target for a prefactor system with embeddings equipped with `≍`-embeddings
`Emb : ∀ i, M.carrier i → carrier` coherent with `emb` and `pmap`. -/
structure TargetWithEmb {I : Type u} [Preorder I] (M : PrefactorWithEmb.{u, v} I)
    (D : PotentialFilter I) extends PrefactorTarget.{u, v, w} M.toPrefactorSystem D where
  /-- Embedding from stage `i` into the target. -/
  Emb : ∀ i : I, M.carrier i → carrier
  /-- Consistent elements at stage `i` map to the same target element. -/
  Emb_consistent : ∀ {i : I} {a b : M.carrier i}, M.Consistent a b → Emb i a = Emb i b
  /-- Compatibility with internal stage embeddings `emb`. -/
  Emb_emb : ∀ {i i' : I} (h : i ≤ i') (a : M.carrier i), Emb i' (M.emb.emb h a) = Emb i a
  /-- Coherence of `Emb` with `pmap`: `a' ↦ a` implies `Emb i' a' ↦ a`. -/
  pmap_Emb : ∀ {i' i : I} (h : i ≤ i') {a' : M.carrier i'} {a : M.carrier i},
    M.pmap h a' a → pmap (Emb i' a') i a

/-- The top-compactification of a `PrefactorWithEmb` by a `TargetWithEmb` is a
`PrefactorWithEmb (WithTop I)`. -/
def compactifyPrefactorWithEmb {I : Type u} [Preorder I] {M : PrefactorWithEmb.{u, v} I}
    {D : PotentialFilter I} (N : TargetWithEmb.{u, v, w} M D) :
    PrefactorWithEmb (WithTop I) where
  toPrefactorSystem := compactifyPrefactor N.toPrefactorTarget
  emb :=
    { emb := fun {x y} h a =>
        match x, y with
        | ⊤, ⊤ => a
        | (i : I), ⊤ => ⟨N.Emb i a.down⟩
        | ⊤, (i : I) => False.elim (WithTop.not_top_le_coe i h)
        | (i : I), (i' : I) => ⟨M.emb.emb (WithTop.coe_le_coe.mp h) a.down⟩
      map_consistent := fun {x y} h {a b} hab =>
        match x, y with
        | ⊤, ⊤ => hab
        | ⊤, (i : I) => False.elim (WithTop.not_top_le_coe i h)
        | (i : I), ⊤ =>
          (compactify N.toTarget).consistent_of_pmap (h := le_refl (⊤ : WithTop I))
            (congrArg ULift.up (N.Emb_consistent
              ((compactifyPrefactor_consistent_coe_iff N.toPrefactorTarget a.down b.down).mp hab)))
        | (i : I), (i' : I) =>
          compactify_consistent_of_coe N.toTarget (M.emb.map_consistent (WithTop.coe_le_coe.mp h)
            ((compactifyPrefactor_consistent_coe_iff N.toPrefactorTarget a.down b.down).mp hab))
      emb_refl
        | ⊤, a => (compactify N.toTarget).consistent_refl (i := ⊤) a
        | (i : I), a => compactify_consistent_of_coe N.toTarget (M.emb.emb_refl i a.down)
      emb_trans := fun {x y z} h₁ h₂ a =>
        match x, y, z with
        | ⊤, ⊤, ⊤ => (compactify N.toTarget).consistent_refl (i := ⊤) a
        | ⊤, ⊤, (i : I) => False.elim (WithTop.not_top_le_coe i h₂)
        | ⊤, (i : I), _ => False.elim (WithTop.not_top_le_coe i h₁)
        | (i : I), ⊤, ⊤ => (compactify N.toTarget).consistent_refl (i := ⊤) ⟨N.Emb i a.down⟩
        | (i : I), ⊤, (i' : I) => False.elim (WithTop.not_top_le_coe i' h₂)
        | (i : I), (i' : I), ⊤ =>
          (compactify N.toTarget).consistent_of_pmap (h := le_refl (⊤ : WithTop I))
            (congrArg ULift.up (N.Emb_emb (WithTop.coe_le_coe.mp h₁) a.down))
        | (i : I), (i' : I), (i'' : I) =>
          compactify_consistent_of_coe N.toTarget
            (M.emb.emb_trans (WithTop.coe_le_coe.mp h₁) (WithTop.coe_le_coe.mp h₂) a.down) }
  coherent_emb := fun {x y z} h₁ h₂ a' a hp =>
    match x, y, z with
    | ⊤, ⊤, ⊤ => hp
    | ⊤, ⊤, (i : I) => False.elim (WithTop.not_top_le_coe i h₂)
    | ⊤, (i : I), _ => False.elim (WithTop.not_top_le_coe i h₁)
    | (i : I), ⊤, ⊤ => hp
    | (i : I), ⊤, (i' : I) => False.elim (WithTop.not_top_le_coe i' h₂)
    | (i : I), (i' : I), ⊤ => N.pmap_Emb (WithTop.coe_le_coe.mp h₁) hp
    | (i : I), (i' : I), (i'' : I) =>
      M.coherent_emb (WithTop.coe_le_coe.mp h₁) (WithTop.coe_le_coe.mp h₂) a'.down a.down hp

/-- A target for a prefactor system with projections equipped with `≍`-projections
`Proj : ∀ i, carrier → M.carrier i` coherent with `proj` and `pmap`. -/
structure TargetWithProj {I : Type u} [Preorder I] (M : PrefactorWithProj.{u, v} I)
    (D : PotentialFilter I) extends PrefactorTarget.{u, v, w} M.toPrefactorSystem D where
  /-- Projection from the target to stage `i`. -/
  Proj : ∀ i : I, carrier → M.carrier i
  /-- Compatibility with internal stage projections `proj`. -/
  Proj_proj : ∀ {i i' : I} (h : i ≤ i') (a : carrier),
    M.Consistent (M.proj.proj h (Proj i' a)) (Proj i a)
  /-- Coherence of `Proj` with `pmap`: `a ↦ a_i` implies `Proj i' a ↦ a_i` for `i ≤ i'`. -/
  pmap_Proj : ∀ {i' i : I} (h : i ≤ i') {a : carrier} {a_i : M.carrier i},
    pmap a i a_i → M.pmap h (Proj i' a) a_i

/-- The top-compactification of a `PrefactorWithProj` by a `TargetWithProj` is a
`PrefactorWithProj (WithTop I)`. -/
def compactifyPrefactorWithProj {I : Type u} [Preorder I] {M : PrefactorWithProj.{u, v} I}
    {D : PotentialFilter I} (N : TargetWithProj.{u, v, w} M D) :
    PrefactorWithProj (WithTop I) where
  toPrefactorSystem := compactifyPrefactor N.toPrefactorTarget
  proj :=
    { proj := fun {x y} h a' =>
        match x, y with
        | ⊤, ⊤ => a'
        | (i : I), ⊤ => ⟨N.Proj i a'.down⟩
        | ⊤, (i : I) => False.elim (WithTop.not_top_le_coe i h)
        | (i : I), (i' : I) => ⟨M.proj.proj (WithTop.coe_le_coe.mp h) a'.down⟩
      map_consistent := fun {x y} h {a' b'} hab =>
        match x, y with
        | ⊤, ⊤ => hab
        | ⊤, (i : I) => False.elim (WithTop.not_top_le_coe i h)
        | (i : I), ⊤ => by
          obtain rfl : a' = b' := (compactify_consistent_top_iff N.toTarget a' b').mp hab
          exact (compactify N.toTarget).consistent_refl (i := (i : WithTop I)) ⟨N.Proj i a'.down⟩
        | (i : I), (i' : I) =>
          compactify_consistent_of_coe N.toTarget (M.proj.map_consistent (WithTop.coe_le_coe.mp h)
            ((compactifyPrefactor_consistent_coe_iff N.toPrefactorTarget a'.down b'.down).mp hab))
      proj_refl
        | ⊤, a => (compactify N.toTarget).consistent_refl (i := ⊤) a
        | (i : I), a => compactify_consistent_of_coe N.toTarget (M.proj.proj_refl i a.down)
      proj_trans := fun {x y z} h₁ h₂ a'' =>
        match x, y, z with
        | ⊤, ⊤, ⊤ => (compactify N.toTarget).consistent_refl (i := ⊤) a''
        | ⊤, ⊤, (i : I) => False.elim (WithTop.not_top_le_coe i h₂)
        | ⊤, (i : I), _ => False.elim (WithTop.not_top_le_coe i h₁)
        | (i : I), ⊤, ⊤ =>
          (compactify N.toTarget).consistent_refl (i := (i : WithTop I)) ⟨N.Proj i a''.down⟩
        | (i : I), ⊤, (i' : I) => False.elim (WithTop.not_top_le_coe i' h₂)
        | (i : I), (i' : I), ⊤ =>
          compactify_consistent_of_coe N.toTarget
            (N.Proj_proj (WithTop.coe_le_coe.mp h₁) a''.down)
        | (i : I), (i' : I), (i'' : I) =>
          compactify_consistent_of_coe N.toTarget
            (M.proj.proj_trans (WithTop.coe_le_coe.mp h₁) (WithTop.coe_le_coe.mp h₂) a''.down) }
  coherent_proj := fun {x y z} h₁ h₂ a'' a hp =>
    match x, y, z with
    | ⊤, ⊤, ⊤ => hp
    | ⊤, ⊤, (i : I) => False.elim (WithTop.not_top_le_coe i h₂)
    | ⊤, (i : I), _ => False.elim (WithTop.not_top_le_coe i h₁)
    | (i : I), ⊤, ⊤ => hp
    | (i : I), ⊤, (i' : I) => False.elim (WithTop.not_top_le_coe i' h₂)
    | (i : I), (i' : I), ⊤ => N.pmap_Proj (WithTop.coe_le_coe.mp h₁) hp
    | (i : I), (i' : I), (i'' : I) =>
      M.coherent_proj (WithTop.coe_le_coe.mp h₁) (WithTop.coe_le_coe.mp h₂) a''.down a.down hp

/-- A target for a factor system `M` equipped with coherent `≍`-embeddings `Emb` and
`≍`-projections `Proj` forming an embedding-projection pair. -/
structure FactorTarget {I : Type u} [Preorder I] (M : FactorSystem.{u, v} I)
    (D : PotentialFilter I) extends PrefactorTarget.{u, v, w} M.toPrefactorSystem D where
  /-- Embedding from stage `i` into the target. -/
  Emb : ∀ i : I, M.carrier i → carrier
  /-- Projection from the target to stage `i`. -/
  Proj : ∀ i : I, carrier → M.carrier i
  /-- Consistent elements at stage `i` map to the same target element. -/
  Emb_consistent : ∀ {i : I} {a b : M.carrier i}, M.Consistent a b → Emb i a = Emb i b
  /-- Compatibility with internal stage embeddings `emb`. -/
  Emb_emb : ∀ {i i' : I} (h : i ≤ i') (a : M.carrier i), Emb i' (M.emb.emb h a) = Emb i a
  /-- Coherence of `Emb` with `pmap`. -/
  pmap_Emb : ∀ {i' i : I} (h : i ≤ i') {a' : M.carrier i'} {a : M.carrier i},
    M.pmap h a' a → pmap (Emb i' a') i a
  /-- Compatibility with internal stage projections `proj`. -/
  Proj_proj : ∀ {i i' : I} (h : i ≤ i') (a : carrier),
    M.Consistent (M.proj.proj h (Proj i' a)) (Proj i a)
  /-- Coherence of `Proj` with `pmap`. -/
  pmap_Proj : ∀ {i' i : I} (h : i ≤ i') {a : carrier} {a_i : M.carrier i},
    pmap a i a_i → M.pmap h (Proj i' a) a_i
  /-- Embedding-projection pair condition `Proj i (Emb i a) ≍ a`. -/
  Proj_Emb_pair : ∀ (i : I) (a : M.carrier i), M.Consistent (Proj i (Emb i a)) a

/-- Forget projections of a `FactorTarget` to obtain a `TargetWithEmb`. -/
def FactorTarget.toTargetWithEmb {I : Type u} [Preorder I] {M : FactorSystem.{u, v} I}
    {D : PotentialFilter I} (N : FactorTarget.{u, v, w} M D) :
    TargetWithEmb.{u, v, w} M.toPrefactorWithEmb D where
  toPrefactorTarget := N.toPrefactorTarget
  Emb := N.Emb
  Emb_consistent := N.Emb_consistent
  Emb_emb := N.Emb_emb
  pmap_Emb := N.pmap_Emb

/-- Forget embeddings of a `FactorTarget` to obtain a `TargetWithProj`. -/
def FactorTarget.toTargetWithProj {I : Type u} [Preorder I] {M : FactorSystem.{u, v} I}
    {D : PotentialFilter I} (N : FactorTarget.{u, v, w} M D) :
    TargetWithProj.{u, v, w} M.toPrefactorWithProj D where
  toPrefactorTarget := N.toPrefactorTarget
  Proj := N.Proj
  Proj_proj := N.Proj_proj
  pmap_Proj := N.pmap_Proj

/-- Universe lift of a `FactorTarget` lifting `carrier : Type w₀` to `Type (max w₀ w')`. -/
def FactorTarget.ulift.{w', u₀, v₀, w₀} {I : Type u₀} [Preorder I]
    {M : FactorSystem.{u₀, v₀} I} {D : PotentialFilter I}
    (N : FactorTarget.{u₀, v₀, w₀} M D) :
    FactorTarget.{u₀, v₀, max w₀ w'} M D where
  carrier := ULift.{w'} N.carrier
  pmap a i a_i := N.pmap a.down i a_i
  definedSet_mem a := N.definedSet_mem a.down
  pmap_of_pmap {_ _ _} h {_ _} ha' ha := N.pmap_of_pmap h ha' ha
  Emb i a := ⟨N.Emb i a⟩
  Proj i a := N.Proj i a.down
  Emb_consistent hab := congrArg ULift.up (N.Emb_consistent hab)
  Emb_emb h a := congrArg ULift.up (N.Emb_emb h a)
  pmap_Emb {_ _} h {_ _} hp := N.pmap_Emb h hp
  Proj_proj h a := N.Proj_proj h a.down
  pmap_Proj {_ _} h {_ _} hp := N.pmap_Proj h hp
  Proj_Emb_pair i a := N.Proj_Emb_pair i a

/-- The top-compactification of a `FactorSystem` `M` by a `FactorTarget` `N` is a
`FactorSystem (WithTop I)`. -/
def compactifyFactorSystem {I : Type u} [Preorder I] {M : FactorSystem.{u, v} I}
    {D : PotentialFilter I} (N : FactorTarget.{u, v, w} M D) :
    FactorSystem (WithTop I) where
  toPrefactorSystem := compactifyPrefactor N.toPrefactorTarget
  emb := (compactifyPrefactorWithEmb N.toTargetWithEmb).emb
  proj := (compactifyPrefactorWithProj N.toTargetWithProj).proj
  coherent_emb := (compactifyPrefactorWithEmb N.toTargetWithEmb).coherent_emb
  coherent_proj := (compactifyPrefactorWithProj N.toTargetWithProj).coherent_proj
  emb_proj_pair := fun {x y} h a =>
    match x, y with
    | ⊤, ⊤ => (compactify N.toTarget).consistent_refl (i := ⊤) a
    | ⊤, (i : I) => False.elim (WithTop.not_top_le_coe i h)
    | (i : I), ⊤ => compactify_consistent_of_coe N.toTarget (N.Proj_Emb_pair i a.down)
    | (i : I), (i' : I) =>
      compactify_consistent_of_coe N.toTarget
        (M.emb_proj_pair (WithTop.coe_le_coe.mp h) a.down)

@[simp]
theorem compactifyFactorSystem_toPrefactorWithEmb {I : Type u} [Preorder I]
    {M : FactorSystem.{u, v} I} {D : PotentialFilter I} (N : FactorTarget.{u, v, w} M D) :
    (compactifyFactorSystem N).toPrefactorWithEmb =
      compactifyPrefactorWithEmb N.toTargetWithEmb :=
  rfl

@[simp]
theorem compactifyFactorSystem_toPrefactorWithProj {I : Type u} [Preorder I]
    {M : FactorSystem.{u, v} I} {D : PotentialFilter I} (N : FactorTarget.{u, v, w} M D) :
    (compactifyFactorSystem N).toPrefactorWithProj =
      compactifyPrefactorWithProj N.toTargetWithProj :=
  rfl

/-! ### Canonical Projections (`\ref{Projdef}`) and Universal Limits -/

/-- Witness of a stage `i' ≥ i` at which `a : N.carrier` has a predecessor `a' : M.carrier i'`. -/
theorem Target.exists_pmap_ge {I : Type u} [Preorder I] {M : System.{u, v} I}
    {D : PotentialFilter I} (N : Target.{u, v, w} M D) (a : N.carrier) (i : I) :
    ∃ (i' : I) (_ : i ≤ i') (a' : M.carrier i'), N.pmap a i' a' := by
  let _ : Nonempty I := ⟨i⟩
  obtain ⟨i', ⟨a', hp⟩, hi⟩ := D.nonempty_of_mem (D.inter_mem (N.definedSet_mem a) (D.ici_mem i))
  exact ⟨i', hi, a', hp⟩

/-- Canonical projection `Proj_i(a) := proj_{i', i}(a_{i'})` for some `i' ≥ i` with `a ↦ a_{i'}`
on a target `N` for a prefactor system with projections `M`. -/
noncomputable def projOfTarget {I : Type u} [Preorder I] {M : PrefactorWithProj.{u, v} I}
    {D : PotentialFilter I} (N : Target.{u, v, w} M.toSystem D) (i : I) (a : N.carrier) :
    M.carrier i :=
  let h := N.exists_pmap_ge a i
  M.proj.proj h.choose_spec.choose h.choose_spec.choose_spec.choose

/-- Uniqueness of `projOfTarget` modulo `≍`: any `i' ≥ i` and `a' : M.carrier i'` with `a ↦ a'`
satisfy `projOfTarget N i a ≍ proj_{i', i}(a')`. -/
theorem projOfTarget_consistent {I : Type u} [Preorder I] {M : PrefactorWithProj.{u, v} I}
    {D : PotentialFilter I} (N : PrefactorTarget.{u, v, w} M.toPrefactorSystem D)
    {i i' : I} (h : i ≤ i') {a : N.carrier} {a' : M.carrier i'} (hp : N.pmap a i' a') :
    M.Consistent (projOfTarget N.toTarget i a) (M.proj.proj h a') := by
  let _ : Nonempty I := ⟨i⟩
  let ex := N.toTarget.exists_pmap_ge a i
  let i₁ := ex.choose
  have hi₁ : i ≤ i₁ := ex.choose_spec.choose
  let a₁ := ex.choose_spec.choose_spec.choose
  have hp₁ : N.pmap a i₁ a₁ := ex.choose_spec.choose_spec.choose_spec
  obtain ⟨k, ⟨⟨a_k, hpk⟩, hk₁⟩, hk₂⟩ := D.nonempty_of_mem
    (D.inter_mem (D.inter_mem (N.definedSet_mem a) (D.ici_mem i₁)) (D.ici_mem i'))
  have hma₁ : M.pmap hk₁ a_k a₁ := N.pmap_of_pmap hk₁ hpk hp₁
  have hma' : M.pmap hk₂ a_k a' := N.pmap_of_pmap hk₂ hpk hp
  have hp₁' : M.pmap (le_refl i₁) (M.proj.proj hk₁ a_k) a₁ :=
    M.coherent_proj (le_refl i₁) hk₁ a_k a₁ hma₁
  have hp₂' : M.pmap (le_refl i') (M.proj.proj hk₂ a_k) a' :=
    M.coherent_proj (le_refl i') hk₂ a_k a' hma'
  have hc₁ : M.Consistent (M.proj.proj hi₁ a₁) (M.proj.proj (hi₁.trans hk₁) a_k) :=
    M.consistent_trans_self
      (M.consistent_symm (M.proj.map_consistent hi₁ (M.consistent_of_pmap hp₁')))
      (M.proj.proj_trans hi₁ hk₁ a_k)
  have hc₂ : M.Consistent (M.proj.proj h a') (M.proj.proj (h.trans hk₂) a_k) :=
    M.consistent_trans_self
      (M.consistent_symm (M.proj.map_consistent h (M.consistent_of_pmap hp₂')))
      (M.proj.proj_trans h hk₂ a_k)
  exact M.consistent_trans_self hc₁ (M.consistent_symm hc₂)

/-- `projOfTarget` satisfies projection compatibility `proj_{i', i}(Proj_{i'}(a)) ≍ Proj_i(a)`. -/
theorem projOfTarget_proj {I : Type u} [Preorder I] {M : PrefactorWithProj.{u, v} I}
    {D : PotentialFilter I} (N : PrefactorTarget.{u, v, w} M.toPrefactorSystem D)
    {i i' : I} (h : i ≤ i') (a : N.carrier) :
    M.Consistent (M.proj.proj h (projOfTarget N.toTarget i' a)) (projOfTarget N.toTarget i a) := by
  obtain ⟨k, hk, a_k, hpk⟩ := N.toTarget.exists_pmap_ge a i'
  have hc1 := M.proj.map_consistent h (projOfTarget_consistent N hk hpk)
  have hc2 := M.proj.proj_trans h hk a_k
  have hc3 := M.consistent_symm (projOfTarget_consistent N (h.trans hk) hpk)
  exact M.consistent_trans_self (M.consistent_trans_self hc1 hc2) hc3

/-- `projOfTarget` satisfies predecessor coherence: `a ↦ a_i` implies `Proj_{i'}(a) ↦ a_i` for
`i ≤ i'`. -/
theorem pmap_projOfTarget {I : Type u} [Preorder I] {M : PrefactorWithProj.{u, v} I}
    {D : PotentialFilter I} (N : PrefactorTarget.{u, v, w} M.toPrefactorSystem D)
    {i' i : I} (h : i ≤ i') {a : N.carrier} {a_i : M.carrier i} (hp : N.pmap a i a_i) :
    M.pmap h (projOfTarget N.toTarget i' a) a_i := by
  obtain ⟨k, hk, a_k, hpk⟩ := N.toTarget.exists_pmap_ge a i'
  have hma : M.pmap (h.trans hk) a_k a_i := N.pmap_of_pmap (h.trans hk) hpk hp
  have hpr : M.pmap h (M.proj.proj hk a_k) a_i := M.coherent_proj h hk a_k a_i hma
  exact M.pmap_of_consistent_left (projOfTarget_consistent N hk hpk) hpr

/-- For `i ≤ i'` and `a' : M.carrier i'`, `Proj_i(Emb_{i'}(a')) ≍ proj_{i', i}(a')`. -/
theorem projOfTarget_Emb_consistent {I : Type u} [Preorder I] {M : FactorSystem.{u, v} I}
    {D : PotentialFilter I} (N : TargetWithEmb.{u, v, w} M.toPrefactorWithEmb D)
    {i i' : I} (h : i ≤ i') (a' : M.carrier i') :
    M.Consistent (projOfTarget (M := M.toPrefactorWithProj) N.toTarget i (N.Emb i' a'))
      (M.proj.proj h a') :=
  projOfTarget_consistent (M := M.toPrefactorWithProj) N.toPrefactorTarget h
    (N.pmap_Emb (le_refl i') (M.pmap_refl i' a'))

/-- Equip any `PrefactorTarget` over a `PrefactorWithProj` with canonical projections
`projOfTarget`. -/
noncomputable def PrefactorTarget.toTargetWithProj {I : Type u} [Preorder I]
    {M : PrefactorWithProj.{u, v} I} {D : PotentialFilter I}
    (N : PrefactorTarget.{u, v, w} M.toPrefactorSystem D) :
    TargetWithProj.{u, v, w} M D where
  toPrefactorTarget := N
  Proj := projOfTarget N.toTarget
  Proj_proj := projOfTarget_proj N
  pmap_Proj := pmap_projOfTarget N

private theorem existsUnique_downward_ulift.{w', u₀, v₀, w₁', w₂'} {I : Type u₀}
    {C : I → Type v₀} {A : Type w₂'} {B : Type w₁'}
    {R : A → ∀ i : I, C i → Prop} {S : B → ∀ i : I, C i → Prop}
    (h : ∃! Φ' : ULift.{w'} A → B, ∀ x i c, R x.down i c → S (Φ' x) i c) :
    ∃! Φ : A → B, ∀ a i c, R a i c → S (Φ a) i c := by
  obtain ⟨Φ', hΦ', hu'⟩ := h
  refine ⟨fun a => Φ' ⟨a⟩, fun a i c hp => hΦ' ⟨a⟩ i c hp, fun Ψ hΨ => ?_⟩
  have hΨ' : (fun x : ULift.{w'} A => Ψ x.down) = Φ' :=
    hu' (fun x => Ψ x.down) fun x i c hp => hΨ x.down i c hp
  funext a
  exact congr_fun hΨ' ⟨a⟩

/-- A target `L` is a *limit* of a system `M` iff for every target `N` there exists a unique map
`Φ : N.carrier → L.carrier` preserving `pmap`. -/
def IsLimit {I : Type u} [Preorder I] {M : System.{u, v} I}
    {D : PotentialFilter I} (L : Target.{u, v, w₁} M D) : Prop :=
  ∀ N : Target.{u, v, w₂} M D,
    ∃! Φ : N.carrier → L.carrier,
      ∀ (a : N.carrier) (i : I) (a_i : M.carrier i), N.pmap a i a_i → L.pmap (Φ a) i a_i

/-- Universe downward transfer for `IsLimit`: the universal property against `Type (max w₂' w')`
implies the universal property against `Type w₂'` via `Target.ulift`. -/
theorem IsLimit.of_max.{w', u₀, v₀, w₁', w₂'} {I : Type u₀} [Preorder I]
    {M : System.{u₀, v₀} I} {D : PotentialFilter I} {L : Target.{u₀, v₀, w₁'} M D}
    (h : IsLimit.{u₀, v₀, w₁', max w₂' w'} L) : IsLimit.{u₀, v₀, w₁', w₂'} L :=
  fun N => existsUnique_downward_ulift (h (N.ulift.{w'}))

/-- Any two limits of a system `M` are uniquely isomorphic via a `pmap`-preserving equivalence. -/
noncomputable def IsLimit.uniqueEquiv {I : Type u} [Preorder I] {M : System.{u, v} I}
    {D : PotentialFilter I} {L₁ : Target.{u, v, w₁} M D} {L₂ : Target.{u, v, w₂} M D}
    (h₁ : IsLimit.{u, v, w₁, w₂} L₁) (h₁' : IsLimit.{u, v, w₁, w₁} L₁)
    (h₂ : IsLimit.{u, v, w₂, w₁} L₂) (h₂' : IsLimit.{u, v, w₂, w₂} L₂) :
    L₁.carrier ≃ L₂.carrier where
  toFun := (h₂ L₁).choose
  invFun := (h₁ L₂).choose
  left_inv := congr_fun <|
    ((h₁' L₁).choose_spec.2 ((h₁ L₂).choose ∘ (h₂ L₁).choose) fun a i a_i hp =>
      (h₁ L₂).choose_spec.1 _ i a_i ((h₂ L₁).choose_spec.1 a i a_i hp)).trans
      ((h₁' L₁).choose_spec.2 id fun _ _ _ hp => hp).symm
  right_inv := congr_fun <|
    ((h₂' L₂).choose_spec.2 ((h₂ L₁).choose ∘ (h₁ L₂).choose) fun b i a_i hp =>
      (h₂ L₁).choose_spec.1 _ i a_i ((h₁ L₂).choose_spec.1 b i a_i hp)).trans
      ((h₂' L₂).choose_spec.2 id fun _ _ _ hp => hp).symm

/-- A `PrefactorTarget` `L` is a *prefactor limit* iff it satisfies the universal property with
respect to all `PrefactorTarget`s. -/
def IsPrefactorLimit {I : Type u} [Preorder I] {M : PrefactorSystem.{u, v} I}
    {D : PotentialFilter I} (L : PrefactorTarget.{u, v, w₁} M D) : Prop :=
  ∀ N : PrefactorTarget.{u, v, w₂} M D,
    ∃! Φ : N.carrier → L.carrier,
      ∀ (a : N.carrier) (i : I) (a_i : M.carrier i), N.pmap a i a_i → L.pmap (Φ a) i a_i

/-- Universe downward transfer for `IsPrefactorLimit`: the universal property against
`Type (max w₂' w')` implies the universal property against `Type w₂'` via
`PrefactorTarget.ulift`. -/
theorem IsPrefactorLimit.of_max.{w', u₀, v₀, w₁', w₂'} {I : Type u₀} [Preorder I]
    {M : PrefactorSystem.{u₀, v₀} I} {D : PotentialFilter I}
    {L : PrefactorTarget.{u₀, v₀, w₁'} M D}
    (h : IsPrefactorLimit.{u₀, v₀, w₁', max w₂' w'} L) :
    IsPrefactorLimit.{u₀, v₀, w₁', w₂'} L :=
  fun N => existsUnique_downward_ulift (h (N.ulift.{w'}))

/-- Any two prefactor limits are uniquely equivalent via a `pmap`-preserving bijection. -/
noncomputable def IsPrefactorLimit.uniqueEquiv {I : Type u} [Preorder I]
    {M : PrefactorSystem.{u, v} I} {D : PotentialFilter I}
    {L₁ : PrefactorTarget.{u, v, w₁} M D} {L₂ : PrefactorTarget.{u, v, w₂} M D}
    (h₁ : IsPrefactorLimit.{u, v, w₁, w₂} L₁) (h₁' : IsPrefactorLimit.{u, v, w₁, w₁} L₁)
    (h₂ : IsPrefactorLimit.{u, v, w₂, w₁} L₂) (h₂' : IsPrefactorLimit.{u, v, w₂, w₂} L₂) :
    L₁.carrier ≃ L₂.carrier where
  toFun := (h₂ L₁).choose
  invFun := (h₁ L₂).choose
  left_inv := congr_fun <|
    ((h₁' L₁).choose_spec.2 ((h₁ L₂).choose ∘ (h₂ L₁).choose) fun a i a_i hp =>
      (h₁ L₂).choose_spec.1 _ i a_i ((h₂ L₁).choose_spec.1 a i a_i hp)).trans
      ((h₁' L₁).choose_spec.2 id fun _ _ _ hp => hp).symm
  right_inv := congr_fun <|
    ((h₂' L₂).choose_spec.2 ((h₂ L₁).choose ∘ (h₁ L₂).choose) fun b i a_i hp =>
      (h₂ L₁).choose_spec.1 _ i a_i ((h₁ L₂).choose_spec.1 b i a_i hp)).trans
      ((h₂' L₂).choose_spec.2 id fun _ _ _ hp => hp).symm

/-- Single-universe uniqueness equivalence between any two prefactor limits tested at
`max w₁ w₂`. -/
noncomputable def IsPrefactorLimit.uniqueEquivOfMax {I : Type u} [Preorder I]
    {M : PrefactorSystem.{u, v} I} {D : PotentialFilter I}
    {L₁ : PrefactorTarget.{u, v, w₁} M D} {L₂ : PrefactorTarget.{u, v, w₂} M D}
    (h₁ : IsPrefactorLimit.{u, v, w₁, max w₁ w₂} L₁)
    (h₂ : IsPrefactorLimit.{u, v, w₂, max w₁ w₂} L₂) :
    L₁.carrier ≃ L₂.carrier :=
  IsPrefactorLimit.uniqueEquiv
    (IsPrefactorLimit.of_max.{w₁} h₁) (IsPrefactorLimit.of_max.{w₂} h₁)
    (IsPrefactorLimit.of_max.{w₂} h₂) (IsPrefactorLimit.of_max.{w₁} h₂)

/-- `IsPrefactorLimit.uniqueEquivOfMax` preserves and reflects `pmap`. -/
@[simp]
theorem pmap_uniqueEquivOfMax_iff {I : Type u} [Preorder I]
    {M : PrefactorSystem.{u, v} I} {D : PotentialFilter I}
    {L₁ : PrefactorTarget.{u, v, w₁} M D} {L₂ : PrefactorTarget.{u, v, w₂} M D}
    (h₁ : IsPrefactorLimit.{u, v, w₁, max w₁ w₂} L₁)
    (h₂ : IsPrefactorLimit.{u, v, w₂, max w₁ w₂} L₂)
    (a : L₁.carrier) (i : I) (a_i : M.carrier i) :
    L₂.pmap (h₁.uniqueEquivOfMax h₂ a) i a_i ↔ L₁.pmap a i a_i := by
  refine ⟨fun hp => ?_, fun hp => (IsPrefactorLimit.of_max.{w₂} h₂ L₁).choose_spec.1 a i a_i hp⟩
  have hp' : L₁.pmap ((h₁.uniqueEquivOfMax h₂).symm (h₁.uniqueEquivOfMax h₂ a)) i a_i :=
    (IsPrefactorLimit.of_max.{w₁} h₁ L₂).choose_spec.1 (h₁.uniqueEquivOfMax h₂ a) i a_i hp
  rw [Equiv.symm_apply_apply] at hp'
  exact hp'

/-- A `FactorTarget` `L` is a *factor limit* iff it satisfies the universal property with respect
to all `FactorTarget`s. -/
def IsFactorLimit {I : Type u} [Preorder I] {M : FactorSystem.{u, v} I}
    {D : PotentialFilter I} (L : FactorTarget.{u, v, w₁} M D) : Prop :=
  ∀ N : FactorTarget.{u, v, w₂} M D,
    ∃! Φ : N.carrier → L.carrier,
      ∀ (a : N.carrier) (i : I) (a_i : M.carrier i), N.pmap a i a_i → L.pmap (Φ a) i a_i

/-- Universe downward transfer for `IsFactorLimit`: the universal property against
`Type (max w₂' w')` implies the universal property against `Type w₂'` via `FactorTarget.ulift`. -/
theorem IsFactorLimit.of_max.{w', u₀, v₀, w₁', w₂'} {I : Type u₀} [Preorder I]
    {M : FactorSystem.{u₀, v₀} I} {D : PotentialFilter I}
    {L : FactorTarget.{u₀, v₀, w₁'} M D}
    (h : IsFactorLimit.{u₀, v₀, w₁', max w₂' w'} L) : IsFactorLimit.{u₀, v₀, w₁', w₂'} L :=
  fun N => existsUnique_downward_ulift (h (N.ulift.{w'}))

/-- Single-universe uniqueness equivalence between any two factor limits tested at `max w₁ w₂`. -/
noncomputable def IsFactorLimit.uniqueEquivOfMax {I : Type u} [Preorder I]
    {M : FactorSystem.{u, v} I} {D : PotentialFilter I}
    {L₁ : FactorTarget.{u, v, w₁} M D} {L₂ : FactorTarget.{u, v, w₂} M D}
    (h₁ : IsFactorLimit.{u, v, w₁, max w₁ w₂} L₁)
    (h₂ : IsFactorLimit.{u, v, w₂, max w₁ w₂} L₂) :
    L₁.carrier ≃ L₂.carrier :=
  let h₁₂ := IsFactorLimit.of_max.{w₁} h₁ L₂
  let h₁₁ := IsFactorLimit.of_max.{w₂} h₁ L₁
  let h₂₁ := IsFactorLimit.of_max.{w₂} h₂ L₁
  let h₂₂ := IsFactorLimit.of_max.{w₁} h₂ L₂
  { toFun := h₂₁.choose
    invFun := h₁₂.choose
    left_inv := congr_fun <|
      (h₁₁.choose_spec.2 (h₁₂.choose ∘ h₂₁.choose) fun a i a_i hp =>
        h₁₂.choose_spec.1 _ i a_i (h₂₁.choose_spec.1 a i a_i hp)).trans
        (h₁₁.choose_spec.2 id fun _ _ _ hp => hp).symm
    right_inv := congr_fun <|
      (h₂₂.choose_spec.2 (h₂₁.choose ∘ h₁₂.choose) fun b i a_i hp =>
        h₂₁.choose_spec.1 _ i a_i (h₁₂.choose_spec.1 b i a_i hp)).trans
        (h₂₂.choose_spec.2 id fun _ _ _ hp => hp).symm }

/-- `IsFactorLimit.uniqueEquivOfMax` preserves and reflects `pmap`. -/
@[simp]
theorem IsFactorLimit.pmap_uniqueEquivOfMax_iff {I : Type u} [Preorder I]
    {M : FactorSystem.{u, v} I} {D : PotentialFilter I}
    {L₁ : FactorTarget.{u, v, w₁} M D} {L₂ : FactorTarget.{u, v, w₂} M D}
    (h₁ : IsFactorLimit.{u, v, w₁, max w₁ w₂} L₁)
    (h₂ : IsFactorLimit.{u, v, w₂, max w₁ w₂} L₂)
    (a : L₁.carrier) (i : I) (a_i : M.carrier i) :
    L₂.pmap (h₁.uniqueEquivOfMax h₂ a) i a_i ↔ L₁.pmap a i a_i := by
  refine ⟨fun hp => ?_, fun hp => (IsFactorLimit.of_max.{w₂} h₂ L₁).choose_spec.1 a i a_i hp⟩
  have hp' : L₁.pmap ((h₁.uniqueEquivOfMax h₂).symm (h₁.uniqueEquivOfMax h₂ a)) i a_i :=
    (IsFactorLimit.of_max.{w₁} h₁ L₂).choose_spec.1 (h₁.uniqueEquivOfMax h₂ a) i a_i hp
  rw [Equiv.symm_apply_apply] at hp'
  exact hp'

end Papers.arxiv_2407_00220
