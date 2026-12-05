module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Balazs Szegedy, "A higher-order
   generalization of group theory", arXiv:2407.07815, https://arxiv.org/abs/2407.07815v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Torsor.Defs
public import Papers.arxiv_2407_07815.CentralExtensionExamples
public import Papers.arxiv_2407_07815.CharacteristicFactors
public import Papers.arxiv_2407_07815.ErgodicClassification

/-!
# Groupspaces as Iterated Principal Bundles and Structure Groups

This module formalizes Section 15 (`\section{Groupspaces as iterated principal bundles}`,
lines 1020–1055) of Balázs Szegedy, *A higher-order generalization of group theory*
(`arXiv:2407.07815v1`), building on `CharacteristicFactors`, `StepOneClassification`, and
`ErgodicClassification`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2407_07815.IsGroupspaceMorphism.stepRel`,
  `stepRel_characteristicStruct_factorProj_iff`, `characteristicFactorIteratedIso`,
  `factorTransition_comp_characteristicFactorIteratedIso`: iterated quotient compatibility
  $(X / {\sim_k}) / {\sim_j} \simeq X / {\sim_j}$ ($j \le k$) commuting with factor projections and
  tower transitions.
* `Papers.arxiv_2407_07815.Fiber`, `fiberStruct`, `subsetCubeStruct`,
  `isGroupspace_fiberStruct`, `isKStep_fiberStruct`, `isKErgodic_fiberStruct`,
  `isGroupspace_and_isKStep_and_isKErgodic_fiberStruct`, `isNilspace_fiberStruct`,
  `isGroupspace_and_isKStep_and_isKErgodic_subsetCubeStruct`: fibers of a $k$-step groupspace over
  $X_{k-1}$ ($k \ge 1$), their $k$-step $k$-ergodic groupspace structure, nilspace promotion for
  $k \ge 2$, and subset-form equivalence for $\sim_{k-1}$-classes.
* `Papers.arxiv_2407_07815.faceEquiv_fiberStruct_iff`, `exists_fiber_cube_faceEquiv`,
  `fiberFaceQuotientEquiv`, `fiberFaceQuotientAddEquiv`, `groupspaceIsoFiberStruct`,
  `nonempty_groupspaceIso_fiberStruct`: cross-fiber $\thickapprox_1$ transport of $k$-cubes, the
  canonical additive isomorphism $C^k(F_1) / {\thickapprox_1} \simeq+ C^k(F_2) / {\thickapprox_1}$,
  and the fiber isomorphism theorem ($k \ge 2$).
* `Papers.arxiv_2407_07815.VerticalCube`, `StepStructureGroup`,
  `instAddCommGroupStepStructureGroup`, `fiberFaceQuotientToStepStructureGroup`,
  `HigherStructureGroup`, `instAddCommGroupHigherStructureGroup`,
  `exists_group_iso_characteristicStruct_one`, `nonempty_mulEquiv_of_characteristicStruct_one_iso`,
  `nonempty_groupspaceIso_fiberStruct_higherStructureGroup`,
  `nonempty_addEquiv_higherStructureGroup_of_fiber_iso`: canonical basepoint-free structure groups
  of $k$-step and general groupspaces, fiber models $\mathcal{D}_k(G_k)$, and uniqueness up to
  isomorphism.
* `Papers.arxiv_2407_07815.existsUnique_stepRel_verticalPointCube_mk_eq`, `stepStructureVAdd`,
  `instAddActionStepStructureGroup`, `stepStructureVAdd_eq_fiber_add`,
  `factorProj_stepStructureVAdd`, `stepRel_iff_exists_vadd`, `existsUnique_vadd_eq_of_stepRel`,
  `fiberAddTorsor`, `fiberVAddGroupspaceIso`, `nontrivial_stepStructureGroup_iff_not_isKStep_pred`,
  `exampleCentralExtStruct_two_principalBundle_summary`: canonical basepoint-free principal bundle
  action of `StepStructureGroup` on a $k$-step groupspace ($k \ge 2$), basepoint-independence
  formula, free and transitive action on $\sim_{k-1}$-fibers by groupspace automorphisms, torsor
  structure on every fiber, step-degree nontriviality criterion, and $S_3 \times C_2$ benchmark.

## Source correspondence

* Section 15, opening paragraph iterated tower compatibility (line 1022):
  `stepRel_characteristicStruct_factorProj_iff`, `characteristicFactorIteratedIso`,
  `characteristicFactorIteratedIso_comp_factorProj`,
  `factorTransition_comp_characteristicFactorIteratedIso`.
* Section 15, Lemma 15.1 and Definition 15.2 (lines 1024–1033): `Fiber`,
  `fiberStruct`, `subsetCubeStruct`, `isGroupspace_fiberStruct`, `isKStep_fiberStruct`,
  `isKErgodic_fiberStruct`, `isGroupspace_and_isKStep_and_isKErgodic_fiberStruct`,
  `isNilspace_fiberStruct`, `isGroupspace_and_isKStep_and_isKErgodic_subsetCubeStruct`.
* Section 15, Lemma 15.3 (`\label{eqcubeinfiber}`, lines 1035–1039): `faceEquiv_fiberStruct_iff`,
  `exists_fiber_cube_faceEquiv`.
* Section 15, Theorem 15.4 (`\label{fiberisomorphism}`, lines 1043–1047):
  `fiberFaceQuotientEquiv`, `fiberFaceQuotientAddEquiv`, `groupspaceIsoFiberStruct`,
  `nonempty_groupspaceIso_fiberStruct`, `nonempty_groupspaceIso_subsetCubeStruct`.
* Section 15, Definition 15.5 (`Structure groups of groupspaces`, lines 1049–1052):
  `StepStructureGroup`, `instAddCommGroupStepStructureGroup`,
  `fiberFaceQuotientToStepStructureGroup`, `HigherStructureGroup`,
  `instAddCommGroupHigherStructureGroup`, `exists_group_iso_characteristicStruct_one`,
  `nonempty_mulEquiv_of_characteristicStruct_one_iso`,
  `nonempty_groupspaceIso_fiberStruct_higherStructureGroup`,
  `nonempty_addEquiv_higherStructureGroup_of_fiber_iso`.
* Section 15, principal bundle action and basepoint independence (lines 1054–1055):
  `degreeOneMulLeftTorsor`, `degreeOneMulRightTorsor`,
  `existsUnique_stepRel_verticalPointCube_mk_eq`, `stepStructureVAdd`,
  `instAddActionStepStructureGroup`, `stepStructureVAdd_eq_fiber_add`,
  `factorProj_stepStructureVAdd`, `stepRel_iff_exists_vadd`, `existsUnique_vadd_eq_of_stepRel`,
  `fiberAddTorsor`, `fiberVAddGroupspaceIso`.

## Formalization Notes

None.
-/

@[expose] public section

universe u

namespace Papers.arxiv_2407_07815

/-! ### Iterated quotient compatibility $(X_k) / {\sim_j} \simeq X_j$ -/

private lemma removeNth_faceEmbed_self {m : ℕ} (p : Fin (m + 1)) (b : Fin 2) (x : Cube m) :
    p.removeNth (faceEmbed p b x) = x :=
  funext fun k ↦ faceEmbed_apply_succAbove p b x k

private lemma faceEmbed_apply_removeNth {m : ℕ} (p : Fin (m + 1)) (v : Cube (m + 1)) :
    faceEmbed p (v p) (p.removeNth v) = v := by
  rw [faceEmbed_def]; exact p.insertNth_self_removeNth v

/-- Every groupspace morphism preserves the higher-order equivalence relations $\sim_j$ in every
degree $j \in \mathbb{N}$. -/
theorem IsGroupspaceMorphism.stepRel {X Y : Type*} {C₁ : CubeStructure X} {C₂ : CubeStructure Y}
    {m : X → Y} (hm : IsGroupspaceMorphism C₁ C₂ m) {j : ℕ} {x y : X} (hxy : StepRel C₁ j x y) :
    StepRel C₂ j (m x) (m y) := by
  rcases (stepRel_def C₁ j x y).mp hxy with ⟨c₁, hc₁, c₂, hc₂, hx, hy, hcorner⟩
  exact (stepRel_def C₂ j (m x) (m y)).mpr ⟨m ∘ c₁, hm hc₁, m ∘ c₂, hm hc₂,
    congrArg m hx, congrArg m hy, fun v ↦ congrArg m (hcorner v)⟩

/-- For any groupspace `(X, C)` and $j \le k$, two elements of $X_k = X / {\sim_k}$ are
$\sim_j$-equivalent in $X_k$ if and only if their representatives in $X$ are $\sim_j$-equivalent. -/
@[simp, grind =] theorem stepRel_characteristicStruct_factorProj_iff {X : Type*}
    {C : CubeStructure X} (hC : IsGroupspace C) {j k : ℕ} (hjk : j ≤ k) (x y : X) :
    StepRel (characteristicStruct C hC k) j (factorProj C hC k x) (factorProj C hC k y) ↔
      StepRel C j x y := by
  refine ⟨fun h ↦ ?_, (isGroupspaceMorphism_factorProj C hC k).stepRel⟩
  have heq := (isGroupspaceMorphism_factorTransition hC hjk).eq_of_stepRel
    (hC.isKStep_characteristicStruct j) h
  rwa [factorTransition_factorProj, factorTransition_factorProj, factorProj_eq_iff hC] at heq

/-- For any groupspace `(X, C)` and $j \le k$, two elements $q_1, q_2 \in X_k$ satisfy
$q_1 \sim_j q_2$ in $X_k$ if and only if $\pi_{k,j}(q_1) = \pi_{k,j}(q_2)$ in $X_j$. -/
theorem stepRel_characteristicStruct_iff_factorTransition_eq {X : Type*} {C : CubeStructure X}
    (hC : IsGroupspace C) {j k : ℕ} (hjk : j ≤ k) (q₁ q₂ : CharacteristicFactor C hC k) :
    StepRel (characteristicStruct C hC k) j q₁ q₂ ↔
      factorTransition hC hjk q₁ = factorTransition hC hjk q₂ := by
  obtain ⟨x, rfl⟩ := surjective_factorProj C hC k q₁
  obtain ⟨y, rfl⟩ := surjective_factorProj C hC k q₂
  rw [stepRel_characteristicStruct_factorProj_iff hC hjk, factorTransition_factorProj,
    factorTransition_factorProj, factorProj_eq_iff hC]

/-- Canonical groupspace isomorphism $(X_k) / {\sim_j} \simeq X_j$ for $j \le k$, identifying the
$j$-th characteristic factor of $X_k = X / {\sim_k}$ with $X_j = X / {\sim_j}$. -/
def characteristicFactorIteratedIso {X : Type*} {C : CubeStructure X} (hC : IsGroupspace C)
    {j k : ℕ} (hjk : j ≤ k) :
    GroupspaceIso
      (characteristicStruct (characteristicStruct C hC k)
        (hC.isGroupspace_characteristicStruct k) j)
      (characteristicStruct C hC j) where
  toEquiv :=
    { toFun := factorDescend (hC.isGroupspace_characteristicStruct k)
        (hC.isKStep_characteristicStruct j) (factorTransition hC hjk)
        (isGroupspaceMorphism_factorTransition hC hjk)
      invFun := factorDescend hC
        ((hC.isGroupspace_characteristicStruct k).isKStep_characteristicStruct j)
        (factorProj (characteristicStruct C hC k) (hC.isGroupspace_characteristicStruct k) j ∘
          factorProj C hC k)
        ((isGroupspaceMorphism_factorProj (characteristicStruct C hC k)
          (hC.isGroupspace_characteristicStruct k) j).comp (isGroupspaceMorphism_factorProj C hC k))
      left_inv := by
        intro q₂
        obtain ⟨q₁, rfl⟩ := surjective_factorProj (characteristicStruct C hC k)
          (hC.isGroupspace_characteristicStruct k) j q₂
        obtain ⟨x, rfl⟩ := surjective_factorProj C hC k q₁; rfl
      right_inv := by intro q; obtain ⟨x, rfl⟩ := surjective_factorProj C hC j q; rfl }
  map_cubes n c := by
    let hCk := hC.isGroupspace_characteristicStruct k
    have hto := isGroupspaceMorphism_factorDescend hCk (hC.isKStep_characteristicStruct j)
      (factorTransition hC hjk) (isGroupspaceMorphism_factorTransition hC hjk)
    have hinv := isGroupspaceMorphism_factorDescend hC (hCk.isKStep_characteristicStruct j)
      (factorProj (characteristicStruct C hC k) hCk j ∘ factorProj C hC k)
      ((isGroupspaceMorphism_factorProj (characteristicStruct C hC k) hCk j).comp
        (isGroupspaceMorphism_factorProj C hC k))
    refine ⟨fun hc ↦ ?_, fun hc ↦ hto hc⟩
    dsimp only [Equiv.coe_fn_mk] at hc
    have hpre := hinv hc
    have hcomp :
        factorDescend hC (hCk.isKStep_characteristicStruct j)
            (factorProj (characteristicStruct C hC k) hCk j ∘ factorProj C hC k)
            ((isGroupspaceMorphism_factorProj (characteristicStruct C hC k) hCk j).comp
              (isGroupspaceMorphism_factorProj C hC k)) ∘
          (factorDescend hCk (hC.isKStep_characteristicStruct j) (factorTransition hC hjk)
            (isGroupspaceMorphism_factorTransition hC hjk) ∘ c) = c := funext fun v ↦ by
      obtain ⟨q₁, hq₁⟩ := surjective_factorProj (characteristicStruct C hC k) hCk j (c v)
      obtain ⟨x, rfl⟩ := surjective_factorProj C hC k q₁
      change factorDescend _ _ _ _ (factorDescend _ _ _ _ (c v)) = c v
      rw [← hq₁]; rfl
    rwa [hcomp] at hpre

@[simp, grind =] theorem characteristicFactorIteratedIso_apply_factorProj {X : Type*}
    {C : CubeStructure X} (hC : IsGroupspace C) {j k : ℕ} (hjk : j ≤ k)
    (q : CharacteristicFactor C hC k) :
    (characteristicFactorIteratedIso hC hjk).toEquiv
        (factorProj (characteristicStruct C hC k) (hC.isGroupspace_characteristicStruct k) j q) =
      factorTransition hC hjk q := rfl

@[simp, grind =] theorem characteristicFactorIteratedIso_comp_factorProj {X : Type*}
    {C : CubeStructure X} (hC : IsGroupspace C) {j k : ℕ} (hjk : j ≤ k) :
    (characteristicFactorIteratedIso hC hjk).toEquiv ∘
        factorProj (characteristicStruct C hC k) (hC.isGroupspace_characteristicStruct k) j =
      factorTransition hC hjk := funext fun _ ↦ rfl

@[simp, grind =] theorem characteristicFactorIteratedIso_symm_factorProj {X : Type*}
    {C : CubeStructure X} (hC : IsGroupspace C) {j k : ℕ} (hjk : j ≤ k) (x : X) :
    (characteristicFactorIteratedIso hC hjk).toEquiv.symm (factorProj C hC j x) =
      factorProj (characteristicStruct C hC k) (hC.isGroupspace_characteristicStruct k) j
        (factorProj C hC k x) := rfl

/-- Naturality of `characteristicFactorIteratedIso` with respect to tower transitions: for
$i \le j \le k$, $\pi_{j,i} \circ \mathrm{iso}_{k,j} = \mathrm{iso}_{k,i} \circ
\pi^{(X_k)}_{j,i}$. -/
theorem factorTransition_comp_characteristicFactorIteratedIso {X : Type*} {C : CubeStructure X}
    (hC : IsGroupspace C) {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) :
    factorTransition hC hij ∘ (characteristicFactorIteratedIso hC hjk).toEquiv =
      (characteristicFactorIteratedIso hC (hij.trans hjk)).toEquiv ∘
        factorTransition (hC.isGroupspace_characteristicStruct k) hij := by
  funext q₂
  obtain ⟨q₁, rfl⟩ := surjective_factorProj (characteristicStruct C hC k)
    (hC.isGroupspace_characteristicStruct k) j q₂
  obtain ⟨x, rfl⟩ := surjective_factorProj C hC k q₁; rfl

/-! ### Fibers of a $k$-step groupspace over $X_{k-1}$ -/

/-- The fiber $\pi_{k-1}^{-1}(b) = \{x \in X \mid \pi_{k-1}(x) = b\}$ of `(X, C)` over
$b \in X_{k-1} = X / {\sim_{k-1}}$. -/
abbrev Fiber {X : Type*} (C : CubeStructure X) (hC : IsGroupspace C) (k : ℕ)
    (b : CharacteristicFactor C hC (k - 1)) : Type _ :=
  {x : X // factorProj C hC (k - 1) x = b}

/-- Unfolding formula for `Fiber`. -/
theorem fiber_def {X : Type*} (C : CubeStructure X) (hC : IsGroupspace C) (k : ℕ)
    (b : CharacteristicFactor C hC (k - 1)) :
    Fiber C hC k b = {x : X // factorProj C hC (k - 1) x = b} := rfl

/-- Every preimage $\{x \in X \mid \pi_i(x) = b\}$ is nonempty by surjectivity of $\pi_i$. -/
instance instNonemptyFactorPreimage {X : Type*} (C : CubeStructure X) (hC : IsGroupspace C)
    (i : ℕ) (b : CharacteristicFactor C hC i) : Nonempty {x : X // factorProj C hC i x = b} :=
  let ⟨x, hx⟩ := surjective_factorProj C hC i b; ⟨⟨x, hx⟩⟩

/-- Every fiber `Fiber C hC k b` is nonempty. -/
theorem instNonemptyFiber {X : Type*} (C : CubeStructure X) (hC : IsGroupspace C) (k : ℕ)
    (b : CharacteristicFactor C hC (k - 1)) : Nonempty (Fiber C hC k b) := inferInstance

/-- Any two elements of `Fiber C hC k b` satisfy $x \sim_{k-1} y$ in `C`. -/
theorem stepRel_fiber_elements {X : Type*} {C : CubeStructure X} (hC : IsGroupspace C) {k : ℕ}
    {b : CharacteristicFactor C hC (k - 1)} (x y : Fiber C hC k b) : StepRel C (k - 1) x.1 y.1 :=
  (factorProj_eq_iff hC).mp (x.2.trans y.2.symm)

/-- The inherited cube structure $C^i(F) = \{c \in C^i(X) \mid \forall v, c(v) \in F\}$ on
`Fiber C hC k b`. -/
def fiberStruct {X : Type*} (C : CubeStructure X) (hC : IsGroupspace C) (k : ℕ)
    (b : CharacteristicFactor C hC (k - 1)) : CubeStructure (Fiber C hC k b) where
  cubes i := {c : Cube i → Fiber C hC k b | (Subtype.val ∘ c) ∈ C.cubes i}

/-- Unfolding formula for `fiberStruct`. -/
theorem fiberStruct_def {X : Type*} (C : CubeStructure X) (hC : IsGroupspace C) (k : ℕ)
    (b : CharacteristicFactor C hC (k - 1)) :
    fiberStruct C hC k b =
      { cubes := fun i ↦ {c : Cube i → Fiber C hC k b | (Subtype.val ∘ c) ∈ C.cubes i} } := rfl

@[simp, grind =] theorem mem_fiberStruct_cubes_iff {X : Type*} {C : CubeStructure X}
    {hC : IsGroupspace C} {k i : ℕ} {b : CharacteristicFactor C hC (k - 1)}
    {c : Cube i → Fiber C hC k b} :
    c ∈ (fiberStruct C hC k b).cubes i ↔ (Subtype.val ∘ c) ∈ C.cubes i := Iff.rfl

/-- Inclusion of any fiber `Fiber C hC k b` into `X` is a groupspace morphism. -/
theorem isGroupspaceMorphism_fiberVal {X : Type*} (C : CubeStructure X) (hC : IsGroupspace C)
    (k : ℕ) (b : CharacteristicFactor C hC (k - 1)) :
    IsGroupspaceMorphism (fiberStruct C hC k b) C Subtype.val := fun _ _ hc ↦ hc

/-- The inherited cube structure $C^i(S) = \{c : \{0,1\}^i \to S \mid \mathrm{val} \circ c \in
C^i(X)\}$ on a subset $S \subseteq X$. -/
def subsetCubeStruct {X : Type*} (C : CubeStructure X) (S : Set X) : CubeStructure S where
  cubes i := {c : Cube i → S | (Subtype.val ∘ c) ∈ C.cubes i}

/-- Unfolding formula for `subsetCubeStruct`. -/
theorem subsetCubeStruct_def {X : Type*} (C : CubeStructure X) (S : Set X) :
    subsetCubeStruct C S =
      { cubes := fun i ↦ {c : Cube i → S | (Subtype.val ∘ c) ∈ C.cubes i} } := rfl

@[simp, grind =] theorem mem_subsetCubeStruct_cubes_iff {X : Type*} {C : CubeStructure X}
    {S : Set X} {i : ℕ} {c : Cube i → S} :
    c ∈ (subsetCubeStruct C S).cubes i ↔ (Subtype.val ∘ c) ∈ C.cubes i := Iff.rfl

/-- Canonical isomorphism between `subsetCubeStruct` on the $\sim_{k-1}$-class of $x_0 \in X$ and
`fiberStruct C hC k (factorProj C hC (k - 1) x₀)`. -/
def groupspaceIsoSubsetCubeStructFiberStruct {X : Type*} (C : CubeStructure X)
    (hC : IsGroupspace C) (k : ℕ) (x₀ : X) :
    GroupspaceIso (subsetCubeStruct C {x : X | StepRel C (k - 1) x x₀})
      (fiberStruct C hC k (factorProj C hC (k - 1) x₀)) where
  toEquiv :=
    { toFun := fun x ↦ ⟨x.1, (factorProj_eq_iff hC).mpr x.2⟩
      invFun := fun x ↦ ⟨x.1, (factorProj_eq_iff hC).mp x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  map_cubes _ _ := Iff.rfl

/-- For every groupspace `(X, C)`, integer $k \ge 1$, and $b \in X_{k-1}$, `fiberStruct C hC k b`
is a groupspace. -/
theorem isGroupspace_fiberStruct {X : Type*} {C : CubeStructure X} (hC : IsGroupspace C) {k : ℕ}
    (hk : 1 ≤ k) (b : CharacteristicFactor C hC (k - 1)) :
    IsGroupspace (fiberStruct C hC k b) where
  presheaf _ _ _ _ hϕ hc := hC.presheaf hϕ hc
  ergodicity := Set.eq_univ_of_forall fun c ↦ by
    change Subtype.val ∘ c ∈ C.cubes 1; rw [hC.ergodicity]; trivial
  completion i f hf := by
    by_cases hik : i ≤ k
    · classical
      obtain ⟨a⟩ := instNonemptyFiber C hC k b
      let c : Cube i → Fiber C hC k b := fun v ↦ if hv : v ≠ cubeOne i then f ⟨v, hv⟩ else a
      have hc : c ∈ (fiberStruct C hC k b).cubes i :=
        hC.mem_cubes_of_le_succ_of_forall_stepRel (by omega : i ≤ (k - 1) + 1)
          (hC.const_mem_cubes i a.1) fun v ↦ stepRel_fiber_elements hC (c v) a
      exact ⟨c, hc, fun v ↦ by simp [c, v.2]⟩
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
      have hcornerX : IsCorner C (m + 1) (Subtype.val ∘ f) := by
        rw [isCorner_succ] at hf ⊢; exact fun j ↦ hf j
      obtain ⟨cX, hcX, hcX_ext⟩ := hC.completion (m + 1) (Subtype.val ∘ f) hcornerX
      have hCk1 := hC.isGroupspace_characteristicStruct (k - 1)
      have hstep_m : IsKStep m (characteristicStruct C hC (k - 1)) :=
        (hC.isKStep_characteristicStruct (k - 1)).mono (by omega : k - 1 ≤ m) hCk1
      have hproj_eq : factorProj C hC (k - 1) ∘ cX = Function.const (Cube (m + 1)) b :=
        hstep_m (isGroupspaceMorphism_factorProj C hC (k - 1) hcX)
          (hCk1.const_mem_cubes (m + 1) b) fun v ↦ by
            change factorProj C hC (k - 1) (cX v.1) = b; rw [hcX_ext v]; exact (f v).2
      exact ⟨fun v ↦ ⟨cX v, congrFun hproj_eq v⟩, hcX, fun v ↦ Subtype.ext (hcX_ext v)⟩

/-- Every fiber of a $k$-step cube structure is $k$-step. -/
theorem isKStep_fiberStruct {X : Type*} {C : CubeStructure X} {hC : IsGroupspace C} {k : ℕ}
    (hkS : IsKStep k C) (b : CharacteristicFactor C hC (k - 1)) :
    IsKStep k (fiberStruct C hC k b) := by
  rw [isKStep_def]; intro c₁ c₂ hc₁ hc₂ heq
  have hval := (isKStep_def k C).mp hkS hc₁ hc₂ fun v ↦ congrArg Subtype.val (heq v)
  exact funext fun v ↦ Subtype.ext (congrFun hval v)

/-- For every groupspace `(X, C)`, integer $k \ge 1$, and $b \in X_{k-1}$, `fiberStruct C hC k b`
is $k$-ergodic. -/
theorem isKErgodic_fiberStruct {X : Type*} {C : CubeStructure X} (hC : IsGroupspace C) {k : ℕ}
    (hk : 1 ≤ k) (b : CharacteristicFactor C hC (k - 1)) :
    IsKErgodic k (fiberStruct C hC k b) := by
  rw [isKErgodic_iff_forall]; intro c; obtain ⟨a⟩ := instNonemptyFiber C hC k b
  exact hC.mem_cubes_of_le_succ_of_forall_stepRel (by omega : k ≤ (k - 1) + 1)
    (hC.const_mem_cubes k a.1) fun v ↦ stepRel_fiber_elements hC (c v) a

/-- Every fiber of a $k$-step groupspace ($k \ge 1$) is a $k$-step, $k$-ergodic groupspace under
`fiberStruct`. -/
theorem isGroupspace_and_isKStep_and_isKErgodic_fiberStruct {X : Type*} {C : CubeStructure X}
    (hC : IsGroupspace C) {k : ℕ} (hkS : IsKStep k C) (hk : 1 ≤ k)
    (b : CharacteristicFactor C hC (k - 1)) :
    IsGroupspace (fiberStruct C hC k b) ∧
      IsKStep k (fiberStruct C hC k b) ∧ IsKErgodic k (fiberStruct C hC k b) :=
  ⟨isGroupspace_fiberStruct hC hk b, isKStep_fiberStruct hkS b, isKErgodic_fiberStruct hC hk b⟩

/-- For $k \ge 2$, every fiber `fiberStruct C hC k b` of a $k$-step groupspace is automatically a
nilspace (even when `(X, C)` itself is not a nilspace). -/
theorem isNilspace_fiberStruct {X : Type*} {C : CubeStructure X} (hC : IsGroupspace C) {k : ℕ}
    (hkS : IsKStep k C) (hk : 2 ≤ k) (b : CharacteristicFactor C hC (k - 1)) :
    IsNilspace (fiberStruct C hC k b) :=
  (isGroupspace_fiberStruct hC (Nat.one_le_of_lt hk) b).isNilspace_of_isKStep_isKErgodic
    (isKStep_fiberStruct hkS b) (isKErgodic_fiberStruct hC (Nat.one_le_of_lt hk) b) hk

/-- Subset-form equivalence for $\sim_{k-1}$-classes: for any $k$-step groupspace ($k \ge 1$) and
any equivalence class $F = \{x \in X \mid x \sim_{k-1} x_0\}$, `subsetCubeStruct C F` is a
$k$-step, $k$-ergodic groupspace. -/
theorem isGroupspace_and_isKStep_and_isKErgodic_subsetCubeStruct {X : Type*} {C : CubeStructure X}
    (hC : IsGroupspace C) {k : ℕ} (hkS : IsKStep k C) (hk : 1 ≤ k) {F : Set X}
    (hF : ∃ x₀ : X, F = {x : X | StepRel C (k - 1) x x₀}) :
    IsGroupspace (subsetCubeStruct C F) ∧
      IsKStep k (subsetCubeStruct C F) ∧ IsKErgodic k (subsetCubeStruct C F) := by
  rcases hF with ⟨x₀, rfl⟩
  let iso := (groupspaceIsoSubsetCubeStructFiberStruct C hC k x₀).symm
  exact ⟨iso.isGroupspace (isGroupspace_fiberStruct hC hk _),
    iso.isKStep (isKStep_fiberStruct hkS _), iso.isKErgodic (isKErgodic_fiberStruct hC hk _)⟩

/-! ### Cross-fiber $\thickapprox_1$ transport and the Fiber Isomorphism Theorem -/

/-- Two cubes in the same fiber `Fiber C hC k b` are $i$-face equivalent inside `fiberStruct` if
and only if their underlying cubes in `X` are $i$-face equivalent in `C`. -/
@[simp, grind =] theorem faceEquiv_fiberStruct_iff {X : Type*} {C : CubeStructure X}
    {hC : IsGroupspace C} {k n : ℕ} {b : CharacteristicFactor C hC (k - 1)} (i : Fin (n + 1))
    (c₁ c₂ : Cube n → Fiber C hC k b) :
    FaceEquiv (fiberStruct C hC k b) i c₁ c₂ ↔
      FaceEquiv C i (Subtype.val ∘ c₁) (Subtype.val ∘ c₂) := by
  rw [faceEquiv_def, faceEquiv_def]; constructor
  · rintro ⟨d, hd, h0, h1⟩
    exact ⟨Subtype.val ∘ d, hd, funext fun u ↦ congrArg Subtype.val (congrFun h0 u),
      funext fun u ↦ congrArg Subtype.val (congrFun h1 u)⟩
  · rintro ⟨d, hd, h0, h1⟩
    have hmem : ∀ v : Cube (n + 1), factorProj C hC (k - 1) (d v) = b := fun v ↦ by
      rw [← faceEmbed_apply_removeNth i v]
      rcases Fin.exists_fin_two.mp ⟨v i, rfl⟩ with hv0 | hv1
      · rw [hv0]; change factorProj C hC (k - 1) ((d ∘ faceEmbed i 0) (i.removeNth v)) = b
        rw [← h0]; exact (c₁ (i.removeNth v)).2
      · rw [hv1]; change factorProj C hC (k - 1) ((d ∘ faceEmbed i 1) (i.removeNth v)) = b
        rw [← h1]; exact (c₂ (i.removeNth v)).2
    exact ⟨fun v ↦ ⟨d v, hmem v⟩, hd, funext fun u ↦ Subtype.ext (congrFun h0 u),
      funext fun u ↦ Subtype.ext (congrFun h1 u)⟩

/-- Cross-fiber $\thickapprox_1$ transport: in a $k$-step groupspace ($k \ge 2$), for any two
fibers $F_1, F_2$ over $b_1, b_2 \in X_{k-1}$ and any cube $c_1 \in C^k(F_1)$, there exists a cube
$c_2 \in C^k(F_2)$ whose underlying cube in `X` satisfies $c_1 \thickapprox_1 c_2$. -/
theorem exists_fiber_cube_faceEquiv {X : Type*} {C : CubeStructure X} (hC : IsGroupspace C)
    {k : ℕ} (hkS : IsKStep k C) (hk : 2 ≤ k) (b₁ b₂ : CharacteristicFactor C hC (k - 1))
    {c₁ : Cube k → Fiber C hC k b₁} (hc₁ : c₁ ∈ (fiberStruct C hC k b₁).cubes k) :
    ∃ c₂ ∈ (fiberStruct C hC k b₂).cubes k,
      FaceEquiv C 0 (Subtype.val ∘ c₁) (Subtype.val ∘ c₂) := by
  classical
  by_cases hb : b₁ = b₂
  · subst hb; exact ⟨c₁, hc₁, hC.faceEquiv_refl 0 hc₁⟩
  · have hk1 : 1 ≤ k := Nat.one_le_of_lt hk
    let hG₁ := isGroupspace_fiberStruct hC hk1 b₁
    let hkS₁ := isKStep_fiberStruct hkS b₁
    let hkE₁ := isKErgodic_fiberStruct hC hk1 b₁
    obtain ⟨x₀⟩ := instNonemptyFiber C hC k b₁
    obtain ⟨x₀'⟩ := instNonemptyFiber C hC k b₂
    obtain ⟨x, hx_eqv, _⟩ :=
      existsUnique_faceEquiv_pointCube hG₁ hkS₁ hkE₁ (0 : Fin (k + 1)) x₀ (cubeOne k) c₁
    let qFib : Cube k → Fiber C hC k b₁ := pointCube k x₀ (cubeOne k) x
    let q : Cube k → X := Subtype.val ∘ qFib
    have hq_mem : q ∈ C.cubes k := pointCube_mem_cubes hkE₁ x₀ (cubeOne k) x
    have hc₁_q : FaceEquiv C (0 : Fin (k + 1)) (Subtype.val ∘ c₁) q :=
      hC.faceEquiv_symm ((faceEquiv_fiberStruct_iff (0 : Fin (k + 1)) qFib c₁).mp hx_eqv)
    let f₀ : Cube (k + 1) → X :=
      fun v ↦ if v 0 = 0 then q ((0 : Fin (k + 1)).removeNth v) else x₀'.1
    have hcorner : IsCorner C (k + 1) (fun v : CornerDomain (k + 1) ↦ f₀ v.1) := by
      rw [isCorner_succ]; intro j; refine Fin.cases ?_ (fun j' ↦ ?_) j
      · have hf0 : (fun w : Cube k ↦ f₀ (faceEmbed 0 0 w)) = q := funext fun w ↦ by
          simp only [f₀, faceEmbed_apply_self, ↓reduceIte, removeNth_faceEmbed_self]
        rwa [hf0]
      · let g₁ : Cube 1 → X := fun z ↦ if z 0 = 0 then x₀.1 else x₀'.1
        have hg_proj : g₁ ∘ prefixProj hk1 ∈ C.cubes k :=
          hC.presheaf (isGroupspaceCubeMorphism_prefixProj hk1) (hC.ergodicity ▸ Set.mem_univ g₁)
        have hsucc : (fun w : Cube k ↦ f₀ (faceEmbed j'.succ 0 w)) = g₁ ∘ prefixProj hk1 := by
          funext w
          have hsa0 : j'.succ.succAbove ⟨0, hk1⟩ = (0 : Fin (k + 1)) :=
            Fin.succAbove_of_castSucc_lt j'.succ ⟨0, hk1⟩ (Fin.lt_def.mpr (Nat.succ_pos j'.val))
          have hcoord0 : faceEmbed j'.succ 0 w 0 = w ⟨0, hk1⟩ := by
            rw [← hsa0, faceEmbed_apply_succAbove]
          have hne_one : (0 : Fin (k + 1)).removeNth (faceEmbed j'.succ 0 w) ≠ cubeOne k := by
            intro hone; have hj' := congrFun hone j'
            simp only [Fin.removeNth_apply, Fin.succAbove_zero, faceEmbed_apply_self,
              cubeOne_apply] at hj'
            exact absurd hj' (by decide)
          have hq_val : q ((0 : Fin (k + 1)).removeNth (faceEmbed j'.succ 0 w)) = x₀.1 :=
            congrArg Subtype.val (pointCube_apply_of_ne k x₀ x hne_one)
          change (if faceEmbed j'.succ 0 w 0 = 0 then
              q ((0 : Fin (k + 1)).removeNth (faceEmbed j'.succ 0 w)) else x₀'.1) =
            if prefixProj hk1 w 0 = 0 then x₀.1 else x₀'.1
          rw [hcoord0, hq_val, prefixProj_apply]; rfl
        rwa [hsucc]
    obtain ⟨c, hc, hc_ext⟩ := hC.completion (k + 1) (fun v ↦ f₀ v.1) hcorner
    have hCk1 := hC.isGroupspace_characteristicStruct (k - 1)
    have hstep_k : IsKStep k (characteristicStruct C hC (k - 1)) :=
      (hC.isKStep_characteristicStruct (k - 1)).mono (by omega : k - 1 ≤ k) hCk1
    let bOne : Cube 1 → CharacteristicFactor C hC (k - 1) := fun z ↦ if z 0 = 0 then b₁ else b₂
    let bCube : Cube (k + 1) → CharacteristicFactor C hC (k - 1) :=
      bOne ∘ prefixProj (Nat.le_add_left 1 k)
    have hbCube : bCube ∈ (characteristicStruct C hC (k - 1)).cubes (k + 1) :=
      hCk1.presheaf (isGroupspaceCubeMorphism_prefixProj (Nat.le_add_left 1 k))
        (hCk1.ergodicity ▸ Set.mem_univ bOne)
    have hproj_eq : factorProj C hC (k - 1) ∘ c = bCube := by
      refine hstep_k (isGroupspaceMorphism_factorProj C hC (k - 1) hc) hbCube fun v ↦ ?_
      change factorProj C hC (k - 1) (c v.1) = if v.1 0 = 0 then b₁ else b₂
      rw [hc_ext v]; dsimp only [f₀]; split_ifs with hv0
      · exact (qFib ((0 : Fin (k + 1)).removeNth v.1)).2
      · exact x₀'.2
    have hb₂_mem : ∀ u : Cube k, factorProj C hC (k - 1) (c (faceEmbed 0 1 u)) = b₂ := fun u ↦ by
      simpa [bCube, bOne] using congrFun hproj_eq (faceEmbed 0 1 u)
    let c₂ : Cube k → Fiber C hC k b₂ := fun u ↦ ⟨c (faceEmbed 0 1 u), hb₂_mem u⟩
    have hc₂ : c₂ ∈ (fiberStruct C hC k b₂).cubes k :=
      hC.presheaf (isGroupspaceCubeMorphism_faceEmbed 0 1) hc
    have hq_c₂ : FaceEquiv C (0 : Fin (k + 1)) q (Subtype.val ∘ c₂) := by
      refine (faceEquiv_def C (0 : Fin (k + 1)) q (Subtype.val ∘ c₂)).mpr ⟨c, hc, ?_, rfl⟩
      funext u; have hu := hc_ext ⟨faceEmbed 0 0 u, faceEmbed_zero_ne_cubeOne 0 u⟩
      simp only [f₀, faceEmbed_apply_self, ↓reduceIte, removeNth_faceEmbed_self] at hu
      exact hu.symm
    exact ⟨c₂, hc₂, hC.faceEquiv_trans hc₁_q hq_c₂⟩

/-! ### Canonical vertical-cube structure group and fiber face-quotient isomorphisms -/

/-- A vertical $k$-cube in `(X, C)`: a cube $c \in C^k(X)$ whose vertices all lie in a single
$\sim_{k-1}$-equivalence class ($c(v) \sim_{k-1} c(0^k)$ for all $v \in \{0,1\}^k$). -/
abbrev VerticalCube {X : Type*} (C : CubeStructure X) (k : ℕ) : Type _ :=
  {c : Cube k → X // c ∈ C.cubes k ∧ ∀ v : Cube k, StepRel C (k - 1) (c v) (c (cubeZero k))}

/-- Unfolding formula for `VerticalCube`. -/
theorem verticalCube_def {X : Type*} (C : CubeStructure X) (k : ℕ) :
    VerticalCube C k =
      {c : Cube k → X //
        c ∈ C.cubes k ∧ ∀ v : Cube k, StepRel C (k - 1) (c v) (c (cubeZero k))} := rfl

/-- The face equivalence relation $c_1 \thickapprox_1 c_2$ restricted to `VerticalCube C k`. -/
def VerticalFaceEquiv {X : Type*} (C : CubeStructure X) (k : ℕ)
    (c₁ c₂ : VerticalCube C k) : Prop := FaceEquiv C 0 c₁.1 c₂.1

/-- Unfolding formula for `VerticalFaceEquiv`. -/
theorem verticalFaceEquiv_def {X : Type*} (C : CubeStructure X) (k : ℕ)
    (c₁ c₂ : VerticalCube C k) : VerticalFaceEquiv C k c₁ c₂ ↔ FaceEquiv C 0 c₁.1 c₂.1 := Iff.rfl

/-- `VerticalFaceEquiv C k` is an equivalence relation on `VerticalCube C k`. -/
theorem IsGroupspace.equivalence_verticalFaceEquiv {X : Type*} {C : CubeStructure X}
    (hC : IsGroupspace C) (k : ℕ) : Equivalence (VerticalFaceEquiv C k) where
  refl c := hC.faceEquiv_refl 0 c.2.1
  symm h := hC.faceEquiv_symm h
  trans h₁₂ h₂₃ := hC.faceEquiv_trans h₁₂ h₂₃

/-- The setoid on `VerticalCube C k` induced by `FaceEquiv C (0 : Fin (k + 1))`. -/
def verticalFaceSetoid {X : Type*} (C : CubeStructure X) (hC : IsGroupspace C) (k : ℕ) :
    Setoid (VerticalCube C k) := ⟨VerticalFaceEquiv C k, hC.equivalence_verticalFaceEquiv k⟩

/-- Canonical basepoint-free and fiber-choice-free abelian structure group of a $k$-step groupspace
`(X, C)` ($k \ge 2$), defined as the quotient of vertical $k$-cubes modulo
`FaceEquiv C (0 : Fin (k + 1))`. -/
def StepStructureGroup {X : Type*} (C : CubeStructure X) (hC : IsGroupspace C) {k : ℕ} :
    IsKStep k C → 2 ≤ k → Type _ := fun _ _ ↦ Quotient (verticalFaceSetoid C hC k)

/-- Unfolding formula for `StepStructureGroup`. -/
theorem stepStructureGroup_def {X : Type*} (C : CubeStructure X) (hC : IsGroupspace C) {k : ℕ}
    (hkS : IsKStep k C) (hk : 2 ≤ k) :
    StepStructureGroup C hC hkS hk = Quotient (verticalFaceSetoid C hC k) := rfl

/-- Canonical quotient map sending a vertical $k$-cube to its class in `StepStructureGroup`. -/
def stepStructureMk {X : Type*} {C : CubeStructure X} (hC : IsGroupspace C) {k : ℕ}
    (hkS : IsKStep k C) (hk : 2 ≤ k) (c : VerticalCube C k) : StepStructureGroup C hC hkS hk :=
  Quotient.mk (verticalFaceSetoid C hC k) c

@[simp, grind =] theorem stepStructureMk_eq_iff {X : Type*} {C : CubeStructure X}
    (hC : IsGroupspace C) {k : ℕ} (hkS : IsKStep k C) (hk : 2 ≤ k) (c₁ c₂ : VerticalCube C k) :
    stepStructureMk hC hkS hk c₁ = stepStructureMk hC hkS hk c₂ ↔ FaceEquiv C 0 c₁.1 c₂.1 :=
  Quotient.eq

/-- Canonical embedding of a fiber $k$-cube $c \in C^k(F_b)$ as a `VerticalCube C k`. -/
def fiberCubeToVerticalCube {X : Type*} {C : CubeStructure X} (hC : IsGroupspace C) {k : ℕ}
    {b : CharacteristicFactor C hC (k - 1)} (c : (fiberStruct C hC k b).cubes k) :
    VerticalCube C k :=
  ⟨Subtype.val ∘ c.1, c.2, fun v ↦ stepRel_fiber_elements hC (c.1 v) (c.1 (cubeZero k))⟩

@[simp, grind =] theorem coe_fiberCubeToVerticalCube {X : Type*} {C : CubeStructure X}
    (hC : IsGroupspace C) {k : ℕ} {b : CharacteristicFactor C hC (k - 1)}
    (c : (fiberStruct C hC k b).cubes k) :
    (fiberCubeToVerticalCube hC c).1 = Subtype.val ∘ c.1 := rfl

/-- Canonical bijection $Y_b = C^k(F_b) / {\thickapprox_1} \simeq \mathrm{StepStructureGroup}$ for
each fiber $b \in X_{k-1}$ of a $k$-step groupspace ($k \ge 2$). -/
noncomputable def fiberFaceQuotientToStepStructureEquiv {X : Type*} {C : CubeStructure X}
    (hC : IsGroupspace C) {k : ℕ} (hkS : IsKStep k C) (hk : 2 ≤ k)
    (b : CharacteristicFactor C hC (k - 1)) :
    FaceQuotient (isGroupspace_fiberStruct hC (Nat.one_le_of_lt hk) b) k 0 ≃
      StepStructureGroup C hC hkS hk :=
  let hGb := isGroupspace_fiberStruct hC (Nat.one_le_of_lt hk) b
  Equiv.ofBijective
    (Quotient.map (fiberCubeToVerticalCube hC) fun c₁ c₂ h ↦
      (faceEquiv_fiberStruct_iff 0 c₁.1 c₂.1).mp h)
    ⟨by
      intro q₁ q₂ h; obtain ⟨c₁, rfl⟩ := Quotient.exists_rep q₁
      obtain ⟨c₂, rfl⟩ := Quotient.exists_rep q₂
      exact (faceQuotient_mk_eq_iff hGb 0 c₁ c₂).mpr
        ((faceEquiv_fiberStruct_iff 0 c₁.1 c₂.1).mpr
          ((stepStructureMk_eq_iff hC hkS hk _ _).mp h)),
     by
      intro a; obtain ⟨c, rfl⟩ := Quotient.exists_rep a
      let b' : CharacteristicFactor C hC (k - 1) := factorProj C hC (k - 1) (c.1 (cubeZero k))
      let c' : Cube k → Fiber C hC k b' := fun v ↦ ⟨c.1 v, (factorProj_eq_iff hC).mpr (c.2.2 v)⟩
      have hc' : c' ∈ (fiberStruct C hC k b').cubes k := c.2.1
      obtain ⟨c₂, hc₂, heqv⟩ := exists_fiber_cube_faceEquiv hC hkS hk b' b hc'
      exact ⟨Quotient.mk (faceEquivSetoid hGb k 0) ⟨c₂, hc₂⟩,
        (stepStructureMk_eq_iff hC hkS hk _ c).mpr (hC.faceEquiv_symm heqv)⟩⟩

@[simp, grind =] theorem fiberFaceQuotientToStepStructureEquiv_mk {X : Type*} {C : CubeStructure X}
    (hC : IsGroupspace C) {k : ℕ} (hkS : IsKStep k C) (hk : 2 ≤ k)
    (b : CharacteristicFactor C hC (k - 1)) (c : (fiberStruct C hC k b).cubes k) :
    fiberFaceQuotientToStepStructureEquiv hC hkS hk b
        (Quotient.mk (faceEquivSetoid (isGroupspace_fiberStruct hC (Nat.one_le_of_lt hk) b) k 0)
          c) = stepStructureMk hC hkS hk (fiberCubeToVerticalCube hC c) := rfl

/-- Canonical bijection $\phi : Y_{b_1} \simeq Y_{b_2}$ between the $\thickapprox_1$ face quotients
of any two fibers $b_1, b_2 \in X_{k-1}$, characterized by $\phi(\llbracket c_1 \rrbracket) =
\llbracket c_2 \rrbracket \iff c_1 \thickapprox_1 c_2$ in $C^k(X)$. -/
noncomputable def fiberFaceQuotientEquiv {X : Type*} {C : CubeStructure X} (hC : IsGroupspace C)
    {k : ℕ} (hkS : IsKStep k C) (hk : 2 ≤ k) (b₁ b₂ : CharacteristicFactor C hC (k - 1)) :
    FaceQuotient (isGroupspace_fiberStruct hC (Nat.one_le_of_lt hk) b₁) k 0 ≃
      FaceQuotient (isGroupspace_fiberStruct hC (Nat.one_le_of_lt hk) b₂) k 0 :=
  (fiberFaceQuotientToStepStructureEquiv hC hkS hk b₁).trans
    (fiberFaceQuotientToStepStructureEquiv hC hkS hk b₂).symm

/-- Explicit characterization of `fiberFaceQuotientEquiv`: $\phi(\llbracket c_1 \rrbracket) =
\llbracket c_2 \rrbracket \iff \mathrm{val} \circ c_1 \thickapprox_1 \mathrm{val} \circ c_2$. -/
@[simp, grind =] theorem fiberFaceQuotientEquiv_mk_eq_iff {X : Type*} {C : CubeStructure X}
    (hC : IsGroupspace C) {k : ℕ} (hkS : IsKStep k C) (hk : 2 ≤ k)
    (b₁ b₂ : CharacteristicFactor C hC (k - 1))
    (c₁ : (fiberStruct C hC k b₁).cubes k) (c₂ : (fiberStruct C hC k b₂).cubes k) :
    fiberFaceQuotientEquiv hC hkS hk b₁ b₂
        (Quotient.mk (faceEquivSetoid (isGroupspace_fiberStruct hC (Nat.one_le_of_lt hk) b₁) k 0)
          c₁) =
      (Quotient.mk (faceEquivSetoid (isGroupspace_fiberStruct hC (Nat.one_le_of_lt hk) b₂) k 0)
        c₂ : FaceQuotient (isGroupspace_fiberStruct hC (Nat.one_le_of_lt hk) b₂) k 0) ↔
      FaceEquiv C 0 (Subtype.val ∘ c₁.1) (Subtype.val ∘ c₂.1) := by
  let hG₁ := isGroupspace_fiberStruct hC (Nat.one_le_of_lt hk) b₁
  let hG₂ := isGroupspace_fiberStruct hC (Nat.one_le_of_lt hk) b₂
  let q₁ : FaceQuotient hG₁ k 0 := Quotient.mk (faceEquivSetoid hG₁ k 0) c₁
  let q₂ : FaceQuotient hG₂ k 0 := Quotient.mk (faceEquivSetoid hG₂ k 0) c₂
  change (fiberFaceQuotientToStepStructureEquiv hC hkS hk b₂).symm
      (fiberFaceQuotientToStepStructureEquiv hC hkS hk b₁ q₁) = q₂ ↔ _
  rw [Equiv.symm_apply_eq, fiberFaceQuotientToStepStructureEquiv_mk,
    fiberFaceQuotientToStepStructureEquiv_mk, stepStructureMk_eq_iff]; rfl

/-- `fiberFaceQuotientEquiv` intertwines `faceQuotientOp` along every coordinate $j \in [k]$. -/
theorem fiberFaceQuotientEquiv_faceQuotientOp {X : Type*} {C : CubeStructure X}
    (hC : IsGroupspace C) {k : ℕ} (hkS : IsKStep k C) (hk : 2 ≤ k)
    (b₁ b₂ : CharacteristicFactor C hC (k - 1)) (j : Fin k)
    (q₁ q₁' : FaceQuotient (isGroupspace_fiberStruct hC (Nat.one_le_of_lt hk) b₁) k 0) :
    let hG₁ := isGroupspace_fiberStruct hC (Nat.one_le_of_lt hk) b₁
    let hG₂ := isGroupspace_fiberStruct hC (Nat.one_le_of_lt hk) b₂
    let hkE₁ := isKErgodic_fiberStruct hC (Nat.one_le_of_lt hk) b₁
    let hkE₂ := isKErgodic_fiberStruct hC (Nat.one_le_of_lt hk) b₂
    fiberFaceQuotientEquiv hC hkS hk b₁ b₂ (faceQuotientOp hG₁ hkE₁ 0 j q₁ q₁') =
      faceQuotientOp hG₂ hkE₂ 0 j
        (fiberFaceQuotientEquiv hC hkS hk b₁ b₂ q₁)
        (fiberFaceQuotientEquiv hC hkS hk b₁ b₂ q₁') := by
  let hG₁ := isGroupspace_fiberStruct hC (Nat.one_le_of_lt hk) b₁
  let hG₂ := isGroupspace_fiberStruct hC (Nat.one_le_of_lt hk) b₂
  let hkE₁ := isKErgodic_fiberStruct hC (Nat.one_le_of_lt hk) b₁
  let hkE₂ := isKErgodic_fiberStruct hC (Nat.one_le_of_lt hk) b₂
  let ϕ := fiberFaceQuotientEquiv hC hkS hk b₁ b₂
  obtain ⟨c₁₁, rfl⟩ := Quotient.exists_rep q₁
  obtain ⟨c₁₂, rfl, hcomp₁⟩ := exists_rep_areComposable hG₁ hkE₁ 0 j c₁₁.1 q₁'
  obtain ⟨c₂₁, hc₂₁⟩ := Quotient.exists_rep (ϕ (Quotient.mk (faceEquivSetoid hG₁ k 0) c₁₁))
  obtain ⟨c₂₂, hc₂₂, hcomp₂⟩ :=
    exists_rep_areComposable hG₂ hkE₂ 0 j c₂₁.1 (ϕ (Quotient.mk (faceEquivSetoid hG₁ k 0) c₁₂))
  have heqv₁ := (fiberFaceQuotientEquiv_mk_eq_iff hC hkS hk b₁ b₂ c₁₁ c₂₁).mp hc₂₁.symm
  have heqv₂ := (fiberFaceQuotientEquiv_mk_eq_iff hC hkS hk b₁ b₂ c₁₂ c₂₂).mp hc₂₂.symm
  have hcompX₁ : AreComposable j (Subtype.val ∘ c₁₁.1) (Subtype.val ∘ c₁₂.1) :=
    (areComposable_def j _ _).mpr fun v ↦
      congrArg Subtype.val ((areComposable_def j c₁₁.1 c₁₂.1).mp hcomp₁ v)
  have hcompX₂ : AreComposable j (Subtype.val ∘ c₂₁.1) (Subtype.val ∘ c₂₂.1) :=
    (areComposable_def j _ _).mpr fun v ↦
      congrArg Subtype.val ((areComposable_def j c₂₁.1 c₂₂.1).mp hcomp₂ v)
  have hval₁ : Subtype.val ∘ cubeCompose j c₁₁.1 c₁₂.1 =
      cubeCompose j (Subtype.val ∘ c₁₁.1) (Subtype.val ∘ c₁₂.1) :=
    funext fun v ↦ by by_cases hv : v j = 0 <;> simp [hv]
  have hval₂ : Subtype.val ∘ cubeCompose j c₂₁.1 c₂₂.1 =
      cubeCompose j (Subtype.val ∘ c₂₁.1) (Subtype.val ∘ c₂₂.1) :=
    funext fun v ↦ by by_cases hv : v j = 0 <;> simp [hv]
  change ϕ (faceQuotientOp hG₁ hkE₁ 0 j _ _) = faceQuotientOp hG₂ hkE₂ 0 j (ϕ _) (ϕ _)
  rw [faceQuotientOp_mk_eq hG₁ hkE₁ 0 j c₁₁ c₁₂ hcomp₁, ← hc₂₁, ← hc₂₂,
    faceQuotientOp_mk_eq hG₂ hkE₂ 0 j c₂₁ c₂₂ hcomp₂]
  refine (fiberFaceQuotientEquiv_mk_eq_iff hC hkS hk b₁ b₂ _ _).mpr ?_
  dsimp only; rw [hval₁, hval₂]
  exact hC.faceEquiv_cubeCompose 0 j hcompX₁ hcompX₂ heqv₁ heqv₂

/-- Canonical `AddCommGroup` structure on `FaceQuotient` of a fiber $F_b$ ($k \ge 2$). -/
@[instance_reducible] noncomputable def fiberFaceQuotientAddCommGroupInst {X : Type*}
    {C : CubeStructure X} (hC : IsGroupspace C) {k : ℕ} (hkS : IsKStep k C) (hk : 2 ≤ k)
    (b : CharacteristicFactor C hC (k - 1)) :
    AddCommGroup (FaceQuotient (isGroupspace_fiberStruct hC (Nat.one_le_of_lt hk) b) k 0) :=
  faceQuotientAddCommGroup (isGroupspace_fiberStruct hC (Nat.one_le_of_lt hk) b)
    (isKStep_fiberStruct hkS b) (isKErgodic_fiberStruct hC (Nat.one_le_of_lt hk) b) hk 0

/-- Canonical additive group isomorphism $\phi : Y_{b_1} \simeq+ Y_{b_2}$ between the abelian groups
`faceQuotientAddCommGroup` on any two fibers $b_1, b_2 \in X_{k-1}$ ($k \ge 2$). -/
noncomputable def fiberFaceQuotientAddEquiv {X : Type*} {C : CubeStructure X} (hC : IsGroupspace C)
    {k : ℕ} (hkS : IsKStep k C) (hk : 2 ≤ k) (b₁ b₂ : CharacteristicFactor C hC (k - 1)) :
    let _inst₁ := fiberFaceQuotientAddCommGroupInst hC hkS hk b₁
    let _inst₂ := fiberFaceQuotientAddCommGroupInst hC hkS hk b₂
    FaceQuotient (isGroupspace_fiberStruct hC (Nat.one_le_of_lt hk) b₁) k 0 ≃+
      FaceQuotient (isGroupspace_fiberStruct hC (Nat.one_le_of_lt hk) b₂) k 0 :=
  let _inst₁ := fiberFaceQuotientAddCommGroupInst hC hkS hk b₁
  let _inst₂ := fiberFaceQuotientAddCommGroupInst hC hkS hk b₂
  { toEquiv := fiberFaceQuotientEquiv hC hkS hk b₁ b₂
    map_add' := by exact fiberFaceQuotientEquiv_faceQuotientOp hC hkS hk b₁ b₂ ⟨0, by omega⟩ }

/-- Explicit groupspace isomorphism between `fiberStruct C hC k b₁` and `fiberStruct C hC k b₂`
determined by basepoints $x_1 \in F_{b_1}$ and $x_2 \in F_{b_2}$ ($k \ge 2$). -/
noncomputable def groupspaceIsoFiberStruct {X : Type*} {C : CubeStructure X} (hC : IsGroupspace C)
    {k : ℕ} (hkS : IsKStep k C) (hk : 2 ≤ k) {b₁ b₂ : CharacteristicFactor C hC (k - 1)}
    (x₁ : Fiber C hC k b₁) (x₂ : Fiber C hC k b₂) :
    GroupspaceIso (fiberStruct C hC k b₁) (fiberStruct C hC k b₂) :=
  let _inst₁ := fiberFaceQuotientAddCommGroupInst hC hkS hk b₁
  let _inst₂ := fiberFaceQuotientAddCommGroupInst hC hkS hk b₂
  ((groupspaceIsoHigherDegreeFaceQuotient (isGroupspace_fiberStruct hC (Nat.one_le_of_lt hk) b₁)
      (isKStep_fiberStruct hkS b₁) (isKErgodic_fiberStruct hC (Nat.one_le_of_lt hk) b₁) hk 0
      x₁).trans
    (groupspaceIsoHigherDegreeOfAddEquiv (fiberFaceQuotientAddEquiv hC hkS hk b₁ b₂) k)).trans
    (groupspaceIsoHigherDegreeFaceQuotient (isGroupspace_fiberStruct hC (Nat.one_le_of_lt hk) b₂)
      (isKStep_fiberStruct hkS b₂) (isKErgodic_fiberStruct hC (Nat.one_le_of_lt hk) b₂) hk 0
      x₂).symm

/-- Fiber Isomorphism Theorem: in any $k$-step groupspace `(X, C)` with $k \ge 2$, any two fibers
over $X_{k-1}$ are isomorphic as groupspaces. -/
theorem nonempty_groupspaceIso_fiberStruct {X : Type*} {C : CubeStructure X} (hC : IsGroupspace C)
    {k : ℕ} (hkS : IsKStep k C) (hk : 2 ≤ k) (b₁ b₂ : CharacteristicFactor C hC (k - 1)) :
    Nonempty (GroupspaceIso (fiberStruct C hC k b₁) (fiberStruct C hC k b₂)) :=
  let ⟨x₁⟩ := instNonemptyFiber C hC k b₁; let ⟨x₂⟩ := instNonemptyFiber C hC k b₂
  ⟨groupspaceIsoFiberStruct hC hkS hk x₁ x₂⟩

/-- Subset-form Fiber Isomorphism Theorem: for $k \ge 2$ in a $k$-step groupspace, any two
$\sim_{k-1}$-equivalence classes $F_1, F_2 \subseteq X$ carry isomorphic inherited groupspace
structures. -/
theorem nonempty_groupspaceIso_subsetCubeStruct {X : Type*} {C : CubeStructure X}
    (hC : IsGroupspace C) {k : ℕ} (hkS : IsKStep k C) (hk : 2 ≤ k) {F₁ F₂ : Set X}
    (hF₁ : ∃ x₁ : X, F₁ = {x : X | StepRel C (k - 1) x x₁})
    (hF₂ : ∃ x₂ : X, F₂ = {x : X | StepRel C (k - 1) x x₂}) :
    Nonempty (GroupspaceIso (subsetCubeStruct C F₁) (subsetCubeStruct C F₂)) := by
  rcases hF₁ with ⟨x₁, rfl⟩; rcases hF₂ with ⟨x₂, rfl⟩
  obtain ⟨iso⟩ := nonempty_groupspaceIso_fiberStruct hC hkS hk
    (factorProj C hC (k - 1) x₁) (factorProj C hC (k - 1) x₂)
  exact ⟨((groupspaceIsoSubsetCubeStructFiberStruct C hC k x₁).trans iso).trans
    (groupspaceIsoSubsetCubeStructFiberStruct C hC k x₂).symm⟩

/-! ### Canonical `AddCommGroup` structure on `StepStructureGroup` -/

/-- Constant $k$-cube in `X` packaged as a `VerticalCube C k`. -/
def verticalConstCube {X : Type*} (C : CubeStructure X) (hC : IsGroupspace C) (k : ℕ) (x : X) :
    VerticalCube C k :=
  ⟨Function.const (Cube k) x, hC.const_mem_cubes k x, fun _ ↦ hC.stepRel_refl (k - 1) x⟩

/-- Reflection of a vertical $k$-cube along coordinate $j \in [k]$. -/
def verticalReflectCube {X : Type*} {C : CubeStructure X} (hC : IsGroupspace C) {k : ℕ}
    (c : VerticalCube C k) (j : Fin k) : VerticalCube C k :=
  ⟨c.1 ∘ cubeReflect j, hC.presheaf (isGroupspaceCubeMorphism_cubeReflect j) c.2.1,
    fun v ↦ hC.stepRel_trans (c.2.2 (cubeReflect j v)) (c.2.2 (cubeReflect j (cubeZero k))).symm⟩

private lemma faceEquiv_zero_const_const {X : Type*} {C : CubeStructure X} (hC : IsGroupspace C)
    (k : ℕ) (x₁ x₂ : X) : FaceEquiv C 0 (Function.const (Cube k) x₁) (Function.const (Cube k) x₂) :=
  let g₁ : Cube 1 → X := fun z ↦ if z 0 = 0 then x₁ else x₂
  let d : Cube (k + 1) → X := g₁ ∘ prefixProj (Nat.le_add_left 1 k)
  (faceEquiv_def C 0 _ _).mpr ⟨d,
    hC.presheaf (isGroupspaceCubeMorphism_prefixProj (Nat.le_add_left 1 k))
      (hC.ergodicity ▸ Set.mem_univ g₁),
    funext fun _ ↦ by simp [d, g₁], funext fun _ ↦ by simp [d, g₁]⟩

/-- Canonical basepoint-free and fiber-choice-free `AddCommGroup` instance on
`StepStructureGroup C hC hkS hk`. -/
noncomputable instance instAddCommGroupStepStructureGroup {X : Type*} {C : CubeStructure X}
    (hC : IsGroupspace C) {k : ℕ} (hkS : IsKStep k C) (hk : 2 ≤ k) :
    AddCommGroup (StepStructureGroup C hC hkS hk) :=
  let b₀ : CharacteristicFactor C hC (k - 1) :=
    factorProj C hC (k - 1) (Classical.choice hC.nonempty)
  let _inst₀ := fiberFaceQuotientAddCommGroupInst hC hkS hk b₀
  let α₀ := fiberFaceQuotientToStepStructureEquiv hC hkS hk b₀
  let _instAdd : Add (StepStructureGroup C hC hkS hk) := ⟨fun a₁ a₂ ↦ α₀ (α₀.symm a₁ + α₀.symm a₂)⟩
  let _instZero : Zero (StepStructureGroup C hC hkS hk) := ⟨α₀ 0⟩
  let _instNeg : Neg (StepStructureGroup C hC hkS hk) := ⟨fun a ↦ α₀ (-α₀.symm a)⟩
  { add := fun a₁ a₂ ↦ α₀ (α₀.symm a₁ + α₀.symm a₂)
    zero := α₀ 0
    neg := fun a ↦ α₀ (-α₀.symm a)
    nsmul := nsmulRec
    zsmul := zsmulRec
    add_assoc := by
      intro a₁ a₂ a₃
      change α₀ (α₀.symm (α₀ (α₀.symm a₁ + α₀.symm a₂)) + α₀.symm a₃) =
        α₀ (α₀.symm a₁ + α₀.symm (α₀ (α₀.symm a₂ + α₀.symm a₃)))
      rw [α₀.symm_apply_apply, α₀.symm_apply_apply]
      exact congrArg α₀ (add_assoc (α₀.symm a₁) (α₀.symm a₂) (α₀.symm a₃))
    zero_add := by
      intro a; change α₀ (α₀.symm (α₀ 0) + α₀.symm a) = a
      rw [α₀.symm_apply_apply, zero_add, α₀.apply_symm_apply]
    add_zero := by
      intro a; change α₀ (α₀.symm a + α₀.symm (α₀ 0)) = a
      rw [α₀.symm_apply_apply, add_zero, α₀.apply_symm_apply]
    neg_add_cancel := by
      intro a; change α₀ (α₀.symm (α₀ (-α₀.symm a)) + α₀.symm a) = α₀ 0
      rw [α₀.symm_apply_apply, neg_add_cancel]
    add_comm := fun a₁ a₂ ↦ congrArg α₀ (add_comm (α₀.symm a₁) (α₀.symm a₂)) }

/-- Canonical additive group isomorphism $\alpha_b : Y_b = C^k(F_b) / {\thickapprox_1} \simeq+
\mathrm{StepStructureGroup}$ for every fiber $b \in X_{k-1}$ ($k \ge 2$). -/
noncomputable def fiberFaceQuotientToStepStructureGroup {X : Type*} {C : CubeStructure X}
    (hC : IsGroupspace C) {k : ℕ} (hkS : IsKStep k C) (hk : 2 ≤ k)
    (b : CharacteristicFactor C hC (k - 1)) :
    let _instb := fiberFaceQuotientAddCommGroupInst hC hkS hk b
    FaceQuotient (isGroupspace_fiberStruct hC (Nat.one_le_of_lt hk) b) k 0 ≃+
      StepStructureGroup C hC hkS hk :=
  let _instb := fiberFaceQuotientAddCommGroupInst hC hkS hk b
  let αb := fiberFaceQuotientToStepStructureEquiv hC hkS hk b
  { toEquiv := αb
    map_add' := by
      intro q₁ q₂
      let b₀ := factorProj C hC (k - 1) (Classical.choice hC.nonempty)
      let _inst₀ := fiberFaceQuotientAddCommGroupInst hC hkS hk b₀
      let α₀ := fiberFaceQuotientToStepStructureEquiv hC hkS hk b₀
      let ϕ := fiberFaceQuotientAddEquiv hC hkS hk b b₀
      have hϕ₁ : α₀.symm (αb q₁) = ϕ q₁ := rfl
      have hϕ₂ : α₀.symm (αb q₂) = ϕ q₂ := rfl
      change αb (q₁ + q₂) = α₀ (α₀.symm (αb q₁) + α₀.symm (αb q₂))
      rw [hϕ₁, hϕ₂, ← map_add ϕ]; exact (α₀.apply_symm_apply (αb (q₁ + q₂))).symm }

theorem fiberFaceQuotientToStepStructureGroup_toEquiv {X : Type*} {C : CubeStructure X}
    (hC : IsGroupspace C) {k : ℕ} (hkS : IsKStep k C) (hk : 2 ≤ k)
    (b : CharacteristicFactor C hC (k - 1)) :
    let _instb := fiberFaceQuotientAddCommGroupInst hC hkS hk b
    (fiberFaceQuotientToStepStructureGroup hC hkS hk b).toEquiv =
      fiberFaceQuotientToStepStructureEquiv hC hkS hk b := rfl

theorem fiberFaceQuotientToStepStructureGroup_mk {X : Type*} {C : CubeStructure X}
    (hC : IsGroupspace C) {k : ℕ} (hkS : IsKStep k C) (hk : 2 ≤ k)
    (b : CharacteristicFactor C hC (k - 1)) (c : (fiberStruct C hC k b).cubes k) :
    let _instb := fiberFaceQuotientAddCommGroupInst hC hkS hk b
    fiberFaceQuotientToStepStructureGroup hC hkS hk b
        (Quotient.mk (faceEquivSetoid (isGroupspace_fiberStruct hC (Nat.one_le_of_lt hk) b) k 0)
          c) = stepStructureMk hC hkS hk (fiberCubeToVerticalCube hC c) := rfl

/-- Basepoint-free zero characterization in `StepStructureGroup`: every constant $k$-cube in `X`
represents `0`. -/
theorem stepStructureGroup_zero_eq_const {X : Type*} {C : CubeStructure X} (hC : IsGroupspace C)
    {k : ℕ} (hkS : IsKStep k C) (hk : 2 ≤ k) (x : X) :
    (0 : StepStructureGroup C hC hkS hk) = stepStructureMk hC hkS hk (verticalConstCube C hC k x) :=
  by
  let x₀ := Classical.choice hC.nonempty
  let b₀ := factorProj C hC (k - 1) x₀
  let inst₀ := fiberFaceQuotientAddCommGroupInst hC hkS hk b₀
  have hz₀ : (0 : StepStructureGroup C hC hkS hk) =
      stepStructureMk hC hkS hk (verticalConstCube C hC k x₀) := by
    change fiberFaceQuotientToStepStructureEquiv hC hkS hk b₀ inst₀.zero = _
    rw [faceQuotientAddCommGroup_zero_eq_const
        (isGroupspace_fiberStruct hC (Nat.one_le_of_lt hk) b₀) (isKStep_fiberStruct hkS b₀)
        (isKErgodic_fiberStruct hC (Nat.one_le_of_lt hk) b₀) hk 0 ⟨x₀, rfl⟩,
      fiberFaceQuotientToStepStructureEquiv_mk]; rfl
  rw [hz₀, stepStructureMk_eq_iff]; exact faceEquiv_zero_const_const hC k x₀ x

/-- Basepoint-free negation law in `StepStructureGroup`: reflecting a vertical $k$-cube along any
coordinate $j \in [k]$ negates its class. -/
theorem stepStructureGroup_neg_mk {X : Type*} {C : CubeStructure X} (hC : IsGroupspace C)
    {k : ℕ} (hkS : IsKStep k C) (hk : 2 ≤ k) (j : Fin k) (c : VerticalCube C k) :
    -stepStructureMk hC hkS hk c = stepStructureMk hC hkS hk (verticalReflectCube hC c j) := by
  let b := factorProj C hC (k - 1) (c.1 (cubeZero k))
  let hGb := isGroupspace_fiberStruct hC (Nat.one_le_of_lt hk) b
  let _instb := fiberFaceQuotientAddCommGroupInst hC hkS hk b
  let cf : (fiberStruct C hC k b).cubes k :=
    ⟨fun v ↦ ⟨c.1 v, (factorProj_eq_iff hC).mpr (c.2.2 v)⟩, c.2.1⟩
  let αb := fiberFaceQuotientToStepStructureGroup hC hkS hk b
  let qf : FaceQuotient hGb k 0 := Quotient.mk (faceEquivSetoid hGb k 0) cf
  have hmk : stepStructureMk hC hkS hk c = αb qf := rfl
  rw [hmk, ← map_neg αb]
  have hneg : -qf = Quotient.mk (faceEquivSetoid hGb k 0)
      ⟨cf.1 ∘ cubeReflect j, hGb.presheaf (isGroupspaceCubeMorphism_cubeReflect j) cf.2⟩ :=
    (faceQuotientAddCommGroup_neg_eq hGb (isKStep_fiberStruct hkS b)
      (isKErgodic_fiberStruct hC (Nat.one_le_of_lt hk) b) hk 0 j qf).trans
      (faceQuotientReflect_mk hGb 0 j cf)
  rw [hneg, fiberFaceQuotientToStepStructureGroup_mk]; rfl

/-- Basepoint-free composition law in `StepStructureGroup`: if two vertical $k$-cubes $c_1, c_2$ are
$j$-composable along any coordinate $j \in [k]$, their sum is represented by $c_1 \boxplus_j c_2$.
-/
theorem stepStructureGroup_add_mk_of_areComposable {X : Type*} {C : CubeStructure X}
    (hC : IsGroupspace C) {k : ℕ} (hkS : IsKStep k C) (hk : 2 ≤ k) (j : Fin k)
    (c₁ c₂ : VerticalCube C k) (hcomp : AreComposable j c₁.1 c₂.1) :
    stepStructureMk hC hkS hk c₁ + stepStructureMk hC hkS hk c₂ =
      stepStructureMk hC hkS hk
        ⟨cubeCompose j c₁.1 c₂.1, hC.cubeCompose_mem_cubes j c₁.2.1 c₂.2.1 hcomp, fun v ↦ by
          have hcz : cubeCompose j c₁.1 c₂.1 (cubeZero k) = c₁.1 (cubeZero k) := by simp
          rw [hcz]
          have hupd0 : Function.update (cubeZero k) j 0 = cubeZero k :=
            funext fun r ↦ by by_cases hr : r = j <;> simp [hr]
          have hc20 : c₂.1 (cubeZero k) = c₁.1 (Function.update (cubeZero k) j 1) :=
            (congrArg c₂.1 hupd0.symm).trans
              ((areComposable_def j c₁.1 c₂.1).mp hcomp (cubeZero k)).symm
          have hlink : StepRel C (k - 1) (c₂.1 (cubeZero k)) (c₁.1 (cubeZero k)) := by
            rw [hc20]; exact c₁.2.2 (Function.update (cubeZero k) j 1)
          by_cases hv : v j = 0
          · simpa [hv] using c₁.2.2 v
          · simpa [hv] using hC.stepRel_trans (c₂.2.2 v) hlink⟩ := by
  let b := factorProj C hC (k - 1) (c₁.1 (cubeZero k))
  let hGb := isGroupspace_fiberStruct hC (Nat.one_le_of_lt hk) b
  let hkSb := isKStep_fiberStruct hkS b
  let hkEb := isKErgodic_fiberStruct hC (Nat.one_le_of_lt hk) b
  let _instb := fiberFaceQuotientAddCommGroupInst hC hkS hk b
  have hb₁ : ∀ v : Cube k, factorProj C hC (k - 1) (c₁.1 v) = b :=
    fun v ↦ (factorProj_eq_iff hC).mpr (c₁.2.2 v)
  have hb₂ : ∀ v : Cube k, factorProj C hC (k - 1) (c₂.1 v) = b := fun v ↦ by
    have hupd0 : Function.update (cubeZero k) j 0 = cubeZero k :=
      funext fun r ↦ by by_cases hr : r = j <;> simp [hr]
    have hc20 : c₂.1 (cubeZero k) = c₁.1 (Function.update (cubeZero k) j 1) :=
      (congrArg c₂.1 hupd0.symm).trans ((areComposable_def j c₁.1 c₂.1).mp hcomp (cubeZero k)).symm
    exact ((factorProj_eq_iff hC).mpr (c₂.2.2 v)).trans
      (hc20 ▸ hb₁ (Function.update (cubeZero k) j 1))
  let cf₁ : (fiberStruct C hC k b).cubes k := ⟨fun v ↦ ⟨c₁.1 v, hb₁ v⟩, c₁.2.1⟩
  let cf₂ : (fiberStruct C hC k b).cubes k := ⟨fun v ↦ ⟨c₂.1 v, hb₂ v⟩, c₂.2.1⟩
  have hcomp_fib : AreComposable j cf₁.1 cf₂.1 :=
    (areComposable_def j cf₁.1 cf₂.1).mpr fun v ↦
      Subtype.ext ((areComposable_def j c₁.1 c₂.1).mp hcomp v)
  let αb := fiberFaceQuotientToStepStructureGroup hC hkS hk b
  let qf₁ : FaceQuotient hGb k 0 := Quotient.mk (faceEquivSetoid hGb k 0) cf₁
  let qf₂ : FaceQuotient hGb k 0 := Quotient.mk (faceEquivSetoid hGb k 0) cf₂
  have hmk₁ : stepStructureMk hC hkS hk c₁ = αb qf₁ := rfl
  have hmk₂ : stepStructureMk hC hkS hk c₂ = αb qf₂ := rfl
  rw [hmk₁, hmk₂, ← map_add αb]
  have hadd : qf₁ + qf₂ = Quotient.mk (faceEquivSetoid hGb k 0)
      ⟨cubeCompose j cf₁.1 cf₂.1, hGb.cubeCompose_mem_cubes j cf₁.2 cf₂.2 hcomp_fib⟩ :=
    (faceQuotientAddCommGroup_add_eq hGb hkSb hkEb hk 0 j _ _).trans
      (faceQuotientOp_mk_eq hGb hkEb 0 j cf₁ cf₂ hcomp_fib)
  rw [hadd, fiberFaceQuotientToStepStructureGroup_mk]
  refine congrArg (stepStructureMk hC hkS hk) (Subtype.ext (funext fun v ↦ ?_))
  by_cases hv : v j = 0 <;> simp [cf₁, cf₂, hv]

/-- Explicit groupspace isomorphism between `fiberStruct C hC k b` and
`higherDegreeStruct (StepStructureGroup C hC hkS hk) k` induced by a basepoint $x_0 \in F_b$. -/
noncomputable def fiberIsoHigherDegreeStepStructureGroup {X : Type*} {C : CubeStructure X}
    (hC : IsGroupspace C) {k : ℕ} (hkS : IsKStep k C) (hk : 2 ≤ k)
    (b : CharacteristicFactor C hC (k - 1)) (x₀ : Fiber C hC k b) :
    GroupspaceIso (fiberStruct C hC k b) (higherDegreeStruct (StepStructureGroup C hC hkS hk) k) :=
  let _instb := fiberFaceQuotientAddCommGroupInst hC hkS hk b
  (groupspaceIsoHigherDegreeFaceQuotient (isGroupspace_fiberStruct hC (Nat.one_le_of_lt hk) b)
      (isKStep_fiberStruct hkS b) (isKErgodic_fiberStruct hC (Nat.one_le_of_lt hk) b) hk 0
      x₀).trans
    (groupspaceIsoHigherDegreeOfAddEquiv (fiberFaceQuotientToStepStructureGroup hC hkS hk b) k)

/-- Every fiber `fiberStruct C hC k b` of a $k$-step groupspace ($k \ge 2$) is isomorphic as a
groupspace to $\mathcal{D}_k(\mathrm{StepStructureGroup})$. -/
theorem nonempty_groupspaceIso_fiberStruct_stepStructureGroup {X : Type*} {C : CubeStructure X}
    (hC : IsGroupspace C) {k : ℕ} (hkS : IsKStep k C) (hk : 2 ≤ k)
    (b : CharacteristicFactor C hC (k - 1)) :
    Nonempty (GroupspaceIso (fiberStruct C hC k b)
      (higherDegreeStruct (StepStructureGroup C hC hkS hk) k)) :=
  let ⟨x₀⟩ := instNonemptyFiber C hC k b; ⟨fiberIsoHigherDegreeStepStructureGroup hC hkS hk b x₀⟩

/-- Uniqueness of `StepStructureGroup` up to additive group isomorphism: if any fiber of a $k$-step
groupspace ($k \ge 2$) is isomorphic to $\mathcal{D}_k(A)$ for an abelian group $A$, then
$A \simeq+ \mathrm{StepStructureGroup}$. -/
theorem nonempty_addEquiv_stepStructureGroup_of_fiber_iso {X : Type*} {C : CubeStructure X}
    (hC : IsGroupspace C) {k : ℕ} (hkS : IsKStep k C) (hk : 2 ≤ k)
    (b : CharacteristicFactor C hC (k - 1)) {A : Type*} [AddCommGroup A]
    (hiso : Nonempty (GroupspaceIso (fiberStruct C hC k b) (higherDegreeStruct A k))) :
    Nonempty (A ≃+ StepStructureGroup C hC hkS hk) := by
  obtain ⟨eA⟩ := hiso
  obtain ⟨eG⟩ := nonempty_groupspaceIso_fiberStruct_stepStructureGroup hC hkS hk b
  exact ⟨addEquivOfGroupspaceIsoHigherDegree (Nat.one_le_of_lt hk) (eA.symm.trans eG)⟩

/-! ### Structure groups of an arbitrary groupspace ($k = 1$ and $k \ge 2$) -/

/-- Existence of the $1$-st structure group $G_1$ of an arbitrary groupspace `(X, C)`: the first
characteristic factor $X_1 = X / {\sim_1}$ is isomorphic to $\mathcal{D}_1(G_1)$ for some group
$G_1$. -/
theorem exists_group_iso_characteristicStruct_one {X : Type u} (C : CubeStructure X)
    (hC : IsGroupspace C) :
    ∃ (G₁ : Type u) (_ : Group G₁),
      Nonempty (GroupspaceIso (characteristicStruct C hC 1) (degreeOneStruct G₁)) :=
  exists_group_iso_degreeOneStruct (characteristicStruct C hC 1)
    (hC.isGroupspace_characteristicStruct 1) (hC.isKStep_characteristicStruct 1)

/-- Uniqueness of the $1$-st structure group $G_1$ of `(X, C)` up to multiplicative group
isomorphism `≃*`. -/
theorem nonempty_mulEquiv_of_characteristicStruct_one_iso {X : Type*} {C : CubeStructure X}
    (hC : IsGroupspace C) {G₁ G₁' : Type*} [Group G₁] [Group G₁']
    (h₁ : Nonempty (GroupspaceIso (characteristicStruct C hC 1) (degreeOneStruct G₁)))
    (h₂ : Nonempty (GroupspaceIso (characteristicStruct C hC 1) (degreeOneStruct G₁'))) :
    Nonempty (G₁ ≃* G₁') := by
  obtain ⟨e₁⟩ := h₁; obtain ⟨e₂⟩ := h₂
  exact (nonempty_groupspaceIso_degreeOneStruct_iff (G₁ := G₁) (G₂ := G₁')).mp ⟨e₁.symm.trans e₂⟩

/-- Left-multiplication principal `G`-torsor structure on $\mathcal{D}_1(G)$ (whose action by $g$
is the groupspace automorphism `groupspaceIsoMulLeft g` over the $1$-point space $X_0$). -/
@[instance_reducible] def degreeOneMulLeftTorsor (G : Type*) [Group G] : Torsor G G :=
  Group.instTorsor G

/-- Right-multiplication action `(g, x) ↦ x * g⁻¹` as a principal `G`-torsor on $\mathcal{D}_1(G)$,
acting by groupspace automorphisms `groupspaceIsoMulRight g⁻¹` with a single orbit. -/
@[instance_reducible] def degreeOneMulRightTorsor (G : Type*) [Group G] : Torsor G G :=
  let _instSMul : SMul G G := ⟨fun g x ↦ x * g⁻¹⟩
  let _instSDiv : SDiv G G := ⟨fun y x ↦ y⁻¹ * x⟩
  { smul := fun g x ↦ x * g⁻¹
    sdiv := fun y x ↦ y⁻¹ * x
    one_smul := fun x ↦ by change x * (1 : G)⁻¹ = x; simp
    mul_smul := fun g h x ↦ by change x * (g * h)⁻¹ = (x * h⁻¹) * g⁻¹; rw [mul_inv_rev, mul_assoc]
    sdiv_smul' := fun y x ↦ by
      change x * (y⁻¹ * x)⁻¹ = y; rw [mul_inv_rev, inv_inv, mul_inv_cancel_left]
    smul_sdiv' := fun g x ↦ by
      change (x * g⁻¹)⁻¹ * x = g; rw [mul_inv_rev, inv_inv, inv_mul_cancel_right] }

/-- Both left multiplication `groupspaceIsoMulLeft` and right multiplication `groupspaceIsoMulRight`
act freely and transitively by groupspace automorphisms on $\mathcal{D}_1(G)$ with a single orbit,
matching the $1$-point base $X_0$. -/
theorem degreeOneStruct_principalBundle_onePoint (G : Type*) [Group G] :
    (∀ g : G, (groupspaceIsoMulLeft g).toEquiv = Equiv.mulLeft g) ∧
      (∀ g : G, (groupspaceIsoMulRight g).toEquiv = Equiv.mulRight g) ∧
      (∀ x y : G, (∃! g : G, (groupspaceIsoMulLeft g).toEquiv x = y) ∧
        (∃! g : G, (groupspaceIsoMulRight g).toEquiv x = y)) ∧
      Subsingleton (CharacteristicFactor (degreeOneStruct G) (isGroupspace_degreeOneStruct G) 0) :=
  ⟨fun _ ↦ rfl, fun _ ↦ rfl,
    fun x y ↦ ⟨⟨y * x⁻¹, inv_mul_cancel_right y x,
        fun g hg ↦ by change g * x = y at hg; rw [← hg, mul_inv_cancel_right]⟩,
      ⟨x⁻¹ * y, mul_inv_cancel_left x y,
        fun g hg ↦ by change x * g = y at hg; rw [← hg, inv_mul_cancel_left]⟩⟩,
    instSubsingletonCharacteristicFactorZero (degreeOneStruct G) (isGroupspace_degreeOneStruct G)⟩

/-- Canonical basepoint-free $k$-th structure group $G_k$ ($k \ge 2$) of an arbitrary groupspace
`(X, C)`, defined as `StepStructureGroup` of $X_k = X / {\sim_k}$. -/
def HigherStructureGroup {X : Type*} (C : CubeStructure X) (hC : IsGroupspace C)
    (k : ℕ) (hk : 2 ≤ k) : Type _ :=
  StepStructureGroup (characteristicStruct C hC k)
    (hC.isGroupspace_characteristicStruct k) (hC.isKStep_characteristicStruct k) hk

/-- Unfolding formula for `HigherStructureGroup`. -/
theorem higherStructureGroup_def {X : Type*} (C : CubeStructure X) (hC : IsGroupspace C)
    (k : ℕ) (hk : 2 ≤ k) :
    HigherStructureGroup C hC k hk =
      StepStructureGroup (characteristicStruct C hC k)
        (hC.isGroupspace_characteristicStruct k) (hC.isKStep_characteristicStruct k) hk := rfl

/-- Canonical `AddCommGroup` instance on `HigherStructureGroup C hC k hk` ($k \ge 2$). -/
noncomputable instance instAddCommGroupHigherStructureGroup {X : Type*} {C : CubeStructure X}
    (hC : IsGroupspace C) {k : ℕ} (hk : 2 ≤ k) : AddCommGroup (HigherStructureGroup C hC k hk) :=
  instAddCommGroupStepStructureGroup (hC.isGroupspace_characteristicStruct k)
    (hC.isKStep_characteristicStruct k) hk

/-- For every groupspace `(X, C)`, integer $k \ge 2$, and base element $b \in (X_k)_{k-1}$, the
corresponding fiber of $X_k = X / {\sim_k}$ is isomorphic to
$\mathcal{D}_k(\mathrm{HigherStructureGroup})$. -/
theorem nonempty_groupspaceIso_fiberStruct_higherStructureGroup {X : Type*} {C : CubeStructure X}
    (hC : IsGroupspace C) {k : ℕ} (hk : 2 ≤ k)
    (b : CharacteristicFactor (characteristicStruct C hC k)
      (hC.isGroupspace_characteristicStruct k) (k - 1)) :
    Nonempty (GroupspaceIso
      (fiberStruct (characteristicStruct C hC k) (hC.isGroupspace_characteristicStruct k) k b)
      (higherDegreeStruct (HigherStructureGroup C hC k hk) k)) :=
  nonempty_groupspaceIso_fiberStruct_stepStructureGroup
    (hC.isGroupspace_characteristicStruct k) (hC.isKStep_characteristicStruct k) hk b

/-- Uniqueness of the $k$-th structure group `HigherStructureGroup C hC k hk` ($k \ge 2$) up to
additive group isomorphism `≃+`: if any fiber of $X_k$ is isomorphic to $\mathcal{D}_k(A)$ for an
abelian group $A$, then $A \simeq+ \mathrm{HigherStructureGroup}$. -/
theorem nonempty_addEquiv_higherStructureGroup_of_fiber_iso {X : Type*} {C : CubeStructure X}
    (hC : IsGroupspace C) {k : ℕ} (hk : 2 ≤ k)
    (b : CharacteristicFactor (characteristicStruct C hC k)
      (hC.isGroupspace_characteristicStruct k) (k - 1)) {A : Type*} [AddCommGroup A]
    (hiso : Nonempty (GroupspaceIso
      (fiberStruct (characteristicStruct C hC k) (hC.isGroupspace_characteristicStruct k) k b)
      (higherDegreeStruct A k))) :
    Nonempty (A ≃+ HigherStructureGroup C hC k hk) :=
  nonempty_addEquiv_stepStructureGroup_of_fiber_iso
    (hC.isGroupspace_characteristicStruct k) (hC.isKStep_characteristicStruct k) hk b hiso

/-- When `(X, C)` is already $k$-step ($k \ge 2$), `HigherStructureGroup C hC k hk` is canonically
isomorphic to `StepStructureGroup C hC hkS hk` via `characteristicIsoOfIsKStep`. -/
noncomputable def higherStructureGroupAddEquivOfIsKStep {X : Type*} {C : CubeStructure X}
    (hC : IsGroupspace C) {k : ℕ} (hkS : IsKStep k C) (hk : 2 ≤ k) :
    StepStructureGroup C hC hkS hk ≃+ HigherStructureGroup C hC k hk :=
  let x₀ := Classical.choice hC.nonempty
  let b := factorProj C hC (k - 1) x₀
  let hCk := hC.isGroupspace_characteristicStruct k
  let b' := factorProj (characteristicStruct C hC k) hCk (k - 1) (factorProj C hC k x₀)
  let isoFib : GroupspaceIso (fiberStruct C hC k b)
      (fiberStruct (characteristicStruct C hC k) hCk k b') :=
    { toEquiv :=
        { toFun := fun x ↦ ⟨factorProj C hC k x.1, by
            have hx : StepRel C (k - 1) x.1 x₀ := (factorProj_eq_iff hC).mp x.2
            exact (factorProj_eq_iff hCk).mpr
              ((stepRel_characteristicStruct_factorProj_iff hC (by omega) x.1 x₀).mpr hx)⟩
          invFun := fun q ↦ ⟨(characteristicIsoOfIsKStep hC hkS).toEquiv.symm q.1, by
            obtain ⟨y, hy⟩ := surjective_factorProj C hC k q.1
            have hq_eq : q.1 = factorProj C hC k y := hy.symm
            rw [hq_eq, characteristicIsoOfIsKStep_symm_factorProj]
            have hq := (factorProj_eq_iff hCk).mp (hq_eq ▸ q.2)
            exact (factorProj_eq_iff hC).mpr
              ((stepRel_characteristicStruct_factorProj_iff hC (by omega) y x₀).mp hq)⟩
          left_inv := fun x ↦ Subtype.ext (characteristicIsoOfIsKStep_symm_factorProj hC hkS x.1)
          right_inv := fun q ↦ Subtype.ext
            ((characteristicIsoOfIsKStep hC hkS).toEquiv.apply_symm_apply q.1) }
      map_cubes := fun n c ↦ (characteristicIsoOfIsKStep hC hkS).map_cubes n (Subtype.val ∘ c) }
  let e₁ := fiberIsoHigherDegreeStepStructureGroup hC hkS hk b ⟨x₀, rfl⟩
  let e₂ := fiberIsoHigherDegreeStepStructureGroup hCk (hC.isKStep_characteristicStruct k) hk b'
    ⟨factorProj C hC k x₀, rfl⟩
  addEquivOfGroupspaceIsoHigherDegree (Nat.one_le_of_lt hk) ((e₁.symm.trans isoFib).trans e₂)

/-! ### Canonical principal bundle action on a $k$-step groupspace ($k \ge 2$) -/

/-- The vertical $k$-cube `pointCube k x (cubeZero k) y` (taking value `y` at $0^k$ and `x` at all
$v \ne 0^k$) associated to any pair $y \sim_{k-1} x$ ($k \ge 1$). -/
def verticalPointCube {X : Type*} {C : CubeStructure X} (hC : IsGroupspace C) {k : ℕ}
    (hk : 1 ≤ k) {x y : X} (hyx : StepRel C (k - 1) y x) : VerticalCube C k :=
  ⟨pointCube k x (cubeZero k) y,
    hC.mem_cubes_of_le_succ_of_forall_stepRel (by omega : k ≤ (k - 1) + 1)
      (hC.const_mem_cubes k x) (fun v ↦ by
        by_cases hv : v = cubeZero k
        · subst hv; simpa using hyx
        · simpa [hv] using hC.stepRel_refl (k - 1) x),
    fun v ↦ by
      by_cases hv : v = cubeZero k
      · subst hv; simpa using hC.stepRel_refl (k - 1) y
      · simpa [hv] using hyx.symm⟩

@[simp, grind =] theorem coe_verticalPointCube {X : Type*} {C : CubeStructure X}
    (hC : IsGroupspace C) {k : ℕ} (hk : 1 ≤ k) {x y : X} (hyx : StepRel C (k - 1) y x) :
    (verticalPointCube hC hk hyx).1 = pointCube k x (cubeZero k) y := rfl

/-- Unique shifted-vertex theorem: for every $k$-step groupspace `(X, C)` ($k \ge 2$), element
$a \in \mathrm{StepStructureGroup}$, and point $x \in X$, there exists a unique $y \in X$ satisfying
$y \sim_{k-1} x$ such that `pointCube k x (cubeZero k) y` represents `a` in `StepStructureGroup`. -/
theorem existsUnique_stepRel_verticalPointCube_mk_eq {X : Type*} {C : CubeStructure X}
    (hC : IsGroupspace C) {k : ℕ} (hkS : IsKStep k C) (hk : 2 ≤ k)
    (a : StepStructureGroup C hC hkS hk) (x : X) :
    ∃! y : X, ∃ hyx : StepRel C (k - 1) y x,
      stepStructureMk hC hkS hk (verticalPointCube hC (Nat.one_le_of_lt hk) hyx) = a := by
  let hk1 : 1 ≤ k := Nat.one_le_of_lt hk
  let b := factorProj C hC (k - 1) x
  let xFib : Fiber C hC k b := ⟨x, rfl⟩
  let αb := fiberFaceQuotientToStepStructureEquiv hC hkS hk b
  let ψx := pointCubeEquiv (isGroupspace_fiberStruct hC hk1 b) (isKStep_fiberStruct hkS b)
    (isKErgodic_fiberStruct hC hk1 b) 0 xFib (cubeZero k)
  let yFib : Fiber C hC k b := ψx.symm (αb.symm a)
  have hyx₀ : StepRel C (k - 1) yFib.1 x := (factorProj_eq_iff hC).mp yFib.2
  have hval_pt : ∀ z : Fiber C hC k b,
      Subtype.val ∘ pointCube k xFib (cubeZero k) z = pointCube k x (cubeZero k) z.1 :=
    fun z ↦ funext fun v ↦ by
      by_cases hv : v = cubeZero k
      · subst hv; simp
      · simp [hv, xFib]
  have hmk_pt : ∀ (z : Fiber C hC k b) (hz : StepRel C (k - 1) z.1 x),
      stepStructureMk hC hkS hk (verticalPointCube hC hk1 hz) = αb (ψx z) := fun z hz ↦ by
    rw [pointCubeEquiv_apply, fiberFaceQuotientToStepStructureEquiv_mk]
    exact congrArg (stepStructureMk hC hkS hk) (Subtype.ext (hval_pt z).symm)
  refine ⟨yFib.1, ⟨hyx₀, ?_⟩, fun y ⟨hyx, hy_eq⟩ ↦ ?_⟩
  · rw [hmk_pt yFib hyx₀]
    change αb (ψx (ψx.symm (αb.symm a))) = a; rw [ψx.apply_symm_apply, αb.apply_symm_apply]
  · let zFib : Fiber C hC k b := ⟨y, (factorProj_eq_iff hC).mpr hyx⟩
    have hz_eq : αb (ψx zFib) = a := (hmk_pt zFib hyx).symm.trans hy_eq
    have hz_fib : zFib = yFib := by
      apply ψx.injective; apply αb.injective; rw [hz_eq]
      change a = αb (ψx (ψx.symm (αb.symm a))); rw [ψx.apply_symm_apply, αb.apply_symm_apply]
    exact congrArg Subtype.val hz_fib

/-- Canonical basepoint-free shift action $(a, x) \mapsto x^a$ of `StepStructureGroup C hC hkS hk`
on `X` ($k \ge 2$). -/
noncomputable def stepStructureVAdd {X : Type*} {C : CubeStructure X} (hC : IsGroupspace C)
    {k : ℕ} (hkS : IsKStep k C) (hk : 2 ≤ k) (a : StepStructureGroup C hC hkS hk) (x : X) : X :=
  (existsUnique_stepRel_verticalPointCube_mk_eq hC hkS hk a x).choose

/-- Every shifted element `stepStructureVAdd hC hkS hk a x` satisfies $y \sim_{k-1} x$. -/
theorem stepRel_stepStructureVAdd {X : Type*} {C : CubeStructure X} (hC : IsGroupspace C)
    {k : ℕ} (hkS : IsKStep k C) (hk : 2 ≤ k) (a : StepStructureGroup C hC hkS hk) (x : X) :
    StepRel C (k - 1) (stepStructureVAdd hC hkS hk a x) x :=
  (existsUnique_stepRel_verticalPointCube_mk_eq hC hkS hk a x).choose_spec.1.choose

/-- `pointCube k x (cubeZero k) (stepStructureVAdd hC hkS hk a x)` represents `a`. -/
@[simp] theorem verticalPointCube_stepStructureVAdd_mk {X : Type*} {C : CubeStructure X}
    (hC : IsGroupspace C) {k : ℕ} (hkS : IsKStep k C) (hk : 2 ≤ k)
    (a : StepStructureGroup C hC hkS hk) (x : X) :
    stepStructureMk hC hkS hk
      (verticalPointCube hC (Nat.one_le_of_lt hk) (stepRel_stepStructureVAdd hC hkS hk a x)) = a :=
  (existsUnique_stepRel_verticalPointCube_mk_eq hC hkS hk a x).choose_spec.1.choose_spec

/-- Uniqueness characterization of `stepStructureVAdd`: `stepStructureVAdd hC hkS hk a x = y` holds
if and only if $y \sim_{k-1} x$ and `pointCube k x (cubeZero k) y` represents `a`. -/
theorem stepStructureVAdd_eq_iff {X : Type*} {C : CubeStructure X} (hC : IsGroupspace C)
    {k : ℕ} (hkS : IsKStep k C) (hk : 2 ≤ k) (a : StepStructureGroup C hC hkS hk) (x y : X) :
    stepStructureVAdd hC hkS hk a x = y ↔
      ∃ hyx : StepRel C (k - 1) y x,
        stepStructureMk hC hkS hk (verticalPointCube hC (Nat.one_le_of_lt hk) hyx) = a :=
  ⟨fun h ↦ h ▸ ⟨stepRel_stepStructureVAdd hC hkS hk a x,
      verticalPointCube_stepStructureVAdd_mk hC hkS hk a x⟩,
   fun hy ↦ ((existsUnique_stepRel_verticalPointCube_mk_eq hC hkS hk a x).choose_spec.2 y hy).symm⟩

/-- General vertical-cube characterization of `stepStructureVAdd`: if a vertical $k$-cube `c` takes
value `x` away from $0^k$ and represents `a`, then $c(0^k)$ equals
`stepStructureVAdd hC hkS hk a x`. -/
theorem apply_cubeZero_eq_stepStructureVAdd {X : Type*} {C : CubeStructure X}
    (hC : IsGroupspace C) {k : ℕ} (hkS : IsKStep k C) (hk : 2 ≤ k)
    (c : VerticalCube C k) {x : X} (hne : ∀ v : Cube k, v ≠ cubeZero k → c.1 v = x)
    {a : StepStructureGroup C hC hkS hk} (ha : stepStructureMk hC hkS hk c = a) :
    c.1 (cubeZero k) = stepStructureVAdd hC hkS hk a x := by
  have hone_ne : cubeOne k ≠ cubeZero k := (cubeZero_ne_cubeOne (by omega : 0 < k)).symm
  have hx_one : c.1 (cubeOne k) = x := hne (cubeOne k) hone_ne
  have hyx : StepRel C (k - 1) (c.1 (cubeZero k)) x := by rw [← hx_one]; exact (c.2.2 _).symm
  have hc_eq : c = verticalPointCube hC (Nat.one_le_of_lt hk) hyx :=
    Subtype.ext (funext fun v ↦ by
      by_cases hv : v = cubeZero k
      · subst hv; simp
      · simp [hv, hne v hv])
  refine ((stepStructureVAdd_eq_iff hC hkS hk a x (c.1 (cubeZero k))).mpr ⟨hyx, ?_⟩).symm
  rwa [← hc_eq]

/-- Basepoint-dependent `AddCommGroup` on `Fiber C hC k b` attached to basepoint $x_0 \in F_b$. -/
@[instance_reducible] noncomputable def fiberAddCommGroupOfKErgodic {X : Type*}
    {C : CubeStructure X} (hC : IsGroupspace C) {k : ℕ} (hkS : IsKStep k C) (hk : 2 ≤ k)
    (b : CharacteristicFactor C hC (k - 1)) (x₀ : Fiber C hC k b) : AddCommGroup (Fiber C hC k b) :=
  addCommGroupOfKErgodic (isGroupspace_fiberStruct hC (Nat.one_le_of_lt hk) b)
    (isKStep_fiberStruct hkS b) (isKErgodic_fiberStruct hC (Nat.one_le_of_lt hk) b) hk 0 x₀

/-- Basepoint-independence formula for `stepStructureVAdd`: for every fiber $b \in X_{k-1}$, element
$x \in F_b$, and ANY chosen basepoint $x_0 \in F_b$, in the basepoint-dependent abelian group
`(Fiber C hC k b, fiberAddCommGroupOfKErgodic ... x₀)`, `stepStructureVAdd` coincides with
`x + ψ_{x₀}⁻¹(α_b⁻¹(a))`. -/
theorem stepStructureVAdd_eq_fiber_add {X : Type*} {C : CubeStructure X} (hC : IsGroupspace C)
    {k : ℕ} (hkS : IsKStep k C) (hk : 2 ≤ k) (b : CharacteristicFactor C hC (k - 1))
    (x₀ x : Fiber C hC k b) (a : StepStructureGroup C hC hkS hk) :
    let _instFib := fiberAddCommGroupOfKErgodic hC hkS hk b x₀
    let _instQ := fiberFaceQuotientAddCommGroupInst hC hkS hk b
    let αb := fiberFaceQuotientToStepStructureGroup hC hkS hk b
    let ψ := pointCubeEquiv (isGroupspace_fiberStruct hC (Nat.one_le_of_lt hk) b)
      (isKStep_fiberStruct hkS b) (isKErgodic_fiberStruct hC (Nat.one_le_of_lt hk) b)
      0 x₀ (cubeZero k)
    stepStructureVAdd hC hkS hk a x.1 = (x + ψ.symm (αb.symm a)).1 := by
  let hGb := isGroupspace_fiberStruct hC (Nat.one_le_of_lt hk) b
  let hkSb := isKStep_fiberStruct hkS b
  let hkEb := isKErgodic_fiberStruct hC (Nat.one_le_of_lt hk) b
  let _instFib := fiberAddCommGroupOfKErgodic hC hkS hk b x₀
  let _instQ := fiberFaceQuotientAddCommGroupInst hC hkS hk b
  let αb := fiberFaceQuotientToStepStructureGroup hC hkS hk b
  let ψ := pointCubeEquiv hGb hkSb hkEb 0 x₀ (cubeZero k)
  have hy_mem : factorProj C hC (k - 1) (stepStructureVAdd hC hkS hk a x.1) = b :=
    ((factorProj_eq_iff hC).mpr (stepRel_stepStructureVAdd hC hkS hk a x.1)).trans x.2
  let y : Fiber C hC k b := ⟨stepStructureVAdd hC hkS hk a x.1, hy_mem⟩
  let cFib : Cube k → Fiber C hC k b := pointCube k x (cubeZero k) y
  have hcFib : cFib ∈ (fiberStruct C hC k b).cubes k := pointCube_mem_cubes hkEb x (cubeZero k) y
  have hmk_fib : (Quotient.mk (faceEquivSetoid hGb k 0) ⟨cFib, hcFib⟩ : FaceQuotient hGb k 0) =
      αb.symm a := by
    apply αb.injective; rw [αb.apply_symm_apply, fiberFaceQuotientToStepStructureGroup_mk]
    have hvc : fiberCubeToVerticalCube hC ⟨cFib, hcFib⟩ =
        verticalPointCube hC (Nat.one_le_of_lt hk) (stepRel_stepStructureVAdd hC hkS hk a x.1) :=
      Subtype.ext (funext fun v ↦ by
        by_cases hv : v = cubeZero k
        · subst hv; simp [cFib, y]
        · simp [cFib, hv])
    rw [hvc, verticalPointCube_stepStructureVAdd_mk]
  have hy_eq : cFib (cubeZero k) = x + ψ.symm (αb.symm a) :=
    apply_cubeZero_eq_add_symm_of_eq_compl_cubeZero hGb hkSb hkEb hk 0 x₀ hcFib
      (fun v hv ↦ pointCube_apply_of_ne k x y hv) hmk_fib
  have hc0 : cFib (cubeZero k) = y := pointCube_apply_self k x (cubeZero k) y
  rw [hc0] at hy_eq; exact congrArg Subtype.val hy_eq

/-- Canonical basepoint-free `AddAction` of `StepStructureGroup C hC hkS hk` on a $k$-step
groupspace `X` ($k \ge 2$). -/
noncomputable instance instAddActionStepStructureGroup {X : Type*} {C : CubeStructure X}
    (hC : IsGroupspace C) {k : ℕ} (hkS : IsKStep k C) (hk : 2 ≤ k) :
    AddAction (StepStructureGroup C hC hkS hk) X where
  vadd := stepStructureVAdd hC hkS hk
  zero_vadd x := by
    let b := factorProj C hC (k - 1) x
    let x₀ : Fiber C hC k b := ⟨x, rfl⟩
    let _instFib := fiberAddCommGroupOfKErgodic hC hkS hk b x₀
    let _instQ := fiberFaceQuotientAddCommGroupInst hC hkS hk b
    let αb := fiberFaceQuotientToStepStructureGroup hC hkS hk b
    let ψ := pointCubeAddEquiv (isGroupspace_fiberStruct hC (Nat.one_le_of_lt hk) b)
      (isKStep_fiberStruct hkS b) (isKErgodic_fiberStruct hC (Nat.one_le_of_lt hk) b) hk 0 x₀
    change stepStructureVAdd hC hkS hk 0 x₀.1 = x₀.1
    rw [stepStructureVAdd_eq_fiber_add hC hkS hk b x₀ x₀ 0]
    change (x₀ + ψ.symm (αb.symm 0)).1 = x₀.1; rw [map_zero, map_zero, add_zero]
  add_vadd a₁ a₂ x := by
    let b := factorProj C hC (k - 1) x
    let x₀ : Fiber C hC k b := ⟨x, rfl⟩
    let _instFib := fiberAddCommGroupOfKErgodic hC hkS hk b x₀
    let _instQ := fiberFaceQuotientAddCommGroupInst hC hkS hk b
    let αb := fiberFaceQuotientToStepStructureGroup hC hkS hk b
    let ψ := pointCubeAddEquiv (isGroupspace_fiberStruct hC (Nat.one_le_of_lt hk) b)
      (isKStep_fiberStruct hkS b) (isKErgodic_fiberStruct hC (Nat.one_le_of_lt hk) b) hk 0 x₀
    let y₂ : Fiber C hC k b := ⟨stepStructureVAdd hC hkS hk a₂ x,
      (factorProj_eq_iff hC).mpr (stepRel_stepStructureVAdd hC hkS hk a₂ x)⟩
    have hy₂ : y₂ = x₀ + ψ.symm (αb.symm a₂) :=
      Subtype.ext (stepStructureVAdd_eq_fiber_add hC hkS hk b x₀ x₀ a₂)
    change stepStructureVAdd hC hkS hk (a₁ + a₂) x₀.1 = stepStructureVAdd hC hkS hk a₁ y₂.1
    rw [stepStructureVAdd_eq_fiber_add hC hkS hk b x₀ x₀ (a₁ + a₂),
      stepStructureVAdd_eq_fiber_add hC hkS hk b x₀ y₂ a₁, hy₂]
    change (x₀ + ψ.symm (αb.symm (a₁ + a₂))).1 =
      ((x₀ + ψ.symm (αb.symm a₂)) + ψ.symm (αb.symm a₁)).1
    rw [map_add, map_add, add_comm (ψ.symm (αb.symm a₁)) (ψ.symm (αb.symm a₂)), add_assoc]

@[grind =] theorem stepStructureGroup_vadd_def {X : Type*} {C : CubeStructure X}
    (hC : IsGroupspace C) {k : ℕ} (hkS : IsKStep k C) (hk : 2 ≤ k)
    (a : StepStructureGroup C hC hkS hk) (x : X) : a +ᵥ x = stepStructureVAdd hC hkS hk a x := rfl

/-- Exact basepoint-independence formula written with `+ᵥ`: for any fiber `b`, any `x : Fiber C hC
k b`, and ANY basepoint `x₀ : Fiber C hC k b`, `(a +ᵥ x.1) = (x + ψ_{x₀}⁻¹(α_b⁻¹(a))).1`. -/
theorem vadd_eq_fiber_add {X : Type*} {C : CubeStructure X} (hC : IsGroupspace C) {k : ℕ}
    (hkS : IsKStep k C) (hk : 2 ≤ k) (b : CharacteristicFactor C hC (k - 1))
    (x₀ x : Fiber C hC k b) (a : StepStructureGroup C hC hkS hk) :
    let _instFib := fiberAddCommGroupOfKErgodic hC hkS hk b x₀
    let _instQ := fiberFaceQuotientAddCommGroupInst hC hkS hk b
    let αb := fiberFaceQuotientToStepStructureGroup hC hkS hk b
    let ψ := pointCubeEquiv (isGroupspace_fiberStruct hC (Nat.one_le_of_lt hk) b)
      (isKStep_fiberStruct hkS b) (isKErgodic_fiberStruct hC (Nat.one_le_of_lt hk) b)
      0 x₀ (cubeZero k)
    a +ᵥ x.1 = (x + ψ.symm (αb.symm a)).1 := stepStructureVAdd_eq_fiber_add hC hkS hk b x₀ x a

/-- The principal bundle action of `StepStructureGroup C hC hkS hk` preserves each fiber over
$X_{k-1}$. -/
@[simp, grind =] theorem factorProj_stepStructureVAdd {X : Type*} {C : CubeStructure X}
    (hC : IsGroupspace C) {k : ℕ} (hkS : IsKStep k C) (hk : 2 ≤ k)
    (a : StepStructureGroup C hC hkS hk) (x : X) :
    factorProj C hC (k - 1) (a +ᵥ x) = factorProj C hC (k - 1) x :=
  (factorProj_eq_iff hC).mpr (stepRel_stepStructureVAdd hC hkS hk a x)

/-- Orbit characterization: the orbits of `StepStructureGroup C hC hkS hk` on `X` are precisely the
$\sim_{k-1}$-equivalence classes. -/
theorem stepRel_iff_exists_vadd {X : Type*} {C : CubeStructure X} (hC : IsGroupspace C) {k : ℕ}
    (hkS : IsKStep k C) (hk : 2 ≤ k) (y x : X) :
    StepRel C (k - 1) y x ↔ ∃ a : StepStructureGroup C hC hkS hk, a +ᵥ x = y := by
  refine ⟨fun hyx ↦ ⟨stepStructureMk hC hkS hk (verticalPointCube hC (Nat.one_le_of_lt hk) hyx),
    (stepStructureVAdd_eq_iff hC hkS hk _ x y).mpr ⟨hyx, rfl⟩⟩, ?_⟩
  rintro ⟨a, rfl⟩; exact stepRel_stepStructureVAdd hC hkS hk a x

/-- Freeness and transitivity on each $\sim_{k-1}$-fiber: whenever $y \sim_{k-1} x$, there exists a
unique element $a \in \mathrm{StepStructureGroup}$ such that $a +ᵥ x = y$. -/
theorem existsUnique_vadd_eq_of_stepRel {X : Type*} {C : CubeStructure X} (hC : IsGroupspace C)
    {k : ℕ} (hkS : IsKStep k C) (hk : 2 ≤ k) {y x : X} (hyx : StepRel C (k - 1) y x) :
    ∃! a : StepStructureGroup C hC hkS hk, a +ᵥ x = y := by
  refine ⟨stepStructureMk hC hkS hk (verticalPointCube hC (Nat.one_le_of_lt hk) hyx),
    (stepStructureVAdd_eq_iff hC hkS hk _ x y).mpr ⟨hyx, rfl⟩, fun a' ha' ↦ ?_⟩
  obtain ⟨_, hmk'⟩ := (stepStructureVAdd_eq_iff hC hkS hk a' x y).mp ha'; exact hmk'.symm

/-- Global freeness of the `StepStructureGroup` action on `X`: if $a_1 +ᵥ x = a_2 +ᵥ x$ at any
point $x \in X$, then $a_1 = a_2$. -/
theorem stepStructureGroup_vadd_right_cancel {X : Type*} {C : CubeStructure X}
    (hC : IsGroupspace C) {k : ℕ} (hkS : IsKStep k C) (hk : 2 ≤ k)
    {a₁ a₂ : StepStructureGroup C hC hkS hk} (x : X) (h : a₁ +ᵥ x = a₂ +ᵥ x) : a₁ = a₂ := by
  obtain ⟨_, _, huni⟩ := existsUnique_vadd_eq_of_stepRel hC hkS hk
    (stepRel_stepStructureVAdd hC hkS hk a₁ x)
  exact (huni a₁ rfl).trans (huni a₂ h.symm).symm

/-- Restricted `AddAction` of `StepStructureGroup C hC hkS hk` on each fiber `Fiber C hC k b`. -/
noncomputable instance instAddActionStepStructureGroupFiber {X : Type*} {C : CubeStructure X}
    (hC : IsGroupspace C) {k : ℕ} (hkS : IsKStep k C) (hk : 2 ≤ k)
    (b : CharacteristicFactor C hC (k - 1)) :
    AddAction (StepStructureGroup C hC hkS hk) (Fiber C hC k b) where
  vadd a x := ⟨a +ᵥ x.1, (factorProj_stepStructureVAdd hC hkS hk a x.1).trans x.2⟩
  zero_vadd x := Subtype.ext (zero_vadd (StepStructureGroup C hC hkS hk) x.1)
  add_vadd a₁ a₂ x := Subtype.ext (add_vadd a₁ a₂ x.1)

@[simp, grind =] theorem coe_vadd_fiber {X : Type*} {C : CubeStructure X} (hC : IsGroupspace C)
    {k : ℕ} (hkS : IsKStep k C) (hk : 2 ≤ k) {b : CharacteristicFactor C hC (k - 1)}
    (a : StepStructureGroup C hC hkS hk) (x : Fiber C hC k b) : (a +ᵥ x).1 = a +ᵥ x.1 := rfl

/-- Canonical basepoint-free torsor subtraction `y -ᵥ x : StepStructureGroup C hC hkS hk` on
`Fiber C hC k b`, represented directly by `pointCube k x.1 (cubeZero k) y.1`. -/
def fiberVSub {X : Type*} {C : CubeStructure X} (hC : IsGroupspace C) {k : ℕ}
    (hkS : IsKStep k C) (hk : 2 ≤ k) {b : CharacteristicFactor C hC (k - 1)}
    (y x : Fiber C hC k b) : StepStructureGroup C hC hkS hk :=
  stepStructureMk hC hkS hk
    (verticalPointCube hC (Nat.one_le_of_lt hk) (stepRel_fiber_elements hC y x))

/-- Canonical `AddTorsor` structure on every fiber `Fiber C hC k b` over the abelian structure group
`StepStructureGroup C hC hkS hk` ($k \ge 2$). -/
@[instance_reducible] noncomputable def fiberAddTorsor {X : Type*} {C : CubeStructure X}
    (hC : IsGroupspace C) {k : ℕ} (hkS : IsKStep k C) (hk : 2 ≤ k)
    (b : CharacteristicFactor C hC (k - 1)) :
    AddTorsor (StepStructureGroup C hC hkS hk) (Fiber C hC k b) :=
  let _instVSub : VSub (StepStructureGroup C hC hkS hk) (Fiber C hC k b) := ⟨fiberVSub hC hkS hk⟩
  { instAddActionStepStructureGroupFiber hC hkS hk b with
    vsub := fiberVSub hC hkS hk
    vsub_vadd' := fun y x ↦ Subtype.ext <|
      (stepStructureVAdd_eq_iff hC hkS hk (fiberVSub hC hkS hk y x) x.1 y.1).mpr
        ⟨stepRel_fiber_elements hC y x, rfl⟩
    vadd_vsub' := fun a x ↦ verticalPointCube_stepStructureVAdd_mk hC hkS hk a x.1 }

/-- Every element `a : StepStructureGroup C hC hkS hk` acts on `fiberStruct C hC k b` by a
groupspace automorphism. -/
noncomputable def fiberVAddGroupspaceIso {X : Type*} {C : CubeStructure X} (hC : IsGroupspace C)
    {k : ℕ} (hkS : IsKStep k C) (hk : 2 ≤ k) (b : CharacteristicFactor C hC (k - 1))
    (a : StepStructureGroup C hC hkS hk) :
    GroupspaceIso (fiberStruct C hC k b) (fiberStruct C hC k b) where
  toEquiv := AddAction.toPerm a
  map_cubes n c := by
    have hmorphism : ∀ d : StepStructureGroup C hC hkS hk,
        IsGroupspaceMorphism (fiberStruct C hC k b) (fiberStruct C hC k b) (fun x ↦ d +ᵥ x) := by
      intro d; obtain ⟨x₀⟩ := instNonemptyFiber C hC k b
      let _instFib := fiberAddCommGroupOfKErgodic hC hkS hk b x₀
      let _instQ := fiberFaceQuotientAddCommGroupInst hC hkS hk b
      let αb := fiberFaceQuotientToStepStructureGroup hC hkS hk b
      let ψ := pointCubeEquiv (isGroupspace_fiberStruct hC (Nat.one_le_of_lt hk) b)
        (isKStep_fiberStruct hkS b) (isKErgodic_fiberStruct hC (Nat.one_le_of_lt hk) b)
        0 x₀ (cubeZero k)
      let t : Fiber C hC k b := ψ.symm (αb.symm d)
      have hshift : (fun x : Fiber C hC k b ↦ d +ᵥ x) = fun x ↦ t + x :=
        funext fun x ↦ Subtype.ext <|
          (vadd_eq_fiber_add hC hkS hk b x₀ x d).trans (congrArg Subtype.val (add_comm x t))
      have haff : IsAddAffineGroupHom (fun x : Fiber C hC k b ↦ t + x) :=
        isAddAffineGroupHom_iff_left.mpr ⟨t, AddMonoidHom.id _, fun _ ↦ rfl⟩
      have hD_eq := higherDegreeStruct_addCommGroupOfKErgodic_eq
        (isGroupspace_fiberStruct hC (Nat.one_le_of_lt hk) b) (isKStep_fiberStruct hkS b)
        (isKErgodic_fiberStruct hC (Nat.one_le_of_lt hk) b) hk 0 x₀
      rw [hshift, ← hD_eq]; exact haff.isGroupspaceMorphism_higherDegreeStruct k
    refine ⟨fun hc ↦ ?_, fun hc ↦ hmorphism a hc⟩
    have hpre := hmorphism (-a) hc
    have hcomp : (fun x : Fiber C hC k b ↦ (-a) +ᵥ x) ∘ ((AddAction.toPerm a : _ → _) ∘ c) = c :=
      funext fun v ↦ by
        change (-a) +ᵥ (a +ᵥ c v) = c v; rw [← add_vadd, neg_add_cancel, zero_vadd]
    rwa [hcomp] at hpre

@[simp, grind =] theorem fiberVAddGroupspaceIso_apply {X : Type*} {C : CubeStructure X}
    (hC : IsGroupspace C) {k : ℕ} (hkS : IsKStep k C) (hk : 2 ≤ k)
    (b : CharacteristicFactor C hC (k - 1)) (a : StepStructureGroup C hC hkS hk)
    (x : Fiber C hC k b) : (fiberVAddGroupspaceIso hC hkS hk b a).toEquiv x = a +ᵥ x := rfl

@[simp] theorem fiberVAddGroupspaceIso_zero {X : Type*} {C : CubeStructure X}
    (hC : IsGroupspace C) {k : ℕ} (hkS : IsKStep k C) (hk : 2 ≤ k)
    (b : CharacteristicFactor C hC (k - 1)) :
    fiberVAddGroupspaceIso hC hkS hk b 0 = GroupspaceIso.refl (fiberStruct C hC k b) := by
  ext x; exact zero_vadd (StepStructureGroup C hC hkS hk) x.1

/-- Addition law for the fiber translation groupspace automorphisms `fiberVAddGroupspaceIso`. -/
theorem fiberVAddGroupspaceIso_add {X : Type*} {C : CubeStructure X} (hC : IsGroupspace C)
    {k : ℕ} (hkS : IsKStep k C) (hk : 2 ≤ k) (b : CharacteristicFactor C hC (k - 1))
    (a₁ a₂ : StepStructureGroup C hC hkS hk) :
    fiberVAddGroupspaceIso hC hkS hk b (a₁ + a₂) =
      (fiberVAddGroupspaceIso hC hkS hk b a₂).trans (fiberVAddGroupspaceIso hC hkS hk b a₁) := by
  ext x; exact add_vadd a₁ a₂ x.1

/-! ### Exact step-degree nontriviality criterion and non-nilspace $2$-step benchmark -/

/-- For a $k$-step groupspace `(X, C)` ($k \ge 2$), `StepStructureGroup C hC hkS hk` is nontrivial
if and only if `C` is not $(k - 1)$-step. -/
theorem nontrivial_stepStructureGroup_iff_not_isKStep_pred {X : Type*} {C : CubeStructure X}
    (hC : IsGroupspace C) {k : ℕ} (hkS : IsKStep k C) (hk : 2 ≤ k) :
    Nontrivial (StepStructureGroup C hC hkS hk) ↔ ¬ IsKStep (k - 1) C := by
  constructor
  · intro _ hk_pred
    obtain ⟨a, ha⟩ := exists_ne (0 : StepStructureGroup C hC hkS hk)
    obtain ⟨x⟩ := hC.nonempty
    have hrel : StepRel C (k - 1) (a +ᵥ x) x := stepRel_stepStructureVAdd hC hkS hk a x
    have heq : a +ᵥ x = x := (hC.isKStep_iff_stepRel_eq.mp hk_pred (a +ᵥ x) x).mp hrel
    have h0 : (0 : StepStructureGroup C hC hkS hk) +ᵥ x = x :=
      zero_vadd (StepStructureGroup C hC hkS hk) x
    exact ha (stepStructureGroup_vadd_right_cancel hC hkS hk x (heq.trans h0.symm))
  · intro hnot
    rw [hC.isKStep_iff_stepRel_eq] at hnot; push Not at hnot
    obtain ⟨y, x, hiff⟩ := hnot
    have hyx_and_ne : StepRel C (k - 1) y x ∧ y ≠ x := by
      rcases hiff with ⟨hyx, hne⟩ | ⟨hnotrel, rfl⟩
      · exact ⟨hyx, hne⟩
      · exact absurd (hC.stepRel_refl (k - 1) y) hnotrel
    obtain ⟨a, ha⟩ := (stepRel_iff_exists_vadd hC hkS hk y x).mp hyx_and_ne.1
    refine ⟨⟨a, 0, fun ha0 ↦ hyx_and_ne.2 ?_⟩⟩
    rw [← ha, ha0, zero_vadd]

/-- If `(X, C)` is a $k$-step groupspace ($k \ge 2$) that is not a nilspace, then its $(k-1)$-st
characteristic factor $X_{k-1}$ has at least two distinct fibers. -/
theorem nontrivial_characteristicFactor_pred_of_not_isNilspace {X : Type*} {C : CubeStructure X}
    (hC : IsGroupspace C) {k : ℕ} (hkS : IsKStep k C) (hk : 2 ≤ k) (hnotN : ¬ IsNilspace C) :
    Nontrivial (CharacteristicFactor C hC (k - 1)) := by
  by_contra hsub; rw [not_nontrivial_iff_subsingleton] at hsub
  obtain ⟨x₀⟩ := hC.nonempty; let b₀ := factorProj C hC (k - 1) x₀
  let iso : GroupspaceIso (fiberStruct C hC k b₀) C :=
    { toEquiv :=
        { toFun := Subtype.val
          invFun := fun x ↦ ⟨x, @Subsingleton.elim _ hsub _ _⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      map_cubes := fun _ _ ↦ Iff.rfl }
  exact hnotN (iso.isNilspace (isNilspace_fiberStruct hC hkS hk b₀))

/-- Concrete principal-bundle summary for the $2$-step non-nilspace groupspace
$\mathcal{H}_{\{1\} \times C_2, 2}(S_3 \times C_2)$: it is a $2$-step groupspace that is neither
$1$-step nor a nilspace, its $1$-step base $X_1$ and abelian structure group $G_2$ are both
nontrivial, every fiber over $X_1$ is a nilspace isomorphic to $\mathcal{D}_2(G_2)$, and $G_2$ acts
freely and transitively by groupspace automorphisms on each fiber (making each fiber an `AddTorsor`
over $G_2$) with orbits equal to the $\sim_1$-classes. -/
theorem exampleCentralExtStruct_two_principalBundle_summary :
    let C := centralExtStruct exampleNonNilspaceGroup exampleCentralSubgroup
      exampleCentralSubgroup_le_center 2
    let hC := isGroupspace_exampleCentralExtStruct (by decide : 1 ≤ 2)
    let hkS := isKStep_exampleCentralExtStruct (by decide : 1 ≤ 2)
    let hk : 2 ≤ 2 := le_rfl
    let G₂ := StepStructureGroup C hC hkS hk
    IsGroupspace C ∧ IsKStep 2 C ∧ ¬ IsKStep 1 C ∧ ¬ IsNilspace C ∧
      Nontrivial (CharacteristicFactor C hC 1) ∧ Nontrivial G₂ ∧
      (∀ y x : exampleNonNilspaceGroup, StepRel C 1 y x ↔ ∃ a : G₂, a +ᵥ x = y) ∧
      (∀ b : CharacteristicFactor C hC 1,
        IsNilspace (fiberStruct C hC 2 b) ∧
        Nonempty (GroupspaceIso (fiberStruct C hC 2 b) (higherDegreeStruct G₂ 2)) ∧
        Nonempty (AddTorsor G₂ (Fiber C hC 2 b))) := by
  let C := centralExtStruct exampleNonNilspaceGroup exampleCentralSubgroup
    exampleCentralSubgroup_le_center 2
  let hC := isGroupspace_exampleCentralExtStruct (by decide : 1 ≤ 2)
  let hkS := isKStep_exampleCentralExtStruct (by decide : 1 ≤ 2)
  let hk : 2 ≤ 2 := le_rfl
  refine ⟨hC, hkS, not_isKStep_pred_exampleCentralExtStruct hk,
    not_isNilspace_exampleCentralExtStruct 2,
    nontrivial_characteristicFactor_pred_of_not_isNilspace hC hkS hk
      (not_isNilspace_exampleCentralExtStruct 2),
    (nontrivial_stepStructureGroup_iff_not_isKStep_pred hC hkS hk).mpr
      (not_isKStep_pred_exampleCentralExtStruct hk),
    stepRel_iff_exists_vadd hC hkS hk,
    fun b ↦ ⟨isNilspace_fiberStruct hC hkS hk b,
      nonempty_groupspaceIso_fiberStruct_stepStructureGroup hC hkS hk b,
      ⟨fiberAddTorsor hC hkS hk b⟩⟩⟩

end Papers.arxiv_2407_07815
