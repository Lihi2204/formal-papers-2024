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

public import Papers.arxiv_2407_07815.GluingAndComposition

/-!
# Characteristic Factors of Groupspaces and the Coherent Factor Tower

This module formalizes Section 14 and the coherent characteristic-factor tower
from the opening paragraph of Section 15 of Balázs Szegedy, *A higher-order generalization of group
theory* (`arXiv:2407.07815v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2407_07815.pushforwardStruct`, `IsGroupspaceCongruence`,
  `isGroupspaceMorphism_quotientMk`, `IsGroupspace.pushforwardStruct_presheaf`,
  `IsGroupspace.pushforwardStruct_ergodicity`, `IsNilspace.pushforwardStruct_presheaf`:
  push-forward cube structures $C^n(X / {\sim}) = \{m \circ c \mid c \in C^n(X)\}$ on setoid
  quotients, preservation of the presheaf and $1$-ergodicity axioms, and groupspace congruences.
* `Papers.arxiv_2407_07815.StepRel`, `pointSpikeCube`,
  `IsGroupspace.pointSpikeCube_mem_cubes_of_stepRel`, `IsGroupspace.equivalence_stepRel`,
  `stepSetoid`, `CharacteristicFactor`, `characteristicStruct`, `factorProj`: the higher-order
  relations $\sim_i$ via matching $(i+1)$-corners, the point-spike cube lemma via the three-cube
  folding map, equivalence of $\sim_i$, and the quotient spaces $X_i = X / {\sim_i}$.
* `Papers.arxiv_2407_07815.IsGroupspace.stepRel_of_le`,
  `IsGroupspace.update_cubeZero_mem_cubes_of_stepRel`,
  `IsGroupspace.update_mem_cubes_of_stepRel`,
  `IsGroupspace.mem_cubes_succ_of_forall_stepRel`,
  `IsGroupspace.mem_cubes_of_le_succ_of_forall_stepRel`,
  `IsGroupspace.stepRel_apply_of_stepRel_on_height_le`: filtration monotonicity of $\sim_i$,
  single-vertex and full-cube perturbation closure modulo $\sim_i$, and propagation of $\sim_i$
  equivalence of cubes from vertices of height at most $i$.
* `Papers.arxiv_2407_07815.IsGroupspace.isGroupspaceCongruence_stepSetoid`,
  `IsGroupspace.isGroupspace_characteristicStruct`, `IsGroupspace.isKStep_characteristicStruct`,
  `IsNilspace.isNilspace_characteristicStruct`,
  `IsNilspace.isGroupspaceCongruence_and_isKStep_stepSetoid`: the main congruence theorem proving
  that $\sim_i$ is a groupspace congruence and $X / {\sim_i}$ is an $i$-step groupspace (and an
  $i$-step nilspace whenever $X$ is a nilspace).
* `Papers.arxiv_2407_07815.factorTransition`, `factorTransition_refl`,
  `factorTransition_comp_factorProj`, `factorTransition_comp`,
  `instUniqueCharacteristicFactorZero`, `factorDescend`,
  `existsUnique_groupspaceMorphism_comp_factorProj`, `IsGroupspace.isKStep_iff_stepRel_eq`,
  `characteristicIsoOfIsKStep`: the coherent tower of factor morphisms $\pi_{i,j} : X_i \to X_j$
  ($j \le i$), triviality of $X_0$, the universal property of $X_i$ as the unique largest $i$-step
  factor of $X$, and the canonical isomorphism $X \simeq X_k$ for $k$-step groupspaces.

## Source correspondence

* Section 14, Definitions 14.1–14.2 and remark (lines 940–946): `pushforwardStruct`,
  `isGroupspaceMorphism_quotientMk`, `IsGroupspace.pushforwardStruct_presheaf`,
  `IsGroupspace.pushforwardStruct_ergodicity`, `IsNilspace.pushforwardStruct_presheaf`,
  `IsGroupspaceCongruence`.
* Section 14, Definition 14.3, Lemma 14.4, and Lemma 14.5
  (lines 950–967): `StepRel`, `IsGroupspace.stepRel_refl`, `StepRel.symm`, `pointSpikeCube`,
  `IsGroupspace.pointSpikeCube_mem_cubes_of_stepRel`, `IsGroupspace.stepRel_trans`,
  `IsGroupspace.equivalence_stepRel`, `stepSetoid`, `CharacteristicFactor`,
  `characteristicStruct`, `factorProj`.
* Section 14, Lemma 14.6 (`\label{finer}`, lines 969–973): `IsGroupspace.stepRel_of_le`.
* Section 14, Lemma 14.7 and Corollary 14.8 (`\label{changequiv}`,
  lines 976–985): `IsGroupspace.update_cubeZero_mem_cubes_of_stepRel`,
  `IsGroupspace.update_mem_cubes_of_stepRel`.
* Section 14, Lemmas 14.9–14.10 (`\label{changequiv2}`, lines 987–997):
  `IsGroupspace.mem_cubes_succ_of_forall_stepRel`,
  `IsGroupspace.mem_cubes_of_le_succ_of_forall_stepRel`.
* Section 14, Lemma 14.11 (`\label{sim-cubequiv}`, lines 999–1004):
  `IsGroupspace.stepRel_apply_of_stepRel_on_height_le`.
* Section 14, Theorem 14.12 (`\label{eqmain}`, lines 1007–1013):
  `IsGroupspace.isGroupspaceCongruence_stepSetoid`,
  `IsGroupspace.isGroupspace_characteristicStruct`, `IsGroupspace.isKStep_characteristicStruct`,
  `IsNilspace.isNilspace_characteristicStruct`,
  `IsNilspace.isGroupspaceCongruence_and_isKStep_stepSetoid`.
* Section 15, opening paragraph on characteristic factors and tower maps (line 1022):
  `factorTransition`, `isGroupspaceMorphism_factorProj`, `surjective_factorProj`,
  `isGroupspaceMorphism_factorTransition`, `surjective_factorTransition`, `factorTransition_refl`,
  `factorTransition_comp_factorProj`, `factorTransition_comp`, `stepRel_zero_iff_true`,
  `instUniqueCharacteristicFactorZero`, `IsGroupspaceMorphism.eq_of_stepRel`, `factorDescend`,
  `existsUnique_groupspaceMorphism_comp_factorProj`, `IsGroupspace.isKStep_iff_stepRel_eq`,
  `characteristicIsoOfIsKStep`, `factorTransition_comp_characteristicIsoOfIsKStep`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2407_07815

/-! ### Push-forward cube structures and groupspace congruences -/

/-- The push-forward cube structure on a quotient `Quotient s` of `X`, whose $n$-dimensional cubes
are the composites `Quotient.mk s ∘ c` for $c \in C^n(X)$. -/
def pushforwardStruct {X : Type*} (C : CubeStructure X) (s : Setoid X) :
    CubeStructure (Quotient s) where
  cubes n := {c' | ∃ c ∈ C.cubes n, Quotient.mk s ∘ c = c'}

theorem pushforwardStruct_def {X : Type*} (C : CubeStructure X) (s : Setoid X) :
    pushforwardStruct C s = ⟨fun n ↦ {c' | ∃ c ∈ C.cubes n, Quotient.mk s ∘ c = c'}⟩ := rfl

@[simp, grind =]
theorem mem_pushforwardStruct_cubes {X : Type*} (C : CubeStructure X) (s : Setoid X) {n : ℕ}
    {c' : Cube n → Quotient s} :
    c' ∈ (pushforwardStruct C s).cubes n ↔ ∃ c ∈ C.cubes n, Quotient.mk s ∘ c = c' := Iff.rfl

/-- Postcomposing any cube $c \in C^n(X)$ with the quotient map yields a cube in
`pushforwardStruct C s`. -/
theorem quotientMk_comp_mem_pushforwardStruct_cubes {X : Type*} {C : CubeStructure X}
    (s : Setoid X) {n : ℕ} {c : Cube n → X} (hc : c ∈ C.cubes n) :
    Quotient.mk s ∘ c ∈ (pushforwardStruct C s).cubes n :=
  ⟨c, hc, rfl⟩

/-- The canonical quotient projection `Quotient.mk s : X → Quotient s` is a groupspace morphism
into the push-forward cube structure. -/
theorem isGroupspaceMorphism_quotientMk {X : Type*} (C : CubeStructure X) (s : Setoid X) :
    IsGroupspaceMorphism C (pushforwardStruct C s) (Quotient.mk s) :=
  fun _ _ hc ↦ ⟨_, hc, rfl⟩

/-- The push-forward cube structure of a groupspace satisfies presheaf closure for $\mathcal{G}$. -/
theorem IsGroupspace.pushforwardStruct_presheaf {X : Type*} {C : CubeStructure X}
    (hC : IsGroupspace C) (s : Setoid X) ⦃n m : ℕ⦄ ⦃ϕ : Cube n → Cube m⦄
    ⦃c' : Cube m → Quotient s⦄ (hϕ : IsGroupspaceCubeMorphism ϕ)
    (hc' : c' ∈ (pushforwardStruct C s).cubes m) :
    c' ∘ ϕ ∈ (pushforwardStruct C s).cubes n := by
  rcases hc' with ⟨c, hc, rfl⟩
  exact ⟨c ∘ ϕ, hC.presheaf hϕ hc, rfl⟩

/-- The push-forward cube structure of a nilspace satisfies presheaf closure for $\mathcal{N}$. -/
theorem IsNilspace.pushforwardStruct_presheaf {X : Type*} {C : CubeStructure X}
    (hC : IsNilspace C) (s : Setoid X) ⦃n m : ℕ⦄ ⦃ϕ : Cube n → Cube m⦄
    ⦃c' : Cube m → Quotient s⦄ (hϕ : IsNilspaceCubeMorphism ϕ)
    (hc' : c' ∈ (pushforwardStruct C s).cubes m) :
    c' ∘ ϕ ∈ (pushforwardStruct C s).cubes n := by
  rcases hc' with ⟨c, hc, rfl⟩
  exact ⟨c ∘ ϕ, hC.presheaf hϕ hc, rfl⟩

/-- The push-forward cube structure of a groupspace satisfies $1$-dimensional ergodicity. -/
theorem IsGroupspace.pushforwardStruct_ergodicity {X : Type*} {C : CubeStructure X}
    (hC : IsGroupspace C) (s : Setoid X) :
    (pushforwardStruct C s).cubes 1 = Set.univ := by
  ext c'
  simp only [mem_pushforwardStruct_cubes, Set.mem_univ, iff_true]
  exact ⟨fun v ↦ Quotient.out (c' v), hC.ergodicity ▸ Set.mem_univ _,
    funext fun v ↦ Quotient.out_eq (c' v)⟩

/-- An equivalence relation `s` on `X` is a congruence of a cube structure `C` if the push-forward
cube structure on `Quotient s` is a groupspace. -/
def IsGroupspaceCongruence {X : Type*} (C : CubeStructure X) (s : Setoid X) : Prop :=
  IsGroupspace (pushforwardStruct C s)

theorem isGroupspaceCongruence_def {X : Type*} (C : CubeStructure X) (s : Setoid X) :
    IsGroupspaceCongruence C s ↔ IsGroupspace (pushforwardStruct C s) := Iff.rfl

/-- For a groupspace `C`, an equivalence relation `s` is a congruence if and only if
`pushforwardStruct C s` satisfies the corner completion axiom. -/
theorem IsGroupspace.isGroupspaceCongruence_iff_completion {X : Type*} {C : CubeStructure X}
    (hC : IsGroupspace C) (s : Setoid X) :
    IsGroupspaceCongruence C s ↔
      ∀ (n : ℕ) (f : CornerDomain n → Quotient s),
        IsCorner (pushforwardStruct C s) n f →
          ∃ c' ∈ (pushforwardStruct C s).cubes n, ∀ v : CornerDomain n, c' v.1 = f v :=
  ⟨fun hs ↦ hs.completion,
    fun hcomp ↦ ⟨hC.pushforwardStruct_presheaf s, hC.pushforwardStruct_ergodicity s, hcomp⟩⟩

/-- For a nilspace `C`, any groupspace congruence `s` induces a nilspace structure on
`Quotient s`. -/
theorem IsNilspace.isNilspace_pushforwardStruct_of_isGroupspaceCongruence {X : Type*}
    {C : CubeStructure X} (hC : IsNilspace C) {s : Setoid X} (hs : IsGroupspaceCongruence C s) :
    IsNilspace (pushforwardStruct C s) where
  presheaf := hC.pushforwardStruct_presheaf s
  ergodicity := hs.ergodicity
  completion := hs.completion

/-! ### Higher-order relations $\sim_i$, point-spike cubes, and characteristic factors -/

/-- The $i$-th higher-order relation $x \sim_i y$ on `X`: there exist cubes
$c_1, c_2 \in C^{i+1}(X)$ with $c_1(1^{i+1}) = x$, $c_2(1^{i+1}) = y$, and $c_1(v) = c_2(v)$ for
every $v \in \{0,1\}^{i+1}_*$. -/
def StepRel {X : Type*} (C : CubeStructure X) (i : ℕ) (x y : X) : Prop :=
  ∃ c₁ ∈ C.cubes (i + 1), ∃ c₂ ∈ C.cubes (i + 1),
    c₁ (cubeOne (i + 1)) = x ∧ c₂ (cubeOne (i + 1)) = y ∧
      ∀ v : CornerDomain (i + 1), c₁ v.1 = c₂ v.1

theorem stepRel_def {X : Type*} (C : CubeStructure X) (i : ℕ) (x y : X) :
    StepRel C i x y ↔
      ∃ c₁ ∈ C.cubes (i + 1), ∃ c₂ ∈ C.cubes (i + 1),
        c₁ (cubeOne (i + 1)) = x ∧ c₂ (cubeOne (i + 1)) = y ∧
          ∀ v : CornerDomain (i + 1), c₁ v.1 = c₂ v.1 := Iff.rfl

/-- Reflexivity of $\sim_i$ in any groupspace, witnessed by constant $(i+1)$-cubes. -/
theorem IsGroupspace.stepRel_refl {X : Type*} {C : CubeStructure X} (hC : IsGroupspace C)
    (i : ℕ) (x : X) : StepRel C i x x :=
  ⟨Function.const (Cube (i + 1)) x, hC.const_mem_cubes (i + 1) x,
    Function.const (Cube (i + 1)) x, hC.const_mem_cubes (i + 1) x, rfl, rfl, fun _ ↦ rfl⟩

/-- Symmetry of $\sim_i$ in any cube structure. -/
theorem StepRel.symm {X : Type*} {C : CubeStructure X} {i : ℕ} {x y : X}
    (h : StepRel C i x y) : StepRel C i y x := by
  rcases h with ⟨c₁, hc₁, c₂, hc₂, hx, hy, hcorner⟩
  exact ⟨c₂, hc₂, c₁, hc₁, hy, hx, fun v ↦ (hcorner v).symm⟩

/-- Symmetry equivalence for the relation $\sim_i$. -/
theorem stepRel_comm {X : Type*} (C : CubeStructure X) (i : ℕ) (x y : X) :
    StepRel C i x y ↔ StepRel C i y x :=
  ⟨StepRel.symm, StepRel.symm⟩

/-- The $n$-cube taking value `x` at the all-one vertex $1^n$ and `y` at every vertex
$v \ne 1^n$. -/
def pointSpikeCube {X : Type*} (n : ℕ) (x y : X) (v : Cube n) : X :=
  if v = cubeOne n then x else y

theorem pointSpikeCube_def {X : Type*} (n : ℕ) (x y : X) :
    pointSpikeCube n x y = fun v ↦ if v = cubeOne n then x else y := rfl

@[simp, grind =]
theorem pointSpikeCube_cubeOne {X : Type*} (n : ℕ) (x y : X) :
    pointSpikeCube n x y (cubeOne n) = x := by
  simp [pointSpikeCube]

@[simp, grind =]
theorem pointSpikeCube_of_ne {X : Type*} {n : ℕ} (x y : X) {v : Cube n} (hv : v ≠ cubeOne n) :
    pointSpikeCube n x y v = y := by
  simp [pointSpikeCube, hv]

private lemma simplicialEmbed_eq_of_mem_threeCubeMaxSet_iff {n : ℕ} {v w : Cube (2 * n)}
    (hv : v ∈ threeCubeMaxSet n) (hw : w ∈ threeCubeMaxSet n) (z : Cube (cubeHeight v)) :
    simplicialEmbed v z = w ↔ v = w ∧ z = cubeOne (cubeHeight v) := by
  refine ⟨fun h ↦ ?_, fun ⟨hvw, hz⟩ ↦ by subst hvw hz; exact simplicialEmbed_cubeOne v⟩
  have hz : z = cubeOne (cubeHeight v) :=
    (simplicialEmbed_mem_threeCubeMaxSet_iff hv z).mp (h ▸ hw)
  exact ⟨by rwa [hz, simplicialEmbed_cubeOne] at h, hz⟩

/-- If $x \sim_i y$ in a groupspace, then the $(i+1)$-cube taking value `x` at $1^{i+1}$ and `y`
everywhere on $\{0,1\}^{i+1}_*$ belongs to $C^{i+1}(X)$. -/
theorem IsGroupspace.pointSpikeCube_mem_cubes_of_stepRel {X : Type*} {C : CubeStructure X}
    (hC : IsGroupspace C) {i : ℕ} {x y : X} (hxy : StepRel C i x y) :
    pointSpikeCube (i + 1) x y ∈ C.cubes (i + 1) := by
  classical
  rcases hxy with ⟨c₁, hc₁, c₂, hc₂, hx, hy, hcorner⟩
  let n := i + 1
  let w₁ : Cube (2 * n) := threeCubeDiag n (cubeOne n)
  have hw₁_max : w₁ ∈ threeCubeMaxSet n := threeCubeDiag_mem_threeCubeMaxSet n (cubeOne n)
  let f : threeCubeSet n → X := fun u ↦ if u.1 = w₁ then x else c₂ (threeCubeFold n u)
  have hf : IsCubePreserving C (isSimplicialCubeSet_threeCubeSet n) f := by
    rw [hC.isCubePreserving_iff_forall_isMaximalInCubeSet]
    intro v hvmax
    have hv : v ∈ threeCubeMaxSet n := mem_threeCubeMaxSet_iff_isMaximalInCubeSet.mpr hvmax
    let hm := cubeHeight_eq_of_mem_threeCubeMaxSet hv
    by_cases hvw : v = w₁
    · have heq :
          (fun z : Cube (cubeHeight v) ↦
            f ⟨simplicialEmbed v z,
              isSimplicialCubeSet_iff_range_simplicialEmbed.mp (isSimplicialCubeSet_threeCubeSet n)
                hvmax.1 ⟨z, rfl⟩⟩) =
          c₁ ∘ (fun z : Cube (cubeHeight v) ↦ z ∘ Fin.cast hm.symm) := by
        funext z
        have hiff := simplicialEmbed_eq_of_mem_threeCubeMaxSet_iff hv hw₁_max z
        dsimp only [f, Function.comp_apply]
        split_ifs with hsz
        · obtain ⟨_, rfl⟩ := hiff.mp hsz
          have hone : cubeOne (cubeHeight v) ∘ Fin.cast hm.symm = cubeOne n := rfl
          rw [hone, hx]
        · have hfold := threeCubeFold_simplicialEmbed_of_mem_threeCubeMaxSet hv z
          rw [hfold]
          have hzne : z ≠ cubeOne (cubeHeight v) := fun hz ↦ hsz (hiff.mpr ⟨hvw, hz⟩)
          have hcast_ne : z ∘ Fin.cast hm.symm ≠ cubeOne n := fun hc ↦ hzne <| funext fun j ↦ by
            simpa using congrFun hc (Fin.cast hm j)
          exact (hcorner ⟨z ∘ Fin.cast hm.symm, hcast_ne⟩).symm
      rw [heq]
      exact hC.presheaf (isGroupspaceCubeMorphism_comp_cast hm.symm) hc₁
    · have heq :
          (fun z : Cube (cubeHeight v) ↦
            f ⟨simplicialEmbed v z,
              isSimplicialCubeSet_iff_range_simplicialEmbed.mp (isSimplicialCubeSet_threeCubeSet n)
                hvmax.1 ⟨z, rfl⟩⟩) =
          (c₂ ∘ threeCubeFold n) ∘ (fun z : Cube (cubeHeight v) ↦
            ⟨simplicialEmbed v z,
              isSimplicialCubeSet_iff_range_simplicialEmbed.mp (isSimplicialCubeSet_threeCubeSet n)
                hvmax.1 ⟨z, rfl⟩⟩) := by
        funext z
        have hiff := simplicialEmbed_eq_of_mem_threeCubeMaxSet_iff hv hw₁_max z
        have hne : simplicialEmbed v z ≠ w₁ := fun h ↦ hvw (hiff.mp h).1
        simp [f, hne]
      rw [heq]
      exact hC.isCubePreserving_comp_threeCubeFold hc₂ v hvmax.1
  have hdiag := hC.comp_threeCubeDiag_mem_cubes_of_isCubePreserving hf
  have hdiag_eq :
      (fun z : Cube n ↦ f ⟨threeCubeDiag n z, threeCubeDiag_mem_threeCubeSet n z⟩) =
        pointSpikeCube n x y := by
    funext z
    dsimp only [f, pointSpikeCube]
    by_cases hz : z = cubeOne n
    · subst hz; simp [w₁]
    · have hne : threeCubeDiag n z ≠ w₁ := fun h ↦ hz (injective_threeCubeDiag n h)
      simpa [hne, hz] using hy
  rwa [hdiag_eq] at hdiag

/-- Transitivity of $\sim_i$ in any groupspace, proved via point-spike cubes. -/
theorem IsGroupspace.stepRel_trans {X : Type*} {C : CubeStructure X} (hC : IsGroupspace C)
    {i : ℕ} {x y z : X} (hxy : StepRel C i x y) (hyz : StepRel C i y z) :
    StepRel C i x z :=
  ⟨pointSpikeCube (i + 1) x y, hC.pointSpikeCube_mem_cubes_of_stepRel hxy,
    pointSpikeCube (i + 1) z y, hC.pointSpikeCube_mem_cubes_of_stepRel hyz.symm,
    pointSpikeCube_cubeOne (i + 1) x y, pointSpikeCube_cubeOne (i + 1) z y,
    fun v ↦ by simp [v.2]⟩

/-- For every groupspace `C` and $i \in \mathbb{N}$, $\sim_i$ is an equivalence relation on `X`. -/
theorem IsGroupspace.equivalence_stepRel {X : Type*} {C : CubeStructure X} (hC : IsGroupspace C)
    (i : ℕ) : Equivalence (StepRel C i) where
  refl := hC.stepRel_refl i
  symm h := h.symm
  trans := hC.stepRel_trans

/-- The setoid on a groupspace `X` defined by the $i$-th higher-order equivalence relation
$\sim_i$. -/
def stepSetoid {X : Type*} (C : CubeStructure X) (hC : IsGroupspace C) (i : ℕ) : Setoid X :=
  ⟨StepRel C i, hC.equivalence_stepRel i⟩

@[simp]
theorem stepSetoid_r {X : Type*} (C : CubeStructure X) (hC : IsGroupspace C) (i : ℕ)
    {x y : X} :
    (stepSetoid C hC i).r x y ↔ StepRel C i x y :=
  Iff.rfl

/-- The $i$-th characteristic factor $X_i = X / {\sim_i}$ of a groupspace `(X, C)`. -/
def CharacteristicFactor {X : Type*} (C : CubeStructure X) (hC : IsGroupspace C) (i : ℕ) : Type _ :=
  Quotient (stepSetoid C hC i)

/-- The push-forward cube structure on the $i$-th characteristic factor $X_i = X / {\sim_i}$. -/
def characteristicStruct {X : Type*} (C : CubeStructure X) (hC : IsGroupspace C) (i : ℕ) :
    CubeStructure (CharacteristicFactor C hC i) :=
  pushforwardStruct C (stepSetoid C hC i)

theorem characteristicStruct_def {X : Type*} (C : CubeStructure X) (hC : IsGroupspace C) (i : ℕ) :
    characteristicStruct C hC i = pushforwardStruct C (stepSetoid C hC i) := rfl

/-- The canonical factor projection $\pi_i : X \to X_i$ onto the $i$-th characteristic factor. -/
def factorProj {X : Type*} (C : CubeStructure X) (hC : IsGroupspace C) (i : ℕ) :
    X → CharacteristicFactor C hC i :=
  Quotient.mk (stepSetoid C hC i)

theorem factorProj_def {X : Type*} (C : CubeStructure X) (hC : IsGroupspace C) (i : ℕ) :
    factorProj C hC i = Quotient.mk (stepSetoid C hC i) := rfl

@[simp, grind =]
theorem factorProj_eq_iff {X : Type*} {C : CubeStructure X} (hC : IsGroupspace C) {i : ℕ}
    {x y : X} :
    factorProj C hC i x = factorProj C hC i y ↔ StepRel C i x y :=
  Quotient.eq

@[simp, grind =]
theorem mem_characteristicStruct_cubes {X : Type*} (C : CubeStructure X) (hC : IsGroupspace C)
    (i : ℕ) {n : ℕ} {c' : Cube n → CharacteristicFactor C hC i} :
    c' ∈ (characteristicStruct C hC i).cubes n ↔
      ∃ c ∈ C.cubes n, factorProj C hC i ∘ c = c' := Iff.rfl

/-- The canonical factor projection $\pi_i : X \to X_i$ is a groupspace morphism. -/
theorem isGroupspaceMorphism_factorProj {X : Type*} (C : CubeStructure X) (hC : IsGroupspace C)
    (i : ℕ) :
    IsGroupspaceMorphism C (characteristicStruct C hC i) (factorProj C hC i) :=
  isGroupspaceMorphism_quotientMk C (stepSetoid C hC i)

/-- The canonical factor projection $\pi_i : X \to X_i$ is surjective. -/
theorem surjective_factorProj {X : Type*} (C : CubeStructure X) (hC : IsGroupspace C) (i : ℕ) :
    Function.Surjective (factorProj C hC i) :=
  Quotient.mk_surjective

/-! ### Filtration monotonicity and vertex-perturbation lemmas -/

/-- Filtration monotonicity of $\sim_i$: if $k \le i$ and $x \sim_i y$ in a groupspace, then
$x \sim_k y$. -/
theorem IsGroupspace.stepRel_of_le {X : Type*} {C : CubeStructure X} (hC : IsGroupspace C)
    {k i : ℕ} (hki : k ≤ i) {x y : X} (hxy : StepRel C i x y) :
    StepRel C k x y := by
  rcases hxy with ⟨c₁, hc₁, c₂, hc₂, hx, hy, hcorner⟩
  have h : k + 1 ≤ i + 1 := Nat.add_le_add_right hki 1
  let ϕ : Cube (k + 1) → Cube (i + 1) := onesSuffixEmbed h
  refine ⟨c₁ ∘ ϕ, hC.presheaf (isGroupspaceCubeMorphism_onesSuffixEmbed h) hc₁,
    c₂ ∘ ϕ, hC.presheaf (isGroupspaceCubeMorphism_onesSuffixEmbed h) hc₂, ?_, ?_, ?_⟩
  · simpa [ϕ] using hx
  · simpa [ϕ] using hy
  · intro v
    exact hcorner ⟨ϕ v.1, onesSuffixEmbed_ne_cubeOne h v.2⟩

/-- Perturbing a cube $c \in C^{i+1}(X)$ at the origin $0^{i+1}$ from $y = c(0^{i+1})$ to an
element $x \sim_i y$ preserves membership in $C^{i+1}(X)$. -/
theorem IsGroupspace.update_cubeZero_mem_cubes_of_stepRel {X : Type*} {C : CubeStructure X}
    (hC : IsGroupspace C) {i : ℕ} {x y : X} {c : Cube (i + 1) → X}
    (hxy : StepRel C i x y) (hc : c ∈ C.cubes (i + 1)) (hcy : c (cubeZero (i + 1)) = y) :
    Function.update c (cubeZero (i + 1)) x ∈ C.cubes (i + 1) := by
  classical
  let n := i + 1
  let w₀ : Cube (2 * n) := threeCubeDiag n (cubeZero n)
  have hw₀_max : w₀ ∈ threeCubeMaxSet n := threeCubeDiag_mem_threeCubeMaxSet n (cubeZero n)
  let f : threeCubeSet n → X := fun u ↦ if u.1 = w₀ then x else c (threeCubeFlat n u)
  have hf : IsCubePreserving C (isSimplicialCubeSet_threeCubeSet n) f := by
    rw [hC.isCubePreserving_iff_forall_isMaximalInCubeSet]
    intro v hvmax
    have hv : v ∈ threeCubeMaxSet n := mem_threeCubeMaxSet_iff_isMaximalInCubeSet.mpr hvmax
    let hm := cubeHeight_eq_of_mem_threeCubeMaxSet hv
    by_cases hvw : v = w₀
    · have hspike : pointSpikeCube n x y ∈ C.cubes n :=
        hC.pointSpikeCube_mem_cubes_of_stepRel hxy
      have heq :
          (fun z : Cube (cubeHeight v) ↦
            f ⟨simplicialEmbed v z,
              isSimplicialCubeSet_iff_range_simplicialEmbed.mp (isSimplicialCubeSet_threeCubeSet n)
                hvmax.1 ⟨z, rfl⟩⟩) =
          pointSpikeCube n x y ∘ (fun z : Cube (cubeHeight v) ↦ z ∘ Fin.cast hm.symm) := by
        funext z
        have hiff := simplicialEmbed_eq_of_mem_threeCubeMaxSet_iff hv hw₀_max z
        dsimp only [f, Function.comp_apply]
        split_ifs with hsz
        · obtain ⟨_, rfl⟩ := hiff.mp hsz
          have hone : cubeOne (cubeHeight v) ∘ Fin.cast hm.symm = cubeOne n := rfl
          rw [hone, pointSpikeCube_cubeOne]
        · have hflat :
              threeCubeFlat n
                ⟨simplicialEmbed v z,
                  isSimplicialCubeSet_iff_range_simplicialEmbed.mp
                    (isSimplicialCubeSet_threeCubeSet n) hvmax.1 ⟨z, rfl⟩⟩ = cubeZero n := by
            funext k
            have hodd : v ⟨2 * k.val + 1, by omega⟩ = 0 := by
              rw [hvw]; exact threeCubeDiag_apply_odd (cubeZero n) k
            exact simplicialEmbed_apply_of_notMem z (notMem_cubeSupport.mpr hodd)
          have hzne : z ≠ cubeOne (cubeHeight v) := fun hz ↦ hsz (hiff.mpr ⟨hvw, hz⟩)
          have hcast_ne : z ∘ Fin.cast hm.symm ≠ cubeOne n := fun hc' ↦ hzne <| funext fun j ↦ by
            simpa using congrFun hc' (Fin.cast hm j)
          rw [hflat, hcy, pointSpikeCube_of_ne x y hcast_ne]
      rw [heq]
      exact hC.presheaf (isGroupspaceCubeMorphism_comp_cast hm.symm) hspike
    · have heq :
          (fun z : Cube (cubeHeight v) ↦
            f ⟨simplicialEmbed v z,
              isSimplicialCubeSet_iff_range_simplicialEmbed.mp (isSimplicialCubeSet_threeCubeSet n)
                hvmax.1 ⟨z, rfl⟩⟩) =
          (c ∘ threeCubeFlat n) ∘ (fun z : Cube (cubeHeight v) ↦
            ⟨simplicialEmbed v z,
              isSimplicialCubeSet_iff_range_simplicialEmbed.mp (isSimplicialCubeSet_threeCubeSet n)
                hvmax.1 ⟨z, rfl⟩⟩) := by
        funext z
        have hiff := simplicialEmbed_eq_of_mem_threeCubeMaxSet_iff hv hw₀_max z
        have hne : simplicialEmbed v z ≠ w₀ := fun h ↦ hvw (hiff.mp h).1
        simp [f, hne]
      rw [heq]
      exact hC.isCubePreserving_comp_threeCubeFlat hc v hvmax.1
  have hdiag := hC.comp_threeCubeDiag_mem_cubes_of_isCubePreserving hf
  have hdiag_eq :
      (fun z : Cube n ↦ f ⟨threeCubeDiag n z, threeCubeDiag_mem_threeCubeSet n z⟩) =
        Function.update c (cubeZero n) x := by
    funext z
    dsimp only [f]
    by_cases hz : z = cubeZero n
    · subst hz; simp [w₀]
    · have hne : threeCubeDiag n z ≠ w₀ := fun h ↦ hz (injective_threeCubeDiag n h)
      simp [hne, hz]
  rwa [hdiag_eq] at hdiag

/-- Perturbing a cube $c \in C^{i+1}(X)$ at any single vertex $w \in \{0,1\}^{i+1}$ from
$y = c(w)$ to an element $x \sim_i y$ preserves membership in $C^{i+1}(X)$. -/
theorem IsGroupspace.update_mem_cubes_of_stepRel {X : Type*} {C : CubeStructure X}
    (hC : IsGroupspace C) {i : ℕ} {x y : X} {w : Cube (i + 1)} {c : Cube (i + 1) → X}
    (hxy : StepRel C i x y) (hc : c ∈ C.cubes (i + 1)) (hcw : c w = y) :
    Function.update c w x ∈ C.cubes (i + 1) := by
  classical
  let n := i + 1
  let ρ : Cube n → Cube n := cubeReflectVec w
  have hρ : IsGroupspaceCubeMorphism ρ := isGroupspaceCubeMorphism_cubeReflectVec w
  have hcρ : c ∘ ρ ∈ C.cubes n := hC.presheaf hρ hc
  have hcρ0 : (c ∘ ρ) (cubeZero n) = y := by
    change c (cubeReflectVec w (cubeZero n)) = y
    rwa [cubeReflectVec_cubeZero_right]
  have hupd0 : Function.update (c ∘ ρ) (cubeZero n) x ∈ C.cubes n :=
    hC.update_cubeZero_mem_cubes_of_stepRel hxy hcρ hcρ0
  have hback := hC.presheaf hρ hupd0
  have heq : Function.update (c ∘ ρ) (cubeZero n) x ∘ ρ = Function.update c w x := by
    funext v
    simp only [Function.comp_apply]
    by_cases hvw : v = w
    · subst hvw
      have h0 : ρ v = cubeZero n := by
        simpa [ρ] using cubeReflectVec_involutive v (cubeZero n)
      simp [h0]
    · have hne0 : ρ v ≠ cubeZero n := fun h0 ↦ hvw <| by
        have h1 := congrArg ρ h0
        simpa [ρ, cubeReflectVec_involutive w v] using h1
      rw [Function.update_of_ne hne0, Function.update_of_ne hvw]
      exact congrArg c (cubeReflectVec_involutive w v)
  rwa [heq] at hback

/-- Vertexwise $\sim_i$-invariance of $C^{i+1}(X)$: if $c \in C^{i+1}(X)$ and $f(v) \sim_i c(v)$
for every $v \in \{0,1\}^{i+1}$, then $f \in C^{i+1}(X)$. -/
theorem IsGroupspace.mem_cubes_succ_of_forall_stepRel {X : Type*} {C : CubeStructure X}
    (hC : IsGroupspace C) {i : ℕ} {c f : Cube (i + 1) → X} (hc : c ∈ C.cubes (i + 1))
    (hfc : ∀ v : Cube (i + 1), StepRel C i (f v) (c v)) :
    f ∈ C.cubes (i + 1) := by
  classical
  suffices ∀ S : Finset (Cube (i + 1)),
      (fun v ↦ if v ∈ S then f v else c v) ∈ C.cubes (i + 1) by
    simpa using this Finset.univ
  intro S
  induction S using Finset.induction with
  | empty => simpa using hc
  | @insert w S hw ih =>
    let g : Cube (i + 1) → X := fun v ↦ if v ∈ S then f v else c v
    have hgw : g w = c w := by simp [g, hw]
    have hupd : Function.update g w (f w) ∈ C.cubes (i + 1) :=
      hC.update_mem_cubes_of_stepRel (hfc w) ih hgw
    have heq : Function.update g w (f w) = fun v ↦ if v ∈ insert w S then f v else c v := by
      funext v
      by_cases hvw : v = w
      · subst hvw; simp
      · simp [g, hvw]
    rwa [heq] at hupd

/-- Vertexwise $\sim_i$-invariance of $C^j(X)$ for $j \le i + 1$: if $c \in C^j(X)$ and
$f(v) \sim_i c(v)$ for every $v \in \{0,1\}^j$, then $f \in C^j(X)$. -/
theorem IsGroupspace.mem_cubes_of_le_succ_of_forall_stepRel {X : Type*} {C : CubeStructure X}
    (hC : IsGroupspace C) {i j : ℕ} (hj : j ≤ i + 1) {c f : Cube j → X} (hc : c ∈ C.cubes j)
    (hfc : ∀ v : Cube j, StepRel C i (f v) (c v)) :
    f ∈ C.cubes j := by
  rw [hC.mem_cubes_iff_comp_prefixProj hj] at hc ⊢
  exact hC.mem_cubes_succ_of_forall_stepRel hc fun w ↦ hfc (prefixProj hj w)

private lemma stepRel_cubeOne_of_forall_cornerDomain {X : Type*} {C : CubeStructure X}
    (hC : IsGroupspace C) {i : ℕ} {c₁ c₂ : Cube (i + 1) → X}
    (hc₁ : c₁ ∈ C.cubes (i + 1)) (hc₂ : c₂ ∈ C.cubes (i + 1))
    (hcorner : ∀ v : CornerDomain (i + 1), StepRel C i (c₁ v.1) (c₂ v.1)) :
    StepRel C i (c₁ (cubeOne (i + 1))) (c₂ (cubeOne (i + 1))) := by
  classical
  let c₂' : Cube (i + 1) → X := Function.update c₁ (cubeOne (i + 1)) (c₂ (cubeOne (i + 1)))
  have hc₂' : c₂' ∈ C.cubes (i + 1) := by
    refine hC.mem_cubes_succ_of_forall_stepRel hc₂ fun v ↦ ?_
    by_cases hv : v = cubeOne (i + 1)
    · subst hv; simp [c₂', hC.stepRel_refl]
    · simpa [c₂', hv] using hcorner ⟨v, hv⟩
  exact ⟨c₁, hc₁, c₂', hc₂', rfl, Function.update_self _ _ _,
    fun v ↦ (Function.update_of_ne v.2 _ _).symm⟩

/-- Propagation of $\sim_i$ from bounded-height vertices: if $c_1, c_2 \in C^n(X)$ satisfy
$c_1(v) \sim_i c_2(v)$ whenever $h(v) \le i$, then $c_1(v) \sim_i c_2(v)$ holds for every
$v \in \{0,1\}^n$. -/
theorem IsGroupspace.stepRel_apply_of_stepRel_on_height_le {X : Type*} {C : CubeStructure X}
    (hC : IsGroupspace C) {i n : ℕ} {c₁ c₂ : Cube n → X}
    (hc₁ : c₁ ∈ C.cubes n) (hc₂ : c₂ ∈ C.cubes n)
    (hlow : ∀ v : Cube n, cubeHeight v ≤ i → StepRel C i (c₁ v) (c₂ v)) (v : Cube n) :
    StepRel C i (c₁ v) (c₂ v) := by
  induction n with
  | zero => exact hlow v (Nat.le_trans (cubeHeight_le v) (Nat.zero_le i))
  | succ m ih =>
    by_cases him : i ≤ m
    · have hne_one : ∀ u : Cube (m + 1), u ≠ cubeOne (m + 1) → StepRel C i (c₁ u) (c₂ u) := by
        intro u hu
        obtain ⟨k, w, rfl⟩ := exists_faceEmbed_zero_of_ne_cubeOne hu
        exact ih (hC.presheaf (isGroupspaceCubeMorphism_faceEmbed k 0) hc₁)
          (hC.presheaf (isGroupspaceCubeMorphism_faceEmbed k 0) hc₂)
          (fun z hz ↦ hlow (faceEmbed k 0 z) (by simpa using hz)) w
      by_cases hv : v = cubeOne (m + 1)
      · subst hv
        have h : i + 1 ≤ m + 1 := Nat.add_le_add_right him 1
        let ϕ : Cube (i + 1) → Cube (m + 1) := onesSuffixEmbed h
        have h1 := stepRel_cubeOne_of_forall_cornerDomain hC
          (hC.presheaf (isGroupspaceCubeMorphism_onesSuffixEmbed h) hc₁)
          (hC.presheaf (isGroupspaceCubeMorphism_onesSuffixEmbed h) hc₂)
          (fun u ↦ hne_one (ϕ u.1) (onesSuffixEmbed_ne_cubeOne h u.2))
        simpa [ϕ] using h1
      · exact hne_one v hv
    · exact hlow v (Nat.le_trans (cubeHeight_le v) (by omega))

/-! ### Main congruence theorem for $\sim_i$ -/

/-- For any groupspace `(X, C)` and $i \in \mathbb{N}$, the equivalence relation $\sim_i$ is a
groupspace congruence on `X`. -/
theorem IsGroupspace.isGroupspaceCongruence_stepSetoid {X : Type*} {C : CubeStructure X}
    (hC : IsGroupspace C) (i : ℕ) :
    IsGroupspaceCongruence C (stepSetoid C hC i) := by
  rw [hC.isGroupspaceCongruence_iff_completion]
  intro n f hf
  cases n with
  | zero =>
    obtain ⟨c, hc⟩ := hC.nonempty_cubes_zero
    exact ⟨factorProj C hC i ∘ c, ⟨c, hc, rfl⟩, fun v ↦ isEmptyElim v⟩
  | succ d =>
    let S : Set (Cube (d + 1)) := {v | v ≠ cubeOne (d + 1) ∧ cubeHeight v ≤ i}
    have hS : IsSimplicialCubeSet S := by
      rw [isSimplicialCubeSet_iff_le]
      intro v w hv hle
      have hhw : cubeHeight w ≤ cubeHeight v := by
        rw [cubeHeight_def, cubeHeight_def]
        exact Finset.sum_le_sum fun r _ ↦ hle r
      have hvlt : cubeHeight v < d + 1 := ne_cubeOne_iff_cubeHeight_lt.mp hv.1
      exact ⟨ne_cubeOne_iff_cubeHeight_lt.mpr (Nat.lt_of_le_of_lt hhw hvlt),
        Nat.le_trans hhw hv.2⟩
    let f' : S → X := fun u ↦ Quotient.out (f ⟨u.1, u.2.1⟩)
    have hf'_proj : ∀ u : S, factorProj C hC i (f' u) = f ⟨u.1, u.2.1⟩ :=
      fun u ↦ Quotient.out_eq (f ⟨u.1, u.2.1⟩)
    have hf'_pres : IsCubePreserving C hS f' := by
      intro v hv
      obtain ⟨j, x₀, hx₀⟩ := exists_faceEmbed_zero_of_ne_cubeOne hv.1
      obtain ⟨g_j, hg_j, hg_j_eq⟩ := hf j
      let ψ : Cube (cubeHeight v) → Cube d := Fin.removeNth j ∘ simplicialEmbed v
      have hψ : IsGroupspaceCubeMorphism ψ :=
        (isGroupspaceCubeMorphism_removeNth j).comp (isGroupspaceCubeMorphism_simplicialEmbed v)
      have hgj_ψ : g_j ∘ ψ ∈ C.cubes (cubeHeight v) := hC.presheaf hψ hg_j
      have hface_ψ : ∀ w : Cube (cubeHeight v), faceEmbed j 0 (ψ w) = simplicialEmbed v w := by
        intro w
        have hvj : v j = 0 := by rw [← hx₀, faceEmbed_apply_self]
        have hj_not : j ∉ cubeSupport v := notMem_cubeSupport.mpr hvj
        have hswj : simplicialEmbed v w j = 0 := simplicialEmbed_apply_of_notMem w hj_not
        simp [faceEmbed_def, ψ, ← hswj]
      refine hC.mem_cubes_of_le_succ_of_forall_stepRel (Nat.le_succ_of_le hv.2) hgj_ψ fun w ↦ ?_
      rw [← factorProj_eq_iff hC]
      have hmem : simplicialEmbed v w ∈ S :=
        isSimplicialCubeSet_iff_range_simplicialEmbed.mp hS hv ⟨w, rfl⟩
      rw [hf'_proj ⟨simplicialEmbed v w, hmem⟩]
      have hg_app := congrFun hg_j_eq (ψ w)
      dsimp only [Function.comp_apply] at hg_app ⊢
      exact (congrArg f (Subtype.ext (hface_ψ w))).symm.trans hg_app.symm
    obtain ⟨c, hc, hc_ext⟩ := hC.exists_mem_cubes_extend_of_isCubePreserving hS f' hf'_pres
    refine ⟨factorProj C hC i ∘ c, ⟨c, hc, rfl⟩, fun u ↦ ?_⟩
    obtain ⟨j, w₀, hw₀⟩ := exists_faceEmbed_zero_of_ne_cubeOne u.2
    obtain ⟨g_j, hg_j, hg_j_eq⟩ := hf j
    have hlow : ∀ w : Cube d, cubeHeight w ≤ i →
        StepRel C i ((c ∘ faceEmbed j 0) w) (g_j w) := by
      intro w hw
      have hzS : faceEmbed j 0 w ∈ S :=
        ⟨faceEmbed_zero_ne_cubeOne j w, by simpa using hw⟩
      rw [← factorProj_eq_iff hC]
      dsimp only [Function.comp_apply]
      rw [hc_ext ⟨faceEmbed j 0 w, hzS⟩, hf'_proj ⟨faceEmbed j 0 w, hzS⟩]
      exact (congrFun hg_j_eq w).symm
    have hstep := hC.stepRel_apply_of_stepRel_on_height_le
      (hC.presheaf (isGroupspaceCubeMorphism_faceEmbed j 0) hc) hg_j hlow w₀
    have hproj_eq : factorProj C hC i (c (faceEmbed j 0 w₀)) = factorProj C hC i (g_j w₀) :=
      (factorProj_eq_iff hC).mpr hstep
    have hg_w₀ := congrFun hg_j_eq w₀
    dsimp only [Function.comp_apply] at hg_w₀ ⊢
    exact (congrArg (factorProj C hC i ∘ c) hw₀.symm).trans
      (hproj_eq.trans (hg_w₀.trans (congrArg f (Subtype.ext hw₀))))

/-- For any groupspace `(X, C)` and $i \in \mathbb{N}$, the $i$-th characteristic factor
$X_i = X / {\sim_i}$ equipped with `characteristicStruct C hC i` is a groupspace. -/
theorem IsGroupspace.isGroupspace_characteristicStruct {X : Type*} {C : CubeStructure X}
    (hC : IsGroupspace C) (i : ℕ) :
    IsGroupspace (characteristicStruct C hC i) :=
  hC.isGroupspaceCongruence_stepSetoid i

/-- For any groupspace `(X, C)` and $i \in \mathbb{N}$, the $i$-th characteristic factor
$X_i = X / {\sim_i}$ is an $i$-step cube structure. -/
theorem IsGroupspace.isKStep_characteristicStruct {X : Type*} {C : CubeStructure X}
    (hC : IsGroupspace C) (i : ℕ) :
    IsKStep i (characteristicStruct C hC i) := by
  rintro c₁ c₂ ⟨c₁', hc₁', rfl⟩ ⟨c₂', hc₂', rfl⟩ hcorner
  have hrel : ∀ v : CornerDomain (i + 1), StepRel C i (c₁' v.1) (c₂' v.1) :=
    fun v ↦ (factorProj_eq_iff hC).mp (hcorner v)
  have hone : StepRel C i (c₁' (cubeOne (i + 1))) (c₂' (cubeOne (i + 1))) :=
    stepRel_cubeOne_of_forall_cornerDomain hC hc₁' hc₂' hrel
  funext v
  by_cases hv : v = cubeOne (i + 1)
  · subst hv
    exact (factorProj_eq_iff hC).mpr hone
  · exact hcorner ⟨v, hv⟩

/-- For any nilspace `(X, C)` and $i \in \mathbb{N}$, the equivalence relation $\sim_i$ is a
groupspace congruence on `X`. -/
theorem IsNilspace.isGroupspaceCongruence_stepSetoid {X : Type*} {C : CubeStructure X}
    (hC : IsNilspace C) (i : ℕ) :
    IsGroupspaceCongruence C (stepSetoid C hC.isGroupspace i) :=
  hC.isGroupspace.isGroupspaceCongruence_stepSetoid i

/-- For any nilspace `(X, C)` and $i \in \mathbb{N}$, the $i$-th characteristic factor
$X_i = X / {\sim_i}$ equipped with `characteristicStruct C hC.isGroupspace i` is a nilspace. -/
theorem IsNilspace.isNilspace_characteristicStruct {X : Type*} {C : CubeStructure X}
    (hC : IsNilspace C) (i : ℕ) :
    IsNilspace (characteristicStruct C hC.isGroupspace i) :=
  hC.isNilspace_pushforwardStruct_of_isGroupspaceCongruence
    (hC.isGroupspaceCongruence_stepSetoid i)

/-- For any nilspace `(X, C)` and $i \in \mathbb{N}$, the $i$-th characteristic factor
$X_i = X / {\sim_i}$ is an $i$-step cube structure. -/
theorem IsNilspace.isKStep_characteristicStruct {X : Type*} {C : CubeStructure X}
    (hC : IsNilspace C) (i : ℕ) :
    IsKStep i (characteristicStruct C hC.isGroupspace i) :=
  hC.isGroupspace.isKStep_characteristicStruct i

/-- For any nilspace `(X, C)` and $i \in \mathbb{N}$, $\sim_i$ is a groupspace congruence and
$X / {\sim_i}$ is an $i$-step cube structure. -/
theorem IsNilspace.isGroupspaceCongruence_and_isKStep_stepSetoid {X : Type*} {C : CubeStructure X}
    (hC : IsNilspace C) (i : ℕ) :
    IsGroupspaceCongruence C (stepSetoid C hC.isGroupspace i) ∧
      IsKStep i (characteristicStruct C hC.isGroupspace i) :=
  ⟨hC.isGroupspaceCongruence_stepSetoid i, hC.isKStep_characteristicStruct i⟩

/-! ### Coherent characteristic-factor tower and universal property -/

/-- The canonical transition morphism $\pi_{i,j} : X_i \to X_j$ ($j \le i$) between characteristic
factors of a groupspace, induced directly by `Quotient.lift`. -/
def factorTransition {X : Type*} {C : CubeStructure X} (hC : IsGroupspace C) {j i : ℕ}
    (hji : j ≤ i) : CharacteristicFactor C hC i → CharacteristicFactor C hC j :=
  Quotient.lift (factorProj C hC j) fun _ _ hxy ↦
    (factorProj_eq_iff hC).mpr (hC.stepRel_of_le hji hxy)

@[simp, grind =]
theorem factorTransition_factorProj {X : Type*} {C : CubeStructure X} (hC : IsGroupspace C)
    {j i : ℕ} (hji : j ≤ i) (x : X) :
    factorTransition hC hji (factorProj C hC i x) = factorProj C hC j x := rfl

@[simp, grind =]
theorem factorTransition_comp_factorProj {X : Type*} {C : CubeStructure X} (hC : IsGroupspace C)
    {j i : ℕ} (hji : j ≤ i) :
    factorTransition hC hji ∘ factorProj C hC i = factorProj C hC j := rfl

@[simp, grind =]
theorem factorTransition_refl {X : Type*} {C : CubeStructure X} (hC : IsGroupspace C) {i : ℕ}
    (hii : i ≤ i := le_rfl) :
    factorTransition hC hii = id :=
  funext (Quotient.ind fun _ ↦ rfl)

@[simp, grind =]
theorem factorTransition_comp {X : Type*} {C : CubeStructure X} (hC : IsGroupspace C) {k j i : ℕ}
    (hkj : k ≤ j) (hji : j ≤ i) :
    factorTransition hC hkj ∘ factorTransition hC hji = factorTransition hC (hkj.trans hji) :=
  funext (Quotient.ind fun _ ↦ rfl)

@[simp, grind =]
theorem factorTransition_factorTransition {X : Type*} {C : CubeStructure X} (hC : IsGroupspace C)
    {k j i : ℕ} (hkj : k ≤ j) (hji : j ≤ i) (q : CharacteristicFactor C hC i) :
    factorTransition hC hkj (factorTransition hC hji q) = factorTransition hC (hkj.trans hji) q :=
  congrFun (factorTransition_comp hC hkj hji) q

/-- Every transition map $\pi_{i,j} : X_i \to X_j$ ($j \le i$) is a groupspace morphism. -/
theorem isGroupspaceMorphism_factorTransition {X : Type*} {C : CubeStructure X}
    (hC : IsGroupspace C) {j i : ℕ} (hji : j ≤ i) :
    IsGroupspaceMorphism (characteristicStruct C hC i) (characteristicStruct C hC j)
      (factorTransition hC hji) := by
  rintro n _ ⟨c, hc, rfl⟩
  exact ⟨c, hc, rfl⟩

/-- Every transition map $\pi_{i,j} : X_i \to X_j$ ($j \le i$) is surjective. -/
theorem surjective_factorTransition {X : Type*} {C : CubeStructure X} (hC : IsGroupspace C)
    {j i : ℕ} (hji : j ≤ i) :
    Function.Surjective (factorTransition hC hji) :=
  Quotient.ind fun x ↦ ⟨factorProj C hC i x, rfl⟩

/-- In any groupspace, every pair of elements satisfies $x \sim_0 y$ by $1$-ergodicity. -/
theorem IsGroupspace.stepRel_zero {X : Type*} {C : CubeStructure X} (hC : IsGroupspace C)
    (x y : X) : StepRel C 0 x y :=
  ⟨pointSpikeCube 1 x x, hC.ergodicity ▸ Set.mem_univ _,
    pointSpikeCube 1 y x, hC.ergodicity ▸ Set.mem_univ _,
    pointSpikeCube_cubeOne 1 x x, pointSpikeCube_cubeOne 1 y x, fun v ↦ by simp [v.2]⟩

/-- Characterization of $\sim_0$ in a groupspace: `StepRel C 0 x y` holds universally. -/
theorem stepRel_zero_iff_true {X : Type*} {C : CubeStructure X} (hC : IsGroupspace C) (x y : X) :
    StepRel C 0 x y ↔ True :=
  iff_true_intro (hC.stepRel_zero x y)

/-- The $0$-th characteristic factor $X_0 = X / {\sim_0}$ of a groupspace is a subsingleton. -/
instance instSubsingletonCharacteristicFactorZero {X : Type*} (C : CubeStructure X)
    (hC : IsGroupspace C) : Subsingleton (CharacteristicFactor C hC 0) :=
  ⟨Quotient.ind₂ fun x y ↦ (factorProj_eq_iff hC).mpr (hC.stepRel_zero x y)⟩

/-- The $0$-th characteristic factor $X_0 = X / {\sim_0}$ of a groupspace is a $1$-point space. -/
noncomputable instance instUniqueCharacteristicFactorZero {X : Type*} (C : CubeStructure X)
    (hC : IsGroupspace C) : Unique (CharacteristicFactor C hC 0) where
  default := factorProj C hC 0 hC.nonempty.some
  uniq _ := Subsingleton.elim _ _

/-- Any groupspace morphism into an $i$-step cube structure is constant on $\sim_i$-classes. -/
theorem IsGroupspaceMorphism.eq_of_stepRel {X Y : Type*} {C : CubeStructure X}
    {D : CubeStructure Y} {m : X → Y} (hm : IsGroupspaceMorphism C D m) {i : ℕ}
    (hi : IsKStep i D) {x y : X} (hxy : StepRel C i x y) :
    m x = m y := by
  rcases hxy with ⟨c₁, hc₁, c₂, hc₂, hx, hy, hcorner⟩
  have heq : m ∘ c₁ = m ∘ c₂ := hi (hm hc₁) (hm hc₂) fun v ↦ congrArg m (hcorner v)
  exact hx ▸ hy ▸ congrFun heq (cubeOne (i + 1))

/-- Canonical descent $\bar{m} : X_i \to Y$ of a groupspace morphism $m : X \to Y$ into an $i$-step
cube structure `(Y, D)`. -/
def factorDescend {X Y : Type*} {C : CubeStructure X} {D : CubeStructure Y}
    (hC : IsGroupspace C) {i : ℕ} (hi : IsKStep i D) (m : X → Y)
    (hm : IsGroupspaceMorphism C D m) : CharacteristicFactor C hC i → Y :=
  Quotient.lift m fun _ _ hxy ↦ hm.eq_of_stepRel hi hxy

@[simp, grind =]
theorem factorDescend_factorProj {X Y : Type*} {C : CubeStructure X} {D : CubeStructure Y}
    (hC : IsGroupspace C) {i : ℕ} (hi : IsKStep i D) (m : X → Y)
    (hm : IsGroupspaceMorphism C D m) (x : X) :
    factorDescend hC hi m hm (factorProj C hC i x) = m x := rfl

@[simp, grind =]
theorem factorDescend_comp_factorProj {X Y : Type*} {C : CubeStructure X} {D : CubeStructure Y}
    (hC : IsGroupspace C) {i : ℕ} (hi : IsKStep i D) (m : X → Y)
    (hm : IsGroupspaceMorphism C D m) :
    factorDescend hC hi m hm ∘ factorProj C hC i = m := rfl

/-- The descended map `factorDescend` is a groupspace morphism from $X_i$ into `D`. -/
theorem isGroupspaceMorphism_factorDescend {X Y : Type*} {C : CubeStructure X}
    {D : CubeStructure Y} (hC : IsGroupspace C) {i : ℕ} (hi : IsKStep i D) (m : X → Y)
    (hm : IsGroupspaceMorphism C D m) :
    IsGroupspaceMorphism (characteristicStruct C hC i) D (factorDescend hC hi m hm) := by
  rintro n _ ⟨c, hc, rfl⟩
  exact hm hc

/-- Uniqueness of any map $g : X_i \to Y$ satisfying $g \circ \pi_i = m$. -/
theorem eq_factorDescend_of_comp_factorProj {X Y : Type*} {C : CubeStructure X}
    {D : CubeStructure Y} (hC : IsGroupspace C) {i : ℕ} (hi : IsKStep i D) {m : X → Y}
    (hm : IsGroupspaceMorphism C D m) {g : CharacteristicFactor C hC i → Y}
    (hg : g ∘ factorProj C hC i = m) :
    g = factorDescend hC hi m hm :=
  funext (Quotient.ind fun x ↦ congrFun hg x)

/-- Universal property of $X_i$ as the unique largest $i$-step factor of $X$: every groupspace
morphism $m : X \to Y$ into an $i$-step cube structure factors uniquely through $\pi_i : X \to X_i$,
and the induced map is a groupspace morphism. -/
theorem existsUnique_groupspaceMorphism_comp_factorProj {X Y : Type*} {C : CubeStructure X}
    {D : CubeStructure Y} (hC : IsGroupspace C) {i : ℕ} (hi : IsKStep i D) {m : X → Y}
    (hm : IsGroupspaceMorphism C D m) :
    ∃! mBar : CharacteristicFactor C hC i → Y,
      mBar ∘ factorProj C hC i = m ∧
        IsGroupspaceMorphism (characteristicStruct C hC i) D mBar :=
  ⟨factorDescend hC hi m hm, ⟨rfl, isGroupspaceMorphism_factorDescend hC hi m hm⟩,
    fun _ ⟨hg, _⟩ ↦ eq_factorDescend_of_comp_factorProj hC hi hm hg⟩

/-- Set-level universal property of $\pi_i : X \to X_i$ for morphisms into $i$-step targets: there
exists a unique map $\bar{m} : X_i \to Y$ with $\bar{m} \circ \pi_i = m$, and $\bar{m}$ is
automatically a groupspace morphism. -/
theorem existsUnique_comp_factorProj {X Y : Type*} {C : CubeStructure X}
    {D : CubeStructure Y} (hC : IsGroupspace C) {i : ℕ} (hi : IsKStep i D) {m : X → Y}
    (hm : IsGroupspaceMorphism C D m) :
    ∃! mBar : CharacteristicFactor C hC i → Y, mBar ∘ factorProj C hC i = m :=
  ⟨factorDescend hC hi m hm, rfl, fun _ hg ↦ eq_factorDescend_of_comp_factorProj hC hi hm hg⟩

/-- A groupspace `(X, C)` is $k$-step if and only if $\sim_k$ is the equality relation on `X`. -/
theorem IsGroupspace.isKStep_iff_stepRel_eq {X : Type*} {C : CubeStructure X}
    (hC : IsGroupspace C) {k : ℕ} :
    IsKStep k C ↔ ∀ x y : X, StepRel C k x y ↔ x = y := by
  refine ⟨fun hk x y ↦ ⟨(isGroupspaceMorphism_id C).eq_of_stepRel hk, ?_⟩,
    fun heq c₁ c₂ hc₁ hc₂ hcorner ↦ ?_⟩
  · rintro rfl
    exact hC.stepRel_refl k x
  · have hone : c₁ (cubeOne (k + 1)) = c₂ (cubeOne (k + 1)) :=
      (heq _ _).mp ⟨c₁, hc₁, c₂, hc₂, rfl, rfl, hcorner⟩
    funext v
    by_cases hv : v = cubeOne (k + 1)
    · subst hv; exact hone
    · exact hcorner ⟨v, hv⟩

/-- Canonical groupspace isomorphism $X \simeq X_k$ for a $k$-step groupspace `(X, C)`, whose
underlying forward bijection is `factorProj C hC k`. -/
def characteristicIsoOfIsKStep {X : Type*} {C : CubeStructure X} (hC : IsGroupspace C) {k : ℕ}
    (hk : IsKStep k C) : GroupspaceIso C (characteristicStruct C hC k) where
  toEquiv :=
    { toFun := factorProj C hC k
      invFun := factorDescend hC hk id (isGroupspaceMorphism_id C)
      left_inv := fun _ ↦ rfl
      right_inv := Quotient.ind fun _ ↦ rfl }
  map_cubes n c := by
    refine ⟨?_, fun hc ↦ ⟨c, hc, rfl⟩⟩
    rintro ⟨c', hc', heq⟩
    have hcc' : c = c' := funext fun v ↦ by
      have hrel : StepRel C k (c' v) (c v) := (factorProj_eq_iff hC).mp (congrFun heq v)
      exact ((hC.isKStep_iff_stepRel_eq.mp hk (c' v) (c v)).mp hrel).symm
    rwa [hcc']

@[simp, grind =]
theorem coe_characteristicIsoOfIsKStep {X : Type*} {C : CubeStructure X} (hC : IsGroupspace C)
    {k : ℕ} (hk : IsKStep k C) :
    ((characteristicIsoOfIsKStep hC hk).toEquiv : X → CharacteristicFactor C hC k) =
      factorProj C hC k := rfl

theorem characteristicIsoOfIsKStep_apply {X : Type*} {C : CubeStructure X} (hC : IsGroupspace C)
    {k : ℕ} (hk : IsKStep k C) (x : X) :
    (characteristicIsoOfIsKStep hC hk).toEquiv x = factorProj C hC k x := rfl

@[simp, grind =]
theorem characteristicIsoOfIsKStep_symm_factorProj {X : Type*} {C : CubeStructure X}
    (hC : IsGroupspace C) {k : ℕ} (hk : IsKStep k C) (x : X) :
    (characteristicIsoOfIsKStep hC hk).toEquiv.symm (factorProj C hC k x) = x := rfl

/-- For a $k$-step groupspace `(X, C)` and $i \le k$, composing the tower transition map
$\pi_{k,i} : X_k \to X_i$ with the canonical isomorphism $X \simeq X_k$ recovers $\pi_i$. -/
theorem factorTransition_comp_characteristicIsoOfIsKStep {X : Type*} {C : CubeStructure X}
    (hC : IsGroupspace C) {i k : ℕ} (hk : IsKStep k C) (hik : i ≤ k) :
    factorTransition hC hik ∘ (characteristicIsoOfIsKStep hC hk).toEquiv = factorProj C hC i := rfl

end Papers.arxiv_2407_07815
