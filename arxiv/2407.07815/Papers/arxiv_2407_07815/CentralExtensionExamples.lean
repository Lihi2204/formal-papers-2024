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

public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Papers.arxiv_2407_07815.HigherDegreeAbelian

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group

/-!
# Examples of Higher-Step Groupspaces from Central Subgroups

This module formalizes Section 10 (`\label{exhigh}`, lines 692–717) of Balázs Szegedy,
*A higher-order generalization of group theory* (`arXiv:2407.07815v1`), constructing for every
group $G$, central subgroup $Z \le Z(G)$, and integer $k \ge 1$ the $k$-step groupspace structure
$\mathcal{H}_{Z,k}(G)$ obtained by multiplying cubes in $\mathcal{D}_k(Z)$ with cubes in
$\mathcal{D}_1(G)$, together with exact step-degree and non-nilspace criteria and a concrete
infinite family of higher-step groupspaces that are not nilspaces, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2407_07815.centralSubgroupCommGroup`,
  `centralSubgroupCommGroup_toGroup`: diamond-free `CommGroup Z` structure on a central subgroup
  $Z \le Z(G)$ sharing `Z.toGroup` definitionally.
* `Papers.arxiv_2407_07815.centralExtStruct`, `mem_centralExtStruct_cubes_iff`,
  `mem_centralExtStruct_cubes_iff_right`, `degreeOneStruct_cubes_subset_centralExtStruct`,
  `coe_mem_centralExtStruct_of_mem_mulHigherDegreeStruct`,
  `quotientMk_comp_mem_degreeOneStruct_of_mem_centralExtStruct`: the cube structure
  $\mathcal{H}_{Z,k}(G)$ on $G$, left/right factorization characterizations, inclusions of
  $\mathcal{D}_1(G)$ and $\mathcal{D}_k(Z)$, and projection to $\mathcal{D}_1(G / Z)$.
* `Papers.arxiv_2407_07815.mem_degreeOneStruct_cubes_iff_comp_two`,
  `inv_mul_mem_degreeOneStruct_of_quotient_eq`: $2$-cube test for $\mathcal{D}_1$ and proof that
  if $c_1, c_2 \in C^n(\mathcal{D}_1(G))$ agree modulo a central subgroup $Z$, then
  $x \mapsto c_1(x)^{-1} c_2(x)$ defines a cube in $C^n(\mathcal{D}_1(Z))$.
* `Papers.arxiv_2407_07815.isGroupspace_centralExtStruct`, `isKStep_centralExtStruct`,
  `centralExtStruct_one_eq_degreeOneStruct`: for $k \ge 1$, $\mathcal{H}_{Z,k}(G)$ is a $k$-step
  groupspace, coinciding with $\mathcal{D}_1(G)$ at $k = 1$.
* `Papers.arxiv_2407_07815.not_isKStep_pred_centralExtStruct`,
  `not_isNilspace_centralExtStruct_of_noncomm_quotient`: exact step degree $k$ when $Z$ is
  nontrivial ($k \ge 2$) and failure of the nilspace presheaf axiom whenever $G / Z$ is
  non-commutative.
* `Papers.arxiv_2407_07815.exampleNonNilspaceGroup`, `exampleCentralSubgroup`,
  `exampleCentralSubgroup_le_center`, `isGroupspace_exampleCentralExtStruct`,
  `isKStep_exampleCentralExtStruct`, `not_isKStep_pred_exampleCentralExtStruct`,
  `not_isNilspace_exampleCentralExtStruct`, `exists_higherStep_nonNilspace_groupspace`: explicit
  higher-step non-nilspace groupspaces on $S_3 \times C_2$ for every $k \ge 2$.

## Source correspondence

* Section 10, definition of $\mathcal{H}_{Z,k}(G)$ (line 694): `centralExtStruct`,
  `mem_centralExtStruct_cubes_iff`, `mem_centralExtStruct_cubes_iff_right`.
* Section 10, Lemma 10.2 (`\label{rescube}`, lines 701–710):
  `mem_degreeOneStruct_cubes_iff_comp_two`, `inv_mul_mem_degreeOneStruct_of_quotient_eq`.
* Section 10, Theorem 10.1 (`\label{groupex}`, lines 696 & 713–716):
  `isGroupspace_centralExtStruct`, `isKStep_centralExtStruct`.
* Section 10, opening claim on higher-step non-nilspace families (line 694):
  `not_isKStep_pred_centralExtStruct`, `not_isNilspace_centralExtStruct_of_noncomm_quotient`,
  `isGroupspace_exampleCentralExtStruct`, `isKStep_exampleCentralExtStruct`,
  `not_isKStep_pred_exampleCentralExtStruct`, `not_isNilspace_exampleCentralExtStruct`,
  `exists_higherStep_nonNilspace_groupspace`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2407_07815

/-! ### Central subgroup helpers -/

private theorem normal_of_le_center {G : Type*} [Group G] {Z : Subgroup G}
    (hZ : Z ≤ Subgroup.center G) : Z.Normal :=
  ⟨fun z hz g ↦ by
    have hcomm : g * z = z * g := Subgroup.mem_center_iff.mp (hZ hz) g
    rwa [hcomm, mul_inv_cancel_right]⟩

/-- Commutative group structure on a central subgroup $Z \le Z(G)$ whose underlying `Group Z`
instance is definitionally `Z.toGroup`. -/
@[instance_reducible]
def centralSubgroupCommGroup {G : Type*} [Group G] (Z : Subgroup G)
    (hZ : Z ≤ Subgroup.center G) : CommGroup Z :=
  { (inferInstance : Group Z) with
    mul_comm := fun a b ↦ Subtype.ext (Subgroup.mem_center_iff.mp (hZ b.2) a.1) }

/-- The `Group Z` structure underlying `centralSubgroupCommGroup Z hZ` coincides definitionally
with the subgroup's canonical `Group Z` instance. -/
theorem centralSubgroupCommGroup_toGroup {G : Type*} [Group G] (Z : Subgroup G)
    (hZ : Z ≤ Subgroup.center G) :
    (centralSubgroupCommGroup Z hZ).toGroup = (inferInstance : Group Z) := rfl

/-! ### The cube structure $\mathcal{H}_{Z,k}(G)$ and basic inclusions -/

/-- The cube structure $\mathcal{H}_{Z,k}(G)$ on a group $G$ associated to a central subgroup
$Z \le Z(G)$ and degree $k \in \mathbb{N}$: an $n$-cube $c : \{0,1\}^n \to G$ belongs to
$C^n(\mathcal{H}_{Z,k}(G))$ iff $c(x) = f(x) g(x)$ for some $f \in C^n(\mathcal{D}_k(Z))$ and
$g \in C^n(\mathcal{D}_1(G))$. -/
def centralExtStruct (G : Type*) [Group G] (Z : Subgroup G)
    (hZ : Z ≤ Subgroup.center G) (k : ℕ) : CubeStructure G where
  cubes n := {c : Cube n → G |
    ∃ f ∈ (@mulHigherDegreeStruct Z (centralSubgroupCommGroup Z hZ) k).cubes n,
      ∃ g ∈ (degreeOneStruct G).cubes n, ∀ x : Cube n, c x = (f x : G) * g x}

/-- Explicit set-builder formula for `centralExtStruct G Z hZ k`. -/
theorem centralExtStruct_def (G : Type*) [Group G] (Z : Subgroup G)
    (hZ : Z ≤ Subgroup.center G) (k : ℕ) :
    centralExtStruct G Z hZ k =
      { cubes := fun n ↦ {c : Cube n → G |
          ∃ f ∈ (@mulHigherDegreeStruct Z (centralSubgroupCommGroup Z hZ) k).cubes n,
            ∃ g ∈ (degreeOneStruct G).cubes n, ∀ x : Cube n, c x = (f x : G) * g x} } := rfl

/-- Left-multiplied membership characterization for $C^n(\mathcal{H}_{Z,k}(G))$:
$c(x) = f(x) g(x)$ with $f \in C^n(\mathcal{D}_k(Z))$ and $g \in C^n(\mathcal{D}_1(G))$. -/
@[simp, grind =]
theorem mem_centralExtStruct_cubes_iff {G : Type*} [Group G] {Z : Subgroup G}
    {hZ : Z ≤ Subgroup.center G} {k n : ℕ} {c : Cube n → G} :
    c ∈ (centralExtStruct G Z hZ k).cubes n ↔
      ∃ f ∈ (@mulHigherDegreeStruct Z (centralSubgroupCommGroup Z hZ) k).cubes n,
        ∃ g ∈ (degreeOneStruct G).cubes n, ∀ x : Cube n, c x = (f x : G) * g x := Iff.rfl

/-- Right-multiplied membership characterization for $C^n(\mathcal{H}_{Z,k}(G))$ using centrality
of $Z$: $c(x) = g(x) f(x)$ with $f \in C^n(\mathcal{D}_k(Z))$ and $g \in C^n(\mathcal{D}_1(G))$. -/
theorem mem_centralExtStruct_cubes_iff_right {G : Type*} [Group G] {Z : Subgroup G}
    {hZ : Z ≤ Subgroup.center G} {k n : ℕ} {c : Cube n → G} :
    c ∈ (centralExtStruct G Z hZ k).cubes n ↔
      ∃ f ∈ (@mulHigherDegreeStruct Z (centralSubgroupCommGroup Z hZ) k).cubes n,
        ∃ g ∈ (degreeOneStruct G).cubes n, ∀ x : Cube n, c x = g x * (f x : G) := by
  rw [mem_centralExtStruct_cubes_iff]
  refine exists_congr fun f ↦ and_congr_right fun _ ↦ exists_congr fun g ↦ and_congr_right fun _ ↦
    forall_congr' fun x ↦ ?_
  rw [Subgroup.mem_center_iff.mp (hZ (f x).2) (g x)]

/-- Every cube in $C^n(\mathcal{D}_1(G))$ belongs to $C^n(\mathcal{H}_{Z,k}(G))$. -/
theorem degreeOneStruct_cubes_subset_centralExtStruct {G : Type*} [Group G]
    (Z : Subgroup G) (hZ : Z ≤ Subgroup.center G) (k n : ℕ) :
    (degreeOneStruct G).cubes n ⊆ (centralExtStruct G Z hZ k).cubes n := fun c hc ↦
  ⟨1, @one_mem_mulHigherDegreeStruct_cubes Z (centralSubgroupCommGroup Z hZ) k n,
    c, hc, fun x ↦ (one_mul (c x)).symm⟩

/-- Pointwise membership form of `degreeOneStruct_cubes_subset_centralExtStruct`. -/
theorem mem_centralExtStruct_of_mem_degreeOneStruct {G : Type*} [Group G]
    {Z : Subgroup G} (hZ : Z ≤ Subgroup.center G) (k : ℕ) {n : ℕ} {c : Cube n → G}
    (hc : c ∈ (degreeOneStruct G).cubes n) :
    c ∈ (centralExtStruct G Z hZ k).cubes n :=
  degreeOneStruct_cubes_subset_centralExtStruct Z hZ k n hc

/-- Coercing any cube $f \in C^n(\mathcal{D}_k(Z))$ into $G$ yields a cube in
$C^n(\mathcal{H}_{Z,k}(G))$. -/
theorem coe_mem_centralExtStruct_of_mem_mulHigherDegreeStruct {G : Type*} [Group G]
    {Z : Subgroup G} {hZ : Z ≤ Subgroup.center G} {k n : ℕ} {f : Cube n → Z}
    (hf : f ∈ (@mulHigherDegreeStruct Z (centralSubgroupCommGroup Z hZ) k).cubes n) :
    (fun x : Cube n ↦ (f x : G)) ∈ (centralExtStruct G Z hZ k).cubes n :=
  ⟨f, hf, Function.const (Cube n) 1, (isGroupspace_degreeOneStruct G).const_mem_cubes n 1,
    fun x ↦ (mul_one (f x : G)).symm⟩

/-- Subset inclusion of coerced cubes from $C^n(\mathcal{D}_k(Z))$ into
$C^n(\mathcal{H}_{Z,k}(G))$. -/
theorem image_coe_mulHigherDegreeStruct_subset_centralExtStruct {G : Type*} [Group G]
    (Z : Subgroup G) (hZ : Z ≤ Subgroup.center G) (k n : ℕ) :
    (fun (f : Cube n → Z) (x : Cube n) ↦ (f x : G)) ''
        (@mulHigherDegreeStruct Z (centralSubgroupCommGroup Z hZ) k).cubes n ⊆
      (centralExtStruct G Z hZ k).cubes n := by
  rintro _ ⟨f, hf, rfl⟩
  exact coe_mem_centralExtStruct_of_mem_mulHigherDegreeStruct hf

/-- Monotonicity of $C^n(\mathcal{H}_{Z,k}(G))$ in the degree $k$. -/
theorem centralExtStruct_cubes_mono {G : Type*} [Group G] (Z : Subgroup G)
    (hZ : Z ≤ Subgroup.center G) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (n : ℕ) :
    (centralExtStruct G Z hZ k₁).cubes n ⊆ (centralExtStruct G Z hZ k₂).cubes n := by
  rintro c ⟨f, hf, g, hg, hfg⟩
  exact ⟨f, (@mulHigherDegreeStruct_cubes_mono Z (centralSubgroupCommGroup Z hZ) k₁ k₂ hk n) hf,
    g, hg, hfg⟩

/-- Postcomposing any cube in $C^n(\mathcal{H}_{Z,k}(G))$ with the quotient homomorphism
$G \to G / Z$ yields a degree-one cube in $C^n(\mathcal{D}_1(G / Z))$. -/
theorem quotientMk_comp_mem_degreeOneStruct_of_mem_centralExtStruct {G : Type*} [Group G]
    {Z : Subgroup G} {hZ : Z ≤ Subgroup.center G} [Z.Normal] {k n : ℕ} {c : Cube n → G}
    (hc : c ∈ (centralExtStruct G Z hZ k).cubes n) :
    (QuotientGroup.mk' Z : G → G ⧸ Z) ∘ c ∈ (degreeOneStruct (G ⧸ Z)).cubes n := by
  obtain ⟨f, _, g, hg, hfg⟩ := hc
  have hcomp : (QuotientGroup.mk' Z : G → G ⧸ Z) ∘ c =
      (QuotientGroup.mk' Z : G → G ⧸ Z) ∘ g := by
    funext x
    have hfx : QuotientGroup.mk' Z (f x : G) = 1 :=
      (QuotientGroup.eq_one_iff (f x : G)).mpr (f x).2
    simp only [Function.comp_apply, hfg x, map_mul, hfx, one_mul]
  rw [hcomp]
  exact isGroupspaceMorphism_degreeOneStruct_of_monoidHom (QuotientGroup.mk' Z) hg

/-- Thus the canonical factor map $G \to G / Z$ is a groupspace morphism
$\mathcal{H}_{Z,k}(G) \to \mathcal{D}_1(G / Z)$. -/
theorem isGroupspaceMorphism_quotientMk_centralExtStruct {G : Type*} [Group G]
    (Z : Subgroup G) (hZ : Z ≤ Subgroup.center G) [Z.Normal] (k : ℕ) :
    IsGroupspaceMorphism (centralExtStruct G Z hZ k) (degreeOneStruct (G ⧸ Z))
      (QuotientGroup.mk' Z) :=
  fun _ _ hc ↦ quotientMk_comp_mem_degreeOneStruct_of_mem_centralExtStruct hc

/-! ### Ratio of degree-one cubes agreeing modulo a central subgroup -/

/-- A map $f : \{0,1\}^n \to H$ into a group $H$ belongs to $C^n(\mathcal{D}_1(H))$ if and only if
$f \circ \phi \in C^2(\mathcal{D}_1(H))$ for every cube morphism
$\phi : \{0,1\}^2 \to \{0,1\}^n$ in $\mathcal{G}$. -/
theorem mem_degreeOneStruct_cubes_iff_comp_two {H : Type*} [Group H] {n : ℕ}
    (f : Cube n → H) :
    f ∈ (degreeOneStruct H).cubes n ↔
      ∀ (ϕ : Cube 2 → Cube n), IsGroupspaceCubeMorphism ϕ →
        f ∘ ϕ ∈ (degreeOneStruct H).cubes 2 := by
  refine ⟨fun hf _ hϕ ↦ (isGroupspace_degreeOneStruct H).presheaf hϕ hf, ?_⟩
  induction n with
  | zero =>
    intro h
    exact ((isGroupspace_degreeOneStruct H).mem_cubes_iff_comp_prefixProj (Nat.zero_le 2) f).mpr
      (h _ (isGroupspaceCubeMorphism_prefixProj (Nat.zero_le 2)))
  | succ m ih =>
    intro h
    by_cases hm : m ≤ 1
    · have hle : m + 1 ≤ 2 := by omega
      exact ((isGroupspace_degreeOneStruct H).mem_cubes_iff_comp_prefixProj hle f).mpr
        (h _ (isGroupspaceCubeMorphism_prefixProj hle))
    · have hge : 1 + 1 ≤ m + 1 := by omega
      rw [(isGroupspace_degreeOneStruct H).mem_cubes_iff_faces_and_onesSuffix
        (isKStep_one_degreeOneStruct H) hge]
      refine ⟨fun i ↦ ih (f ∘ faceEmbed i 0) fun ϕ hϕ ↦ ?_,
        h _ (isGroupspaceCubeMorphism_onesSuffixEmbed hge)⟩
      rw [Function.comp_assoc]
      exact h _ ((isGroupspaceCubeMorphism_faceEmbed i 0).comp hϕ)

private lemma inv_mul_mem_degreeOneStruct_two {G : Type*} [Group G] {Z : Subgroup G}
    (hZ : Z ≤ Subgroup.center G) {c₁ c₂ : Cube 2 → G}
    (hc₁ : c₁ ∈ (degreeOneStruct G).cubes 2) (hc₂ : c₂ ∈ (degreeOneStruct G).cubes 2)
    (hmem : ∀ x : Cube 2, (c₁ x)⁻¹ * c₂ x ∈ Z) :
    (fun x : Cube 2 ↦ (⟨(c₁ x)⁻¹ * c₂ x, hmem x⟩ : Z)) ∈ (degreeOneStruct Z).cubes 2 := by
  let f : Cube 2 → Z := fun x ↦ ⟨(c₁ x)⁻¹ * c₂ x, hmem x⟩
  have hc₂_eq : ∀ x : Cube 2, c₂ x = c₁ x * (f x : G) :=
    fun x ↦ (mul_inv_cancel_left (c₁ x) (c₂ x)).symm
  rw [mem_degreeOneStruct_cubes_two_iff]
  apply Subtype.ext
  push_cast
  have h1 : c₁ ![0, 0] * (c₁ ![1, 0])⁻¹ * c₁ ![1, 1] * (c₁ ![0, 1])⁻¹ = 1 :=
    (mem_degreeOneStruct_cubes_two_iff c₁).mp hc₁
  have h2 : c₂ ![0, 0] * (c₂ ![1, 0])⁻¹ * c₂ ![1, 1] * (c₂ ![0, 1])⁻¹ = 1 :=
    (mem_degreeOneStruct_cubes_two_iff c₂).mp hc₂
  rw [hc₂_eq ![0, 0], hc₂_eq ![1, 0], hc₂_eq ![1, 1], hc₂_eq ![0, 1]] at h2
  let z₀₀ : G := f ![0, 0]
  let z₁₀ : G := f ![1, 0]
  let z₁₁ : G := f ![1, 1]
  let z₀₁ : G := f ![0, 1]
  let u : G := z₀₀ * z₁₀⁻¹
  let w : G := z₁₁ * z₀₁⁻¹
  have hu : u ∈ Subgroup.center G :=
    Subgroup.mul_mem _ (hZ (f ![0, 0]).2) (Subgroup.inv_mem _ (hZ (f ![1, 0]).2))
  have hw : w ∈ Subgroup.center G :=
    Subgroup.mul_mem _ (hZ (f ![1, 1]).2) (Subgroup.inv_mem _ (hZ (f ![0, 1]).2))
  have cu : ((c₁ ![1, 0])⁻¹ * c₁ ![1, 1]) * u = u * ((c₁ ![1, 0])⁻¹ * c₁ ![1, 1]) :=
    Subgroup.mem_center_iff.mp hu ((c₁ ![1, 0])⁻¹ * c₁ ![1, 1])
  have cuw : (c₁ ![0, 1])⁻¹ * (u * w) = (u * w) * (c₁ ![0, 1])⁻¹ :=
    Subgroup.mem_center_iff.mp (Subgroup.mul_mem _ hu hw) (c₁ ![0, 1])⁻¹
  calc
    z₀₀ * z₁₀⁻¹ * z₁₁ * z₀₁⁻¹
      = 1 * (u * w) := by simp [u, w, mul_assoc]
    _ = (c₁ ![0, 0] * (c₁ ![1, 0])⁻¹ * c₁ ![1, 1] * (c₁ ![0, 1])⁻¹) * (u * w) := by rw [h1]
    _ = c₁ ![0, 0] * (c₁ ![1, 0])⁻¹ * c₁ ![1, 1] * ((c₁ ![0, 1])⁻¹ * (u * w)) := by
          simp [mul_assoc]
    _ = c₁ ![0, 0] * (c₁ ![1, 0])⁻¹ * c₁ ![1, 1] * ((u * w) * (c₁ ![0, 1])⁻¹) := by rw [cuw]
    _ = c₁ ![0, 0] * (((c₁ ![1, 0])⁻¹ * c₁ ![1, 1]) * u) * w * (c₁ ![0, 1])⁻¹ := by
          simp [mul_assoc]
    _ = c₁ ![0, 0] * (u * ((c₁ ![1, 0])⁻¹ * c₁ ![1, 1])) * w * (c₁ ![0, 1])⁻¹ := by rw [cu]
    _ = (c₁ ![0, 0] * z₀₀) * (c₁ ![1, 0] * z₁₀)⁻¹ *
          (c₁ ![1, 1] * z₁₁) * (c₁ ![0, 1] * z₀₁)⁻¹ := by
          simp only [u, w]; group
    _ = 1 := h2

/-- If two cubes $c_1, c_2 \in C^n(\mathcal{D}_1(G))$ satisfy $c_1(x)^{-1} c_2(x) \in Z$ for every
$x \in \{0,1\}^n$ where $Z \le Z(G)$ is central, then $x \mapsto c_1(x)^{-1} c_2(x)$ belongs to
$C^n(\mathcal{D}_1(Z))$. -/
theorem inv_mul_subtype_mem_degreeOneStruct {G : Type*} [Group G] {Z : Subgroup G}
    (hZ : Z ≤ Subgroup.center G) {n : ℕ} {c₁ c₂ : Cube n → G}
    (hc₁ : c₁ ∈ (degreeOneStruct G).cubes n) (hc₂ : c₂ ∈ (degreeOneStruct G).cubes n)
    (hmem : ∀ x : Cube n, (c₁ x)⁻¹ * c₂ x ∈ Z) :
    (fun x : Cube n ↦ (⟨(c₁ x)⁻¹ * c₂ x, hmem x⟩ : Z)) ∈ (degreeOneStruct Z).cubes n := by
  rw [mem_degreeOneStruct_cubes_iff_comp_two]
  intro ϕ hϕ
  exact inv_mul_mem_degreeOneStruct_two hZ
    ((isGroupspace_degreeOneStruct G).presheaf hϕ hc₁)
    ((isGroupspace_degreeOneStruct G).presheaf hϕ hc₂)
    (fun x ↦ hmem (ϕ x))

/-- If $c_1, c_2 \in C^n(\mathcal{D}_1(G))$ project to the same map in $G / Z$ for a central
subgroup $Z \le Z(G)$, then $c_1(x)^{-1} c_2(x) \in Z$ for all $x \in \{0,1\}^n$ and the induced
map $f : \{0,1\}^n \to Z$, $x \mapsto c_1(x)^{-1} c_2(x)$, lies in $C^n(\mathcal{D}_1(Z))$. -/
theorem inv_mul_mem_degreeOneStruct_of_quotient_eq {G : Type*} [Group G] {Z : Subgroup G}
    (hZ : Z ≤ Subgroup.center G) {n : ℕ} {c₁ c₂ : Cube n → G}
    (hc₁ : c₁ ∈ (degreeOneStruct G).cubes n) (hc₂ : c₂ ∈ (degreeOneStruct G).cubes n)
    (heq : (QuotientGroup.mk : G → G ⧸ Z) ∘ c₁ = (QuotientGroup.mk : G → G ⧸ Z) ∘ c₂) :
    ∃ hmem : ∀ x : Cube n, (c₁ x)⁻¹ * c₂ x ∈ Z,
      (fun x : Cube n ↦ (⟨(c₁ x)⁻¹ * c₂ x, hmem x⟩ : Z)) ∈ (degreeOneStruct Z).cubes n := by
  have hmem : ∀ x : Cube n, (c₁ x)⁻¹ * c₂ x ∈ Z := fun x ↦
    QuotientGroup.eq.mp (congrFun heq x)
  exact ⟨hmem, inv_mul_subtype_mem_degreeOneStruct hZ hc₁ hc₂ hmem⟩

/-! ### Groupspace and $k$-step properties of $\mathcal{H}_{Z,k}(G)$ -/

private lemma eq_cubeZero_or_exists_single_of_cubeHeight_le_one {n : ℕ} {v : Cube n}
    (hv : cubeHeight v ≤ 1) : v = cubeZero n ∨ ∃ i : Fin n, v = Pi.single i 1 := by
  have h01 : cubeHeight v = 0 ∨ cubeHeight v = 1 := by omega
  rcases h01 with h0 | h1
  · exact Or.inl (cubeHeight_eq_zero.mp h0)
  · rw [cubeHeight_eq_card_cubeSupport, Finset.card_eq_one] at h1
    obtain ⟨i, hi⟩ := h1
    refine Or.inr ⟨i, cubeSupport_inj.mp ?_⟩
    rw [hi]
    ext j
    simp only [Finset.mem_singleton, mem_cubeSupport]
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji]

/-- Presheaf closure of $\mathcal{H}_{Z,k}(G)$ under cube morphisms in $\mathcal{G}$. -/
theorem presheaf_centralExtStruct {G : Type*} [Group G] {Z : Subgroup G}
    {hZ : Z ≤ Subgroup.center G} {k n m : ℕ} {ϕ : Cube n → Cube m} {c : Cube m → G}
    (hϕ : IsGroupspaceCubeMorphism ϕ) (hc : c ∈ (centralExtStruct G Z hZ k).cubes m) :
    c ∘ ϕ ∈ (centralExtStruct G Z hZ k).cubes n := by
  obtain ⟨f, hf, g, hg, hfg⟩ := hc
  exact ⟨f ∘ ϕ,
    @presheaf_mulHigherDegreeStruct Z (centralSubgroupCommGroup Z hZ) k n m ϕ f
      hϕ.isNilspaceCubeMorphism hf,
    g ∘ ϕ, (isGroupspace_degreeOneStruct G).presheaf hϕ hg,
    fun x ↦ hfg (ϕ x)⟩

/-- For every group $G$, central subgroup $Z \le Z(G)$, and integer $k \ge 1$, the cube structure
$\mathcal{H}_{Z,k}(G)$ is a groupspace. -/
theorem isGroupspace_centralExtStruct {G : Type*} [Group G] (Z : Subgroup G)
    (hZ : Z ≤ Subgroup.center G) {k : ℕ} (hk : 1 ≤ k) :
    IsGroupspace (centralExtStruct G Z hZ k) := by
  suffices ∀ [Z.Normal], IsGroupspace (centralExtStruct G Z hZ k) from
    @this (normal_of_le_center hZ)
  intro _
  have herg : (centralExtStruct G Z hZ k).cubes 1 = Set.univ :=
    Set.eq_univ_of_univ_subset
      (degreeOneStruct_cubes_one G ▸ degreeOneStruct_cubes_subset_centralExtStruct Z hZ k 1)
  refine ⟨fun _ _ _ _ hϕ hc ↦ presheaf_centralExtStruct hϕ hc, herg, ?_⟩
  intro n f hf
  rcases n with _ | _ | m
  · exact ⟨Function.const (Cube 0) 1,
      mem_centralExtStruct_of_mem_degreeOneStruct hZ k
        ((isGroupspace_degreeOneStruct G).const_mem_cubes 0 1),
      fun v ↦ isEmptyElim v⟩
  · exact ⟨fun v ↦ if hv : v ≠ cubeOne 1 then f ⟨v, hv⟩ else 1,
      herg ▸ Set.mem_univ _, fun v ↦ by simp [v.2]⟩
  · let l := m + 1
    have hl_gt : 1 < l + 1 := by omega
    have hz_ne : cubeZero (l + 1) ≠ cubeOne (l + 1) :=
      ne_cubeOne_iff_cubeHeight_lt.mpr (by simp [l])
    have hs_ne : ∀ i : Fin (l + 1), Pi.single i (1 : Fin 2) ≠ cubeOne (l + 1) :=
      fun i ↦ ne_cubeOne_iff_cubeHeight_lt.mpr (by rw [cubeHeight_single]; exact hl_gt)
    let a₀ : G := f ⟨cubeZero (l + 1), hz_ne⟩
    let a : Fin (l + 1) → G := fun i ↦ a₀⁻¹ * f ⟨Pi.single i 1, hs_ne i⟩
    let c : Cube (l + 1) → G := simpleCubeEval a₀ a
    have hc : c ∈ (degreeOneStruct G).cubes (l + 1) :=
      simpleCubeEval_mem_degreeOneStruct_cubes a₀ a
    have hc_le_one : ∀ (u : Cube (l + 1)) (hu : cubeHeight u ≤ 1),
        c u = f ⟨u, ne_cubeOne_iff_cubeHeight_lt.mpr (lt_of_le_of_lt hu hl_gt)⟩ := by
      intro u hu
      rcases eq_cubeZero_or_exists_single_of_cubeHeight_le_one hu with rfl | ⟨i, rfl⟩ <;>
        simp [c, a, a₀]
    let π : G →* G ⧸ Z := QuotientGroup.mk' Z
    have hface_quot : ∀ i : Fin (l + 1),
        (π : G → G ⧸ Z) ∘ (c ∘ faceEmbed i 0) =
          (π : G → G ⧸ Z) ∘ fun w : Cube l ↦
            f ⟨faceEmbed i 0 w, faceEmbed_zero_ne_cubeOne i w⟩ := by
      intro i
      have hlhs : (π : G → G ⧸ Z) ∘ (c ∘ faceEmbed i 0) ∈ (degreeOneStruct (G ⧸ Z)).cubes l :=
        isGroupspaceMorphism_degreeOneStruct_of_monoidHom π
          ((isGroupspace_degreeOneStruct G).presheaf (isGroupspaceCubeMorphism_faceEmbed i 0) hc)
      have hrhs : ((π : G → G ⧸ Z) ∘ fun w : Cube l ↦
          f ⟨faceEmbed i 0 w, faceEmbed_zero_ne_cubeOne i w⟩) ∈
            (degreeOneStruct (G ⧸ Z)).cubes l :=
        quotientMk_comp_mem_degreeOneStruct_of_mem_centralExtStruct (hf i)
      refine eq_of_mem_degreeOneStruct_eq_on_height_le_one hlhs hrhs fun w ↦ ?_
      have hw_ht : cubeHeight (faceEmbed i 0 w.1) ≤ 1 := by
        rw [faceEmbed_def, cubeHeight_insertNth, Fin.val_zero, zero_add]
        exact w.2
      exact congrArg π (hc_le_one (faceEmbed i 0 w.1) hw_ht)
    have hmem : ∀ v : CornerDomain (l + 1), (c v.1)⁻¹ * f v ∈ Z := by
      intro v
      obtain ⟨i, x, hix⟩ := exists_faceEmbed_zero_of_ne_cubeOne v.2
      have hx := congrFun (hface_quot i) x
      simp only [Function.comp_apply] at hx
      have hc_eq : c (faceEmbed i 0 x) = c v.1 := congrArg c hix
      have hf_eq : f ⟨faceEmbed i 0 x, faceEmbed_zero_ne_cubeOne i x⟩ = f v :=
        congrArg f (Subtype.ext hix)
      rw [hc_eq, hf_eq] at hx
      exact QuotientGroup.eq.mp hx
    let q : CornerDomain (l + 1) → Z := fun v ↦ ⟨(c v.1)⁻¹ * f v, hmem v⟩
    have hq_corner :
        IsCorner (@mulHigherDegreeStruct Z (centralSubgroupCommGroup Z hZ) k) (l + 1) q := by
      intro i
      obtain ⟨g_i, hg_i, c_i, hc_i, hfi_eq⟩ := mem_centralExtStruct_cubes_iff_right.mp (hf i)
      have hquot_ci : (π : G → G ⧸ Z) ∘ (c ∘ faceEmbed i 0) = (π : G → G ⧸ Z) ∘ c_i := by
        refine (hface_quot i).trans (funext fun w ↦ ?_)
        have hgw : π (g_i w : G) = 1 := (QuotientGroup.eq_one_iff (g_i w : G)).mpr (g_i w).2
        simp only [Function.comp_apply, hfi_eq w, map_mul, hgw, mul_one]
      have hc_face : c ∘ faceEmbed i 0 ∈ (degreeOneStruct G).cubes l :=
        (isGroupspace_degreeOneStruct G).presheaf (isGroupspaceCubeMorphism_faceEmbed i 0) hc
      obtain ⟨hmem_i, hd_i_deg1⟩ :=
        inv_mul_mem_degreeOneStruct_of_quotient_eq hZ hc_face hc_i hquot_ci
      let d_i : Cube l → Z := fun w ↦ ⟨(c (faceEmbed i 0 w))⁻¹ * c_i w, hmem_i w⟩
      have hd_i : d_i ∈ (@mulHigherDegreeStruct Z (centralSubgroupCommGroup Z hZ) k).cubes l :=
        (@degreeOneStruct_cubes_subset_mulHigherDegreeStruct Z (centralSubgroupCommGroup Z hZ) k
          hk l) hd_i_deg1
      have hqi_eq : (fun w : Cube l ↦ q ⟨faceEmbed i 0 w, faceEmbed_zero_ne_cubeOne i w⟩) =
          d_i * g_i := by
        funext w
        apply Subtype.ext
        change (c (faceEmbed i 0 w))⁻¹ * f ⟨faceEmbed i 0 w, faceEmbed_zero_ne_cubeOne i w⟩ =
          ((c (faceEmbed i 0 w))⁻¹ * c_i w) * (g_i w : G)
        rw [hfi_eq w, mul_assoc]
      rw [hqi_eq]
      exact @mul_mem_mulHigherDegreeStruct_cubes Z (centralSubgroupCommGroup Z hZ) k l d_i g_i
        hd_i hg_i
    obtain ⟨c', hc', hc'_ext⟩ :=
      (@isGroupspace_mulHigherDegreeStruct Z (centralSubgroupCommGroup Z hZ) k hk).completion
        (l + 1) q hq_corner
    refine ⟨fun x ↦ c x * (c' x : G),
      mem_centralExtStruct_cubes_iff_right.mpr ⟨c', hc', c, hc, fun _ ↦ rfl⟩, fun v ↦ ?_⟩
    have hv : (c' v.1 : G) = (c v.1)⁻¹ * f v := congrArg Subtype.val (hc'_ext v)
    dsimp only
    rw [hv, mul_inv_cancel_left]

/-- For every group $G$, central subgroup $Z \le Z(G)$, and integer $k \ge 1$, the cube structure
$\mathcal{H}_{Z,k}(G)$ is $k$-step. -/
theorem isKStep_centralExtStruct {G : Type*} [Group G] (Z : Subgroup G)
    (hZ : Z ≤ Subgroup.center G) {k : ℕ} (hk : 1 ≤ k) :
    IsKStep k (centralExtStruct G Z hZ k) := by
  suffices ∀ [Z.Normal], IsKStep k (centralExtStruct G Z hZ k) from
    @this (normal_of_le_center hZ)
  intro _ c₁ c₂ hc₁ hc₂ heq
  obtain ⟨f₁, hf₁, g₁, hg₁, hc₁_eq⟩ := hc₁
  obtain ⟨f₂, hf₂, g₂, hg₂, hc₂_eq⟩ := hc₂
  let π : G →* G ⧸ Z := QuotientGroup.mk' Z
  have hπ₁ : (π : G → G ⧸ Z) ∘ c₁ = (π : G → G ⧸ Z) ∘ g₁ := funext fun x ↦ by
    have hfx : π (f₁ x : G) = 1 := (QuotientGroup.eq_one_iff (f₁ x : G)).mpr (f₁ x).2
    simp only [Function.comp_apply, hc₁_eq x, map_mul, hfx, one_mul]
  have hπ₂ : (π : G → G ⧸ Z) ∘ c₂ = (π : G → G ⧸ Z) ∘ g₂ := funext fun x ↦ by
    have hfx : π (f₂ x : G) = 1 := (QuotientGroup.eq_one_iff (f₂ x : G)).mpr (f₂ x).2
    simp only [Function.comp_apply, hc₂_eq x, map_mul, hfx, one_mul]
  have hg₁_quot : (π : G → G ⧸ Z) ∘ g₁ ∈ (degreeOneStruct (G ⧸ Z)).cubes (k + 1) :=
    isGroupspaceMorphism_degreeOneStruct_of_monoidHom π hg₁
  have hg₂_quot : (π : G → G ⧸ Z) ∘ g₂ ∈ (degreeOneStruct (G ⧸ Z)).cubes (k + 1) :=
    isGroupspaceMorphism_degreeOneStruct_of_monoidHom π hg₂
  have hk_quot : IsKStep k (degreeOneStruct (G ⧸ Z)) :=
    (isKStep_one_degreeOneStruct (G ⧸ Z)).mono hk (isGroupspace_degreeOneStruct (G ⧸ Z))
  have hquot_eq : (π : G → G ⧸ Z) ∘ g₁ = (π : G → G ⧸ Z) ∘ g₂ :=
    hk_quot hg₁_quot hg₂_quot fun v ↦
      (congrFun hπ₁ v.1).symm.trans ((congrArg π (heq v)).trans (congrFun hπ₂ v.1))
  obtain ⟨hmem, hd_deg1⟩ := inv_mul_mem_degreeOneStruct_of_quotient_eq hZ hg₁ hg₂ hquot_eq
  let d : Cube (k + 1) → Z := fun x ↦ ⟨(g₁ x)⁻¹ * g₂ x, hmem x⟩
  have hd : d ∈ (@mulHigherDegreeStruct Z (centralSubgroupCommGroup Z hZ) k).cubes (k + 1) :=
    (@degreeOneStruct_cubes_subset_mulHigherDegreeStruct Z (centralSubgroupCommGroup Z hZ) k
      hk (k + 1)) hd_deg1
  have hc₂_rew : ∀ x : Cube (k + 1), c₂ x = ((f₂ x * d x : Z) : G) * g₁ x := fun x ↦ by
    have hcomm : g₁ x * (d x : G) = (d x : G) * g₁ x :=
      Subgroup.mem_center_iff.mp (hZ (d x).2) (g₁ x)
    calc
      c₂ x = (f₂ x : G) * (g₁ x * ((g₁ x)⁻¹ * g₂ x)) := by
        rw [hc₂_eq x, mul_inv_cancel_left]
      _ = (f₂ x : G) * (g₁ x * (d x : G)) := rfl
      _ = (f₂ x : G) * ((d x : G) * g₁ x) := by rw [hcomm]
      _ = ((f₂ x * d x : Z) : G) * g₁ x := (mul_assoc (f₂ x : G) (d x : G) (g₁ x)).symm
  have hf₂d : f₂ * d ∈
      (@mulHigherDegreeStruct Z (centralSubgroupCommGroup Z hZ) k).cubes (k + 1) :=
    @mul_mem_mulHigherDegreeStruct_cubes Z (centralSubgroupCommGroup Z hZ) k (k + 1) f₂ d hf₂ hd
  have hf_eq : f₁ = f₂ * d :=
    @isKStep_mulHigherDegreeStruct Z (centralSubgroupCommGroup Z hZ) k f₁ (f₂ * d) hf₁ hf₂d
      fun v ↦ by
        apply Subtype.ext
        have hv : (f₁ v.1 : G) * g₁ v.1 = ((f₂ v.1 * d v.1 : Z) : G) * g₁ v.1 := by
          rw [← hc₁_eq v.1, ← hc₂_rew v.1, heq v]
        exact mul_right_cancel hv
  funext x
  rw [hc₁_eq x, hc₂_rew x, hf_eq]
  rfl

/-- At degree $k = 1$, $\mathcal{H}_{Z,1}(G)$ coincides with $\mathcal{D}_1(G)$. -/
@[simp]
theorem centralExtStruct_one_eq_degreeOneStruct (G : Type*) [Group G] (Z : Subgroup G)
    (hZ : Z ≤ Subgroup.center G) :
    centralExtStruct G Z hZ 1 = degreeOneStruct G := by
  refine eq_of_isGroupspace_isKStep_of_cubes_succ_eq
    (isGroupspace_centralExtStruct Z hZ le_rfl) (isGroupspace_degreeOneStruct G)
    (isKStep_centralExtStruct Z hZ le_rfl) (isKStep_one_degreeOneStruct G) ?_
  apply Set.Subset.antisymm
  · intro c hc
    obtain ⟨c', hc', hc'_eq⟩ :=
      (isGroupspace_degreeOneStruct G).completion 2 (fun v ↦ c v.1)
        ((isGroupspace_degreeOneStruct G).isCorner_two _)
    have heq : c = c' :=
      isKStep_centralExtStruct Z hZ le_rfl hc
        (degreeOneStruct_cubes_subset_centralExtStruct Z hZ 1 2 hc')
        fun v ↦ (hc'_eq v).symm
    rwa [heq]
  · exact degreeOneStruct_cubes_subset_centralExtStruct Z hZ 1 2

/-! ### Exact step degree and non-nilspace criteria -/

/-- When $Z$ is nontrivial and $k \ge 2$, $\mathcal{H}_{Z,k}(G)$ is not $(k - 1)$-step, so its
exact step degree is $k$. -/
theorem not_isKStep_pred_centralExtStruct {G : Type*} [Group G] (Z : Subgroup G) [Nontrivial Z]
    (hZ : Z ≤ Subgroup.center G) {k : ℕ} (hk : 2 ≤ k) :
    ¬ IsKStep (k - 1) (centralExtStruct G Z hZ k) := by
  intro hstep
  obtain ⟨z, hz⟩ := exists_ne (1 : Z)
  have hle : (k - 1) + 1 ≤ k := by omega
  have huniv :
      (@mulHigherDegreeStruct Z (centralSubgroupCommGroup Z hZ) k).cubes ((k - 1) + 1) =
        Set.univ :=
    @mulHigherDegreeStruct_cubes_eq_univ_of_le Z (centralSubgroupCommGroup Z hZ)
      ((k - 1) + 1) k hle
  let f₁ : Cube ((k - 1) + 1) → Z := Function.const _ 1
  let f₂ : Cube ((k - 1) + 1) → Z := Function.update f₁ (cubeOne ((k - 1) + 1)) z
  have hc₁ : (fun x ↦ (f₁ x : G)) ∈ (centralExtStruct G Z hZ k).cubes ((k - 1) + 1) :=
    coe_mem_centralExtStruct_of_mem_mulHigherDegreeStruct (huniv ▸ Set.mem_univ f₁)
  have hc₂ : (fun x ↦ (f₂ x : G)) ∈ (centralExtStruct G Z hZ k).cubes ((k - 1) + 1) :=
    coe_mem_centralExtStruct_of_mem_mulHigherDegreeStruct (huniv ▸ Set.mem_univ f₂)
  have heq : (fun x ↦ (f₁ x : G)) = (fun x ↦ (f₂ x : G)) :=
    hstep hc₁ hc₂ fun v ↦ by simp [f₁, f₂, v.2]
  have hone := congrFun heq (cubeOne ((k - 1) + 1))
  simp only [f₁, f₂, Function.const_apply, Function.update_self] at hone
  exact hz (Subtype.ext hone.symm)

/-- Whenever $G / Z$ is non-commutative (witnessed by $a, b \in G$ with
$b^{-1} a b a^{-1} \notin Z$), $\mathcal{H}_{Z,k}(G)$ fails coordinate-swap closure and is
therefore not a nilspace. -/
theorem not_isNilspace_centralExtStruct_of_noncomm_quotient {G : Type*} [Group G]
    (Z : Subgroup G) (hZ : Z ≤ Subgroup.center G) (k : ℕ)
    (hnc : ∃ a b : G, b⁻¹ * a * b * a⁻¹ ∉ Z) :
    ¬ IsNilspace (centralExtStruct G Z hZ k) := by
  suffices ∀ [Z.Normal], ¬ IsNilspace (centralExtStruct G Z hZ k) from
    @this (normal_of_le_center hZ)
  intro _ hN
  obtain ⟨a, b, hab⟩ := hnc
  let c : Cube 2 → G := simpleCubeEval 1 ![a, b]
  have hc : c ∈ (centralExtStruct G Z hZ k).cubes 2 :=
    mem_centralExtStruct_of_mem_degreeOneStruct hZ k
      (simpleCubeEval_mem_degreeOneStruct_cubes 1 ![a, b])
  let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have hswap : c ∘ (fun v : Cube 2 ↦ v ∘ σ) ∈ (centralExtStruct G Z hZ k).cubes 2 :=
    hN.presheaf (isNilspaceCubeMorphism_comp_perm σ) hc
  have hquot :
      (QuotientGroup.mk' Z : G → G ⧸ Z) ∘ (c ∘ fun v : Cube 2 ↦ v ∘ σ) ∈
        (degreeOneStruct (G ⧸ Z)).cubes 2 :=
    quotientMk_comp_mem_degreeOneStruct_of_mem_centralExtStruct hswap
  have heq := (mem_degreeOneStruct_cubes_two_iff _).mp hquot
  have h00 : (fun v : Cube 2 ↦ v ∘ σ) ![0, 0] = ![0, 0] := by funext i; fin_cases i <;> rfl
  have h10 : (fun v : Cube 2 ↦ v ∘ σ) ![1, 0] = ![0, 1] := by funext i; fin_cases i <;> rfl
  have h01 : (fun v : Cube 2 ↦ v ∘ σ) ![0, 1] = ![1, 0] := by funext i; fin_cases i <;> rfl
  have h11 : (fun v : Cube 2 ↦ v ∘ σ) ![1, 1] = ![1, 1] := by funext i; fin_cases i <;> rfl
  simp only [Function.comp_apply, h00, h10, h01, h11, c, simpleCubeEval_def, orderedProd_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_zero, Fin.val_one, pow_zero, pow_one,
    mul_one, one_mul] at heq
  have hmap : QuotientGroup.mk' Z (b⁻¹ * a * b * a⁻¹) = 1 := by
    simpa [mul_assoc] using heq
  exact hab ((QuotientGroup.eq_one_iff _).mp hmap)

/-! ### Concrete family of higher-step non-nilspace groupspaces -/

/-- Concrete non-commutative group $S_3 \times C_2$ carrying higher-step non-nilspace groupspace
structures for every $k \ge 2$. -/
abbrev exampleNonNilspaceGroup : Type :=
  Equiv.Perm (Fin 3) × Multiplicative (ZMod 2)

/-- The nontrivial central subgroup $\{1\} \times C_2 \le S_3 \times C_2$. -/
def exampleCentralSubgroup : Subgroup exampleNonNilspaceGroup :=
  Subgroup.prod ⊥ ⊤

/-- Unfolding formula for `exampleCentralSubgroup`. -/
theorem exampleCentralSubgroup_def :
    exampleCentralSubgroup = Subgroup.prod ⊥ ⊤ := rfl

/-- The subgroup `exampleCentralSubgroup` is contained in the center of
`exampleNonNilspaceGroup`. -/
theorem exampleCentralSubgroup_le_center :
    exampleCentralSubgroup ≤ Subgroup.center exampleNonNilspaceGroup := by
  intro x hx
  rw [exampleCentralSubgroup_def, Subgroup.mem_prod, Subgroup.mem_bot] at hx
  rw [Subgroup.mem_center_iff]
  intro g
  ext
  · simp [hx.1]
  · exact mul_comm g.2 x.2

/-- The central subgroup $\{1\} \times C_2$ is nontrivial. -/
instance instNontrivialExampleCentralSubgroup : Nontrivial exampleCentralSubgroup := by
  refine ⟨⟨(1, Multiplicative.ofAdd (1 : ZMod 2)),
    Subgroup.mem_prod.mpr ⟨Subgroup.one_mem _, Subgroup.mem_top _⟩⟩, 1, ?_⟩
  intro h
  have h2 := congrArg (fun z : exampleCentralSubgroup ↦ Multiplicative.toAdd z.1.2) h
  exact one_ne_zero h2

private lemma exists_comm_notMem_exampleCentralSubgroup :
    ∃ a b : exampleNonNilspaceGroup, b⁻¹ * a * b * a⁻¹ ∉ exampleCentralSubgroup := by
  refine ⟨(Equiv.swap 0 1, 1), (Equiv.swap 1 2, 1), fun hmem ↦ ?_⟩
  rw [exampleCentralSubgroup_def, Subgroup.mem_prod, Subgroup.mem_bot] at hmem
  let σ : Equiv.Perm (Fin 3) :=
    (Equiv.swap 1 2)⁻¹ * Equiv.swap 0 1 * Equiv.swap 1 2 * (Equiv.swap 0 1)⁻¹
  have hσ : σ = 1 := hmem.1
  have h0 : σ 0 = (1 : Equiv.Perm (Fin 3)) 0 := congrArg (fun τ ↦ τ 0) hσ
  exact absurd h0 (by decide)

/-- For every $k \ge 1$, $\mathcal{H}_{Z,k}(S_3 \times C_2)$ is a groupspace. -/
theorem isGroupspace_exampleCentralExtStruct {k : ℕ} (hk : 1 ≤ k) :
    IsGroupspace (centralExtStruct exampleNonNilspaceGroup exampleCentralSubgroup
      exampleCentralSubgroup_le_center k) :=
  isGroupspace_centralExtStruct exampleCentralSubgroup exampleCentralSubgroup_le_center hk

/-- For every $k \ge 1$, $\mathcal{H}_{Z,k}(S_3 \times C_2)$ is $k$-step. -/
theorem isKStep_exampleCentralExtStruct {k : ℕ} (hk : 1 ≤ k) :
    IsKStep k (centralExtStruct exampleNonNilspaceGroup exampleCentralSubgroup
      exampleCentralSubgroup_le_center k) :=
  isKStep_centralExtStruct exampleCentralSubgroup exampleCentralSubgroup_le_center hk

/-- For every $k \ge 2$, $\mathcal{H}_{Z,k}(S_3 \times C_2)$ is not $(k - 1)$-step. -/
theorem not_isKStep_pred_exampleCentralExtStruct {k : ℕ} (hk : 2 ≤ k) :
    ¬ IsKStep (k - 1) (centralExtStruct exampleNonNilspaceGroup exampleCentralSubgroup
      exampleCentralSubgroup_le_center k) :=
  not_isKStep_pred_centralExtStruct exampleCentralSubgroup exampleCentralSubgroup_le_center hk

/-- For every $k \in \mathbb{N}$, $\mathcal{H}_{Z,k}(S_3 \times C_2)$ is not a nilspace. -/
theorem not_isNilspace_exampleCentralExtStruct (k : ℕ) :
    ¬ IsNilspace (centralExtStruct exampleNonNilspaceGroup exampleCentralSubgroup
      exampleCentralSubgroup_le_center k) :=
  not_isNilspace_centralExtStruct_of_noncomm_quotient exampleCentralSubgroup
    exampleCentralSubgroup_le_center k exists_comm_notMem_exampleCentralSubgroup

/-- For every integer $k \ge 2$, there exists a $k$-step groupspace of exact step $k$ that is not
a nilspace. -/
theorem exists_higherStep_nonNilspace_groupspace {k : ℕ} (hk : 2 ≤ k) :
    ∃ (X : Type) (C : CubeStructure X),
      IsGroupspace C ∧ IsKStep k C ∧ ¬ IsKStep (k - 1) C ∧ ¬ IsNilspace C :=
  ⟨exampleNonNilspaceGroup,
    centralExtStruct exampleNonNilspaceGroup exampleCentralSubgroup
      exampleCentralSubgroup_le_center k,
    isGroupspace_exampleCentralExtStruct (by omega),
    isKStep_exampleCentralExtStruct (by omega),
    not_isKStep_pred_exampleCentralExtStruct hk,
    not_isNilspace_exampleCentralExtStruct k⟩

end Papers.arxiv_2407_07815
