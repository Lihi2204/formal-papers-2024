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

public import Papers.arxiv_2407_07815.CubeMorphisms

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group

/-!
# Classification of $1$-Step Groupspaces

This module formalizes Section 8 of Balázs Szegedy,
*A higher-order generalization of group theory* (`arXiv:2407.07815v1`), together with the
morphism, isomorphism, commutativity, and translation-automorphism properties of $\mathcal{D}_1(G)$
used in Sections 10 and 15, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2407_07815.degreeOneStruct`, `mem_degreeOneStruct_cubes_iff`,
  `mem_degreeOneStruct_cubes_iff_comp_fundamentalCube`: the degree-one cube structure
  $\mathcal{D}_1(G)$ on an arbitrary group $G$ and its affine fundamental-cube characterization.
* `Papers.arxiv_2407_07815.degreeOneStruct_cubes_zero`, `degreeOneStruct_cubes_one`,
  `mem_degreeOneStruct_cubes_two_iff`, `mem_degreeOneStruct_cubes_two_iff_eq`: explicit description
  of $C^0(\mathcal{D}_1(G))$, $C^1(\mathcal{D}_1(G))$, and $C^2(\mathcal{D}_1(G))$.
* `Papers.arxiv_2407_07815.eq_of_mem_degreeOneStruct_eq_on_height_le_one`: unique determination
  of cubes in $C^k(\mathcal{D}_1(G))$ by their restriction to $\{0,1\}^k_1$.
* `Papers.arxiv_2407_07815.isGroupspace_degreeOneStruct`, `isKStep_one_degreeOneStruct`,
  `isNilspace_degreeOneStruct_iff_comm`, `isNilspace_degreeOneStruct`: every $\mathcal{D}_1(G)$ is
  a $1$-step groupspace, and is a nilspace if and only if $G$ is commutative.
* `Papers.arxiv_2407_07815.isGroupspaceMorphism_degreeOneStruct_iff_isAffineGroupHom`,
  `groupspaceIsoDegreeOneOfMulEquiv`, `mulEquivOfGroupspaceIsoDegreeOne`,
  `nonempty_groupspaceIso_degreeOneStruct_iff`, `groupspaceIsoMulLeft`, `groupspaceIsoMulRight`:
  affine characterization of morphisms $\mathcal{D}_1(G_1) \to \mathcal{D}_1(G_2)$, classification
  of groupspace isomorphisms $\mathcal{D}_1(G_1) \simeq \mathcal{D}_1(G_2)$ by group isomorphisms
  $G_1 \simeq^* G_2$, and left/right multiplication automorphisms of $\mathcal{D}_1(G)$.
* `Papers.arxiv_2407_07815.completeTwo`, `groupOfStepOne`, `degreeOneStruct_groupOfStepOne_eq`,
  `exists_group_iso_degreeOneStruct`, `isGroupspace_and_isKStep_one_iff_exists_group_iso`:
  recovery of a group law on any $1$-step groupspace $(X, C)$ from a chosen basepoint $e \in X$ so
  that $C = \mathcal{D}_1(X)$, and classification of $1$-step groupspaces up to isomorphism.

## Source correspondence

* Section 8, Definition 8.1 and affine characterization (lines 550–553): `degreeOneStruct`,
  `mem_degreeOneStruct_cubes_iff`, `mem_degreeOneStruct_cubes_iff_comp_fundamentalCube`.
* Section 8, Lemma 8.2 (`\label{lowcube}`, line 555): `degreeOneStruct_cubes_zero`,
  `degreeOneStruct_cubes_one`, `mem_degreeOneStruct_cubes_two_iff`,
  `mem_degreeOneStruct_cubes_two_iff_eq`.
* Section 8, Lemma 8.3 (`\label{eqon1}`, line 570):
  `eq_of_mem_degreeOneStruct_eq_on_height_le_one`.
* Section 8, Theorem 8.4 (line 576): `isGroupspace_degreeOneStruct`,
  `isKStep_one_degreeOneStruct`.
* Section 8, Theorem 8.5 (`\label{class1step}`, line 588): `groupOfStepOne`,
  `degreeOneStruct_groupOfStepOne_eq`, `exists_group_iso_degreeOneStruct`,
  `isGroupspace_and_isKStep_one_iff_exists_group_iso`.
* Section 15, well-definedness of the first structure group and left/right multiplication
  automorphisms on $\mathcal{D}_1(G)$ (lines 1051–1054): `mulEquivOfGroupspaceIsoDegreeOne`,
  `nonempty_groupspaceIso_degreeOneStruct_iff`, `groupspaceIsoMulLeft`, `groupspaceIsoMulRight`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Finset

universe u

namespace Papers.arxiv_2407_07815

/-! ### Degree-one cube structure $\mathcal{D}_1(G)$ and low-dimensional cubes -/

/-- The degree-one cube structure $\mathcal{D}_1(G)$ on a group $G$, whose $k$-dimensional cubes
are the simple cubes $v \mapsto a_0 \prod_{i=1}^k a_i^{v_i}$. -/
def degreeOneStruct (G : Type*) [Group G] : CubeStructure G where
  cubes k := {c : Cube k → G | IsSimpleCube k c}

/-- Explicit set-builder formula for `degreeOneStruct G`. -/
theorem degreeOneStruct_def (G : Type*) [Group G] :
    degreeOneStruct G = { cubes := fun k ↦ {c : Cube k → G | IsSimpleCube k c} } := rfl

/-- Membership in $C^k(\mathcal{D}_1(G))$ is equivalent to `IsSimpleCube k c`. -/
@[simp, grind =] theorem mem_degreeOneStruct_cubes_iff {G : Type*} [Group G] {k : ℕ}
    {c : Cube k → G} : c ∈ (degreeOneStruct G).cubes k ↔ IsSimpleCube k c := Iff.rfl

/-- Every `simpleCubeEval` belongs to $C^k(\mathcal{D}_1(G))$. -/
theorem simpleCubeEval_mem_degreeOneStruct_cubes {G : Type*} [Group G] {k : ℕ}
    (a₀ : G) (a : Fin k → G) : simpleCubeEval a₀ a ∈ (degreeOneStruct G).cubes k :=
  isSimpleCube_simpleCubeEval a₀ a

/-- A map $c : \{0,1\}^k \to G$ belongs to $C^k(\mathcal{D}_1(G))$ if and only if
$c = f \circ \tau_k$ for some affine group morphism $f : F_k \to G$. -/
theorem mem_degreeOneStruct_cubes_iff_comp_fundamentalCube {G : Type*} [Group G] {k : ℕ}
    {c : Cube k → G} :
    c ∈ (degreeOneStruct G).cubes k ↔
      ∃ f : FreeGroup (Fin k) → G, IsAffineGroupHom f ∧ c = f ∘ fundamentalCube k :=
  isSimpleCube_iff_comp_fundamentalCube

/-- Every $0$-dimensional map $\{0,1\}^0 \to G$ belongs to $C^0(\mathcal{D}_1(G))$. -/
theorem degreeOneStruct_cubes_zero (G : Type*) [Group G] :
    (degreeOneStruct G).cubes 0 = Set.univ :=
  Set.eq_univ_of_forall isSimpleCube_zero

/-- Every $1$-dimensional map $c : \{0,1\}^1 \to G$ is a simple cube. -/
@[simp] theorem isSimpleCube_one {G : Type*} [Group G] (c : Cube 1 → G) : IsSimpleCube 1 c := by
  refine ⟨c (cubeZero 1), fun _ ↦ (c (cubeZero 1))⁻¹ * c (cubeOne 1), funext fun v ↦ ?_⟩
  have hv : v = fun _ ↦ v 0 := funext fun i ↦ by fin_cases i; rfl
  rcases Fin.exists_fin_two.mp ⟨v 0, rfl⟩ with h0 | h1
  · have hv0 : v = cubeZero 1 := by rw [hv, h0]; rfl
    subst hv0; simp
  · have hv1 : v = cubeOne 1 := by rw [hv, h1]; rfl
    subst hv1; simp [simpleCubeEval_def]

/-- Every $1$-dimensional map $\{0,1\}^1 \to G$ belongs to $C^1(\mathcal{D}_1(G))$. -/
theorem degreeOneStruct_cubes_one (G : Type*) [Group G] :
    (degreeOneStruct G).cubes 1 = Set.univ :=
  Set.eq_univ_of_forall isSimpleCube_one

private lemma forall_cubeTwo {P : Cube 2 → Prop}
    (h00 : P ![0, 0]) (h10 : P ![1, 0]) (h01 : P ![0, 1]) (h11 : P ![1, 1]) :
    ∀ v : Cube 2, P v := fun v ↦ by
  have hv : v = ![v 0, v 1] := funext fun i ↦ by fin_cases i <;> rfl
  rw [hv]
  rcases Fin.exists_fin_two.mp ⟨v 0, rfl⟩ with h0 | h0 <;>
    rcases Fin.exists_fin_two.mp ⟨v 1, rfl⟩ with h1 | h1 <;>
    rw [h0, h1] <;> assumption

private lemma mul_inv_mul_inv_eq_one_iff {G : Type*} [Group G] (a b c d : G) :
    a * b⁻¹ * c * d⁻¹ = 1 ↔ c = b * a⁻¹ * d := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; group⟩
  calc
    c = b * a⁻¹ * (a * b⁻¹ * c * d⁻¹) * d := by group
    _ = b * a⁻¹ * 1 * d := by rw [h]
    _ = b * a⁻¹ * d := by group

/-- Explicit alternating-product criterion for $2$-dimensional cubes in $C^2(\mathcal{D}_1(G))$:
$f \in C^2(\mathcal{D}_1(G))$ if and only if $f(0,0) f(1,0)^{-1} f(1,1) f(0,1)^{-1} = 1$. -/
theorem mem_degreeOneStruct_cubes_two_iff {G : Type*} [Group G] (f : Cube 2 → G) :
    f ∈ (degreeOneStruct G).cubes 2 ↔
      f ![0, 0] * (f ![1, 0])⁻¹ * f ![1, 1] * (f ![0, 1])⁻¹ = 1 := by
  rw [mem_degreeOneStruct_cubes_iff]
  constructor
  · rintro ⟨g₀, g, rfl⟩
    simp only [simpleCubeEval_def, orderedProd_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.val_zero, Fin.val_one, pow_zero, pow_one]; group
  · intro h
    have h11 : f ![1, 1] = f ![1, 0] * (f ![0, 0])⁻¹ * f ![0, 1] :=
      (mul_inv_mul_inv_eq_one_iff _ _ _ _).mp h
    refine ⟨f ![0, 0], ![(f ![0, 0])⁻¹ * f ![1, 0], (f ![0, 0])⁻¹ * f ![0, 1]], funext ?_⟩
    refine forall_cubeTwo ?_ ?_ ?_ ?_
    · simp [simpleCubeEval_def, orderedProd_two]
    · simp only [simpleCubeEval_def, orderedProd_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.val_zero, Fin.val_one, pow_zero, pow_one]; group
    · simp only [simpleCubeEval_def, orderedProd_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.val_zero, Fin.val_one, pow_zero, pow_one]; group
    · simp only [simpleCubeEval_def, orderedProd_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.val_one, pow_one, h11]; group

/-- Solved-corner form for $2$-dimensional cubes in $C^2(\mathcal{D}_1(G))$:
$f \in C^2(\mathcal{D}_1(G))$ if and only if $f(1,1) = f(1,0) f(0,0)^{-1} f(0,1)$. -/
theorem mem_degreeOneStruct_cubes_two_iff_eq {G : Type*} [Group G] (f : Cube 2 → G) :
    f ∈ (degreeOneStruct G).cubes 2 ↔ f ![1, 1] = f ![1, 0] * (f ![0, 0])⁻¹ * f ![0, 1] :=
  (mem_degreeOneStruct_cubes_two_iff f).trans (mul_inv_mul_inv_eq_one_iff _ _ _ _)

/-! ### Determination on $\{0,1\}^k_1$ and the $1$-step groupspace axioms for $\mathcal{D}_1(G)$ -/

/-- Two cubes in $C^k(\mathcal{D}_1(G))$ that agree on all vertices of height at most $1$ are
equal everywhere on $\{0,1\}^k$. -/
theorem eq_of_mem_degreeOneStruct_eq_on_height_le_one {G : Type*} [Group G] {k : ℕ}
    {c₁ c₂ : Cube k → G} (hc₁ : c₁ ∈ (degreeOneStruct G).cubes k)
    (hc₂ : c₂ ∈ (degreeOneStruct G).cubes k)
    (h : ∀ v : CubeAtMost k 1, c₁ v.1 = c₂ v.1) : c₁ = c₂ := by
  obtain ⟨a₀, a, rfl⟩ := hc₁; obtain ⟨b₀, b, rfl⟩ := hc₂
  have h0 : a₀ = b₀ := by simpa using h ⟨cubeZero k, by simp⟩
  subst h0
  have ha : a = b := funext fun i ↦ by simpa using h ⟨Pi.single i 1, (cubeHeight_single i).le⟩
  rw [ha]

private lemma eq_cubeZero_or_exists_single_of_cubeHeight_le_one {n : ℕ} {v : Cube n}
    (hv : cubeHeight v ≤ 1) : v = cubeZero n ∨ ∃ i : Fin n, v = Pi.single i 1 := by
  have h01 : cubeHeight v = 0 ∨ cubeHeight v = 1 := by omega
  rcases h01 with h0 | h1
  · exact Or.inl (cubeHeight_eq_zero.mp h0)
  · rw [cubeHeight_eq_card_cubeSupport, Finset.card_eq_one] at h1
    obtain ⟨i, hi⟩ := h1
    refine Or.inr ⟨i, cubeSupport_inj.mp ?_⟩
    rw [hi]; ext j; simp only [Finset.mem_singleton, mem_cubeSupport]
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji]

private lemma presheaf_degreeOneStruct {G : Type*} [Group G] {n m : ℕ}
    {ϕ : Cube n → Cube m} {ψ : Cube m → G}
    (hϕ : IsGroupspaceCubeMorphism ϕ) (hψ : ψ ∈ (degreeOneStruct G).cubes m) :
    ψ ∘ ϕ ∈ (degreeOneStruct G).cubes n := by
  obtain ⟨q, hq, rfl⟩ := mem_degreeOneStruct_cubes_iff_comp_fundamentalCube.mp hψ
  obtain ⟨α, hα, hα_eq⟩ := (isGroupspaceCubeMorphism_iff_extends_freeGroupAffine ϕ).mp hϕ
  exact mem_degreeOneStruct_cubes_iff_comp_fundamentalCube.mpr
    ⟨q ∘ α, hq.comp hα, funext fun v ↦ by simp [Function.comp_apply, hα_eq v]⟩

/-- For every group $G$, the degree-one cube structure $\mathcal{D}_1(G)$ is a groupspace. -/
theorem isGroupspace_degreeOneStruct (G : Type*) [Group G] :
    IsGroupspace (degreeOneStruct G) where
  presheaf _ _ _ _ hϕ hψ := presheaf_degreeOneStruct hϕ hψ
  ergodicity := degreeOneStruct_cubes_one G
  completion := by
    intro n f hf
    rcases n with _ | _ | m
    · exact ⟨fun _ ↦ 1, by simp, fun v ↦ isEmptyElim v⟩
    · exact ⟨fun v ↦ if hv : v ≠ cubeOne 1 then f ⟨v, hv⟩ else 1, isSimpleCube_one _,
        fun v ↦ by simp [v.2]⟩
    · let k := m + 1
      have hk_gt : 1 < k + 1 := by omega
      have hz_ne : cubeZero (k + 1) ≠ cubeOne (k + 1) :=
        ne_cubeOne_iff_cubeHeight_lt.mpr (by simp [k])
      have hs_ne : ∀ i : Fin (k + 1), Pi.single i (1 : Fin 2) ≠ cubeOne (k + 1) :=
        fun i ↦ ne_cubeOne_iff_cubeHeight_lt.mpr (by rw [cubeHeight_single]; exact hk_gt)
      let a₀ : G := f ⟨cubeZero (k + 1), hz_ne⟩
      let a : Fin (k + 1) → G := fun i ↦ a₀⁻¹ * f ⟨Pi.single i 1, hs_ne i⟩
      let c : Cube (k + 1) → G := simpleCubeEval a₀ a
      have hc_mem : c ∈ (degreeOneStruct G).cubes (k + 1) :=
        simpleCubeEval_mem_degreeOneStruct_cubes a₀ a
      have hc_le_one : ∀ (u : Cube (k + 1)) (hu : cubeHeight u ≤ 1),
          c u = f ⟨u, ne_cubeOne_iff_cubeHeight_lt.mpr (lt_of_le_of_lt hu hk_gt)⟩ := by
        intro u hu
        rcases eq_cubeZero_or_exists_single_of_cubeHeight_le_one hu with rfl | ⟨i, rfl⟩ <;>
          simp [c, a, a₀]
      refine ⟨c, hc_mem, fun v ↦ ?_⟩
      obtain ⟨i, x, hix⟩ := exists_faceEmbed_zero_of_ne_cubeOne v.2
      have hface_c : c ∘ faceEmbed i 0 ∈ (degreeOneStruct G).cubes k :=
        presheaf_degreeOneStruct (isGroupspaceCubeMorphism_faceEmbed i 0) hc_mem
      have hface_eq : c ∘ faceEmbed i 0 =
          fun w : Cube k ↦ f ⟨faceEmbed i 0 w, faceEmbed_zero_ne_cubeOne i w⟩ := by
        refine eq_of_mem_degreeOneStruct_eq_on_height_le_one hface_c (hf i) (fun w ↦ ?_)
        have hw_ht : cubeHeight (faceEmbed i 0 w.1) ≤ 1 := by
          rw [faceEmbed_def, cubeHeight_insertNth, Fin.val_zero, zero_add]; exact w.2
        exact hc_le_one (faceEmbed i 0 w.1) hw_ht
      have hx := congrFun hface_eq x
      simp only [Function.comp_apply] at hx
      convert hx using 2
      · exact hix.symm
      · exact Subtype.ext hix.symm

/-- For every group $G$, the degree-one cube structure $\mathcal{D}_1(G)$ is $1$-step. -/
theorem isKStep_one_degreeOneStruct (G : Type*) [Group G] :
    IsKStep 1 (degreeOneStruct G) := fun _ _ hc₁ hc₂ heq ↦
  eq_of_mem_degreeOneStruct_eq_on_height_le_one hc₁ hc₂ fun v ↦
    heq ⟨v.1, ne_cubeOne_iff_cubeHeight_lt.mpr (lt_of_le_of_lt v.2 (by decide))⟩

/-- Every $\mathcal{D}_1(G)$ is $1$-ergodic. -/
theorem isKErgodic_one_degreeOneStruct (G : Type*) [Group G] :
    IsKErgodic 1 (degreeOneStruct G) :=
  degreeOneStruct_cubes_one G

/-- For any nontrivial group $G$, $\mathcal{D}_1(G)$ is not $2$-ergodic. -/
theorem not_isKErgodic_two_degreeOneStruct {G : Type*} [Group G] [Nontrivial G] :
    ¬ IsKErgodic 2 (degreeOneStruct G) := by
  intro herg
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  let f : Cube 2 → G := fun v ↦ if v 0 = 1 ∧ v 1 = 1 then g else 1
  have hf : f ∈ (degreeOneStruct G).cubes 2 :=
    (isKErgodic_iff_forall 2 (degreeOneStruct G)).mp herg f
  have heq := (mem_degreeOneStruct_cubes_two_iff_eq f).mp hf
  have h00 : f ![0, 0] = 1 := rfl
  have h10 : f ![1, 0] = 1 := rfl
  have h01 : f ![0, 1] = 1 := rfl
  have h11 : f ![1, 1] = g := rfl
  rw [h11, h10, h00, h01, inv_one, mul_one, mul_one] at heq
  exact hg heq

/-! ### Commutativity, affine morphisms, group isomorphisms, and translations on $\mathcal{D}_1$ -/

private lemma orderedProd_comp_perm_of_comm {G : Type*} [Group G]
    (hcomm : ∀ a b : G, a * b = b * a) {m : ℕ} (σ : Equiv.Perm (Fin m)) (f : Fin m → G) :
    orderedProd (f ∘ σ) = orderedProd f := by
  let cg : CommGroup G := { ‹Group G› with mul_comm := hcomm }
  have h1 : orderedProd (f ∘ σ) = @Finset.prod (Fin m) G cg.toCommMonoid Finset.univ (f ∘ σ) :=
    @orderedProd_eq_prod m G cg.toCommMonoid (f ∘ σ)
  have h2 : orderedProd f = @Finset.prod (Fin m) G cg.toCommMonoid Finset.univ f :=
    @orderedProd_eq_prod m G cg.toCommMonoid f
  rw [h1, h2]
  exact @Fintype.prod_equiv (Fin m) (Fin m) G _ _ cg.toCommMonoid σ (f ∘ σ) f (fun _ ↦ rfl)

/-- The cube structure $\mathcal{D}_1(G)$ is a nilspace if and only if $G$ is commutative. -/
theorem isNilspace_degreeOneStruct_iff_comm {G : Type*} [Group G] :
    IsNilspace (degreeOneStruct G) ↔ ∀ a b : G, a * b = b * a := by
  constructor
  · intro hN a b
    let c : Cube 2 → G := simpleCubeEval 1 ![a, b]
    have hc : c ∈ (degreeOneStruct G).cubes 2 := simpleCubeEval_mem_degreeOneStruct_cubes 1 ![a, b]
    let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
    have hswap : c ∘ (fun v : Cube 2 ↦ v ∘ σ) ∈ (degreeOneStruct G).cubes 2 :=
      hN.presheaf (isNilspaceCubeMorphism_comp_perm σ) hc
    have heq := (mem_degreeOneStruct_cubes_two_iff_eq (c ∘ fun v : Cube 2 ↦ v ∘ σ)).mp hswap
    have h00 : (fun v : Cube 2 ↦ v ∘ σ) ![0, 0] = ![0, 0] := by funext i; fin_cases i <;> rfl
    have h10 : (fun v : Cube 2 ↦ v ∘ σ) ![1, 0] = ![0, 1] := by funext i; fin_cases i <;> rfl
    have h01 : (fun v : Cube 2 ↦ v ∘ σ) ![0, 1] = ![1, 0] := by funext i; fin_cases i <;> rfl
    have h11 : (fun v : Cube 2 ↦ v ∘ σ) ![1, 1] = ![1, 1] := by funext i; fin_cases i <;> rfl
    simp only [Function.comp_apply, h00, h10, h01, h11, c, simpleCubeEval_def, orderedProd_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_zero, Fin.val_one, pow_zero, pow_one,
      mul_one, one_mul, inv_one] at heq
    exact heq
  · intro hcomm
    refine ⟨?_, (isGroupspace_degreeOneStruct G).ergodicity,
      (isGroupspace_degreeOneStruct G).completion⟩
    intro n m ϕ c hϕ hc
    obtain ⟨σ, ψ, hψ, rfl⟩ :=
      exists_perm_comp_isGroupspaceCubeMorphism_of_isNilspaceCubeMorphism hϕ
    have hperm : c ∘ (fun v : Cube m ↦ v ∘ σ) ∈ (degreeOneStruct G).cubes m := by
      obtain ⟨a₀, a, rfl⟩ := hc
      refine ⟨a₀, a ∘ σ.symm, funext fun v ↦ ?_⟩
      simp only [Function.comp_apply, simpleCubeEval_def]; congr 1
      let f : Fin m → G := fun j ↦ (a (σ.symm j)) ^ (v j : ℕ)
      have hfg : (fun i : Fin m ↦ (a i) ^ (v (σ i) : ℕ)) = f ∘ σ := funext fun i ↦ by simp [f]
      rw [hfg, orderedProd_comp_perm_of_comm hcomm σ f]
    rw [← Function.comp_assoc]
    exact (isGroupspace_degreeOneStruct G).presheaf hψ hperm

/-- For every commutative group $G$, $\mathcal{D}_1(G)$ is a nilspace. -/
theorem isNilspace_degreeOneStruct (G : Type*) [CommGroup G] :
    IsNilspace (degreeOneStruct G) :=
  isNilspace_degreeOneStruct_iff_comm.mpr mul_comm

/-- Every affine group morphism $f : G_1 \to G_2$ induces a groupspace morphism
$\mathcal{D}_1(G_1) \to \mathcal{D}_1(G_2)$. -/
theorem IsAffineGroupHom.isGroupspaceMorphism_degreeOneStruct {G₁ G₂ : Type*}
    [Group G₁] [Group G₂] {f : G₁ → G₂} (hf : IsAffineGroupHom f) :
    IsGroupspaceMorphism (degreeOneStruct G₁) (degreeOneStruct G₂) f := by
  intro n c hc
  obtain ⟨g, hg, rfl⟩ := mem_degreeOneStruct_cubes_iff_comp_fundamentalCube.mp hc
  exact mem_degreeOneStruct_cubes_iff_comp_fundamentalCube.mpr ⟨f ∘ g, hf.comp hg, rfl⟩

/-- Every group homomorphism $\phi : G_1 \to^* G_2$ induces a groupspace morphism
$\mathcal{D}_1(G_1) \to \mathcal{D}_1(G_2)$. -/
theorem isGroupspaceMorphism_degreeOneStruct_of_monoidHom {G₁ G₂ : Type*}
    [Group G₁] [Group G₂] (φ : G₁ →* G₂) :
    IsGroupspaceMorphism (degreeOneStruct G₁) (degreeOneStruct G₂) φ :=
  (MonoidHom.isAffineGroupHom φ).isGroupspaceMorphism_degreeOneStruct

private lemma isAffineGroupHom_of_preserves_cubes_two {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    {f : G₁ → G₂} (hf2 : ∀ c ∈ (degreeOneStruct G₁).cubes 2, f ∘ c ∈ (degreeOneStruct G₂).cubes 2) :
    IsAffineGroupHom f := by
  refine isAffineGroupHom_iff_quadruple.mpr fun a b c d habcd ↦ ?_
  let q : Cube 2 → G₁ :=
    fun v ↦ if v 0 = 0 then (if v 1 = 0 then a else d) else (if v 1 = 0 then b else c)
  have hq : q ∈ (degreeOneStruct G₁).cubes 2 := by
    rw [mem_degreeOneStruct_cubes_two_iff]; simpa [q] using habcd
  have hfq := hf2 q hq
  rw [mem_degreeOneStruct_cubes_two_iff] at hfq; simpa [q] using hfq

/-- A map $f : G_1 \to G_2$ is a groupspace morphism $\mathcal{D}_1(G_1) \to \mathcal{D}_1(G_2)$
if and only if it is an affine group morphism. -/
theorem isGroupspaceMorphism_degreeOneStruct_iff_isAffineGroupHom {G₁ G₂ : Type*}
    [Group G₁] [Group G₂] {f : G₁ → G₂} :
    IsGroupspaceMorphism (degreeOneStruct G₁) (degreeOneStruct G₂) f ↔ IsAffineGroupHom f :=
  ⟨fun hf ↦ isAffineGroupHom_of_preserves_cubes_two fun _ hc ↦ hf hc,
    fun hf ↦ hf.isGroupspaceMorphism_degreeOneStruct⟩

/-- A map $f : G_1 \to G_2$ is a groupspace morphism $\mathcal{D}_1(G_1) \to \mathcal{D}_1(G_2)$
if and only if postcomposition with $f$ preserves $2$-dimensional cubes. -/
theorem isGroupspaceMorphism_degreeOneStruct_iff_cubes_two {G₁ G₂ : Type*}
    [Group G₁] [Group G₂] {f : G₁ → G₂} :
    IsGroupspaceMorphism (degreeOneStruct G₁) (degreeOneStruct G₂) f ↔
      ∀ c ∈ (degreeOneStruct G₁).cubes 2, f ∘ c ∈ (degreeOneStruct G₂).cubes 2 :=
  ⟨fun hf _ hc ↦ hf hc,
    fun hf2 ↦ (isAffineGroupHom_of_preserves_cubes_two hf2).isGroupspaceMorphism_degreeOneStruct⟩

/-- A group isomorphism $e : G_1 \simeq^* G_2$ induces a groupspace isomorphism
$\mathcal{D}_1(G_1) \simeq \mathcal{D}_1(G_2)$. -/
def groupspaceIsoDegreeOneOfMulEquiv {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) : GroupspaceIso (degreeOneStruct G₁) (degreeOneStruct G₂) where
  toEquiv := e.toEquiv
  map_cubes n c := by
    refine ⟨fun hc ↦ ?_,
      fun hc ↦ isGroupspaceMorphism_degreeOneStruct_of_monoidHom e.toMonoidHom hc⟩
    have hsymm := isGroupspaceMorphism_degreeOneStruct_of_monoidHom e.symm.toMonoidHom hc
    have hcomp : (e.symm.toMonoidHom : G₂ → G₁) ∘ (e.toEquiv ∘ c) = c :=
      funext fun v ↦ e.symm_apply_apply (c v)
    rwa [hcomp] at hsymm

/-- Underlying bijection of `groupspaceIsoDegreeOneOfMulEquiv e`. -/
@[simp, grind =] theorem groupspaceIsoDegreeOneOfMulEquiv_toEquiv {G₁ G₂ : Type*}
    [Group G₁] [Group G₂] (e : G₁ ≃* G₂) :
    (groupspaceIsoDegreeOneOfMulEquiv e).toEquiv = e.toEquiv := rfl

/-- Normalization of any groupspace isomorphism $e : \mathcal{D}_1(G_1) \simeq \mathcal{D}_1(G_2)$
at the identity element yields a group isomorphism $G_1 \simeq^* G_2$, defined by
$x \mapsto e(1)^{-1} e(x)$. -/
def mulEquivOfGroupspaceIsoDegreeOne {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (e : GroupspaceIso (degreeOneStruct G₁) (degreeOneStruct G₂)) : G₁ ≃* G₂ where
  toFun x := (e.toEquiv 1)⁻¹ * e.toEquiv x
  invFun y := e.toEquiv.symm (e.toEquiv 1 * y)
  left_inv x := by simp
  right_inv y := by simp
  map_mul' x y := by
    have haff : IsAffineGroupHom e.toEquiv :=
      isGroupspaceMorphism_degreeOneStruct_iff_isAffineGroupHom.mp e.toEquiv_isGroupspaceMorphism
    have hrel : (1 : G₁) * x⁻¹ * (x * y) * y⁻¹ = 1 := by group
    have hquad := (isAffineGroupHom_iff_quadruple.mp haff) 1 x (x * y) y hrel
    have hxy : e.toEquiv (x * y) = e.toEquiv x * (e.toEquiv 1)⁻¹ * e.toEquiv y :=
      (mul_inv_mul_inv_eq_one_iff _ _ _ _).mp hquad
    rw [hxy]; group

/-- Pointwise evaluation formula for `mulEquivOfGroupspaceIsoDegreeOne e`. -/
@[simp, grind =] theorem mulEquivOfGroupspaceIsoDegreeOne_apply {G₁ G₂ : Type*}
    [Group G₁] [Group G₂] (e : GroupspaceIso (degreeOneStruct G₁) (degreeOneStruct G₂)) (x : G₁) :
    mulEquivOfGroupspaceIsoDegreeOne e x = (e.toEquiv 1)⁻¹ * e.toEquiv x := rfl

/-- Two degree-one groupspaces $\mathcal{D}_1(G_1)$ and $\mathcal{D}_1(G_2)$ are isomorphic as
groupspaces if and only if $G_1$ and $G_2$ are isomorphic as groups. -/
theorem nonempty_groupspaceIso_degreeOneStruct_iff {G₁ G₂ : Type*} [Group G₁] [Group G₂] :
    Nonempty (GroupspaceIso (degreeOneStruct G₁) (degreeOneStruct G₂)) ↔ Nonempty (G₁ ≃* G₂) :=
  ⟨fun ⟨e⟩ ↦ ⟨mulEquivOfGroupspaceIsoDegreeOne e⟩,
    fun ⟨e⟩ ↦ ⟨groupspaceIsoDegreeOneOfMulEquiv e⟩⟩

/-- Left multiplication $x \mapsto g x$ on a group $G$ is an affine group morphism. -/
theorem isAffineGroupHom_mulLeft {G : Type*} [Group G] (g : G) :
    IsAffineGroupHom (fun x : G ↦ g * x) :=
  isAffineGroupHom_iff_left.mpr ⟨g, MonoidHom.id G, fun _ ↦ rfl⟩

/-- Right multiplication $x \mapsto x g$ on a group $G$ is an affine group morphism. -/
theorem isAffineGroupHom_mulRight {G : Type*} [Group G] (g : G) :
    IsAffineGroupHom (fun x : G ↦ x * g) :=
  isAffineGroupHom_iff_right.mpr ⟨g, MonoidHom.id G, fun _ ↦ rfl⟩

/-- Left multiplication $x \mapsto g x$ as a groupspace automorphism of $\mathcal{D}_1(G)$. -/
def groupspaceIsoMulLeft {G : Type*} [Group G] (g : G) :
    GroupspaceIso (degreeOneStruct G) (degreeOneStruct G) where
  toEquiv := Equiv.mulLeft g
  map_cubes n c := by
    refine ⟨fun hc ↦ ?_,
      fun hc ↦ (isAffineGroupHom_mulLeft g).isGroupspaceMorphism_degreeOneStruct hc⟩
    have hinv := (isAffineGroupHom_mulLeft g⁻¹).isGroupspaceMorphism_degreeOneStruct hc
    have hcomp : (fun x : G ↦ g⁻¹ * x) ∘ (Equiv.mulLeft g ∘ c) = c :=
      funext fun v ↦ inv_mul_cancel_left g (c v)
    rwa [hcomp] at hinv

@[simp, grind =] theorem groupspaceIsoMulLeft_toEquiv {G : Type*} [Group G] (g : G) :
    (groupspaceIsoMulLeft g).toEquiv = Equiv.mulLeft g := rfl
theorem groupspaceIsoMulLeft_apply {G : Type*} [Group G] (g x : G) :
    (groupspaceIsoMulLeft g).toEquiv x = g * x := rfl
@[simp] theorem groupspaceIsoMulLeft_one (G : Type*) [Group G] :
    groupspaceIsoMulLeft (1 : G) = GroupspaceIso.refl (degreeOneStruct G) := by
  ext x; exact one_mul x
/-- Composition law for left multiplication automorphisms on $\mathcal{D}_1(G)$. -/
theorem groupspaceIsoMulLeft_mul {G : Type*} [Group G] (g h : G) :
    groupspaceIsoMulLeft (g * h) = (groupspaceIsoMulLeft h).trans (groupspaceIsoMulLeft g) := by
  ext x; exact mul_assoc g h x
@[simp] theorem groupspaceIsoMulLeft_symm {G : Type*} [Group G] (g : G) :
    (groupspaceIsoMulLeft g).symm = groupspaceIsoMulLeft g⁻¹ := by
  ext x; rfl

/-- Right multiplication $x \mapsto x g$ as a groupspace automorphism of $\mathcal{D}_1(G)$. -/
def groupspaceIsoMulRight {G : Type*} [Group G] (g : G) :
    GroupspaceIso (degreeOneStruct G) (degreeOneStruct G) where
  toEquiv := Equiv.mulRight g
  map_cubes n c := by
    refine ⟨fun hc ↦ ?_,
      fun hc ↦ (isAffineGroupHom_mulRight g).isGroupspaceMorphism_degreeOneStruct hc⟩
    have hinv := (isAffineGroupHom_mulRight g⁻¹).isGroupspaceMorphism_degreeOneStruct hc
    have hcomp : (fun x : G ↦ x * g⁻¹) ∘ (Equiv.mulRight g ∘ c) = c :=
      funext fun v ↦ mul_inv_cancel_right (c v) g
    rwa [hcomp] at hinv

@[simp, grind =] theorem groupspaceIsoMulRight_toEquiv {G : Type*} [Group G] (g : G) :
    (groupspaceIsoMulRight g).toEquiv = Equiv.mulRight g := rfl
theorem groupspaceIsoMulRight_apply {G : Type*} [Group G] (g x : G) :
    (groupspaceIsoMulRight g).toEquiv x = x * g := rfl
@[simp] theorem groupspaceIsoMulRight_one (G : Type*) [Group G] :
    groupspaceIsoMulRight (1 : G) = GroupspaceIso.refl (degreeOneStruct G) := by
  ext x; exact mul_one x
/-- Composition law for right multiplication automorphisms on $\mathcal{D}_1(G)$. -/
theorem groupspaceIsoMulRight_mul {G : Type*} [Group G] (g h : G) :
    groupspaceIsoMulRight (g * h) = (groupspaceIsoMulRight g).trans (groupspaceIsoMulRight h) := by
  ext x; exact (mul_assoc x g h).symm
@[simp] theorem groupspaceIsoMulRight_symm {G : Type*} [Group G] (g : G) :
    (groupspaceIsoMulRight g).symm = groupspaceIsoMulRight g⁻¹ := by
  ext x; rfl

/-! ### Classification of $1$-step groupspaces -/

/-- The $2$-dimensional corner on $\{0,1\}^2_*$ assigning $x_{00}$ to $(0,0)$, $x_{10}$ to $(1,0)$,
and $x_{01}$ to $(0,1)$. -/
def cornerTwo {X : Type u} (x₀₀ x₁₀ x₀₁ : X) (v : CornerDomain 2) : X :=
  if v.1 0 = 0 then (if v.1 1 = 0 then x₀₀ else x₀₁) else x₁₀

theorem cornerTwo_def {X : Type u} (x₀₀ x₁₀ x₀₁ : X) (v : CornerDomain 2) :
    cornerTwo x₀₀ x₁₀ x₀₁ v =
      if v.1 0 = 0 then (if v.1 1 = 0 then x₀₀ else x₀₁) else x₁₀ := rfl
@[simp, grind =] theorem cornerTwo_apply_00 {X : Type u} (x₀₀ x₁₀ x₀₁ : X)
    (h : (![0, 0] : Cube 2) ≠ cubeOne 2) : cornerTwo x₀₀ x₁₀ x₀₁ ⟨![0, 0], h⟩ = x₀₀ := rfl
@[simp, grind =] theorem cornerTwo_apply_10 {X : Type u} (x₀₀ x₁₀ x₀₁ : X)
    (h : (![1, 0] : Cube 2) ≠ cubeOne 2) : cornerTwo x₀₀ x₁₀ x₀₁ ⟨![1, 0], h⟩ = x₁₀ := rfl
@[simp, grind =] theorem cornerTwo_apply_01 {X : Type u} (x₀₀ x₁₀ x₀₁ : X)
    (h : (![0, 1] : Cube 2) ≠ cubeOne 2) : cornerTwo x₀₀ x₁₀ x₀₁ ⟨![0, 1], h⟩ = x₀₁ := rfl

/-- In any groupspace, every map on $\{0,1\}^2_*$ is a valid $2$-corner by $1$-ergodicity. -/
theorem IsGroupspace.isCorner_two {X : Type u} {C : CubeStructure X} (hC : IsGroupspace C)
    (f : CornerDomain 2 → X) : IsCorner C 2 f :=
  fun _ ↦ hC.ergodicity ▸ Set.mem_univ _

private lemma forall_cornerDomain_two_iff {X : Type u} (c : Cube 2 → X) (x₀₀ x₁₀ x₀₁ : X) :
    (∀ v : CornerDomain 2, c v.1 = cornerTwo x₀₀ x₁₀ x₀₁ v) ↔
      c ![0, 0] = x₀₀ ∧ c ![1, 0] = x₁₀ ∧ c ![0, 1] = x₀₁ := by
  refine ⟨fun h ↦ ⟨h ⟨![0, 0], by decide⟩, h ⟨![1, 0], by decide⟩, h ⟨![0, 1], by decide⟩⟩, ?_⟩
  rintro ⟨h00, h10, h01⟩ ⟨v, hv⟩; revert hv; revert v
  refine forall_cubeTwo (fun _ ↦ h00) (fun _ ↦ h10) (fun _ ↦ h01) (fun h11 ↦ ?_)
  exfalso; apply h11; funext i; fin_cases i <;> rfl

/-- Chosen completion value at $(1,1)$ of the $2$-corner $(0,0) \mapsto x_{00}$,
$(1,0) \mapsto x_{10}$, $(0,1) \mapsto x_{01}$ in a groupspace (uniquely determined when `C` is
$1$-step). -/
noncomputable def completeTwo {X : Type u} {C : CubeStructure X} (hC : IsGroupspace C)
    (x₀₀ x₁₀ x₀₁ : X) : X :=
  (hC.completion 2 (cornerTwo x₀₀ x₁₀ x₀₁) (hC.isCorner_two _)).choose ![1, 1]

/-- The completed $2$-cube in $C^2(X)$ extending `cornerTwo x₀₀ x₁₀ x₀₁` by
`completeTwo hC x₀₀ x₁₀ x₀₁` at $(1,1)$. -/
noncomputable def completeTwoCube {X : Type u} {C : CubeStructure X} (hC : IsGroupspace C)
    (x₀₀ x₁₀ x₀₁ : X) : Cube 2 → X :=
  (hC.completion 2 (cornerTwo x₀₀ x₁₀ x₀₁) (hC.isCorner_two _)).choose

/-- Membership of the completed $2$-cube `completeTwoCube` in $C^2(X)$. -/
theorem completeTwoCube_mem {X : Type u} {C : CubeStructure X} (hC : IsGroupspace C)
    (x₀₀ x₁₀ x₀₁ : X) : completeTwoCube hC x₀₀ x₁₀ x₀₁ ∈ C.cubes 2 :=
  (hC.completion 2 (cornerTwo x₀₀ x₁₀ x₀₁) (hC.isCorner_two _)).choose_spec.1
@[simp, grind =] theorem completeTwoCube_apply_00 {X : Type u} {C : CubeStructure X}
    (hC : IsGroupspace C) (x₀₀ x₁₀ x₀₁ : X) : completeTwoCube hC x₀₀ x₁₀ x₀₁ ![0, 0] = x₀₀ :=
  ((forall_cornerDomain_two_iff _ _ _ _).mp
    (hC.completion 2 (cornerTwo x₀₀ x₁₀ x₀₁) (hC.isCorner_two _)).choose_spec.2).1
@[simp, grind =] theorem completeTwoCube_apply_10 {X : Type u} {C : CubeStructure X}
    (hC : IsGroupspace C) (x₀₀ x₁₀ x₀₁ : X) : completeTwoCube hC x₀₀ x₁₀ x₀₁ ![1, 0] = x₁₀ :=
  ((forall_cornerDomain_two_iff _ _ _ _).mp
    (hC.completion 2 (cornerTwo x₀₀ x₁₀ x₀₁) (hC.isCorner_two _)).choose_spec.2).2.1
@[simp, grind =] theorem completeTwoCube_apply_01 {X : Type u} {C : CubeStructure X}
    (hC : IsGroupspace C) (x₀₀ x₁₀ x₀₁ : X) : completeTwoCube hC x₀₀ x₁₀ x₀₁ ![0, 1] = x₀₁ :=
  ((forall_cornerDomain_two_iff _ _ _ _).mp
    (hC.completion 2 (cornerTwo x₀₀ x₁₀ x₀₁) (hC.isCorner_two _)).choose_spec.2).2.2
@[simp, grind =] theorem completeTwoCube_apply_11 {X : Type u} {C : CubeStructure X}
    (hC : IsGroupspace C) (x₀₀ x₁₀ x₀₁ : X) :
    completeTwoCube hC x₀₀ x₁₀ x₀₁ ![1, 1] = completeTwo hC x₀₀ x₁₀ x₀₁ := rfl

/-- In a $1$-step groupspace, a map $c : \{0,1\}^2 \to X$ belongs to $C^2(X)$ if and only if
$c(1,1)$ equals the unique $2$-corner completion of $(c(0,0), c(1,0), c(0,1))$. -/
theorem mem_cubes_two_iff_completeTwo {X : Type u} {C : CubeStructure X}
    (hC : IsGroupspace C) (hk : IsKStep 1 C) (c : Cube 2 → X) :
    c ∈ C.cubes 2 ↔ c ![1, 1] = completeTwo hC (c ![0, 0]) (c ![1, 0]) (c ![0, 1]) := by
  let c' := completeTwoCube hC (c ![0, 0]) (c ![1, 0]) (c ![0, 1])
  constructor
  · intro hc
    have heq : c = c' := hk hc (completeTwoCube_mem hC _ _ _) fun v ↦
      ((forall_cornerDomain_two_iff c _ _ _).mpr ⟨rfl, rfl, rfl⟩ v).trans
        ((forall_cornerDomain_two_iff c' _ _ _).mpr
          ⟨completeTwoCube_apply_00 hC _ _ _, completeTwoCube_apply_10 hC _ _ _,
            completeTwoCube_apply_01 hC _ _ _⟩ v).symm
    exact congrFun heq ![1, 1]
  · intro h11
    have heq : c = c' := funext (forall_cubeTwo
      (completeTwoCube_apply_00 hC _ _ _).symm (completeTwoCube_apply_10 hC _ _ _).symm
      (completeTwoCube_apply_01 hC _ _ _).symm h11)
    rw [heq]; exact completeTwoCube_mem hC _ _ _

private def diagFirstTwo (v : Cube 2) : Cube 3 := ![v 0, v 0, v 1]
private def diagLastTwo (v : Cube 2) : Cube 3 := ![v 0, v 1, v 1]

private lemma isGroupspaceCubeMorphism_diag (idx : Fin 3 → Fin 2) (hmono : Monotone idx) :
    IsGroupspaceCubeMorphism (fun v : Cube 2 ↦ fun i : Fin 3 ↦ v (idx i)) := by
  let ϕ : Cube 2 → Cube 3 := fun v i ↦ v (idx i)
  have hp : ∀ i : Fin 3, cubeCoordProj 3 i ∘ ϕ = cubeCoordProj 2 (idx i) := fun _ ↦ rfl
  refine ⟨fun i ↦ Or.inr ⟨idx i, Or.inl (hp i)⟩, fun i j hij ↦ Or.inr ?_⟩
  rw [cubeMorphismDep_of_eq_proj (hp i), cubeMorphismDep_of_eq_proj (hp j)]
  exact Nat.add_le_add_right (hmono hij.le) 1

private lemma isGroupspaceCubeMorphism_diagFirstTwo : IsGroupspaceCubeMorphism diagFirstTwo := by
  have heq : diagFirstTwo = fun v : Cube 2 ↦ fun i : Fin 3 ↦ v (![0, 0, 1] i) :=
    funext fun _ ↦ funext fun i ↦ by fin_cases i <;> rfl
  rw [heq]; exact isGroupspaceCubeMorphism_diag ![0, 0, 1] fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> simp_all

private lemma isGroupspaceCubeMorphism_diagLastTwo : IsGroupspaceCubeMorphism diagLastTwo := by
  have heq : diagLastTwo = fun v : Cube 2 ↦ fun i : Fin 3 ↦ v (![0, 1, 1] i) :=
    funext fun _ ↦ funext fun i ↦ by fin_cases i <;> rfl
  rw [heq]; exact isGroupspaceCubeMorphism_diag ![0, 1, 1] fun i j h ↦ by
    fin_cases i <;> fin_cases j <;> simp_all

private lemma isGroupspaceCubeMorphism_sndProj :
    IsGroupspaceCubeMorphism (fun v : Cube 2 ↦ (![v 1] : Cube 1)) := by
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · fin_cases i; exact Or.inr ⟨1, Or.inl rfl⟩
  · fin_cases i; fin_cases j; omega

private lemma stepOneMul_assoc {X : Type u} {C : CubeStructure X}
    (hC : IsGroupspace C) (hk : IsKStep 1 C) (e x y z : X) :
    completeTwo hC e (completeTwo hC e x y) z = completeTwo hC e x (completeTwo hC e y z) := by
  let b := completeTwo hC e
  let f₀ : Cube 3 → X := fun v ↦
    if v 0 = 0 then
      if v 1 = 0 then (if v 2 = 0 then e else z) else (if v 2 = 0 then y else b y z)
    else
      if v 1 = 0 then (if v 2 = 0 then x else b x z) else b x y
  have hcorner : IsCorner C 3 (fun v : CornerDomain 3 ↦ f₀ v.1) := fun i ↦ by
    fin_cases i <;> exact (mem_cubes_two_iff_completeTwo hC hk _).mpr rfl
  obtain ⟨c, hc, hcf⟩ := hC.completion 3 (fun v : CornerDomain 3 ↦ f₀ v.1) hcorner
  have hc000 : c ![0, 0, 0] = e := hcf ⟨![0, 0, 0], by decide⟩
  have hc100 : c ![1, 0, 0] = x := hcf ⟨![1, 0, 0], by decide⟩
  have hc001 : c ![0, 0, 1] = z := hcf ⟨![0, 0, 1], by decide⟩
  have hc110 : c ![1, 1, 0] = b x y := hcf ⟨![1, 1, 0], by decide⟩
  have hc011 : c ![0, 1, 1] = b y z := hcf ⟨![0, 1, 1], by decide⟩
  have h1 : c ![1, 1, 1] = b (b x y) z := by
    have hm := hC.presheaf isGroupspaceCubeMorphism_diagFirstTwo hc
    have heq := (mem_cubes_two_iff_completeTwo hC hk (c ∘ diagFirstTwo)).mp hm
    simpa [Function.comp_apply, diagFirstTwo, hc000, hc110, hc001, b] using heq
  have h2 : c ![1, 1, 1] = b x (b y z) := by
    have hm := hC.presheaf isGroupspaceCubeMorphism_diagLastTwo hc
    have heq := (mem_cubes_two_iff_completeTwo hC hk (c ∘ diagLastTwo)).mp hm
    simpa [Function.comp_apply, diagLastTwo, hc000, hc100, hc011, b] using heq
  exact h1.symm.trans h2

private lemma stepOneMul_one_left {X : Type u} {C : CubeStructure X}
    (hC : IsGroupspace C) (hk : IsKStep 1 C) (e x : X) : completeTwo hC e e x = x := by
  let f : Cube 1 → X := fun w ↦ if w 0 = 0 then e else x
  have hf : f ∈ C.cubes 1 := hC.ergodicity ▸ Set.mem_univ f
  let ϕ : Cube 2 → Cube 1 := fun v ↦ ![v 1]
  have heq := (mem_cubes_two_iff_completeTwo hC hk (f ∘ ϕ)).mp
    (hC.presheaf isGroupspaceCubeMorphism_sndProj hf)
  simpa [Function.comp_apply, f, ϕ] using heq.symm

private lemma stepOneMul_inv_left {X : Type u} {C : CubeStructure X}
    (hC : IsGroupspace C) (hk : IsKStep 1 C) (e x : X) :
    completeTwo hC e (completeTwo hC x e e) x = e := by
  let f := completeTwoCube hC x e e
  have hrefl : f ∘ cubeReflect 1 ∈ C.cubes 2 :=
    hC.presheaf (isGroupspaceCubeMorphism_cubeReflect 1) (completeTwoCube_mem hC x e e)
  have heq := (mem_cubes_two_iff_completeTwo hC hk (f ∘ cubeReflect 1)).mp hrefl
  have hr00 : cubeReflect (1 : Fin 2) ![0, 0] = ![0, 1] := by funext i; fin_cases i <;> rfl
  have hr10 : cubeReflect (1 : Fin 2) ![1, 0] = ![1, 1] := by funext i; fin_cases i <;> rfl
  have hr01 : cubeReflect (1 : Fin 2) ![0, 1] = ![0, 0] := by funext i; fin_cases i <;> rfl
  have hr11 : cubeReflect (1 : Fin 2) ![1, 1] = ![1, 0] := by funext i; fin_cases i <;> rfl
  simp only [Function.comp_apply, hr00, hr10, hr01, hr11, f, completeTwoCube_apply_01,
    completeTwoCube_apply_11, completeTwoCube_apply_00, completeTwoCube_apply_10] at heq
  exact heq.symm

private lemma stepOneMul_one_right {X : Type u} {C : CubeStructure X}
    (hC : IsGroupspace C) (hk : IsKStep 1 C) (e x : X) : completeTwo hC e x e = x := by
  let b := completeTwo hC e; let u := fun a : X ↦ completeTwo hC a e e
  have assoc : ∀ a c d : X, b (b a c) d = b a (b c d) := stepOneMul_assoc hC hk e
  have one_l : ∀ a : X, b e a = a := stepOneMul_one_left hC hk e
  have inv_l : ∀ a : X, b (u a) a = e := stepOneMul_inv_left hC hk e
  have inv_r : ∀ a : X, b a (u a) = e := fun a ↦
    calc
      b a (u a) = b e (b a (u a)) := (one_l _).symm
      _ = b (b (u (u a)) (u a)) (b a (u a)) := by rw [inv_l (u a)]
      _ = b (u (u a)) (b (b (u a) a) (u a)) := by rw [assoc, assoc]
      _ = b (u (u a)) (b e (u a)) := by rw [inv_l a]
      _ = b (u (u a)) (u a) := by rw [one_l]
      _ = e := inv_l (u a)
  calc
    b x e = b x (b (u x) x) := by rw [inv_l x]
    _ = b (b x (u x)) x := (assoc x (u x) x).symm
    _ = b e x := by rw [inv_r x]
    _ = x := one_l x

/-- The group structure on the ground type $X$ of a $1$-step groupspace `C` induced by choosing
basepoint $e \in X$ as the identity element, with multiplication $(x, y) \mapsto b(x, y)$ and
inversion $x \mapsto u(x)$ defined by unique $2$-corner completion. -/
@[instance_reducible]
noncomputable def groupOfStepOne {X : Type u} {C : CubeStructure X}
    (hC : IsGroupspace C) (hk : IsKStep 1 C) (e : X) : Group X where
  mul x y := completeTwo hC e x y
  one := e
  inv x := completeTwo hC x e e
  mul_assoc := by exact stepOneMul_assoc hC hk e
  one_mul := by exact stepOneMul_one_left hC hk e
  mul_one := by exact stepOneMul_one_right hC hk e
  inv_mul_cancel := by exact stepOneMul_inv_left hC hk e

theorem groupOfStepOne_one {X : Type u} {C : CubeStructure X}
    (hC : IsGroupspace C) (hk : IsKStep 1 C) (e : X) : (groupOfStepOne hC hk e).one = e := rfl
/-- Multiplication formula in `groupOfStepOne hC hk e`: $x \cdot y = b_e(x, y)$. -/
theorem groupOfStepOne_mul {X : Type u} {C : CubeStructure X}
    (hC : IsGroupspace C) (hk : IsKStep 1 C) (e x y : X) :
    (groupOfStepOne hC hk e).mul x y = completeTwo hC e x y := rfl
/-- Inversion formula in `groupOfStepOne hC hk e`: $x^{-1} = u_e(x)$. -/
theorem groupOfStepOne_inv {X : Type u} {C : CubeStructure X}
    (hC : IsGroupspace C) (hk : IsKStep 1 C) (e x : X) :
    (groupOfStepOne hC hk e).inv x = completeTwo hC x e e := rfl

/-- With respect to `groupOfStepOne hC hk e`, the unique $2$-corner completion of $(x, y, z)$ in
`C` is $y x^{-1} z$. -/
theorem completeTwo_eq_groupOfStepOne {X : Type u} {C : CubeStructure X}
    (hC : IsGroupspace C) (hk : IsKStep 1 C) (e x y z : X) :
    completeTwo hC x y z =
      let G := groupOfStepOne hC hk e
      G.mul (G.mul y (G.inv x)) z := by
  let G := groupOfStepOne hC hk e
  let mulG := G.mul; let invG := G.inv
  have hm_def : ∀ a b : X, completeTwo hC e a b = mulG a b := fun _ _ ↦ rfl
  have hm_assoc : ∀ a b c : X, mulG (mulG a b) c = mulG a (mulG b c) := G.mul_assoc
  have hm_cancel : ∀ a b : X, mulG a (mulG (invG a) b) = b := fun a b ↦ by
    have h1 : mulG a (invG a) = e := @mul_inv_cancel X G a
    calc
      mulG a (mulG (invG a) b) = mulG (mulG a (invG a)) b := (hm_assoc a (invG a) b).symm
      _ = mulG e b := by rw [h1]
      _ = b := G.one_mul b
  let f₀ : Cube 3 → X := fun v ↦
    if v 0 = 0 then
      if v 1 = 0 then (if v 2 = 0 then e else mulG (invG x) z)
      else (if v 2 = 0 then mulG (invG x) y else mulG (mulG (invG x) y) (mulG (invG x) z))
    else
      if v 1 = 0 then (if v 2 = 0 then x else z) else y
  have hcorner : IsCorner C 3 (fun v : CornerDomain 3 ↦ f₀ v.1) := fun i ↦ by
    fin_cases i
    · exact (mem_cubes_two_iff_completeTwo hC hk _).mpr rfl
    · refine (mem_cubes_two_iff_completeTwo hC hk _).mpr ?_
      change z = completeTwo hC e x (mulG (invG x) z); rw [hm_def, hm_cancel]
    · refine (mem_cubes_two_iff_completeTwo hC hk _).mpr ?_
      change y = completeTwo hC e x (mulG (invG x) y); rw [hm_def, hm_cancel]
  obtain ⟨c, hc, hcf⟩ := hC.completion 3 (fun v : CornerDomain 3 ↦ f₀ v.1) hcorner
  have hc000 : c ![0, 0, 0] = e := hcf ⟨![0, 0, 0], by decide⟩
  have hc001 : c ![0, 0, 1] = mulG (invG x) z := hcf ⟨![0, 0, 1], by decide⟩
  have hc100 : c ![1, 0, 0] = x := hcf ⟨![1, 0, 0], by decide⟩
  have hc110 : c ![1, 1, 0] = y := hcf ⟨![1, 1, 0], by decide⟩
  have hc101 : c ![1, 0, 1] = z := hcf ⟨![1, 0, 1], by decide⟩
  have hc111 : c ![1, 1, 1] = mulG (mulG y (invG x)) z := by
    have hm := hC.presheaf isGroupspaceCubeMorphism_diagFirstTwo hc
    have heq := (mem_cubes_two_iff_completeTwo hC hk (c ∘ diagFirstTwo)).mp hm
    simp only [Function.comp_apply, diagFirstTwo, Matrix.cons_val_zero, Matrix.cons_val_one,
      hc000, hc110, hc001, hm_def] at heq
    exact heq.trans (hm_assoc y (invG x) z).symm
  have hupper : c ∘ faceEmbed 0 1 ∈ C.cubes 2 :=
    hC.presheaf (isGroupspaceCubeMorphism_faceEmbed 0 1) hc
  have heq := (mem_cubes_two_iff_completeTwo hC hk (c ∘ faceEmbed 0 1)).mp hupper
  have hf00 : faceEmbed (0 : Fin 3) 1 ![0, 0] = ![1, 0, 0] := by funext i; fin_cases i <;> rfl
  have hf10 : faceEmbed (0 : Fin 3) 1 ![1, 0] = ![1, 1, 0] := by funext i; fin_cases i <;> rfl
  have hf01 : faceEmbed (0 : Fin 3) 1 ![0, 1] = ![1, 0, 1] := by funext i; fin_cases i <;> rfl
  have hf11 : faceEmbed (0 : Fin 3) 1 ![1, 1] = ![1, 1, 1] := by funext i; fin_cases i <;> rfl
  simp only [Function.comp_apply, hf00, hf10, hf01, hf11, hc100, hc110, hc101, hc111] at heq
  exact heq.symm

/-- Every $1$-step groupspace structure `C` on $X$ coincides on the nose with $\mathcal{D}_1(X)$
for the group structure `groupOfStepOne hC hk e` attached to any basepoint $e \in X$. -/
theorem degreeOneStruct_groupOfStepOne_eq {X : Type u} {C : CubeStructure X}
    (hC : IsGroupspace C) (hk : IsKStep 1 C) (e : X) :
    @degreeOneStruct X (groupOfStepOne hC hk e) = C := by
  let G : Group X := groupOfStepOne hC hk e
  refine eq_of_isGroupspace_isKStep_of_cubes_succ_eq
    (@isGroupspace_degreeOneStruct X G) hC (@isKStep_one_degreeOneStruct X G) hk ?_
  ext f
  rw [@mem_degreeOneStruct_cubes_two_iff_eq X G f, mem_cubes_two_iff_completeTwo hC hk f,
    completeTwo_eq_groupOfStepOne hC hk e]
  rfl

/-- Symmetric orientation of `degreeOneStruct_groupOfStepOne_eq`:
`C = @degreeOneStruct X (groupOfStepOne hC hk e)`. -/
theorem eq_degreeOneStruct_groupOfStepOne {X : Type u} {C : CubeStructure X}
    (hC : IsGroupspace C) (hk : IsKStep 1 C) (e : X) :
    C = @degreeOneStruct X (groupOfStepOne hC hk e) :=
  (degreeOneStruct_groupOfStepOne_eq hC hk e).symm

/-- Changing the basepoint $e_1, e_2 \in X$ in `groupOfStepOne` yields isomorphic group structures
on $X$. -/
noncomputable def mulEquivGroupOfStepOne {X : Type u} {C : CubeStructure X}
    (hC : IsGroupspace C) (hk : IsKStep 1 C) (e₁ e₂ : X) :
    @MulEquiv X X (groupOfStepOne hC hk e₁).toMul (groupOfStepOne hC hk e₂).toMul := by
  let G₁ : Group X := groupOfStepOne hC hk e₁
  let G₂ : Group X := groupOfStepOne hC hk e₂
  have h12 : @degreeOneStruct X G₁ = @degreeOneStruct X G₂ :=
    (degreeOneStruct_groupOfStepOne_eq hC hk e₁).trans (eq_degreeOneStruct_groupOfStepOne hC hk e₂)
  let iso : GroupspaceIso (@degreeOneStruct X G₁) (@degreeOneStruct X G₂) :=
    h12 ▸ GroupspaceIso.refl (@degreeOneStruct X G₁)
  exact @mulEquivOfGroupspaceIsoDegreeOne X X G₁ G₂ iso

/-- Classification of $1$-step groupspaces: every $1$-step groupspace is isomorphic to
$\mathcal{D}_1(G)$ for some group $G$. -/
theorem exists_group_iso_degreeOneStruct {X : Type u} (C : CubeStructure X)
    (hC : IsGroupspace C) (hk : IsKStep 1 C) :
    ∃ (G : Type u) (_ : Group G), Nonempty (GroupspaceIso C (degreeOneStruct G)) := by
  obtain ⟨e⟩ := hC.nonempty
  refine ⟨X, groupOfStepOne hC hk e, ?_⟩
  rw [degreeOneStruct_groupOfStepOne_eq hC hk e]
  exact ⟨GroupspaceIso.refl C⟩

/-- Complete classification equivalence: a cube structure `C` on $X$ is a $1$-step groupspace if
and only if it is isomorphic to $\mathcal{D}_1(G)$ for some group $G$. -/
theorem isGroupspace_and_isKStep_one_iff_exists_group_iso {X : Type u}
    (C : CubeStructure X) :
    (IsGroupspace C ∧ IsKStep 1 C) ↔
      ∃ (G : Type u) (_ : Group G), Nonempty (GroupspaceIso C (degreeOneStruct G)) :=
  ⟨fun ⟨hC, hk⟩ ↦ exists_group_iso_degreeOneStruct C hC hk,
    fun ⟨G, instG, ⟨iso⟩⟩ ↦ ⟨iso.symm.isGroupspace (@isGroupspace_degreeOneStruct G instG),
      iso.symm.isKStep (@isKStep_one_degreeOneStruct G instG)⟩⟩

end Papers.arxiv_2407_07815
