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

public import Mathlib.Algebra.Group.Action.Pretransitive
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Topology.Compactness.Compact
public import Papers.arxiv_2407_07815.AffineCubes

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group

/-!
# Morphisms Between Discrete Cubes, Nilspaces, and Groupspaces

This module formalizes Sections 6 and 7 (together with the $k$-ergodicity predicate from the
opening of Section 13) of Balázs Szegedy, *A higher-order generalization of group theory*
(`arXiv:2407.07815v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2407_07815.cubeCoordProj`, `bitFlip`, `IsNilspaceCubeMorphism`,
  `cubeMorphismDep`, `IsGroupspaceCubeMorphism`: coordinate projections $p^n_i$, the bit-flip
  involution $x \mapsto 1 - x$, cube morphisms in $\mathcal{N}$ and $\mathcal{G}$, and
  $\gamma_\phi$.
* `Papers.arxiv_2407_07815.faceEmbed`, `simplicialEmbed`, `subcoordProj`, `prefixProj`,
  `zerosSuffixEmbed`, `onesSuffixEmbed`, `cubeReflect`, `cubeReflectVec`, `cubeReflectGroup`,
  `cubeReflectGroupEquiv`, `cubeSwap`: canonical cube morphisms, the reflection symmetry group
  $R_n \simeq (\mathbb{Z}/2\mathbb{Z})^n$ and its transitive action on $\{0,1\}^n$, and generation
  of $\mathcal{N}$ by coordinate permutations and $\mathcal{G}$.
* `Papers.arxiv_2407_07815.isNilspaceCubeMorphism_iff_extends_intAffine`,
  `isGroupspaceCubeMorphism_iff_extends_freeGroupAffine`: characterizations of $\mathcal{N}$ and
  $\mathcal{G}$ via affine morphisms $\mathbb{Z}^n \to \mathbb{Z}^m$ and $F_n \to F_m$.
* `Papers.arxiv_2407_07815.CubeStructure`, `IsCorner`, `IsGroupspace`, `IsNilspace`, `IsKStep`,
  `IsKErgodic`, `IsGroupspaceMorphism`, `GroupspaceIso`, `IsCompactGroupspace`: cube structures,
  nilspaces, groupspaces, $k$-step uniqueness, $k$-ergodicity, determination from $C^{k+1}(X)$,
  morphisms, isomorphisms, and compact groupspaces.

## Source correspondence

* Section 6, Definition 6.1 (`\label{cubmorph}`, lines 421–428): `cubeCoordProj`, `bitFlip`,
  `IsNilspaceCubeMorphism`, `cubeMorphismDep`, `IsGroupspaceCubeMorphism`,
  `exampleNilspaceNotGroupspace`, `exampleGroupspace`.
* Section 6, Lemma 6.2 (line 430): `isNilspaceCubeMorphism_id`, `IsNilspaceCubeMorphism.comp`,
  `isGroupspaceCubeMorphism_id`, `IsGroupspaceCubeMorphism.comp`, `isGroupspaceCubeMorphism_const`.
* Section 6, special morphisms and Lemma 6.3 (`\label{transim}`, lines 436–462): `faceEmbed`,
  `simplicialEmbed`, `subcoordProj`, `cubeReflect`, `cubeReflectGroup`, `cubeReflectGroupEquiv`,
  `cubeSwap`, `exists_perm_comp_isGroupspaceCubeMorphism_of_isNilspaceCubeMorphism`,
  `exists_cubeSwap_list_comp_isGroupspaceCubeMorphism_of_isNilspaceCubeMorphism`.
* Section 6, Proposition 6.4 (`\label{abhomeq}`, line 467):
  `isNilspaceCubeMorphism_iff_extends_intAffine`.
* Section 6, Proposition 6.5 (`\label{homeq}`, line 478):
  `isGroupspaceCubeMorphism_iff_extends_freeGroupAffine`.
* Section 7, Definitions 7.1–7.3 (lines 496–512) and Section 13, Definition 13.1 (line 809):
  `CubeStructure`, `IsCorner`, `IsGroupspace`, `IsNilspace`, `IsKStep`, `IsKErgodic`.
* Section 7, Lemmas 7.4–7.6 (`\label{down-det}`,
  lines 516–534): `IsGroupspace.mem_cubes_iff_comp_prefixProj`,
  `IsGroupspace.mem_cubes_iff_faces_and_onesSuffix`, `IsKStep.mono`,
  `eq_of_isGroupspace_isKStep_of_cubes_succ_eq`.
* Section 7, Definitions 7.7–7.8 (lines 536–542): `IsGroupspaceMorphism`, `GroupspaceIso`,
  `IsCompactGroupspace`.

## Formalization Notes

None.
-/

public section

open scoped Finset

namespace Papers.arxiv_2407_07815

private lemma finset_sum_apply {ι α β : Type*} [AddCommMonoid β] (s : Finset ι)
    (f : ι → α → β) (a : α) : (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a :=
  map_sum (Pi.evalAddMonoidHom (fun _ ↦ β) a) f s

/-! ### Section 6: Coordinate projections, bit flips, and cube morphism categories -/

/-- Projection $p^n_i : \{0,1\}^n \to \{0,1\}$ onto the $i$-th coordinate of the hypercube. -/
@[expose] def cubeCoordProj (n : ℕ) (i : Fin n) (v : Cube n) : Fin 2 := v i
theorem cubeCoordProj_def (n : ℕ) (i : Fin n) : cubeCoordProj n i = fun v ↦ v i := rfl
@[simp, grind =] theorem cubeCoordProj_apply (n : ℕ) (i : Fin n) (v : Cube n) :
    cubeCoordProj n i v = v i := rfl

/-- The bit-flip involution $x \mapsto 1 - x$ on $\{0,1\}$. -/
@[expose] def bitFlip (x : Fin 2) : Fin 2 := 1 - x
theorem bitFlip_def (x : Fin 2) : bitFlip x = 1 - x := rfl
@[simp, grind =] theorem bitFlip_zero : bitFlip 0 = 1 := rfl
@[simp, grind =] theorem bitFlip_one : bitFlip 1 = 0 := rfl
@[simp, grind =] theorem bitFlip_bitFlip (x : Fin 2) : bitFlip (bitFlip x) = x := by
  fin_cases x <;> rfl
theorem bitFlip_involutive : Function.Involutive bitFlip := bitFlip_bitFlip
@[simp, grind =] theorem bitFlip_comp_bitFlip : bitFlip ∘ bitFlip = id := funext bitFlip_bitFlip
theorem val_bitFlip (x : Fin 2) : (bitFlip x : ℕ) = 1 - (x : ℕ) := by fin_cases x <;> rfl
theorem intCast_val_bitFlip (x : Fin 2) : ((bitFlip x : ℕ) : ℤ) = 1 - ((x : ℕ) : ℤ) := by
  fin_cases x <;> rfl
theorem bitFlip_ne_self (x : Fin 2) : bitFlip x ≠ x := by fin_cases x <;> decide

private lemma cubeCoordProj_ne_const {n : ℕ} (j : Fin n) (c : Fin 2) :
    cubeCoordProj n j ≠ Function.const (Cube n) c := fun h ↦ by
  have h0 := congrFun h (cubeZero n); have h1 := congrFun h (cubeOne n)
  simp only [cubeCoordProj_apply, cubeZero_apply, cubeOne_apply, Function.const_apply] at h0 h1
  exact absurd (h0.trans h1.symm) (by decide)

private lemma bitFlip_comp_cubeCoordProj_ne_const {n : ℕ} (j : Fin n) (c : Fin 2) :
    bitFlip ∘ cubeCoordProj n j ≠ Function.const (Cube n) c := fun h ↦ by
  have h0 := congrFun h (cubeZero n); have h1 := congrFun h (cubeOne n)
  simp only [Function.comp_apply, cubeCoordProj_apply, cubeZero_apply, cubeOne_apply,
    bitFlip_zero, bitFlip_one, Function.const_apply] at h0 h1
  exact absurd (h0.trans h1.symm) (by decide)

private lemma eq_of_coord_dep {n : ℕ} {f : Cube n → Fin 2} {j₁ j₂ : Fin n}
    (h₁ : f = cubeCoordProj n j₁ ∨ f = bitFlip ∘ cubeCoordProj n j₁)
    (h₂ : f = cubeCoordProj n j₂ ∨ f = bitFlip ∘ cubeCoordProj n j₂) : j₁ = j₂ := by
  by_contra hne
  have hdiff : f (Pi.single j₁ 1) ≠ f (cubeZero n) := by rcases h₁ with rfl | rfl <;> simp
  have hsame : f (Pi.single j₁ 1) = f (cubeZero n) := by
    rcases h₂ with rfl | rfl <;> simp [Pi.single_eq_of_ne (Ne.symm hne)]
  exact hdiff hsame

/-- A map $\phi : \{0,1\}^n \to \{0,1\}^m$ is a nilspace cube morphism (morphism in $\mathcal{N}$)
if each coordinate $p^m_i \circ \phi$ is either constant or equal to $p^n_j$ or $1 - p^n_j$ for
some $j$. -/
@[expose] def IsNilspaceCubeMorphism {n m : ℕ} (ϕ : Cube n → Cube m) : Prop :=
  ∀ i : Fin m,
    (∃ c : Fin 2, cubeCoordProj m i ∘ ϕ = Function.const (Cube n) c) ∨
      (∃ j : Fin n,
        cubeCoordProj m i ∘ ϕ = cubeCoordProj n j ∨
          cubeCoordProj m i ∘ ϕ = bitFlip ∘ cubeCoordProj n j)
theorem isNilspaceCubeMorphism_def {n m : ℕ} (ϕ : Cube n → Cube m) :
    IsNilspaceCubeMorphism ϕ ↔
      ∀ i : Fin m,
        (∃ c : Fin 2, cubeCoordProj m i ∘ ϕ = Function.const (Cube n) c) ∨
          (∃ j : Fin n,
            cubeCoordProj m i ∘ ϕ = cubeCoordProj n j ∨
              cubeCoordProj m i ∘ ϕ = bitFlip ∘ cubeCoordProj n j) := Iff.rfl

private def coordDepPred {n m : ℕ} (ϕ : Cube n → Cube m) (i : Fin m) (j : Fin n) : Prop :=
  (∀ v : Cube n, ϕ v i = v j) ∨ (∀ v : Cube n, ϕ v i = bitFlip (v j))
private instance {n m : ℕ} (ϕ : Cube n → Cube m) (i : Fin m) :
    DecidablePred (coordDepPred ϕ i) := fun _ ↦ instDecidableOr
private lemma coordDepPred_iff {n m : ℕ} (ϕ : Cube n → Cube m) (i : Fin m) (j : Fin n) :
    coordDepPred ϕ i j ↔
      cubeCoordProj m i ∘ ϕ = cubeCoordProj n j ∨
        cubeCoordProj m i ∘ ϕ = bitFlip ∘ cubeCoordProj n j := by
  simp [coordDepPred, funext_iff]

/-- Dependency index $\gamma_\phi(i) \in \{0, 1, \dots, n\}$ of the $i$-th output coordinate of
$\phi : \{0,1\}^n \to \{0,1\}^m$: equal to $0$ unless $p^m_i \circ \phi$ equals $p^n_j$ or
$1 - p^n_j$, in which case it equals `j.val + 1`. -/
def cubeMorphismDep {n m : ℕ} (ϕ : Cube n → Cube m) (i : Fin m) : ℕ :=
  if h : ∃ j : Fin n, coordDepPred ϕ i j then (Fin.find (coordDepPred ϕ i) h).val + 1 else 0

/-- Upper bound $\gamma_\phi(i) \le n$ on the dependency index. -/
theorem cubeMorphismDep_le {n m : ℕ} (ϕ : Cube n → Cube m) (i : Fin m) :
    cubeMorphismDep ϕ i ≤ n := by
  unfold cubeMorphismDep; split_ifs with h
  · exact (Fin.find (coordDepPred ϕ i) h).is_lt
  · exact Nat.zero_le n

/-- A constant coordinate has dependency index $\gamma_\phi(i) = 0$. -/
theorem cubeMorphismDep_of_const {n m : ℕ} {ϕ : Cube n → Cube m} {i : Fin m} {c : Fin 2}
    (hc : cubeCoordProj m i ∘ ϕ = Function.const (Cube n) c) : cubeMorphismDep ϕ i = 0 := by
  unfold cubeMorphismDep; split_ifs with h
  · rcases h with ⟨j, hj⟩; rcases (coordDepPred_iff ϕ i j).mp hj with hp | hbp
    · exact absurd (hp.symm.trans hc) (cubeCoordProj_ne_const j c)
    · exact absurd (hbp.symm.trans hc) (bitFlip_comp_cubeCoordProj_ne_const j c)
  · rfl

/-- When $p^m_i \circ \phi = p^n_j$, the dependency index satisfies $\gamma_\phi(i) = j + 1$. -/
theorem cubeMorphismDep_of_eq_proj {n m : ℕ} {ϕ : Cube n → Cube m} {i : Fin m} {j : Fin n}
    (hj : cubeCoordProj m i ∘ ϕ = cubeCoordProj n j) : cubeMorphismDep ϕ i = j.val + 1 := by
  have hex : ∃ k : Fin n, coordDepPred ϕ i k := ⟨j, (coordDepPred_iff ϕ i j).mpr (Or.inl hj)⟩
  simp only [cubeMorphismDep, hex, ↓reduceDIte]
  rw [eq_of_coord_dep ((coordDepPred_iff ϕ i _).mp (Fin.find_spec hex)) (Or.inl hj)]

/-- When $p^m_i \circ \phi = 1 - p^n_j$, the dependency index satisfies $\gamma_\phi(i) = j + 1$.
-/
theorem cubeMorphismDep_of_eq_bitFlip_proj {n m : ℕ} {ϕ : Cube n → Cube m} {i : Fin m} {j : Fin n}
    (hj : cubeCoordProj m i ∘ ϕ = bitFlip ∘ cubeCoordProj n j) :
    cubeMorphismDep ϕ i = j.val + 1 := by
  have hex : ∃ k : Fin n, coordDepPred ϕ i k := ⟨j, (coordDepPred_iff ϕ i j).mpr (Or.inr hj)⟩
  simp only [cubeMorphismDep, hex, ↓reduceDIte]
  rw [eq_of_coord_dep ((coordDepPred_iff ϕ i _).mp (Fin.find_spec hex)) (Or.inr hj)]

/-- Characterization of $\gamma_\phi(i) = 0$ for $\phi \in \mathcal{N}$: coordinate $i$ is constant.
-/
theorem cubeMorphismDep_eq_zero_iff {n m : ℕ} {ϕ : Cube n → Cube m}
    (hϕ : IsNilspaceCubeMorphism ϕ) (i : Fin m) :
    cubeMorphismDep ϕ i = 0 ↔ ∃ c : Fin 2, cubeCoordProj m i ∘ ϕ = Function.const (Cube n) c := by
  refine ⟨fun h0 ↦ ?_, fun ⟨_, hc⟩ ↦ cubeMorphismDep_of_const hc⟩
  rcases hϕ i with hc | ⟨j, hj | hj⟩
  · exact hc
  · exact absurd (cubeMorphismDep_of_eq_proj hj) (by omega)
  · exact absurd (cubeMorphismDep_of_eq_bitFlip_proj hj) (by omega)

/-- Characterization of $\gamma_\phi(i) = j + 1$: $p^m_i \circ \phi$ equals $p^n_j$ or
$1 - p^n_j$. -/
theorem cubeMorphismDep_eq_succ_iff {n m : ℕ} {ϕ : Cube n → Cube m} (i : Fin m) (j : Fin n) :
    cubeMorphismDep ϕ i = j.val + 1 ↔
      cubeCoordProj m i ∘ ϕ = cubeCoordProj n j ∨
        cubeCoordProj m i ∘ ϕ = bitFlip ∘ cubeCoordProj n j := by
  constructor
  · intro h; unfold cubeMorphismDep at h; split_ifs at h with hex
    have hspec := (coordDepPred_iff ϕ i _).mp (Fin.find_spec (p := coordDepPred ϕ i) hex)
    rwa [Fin.ext (Nat.succ.inj h)] at hspec
  · rintro (hj | hj)
    · exact cubeMorphismDep_of_eq_proj hj
    · exact cubeMorphismDep_of_eq_bitFlip_proj hj

@[simp, grind =] theorem cubeMorphismDep_const (n : ℕ) {m : ℕ} (w : Cube m) (i : Fin m) :
    cubeMorphismDep (Function.const (Cube n) w) i = 0 := cubeMorphismDep_of_const (c := w i) rfl
@[simp, grind =] theorem cubeMorphismDep_id (n : ℕ) (i : Fin n) :
    cubeMorphismDep (id : Cube n → Cube n) i = i.val + 1 := cubeMorphismDep_of_eq_proj rfl

/-- A map $\phi : \{0,1\}^n \to \{0,1\}^m$ is a groupspace cube morphism (morphism in
$\mathcal{G}$) if it is in $\mathcal{N}$ and $\gamma_\phi$ is monotonic on its support. -/
@[expose] def IsGroupspaceCubeMorphism {n m : ℕ} (ϕ : Cube n → Cube m) : Prop :=
  IsNilspaceCubeMorphism ϕ ∧
    ∀ ⦃i j : Fin m⦄, i < j → cubeMorphismDep ϕ j = 0 ∨ cubeMorphismDep ϕ i ≤ cubeMorphismDep ϕ j
theorem isGroupspaceCubeMorphism_def {n m : ℕ} (ϕ : Cube n → Cube m) :
    IsGroupspaceCubeMorphism ϕ ↔
      IsNilspaceCubeMorphism ϕ ∧
        ∀ ⦃i j : Fin m⦄,
          i < j → cubeMorphismDep ϕ j = 0 ∨ cubeMorphismDep ϕ i ≤ cubeMorphismDep ϕ j := Iff.rfl
/-- Every morphism in $\mathcal{G}$ is also a morphism in $\mathcal{N}$. -/
theorem IsGroupspaceCubeMorphism.isNilspaceCubeMorphism {n m : ℕ} {ϕ : Cube n → Cube m}
    (h : IsGroupspaceCubeMorphism ϕ) : IsNilspaceCubeMorphism ϕ := h.1

/-! ### Benchmark examples and categorical closure -/

/-- Benchmark cube map $(x_1, x_2) \mapsto (0, x_1, x_2, 1, x_1)$ in $\mathcal{N} \setminus
\mathcal{G}$. -/
@[expose] def exampleNilspaceNotGroupspace (v : Cube 2) : Cube 5 := ![0, v 0, v 1, 1, v 0]

/-- `exampleNilspaceNotGroupspace` is a morphism in $\mathcal{N}$. -/
theorem isNilspaceCubeMorphism_exampleNilspaceNotGroupspace :
    IsNilspaceCubeMorphism exampleNilspaceNotGroupspace := fun i ↦ by
  fin_cases i <;> first | exact Or.inl ⟨0, rfl⟩ | exact Or.inl ⟨1, rfl⟩ |
    exact Or.inr ⟨0, Or.inl rfl⟩ | exact Or.inr ⟨1, Or.inl rfl⟩

/-- `exampleNilspaceNotGroupspace` is not a morphism in $\mathcal{G}$. -/
theorem not_isGroupspaceCubeMorphism_exampleNilspaceNotGroupspace :
    ¬ IsGroupspaceCubeMorphism exampleNilspaceNotGroupspace := fun h ↦ by
  have h2 := cubeMorphismDep_of_eq_proj (ϕ := exampleNilspaceNotGroupspace) (i := 2) (j := 1) rfl
  have h4 := cubeMorphismDep_of_eq_proj (ϕ := exampleNilspaceNotGroupspace) (i := 4) (j := 0) rfl
  have := h.2 (show (2 : Fin 5) < 4 by decide); omega

/-- Benchmark cube map $(x_1, x_2) \mapsto (0, x_1, x_1, 1, x_2)$ in $\mathcal{G}$. -/
@[expose] def exampleGroupspace (v : Cube 2) : Cube 5 := ![0, v 0, v 0, 1, v 1]

/-- `exampleGroupspace` is a morphism in $\mathcal{G}$. -/
theorem isGroupspaceCubeMorphism_exampleGroupspace :
    IsGroupspaceCubeMorphism exampleGroupspace := by
  refine ⟨fun i ↦ (by
    fin_cases i <;> first | exact Or.inl ⟨0, rfl⟩ | exact Or.inl ⟨1, rfl⟩ |
      exact Or.inr ⟨0, Or.inl rfl⟩ | exact Or.inr ⟨1, Or.inl rfl⟩), ?_⟩
  have h0 := cubeMorphismDep_of_const (ϕ := exampleGroupspace) (i := 0) (c := 0) rfl
  have h1 := cubeMorphismDep_of_eq_proj (ϕ := exampleGroupspace) (i := 1) (j := 0) rfl
  have h2 := cubeMorphismDep_of_eq_proj (ϕ := exampleGroupspace) (i := 2) (j := 0) rfl
  have h3 := cubeMorphismDep_of_const (ϕ := exampleGroupspace) (i := 3) (c := 1) rfl
  have h4 := cubeMorphismDep_of_eq_proj (ϕ := exampleGroupspace) (i := 4) (j := 1) rfl
  intro i j hij; fin_cases i <;> fin_cases j <;> simp_all

@[simp] theorem isNilspaceCubeMorphism_id (n : ℕ) : IsNilspaceCubeMorphism (id : Cube n → Cube n) :=
  fun i ↦ Or.inr ⟨i, Or.inl rfl⟩
@[simp] theorem isNilspaceCubeMorphism_const (n : ℕ) {m : ℕ} (w : Cube m) :
    IsNilspaceCubeMorphism (Function.const (Cube n) w) := fun i ↦ Or.inl ⟨w i, rfl⟩

/-- Morphisms in $\mathcal{N}$ are closed under composition. -/
theorem IsNilspaceCubeMorphism.comp {n m k : ℕ} {ϕ₂ : Cube m → Cube k} {ϕ₁ : Cube n → Cube m}
    (h₂ : IsNilspaceCubeMorphism ϕ₂) (h₁ : IsNilspaceCubeMorphism ϕ₁) :
    IsNilspaceCubeMorphism (ϕ₂ ∘ ϕ₁) := fun r ↦ by
  rcases h₂ r with ⟨c, hc⟩ | ⟨s, hs | hs⟩
  · exact Or.inl ⟨c, funext fun v ↦ congrFun hc (ϕ₁ v)⟩
  · rw [show cubeCoordProj k r ∘ (ϕ₂ ∘ ϕ₁) = cubeCoordProj m s ∘ ϕ₁ from
      funext fun v ↦ congrFun hs (ϕ₁ v)]; exact h₁ s
  · rw [show cubeCoordProj k r ∘ (ϕ₂ ∘ ϕ₁) = bitFlip ∘ (cubeCoordProj m s ∘ ϕ₁) from
      funext fun v ↦ congrFun hs (ϕ₁ v)]
    rcases h₁ s with ⟨c, hc⟩ | ⟨t, ht | ht⟩
    · exact Or.inl ⟨bitFlip c, by rw [hc]; rfl⟩
    · exact Or.inr ⟨t, Or.inr (by rw [ht])⟩
    · exact Or.inr ⟨t, Or.inl (funext fun v ↦ by simpa using congrArg bitFlip (congrFun ht v))⟩

private lemma cubeMorphismDep_comp_eq {n m k : ℕ} {ϕ₂ : Cube m → Cube k} {ϕ₁ : Cube n → Cube m}
    {r : Fin k} {s : Fin m}
    (hs : cubeCoordProj k r ∘ ϕ₂ = cubeCoordProj m s ∨
      cubeCoordProj k r ∘ ϕ₂ = bitFlip ∘ cubeCoordProj m s)
    (h₁ : IsNilspaceCubeMorphism ϕ₁) :
    cubeMorphismDep (ϕ₂ ∘ ϕ₁) r = cubeMorphismDep ϕ₁ s := by
  rcases hs with hs | hs
  · have hcomp : cubeCoordProj k r ∘ (ϕ₂ ∘ ϕ₁) = cubeCoordProj m s ∘ ϕ₁ :=
      funext fun v ↦ congrFun hs (ϕ₁ v)
    rcases h₁ s with ⟨c, hc⟩ | ⟨t, ht | ht⟩
    · rw [cubeMorphismDep_of_const (hcomp.trans hc), cubeMorphismDep_of_const hc]
    · rw [cubeMorphismDep_of_eq_proj (hcomp.trans ht), cubeMorphismDep_of_eq_proj ht]
    · rw [cubeMorphismDep_of_eq_bitFlip_proj (hcomp.trans ht),
        cubeMorphismDep_of_eq_bitFlip_proj ht]
  · have hcomp : cubeCoordProj k r ∘ (ϕ₂ ∘ ϕ₁) = bitFlip ∘ (cubeCoordProj m s ∘ ϕ₁) :=
      funext fun v ↦ congrFun hs (ϕ₁ v)
    rcases h₁ s with ⟨c, hc⟩ | ⟨t, ht | ht⟩
    · rw [cubeMorphismDep_of_const (c := bitFlip c) (by rw [hcomp, hc]; rfl),
        cubeMorphismDep_of_const hc]
    · rw [cubeMorphismDep_of_eq_bitFlip_proj (by rw [hcomp, ht]), cubeMorphismDep_of_eq_proj ht]
    · have ht' : cubeCoordProj k r ∘ (ϕ₂ ∘ ϕ₁) = cubeCoordProj n t :=
        funext fun v ↦ by simpa using (congrFun hcomp v).trans (congrArg bitFlip (congrFun ht v))
      rw [cubeMorphismDep_of_eq_proj ht', cubeMorphismDep_of_eq_bitFlip_proj ht]

@[simp] theorem isGroupspaceCubeMorphism_id (n : ℕ) :
    IsGroupspaceCubeMorphism (id : Cube n → Cube n) :=
  ⟨isNilspaceCubeMorphism_id n, fun i j hij ↦ Or.inr (by simp; omega)⟩
@[simp] theorem isGroupspaceCubeMorphism_const (n : ℕ) {m : ℕ} (w : Cube m) :
    IsGroupspaceCubeMorphism (Function.const (Cube n) w) :=
  ⟨isNilspaceCubeMorphism_const n w, fun _ _ _ ↦ Or.inl (by simp)⟩

/-- Morphisms in $\mathcal{G}$ are closed under composition. -/
theorem IsGroupspaceCubeMorphism.comp {n m k : ℕ} {ϕ₂ : Cube m → Cube k} {ϕ₁ : Cube n → Cube m}
    (h₂ : IsGroupspaceCubeMorphism ϕ₂) (h₁ : IsGroupspaceCubeMorphism ϕ₁) :
    IsGroupspaceCubeMorphism (ϕ₂ ∘ ϕ₁) := by
  refine ⟨h₂.1.comp h₁.1, fun r₁ r₂ hr ↦ ?_⟩
  rcases h₂.1 r₂ with ⟨c₂, hc₂⟩ | ⟨s₂, hs₂⟩
  · exact Or.inl (cubeMorphismDep_of_const (ϕ := ϕ₂ ∘ ϕ₁) (c := c₂)
      (funext fun v ↦ congrFun hc₂ (ϕ₁ v)))
  · rw [cubeMorphismDep_comp_eq hs₂ h₁.1]
    rcases h₂.1 r₁ with ⟨c₁, hc₁⟩ | ⟨s₁, hs₁⟩
    · rw [cubeMorphismDep_of_const (ϕ := ϕ₂ ∘ ϕ₁) (c := c₁) (funext fun v ↦ congrFun hc₁ (ϕ₁ v))]
      exact Or.inr (Nat.zero_le _)
    · rw [cubeMorphismDep_comp_eq hs₁ h₁.1]
      have hd₁ := (cubeMorphismDep_eq_succ_iff r₁ s₁).mpr hs₁
      have hd₂ := (cubeMorphismDep_eq_succ_iff r₂ s₂).mpr hs₂
      have hmono := h₂.2 hr; rw [hd₁, hd₂] at hmono
      have hsle : s₁ ≤ s₂ := by rcases hmono with hzero | hle <;> omega
      rcases lt_or_eq_of_le hsle with hslt | rfl
      · exact h₁.2 hslt
      · exact Or.inr le_rfl

/-! ### Special cube morphisms: faces, simplices, projections, reflections, and transpositions -/

/-- The face embedding $e^{n+1}_{i,j} : \{0,1\}^n \to \{0,1\}^{n+1}$ inserting bit $j$ at $i$. -/
@[expose] def faceEmbed {n : ℕ} (i : Fin (n + 1)) (j : Fin 2) (x : Cube n) : Cube (n + 1) :=
  i.insertNth j x
theorem faceEmbed_def {n : ℕ} (i : Fin (n + 1)) (j : Fin 2) (x : Cube n) :
    faceEmbed i j x = i.insertNth j x := rfl
@[simp, grind =] theorem faceEmbed_apply_self {n : ℕ} (i : Fin (n + 1)) (j : Fin 2) (x : Cube n) :
    faceEmbed i j x i = j := by simp [faceEmbed_def]
@[simp, grind =] theorem faceEmbed_apply_succAbove {n : ℕ} (i : Fin (n + 1)) (j : Fin 2)
    (x : Cube n) (k : Fin n) : faceEmbed i j x (i.succAbove k) = x k := by simp [faceEmbed_def]
/-- Every face embedding `faceEmbed i j` is injective. -/
theorem injective_faceEmbed {n : ℕ} (i : Fin (n + 1)) (j : Fin 2) :
    Function.Injective (faceEmbed i j) :=
  fun _ _ h ↦ funext fun k ↦ by simpa using congrFun h (i.succAbove k)

/-- Every face embedding $e^{n+1}_{i,j}$ is a morphism in $\mathcal{G}$. -/
theorem isGroupspaceCubeMorphism_faceEmbed {n : ℕ} (i : Fin (n + 1)) (j : Fin 2) :
    IsGroupspaceCubeMorphism (faceEmbed i j) := by
  have hproj : ∀ k : Fin n,
      cubeCoordProj (n + 1) (i.succAbove k) ∘ faceEmbed i j = cubeCoordProj n k :=
    fun _ ↦ funext fun _ ↦ by simp
  have hconst : cubeCoordProj (n + 1) i ∘ faceEmbed i j = Function.const (Cube n) j :=
    funext fun _ ↦ by simp
  refine ⟨fun r ↦ ?_, fun r₁ r₂ hr ↦ ?_⟩
  · by_cases hri : r = i; · subst hri; exact Or.inl ⟨j, hconst⟩
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hri; exact Or.inr ⟨k, Or.inl (hproj k)⟩
  · by_cases hr₂ : r₂ = i; · subst hr₂; exact Or.inl (cubeMorphismDep_of_const hconst)
    · obtain ⟨k₂, rfl⟩ := Fin.exists_succAbove_eq hr₂
      by_cases hr₁ : r₁ = i
      · subst hr₁; rw [cubeMorphismDep_of_const hconst]; exact Or.inr (Nat.zero_le _)
      · obtain ⟨k₁, rfl⟩ := Fin.exists_succAbove_eq hr₁
        rw [cubeMorphismDep_of_eq_proj (hproj k₁), cubeMorphismDep_of_eq_proj (hproj k₂)]
        have hk : k₁ < k₂ := (Fin.strictMono_succAbove i).lt_iff_lt.mp hr
        exact Or.inr (by omega)

/-- Lower faces avoid the all-ones vertex $1^{n+1}$. -/
theorem faceEmbed_zero_ne_cubeOne {n : ℕ} (i : Fin (n + 1)) (x : Cube n) :
    faceEmbed i 0 x ≠ cubeOne (n + 1) := fun h ↦ by have hi := congrFun h i; simp at hi

/-- Every vertex $v \in \{0,1\}^{n+1}_*$ lies in the image of $e^{n+1}_{i,0}$ for some $i$. -/
theorem exists_faceEmbed_zero_of_ne_cubeOne {n : ℕ} {v : Cube (n + 1)} (hv : v ≠ cubeOne (n + 1)) :
    ∃ (i : Fin (n + 1)) (x : Cube n), faceEmbed i 0 x = v := by
  obtain ⟨i, hi⟩ := ne_cubeOne_iff_exists_eq_zero.mp hv
  exact ⟨i, i.removeNth v, by rw [faceEmbed_def, ← hi]; exact i.insertNth_self_removeNth v⟩

/-- Simplicial embedding $s_v : \{0,1\}^{h(v)} \to \{0,1\}^n$ associated to $v \in \{0,1\}^n$. -/
@[expose] def simplicialEmbed {n : ℕ} (v : Cube n) (w : Cube (cubeHeight v)) : Cube n := fun i ↦
  if hi : i ∈ cubeSupport v then
    w (((cubeSupport v).orderIsoOfFin (cubeHeight_eq_card_cubeSupport v).symm).symm ⟨i, hi⟩)
  else 0
theorem simplicialEmbed_def {n : ℕ} (v : Cube n) (w : Cube (cubeHeight v)) (i : Fin n) :
    simplicialEmbed v w i =
      if hi : i ∈ cubeSupport v then
        w (((cubeSupport v).orderIsoOfFin (cubeHeight_eq_card_cubeSupport v).symm).symm ⟨i, hi⟩)
      else 0 := rfl
@[simp] theorem simplicialEmbed_apply_of_notMem {n : ℕ} {v : Cube n} (w : Cube (cubeHeight v))
    {i : Fin n} (hi : i ∉ cubeSupport v) : simplicialEmbed v w i = 0 := by
  simp [simplicialEmbed_def, hi]

@[simp] theorem simplicialEmbed_apply_orderEmbOfFin {n : ℕ} (v : Cube n) (w : Cube (cubeHeight v))
    (j : Fin (cubeHeight v)) :
    simplicialEmbed v w
        ((cubeSupport v).orderEmbOfFin (cubeHeight_eq_card_cubeSupport v).symm j) = w j := by
  let e := (cubeSupport v).orderIsoOfFin (cubeHeight_eq_card_cubeSupport v).symm
  have hcoe : (cubeSupport v).orderEmbOfFin (cubeHeight_eq_card_cubeSupport v).symm j =
      (e j : Fin n) := rfl
  have hmem : (e j : Fin n) ∈ cubeSupport v := (e j).2
  rw [hcoe]; simp only [simplicialEmbed_def, hmem, ↓reduceDIte]
  exact congrArg w (e.symm_apply_apply j)

/-- Every simplicial embedding $s_v$ is injective. -/
theorem injective_simplicialEmbed {n : ℕ} (v : Cube n) : Function.Injective (simplicialEmbed v) :=
  fun _ _ h ↦ funext fun j ↦ by
    simpa using
      congrFun h ((cubeSupport v).orderEmbOfFin (cubeHeight_eq_card_cubeSupport v).symm j)

/-- Every simplicial embedding $s_v$ is a morphism in $\mathcal{G}$. -/
theorem isGroupspaceCubeMorphism_simplicialEmbed {n : ℕ} (v : Cube n) :
    IsGroupspaceCubeMorphism (simplicialEmbed v) := by
  let e := (cubeSupport v).orderIsoOfFin (cubeHeight_eq_card_cubeSupport v).symm
  have hconst : ∀ ⦃i : Fin n⦄, i ∉ cubeSupport v →
      cubeCoordProj n i ∘ simplicialEmbed v = Function.const (Cube (cubeHeight v)) 0 :=
    fun _ hi ↦ funext fun _ ↦ by simp [hi]
  have hproj : ∀ (i : Fin n) (hi : i ∈ cubeSupport v),
      cubeCoordProj n i ∘ simplicialEmbed v = cubeCoordProj (cubeHeight v) (e.symm ⟨i, hi⟩) :=
    fun i hi ↦ funext fun _ ↦ by simp [simplicialEmbed_def, hi, e]
  refine ⟨fun i ↦ ?_, fun i₁ i₂ hlt ↦ ?_⟩
  · by_cases hi : i ∈ cubeSupport v; · exact Or.inr ⟨e.symm ⟨i, hi⟩, Or.inl (hproj i hi)⟩
    · exact Or.inl ⟨0, hconst hi⟩
  · by_cases hi₂ : i₂ ∈ cubeSupport v
    · by_cases hi₁ : i₁ ∈ cubeSupport v
      · rw [cubeMorphismDep_of_eq_proj (hproj i₁ hi₁), cubeMorphismDep_of_eq_proj (hproj i₂ hi₂)]
        have hlt' : e.symm ⟨i₁, hi₁⟩ < e.symm ⟨i₂, hi₂⟩ :=
          e.symm.strictMono (show (⟨i₁, hi₁⟩ : ↥(cubeSupport v)) < ⟨i₂, hi₂⟩ from hlt)
        exact Or.inr (by omega)
      · rw [cubeMorphismDep_of_const (hconst hi₁)]; exact Or.inr (Nat.zero_le _)
    · exact Or.inl (cubeMorphismDep_of_const (hconst hi₂))

@[simp, grind =] theorem simplicialEmbed_cubeZero {n : ℕ} (v : Cube n) :
    simplicialEmbed v (cubeZero (cubeHeight v)) = cubeZero n :=
  funext fun _ ↦ by simp [simplicialEmbed_def]
@[simp, grind =] theorem simplicialEmbed_cubeOne {n : ℕ} (v : Cube n) :
    simplicialEmbed v (cubeOne (cubeHeight v)) = v := funext fun i ↦ by
  by_cases hi : i ∈ cubeSupport v; · simp [simplicialEmbed_def, hi, mem_cubeSupport.mp hi]
  · simp [hi, notMem_cubeSupport.mp hi]

@[simp] theorem simplicialEmbed_cubeOne_cast (n : ℕ) (w : Cube n) :
    simplicialEmbed (cubeOne n) (w ∘ Fin.cast (cubeHeight_cubeOne n)) = w := by
  have hemb : ((cubeSupport (cubeOne n)).orderEmbOfFin
      (cubeHeight_eq_card_cubeSupport (cubeOne n)).symm : Fin (cubeHeight (cubeOne n)) → Fin n) =
      Fin.cast (cubeHeight_cubeOne n) :=
    (Finset.orderEmbOfFin_unique (cubeHeight_eq_card_cubeSupport (cubeOne n)).symm
      (fun _ ↦ by simp) (Fin.cast_strictMono (cubeHeight_cubeOne n))).symm
  funext i; let j : Fin (cubeHeight (cubeOne n)) := Fin.cast (cubeHeight_cubeOne n).symm i
  have hj : (cubeSupport (cubeOne n)).orderEmbOfFin
      (cubeHeight_eq_card_cubeSupport (cubeOne n)).symm j = i := by rw [hemb]; exact Fin.ext rfl
  have happ := simplicialEmbed_apply_orderEmbOfFin (cubeOne n)
    (w ∘ Fin.cast (cubeHeight_cubeOne n)) j
  rwa [hj, Function.comp_apply, show Fin.cast (cubeHeight_cubeOne n) j = i from Fin.ext rfl]
    at happ

/-- Simplicial embedding along $1^n$ is the identity on $\{0,1\}^n$ (up to $h(1^n) = n$). -/
theorem simplicialEmbed_cubeOne_eq_id (n : ℕ) :
    (fun w : Cube n ↦ simplicialEmbed (cubeOne n) (w ∘ Fin.cast (cubeHeight_cubeOne n))) = id :=
  funext (simplicialEmbed_cubeOne_cast n)

/-- Support of `simplicialEmbed v w` as the image of `cubeSupport w` in `cubeSupport v`. -/
theorem cubeSupport_simplicialEmbed {n : ℕ} (v : Cube n) (w : Cube (cubeHeight v)) :
    cubeSupport (simplicialEmbed v w) = (cubeSupport w).map
      ((cubeSupport v).orderEmbOfFin (cubeHeight_eq_card_cubeSupport v).symm).toEmbedding := by
  let emb := (cubeSupport v).orderEmbOfFin (cubeHeight_eq_card_cubeSupport v).symm
  let iso := (cubeSupport v).orderIsoOfFin (cubeHeight_eq_card_cubeSupport v).symm
  ext i; simp only [mem_cubeSupport, Finset.mem_map, RelEmbedding.coe_toEmbedding]
  refine ⟨fun h1 ↦ ?_, fun ⟨j, hj, hji⟩ ↦ hji ▸ by simpa [emb] using hj⟩
  by_cases hi : i ∈ cubeSupport v
  · exact ⟨iso.symm ⟨i, hi⟩, by simpa [simplicialEmbed_def, hi, iso] using h1,
      by change (iso (iso.symm ⟨i, hi⟩) : Fin n) = i; simp⟩
  · rw [simplicialEmbed_apply_of_notMem w hi] at h1; exact absurd h1 (by decide)

/-- The image of `simplicialEmbed v` has support contained in `cubeSupport v`. -/
theorem cubeSupport_simplicialEmbed_subset {n : ℕ} (v : Cube n) (w : Cube (cubeHeight v)) :
    cubeSupport (simplicialEmbed v w) ⊆ cubeSupport v := fun i hi ↦ by
  rw [cubeSupport_simplicialEmbed, Finset.mem_map] at hi
  rcases hi with ⟨j, _, rfl⟩; exact Finset.orderEmbOfFin_mem _ _ j

@[simp, grind =] theorem cubeHeight_simplicialEmbed {n : ℕ} (v : Cube n) (w : Cube (cubeHeight v)) :
    cubeHeight (simplicialEmbed v w) = cubeHeight w := by
  rw [cubeHeight_eq_card_cubeSupport, cubeSupport_simplicialEmbed, Finset.card_map,
    ← cubeHeight_eq_card_cubeSupport]

/-- Projection $p_T : \{0,1\}^n \to \{0,1\}^{|T|}$ onto an ordered subset $T \subseteq [n]$. -/
@[expose] def subcoordProj {n : ℕ} (T : Finset (Fin n)) (v : Cube n) : Cube #T :=
  fun i ↦ v (T.orderEmbOfFin rfl i)
theorem subcoordProj_def {n : ℕ} (T : Finset (Fin n)) :
    subcoordProj T = fun v i ↦ v (T.orderEmbOfFin rfl i) := rfl
@[simp, grind =] theorem subcoordProj_apply {n : ℕ} (T : Finset (Fin n)) (v : Cube n) (i : Fin #T) :
    subcoordProj T v i = v (T.orderEmbOfFin rfl i) := rfl

/-- Every coordinate-subset projection $p_T$ is a morphism in $\mathcal{G}$. -/
theorem isGroupspaceCubeMorphism_subcoordProj {n : ℕ} (T : Finset (Fin n)) :
    IsGroupspaceCubeMorphism (subcoordProj T) := by
  have hproj : ∀ k : Fin #T,
      cubeCoordProj #T k ∘ subcoordProj T = cubeCoordProj n (T.orderEmbOfFin rfl k) := fun _ ↦ rfl
  refine ⟨fun k ↦ Or.inr ⟨T.orderEmbOfFin rfl k, Or.inl (hproj k)⟩, fun k₁ k₂ hk ↦ ?_⟩
  rw [cubeMorphismDep_of_eq_proj (hproj k₁), cubeMorphismDep_of_eq_proj (hproj k₂)]
  have hlt := (T.orderEmbOfFin rfl).strictMono hk; exact Or.inr (by omega)

/-- Projecting away coordinate $i$ left-inverts every face embedding $e^{n+1}_{i,j}$. -/
@[simp] theorem subcoordProj_erase_comp_faceEmbed {n : ℕ} (i : Fin (n + 1)) (j : Fin 2)
    (x : Cube n) :
    subcoordProj (Finset.univ.erase i) (faceEmbed i j x) ∘
      Fin.cast (by simp : n = #(Finset.univ.erase i)) = x := by
  have hcard : #(Finset.univ.erase i) = n := by simp
  have hemb : (Finset.univ.erase i).orderEmbOfFin rfl ∘ Fin.cast hcard.symm = i.succAbove := by
    symm; rw [Finset.orderEmbOfFin_unique (s := Finset.univ.erase i) hcard
      (fun k ↦ Finset.mem_erase.mpr ⟨i.succAbove_ne k, Finset.mem_univ _⟩)
      (Fin.strictMono_succAbove i)]
    exact funext fun _ ↦ Finset.orderEmbOfFin_eq_orderEmbOfFin_iff.mpr rfl
  funext k; have hk := congrFun hemb k
  simp only [Function.comp_apply, subcoordProj_apply] at hk ⊢; rw [hk, faceEmbed_apply_succAbove]

/-- Prefix projection $\{0,1\}^k \to \{0,1\}^n$ ($n \le k$) retaining the first $n$ coordinates. -/
@[expose] def prefixProj {n k : ℕ} (h : n ≤ k) (v : Cube k) : Cube n := fun i ↦ v (Fin.castLE h i)
theorem prefixProj_def {n k : ℕ} (h : n ≤ k) : prefixProj h = fun v i ↦ v (Fin.castLE h i) := rfl
@[simp, grind =] theorem prefixProj_apply {n k : ℕ} (h : n ≤ k) (v : Cube k) (i : Fin n) :
    prefixProj h v i = v (Fin.castLE h i) := rfl

/-- Every prefix projection $\{0,1\}^k \to \{0,1\}^n$ ($n \le k$) is a morphism in $\mathcal{G}$.
-/
theorem isGroupspaceCubeMorphism_prefixProj {n k : ℕ} (h : n ≤ k) :
    IsGroupspaceCubeMorphism (prefixProj h) := by
  have hproj : ∀ i : Fin n,
      cubeCoordProj n i ∘ prefixProj h = cubeCoordProj k (Fin.castLE h i) := fun _ ↦ rfl
  refine ⟨fun i ↦ Or.inr ⟨Fin.castLE h i, Or.inl (hproj i)⟩, fun i₁ i₂ hlt ↦ ?_⟩
  rw [cubeMorphismDep_of_eq_proj (hproj i₁), cubeMorphismDep_of_eq_proj (hproj i₂)]
  exact Or.inr (by simpa using Nat.le_of_lt hlt)

/-- Suffix embedding $\{0,1\}^n \to \{0,1\}^k$ ($n \le k$) appending $k - n$ copies of bit `b`. -/
@[expose] def suffixConstEmbed {n k : ℕ} (h : n ≤ k) (b : Fin 2) (v : Cube n) : Cube k :=
  fun i ↦ Fin.addCases v (fun _ : Fin (k - n) ↦ b) (Fin.cast (Nat.add_sub_of_le h).symm i)

@[simp] theorem suffixConstEmbed_apply_lt {n k : ℕ} (h : n ≤ k) (b : Fin 2) (v : Cube n)
    {i : Fin k} (hi : i.val < n) : suffixConstEmbed h b v i = v ⟨i.val, hi⟩ := by
  have hcast : Fin.cast (Nat.add_sub_of_le h).symm i = Fin.castAdd (k - n) ⟨i.val, hi⟩ :=
    Fin.ext rfl
  unfold suffixConstEmbed; rw [hcast, Fin.addCases_left]

@[simp] theorem suffixConstEmbed_apply_ge {n k : ℕ} (h : n ≤ k) (b : Fin 2) (v : Cube n)
    {i : Fin k} (hi : ¬ i.val < n) : suffixConstEmbed h b v i = b := by
  have hlt : i.val - n < k - n := by omega
  have hcast : Fin.cast (Nat.add_sub_of_le h).symm i = Fin.natAdd n ⟨i.val - n, hlt⟩ := by
    ext; simp; omega
  unfold suffixConstEmbed; rw [hcast, Fin.addCases_right]

private lemma isGroupspaceCubeMorphism_suffixConstEmbed {n k : ℕ} (h : n ≤ k) (b : Fin 2) :
    IsGroupspaceCubeMorphism (suffixConstEmbed h b) := by
  have hlt_proj : ∀ (i : Fin k) (hi : i.val < n),
      cubeCoordProj k i ∘ suffixConstEmbed h b = cubeCoordProj n ⟨i.val, hi⟩ :=
    fun i hi ↦ funext fun v ↦ suffixConstEmbed_apply_lt h b v hi
  have hge_const : ∀ (i : Fin k), ¬ i.val < n →
      cubeCoordProj k i ∘ suffixConstEmbed h b = Function.const (Cube n) b :=
    fun i hi ↦ funext fun v ↦ suffixConstEmbed_apply_ge h b v hi
  refine ⟨fun i ↦ ?_, fun i₁ i₂ hlt ↦ ?_⟩
  · by_cases hi : i.val < n; · exact Or.inr ⟨⟨i.val, hi⟩, Or.inl (hlt_proj i hi)⟩
    · exact Or.inl ⟨b, hge_const i hi⟩
  · by_cases hi₂ : i₂.val < n
    · have hi₁ : i₁.val < n := lt_trans hlt hi₂
      rw [cubeMorphismDep_of_eq_proj (hlt_proj i₁ hi₁),
        cubeMorphismDep_of_eq_proj (hlt_proj i₂ hi₂)]
      exact Or.inr (by simp only; omega)
    · exact Or.inl (cubeMorphismDep_of_const (hge_const i₂ hi₂))

/-- Suffix-zero embedding $\{0,1\}^n \to \{0,1\}^k$ ($n \le k$) appending $k - n$ zeros. -/
@[expose] def zerosSuffixEmbed {n k : ℕ} (h : n ≤ k) : Cube n → Cube k := suffixConstEmbed h 0
/-- Every suffix-zero embedding is a morphism in $\mathcal{G}$. -/
theorem isGroupspaceCubeMorphism_zerosSuffixEmbed {n k : ℕ} (h : n ≤ k) :
    IsGroupspaceCubeMorphism (zerosSuffixEmbed h) := isGroupspaceCubeMorphism_suffixConstEmbed h 0
@[simp, grind =] theorem prefixProj_comp_zerosSuffixEmbed {n k : ℕ} (h : n ≤ k) :
    prefixProj h ∘ zerosSuffixEmbed h = id :=
  funext fun v ↦ funext fun i ↦ suffixConstEmbed_apply_lt h 0 v i.is_lt

/-- Suffix-one embedding $\{0,1\}^n \to \{0,1\}^k$ ($n \le k$) appending $k - n$ ones. -/
@[expose] def onesSuffixEmbed {n k : ℕ} (h : n ≤ k) : Cube n → Cube k := suffixConstEmbed h 1
/-- Every suffix-one embedding is a morphism in $\mathcal{G}$. -/
theorem isGroupspaceCubeMorphism_onesSuffixEmbed {n k : ℕ} (h : n ≤ k) :
    IsGroupspaceCubeMorphism (onesSuffixEmbed h) := isGroupspaceCubeMorphism_suffixConstEmbed h 1
@[simp, grind =] theorem prefixProj_comp_onesSuffixEmbed {n k : ℕ} (h : n ≤ k) :
    prefixProj h ∘ onesSuffixEmbed h = id :=
  funext fun v ↦ funext fun i ↦ suffixConstEmbed_apply_lt h 1 v i.is_lt
@[simp, grind =] theorem onesSuffixEmbed_cubeOne {n k : ℕ} (h : n ≤ k) :
    onesSuffixEmbed h (cubeOne n) = cubeOne k :=
  funext fun i ↦ by by_cases hi : i.val < n <;> simp [onesSuffixEmbed, hi]

/-- The suffix-one embedding sends punctured cubes into punctured cubes. -/
theorem onesSuffixEmbed_ne_cubeOne {n k : ℕ} (h : n ≤ k) {v : Cube n} (hv : v ≠ cubeOne n) :
    onesSuffixEmbed h v ≠ cubeOne k := by
  obtain ⟨i, hi⟩ := ne_cubeOne_iff_exists_eq_zero.mp hv
  refine ne_cubeOne_iff_exists_eq_zero.mpr ⟨Fin.castLE h i, ?_⟩
  rw [onesSuffixEmbed, suffixConstEmbed_apply_lt h 1 v (show (Fin.castLE h i).val < n from i.is_lt)]
  exact hi

/-- Single-coordinate reflection $r_i : \{0,1\}^n \to \{0,1\}^n$ flipping bit $i$. -/
@[expose] def cubeReflect {n : ℕ} (i : Fin n) (v : Cube n) : Cube n :=
  Function.update v i (bitFlip (v i))
theorem cubeReflect_def {n : ℕ} (i : Fin n) (v : Cube n) :
    cubeReflect i v = Function.update v i (bitFlip (v i)) := rfl
@[simp, grind =] theorem cubeReflect_apply_self {n : ℕ} (i : Fin n) (v : Cube n) :
    cubeReflect i v i = bitFlip (v i) := by simp [cubeReflect_def]
@[simp, grind =] theorem cubeReflect_apply_of_ne {n : ℕ} (i : Fin n) (v : Cube n) {j : Fin n}
    (hji : j ≠ i) : cubeReflect i v j = v j := by simp [cubeReflect_def, hji]
/-- Single-coordinate reflection $r_i$ is an involution on $\{0,1\}^n$. -/
theorem cubeReflect_involutive {n : ℕ} (i : Fin n) : Function.Involutive (cubeReflect i) :=
  fun _ ↦ funext fun j ↦ by by_cases hji : j = i <;> simp [hji]
@[simp, grind =] theorem cubeReflect_cubeReflect {n : ℕ} (i : Fin n) (v : Cube n) :
    cubeReflect i (cubeReflect i v) = v := cubeReflect_involutive i v

/-- Every reflection $r_i$ is a morphism in $\mathcal{G}$. -/
theorem isGroupspaceCubeMorphism_cubeReflect {n : ℕ} (i : Fin n) :
    IsGroupspaceCubeMorphism (cubeReflect i) := by
  have hself : cubeCoordProj n i ∘ cubeReflect i = bitFlip ∘ cubeCoordProj n i :=
    funext fun _ ↦ by simp
  have hne : ∀ ⦃j : Fin n⦄, j ≠ i → cubeCoordProj n j ∘ cubeReflect i = cubeCoordProj n j :=
    fun _ hji ↦ funext fun _ ↦ by simp [hji]
  have hdep : ∀ j : Fin n, cubeMorphismDep (cubeReflect i) j = j.val + 1 := fun j ↦ by
    by_cases hji : j = i; · subst hji; exact cubeMorphismDep_of_eq_bitFlip_proj hself
    · exact cubeMorphismDep_of_eq_proj (hne hji)
  refine ⟨fun j ↦ ?_, fun j₁ j₂ hlt ↦ ?_⟩
  · by_cases hji : j = i; · subst hji; exact Or.inr ⟨j, Or.inr hself⟩
    · exact Or.inr ⟨j, Or.inl (hne hji)⟩
  · rw [hdep j₁, hdep j₂]; exact Or.inr (by omega)

/-- Multi-coordinate reflection $\phi_w : \{0,1\}^n \to \{0,1\}^n$ flipping coordinates where
$w_i \ne 0$. -/
@[expose] def cubeReflectVec {n : ℕ} (w : Cube n) (v : Cube n) : Cube n :=
  fun i ↦ if w i = 0 then v i else bitFlip (v i)
theorem cubeReflectVec_def {n : ℕ} (w : Cube n) :
    cubeReflectVec w = fun v i ↦ if w i = 0 then v i else bitFlip (v i) := rfl
@[simp, grind =] theorem cubeReflectVec_apply {n : ℕ} (w v : Cube n) (i : Fin n) :
    cubeReflectVec w v i = if w i = 0 then v i else bitFlip (v i) := rfl

/-- Multi-coordinate reflection $\phi_w$ is an involution on $\{0,1\}^n$. -/
theorem cubeReflectVec_involutive {n : ℕ} (w : Cube n) :
    Function.Involutive (cubeReflectVec w) :=
  fun _ ↦ funext fun i ↦ by by_cases hw : w i = 0 <;> simp [hw]

@[simp, grind =] theorem cubeReflectVec_cubeZero_right {n : ℕ} (w : Cube n) :
    cubeReflectVec w (cubeZero n) = w :=
  funext fun i ↦ by rcases Fin.exists_fin_two.mp ⟨w i, rfl⟩ with hw | hw <;> simp [hw]

/-- Every multi-coordinate reflection $\phi_w$ is a morphism in $\mathcal{G}$. -/
theorem isGroupspaceCubeMorphism_cubeReflectVec {n : ℕ} (w : Cube n) :
    IsGroupspaceCubeMorphism (cubeReflectVec w) := by
  have h0 : ∀ ⦃i : Fin n⦄, w i = 0 → cubeCoordProj n i ∘ cubeReflectVec w = cubeCoordProj n i :=
    fun _ hw ↦ funext fun _ ↦ by simp [hw]
  have h1 : ∀ ⦃i : Fin n⦄, w i ≠ 0 →
      cubeCoordProj n i ∘ cubeReflectVec w = bitFlip ∘ cubeCoordProj n i :=
    fun _ hw ↦ funext fun _ ↦ by simp [hw]
  have hdep : ∀ i : Fin n, cubeMorphismDep (cubeReflectVec w) i = i.val + 1 := fun i ↦ by
    by_cases hw : w i = 0; · exact cubeMorphismDep_of_eq_proj (h0 hw)
    · exact cubeMorphismDep_of_eq_bitFlip_proj (h1 hw)
  refine ⟨fun i ↦ ?_, fun i₁ i₂ hlt ↦ ?_⟩
  · by_cases hw : w i = 0; · exact Or.inr ⟨i, Or.inl (h0 hw)⟩
    · exact Or.inr ⟨i, Or.inr (h1 hw)⟩
  · rw [hdep i₁, hdep i₂]; exact Or.inr (by omega)

/-! ### Symmetry of cubes (reflection group $R_n$) and transpositions -/

/-- Single-coordinate reflection $r_i$ as a permutation of $\{0,1\}^n$. -/
noncomputable def cubeReflectPerm {n : ℕ} (i : Fin n) : Equiv.Perm (Cube n) :=
  Equiv.ofBijective (cubeReflect i) (cubeReflect_involutive i).bijective
@[simp, grind =] theorem cubeReflectPerm_apply {n : ℕ} (i : Fin n) (v : Cube n) :
    cubeReflectPerm i v = cubeReflect i v := by simp [cubeReflectPerm]

/-- The reflection subgroup $R_n \le \mathrm{Perm}(\{0,1\}^n)$ generated by $\{r_i\}_{i=1}^n$. -/
noncomputable def cubeReflectGroup (n : ℕ) : Subgroup (Equiv.Perm (Cube n)) :=
  Subgroup.closure {cubeReflectPerm i | i : Fin n}
/-- Each generator reflection permutation belongs to $R_n$. -/
theorem cubeReflectPerm_mem_cubeReflectGroup {n : ℕ} (i : Fin n) :
    cubeReflectPerm i ∈ cubeReflectGroup n := Subgroup.subset_closure ⟨i, rfl⟩

private def zmodVecToPerm (n : ℕ) : Multiplicative (Fin n → ZMod 2) →* Equiv.Perm (Cube n) where
  toFun z :=
    { toFun := fun v i ↦ if z.toAdd i = 0 then v i else bitFlip (v i)
      invFun := fun v i ↦ if z.toAdd i = 0 then v i else bitFlip (v i)
      left_inv := fun v ↦ funext fun i ↦ by by_cases hz : z.toAdd i = 0 <;> simp [hz]
      right_inv := fun v ↦ funext fun i ↦ by by_cases hz : z.toAdd i = 0 <;> simp [hz] }
  map_one' := by ext v i; simp
  map_mul' z₁ z₂ := by
    ext v i; simp only [Equiv.Perm.mul_apply, Equiv.coe_fn_mk]
    have hadd : (z₁ * z₂).toAdd i = z₁.toAdd i + z₂.toAdd i := rfl; rw [hadd]
    generalize z₁.toAdd i = a; generalize z₂.toAdd i = b; generalize v i = c
    fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

private lemma zmodVecToPerm_injective (n : ℕ) : Function.Injective (zmodVecToPerm n) := by
  intro z₁ z₂ h; apply Multiplicative.toAdd.injective; funext i
  have hi := congrFun (congrArg (fun g : Equiv.Perm (Cube n) ↦ g (cubeZero n)) h) i
  simp only [zmodVecToPerm, MonoidHom.coe_mk, OneHom.coe_mk, Equiv.coe_fn_mk, cubeZero_apply,
    bitFlip_zero] at hi
  generalize z₁.toAdd i = a at hi; generalize z₂.toAdd i = b at hi
  fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hi (by decide)

private lemma zmodVecToPerm_single {n : ℕ} (i : Fin n) :
    zmodVecToPerm n (Multiplicative.ofAdd (Pi.single (M := fun _ ↦ ZMod 2) i 1)) =
      cubeReflectPerm i := by
  ext v j
  simp only [zmodVecToPerm, MonoidHom.coe_mk, OneHom.coe_mk, Equiv.coe_fn_mk, cubeReflectPerm_apply]
  by_cases hji : j = i; · subst hji; simp
  · simp [hji]

private lemma zmodVecToPerm_range_eq (n : ℕ) : (zmodVecToPerm n).range = cubeReflectGroup n := by
  apply le_antisymm
  · rintro _ ⟨z, rfl⟩
    let factors : Fin n → Multiplicative (Fin n → ZMod 2) := fun i ↦
      if z.toAdd i = 0 then 1 else Multiplicative.ofAdd (Pi.single (M := fun _ ↦ ZMod 2) i 1)
    have hz : z = orderedProd factors := by
      apply Multiplicative.toAdd.injective; rw [orderedProd_eq_prod, toAdd_prod]; funext j
      rw [finset_sum_apply, Fintype.sum_eq_single j]
      · by_cases h0 : z.toAdd j = 0; · simp [factors, h0]
        · simp only [factors, h0, ↓reduceIte, toAdd_ofAdd, Pi.single_eq_same]
          generalize z.toAdd j = a at h0 ⊢; fin_cases a <;> first | rfl | exact absurd rfl h0
      · intro i hij; simp only [factors]
        by_cases h0 : z.toAdd i = 0 <;> simp [h0, Pi.single_eq_of_ne (Ne.symm hij)]
    rw [hz, map_orderedProd, orderedProd_def]
    refine Subgroup.list_prod_mem _ fun g hg ↦ ?_
    rw [List.mem_ofFn] at hg; rcases hg with ⟨i, rfl⟩; dsimp only [factors]
    by_cases h0 : z.toAdd i = 0; · simp [h0]
    · simp only [h0, ↓reduceIte, zmodVecToPerm_single]; exact cubeReflectPerm_mem_cubeReflectGroup i
  · rw [cubeReflectGroup, Subgroup.closure_le]; rintro _ ⟨i, rfl⟩
    exact ⟨Multiplicative.ofAdd (Pi.single (M := fun _ ↦ ZMod 2) i 1), zmodVecToPerm_single i⟩

/-- Group isomorphism $R_n \simeq (\mathbb{Z}/2\mathbb{Z})^n$ between the reflection group of the
$n$-cube and the elementary abelian $2$-group of rank $n$. -/
noncomputable def cubeReflectGroupEquiv (n : ℕ) :
    cubeReflectGroup n ≃* Multiplicative (Fin n → ZMod 2) :=
  ((MonoidHom.ofInjective (zmodVecToPerm_injective n)).trans
    (MulEquiv.subgroupCongr (zmodVecToPerm_range_eq n))).symm

/-- Every element of the reflection group $R_n$ is a morphism in $\mathcal{G}$. -/
theorem isGroupspaceCubeMorphism_of_mem_cubeReflectGroup {n : ℕ} {g : Equiv.Perm (Cube n)}
    (hg : g ∈ cubeReflectGroup n) : IsGroupspaceCubeMorphism (g : Cube n → Cube n) := by
  rw [← zmodVecToPerm_range_eq n] at hg; rcases hg with ⟨z, rfl⟩
  let w : Cube n := fun i ↦ if z.toAdd i = 0 then 0 else 1
  have heq : (zmodVecToPerm n z : Cube n → Cube n) = cubeReflectVec w :=
    funext fun _ ↦ funext fun i ↦ by by_cases hz : z.toAdd i = 0 <;> simp [zmodVecToPerm, w, hz]
  exact heq ▸ isGroupspaceCubeMorphism_cubeReflectVec w

/-- Every element of the reflection group $R_n$ has order dividing $2$. -/
theorem mul_self_eq_one_of_mem_cubeReflectGroup {n : ℕ} {g : Equiv.Perm (Cube n)}
    (hg : g ∈ cubeReflectGroup n) : g * g = 1 := by
  rw [← zmodVecToPerm_range_eq n] at hg; rcases hg with ⟨z, rfl⟩; rw [← map_mul]
  have hz : z * z = 1 := by
    apply Multiplicative.toAdd.injective; funext i
    change z.toAdd i + z.toAdd i = 0; generalize z.toAdd i = a; fin_cases a <;> decide
  rw [hz, map_one]

/-- Explicit transitivity of $R_n$ on $\{0,1\}^n$: for any $v, w \in \{0,1\}^n$ there is
$\gamma \in R_n$ with $\gamma(v) = w$. -/
theorem exists_mem_cubeReflectGroup_apply_eq {n : ℕ} (v w : Cube n) :
    ∃ γ ∈ cubeReflectGroup n, γ v = w := by
  let z : Fin n → ZMod 2 := fun i ↦ if v i = w i then 0 else 1
  refine ⟨zmodVecToPerm n (Multiplicative.ofAdd z), ?_, ?_⟩
  · rw [← zmodVecToPerm_range_eq n]; exact ⟨Multiplicative.ofAdd z, rfl⟩
  · funext i
    simp only [zmodVecToPerm, MonoidHom.coe_mk, OneHom.coe_mk, Equiv.coe_fn_mk, toAdd_ofAdd, z]
    rcases Fin.exists_fin_two.mp ⟨v i, rfl⟩ with hv | hv <;>
      rcases Fin.exists_fin_two.mp ⟨w i, rfl⟩ with hw | hw <;> simp [hv, hw]

/-- The reflection group $R_n$ acts transitively on $\{0,1\}^n$. -/
instance instIsPretransitiveCubeReflectGroup (n : ℕ) :
    MulAction.IsPretransitive (cubeReflectGroup n) (Cube n) where
  exists_smul_eq v w :=
    let ⟨γ, hγ, hvw⟩ := exists_mem_cubeReflectGroup_apply_eq v w; ⟨⟨γ, hγ⟩, hvw⟩

/-- Coordinate transposition $t_{i,j} : \{0,1\}^n \to \{0,1\}^n$ swapping coordinates $i$ and
$j$. -/
@[expose] def cubeSwap {n : ℕ} (i j : Fin n) (v : Cube n) : Cube n := v ∘ Equiv.swap i j
theorem cubeSwap_def {n : ℕ} (i j : Fin n) (v : Cube n) :
    cubeSwap i j v = v ∘ Equiv.swap i j := rfl
@[simp, grind =] theorem cubeSwap_apply {n : ℕ} (i j : Fin n) (v : Cube n) (k : Fin n) :
    cubeSwap i j v k = v (Equiv.swap i j k) := rfl
/-- Every coordinate transposition $t_{i,j}$ is a morphism in $\mathcal{N}$. -/
theorem isNilspaceCubeMorphism_cubeSwap {n : ℕ} (i j : Fin n) :
    IsNilspaceCubeMorphism (cubeSwap i j) := fun k ↦ Or.inr ⟨Equiv.swap i j k, Or.inl rfl⟩

/-- For distinct coordinates $i \ne j$, the transposition $t_{i,j}$ is not in $\mathcal{G}$. -/
theorem not_isGroupspaceCubeMorphism_cubeSwap {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    ¬ IsGroupspaceCubeMorphism (cubeSwap i j) := fun h ↦ by
  have hproj : ∀ k : Fin n,
      cubeCoordProj n k ∘ cubeSwap i j = cubeCoordProj n (Equiv.swap i j k) := fun _ ↦ rfl
  have hi : cubeMorphismDep (cubeSwap i j) i = j.val + 1 := by
    simpa using cubeMorphismDep_of_eq_proj (hproj i)
  have hj : cubeMorphismDep (cubeSwap i j) j = i.val + 1 := by
    simpa using cubeMorphismDep_of_eq_proj (hproj j)
  rcases lt_or_gt_of_ne hij with hlt | hgt <;> [have := h.2 hlt; have := h.2 hgt] <;> omega

/-- Coordinate permutation on $\{0,1\}^m$ is a morphism in $\mathcal{N}$. -/
theorem isNilspaceCubeMorphism_comp_perm {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    IsNilspaceCubeMorphism (fun v : Cube m ↦ v ∘ σ) := fun k ↦ Or.inr ⟨σ k, Or.inl rfl⟩

/-- Every morphism $\phi$ in $\mathcal{N}$ factors as a coordinate permutation composed with a
morphism $\psi$ in $\mathcal{G}$. -/
theorem exists_perm_comp_isGroupspaceCubeMorphism_of_isNilspaceCubeMorphism {n m : ℕ}
    {ϕ : Cube n → Cube m} (hϕ : IsNilspaceCubeMorphism ϕ) :
    ∃ (σ : Equiv.Perm (Fin m)) (ψ : Cube n → Cube m),
      IsGroupspaceCubeMorphism ψ ∧ ϕ = (fun v : Cube m ↦ v ∘ σ) ∘ ψ := by
  let τ : Equiv.Perm (Fin m) := Tuple.sort (cubeMorphismDep ϕ)
  let ψ : Cube n → Cube m := fun v ↦ ϕ v ∘ τ
  have hdep : ∀ i : Fin m, cubeMorphismDep ψ i = cubeMorphismDep ϕ (τ i) := fun i ↦
    cubeMorphismDep_comp_eq (ϕ₂ := fun v : Cube m ↦ v ∘ τ) (ϕ₁ := ϕ) (s := τ i) (Or.inl rfl) hϕ
  have hmono := Tuple.monotone_sort (cubeMorphismDep ϕ)
  refine ⟨τ.symm, ψ, ⟨(isNilspaceCubeMorphism_comp_perm τ).comp hϕ, fun i j hij ↦ Or.inr ?_⟩,
    funext fun _ ↦ funext fun _ ↦ by simp [ψ]⟩
  rw [hdep i, hdep j]; exact hmono hij.le

/-- Coordinate transpositions $t_{i,j}$ together with morphisms in $\mathcal{G}$ generate all
morphisms in $\mathcal{N}$. -/
theorem exists_cubeSwap_list_comp_isGroupspaceCubeMorphism_of_isNilspaceCubeMorphism {n m : ℕ}
    {ϕ : Cube n → Cube m} (hϕ : IsNilspaceCubeMorphism ϕ) :
    ∃ (swaps : List (Fin m × Fin m)) (ψ : Cube n → Cube m),
      IsGroupspaceCubeMorphism ψ ∧
        ϕ = swaps.foldr (fun p acc ↦ cubeSwap p.1 p.2 ∘ acc) id ∘ ψ := by
  obtain ⟨σ, ψ, hψ, rfl⟩ := exists_perm_comp_isGroupspaceCubeMorphism_of_isNilspaceCubeMorphism hϕ
  clear hϕ
  suffices ∃ swaps : List (Fin m × Fin m),
      (fun v : Cube m ↦ v ∘ σ) = swaps.foldr (fun p acc ↦ cubeSwap p.1 p.2 ∘ acc) id from
    let ⟨swaps, hswaps⟩ := this; ⟨swaps, ψ, hψ, hswaps ▸ rfl⟩
  induction σ using Equiv.Perm.swap_induction_on' with
  | one => exact ⟨[], rfl⟩
  | mul_swap τ x y _ ih =>
    exact let ⟨swaps, hswaps⟩ := ih; ⟨(x, y) :: swaps, by rw [List.foldr_cons, ← hswaps]; rfl⟩

/-! ### Group-theoretic characterizations of $\mathcal{N}$ and $\mathcal{G}$ -/

/-- A cube map $\phi : \{0,1\}^n \to \{0,1\}^m$ is a morphism in $\mathcal{N}$ if and only if it
extends to an additive affine morphism $\mathbb{Z}^n \to \mathbb{Z}^m$. -/
theorem isNilspaceCubeMorphism_iff_extends_intAffine {n m : ℕ} (ϕ : Cube n → Cube m) :
    IsNilspaceCubeMorphism ϕ ↔
      ∃ f : (Fin n → ℤ) → (Fin m → ℤ),
        IsAddAffineGroupHom f ∧
          ∀ v : Cube n, f (fun i ↦ ((v i : ℕ) : ℤ)) = fun j ↦ ((ϕ v j : ℕ) : ℤ) := by
  constructor
  · intro hϕ
    have hcoord : ∀ r : Fin m, ∃ (b : ℤ) (L : (Fin n → ℤ) →+ ℤ),
        ∀ v : Cube n, b + L (fun i ↦ ((v i : ℕ) : ℤ)) = ((ϕ v r : ℕ) : ℤ) := fun r ↦ by
      rcases hϕ r with ⟨c, hc⟩ | ⟨j, hj | hj⟩
      · exact ⟨((c : ℕ) : ℤ), 0, fun v ↦ by have hv : ϕ v r = c := congrFun hc v; simp [hv]⟩
      · exact ⟨0, Pi.evalAddMonoidHom (fun _ : Fin n ↦ ℤ) j,
          fun v ↦ by have hv : ϕ v r = v j := congrFun hj v; simp [hv]⟩
      · refine ⟨1, -(Pi.evalAddMonoidHom (fun _ : Fin n ↦ ℤ) j), fun v ↦ ?_⟩
        have hv : ϕ v r = bitFlip (v j) := congrFun hj v
        rw [hv, intCast_val_bitFlip]; simp [sub_eq_add_neg]
    choose b L hL using hcoord
    let M : (Fin n → ℤ) →+ (Fin m → ℤ) :=
      { toFun := fun x r ↦ L r x, map_zero' := funext fun r ↦ map_zero (L r),
        map_add' := fun x y ↦ funext fun r ↦ map_add (L r) x y }
    exact ⟨fun x ↦ b + M x, isAddAffineGroupHom_iff_left.mpr ⟨b, M, fun _ ↦ rfl⟩,
      fun v ↦ funext fun r ↦ hL r v⟩
  · rintro ⟨f, hf, hfeq⟩ r
    obtain ⟨b, M, hfb⟩ := isAddAffineGroupHom_iff_left.mp hf
    let b₀ : ℤ := b r; let a : Fin n → ℤ := fun i ↦ M (Pi.single (M := fun _ ↦ ℤ) i 1) r
    have heval : ∀ v : Cube n,
        ((ϕ v r : ℕ) : ℤ) = b₀ + ∑ i : Fin n, ((v i : ℕ) : ℤ) * a i := fun v ↦ by
      have hv_decomp : (fun i : Fin n ↦ ((v i : ℕ) : ℤ)) =
          ∑ i : Fin n, ((v i : ℕ) : ℤ) • Pi.single (M := fun _ ↦ ℤ) i 1 := by
        funext k; rw [finset_sum_apply, Fintype.sum_eq_single k]; · simp
        · intro i hik; simp [Pi.single_eq_of_ne (Ne.symm hik)]
      have hvr := congrFun (hfeq v) r; rw [hfb] at hvr; rw [← hvr]
      change b r + (M (fun i ↦ ((v i : ℕ) : ℤ))) r = _
      rw [hv_decomp, map_sum, finset_sum_apply]; simp [b₀, a]
    have hbound : ∀ v : Cube n, 0 ≤ ((ϕ v r : ℕ) : ℤ) ∧ ((ϕ v r : ℕ) : ℤ) ≤ 1 :=
      fun v ↦ by have := (ϕ v r).is_lt; omega
    have hb₀_bound : 0 ≤ b₀ ∧ b₀ ≤ 1 := by
      have h0 := heval (cubeZero n); have := hbound (cubeZero n)
      simp only [cubeZero_apply, Fin.val_zero, CharP.cast_eq_zero, zero_mul,
        Finset.sum_const_zero, add_zero] at h0; omega
    have hai_bound : ∀ i : Fin n, 0 ≤ b₀ + a i ∧ b₀ + a i ≤ 1 := fun i ↦ by
      let ei : Cube n := Pi.single (M := fun _ ↦ Fin 2) i 1
      have hi := heval ei; have := hbound ei
      have hsum : (∑ k : Fin n, ((ei k : ℕ) : ℤ) * a k) = a i := by
        rw [Fintype.sum_eq_single i]; · simp [ei]
        · intro k hki; simp [ei, Pi.single_eq_of_ne hki]
      rw [hsum] at hi; omega
    have hsub : ∀ i k : Fin n, i ≠ k → a i ≠ 0 → a k = 0 := fun i k hik hai ↦ by
      by_contra hak
      let vik : Cube n := fun t ↦ if t = i ∨ t = k then 1 else 0
      have hvik := heval vik; have := hbound vik
      have hpair : (Finset.univ : Finset (Fin n)).filter (fun t ↦ t = i ∨ t = k) = {i, k} := by
        ext t; simp
      have hsum : (∑ t : Fin n, ((vik t : ℕ) : ℤ) * a t) = a i + a k := by
        rw [← Finset.sum_pair hik, ← hpair, Finset.sum_filter]
        exact Finset.sum_congr rfl fun t _ ↦ by by_cases htik : t = i ∨ t = k <;> simp [vik, htik]
      rw [hsum] at hvik; have := hai_bound i; have := hai_bound k; omega
    by_cases hex : ∃ j : Fin n, a j ≠ 0
    · obtain ⟨j, haj⟩ := hex
      have heval_j : ∀ v : Cube n, ((ϕ v r : ℕ) : ℤ) = b₀ + ((v j : ℕ) : ℤ) * a j := fun v ↦ by
        rw [heval v, Fintype.sum_eq_single j]
        exact fun i hij ↦ by rw [hsub j i hij.symm haj, mul_zero]
      have := hai_bound j
      rcases (by omega : (b₀ = 0 ∧ a j = 1) ∨ (b₀ = 1 ∧ a j = -1)) with ⟨hb0, haj1⟩ | ⟨hb1, hajm1⟩
      · exact Or.inr ⟨j, Or.inl (funext fun v ↦ Fin.ext (Int.ofNat.inj (by
          have hv := heval_j v; simpa [hb0, haj1] using hv)))⟩
      · refine Or.inr ⟨j, Or.inr (funext fun v ↦ Fin.ext (Nat.cast_injective (R := ℤ) ?_))⟩
        have hv := heval_j v; rw [hb1, hajm1] at hv
        simp only [Function.comp_apply, cubeCoordProj_apply]; rw [intCast_val_bitFlip]; omega
    · push Not at hex
      refine Or.inl ⟨ϕ (cubeZero n) r, funext fun v ↦ ?_⟩
      have hv := heval v; have h0 := heval (cubeZero n)
      simp only [hex, mul_zero, Finset.sum_const_zero, add_zero] at hv h0
      exact Fin.ext (Int.ofNat.inj (hv.trans h0.symm))

private lemma orderedProd_ite_two_of_lt {m : ℕ} {G : Type*} [Monoid G] {i j : Fin m}
    (hij : i < j) (x y : G) :
    orderedProd (fun k : Fin m ↦ if k = i then x else if k = j then y else 1) = x * y := by
  induction m with
  | zero => exact i.elim0
  | succ m ih =>
    rw [orderedProd_succ]
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
    · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
      · exact absurd hij (lt_irrefl 0)
      · simp only [↓reduceIte]; congr 1
        have htail : (fun k : Fin m ↦
            if k.succ = (0 : Fin (m + 1)) then x else if k.succ = j'.succ then y else 1) =
            fun k : Fin m ↦ if k = j' then y else 1 := funext fun _ ↦ by simp [Fin.succ_ne_zero]
        rw [htail, orderedProd_ite_eq]
    · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
      · exact absurd hij (not_lt.mpr (Fin.zero_le _))
      · simp only [eq_false (Fin.succ_ne_zero i').symm, eq_false (Fin.succ_ne_zero j').symm,
          ↓reduceIte, one_mul, Fin.succ_inj]
        exact ih (Fin.succ_lt_succ_iff.mp hij)

private lemma orderedProd_pad_ones {n₁ n₂ : ℕ} {G : Type*} [Monoid G] (h : n₁ ≤ n₂)
    (g : Fin n₁ → G) :
    orderedProd (fun i : Fin n₂ ↦ if hi : i.val < n₁ then g ⟨i.val, hi⟩ else 1) =
      orderedProd g := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h; rw [orderedProd_add]
  have hhead : (fun i : Fin n₁ ↦
      if hi : (Fin.castAdd d i).val < n₁ then g ⟨(Fin.castAdd d i).val, hi⟩ else 1) = g :=
    funext fun i ↦ by simp [i.is_lt]
  have htail : (fun j : Fin d ↦
      if hi : (Fin.natAdd n₁ j).val < n₁ then g ⟨(Fin.natAdd n₁ j).val, hi⟩ else 1) =
      fun _ ↦ 1 := funext fun _ ↦ by simp
  rw [hhead, htail, orderedProd_const_one, mul_one]

private lemma exists_block_generalCube_of_isGroupspaceCubeMorphism {n m : ℕ}
    {ϕ : Cube n → Cube m} (hϕ : IsGroupspaceCubeMorphism ϕ) :
    ∀ {B : ℕ}, 0 < B → ∀ (hBn : B ≤ n),
      (∀ r : Fin m, cubeMorphismDep ϕ r ≤ B) →
      ∃ a : Fin B → Fin 2 → FreeGroup (Fin m),
        ∀ v : Cube n,
          orderedProd (fun r : Fin m ↦ (FreeGroup.of r) ^ (ϕ v r : ℕ)) =
            orderedProd (fun i : Fin B ↦ a i (v ⟨i.val, lt_of_lt_of_le i.is_lt hBn⟩)) := by
  induction m with
  | zero => exact fun _ _ _ ↦ ⟨fun _ _ ↦ 1, fun _ ↦ by simp⟩
  | succ m ih =>
    intro B hB_pos hBn hbound
    let ϕ' : Cube n → Cube m := prefixProj (Nat.le_succ m) ∘ ϕ
    have hϕ' := (isGroupspaceCubeMorphism_prefixProj (Nat.le_succ m)).comp hϕ
    have hdep_eq : ∀ r : Fin m, cubeMorphismDep ϕ' r = cubeMorphismDep ϕ r.castSucc := fun r ↦
      cubeMorphismDep_comp_eq (Or.inl rfl) hϕ.1
    let emb : FreeGroup (Fin m) →* FreeGroup (Fin (m + 1)) :=
      FreeGroup.lift (fun r : Fin m ↦ FreeGroup.of r.castSucc)
    have hhead : ∀ v : Cube n,
        orderedProd (fun r : Fin m ↦ (FreeGroup.of r.castSucc) ^ (ϕ v r.castSucc : ℕ)) =
          emb (orderedProd (fun r : Fin m ↦ (FreeGroup.of r) ^ (ϕ' v r : ℕ))) := fun v ↦ by
      rw [map_orderedProd]; congr 1; funext r; simp [emb, ϕ']; rfl
    rcases hϕ.1 (Fin.last m) with ⟨c, hc⟩ | ⟨j, hj⟩
    · obtain ⟨a', ha'⟩ := ih hϕ' hB_pos hBn (fun r ↦ (hdep_eq r).trans_le (hbound r.castSucc))
      obtain ⟨B', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hB_pos.ne'
      let x : FreeGroup (Fin (m + 1)) := (FreeGroup.of (Fin.last m)) ^ (c : ℕ)
      refine ⟨Fin.snoc (fun i : Fin B' ↦ fun b ↦ emb (a' i.castSucc b))
          (fun b ↦ emb (a' (Fin.last B') b) * x), fun v ↦ ?_⟩
      have hlast : (FreeGroup.of (Fin.last m)) ^ (ϕ v (Fin.last m) : ℕ) = x := by
        have hv : ϕ v (Fin.last m) = c := congrFun hc v; simp [x, hv]
      rw [orderedProd_castSucc, hhead v, ha' v, map_orderedProd, hlast,
        orderedProd_castSucc, orderedProd_castSucc]; simp [mul_assoc]
    · have hd_last := (cubeMorphismDep_eq_succ_iff (Fin.last m) j).mpr hj
      have hjB : j.val + 1 ≤ B := hd_last ▸ hbound (Fin.last m)
      have hprev_bound : ∀ r : Fin m, cubeMorphismDep ϕ' r ≤ j.val + 1 := fun r ↦ by
        rw [hdep_eq r]; have hmono := hϕ.2 (Fin.castSucc_lt_last r)
        rw [hd_last] at hmono; rcases hmono with h0 | hle <;> omega
      obtain ⟨a', ha'⟩ := ih hϕ' (Nat.succ_pos j.val) j.is_lt hprev_bound
      have hlast_ex : ∃ lf : Fin 2 → FreeGroup (Fin (m + 1)),
          ∀ v : Cube n, (FreeGroup.of (Fin.last m)) ^ (ϕ v (Fin.last m) : ℕ) = lf (v j) := by
        rcases hj with hj1 | hj2
        · exact ⟨fun b ↦ (FreeGroup.of (Fin.last m)) ^ (b : ℕ),
            fun v ↦ by have hv : ϕ v (Fin.last m) = v j := congrFun hj1 v; rw [hv]⟩
        · exact ⟨fun b ↦ (FreeGroup.of (Fin.last m)) ^ (bitFlip b : ℕ),
            fun v ↦ by have hv : ϕ v (Fin.last m) = bitFlip (v j) := congrFun hj2 v; rw [hv]⟩
      obtain ⟨lastFactor, hlast_eval⟩ := hlast_ex
      let a'' : Fin (j.val + 1) → Fin 2 → FreeGroup (Fin (m + 1)) :=
        Fin.snoc (fun i : Fin j.val ↦ fun b ↦ emb (a' i.castSucc b))
          (fun b ↦ emb (a' (Fin.last j.val) b) * lastFactor b)
      refine ⟨fun i b ↦ if hi : i.val < j.val + 1 then a'' ⟨i.val, hi⟩ b else 1, fun v ↦ ?_⟩
      have hpad := orderedProd_pad_ones hjB
        (fun k : Fin (j.val + 1) ↦ a'' k (v ⟨k.val, lt_of_lt_of_le k.is_lt j.is_lt⟩))
      have hpad_congr :
          (fun i : Fin B ↦ if hi : i.val < j.val + 1 then
              a'' ⟨i.val, hi⟩ (v ⟨i.val, lt_of_lt_of_le i.is_lt hBn⟩) else 1) =
          (fun i : Fin B ↦ if hi : i.val < j.val + 1 then
              a'' ⟨i.val, hi⟩ (v ⟨(⟨i.val, hi⟩ : Fin (j.val + 1)).val,
                lt_of_lt_of_le (⟨i.val, hi⟩ : Fin (j.val + 1)).is_lt j.is_lt⟩) else 1) :=
        funext fun i ↦ by by_cases hi : i.val < j.val + 1 <;> simp [hi]
      dsimp only
      rw [hpad_congr, hpad, orderedProd_castSucc, hhead v, ha' v, map_orderedProd, hlast_eval v,
        orderedProd_castSucc, orderedProd_castSucc]; simp [a'', mul_assoc]

private lemma permFinThree_comm_ne_one (t₁ t₂ : Fin 2 → Fin 2)
    (ht₁ : t₁ = id ∨ t₁ = bitFlip) (ht₂ : t₂ = id ∨ t₂ = bitFlip) :
    let σ₁ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    let σ₂ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
    (σ₁ ^ (t₁ 0 : ℕ) * σ₂ ^ (t₂ 0 : ℕ)) * (σ₁ ^ (t₁ 0 : ℕ) * σ₂ ^ (t₂ 1 : ℕ))⁻¹ *
      (σ₁ ^ (t₁ 1 : ℕ) * σ₂ ^ (t₂ 1 : ℕ)) * (σ₁ ^ (t₁ 1 : ℕ) * σ₂ ^ (t₂ 0 : ℕ))⁻¹ ≠ 1 := by
  rcases ht₁ with rfl | rfl <;> rcases ht₂ with rfl | rfl <;> decide

/-- A cube map $\phi : \{0,1\}^n \to \{0,1\}^m$ is a morphism in $\mathcal{G}$ if and only if the
induced map $\tau_n(v) \mapsto \tau_m(\phi(v))$ on fundamental cubes extends to an affine group
morphism $F_n \to F_m$. -/
theorem isGroupspaceCubeMorphism_iff_extends_freeGroupAffine {n m : ℕ} (ϕ : Cube n → Cube m) :
    IsGroupspaceCubeMorphism ϕ ↔
      ∃ f : FreeGroup (Fin n) → FreeGroup (Fin m),
        IsAffineGroupHom f ∧
          ∀ v : Cube n, f (fundamentalCube n v) = fundamentalCube m (ϕ v) := by
  constructor
  · intro hϕ
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨fun _ ↦ fundamentalCube m (ϕ (cubeZero 0)), isAffineGroupHom_const _,
        fun v ↦ by rw [Subsingleton.elim v (cubeZero 0)]⟩
    · obtain ⟨a, ha⟩ := exists_block_generalCube_of_isGroupspaceCubeMorphism hϕ hn le_rfl
        (fun r ↦ cubeMorphismDep_le ϕ r)
      have hgen : IsGeneralCube n (fundamentalCube m ∘ ϕ) :=
        ⟨a, funext fun v ↦ by simpa [fundamentalCube_def, generalCubeEval_def] using ha v⟩
      obtain ⟨f, hf, hfeq⟩ := isSimpleCube_iff_comp_fundamentalCube.mp hgen.isSimpleCube
      exact ⟨f, hf, fun v ↦ (congrFun hfeq v).symm⟩
  · rintro ⟨f, hf, hfeq⟩
    obtain ⟨c, r, hfr⟩ := isAffineGroupHom_iff_left.mp hf
    let πₘ : FreeGroup (Fin m) →* Multiplicative (Fin m → ℤ) :=
      FreeGroup.lift (fun j : Fin m ↦ Multiplicative.ofAdd (Pi.single (M := fun _ ↦ ℤ) j 1))
    have hπ_fund : ∀ w : Cube m,
        (πₘ (fundamentalCube m w)).toAdd = fun j : Fin m ↦ ((w j : ℕ) : ℤ) := fun w ↦ by
      rw [fundamentalCube_def, map_orderedProd, orderedProd_eq_prod, toAdd_prod]; funext k
      rw [finset_sum_apply, Fintype.sum_eq_single k]; · simp [πₘ, ← ofAdd_nsmul]
      · intro j hjk; simp [πₘ, ← ofAdd_nsmul, Pi.single_eq_of_ne (Ne.symm hjk)]
    let M : (Fin n → ℤ) →+ (Fin m → ℤ) :=
      { toFun := fun x ↦ ∑ i : Fin n, x i • (πₘ (r (FreeGroup.of i))).toAdd
        map_zero' := by simp
        map_add' := fun x y ↦ by simp [add_smul, Finset.sum_add_distrib] }
    have hr_fund : ∀ v : Cube n,
        (πₘ (r (fundamentalCube n v))).toAdd = M (fun i : Fin n ↦ ((v i : ℕ) : ℤ)) := fun v ↦ by
      rw [fundamentalCube_def, map_orderedProd, map_orderedProd, orderedProd_eq_prod, toAdd_prod]
      simp [M, ← natCast_zsmul]
    have hN : IsNilspaceCubeMorphism ϕ := by
      refine (isNilspaceCubeMorphism_iff_extends_intAffine ϕ).mpr
        ⟨fun x ↦ (πₘ c).toAdd + M x,
          isAddAffineGroupHom_iff_left.mpr ⟨(πₘ c).toAdd, M, fun _ ↦ rfl⟩, fun v ↦ ?_⟩
      dsimp only; rw [← hr_fund v, ← toAdd_mul, ← map_mul, ← hfr (fundamentalCube n v), hfeq v,
        hπ_fund]
    refine ⟨hN, fun i j hij ↦ ?_⟩
    by_contra! hbad; obtain ⟨hj_ne, hij_gt⟩ := hbad
    have hi_ne : cubeMorphismDep ϕ i ≠ 0 := by omega
    rcases hN j with ⟨cj, hcj⟩ | ⟨a, ha⟩
    · exact hj_ne (cubeMorphismDep_of_const hcj)
    rcases hN i with ⟨ci, hci⟩ | ⟨b, hb⟩
    · exact hi_ne (cubeMorphismDep_of_const hci)
    have hda := (cubeMorphismDep_eq_succ_iff j a).mpr ha
    have hdb := (cubeMorphismDep_eq_succ_iff i b).mpr hb
    have hab : a < b := by omega
    let σ₁ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    let σ₂ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
    let q : FreeGroup (Fin m) →* Equiv.Perm (Fin 3) :=
      FreeGroup.lift (fun k : Fin m ↦ if k = i then σ₁ else if k = j then σ₂ else 1)
    have hq_fund : ∀ w : Cube m, q (fundamentalCube m w) = σ₁ ^ (w i : ℕ) * σ₂ ^ (w j : ℕ) :=
      fun w ↦ by
        rw [fundamentalCube_def, map_orderedProd]
        have hterm : (fun k : Fin m ↦ q ((FreeGroup.of k) ^ (w k : ℕ))) =
            fun k ↦ if k = i then σ₁ ^ (w i : ℕ) else if k = j then σ₂ ^ (w j : ℕ) else 1 := by
          funext k; rw [map_pow]; simp only [q, FreeGroup.lift_apply_of]
          by_cases hki : k = i; · subst hki; simp
          · by_cases hkj : k = j; · subst hkj; simp [hki]
            · simp [hki, hkj]
        rw [hterm, orderedProd_ite_two_of_lt hij]
    let r₂ : FreeGroup (Fin n) → Equiv.Perm (Fin 3) := q ∘ f
    have hr₂ : IsAffineGroupHom r₂ := (MonoidHom.isAffineGroupHom q).comp hf
    let vab : Fin 2 → Fin 2 → Cube n :=
      fun ε₁ ε₂ k ↦ if k = a then ε₁ else if k = b then ε₂ else 0
    have hfund_vab : ∀ ε₁ ε₂ : Fin 2, fundamentalCube n (vab ε₁ ε₂) =
        (FreeGroup.of a) ^ (ε₁ : ℕ) * (FreeGroup.of b) ^ (ε₂ : ℕ) := fun ε₁ ε₂ ↦ by
      rw [fundamentalCube_def]
      have hterm : (fun k : Fin n ↦ (FreeGroup.of k) ^ (vab ε₁ ε₂ k : ℕ)) =
          fun k ↦ if k = a then (FreeGroup.of a) ^ (ε₁ : ℕ)
            else if k = b then (FreeGroup.of b) ^ (ε₂ : ℕ) else 1 := by
        funext k; by_cases hka : k = a; · subst hka; simp [vab]
        · by_cases hkb : k = b; · subst hkb; simp [vab, hka]
          · simp [vab, hka, hkb]
      rw [hterm, orderedProd_ite_two_of_lt hab]
    have ht₁_ex : ∃ t₁ : Fin 2 → Fin 2,
        (t₁ = id ∨ t₁ = bitFlip) ∧ ∀ ε₁ ε₂ : Fin 2, ϕ (vab ε₁ ε₂) i = t₁ ε₂ := by
      have hba : b ≠ a := hab.ne'
      rcases hb with hb1 | hb2
      · exact ⟨id, Or.inl rfl, fun ε₁ ε₂ ↦ by simpa [vab, hba] using congrFun hb1 (vab ε₁ ε₂)⟩
      · exact ⟨bitFlip, Or.inr rfl,
          fun ε₁ ε₂ ↦ by simpa [vab, hba] using congrFun hb2 (vab ε₁ ε₂)⟩
    have ht₂_ex : ∃ t₂ : Fin 2 → Fin 2,
        (t₂ = id ∨ t₂ = bitFlip) ∧ ∀ ε₁ ε₂ : Fin 2, ϕ (vab ε₁ ε₂) j = t₂ ε₁ := by
      rcases ha with ha1 | ha2
      · exact ⟨id, Or.inl rfl, fun ε₁ ε₂ ↦ by simpa [vab] using congrFun ha1 (vab ε₁ ε₂)⟩
      · exact ⟨bitFlip, Or.inr rfl,
          fun ε₁ ε₂ ↦ by simpa [vab] using congrFun ha2 (vab ε₁ ε₂)⟩
    obtain ⟨t₁, ht₁_or, hϕi⟩ := ht₁_ex; obtain ⟨t₂, ht₂_or, hϕj⟩ := ht₂_ex
    have hr₂_eval : ∀ ε₁ ε₂ : Fin 2,
        r₂ ((FreeGroup.of a) ^ (ε₁ : ℕ) * (FreeGroup.of b) ^ (ε₂ : ℕ)) =
          σ₁ ^ (t₁ ε₂ : ℕ) * σ₂ ^ (t₂ ε₁ : ℕ) := fun ε₁ ε₂ ↦ by
      rw [← hfund_vab ε₁ ε₂]; change q (f (fundamentalCube n (vab ε₁ ε₂))) = _
      rw [hfeq, hq_fund, hϕi, hϕj]
    have hquad_rel :
        ((FreeGroup.of a) ^ ((0 : Fin 2) : ℕ) * (FreeGroup.of b) ^ ((0 : Fin 2) : ℕ)) *
          ((FreeGroup.of a) ^ ((1 : Fin 2) : ℕ) * (FreeGroup.of b) ^ ((0 : Fin 2) : ℕ))⁻¹ *
          ((FreeGroup.of a) ^ ((1 : Fin 2) : ℕ) * (FreeGroup.of b) ^ ((1 : Fin 2) : ℕ)) *
          ((FreeGroup.of a) ^ ((0 : Fin 2) : ℕ) * (FreeGroup.of b) ^ ((1 : Fin 2) : ℕ))⁻¹ = 1 := by
      simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one]; group
    have hquad_eq := (isAffineGroupHom_iff_quadruple.mp hr₂) _ _ _ _ hquad_rel
    rw [hr₂_eval 0 0, hr₂_eval 1 0, hr₂_eval 1 1, hr₂_eval 0 1] at hquad_eq
    exact permFinThree_comm_ne_one t₁ t₂ ht₁_or ht₂_or hquad_eq

/-! ### Section 7: Cube structures, nilspaces, and groupspaces -/

/-- A cube structure $(X, \{C^n(X)\}_{n=0}^\infty)$ on a ground type `X`. -/
@[ext] structure CubeStructure (X : Type*) where
  /-- The set $C^n(X)$ of $n$-dimensional cubes in $X$. -/
  cubes : ∀ n : ℕ, Set (Cube n → X)

/-- The $0$-dimensional punctured hypercube $\{0,1\}^0_*$ is empty. -/
instance instIsEmptyCornerDomainZero : IsEmpty (CornerDomain 0) :=
  ⟨fun v ↦ v.2 (Subsingleton.elim v.1 (cubeOne 0))⟩

/-- A map $f : \{0,1\}^n_* \to X$ on the punctured hypercube is a valid corner in `C` if for
$n = m + 1$ every lower face $f \circ e^{m+1}_{i,0}$ belongs to $C^m(X)$ (and `True` for
$n = 0$). -/
@[expose] def IsCorner {X : Type*} (C : CubeStructure X) : ∀ n : ℕ, (CornerDomain n → X) → Prop
  | 0, _ => True
  | m + 1, f =>
      ∀ i : Fin (m + 1),
        (fun w : Cube m ↦ f ⟨faceEmbed i 0 w, faceEmbed_zero_ne_cubeOne i w⟩) ∈ C.cubes m

@[simp] theorem isCorner_zero {X : Type*} (C : CubeStructure X) (f : CornerDomain 0 → X) :
    IsCorner C 0 f := trivial

@[simp, grind =] theorem isCorner_succ {X : Type*} (C : CubeStructure X) (m : ℕ)
    (f : CornerDomain (m + 1) → X) :
    IsCorner C (m + 1) f ↔
      ∀ i : Fin (m + 1),
        (fun w : Cube m ↦ f ⟨faceEmbed i 0 w, faceEmbed_zero_ne_cubeOne i w⟩) ∈ C.cubes m :=
  Iff.rfl

/-- A cube structure `C` on `X` is a groupspace if it satisfies presheaf closure for $\mathcal{G}$,
$1$-dimensional ergodicity, and corner completion in every dimension. -/
structure IsGroupspace {X : Type*} (C : CubeStructure X) : Prop where
  /-- Presheaf closure under cube morphisms in $\mathcal{G}$. -/
  presheaf : ∀ ⦃n m : ℕ⦄ ⦃ϕ : Cube n → Cube m⦄ ⦃c : Cube m → X⦄,
    IsGroupspaceCubeMorphism ϕ → c ∈ C.cubes m → c ∘ ϕ ∈ C.cubes n
  /-- Ergodicity axiom: $C^1(X)$ contains all $1$-cubes. -/
  ergodicity : C.cubes 1 = Set.univ
  /-- Completion axiom: every valid corner on $\{0,1\}^n_*$ extends to a cube in $C^n(X)$. -/
  completion : ∀ (n : ℕ) (f : CornerDomain n → X),
    IsCorner C n f → ∃ c ∈ C.cubes n, ∀ v : CornerDomain n, c v.1 = f v

theorem isGroupspace_def {X : Type*} (C : CubeStructure X) :
    IsGroupspace C ↔ (∀ ⦃n m : ℕ⦄ ⦃ϕ : Cube n → Cube m⦄ ⦃c : Cube m → X⦄,
      IsGroupspaceCubeMorphism ϕ → c ∈ C.cubes m → c ∘ ϕ ∈ C.cubes n) ∧
      C.cubes 1 = Set.univ ∧ (∀ (n : ℕ) (f : CornerDomain n → X),
        IsCorner C n f → ∃ c ∈ C.cubes n, ∀ v : CornerDomain n, c v.1 = f v) :=
  ⟨fun h ↦ ⟨h.presheaf, h.ergodicity, h.completion⟩, fun ⟨hp, he, hc⟩ ↦ ⟨hp, he, hc⟩⟩

/-- A cube structure `C` on `X` is a nilspace if it satisfies presheaf closure for $\mathcal{N}$,
$1$-dimensional ergodicity, and corner completion in every dimension. -/
structure IsNilspace {X : Type*} (C : CubeStructure X) : Prop where
  /-- Presheaf closure under cube morphisms in $\mathcal{N}$. -/
  presheaf : ∀ ⦃n m : ℕ⦄ ⦃ϕ : Cube n → Cube m⦄ ⦃c : Cube m → X⦄,
    IsNilspaceCubeMorphism ϕ → c ∈ C.cubes m → c ∘ ϕ ∈ C.cubes n
  /-- Ergodicity axiom: $C^1(X)$ contains all $1$-cubes. -/
  ergodicity : C.cubes 1 = Set.univ
  /-- Completion axiom: every valid corner on $\{0,1\}^n_*$ extends to a cube in $C^n(X)$. -/
  completion : ∀ (n : ℕ) (f : CornerDomain n → X),
    IsCorner C n f → ∃ c ∈ C.cubes n, ∀ v : CornerDomain n, c v.1 = f v

theorem isNilspace_def {X : Type*} (C : CubeStructure X) :
    IsNilspace C ↔ (∀ ⦃n m : ℕ⦄ ⦃ϕ : Cube n → Cube m⦄ ⦃c : Cube m → X⦄,
      IsNilspaceCubeMorphism ϕ → c ∈ C.cubes m → c ∘ ϕ ∈ C.cubes n) ∧
      C.cubes 1 = Set.univ ∧ (∀ (n : ℕ) (f : CornerDomain n → X),
        IsCorner C n f → ∃ c ∈ C.cubes n, ∀ v : CornerDomain n, c v.1 = f v) :=
  ⟨fun h ↦ ⟨h.presheaf, h.ergodicity, h.completion⟩, fun ⟨hp, he, hc⟩ ↦ ⟨hp, he, hc⟩⟩

/-- Every nilspace is a groupspace. -/
theorem IsNilspace.isGroupspace {X : Type*} {C : CubeStructure X} (h : IsNilspace C) :
    IsGroupspace C where
  presheaf _ _ _ _ hϕ hc := h.presheaf hϕ.isNilspaceCubeMorphism hc
  ergodicity := h.ergodicity
  completion := h.completion

/-- Every groupspace has at least one $0$-cube. -/
theorem IsGroupspace.nonempty_cubes_zero {X : Type*} {C : CubeStructure X} (hC : IsGroupspace C) :
    (C.cubes 0).Nonempty := let ⟨c, hc, _⟩ := hC.completion 0 isEmptyElim trivial; ⟨c, hc⟩

/-- Every groupspace has a nonempty ground type $X$. -/
theorem IsGroupspace.nonempty {X : Type*} {C : CubeStructure X} (hC : IsGroupspace C) :
    Nonempty X := let ⟨c, _⟩ := hC.nonempty_cubes_zero; ⟨c (cubeZero 0)⟩

/-- Every constant map $\{0,1\}^n \to X$ belongs to $C^n(X)$ in a groupspace. -/
theorem IsGroupspace.const_mem_cubes {X : Type*} {C : CubeStructure X} (hC : IsGroupspace C)
    (n : ℕ) (x : X) : Function.const (Cube n) x ∈ C.cubes n :=
  hC.presheaf (c := Function.const (Cube 1) x)
    (isGroupspaceCubeMorphism_const n (cubeZero 1)) (hC.ergodicity ▸ Set.mem_univ _)

/-- In any groupspace, $C^0(X) = X^{\{0,1\}^0}$ contains every $0$-cube. -/
theorem IsGroupspace.cubes_zero_eq_univ {X : Type*} {C : CubeStructure X} (hC : IsGroupspace C) :
    C.cubes 0 = Set.univ := by
  ext c; simp only [Set.mem_univ, iff_true]
  have hc : c = Function.const (Cube 0) (c (cubeZero 0)) :=
    funext fun v ↦ congrArg c (Subsingleton.elim v (cubeZero 0))
  exact hc ▸ hC.const_mem_cubes 0 (c (cubeZero 0))

/-- Restricting any cube $c \in C^n(X)$ in a groupspace to $\{0,1\}^n_*$ yields a valid corner. -/
theorem IsGroupspace.isCorner_restrict {X : Type*} {C : CubeStructure X} (hC : IsGroupspace C)
    {n : ℕ} {c : Cube n → X} (hc : c ∈ C.cubes n) :
    IsCorner C n (fun v : CornerDomain n ↦ c v.1) := by
  cases n with
  | zero => exact trivial
  | succ m => exact fun i ↦ hC.presheaf (isGroupspaceCubeMorphism_faceEmbed i 0) hc

/-! ### $k$-step uniqueness, $k$-ergodicity, and determination from $C^{k+1}(X)$ -/

/-- A cube structure `C` is $k$-step if $(k+1)$-cubes in $C^{k+1}(X)$ are uniquely determined by
their restrictions to $\{0,1\}^{k+1}_*$. -/
@[expose] def IsKStep {X : Type*} (k : ℕ) (C : CubeStructure X) : Prop :=
  ∀ ⦃c₁ c₂ : Cube (k + 1) → X⦄, c₁ ∈ C.cubes (k + 1) → c₂ ∈ C.cubes (k + 1) →
    (∀ v : CornerDomain (k + 1), c₁ v.1 = c₂ v.1) → c₁ = c₂
theorem isKStep_def {X : Type*} (k : ℕ) (C : CubeStructure X) :
    IsKStep k C ↔ ∀ ⦃c₁ c₂ : Cube (k + 1) → X⦄, c₁ ∈ C.cubes (k + 1) → c₂ ∈ C.cubes (k + 1) →
      (∀ v : CornerDomain (k + 1), c₁ v.1 = c₂ v.1) → c₁ = c₂ := Iff.rfl

/-- In a groupspace, `IsKStep k C` holds iff every valid $(k+1)$-corner has a unique completion in
$C^{k+1}(X)$. -/
theorem IsGroupspace.isKStep_iff_existsUnique {X : Type*} {k : ℕ} {C : CubeStructure X}
    (hC : IsGroupspace C) :
    IsKStep k C ↔
      ∀ f : CornerDomain (k + 1) → X, IsCorner C (k + 1) f →
        ∃! c : Cube (k + 1) → X,
          c ∈ C.cubes (k + 1) ∧ ∀ v : CornerDomain (k + 1), c v.1 = f v := by
  constructor
  · intro hk f hf
    obtain ⟨c, hc, hcf⟩ := hC.completion (k + 1) f hf
    exact ⟨c, ⟨hc, hcf⟩, fun c' ⟨hc', hc'f⟩ ↦ hk hc' hc (fun v ↦ (hc'f v).trans (hcf v).symm)⟩
  · intro huniq c₁ c₂ hc₁ hc₂ heq
    obtain ⟨c, _, huni⟩ := huniq (fun v ↦ c₁ v.1) (hC.isCorner_restrict hc₁)
    exact (huni c₁ ⟨hc₁, fun _ ↦ rfl⟩).trans (huni c₂ ⟨hc₂, fun v ↦ (heq v).symm⟩).symm

/-- A cube structure `C` is $k$-ergodic if $C^k(X) = X^{\{0,1\}^k}$. -/
@[expose] def IsKErgodic {X : Type*} (k : ℕ) (C : CubeStructure X) : Prop := C.cubes k = Set.univ
theorem isKErgodic_def {X : Type*} (k : ℕ) (C : CubeStructure X) :
    IsKErgodic k C ↔ C.cubes k = Set.univ := Iff.rfl
theorem isKErgodic_iff_forall {X : Type*} (k : ℕ) (C : CubeStructure X) :
    IsKErgodic k C ↔ ∀ c : Cube k → X, c ∈ C.cubes k := Set.eq_univ_iff_forall
theorem IsGroupspace.isKErgodic_zero {X : Type*} {C : CubeStructure X} (hC : IsGroupspace C) :
    IsKErgodic 0 C := hC.cubes_zero_eq_univ
theorem IsGroupspace.isKErgodic_one {X : Type*} {C : CubeStructure X} (hC : IsGroupspace C) :
    IsKErgodic 1 C := hC.ergodicity

/-- Downward determination: for $n \le k$ in a groupspace, $c \in C^n(X)$ iff
$c \circ \mathrm{prefixProj} \in C^k(X)$. -/
theorem IsGroupspace.mem_cubes_iff_comp_prefixProj {X : Type*} {C : CubeStructure X}
    (hC : IsGroupspace C) {n k : ℕ} (h : n ≤ k) (c : Cube n → X) :
    c ∈ C.cubes n ↔ c ∘ prefixProj h ∈ C.cubes k := by
  refine ⟨fun hc ↦ hC.presheaf (isGroupspaceCubeMorphism_prefixProj h) hc, fun hc ↦ ?_⟩
  have hcomp := hC.presheaf (isGroupspaceCubeMorphism_zerosSuffixEmbed h) hc
  rwa [Function.comp_assoc, prefixProj_comp_zerosSuffixEmbed, Function.comp_id] at hcomp

/-- Downward monotonicity of $k$-ergodicity in a groupspace: $m \le k$ and $k$-ergodic implies
$m$-ergodic. -/
theorem IsKErgodic.of_le {X : Type*} {C : CubeStructure X} {m k : ℕ} (hmk : m ≤ k)
    (hC : IsGroupspace C) (hk : IsKErgodic k C) : IsKErgodic m C := by
  rw [isKErgodic_iff_forall] at hk ⊢
  exact fun c ↦ (hC.mem_cubes_iff_comp_prefixProj hmk c).mpr (hk _)

/-- Upward determination in a $k$-step groupspace: for $k + 1 \le m + 1$, $c \in C^{m+1}(X)$ iff
all its lower faces lie in $C^m(X)$ and its trailing-ones restriction lies in $C^{k+1}(X)$. -/
theorem IsGroupspace.mem_cubes_iff_faces_and_onesSuffix {X : Type*} {C : CubeStructure X}
    (hC : IsGroupspace C) {k m : ℕ} (hk : IsKStep k C) (h : k + 1 ≤ m + 1)
    (c : Cube (m + 1) → X) :
    c ∈ C.cubes (m + 1) ↔
      (∀ i : Fin (m + 1), c ∘ faceEmbed i 0 ∈ C.cubes m) ∧
        c ∘ onesSuffixEmbed h ∈ C.cubes (k + 1) := by
  constructor
  · exact fun hc ↦ ⟨fun i ↦ hC.presheaf (isGroupspaceCubeMorphism_faceEmbed i 0) hc,
      hC.presheaf (isGroupspaceCubeMorphism_onesSuffixEmbed h) hc⟩
  · rintro ⟨hfaces, hones⟩
    obtain ⟨c₂, hc₂, hc₂_eq⟩ := hC.completion (m + 1) (fun v ↦ c v.1) hfaces
    have hc₂_ones := hC.presheaf (isGroupspaceCubeMorphism_onesSuffixEmbed h) hc₂
    have heq_ones : c₂ ∘ onesSuffixEmbed h = c ∘ onesSuffixEmbed h :=
      hk hc₂_ones hones (fun w ↦ hc₂_eq ⟨onesSuffixEmbed h w.1, onesSuffixEmbed_ne_cubeOne h w.2⟩)
    have heq_all : c = c₂ := funext fun v ↦ by
      by_cases hv : v = cubeOne (m + 1)
      · subst hv; simpa [Function.comp_apply] using (congrFun heq_ones (cubeOne (k + 1))).symm
      · exact (hc₂_eq ⟨v, hv⟩).symm
    rwa [heq_all]

/-- Monotonicity of step degree: if a groupspace is $k$-step and $k \le l$, then it is $l$-step. -/
theorem IsKStep.mono {X : Type*} {C : CubeStructure X} {k l : ℕ} (hkl : k ≤ l)
    (hC : IsGroupspace C) (hk : IsKStep k C) : IsKStep l C := by
  intro c₁ c₂ hc₁ hc₂ heq
  have h : k + 1 ≤ l + 1 := Nat.add_le_add_right hkl 1
  have heq_ones : c₁ ∘ onesSuffixEmbed h = c₂ ∘ onesSuffixEmbed h :=
    hk (hC.presheaf (isGroupspaceCubeMorphism_onesSuffixEmbed h) hc₁)
      (hC.presheaf (isGroupspaceCubeMorphism_onesSuffixEmbed h) hc₂)
      (fun w ↦ heq ⟨onesSuffixEmbed h w.1, onesSuffixEmbed_ne_cubeOne h w.2⟩)
  funext v
  by_cases hv : v = cubeOne (l + 1)
  · subst hv; simpa [Function.comp_apply] using congrFun heq_ones (cubeOne (k + 1))
  · exact heq ⟨v, hv⟩

/-- Two parallel $k$-step groupspace structures on `X` with identical $(k+1)$-cubes are equal. -/
theorem eq_of_isGroupspace_isKStep_of_cubes_succ_eq {X : Type*} {k : ℕ}
    {C₁ C₂ : CubeStructure X} (hC₁ : IsGroupspace C₁) (hC₂ : IsGroupspace C₂)
    (hk₁ : IsKStep k C₁) (hk₂ : IsKStep k C₂)
    (heq : C₁.cubes (k + 1) = C₂.cubes (k + 1)) : C₁ = C₂ := by
  have hge : ∀ d : ℕ, C₁.cubes (k + 1 + d) = C₂.cubes (k + 1 + d) := fun d ↦ by
    induction d with
    | zero => exact heq
    | succ d ih =>
      have hle : k + 1 ≤ (k + 1 + d) + 1 := by omega
      ext c; change c ∈ C₁.cubes ((k + 1 + d) + 1) ↔ c ∈ C₂.cubes ((k + 1 + d) + 1)
      rw [hC₁.mem_cubes_iff_faces_and_onesSuffix hk₁ hle,
        hC₂.mem_cubes_iff_faces_and_onesSuffix hk₂ hle, ih, heq]
  apply CubeStructure.ext; funext n
  by_cases hnk : n ≤ k + 1
  · ext c; rw [hC₁.mem_cubes_iff_comp_prefixProj hnk, hC₂.mem_cubes_iff_comp_prefixProj hnk, heq]
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_le hnk)
    exact hge d

/-! ### Groupspace morphisms, isomorphisms, and compact groupspaces -/

/-- A map $m : X \to Y$ is a groupspace morphism if postcomposition sends $C_1^n(X)$ into
$C_2^n(Y)$ for every $n \in \mathbb{N}$. -/
@[expose] def IsGroupspaceMorphism {X Y : Type*} (C₁ : CubeStructure X) (C₂ : CubeStructure Y)
    (m : X → Y) : Prop := ∀ ⦃n : ℕ⦄ ⦃c : Cube n → X⦄, c ∈ C₁.cubes n → m ∘ c ∈ C₂.cubes n
theorem isGroupspaceMorphism_def {X Y : Type*} (C₁ : CubeStructure X) (C₂ : CubeStructure Y)
    (m : X → Y) : IsGroupspaceMorphism C₁ C₂ m ↔
      ∀ ⦃n : ℕ⦄ ⦃c : Cube n → X⦄, c ∈ C₁.cubes n → m ∘ c ∈ C₂.cubes n := Iff.rfl
@[simp] theorem isGroupspaceMorphism_id {X : Type*} (C : CubeStructure X) :
    IsGroupspaceMorphism C C id := fun _ _ hc ↦ hc
theorem IsGroupspaceMorphism.comp {X Y Z : Type*} {C₁ : CubeStructure X} {C₂ : CubeStructure Y}
    {C₃ : CubeStructure Z} {m₂ : Y → Z} {m₁ : X → Y}
    (h₂ : IsGroupspaceMorphism C₂ C₃ m₂) (h₁ : IsGroupspaceMorphism C₁ C₂ m₁) :
    IsGroupspaceMorphism C₁ C₃ (m₂ ∘ m₁) := fun _ _ hc ↦ h₂ (h₁ hc)
/-- Every constant map into a groupspace is a groupspace morphism. -/
theorem isGroupspaceMorphism_const {X Y : Type*} (C₁ : CubeStructure X) {C₂ : CubeStructure Y}
    (hC₂ : IsGroupspace C₂) (y : Y) : IsGroupspaceMorphism C₁ C₂ (Function.const X y) :=
  fun n _ _ ↦ hC₂.const_mem_cubes n y

/-- An isomorphism between cube structures `C₁` on `X` and `C₂` on `Y`. -/
@[ext] structure GroupspaceIso {X Y : Type*} (C₁ : CubeStructure X) (C₂ : CubeStructure Y) where
  /-- The underlying bijection of ground sets. -/
  toEquiv : X ≃ Y
  /-- Preservation and reflection of $n$-dimensional cubes. -/
  map_cubes : ∀ (n : ℕ) (c : Cube n → X), toEquiv ∘ c ∈ C₂.cubes n ↔ c ∈ C₁.cubes n

namespace GroupspaceIso

private lemma equiv_comp_symm_comp {α X Y : Type*} (e : X ≃ Y) (c : α → Y) :
    (e : X → Y) ∘ (e.symm ∘ c) = c := funext fun x ↦ e.apply_symm_apply (c x)

/-- Identity isomorphism on a cube structure `C`. -/
@[expose] def refl {X : Type*} (C : CubeStructure X) : GroupspaceIso C C where
  toEquiv := Equiv.refl X
  map_cubes _ _ := Iff.rfl

/-- Inverse isomorphism $C_2 \simeq C_1$ of a groupspace isomorphism $C_1 \simeq C_2$. -/
@[expose] def symm {X Y : Type*} {C₁ : CubeStructure X} {C₂ : CubeStructure Y}
    (e : GroupspaceIso C₁ C₂) : GroupspaceIso C₂ C₁ where
  toEquiv := e.toEquiv.symm
  map_cubes n c := by rw [← e.map_cubes n (e.toEquiv.symm ∘ c), equiv_comp_symm_comp]

/-- Composition $C_1 \simeq C_3$ of groupspace isomorphisms $C_1 \simeq C_2 \simeq C_3$. -/
@[expose] def trans {X Y Z : Type*} {C₁ : CubeStructure X} {C₂ : CubeStructure Y}
    {C₃ : CubeStructure Z} (e₁ : GroupspaceIso C₁ C₂) (e₂ : GroupspaceIso C₂ C₃) :
    GroupspaceIso C₁ C₃ where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  map_cubes n c := (e₂.map_cubes n (e₁.toEquiv ∘ c)).trans (e₁.map_cubes n c)

/-- Underlying map of a groupspace isomorphism is a groupspace morphism. -/
theorem toEquiv_isGroupspaceMorphism {X Y : Type*} {C₁ : CubeStructure X} {C₂ : CubeStructure Y}
    (e : GroupspaceIso C₁ C₂) : IsGroupspaceMorphism C₁ C₂ e.toEquiv :=
  fun n c hc ↦ (e.map_cubes n c).mpr hc
/-- Inverse map of a groupspace isomorphism is a groupspace morphism. -/
theorem symm_isGroupspaceMorphism {X Y : Type*} {C₁ : CubeStructure X} {C₂ : CubeStructure Y}
    (e : GroupspaceIso C₁ C₂) : IsGroupspaceMorphism C₂ C₁ e.toEquiv.symm :=
  e.symm.toEquiv_isGroupspaceMorphism

private lemma map_isCorner {X Y : Type*} {C₁ : CubeStructure X} {C₂ : CubeStructure Y}
    (e : GroupspaceIso C₁ C₂) {n : ℕ} {f : CornerDomain n → X} (hf : IsCorner C₁ n f) :
    IsCorner C₂ n (e.toEquiv ∘ f) := by
  cases n with | zero => exact trivial | succ m => exact fun i ↦ (e.map_cubes m _).mpr (hf i)

/-- Transfer of `IsGroupspace` along a groupspace isomorphism. -/
theorem isGroupspace {X Y : Type*} {C₁ : CubeStructure X} {C₂ : CubeStructure Y}
    (e : GroupspaceIso C₁ C₂) (hC₁ : IsGroupspace C₁) : IsGroupspace C₂ where
  presheaf {n m ϕ c} hϕ hc := by
    have hpre := hC₁.presheaf hϕ ((e.symm.map_cubes m c).mpr hc)
    have hcomp : (e.toEquiv : X → Y) ∘ ((e.symm.toEquiv ∘ c) ∘ ϕ) = c ∘ ϕ :=
      funext fun v ↦ e.toEquiv.apply_symm_apply (c (ϕ v))
    rwa [← e.map_cubes n _, hcomp] at hpre
  ergodicity := by
    ext c; simp only [Set.mem_univ, iff_true]
    have hc' : e.toEquiv.symm ∘ c ∈ C₁.cubes 1 := hC₁.ergodicity ▸ Set.mem_univ _
    rwa [← e.map_cubes 1 _, equiv_comp_symm_comp] at hc'
  completion n f hf := by
    obtain ⟨c, hc, hcf⟩ := hC₁.completion n (e.toEquiv.symm ∘ f) (e.symm.map_isCorner hf)
    exact ⟨e.toEquiv ∘ c, (e.map_cubes n c).mpr hc,
      fun v ↦ by simpa using congrArg e.toEquiv (hcf v)⟩
theorem isGroupspace_iff {X Y : Type*} {C₁ : CubeStructure X} {C₂ : CubeStructure Y}
    (e : GroupspaceIso C₁ C₂) : IsGroupspace C₁ ↔ IsGroupspace C₂ :=
  ⟨e.isGroupspace, e.symm.isGroupspace⟩

/-- Transfer of `IsNilspace` along a groupspace isomorphism. -/
theorem isNilspace {X Y : Type*} {C₁ : CubeStructure X} {C₂ : CubeStructure Y}
    (e : GroupspaceIso C₁ C₂) (hC₁ : IsNilspace C₁) : IsNilspace C₂ where
  presheaf {n m ϕ c} hϕ hc := by
    have hpre := hC₁.presheaf hϕ ((e.symm.map_cubes m c).mpr hc)
    have hcomp : (e.toEquiv : X → Y) ∘ ((e.symm.toEquiv ∘ c) ∘ ϕ) = c ∘ ϕ :=
      funext fun v ↦ e.toEquiv.apply_symm_apply (c (ϕ v))
    rwa [← e.map_cubes n _, hcomp] at hpre
  ergodicity := (e.isGroupspace hC₁.isGroupspace).ergodicity
  completion := (e.isGroupspace hC₁.isGroupspace).completion
theorem isNilspace_iff {X Y : Type*} {C₁ : CubeStructure X} {C₂ : CubeStructure Y}
    (e : GroupspaceIso C₁ C₂) : IsNilspace C₁ ↔ IsNilspace C₂ :=
  ⟨e.isNilspace, e.symm.isNilspace⟩

/-- Transfer of `IsKStep` along a groupspace isomorphism. -/
theorem isKStep {X Y : Type*} {C₁ : CubeStructure X} {C₂ : CubeStructure Y}
    (e : GroupspaceIso C₁ C₂) {k : ℕ} (hk : IsKStep k C₁) : IsKStep k C₂ := by
  intro c₁ c₂ hc₁ hc₂ heq
  have heq' := hk ((e.symm.map_cubes (k + 1) c₁).mpr hc₁) ((e.symm.map_cubes (k + 1) c₂).mpr hc₂)
    (fun v ↦ congrArg e.toEquiv.symm (heq v))
  exact funext fun v ↦ by simpa using congrArg e.toEquiv (congrFun heq' v)
theorem isKStep_iff {X Y : Type*} {C₁ : CubeStructure X} {C₂ : CubeStructure Y}
    (e : GroupspaceIso C₁ C₂) (k : ℕ) : IsKStep k C₁ ↔ IsKStep k C₂ :=
  ⟨e.isKStep, e.symm.isKStep⟩

/-- Transfer of `IsKErgodic` along a groupspace isomorphism. -/
theorem isKErgodic {X Y : Type*} {C₁ : CubeStructure X} {C₂ : CubeStructure Y}
    (e : GroupspaceIso C₁ C₂) {k : ℕ} (hk : IsKErgodic k C₁) : IsKErgodic k C₂ := by
  rw [isKErgodic_iff_forall] at hk ⊢; intro c
  have hc' : e.toEquiv.symm ∘ c ∈ C₁.cubes k := hk _
  rwa [← e.map_cubes k _, equiv_comp_symm_comp] at hc'
theorem isKErgodic_iff {X Y : Type*} {C₁ : CubeStructure X} {C₂ : CubeStructure Y}
    (e : GroupspaceIso C₁ C₂) (k : ℕ) : IsKErgodic k C₁ ↔ IsKErgodic k C₂ :=
  ⟨e.isKErgodic, e.symm.isKErgodic⟩

end GroupspaceIso

/-- A compact groupspace is a groupspace on a compact topological space $X$ whose cube sets
$C^n(X) \subseteq X^{\{0,1\}^n}$ are closed for every $n \in \mathbb{N}$. -/
@[expose] def IsCompactGroupspace {X : Type*} [TopologicalSpace X] (C : CubeStructure X) : Prop :=
  IsGroupspace C ∧ CompactSpace X ∧ ∀ n : ℕ, IsClosed (C.cubes n)
theorem isCompactGroupspace_def {X : Type*} [TopologicalSpace X] (C : CubeStructure X) :
    IsCompactGroupspace C ↔
      IsGroupspace C ∧ CompactSpace X ∧ ∀ n : ℕ, IsClosed (C.cubes n) := Iff.rfl
/-- A compact groupspace is a groupspace. -/
theorem IsCompactGroupspace.isGroupspace {X : Type*} [TopologicalSpace X] {C : CubeStructure X}
    (h : IsCompactGroupspace C) : IsGroupspace C := h.1
/-- The ground space of a compact groupspace is compact. -/
theorem IsCompactGroupspace.compactSpace {X : Type*} [TopologicalSpace X] {C : CubeStructure X}
    (h : IsCompactGroupspace C) : CompactSpace X := h.2.1
/-- Every cube set $C^n(X)$ in a compact groupspace is closed. -/
theorem IsCompactGroupspace.isClosed_cubes {X : Type*} [TopologicalSpace X] {C : CubeStructure X}
    (h : IsCompactGroupspace C) (n : ℕ) : IsClosed (C.cubes n) := h.2.2 n

end Papers.arxiv_2407_07815
