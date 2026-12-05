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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Topology.Instances.RealVectorSpace
public import Papers.arxiv_2407_07815.StepOneClassification

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Fintype.Card
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group

/-!
# Abelian Groups with Higher-Degree Structures

This module formalizes Section 9 of Balázs Szegedy,
*A higher-order generalization of group theory* (`arXiv:2407.07815v1`), together with the
face-decomposition identity for alternating cube sums and the multiplicative abelian bridge for
$\mathcal{D}_k(Z)$ used in Sections 10 and 13, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2407_07815.alternatingCubeSum`, `alternatingCubeSumAddHom`,
  `alternatingCubeSum_faceEmbed`: the alternating vertex sum
  $w(f) = \sum_{v \in \{0,1\}^n} (-1)^{h(v)} f(v)$ on an additive commutative group $A$, its
  bundled additive homomorphism $(A^{\{0,1\}^n}) \to+ A$, and its codimension-one face
  decomposition along any coordinate.
* `Papers.arxiv_2407_07815.injective_or_exists_comp_cubeReflect_eq`,
  `alternatingCubeSum_eq_zero_of_comp_cubeReflect_eq`,
  `alternatingCubeSum_comp_eq_zero_of_not_injective`: reflection invariance of non-injective
  morphisms in $\mathcal{N}$ and vanishing of $w(f \circ \phi)$ for non-injective $\phi$.
* `Papers.arxiv_2407_07815.genCubeSubgroup`, `kerCubeSubgroup`,
  `genCubeSubgroup_le_kerCubeSubgroup`, `eq_of_mem_kerCubeSubgroup_of_eq_on_height_le`,
  `exists_mem_genCubeSubgroup_eq_on_cubeAtMost`, `kerCubeSubgroup_eq_genCubeSubgroup`: the
  morphism-generated subgroup $V(A, n, k)$ and simplicial-kernel subgroup $V'(A, n, k)$ of
  $A^{\{0,1\}^n}$, unique determination on $\{0,1\}^n_k$, extension from $\{0,1\}^n_k$, and the
  equality $V'(A, n, k) = V(A, n, k)$.
* `Papers.arxiv_2407_07815.higherDegreeStruct`, `isNilspace_higherDegreeStruct`,
  `isGroupspace_higherDegreeStruct`, `isKStep_higherDegreeStruct`, `isKErgodic_higherDegreeStruct`,
  `existsUnique_nilspace_cubes_succ_iff_alternatingCubeSum_eq_zero`: the higher-degree cube
  structure $\mathcal{D}_k(A)$, its $k$-step $k$-ergodic nilspace properties for $k \ge 1$, and
  its unique characterization by $C^{k+1}(\mathcal{D}_k(A)) = \{c \mid w(c) = 0\}$.
* `Papers.arxiv_2407_07815.isGroupspaceMorphism_higherDegreeStruct_eval_poly`,
  `continuous_and_isGroupspaceMorphism_higherDegreeStruct_real_iff`: characterization of continuous
  morphisms $\mathcal{D}_1(\mathbb{R}) \to \mathcal{D}_k(\mathbb{R})$ as polynomials in
  $\mathbb{R}[x]$ of degree at most $k$.
* `Papers.arxiv_2407_07815.AddMonoidHom.isGroupspaceMorphism_higherDegreeStruct`,
  `groupspaceIsoHigherDegreeOfAddEquiv`: functoriality of $\mathcal{D}_k(A)$ under additive group
  homomorphisms and isomorphisms.
* `Papers.arxiv_2407_07815.mulHigherDegreeStruct`, `isNilspace_mulHigherDegreeStruct`,
  `isKStep_mulHigherDegreeStruct`, `mulHigherDegreeStruct_one_eq_degreeOneStruct`,
  `degreeOneStruct_cubes_subset_mulHigherDegreeStruct`: multiplicative higher-degree cube structure
  $\mathcal{D}_k(Z)$ on a commutative group $Z$ and its identification $\mathcal{D}_1(Z)$ at
  degree $k = 1$.

## Source correspondence

* Section 9, Definition 9.1 (lines 607–609) and Section 13 face decomposition (line 930):
  `alternatingCubeSum`, `alternatingCubeSumAddHom`, `alternatingCubeSum_faceEmbed`,
  `alternatingCubeSum_eq_zero_iff_faceEmbed`.
* Section 9, Theorem 9.2 (`\label{hdsog}`, lines 613–619 & 689):
  `existsUnique_nilspace_cubes_succ_iff_alternatingCubeSum_eq_zero`,
  `eq_higherDegreeStruct_of_isNilspace`, `eq_higherDegreeStruct_of_isGroupspace_isKStep`,
  `isKStep_higherDegreeStruct`, `isKErgodic_higherDegreeStruct`.
* Section 9, Remark 9.3 (`\label{polyrem}`, line 616):
  `isGroupspaceMorphism_higherDegreeStruct_eval_poly`,
  `continuous_and_isGroupspaceMorphism_higherDegreeStruct_real_iff`.
* Section 9, Lemmas 9.4–9.6 (`\label{lhd1}`, lines 621–637):
  `injective_or_exists_comp_cubeReflect_eq`, `alternatingCubeSum_eq_zero_of_comp_cubeReflect_eq`,
  `alternatingCubeSum_comp_eq_zero_of_not_injective`.
* Section 9, Definition 9.7 (`\label{cspaces}`, lines 645–648): `genCubeSubgroup`,
  `kerCubeSubgroup`.
* Section 9, Lemmas 9.8–9.10 and Proposition 9.11 (`\label{lhd4}`–`\label{lhd6}`,
  lines 650–674): `genCubeSubgroup_le_kerCubeSubgroup`,
  `eq_of_mem_kerCubeSubgroup_of_eq_on_height_le`, `exists_mem_genCubeSubgroup_eq_on_cubeAtMost`,
  `kerCubeSubgroup_eq_genCubeSubgroup`.
* Section 9, Definition 9.12 and Proposition 9.13 (`\label{phd7}`, lines 676–688):
  `higherDegreeStruct`, `isNilspace_higherDegreeStruct`, `isGroupspace_higherDegreeStruct`.
* Section 10, multiplicative central subgroup structure $\mathcal{D}_k(Z)$ (lines 694–716):
  `mulHigherDegreeStruct`, `mulHigherDegreeStruct_one_eq_degreeOneStruct`,
  `degreeOneStruct_cubes_subset_mulHigherDegreeStruct`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Finset Polynomial

namespace Papers.arxiv_2407_07815

/-! ### Alternating cube sums and codimension-one face decomposition -/

/-- The alternating vertex sum $w(f) = \sum_{v \in \{0,1\}^n} (-1)^{h(v)} f(v)$ of a map
$f : \{0,1\}^n \to A$ into an additive commutative group $A$. -/
def alternatingCubeSum {n : ℕ} {A : Type*} [AddCommGroup A] (f : Cube n → A) : A :=
  ∑ v : Cube n, (-1 : ℤ) ^ cubeHeight v • f v

/-- Unfolding formula for `alternatingCubeSum`. -/
theorem alternatingCubeSum_def {n : ℕ} {A : Type*} [AddCommGroup A] (f : Cube n → A) :
    alternatingCubeSum f = ∑ v : Cube n, (-1 : ℤ) ^ cubeHeight v • f v := rfl

/-- The alternating cube sum $f \mapsto w(f)$ as a bundled additive group homomorphism
$(A^{\{0,1\}^n}) \to+ A$. -/
def alternatingCubeSumAddHom (n : ℕ) (A : Type*) [AddCommGroup A] : (Cube n → A) →+ A where
  toFun := alternatingCubeSum
  map_zero' := by simp [alternatingCubeSum_def]
  map_add' f g := by simp [alternatingCubeSum_def, smul_add, Finset.sum_add_distrib]

/-- Evaluation of `alternatingCubeSumAddHom` on a cube map `f`. -/
@[simp, grind =]
theorem alternatingCubeSumAddHom_apply {n : ℕ} {A : Type*} [AddCommGroup A] (f : Cube n → A) :
    alternatingCubeSumAddHom n A f = alternatingCubeSum f := rfl

/-- The alternating cube sum of the zero function is `0`. -/
@[simp, grind =]
theorem alternatingCubeSum_zero {n : ℕ} {A : Type*} [AddCommGroup A] :
    alternatingCubeSum (0 : Cube n → A) = 0 :=
  map_zero (alternatingCubeSumAddHom n A)

/-- The alternating cube sum preserves pointwise addition of cube maps. -/
@[simp, grind =]
theorem alternatingCubeSum_add {n : ℕ} {A : Type*} [AddCommGroup A] (f g : Cube n → A) :
    alternatingCubeSum (f + g) = alternatingCubeSum f + alternatingCubeSum g :=
  map_add (alternatingCubeSumAddHom n A) f g

/-- The alternating cube sum commutes with pointwise negation of cube maps. -/
@[simp, grind =]
theorem alternatingCubeSum_neg {n : ℕ} {A : Type*} [AddCommGroup A] (f : Cube n → A) :
    alternatingCubeSum (-f) = -alternatingCubeSum f :=
  map_neg (alternatingCubeSumAddHom n A) f

/-- The alternating cube sum preserves pointwise subtraction of cube maps. -/
@[simp, grind =]
theorem alternatingCubeSum_sub {n : ℕ} {A : Type*} [AddCommGroup A] (f g : Cube n → A) :
    alternatingCubeSum (f - g) = alternatingCubeSum f - alternatingCubeSum g :=
  map_sub (alternatingCubeSumAddHom n A) f g

/-- The alternating cube sum commutes with finite sums of cube maps. -/
theorem alternatingCubeSum_sum {ι : Type*} {n : ℕ} {A : Type*} [AddCommGroup A]
    (s : Finset ι) (f : ι → Cube n → A) :
    alternatingCubeSum (∑ i ∈ s, f i) = ∑ i ∈ s, alternatingCubeSum (f i) :=
  map_sum (alternatingCubeSumAddHom n A) f s

/-- Additive group homomorphisms commute with `alternatingCubeSum` under postcomposition. -/
@[simp, grind =]
theorem map_alternatingCubeSum {n : ℕ} {A₁ A₂ : Type*} [AddCommGroup A₁] [AddCommGroup A₂]
    (φ : A₁ →+ A₂) (f : Cube n → A₁) :
    φ (alternatingCubeSum f) = alternatingCubeSum (φ ∘ f) := by
  simp [alternatingCubeSum_def, map_sum, map_zsmul]

/-- Postcomposing a cube map with an additive equivalence `e` applies `e` to its alternating sum. -/
@[simp, grind =]
theorem alternatingCubeSum_comp_addEquiv {n : ℕ} {A₁ A₂ : Type*}
    [AddCommGroup A₁] [AddCommGroup A₂] (e : A₁ ≃+ A₂) (f : Cube n → A₁) :
    alternatingCubeSum (e ∘ f) = e (alternatingCubeSum f) :=
  (map_alternatingCubeSum e.toAddMonoidHom f).symm

/-- On the $0$-dimensional cube $\{0,1\}^0$, `alternatingCubeSum f` evaluates `f` at $0^0$. -/
@[simp, grind =]
theorem alternatingCubeSum_zero_dim {A : Type*} [AddCommGroup A] (f : Cube 0 → A) :
    alternatingCubeSum f = f (cubeZero 0) := by
  rw [alternatingCubeSum_def, Fintype.sum_eq_single (cubeZero 0)]
  · simp
  · intro v hv
    exact absurd (Subsingleton.elim v (cubeZero 0)) hv

/-- Explicit formula for `alternatingCubeSum` on $\{0,1\}^1$: $w(f) = f(0) - f(1)$. -/
theorem alternatingCubeSum_one_dim {A : Type*} [AddCommGroup A] (f : Cube 1 → A) :
    alternatingCubeSum f = f (cubeZero 1) - f (cubeOne 1) := by
  have heq : (Finset.univ : Finset (Cube 1)) = {cubeZero 1, cubeOne 1} := by
    ext v
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have hv : v = fun _ ↦ v 0 := funext fun i ↦ by fin_cases i; rfl
    rcases Fin.exists_fin_two.mp ⟨v 0, rfl⟩ with h0 | h1
    · left; rw [hv, h0]; rfl
    · right; rw [hv, h1]; rfl
  rw [alternatingCubeSum_def, heq, Finset.sum_pair (cubeZero_ne_cubeOne Nat.one_pos)]
  simp [sub_eq_add_neg]

private lemma neg_one_pow_zsmul_cancel {A : Type*} [AddCommGroup A] (m : ℕ) (x : A) :
    (-1 : ℤ) ^ m • ((-1 : ℤ) ^ m • x) = x := by
  rw [smul_smul, ← mul_pow]
  simp

private lemma neg_one_pow_zsmul_eq_zero {A : Type*} [AddCommGroup A] {m : ℕ} {x : A} :
    (-1 : ℤ) ^ m • x = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  rw [← neg_one_pow_zsmul_cancel m x, h, smul_zero]

/-- If two cube maps $f, g : \{0,1\}^n \to A$ agree away from a single vertex $v_0$, their
alternating cube sums differ by $(-1)^{h(v_0)} (f(v_0) - g(v_0))$. -/
theorem alternatingCubeSum_sub_eq_of_eq_of_ne {n : ℕ} {A : Type*} [AddCommGroup A]
    {f g : Cube n → A} (v₀ : Cube n) (h : ∀ v : Cube n, v ≠ v₀ → f v = g v) :
    alternatingCubeSum f - alternatingCubeSum g =
      (-1 : ℤ) ^ cubeHeight v₀ • (f v₀ - g v₀) := by
  rw [← alternatingCubeSum_sub, alternatingCubeSum_def, Fintype.sum_eq_single v₀]
  · rfl
  · intro v hv
    simp [Pi.sub_apply, h v hv]

/-- Updating a cube map `c` at a single vertex `v₀` shifts `alternatingCubeSum` by
$(-1)^{h(v_0)} (a - c(v_0))$. -/
theorem alternatingCubeSum_update {n : ℕ} {A : Type*} [AddCommGroup A]
    (c : Cube n → A) (v₀ : Cube n) (a : A) :
    alternatingCubeSum (Function.update c v₀ a) =
      alternatingCubeSum c + (-1 : ℤ) ^ cubeHeight v₀ • (a - c v₀) := by
  have hdiff := alternatingCubeSum_sub_eq_of_eq_of_ne (f := Function.update c v₀ a) (g := c) v₀
    (fun v hv ↦ Function.update_of_ne hv a c)
  rw [Function.update_self] at hdiff
  exact sub_eq_iff_eq_add'.mp hdiff

private def faceSplitEquiv {n : ℕ} (i : Fin (n + 1)) : Fin 2 × Cube n ≃ Cube (n + 1) where
  toFun p := faceEmbed i p.1 p.2
  invFun v := (v i, i.removeNth v)
  left_inv := fun ⟨j, w⟩ ↦
    Prod.ext (faceEmbed_apply_self i j w)
      (funext fun k ↦ by simp [Fin.removeNth, faceEmbed_apply_succAbove])
  right_inv v := by
    dsimp only
    rw [faceEmbed_def]
    exact i.insertNth_self_removeNth v

/-- Codimension-one face decomposition of `alternatingCubeSum` along coordinate $i$:
$w(c) = w(c \circ e^{n+1}_{i,0}) - w(c \circ e^{n+1}_{i,1})$. -/
theorem alternatingCubeSum_faceEmbed {n : ℕ} {A : Type*} [AddCommGroup A]
    (i : Fin (n + 1)) (c : Cube (n + 1) → A) :
    alternatingCubeSum c =
      alternatingCubeSum (c ∘ faceEmbed i 0) - alternatingCubeSum (c ∘ faceEmbed i 1) := by
  rw [alternatingCubeSum_def, ← Equiv.sum_comp (faceSplitEquiv i), Fintype.sum_prod_type,
    Fin.sum_univ_two]
  have h0 : (∑ x : Cube n,
      (-1 : ℤ) ^ cubeHeight (faceSplitEquiv i (0, x)) • c (faceSplitEquiv i (0, x))) =
      alternatingCubeSum (c ∘ faceEmbed i 0) := by
    rw [alternatingCubeSum_def]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp [faceSplitEquiv, faceEmbed_def]
  have h1 : (∑ x : Cube n,
      (-1 : ℤ) ^ cubeHeight (faceSplitEquiv i (1, x)) • c (faceSplitEquiv i (1, x))) =
      -alternatingCubeSum (c ∘ faceEmbed i 1) := by
    rw [alternatingCubeSum_def, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [faceSplitEquiv, Equiv.coe_fn_mk, Function.comp_apply, faceEmbed_def,
      cubeHeight_insertNth, Fin.val_one]
    rw [pow_add, pow_one, neg_one_mul, neg_zsmul]
  rw [h0, h1, sub_eq_add_neg]

/-- The alternating sum of $c : \{0,1\}^{n+1} \to A$ vanishes if and only if its two opposing
faces along coordinate $i$ have equal alternating sums. -/
theorem alternatingCubeSum_eq_zero_iff_faceEmbed {n : ℕ} {A : Type*} [AddCommGroup A]
    (i : Fin (n + 1)) (c : Cube (n + 1) → A) :
    alternatingCubeSum c = 0 ↔
      alternatingCubeSum (c ∘ faceEmbed i 0) = alternatingCubeSum (c ∘ faceEmbed i 1) := by
  rw [alternatingCubeSum_faceEmbed i c, sub_eq_zero]

/-- Explicit $2$-dimensional alternating cube sum formula:
$w(f) = f(0,0) - f(1,0) + f(1,1) - f(0,1)$. -/
theorem alternatingCubeSum_two_dim {A : Type*} [AddCommGroup A] (f : Cube 2 → A) :
    alternatingCubeSum f = f ![0, 0] - f ![1, 0] + f ![1, 1] - f ![0, 1] := by
  rw [alternatingCubeSum_faceEmbed 0 f, alternatingCubeSum_one_dim, alternatingCubeSum_one_dim]
  have h00 : faceEmbed (0 : Fin 2) 0 (cubeZero 1) = ![0, 0] := by funext i; fin_cases i <;> rfl
  have h01 : faceEmbed (0 : Fin 2) 0 (cubeOne 1) = ![0, 1] := by funext i; fin_cases i <;> rfl
  have h10 : faceEmbed (0 : Fin 2) 1 (cubeZero 1) = ![1, 0] := by funext i; fin_cases i <;> rfl
  have h11 : faceEmbed (0 : Fin 2) 1 (cubeOne 1) = ![1, 1] := by funext i; fin_cases i <;> rfl
  simp only [Function.comp_apply, h00, h01, h10, h11]
  abel

/-- For positive dimension $n \ge 1$, the alternating cube sum of any constant map vanishes. -/
@[simp, grind =]
theorem alternatingCubeSum_const {n : ℕ} {A : Type*} [AddCommGroup A] (hn : 1 ≤ n) (a : A) :
    alternatingCubeSum (Function.const (Cube n) a) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
  rw [alternatingCubeSum_faceEmbed 0]
  exact sub_self _

private lemma alternatingCubeSum_comp_finCast {m n : ℕ} {A : Type*} [AddCommGroup A]
    (hm : m = n) (e : Cube m → Cube n)
    (he : ∀ u : Cube m, e u = u ∘ Fin.cast hm.symm) (c : Cube n → A) :
    alternatingCubeSum (c ∘ e) = alternatingCubeSum c := by
  subst hm
  have he_id : c ∘ e = c := funext fun u ↦ congrArg c (he u)
  rw [he_id]

/-- Precomposing $c : \{0,1\}^n \to A$ with the top-vertex simplicial embedding $s_{1^n}$ preserves
`alternatingCubeSum`. -/
@[simp, grind =]
theorem alternatingCubeSum_comp_simplicialEmbed_cubeOne {n : ℕ} {A : Type*} [AddCommGroup A]
    (c : Cube n → A) :
    alternatingCubeSum (c ∘ simplicialEmbed (cubeOne n)) = alternatingCubeSum c := by
  refine alternatingCubeSum_comp_finCast (cubeHeight_cubeOne n) (simplicialEmbed (cubeOne n))
    (fun u ↦ ?_) c
  let w : Cube n := u ∘ Fin.cast (cubeHeight_cubeOne n).symm
  have hw : w ∘ Fin.cast (cubeHeight_cubeOne n) = u := funext fun _ ↦ rfl
  simpa [hw] using simplicialEmbed_cubeOne_cast n w

/-! ### Reflection cancellation and non-injective cube morphisms -/

/-- Every morphism $\phi : \{0,1\}^n \to \{0,1\}^m$ in $\mathcal{N}$ is either injective or
invariant under some coordinate reflection $r_i$. -/
theorem injective_or_exists_comp_cubeReflect_eq {n m : ℕ} {ϕ : Cube n → Cube m}
    (hϕ : IsNilspaceCubeMorphism ϕ) :
    Function.Injective ϕ ∨ ∃ i : Fin n, ϕ = ϕ ∘ cubeReflect i := by
  by_cases hall : ∀ i : Fin n, ∃ j : Fin m, cubeMorphismDep ϕ j = i.val + 1
  · left
    intro v₁ v₂ hv
    funext i
    obtain ⟨j, hj⟩ := hall i
    have hcoord : ϕ v₁ j = ϕ v₂ j := congrFun hv j
    rcases (cubeMorphismDep_eq_succ_iff j i).mp hj with hp | hbp
    · have h1 := congrFun hp v₁
      have h2 := congrFun hp v₂
      simp only [Function.comp_apply, cubeCoordProj_apply] at h1 h2
      exact h1.symm.trans (hcoord.trans h2)
    · have h1 := congrFun hbp v₁
      have h2 := congrFun hbp v₂
      simp only [Function.comp_apply, cubeCoordProj_apply] at h1 h2
      rw [h1, h2] at hcoord
      exact bitFlip_involutive.injective hcoord
  · push Not at hall
    obtain ⟨i, hi⟩ := hall
    right
    refine ⟨i, funext fun v ↦ funext fun j ↦ ?_⟩
    rcases hϕ j with ⟨c, hc⟩ | ⟨k, hk⟩
    · have h1 := congrFun hc v
      have h2 := congrFun hc (cubeReflect i v)
      exact h1.trans h2.symm
    · have hdep := (cubeMorphismDep_eq_succ_iff j k).mpr hk
      have hki : k ≠ i := fun h ↦ hi j (h ▸ hdep)
      rcases hk with hp | hbp
      · have h1 := congrFun hp v
        have h2 := congrFun hp (cubeReflect i v)
        simp only [Function.comp_apply, cubeCoordProj_apply, cubeReflect_apply_of_ne i v hki]
          at h1 h2
        exact h1.trans h2.symm
      · have h1 := congrFun hbp v
        have h2 := congrFun hbp (cubeReflect i v)
        simp only [Function.comp_apply, cubeCoordProj_apply, cubeReflect_apply_of_ne i v hki]
          at h1 h2
        exact h1.trans h2.symm

private lemma cubeReflect_faceEmbed_self {n : ℕ} (i : Fin (n + 1)) (j : Fin 2) (w : Cube n) :
    cubeReflect i (faceEmbed i j w) = faceEmbed i (bitFlip j) w := by
  funext r
  by_cases hri : r = i
  · subst hri
    simp
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hri
    simp [i.succAbove_ne k]

/-- Precomposing a cube map with a single-coordinate reflection negates its alternating cube sum. -/
theorem alternatingCubeSum_comp_cubeReflect {n : ℕ} {A : Type*} [AddCommGroup A]
    (i : Fin n) (c : Cube n → A) :
    alternatingCubeSum (c ∘ cubeReflect i) = -alternatingCubeSum c := by
  cases n with
  | zero => exact i.elim0
  | succ m =>
    have hf0 : (c ∘ cubeReflect i) ∘ faceEmbed i 0 = c ∘ faceEmbed i 1 :=
      funext fun w ↦ congrArg c (cubeReflect_faceEmbed_self i 0 w)
    have hf1 : (c ∘ cubeReflect i) ∘ faceEmbed i 1 = c ∘ faceEmbed i 0 :=
      funext fun w ↦ congrArg c (cubeReflect_faceEmbed_self i 1 w)
    rw [alternatingCubeSum_faceEmbed i (c ∘ cubeReflect i), hf0, hf1,
      alternatingCubeSum_faceEmbed i c, neg_sub]

/-- If a cube map $c : \{0,1\}^n \to A$ is invariant under some coordinate reflection $r_i$, then
$w(c) = 0$. -/
theorem alternatingCubeSum_eq_zero_of_comp_cubeReflect_eq {n : ℕ} {A : Type*} [AddCommGroup A]
    {c : Cube n → A} {i : Fin n} (hc : c = c ∘ cubeReflect i) :
    alternatingCubeSum c = 0 := by
  cases n with
  | zero => exact i.elim0
  | succ m =>
    have hfaces : c ∘ faceEmbed i 0 = c ∘ faceEmbed i 1 := funext fun w ↦ by
      have hw := congrFun hc (faceEmbed i 0 w)
      simpa [Function.comp_apply, cubeReflect_faceEmbed_self] using hw
    exact (alternatingCubeSum_eq_zero_iff_faceEmbed i c).mpr (congrArg alternatingCubeSum hfaces)

/-- If $\phi : \{0,1\}^m \to \{0,1\}^n$ is a non-injective morphism in $\mathcal{N}$, then
$w(f \circ \phi) = 0$ for every function $f : \{0,1\}^n \to A$. -/
theorem alternatingCubeSum_comp_eq_zero_of_not_injective {m n : ℕ} {A : Type*} [AddCommGroup A]
    (f : Cube n → A) {ϕ : Cube m → Cube n}
    (hϕ : IsNilspaceCubeMorphism ϕ) (hinj : ¬ Function.Injective ϕ) :
    alternatingCubeSum (f ∘ ϕ) = 0 := by
  rcases injective_or_exists_comp_cubeReflect_eq hϕ with h | ⟨i, hi⟩
  · exact absurd h hinj
  · refine alternatingCubeSum_eq_zero_of_comp_cubeReflect_eq (i := i) ?_
    rw [Function.comp_assoc, ← hi]

/-! ### The cube subgroups $V(A, n, k)$ and $V'(A, n, k)$ -/

/-- The subgroup $V(A, n, k) \le A^{\{0,1\}^n}$ generated by all functions $f \circ \phi$ with
$m \le k$, $f : \{0,1\}^m \to A$, and $\phi \in \mathrm{hom}_{\mathcal{N}}(\{0,1\}^n, \{0,1\}^m)$.
-/
def genCubeSubgroup (A : Type*) [AddCommGroup A] (n k : ℕ) : AddSubgroup (Cube n → A) :=
  AddSubgroup.closure {g : Cube n → A |
    ∃ m ≤ k, ∃ (f : Cube m → A) (ϕ : Cube n → Cube m), IsNilspaceCubeMorphism ϕ ∧ g = f ∘ ϕ}

/-- Unfolding formula for `genCubeSubgroup`. -/
theorem genCubeSubgroup_def (A : Type*) [AddCommGroup A] (n k : ℕ) :
    genCubeSubgroup A n k = AddSubgroup.closure {g : Cube n → A |
      ∃ m ≤ k, ∃ (f : Cube m → A) (ϕ : Cube n → Cube m),
        IsNilspaceCubeMorphism ϕ ∧ g = f ∘ ϕ} := rfl

/-- Every composite $f \circ \phi$ factoring through $\{0,1\}^m$ ($m \le k$) along a morphism
$\phi \in \mathcal{N}$ belongs to `genCubeSubgroup A n k`. -/
theorem comp_mem_genCubeSubgroup {A : Type*} [AddCommGroup A] {n m k : ℕ} (hmk : m ≤ k)
    (f : Cube m → A) {ϕ : Cube n → Cube m} (hϕ : IsNilspaceCubeMorphism ϕ) :
    f ∘ ϕ ∈ genCubeSubgroup A n k :=
  AddSubgroup.subset_closure ⟨m, hmk, f, ϕ, hϕ, rfl⟩

/-- Every constant map $\{0,1\}^n \to A$ belongs to `genCubeSubgroup A n k`. -/
theorem const_mem_genCubeSubgroup {A : Type*} [AddCommGroup A] (n k : ℕ) (a : A) :
    Function.const (Cube n) a ∈ genCubeSubgroup A n k :=
  comp_mem_genCubeSubgroup (Nat.zero_le k) (fun _ : Cube 0 ↦ a)
    (isNilspaceCubeMorphism_const n (cubeZero 0))

/-- Monotonicity of $V(A, n, k)$ in the degree bound $k$. -/
theorem genCubeSubgroup_mono {A : Type*} [AddCommGroup A] {n k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    genCubeSubgroup A n k₁ ≤ genCubeSubgroup A n k₂ :=
  AddSubgroup.closure_mono fun _ ⟨m, hmk, f, ϕ, hϕ, hg⟩ ↦ ⟨m, hmk.trans hk, f, ϕ, hϕ, hg⟩

/-- The subgroup $V'(A, n, k) \le A^{\{0,1\}^n}$ consisting of all functions $f : \{0,1\}^n \to A$
whose simplicial restrictions satisfy $w(f \circ s_v) = 0$ whenever $h(v) \ge k + 1$. -/
def kerCubeSubgroup (A : Type*) [AddCommGroup A] (n k : ℕ) : AddSubgroup (Cube n → A) where
  carrier := {f : Cube n → A |
    ∀ v : Cube n, k + 1 ≤ cubeHeight v → alternatingCubeSum (f ∘ simplicialEmbed v) = 0}
  zero_mem' _ _ := alternatingCubeSum_zero
  add_mem' {f g} hf hg v hv := by
    change alternatingCubeSum (f ∘ simplicialEmbed v + g ∘ simplicialEmbed v) = 0
    rw [alternatingCubeSum_add, hf v hv, hg v hv, add_zero]
  neg_mem' {f} hf v hv := by
    change alternatingCubeSum (-(f ∘ simplicialEmbed v)) = 0
    rw [alternatingCubeSum_neg, hf v hv, neg_zero]

/-- Membership criterion for `kerCubeSubgroup A n k`. -/
@[simp, grind =]
theorem mem_kerCubeSubgroup_iff {A : Type*} [AddCommGroup A] {n k : ℕ} {f : Cube n → A} :
    f ∈ kerCubeSubgroup A n k ↔
      ∀ v : Cube n, k + 1 ≤ cubeHeight v → alternatingCubeSum (f ∘ simplicialEmbed v) = 0 :=
  Iff.rfl

/-- Monotonicity of $V'(A, n, k)$ in the degree bound $k$. -/
theorem kerCubeSubgroup_mono {A : Type*} [AddCommGroup A] {n k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    kerCubeSubgroup A n k₁ ≤ kerCubeSubgroup A n k₂ :=
  fun _ hf v hv ↦ hf v (Nat.add_le_add_right hk 1 |>.trans hv)

/-- Inclusion $V(A, n, k) \subseteq V'(A, n, k)$: every function generated by morphisms into cubes
of dimension at most $k$ has vanishing alternating sum on all simplices of height $\ge k + 1$. -/
theorem genCubeSubgroup_le_kerCubeSubgroup (A : Type*) [AddCommGroup A] (n k : ℕ) :
    genCubeSubgroup A n k ≤ kerCubeSubgroup A n k := by
  rw [genCubeSubgroup_def, AddSubgroup.closure_le]
  rintro _ ⟨m, hmk, f, ϕ, hϕ, rfl⟩ v hv
  have hcomp : IsNilspaceCubeMorphism (ϕ ∘ simplicialEmbed v) :=
    hϕ.comp (isGroupspaceCubeMorphism_simplicialEmbed v).isNilspaceCubeMorphism
  have hnot_inj : ¬ Function.Injective (ϕ ∘ simplicialEmbed v) := fun hinj ↦ by
    have hcard := Fintype.card_le_of_injective (ϕ ∘ simplicialEmbed v) hinj
    simp only [Fintype.card_fun, Fintype.card_fin] at hcard
    have hle : cubeHeight v ≤ m := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hcard
    omega
  rw [Function.comp_assoc]
  exact alternatingCubeSum_comp_eq_zero_of_not_injective f hcomp hnot_inj

/-- Unique determination on $\{0,1\}^n_k$: if $f, g \in V'(A, n, k)$ agree on all vertices of
height at most $k$, then $f = g$. -/
theorem eq_of_mem_kerCubeSubgroup_of_eq_on_height_le {A : Type*} [AddCommGroup A] {n k : ℕ}
    {f g : Cube n → A} (hf : f ∈ kerCubeSubgroup A n k) (hg : g ∈ kerCubeSubgroup A n k)
    (heq : ∀ v : Cube n, cubeHeight v ≤ k → f v = g v) :
    f = g := by
  have h_ind : ∀ (d : ℕ) (v : Cube n), cubeHeight v = d → f v = g v := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro v hvd
      by_cases hdk : d ≤ k
      · exact heq v (hvd ▸ hdk)
      · have hvk : k + 1 ≤ cubeHeight v := by omega
        have hdiff := alternatingCubeSum_sub_eq_of_eq_of_ne
          (f := f ∘ simplicialEmbed v) (g := g ∘ simplicialEmbed v)
          (cubeOne (cubeHeight v)) fun w hw ↦ by
            have hlt : cubeHeight w < d := by
              rw [← hvd]
              exact ne_cubeOne_iff_cubeHeight_lt.mp hw
            exact ih (cubeHeight w) hlt (simplicialEmbed v w) (cubeHeight_simplicialEmbed v w)
        rw [hf v hvk, hg v hvk, sub_self] at hdiff
        simp only [Function.comp_apply, simplicialEmbed_cubeOne, cubeHeight_cubeOne] at hdiff
        exact sub_eq_zero.mp (neg_one_pow_zsmul_eq_zero.mp hdiff.symm)
  exact funext fun v ↦ h_ind (cubeHeight v) v rfl

/-- Variant of `eq_of_mem_kerCubeSubgroup_of_eq_on_height_le` stated using `CubeAtMost n k`. -/
theorem eq_of_mem_kerCubeSubgroup_of_eq_on_cubeAtMost {A : Type*} [AddCommGroup A] {n k : ℕ}
    {f g : Cube n → A} (hf : f ∈ kerCubeSubgroup A n k) (hg : g ∈ kerCubeSubgroup A n k)
    (heq : ∀ v : CubeAtMost n k, f v.1 = g v.1) :
    f = g :=
  eq_of_mem_kerCubeSubgroup_of_eq_on_height_le hf hg fun v hv ↦ heq ⟨v, hv⟩

private lemma subcoordProj_eq_cubeOne_iff {n : ℕ} (T : Finset (Fin n)) (w : Cube n) :
    subcoordProj T w = cubeOne #T ↔ T ⊆ cubeSupport w := by
  constructor
  · intro h j hj
    let iso := T.orderIsoOfFin rfl
    let i : Fin #T := iso.symm ⟨j, hj⟩
    have hi : T.orderEmbOfFin rfl i = j := by
      change (iso (iso.symm ⟨j, hj⟩) : Fin n) = j
      simp
    have hw := congrFun h i
    rw [subcoordProj_apply, hi, cubeOne_apply] at hw
    exact mem_cubeSupport.mpr hw
  · intro hsub
    funext i
    rw [subcoordProj_apply, cubeOne_apply, ← mem_cubeSupport]
    exact hsub (Finset.orderEmbOfFin_mem T rfl i)

private def supportConeIndicator {n : ℕ} {A : Type*} [Zero A] (v : Cube n) (a : A) : Cube n → A :=
  (fun u : Cube #(cubeSupport v) ↦ if u = cubeOne #(cubeSupport v) then a else 0) ∘
    subcoordProj (cubeSupport v)

private lemma supportConeIndicator_mem_genCubeSubgroup {A : Type*} [AddCommGroup A] {n k : ℕ}
    {v : Cube n} (hv : cubeHeight v ≤ k) (a : A) :
    supportConeIndicator v a ∈ genCubeSubgroup A n k :=
  comp_mem_genCubeSubgroup ((cubeHeight_eq_card_cubeSupport v).symm.trans_le hv) _
    (isGroupspaceCubeMorphism_subcoordProj (cubeSupport v)).isNilspaceCubeMorphism

private lemma supportConeIndicator_apply_self {n : ℕ} {A : Type*} [Zero A] (v : Cube n) (a : A) :
    supportConeIndicator v a v = a := by
  have h1 : subcoordProj (cubeSupport v) v = cubeOne #(cubeSupport v) :=
    (subcoordProj_eq_cubeOne_iff (cubeSupport v) v).mpr Finset.Subset.rfl
  simp [supportConeIndicator, h1]

private lemma supportConeIndicator_apply_of_lt {n : ℕ} {A : Type*} [Zero A] {v w : Cube n} (a : A)
    (h : cubeHeight w < cubeHeight v) :
    supportConeIndicator v a w = 0 := by
  have hne : subcoordProj (cubeSupport v) w ≠ cubeOne #(cubeSupport v) := fun heq ↦ by
    have hsub := (subcoordProj_eq_cubeOne_iff (cubeSupport v) w).mp heq
    have hle := Finset.card_le_card hsub
    rw [← cubeHeight_eq_card_cubeSupport, ← cubeHeight_eq_card_cubeSupport] at hle
    omega
  simp [supportConeIndicator, hne]

private lemma supportConeIndicator_apply_of_eq_height_of_ne {n : ℕ} {A : Type*} [Zero A]
    {v w : Cube n} (a : A) (hh : cubeHeight w = cubeHeight v) (hne : w ≠ v) :
    supportConeIndicator v a w = 0 := by
  have hne1 : subcoordProj (cubeSupport v) w ≠ cubeOne #(cubeSupport v) := fun heq ↦ by
    have hsub := (subcoordProj_eq_cubeOne_iff (cubeSupport v) w).mp heq
    have hcard : #(cubeSupport w) ≤ #(cubeSupport v) := by
      rw [← cubeHeight_eq_card_cubeSupport, ← cubeHeight_eq_card_cubeSupport, hh]
    have hsupp := Finset.eq_of_subset_of_card_le hsub hcard
    exact hne (cubeSupport_inj.mp hsupp).symm
  simp [supportConeIndicator, hne1]

/-- Every function $f : \{0,1\}^n_k \to A$ on vertices of height at most $k$ extends to an element
$g \in V(A, n, k)$. -/
theorem exists_mem_genCubeSubgroup_eq_on_cubeAtMost {A : Type*} [AddCommGroup A] {n k : ℕ}
    (f : CubeAtMost n k → A) :
    ∃ g ∈ genCubeSubgroup A n k, ∀ v : CubeAtMost n k, g v.1 = f v := by
  let fTot : Cube n → A := fun v ↦ if hv : cubeHeight v ≤ k then f ⟨v, hv⟩ else 0
  have h_rec : ∀ i : ℕ, i ≤ k →
      ∃ g ∈ genCubeSubgroup A n k, ∀ w : Cube n, cubeHeight w ≤ i → g w = fTot w := by
    intro i
    induction i with
    | zero =>
      intro _
      refine ⟨supportConeIndicator (cubeZero n) (fTot (cubeZero n)),
        supportConeIndicator_mem_genCubeSubgroup (by simp) _, fun w hw ↦ ?_⟩
      have hw0 : w = cubeZero n := cubeHeight_eq_zero.mp (Nat.eq_zero_of_le_zero hw)
      subst hw0
      exact supportConeIndicator_apply_self (cubeZero n) _
    | succ i ih =>
      intro hik
      obtain ⟨g₀, hg₀_mem, hg₀_eq⟩ := ih (Nat.le_of_succ_le hik)
      let slice : Finset (Cube n) := Finset.univ.filter (fun v ↦ cubeHeight v = i + 1)
      let g₁ : Cube n → A :=
        g₀ + ∑ v ∈ slice, supportConeIndicator v (fTot v - g₀ v)
      have hg₁_mem : g₁ ∈ genCubeSubgroup A n k := by
        refine AddSubgroup.add_mem _ hg₀_mem (AddSubgroup.sum_mem _ fun v hv ↦ ?_)
        have hv_eq : cubeHeight v = i + 1 := (Finset.mem_filter.mp hv).2
        exact supportConeIndicator_mem_genCubeSubgroup (hv_eq.trans_le hik) _
      refine ⟨g₁, hg₁_mem, fun w hw ↦ ?_⟩
      have hsum_eval : (∑ v ∈ slice, supportConeIndicator v (fTot v - g₀ v)) w =
          ∑ v ∈ slice, supportConeIndicator v (fTot v - g₀ v) w :=
        map_sum (Pi.evalAddMonoidHom (fun _ ↦ A) w) _ slice
      rcases lt_or_eq_of_le hw with hlt | heq
      · have hle_i : cubeHeight w ≤ i := Nat.lt_succ_iff.mp hlt
        have hzero : ∑ v ∈ slice, supportConeIndicator v (fTot v - g₀ v) w = 0 := by
          refine Finset.sum_eq_zero fun v hv ↦ ?_
          have hv_eq : cubeHeight v = i + 1 := (Finset.mem_filter.mp hv).2
          exact supportConeIndicator_apply_of_lt _ (by omega)
        simp [g₁, hsum_eval, hzero, hg₀_eq w hle_i]
      · have hw_mem : w ∈ slice := Finset.mem_filter.mpr ⟨Finset.mem_univ w, heq⟩
        have hsingle : ∑ v ∈ slice, supportConeIndicator v (fTot v - g₀ v) w = fTot w - g₀ w := by
          rw [Finset.sum_eq_single w]
          · exact supportConeIndicator_apply_self w _
          · intro v hv hvw
            have hv_eq : cubeHeight v = i + 1 := (Finset.mem_filter.mp hv).2
            exact supportConeIndicator_apply_of_eq_height_of_ne _ (heq.trans hv_eq.symm) hvw.symm
          · intro hnot
            exact absurd hw_mem hnot
        simp [g₁, hsum_eval, hsingle]
  obtain ⟨g, hg_mem, hg_eq⟩ := h_rec k le_rfl
  refine ⟨g, hg_mem, fun v ↦ ?_⟩
  simpa [fTot, v.2] using hg_eq v.1 v.2

/-- Equality of the simplicial-kernel and morphism-generated cube subgroups:
$V'(A, n, k) = V(A, n, k)$. -/
theorem kerCubeSubgroup_eq_genCubeSubgroup (A : Type*) [AddCommGroup A] (n k : ℕ) :
    kerCubeSubgroup A n k = genCubeSubgroup A n k := by
  refine le_antisymm (fun f hf ↦ ?_) (genCubeSubgroup_le_kerCubeSubgroup A n k)
  obtain ⟨g, hg_gen, hgf⟩ :=
    exists_mem_genCubeSubgroup_eq_on_cubeAtMost (fun v : CubeAtMost n k ↦ f v.1)
  have hg_ker : g ∈ kerCubeSubgroup A n k := genCubeSubgroup_le_kerCubeSubgroup A n k hg_gen
  have heq : f = g := eq_of_mem_kerCubeSubgroup_of_eq_on_cubeAtMost hf hg_ker fun v ↦ (hgf v).symm
  rwa [heq]

/-- For $n \le k$, every map $\{0,1\}^n \to A$ belongs to $V'(A, n, k)$. -/
theorem kerCubeSubgroup_eq_top_of_le (A : Type*) [AddCommGroup A] {n k : ℕ} (hnk : n ≤ k) :
    kerCubeSubgroup A n k = ⊤ := by
  rw [eq_top_iff]
  intro f _ v hv
  have hle := cubeHeight_le v
  omega

/-- In dimension $k + 1$, a map $c : \{0,1\}^{k+1} \to A$ lies in $V'(A, k + 1, k)$ if and only if
$w(c) = 0$. -/
theorem mem_kerCubeSubgroup_succ_iff (A : Type*) [AddCommGroup A] (k : ℕ)
    (c : Cube (k + 1) → A) :
    c ∈ kerCubeSubgroup A (k + 1) k ↔ alternatingCubeSum c = 0 := by
  constructor
  · intro hc
    have h1 := hc (cubeOne (k + 1)) (by simp)
    rwa [alternatingCubeSum_comp_simplicialEmbed_cubeOne] at h1
  · intro hc v hv
    have hle := cubeHeight_le v
    have hv_eq : v = cubeOne (k + 1) := eq_cubeOne_iff_cubeHeight_eq.mpr (by omega)
    subst hv_eq
    rwa [alternatingCubeSum_comp_simplicialEmbed_cubeOne]

/-! ### Higher-degree abelian cube structure $\mathcal{D}_k(A)$ and uniqueness -/

/-- The $k$-th degree cube structure $\mathcal{D}_k(A)$ on an additive commutative group $A$,
defined by $C^n(\mathcal{D}_k(A)) = V'(A, n, k) = V(A, n, k)$. -/
def higherDegreeStruct (A : Type*) [AddCommGroup A] (k : ℕ) : CubeStructure A where
  cubes n := (kerCubeSubgroup A n k : Set (Cube n → A))

/-- Unfolding formula for `higherDegreeStruct`. -/
theorem higherDegreeStruct_def (A : Type*) [AddCommGroup A] (k : ℕ) :
    higherDegreeStruct A k =
      { cubes := fun n ↦ (kerCubeSubgroup A n k : Set (Cube n → A)) } := rfl

/-- Membership in $C^n(\mathcal{D}_k(A))$ is membership in `kerCubeSubgroup A n k`. -/
@[simp, grind =]
theorem mem_higherDegreeStruct_cubes_iff {A : Type*} [AddCommGroup A] {k n : ℕ}
    {c : Cube n → A} :
    c ∈ (higherDegreeStruct A k).cubes n ↔ c ∈ kerCubeSubgroup A n k := Iff.rfl

/-- Membership in $C^n(\mathcal{D}_k(A))$ is equivalent to membership in `genCubeSubgroup A n k`. -/
theorem mem_higherDegreeStruct_cubes_iff_mem_genCubeSubgroup {A : Type*} [AddCommGroup A]
    {k n : ℕ} {c : Cube n → A} :
    c ∈ (higherDegreeStruct A k).cubes n ↔ c ∈ genCubeSubgroup A n k := by
  rw [mem_higherDegreeStruct_cubes_iff, kerCubeSubgroup_eq_genCubeSubgroup]

/-- The zero cube belongs to $C^n(\mathcal{D}_k(A))$. -/
theorem zero_mem_higherDegreeStruct_cubes (A : Type*) [AddCommGroup A] (k n : ℕ) :
    (0 : Cube n → A) ∈ (higherDegreeStruct A k).cubes n :=
  (kerCubeSubgroup A n k).zero_mem

/-- Every constant map $\{0,1\}^n \to A$ belongs to $C^n(\mathcal{D}_k(A))$. -/
theorem const_mem_higherDegreeStruct_cubes {A : Type*} [AddCommGroup A] (k n : ℕ) (a : A) :
    Function.const (Cube n) a ∈ (higherDegreeStruct A k).cubes n :=
  mem_higherDegreeStruct_cubes_iff_mem_genCubeSubgroup.mpr (const_mem_genCubeSubgroup n k a)

/-- Closure of $C^n(\mathcal{D}_k(A))$ under pointwise addition. -/
theorem add_mem_higherDegreeStruct_cubes {A : Type*} [AddCommGroup A] {k n : ℕ}
    {c₁ c₂ : Cube n → A} (hc₁ : c₁ ∈ (higherDegreeStruct A k).cubes n)
    (hc₂ : c₂ ∈ (higherDegreeStruct A k).cubes n) :
    c₁ + c₂ ∈ (higherDegreeStruct A k).cubes n :=
  (kerCubeSubgroup A n k).add_mem hc₁ hc₂

/-- Closure of $C^n(\mathcal{D}_k(A))$ under pointwise negation. -/
theorem neg_mem_higherDegreeStruct_cubes {A : Type*} [AddCommGroup A] {k n : ℕ}
    {c : Cube n → A} (hc : c ∈ (higherDegreeStruct A k).cubes n) :
    -c ∈ (higherDegreeStruct A k).cubes n :=
  (kerCubeSubgroup A n k).neg_mem hc

/-- Closure of $C^n(\mathcal{D}_k(A))$ under pointwise subtraction. -/
theorem sub_mem_higherDegreeStruct_cubes {A : Type*} [AddCommGroup A] {k n : ℕ}
    {c₁ c₂ : Cube n → A} (hc₁ : c₁ ∈ (higherDegreeStruct A k).cubes n)
    (hc₂ : c₂ ∈ (higherDegreeStruct A k).cubes n) :
    c₁ - c₂ ∈ (higherDegreeStruct A k).cubes n :=
  (kerCubeSubgroup A n k).sub_mem hc₁ hc₂

/-- Monotonicity of $C^n(\mathcal{D}_k(A))$ in the degree $k$. -/
theorem higherDegreeStruct_cubes_mono {A : Type*} [AddCommGroup A] {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (n : ℕ) :
    (higherDegreeStruct A k₁).cubes n ⊆ (higherDegreeStruct A k₂).cubes n :=
  kerCubeSubgroup_mono hk

/-- For every $n \le k$, $C^n(\mathcal{D}_k(A)) = A^{\{0,1\}^n}$ contains all $n$-cubes. -/
theorem higherDegreeStruct_cubes_eq_univ_of_le (A : Type*) [AddCommGroup A] {n k : ℕ}
    (hnk : n ≤ k) :
    (higherDegreeStruct A k).cubes n = Set.univ := by
  ext c
  simp [kerCubeSubgroup_eq_top_of_le A hnk]

/-- Explicit characterization of $(k+1)$-cubes in $\mathcal{D}_k(A)$:
$c \in C^{k+1}(\mathcal{D}_k(A))$ if and only if $w(c) = 0$. -/
theorem mem_higherDegreeStruct_cubes_succ_iff (A : Type*) [AddCommGroup A] (k : ℕ)
    (c : Cube (k + 1) → A) :
    c ∈ (higherDegreeStruct A k).cubes (k + 1) ↔ alternatingCubeSum c = 0 :=
  mem_kerCubeSubgroup_succ_iff A k c

/-- Presheaf closure of $\mathcal{D}_k(A)$ under all cube morphisms in $\mathcal{N}$. -/
theorem presheaf_higherDegreeStruct {A : Type*} [AddCommGroup A] {k n m : ℕ}
    {ϕ : Cube n → Cube m} {c : Cube m → A}
    (hϕ : IsNilspaceCubeMorphism ϕ) (hc : c ∈ (higherDegreeStruct A k).cubes m) :
    c ∘ ϕ ∈ (higherDegreeStruct A k).cubes n := by
  rw [mem_higherDegreeStruct_cubes_iff_mem_genCubeSubgroup] at hc ⊢
  induction hc using AddSubgroup.closure_induction with
  | mem g hg =>
    rcases hg with ⟨d, hdk, f, ψ, hψ, rfl⟩
    exact comp_mem_genCubeSubgroup hdk f (hψ.comp hϕ)
  | zero => exact (genCubeSubgroup A n k).zero_mem
  | add g₁ g₂ _ _ ih₁ ih₂ => exact (genCubeSubgroup A n k).add_mem ih₁ ih₂
  | neg g _ ih => exact (genCubeSubgroup A n k).neg_mem ih

private def removeCoord {m : ℕ} (i : Fin (m + 1)) (y : Cube (m + 1)) : Cube m :=
  fun r ↦ y (i.succAbove r)

private lemma isNilspaceCubeMorphism_removeCoord {m : ℕ} (i : Fin (m + 1)) :
    IsNilspaceCubeMorphism (removeCoord i) :=
  fun r ↦ Or.inr ⟨i.succAbove r, Or.inl rfl⟩

private lemma faceEmbed_zero_removeCoord {m : ℕ} (i : Fin (m + 1)) {y : Cube (m + 1)}
    (hy : y i = 0) :
    faceEmbed i 0 (removeCoord i y) = y := by
  funext r
  by_cases hri : r = i
  · subst hri
    simp [hy]
  · obtain ⟨s, rfl⟩ := Fin.exists_succAbove_eq hri
    simp [removeCoord]

/-- Corner completion for $\mathcal{D}_k(A)$: every valid corner on $\{0,1\}^n_*$ extends to a cube
in $C^n(\mathcal{D}_k(A))$. -/
theorem completion_higherDegreeStruct (A : Type*) [AddCommGroup A] (k n : ℕ)
    (f : CornerDomain n → A) (hf : IsCorner (higherDegreeStruct A k) n f) :
    ∃ c ∈ (higherDegreeStruct A k).cubes n, ∀ v : CornerDomain n, c v.1 = f v := by
  cases n with
  | zero =>
    exact ⟨0, zero_mem_higherDegreeStruct_cubes A k 0, fun v ↦ isEmptyElim v⟩
  | succ m =>
    let c₀ : Cube (m + 1) → A :=
      fun v ↦ if hv : v ≠ cubeOne (m + 1) then f ⟨v, hv⟩ else 0
    let c : Cube (m + 1) → A :=
      Function.update c₀ (cubeOne (m + 1)) (-((-1 : ℤ) ^ (m + 1) • alternatingCubeSum c₀))
    have hc_ext : ∀ v : CornerDomain (m + 1), c v.1 = f v := fun v ↦ by
      simp [c, c₀, v.2]
    have hc_sum : alternatingCubeSum c = 0 := by
      have hc₀_one : c₀ (cubeOne (m + 1)) = 0 := by simp [c₀]
      rw [alternatingCubeSum_update, cubeHeight_cubeOne, hc₀_one, sub_zero, smul_neg,
        neg_one_pow_zsmul_cancel, add_neg_cancel]
    refine ⟨c, ?_, hc_ext⟩
    intro v hv
    by_cases hv_one : v = cubeOne (m + 1)
    · subst hv_one
      rwa [alternatingCubeSum_comp_simplicialEmbed_cubeOne]
    · obtain ⟨i, hi⟩ := ne_cubeOne_iff_exists_eq_zero.mp hv_one
      have hi_not : i ∉ cubeSupport v := notMem_cubeSupport.mpr hi
      let ψ : Cube (cubeHeight v) → Cube m := removeCoord i ∘ simplicialEmbed v
      have hψ : IsNilspaceCubeMorphism ψ :=
        (isNilspaceCubeMorphism_removeCoord i).comp
          (isGroupspaceCubeMorphism_simplicialEmbed v).isNilspaceCubeMorphism
      have hface_mem : c ∘ faceEmbed i 0 ∈ (higherDegreeStruct A k).cubes m := by
        have heq : c ∘ faceEmbed i 0 =
            fun w : Cube m ↦ f ⟨faceEmbed i 0 w, faceEmbed_zero_ne_cubeOne i w⟩ :=
          funext fun w ↦ hc_ext ⟨faceEmbed i 0 w, faceEmbed_zero_ne_cubeOne i w⟩
        rw [heq]
        exact hf i
      have hcomp_eq : c ∘ simplicialEmbed v = (c ∘ faceEmbed i 0) ∘ ψ := funext fun u ↦ by
        have hu0 : simplicialEmbed v u i = 0 := simplicialEmbed_apply_of_notMem u hi_not
        exact congrArg c (faceEmbed_zero_removeCoord i hu0).symm
      have hmem_sub : c ∘ simplicialEmbed v ∈ (higherDegreeStruct A k).cubes (cubeHeight v) := by
        rw [hcomp_eq]
        exact presheaf_higherDegreeStruct hψ hface_mem
      have htop := hmem_sub (cubeOne (cubeHeight v)) (by simpa using hv)
      rwa [alternatingCubeSum_comp_simplicialEmbed_cubeOne] at htop

/-- For every abelian group $A$ and $k \ge 1$, the cube structure $\mathcal{D}_k(A)$ is a nilspace.
-/
theorem isNilspace_higherDegreeStruct (A : Type*) [AddCommGroup A] {k : ℕ} (hk : 1 ≤ k) :
    IsNilspace (higherDegreeStruct A k) where
  presheaf _ _ _ _ hϕ hc := presheaf_higherDegreeStruct hϕ hc
  ergodicity := higherDegreeStruct_cubes_eq_univ_of_le A hk
  completion := completion_higherDegreeStruct A k

/-- For every abelian group $A$ and $k \ge 1$, $\mathcal{D}_k(A)$ is a groupspace. -/
theorem isGroupspace_higherDegreeStruct (A : Type*) [AddCommGroup A] {k : ℕ} (hk : 1 ≤ k) :
    IsGroupspace (higherDegreeStruct A k) :=
  (isNilspace_higherDegreeStruct A hk).isGroupspace

/-- Any cube structure on $A$ whose $(k+1)$-cubes are characterized by $w(c) = 0$ is $k$-step. -/
theorem isKStep_of_cubes_succ_iff_alternatingCubeSum_eq_zero {A : Type*} [AddCommGroup A]
    {C : CubeStructure A} {k : ℕ}
    (hc : ∀ c : Cube (k + 1) → A, c ∈ C.cubes (k + 1) ↔ alternatingCubeSum c = 0) :
    IsKStep k C := by
  intro c₁ c₂ hc₁ hc₂ heq
  have hdiff := alternatingCubeSum_sub_eq_of_eq_of_ne (f := c₁) (g := c₂) (cubeOne (k + 1))
    fun v hv ↦ heq ⟨v, hv⟩
  rw [(hc c₁).mp hc₁, (hc c₂).mp hc₂, sub_self, cubeHeight_cubeOne] at hdiff
  have hone : c₁ (cubeOne (k + 1)) = c₂ (cubeOne (k + 1)) :=
    sub_eq_zero.mp (neg_one_pow_zsmul_eq_zero.mp hdiff.symm)
  funext v
  by_cases hv : v = cubeOne (k + 1)
  · exact hv ▸ hone
  · exact heq ⟨v, hv⟩

/-- For every abelian group $A$ and $k \in \mathbb{N}$, $\mathcal{D}_k(A)$ is $k$-step. -/
theorem isKStep_higherDegreeStruct (A : Type*) [AddCommGroup A] (k : ℕ) :
    IsKStep k (higherDegreeStruct A k) :=
  isKStep_of_cubes_succ_iff_alternatingCubeSum_eq_zero (mem_higherDegreeStruct_cubes_succ_iff A k)

/-- For every abelian group $A$ and $k \in \mathbb{N}$, $\mathcal{D}_k(A)$ is $k$-ergodic. -/
theorem isKErgodic_higherDegreeStruct (A : Type*) [AddCommGroup A] (k : ℕ) :
    IsKErgodic k (higherDegreeStruct A k) :=
  higherDegreeStruct_cubes_eq_univ_of_le A le_rfl

/-- For a nontrivial abelian group $A$, $\mathcal{D}_k(A)$ is not $(k+1)$-ergodic. -/
theorem not_isKErgodic_succ_higherDegreeStruct {A : Type*} [AddCommGroup A] [Nontrivial A]
    (k : ℕ) :
    ¬ IsKErgodic (k + 1) (higherDegreeStruct A k) := by
  intro herg
  obtain ⟨a, ha⟩ := exists_ne (0 : A)
  let c : Cube (k + 1) → A := Function.update 0 (cubeZero (k + 1)) a
  have hc : c ∈ (higherDegreeStruct A k).cubes (k + 1) :=
    (isKErgodic_iff_forall (k + 1) (higherDegreeStruct A k)).mp herg c
  have hsum : alternatingCubeSum c = 0 := (mem_higherDegreeStruct_cubes_succ_iff A k c).mp hc
  rw [alternatingCubeSum_update] at hsum
  simp only [alternatingCubeSum_zero, cubeHeight_cubeZero, pow_zero, Pi.zero_apply, sub_zero,
    one_smul, zero_add] at hsum
  exact ha hsum

/-- For a nontrivial abelian group $A$, $\mathcal{D}_0(A)$ fails $1$-ergodicity and is therefore
not a groupspace. -/
theorem not_isGroupspace_higherDegreeStruct_zero {A : Type*} [AddCommGroup A] [Nontrivial A] :
    ¬ IsGroupspace (higherDegreeStruct A 0) :=
  fun hG ↦ not_isKErgodic_succ_higherDegreeStruct (A := A) 0 hG.isKErgodic_one

/-- Uniqueness among $k$-step groupspaces: any $k$-step groupspace `C` on $A$ ($k \ge 1$) satisfying
$c \in C^{k+1}(X) \iff w(c) = 0$ equals $\mathcal{D}_k(A)$. -/
theorem eq_higherDegreeStruct_of_isGroupspace_isKStep {A : Type*} [AddCommGroup A]
    {C : CubeStructure A} {k : ℕ} (hC : IsGroupspace C) (hkC : IsKStep k C) (hk : 1 ≤ k)
    (hc : ∀ c : Cube (k + 1) → A, c ∈ C.cubes (k + 1) ↔ alternatingCubeSum c = 0) :
    C = higherDegreeStruct A k := by
  refine eq_of_isGroupspace_isKStep_of_cubes_succ_eq hC (isGroupspace_higherDegreeStruct A hk)
    hkC (isKStep_higherDegreeStruct A k) ?_
  ext c
  rw [hc, mem_higherDegreeStruct_cubes_succ_iff]

/-- Uniqueness among groupspaces: any groupspace `C` on $A$ ($k \ge 1$) whose $(k+1)$-cubes are
characterized by $w(c) = 0$ is automatically $k$-step and equals $\mathcal{D}_k(A)$. -/
theorem eq_higherDegreeStruct_of_isGroupspace {A : Type*} [AddCommGroup A]
    {C : CubeStructure A} {k : ℕ} (hC : IsGroupspace C) (hk : 1 ≤ k)
    (hc : ∀ c : Cube (k + 1) → A, c ∈ C.cubes (k + 1) ↔ alternatingCubeSum c = 0) :
    C = higherDegreeStruct A k :=
  eq_higherDegreeStruct_of_isGroupspace_isKStep hC
    (isKStep_of_cubes_succ_iff_alternatingCubeSum_eq_zero hc) hk hc

/-- Uniqueness among nilspaces: any nilspace `C` on $A$ ($k \ge 1$) whose $(k+1)$-cubes are
characterized by $w(c) = 0$ equals $\mathcal{D}_k(A)$. -/
theorem eq_higherDegreeStruct_of_isNilspace {A : Type*} [AddCommGroup A]
    {C : CubeStructure A} {k : ℕ} (hC : IsNilspace C) (hk : 1 ≤ k)
    (hc : ∀ c : Cube (k + 1) → A, c ∈ C.cubes (k + 1) ↔ alternatingCubeSum c = 0) :
    C = higherDegreeStruct A k :=
  eq_higherDegreeStruct_of_isGroupspace hC.isGroupspace hk hc

/-- For every abelian group $A$ and integer $k \ge 1$, there exists a unique nilspace structure on
$A$ whose $(k+1)$-cubes are the maps $c : \{0,1\}^{k+1} \to A$ with $w(c) = 0$, namely
$\mathcal{D}_k(A)$. -/
theorem existsUnique_nilspace_cubes_succ_iff_alternatingCubeSum_eq_zero
    (A : Type*) [AddCommGroup A] {k : ℕ} (hk : 1 ≤ k) :
    ∃! C : CubeStructure A,
      IsNilspace C ∧
        ∀ c : Cube (k + 1) → A, c ∈ C.cubes (k + 1) ↔ alternatingCubeSum c = 0 :=
  ⟨higherDegreeStruct A k,
    ⟨isNilspace_higherDegreeStruct A hk, mem_higherDegreeStruct_cubes_succ_iff A k⟩,
    fun _ ⟨hN, hc⟩ ↦ eq_higherDegreeStruct_of_isNilspace hN hk hc⟩

/-! ### Functoriality and isomorphisms of $\mathcal{D}_k(A)$ -/

/-- Every additive group homomorphism $\varphi : A_1 \to+ A_2$ induces a groupspace morphism
$\mathcal{D}_k(A_1) \to \mathcal{D}_k(A_2)$. -/
theorem AddMonoidHom.isGroupspaceMorphism_higherDegreeStruct {A₁ A₂ : Type*}
    [AddCommGroup A₁] [AddCommGroup A₂] (φ : A₁ →+ A₂) (k : ℕ) :
    IsGroupspaceMorphism (higherDegreeStruct A₁ k) (higherDegreeStruct A₂ k) φ := by
  intro n c hc v hv
  have hcomp : (φ ∘ c) ∘ simplicialEmbed v = φ ∘ (c ∘ simplicialEmbed v) := rfl
  rw [hcomp, ← map_alternatingCubeSum, hc v hv, map_zero]

/-- Every additive affine group morphism $f : A_1 \to A_2$ induces a groupspace morphism
$\mathcal{D}_k(A_1) \to \mathcal{D}_k(A_2)$. -/
theorem IsAddAffineGroupHom.isGroupspaceMorphism_higherDegreeStruct {A₁ A₂ : Type*}
    [AddCommGroup A₁] [AddCommGroup A₂] {f : A₁ → A₂} (hf : IsAddAffineGroupHom f) (k : ℕ) :
    IsGroupspaceMorphism (higherDegreeStruct A₁ k) (higherDegreeStruct A₂ k) f := by
  obtain ⟨b, φ, hfb⟩ := isAddAffineGroupHom_iff_left.mp hf
  intro n c hc
  have heq : f ∘ c = Function.const (Cube n) b + φ ∘ c := funext fun v ↦ hfb (c v)
  rw [heq]
  exact add_mem_higherDegreeStruct_cubes (const_mem_higherDegreeStruct_cubes k n b)
    (AddMonoidHom.isGroupspaceMorphism_higherDegreeStruct φ k hc)

/-- An additive group isomorphism $e : A_1 \simeq+ A_2$ induces a groupspace isomorphism
$\mathcal{D}_k(A_1) \simeq \mathcal{D}_k(A_2)$. -/
def groupspaceIsoHigherDegreeOfAddEquiv {A₁ A₂ : Type*}
    [AddCommGroup A₁] [AddCommGroup A₂] (e : A₁ ≃+ A₂) (k : ℕ) :
    GroupspaceIso (higherDegreeStruct A₁ k) (higherDegreeStruct A₂ k) where
  toEquiv := e.toEquiv
  map_cubes n c := by
    refine ⟨fun hc ↦ ?_,
      fun hc ↦ AddMonoidHom.isGroupspaceMorphism_higherDegreeStruct e.toAddMonoidHom k hc⟩
    have hsymm := AddMonoidHom.isGroupspaceMorphism_higherDegreeStruct e.symm.toAddMonoidHom k hc
    have hcomp : (e.symm.toAddMonoidHom : A₂ → A₁) ∘ (e.toEquiv ∘ c) = c :=
      funext fun v ↦ e.symm_apply_apply (c v)
    rwa [hcomp] at hsymm

/-- Underlying bijection of `groupspaceIsoHigherDegreeOfAddEquiv e k`. -/
@[simp, grind =]
theorem groupspaceIsoHigherDegreeOfAddEquiv_toEquiv {A₁ A₂ : Type*}
    [AddCommGroup A₁] [AddCommGroup A₂] (e : A₁ ≃+ A₂) (k : ℕ) :
    (groupspaceIsoHigherDegreeOfAddEquiv e k).toEquiv = e.toEquiv := rfl

/-! ### Multiplicative higher-degree abelian structure $\mathcal{D}_k(Z)$ -/

/-- The $k$-th degree cube structure $\mathcal{D}_k(Z)$ on a multiplicative commutative group $Z$,
defined by transporting `higherDegreeStruct (Additive Z) k` along `Additive.ofMul`. -/
def mulHigherDegreeStruct (Z : Type*) [CommGroup Z] (k : ℕ) : CubeStructure Z where
  cubes n := {c : Cube n → Z |
    (fun v ↦ Additive.ofMul (c v)) ∈ (higherDegreeStruct (Additive Z) k).cubes n}

/-- Unfolding formula for `mulHigherDegreeStruct`. -/
theorem mulHigherDegreeStruct_def (Z : Type*) [CommGroup Z] (k : ℕ) :
    mulHigherDegreeStruct Z k =
      { cubes := fun n ↦ {c : Cube n → Z |
          (fun v ↦ Additive.ofMul (c v)) ∈ (higherDegreeStruct (Additive Z) k).cubes n} } := rfl

/-- Membership in $C^n(\mathcal{D}_k(Z))$ is membership of `Additive.ofMul ∘ c` in
`kerCubeSubgroup (Additive Z) n k`. -/
@[simp, grind =]
theorem mem_mulHigherDegreeStruct_cubes_iff {Z : Type*} [CommGroup Z] {k n : ℕ}
    {c : Cube n → Z} :
    c ∈ (mulHigherDegreeStruct Z k).cubes n ↔
      (fun v ↦ Additive.ofMul (c v)) ∈ kerCubeSubgroup (Additive Z) n k := Iff.rfl

/-- Canonical groupspace isomorphism $\mathcal{D}_k(Z) \simeq \mathcal{D}_k(\mathrm{Additive}\,Z)$
given by `Additive.ofMul`. -/
def groupspaceIsoMulHigherDegreeAdditive (Z : Type*) [CommGroup Z] (k : ℕ) :
    GroupspaceIso (mulHigherDegreeStruct Z k) (higherDegreeStruct (Additive Z) k) where
  toEquiv := Additive.ofMul
  map_cubes _ _ := Iff.rfl

/-- Underlying bijection of `groupspaceIsoMulHigherDegreeAdditive`. -/
@[simp, grind =]
theorem groupspaceIsoMulHigherDegreeAdditive_toEquiv (Z : Type*) [CommGroup Z] (k : ℕ) :
    (groupspaceIsoMulHigherDegreeAdditive Z k).toEquiv = Additive.ofMul := rfl

/-- The constant-one map belongs to $C^n(\mathcal{D}_k(Z))$. -/
theorem one_mem_mulHigherDegreeStruct_cubes (Z : Type*) [CommGroup Z] (k n : ℕ) :
    (1 : Cube n → Z) ∈ (mulHigherDegreeStruct Z k).cubes n :=
  (kerCubeSubgroup (Additive Z) n k).zero_mem

/-- Every constant map $\{0,1\}^n \to Z$ belongs to $C^n(\mathcal{D}_k(Z))$. -/
theorem const_mem_mulHigherDegreeStruct_cubes {Z : Type*} [CommGroup Z] (k n : ℕ) (z : Z) :
    Function.const (Cube n) z ∈ (mulHigherDegreeStruct Z k).cubes n :=
  const_mem_higherDegreeStruct_cubes (A := Additive Z) k n (Additive.ofMul z)

/-- Closure of $C^n(\mathcal{D}_k(Z))$ under pointwise multiplication. -/
theorem mul_mem_mulHigherDegreeStruct_cubes {Z : Type*} [CommGroup Z] {k n : ℕ}
    {c₁ c₂ : Cube n → Z} (hc₁ : c₁ ∈ (mulHigherDegreeStruct Z k).cubes n)
    (hc₂ : c₂ ∈ (mulHigherDegreeStruct Z k).cubes n) :
    c₁ * c₂ ∈ (mulHigherDegreeStruct Z k).cubes n :=
  (kerCubeSubgroup (Additive Z) n k).add_mem hc₁ hc₂

/-- Closure of $C^n(\mathcal{D}_k(Z))$ under pointwise inversion. -/
theorem inv_mem_mulHigherDegreeStruct_cubes {Z : Type*} [CommGroup Z] {k n : ℕ}
    {c : Cube n → Z} (hc : c ∈ (mulHigherDegreeStruct Z k).cubes n) :
    c⁻¹ ∈ (mulHigherDegreeStruct Z k).cubes n :=
  (kerCubeSubgroup (Additive Z) n k).neg_mem hc

/-- Pointwise inversion preserves and reflects membership in $C^n(\mathcal{D}_k(Z))$. -/
theorem inv_mem_mulHigherDegreeStruct_cubes_iff {Z : Type*} [CommGroup Z] {k n : ℕ}
    {c : Cube n → Z} :
    c⁻¹ ∈ (mulHigherDegreeStruct Z k).cubes n ↔ c ∈ (mulHigherDegreeStruct Z k).cubes n :=
  (kerCubeSubgroup (Additive Z) n k).neg_mem_iff

/-- Closure of $C^n(\mathcal{D}_k(Z))$ under pointwise division. -/
theorem div_mem_mulHigherDegreeStruct_cubes {Z : Type*} [CommGroup Z] {k n : ℕ}
    {c₁ c₂ : Cube n → Z} (hc₁ : c₁ ∈ (mulHigherDegreeStruct Z k).cubes n)
    (hc₂ : c₂ ∈ (mulHigherDegreeStruct Z k).cubes n) :
    c₁ / c₂ ∈ (mulHigherDegreeStruct Z k).cubes n :=
  (kerCubeSubgroup (Additive Z) n k).sub_mem hc₁ hc₂

/-- For $n \le k$, every map $\{0,1\}^n \to Z$ belongs to $C^n(\mathcal{D}_k(Z))$. -/
theorem mulHigherDegreeStruct_cubes_eq_univ_of_le (Z : Type*) [CommGroup Z] {n k : ℕ}
    (hnk : n ≤ k) :
    (mulHigherDegreeStruct Z k).cubes n = Set.univ := by
  ext c
  simp [kerCubeSubgroup_eq_top_of_le (Additive Z) hnk]

/-- Monotonicity of $C^n(\mathcal{D}_k(Z))$ in the degree $k$. -/
theorem mulHigherDegreeStruct_cubes_mono {Z : Type*} [CommGroup Z] {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    (n : ℕ) :
    (mulHigherDegreeStruct Z k₁).cubes n ⊆ (mulHigherDegreeStruct Z k₂).cubes n :=
  fun _ hc ↦ kerCubeSubgroup_mono (A := Additive Z) hk hc

/-- Presheaf closure of `mulHigherDegreeStruct Z k` under cube morphisms in $\mathcal{N}$. -/
theorem presheaf_mulHigherDegreeStruct {Z : Type*} [CommGroup Z] {k n m : ℕ}
    {ϕ : Cube n → Cube m} {c : Cube m → Z}
    (hϕ : IsNilspaceCubeMorphism ϕ) (hc : c ∈ (mulHigherDegreeStruct Z k).cubes m) :
    c ∘ ϕ ∈ (mulHigherDegreeStruct Z k).cubes n :=
  presheaf_higherDegreeStruct (A := Additive Z) hϕ hc

/-- For every commutative group $Z$ and $k \ge 1$, `mulHigherDegreeStruct Z k` is a nilspace. -/
theorem isNilspace_mulHigherDegreeStruct (Z : Type*) [CommGroup Z] {k : ℕ} (hk : 1 ≤ k) :
    IsNilspace (mulHigherDegreeStruct Z k) :=
  (groupspaceIsoMulHigherDegreeAdditive Z k).symm.isNilspace
    (isNilspace_higherDegreeStruct (Additive Z) hk)

/-- For every commutative group $Z$ and $k \ge 1$, `mulHigherDegreeStruct Z k` is a groupspace. -/
theorem isGroupspace_mulHigherDegreeStruct (Z : Type*) [CommGroup Z] {k : ℕ} (hk : 1 ≤ k) :
    IsGroupspace (mulHigherDegreeStruct Z k) :=
  (isNilspace_mulHigherDegreeStruct Z hk).isGroupspace

/-- For every commutative group $Z$ and $k \in \mathbb{N}$, `mulHigherDegreeStruct Z k` is $k$-step.
-/
theorem isKStep_mulHigherDegreeStruct (Z : Type*) [CommGroup Z] (k : ℕ) :
    IsKStep k (mulHigherDegreeStruct Z k) :=
  (groupspaceIsoMulHigherDegreeAdditive Z k).symm.isKStep
    (isKStep_higherDegreeStruct (Additive Z) k)

/-- For every commutative group $Z$ and $k \in \mathbb{N}$, `mulHigherDegreeStruct Z k` is
$k$-ergodic. -/
theorem isKErgodic_mulHigherDegreeStruct (Z : Type*) [CommGroup Z] (k : ℕ) :
    IsKErgodic k (mulHigherDegreeStruct Z k) :=
  mulHigherDegreeStruct_cubes_eq_univ_of_le Z le_rfl

/-- Every group homomorphism $\varphi : Z_1 \to^* Z_2$ between commutative groups induces a
groupspace morphism $\mathcal{D}_k(Z_1) \to \mathcal{D}_k(Z_2)$. -/
theorem MonoidHom.isGroupspaceMorphism_mulHigherDegreeStruct {Z₁ Z₂ : Type*}
    [CommGroup Z₁] [CommGroup Z₂] (φ : Z₁ →* Z₂) (k : ℕ) :
    IsGroupspaceMorphism (mulHigherDegreeStruct Z₁ k) (mulHigherDegreeStruct Z₂ k) φ :=
  fun _ _ hc ↦ AddMonoidHom.isGroupspaceMorphism_higherDegreeStruct φ.toAdditive k hc

/-- A multiplicative group isomorphism $e : Z_1 \simeq^* Z_2$ between commutative groups induces a
groupspace isomorphism $\mathcal{D}_k(Z_1) \simeq \mathcal{D}_k(Z_2)$. -/
def groupspaceIsoMulHigherDegreeOfMulEquiv {Z₁ Z₂ : Type*}
    [CommGroup Z₁] [CommGroup Z₂] (e : Z₁ ≃* Z₂) (k : ℕ) :
    GroupspaceIso (mulHigherDegreeStruct Z₁ k) (mulHigherDegreeStruct Z₂ k) :=
  ((groupspaceIsoMulHigherDegreeAdditive Z₁ k).trans
    (groupspaceIsoHigherDegreeOfAddEquiv e.toAdditive k)).trans
    (groupspaceIsoMulHigherDegreeAdditive Z₂ k).symm

/-- At degree $k = 1$, the higher-degree abelian structure $\mathcal{D}_1(Z)$ on a commutative group
$Z$ coincides with the general degree-one group structure `degreeOneStruct Z`. -/
@[simp]
theorem mulHigherDegreeStruct_one_eq_degreeOneStruct (Z : Type*) [CommGroup Z] :
    mulHigherDegreeStruct Z 1 = degreeOneStruct Z := by
  refine eq_of_isGroupspace_isKStep_of_cubes_succ_eq
    (isGroupspace_mulHigherDegreeStruct Z le_rfl) (isGroupspace_degreeOneStruct Z)
    (isKStep_mulHigherDegreeStruct Z 1) (isKStep_one_degreeOneStruct Z) ?_
  ext f
  rw [mem_mulHigherDegreeStruct_cubes_iff, mem_kerCubeSubgroup_succ_iff,
    alternatingCubeSum_two_dim, mem_degreeOneStruct_cubes_two_iff]
  change Additive.ofMul (f ![0, 0]) - Additive.ofMul (f ![1, 0]) +
      Additive.ofMul (f ![1, 1]) - Additive.ofMul (f ![0, 1]) = 0 ↔ _
  rw [sub_eq_add_neg, sub_eq_add_neg, ← ofMul_inv, ← ofMul_mul, ← ofMul_mul, ← ofMul_inv,
    ← ofMul_mul]
  exact ⟨fun h ↦ congrArg Additive.toMul h, fun h ↦ by rw [h, ofMul_one]⟩

/-- For every commutative group $Z$ and $k \ge 1$, every degree-one cube in $C^n(\mathcal{D}_1(Z))$
also belongs to $C^n(\mathcal{D}_k(Z))$. -/
theorem degreeOneStruct_cubes_subset_mulHigherDegreeStruct {Z : Type*} [CommGroup Z] {k : ℕ}
    (hk : 1 ≤ k) (n : ℕ) :
    (degreeOneStruct Z).cubes n ⊆ (mulHigherDegreeStruct Z k).cubes n := by
  rw [← mulHigherDegreeStruct_one_eq_degreeOneStruct Z]
  exact mulHigherDegreeStruct_cubes_mono hk n

/-! ### Continuous morphisms $\mathcal{D}_1(\mathbb{R}) \to \mathcal{D}_k(\mathbb{R})$ -/

private lemma sub_comp_faceEmbed_const_of_higherDegreeOne {n : ℕ}
    {c : Cube (n + 1) → ℝ} (hc : c ∈ (higherDegreeStruct ℝ 1).cubes (n + 1)) :
    ∃ h : ℝ, ∀ u : Cube n, c (faceEmbed 0 1 u) = c (faceEmbed 0 0 u) + h := by
  have hc_mul : (fun v ↦ Multiplicative.ofAdd (c v)) ∈
      (degreeOneStruct (Multiplicative ℝ)).cubes (n + 1) := by
    rw [← mulHigherDegreeStruct_one_eq_degreeOneStruct]
    exact hc
  obtain ⟨a₀, a, ha⟩ := hc_mul
  refine ⟨Multiplicative.toAdd (a 0), fun u ↦ ?_⟩
  have h1 := congrFun ha (faceEmbed 0 1 u)
  have h0 := congrFun ha (faceEmbed 0 0 u)
  have hprod : ∀ x : Fin 2,
      orderedProd (fun i : Fin (n + 1) ↦ a i ^ (faceEmbed 0 x u i : ℕ)) =
        a 0 ^ (x : ℕ) * orderedProd (fun i : Fin n ↦ a i.succ ^ (u i : ℕ)) := fun x ↦ by
    rw [orderedProd_eq_prod, orderedProd_eq_prod, Fin.prod_univ_succ]
    simp [faceEmbed_def]
  rw [simpleCubeEval_def, hprod 1] at h1
  rw [simpleCubeEval_def, hprod 0] at h0
  have h1' := congrArg Multiplicative.toAdd h1
  have h0' := congrArg Multiplicative.toAdd h0
  simp only [toAdd_ofAdd, Fin.val_one, pow_one, Fin.val_zero, pow_zero, toAdd_one, toAdd_mul]
    at h1' h0'
  linarith

private lemma natDegree_comp_X_add_C_sub_lt {q : ℝ[X]} (hq : 1 ≤ q.natDegree) (h : ℝ) :
    (q.comp (Polynomial.X + Polynomial.C h) - q).natDegree < q.natDegree := by
  by_cases hzero : q.comp (Polynomial.X + Polynomial.C h) - q = 0
  · rw [hzero, Polynomial.natDegree_zero]
    exact hq
  · have hq_ne : q ≠ 0 := by
      intro hz
      subst hz
      simp at hq
    have hdegX : (Polynomial.X + Polynomial.C h).degree = 1 := Polynomial.degree_X_add_C h
    have hdeg_pos : 0 < (Polynomial.X + Polynomial.C h).degree := by
      rw [hdegX]; exact zero_lt_one
    have hnatX : (Polynomial.X + Polynomial.C h).natDegree = 1 :=
      Polynomial.natDegree_X_add_C h
    have hdeg_eq : (q.comp (Polynomial.X + Polynomial.C h)).degree = q.degree := by
      rw [Polynomial.degree_comp hdeg_pos, hdegX, mul_one]
    have hlc_eq : (q.comp (Polynomial.X + Polynomial.C h)).leadingCoeff = q.leadingCoeff := by
      rw [Polynomial.leadingCoeff_comp (by rw [hnatX]; decide),
        Polynomial.leadingCoeff_X_add_C h, one_pow, mul_one]
    exact Polynomial.natDegree_lt_natDegree hzero
      (Polynomial.degree_sub_lt_right hdeg_eq hq_ne hlc_eq)

private lemma alternatingCubeSum_comp_polynomial_eq_zero :
    ∀ (d n : ℕ) (q : ℝ[X]), q.natDegree ≤ d → d < n →
      ∀ c : Cube n → ℝ, c ∈ (higherDegreeStruct ℝ 1).cubes n →
        alternatingCubeSum (fun v ↦ q.eval (c v)) = 0 := by
  intro d
  induction d with
  | zero =>
    intro n q hq hd c _
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hd)
    rw [Polynomial.eq_C_of_natDegree_le_zero hq]
    have hconst : (fun v : Cube (m + 1) ↦ (Polynomial.C (q.coeff 0)).eval (c v)) =
        Function.const (Cube (m + 1)) (q.coeff 0) := funext fun _ ↦ Polynomial.eval_C
    rw [hconst]
    exact alternatingCubeSum_const (A := ℝ) (Nat.succ_pos m) (q.coeff 0)
  | succ d ih =>
    intro n q hq hd c hc
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt (Nat.zero_lt_of_lt hd))
    by_cases hq_pos : 1 ≤ q.natDegree
    · obtain ⟨h, hh⟩ := sub_comp_faceEmbed_const_of_higherDegreeOne hc
      let c₀ : Cube m → ℝ := c ∘ faceEmbed 0 0
      have hc₀ : c₀ ∈ (higherDegreeStruct ℝ 1).cubes m :=
        presheaf_higherDegreeStruct
          (isGroupspaceCubeMorphism_faceEmbed 0 0).isNilspaceCubeMorphism hc
      have hcomp_eq : (fun v ↦ q.eval (c v)) ∘ faceEmbed 0 0 -
          (fun v ↦ q.eval (c v)) ∘ faceEmbed 0 1 =
          -(fun u ↦ (q.comp (Polynomial.X + Polynomial.C h) - q).eval (c₀ u)) := by
        funext u
        simp only [Pi.sub_apply, Pi.neg_apply, Function.comp_apply, c₀, hh u, Polynomial.eval_sub,
          Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
        ring
      rw [alternatingCubeSum_faceEmbed 0 (fun v ↦ q.eval (c v)), ← alternatingCubeSum_sub,
        hcomp_eq, alternatingCubeSum_neg]
      have hlt := natDegree_comp_X_add_C_sub_lt hq_pos h
      have hdeg_le : (q.comp (Polynomial.X + Polynomial.C h) - q).natDegree ≤ d := by omega
      have hdm : d < m := by omega
      rw [ih m (q.comp (Polynomial.X + Polynomial.C h) - q) hdeg_le hdm c₀ hc₀, neg_zero]
    · rw [Polynomial.eq_C_of_natDegree_le_zero (p := q) (by omega)]
      have hconst : (fun v : Cube (m + 1) ↦ (Polynomial.C (q.coeff 0)).eval (c v)) =
          Function.const (Cube (m + 1)) (q.coeff 0) := funext fun _ ↦ Polynomial.eval_C
      rw [hconst]
      exact alternatingCubeSum_const (A := ℝ) (Nat.succ_pos m) (q.coeff 0)

/-- Evaluation of any real polynomial $p \in \mathbb{R}[x]$ with $\deg(p) \le k$ is a groupspace
morphism $\mathcal{D}_1(\mathbb{R}) \to \mathcal{D}_k(\mathbb{R})$. -/
theorem isGroupspaceMorphism_higherDegreeStruct_eval_poly (p : ℝ[X]) {k : ℕ}
    (hp : p.natDegree ≤ k) :
    IsGroupspaceMorphism (higherDegreeStruct ℝ 1) (higherDegreeStruct ℝ k)
      (fun x : ℝ ↦ p.eval x) := by
  intro n c hc v hv
  have hc_sub : c ∘ simplicialEmbed v ∈ (higherDegreeStruct ℝ 1).cubes (cubeHeight v) :=
    presheaf_higherDegreeStruct
      (isGroupspaceCubeMorphism_simplicialEmbed v).isNilspaceCubeMorphism hc
  exact alternatingCubeSum_comp_polynomial_eq_zero k (cubeHeight v) p hp hv
    (c ∘ simplicialEmbed v) hc_sub

private lemma poly_continuous (p : ℝ[X]) : Continuous (fun x : ℝ ↦ p.eval x) :=
  continuous_iff_continuousAt.mpr fun x ↦ (p.hasDerivAt x).continuousAt

private lemma isGroupspaceMorphism_higherDegreeStruct_real_step_zero {f : ℝ → ℝ}
    (hf : IsGroupspaceMorphism (higherDegreeStruct ℝ 1) (higherDegreeStruct ℝ 0) f) :
    ∃ c : ℝ, ∀ x : ℝ, f x = c := by
  refine ⟨f 0, fun x ↦ ?_⟩
  let c : Cube 1 → ℝ := fun v ↦ if v 0 = 0 then 0 else x
  have hc : c ∈ (higherDegreeStruct ℝ 1).cubes 1 := by
    rw [higherDegreeStruct_cubes_eq_univ_of_le ℝ le_rfl]
    exact Set.mem_univ c
  have hfc : f ∘ c ∈ (higherDegreeStruct ℝ 0).cubes 1 := hf hc
  have hsum := (mem_higherDegreeStruct_cubes_succ_iff ℝ 0 (f ∘ c)).mp hfc
  rw [alternatingCubeSum_one_dim] at hsum
  have h0 : c (cubeZero 1) = 0 := rfl
  have h1 : c (cubeOne 1) = x := rfl
  simp only [Function.comp_apply, h0, h1, sub_eq_zero] at hsum
  exact hsum.symm

private lemma isGroupspaceMorphism_shift_diff_of_higherDegreeStruct_real {k : ℕ} {f : ℝ → ℝ}
    (hf : IsGroupspaceMorphism (higherDegreeStruct ℝ 1) (higherDegreeStruct ℝ (k + 1)) f)
    (s : ℝ) :
    IsGroupspaceMorphism (higherDegreeStruct ℝ 1) (higherDegreeStruct ℝ k)
      (fun x : ℝ ↦ f (x + s) - f x) := by
  intro n c hc v hv
  let m := cubeHeight v
  let cs : Cube m → ℝ := c ∘ simplicialEmbed v
  have hcs : cs ∈ (higherDegreeStruct ℝ 1).cubes m :=
    presheaf_higherDegreeStruct
      (isGroupspaceCubeMorphism_simplicialEmbed v).isNilspaceCubeMorphism hc
  let ψ : Cube (m + 1) → Cube m := fun w ↦ w ∘ Fin.succ
  have hψ : IsNilspaceCubeMorphism ψ := fun i ↦ Or.inr ⟨i.succ, Or.inl rfl⟩
  let c' : Cube (m + 1) → ℝ := fun w ↦ cs (ψ w) + if w 0 = 0 then 0 else s
  have hc' : c' ∈ (higherDegreeStruct ℝ 1).cubes (m + 1) := by
    let p : Cube (m + 1) → Cube 1 := fun w _ ↦ w 0
    have hp : IsNilspaceCubeMorphism p := fun _ ↦ Or.inr ⟨0, Or.inl rfl⟩
    have he : (fun u : Cube 1 ↦ if u 0 = 0 then (0 : ℝ) else s) ∈
        (higherDegreeStruct ℝ 1).cubes 1 := by
      rw [higherDegreeStruct_cubes_eq_univ_of_le ℝ le_rfl]
      exact Set.mem_univ _
    have hcsψ : cs ∘ ψ ∈ (higherDegreeStruct ℝ 1).cubes (m + 1) :=
      presheaf_higherDegreeStruct hψ hcs
    have hep : (fun u : Cube 1 ↦ if u 0 = 0 then (0 : ℝ) else s) ∘ p ∈
        (higherDegreeStruct ℝ 1).cubes (m + 1) :=
      presheaf_higherDegreeStruct hp he
    exact add_mem_higherDegreeStruct_cubes hcsψ hep
  have hfc' : f ∘ c' ∈ (higherDegreeStruct ℝ (k + 1)).cubes (m + 1) := hf hc'
  have hm : k + 1 + 1 ≤ cubeHeight (cubeOne (m + 1)) := by
    rw [cubeHeight_cubeOne]
    exact Nat.add_le_add_right hv 1
  have hsum := hfc' (cubeOne (m + 1)) hm
  rw [alternatingCubeSum_comp_simplicialEmbed_cubeOne, alternatingCubeSum_faceEmbed 0] at hsum
  have hψ_face : ∀ (x : Fin 2) (u : Cube m), ψ (faceEmbed 0 x u) = u := fun x u ↦
    funext fun i ↦ by simp [ψ, faceEmbed_def]
  have hf0 : (f ∘ c') ∘ faceEmbed 0 0 = f ∘ cs := funext fun u ↦ by
    change f (cs (ψ (faceEmbed 0 0 u)) + if faceEmbed 0 0 u 0 = 0 then 0 else s) = f (cs u)
    rw [hψ_face 0 u, faceEmbed_apply_self]
    simp
  have hf1 : (f ∘ c') ∘ faceEmbed 0 1 = (fun x ↦ f (x + s)) ∘ cs := funext fun u ↦ by
    change f (cs (ψ (faceEmbed 0 1 u)) + if faceEmbed 0 1 u 0 = 0 then 0 else s) = f (cs u + s)
    rw [hψ_face 1 u, faceEmbed_apply_self]
    simp
  rw [hf0, hf1] at hsum
  have hsub : ((fun x : ℝ ↦ f (x + s) - f x) ∘ c) ∘ simplicialEmbed v =
      ((fun x ↦ f (x + s)) ∘ cs) - (f ∘ cs) := rfl
  rw [hsub, alternatingCubeSum_sub]
  linarith

private lemma isGroupspaceMorphism_integral_shift_of_higherDegreeStruct_real {k : ℕ} {f : ℝ → ℝ}
    (hf_cont : Continuous f)
    (hf : IsGroupspaceMorphism (higherDegreeStruct ℝ 1) (higherDegreeStruct ℝ (k + 1)) f) :
    IsGroupspaceMorphism (higherDegreeStruct ℝ 1) (higherDegreeStruct ℝ k)
      (fun x : ℝ ↦ ∫ s in (0 : ℝ)..1, (f (x + s) - f x)) := by
  intro n c hc v hv
  have hdiff : ∀ s : ℝ, alternatingCubeSum (fun u ↦ f (c (simplicialEmbed v u) + s) -
      f (c (simplicialEmbed v u))) = 0 := fun s ↦
    isGroupspaceMorphism_shift_diff_of_higherDegreeStruct_real hf s hc v hv
  have hint : ∀ u : Cube (cubeHeight v),
      IntervalIntegrable
        (fun s ↦ f (c (simplicialEmbed v u) + s) - f (c (simplicialEmbed v u)))
        MeasureTheory.volume (0 : ℝ) 1 := fun u ↦
    ((hf_cont.comp (continuous_const.add continuous_id)).sub continuous_const).intervalIntegrable
      0 1
  change (∑ u : Cube (cubeHeight v), (-1 : ℤ) ^ cubeHeight u •
      ∫ s in (0 : ℝ)..1, (f (c (simplicialEmbed v u) + s) - f (c (simplicialEmbed v u)))) = 0
  have hsmul : ∀ u : Cube (cubeHeight v),
      (-1 : ℤ) ^ cubeHeight u •
        ∫ s in (0 : ℝ)..1, (f (c (simplicialEmbed v u) + s) - f (c (simplicialEmbed v u))) =
      ∫ s in (0 : ℝ)..1, ((((-1 : ℤ) ^ cubeHeight u : ℤ) : ℝ) *
        (f (c (simplicialEmbed v u) + s) - f (c (simplicialEmbed v u)))) := fun u ↦ by
    rw [zsmul_eq_mul, intervalIntegral.integral_const_mul]
  simp_rw [hsmul]
  rw [← intervalIntegral.integral_finsetSum fun u _ ↦
    (hint u).const_mul (((-1 : ℤ) ^ cubeHeight u : ℤ) : ℝ)]
  have hintegrand :
      (fun s ↦ ∑ u : Cube (cubeHeight v), (((-1 : ℤ) ^ cubeHeight u : ℤ) : ℝ) *
        (f (c (simplicialEmbed v u) + s) - f (c (simplicialEmbed v u)))) = fun _ ↦ (0 : ℝ) := by
    funext s
    simpa [alternatingCubeSum_def, zsmul_eq_mul] using hdiff s
  rw [hintegrand, intervalIntegral.integral_zero]

private lemma antideriv_poly (p : ℝ[X]) :
    ∃ q : ℝ[X], q.natDegree ≤ p.natDegree + 1 ∧
      ∀ x : ℝ, HasDerivAt (fun t ↦ q.eval t) (p.eval x) x := by
  let q : ℝ[X] := ∑ i ∈ Finset.range (p.natDegree + 1),
    Polynomial.C (p.coeff i / ((i : ℝ) + 1)) * Polynomial.X ^ (i + 1)
  refine ⟨q, ?_, fun x ↦ ?_⟩
  · refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun i hi ↦ ?_⟩
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by
      have hi' : i < p.natDegree + 1 := Finset.mem_range.mp hi
      omega)
  · have hd_sum : ∀ i : ℕ,
        HasDerivAt (fun t : ℝ ↦ (Polynomial.C (p.coeff i / ((i : ℝ) + 1)) *
            Polynomial.X ^ (i + 1)).eval t)
          (p.coeff i * x ^ i) x := fun i ↦ by
      have hpow : HasDerivAt (fun t : ℝ ↦ t ^ (i + 1)) (((i : ℝ) + 1) * x ^ i) x := by
        simpa [Nat.cast_add, Nat.cast_one] using hasDerivAt_pow (i + 1) x
      have hmul := hpow.const_mul (p.coeff i / ((i : ℝ) + 1))
      have hne : ((i : ℝ) + 1) ≠ 0 := by positivity
      have heq_f : (fun t : ℝ ↦ (Polynomial.C (p.coeff i / ((i : ℝ) + 1)) *
          Polynomial.X ^ (i + 1)).eval t) =
          fun t : ℝ ↦ (p.coeff i / ((i : ℝ) + 1)) * t ^ (i + 1) := by
        funext t
        simp [Polynomial.eval_mul, Polynomial.eval_pow]
      have heq_d : p.coeff i / ((i : ℝ) + 1) * (((i : ℝ) + 1) * x ^ i) = p.coeff i * x ^ i := by
        field_simp [hne]
      rw [heq_f]
      simpa [heq_d] using hmul
    have hsum := HasDerivAt.fun_sum (u := Finset.range (p.natDegree + 1))
      (A := fun i t ↦ (Polynomial.C (p.coeff i / ((i : ℝ) + 1)) *
        Polynomial.X ^ (i + 1)).eval t)
      (fun i _ ↦ hd_sum i)
    have heq_q : (fun t : ℝ ↦ ∑ i ∈ Finset.range (p.natDegree + 1),
        (Polynomial.C (p.coeff i / ((i : ℝ) + 1)) * Polynomial.X ^ (i + 1)).eval t) =
        fun t ↦ q.eval t := by
      funext t
      have hmap := map_sum (Polynomial.evalRingHom t)
        (fun i ↦ Polynomial.C (p.coeff i / ((i : ℝ) + 1)) * Polynomial.X ^ (i + 1))
        (Finset.range (p.natDegree + 1))
      simpa only [q, Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X] using hmap.symm
    have heq_p : (∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * x ^ i) = p.eval x :=
      (Polynomial.eval_eq_sum_range (p := p) x).symm
    rw [heq_q, heq_p] at hsum
    exact hsum

private lemma poly_antideriv_of_hasDerivAt {F : ℝ → ℝ} {p : ℝ[X]}
    (hF : ∀ x : ℝ, HasDerivAt F (p.eval x) x) :
    ∃ q : ℝ[X], q.natDegree ≤ p.natDegree + 1 ∧ ∀ x : ℝ, F x = q.eval x := by
  obtain ⟨q₀, hq₀_deg, hq₀⟩ := antideriv_poly p
  let q : ℝ[X] := q₀ + Polynomial.C (F 0 - q₀.eval 0)
  refine ⟨q, (Polynomial.natDegree_add_le _ _).trans ?_, fun x ↦ ?_⟩
  · rw [Polynomial.natDegree_C]
    omega
  · have hdiff : Differentiable ℝ (fun t ↦ F t - q₀.eval t) := fun t ↦
      ((hF t).sub (hq₀ t)).differentiableAt
    have hderiv : ∀ t : ℝ, deriv (fun u ↦ F u - q₀.eval u) t = 0 := fun t ↦
      ((hF t).sub (hq₀ t)).deriv.trans (sub_self _)
    have hc := is_const_of_deriv_eq_zero hdiff hderiv x 0
    simp only [q, Polynomial.eval_add, Polynomial.eval_C]
    linarith

private lemma intervalIntegral_unit_shift_hasDerivAt {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) :
    HasDerivAt (fun u : ℝ ↦ ∫ t in u..(u + 1), f t) (f (x + 1) - f x) x := by
  have hint : ∀ a b : ℝ, IntervalIntegrable f MeasureTheory.volume a b :=
    fun a b ↦ hf.intervalIntegrable a b
  have heq : (fun u : ℝ ↦ ∫ t in u..(u + 1), f t) =
      fun u : ℝ ↦ (∫ t in (0 : ℝ)..(u + 1), f t) - ∫ t in (0 : ℝ)..u, f t := funext fun u ↦ by
    have hadj := intervalIntegral.integral_add_adjacent_intervals (hint 0 u) (hint u (u + 1))
    linarith
  rw [heq]
  have hr₀ : HasDerivAt (fun v : ℝ ↦ ∫ t in (0 : ℝ)..v, f t) (f (x + 1)) (x + 1) :=
    intervalIntegral.integral_hasDerivAt_right (hint 0 (x + 1))
      (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt
  have hr : HasDerivAt (fun u : ℝ ↦ ∫ t in (0 : ℝ)..(u + 1), f t) (f (x + 1)) x := by
    have hcomp := hr₀.comp x ((hasDerivAt_id x).add_const (1 : ℝ))
    simpa [Function.comp_def] using hcomp
  have hl : HasDerivAt (fun u : ℝ ↦ ∫ t in (0 : ℝ)..u, f t) (f x) x :=
    intervalIntegral.integral_hasDerivAt_right (hint 0 x)
      (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt
  exact hr.sub hl

private lemma intervalIntegral_unit_shift_eq_neg_sub_integral {f : ℝ → ℝ} (hf : Continuous f)
    (x : ℝ) :
    f x - ∫ t in x..(x + 1), f t = -(∫ s in (0 : ℝ)..1, (f (x + s) - f x)) := by
  have hshift : ∫ t in x..(x + 1), f t = ∫ s in (0 : ℝ)..1, f (x + s) := by
    have hcomp : ∫ s in (0 : ℝ)..1, f (s + x) = ∫ t in (0 + x)..(1 + x), f t :=
      intervalIntegral.integral_comp_add_right f x
    have hf1 : (fun s : ℝ ↦ f (x + s)) = fun s : ℝ ↦ f (s + x) := funext fun s ↦ by rw [add_comm]
    rw [hf1, hcomp]
    ring_nf
  have hc1 : Continuous (fun s : ℝ ↦ f (x + s)) := hf.comp (continuous_const.add continuous_id)
  have hc2 : Continuous (fun _ : ℝ ↦ f x) := continuous_const
  have hsub := intervalIntegral.integral_sub
    (hc1.intervalIntegrable (μ := MeasureTheory.volume) 0 1)
    (hc2.intervalIntegrable (μ := MeasureTheory.volume) 0 1)
  have hc : ∫ _ in (0 : ℝ)..1, f x = ((1 : ℝ) - 0) • f x := intervalIntegral.integral_const (f x)
  rw [sub_zero, one_smul] at hc
  rw [hshift, hsub, hc]
  ring

private lemma exists_poly_of_continuous_isGroupspaceMorphism_higherDegreeStruct_real :
    ∀ (k : ℕ) (f : ℝ → ℝ), Continuous f →
      IsGroupspaceMorphism (higherDegreeStruct ℝ 1) (higherDegreeStruct ℝ k) f →
      ∃ p : ℝ[X], p.natDegree ≤ k ∧ ∀ x : ℝ, f x = p.eval x := by
  intro k
  induction k with
  | zero =>
    intro f _ hf
    obtain ⟨c, hc⟩ := isGroupspaceMorphism_higherDegreeStruct_real_step_zero hf
    exact ⟨Polynomial.C c, by simp, fun x ↦ by simp [hc x]⟩
  | succ k ih =>
    intro f hf_cont hf
    let F : ℝ → ℝ := fun x ↦ ∫ t in x..(x + 1), f t
    let g : ℝ → ℝ := fun x ↦ f x - F x
    have hF_deriv : ∀ x : ℝ, HasDerivAt F (f (x + 1) - f x) x :=
      fun x ↦ intervalIntegral_unit_shift_hasDerivAt hf_cont x
    have hF_cont : Continuous F :=
      continuous_iff_continuousAt.mpr fun x ↦ (hF_deriv x).continuousAt
    have hg_cont : Continuous g := hf_cont.sub hF_cont
    have hg_mor : IsGroupspaceMorphism (higherDegreeStruct ℝ 1) (higherDegreeStruct ℝ k) g := by
      have hint_mor := isGroupspaceMorphism_integral_shift_of_higherDegreeStruct_real hf_cont hf
      have hneg : IsGroupspaceMorphism (higherDegreeStruct ℝ 1) (higherDegreeStruct ℝ k)
          (fun x : ℝ ↦ -(∫ s in (0 : ℝ)..1, (f (x + s) - f x))) := by
        intro n c hc
        exact neg_mem_higherDegreeStruct_cubes (hint_mor hc)
      have heq_g : g = fun x : ℝ ↦ -(∫ s in (0 : ℝ)..1, (f (x + s) - f x)) := funext fun x ↦
        intervalIntegral_unit_shift_eq_neg_sub_integral hf_cont x
      rwa [← heq_g] at hneg
    obtain ⟨p₂, hp₂_deg, hp₂⟩ := ih g hg_cont hg_mor
    have hdiff_mor : IsGroupspaceMorphism (higherDegreeStruct ℝ 1) (higherDegreeStruct ℝ k)
        (fun x : ℝ ↦ f (x + 1) - f x) :=
      isGroupspaceMorphism_shift_diff_of_higherDegreeStruct_real hf 1
    have hdiff_cont : Continuous (fun x : ℝ ↦ f (x + 1) - f x) :=
      (hf_cont.comp (continuous_id.add continuous_const)).sub hf_cont
    obtain ⟨p₁, hp₁_deg, hp₁⟩ := ih (fun x ↦ f (x + 1) - f x) hdiff_cont hdiff_mor
    have hF_deriv_poly : ∀ x : ℝ, HasDerivAt F (p₁.eval x) x := fun x ↦ by
      rw [← hp₁ x]
      exact hF_deriv x
    obtain ⟨q, hq_deg, hq⟩ := poly_antideriv_of_hasDerivAt hF_deriv_poly
    refine ⟨q + p₂, (Polynomial.natDegree_add_le _ _).trans (by omega), fun x ↦ ?_⟩
    simp only [Polynomial.eval_add, ← hq x, ← hp₂ x, g]
    ring

/-- Continuous groupspace morphisms $\mathcal{D}_1(\mathbb{R}) \to \mathcal{D}_k(\mathbb{R})$ are
precisely the real polynomials in $\mathbb{R}[x]$ of degree at most $k$. -/
theorem continuous_and_isGroupspaceMorphism_higherDegreeStruct_real_iff
    {k : ℕ} (f : ℝ → ℝ) :
    (Continuous f ∧
      IsGroupspaceMorphism (higherDegreeStruct ℝ 1) (higherDegreeStruct ℝ k) f) ↔
      ∃ p : ℝ[X], p.natDegree ≤ k ∧ ∀ x : ℝ, f x = p.eval x := by
  constructor
  · rintro ⟨hf_cont, hf_mor⟩
    exact exists_poly_of_continuous_isGroupspaceMorphism_higherDegreeStruct_real k f hf_cont hf_mor
  · rintro ⟨p, hp_deg, hp_eval⟩
    have hf_eq : f = fun x : ℝ ↦ p.eval x := funext hp_eval
    rw [hf_eq]
    exact ⟨poly_continuous p, isGroupspaceMorphism_higherDegreeStruct_eval_poly p hp_deg⟩

end Papers.arxiv_2407_07815
