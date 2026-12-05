module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edison Alberto Fernández-Culma, "Extended
   derivations of algebras", arXiv:2402.06924, https://arxiv.org/abs/2402.06924, DOI:
   https://doi.org/10.1080/00927872.2024.2414393. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Lie.Basic
public import Mathlib.Algebra.Lie.Derivation.Basic
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.LinearAlgebra.Alternating.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-!
# Section 2 Definitions: Algebras and Extended Derivations

This module formalizes the foundational definitions, notations, remarks, and examples from
Section 2 of Edison Alberto Fernández-Culma, *Extended derivations of algebras* (`arXiv:2402.06924`,
Communications in Algebra, 2024):

* **Definition 2.1 (`main.tex:106-113`)**: A $\mathbb{K}$-algebra $(V, \mu)$ as a vector space $V$
  over $\mathbb{K}$ endowed with a bilinear product $\mu : V \to_{\mathbb{K}} V \to_{\mathbb{K}} V$,
  together with anti-commutativity (`IsAnticommutative`), commutativity (`IsCommutative`), and
  their disjunction (`IsSymmOrSkew`), center (`algebraCenter`), and derived subalgebra
  (`derivedSubmodule`).
* **Notation 2.1 (`main.tex:119-122`)**: The space $L^k(V; W)$ of $k$-multilinear maps
  (`MultilinearSpace`) and the subspace $C^k(V; W)$ of alternating $k$-multilinear maps
  (`AlternatingSpace`, `alternatingSubmodule`) satisfying the permutation sign identity.
* **Definition 2.2 (`main.tex:124-130`)**: Algebra isomorphisms (`IsAlgebraIso`, `AreIsomorphic`).
* **Definition 2.3 (`main.tex:134-146`)**: For any matrix
  $\Omega \in \mathrm{M}(2 \times 3, \mathbb{K})$, the space $\mathrm{Der}_{\Omega}(V, \mu)$
  of $\Omega$-derivations (`IsExtendedDerivation`, `extendedDerivationSubmodule`).
* **$(\alpha_1, \alpha_2, \alpha_3)$-derivations and Example 2.1 matrices (`main.tex:150-163`)**:
  The space $\mathcal{D}(\alpha_1, \alpha_2, \alpha_3)(V, \mu)$ of
  $(\alpha_1, \alpha_2, \alpha_3)$-derivations (`alphaBetaGammaDerivationSubmodule`), the space
  $\mathrm{Der}(V, \mu)$ of classical derivations (`derivationSubmodule`), and the $2 \times 3$
  matrices $\Omega_1, \Omega_2, \Omega_3$.
* **Remark 2.1 (`main.tex:165-167`), Definition 2.4 (`main.tex:171-173`), and Example 2.2
  (`main.tex:175-178`)**: Row equivalence of $2 \times 3$ matrices (`IsRowEquivalent`), equality
  $\mathrm{Der}_{\Omega_1}(V, \mu) = \mathrm{Der}_{\Omega_2}(V, \mu)$ for row-equivalent
  matrices, equivalence of extended derivation spaces across anti-commutative algebras
  (`AreEquivalentForAnticommutative`), and column-2/3 interchange equivalence (`swapCol23`).
-/

public section

namespace Papers.arxiv_2402_06924

universe u
variable {K V W U : Type*}

/-- The Lie bracket of a Lie algebra $L$ over $K$ viewed as a $K$-bilinear product
$L \to_K L \to_K L$ (`main.tex:115`). -/
def lieBracketBilinear (K L : Type*) [CommRing K] [LieRing L] [LieAlgebra K L] :
    L →ₗ[K] L →ₗ[K] L :=
  LinearMap.mk₂ K (fun x y : L ↦ ⁅x, y⁆) add_lie smul_lie lie_add lie_smul

/-- **Notation 2.1 (`main.tex:119-120`)**: The vector space $L^k(V; W)$ of $k$-multilinear maps
from $V^k$ to $W$. -/
abbrev MultilinearSpace (K : Type*) [CommSemiring K] (k : ℕ) (V W : Type*)
    [AddCommMonoid V] [Module K V] [AddCommMonoid W] [Module K W] :=
  MultilinearMap (RingHom.id K) (fun _ : Fin k ↦ V) W

/-- **Notation 2.1 (`main.tex:121-122`)**: The vector space $C^k(V; W)$ of alternating
$k$-multilinear maps from $V^k$ to $W$. -/
abbrev AlternatingSpace (K : Type*) [CommSemiring K] (k : ℕ) (V W : Type*)
    [AddCommMonoid V] [Module K V] [AddCommMonoid W] [Module K W] :=
  V [⋀^Fin k]→ₗ[K] W

/-- **Notation 2.1 (`main.tex:121-122`)**: The submodule of $L^k(V; W)$ consisting of alternating
multilinear maps, i.e. $\mu \in L^k(V; W)$ satisfying
$\mu(v_{\sigma(1)}, \dots, v_{\sigma(k)}) = \mathrm{sign}(\sigma) \mu(v_1, \dots, v_k)$ for
every permutation $\sigma \in S_k$. -/
def alternatingSubmodule (K : Type*) [CommRing K] (k : ℕ) (V W : Type*)
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] :
    Submodule K (MultilinearSpace K k V W) where
  carrier := {μ | ∀ (σ : Equiv.Perm (Fin k)) (v : Fin k → V),
    μ (fun i ↦ v (σ i)) = Equiv.Perm.sign σ • μ v}
  add_mem' {a b} ha hb σ v := by
    simp [ha σ v, hb σ v, smul_add]
  zero_mem' σ v := by simp
  smul_mem' c {a} ha σ v := by
    simp only [smul_apply, ha σ v]
    exact smul_comm c (Equiv.Perm.sign σ) (a v)

theorem alternatingSubmodule_def (K : Type*) [CommRing K] (k : ℕ) (V W : Type*)
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] :
    (alternatingSubmodule K k V W : Set (MultilinearSpace K k V W)) =
      {μ | ∀ (σ : Equiv.Perm (Fin k)) (v : Fin k → V),
        μ (fun i ↦ v (σ i)) = Equiv.Perm.sign σ • μ v} := by rfl

/-- **Notation 2.1 (`main.tex:121-122`)**: Linear equivalence between $C^k(V; W)$
(`AlternatingSpace K k V W`) and `alternatingSubmodule K k V W` over a ring of characteristic
$0$ (or whenever $2$ is a unit). -/
def alternatingSpaceEquivSubmodule (K : Type*) [CommRing K] [Invertible (2 : K)] (k : ℕ)
    (V W : Type*) [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] :
    AlternatingSpace K k V W ≃ₗ[K] alternatingSubmodule K k V W where
  toFun ω := ⟨ω.toMultilinearMap, fun σ v ↦ ω.map_perm v σ⟩
  invFun μ :=
    { toMultilinearMap := μ.1
      map_eq_zero_of_eq' := fun v i j hv hij ↦ by
        let σ := Equiv.swap i j
        have hperm : (fun m ↦ v (σ m)) = v := by
          ext m
          rcases eq_or_ne m i with rfl | hmi
          · simp [σ, hv]
          · rcases eq_or_ne m j with rfl | hmj
            · simp [σ, hv]
            · simp [σ, Equiv.swap_apply_of_ne_of_ne hmi hmj]
        have hsign : Equiv.Perm.sign σ = -1 := Equiv.Perm.sign_swap hij
        have h1 : μ.1 v = -(μ.1 v) := by
          have h := μ.2 σ v
          rw [hperm, hsign, Units.neg_smul, one_smul] at h
          exact h
        have h2 : (2 : K) • μ.1 v = 0 := by
          rw [two_smul]
          nth_rw 2 [h1]
          exact add_neg_cancel _
        simpa [smul_smul] using congr_arg ((⅟(2 : K) : K) • ·) h2 }
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl

section AlgebraBasics

variable [CommRing K] [AddCommGroup V] [Module K V]
variable [AddCommGroup W] [Module K W] [AddCommGroup U] [Module K U]

/-- **Definition 2.1 (`main.tex:109-113`)**: A bilinear product $\mu : V \times V \to V$ on a
$K$-module $V$ is *anti-commutative* (or *skew-symmetric*) if $\mu(X, Y) = -\mu(Y, X)$ for all
$X, Y \in V$. -/
def IsAnticommutative (μ : V →ₗ[K] V →ₗ[K] V) : Prop :=
  ∀ x y : V, μ x y = -μ y x

theorem isAnticommutative_def (μ : V →ₗ[K] V →ₗ[K] V) :
    IsAnticommutative μ = ∀ x y : V, μ x y = -μ y x := by rfl

@[simp]
theorem isAnticommutative_iff {μ : V →ₗ[K] V →ₗ[K] V} :
    IsAnticommutative μ ↔ ∀ x y : V, μ x y = -μ y x := Iff.rfl

/-- A bilinear product $\mu : V \times V \to V$ on a $K$-module $V$ is *commutative* if
$\mu(X, Y) = \mu(Y, X)$ for all $X, Y \in V$. -/
def IsCommutative (μ : V →ₗ[K] V →ₗ[K] V) : Prop :=
  ∀ x y : V, μ x y = μ y x

theorem isCommutative_def (μ : V →ₗ[K] V →ₗ[K] V) :
    IsCommutative μ = ∀ x y : V, μ x y = μ y x := by rfl

@[simp]
theorem isCommutative_iff {μ : V →ₗ[K] V →ₗ[K] V} :
    IsCommutative μ ↔ ∀ x y : V, μ x y = μ y x := Iff.rfl

/-- An algebra $(V, \mu)$ is *anti-commutative or commutative* (`main.tex:97, 197, 231, 246, 267`)
if $\mu$ is either anti-commutative or commutative. -/
def IsSymmOrSkew (μ : V →ₗ[K] V →ₗ[K] V) : Prop :=
  IsAnticommutative μ ∨ IsCommutative μ

theorem isSymmOrSkew_def (μ : V →ₗ[K] V →ₗ[K] V) :
    IsSymmOrSkew μ = (IsAnticommutative μ ∨ IsCommutative μ) := by rfl

@[simp]
theorem isSymmOrSkew_iff {μ : V →ₗ[K] V →ₗ[K] V} :
    IsSymmOrSkew μ ↔ IsAnticommutative μ ∨ IsCommutative μ := Iff.rfl

theorem IsAnticommutative.isSymmOrSkew {μ : V →ₗ[K] V →ₗ[K] V} (h : IsAnticommutative μ) :
    IsSymmOrSkew μ := Or.inl h

theorem IsCommutative.isSymmOrSkew {μ : V →ₗ[K] V →ₗ[K] V} (h : IsCommutative μ) :
    IsSymmOrSkew μ := Or.inr h

@[simp]
theorem lieBracketBilinear_apply (L : Type*) [LieRing L] [LieAlgebra K L] (x y : L) :
    lieBracketBilinear K L x y = ⁅x, y⁆ := by rfl

/-- Every Lie algebra over $K$ is an anti-commutative algebra under its Lie bracket
(`main.tex:115`). -/
theorem isAnticommutative_lieBracket (L : Type*) [LieRing L] [LieAlgebra K L] :
    IsAnticommutative (lieBracketBilinear K L) := by
  intro x y
  rw [lieBracketBilinear_apply, lieBracketBilinear_apply, ← lie_skew x y]

/-- Key symmetry transport lemma (`main.tex:206-211`): in any anti-commutative or commutative
algebra $(V, \mu)$, if $A(\mu(Y, X)) = \mu(B Y, X) + \mu(Y, C X)$, then
$A(\mu(X, Y)) = \mu(C X, Y) + \mu(X, B Y)$. -/
theorem IsSymmOrSkew.apply_eq_swap {μ : V →ₗ[K] V →ₗ[K] V} (hμ : IsSymmOrSkew μ)
    {A B C : Module.End K V} {x y : V} (h : A (μ y x) = μ (B y) x + μ y (C x)) :
    A (μ x y) = μ (C x) y + μ x (B y) := by
  rcases hμ with hanti | hcomm
  · rw [hanti x y, map_neg, h, hanti (B y) x, hanti y (C x)]
    abel
  · rw [hcomm x y, h, hcomm (B y) x, hcomm y (C x), add_comm]

/-- In any anti-commutative or commutative algebra $(V, \mu)$,
$\mu(X, Y) = 0 \iff \mu(Y, X) = 0$. -/
theorem IsSymmOrSkew.apply_eq_zero_comm {μ : V →ₗ[K] V →ₗ[K] V} (hμ : IsSymmOrSkew μ)
    (x y : V) : μ x y = 0 ↔ μ y x = 0 := by
  rcases hμ with hanti | hcomm
  · constructor <;> intro h
    · rw [hanti y x, h, neg_zero]
    · rw [hanti x y, h, neg_zero]
  · rw [hcomm x y]

/-- The center $\mathrm{Z}(\mathfrak{A})$ of an algebra $(V, \mu)$ (`main.tex:453`), defined
as the submodule of elements $z \in V$ such that $\mu(z, y) = 0$ and $\mu(y, z) = 0$ for all
$y \in V$. -/
def algebraCenter (μ : V →ₗ[K] V →ₗ[K] V) : Submodule K V where
  carrier := {z : V | ∀ y : V, μ z y = 0 ∧ μ y z = 0}
  add_mem' {a b} ha hb y := by
    simp only [map_add, LinearMap.add_apply, (ha y).1, (hb y).1, (ha y).2, (hb y).2, add_zero,
      and_self]
  zero_mem' y := by simp
  smul_mem' c {a} ha y := by
    simp only [map_smul, LinearMap.smul_apply, (ha y).1, (ha y).2, smul_zero, and_self]

theorem algebraCenter_def (μ : V →ₗ[K] V →ₗ[K] V) :
    (algebraCenter μ : Set V) = {z : V | ∀ y : V, μ z y = 0 ∧ μ y z = 0} := by rfl

@[simp]
theorem mem_algebraCenter_iff {μ : V →ₗ[K] V →ₗ[K] V} {z : V} :
    z ∈ algebraCenter μ ↔ ∀ y : V, μ z y = 0 ∧ μ y z = 0 := Iff.rfl

theorem IsSymmOrSkew.mem_algebraCenter_iff {μ : V →ₗ[K] V →ₗ[K] V} (hμ : IsSymmOrSkew μ)
    {z : V} : z ∈ algebraCenter μ ↔ ∀ y : V, μ z y = 0 := by
  simp only [Papers.arxiv_2402_06924.mem_algebraCenter_iff]
  refine ⟨fun h y ↦ (h y).1, fun h y ↦ ⟨h y, (hμ.apply_eq_zero_comm z y).mp (h y)⟩⟩

/-- An algebra $(V, \mu)$ is *centerless* (`main.tex:453`) if
$\mathrm{Z}(\mathfrak{A}) = 0$. -/
def IsCenterless (μ : V →ₗ[K] V →ₗ[K] V) : Prop :=
  algebraCenter μ = ⊥

theorem isCenterless_def (μ : V →ₗ[K] V →ₗ[K] V) :
    IsCenterless μ = (algebraCenter μ = ⊥) := by rfl

@[simp]
theorem isCenterless_iff {μ : V →ₗ[K] V →ₗ[K] V} :
    IsCenterless μ ↔ algebraCenter μ = ⊥ := Iff.rfl

/-- The derived submodule $\mu(\mathfrak{A}, \mathfrak{A})$ of $(V, \mu)$ (`main.tex:453`), defined
as the $K$-linear span of all products $\mu(x, y)$ for $x, y \in V$. -/
def derivedSubmodule (μ : V →ₗ[K] V →ₗ[K] V) : Submodule K V :=
  Submodule.span K {v : V | ∃ x y : V, μ x y = v}

theorem derivedSubmodule_def (μ : V →ₗ[K] V →ₗ[K] V) :
    derivedSubmodule μ = Submodule.span K {v : V | ∃ x y : V, μ x y = v} := by rfl

theorem apply_mem_derivedSubmodule (μ : V →ₗ[K] V →ₗ[K] V) (x y : V) :
    μ x y ∈ derivedSubmodule μ :=
  Submodule.subset_span ⟨x, y, rfl⟩

/-- An algebra $(V, \mu)$ is *perfect* (`main.tex:453, 459`) if $\mathfrak{A} = \mu(\mathfrak{A},
\mathfrak{A})$, i.e., `derivedSubmodule μ = ⊤`. -/
def IsPerfect (μ : V →ₗ[K] V →ₗ[K] V) : Prop :=
  derivedSubmodule μ = ⊤

theorem isPerfect_def (μ : V →ₗ[K] V →ₗ[K] V) :
    IsPerfect μ = (derivedSubmodule μ = ⊤) := by rfl

@[simp]
theorem isPerfect_iff {μ : V →ₗ[K] V →ₗ[K] V} :
    IsPerfect μ ↔ derivedSubmodule μ = ⊤ := Iff.rfl

/-- Two linear maps on a perfect algebra $(V, \mu)$ that agree on all products $\mu(x, y)$ are
equal (`main.tex:473, 495, 515, 524`). -/
theorem IsPerfect.linearMap_ext {μ : V →ₗ[K] V →ₗ[K] V} (hperf : IsPerfect μ)
    {f g : V →ₗ[K] W} (h : ∀ x y : V, f (μ x y) = g (μ x y)) : f = g := by
  ext v
  have hv : v ∈ derivedSubmodule μ := by
    rw [hperf]
    trivial
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨x, y, rfl⟩
    exact h x y
  · simp
  · intro a b _ _ ha hb
    simp [ha, hb]
  · intro c a _ ha
    simp [ha]

theorem IsPerfect.linearMap_eq_zero {μ : V →ₗ[K] V →ₗ[K] V} (hperf : IsPerfect μ)
    {f : V →ₗ[K] W} (h : ∀ x y : V, f (μ x y) = 0) : f = 0 :=
  hperf.linearMap_ext (g := 0) (fun x y ↦ by simp [h x y])

@[simp]
theorem mem_alternatingSubmodule_iff {k : ℕ} {μ : MultilinearSpace K k V W} :
    μ ∈ alternatingSubmodule K k V W ↔
      ∀ (σ : Equiv.Perm (Fin k)) (v : Fin k → V),
        μ (fun i ↦ v (σ i)) = Equiv.Perm.sign σ • μ v := Iff.rfl

theorem toMultilinearMap_mem_alternatingSubmodule {k : ℕ} (ω : AlternatingSpace K k V W) :
    ω.toMultilinearMap ∈ alternatingSubmodule K k V W := by
  intro σ v
  exact ω.map_perm v σ

/-- **Definition 2.2 (`main.tex:124-129`)**: An invertible linear transformation $T : V \simeq_K W$
is an *algebra isomorphism* between $(V, \mu)$ and $(W, \lambda)$ if
$T(\mu(X, Y)) = \lambda(T(X), T(Y))$ for all $X, Y \in V$. -/
def IsAlgebraIso (μ : V →ₗ[K] V →ₗ[K] V) (lam : W →ₗ[K] W →ₗ[K] W) (T : V ≃ₗ[K] W) : Prop :=
  ∀ x y : V, T (μ x y) = lam (T x) (T y)

theorem isAlgebraIso_def (μ : V →ₗ[K] V →ₗ[K] V) (lam : W →ₗ[K] W →ₗ[K] W) (T : V ≃ₗ[K] W) :
    IsAlgebraIso μ lam T = ∀ x y : V, T (μ x y) = lam (T x) (T y) := by rfl

@[simp]
theorem isAlgebraIso_iff {μ : V →ₗ[K] V →ₗ[K] V} {lam : W →ₗ[K] W →ₗ[K] W} {T : V ≃ₗ[K] W} :
    IsAlgebraIso μ lam T ↔ ∀ x y : V, T (μ x y) = lam (T x) (T y) := Iff.rfl

theorem isAlgebraIso_refl (μ : V →ₗ[K] V →ₗ[K] V) :
    IsAlgebraIso μ μ (LinearEquiv.refl K V) :=
  fun _ _ ↦ rfl

theorem IsAlgebraIso.symm {μ : V →ₗ[K] V →ₗ[K] V} {lam : W →ₗ[K] W →ₗ[K] W} {T : V ≃ₗ[K] W}
    (hT : IsAlgebraIso μ lam T) : IsAlgebraIso lam μ T.symm := by
  intro x y
  apply T.injective
  simp [hT (T.symm x) (T.symm y)]

theorem IsAlgebraIso.trans {μ : V →ₗ[K] V →ₗ[K] V} {lam : W →ₗ[K] W →ₗ[K] W}
    {ν : U →ₗ[K] U →ₗ[K] U} {T₁ : V ≃ₗ[K] W} {T₂ : W ≃ₗ[K] U}
    (h₁ : IsAlgebraIso μ lam T₁) (h₂ : IsAlgebraIso lam ν T₂) :
    IsAlgebraIso μ ν (T₁.trans T₂) := by
  intro x y
  simp [h₁ x y, h₂ (T₁ x) (T₁ y)]

/-- **Definition 2.2 (`main.tex:129-130`)**: Two $K$-algebras $(V, \mu)$ and $(W, \lambda)$ are
*isomorphic* if there exists an algebra isomorphism between them. -/
def AreIsomorphic (μ : V →ₗ[K] V →ₗ[K] V) (lam : W →ₗ[K] W →ₗ[K] W) : Prop :=
  ∃ T : V ≃ₗ[K] W, IsAlgebraIso μ lam T

theorem areIsomorphic_def (μ : V →ₗ[K] V →ₗ[K] V) (lam : W →ₗ[K] W →ₗ[K] W) :
    AreIsomorphic μ lam = ∃ T : V ≃ₗ[K] W, IsAlgebraIso μ lam T := by rfl

@[simp]
theorem areIsomorphic_iff {μ : V →ₗ[K] V →ₗ[K] V} {lam : W →ₗ[K] W →ₗ[K] W} :
    AreIsomorphic μ lam ↔ ∃ T : V ≃ₗ[K] W, IsAlgebraIso μ lam T := Iff.rfl

theorem areIsomorphic_refl (μ : V →ₗ[K] V →ₗ[K] V) : AreIsomorphic μ μ :=
  ⟨LinearEquiv.refl K V, isAlgebraIso_refl μ⟩

theorem AreIsomorphic.symm {μ : V →ₗ[K] V →ₗ[K] V} {lam : W →ₗ[K] W →ₗ[K] W}
    (h : AreIsomorphic μ lam) : AreIsomorphic lam μ :=
  let ⟨T, hT⟩ := h; ⟨T.symm, hT.symm⟩

theorem AreIsomorphic.trans {μ : V →ₗ[K] V →ₗ[K] V} {lam : W →ₗ[K] W →ₗ[K] W}
    {ν : U →ₗ[K] U →ₗ[K] U} (h₁ : AreIsomorphic μ lam) (h₂ : AreIsomorphic lam ν) :
    AreIsomorphic μ ν :=
  let ⟨T₁, hT₁⟩ := h₁; let ⟨T₂, hT₂⟩ := h₂; ⟨T₁.trans T₂, hT₁.trans hT₂⟩

end AlgebraBasics

section ExtendedDerivations

variable [CommRing K] [AddCommGroup V] [Module K V]

/-- **Definition 2.3 (`main.tex:134-146`)**: Given a $K$-algebra $(V, \mu)$
and a matrix $\Omega = \begin{pmatrix} a_1 & a_2 & a_3 \\ a_4 & a_5 & a_6 \end{pmatrix} \in
\mathrm{M}(2 \times 3, K)$, a triple $(A, B, C) \in (L^1(V; V))^3$ is an *$\Omega$-derivation* of
$(V, \mu)$ if
$$a_1 A + a_2 B + a_3 C = 0, \quad a_4 A + a_5 B + a_6 C = 0,$$
and $A\mu(X, Y) = \mu(B X, Y) + \mu(X, C Y)$ for all $X, Y \in V$. -/
def IsExtendedDerivation (μ : V →ₗ[K] V →ₗ[K] V) (Ω : Matrix (Fin 2) (Fin 3) K)
    (T : Module.End K V × Module.End K V × Module.End K V) : Prop :=
  Ω 0 0 • T.1 + Ω 0 1 • T.2.1 + Ω 0 2 • T.2.2 = 0 ∧
  Ω 1 0 • T.1 + Ω 1 1 • T.2.1 + Ω 1 2 • T.2.2 = 0 ∧
  ∀ x y : V, T.1 (μ x y) = μ (T.2.1 x) y + μ x (T.2.2 y)

theorem isExtendedDerivation_def (μ : V →ₗ[K] V →ₗ[K] V) (Ω : Matrix (Fin 2) (Fin 3) K)
    (T : Module.End K V × Module.End K V × Module.End K V) :
    IsExtendedDerivation μ Ω T =
      (Ω 0 0 • T.1 + Ω 0 1 • T.2.1 + Ω 0 2 • T.2.2 = 0 ∧
       Ω 1 0 • T.1 + Ω 1 1 • T.2.1 + Ω 1 2 • T.2.2 = 0 ∧
       ∀ x y : V, T.1 (μ x y) = μ (T.2.1 x) y + μ x (T.2.2 y)) := by rfl

@[simp]
theorem isExtendedDerivation_iff {μ : V →ₗ[K] V →ₗ[K] V} {Ω : Matrix (Fin 2) (Fin 3) K}
    {T : Module.End K V × Module.End K V × Module.End K V} :
    IsExtendedDerivation μ Ω T ↔
      Ω 0 0 • T.1 + Ω 0 1 • T.2.1 + Ω 0 2 • T.2.2 = 0 ∧
      Ω 1 0 • T.1 + Ω 1 1 • T.2.1 + Ω 1 2 • T.2.2 = 0 ∧
      ∀ x y : V, T.1 (μ x y) = μ (T.2.1 x) y + μ x (T.2.2 y) := Iff.rfl

/-- **Definition 2.3 (`main.tex:145-146`)**: The vector space $\mathrm{Der}_{\Omega}(V, \mu)$
of all $\Omega$-derivations of $(V, \mu)$ (a space of *extended derivations*). -/
def extendedDerivationSubmodule (μ : V →ₗ[K] V →ₗ[K] V) (Ω : Matrix (Fin 2) (Fin 3) K) :
    Submodule K (Module.End K V × Module.End K V × Module.End K V) where
  carrier := {T | IsExtendedDerivation μ Ω T}
  add_mem' {S T} hS hT := by
    refine ⟨?_, ?_, fun x y ↦ ?_⟩
    · calc Ω 0 0 • (S.1 + T.1) + Ω 0 1 • (S.2.1 + T.2.1) + Ω 0 2 • (S.2.2 + T.2.2)
          = (Ω 0 0 • S.1 + Ω 0 1 • S.2.1 + Ω 0 2 • S.2.2) +
            (Ω 0 0 • T.1 + Ω 0 1 • T.2.1 + Ω 0 2 • T.2.2) := by
            simp only [smul_add]; abel
        _ = 0 := by rw [hS.1, hT.1, add_zero]
    · calc Ω 1 0 • (S.1 + T.1) + Ω 1 1 • (S.2.1 + T.2.1) + Ω 1 2 • (S.2.2 + T.2.2)
          = (Ω 1 0 • S.1 + Ω 1 1 • S.2.1 + Ω 1 2 • S.2.2) +
            (Ω 1 0 • T.1 + Ω 1 1 • T.2.1 + Ω 1 2 • T.2.2) := by
            simp only [smul_add]; abel
        _ = 0 := by rw [hS.2.1, hT.2.1, add_zero]
    · simp only [Prod.fst_add, Prod.snd_add, LinearMap.add_apply, map_add, hS.2.2 x y, hT.2.2 x y]
      abel
  zero_mem' := by simp [IsExtendedDerivation]
  smul_mem' c {T} hT := by
    refine ⟨?_, ?_, fun x y ↦ ?_⟩
    · calc Ω 0 0 • (c • T.1) + Ω 0 1 • (c • T.2.1) + Ω 0 2 • (c • T.2.2)
          = c • (Ω 0 0 • T.1 + Ω 0 1 • T.2.1 + Ω 0 2 • T.2.2) := by
            rw [smul_add, smul_add, smul_comm c, smul_comm c, smul_comm c]
        _ = 0 := by rw [hT.1, smul_zero]
    · calc Ω 1 0 • (c • T.1) + Ω 1 1 • (c • T.2.1) + Ω 1 2 • (c • T.2.2)
          = c • (Ω 1 0 • T.1 + Ω 1 1 • T.2.1 + Ω 1 2 • T.2.2) := by
            rw [smul_add, smul_add, smul_comm c, smul_comm c, smul_comm c]
        _ = 0 := by rw [hT.2.1, smul_zero]
    · simp only [Prod.smul_fst, Prod.smul_snd, LinearMap.smul_apply, map_smul, hT.2.2 x y,
        smul_add]

theorem extendedDerivationSubmodule_def (μ : V →ₗ[K] V →ₗ[K] V) (Ω : Matrix (Fin 2) (Fin 3) K) :
    (extendedDerivationSubmodule μ Ω : Set (Module.End K V × Module.End K V × Module.End K V)) =
      {T | IsExtendedDerivation μ Ω T} := by rfl

@[simp]
theorem mem_extendedDerivationSubmodule_iff {μ : V →ₗ[K] V →ₗ[K] V} {Ω : Matrix (Fin 2) (Fin 3) K}
    {T : Module.End K V × Module.End K V × Module.End K V} :
    T ∈ extendedDerivationSubmodule μ Ω ↔
      Ω 0 0 • T.1 + Ω 0 1 • T.2.1 + Ω 0 2 • T.2.2 = 0 ∧
      Ω 1 0 • T.1 + Ω 1 1 • T.2.1 + Ω 1 2 • T.2.2 = 0 ∧
      ∀ x y : V, T.1 (μ x y) = μ (T.2.1 x) y + μ x (T.2.2 y) := Iff.rfl

theorem mem_extendedDerivationSubmodule_zero_iff {μ : V →ₗ[K] V →ₗ[K] V}
    {T : Module.End K V × Module.End K V × Module.End K V} :
    T ∈ extendedDerivationSubmodule μ 0 ↔
      ∀ x y : V, T.1 (μ x y) = μ (T.2.1 x) y + μ x (T.2.2 y) := by
  simp

/-- **$(\alpha_1, \alpha_2, \alpha_3)$-derivations (`main.tex:162`, Novotný–Hrivnák §2)**: A linear
map $D \in L^1(V; V)$ is an $(\alpha_1, \alpha_2, \alpha_3)$-derivation of $(V, \mu)$ if
$\alpha_1 D\mu(X, Y) = \alpha_2 \mu(D X, Y) + \alpha_3 \mu(X, D Y)$ for all $X, Y \in V$. -/
def IsAlphaBetaGammaDerivation (μ : V →ₗ[K] V →ₗ[K] V) (α₁ α₂ α₃ : K)
    (D : Module.End K V) : Prop :=
  ∀ x y : V, α₁ • D (μ x y) = α₂ • μ (D x) y + α₃ • μ x (D y)

theorem isAlphaBetaGammaDerivation_def (μ : V →ₗ[K] V →ₗ[K] V) (α₁ α₂ α₃ : K)
    (D : Module.End K V) :
    IsAlphaBetaGammaDerivation μ α₁ α₂ α₃ D =
      ∀ x y : V, α₁ • D (μ x y) = α₂ • μ (D x) y + α₃ • μ x (D y) := by rfl

@[simp]
theorem isAlphaBetaGammaDerivation_iff {μ : V →ₗ[K] V →ₗ[K] V} {α₁ α₂ α₃ : K}
    {D : Module.End K V} :
    IsAlphaBetaGammaDerivation μ α₁ α₂ α₃ D ↔
      ∀ x y : V, α₁ • D (μ x y) = α₂ • μ (D x) y + α₃ • μ x (D y) := Iff.rfl

/-- The vector space $\mathcal{D}(\alpha_1, \alpha_2, \alpha_3)(V, \mu)$ of all
$(\alpha_1, \alpha_2, \alpha_3)$-derivations of $(V, \mu)$ (`main.tex:162`). -/
def alphaBetaGammaDerivationSubmodule (μ : V →ₗ[K] V →ₗ[K] V) (α₁ α₂ α₃ : K) :
    Submodule K (Module.End K V) where
  carrier := {D | IsAlphaBetaGammaDerivation μ α₁ α₂ α₃ D}
  add_mem' {D₁ D₂} h₁ h₂ x y := by
    simp only [LinearMap.add_apply, map_add, smul_add, h₁ x y, h₂ x y]
    abel
  zero_mem' x y := by simp
  smul_mem' c {D} h x y := by
    simp only [LinearMap.smul_apply, map_smul]
    rw [smul_comm α₁ c, h x y, smul_add, smul_comm α₂ c, smul_comm α₃ c]

theorem alphaBetaGammaDerivationSubmodule_def (μ : V →ₗ[K] V →ₗ[K] V) (α₁ α₂ α₃ : K) :
    (alphaBetaGammaDerivationSubmodule μ α₁ α₂ α₃ : Set (Module.End K V)) =
      {D | IsAlphaBetaGammaDerivation μ α₁ α₂ α₃ D} := by rfl

@[simp]
theorem mem_alphaBetaGammaDerivationSubmodule_iff {μ : V →ₗ[K] V →ₗ[K] V} {α₁ α₂ α₃ : K}
    {D : Module.End K V} :
    D ∈ alphaBetaGammaDerivationSubmodule μ α₁ α₂ α₃ ↔
      ∀ x y : V, α₁ • D (μ x y) = α₂ • μ (D x) y + α₃ • μ x (D y) := Iff.rfl

/-- In any anti-commutative or commutative algebra $(V, \mu)$,
$\mathcal{D}(t, 0, 1)(\mathfrak{A}) = \mathcal{D}(t, 1, 0)(\mathfrak{A})$ (`main.tex:297`). -/
theorem IsSymmOrSkew.alphaBetaGammaDerivationSubmodule_zero_one_eq
    {μ : V →ₗ[K] V →ₗ[K] V} (hμ : IsSymmOrSkew μ) (t : K) :
    alphaBetaGammaDerivationSubmodule μ t 0 1 = alphaBetaGammaDerivationSubmodule μ t 1 0 := by
  ext D
  simp only [mem_alphaBetaGammaDerivationSubmodule_iff, zero_smul,
    one_smul, zero_add, add_zero]
  rcases hμ with hanti | hcomm
  · constructor <;> intro h x y
    · have hyx := h y x
      rw [hanti y x, map_neg, smul_neg, hanti y (D x)] at hyx
      exact neg_injective hyx
    · have hyx := h y x
      rw [hanti y x, map_neg, smul_neg, hanti (D y) x] at hyx
      exact neg_injective hyx
  · constructor <;> intro h x y
    · rw [hcomm x y, h y x, hcomm y (D x)]
    · rw [hcomm x y, h y x, hcomm (D y) x]

/-- The vector space $\mathrm{Der}(\mathfrak{A}) = \mathcal{D}(1, 1, 1)(\mathfrak{A})$ of
classical derivations of $(V, \mu)$ (`main.tex:162, 515`). -/
def derivationSubmodule (μ : V →ₗ[K] V →ₗ[K] V) : Submodule K (Module.End K V) :=
  alphaBetaGammaDerivationSubmodule μ 1 1 1

theorem derivationSubmodule_def (μ : V →ₗ[K] V →ₗ[K] V) :
    derivationSubmodule μ = alphaBetaGammaDerivationSubmodule μ 1 1 1 := by rfl

@[simp]
theorem mem_derivationSubmodule_iff {μ : V →ₗ[K] V →ₗ[K] V} {D : Module.End K V} :
    D ∈ derivationSubmodule μ ↔ ∀ x y : V, D (μ x y) = μ (D x) y + μ x (D y) := by
  simp [derivationSubmodule]

/-- For any Lie algebra $L$ over $K$, `derivationSubmodule (lieBracketBilinear K L)` is
canonically isomorphic to Mathlib's `LieDerivation K L L`. -/
def derivationSubmoduleEquivLieDerivation (L : Type*) [LieRing L] [LieAlgebra K L] :
    derivationSubmodule (lieBracketBilinear K L) ≃ₗ[K] LieDerivation K L L where
  toFun D := ⟨D.1, fun x y ↦ by
    have h := mem_derivationSubmodule_iff.mp D.2 x y
    simp only [lieBracketBilinear_apply] at h
    rw [h, ← lie_skew (D.1 x) y, sub_eq_add_neg, add_comm]⟩
  invFun D := ⟨(D : L →ₗ[K] L), mem_derivationSubmodule_iff.mpr fun x y ↦ by
    have h : (D : L →ₗ[K] L) ⁅x, y⁆ = ⁅x, (D : L →ₗ[K] L) y⁆ - ⁅y, (D : L →ₗ[K] L) x⁆ :=
      D.leibniz' x y
    simp only [lieBracketBilinear_apply]
    rw [h, ← lie_skew ((D : L →ₗ[K] L) x) y, sub_eq_add_neg, add_comm]⟩
  map_add' D₁ D₂ := by ext x; rfl
  map_smul' c D := by ext x; rfl
  left_inv D := by ext x; rfl
  right_inv D := by ext x; rfl

/-- **Remark 2.1 (`main.tex:165-167`)**: Two matrices $\Omega_1, \Omega_2 \in \mathrm{M}(m \times n,
K)$ are *row equivalent* if there exists an invertible $m \times m$ matrix $P$ such that
$P \Omega_1 = \Omega_2$. -/
def IsRowEquivalent {m n : Type*} [Fintype m] [DecidableEq m]
    (Ω₁ Ω₂ : Matrix m n K) : Prop :=
  ∃ P : Matrix m m K, IsUnit P ∧ P * Ω₁ = Ω₂

theorem isRowEquivalent_def {m n : Type*} [Fintype m] [DecidableEq m]
    (Ω₁ Ω₂ : Matrix m n K) :
    IsRowEquivalent Ω₁ Ω₂ = ∃ P : Matrix m m K, IsUnit P ∧ P * Ω₁ = Ω₂ := by rfl

@[simp]
theorem isRowEquivalent_iff {m n : Type*} [Fintype m] [DecidableEq m]
    {Ω₁ Ω₂ : Matrix m n K} :
    IsRowEquivalent Ω₁ Ω₂ ↔ ∃ P : Matrix m m K, IsUnit P ∧ P * Ω₁ = Ω₂ := Iff.rfl

theorem isRowEquivalent_refl {m n : Type*} [Fintype m] [DecidableEq m]
    (Ω : Matrix m n K) : IsRowEquivalent Ω Ω :=
  ⟨1, isUnit_one, Matrix.one_mul Ω⟩

theorem IsRowEquivalent.symm {m n : Type*} [Fintype m] [DecidableEq m]
    {Ω₁ Ω₂ : Matrix m n K} (h : IsRowEquivalent Ω₁ Ω₂) : IsRowEquivalent Ω₂ Ω₁ := by
  rcases h with ⟨P, hP, rfl⟩
  rcases hP with ⟨u, rfl⟩
  refine ⟨↑u⁻¹, Units.isUnit u⁻¹, ?_⟩
  rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]

theorem IsRowEquivalent.trans {m n : Type*} [Fintype m] [DecidableEq m]
    {Ω₁ Ω₂ Ω₃ : Matrix m n K} (h₁ : IsRowEquivalent Ω₁ Ω₂) (h₂ : IsRowEquivalent Ω₂ Ω₃) :
    IsRowEquivalent Ω₁ Ω₃ := by
  rcases h₁ with ⟨P₁, hP₁, rfl⟩
  rcases h₂ with ⟨P₂, hP₂, rfl⟩
  exact ⟨P₂ * P₁, hP₂.mul hP₁, Matrix.mul_assoc P₂ P₁ Ω₁⟩

theorem row_linear_zero_of_mul {M : Type*} [AddCommGroup M] [Module K M]
    (P : Matrix (Fin 2) (Fin 2) K) (Ω : Matrix (Fin 2) (Fin 3) K) (v₀ v₁ v₂ : M)
    (h0 : Ω 0 0 • v₀ + Ω 0 1 • v₁ + Ω 0 2 • v₂ = 0)
    (h1 : Ω 1 0 • v₀ + Ω 1 1 • v₁ + Ω 1 2 • v₂ = 0) (i : Fin 2) :
    (P * Ω) i 0 • v₀ + (P * Ω) i 1 • v₁ + (P * Ω) i 2 • v₂ = 0 := by
  have hmul : ∀ j : Fin 3, (P * Ω) i j = P i 0 * Ω 0 j + P i 1 * Ω 1 j := by
    intro j
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [hmul 0, hmul 1, hmul 2]
  calc (P i 0 * Ω 0 0 + P i 1 * Ω 1 0) • v₀ +
       (P i 0 * Ω 0 1 + P i 1 * Ω 1 1) • v₁ +
       (P i 0 * Ω 0 2 + P i 1 * Ω 1 2) • v₂
      = P i 0 • (Ω 0 0 • v₀ + Ω 0 1 • v₁ + Ω 0 2 • v₂) +
        P i 1 • (Ω 1 0 • v₀ + Ω 1 1 • v₁ + Ω 1 2 • v₂) := by
        simp only [add_smul, mul_smul, smul_add]; abel
    _ = 0 := by rw [h0, h1, smul_zero, smul_zero, add_zero]

/-- **Remark 2.1 (`main.tex:165-167`)**: If $\Omega_1$ and $\Omega_2$ are row equivalent matrices in
$\mathrm{M}(2 \times 3, K)$, then $\mathrm{Der}_{\Omega_1}(\mathfrak{A}) =
\mathrm{Der}_{\Omega_2}(\mathfrak{A})$. -/
theorem extendedDerivationSubmodule_eq_of_isRowEquivalent (μ : V →ₗ[K] V →ₗ[K] V)
    {Ω₁ Ω₂ : Matrix (Fin 2) (Fin 3) K} (h : IsRowEquivalent Ω₁ Ω₂) :
    extendedDerivationSubmodule μ Ω₁ = extendedDerivationSubmodule μ Ω₂ := by
  ext T
  simp only [mem_extendedDerivationSubmodule_iff]
  constructor
  · rintro ⟨h0, h1, hμ⟩
    rcases h with ⟨P, _, rfl⟩
    exact ⟨row_linear_zero_of_mul P Ω₁ T.1 T.2.1 T.2.2 h0 h1 0,
           row_linear_zero_of_mul P Ω₁ T.1 T.2.1 T.2.2 h0 h1 1, hμ⟩
  · rintro ⟨h0, h1, hμ⟩
    rcases h.symm with ⟨P, _, rfl⟩
    exact ⟨row_linear_zero_of_mul P Ω₂ T.1 T.2.1 T.2.2 h0 h1 0,
           row_linear_zero_of_mul P Ω₂ T.1 T.2.1 T.2.2 h0 h1 1, hμ⟩

/-- **Definition 2.4 (`main.tex:171-173`)**: Two matrices $\Omega, \widetilde{\Omega} \in
\mathrm{M}(2 \times 3, K)$ have *equivalent spaces of extended derivations with respect to the
family of anti-commutative algebras* if for every anti-commutative $K$-algebra $(W, \mu)$ there
exists a linear isomorphism between $\mathrm{Der}_{\Omega}(W, \mu)$ and
$\mathrm{Der}_{\widetilde{\Omega}}(W, \mu)$. -/
def AreEquivalentForAnticommutative (Ω₁ Ω₂ : Matrix (Fin 2) (Fin 3) K) : Prop :=
  ∀ (W : Type u) [AddCommGroup W] [Module K W] (μ : W →ₗ[K] W →ₗ[K] W),
    IsAnticommutative μ →
      Nonempty (extendedDerivationSubmodule μ Ω₁ ≃ₗ[K] extendedDerivationSubmodule μ Ω₂)

theorem areEquivalentForAnticommutative_def (Ω₁ Ω₂ : Matrix (Fin 2) (Fin 3) K) :
    AreEquivalentForAnticommutative.{u} Ω₁ Ω₂ =
      ∀ (W : Type u) [AddCommGroup W] [Module K W] (μ : W →ₗ[K] W →ₗ[K] W),
        IsAnticommutative μ →
          Nonempty (extendedDerivationSubmodule μ Ω₁ ≃ₗ[K] extendedDerivationSubmodule μ Ω₂) := by
  rfl

@[simp]
theorem areEquivalentForAnticommutative_iff {Ω₁ Ω₂ : Matrix (Fin 2) (Fin 3) K} :
    AreEquivalentForAnticommutative.{u} Ω₁ Ω₂ ↔
      ∀ (W : Type u) [AddCommGroup W] [Module K W] (μ : W →ₗ[K] W →ₗ[K] W),
        IsAnticommutative μ →
          Nonempty (extendedDerivationSubmodule μ Ω₁ ≃ₗ[K] extendedDerivationSubmodule μ Ω₂) :=
  Iff.rfl

/-- **Example 2.2 (`main.tex:175-178`)**: The matrix $\widetilde{\Omega} \in
\mathrm{M}(2 \times 3, K)$ obtained from $\Omega$ by interchanging columns 2 and 3 (0-indexed
columns 1 and 2). -/
def swapCol23 (Ω : Matrix (Fin 2) (Fin 3) K) : Matrix (Fin 2) (Fin 3) K :=
  !![Ω 0 0, Ω 0 2, Ω 0 1; Ω 1 0, Ω 1 2, Ω 1 1]

omit [CommRing K] in
@[simp]
theorem swapCol23_swapCol23 (Ω : Matrix (Fin 2) (Fin 3) K) :
    swapCol23 (swapCol23 Ω) = Ω := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- **Example 2.2 (`main.tex:175-178`)**: For any anti-commutative (or commutative) algebra
$(V, \mu)$, the linear map $\varphi(A, B, C) = (A, C, B)$ is a linear isomorphism
$\mathrm{Der}_{\Omega}(V, \mu) \simeq \mathrm{Der}_{\widetilde{\Omega}}(V, \mu)$ where
$\widetilde{\Omega}$ is obtained by interchanging columns 2 and 3 of $\Omega$. -/
def extendedDerivationSwapCol23Equiv {μ : V →ₗ[K] V →ₗ[K] V} (hμ : IsSymmOrSkew μ)
    (Ω : Matrix (Fin 2) (Fin 3) K) :
    extendedDerivationSubmodule μ Ω ≃ₗ[K] extendedDerivationSubmodule μ (swapCol23 Ω) where
  toFun T := ⟨(T.1.1, T.1.2.2, T.1.2.1), by
    rcases T.2 with ⟨h0, h1, hderiv⟩
    refine ⟨?_, ?_, fun x y ↦ hμ.apply_eq_swap (hderiv y x)⟩
    · simpa [swapCol23, add_assoc, add_comm, add_left_comm] using h0
    · simpa [swapCol23, add_assoc, add_comm, add_left_comm] using h1⟩
  invFun T := ⟨(T.1.1, T.1.2.2, T.1.2.1), by
    rcases T.2 with ⟨h0, h1, hderiv⟩
    refine ⟨?_, ?_, fun x y ↦ hμ.apply_eq_swap (hderiv y x)⟩
    · simpa [swapCol23, add_assoc, add_comm, add_left_comm] using h0
    · simpa [swapCol23, add_assoc, add_comm, add_left_comm] using h1⟩
  map_add' S T := by ext <;> rfl
  map_smul' c T := by ext <;> rfl
  left_inv T := by ext <;> rfl
  right_inv T := by ext <;> rfl

@[simp]
theorem extendedDerivationSwapCol23Equiv_apply {μ : V →ₗ[K] V →ₗ[K] V} (hμ : IsSymmOrSkew μ)
    (Ω : Matrix (Fin 2) (Fin 3) K) (T : extendedDerivationSubmodule μ Ω) :
    (extendedDerivationSwapCol23Equiv hμ Ω T :
      Module.End K V × Module.End K V × Module.End K V) = (T.1.1, T.1.2.2, T.1.2.1) := by rfl

/-- **Example 2.2 (`main.tex:175-178`)**: $\mathrm{Der}_{\Omega}(\square)$ is equivalent to
$\mathrm{Der}_{\widetilde{\Omega}}(\square)$ with respect to the family of anti-commutative
algebras when $\widetilde{\Omega}$ is obtained by interchanging columns 2 and 3 of $\Omega$. -/
theorem areEquivalentForAnticommutative_swapCol23 (Ω : Matrix (Fin 2) (Fin 3) K) :
    AreEquivalentForAnticommutative.{u} Ω (swapCol23 Ω) :=
  fun _ _ _ _ hμ ↦ ⟨extendedDerivationSwapCol23Equiv hμ.isSymmOrSkew Ω⟩

end ExtendedDerivations

end Papers.arxiv_2402_06924

end
