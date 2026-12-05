module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John M. Neuberger, Nándor Sieben, James W.
   Swift, "Invariant Polydiagonal Subspaces of Matrices and Constraint Programming",
   arXiv:2411.10904, https://arxiv.org/abs/2411.10904. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Module.Submodule.Map
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Setoid.Partition
public import Papers.arxiv_2411_10904.ColoringVectors

/-!
# Core Definitions for Tagged Partitions and Polydiagonal Subspaces

This module provides the shared definitions and basic API lemmas for tagged partitions,
polydiagonal (synchrony and anti-synchrony) subspaces, color sets and polydiagonal basis matrices,
matrix invariance, the constraint satisfaction problem (CSP), and the signed graph-automorphism
action from Neuberger, Sieben, and Swift, *Invariant Polydiagonal Subspaces of Matrices and
Constraint Programming* (`arXiv:2411.10904`).

## Main declarations

- `Papers.arxiv_2411_10904.IsPartialInvolution`: partial involution $x \mapsto x^*$ on a set $X$.
- `Papers.arxiv_2411_10904.TaggedPartition`: a partition $\mathcal{P}$ of $\mathrm{Fin}\ n$ with a
  partial involution $P \mapsto P^* : \tilde{\mathcal{P}} \to \tilde{\mathcal{P}}$ having at most
  one fixed point.
- `Papers.arxiv_2411_10904.polydiagonalSubspace`: the polydiagonal subspace
  $\Delta_{\mathcal{P}} \le \mathbb{R}^n$ of a tagged partition $\mathcal{P}$.
- `Papers.arxiv_2411_10904.IsPolydiagonalSubspace`,
  `Papers.arxiv_2411_10904.IsSynchronySubspace`,
  `Papers.arxiv_2411_10904.IsAntiSynchronySubspace`: polydiagonal, synchrony, and anti-synchrony
  subspace predicates on `Submodule ℝ (Fin n → ℝ)`.
- `Papers.arxiv_2411_10904.colorClass`, `Papers.arxiv_2411_10904.colorParts`,
  `Papers.arxiv_2411_10904.colorClassStar`, `Papers.arxiv_2411_10904.colorDom`,
  `Papers.arxiv_2411_10904.taggedPartitionOfVec`: the tagged partition $\mathcal{P}_c$ associated
  with a vector $c \in \mathbb{Z}^n$.
- `Papers.arxiv_2411_10904.colorSet`, `Papers.arxiv_2411_10904.signedDelta`,
  `Papers.arxiv_2411_10904.basisVec`, `Papers.arxiv_2411_10904.basisMatrix`: color set $K_c$,
  signed Kronecker delta $\delta_k(j)$, basis vectors $b^{(k)}$, and polydiagonal basis matrix
  $D_c$.
- `Papers.arxiv_2411_10904.IsMatrixInvariant`, `Papers.arxiv_2411_10904.ColoringPreorder`,
  `Papers.arxiv_2411_10904.SatisfiesCSP`: matrix invariance, the induced coloring preorder, and
  the constraint satisfaction problem of Figure 2.
- `Papers.arxiv_2411_10904.SignedAut`, `Papers.arxiv_2411_10904.pStab`,
  `Papers.arxiv_2411_10904.fixSubspace`,
  `Papers.arxiv_2411_10904.IsAnomalousInvariantSubspace`: the $\Gamma = \mathrm{Aut}(G) \times
  \mathbb{Z}^*$ action, point stabilizers, fixed point subspaces, and anomalous invariant subspaces
  (AIS).

## Source correspondence

- Section 2 Preliminaries (`poly.tex:152-166`): `IsPartialInvolution`, `TaggedPartition`,
  `polydiagonalSubspace`, `IsPolydiagonalSubspace`, `IsSynchronySubspace`,
  `IsAntiSynchronySubspace`
- Section 3 Definitions (`poly.tex:214-224, 253-256, 275-283, 312-336, 354-359`):
  `colorClass`, `colorParts`, `colorClassStar`, `colorDom`, `taggedPartitionOfVec`,
  `colorPolydiagonalSubspace`, `IsSynchronyColoringVec`, `signedDelta`, `colorSetLiteral`,
  `colorSet`, `colorDim`, `basisVec`, `basisSet`, `basisMatrix`, `TaggedPartition.IsEvenlyTagged`
- Section 4–5 Definitions (`poly.tex:364-365, 401-415, 470-545`):
  `IsMatrixInvariant`, `ColoringPreorder`, `SatisfiesCSP`
- Section 7 Definitions (`poly.tex:653-671`):
  `SignedAut`, `signedAutAct`, `pStab`, `fixSubspace`, `IsAnomalousInvariantSubspace`
-/

public section

namespace Papers.arxiv_2411_10904

open Matrix

variable {n : ℕ}

/-! ### Section 2: Partial involutions, tagged partitions, and polydiagonal subspaces -/

/-- A partial involution on a set $X$ is a subset $\tilde{X} \subseteq X$ together with a map
$x \mapsto x^*$ that maps $\tilde{X}$ into $\tilde{X}$ and satisfies $x^{**} = x$ on $\tilde{X}$
(`poly.tex:153-154`). -/
def IsPartialInvolution {α : Type*} (X tildeX : Set α) (star : α → α) : Prop :=
  tildeX ⊆ X ∧ (∀ x ∈ tildeX, star x ∈ tildeX) ∧ ∀ x ∈ tildeX, star (star x) = x

theorem isPartialInvolution_def {α : Type*} (X tildeX : Set α) (star : α → α) :
    IsPartialInvolution X tildeX star =
      (tildeX ⊆ X ∧ (∀ x ∈ tildeX, star x ∈ tildeX) ∧ ∀ x ∈ tildeX, star (star x) = x) := by
  rfl

@[simp]
theorem isPartialInvolution_iff {α : Type*} (X tildeX : Set α) (star : α → α) :
    IsPartialInvolution X tildeX star ↔
      tildeX ⊆ X ∧ (∀ x ∈ tildeX, star x ∈ tildeX) ∧ ∀ x ∈ tildeX, star (star x) = x :=
  Iff.rfl

/-- A tagged partition of $C = \mathrm{Fin}\ n$ is a partition $\mathcal{P}$ of $\mathrm{Fin}\ n$
together with a partial involution $P \mapsto P^* : \tilde{\mathcal{P}} \to \tilde{\mathcal{P}}$
on $\mathcal{P}$ that has at most one fixed point (`poly.tex:155`). Outside $\tilde{\mathcal{P}}$,
`star` is canonically $\emptyset$ so that equality of tagged partitions depends only on
$\mathcal{P}$, $\tilde{\mathcal{P}}$, and the restriction of `star` to $\tilde{\mathcal{P}}$. -/
@[ext]
structure TaggedPartition (n : ℕ) where
  /-- The underlying partition $\mathcal{P}$ of $\mathrm{Fin}\ n$. -/
  parts : Set (Set (Fin n))
  /-- $\mathcal{P}$ is a partition of $\mathrm{Fin}\ n$. -/
  isPartition : Setoid.IsPartition parts
  /-- The domain $\tilde{\mathcal{P}} \subseteq \mathcal{P}$ of the partial involution. -/
  dom : Set (Set (Fin n))
  /-- The domain $\tilde{\mathcal{P}}$ is a subset of $\mathcal{P}$. -/
  dom_subset : dom ⊆ parts
  /-- The partial involution $P \mapsto P^*$ on $\tilde{\mathcal{P}}$. -/
  star : Set (Fin n) → Set (Fin n)
  /-- `star` maps $\tilde{\mathcal{P}}$ into $\tilde{\mathcal{P}}$. -/
  star_mem : ∀ A ∈ dom, star A ∈ dom
  /-- `star` is involutive on $\tilde{\mathcal{P}}$. -/
  star_involutive : ∀ A ∈ dom, star (star A) = A
  /-- Canonical value $\emptyset$ outside $\tilde{\mathcal{P}}$. -/
  star_outside : ∀ A ∉ dom, star A = ∅
  /-- `star` has at most one fixed point in $\tilde{\mathcal{P}}$. -/
  at_most_one_fixed : ∀ A ∈ dom, ∀ B ∈ dom, star A = A → star B = B → A = B

/-- Every tagged partition defines a partial involution on its set of blocks $\mathcal{P}$. -/
theorem TaggedPartition.isPartialInvolution (P : TaggedPartition n) :
    IsPartialInvolution P.parts P.dom P.star :=
  ⟨P.dom_subset, P.star_mem, P.star_involutive⟩

/-- Two tagged partitions are equal if and only if they have the same blocks, the same domain
$\tilde{\mathcal{P}}$, and the same involution values on $\tilde{\mathcal{P}}$. -/
theorem TaggedPartition.ext_on_dom {P₁ P₂ : TaggedPartition n}
    (hparts : P₁.parts = P₂.parts) (hdom : P₁.dom = P₂.dom)
    (hstar : ∀ A ∈ P₁.dom, P₁.star A = P₂.star A) : P₁ = P₂ := by
  ext A
  · rw [hparts]
  · rw [hdom]
  · by_cases hA : A ∈ P₁.dom
    · exact ⟨fun hx ↦ hstar A hA ▸ hx, fun hx ↦ (hstar A hA).symm ▸ hx⟩
    · have hA2 : A ∉ P₂.dom := by rwa [← hdom]
      rw [P₁.star_outside A hA, P₂.star_outside A hA2]

/-- The equivalence class $[i] \in \mathcal{P}$ of $i \in \mathrm{Fin}\ n$ in a tagged partition
$\mathcal{P}$ (`poly.tex:156`). -/
def TaggedPartition.classOf (P : TaggedPartition n) (i : Fin n) : Set (Fin n) :=
  {j : Fin n | ∃ A ∈ P.parts, i ∈ A ∧ j ∈ A}

theorem TaggedPartition.classOf_def (P : TaggedPartition n) (i : Fin n) :
    P.classOf i = {j : Fin n | ∃ A ∈ P.parts, i ∈ A ∧ j ∈ A} := by
  rfl

@[simp]
theorem TaggedPartition.mem_classOf_iff (P : TaggedPartition n) (i j : Fin n) :
    j ∈ P.classOf i ↔ ∃ A ∈ P.parts, i ∈ A ∧ j ∈ A :=
  Iff.rfl

/-- If $A \in \mathcal{P}$ contains $i$, then $[i] = A$. -/
theorem TaggedPartition.classOf_eq_of_mem (P : TaggedPartition n) {A : Set (Fin n)}
    (hA : A ∈ P.parts) {i : Fin n} (hi : i ∈ A) : P.classOf i = A := by
  ext j
  simp only [mem_classOf_iff]
  constructor
  · rintro ⟨B, hB, hiB, hjB⟩
    obtain ⟨C, ⟨hC, hiC⟩, huniq⟩ := P.isPartition.2 i
    have hAC : A = C := huniq A ⟨hA, hi⟩
    have hBC : B = C := huniq B ⟨hB, hiB⟩
    rwa [hAC, ← hBC]
  · intro hjA
    exact ⟨A, hA, hi, hjA⟩

/-- Every $i \in \mathrm{Fin}\ n$ belongs to its equivalence class $[i]$, and
$[i] \in \mathcal{P}$. -/
theorem TaggedPartition.mem_classOf_self (P : TaggedPartition n) (i : Fin n) :
    i ∈ P.classOf i := by
  obtain ⟨A, ⟨hA, hiA⟩, _⟩ := P.isPartition.2 i
  exact ⟨A, hA, hiA, hiA⟩

theorem TaggedPartition.classOf_mem_parts (P : TaggedPartition n) (i : Fin n) :
    P.classOf i ∈ P.parts := by
  obtain ⟨A, ⟨hA, hiA⟩, _⟩ := P.isPartition.2 i
  rw [P.classOf_eq_of_mem hA hiA]
  exact hA

theorem TaggedPartition.classOf_nonempty (P : TaggedPartition n) (i : Fin n) :
    (P.classOf i).Nonempty :=
  ⟨i, P.mem_classOf_self i⟩

theorem TaggedPartition.classOf_eq_classOf_iff (P : TaggedPartition n) (i j : Fin n) :
    P.classOf i = P.classOf j ↔ j ∈ P.classOf i := by
  constructor
  · intro h
    rw [h]
    exact P.mem_classOf_self j
  · intro hj
    exact P.classOf_eq_of_mem (P.classOf_mem_parts i) hj |>.symm

/-- For any $i, j \in \mathrm{Fin}\ n$, `P.star (P.classOf i) = P.classOf j` automatically implies
`P.classOf i ∈ P.dom` because `[j]` is non-empty whereas `P.star` is $\emptyset$ outside `P.dom`. -/
theorem TaggedPartition.classOf_mem_dom_of_star_eq (P : TaggedPartition n) {i j : Fin n}
    (h : P.star (P.classOf i) = P.classOf j) : P.classOf i ∈ P.dom := by
  by_contra hnot
  have hempty : P.classOf j = ∅ := by
    rw [← h, P.star_outside (P.classOf i) hnot]
  exact (P.classOf_nonempty j).ne_empty hempty

/-- The polydiagonal subspace $\Delta_{\mathcal{P}} \le \mathbb{R}^n$ of a tagged partition
$\mathcal{P}$ (`poly.tex:157-160`):
$\Delta_{\mathcal{P}} := \{x \in \mathbb{R}^n \mid x_i = x_j \text{ if } [i] = [j] \text{ and }
x_i = -x_j \text{ if } [i]^* = [j]\}$. -/
def polydiagonalSubspace (P : TaggedPartition n) : Submodule ℝ (Fin n → ℝ) where
  carrier := {x : Fin n → ℝ |
    (∀ i j : Fin n, P.classOf i = P.classOf j → x i = x j) ∧
    (∀ i j : Fin n, P.star (P.classOf i) = P.classOf j → x i = -x j)}
  add_mem' := by
    rintro x y ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
    refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
    · simp only [Pi.add_apply, hx1 i j hij, hy1 i j hij]
    · simp only [Pi.add_apply, hx2 i j hij, hy2 i j hij]
      ring
  zero_mem' := by
    refine ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ ?_⟩
    simp
  smul_mem' := by
    rintro r x ⟨hx1, hx2⟩
    refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, hx1 i j hij]
    · simp only [Pi.smul_apply, smul_eq_mul, hx2 i j hij]
      ring

@[simp]
theorem mem_polydiagonalSubspace_iff (P : TaggedPartition n) (x : Fin n → ℝ) :
    x ∈ polydiagonalSubspace P ↔
      (∀ i j : Fin n, P.classOf i = P.classOf j → x i = x j) ∧
      (∀ i j : Fin n, P.star (P.classOf i) = P.classOf j → x i = -x j) :=
  Iff.rfl

/-- If $[i]^* = [i]$, then $x_i = 0$ for all $x \in \Delta_{\mathcal{P}}$ (`poly.tex:161-162`). -/
theorem eq_zero_of_mem_polydiagonalSubspace_of_star_self {P : TaggedPartition n}
    {x : Fin n → ℝ} (hx : x ∈ polydiagonalSubspace P) {i : Fin n}
    (hfix : P.star (P.classOf i) = P.classOf i) : x i = 0 := by
  have h := hx.2 i i hfix
  linarith

/-- A subspace $\Delta \le \mathbb{R}^n$ is *polydiagonal* if $\Delta = \Delta_{\mathcal{P}}$ for
some tagged partition $\mathcal{P}$ (`poly.tex:162`). -/
def IsPolydiagonalSubspace (Δ : Submodule ℝ (Fin n → ℝ)) : Prop :=
  ∃ P : TaggedPartition n, Δ = polydiagonalSubspace P

theorem isPolydiagonalSubspace_def (Δ : Submodule ℝ (Fin n → ℝ)) :
    IsPolydiagonalSubspace Δ = ∃ P : TaggedPartition n, Δ = polydiagonalSubspace P := by
  rfl

@[simp]
theorem isPolydiagonalSubspace_iff (Δ : Submodule ℝ (Fin n → ℝ)) :
    IsPolydiagonalSubspace Δ ↔ ∃ P : TaggedPartition n, Δ = polydiagonalSubspace P :=
  Iff.rfl

/-- A tagged partition has an empty partial involution (synchrony case, `poly.tex:162`). -/
def TaggedPartition.IsSynchrony (P : TaggedPartition n) : Prop :=
  P.dom = ∅

@[simp]
theorem TaggedPartition.isSynchrony_iff (P : TaggedPartition n) :
    P.IsSynchrony ↔ P.dom = ∅ :=
  Iff.rfl

/-- A tagged partition has a non-empty partial involution (anti-synchrony case, `poly.tex:163`). -/
def TaggedPartition.IsAntiSynchrony (P : TaggedPartition n) : Prop :=
  P.dom.Nonempty

@[simp]
theorem TaggedPartition.isAntiSynchrony_iff (P : TaggedPartition n) :
    P.IsAntiSynchrony ↔ P.dom.Nonempty :=
  Iff.rfl

/-- A polydiagonal subspace $\Delta_{\mathcal{P}}$ is a *synchrony subspace* if the partial
involution is empty (`poly.tex:162`). -/
def IsSynchronySubspace (Δ : Submodule ℝ (Fin n → ℝ)) : Prop :=
  ∃ P : TaggedPartition n, P.IsSynchrony ∧ Δ = polydiagonalSubspace P

@[simp]
theorem isSynchronySubspace_iff (Δ : Submodule ℝ (Fin n → ℝ)) :
    IsSynchronySubspace Δ ↔ ∃ P : TaggedPartition n, P.IsSynchrony ∧ Δ = polydiagonalSubspace P :=
  Iff.rfl

/-- A polydiagonal subspace $\Delta_{\mathcal{P}}$ is an *anti-synchrony subspace* if the partial
involution is non-empty (`poly.tex:163`). -/
def IsAntiSynchronySubspace (Δ : Submodule ℝ (Fin n → ℝ)) : Prop :=
  ∃ P : TaggedPartition n, P.IsAntiSynchrony ∧ Δ = polydiagonalSubspace P

@[simp]
theorem isAntiSynchronySubspace_iff (Δ : Submodule ℝ (Fin n → ℝ)) :
    IsAntiSynchronySubspace Δ ↔
      ∃ P : TaggedPartition n, P.IsAntiSynchrony ∧ Δ = polydiagonalSubspace P :=
  Iff.rfl

/-! ### Section 3: Tagged partition $\mathcal{P}_c$, color set $K_c$, and basis $B_c$ -/

/-- Equivalence class $[i]_c := \{j \mid c_i = c_j\}$ of $i$ under a vector $c \in \mathbb{Z}^n$
(Definition 3.5, `poly.tex:215`). -/
def colorClass (c : Fin n → ℤ) (i : Fin n) : Set (Fin n) :=
  {j : Fin n | c i = c j}

theorem colorClass_def (c : Fin n → ℤ) (i : Fin n) :
    colorClass c i = {j : Fin n | c i = c j} := by
  rfl

@[simp]
theorem mem_colorClass_iff (c : Fin n → ℤ) (i j : Fin n) :
    j ∈ colorClass c i ↔ c i = c j :=
  Iff.rfl

/-- The partition $\mathcal{P}_c := \{[i]_c \mid i \in \mathrm{Fin}\ n\}$ induced by
$c \in \mathbb{Z}^n$ (Definition 3.5, `poly.tex:216`). -/
def colorParts (c : Fin n → ℤ) : Set (Set (Fin n)) :=
  Set.range (colorClass c)

theorem colorParts_def (c : Fin n → ℤ) :
    colorParts c = Set.range (colorClass c) := by
  rfl

@[simp]
theorem mem_colorParts_iff (c : Fin n → ℤ) (A : Set (Fin n)) :
    A ∈ colorParts c ↔ ∃ i : Fin n, colorClass c i = A :=
  Iff.rfl

/-- Opposite class $[i]_c^* := \{j \mid c_j = -c_i\}$ of $i$ under $c \in \mathbb{Z}^n$
(Definition 3.5, `poly.tex:216`). -/
def colorClassStar (c : Fin n → ℤ) (i : Fin n) : Set (Fin n) :=
  {j : Fin n | c j = -c i}

theorem colorClassStar_def (c : Fin n → ℤ) (i : Fin n) :
    colorClassStar c i = {j : Fin n | c j = -c i} := by
  rfl

@[simp]
theorem mem_colorClassStar_iff (c : Fin n → ℤ) (i j : Fin n) :
    j ∈ colorClassStar c i ↔ c j = -c i :=
  Iff.rfl

/-- Set-level partial involution $[i] \mapsto [i]^*$ on $\mathcal{P}_c$: for any subset
$A \subseteq \mathrm{Fin}\ n$, `colorStar c A = {j | A ∈ colorParts c ∧ ∃ i ∈ A, c j = -c i}`
(which coincides with `colorClassStar c i` when $A = [i]_c$ and is $\emptyset$ outside
`colorDom c`). -/
def colorStar (c : Fin n → ℤ) (A : Set (Fin n)) : Set (Fin n) :=
  {j : Fin n | A ∈ colorParts c ∧ ∃ i ∈ A, c j = -c i}

theorem colorStar_def (c : Fin n → ℤ) (A : Set (Fin n)) :
    colorStar c A = {j : Fin n | A ∈ colorParts c ∧ ∃ i ∈ A, c j = -c i} := by
  rfl

@[simp]
theorem colorStar_colorClass (c : Fin n → ℤ) (i : Fin n) :
    colorStar c (colorClass c i) = colorClassStar c i := by
  have hmem : colorClass c i ∈ colorParts c := ⟨i, rfl⟩
  ext j
  simp only [colorStar_def, Set.mem_ofPred_eq, mem_colorClass_iff, mem_colorClassStar_iff]
  constructor
  · rintro ⟨_, k, hik, hjk⟩
    omega
  · intro hji
    exact ⟨hmem, i, rfl, hji⟩

/-- Domain $\tilde{\mathcal{P}}_c := \{[i]_c \mid [i]_c^* \neq \emptyset\}$ of the partial
involution on $\mathcal{P}_c$ (Proposition 3.6, `poly.tex:222`). -/
def colorDom (c : Fin n → ℤ) : Set (Set (Fin n)) :=
  {A ∈ colorParts c | (colorStar c A).Nonempty}

theorem colorDom_def (c : Fin n → ℤ) :
    colorDom c = {A ∈ colorParts c | (colorStar c A).Nonempty} := by
  rfl

@[simp]
theorem mem_colorDom_iff (c : Fin n → ℤ) (A : Set (Fin n)) :
    A ∈ colorDom c ↔ A ∈ colorParts c ∧ (colorStar c A).Nonempty :=
  Iff.rfl

/-- Every index $i$ belongs to its color class $[i]_c$. -/
theorem mem_colorClass_self (c : Fin n → ℤ) (i : Fin n) :
    i ∈ colorClass c i := by
  rfl

/-- Two color classes $[i]_c$ and $[j]_c$ are equal if and only if $c_i = c_j$. -/
@[simp]
theorem colorClass_eq_colorClass_iff (c : Fin n → ℤ) (i j : Fin n) :
    colorClass c i = colorClass c j ↔ c i = c j := by
  constructor
  · intro h
    have hj : j ∈ colorClass c i := by
      rw [h]
      exact mem_colorClass_self c j
    exact hj
  · intro hij
    ext k
    simp [hij]

/-- If $c_j = -c_i$, then $[i]_c^* = [j]_c$. -/
theorem colorClassStar_eq_colorClass {c : Fin n → ℤ} {i j : Fin n} (hij : c j = -c i) :
    colorClassStar c i = colorClass c j := by
  ext k
  simp only [mem_colorClassStar_iff, mem_colorClass_iff]
  omega

/-- For any $c \in \mathbb{Z}^n$, $\mathcal{P}_c$ is a partition of $\mathrm{Fin}\ n$. -/
theorem isPartition_colorParts (c : Fin n → ℤ) :
    Setoid.IsPartition (colorParts c) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨i, hi⟩
    have hmem : i ∈ (∅ : Set (Fin n)) := by
      rw [← hi]
      exact mem_colorClass_self c i
    exact Set.notMem_empty i hmem
  · intro i
    refine ⟨colorClass c i, ⟨⟨i, rfl⟩, mem_colorClass_self c i⟩, ?_⟩
    rintro A ⟨⟨j, rfl⟩, hij⟩
    exact (colorClass_eq_colorClass_iff c j i).mpr hij

/-- Proposition 3.6 (`poly.tex:219-231`): for any $c \in \mathbb{Z}^n$ (and in particular any
coloring vector), $\mathcal{P}_c$ endowed with the partial involution
$[i]_c \mapsto [i]_c^* : \tilde{\mathcal{P}}_c \to \tilde{\mathcal{P}}_c$ for
$\tilde{\mathcal{P}}_c = \{[i]_c \mid [i]_c^* \neq \emptyset\}$ is a tagged partition of
$C = \mathrm{Fin}\ n$. -/
def taggedPartitionOfVec (c : Fin n → ℤ) : TaggedPartition n where
  parts := colorParts c
  isPartition := isPartition_colorParts c
  dom := colorDom c
  dom_subset := fun _ h ↦ h.1
  star := colorStar c
  star_mem := by
    rintro A ⟨⟨i, rfl⟩, j, hj⟩
    rw [colorStar_colorClass] at hj ⊢
    rw [mem_colorClassStar_iff] at hj
    rw [colorClassStar_eq_colorClass hj]
    refine ⟨⟨j, rfl⟩, i, ?_⟩
    rw [colorStar_colorClass, mem_colorClassStar_iff]
    omega
  star_involutive := by
    rintro A ⟨⟨i, rfl⟩, j, hj⟩
    rw [colorStar_colorClass] at hj ⊢
    rw [mem_colorClassStar_iff] at hj
    rw [colorClassStar_eq_colorClass hj, colorStar_colorClass,
      colorClassStar_eq_colorClass (i := j) (j := i) (by omega)]
  star_outside := by
    intro A hA
    by_cases hparts : A ∈ colorParts c
    · have hnot : ¬ (colorStar c A).Nonempty := fun hne ↦ hA ⟨hparts, hne⟩
      exact Set.not_nonempty_iff_eq_empty.mp hnot
    · ext j
      simp [colorStar_def, hparts]
  at_most_one_fixed := by
    rintro A ⟨⟨i, rfl⟩, _⟩ B ⟨⟨j, rfl⟩, _⟩ hA hB
    rw [colorStar_colorClass] at hA hB
    have hi : i ∈ colorClassStar c i := by
      rw [hA]
      exact mem_colorClass_self c i
    have hj : j ∈ colorClassStar c j := by
      rw [hB]
      exact mem_colorClass_self c j
    rw [mem_colorClassStar_iff] at hi hj
    rw [colorClass_eq_colorClass_iff]
    omega

@[simp]
theorem taggedPartitionOfVec_parts (c : Fin n → ℤ) :
    (taggedPartitionOfVec c).parts = colorParts c := by
  rfl

@[simp]
theorem taggedPartitionOfVec_dom (c : Fin n → ℤ) :
    (taggedPartitionOfVec c).dom = colorDom c := by
  rfl

@[simp]
theorem taggedPartitionOfVec_star (c : Fin n → ℤ) :
    (taggedPartitionOfVec c).star = colorStar c := by
  rfl

@[simp]
theorem taggedPartitionOfVec_classOf (c : Fin n → ℤ) (i : Fin n) :
    (taggedPartitionOfVec c).classOf i = colorClass c i :=
  (taggedPartitionOfVec c).classOf_eq_of_mem ⟨i, rfl⟩ (mem_colorClass_self c i)

/-- Direct characterization of the polydiagonal subspace $\Delta_{\mathcal{P}_c}$ associated with a
vector $c \in \mathbb{Z}^n$ (`poly.tex:255`):
$\Delta_{\mathcal{P}_c} = \{x \in \mathbb{R}^n \mid x_i = x_j \text{ if } c_i = c_j \text{ and }
x_i = -x_j \text{ if } c_i = -c_j\}$. -/
def colorPolydiagonalSubspace (c : Fin n → ℤ) : Submodule ℝ (Fin n → ℝ) where
  carrier := {x : Fin n → ℝ |
    (∀ i j : Fin n, c i = c j → x i = x j) ∧
    (∀ i j : Fin n, c i = -c j → x i = -x j)}
  add_mem' := by
    rintro x y ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
    refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
    · simp only [Pi.add_apply, hx1 i j hij, hy1 i j hij]
    · simp only [Pi.add_apply, hx2 i j hij, hy2 i j hij]
      ring
  zero_mem' := ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ by simp⟩
  smul_mem' := by
    rintro r x ⟨hx1, hx2⟩
    refine ⟨fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, hx1 i j hij]
    · simp only [Pi.smul_apply, smul_eq_mul, hx2 i j hij]
      ring

@[simp]
theorem mem_colorPolydiagonalSubspace_iff (c : Fin n → ℤ) (x : Fin n → ℝ) :
    x ∈ colorPolydiagonalSubspace c ↔
      (∀ i j : Fin n, c i = c j → x i = x j) ∧
      (∀ i j : Fin n, c i = -c j → x i = -x j) :=
  Iff.rfl

/-- Equation (`poly.tex:255`): the polydiagonal subspace $\Delta_{\mathcal{P}_c}$ of the tagged
partition $\mathcal{P}_c$ coincides with `colorPolydiagonalSubspace c`. -/
theorem polydiagonalSubspace_taggedPartitionOfVec (c : Fin n → ℤ) :
    polydiagonalSubspace (taggedPartitionOfVec c) = colorPolydiagonalSubspace c := by
  ext x
  simp only [mem_polydiagonalSubspace_iff, taggedPartitionOfVec_classOf,
    colorClass_eq_colorClass_iff, taggedPartitionOfVec_star, colorStar_colorClass,
    mem_colorPolydiagonalSubspace_iff]
  refine and_congr_right' ?_
  constructor
  · intro h i j hij
    apply h i j
    exact colorClassStar_eq_colorClass (by omega)
  · intro h i j hstar
    apply h i j
    have hj : j ∈ colorClassStar c i := by
      rw [hstar]
      exact mem_colorClass_self c j
    rw [mem_colorClassStar_iff] at hj
    omega

/-- Characterization of coloring vectors for partitions with empty partial involution
(synchrony subspaces, Proposition 3.9, `poly.tex:275-283`):
$c_1 = 1$ and $1 \le c_i \le 1 + m_i$ for all $i \in \{2, \ldots, n\}$. -/
def IsSynchronyColoringVec (c : Fin n → ℤ) : Prop :=
  (∀ i : Fin n, i.val = 0 → c i = 1) ∧
    ∀ (i : Fin n) (hi : 0 < i.val), 1 ≤ c i ∧ c i ≤ 1 + prefixMax c i hi

theorem isSynchronyColoringVec_def (c : Fin n → ℤ) :
    IsSynchronyColoringVec c =
      ((∀ i : Fin n, i.val = 0 → c i = 1) ∧
        ∀ (i : Fin n) (hi : 0 < i.val), 1 ≤ c i ∧ c i ≤ 1 + prefixMax c i hi) := by
  rfl

@[simp]
theorem isSynchronyColoringVec_iff (c : Fin n → ℤ) :
    IsSynchronyColoringVec c ↔
      (∀ i : Fin n, i.val = 0 → c i = 1) ∧
        ∀ (i : Fin n) (hi : 0 < i.val), 1 ≤ c i ∧ c i ≤ 1 + prefixMax c i hi :=
  Iff.rfl

instance instDecidableIsSynchronyColoringVec (c : Fin n → ℤ) :
    Decidable (IsSynchronyColoringVec c) :=
  inferInstanceAs
    (Decidable
      ((∀ i : Fin n, i.val = 0 → c i = 1) ∧
        ∀ (i : Fin n) (hi : 0 < i.val), 1 ≤ c i ∧ c i ≤ 1 + prefixMax c i hi))

/-- Integer-valued signed Kronecker delta function $\delta_i(j) \in \{-1, 0, 1\}$
(`poly.tex:316-320`). -/
def signedDeltaInt (i j : ℤ) : ℤ :=
  if i = j then 1 else if i = -j then -1 else 0

theorem signedDeltaInt_def (i j : ℤ) :
    signedDeltaInt i j = if i = j then 1 else if i = -j then -1 else 0 := by
  rfl

/-- Real-valued signed Kronecker delta function $\delta_i(j) \in \mathbb{R}$
(`poly.tex:316-320`). -/
def signedDelta (i j : ℤ) : ℝ :=
  if i = j then 1 else if i = -j then -1 else 0

theorem signedDelta_def (i j : ℤ) :
    signedDelta i j = if i = j then 1 else if i = -j then -1 else 0 := by
  rfl

@[simp]
theorem signedDelta_cast (i j : ℤ) :
    (signedDeltaInt i j : ℝ) = signedDelta i j := by
  unfold signedDeltaInt signedDelta
  split_ifs <;> norm_num

/-- The literal display formula $\{|c_i| : 1 \le i \le n\}$ at `poly.tex:313` (which includes $0$
whenever $c$ has a zero entry). -/
def colorSetLiteral (c : Fin n → ℤ) : Finset ℤ :=
  Finset.univ.image (fun i : Fin n ↦ |c i|)

theorem colorSetLiteral_def (c : Fin n → ℤ) :
    colorSetLiteral c = Finset.univ.image (fun i : Fin n ↦ |c i|) := by
  rfl

@[simp]
theorem mem_colorSetLiteral_iff (c : Fin n → ℤ) (k : ℤ) :
    k ∈ colorSetLiteral c ↔ ∃ i : Fin n, |c i| = k := by
  simp [colorSetLiteral_def]

/-- The set of (non-zero) colors $K_c := \{|c_i| : 1 \le i \le n, c_i \neq 0\}$ of a coloring
vector $c \in \mathbb{Z}^n$ (`poly.tex:313, 329-330, 339-340`). -/
def colorSet (c : Fin n → ℤ) : Finset ℤ :=
  (colorSetLiteral c).erase 0

theorem colorSet_def (c : Fin n → ℤ) :
    colorSet c = (colorSetLiteral c).erase 0 := by
  rfl

@[simp]
theorem mem_colorSet_iff (c : Fin n → ℤ) (k : ℤ) :
    k ∈ colorSet c ↔ k ≠ 0 ∧ ∃ i : Fin n, |c i| = k := by
  simp [colorSet_def]

/-- The number of non-zero colors $d = |K_c|$ (`poly.tex:329`). -/
def colorDim (c : Fin n → ℤ) : ℕ :=
  (colorSet c).card

theorem colorDim_def (c : Fin n → ℤ) :
    colorDim c = (colorSet c).card := by
  rfl

/-- Integer basis vector $b^{(k)} := (\delta_k(c_1), \ldots, \delta_k(c_n)) \in \mathbb{Z}^n$
(Proposition 3.12, `poly.tex:325` and Figure 2, `poly.tex:497-510`). -/
def basisVecInt (c : Fin n → ℤ) (k : ℤ) : Fin n → ℤ :=
  fun i ↦ signedDeltaInt k (c i)

theorem basisVecInt_def (c : Fin n → ℤ) (k : ℤ) :
    basisVecInt c k = fun i ↦ signedDeltaInt k (c i) := by
  rfl

@[simp]
theorem basisVecInt_apply (c : Fin n → ℤ) (k : ℤ) (i : Fin n) :
    basisVecInt c k i = signedDeltaInt k (c i) := by
  rfl

/-- Real basis vector $b^{(k)} := (\delta_k(c_1), \ldots, \delta_k(c_n)) \in \mathbb{R}^n$
(Proposition 3.12, `poly.tex:325`). -/
def basisVec (c : Fin n → ℤ) (k : ℤ) : Fin n → ℝ :=
  fun i ↦ signedDelta k (c i)

theorem basisVec_def (c : Fin n → ℤ) (k : ℤ) :
    basisVec c k = fun i ↦ signedDelta k (c i) := by
  rfl

@[simp]
theorem basisVec_apply (c : Fin n → ℤ) (k : ℤ) (i : Fin n) :
    basisVec c k i = signedDelta k (c i) := by
  rfl

theorem basisVec_eq_cast (c : Fin n → ℤ) (k : ℤ) (i : Fin n) :
    (basisVecInt c k i : ℝ) = basisVec c k i :=
  signedDelta_cast k (c i)

/-- The set $B_c := \{b^{(k)} \mid k \in K_c\}$ of basis vectors of $\Delta_{\mathcal{P}_c}$
(Proposition 3.12, `poly.tex:326`). -/
def basisSet (c : Fin n → ℤ) : Set (Fin n → ℝ) :=
  (basisVec c) '' (colorSet c : Set ℤ)

theorem basisSet_def (c : Fin n → ℤ) :
    basisSet c = (basisVec c) '' (colorSet c : Set ℤ) := by
  rfl

@[simp]
theorem mem_basisSet_iff (c : Fin n → ℤ) (v : Fin n → ℝ) :
    v ∈ basisSet c ↔ ∃ k ∈ colorSet c, basisVec c k = v := by
  simp [basisSet_def]

/-- Integer polydiagonal basis matrix
$D_c := [b^{(1)} \ \cdots \ b^{(d)}] \in \{-1, 0, 1\}^{n \times d}$ (`poly.tex:330-332`). -/
def basisMatrixInt (c : Fin n → ℤ) : Matrix (Fin n) (Fin (colorDim c)) ℤ :=
  Matrix.of fun i j ↦ basisVecInt c ((j.val : ℤ) + 1) i

theorem basisMatrixInt_def (c : Fin n → ℤ) :
    basisMatrixInt c = Matrix.of fun i j ↦ basisVecInt c ((j.val : ℤ) + 1) i := by
  rfl

@[simp]
theorem basisMatrixInt_apply (c : Fin n → ℤ) (i : Fin n) (j : Fin (colorDim c)) :
    basisMatrixInt c i j = basisVecInt c ((j.val : ℤ) + 1) i := by
  rfl

/-- Real polydiagonal basis matrix
$D_c := [b^{(1)} \ \cdots \ b^{(d)}] \in \mathbb{R}^{n \times d}$ (`poly.tex:330-332`). -/
def basisMatrix (c : Fin n → ℤ) : Matrix (Fin n) (Fin (colorDim c)) ℝ :=
  Matrix.of fun i j ↦ basisVec c ((j.val : ℤ) + 1) i

theorem basisMatrix_def (c : Fin n → ℤ) :
    basisMatrix c = Matrix.of fun i j ↦ basisVec c ((j.val : ℤ) + 1) i := by
  rfl

@[simp]
theorem basisMatrix_apply (c : Fin n → ℤ) (i : Fin n) (j : Fin (colorDim c)) :
    basisMatrix c i j = basisVec c ((j.val : ℤ) + 1) i := by
  rfl

/-- The index ramp vector $\iota = (1, 2, \ldots, d) \in \mathbb{Z}^d$ used to recover
$c = D_c \iota$ (`poly.tex:335-336`). -/
def iotaVecInt (d : ℕ) : Fin d → ℤ :=
  fun j ↦ (j.val : ℤ) + 1

@[simp]
theorem iotaVecInt_apply (d : ℕ) (j : Fin d) :
    iotaVecInt d j = (j.val : ℤ) + 1 := by
  rfl

/-- Real index ramp vector $\iota = (1, 2, \ldots, d) \in \mathbb{R}^d$ (`poly.tex:335-336`). -/
def iotaVec (d : ℕ) : Fin d → ℝ :=
  fun j ↦ (j.val : ℝ) + 1

@[simp]
theorem iotaVec_apply (d : ℕ) (j : Fin d) :
    iotaVec d j = (j.val : ℝ) + 1 := by
  rfl

/-- A tagged partition $\mathcal{P}$ is *evenly tagged* if the partial involution is fully defined
($\tilde{\mathcal{P}} = \mathcal{P}$) and $|A| = |A^*|$ for all $A \in \mathcal{P}$
(Remark 3.14, `poly.tex:355-357`). -/
def TaggedPartition.IsEvenlyTagged (P : TaggedPartition n) : Prop :=
  P.dom = P.parts ∧ ∀ A ∈ P.parts, A.ncard = (P.star A).ncard

theorem TaggedPartition.isEvenlyTagged_def (P : TaggedPartition n) :
    P.IsEvenlyTagged = (P.dom = P.parts ∧ ∀ A ∈ P.parts, A.ncard = (P.star A).ncard) := by
  rfl

@[simp]
theorem TaggedPartition.isEvenlyTagged_iff (P : TaggedPartition n) :
    P.IsEvenlyTagged ↔ P.dom = P.parts ∧ ∀ A ∈ P.parts, A.ncard = (P.star A).ncard :=
  Iff.rfl

/-! ### Section 4–5: Matrix invariance, coloring preorder, and CSP -/

/-- A subspace $V \le \mathbb{R}^n$ is *invariant* under $M \in \mathbb{R}^{n \times n}$ if
$M V \subseteq V$ (`poly.tex:364-365`). -/
def IsMatrixInvariant (M : Matrix (Fin n) (Fin n) ℝ) (V : Submodule ℝ (Fin n → ℝ)) : Prop :=
  ∀ v ∈ V, M.mulVec v ∈ V

theorem isMatrixInvariant_def (M : Matrix (Fin n) (Fin n) ℝ) (V : Submodule ℝ (Fin n → ℝ)) :
    IsMatrixInvariant M V = (∀ v ∈ V, M.mulVec v ∈ V) := by
  rfl

@[simp]
theorem isMatrixInvariant_iff (M : Matrix (Fin n) (Fin n) ℝ) (V : Submodule ℝ (Fin n → ℝ)) :
    IsMatrixInvariant M V ↔ ∀ v ∈ V, M.mulVec v ∈ V :=
  Iff.rfl

/-- The extended coloring preorder $c^{(1)} \le c^{(2)}$ on vectors in $R^n$
(Remark 4.4, `poly.tex:405-414`):
(1) $c^{(1)}_i = c^{(1)}_j \implies c^{(2)}_i = c^{(2)}_j$ for all distinct $i, j$,
(2) $c^{(1)}_i = -c^{(1)}_j \implies c^{(2)}_i = -c^{(2)}_j$ for all distinct $i, j$,
(3) $c^{(1)}_i = 0 \implies c^{(2)}_i = 0$ for all $i$. -/
def ColoringPreorder {R : Type*} [Neg R] [Zero R] (c₁ c₂ : Fin n → R) : Prop :=
  (∀ i j : Fin n, i ≠ j → c₁ i = c₁ j → c₂ i = c₂ j) ∧
    (∀ i j : Fin n, i ≠ j → c₁ i = -c₁ j → c₂ i = -c₂ j) ∧
    (∀ i : Fin n, c₁ i = 0 → c₂ i = 0)

theorem coloringPreorder_def {R : Type*} [Neg R] [Zero R] (c₁ c₂ : Fin n → R) :
    ColoringPreorder c₁ c₂ =
      ((∀ i j : Fin n, i ≠ j → c₁ i = c₁ j → c₂ i = c₂ j) ∧
        (∀ i j : Fin n, i ≠ j → c₁ i = -c₁ j → c₂ i = -c₂ j) ∧
        (∀ i : Fin n, c₁ i = 0 → c₂ i = 0)) := by
  rfl

@[simp]
theorem coloringPreorder_iff {R : Type*} [Neg R] [Zero R] (c₁ c₂ : Fin n → R) :
    ColoringPreorder c₁ c₂ ↔
      (∀ i j : Fin n, i ≠ j → c₁ i = c₁ j → c₂ i = c₂ j) ∧
        (∀ i j : Fin n, i ≠ j → c₁ i = -c₁ j → c₂ i = -c₂ j) ∧
        (∀ i : Fin n, c₁ i = 0 → c₂ i = 0) :=
  Iff.rfl

instance instDecidableColoringPreorder {R : Type*} [Neg R] [Zero R] [DecidableEq R]
    (c₁ c₂ : Fin n → R) : Decidable (ColoringPreorder c₁ c₂) :=
  inferInstanceAs
    (Decidable
      ((∀ i j : Fin n, i ≠ j → c₁ i = c₁ j → c₂ i = c₂ j) ∧
        (∀ i j : Fin n, i ≠ j → c₁ i = -c₁ j → c₂ i = -c₂ j) ∧
        (∀ i : Fin n, c₁ i = 0 → c₂ i = 0)))

/-- The constraint satisfaction problem (CSP) of Figure 2 (`\label{fig:CSP}`, `poly.tex:470-545`)
for an integer matrix $M \in \mathbb{Z}^{n \times n}$ and decision vector $c \in \mathbb{Z}^n$:
1. Domain bounds $-i + 1 \le c_i \le i$ for all $1 \le i \le n$;
2. Coloring vector constraints $-m_i \le c_i \le 1 + m_i$ for $i \in \{2, \ldots, n\}$;
3. $M$-invariance constraints for $k \in \{1, \ldots, n - 1\}$ and $w^{(k)} = M b^{(k)}$:
   $c_i = 0 \implies w^{(k)}_i = 0$ for all $i$, and
   $c_i = c_j \implies w^{(k)}_i = w^{(k)}_j$ and $c_i = -c_j \implies w^{(k)}_i = -w^{(k)}_j$
   for all $j < i$. -/
def SatisfiesCSP (M : Matrix (Fin n) (Fin n) ℤ) (c : Fin n → ℤ) : Prop :=
  (∀ i : Fin n, -((i.val : ℤ) + 1) + 1 ≤ c i ∧ c i ≤ (i.val : ℤ) + 1) ∧
    (∀ (i : Fin n) (hi : 0 < i.val), -prefixMax c i hi ≤ c i ∧ c i ≤ 1 + prefixMax c i hi) ∧
    (∀ k ∈ Finset.Ico (1 : ℤ) (n : ℤ),
      let w := M.mulVec (basisVecInt c k)
      (∀ i : Fin n, c i = 0 → w i = 0) ∧
        (∀ i j : Fin n, j < i → c i = c j → w i = w j) ∧
        (∀ i j : Fin n, j < i → c i = -c j → w i = -w j))

theorem satisfiesCSP_def (M : Matrix (Fin n) (Fin n) ℤ) (c : Fin n → ℤ) :
    SatisfiesCSP M c =
      ((∀ i : Fin n, -((i.val : ℤ) + 1) + 1 ≤ c i ∧ c i ≤ (i.val : ℤ) + 1) ∧
        (∀ (i : Fin n) (hi : 0 < i.val), -prefixMax c i hi ≤ c i ∧ c i ≤ 1 + prefixMax c i hi) ∧
        (∀ k ∈ Finset.Ico (1 : ℤ) (n : ℤ),
          let w := M.mulVec (basisVecInt c k)
          (∀ i : Fin n, c i = 0 → w i = 0) ∧
            (∀ i j : Fin n, j < i → c i = c j → w i = w j) ∧
            (∀ i j : Fin n, j < i → c i = -c j → w i = -w j))) := by
  rfl

@[simp]
theorem satisfiesCSP_iff (M : Matrix (Fin n) (Fin n) ℤ) (c : Fin n → ℤ) :
    SatisfiesCSP M c ↔
      (∀ i : Fin n, -((i.val : ℤ) + 1) + 1 ≤ c i ∧ c i ≤ (i.val : ℤ) + 1) ∧
        (∀ (i : Fin n) (hi : 0 < i.val), -prefixMax c i hi ≤ c i ∧ c i ≤ 1 + prefixMax c i hi) ∧
        (∀ k ∈ Finset.Ico (1 : ℤ) (n : ℤ),
          let w := M.mulVec (basisVecInt c k)
          (∀ i : Fin n, c i = 0 → w i = 0) ∧
            (∀ i j : Fin n, j < i → c i = c j → w i = w j) ∧
            (∀ i j : Fin n, j < i → c i = -c j → w i = -w j)) :=
  Iff.rfl

instance instDecidableSatisfiesCSP (M : Matrix (Fin n) (Fin n) ℤ) (c : Fin n → ℤ) :
    Decidable (SatisfiesCSP M c) :=
  inferInstanceAs
    (Decidable
      ((∀ i : Fin n, -((i.val : ℤ) + 1) + 1 ≤ c i ∧ c i ≤ (i.val : ℤ) + 1) ∧
        (∀ (i : Fin n) (hi : 0 < i.val), -prefixMax c i hi ≤ c i ∧ c i ≤ 1 + prefixMax c i hi) ∧
        (∀ k ∈ Finset.Ico (1 : ℤ) (n : ℤ),
          let w := M.mulVec (basisVecInt c k)
          (∀ i : Fin n, c i = 0 → w i = 0) ∧
            (∀ i j : Fin n, j < i → c i = c j → w i = w j) ∧
            (∀ i j : Fin n, j < i → c i = -c j → w i = -w j))))

/-! ### Section 7: Signed automorphism group and AIS -/

/-- The group $\Gamma := \mathrm{Aut}(G) \times \mathbb{Z}^*$ of graph automorphisms
($G \simeq_g G$) paired with signs $\sigma \in \{-1, 1\} = \mathbb{Z}^\times$
(`poly.tex:654-655`). -/
abbrev SignedAut (G : SimpleGraph (Fin n)) : Type :=
  (G ≃g G) × ℤˣ

/-- Action of $(\phi, \sigma) \in \Gamma = \mathrm{Aut}(G) \times \mathbb{Z}^*$ on
$x \in \mathbb{R}^n$ given by $((\phi, \sigma) x)_i := \sigma x_{\phi(i)}$ (`poly.tex:656`). -/
def signedAutAct {G : SimpleGraph (Fin n)} (g : SignedAut G) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ ((g.2 : ℤ) : ℝ) * x (g.1 i)

theorem signedAutAct_def {G : SimpleGraph (Fin n)} (g : SignedAut G) (x : Fin n → ℝ) :
    signedAutAct g x = fun i ↦ ((g.2 : ℤ) : ℝ) * x (g.1 i) := by
  rfl

@[simp]
theorem signedAutAct_apply {G : SimpleGraph (Fin n)} (g : SignedAut G) (x : Fin n → ℝ)
    (i : Fin n) : signedAutAct g x i = ((g.2 : ℤ) : ℝ) * x (g.1 i) := by
  rfl

/-- Linear map $x \mapsto (\phi, \sigma) x$ on $\mathbb{R}^n$ induced by
$g = (\phi, \sigma) \in \Gamma$. -/
def signedAutLinearMap {G : SimpleGraph (Fin n)} (g : SignedAut G) :
    (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun := signedAutAct g
  map_add' x y := by
    ext i
    simp [mul_add]
  map_smul' r x := by
    ext i
    simp [mul_left_comm]

@[simp]
theorem signedAutLinearMap_apply {G : SimpleGraph (Fin n)} (g : SignedAut G) (x : Fin n → ℝ) :
    signedAutLinearMap g x = signedAutAct g x := by
  rfl

/-- Action of $g = (\phi, \sigma) \in \Gamma$ on subspaces $V \le \mathbb{R}^n$ given by
$(\phi, \sigma) V := \{(\phi, \sigma) x \mid x \in V\}$ (`poly.tex:657-658`). -/
def signedAutSubmodule {G : SimpleGraph (Fin n)} (g : SignedAut G)
    (V : Submodule ℝ (Fin n → ℝ)) : Submodule ℝ (Fin n → ℝ) :=
  V.map (signedAutLinearMap g)

@[simp]
theorem mem_signedAutSubmodule_iff {G : SimpleGraph (Fin n)} (g : SignedAut G)
    (V : Submodule ℝ (Fin n → ℝ)) (y : Fin n → ℝ) :
    y ∈ signedAutSubmodule g V ↔ ∃ x ∈ V, signedAutAct g x = y := by
  rfl

/-- The point stabilizer $\mathrm{pStab}(V) := \{(\phi, \sigma) \in \Gamma \mid \forall x \in V,
(\phi, \sigma) x = x\}$ of a subspace $V \le \mathbb{R}^n$ (`poly.tex:660-661`). -/
def pStab (G : SimpleGraph (Fin n)) (V : Submodule ℝ (Fin n → ℝ)) : Set (SignedAut G) :=
  {g : SignedAut G | ∀ x ∈ V, signedAutAct g x = x}

theorem pStab_def (G : SimpleGraph (Fin n)) (V : Submodule ℝ (Fin n → ℝ)) :
    pStab G V = {g : SignedAut G | ∀ x ∈ V, signedAutAct g x = x} := by
  rfl

@[simp]
theorem mem_pStab_iff (G : SimpleGraph (Fin n)) (V : Submodule ℝ (Fin n → ℝ)) (g : SignedAut G) :
    g ∈ pStab G V ↔ ∀ x ∈ V, signedAutAct g x = x :=
  Iff.rfl

/-- The fixed point subspace
$\mathrm{Fix}(\Theta) := \{x \in \mathbb{R}^n \mid \forall g \in \Theta, g x = x\}$ of a
subset/subgroup $\Theta \subseteq \Gamma$ (`poly.tex:663-665`). -/
def fixSubspace (G : SimpleGraph (Fin n)) (Θ : Set (SignedAut G)) :
    Submodule ℝ (Fin n → ℝ) where
  carrier := {x : Fin n → ℝ | ∀ g ∈ Θ, signedAutAct g x = x}
  add_mem' {x y} hx hy g hg := by
    ext i
    have hxi := congrFun (hx g hg) i
    have hyi := congrFun (hy g hg) i
    simp only [signedAutAct_apply, Pi.add_apply] at hxi hyi ⊢
    linarith
  zero_mem' g _ := by
    ext i
    simp
  smul_mem' r {x} hx g hg := by
    ext i
    have hxi := congrFun (hx g hg) i
    simp only [signedAutAct_apply, Pi.smul_apply, smul_eq_mul] at hxi ⊢
    rw [← mul_left_comm, hxi]

@[simp]
theorem mem_fixSubspace_iff (G : SimpleGraph (Fin n)) (Θ : Set (SignedAut G)) (x : Fin n → ℝ) :
    x ∈ fixSubspace G Θ ↔ ∀ g ∈ Θ, signedAutAct g x = x :=
  Iff.rfl

/-- An $M$-invariant polydiagonal subspace $V \le \mathbb{R}^n$ is an *Anomalous Invariant Subspace*
(AIS) if $\mathrm{Fix}(\mathrm{pStab}(V)) \neq V$ (`poly.tex:666-669`). -/
def IsAnomalousInvariantSubspace (G : SimpleGraph (Fin n)) (M : Matrix (Fin n) (Fin n) ℝ)
    (V : Submodule ℝ (Fin n → ℝ)) : Prop :=
  IsPolydiagonalSubspace V ∧ IsMatrixInvariant M V ∧ fixSubspace G (pStab G V) ≠ V

theorem isAnomalousInvariantSubspace_def (G : SimpleGraph (Fin n)) (M : Matrix (Fin n) (Fin n) ℝ)
    (V : Submodule ℝ (Fin n → ℝ)) :
    IsAnomalousInvariantSubspace G M V =
      (IsPolydiagonalSubspace V ∧ IsMatrixInvariant M V ∧ fixSubspace G (pStab G V) ≠ V) := by
  rfl

@[simp]
theorem isAnomalousInvariantSubspace_iff (G : SimpleGraph (Fin n)) (M : Matrix (Fin n) (Fin n) ℝ)
    (V : Submodule ℝ (Fin n → ℝ)) :
    IsAnomalousInvariantSubspace G M V ↔
      IsPolydiagonalSubspace V ∧ IsMatrixInvariant M V ∧ fixSubspace G (pStab G V) ≠ V :=
  Iff.rfl

end Papers.arxiv_2411_10904
