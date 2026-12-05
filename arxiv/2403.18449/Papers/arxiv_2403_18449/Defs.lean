module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. V. Lawson, A. Vdovina, "Generalizations
   of free monoids", arXiv:2403.18449, https://arxiv.org/abs/2403.18449. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Semigroup.ReesQuotient
public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Algebra.Group.Pi.Basic

/-!
# Foundations for $k$-Monoids, Alignment, and Generalized $k$-Monoids

Core definitions and elementary API from Sections 2, 3, and 5 of Lawson and Vdovina,
*Generalizations of free monoids* (`arXiv:2403.18449`):

- Unique factorization properties (`HasOneUFP`, `IsKMonoid`, `IsStrictKMonoid`).
- Right ideals, single and finite alignment, comparability, generalized prefix codes, and
  essentiality (`rightPrincipal`, `rightIdealSet`, `IsSinglyAligned`, `IsFinitelyAligned`,
  `IsComparable`, `IsGeneralizedPrefixCode`, `IsDependentOn`, `IsMaximalPrefixCode`,
  `IsEssentialRightIdeal`).
- Size maps and generalized $k$-monoids (`IsSizeMap`, `IsGeneralizedKMonoid`).

Basic structural theorems (`lem:basic-UFP`, `them:one`, `lem:prod`, `cor:kfree-is-kmonoid`,
`lem:needed-later`, `lem:alg-properties`, `lem:levi`, `lem:teeth`, `cor:strict`) live in
`Papers/arxiv_2403_18449/KMonoidBasics.lean`.
-/

universe u v

public section

namespace Papers.arxiv_2403_18449

/-! ### 1. Basis Vectors and Size Homomorphisms -/

section BasisAndSize

/-- The $i$-th standard basis vector $\mathbf{e}_i \in \mathbb{N}^k$. -/
@[expose] def basisVec {k : ℕ} (i : Fin k) : Fin k → ℕ :=
  Pi.single i 1

/-- Definitional unfolding of `basisVec`. -/
lemma basisVec_def {k : ℕ} (i : Fin k) : basisVec i = Pi.single i 1 :=
  rfl

@[simp, grind =]
theorem basisVec_self {k : ℕ} (i : Fin k) : basisVec i i = 1 :=
  Pi.single_eq_same i 1

@[simp, grind =]
theorem basisVec_ne {k : ℕ} {i j : Fin k} (h : j ≠ i) : basisVec i j = 0 :=
  Pi.single_eq_of_ne h 1

theorem basisVec_apply {k : ℕ} (i j : Fin k) :
    basisVec i j = if j = i then 1 else 0 :=
  Pi.single_apply i 1 j

theorem basisVec_inj {k : ℕ} {i j : Fin k} (h : basisVec i = basisVec j) : i = j := by
  by_contra hne
  have h1 := congrFun h i
  rw [basisVec_self, basisVec_ne hne] at h1
  exact one_ne_zero h1

/-- Additive size vector `size δ x : Fin k → ℕ` associated to `δ : S →* Multiplicative (Fin k → ℕ)`.
-/
@[expose] def size {k : ℕ} {S : Type*} [Monoid S]
    (δ : S →* Multiplicative (Fin k → ℕ)) (x : S) : Fin k → ℕ :=
  Multiplicative.toAdd (δ x)

lemma size_def {k : ℕ} {S : Type*} [Monoid S]
    (δ : S →* Multiplicative (Fin k → ℕ)) (x : S) :
    size δ x = Multiplicative.toAdd (δ x) :=
  rfl

@[simp, grind =]
theorem size_one {k : ℕ} {S : Type*} [Monoid S]
    (δ : S →* Multiplicative (Fin k → ℕ)) :
    size δ (1 : S) = 0 := by
  simp [size_def]

@[simp, grind =]
theorem size_mul {k : ℕ} {S : Type*} [Monoid S]
    (δ : S →* Multiplicative (Fin k → ℕ)) (x y : S) :
    size δ (x * y) = size δ x + size δ y := by
  simp [size_def, map_mul]

/-- The unique monoid homomorphism `Multiplicative (Fin k₁ → ℕ) × Multiplicative (Fin k₂ → ℕ)`
to `Multiplicative (Fin (k₁ + k₂) → ℕ)` concatenating tuples (`μ` in Section 3). -/
@[expose] def appendSizeHom (k₁ k₂ : ℕ) :
    Multiplicative (Fin k₁ → ℕ) × Multiplicative (Fin k₂ → ℕ) →*
      Multiplicative (Fin (k₁ + k₂) → ℕ) where
  toFun p := Multiplicative.ofAdd
    (Fin.append (Multiplicative.toAdd p.1) (Multiplicative.toAdd p.2))
  map_one' := by
    ext i
    refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i <;> simp
  map_mul' p q := by
    apply Multiplicative.toAdd.injective
    ext i
    refine Fin.addCases (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i <;> simp

lemma appendSizeHom_def (k₁ k₂ : ℕ)
    (p : Multiplicative (Fin k₁ → ℕ) × Multiplicative (Fin k₂ → ℕ)) :
    appendSizeHom k₁ k₂ p =
      Multiplicative.ofAdd (Fin.append (Multiplicative.toAdd p.1) (Multiplicative.toAdd p.2)) :=
  rfl

@[simp, grind =]
theorem appendSizeHom_apply_castAdd {k₁ k₂ : ℕ}
    (p : Multiplicative (Fin k₁ → ℕ) × Multiplicative (Fin k₂ → ℕ)) (i : Fin k₁) :
    Multiplicative.toAdd (appendSizeHom k₁ k₂ p) (Fin.castAdd k₂ i) =
      Multiplicative.toAdd p.1 i := by
  simp [appendSizeHom_def]

@[simp, grind =]
theorem appendSizeHom_apply_natAdd {k₁ k₂ : ℕ}
    (p : Multiplicative (Fin k₁ → ℕ) × Multiplicative (Fin k₂ → ℕ)) (i : Fin k₂) :
    Multiplicative.toAdd (appendSizeHom k₁ k₂ p) (Fin.natAdd k₁ i) =
      Multiplicative.toAdd p.2 i := by
  simp [appendSizeHom_def]

/-- Product size homomorphism for `S × T`. -/
@[expose] def prodSizeHom {k₁ k₂ : ℕ} {S T : Type*} [Monoid S] [Monoid T]
    (δS : S →* Multiplicative (Fin k₁ → ℕ))
    (δT : T →* Multiplicative (Fin k₂ → ℕ)) :
    S × T →* Multiplicative (Fin (k₁ + k₂) → ℕ) :=
  (appendSizeHom k₁ k₂).comp (δS.prodMap δT)

lemma prodSizeHom_def {k₁ k₂ : ℕ} {S T : Type*} [Monoid S] [Monoid T]
    (δS : S →* Multiplicative (Fin k₁ → ℕ))
    (δT : T →* Multiplicative (Fin k₂ → ℕ)) (p : S × T) :
    prodSizeHom δS δT p = appendSizeHom k₁ k₂ (δS p.1, δT p.2) :=
  rfl

@[simp, grind =]
theorem size_prodSizeHom_castAdd {k₁ k₂ : ℕ} {S T : Type*} [Monoid S] [Monoid T]
    (δS : S →* Multiplicative (Fin k₁ → ℕ))
    (δT : T →* Multiplicative (Fin k₂ → ℕ)) (p : S × T) (i : Fin k₁) :
    size (prodSizeHom δS δT) p (Fin.castAdd k₂ i) = size δS p.1 i := by
  simp [size_def, prodSizeHom_def]

@[simp, grind =]
theorem size_prodSizeHom_natAdd {k₁ k₂ : ℕ} {S T : Type*} [Monoid S] [Monoid T]
    (δS : S →* Multiplicative (Fin k₁ → ℕ))
    (δT : T →* Multiplicative (Fin k₂ → ℕ)) (p : S × T) (i : Fin k₂) :
    size (prodSizeHom δS δT) p (Fin.natAdd k₁ i) = size δT p.2 i := by
  simp [size_def, prodSizeHom_def]

/-- Canonical size homomorphism on the finite product `Π i : Fin k, FreeMonoid (A i)`. -/
@[expose] def piFreeMonoidSizeHom {k : ℕ} (A : Fin k → Type*) :
    ((i : Fin k) → FreeMonoid (A i)) →* Multiplicative (Fin k → ℕ) where
  toFun x := Multiplicative.ofAdd (fun i ↦ (x i).toList.length)
  map_one' := by ext i; simp
  map_mul' x y := by
    apply Multiplicative.toAdd.injective
    ext i
    simp [FreeMonoid.toList_mul]

lemma piFreeMonoidSizeHom_def {k : ℕ} (A : Fin k → Type*)
    (x : (i : Fin k) → FreeMonoid (A i)) :
    piFreeMonoidSizeHom A x = Multiplicative.ofAdd (fun i ↦ (x i).toList.length) :=
  rfl

@[simp, grind =]
theorem size_piFreeMonoidSizeHom {k : ℕ} (A : Fin k → Type*)
    (x : (i : Fin k) → FreeMonoid (A i)) (i : Fin k) :
    size (piFreeMonoidSizeHom A) x i = (x i).toList.length :=
  rfl

end BasisAndSize

/-! ### 2. Unique Factorization Property, $k$-Monoids, Alignment, and Generalized $k$-Monoids -/

section CoreDefs

/-- The 1-dimensional unique factorization property (UFP) for `θ : S →* Multiplicative ℕ`. -/
@[expose] def HasOneUFP {S : Type*} [Monoid S] (θ : S →* Multiplicative ℕ) : Prop :=
  ∀ a : S, ∀ m n : ℕ, Multiplicative.toAdd (θ a) = m + n →
    ∃ b c : S, a = b * c ∧ Multiplicative.toAdd (θ b) = m ∧ Multiplicative.toAdd (θ c) = n ∧
      ∀ b' c' : S, a = b' * c' →
        Multiplicative.toAdd (θ b') = m → Multiplicative.toAdd (θ c') = n →
          b' = b ∧ c' = c

lemma hasOneUFP_def {S : Type*} [Monoid S] (θ : S →* Multiplicative ℕ) :
    HasOneUFP θ =
      (∀ a : S, ∀ m n : ℕ, Multiplicative.toAdd (θ a) = m + n →
        ∃ b c : S, a = b * c ∧ Multiplicative.toAdd (θ b) = m ∧ Multiplicative.toAdd (θ c) = n ∧
          ∀ b' c' : S, a = b' * c' →
            Multiplicative.toAdd (θ b') = m → Multiplicative.toAdd (θ c') = n →
              b' = b ∧ c' = c) :=
  rfl

@[simp, grind =]
theorem hasOneUFP_iff {S : Type*} [Monoid S] {θ : S →* Multiplicative ℕ} :
    HasOneUFP θ ↔
      ∀ a : S, ∀ m n : ℕ, Multiplicative.toAdd (θ a) = m + n →
        ∃ b c : S, a = b * c ∧ Multiplicative.toAdd (θ b) = m ∧ Multiplicative.toAdd (θ c) = n ∧
          ∀ b' c' : S, a = b' * c' →
            Multiplicative.toAdd (θ b') = m → Multiplicative.toAdd (θ c') = n →
              b' = b ∧ c' = c :=
  Iff.rfl

/-- A monoid $S$ with homomorphism `δ : S →* Multiplicative (Fin k → ℕ)` is a *$k$-monoid*
if `δ` satisfies the unique factorization property (UFP). -/
@[expose] def IsKMonoid {k : ℕ} {S : Type*} [Monoid S]
    (δ : S →* Multiplicative (Fin k → ℕ)) : Prop :=
  ∀ a : S, ∀ m n : Fin k → ℕ, size δ a = m + n →
    ∃ b c : S, a = b * c ∧ size δ b = m ∧ size δ c = n ∧
      ∀ b' c' : S, a = b' * c' → size δ b' = m → size δ c' = n → b' = b ∧ c' = c

lemma isKMonoid_def {k : ℕ} {S : Type*} [Monoid S]
    (δ : S →* Multiplicative (Fin k → ℕ)) :
    IsKMonoid δ =
      (∀ a : S, ∀ m n : Fin k → ℕ, size δ a = m + n →
        ∃ b c : S, a = b * c ∧ size δ b = m ∧ size δ c = n ∧
          ∀ b' c' : S, a = b' * c' → size δ b' = m → size δ c' = n → b' = b ∧ c' = c) :=
  rfl

@[simp, grind =]
theorem isKMonoid_iff {k : ℕ} {S : Type*} [Monoid S]
    {δ : S →* Multiplicative (Fin k → ℕ)} :
    IsKMonoid δ ↔
      ∀ a : S, ∀ m n : Fin k → ℕ, size δ a = m + n →
        ∃ b c : S, a = b * c ∧ size δ b = m ∧ size δ c = n ∧
          ∀ b' c' : S, a = b' * c' → size δ b' = m → size δ c' = n → b' = b ∧ c' = c :=
  Iff.rfl

theorem IsKMonoid.exists_mul {k : ℕ} {S : Type*} [Monoid S]
    {δ : S →* Multiplicative (Fin k → ℕ)} (hδ : IsKMonoid δ)
    {a : S} {m n : Fin k → ℕ} (h : size δ a = m + n) :
    ∃ b c : S, a = b * c ∧ size δ b = m ∧ size δ c = n := by
  obtain ⟨b, c, hab, hb, hc, _⟩ := hδ a m n h
  exact ⟨b, c, hab, hb, hc⟩

theorem IsKMonoid.eq_of_mul_eq {k : ℕ} {S : Type*} [Monoid S]
    {δ : S →* Multiplicative (Fin k → ℕ)} (hδ : IsKMonoid δ)
    {b₁ c₁ b₂ c₂ : S} (hmul : b₁ * c₁ = b₂ * c₂)
    (hb : size δ b₁ = size δ b₂) (hc : size δ c₁ = size δ c₂) :
    b₁ = b₂ ∧ c₁ = c₂ := by
  obtain ⟨b, c, _, _, _, huniq⟩ := hδ (b₁ * c₁) (size δ b₁) (size δ c₁) (size_mul δ b₁ c₁)
  obtain ⟨rfl, rfl⟩ := huniq b₁ c₁ rfl rfl rfl
  obtain ⟨h1, h2⟩ := huniq b₂ c₂ hmul hb.symm hc.symm
  exact ⟨h1.symm, h2.symm⟩

/-- A $k$-monoid `(S, δ)` is *strict* if `δ` is surjective onto `ℕ^k`. -/
@[expose] def IsStrictKMonoid {k : ℕ} {S : Type*} [Monoid S]
    (δ : S →* Multiplicative (Fin k → ℕ)) : Prop :=
  IsKMonoid δ ∧ Function.Surjective δ

lemma isStrictKMonoid_def {k : ℕ} {S : Type*} [Monoid S]
    (δ : S →* Multiplicative (Fin k → ℕ)) :
    IsStrictKMonoid δ = (IsKMonoid δ ∧ Function.Surjective δ) :=
  rfl

@[simp, grind =]
theorem isStrictKMonoid_iff {k : ℕ} {S : Type*} [Monoid S]
    {δ : S →* Multiplicative (Fin k → ℕ)} :
    IsStrictKMonoid δ ↔ IsKMonoid δ ∧ Function.Surjective δ :=
  Iff.rfl

theorem IsStrictKMonoid.exists_size_eq {k : ℕ} {S : Type*} [Monoid S]
    {δ : S →* Multiplicative (Fin k → ℕ)} (hδ : IsStrictKMonoid δ) (m : Fin k → ℕ) :
    ∃ x : S, size δ x = m := by
  obtain ⟨x, hx⟩ := hδ.2 (Multiplicative.ofAdd m)
  exact ⟨x, congrArg Multiplicative.toAdd hx⟩

/-- The principal right ideal $a S = \{a s \mid s \in S\}$ in a monoid $S$. -/
@[expose] def rightPrincipal (S : Type*) [Monoid S] (a : S) : Set S :=
  {x : S | ∃ s : S, x = a * s}

lemma rightPrincipal_def (S : Type*) [Monoid S] (a : S) :
    rightPrincipal S a = {x : S | ∃ s : S, x = a * s} :=
  rfl

@[simp, grind =]
theorem mem_rightPrincipal_iff {S : Type*} [Monoid S] {a x : S} :
    x ∈ rightPrincipal S a ↔ ∃ s : S, x = a * s :=
  Iff.rfl

theorem self_mem_rightPrincipal (S : Type*) [Monoid S] (a : S) :
    a ∈ rightPrincipal S a :=
  ⟨1, (mul_one a).symm⟩

theorem mul_mem_rightPrincipal (S : Type*) [Monoid S] (a s : S) :
    a * s ∈ rightPrincipal S a :=
  ⟨s, rfl⟩

theorem rightPrincipal_subset_of_mem {S : Type*} [Monoid S] {a b : S}
    (hab : b ∈ rightPrincipal S a) :
    rightPrincipal S b ⊆ rightPrincipal S a := by
  rintro x ⟨t, rfl⟩
  obtain ⟨s, rfl⟩ := hab
  exact ⟨s * t, mul_assoc a s t⟩

/-- Bridge between `rightPrincipal` and `Semigroup.rightPrincipalIdeal` from `PaperLib`. -/
theorem rightPrincipal_eq_semigroup_rightPrincipalIdeal (S : Type*) [Monoid S] (a : S) :
    rightPrincipal S a = Semigroup.rightPrincipalIdeal a := by
  ext x
  rw [mem_rightPrincipal_iff, Semigroup.mem_rightPrincipalIdeal_iff, Semigroup.greenRLE_iff]
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨(s : WithOne S), (WithOne.coe_mul a s).symm⟩
  · rintro ⟨u, hu⟩
    cases u with
    | one =>
      have : a = x := WithOne.coe_inj.mp ((mul_one (a : WithOne S)).symm.trans hu)
      exact ⟨1, this.symm.trans (mul_one a).symm⟩
    | coe s =>
      exact ⟨s, (WithOne.coe_inj.mp ((WithOne.coe_mul a s).trans hu)).symm⟩

/-- The right ideal $X S = \{x s \mid x \in X, s \in S\}$ generated by a subset $X \subseteq S$.
-/
@[expose] def rightIdealSet (S : Type*) [Monoid S] (X : Set S) : Set S :=
  {y : S | ∃ x ∈ X, ∃ s : S, y = x * s}

lemma rightIdealSet_def (S : Type*) [Monoid S] (X : Set S) :
    rightIdealSet S X = {y : S | ∃ x ∈ X, ∃ s : S, y = x * s} :=
  rfl

@[simp, grind =]
theorem mem_rightIdealSet_iff {S : Type*} [Monoid S] {X : Set S} {y : S} :
    y ∈ rightIdealSet S X ↔ ∃ x ∈ X, ∃ s : S, y = x * s :=
  Iff.rfl

@[simp, grind =]
theorem rightIdealSet_empty (S : Type*) [Monoid S] :
    rightIdealSet S ∅ = ∅ := by
  ext x; simp

@[simp, grind =]
theorem rightIdealSet_singleton (S : Type*) [Monoid S] (a : S) :
    rightIdealSet S {a} = rightPrincipal S a := by
  ext x; simp

theorem subset_rightIdealSet {S : Type*} [Monoid S] {X : Set S} :
    X ⊆ rightIdealSet S X :=
  fun x hx ↦ ⟨x, hx, 1, (mul_one x).symm⟩

theorem mul_mem_rightIdealSet {S : Type*} [Monoid S] {X : Set S} {y : S}
    (hy : y ∈ rightIdealSet S X) (t : S) :
    y * t ∈ rightIdealSet S X := by
  obtain ⟨x, hx, s, rfl⟩ := hy
  exact ⟨x, hx, s * t, mul_assoc x s t⟩

theorem rightIdealSet_subset_of_subset {S : Type*} [Monoid S] {X Y : Set S}
    (h : X ⊆ rightIdealSet S Y) :
    rightIdealSet S X ⊆ rightIdealSet S Y := by
  rintro z ⟨x, hx, s, rfl⟩
  exact mul_mem_rightIdealSet (h hx) s

@[simp, grind =]
theorem rightIdealSet_univ (S : Type*) [Monoid S] :
    rightIdealSet S Set.univ = Set.univ := by
  ext x; exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨x, trivial, 1, (mul_one x).symm⟩⟩

theorem rightIdealSet_union (S : Type*) [Monoid S] (X Y : Set S) :
    rightIdealSet S (X ∪ Y) = rightIdealSet S X ∪ rightIdealSet S Y := by
  ext z
  simp only [mem_rightIdealSet_iff, Set.mem_union]
  constructor
  · rintro ⟨x, hx | hx, s, rfl⟩
    · exact Or.inl ⟨x, hx, s, rfl⟩
    · exact Or.inr ⟨x, hx, s, rfl⟩
  · rintro (⟨x, hx, s, rfl⟩ | ⟨x, hx, s, rfl⟩)
    · exact ⟨x, Or.inl hx, s, rfl⟩
    · exact ⟨x, Or.inr hx, s, rfl⟩

/-- A monoid $S$ is *singly aligned* if any nonempty intersection $a S \cap b S$ is a principal
right ideal $c S$. -/
@[expose] def IsSinglyAligned (S : Type*) [Monoid S] : Prop :=
  ∀ a b : S, (rightPrincipal S a ∩ rightPrincipal S b).Nonempty →
    ∃ c : S, rightPrincipal S a ∩ rightPrincipal S b = rightPrincipal S c

lemma isSinglyAligned_def (S : Type*) [Monoid S] :
    IsSinglyAligned S =
      (∀ a b : S, (rightPrincipal S a ∩ rightPrincipal S b).Nonempty →
        ∃ c : S, rightPrincipal S a ∩ rightPrincipal S b = rightPrincipal S c) :=
  rfl

@[simp, grind =]
theorem isSinglyAligned_iff {S : Type*} [Monoid S] :
    IsSinglyAligned S ↔
      ∀ a b : S, (rightPrincipal S a ∩ rightPrincipal S b).Nonempty →
        ∃ c : S, rightPrincipal S a ∩ rightPrincipal S b = rightPrincipal S c :=
  Iff.rfl

/-- A monoid $S$ is *finitely aligned* if every intersection $a S \cap b S$ is either empty or
finitely generated as a right ideal. -/
@[expose] def IsFinitelyAligned (S : Type*) [Monoid S] : Prop :=
  ∀ a b : S, (rightPrincipal S a ∩ rightPrincipal S b = ∅) ∨
    ∃ X : Finset S, rightPrincipal S a ∩ rightPrincipal S b = rightIdealSet S (X : Set S)

lemma isFinitelyAligned_def (S : Type*) [Monoid S] :
    IsFinitelyAligned S =
      (∀ a b : S, (rightPrincipal S a ∩ rightPrincipal S b = ∅) ∨
        ∃ X : Finset S, rightPrincipal S a ∩ rightPrincipal S b = rightIdealSet S (X : Set S)) :=
  rfl

@[simp, grind =]
theorem isFinitelyAligned_iff {S : Type*} [Monoid S] :
    IsFinitelyAligned S ↔
      ∀ a b : S, (rightPrincipal S a ∩ rightPrincipal S b = ∅) ∨
        ∃ X : Finset S, rightPrincipal S a ∩ rightPrincipal S b = rightIdealSet S (X : Set S) :=
  Iff.rfl

/-- Every singly aligned monoid is finitely aligned. -/
theorem IsSinglyAligned.isFinitelyAligned {S : Type*} [Monoid S] (h : IsSinglyAligned S) :
    IsFinitelyAligned S := by
  intro a b
  by_cases hne : (rightPrincipal S a ∩ rightPrincipal S b).Nonempty
  · obtain ⟨c, hc⟩ := h a b hne
    exact Or.inr ⟨{c}, by simpa using hc⟩
  · exact Or.inl (Set.not_nonempty_iff_eq_empty.mp hne)

/-- Elements $a, b \in S$ are *comparable* if $a S \cap b S \neq \emptyset$. -/
@[expose] def IsComparable {S : Type*} [Monoid S] (a b : S) : Prop :=
  (rightPrincipal S a ∩ rightPrincipal S b).Nonempty

lemma isComparable_def {S : Type*} [Monoid S] (a b : S) :
    IsComparable a b = (rightPrincipal S a ∩ rightPrincipal S b).Nonempty :=
  rfl

@[simp, grind =]
theorem isComparable_iff {S : Type*} [Monoid S] {a b : S} :
    IsComparable a b ↔ ∃ u v : S, a * u = b * v := by
  rw [isComparable_def]
  constructor
  · rintro ⟨_, ⟨u, rfl⟩, ⟨v, hv⟩⟩
    exact ⟨u, v, hv⟩
  · rintro ⟨u, v, huv⟩
    exact ⟨a * u, ⟨u, rfl⟩, ⟨v, huv⟩⟩

theorem IsComparable.symm {S : Type*} [Monoid S] {a b : S} (h : IsComparable a b) :
    IsComparable b a :=
  let ⟨u, v, huv⟩ := isComparable_iff.mp h
  isComparable_iff.mpr ⟨v, u, huv.symm⟩

theorem IsComparable.refl {S : Type*} [Monoid S] (a : S) : IsComparable a a :=
  isComparable_iff.mpr ⟨1, 1, rfl⟩

/-- A subset $X \subseteq S$ is a *generalized prefix code* if distinct elements of $X$ are
incomparable. -/
@[expose] def IsGeneralizedPrefixCode {S : Type*} [Monoid S] (X : Set S) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ¬ IsComparable x y

lemma isGeneralizedPrefixCode_def {S : Type*} [Monoid S] (X : Set S) :
    IsGeneralizedPrefixCode X = (∀ x ∈ X, ∀ y ∈ X, x ≠ y → ¬ IsComparable x y) :=
  rfl

@[simp, grind =]
theorem isGeneralizedPrefixCode_iff {S : Type*} [Monoid S] {X : Set S} :
    IsGeneralizedPrefixCode X ↔ ∀ x ∈ X, ∀ y ∈ X, IsComparable x y → x = y := by
  rw [isGeneralizedPrefixCode_def]
  constructor
  · intro h x hx y hy hcomp
    by_contra hne
    exact h x hx y hy hne hcomp
  · intro h x hx y hy hne hcomp
    exact hne (h x hx y hy hcomp)

/-- An element $a \in S$ is *dependent on* $X \subseteq S$ if $a u = x v$ for some $x \in X$ and
$u, v \in S$. -/
@[expose] def IsDependentOn {S : Type*} [Monoid S] (a : S) (X : Set S) : Prop :=
  ∃ x ∈ X, ∃ u v : S, a * u = x * v

lemma isDependentOn_def {S : Type*} [Monoid S] (a : S) (X : Set S) :
    IsDependentOn a X = (∃ x ∈ X, ∃ u v : S, a * u = x * v) :=
  rfl

@[simp, grind =]
theorem isDependentOn_iff {S : Type*} [Monoid S] {a : S} {X : Set S} :
    IsDependentOn a X ↔ ∃ x ∈ X, IsComparable a x := by
  simp [isDependentOn_def]

theorem isDependentOn_iff_inter_nonempty {S : Type*} [Monoid S] {a : S} {X : Set S} :
    IsDependentOn a X ↔ (rightPrincipal S a ∩ rightIdealSet S X).Nonempty := by
  rw [isDependentOn_iff]
  constructor
  · rintro ⟨x, hx, hcomp⟩
    obtain ⟨u, v, huv⟩ := isComparable_iff.mp hcomp
    exact ⟨a * u, ⟨u, rfl⟩, ⟨x, hx, v, huv⟩⟩
  · rintro ⟨_, ⟨u, rfl⟩, ⟨x, hx, v, huv⟩⟩
    exact ⟨x, hx, isComparable_iff.mpr ⟨u, v, huv⟩⟩

/-- A generalized prefix code $X$ is *maximal* if every element of $S$ is dependent on $X$. -/
@[expose] def IsMaximalPrefixCode {S : Type*} [Monoid S] (X : Set S) : Prop :=
  IsGeneralizedPrefixCode X ∧ ∀ a : S, IsDependentOn a X

lemma isMaximalPrefixCode_def {S : Type*} [Monoid S] (X : Set S) :
    IsMaximalPrefixCode X = (IsGeneralizedPrefixCode X ∧ ∀ a : S, IsDependentOn a X) :=
  rfl

@[simp, grind =]
theorem isMaximalPrefixCode_iff {S : Type*} [Monoid S] {X : Set S} :
    IsMaximalPrefixCode X ↔ IsGeneralizedPrefixCode X ∧ ∀ a : S, IsDependentOn a X :=
  Iff.rfl

/-- A right ideal $R \subseteq S$ is *essential* if $a S \cap R \neq \emptyset$ for every
$a \in S$. -/
@[expose] def IsEssentialRightIdeal {S : Type*} [Monoid S] (R : Set S) : Prop :=
  (∀ x ∈ R, ∀ s : S, x * s ∈ R) ∧ ∀ a : S, (rightPrincipal S a ∩ R).Nonempty

lemma isEssentialRightIdeal_def {S : Type*} [Monoid S] (R : Set S) :
    IsEssentialRightIdeal R =
      ((∀ x ∈ R, ∀ s : S, x * s ∈ R) ∧ ∀ a : S, (rightPrincipal S a ∩ R).Nonempty) :=
  rfl

@[simp, grind =]
theorem isEssentialRightIdeal_iff {S : Type*} [Monoid S] {R : Set S} :
    IsEssentialRightIdeal R ↔
      (∀ x ∈ R, ∀ s : S, x * s ∈ R) ∧ ∀ a : S, (rightPrincipal S a ∩ R).Nonempty :=
  Iff.rfl

theorem isEssentialRightIdeal_rightIdealSet_iff {S : Type*} [Monoid S] {X : Set S} :
    IsEssentialRightIdeal (rightIdealSet S X) ↔ ∀ a : S, IsDependentOn a X := by
  rw [isEssentialRightIdeal_iff]
  constructor
  · intro h a
    exact isDependentOn_iff_inter_nonempty.mpr (h.2 a)
  · intro h
    refine ⟨fun y hy s ↦ mul_mem_rightIdealSet hy s, fun a ↦ ?_⟩
    exact isDependentOn_iff_inter_nonempty.mp (h a)

/-- A monoid homomorphism $\lambda \colon S \to \mathbb{N}^k$ is a *size map* if
$\lambda^{-1}(\mathbf{0})$ equals the group of units of $S$. -/
@[expose] def IsSizeMap {k : ℕ} {S : Type*} [Monoid S]
    (lam : S →* Multiplicative (Fin k → ℕ)) : Prop :=
  ∀ x : S, size lam x = 0 ↔ IsUnit x

lemma isSizeMap_def {k : ℕ} {S : Type*} [Monoid S]
    (lam : S →* Multiplicative (Fin k → ℕ)) :
    IsSizeMap lam = (∀ x : S, size lam x = 0 ↔ IsUnit x) :=
  rfl

@[simp, grind =]
theorem isSizeMap_iff {k : ℕ} {S : Type*} [Monoid S]
    {lam : S →* Multiplicative (Fin k → ℕ)} :
    IsSizeMap lam ↔ ∀ x : S, size lam x = 0 ↔ IsUnit x :=
  Iff.rfl

/-- A monoid $S$ with size map `δ : S →* Multiplicative (Fin k → ℕ)` is a
*generalized $k$-monoid* if `δ` is a size map satisfying the weak factorization property (WFP). -/
@[expose] def IsGeneralizedKMonoid {k : ℕ} {S : Type*} [Monoid S]
    (δ : S →* Multiplicative (Fin k → ℕ)) : Prop :=
  IsSizeMap δ ∧
    ∀ x : S, ∀ m n : Fin k → ℕ, size δ x = m + n →
      ∃ x₁ x₂ : S, x = x₁ * x₂ ∧ size δ x₁ = m ∧ size δ x₂ = n ∧
        ∀ x₁' x₂' : S, x = x₁' * x₂' → size δ x₁' = m → size δ x₂' = n →
          ∃ g : Sˣ, x₁' = x₁ * (g : S) ∧ x₂' = (g⁻¹ : Sˣ) * x₂

lemma isGeneralizedKMonoid_def {k : ℕ} {S : Type*} [Monoid S]
    (δ : S →* Multiplicative (Fin k → ℕ)) :
    IsGeneralizedKMonoid δ =
      (IsSizeMap δ ∧
        ∀ x : S, ∀ m n : Fin k → ℕ, size δ x = m + n →
          ∃ x₁ x₂ : S, x = x₁ * x₂ ∧ size δ x₁ = m ∧ size δ x₂ = n ∧
            ∀ x₁' x₂' : S, x = x₁' * x₂' → size δ x₁' = m → size δ x₂' = n →
              ∃ g : Sˣ, x₁' = x₁ * (g : S) ∧ x₂' = (g⁻¹ : Sˣ) * x₂) :=
  rfl

@[simp, grind =]
theorem isGeneralizedKMonoid_iff {k : ℕ} {S : Type*} [Monoid S]
    {δ : S →* Multiplicative (Fin k → ℕ)} :
    IsGeneralizedKMonoid δ ↔
      IsSizeMap δ ∧
        ∀ x : S, ∀ m n : Fin k → ℕ, size δ x = m + n →
          ∃ x₁ x₂ : S, x = x₁ * x₂ ∧ size δ x₁ = m ∧ size δ x₂ = n ∧
            ∀ x₁' x₂' : S, x = x₁' * x₂' → size δ x₁' = m → size δ x₂' = n →
              ∃ g : Sˣ, x₁' = x₁ * (g : S) ∧ x₂' = (g⁻¹ : Sˣ) * x₂ :=
  Iff.rfl

end CoreDefs

end Papers.arxiv_2403_18449
