module

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Nat.Pairing
public import Papers.arxiv_2401_00841.BoundedPresentation

/-!
# Dense Monotone Endomaps and the Dense Predicative Tarski Theorem

Develops the density condition on monotone endomaps, its comparison with Scott continuity and
preservation of countably directed unions, the proof that every dense monotone endomap is bounded,
the resulting predicative least fixed point theorem, and concrete instantiations on `Set ℕ` from
Section 10 of Ian Ray, *Tarski's least fixed point theorem: A predicative type theoretic
formulation* (`arXiv:2401.00841`).

## Main declarations

- `Papers.arxiv_2401_00841.IsDenseWith`, `Papers.arxiv_2401_00841.IsDenseEndomap`: density of a
  monotone endomap $f : L \to L$ with respect to a $\mathcal{V}$-indexed family
  $\gamma : V \to L$.
- `Papers.arxiv_2401_00841.eq_empty_of_dense_singleton`,
  `Papers.arxiv_2401_00841.dense_listBasis_iff_scottContinuous`: density with respect to the
  singleton basis forces $f(\emptyset) = \emptyset$, while density with respect to the finite-list
  basis characterizes Scott continuity.
- `Papers.arxiv_2401_00841.countableSubsetFamily`,
  `Papers.arxiv_2401_00841.dense_countableSubsetFamily_iff_preservesCountablyDirectedSup`:
  density with respect to countable subsets characterizes preservation of countably directed
  unions.
- `Papers.arxiv_2401_00841.denseGenerator`,
  `Papers.arxiv_2401_00841.IsDenseEndomap.isBoundedEndomap`: every dense monotone endomap is
  bounded.
- `Papers.arxiv_2401_00841.tarski_leastFixedPoint_of_dense`: predicative Tarski least fixed
  point theorem for dense monotone endomaps on $\mathcal{V}$-presented sup-lattices.
- `Papers.arxiv_2401_00841.evenStep`,
  `Papers.arxiv_2401_00841.isLeast_evenSet_fixedPoint_evenStep`: non-degenerate intended-domain
  instantiation on `Set ℕ` whose least fixed point is `{n : ℕ | Even n}`.

## Source correspondence

- `main.tex` (`sec:10`, `arXiv:2401.00841`):
  - `def:dense`: `IsDenseWith`, `IsDenseEndomap`.
  - `rem:5`: `eq_empty_of_dense_singleton`, `isLeast_empty_fixedPoint_of_dense_singleton`,
    `IsScottContinuousSet`, `dense_listBasis_iff_scottContinuous`.
  - `ex:Dense-vs-Scott`: `countableSubsetLift`, `countableSubsetFamily`, `IsCountablyDirected`,
    `PreservesCountablyDirectedSup`,
    `dense_countableSubsetFamily_iff_preservesCountablyDirectedSup`.
  - `prop:dense-gives-bounded`: `denseGenerator`, `denseGenerator_isBoundedGenerator`,
    `gammaOp_denseGenerator`, `IsDenseEndomap.isBoundedEndomap`.
  - `cor:Tarski-from-dense`: `tarski_leastFixedPoint_of_dense`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_00841

open HasSmallSup

universe u v

/-! ### Section 10 (Part 2): Dense Monotone Endomaps -/

section Density

variable {L : Type u} [PartialOrder L] [HasSmallSup.{u, v} L]

/-- An endomap $f : L \to L$ is dense with respect to a family $\gamma : V \to L$
($V : \mathrm{Type}\ v$) if whenever $\beta(b) \leq f(a)$, there exists $v : V$ with
$\beta(b) \leq f(\gamma(v))$ and $\gamma(v) \leq a$. -/
def IsDenseWith (β : SmallBasis.{u, v} L) (f : L → L) {V : Type v} (γ : V → L) : Prop :=
  ∀ (b : β.Carrier) (a : L), β b ≤ f a → ∃ v : V, β b ≤ f (γ v) ∧ γ v ≤ a

/-- A monotone endomap $f : L \to L$ is dense if there exists a $\mathcal{V}$-indexed family
$\gamma : V \to L$ with respect to which $f$ is dense. -/
def IsDenseEndomap (β : SmallBasis.{u, v} L) (f : L → L) : Prop :=
  ∃ (V : Type v) (γ : V → L), IsDenseWith β f γ

end Density

/-! ### Density on Powerset Lattices: Singleton, Finite-List, and Countable Families -/

section PowersetDensity

variable {A : Type v}

/-- If $f : \mathrm{Set}\ A \to \mathrm{Set}\ A$ is dense with respect to the singleton basis,
then $f(\emptyset) = \emptyset$. -/
theorem eq_empty_of_dense_singleton {f : Set A → Set A}
    (hDense : IsDenseWith (singletonBasis A) f (singletonBasis A)) :
    f ∅ = ∅ := by
  ext a
  simp only [Set.mem_empty_iff_false, iff_false]
  intro ha
  obtain ⟨x, _, hx⟩ := hDense a ∅ (Set.singleton_subset_iff.mpr ha)
  exact Set.notMem_empty x (hx (Set.mem_singleton x))

/-- Consequently, when $f : \mathrm{Set}\ A \to \mathrm{Set}\ A$ is dense with respect to the
singleton basis, $\emptyset$ is its least fixed point. -/
theorem isLeast_empty_fixedPoint_of_dense_singleton {f : Set A → Set A}
    (hDense : IsDenseWith (singletonBasis A) f (singletonBasis A)) :
    IsLeast {S : Set A | f S = S} ∅ :=
  ⟨eq_empty_of_dense_singleton hDense, fun _ _ ↦ Set.empty_subset _⟩

/-- Scott continuity for an endomap on `Set A` ($A : \mathrm{Type}\ v$): preservation of
$\mathcal{V}$-indexed directed unions. -/
def IsScottContinuousSet (f : Set A → Set A) : Prop :=
  ∀ {I : Type v} [Nonempty I] (α : I → Set A),
    Directed (· ⊆ ·) α → f (⋃ i, α i) = ⋃ i, f (α i)

private lemma listBasis_subset_iUnion_of_directed {I : Type v} [Nonempty I] {α : I → Set A}
    (hdir : Directed (· ⊆ ·) α) :
    ∀ (l : List A), listBasis A l ⊆ ⋃ i, α i → ∃ i : I, listBasis A l ⊆ α i
  | [], _ =>
    let ⟨i₀⟩ := ‹Nonempty I›
    ⟨i₀, by simp⟩
  | x :: l, hxl => by
    rw [listBasis_cons, Set.union_subset_iff, Set.singleton_subset_iff] at hxl
    obtain ⟨i₁, hxi₁⟩ := Set.mem_iUnion.mp hxl.1
    obtain ⟨i₂, hli₂⟩ := listBasis_subset_iUnion_of_directed hdir l hxl.2
    obtain ⟨i, hi₁, hi₂⟩ := hdir i₁ i₂
    refine ⟨i, ?_⟩
    rw [listBasis_cons, Set.union_subset_iff, Set.singleton_subset_iff]
    exact ⟨hi₁ hxi₁, Set.Subset.trans hli₂ hi₂⟩

/-- Density of a monotone map $f : \mathrm{Set}\ A \to \mathrm{Set}\ A$ with respect to the
finite-list basis `listBasis A` is equivalent to Scott continuity. -/
theorem dense_listBasis_iff_scottContinuous {f : Set A → Set A} (hf : Monotone f) :
    IsDenseWith (singletonBasis A) f (listBasis A) ↔ IsScottContinuousSet f := by
  refine ⟨fun hDense I _ α hdir ↦ ?_, fun hScott a S haS ↦ ?_⟩
  · apply Set.Subset.antisymm
    · intro a ha
      obtain ⟨l, hal, hlU⟩ := hDense a (⋃ i, α i) (Set.singleton_subset_iff.mpr ha)
      obtain ⟨i, hli⟩ := listBasis_subset_iUnion_of_directed hdir l hlU
      exact Set.mem_iUnion.mpr ⟨i, hf hli (Set.singleton_subset_iff.mp hal)⟩
    · exact Set.iUnion_subset fun i ↦ hf (Set.subset_iUnion α i)
  · let J := {l : List A // listBasis A l ⊆ S}
    let α : J → Set A := fun p ↦ listBasis A p.1
    have hne : Nonempty J := ⟨⟨[], by simp⟩⟩
    have hdir : Directed (· ⊆ ·) α := by
      intro p₁ p₂
      refine ⟨⟨p₁.1 ++ p₂.1, ?_⟩, ?_, ?_⟩
      · intro x hx
        simp only [mem_listBasis_iff, List.mem_append] at hx
        exact hx.elim (fun h ↦ p₁.2 h) (fun h ↦ p₂.2 h)
      · intro x hx
        simp only [α, mem_listBasis_iff, List.mem_append] at hx ⊢
        exact Or.inl hx
      · intro x hx
        simp only [α, mem_listBasis_iff, List.mem_append] at hx ⊢
        exact Or.inr hx
    have hUnion : (⋃ p : J, α p) = S := by
      apply Set.Subset.antisymm (Set.iUnion_subset fun p ↦ p.2)
      intro x hxS
      have hx_sub : listBasis A [x] ⊆ S := by
        intro y hy
        simp only [mem_listBasis_iff, List.mem_singleton] at hy
        exact hy ▸ hxS
      refine Set.mem_iUnion.mpr ⟨⟨[x], hx_sub⟩, ?_⟩
      simp [α]
    have haU : a ∈ f (⋃ p : J, α p) := by
      rw [hUnion]
      exact Set.singleton_subset_iff.mp haS
    rw [hScott α hdir] at haU
    obtain ⟨p, hap⟩ := Set.mem_iUnion.mp haU
    exact ⟨p.1, Set.singleton_subset_iff.mpr hap, p.2⟩

/-- Lift of `Option A` ($A + 1$) to `Set A` sending `none ↦ ∅` and `some a ↦ {a}`. -/
def countableSubsetLift (A : Type v) : Option A → Set A
  | none => ∅
  | some a => {a}

@[simp]
theorem countableSubsetLift_none (A : Type v) : countableSubsetLift A none = ∅ :=
  rfl

@[simp]
theorem countableSubsetLift_some (A : Type v) (a : A) : countableSubsetLift A (some a) = {a} :=
  rfl

/-- The family of countable subsets of $A$ indexed by enumerations $z : \mathbb{N} \to A + 1$. -/
def countableSubsetFamily (A : Type v) (z : ℕ → Option A) : Set A :=
  ⋃ n : ℕ, countableSubsetLift A (z n)

theorem mem_countableSubsetFamily_iff {z : ℕ → Option A} {a : A} :
    a ∈ countableSubsetFamily A z ↔ ∃ n : ℕ, z n = some a := by
  simp only [countableSubsetFamily, Set.mem_iUnion]
  refine ⟨?_, ?_⟩
  · rintro ⟨n, hn⟩
    cases hzn : z n with
    | none => simp [hzn] at hn
    | some x =>
      simp only [hzn, countableSubsetLift_some, Set.mem_singleton_iff] at hn
      exact ⟨n, hn ▸ hzn⟩
  · rintro ⟨n, hzn⟩
    exact ⟨n, by simp [hzn]⟩

/-- A $\mathcal{V}$-indexed family $\alpha : I \to \mathrm{Set}\ A$ is countably directed if
every countable subset of $\bigcup_i \alpha(i)$ is contained in some $\alpha(i)$. -/
def IsCountablyDirected {I : Type v} (α : I → Set A) : Prop :=
  ∀ z : ℕ → Option A, countableSubsetFamily A z ⊆ ⋃ i, α i →
    ∃ i : I, countableSubsetFamily A z ⊆ α i

/-- Preservation of unions of $\mathcal{V}$-indexed countably directed families. -/
def PreservesCountablyDirectedSup (f : Set A → Set A) : Prop :=
  ∀ {I : Type v} (α : I → Set A), IsCountablyDirected α →
    f (⋃ i, α i) = ⋃ i, f (α i)

/-- Density of a monotone map $f : \mathrm{Set}\ A \to \mathrm{Set}\ A$ with respect to
`countableSubsetFamily A` is equivalent to preservation of countably directed unions. -/
theorem dense_countableSubsetFamily_iff_preservesCountablyDirectedSup
    {f : Set A → Set A} (hf : Monotone f) :
    IsDenseWith (singletonBasis A) f (countableSubsetFamily A) ↔
      PreservesCountablyDirectedSup f := by
  classical
  refine ⟨fun hDense I α hcd ↦ ?_, fun hPres a S haS ↦ ?_⟩
  · apply Set.Subset.antisymm
    · intro x hx
      obtain ⟨z, hxz, hzU⟩ := hDense x (⋃ i, α i) (Set.singleton_subset_iff.mpr hx)
      obtain ⟨i, hzi⟩ := hcd z hzU
      exact Set.mem_iUnion.mpr ⟨i, hf hzi (Set.singleton_subset_iff.mp hxz)⟩
    · exact Set.iUnion_subset fun i ↦ hf (Set.subset_iUnion α i)
  · let J := ℕ → Option S
    let s : J → Set A := fun z' ↦ countableSubsetFamily A (fun n ↦ (z' n).map Subtype.val)
    have hcd : IsCountablyDirected s := by
      intro z hzU
      let w : J := fun k ↦
        let p := Nat.unpair k
        match z p.1 with
        | none => none
        | some b =>
          if h : ∃ z' : J, b ∈ s z' then Classical.choose h p.2 else none
      refine ⟨w, fun x hx ↦ ?_⟩
      obtain ⟨n, hzn⟩ := mem_countableSubsetFamily_iff.mp hx
      have hxU : x ∈ ⋃ z' : J, s z' := hzU hx
      have hex : ∃ z' : J, x ∈ s z' := Set.mem_iUnion.mp hxU
      let z'_0 : J := Classical.choose hex
      have hxz'_0 : x ∈ s z'_0 := Classical.choose_spec hex
      obtain ⟨m, hm⟩ := mem_countableSubsetFamily_iff.mp hxz'_0
      apply mem_countableSubsetFamily_iff.mpr
      refine ⟨Nat.pair n m, ?_⟩
      have hunpair : Nat.unpair (Nat.pair n m) = (n, m) := Nat.unpair_pair n m
      dsimp only [w]
      rw [hunpair, hzn]
      dsimp only
      rw [dite_eq_left hex]
      exact hm
    have hUnion : (⋃ z' : J, s z') = S := by
      apply Set.Subset.antisymm
      · refine Set.iUnion_subset fun z' x hx ↦ ?_
        obtain ⟨n, hn⟩ := mem_countableSubsetFamily_iff.mp hx
        cases hzn : z' n with
        | none => simp [hzn] at hn
        | some y =>
          simp only [hzn, Option.map_some, Option.some.injEq] at hn
          exact hn ▸ y.2
      · intro x hxS
        refine Set.mem_iUnion.mpr ⟨fun _ ↦ some ⟨x, hxS⟩, ?_⟩
        exact mem_countableSubsetFamily_iff.mpr ⟨0, rfl⟩
    have haU : a ∈ f (⋃ z' : J, s z') := by
      rw [hUnion]
      exact Set.singleton_subset_iff.mp haS
    rw [hPres s hcd] at haU
    obtain ⟨z', haz'⟩ := Set.mem_iUnion.mp haU
    refine ⟨fun n ↦ (z' n).map Subtype.val, Set.singleton_subset_iff.mpr haz', ?_⟩
    change s z' ⊆ S
    rw [← hUnion]
    exact Set.subset_iUnion s z'

end PowersetDensity

/-! ### Section 10 (Part 3): Dense Maps are Bounded and Have Least Fixed Points -/

section DenseImpliesBounded

variable {L : Type u} [PartialOrder L] [HasSmallSup.{u, v} L]

/-- The inductive generator
$\phi_{f, \gamma} = \{(b, a) \mid \exists v : V,\ \beta(b) \leq f(a) \land a = \gamma(v)\}$
constructed from a dense family $\gamma : V \to L$. -/
def denseGenerator (β : SmallBasis.{u, v} L) (f : L → L) {V : Type v} (γ : V → L) :
    Set (β.Carrier × L) :=
  {p : β.Carrier × L | ∃ v : V, β p.1 ≤ f p.2 ∧ p.2 = γ v}

@[simp]
theorem mem_denseGenerator_iff (β : SmallBasis.{u, v} L) (f : L → L)
    {V : Type v} {γ : V → L} {b : β.Carrier} {a : L} :
    (b, a) ∈ denseGenerator β f γ ↔ ∃ v : V, β b ≤ f a ∧ a = γ v :=
  Iff.rfl

/-- The bound $(V, x \mapsto \downarrow^B \gamma(x))$ on `denseGenerator β f γ`. -/
def denseGeneratorBound (β : SmallBasis.{u, v} L) (f : L → L) {V : Type v} (γ : V → L) :
    GeneratorBound β (denseGenerator β f γ) where
  I := V
  α v := downSet β (γ v)
  covers a b hϕ := by
    obtain ⟨v, _, rfl⟩ := hϕ
    exact ⟨v, isSmallCovering_of_equiv (Equiv.refl _)⟩

/-- `denseGenerator β f γ` is a bounded generator. -/
theorem denseGenerator_isBoundedGenerator (β : SmallBasis.{u, v} L) (f : L → L)
    {V : Type v} (γ : V → L) :
    IsBoundedGenerator β (denseGenerator β f γ) :=
  ⟨fun _ _ ↦ small_zero _, ⟨denseGeneratorBound β f γ⟩⟩

/-- When $f$ is monotone and dense with respect to $\gamma$, the slice $S_{\phi_{f, \gamma}, a}$
is equivalent to $\downarrow^B f(a)$. -/
def denseGeneratorSliceEquiv (β : SmallBasis.{u, v} L) {f : L → L} (hf : Monotone f)
    {V : Type v} {γ : V → L} (hγ : IsDenseWith β f γ) (a : L) :
    generatorSlice (denseGenerator β f γ) a ≃ downSet β (f a) where
  toFun p := ⟨p.1, by
    obtain ⟨a', ⟨v, hba', _⟩, ha'a⟩ := p.2
    exact le_trans hba' (hf ha'a)⟩
  invFun q := ⟨q.1, by
    obtain ⟨v, hbv, hγv⟩ := hγ q.1 a q.2
    exact ⟨γ v, ⟨v, hbv, rfl⟩, hγv⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The monotone operator induced by `denseGenerator β f γ` coincides with $f$. -/
theorem gammaOp_denseGenerator (β : SmallBasis.{u, v} L) {f : L → L} (hf : Monotone f)
    {V : Type v} {γ : V → L} (hγ : IsDenseWith β f γ) (a : L) :
    gammaOp β (denseGenerator β f γ) a = f a := by
  rw [gammaOp_eq_smallSup_of_equiv β (denseGenerator β f γ)
    (denseGeneratorSliceEquiv β hf hγ a).symm]
  exact smallSup_downSet β (f a)

/-- Every dense monotone endomap $f : L \to L$ is bounded. -/
theorem IsDenseEndomap.isBoundedEndomap (β : SmallBasis.{u, v} L) {f : L → L}
    (hf : Monotone f) (hDense : IsDenseEndomap β f) :
    IsBoundedEndomap β f := by
  obtain ⟨V, γ, hγ⟩ := hDense
  exact ⟨denseGenerator β f γ, denseGenerator_isBoundedGenerator β f γ,
    gammaOp_denseGenerator β hf hγ⟩

/-- **Predicative Tarski Least Fixed Point Theorem for Dense Maps**: every dense monotone
endomap $f : L \to L$ on a $\mathcal{V}$-presented sup-lattice has a least fixed point. -/
theorem tarski_leastFixedPoint_of_dense (β : SmallBasis.{u, v} L) (hPres : IsSmallPresented β)
    {f : L → L} (hf : Monotone f) (hDense : IsDenseEndomap β f) :
    ∃ p : L, IsLeast {x : L | f x = x} p :=
  tarski_leastFixedPoint_of_bounded β hPres (hDense.isBoundedEndomap β hf)

end DenseImpliesBounded

/-! ### Concrete Intended-Domain Instantiation on `Set ℕ` -/

section ConcreteWitness

/-- The monotone step operator $S \mapsto \{0\} \cup \{k + 2 \mid k \in S\}$ on `Set ℕ`, whose
least fixed point is the set of even natural numbers. -/
def evenStep (S : Set ℕ) : Set ℕ :=
  insert 0 {n : ℕ | ∃ k ∈ S, n = k + 2}

theorem evenStep_monotone : Monotone evenStep := by
  intro S T hST n hn
  rcases hn with rfl | ⟨k, hkS, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨k, hST hkS, rfl⟩

/-- `evenStep` is dense with respect to the finite-list basis `listBasis ℕ`. -/
theorem evenStep_isDense : IsDenseEndomap (singletonBasis ℕ) evenStep := by
  refine ⟨List ℕ, listBasis ℕ, fun n S hn ↦ ?_⟩
  have hmem : n ∈ evenStep S := Set.singleton_subset_iff.mp hn
  rcases hmem with rfl | ⟨k, hkS, rfl⟩
  · refine ⟨[], Set.singleton_subset_iff.mpr (Or.inl rfl), by simp⟩
  · refine ⟨[k], Set.singleton_subset_iff.mpr (Or.inr ⟨k, List.mem_singleton.mpr rfl, rfl⟩), ?_⟩
    intro x hx
    simp only [mem_listBasis_iff, List.mem_singleton] at hx
    exact hx ▸ hkS

/-- `evenStep` is bounded on the $\mathcal{V}$-presented sup-lattice `Set ℕ`. -/
theorem evenStep_isBounded : IsBoundedEndomap (singletonBasis ℕ) evenStep :=
  evenStep_isDense.isBoundedEndomap (singletonBasis ℕ) evenStep_monotone

/-- Existence of the least fixed point of `evenStep` via `tarski_leastFixedPoint_of_dense`. -/
theorem exists_leastFixedPoint_evenStep :
    ∃ p : Set ℕ, IsLeast {S : Set ℕ | evenStep S = S} p :=
  tarski_leastFixedPoint_of_dense (singletonBasis ℕ) (isSmallPresented_set ℕ)
    evenStep_monotone evenStep_isDense

/-- The set `{n : ℕ | Even n}` is the unique least fixed point of `evenStep`, demonstrating
joint non-vacuity of the main hypotheses on a non-trivial intermediate subset of `Set ℕ`. -/
theorem isLeast_evenSet_fixedPoint_evenStep :
    IsLeast {S : Set ℕ | evenStep S = S} {n : ℕ | Even n} := by
  refine ⟨?_, ?_⟩
  · ext n
    simp only [evenStep, Set.mem_insert_iff, Set.mem_ofPred_eq]
    refine ⟨?_, ?_⟩
    · rintro (rfl | ⟨k, hk, rfl⟩)
      · exact Even.zero
      · exact hk.add (by decide)
    · intro hn
      cases n with
      | zero => exact Or.inl rfl
      | succ m =>
        cases m with
        | zero => exact False.elim ((by decide : ¬ Even 1) hn)
        | succ k =>
          refine Or.inr ⟨k, ?_, rfl⟩
          obtain ⟨r, hr⟩ := hn
          refine ⟨r - 1, ?_⟩
          omega
  · intro S hS n hn
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      cases n with
      | zero =>
        rw [← hS]
        exact Or.inl rfl
      | succ m =>
        cases m with
        | zero => exact False.elim ((by decide : ¬ Even 1) hn)
        | succ k =>
          have hk : Even k := by
            obtain ⟨r, hr⟩ := hn
            exact ⟨r - 1, by omega⟩
          rw [← hS]
          exact Or.inr ⟨k, ih k (by omega) hk, rfl⟩

end ConcreteWitness

end Papers.arxiv_2401_00841
