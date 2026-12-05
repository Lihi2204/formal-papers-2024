module

public import Papers.arxiv_2401_00841.InductiveGenerator

/-!
# Bounded Inductive Generators, Small Presentations, and Tarski's Least Fixed Point Theorem

Develops bounded inductive generators, $\mathcal{V}$-presentations of $\mathcal{V}$-generated
sup-lattices, the small inductive family $\mathcal{I}_\phi^\mathcal{V}$, and the predicative
Tarski least fixed point theorem from Sections 8–10 of Ian Ray, *Tarski's least fixed point theorem:
A predicative type theoretic formulation* (`arXiv:2401.00841`).

## Main declarations

- `Papers.arxiv_2401_00841.IsSmallCovering`, `Papers.arxiv_2401_00841.GeneratorBound`,
  `Papers.arxiv_2401_00841.IsBoundedGenerator`, `Papers.arxiv_2401_00841.IsSmallGenerator`:
  small coverings, bounds on inductive generators, bounded generators, and small generators.
- `Papers.arxiv_2401_00841.IsBoundedGenerator.isLocalGenerator`: every bounded generator is
  local.
- `Papers.arxiv_2401_00841.constGenerator`,
  `Papers.arxiv_2401_00841.constGenerator_isBoundedGenerator`: bounded generator inducing a
  constant endomap.
- `Papers.arxiv_2401_00841.IsBoundedEndomap`: bounded monotone endomaps.
- `Papers.arxiv_2401_00841.SmallPresentation`, `Papers.arxiv_2401_00841.IsSmallPresented`,
  `Papers.arxiv_2401_00841.smallPresentationSet`: $\mathcal{V}$-presentations of
  $\mathcal{V}$-generated sup-lattices and the canonical presentation of `Set A`.
- `Papers.arxiv_2401_00841.SmallLeastClosedSet`,
  `Papers.arxiv_2401_00841.leastClosedSet_eq_smallLeastClosedSet`,
  `Papers.arxiv_2401_00841.small_leastClosedSet`: equivalence between $\mathcal{I}_\phi$ and the
  small inductive subset $\mathcal{I}_\phi^\mathcal{V}$.
- `Papers.arxiv_2401_00841.tarski_leastFixedPoint_of_bounded`: predicative Tarski least fixed
  point theorem for bounded endomaps on $\mathcal{V}$-presented sup-lattices.

## Source correspondence

- `main.tex` (`sec:8`, `sec:9`, `sec:10`, `arXiv:2401.00841`):
  - `def:small-covering`: `IsSmallCovering`.
  - `def:has-bound`: `GeneratorBound`, `HasGeneratorBound`.
  - `def:bounded`: `IsBoundedGenerator`.
  - `def:small-phi` & Remark (`sec:8`): `IsSmallGenerator`, `GeneratorBound.ofSmallGenerator`,
    `IsSmallGenerator.isBoundedGenerator`.
  - `prop:bounded-implies-local`: `boundedSliceWitness`, `boundedSliceWitnessEquiv`,
    `IsBoundedGenerator.isLocalGenerator`.
  - `ex:cannon-gen-poor`: `constGenerator`, `gammaOp_constGenerator`,
    `constGenerator_isBoundedGenerator`.
  - `def:f-bounded`: `IsBoundedEndomap`.
  - `def:small-presentation`: `SmallPresentation`, `IsSmallPresented`.
  - `ex:subset-small-pres`: `smallPresentationSet`.
  - `def:Small-QIT`: `IsSmallCClosed`, `IsSmallPhiClosed`, `SmallLeastClosedSet`,
    `smallLeastClosedSet`, `smallLeastClosedSet_subset`.
  - `prop:QIT-is-small`: `leastClosedSet_eq_smallLeastClosedSet`, `small_leastClosedSet`.
  - `cor:Tarski`: `tarski_leastFixedPoint_of_bounded`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_00841

open HasSmallSup

universe u v t

/-! ### Section 8: Bounded Inductive Generators -/

/-- A type $X : \mathrm{Type}\ v$ is a small covering of $Y : \mathrm{Type}\ t$ if there exists a
surjection $s : X \twoheadrightarrow Y$. -/
def IsSmallCovering (X : Type v) (Y : Type t) : Prop :=
  ∃ s : X → Y, Function.Surjective s

theorem isSmallCovering_of_equiv {X : Type v} {Y : Type t} (e : X ≃ Y) :
    IsSmallCovering X Y :=
  ⟨e, e.surjective⟩

section BoundedGenerators

variable {L : Type u} [PartialOrder L] [HasSmallSup.{u, v} L]

/-- A bound $(I, \alpha)$ on an inductive generator $\phi$ consists of a family
$\alpha : I \to \mathrm{Type}\ v$ ($I : \mathrm{Type}\ v$) covering $\downarrow^B a$ whenever
$(b, a) \in \phi$. -/
structure GeneratorBound (β : SmallBasis.{u, v} L) (ϕ : Set (β.Carrier × L)) where
  /-- The small index type of covering types. -/
  I : Type v
  /-- The $\mathcal{V}$-indexed family of small covering types. -/
  α : I → Type v
  /-- Whenever $(b, a) \in \phi$, some $\alpha(i)$ surjects onto $\downarrow^B a$. -/
  covers : ∀ (a : L) (b : β.Carrier), (b, a) ∈ ϕ → ∃ i : I, IsSmallCovering (α i) (downSet β a)

/-- Existence of a bound on $\phi$. -/
def HasGeneratorBound (β : SmallBasis.{u, v} L) (ϕ : Set (β.Carrier × L)) : Prop :=
  Nonempty (GeneratorBound β ϕ)

/-- A generator $\phi$ is bounded if $(b, a) \in \phi$ is $\mathcal{V}$-small for all $b, a$ and
$\phi$ admits a `GeneratorBound`. -/
def IsBoundedGenerator (β : SmallBasis.{u, v} L) (ϕ : Set (β.Carrier × L)) : Prop :=
  (∀ (a : L) (b : β.Carrier), Small.{v} (PLift ((b, a) ∈ ϕ))) ∧ HasGeneratorBound β ϕ

/-- A generator $\phi$ is small if $(b, a) \in \phi$ is $\mathcal{V}$-small for all $b, a$ and
its total space $\mathbb{T}(\phi)$ is $\mathcal{V}$-small. -/
def IsSmallGenerator (β : SmallBasis.{u, v} L) (ϕ : Set (β.Carrier × L)) : Prop :=
  (∀ (a : L) (b : β.Carrier), Small.{v} (PLift ((b, a) ∈ ϕ))) ∧ Small.{v} ϕ

/-- Every small generator admits a canonical bound indexed by a $\mathcal{V}$-small model of
$\mathbb{T}(\phi)$. -/
noncomputable def GeneratorBound.ofSmallGenerator {β : SmallBasis.{u, v} L}
    {ϕ : Set (β.Carrier × L)} (hSmall : IsSmallGenerator β ϕ) :
    GeneratorBound β ϕ where
  I := @Shrink.{v} ϕ hSmall.2
  α t := downSet β ((@equivShrink ϕ hSmall.2).symm t).1.2
  covers a b hϕ := by
    refine ⟨@equivShrink ϕ hSmall.2 ⟨(b, a), hϕ⟩, ?_⟩
    have heq : ((@equivShrink ϕ hSmall.2).symm (@equivShrink ϕ hSmall.2 ⟨(b, a), hϕ⟩)).1.2 = a := by
      simp only [Equiv.symm_apply_apply]
    exact isSmallCovering_of_equiv (Equiv.cast (congrArg (fun x ↦ (downSet β x : Type v)) heq))

/-- Every small generator is bounded. -/
theorem IsSmallGenerator.isBoundedGenerator {β : SmallBasis.{u, v} L}
    {ϕ : Set (β.Carrier × L)} (hSmall : IsSmallGenerator β ϕ) :
    IsBoundedGenerator β ϕ :=
  ⟨hSmall.1, ⟨GeneratorBound.ofSmallGenerator hSmall⟩⟩

/-- The $\mathcal{V}$-small witness type used to show that a bounded generator is local. -/
def boundedSliceWitness {β : SmallBasis.{u, v} L} {ϕ : Set (β.Carrier × L)}
    (bnd : GeneratorBound β ϕ) (a : L) : Type v :=
  {b : β.Carrier //
    ∃ (i : bnd.I) (m : bnd.α i → downSet β a),
      (b, smallSup (fun z : bnd.α i ↦ β (m z).1)) ∈ ϕ}

/-- Equivalence between `boundedSliceWitness bnd a` and `generatorSlice ϕ a` for any bound `bnd`.
-/
def boundedSliceWitnessEquiv {β : SmallBasis.{u, v} L} {ϕ : Set (β.Carrier × L)}
    (bnd : GeneratorBound β ϕ) (a : L) :
    boundedSliceWitness bnd a ≃ generatorSlice ϕ a where
  toFun p := ⟨p.1, by
    obtain ⟨i, m, hϕ⟩ := p.2
    refine ⟨smallSup (fun z : bnd.α i ↦ β (m z).1), hϕ, ?_⟩
    exact smallSup_le _ fun z ↦ (m z).2⟩
  invFun q := ⟨q.1, by
    obtain ⟨a', hϕ, ha'a⟩ := q.2
    obtain ⟨i, s, hs⟩ := bnd.covers a' q.1 hϕ
    let m : bnd.α i → downSet β a := fun z ↦ ⟨(s z).1, le_trans (s z).2 ha'a⟩
    have ha'_eq : smallSup (fun z : bnd.α i ↦ β (m z).1) = a' := by
      have hlub : IsLUB (Set.range (fun p : downSet β a' ↦ β p.1))
          (smallSup (fun z : bnd.α i ↦ β (m z).1)) :=
        isLUB_comp_of_surjective (fun p : downSet β a' ↦ β p.1) hs
      exact (hlub.unique (isLUB_smallSup (fun p : downSet β a' ↦ β p.1))).trans
        (smallSup_downSet β a')
    refine ⟨i, m, ?_⟩
    rw [ha'_eq]
    exact hϕ⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Every bounded generator is local. -/
theorem IsBoundedGenerator.isLocalGenerator {β : SmallBasis.{u, v} L}
    {ϕ : Set (β.Carrier × L)} (hBnd : IsBoundedGenerator β ϕ) :
    IsLocalGenerator.{u, v} ϕ := by
  obtain ⟨bnd⟩ := hBnd.2
  intro a
  exact Small.mk' (boundedSliceWitnessEquiv bnd a).symm

/-- The bounded generator $\phi_c = \{(b, a) \mid \beta(b) \leq c \land a = \bot_L\}$ inducing the
constant endomap $x \mapsto c$ on $L$. -/
def constGenerator (β : SmallBasis.{u, v} L) (c : L) : Set (β.Carrier × L) :=
  {p : β.Carrier × L | β p.1 ≤ c ∧ p.2 = smallBot.{u, v} L}

@[simp]
theorem mem_constGenerator_iff (β : SmallBasis.{u, v} L) (c : L)
    {b : β.Carrier} {a : L} :
    (b, a) ∈ constGenerator β c ↔ β b ≤ c ∧ a = smallBot.{u, v} L :=
  Iff.rfl

/-- Equivalence between $S_{\phi_c, a}$ and $\downarrow^B c$. -/
def constGeneratorSliceEquiv (β : SmallBasis.{u, v} L) (c a : L) :
    generatorSlice (constGenerator β c) a ≃ downSet β c where
  toFun p := ⟨p.1, by
    obtain ⟨_, ⟨hbc, _⟩, _⟩ := p.2
    exact hbc⟩
  invFun q := ⟨q.1, smallBot.{u, v} L, ⟨q.2, rfl⟩, smallBot_le a⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The monotone operator induced by `constGenerator β c` is the constant map $a \mapsto c$. -/
theorem gammaOp_constGenerator (β : SmallBasis.{u, v} L) (c a : L) :
    gammaOp β (constGenerator β c) a = c := by
  rw [gammaOp_eq_smallSup_of_equiv β (constGenerator β c) (constGeneratorSliceEquiv β c a).symm]
  exact smallSup_downSet β c

/-- Equivalence between $\mathbb{T}(\phi_c)$ and $\downarrow^B c$. -/
def constGeneratorCarrierEquiv (β : SmallBasis.{u, v} L) (c : L) :
    constGenerator β c ≃ downSet β c where
  toFun p := ⟨p.1.1, p.2.1⟩
  invFun q := ⟨(q.1, smallBot.{u, v} L), q.2, rfl⟩
  left_inv p := by
    rcases p with ⟨⟨b, a⟩, _, ha⟩
    exact Subtype.ext (Prod.ext rfl ha.symm)
  right_inv _ := rfl

/-- `constGenerator β c` is a small generator. -/
theorem constGenerator_isSmallGenerator (β : SmallBasis.{u, v} L) (c : L) :
    IsSmallGenerator β (constGenerator β c) :=
  ⟨fun _ _ ↦ small_zero _, Small.mk' (constGeneratorCarrierEquiv β c)⟩

/-- `constGenerator β c` is a bounded generator. -/
theorem constGenerator_isBoundedGenerator (β : SmallBasis.{u, v} L) (c : L) :
    IsBoundedGenerator β (constGenerator β c) :=
  (constGenerator_isSmallGenerator β c).isBoundedGenerator

/-- A monotone endomap $f : L \to L$ is bounded if there exists a bounded generator $\phi$ with
$\Gamma_\phi(x) = f(x)$ for all $x : L$. -/
def IsBoundedEndomap (β : SmallBasis.{u, v} L) (f : L → L) : Prop :=
  ∃ ϕ : Set (β.Carrier × L), IsBoundedGenerator β ϕ ∧ ∀ x : L, gammaOp β ϕ x = f x

end BoundedGenerators

/-! ### Section 9: Small Presentations of Sup-Lattices -/

section SmallPresentations

variable {L : Type u} [PartialOrder L] [HasSmallSup.{u, v} L]

/-- A $\mathcal{V}$-presentation $(J, Y, R)$ of a $\mathcal{V}$-generated sup-lattice with basis
$\beta : B \to L$ characterizes $\beta(b) \leq \bigvee X$ in terms of a $\mathcal{V}$-indexed
family $Y : J \to \mathrm{Set}\ B$ and relation $R \subseteq B \times \mathrm{Set}\ B$. -/
structure SmallPresentation (β : SmallBasis.{u, v} L) where
  /-- The $\mathcal{V}$-small index type of basic covering families. -/
  J : Type v
  /-- The generating subsets $Y(j) \subseteq B$. -/
  Y : J → Set β.Carrier
  /-- The covering relation $(b, Y(j)) \in R$. -/
  R : Set (β.Carrier × Set β.Carrier)
  /-- Covering characterization of $\beta(b) \leq \bigvee X$. -/
  mem_iff : ∀ (b : β.Carrier) (X : Set β.Carrier),
    β b ≤ smallSup (fun p : X ↦ β p.1) ↔ ∃ j : J, Y j ⊆ X ∧ (b, Y j) ∈ R

/-- The slice $R_j = \{b \in B \mid (b, Y(j)) \in R\}$ of a $\mathcal{V}$-presentation. -/
def SmallPresentation.relSlice {β : SmallBasis.{u, v} L}
    (pres : SmallPresentation β) (j : pres.J) : Set β.Carrier :=
  {b : β.Carrier | (b, pres.Y j) ∈ pres.R}

@[simp]
theorem SmallPresentation.mem_relSlice_iff {β : SmallBasis.{u, v} L}
    (pres : SmallPresentation β) {j : pres.J} {b : β.Carrier} :
    b ∈ pres.relSlice j ↔ (b, pres.Y j) ∈ pres.R :=
  Iff.rfl

/-- A $\mathcal{V}$-generated sup-lattice with basis $\beta$ is $\mathcal{V}$-presented if it
admits a $\mathcal{V}$-presentation. -/
def IsSmallPresented (β : SmallBasis.{u, v} L) : Prop :=
  Nonempty (SmallPresentation β)

end SmallPresentations

/-- The canonical $\mathcal{V}$-presentation of the powerset lattice `Set A`
($A : \mathrm{Type}\ v$) with its singleton basis. -/
def smallPresentationSet (A : Type v) : SmallPresentation (singletonBasis A) where
  J := A
  Y := Set.singleton
  R := {p : A × Set A | p.1 ∈ p.2}
  mem_iff a X := by
    let a' : A := a
    change ({a'} : Set A) ⊆ ⨆ p : X, ({p.1} : Set A) ↔
      ∃ x : A, ({x} : Set A) ⊆ X ∧ a' ∈ ({x} : Set A)
    simp only [Set.iSup_eq_iUnion, Set.singleton_subset_iff, Set.mem_iUnion,
      Set.mem_singleton_iff, Subtype.exists, exists_prop]
    exact ⟨fun ⟨b, hbX, hab⟩ ↦ ⟨b, Set.singleton_subset_iff.mpr hbX, hab⟩,
      fun ⟨x, hxX, hax⟩ ↦ ⟨x, hxX (Set.mem_singleton x), hax⟩⟩

theorem isSmallPresented_set (A : Type v) : IsSmallPresented (singletonBasis A) :=
  ⟨smallPresentationSet A⟩

/-! ### Section 10 (Part 1): Small Least Closed Subsets and Predicative Tarski Theorem -/

section PredicativeTarski

variable {L : Type u} [PartialOrder L] [HasSmallSup.{u, v} L] (β : SmallBasis.{u, v} L)

/-- Small containment closure (`is-c-closed^V`) relative to a $\mathcal{V}$-presentation
`(J, Y, R)`. -/
def IsSmallCClosed (pres : SmallPresentation β) (S : Set β.Carrier) : Prop :=
  ∀ j : pres.J, pres.Y j ⊆ S → pres.relSlice j ⊆ S

/-- Small $\phi$-closure (`is-ϕ-closed^V`) relative to a generator bound `(I, α)`. -/
def IsSmallPhiClosed (ϕ : Set (β.Carrier × L)) (bnd : GeneratorBound β ϕ)
    (S : Set β.Carrier) : Prop :=
  ∀ (b : β.Carrier) (i : bnd.I) (m : bnd.α i → β.Carrier),
    (b, smallSup (fun z : bnd.α i ↦ β (m z))) ∈ ϕ →
    downSet β (smallSup (fun z : bnd.α i ↦ β (m z))) ⊆ S →
    b ∈ S

/-- The small inductive family $\mathcal{I}_\phi^\mathcal{V} : B \to \mathrm{Prop}$ generated by
the small closure rules `c-cl^V` and `ϕ-cl^V`. -/
inductive SmallLeastClosedSet (ϕ : Set (β.Carrier × L))
    (pres : SmallPresentation β) (bnd : GeneratorBound β ϕ) : β.Carrier → Prop
  | c_cl (j : pres.J) (hY : ∀ u ∈ pres.Y j, SmallLeastClosedSet ϕ pres bnd u)
      (b : β.Carrier) (hb : b ∈ pres.relSlice j) : SmallLeastClosedSet ϕ pres bnd b
  | phi_cl (b : β.Carrier) (i : bnd.I) (m : bnd.α i → β.Carrier)
      (hϕ : (b, smallSup (fun z : bnd.α i ↦ β (m z))) ∈ ϕ)
      (ha : ∀ b' ∈ downSet β (smallSup (fun z : bnd.α i ↦ β (m z))),
        SmallLeastClosedSet ϕ pres bnd b') :
      SmallLeastClosedSet ϕ pres bnd b

/-- The small least closed subset $\mathcal{I}_\phi^\mathcal{V} \subseteq B$ as a `Set`. -/
def smallLeastClosedSet (ϕ : Set (β.Carrier × L))
    (pres : SmallPresentation β) (bnd : GeneratorBound β ϕ) : Set β.Carrier :=
  {b : β.Carrier | SmallLeastClosedSet β ϕ pres bnd b}

@[simp]
theorem mem_smallLeastClosedSet_iff {ϕ : Set (β.Carrier × L)}
    {pres : SmallPresentation β} {bnd : GeneratorBound β ϕ} {b : β.Carrier} :
    b ∈ smallLeastClosedSet β ϕ pres bnd ↔ SmallLeastClosedSet β ϕ pres bnd b :=
  Iff.rfl

/-- Initiality of $\mathcal{I}_\phi^\mathcal{V}$ (`I^V-initial`). -/
theorem smallLeastClosedSet_subset {ϕ : Set (β.Carrier × L)}
    {pres : SmallPresentation β} {bnd : GeneratorBound β ϕ} {P : Set β.Carrier}
    (hc : IsSmallCClosed β pres P) (hϕ : IsSmallPhiClosed β ϕ bnd P) :
    smallLeastClosedSet β ϕ pres bnd ⊆ P := by
  intro b hb
  induction hb with
  | c_cl j _ b' hb' ih => exact hc j ih hb'
  | phi_cl b' i m hmem _ ih => exact hϕ b' i m hmem ih

/-- Under a $\mathcal{V}$-presentation and a generator bound, the large and small least closed
subsets coincide: $\mathcal{I}_\phi = \mathcal{I}_\phi^\mathcal{V}$. -/
theorem leastClosedSet_eq_smallLeastClosedSet (ϕ : Set (β.Carrier × L))
    (pres : SmallPresentation β) (bnd : GeneratorBound β ϕ) :
    leastClosedSet β ϕ = smallLeastClosedSet β ϕ pres bnd := by
  apply Set.Subset.antisymm
  · refine leastClosedSet_subset β ?_ ?_
    · intro U hU b hb
      obtain ⟨j, hjU, hjR⟩ := (pres.mem_iff b U).mp hb
      exact SmallLeastClosedSet.c_cl j (fun u hu ↦ hU (hjU hu)) b hjR
    · intro a b hϕ ha
      obtain ⟨i, s, hs⟩ := bnd.covers a b hϕ
      let m : bnd.α i → β.Carrier := fun z ↦ (s z).1
      have ha_eq : smallSup (fun z : bnd.α i ↦ β (m z)) = a := by
        have hlub : IsLUB (Set.range (fun p : downSet β a ↦ β p.1))
            (smallSup (fun z : bnd.α i ↦ β (m z))) :=
          isLUB_comp_of_surjective (fun p : downSet β a ↦ β p.1) hs
        exact (hlub.unique (isLUB_smallSup (fun p : downSet β a ↦ β p.1))).trans
          (smallSup_downSet β a)
      have hϕ' : (b, smallSup (fun z : bnd.α i ↦ β (m z))) ∈ ϕ := by
        rw [ha_eq]
        exact hϕ
      have ha' : ∀ b' ∈ downSet β (smallSup (fun z : bnd.α i ↦ β (m z))),
          SmallLeastClosedSet β ϕ pres bnd b' := by
        intro b' hb'
        rw [ha_eq] at hb'
        exact ha hb'
      exact SmallLeastClosedSet.phi_cl b i m hϕ' ha'
  · refine smallLeastClosedSet_subset β ?_ ?_
    · intro j hj b hb
      have hle : β b ≤ smallSup (fun p : pres.Y j ↦ β p.1) :=
        (pres.mem_iff b (pres.Y j)).mpr ⟨j, Set.Subset.refl _, hb⟩
      exact LeastClosedSet.c_cl (pres.Y j) hj b hle
    · intro b i m hϕ ha
      exact LeastClosedSet.phi_cl (smallSup (fun z : bnd.α i ↦ β (m z))) b hϕ ha

/-- For a bounded generator $\phi$ on a $\mathcal{V}$-presented sup-lattice,
$b \in \mathcal{I}_\phi$ is $\mathcal{V}$-small for every $b : B$. -/
theorem small_leastClosedSet {ϕ : Set (β.Carrier × L)}
    (hPres : IsSmallPresented β) (hBnd : IsBoundedGenerator β ϕ) (b : β.Carrier) :
    Small.{v} (PLift (b ∈ leastClosedSet β ϕ)) := by
  obtain ⟨pres⟩ := hPres
  obtain ⟨bnd⟩ := hBnd.2
  rw [leastClosedSet_eq_smallLeastClosedSet β ϕ pres bnd]
  exact @Small.mk' (PLift (b ∈ smallLeastClosedSet β ϕ pres bnd))
    {u : PUnit.{v + 1} // b ∈ smallLeastClosedSet β ϕ pres bnd}
    { toFun := fun p ↦ ⟨⟨⟩, p.down⟩
      invFun := fun q ↦ PLift.up q.2
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- **Predicative Tarski Least Fixed Point Theorem**: every bounded monotone endomap
$f : L \to L$ on a $\mathcal{V}$-presented sup-lattice has a least fixed point. -/
theorem tarski_leastFixedPoint_of_bounded (hPres : IsSmallPresented β)
    {f : L → L} (hfBnd : IsBoundedEndomap β f) :
    ∃ p : L, IsLeast {x : L | f x = x} p := by
  obtain ⟨ϕ, hBnd, hGamma⟩ := hfBnd
  obtain ⟨p, hp⟩ := exists_leastFixedPoint_of_small_leastClosedSet β ϕ
    (small_leastClosedSet β hPres hBnd)
  refine ⟨p, ?_, ?_⟩
  · have hgp : gammaOp β ϕ p = p := hp.1
    rw [hGamma p] at hgp
    exact hgp
  · intro x hx
    apply hp.2
    change gammaOp β ϕ x = x
    rw [hGamma x]
    exact hx

end PredicativeTarski

end Papers.arxiv_2401_00841
