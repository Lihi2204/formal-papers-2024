module

public import Papers.arxiv_2401_00841.SupLattice

/-!
# Inductive Generators, Local Operators, and the Deflationary Correspondence

Develops the theory of inductive generators, their least closed subsets $\mathcal{I}_\phi$, local
inductive generators and induced monotone operators $\Gamma_\phi$, the correspondence between
`c-ϕ`-closed subsets and deflationary points, and the impredicative least fixed point corollary
from Sections 5–7 of Ian Ray, *Tarski's least fixed point theorem: A predicative type theoretic
formulation* (`arXiv:2401.00841`).

## Main declarations

- `Papers.arxiv_2401_00841.IsCClosed`, `Papers.arxiv_2401_00841.IsPhiClosed`,
  `Papers.arxiv_2401_00841.IsCPhiClosed`: containment closure and $\phi$-closure of basis
  subsets.
- `Papers.arxiv_2401_00841.LeastClosedSet`, `Papers.arxiv_2401_00841.leastClosedSet`,
  `Papers.arxiv_2401_00841.leastClosedSet_subset`: the least closed subset $\mathcal{I}_\phi$
  and its initiality principle.
- `Papers.arxiv_2401_00841.generatorSlice`, `Papers.arxiv_2401_00841.IsLocalGenerator`,
  `Papers.arxiv_2401_00841.gammaOp`, `Papers.arxiv_2401_00841.gammaOp_monotone`: the local
  slice $S_{\phi, a}$ and induced monotone operator $\Gamma_\phi : L \to L$.
- `Papers.arxiv_2401_00841.exists_localGenerator_gammaOp_eq`: every monotone endomap
  $f : L \to L$ is induced by a canonical local generator.
- `Papers.arxiv_2401_00841.IsDeflationary`,
  `Papers.arxiv_2401_00841.cPhiClosedEquivDeflationary`: equivalence between `c-ϕ`-closed
  basis subsets and $\Gamma_\phi$-deflationary points.
- `Papers.arxiv_2401_00841.exists_leastFixedPoint_of_small_leastClosedSet`,
  `Papers.arxiv_2401_00841.impredicative_leastFixedPoint`: least fixed point theorems for
  $\Gamma_\phi$ and for general monotone endomaps under propositional resizing.

## Source correspondence

- `main.tex` (`sec:5`, `sec:6`, `sec:7`, `arXiv:2401.00841`):
  - `def:BSG`: subsets `ϕ : Set (β.Carrier × L)`.
  - `def:closed-notation`: `IsCClosed`, `IsPhiClosed`.
  - `def:QIT`: `LeastClosedSet`, `leastClosedSet`, `isCClosed_leastClosedSet`,
    `isPhiClosed_leastClosedSet`.
  - Unlabelled Proposition (`sec:5`, initiality): `leastClosedSet_subset`.
  - `def:S`: `generatorSlice`.
  - `prop:S-mono`: `generatorSlice_mono`.
  - `def:local`: `IsLocalGenerator`.
  - `def:Gamma`: `gammaOp`.
  - `prop:Gamma-mono`: `gammaOp_monotone`.
  - `prop:phi-from-mono`: `canonicalGenerator`, `gammaOp_canonicalGenerator`,
    `exists_localGenerator_gammaOp_eq`.
  - `ex:local-BSG's`: `exists_localGenerator_id_set`.
  - `def:closure`: `IsCPhiClosed`.
  - `def:deflationary`: `IsDeflationary`.
  - `prop:correspondance`: `cPhiClosedEquivDeflationary`.
  - `prop:small-QIT-give-fixed-point`: `smallLeastClosedCarrier`, `smallLeastClosedEquiv`,
    `leastFixedPointOfGenerator`, `isLeast_fixedPoint_leastFixedPointOfGenerator`,
    `exists_leastFixedPoint_of_small_leastClosedSet`.
  - `cor:Impredicative-Least-Fixed-Point`: `PropResizing`, `impredicative_leastFixedPoint`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_00841

open HasSmallSup

universe u v w

/-! ### Section 5: Inductive Generators and Least Closed Subsets -/

section InductiveGenerators

variable {L : Type u} [PartialOrder L] [HasSmallSup.{u, v} L] (β : SmallBasis.{u, v} L)

/-- A subset $S \subseteq B$ is closed under containment (`is-c-closed`) if for every
$U \subseteq S$, the basis down-set $\downarrow^B (\bigvee U)$ is contained in $S$. -/
def IsCClosed (S : Set β.Carrier) : Prop :=
  ∀ U : Set β.Carrier, U ⊆ S → downSet β (smallSup (fun p : U ↦ β p.1)) ⊆ S

theorem isCClosed_def (S : Set β.Carrier) :
    IsCClosed β S ↔
      ∀ U : Set β.Carrier, U ⊆ S → ∀ b : β.Carrier,
        β b ≤ smallSup (fun p : U ↦ β p.1) → b ∈ S :=
  Iff.rfl

/-- A subset $S \subseteq B$ is closed under an inductive generator $\phi \subseteq B \times L$
(`is-ϕ-closed`) if whenever $(b, a) \in \phi$ and $\downarrow^B a \subseteq S$, we have $b \in S$.
-/
def IsPhiClosed (ϕ : Set (β.Carrier × L)) (S : Set β.Carrier) : Prop :=
  ∀ (a : L) (b : β.Carrier), (b, a) ∈ ϕ → downSet β a ⊆ S → b ∈ S

theorem isPhiClosed_def (ϕ : Set (β.Carrier × L)) (S : Set β.Carrier) :
    IsPhiClosed β ϕ S ↔
      ∀ (a : L) (b : β.Carrier), (b, a) ∈ ϕ → (∀ b' : β.Carrier, β b' ≤ a → b' ∈ S) → b ∈ S :=
  Iff.rfl

/-- Inductive family defining the least subset $\mathcal{I}_\phi$ of the basis $B$ closed under
containment and under the generator $\phi$. -/
inductive LeastClosedSet (ϕ : Set (β.Carrier × L)) : β.Carrier → Prop
  | c_cl (U : Set β.Carrier) (hU : ∀ u ∈ U, LeastClosedSet ϕ u) (b : β.Carrier)
      (hb : β b ≤ smallSup (fun p : U ↦ β p.1)) : LeastClosedSet ϕ b
  | phi_cl (a : L) (b : β.Carrier) (hϕ : (b, a) ∈ ϕ)
      (ha : ∀ b' ∈ downSet β a, LeastClosedSet ϕ b') : LeastClosedSet ϕ b

/-- The least closed subset $\mathcal{I}_\phi \subseteq B$ as a `Set`. -/
def leastClosedSet (ϕ : Set (β.Carrier × L)) : Set β.Carrier :=
  {b : β.Carrier | LeastClosedSet β ϕ b}

@[simp]
theorem mem_leastClosedSet_iff {ϕ : Set (β.Carrier × L)} {b : β.Carrier} :
    b ∈ leastClosedSet β ϕ ↔ LeastClosedSet β ϕ b :=
  Iff.rfl

/-- $\mathcal{I}_\phi$ is closed under containment (`c-cl`). -/
theorem isCClosed_leastClosedSet (ϕ : Set (β.Carrier × L)) :
    IsCClosed β (leastClosedSet β ϕ) :=
  fun U hU b hb ↦ LeastClosedSet.c_cl U hU b hb

/-- $\mathcal{I}_\phi$ is closed under $\phi$ (`ϕ-cl`). -/
theorem isPhiClosed_leastClosedSet (ϕ : Set (β.Carrier × L)) :
    IsPhiClosed β ϕ (leastClosedSet β ϕ) :=
  fun a b hϕ ha ↦ LeastClosedSet.phi_cl a b hϕ ha

/-- Initiality of $\mathcal{I}_\phi$: every subset $P \subseteq B$ closed under containment and
$\phi$ contains $\mathcal{I}_\phi$. -/
theorem leastClosedSet_subset {ϕ : Set (β.Carrier × L)} {P : Set β.Carrier}
    (hc : IsCClosed β P) (hϕ : IsPhiClosed β ϕ P) :
    leastClosedSet β ϕ ⊆ P := by
  intro b hb
  induction hb with
  | c_cl U _ b' hb' ih => exact hc U ih hb'
  | phi_cl a b' hmem _ ih => exact hϕ a b' hmem ih

end InductiveGenerators

/-! ### Section 6: Local Inductive Generators and Monotone Operators -/

section GeneratorSlices

variable {L : Type u} [PartialOrder L]

/-- The local slice
$S_{\phi, a} = \{b \in B \mid \exists a' : L,\ (b, a') \in \phi \land a' \leq a\}$
associated to a generator $\phi$ and an element $a : L$. -/
def generatorSlice {B : Type v} (ϕ : Set (B × L)) (a : L) : Set B :=
  {b : B | ∃ a' : L, (b, a') ∈ ϕ ∧ a' ≤ a}

@[simp]
theorem mem_generatorSlice_iff {B : Type v} {ϕ : Set (B × L)} {a : L} {b : B} :
    b ∈ generatorSlice ϕ a ↔ ∃ a' : L, (b, a') ∈ ϕ ∧ a' ≤ a :=
  Iff.rfl

/-- Monotonicity of $S_{\phi, a}$ in $a : L$. -/
theorem generatorSlice_mono {B : Type v} (ϕ : Set (B × L)) {x y : L} (hxy : x ≤ y) :
    generatorSlice ϕ x ⊆ generatorSlice ϕ y := by
  rintro b ⟨a', hϕ, ha'x⟩
  exact ⟨a', hϕ, le_trans ha'x hxy⟩

/-- A generator $\phi$ is local when $S_{\phi, a}$ is $\mathcal{V}$-small for every $a : L$. -/
def IsLocalGenerator {B : Type v} (ϕ : Set (B × L)) : Prop :=
  ∀ a : L, Small.{v} (generatorSlice ϕ a)

/-- Every generator on $B : \mathrm{Type}\ v$ is local since `generatorSlice ϕ a : Type v`. -/
theorem isLocalGenerator_of_small_carrier {B : Type v} (ϕ : Set (B × L)) :
    IsLocalGenerator.{u, v} ϕ :=
  fun _ ↦ small_self _

end GeneratorSlices

section LocalGenerators

variable {L : Type u} [PartialOrder L] [HasSmallSup.{u, v} L]

/-- The monotone operator $\Gamma_\phi : L \to L$ defined by
$\Gamma_\phi(a) = \bigvee S_{\phi, a}$. -/
def gammaOp (β : SmallBasis.{u, v} L) (ϕ : Set (β.Carrier × L)) (a : L) : L :=
  smallSup (fun p : generatorSlice ϕ a ↦ β p.1)

/-- Reindexing $\Gamma_\phi(a)$ along any equivalence $e : X \simeq S_{\phi, a}$ with
$X : \mathrm{Type}\ v$. -/
theorem gammaOp_eq_smallSup_of_equiv (β : SmallBasis.{u, v} L) (ϕ : Set (β.Carrier × L))
    {X : Type v} {a : L} (e : X ≃ generatorSlice ϕ a) :
    gammaOp β ϕ a = smallSup (fun x : X ↦ β (e x).1) :=
  (smallSup_comp_equiv (fun p : generatorSlice ϕ a ↦ β p.1) e).symm

/-- $\Gamma_\phi : L \to L$ is monotone for every generator $\phi$. -/
theorem gammaOp_monotone (β : SmallBasis.{u, v} L) (ϕ : Set (β.Carrier × L)) :
    Monotone (gammaOp β ϕ) :=
  fun _ _ hxy ↦ smallSup_mono_of_subset β (generatorSlice_mono ϕ hxy)

/-- The canonical inductive generator $\phi_f = \{(b, a) \mid \beta(b) \leq f(a)\}$ associated
to an endomap $f : L \to L$. -/
def canonicalGenerator (β : SmallBasis.{u, v} L) (f : L → L) : Set (β.Carrier × L) :=
  {p : β.Carrier × L | β p.1 ≤ f p.2}

@[simp]
theorem mem_canonicalGenerator_iff (β : SmallBasis.{u, v} L) (f : L → L)
    {b : β.Carrier} {a : L} :
    (b, a) ∈ canonicalGenerator β f ↔ β b ≤ f a :=
  Iff.rfl

/-- For a monotone map $f : L \to L$, the down-set $\downarrow^B f(x)$ is equivalent to the slice
$S_{\phi_f, x}$. -/
def downSetEquivGeneratorSlice (β : SmallBasis.{u, v} L) {f : L → L} (hf : Monotone f) (x : L) :
    downSet β (f x) ≃ generatorSlice (canonicalGenerator β f) x where
  toFun p := ⟨p.1, x, p.2, le_rfl⟩
  invFun p := ⟨p.1, by
    obtain ⟨a', hba', ha'x⟩ := p.2
    exact le_trans hba' (hf ha'x)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The canonical generator of a monotone map induces $f$ via $\Gamma_{\phi_f}(x) = f(x)$. -/
theorem gammaOp_canonicalGenerator (β : SmallBasis.{u, v} L) {f : L → L} (hf : Monotone f)
    (x : L) : gammaOp β (canonicalGenerator β f) x = f x := by
  rw [gammaOp_eq_smallSup_of_equiv β (canonicalGenerator β f)
    (downSetEquivGeneratorSlice β hf x)]
  exact smallSup_downSet β (f x)

/-- Every monotone endomap $f : L \to L$ is induced by a local generator $\phi$ satisfying
$\Gamma_\phi(x) = f(x)$ for all $x : L$. -/
theorem exists_localGenerator_gammaOp_eq (β : SmallBasis.{u, v} L) {f : L → L} (hf : Monotone f) :
    ∃ ϕ : Set (β.Carrier × L), IsLocalGenerator.{u, v} ϕ ∧ ∀ x : L, gammaOp β ϕ x = f x :=
  ⟨canonicalGenerator β f, isLocalGenerator_of_small_carrier _, gammaOp_canonicalGenerator β hf⟩

/-- On the powerset lattice `Set A` ($A : \mathrm{Type}\ v$), the identity map is induced by a
local generator. -/
theorem exists_localGenerator_id_set (A : Type v) :
    ∃ ϕ : Set ((singletonBasis A).Carrier × Set A),
      IsLocalGenerator.{v, v} ϕ ∧ ∀ X : Set A, gammaOp (singletonBasis A) ϕ X = X :=
  exists_localGenerator_gammaOp_eq (singletonBasis A) monotone_id

end LocalGenerators

/-! ### Section 7: Closure-Deflationary Correspondence and Least Fixed Points -/

section FixedPointCorrespondence

variable {L : Type u} [PartialOrder L] [HasSmallSup.{u, v} L] (β : SmallBasis.{u, v} L)

/-- Combined closure under containment and under $\phi$ (`is-c-ϕ-closed`). -/
def IsCPhiClosed (ϕ : Set (β.Carrier × L)) (P : Set β.Carrier) : Prop :=
  IsCClosed β P ∧ IsPhiClosed β ϕ P

theorem isCPhiClosed_leastClosedSet (ϕ : Set (β.Carrier × L)) :
    IsCPhiClosed β ϕ (leastClosedSet β ϕ) :=
  ⟨isCClosed_leastClosedSet β ϕ, isPhiClosed_leastClosedSet β ϕ⟩

/-- An element $a : L$ is deflationary with respect to $\Gamma_\phi$ when
$\Gamma_\phi(a) \leq a$. -/
def IsDeflationary (ϕ : Set (β.Carrier × L)) (a : L) : Prop :=
  gammaOp β ϕ a ≤ a

/-- If $P \subseteq B$ is `c-ϕ`-closed, then $\bigvee P$ is deflationary for $\Gamma_\phi$. -/
theorem isDeflationary_smallSup_of_isCPhiClosed {ϕ : Set (β.Carrier × L)} {P : Set β.Carrier}
    (hP : IsCPhiClosed β ϕ P) :
    IsDeflationary β ϕ (smallSup (fun p : P ↦ β p.1)) := by
  refine smallSup_le _ fun q ↦ ?_
  obtain ⟨a', hϕ, ha'⟩ := q.2
  have hdown : downSet β a' ⊆ P := fun b' hb' ↦
    hP.1 P (Set.Subset.refl P) (le_trans hb' ha')
  have hmem : q.1 ∈ P := hP.2 a' q.1 hϕ hdown
  exact le_smallSup (fun p : P ↦ β p.1) ⟨q.1, hmem⟩

/-- If $a : L$ is deflationary for $\Gamma_\phi$, then $\downarrow^B a$ is `c-ϕ`-closed. -/
theorem isCPhiClosed_downSet_of_isDeflationary {ϕ : Set (β.Carrier × L)} {a : L}
    (ha : IsDeflationary β ϕ a) :
    IsCPhiClosed β ϕ (downSet β a) := by
  refine ⟨?_, ?_⟩
  · intro U hU b hb
    calc
      β b ≤ smallSup (fun p : U ↦ β p.1) := hb
      _ ≤ smallSup (fun p : downSet β a ↦ β p.1) := smallSup_mono_of_subset β hU
      _ = a := smallSup_downSet β a
  · intro a' b hϕ hsub
    have ha'a : a' ≤ a := by
      calc
        a' = smallSup (fun p : downSet β a' ↦ β p.1) := (smallSup_downSet β a').symm
        _ ≤ smallSup (fun p : downSet β a ↦ β p.1) := smallSup_mono_of_subset β hsub
        _ = a := smallSup_downSet β a
    have hslice : b ∈ generatorSlice ϕ a := ⟨a', hϕ, ha'a⟩
    exact le_trans (le_smallSup (fun p : generatorSlice ϕ a ↦ β p.1) ⟨b, hslice⟩) ha

/-- For any containment-closed subset $P \subseteq B$, $\downarrow^B (\bigvee P) = P$. -/
theorem downSet_smallSup_eq_of_isCClosed {P : Set β.Carrier} (hP : IsCClosed β P) :
    downSet β (smallSup (fun p : P ↦ β p.1)) = P := by
  ext b
  exact ⟨fun hb ↦ hP P (Set.Subset.refl P) hb,
    fun hb ↦ le_smallSup (fun p : P ↦ β p.1) ⟨b, hb⟩⟩

/-- Equivalence between `c-ϕ`-closed subsets of $B$ and $\Gamma_\phi$-deflationary points in $L$.
-/
def cPhiClosedEquivDeflationary (ϕ : Set (β.Carrier × L)) :
    {P : Set β.Carrier // IsCPhiClosed β ϕ P} ≃ {a : L // IsDeflationary β ϕ a} where
  toFun P := ⟨smallSup (fun p : P.1 ↦ β p.1), isDeflationary_smallSup_of_isCPhiClosed β P.2⟩
  invFun a := ⟨downSet β a.1, isCPhiClosed_downSet_of_isDeflationary β a.2⟩
  left_inv P := Subtype.ext (downSet_smallSup_eq_of_isCClosed β P.2.1)
  right_inv a := Subtype.ext (smallSup_downSet β a.1)

/-- The $\mathcal{V}$-small total space $\mathbb{T}(\mathcal{I}_\phi^\mathcal{V})$ formed by
shrinking each membership proposition $b \in \mathcal{I}_\phi$ into $\mathrm{Type}\ v$. -/
def smallLeastClosedCarrier (ϕ : Set (β.Carrier × L))
    (hSmall : ∀ b : β.Carrier, Small.{v} (PLift (b ∈ leastClosedSet β ϕ))) : Type v :=
  Σ b : β.Carrier, @Shrink.{v} (PLift (b ∈ leastClosedSet β ϕ)) (hSmall b)

/-- Equivalence between the shrunk $\mathcal{V}$-small total space and the subtype
`leastClosedSet β ϕ`. -/
noncomputable def smallLeastClosedEquiv (ϕ : Set (β.Carrier × L))
    (hSmall : ∀ b : β.Carrier, Small.{v} (PLift (b ∈ leastClosedSet β ϕ))) :
    smallLeastClosedCarrier β ϕ hSmall ≃ leastClosedSet β ϕ where
  toFun p := ⟨p.1, ((@equivShrink (PLift (p.1 ∈ leastClosedSet β ϕ)) (hSmall p.1)).symm p.2).down⟩
  invFun q := ⟨q.1, @equivShrink (PLift (q.1 ∈ leastClosedSet β ϕ)) (hSmall q.1) (PLift.up q.2)⟩
  left_inv p := by
    rcases p with ⟨b, s⟩
    refine Sigma.ext rfl (heq_of_eq ?_)
    apply (@equivShrink (PLift (b ∈ leastClosedSet β ϕ)) (hSmall b)).symm.injective
    simp only [Equiv.symm_apply_apply]
  right_inv q := Subtype.ext rfl

/-- The candidate least fixed point $\bigvee \mathcal{I}_\phi^\mathcal{V}$ of $\Gamma_\phi$,
formed using the $\mathcal{V}$-small carrier `smallLeastClosedCarrier`. -/
noncomputable def leastFixedPointOfGenerator (ϕ : Set (β.Carrier × L))
    (hSmall : ∀ b : β.Carrier, Small.{v} (PLift (b ∈ leastClosedSet β ϕ))) : L :=
  smallSup (fun p : smallLeastClosedCarrier β ϕ hSmall ↦ β p.1)

theorem leastFixedPointOfGenerator_eq_smallSup (ϕ : Set (β.Carrier × L))
    (hSmall : ∀ b : β.Carrier, Small.{v} (PLift (b ∈ leastClosedSet β ϕ))) :
    leastFixedPointOfGenerator β ϕ hSmall =
      smallSup (fun q : leastClosedSet β ϕ ↦ β q.1) :=
  smallSup_comp_equiv (fun q : leastClosedSet β ϕ ↦ β q.1) (smallLeastClosedEquiv β ϕ hSmall)

/-- When membership in $\mathcal{I}_\phi$ is $\mathcal{V}$-small, `leastFixedPointOfGenerator`
is the least fixed point of $\Gamma_\phi$. -/
theorem isLeast_fixedPoint_leastFixedPointOfGenerator (ϕ : Set (β.Carrier × L))
    (hSmall : ∀ b : β.Carrier, Small.{v} (PLift (b ∈ leastClosedSet β ϕ))) :
    IsLeast {x : L | gammaOp β ϕ x = x} (leastFixedPointOfGenerator β ϕ hSmall) := by
  have hp_eq : leastFixedPointOfGenerator β ϕ hSmall =
      smallSup (fun q : leastClosedSet β ϕ ↦ β q.1) :=
    leastFixedPointOfGenerator_eq_smallSup β ϕ hSmall
  have hp_defl : IsDeflationary β ϕ (leastFixedPointOfGenerator β ϕ hSmall) := by
    rw [hp_eq]
    exact isDeflationary_smallSup_of_isCPhiClosed β (isCPhiClosed_leastClosedSet β ϕ)
  have hgp_defl : IsDeflationary β ϕ (gammaOp β ϕ (leastFixedPointOfGenerator β ϕ hSmall)) :=
    gammaOp_monotone β ϕ hp_defl
  have hgp_closed : IsCPhiClosed β ϕ (downSet β (gammaOp β ϕ
      (leastFixedPointOfGenerator β ϕ hSmall))) :=
    isCPhiClosed_downSet_of_isDeflationary β hgp_defl
  have hp_le_gp : leastFixedPointOfGenerator β ϕ hSmall ≤
      gammaOp β ϕ (leastFixedPointOfGenerator β ϕ hSmall) := by
    calc
      leastFixedPointOfGenerator β ϕ hSmall =
          smallSup (fun q : leastClosedSet β ϕ ↦ β q.1) := hp_eq
      _ ≤ smallSup (fun q : downSet β (gammaOp β ϕ
            (leastFixedPointOfGenerator β ϕ hSmall)) ↦ β q.1) :=
        smallSup_mono_of_subset β (leastClosedSet_subset β hgp_closed.1 hgp_closed.2)
      _ = gammaOp β ϕ (leastFixedPointOfGenerator β ϕ hSmall) :=
        smallSup_downSet β (gammaOp β ϕ (leastFixedPointOfGenerator β ϕ hSmall))
  refine ⟨le_antisymm hp_defl hp_le_gp, ?_⟩
  intro x hx
  have hx_closed : IsCPhiClosed β ϕ (downSet β x) :=
    isCPhiClosed_downSet_of_isDeflationary β (le_of_eq hx)
  calc
    leastFixedPointOfGenerator β ϕ hSmall =
        smallSup (fun q : leastClosedSet β ϕ ↦ β q.1) := hp_eq
    _ ≤ smallSup (fun q : downSet β x ↦ β q.1) :=
      smallSup_mono_of_subset β (leastClosedSet_subset β hx_closed.1 hx_closed.2)
    _ = x := smallSup_downSet β x

/-- Existence of a least fixed point for $\Gamma_\phi$ whenever $b \in \mathcal{I}_\phi$ is
$\mathcal{V}$-small for all $b : B$. -/
theorem exists_leastFixedPoint_of_small_leastClosedSet (ϕ : Set (β.Carrier × L))
    (hSmall : ∀ b : β.Carrier, Small.{v} (PLift (b ∈ leastClosedSet β ϕ))) :
    ∃ p : L, IsLeast {x : L | gammaOp β ϕ x = x} p :=
  ⟨leastFixedPointOfGenerator β ϕ hSmall,
    isLeast_fixedPoint_leastFixedPointOfGenerator β ϕ hSmall⟩

end FixedPointCorrespondence

/-- Propositional resizing from $\mathrm{Type}\ w$ into $\mathrm{Type}\ v$: every proposition in
$\mathrm{Type}\ w$ is $\mathcal{V}$-small. -/
def PropResizing : Prop :=
  ∀ (P : Type w), Subsingleton P → Small.{v} P

/-- Propositional resizing holds in Lean's impredicative `Prop` hierarchy. -/
theorem propResizing_holds : PropResizing.{v, w} := by
  intro P hP
  exact @Small.mk' P (ULift.{v, 0} (PLift (Nonempty P)))
    { toFun := fun p ↦ ULift.up (PLift.up (Nonempty.intro p))
      invFun := fun q ↦ Classical.choice q.down.down
      left_inv := fun _ ↦ hP.elim _ _
      right_inv := fun _ ↦ Subsingleton.elim _ _ }

/-- Impredicative least fixed point corollary: under propositional resizing
$\mathrm{Prop\text{-}Resizing}_{\mathcal{U} \sqcup \mathcal{V}^+, \mathcal{V}}$, every monotone
endomap $f : L \to L$ on a $\mathcal{V}$-generated sup-lattice has a least fixed point. -/
theorem impredicative_leastFixedPoint {L : Type u} [PartialOrder L] [HasSmallSup.{u, v} L]
    (β : SmallBasis.{u, v} L) (hResize : PropResizing.{v, max u (v + 1)})
    {f : L → L} (hf : Monotone f) :
    ∃ p : L, IsLeast {x : L | f x = x} p := by
  let ϕ := canonicalGenerator β f
  have hSmall : ∀ b : β.Carrier, Small.{v} (PLift (b ∈ leastClosedSet β ϕ)) := by
    intro b
    have hULift : Small.{v}
        (ULift.{max u (v + 1), 0} (PLift (b ∈ leastClosedSet β ϕ))) :=
      hResize (ULift.{max u (v + 1), 0} (PLift (b ∈ leastClosedSet β ϕ))) inferInstance
    exact @small_map _ _ hULift Equiv.ulift.{max u (v + 1), 0}.symm
  obtain ⟨p, hp⟩ := exists_leastFixedPoint_of_small_leastClosedSet β ϕ hSmall
  refine ⟨p, ?_, ?_⟩
  · have hgp : gammaOp β ϕ p = p := hp.1
    rw [gammaOp_canonicalGenerator β hf p] at hgp
    exact hgp
  · intro x hx
    apply hp.2
    change gammaOp β ϕ x = x
    rw [gammaOp_canonicalGenerator β hf x]
    exact hx

end Papers.arxiv_2401_00841
