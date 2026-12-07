module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghislain Fourier, León van Eß, "A minimal
   Gr\"obner basis for simple $\mathfrak{sl}_n$- or $\mathfrak{sp}_n$-modules", arXiv:2401.01634
   (v2), https://arxiv.org/abs/2401.01634. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_01634.DyckPaths
public import Papers.arxiv_2401_01634.MinkowskiBasis
public import Papers.arxiv_2401_01634.PBWDegenerate

/-!
# Triangular PBW Bases, Fundamental Weights, and Highest-Weight Evaluation

Constructs adapted triangular PBW bases $\mathfrak{n}^- \oplus \mathfrak{h} \oplus \mathfrak{n}^+$
equipped with the graded reverse lexicographic monomial ordering satisfying
$\mathfrak{n}^- > \mathfrak{h} > \mathfrak{n}^+$, fundamental weights $\omega_1, \dots, \omega_n$,
dominant-integral coordinate decompositions $\lambda = \sum_k m_k \omega_k$, and evaluation maps
into finite-dimensional highest-weight representations.

## Main declarations

* `Papers.«arxiv-2401.01634».TriangularPBWIndex`: ordered index type
  `neg α < cartan i < pos β` reversing a good order on positive roots so that
  `TauCeti.MonomialOrder.degRevLex` satisfies $\mathfrak{n}^- > \mathfrak{h} > \mathfrak{n}^+$ and
  $f_\alpha > f_\beta \iff \beta <_{\mathrm{good}} \alpha$.
* `Papers.«arxiv-2401.01634».TriangularLieData`: root-vector and simple-root parameterization for a
  finite-dimensional Killing Lie algebra with splitting Cartan subalgebra, inducing adapted bases of
  $\mathfrak{n}^-$, $\mathfrak{h}$, $\mathfrak{n}^+$, and $\mathfrak{g}$.
* `Papers.«arxiv-2401.01634».TriangularLieData.fundWeight`: fundamental weights $\omega_k$ dual to
  simple coroots, with `isDominantIntegral_iff_exists_sum_fundWeight`.
* `Papers.«arxiv-2401.01634».eq_zero_pbwDegenerate_of_linearIndependent_evalNeg`: deduces linear
  independence modulo $I^a(\lambda)$ from spanning modulo $I^a(\lambda)$ together with linear
  independence of the corresponding PBW monomial vectors in $V(\lambda)$.
* `Papers.«arxiv-2401.01634».linearIndependent_evalNeg_of_highestWeightVector`: transfers linear
  independence on any finite-dimensional Lie module containing a highest weight vector of weight
  $\lambda$ to `evalNeg b lam`.

## Source correspondence

* Sections 2.1–2.2 (`\label{sec-pre}`, `\label{subsec-gb}`) of `arXiv:2401.01634v2`, verified under
  standard Lean axioms.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2401_01634

open LieAlgebra LieModule Module UniversalEnvelopingAlgebra
open MvPolynomial (monomial homogeneousComponent IsHomogeneous lcoeff
  homogeneousComponent_isHomogeneous homogeneousComponent_eq_self homogeneousComponent_of_mem
  isHomogeneous_monomial)
open TauCeti (irreducibleQuotient irreducibleQuotientGenerator IsDominantIntegral
  positiveNilradical negativeNilradical borelSubalgebra posRoots support_subset_posRoots)
open TauCeti.UniversalEnvelopingAlgebra (representation pbwFiltration pbwFiltrationPrevious
  asModule isScalarTower_asModule asModule_smul_def map_representation)
open scoped MonomialOrder

/-! ### Part 1: Ordered Triangular Index Type for `degRevLex` -/

/-- Disjoint union index type ordering negative root vectors `neg α`, simple coroots `cartan i`,
and positive root vectors `pos α` so that `neg _ < cartan _ < pos _`. -/
inductive TriangularPBWIndex (PosRoot : Type*) (n : ℕ) where
  /-- Index of the lowering root vector $f_\alpha \in \mathfrak{n}^-_{-\alpha}$. -/
  | neg (α : PosRoot)
  /-- Index of the $i$-th simple coroot $h_{\alpha_i} \in \mathfrak{h}$. -/
  | cartan (i : Fin n)
  /-- Index of the raising root vector $e_\alpha \in \mathfrak{n}^+_\alpha$. -/
  | pos (α : PosRoot)
  deriving DecidableEq

section TriangularIndex

variable {PosRoot : Type*} {n : ℕ}

/-- Canonical equivalence `TriangularPBWIndex PosRoot n ≃ PosRoot ⊕ (Fin n ⊕ PosRoot)`. -/
def TriangularPBWIndex.equivSum :
    TriangularPBWIndex PosRoot n ≃ PosRoot ⊕ (Fin n ⊕ PosRoot) where
  toFun
    | .neg α => .inl α
    | .cartan i => .inr (.inl i)
    | .pos α => .inr (.inr α)
  invFun
    | .inl α => .neg α
    | .inr (.inl i) => .cartan i
    | .inr (.inr α) => .pos α
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with α | (i | α) <;> rfl

instance instFintypeTriangularPBWIndex [Fintype PosRoot] :
    Fintype (TriangularPBWIndex PosRoot n) :=
  Fintype.ofEquiv _ TriangularPBWIndex.equivSum.symm

instance instFiniteTriangularPBWIndex [Finite PosRoot] :
    Finite (TriangularPBWIndex PosRoot n) :=
  Finite.of_equiv _ TriangularPBWIndex.equivSum.symm

/-- Predicate selecting the $\mathfrak{n}^-$ block of `TriangularPBWIndex`. -/
def IsNegPBWIndex : TriangularPBWIndex PosRoot n → Prop
  | .neg _ => True
  | .cartan _ => False
  | .pos _ => False

@[simp] theorem isNegPBWIndex_neg (α : PosRoot) :
    IsNegPBWIndex (.neg α : TriangularPBWIndex PosRoot n) := by
  simp [IsNegPBWIndex]

@[simp] theorem not_isNegPBWIndex_cartan (i : Fin n) :
    ¬ IsNegPBWIndex (.cartan i : TriangularPBWIndex PosRoot n) := by
  simp [IsNegPBWIndex]

@[simp] theorem not_isNegPBWIndex_pos (α : PosRoot) :
    ¬ IsNegPBWIndex (.pos α : TriangularPBWIndex PosRoot n) := by
  simp [IsNegPBWIndex]

instance instDecidablePredIsNegPBWIndex :
    DecidablePred (@IsNegPBWIndex PosRoot n)
  | .neg α => isTrue (isNegPBWIndex_neg α)
  | .cartan i => isFalse (not_isNegPBWIndex_cartan i)
  | .pos α => isFalse (not_isNegPBWIndex_pos α)

/-- Comparison relation on `TriangularPBWIndex PosRoot n` induced by a linear order `lo` on
`PosRoot`: places `neg < cartan < pos` and reverses `lo` on `neg` (and `pos`) so that under
`TauCeti.MonomialOrder.degRevLex` we have $\mathfrak{n}^- > \mathfrak{h} > \mathfrak{n}^+$ and
$X_{\mathrm{neg}(\alpha)} > X_{\mathrm{neg}(\beta)} \iff \beta <_{\mathrm{lo}} \alpha$. -/
def triangularPBWLE (lo : LinearOrder PosRoot) :
    TriangularPBWIndex PosRoot n → TriangularPBWIndex PosRoot n → Prop
  | .neg α, .neg β => lo.le β α
  | .neg _, .cartan _ => True
  | .neg _, .pos _ => True
  | .cartan _, .neg _ => False
  | .cartan i, .cartan j => i ≤ j
  | .cartan _, .pos _ => True
  | .pos _, .neg _ => False
  | .pos _, .cartan _ => False
  | .pos α, .pos β => lo.le β α

/-- Strict comparison relation corresponding to `triangularPBWLE`. -/
def triangularPBWLT (lo : LinearOrder PosRoot) :
    TriangularPBWIndex PosRoot n → TriangularPBWIndex PosRoot n → Prop
  | .neg α, .neg β => lo.lt β α
  | .neg _, .cartan _ => True
  | .neg _, .pos _ => True
  | .cartan _, .neg _ => False
  | .cartan i, .cartan j => i < j
  | .cartan _, .pos _ => True
  | .pos _, .neg _ => False
  | .pos _, .cartan _ => False
  | .pos α, .pos β => lo.lt β α

@[instance_reducible]
private def decidableTriangularPBWLE (lo : LinearOrder PosRoot) :
    DecidableRel (@triangularPBWLE PosRoot n lo)
  | .neg α, .neg β => @lo.toDecidableLE β α
  | .neg _, .cartan _ => isTrue trivial
  | .neg _, .pos _ => isTrue trivial
  | .cartan _, .neg _ => isFalse not_false
  | .cartan i, .cartan j => inferInstanceAs (Decidable (i ≤ j))
  | .cartan _, .pos _ => isTrue trivial
  | .pos _, .neg _ => isFalse not_false
  | .pos _, .cartan _ => isFalse not_false
  | .pos α, .pos β => @lo.toDecidableLE β α

@[instance_reducible]
private def decidableTriangularPBWLT (lo : LinearOrder PosRoot) :
    DecidableRel (@triangularPBWLT PosRoot n lo)
  | .neg α, .neg β => @lo.toDecidableLT β α
  | .neg _, .cartan _ => isTrue trivial
  | .neg _, .pos _ => isTrue trivial
  | .cartan _, .neg _ => isFalse not_false
  | .cartan i, .cartan j => inferInstanceAs (Decidable (i < j))
  | .cartan _, .pos _ => isTrue trivial
  | .pos _, .neg _ => isFalse not_false
  | .pos _, .cartan _ => isFalse not_false
  | .pos α, .pos β => @lo.toDecidableLT β α

/-- `LinearOrder` structure on `TriangularPBWIndex PosRoot n` induced by `lo`. -/
@[instance_reducible]
def triangularPBWLinearOrder [DecidableEq PosRoot] (lo : LinearOrder PosRoot) :
    LinearOrder (TriangularPBWIndex PosRoot n) where
  le := triangularPBWLE lo
  lt := triangularPBWLT lo
  le_refl x := by
    cases x with
    | neg α => exact lo.le_refl α
    | cartan i => exact le_rfl
    | pos α => exact lo.le_refl α
  le_trans x y z hxy hyz := by
    cases x <;> cases y <;> cases z <;> simp only [triangularPBWLE] at hxy hyz ⊢
    · exact lo.le_trans _ _ _ hyz hxy
    · exact le_trans hxy hyz
    · exact lo.le_trans _ _ _ hyz hxy
  le_antisymm x y hxy hyx := by
    cases x <;> cases y <;> simp only [triangularPBWLE] at hxy hyx
    · exact congrArg TriangularPBWIndex.neg (lo.le_antisymm _ _ hyx hxy)
    · exact congrArg TriangularPBWIndex.cartan (le_antisymm hxy hyx)
    · exact congrArg TriangularPBWIndex.pos (lo.le_antisymm _ _ hyx hxy)
  le_total x y := by
    cases x <;> cases y <;> simp only [triangularPBWLE, true_or, or_true]
    · exact (lo.le_total _ _).symm
    · exact le_total _ _
    · exact (lo.le_total _ _).symm
  lt_iff_le_not_ge x y := by
    cases x <;> cases y <;> simp only [triangularPBWLE, triangularPBWLT, not_false_eq_true,
      not_true_eq_false, and_true, and_false]
    · exact lo.lt_iff_le_not_ge _ _
    · exact lt_iff_le_not_ge
    · exact lo.lt_iff_le_not_ge _ _
  toDecidableLE := decidableTriangularPBWLE lo
  toDecidableEq := inferInstance
  toDecidableLT := decidableTriangularPBWLT lo

/-- Dual linear order on `PosRoot` reversing `lo`, used as the index order on $\mathfrak{n}^-$. -/
@[instance_reducible]
def dualPosRootLinearOrder [DecidableEq PosRoot] (lo : LinearOrder PosRoot) :
    LinearOrder PosRoot where
  le α β := lo.le β α
  lt α β := lo.lt β α
  le_refl α := lo.le_refl α
  le_trans _ _ _ h1 h2 := lo.le_trans _ _ _ h2 h1
  le_antisymm _ _ h1 h2 := lo.le_antisymm _ _ h2 h1
  le_total α β := (lo.le_total α β).symm
  lt_iff_le_not_ge α β := lo.lt_iff_le_not_ge β α
  toDecidableLE α β := @lo.toDecidableLE β α
  toDecidableEq := inferInstance
  toDecidableLT α β := @lo.toDecidableLT β α
  min a b := @ite _ (lo.le b a) (@lo.toDecidableLE b a) a b
  max a b := @ite _ (lo.le b a) (@lo.toDecidableLE b a) b a
  min_def _ _ := rfl
  max_def _ _ := rfl
  compare a b :=
    @ite _ (lo.lt b a) (@lo.toDecidableLT b a) Ordering.lt
      (@ite _ (a = b) inferInstance Ordering.eq Ordering.gt)
  compare_eq_compareOfLessAndEq _ _ := rfl

/-- Every `IsNegPBWIndex` element strictly precedes every `¬ IsNegPBWIndex` element under
`triangularPBWLinearOrder lo`. -/
theorem isNegPBWIndex_lt_of_not [DecidableEq PosRoot] (lo : LinearOrder PosRoot)
    (i j : TriangularPBWIndex PosRoot n) (hi : IsNegPBWIndex i) (hj : ¬ IsNegPBWIndex j) :
    @LT.lt _ (triangularPBWLinearOrder lo).toLT i j := by
  change triangularPBWLT lo i j
  cases i with
  | neg _ =>
    cases j with
    | neg _ => exact absurd (isNegPBWIndex_neg _) hj
    | cartan _ => exact trivial
    | pos _ => exact trivial
  | cartan _ => exact absurd hi (not_isNegPBWIndex_cartan _)
  | pos _ => exact absurd hi (not_isNegPBWIndex_pos _)

/-- Order-embedding of `(PosRoot, dualPosRootLinearOrder lo)` into `TriangularPBWIndex PosRoot n`
via `.neg`. -/
def negOrderEmb [DecidableEq PosRoot] (lo : LinearOrder PosRoot) :
    @OrderEmbedding PosRoot (TriangularPBWIndex PosRoot n)
      (dualPosRootLinearOrder lo).toLE (triangularPBWLinearOrder lo).toLE where
  toFun := TriangularPBWIndex.neg
  inj' _ _ h := by injection h
  map_rel_iff' := by intro _ _; rfl

@[simp] theorem negOrderEmb_apply [DecidableEq PosRoot] (lo : LinearOrder PosRoot) (α : PosRoot) :
    negOrderEmb (n := n) lo α = .neg α := by
  rfl

/-- Embeds a positive-root multi-exponent `s : PosRoot →₀ ℕ` into the `.neg` block of
`TriangularPBWIndex PosRoot n →₀ ℕ`. -/
noncomputable def embedNegExponents (s : PosRoot →₀ ℕ) : TriangularPBWIndex PosRoot n →₀ ℕ :=
  s.embDomain ⟨TriangularPBWIndex.neg, fun _ _ h ↦ by injection h⟩

theorem mapDomain_neg_eq_embedNegExponents (s : PosRoot →₀ ℕ) :
    Finsupp.mapDomain (@TriangularPBWIndex.neg PosRoot n) s = embedNegExponents s := by
  rw [embedNegExponents, Finsupp.embDomain_eq_mapDomain]
  rfl

@[simp] theorem embDomain_negOrderEmb [DecidableEq PosRoot] (lo : LinearOrder PosRoot)
    (s : PosRoot →₀ ℕ) :
    s.embDomain (negOrderEmb (n := n) lo).toEmbedding = embedNegExponents s := by
  rw [Finsupp.embDomain_eq_mapDomain, embedNegExponents, Finsupp.embDomain_eq_mapDomain]
  rfl

@[simp] theorem embedNegExponents_neg (s : PosRoot →₀ ℕ) (α : PosRoot) :
    (embedNegExponents s : TriangularPBWIndex PosRoot n →₀ ℕ) (.neg α) = s α :=
  Finsupp.embDomain_apply_self ⟨TriangularPBWIndex.neg, fun _ _ h ↦ by injection h⟩ s α

@[simp] theorem embedNegExponents_cartan (s : PosRoot →₀ ℕ) (i : Fin n) :
    (embedNegExponents s : TriangularPBWIndex PosRoot n →₀ ℕ) (.cartan i) = 0 :=
  Finsupp.embDomain_of_notMem_range _ _ _ (by rintro ⟨α, ⟨⟩⟩)

@[simp] theorem embedNegExponents_pos (s : PosRoot →₀ ℕ) (α : PosRoot) :
    (embedNegExponents s : TriangularPBWIndex PosRoot n →₀ ℕ) (.pos α) = 0 :=
  Finsupp.embDomain_of_notMem_range _ _ _ (by rintro ⟨α, ⟨⟩⟩)

@[simp] theorem embedNegExponents_zero :
    (embedNegExponents (0 : PosRoot →₀ ℕ) : TriangularPBWIndex PosRoot n →₀ ℕ) = 0 := by
  ext x; cases x <;> simp

@[simp] theorem embedNegExponents_add (s t : PosRoot →₀ ℕ) :
    (embedNegExponents (s + t) : TriangularPBWIndex PosRoot n →₀ ℕ) =
      embedNegExponents s + embedNegExponents t := by
  ext x; cases x <;> simp

@[simp] theorem embedNegExponents_single (α : PosRoot) (k : ℕ) :
    (embedNegExponents (Finsupp.single α k) : TriangularPBWIndex PosRoot n →₀ ℕ) =
      Finsupp.single (.neg α) k :=
  Finsupp.embDomain_single _ α k

@[simp] theorem embedNegExponents_le_iff {s t : PosRoot →₀ ℕ} :
    (embedNegExponents s : TriangularPBWIndex PosRoot n →₀ ℕ) ≤ embedNegExponents t ↔ s ≤ t := by
  refine ⟨fun h α ↦ by simpa using h (.neg α), fun h x ↦ ?_⟩
  cases x <;> simp [h _]

theorem embedNegExponents_injective :
    Function.Injective (@embedNegExponents PosRoot n) := fun s t h ↦ by
  ext α; simpa using DFunLike.congr_fun h (.neg α)

theorem support_embedNegExponents_pure (s : PosRoot →₀ ℕ) :
    ∀ x ∈ (embedNegExponents s : TriangularPBWIndex PosRoot n →₀ ℕ).support,
      IsNegPBWIndex x := fun x hx ↦ by
  cases x with
  | neg α => exact isNegPBWIndex_neg α
  | cartan i => exact absurd (embedNegExponents_cartan s i) (Finsupp.mem_support_iff.mp hx)
  | pos α => exact absurd (embedNegExponents_pos s α) (Finsupp.mem_support_iff.mp hx)

@[simp] theorem degree_embedNegExponents (s : PosRoot →₀ ℕ) :
    (embedNegExponents s : TriangularPBWIndex PosRoot n →₀ ℕ).degree = s.degree := by
  rw [Finsupp.degree_apply, Finsupp.degree_apply, embedNegExponents,
    Finsupp.support_embDomain, Finset.sum_map]
  exact Finset.sum_congr rfl fun α _ ↦
    Finsupp.embDomain_apply_self ⟨TriangularPBWIndex.neg, fun _ _ h ↦ by injection h⟩ s α

theorem expDegree_eq_degree (s : PosRoot →₀ ℕ) : expDegree s = s.degree := by
  rw [expDegree_def, Finsupp.degree_apply, Finsupp.sum]

/-- Projects a `TriangularPBWIndex` exponent vector onto its `.neg` coordinates. -/
noncomputable def extractNegExponents [Fintype PosRoot]
    (γ : TriangularPBWIndex PosRoot n →₀ ℕ) : PosRoot →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun α ↦ γ (.neg α)

@[simp] theorem extractNegExponents_apply [Fintype PosRoot]
    (γ : TriangularPBWIndex PosRoot n →₀ ℕ) (α : PosRoot) :
    extractNegExponents γ α = γ (.neg α) := by
  simp [extractNegExponents]

@[simp] theorem extractNegExponents_embedNegExponents [Fintype PosRoot]
    (s : PosRoot →₀ ℕ) :
    extractNegExponents (embedNegExponents s : TriangularPBWIndex PosRoot n →₀ ℕ) = s := by
  ext α; simp

theorem embed_extract_eq_of_pure [Fintype PosRoot]
    {γ : TriangularPBWIndex PosRoot n →₀ ℕ}
    (hγ : ∀ x ∈ γ.support, IsNegPBWIndex x) :
    embedNegExponents (extractNegExponents γ) = γ := by
  ext x; cases x with
  | neg α => simp
  | cartan i =>
    simp only [embedNegExponents_cartan]
    exact (Finsupp.notMem_support_iff.mp fun hm ↦ not_isNegPBWIndex_cartan i (hγ _ hm)).symm
  | pos α =>
    simp only [embedNegExponents_pos]
    exact (Finsupp.notMem_support_iff.mp fun hm ↦ not_isNegPBWIndex_pos α (hγ _ hm)).symm

/-- `embedNegExponents` reflects and preserves strict `degRevLex` comparison. -/
theorem embedNegExponents_degRevLex_lt_iff [Finite PosRoot] [DecidableEq PosRoot]
    (lo : LinearOrder PosRoot) {t s : PosRoot →₀ ℕ} :
    let _ : LinearOrder PosRoot := dualPosRootLinearOrder lo
    let _ : WellFoundedGT PosRoot := Finite.to_wellFoundedGT
    let _ : LinearOrder (TriangularPBWIndex PosRoot n) := triangularPBWLinearOrder lo
    let _ : WellFoundedGT (TriangularPBWIndex PosRoot n) := Finite.to_wellFoundedGT
    ((embedNegExponents t : TriangularPBWIndex PosRoot n →₀ ℕ)
        ≺[TauCeti.MonomialOrder.degRevLex] embedNegExponents s) ↔
      (t ≺[TauCeti.MonomialOrder.degRevLex] s) := by
  intro _ _ _ _
  rw [TauCeti.MonomialOrder.degRevLex_lt_iff, TauCeti.DegRevLex.lt_iff_exists,
    TauCeti.MonomialOrder.degRevLex_lt_iff, TauCeti.DegRevLex.lt_iff_exists]
  simp only [TauCeti.ofDegRevLex_toDegRevLex, degree_embedNegExponents]
  refine ⟨fun h ↦ h.elim Or.inl fun ⟨hdeg, x, hmax, hlt⟩ ↦ Or.inr ?_,
    fun h ↦ h.elim Or.inl fun ⟨hdeg, β₀, hmax, hlt⟩ ↦ Or.inr ⟨hdeg, .neg β₀, ?_, ?_⟩⟩
  · cases x with
    | neg β₀ =>
      exact ⟨hdeg, β₀, fun β hβ ↦ by simpa using hmax (.neg β) hβ, by simpa using hlt⟩
    | cartan i => simp at hlt
    | pos α => simp at hlt
  · intro x hx
    cases x with
    | neg β => simpa using hmax β hx
    | cartan _ => simp
    | pos _ => simp
  · simpa using hlt

/-- When two `PosRoot →₀ ℕ` multi-exponents have equal degree and `t` exceeds `s` at the
`lo`-minimal root `β₀` where they differ, `t` is strictly smaller than `s` under `degRevLex` on
`dualPosRootLinearOrder lo` (and likewise after `embedNegExponents`). -/
theorem degRevLex_lt_of_min_goodOrder_diff [Finite PosRoot] [DecidableEq PosRoot]
    (lo : LinearOrder PosRoot) {t s : PosRoot →₀ ℕ}
    (hdeg : t.degree = s.degree) {β₀ : PosRoot}
    (hmin : ∀ β : PosRoot, lo.lt β β₀ → t β = s β)
    (hlt : s β₀ < t β₀) :
    let _ : LinearOrder PosRoot := dualPosRootLinearOrder lo
    let _ : WellFoundedGT PosRoot := Finite.to_wellFoundedGT
    let _ : LinearOrder (TriangularPBWIndex PosRoot n) := triangularPBWLinearOrder lo
    let _ : WellFoundedGT (TriangularPBWIndex PosRoot n) := Finite.to_wellFoundedGT
    (t ≺[TauCeti.MonomialOrder.degRevLex] s) ∧
      ((embedNegExponents t : TriangularPBWIndex PosRoot n →₀ ℕ)
        ≺[TauCeti.MonomialOrder.degRevLex] embedNegExponents s) := by
  intro _ _ _ _
  have h1 : t ≺[TauCeti.MonomialOrder.degRevLex] s := by
    rw [TauCeti.MonomialOrder.degRevLex_lt_iff, TauCeti.DegRevLex.lt_iff_exists]
    exact Or.inr ⟨hdeg, β₀, fun β hβ ↦ hmin β hβ, hlt⟩
  exact ⟨h1, (embedNegExponents_degRevLex_lt_iff lo).mpr h1⟩

end TriangularIndex

/-! ### Part 2: Adapted Triangular Basis & Fundamental Weights -/

/-- Explicit root-vector and simple-root parameterization of a finite-dimensional Killing Lie
algebra `L` with splitting Cartan subalgebra `H` and base `b`. -/
structure TriangularLieData (K : Type*) (L : Type*) [Field K] [CharZero K]
    [LieRing L] [LieAlgebra K L] [IsKilling K L] [FiniteDimensional K L]
    (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [IsTriangularizable K H L]
    (b : (IsKilling.rootSystem H).Base) (PosRoot : Type*) [Fintype PosRoot] [DecidableEq PosRoot]
    (n : ℕ) where
  /-- Bijection from `PosRoot` to the positive Killing roots. -/
  posRootEquiv : PosRoot ≃ posRoots (IsKilling.rootSystem H) b
  /-- Bijection from `Fin n` to the simple-root support `b.support`. -/
  simpleEquiv : Fin n ≃ b.support
  /-- Chosen raising root vector $e_\alpha \in \mathfrak{g}_\alpha$ for each $\alpha \in R^+$. -/
  rootVecE : PosRoot → L
  /-- Chosen lowering root vector $f_\alpha \in \mathfrak{g}_{-\alpha}$ for each $\alpha$. -/
  rootVecF : PosRoot → L
  /-- Each `rootVecE α` lies in the positive root space $\mathfrak{g}_\alpha$. -/
  rootVecE_mem : ∀ α : PosRoot,
    rootVecE α ∈ rootSpace H ((((posRootEquiv α : H.root) : Weight K H L) : H → K))
  /-- Each `rootVecE α` is nonzero. -/
  rootVecE_ne_zero : ∀ α : PosRoot, rootVecE α ≠ 0
  /-- Each `rootVecF α` lies in the negative root space $\mathfrak{g}_{-\alpha}$. -/
  rootVecF_mem : ∀ α : PosRoot,
    rootVecF α ∈ rootSpace H (-(((posRootEquiv α : H.root) : Weight K H L) : H → K))
  /-- Each `rootVecF α` is nonzero. -/
  rootVecF_ne_zero : ∀ α : PosRoot, rootVecF α ≠ 0

namespace TriangularLieData

variable {K : Type*} {L : Type*} [Field K] [CharZero K]
  [LieRing L] [LieAlgebra K L] [IsKilling K L] [FiniteDimensional K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [IsTriangularizable K H L]
  {b : (IsKilling.rootSystem H).Base} {PosRoot : Type*} [Fintype PosRoot] [DecidableEq PosRoot]
  {n : ℕ} (D : TriangularLieData K L H b PosRoot n)

/-- Each `rootVecE α` belongs to `positiveNilradical H b`. -/
theorem rootVecE_mem_positiveNilradical (α : PosRoot) :
    D.rootVecE α ∈ positiveNilradical H b :=
  TauCeti.mem_positiveNilradical_of_mem_rootSpace H b (D.posRootEquiv α).2 (D.rootVecE_mem α)

/-- Each `rootVecE α` belongs to `borelSubalgebra H b`. -/
theorem rootVecE_mem_borelSubalgebra (α : PosRoot) :
    D.rootVecE α ∈ borelSubalgebra H b :=
  TauCeti.positiveNilradical_le_borelSubalgebra H b (D.rootVecE_mem_positiveNilradical α)

/-- Each `rootVecF α` belongs to `negativeNilradical H b`. -/
theorem rootVecF_mem_negativeNilradical (α : PosRoot) :
    D.rootVecF α ∈ negativeNilradical H b :=
  TauCeti.mem_negativeNilradical_of_mem_rootSpace H b
    (TauCeti.neg_mem_negRoots_of_mem_posRoots b (D.posRootEquiv α).2) (D.rootVecF_mem α)

/-- The $i$-th simple coroot $h_{\alpha_i} \in H$. -/
noncomputable def simpleCoroot (i : Fin n) : H :=
  (IsKilling.rootSystem H).coroot (D.simpleEquiv i : H.root)

theorem simpleCoroot_def (i : Fin n) :
    D.simpleCoroot i = (IsKilling.rootSystem H).coroot (D.simpleEquiv i : H.root) := by
  simp [simpleCoroot]

/-- Basis of `H` consisting of the simple coroots `simpleCoroot i` (`i : Fin n`). -/
noncomputable def cartanBasis : Basis (Fin n) K H :=
  b.toCoweightBasis.reindex D.simpleEquiv.symm

@[simp] theorem cartanBasis_apply (i : Fin n) :
    D.cartanBasis i = D.simpleCoroot i := by
  simp [cartanBasis, simpleCoroot]

/-- Basis of `negativeNilradical H b` given by `rootVecF`. -/
noncomputable def negBasis : Basis PosRoot K (negativeNilradical H b) := by
  refine Basis.mk (v := fun α ↦ ⟨D.rootVecF α, D.rootVecF_mem_negativeNilradical α⟩) ?_ ?_
  · refine LinearIndependent.of_comp (negativeNilradical H b).toSubmodule.subtype ?_
    have hind : iSupIndep fun α : PosRoot ↦
        (rootSpace H (-(((D.posRootEquiv α : H.root) : Weight K H L) : H → K)) :
          Submodule K L) := by
      refine (LieSubmodule.iSupIndep_toSubmodule.mpr (iSupIndep_genWeightSpace K H L)).comp
        (f := fun α : PosRoot ↦ -(((D.posRootEquiv α : H.root) : Weight K H L) : H → K))
        fun α₁ α₂ h ↦ D.posRootEquiv.injective <| Subtype.ext <| Subtype.ext <|
          Weight.ext fun x ↦ by simpa using congrFun h x
    exact hind.linearIndependent _ D.rootVecF_mem D.rootVecF_ne_zero
  · rintro ⟨x, hx⟩ -
    have hx' := hx
    rw [TauCeti.mem_negativeNilradical, TauCeti.rootSpaceSpan_eq_iSup,
      ← LieSubmodule.mem_toSubmodule, LieSubmodule.iSup_toSubmodule] at hx'
    have hle : (⨆ γ : TauCeti.negRoots (IsKilling.rootSystem H) b,
        (rootSpace H ((γ : H.root) : H → K)).toSubmodule) ≤
        (Submodule.span K (Set.range fun α : PosRoot ↦
          (⟨D.rootVecF α, D.rootVecF_mem_negativeNilradical α⟩ : negativeNilradical H b))).map
          (negativeNilradical H b).toSubmodule.subtype := by
      rw [Submodule.map_span, ← Set.range_comp]
      refine iSup_le fun γ ↦ ?_
      have hpos := TauCeti.neg_mem_posRoots_of_mem_negRoots b γ.2
      let α := D.posRootEquiv.symm ⟨-(γ : H.root), hpos⟩
      have hα_eq : (D.posRootEquiv α : H.root) = -(γ : H.root) :=
        congrArg Subtype.val (D.posRootEquiv.apply_symm_apply _)
      let w : Weight K H L := -((D.posRootEquiv α : H.root) : Weight K H L)
      have hw_nz : w.IsNonZero := (H.isNonZero_coe_root (D.posRootEquiv α : H.root)).neg
      have hcoe : (w : H → K) = ((γ : H.root) : H → K) := by
        change -(((D.posRootEquiv α : H.root) : Weight K H L) : H → K) = ((γ : H.root) : H → K)
        rw [hα_eq]; ext y; simp [IsKilling.val_neg_root]
      rw [← hcoe,
        IsKilling.toSubmodule_rootSpace_eq_span w hw_nz (D.rootVecF α)
          (D.rootVecF_ne_zero α) (D.rootVecF_mem α),
        Submodule.span_singleton_le_iff_mem]
      exact Submodule.subset_span ⟨α, rfl⟩
    obtain ⟨y, hy, hyx⟩ := hle hx'
    exact (Subtype.ext hyx : y = ⟨x, hx⟩) ▸ hy

@[simp] theorem coe_negBasis_apply (α : PosRoot) :
    (D.negBasis α : L) = D.rootVecF α := by
  rw [negBasis, Basis.mk_apply]

/-- Basis of `positiveNilradical H b` given by `rootVecE`. -/
noncomputable def posBasis : Basis PosRoot K (positiveNilradical H b) := by
  refine Basis.mk (v := fun α ↦ ⟨D.rootVecE α, D.rootVecE_mem_positiveNilradical α⟩) ?_ ?_
  · refine LinearIndependent.of_comp (positiveNilradical H b).toSubmodule.subtype ?_
    have hind : iSupIndep fun α : PosRoot ↦
        (rootSpace H ((((D.posRootEquiv α : H.root) : Weight K H L) : H → K)) :
          Submodule K L) := by
      refine (LieSubmodule.iSupIndep_toSubmodule.mpr (iSupIndep_genWeightSpace K H L)).comp
        (f := fun α : PosRoot ↦ (((D.posRootEquiv α : H.root) : Weight K H L) : H → K))
        fun α₁ α₂ h ↦ D.posRootEquiv.injective <| Subtype.ext <| Subtype.ext <|
          Weight.ext fun x ↦ congrFun h x
    exact hind.linearIndependent _ D.rootVecE_mem D.rootVecE_ne_zero
  · rintro ⟨x, hx⟩ -
    have hx' := hx
    rw [TauCeti.mem_positiveNilradical, TauCeti.rootSpaceSpan_eq_iSup,
      ← LieSubmodule.mem_toSubmodule, LieSubmodule.iSup_toSubmodule] at hx'
    have hle : (⨆ γ : posRoots (IsKilling.rootSystem H) b,
        (rootSpace H ((γ : H.root) : H → K)).toSubmodule) ≤
        (Submodule.span K (Set.range fun α : PosRoot ↦
          (⟨D.rootVecE α, D.rootVecE_mem_positiveNilradical α⟩ : positiveNilradical H b))).map
          (positiveNilradical H b).toSubmodule.subtype := by
      rw [Submodule.map_span, ← Set.range_comp]
      refine iSup_le fun γ ↦ ?_
      let α := D.posRootEquiv.symm γ
      have hα_eq : (D.posRootEquiv α : H.root) = (γ : H.root) :=
        congrArg Subtype.val (D.posRootEquiv.apply_symm_apply γ)
      let w : Weight K H L := ((D.posRootEquiv α : H.root) : Weight K H L)
      have hw_nz : w.IsNonZero := H.isNonZero_coe_root (D.posRootEquiv α : H.root)
      have hcoe : (w : H → K) = ((γ : H.root) : H → K) := by
        change (((D.posRootEquiv α : H.root) : Weight K H L) : H → K) = ((γ : H.root) : H → K)
        rw [hα_eq]; ext y; simp
      rw [← hcoe,
        IsKilling.toSubmodule_rootSpace_eq_span w hw_nz (D.rootVecE α)
          (D.rootVecE_ne_zero α) (D.rootVecE_mem α),
        Submodule.span_singleton_le_iff_mem]
      exact Submodule.subset_span ⟨α, rfl⟩
    obtain ⟨y, hy, hyx⟩ := hle hx'
    exact (Subtype.ext hyx : y = ⟨x, hx⟩) ▸ hy

@[simp] theorem coe_posBasis_apply (α : PosRoot) :
    (D.posBasis α : L) = D.rootVecE α := by
  rw [posBasis, Basis.mk_apply]

private noncomputable def triangularVec : TriangularPBWIndex PosRoot n → L
  | .neg α => D.rootVecF α
  | .cartan i => (D.simpleCoroot i : L)
  | .pos α => D.rootVecE α

/-- Adapted triangular `K`-basis of `L` indexed by `TriangularPBWIndex PosRoot n`. -/
noncomputable def triangularBasis : Basis (TriangularPBWIndex PosRoot n) K L := by
  refine Basis.mk (v := D.triangularVec) ?_ ?_
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsplit : ∑ x : TriangularPBWIndex PosRoot n, g x • D.triangularVec x =
        (∑ α : PosRoot, g (.neg α) • D.rootVecF α) +
        ((∑ i : Fin n, g (.cartan i) • (D.simpleCoroot i : L)) +
          ∑ α : PosRoot, g (.pos α) • D.rootVecE α) := by
      rw [← TriangularPBWIndex.equivSum.symm.sum_comp, Fintype.sum_sum_type,
        Fintype.sum_sum_type]
      rfl
    rw [hsplit] at hg
    set zNeg : L := ∑ α : PosRoot, g (.neg α) • D.rootVecF α
    set zCartan : L := ∑ i : Fin n, g (.cartan i) • (D.simpleCoroot i : L)
    set zPos : L := ∑ α : PosRoot, g (.pos α) • D.rootVecE α
    have hzNeg_mem : zNeg ∈ negativeNilradical H b :=
      Submodule.sum_mem _ fun α _ ↦ Submodule.smul_mem _ _ (D.rootVecF_mem_negativeNilradical α)
    have hzCartan_mem : zCartan ∈ H :=
      Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (D.simpleCoroot i).2
    have hzPos_mem : zPos ∈ positiveNilradical H b :=
      Submodule.sum_mem _ fun α _ ↦ Submodule.smul_mem _ _ (D.rootVecE_mem_positiveNilradical α)
    have hzBorel_mem : zCartan + zPos ∈ borelSubalgebra H b :=
      Submodule.add_mem _ (TauCeti.le_borelSubalgebra H b hzCartan_mem)
        (TauCeti.positiveNilradical_le_borelSubalgebra H b hzPos_mem)
    have hzNeg0 : zNeg = 0 := Submodule.disjoint_def.mp
      (TauCeti.isCompl_negativeNilradical_borelSubalgebra H b).disjoint zNeg hzNeg_mem
      (eq_neg_of_add_eq_zero_left hg ▸ Submodule.neg_mem _ hzBorel_mem)
    have hzBorel0 : zCartan + zPos = 0 := by simpa [hzNeg0] using hg
    have hzCartan0 : zCartan = 0 := Submodule.disjoint_def.mp
      (TauCeti.disjoint_cartan_positiveNilradical H b) zCartan hzCartan_mem
      (eq_neg_of_add_eq_zero_left hzBorel0 ▸ Submodule.neg_mem _ hzPos_mem)
    have hzPos0 : zPos = 0 := by simpa [hzCartan0] using hzBorel0
    intro x
    cases x with
    | neg α =>
      refine Fintype.linearIndependent_iff.mp D.negBasis.linearIndependent (fun β ↦ g (.neg β))
        (Subtype.ext ?_) α
      simpa [zNeg] using hzNeg0
    | cartan i =>
      refine Fintype.linearIndependent_iff.mp D.cartanBasis.linearIndependent
        (fun j ↦ g (.cartan j)) (Subtype.ext ?_) i
      simpa [zCartan] using hzCartan0
    | pos α =>
      refine Fintype.linearIndependent_iff.mp D.posBasis.linearIndependent (fun β ↦ g (.pos β))
        (Subtype.ext ?_) α
      simpa [zPos] using hzPos0
  · rw [← (TauCeti.isCompl_negativeNilradical_borelSubalgebra H b).sup_eq_top,
      TauCeti.borelSubalgebra_toSubmodule H b]
    refine sup_le ?_ (sup_le ?_ ?_)
    · intro y hy
      have hy_eq := congrArg (negativeNilradical H b).toSubmodule.subtype
        (D.negBasis.sum_repr ⟨y, hy⟩).symm
      simp only [map_sum, map_smul, Submodule.coe_subtype, coe_negBasis_apply] at hy_eq
      rw [hy_eq]
      exact Submodule.sum_mem _ fun α _ ↦
        Submodule.smul_mem _ _
          (Submodule.subset_span (Set.mem_range_self (TriangularPBWIndex.neg α)))
    · intro y hy
      have hy_eq := congrArg H.toSubmodule.subtype (D.cartanBasis.sum_repr ⟨y, hy⟩).symm
      simp only [map_sum, map_smul, Submodule.coe_subtype, cartanBasis_apply] at hy_eq
      rw [hy_eq]
      exact Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _
          (Submodule.subset_span (Set.mem_range_self (TriangularPBWIndex.cartan i)))
    · intro y hy
      have hy_eq := congrArg (positiveNilradical H b).toSubmodule.subtype
        (D.posBasis.sum_repr ⟨y, hy⟩).symm
      simp only [map_sum, map_smul, Submodule.coe_subtype, coe_posBasis_apply] at hy_eq
      rw [hy_eq]
      exact Submodule.sum_mem _ fun α _ ↦
        Submodule.smul_mem _ _
          (Submodule.subset_span (Set.mem_range_self (TriangularPBWIndex.pos α)))

@[simp] theorem triangularBasis_neg (α : PosRoot) :
    D.triangularBasis (.neg α) = D.rootVecF α := by
  rw [triangularBasis, Basis.mk_apply, triangularVec]

@[simp] theorem triangularBasis_cartan (i : Fin n) :
    D.triangularBasis (.cartan i) = (D.simpleCoroot i : L) := by
  rw [triangularBasis, Basis.mk_apply, triangularVec]

@[simp] theorem triangularBasis_pos (α : PosRoot) :
    D.triangularBasis (.pos α) = D.rootVecE α := by
  rw [triangularBasis, Basis.mk_apply, triangularVec]

theorem triangularBasis_mem_neg {x : TriangularPBWIndex PosRoot n} (hx : IsNegPBWIndex x) :
    D.triangularBasis x ∈ negativeNilradical H b := by
  cases x with
  | neg α => simp [D.rootVecF_mem_negativeNilradical α]
  | cartan i => exact absurd hx (not_isNegPBWIndex_cartan i)
  | pos α => exact absurd hx (not_isNegPBWIndex_pos α)

theorem triangularBasis_mem_borel {x : TriangularPBWIndex PosRoot n} (hx : ¬ IsNegPBWIndex x) :
    D.triangularBasis x ∈ borelSubalgebra H b := by
  cases x with
  | neg α => exact absurd (isNegPBWIndex_neg α) hx
  | cartan i => simp [TauCeti.le_borelSubalgebra H b (D.simpleCoroot i).2]
  | pos α => simp [D.rootVecE_mem_borelSubalgebra α]

/-- The $k$-th fundamental weight $\omega_k \in \mathrm{Dual}\, K\, H$ dual to the simple coroot
basis `D.cartanBasis`. -/
noncomputable def fundWeight (k : Fin n) : Dual K H :=
  D.cartanBasis.coord k

@[simp] theorem fundWeight_apply_simpleCoroot (k j : Fin n) :
    D.fundWeight k (D.simpleCoroot j) = if j = k then 1 else 0 := by
  rw [fundWeight, ← D.cartanBasis_apply j, Basis.coord_apply, Basis.repr_self,
    Finsupp.single_apply, eq_comm]

/-- Every fundamental weight `D.fundWeight k` is dominant integral with respect to `b`. -/
theorem isDominantIntegral_fundWeight (k : Fin n) :
    IsDominantIntegral b (D.fundWeight k) := by
  rw [TauCeti.isDominantIntegral_iff]
  intro γ hγ
  let j := D.simpleEquiv.symm ⟨γ, hγ⟩
  have hj : (D.simpleEquiv j : H.root) = γ :=
    congrArg Subtype.val (D.simpleEquiv.apply_symm_apply ⟨γ, hγ⟩)
  rw [← hj, show (IsKilling.rootSystem H).coroot (D.simpleEquiv j : H.root) =
      D.simpleCoroot j from rfl, D.fundWeight_apply_simpleCoroot]
  split_ifs
  · exact ⟨1, Nat.cast_one.symm⟩
  · exact ⟨0, Nat.cast_zero.symm⟩

/-- Every `ℕ`-linear combination $\sum_k m_k \omega_k$ is dominant integral. -/
theorem isDominantIntegral_sum_fundWeight (m : Fin n → ℕ) :
    IsDominantIntegral b (∑ k : Fin n, (m k : K) • D.fundWeight k) :=
  isDominantIntegral_sum_natCast_smul Finset.univ b D.fundWeight
    (fun k _ ↦ D.isDominantIntegral_fundWeight k) m

/-- Pairing $\sum_k m_k \omega_k$ against the $j$-th simple coroot recovers $m_j$. -/
@[simp] theorem sum_fundWeight_apply_simpleCoroot (m : Fin n → ℕ) (j : Fin n) :
    (∑ k : Fin n, (m k : K) • D.fundWeight k) (D.simpleCoroot j) = (m j : K) := by
  simp [LinearMap.sum_apply, D.fundWeight_apply_simpleCoroot]

/-- A weight `lam : Dual K H` is dominant integral with respect to `b` if and only if
`lam = ∑ k, (m k : K) • D.fundWeight k` for a (unique) tuple `m : Fin n → ℕ`. -/
theorem isDominantIntegral_iff_exists_sum_fundWeight (lam : Dual K H) :
    IsDominantIntegral b lam ↔ ∃ m : Fin n → ℕ, lam = ∑ k : Fin n, (m k : K) • D.fundWeight k := by
  refine ⟨fun hlam ↦ ?_, fun ⟨m, hm⟩ ↦ hm ▸ D.isDominantIntegral_sum_fundWeight m⟩
  have hall : ∀ k : Fin n, ∃ c : ℕ, lam (D.simpleCoroot k) = (c : K) := fun k ↦
    TauCeti.isDominantIntegral_iff.mp hlam (D.simpleEquiv k).1 (D.simpleEquiv k).2
  choose m hm using hall
  refine ⟨m, D.cartanBasis.ext fun j ↦ ?_⟩
  rw [D.cartanBasis_apply, hm j, D.sum_fundWeight_apply_simpleCoroot]

end TriangularLieData

/-! ### Part 3: Highest-Weight Representation Evaluation & $I^a(\lambda)$ Linear Independence -/

section FundamentalLinearIndependence

variable {K : Type*} {L : Type*} [Field K] [CharZero K]
  [LieRing L] [LieAlgebra K L] [IsKilling K L] [FiniteDimensional K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [IsTriangularizable K H L]

/-- Deduces linear independence of a finite exponent set `S` modulo `pbwDegenerateIdeal b bNeg lam`
from spanning modulo `pbwDegenerateIdeal b bNeg lam` together with linear independence of the
corresponding PBW monomial vectors `evalNeg b lam (bNeg.pbwBasis s)` in `V(lam)`. -/
theorem eq_zero_pbwDegenerate_of_linearIndependent_evalNeg
    (b : (IsKilling.rootSystem H).Base)
    {ιNeg : Type*} [LinearOrder ιNeg] (bNeg : Basis ιNeg K (negativeNilradical H b))
    (lam : Dual K H) {S : Set (ιNeg →₀ ℕ)}
    (hSpan : ∀ m : ιNeg →₀ ℕ, ∃ q : MvPolynomial ιNeg K,
      (∀ α ∈ q.support, α ∈ S) ∧ monomial m 1 - q ∈ pbwDegenerateIdeal b bNeg lam)
    (hLI_V : LinearIndependent K (fun s : S ↦ evalNeg b lam (bNeg.pbwBasis s.1)))
    {p : MvPolynomial ιNeg K} (hp : p ∈ pbwDegenerateIdeal b bNeg lam)
    (hp_supp : ∀ α ∈ p.support, α ∈ S) : p = 0 := by
  classical
  by_contra hp0
  obtain ⟨s₀, hs₀_supp⟩ := MvPolynomial.support_nonempty.mpr hp0
  have hs₀_S : s₀ ∈ S := hp_supp s₀ hs₀_supp
  have hc₀ : p.coeff s₀ ≠ 0 := MvPolynomial.mem_support_iff.mp hs₀_supp
  let T : Set (ιNeg →₀ ℕ) := S \ {s₀}
  let r : MvPolynomial ιNeg K := p - p.coeff s₀ • monomial s₀ 1
  have hr_supp : ∀ α ∈ r.support, α ∈ T := fun α hα ↦ by
    have hne : α ≠ s₀ := by
      intro heq; subst heq
      apply MvPolynomial.mem_support_iff.mp hα
      simp [r, MvPolynomial.coeff_monomial]
    have hαp : α ∈ p.support := by
      rw [MvPolynomial.mem_support_iff] at hα ⊢
      intro hpα; apply hα
      simp [r, hpα, MvPolynomial.coeff_monomial, Ne.symm hne]
    exact ⟨hp_supp α hαp, hne⟩
  let q₀ : MvPolynomial ιNeg K := -((p.coeff s₀)⁻¹ • r)
  have hq₀_supp : ∀ α ∈ q₀.support, α ∈ T := fun α hα ↦ by
    apply hr_supp α
    rw [MvPolynomial.mem_support_iff] at hα ⊢
    intro h0; apply hα; simp [q₀, h0]
  have hq₀_mem : monomial s₀ 1 - q₀ ∈ pbwDegenerateIdeal b bNeg lam := by
    have hmul := (pbwDegenerateIdeal b bNeg lam).mul_mem_left (MvPolynomial.C (p.coeff s₀)⁻¹) hp
    rw [MvPolynomial.C_mul'] at hmul
    convert hmul using 1
    dsimp only [q₀, r]
    rw [smul_sub, smul_smul, inv_mul_cancel₀ hc₀, one_smul]
    abel
  have hSpanT : ∀ m : ιNeg →₀ ℕ, ∃ q' : MvPolynomial ιNeg K,
      (∀ α ∈ q'.support, α ∈ T) ∧ monomial m 1 - q' ∈ pbwDegenerateIdeal b bNeg lam := fun m ↦ by
    obtain ⟨q, hq_supp, hq_mem⟩ := hSpan m
    let q' : MvPolynomial ιNeg K := q - q.coeff s₀ • (monomial s₀ 1 - q₀)
    refine ⟨q', fun α hα ↦ ?_, ?_⟩
    · have hne : α ≠ s₀ := by
        intro heq; subst heq
        apply MvPolynomial.mem_support_iff.mp hα
        have h0 : q₀.coeff α = 0 := by_contra fun hne' ↦
          (hq₀_supp α (MvPolynomial.mem_support_iff.mpr hne')).2 rfl
        simp [q', MvPolynomial.coeff_monomial, h0]
      by_cases hαq : α ∈ q.support
      · exact ⟨hq_supp α hαq, hne⟩
      · have hαq₀ : α ∈ q₀.support := by
          rw [MvPolynomial.mem_support_iff] at hα ⊢
          intro h0; apply hα
          simp [q', MvPolynomial.notMem_support_iff.mp hαq, MvPolynomial.coeff_monomial,
            Ne.symm hne, h0]
        exact hq₀_supp α hαq₀
    · rw [show monomial m (1 : K) - q' =
          (monomial m 1 - q) + q.coeff s₀ • (monomial s₀ 1 - q₀) by dsimp [q']; abel]
      refine Ideal.add_mem _ hq_mem ?_
      rw [← MvPolynomial.C_mul']
      exact (pbwDegenerateIdeal b bNeg lam).mul_mem_left _ hq₀_mem
  have hTop : ⊤ ≤ Submodule.span K (Set.range fun t : T ↦ evalNeg b lam (bNeg.pbwBasis t.1)) :=
    span_irreducibleQuotient_of_pbwDegenerate b bNeg lam T hSpanT bNeg.pbwBasis (by simp)
  have hmem : evalNeg b lam (bNeg.pbwBasis s₀) ∈
      Submodule.span K (Set.range fun t : T ↦ evalNeg b lam (bNeg.pbwBasis t.1)) :=
    hTop Submodule.mem_top
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at hmem
  obtain ⟨c, hc⟩ := hmem
  let g : S →₀ K :=
    Finsupp.single ⟨s₀, hs₀_S⟩ (-1) +
      c.embDomain ⟨fun t : T ↦ (⟨t.1, t.2.1⟩ : S), fun t₁ t₂ h ↦ by
        injection h with h'; exact Subtype.ext h'⟩
  have hg_sum : (Finsupp.linearCombination K
      (fun s : S ↦ evalNeg b lam (bNeg.pbwBasis s.1))) g = 0 := by
    rw [map_add, Finsupp.linearCombination_single, neg_one_smul,
      Finsupp.linearCombination_embDomain, Finsupp.linearCombination_apply]
    change -evalNeg b lam (bNeg.pbwBasis s₀) +
      c.sum (fun t r ↦ r • evalNeg b lam (bNeg.pbwBasis t.1)) = 0
    rw [hc, neg_add_cancel]
  have hg0 : g = 0 := linearIndependent_iff.mp hLI_V g hg_sum
  have hg_s₀ : g ⟨s₀, hs₀_S⟩ = -1 := by
    simp only [g, Finsupp.add_apply, Finsupp.single_eq_same]
    rw [Finsupp.embDomain_of_notMem_range _ _ _
      (by rintro ⟨⟨_, ht⟩, h⟩; injection h with h'; exact ht.2 h'), add_zero]
  rw [hg0, Finsupp.zero_apply] at hg_s₀
  exact neg_ne_zero.mpr one_ne_zero hg_s₀.symm

/-- Transfers linear independence of PBW monomial actions on any finite-dimensional `L`-module `W`
at a highest weight vector `w` of weight `lam` to `evalNeg b lam` on `irreducibleQuotient b lam`. -/
theorem linearIndependent_evalNeg_of_highestWeightVector
    {W : Type*} [AddCommGroup W] [Module K W] [LieRingModule L W] [LieModule K L W]
    [FiniteDimensional K W] (b : (IsKilling.rootSystem H).Base) {lam : Dual K H} {w : W}
    (hw : TauCeti.IsHighestWeightVector b lam w)
    {ι : Type*} (u : ι → _root_.UniversalEnvelopingAlgebra K (negativeNilradical H b))
    (hLI : LinearIndependent K (fun i : ι ↦
      representation K L W
        (TauCeti.UniversalEnvelopingAlgebra.map K (negativeNilradical H b).incl (u i)) w)) :
    LinearIndependent K (fun i : ι ↦ evalNeg b lam (u i)) := by
  obtain ⟨φ, _, hφw⟩ := exists_injective_lieModuleHom_of_isHighestWeightVector b hw
  have hcomp : (fun i : ι ↦
      representation K L W
        (TauCeti.UniversalEnvelopingAlgebra.map K (negativeNilradical H b).incl (u i)) w) =
      φ.toLinearMap ∘ (fun i : ι ↦ evalNeg b lam (u i)) := by
    ext i
    simp only [Function.comp_apply, LieModuleHom.coe_toLinearMap, evalNeg_apply,
      map_representation, hφw]
  exact LinearIndependent.of_comp φ.toLinearMap (hcomp ▸ hLI)

end FundamentalLinearIndependence

end Papers.arxiv_2401_01634
