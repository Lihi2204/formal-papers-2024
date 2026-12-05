module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pietro Sabelli, "A topological reading of
   inductive and coinductive definitions in Dependent Type Theory", arXiv:2404.03494,
   https://arxiv.org/abs/2404.03494. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Logic.Constructive.SetoidWType.DependentWType
public import Papers.arxiv_2404_03494.FormalTopology

/-!
# Dependent W-Types, M-Types, Polynomial Functors, and Mutual Encodability in MLTT

This module formalizes Section 4 of Pietro Sabelli, *A topological reading of
inductive and coinductive definitions in Dependent Type Theory* (`arXiv:2404.03494`), linking
inductive and coinductive predicates and topological covers/positivity relations with W-types,
Petersson–Synek dependent W-types (`DWType`), dependent M-types (`DM`), and dependent polynomial
and copolynomial endofunctors.

## Main declarations

- `Papers.arxiv_2404_03494.IndexedContainer`, `Papers.arxiv_2404_03494.IndexedContainer.DW`:
  indexed containers `(A, I, Br, ar)` and their dependent W-types via
  `PaperLib.Logic.SetoidWType.DependentWType.DWType`.
- `Papers.arxiv_2404_03494.IndexedContainer.dwEquivSigmaLegalW`,
  `Papers.arxiv_2404_03494.pIndEquivDW`,
  `Papers.arxiv_2404_03494.wTypeEquivPIndCovEmpty`: mutual encodability in Martin-Löf type
  theory of W-types, dependent W-types, proof-relevant inductive predicates, and proof-relevant
  inductive basic covers (`Theorem 2`).
- `Papers.arxiv_2404_03494.PRuleSet.derFunctor`,
  `Papers.arxiv_2404_03494.PRuleSet.derCovFunctor`,
  `Papers.arxiv_2404_03494.IndexedContainer.derFunctor`,
  `Papers.arxiv_2404_03494.indexedContainer_slice_derFunctor_equiv`: dependent polynomial
  endofunctors and their slice-category decomposition `\Sigma_i \circ \Pi_{br} \circ ar^*`.
- `Papers.arxiv_2404_03494.derFunctorEquivIndexed`,
  `Papers.arxiv_2404_03494.indexedDerFunctorEquivRuleSet`: equivalence between rule-set and
  indexed-container polynomial functors (`Lemma 3`).
- `Papers.arxiv_2404_03494.PRuleSet.confFunctor`,
  `Papers.arxiv_2404_03494.PRuleSet.confPosFunctor`,
  `Papers.arxiv_2404_03494.IndexedContainer.confFunctor`,
  `Papers.arxiv_2404_03494.indexedContainer_slice_confFunctor_equiv`,
  `Papers.arxiv_2404_03494.confFunctorEquivIndexed`,
  `Papers.arxiv_2404_03494.indexedConfFunctorEquivRuleSet`: dependent copolynomial endofunctors,
  slice-category decomposition `\Pi_i \circ \Sigma_{br} \circ ar^*`, and `Lemma 4`.
- `Papers.arxiv_2404_03494.PRuleSet.confAsIndexedContainer`,
  `Papers.arxiv_2404_03494.confFunctorEquivDerFunctor`: isomorphism `\mathsf{Conf}_{I,C} \cong
  \mathsf{Der}_{Br,ar}` (`Proposition 2`).
- `Papers.arxiv_2404_03494.IndexedContainer.DM`,
  `Papers.arxiv_2404_03494.dependentM_encodes_pCoInd`: dependent M-types constructed via
  `PFunctor.M` and encoding of coinductive predicates and positivity relations (`Corollary 1`).

## Source correspondence

- `main.tex` (Section 4):
  - Section 4.1 (`Theorem 2`): `IndexedContainer.dwEquivSigmaLegalW`,
    `pIndEquivDW`, `pIndCovEquivPIndWithReflexivity`, `wTypeEquivPIndCovEmpty`.
  - Slice-category decomposition & `Lemma 3`:
    `indexedContainer_slice_derFunctor_equiv`, `derFunctorEquivIndexed`,
    `indexedDerFunctorEquivRuleSet`.
  - Section 4.2 (`Lemma 4`; `Proposition 2`; `Corollary 1`):
    `indexedContainer_slice_confFunctor_equiv`, `confFunctorEquivIndexed`,
    `indexedConfFunctorEquivRuleSet`, `confFunctorEquivDerFunctor`, `IndexedContainer.DM`,
    `dependentM_encodes_pCoInd`.

## Formalization Notes

None. (In the display rule `\textsf{I-}\ltimes` for `\mathbf{MLTT_0}` on line 938 of `main.tex`,
the premise `q_2(x,y,w)` refers to the coalgebra carrier family `M(z)` rather than
`x \ltimes_{I,C} V`; `PCoIndPos.coind` uses `M u` accordingly.)
-/

@[expose] public section

universe u v w z z'

namespace Papers.arxiv_2404_03494

open PaperLib (DWType)

/-- An indexed container `(A, I, Br, ar)` over a sort type `A`, consisting of branching-choice
indices `I : A → Type v`, arities `Br : ∀ x : A, I x → Type w`, and child sort assignments
`ar : ∀ x : A, ∀ y : I x, Br x y → A`. -/
@[ext]
structure IndexedContainer (A : Type u) where
  /-- Indexing family `I(x)` of branching options at node label `x : A`. -/
  I : A → Type v
  /-- Branching arity type `Br(x, y)` for `x : A` and `y : I(x)`. -/
  Br : ∀ x : A, I x → Type w
  /-- Root sort `ar(x, y, z) : A` of the `z`-th subtree for `z : Br(x, y)`. -/
  ar : ∀ x : A, ∀ y : I x, Br x y → A

/-- The dependent W-type `DW_{Br,ar}` associated to an indexed container `K`, reusing
`PaperLib.Logic.SetoidWType.DependentWType.DWType`. -/
abbrev IndexedContainer.DW {A : Type u} (K : IndexedContainer.{u, v, w} A) :
    A → Type (max u v w) :=
  DWType K.I K.Br K.ar

/-- Translation of a proof-relevant rule set `(I, C)` into an indexed container with
`Br(x, y) := Σ z : A, C(x, y, z)` and `ar(x, y, w) := w.1`. -/
def PRuleSet.toIndexedContainer {A : Type u} (R : PRuleSet.{u, v, w} A) :
    IndexedContainer.{u, v, max u w} A where
  I := R.I
  Br x y := Σ u : A, R.C x y u
  ar _ _ p := p.1

/-- Translation of an indexed container `(I, Br, ar)` into a proof-relevant rule set with
`C(x, y, z) := ULift { w : Br(x, y) // ar(x, y, w) = z }`. -/
def IndexedContainer.toPRuleSet {A : Type u} (K : IndexedContainer.{u, v, w} A) :
    PRuleSet.{u, v, max u w} A where
  I := K.I
  C x y u := ULift.{u} {p : K.Br x y // K.ar x y p = u}

/-- Translation of a univariate polynomial functor `P : PFunctor` into a single-sorted
proof-relevant rule set over `PUnit`. -/
def PRuleSet.ofContainer (P : PFunctor.{u, v}) : PRuleSet.{0, u, v} PUnit.{1} where
  I _ := P.A
  C _ y _ := P.B y

section Theorem2MutualEncodability

section WEncodesDW

variable {A : Type u} (K : IndexedContainer.{u, v, w} A)

/-- Untyped W-type `Free := W_{(Σ x : A) I(x), Br(x, y)}` of wellfounded trees used to encode
`K.DW`. -/
abbrev IndexedContainer.FreeW : Type (max u v w) :=
  WType (fun p : Σ x : A, K.I x ↦ K.Br p.1 p.2)

/-- Legality predicate `Legal(a, t)` asserting that a tree `t : K.FreeW` has root sort `a` and
that every subtree respects the arity sort assignment `K.ar`. -/
def IndexedContainer.LegalW : A → K.FreeW → Type (max u w)
  | a, .mk ⟨b, i⟩ f => PLift (a = b) × ∀ p : K.Br b i, LegalW (K.ar b i p) (f p)

/-- Helper embedding `K.DW a → Σ w : K.FreeW, K.LegalW a w`. -/
def IndexedContainer.dwToSigmaLegalW :
    ∀ {a : A}, K.DW a → Σ w : K.FreeW, K.LegalW a w
  | _, .mk a i f =>
    ⟨WType.mk ⟨a, i⟩ (fun p ↦ (dwToSigmaLegalW (f p)).1),
      ⟨⟨rfl⟩, fun p ↦ (dwToSigmaLegalW (f p)).2⟩⟩

/-- Helper extraction `Σ w : K.FreeW, K.LegalW a w → K.DW a`. -/
def IndexedContainer.sigmaLegalWToDW :
    ∀ {a : A} (w : K.FreeW), K.LegalW a w → K.DW a
  | _, .mk ⟨b, i⟩ f, ⟨⟨hab⟩, hsub⟩ =>
    hab ▸ DWType.mk b i (fun p ↦ sigmaLegalWToDW (f p) (hsub p))

/-- Left inverse helper for `IndexedContainer.dwEquivSigmaLegalW`. -/
theorem IndexedContainer.sigmaLegalWToDW_dwToSigmaLegalW :
    ∀ {a : A} (t : K.DW a),
      K.sigmaLegalWToDW (K.dwToSigmaLegalW t).1 (K.dwToSigmaLegalW t).2 = t
  | _, .mk a i f => by
    dsimp only [dwToSigmaLegalW, sigmaLegalWToDW]
    congr 1
    funext p
    exact sigmaLegalWToDW_dwToSigmaLegalW (f p)

/-- Right inverse helper for `IndexedContainer.dwEquivSigmaLegalW`. -/
theorem IndexedContainer.dwToSigmaLegalW_sigmaLegalWToDW :
    ∀ {a : A} (w : K.FreeW) (hw : K.LegalW a w),
      K.dwToSigmaLegalW (K.sigmaLegalWToDW w hw) = ⟨w, hw⟩ := by
  intro a w
  induction w generalizing a with
  | mk s f ih =>
    rcases s with ⟨b, i⟩
    rintro ⟨⟨hab⟩, hsub⟩
    subst hab
    dsimp only [sigmaLegalWToDW, dwToSigmaLegalW]
    let F : (∀ p : K.Br a i, Σ w' : K.FreeW, K.LegalW (K.ar a i p) w') →
        Σ w : K.FreeW, K.LegalW a w :=
      fun q ↦ ⟨WType.mk ⟨a, i⟩ (fun p ↦ (q p).1), ⟨⟨rfl⟩, fun p ↦ (q p).2⟩⟩
    have hs : (fun p ↦ K.dwToSigmaLegalW (K.sigmaLegalWToDW (f p) (hsub p))) =
        fun p ↦ ⟨f p, hsub p⟩ :=
      funext fun p ↦ ih p (hsub p)
    exact congrArg F hs

/-- `Theorem 2` (`\label{allind}`, part 1): `WType` encodes dependent W-types `K.DW` via
`Σ w : K.FreeW, K.LegalW a w`. -/
def IndexedContainer.dwEquivSigmaLegalW (a : A) :
    K.DW a ≃ Σ w : K.FreeW, K.LegalW a w where
  toFun t := K.dwToSigmaLegalW t
  invFun s := K.sigmaLegalWToDW s.1 s.2
  left_inv t := K.sigmaLegalWToDW_dwToSigmaLegalW t
  right_inv s := K.dwToSigmaLegalW_sigmaLegalWToDW s.1 s.2

end WEncodesDW

/-- `Theorem 2` (`\label{allind}`, part 2): dependent W-types encode proof-relevant inductive
predicates `PInd R a`. -/
def pIndEquivDW {A : Type u} (R : PRuleSet.{u, v, w} A) (a : A) :
    PInd R a ≃ R.toIndexedContainer.DW a where
  toFun := PInd.el (fun x _ ↦ R.toIndexedContainer.DW x)
    (fun x y _ ih ↦ DWType.mk x y (fun p ↦ ih p.1 p.2)) a
  invFun := DWType.elim (fun x _ ↦ PInd R x)
    (fun x y _ ih ↦ PInd.ind x y (fun u q ↦ ih ⟨u, q⟩))
  left_inv p := by
    induction p with
    | ind x y _ ih =>
      exact congrArg (PInd.ind x y) (funext fun u ↦ funext fun q ↦ ih u q)
  right_inv t := by
    induction t with
    | mk x y _ ih =>
      exact congrArg (DWType.mk x y) (funext fun p ↦ ih p)

/-- Auxiliary recursion encoding univariate `WType` elements into `PIndCov` (`Theorem 2`). -/
def wTypeToPIndCovEmpty (P : PFunctor.{u, v}) :
    P.W → PIndCov (PRuleSet.ofContainer P) (fun _ ↦ PEmpty.{1}) PUnit.unit
  | ⟨a, f⟩ => PIndCov.tr PUnit.unit a (fun _ b ↦ wTypeToPIndCovEmpty P (f b))

/-- `Theorem 2` (`\label{allind}`, part 4): proof-relevant inductive basic covers over `PUnit`
with empty base encode univariate `WType`s `P.W`. -/
def wTypeEquivPIndCovEmpty (P : PFunctor.{u, v}) :
    P.W ≃ PIndCov (PRuleSet.ofContainer P) (fun _ ↦ PEmpty.{1}) PUnit.unit where
  toFun := wTypeToPIndCovEmpty P
  invFun := PIndCov.el (fun _ _ ↦ P.W)
    (fun _ r ↦ PEmpty.elim r) (fun _ a _ ih ↦ ⟨a, fun b ↦ ih PUnit.unit b⟩) PUnit.unit
  left_inv t := by
    induction t with
    | mk a f ih =>
      exact congrArg (WType.mk a) (funext fun b ↦ ih b)
  right_inv p := by
    generalize hx : PUnit.unit = x at p
    induction p with
    | rf _ r => exact PEmpty.elim r
    | tr u a _ ih =>
      cases u
      exact congrArg (PIndCov.tr PUnit.unit a)
        (funext fun u' ↦ funext fun b ↦ by cases u'; exact ih PUnit.unit b rfl)

end Theorem2MutualEncodability

section DependentPolynomialAndCopolynomialFunctors

variable {A : Type u}

/-- Dependent polynomial endofunctor `Der_{I,C}` associated to a proof-relevant rule set `R`
(line 857). -/
def PRuleSet.derFunctor (R : PRuleSet.{u, v, w} A) (P : A → Type z) (x : A) :
    Type (max u v w z) :=
  Σ y : R.I x, ∀ u : A, R.C x y u → P u

/-- Parameterized dependent polynomial endofunctor `Der_{I,C,V}` associated to `(R, V)`
(line 858). -/
def PRuleSet.derCovFunctor (R : PRuleSet.{u, v, w} A) (V : A → Type z')
    (P : A → Type z) (x : A) : Type (max u v w z z') :=
  V x ⊕ R.derFunctor P x

/-- Dependent polynomial endofunctor `Der_{Br,ar}` associated to an indexed container `K`
(line 859). -/
def IndexedContainer.derFunctor (K : IndexedContainer.{u, v, w} A) (P : A → Type z) (x : A) :
    Type (max v w z) :=
  Σ y : K.I x, ∀ u : K.Br x y, P (K.ar x y u)

/-- Dependent copolynomial endofunctor `Conf_{I,C}` associated to a proof-relevant rule set `R`
(line 946). -/
def PRuleSet.confFunctor (R : PRuleSet.{u, v, w} A) (P : A → Type z) (x : A) :
    Type (max u v w z) :=
  ∀ y : R.I x, Σ u : A, R.C x y u × P u

/-- Parameterized dependent copolynomial endofunctor `Conf_{I,C,V}` associated to `(R, V)`
(line 947). -/
def PRuleSet.confPosFunctor (R : PRuleSet.{u, v, w} A) (V : A → Type z')
    (P : A → Type z) (x : A) : Type (max u v w z z') :=
  V x × R.confFunctor P x

/-- Dependent copolynomial endofunctor `Conf_{Br,ar}` associated to an indexed container `K`
(line 951). -/
def IndexedContainer.confFunctor (K : IndexedContainer.{u, v, w} A) (P : A → Type z) (x : A) :
    Type (max v w z) :=
  ∀ y : K.I x, Σ u : K.Br x y, P (K.ar x y u)

/-- Pullback functor `f^*` along `f : X → Y` on dependent type families `Y → Type z`. -/
def famPullback {X : Type u} {Y : Type v} (f : X → Y) (P : Y → Type z) : X → Type z :=
  fun x ↦ P (f x)

/-- Dependent product functor `\Pi_f` along `f : X → Y` on dependent type families `X → Type z`. -/
def famPi {X : Type u} {Y : Type v} (f : X → Y) (Q : X → Type z) : Y → Type (max u z) :=
  fun y ↦ ∀ x : X, f x = y → Q x

/-- Dependent sum functor `\Sigma_f` along `f : X → Y` on dependent type families `X → Type z`. -/
def famSigma {X : Type u} {Y : Type v} (f : X → Y) (Q : X → Type z) : Y → Type (max u z) :=
  fun y ↦ Σ x : X, PLift (f x = y) × Q x

/-- Categorical slice-category decomposition of `K.derFunctor` as
`\Sigma_i \circ \Pi_{br} \circ ar^*` along `A ←[ar] Br →[br] I →[i] A` (lines 863–871). -/
def indexedContainer_slice_derFunctor_equiv (K : IndexedContainer.{u, v, w} A)
    (P : A → Type z) (a : A) :
    famSigma (fun s : Σ x : A, K.I x ↦ s.1)
      (famPi (fun b : Σ (x : A) (y : K.I x), K.Br x y ↦ (⟨b.1, b.2.1⟩ : Σ x : A, K.I x))
        (famPullback (fun b : Σ (x : A) (y : K.I x), K.Br x y ↦ K.ar b.1 b.2.1 b.2.2) P)) a ≃
      K.derFunctor P a where
  toFun
    | ⟨⟨x, y⟩, ⟨hxa⟩, hpi⟩ =>
      hxa ▸ ⟨y, fun u ↦ hpi ⟨x, y, u⟩ rfl⟩
  invFun
    | ⟨y, h⟩ =>
      ⟨⟨a, y⟩, ⟨rfl⟩, fun ⟨x, y', u⟩ hxy ↦ by
        obtain ⟨rfl, rfl⟩ := Sigma.mk.inj_iff.mp hxy
        exact h u⟩
  left_inv := by
    rintro ⟨⟨x, y⟩, ⟨rfl⟩, hpi⟩
    refine Sigma.ext rfl ?_
    simp only [heq_eq_eq]
    refine Prod.ext rfl ?_
    funext ⟨x', y', u⟩ hxy
    obtain ⟨rfl, rfl⟩ := Sigma.mk.inj_iff.mp hxy
    rfl
  right_inv := by
    rintro ⟨y, h⟩
    rfl

/-- Categorical slice-category decomposition of `K.confFunctor` as
`\Pi_i \circ \Sigma_{br} \circ ar^*` along `A ←[ar] Br →[br] I →[i] A` (lines 960–963). -/
def indexedContainer_slice_confFunctor_equiv (K : IndexedContainer.{u, v, w} A)
    (P : A → Type z) (a : A) :
    famPi (fun s : Σ x : A, K.I x ↦ s.1)
      (famSigma (fun b : Σ (x : A) (y : K.I x), K.Br x y ↦ (⟨b.1, b.2.1⟩ : Σ x : A, K.I x))
        (famPullback (fun b : Σ (x : A) (y : K.I x), K.Br x y ↦ K.ar b.1 b.2.1 b.2.2) P)) a ≃
      K.confFunctor P a where
  toFun (h : famPi _ _ a) y := by
    obtain ⟨⟨x, y', u⟩, ⟨hxy⟩, hp⟩ := h ⟨a, y⟩ rfl
    obtain ⟨rfl, hy⟩ := Sigma.mk.inj_iff.mp hxy
    cases eq_of_heq hy
    exact ⟨u, hp⟩
  invFun h := fun ⟨x, y⟩ hxa ↦ by
    subst hxa
    exact ⟨⟨x, y, (h y).1⟩, ⟨rfl⟩, (h y).2⟩
  left_inv h := by
    funext ⟨x, y⟩ hxa
    subst hxa
    dsimp only
    rcases h ⟨x, y⟩ rfl with ⟨⟨x', y', u⟩, ⟨hxy⟩, hp⟩
    obtain ⟨rfl, hy⟩ := Sigma.mk.inj_iff.mp hxy
    cases eq_of_heq hy
    rfl
  right_inv h := by
    funext y
    rfl

/-- `Lemma 3` (`\label{eqder}`, forward): `R.derFunctor` is naturally isomorphic to
`R.toIndexedContainer.derFunctor`. -/
def derFunctorEquivIndexed (R : PRuleSet.{u, v, w} A) (P : A → Type z) (x : A) :
    R.derFunctor P x ≃ R.toIndexedContainer.derFunctor P x where
  toFun s := ⟨s.1, fun p ↦ s.2 p.1 p.2⟩
  invFun s := ⟨s.1, fun u q ↦ s.2 ⟨u, q⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- `Lemma 3` (`\label{eqder}`, converse): `K.derFunctor` is naturally isomorphic to
`K.toPRuleSet.derFunctor`. -/
def indexedDerFunctorEquivRuleSet (K : IndexedContainer.{u, v, w} A) (P : A → Type z) (x : A) :
    K.derFunctor P x ≃ K.toPRuleSet.derFunctor P x where
  toFun s := ⟨s.1, fun _ q ↦ Eq.mp (congrArg P q.down.2) (s.2 q.down.1)⟩
  invFun s := ⟨s.1, fun p ↦ s.2 (K.ar x s.1 p) ⟨⟨p, rfl⟩⟩⟩
  left_inv _ := rfl
  right_inv s := by
    rcases s with ⟨y, h⟩
    refine Sigma.ext rfl ?_
    simp only [heq_eq_eq]
    funext u ⟨⟨p, hp⟩⟩
    subst hp
    rfl

/-- `Lemma 4` (`\label{eqder2}`, forward): `R.confFunctor` is naturally isomorphic to
`R.toIndexedContainer.confFunctor`. -/
def confFunctorEquivIndexed (R : PRuleSet.{u, v, w} A) (P : A → Type z) (x : A) :
    R.confFunctor P x ≃ R.toIndexedContainer.confFunctor P x where
  toFun f y := ⟨⟨(f y).1, (f y).2.1⟩, (f y).2.2⟩
  invFun f y := ⟨(f y).1.1, (f y).1.2, (f y).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Pointwise right-inverse coherence lemma for `indexedConfFunctorEquivRuleSet`. -/
theorem prule_conf_right_inv_aux (K : IndexedContainer.{u, v, w} A)
    (P : A → Type z) (x : A) (y : K.I x) (u : A) (q : K.toPRuleSet.C x y u) (pu : P u) :
    (⟨K.ar x y q.down.1, (ULift.up ⟨q.down.1, rfl⟩ : K.toPRuleSet.C x y (K.ar x y q.down.1)),
      Eq.mpr (congrArg P q.down.2) pu⟩ : Σ u' : A, K.toPRuleSet.C x y u' × P u') =
      ⟨u, q, pu⟩ := by
  rcases q with ⟨⟨p, hp⟩⟩
  subst hp
  rfl

/-- `Lemma 4` (`\label{eqder2}`, converse): `K.confFunctor` is naturally isomorphic to
`K.toPRuleSet.confFunctor`. -/
def indexedConfFunctorEquivRuleSet (K : IndexedContainer.{u, v, w} A) (P : A → Type z) (x : A) :
    K.confFunctor P x ≃ K.toPRuleSet.confFunctor P x where
  toFun f y := Sigma.mk (K.ar x y (f y).1)
    ((ULift.up ⟨(f y).1, rfl⟩ : K.toPRuleSet.C x y (K.ar x y (f y).1)), (f y).2)
  invFun f y := ⟨(f y).2.1.down.1, Eq.mpr (congrArg P (f y).2.1.down.2) (f y).2.2⟩
  left_inv _ := rfl
  right_inv f := funext fun y ↦ prule_conf_right_inv_aux K P x y (f y).1 (f y).2.1 (f y).2.2

/-- Indexed container `(I', Br, ar)` representing the copolynomial functor `Conf_{I,C}` as a
polynomial functor `Der_{Br,ar}` (`Proposition 2`, lines 973–977). -/
def PRuleSet.confAsIndexedContainer (R : PRuleSet.{u, v, w} A) :
    IndexedContainer.{u, max u v w, v} A where
  I x := ∀ y : R.I x, Σ u : A, R.C x y u
  Br x _ := R.I x
  ar _ f y := (f y).1

/-- `Proposition 2`: every dependent copolynomial functor `R.confFunctor` is
naturally isomorphic to the dependent polynomial functor `R.confAsIndexedContainer.derFunctor`. -/
def confFunctorEquivDerFunctor (R : PRuleSet.{u, v, w} A) (P : A → Type z) (x : A) :
    R.confFunctor P x ≃ R.confAsIndexedContainer.derFunctor P x where
  toFun f := ⟨fun y ↦ ⟨(f y).1, (f y).2.1⟩, fun y ↦ (f y).2.2⟩
  invFun s y := ⟨(s.1 y).1, (s.1 y).2, s.2 y⟩
  left_inv _ := rfl
  right_inv _ := rfl

end DependentPolynomialAndCopolynomialFunctors

section DependentMTypesAndCorollary1

variable {A : Type u}

/-- Underlying univariate polynomial functor `F_K` of an indexed container `K`. -/
def IndexedContainer.toPFunctor (K : IndexedContainer.{u, v, w} A) : PFunctor.{max u v, w} where
  A := Σ x : A, K.I x
  B s := K.Br s.1 s.2

/-- Single-step legality predicate for non-wellfounded trees in `PFunctor.M K.toPFunctor`. -/
def IndexedContainer.dmStep (K : IndexedContainer.{u, v, w} A)
    (Q : A → PFunctor.M K.toPFunctor → Prop) (a : A) (t : PFunctor.M K.toPFunctor) : Prop :=
  ∃ (i : K.I a) (h : PFunctor.M.head t = ⟨a, i⟩),
    ∀ p : K.Br a i, Q (K.ar a i p) (PFunctor.M.children t (by rw [h]; exact p))

/-- Monotone order endomorphism bundling `IndexedContainer.dmStep`. -/
def IndexedContainer.dmStepHom (K : IndexedContainer.{u, v, w} A) :
    (A → PFunctor.M K.toPFunctor → Prop) →o (A → PFunctor.M K.toPFunctor → Prop) where
  toFun := K.dmStep
  monotone' _ _ hPQ a t := by
    rintro ⟨i, h, hch⟩
    exact ⟨i, h, fun p ↦ hPQ _ _ (hch p)⟩

/-- Coinductive legality predicate characterizing global dependent M-trees of `K`. -/
def IndexedContainer.IsLegalDM (K : IndexedContainer.{u, v, w} A)
    (a : A) (t : PFunctor.M K.toPFunctor) : Prop :=
  K.dmStepHom.gfp a t

/-- Dependent M-type `M_{Br,ar} : A → Type (max u v w)` (terminal coalgebra of `K.derFunctor`),
constructed from Mathlib's `PFunctor.M`. -/
def IndexedContainer.DM (K : IndexedContainer.{u, v, w} A) (a : A) : Type (max u v w) :=
  {t : PFunctor.M K.toPFunctor // K.IsLegalDM a t}

/-- Destructor `K.DM a → K.derFunctor K.DM a` exhibiting `K.DM` as a `K.derFunctor`-coalgebra. -/
noncomputable def IndexedContainer.DM.dest {K : IndexedContainer.{u, v, w} A} {a : A} (t : K.DM a) :
    K.derFunctor K.DM a :=
  have hstep : K.dmStep K.IsLegalDM a t.1 := K.dmStepHom.isGreatest_gfp_le.1 _ _ t.2
  let i : K.I a := Classical.choose hstep
  have hi : ∃ h : PFunctor.M.head t.1 = ⟨a, i⟩,
      ∀ p : K.Br a i, K.IsLegalDM (K.ar a i p) (PFunctor.M.children t.1 (by rw [h]; exact p)) :=
    Classical.choose_spec hstep
  ⟨i, fun p ↦ ⟨PFunctor.M.children t.1 (by rw [hi.1]; exact p), hi.2 p⟩⟩

/-- Coalgebra step translating a `K.derFunctor`-coalgebra `(M, c)` into an `K.toPFunctor`-coalgebra
on `Σ x : A, M x`. -/
def IndexedContainer.DM.coalgStep {K : IndexedContainer.{u, v, w} A}
    {M : A → Type z} (c : ∀ x : A, M x → K.derFunctor M x)
    (q : Σ x : A, M x) : K.toPFunctor (Σ x : A, M x) :=
  ⟨⟨q.1, (c q.1 q.2).1⟩, fun p ↦ ⟨K.ar q.1 (c q.1 q.2).1 p, (c q.1 q.2).2 p⟩⟩

/-- Coiterator constructing an element of `K.DM a` from any `K.derFunctor`-coalgebra
`(M, c)` and seed `m : M a`. -/
def IndexedContainer.DM.corec {K : IndexedContainer.{u, v, w} A}
    (M : A → Type z) (c : ∀ x : A, M x → K.derFunctor M x) (a : A) (m : M a) : K.DM a :=
  ⟨PFunctor.M.corec (IndexedContainer.DM.coalgStep c) ⟨a, m⟩, by
    let Q : A → PFunctor.M K.toPFunctor → Prop :=
      fun x t ↦ ∃ mx : M x, t = PFunctor.M.corec (IndexedContainer.DM.coalgStep c) ⟨x, mx⟩
    have hQ : Q ≤ K.dmStepHom Q := by
      intro x t ⟨mx, ht⟩
      refine ⟨(c x mx).1, ?_, ?_⟩
      · subst ht
        rfl
      · intro p
        subst ht
        exact ⟨(c x mx).2 p, rfl⟩
    exact K.dmStepHom.le_gfp hQ a _ ⟨m, rfl⟩⟩

/-- Structure packaging a greatest-fixed-point / coalgebra implementation of
`R.confAsIndexedContainer.derFunctor` (`Corollary 1`). -/
structure DerGfpModel (R : PRuleSet.{u, v, w} A) where
  /-- Carrier family `G : A → Type z`. -/
  G : A → Type z
  /-- Destructor `G(x) → Der_{Br,ar}(G)(x)`. -/
  dest : ∀ x : A, G x → R.confAsIndexedContainer.derFunctor G x
  /-- Coiterator from any `Der_{Br,ar}`-coalgebra `(M, c)` into `G`. -/
  corec : ∀ (M : A → Type (max u v w)),
    (∀ x : A, M x → R.confAsIndexedContainer.derFunctor M x) → ∀ x : A, M x → G x

/-- `Corollary 1` (`\label{allco}`, part 2a): any `DerGfpModel` for `R` supports the destructor
and coiterator rules of coinductive predicates `CoInd_{I,C}`. -/
def DerGfpModel.des {R : PRuleSet.{u, v, w} A} (D : DerGfpModel R) {a : A}
    (i : R.I a) (g : D.G a) : Σ x : A, R.C a i x × D.G x :=
  (confFunctorEquivDerFunctor R D.G a).symm (D.dest a g) i

/-- Coiterator `\textsf{I-CoInd}` induced by any `DerGfpModel` for `R` (`Corollary 1`). -/
def DerGfpModel.coind {R : PRuleSet.{u, v, w} A} (D : DerGfpModel R)
    (M : A → Type (max u v w))
    (d : ∀ (x : A) (y : R.I x), M x → Σ u : A, R.C x y u × M u)
    (a : A) (m : M a) : D.G a :=
  D.corec M (fun x mx ↦ confFunctorEquivDerFunctor R M x (fun y ↦ d x y mx)) a m

/-- `Corollary 1` (`\label{allco}`, part 2b): dependent M-types `R.confAsIndexedContainer.DM`
instantiate `DerGfpModel R`, encoding coinductive predicates in `\mathbf{MLTT_0}` with
dependent M-types. -/
noncomputable def dependentM_encodes_pCoInd (R : PRuleSet.{u, v, w} A) : DerGfpModel R where
  G := R.confAsIndexedContainer.DM
  dest _ t := IndexedContainer.DM.dest t
  corec M c a m := IndexedContainer.DM.corec M c a m

end DependentMTypesAndCorollary1

end Papers.arxiv_2404_03494
