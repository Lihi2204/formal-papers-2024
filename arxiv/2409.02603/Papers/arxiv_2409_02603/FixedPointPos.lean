module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefania Damato, Thorsten Altenkirch, Axel
   Ljungström, "Formalising Inductive and Coinductive Containers", arXiv:2409.02603 (v1),
   https://arxiv.org/abs/2409.02603. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_02603.Background
public import Papers.arxiv_2409_02603.Containers

/-!
# Container Fixed Points, Path Positions `Pos`, and Generalised `Pos` Induction

This module formalizes Section 3 of *Formalising Inductive and Coinductive Containers*
(`arXiv:2409.02603v1`) on canonical `PFunctor`, `WType`, and `PFunctor.M` carriers:

- Abstract fixed points `FixedPoint S Q` of a unary container functor `(PFunctor.mk S Q).Obj`,
  their destructor projections `FixedPoint.xi₀` and `FixedPoint.xi₁`, and the canonical
  instances `wAlg` (on `WType Q`) and `mAlg` (on `PFunctor.M (PFunctor.mk S Q)`).
- The parameter-stripping equivalence `splitObjPUnitEquiv` at `X = fun _ => PUnit` and the
  distributivity/currying equivalence chain `splitFixedPointDistribEquiv`.
- The inductive family of finite position paths `Pos P ϕ i c` (with constructors `here` and
  `child`, corresponding to `here` and `below` in the paper since Lean reserves `.below` for
  inductive recursion tables), its step isomorphism `posStepEquiv`, its `height` function, and
  the specialized unary `PosM` together with explicit computations on the conaturals `0`, `1`,
  and `∞` (`posMConatZeroEquiv`, `posMConatOneEquiv`, `posMConatInftyEquiv`).
- Standard `Pos` induction `posInd`, `ϕ`-retractions `PhiRetraction`, and generalized `Pos`
  induction `posIndFun` (`lem-pos-ind`) with its computation equations.

## Main declarations

- `Papers.arxiv_2409_02603.FixedPoint`, `Papers.arxiv_2409_02603.wAlg`,
  `Papers.arxiv_2409_02603.mAlg`: container fixed-point records and `W`/`M` instances.
- `Papers.arxiv_2409_02603.Pos`, `Papers.arxiv_2409_02603.Pos.height`,
  `Papers.arxiv_2409_02603.posStepEquiv`, `Papers.arxiv_2409_02603.posContainer`:
  finite position paths for `W` and `M` fixed points.
- `Papers.arxiv_2409_02603.PosM`, `Papers.arxiv_2409_02603.posMEquivPos`,
  `Papers.arxiv_2409_02603.posMConatZeroEquiv`, `Papers.arxiv_2409_02603.posMConatOneEquiv`,
  `Papers.arxiv_2409_02603.posMConatInftyEquiv`: unary `PosM` and `0`/`1`/`∞` path calculations.
- `Papers.arxiv_2409_02603.PhiRetraction`, `Papers.arxiv_2409_02603.posInd`,
  `Papers.arxiv_2409_02603.posIndFun`: generalized induction for `Pos`.

## Source correspondence

- `sections/settingup.tex`:
  - Equations `(20)–(24)`: `splitObjPUnitEquiv`.
  - `\ExecuteMetaData{FixedPoint}`, `WAlg`, `MAlg`, `ξ₀`, `ξ₁`: `FixedPoint`, `FixedPoint.xi`,
    `FixedPoint.xi₀`, `FixedPoint.xi₁`, `wAlg`, `mAlg`.
  - Equations `(40)–(75)` and `\ExecuteMetaData{Pos}`: `splitFixedPointDistribEquiv`, `Pos`,
    `posStepEquiv`, `posContainer`, `posFixedPointEquiv`, `Pos.height`.
  - `\ExecuteMetaData{PosM}` and conatural calculations: `PosM`, `posMEquivPos`,
    `posMConatZeroEquiv`, `posMConatOneEquiv`, `posMConatInftyEquiv`.
  - `\label{def-pos-ind}`, `\label{lem-pos-ind}`: `posInd`, `PhiRetraction`, `IsPhiRetraction`,
    `posIndFun`, `posIndFun_here`, `posIndFun_child`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_02603

universe u uI uS uP uQ uC uD uX uB w

section FixedPoints

/-- A fixed point of the unary container functor `(PFunctor.mk S Q).Obj`: a carrier type `carrier`
equipped with an equivalence `chi : (PFunctor.mk S Q).Obj carrier ≃ carrier`. -/
structure FixedPoint (S : Type uS) (Q : S → Type uQ) where
  /-- Carrier type `C`. -/
  carrier : Type uC
  /-- Structural isomorphism `χ : (Σ s : S, Q s → C) ≃ C`. -/
  chi : (PFunctor.mk S Q).Obj carrier ≃ carrier

namespace FixedPoint

variable {S : Type uS} {Q : S → Type uQ}

private lemma obj_snd_eq {C : Type uC} {x : (PFunctor.mk S Q).Obj C} {s : S} {f : Q s → C}
    (h : x = PFunctor.Obj.mk s f) (q : Q x.fst) :
    x.snd q = f (cast (congrArg Q (congrArg PFunctor.Obj.fst h)) q) := by
  rcases x with ⟨s', g⟩
  cases h
  rfl

/-- Inverse equivalence `ξ := χ.symm : C ≃ Σ s : S, Q s → C`. -/
def xi (ϕ : FixedPoint.{uS, uQ, uC} S Q) : ϕ.carrier ≃ (PFunctor.mk S Q).Obj ϕ.carrier :=
  ϕ.chi.symm

/-- First projection `(ϕ ξ₀) c : S` of the inverse fixed-point map. -/
def xi₀ (ϕ : FixedPoint.{uS, uQ, uC} S Q) (c : ϕ.carrier) : S :=
  (ϕ.chi.symm c).fst

/-- Second projection `(ϕ ξ₁) c : Q ((ϕ ξ₀) c) → ϕ.carrier` of the inverse fixed-point map. -/
def xi₁ (ϕ : FixedPoint.{uS, uQ, uC} S Q) (c : ϕ.carrier) : Q (ϕ.xi₀ c) → ϕ.carrier :=
  (ϕ.chi.symm c).snd

@[simp]
lemma xi_apply (ϕ : FixedPoint.{uS, uQ, uC} S Q) (c : ϕ.carrier) :
    ϕ.xi c = PFunctor.Obj.mk (ϕ.xi₀ c) (ϕ.xi₁ c) :=
  rfl

@[simp]
lemma chi_xi_mk (ϕ : FixedPoint.{uS, uQ, uC} S Q) (c : ϕ.carrier) :
    ϕ.chi (PFunctor.Obj.mk (ϕ.xi₀ c) (ϕ.xi₁ c)) = c :=
  ϕ.chi.apply_symm_apply c

@[simp]
lemma xi₀_chi (ϕ : FixedPoint.{uS, uQ, uC} S Q) (s : S)
    (f : Q s → ϕ.carrier) : ϕ.xi₀ (ϕ.chi (PFunctor.Obj.mk s f)) = s :=
  congrArg PFunctor.Obj.fst (ϕ.chi.symm_apply_apply (PFunctor.Obj.mk s f))

@[simp]
lemma xi₁_chi (ϕ : FixedPoint.{uS, uQ, uC} S Q) (s : S)
    (f : Q s → ϕ.carrier) (q : Q (ϕ.xi₀ (ϕ.chi (PFunctor.Obj.mk s f)))) :
    ϕ.xi₁ (ϕ.chi (PFunctor.Obj.mk s f)) q =
      f (cast (congrArg Q (ϕ.xi₀_chi s f)) q) :=
  obj_snd_eq (ϕ.chi.symm_apply_apply (PFunctor.Obj.mk s f)) q

end FixedPoint

/-- The canonical fixed point `WAlg` on `WType Q = (PFunctor.mk S Q).W`. -/
def wAlg (S : Type uS) (Q : S → Type uQ) : FixedPoint.{uS, uQ, max uS uQ} S Q where
  carrier := (PFunctor.mk S Q).W
  chi :=
    { toFun := PFunctor.W.mk
      invFun := PFunctor.W.dest
      left_inv := PFunctor.W.dest_mk
      right_inv := PFunctor.W.mk_dest }

/-- Carrier type of `wAlg S Q` is `(PFunctor.mk S Q).W`. -/
lemma wAlg_carrier (S : Type uS) (Q : S → Type uQ) :
    (wAlg S Q).carrier = (PFunctor.mk S Q).W :=
  rfl

@[simp]
lemma wAlg_chi_mk {S : Type uS} {Q : S → Type uQ}
    (s : S) (f : Q s → WType Q) :
    (wAlg S Q).chi (PFunctor.Obj.mk s f) = WType.mk s f :=
  rfl

@[simp]
lemma wAlg_xi₀_mk {S : Type uS} {Q : S → Type uQ} (s : S) (f : Q s → WType Q) :
    (wAlg S Q).xi₀ (WType.mk s f) = s :=
  rfl

@[simp]
lemma wAlg_xi₁_mk {S : Type uS} {Q : S → Type uQ} (s : S) (f : Q s → WType Q) :
    (wAlg S Q).xi₁ (WType.mk s f) = f :=
  rfl

/-- The canonical fixed point `MAlg` on `PFunctor.M (PFunctor.mk S Q)`. -/
def mAlg (S : Type uS) (Q : S → Type uQ) : FixedPoint.{uS, uQ, max uS uQ} S Q where
  carrier := PFunctor.M (PFunctor.mk S Q)
  chi :=
    { toFun := PFunctor.M.mk
      invFun := PFunctor.M.dest
      left_inv := PFunctor.M.dest_mk
      right_inv := PFunctor.M.mk_dest }

@[simp]
lemma mAlg_carrier (S : Type uS) (Q : S → Type uQ) :
    (mAlg S Q).carrier = PFunctor.M (PFunctor.mk S Q) :=
  rfl

@[simp]
lemma mAlg_xi₀ (S : Type uS) (Q : S → Type uQ) (m : (mAlg S Q).carrier) :
    (mAlg S Q).xi₀ m = PFunctor.M.head m :=
  rfl

@[simp]
lemma mAlg_xi₁ (S : Type uS) (Q : S → Type uQ) (m : (mAlg S Q).carrier) :
    (mAlg S Q).xi₁ m = PFunctor.M.children m :=
  rfl

/-- Evaluating `SplitObj P Q` at constant unit parameter `fun _ => PUnit.{u + 1}` collapses the
parameter payload and recovers `(PFunctor.mk S Q).Obj Y`, explaining `A_μ ≃ W S Q` and
`A_ν ≃ M S Q`. -/
def splitObjPUnitEquiv {I : Type uI} {S : Type uS} (P : I → S → Type uP) (Q : S → Type uQ)
    (Y : Type uX) :
    SplitObj P Q (fun _ => PUnit.{u + 1}) Y ≃ (PFunctor.mk S Q).Obj Y where
  toFun z := PFunctor.Obj.mk z.shape z.recPayload
  invFun p := SplitObj.mk p.fst (fun _ _ => PUnit.unit) p.snd
  left_inv z := by
    rcases z with ⟨s, g, h⟩
    refine Sigma.ext rfl (heq_of_eq (Prod.ext ?_ rfl))
    funext i p
    rfl
  right_inv _ := rfl

/-- Distributivity and currying equivalence showing
`SplitObj P Q X (Σ c : C, ∀ i : I, B i c → X i)` is equivalent to the split-shape container functor
at shape `(s, f) : Σ s : S, Q s → C` and position family
`i ↦ P i s ⊕ Σ q : Q s, B i (f q)`. -/
def splitFixedPointDistribEquiv {I : Type uI} {S : Type uS} (P : I → S → Type uP)
    (Q : S → Type uQ) {C : Type uC} (B : I → C → Type uB) (X : I → Type uX) :
    SplitObj P Q X (Σ c : C, ∀ i : I, B i c → X i) ≃
      Σ sf : (PFunctor.mk S Q).Obj C,
        ∀ i : I, (P i sf.fst ⊕ Σ q : Q sf.fst, B i (sf.snd q)) → X i where
  toFun z :=
    ⟨PFunctor.Obj.mk z.shape (fun q => (z.recPayload q).1), fun i =>
      Sum.elim (z.paramPayload i) (fun qp => (z.recPayload qp.1).2 i qp.2)⟩
  invFun p :=
    SplitObj.mk p.1.fst
      (fun i a => p.2 i (Sum.inl a))
      (fun q => ⟨p.1.snd q, fun i b => p.2 i (Sum.inr ⟨q, b⟩)⟩)
  left_inv z := by
    rcases z with ⟨s, g, h⟩
    rfl
  right_inv p := by
    rcases p with ⟨⟨s, f⟩, k⟩
    refine Sigma.ext rfl (heq_of_eq ?_)
    funext i x
    rcases x with a | ⟨q, b⟩ <;> rfl

end FixedPoints

section PosDefinition

/-- Finite position path family `Pos P ϕ i c` indexing positions at parameter `i : I` inside a tree
element `c : ϕ.carrier`, defined inductively by `here` (at the root shape) and `child` (descending
into child `q : Q ((ϕ ξ₀) c)`). -/
inductive Pos {I : Type uI} {S : Type uS} {Q : S → Type uQ}
    (P : I → S → Type uP) (ϕ : FixedPoint.{uS, uQ, uC} S Q) (i : I) :
    ϕ.carrier → Type (max uP uQ uC) where
  /-- A parameter position `p : P i ((ϕ ξ₀) c)` stored directly at the root `c`. -/
  | here {c : ϕ.carrier} : P i (ϕ.xi₀ c) → Pos P ϕ i c
  /-- A parameter position stored recursively below child `q : Q ((ϕ ξ₀) c)`. -/
  | child {c : ϕ.carrier} (q : Q (ϕ.xi₀ c)) : Pos P ϕ i (ϕ.xi₁ c q) → Pos P ϕ i c

/-- Height (depth) of a finite position path `Pos P ϕ i c`. -/
def Pos.height {I : Type uI} {S : Type uS} {Q : S → Type uQ}
    {P : I → S → Type uP} {ϕ : FixedPoint.{uS, uQ, uC} S Q} {i : I} {c : ϕ.carrier} :
    Pos P ϕ i c → ℕ
  | .here _ => 0
  | .child _ p => p.height + 1

@[simp]
lemma Pos.height_here {I : Type uI} {S : Type uS} {Q : S → Type uQ}
    {P : I → S → Type uP} {ϕ : FixedPoint.{uS, uQ, uC} S Q} {i : I} {c : ϕ.carrier}
    (p : P i (ϕ.xi₀ c)) : (Pos.here p : Pos P ϕ i c).height = 0 :=
  rfl

@[simp]
lemma Pos.height_child {I : Type uI} {S : Type uS} {Q : S → Type uQ}
    {P : I → S → Type uP} {ϕ : FixedPoint.{uS, uQ, uC} S Q} {i : I} {c : ϕ.carrier}
    (q : Q (ϕ.xi₀ c)) (p : Pos P ϕ i (ϕ.xi₁ c q)) :
    (Pos.child q p : Pos P ϕ i c).height = p.height + 1 :=
  rfl

/-- One-step unfolding isomorphism for `Pos`:
`P i ((ϕ ξ₀) c) ⊕ (Σ q : Q ((ϕ ξ₀) c), Pos P ϕ i ((ϕ ξ₁) c q)) ≃ Pos P ϕ i c`. -/
def posStepEquiv {I : Type uI} {S : Type uS} {Q : S → Type uQ}
    (P : I → S → Type uP) (ϕ : FixedPoint.{uS, uQ, uC} S Q) (i : I) (c : ϕ.carrier) :
    (P i (ϕ.xi₀ c) ⊕ Σ q : Q (ϕ.xi₀ c), Pos P ϕ i (ϕ.xi₁ c q)) ≃ Pos P ϕ i c where
  toFun
    | Sum.inl p => Pos.here p
    | Sum.inr ⟨q, p⟩ => Pos.child q p
  invFun
    | .here p => Sum.inl p
    | .child q p => Sum.inr ⟨q, p⟩
  left_inv
    | Sum.inl _ => rfl
    | Sum.inr ⟨_, _⟩ => rfl
  right_inv
    | .here _ => rfl
    | .child _ _ => rfl

/-- The `I`-ary container `ϕ.carrier ◁ Pos P ϕ` associated to a fixed point `ϕ`. -/
def posContainer {I : Type uI} {S : Type uS} {Q : S → Type uQ}
    (P : I → S → Type uP) (ϕ : FixedPoint.{uS, uQ, uC} S Q) :
    IndexedContainer.{uI, uC, max uP uQ uC} I where
  Shape := ϕ.carrier
  Pos := Pos P ϕ

@[simp]
lemma posContainer_shape {I : Type uI} {S : Type uS} {Q : S → Type uQ}
    (P : I → S → Type uP) (ϕ : FixedPoint.{uS, uQ, uC} S Q) :
    (posContainer P ϕ).Shape = ϕ.carrier :=
  rfl

@[simp]
lemma posContainer_pos {I : Type uI} {S : Type uS} {Q : S → Type uQ}
    (P : I → S → Type uP) (ϕ : FixedPoint.{uS, uQ, uC} S Q) (i : I) (c : ϕ.carrier) :
    (posContainer P ϕ).Pos i c = Pos P ϕ i c :=
  rfl

/-- Step equivalence transporting along an equality `ϕ.xi c = sf`, avoiding dependent casts. -/
def posStepFromObjEquiv {I : Type uI} {S : Type uS} {Q : S → Type uQ}
    (P : I → S → Type uP) (ϕ : FixedPoint.{uS, uQ, uC} S Q) (i : I)
    (c : ϕ.carrier) :
    ∀ (sf : (PFunctor.mk S Q).Obj ϕ.carrier), ϕ.xi c = sf →
      ((P i sf.fst ⊕ Σ q : Q sf.fst, Pos P ϕ i (sf.snd q)) ≃ Pos P ϕ i c)
  | _, rfl => posStepEquiv P ϕ i c

/-- Unfolding `posStepFromObjEquiv` at the reflexivity witness `rfl`. -/
lemma posStepFromObjEquiv_rfl {I : Type uI} {S : Type uS} {Q : S → Type uQ}
    (P : I → S → Type uP) (ϕ : FixedPoint.{uS, uQ, uC} S Q) (i : I) (c : ϕ.carrier) :
    posStepFromObjEquiv P ϕ i c (ϕ.xi c) rfl = posStepEquiv P ϕ i c :=
  rfl

/-- Auxiliary left-inverse lemma for `posUnfoldEquiv`. -/
theorem posFixedPoint_left_inv_aux {I : Type uI} {S : Type uS} {Q : S → Type uQ}
    (P : I → S → Type uP) (ϕ : FixedPoint.{uS, uQ, uC} S Q) (X : I → Type uX)
    (c : ϕ.carrier) (sf : (PFunctor.mk S Q).Obj ϕ.carrier) (h : ϕ.xi c = sf)
    (k : ∀ i : I, (P i sf.fst ⊕ Σ q : Q sf.fst, Pos P ϕ i (sf.snd q)) → X i) :
    (⟨ϕ.xi c, fun i x =>
      k i ((posStepFromObjEquiv P ϕ i c sf h).invFun ((posStepEquiv P ϕ i c).toFun x))⟩ :
        Σ sf' : (PFunctor.mk S Q).Obj ϕ.carrier,
          ∀ i : I, (P i sf'.fst ⊕ Σ q : Q sf'.fst, Pos P ϕ i (sf'.snd q)) → X i) = ⟨sf, k⟩ := by
  subst h
  refine Sigma.ext rfl (heq_of_eq ?_)
  funext i x
  simp only [posStepFromObjEquiv_rfl]
  exact congrArg (k i) ((posStepEquiv P ϕ i c).left_inv x)

/-- Auxiliary right-inverse lemma for `posUnfoldEquiv`. -/
theorem posFixedPoint_right_inv_aux {I : Type uI} {S : Type uS} {Q : S → Type uQ}
    (P : I → S → Type uP) (ϕ : FixedPoint.{uS, uQ, uC} S Q) (X : I → Type uX)
    (c' c : ϕ.carrier) (hc : c' = c) (h : ϕ.xi c' = ϕ.xi c)
    (k : ∀ i : I, Pos P ϕ i c → X i) :
    (⟨c', fun i p =>
      k i ((posStepEquiv P ϕ i c).toFun ((posStepFromObjEquiv P ϕ i c' (ϕ.xi c) h).invFun p))⟩ :
        (posContainer P ϕ).Obj X) = ⟨c, k⟩ := by
  subst hc
  refine Sigma.ext rfl (heq_of_eq ?_)
  funext i p
  simp only [posStepFromObjEquiv_rfl]
  exact congrArg (k i) ((posStepEquiv P ϕ i c').right_inv p)

/-- Unfolding equivalence `(Σ sf, ∀ i, (P i sf.1 ⊕ Σ q, Pos P ϕ i (sf.2 q)) → X i) ≃
(posContainer P ϕ).Obj X` for any fixed point `ϕ`. -/
def posUnfoldEquiv {I : Type uI} {S : Type uS} (P : I → S → Type uP) (Q : S → Type uQ)
    (ϕ : FixedPoint.{uS, uQ, uC} S Q) (X : I → Type uX) :
    (Σ sf : (PFunctor.mk S Q).Obj ϕ.carrier,
      ∀ i : I, (P i sf.fst ⊕ Σ q : Q sf.fst, Pos P ϕ i (sf.snd q)) → X i) ≃
      (posContainer P ϕ).Obj X where
  toFun p :=
    ⟨ϕ.chi p.1, fun i pos =>
      p.2 i ((posStepFromObjEquiv P ϕ i (ϕ.chi p.1) p.1 (ϕ.chi.symm_apply_apply p.1)).invFun pos)⟩
  invFun w :=
    ⟨ϕ.xi w.1, fun i x => w.2 i ((posStepEquiv P ϕ i w.1).toFun x)⟩
  left_inv p :=
    posFixedPoint_left_inv_aux P ϕ X (ϕ.chi p.1) p.1 (ϕ.chi.symm_apply_apply p.1) p.2
  right_inv w :=
    posFixedPoint_right_inv_aux P ϕ X (ϕ.chi (ϕ.xi w.1)) w.1
      (ϕ.chi.apply_symm_apply w.1) (congrArg ϕ.xi (ϕ.chi.apply_symm_apply w.1)) w.2

/-- Fixed-point equivalence `SplitObj P Q X ((posContainer P ϕ).Obj X) ≃ (posContainer P ϕ).Obj X`
for any fixed point `ϕ`. -/
def posFixedPointEquiv {I : Type uI} {S : Type uS} (P : I → S → Type uP) (Q : S → Type uQ)
    (ϕ : FixedPoint.{uS, uQ, uC} S Q) (X : I → Type uX) :
    SplitObj P Q X ((posContainer P ϕ).Obj X) ≃ (posContainer P ϕ).Obj X :=
  (splitFixedPointDistribEquiv P Q (Pos P ϕ) X).trans (posUnfoldEquiv P Q ϕ X)

end PosDefinition

section PosMExamples

/-- Specialized inductive family `PosM` of finite position paths in a non-well-founded `M`-tree
`PFunctor.M (PFunctor.mk S Q)`. -/
inductive PosM {S : Type uS} {Q : S → Type uQ} :
    PFunctor.M (PFunctor.mk S Q) → Type (max uS uQ) where
  /-- Root position path `here`. -/
  | here {m : PFunctor.M (PFunctor.mk S Q)} : PosM m
  /-- Child position path `child q p` descending along `q : Q (PFunctor.M.head m)`. -/
  | child {m : PFunctor.M (PFunctor.mk S Q)} (q : Q (PFunctor.M.head m)) :
      PosM (PFunctor.M.children m q) → PosM m

/-- Forward map from `PosM m` to `Pos (fun _ _ => PUnit.{1}) (mAlg S Q) PUnit.unit m`. -/
def posMToPos {S : Type uS} {Q : S → Type uQ} (m : PFunctor.M (PFunctor.mk S Q)) :
    PosM m → Pos (I := PUnit.{1}) (fun _ _ => PUnit.{1}) (mAlg S Q) PUnit.unit m
  | .here => Pos.here PUnit.unit
  | .child q p => Pos.child q (posMToPos (PFunctor.M.children m q) p)

/-- Backward map from `Pos (fun _ _ => PUnit.{1}) (mAlg S Q) PUnit.unit m` to `PosM m`. -/
def posToPosM {S : Type uS} {Q : S → Type uQ} (m : PFunctor.M (PFunctor.mk S Q)) :
    Pos (I := PUnit.{1}) (fun _ _ => PUnit.{1}) (mAlg S Q) PUnit.unit m → PosM m
  | .here _ => PosM.here
  | .child q p => PosM.child q (posToPosM (PFunctor.M.children m q) p)

/-- Left inverse between `posToPosM` and `posMToPos`. -/
theorem posToPosM_posMToPos {S : Type uS} {Q : S → Type uQ} :
    ∀ {m : PFunctor.M (PFunctor.mk S Q)} (p : PosM m),
      posToPosM m (posMToPos m p) = p
  | _, .here => rfl
  | _, .child q p => congrArg (PosM.child q) (posToPosM_posMToPos p)

/-- Right inverse between `posMToPos` and `posToPosM`. -/
theorem posMToPos_posToPosM {S : Type uS} {Q : S → Type uQ} :
    ∀ {m : PFunctor.M (PFunctor.mk S Q)}
      (p : Pos (I := PUnit.{1}) (fun _ _ => PUnit.{1}) (mAlg S Q) PUnit.unit m),
      posMToPos m (posToPosM m p) = p
  | _, .here PUnit.unit => rfl
  | _, .child q p => congrArg (Pos.child q) (posMToPos_posToPosM p)

/-- Equivalence between `PosM m` and `Pos (fun _ _ => PUnit.{1}) (mAlg S Q) PUnit.unit m`. -/
def posMEquivPos {S : Type uS} {Q : S → Type uQ}
    (m : PFunctor.M (PFunctor.mk S Q)) :
    PosM m ≃ Pos (I := PUnit.{1}) (fun _ _ => PUnit.{1}) (mAlg S Q) PUnit.unit m where
  toFun := posMToPos m
  invFun := posToPosM m
  left_inv := posToPosM_posMToPos
  right_inv := posMToPos_posToPosM

private lemma natB_inr_eq {a : natPFunctor.A} (h : a = Sum.inr PUnit.unit)
    (q : natPFunctor.B a) : q = natBInr h := by
  subst h
  cases q
  rfl

/-- Every position path in `conatZero` is `PosM.here`. -/
theorem posM_conatZero_eq_here (p : PosM (Q := natPFunctor.B) conatZero) :
    p = PosM.here := by
  cases p with
  | here => rfl
  | child q _ => exact PEmpty.elim q

private theorem posM_here_eq_of_eq_conatZero {m : PFunctor.M natPFunctor}
    (hm : m = conatZero) (p : PosM (Q := natPFunctor.B) m) :
    (PosM.here : PosM (Q := natPFunctor.B) m) = p := by
  subst hm
  exact (posM_conatZero_eq_here p).symm

/-- `PosM conatZero` has a single element `PosM.here` (`PosM 0 ≃ PUnit`). -/
def posMConatZeroEquiv : PosM (Q := natPFunctor.B) conatZero ≃ PUnit.{1} where
  toFun _ := PUnit.unit
  invFun _ := PosM.here
  left_inv p := (posM_conatZero_eq_here p).symm
  right_inv | PUnit.unit => rfl

/-- Left inverse theorem for `posMConatOneEquiv`. -/
theorem posMConatOneEquiv_left_inv :
    ∀ p : PosM (Q := natPFunctor.B) conatOne,
      (match
        (match p with
          | .here => false
          | .child _ _ => true) with
        | false => PosM.here
        | true => PosM.child (natBInr conatOne_head) PosM.here) = p
  | .here => rfl
  | .child q p' => by
    have hq : q = natBInr conatOne_head := natB_inr_eq conatOne_head q
    subst hq
    exact congrArg (PosM.child (natBInr conatOne_head))
      (posM_here_eq_of_eq_conatZero (conatOne_children _) p')

/-- `PosM conatOne` has exactly two elements `PosM.here` and `PosM.child q PosM.here`
(`PosM 1 ≃ Bool`). -/
def posMConatOneEquiv : PosM (Q := natPFunctor.B) conatOne ≃ Bool where
  toFun
    | .here => false
    | .child _ _ => true
  invFun
    | false => PosM.here
    | true => PosM.child (natBInr conatOne_head) PosM.here
  left_inv := posMConatOneEquiv_left_inv
  right_inv
    | false => rfl
    | true => rfl

/-- Depth of a finite path in `PosM m`. -/
def PosM.height {S : Type uS} {Q : S → Type uQ} {m : PFunctor.M (PFunctor.mk S Q)} :
    PosM m → ℕ
  | .here => 0
  | .child _ p => p.height + 1

/-- Construct the `n`-step path inside `PosM conatInfty`. -/
def posMConatInftyOfNat : ℕ → PosM (Q := natPFunctor.B) conatInfty
  | 0 => PosM.here
  | n + 1 =>
    PosM.child (natBInr conatInfty_head)
      ((conatInfty_children (natBInr conatInfty_head)).symm ▸ posMConatInftyOfNat n)

private lemma posM_height_cast {m₁ m₂ : PFunctor.M natPFunctor} (h : m₁ = m₂)
    (p : PosM (Q := natPFunctor.B) m₁) :
    PosM.height (h ▸ p) = PosM.height p := by
  subst h
  rfl

/-- `posMConatInftyOfNat n` has height `n`. -/
theorem posMConatInftyOfNat_height (n : ℕ) :
    (posMConatInftyOfNat n).height = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change PosM.height
      ((conatInfty_children (natBInr conatInfty_head)).symm ▸ posMConatInftyOfNat n) + 1 = n + 1
    exact congrArg Nat.succ
      ((posM_height_cast (conatInfty_children (natBInr conatInfty_head)).symm _).trans ih)

private lemma symm_cast_eq_of_eq_cast {α : Type u} {P : α → Sort w} {a b : α}
    (h : a = b) {x : P b} {y : P a} (hy : x = h ▸ y) : h.symm ▸ x = y := by
  subst h
  exact hy

private lemma posMConatInfty_ofNat_height_aux {m : PFunctor.M natPFunctor}
    (p : PosM (Q := natPFunctor.B) m) (hm : m = conatInfty) :
    posMConatInftyOfNat p.height = hm ▸ p := by
  induction p with
  | here =>
    subst hm
    rfl
  | @child m q p' ih =>
    subst hm
    have hq : q = natBInr conatInfty_head := natB_inr_eq conatInfty_head q
    subst hq
    have hc : PFunctor.M.children conatInfty (natBInr conatInfty_head) = conatInfty :=
      conatInfty_children _
    have ih' := ih hc
    change PosM.child (natBInr conatInfty_head)
        (hc.symm ▸ posMConatInftyOfNat p'.height) =
      PosM.child (natBInr conatInfty_head) p'
    exact congrArg (PosM.child (natBInr conatInfty_head)) (symm_cast_eq_of_eq_cast hc ih')

/-- Every path in `PosM conatInfty` is uniquely determined by its height. -/
theorem posMConatInfty_ofNat_height (p : PosM (Q := natPFunctor.B) conatInfty) :
    posMConatInftyOfNat p.height = p :=
  posMConatInfty_ofNat_height_aux p rfl

/-- `PosM conatInfty` is equivalent to `ℕ`: every path in `conatInfty` is finite (`here`,
`child () here`, ...). -/
def posMConatInftyEquiv : PosM (Q := natPFunctor.B) conatInfty ≃ ℕ where
  toFun := PosM.height
  invFun := posMConatInftyOfNat
  left_inv := posMConatInfty_ofNat_height
  right_inv := posMConatInftyOfNat_height

end PosMExamples

section GeneralizedPosInduction

/-- Standard induction principle `posInd` for `Pos P ϕ i`. -/
def posInd {I : Type uI} {S : Type uS} {Q : S → Type uQ}
    {P : I → S → Type uP} {ϕ : FixedPoint.{uS, uQ, uC} S Q} {i : I}
    (A : ∀ c : ϕ.carrier, Pos P ϕ i c → Sort w)
    (h : ∀ {c : ϕ.carrier} (p : P i (ϕ.xi₀ c)), A c (Pos.here p))
    (b : ∀ {c : ϕ.carrier} (q : Q (ϕ.xi₀ c)) (p : Pos P ϕ i (ϕ.xi₁ c q)),
      A (ϕ.xi₁ c q) p → A c (Pos.child q p))
    (c : ϕ.carrier) : ∀ p : Pos P ϕ i c, A c p
  | .here p => h p
  | .child q p => b q p (posInd A h b (ϕ.xi₁ c q) p)

/-- A `ϕ`-retraction structure on `f : D → ϕ.carrier` supplies for each `d : D` a lift
`lift d : Q ((ϕ ξ₀) (f d)) → D` such that `f (lift d q) = (ϕ ξ₁) (f d) q`. -/
structure PhiRetraction {S : Type uS} {Q : S → Type uQ}
    (ϕ : FixedPoint.{uS, uQ, uC} S Q) {D : Type uD} (f : D → ϕ.carrier) :
    Type (max uS uQ uC uD) where
  /-- Lift `f̂_d : Q ((ϕ ξ₀) (f d)) → D`. -/
  lift : ∀ d : D, Q (ϕ.xi₀ (f d)) → D
  /-- Triangle commutativity `f (lift d q) = (ϕ ξ₁) (f d) q`. -/
  comm : ∀ (d : D) (q : Q (ϕ.xi₀ (f d))), f (lift d q) = ϕ.xi₁ (f d) q

/-- Prop-valued predicate asserting that `f : D → ϕ.carrier` is a `ϕ`-retraction. -/
def IsPhiRetraction {S : Type uS} {Q : S → Type uQ}
    (ϕ : FixedPoint.{uS, uQ, uC} S Q) {D : Type uD} (f : D → ϕ.carrier) : Prop :=
  ∀ (d : D) (q : Q (ϕ.xi₀ (f d))), ∃ d' : D, f d' = ϕ.xi₁ (f d) q

/-- `IsPhiRetraction ϕ f` holds iff `PhiRetraction ϕ f` is nonempty. -/
lemma isPhiRetraction_iff_nonempty {S : Type uS} {Q : S → Type uQ}
    (ϕ : FixedPoint.{uS, uQ, uC} S Q) {D : Type uD} (f : D → ϕ.carrier) :
    IsPhiRetraction ϕ f ↔ Nonempty (PhiRetraction ϕ f) := by
  classical
  constructor
  · intro h
    exact ⟨⟨fun d q => Classical.choose (h d q), fun d q => Classical.choose_spec (h d q)⟩⟩
  · rintro ⟨r⟩ d q
    exact ⟨r.lift d q, r.comm d q⟩

/-- Generalized `Pos` induction step auxiliary indexed by an explicit equality `c = f d`. -/
def posIndFunAux {I : Type uI} {S : Type uS} {Q : S → Type uQ}
    {P : I → S → Type uP} {ϕ : FixedPoint.{uS, uQ, uC} S Q} {i : I} {D : Type uD}
    {f : D → ϕ.carrier} (r : PhiRetraction ϕ f)
    (A : ∀ d : D, Pos P ϕ i (f d) → Sort w)
    (h : ∀ {d : D} (p : P i (ϕ.xi₀ (f d))), A d (Pos.here p))
    (b : ∀ {d : D} (q : Q (ϕ.xi₀ (f d))) (p : Pos P ϕ i (ϕ.xi₁ (f d) q)),
      A (r.lift d q) ((r.comm d q).symm ▸ p) → A d (Pos.child q p)) :
    ∀ (c : ϕ.carrier) (p : Pos P ϕ i c) (d : D) (t : c = f d), A d (t ▸ p) :=
  posInd (P := P) (ϕ := ϕ) (i := i)
    (fun c p => ∀ (d : D) (t : c = f d), A d (t ▸ p))
    (fun p d t => by
      subst t
      exact h p)
    (fun q p ih d t => by
      subst t
      exact b q p (ih (r.lift d q) (r.comm d q).symm))

/-- Generalized `Pos` induction: given a `ϕ`-retraction `f : D → ϕ.carrier`, a dependent family
`A : (d : D) → Pos P ϕ i (f d) → Sort w` can be inhabited by induction on `Pos` restricted to the
image of `f`. -/
def posIndFun {I : Type uI} {S : Type uS} {Q : S → Type uQ}
    {P : I → S → Type uP} {ϕ : FixedPoint.{uS, uQ, uC} S Q} {i : I} {D : Type uD}
    {f : D → ϕ.carrier} (r : PhiRetraction ϕ f)
    (A : ∀ d : D, Pos P ϕ i (f d) → Sort w)
    (h : ∀ {d : D} (p : P i (ϕ.xi₀ (f d))), A d (Pos.here p))
    (b : ∀ {d : D} (q : Q (ϕ.xi₀ (f d))) (p : Pos P ϕ i (ϕ.xi₁ (f d) q)),
      A (r.lift d q) ((r.comm d q).symm ▸ p) → A d (Pos.child q p))
    (d : D) (p : Pos P ϕ i (f d)) : A d p :=
  posIndFunAux r A h b (f d) p d rfl

private theorem posIndFunAux_eq {I : Type uI} {S : Type uS} {Q : S → Type uQ}
    {P : I → S → Type uP} {ϕ : FixedPoint.{uS, uQ, uC} S Q} {i : I} {D : Type uD}
    {f : D → ϕ.carrier} (r : PhiRetraction ϕ f)
    (A : ∀ d : D, Pos P ϕ i (f d) → Sort w)
    (h : ∀ {d : D} (p : P i (ϕ.xi₀ (f d))), A d (Pos.here p))
    (b : ∀ {d : D} (q : Q (ϕ.xi₀ (f d))) (p : Pos P ϕ i (ϕ.xi₁ (f d) q)),
      A (r.lift d q) ((r.comm d q).symm ▸ p) → A d (Pos.child q p))
    (c : ϕ.carrier) (p : Pos P ϕ i c) (d : D) (t : c = f d) :
    posIndFunAux r A h b c p d t = posIndFun r A h b d (t ▸ p) := by
  subst t
  rfl

@[simp]
theorem posIndFun_here {I : Type uI} {S : Type uS} {Q : S → Type uQ}
    {P : I → S → Type uP} {ϕ : FixedPoint.{uS, uQ, uC} S Q} {i : I} {D : Type uD}
    {f : D → ϕ.carrier} (r : PhiRetraction ϕ f)
    (A : ∀ d : D, Pos P ϕ i (f d) → Sort w)
    (h : ∀ {d : D} (p : P i (ϕ.xi₀ (f d))), A d (Pos.here p))
    (b : ∀ {d : D} (q : Q (ϕ.xi₀ (f d))) (p : Pos P ϕ i (ϕ.xi₁ (f d) q)),
      A (r.lift d q) ((r.comm d q).symm ▸ p) → A d (Pos.child q p))
    (d : D) (p : P i (ϕ.xi₀ (f d))) :
    posIndFun r A h b d (Pos.here p) = h p :=
  rfl

@[simp]
theorem posIndFun_child {I : Type uI} {S : Type uS} {Q : S → Type uQ}
    {P : I → S → Type uP} {ϕ : FixedPoint.{uS, uQ, uC} S Q} {i : I} {D : Type uD}
    {f : D → ϕ.carrier} (r : PhiRetraction ϕ f)
    (A : ∀ d : D, Pos P ϕ i (f d) → Sort w)
    (h : ∀ {d : D} (p : P i (ϕ.xi₀ (f d))), A d (Pos.here p))
    (b : ∀ {d : D} (q : Q (ϕ.xi₀ (f d))) (p : Pos P ϕ i (ϕ.xi₁ (f d) q)),
      A (r.lift d q) ((r.comm d q).symm ▸ p) → A d (Pos.child q p))
    (d : D) (q : Q (ϕ.xi₀ (f d))) (p : Pos P ϕ i (ϕ.xi₁ (f d) q)) :
    posIndFun r A h b d (Pos.child q p) =
      b q p (posIndFun r A h b (r.lift d q) ((r.comm d q).symm ▸ p)) := by
  change b q p (posIndFunAux r A h b (ϕ.xi₁ (f d) q) p (r.lift d q) (r.comm d q).symm) = _
  rw [posIndFunAux_eq]

end GeneralizedPosInduction

end Papers.arxiv_2409_02603
