module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuai Wang, "ProofCloud: A Proof Retrieval
   Engine for Verified Proofs in Higher Order Logic", arXiv:2412.20947,
   https://arxiv.org/abs/2412.20947. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_20947.DeduktiCalculus
public import Papers.arxiv_2412_20947.HOLSyntax

/-!
# Holide 2 Dedukti Signatures, Typo Witnesses, and Base Holide 1 Definability

Formalizes the Dedukti constant signatures for Holide 1 and the Section 4.2 (`main.tex:1294-1314`)
Holide 2 extension (`Sym`, `Trans`, `ProveHyp`) in `arXiv:2412.20947` (*ProofCloud: A Proof
Retrieval Engine for Verified Proofs in Higher Order Logic* by Shuai Wang).

## Main definitions

- `Papers.arxiv_2412_20947.translateTy`: Holide translation of HOL types into Dedukti terms.
- `Papers.arxiv_2412_20947.dkSymTy`, `Papers.arxiv_2412_20947.dkTransTy`,
  `Papers.arxiv_2412_20947.dkProveHypTy`: Dedukti constant signatures for `Sym`, `Trans`, and
  `ProveHyp` (`main.tex:1309-1314`, repairing `eq bool` to `eq α` in `Sym`).
- `Papers.arxiv_2412_20947.dkSymTyPrinted`: literal printed signature of `Sym` at
  `main.tex:1310` (`eq bool x y` for `x, y : term α`).
- `Papers.arxiv_2412_20947.holideSig`: Holide 1 (`extV6 = false`) and Holide 2 (`extV6 = true`)
  Dedukti constant signatures.
- `Papers.arxiv_2412_20947.dkProveHypDef`, `Papers.arxiv_2412_20947.dkTransDef`,
  `Papers.arxiv_2412_20947.dkSymDef`: explicit closed Dedukti definitions of `ProveHyp`,
  `Trans`, and `Sym` strictly inside the base Holide 1 signature (`extV6 = false`).

## Main results

- `Papers.arxiv_2412_20947.dkSymTy_wellTyped`, `Papers.arxiv_2412_20947.dkTransTy_wellTyped`,
  and `Papers.arxiv_2412_20947.dkProveHypTy_wellTyped`: well-typedness of the three Holide 2
  signatures in Dedukti.
- `Papers.arxiv_2412_20947.printed_sym_ty_not_wellTyped` and
  `Papers.arxiv_2412_20947.printed_proveHyp_term_not_wellTyped`: compiling Dedukti
  ill-typedness witnesses for the two printed typos in Section 4.2 (`main.tex:1304, 1310`).
- `Papers.arxiv_2412_20947.dkProveHypDef_wellTyped`,
  `Papers.arxiv_2412_20947.dkTransDef_wellTyped`, and
  `Papers.arxiv_2412_20947.dkSymDef_wellTyped`: definability (eliminability) of `ProveHyp`,
  `Trans`, and `Sym` in the base Holide 1 Dedukti signature.
-/

public section

namespace Papers.arxiv_2412_20947

/-- Dedukti type of `term : type → Type`. -/
abbrev dkTermTy : DkTerm := .pi (.const .dkType) .sortType

/-- Dedukti type of `proof : term bool → Type`. -/
abbrev dkProofTy : DkTerm := .pi (dkTermApp (.const .dkBool)) .sortType

/-- Dedukti type of `arr : type → type → type`. -/
abbrev dkArrTy : DkTerm := .pi (.const .dkType) (.pi (.const .dkType) (.const .dkType))

/-- Dedukti type of `eq : Π α : type. term α → term α → term bool`. -/
abbrev dkEqTy : DkTerm :=
  .pi (.const .dkType)
    (.pi (dkTermApp (.bvar 0))
      (.pi (dkTermApp (.bvar 1)) (dkTermApp (.const .dkBool))))

/-- Dedukti type of `choice : Π α : type. term (arr α bool) → term α`. -/
abbrev dkChoiceTy : DkTerm :=
  .pi (.const .dkType)
    (.pi (dkTermApp (dkArrApp (.bvar 0) (.const .dkBool))) (dkTermApp (.bvar 1)))

/-- Dedukti type of a custom `n`-ary type operator `type → ... → type`. -/
@[expose] def dkCustomTyOpTy : Nat → DkTerm
  | 0 => .const .dkType
  | n + 1 => .pi (.const .dkType) (dkCustomTyOpTy n)

/-- Base Holide 1 type of `Refl : Π α : type. Π t : term α. proof (eq α t t)`. -/
abbrev dkReflTy : DkTerm :=
  .pi (.const .dkType)
    (.pi (dkTermApp (.bvar 0))
      (dkProofApp (dkEqApp (.bvar 1) (.bvar 0) (.bvar 0))))

/-- Base Holide 1 type of `EqMp : Π p, q : term bool. proof p → proof (eq bool p q) → proof q`. -/
abbrev dkEqMpTy : DkTerm :=
  .pi (dkTermApp (.const .dkBool))
    (.pi (dkTermApp (.const .dkBool))
      (.pi (dkProofApp (.bvar 1))
        (.pi (dkProofApp (dkEqApp (.const .dkBool) (.bvar 2) (.bvar 1)))
          (dkProofApp (.bvar 2)))))

/-- Base Holide 1 type of
`AppThm : Π α, β : type. Π f, g : term (arr α β). Π x, y : term α.`
`  proof (eq (arr α β) f g) → proof (eq α x y) → proof (eq β (f x) (g y))`. -/
abbrev dkAppThmTy : DkTerm :=
  .pi (.const .dkType)
    (.pi (.const .dkType)
      (.pi (dkTermApp (dkArrApp (.bvar 1) (.bvar 0)))
        (.pi (dkTermApp (dkArrApp (.bvar 2) (.bvar 1)))
          (.pi (dkTermApp (.bvar 3))
            (.pi (dkTermApp (.bvar 4))
              (.pi (dkProofApp (dkEqApp (dkArrApp (.bvar 5) (.bvar 4)) (.bvar 3) (.bvar 2)))
                (.pi (dkProofApp (dkEqApp (.bvar 6) (.bvar 2) (.bvar 1)))
                  (dkProofApp (dkEqApp (.bvar 6) (.app (.bvar 5) (.bvar 3))
                    (.app (.bvar 4) (.bvar 2)))))))))))

/-- Base Holide 1 type of
`AbsThm : Π α, β : type. Π f, g : term (arr α β).`
`  (Π x : term α. proof (eq β (f x) (g x))) → proof (eq (arr α β) f g)`. -/
abbrev dkAbsThmTy : DkTerm :=
  .pi (.const .dkType)
    (.pi (.const .dkType)
      (.pi (dkTermApp (dkArrApp (.bvar 1) (.bvar 0)))
        (.pi (dkTermApp (dkArrApp (.bvar 2) (.bvar 1)))
          (.pi (.pi (dkTermApp (.bvar 3))
              (dkProofApp (dkEqApp (.bvar 3) (.app (.bvar 2) (.bvar 0))
                (.app (.bvar 1) (.bvar 0)))))
            (dkProofApp (dkEqApp (dkArrApp (.bvar 4) (.bvar 3)) (.bvar 2) (.bvar 1)))))))

/-- Base Holide 1 type of
`DeductAntisym : Π p, q : term bool. (proof q → proof p) → (proof p → proof q) →`
`  proof (eq bool p q)`. -/
abbrev dkDeductAntisymTy : DkTerm :=
  .pi (dkTermApp (.const .dkBool))
    (.pi (dkTermApp (.const .dkBool))
      (.pi (.pi (dkProofApp (.bvar 0)) (dkProofApp (.bvar 2)))
        (.pi (.pi (dkProofApp (.bvar 2)) (dkProofApp (.bvar 2)))
          (dkProofApp (dkEqApp (.const .dkBool) (.bvar 3) (.bvar 2))))))

/-- Repaired Holide 2 type of `Sym : Π α : type. Π x, y : term α. proof (eq α x y) →`
`proof (eq α y x)` (repairing `eq bool` to `eq α` in `main.tex:1310`). -/
abbrev dkSymTy : DkTerm :=
  .pi (.const .dkType)
    (.pi (dkTermApp (.bvar 0))
      (.pi (dkTermApp (.bvar 1))
        (.pi (dkProofApp (dkEqApp (.bvar 2) (.bvar 1) (.bvar 0)))
          (dkProofApp (dkEqApp (.bvar 3) (.bvar 1) (.bvar 2))))))

/-- Literal printed type of `Sym` at `main.tex:1310`:
`Π α : type. Π x, y : term α. proof (eq bool x y) → proof (eq bool y x)` (passing `bool`
instead of `α` to `eq`). -/
abbrev dkSymTyPrinted : DkTerm :=
  .pi (.const .dkType)
    (.pi (dkTermApp (.bvar 0))
      (.pi (dkTermApp (.bvar 1))
        (.pi (dkProofApp (dkEqApp (.const .dkBool) (.bvar 1) (.bvar 0)))
          (dkProofApp (dkEqApp (.const .dkBool) (.bvar 1) (.bvar 2))))))

/-- Holide 2 type of `Trans : Π α : type. Π x, y, z : term α.`
`proof (eq α x y) → proof (eq α y z) → proof (eq α x z)` (`main.tex:1311`). -/
abbrev dkTransTy : DkTerm :=
  .pi (.const .dkType)
    (.pi (dkTermApp (.bvar 0))
      (.pi (dkTermApp (.bvar 1))
        (.pi (dkTermApp (.bvar 2))
          (.pi (dkProofApp (dkEqApp (.bvar 3) (.bvar 2) (.bvar 1)))
            (.pi (dkProofApp (dkEqApp (.bvar 4) (.bvar 2) (.bvar 1)))
              (dkProofApp (dkEqApp (.bvar 5) (.bvar 4) (.bvar 2))))))))

/-- Holide 2 type of `ProveHyp : Π x, y : term bool. proof x → (proof x → proof y) → proof y`
(`main.tex:1313`). -/
abbrev dkProveHypTy : DkTerm :=
  .pi (dkTermApp (.const .dkBool))
    (.pi (dkTermApp (.const .dkBool))
      (.pi (dkProofApp (.bvar 1))
        (.pi (.pi (dkProofApp (.bvar 2)) (dkProofApp (.bvar 2)))
          (dkProofApp (.bvar 2)))))

private def tyOpFallbackName : TyOp → String
  | .bool => "bool"
  | .arrow => "arrow"
  | .custom n _ => n

mutual
  /-- Holide translation of HOL types `|A|` into Dedukti terms (`main.tex:1297`). -/
  def translateTy : Ty → DkTerm
    | .var α => .fvar (.tyVar α)
    | .app .bool [] => .const .dkBool
    | .app .arrow [A, B] => dkArrApp (translateTy A) (translateTy B)
    | .app (.custom name arity) args =>
      dkApps (.const (.dkCustomTyOp name arity)) (translateTyList args)
    | .app op args =>
      dkApps (.const (.dkCustomTyOp (tyOpFallbackName op) op.arity)) (translateTyList args)

  /-- List helper for `translateTy`. -/
  def translateTyList : List Ty → List DkTerm
    | [] => []
    | a :: as => translateTy a :: translateTyList as
end

/-- `translateTyList` agrees with `List.map translateTy`. -/
theorem translateTyList_eq_map (args : List Ty) :
    translateTyList args = args.map translateTy := by
  induction args with
  | nil => rfl
  | cons a as ih => simp [translateTyList, ih]

/-- Evaluation of `translateTy` on a type variable. -/
theorem translateTy_var (α : TyVar) : translateTy (.var α) = .fvar (.tyVar α) := by
  rw [translateTy]

/-- Evaluation of `translateTy` on `Ty.bool`. -/
theorem translateTy_bool : translateTy Ty.bool = .const .dkBool := by
  rw [translateTy]

/-- Evaluation of `translateTy` on `Ty.arrow A B`. -/
theorem translateTy_arrow (A B : Ty) :
    translateTy (Ty.arrow A B) = dkArrApp (translateTy A) (translateTy B) := by
  rw [translateTy]

/-- Evaluation of `translateTy` on a custom type operator application. -/
theorem translateTy_custom (name : String) (arity : Nat) (args : List Ty) :
    translateTy (.app (.custom name arity) args) =
      dkApps (.const (.dkCustomTyOp name arity)) (args.map translateTy) := by
  rw [translateTy, translateTyList_eq_map]

/-- Every translated HOL type has no loose de Bruijn indices. -/
theorem translateTy_closedAt (A : Ty) : (translateTy A).closedAt 0 = true := by
  refine Ty.ind (P := fun T => (translateTy T).closedAt 0 = true) ?_ ?_ A
  · intro α; simp [translateTy]
  · intro op args ih
    cases op with
    | bool =>
      cases args with
      | nil => simp [translateTy]
      | cons a as =>
        simp only [translateTy]
        refine dkApps_closedAt rfl ?_
        rw [translateTyList_eq_map]
        intro x hx
        rcases List.mem_map.mp hx with ⟨C, hC, rfl⟩
        exact ih C hC
    | arrow =>
      cases args with
      | nil => simp [translateTy, translateTyList]
      | cons a rest =>
        cases rest with
        | nil =>
          simp only [translateTy]
          refine dkApps_closedAt rfl ?_
          rw [translateTyList_eq_map]
          intro x hx
          rcases List.mem_map.mp hx with ⟨C, hC, rfl⟩
          exact ih C hC
        | cons b rest' =>
          cases rest' with
          | nil => simp [translateTy, ih a (by simp), ih b (by simp)]
          | cons c cs =>
            simp only [translateTy]
            refine dkApps_closedAt rfl ?_
            rw [translateTyList_eq_map]
            intro x hx
            rcases List.mem_map.mp hx with ⟨C, hC, rfl⟩
            exact ih C hC
    | custom name arity =>
      simp only [translateTy]
      refine dkApps_closedAt rfl ?_
      rw [translateTyList_eq_map]
      intro x hx
      rcases List.mem_map.mp hx with ⟨C, hC, rfl⟩
      exact ih C hC

/-- Holide Dedukti constant signature: `extV6 = false` contains only Holide 1 (OpenTheory v5)
constants, while `extV6 = true` adds `Sym`, `Trans`, and `ProveHyp` (`main.tex:1309-1314`). -/
@[expose] def holideSig (extV6 : Bool) : DkSig
  | .dkType => some .sortType
  | .dkTerm => some dkTermTy
  | .dkProof => some dkProofTy
  | .dkBool => some (.const .dkType)
  | .dkArr => some dkArrTy
  | .dkEq => some dkEqTy
  | .dkChoice => some dkChoiceTy
  | .dkCustomTyOp _ arity => some (dkCustomTyOpTy arity)
  | .dkCustomConst _ A => some (dkTermApp (translateTy A))
  | .dkRefl => some dkReflTy
  | .dkEqMp => some dkEqMpTy
  | .dkAbsThm => some dkAbsThmTy
  | .dkAppThm => some dkAppThmTy
  | .dkDeductAntisym => some dkDeductAntisymTy
  | .dkSym => if extV6 then some dkSymTy else none
  | .dkTrans => if extV6 then some dkTransTy else none
  | .dkProveHyp => if extV6 then some dkProveHypTy else none

/-- Every custom type operator signature `type → ... → type` is closed at depth 0. -/
theorem dkCustomTyOpTy_closedAt (n : Nat) : (dkCustomTyOpTy n).closedAt 0 = true := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp [dkCustomTyOpTy, DkTerm.closedAt_mono (Nat.zero_le 1) ih]

/-- Typing helper for `type : Type` in `holideSig`. -/
theorem dkHasType_type {extV6 : Bool} {fenv : DkFVarEnv} {Γ : DkCtx} :
    DkHasType (holideSig extV6) fenv Γ (.const .dkType) .sortType :=
  .const rfl rfl

/-- Typing helper for `term A : Type` in `holideSig`. -/
theorem dkHasType_term_app {extV6 : Bool} {fenv : DkFVarEnv} {Γ : DkCtx} {A : DkTerm}
    (hA : DkHasType (holideSig extV6) fenv Γ A (.const .dkType)) :
    DkHasType (holideSig extV6) fenv Γ (dkTermApp A) .sortType := by
  have h := DkHasType.app (.const (c := .dkTerm) rfl rfl) hA
  simpa [dkTermTy] using h

/-- Typing helper for `proof p : Type` in `holideSig`. -/
theorem dkHasType_proof_app {extV6 : Bool} {fenv : DkFVarEnv} {Γ : DkCtx} {p : DkTerm}
    (hp : DkHasType (holideSig extV6) fenv Γ p (dkTermApp (.const .dkBool))) :
    DkHasType (holideSig extV6) fenv Γ (dkProofApp p) .sortType := by
  have h := DkHasType.app (.const (c := .dkProof) rfl rfl) hp
  simpa [dkProofTy] using h

/-- Typing helper for `arr A B : type` in `holideSig`. -/
theorem dkHasType_arr_app {extV6 : Bool} {fenv : DkFVarEnv} {Γ : DkCtx} {A B : DkTerm}
    (hA : DkHasType (holideSig extV6) fenv Γ A (.const .dkType))
    (hB : DkHasType (holideSig extV6) fenv Γ B (.const .dkType)) :
    DkHasType (holideSig extV6) fenv Γ (dkArrApp A B) (.const .dkType) := by
  have h1 := DkHasType.app (.const (c := .dkArr) rfl rfl) hA
  have h2 := DkHasType.app (by simpa [dkArrTy] using h1) hB
  simpa using h2

/-- Typing helper for `eq A x y : term bool` in `holideSig`. -/
theorem dkHasType_eq_app {extV6 : Bool} {fenv : DkFVarEnv} {Γ : DkCtx} {A x y : DkTerm}
    (hA : DkHasType (holideSig extV6) fenv Γ A (.const .dkType))
    (hx : DkHasType (holideSig extV6) fenv Γ x (dkTermApp A))
    (hy : DkHasType (holideSig extV6) fenv Γ y (dkTermApp A)) :
    DkHasType (holideSig extV6) fenv Γ (dkEqApp A x y) (dkTermApp (.const .dkBool)) := by
  have h1 : DkHasType (holideSig extV6) fenv Γ (.app (.const .dkEq) A)
      (.pi (dkTermApp A) (.pi (dkTermApp (A.shift 1 0)) (dkTermApp (.const .dkBool)))) := by
    have hstep := DkHasType.app (.const (c := .dkEq) rfl rfl) hA
    simpa [dkEqTy] using hstep
  have h2 : DkHasType (holideSig extV6) fenv Γ (.app (.app (.const .dkEq) A) x)
      (.pi (dkTermApp A) (dkTermApp (.const .dkBool))) := by
    have hstep := DkHasType.app h1 hx
    simpa [DkTerm.substBVar_shift_cancel] using hstep
  have h3 := DkHasType.app h2 hy
  simpa using h3

/-- Typing helper for partially applied `eq A s : term (arr A bool)` via the Holide rewrite rule. -/
theorem dkHasType_eq_partial {extV6 : Bool} {fenv : DkFVarEnv} {Γ : DkCtx} {A s : DkTerm}
    (hA : DkHasType (holideSig extV6) fenv Γ A (.const .dkType))
    (hs : DkHasType (holideSig extV6) fenv Γ s (dkTermApp A)) :
    DkHasType (holideSig extV6) fenv Γ (.app (.app (.const .dkEq) A) s)
      (dkTermApp (dkArrApp A (.const .dkBool))) := by
  have h1 : DkHasType (holideSig extV6) fenv Γ (.app (.const .dkEq) A)
      (.pi (dkTermApp A) (.pi (dkTermApp (A.shift 1 0)) (dkTermApp (.const .dkBool)))) := by
    have hstep := DkHasType.app (.const (c := .dkEq) rfl rfl) hA
    simpa [dkEqTy] using hstep
  have h2 : DkHasType (holideSig extV6) fenv Γ (.app (.app (.const .dkEq) A) s)
      (.pi (dkTermApp A) (dkTermApp (.const .dkBool))) := by
    have hstep := DkHasType.app h1 hs
    simpa [DkTerm.substBVar_shift_cancel] using hstep
  have hty : DkHasType (holideSig extV6) fenv Γ (dkTermApp (dkArrApp A (.const .dkBool)))
      .sortType := dkHasType_term_app (dkHasType_arr_app hA (.const (c := .dkBool) rfl rfl))
  have hconv : DkConv (.pi (dkTermApp A) (dkTermApp (.const .dkBool)))
      (dkTermApp (dkArrApp A (.const .dkBool))) :=
    .symm _ _ (.rel _ _ (DkParRed.termArr (DkParRed.refl A) (DkParRed.refl (.const .dkBool))))
  exact .conv h2 hty (Or.inl rfl) hconv

/-- Typing helper for curried `eq A : term (arr A (arr A bool))` via the Holide rewrite rule. -/
theorem dkHasType_eq_curried {extV6 : Bool} {fenv : DkFVarEnv} {Γ : DkCtx} {A : DkTerm}
    (hA : DkHasType (holideSig extV6) fenv Γ A (.const .dkType)) :
    DkHasType (holideSig extV6) fenv Γ (.app (.const .dkEq) A)
      (dkTermApp (dkArrApp A (dkArrApp A (.const .dkBool)))) := by
  have h1 : DkHasType (holideSig extV6) fenv Γ (.app (.const .dkEq) A)
      (.pi (dkTermApp A) (.pi (dkTermApp (A.shift 1 0)) (dkTermApp (.const .dkBool)))) := by
    have hstep := DkHasType.app (.const (c := .dkEq) rfl rfl) hA
    simpa [dkEqTy] using hstep
  have hty : DkHasType (holideSig extV6) fenv Γ
      (dkTermApp (dkArrApp A (dkArrApp A (.const .dkBool)))) .sortType :=
    dkHasType_term_app (dkHasType_arr_app hA (dkHasType_arr_app hA (.const (c := .dkBool) rfl rfl)))
  have hstep1 : DkParRed (dkTermApp (dkArrApp A (dkArrApp A (.const .dkBool))))
      (.pi (dkTermApp A) (dkTermApp ((dkArrApp A (.const .dkBool)).shift 1 0))) :=
    .termArr (DkParRed.refl A) (DkParRed.refl _)
  have hstep2 : DkParRed (.pi (dkTermApp A) (dkTermApp (dkArrApp (A.shift 1 0) (.const .dkBool))))
      (.pi (dkTermApp A) (.pi (dkTermApp (A.shift 1 0)) (dkTermApp (.const .dkBool)))) :=
    .pi (DkParRed.refl _) (.termArr (DkParRed.refl _) (DkParRed.refl _))
  have hconv : DkConv (.pi (dkTermApp A) (.pi (dkTermApp (A.shift 1 0))
      (dkTermApp (.const .dkBool))))
      (dkTermApp (dkArrApp A (dkArrApp A (.const .dkBool)))) :=
    .symm _ _ (.trans _ _ _ (.rel _ _ hstep1) (.rel _ _ hstep2))
  exact .conv h1 hty (Or.inl rfl) hconv

/-- Typing helper for curried `choice A : term (arr (arr A bool) A)` via the Holide rewrite rule. -/
theorem dkHasType_choice_curried {extV6 : Bool} {fenv : DkFVarEnv} {Γ : DkCtx} {A : DkTerm}
    (hA : DkHasType (holideSig extV6) fenv Γ A (.const .dkType))
    (hAcl : A.closedAt 0 = true) :
    DkHasType (holideSig extV6) fenv Γ (.app (.const .dkChoice) A)
      (dkTermApp (dkArrApp (dkArrApp A (.const .dkBool)) A)) := by
  have hbool : DkHasType (holideSig extV6) fenv Γ (.const .dkBool) (.const .dkType) :=
    .const (c := .dkBool) rfl rfl
  have h1 : DkHasType (holideSig extV6) fenv Γ (.app (.const .dkChoice) A)
      (.pi (dkTermApp (dkArrApp A (.const .dkBool))) (dkTermApp (A.shift 1 0))) := by
    have hstep := DkHasType.app (.const (c := .dkChoice) rfl rfl) hA
    simpa [dkChoiceTy] using hstep
  have hcl : A.shift 1 0 = A := DkTerm.shift_eq_of_closedAt hAcl (Nat.zero_le 0)
  rw [hcl] at h1
  have hty := dkHasType_term_app (dkHasType_arr_app (dkHasType_arr_app hA hbool) hA)
  have hconv : DkConv (.pi (dkTermApp (dkArrApp A (.const .dkBool))) (dkTermApp A))
      (dkTermApp (dkArrApp (dkArrApp A (.const .dkBool)) A)) := by
    have hstep := DkParRed.termArr (DkParRed.refl (dkArrApp A (.const .dkBool))) (DkParRed.refl A)
    rw [hcl] at hstep
    exact .symm _ _ (.rel _ _ hstep)
  exact DkHasType.conv h1 hty (Or.inl rfl) hconv

/-- Typing helper for `Refl A t : proof (eq A t t)`. -/
theorem dkHasType_refl_app {extV6 : Bool} {fenv : DkFVarEnv} {Γ : DkCtx} {A t : DkTerm}
    (hA : DkHasType (holideSig extV6) fenv Γ A (.const .dkType))
    (ht : DkHasType (holideSig extV6) fenv Γ t (dkTermApp A)) :
    DkHasType (holideSig extV6) fenv Γ (dkApps (.const .dkRefl) [A, t])
      (dkProofApp (dkEqApp A t t)) := by
  have h1 : DkHasType (holideSig extV6) fenv Γ (.app (.const .dkRefl) A)
      (.pi (dkTermApp A) (dkProofApp (dkEqApp (A.shift 1 0) (.bvar 0) (.bvar 0)))) := by
    have hstep := DkHasType.app (.const (c := .dkRefl) rfl rfl) hA
    simpa [dkReflTy] using hstep
  have h2 := DkHasType.app h1 ht
  simpa [DkTerm.substBVar_shift_cancel] using h2

/-- Typing helper for `EqMp p q d1 d2 : proof q`. -/
theorem dkHasType_eqMp_app {extV6 : Bool} {fenv : DkFVarEnv} {Γ : DkCtx}
    {p q d1 d2 : DkTerm}
    (hp : DkHasType (holideSig extV6) fenv Γ p (dkTermApp (.const .dkBool)))
    (hq : DkHasType (holideSig extV6) fenv Γ q (dkTermApp (.const .dkBool)))
    (hd1 : DkHasType (holideSig extV6) fenv Γ d1 (dkProofApp p))
    (hd2 : DkHasType (holideSig extV6) fenv Γ d2 (dkProofApp (dkEqApp (.const .dkBool) p q))) :
    DkHasType (holideSig extV6) fenv Γ (dkApps (.const .dkEqMp) [p, q, d1, d2])
      (dkProofApp q) := by
  have h1 := DkHasType.app (.const (c := .dkEqMp) rfl rfl) hp
  have h2 := DkHasType.app (by simpa [dkEqMpTy] using h1) hq
  have h3 := DkHasType.app
    (by simpa [DkTerm.substBVar_shift_succ, DkTerm.substBVar_shift_cancel] using h2) hd1
  have h4 := DkHasType.app
    (by simpa [DkTerm.substBVar_shift_succ, DkTerm.substBVar_shift_cancel] using h3) hd2
  simpa [DkTerm.substBVar_shift_succ, DkTerm.substBVar_shift_cancel] using h4

/-- Typing helper for `AppThm A B f g x y d1 d2 : proof (eq B (f x) (g y))`. -/
theorem dkHasType_appThm_app {extV6 : Bool} {fenv : DkFVarEnv} {Γ : DkCtx}
    {A B f g x y d1 d2 : DkTerm}
    (hA : DkHasType (holideSig extV6) fenv Γ A (.const .dkType))
    (hB : DkHasType (holideSig extV6) fenv Γ B (.const .dkType))
    (hf : DkHasType (holideSig extV6) fenv Γ f (dkTermApp (dkArrApp A B)))
    (hg : DkHasType (holideSig extV6) fenv Γ g (dkTermApp (dkArrApp A B)))
    (hx : DkHasType (holideSig extV6) fenv Γ x (dkTermApp A))
    (hy : DkHasType (holideSig extV6) fenv Γ y (dkTermApp A))
    (hd1 : DkHasType (holideSig extV6) fenv Γ d1 (dkProofApp (dkEqApp (dkArrApp A B) f g)))
    (hd2 : DkHasType (holideSig extV6) fenv Γ d2 (dkProofApp (dkEqApp A x y))) :
    DkHasType (holideSig extV6) fenv Γ (dkApps (.const .dkAppThm) [A, B, f, g, x, y, d1, d2])
      (dkProofApp (dkEqApp B (.app f x) (.app g y))) := by
  have h1 := DkHasType.app (.const (c := .dkAppThm) rfl rfl) hA
  have h2 := DkHasType.app (by simpa [dkAppThmTy] using h1) hB
  have h3 := DkHasType.app
    (by simpa [DkTerm.substBVar_shift_succ, DkTerm.substBVar_shift_cancel] using h2) hf
  have h4 := DkHasType.app
    (by simpa [DkTerm.substBVar_shift_succ, DkTerm.substBVar_shift_cancel] using h3) hg
  have h5 := DkHasType.app
    (by simpa [DkTerm.substBVar_shift_succ, DkTerm.substBVar_shift_cancel] using h4) hx
  have h6 := DkHasType.app
    (by simpa [DkTerm.substBVar_shift_succ, DkTerm.substBVar_shift_cancel] using h5) hy
  have h7 := DkHasType.app
    (by simpa [DkTerm.substBVar_shift_succ, DkTerm.substBVar_shift_cancel] using h6) hd1
  have h8 := DkHasType.app
    (by simpa [DkTerm.substBVar_shift_succ, DkTerm.substBVar_shift_cancel] using h7) hd2
  simpa [DkTerm.substBVar_shift_succ, DkTerm.substBVar_shift_cancel] using h8

/-- Typing helper for `Sym A p q d : proof (eq A q p)` in `holideSig true`. -/
theorem dkHasType_sym_app {fenv : DkFVarEnv} {Γ : DkCtx} {A p q d : DkTerm}
    (hA : DkHasType (holideSig true) fenv Γ A (.const .dkType))
    (hp : DkHasType (holideSig true) fenv Γ p (dkTermApp A))
    (hq : DkHasType (holideSig true) fenv Γ q (dkTermApp A))
    (hd : DkHasType (holideSig true) fenv Γ d (dkProofApp (dkEqApp A p q))) :
    DkHasType (holideSig true) fenv Γ (dkApps (.const .dkSym) [A, p, q, d])
      (dkProofApp (dkEqApp A q p)) := by
  have h1 := DkHasType.app (.const (c := .dkSym) rfl rfl) hA
  have h2 := DkHasType.app (by simpa [dkSymTy] using h1) hp
  have h3 := DkHasType.app
    (by simpa [DkTerm.substBVar_shift_succ, DkTerm.substBVar_shift_cancel] using h2) hq
  have h4 := DkHasType.app
    (by simpa [DkTerm.substBVar_shift_succ, DkTerm.substBVar_shift_cancel] using h3) hd
  simpa [DkTerm.substBVar_shift_succ, DkTerm.substBVar_shift_cancel] using h4

/-- Typing helper for `Trans A s t u d1 d2 : proof (eq A s u)` in `holideSig true`. -/
theorem dkHasType_trans_app {fenv : DkFVarEnv} {Γ : DkCtx} {A s t u d1 d2 : DkTerm}
    (hA : DkHasType (holideSig true) fenv Γ A (.const .dkType))
    (hs : DkHasType (holideSig true) fenv Γ s (dkTermApp A))
    (ht : DkHasType (holideSig true) fenv Γ t (dkTermApp A))
    (hu : DkHasType (holideSig true) fenv Γ u (dkTermApp A))
    (hd1 : DkHasType (holideSig true) fenv Γ d1 (dkProofApp (dkEqApp A s t)))
    (hd2 : DkHasType (holideSig true) fenv Γ d2 (dkProofApp (dkEqApp A t u))) :
    DkHasType (holideSig true) fenv Γ (dkApps (.const .dkTrans) [A, s, t, u, d1, d2])
      (dkProofApp (dkEqApp A s u)) := by
  have h1 := DkHasType.app (.const (c := .dkTrans) rfl rfl) hA
  have h2 := DkHasType.app (by simpa [dkTransTy] using h1) hs
  have h3 := DkHasType.app
    (by simpa [DkTerm.substBVar_shift_succ, DkTerm.substBVar_shift_cancel] using h2) ht
  have h4 := DkHasType.app
    (by simpa [DkTerm.substBVar_shift_succ, DkTerm.substBVar_shift_cancel] using h3) hu
  have h5 := DkHasType.app
    (by simpa [DkTerm.substBVar_shift_succ, DkTerm.substBVar_shift_cancel] using h4) hd1
  have h6 := DkHasType.app
    (by simpa [DkTerm.substBVar_shift_succ, DkTerm.substBVar_shift_cancel] using h5) hd2
  simpa [DkTerm.substBVar_shift_succ, DkTerm.substBVar_shift_cancel] using h6

/-- Typing helper for `ProveHyp p q d1 f : proof q` in `holideSig true`. -/
theorem dkHasType_proveHyp_app {fenv : DkFVarEnv} {Γ : DkCtx} {p q d1 f : DkTerm}
    (hp : DkHasType (holideSig true) fenv Γ p (dkTermApp (.const .dkBool)))
    (hq : DkHasType (holideSig true) fenv Γ q (dkTermApp (.const .dkBool)))
    (hd1 : DkHasType (holideSig true) fenv Γ d1 (dkProofApp p))
    (hf : DkHasType (holideSig true) fenv Γ f (.pi (dkProofApp p) (dkProofApp (q.shift 1 0)))) :
    DkHasType (holideSig true) fenv Γ (dkApps (.const .dkProveHyp) [p, q, d1, f])
      (dkProofApp q) := by
  have h1 := DkHasType.app (.const (c := .dkProveHyp) rfl rfl) hp
  have h2 := DkHasType.app (by simpa [dkProveHypTy] using h1) hq
  have h3 := DkHasType.app
    (by simpa [DkTerm.substBVar_shift_succ, DkTerm.substBVar_shift_cancel] using h2) hd1
  have h4 := DkHasType.app
    (by simpa [DkTerm.substBVar_shift_succ, DkTerm.substBVar_shift_cancel] using h3) hf
  simpa [DkTerm.substBVar_shift_succ, DkTerm.substBVar_shift_cancel] using h4

private theorem dkBVar {dkSig : DkSig} {fenv : DkFVarEnv} {Γ : DkCtx} {k : Nat} {A B : DkTerm}
    (h1 : Γ[k]? = some A) (h2 : A.shift (k + 1) 0 = B) :
    DkHasType dkSig fenv Γ (.bvar k) B :=
  h2 ▸ .bvar h1

/-- Well-typedness of the repaired `Sym` signature `dkSymTy` in Dedukti (`main.tex:1310`). -/
theorem dkSymTy_wellTyped (extV6 : Bool) (fenv : DkFVarEnv) :
    DkHasType (holideSig extV6) fenv [] dkSymTy .sortType := by
  refine .pi dkHasType_type ?_ (Or.inl rfl)
  refine .pi (dkHasType_term_app (dkBVar (k := 0) rfl rfl)) ?_ (Or.inl rfl)
  refine .pi (dkHasType_term_app (dkBVar (k := 1) rfl rfl)) ?_ (Or.inl rfl)
  refine .pi (dkHasType_proof_app (dkHasType_eq_app (dkBVar (k := 2) rfl rfl)
    (dkBVar (k := 1) rfl rfl) (dkBVar (k := 0) rfl rfl))) ?_ (Or.inl rfl)
  exact dkHasType_proof_app (dkHasType_eq_app (dkBVar (k := 3) rfl rfl)
    (dkBVar (k := 1) rfl rfl) (dkBVar (k := 2) rfl rfl))

/-- Well-typedness of the `Trans` signature `dkTransTy` in Dedukti (`main.tex:1311`). -/
theorem dkTransTy_wellTyped (extV6 : Bool) (fenv : DkFVarEnv) :
    DkHasType (holideSig extV6) fenv [] dkTransTy .sortType := by
  refine .pi dkHasType_type ?_ (Or.inl rfl)
  refine .pi (dkHasType_term_app (dkBVar (k := 0) rfl rfl)) ?_ (Or.inl rfl)
  refine .pi (dkHasType_term_app (dkBVar (k := 1) rfl rfl)) ?_ (Or.inl rfl)
  refine .pi (dkHasType_term_app (dkBVar (k := 2) rfl rfl)) ?_ (Or.inl rfl)
  refine .pi (dkHasType_proof_app (dkHasType_eq_app (dkBVar (k := 3) rfl rfl)
    (dkBVar (k := 2) rfl rfl) (dkBVar (k := 1) rfl rfl))) ?_ (Or.inl rfl)
  refine .pi (dkHasType_proof_app (dkHasType_eq_app (dkBVar (k := 4) rfl rfl)
    (dkBVar (k := 2) rfl rfl) (dkBVar (k := 1) rfl rfl))) ?_ (Or.inl rfl)
  exact dkHasType_proof_app (dkHasType_eq_app (dkBVar (k := 5) rfl rfl)
    (dkBVar (k := 4) rfl rfl) (dkBVar (k := 2) rfl rfl))

/-- Well-typedness of the `ProveHyp` signature `dkProveHypTy` in Dedukti (`main.tex:1313`). -/
theorem dkProveHypTy_wellTyped (extV6 : Bool) (fenv : DkFVarEnv) :
    DkHasType (holideSig extV6) fenv [] dkProveHypTy .sortType := by
  have hbool : ∀ Γ, DkHasType (holideSig extV6) fenv Γ (dkTermApp (.const .dkBool)) .sortType :=
    fun _ => dkHasType_term_app (.const (c := .dkBool) rfl rfl)
  refine .pi (hbool _) ?_ (Or.inl rfl)
  refine .pi (hbool _) ?_ (Or.inl rfl)
  refine .pi (dkHasType_proof_app (dkBVar (k := 1) rfl rfl)) ?_ (Or.inl rfl)
  refine .pi (.pi (dkHasType_proof_app (dkBVar (k := 2) rfl rfl))
    (dkHasType_proof_app (dkBVar (k := 2) rfl rfl)) (Or.inl rfl)) ?_ (Or.inl rfl)
  exact dkHasType_proof_app (dkBVar (k := 2) rfl rfl)

/-- **Formalization Note 1 (Compiling Witness)**: The literal printed `Sym` type signature at
`main.tex:1310` (`Π α : type. Π x, y : term α. proof (eq bool x y) → proof (eq bool y x)`) is
ill-typed in Dedukti because `eq bool` expects arguments of type `term bool`, whereas `x : term α`
for a polymorphic type variable `α` is not convertible to `term bool`. -/
theorem printed_sym_ty_not_wellTyped (extV6 : Bool) (fenv : DkFVarEnv) :
    ¬ DkHasType (holideSig extV6) fenv [] dkSymTyPrinted .sortType := by
  intro h
  rcases h.pi_inv.2 with ⟨_, _, h1⟩
  rcases h1.pi_inv.2 with ⟨_, _, h2⟩
  rcases h2.pi_inv.2 with ⟨_, _, h3⟩
  have h4 := h3.pi_inv.1
  rcases h4.app_inv with ⟨_, _, _, heqxy, _⟩
  rcases heqxy.app_inv with ⟨_, _, heqx, _, _⟩
  rcases heqx.app_inv with ⟨Ax, Bx, heqBool, hxAx, _⟩
  rcases heqBool.app_inv with ⟨A0, B0, heqC, _, hconv0⟩
  rcases heqC.const_inv with ⟨Teq, hTeq, hconvEq⟩
  injection hTeq with hTeq'
  subst hTeq'
  rcases dkConv_pi_inj hconvEq with ⟨_, hB0⟩
  have hsub := dkConv_substBVar hB0 (.refl (.const .dkBool)) 0
  have hconv1 : DkConv (.pi (dkTermApp (.const .dkBool))
      (.pi (dkTermApp (.const .dkBool)) (dkTermApp (.const .dkBool)))) (.pi Ax Bx) := by
    have hsim : (DkTerm.pi (dkTermApp (.bvar 0))
        (DkTerm.pi (dkTermApp (.bvar 1)) (dkTermApp (.const .dkBool)))).substBVar 0
        (.const .dkBool) =
        .pi (dkTermApp (.const .dkBool))
          (.pi (dkTermApp (.const .dkBool)) (dkTermApp (.const .dkBool))) := rfl
    rw [← hsim]
    exact .trans _ _ _ hsub hconv0
  rcases dkConv_pi_inj hconv1 with ⟨hAxBool, _⟩
  rcases hxAx.bvar_inv with ⟨Tx, hTx, hconvTx⟩
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at hTx
  injection hTx with hTx'
  subst hTx'
  have hcontra : DkConv (dkTermApp (.bvar 2)) (dkTermApp (.const .dkBool)) :=
    .trans _ _ _ hconvTx (.symm _ _ hAxBool)
  exact not_dkConv_term_bvar_bool 2 hcontra

/-- Concrete free-variable environment with two distinct boolean HOL formulas `p` (`tmVar 0`) and
`q` (`tmVar 1`), a proof `d1` of `p` (`aux 0`), and a proof `d2` of `q` (`aux 1`). -/
@[expose] def proveHypCounterexampleEnv : DkFVarEnv
  | .tmVar 0 => some (dkTermApp (.const .dkBool))
  | .tmVar 1 => some (dkTermApp (.const .dkBool))
  | .aux 0 => some (dkProofApp (.fvar (.tmVar 0)))
  | .aux 1 => some (dkProofApp (.fvar (.tmVar 1)))
  | _ => none

/-- Literal printed translation of `proveHyp` from `main.tex:1304` on distinct formulas `p, q`:
`ProveHyp p q d1 (λ _ : proof q. d2)` (abstracting over `proof q` instead of `proof p`). -/
abbrev printedProveHypTerm : DkTerm :=
  dkApps (.const .dkProveHyp)
    [.fvar (.tmVar 0), .fvar (.tmVar 1), .fvar (.aux 0),
      .lam (dkProofApp (.fvar (.tmVar 1))) (.fvar (.aux 1))]

/-- Repaired translation of `proveHyp` (`main.tex:1304`) abstracting over `proof p`:
`ProveHyp p q d1 (λ _ : proof p. d2)`. -/
abbrev repairedProveHypTerm : DkTerm :=
  dkApps (.const .dkProveHyp)
    [.fvar (.tmVar 0), .fvar (.tmVar 1), .fvar (.aux 0),
      .lam (dkProofApp (.fvar (.tmVar 0))) (.fvar (.aux 1))]

/-- **Formalization Note 2 (Compiling Witness)**: The literal printed translation of `proveHyp` at
`main.tex:1304` (`ProveHyp |φ| |ψ| |D_1| (λ _ : proof |ψ|. |D_2|)`) is ill-typed in Dedukti for
distinct formulas `φ ≠ ψ` because `ProveHyp` expects `proof |φ| → proof |ψ|`, not
`proof |ψ| → proof |ψ|`. -/
theorem printed_proveHyp_term_not_wellTyped (T : DkTerm) :
    ¬ DkHasType (holideSig true) proveHypCounterexampleEnv [] printedProveHypTerm T := by
  intro h
  rcases h.app_inv with ⟨A4, B4, h3, hlam, _⟩
  rcases h3.app_inv with ⟨A3, B3, h2, _, hconv3⟩
  rcases h2.app_inv with ⟨A2, B2, h1, _, hconv2⟩
  rcases h1.app_inv with ⟨A1, B1, h0, _, hconv1⟩
  rcases h0.const_inv with ⟨Tph, hTph, hconv0⟩
  injection hTph with hTph'
  subst hTph'
  rcases dkConv_pi_inj hconv0 with ⟨_, hB1⟩
  have hc1 := dkConv_substBVar hB1 (.refl (.fvar (.tmVar 0))) 0
  have hc1' : DkConv (.pi (dkTermApp (.const .dkBool))
      (.pi (dkProofApp (.fvar (.tmVar 0)))
        (.pi (.pi (dkProofApp (.fvar (.tmVar 0))) (dkProofApp (.bvar 2)))
          (dkProofApp (.bvar 2))))) (.pi A2 B2) :=
    .trans _ _ _ hc1 hconv1
  rcases dkConv_pi_inj hc1' with ⟨_, hB2⟩
  have hc2 := dkConv_substBVar hB2 (.refl (.fvar (.tmVar 1))) 0
  have hc2' : DkConv (.pi (dkProofApp (.fvar (.tmVar 0)))
      (.pi (.pi (dkProofApp (.fvar (.tmVar 0))) (dkProofApp (.fvar (.tmVar 1))))
        (dkProofApp (.fvar (.tmVar 1))))) (.pi A3 B3) :=
    .trans _ _ _ hc2 hconv2
  rcases dkConv_pi_inj hc2' with ⟨_, hB3⟩
  have hc3 := dkConv_substBVar hB3 (.refl (.fvar (.aux 0))) 0
  have hc3' : DkConv (.pi (.pi (dkProofApp (.fvar (.tmVar 0))) (dkProofApp (.fvar (.tmVar 1))))
      (dkProofApp (.fvar (.tmVar 1)))) (.pi A4 B4) :=
    .trans _ _ _ hc3 hconv3
  rcases dkConv_pi_inj hc3' with ⟨hA4, _⟩
  rcases hlam.lam_inv with ⟨Blam, _, _, hconvLam⟩
  have hpi : DkConv (.pi (dkProofApp (.fvar (.tmVar 1))) Blam)
      (.pi (dkProofApp (.fvar (.tmVar 0))) (dkProofApp (.fvar (.tmVar 1)))) :=
    .trans _ _ _ hconvLam (.symm _ _ hA4)
  rcases dkConv_pi_inj hpi with ⟨hdom, _⟩
  exact not_dkConv_proof_fvar (fun h => by cases h) hdom

/-- Well-typedness of the repaired `proveHyp` translation `ProveHyp p q d1 (λ _ : proof p. d2)`. -/
theorem repaired_proveHyp_term_wellTyped :
    DkHasType (holideSig true) proveHypCounterexampleEnv []
      repairedProveHypTerm (dkProofApp (.fvar (.tmVar 1))) := by
  have hp : DkHasType (holideSig true) proveHypCounterexampleEnv []
      (.fvar (.tmVar 0)) (dkTermApp (.const .dkBool)) := .fvar rfl rfl
  have hq : DkHasType (holideSig true) proveHypCounterexampleEnv []
      (.fvar (.tmVar 1)) (dkTermApp (.const .dkBool)) := .fvar rfl rfl
  have hd1 : DkHasType (holideSig true) proveHypCounterexampleEnv []
      (.fvar (.aux 0)) (dkProofApp (.fvar (.tmVar 0))) := .fvar rfl rfl
  have hlam : DkHasType (holideSig true) proveHypCounterexampleEnv []
      (.lam (dkProofApp (.fvar (.tmVar 0))) (.fvar (.aux 1)))
      (.pi (dkProofApp (.fvar (.tmVar 0))) (dkProofApp (.fvar (.tmVar 1)))) :=
    .lam (dkHasType_proof_app hp) (.fvar rfl rfl)
  exact dkHasType_proveHyp_app hp hq hd1 hlam

/-- Explicit closed Dedukti implementation of `ProveHyp` strictly inside base Holide 1
(`λ x, y : term bool. λ d1 : proof x. λ f : proof x → proof y. f d1`). -/
abbrev dkProveHypDef : DkTerm :=
  .lam (dkTermApp (.const .dkBool))
    (.lam (dkTermApp (.const .dkBool))
      (.lam (dkProofApp (.bvar 1))
        (.lam (.pi (dkProofApp (.bvar 2)) (dkProofApp (.bvar 2)))
          (.app (.bvar 0) (.bvar 1)))))

/-- **Definability of `ProveHyp` in Base Holide 1**: `dkProveHypDef` inhabits `dkProveHypTy`
without any OpenTheory v6 constants (`extV6 = false`). -/
theorem dkProveHypDef_wellTyped (fenv : DkFVarEnv) :
    DkHasType (holideSig false) fenv [] dkProveHypDef dkProveHypTy := by
  have hbool : ∀ Γ, DkHasType (holideSig false) fenv Γ (dkTermApp (.const .dkBool)) .sortType :=
    fun _ => dkHasType_term_app (.const (c := .dkBool) rfl rfl)
  refine .lam (hbool _) (.lam (hbool _) (.lam (dkHasType_proof_app (dkBVar (k := 1) rfl rfl))
    (.lam (.pi (dkHasType_proof_app (dkBVar (k := 2) rfl rfl))
      (dkHasType_proof_app (dkBVar (k := 2) rfl rfl)) (Or.inl rfl)) ?_)))
  have hf : DkHasType (holideSig false) fenv
      [.pi (dkProofApp (.bvar 2)) (dkProofApp (.bvar 2)),
        dkProofApp (.bvar 1), dkTermApp (.const .dkBool), dkTermApp (.const .dkBool)]
      (.bvar 0) (.pi (dkProofApp (.bvar 3)) (dkProofApp (.bvar 3))) := dkBVar rfl rfl
  have hd1 : DkHasType (holideSig false) fenv
      [.pi (dkProofApp (.bvar 2)) (dkProofApp (.bvar 2)),
        dkProofApp (.bvar 1), dkTermApp (.const .dkBool), dkTermApp (.const .dkBool)]
      (.bvar 1) (dkProofApp (.bvar 3)) := dkBVar rfl rfl
  exact DkHasType.app hf hd1

/-- Explicit closed Dedukti implementation of `Trans` strictly inside base Holide 1
(`extV6 = false`), using `EqMp`, `AppThm`, and `Refl`. -/
abbrev dkTransDef : DkTerm :=
  .lam (.const .dkType)
    (.lam (dkTermApp (.bvar 0))
      (.lam (dkTermApp (.bvar 1))
        (.lam (dkTermApp (.bvar 2))
          (.lam (dkProofApp (dkEqApp (.bvar 3) (.bvar 2) (.bvar 1)))
            (.lam (dkProofApp (dkEqApp (.bvar 4) (.bvar 2) (.bvar 1)))
              (dkApps (.const .dkEqMp)
                [dkEqApp (.bvar 5) (.bvar 4) (.bvar 3),
                 dkEqApp (.bvar 5) (.bvar 4) (.bvar 2),
                 .bvar 1,
                 dkApps (.const .dkAppThm)
                   [.bvar 5, .const .dkBool,
                    .app (.app (.const .dkEq) (.bvar 5)) (.bvar 4),
                    .app (.app (.const .dkEq) (.bvar 5)) (.bvar 4),
                    .bvar 3, .bvar 2,
                    dkApps (.const .dkRefl)
                      [dkArrApp (.bvar 5) (.const .dkBool),
                       .app (.app (.const .dkEq) (.bvar 5)) (.bvar 4)],
                    .bvar 0]]))))))

/-- **Definability of `Trans` in Base Holide 1**: `dkTransDef` inhabits `dkTransTy` strictly inside
the base Holide 1 Dedukti signature (`extV6 = false`), using `EqMp`, `AppThm`, and `Refl`. -/
theorem dkTransDef_wellTyped (fenv : DkFVarEnv) :
    DkHasType (holideSig false) fenv [] dkTransDef dkTransTy := by
  refine .lam dkHasType_type ?_
  refine .lam (dkHasType_term_app (dkBVar (k := 0) rfl rfl)) ?_
  refine .lam (dkHasType_term_app (dkBVar (k := 1) rfl rfl)) ?_
  refine .lam (dkHasType_term_app (dkBVar (k := 2) rfl rfl)) ?_
  refine .lam (dkHasType_proof_app (dkHasType_eq_app (dkBVar (k := 3) rfl rfl)
    (dkBVar (k := 2) rfl rfl) (dkBVar (k := 1) rfl rfl))) ?_
  refine .lam (dkHasType_proof_app (dkHasType_eq_app (dkBVar (k := 4) rfl rfl)
    (dkBVar (k := 2) rfl rfl) (dkBVar (k := 1) rfl rfl))) ?_
  have hα : DkHasType (holideSig false) fenv
      [dkProofApp (dkEqApp (.bvar 4) (.bvar 2) (.bvar 1)),
        dkProofApp (dkEqApp (.bvar 3) (.bvar 2) (.bvar 1)),
        dkTermApp (.bvar 2), dkTermApp (.bvar 1), dkTermApp (.bvar 0), .const .dkType]
      (.bvar 5) (.const .dkType) := dkBVar rfl rfl
  have hs : DkHasType (holideSig false) fenv
      [dkProofApp (dkEqApp (.bvar 4) (.bvar 2) (.bvar 1)),
        dkProofApp (dkEqApp (.bvar 3) (.bvar 2) (.bvar 1)),
        dkTermApp (.bvar 2), dkTermApp (.bvar 1), dkTermApp (.bvar 0), .const .dkType]
      (.bvar 4) (dkTermApp (.bvar 5)) := dkBVar rfl rfl
  have ht : DkHasType (holideSig false) fenv
      [dkProofApp (dkEqApp (.bvar 4) (.bvar 2) (.bvar 1)),
        dkProofApp (dkEqApp (.bvar 3) (.bvar 2) (.bvar 1)),
        dkTermApp (.bvar 2), dkTermApp (.bvar 1), dkTermApp (.bvar 0), .const .dkType]
      (.bvar 3) (dkTermApp (.bvar 5)) := dkBVar rfl rfl
  have hu : DkHasType (holideSig false) fenv
      [dkProofApp (dkEqApp (.bvar 4) (.bvar 2) (.bvar 1)),
        dkProofApp (dkEqApp (.bvar 3) (.bvar 2) (.bvar 1)),
        dkTermApp (.bvar 2), dkTermApp (.bvar 1), dkTermApp (.bvar 0), .const .dkType]
      (.bvar 2) (dkTermApp (.bvar 5)) := dkBVar rfl rfl
  have hd1 : DkHasType (holideSig false) fenv
      [dkProofApp (dkEqApp (.bvar 4) (.bvar 2) (.bvar 1)),
        dkProofApp (dkEqApp (.bvar 3) (.bvar 2) (.bvar 1)),
        dkTermApp (.bvar 2), dkTermApp (.bvar 1), dkTermApp (.bvar 0), .const .dkType]
      (.bvar 1) (dkProofApp (dkEqApp (.bvar 5) (.bvar 4) (.bvar 3))) := dkBVar rfl rfl
  have hd2 : DkHasType (holideSig false) fenv
      [dkProofApp (dkEqApp (.bvar 4) (.bvar 2) (.bvar 1)),
        dkProofApp (dkEqApp (.bvar 3) (.bvar 2) (.bvar 1)),
        dkTermApp (.bvar 2), dkTermApp (.bvar 1), dkTermApp (.bvar 0), .const .dkType]
      (.bvar 0) (dkProofApp (dkEqApp (.bvar 5) (.bvar 3) (.bvar 2))) := dkBVar rfl rfl
  have hbool : DkHasType (holideSig false) fenv
      [dkProofApp (dkEqApp (.bvar 4) (.bvar 2) (.bvar 1)),
        dkProofApp (dkEqApp (.bvar 3) (.bvar 2) (.bvar 1)),
        dkTermApp (.bvar 2), dkTermApp (.bvar 1), dkTermApp (.bvar 0), .const .dkType]
      (.const .dkBool) (.const .dkType) := .const (c := .dkBool) rfl rfl
  have heqs := dkHasType_eq_partial hα hs
  have hrefl := dkHasType_refl_app (dkHasType_arr_app hα hbool) heqs
  have happ := dkHasType_appThm_app hα hbool heqs heqs ht hu hrefl hd2
  exact dkHasType_eqMp_app (dkHasType_eq_app hα hs ht) (dkHasType_eq_app hα hs hu) hd1 happ

/-- Explicit closed Dedukti implementation of `Sym` strictly inside base Holide 1 (`extV6 = false`)
using `EqMp`, `AppThm`, and `Refl`. -/
abbrev dkSymDef : DkTerm :=
  .lam (.const .dkType)
    (.lam (dkTermApp (.bvar 0))
      (.lam (dkTermApp (.bvar 1))
        (.lam (dkProofApp (dkEqApp (.bvar 2) (.bvar 1) (.bvar 0)))
          (dkApps (.const .dkEqMp)
            [dkEqApp (.bvar 3) (.bvar 2) (.bvar 2),
             dkEqApp (.bvar 3) (.bvar 1) (.bvar 2),
             dkApps (.const .dkRefl) [.bvar 3, .bvar 2],
             dkApps (.const .dkAppThm)
               [.bvar 3, .const .dkBool,
                .app (.app (.const .dkEq) (.bvar 3)) (.bvar 2),
                .app (.app (.const .dkEq) (.bvar 3)) (.bvar 1),
                .bvar 2, .bvar 2,
                dkApps (.const .dkAppThm)
                  [.bvar 3, dkArrApp (.bvar 3) (.const .dkBool),
                   .app (.const .dkEq) (.bvar 3),
                   .app (.const .dkEq) (.bvar 3),
                   .bvar 2, .bvar 1,
                   dkApps (.const .dkRefl)
                     [dkArrApp (.bvar 3) (dkArrApp (.bvar 3) (.const .dkBool)),
                      .app (.const .dkEq) (.bvar 3)],
                   .bvar 0],
                dkApps (.const .dkRefl) [.bvar 3, .bvar 2]]]))))

/-- **Definability of `Sym` in Base Holide 1**: `dkSymDef` inhabits `dkSymTy` strictly inside the
base Holide 1 Dedukti signature (`extV6 = false`), using `EqMp`, `AppThm`, and `Refl`. -/
theorem dkSymDef_wellTyped (fenv : DkFVarEnv) :
    DkHasType (holideSig false) fenv [] dkSymDef dkSymTy := by
  refine .lam dkHasType_type ?_
  refine .lam (dkHasType_term_app (dkBVar (k := 0) rfl rfl)) ?_
  refine .lam (dkHasType_term_app (dkBVar (k := 1) rfl rfl)) ?_
  refine .lam (dkHasType_proof_app (dkHasType_eq_app (dkBVar (k := 2) rfl rfl)
    (dkBVar (k := 1) rfl rfl) (dkBVar (k := 0) rfl rfl))) ?_
  have hα : DkHasType (holideSig false) fenv
      [dkProofApp (dkEqApp (.bvar 2) (.bvar 1) (.bvar 0)),
        dkTermApp (.bvar 1), dkTermApp (.bvar 0), .const .dkType]
      (.bvar 3) (.const .dkType) := dkBVar rfl rfl
  have hφ : DkHasType (holideSig false) fenv
      [dkProofApp (dkEqApp (.bvar 2) (.bvar 1) (.bvar 0)),
        dkTermApp (.bvar 1), dkTermApp (.bvar 0), .const .dkType]
      (.bvar 2) (dkTermApp (.bvar 3)) := dkBVar rfl rfl
  have hψ : DkHasType (holideSig false) fenv
      [dkProofApp (dkEqApp (.bvar 2) (.bvar 1) (.bvar 0)),
        dkTermApp (.bvar 1), dkTermApp (.bvar 0), .const .dkType]
      (.bvar 1) (dkTermApp (.bvar 3)) := dkBVar rfl rfl
  have hd : DkHasType (holideSig false) fenv
      [dkProofApp (dkEqApp (.bvar 2) (.bvar 1) (.bvar 0)),
        dkTermApp (.bvar 1), dkTermApp (.bvar 0), .const .dkType]
      (.bvar 0) (dkProofApp (dkEqApp (.bvar 3) (.bvar 2) (.bvar 1))) := dkBVar rfl rfl
  have hbool : DkHasType (holideSig false) fenv
      [dkProofApp (dkEqApp (.bvar 2) (.bvar 1) (.bvar 0)),
        dkTermApp (.bvar 1), dkTermApp (.bvar 0), .const .dkType]
      (.const .dkBool) (.const .dkType) := .const (c := .dkBool) rfl rfl
  have heqC := dkHasType_eq_curried hα
  have hArr1 := dkHasType_arr_app hα hbool
  have hArr2 := dkHasType_arr_app hα hArr1
  have hreflEq := dkHasType_refl_app hArr2 heqC
  have happ1 := dkHasType_appThm_app hα hArr1 heqC heqC hφ hψ hreflEq hd
  have hreflφ := dkHasType_refl_app hα hφ
  have happ2 := dkHasType_appThm_app hα hbool
    (dkHasType_eq_partial hα hφ) (dkHasType_eq_partial hα hψ) hφ hφ happ1 hreflφ
  exact dkHasType_eqMp_app (dkHasType_eq_app hα hφ hφ) (dkHasType_eq_app hα hψ hφ) hreflφ happ2

/-- Translated HOL types never mention Dedukti hypothesis variables `.hypVar φ`. -/
theorem translateTy_hasFVar_hypVar (φ : Tm) (A : Ty) :
    (translateTy A).hasFVar (.hypVar φ) = false := by
  refine Ty.ind (P := fun T => (translateTy T).hasFVar (.hypVar φ) = false) ?_ ?_ A
  · intro α; simp [translateTy]
  · intro op args ih
    cases op with
    | bool =>
      cases args with
      | nil => simp [translateTy]
      | cons a as =>
        simp only [translateTy, translateTyList_eq_map]
        refine dkApps_hasFVar rfl ?_
        intro x hx
        rcases List.mem_map.mp hx with ⟨C, hC, rfl⟩
        exact ih C hC
    | arrow =>
      cases args with
      | nil => simp [translateTy, translateTyList]
      | cons a rest =>
        cases rest with
        | nil =>
          simp only [translateTy, translateTyList_eq_map]
          refine dkApps_hasFVar rfl ?_
          intro x hx
          rcases List.mem_map.mp hx with ⟨C, hC, rfl⟩
          exact ih C hC
        | cons b rest' =>
          cases rest' with
          | nil => simp [translateTy, ih a (by simp), ih b (by simp)]
          | cons c cs =>
            simp only [translateTy, translateTyList_eq_map]
            refine dkApps_hasFVar rfl ?_
            intro x hx
            rcases List.mem_map.mp hx with ⟨C, hC, rfl⟩
            exact ih C hC
    | custom name arity =>
      rw [translateTy_custom]
      refine dkApps_hasFVar rfl ?_
      intro x hx
      rcases List.mem_map.mp hx with ⟨C, hC, rfl⟩
      exact ih C hC

/-- No constant signature in `holideSig` mentions a Dedukti hypothesis variable `.hypVar φ`. -/
theorem holideSig_hasFVar_hypVar (extV6 : Bool) (φ : Tm) (c : DkConst) (B : DkTerm)
    (h : holideSig extV6 c = some B) : B.hasFVar (.hypVar φ) = false := by
  have hCustom : ∀ n, (dkCustomTyOpTy n).hasFVar (.hypVar φ) = false := by
    intro n
    induction n with
    | zero => rfl
    | succ k ih => simp [dkCustomTyOpTy, ih]
  cases c with
  | dkCustomTyOp _ arity =>
    simp only [holideSig, Option.some.injEq] at h
    subst h
    exact hCustom arity
  | dkCustomConst _ A =>
    simp only [holideSig, Option.some.injEq] at h
    subst h
    simp [translateTy_hasFVar_hypVar]
  | dkSym =>
    cases extV6
    · simp [holideSig] at h
    · simp only [holideSig, ↓reduceIte, Option.some.injEq] at h; subst h; rfl
  | dkTrans =>
    cases extV6
    · simp [holideSig] at h
    · simp only [holideSig, ↓reduceIte, Option.some.injEq] at h; subst h; rfl
  | dkProveHyp =>
    cases extV6
    · simp [holideSig] at h
    · simp only [holideSig, ↓reduceIte, Option.some.injEq] at h; subst h; rfl
  | _ =>
    simp only [holideSig, Option.some.injEq] at h
    subst h
    rfl

end Papers.arxiv_2412_20947
