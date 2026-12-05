module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moritz Lichter, Benedikt Pago, "Limitations
   of Affine Integer Relaxations for Solving Constraint Satisfaction Problems",
   arXiv:2407.09097, https://arxiv.org/abs/2407.09097. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_09097.DatalogReduction
public import Papers.arxiv_2407_09097.RankLogicCFI
public import CslibFrontier.Logics.FirstOrder.Problems.Coloring
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases

/-!
# Datalog$^\cup$-Reduction from `CSP(ℤ_5^[3])` to `ThreeColorable` and Lemma 5.3

This module constructs an explicit quantifier-free positive Datalog$^\cup$-reduction from
`CSP(ℤ_5^[3])` to `Cslib.Logic.FO.graph.ThreeColorable`
(`datalogUnionReduces_cosetZ5_threeColorable`), and proves **Lemma 5.3**
(`lem_not_datalog_reducible`): `ThreeColorable` is not Datalog$^\cup$-reducible to
`CSP(OR_T[ℤ_2^[3], ℤ_3^[3]])`.
-/

namespace Papers.arxiv_2407_09097

open FirstOrder Language Structure Finset CategoryTheory
open Cslib.Logic Cslib.Logic.FO

/-! ### Private Construction of the Datalog$^\cup$-Reduction `CSP(ℤ_5^[3]) → 3COL` -/

/-- Convenience alias for the ternary `ℤ_5`-coset language. -/
private abbrev Z5Lang : Language.{0, 0} := CosetLang (Multiplicative (ZMod 5)) 3

/-- Canonical `Fin 5 → Multiplicative (ZMod 5)` embedding. -/
private def z5OfFin (a : Fin 5) : Multiplicative (ZMod 5) :=
  Multiplicative.ofAdd (a.1 : ZMod 5)

private theorem z5OfFin_bijective : Function.Bijective z5OfFin := by
  refine ⟨fun a b h ↦ ?_, fun y ↦ ?_⟩
  · have h1 := Multiplicative.ofAdd.injective h
    fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h1 (by decide)
  · refine ⟨⟨(Multiplicative.toAdd y).val, ZMod.val_lt _⟩, ?_⟩
    simp [z5OfFin]

/-- Sorts of the 3-colorability gadget encoding `CSP(ℤ_5^[3])` into `Language.graph`. -/
private inductive Z5Sort : Type
  | pal (c : Fin 3)
  | ind (a : Fin 5)
  | atMostOne (a b : Fin 5) (h : a < b) (side : Fin 2)
  | orMid (step : Fin 3) (role : Fin 3)
  | orFinal (side : Fin 2)
  | forb1 (a : Fin 5)
  | forb2 (a : Fin 2 → Fin 5) (side : Fin 2)
  | forb3 (a : Fin 3 → Fin 5) (role : Fin 5)
  deriving DecidableEq

private theorem finite_z5Sort : Finite Z5Sort := by
  let f : Z5Sort →
      Fin 3 ⊕ Fin 5 ⊕ (Fin 5 × Fin 5 × Fin 2) ⊕ (Fin 3 × Fin 3) ⊕ Fin 2 ⊕
      Fin 5 ⊕ ((Fin 2 → Fin 5) × Fin 2) ⊕ ((Fin 3 → Fin 5) × Fin 5) := fun
    | .pal c => .inl c
    | .ind a => .inr (.inl a)
    | .atMostOne a b _ s => .inr (.inr (.inl (a, b, s)))
    | .orMid st r => .inr (.inr (.inr (.inl (st, r))))
    | .orFinal s => .inr (.inr (.inr (.inr (.inl s))))
    | .forb1 a => .inr (.inr (.inr (.inr (.inr (.inl a)))))
    | .forb2 a s => .inr (.inr (.inr (.inr (.inr (.inr (.inl (a, s)))))))
    | .forb3 a r => .inr (.inr (.inr (.inr (.inr (.inr (.inr (a, r)))))))
  refine Finite.of_injective f fun x y h ↦ ?_
  cases x <;> cases y <;> simp_all [f]

/-- Intensional predicates for the 1-step positive Datalog reduction `CSP(ℤ_5^[3]) → 3COL`. -/
private inductive Z5IDB : Type
  | dom1
  | eq2
  | eq4
  | eq6
  | forb1 (a : Fin 5)
  | forb2 (a : Fin 2 → Fin 5)
  | forb3 (a : Fin 3 → Fin 5)
  deriving DecidableEq

private theorem finite_z5IDB : Finite Z5IDB := by
  let f : Z5IDB → Fin 4 ⊕ Fin 5 ⊕ (Fin 2 → Fin 5) ⊕ (Fin 3 → Fin 5) := fun
    | .dom1 => .inl 0
    | .eq2 => .inl 1
    | .eq4 => .inl 2
    | .eq6 => .inl 3
    | .forb1 a => .inr (.inl a)
    | .forb2 a => .inr (.inr (.inl a))
    | .forb3 a => .inr (.inr (.inr a))
  refine Finite.of_injective f fun x y h ↦ ?_
  cases x <;> cases y <;> simp [f] at h <;> subst_vars <;> rfl

private def z5IDBArity : Z5IDB → ℕ
  | .dom1 => 1
  | .eq2 => 2
  | .eq4 => 4
  | .eq6 => 6
  | .forb1 _ => 1
  | .forb2 _ => 2
  | .forb3 _ => 3

private def z5SortDom : Z5Sort → Z5IDB
  | .pal _ => .dom1
  | .ind _ => .dom1
  | .atMostOne _ _ _ _ => .dom1
  | .orMid _ _ => .dom1
  | .orFinal _ => .dom1
  | .forb1 a => .forb1 a
  | .forb2 a _ => .forb2 a
  | .forb3 a _ => .forb3 a

private theorem finite_z5Rel (r : ℕ) : Finite (Z5Lang.Relations r) := by
  classical
  let f : Z5Lang.Relations r → Set (Fin r → Multiplicative (ZMod 5)) := fun R ↦ R.1
  exact Finite.of_injective f fun R₁ R₂ h ↦ Subtype.ext h

@[instance_reducible]
private noncomputable def z5SortFintype : Fintype Z5Sort := @Fintype.ofFinite _ finite_z5Sort
@[instance_reducible]
private noncomputable def z5IDBFintype : Fintype Z5IDB := @Fintype.ofFinite _ finite_z5IDB
@[instance_reducible]
private noncomputable def z5RelFintype (r : ℕ) : Fintype (Z5Lang.Relations r) :=
  @Fintype.ofFinite _ (finite_z5Rel r)

private noncomputable def z5eS : Z5Sort ≃ Fin (@Fintype.card Z5Sort z5SortFintype) :=
  @Fintype.equivFin Z5Sort z5SortFintype

private noncomputable def z5eI : Z5IDB ≃ Fin (@Fintype.card Z5IDB z5IDBFintype) :=
  @Fintype.equivFin Z5IDB z5IDBFintype

private noncomputable def z5Ar : Fin (@Fintype.card Z5IDB z5IDBFintype) → ℕ :=
  fun p ↦ z5IDBArity (z5eI.symm p)

private noncomputable def z5SDom :
    Fin (@Fintype.card Z5Sort z5SortFintype) → Fin (@Fintype.card Z5IDB z5IDBFintype) :=
  fun s ↦ z5eI (z5SortDom (z5eS.symm s))

private theorem z5Ar_eI (p : Z5IDB) : z5Ar (z5eI p) = z5IDBArity p := by
  simp [z5Ar]

private theorem z5SDom_eS (s : Z5Sort) : z5SDom (z5eS s) = z5eI (z5SortDom s) := by
  simp [z5SDom]

private theorem z5Ar_sDom_symm {sIdx : Fin (@Fintype.card Z5Sort z5SortFintype)} {s : Z5Sort}
    (h : z5eS.symm sIdx = s) : z5Ar (z5SDom sIdx) = z5IDBArity (z5SortDom s) := by
  simp [z5SDom, z5Ar, h]

private noncomputable def z5MkRule (p : Z5IDB) (nv : ℕ) (hargs : Fin (z5IDBArity p) → Fin nv)
    (body : List (DatalogAtom Z5Lang (@Fintype.card Z5IDB z5IDBFintype) z5Ar nv)) :
    DatalogRule Z5Lang (@Fintype.card Z5IDB z5IDBFintype) z5Ar where
  headPred := z5eI p
  numVars := nv
  headArgs := fun i ↦ hargs (Fin.cast (z5Ar_eI p) i)
  body := body

private noncomputable def z5BaseRules :
    List (DatalogRule Z5Lang (@Fintype.card Z5IDB z5IDBFintype) z5Ar) :=
  [ z5MkRule .dom1 1 ![0] [],
    z5MkRule .eq2 1 ![0, 0] [],
    z5MkRule .eq4 2 ![0, 1, 0, 1] [],
    z5MkRule .eq6 3 ![0, 1, 2, 0, 1, 2] [] ]

private noncomputable def z5Forb1Rules :
    List (DatalogRule Z5Lang (@Fintype.card Z5IDB z5IDBFintype) z5Ar) := by
  classical
  let _ : Fintype (Z5Lang.Relations 1) := z5RelFintype 1
  exact (Finset.univ : Finset (Fin 5)).toList.flatMap fun a ↦
    ((Finset.univ : Finset (Z5Lang.Relations 1)).toList.filter
        (fun R ↦ decide ((fun _ : Fin 1 ↦ z5OfFin a) ∉ R.1))).map fun R ↦
      z5MkRule (.forb1 a) 1 ![0] [.edb R ![0] ]

private noncomputable def z5Forb2Rules :
    List (DatalogRule Z5Lang (@Fintype.card Z5IDB z5IDBFintype) z5Ar) := by
  classical
  let _ : Fintype (Z5Lang.Relations 2) := z5RelFintype 2
  exact (Finset.univ : Finset (Fin 2 → Fin 5)).toList.flatMap fun a ↦
    ((Finset.univ : Finset (Z5Lang.Relations 2)).toList.filter
        (fun R ↦ decide ((fun j ↦ z5OfFin (a j)) ∉ R.1))).map fun R ↦
      z5MkRule (.forb2 a) 2 ![0, 1] [.edb R ![0, 1] ]

private noncomputable def z5Forb3Rules :
    List (DatalogRule Z5Lang (@Fintype.card Z5IDB z5IDBFintype) z5Ar) := by
  classical
  let _ : Fintype (Z5Lang.Relations 3) := z5RelFintype 3
  exact (Finset.univ : Finset (Fin 3 → Fin 5)).toList.flatMap fun a ↦
    ((Finset.univ : Finset (Z5Lang.Relations 3)).toList.filter
        (fun R ↦ decide ((fun j ↦ z5OfFin (a j)) ∉ R.1))).map fun R ↦
      z5MkRule (.forb3 a) 3 ![0, 1, 2] [.edb R ![0, 1, 2] ]

private noncomputable abbrev z5Prog : DatalogProg Z5Lang where
  numIDB := @Fintype.card Z5IDB z5IDBFintype
  idbArity := z5Ar
  rules := z5BaseRules ++ z5Forb1Rules ++ z5Forb2Rules ++ z5Forb3Rules

private noncomputable def z5MkAllEdge (s₁ s₂ : Z5Sort)
    (h1 : z5IDBArity (z5SortDom s₁) = 1) :
    DatalogRelClause z5Prog.numIDB z5Prog.idbArity (@Fintype.card Z5Sort z5SortFintype) z5SDom 2
    where
  sorts := ![z5eS s₁, z5eS s₂]
  pred := z5eI .dom1
  proj := fun _ ↦ ⟨0, ⟨0, by simp [z5SDom, z5Ar, h1]⟩⟩

private noncomputable def z5MkEq1Edge (s₁ s₂ : Z5Sort)
    (h1 : z5IDBArity (z5SortDom s₁) = 1) (h2 : z5IDBArity (z5SortDom s₂) = 1) :
    DatalogRelClause z5Prog.numIDB z5Prog.idbArity (@Fintype.card Z5Sort z5SortFintype) z5SDom 2
    where
  sorts := ![z5eS s₁, z5eS s₂]
  pred := z5eI .eq2
  proj := fun i ↦
    match (Fin.cast (by simp [z5Ar, z5IDBArity]) i : Fin 2) with
    | 0 => ⟨0, ⟨0, by simp [z5SDom, z5Ar, h1]⟩⟩
    | 1 => ⟨1, ⟨0, by simp [z5SDom, z5Ar, h2]⟩⟩

private noncomputable def z5MkEq2Self (s₁ s₂ : Z5Sort)
    (h1 : z5IDBArity (z5SortDom s₁) = 2) (h2 : z5IDBArity (z5SortDom s₂) = 2) :
    DatalogRelClause z5Prog.numIDB z5Prog.idbArity (@Fintype.card Z5Sort z5SortFintype) z5SDom 2
    where
  sorts := ![z5eS s₁, z5eS s₂]
  pred := z5eI .eq4
  proj := fun i ↦
    match (Fin.cast (by simp [z5Ar, z5IDBArity]) i : Fin 4) with
    | 0 => ⟨0, ⟨0, by simp [z5SDom, z5Ar, h1]⟩⟩
    | 1 => ⟨0, ⟨1, by simp [z5SDom, z5Ar, h1]⟩⟩
    | 2 => ⟨1, ⟨0, by simp [z5SDom, z5Ar, h2]⟩⟩
    | 3 => ⟨1, ⟨1, by simp [z5SDom, z5Ar, h2]⟩⟩

private noncomputable def z5MkEq2To1 (s₁ s₂ : Z5Sort) (j : Fin 2)
    (h1 : z5IDBArity (z5SortDom s₁) = 2) (h2 : z5IDBArity (z5SortDom s₂) = 1) :
    DatalogRelClause z5Prog.numIDB z5Prog.idbArity (@Fintype.card Z5Sort z5SortFintype) z5SDom 2
    where
  sorts := ![z5eS s₁, z5eS s₂]
  pred := z5eI .eq2
  proj := fun i ↦
    match (Fin.cast (by simp [z5Ar, z5IDBArity]) i : Fin 2) with
    | 0 => ⟨0, ⟨j.1, by
        change j.1 < z5Ar (z5SDom (z5eS s₁)); rw [z5SDom_eS, z5Ar_eI, h1]; exact j.2⟩⟩
    | 1 => ⟨1, ⟨0, by simp [z5SDom, z5Ar, h2]⟩⟩

private noncomputable def z5MkEq3Self (s₁ s₂ : Z5Sort)
    (h1 : z5IDBArity (z5SortDom s₁) = 3) (h2 : z5IDBArity (z5SortDom s₂) = 3) :
    DatalogRelClause z5Prog.numIDB z5Prog.idbArity (@Fintype.card Z5Sort z5SortFintype) z5SDom 2
    where
  sorts := ![z5eS s₁, z5eS s₂]
  pred := z5eI .eq6
  proj := fun i ↦
    match (Fin.cast (by simp [z5Ar, z5IDBArity]) i : Fin 6) with
    | 0 => ⟨0, ⟨0, by simp [z5SDom, z5Ar, h1]⟩⟩
    | 1 => ⟨0, ⟨1, by simp [z5SDom, z5Ar, h1]⟩⟩
    | 2 => ⟨0, ⟨2, by simp [z5SDom, z5Ar, h1]⟩⟩
    | 3 => ⟨1, ⟨0, by simp [z5SDom, z5Ar, h2]⟩⟩
    | 4 => ⟨1, ⟨1, by simp [z5SDom, z5Ar, h2]⟩⟩
    | 5 => ⟨1, ⟨2, by simp [z5SDom, z5Ar, h2]⟩⟩

private noncomputable def z5MkEq3To1 (s₁ s₂ : Z5Sort) (j : Fin 3)
    (h1 : z5IDBArity (z5SortDom s₁) = 3) (h2 : z5IDBArity (z5SortDom s₂) = 1) :
    DatalogRelClause z5Prog.numIDB z5Prog.idbArity (@Fintype.card Z5Sort z5SortFintype) z5SDom 2
    where
  sorts := ![z5eS s₁, z5eS s₂]
  pred := z5eI .eq2
  proj := fun i ↦
    match (Fin.cast (by simp [z5Ar, z5IDBArity]) i : Fin 2) with
    | 0 => ⟨0, ⟨j.1, by
        change j.1 < z5Ar (z5SDom (z5eS s₁)); rw [z5SDom_eS, z5Ar_eI, h1]; exact j.2⟩⟩
    | 1 => ⟨1, ⟨0, by simp [z5SDom, z5Ar, h2]⟩⟩

private def z5OrInput1 : Fin 3 → Z5Sort
  | 0 => .ind 0
  | 1 => .orMid 0 2
  | 2 => .orMid 1 2

private def z5OrInput2 : Fin 3 → Z5Sort
  | 0 => .ind 1
  | 1 => .ind 2
  | 2 => .ind 3

private theorem z5OrInput1_ar (s : Fin 3) : z5IDBArity (z5SortDom (z5OrInput1 s)) = 1 := by
  fin_cases s <;> rfl

private theorem z5OrInput2_ar (s : Fin 3) : z5IDBArity (z5SortDom (z5OrInput2 s)) = 1 := by
  fin_cases s <;> rfl

private noncomputable def z5PalEdges :
    List (DatalogRelClause z5Prog.numIDB z5Prog.idbArity (@Fintype.card Z5Sort z5SortFintype)
      z5SDom 2) :=
  [ z5MkAllEdge (.pal 0) (.pal 1) rfl,
    z5MkAllEdge (.pal 0) (.pal 2) rfl,
    z5MkAllEdge (.pal 1) (.pal 2) rfl ]

private noncomputable def z5IndEdges :
    List (DatalogRelClause z5Prog.numIDB z5Prog.idbArity (@Fintype.card Z5Sort z5SortFintype)
      z5SDom 2) :=
  (List.finRange 5).map fun a ↦ z5MkEq1Edge (.ind a) (.pal 2) rfl rfl

private noncomputable def z5AtMostOneEdges :
    List (DatalogRelClause z5Prog.numIDB z5Prog.idbArity (@Fintype.card Z5Sort z5SortFintype)
      z5SDom 2) :=
  (List.finRange 5).flatMap fun a ↦
    (List.finRange 5).flatMap fun b ↦
      if h : a < b then
        [ z5MkEq1Edge (.atMostOne a b h 0) (.atMostOne a b h 1) rfl rfl,
          z5MkEq1Edge (.atMostOne a b h 0) (.pal 1) rfl rfl,
          z5MkEq1Edge (.atMostOne a b h 1) (.pal 1) rfl rfl,
          z5MkEq1Edge (.ind a) (.atMostOne a b h 0) rfl rfl,
          z5MkEq1Edge (.ind b) (.atMostOne a b h 1) rfl rfl ]
      else []

private noncomputable def z5OrMidEdges :
    List (DatalogRelClause z5Prog.numIDB z5Prog.idbArity (@Fintype.card Z5Sort z5SortFintype)
      z5SDom 2) :=
  (List.finRange 3).flatMap fun s ↦
    [ z5MkEq1Edge (.orMid s 0) (.orMid s 1) rfl rfl,
      z5MkEq1Edge (.orMid s 1) (.orMid s 2) rfl rfl,
      z5MkEq1Edge (.orMid s 2) (.orMid s 0) rfl rfl,
      z5MkEq1Edge (.orMid s 2) (.pal 2) rfl rfl,
      z5MkEq1Edge (z5OrInput1 s) (.orMid s 0) (z5OrInput1_ar s) rfl,
      z5MkEq1Edge (z5OrInput2 s) (.orMid s 1) (z5OrInput2_ar s) rfl ]

private noncomputable def z5OrFinalEdges :
    List (DatalogRelClause z5Prog.numIDB z5Prog.idbArity (@Fintype.card Z5Sort z5SortFintype)
      z5SDom 2) :=
  [ z5MkEq1Edge (.orFinal 0) (.orFinal 1) rfl rfl,
    z5MkEq1Edge (.orFinal 0) (.pal 0) rfl rfl,
    z5MkEq1Edge (.orFinal 1) (.pal 0) rfl rfl,
    z5MkEq1Edge (.orMid 2 2) (.orFinal 0) rfl rfl,
    z5MkEq1Edge (.ind 4) (.orFinal 1) rfl rfl ]

private noncomputable def z5Forb1Edges :
    List (DatalogRelClause z5Prog.numIDB z5Prog.idbArity (@Fintype.card Z5Sort z5SortFintype)
      z5SDom 2) :=
  (List.finRange 5).flatMap fun a ↦
    [ z5MkEq1Edge (.forb1 a) (.pal 1) rfl rfl,
      z5MkEq1Edge (.forb1 a) (.pal 2) rfl rfl,
      z5MkEq1Edge (.forb1 a) (.ind a) rfl rfl ]

private noncomputable def z5Forb2Edges :
    List (DatalogRelClause z5Prog.numIDB z5Prog.idbArity (@Fintype.card Z5Sort z5SortFintype)
      z5SDom 2) :=
  (Finset.univ : Finset (Fin 2 → Fin 5)).toList.flatMap fun a ↦
    [ z5MkEq2Self (.forb2 a 0) (.forb2 a 1) rfl rfl,
      z5MkEq2To1 (.forb2 a 0) (.pal 1) 0 rfl rfl,
      z5MkEq2To1 (.forb2 a 1) (.pal 1) 1 rfl rfl,
      z5MkEq2To1 (.forb2 a 0) (.ind (a 0)) 0 rfl rfl,
      z5MkEq2To1 (.forb2 a 1) (.ind (a 1)) 1 rfl rfl ]

private noncomputable def z5Forb3Edges :
    List (DatalogRelClause z5Prog.numIDB z5Prog.idbArity (@Fintype.card Z5Sort z5SortFintype)
      z5SDom 2) :=
  (Finset.univ : Finset (Fin 3 → Fin 5)).toList.flatMap fun a ↦
    [ z5MkEq3Self (.forb3 a 0) (.forb3 a 1) rfl rfl,
      z5MkEq3Self (.forb3 a 1) (.forb3 a 2) rfl rfl,
      z5MkEq3Self (.forb3 a 2) (.forb3 a 0) rfl rfl,
      z5MkEq3To1 (.forb3 a 2) (.pal 2) 0 rfl rfl,
      z5MkEq3To1 (.forb3 a 0) (.ind (a 0)) 0 rfl rfl,
      z5MkEq3To1 (.forb3 a 1) (.ind (a 1)) 1 rfl rfl,
      z5MkEq3Self (.forb3 a 3) (.forb3 a 4) rfl rfl,
      z5MkEq3To1 (.forb3 a 3) (.pal 1) 0 rfl rfl,
      z5MkEq3To1 (.forb3 a 4) (.pal 1) 2 rfl rfl,
      z5MkEq3Self (.forb3 a 2) (.forb3 a 3) rfl rfl,
      z5MkEq3To1 (.forb3 a 4) (.ind (a 2)) 2 rfl rfl ]

private noncomputable def z5AdjClauses :
    List (DatalogRelClause z5Prog.numIDB z5Prog.idbArity (@Fintype.card Z5Sort z5SortFintype)
      z5SDom 2) :=
  z5PalEdges ++ z5IndEdges ++ z5AtMostOneEdges ++ z5OrMidEdges ++ z5OrFinalEdges ++
    z5Forb1Edges ++ z5Forb2Edges ++ z5Forb3Edges

/-- Explicit positive quantifier-free Datalog$^\cup$-interpretation from `CSP(ℤ_5^[3])` to
`ThreeColorable`. -/
private noncomputable def z5ToThreeColInterp : DatalogUnionInterp Z5Lang Language.graph where
  prog := z5Prog
  numSorts := @Fintype.card Z5Sort z5SortFintype
  sortDom := z5SDom
  relClauses := fun {r} R ↦
    match r, R with
    | 2, .adj => z5AdjClauses

private theorem mem_z5AdjClauses_iff
    {c : DatalogRelClause z5Prog.numIDB z5Prog.idbArity (@Fintype.card Z5Sort z5SortFintype)
      z5SDom 2} :
    c ∈ z5AdjClauses ↔
      c ∈ z5PalEdges ∨ c ∈ z5IndEdges ∨ c ∈ z5AtMostOneEdges ∨ c ∈ z5OrMidEdges ∨
      c ∈ z5OrFinalEdges ∨ c ∈ z5Forb1Edges ∨ c ∈ z5Forb2Edges ∨ c ∈ z5Forb3Edges := by
  change c ∈ ((((((z5PalEdges ++ z5IndEdges) ++ z5AtMostOneEdges) ++ z5OrMidEdges) ++
    z5OrFinalEdges) ++ z5Forb1Edges) ++ z5Forb2Edges) ++ z5Forb3Edges ↔ _
  simp only [List.mem_append, or_assoc]

/-! ### Exact Evaluation Lemmas for `z5Prog` -/

private theorem mem_z5Prog_rules_iff
    {r : DatalogRule Z5Lang (@Fintype.card Z5IDB z5IDBFintype) z5Ar} :
    r ∈ z5Prog.rules ↔
      r = z5MkRule .dom1 1 ![0] [] ∨ r = z5MkRule .eq2 1 ![0, 0] [] ∨
      r = z5MkRule .eq4 2 ![0, 1, 0, 1] [] ∨ r = z5MkRule .eq6 3 ![0, 1, 2, 0, 1, 2] [] ∨
      (∃ (a : Fin 5) (R : Z5Lang.Relations 1), (fun _ : Fin 1 ↦ z5OfFin a) ∉ R.1 ∧
        r = z5MkRule (.forb1 a) 1 ![0] [.edb R ![0] ]) ∨
      (∃ (a : Fin 2 → Fin 5) (R : Z5Lang.Relations 2), (fun j ↦ z5OfFin (a j)) ∉ R.1 ∧
        r = z5MkRule (.forb2 a) 2 ![0, 1] [.edb R ![0, 1] ]) ∨
      (∃ (a : Fin 3 → Fin 5) (R : Z5Lang.Relations 3), (fun j ↦ z5OfFin (a j)) ∉ R.1 ∧
        r = z5MkRule (.forb3 a) 3 ![0, 1, 2] [.edb R ![0, 1, 2] ]) := by
  have hb : r ∈ z5BaseRules ↔
      r = z5MkRule .dom1 1 ![0] [] ∨ r = z5MkRule .eq2 1 ![0, 0] [] ∨
      r = z5MkRule .eq4 2 ![0, 1, 0, 1] [] ∨ r = z5MkRule .eq6 3 ![0, 1, 2, 0, 1, 2] [] := by
    simp [z5BaseRules]
  have hf1 : r ∈ z5Forb1Rules ↔
      ∃ (a : Fin 5) (R : Z5Lang.Relations 1), (fun _ : Fin 1 ↦ z5OfFin a) ∉ R.1 ∧
        r = z5MkRule (.forb1 a) 1 ![0] [.edb R ![0] ] := by
    simp only [z5Forb1Rules, List.mem_flatMap, List.mem_map, List.mem_filter, Finset.mem_toList,
      Finset.mem_univ, true_and, decide_eq_true_eq]
    exact exists_congr fun a ↦ exists_congr fun R ↦ and_congr Iff.rfl eq_comm
  have hf2 : r ∈ z5Forb2Rules ↔
      ∃ (a : Fin 2 → Fin 5) (R : Z5Lang.Relations 2), (fun j ↦ z5OfFin (a j)) ∉ R.1 ∧
        r = z5MkRule (.forb2 a) 2 ![0, 1] [.edb R ![0, 1] ] := by
    simp only [z5Forb2Rules, List.mem_flatMap, List.mem_map, List.mem_filter, Finset.mem_toList,
      Finset.mem_univ, true_and, decide_eq_true_eq]
    exact exists_congr fun a ↦ exists_congr fun R ↦ and_congr Iff.rfl eq_comm
  have hf3 : r ∈ z5Forb3Rules ↔
      ∃ (a : Fin 3 → Fin 5) (R : Z5Lang.Relations 3), (fun j ↦ z5OfFin (a j)) ∉ R.1 ∧
        r = z5MkRule (.forb3 a) 3 ![0, 1, 2] [.edb R ![0, 1, 2] ] := by
    simp only [z5Forb3Rules, List.mem_flatMap, List.mem_map, List.mem_filter, Finset.mem_toList,
      Finset.mem_univ, true_and, decide_eq_true_eq]
    exact exists_congr fun a ↦ exists_congr fun R ↦ and_congr Iff.rfl eq_comm
  change r ∈ ((z5BaseRules ++ z5Forb1Rules) ++ z5Forb2Rules) ++ z5Forb3Rules ↔ _
  simp only [List.mem_append, hb, hf1, hf2, hf3, or_assoc]

private theorem z5Prog_eval_dom1 (B : Type) [Z5Lang.Structure B]
    (t : Fin (z5Prog.idbArity (z5eI .dom1)) → B) :
    t ∈ z5Prog.eval B (z5eI .dom1) := by
  have h1 : 1 = z5Prog.idbArity (z5eI .dom1) := (z5Ar_eI .dom1).symm
  refine ⟨1, Or.inr ⟨z5MkRule .dom1 1 ![0] [], mem_z5Prog_rules_iff.mpr (Or.inl rfl), rfl,
    fun _ ↦ t (Fin.cast h1 (0 : Fin 1)), fun i ↦ ?_, fun _ h ↦ by cases h⟩⟩
  have hlt : i.1 < 1 := Eq.mp (congrArg (i.1 < ·) h1.symm) i.2
  rw [show i = Fin.cast h1 (0 : Fin 1) from Fin.ext (show i.1 = 0 by omega)]; rfl

private theorem z5Prog_eval_eq2 (B : Type) [Z5Lang.Structure B]
    (t : Fin (z5Prog.idbArity (z5eI .eq2)) → B) :
    t ∈ z5Prog.eval B (z5eI .eq2) ↔
      t (Fin.cast (show 2 = z5Prog.idbArity (z5eI .eq2) from (z5Ar_eI .eq2).symm) (0 : Fin 2)) =
      t (Fin.cast (show 2 = z5Prog.idbArity (z5eI .eq2) from (z5Ar_eI .eq2).symm) (1 : Fin 2)) := by
  have h2 : 2 = z5Prog.idbArity (z5eI .eq2) := (z5Ar_eI .eq2).symm
  constructor
  · rintro ⟨n, hn⟩
    induction n with
    | zero => cases hn
    | succ n ih =>
      rcases hn with hprev | ⟨r, hr, heq, val, hhead, _⟩
      · exact ih hprev
      · rcases mem_z5Prog_rules_iff.mp hr with
            rfl | rfl | rfl | rfl | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩
        all_goals try exact False.elim (Z5IDB.noConfusion (z5eI.injective heq))
        have h0 := hhead (Fin.cast h2 (0 : Fin 2))
        have h1 := hhead (Fin.cast h2 (1 : Fin 2))
        exact h0.symm.trans h1
  · intro heq
    refine ⟨1, Or.inr ⟨z5MkRule .eq2 1 ![0, 0] [],
      mem_z5Prog_rules_iff.mpr (Or.inr (Or.inl rfl)), rfl,
      fun _ ↦ t (Fin.cast h2 (0 : Fin 2)), fun i ↦ ?_, fun _ h ↦ by cases h⟩⟩
    have hlt : i.1 < 2 := Eq.mp (congrArg (i.1 < ·) h2.symm) i.2
    have hc : i.1 = 0 ∨ i.1 = 1 := by omega
    rcases hc with h | h
    · rw [show i = Fin.cast h2 (0 : Fin 2) from Fin.ext h]; rfl
    · rw [show i = Fin.cast h2 (1 : Fin 2) from Fin.ext h]; exact heq

private theorem z5Prog_eval_eq4 (B : Type) [Z5Lang.Structure B]
    (t : Fin (z5Prog.idbArity (z5eI .eq4)) → B) :
    t ∈ z5Prog.eval B (z5eI .eq4) ↔
      t (Fin.cast (show 4 = z5Prog.idbArity (z5eI .eq4) from (z5Ar_eI .eq4).symm) (0 : Fin 4)) =
        t (Fin.cast (show 4 = z5Prog.idbArity (z5eI .eq4) from (z5Ar_eI .eq4).symm) (2 : Fin 4)) ∧
      t (Fin.cast (show 4 = z5Prog.idbArity (z5eI .eq4) from (z5Ar_eI .eq4).symm) (1 : Fin 4)) =
        t (Fin.cast (show 4 = z5Prog.idbArity (z5eI .eq4) from (z5Ar_eI .eq4).symm)
          (3 : Fin 4)) := by
  have h4 : 4 = z5Prog.idbArity (z5eI .eq4) := (z5Ar_eI .eq4).symm
  constructor
  · rintro ⟨n, hn⟩
    induction n with
    | zero => cases hn
    | succ n ih =>
      rcases hn with hprev | ⟨r, hr, heq, val, hhead, _⟩
      · exact ih hprev
      · rcases mem_z5Prog_rules_iff.mp hr with
            rfl | rfl | rfl | rfl | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩
        all_goals try exact False.elim (Z5IDB.noConfusion (z5eI.injective heq))
        have h0 := hhead (Fin.cast h4 (0 : Fin 4))
        have h1 := hhead (Fin.cast h4 (1 : Fin 4))
        have h2 := hhead (Fin.cast h4 (2 : Fin 4))
        have h3 := hhead (Fin.cast h4 (3 : Fin 4))
        exact ⟨h0.symm.trans h2, h1.symm.trans h3⟩
  · rintro ⟨heq0, heq1⟩
    refine ⟨1, Or.inr ⟨z5MkRule .eq4 2 ![0, 1, 0, 1] [],
      mem_z5Prog_rules_iff.mpr (Or.inr (Or.inr (Or.inl rfl))), rfl,
      ![t (Fin.cast h4 (0 : Fin 4)), t (Fin.cast h4 (1 : Fin 4))],
      fun i ↦ ?_, fun _ h ↦ by cases h⟩⟩
    have hlt : i.1 < 4 := Eq.mp (congrArg (i.1 < ·) h4.symm) i.2
    have hc : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 ∨ i.1 = 3 := by omega
    rcases hc with h | h | h | h
    · rw [show i = Fin.cast h4 (0 : Fin 4) from Fin.ext h]; rfl
    · rw [show i = Fin.cast h4 (1 : Fin 4) from Fin.ext h]; rfl
    · rw [show i = Fin.cast h4 (2 : Fin 4) from Fin.ext h]; exact heq0
    · rw [show i = Fin.cast h4 (3 : Fin 4) from Fin.ext h]; exact heq1

private theorem z5Prog_eval_eq6 (B : Type) [Z5Lang.Structure B]
    (t : Fin (z5Prog.idbArity (z5eI .eq6)) → B) :
    t ∈ z5Prog.eval B (z5eI .eq6) ↔
      t (Fin.cast (show 6 = z5Prog.idbArity (z5eI .eq6) from (z5Ar_eI .eq6).symm) (0 : Fin 6)) =
        t (Fin.cast (show 6 = z5Prog.idbArity (z5eI .eq6) from (z5Ar_eI .eq6).symm) (3 : Fin 6)) ∧
      t (Fin.cast (show 6 = z5Prog.idbArity (z5eI .eq6) from (z5Ar_eI .eq6).symm) (1 : Fin 6)) =
        t (Fin.cast (show 6 = z5Prog.idbArity (z5eI .eq6) from (z5Ar_eI .eq6).symm) (4 : Fin 6)) ∧
      t (Fin.cast (show 6 = z5Prog.idbArity (z5eI .eq6) from (z5Ar_eI .eq6).symm) (2 : Fin 6)) =
        t (Fin.cast (show 6 = z5Prog.idbArity (z5eI .eq6) from (z5Ar_eI .eq6).symm)
          (5 : Fin 6)) := by
  have h6 : 6 = z5Prog.idbArity (z5eI .eq6) := (z5Ar_eI .eq6).symm
  constructor
  · rintro ⟨n, hn⟩
    induction n with
    | zero => cases hn
    | succ n ih =>
      rcases hn with hprev | ⟨r, hr, heq, val, hhead, _⟩
      · exact ih hprev
      · rcases mem_z5Prog_rules_iff.mp hr with
            rfl | rfl | rfl | rfl | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩
        all_goals try exact False.elim (Z5IDB.noConfusion (z5eI.injective heq))
        have h0 := hhead (Fin.cast h6 (0 : Fin 6))
        have h1 := hhead (Fin.cast h6 (1 : Fin 6))
        have h2 := hhead (Fin.cast h6 (2 : Fin 6))
        have h3 := hhead (Fin.cast h6 (3 : Fin 6))
        have h4 := hhead (Fin.cast h6 (4 : Fin 6))
        have h5 := hhead (Fin.cast h6 (5 : Fin 6))
        exact ⟨h0.symm.trans h3, h1.symm.trans h4, h2.symm.trans h5⟩
  · rintro ⟨heq0, heq1, heq2⟩
    refine ⟨1, Or.inr ⟨z5MkRule .eq6 3 ![0, 1, 2, 0, 1, 2] [],
      mem_z5Prog_rules_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), rfl,
      ![t (Fin.cast h6 (0 : Fin 6)), t (Fin.cast h6 (1 : Fin 6)), t (Fin.cast h6 (2 : Fin 6))],
      fun i ↦ ?_, fun _ h ↦ by cases h⟩⟩
    have hlt : i.1 < 6 := Eq.mp (congrArg (i.1 < ·) h6.symm) i.2
    have hc : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 ∨ i.1 = 3 ∨ i.1 = 4 ∨ i.1 = 5 := by omega
    rcases hc with h | h | h | h | h | h
    · rw [show i = Fin.cast h6 (0 : Fin 6) from Fin.ext h]; rfl
    · rw [show i = Fin.cast h6 (1 : Fin 6) from Fin.ext h]; rfl
    · rw [show i = Fin.cast h6 (2 : Fin 6) from Fin.ext h]; rfl
    · rw [show i = Fin.cast h6 (3 : Fin 6) from Fin.ext h]; exact heq0
    · rw [show i = Fin.cast h6 (4 : Fin 6) from Fin.ext h]; exact heq1
    · rw [show i = Fin.cast h6 (5 : Fin 6) from Fin.ext h]; exact heq2

private theorem z5Prog_eval_forb1 (B : Type) [Z5Lang.Structure B] (a : Fin 5)
    (t : Fin (z5Prog.idbArity (z5eI (.forb1 a))) → B) :
    t ∈ z5Prog.eval B (z5eI (.forb1 a)) ↔
      ∃ R : Z5Lang.Relations 1, (fun _ : Fin 1 ↦ z5OfFin a) ∉ R.1 ∧
        RelMap (M := B) R
          (fun i ↦ t (Fin.cast (show 1 = z5Prog.idbArity (z5eI (.forb1 a)) from
            (z5Ar_eI (.forb1 a)).symm) i)) := by
  have h1 : 1 = z5Prog.idbArity (z5eI (.forb1 a)) := (z5Ar_eI (.forb1 a)).symm
  constructor
  · rintro ⟨n, hn⟩
    induction n with
    | zero => cases hn
    | succ n ih =>
      rcases hn with hprev | ⟨r, hr, heq, val, hhead, hbody⟩
      · exact ih hprev
      · rcases mem_z5Prog_rules_iff.mp hr with
            rfl | rfl | rfl | rfl | ⟨a', R, hRnot, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩
        all_goals try exact False.elim (Z5IDB.noConfusion (z5eI.injective heq))
        have haeq : a' = a := Z5IDB.forb1.inj (z5eI.injective heq)
        subst haeq
        dsimp only [z5MkRule] at val hhead hbody
        refine ⟨R, hRnot, ?_⟩
        have hb : RelMap (M := B) R (fun i ↦ val (![0] i)) := hbody _ (List.mem_singleton_self _)
        convert hb using 1
        funext i; fin_cases i
        exact (hhead (Fin.cast h1 (0 : Fin 1))).symm
  · rintro ⟨R, hRnot, hrel⟩
    refine ⟨1, Or.inr ⟨z5MkRule (.forb1 a) 1 ![0] [.edb R ![0] ],
      mem_z5Prog_rules_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, R, hRnot, rfl⟩))))),
      rfl, fun _ ↦ t (Fin.cast h1 (0 : Fin 1)), fun i ↦ ?_, ?_⟩⟩
    · have hlt : i.1 < 1 := Eq.mp (congrArg (i.1 < ·) h1.symm) i.2
      rw [show i = Fin.cast h1 (0 : Fin 1) from Fin.ext (show i.1 = 0 by omega)]; rfl
    · intro atom hatom
      rw [List.mem_singleton.mp hatom]
      change RelMap (M := B) R _
      convert hrel using 1
      funext i; fin_cases i; rfl

private theorem z5Prog_eval_forb2 (B : Type) [Z5Lang.Structure B] (a : Fin 2 → Fin 5)
    (t : Fin (z5Prog.idbArity (z5eI (.forb2 a))) → B) :
    t ∈ z5Prog.eval B (z5eI (.forb2 a)) ↔
      ∃ R : Z5Lang.Relations 2, (fun j ↦ z5OfFin (a j)) ∉ R.1 ∧
        RelMap (M := B) R
          (fun i ↦ t (Fin.cast (show 2 = z5Prog.idbArity (z5eI (.forb2 a)) from
            (z5Ar_eI (.forb2 a)).symm) i)) := by
  have h2 : 2 = z5Prog.idbArity (z5eI (.forb2 a)) := (z5Ar_eI (.forb2 a)).symm
  constructor
  · rintro ⟨n, hn⟩
    induction n with
    | zero => cases hn
    | succ n ih =>
      rcases hn with hprev | ⟨r, hr, heq, val, hhead, hbody⟩
      · exact ih hprev
      · rcases mem_z5Prog_rules_iff.mp hr with
            rfl | rfl | rfl | rfl | ⟨_, _, _, rfl⟩ | ⟨a', R, hRnot, rfl⟩ | ⟨_, _, _, rfl⟩
        all_goals try exact False.elim (Z5IDB.noConfusion (z5eI.injective heq))
        have haeq : a' = a := Z5IDB.forb2.inj (z5eI.injective heq)
        subst haeq
        dsimp only [z5MkRule] at val hhead hbody
        refine ⟨R, hRnot, ?_⟩
        have hb : RelMap (M := B) R (fun i ↦ val (![0, 1] i)) := hbody _ (List.mem_singleton_self _)
        convert hb using 1
        funext i; fin_cases i
        · exact (hhead (Fin.cast h2 (0 : Fin 2))).symm
        · exact (hhead (Fin.cast h2 (1 : Fin 2))).symm
  · rintro ⟨R, hRnot, hrel⟩
    refine ⟨1, Or.inr ⟨z5MkRule (.forb2 a) 2 ![0, 1] [.edb R ![0, 1] ],
      mem_z5Prog_rules_iff.mpr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, R, hRnot, rfl⟩)))))),
      rfl, fun i ↦ t (Fin.cast h2 i), fun i ↦ ?_, ?_⟩⟩
    · have hlt : i.1 < 2 := Eq.mp (congrArg (i.1 < ·) h2.symm) i.2
      have hc : i.1 = 0 ∨ i.1 = 1 := by omega
      rcases hc with h | h
      · rw [show i = Fin.cast h2 (0 : Fin 2) from Fin.ext h]; rfl
      · rw [show i = Fin.cast h2 (1 : Fin 2) from Fin.ext h]; rfl
    · intro atom hatom
      rw [List.mem_singleton.mp hatom]
      change RelMap (M := B) R _
      convert hrel using 1
      funext i; fin_cases i <;> rfl

private theorem z5Prog_eval_forb3 (B : Type) [Z5Lang.Structure B] (a : Fin 3 → Fin 5)
    (t : Fin (z5Prog.idbArity (z5eI (.forb3 a))) → B) :
    t ∈ z5Prog.eval B (z5eI (.forb3 a)) ↔
      ∃ R : Z5Lang.Relations 3, (fun j ↦ z5OfFin (a j)) ∉ R.1 ∧
        RelMap (M := B) R
          (fun i ↦ t (Fin.cast (show 3 = z5Prog.idbArity (z5eI (.forb3 a)) from
            (z5Ar_eI (.forb3 a)).symm) i)) := by
  have h3 : 3 = z5Prog.idbArity (z5eI (.forb3 a)) := (z5Ar_eI (.forb3 a)).symm
  constructor
  · rintro ⟨n, hn⟩
    induction n with
    | zero => cases hn
    | succ n ih =>
      rcases hn with hprev | ⟨r, hr, heq, val, hhead, hbody⟩
      · exact ih hprev
      · rcases mem_z5Prog_rules_iff.mp hr with
            rfl | rfl | rfl | rfl | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨a', R, hRnot, rfl⟩
        all_goals try exact False.elim (Z5IDB.noConfusion (z5eI.injective heq))
        have haeq : a' = a := Z5IDB.forb3.inj (z5eI.injective heq)
        subst haeq
        dsimp only [z5MkRule] at val hhead hbody
        refine ⟨R, hRnot, ?_⟩
        have hb : RelMap (M := B) R (fun i ↦ val (![0, 1, 2] i)) :=
          hbody _ (List.mem_singleton_self _)
        convert hb using 1
        funext i; fin_cases i
        · exact (hhead (Fin.cast h3 (0 : Fin 3))).symm
        · exact (hhead (Fin.cast h3 (1 : Fin 3))).symm
        · exact (hhead (Fin.cast h3 (2 : Fin 3))).symm
  · rintro ⟨R, hRnot, hrel⟩
    refine ⟨1, Or.inr ⟨z5MkRule (.forb3 a) 3 ![0, 1, 2] [.edb R ![0, 1, 2] ],
      mem_z5Prog_rules_iff.mpr
        (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨a, R, hRnot, rfl⟩)))))),
      rfl, fun i ↦ t (Fin.cast h3 i), fun i ↦ ?_, ?_⟩⟩
    · have hlt : i.1 < 3 := Eq.mp (congrArg (i.1 < ·) h3.symm) i.2
      have hc : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 := by omega
      rcases hc with h | h | h
      · rw [show i = Fin.cast h3 (0 : Fin 3) from Fin.ext h]; rfl
      · rw [show i = Fin.cast h3 (1 : Fin 3) from Fin.ext h]; rfl
      · rw [show i = Fin.cast h3 (2 : Fin 3) from Fin.ext h]; rfl
    · intro atom hatom
      rw [List.mem_singleton.mp hatom]
      change RelMap (M := B) R _
      convert hrel using 1
      funext i; fin_cases i <;> rfl

private theorem z5Prog_eval_cast {B : Type} [Z5Lang.Structure B]
    {i j : Fin z5Prog.numIDB} (h : i = j) {t : Fin (z5Prog.idbArity i) → B}
    (ht : t ∈ z5Prog.eval B i) :
    (fun k ↦ t (Fin.cast (congrArg z5Prog.idbArity h.symm) k)) ∈ z5Prog.eval B j := by
  subst h; exact ht

private theorem z5Mem0 {α : Type*} {a : α} {l : List α} : a ∈ a :: l :=
  List.mem_cons_self

private theorem z5MemS {α : Type*} {a b : α} {l : List α} (h : a ∈ l) : a ∈ b :: l :=
  List.mem_cons_of_mem _ h

private theorem z5Ar_lt {sIdx : Fin z5ToThreeColInterp.numSorts} {s : Z5Sort}
    (hs : z5eS.symm sIdx = s) {k : ℕ} (hk : k < z5IDBArity (z5SortDom s)) :
    k < z5ToThreeColInterp.prog.idbArity (z5ToThreeColInterp.sortDom sIdx) := by
  change k < z5Ar (z5SDom sIdx); rw [z5Ar_sDom_symm hs]; exact hk

private theorem z5Ar_lt_eq {sIdx : Fin z5ToThreeColInterp.numSorts} {s : Z5Sort}
    (hu : sIdx = z5eS s) {k : ℕ} (hk : k < z5IDBArity (z5SortDom s)) :
    k < z5ToThreeColInterp.prog.idbArity (z5ToThreeColInterp.sortDom sIdx) := by
  change k < z5Ar (z5SDom sIdx); rw [hu, z5SDom_eS, z5Ar_eI]; exact hk

private theorem z5ToThreeCol_forward (B : Type) [Z5Lang.Structure B] :
    let _ : Z5Lang.Structure (Multiplicative (ZMod 5)) := cosetTemplate (Multiplicative (ZMod 5)) 3
    InCSP Z5Lang (Multiplicative (ZMod 5)) B →
      Cslib.Logic.FO.graph.Colorable 3 (z5ToThreeColInterp.Model B) := by
  classical
  dsimp only
  let _ : Z5Lang.Structure (Multiplicative (ZMod 5)) := cosetTemplate (Multiplicative (ZMod 5)) 3
  intro hin
  obtain ⟨h⟩ := inCSP_iff.mp hin
  have hval : ∀ x : B, ∃ a : Fin 5, z5OfFin a = h x := fun x ↦ z5OfFin_bijective.2 (h x)
  choose val hval_eq using hval
  let colBool : Bool → Fin 3 := fun b ↦ if b then 0 else 1
  let orMidCol (step role : Fin 3) (vx : Fin 5) : Fin 3 :=
    let b1 : Bool := match step with
      | 0 => decide (vx = 0)
      | 1 => decide (vx = 0 ∨ vx = 1)
      | 2 => decide (vx = 0 ∨ vx = 1 ∨ vx = 2)
    let b2 : Bool := match step with
      | 0 => decide (vx = 1)
      | 1 => decide (vx = 2)
      | 2 => decide (vx = 3)
    match b1, b2, role with
    | false, false, 0 => 0
    | false, false, 1 => 2
    | false, false, 2 => 1
    | true, _, 0 => 1
    | true, _, 1 => 2
    | true, _, 2 => 0
    | false, true, 0 => 2
    | false, true, 1 => 1
    | false, true, 2 => 0
  let forb3Col (b0 b1 : Bool) (role : Fin 5) : Fin 3 :=
    match b0, b1, role with
    | true, true, 0 => 1
    | true, true, 1 => 2
    | true, true, 2 => 0
    | true, true, 3 => 2
    | true, true, 4 => 0
    | false, _, 0 => 0
    | false, _, 1 => 2
    | false, _, 2 => 1
    | false, _, 3 => 0
    | false, _, 4 => 2
    | true, false, 0 => 2
    | true, false, 1 => 0
    | true, false, 2 => 1
    | true, false, 3 => 0
    | true, false, 4 => 2
  let colorOfSort : (s : Z5Sort) → (Fin (z5IDBArity (z5SortDom s)) → B) → Fin 3
    | .pal c => fun _ ↦ c
    | .ind a => fun t ↦ colBool (decide (val (t ⟨0, Nat.zero_lt_succ _⟩) = a))
    | .atMostOne a _ _ side => fun t ↦
        if val (t ⟨0, Nat.zero_lt_succ _⟩) = a then (if side = 0 then 2 else 0)
        else (if side = 0 then 0 else 2)
    | .orMid step role => fun t ↦ orMidCol step role (val (t ⟨0, Nat.zero_lt_succ _⟩))
    | .orFinal side => fun t ↦
        if val (t ⟨0, Nat.zero_lt_succ _⟩) = 4 then (if side = 0 then 2 else 1)
        else (if side = 0 then 1 else 2)
    | .forb1 _ => fun _ ↦ 0
    | .forb2 a side => fun t ↦
        if val (t ⟨0, Nat.zero_lt_succ _⟩) = a 0 then (if side = 0 then 2 else 0)
        else (if side = 0 then 0 else 2)
    | .forb3 a role => fun t ↦
        forb3Col (decide (val (t ⟨0, Nat.zero_lt_succ _⟩) = a 0))
          (decide (val (t ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ _)⟩) = a 1)) role
  let color : z5ToThreeColInterp.Model B → Fin 3 := fun ⟨sIdx, t, _⟩ ↦
    colorOfSort (z5eS.symm sIdx) (fun i ↦ t ⟨i.1, z5Ar_lt rfl i.2⟩)
  have hcolorAux : ∀ (sIdx : Fin z5ToThreeColInterp.numSorts)
      (t : Fin (z5ToThreeColInterp.prog.idbArity (z5ToThreeColInterp.sortDom sIdx)) → B)
      (s : Z5Sort) (hs : z5eS.symm sIdx = s),
      colorOfSort (z5eS.symm sIdx) (fun i ↦ t ⟨i.1, z5Ar_lt rfl i.2⟩) =
        colorOfSort s (fun i ↦ t ⟨i.1, z5Ar_lt hs i.2⟩) := by
    intro sIdx t s hs; subst hs; rfl
  have hcolor : ∀ (u : z5ToThreeColInterp.Model B) (s : Z5Sort) (hu : u.1 = z5eS s),
      color u = colorOfSort s (fun i ↦ u.2.1 ⟨i.1, z5Ar_lt_eq hu i.2⟩) := by
    rintro ⟨sIdx, t, _⟩ s hu
    exact hcolorAux sIdx t s ((congrArg z5eS.symm hu).trans (z5eS.symm_apply_apply s))
  refine ⟨color, fun u v huv ↦ ?_⟩
  obtain ⟨c, hc, hs, hmem⟩ := huv
  dsimp only [z5ToThreeColInterp] at c hc hs hmem
  have hc := mem_z5AdjClauses_iff.mp hc
  rcases hc with hc | hc | hc | hc | hc | hc | hc | hc
  -- 1. Palette edges:
  · simp only [z5PalEdges, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl
    · rw [hcolor u _ (hs 0), hcolor v _ (hs 1)]; dsimp only [colorOfSort]; decide
    · rw [hcolor u _ (hs 0), hcolor v _ (hs 1)]; dsimp only [colorOfSort]; decide
    · rw [hcolor u _ (hs 0), hcolor v _ (hs 1)]; dsimp only [colorOfSort]; decide
  -- 2. `ind a — pal 2`:
  · obtain ⟨a, _, rfl⟩ := List.mem_map.mp hc
    rw [hcolor u _ (hs 0), hcolor v _ (hs 1)]
    dsimp only [colorOfSort, colBool]
    split_ifs <;> decide
  -- 3. `atMostOne a b h`:
  · obtain ⟨a, _, hc⟩ := List.mem_flatMap.mp hc
    obtain ⟨b, _, hcl⟩ := List.mem_flatMap.mp hc
    split_ifs at hcl with hab
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
      rcases hcl with rfl | rfl | rfl | rfl | rfl
      · have hx : u.2.1 ⟨0, z5Ar_lt_eq (hs 0) (Nat.zero_lt_succ _)⟩ =
            v.2.1 ⟨0, z5Ar_lt_eq (hs 1) (Nat.zero_lt_succ _)⟩ := (z5Prog_eval_eq2 B _).mp hmem
        rw [hcolor u _ (hs 0), hcolor v _ (hs 1)]
        dsimp only [colorOfSort]; simp only [hx]
        by_cases h1 : val (v.2.1 ⟨0, z5Ar_lt_eq (hs 1) (Nat.zero_lt_succ _)⟩) = a <;> simp [h1]
      · rw [hcolor u _ (hs 0), hcolor v _ (hs 1)]; dsimp only [colorOfSort]; split_ifs <;> decide
      · rw [hcolor u _ (hs 0), hcolor v _ (hs 1)]; dsimp only [colorOfSort]; split_ifs <;> decide
      · have hx : u.2.1 ⟨0, z5Ar_lt_eq (hs 0) (Nat.zero_lt_succ _)⟩ =
            v.2.1 ⟨0, z5Ar_lt_eq (hs 1) (Nat.zero_lt_succ _)⟩ := (z5Prog_eval_eq2 B _).mp hmem
        rw [hcolor u _ (hs 0), hcolor v _ (hs 1)]
        dsimp only [colorOfSort, colBool]; simp only [hx]; split_ifs <;> simp_all
      · have hx : u.2.1 ⟨0, z5Ar_lt_eq (hs 0) (Nat.zero_lt_succ _)⟩ =
            v.2.1 ⟨0, z5Ar_lt_eq (hs 1) (Nat.zero_lt_succ _)⟩ := (z5Prog_eval_eq2 B _).mp hmem
        rw [hcolor u _ (hs 0), hcolor v _ (hs 1)]
        dsimp only [colorOfSort, colBool]; simp only [hx]
        by_cases h1 : val (v.2.1 ⟨0, z5Ar_lt_eq (hs 1) (Nat.zero_lt_succ _)⟩) = b <;>
          by_cases h2 : val (v.2.1 ⟨0, z5Ar_lt_eq (hs 1) (Nat.zero_lt_succ _)⟩) = a
        · exact absurd (h2.symm.trans h1) (ne_of_lt hab)
        · simp [h1, ne_of_gt hab]
        · simp [h2, ne_of_lt hab]
        · simp [h1, h2]
    · cases hcl
  -- 4. `orMid` edges:
  · obtain ⟨s, _, hcl⟩ := List.mem_flatMap.mp hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
    rcases hcl with rfl | rfl | rfl | rfl | rfl | rfl
    · have hx : u.2.1 ⟨0, z5Ar_lt_eq (hs 0) (Nat.zero_lt_succ _)⟩ =
          v.2.1 ⟨0, z5Ar_lt_eq (hs 1) (Nat.zero_lt_succ _)⟩ := (z5Prog_eval_eq2 B _).mp hmem
      rw [hcolor u _ (hs 0), hcolor v _ (hs 1)]
      dsimp only [colorOfSort]; simp only [hx]
      fin_cases s <;> generalize val _ = k <;> fin_cases k <;> decide
    · have hx : u.2.1 ⟨0, z5Ar_lt_eq (hs 0) (Nat.zero_lt_succ _)⟩ =
          v.2.1 ⟨0, z5Ar_lt_eq (hs 1) (Nat.zero_lt_succ _)⟩ := (z5Prog_eval_eq2 B _).mp hmem
      rw [hcolor u _ (hs 0), hcolor v _ (hs 1)]
      dsimp only [colorOfSort]; simp only [hx]
      fin_cases s <;> generalize val _ = k <;> fin_cases k <;> decide
    · have hx : u.2.1 ⟨0, z5Ar_lt_eq (hs 0) (Nat.zero_lt_succ _)⟩ =
          v.2.1 ⟨0, z5Ar_lt_eq (hs 1) (Nat.zero_lt_succ _)⟩ := (z5Prog_eval_eq2 B _).mp hmem
      rw [hcolor u _ (hs 0), hcolor v _ (hs 1)]
      dsimp only [colorOfSort]; simp only [hx]
      fin_cases s <;> generalize val _ = k <;> fin_cases k <;> decide
    · rw [hcolor u _ (hs 0), hcolor v _ (hs 1)]; dsimp only [colorOfSort]
      fin_cases s <;> generalize val _ = k <;> fin_cases k <;> decide
    · have hx : u.2.1 ⟨0, z5Ar_lt_eq (hs 0) (by rw [z5OrInput1_ar s]; exact Nat.zero_lt_one)⟩ =
          v.2.1 ⟨0, z5Ar_lt_eq (hs 1) (Nat.zero_lt_succ _)⟩ := (z5Prog_eval_eq2 B _).mp hmem
      rw [hcolor u _ (hs 0), hcolor v _ (hs 1)]
      fin_cases s <;> (
        dsimp only [z5OrInput1, colorOfSort, colBool]
        simp only [hx]
        generalize val _ = k; fin_cases k <;> decide)
    · have hx : u.2.1 ⟨0, z5Ar_lt_eq (hs 0) (by rw [z5OrInput2_ar s]; exact Nat.zero_lt_one)⟩ =
          v.2.1 ⟨0, z5Ar_lt_eq (hs 1) (Nat.zero_lt_succ _)⟩ := (z5Prog_eval_eq2 B _).mp hmem
      rw [hcolor u _ (hs 0), hcolor v _ (hs 1)]
      fin_cases s <;> (
        dsimp only [z5OrInput2, colorOfSort, colBool]
        simp only [hx]
        generalize val _ = k; fin_cases k <;> decide)
  -- 5. `orFinal` edges:
  · simp only [z5OrFinalEdges, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl
    · have hx : u.2.1 ⟨0, z5Ar_lt_eq (hs 0) (Nat.zero_lt_succ _)⟩ =
          v.2.1 ⟨0, z5Ar_lt_eq (hs 1) (Nat.zero_lt_succ _)⟩ := (z5Prog_eval_eq2 B _).mp hmem
      rw [hcolor u _ (hs 0), hcolor v _ (hs 1)]
      dsimp only [colorOfSort]; simp only [hx]
      by_cases h1 : val (v.2.1 ⟨0, z5Ar_lt_eq (hs 1) (Nat.zero_lt_succ _)⟩) = 4 <;> simp [h1]
    · rw [hcolor u _ (hs 0), hcolor v _ (hs 1)]; dsimp only [colorOfSort]; split_ifs <;> decide
    · rw [hcolor u _ (hs 0), hcolor v _ (hs 1)]; dsimp only [colorOfSort]; split_ifs <;> decide
    · have hx : u.2.1 ⟨0, z5Ar_lt_eq (hs 0) (Nat.zero_lt_succ _)⟩ =
          v.2.1 ⟨0, z5Ar_lt_eq (hs 1) (Nat.zero_lt_succ _)⟩ := (z5Prog_eval_eq2 B _).mp hmem
      rw [hcolor u _ (hs 0), hcolor v _ (hs 1)]
      dsimp only [colorOfSort]; simp only [hx]; generalize val _ = k; fin_cases k <;> decide
    · have hx : u.2.1 ⟨0, z5Ar_lt_eq (hs 0) (Nat.zero_lt_succ _)⟩ =
          v.2.1 ⟨0, z5Ar_lt_eq (hs 1) (Nat.zero_lt_succ _)⟩ := (z5Prog_eval_eq2 B _).mp hmem
      rw [hcolor u _ (hs 0), hcolor v _ (hs 1)]
      dsimp only [colorOfSort, colBool]; simp only [hx]
      generalize val _ = k; fin_cases k <;> decide
  -- 6. `forb1 a` edges:
  · obtain ⟨a, _, hcl⟩ := List.mem_flatMap.mp hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
    rcases hcl with rfl | rfl | rfl
    · rw [hcolor u _ (hs 0), hcolor v _ (hs 1)]; dsimp only [colorOfSort]; decide
    · rw [hcolor u _ (hs 0), hcolor v _ (hs 1)]; dsimp only [colorOfSort]; decide
    · have hx : u.2.1 ⟨0, z5Ar_lt_eq (hs 0) (Nat.zero_lt_succ _)⟩ =
          v.2.1 ⟨0, z5Ar_lt_eq (hs 1) (Nat.zero_lt_succ _)⟩ := (z5Prog_eval_eq2 B _).mp hmem
      have hs_u : z5ToThreeColInterp.sortDom u.1 = z5eI (.forb1 a) :=
        (congrArg z5SDom (hs 0)).trans (z5SDom_eS (.forb1 a))
      obtain ⟨R, hRnot, hRrel⟩ := (z5Prog_eval_forb1 B a _).mp (z5Prog_eval_cast hs_u u.2.2)
      have hne_val : val (v.2.1 ⟨0, z5Ar_lt_eq (hs 1) (Nat.zero_lt_succ _)⟩) ≠ a := by
        intro hEq
        apply hRnot
        have hmap : (h ∘ _) ∈ R.1 := h.map_rel' R _ hRrel
        convert hmap using 1
        funext i; fin_cases i
        have h1 := hval_eq (v.2.1 ⟨0, z5Ar_lt_eq (hs 1) (Nat.zero_lt_succ _)⟩)
        rw [hEq] at h1
        exact h1.trans (congrArg h hx.symm)
      rw [hcolor u _ (hs 0), hcolor v _ (hs 1)]
      dsimp only [colorOfSort, colBool]
      simp only [hne_val, decide_false]; decide
  -- 7. `forb2 a` edges:
  · obtain ⟨a, _, hcl⟩ := List.mem_flatMap.mp hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
    rcases hcl with rfl | rfl | rfl | rfl | rfl
    · have hx0 : u.2.1 ⟨0, z5Ar_lt_eq (hs 0) (Nat.zero_lt_succ _)⟩ =
          v.2.1 ⟨0, z5Ar_lt_eq (hs 1) (Nat.zero_lt_succ _)⟩ := ((z5Prog_eval_eq4 B _).mp hmem).1
      rw [hcolor u _ (hs 0), hcolor v _ (hs 1)]
      dsimp only [colorOfSort]; simp only [hx0]
      by_cases h1 : val (v.2.1 ⟨0, z5Ar_lt_eq (hs 1) (Nat.zero_lt_succ _)⟩) = a 0 <;> simp [h1]
    · rw [hcolor u _ (hs 0), hcolor v _ (hs 1)]; dsimp only [colorOfSort]; split_ifs <;> decide
    · rw [hcolor u _ (hs 0), hcolor v _ (hs 1)]; dsimp only [colorOfSort]; split_ifs <;> decide
    · have hx0 : u.2.1 ⟨0, z5Ar_lt_eq (hs 0) (Nat.zero_lt_succ _)⟩ =
          v.2.1 ⟨0, z5Ar_lt_eq (hs 1) (Nat.zero_lt_succ _)⟩ := (z5Prog_eval_eq2 B _).mp hmem
      rw [hcolor u _ (hs 0), hcolor v _ (hs 1)]
      dsimp only [colorOfSort, colBool]; simp only [hx0]; split_ifs <;> simp_all
    · have hx1 : u.2.1 ⟨1, z5Ar_lt_eq (hs 0) (Nat.succ_lt_succ (Nat.zero_lt_succ _))⟩ =
          v.2.1 ⟨0, z5Ar_lt_eq (hs 1) (Nat.zero_lt_succ _)⟩ := (z5Prog_eval_eq2 B _).mp hmem
      have hs_u : z5ToThreeColInterp.sortDom u.1 = z5eI (.forb2 a) :=
        (congrArg z5SDom (hs 0)).trans (z5SDom_eS (.forb2 a 1))
      obtain ⟨R, hRnot, hRrel⟩ := (z5Prog_eval_forb2 B a _).mp (z5Prog_eval_cast hs_u u.2.2)
      have hnotBoth : ¬ (val (u.2.1 ⟨0, z5Ar_lt_eq (hs 0) (Nat.zero_lt_succ _)⟩) = a 0 ∧
          val (v.2.1 ⟨0, z5Ar_lt_eq (hs 1) (Nat.zero_lt_succ _)⟩) = a 1) := by
        rintro ⟨h0, h1⟩
        apply hRnot
        have hmap : (h ∘ _) ∈ R.1 := h.map_rel' R _ hRrel
        convert hmap using 1
        funext i; fin_cases i
        · exact (congrArg z5OfFin h0.symm).trans (hval_eq _)
        · exact (congrArg z5OfFin h1.symm).trans ((hval_eq _).trans (congrArg h hx1.symm))
      rw [hcolor u _ (hs 0), hcolor v _ (hs 1)]
      dsimp only [colorOfSort, colBool]
      by_cases h0 : val (u.2.1 ⟨0, z5Ar_lt_eq (hs 0) (Nat.zero_lt_succ _)⟩) = a 0 <;>
        by_cases h1 : val (v.2.1 ⟨0, z5Ar_lt_eq (hs 1) (Nat.zero_lt_succ _)⟩) = a 1
      · exact absurd ⟨h0, h1⟩ hnotBoth
      · simp [h0, h1]
      · simp [h0, h1]
      · simp [h0, h1]
  -- 8. `forb3 a` edges:
  · obtain ⟨a, _, hcl⟩ := List.mem_flatMap.mp hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hcl
    rcases hcl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have heq := (z5Prog_eval_eq6 B _).mp hmem
      have hx0 : u.2.1 ⟨0, z5Ar_lt_eq (hs 0) (Nat.zero_lt_succ _)⟩ =
          v.2.1 ⟨0, z5Ar_lt_eq (hs 1) (Nat.zero_lt_succ _)⟩ := heq.1
      have hx1 : u.2.1 ⟨1, z5Ar_lt_eq (hs 0) (Nat.succ_lt_succ (Nat.zero_lt_succ _))⟩ =
          v.2.1 ⟨1, z5Ar_lt_eq (hs 1) (Nat.succ_lt_succ (Nat.zero_lt_succ _))⟩ := heq.2.1
      rw [hcolor u _ (hs 0), hcolor v _ (hs 1)]; dsimp only [colorOfSort]; simp only [hx0, hx1]
      generalize decide (val _ = a 0) = b0; generalize decide (val _ = a 1) = b1
      cases b0 <;> cases b1 <;> decide
    · have heq := (z5Prog_eval_eq6 B _).mp hmem
      have hx0 : u.2.1 ⟨0, z5Ar_lt_eq (hs 0) (Nat.zero_lt_succ _)⟩ =
          v.2.1 ⟨0, z5Ar_lt_eq (hs 1) (Nat.zero_lt_succ _)⟩ := heq.1
      have hx1 : u.2.1 ⟨1, z5Ar_lt_eq (hs 0) (Nat.succ_lt_succ (Nat.zero_lt_succ _))⟩ =
          v.2.1 ⟨1, z5Ar_lt_eq (hs 1) (Nat.succ_lt_succ (Nat.zero_lt_succ _))⟩ := heq.2.1
      rw [hcolor u _ (hs 0), hcolor v _ (hs 1)]; dsimp only [colorOfSort]; simp only [hx0, hx1]
      generalize decide (val _ = a 0) = b0; generalize decide (val _ = a 1) = b1
      cases b0 <;> cases b1 <;> decide
    · have heq := (z5Prog_eval_eq6 B _).mp hmem
      have hx0 : u.2.1 ⟨0, z5Ar_lt_eq (hs 0) (Nat.zero_lt_succ _)⟩ =
          v.2.1 ⟨0, z5Ar_lt_eq (hs 1) (Nat.zero_lt_succ _)⟩ := heq.1
      have hx1 : u.2.1 ⟨1, z5Ar_lt_eq (hs 0) (Nat.succ_lt_succ (Nat.zero_lt_succ _))⟩ =
          v.2.1 ⟨1, z5Ar_lt_eq (hs 1) (Nat.succ_lt_succ (Nat.zero_lt_succ _))⟩ := heq.2.1
      rw [hcolor u _ (hs 0), hcolor v _ (hs 1)]; dsimp only [colorOfSort]; simp only [hx0, hx1]
      generalize decide (val _ = a 0) = b0; generalize decide (val _ = a 1) = b1
      cases b0 <;> cases b1 <;> decide
    · rw [hcolor u _ (hs 0), hcolor v _ (hs 1)]; dsimp only [colorOfSort]
      generalize decide (val _ = a 0) = b0; generalize decide (val _ = a 1) = b1
      cases b0 <;> cases b1 <;> decide
    · have hx0 : u.2.1 ⟨0, z5Ar_lt_eq (hs 0) (Nat.zero_lt_succ _)⟩ =
          v.2.1 ⟨0, z5Ar_lt_eq (hs 1) (Nat.zero_lt_succ _)⟩ := (z5Prog_eval_eq2 B _).mp hmem
      rw [hcolor u _ (hs 0), hcolor v _ (hs 1)]
      dsimp only [colorOfSort, colBool]; simp only [hx0]
      generalize decide (val _ = a 0) = b0; generalize decide (val _ = a 1) = b1
      cases b0 <;> cases b1 <;> decide
    · have hx1 : u.2.1 ⟨1, z5Ar_lt_eq (hs 0) (Nat.succ_lt_succ (Nat.zero_lt_succ _))⟩ =
          v.2.1 ⟨0, z5Ar_lt_eq (hs 1) (Nat.zero_lt_succ _)⟩ := (z5Prog_eval_eq2 B _).mp hmem
      rw [hcolor u _ (hs 0), hcolor v _ (hs 1)]
      dsimp only [colorOfSort, colBool]; simp only [hx1]
      generalize decide (val _ = a 0) = b0; generalize decide (val _ = a 1) = b1
      cases b0 <;> cases b1 <;> decide
    · have heq := (z5Prog_eval_eq6 B _).mp hmem
      have hx0 : u.2.1 ⟨0, z5Ar_lt_eq (hs 0) (Nat.zero_lt_succ _)⟩ =
          v.2.1 ⟨0, z5Ar_lt_eq (hs 1) (Nat.zero_lt_succ _)⟩ := heq.1
      have hx1 : u.2.1 ⟨1, z5Ar_lt_eq (hs 0) (Nat.succ_lt_succ (Nat.zero_lt_succ _))⟩ =
          v.2.1 ⟨1, z5Ar_lt_eq (hs 1) (Nat.succ_lt_succ (Nat.zero_lt_succ _))⟩ := heq.2.1
      rw [hcolor u _ (hs 0), hcolor v _ (hs 1)]; dsimp only [colorOfSort]; simp only [hx0, hx1]
      generalize decide (val _ = a 0) = b0; generalize decide (val _ = a 1) = b1
      cases b0 <;> cases b1 <;> decide
    · rw [hcolor u _ (hs 0), hcolor v _ (hs 1)]; dsimp only [colorOfSort]
      generalize decide (val _ = a 0) = b0; generalize decide (val _ = a 1) = b1
      cases b0 <;> cases b1 <;> decide
    · rw [hcolor u _ (hs 0), hcolor v _ (hs 1)]; dsimp only [colorOfSort]
      generalize decide (val _ = a 0) = b0; generalize decide (val _ = a 1) = b1
      cases b0 <;> cases b1 <;> decide
    · have heq := (z5Prog_eval_eq6 B _).mp hmem
      have hx0 : u.2.1 ⟨0, z5Ar_lt_eq (hs 0) (Nat.zero_lt_succ _)⟩ =
          v.2.1 ⟨0, z5Ar_lt_eq (hs 1) (Nat.zero_lt_succ _)⟩ := heq.1
      have hx1 : u.2.1 ⟨1, z5Ar_lt_eq (hs 0) (Nat.succ_lt_succ (Nat.zero_lt_succ _))⟩ =
          v.2.1 ⟨1, z5Ar_lt_eq (hs 1) (Nat.succ_lt_succ (Nat.zero_lt_succ _))⟩ := heq.2.1
      rw [hcolor u _ (hs 0), hcolor v _ (hs 1)]; dsimp only [colorOfSort]; simp only [hx0, hx1]
      generalize decide (val _ = a 0) = b0; generalize decide (val _ = a 1) = b1
      cases b0 <;> cases b1 <;> decide
    · have hx2 : u.2.1 ⟨2, z5Ar_lt_eq (hs 0) (Nat.lt_succ_self 2)⟩ =
          v.2.1 ⟨0, z5Ar_lt_eq (hs 1) (Nat.zero_lt_succ _)⟩ := (z5Prog_eval_eq2 B _).mp hmem
      have hs_u : z5ToThreeColInterp.sortDom u.1 = z5eI (.forb3 a) :=
        (congrArg z5SDom (hs 0)).trans (z5SDom_eS (.forb3 a 4))
      obtain ⟨R, hRnot, hRrel⟩ := (z5Prog_eval_forb3 B a _).mp (z5Prog_eval_cast hs_u u.2.2)
      have hnotAll : ¬ (val (u.2.1 ⟨0, z5Ar_lt_eq (hs 0) (Nat.zero_lt_succ _)⟩) = a 0 ∧
          val (u.2.1 ⟨1, z5Ar_lt_eq (hs 0) (Nat.succ_lt_succ (Nat.zero_lt_succ _))⟩) = a 1 ∧
          val (v.2.1 ⟨0, z5Ar_lt_eq (hs 1) (Nat.zero_lt_succ _)⟩) = a 2) := by
        rintro ⟨h0, h1, h2⟩
        apply hRnot
        have hmap : (h ∘ _) ∈ R.1 := h.map_rel' R _ hRrel
        convert hmap using 1
        funext i; fin_cases i
        · exact (congrArg z5OfFin h0.symm).trans (hval_eq _)
        · exact (congrArg z5OfFin h1.symm).trans (hval_eq _)
        · exact (congrArg z5OfFin h2.symm).trans ((hval_eq _).trans (congrArg h hx2.symm))
      rw [hcolor u _ (hs 0), hcolor v _ (hs 1)]
      dsimp only [colorOfSort, colBool]
      by_cases h0 : val (u.2.1 ⟨0, z5Ar_lt_eq (hs 0) (Nat.zero_lt_succ _)⟩) = a 0 <;>
        by_cases h1 :
          val (u.2.1 ⟨1, z5Ar_lt_eq (hs 0) (Nat.succ_lt_succ (Nat.zero_lt_succ _))⟩) = a 1 <;>
        by_cases h2 : val (v.2.1 ⟨0, z5Ar_lt_eq (hs 1) (Nat.zero_lt_succ _)⟩) = a 2
      · exact absurd ⟨h0, h1, h2⟩ hnotAll
      all_goals simp [forb3Col, h0, h1, h2]

private noncomputable def z5Mk1 (B : Type) [Z5Lang.Structure B] (s : Z5Sort)
    (hdom : z5SortDom s = .dom1) (x : B) : z5ToThreeColInterp.Model B :=
  ⟨z5eS s, fun _ ↦ x, by
    have hs : z5ToThreeColInterp.sortDom (z5eS s) = z5eI .dom1 := by
      change z5SDom (z5eS s) = _; rw [z5SDom_eS, hdom]
    exact z5Prog_eval_cast hs.symm (z5Prog_eval_dom1 B (fun _ ↦ x))⟩

private theorem z5Third {cT cF cN x : Fin 3} (h1 : cT ≠ cF) (h2 : cT ≠ cN) (h3 : cF ≠ cN)
    (h4 : x ≠ cF) (h5 : x ≠ cN) : x = cT := by
  fin_cases cT <;> fin_cases cF <;> fin_cases cN <;> fin_cases x <;> simp_all

private theorem z5Two {cT cF cN x : Fin 3} (h1 : cT ≠ cF) (h2 : cT ≠ cN) (h3 : cF ≠ cN)
    (h4 : x ≠ cN) : x = cT ∨ x = cF := by
  fin_cases cT <;> fin_cases cF <;> fin_cases cN <;> fin_cases x <;> simp_all

private theorem z5Back_forb3 (B : Type) [Z5Lang.Structure B]
    (col : z5ToThreeColInterp.Model B → Fin 3)
    (hcol : ∀ u v, RelMap (L := Language.graph) .adj ![u, v] → col u ≠ col v)
    {cT cF cN : Fin 3} (hTF : cT ≠ cF) (hTN : cT ≠ cN) (hFN : cF ≠ cN)
    (hpal1 : ∀ x : B, col (z5Mk1 B (.pal 1) rfl x) = cF)
    (hpal2 : ∀ x : B, col (z5Mk1 B (.pal 2) rfl x) = cN)
    (val : B → Fin 5) (hval : ∀ x : B, col (z5Mk1 B (.ind (val x)) rfl x) = cT)
    (R : Z5Lang.Relations 3) (t : Fin 3 → B) (ht : RelMap (M := B) R t)
    (hnot : (fun j ↦ z5OfFin (val (t j))) ∉ R.1) : False := by
  classical
  let a : Fin 3 → Fin 5 := fun j ↦ val (t j)
  have h3 (role : Fin 5) : z5Prog.idbArity (z5SDom (z5eS (.forb3 a role))) = 3 := by
    change z5Ar _ = 3; rw [z5SDom_eS, z5Ar_eI]; rfl
  have hdom : ∀ role : Fin 5,
      (fun i : Fin (z5Prog.idbArity (z5SDom (z5eS (.forb3 a role)))) ↦
        t (Fin.cast (h3 role) i)) ∈
      z5Prog.eval B (z5SDom (z5eS (.forb3 a role))) := fun role ↦ by
    have hev : (fun i : Fin (z5Prog.idbArity (z5eI (.forb3 a))) ↦
        t (Fin.cast (z5Ar_eI (.forb3 a)) i)) ∈ z5Prog.eval B (z5eI (.forb3 a)) :=
      (z5Prog_eval_forb3 B a _).mpr ⟨R, hnot, ht⟩
    exact z5Prog_eval_cast (z5SDom_eS (.forb3 a role)).symm hev
  let w (role : Fin 5) : z5ToThreeColInterp.Model B := ⟨z5eS (.forb3 a role), _, hdom role⟩
  have hmem3 : ∀ cl ∈ [ z5MkEq3Self (.forb3 a 0) (.forb3 a 1) rfl rfl,
        z5MkEq3Self (.forb3 a 1) (.forb3 a 2) rfl rfl,
        z5MkEq3Self (.forb3 a 2) (.forb3 a 0) rfl rfl,
        z5MkEq3To1 (.forb3 a 2) (.pal 2) 0 rfl rfl,
        z5MkEq3To1 (.forb3 a 0) (.ind (a 0)) 0 rfl rfl,
        z5MkEq3To1 (.forb3 a 1) (.ind (a 1)) 1 rfl rfl,
        z5MkEq3Self (.forb3 a 3) (.forb3 a 4) rfl rfl,
        z5MkEq3To1 (.forb3 a 3) (.pal 1) 0 rfl rfl,
        z5MkEq3To1 (.forb3 a 4) (.pal 1) 2 rfl rfl,
        z5MkEq3Self (.forb3 a 2) (.forb3 a 3) rfl rfl,
        z5MkEq3To1 (.forb3 a 4) (.ind (a 2)) 2 rfl rfl ],
      cl ∈ z5AdjClauses := fun cl hcl ↦
    mem_z5AdjClauses_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (List.mem_flatMap.mpr ⟨a, Finset.mem_toList.mpr (Finset.mem_univ a), hcl⟩))))))))
  have heq3Self : ∀ (r₁ r₂ : Fin 5),
      z5MkEq3Self (.forb3 a r₁) (.forb3 a r₂) rfl rfl ∈ z5AdjClauses →
      col (w r₁) ≠ col (w r₂) := fun r₁ r₂ hcl ↦
    hcol (w r₁) (w r₂) ⟨z5MkEq3Self (.forb3 a r₁) (.forb3 a r₂) rfl rfl, hcl,
      fun j ↦ by fin_cases j <;> rfl, (z5Prog_eval_eq6 B _).mpr ⟨rfl, rfl, rfl⟩⟩
  have heq3To1 : ∀ (r₁ : Fin 5) (s₂ : Z5Sort) (hs₂ : z5SortDom s₂ = .dom1) (k : Fin 3),
      z5MkEq3To1 (.forb3 a r₁) s₂ k rfl (by rw [hs₂]; rfl) ∈ z5AdjClauses →
      col (w r₁) ≠ col (z5Mk1 B s₂ hs₂ (t k)) := fun r₁ s₂ hs₂ k hcl ↦
    hcol (w r₁) (z5Mk1 B s₂ hs₂ (t k)) ⟨z5MkEq3To1 (.forb3 a r₁) s₂ k rfl (by rw [hs₂]; rfl), hcl,
      fun j ↦ by fin_cases j <;> rfl, (z5Prog_eval_eq2 B _).mpr rfl⟩
  have hw01 := heq3Self 0 1 (hmem3 _ z5Mem0)
  have hw12 := heq3Self 1 2 (hmem3 _ (z5MemS z5Mem0))
  have hw20 := heq3Self 2 0 (hmem3 _ (z5MemS (z5MemS z5Mem0)))
  have hw2N : col (w 2) ≠ cN := hpal2 (t 0) ▸ heq3To1 2 (.pal 2) rfl 0
    (hmem3 _ (z5MemS (z5MemS (z5MemS z5Mem0))))
  have hw0T : col (w 0) ≠ cT := hval (t 0) ▸ heq3To1 0 (.ind (a 0)) rfl 0
    (hmem3 _ (z5MemS (z5MemS (z5MemS (z5MemS z5Mem0)))))
  have hw1T : col (w 1) ≠ cT := hval (t 1) ▸ heq3To1 1 (.ind (a 1)) rfl 1
    (hmem3 _ (z5MemS (z5MemS (z5MemS (z5MemS (z5MemS z5Mem0))))))
  have hw2T : col (w 2) = cT := (z5Two hTF hTN hFN hw2N).resolve_right fun hw2F ↦
    hw01 ((z5Third hTN.symm hFN.symm hTF hw0T (hw2F ▸ hw20.symm)).trans
      (z5Third hTN.symm hFN.symm hTF hw1T (hw2F ▸ hw12)).symm)
  have hw34 := heq3Self 3 4
    (hmem3 _ (z5MemS (z5MemS (z5MemS (z5MemS (z5MemS (z5MemS z5Mem0)))))))
  have hw3F : col (w 3) ≠ cF := hpal1 (t 0) ▸ heq3To1 3 (.pal 1) rfl 0
    (hmem3 _ (z5MemS (z5MemS (z5MemS (z5MemS (z5MemS (z5MemS (z5MemS z5Mem0))))))))
  have hw4F : col (w 4) ≠ cF := hpal1 (t 2) ▸ heq3To1 4 (.pal 1) rfl 2
    (hmem3 _ (z5MemS (z5MemS (z5MemS (z5MemS (z5MemS (z5MemS (z5MemS (z5MemS z5Mem0)))))))))
  have hw3T : col (w 3) ≠ cT := hw2T ▸ (heq3Self 2 3
    (hmem3 _ (z5MemS (z5MemS (z5MemS (z5MemS (z5MemS (z5MemS (z5MemS (z5MemS (z5MemS
      z5Mem0))))))))))).symm
  have hw4T : col (w 4) ≠ cT := hval (t 2) ▸ heq3To1 4 (.ind (a 2)) rfl 2
    (hmem3 _ (z5MemS (z5MemS (z5MemS (z5MemS (z5MemS (z5MemS (z5MemS (z5MemS (z5MemS
      (z5MemS z5Mem0)))))))))))
  exact hw34 ((z5Third hTN.symm hFN.symm hTF hw3T hw3F).trans
    (z5Third hTN.symm hFN.symm hTF hw4T hw4F).symm)

private theorem z5ToThreeCol_backward (B : Type) [Z5Lang.Structure B] :
    let _ : Z5Lang.Structure (Multiplicative (ZMod 5)) := cosetTemplate (Multiplicative (ZMod 5)) 3
    Cslib.Logic.FO.graph.Colorable 3 (z5ToThreeColInterp.Model B) →
      InCSP Z5Lang (Multiplicative (ZMod 5)) B := by
  classical
  dsimp only
  let _ : Z5Lang.Structure (Multiplicative (ZMod 5)) := cosetTemplate (Multiplicative (ZMod 5)) 3
  let mk1 := z5Mk1 B
  rintro ⟨col, hcol⟩
  by_cases hB : IsEmpty B
  · exact inCSP_iff.mpr ⟨{ toFun := fun x ↦ (hB.false x).elim
                           map_fun' := fun fn ↦ isEmptyElim fn
                           map_rel' := fun {r} R t _ ↦ by
                             have h1 : 1 ≤ r := R.2.1
                             exact (hB.false (t ⟨0, by omega⟩)).elim }⟩
  · rw [not_isEmpty_iff] at hB
    obtain ⟨x₀⟩ := hB
    let cT := col (mk1 (.pal 0) rfl x₀)
    let cF := col (mk1 (.pal 1) rfl x₀)
    let cN := col (mk1 (.pal 2) rfl x₀)
    have hadj_pal : ∀ (c₁ c₂ : Fin 3) (x y : B),
        (c₁ = 0 ∧ c₂ = 1) ∨ (c₁ = 0 ∧ c₂ = 2) ∨ (c₁ = 1 ∧ c₂ = 2) →
        col (mk1 (.pal c₁) rfl x) ≠ col (mk1 (.pal c₂) rfl y) := by
      intro c₁ c₂ x y hc
      apply hcol
      refine ⟨z5MkAllEdge (.pal c₁) (.pal c₂) rfl, ?_, fun j ↦ by fin_cases j <;> rfl,
        z5Prog_eval_dom1 B _⟩
      change z5MkAllEdge (.pal c₁) (.pal c₂) rfl ∈ z5AdjClauses
      refine mem_z5AdjClauses_iff.mpr (Or.inl ?_)
      rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact z5Mem0
      · exact z5MemS z5Mem0
      · exact z5MemS (z5MemS z5Mem0)
    have hTF : cT ≠ cF := hadj_pal 0 1 x₀ x₀ (Or.inl ⟨rfl, rfl⟩)
    have hTN : cT ≠ cN := hadj_pal 0 2 x₀ x₀ (Or.inr (Or.inl ⟨rfl, rfl⟩))
    have hFN : cF ≠ cN := hadj_pal 1 2 x₀ x₀ (Or.inr (Or.inr ⟨rfl, rfl⟩))
    have hpal0 : ∀ x : B, col (mk1 (.pal 0) rfl x) = cT := fun x ↦
      z5Third hTF hTN hFN (hadj_pal 0 1 x x₀ (Or.inl ⟨rfl, rfl⟩))
        (hadj_pal 0 2 x x₀ (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    have hpal1 : ∀ x : B, col (mk1 (.pal 1) rfl x) = cF := fun x ↦
      z5Third hTF.symm hFN hTN (hadj_pal 0 1 x₀ x (Or.inl ⟨rfl, rfl⟩)).symm
        (hadj_pal 1 2 x x₀ (Or.inr (Or.inr ⟨rfl, rfl⟩)))
    have hpal2 : ∀ x : B, col (mk1 (.pal 2) rfl x) = cN := fun x ↦
      z5Third hTN.symm hFN.symm hTF (hadj_pal 0 2 x₀ x (Or.inr (Or.inl ⟨rfl, rfl⟩))).symm
        (hadj_pal 1 2 x₀ x (Or.inr (Or.inr ⟨rfl, rfl⟩))).symm
    have heq1 : ∀ (s₁ s₂ : Z5Sort) (h1 : z5SortDom s₁ = .dom1) (h2 : z5SortDom s₂ = .dom1)
        (x : B) (_ : z5MkEq1Edge s₁ s₂ (by rw [h1]; rfl) (by rw [h2]; rfl) ∈ z5AdjClauses),
        col (mk1 s₁ h1 x) ≠ col (mk1 s₂ h2 x) := by
      intro s₁ s₂ h1 h2 x hcl
      apply hcol
      refine ⟨z5MkEq1Edge s₁ s₂ (by rw [h1]; rfl) (by rw [h2]; rfl), hcl,
        fun j ↦ by fin_cases j <;> rfl, (z5Prog_eval_eq2 B _).mpr rfl⟩
    have hind_bool : ∀ (a : Fin 5) (x : B),
        col (mk1 (.ind a) rfl x) = cT ∨ col (mk1 (.ind a) rfl x) = cF := fun a x ↦ by
      refine z5Two hTF hTN hFN ?_
      rw [← hpal2 x]
      refine heq1 (.ind a) (.pal 2) rfl rfl x (mem_z5AdjClauses_iff.mpr (Or.inr (Or.inl ?_)))
      exact List.mem_map.mpr ⟨a, List.mem_finRange a, rfl⟩
    have hatMostOne : ∀ (x : B) (a b : Fin 5),
        col (mk1 (.ind a) rfl x) = cT → col (mk1 (.ind b) rfl x) = cT → a = b := by
      intro x a b ha hb
      by_contra hne
      suffices hlt : ∀ (u v : Fin 5) (huv : u < v),
          ¬ (col (mk1 (.ind u) rfl x) = cT ∧ col (mk1 (.ind v) rfl x) = cT) by
        rcases lt_or_gt_of_ne hne with h | h
        · exact hlt a b h ⟨ha, hb⟩
        · exact hlt b a h ⟨hb, ha⟩
      intro u v huv ⟨hu, hv⟩
      have hmemA : ∀ cl ∈ [ z5MkEq1Edge (.atMostOne u v huv 0) (.atMostOne u v huv 1) rfl rfl,
            z5MkEq1Edge (.atMostOne u v huv 0) (.pal 1) rfl rfl,
            z5MkEq1Edge (.atMostOne u v huv 1) (.pal 1) rfl rfl,
            z5MkEq1Edge (.ind u) (.atMostOne u v huv 0) rfl rfl,
            z5MkEq1Edge (.ind v) (.atMostOne u v huv 1) rfl rfl ],
          cl ∈ z5AdjClauses := fun cl hcl ↦
        mem_z5AdjClauses_iff.mpr (Or.inr (Or.inr (Or.inl
          (List.mem_flatMap.mpr ⟨u, List.mem_finRange u,
            List.mem_flatMap.mpr ⟨v, List.mem_finRange v, by
              simp only [huv, ↓reduceDIte]; exact hcl⟩⟩))))
      have h01 := heq1 (.atMostOne u v huv 0) (.atMostOne u v huv 1) rfl rfl x (hmemA _ z5Mem0)
      have h0F : col (mk1 (.atMostOne u v huv 0) rfl x) ≠ cF :=
        hpal1 x ▸ heq1 (.atMostOne u v huv 0) (.pal 1) rfl rfl x (hmemA _ (z5MemS z5Mem0))
      have h1F : col (mk1 (.atMostOne u v huv 1) rfl x) ≠ cF :=
        hpal1 x ▸ heq1 (.atMostOne u v huv 1) (.pal 1) rfl rfl x
          (hmemA _ (z5MemS (z5MemS z5Mem0)))
      have h0T : col (mk1 (.atMostOne u v huv 0) rfl x) ≠ cT :=
        hu ▸ (heq1 (.ind u) (.atMostOne u v huv 0) rfl rfl x
          (hmemA _ (z5MemS (z5MemS (z5MemS z5Mem0))))).symm
      have h1T : col (mk1 (.atMostOne u v huv 1) rfl x) ≠ cT :=
        hv ▸ (heq1 (.ind v) (.atMostOne u v huv 1) rfl rfl x
          (hmemA _ (z5MemS (z5MemS (z5MemS (z5MemS z5Mem0)))))).symm
      exact h01 ((z5Third hTN.symm hFN.symm hTF h0T h0F).trans
        (z5Third hTN.symm hFN.symm hTF h1T h1F).symm)
    have hatLeastOne : ∀ x : B, ∃ a : Fin 5, col (mk1 (.ind a) rfl x) = cT := by
      intro x
      by_contra hnone
      push Not at hnone
      have hallF : ∀ a : Fin 5, col (mk1 (.ind a) rfl x) = cF := fun a ↦
        (hind_bool a x).resolve_left (hnone a)
      have horStep : ∀ (s : Fin 3) (h1 : z5SortDom (z5OrInput1 s) = .dom1)
          (h2 : z5SortDom (z5OrInput2 s) = .dom1),
          col (mk1 (z5OrInput1 s) h1 x) = cF → col (mk1 (z5OrInput2 s) h2 x) = cF →
          col (mk1 (.orMid s 2) rfl x) = cF := by
        intro s h1 h2 hs₁ hs₂
        have hmemO : ∀ cl ∈ [ z5MkEq1Edge (.orMid s 0) (.orMid s 1) rfl rfl,
              z5MkEq1Edge (.orMid s 1) (.orMid s 2) rfl rfl,
              z5MkEq1Edge (.orMid s 2) (.orMid s 0) rfl rfl,
              z5MkEq1Edge (.orMid s 2) (.pal 2) rfl rfl,
              z5MkEq1Edge (z5OrInput1 s) (.orMid s 0) (z5OrInput1_ar s) rfl,
              z5MkEq1Edge (z5OrInput2 s) (.orMid s 1) (z5OrInput2_ar s) rfl ],
            cl ∈ z5AdjClauses := fun cl hcl ↦
          mem_z5AdjClauses_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inl
            (List.mem_flatMap.mpr ⟨s, List.mem_finRange s, hcl⟩)))))
        have h2N : col (mk1 (.orMid s 2) rfl x) ≠ cN :=
          hpal2 x ▸ heq1 (.orMid s 2) (.pal 2) rfl rfl x
            (hmemO _ (z5MemS (z5MemS (z5MemS z5Mem0))))
        refine (z5Two hTF hTN hFN h2N).resolve_left fun h2T ↦ ?_
        have h01 := heq1 (.orMid s 0) (.orMid s 1) rfl rfl x (hmemO _ z5Mem0)
        have h12 : col (mk1 (.orMid s 1) rfl x) ≠ cT :=
          h2T ▸ heq1 (.orMid s 1) (.orMid s 2) rfl rfl x (hmemO _ (z5MemS z5Mem0))
        have h02 : col (mk1 (.orMid s 0) rfl x) ≠ cT :=
          h2T ▸ (heq1 (.orMid s 2) (.orMid s 0) rfl rfl x
            (hmemO _ (z5MemS (z5MemS z5Mem0)))).symm
        have h0F : col (mk1 (.orMid s 0) rfl x) ≠ cF :=
          hs₁ ▸ (heq1 (z5OrInput1 s) (.orMid s 0) h1 rfl x
            (hmemO _ (z5MemS (z5MemS (z5MemS (z5MemS z5Mem0)))))).symm
        have h1F : col (mk1 (.orMid s 1) rfl x) ≠ cF :=
          hs₂ ▸ (heq1 (z5OrInput2 s) (.orMid s 1) h2 rfl x
            (hmemO _ (z5MemS (z5MemS (z5MemS (z5MemS (z5MemS z5Mem0))))))).symm
        exact h01 ((z5Third hTN.symm hFN.symm hTF h02 h0F).trans
          (z5Third hTN.symm hFN.symm hTF h12 h1F).symm)
      have hm0 : col (mk1 (.orMid 0 2) rfl x) = cF := horStep 0 rfl rfl (hallF 0) (hallF 1)
      have hm1 : col (mk1 (.orMid 1 2) rfl x) = cF := horStep 1 rfl rfl hm0 (hallF 2)
      have hm2 : col (mk1 (.orMid 2 2) rfl x) = cF := horStep 2 rfl rfl hm1 (hallF 3)
      have hmemF : ∀ cl ∈ [ z5MkEq1Edge (.orFinal 0) (.orFinal 1) rfl rfl,
            z5MkEq1Edge (.orFinal 0) (.pal 0) rfl rfl,
            z5MkEq1Edge (.orFinal 1) (.pal 0) rfl rfl,
            z5MkEq1Edge (.orMid 2 2) (.orFinal 0) rfl rfl,
            z5MkEq1Edge (.ind 4) (.orFinal 1) rfl rfl ], cl ∈ z5AdjClauses := fun cl hcl ↦
        mem_z5AdjClauses_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hcl)))))
      have hf01 := heq1 (.orFinal 0) (.orFinal 1) rfl rfl x (hmemF _ z5Mem0)
      have hf0T : col (mk1 (.orFinal 0) rfl x) ≠ cT :=
        hpal0 x ▸ heq1 (.orFinal 0) (.pal 0) rfl rfl x (hmemF _ (z5MemS z5Mem0))
      have hf1T : col (mk1 (.orFinal 1) rfl x) ≠ cT :=
        hpal0 x ▸ heq1 (.orFinal 1) (.pal 0) rfl rfl x (hmemF _ (z5MemS (z5MemS z5Mem0)))
      have hf0F : col (mk1 (.orFinal 0) rfl x) ≠ cF :=
        hm2 ▸ (heq1 (.orMid 2 2) (.orFinal 0) rfl rfl x
          (hmemF _ (z5MemS (z5MemS (z5MemS z5Mem0))))).symm
      have hf1F : col (mk1 (.orFinal 1) rfl x) ≠ cF :=
        hallF 4 ▸ (heq1 (.ind 4) (.orFinal 1) rfl rfl x
          (hmemF _ (z5MemS (z5MemS (z5MemS (z5MemS z5Mem0)))))).symm
      exact hf01 ((z5Third hTN.symm hFN.symm hTF hf0T hf0F).trans
        (z5Third hTN.symm hFN.symm hTF hf1T hf1F).symm)
    choose val hval using hatLeastOne
    refine inCSP_iff.mpr ⟨{ toFun := fun x ↦ z5OfFin (val x)
                            map_fun' := fun fn ↦ isEmptyElim fn
                            map_rel' := fun {r} R t ht ↦ ?_ }⟩
    change (fun j ↦ z5OfFin (val (t j))) ∈ R.1
    by_contra hnot
    have hr1 : 1 ≤ r := R.2.1
    have hr3 : r ≤ 3 := R.2.2.1
    have hrcases : r = 1 ∨ r = 2 ∨ r = 3 := by omega
    rcases hrcases with rfl | rfl | rfl
    · -- `r = 1`: `forb1 (val (t 0))` vertex exists at `t 0` and gives contradiction.
      let a := val (t 0)
      have hdom : (fun _ : Fin (z5Prog.idbArity (z5SDom (z5eS (.forb1 a)))) ↦ t 0) ∈
          z5Prog.eval B (z5SDom (z5eS (.forb1 a))) := by
        have hev : (fun _ : Fin (z5Prog.idbArity (z5eI (.forb1 a))) ↦ t 0) ∈
            z5Prog.eval B (z5eI (.forb1 a)) := by
          refine (z5Prog_eval_forb1 B a _).mpr ⟨R, ?_, ?_⟩
          · intro hmem
            apply hnot
            have heq : (fun j : Fin 1 ↦ z5OfFin (val (t j))) = (fun _ : Fin 1 ↦ z5OfFin a) :=
              funext fun i ↦ by fin_cases i; rfl
            rwa [heq]
          · have heq : (fun _ : Fin 1 ↦ t 0) = t := funext fun i ↦ by fin_cases i; rfl
            rwa [heq]
        exact z5Prog_eval_cast (z5SDom_eS (.forb1 a)).symm hev
      let v1 : z5ToThreeColInterp.Model B := ⟨z5eS (.forb1 a), _, hdom⟩
      have hmem1 : ∀ cl ∈ [ z5MkEq1Edge (.forb1 a) (.pal 1) rfl rfl,
            z5MkEq1Edge (.forb1 a) (.pal 2) rfl rfl,
            z5MkEq1Edge (.forb1 a) (.ind a) rfl rfl ], cl ∈ z5AdjClauses := fun cl hcl ↦
        mem_z5AdjClauses_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          (List.mem_flatMap.mpr ⟨a, List.mem_finRange a, hcl⟩)))))))
      have hv1F : col v1 ≠ cF := by
        rw [← hpal1 (t 0)]; apply hcol
        exact ⟨z5MkEq1Edge (.forb1 a) (.pal 1) rfl rfl, hmem1 _ z5Mem0,
          fun j ↦ by fin_cases j <;> rfl, (z5Prog_eval_eq2 B _).mpr rfl⟩
      have hv1N : col v1 ≠ cN := by
        rw [← hpal2 (t 0)]; apply hcol
        exact ⟨z5MkEq1Edge (.forb1 a) (.pal 2) rfl rfl, hmem1 _ (z5MemS z5Mem0),
          fun j ↦ by fin_cases j <;> rfl, (z5Prog_eval_eq2 B _).mpr rfl⟩
      have hv1T : col v1 ≠ cT := by
        rw [← hval (t 0)]; apply hcol
        exact ⟨z5MkEq1Edge (.forb1 a) (.ind a) rfl rfl, hmem1 _ (z5MemS (z5MemS z5Mem0)),
          fun j ↦ by fin_cases j <;> rfl, (z5Prog_eval_eq2 B _).mpr rfl⟩
      exact hv1T (z5Third hTF hTN hFN hv1F hv1N)
    · -- `r = 2`: `forb2 (val ∘ t)` vertices exist at `t` and contradict `NAND`.
      let a : Fin 2 → Fin 5 := fun j ↦ val (t j)
      have h2 (side : Fin 2) : z5Prog.idbArity (z5SDom (z5eS (.forb2 a side))) = 2 := by
        change z5Ar _ = 2; rw [z5SDom_eS, z5Ar_eI]; rfl
      have hdom : ∀ side : Fin 2,
          (fun i : Fin (z5Prog.idbArity (z5SDom (z5eS (.forb2 a side)))) ↦
            t (Fin.cast (h2 side) i)) ∈
          z5Prog.eval B (z5SDom (z5eS (.forb2 a side))) := fun side ↦ by
        have hev : (fun i : Fin (z5Prog.idbArity (z5eI (.forb2 a))) ↦
            t (Fin.cast (z5Ar_eI (.forb2 a)) i)) ∈ z5Prog.eval B (z5eI (.forb2 a)) :=
          (z5Prog_eval_forb2 B a _).mpr ⟨R, hnot, ht⟩
        exact z5Prog_eval_cast (z5SDom_eS (.forb2 a side)).symm hev
      let v0 : z5ToThreeColInterp.Model B := ⟨z5eS (.forb2 a 0), _, hdom 0⟩
      let v1 : z5ToThreeColInterp.Model B := ⟨z5eS (.forb2 a 1), _, hdom 1⟩
      have hmem2 : ∀ cl ∈ [ z5MkEq2Self (.forb2 a 0) (.forb2 a 1) rfl rfl,
            z5MkEq2To1 (.forb2 a 0) (.pal 1) 0 rfl rfl,
            z5MkEq2To1 (.forb2 a 1) (.pal 1) 1 rfl rfl,
            z5MkEq2To1 (.forb2 a 0) (.ind (a 0)) 0 rfl rfl,
            z5MkEq2To1 (.forb2 a 1) (.ind (a 1)) 1 rfl rfl ], cl ∈ z5AdjClauses := fun cl hcl ↦
        mem_z5AdjClauses_iff.mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          (List.mem_flatMap.mpr ⟨a, Finset.mem_toList.mpr (Finset.mem_univ a), hcl⟩))))))))
      have hv01 : col v0 ≠ col v1 := hcol v0 v1
        ⟨z5MkEq2Self (.forb2 a 0) (.forb2 a 1) rfl rfl, hmem2 _ z5Mem0,
          fun j ↦ by fin_cases j <;> rfl, (z5Prog_eval_eq4 B _).mpr ⟨rfl, rfl⟩⟩
      have hv0F : col v0 ≠ cF := hpal1 (t 0) ▸ hcol v0 (mk1 (.pal 1) rfl (t 0))
        ⟨z5MkEq2To1 (.forb2 a 0) (.pal 1) 0 rfl rfl, hmem2 _ (z5MemS z5Mem0),
          fun j ↦ by fin_cases j <;> rfl, (z5Prog_eval_eq2 B _).mpr rfl⟩
      have hv1F : col v1 ≠ cF := hpal1 (t 1) ▸ hcol v1 (mk1 (.pal 1) rfl (t 1))
        ⟨z5MkEq2To1 (.forb2 a 1) (.pal 1) 1 rfl rfl, hmem2 _ (z5MemS (z5MemS z5Mem0)),
          fun j ↦ by fin_cases j <;> rfl, (z5Prog_eval_eq2 B _).mpr rfl⟩
      have hv0T : col v0 ≠ cT := hval (t 0) ▸ hcol v0 (mk1 (.ind (a 0)) rfl (t 0))
        ⟨z5MkEq2To1 (.forb2 a 0) (.ind (a 0)) 0 rfl rfl,
          hmem2 _ (z5MemS (z5MemS (z5MemS z5Mem0))),
          fun j ↦ by fin_cases j <;> rfl, (z5Prog_eval_eq2 B _).mpr rfl⟩
      have hv1T : col v1 ≠ cT := hval (t 1) ▸ hcol v1 (mk1 (.ind (a 1)) rfl (t 1))
        ⟨z5MkEq2To1 (.forb2 a 1) (.ind (a 1)) 1 rfl rfl,
          hmem2 _ (z5MemS (z5MemS (z5MemS (z5MemS z5Mem0)))),
          fun j ↦ by fin_cases j <;> rfl, (z5Prog_eval_eq2 B _).mpr rfl⟩
      exact hv01 ((z5Third hTN.symm hFN.symm hTF hv0T hv0F).trans
        (z5Third hTN.symm hFN.symm hTF hv1T hv1F).symm)
    · -- `r = 3`: `forb3 (val ∘ t)` vertices exist at `t` and contradict AND+NAND.
      exact z5Back_forb3 B col hcol hTF hTN hFN hpal1 hpal2 val hval R t ht hnot

public section

/-! ### Datalog$^\cup$-Reduction from `CSP(ℤ_5^[3])` to `ThreeColorable` and Lemma 5.3 -/

/-- **Datalog$^\cup$-reduction from `CSP(ℤ_5^[3])` to `ThreeColorable`** (`journalVersion.tex:2024`,
cited from Dalmau–Opršal [2024]). -/
theorem datalogUnionReduces_cosetZ5_threeColorable :
    let _ : (CosetLang (Multiplicative (ZMod 5)) 3).Structure (Multiplicative (ZMod 5)) :=
      cosetTemplate (Multiplicative (ZMod 5)) 3
    DatalogUnionReduces
      (CSPClass (CosetLang (Multiplicative (ZMod 5)) 3) (Multiplicative (ZMod 5)))
      Cslib.Logic.FO.graph.ThreeColorable.{0} := by
  dsimp only
  let _ : Z5Lang.Structure (Multiplicative (ZMod 5)) := cosetTemplate (Multiplicative (ZMod 5)) 3
  refine datalogUnionReduces_iff.mpr ⟨z5ToThreeColInterp, fun B _ ↦ ?_⟩
  rw [mem_cspClass_iff]
  exact ⟨z5ToThreeCol_forward B, z5ToThreeCol_backward B⟩

/-- **Lemma 5.3 (`lem:not-datalog-reducible`)**: `ThreeColorable` (`CSP(K_3)`) is not
Datalog$^\cup$-reducible to `CSP(OR_T[ℤ_2^[3], ℤ_3^[3]])`. -/
theorem lem_not_datalog_reducible :
    let _ : (CosetLang (Multiplicative (ZMod 2)) 3).Structure (Multiplicative (ZMod 2)) :=
      cosetTemplate (Multiplicative (ZMod 2)) 3
    let _ : (CosetLang (Multiplicative (ZMod 3)) 3).Structure (Multiplicative (ZMod 3)) :=
      cosetTemplate (Multiplicative (ZMod 3)) 3
    let _ : (orLang (CosetLang (Multiplicative (ZMod 2)) 3)
        (CosetLang (Multiplicative (ZMod 3)) 3)).Structure
        (OrElem (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3))) := orTractableStruct
    ¬ DatalogUnionReduces
        Cslib.Logic.FO.graph.ThreeColorable.{0}
        (CSPClass (orLang (CosetLang (Multiplicative (ZMod 2)) 3)
            (CosetLang (Multiplicative (ZMod 3)) 3))
          (OrElem (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3)))) := by
  dsimp only
  let _ : (CosetLang (Multiplicative (ZMod 2)) 3).Structure (Multiplicative (ZMod 2)) :=
    cosetTemplate (Multiplicative (ZMod 2)) 3
  let _ : (CosetLang (Multiplicative (ZMod 3)) 3).Structure (Multiplicative (ZMod 3)) :=
    cosetTemplate (Multiplicative (ZMod 3)) 3
  let _ : (orLang (CosetLang (Multiplicative (ZMod 2)) 3)
      (CosetLang (Multiplicative (ZMod 3)) 3)).Structure
      (OrElem (Multiplicative (ZMod 2)) (Multiplicative (ZMod 3))) := orTractableStruct
  let _ : Z5Lang.Structure (Multiplicative (ZMod 5)) :=
    cosetTemplate (Multiplicative (ZMod 5)) 3
  intro hred
  have hdef_3col : FPRDefinable ({2, 3} : Set ℕ) Cslib.Logic.FO.graph.ThreeColorable.{0} :=
    fprDefinable_orTractable_Z2_Z3.of_datalogUnionReduces hred
  have hdef_z5 : FPRDefinable ({2, 3} : Set ℕ) (CSPClass Z5Lang (Multiplicative (ZMod 5))) :=
    hdef_3col.of_datalogUnionReduces datalogUnionReduces_cosetZ5_threeColorable
  have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact not_fprDefinable_cosetCSP_zmod ({2, 3} : Set ℕ) (p := 5) (by simp) (r := 3) le_rfl hdef_z5

end

end Papers.arxiv_2407_09097
