module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Di Nola, Giacomo Lenzi, Brunella
   Gerla, "Tropicalization through the lens of {\L}ukasiewicz logic, with a topos theoretic
   perspective", arXiv:2409.08682 (v1), https://arxiv.org/abs/2409.08682. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.ModelTheory.Geometric.GeometricTheory
public import Papers.arxiv_2409_08682.ArithmeticToposPoints
public import Papers.arxiv_2409_08682.GeometricClasses

/-!
# Geometric Axiomatizability and First-Order Substructures of Flat Points

Formalizes the remainder of Section 4 (`arXiv:2409.08682v1`, `main.tex:606-617`) under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
- `ptLanguage`, `PTFunc`, `ptStructureOfFunctor`, `functorOfPtStructure`: first-order language
  with unary operations indexed by `PNat` and its bridge to actions `SingleObj PNat ⥤ Type w`.
- `ptGeomTheory`, `realize_ptGeomTheory_iff`, `isGeometricAxiomatizable_pt` (**Theorem 4.5**):
  countable infinitary geometric axiomatizability of flat points (`isIsomorphicToFlatPoint`).
- `pRat` (`ℚ_{>0}`) and `pInt` (`ℤ_{>0}`): additive scaling points, flatness witnesses,
  `exists_embedding_pRat_of_isFlatAction` (every `F : FlactCat.{0}` embeds into `pRat`), and
  `pIntSubstructure` (`pInt ≃[ptLanguage] pIntSubstructure`).
- **Refutation** of the elementary-substructure corollary (Corollary 4.3, `main.tex:614-617`): using
  `divisibleByTwoSentence` (`∀ x, ∃ y, F_2(y) = x`), we prove `pRat ⊨ divisibleByTwoSentence`
  and `¬ (pInt ⊨ divisibleByTwoSentence)`, refuting `pInt ≅[ptLanguage] pRat`,
  `Nonempty (pInt ↪ₑ[ptLanguage] pRat)`, `pIntSubstructure.IsElementary`, and the universal claim
  over all `FlactCat.{0}` and `ArithmeticPoint.{0}`.
- **Positive characterization** (`equivPRatOfSurjective`, `elementarilyEquivalent_pRat_iff`,
  `exists_elementaryEmbedding_pRat_iff`): a flat point `F : FlactCat.{0}` satisfies
  `F ≅[ptLanguage] pRat` (or embeds elementarily into `pRat`) iff every `F.map n` is surjective
  (in which case `F` is `ptLanguage`-isomorphic to `pRat`).
-/

public section

universe w

namespace Papers.arxiv_2409_08682

open CategoryTheory FirstOrder FirstOrder.Language

/-! ### Section 1: First-Order Language `ptLanguage` and Functor Bridge -/

section PTLanguage

/-- Function symbols for the first-order language of `PNat`-actions: a unary symbol `F_n` for
each positive integer `n : PNat`. -/
inductive PTFunc : ℕ → Type
  | mul : PNat → PTFunc 1
  deriving DecidableEq

/-- First-order language with unary function symbols `{F_n | n : PNat}` and no relations. -/
@[expose] def ptLanguage : Language.{0, 0} where
  Functions := PTFunc
  Relations := fun _ ↦ Empty

/-- The unary function symbol `F_n` in `ptLanguage`. -/
abbrev ptFuncSym (n : PNat) : ptLanguage.Functions 1 := PTFunc.mul n

namespace ptTerm

/-- Term application `F_n(t)` in `ptLanguage`. -/
@[expose] def mul {α : Type*} (n : PNat) (t : ptLanguage.Term α) : ptLanguage.Term α :=
  Functions.apply₁ (ptFuncSym n) t

theorem mul_def {α : Type*} (n : PNat) (t : ptLanguage.Term α) :
    mul n t = Functions.apply₁ (ptFuncSym n) t := rfl

@[simp]
theorem realize_mul {M : Type w} [ptLanguage.Structure M] {α : Type*}
    (v : α → M) (n : PNat) (t : ptLanguage.Term α) :
    (mul n t).realize v = Structure.funMap (ptFuncSym n) ![t.realize v] :=
  Term.realize_functions_apply₁

end ptTerm

/-- Explicit `ptLanguage.Structure M` built from an action `act : PNat → M → M`. -/
@[instance_reducible, expose]
def ptStructureRaw (M : Type w) (act : PNat → M → M) : ptLanguage.Structure M where
  funMap {_}
    | .mul n => fun xs ↦ act n (xs 0)
  RelMap {_} r := r.elim

@[simp]
theorem ptStructureRaw_funMap (M : Type w) (act : PNat → M → M) (n : PNat) (xs : Fin 1 → M) :
    @Structure.funMap ptLanguage M (ptStructureRaw M act) 1 (ptFuncSym n) xs = act n (xs 0) :=
  rfl

/-- `ptLanguage.Structure` on `F.obj (SingleObj.star PNat)` induced by a functor
`F : SingleObj PNat ⥤ Type w`. -/
@[instance_reducible, expose]
def ptStructureOfFunctor (F : SingleObj PNat ⥤ Type w) :
    ptLanguage.Structure (F.obj (SingleObj.star PNat)) where
  funMap {_}
    | .mul n => fun xs ↦
        F.map (X := SingleObj.star PNat) (Y := SingleObj.star PNat) n (xs 0)
  RelMap {_} r := r.elim

@[simp]
theorem ptStructureOfFunctor_funMap (F : SingleObj PNat ⥤ Type w) (n : PNat)
    (xs : Fin 1 → F.obj (SingleObj.star PNat)) :
    @Structure.funMap ptLanguage _ (ptStructureOfFunctor F) 1 (ptFuncSym n) xs =
      F.map (X := SingleObj.star PNat) (Y := SingleObj.star PNat) n (xs 0) :=
  rfl

/-- Extracts a functor `SingleObj PNat ⥤ Type w` from a `ptLanguage`-structure satisfying the
identity and multiplicativity action laws. -/
@[expose] def functorOfPtStructure (M : Type w) [S : ptLanguage.Structure M]
    (hone : ∀ x : M, S.funMap (ptFuncSym 1) ![x] = x)
    (hmul : ∀ (m n : PNat) (x : M),
      S.funMap (ptFuncSym (m * n)) ![x] = S.funMap (ptFuncSym m) ![S.funMap (ptFuncSym n) ![x] ]) :
    SingleObj PNat ⥤ Type w where
  obj _ := M
  map {X Y} (m : X ⟶ Y) := TypeCat.ofHom fun x : M ↦ S.funMap (ptFuncSym m) ![x]
  map_id _ := ConcreteCategory.hom_ext _ _ fun x ↦ hone x
  map_comp {X Y Z} (m : X ⟶ Y) (n : Y ⟶ Z) := ConcreteCategory.hom_ext _ _ fun x ↦ by
    simp only [types_comp_apply]
    change S.funMap (ptFuncSym (m ≫ n : PNat)) ![x] =
      S.funMap (ptFuncSym n) ![S.funMap (ptFuncSym m) ![x] ]
    rw [SingleObj.comp_as_mul PNat m n, hmul n m x]

@[simp]
theorem functorOfPtStructure_map (M : Type w) [S : ptLanguage.Structure M]
    (hone : ∀ x : M, S.funMap (ptFuncSym 1) ![x] = x)
    (hmul : ∀ (m n : PNat) (x : M),
      S.funMap (ptFuncSym (m * n)) ![x] = S.funMap (ptFuncSym m) ![S.funMap (ptFuncSym n) ![x] ])
    (m : PNat) (x : M) :
    (functorOfPtStructure M hone hmul).map
      (X := SingleObj.star PNat) (Y := SingleObj.star PNat) m x = S.funMap (ptFuncSym m) ![x] :=
  rfl

theorem ptStructureOfFunctor_functorOfPtStructure (M : Type w) [S : ptLanguage.Structure M]
    (hone : ∀ x : M, S.funMap (ptFuncSym 1) ![x] = x)
    (hmul : ∀ (m n : PNat) (x : M),
      S.funMap (ptFuncSym (m * n)) ![x] = S.funMap (ptFuncSym m) ![S.funMap (ptFuncSym n) ![x] ]) :
    ptStructureOfFunctor (functorOfPtStructure M hone hmul) = S := by
  apply Language.Structure.ext <;> funext n s xs
  · cases s with
    | mul k => exact congrArg (S.funMap (ptFuncSym k)) (funext fun i ↦ by fin_cases i; rfl)
  · exact s.elim

/-- Class of `ptLanguage`-structures isomorphic to a flat action `F : FlactCat.{w}`. -/
@[expose] def isIsomorphicToFlatPoint (M : Type w) [ptLanguage.Structure M] : Prop :=
  ∃ F : FlactCat.{w},
    Nonempty (@Language.Equiv ptLanguage M (F.functor.obj (SingleObj.star PNat))
      ‹_› (ptStructureOfFunctor F.functor))

theorem isIsomorphicToFlatPoint_def (M : Type w) [ptLanguage.Structure M] :
    isIsomorphicToFlatPoint M =
      (∃ F : FlactCat.{w},
        Nonempty (@Language.Equiv ptLanguage M (F.functor.obj (SingleObj.star PNat))
          ‹_› (ptStructureOfFunctor F.functor))) := rfl

end PTLanguage

/-! ### Section 2: Geometric Theory `ptGeomTheory` and Geometric Axiomatizability -/

section GeomTheory

private abbrev ptVar {k : ℕ} (i : Fin k) : ptLanguage.Term (Empty ⊕ Fin k) := .var (.inr i)

private def encodePNatPNat (p : PNat × PNat) : ℕ := pairNat p.1 p.2

private lemma encodePNatPNat_inj : Function.Injective encodePNatPNat := fun _ _ h ↦
  let ⟨h1, h2⟩ := pairNat_inj h
  Prod.ext (PNat.coe_inj.mp h1) (PNat.coe_inj.mp h2)

private abbrev ptIdSequent : ptLanguage.GeometricSequent ℕ :=
  ⟨1, ⊤, .equal (ptTerm.mul 1 (ptVar 0)) (ptVar 0)⟩

private abbrev ptMulSequent (m n : PNat) : ptLanguage.GeometricSequent ℕ :=
  ⟨1, ⊤, .equal (ptTerm.mul (m * n) (ptVar 0)) (ptTerm.mul m (ptTerm.mul n (ptVar 0)))⟩

private abbrev ptNonemptySequent : ptLanguage.GeometricSequent ℕ :=
  ⟨0, ⊤, .ex (.equal (ptVar 0) (ptVar 0))⟩

private noncomputable abbrev ptFlatConeSequent : ptLanguage.GeometricSequent ℕ :=
  ⟨2, ⊤, GeometricFormula.iSupAlong encodePNatPNat fun p ↦
    .ex (.equal (ptTerm.mul p.1 (.var (.inr 2))) (.var (.inr 0)) ⊓
      .equal (ptTerm.mul p.2 (.var (.inr 2))) (.var (.inr 1)))⟩

private abbrev ptFlatCancelSequent (m n : PNat) : ptLanguage.GeometricSequent ℕ :=
  ⟨1, .equal (ptTerm.mul m (ptVar 0)) (ptTerm.mul n (ptVar 0)), ⊥⟩

/-- Countable infinitary geometric theory axiomatizing flat `PNat`-actions in `ptLanguage`. -/
noncomputable def ptGeomTheory : GeometricTheory ptLanguage ℕ :=
  {ptIdSequent, ptNonemptySequent, ptFlatConeSequent} ∪
    { s | ∃ m n : PNat, s = ptMulSequent m n } ∪
    { s | ∃ m n : PNat, m ≠ n ∧ s = ptFlatCancelSequent m n }

private lemma ptGeomTheory_realize_of_isFlatAction (F : FlactCat.{w}) :
    @GeometricTheory.Realize ptLanguage ℕ ptGeomTheory
      (F.functor.obj (SingleObj.star PNat)) (ptStructureOfFunctor F.functor) := by
  let _ := ptStructureOfFunctor F.functor
  let star : ArithmeticSite := SingleObj.star PNat
  intro s hs
  simp only [ptGeomTheory, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
    Set.mem_ofPred_eq] at hs
  rcases hs with ((rfl | rfl | rfl) | ⟨m, n, rfl⟩) | ⟨m, n, hne, rfl⟩
  · intro xs _
    simp only [GeometricFormula.realize_equal, ptTerm.realize_mul, Term.realize_var,
      Sum.elim_inr, ptStructureOfFunctor_funMap, Matrix.cons_val_zero]
    exact congrArg (fun φ ↦ φ (xs 0)) (F.functor.map_id star)
  · intro _ _
    simp only [GeometricFormula.realize_ex, GeometricFormula.realize_equal, Term.realize_var,
      Sum.elim_inr]
    exact ⟨F.isFlat.1.some, trivial⟩
  · intro xs _
    simp only [GeometricFormula.realize_iSupAlong encodePNatPNat_inj,
      GeometricFormula.realize_ex, GeometricFormula.realize_inf, GeometricFormula.realize_equal,
      ptTerm.realize_mul, Term.realize_var, Sum.elim_inr, ptStructureOfFunctor_funMap,
      Matrix.cons_val_zero]
    obtain ⟨m, n, u, hm, hn⟩ := F.isFlat.2.1 (xs 0) (xs 1)
    exact ⟨(m, n), u, hm, hn⟩
  · intro xs _
    simp only [GeometricFormula.realize_equal, ptTerm.realize_mul, Term.realize_var,
      Sum.elim_inr, ptStructureOfFunctor_funMap, Matrix.cons_val_zero]
    change F.functor.map (X := star) (Y := star) (m * n) (xs 0) =
      F.functor.map (X := star) (Y := star) m
        (F.functor.map (X := star) (Y := star) n (xs 0))
    rw [← SingleObj.comp_as_mul PNat n m, F.functor.map_comp, types_comp_apply]
  · intro xs hxs
    simp only [GeometricFormula.realize_equal, ptTerm.realize_mul, Term.realize_var,
      Sum.elim_inr, ptStructureOfFunctor_funMap, Matrix.cons_val_zero,
      GeometricFormula.realize_bot] at hxs ⊢
    obtain ⟨p, _, hp, _⟩ := F.isFlat.2.2 m n (xs 0) _ rfl hxs.symm
    exact hne (mul_right_cancel hp)

/-- A `ptLanguage`-structure models `ptGeomTheory` if and only if it is isomorphic to a flat
action in `FlactCat`. -/
theorem realize_ptGeomTheory_iff (M : Type w) [S : ptLanguage.Structure M] :
    ptGeomTheory.Realize M ↔ isIsomorphicToFlatPoint M := by
  constructor
  · intro hM
    have hmem : ∀ s ∈ ({ptIdSequent, ptNonemptySequent, ptFlatConeSequent} :
        Set (ptLanguage.GeometricSequent ℕ)), s.Realize M :=
      fun s hs ↦ hM s (Set.mem_union_left _ (Set.mem_union_left _ hs))
    have hone : ∀ x : M, S.funMap (ptFuncSym 1) ![x] = x := fun x ↦ by
      have h := hmem ptIdSequent (by simp) ![x] trivial
      simpa only [GeometricFormula.realize_equal, ptTerm.realize_mul, Term.realize_var,
        Sum.elim_inr, Matrix.cons_val_zero] using h
    have hmul : ∀ (m n : PNat) (x : M),
        S.funMap (ptFuncSym (m * n)) ![x] =
          S.funMap (ptFuncSym m) ![S.funMap (ptFuncSym n) ![x] ] := fun m n x ↦ by
      have h := hM (ptMulSequent m n)
        (Set.mem_union_left _ (Set.mem_union_right _ ⟨m, n, rfl⟩)) ![x] trivial
      simpa only [GeometricFormula.realize_equal, ptTerm.realize_mul, Term.realize_var,
        Sum.elim_inr, Matrix.cons_val_zero] using h
    let F := functorOfPtStructure M hone hmul
    have hne : Nonempty (F.obj (SingleObj.star PNat)) := by
      have h := hmem ptNonemptySequent (by simp) ![] trivial
      simp only [GeometricFormula.realize_ex, GeometricFormula.realize_equal, Term.realize_var,
        Sum.elim_inr] at h
      exact ⟨h.choose⟩
    have hcone : ∀ y z : F.obj (SingleObj.star PNat),
        ∃ (m n : PNat) (u : F.obj (SingleObj.star PNat)), F.map m u = y ∧ F.map n u = z := by
      intro y z
      have h := hmem ptFlatConeSequent (by simp) ![y, z] trivial
      simp only [GeometricFormula.realize_iSupAlong encodePNatPNat_inj,
        GeometricFormula.realize_ex, GeometricFormula.realize_inf, GeometricFormula.realize_equal,
        ptTerm.realize_mul, Term.realize_var, Sum.elim_inr] at h
      obtain ⟨⟨m, n⟩, u, hm, hn⟩ := h
      exact ⟨m, n, u, hm, hn⟩
    have hcan : ∀ (m n : PNat) (y v : F.obj (SingleObj.star PNat)),
        F.map m y = v → F.map n y = v →
          ∃ (p : PNat) (z : F.obj (SingleObj.star PNat)), m * p = n * p ∧ F.map p z = y := by
      intro m n y v hm hn
      by_cases heq : m = n
      · exact ⟨1, y, congrArg (· * 1) heq, hone y⟩
      · exfalso
        have h := hM (ptFlatCancelSequent m n)
          (Set.mem_union_right _ ⟨m, n, heq, rfl⟩) ![y]
        simp only [GeometricFormula.realize_equal, ptTerm.realize_mul, Term.realize_var,
          Sum.elim_inr, GeometricFormula.realize_bot] at h
        exact h (hm.trans hn.symm)
    let Fflat : FlactCat.{w} := ⟨F, hne, hcone, hcan⟩
    refine ⟨Fflat, ⟨@Language.Equiv.mk ptLanguage M (Fflat.functor.obj (SingleObj.star PNat))
      S (ptStructureOfFunctor Fflat.functor) (Equiv.refl M) ?_ (fun r ↦ r.elim)⟩⟩
    intro n fn xs
    cases fn with
    | mul k =>
      exact congrArg (S.funMap (ptFuncSym k)) (funext fun i ↦ by fin_cases i; rfl)
  · rintro ⟨F, ⟨e⟩⟩
    let _ := ptStructureOfFunctor F.functor
    exact (ptGeomTheory.realize_equiv e).2 (ptGeomTheory_realize_of_isFlatAction F)

/-- The class of `ptLanguage`-structures isomorphic to flat points is geometrically axiomatizable
over `ptLanguage` with countable branching. -/
theorem isGeometricAxiomatizable_pt :
    ptLanguage.IsGeometricAxiomatizable ℕ isIsomorphicToFlatPoint.{w} :=
  ⟨ptGeomTheory, fun M _ ↦ (realize_ptGeomTheory_iff M).symm⟩

/-- Every point of the arithmetic topos induces a flat `ptLanguage`-structure via its fiber. -/
theorem isIsomorphicToFlatPoint_of_arithmeticPoint (Φ : ArithmeticPoint.{w}) :
    @isIsomorphicToFlatPoint (Φ.fiber.obj (SingleObj.star PNat))
      (ptStructureOfFunctor Φ.fiber) :=
  let F : FlactCat.{w} := ⟨Φ.fiber, (isFlatAction_iff_isCofiltered Φ.fiber).mpr Φ.isCofiltered⟩
  let _ := ptStructureOfFunctor F.functor
  ⟨F, ⟨Language.Equiv.refl ptLanguage (F.functor.obj (SingleObj.star PNat))⟩⟩

end GeomTheory

/-! ### Section 3: Additive Points `pRat` (`ℚ_{>0}`) and `pInt` (`ℤ_{>0}`), and Embeddings -/

section AdditivePoints

/-- Positive rational numbers `ℚ_{>0}`, carrier of the additive point `p_ℚ`. -/
@[ext] structure pRat : Type where
  /-- Underlying positive rational number. -/
  val : ℚ
  /-- Positivity witness. -/
  pos : 0 < val

/-- Positive integers `ℤ_{>0}`, carrier of the additive point `p_ℤ`. -/
@[ext] structure pInt : Type where
  /-- Underlying positive integer. -/
  val : ℤ
  /-- Positivity witness. -/
  pos : 0 < val

instance instNonemptyPRat : Nonempty pRat := ⟨⟨1, one_pos⟩⟩
instance instNonemptyPInt : Nonempty pInt := ⟨⟨1, one_pos⟩⟩

instance instPtStructurePRat : ptLanguage.Structure pRat :=
  ptStructureRaw pRat fun n q ↦ ⟨(n : ℚ) * q.val, mul_pos (Nat.cast_pos.mpr n.pos) q.pos⟩

instance instPtStructurePInt : ptLanguage.Structure pInt :=
  ptStructureRaw pInt fun n k ↦ ⟨(n : ℤ) * k.val, mul_pos (Int.natCast_pos.mpr n.pos) k.pos⟩

@[simp]
theorem pRat_funMap (n : PNat) (xs : Fin 1 → pRat) :
    Structure.funMap (L := ptLanguage) (ptFuncSym n) xs =
      ⟨(n : ℚ) * (xs 0).val, mul_pos (Nat.cast_pos.mpr n.pos) (xs 0).pos⟩ := rfl

@[simp]
theorem pInt_funMap (n : PNat) (xs : Fin 1 → pInt) :
    Structure.funMap (L := ptLanguage) (ptFuncSym n) xs =
      ⟨(n : ℤ) * (xs 0).val, mul_pos (Int.natCast_pos.mpr n.pos) (xs 0).pos⟩ := rfl

theorem pRat_funMap_one (q : pRat) :
    Structure.funMap (L := ptLanguage) (ptFuncSym 1) ![q] = q :=
  pRat.ext <| by simp

theorem pRat_funMap_mul (m n : PNat) (q : pRat) :
    Structure.funMap (L := ptLanguage) (ptFuncSym (m * n)) ![q] =
      Structure.funMap (L := ptLanguage) (ptFuncSym m)
        ![Structure.funMap (L := ptLanguage) (ptFuncSym n) ![q] ] :=
  pRat.ext <| by simp [PNat.mul_coe, mul_assoc]

theorem pInt_funMap_one (k : pInt) :
    Structure.funMap (L := ptLanguage) (ptFuncSym 1) ![k] = k :=
  pInt.ext <| by simp

theorem pInt_funMap_mul (m n : PNat) (k : pInt) :
    Structure.funMap (L := ptLanguage) (ptFuncSym (m * n)) ![k] =
      Structure.funMap (L := ptLanguage) (ptFuncSym m)
        ![Structure.funMap (L := ptLanguage) (ptFuncSym n) ![k] ] :=
  pInt.ext <| by simp [PNat.mul_coe, mul_assoc]

/-- Action functor `SingleObj PNat ⥤ Type` underlying `pRat`. -/
@[expose] def pRatFunctor : SingleObj PNat ⥤ Type :=
  functorOfPtStructure pRat pRat_funMap_one pRat_funMap_mul

/-- Action functor `SingleObj PNat ⥤ Type` underlying `pInt`. -/
@[expose] def pIntFunctor : SingleObj PNat ⥤ Type :=
  functorOfPtStructure pInt pInt_funMap_one pInt_funMap_mul

theorem pRat_isFlatAction : IsFlatAction pRatFunctor := by
  refine ⟨⟨⟨1, one_pos⟩⟩, fun (y z : pRat) ↦ ?_, fun m n (y w : pRat) hm hn ↦ ?_⟩
  · let dy : ℕ := y.val.den
    let dz : ℕ := z.val.den
    have hyn : 0 < y.val.num := Rat.num_pos.mpr y.pos
    have hzn : 0 < z.val.num := Rat.num_pos.mpr z.pos
    let m : PNat := ⟨y.val.num.natAbs * dz,
      mul_pos (Int.natAbs_pos.mpr hyn.ne') z.val.den_nz.bot_lt⟩
    let n : PNat := ⟨z.val.num.natAbs * dy,
      mul_pos (Int.natAbs_pos.mpr hzn.ne') y.val.den_nz.bot_lt⟩
    let u : pRat := ⟨1 / ((dy : ℚ) * dz),
      one_div_pos.mpr (mul_pos (Nat.cast_pos.mpr y.val.den_nz.bot_lt)
        (Nat.cast_pos.mpr z.val.den_nz.bot_lt))⟩
    have hm_coe : ((m : ℕ) : ℚ) = y.val.num * dz := by
      change ((y.val.num.natAbs * dz : ℕ) : ℚ) = _
      push_cast; rw [← Int.cast_natCast, Int.natAbs_of_nonneg hyn.le]
    have hn_coe : ((n : ℕ) : ℚ) = z.val.num * dy := by
      change ((z.val.num.natAbs * dy : ℕ) : ℚ) = _
      push_cast; rw [← Int.cast_natCast, Int.natAbs_of_nonneg hzn.le]
    refine ⟨m, n, u, pRat.ext ?_, pRat.ext ?_⟩
    · change ((m : ℕ) : ℚ) * u.val = y.val
      rw [hm_coe]
      have hdz : (dz : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr z.val.den_nz
      dsimp only [u]
      rw [mul_one_div, mul_div_mul_right _ _ hdz]
      exact y.val.num_div_den
    · change ((n : ℕ) : ℚ) * u.val = z.val
      rw [hn_coe]
      have hdy : (dy : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr y.val.den_nz
      dsimp only [u]
      rw [mul_one_div, mul_comm (dy : ℚ) dz, mul_div_mul_right _ _ hdy]
      exact z.val.num_div_den
  · have hmn : ((m : ℕ) : ℚ) * y.val = ((n : ℕ) : ℚ) * y.val :=
      (congrArg pRat.val hm).trans (congrArg pRat.val hn).symm
    have hq : m = n := PNat.coe_inj.mp (by exact_mod_cast mul_right_cancel₀ y.pos.ne' hmn)
    exact ⟨1, y, congrArg (· * 1) hq, pRat_funMap_one y⟩

theorem pInt_isFlatAction : IsFlatAction pIntFunctor := by
  refine ⟨⟨⟨1, one_pos⟩⟩, fun (y z : pInt) ↦ ?_, fun m n (y w : pInt) hm hn ↦ ?_⟩
  · refine ⟨⟨y.val.natAbs, Int.natAbs_pos.mpr y.pos.ne'⟩,
      ⟨z.val.natAbs, Int.natAbs_pos.mpr z.pos.ne'⟩, ⟨1, one_pos⟩, pInt.ext ?_, pInt.ext ?_⟩
    · change ((y.val.natAbs : ℕ) : ℤ) * 1 = y.val
      rw [mul_one, Int.natAbs_of_nonneg y.pos.le]
    · change ((z.val.natAbs : ℕ) : ℤ) * 1 = z.val
      rw [mul_one, Int.natAbs_of_nonneg z.pos.le]
  · have hmn : (m : ℤ) * y.val = (n : ℤ) * y.val :=
      (congrArg pInt.val hm).trans (congrArg pInt.val hn).symm
    have hq : m = n := PNat.coe_inj.mp (by exact_mod_cast mul_right_cancel₀ y.pos.ne' hmn)
    exact ⟨1, y, congrArg (· * 1) hq, pInt_funMap_one y⟩

/-- Bundled flat action object in `FlactCat.{0}` corresponding to `pRat`. -/
@[expose] def pRatFlact : FlactCat.{0} := ⟨pRatFunctor, pRat_isFlatAction⟩

/-- Bundled flat action object in `FlactCat.{0}` corresponding to `pInt`. -/
@[expose] def pIntFlact : FlactCat.{0} := ⟨pIntFunctor, pInt_isFlatAction⟩

/-- `NonzeroSubgroupQCat` object for `ℚ` with exposed carrier for structure transport. -/
@[expose] def topRatSubgroupQ : NonzeroSubgroupQCat :=
  ⟨⊤, ⟨⟨⟨1, trivial⟩, 0, fun h ↦ one_ne_zero (congrArg Subtype.val h)⟩⟩⟩

/-- `NonzeroSubgroupQCat` object for `ℤ ≤ ℚ` with exposed carrier for structure transport. -/
@[expose] def rangeIntSubgroupQ : NonzeroSubgroupQCat :=
  ⟨(Int.castAddHom ℚ).range, ⟨⟨⟨1, 1, rfl⟩, 0, fun h ↦ one_ne_zero (congrArg Subtype.val h)⟩⟩⟩

/-- Canonical `ptLanguage`-isomorphism between `pRat` and `posSubgroupAction topRatSubgroupQ`. -/
def pRatEquivTopSubgroupFlact :
    @Language.Equiv ptLanguage pRat
      ((nonzeroSubgroupQToFlact.obj topRatSubgroupQ).functor.obj (SingleObj.star PNat))
      _ (ptStructureOfFunctor (nonzeroSubgroupQToFlact.obj topRatSubgroupQ).functor) :=
  @Language.Equiv.mk ptLanguage pRat
    ((nonzeroSubgroupQToFlact.obj topRatSubgroupQ).functor.obj (SingleObj.star PNat))
    _ (ptStructureOfFunctor (nonzeroSubgroupQToFlact.obj topRatSubgroupQ).functor)
    { toFun := fun q ↦ ⟨⟨q.val, trivial⟩, q.pos⟩
      invFun := fun q ↦ ⟨q.1.1, q.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
    (fun {n} f xs ↦ by
      cases f with
      | mul m =>
        apply Subtype.ext; apply Subtype.ext
        change (m : ℚ) * (xs 0).val =
          (((m : ℕ) • (⟨(xs 0).val, trivial⟩ : (⊤ : AddSubgroup ℚ)) :
            (⊤ : AddSubgroup ℚ)) : ℚ)
        simp [AddSubmonoidClass.coe_nsmul, nsmul_eq_mul])
    (fun r ↦ r.elim)

/-- Canonical `ptLanguage`-isomorphism between `pInt` and
`posSubgroupAction rangeIntSubgroupQ`. -/
def pIntEquivRangeIntFlact :
    @Language.Equiv ptLanguage pInt
      ((nonzeroSubgroupQToFlact.obj rangeIntSubgroupQ).functor.obj (SingleObj.star PNat))
      _ (ptStructureOfFunctor (nonzeroSubgroupQToFlact.obj rangeIntSubgroupQ).functor) :=
  @Language.Equiv.mk ptLanguage pInt
    ((nonzeroSubgroupQToFlact.obj rangeIntSubgroupQ).functor.obj (SingleObj.star PNat))
    _ (ptStructureOfFunctor (nonzeroSubgroupQToFlact.obj rangeIntSubgroupQ).functor)
    { toFun := fun k ↦ ⟨⟨(k.val : ℚ), k.val, rfl⟩, Int.cast_pos.mpr k.pos⟩
      invFun := fun q ↦ ⟨q.1.1.num, Rat.num_pos.mpr q.2⟩
      left_inv := fun k ↦ pInt.ext (by simp)
      right_inv := fun q ↦ Subtype.ext <| Subtype.ext <| by
        obtain ⟨m, hm⟩ := q.1.2
        change (q.1.1.num : ℚ) = (q.1 : ℚ)
        rw [← hm]; simp [Rat.num_intCast] }
    (fun {n} f xs ↦ by
      cases f with
      | mul m =>
        apply Subtype.ext; apply Subtype.ext
        change (((m : ℤ) * (xs 0).val : ℤ) : ℚ) =
          (((m : ℕ) • (⟨((xs 0).val : ℚ), (xs 0).val, rfl⟩ :
            (Int.castAddHom ℚ).range) : (Int.castAddHom ℚ).range) : ℚ)
        simp [AddSubmonoidClass.coe_nsmul, nsmul_eq_mul])
    (fun r ↦ r.elim)

theorem isIsomorphicToFlatPoint_pRat : isIsomorphicToFlatPoint pRat :=
  ⟨nonzeroSubgroupQToFlact.obj topRatSubgroupQ, ⟨pRatEquivTopSubgroupFlact⟩⟩

theorem isIsomorphicToFlatPoint_pInt : isIsomorphicToFlatPoint pInt :=
  ⟨nonzeroSubgroupQToFlact.obj rangeIntSubgroupQ, ⟨pIntEquivRangeIntFlact⟩⟩

/-- Canonical `ptLanguage`-embedding of any flat point `F : FlactCat.{0}` into `pRat`
via `flactToRat F`. -/
@[expose] noncomputable def embeddingPRatOfFlact (F : FlactCat.{0}) :
    @Language.Embedding ptLanguage (F.functor.obj (SingleObj.star PNat)) pRat
      (ptStructureOfFunctor F.functor) _ :=
  @Language.Embedding.mk ptLanguage (F.functor.obj (SingleObj.star PNat)) pRat
    (ptStructureOfFunctor F.functor) _
    { toFun := fun x ↦ ⟨flactToRat F x, flactToRat_pos F x⟩
      inj' := fun x y h ↦ flactToRat_injective F (congrArg pRat.val h) }
    (fun {n} f xs ↦ by
      cases f with
      | mul m =>
        exact pRat.ext (flactToRat_map F m (xs 0)))
    (fun r ↦ r.elim)

@[simp]
theorem embeddingPRatOfFlact_apply (F : FlactCat.{0})
    (x : F.functor.obj (SingleObj.star PNat)) :
    (embeddingPRatOfFlact F x).val = flactToRat F x := rfl

/-- Every flat point `F : FlactCat.{0}` admits a `ptLanguage`-embedding into `pRat`. -/
theorem exists_embedding_pRat_of_isFlatAction (F : FlactCat.{0}) :
    let _ := ptStructureOfFunctor F.functor
    Nonempty (F.functor.obj (SingleObj.star PNat) ↪[ptLanguage] pRat) :=
  ⟨embeddingPRatOfFlact F⟩

/-- Every flat point `F : FlactCat.{0}` is `ptLanguage`-isomorphic to a substructure of `pRat`. -/
theorem exists_equiv_substructure_pRat_of_isFlatAction (F : FlactCat.{0}) :
    let _ := ptStructureOfFunctor F.functor
    ∃ S : ptLanguage.Substructure pRat,
      Nonempty (F.functor.obj (SingleObj.star PNat) ≃[ptLanguage] S) :=
  let _ := ptStructureOfFunctor F.functor
  ⟨(embeddingPRatOfFlact F).toHom.range, ⟨(embeddingPRatOfFlact F).equivRange⟩⟩

/-- The positive integers as a `ptLanguage`-substructure of `pRat`. -/
@[expose] def pIntSubstructure : ptLanguage.Substructure pRat where
  carrier := { q : pRat | ∃ k : ℤ, q.val = (k : ℚ) }
  fun_mem {n} f xs hx := by
    cases f with
    | mul m =>
      obtain ⟨k, hk⟩ := hx 0
      exact ⟨(m : ℤ) * k, by
        change (m : ℚ) * (xs 0).val = _
        rw [hk]; push_cast; ring⟩

@[simp]
theorem mem_pIntSubstructure (q : pRat) :
    q ∈ pIntSubstructure ↔ ∃ k : ℤ, q.val = (k : ℚ) := Iff.rfl

/-- Canonical `ptLanguage`-equivalence between `pInt` and `pIntSubstructure`. -/
noncomputable def pIntEquivSubstructure : pInt ≃[ptLanguage] pIntSubstructure where
  toFun k := ⟨⟨(k.val : ℚ), Int.cast_pos.mpr k.pos⟩, k.val, rfl⟩
  invFun q := ⟨q.2.choose, Int.cast_pos.mp (q.2.choose_spec ▸ q.1.pos)⟩
  left_inv k := pInt.ext (Int.cast_injective (Classical.choose_spec (⟨k.val, rfl⟩ :
    ∃ m : ℤ, ((⟨(k.val : ℚ), Int.cast_pos.mpr k.pos⟩ : pRat).val) = (m : ℚ))).symm)
  right_inv q := Subtype.ext (pRat.ext (Classical.choose_spec q.2).symm)
  map_fun' {n} f xs := by
    cases f with
    | mul m =>
      apply Subtype.ext; apply pRat.ext
      change ((((m : ℤ) * (xs 0).val : ℤ) : ℚ)) = (m : ℚ) * ((xs 0).val : ℚ)
      push_cast; ring
  map_rel' r := r.elim

end AdditivePoints

/-! ### Section 4: Refutation of Elementary Substructure Corollary and Exact Criterion -/

section RefutationAndCriterion

/-- Sentence asserting divisibility by `n : PNat`: `∀ x, ∃ y, F_n(y) = x`. -/
@[expose] def divisibleBySentence (n : PNat) : ptLanguage.Sentence :=
  ∀' (∃' (ptTerm.mul n (&1) =' &0))

/-- Sentence asserting divisibility by `2`: `∀ x, ∃ y, F_2(y) = x`. -/
@[expose] def divisibleByTwoSentence : ptLanguage.Sentence :=
  divisibleBySentence 2

theorem realize_divisibleBySentence_iff (M : Type w) [ptLanguage.Structure M] (n : PNat) :
    M ⊨ divisibleBySentence n ↔
      ∀ x : M, ∃ y : M, Structure.funMap (ptFuncSym n) ![y] = x := by
  simp only [divisibleBySentence, Sentence.Realize, Formula.Realize, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, BoundedFormula.realize_bdEqual, ptTerm.realize_mul]
  refine forall_congr' fun x ↦ exists_congr fun y ↦ ?_
  rfl

theorem realize_divisibleByTwoSentence_iff (M : Type w) [ptLanguage.Structure M] :
    M ⊨ divisibleByTwoSentence ↔
      ∀ x : M, ∃ y : M, Structure.funMap (ptFuncSym 2) ![y] = x :=
  realize_divisibleBySentence_iff M 2

/-- Positive divisibility in `pRat`: every `q ∈ ℚ_{>0}` satisfies `F_n(q / n) = q`. -/
theorem pRat_models_divisibleBySentence (n : PNat) : pRat ⊨ divisibleBySentence n := by
  rw [realize_divisibleBySentence_iff]
  intro q
  refine ⟨⟨q.val / (n : ℚ), div_pos q.pos (Nat.cast_pos.mpr n.pos)⟩, pRat.ext ?_⟩
  change (n : ℚ) * (q.val / (n : ℚ)) = q.val
  exact mul_div_cancel₀ q.val (Nat.cast_ne_zero.mpr n.pos.ne')

/-- `pRat` models `divisibleByTwoSentence`. -/
theorem pRat_models_divisibleByTwo : pRat ⊨ divisibleByTwoSentence :=
  pRat_models_divisibleBySentence 2

/-- `pInt` fails `divisibleByTwoSentence` because `1 ∈ ℤ_{>0}` is not twice a positive integer. -/
theorem not_pInt_models_divisibleByTwo : ¬ (pInt ⊨ divisibleByTwoSentence) := by
  rw [realize_divisibleByTwoSentence_iff]
  intro h
  obtain ⟨y, hy⟩ := h ⟨1, one_pos⟩
  have heq : (2 : ℤ) * y.val = 1 := congrArg pInt.val hy
  omega

/-- `pInt` and `pRat` are not elementarily equivalent in `ptLanguage`. -/
theorem not_elementarilyEquivalent_pInt_pRat : ¬ (pInt ≅[ptLanguage] pRat) := fun h ↦
  not_pInt_models_divisibleByTwo ((h.realize_sentence divisibleByTwoSentence).2
    pRat_models_divisibleByTwo)

/-- There is no elementary embedding of `pInt` into `pRat` in `ptLanguage`. -/
theorem not_exists_elementaryEmbedding_pInt_pRat : ¬ Nonempty (pInt ↪ₑ[ptLanguage] pRat) :=
  fun ⟨f⟩ ↦ not_elementarilyEquivalent_pInt_pRat f.elementarilyEquivalent

/-- Although `pIntSubstructure` is a `ptLanguage`-substructure of `pRat` isomorphic to `pInt`, it
is not an elementary substructure of `pRat`. -/
theorem not_isElementary_pIntSubstructure : ¬ pIntSubstructure.IsElementary := by
  intro h
  let S : ptLanguage.ElementarySubstructure pRat := ⟨pIntSubstructure, h⟩
  have h1 : pInt ≅[ptLanguage] pIntSubstructure :=
    pIntEquivSubstructure.toElementaryEmbedding.elementarilyEquivalent
  have h2 : pIntSubstructure ≅[ptLanguage] pRat := S.elementarilyEquivalent
  exact not_elementarilyEquivalent_pInt_pRat (h1.trans h2)

/-- Concrete `ArithmeticPoint.{0}` realizing `pInt`. -/
@[expose] def pIntArithmeticPoint : ArithmeticPoint.{0} where
  fiber := pIntFunctor
  initiallySmall := initiallySmall_of_essentiallySmall _
  isCofiltered := (isFlatAction_iff_isCofiltered pIntFunctor).mp pInt_isFlatAction
  jointly_surjective := fun {U} R hR x ↦ by
    obtain rfl : R = ⊤ := (by simpa using hR)
    exact ⟨U, 𝟙 U, by simp, x, by simp⟩

/-- Refutes the literal universal elementary-embedding claim over all `FlactCat.{0}`. -/
theorem not_forall_flact_elementaryEmbedding_pRat :
    ¬ (∀ F : FlactCat.{0},
      let _ := ptStructureOfFunctor F.functor
      Nonempty (F.functor.obj (SingleObj.star PNat) ↪ₑ[ptLanguage] pRat)) := by
  intro h
  obtain ⟨f⟩ := h pIntFlact
  have heq : ptStructureOfFunctor pIntFlact.functor = instPtStructurePInt :=
    ptStructureOfFunctor_functorOfPtStructure pInt pInt_funMap_one pInt_funMap_mul
  rw [heq] at f
  exact not_exists_elementaryEmbedding_pInt_pRat ⟨f⟩

/-- Refutes the literal universal elementary-embedding claim over all `ArithmeticPoint.{0}`. -/
theorem not_forall_arithmeticPoint_elementaryEmbedding_pRat :
    ¬ (∀ Φ : ArithmeticPoint.{0},
      let _ := ptStructureOfFunctor Φ.fiber
      Nonempty (Φ.fiber.obj (SingleObj.star PNat) ↪ₑ[ptLanguage] pRat)) := by
  intro h
  obtain ⟨f⟩ := h pIntArithmeticPoint
  have heq : ptStructureOfFunctor pIntArithmeticPoint.fiber = instPtStructurePInt :=
    ptStructureOfFunctor_functorOfPtStructure pInt pInt_funMap_one pInt_funMap_mul
  rw [heq] at f
  exact not_exists_elementaryEmbedding_pInt_pRat ⟨f⟩

/-- Joint non-vacuity witness for the refutation: both `pInt` and `pRat` are flat points, `pInt`
is `ptLanguage`-isomorphic to `pIntSubstructure ≤ pRat`, and `pIntSubstructure` fails elementarity.
-/
theorem nonvacuity_flat_points_refutation :
    isIsomorphicToFlatPoint pInt ∧ isIsomorphicToFlatPoint pRat ∧
      Nonempty (pInt ≃[ptLanguage] pIntSubstructure) ∧ ¬ pIntSubstructure.IsElementary :=
  ⟨isIsomorphicToFlatPoint_pInt, isIsomorphicToFlatPoint_pRat,
    ⟨pIntEquivSubstructure⟩, not_isElementary_pIntSubstructure⟩

/-- If every scaling map `F.map n` of a flat point `F : FlactCat.{0}` is surjective, then
`embeddingPRatOfFlact F` is bijective and yields a `ptLanguage`-isomorphism `F ≃[ptLanguage] pRat`.
-/
noncomputable def equivPRatOfSurjective (F : FlactCat.{0})
    (hsurj : ∀ n : PNat, Function.Surjective
      (F.functor.map (X := SingleObj.star PNat) (Y := SingleObj.star PNat) n)) :
    @Language.Equiv ptLanguage (F.functor.obj (SingleObj.star PNat)) pRat
      (ptStructureOfFunctor F.functor) _ := by
  let _ := ptStructureOfFunctor F.functor
  let emb := embeddingPRatOfFlact F
  have hbij : Function.Bijective emb := by
    refine ⟨emb.injective, fun q ↦ ?_⟩
    have hnum : 0 < q.val.num := Rat.num_pos.mpr q.pos
    let m : PNat := ⟨q.val.num.natAbs, Int.natAbs_pos.mpr hnum.ne'⟩
    let n : PNat := ⟨q.val.den, q.val.den_nz.bot_lt⟩
    obtain ⟨w, hw⟩ := hsurj n (flactBase F)
    refine ⟨F.functor.map (X := SingleObj.star PNat) (Y := SingleObj.star PNat) m w,
      pRat.ext ?_⟩
    change (embeddingPRatOfFlact F _).val = q.val
    rw [embeddingPRatOfFlact_apply, flactToRat_eq_div F rfl hw]
    have hm_coe : ((m : ℕ) : ℚ) = q.val.num := by
      change ((q.val.num.natAbs : ℕ) : ℚ) = _
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg hnum.le]
    have hn_coe : ((n : ℕ) : ℚ) = q.val.den := rfl
    rw [hm_coe, hn_coe]
    exact q.val.num_div_den
  exact @Language.Equiv.mk ptLanguage (F.functor.obj (SingleObj.star PNat)) pRat
    (ptStructureOfFunctor F.functor) _ (_root_.Equiv.ofBijective emb hbij)
    (fun {n} fn xs ↦ emb.map_fun' fn xs) (fun {n} r xs ↦ emb.map_rel' r xs)

/-- A flat point `F : FlactCat.{0}` is elementarily equivalent to `pRat` if and only if every
scaling map `F.map n` is surjective. -/
theorem elementarilyEquivalent_pRat_iff (F : FlactCat.{0}) :
    let _ := ptStructureOfFunctor F.functor
    (F.functor.obj (SingleObj.star PNat) ≅[ptLanguage] pRat) ↔
      ∀ n : PNat, Function.Surjective
        (F.functor.map (X := SingleObj.star PNat) (Y := SingleObj.star PNat) n) := by
  let _ := ptStructureOfFunctor F.functor
  constructor
  · intro heq n x
    have hmod := (heq.realize_sentence (divisibleBySentence n)).2
      (pRat_models_divisibleBySentence n)
    rw [realize_divisibleBySentence_iff] at hmod
    exact hmod x
  · intro hsurj
    exact (equivPRatOfSurjective F hsurj).toElementaryEmbedding.elementarilyEquivalent

/-- A flat point `F : FlactCat.{0}` admits an elementary embedding into `pRat` if and only if
every scaling map `F.map n` is surjective. -/
theorem exists_elementaryEmbedding_pRat_iff (F : FlactCat.{0}) :
    let _ := ptStructureOfFunctor F.functor
    Nonempty (F.functor.obj (SingleObj.star PNat) ↪ₑ[ptLanguage] pRat) ↔
      ∀ n : PNat, Function.Surjective
        (F.functor.map (X := SingleObj.star PNat) (Y := SingleObj.star PNat) n) :=
  let _ := ptStructureOfFunctor F.functor
  ⟨fun ⟨f⟩ ↦ (elementarilyEquivalent_pRat_iff F).1 f.elementarilyEquivalent,
    fun hsurj ↦ ⟨(equivPRatOfSurjective F hsurj).toElementaryEmbedding⟩⟩

end RefutationAndCriterion

end Papers.arxiv_2409_08682
