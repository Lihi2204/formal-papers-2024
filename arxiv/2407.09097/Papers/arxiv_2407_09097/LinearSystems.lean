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

public import Papers.arxiv_2407_09097.Defs
public import CslibFrontier.Logics.FirstOrder.Interpretation.Tagged
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.CategoryTheory.ConcreteCategory.Bundled
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases

/-!
# Linear Equations over `ℤ_p` (Lemma 2.5)

This module formalizes:
- Relational encoding `LinEqLang p` of systems of linear equations over `ZMod p`, solvability
  `LinearSystemSolvable p`, and the Rouché–Capelli rank criterion
  `linearSystemSolvable_iff_rank_eq`.
- **Lemma 2.5 (`lem_ZpcosetsAreEquations`)**: first-order reduction (`Cslib.Logic.FO.Reduces`) from
  `CSP(ℤ_p^[r])` to solvability of systems of linear equations over `ZMod p`.
-/

public section

namespace Papers.arxiv_2407_09097

open FirstOrder Language Structure Finset CategoryTheory
open Cslib.Logic Cslib.Logic.FO

/-! ### Relational Encoding of Linear Equation Systems over `ZMod p` -/

/-- Relation symbols for a system of linear equations over `ZMod p`. -/
inductive LinEqRel (p : ℕ) : ℕ → Type
  /-- Unary predicate marking variables. -/
  | var : LinEqRel p 1
  /-- Unary predicate marking equations. -/
  | eq : LinEqRel p 1
  /-- Binary predicate `coeff c ![e, x]`: variable `x` has coefficient `c` in equation `e`. -/
  | coeff (c : ZMod p) : LinEqRel p 2
  /-- Unary predicate `rhs b ![e]` meaning equation `e` has right-hand side `b`. -/
  | rhs (b : ZMod p) : LinEqRel p 1
  deriving DecidableEq

/-- Relational signature for systems of linear equations over `ZMod p`. -/
abbrev LinEqLang (p : ℕ) : Language.{0, 0} where
  Functions _ := Empty
  Relations := LinEqRel p

instance instIsRelationalLinEqLang (p : ℕ) : (LinEqLang p).IsRelational :=
  fun _ ↦ inferInstanceAs (IsEmpty Empty)

/-- Well-formedness of a `(LinEqLang p)`-structure: every equation element has a unique RHS value
in `ZMod p`, and every `(equation, variable)` pair has at most one coefficient entry. -/
def IsWellFormedLinEq (p : ℕ) (M : Type*) [(LinEqLang p).Structure M] : Prop :=
  (∀ e : M, RelMap (L := LinEqLang p) LinEqRel.eq ![e] →
    ∃! b : ZMod p, RelMap (L := LinEqLang p) (LinEqRel.rhs b) ![e]) ∧
  (∀ e x : M, ∀ c₁ c₂ : ZMod p,
    RelMap (L := LinEqLang p) (LinEqRel.coeff c₁) ![e, x] →
    RelMap (L := LinEqLang p) (LinEqRel.coeff c₂) ![e, x] → c₁ = c₂)

/-- Semantic characterization of `IsWellFormedLinEq`. -/
theorem isWellFormedLinEq_iff (p : ℕ) {M : Type*} [(LinEqLang p).Structure M] :
    IsWellFormedLinEq p M ↔
      (∀ e : M, RelMap (L := LinEqLang p) LinEqRel.eq ![e] →
        ∃! b : ZMod p, RelMap (L := LinEqLang p) (LinEqRel.rhs b) ![e]) ∧
      (∀ e x : M, ∀ c₁ c₂ : ZMod p,
        RelMap (L := LinEqLang p) (LinEqRel.coeff c₁) ![e, x] →
        RelMap (L := LinEqLang p) (LinEqRel.coeff c₂) ![e, x] → c₁ = c₂) := by
  rfl

/-- Coefficient matrix `A : Matrix M M (ZMod p)` extracted from a `(LinEqLang p)`-structure. -/
noncomputable def linEqMat (p : ℕ) [NeZero p] (M : Type*) [(LinEqLang p).Structure M] :
    Matrix M M (ZMod p) :=
  let _ : DecidablePred (fun e : M ↦ RelMap (L := LinEqLang p) LinEqRel.eq ![e]) :=
    Classical.decPred _
  let _ : DecidablePred (fun x : M ↦ RelMap (L := LinEqLang p) LinEqRel.var ![x]) :=
    Classical.decPred _
  fun e x ↦
    if RelMap (L := LinEqLang p) LinEqRel.eq ![e] ∧ RelMap (L := LinEqLang p) LinEqRel.var ![x] then
      ∑ c : ZMod p,
        let _ : Decidable (RelMap (L := LinEqLang p) (LinEqRel.coeff c) ![e, x]) := Classical.dec _
        if RelMap (L := LinEqLang p) (LinEqRel.coeff c) ![e, x] then c else 0
    else 0

/-- Entry formula for `linEqMat`. -/
theorem linEqMat_apply (p : ℕ) [NeZero p] {M : Type*} [(LinEqLang p).Structure M] (e x : M) :
    linEqMat p M e x =
      let _ := Classical.dec (RelMap (L := LinEqLang p) LinEqRel.eq ![e] ∧
        RelMap (L := LinEqLang p) LinEqRel.var ![x])
      if RelMap (L := LinEqLang p) LinEqRel.eq ![e] ∧ RelMap (L := LinEqLang p) LinEqRel.var ![x]
      then ∑ c : ZMod p,
          let _ := Classical.dec (RelMap (L := LinEqLang p) (LinEqRel.coeff c) ![e, x])
          if RelMap (L := LinEqLang p) (LinEqRel.coeff c) ![e, x] then c else 0
      else 0 := by
  classical
  unfold linEqMat
  split_ifs <;> rfl

/-- Right-hand side vector `b : M → ZMod p` extracted from a `(LinEqLang p)`-structure. -/
noncomputable def linEqRhsVec (p : ℕ) [NeZero p] (M : Type*) [(LinEqLang p).Structure M] :
    M → ZMod p :=
  fun e ↦
    let _ : Decidable (RelMap (L := LinEqLang p) LinEqRel.eq ![e]) := Classical.dec _
    if RelMap (L := LinEqLang p) LinEqRel.eq ![e] then
      ∑ b : ZMod p,
        let _ : Decidable (RelMap (L := LinEqLang p) (LinEqRel.rhs b) ![e]) := Classical.dec _
        if RelMap (L := LinEqLang p) (LinEqRel.rhs b) ![e] then b else 0
    else 0

/-- Entry formula for `linEqRhsVec`. -/
theorem linEqRhsVec_apply (p : ℕ) [NeZero p] {M : Type*} [(LinEqLang p).Structure M] (e : M) :
    linEqRhsVec p M e =
      let _ := Classical.dec (RelMap (L := LinEqLang p) LinEqRel.eq ![e])
      if RelMap (L := LinEqLang p) LinEqRel.eq ![e] then
        ∑ b : ZMod p,
          let _ := Classical.dec (RelMap (L := LinEqLang p) (LinEqRel.rhs b) ![e])
          if RelMap (L := LinEqLang p) (LinEqRel.rhs b) ![e] then b else 0
      else 0 := by
  unfold linEqRhsVec
  rfl

/-- Solvability of a finite `(LinEqLang p)`-structure as a system of linear equations over `ZMod p`:
the structure is well-formed and admits `v : M → ZMod p` solving `linEqMat *ᵥ v = linEqRhsVec`. -/
def LinearSystemSolvable (p : ℕ) [NeZero p] (M : Type*) [Finite M]
    [(LinEqLang p).Structure M] : Prop :=
  let _ : Fintype M := Fintype.ofFinite M
  IsWellFormedLinEq p M ∧ ∃ v : M → ZMod p, (linEqMat p M).mulVec v = linEqRhsVec p M

/-- Unfolding lemma for `LinearSystemSolvable`. -/
theorem linearSystemSolvable_iff (p : ℕ) [NeZero p] {M : Type*} [Fintype M]
    [(LinEqLang p).Structure M] :
    LinearSystemSolvable p M ↔
      IsWellFormedLinEq p M ∧ ∃ v : M → ZMod p, (linEqMat p M).mulVec v = linEqRhsVec p M := by
  unfold LinearSystemSolvable
  refine and_congr Iff.rfl (exists_congr fun v ↦ ?_)
  have hfeq : Fintype.ofFinite M = ‹Fintype M› := Subsingleton.elim _ _
  rw [hfeq]

/-- Class of solvable finite linear equation systems over `ZMod p`. -/
def LinearSystemClass (p : ℕ) [NeZero p] : Set (Bundled.{0} (LinEqLang p).Structure) :=
  {M | ∃ _ : Finite M, LinearSystemSolvable p M}

/-- Membership characterization for `LinearSystemClass`. -/
theorem mem_linearSystemClass_iff (p : ℕ) [NeZero p] {M : Bundled.{0} (LinEqLang p).Structure} :
    M ∈ LinearSystemClass p ↔ ∃ _ : Finite M, LinearSystemSolvable p M := by
  rfl

/-- Class of finite `CSP(A)` instances in language `L`. -/
def CSPClass (L : Language.{0, 0}) (A : Type) [L.Structure A] :
    Set (Bundled.{0} L.Structure) :=
  {M | InCSP L A M}

/-- Membership characterization for `CSPClass`. -/
theorem mem_cspClass_iff {L : Language.{0, 0}} {A : Type} [L.Structure A]
    {M : Bundled.{0} L.Structure} :
    M ∈ CSPClass L A ↔ InCSP L A M := by
  rfl

/-- `CSPClass L A` is closed under isomorphism. -/
theorem isoClosed_cspClass (L : Language.{0, 0}) (A : Type) [L.Structure A] :
    IsoClosed (CSPClass L A) := by
  refine IsoClosed.of_forall_imp fun M N _ e hM ↦ ?_
  exact InCSP.of_equiv e.symm hM

/-- `LinearSystemClass p` is closed under isomorphism. -/
theorem isoClosed_linearSystemClass (p : ℕ) [NeZero p] :
    IsoClosed (LinearSystemClass p) := by
  classical
  refine IsoClosed.of_forall_imp fun M N _ e hM ↦ ?_
  obtain ⟨hfinM, hsolM⟩ := hM
  have hfinN : Finite N := Finite.of_equiv M e.toEquiv
  let _ : Fintype M := Fintype.ofFinite M
  let _ : Fintype N := Fintype.ofFinite N
  refine ⟨hfinN, ?_⟩
  rw [linearSystemSolvable_iff] at hsolM ⊢
  obtain ⟨⟨huniqM, hcoeffM⟩, v, hv⟩ := hsolM
  have hrel1 : ∀ (R : (LinEqLang p).Relations 1) (y : N),
      RelMap (L := LinEqLang p) R ![y] ↔ RelMap (L := LinEqLang p) R ![e.symm y] := fun R y ↦ by
    have h := e.symm.map_rel' (r := R) (x := ![y])
    have hc : (e.symm.toFun ∘ ![y]) = ![e.symm y] := by funext i; fin_cases i; rfl
    rw [hc] at h
    exact h.symm
  have hrel2 : ∀ (R : (LinEqLang p).Relations 2) (y z : N),
      RelMap (L := LinEqLang p) R ![y, z] ↔
        RelMap (L := LinEqLang p) R ![e.symm y, e.symm z] := fun R y z ↦ by
    have h := e.symm.map_rel' (r := R) (x := ![y, z])
    have hc : (e.symm.toFun ∘ ![y, z]) = ![e.symm y, e.symm z] := by
      funext i; fin_cases i <;> rfl
    rw [hc] at h
    exact h.symm
  have hwfN : IsWellFormedLinEq p N := by
    refine ⟨fun y hy ↦ ?_, fun y z c₁ c₂ h1 h2 ↦ ?_⟩
    · obtain ⟨b, hb, hbu⟩ := huniqM (e.symm y) ((hrel1 LinEqRel.eq y).mp hy)
      refine ⟨b, (hrel1 (LinEqRel.rhs b) y).mpr hb,
        fun b' hb' ↦ hbu b' ((hrel1 (LinEqRel.rhs b') y).mp hb')⟩
    · exact hcoeffM _ _ c₁ c₂ ((hrel2 (LinEqRel.coeff c₁) y z).mp h1)
        ((hrel2 (LinEqRel.coeff c₂) y z).mp h2)
  refine ⟨hwfN, v ∘ e.symm, funext fun y ↦ ?_⟩
  have hmat : ∀ z : N, linEqMat p N y z = linEqMat p M (e.symm y) (e.symm z) := by
    intro z
    unfold linEqMat
    have heq1 := hrel1 LinEqRel.eq y
    have hvar1 := hrel1 LinEqRel.var z
    split_ifs with h1 h2 h2
    · refine Finset.sum_congr rfl fun c _ ↦ ?_
      have hc := hrel2 (LinEqRel.coeff c) y z
      split_ifs with h3 h4 h4 <;> simp_all
    · exact absurd ⟨heq1.mp h1.1, hvar1.mp h1.2⟩ h2
    · exact absurd ⟨heq1.mpr h2.1, hvar1.mpr h2.2⟩ h1
    · rfl
  have hrhs : linEqRhsVec p N y = linEqRhsVec p M (e.symm y) := by
    unfold linEqRhsVec
    have heq1 := hrel1 LinEqRel.eq y
    split_ifs with h1 h2 h2
    · refine Finset.sum_congr rfl fun b _ ↦ ?_
      have hb := hrel1 (LinEqRel.rhs b) y
      split_ifs with h3 h4 h4 <;> simp_all
    · exact absurd (heq1.mp h1) h2
    · exact absurd (heq1.mpr h2) h1
    · rfl
  simp only [Matrix.mulVec, dotProduct, Function.comp_apply, hmat, hrhs]
  rw [← congrFun hv (e.symm y)]
  simp only [Matrix.mulVec, dotProduct]
  exact Fintype.sum_equiv e.symm.toEquiv _ _ (fun _ ↦ rfl)

/-- `LinearSystemClass p` is invariant under taking disjoint unions of copies. -/
theorem copyInvariant_linearSystemClass (p : ℕ) [NeZero p] :
    CopyInvariant (LinearSystemClass p) := by
  classical
  intro J M _ _ _ _
  let _ : Fintype J := Fintype.ofFinite J
  let _ : Fintype M := Fintype.ofFinite M
  let _ : Fintype (Copies J M) := Fintype.ofFinite (Copies J M)
  simp only [LinearSystemClass, Set.mem_ofPred_eq, coe_bundledOf]
  constructor
  · rintro ⟨_, hsol⟩
    refine ⟨inferInstance, ?_⟩
    rw [linearSystemSolvable_iff] at hsol ⊢
    obtain ⟨⟨huniq, hcoeff⟩, v, hv⟩ := hsol
    obtain ⟨j₀⟩ := ‹Nonempty J›
    refine ⟨⟨fun e he ↦ ?_, fun e x c₁ c₂ h1 h2 ↦ ?_⟩, fun x ↦ v ⟨j₀, x⟩, funext fun e ↦ ?_⟩
    · obtain ⟨b, hb, hbu⟩ := huniq ⟨j₀, e⟩
        ((Copies.relMap_copies_one (L' := LinEqLang p) LinEqRel.eq ⟨j₀, e⟩).mpr he)
      refine ⟨b, (Copies.relMap_copies_one (L' := LinEqLang p) (LinEqRel.rhs b) ⟨j₀, e⟩).mp hb,
        fun b' hb' ↦ hbu b' ?_⟩
      exact (Copies.relMap_copies_one (L' := LinEqLang p) (LinEqRel.rhs b') ⟨j₀, e⟩).mpr hb'
    · exact hcoeff ⟨j₀, e⟩ ⟨j₀, x⟩ c₁ c₂
        ((Copies.relMap_copies_two (L' := LinEqLang p) (LinEqRel.coeff c₁) ⟨j₀, e⟩ ⟨j₀, x⟩).mpr
          ⟨rfl, h1⟩)
        ((Copies.relMap_copies_two (L' := LinEqLang p) (LinEqRel.coeff c₂) ⟨j₀, e⟩ ⟨j₀, x⟩).mpr
          ⟨rfl, h2⟩)
    · have hve := congrFun hv ⟨j₀, e⟩
      simp only [Matrix.mulVec, dotProduct] at hve ⊢
      have hrhs : linEqRhsVec p (Copies J M) ⟨j₀, e⟩ = linEqRhsVec p M e := by
        unfold linEqRhsVec
        simp only [Copies.relMap_copies_one]
      rw [hrhs] at hve
      rw [← hve]
      have hzero : ∀ z : Copies J M, z.idx ≠ j₀ →
          linEqMat p (Copies J M) ⟨j₀, e⟩ z * v z = 0 := by
        intro z hz
        have hm0 : linEqMat p (Copies J M) ⟨j₀, e⟩ z = 0 := by
          unfold linEqMat
          split_ifs
          · refine Finset.sum_eq_zero fun c _ ↦ ?_
            have hnot : ¬ RelMap (L := LinEqLang p) (LinEqRel.coeff c) ![⟨j₀, e⟩, z] := by
              rw [Copies.relMap_copies_two]; intro h; exact hz h.1.symm
            simp [hnot]
          · rfl
        rw [hm0, zero_mul]
      symm
      rw [← Finset.sum_subset (s₁ := Finset.univ.image (fun x : M ↦ (⟨j₀, x⟩ : Copies J M)))
        (Finset.subset_univ _)]
      · rw [Finset.sum_image (fun _ _ _ _ h ↦ by cases h; rfl)]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        congr 1
        unfold linEqMat
        simp only [Copies.relMap_copies_one, Copies.relMap_copies_two, true_and]
      · intro z _ hnot
        apply hzero z
        intro hidx
        apply hnot
        refine Finset.mem_image.mpr ⟨z.val, Finset.mem_univ _, ?_⟩
        cases z; cases hidx; rfl
  · rintro ⟨_, hsol⟩
    refine ⟨inferInstance, ?_⟩
    rw [linearSystemSolvable_iff] at hsol ⊢
    obtain ⟨⟨huniq, hcoeff⟩, v, hv⟩ := hsol
    refine ⟨⟨fun e he ↦ ?_, fun e x c₁ c₂ h1 h2 ↦ ?_⟩, fun z ↦ v z.val, funext fun e ↦ ?_⟩
    · rw [Copies.relMap_copies_one] at he
      obtain ⟨b, hb, hbu⟩ := huniq e.val he
      refine ⟨b, (Copies.relMap_copies_one (L' := LinEqLang p) (LinEqRel.rhs b) e).mpr hb,
        fun b' hb' ↦ hbu b' ?_⟩
      exact (Copies.relMap_copies_one (L' := LinEqLang p) (LinEqRel.rhs b') e).mp hb'
    · rw [Copies.relMap_copies_two] at h1 h2
      exact hcoeff e.val x.val c₁ c₂ h1.2 h2.2
    · have hve := congrFun hv e.val
      simp only [Matrix.mulVec, dotProduct] at hve ⊢
      have hrhs : linEqRhsVec p (Copies J M) e = linEqRhsVec p M e.val := by
        unfold linEqRhsVec
        simp only [Copies.relMap_copies_one]
      rw [hrhs, ← hve]
      rw [← Finset.sum_subset (s₁ := Finset.univ.image (fun x : M ↦ (⟨e.idx, x⟩ : Copies J M)))
        (Finset.subset_univ _)]
      · rw [Finset.sum_image (fun _ _ _ _ h ↦ by cases h; rfl)]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        congr 1
        unfold linEqMat
        simp only [Copies.relMap_copies_one, Copies.relMap_copies_two, true_and]
      · intro z _ hnot
        have hz : z.idx ≠ e.idx := by
          intro hidx
          apply hnot
          refine Finset.mem_image.mpr ⟨z.val, Finset.mem_univ _, ?_⟩
          cases z; cases hidx; rfl
        have hm0 : linEqMat p (Copies J M) e z = 0 := by
          unfold linEqMat
          split_ifs
          · refine Finset.sum_eq_zero fun c _ ↦ ?_
            have hnot' : ¬ RelMap (L := LinEqLang p) (LinEqRel.coeff c) ![e, z] := by
              rw [Copies.relMap_copies_two]; intro h; exact hz h.1.symm
            simp [hnot']
          · rfl
        rw [hm0, zero_mul]

/-- Augmented matrix `M^1 × M^2 → ZMod p` putting `linEqMat` on diagonal columns `(x, x)` and
`linEqRhsVec` on off-diagonal columns `(x, y)` (`x ≠ y`). -/
noncomputable def linEqAugMat (p : ℕ) [NeZero p] (M : Type*) [(LinEqLang p).Structure M] :
    Matrix M (M × M) (ZMod p) :=
  let _ : DecidableEq M := Classical.decEq M
  fun e col ↦ if col.1 = col.2 then linEqMat p M e col.1 else linEqRhsVec p M e

/-- Entry formula for `linEqAugMat`. -/
theorem linEqAugMat_apply (p : ℕ) [NeZero p] {M : Type*} [(LinEqLang p).Structure M]
    (e : M) (col : M × M) :
    linEqAugMat p M e col =
      let _ := Classical.dec (col.1 = col.2)
      if col.1 = col.2 then linEqMat p M e col.1 else linEqRhsVec p M e := by
  classical
  unfold linEqAugMat
  split_ifs <;> rfl

private theorem exists_mulVec_eq_iff_rank_eq_of_field {K : Type*} [Field K] {M : Type*}
    [Fintype M] [DecidableEq M] [Nontrivial M] (A : Matrix M M K) (b : M → K) :
    (∃ v : M → K, A.mulVec v = b) ↔
      A.rank = (Matrix.of fun e (col : M × M) ↦ if col.1 = col.2 then A e col.1 else b e).rank := by
  let B : Matrix M (M × M) K :=
    Matrix.of fun e col ↦ if col.1 = col.2 then A e col.1 else b e
  have hle : LinearMap.range A.mulVecLin ≤ LinearMap.range B.mulVecLin := by
    rintro y ⟨v, rfl⟩
    refine ⟨fun col ↦ if col.1 = col.2 then v col.1 else 0, funext fun e ↦ ?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec, Matrix.mulVec,
      dotProduct, dotProduct, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_eq_single x]
    · simp [B]
    · intro z _ hne; simp [hne.symm]
    · intro h; exact absurd (Finset.mem_univ x) h
  have hb_mem : b ∈ LinearMap.range B.mulVecLin := by
    obtain ⟨x₀, y₀, hne⟩ := exists_pair_ne M
    refine ⟨Pi.single (x₀, y₀) (1 : K), funext fun e ↦ ?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Finset.sum_eq_single (x₀, y₀)]
    · simp [B, hne]
    · intro col _ hcol; simp [Pi.single_eq_of_ne hcol]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hB_le : LinearMap.range B.mulVecLin ≤
      LinearMap.range A.mulVecLin ⊔ Submodule.span K {b} := by
    rintro y ⟨w, rfl⟩
    let vA : M → K := fun x ↦ w (x, x)
    let cB : K := ∑ col ∈ Finset.univ.filter (fun col : M × M ↦ col.1 ≠ col.2), w col
    have hy : B.mulVecLin w = A.mulVecLin vA + cB • b := by
      ext e
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, vA, cB, Finset.sum_mul]
      rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec, Matrix.mulVec,
        dotProduct, dotProduct]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun col : M × M ↦ col.1 = col.2)]
      congr 1
      · refine Finset.sum_bij (fun col _ ↦ col.1) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
        · intro c₁ h1 c₂ h2 heq
          have e1 := (Finset.mem_filter.mp h1).2
          have e2 := (Finset.mem_filter.mp h2).2
          exact Prod.ext heq (e1.symm.trans (heq.trans e2))
        · intro x _
          exact ⟨(x, x), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
        · intro col hcol
          rcases col with ⟨x, y⟩
          have h1 : x = y := (Finset.mem_filter.mp hcol).2
          subst h1
          simp [B]
      · refine Finset.sum_congr rfl fun col hcol ↦ ?_
        have h1 : col.1 ≠ col.2 := (Finset.mem_filter.mp hcol).2
        simp [B, h1, mul_comm]
    rw [hy]
    exact Submodule.add_mem_sup ⟨vA, rfl⟩ (Submodule.smul_mem _ cB (Submodule.subset_span rfl))
  have hrange_B : LinearMap.range B.mulVecLin =
      LinearMap.range A.mulVecLin ⊔ Submodule.span K {b} :=
    le_antisymm hB_le (sup_le hle (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hb_mem)))
  change (∃ v, A.mulVecLin v = b) ↔ A.rank = B.rank
  rw [Matrix.rank, Matrix.rank]
  constructor
  · rintro ⟨v, hv⟩
    have hsp : Submodule.span K {b} ≤ LinearMap.range A.mulVecLin :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ⟨v, hv⟩)
    rw [hrange_B, sup_eq_left.mpr hsp]
  · intro hrank
    have heq : LinearMap.range A.mulVecLin = LinearMap.range B.mulVecLin :=
      Submodule.eq_of_le_of_finrank_eq hle hrank
    rw [← heq] at hb_mem
    exact hb_mem

/-- **Rouché–Capelli Theorem** for `linEqMat` and `linEqAugMat` over `ZMod p` (`p` prime) on any
nontrivial finite structure `M`: `∃ v, A *ᵥ v = b ↔ rank A = rank [A | b]`. -/
theorem exists_mulVec_eq_iff_rank_eq {p : ℕ} [Fact p.Prime] {M : Type*} [Fintype M] [Nontrivial M]
    [(LinEqLang p).Structure M] :
    (∃ v : M → ZMod p, (linEqMat p M).mulVec v = linEqRhsVec p M) ↔
      (linEqMat p M).rank = (linEqAugMat p M).rank := by
  let _ : DecidableEq M := Classical.decEq M
  exact exists_mulVec_eq_iff_rank_eq_of_field (linEqMat p M) (linEqRhsVec p M)

/-! ### Lemma 2.5: FO Reduction from `CSP(ℤ_p^[r])` to Linear Equations over `ZMod p` -/

/-- Additive tuple representation of a `CosetLang (Multiplicative (ZMod p)) r` relation:
chooses a subgroup `Δ ≤ (Multiplicative (ZMod p))^k` and representative `δ` with `R = Δ * δ`. -/
private noncomputable def cosetSubgroupAdd {p r k : ℕ}
    (R : (CosetLang (Multiplicative (ZMod p)) r).Relations k) :
    Subgroup (Fin k → Multiplicative (ZMod p)) :=
  (isRightCoset_iff.mp R.2.2.2).choose

private noncomputable def cosetShiftAdd {p r k : ℕ}
    (R : (CosetLang (Multiplicative (ZMod p)) r).Relations k) : Fin k → ZMod p :=
  fun j ↦ Multiplicative.toAdd ((isRightCoset_iff.mp R.2.2.2).choose_spec.choose j)

private theorem cosetRel_eq_add {p r k : ℕ}
    (R : (CosetLang (Multiplicative (ZMod p)) r).Relations k) (α : Fin k → ZMod p) :
    (fun j ↦ Multiplicative.ofAdd (α j)) ∈ R.1 ↔
      ∃ d ∈ cosetSubgroupAdd R, ∀ j : Fin k,
        α j = Multiplicative.toAdd (d j) + cosetShiftAdd R j := by
  have hspec := (isRightCoset_iff.mp R.2.2.2).choose_spec.choose_spec
  change (fun j ↦ Multiplicative.ofAdd (α j)) ∈ R.1 ↔ _
  rw [hspec]
  simp only [Set.mem_image, SetLike.mem_coe]
  constructor
  · rintro ⟨d, hd, heq⟩
    refine ⟨d, hd, fun j ↦ ?_⟩
    have hj : d j * (isRightCoset_iff.mp R.2.2.2).choose_spec.choose j =
        Multiplicative.ofAdd (α j) := congrFun heq j
    have hadd := congrArg Multiplicative.toAdd hj
    simpa [cosetShiftAdd] using hadd.symm
  · rintro ⟨d, hd, hall⟩
    refine ⟨d, hd, funext fun j ↦ ?_⟩
    change d j * (isRightCoset_iff.mp R.2.2.2).choose_spec.choose j = Multiplicative.ofAdd (α j)
    have h1 : Multiplicative.toAdd (d j * (isRightCoset_iff.mp R.2.2.2).choose_spec.choose j) =
        α j := by
      rw [toAdd_mul]
      exact (hall j).symm
    exact Multiplicative.toAdd.injective (by simpa using h1)

/-- Generating set of `cosetSubgroupAdd R`: we simply take the finite set of all elements of
`cosetSubgroupAdd R` as generators (a fixed finite set depending only on `p`, `r`, and `R`). -/
private abbrev CosetGen (p r : ℕ) (R : Σ k, (CosetLang (Multiplicative (ZMod p)) r).Relations k) :
    Type :=
  {d : Fin R.1 → Multiplicative (ZMod p) // d ∈ cosetSubgroupAdd R.2}

/-- Tag type for the first-order reduction from `CSP(ℤ_p^[r])` to `LinEqLang p` (Lemma 2.5). -/
private inductive CosetToLinEqTag (p r : ℕ) : Type
  | origVar : CosetToLinEqTag p r
  | auxVar (R : Σ k, (CosetLang (Multiplicative (ZMod p)) r).Relations k) (g : CosetGen p r R) :
      CosetToLinEqTag p r
  | eqTag (R : Σ k, (CosetLang (Multiplicative (ZMod p)) r).Relations k) (j : Fin R.1) :
      CosetToLinEqTag p r

private abbrev CosetToLinEqTag.coord {p r : ℕ} : CosetToLinEqTag p r → Type
  | .origVar => Unit
  | .auxVar R _ => Fin R.1
  | .eqTag R _ => Fin R.1

private instance instFiniteCosetLangSigma (p r : ℕ) [NeZero p] :
    Finite (Σ k, (CosetLang (Multiplicative (ZMod p)) r).Relations k) := by
  classical
  let f : (Σ k, (CosetLang (Multiplicative (ZMod p)) r).Relations k) →
      (Σ k : Fin (r + 1), Set (Fin k.1 → Multiplicative (ZMod p))) :=
    fun ⟨k, R⟩ ↦ ⟨⟨k, Nat.lt_succ_of_le R.2.2.1⟩, R.1⟩
  refine Finite.of_injective f fun ⟨k₁, R₁⟩ ⟨k₂, R₂⟩ h ↦ ?_
  have hk : k₁ = k₂ := by
    have := congrArg (fun s ↦ s.1.1) h
    exact this
  subst hk
  have hset : R₁.1 = R₂.1 := by
    have := Sigma.mk.inj_iff.mp h
    exact eq_of_heq this.2
  exact Sigma.ext rfl (heq_of_eq (Subtype.ext hset))

private instance instFiniteCosetToLinEqTag (p r : ℕ) [NeZero p] :
    Finite (CosetToLinEqTag p r) := by
  classical
  let _ : Finite (Σ R : (Σ k, (CosetLang (Multiplicative (ZMod p)) r).Relations k),
      CosetGen p r R) := inferInstance
  let _ : Finite (Σ R : (Σ k, (CosetLang (Multiplicative (ZMod p)) r).Relations k), Fin R.1) :=
    inferInstance
  let f : CosetToLinEqTag p r →
      Unit ⊕
        ((Σ R : (Σ k, (CosetLang (Multiplicative (ZMod p)) r).Relations k), CosetGen p r R) ⊕
         (Σ R : (Σ k, (CosetLang (Multiplicative (ZMod p)) r).Relations k), Fin R.1)) := fun
    | .origVar => .inl ()
    | .auxVar R g => .inr (.inl ⟨R, g⟩)
    | .eqTag R j => .inr (.inr ⟨R, j⟩)
  refine Finite.of_injective f fun a b h ↦ ?_
  cases a <;> cases b <;>
    simp only [f, Sum.inl.injEq, Sum.inr.injEq, Sigma.mk.injEq, reduceCtorEq] at h
  · rfl
  · obtain ⟨rfl, hg⟩ := h; cases eq_of_heq hg; rfl
  · obtain ⟨rfl, hj⟩ := h; cases eq_of_heq hj; rfl

private instance instFiniteCosetToLinEqCoord (p r : ℕ) (t : CosetToLinEqTag p r) :
    Finite t.coord := by
  cases t <;> dsimp only [CosetToLinEqTag.coord] <;> infer_instance

/-- Tagged FO-interpretation translating a `CosetLang (Multiplicative (ZMod p)) r` instance `B`
into a `(LinEqLang p)` linear equation system (Lemma 2.5). -/
private noncomputable def cosetToLinEqTagged (p r : ℕ) :
    TaggedInterpretation (CosetLang (Multiplicative (ZMod p)) r) (LinEqLang p)
      (CosetToLinEqTag p r) CosetToLinEqTag.coord where
  domain
    | .origVar => ⊤
    | .auxVar R _ => Relations.formula R.2 (fun i ↦ Term.var i)
    | .eqTag R _ => Relations.formula R.2 (fun i ↦ Term.var i)
  rel {n} rel ts :=
    match n, rel with
    | 1, .var =>
      match ts 0 with
      | .origVar => ⊤
      | .auxVar _ _ => ⊤
      | .eqTag _ _ => ⊥
    | 1, .eq =>
      match ts 0 with
      | .eqTag _ _ => ⊤
      | _ => ⊥
    | 1, .rhs b =>
      match ts 0 with
      | .eqTag R j =>
        let _ : Decidable (b = cosetShiftAdd R.2 j) := Classical.dec _
        if b = cosetShiftAdd R.2 j then ⊤ else ⊥
      | _ => ⊥
    | 2, .coeff c =>
      match h0 : ts 0, h1 : ts 1 with
      | .eqTag _R j, .origVar =>
        let _ : Decidable (c = 1) := Classical.dec _
        if c = 1 then
          Term.equal (Term.var ⟨0, h0.symm ▸ j⟩) (Term.var ⟨1, h1.symm ▸ ()⟩)
        else ⊥
      | .eqTag R j, .auxVar R' g =>
        let _ : Decidable (R = R') := Classical.dec _
        if hR : R = R' then
          let _ : Decidable (c = -(Multiplicative.toAdd (g.1 (hR ▸ j)))) := Classical.dec _
          if c = -(Multiplicative.toAdd (g.1 (hR ▸ j))) then
            Formula.iInf fun i : Fin R.1 ↦
              Term.equal (Term.var ⟨0, h0.symm ▸ i⟩)
                (Term.var ⟨1, h1.symm ▸ Fin.cast (congrArg Sigma.fst hR) i⟩)
          else ⊥
        else ⊥
      | _, _ => ⊥

/-- One-dimensional interpretation handling subsingleton structures (`|B| ≤ 1`) in Lemma 2.5:
if the unique constant map `x ↦ γ` satisfies all active constraints for some `γ : ZMod p`, outputs
the empty (trivially solvable) linear system; otherwise outputs `0 = 1`. -/
private noncomputable def cosetToLinEqSubsingleton (p r : ℕ) [NeZero p] :
    Interpretation (CosetLang (Multiplicative (ZMod p)) r) (LinEqLang p) Unit :=
  let _ : Fintype (Σ k, (CosetLang (Multiplicative (ZMod p)) r).Relations k) :=
    Fintype.ofFinite _
  let satConst : (CosetLang (Multiplicative (ZMod p)) r).Formula Unit :=
    Formula.iSup fun γ : ZMod p ↦
      Formula.iInf fun R : (Σ k, (CosetLang (Multiplicative (ZMod p)) r).Relations k) ↦
        let _ : Decidable ((fun _ : Fin R.1 ↦ Multiplicative.ofAdd γ) ∈ R.2.1) := Classical.dec _
        if (fun _ : Fin R.1 ↦ Multiplicative.ofAdd γ) ∈ R.2.1 then ⊤
        else ∼(Relations.formula R.2 (fun _ ↦ Term.var ()))
  { domain := ∼satConst
    rel := fun {n} rel ↦
      match n, rel with
      | 1, .eq => ⊤
      | 1, .rhs b =>
        let _ : Decidable (b = 1) := Classical.dec _
        if b = 1 then ⊤ else ⊥
      | 1, .var => ⊥
      | 2, .coeff _ => ⊥ }

private theorem cosetToLinEqTagged_dom_eqTag_iff {p r : ℕ} {B : Type}
    [(CosetLang (Multiplicative (ZMod p)) r).Structure B]
    (R : Σ k, (CosetLang (Multiplicative (ZMod p)) r).Relations k) (j : Fin R.1) (b : Fin R.1 → B) :
    ((cosetToLinEqTagged p r).domain (.eqTag R j)).Realize b ↔
      RelMap (M := B) R.2 b := by
  exact Iff.rfl

private theorem cosetToLinEqTagged_dom_auxVar_iff {p r : ℕ} {B : Type}
    [(CosetLang (Multiplicative (ZMod p)) r).Structure B]
    (R : Σ k, (CosetLang (Multiplicative (ZMod p)) r).Relations k) (g : CosetGen p r R)
    (b : Fin R.1 → B) :
    ((cosetToLinEqTagged p r).domain (.auxVar R g)).Realize b ↔
      RelMap (M := B) R.2 b := by
  exact Iff.rfl

private theorem cosetToLinEqTagged_eq_iff {p r : ℕ} {B : Type}
    [(CosetLang (Multiplicative (ZMod p)) r).Structure B]
    (e : (cosetToLinEqTagged p r).Model B) :
    RelMap (L := LinEqLang p) (M := (cosetToLinEqTagged p r).Model B) LinEqRel.eq ![e] ↔
      ∃ R j, e.1 = .eqTag R j := by
  rw [TaggedInterpretation.relMap_model]
  rcases e with ⟨t, c, h⟩
  cases t <;> simp [cosetToLinEqTagged]

private theorem cosetToLinEqTagged_var_iff {p r : ℕ} {B : Type}
    [(CosetLang (Multiplicative (ZMod p)) r).Structure B]
    (x : (cosetToLinEqTagged p r).Model B) :
    RelMap (L := LinEqLang p) (M := (cosetToLinEqTagged p r).Model B) LinEqRel.var ![x] ↔
      x.1 = .origVar ∨ ∃ R g, x.1 = .auxVar R g := by
  rw [TaggedInterpretation.relMap_model]
  rcases x with ⟨t, c, h⟩
  cases t <;> simp [cosetToLinEqTagged]

private theorem cosetToLinEqTagged_rhs_iff {p r : ℕ} {B : Type}
    [(CosetLang (Multiplicative (ZMod p)) r).Structure B]
    (e : (cosetToLinEqTagged p r).Model B) (b : ZMod p) :
    RelMap (L := LinEqLang p) (M := (cosetToLinEqTagged p r).Model B) (LinEqRel.rhs b) ![e] ↔
      ∃ (R : Σ k, (CosetLang (Multiplicative (ZMod p)) r).Relations k) (j : Fin R.1),
        e.1 = .eqTag R j ∧ b = cosetShiftAdd R.2 j := by
  rw [TaggedInterpretation.relMap_model]
  rcases e with ⟨t, c, h⟩
  cases t with
  | origVar => simp [cosetToLinEqTagged]
  | auxVar _ _ => simp [cosetToLinEqTagged]
  | eqTag R j =>
    change (let _ : Decidable (b = cosetShiftAdd R.2 j) := Classical.dec _;
      if b = cosetShiftAdd R.2 j then (⊤ : (CosetLang (Multiplicative (ZMod p)) r).Formula _)
      else ⊥).Realize (M := B) _ ↔ _
    dsimp only
    split_ifs with hb
    · exact ⟨fun _ ↦ ⟨R, j, rfl, hb⟩, fun _ ↦ Formula.realize_top.mpr trivial⟩
    · refine ⟨fun h ↦ False.elim (Formula.realize_bot.mp h), ?_⟩
      rintro ⟨R', j', htag, hb'⟩
      cases htag
      exact hb hb'

private theorem cosetToLinEqTagged_coeff_eqTag_origVar {p r : ℕ} {B : Type}
    [(CosetLang (Multiplicative (ZMod p)) r).Structure B]
    (R : Σ k, (CosetLang (Multiplicative (ZMod p)) r).Relations k) (j : Fin R.1)
    (ce : Fin R.1 → B) (hde : ((cosetToLinEqTagged p r).domain (.eqTag R j)).Realize ce)
    (cx : Unit → B) (hdx : ((cosetToLinEqTagged p r).domain .origVar).Realize cx) (c : ZMod p) :
    RelMap (L := LinEqLang p) (M := (cosetToLinEqTagged p r).Model B) (LinEqRel.coeff c)
        ![(⟨.eqTag R j, ce, hde⟩ : (cosetToLinEqTagged p r).Model B), ⟨.origVar, cx, hdx⟩] ↔
      c = 1 ∧ ce j = cx () := by
  rw [TaggedInterpretation.relMap_model]
  let ts : Fin 2 → CosetToLinEqTag p r :=
    fun i ↦ (![(⟨.eqTag R j, ce, hde⟩ : (cosetToLinEqTagged p r).Model B),
      ⟨.origVar, cx, hdx⟩] i).1
  change (let _ : Decidable (c = 1) := Classical.dec _;
    if c = 1 then
      Term.equal (Term.var (⟨0, j⟩ : Σ i : Fin 2, (ts i).coord))
        (Term.var (⟨1, ()⟩ : Σ i : Fin 2, (ts i).coord))
    else (⊥ : (CosetLang (Multiplicative (ZMod p)) r).Formula _)).Realize (M := B) _ ↔ _
  dsimp only
  split_ifs with hc
  · simp only [hc, true_and]
    exact Iff.rfl
  · exact ⟨fun h ↦ False.elim (Formula.realize_bot.mp h), fun h ↦ absurd h.1 hc⟩

private theorem cosetToLinEqTagged_coeff_eqTag_auxVar {p r : ℕ} {B : Type}
    [(CosetLang (Multiplicative (ZMod p)) r).Structure B]
    (R : Σ k, (CosetLang (Multiplicative (ZMod p)) r).Relations k) (j : Fin R.1)
    (ce : Fin R.1 → B) (hde : ((cosetToLinEqTagged p r).domain (.eqTag R j)).Realize ce)
    (R' : Σ k, (CosetLang (Multiplicative (ZMod p)) r).Relations k) (g : CosetGen p r R')
    (cx : Fin R'.1 → B) (hdx : ((cosetToLinEqTagged p r).domain (.auxVar R' g)).Realize cx)
    (c : ZMod p) :
    RelMap (L := LinEqLang p) (M := (cosetToLinEqTagged p r).Model B) (LinEqRel.coeff c)
        ![(⟨.eqTag R j, ce, hde⟩ : (cosetToLinEqTagged p r).Model B), ⟨.auxVar R' g, cx, hdx⟩] ↔
      ∃ hR : R = R', c = -(Multiplicative.toAdd (g.1 (hR ▸ j))) ∧
        ∀ i : Fin R.1, ce i = cx (hR ▸ i) := by
  rw [TaggedInterpretation.relMap_model]
  let ts : Fin 2 → CosetToLinEqTag p r :=
    fun i ↦ (![(⟨.eqTag R j, ce, hde⟩ : (cosetToLinEqTagged p r).Model B),
      ⟨.auxVar R' g, cx, hdx⟩] i).1
  change (let _ : Decidable (R = R') := Classical.dec _;
    if hR : R = R' then
      let _ : Decidable (c = -(Multiplicative.toAdd (g.1 (hR ▸ j)))) := Classical.dec _
      if c = -(Multiplicative.toAdd (g.1 (hR ▸ j))) then
        Formula.iInf fun i : Fin R.1 ↦
          Term.equal (Term.var (⟨0, i⟩ : Σ k : Fin 2, (ts k).coord))
            (Term.var (⟨1, Fin.cast (congrArg Sigma.fst hR) i⟩ : Σ k : Fin 2, (ts k).coord))
      else ⊥
    else (⊥ : (CosetLang (Multiplicative (ZMod p)) r).Formula _)).Realize (M := B) _ ↔ _
  dsimp only
  by_cases hR : R = R'
  · subst hR
    rw [dite_eq_left_of_eq_true (eq_true rfl)]
    split_ifs with hc
    · simp only [hc, exists_true_left, true_and]
      exact Formula.realize_iInf.trans (forall_congr' fun _ ↦ Iff.rfl)
    · exact ⟨fun h ↦ False.elim (Formula.realize_bot.mp h), fun ⟨_, h, _⟩ ↦ absurd h hc⟩
  · rw [dite_eq_right_of_eq_false (eq_false hR)]
    exact ⟨fun h ↦ False.elim (Formula.realize_bot.mp h), fun ⟨h, _⟩ ↦ absurd h hR⟩

private theorem cosetToLinEqTagged_coeff_other_false {p r : ℕ} {B : Type}
    [(CosetLang (Multiplicative (ZMod p)) r).Structure B]
    (e x : (cosetToLinEqTagged p r).Model B) (c : ZMod p)
    (h : (∀ R j, e.1 ≠ .eqTag R j) ∨ (∃ R j, x.1 = .eqTag R j)) :
    ¬ RelMap (L := LinEqLang p) (M := (cosetToLinEqTagged p r).Model B) (LinEqRel.coeff c)
      ![e, x] := by
  rw [TaggedInterpretation.relMap_model]
  rcases e with ⟨te, ce, hde⟩
  rcases x with ⟨tx, cx, hdx⟩
  cases te with
  | origVar => simp [cosetToLinEqTagged]
  | auxVar _ _ => simp [cosetToLinEqTagged]
  | eqTag R j =>
    cases tx with
    | origVar =>
      rcases h with h1 | ⟨_, _, h2⟩
      · exact absurd rfl (h1 R j)
      · dsimp only at h2; cases h2
    | auxVar _ _ =>
      rcases h with h1 | ⟨_, _, h2⟩
      · exact absurd rfl (h1 R j)
      · dsimp only at h2; cases h2
    | eqTag _ _ => simp [cosetToLinEqTagged]

private theorem cosetToLinEqTagged_wellFormed {p r : ℕ} (B : Type)
    [(CosetLang (Multiplicative (ZMod p)) r).Structure B] :
    IsWellFormedLinEq p ((cosetToLinEqTagged p r).Model B) := by
  refine ⟨fun e he ↦ ?_, fun e x c₁ c₂ h1 h2 ↦ ?_⟩
  · obtain ⟨R, j, htag⟩ := (cosetToLinEqTagged_eq_iff e).mp he
    refine ⟨cosetShiftAdd R.2 j, (cosetToLinEqTagged_rhs_iff e _).mpr ⟨R, j, htag, rfl⟩,
      fun b hb ↦ ?_⟩
    obtain ⟨R', j', htag', hb'⟩ := (cosetToLinEqTagged_rhs_iff e b).mp hb
    have hEq := htag.symm.trans htag'
    cases hEq
    exact hb'
  · rcases e with ⟨te, ce, hde⟩
    rcases x with ⟨tx, cx, hdx⟩
    cases te with
    | origVar =>
      exact absurd h1 (cosetToLinEqTagged_coeff_other_false
        (⟨.origVar, ce, hde⟩ : (cosetToLinEqTagged p r).Model B)
        (⟨tx, cx, hdx⟩ : (cosetToLinEqTagged p r).Model B) _ (Or.inl fun _ _ h ↦ by cases h))
    | auxVar R g =>
      exact absurd h1 (cosetToLinEqTagged_coeff_other_false
        (⟨.auxVar R g, ce, hde⟩ : (cosetToLinEqTagged p r).Model B)
        (⟨tx, cx, hdx⟩ : (cosetToLinEqTagged p r).Model B) _ (Or.inl fun _ _ h ↦ by cases h))
    | eqTag R j =>
      cases tx with
      | eqTag R' j' =>
        exact absurd h1 (cosetToLinEqTagged_coeff_other_false
          (⟨.eqTag R j, ce, hde⟩ : (cosetToLinEqTagged p r).Model B)
          (⟨.eqTag R' j', cx, hdx⟩ : (cosetToLinEqTagged p r).Model B) _
          (Or.inr ⟨R', j', rfl⟩))
      | origVar =>
        have hc1 := ((cosetToLinEqTagged_coeff_eqTag_origVar R j ce hde cx hdx c₁).mp h1).1
        have hc2 := ((cosetToLinEqTagged_coeff_eqTag_origVar R j ce hde cx hdx c₂).mp h2).1
        exact hc1.trans hc2.symm
      | auxVar R' g =>
        obtain ⟨_, hc1, _⟩ :=
          (cosetToLinEqTagged_coeff_eqTag_auxVar R j ce hde R' g cx hdx c₁).mp h1
        obtain ⟨_, hc2, _⟩ :=
          (cosetToLinEqTagged_coeff_eqTag_auxVar R j ce hde R' g cx hdx c₂).mp h2
        exact hc1.trans hc2.symm

private theorem cosetToLinEqTagged_rhsVec_eqTag {p r : ℕ} [NeZero p] {B : Type}
    [(CosetLang (Multiplicative (ZMod p)) r).Structure B]
    (R : Σ k, (CosetLang (Multiplicative (ZMod p)) r).Relations k) (j : Fin R.1)
    (b : Fin R.1 → B) (hdom : ((cosetToLinEqTagged p r).domain (.eqTag R j)).Realize b) :
    linEqRhsVec p ((cosetToLinEqTagged p r).Model B)
      (⟨.eqTag R j, b, hdom⟩ : (cosetToLinEqTagged p r).Model B) =
      cosetShiftAdd R.2 j := by
  let e : (cosetToLinEqTagged p r).Model B := ⟨.eqTag R j, b, hdom⟩
  change linEqRhsVec p ((cosetToLinEqTagged p r).Model B) e = cosetShiftAdd R.2 j
  have he : RelMap (L := LinEqLang p) (M := (cosetToLinEqTagged p r).Model B) LinEqRel.eq ![e] :=
    (cosetToLinEqTagged_eq_iff e).mpr ⟨R, j, rfl⟩
  unfold linEqRhsVec
  simp only [he, ↓reduceIte]
  rw [Finset.sum_eq_single (cosetShiftAdd R.2 j)]
  · have h1 : RelMap (L := LinEqLang p) (M := (cosetToLinEqTagged p r).Model B)
        (LinEqRel.rhs (cosetShiftAdd R.2 j)) ![e] :=
      (cosetToLinEqTagged_rhs_iff e _).mpr ⟨R, j, rfl, rfl⟩
    simp [h1]
  · intro c _ hne
    have h0 : ¬ RelMap (L := LinEqLang p) (M := (cosetToLinEqTagged p r).Model B)
        (LinEqRel.rhs c) ![e] := by
      rw [cosetToLinEqTagged_rhs_iff]
      rintro ⟨R', j', htag, hc⟩
      cases htag
      exact hne hc
    simp [h0]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem cosetToLinEqTagged_mulVec_eqTag {p r : ℕ} [NeZero p] {B : Type} [Finite B]
    [(CosetLang (Multiplicative (ZMod p)) r).Structure B]
    (v : (cosetToLinEqTagged p r).Model B → ZMod p)
    (R : Σ k, (CosetLang (Multiplicative (ZMod p)) r).Relations k) (j : Fin R.1)
    (b : Fin R.1 → B) (hdom : ((cosetToLinEqTagged p r).domain (.eqTag R j)).Realize b) :
    let _ : Fintype ((cosetToLinEqTagged p r).Model B) := Fintype.ofFinite _
    let _ : Fintype (CosetGen p r R) := Fintype.ofFinite _
    (linEqMat p ((cosetToLinEqTagged p r).Model B)).mulVec v
      (⟨.eqTag R j, b, hdom⟩ : (cosetToLinEqTagged p r).Model B) =
      v (⟨.origVar, fun _ ↦ b j, by simp [cosetToLinEqTagged]⟩ :
          (cosetToLinEqTagged p r).Model B) -
        ∑ g : CosetGen p r R,
          Multiplicative.toAdd (g.1 j) *
            v (⟨.auxVar R g, b, hdom⟩ : (cosetToLinEqTagged p r).Model B) := by
  classical
  dsimp only
  let I := cosetToLinEqTagged p r
  let _ : Fintype (I.Model B) := Fintype.ofFinite _
  let _ : Fintype (CosetGen p r R) := Fintype.ofFinite _
  let e : I.Model B := ⟨.eqTag R j, b, hdom⟩
  let xOrig : I.Model B := ⟨.origVar, fun _ ↦ b j, by simp [I, cosetToLinEqTagged]⟩
  let fAux : CosetGen p r R → I.Model B := fun g ↦ ⟨.auxVar R g, b, hdom⟩
  let auxFin : Finset (I.Model B) := Finset.univ.image fAux
  change (linEqMat p (I.Model B)).mulVec v e =
    v xOrig - ∑ g : CosetGen p r R, Multiplicative.toAdd (g.1 j) * v (fAux g)
  have he_eq : RelMap (L := LinEqLang p) (M := I.Model B) LinEqRel.eq ![e] :=
    (cosetToLinEqTagged_eq_iff e).mpr ⟨R, j, rfl⟩
  have hdisj : xOrig ∉ auxFin := by
    intro h
    obtain ⟨g, _, hg⟩ := Finset.mem_image.mp h
    have htag := congrArg Sigma.fst (congrArg TaggedInterpretation.Model.toSigma hg)
    cases htag
  simp only [Matrix.mulVec, dotProduct]
  rw [← Finset.sum_subset (s₁ := insert xOrig auxFin) (Finset.subset_univ _)]
  · rw [Finset.sum_insert hdisj]
    have himg : ∑ x ∈ auxFin, linEqMat p (I.Model B) e x * v x =
        ∑ g : CosetGen p r R, linEqMat p (I.Model B) e (fAux g) * v (fAux g) := by
      refine Finset.sum_image fun g₁ _ g₂ _ heq ↦ ?_
      have h1 := congrArg Sigma.fst (congrArg TaggedInterpretation.Model.toSigma heq)
      cases h1; rfl
    rw [himg]
    have hmO : linEqMat p (I.Model B) e xOrig = 1 := by
      unfold linEqMat
      have hvO : RelMap (L := LinEqLang p) (M := I.Model B) LinEqRel.var ![xOrig] :=
        (cosetToLinEqTagged_var_iff xOrig).mpr (Or.inl rfl)
      simp only [he_eq, hvO, and_self, ↓reduceIte]
      rw [Finset.sum_eq_single (1 : ZMod p)]
      · have hc : RelMap (L := LinEqLang p) (M := I.Model B) (LinEqRel.coeff 1) ![e, xOrig] :=
          (cosetToLinEqTagged_coeff_eqTag_origVar R j b hdom _ _ 1).mpr ⟨rfl, rfl⟩
        simp [hc]
      · intro c _ hne
        have hc : ¬ RelMap (L := LinEqLang p) (M := I.Model B) (LinEqRel.coeff c) ![e, xOrig] := by
          rw [cosetToLinEqTagged_coeff_eqTag_origVar]; exact fun h ↦ hne h.1
        simp [hc]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hmO, one_mul, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    have hmA : linEqMat p (I.Model B) e (fAux g) = -(Multiplicative.toAdd (g.1 j)) := by
      unfold linEqMat
      have hvA : RelMap (L := LinEqLang p) (M := I.Model B) LinEqRel.var ![fAux g] :=
        (cosetToLinEqTagged_var_iff (fAux g)).mpr (Or.inr ⟨R, g, rfl⟩)
      simp only [he_eq, hvA, and_self, ↓reduceIte]
      rw [Finset.sum_eq_single (-(Multiplicative.toAdd (g.1 j)))]
      · have hc : RelMap (L := LinEqLang p) (M := I.Model B)
            (LinEqRel.coeff (-(Multiplicative.toAdd (g.1 j)))) ![e, fAux g] :=
          (cosetToLinEqTagged_coeff_eqTag_auxVar R j b hdom R g b hdom _).mpr
            ⟨rfl, rfl, fun _ ↦ rfl⟩
        simp [hc]
      · intro c _ hne
        have hc : ¬ RelMap (L := LinEqLang p) (M := I.Model B) (LinEqRel.coeff c) ![e, fAux g] := by
          intro h
          obtain ⟨_, hc, _⟩ :=
            (cosetToLinEqTagged_coeff_eqTag_auxVar R j b hdom R g b hdom c).mp h
          exact hne hc
        simp [hc]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hmA, neg_mul]
  · intro x _ hx_not
    have hxO : x ≠ xOrig := fun h ↦ hx_not (h ▸ Finset.mem_insert_self xOrig auxFin)
    have hxA : x ∉ auxFin := fun h ↦ hx_not (Finset.mem_insert_of_mem h)
    rcases x with ⟨tx, cx, hdx⟩
    cases tx with
    | eqTag R' j' =>
      let xEq : I.Model B := ⟨.eqTag R' j', cx, hdx⟩
      have hnotv : ¬ RelMap (L := LinEqLang p) (M := I.Model B) LinEqRel.var ![xEq] := by
        rw [cosetToLinEqTagged_var_iff]; rintro (h | ⟨_, _, h⟩) <;> cases h
      change linEqMat p (I.Model B) e xEq * v xEq = 0
      simp [linEqMat, hnotv]
    | origVar =>
      let xO : I.Model B := ⟨.origVar, cx, hdx⟩
      have hcx_ne : b j ≠ cx () := by
        intro heq
        apply hxO
        exact TaggedInterpretation.Model.ext_toSigma
          (Sigma.ext rfl (heq_of_eq (funext fun () ↦ heq.symm)))
      have hm0 : linEqMat p (I.Model B) e xO = 0 := by
        unfold linEqMat
        split_ifs
        · refine Finset.sum_eq_zero fun c _ ↦ ?_
          have hc : ¬ RelMap (L := LinEqLang p) (M := I.Model B) (LinEqRel.coeff c) ![e, xO] := by
            rw [cosetToLinEqTagged_coeff_eqTag_origVar]; exact fun h ↦ hcx_ne h.2
          simp [hc]
        · rfl
      change linEqMat p (I.Model B) e xO * v xO = 0
      rw [hm0, zero_mul]
    | auxVar R' g =>
      let xA : I.Model B := ⟨.auxVar R' g, cx, hdx⟩
      have hm0 : linEqMat p (I.Model B) e xA = 0 := by
        unfold linEqMat
        split_ifs
        · refine Finset.sum_eq_zero fun c _ ↦ ?_
          have hc : ¬ RelMap (L := LinEqLang p) (M := I.Model B) (LinEqRel.coeff c) ![e, xA] := by
            rw [cosetToLinEqTagged_coeff_eqTag_auxVar]
            rintro ⟨rfl, _, hall⟩
            have hce : b = cx := funext hall
            subst hce
            exact hxA (Finset.mem_image.mpr ⟨g, Finset.mem_univ _, rfl⟩)
          simp [hc]
        · rfl
      change linEqMat p (I.Model B) e xA * v xA = 0
      rw [hm0, zero_mul]

/-- **Lemma 2.5 (`lem:ZpcosetsAreEquations`)**: For every prime `p` and arity `r`, membership in
`CSP(ℤ_p^[r])` is first-order reducible (`Cslib.Logic.FO.Reduces`) to solvability of systems of
linear equations over `ZMod p`. -/
theorem lem_ZpcosetsAreEquations (p : ℕ) [Fact p.Prime] (r : ℕ) :
    let _ : (CosetLang (Multiplicative (ZMod p)) r).Structure (Multiplicative (ZMod p)) :=
      cosetTemplate (Multiplicative (ZMod p)) r
    Reduces (CSPClass (CosetLang (Multiplicative (ZMod p)) r) (Multiplicative (ZMod p)))
      (LinearSystemClass p) := by
  classical
  dsimp only
  let _ : (CosetLang (Multiplicative (ZMod p)) r).Structure (Multiplicative (ZMod p)) :=
    cosetTemplate (Multiplicative (ZMod p)) r
  refine Reduces.of_tagged (isoClosed_linearSystemClass p) (copyInvariant_linearSystemClass p)
    (cosetToLinEqTagged p r) (cosetToLinEqSubsingleton p r) ?_ ?_
  · -- Nontrivial `B`: verify `InCSP ↔ LinearSystemSolvable` on `(cosetToLinEqTagged p r).Model B`.
    intro B _ _
    let I := cosetToLinEqTagged p r
    let _ : Fintype B := Fintype.ofFinite B
    let _ : Fintype (I.Model B) := Fintype.ofFinite (I.Model B)
    simp only [CSPClass, LinearSystemClass, Set.mem_ofPred_eq, coe_bundledOf]
    have hwf : IsWellFormedLinEq p (I.Model B) := cosetToLinEqTagged_wellFormed B
    constructor
    · intro hcsp
      refine ⟨inferInstance, (linearSystemSolvable_iff p).mpr ⟨hwf, ?_⟩⟩
      obtain ⟨φ⟩ := inCSP_iff.mp hcsp
      have htuple_ex : ∀ (R : Σ k, (CosetLang (Multiplicative (ZMod p)) r).Relations k)
          (b : Fin R.1 → B), RelMap (M := B) R.2 b →
          ∃ d ∈ cosetSubgroupAdd R.2,
            ∀ j : Fin R.1, Multiplicative.toAdd (φ (b j)) =
              Multiplicative.toAdd (d j) + cosetShiftAdd R.2 j := fun R b hb ↦ by
        have hmem : (fun j ↦ Multiplicative.ofAdd (Multiplicative.toAdd (φ (b j)))) ∈ R.2.1 := by
          have h1 := φ.map_rel' R.2 b hb
          have heq : (fun j ↦ Multiplicative.ofAdd (Multiplicative.toAdd (φ (b j)))) = φ ∘ b :=
            funext fun j ↦ by simp
          rw [heq]; exact h1
        exact (cosetRel_eq_add R.2 _).mp hmem
      let v : I.Model B → ZMod p := fun e ↦
        match e with
        | ⟨.origVar, c, _⟩ => Multiplicative.toAdd (φ (c ()))
        | ⟨.auxVar R g, c, hdom⟩ =>
          have hrel : RelMap (M := B) R.2 c := (cosetToLinEqTagged_dom_auxVar_iff R g c).mp hdom
          if g.1 = (htuple_ex R c hrel).choose then 1 else 0
        | ⟨.eqTag _ _, _, _⟩ => 0
      refine ⟨v, funext fun e ↦ ?_⟩
      rcases e with ⟨te, ce, hde⟩
      cases te with
      | origVar =>
        let eO : I.Model B := ⟨.origVar, ce, hde⟩
        change (linEqMat p (I.Model B)).mulVec v eO = linEqRhsVec p (I.Model B) eO
        have hnot : ¬ RelMap (L := LinEqLang p) (M := I.Model B) LinEqRel.eq ![eO] := by
          rw [cosetToLinEqTagged_eq_iff]; rintro ⟨_, _, h⟩; cases h
        simp [Matrix.mulVec, dotProduct, linEqMat, linEqRhsVec, hnot]
      | auxVar R g =>
        let eA : I.Model B := ⟨.auxVar R g, ce, hde⟩
        change (linEqMat p (I.Model B)).mulVec v eA = linEqRhsVec p (I.Model B) eA
        have hnot : ¬ RelMap (L := LinEqLang p) (M := I.Model B) LinEqRel.eq ![eA] := by
          rw [cosetToLinEqTagged_eq_iff]; rintro ⟨_, _, h⟩; cases h
        simp [Matrix.mulVec, dotProduct, linEqMat, linEqRhsVec, hnot]
      | eqTag R j =>
        let eE : I.Model B := ⟨.eqTag R j, ce, hde⟩
        change (linEqMat p (I.Model B)).mulVec v eE = linEqRhsVec p (I.Model B) eE
        have hrel : RelMap (M := B) R.2 ce := (cosetToLinEqTagged_dom_eqTag_iff R j ce).mp hde
        let d₀ := (htuple_ex R ce hrel).choose
        have hd₀_mem : d₀ ∈ cosetSubgroupAdd R.2 := (htuple_ex R ce hrel).choose_spec.1
        have hd₀_eq := (htuple_ex R ce hrel).choose_spec.2 j
        rw [cosetToLinEqTagged_rhsVec_eqTag R j ce hde]
        have hmul := cosetToLinEqTagged_mulVec_eqTag v R j ce hde
        dsimp only at hmul
        have hfeq : Fintype.ofFinite (I.Model B) = ‹Fintype (I.Model B)› := Subsingleton.elim _ _
        rw [hfeq] at hmul
        rw [hmul]
        let _ : Fintype (CosetGen p r R) := Fintype.ofFinite _
        have hsum : ∑ g : CosetGen p r R,
            Multiplicative.toAdd (g.1 j) * v ⟨.auxVar R g, ce, hde⟩ =
            Multiplicative.toAdd (d₀ j) := by
          rw [Finset.sum_eq_single (⟨d₀, hd₀_mem⟩ : CosetGen p r R)]
          · simp [v, d₀]
          · intro g _ hne
            have hne1 : g.1 ≠ d₀ := fun h ↦ hne (Subtype.ext h)
            simp [v, d₀, hne1]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hsum]
        dsimp only [v]
        rw [hd₀_eq, add_sub_cancel_left]
    · -- Converse: any solution `v` of `(cosetToLinEqTagged p r).Model B` gives a homomorphism.
      rintro ⟨_, hsol⟩
      rw [linearSystemSolvable_iff] at hsol
      obtain ⟨_, v, hv⟩ := hsol
      rw [inCSP_iff]
      let φfun : B → Multiplicative (ZMod p) := fun x ↦
        Multiplicative.ofAdd (v ⟨.origVar, fun _ ↦ x, by simp [cosetToLinEqTagged]⟩)
      refine ⟨{ toFun := φfun
                map_fun' := fun fn ↦ isEmptyElim fn
                map_rel' := fun {k} R b hb ↦ ?_ }⟩
      let Rσ : Σ m, (CosetLang (Multiplicative (ZMod p)) r).Relations m := ⟨k, R⟩
      have hdom_b : (I.domain (.eqTag Rσ ⟨0, R.2.1⟩)).Realize b :=
        (cosetToLinEqTagged_dom_eqTag_iff Rσ ⟨0, R.2.1⟩ b).mpr hb
      let _ : Fintype (CosetGen p r Rσ) := Fintype.ofFinite _
      let dSum : Fin k → Multiplicative (ZMod p) :=
        ∏ g : CosetGen p r Rσ, g.1 ^ (v ⟨.auxVar Rσ g, b, hdom_b⟩).val
      have hdSum_mem : dSum ∈ cosetSubgroupAdd R :=
        Subgroup.prod_mem _ fun g _ ↦ Subgroup.pow_mem _ g.2 _
      change (fun j ↦ φfun (b j)) ∈ R.1
      rw [show (fun j ↦ φfun (b j)) =
        (fun j ↦ Multiplicative.ofAdd (v ⟨.origVar, fun _ ↦ b j, by simp [cosetToLinEqTagged]⟩))
        from rfl]
      rw [cosetRel_eq_add R]
      refine ⟨dSum, hdSum_mem, fun j ↦ ?_⟩
      have hve := congrFun hv ⟨.eqTag Rσ j, b, hdom_b⟩
      rw [cosetToLinEqTagged_rhsVec_eqTag Rσ j b hdom_b] at hve
      have hmul := cosetToLinEqTagged_mulVec_eqTag v Rσ j b hdom_b
      dsimp only at hmul
      have hfeq : Fintype.ofFinite (I.Model B) = ‹Fintype (I.Model B)› := Subsingleton.elim _ _
      rw [hfeq] at hmul
      rw [hmul] at hve
      have hdSum_j : Multiplicative.toAdd (dSum j) =
          ∑ g : CosetGen p r Rσ,
            Multiplicative.toAdd (g.1 j) * v ⟨.auxVar Rσ g, b, hdom_b⟩ := by
        simp only [dSum, Finset.prod_apply, Pi.pow_apply]
        rw [toAdd_prod]
        refine Finset.sum_congr rfl fun g _ ↦ ?_
        rw [toAdd_pow, nsmul_eq_mul, ZMod.natCast_zmod_val, mul_comm]
      rw [hdSum_j]
      have hadd := congrArg (· + ∑ g : CosetGen p r Rσ,
        Multiplicative.toAdd (g.1 j) * v ⟨.auxVar Rσ g, b, hdom_b⟩) hve
      rw [sub_add_cancel, add_comm] at hadd
      exact hadd
  · -- Subsingleton `B`: verify `InCSP ↔ LinearSystemSolvable` on `cosetToLinEqSubsingleton`.
    intro B _ hsub
    let S := cosetToLinEqSubsingleton p r
    let _ : Fintype B := Fintype.ofFinite B
    let _ : Fintype (S.Model B) := Fintype.ofFinite (S.Model B)
    simp only [CSPClass, LinearSystemClass, Set.mem_ofPred_eq, coe_bundledOf]
    have hsat_iff : ∀ x : B,
        (S.domain.Realize (M := B) (fun _ ↦ x)) ↔
          ¬ InCSP (CosetLang (Multiplicative (ZMod p)) r) (Multiplicative (ZMod p)) B := by
      intro x
      have hdom : (S.domain.Realize (M := B) (fun _ ↦ x)) ↔
          ¬ (∃ γ : ZMod p, ∀ (R : Σ k, (CosetLang (Multiplicative (ZMod p)) r).Relations k),
            RelMap (M := B) R.2 (fun _ ↦ x) →
              (fun _ : Fin R.1 ↦ Multiplicative.ofAdd γ) ∈ R.2.1) := by
        dsimp only [S, cosetToLinEqSubsingleton]
        simp only [Formula.realize_not, Formula.realize_iSup, Formula.realize_iInf]
        refine not_congr (exists_congr fun γ ↦ forall_congr' fun R ↦ ?_)
        split_ifs with hmem
        · simp [hmem]
        · simp only [hmem, imp_false]
          exact Iff.rfl
      rw [hdom]
      refine not_congr ?_
      rw [inCSP_iff]
      constructor
      · rintro ⟨γ, hγ⟩
        refine ⟨{ toFun := fun _ ↦ Multiplicative.ofAdd γ
                  map_fun' := fun fn ↦ isEmptyElim fn
                  map_rel' := fun {k} R b hb ↦ ?_ }⟩
        have hb_eq : b = fun _ ↦ x := funext fun _ ↦ Subsingleton.elim _ _
        rw [hb_eq] at hb
        exact hγ ⟨k, R⟩ hb
      · rintro ⟨φ⟩
        refine ⟨Multiplicative.toAdd (φ x), fun ⟨k, R⟩ hb ↦ ?_⟩
        have h1 := φ.map_rel' R (fun _ ↦ x) hb
        have heq : (fun _ : Fin k ↦ Multiplicative.ofAdd (Multiplicative.toAdd (φ x))) =
            (φ ∘ fun _ : Fin k ↦ x) := funext fun _ ↦ by simp
        rw [heq]
        exact h1
    constructor
    · intro hcsp
      refine ⟨inferInstance, (linearSystemSolvable_iff p).mpr ?_⟩
      have hemp : IsEmpty (S.Model B) :=
        ⟨fun m ↦ (hsat_iff (m.1 ())).mp m.2 hcsp⟩
      refine ⟨⟨fun e ↦ hemp.elim e, fun e ↦ hemp.elim e⟩, fun e ↦ hemp.elim e,
        funext fun e ↦ hemp.elim e⟩
    · rintro ⟨_, hsol⟩
      by_contra hnot
      have hne : Nonempty B := by
        by_contra he
        let _ : IsEmpty B := not_nonempty_iff.mp he
        apply hnot
        rw [inCSP_iff]
        exact ⟨{ toFun := isEmptyElim
                 map_fun' := fun fn ↦ isEmptyElim fn
                 map_rel' := fun R b _ ↦ isEmptyElim (b ⟨0, R.2.1⟩) }⟩
      obtain ⟨x⟩ := hne
      let m : S.Model B := ⟨fun _ ↦ x, (hsat_iff x).mpr hnot⟩
      rw [linearSystemSolvable_iff] at hsol
      obtain ⟨_, v, hv⟩ := hsol
      have hvm : (linEqMat p (S.Model B)).mulVec v m = linEqRhsVec p (S.Model B) m :=
        congrFun hv m
      have hmat0 : ∀ y : S.Model B, linEqMat p (S.Model B) m y = 0 := fun y ↦ by
        unfold linEqMat
        have hv0 : ¬ RelMap (L := LinEqLang p) LinEqRel.var ![y] := by
          rw [Interpretation.relMap_model]; simp [S, cosetToLinEqSubsingleton]
        simp [hv0]
      have hrhs1 : linEqRhsVec p (S.Model B) m = 1 := by
        unfold linEqRhsVec
        have heq1 : RelMap (L := LinEqLang p) LinEqRel.eq ![m] := by
          rw [Interpretation.relMap_model]; simp [S, cosetToLinEqSubsingleton]
        simp only [heq1, ↓reduceIte]
        rw [Finset.sum_eq_single (1 : ZMod p)]
        · have h1 : RelMap (L := LinEqLang p) (LinEqRel.rhs 1) ![m] := by
            rw [Interpretation.relMap_model]; simp [S, cosetToLinEqSubsingleton]
          simp [h1]
        · intro b _ hne1
          have h0 : ¬ RelMap (L := LinEqLang p) (LinEqRel.rhs b) ![m] := by
            rw [Interpretation.relMap_model]
            dsimp only [S, cosetToLinEqSubsingleton]; simp [hne1]
          simp [h0]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp [Matrix.mulVec, dotProduct, hmat0, hrhs1] at hvm


end Papers.arxiv_2407_09097
