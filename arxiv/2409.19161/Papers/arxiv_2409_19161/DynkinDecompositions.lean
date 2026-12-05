module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Fring, "Toda field theories and
   Calogero models associated to infinite Weyl groups", arXiv:2409.19161 (v1),
   https://arxiv.org/abs/2409.19161, DOI: https://doi.org/10.1088/1742-6596/2912/1/012021.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Lie.PrincipalSubalgebra
public import Papers.arxiv_2409_19161.Defs
public import Papers.arxiv_2409_19161.LorentzianRoots
public import TauCeti.LinearAlgebra.RootSystem.AffineDynkinType.Basic
public import TauCeti.LinearAlgebra.RootSystem.FiniteType.Diagram
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Lie.Presentation.Serre
import TauCeti.LinearAlgebra.RootSystem.FiniteType.Basic
import TauCeti.LinearAlgebra.RootSystem.FiniteType.Classical
import TauCeti.LinearAlgebra.RootSystem.FiniteType.Dynkin

/-!
# Hyperbolic vs. Lorentzian Diagrams, Principal Subalgebras, and `D_k = 0` Decompositions

Remaining Section 2 formalization of Andreas Fring (2024), `arXiv:2409.19161v1`, under standard
Lean axioms: Chevalley--Serre relations, hyperbolic vs. Lorentzian Dynkin diagrams (`E₁₀`, `E₁₁`),
principal `SO(3)` and `SO(1,2)` subalgebras, Erratum 2 on Eqs. (187)--(194), `ρ² < 0` necessity,
and `D_k = 0` decompositions `D₂₅⁽²⁾ = E₇⁽¹⁾ ◇ L ◇ D₁₈` and `A₂₄⁽¹⁰⁾ = E₆⁽³⁾ ◇ L ◇ A₄ ◇ L² ◇ A₁₈`.

## Formalization Notes

* Eqs. (187)--(194): literal `Ĵ₃ = -∑ D̂ᵢ Hᵢ` with `pᵢ qᵢ = -D̂ᵢ` yields `[Ĵ₊, Ĵ₋] = +Ĵ₃` and
  `[Ĵ₃, Ĵ_±] = ∓Ĵ_±`, contradicting all three bracket signs claimed in Eqs. (187)--(188).
* `D₂₅⁽²⁾` diagram picture: two horizontal edges around `-ℓ` (`γ_{-1} - (-ℓ) - β₁`) are visually
  omitted from the LaTeX picture; `d25TwoCartan` implements the exact algebraic `D₂₅⁽²⁾` matrix.
-/

public section

namespace Papers.arxiv_2409_19161

open scoped Matrix

private def cartanFromEdges {n : ℕ} (es : List (ℕ × ℕ)) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j ↦ if i = j then 2 else
    if es.any fun p ↦ (i.1 = p.1 ∧ j.1 = p.2) ∨ (i.1 = p.2 ∧ j.1 = p.1) then -1 else 0

private lemma cartanFromEdges_diag {n : ℕ} (es : List (ℕ × ℕ)) (i : Fin n) :
    cartanFromEdges es i i = 2 := by simp [cartanFromEdges]

private lemma cartanFromEdges_symm {n : ℕ} (es : List (ℕ × ℕ)) (i j : Fin n) :
    cartanFromEdges es i j = cartanFromEdges es j i := by
  by_cases hij : i = j
  · subst hij; rfl
  · have ha : (es.any fun p ↦ (i.1 = p.1 ∧ j.1 = p.2) ∨ (i.1 = p.2 ∧ j.1 = p.1)) =
        (es.any fun p ↦ (j.1 = p.1 ∧ i.1 = p.2) ∨ (j.1 = p.2 ∧ i.1 = p.1)) :=
      congrArg es.any (funext fun p ↦ decide_eq_decide.mpr (by tauto))
    simp only [cartanFromEdges, Matrix.of_apply, hij, Ne.symm hij, ↓reduceIte]; rw [ha]

private lemma fin_all2_eq {n : ℕ} {f g : Fin n → Fin n → ℤ}
    (h : ((List.finRange n).all fun a ↦ (List.finRange n).all fun b ↦ f a b == g a b) = true)
    (i j : Fin n) : f i j = g i j :=
  beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp h i (List.mem_finRange i)) j
    (List.mem_finRange j))

/-! ### 1. Extended Integer Cartan Matrices and Chevalley--Serre Relations -/

/-- Integer `n`-extended `E₈` Cartan matrix on `ExtRootIdx 8 n`. -/
def e8ExtCartanInt (n : ℕ) : Matrix (ExtRootIdx 8 n) (ExtRootIdx 8 n) ℤ :=
  Matrix.of fun i j ↦ match i, j with
    | .finite a, .finite b => CartanMatrix.E 8 a b
    | .finite a, .affine => if a.1 = 7 then -1 else 0
    | .affine, .finite b => if b.1 = 7 then -1 else 0
    | .affine, .affine => 2
    | .affine, .lorentz k => if k.1 = 0 then -1 else 0
    | .lorentz k, .affine => if k.1 = 0 then -1 else 0
    | .finite _, .lorentz _ | .lorentz _, .finite _ => 0
    | .lorentz k, .lorentz l =>
        if k = l then 2 else if k.1 + 1 = l.1 ∨ l.1 + 1 = k.1 then -1 else 0

@[simp] theorem e8ExtCartanInt_apply (n : ℕ) (i j : ExtRootIdx 8 n) :
    e8ExtCartanInt n i j = match i, j with
      | .finite a, .finite b => CartanMatrix.E 8 a b
      | .finite a, .affine => if a.1 = 7 then -1 else 0
      | .affine, .finite b => if b.1 = 7 then -1 else 0
      | .affine, .affine => 2
      | .affine, .lorentz k => if k.1 = 0 then -1 else 0
      | .lorentz k, .affine => if k.1 = 0 then -1 else 0
      | .finite _, .lorentz _ | .lorentz _, .finite _ => 0
      | .lorentz k, .lorentz l =>
          if k = l then 2 else if k.1 + 1 = l.1 ∨ l.1 + 1 = k.1 then -1 else 0 := by
  rw [e8ExtCartanInt]; rfl

/-- Integer Cartan matrix of `E₁₀ = E₈⁽¹⁾`. -/
def e10CartanInt : Matrix (ExtRootIdx 8 1) (ExtRootIdx 8 1) ℤ := e8ExtCartanInt 1

/-- Integer Cartan matrix of `E₁₁ = E₈⁽²⁾`. -/
def e11CartanInt : Matrix (ExtRootIdx 8 2) (ExtRootIdx 8 2) ℤ := e8ExtCartanInt 2

theorem e10CartanInt_apply (i j : ExtRootIdx 8 1) : e10CartanInt i j = e8ExtCartanInt 1 i j := by
  rw [e10CartanInt]

theorem e11CartanInt_apply (i j : ExtRootIdx 8 2) : e11CartanInt i j = e8ExtCartanInt 2 i j := by
  rw [e11CartanInt]

private lemma e8ExtCartanInt_symm (n : ℕ) (x y : ExtRootIdx 8 n) :
    e8ExtCartanInt n x y = e8ExtCartanInt n y x := by
  cases x <;> cases y <;> simp only [e8ExtCartanInt_apply]
  · simp only [CartanMatrix.E, Matrix.of_apply]; split_ifs <;> first | rfl | omega
  · simp only [eq_comm, or_comm]

/-- Real-valued extended Cartan matrix of `e8RootDatum` agrees with `e8ExtCartanInt`. -/
theorem extCartanMatrix_e8_eq_cast (n : ℕ) [NeZero n] (i j : ExtRootIdx 8 n) :
    extCartanMatrix e8RootDatum n i j = (e8ExtCartanInt n i j : ℝ) := by
  have hθ : ∀ a : Fin 8, eucDot 8 (e8RootDatum.alpha a) e8RootDatum.theta =
      if a.1 = 7 then 1 else 0 := fun a ↦ by
    fin_cases a <;> simp [eucDot_apply, e8RootDatum_alpha_def, Fin.sum_univ_eight]; norm_num
  have hll : ∀ {k l : Fin n}, k.1 ≤ l.1 → extCartanMatrix e8RootDatum n (.lorentz k)
      (.lorentz l) = (e8ExtCartanInt n (.lorentz k) (.lorentz l) : ℝ) := fun {k l} hle ↦ by
    by_cases hkl : k = l
    · subst hkl; rw [extCartanMatrix_diag]; simp
    · have hne : k.1 ≠ l.1 := Fin.ext_iff.not.mp hkl
      by_cases hadj : k.1 + 1 = l.1
      · rw [← show (⟨k.1 + 1, by have := l.isLt; omega⟩ : Fin n) = l from Fin.ext hadj,
          extCartanMatrix_lorentz_succ]; simp [hkl, hadj]
      · rw [extCartanMatrix_lorentz_far e8RootDatum n (by omega)]
        simp [hkl, hadj, show l.1 + 1 ≠ k.1 by omega]
  have haf : ∀ a : Fin 8, extCartanMatrix e8RootDatum n (.finite a) .affine =
      (e8ExtCartanInt n (.finite a) .affine : ℝ) := fun a ↦ by
    rw [extCartanMatrix_finite_affine, hθ]; by_cases ha : a.1 = 7 <;> simp [ha]
  have hal : ∀ l : Fin n, extCartanMatrix e8RootDatum n .affine (.lorentz l) =
      (e8ExtCartanInt n .affine (.lorentz l) : ℝ) := fun l ↦ by
    by_cases hl : l.1 = 0
    · have hlz : l = 0 := Fin.ext hl; subst hlz; rw [extCartanMatrix_affine_lorentz_zero]; simp
    · rw [extCartanMatrix_affine_lorentz_of_pos e8RootDatum n (Nat.pos_of_ne_zero hl)]; simp [hl]
  cases i with
  | finite a => cases j with
    | finite b => rw [extCartanMatrix_finite_finite, e8RootDatum_cartan_eq]; rfl
    | affine => exact haf a
    | lorentz l => rw [extCartanMatrix_finite_lorentz]; simp
  | affine => cases j with
    | finite b => rw [extCartanMatrix_comm, e8ExtCartanInt_symm]; exact haf b
    | affine => rw [extCartanMatrix_diag]; simp
    | lorentz l => exact hal l
  | lorentz k => cases j with
    | finite b => rw [extCartanMatrix_comm, extCartanMatrix_finite_lorentz]; simp
    | affine => rw [extCartanMatrix_comm, e8ExtCartanInt_symm]; exact hal k
    | lorentz l =>
      rcases le_total k.1 l.1 with h | h
      · exact hll h
      · rw [extCartanMatrix_comm, e8ExtCartanInt_symm]; exact hll h

theorem extCartanMatrix_e10_eq :
    extCartanMatrix e8RootDatum 1 = e10CartanInt.map (Int.cast : ℤ → ℝ) := by
  ext i j; simp only [Matrix.map_apply, e10CartanInt_apply]; exact extCartanMatrix_e8_eq_cast 1 i j

theorem extCartanMatrix_e11_eq :
    extCartanMatrix e8RootDatum 2 = e11CartanInt.map (Int.cast : ℤ → ℝ) := by
  ext i j; simp only [Matrix.map_apply, e11CartanInt_apply]; exact extCartanMatrix_e8_eq_cast 2 i j

/-- Explicit Chevalley--Serre relations for any `TauCeti.IsSerreSystem`. -/
theorem serre_relations_of_isSerreSystem {B L : Type*} [LieRing L] [LieAlgebra ℝ L]
    {K : Matrix B B ℤ} {H E F : B → L} (hs : TauCeti.IsSerreSystem ℝ K H E F) :
    (∀ i j, ⁅H i, H j⁆ = 0) ∧ (∀ i j, ⁅H i, E j⁆ = (K i j : ℝ) • E j) ∧
      (∀ i j, ⁅H i, F j⁆ = -(K i j : ℝ) • F j) ∧ (∀ i, ⁅E i, F i⁆ = H i) ∧
      (∀ i j, i ≠ j → ⁅E i, F j⁆ = 0) ∧
      (∀ i j, (LieAlgebra.ad ℝ L (E i) ^ (-K i j).toNat) ⁅E i, E j⁆ = 0) ∧
      (∀ i j, (LieAlgebra.ad ℝ L (F i) ^ (-K i j).toNat) ⁅F i, F j⁆ = 0) :=
  ⟨hs.lie_H_H, hs.lie_H_E_smul, hs.lie_H_F_smul, hs.lie_E_F_self, hs.lie_E_F_of_ne,
    hs.ad_pow_lie_E_E, hs.ad_pow_lie_F_F⟩

/-- `e8ExtCartanInt n` is a generalized Cartan matrix. -/
theorem isGeneralizedCartan_e8ExtCartanInt (n : ℕ) :
    (∀ i, e8ExtCartanInt n i i = 2) ∧ (∀ i j, i ≠ j → e8ExtCartanInt n i j ≤ 0) ∧
      (∀ i j, e8ExtCartanInt n i j = 0 → e8ExtCartanInt n j i = 0) := by
  refine ⟨fun i ↦ by cases i <;> simp [CartanMatrix.E_diag], fun i j hij ↦ ?_,
    fun i j h ↦ by rwa [e8ExtCartanInt_symm]⟩
  cases i <;> cases j <;> simp only [e8ExtCartanInt_apply] <;>
    try (first | omega | (split_ifs <;> omega))
  · have : _ ≠ _ := fun h ↦ hij (congrArg ExtRootIdx.finite h)
    simp [CartanMatrix.E, this]; split_ifs <;> lia
  · exact absurd rfl hij
  · have : _ ≠ _ := fun h ↦ hij (congrArg ExtRootIdx.lorentz h)
    simp [this]; split_ifs <;> omega

theorem linearIndependent_serreH_e10 : LinearIndependent ℝ (TauCeti.serreH ℝ e10CartanInt) :=
  have h := isGeneralizedCartan_e8ExtCartanInt 1
  LieAlgebra.linearIndependent_serreH_of_isGeneralizedCartan h.1 h.2.1 h.2.2

theorem linearIndependent_serreH_e11 : LinearIndependent ℝ (TauCeti.serreH ℝ e11CartanInt) :=
  have h := isGeneralizedCartan_e8ExtCartanInt 2
  LieAlgebra.linearIndependent_serreH_of_isGeneralizedCartan h.1 h.2.1 h.2.2

/-! ### 2. Hyperbolic vs. Lorentzian Diagrams (`E₁₀` vs. `E₁₁`) -/

/-- Principal submatrix of `K` on connected component `c` after deleting node `k`. -/
def deletedComponentMatrix {B : Type*} (K : Matrix B B ℤ) (k : B)
    (c : ((TauCeti.diagramGraph K).induce {i | i ≠ k}).ConnectedComponent) :
    Matrix c.supp c.supp ℤ := K.submatrix (fun x : c.supp ↦ x.1.1) (fun x : c.supp ↦ x.1.1)

/-- `M` is a reindexing of a valid affine Cartan matrix (`TauCeti.AffineDynkinType`). -/
def IsAffineTypeMatrix {C : Type*} (M : Matrix C C ℤ) : Prop :=
  ∃ (t : TauCeti.AffineDynkinType) (e : Fin t.nodes ≃ C), t.Valid ∧ M = t.cartanMatrix.reindex e e

/-- Deletion of node `k` leaves finite-type components and at most one affine-type component. -/
def IsFiniteOrAtMostOneAffineDeletion {B : Type*} (K : Matrix B B ℤ) (k : B) : Prop :=
  let G := (TauCeti.diagramGraph K).induce {i | i ≠ k}
  (∀ c : G.ConnectedComponent, TauCeti.IsFiniteType (deletedComponentMatrix K k c) ∨
    IsAffineTypeMatrix (deletedComponentMatrix K k c)) ∧
  ∀ c₁ c₂ : G.ConnectedComponent, IsAffineTypeMatrix (deletedComponentMatrix K k c₁) →
    IsAffineTypeMatrix (deletedComponentMatrix K k c₂) → c₁ = c₂

/-- Hyperbolic diagram: every node deletion satisfies `IsFiniteOrAtMostOneAffineDeletion`. -/
def IsHyperbolicDiagram {B : Type*} (K : Matrix B B ℤ) : Prop :=
  ∀ k : B, IsFiniteOrAtMostOneAffineDeletion K k

/-- Lorentzian diagram: at least one deletion satisfies `IsFiniteOrAtMostOneAffineDeletion`. -/
def IsLorentzianDiagram {B : Type*} (K : Matrix B B ℤ) : Prop :=
  ∃ k : B, IsFiniteOrAtMostOneAffineDeletion K k

theorem IsHyperbolicDiagram.isLorentzianDiagram {B : Type*} [Nonempty B] {K : Matrix B B ℤ}
    (h : IsHyperbolicDiagram K) : IsLorentzianDiagram K := ⟨Classical.arbitrary B, h _⟩

private lemma eq_reindex_iff {α β R : Type*} (e : α ≃ β) (M : Matrix β β R) (N : Matrix α α R) :
    M = N.reindex e e ↔ ∀ a b : α, M (e a) (e b) = N a b :=
  ⟨by rintro rfl a b; simp, fun h ↦ by ext x y; rw [Matrix.reindex_apply,
    Matrix.submatrix_apply, ← h (e.symm x) (e.symm y), e.apply_symm_apply, e.apply_symm_apply]⟩

private lemma affine_cartan_eq_of_adj_nat {t : TauCeti.AffineDynkinType} (ht : t.IsGraphical)
    (M : Matrix (Fin t.nodes) (Fin t.nodes) ℤ) (p : ℕ → ℕ → Bool)
    (hp : ∀ i j : Fin t.nodes, t.graph.Adj i j ↔ p i.1 j.1 = true)
    (hm : ∀ i j : Fin t.nodes, M i j = if i.1 = j.1 then 2 else if p i.1 j.1 then -1 else 0) :
    M = t.cartanMatrix := by
  ext i j; rw [TauCeti.AffineDynkinType.cartanMatrix_apply ht, hm i j]
  by_cases hij : i = j <;> [(subst hij; simp); simp [hij, Fin.val_ne_of_ne hij, hp i j]]

/-- A valid affine Cartan matrix is never of finite type. -/
theorem IsAffineTypeMatrix.not_isFiniteType {C : Type*} (M : Matrix C C ℤ)
    (haff : IsAffineTypeMatrix M) : ¬ TauCeti.IsFiniteType M := by
  obtain ⟨t, e, ht, rfl⟩ := haff; intro hfin
  have hfin' : TauCeti.IsFiniteType t.cartanMatrix :=
    (show t.cartanMatrix = (t.cartanMatrix.reindex e e).submatrix e e by ext i j; simp) ▸
      hfin.submatrix e.injective
  have hx : ∀ i : Fin t.nodes,
      (t.marks i : ℚ) * ∑ j : Fin t.nodes, (t.cartanMatrix i j : ℚ) * (t.marks j : ℚ) ≤ 0 :=
    fun i ↦ by
      have h0q : ∑ j : Fin t.nodes, (t.cartanMatrix i j : ℚ) * (t.marks j : ℚ) = 0 := by
        exact_mod_cast congr_fun (TauCeti.AffineDynkinType.cartanMatrix_mulVec_marks_eq_zero ht) i
      simp [h0q]
  have ha := congr_fun (hfin'.eq_zero_of_forall_mul_sum_apply_mul_nonpos hx) t.affineNode
  rw [TauCeti.AffineDynkinType.marks_affineNode] at ha; norm_num at ha

/-- Every valid affine Cartan matrix admits a nonzero integer null vector. -/
theorem IsAffineTypeMatrix.exists_ne_zero_mulVec_eq_zero {C : Type*} [Fintype C]
    {M : Matrix C C ℤ} (haff : IsAffineTypeMatrix M) : ∃ v : C → ℤ, v ≠ 0 ∧ M *ᵥ v = 0 := by
  classical
  obtain ⟨t, e, ht, rfl⟩ := haff
  refine ⟨t.marks ∘ e.symm, fun h ↦ ?_, funext fun c ↦ ?_⟩
  · have h1 := congr_fun h (e t.affineNode); simp [TauCeti.AffineDynkinType.marks_affineNode] at h1
  · simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
      Function.comp_apply, Pi.zero_apply]
    rw [Fintype.sum_equiv e.symm _ (fun j ↦ t.cartanMatrix (e.symm c) j * t.marks j)
      (fun _ ↦ rfl)]
    exact congr_fun (TauCeti.AffineDynkinType.cartanMatrix_mulVec_marks_eq_zero ht) (e.symm c)

private def fin10EquivE10 : Fin 10 ≃ ExtRootIdx 8 1 where
  toFun := ![.finite 0, .finite 1, .finite 2, .finite 3, .finite 4, .finite 5,
    .finite 6, .finite 7, .affine, .lorentz 0]
  invFun | .finite a => ⟨a.1, by omega⟩ | .affine => 8 | .lorentz _ => 9
  left_inv i := by fin_cases i <;> rfl
  right_inv x := by
    cases x with | finite a => fin_cases a <;> rfl | affine => rfl | lorentz j => fin_cases j; rfl

private def fin11EquivE11 : Fin 11 ≃ ExtRootIdx 8 2 where
  toFun := ![.finite 0, .finite 1, .finite 2, .finite 3, .finite 4, .finite 5,
    .finite 6, .finite 7, .affine, .lorentz 0, .lorentz 1]
  invFun | .finite a => ⟨a.1, by omega⟩ | .affine => 8 | .lorentz j => ⟨9 + j.1, by omega⟩
  left_inv i := by fin_cases i <;> rfl
  right_inv x := by
    cases x with
    | finite a => fin_cases a <;> rfl | affine => rfl | lorentz j => fin_cases j <;> rfl

private def e10Mat : Matrix (Fin 10) (Fin 10) ℤ :=
  cartanFromEdges [(0, 2), (1, 3), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8), (8, 9)]

private def e11Mat : Matrix (Fin 11) (Fin 11) ℤ :=
  cartanFromEdges [(0, 2), (1, 3), (2, 3), (3, 4), (4, 5), (5, 6), (6, 7), (7, 8), (8, 9), (9, 10)]

private lemma e10CartanInt_eq_e10Mat (i j : Fin 10) :
    e10CartanInt (fin10EquivE10 i) (fin10EquivE10 j) = e10Mat i j :=
  fin_all2_eq (f := fun a b ↦ e10CartanInt (fin10EquivE10 a) (fin10EquivE10 b)) (g := e10Mat)
    (by decide) i j

private lemma e11CartanInt_eq_e11Mat (i j : Fin 11) :
    e11CartanInt (fin11EquivE11 i) (fin11EquivE11 j) = e11Mat i j :=
  fin_all2_eq (f := fun a b ↦ e11CartanInt (fin11EquivE11 a) (fin11EquivE11 b)) (g := e11Mat)
    (by decide) i j

private lemma walk_closed {V : Type*} {G : SimpleGraph V} (P : V → Prop)
    (hP : ∀ u v, P u → G.Adj u v → P v) {u v : V} (w : G.Walk u v) (hu : P u) : P v := by
  induction w with | nil => exact hu | cons hadj _ ih => exact ih (hP _ _ hu hadj)

private lemma diagram_walk_closed {B : Type*} {n : ℕ} (e : Fin n ≃ B)
    {K : Matrix B B ℤ} {M : Matrix (Fin n) (Fin n) ℤ}
    (hKM : ∀ i j, K (e i) (e j) = M i j) (ki : Fin n) (S : Fin n → Bool)
    (hbool : ((List.finRange n).all fun u ↦ (List.finRange n).all fun v ↦
      !S u || (v == ki) || (M u v == 0) || S v) = true)
    {v₀ : {x : B // x ≠ e ki}} (hv₀ : S (e.symm v₀.1) = true)
    (x : (((TauCeti.diagramGraph K).induce {i | i ≠ e ki}).connectedComponentMk v₀).supp) :
    S (e.symm x.1.1) = true := by
  obtain ⟨w⟩ := (SimpleGraph.ConnectedComponent.eq.mp x.2).symm
  refine walk_closed (fun u : {i // i ≠ e ki} ↦ S (e.symm u.1) = true) (fun u v hu huv ↦ ?_) w hv₀
  have ha := (TauCeti.diagramGraph_adj).mp huv
  have hne : e.symm v.1 ≠ ki := fun h ↦ v.2 ((Equiv.symm_apply_eq e).mp h)
  have hnz : M (e.symm u.1) (e.symm v.1) ≠ 0 := by
    rw [← hKM]; simp only [e.apply_symm_apply]; exact ha.2.1
  simpa [hu, hne, hnz] using List.all_eq_true.mp (List.all_eq_true.mp hbool (e.symm u.1)
    (List.mem_finRange _)) (e.symm v.1) (List.mem_finRange _)

private lemma diagram_induce_adj {B : Type*} {n : ℕ} (e : Fin n ≃ B)
    {K : Matrix B B ℤ} {M : Matrix (Fin n) (Fin n) ℤ}
    (hKM : ∀ i j, K (e i) (e j) = M i j) (hdiag : ∀ i, M i i = 2)
    (hsym : ∀ i j, M i j = M j i) {k : B} {a b : Fin n}
    (ha : e a ≠ k) (hb : e b ≠ k) (hab : M a b = -1) :
    ((TauCeti.diagramGraph K).induce {i | i ≠ k}).Adj ⟨e a, ha⟩ ⟨e b, hb⟩ := by
  rw [SimpleGraph.induce_adj, TauCeti.diagramGraph_adj]
  have hne : a ≠ b := fun h ↦ by subst h; have := hdiag a; omega
  refine ⟨e.injective.ne hne, ?_, ?_⟩ <;> rw [hKM] <;> [omega; (rw [hsym]; omega)]

private lemma e10_prefix_reach {B : Type*} {n : ℕ} (e : Fin n ≃ B)
    {K : Matrix B B ℤ} {M : Matrix (Fin n) (Fin n) ℤ}
    (hKM : ∀ i j, K (e i) (e j) = M i j) (hdiag : ∀ i, M i i = 2)
    (hsym : ∀ i j, M i j = M j i) {k : B} (hn : 9 ≤ n)
    (hk : ∀ i : Fin 9, e ⟨i.1, by omega⟩ ≠ k)
    (hedges : ∀ a b : Fin 9, e10Mat (Fin.castAdd 1 a) (Fin.castAdd 1 b) = -1 →
      M ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ = -1) :
    ∀ i : Fin 9, ((TauCeti.diagramGraph K).induce {j | j ≠ k}).Reachable
      ⟨e ⟨8, by omega⟩, hk 8⟩ ⟨e ⟨i.1, by omega⟩, hk i⟩ := by
  have adj : ∀ a b : Fin 9, e10Mat (Fin.castAdd 1 a) (Fin.castAdd 1 b) = -1 →
      ((TauCeti.diagramGraph K).induce {j | j ≠ k}).Reachable
        ⟨e ⟨a.1, by omega⟩, hk a⟩ ⟨e ⟨b.1, by omega⟩, hk b⟩ := fun a b hab ↦
    (diagram_induce_adj e hKM hdiag hsym (hk a) (hk b) (hedges a b hab)).reachable
  have r8 := SimpleGraph.Reachable.refl (G := (TauCeti.diagramGraph K).induce {j | j ≠ k})
    ⟨e ⟨8, by omega⟩, hk 8⟩
  have r7 := r8.trans (adj 8 7 (by decide)); have r6 := r7.trans (adj 7 6 (by decide))
  have r5 := r6.trans (adj 6 5 (by decide)); have r4 := r5.trans (adj 5 4 (by decide))
  have r3 := r4.trans (adj 4 3 (by decide)); have r2 := r3.trans (adj 3 2 (by decide))
  have r1 := r3.trans (adj 3 1 (by decide)); have r0 := r2.trans (adj 2 0 (by decide))
  intro i; fin_cases i <;> [exact r0; exact r1; exact r2; exact r3; exact r4;
    exact r5; exact r6; exact r7; exact r8]

private lemma e10_prefix_E8_cartan :
    Matrix.of (fun a b : Fin TauCeti.AffineDynkinType.E8.nodes ↦
      let perm : Fin 9 → Fin 9 := ![3, 1, 2, 0, 4, 5, 6, 7, 8]
      e10Mat (Fin.castAdd 1 (perm ⟨a.1, a.isLt⟩)) (Fin.castAdd 1 (perm ⟨b.1, b.isLt⟩))) =
      TauCeti.AffineDynkinType.E8.cartanMatrix :=
  affine_cartan_eq_of_adj_nat TauCeti.AffineDynkinType.isGraphical_E8 _
    (fun a b ↦ decide ((min a b, max a b) ∈
      [(0, 1), (0, 2), (2, 3), (0, 4), (4, 5), (5, 6), (6, 7), (7, 8)]))
    (fun i j ↦ by simp [TauCeti.AffineDynkinType.graph_E8_adj])
    (fun i j ↦ fin_all2_eq
      (f := fun a b : Fin 9 ↦ e10Mat (Fin.castAdd 1 (![3, 1, 2, 0, 4, 5, 6, 7, 8] a))
        (Fin.castAdd 1 (![3, 1, 2, 0, 4, 5, 6, 7, 8] b)))
      (g := fun a b : Fin 9 ↦ if a.1 = b.1 then 2 else if decide ((min a.1 b.1, max a.1 b.1) ∈
        [(0, 1), (0, 2), (2, 3), (0, 4), (4, 5), (5, 6), (6, 7), (7, 8)]) then -1 else 0)
      (by decide) ⟨i.1, i.isLt⟩ ⟨j.1, j.isLt⟩)

private lemma isAffineTypeMatrix_E8_of_fin9 {B : Type*} {n : ℕ} (e : Fin n ≃ B)
    {K : Matrix B B ℤ} {k : B} (hn : 9 ≤ n)
    {c : ((TauCeti.diagramGraph K).induce {i | i ≠ k}).ConnectedComponent}
    (hk : ∀ i : Fin 9, e ⟨i.1, by omega⟩ ≠ k)
    (hm : ∀ i : Fin 9, (⟨e ⟨i.1, by omega⟩, hk i⟩ : {j // j ≠ k}) ∈ c.supp)
    (hlt : ∀ x : c.supp, (e.symm x.1.1).1 < 9)
    (hmat : ∀ a b : Fin 9,
      K (e ⟨a.1, by omega⟩) (e ⟨b.1, by omega⟩) =
        e10Mat (Fin.castAdd 1 a) (Fin.castAdd 1 b)) :
    IsAffineTypeMatrix (deletedComponentMatrix K k c) := by
  let perm : Fin 9 → Fin 9 := ![3, 1, 2, 0, 4, 5, 6, 7, 8]
  have hperm : ∀ m : Fin 9, perm (perm m) = m := by decide
  let eqv : Fin TauCeti.AffineDynkinType.E8.nodes ≃ c.supp :=
    { toFun := fun a ↦
        let a' : Fin 9 := ⟨a.1, a.isLt⟩
        ⟨⟨e ⟨(perm a').1, by have := (perm a').isLt; omega⟩, hk (perm a')⟩, hm (perm a')⟩
      invFun := fun x ↦ perm ⟨(e.symm x.1.1).1, hlt x⟩
      left_inv := fun a ↦ by
        simp only [Equiv.symm_apply_apply]; exact Fin.ext (congrArg Fin.val (hperm ⟨a.1, a.isLt⟩))
      right_inv := fun x ↦ by
        apply Subtype.ext; apply Subtype.ext; dsimp only
        conv_rhs => rw [← e.apply_symm_apply x.1.1]
        congr 1; apply Fin.ext
        exact (congrArg Fin.val (hperm ⟨(e.symm x.1.1).1, hlt x⟩)).trans rfl }
  refine ⟨TauCeti.AffineDynkinType.E8, eqv, TauCeti.AffineDynkinType.valid_E8, ?_⟩
  rw [eq_reindex_iff]; intro a b
  have h1 := congrFun (congrFun e10_prefix_E8_cartan a) b
  change K (e ⟨(perm ⟨a.1, a.isLt⟩).1, _⟩) (e ⟨(perm ⟨b.1, b.isLt⟩).1, _⟩) = _
  rw [hmat]; exact h1

private def validPart {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (ki : Fin 10)
    (S : Fin 10 → Bool) (f : Fin 10 → Fin n) : Bool :=
  (List.finRange 10).all fun u ↦ (List.finRange 10).all fun v ↦
    (!S u || v == ki || e10Mat u v == 0 || S v) &&
    (!S u || !S v || (!(f u == f v) || u == v) && (e10Mat u v == A (f u) (f v)))

private lemma isFiniteType_of_validPart {n : ℕ} {ki : Fin 10}
    (A : Matrix (Fin n) (Fin n) ℤ) (hA : TauCeti.IsFiniteType A)
    (S : Fin 10 → Bool) (f : Fin 10 → Fin n) (hval : validPart A ki S f = true)
    (v₀ : {x : ExtRootIdx 8 1 // x ≠ fin10EquivE10 ki})
    (hv₀ : S (fin10EquivE10.symm v₀.1) = true) :
    TauCeti.IsFiniteType (deletedComponentMatrix e10CartanInt (fin10EquivE10 ki)
      (((TauCeti.diagramGraph e10CartanInt).induce
        {i | i ≠ fin10EquivE10 ki}).connectedComponentMk v₀)) := by
  have hall : ∀ u v : Fin 10, (!S u || v == ki || e10Mat u v == 0 || S v) = true ∧
      (!S u || !S v || (!(f u == f v) || u == v) && (e10Mat u v == A (f u) (f v))) = true := by
    intro u v; simpa [Bool.and_eq_true] using List.all_eq_true.mp
      (List.all_eq_true.mp hval u (List.mem_finRange u)) v (List.mem_finRange v)
  let k := fin10EquivE10 ki; let G := (TauCeti.diagramGraph e10CartanInt).induce {i | i ≠ k}
  have hmem : ∀ x : (G.connectedComponentMk v₀).supp, S (fin10EquivE10.symm x.1.1) = true :=
    diagram_walk_closed fin10EquivE10 e10CartanInt_eq_e10Mat ki S
      (List.all_eq_true.mpr fun u _ ↦ List.all_eq_true.mpr fun v _ ↦ (hall u v).1) hv₀
  have hpair : ∀ x y : (G.connectedComponentMk v₀).supp,
      (f (fin10EquivE10.symm x.1.1) = f (fin10EquivE10.symm y.1.1) →
        fin10EquivE10.symm x.1.1 = fin10EquivE10.symm y.1.1) ∧
      e10Mat (fin10EquivE10.symm x.1.1) (fin10EquivE10.symm y.1.1) =
        A (f (fin10EquivE10.symm x.1.1)) (f (fin10EquivE10.symm y.1.1)) := fun x y ↦ by
    have h2 := (hall (fin10EquivE10.symm x.1.1) (fin10EquivE10.symm y.1.1)).2
    simp only [hmem x, hmem y, Bool.not_true, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true,
      Bool.not_eq_true', beq_eq_false_iff_ne, beq_iff_eq] at h2
    exact ⟨fun hxy ↦ h2.1.resolve_left (not_not.mpr hxy), h2.2⟩
  let g : (G.connectedComponentMk v₀).supp → Fin n := fun x ↦ f (fin10EquivE10.symm x.1.1)
  have hsub : deletedComponentMatrix e10CartanInt k (G.connectedComponentMk v₀) =
      A.submatrix g g := by
    ext x y; simp only [deletedComponentMatrix, Matrix.submatrix_apply, g]
    conv_lhs => rw [← fin10EquivE10.apply_symm_apply x.1.1,
      ← fin10EquivE10.apply_symm_apply y.1.1, e10CartanInt_eq_e10Mat]
    exact (hpair x y).2
  rw [hsub]; exact hA.submatrix fun x y hxy ↦
    Subtype.ext (Subtype.ext (fin10EquivE10.symm.injective ((hpair x y).1 hxy)))

private lemma e10_deletion_lorentz_zero :
    IsFiniteOrAtMostOneAffineDeletion e10CartanInt (.lorentz 0) := by
  let k : ExtRootIdx 8 1 := .lorentz 0
  let G := (TauCeti.diagramGraph e10CartanInt).induce {i | i ≠ k}
  have hk : ∀ i : Fin 9, fin10EquivE10 ⟨i.1, by omega⟩ ≠ k := fun i h ↦ by
    have h' := congrArg (fun x ↦ (fin10EquivE10.symm x).1) h
    rw [Equiv.symm_apply_apply] at h'
    have h9 : (fin10EquivE10.symm k).1 = 9 := rfl
    rw [h9] at h'; have := i.isLt; dsimp at h'; omega
  have hreach := e10_prefix_reach fin10EquivE10 e10CartanInt_eq_e10Mat
    (cartanFromEdges_diag _) (cartanFromEdges_symm _) (by omega) hk (fun _ _ h ↦ h)
  have hpre : G.Preconnected := fun u v ↦ by
    obtain ⟨ui, hu⟩ := fin10EquivE10.surjective u.1
    obtain ⟨vi, hv⟩ := fin10EquivE10.surjective v.1
    have hui : ui.1 < 9 := by
      have : ui ≠ 9 := fun h ↦ u.2 (by rw [← hu, h]; rfl); have := ui.isLt; omega
    have hvi : vi.1 < 9 := by
      have : vi ≠ 9 := fun h ↦ v.2 (by rw [← hv, h]; rfl); have := vi.isLt; omega
    rw [show u = ⟨fin10EquivE10 ⟨ui.1, by omega⟩, hk ⟨ui.1, hui⟩⟩ from Subtype.ext hu.symm,
      show v = ⟨fin10EquivE10 ⟨vi.1, by omega⟩, hk ⟨vi.1, hvi⟩⟩ from Subtype.ext hv.symm]
    exact (hreach ⟨ui.1, hui⟩).symm.trans (hreach ⟨vi.1, hvi⟩)
  refine ⟨fun c ↦ Or.inr ?_, fun c₁ c₂ _ _ ↦ hpre.subsingleton_connectedComponent.elim c₁ c₂⟩
  exact isAffineTypeMatrix_E8_of_fin9 fin10EquivE10 (by omega) hk
    (fun _ ↦ by rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
                exact hpre.subsingleton_connectedComponent.elim _ _)
    (fun x ↦ by have hne : fin10EquivE10.symm x.1.1 ≠ 9 := fun h ↦
                  x.1.2 ((Equiv.symm_apply_eq fin10EquivE10).mp h)
                have := (fin10EquivE10.symm x.1.1).isLt; omega)
    (fun a b ↦ e10CartanInt_eq_e10Mat _ _)

private lemma e10_two_part {n₁ n₂ : ℕ} (ki : Fin 10)
    (A₁ : Matrix (Fin n₁) (Fin n₁) ℤ) (hA₁ : TauCeti.IsFiniteType A₁)
    (S₁ : Fin 10 → Bool) (f₁ : Fin 10 → Fin n₁) (hv₁ : validPart A₁ ki S₁ f₁ = true)
    (A₂ : Matrix (Fin n₂) (Fin n₂) ℤ) (hA₂ : TauCeti.IsFiniteType A₂)
    (S₂ : Fin 10 → Bool) (f₂ : Fin 10 → Fin n₂) (hv₂ : validPart A₂ ki S₂ f₂ = true)
    (hcov : ((List.finRange 10).all fun i ↦ (i == ki) || S₁ i || S₂ i) = true)
    (v₀ : {x : ExtRootIdx 8 1 // x ≠ fin10EquivE10 ki})
    (hvi_ne : fin10EquivE10.symm v₀.1 ≠ ki) :
    TauCeti.IsFiniteType (deletedComponentMatrix e10CartanInt (fin10EquivE10 ki)
      (((TauCeti.diagramGraph e10CartanInt).induce
        {i | i ≠ fin10EquivE10 ki}).connectedComponentMk v₀)) := by
  by_cases h1 : S₁ (fin10EquivE10.symm v₀.1) = true
  · exact isFiniteType_of_validPart A₁ hA₁ S₁ f₁ hv₁ v₀ h1
  · have hc := List.all_eq_true.mp hcov (fin10EquivE10.symm v₀.1) (List.mem_finRange _)
    exact isFiniteType_of_validPart A₂ hA₂ S₂ f₂ hv₂ v₀ (by simpa [hvi_ne, h1] using hc)

private lemma e10_deletion_finite_case (ki : Fin 10) (hki : ki ≠ 9) :
    IsFiniteOrAtMostOneAffineDeletion e10CartanInt (fin10EquivE10 ki) := by
  let k := fin10EquivE10 ki; let G := (TauCeti.diagramGraph e10CartanInt).induce {i | i ≠ k}
  suffices hfin : ∀ c : G.ConnectedComponent,
      TauCeti.IsFiniteType (deletedComponentMatrix e10CartanInt k c) from
    ⟨fun c ↦ Or.inl (hfin c), fun c₁ _ h₁ _ ↦ absurd (hfin c₁) (h₁.not_isFiniteType _)⟩
  intro c; obtain ⟨v₀, rfl⟩ := Quot.mk_surjective c
  have hvi : fin10EquivE10.symm v₀.1 ≠ ki := fun h ↦
    v₀.2 ((Equiv.symm_apply_eq fin10EquivE10).mp h)
  have e8 := TauCeti.DynkinType.cartanMatrix_E8 ▸ TauCeti.DynkinType.isFiniteType_cartanMatrix_E8
  let fA := TauCeti.isFiniteType_cartanMatrix_A
  fin_cases ki
  · exact isFiniteType_of_validPart _ (TauCeti.isFiniteType_cartanMatrix_D 9)
      (· != 0) ![0, 7, 8, 6, 5, 4, 3, 2, 1, 0] (by decide) v₀ (by simpa [bne_iff_ne])
  · exact isFiniteType_of_validPart _ (fA 9) (· != 1) ![0, 0, 1, 2, 3, 4, 5, 6, 7, 8]
      (by decide) v₀ (by simpa [bne_iff_ne])
  · exact e10_two_part 2 _ (fA 1) (· == 0) (fun _ ↦ 0) (by decide) _ (fA 8)
      (fun i ↦ i != 0 && i != 2) ![0, 0, 0, 1, 2, 3, 4, 5, 6, 7] (by decide) (by decide) v₀ hvi
  · by_cases hv1 : fin10EquivE10.symm v₀.1 = 1
    · exact isFiniteType_of_validPart _ (fA 1) (· == 1) (fun _ ↦ 0) (by decide) v₀
        (by simpa [beq_iff_eq])
    · by_cases hv02 : fin10EquivE10.symm v₀.1 = 0 ∨ fin10EquivE10.symm v₀.1 = 2
      · exact isFiniteType_of_validPart _ (fA 2) (fun i ↦ i == 0 || i == 2)
          ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0] (by decide) v₀ (by simpa [beq_iff_eq] using hv02)
      · exact isFiniteType_of_validPart _ (fA 6) (fun i ↦ decide (4 ≤ i.1))
          ![0, 0, 0, 0, 0, 1, 2, 3, 4, 5] (by decide) v₀ (by
            revert hv1 hv02 hvi; generalize fin10EquivE10.symm v₀.1 = vi; fin_cases vi <;> decide)
  · exact e10_two_part 4 _ (fA 4) (fun i ↦ decide (i.1 < 4)) ![0, 3, 1, 2, 0, 0, 0, 0, 0, 0]
      (by decide) _ (fA 5) (fun i ↦ decide (5 ≤ i.1)) ![0, 0, 0, 0, 0, 0, 1, 2, 3, 4] (by decide)
      (by decide) v₀ hvi
  · exact e10_two_part 5 _ (TauCeti.isFiniteType_cartanMatrix_D 5) (fun i ↦ decide (i.1 < 5))
      ![0, 3, 1, 2, 4, 0, 0, 0, 0, 0] (by decide) _ (fA 4) (fun i ↦ decide (6 ≤ i.1))
      ![0, 0, 0, 0, 0, 0, 0, 1, 2, 3] (by decide) (by decide) v₀ hvi
  · exact e10_two_part 6 _ e8 (fun i ↦ decide (i.1 < 6)) ![0, 1, 2, 3, 4, 5, 0, 0, 0, 0]
      (by decide) _ (fA 3) (fun i ↦ decide (7 ≤ i.1)) ![0, 0, 0, 0, 0, 0, 0, 0, 1, 2] (by decide)
      (by decide) v₀ hvi
  · exact e10_two_part 7 _ e8 (fun i ↦ decide (i.1 < 7)) ![0, 1, 2, 3, 4, 5, 6, 0, 0, 0]
      (by decide) _ (fA 2) (fun i ↦ decide (8 ≤ i.1)) ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1] (by decide)
      (by decide) v₀ hvi
  · exact e10_two_part 8 _ e8 (fun i ↦ decide (i.1 < 8)) ![0, 1, 2, 3, 4, 5, 6, 7, 0, 0]
      (by decide) _ (fA 1) (· == 9) (fun _ ↦ 0) (by decide) (by decide) v₀ hvi
  · exact absurd rfl hki

/-- `E₁₀ = E₈⁽¹⁾` is a hyperbolic Kac--Moody diagram. -/
theorem isHyperbolicDiagram_e10 : IsHyperbolicDiagram e10CartanInt := fun k ↦ by
  obtain ⟨ki, rfl⟩ := fin10EquivE10.surjective k
  by_cases hki : ki = 9
  · subst hki; exact e10_deletion_lorentz_zero
  · exact e10_deletion_finite_case ki hki

/-- `E₁₀ = E₈⁽¹⁾` is a Lorentzian Kac--Moody diagram. -/
theorem isLorentzianDiagram_e10 : IsLorentzianDiagram e10CartanInt :=
  ⟨.affine, isHyperbolicDiagram_e10 .affine⟩

private lemma e11_prefix_eq (a b : Fin 9)
    (hab : e10Mat (Fin.castAdd 1 a) (Fin.castAdd 1 b) = -1) :
    e11Mat ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ = -1 := by
  have h : ((List.finRange 9).all fun x ↦ (List.finRange 9).all fun y ↦
      (e10Mat (Fin.castAdd 1 x) (Fin.castAdd 1 y) != -1) ||
      (e11Mat (Fin.castAdd 2 x) (Fin.castAdd 2 y) == -1)) = true := by decide
  change e11Mat (Fin.castAdd 2 a) (Fin.castAdd 2 b) = -1
  simpa [hab] using List.all_eq_true.mp (List.all_eq_true.mp h a (List.mem_finRange a)) b
    (List.mem_finRange b)

/-- `E₁₁ = E₈⁽²⁾` is a Lorentzian Kac--Moody diagram (deleting `α_{-1}`). -/
theorem isLorentzianDiagram_e11 : IsLorentzianDiagram e11CartanInt := by
  let k : ExtRootIdx 8 2 := .lorentz 0; refine ⟨k, ?_⟩
  let G := (TauCeti.diagramGraph e11CartanInt).induce {i | i ≠ k}
  have hk_ne : ∀ i : Fin 11, i.1 ≠ 9 → fin11EquivE11 i ≠ k := fun i hi h ↦ by
    have h' := congrArg (fun x ↦ (fin11EquivE11.symm x).1) h
    rw [Equiv.symm_apply_apply] at h'
    have h9 : (fin11EquivE11.symm k).1 = 9 := rfl; rw [h9] at h'; exact hi h'
  have hk9 : ∀ i : Fin 9, fin11EquivE11 ⟨i.1, by omega⟩ ≠ k := fun i ↦
    hk_ne _ (by have := i.isLt; dsimp; omega)
  let c10 := G.connectedComponentMk ⟨fin11EquivE11 10, hk_ne 10 (by decide)⟩
  let cE8 := G.connectedComponentMk ⟨fin11EquivE11 8, hk_ne 8 (by decide)⟩
  have hc10_fin : TauCeti.IsFiniteType (deletedComponentMatrix e11CartanInt k c10) := by
    have hmem : ∀ x : c10.supp, fin11EquivE11.symm x.1.1 = 10 := fun x ↦
      beq_iff_eq.mp (diagram_walk_closed fin11EquivE11 e11CartanInt_eq_e11Mat 9 (· == 10)
        (by decide) (by simp [fin11EquivE11]) x)
    have hsub : deletedComponentMatrix e11CartanInt k c10 =
        (CartanMatrix.A 1).submatrix (fun _ ↦ (0 : Fin 1)) (fun _ ↦ 0) := by
      ext x y; simp only [deletedComponentMatrix, Matrix.submatrix_apply]
      rw [← fin11EquivE11.apply_symm_apply x.1.1, ← fin11EquivE11.apply_symm_apply y.1.1,
        e11CartanInt_eq_e11Mat, hmem x, hmem y]; decide
    rw [hsub]; exact (TauCeti.isFiniteType_cartanMatrix_A 1).submatrix fun x y _ ↦
      Subtype.ext (Subtype.ext (fin11EquivE11.symm.injective ((hmem x).trans (hmem y).symm)))
  have hcE8_reach := e10_prefix_reach fin11EquivE11 e11CartanInt_eq_e11Mat
    (cartanFromEdges_diag _) (cartanFromEdges_symm _) (by omega) hk9 e11_prefix_eq
  have hcE8_mem : ∀ x : cE8.supp, (fin11EquivE11.symm x.1.1).1 < 9 := fun x ↦
    of_decide_eq_true (diagram_walk_closed fin11EquivE11 e11CartanInt_eq_e11Mat 9
      (fun u ↦ decide (u.1 < 9)) (by decide) (by simp [fin11EquivE11]) x)
  have hcE8_aff : IsAffineTypeMatrix (deletedComponentMatrix e11CartanInt k cE8) :=
    isAffineTypeMatrix_E8_of_fin9 fin11EquivE11 (by omega) hk9
      (fun i ↦ by rw [SimpleGraph.ConnectedComponent.mem_supp_iff,
        SimpleGraph.ConnectedComponent.eq]; exact (hcE8_reach i).symm) hcE8_mem
      (fun a b ↦ by rw [e11CartanInt_eq_e11Mat]
                    exact fin_all2_eq (f := fun x y : Fin 9 ↦ e11Mat (Fin.castAdd 2 x)
                      (Fin.castAdd 2 y)) (g := fun x y : Fin 9 ↦ e10Mat (Fin.castAdd 1 x)
                      (Fin.castAdd 1 y)) (by decide) a b)
  have hcomp : ∀ c : G.ConnectedComponent, c = c10 ∨ c = cE8 := fun c ↦ by
    obtain ⟨v, rfl⟩ := Quot.mk_surjective c; obtain ⟨vi, hvi⟩ := fin11EquivE11.surjective v.1
    have hne : vi.1 ≠ 9 := fun h ↦ v.2 (by rw [← hvi, (Fin.ext h : vi = 9)]; rfl)
    by_cases h10 : vi = 10
    · exact Or.inl (congrArg _ (Subtype.ext (hvi.symm.trans (congrArg fin11EquivE11 h10))))
    · have hlt : vi.1 < 9 := by have := vi.isLt; have := Fin.val_ne_of_ne h10; omega
      have hv_eq : v = ⟨fin11EquivE11 ⟨vi.1, by omega⟩, hk9 ⟨vi.1, hlt⟩⟩ :=
        Subtype.ext (by simpa [Fin.eta] using hvi.symm)
      exact Or.inr (by rw [hv_eq]; exact (SimpleGraph.ConnectedComponent.eq.mpr
        (hcE8_reach ⟨vi.1, hlt⟩)).symm)
  refine ⟨fun c ↦ ?_, fun c₁ c₂ h₁ h₂ ↦ ?_⟩
  · rcases hcomp c with rfl | rfl <;> [exact Or.inl hc10_fin; exact Or.inr hcE8_aff]
  · rcases hcomp c₁ with rfl | rfl <;> rcases hcomp c₂ with rfl | rfl <;>
      first | rfl | exact absurd hc10_fin (h₁.not_isFiniteType _) |
        exact absurd hc10_fin (h₂.not_isFiniteType _)

private def e10InvMat : Matrix (Fin 10) (Fin 10) ℤ :=
  !![-4, -7, -9, -14, -12, -10, -8, -6, -4, -2; -7, -10, -14, -21, -18, -15, -12, -9, -6, -3;
     -9, -14, -18, -28, -24, -20, -16, -12, -8, -4;
     -14, -21, -28, -42, -36, -30, -24, -18, -12, -6;
     -12, -18, -24, -36, -30, -25, -20, -15, -10, -5;
     -10, -15, -20, -30, -25, -20, -16, -12, -8, -4;
     -8, -12, -16, -24, -20, -16, -12, -9, -6, -3; -6, -9, -12, -18, -15, -12, -9, -6, -4, -2;
     -4, -6, -8, -12, -10, -8, -6, -4, -2, -1; -2, -3, -4, -6, -5, -4, -3, -2, -1, 0]

/-- Deleting `α_{-2}` from `E₁₁` leaves `E₁₀`, which is neither finite nor affine. -/
theorem not_isHyperbolicDiagram_e11 : ¬ IsHyperbolicDiagram e11CartanInt := by
  intro hhyp; let k : ExtRootIdx 8 2 := .lorentz 1; have hdel := hhyp k
  let G := (TauCeti.diagramGraph e11CartanInt).induce {i | i ≠ k}
  have hk_ne : ∀ i : Fin 10, fin11EquivE11 ⟨i.1, by omega⟩ ≠ k := fun i h ↦ by
    have h' := congrArg (fun x ↦ (fin11EquivE11.symm x).1) h
    rw [Equiv.symm_apply_apply] at h'
    have h10 : (fin11EquivE11.symm k).1 = 10 := rfl
    rw [h10] at h'; have := i.isLt; dsimp at h'; omega
  have hk9 : ∀ i : Fin 9, fin11EquivE11 ⟨i.1, by omega⟩ ≠ k := fun i ↦ hk_ne ⟨i.1, by omega⟩
  have hreach9 := e10_prefix_reach fin11EquivE11 e11CartanInt_eq_e11Mat
    (cartanFromEdges_diag _) (cartanFromEdges_symm _) (by omega) hk9 e11_prefix_eq
  have hreach : ∀ u : {i // i ≠ k}, G.Reachable ⟨fin11EquivE11 8, hk_ne 8⟩ u := fun ⟨u, hu⟩ ↦ by
    obtain ⟨ui, rfl⟩ := fin11EquivE11.surjective u
    have hlt10 : ui.1 < 10 := by
      have : ui ≠ 10 := fun h ↦ hu (by rw [h]; rfl); have := ui.isLt; omega
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt10) with hlt9 | h9
    · rw [show (⟨fin11EquivE11 ui, hu⟩ : {i // i ≠ k}) =
          ⟨fin11EquivE11 ⟨ui.1, by omega⟩, hk9 ⟨ui.1, hlt9⟩⟩ from
        Subtype.ext (congrArg fin11EquivE11 (Fin.ext rfl))]
      exact hreach9 ⟨ui.1, hlt9⟩
    · rw [show (⟨fin11EquivE11 ui, hu⟩ : {i // i ≠ k}) = ⟨fin11EquivE11 9, hk_ne 9⟩ from
        Subtype.ext (congrArg fin11EquivE11 (Fin.ext h9))]
      exact (diagram_induce_adj fin11EquivE11 e11CartanInt_eq_e11Mat (cartanFromEdges_diag _)
        (cartanFromEdges_symm _) (hk_ne 8) (hk_ne 9) (by decide)).reachable
  let c := G.connectedComponentMk ⟨fin11EquivE11 8, hk_ne 8⟩
  have hc_mem : ∀ i : Fin 10, (⟨fin11EquivE11 ⟨i.1, by omega⟩, hk_ne i⟩ : {j // j ≠ k}) ∈
      c.supp := fun i ↦ by
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq]
    exact (hreach _).symm
  let e : Fin 10 ≃ c.supp :=
    { toFun := fun i ↦ ⟨⟨fin11EquivE11 ⟨i.1, by omega⟩, hk_ne i⟩, hc_mem i⟩
      invFun := fun x ↦ ⟨(fin11EquivE11.symm x.1.1).1, by
        have hne : fin11EquivE11.symm x.1.1 ≠ 10 := fun h ↦
          x.1.2 (((Equiv.symm_apply_eq fin11EquivE11).mp h).trans rfl)
        have := (fin11EquivE11.symm x.1.1).isLt; omega⟩
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun x ↦ by
        apply Subtype.ext; apply Subtype.ext; dsimp only
        conv_rhs => rw [← fin11EquivE11.apply_symm_apply x.1.1] }
  have hm : e10Mat = (deletedComponentMatrix e11CartanInt k c).submatrix e e := by
    ext a b; simp only [deletedComponentMatrix, Matrix.submatrix_apply, e]
    change e10Mat a b =
      e11CartanInt (fin11EquivE11 ⟨a.1, by omega⟩) (fin11EquivE11 ⟨b.1, by omega⟩)
    rw [e11CartanInt_eq_e11Mat]
    exact (fin_all2_eq (f := fun x y : Fin 10 ↦ e11Mat ⟨x.1, by omega⟩ ⟨y.1, by omega⟩)
      (g := e10Mat) (by decide) a b).symm
  rcases hdel.1 c with hfin | haff
  · have hfin10 : TauCeti.IsFiniteType e10Mat := hm ▸ hfin.submatrix e.injective
    let x : Fin 10 → ℤ := ![2, 3, 4, 6, 5, 4, 3, 2, 1, 0]
    have hbool : ((List.finRange 10).all fun i ↦
        x i * (∑ j : Fin 10, e10Mat i j * x j) == 0) = true := by decide
    have hz := congr_fun (hfin10.eq_zero_of_forall_mul_sum_apply_mul_nonpos
      (x := fun i ↦ (x i : ℚ)) fun i ↦ le_of_eq (by
        exact_mod_cast beq_iff_eq.mp (List.all_eq_true.mp hbool i (List.mem_finRange i)))) 8
    simp [x] at hz
  · have hre : deletedComponentMatrix e11CartanInt k c = e10Mat.reindex e e := by
      rw [hm]; ext p q; simp
    have haff10 : IsAffineTypeMatrix e10Mat := by
      obtain ⟨t, f, ht, hf⟩ := haff; refine ⟨t, f.trans e.symm, ht, ?_⟩
      rw [eq_reindex_iff]; intro a b
      have heq := congrFun (congrFun (hf.symm.trans hre) (f a)) (f b); simpa using heq.symm
    obtain ⟨v, hv_ne, hv0⟩ := haff10.exists_ne_zero_mulVec_eq_zero
    have hinv : e10InvMat * e10Mat = 1 := by decide
    exact hv_ne <| calc
      v = (1 : Matrix (Fin 10) (Fin 10) ℤ) *ᵥ v := (Matrix.one_mulVec v).symm
      _ = (e10InvMat * e10Mat) *ᵥ v := by rw [hinv]
      _ = e10InvMat *ᵥ (e10Mat *ᵥ v) := (Matrix.mulVec_mulVec v e10InvMat e10Mat).symm
      _ = 0 := by rw [hv0, Matrix.mulVec_zero]

/-! ### 3. Principal `SO(3)` and `SO(1,2)` Subalgebras, Erratum 2, and `ρ² < 0` Necessity -/

/-- Principal `SO(3)` subalgebra brackets and `IsSl2Triple` for any generalized Cartan matrix
admitting a positive `D`-vector `D ᵥ* K = 1`. -/
theorem so3_principal_of_generalizedCartan {B : Type*} [Fintype B] [DecidableEq B] [Nonempty B]
    (K : Matrix B B ℤ) (hdiag : ∀ i, K i i = 2) (hoff : ∀ i j, i ≠ j → K i j ≤ 0)
    (hzero : ∀ i j, K i j = 0 → K j i = 0)
    {D : B → ℝ} (hD : D ᵥ* (K.map (Int.cast : ℤ → ℝ)) = 1) (hDpos : ∀ i, 0 < D i) :
    let H := TauCeti.serreH ℝ K; let E := TauCeti.serreE ℝ K
    let F := TauCeti.serreF ℝ K; let p := fun i ↦ √(D i)
    (⁅LieAlgebra.principalPos p E, LieAlgebra.principalNeg p F⁆ = LieAlgebra.principalH D H ∧
      ⁅LieAlgebra.principalH D H, LieAlgebra.principalPos p E⁆ = LieAlgebra.principalPos p E ∧
      ⁅LieAlgebra.principalH D H, LieAlgebra.principalNeg p F⁆ = -LieAlgebra.principalNeg p F) ∧
      IsSl2Triple ((2 : ℝ) • LieAlgebra.principalH D H)
        (√2 • LieAlgebra.principalPos p E) (√2 • LieAlgebra.principalNeg p F) :=
  have hs := TauCeti.isSerreSystem_serre ℝ K
  have hLi := LieAlgebra.linearIndependent_serreH_of_isGeneralizedCartan hdiag hoff hzero
  ⟨LieAlgebra.principal_brackets_real hs hD (fun i ↦ (hDpos i).le),
    LieAlgebra.isSl2Triple_principal_of_linearIndependent hs hLi hD hDpos⟩

/-- Principal `SO(1,2)` subalgebra brackets and `IsSl2Triple` for any generalized Cartan matrix
admitting a negative `D`-vector `D ᵥ* K = 1`. -/
theorem so12_principal_of_generalizedCartan {B : Type*} [Fintype B] [DecidableEq B] [Nonempty B]
    (K : Matrix B B ℤ) (hdiag : ∀ i, K i i = 2) (hoff : ∀ i j, i ≠ j → K i j ≤ 0)
    (hzero : ∀ i j, K i j = 0 → K j i = 0)
    {D : B → ℝ} (hD : D ᵥ* (K.map (Int.cast : ℤ → ℝ)) = 1) (hDneg : ∀ i, D i < 0) :
    let H := TauCeti.serreH ℝ K; let E := TauCeti.serreE ℝ K
    let F := TauCeti.serreF ℝ K; let p := fun i ↦ √(-D i)
    (⁅LieAlgebra.principalPos p E, LieAlgebra.principalNeg p F⁆ = -LieAlgebra.principalH D H ∧
      ⁅LieAlgebra.principalH D H, LieAlgebra.principalPos p E⁆ = LieAlgebra.principalPos p E ∧
      ⁅LieAlgebra.principalH D H, LieAlgebra.principalNeg p F⁆ = -LieAlgebra.principalNeg p F) ∧
      IsSl2Triple ((2 : ℝ) • LieAlgebra.principalH D H)
        (√2 • LieAlgebra.principalPos p E) (-(√2) • LieAlgebra.principalNeg p F) :=
  have hs := TauCeti.isSerreSystem_serre ℝ K
  have hLi := LieAlgebra.linearIndependent_serreH_of_isGeneralizedCartan hdiag hoff hzero
  ⟨LieAlgebra.lorentzianPrincipal_brackets hs hD
      (fun i ↦ Real.mul_self_sqrt (neg_pos.mpr (hDneg i)).le),
    LieAlgebra.isSl2Triple_of_lorentzianPrincipal_of_linearIndependent hs hLi hD hDneg⟩

/-- **Erratum 2**: In Eqs. (187)--(194), literal `Ĵ₃ := -∑ D̂ᵢ Hᵢ`, `Ĵ₊ := ∑ pᵢ Eᵢ`,
`Ĵ₋ := ∑ qᵢ Fᵢ` with `pᵢ qᵢ = -D̂ᵢ` satisfy `[Ĵ₊, Ĵ₋] = +Ĵ₃`, `[Ĵ₃, Ĵ₊] = -Ĵ₊`, and
`[Ĵ₃, Ĵ₋] = +Ĵ₋`, contradicting all three claimed bracket signs in `ToLieAlgebra ℝ HA₁⁽¹⁾`. -/
theorem erratum_eq194_sign_mismatch :
    let D : Fin 3 → ℝ := ![(-9 : ℝ) / 2, -5, -2]; let p : Fin 3 → ℝ := fun i ↦ √(-D i)
    let H := TauCeti.serreH ℝ Matrix.lorentzianHyperbolicA1
    let E := TauCeti.serreE ℝ Matrix.lorentzianHyperbolicA1
    let F := TauCeti.serreF ℝ Matrix.lorentzianHyperbolicA1
    let Jhat3 := -LieAlgebra.principalH D H; let JhatPos := LieAlgebra.principalPos p E
    let JhatNeg := LieAlgebra.principalNeg p F
    (⁅JhatPos, JhatNeg⁆ = Jhat3 ∧ ⁅Jhat3, JhatPos⁆ = -JhatPos ∧ ⁅Jhat3, JhatNeg⁆ = JhatNeg) ∧
      (⁅JhatPos, JhatNeg⁆ ≠ -Jhat3 ∧ ⁅Jhat3, JhatPos⁆ ≠ JhatPos ∧
        ⁅Jhat3, JhatNeg⁆ ≠ -JhatNeg) := by
  dsimp only
  have hLi : LinearIndependent ℝ (TauCeti.serreH ℝ Matrix.lorentzianHyperbolicA1) :=
    LieAlgebra.linearIndependent_serreH_of_isGeneralizedCartan
      (fun i ↦ by fin_cases i <;> simp)
      (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all)
      (fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all)
  have hbr := LieAlgebra.lorentzianPrincipal_brackets_neg
    (TauCeti.isSerreSystem_serre ℝ Matrix.lorentzianHyperbolicA1)
    Matrix.lorentzianHyperbolicA1_vecMul (p := fun i ↦ √(-(![(-9 : ℝ) / 2, -5, -2] i)))
    (q := fun i ↦ √(-(![(-9 : ℝ) / 2, -5, -2] i)))
    fun i ↦ Real.mul_self_sqrt <| by fin_cases i <;> norm_num
  dsimp only at hbr
  have hJ3 : -LieAlgebra.principalH (![(-9 : ℝ) / 2, -5, -2] : Fin 3 → ℝ)
      (TauCeti.serreH ℝ Matrix.lorentzianHyperbolicA1) ≠ 0 := fun h ↦ by
    have hz := neg_eq_zero.mp h; rw [LieAlgebra.principalH_def] at hz
    have h0 := (Fintype.linearIndependent_iff.mp hLi) _ hz 0; norm_num at h0
  have hJp : LieAlgebra.principalPos (fun i ↦ √(-(![(-9 : ℝ) / 2, -5, -2] i)))
      (TauCeti.serreE ℝ Matrix.lorentzianHyperbolicA1) ≠ 0 := fun h ↦
    hJ3 (by have h1 := hbr.1; rw [h, zero_lie] at h1; exact h1.symm)
  have hJm : LieAlgebra.principalNeg (fun i ↦ √(-(![(-9 : ℝ) / 2, -5, -2] i)))
      (TauCeti.serreF ℝ Matrix.lorentzianHyperbolicA1) ≠ 0 := fun h ↦
    hJ3 (by have h1 := hbr.1; rw [h, lie_zero] at h1; exact h1.symm)
  have ne_neg : ∀ {x : Matrix.ToLieAlgebra ℝ Matrix.lorentzianHyperbolicA1}, x ≠ 0 → x ≠ -x :=
    fun {x} hx heq ↦ hx ((smul_eq_zero.mp (show (2 : ℝ) • x = 0 by
      rw [two_smul]; nth_rw 2 [heq]; simp)).resolve_left (by norm_num))
  refine ⟨hbr, ?_, ?_, ?_⟩
  · rw [hbr.1]; exact ne_neg hJ3
  · rw [hbr.2.1]; exact (ne_neg hJp).symm
  · rw [hbr.2.2]; exact ne_neg hJm

/-- Repaired Lorentzian principal brackets in `ToLieAlgebra ℝ HA₁⁽¹⁾`, with `IsSl2Triple`. -/
theorem lorentzianHyperbolicA1_repaired :
    let D : Fin 3 → ℝ := ![(-9 : ℝ) / 2, -5, -2]; let p : Fin 3 → ℝ := fun i ↦ √(-D i)
    let H := TauCeti.serreH ℝ Matrix.lorentzianHyperbolicA1
    let E := TauCeti.serreE ℝ Matrix.lorentzianHyperbolicA1
    let F := TauCeti.serreF ℝ Matrix.lorentzianHyperbolicA1
    (⁅LieAlgebra.principalPos p E, LieAlgebra.principalNeg p F⁆ = -LieAlgebra.principalH D H ∧
      ⁅LieAlgebra.principalH D H, LieAlgebra.principalPos p E⁆ = LieAlgebra.principalPos p E ∧
      ⁅LieAlgebra.principalH D H, LieAlgebra.principalNeg p F⁆ = -LieAlgebra.principalNeg p F) ∧
      IsSl2Triple ((2 : ℝ) • LieAlgebra.principalH D H)
        (√2 • LieAlgebra.principalPos p E) (-(√2) • LieAlgebra.principalNeg p F) :=
  ⟨LieAlgebra.lorentzianPrincipal_brackets_hyperbolicA1,
    LieAlgebra.isSl2Triple_lorentzianHyperbolicA1⟩

/-- Whenever `dVec ᵥ* extCartanMatrix D n = 1` and `λᵢ^f ∈ span(α)`, the squared norm of the
extended Weyl vector `ρ^{(n)} · ρ^{(n)}` equals `∑ i, dVec i`. -/
theorem extWeylVec_dot_self_eq_sum_dVec {r ℓ : ℕ} (D : ExtendedRootDatum r ℓ) (n : ℕ) [NeZero n]
    (hspan : ∀ i : Fin r, D.lambdaFin i ∈ Submodule.span ℝ (Set.range D.alpha))
    {dVec : ExtRootIdx r n → ℝ} (hdVec : dVec ᵥ* extCartanMatrix D n = 1) :
    lorentzDot ℓ n (extWeylVec D n) (extWeylVec D n) = ∑ i : ExtRootIdx r n, dVec i := by
  have hcol : ∀ i : ExtRootIdx r n,
      dVec i = ∑ j : ExtRootIdx r n, lorentzDot ℓ n (extWeight D n j) (extWeight D n i) := fun i ↦
    calc dVec i = ∑ m : ExtRootIdx r n, dVec m * (if i = m then (1 : ℝ) else 0) := by simp
      _ = ∑ m : ExtRootIdx r n, dVec m * ∑ k : ExtRootIdx r n,
            lorentzDot ℓ n (extWeight D n i) (extWeight D n k) * extCartanMatrix D n k m :=
          Finset.sum_congr rfl fun m _ ↦ by rw [extWeight_gram_mul_cartan D n hspan i m]
      _ = ∑ k : ExtRootIdx r n, (∑ m : ExtRootIdx r n, dVec m * extCartanMatrix D n m k) *
            lorentzDot ℓ n (extWeight D n k) (extWeight D n i) := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun m _ ↦ by
            rw [extCartanMatrix_comm D n k m, lorentzDot_comm]; ring
      _ = ∑ k : ExtRootIdx r n, lorentzDot ℓ n (extWeight D n k) (extWeight D n i) :=
          Finset.sum_congr rfl fun k _ ↦ by
            have hk : (dVec ᵥ* Matrix.of (extCartanMatrix D n)) k = 1 := congr_fun hdVec k
            rw [Matrix.vecMul_apply_eq_sum] at hk
            change (∑ m : ExtRootIdx r n, dVec m * extCartanMatrix D n m k) = 1 at hk
            rw [hk, one_mul]
  rw [extWeylVec_def, lorentzDot_sum_left]; simp_rw [lorentzDot_sum_right]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ (hcol i).symm

/-- `ρ² < 0` necessity: if `dVec ᵥ* extCartanMatrix D n = 1` and `∀ i, dVec i < 0`, then
`ρ^{(n)} · ρ^{(n)} < 0`. -/
theorem extWeylVec_dot_self_lt_zero_of_dVec_neg {r ℓ : ℕ} (D : ExtendedRootDatum r ℓ) (n : ℕ)
    [NeZero n] (hspan : ∀ i : Fin r, D.lambdaFin i ∈ Submodule.span ℝ (Set.range D.alpha))
    {dVec : ExtRootIdx r n → ℝ} (hdVec : dVec ᵥ* extCartanMatrix D n = 1)
    (hneg : ∀ i, dVec i < 0) :
    lorentzDot ℓ n (extWeylVec D n) (extWeylVec D n) < 0 := by
  rw [extWeylVec_dot_self_eq_sum_dVec D n hspan hdVec]
  simpa [Finset.sum_neg_distrib] using
    Finset.sum_pos (fun i _ ↦ neg_pos.mpr (hneg i)) ⟨.affine, Finset.mem_univ _⟩

private lemma extCartanMatrix_e8_det_isUnit (n : ℕ) [NeZero n] :
    IsUnit (Matrix.of (extCartanMatrix e8RootDatum n)).det := by
  classical
  let G : Matrix (ExtRootIdx 8 n) (ExtRootIdx 8 n) ℝ :=
    Matrix.of fun i j ↦ lorentzDot 8 n (extWeight e8RootDatum n i) (extWeight e8RootDatum n j)
  have hmul : G * Matrix.of (extCartanMatrix e8RootDatum n) = 1 := by
    ext i m; rw [Matrix.mul_apply, Matrix.one_apply]
    exact extWeight_gram_mul_cartan e8RootDatum n e8RootDatum_lambdaFin_mem_span i m
  have hdet := congrArg Matrix.det hmul; rw [Matrix.det_mul, Matrix.det_one] at hdet
  exact isUnit_iff_exists_inv.mpr ⟨G.det, mul_comm G.det _ ▸ hdet⟩

private lemma vecMul_of_int_eq_const {α : Type*} {n : ℕ} [Fintype α]
    (e : Fin n ≃ α) {K : Matrix α α ℤ} {M : Matrix (Fin n) (Fin n) ℤ}
    (hKM : ∀ i j, K (e i) (e j) = M i j) (d : α → ℝ) {v : Fin n → ℤ} {c : ℤ}
    (hc : (c : ℝ) ≠ 0) (hd : ∀ x, d x = (v (e.symm x) : ℝ) / (c : ℝ))
    (hv : v ᵥ* M = fun _ ↦ c) :
    d ᵥ* (K.map (Int.cast : ℤ → ℝ)) = 1 := by
  have hfn : d = fun x ↦ (v (e.symm x) : ℝ) / (c : ℝ) := funext hd; subst hfn
  ext j; obtain ⟨ji, rfl⟩ := e.surjective j
  rw [Matrix.vecMul_apply_eq_sum]; simp only [Matrix.map_apply, Pi.one_apply]
  rw [Fintype.sum_equiv e.symm _ (fun i ↦ ((v i : ℝ) * (c : ℝ)⁻¹) * (M i ji : ℝ)) (fun x ↦ by
    conv_lhs => rw [← e.apply_symm_apply x, hKM, Equiv.symm_apply_apply]; simp [div_eq_mul_inv])]
  simp_rw [mul_right_comm _ (c : ℝ)⁻¹, ← Finset.sum_mul]
  have hr : (∑ i : Fin n, (v i : ℝ) * (M i ji : ℝ)) = c := by
    exact_mod_cast (by simpa [Matrix.vecMul_apply_eq_sum] using congr_fun hv ji)
  rw [hr, mul_inv_cancel₀ hc]

private lemma e8_necessity_of_neg (n : ℕ) [NeZero n] (d : ExtRootIdx 8 n → ℝ)
    (hd : d ᵥ* extCartanMatrix e8RootDatum n = 1) (hneg : ∀ i, d i < 0) :
    lorentzDot 8 n (extWeylVec e8RootDatum n) (extWeylVec e8RootDatum n) < 0 ∧
      (∑ i : ExtRootIdx 8 n,
        ((1 : ExtRootIdx 8 n → ℝ) ᵥ* (Matrix.of (extCartanMatrix e8RootDatum n))⁻¹) i < 0) ∧
      ¬ (Matrix.of (extCartanMatrix e8RootDatum n)).PosSemidef := by
  have : Nonempty (ExtRootIdx 8 n) := ⟨.affine⟩
  exact ⟨extWeylVec_dot_self_lt_zero_of_dVec_neg e8RootDatum n e8RootDatum_lambdaFin_mem_span
      hd hneg,
    Matrix.sum_vecMul_lt_zero_of_neg (extCartanMatrix_e8_det_isUnit n) hd hneg,
    Matrix.not_posSemidef_of_vecMul_eq_one_of_neg hd hneg⟩

private def e10DVecInt : Fin 10 → ℤ := ![-76, -115, -153, -231, -195, -160, -126, -93, -61, -30]

private def e11DVec2Int : Fin 11 → ℤ :=
  ![-94, -143, -190, -288, -245, -204, -165, -128, -93, -60, -29]

/-- Explicit negative `D`-vector for `E₁₀`. -/
noncomputable def e10DVec (i : ExtRootIdx 8 1) : ℝ := (e10DVecInt (fin10EquivE10.symm i) : ℝ)

/-- Explicit negative `D`-vector for `E₁₁`. -/
noncomputable def e11DVec (i : ExtRootIdx 8 2) : ℝ := (e11DVec2Int (fin11EquivE11.symm i) : ℝ) / 2

theorem e10DVec_vecMul : e10DVec ᵥ* extCartanMatrix e8RootDatum 1 = 1 := by
  rw [extCartanMatrix_e10_eq]
  exact vecMul_of_int_eq_const fin10EquivE10 e10CartanInt_eq_e10Mat e10DVec (by norm_num)
    (fun _ ↦ by simp [e10DVec]) (by decide : e10DVecInt ᵥ* e10Mat = 1)

theorem e11DVec_vecMul : e11DVec ᵥ* extCartanMatrix e8RootDatum 2 = 1 := by
  rw [extCartanMatrix_e11_eq]
  exact vecMul_of_int_eq_const fin11EquivE11 e11CartanInt_eq_e11Mat e11DVec (by norm_num)
    (fun _ ↦ rfl) (by decide : e11DVec2Int ᵥ* e11Mat = fun _ ↦ (2 : ℤ))

/-- Concrete `ρ² < 0`, inverse-sum negativity, and non-PSD witness for `E₁₀` (`-1240 < 0`). -/
theorem e10_necessity_witness :
    lorentzDot 8 1 (extWeylVec e8RootDatum 1) (extWeylVec e8RootDatum 1) = -1240 ∧
      lorentzDot 8 1 (extWeylVec e8RootDatum 1) (extWeylVec e8RootDatum 1) < 0 ∧
      (∑ i : ExtRootIdx 8 1,
        ((1 : ExtRootIdx 8 1 → ℝ) ᵥ* (Matrix.of (extCartanMatrix e8RootDatum 1))⁻¹) i < 0) ∧
      ¬ (Matrix.of (extCartanMatrix e8RootDatum 1)).PosSemidef :=
  ⟨e8RootDatum_strange_one, e8_necessity_of_neg 1 e10DVec e10DVec_vecMul fun _ ↦
    Int.cast_lt_zero.mpr ((by decide : ∀ j : Fin 10, e10DVecInt j < 0) _)⟩

/-- Concrete `ρ² < 0`, inverse-sum negativity, and non-PSD witness for `E₁₁` (`-1639/2 < 0`). -/
theorem e11_necessity_witness :
    lorentzDot 8 2 (extWeylVec e8RootDatum 2) (extWeylVec e8RootDatum 2) = -1639 / 2 ∧
      lorentzDot 8 2 (extWeylVec e8RootDatum 2) (extWeylVec e8RootDatum 2) < 0 ∧
      (∑ i : ExtRootIdx 8 2,
        ((1 : ExtRootIdx 8 2 → ℝ) ᵥ* (Matrix.of (extCartanMatrix e8RootDatum 2))⁻¹) i < 0) ∧
      ¬ (Matrix.of (extCartanMatrix e8RootDatum 2)).PosSemidef :=
  ⟨e8RootDatum_strange_two, e8_necessity_of_neg 2 e11DVec e11DVec_vecMul fun _ ↦
    div_neg_of_neg_of_pos (Int.cast_lt_zero.mpr ((by decide : ∀ j : Fin 11, e11DVec2Int j < 0) _))
      two_pos⟩

/-! ### 4. Diagram Decompositions at `D_k = 0`: `D₂₅⁽²⁾` and `A₂₄⁽¹⁰⁾` -/

private lemma commute_principalSubalgebra_of_brackets {R L : Type*} [CommRing R] [LieRing L]
    [LieAlgebra R L] {h₁ e₁ f₁ h₂ e₂ f₂ : L}
    (hh : ⁅h₁, h₂⁆ = 0) (he2 : ⁅h₁, e₂⁆ = 0) (hf2 : ⁅h₁, f₂⁆ = 0)
    (eh : ⁅e₁, h₂⁆ = 0) (ee : ⁅e₁, e₂⁆ = 0) (ef : ⁅e₁, f₂⁆ = 0)
    (fh : ⁅f₁, h₂⁆ = 0) (fe : ⁅f₁, e₂⁆ = 0) (ff : ⁅f₁, f₂⁆ = 0) :
    ∀ x ∈ LieSubalgebra.lieSpan R L {h₁, e₁, f₁},
      ∀ y ∈ LieSubalgebra.lieSpan R L {h₂, e₂, f₂}, ⁅x, y⁆ = 0 := by
  let cent (T : Set L) : LieSubalgebra R L :=
    { carrier := {x : L | ∀ y ∈ T, ⁅x, y⁆ = 0}
      zero_mem' := fun y _ ↦ zero_lie y
      add_mem' := fun hx hy y hyT ↦ by rw [add_lie, hx y hyT, hy y hyT, add_zero]
      smul_mem' := fun _ _ hx y hyT ↦ by rw [smul_lie, hx y hyT, smul_zero]
      lie_mem' := fun hx hy y hyT ↦ by
        rw [lie_lie, hy y hyT, hx y hyT, lie_zero, lie_zero, sub_zero] }
  have step1 : LieSubalgebra.lieSpan R L {h₁, e₁, f₁} ≤ cent {h₂, e₂, f₂} := by
    rw [LieSubalgebra.lieSpan_le]; intro a ha b hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> assumption
  intro x hx
  have step2 : LieSubalgebra.lieSpan R L {h₂, e₂, f₂} ≤ cent {x} := by
    rw [LieSubalgebra.lieSpan_le]; intro b hb a ha
    rw [Set.mem_singleton_iff.mp ha, ← lie_skew, step1 hx b hb, neg_zero]
  intro y hy; rw [← lie_skew, neg_eq_zero]; exact step2 hy x (Set.mem_singleton x)

/-- General `D_k = 0` diagram decomposition: restricting `D` to two disjoint `K`-orthogonal
blocks separated by `Z` preserves `D ᵥ* K|_S = 1` and yields commuting principal subalgebras. -/
theorem decomposition_at_zero_D {B : Type*} [Fintype B] {L : Type*} [LieRing L]
    [LieAlgebra ℝ L] {K : Matrix B B ℤ} {H E F : B → L} (hs : TauCeti.IsSerreSystem ℝ K H E F)
    {D : B → ℝ} (hD : D ᵥ* (K.map (Int.cast : ℤ → ℝ)) = 1) {Z S₁ S₂ : Set B} [Fintype S₁]
    [Fintype S₂] (hZ : ∀ k ∈ Z, D k = 0) (hdisj : Disjoint S₁ S₂)
    (hclosed₁ : ∀ i ∉ S₁, ∀ j ∈ S₁, i ∉ Z → K i j = 0)
    (hclosed₂ : ∀ i ∉ S₂, ∀ j ∈ S₂, i ∉ Z → K i j = 0)
    (horth : ∀ i ∈ S₁, ∀ j ∈ S₂, K i j = 0 ∧ K j i = 0) {D₁ p₁ q₁ D₂ p₂ q₂ : B → ℝ}
    (h1 : ∀ i ∉ S₁, D₁ i = 0 ∧ p₁ i = 0 ∧ q₁ i = 0)
    (h2 : ∀ j ∉ S₂, D₂ j = 0 ∧ p₂ j = 0 ∧ q₂ j = 0) :
    ((D ∘ (Subtype.val : S₁ → B)) ᵥ*
        ((K.submatrix (Subtype.val : S₁ → B) (Subtype.val : S₁ → B)).map (Int.cast : ℤ → ℝ)) = 1) ∧
      ((D ∘ (Subtype.val : S₂ → B)) ᵥ*
        ((K.submatrix (Subtype.val : S₂ → B) (Subtype.val : S₂ → B)).map (Int.cast : ℤ → ℝ)) = 1) ∧
      ∀ x ∈ LieAlgebra.principalSubalgebra ℝ D₁ p₁ q₁ H E F,
        ∀ y ∈ LieAlgebra.principalSubalgebra ℝ D₂ p₂ q₂ H E F, ⁅x, y⁆ = 0 := by
  have hm₁ := Matrix.vecMul_submatrix_eq_one_of_eq_zero_on (S := S₁) hD hZ fun i hi j hj hiZ ↦ by
    simp [hclosed₁ i hi j hj hiZ]
  have hm₂ := Matrix.vecMul_submatrix_eq_one_of_eq_zero_on (S := S₂) hD hZ fun i hi j hj hiZ ↦ by
    simp [hclosed₂ i hi j hj hiZ]
  have hbr := LieAlgebra.lie_principal_eq_zero_of_disjoint hs hdisj horth h1 h2
  refine ⟨hm₁, hm₂, ?_⟩
  rw [LieAlgebra.principalSubalgebra_def, LieAlgebra.principalSubalgebra_def]
  exact commute_principalSubalgebra_of_brackets hbr.1 hbr.2.1 hbr.2.2.1 hbr.2.2.2.1
    hbr.2.2.2.2.1 hbr.2.2.2.2.2.1 hbr.2.2.2.2.2.2.1 hbr.2.2.2.2.2.2.2.1 hbr.2.2.2.2.2.2.2.2

private lemma submatrix_so3_triple {B L : Type*} [Fintype B] [LieRing L] [LieAlgebra ℝ L]
    {K : Matrix B B ℤ} {H E F : B → L} (hs : TauCeti.IsSerreSystem ℝ K H E F)
    (hLi : LinearIndependent ℝ H) {D : B → ℝ} (S : Set B) [Fintype S] [Nonempty S]
    [DecidablePred (· ∈ S)] (hsub : (D ∘ (Subtype.val : S → B)) ᵥ*
      ((K.submatrix (Subtype.val : S → B) (Subtype.val : S → B)).map (Int.cast : ℤ → ℝ)) = 1)
    (hpos : ∀ i ∈ S, 0 < D i) :
    IsSl2Triple ((2 : ℝ) • LieAlgebra.principalH (fun i ↦ if i ∈ S then D i else 0) H)
      (√2 • LieAlgebra.principalPos (fun i ↦ if i ∈ S then √(D i) else 0) E)
      (√2 • LieAlgebra.principalNeg (fun i ↦ if i ∈ S then √(D i) else 0) F) := by
  have hD : (fun i ↦ if i ∈ S then D i else 0) ∘ (Subtype.val : S → B) = D ∘ Subtype.val :=
    funext fun x ↦ ite_eq_left_iff.mpr fun h ↦ False.elim (h x.2)
  have hp : (fun i ↦ if i ∈ S then √(D i) else 0) ∘ (Subtype.val : S → B) =
      fun x : S ↦ √((D ∘ Subtype.val) x) :=
    funext fun x ↦ ite_eq_left_iff.mpr fun h ↦ False.elim (h x.2)
  rw [← LieAlgebra.principalH_restrict_eq (S := S) _ H (fun i hi ↦ ite_eq_right_iff.mpr
        fun h ↦ False.elim (hi h)), hD,
    ← LieAlgebra.principalPos_restrict_eq (S := S) _ E (fun i hi ↦ ite_eq_right_iff.mpr
        fun h ↦ False.elim (hi h)), hp,
    ← LieAlgebra.principalNeg_restrict_eq (S := S) _ F (fun i hi ↦ ite_eq_right_iff.mpr
        fun h ↦ False.elim (hi h)), hp]
  exact LieAlgebra.isSl2Triple_principal_of_linearIndependent (hs.submatrix Subtype.val_injective)
    (hLi.comp Subtype.val Subtype.val_injective) hsub (fun x ↦ hpos x.1 x.2)

private lemma submatrix_so12_triple {B L : Type*} [Fintype B] [LieRing L] [LieAlgebra ℝ L]
    {K : Matrix B B ℤ} {H E F : B → L} (hs : TauCeti.IsSerreSystem ℝ K H E F)
    (hLi : LinearIndependent ℝ H) {D : B → ℝ} (S : Set B) [Fintype S] [Nonempty S]
    [DecidablePred (· ∈ S)] (hsub : (D ∘ (Subtype.val : S → B)) ᵥ*
      ((K.submatrix (Subtype.val : S → B) (Subtype.val : S → B)).map (Int.cast : ℤ → ℝ)) = 1)
    (hneg : ∀ i ∈ S, D i < 0) :
    IsSl2Triple ((2 : ℝ) • LieAlgebra.principalH (fun i ↦ if i ∈ S then D i else 0) H)
      (√2 • LieAlgebra.principalPos (fun i ↦ if i ∈ S then √(-D i) else 0) E)
      (-(√2) • LieAlgebra.principalNeg (fun i ↦ if i ∈ S then √(-D i) else 0) F) := by
  have hD : (fun i ↦ if i ∈ S then D i else 0) ∘ (Subtype.val : S → B) = D ∘ Subtype.val :=
    funext fun x ↦ ite_eq_left_iff.mpr fun h ↦ False.elim (h x.2)
  have hp : (fun i ↦ if i ∈ S then √(-D i) else 0) ∘ (Subtype.val : S → B) =
      fun x : S ↦ √(-(D ∘ Subtype.val) x) :=
    funext fun x ↦ ite_eq_left_iff.mpr fun h ↦ False.elim (h x.2)
  rw [← LieAlgebra.principalH_restrict_eq (S := S) _ H (fun i hi ↦ ite_eq_right_iff.mpr
        fun h ↦ False.elim (hi h)), hD,
    ← LieAlgebra.principalPos_restrict_eq (S := S) _ E (fun i hi ↦ ite_eq_right_iff.mpr
        fun h ↦ False.elim (hi h)), hp,
    ← LieAlgebra.principalNeg_restrict_eq (S := S) _ F (fun i hi ↦ ite_eq_right_iff.mpr
        fun h ↦ False.elim (hi h)), hp]
  exact LieAlgebra.isSl2Triple_of_lorentzianPrincipal_of_linearIndependent
    (hs.submatrix Subtype.val_injective) (hLi.comp Subtype.val Subtype.val_injective)
    hsub (fun x ↦ hneg x.1 x.2)

private lemma block_vecMul_of_bool {n : ℕ} {K : Matrix (Fin n) (Fin n) ℤ} {D : Fin n → ℝ}
    (hD : D ᵥ* (K.map (Int.cast : ℤ → ℝ)) = 1) {Z S : Set (Fin n)} [Fintype S]
    (bz b : Fin n → Bool) (hZ : ∀ k ∈ Z, D k = 0)
    (hbZ : ∀ i, bz i = true → i ∈ Z) (hbS : ∀ i, i ∈ S ↔ b i = true)
    (hclosed : ((List.finRange n).all fun i ↦ (List.finRange n).all fun j ↦
      b i || bz i || !b j || K i j == 0) = true) :
    (D ∘ (Subtype.val : S → Fin n)) ᵥ*
      ((K.submatrix (Subtype.val : S → Fin n) (Subtype.val : S → Fin n)).map
        (Int.cast : ℤ → ℝ)) = 1 := by
  refine Matrix.vecMul_submatrix_eq_one_of_eq_zero_on hD hZ fun i hi j hj hiZ ↦ ?_
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp hclosed i (List.mem_finRange i)) j
    (List.mem_finRange j)
  have hbi : b i = false := Bool.eq_false_iff.mpr fun h ↦ hi ((hbS i).mpr h)
  have hzi : bz i = false := Bool.eq_false_iff.mpr fun h ↦ hiZ (hbZ i h)
  simp [hbi, hzi, (hbS j).mp hj] at h1; simp [h1]

private lemma commute_bool_blocks {n : ℕ} {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    {K : Matrix (Fin n) (Fin n) ℤ} {H E F : Fin n → L}
    (hs : TauCeti.IsSerreSystem ℝ K H E F) {S₁ S₂ : Set (Fin n)} (b₁ b₂ : Fin n → Bool)
    (hb₁ : ∀ i, i ∈ S₁ ↔ b₁ i = true) (hb₂ : ∀ i, i ∈ S₂ ↔ b₂ i = true)
    (hdisj : ((List.finRange n).all fun i ↦ !(b₁ i && b₂ i)) = true)
    (horth : ((List.finRange n).all fun i ↦ (List.finRange n).all fun j ↦
      !b₁ i || !b₂ j || (K i j == 0 && K j i == 0)) = true)
    {D₁ p₁ D₂ p₂ : Fin n → ℝ}
    (h1 : ∀ i ∉ S₁, D₁ i = 0 ∧ p₁ i = 0) (h2 : ∀ j ∉ S₂, D₂ j = 0 ∧ p₂ j = 0) :
    ∀ x ∈ LieAlgebra.principalSubalgebra ℝ D₁ p₁ p₁ H E F,
      ∀ y ∈ LieAlgebra.principalSubalgebra ℝ D₂ p₂ p₂ H E F, ⁅x, y⁆ = 0 := by
  have hd : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun i hi₁ hi₂ ↦ by
    have h := List.all_eq_true.mp hdisj i (List.mem_finRange i)
    simp [(hb₁ i).mp hi₁, (hb₂ i).mp hi₂] at h
  have ho : ∀ i ∈ S₁, ∀ j ∈ S₂, K i j = 0 ∧ K j i = 0 := fun i hi j hj ↦ by
    have h := List.all_eq_true.mp (List.all_eq_true.mp horth i (List.mem_finRange i)) j
      (List.mem_finRange j)
    simpa [(hb₁ i).mp hi, (hb₂ j).mp hj] using h
  have hbr := LieAlgebra.lie_principal_eq_zero_of_disjoint hs hd ho
    (fun i hi ↦ ⟨(h1 i hi).1, (h1 i hi).2, (h1 i hi).2⟩)
    (fun j hj ↦ ⟨(h2 j hj).1, (h2 j hj).2, (h2 j hj).2⟩)
  rw [LieAlgebra.principalSubalgebra_def, LieAlgebra.principalSubalgebra_def]
  exact commute_principalSubalgebra_of_brackets hbr.1 hbr.2.1 hbr.2.2.1 hbr.2.2.2.1
    hbr.2.2.2.2.1 hbr.2.2.2.2.2.1 hbr.2.2.2.2.2.2.1 hbr.2.2.2.2.2.2.2.1 hbr.2.2.2.2.2.2.2.2

/-- 1-extended `E₇` Cartan matrix `E₇⁽¹⁾` on `Fin 9` (extending `AffineDynkinType.E7` at
`affineNode = 4`). -/
def e7OneCartan : Matrix (Fin 9) (Fin 9) ℤ :=
  cartanFromEdges [(0, 1), (0, 2), (2, 3), (3, 4), (0, 5), (5, 6), (6, 7), (4, 8)]

theorem e7OneCartan_affine_submatrix :
    e7OneCartan.submatrix (Fin.castAdd 1) (Fin.castAdd 1) =
      TauCeti.AffineDynkinType.E7.cartanMatrix :=
  affine_cartan_eq_of_adj_nat TauCeti.AffineDynkinType.isGraphical_E7 _
    (fun a b ↦ decide ((min a b, max a b) ∈
      [(0, 1), (0, 2), (2, 3), (3, 4), (0, 5), (5, 6), (6, 7)]))
    (fun i j ↦ by simp [TauCeti.AffineDynkinType.graph_E7_adj])
    (fun i j ↦ fin_all2_eq
      (f := fun a b : Fin 8 ↦ e7OneCartan (Fin.castAdd 1 a) (Fin.castAdd 1 b))
      (g := fun a b : Fin 8 ↦ if a.1 = b.1 then 2 else if decide ((min a.1 b.1, max a.1 b.1) ∈
        [(0, 1), (0, 2), (2, 3), (3, 4), (0, 5), (5, 6), (6, 7)]) then -1 else 0)
      (by decide) ⟨i.1, i.isLt⟩ ⟨j.1, j.isLt⟩)

private def d25Half (i j : Fin 28) : Bool :=
  (i.1 = 0 ∧ j.1 = 1) ∨ (i.1 = 1 ∧ j.1 = 2) ∨ (i.1 = 2 ∧ j.1 = 4) ∨ (i.1 = 3 ∧ j.1 = 4) ∨
  (4 ≤ i.1 ∧ i.1 + 1 = j.1 ∧ j.1 ≤ 25) ∨ (i.1 = 25 ∧ (j.1 = 26 ∨ j.1 = 27))

/-- Cartan matrix of doubly-extended `D₂₅⁽²⁾` (`Fin 28`, nodes `0..27` = roots `-2..25`). -/
def d25TwoCartan : Matrix (Fin 28) (Fin 28) ℤ :=
  Matrix.of fun i j ↦ if i = j then 2 else if d25Half i j || d25Half j i then -1 else 0

theorem d25TwoCartan_isGeneralizedCartan :
    (∀ i, d25TwoCartan i i = 2) ∧ (∀ i j, i ≠ j → d25TwoCartan i j ≤ 0) ∧
      (∀ i j, d25TwoCartan i j = 0 → d25TwoCartan j i = 0) :=
  ⟨fun i ↦ by simp [d25TwoCartan], fun i j hij ↦ by simp [d25TwoCartan, hij]; split_ifs <;> omega,
    fun i j h ↦ by
      have hs : d25TwoCartan i j = d25TwoCartan j i := by
        simp only [d25TwoCartan, Matrix.of_apply, eq_comm]; by_cases hij : i = j <;>
          simp [hij, Bool.or_comm]
      rwa [← hs]⟩

private def d25TwoDVec2Int : Fin 28 → ℤ :=
  ![-47, -96, -147, -99, -200, -156, -114, -74, -36, 0,
     34, 66, 96, 124, 150, 174, 196, 216, 234, 250, 264, 276, 286, 294, 300, 304, 153, 153]

/-- Exact `D`-vector for `D₂₅⁽²⁾`. -/
noncomputable def d25TwoDVec (i : Fin 28) : ℝ := (d25TwoDVec2Int i : ℝ) / 2

theorem d25TwoDVec_vecMul : d25TwoDVec ᵥ* (d25TwoCartan.map (Int.cast : ℤ → ℝ)) = 1 :=
  vecMul_of_int_eq_const (Equiv.refl (Fin 28)) (fun _ _ ↦ rfl) d25TwoDVec (by norm_num)
    (fun _ ↦ rfl) (by decide : d25TwoDVec2Int ᵥ* d25TwoCartan = fun _ ↦ (2 : ℤ))

theorem d25TwoDVec_signs :
    d25TwoDVec 9 = 0 ∧ (∀ i : Fin 28, i.1 < 9 → d25TwoDVec i < 0) ∧
      (∀ i : Fin 28, 9 < i.1 → 0 < d25TwoDVec i) :=
  ⟨by norm_num [d25TwoDVec, d25TwoDVec2Int],
    fun i hi ↦ div_neg_of_neg_of_pos (Int.cast_lt_zero.mpr
      ((by decide : ∀ j : Fin 28, j.1 < 9 → d25TwoDVec2Int j < 0) i hi)) two_pos,
    fun i hi ↦ div_pos (Int.cast_pos.mpr
      ((by decide : ∀ j : Fin 28, 9 < j.1 → 0 < d25TwoDVec2Int j) i hi)) two_pos⟩

theorem d25Two_left_submatrix_eq_e7One :
    d25TwoCartan.submatrix ![4, 3, 5, 6, 7, 2, 1, 0, 8] ![4, 3, 5, 6, 7, 2, 1, 0, 8] =
      e7OneCartan := by decide

theorem d25Two_right_submatrix_eq_D18 :
    d25TwoCartan.submatrix (fun k : Fin 18 ↦ ⟨k.1 + 10, by omega⟩)
      (fun k : Fin 18 ↦ ⟨k.1 + 10, by omega⟩) = CartanMatrix.D 18 := by
  ext i j; simp only [Matrix.submatrix_apply, d25TwoCartan, d25Half, CartanMatrix.D,
    Matrix.of_apply, Fin.ext_iff, Bool.or_eq_true, decide_eq_true_eq]
  by_cases hij : i.1 = j.1
  · simp [hij]
  · simp only [hij, ↓reduceIte]; have hi := i.isLt; have hj := j.isLt
    split_ifs <;> first | rfl | omega

/-- Decomposition `D₂₅⁽²⁾ = E₇⁽¹⁾ ◇ L ◇ D₁₈` at `D₉ = 0`. -/
theorem d25Two_decomposition :
    let H := TauCeti.serreH ℝ d25TwoCartan; let E := TauCeti.serreE ℝ d25TwoCartan
    let F := TauCeti.serreF ℝ d25TwoCartan
    let S₁ : Set (Fin 28) := {i | i.1 < 9}; let S₂ : Set (Fin 28) := {i | 9 < i.1}
    let D₁ := fun i ↦ if i ∈ S₁ then d25TwoDVec i else 0
    let p₁ := fun i ↦ if i ∈ S₁ then √(-d25TwoDVec i) else 0
    let D₂ := fun i ↦ if i ∈ S₂ then d25TwoDVec i else 0
    let p₂ := fun i ↦ if i ∈ S₂ then √(d25TwoDVec i) else 0
    ((d25TwoDVec ∘ (Subtype.val : S₁ → Fin 28)) ᵥ* ((d25TwoCartan.submatrix
        (Subtype.val : S₁ → Fin 28) (Subtype.val : S₁ → Fin 28)).map (Int.cast : ℤ → ℝ)) = 1) ∧
      ((d25TwoDVec ∘ (Subtype.val : S₂ → Fin 28)) ᵥ* ((d25TwoCartan.submatrix
        (Subtype.val : S₂ → Fin 28) (Subtype.val : S₂ → Fin 28)).map (Int.cast : ℤ → ℝ)) = 1) ∧
      IsSl2Triple ((2 : ℝ) • LieAlgebra.principalH D₁ H)
        (√2 • LieAlgebra.principalPos p₁ E) (-(√2) • LieAlgebra.principalNeg p₁ F) ∧
      IsSl2Triple ((2 : ℝ) • LieAlgebra.principalH D₂ H)
        (√2 • LieAlgebra.principalPos p₂ E) (√2 • LieAlgebra.principalNeg p₂ F) ∧
      ∀ x ∈ LieAlgebra.principalSubalgebra ℝ D₁ p₁ p₁ H E F,
        ∀ y ∈ LieAlgebra.principalSubalgebra ℝ D₂ p₂ p₂ H E F, ⁅x, y⁆ = 0 := by
  dsimp only
  have hs := TauCeti.isSerreSystem_serre ℝ d25TwoCartan; have hc := d25TwoCartan_isGeneralizedCartan
  have hLi : LinearIndependent ℝ (TauCeti.serreH ℝ d25TwoCartan) :=
    LieAlgebra.linearIndependent_serreH_of_isGeneralizedCartan hc.1 hc.2.1 hc.2.2
  let b₁ : Fin 28 → Bool := fun i ↦ decide (i.1 < 9)
  let b₂ : Fin 28 → Bool := fun i ↦ decide (9 < i.1)
  let bz : Fin 28 → Bool := fun i ↦ decide (i.1 = 9)
  have hZ : ∀ k ∈ ({9} : Set (Fin 28)), d25TwoDVec k = 0 := fun k hk ↦ by
    rw [Set.mem_singleton_iff.mp hk]; exact d25TwoDVec_signs.1
  have hb₁ : ∀ i : Fin 28, i ∈ ({j | j.1 < 9} : Set (Fin 28)) ↔ b₁ i = true := fun i ↦ by
    simp [b₁]
  have hb₂ : ∀ i : Fin 28, i ∈ ({j | 9 < j.1} : Set (Fin 28)) ↔ b₂ i = true := fun i ↦ by
    simp [b₂]
  have hbZ : ∀ i, bz i = true → i ∈ ({9} : Set (Fin 28)) := fun i hi ↦
    Set.mem_singleton_iff.mpr (Fin.ext (of_decide_eq_true hi))
  have hm₁ := block_vecMul_of_bool d25TwoDVec_vecMul bz b₁ hZ hbZ hb₁ (by decide)
  have hm₂ := block_vecMul_of_bool d25TwoDVec_vecMul bz b₂ hZ hbZ hb₂ (by decide)
  have : Nonempty ({j : Fin 28 | j.1 < 9} : Set (Fin 28)) := ⟨⟨0, by decide⟩⟩
  have : Nonempty ({j : Fin 28 | 9 < j.1} : Set (Fin 28)) := ⟨⟨10, by decide⟩⟩
  exact ⟨hm₁, hm₂, submatrix_so12_triple hs hLi _ hm₁ d25TwoDVec_signs.2.1,
    submatrix_so3_triple hs hLi _ hm₂ d25TwoDVec_signs.2.2,
    commute_bool_blocks hs b₁ b₂ hb₁ hb₂ (by decide) (by decide)
      (fun i hi ↦ by dsimp at hi; simp [hi]) (fun j hj ↦ by dsimp at hj; simp [hj])⟩

/-- 3-extended `E₆` Cartan matrix `E₆⁽³⁾` on `Fin 10` (extending `AffineDynkinType.E6` at
`affineNode = 2`). -/
def e6ThreeCartan : Matrix (Fin 10) (Fin 10) ℤ :=
  cartanFromEdges [(0, 1), (1, 2), (0, 3), (3, 4), (0, 5), (5, 6), (2, 7), (7, 8), (8, 9)]

theorem e6ThreeCartan_affine_submatrix :
    e6ThreeCartan.submatrix (Fin.castAdd 3) (Fin.castAdd 3) =
      TauCeti.AffineDynkinType.E6.cartanMatrix :=
  affine_cartan_eq_of_adj_nat TauCeti.AffineDynkinType.isGraphical_E6 _
    (fun a b ↦ decide ((min a b, max a b) ∈ [(0, 1), (1, 2), (0, 3), (3, 4), (0, 5), (5, 6)]))
    (fun i j ↦ by simp [TauCeti.AffineDynkinType.graph_E6_adj])
    (fun i j ↦ fin_all2_eq
      (f := fun a b : Fin 7 ↦ e6ThreeCartan (Fin.castAdd 3 a) (Fin.castAdd 3 b))
      (g := fun a b : Fin 7 ↦ if a.1 = b.1 then 2 else if decide ((min a.1 b.1, max a.1 b.1) ∈
        [(0, 1), (1, 2), (0, 3), (3, 4), (0, 5), (5, 6)]) then -1 else 0)
      (by decide) ⟨i.1, i.isLt⟩ ⟨j.1, j.isLt⟩)

private def a24Half (i j : Fin 35) : Bool := i.1 + 1 = j.1 ∨ (i.1 = 10 ∧ j.1 = 34)

/-- Cartan matrix of 10-extended `A₂₄⁽¹⁰⁾` (`Fin 35`, nodes `0..34` = roots `-10..24`). -/
def a24TenCartan : Matrix (Fin 35) (Fin 35) ℤ :=
  Matrix.of fun i j ↦ if i = j then 2 else if a24Half i j || a24Half j i then -1 else 0

theorem a24TenCartan_isGeneralizedCartan :
    (∀ i, a24TenCartan i i = 2) ∧ (∀ i j, i ≠ j → a24TenCartan i j ≤ 0) ∧
      (∀ i j, a24TenCartan i j = 0 → a24TenCartan j i = 0) :=
  ⟨fun i ↦ by simp [a24TenCartan], fun i j hij ↦ by simp [a24TenCartan, hij]; split_ifs <;> omega,
    fun i j h ↦ by
      have hs : a24TenCartan i j = a24TenCartan j i := by
        simp only [a24TenCartan, Matrix.of_apply, eq_comm]; by_cases hij : i = j <;>
          simp [hij, Bool.or_comm]
      rwa [← hs]⟩

private def a24TenDVecInt : Fin 35 → ℤ :=
  ![2, 3, 3, 2, 0, -3, -7, -12, -18, -25, -33, -21, -10, 0,
    9, 17, 24, 30, 35, 39, 42, 44, 45, 45, 44, 42, 39, 35, 30, 24, 17, 9, 0, -10, -21]

/-- Exact integer `D`-vector for `A₂₄⁽¹⁰⁾`. -/
noncomputable def a24TenDVec (i : Fin 35) : ℝ := (a24TenDVecInt i : ℝ)

theorem a24TenDVec_vecMul : a24TenDVec ᵥ* (a24TenCartan.map (Int.cast : ℤ → ℝ)) = 1 :=
  vecMul_of_int_eq_const (Equiv.refl (Fin 35)) (fun _ _ ↦ rfl) a24TenDVec (by norm_num)
    (fun _ ↦ by simp [a24TenDVec]) (by decide : a24TenDVecInt ᵥ* a24TenCartan = 1)

theorem a24TenDVec_signs :
    (a24TenDVec 4 = 0 ∧ a24TenDVec 13 = 0 ∧ a24TenDVec 32 = 0) ∧
      (∀ i : Fin 35, i.1 < 4 → 0 < a24TenDVec i) ∧
      (∀ i : Fin 35, (14 ≤ i.1 ∧ i.1 ≤ 31) → 0 < a24TenDVec i) ∧
      (∀ i : Fin 35, ((5 ≤ i.1 ∧ i.1 ≤ 12) ∨ 33 ≤ i.1) → a24TenDVec i < 0) :=
  ⟨⟨by norm_num [a24TenDVec, a24TenDVecInt], by norm_num [a24TenDVec, a24TenDVecInt],
      by norm_num [a24TenDVec, a24TenDVecInt]⟩,
    fun i hi ↦ Int.cast_pos.mpr ((by decide : ∀ j : Fin 35, j.1 < 4 → 0 < a24TenDVecInt j) i hi),
    fun i hi ↦ Int.cast_pos.mpr
      ((by decide : ∀ j : Fin 35, 14 ≤ j.1 ∧ j.1 ≤ 31 → 0 < a24TenDVecInt j) i hi),
    fun i hi ↦ Int.cast_lt_zero.mpr
      ((by decide : ∀ j : Fin 35, (5 ≤ j.1 ∧ j.1 ≤ 12) ∨ 33 ≤ j.1 → a24TenDVecInt j < 0) i hi)⟩

theorem a24Ten_a4_submatrix_eq :
    a24TenCartan.submatrix (fun k : Fin 4 ↦ ⟨k.1, by omega⟩)
      (fun k : Fin 4 ↦ ⟨k.1, by omega⟩) = CartanMatrix.A 4 := by decide

theorem a24Ten_a18_submatrix_eq :
    a24TenCartan.submatrix (fun k : Fin 18 ↦ ⟨k.1 + 14, by omega⟩)
      (fun k : Fin 18 ↦ ⟨k.1 + 14, by omega⟩) = CartanMatrix.A 18 := by
  ext i j; simp only [Matrix.submatrix_apply, a24TenCartan, a24Half, CartanMatrix.A,
    Matrix.of_apply, Fin.ext_iff, Bool.or_eq_true, decide_eq_true_eq]
  by_cases hij : i.1 = j.1
  · simp [hij]
  · simp only [hij, ↓reduceIte]; have hi := i.isLt; have hj := j.isLt
    split_ifs <;> first | rfl | omega

theorem a24Ten_e6Three_submatrix_eq :
    a24TenCartan.submatrix ![10, 9, 8, 11, 12, 34, 33, 7, 6, 5]
      ![10, 9, 8, 11, 12, 34, 33, 7, 6, 5] = e6ThreeCartan := by decide

/-- Decomposition `A₂₄⁽¹⁰⁾ = E₆⁽³⁾ ◇ L ◇ A₄ ◇ L² ◇ A₁₈` at zeros `{4, 13, 32}`. -/
theorem a24Ten_decomposition :
    let H := TauCeti.serreH ℝ a24TenCartan; let E := TauCeti.serreE ℝ a24TenCartan
    let F := TauCeti.serreF ℝ a24TenCartan; let S₁ : Set (Fin 35) := {i | i.1 < 4}
    let S₂ : Set (Fin 35) := {i | (5 ≤ i.1 ∧ i.1 ≤ 12) ∨ 33 ≤ i.1}
    let S₃ : Set (Fin 35) := {i | 14 ≤ i.1 ∧ i.1 ≤ 31}
    let D₁ := fun i ↦ if i ∈ S₁ then a24TenDVec i else 0
    let p₁ := fun i ↦ if i ∈ S₁ then √(a24TenDVec i) else 0
    let D₂ := fun i ↦ if i ∈ S₂ then a24TenDVec i else 0
    let p₂ := fun i ↦ if i ∈ S₂ then √(-a24TenDVec i) else 0
    let D₃ := fun i ↦ if i ∈ S₃ then a24TenDVec i else 0
    let p₃ := fun i ↦ if i ∈ S₃ then √(a24TenDVec i) else 0
    ((a24TenDVec ∘ (Subtype.val : S₁ → Fin 35)) ᵥ* ((a24TenCartan.submatrix
        (Subtype.val : S₁ → Fin 35) (Subtype.val : S₁ → Fin 35)).map (Int.cast : ℤ → ℝ)) = 1) ∧
      ((a24TenDVec ∘ (Subtype.val : S₂ → Fin 35)) ᵥ* ((a24TenCartan.submatrix
        (Subtype.val : S₂ → Fin 35) (Subtype.val : S₂ → Fin 35)).map (Int.cast : ℤ → ℝ)) = 1) ∧
      ((a24TenDVec ∘ (Subtype.val : S₃ → Fin 35)) ᵥ* ((a24TenCartan.submatrix
        (Subtype.val : S₃ → Fin 35) (Subtype.val : S₃ → Fin 35)).map (Int.cast : ℤ → ℝ)) = 1) ∧
      IsSl2Triple ((2 : ℝ) • LieAlgebra.principalH D₁ H)
        (√2 • LieAlgebra.principalPos p₁ E) (√2 • LieAlgebra.principalNeg p₁ F) ∧
      IsSl2Triple ((2 : ℝ) • LieAlgebra.principalH D₂ H)
        (√2 • LieAlgebra.principalPos p₂ E) (-(√2) • LieAlgebra.principalNeg p₂ F) ∧
      IsSl2Triple ((2 : ℝ) • LieAlgebra.principalH D₃ H)
        (√2 • LieAlgebra.principalPos p₃ E) (√2 • LieAlgebra.principalNeg p₃ F) ∧
      (∀ x ∈ LieAlgebra.principalSubalgebra ℝ D₁ p₁ p₁ H E F,
        ∀ y ∈ LieAlgebra.principalSubalgebra ℝ D₂ p₂ p₂ H E F, ⁅x, y⁆ = 0) ∧
      (∀ x ∈ LieAlgebra.principalSubalgebra ℝ D₁ p₁ p₁ H E F,
        ∀ z ∈ LieAlgebra.principalSubalgebra ℝ D₃ p₃ p₃ H E F, ⁅x, z⁆ = 0) ∧
      (∀ y ∈ LieAlgebra.principalSubalgebra ℝ D₂ p₂ p₂ H E F,
        ∀ z ∈ LieAlgebra.principalSubalgebra ℝ D₃ p₃ p₃ H E F, ⁅y, z⁆ = 0) := by
  dsimp only
  have hs := TauCeti.isSerreSystem_serre ℝ a24TenCartan; have hc := a24TenCartan_isGeneralizedCartan
  have hLi : LinearIndependent ℝ (TauCeti.serreH ℝ a24TenCartan) :=
    LieAlgebra.linearIndependent_serreH_of_isGeneralizedCartan hc.1 hc.2.1 hc.2.2
  let Z : Set (Fin 35) := {4, 13, 32}
  let b₁ : Fin 35 → Bool := fun i ↦ decide (i.1 < 4)
  let b₂ : Fin 35 → Bool := fun i ↦ decide ((5 ≤ i.1 ∧ i.1 ≤ 12) ∨ 33 ≤ i.1)
  let b₃ : Fin 35 → Bool := fun i ↦ decide (14 ≤ i.1 ∧ i.1 ≤ 31)
  let bz : Fin 35 → Bool := fun i ↦ decide (i.1 = 4 ∨ i.1 = 13 ∨ i.1 = 32)
  have hZ : ∀ k ∈ Z, a24TenDVec k = 0 := fun k hk ↦ by
    rcases hk with rfl | rfl | rfl
    · exact a24TenDVec_signs.1.1
    · exact a24TenDVec_signs.1.2.1
    · exact a24TenDVec_signs.1.2.2
  have hb₁ : ∀ i : Fin 35, i ∈ ({j | j.1 < 4} : Set (Fin 35)) ↔ b₁ i = true := fun i ↦ by
    simp [b₁]
  have hb₂ : ∀ i : Fin 35, i ∈ ({j | (5 ≤ j.1 ∧ j.1 ≤ 12) ∨ 33 ≤ j.1} : Set (Fin 35)) ↔
      b₂ i = true := fun i ↦ by simp [b₂]
  have hb₃ : ∀ i : Fin 35, i ∈ ({j | 14 ≤ j.1 ∧ j.1 ≤ 31} : Set (Fin 35)) ↔ b₃ i = true :=
    fun i ↦ by simp [b₃]
  have hbZ : ∀ i, bz i = true → i ∈ Z := fun i hi ↦ by
    rcases of_decide_eq_true hi with h | h | h <;> simp [Z, Fin.ext_iff, h]
  have hm₁ := block_vecMul_of_bool a24TenDVec_vecMul bz b₁ hZ hbZ hb₁ (by decide)
  have hm₂ := block_vecMul_of_bool a24TenDVec_vecMul bz b₂ hZ hbZ hb₂ (by decide)
  have hm₃ := block_vecMul_of_bool a24TenDVec_vecMul bz b₃ hZ hbZ hb₃ (by decide)
  have : Nonempty ({j : Fin 35 | j.1 < 4} : Set (Fin 35)) := ⟨⟨0, by decide⟩⟩
  have : Nonempty ({j : Fin 35 | (5 ≤ j.1 ∧ j.1 ≤ 12) ∨ 33 ≤ j.1} : Set (Fin 35)) :=
    ⟨⟨10, by decide⟩⟩
  have : Nonempty ({j : Fin 35 | 14 ≤ j.1 ∧ j.1 ≤ 31} : Set (Fin 35)) := ⟨⟨14, by decide⟩⟩
  exact ⟨hm₁, hm₂, hm₃, submatrix_so3_triple hs hLi _ hm₁ a24TenDVec_signs.2.1,
    submatrix_so12_triple hs hLi _ hm₂ a24TenDVec_signs.2.2.2,
    submatrix_so3_triple hs hLi _ hm₃ a24TenDVec_signs.2.2.1,
    commute_bool_blocks hs b₁ b₂ hb₁ hb₂ (by decide) (by decide)
      (fun i hi ↦ by dsimp at hi; simp [hi]) (fun j hj ↦ by dsimp at hj; simp [hj]),
    commute_bool_blocks hs b₁ b₃ hb₁ hb₃ (by decide) (by decide)
      (fun i hi ↦ by dsimp at hi; simp [hi]) (fun j hj ↦ by dsimp at hj; simp [hj]),
    commute_bool_blocks hs b₂ b₃ hb₂ hb₃ (by decide) (by decide)
      (fun i hi ↦ by dsimp at hi; simp [hi]) (fun j hj ↦ by dsimp at hj; simp [hj])⟩

end Papers.arxiv_2409_19161
