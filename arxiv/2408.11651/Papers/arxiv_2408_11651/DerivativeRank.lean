module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christoph Berkholz, Dietrich Kuske,
   Christian Schwarz, "Boolean basis, formula size, and number of modal operators",
   arXiv:2408.11651, https://arxiv.org/abs/2408.11651v2, DOI:
   https://doi.org/10.46298/lmcs-21(3:10)2025. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_11651.Defs
public import Papers.arxiv_2408_11651.Representations
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Log

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Positivity

/-!
# F-Derivatives, Rank Bounds, and Representation-Based Polynomial Translations

Formalization of `N_{F,G}`, `F`-derivatives `d_F(φ)`, `F`-rank `rank_F(φ)`, exponential rank
lower bounds, logarithmic-rank translation bounds, and polynomial translations from finite
`PL[G]`-representations over `classK`, under standard Lean axioms.

## Main declarations
* `Papers.arxiv_2408_11651.IsPureBasis`, `Papers.arxiv_2408_11651.InLinearFrag`,
  `Papers.arxiv_2408_11651.fOpCount`, `Papers.arxiv_2408_11651.fLeafCount`,
  `Papers.arxiv_2408_11651.maxFArity`
* `Papers.arxiv_2408_11651.derivTree`, `Papers.arxiv_2408_11651.derivSub`,
  `Papers.arxiv_2408_11651.derivStep`, `Papers.arxiv_2408_11651.derivIter`,
  `Papers.arxiv_2408_11651.fRank`
* `Papers.arxiv_2408_11651.two_pow_fRank_sub_one_le_fLeafCount`,
  `Papers.arxiv_2408_11651.two_pow_fRank_sub_one_le_fOpCount`,
  `Papers.arxiv_2408_11651.two_pow_fRank_sub_one_le_size`
* `Papers.arxiv_2408_11651.exists_equivIn_classK_size_le_pow_fRank`,
  `Papers.arxiv_2408_11651.hasKappaTranslations_of_representations_nat`,
  `Papers.arxiv_2408_11651.exists_equivIn_classK_size_le_real_logb`
* `Papers.arxiv_2408_11651.hasPolyTranslations_union_of_hasRepresentations`,
  `Papers.arxiv_2408_11651.hasPolyTranslations_of_hasRepresentations`

## Source correspondence & errata
* `final.tex` (`arXiv:2408.11651v2`), Section 3.1
  (`\label{SS-step1}`, lines 721–1180): Definitions 3.6–3.7 (`derivTree`, `fRank`), Lemma 3.8
  (`\label{thm:bound-rank@lem}`, 976–979), Lemma 3.9 (`\label{thm:@lem}`, 1021–1033), and
  Proposition 3.10 (`\label{thm:mon-poly-succinct@prop}`, 1149–1154).
* Errata: None.
-/

public section
universe w u u₁ u₂
namespace Papers.arxiv_2408_11651
open BooleanOp PointedKripke

/-! ### Pure-Basis Formulas, the Linear Fragment `N_{F,G}`, and Node Counts -/
section FragmentAndCounts
open ModalBasisFormula (size_dia size_app bindVar_app one_le_size)
variable {F G H : Set BooleanOp} {V : Type u} {V₁ : Type u₁} {V₂ : Type u₂}

/-- A formula lies in the pure `G`-basis if every Boolean node operator belongs to `G`. -/
def IsPureBasis (G : Set BooleanOp) {H : Set BooleanOp} {V : Type u} : ModalBasisFormula H V → Prop
  | .var _ => True | .dia φ => IsPureBasis G φ
  | .app f _ args => f ∈ G ∧ ∀ i, IsPureBasis G (args i)
@[simp, grind =] theorem isPureBasis_var (G : Set BooleanOp) (p : V) :
    IsPureBasis G (.var p : ModalBasisFormula H V) ↔ True := Iff.rfl
@[simp, grind =] theorem isPureBasis_dia (G : Set BooleanOp) (φ : ModalBasisFormula H V) :
    IsPureBasis G (.dia φ) ↔ IsPureBasis G φ := Iff.rfl
@[simp, grind =] theorem isPureBasis_app (G : Set BooleanOp) (f : BooleanOp) (hf : f ∈ H)
    (args : Fin f.arity → ModalBasisFormula H V) :
    IsPureBasis G (.app f hf args) ↔ f ∈ G ∧ ∀ i, IsPureBasis G (args i) := Iff.rfl
@[simp] theorem isPureBasis_mapVar (G : Set BooleanOp) (r : V₁ → V₂) (φ : ModalBasisFormula H V₁) :
    IsPureBasis G (φ.mapVar r) ↔ IsPureBasis G φ := by induction φ <;> simp_all
theorem isPureBasis_castLE_of_subset (hsub : G ⊆ H) (ψ : ModalBasisFormula G V) :
    IsPureBasis G (ψ.castLE hsub) := by induction ψ <;> simp_all
theorem isPureBasis_bindVar_iff (G : Set BooleanOp) {σ : V₁ → ModalBasisFormula H V₂}
    {φ : ModalBasisFormula H V₁} (hσ : ∀ p ∈ φ.vars, IsPureBasis G (σ p)) :
    IsPureBasis G (φ.bindVar σ) ↔ IsPureBasis G φ := by
  induction φ with
  | var p => simp [hσ p (Set.mem_singleton p)] | dia _ ih => exact ih hσ
  | app _ _ _ ih => simp [fun i ↦ ih i fun p hp ↦ hσ p (Set.mem_iUnion.mpr ⟨i, hp⟩)]

/-- Canonical conversion from a `IsPureBasis G` formula in `ML[H]` to `ML[G]`. -/
def toPureBasis {G H : Set BooleanOp} {V : Type u} :
    (φ : ModalBasisFormula H V) → IsPureBasis G φ → ModalBasisFormula G V
  | .var p, _ => .var p | .dia φ, h => .dia (toPureBasis φ h)
  | .app f _ a, h => .app f h.1 (fun i ↦ toPureBasis (a i) (h.2 i))
@[simp] theorem castLE_toPureBasis (hsub : G ⊆ H) (φ : ModalBasisFormula H V)
    (h : IsPureBasis G φ) : (toPureBasis φ h).castLE hsub = φ := by
  induction φ with
  | var _ => rfl | dia _ ih => simp [toPureBasis, ih h]
  | app _ _ _ ih => simp [toPureBasis, fun i ↦ ih i (h.2 i)]
@[simp] theorem size_toPureBasis (φ : ModalBasisFormula H V) (h : IsPureBasis G φ) :
    (toPureBasis φ h).size = φ.size := by
  induction φ with
  | var _ => rfl | dia _ ih => simp [toPureBasis, ih h]
  | app _ _ _ ih => simp [toPureBasis, fun i ↦ ih i (h.2 i)]
theorem isPureBasis_iff_exists_castLE {φ : ModalBasisFormula (F ∪ G) V} :
    IsPureBasis G φ ↔ ∃ ψ : ModalBasisFormula G V, ψ.castLE Set.subset_union_right = φ :=
  ⟨fun h ↦ ⟨_, castLE_toPureBasis _ φ h⟩, fun ⟨_, h⟩ ↦ h ▸ isPureBasis_castLE_of_subset _ _⟩

/-- Linear fragment `N_{F,G}`: at every `app f` with `f ∈ F`, ≤ 1 child fails `IsPureBasis G`. -/
def InLinearFrag (F G : Set BooleanOp) {H : Set BooleanOp} {V : Type u} :
    ModalBasisFormula H V → Prop
  | .var _ => True | .dia φ => InLinearFrag F G φ
  | .app f _ args => (∀ i, InLinearFrag F G (args i)) ∧
      (f ∈ F → ∀ i j : Fin f.arity, ¬ IsPureBasis G (args i) → ¬ IsPureBasis G (args j) → i = j)
@[simp, grind =] theorem inLinearFrag_var (F G : Set BooleanOp) (p : V) :
    InLinearFrag F G (.var p : ModalBasisFormula H V) ↔ True := Iff.rfl
@[simp, grind =] theorem inLinearFrag_dia (F G : Set BooleanOp) (φ : ModalBasisFormula H V) :
    InLinearFrag F G (.dia φ) ↔ InLinearFrag F G φ := Iff.rfl
@[simp, grind =] theorem inLinearFrag_app (F G : Set BooleanOp) (f : BooleanOp) (hf : f ∈ H)
    (args : Fin f.arity → ModalBasisFormula H V) : InLinearFrag F G (.app f hf args) ↔
      (∀ i, InLinearFrag F G (args i)) ∧ (f ∈ F → ∀ i j : Fin f.arity,
        ¬ IsPureBasis G (args i) → ¬ IsPureBasis G (args j) → i = j) := Iff.rfl
theorem IsPureBasis.inLinearFrag {φ : ModalBasisFormula H V} (h : IsPureBasis G φ) :
    InLinearFrag F G φ := by induction φ <;> simp_all
@[simp] theorem inLinearFrag_mapVar (F G : Set BooleanOp) (r : V₁ → V₂)
    (φ : ModalBasisFormula H V₁) :
    InLinearFrag F G (φ.mapVar r) ↔ InLinearFrag F G φ := by induction φ <;> simp_all
theorem inLinearFrag_bindVar_iff (F G : Set BooleanOp) {σ : V₁ → ModalBasisFormula H V₂}
    {φ : ModalBasisFormula H V₁} (hσ : ∀ p ∈ φ.vars, IsPureBasis G (σ p)) :
    InLinearFrag F G (φ.bindVar σ) ↔ InLinearFrag F G φ := by
  induction φ with
  | var p => simp [(hσ p (Set.mem_singleton p)).inLinearFrag] | dia _ ih => exact ih hσ
  | app _ _ _ ih =>
    have hσi (i) := fun p hp ↦ hσ p (Set.mem_iUnion.mpr ⟨i, hp⟩)
    simp [fun i ↦ ih i (hσi i), fun i ↦ isPureBasis_bindVar_iff G (hσi i)]

/-- Number of `app f` nodes in `φ` with `f ∈ F`. -/
noncomputable def fOpCount (F : Set BooleanOp) {H : Set BooleanOp} {V : Type u} :
    ModalBasisFormula H V → ℕ
  | .var _ => 0 | .dia φ => fOpCount F φ
  | .app f _ args => (by classical exact if f ∈ F then 1 else 0) + ∑ i, fOpCount F (args i)
@[simp, grind =] theorem fOpCount_var (F : Set BooleanOp) (p : V) :
    fOpCount F (.var p : ModalBasisFormula H V) = 0 := by simp [fOpCount]
@[simp, grind =] theorem fOpCount_dia (F : Set BooleanOp) (φ : ModalBasisFormula H V) :
    fOpCount F (.dia φ) = fOpCount F φ := by simp [fOpCount]
@[simp, grind =] theorem fOpCount_app (F : Set BooleanOp) (f : BooleanOp) (hf : f ∈ H)
    (args : Fin f.arity → ModalBasisFormula H V) : fOpCount F (.app f hf args) =
      (by classical exact if f ∈ F then 1 else 0) + ∑ i, fOpCount F (args i) := by
  classical simp [fOpCount]
@[simp] theorem fOpCount_mapVar (F : Set BooleanOp) (r : V₁ → V₂) (φ : ModalBasisFormula H V₁) :
    fOpCount F (φ.mapVar r) = fOpCount F φ := by classical induction φ <;> simp_all
theorem fOpCount_le_size (F : Set BooleanOp) (φ : ModalBasisFormula H V) :
    fOpCount F φ ≤ φ.size := by
  induction φ with
  | var _ => simp | dia _ ih => simp only [fOpCount_dia, size_dia]; omega
  | app _ _ _ ih =>
    have := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ ih i
    simp only [fOpCount_app, size_app]; split_ifs <;> omega

/-- Number of `F`-leaf subformulas (`app f hf args` with `f ∈ F`, all children pure `G`). -/
noncomputable def fLeafCount (F G : Set BooleanOp) {H : Set BooleanOp} {V : Type u} :
    ModalBasisFormula H V → ℕ
  | .var _ => 0 | .dia φ => fLeafCount F G φ
  | .app f _ args => (by classical exact if f ∈ F ∧ ∀ i, IsPureBasis G (args i) then 1 else 0) +
      ∑ i, fLeafCount F G (args i)
@[simp, grind =] theorem fLeafCount_var (F G : Set BooleanOp) (p : V) :
    fLeafCount F G (.var p : ModalBasisFormula H V) = 0 := by simp [fLeafCount]
@[simp, grind =] theorem fLeafCount_dia (F G : Set BooleanOp) (φ : ModalBasisFormula H V) :
    fLeafCount F G (.dia φ) = fLeafCount F G φ := by simp [fLeafCount]
@[simp, grind =] theorem fLeafCount_app (F G : Set BooleanOp) (f : BooleanOp) (hf : f ∈ H)
    (args : Fin f.arity → ModalBasisFormula H V) : fLeafCount F G (.app f hf args) =
      (by classical exact if f ∈ F ∧ ∀ i, IsPureBasis G (args i) then 1 else 0) +
      ∑ i, fLeafCount F G (args i) := by classical simp [fLeafCount]
@[simp] theorem fLeafCount_mapVar (F G : Set BooleanOp) (r : V₁ → V₂)
    (φ : ModalBasisFormula H V₁) : fLeafCount F G (φ.mapVar r) = fLeafCount F G φ := by
  classical induction φ <;> simp_all
theorem fLeafCount_eq_zero_of_isPureBasis (hdisj : Disjoint F G) {φ : ModalBasisFormula H V}
    (h : IsPureBasis G φ) : fLeafCount F G φ = 0 := by
  induction φ <;> simp_all [Set.disjoint_right.mp hdisj]
theorem one_le_fLeafCount_of_not_isPureBasis {φ : ModalBasisFormula (F ∪ G) V}
    (h : ¬ IsPureBasis G φ) : 1 ≤ fLeafCount F G φ := by
  induction φ with
  | var _ => exact absurd trivial h | dia _ ih => exact ih h
  | app f hf args ih =>
    classical
    by_cases hch : ∀ i, IsPureBasis G (args i)
    · simp [hf.resolve_right fun hfG ↦ h ⟨hfG, hch⟩, hch]
    · obtain ⟨i, hi⟩ := not_forall.mp hch; rw [fLeafCount_app]
      exact (ih i hi).trans ((Finset.single_le_sum (f := fun j ↦ fLeafCount F G (args j))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans (Nat.le_add_left _ _))

/-- Maximum arity `K_φ` of any `f ∈ F` occurring in `φ` (`0` if none occurs). -/
noncomputable def maxFArity (F : Set BooleanOp) {H : Set BooleanOp} {V : Type u} :
    ModalBasisFormula H V → ℕ
  | .var _ => 0 | .dia φ => maxFArity F φ
  | .app f _ args => max (by classical exact if f ∈ F then f.arity else 0)
      (Finset.univ.sup fun i ↦ maxFArity F (args i))
@[simp, grind =] theorem maxFArity_var (F : Set BooleanOp) (p : V) :
    maxFArity F (.var p : ModalBasisFormula H V) = 0 := by simp [maxFArity]
@[simp, grind =] theorem maxFArity_dia (F : Set BooleanOp) (φ : ModalBasisFormula H V) :
    maxFArity F (.dia φ) = maxFArity F φ := by simp [maxFArity]
@[simp, grind =] theorem maxFArity_app (F : Set BooleanOp) (f : BooleanOp) (hf : f ∈ H)
    (args : Fin f.arity → ModalBasisFormula H V) : maxFArity F (.app f hf args) =
      max (by classical exact if f ∈ F then f.arity else 0)
        (Finset.univ.sup fun i ↦ maxFArity F (args i)) := by classical simp [maxFArity]
@[simp] theorem maxFArity_mapVar (F : Set BooleanOp) (r : V₁ → V₂) (φ : ModalBasisFormula H V₁) :
    maxFArity F (φ.mapVar r) = maxFArity F φ := by classical induction φ <;> simp_all
theorem maxFArity_le_size (F : Set BooleanOp) (φ : ModalBasisFormula H V) :
    maxFArity F φ ≤ φ.size := by
  induction φ with
  | var _ => simp | dia _ ih => simp only [maxFArity_dia, size_dia]; omega
  | app f hf args ih =>
    rw [maxFArity_app, size_app]; refine max_le ?_ (Finset.sup_le fun i _ ↦ ?_)
    · split_ifs <;> [simpa using Nat.le_add_left_of_le (Finset.sum_le_sum (s := Finset.univ)
        fun i _ ↦ one_le_size (args i)); exact Nat.zero_le _]
    · exact (ih i).trans ((Finset.single_le_sum (f := fun j ↦ (args j).size)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans (Nat.le_add_left _ 1))
theorem maxFArity_eq_zero_of_isPureBasis (hdisj : Disjoint F G) {φ : ModalBasisFormula H V}
    (h : IsPureBasis G φ) : maxFArity F φ = 0 := by
  induction φ <;> simp_all [Set.disjoint_right.mp hdisj]
theorem maxFArity_bindVar_of_isPureBasis (hdisj : Disjoint F G) {σ : V₁ → ModalBasisFormula H V₂}
    {φ : ModalBasisFormula H V₁} (hσ : ∀ p ∈ φ.vars, IsPureBasis G (σ p)) :
    maxFArity F (φ.bindVar σ) = maxFArity F φ := by
  induction φ with
  | var p => simp [maxFArity_eq_zero_of_isPureBasis hdisj (hσ p (Set.mem_singleton p))]
  | dia _ ih => exact ih hσ
  | app _ _ _ ih => simp [fun i ↦ ih i fun p hp ↦ hσ p (Set.mem_iUnion.mpr ⟨i, hp⟩)]

end FragmentAndCounts

/-! ### `F`-Derivatives and `F`-Rank -/
section DerivativesAndRank
open ModalBasisFormula (size_dia size_app vars_dia vars_app vars_mapVar varCount_dia varCount_app
  varCount_eq_zero_iff mem_vars_iff_varCount_pos mapVar_app mapVar_comp bindVar_dia bindVar_app
  bindVar_congr)
variable {F G : Set BooleanOp} {V : Type u} {V₁ : Type u₁} {V₂ : Type u₂}

private lemma bindVar_mapVar {H : Set BooleanOp} (r : V₁ → V₂) (σ : V₂ → ModalBasisFormula H V)
    (φ : ModalBasisFormula H V₁) : (φ.mapVar r).bindVar σ = φ.bindVar (σ ∘ r) := by
  induction φ <;> simp_all [Function.comp_def]
private lemma mapVar_bindVar {H : Set BooleanOp} (σ : V₁ → ModalBasisFormula H V₂) (r : V₂ → V)
    (φ : ModalBasisFormula H V₁) : (φ.bindVar σ).mapVar r = φ.bindVar (fun p ↦ (σ p).mapVar r) := by
  induction φ <;> simp_all
private lemma varCount_mapVar_cons_ne {H : Set BooleanOp} (φ : ModalBasisFormula H (V ⊕ List ℕ))
    {k : ℕ} {q : List ℕ} (hq : ∀ r, q ≠ k :: r) :
    (φ.mapVar (Sum.map id (k :: ·))).varCount (Sum.inr q) = 0 := by
  rw [varCount_eq_zero_iff, vars_mapVar]; rintro ⟨_ | r, _, h⟩ <;> simp_all [eq_comm]
private lemma varCount_mapVar_cons_eq {H : Set BooleanOp} (φ : ModalBasisFormula H (V ⊕ List ℕ))
    (k : ℕ) (r : List ℕ) :
    (φ.mapVar (Sum.map id (k :: ·))).varCount (Sum.inr (k :: r)) = φ.varCount (Sum.inr r) := by
  induction φ with
  | var x => rcases x with _ | v <;> [simp; by_cases h : v = r <;> [subst h; skip] <;> simp [*]]
  | dia _ ih => exact ih | app _ _ _ ih => simp [ih]

/-- Canonical `F`-derivative `d_F(φ)` replacing maximal `(InLinearFrag F G ∧ ¬ IsPureBasis G)`
subformulas by distinct fresh path variables `Sum.inr path : V ⊕ List ℕ`. -/
noncomputable def derivTree (F G : Set BooleanOp) {V : Type u} :
    ModalBasisFormula (F ∪ G) V → ModalBasisFormula (F ∪ G) (V ⊕ List ℕ)
  | .var p => .var (Sum.inl p)
  | .dia φ => by
    classical
    exact if InLinearFrag F G (.dia φ) ∧ ¬ IsPureBasis G (.dia φ) then .var (Sum.inr [])
      else .dia ((derivTree F G φ).mapVar (Sum.map id (0 :: ·)))
  | .app f hf args => by
    classical
    exact if InLinearFrag F G (.app f hf args) ∧ ¬ IsPureBasis G (.app f hf args) then
      .var (Sum.inr [])
    else .app f hf fun i ↦ (derivTree F G (args i)).mapVar (Sum.map id (i.val :: ·))

/-- Companion substitution sending each fresh path variable `q` to the maximal
`(InLinearFrag F G ∧ ¬ IsPureBasis G)` subformula replaced at `q`. -/
noncomputable def derivSub (F G : Set BooleanOp) {V : Type u} :
    ModalBasisFormula (F ∪ G) V → List ℕ → ModalBasisFormula (F ∪ G) V
  | .var p, _ => .var p
  | .dia φ, q => by
    classical
    exact if InLinearFrag F G (.dia φ) ∧ ¬ IsPureBasis G (.dia φ) then .dia φ
      else match q with | 0 :: r => derivSub F G φ r | _ => .dia φ
  | .app f hf args, q => by
    classical
    exact if InLinearFrag F G (.app f hf args) ∧ ¬ IsPureBasis G (.app f hf args) then
      .app f hf args
    else match q with
      | k :: r => if hk : k < f.arity then derivSub F G (args ⟨k, hk⟩) r else .app f hf args
      | [] => .app f hf args

theorem varCount_derivTree_inr_le_one (φ : ModalBasisFormula (F ∪ G) V) (q : List ℕ) :
    (derivTree F G φ).varCount (Sum.inr q) ≤ 1 := by
  induction φ generalizing q with
  | var _ => simp [derivTree]
  | dia _ ih =>
    dsimp only [derivTree]; split_ifs; · by_cases hq : [] = q <;> simp [hq]
    · rcases q with _ | ⟨_ | _, r⟩ <;> first
        | exact (varCount_mapVar_cons_eq _ 0 r).le.trans (ih r)
        | (rw [varCount_dia, varCount_mapVar_cons_ne _ (by simp)]; simp)
  | app f _ _ ih =>
    dsimp only [derivTree]; split_ifs; · by_cases hq : [] = q <;> simp [hq]
    · rw [varCount_app]; rcases q with _ | ⟨k, r⟩
      · rw [Finset.sum_eq_zero fun _ _ ↦ varCount_mapVar_cons_ne _ (by simp)]; simp
      · by_cases hk : k < f.arity
        · rw [Finset.sum_eq_single ⟨k, hk⟩ (fun j _ hne ↦ varCount_mapVar_cons_ne _ fun _ h ↦
              hne (Fin.ext (List.cons.inj h).1.symm)) (fun h ↦ absurd (Finset.mem_univ _) h)]
          exact (varCount_mapVar_cons_eq _ k r).le.trans (ih ⟨k, hk⟩ r)
        · rw [Finset.sum_eq_zero fun j _ ↦ varCount_mapVar_cons_ne _ fun _ h ↦
            hk (by have := (List.cons.inj h).1; subst this; exact j.isLt)]; simp
theorem varCount_derivTree_inr_eq_one_of_mem {φ : ModalBasisFormula (F ∪ G) V} {q : List ℕ}
    (hq : Sum.inr q ∈ (derivTree F G φ).vars) : (derivTree F G φ).varCount (Sum.inr q) = 1 :=
  Nat.le_antisymm (varCount_derivTree_inr_le_one φ q) (mem_vars_iff_varCount_pos.mp hq)
theorem derivTree_bindVar_derivSub (φ : ModalBasisFormula (F ∪ G) V) :
    (derivTree F G φ).bindVar (Sum.elim .var (derivSub F G φ)) = φ := by
  classical
  induction φ with
  | var _ => rfl
  | dia φ ih =>
    dsimp only [derivTree]; split_ifs with hc; · simp [derivSub, hc]
    · simp only [bindVar_dia, bindVar_mapVar]; congr 1
      refine (bindVar_congr ?_).trans ih
      rintro (_ | r) _ <;> [rfl; (dsimp [derivSub]; split_ifs; rfl)]
  | app f hf args ih =>
    dsimp only [derivTree]; split_ifs with hc; · simp [derivSub, hc]
    · simp only [bindVar_app]; congr 1; funext i; rw [bindVar_mapVar]
      refine (bindVar_congr ?_).trans (ih i)
      rintro (_ | r) _; · rfl
      · dsimp [derivSub]; split_ifs with hlt <;> [rfl; exact absurd i.isLt hlt]
theorem derivSub_spec_of_mem {φ : ModalBasisFormula (F ∪ G) V} {q : List ℕ}
    (hq : Sum.inr q ∈ (derivTree F G φ).vars) :
    InLinearFrag F G (derivSub F G φ q) ∧ ¬ IsPureBasis G (derivSub F G φ q) ∧
      (derivSub F G φ q).size ≤ φ.size ∧ maxFArity F (derivSub F G φ q) ≤ maxFArity F φ := by
  classical
  induction φ generalizing q with
  | var _ => simp [derivTree] at hq
  | dia α ih =>
    dsimp only [derivTree] at hq; split_ifs at hq with hc
    · obtain rfl : q = [] := (by simpa using hq.symm); simp [derivSub, hc]
    · simp only [vars_dia, vars_mapVar, Set.mem_image] at hq
      obtain ⟨_ | r, hr, hEq⟩ := hq; · simp at hEq
      · obtain rfl : 0 :: r = q := (by simpa using hEq); obtain ⟨h1, h2, h3, h4⟩ := ih hr
        rw [show derivSub F G (.dia α) (0 :: r) = derivSub F G α r from by
          dsimp [derivSub]; split_ifs; rfl]
        exact ⟨h1, h2, h3.trans (by rw [size_dia]; omega), h4⟩
  | app f hf args ih =>
    dsimp only [derivTree] at hq; split_ifs at hq with hc
    · obtain rfl : q = [] := (by simpa using hq.symm); simp [derivSub, hc]
    · simp only [vars_app, Set.mem_iUnion, vars_mapVar, Set.mem_image] at hq
      obtain ⟨i, _ | r, hr, hEq⟩ := hq; · simp at hEq
      · obtain rfl : i.val :: r = q := (by simpa using hEq); obtain ⟨h1, h2, h3, h4⟩ := ih i hr
        rw [show derivSub F G (.app f hf args) (i.val :: r) = derivSub F G (args i) r from by
          dsimp [derivSub]; split_ifs with hlt <;> [rfl; exact absurd i.isLt hlt]]
        have := Finset.single_le_sum (f := fun j ↦ (args j).size)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
        exact ⟨h1, h2, by rw [size_app]; omega, h4.trans ((Finset.le_sup
          (f := fun j ↦ maxFArity F (args j)) (Finset.mem_univ i)).trans (le_max_right _ _))⟩
theorem maxFArity_derivTree_le (φ : ModalBasisFormula (F ∪ G) V) :
    maxFArity F (derivTree F G φ) ≤ maxFArity F φ := by
  induction φ with
  | var _ => simp [derivTree] | dia _ ih => dsimp only [derivTree]; split_ifs <;> simp [ih]
  | app _ _ args ih =>
    dsimp only [derivTree]; split_ifs; · simp
    · simp only [maxFArity_app, maxFArity_mapVar]
      exact max_le (le_max_left _ _) (Finset.sup_le fun i _ ↦ (ih i).trans
        ((Finset.le_sup (f := fun j ↦ maxFArity F (args j)) (Finset.mem_univ i)).trans
          (le_max_right _ _)))

private lemma derivTree_of_isPureBasis {φ : ModalBasisFormula (F ∪ G) V} (h : IsPureBasis G φ) :
    derivTree F G φ = φ.mapVar Sum.inl := by
  induction φ with
  | var _ => rfl
  | dia _ ih =>
    dsimp only [derivTree]
    split_ifs with hc <;> [exact absurd h hc.2; simp [ih h, Function.comp_def]]
  | app _ _ _ ih =>
    dsimp only [derivTree]; split_ifs with hc; · exact absurd h hc.2
    · simp [mapVar_app, fun i ↦ ih i (h.2 i), Function.comp_def]
private lemma mem_vars_of_inl_mem_vars_derivTree {φ : ModalBasisFormula (F ∪ G) V} {p : V}
    (hp : Sum.inl p ∈ (derivTree F G φ).vars) : p ∈ φ.vars := by
  induction φ with
  | var _ => simpa [derivTree] using hp
  | dia _ ih =>
    dsimp only [derivTree] at hp; split_ifs at hp; · simp at hp
    · simp only [vars_dia, vars_mapVar, Set.mem_image] at hp
      obtain ⟨_ | _, hx, hEq⟩ := hp <;>
        [exact ih (by simpa using (Sum.inl.inj hEq) ▸ hx); simp at hEq]
  | app _ _ _ ih =>
    dsimp only [derivTree] at hp; split_ifs at hp; · simp at hp
    · simp only [vars_app, Set.mem_iUnion, vars_mapVar, Set.mem_image] at hp
      obtain ⟨i, _ | _, hx, hEq⟩ := hp
      · exact Set.mem_iUnion.mpr ⟨i, ih i (by simpa using (Sum.inl.inj hEq) ▸ hx)⟩
      · simp at hEq
private lemma derivTree_bindVar_of_isPureBasis {φ : ModalBasisFormula (F ∪ G) V₁}
    {σ : V₁ → ModalBasisFormula (F ∪ G) V₂} (hσ : ∀ p ∈ φ.vars, IsPureBasis G (σ p)) :
    derivTree F G (φ.bindVar σ) = (derivTree F G φ).bindVar
      (Sum.elim (fun p ↦ (σ p).mapVar Sum.inl) (fun q ↦ .var (Sum.inr q))) := by
  induction φ with
  | var p => exact derivTree_of_isPureBasis (hσ p (Set.mem_singleton p))
  | dia α ih =>
    have hiff := and_congr (inLinearFrag_bindVar_iff F G (φ := .dia α) hσ)
      (not_congr (isPureBasis_bindVar_iff G hσ))
    dsimp only [bindVar_dia, derivTree] at hiff ⊢
    split_ifs with h1 h2 h2 <;> try first
      | rfl | exact absurd (hiff.mp h1) h2 | exact absurd (hiff.mpr h2) h1
    simp only [bindVar_dia, ih hσ, mapVar_bindVar, bindVar_mapVar]
    congr 2; ext x; cases x <;> simp [Function.comp_def]
  | app f hf args ih =>
    have hiff := and_congr (inLinearFrag_bindVar_iff F G (φ := .app f hf args) hσ)
      (not_congr (isPureBasis_bindVar_iff G hσ))
    dsimp only [bindVar_app, derivTree] at hiff ⊢
    split_ifs with h1 h2 h2 <;> try first
      | rfl | exact absurd (hiff.mp h1) h2 | exact absurd (hiff.mpr h2) h1
    simp only [bindVar_app]; congr 1; funext i
    rw [ih i fun p hp ↦ hσ p (Set.mem_iUnion.mpr ⟨i, hp⟩), mapVar_bindVar, bindVar_mapVar]
    congr 1; ext x; cases x <;> simp [Function.comp_def]

/-- Single derivative step on `V ⊕ List ℕ` encoding fresh variables as `Sum.inr (r :: path)`. -/
noncomputable def derivStep (F G : Set BooleanOp) {V : Type u} (r : ℕ)
    (φ : ModalBasisFormula (F ∪ G) (V ⊕ List ℕ)) : ModalBasisFormula (F ∪ G) (V ⊕ List ℕ) :=
  (derivTree F G φ).mapVar (Sum.elim id (fun p ↦ Sum.inr (r :: p)))
private lemma isPureBasis_derivTree_of_inLinearFrag {φ : ModalBasisFormula (F ∪ G) V}
    (h : InLinearFrag F G φ) : IsPureBasis G (derivTree F G φ) := by
  by_cases hp : IsPureBasis G φ
  · rw [derivTree_of_isPureBasis hp, isPureBasis_mapVar]; exact hp
  · cases φ with
    | var _ => exact absurd trivial hp
    | dia _ | app _ _ _ =>
      dsimp only [derivTree]; split_ifs with hc <;> [trivial; exact absurd ⟨h, hp⟩ hc]
private lemma isPureBasis_derivTree_iff (hdisj : Disjoint F G)
    (φ : ModalBasisFormula (F ∪ G) V) : IsPureBasis G (derivTree F G φ) ↔ InLinearFrag F G φ := by
  refine ⟨fun h ↦ ?_, isPureBasis_derivTree_of_inLinearFrag⟩
  induction φ with
  | var _ => trivial
  | dia _ ih =>
    dsimp only [derivTree] at h
    split_ifs at h with hc <;> [exact hc.1; exact ih (by simpa using h)]
  | app _ _ _ ih =>
    dsimp only [derivTree] at h; split_ifs at h with hc; · exact hc.1
    · simp only [isPureBasis_app, isPureBasis_mapVar] at h
      exact ⟨fun i ↦ ih i (h.2 i), fun hfF ↦ absurd h.1 (Set.disjoint_left.mp hdisj hfF)⟩
theorem isPureBasis_derivStep_iff (hdisj : Disjoint F G) (r : ℕ)
    (φ : ModalBasisFormula (F ∪ G) (V ⊕ List ℕ)) :
    IsPureBasis G (derivStep F G r φ) ↔ InLinearFrag F G φ := by
  unfold derivStep; rw [isPureBasis_mapVar]; exact isPureBasis_derivTree_iff hdisj φ

private lemma fOpCount_compl_eq_zero_iff {H : Set BooleanOp} (φ : ModalBasisFormula H V) :
    fOpCount Gᶜ φ = 0 ↔ IsPureBasis G φ := by
  induction φ with
  | var _ => simp | dia _ ih => exact ih
  | app _ _ _ ih =>
    classical
    simp [fOpCount_app, Nat.add_eq_zero_iff, Finset.sum_eq_zero_iff, ih]
private lemma fOpCount_compl_derivTree (φ : ModalBasisFormula (F ∪ G) V) :
    fOpCount Gᶜ (derivTree F G φ) ≤ fOpCount Gᶜ φ ∧
      (¬ IsPureBasis G φ → fOpCount Gᶜ (derivTree F G φ) < fOpCount Gᶜ φ) := by
  induction φ with
  | var _ => simp [derivTree]
  | dia α ih =>
    dsimp only [derivTree]; split_ifs
    · exact ⟨Nat.zero_le _, fun h ↦ Nat.pos_of_ne_zero (mt (fOpCount_compl_eq_zero_iff α).mp h)⟩
    · simpa using ih
  | app f hf args ih =>
    dsimp only [derivTree]; split_ifs with hc
    · exact ⟨Nat.zero_le _, fun h ↦ Nat.pos_of_ne_zero (mt (fOpCount_compl_eq_zero_iff _).mp h)⟩
    · simp only [fOpCount_app, fOpCount_mapVar]
      refine ⟨Nat.add_le_add_left (Finset.sum_le_sum fun i _ ↦ (ih i).1) _, fun h ↦ ?_⟩
      by_cases hch : ∀ i, IsPureBasis G (args i)
      · exact absurd ⟨⟨fun i ↦ (hch i).inLinearFrag, fun _ i _ hi _ ↦ absurd (hch i) hi⟩,
          fun hp ↦ h ⟨hp.1, hch⟩⟩ hc
      · obtain ⟨i₀, hi₀⟩ := not_forall.mp hch
        exact Nat.add_lt_add_left (Finset.sum_lt_sum (fun i _ ↦ (ih i).1)
          ⟨i₀, Finset.mem_univ i₀, (ih i₀).2 hi₀⟩) _
private lemma fLeafCount_le_fOpCount (F G : Set BooleanOp) {H : Set BooleanOp}
    (φ : ModalBasisFormula H V) : fLeafCount F G φ ≤ fOpCount F φ := by
  induction φ with
  | var _ => simp | dia _ ih => exact ih
  | app _ _ _ ih =>
    simp only [fLeafCount_app, fOpCount_app]
    have := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ ih i
    split_ifs with h1 h2 <;> [omega; exact absurd h1.1 h2; omega; omega]
private lemma fLeafCount_add_fOpCount_derivTree_le (hdisj : Disjoint F G)
    (φ : ModalBasisFormula (F ∪ G) V) :
    fLeafCount F G φ + fOpCount F (derivTree F G φ) ≤ fOpCount F φ := by
  induction φ with
  | var _ => simp [derivTree]
  | dia α ih =>
    dsimp only [derivTree]; split_ifs <;> [simpa using fLeafCount_le_fOpCount F G α; simpa using ih]
  | app f hf args ih =>
    dsimp only [derivTree]; split_ifs with hc
    · simpa using fLeafCount_le_fOpCount F G (.app f hf args)
    · have hnl : ¬ (f ∈ F ∧ ∀ i, IsPureBasis G (args i)) := fun ⟨hfF, hch⟩ ↦ hc
        ⟨⟨fun i ↦ (hch i).inLinearFrag, fun _ i _ hi _ ↦ absurd (hch i) hi⟩,
          fun hp ↦ Set.disjoint_left.mp hdisj hfF hp.1⟩
      simp only [fLeafCount_app, fOpCount_app, fOpCount_mapVar, hnl, ↓reduceIte, zero_add]
      have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ ih i
      rw [Finset.sum_add_distrib] at hsum; omega
theorem fOpCount_derivStep_lt (hdisj : Disjoint F G) (r : ℕ)
    {φ : ModalBasisFormula (F ∪ G) (V ⊕ List ℕ)} (h : ¬ IsPureBasis G φ) :
    fOpCount F (derivStep F G r φ) < fOpCount F φ := by
  unfold derivStep; rw [fOpCount_mapVar]
  have := one_le_fLeafCount_of_not_isPureBasis h
  have := fLeafCount_add_fOpCount_derivTree_le hdisj φ; omega
private lemma two_mul_fLeafCount_derivTree_le (hdisj : Disjoint F G)
    {φ : ModalBasisFormula (F ∪ G) V} (hnot : ¬ InLinearFrag F G φ) :
    2 * fLeafCount F G (derivTree F G φ) ≤ fLeafCount F G φ := by
  induction φ with
  | var _ => exact absurd trivial hnot
  | dia _ ih =>
    dsimp only [derivTree]; split_ifs with hc <;> [exact absurd hc.1 hnot; simpa using ih hnot]
  | app f hf args ih =>
    classical
    dsimp only [derivTree]; split_ifs with hc; · exact absurd hc.1 hnot
    · by_cases hch : ∀ i, InLinearFrag F G (args i)
      · have hfF : f ∈ F := by by_contra hfF; exact hnot ⟨hch, fun h ↦ absurd h hfF⟩
        obtain ⟨i, j, hij, hi, hj⟩ : ∃ i j : Fin f.arity,
            i ≠ j ∧ ¬ IsPureBasis G (args i) ∧ ¬ IsPureBasis G (args j) := by
          by_contra hn
          exact hnot ⟨hch, fun _ i j hi hj ↦ by_contra fun hij ↦ hn ⟨i, j, hij, hi, hj⟩⟩
        let d := fun k ↦ (derivTree F G (args k)).mapVar (Sum.map id (k.val :: ·))
        have hdp : ∀ k, IsPureBasis G (d k) :=
          fun k ↦ by simpa [d] using (isPureBasis_derivTree_iff hdisj _).mpr (hch k)
        have hdl : fLeafCount F G (.app f hf d) = 1 := by
          simp [fLeafCount_app, hfF, hdp, fun k ↦ fLeafCount_eq_zero_of_isPureBasis hdisj (hdp k)]
        rw [hdl, fLeafCount_app, ite_eq_right_iff.mpr fun hc' ↦ absurd (hc'.2 i) hi, zero_add]
        have := Finset.add_le_sum (f := fun k ↦ fLeafCount F G (args k))
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i) (Finset.mem_univ j) hij
        have := one_le_fLeafCount_of_not_isPureBasis hi
        have := one_le_fLeafCount_of_not_isPureBasis hj; omega
      · obtain ⟨i₀, hi₀⟩ := not_forall.mp hch
        have hnp : ¬ IsPureBasis G (args i₀) := fun hp ↦ hi₀ hp.inLinearFrag
        have hnd : ¬ IsPureBasis G ((derivTree F G (args i₀)).mapVar (Sum.map id (i₀.val :: ·))) :=
          fun hp ↦ hi₀ ((isPureBasis_derivTree_iff hdisj _).mp (by simpa using hp))
        rw [fLeafCount_app, fLeafCount_app, ite_eq_right_iff.mpr fun c ↦ absurd (c.2 i₀) hnd,
          ite_eq_right_iff.mpr fun c ↦ absurd (c.2 i₀) hnp, zero_add, zero_add, Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        by_cases hk : InLinearFrag F G (args k)
        · rw [fLeafCount_mapVar, fLeafCount_eq_zero_of_isPureBasis hdisj
            ((isPureBasis_derivTree_iff hdisj _).mpr hk), mul_zero]; exact Nat.zero_le _
        · simpa using ih k hk

/-- Iterated `F`-derivative `d_F^r(φ)` in `ML[F ∪ G](V ⊕ List ℕ)`. -/
noncomputable def derivIter (F G : Set BooleanOp) {V : Type u} :
    ℕ → ModalBasisFormula (F ∪ G) V → ModalBasisFormula (F ∪ G) (V ⊕ List ℕ)
  | 0, φ => φ.mapVar Sum.inl | r + 1, φ => derivStep F G r (derivIter F G r φ)
private lemma fOpCount_compl_derivIter_le_sub (F G : Set BooleanOp)
    (φ : ModalBasisFormula (F ∪ G) V) :
    ∀ r : ℕ, fOpCount Gᶜ (derivIter F G r φ) ≤ fOpCount Gᶜ φ - r
  | 0 => by simp [derivIter]
  | r + 1 => by
    have ih := fOpCount_compl_derivIter_le_sub F G φ r
    have hc := fOpCount_compl_derivTree (derivIter F G r φ)
    simp only [derivIter, derivStep, fOpCount_mapVar]
    by_cases hp : IsPureBasis G (derivIter F G r φ)
    · have := hc.1.trans ((fOpCount_compl_eq_zero_iff (G := G) _).mpr hp).le; omega
    · have := hc.2 hp; omega
theorem exists_isPureBasis_derivIter (F G : Set BooleanOp) (φ : ModalBasisFormula (F ∪ G) V) :
    ∃ r : ℕ, IsPureBasis G (derivIter F G r φ) :=
  ⟨fOpCount Gᶜ φ, (fOpCount_compl_eq_zero_iff _).mp
    (Nat.eq_zero_of_le_zero ((fOpCount_compl_derivIter_le_sub F G φ _).trans (Nat.sub_self _).le))⟩

/-- The `F`-rank `rank_F(φ)`: smallest `r` with `d_F^r(φ)` in `ML[G]`. -/
noncomputable def fRank (F G : Set BooleanOp) {V : Type u} (φ : ModalBasisFormula (F ∪ G) V) : ℕ :=
  by classical exact Nat.find (exists_isPureBasis_derivIter F G φ)
theorem isPureBasis_derivIter_fRank (F G : Set BooleanOp) (φ : ModalBasisFormula (F ∪ G) V) :
    IsPureBasis G (derivIter F G (fRank F G φ) φ) := by
  classical exact Nat.find_spec (exists_isPureBasis_derivIter F G φ)
theorem fRank_le_of_isPureBasis_derivIter {φ : ModalBasisFormula (F ∪ G) V} {r : ℕ}
    (h : IsPureBasis G (derivIter F G r φ)) : fRank F G φ ≤ r := by
  classical exact Nat.find_min' (exists_isPureBasis_derivIter F G φ) h
theorem fRank_eq_zero_iff {φ : ModalBasisFormula (F ∪ G) V} : fRank F G φ = 0 ↔ IsPureBasis G φ :=
  ⟨fun h ↦ by
      have hs := isPureBasis_derivIter_fRank F G φ; rwa [h, derivIter, isPureBasis_mapVar] at hs,
   fun h ↦ Nat.eq_zero_of_le_zero
     (fRank_le_of_isPureBasis_derivIter (r := 0) (by simpa [derivIter] using h))⟩
theorem fRank_pos_iff {φ : ModalBasisFormula (F ∪ G) V} : 0 < fRank F G φ ↔ ¬ IsPureBasis G φ :=
  Nat.pos_iff_ne_zero.trans fRank_eq_zero_iff.not
theorem fRank_eq_one_of_inLinearFrag {φ : ModalBasisFormula (F ∪ G) V}
    (hlin : InLinearFrag F G φ) (hnp : ¬ IsPureBasis G φ) : fRank F G φ = 1 := by
  have h1 := fRank_le_of_isPureBasis_derivIter (r := 1)
    (by simp only [derivIter, derivStep, isPureBasis_mapVar]
        exact isPureBasis_derivTree_of_inLinearFrag (by simpa using hlin))
  have := fRank_pos_iff.mpr hnp; omega
theorem fRank_eq_one_iff (hdisj : Disjoint F G) {φ : ModalBasisFormula (F ∪ G) V} :
    fRank F G φ = 1 ↔ InLinearFrag F G φ ∧ ¬ IsPureBasis G φ :=
  ⟨fun h ↦ ⟨(by have hs := isPureBasis_derivIter_fRank F G φ
                rwa [h, derivIter, derivIter, isPureBasis_derivStep_iff hdisj,
                  inLinearFrag_mapVar] at hs), fRank_pos_iff.mp (by omega)⟩,
   fun ⟨h1, h2⟩ ↦ fRank_eq_one_of_inLinearFrag h1 h2⟩
theorem two_le_fRank_iff (hdisj : Disjoint F G) {φ : ModalBasisFormula (F ∪ G) V} :
    2 ≤ fRank F G φ ↔ ¬ InLinearFrag F G φ := by
  refine ⟨fun h hlin ↦ ?_, fun hnot ↦ ?_⟩
  · by_cases hp : IsPureBasis G φ
    · rw [fRank_eq_zero_iff.mpr hp] at h; omega
    · rw [fRank_eq_one_of_inLinearFrag hlin hp] at h; omega
  · have h0 : fRank F G φ ≠ 0 := fun h ↦ hnot (fRank_eq_zero_iff.mp h).inLinearFrag
    have h1 : fRank F G φ ≠ 1 := fun h ↦ hnot ((fRank_eq_one_iff hdisj).mp h).1; omega

private noncomputable def shape {H : Set BooleanOp} {V : Type u} (φ : ModalBasisFormula H V) :
    ModalBasisFormula H PUnit.{1} := φ.mapVar (fun _ ↦ PUnit.unit)
private lemma shape_mapVar {H : Set BooleanOp} (r : V₁ → V₂) (φ : ModalBasisFormula H V₁) :
    shape (φ.mapVar r) = shape φ := by simp [shape, Function.comp_def]
private lemma isPureBasis_of_shape_eq {φ₁ : ModalBasisFormula (F ∪ G) V₁}
    {φ₂ : ModalBasisFormula (F ∪ G) V₂} (h : shape φ₁ = shape φ₂) :
    IsPureBasis G φ₁ ↔ IsPureBasis G φ₂ := by
  simpa [shape] using (congrArg (IsPureBasis G) h).to_iff
private lemma inLinearFrag_of_shape_eq {φ₁ : ModalBasisFormula (F ∪ G) V₁}
    {φ₂ : ModalBasisFormula (F ∪ G) V₂} (h : shape φ₁ = shape φ₂) :
    InLinearFrag F G φ₁ ↔ InLinearFrag F G φ₂ := by
  simpa [shape] using (congrArg (InLinearFrag F G) h).to_iff
private lemma shape_derivTree {φ₁ : ModalBasisFormula (F ∪ G) V₁}
    {φ₂ : ModalBasisFormula (F ∪ G) V₂} (h : shape φ₁ = shape φ₂) :
    shape (derivTree F G φ₁) = shape (derivTree F G φ₂) := by
  induction φ₁ generalizing φ₂ with
  | var _ => cases φ₂ <;> simp [shape, derivTree] at h ⊢
  | dia _ ih =>
    cases φ₂ <;> try (simp [shape] at h; done)
    have hc := and_congr (inLinearFrag_of_shape_eq h) (not_congr (isPureBasis_of_shape_eq h))
    dsimp only [derivTree]; split_ifs with h1 h2 h2 <;> try first
      | rfl | exact absurd (hc.mp h1) h2 | exact absurd (hc.mpr h2) h1
    simpa [shape, Function.comp_def] using ih (by simpa [shape] using h)
  | app _ _ _ ih =>
    cases φ₂ <;> try (simp [shape] at h; done)
    have hc := and_congr (inLinearFrag_of_shape_eq h) (not_congr (isPureBasis_of_shape_eq h))
    simp only [shape, mapVar_app, ModalBasisFormula.app.injEq] at h
    obtain ⟨rfl, ha⟩ := h; dsimp only [derivTree]
    split_ifs with h1 h2 h2 <;> try first
      | rfl | exact absurd (hc.mp h1) h2 | exact absurd (hc.mpr h2) h1
    simp only [shape, mapVar_app, mapVar_comp, ModalBasisFormula.app.injEq, heq_eq_eq, true_and]
    exact funext fun i ↦ by simpa [shape, Function.comp_def] using ih i (congrFun (eq_of_heq ha) i)
private lemma shape_derivIter (k : ℕ) {φ₁ : ModalBasisFormula (F ∪ G) V₁}
    {φ₂ : ModalBasisFormula (F ∪ G) V₂} (h : shape φ₁ = shape φ₂) :
    shape (derivIter F G k φ₁) = shape (derivIter F G k φ₂) := by
  induction k with
  | zero => simpa [derivIter, shape_mapVar] using h
  | succ _ ih => simp only [derivIter, derivStep, shape_mapVar]; exact shape_derivTree ih
private lemma fRank_eq_of_shape_eq {φ₁ : ModalBasisFormula (F ∪ G) V₁}
    {φ₂ : ModalBasisFormula (F ∪ G) V₂} (h : shape φ₁ = shape φ₂) :
    fRank F G φ₁ = fRank F G φ₂ :=
  le_antisymm
    (fRank_le_of_isPureBasis_derivIter ((isPureBasis_of_shape_eq (shape_derivIter _ h)).mpr
      (isPureBasis_derivIter_fRank F G φ₂)))
    (fRank_le_of_isPureBasis_derivIter ((isPureBasis_of_shape_eq (shape_derivIter _ h)).mp
      (isPureBasis_derivIter_fRank F G φ₁)))
@[simp] theorem fRank_mapVar (F G : Set BooleanOp) (r : V₁ → V₂)
    (φ : ModalBasisFormula (F ∪ G) V₁) : fRank F G (φ.mapVar r) = fRank F G φ :=
  fRank_eq_of_shape_eq (shape_mapVar r φ)
private lemma shape_derivIter_succ (r : ℕ) (ψ : ModalBasisFormula (F ∪ G) (V ⊕ List ℕ)) (k : ℕ) :
    shape (derivIter F G (k + 1) ψ) = shape (derivIter F G k (derivStep F G r ψ)) := by
  induction k with
  | zero => simp only [derivIter, derivStep, shape_mapVar]; exact shape_derivTree (shape_mapVar _ _)
  | succ _ ih => simp only [derivIter, derivStep, shape_mapVar]; exact shape_derivTree ih
theorem fRank_derivStep (r : ℕ) {ψ : ModalBasisFormula (F ∪ G) (V ⊕ List ℕ)}
    (h : ¬ IsPureBasis G ψ) : fRank F G (derivStep F G r ψ) + 1 = fRank F G ψ := by
  have h1 := fRank_le_of_isPureBasis_derivIter
    ((isPureBasis_of_shape_eq (shape_derivIter_succ r ψ _)).mpr (isPureBasis_derivIter_fRank F G _))
  have hpos := fRank_pos_iff.mpr h; have hspec := isPureBasis_derivIter_fRank F G ψ
  rw [show fRank F G ψ = (fRank F G ψ - 1) + 1 by omega] at hspec
  have h2 := fRank_le_of_isPureBasis_derivIter
    ((isPureBasis_of_shape_eq (shape_derivIter_succ r ψ _)).mp hspec); omega
theorem fRank_derivTree {φ : ModalBasisFormula (F ∪ G) V} (h : ¬ IsPureBasis G φ) :
    fRank F G (derivTree F G φ) + 1 = fRank F G φ := by
  have hsh : shape (derivTree F G φ) = shape (derivStep F G 0 (φ.mapVar Sum.inl)) := by
    simp only [derivStep, shape_mapVar]; exact shape_derivTree (shape_mapVar _ _).symm
  rw [fRank_eq_of_shape_eq hsh, fRank_derivStep 0 (by simpa using h), fRank_mapVar]
theorem fRank_bindVar {σ : V₁ → ModalBasisFormula (F ∪ G) V₂} {φ : ModalBasisFormula (F ∪ G) V₁}
    (hσ : ∀ p ∈ φ.vars, IsPureBasis G (σ p)) : fRank F G (φ.bindVar σ) = fRank F G φ := by
  suffices h : ∀ (n : ℕ) {W : Type u₁} {W₂ : Type u₂} (ψ : ModalBasisFormula (F ∪ G) W)
      (τ : W → ModalBasisFormula (F ∪ G) W₂), (∀ p ∈ ψ.vars, IsPureBasis G (τ p)) →
      fRank F G ψ = n → fRank F G (ψ.bindVar τ) = n from h (fRank F G φ) φ σ hσ rfl
  intro n; induction n with
  | zero =>
    intro _ _ ψ τ hτ hr; rw [fRank_eq_zero_iff] at hr ⊢; exact (isPureBasis_bindVar_iff G hτ).mpr hr
  | succ n ih =>
    intro _ _ ψ τ hτ hr; have hnp : ¬ IsPureBasis G ψ := fRank_pos_iff.mp (by omega)
    have hnp' : ¬ IsPureBasis G (ψ.bindVar τ) := by rwa [isPureBasis_bindVar_iff G hτ]
    rw [← fRank_derivTree hnp', derivTree_bindVar_of_isPureBasis hτ]
    have hdr := fRank_derivTree hnp
    exact congrArg (· + 1) (ih (derivTree F G ψ)
      (Sum.elim (fun p ↦ (τ p).mapVar Sum.inl) (fun q ↦ .var (Sum.inr q)))
      (fun
        | .inl p, hx => by simpa using hτ p (mem_vars_of_inl_mem_vars_derivTree hx)
        | .inr _, _ => by simp) (by omega))

end DerivativesAndRank

/-! ### Exponential Rank Lower Bounds -/
section RankBounds
variable {F G : Set BooleanOp} {V : Type u}

/-- If `Disjoint F G` and `1 ≤ fRank F G φ`, then `φ` has at least `2 ^ (fRank F G φ - 1)`
`F`-leaves. -/
theorem two_pow_fRank_sub_one_le_fLeafCount (hdisj : Disjoint F G)
    {φ : ModalBasisFormula (F ∪ G) V} (hpos : 1 ≤ fRank F G φ) :
    2 ^ (fRank F G φ - 1) ≤ fLeafCount F G φ := by
  obtain ⟨r, hr⟩ : ∃ r, fRank F G φ = r := ⟨_, rfl⟩
  induction r generalizing V φ with
  | zero => omega
  | succ k ih =>
    rcases k with _ | k
    · simpa [hr] using one_le_fLeafCount_of_not_isPureBasis (fRank_pos_iff.mp (by omega))
    · have hnot : ¬ InLinearFrag F G φ := (two_le_fRank_iff hdisj).mp (by omega)
      have := two_mul_fLeafCount_derivTree_le hdisj hnot
      have hdr := fRank_derivTree (fRank_pos_iff.mp (by omega : 0 < fRank F G φ))
      have hih := ih (φ := derivTree F G φ) (by omega) (by omega)
      rw [hr, Nat.add_sub_cancel, pow_succ']
      rw [show fRank F G (derivTree F G φ) - 1 = k by omega] at hih; omega

/-- For `Disjoint F G`, the `F`-operator count satisfies `2 ^ fRank F G φ - 1 ≤ fOpCount F φ`. -/
theorem two_pow_fRank_sub_one_le_fOpCount (hdisj : Disjoint F G)
    (φ : ModalBasisFormula (F ∪ G) V) : 2 ^ fRank F G φ - 1 ≤ fOpCount F φ := by
  obtain ⟨r, hr⟩ : ∃ r, fRank F G φ = r := ⟨_, rfl⟩
  induction r generalizing V φ with
  | zero => rw [hr]; simp
  | succ k ih =>
    have hdr := fRank_derivTree (fRank_pos_iff.mp (by omega : 0 < fRank F G φ))
    have h1 := ih (φ := derivTree F G φ) (by omega)
    have h2 := two_pow_fRank_sub_one_le_fLeafCount hdisj (by omega : 1 ≤ fRank F G φ)
    have h3 := fLeafCount_add_fOpCount_derivTree_le hdisj φ
    have := Nat.one_le_pow k 2 (by decide); rw [hr, Nat.add_sub_cancel] at h2
    rw [show fRank F G (derivTree F G φ) = k by omega] at h1; rw [hr, pow_succ']; omega

/-- For `Disjoint F G`, the syntax-tree size satisfies `2 ^ fRank F G φ - 1 ≤ φ.size`. -/
theorem two_pow_fRank_sub_one_le_size (hdisj : Disjoint F G) (φ : ModalBasisFormula (F ∪ G) V) :
    2 ^ fRank F G φ - 1 ≤ φ.size :=
  (two_pow_fRank_sub_one_le_fOpCount hdisj φ).trans (fOpCount_le_size F φ)

/-- Logarithmic rank bound `fRank F G φ ≤ 1 + Nat.log 2 φ.size` for disjoint `F, G`. -/
theorem fRank_le_one_add_log_size (hdisj : Disjoint F G) (φ : ModalBasisFormula (F ∪ G) V) :
    fRank F G φ ≤ 1 + Nat.log 2 φ.size := by
  have := two_pow_fRank_sub_one_le_size hdisj φ
  have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) φ.size
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (by rw [Nat.add_comm 1 _]; omega)

end RankBounds

/-! ### Logarithmic-Rank Size Bounds from Representations -/
section LogRankBounds
open ModalBasisFormula (size_dia size_app size_castLE ofProp_app bindVar_dia bindVar_app)
variable {F G : Set BooleanOp} {V : Type u}

private lemma equivIn_toPureBasis (𝒮 : Set (PointedKripke.{w, u} V))
    (φ : ModalBasisFormula (F ∪ G) V) (h : IsPureBasis G φ) : EquivIn 𝒮 φ (toPureBasis φ h) := by
  simpa using (EquivIn.refl 𝒮 (toPureBasis φ h)).castLE_left (F₂ := F ∪ G) Set.subset_union_right
private lemma equivIn_bindVar_hetero {H : Set BooleanOp} {V₁ : Type u₁} {V₂ : Type u₂}
    (𝒮 : Set (PointedKripke.{w, u₂} V₂)) (h𝒮 : IsWorldClosed 𝒮) (φ : ModalBasisFormula H V₁)
    {σ₁ σ₂ : V₁ → ModalBasisFormula H V₂} (hσ : ∀ p ∈ φ.vars, EquivIn 𝒮 (σ₁ p) (σ₂ p)) :
    EquivIn 𝒮 (φ.bindVar σ₁) (φ.bindVar σ₂) :=
  (equivIn_iff_forall_satisfiesAt h𝒮).mpr fun S hS v ↦ by
    simp only [satisfiesAt_bindVar]; exact satisfiesAt_withVal_congr S
      (fun p hp ↦ Set.ext fun w ↦ (equivIn_iff_forall_satisfiesAt h𝒮).mp (hσ p hp) S hS w) v
private lemma equivIn_ofProp_bindVar_app {f : BooleanOp} (hf : f ∈ F ∪ G)
    {ω : PropBasisFormula G (Fin f.arity)} (hsem : ω.semFun id = f.toFun)
    (β : Fin f.arity → ModalBasisFormula G V) (args : Fin f.arity → ModalBasisFormula (F ∪ G) V)
    (hβ : ∀ j, EquivIn (classK : Set (PointedKripke.{w, u} V)) (args j) (β j)) :
    EquivIn (classK : Set (PointedKripke.{w, u} V)) (.app f hf args)
      ((ModalBasisFormula.ofProp ω).bindVar β) := by
  classical
  rw [equivIn_iff_forall_satisfiesAt isWorldClosed_classK]; intro S hS v
  have hsub : ∀ j, S.SatisfiesAt v (args j) ↔ S.SatisfiesAt v (β j) := fun j ↦
    (equivIn_iff_forall_satisfiesAt isWorldClosed_classK).mp (hβ j) S hS v
  let S' : PointedKripke.{w, 0} (Fin f.arity) :=
    ⟨S.World, S.rel, fun p ↦ {w | S.SatisfiesAt w (β p)}, S.init⟩
  rw [satisfiesAt_bindVar]; change S.SatisfiesAt v (.app f hf args) ↔ S'.SatisfiesAt v (.ofProp ω)
  rw [satisfiesAt_ofProp, satisfiesAt_app]
  have hev := PropBasisFormula.eval_eq_semFun (φ := ω) Function.injective_id
    (Set.range_id ▸ Set.subset_univ _) (fun j ↦ decide (S.SatisfiesAt v (β j)))
  have hcon : ω.eval (fun j ↦ by classical exact decide (v ∈ S'.val j)) =
      ω.eval (fun j ↦ decide (S.SatisfiesAt v (β j))) :=
    congrArg ω.eval (funext fun j ↦ decide_eq_decide.mpr Iff.rfl)
  rw [hcon, hev, hsem]
  exact iff_of_eq (congrArg (f.toFun · = true) (funext fun j ↦ decide_eq_decide.mpr (hsub j)))
private lemma size_ofProp_bindVar_le {k : ℕ} (ω : PropBasisFormula G (Fin k))
    (β : Fin k → ModalBasisFormula G V) {i : Fin k} (hi : ω.varCount i ≤ 1) :
    ((ModalBasisFormula.ofProp ω).bindVar β).size ≤
      (β i).size + ω.size * (1 + ∑ j ∈ Finset.univ.erase i, (β j).size) := by
  set M := 1 + ∑ j ∈ Finset.univ.erase i, (β j).size
  suffices hgen : ∀ θ : PropBasisFormula G (Fin k),
      ((ModalBasisFormula.ofProp θ).bindVar β).size ≤ θ.varCount i * (β i).size + θ.size * M from
    (hgen ω).trans (Nat.add_le_add_right (by simpa using Nat.mul_le_mul_right (β i).size hi) _)
  intro θ; induction θ with
  | var q =>
    by_cases hqi : q = i
    · subst hqi; simp [PropBasisFormula.varCount_var_self]
    · simpa [PropBasisFormula.varCount_var_of_ne hqi, M] using (Finset.single_le_sum
        (f := fun j ↦ (β j).size) (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_erase.mpr ⟨hqi, Finset.mem_univ _⟩)).trans (Nat.le_add_left _ 1)
  | app _ _ _ ih =>
    have h1 := Nat.add_le_add_left (Finset.sum_le_sum (s := Finset.univ) fun s _ ↦ ih s) 1
    simp only [ofProp_app, bindVar_app, size_app, PropBasisFormula.varCount_app,
      PropBasisFormula.size_app, Finset.sum_add_distrib, ← Finset.sum_mul] at *
    rw [Nat.add_mul, Nat.one_mul] at *; omega

private lemma exists_equivIn_classK_of_inLinearFrag (hdisj : Disjoint F G)
    (hver : BooleanOp.verum ∈ G) (hfals : BooleanOp.falsum ∈ G)
    {κ : ℕ → ℕ} (hκ_mono : Monotone κ) (hκ_pos : 1 ≤ κ 0)
    (hrep : ∀ f ∈ F, ∀ i : Fin f.arity, ∃ ω : PropBasisFormula G (Fin f.arity),
      IsPLRepresentationAt G f i id ω ∧ ω.size ≤ κ f.arity)
    {φ : ModalBasisFormula (F ∪ G) V} (hlin : InLinearFrag F G φ) :
    ∃ ψ : ModalBasisFormula G V, EquivIn (classK : Set (PointedKripke.{w, u} V)) φ ψ ∧
      ψ.size ≤ κ (maxFArity F φ) * φ.size := by
  induction φ with
  | var p => exact ⟨.var p, EquivIn.refl _ (.var p), by simpa using hκ_pos⟩
  | dia α ih =>
    obtain ⟨β, heq, hsz⟩ := ih hlin; have := hκ_pos.trans (hκ_mono (Nat.zero_le (maxFArity F α)))
    exact ⟨.dia β, heq.dia isWorldClosed_classK, by
      simp only [size_dia, maxFArity_dia, Nat.mul_add, Nat.mul_one]; omega⟩
  | app f hf args ih =>
    classical
    have hargs := (inLinearFrag_app F G f hf args).mp hlin
    have hmar (j) : maxFArity F (args j) ≤ maxFArity F (.app f hf args) := by
      rw [maxFArity_app]
      exact (Finset.le_sup (f := fun i ↦ maxFArity F (args i)) (Finset.mem_univ j)).trans
        (le_max_right _ _)
    by_cases hfG : f ∈ G
    · choose β hβ_eq hβ_sz using fun i ↦ ih i (hargs.1 i)
      have := hκ_pos.trans (hκ_mono (Nat.zero_le (maxFArity F (.app f hf args))))
      have hsum : ∑ i, (β i).size ≤ κ (maxFArity F (.app f hf args)) * ∑ i, (args i).size := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ ↦
          (hβ_sz i).trans (Nat.mul_le_mul_right _ (hκ_mono (hmar i)))
      exact ⟨.app f hfG β, EquivIn.app isWorldClosed_classK hf hfG hβ_eq, by
        simp only [size_app, Nat.mul_add, Nat.mul_one]; omega⟩
    · have hfF : f ∈ F := hf.resolve_right hfG
      have hpos := BooleanOp.arity_pos_of_disjoint hdisj hver hfals hfF
      obtain ⟨i, hi_pure⟩ : ∃ i : Fin f.arity, ∀ j ≠ i, IsPureBasis G (args j) := by
        by_cases h : ∃ i, ¬ IsPureBasis G (args i)
        · obtain ⟨i, hi⟩ := h; exact ⟨i, fun j hji ↦ by_contra fun hj ↦ hji (hargs.2 hfF j i hj hi)⟩
        · push Not at h; exact ⟨⟨0, hpos⟩, fun j _ ↦ h j⟩
      obtain ⟨βi, hβi_eq, hβi_sz⟩ := ih i (hargs.1 i); obtain ⟨ω, hω_rep, hω_sz⟩ := hrep f hfF i
      let β : Fin f.arity → ModalBasisFormula G V :=
        fun j ↦ if hji : j = i then βi else toPureBasis (args j) (hi_pure j hji)
      refine ⟨(ModalBasisFormula.ofProp ω).bindVar β, equivIn_ofProp_bindVar_app hf hω_rep.2.2.1 β
        args (fun j ↦ by dsimp [β]; split_ifs with h <;>
          [exact h ▸ hβi_eq; exact equivIn_toPureBasis classK (args j) (hi_pure j h)]), ?_⟩
      have hβi_le : (β i).size ≤ κ (maxFArity F (.app f hf args)) * (args i).size := by
        simpa [β] using hβi_sz.trans (Nat.mul_le_mul_right _ (hκ_mono (hmar i)))
      have hω_le : ω.size ≤ κ (maxFArity F (.app f hf args)) :=
        hω_sz.trans (hκ_mono (by simp [maxFArity_app, hfF]))
      have hrest : ∑ j ∈ Finset.univ.erase i, (β j).size =
          ∑ j ∈ Finset.univ.erase i, (args j).size :=
        Finset.sum_congr rfl fun j hj ↦ by simp [β, Finset.ne_of_mem_erase hj]
      refine (size_ofProp_bindVar_le ω β (by simpa using hω_rep.2.2.2)).trans ?_
      rw [hrest]; refine (Nat.add_le_add hβi_le (Nat.mul_le_mul_right _ hω_le)).trans_eq ?_
      rw [size_app, ← Finset.add_sum_erase Finset.univ
        (fun j ↦ (args j).size) (Finset.mem_univ i)]; ring

private lemma size_bindVar_mul_le {H : Set BooleanOp} {V₁ : Type u₁} {V₂ : Type u₂}
    {γ : ModalBasisFormula H V₁} {σ₁ σ₂ : V₁ → ModalBasisFormula H V₂} {C : ℕ} (hC : 1 ≤ C)
    (hσ : ∀ x ∈ γ.vars, (σ₂ x).size ≤ C * (σ₁ x).size) :
    (γ.bindVar σ₂).size ≤ C * (γ.bindVar σ₁).size := by
  induction γ with
  | var x => exact hσ x (Set.mem_singleton x)
  | dia _ ih => simp only [bindVar_dia, size_dia, Nat.mul_add, Nat.mul_one]; have := ih hσ; omega
  | app _ _ _ ih =>
    simp only [bindVar_app, size_app, Nat.mul_add, Nat.mul_one, Finset.mul_sum]
    exact Nat.add_le_add hC
      (Finset.sum_le_sum fun i _ ↦ ih i fun x hx ↦ hσ x (Set.mem_iUnion.mpr ⟨i, hx⟩))

/-- Every `φ : ML[F ∪ G](V)` is `classK`-equivalent to a formula `ψ : ML[G](V)` of size at most
`κ (maxFArity F φ) ^ fRank F G φ * φ.size`. -/
theorem exists_equivIn_classK_size_le_pow_fRank (hdisj : Disjoint F G)
    (hver : BooleanOp.verum ∈ G) (hfals : BooleanOp.falsum ∈ G)
    {κ : ℕ → ℕ} (hκ_mono : Monotone κ) (hκ_pos : 1 ≤ κ 0)
    (hrep : ∀ f ∈ F, ∀ i : Fin f.arity, ∃ ω : PropBasisFormula G (Fin f.arity),
      IsPLRepresentationAt G f i id ω ∧ ω.size ≤ κ f.arity) (φ : ModalBasisFormula (F ∪ G) V) :
    ∃ ψ : ModalBasisFormula G V, EquivIn (classK : Set (PointedKripke.{w, u} V)) φ ψ ∧
      ψ.size ≤ κ (maxFArity F φ) ^ fRank F G φ * φ.size := by
  obtain ⟨r, hr⟩ : ∃ r, fRank F G φ = r := ⟨_, rfl⟩
  induction r generalizing φ with
  | zero =>
    have hp := fRank_eq_zero_iff.mp hr
    exact ⟨toPureBasis φ hp, equivIn_toPureBasis classK φ hp, by simp [hr]⟩
  | succ r ih =>
    rcases r with _ | k
    · simpa [hr] using exists_equivIn_classK_of_inLinearFrag hdisj hver hfals hκ_mono hκ_pos hrep
        ((fRank_eq_one_iff hdisj).mp hr).1
    · have hnp : ¬ IsPureBasis G φ := fRank_pos_iff.mp (by omega)
      set γ := derivTree F G φ
      have hγ_rank : fRank F G γ = k + 1 := by
        have := fRank_derivTree hnp; change fRank F G γ + 1 = fRank F G φ at this; omega
      have hβ : ∀ q : List ℕ, ∃ βq : ModalBasisFormula G V, Sum.inr q ∈ γ.vars →
          EquivIn (classK : Set (PointedKripke.{w, u} V)) (derivSub F G φ q) βq ∧
          βq.size ≤ κ (maxFArity F φ) * (derivSub F G φ q).size := fun q ↦ by
        by_cases hq : Sum.inr q ∈ γ.vars
        · obtain ⟨βq, heq, hsz⟩ := exists_equivIn_classK_of_inLinearFrag hdisj hver hfals hκ_mono
            hκ_pos hrep (derivSub_spec_of_mem hq).1
          exact ⟨βq, fun _ ↦ ⟨heq, hsz.trans (Nat.mul_le_mul_right _
            (hκ_mono (derivSub_spec_of_mem hq).2.2.2))⟩⟩
        · exact ⟨.verum hver, (absurd · hq)⟩
      choose β hβ using hβ
      let σ := Sum.elim (ModalBasisFormula.var (F := F ∪ G)) fun q ↦
        (β q).castLE Set.subset_union_right
      let ψ₀ := γ.bindVar σ
      have hσ : ∀ x ∈ γ.vars, IsPureBasis G (σ x) := by
        rintro (_ | _) _ <;> [simp [σ]; exact isPureBasis_castLE_of_subset _ _]
      have hC1 := hκ_pos.trans (hκ_mono (Nat.zero_le (maxFArity F φ)))
      have hψ₀_rank : fRank F G ψ₀ = k + 1 := by rw [fRank_bindVar hσ, hγ_rank]
      obtain ⟨ψ, hψ_eq, hψ_sz⟩ := ih ψ₀ hψ₀_rank
      have hmar := (maxFArity_bindVar_of_isPureBasis hdisj hσ).trans_le (maxFArity_derivTree_le φ)
      have hψ₀_eq : EquivIn (classK : Set (PointedKripke.{w, u} V)) φ ψ₀ := by
        rw [← derivTree_bindVar_derivSub φ]
        exact equivIn_bindVar_hetero classK isWorldClosed_classK γ fun
          | .inl _, _ => EquivIn.refl classK _
          | .inr q, hx => ((hβ q hx).1).castLE_right Set.subset_union_right
      have hψ₀_sz : ψ₀.size ≤ κ (maxFArity F φ) * φ.size := by
        have hb := size_bindVar_mul_le (γ := γ) (σ₁ := Sum.elim .var (derivSub F G φ))
          (σ₂ := σ) hC1 fun
            | .inl _, _ => by simpa [σ] using hC1
            | .inr q, hx => by simpa [σ] using (hβ q hx).2
        rwa [derivTree_bindVar_derivSub] at hb
      refine ⟨ψ, hψ₀_eq.trans hψ_eq, ?_⟩
      calc ψ.size ≤ κ (maxFArity F ψ₀) ^ (k + 1) * ψ₀.size := by rwa [← hψ₀_rank]
        _ ≤ κ (maxFArity F φ) ^ (k + 1) * (κ (maxFArity F φ) * φ.size) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left (hκ_mono hmar) _) hψ₀_sz
        _ = κ (maxFArity F φ) ^ fRank F G φ * φ.size := by rw [hr, pow_succ']; ring

/-- `ML[F ∪ G]` has `(n ↦ κ n ^ (1 + Nat.log 2 n) * n)`-translations in `ML[G]` over `classK`. -/
theorem hasKappaTranslations_of_representations_nat (V : Type u) (hdisj : Disjoint F G)
    (hver : BooleanOp.verum ∈ G) (hfals : BooleanOp.falsum ∈ G)
    {κ : ℕ → ℕ} (hκ_mono : Monotone κ) (hκ_pos : 1 ≤ κ 0)
    (hrep : ∀ f ∈ F, ∀ i : Fin f.arity, ∃ ω : PropBasisFormula G (Fin f.arity),
      IsPLRepresentationAt G f i id ω ∧ ω.size ≤ κ f.arity) :
    HasKappaTranslations V (classK : Set (PointedKripke.{w, u} V)) (F ∪ G) G
      (fun n ↦ κ n ^ (1 + Nat.log 2 n) * n) := by
  rw [hasKappaTranslations_iff]; intro φ
  obtain ⟨ψ, heq, hsz⟩ := exists_equivIn_classK_size_le_pow_fRank hdisj hver hfals hκ_mono hκ_pos
    hrep φ
  exact ⟨ψ, heq, hsz.trans (Nat.mul_le_mul_right _ ((Nat.pow_le_pow_right (hκ_pos.trans
    (hκ_mono (Nat.zero_le _))) (fRank_le_one_add_log_size hdisj φ)).trans
    (Nat.pow_le_pow_left (hκ_mono (maxFArity_le_size F φ)) _)))⟩

/-- Every `φ : ML[F ∪ G](V)` is `classK`-equivalent to some `ψ : ML[G](V)` with
`(ψ.size : ℝ) ≤ (κ φ.size : ℝ) ^ (1 + Real.logb 2 (φ.size : ℝ)) * φ.size`. -/
theorem exists_equivIn_classK_size_le_real_logb (hdisj : Disjoint F G)
    (hver : BooleanOp.verum ∈ G) (hfals : BooleanOp.falsum ∈ G)
    {κ : ℕ → ℕ} (hκ_mono : Monotone κ) (hκ_pos : 1 ≤ κ 0)
    (hrep : ∀ f ∈ F, ∀ i : Fin f.arity, ∃ ω : PropBasisFormula G (Fin f.arity),
      IsPLRepresentationAt G f i id ω ∧ ω.size ≤ κ f.arity) (φ : ModalBasisFormula (F ∪ G) V) :
    ∃ ψ : ModalBasisFormula G V, EquivIn (classK : Set (PointedKripke.{w, u} V)) φ ψ ∧
      (ψ.size : ℝ) ≤ (κ φ.size : ℝ) ^ (1 + Real.logb 2 (φ.size : ℝ)) * (φ.size : ℝ) := by
  obtain ⟨ψ, heq, hsz⟩ := exists_equivIn_classK_size_le_pow_fRank hdisj hver hfals hκ_mono hκ_pos
    hrep φ
  have hφ_pos : (0 : ℝ) < (φ.size : ℝ) := by exact_mod_cast φ.size_pos
  have h2r : (2 : ℝ) ^ (fRank F G φ : ℝ) ≤ (2 : ℝ) ^ (1 + Real.logb 2 (φ.size : ℝ)) := by
    rw [Real.rpow_add (by norm_num), Real.rpow_one,
      Real.rpow_logb (by norm_num) (by norm_num) hφ_pos, Real.rpow_natCast]
    exact_mod_cast (show 2 ^ fRank F G φ ≤ 2 * φ.size by
      have := two_pow_fRank_sub_one_le_size hdisj φ; have := φ.one_le_size; omega)
  refine ⟨ψ, heq, (show (ψ.size : ℝ) ≤ (κ (maxFArity F φ) : ℝ) ^ fRank F G φ * (φ.size : ℝ)
    from by exact_mod_cast hsz).trans (mul_le_mul_of_nonneg_right ?_ hφ_pos.le)⟩
  calc (κ (maxFArity F φ) : ℝ) ^ fRank F G φ
      ≤ (κ φ.size : ℝ) ^ (fRank F G φ : ℝ) := by
        rw [Real.rpow_natCast]
        exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hκ_mono (maxFArity_le_size F φ)) _
    _ ≤ (κ φ.size : ℝ) ^ (1 + Real.logb 2 (φ.size : ℝ)) := Real.rpow_le_rpow_of_exponent_le
        (by exact_mod_cast hκ_pos.trans (hκ_mono (Nat.zero_le φ.size)))
        ((Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).mp h2r)

end LogRankBounds

/-! ### Polynomial Translations from Finite Representation Bases -/
section PolyTranslations
open PropBasisFormula (mapVar_comp mapVar_congr mapVar_id size_mapVar semFun_apply tupleVal
  tupleVal_apply eval_mapVar varCount_mapVar_of_injective)

/-- Pull back a `PL[G]`-representation on an injective tuple `p : Fin f.arity → V` to the
canonical tuple `id : Fin f.arity → Fin f.arity`, preserving formula size. -/
theorem exists_fin_representation_of_isPLRepresentationAt {V : Type u} {G : Set BooleanOp}
    {f : BooleanOp} {i : Fin f.arity} {p : Fin f.arity → V} {ω₀ : PropBasisFormula G V}
    (h₀ : IsPLRepresentationAt G f i p ω₀) :
    ∃ ω : PropBasisFormula G (Fin f.arity),
      IsPLRepresentationAt G f i id ω ∧ ω.size = ω₀.size := by
  classical
  rcases isPLRepresentationAt_iff.mp h₀ with ⟨hp, hvars, hsem, hcnt⟩
  let ω := ω₀.mapVar (fun q ↦ if h : ∃ j, p j = q then h.choose else i)
  have hback : ω.mapVar p = ω₀ := by
    rw [mapVar_comp]; refine (mapVar_congr fun q hq ↦ ?_).trans (mapVar_id ω₀)
    obtain ⟨j, rfl⟩ := hvars hq; simp only [Function.comp_apply, id_eq]
    split_ifs with hex <;> [exact hex.choose_spec; exact absurd ⟨j, rfl⟩ hex]
  refine ⟨ω, isPLRepresentationAt_iff.mpr ⟨Function.injective_id, Set.range_id ▸ Set.subset_univ _,
      funext fun a ↦ ?_, ?_⟩, size_mapVar _ _⟩
  · rw [semFun_apply, show tupleVal id a = tupleVal p a ∘ p from funext fun j ↦
      (tupleVal_apply Function.injective_id a j).trans (tupleVal_apply hp a j).symm,
      ← eval_mapVar, hback, ← semFun_apply, hsem]
  · change ω.varCount i ≤ 1; rwa [← varCount_mapVar_of_injective hp i ω, hback]

/-- If `F` is finite, has `PL[G]`-representations over an infinite variable type `V`, and
`verum, falsum ∈ G`, then `ML[F ∪ G]` has polynomial translations in `ML[G]`. -/
theorem hasPolyTranslations_union_of_hasRepresentations (V : Type u) [Infinite V]
    {F G : Set BooleanOp} (hF : F.Finite) (hrep : HasRepresentations V F G)
    (hver : BooleanOp.verum ∈ G) (hfals : BooleanOp.falsum ∈ G) :
    HasPolyTranslations V (classK : Set (PointedKripke.{w, u} V)) (F ∪ G) G := by
  let F' := F \ G; have hdisj : Disjoint F' G := disjoint_sdiff_self_left
  have hfin : ∀ f ∈ F', ∀ i : Fin f.arity,
      ∃ ω : PropBasisFormula G (Fin f.arity), IsPLRepresentationAt G f i id ω := fun f hf i ↦ by
    obtain ⟨ω₀, hω₀⟩ := hrep.diff f hf (BooleanOp.arity_pos_of_disjoint hdisj hver hfals hf) i
      (fun j ↦ Infinite.natEmbedding V j.val)
      ((Infinite.natEmbedding V).injective.comp Fin.val_injective)
    exact ⟨_, (exists_fin_representation_of_isPLRepresentationAt hω₀).choose_spec.1⟩
  choose ω_fam hω_fam using hfin; let _ : Fintype F' := hF.sdiff.fintype
  let c : ℕ := 1 + Finset.univ.sup fun x : (f : F') × Fin f.1.arity ↦ (ω_fam x.1.1 x.1.2 x.2).size
  have hc1 : 1 ≤ c := Nat.le_add_right 1 _; set d : ℕ := Nat.log 2 c + 1
  have hcd : c ≤ 2 ^ d := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) c).le
  refine (HasPolyTranslations.of_exists_mul_pow
    (F := F' ∪ G) (c := c) (d := d + 1) ?_).mono_left fun x hx ↦
    hx.elim (fun hxF ↦ by by_cases h : x ∈ G <;> [exact Or.inr h; exact Or.inl ⟨hxF, h⟩]) Or.inr
  rw [hasKappaTranslations_iff]; intro φ
  obtain ⟨ψ, heq, hsz⟩ := exists_equivIn_classK_size_le_pow_fRank hdisj hver hfals
    (κ := fun _ ↦ c) monotone_const hc1 (fun f hf i ↦ ⟨ω_fam f hf i, hω_fam f hf i,
      (Finset.le_sup (f := fun x : (f : F') × Fin f.1.arity ↦ (ω_fam x.1.1 x.1.2 x.2).size)
        (Finset.mem_univ ⟨⟨f, hf⟩, i⟩)).trans (Nat.le_add_left _ 1)⟩) φ
  refine ⟨ψ, heq, hsz.trans ?_⟩
  have hpow : c ^ fRank F' G φ ≤ c * φ.size ^ d := by
    rcases hr : fRank F' G φ with _ | k
    · simpa using Nat.mul_le_mul hc1 (Nat.one_le_pow d _ φ.one_le_size)
    · have := two_pow_fRank_sub_one_le_size hdisj φ; have := Nat.one_le_pow k 2 (by decide)
      have h2k : 2 ^ k ≤ φ.size := by rw [hr, pow_succ'] at *; omega
      calc c ^ (k + 1) = c * c ^ k := pow_succ' c k
        _ ≤ c * (2 ^ d) ^ k := Nat.mul_le_mul_left c (Nat.pow_le_pow_left hcd k)
        _ = c * (2 ^ k) ^ d := by rw [← pow_mul, Nat.mul_comm d k, pow_mul]
        _ ≤ c * φ.size ^ d := Nat.mul_le_mul_left c (Nat.pow_le_pow_left h2k d)
  exact (Nat.mul_le_mul_right φ.size hpow).trans_eq (by rw [mul_assoc, ← pow_succ])

/-- If `F` is finite, has `PL[G]`-representations over an infinite variable type `V`, and
`verum, falsum ∈ G`, then `ML[F]` has polynomial translations in `ML[G]`. -/
theorem hasPolyTranslations_of_hasRepresentations (V : Type u) [Infinite V]
    {F G : Set BooleanOp} (hF : F.Finite) (hrep : HasRepresentations V F G)
    (hver : BooleanOp.verum ∈ G) (hfals : BooleanOp.falsum ∈ G) :
    HasPolyTranslations V (classK : Set (PointedKripke.{w, u} V)) F G :=
  (hasPolyTranslations_union_of_hasRepresentations V hF hrep hver hfals).mono_left
    Set.subset_union_left

/-- `ML[{maj} ∪ deMorganBasis]` has polynomial translations in `ML[deMorganBasis]` over `classK`.
-/
theorem hasPolyTranslations_deMorgan_union_maj (V : Type u) [Infinite V] :
    HasPolyTranslations V (classK : Set (PointedKripke.{w, u} V))
      ({maj} ∪ deMorganBasis) deMorganBasis := by
  refine hasPolyTranslations_union_of_hasRepresentations V (Set.finite_singleton maj) ?_
    verum_mem_deMorganBasis falsum_mem_deMorganBasis
  refine (hasRepresentations_maj_conj_disj V).mono_right ?_
  rintro g (rfl | rfl) <;> simp [conj_mem_deMorganBasis, disj_mem_deMorganBasis]

end PolyTranslations
end Papers.arxiv_2408_11651
