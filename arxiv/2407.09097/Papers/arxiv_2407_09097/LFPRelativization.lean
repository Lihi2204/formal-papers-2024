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

public import Papers.arxiv_2407_09097.OrderedCSP
public import CslibFrontier.Logics.FirstOrder.Ordered.LeastFixedPoint
public import CslibFrontier.Logics.FirstOrder.Operator.Definability.Polarity
import CslibFrontier.Logics.FirstOrder.Operator.LeastFixedPoint.Definability
import Mathlib.Tactic.FinCases

/-!
# `FO(LFP)` Relation-Variable Renaming and Subdomain Relativization

This module proves `definable_empty_to_polarity` and `lfpDefinable_subset_relativize`: any
`FO(LFP)`-definable ordered query over `L_tgt` can be relativized to a uniformly
`FO(LFP)`-definable parameterized subdomain `P M p ⊆ M` of cardinality at least `2` (including
canonical `0`, `1`, `max`, `≤`, and `BIT` via an `FO(LFP)`-definable subdomain rank relation).
-/

public section

namespace Papers.arxiv_2407_09097

open FirstOrder Language Structure Finset
open Cslib.Logic Cslib.Logic.FO Cslib.Logic.FO.Ordered

/-! ### Relation-Variable Renaming and Subdomain Relativization in `FO(LFP)` -/

section LFPRelativization

private def liftRelMap {Γ₁ Γ₂ : List ℕ} (f : ∀ {k}, Operator.RelVar Γ₁ k → Operator.RelVar Γ₂ k) :
    (Δ : List ℕ) → ∀ {k}, Operator.RelVar (Δ ++ Γ₁) k → Operator.RelVar (Δ ++ Γ₂) k
  | [], _, r => f r
  | _ :: _, _, .here => .here
  | _ :: Δ, _, .there r => .there (liftRelMap f Δ r)

private theorem liftRelMap_split {Γ₁ Γ₂ : List ℕ}
    (f : ∀ {k}, Operator.RelVar Γ₁ k → Operator.RelVar Γ₂ k) (Δ : List ℕ) {k : ℕ}
    (r : Operator.RelVar (Δ ++ Γ₁) k) :
    (liftRelMap f Δ r).split Δ = Sum.map id (fun r' ↦ f r') (r.split Δ) := by
  induction Δ with
  | nil => rfl
  | cons _ Δ ih =>
    cases r with
    | here => rfl
    | there r =>
      simp only [liftRelMap, Operator.RelVar.split, ih]
      cases r.split Δ <;> rfl

private def mapRelVar {L : Language.{0, 0}} {O : Type} {shape : O → Operator.Shape}
    {Γ₁ Γ₂ : List ℕ} (f : ∀ {k}, Operator.RelVar Γ₁ k → Operator.RelVar Γ₂ k) :
    {α : Type} → Operator.Formula L shape Γ₁ α → Operator.Formula L shape Γ₂ α
  | _, .ofFO φ => .ofFO φ
  | _, .rel r args => .rel (f r) args
  | _, .neg φ => .neg (mapRelVar f φ)
  | _, .conj φ ψ => .conj (mapRelVar f φ) (mapRelVar f ψ)
  | _, .ex φ => .ex (mapRelVar f φ)
  | _, .op o body args =>
    .op o (fun i ↦ mapRelVar (liftRelMap f ((shape o).binder i).relations) (body i)) args

private theorem checkPolarity_mapRelVar {L : Language.{0, 0}} {O : Type}
    {shape : O → Operator.Shape}
    (variance : Operator.Variances shape) {Γ₁ Γ₂ : List ℕ}
    (f : ∀ {k}, Operator.RelVar Γ₁ k → Operator.RelVar Γ₂ k)
    {α : Type} (φ : Operator.Formula L shape Γ₁ α) (sign : Bool) (mark : Operator.Marking Γ₂) :
    (mapRelVar f φ).checkPolarity variance sign mark =
      φ.checkPolarity variance sign (fun {_} r ↦ mark (f r)) := by
  induction φ generalizing Γ₂ sign with
  | ofFO _ => rfl
  | rel _ _ => rfl
  | neg _ ih => exact ih f (!sign) mark
  | conj _ _ ih₁ ih₂ => simp only [mapRelVar, Operator.Formula.checkPolarity, ih₁, ih₂]
  | ex _ ih => exact ih f sign mark
  | op o body args ih =>
    simp only [mapRelVar, Operator.Formula.checkPolarity]
    have houter : ∀ i : Fin (shape o).slots,
        (fun {k} (r : Operator.RelVar (((shape o).binder i).relations ++ _) k) ↦
          mark.outer ((shape o).binder i).relations
            (liftRelMap f ((shape o).binder i).relations r)) =
          @Operator.Marking.outer _ ((shape o).binder i).relations (fun {_} r ↦ mark (f r)) := by
      intro i; funext k r
      simp only [Operator.Marking.outer, liftRelMap_split]
      cases r.split ((shape o).binder i).relations <;> rfl
    congr 1; apply propext; refine forall_congr' fun i ↦ ?_
    cases variance o i <;> simp only [ih, houter]

private theorem wellFormed_mapRelVar {L : Language.{0, 0}} {O : Type} {shape : O → Operator.Shape}
    (policy : Operator.Policy shape) {Γ₁ Γ₂ : List ℕ}
    (f : ∀ {k}, Operator.RelVar Γ₁ k → Operator.RelVar Γ₂ k)
    {α : Type} (φ : Operator.Formula L shape Γ₁ α) :
    (mapRelVar f φ).wellFormed policy = φ.wellFormed policy := by
  induction φ generalizing Γ₂ with
  | ofFO _ => rfl
  | rel _ _ => rfl
  | neg _ ih => exact ih f
  | conj _ _ ih₁ ih₂ => simp only [mapRelVar, Operator.Formula.wellFormed, ih₁, ih₂]
  | ex _ ih => exact ih f
  | op o body args ih =>
    simp only [mapRelVar, Operator.Formula.wellFormed]
    have hinner : ∀ i : Fin (shape o).slots,
        (fun {k} (r : Operator.RelVar (((shape o).binder i).relations ++ _) k) ↦
          Operator.Marking.inner (policy.positive o i)
            (liftRelMap f ((shape o).binder i).relations r)) =
          @Operator.Marking.inner _ _ (policy.positive o i) := by
      intro i; funext k r
      simp only [Operator.Marking.inner, liftRelMap_split]
      cases r.split ((shape o).binder i).relations <;> rfl
    congr 1; apply propext; refine forall_congr' fun i ↦ ?_
    simp only [ih, checkPolarity_mapRelVar, hinner]

private theorem realize_mapRelVar {L : Language.{0, 0}} {O : Type} {shape : O → Operator.Shape}
    {M : Type} [L.Structure M] (I : Operator.Interpretation shape M) {Γ₁ Γ₂ : List ℕ}
    (f : ∀ {k}, Operator.RelVar Γ₁ k → Operator.RelVar Γ₂ k)
    {α : Type} (φ : Operator.Formula L shape Γ₁ α)
    (ρ : Operator.RelEnv Γ₂ M) (v : α → M) :
    (mapRelVar f φ).Realize I ρ v ↔ φ.Realize I (fun {_} r ↦ ρ (f r)) v := by
  induction φ generalizing Γ₂ with
  | ofFO _ => rfl
  | rel _ _ => rfl
  | neg _ ih => exact not_congr (ih f ρ v)
  | conj _ _ ih₁ ih₂ => exact and_congr (ih₁ f ρ v) (ih₂ f ρ v)
  | ex _ ih => exact exists_congr fun x ↦ ih f ρ (Option.elim · x v)
  | op o body args ih =>
    simp only [mapRelVar, Operator.Formula.Realize]
    apply iff_of_eq; congr 1; funext i δ xs
    apply propext
    refine (ih i (liftRelMap f ((shape o).binder i).relations) (δ.append ρ) (Sum.elim v xs)).trans
      ?_
    apply iff_of_eq; congr 1
    funext k r
    simp only [Operator.RelEnv.append, liftRelMap_split]
    cases r.split ((shape o).binder i).relations <;> rfl

private def emptyRelMap {Γ : List ℕ} {k : ℕ} (r : Operator.RelVar [] k) : Operator.RelVar Γ k :=
  nomatch r

/-- Any uniformly definable predicate with empty relation context (`Γ = []`) is polarity-definable
in any relation context with arbitrary marking and polarity sign. -/
theorem definable_empty_to_polarity {L : Language.{0, 0}} {O : Type}
    {shape : O → Operator.Shape} {policy : Operator.Policy shape}
    {ι : Type} {M : ι → Type} [∀ i, L.Structure (M i)]
    {I : ∀ i, Operator.Interpretation shape (M i)}
    {Γ : List ℕ} {ρ : ∀ i, Operator.RelEnv Γ (M i)} {mark : Operator.Marking Γ} {sign : Bool}
    {α : Type} {P : ∀ i, (α → M i) → Prop}
    (hP : Operator.Definable (L := L) policy M I (fun _ ↦ Operator.RelEnv.empty) P) :
    Operator.PolarityDefinable (L := L) policy mark sign M I ρ P := by
  obtain ⟨φ, hwf, hφ⟩ := hP
  refine ⟨mapRelVar emptyRelMap φ, ?_, ?_, fun i v ↦ ?_⟩
  · rw [wellFormed_mapRelVar]; exact hwf
  · rw [checkPolarity_mapRelVar]
    have hfun : (fun {k} (r : Operator.RelVar [] k) ↦ mark (emptyRelMap r)) =
        fun {_} _ ↦ false := by funext k r; exact nomatch r
    rw [hfun, Operator.Formula.checkPolarity_false]
  · rw [realize_mapRelVar]
    have hρ : (fun {k} (r : Operator.RelVar [] k) ↦ ρ i (emptyRelMap r)) =
        @Operator.RelEnv.empty (M i) := by funext k r; exact nomatch r
    rw [hρ]; exact hφ i v

private def liftEmptyLFP {L : Language.{0, 0}} {Γ : List ℕ} {α : Type}
    (φ : LFP.RawFormula L [] α) : LFP.RawFormula L Γ α :=
  mapRelVar emptyRelMap φ

private theorem wellFormed_liftEmptyLFP {L : Language.{0, 0}} {Γ : List ℕ} {α : Type}
    (φ : LFP.RawFormula L [] α) :
    (liftEmptyLFP (Γ := Γ) φ).wellFormed LFP.policy = φ.wellFormed LFP.policy :=
  wellFormed_mapRelVar LFP.policy _ φ

private theorem checkPolarity_liftEmptyLFP {L : Language.{0, 0}} {Γ : List ℕ} {α : Type}
    (φ : LFP.RawFormula L [] α) (sign : Bool) (mark : Operator.Marking Γ) :
    (liftEmptyLFP (Γ := Γ) φ).checkPolarity LFP.policy.variance sign mark = true := by
  rw [liftEmptyLFP, checkPolarity_mapRelVar]
  have hfun : (fun {k} (r : Operator.RelVar [] k) ↦ mark (emptyRelMap r)) =
      fun {_} _ ↦ false := by funext k r; exact nomatch r
  rw [hfun, Operator.Formula.checkPolarity_false]

private theorem realize_liftEmptyLFP {L : Language.{0, 0}} {M : Type} [L.Structure M]
    {Γ : List ℕ} {α : Type} (φ : LFP.RawFormula L [] α)
    (ρ : Operator.RelEnv Γ M) (v : α → M) :
    (liftEmptyLFP φ).Realize LFP.interpretation ρ v ↔
      φ.Realize LFP.interpretation Operator.RelEnv.empty v := by
  rw [liftEmptyLFP, realize_mapRelVar]
  have hρ : (fun {k} (r : Operator.RelVar [] k) ↦ ρ (emptyRelMap r)) =
      @Operator.RelEnv.empty M := by funext k r; exact nomatch r
  rw [hρ]

private def conjFinLFP {L : Language.{0, 0}} {Γ : List ℕ} {α : Type} :
    (k : ℕ) → (Fin k → LFP.RawFormula L Γ α) → LFP.RawFormula L Γ α
  | 0, _ => .ofFO ⊤
  | k + 1, f => .conj (f 0) (conjFinLFP k (fun j ↦ f j.succ))

private theorem wellFormed_conjFinLFP {L : Language.{0, 0}} {Γ : List ℕ} {α : Type}
    {k : ℕ} (f : Fin k → LFP.RawFormula L Γ α)
    (hf : ∀ j, (f j).wellFormed LFP.policy = true) :
    (conjFinLFP k f).wellFormed LFP.policy = true := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [conjFinLFP, Operator.Formula.wellFormed, hf 0, ih (fun j ↦ f j.succ) (fun j ↦ hf _),
      Bool.and_self]

private theorem checkPolarity_conjFinLFP {L : Language.{0, 0}} {Γ : List ℕ} {α : Type}
    {k : ℕ} (f : Fin k → LFP.RawFormula L Γ α) (sign : Bool) (mark : Operator.Marking Γ)
    (hf : ∀ j, (f j).checkPolarity LFP.policy.variance sign mark = true) :
    (conjFinLFP k f).checkPolarity LFP.policy.variance sign mark = true := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [conjFinLFP, Operator.Formula.checkPolarity, hf 0,
      ih (fun j ↦ f j.succ) (fun j ↦ hf _), Bool.and_self]

private theorem realize_conjFinLFP {L : Language.{0, 0}} {M : Type} [L.Structure M]
    {Γ : List ℕ} {α : Type} {k : ℕ} (f : Fin k → LFP.RawFormula L Γ α)
    (ρ : Operator.RelEnv Γ M) (v : α → M) :
    (conjFinLFP k f).Realize LFP.interpretation ρ v ↔
      ∀ j : Fin k, (f j).Realize LFP.interpretation ρ v := by
  induction k with
  | zero => simp [conjFinLFP]
  | succ k ih =>
    simp only [conjFinLFP, Operator.Formula.realize_conj, ih, Fin.forall_fin_succ]

private theorem rank_lfp_definable {L : Language.{0, 0}}
    (P : ∀ M : Ordered.Structure L, M → Set M)
    (hP : Operator.Definable (L := Ordered.language L) LFP.policy
      (fun M : Ordered.Structure L ↦ (M : Type)) (fun _ ↦ LFP.interpretation)
      (fun _ ↦ Operator.RelEnv.empty) (fun M (v : Fin 2 → M) ↦ v 1 ∈ P M (v 0))) :
    Operator.Definable (L := Ordered.language L) LFP.policy
      (fun M : Ordered.Structure L ↦ (M : Type)) (fun _ ↦ LFP.interpretation)
      (fun _ ↦ Operator.RelEnv.empty)
      (fun M (v : Fin 3 → M) ↦
        ∃ hu : v 1 ∈ P M (v 0),
          (v 2).val = (((setFinset (P M (v 0))).orderIsoOfFin rfl).symm
            ⟨v 1, mem_setFinset.mpr hu⟩).val) := by
  let S (M : Ordered.Structure L) (p : M) : Finset M := setFinset (P M p)
  let e (M : Ordered.Structure L) (p : M) : Fin (S M p).card ≃o (S M p) :=
    (S M p).orderIsoOfFin rfl
  let F (M : Ordered.Structure L) (v : Fin 3 → M) : Set (Fin 2 → M) →o Set (Fin 2 → M) :=
    { toFun := fun R ↦
        {q : Fin 2 → M |
          (q 0 ∈ P M (v 0) ∧ (∀ y : M, y ∈ P M (v 0) → q 0 ≤ y) ∧ (q 1).val = 0) ∨
          (∃ u' r' : M, ![u', r'] ∈ R ∧ u' ∈ P M (v 0) ∧ q 0 ∈ P M (v 0) ∧
            u' < q 0 ∧ (∀ y : M, y ∈ P M (v 0) → u' < y → q 0 ≤ y) ∧
            r' < q 1 ∧ (∀ z : M, r' < z → q 1 ≤ z))}
      monotone' := fun R₁ R₂ hR q hq ↦ by
        rcases hq with hbase | ⟨u', r', hmem, hrest⟩
        · exact Or.inl hbase
        · exact Or.inr ⟨u', r', hR hmem, hrest⟩ }
  have hP_pol : ∀ (M_idx : Type) (π : M_idx → Ordered.Structure L)
      (Γ : List ℕ) (ρ : ∀ j : M_idx, Operator.RelEnv Γ (π j)) (mark : Operator.Marking Γ)
      (sign : Bool) {α : Type} (a b : α),
      Operator.PolarityDefinable (L := Ordered.language L) LFP.policy mark sign
        (fun j ↦ (π j : Type)) (fun _ ↦ LFP.interpretation) ρ
        (fun j v ↦ v b ∈ P (π j) (v a)) := by
    intro M_idx π Γ ρ mark sign α a b
    obtain ⟨φP, hwfP, hφP⟩ := hP
    let φ1 : LFP.RawFormula (Ordered.language L) [] α := φP.relabel ![a, b]
    have hdef : Operator.Definable (L := Ordered.language L) LFP.policy
        (fun j ↦ (π j : Type)) (fun _ ↦ LFP.interpretation)
        (fun _ ↦ Operator.RelEnv.empty) (fun j v ↦ v b ∈ P (π j) (v a)) := by
      refine ⟨φ1, by simp [φ1, hwfP], fun j v ↦ ?_⟩
      rw [Operator.Formula.realize_relabel, hφP]
      rfl
    exact definable_empty_to_polarity (L := Ordered.language L) hdef
  have hle_pol : ∀ (M_idx : Type) (π : M_idx → Ordered.Structure L)
      (Γ : List ℕ) (ρ : ∀ j : M_idx, Operator.RelEnv Γ (π j)) (mark : Operator.Marking Γ)
      (sign : Bool) {α : Type} (a b : α),
      Operator.PolarityDefinable (L := Ordered.language L) LFP.policy mark sign
        (fun j ↦ (π j : Type)) (fun _ ↦ LFP.interpretation) ρ
        (fun j v ↦ v a ≤ v b) := by
    intro M_idx π Γ ρ mark sign α a b
    exact (Operator.PolarityDefinable.ofFO (Ordered.le L (.var a) (.var b))).congr
      fun j v ↦ Ordered.realize_le (.var a) (.var b) v
  have hlt_pol : ∀ (M_idx : Type) (π : M_idx → Ordered.Structure L)
      (Γ : List ℕ) (ρ : ∀ j : M_idx, Operator.RelEnv Γ (π j)) (mark : Operator.Marking Γ)
      (sign : Bool) {α : Type} (a b : α),
      Operator.PolarityDefinable (L := Ordered.language L) LFP.policy mark sign
        (fun j ↦ (π j : Type)) (fun _ ↦ LFP.interpretation) ρ
        (fun j v ↦ v a < v b) := by
    intro M_idx π Γ ρ mark sign α a b
    exact ((hle_pol M_idx π Γ ρ mark sign a b).conj
      ((Operator.PolarityDefinable.equal (.var a) (.var b)).neg)).congr
      fun _ v ↦ lt_iff_le_and_ne.symm
  have hzero_pol : ∀ (M_idx : Type) (π : M_idx → Ordered.Structure L)
      (Γ : List ℕ) (ρ : ∀ j : M_idx, Operator.RelEnv Γ (π j)) (mark : Operator.Marking Γ)
      (sign : Bool) {α : Type} (a : α),
      Operator.PolarityDefinable (L := Ordered.language L) LFP.policy mark sign
        (fun j ↦ (π j : Type)) (fun _ ↦ LFP.interpretation) ρ
        (fun j v ↦ (v a).val = 0) := by
    intro M_idx π Γ ρ mark sign α a
    exact (Operator.PolarityDefinable.equal (.var a) (Ordered.zero L)).congr fun j v ↦ by
      simp only [Term.realize_var]
      exact ⟨fun h ↦ (congrArg Fin.val h).trans (Ordered.realize_zero_val v),
        fun h ↦ Fin.ext (h.trans (Ordered.realize_zero_val v).symm)⟩
  have hlfp : Operator.Definable (L := Ordered.language L) LFP.policy
      (fun M : Ordered.Structure L ↦ (M : Type)) (fun _ ↦ LFP.interpretation)
      (fun _ ↦ Operator.RelEnv.empty)
      (fun M (v : Fin 3 → M) ↦ (v ∘ ![1, 2]) ∈ (F M v).lfp) := by
    refine LFP.definable_lfp_vars F ![1, 2] ?_
    let J := (M : Ordered.Structure L) × Set (Fin 2 → M)
    let π : J → Ordered.Structure L := Sigma.fst
    let ρ' : ∀ j : J, Operator.RelEnv [2] (π j) :=
      fun j ↦ Operator.RelEnv.cons j.2 Operator.RelEnv.empty
    have hbase : Operator.PolarityDefinable (L := Ordered.language L) LFP.policy
        LFP.headMark true (fun j : J ↦ (π j : Type)) (fun _ ↦ LFP.interpretation) ρ'
        (fun j (v : Fin 3 ⊕ Fin 2 → π j) ↦
          v (Sum.inr 0) ∈ P (π j) (v (Sum.inl 0)) ∧
          (∀ y : π j, y ∈ P (π j) (v (Sum.inl 0)) → v (Sum.inr 0) ≤ y) ∧
          (v (Sum.inr 1)).val = 0) := by
      refine (hP_pol J π [2] ρ' LFP.headMark true (Sum.inl 0) (Sum.inr 0)).conj ?_
      refine (Operator.PolarityDefinable.all ?_).conj
        (hzero_pol J π [2] ρ' LFP.headMark true (Sum.inr 1))
      exact (hP_pol J π [2] ρ' LFP.headMark false (some (Sum.inl 0)) none).imp
        (hle_pol J π [2] ρ' LFP.headMark true (some (Sum.inr 0)) none)
    have hstep : Operator.PolarityDefinable (L := Ordered.language L) LFP.policy
        LFP.headMark true (fun j : J ↦ (π j : Type)) (fun _ ↦ LFP.interpretation) ρ'
        (fun j (v : Fin 3 ⊕ Fin 2 → π j) ↦
          ∃ u' r' : π j, ![u', r'] ∈ j.2 ∧ u' ∈ P (π j) (v (Sum.inl 0)) ∧
            v (Sum.inr 0) ∈ P (π j) (v (Sum.inl 0)) ∧ u' < v (Sum.inr 0) ∧
            (∀ y : π j, y ∈ P (π j) (v (Sum.inl 0)) → u' < y → v (Sum.inr 0) ≤ y) ∧
            r' < v (Sum.inr 1) ∧ (∀ z : π j, r' < z → v (Sum.inr 1) ≤ z)) := by
      refine Operator.PolarityDefinable.ex (Operator.PolarityDefinable.ex ?_)
      have hrel : Operator.PolarityDefinable (L := Ordered.language L) LFP.policy
          LFP.headMark true (fun j : J ↦ (π j : Type)) (fun _ ↦ LFP.interpretation) ρ'
          (fun j (v : Option (Option (Fin 3 ⊕ Fin 2)) → π j) ↦
            ![v (some none), v none] ∈ j.2) := by
        refine ⟨.rel .here ![.var (some none), .var none], rfl, rfl, fun j v ↦ ?_⟩
        simp only [Operator.Formula.realize_rel, ρ', Operator.RelEnv.cons]
        have ht : (fun k : Fin 2 ↦
            ((![.var (some none), .var none] : Fin 2 → (Ordered.language L).Term _) k).realize v) =
            ![v (some none), v none] := by
          funext k; fin_cases k <;> rfl
        rw [ht]
      refine hrel.conj ?_
      refine (hP_pol J π [2] ρ' LFP.headMark true (some (some (Sum.inl 0))) (some none)).conj ?_
      refine (hP_pol J π [2] ρ' LFP.headMark true (some (some (Sum.inl 0)))
        (some (some (Sum.inr 0)))).conj ?_
      refine (hlt_pol J π [2] ρ' LFP.headMark true (some none) (some (some (Sum.inr 0)))).conj ?_
      have hsuccP : Operator.PolarityDefinable (L := Ordered.language L) LFP.policy
          LFP.headMark true (fun j : J ↦ (π j : Type)) (fun _ ↦ LFP.interpretation) ρ'
          (fun j (v : Option (Option (Fin 3 ⊕ Fin 2)) → π j) ↦
            ∀ y : π j, y ∈ P (π j) (v (some (some (Sum.inl 0)))) →
              v (some none) < y → v (some (some (Sum.inr 0))) ≤ y) := by
        refine Operator.PolarityDefinable.all ?_
        exact (hP_pol J π [2] ρ' LFP.headMark false (some (some (some (Sum.inl 0)))) none).imp
          ((hlt_pol J π [2] ρ' LFP.headMark false (some (some none)) none).imp
            (hle_pol J π [2] ρ' LFP.headMark true (some (some (some (Sum.inr 0)))) none))
      refine hsuccP.conj ?_
      refine (hlt_pol J π [2] ρ' LFP.headMark true none (some (some (Sum.inr 1)))).conj ?_
      refine Operator.PolarityDefinable.all ?_
      exact (hlt_pol J π [2] ρ' LFP.headMark false (some none) none).imp
        (hle_pol J π [2] ρ' LFP.headMark true (some (some (some (Sum.inr 1)))) none)
    exact (hbase.disj hstep).congr fun _ _ ↦ Iff.rfl
  refine hlfp.congr fun M v ↦ ?_
  have hcomp : (v ∘ ![1, 2]) = ![v 1, v 2] := by funext k; fin_cases k <;> rfl
  rw [hcomp]
  constructor
  · intro hmem
    let T : Set (Fin 2 → M) :=
      {q | ∃ hu : q 0 ∈ P M (v 0), (q 1).val = ((e M (v 0)).symm ⟨q 0, mem_setFinset.mpr hu⟩).val}
    have hpre : F M v T ⊆ T := by
      intro q hq
      rcases hq with ⟨hqP, hmin, hq1⟩ | ⟨u', r', ⟨hu'P, hr'⟩, _, hqP, hlt, hsuccP, hrlt, hsuccR⟩
      · refine ⟨hqP, ?_⟩
        rw [hq1]
        have hpos : 0 < (S M (v 0)).card := Finset.card_pos.mpr ⟨q 0, mem_setFinset.mpr hqP⟩
        have h0mem : (e M (v 0) ⟨0, hpos⟩).val ∈ P M (v 0) :=
          mem_setFinset.mp (e M (v 0) ⟨0, hpos⟩).2
        have hleM : q 0 ≤ (e M (v 0) ⟨0, hpos⟩).val := hmin _ h0mem
        have hle0 : ((e M (v 0)).symm ⟨q 0, mem_setFinset.mpr hqP⟩).val ≤ 0 := by
          have := (e M (v 0)).symm.le_iff_le.mpr
            (show (⟨q 0, mem_setFinset.mpr hqP⟩ : S M (v 0)) ≤ e M (v 0) ⟨0, hpos⟩ from hleM)
          simpa [Fin.le_iff_val_le_val] using this
        omega
      · refine ⟨hqP, ?_⟩
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hu'P hr'
        have hr1 : (q 1).val = r'.val + 1 := by
          have hlt' : r'.val < (q 1).val := hrlt
          have hle' : (q 1).val ≤ r'.val + 1 := by
            have hltM : r'.val + 1 < M.size := lt_of_le_of_lt hlt' (q 1).2
            exact hsuccR ⟨r'.val + 1, hltM⟩ (Nat.lt_succ_self _)
          omega
        have hu1 : ((e M (v 0)).symm ⟨q 0, mem_setFinset.mpr hqP⟩).val =
            ((e M (v 0)).symm ⟨u', mem_setFinset.mpr hu'P⟩).val + 1 := by
          let iu := (e M (v 0)).symm ⟨u', mem_setFinset.mpr hu'P⟩
          let iq := (e M (v 0)).symm ⟨q 0, mem_setFinset.mpr hqP⟩
          have hlti : iu < iq := (e M (v 0)).symm.lt_iff_lt.mpr hlt
          have hlei : iq.val ≤ iu.val + 1 := by
            have hltc : iu.val + 1 < (S M (v 0)).card := lt_of_le_of_lt hlti iq.2
            let y := e M (v 0) ⟨iu.val + 1, hltc⟩
            have hyP : y.val ∈ P M (v 0) := mem_setFinset.mp y.2
            have huy : u' < y.val := by
              have hlt' : iu < ⟨iu.val + 1, hltc⟩ := Nat.lt_succ_self _
              have hlt'' := (e M (v 0)).lt_iff_lt.mpr hlt'
              have : (⟨u', mem_setFinset.mpr hu'P⟩ : S M (v 0)) < y := by
                simpa [iu, y] using hlt''
              exact this
            have hqy : q 0 ≤ y.val := hsuccP y.val hyP huy
            have hle'' := (e M (v 0)).symm.le_iff_le.mpr
              (show (⟨q 0, mem_setFinset.mpr hqP⟩ : S M (v 0)) ≤ y from hqy)
            have hle''' : iq ≤ ⟨iu.val + 1, hltc⟩ := by simpa [iq, y] using hle''
            exact hle'''
          change iq.val = iu.val + 1; omega
        omega
    exact (F M v).lfp_le hpre hmem
  · rintro ⟨hu, hr⟩
    have hcard_le : (S M (v 0)).card ≤ M.size := by
      have hsub := Finset.card_le_univ (S M (v 0))
      simpa using hsub
    have hstep_ind : ∀ (j : ℕ) (hj : j < (S M (v 0)).card),
        ![(e M (v 0) ⟨j, hj⟩).val, ⟨j, lt_of_lt_of_le hj hcard_le⟩] ∈ (F M v).lfp := by
      intro j
      induction j with
      | zero =>
        intro hj
        rw [← (F M v).map_lfp]
        left
        refine ⟨mem_setFinset.mp (e M (v 0) ⟨0, hj⟩).2, fun y hy ↦ ?_, rfl⟩
        have h0 : (⟨0, hj⟩ : Fin (S M (v 0)).card) ≤
            (e M (v 0)).symm ⟨y, mem_setFinset.mpr hy⟩ := Nat.zero_le _
        have h1 : e M (v 0) ⟨0, hj⟩ ≤ ⟨y, mem_setFinset.mpr hy⟩ := by
          simpa using (e M (v 0)).le_iff_le.mpr h0
        exact h1
      | succ j ih =>
        intro hj
        have hj0 : j < (S M (v 0)).card := Nat.lt_of_succ_lt hj
        rw [← (F M v).map_lfp]
        right
        refine ⟨(e M (v 0) ⟨j, hj0⟩).val, ⟨j, lt_of_lt_of_le hj0 hcard_le⟩, ih hj0,
          mem_setFinset.mp (e M (v 0) ⟨j, hj0⟩).2,
          mem_setFinset.mp (e M (v 0) ⟨j + 1, hj⟩).2, ?_, ?_, ?_, ?_⟩
        · exact (e M (v 0)).lt_iff_lt.mpr (Nat.lt_succ_self _)
        · intro y hy hlt
          have h1 : (⟨j, hj0⟩ : Fin (S M (v 0)).card) <
              (e M (v 0)).symm ⟨y, mem_setFinset.mpr hy⟩ := by
            have := (e M (v 0)).symm.lt_iff_lt.mpr
              (show e M (v 0) ⟨j, hj0⟩ < ⟨y, mem_setFinset.mpr hy⟩ from hlt)
            simpa using this
          have h2 : (⟨j + 1, hj⟩ : Fin (S M (v 0)).card) ≤
              (e M (v 0)).symm ⟨y, mem_setFinset.mpr hy⟩ := h1
          have h3 : e M (v 0) ⟨j + 1, hj⟩ ≤ ⟨y, mem_setFinset.mpr hy⟩ := by
            simpa using (e M (v 0)).le_iff_le.mpr h2
          exact h3
        · exact Nat.lt_succ_self _
        · intro z hz; exact hz
    let idx := (e M (v 0)).symm ⟨v 1, mem_setFinset.mpr hu⟩
    have hmem := hstep_ind idx.val idx.2
    have h1 : (e M (v 0) ⟨idx.val, idx.2⟩).val = v 1 := by
      have : e M (v 0) idx = ⟨v 1, mem_setFinset.mpr hu⟩ := (e M (v 0)).apply_symm_apply _
      exact congrArg Subtype.val this
    have h2 : (⟨idx.val, lt_of_lt_of_le idx.2 hcard_le⟩ : Fin M.size) = v 2 := Fin.ext hr.symm
    rwa [h1, h2] at hmem

private noncomputable def termValLFP {L_src L_tgt : Language.{0, 0}} [L_tgt.IsRelational]
    (φP : LFP.RawFormula (Ordered.language L_src) [] (Fin 2))
    {α : Type} (t : (Ordered.language L_tgt).Term α) :
    LFP.RawFormula (Ordered.language L_src) [] (Option α ⊕ Unit) :=
  let inP (x : Option α ⊕ Unit) : LFP.RawFormula (Ordered.language L_src) [] (Option α ⊕ Unit) :=
    φP.relabel ![.inl none, x]
  let isMin : LFP.RawFormula (Ordered.language L_src) [] (Option α ⊕ Unit) :=
    .conj (inP (.inr ()))
      (.all (.disj (.neg (φP.relabel ![some (.inl none), none]))
        (.ofFO (Ordered.le L_src (.var (some (.inr ()))) (.var none)))))
  let isMax : LFP.RawFormula (Ordered.language L_src) [] (Option α ⊕ Unit) :=
    .conj (inP (.inr ()))
      (.all (.disj (.neg (φP.relabel ![some (.inl none), none]))
        (.ofFO (Ordered.le L_src (.var none) (.var (some (.inr ())))))))
  let isOne : LFP.RawFormula (Ordered.language L_src) [] (Option α ⊕ Unit) :=
    .conj (inP (.inr ()))
      (.ex (.conj (φP.relabel ![some (.inl none), none])
        (.conj
          (.all (.disj (.neg (φP.relabel ![some (some (.inl none)), none]))
            (.ofFO (Ordered.le L_src (.var (some none)) (.var none)))))
          (.conj
            (.conj (.ofFO (Ordered.le L_src (.var none) (.var (some (.inr ())))))
              (.neg (.ofFO (Term.equal (.var none) (.var (some (.inr ())))))))
            (.all (.disj (.neg (φP.relabel ![some (some (.inl none)), none]))
              (.disj (.neg (.conj (.ofFO (Ordered.le L_src (.var (some none)) (.var none)))
                  (.neg (.ofFO (Term.equal (.var (some none)) (.var none))))))
                (.ofFO (Ordered.le L_src (.var (some (some (.inr ())))) (.var none))))))))))
  match t with
  | .var a => .ofFO (Term.equal (.var (.inr ())) (.var (.inl (some a))))
  | .func f _ =>
    match f with
    | .inl f₀ => isEmptyElim f₀
    | .inr .zero => isMin
    | .inr .one => isOne
    | .inr .max => isMax

private theorem wellFormed_termValLFP {L_src L_tgt : Language.{0, 0}} [L_tgt.IsRelational]
    {φP : LFP.RawFormula (Ordered.language L_src) [] (Fin 2)}
    (hwfP : φP.wellFormed LFP.policy = true)
    {α : Type} (t : (Ordered.language L_tgt).Term α) :
    (termValLFP φP t).wellFormed LFP.policy = true := by
  cases t with
  | var a => rfl
  | func f ts =>
    cases f with
    | inl f₀ => exact isEmptyElim f₀
    | inr c =>
      cases c <;>
        simp [termValLFP, Operator.Formula.wellFormed, Operator.Formula.all,
          Operator.Formula.disj, hwfP]

private theorem realize_termValLFP {L_src L_tgt : Language.{0, 0}} [L_tgt.IsRelational]
    (g : L_tgt →ᴸ L_src)
    (P : ∀ M : Ordered.Structure L_src, M → Set M)
    {φP : LFP.RawFormula (Ordered.language L_src) [] (Fin 2)}
    (hφP : ∀ (M : Ordered.Structure L_src) (v : Fin 2 → M),
      φP.Realize LFP.interpretation Operator.RelEnv.empty v ↔ v 1 ∈ P M (v 0))
    (M : Ordered.Structure L_src) (p : M)
    (h2 : 2 ≤ (setFinset (P M p)).card)
    {α : Type} (t : (Ordered.language L_tgt).Term α)
    (vt : α → Fin (setFinset (P M p)).card) (x : M) :
    let S := setFinset (P M p)
    let e : Fin S.card ≃o S := S.orderIsoOfFin rfl
    let N := inducedOrdStruct g M S h2
    (termValLFP φP t).Realize LFP.interpretation Operator.RelEnv.empty
        (Sum.elim (fun o ↦ Option.elim o p (fun a ↦ (e (vt a)).val)) (fun _ ↦ x)) ↔
      x = (e (@Term.realize (Ordered.language L_tgt) N _ α vt t)).val := by
  intro S e N
  have h2S : 2 ≤ S.card := h2
  cases t with
  | var a =>
    simp only [termValLFP, Operator.Formula.realize_ofFO, Formula.realize_equal,
      Term.realize_var, Sum.elim_inr, Sum.elim_inl]
    rfl
  | func f ts =>
    cases f with
    | inl f₀ => exact isEmptyElim f₀
    | inr c =>
      have hcard_pos : 0 < S.card := by omega
      cases c with
      | zero =>
        simp only [termValLFP, Operator.Formula.realize_conj, Operator.Formula.realize_all,
          Operator.Formula.realize_disj, Operator.Formula.realize_neg,
          Operator.Formula.realize_relabel, hφP, Operator.Formula.realize_ofFO, Ordered.realize_le,
          Term.realize_var]
        have hval0 : (@Term.realize (Ordered.language L_tgt) N _ α vt
            (.func (.inr .zero) ts)) = ⟨0, hcard_pos⟩ := rfl
        rw [hval0]
        constructor
        · rintro ⟨hxP, hmin⟩
          apply le_antisymm
          · have h0P : (e ⟨0, hcard_pos⟩).val ∈ P M p := mem_setFinset.mp (e _).2
            exact (or_iff_not_imp_left.mp (hmin (e ⟨0, hcard_pos⟩).val)) (not_not.mpr h0P)
          · have hle : (⟨0, hcard_pos⟩ : Fin S.card) ≤ e.symm ⟨x, mem_setFinset.mpr hxP⟩ :=
              Nat.zero_le _
            have hle' : e ⟨0, hcard_pos⟩ ≤ ⟨x, mem_setFinset.mpr hxP⟩ := by
              simpa using e.le_iff_le.mpr hle
            exact hle'
        · rintro rfl
          refine ⟨mem_setFinset.mp (e ⟨0, hcard_pos⟩).2, fun y ↦ ?_⟩
          rw [or_iff_not_imp_left, not_not]
          intro hy
          have hle : (⟨0, hcard_pos⟩ : Fin S.card) ≤ e.symm ⟨y, mem_setFinset.mpr hy⟩ :=
            Nat.zero_le _
          have hle' : e ⟨0, hcard_pos⟩ ≤ ⟨y, mem_setFinset.mpr hy⟩ := by
            simpa using e.le_iff_le.mpr hle
          exact hle'
      | max =>
        simp only [termValLFP, Operator.Formula.realize_conj, Operator.Formula.realize_all,
          Operator.Formula.realize_disj, Operator.Formula.realize_neg,
          Operator.Formula.realize_relabel, hφP, Operator.Formula.realize_ofFO, Ordered.realize_le,
          Term.realize_var]
        have hmax_lt : S.card - 1 < S.card := by omega
        have hvalM : (@Term.realize (Ordered.language L_tgt) N _ α vt
            (.func (.inr .max) ts)) = ⟨S.card - 1, hmax_lt⟩ := rfl
        rw [hvalM]
        constructor
        · rintro ⟨hxP, hmax⟩
          apply le_antisymm
          · have hle : e.symm ⟨x, mem_setFinset.mpr hxP⟩ ≤ ⟨S.card - 1, hmax_lt⟩ :=
              Fin.le_iff_val_le_val.mpr (Nat.le_sub_one_of_lt (e.symm ⟨x, mem_setFinset.mpr hxP⟩).2)
            have hle' : (⟨x, mem_setFinset.mpr hxP⟩ : S) ≤ e ⟨S.card - 1, hmax_lt⟩ := by
              simpa using e.le_iff_le.mpr hle
            exact hle'
          · have hmP : (e ⟨S.card - 1, hmax_lt⟩).val ∈ P M p := mem_setFinset.mp (e _).2
            exact (or_iff_not_imp_left.mp (hmax (e ⟨S.card - 1, hmax_lt⟩).val)) (not_not.mpr hmP)
        · rintro rfl
          refine ⟨mem_setFinset.mp (e ⟨S.card - 1, hmax_lt⟩).2, fun y ↦ ?_⟩
          rw [or_iff_not_imp_left, not_not]
          intro hy
          have hle : e.symm ⟨y, mem_setFinset.mpr hy⟩ ≤ ⟨S.card - 1, hmax_lt⟩ :=
            Fin.le_iff_val_le_val.mpr (Nat.le_sub_one_of_lt (e.symm ⟨y, mem_setFinset.mpr hy⟩).2)
          have hle' : (⟨y, mem_setFinset.mpr hy⟩ : S) ≤ e ⟨S.card - 1, hmax_lt⟩ := by
            simpa using e.le_iff_le.mpr hle
          exact hle'
      | one =>
        simp only [termValLFP, Operator.Formula.realize_conj, Operator.Formula.realize_ex,
          Operator.Formula.realize_all, Operator.Formula.realize_disj, Operator.Formula.realize_neg,
          Operator.Formula.realize_relabel, hφP, Operator.Formula.realize_ofFO, Ordered.realize_le,
          Formula.realize_equal, Term.realize_var]
        have h1_lt : 1 < S.card := by omega
        have hval1 : (@Term.realize (Ordered.language L_tgt) N _ α vt
            (.func (.inr .one) ts)) = ⟨1, h1_lt⟩ := rfl
        rw [hval1]
        constructor
        · rintro ⟨hxP, m, hmP, hm_min, ⟨hm_le, hm_ne⟩, hx_succ⟩
          have hm_eq : m = (e ⟨0, hcard_pos⟩).val := by
            apply le_antisymm
            · have h0P : (e ⟨0, hcard_pos⟩).val ∈ P M p := mem_setFinset.mp (e _).2
              exact (or_iff_not_imp_left.mp (hm_min (e ⟨0, hcard_pos⟩).val)) (not_not.mpr h0P)
            · have hle : (⟨0, hcard_pos⟩ : Fin S.card) ≤ e.symm ⟨m, mem_setFinset.mpr hmP⟩ :=
                Nat.zero_le _
              have hle' : e ⟨0, hcard_pos⟩ ≤ ⟨m, mem_setFinset.mpr hmP⟩ := by
                simpa using e.le_iff_le.mpr hle
              exact hle'
          have hlt0 : (e ⟨0, hcard_pos⟩).val < x := hm_eq ▸ lt_of_le_of_ne hm_le hm_ne
          have hidx_pos : 0 < (e.symm ⟨x, mem_setFinset.mpr hxP⟩).val := by
            have hlt' : (⟨0, hcard_pos⟩ : Fin S.card) < e.symm ⟨x, mem_setFinset.mpr hxP⟩ := by
              simpa using e.symm.lt_iff_lt.mpr
                (show e ⟨0, hcard_pos⟩ < ⟨x, mem_setFinset.mpr hxP⟩ from hlt0)
            exact hlt'
          apply le_antisymm
          · have h1P : (e ⟨1, h1_lt⟩).val ∈ P M p := mem_setFinset.mp (e _).2
            have h01 : m < (e ⟨1, h1_lt⟩).val := hm_eq.symm ▸
              e.lt_iff_lt.mpr (Fin.mk_lt_mk.mpr Nat.zero_lt_one)
            have hstep := hx_succ (e ⟨1, h1_lt⟩).val
            simp only [or_iff_not_imp_left, not_not] at hstep
            exact hstep h1P ⟨le_of_lt h01, ne_of_lt h01⟩
          · have hle : (⟨1, h1_lt⟩ : Fin S.card) ≤ e.symm ⟨x, mem_setFinset.mpr hxP⟩ := hidx_pos
            have hle' : e ⟨1, h1_lt⟩ ≤ ⟨x, mem_setFinset.mpr hxP⟩ := by
              simpa using e.le_iff_le.mpr hle
            exact hle'
        · rintro rfl
          refine ⟨mem_setFinset.mp (e ⟨1, h1_lt⟩).2, (e ⟨0, hcard_pos⟩).val,
            mem_setFinset.mp (e ⟨0, hcard_pos⟩).2, fun y ↦ ?_, ?_, fun y ↦ ?_⟩
          · rw [or_iff_not_imp_left, not_not]; intro hy
            have hle : (⟨0, hcard_pos⟩ : Fin S.card) ≤ e.symm ⟨y, mem_setFinset.mpr hy⟩ :=
              Nat.zero_le _
            have hle' : e ⟨0, hcard_pos⟩ ≤ ⟨y, mem_setFinset.mpr hy⟩ := by
              simpa using e.le_iff_le.mpr hle
            exact hle'
          · have h01 : (e ⟨0, hcard_pos⟩).val < (e ⟨1, h1_lt⟩).val :=
              e.lt_iff_lt.mpr (Fin.mk_lt_mk.mpr Nat.zero_lt_one)
            exact ⟨le_of_lt h01, ne_of_lt h01⟩
          · simp only [or_iff_not_imp_left, not_not]
            intro hy ⟨h0y, h0y_ne⟩
            have hlt : (e ⟨0, hcard_pos⟩).val < y := lt_of_le_of_ne h0y h0y_ne
            have hidx : 0 < (e.symm ⟨y, mem_setFinset.mpr hy⟩).val := by
              have hlt' : (⟨0, hcard_pos⟩ : Fin S.card) < e.symm ⟨y, mem_setFinset.mpr hy⟩ := by
                simpa using e.symm.lt_iff_lt.mpr
                  (show e ⟨0, hcard_pos⟩ < ⟨y, mem_setFinset.mpr hy⟩ from hlt)
              exact hlt'
            have hle : (⟨1, h1_lt⟩ : Fin S.card) ≤ e.symm ⟨y, mem_setFinset.mpr hy⟩ := hidx
            have hle' : e ⟨1, h1_lt⟩ ≤ ⟨y, mem_setFinset.mpr hy⟩ := by
              simpa using e.le_iff_le.mpr hle
            exact hle'

private noncomputable def relBoundedFO {L_src L_tgt : Language.{0, 0}} [L_tgt.IsRelational]
    (g : L_tgt →ᴸ L_src)
    (φP : LFP.RawFormula (Ordered.language L_src) [] (Fin 2))
    (φRank : LFP.RawFormula (Ordered.language L_src) [] (Fin 3))
    {α : Type} : {m : ℕ} → (Ordered.language L_tgt).BoundedFormula α m →
      LFP.RawFormula (Ordered.language L_src) [] (Option (α ⊕ Fin m))
  | _, .falsum => .ofFO ⊥
  | _, .equal t₁ t₂ =>
    .ex (.conj
      ((termValLFP φP t₁).relabel (Sum.elim some (fun _ ↦ none)))
      ((termValLFP φP t₂).relabel (Sum.elim some (fun _ ↦ none))))
  | _, .rel R ts =>
    match R with
    | .inl Rt =>
      Operator.Formula.exs _ (.conj
        (conjFinLFP _ fun j ↦
          (termValLFP φP (ts j)).relabel (Sum.elim Sum.inl (fun _ ↦ Sum.inr j)))
        (.ofFO (Relations.formula (L := Ordered.language L_src) (Sum.inl (g.onRelation Rt))
          (fun j ↦ .var (.inr j)))))
    | .inr .le =>
      Operator.Formula.exs 2 (.conj
        ((termValLFP φP (ts 0)).relabel (Sum.elim Sum.inl (fun _ ↦ Sum.inr 0)))
        (.conj
          ((termValLFP φP (ts 1)).relabel (Sum.elim Sum.inl (fun _ ↦ Sum.inr 1)))
          (.ofFO (Ordered.le L_src (.var (.inr 0)) (.var (.inr 1))))))
    | .inr .bit =>
      Operator.Formula.exs 4 (.conj
        ((termValLFP φP (ts 0)).relabel (Sum.elim Sum.inl (fun _ ↦ Sum.inr 0)))
        (.conj
          ((termValLFP φP (ts 1)).relabel (Sum.elim Sum.inl (fun _ ↦ Sum.inr 1)))
          (.conj
            (φRank.relabel ![.inl none, .inr 0, .inr 2])
            (.conj
              (φRank.relabel ![.inl none, .inr 1, .inr 3])
              (.ofFO (Ordered.bit L_src (.var (.inr 2)) (.var (.inr 3))))))))
  | _, .imp ψ₁ ψ₂ => .disj (.neg (relBoundedFO g φP φRank ψ₁)) (relBoundedFO g φP φRank ψ₂)
  | _, .all ψ =>
    .all (.disj (.neg (φP.relabel ![some none, none]))
      ((relBoundedFO g φP φRank ψ).relabel fun o ↦
        match o with
        | none => some none
        | some (.inl a) => some (some (.inl a))
        | some (.inr j) => Fin.lastCases none (fun k ↦ some (some (.inr k))) j))

private theorem wellFormed_relBoundedFO {L_src L_tgt : Language.{0, 0}} [L_tgt.IsRelational]
    (g : L_tgt →ᴸ L_src)
    {φP : LFP.RawFormula (Ordered.language L_src) [] (Fin 2)}
    {φRank : LFP.RawFormula (Ordered.language L_src) [] (Fin 3)}
    (hwfP : φP.wellFormed LFP.policy = true)
    (hwfR : φRank.wellFormed LFP.policy = true)
    {α : Type} : ∀ {m : ℕ} (ψ : (Ordered.language L_tgt).BoundedFormula α m),
    (relBoundedFO g φP φRank ψ).wellFormed LFP.policy = true := by
  intro m ψ
  induction ψ with
  | falsum => rfl
  | equal t₁ t₂ =>
    simp [relBoundedFO, Operator.Formula.wellFormed, wellFormed_termValLFP hwfP]
  | rel R ts =>
    cases R with
    | inl Rt =>
      simp only [relBoundedFO, Operator.Formula.wellFormed_exs, Operator.Formula.wellFormed,
        Bool.and_true]
      exact wellFormed_conjFinLFP _ fun j ↦ by
        rw [Operator.Formula.wellFormed_relabel]; exact wellFormed_termValLFP hwfP _
    | inr nr =>
      cases nr <;>
        simp [relBoundedFO, Operator.Formula.wellFormed, wellFormed_termValLFP hwfP, hwfR]
  | imp _ _ ih₁ ih₂ =>
    simp [relBoundedFO, Operator.Formula.disj, Operator.Formula.wellFormed, ih₁, ih₂]
  | all _ ih =>
    simp [relBoundedFO, Operator.Formula.all, Operator.Formula.disj, Operator.Formula.wellFormed,
      hwfP, ih]

private theorem realize_relBoundedFO {L_src L_tgt : Language.{0, 0}} [L_tgt.IsRelational]
    (g : L_tgt →ᴸ L_src)
    (P : ∀ M : Ordered.Structure L_src, M → Set M)
    {φP : LFP.RawFormula (Ordered.language L_src) [] (Fin 2)}
    {φRank : LFP.RawFormula (Ordered.language L_src) [] (Fin 3)}
    (hφP : ∀ (M : Ordered.Structure L_src) (v : Fin 2 → M),
      φP.Realize LFP.interpretation Operator.RelEnv.empty v ↔ v 1 ∈ P M (v 0))
    (hφRank : ∀ (M : Ordered.Structure L_src) (v : Fin 3 → M),
      φRank.Realize LFP.interpretation Operator.RelEnv.empty v ↔
        ∃ hu : v 1 ∈ P M (v 0),
          (v 2).val = (((setFinset (P M (v 0))).orderIsoOfFin rfl).symm
            ⟨v 1, mem_setFinset.mpr hu⟩).val)
    (M : Ordered.Structure L_src) (p : M)
    (h2 : 2 ≤ (setFinset (P M p)).card)
    {α : Type} :
    let S := setFinset (P M p)
    let e : Fin S.card ≃o S := S.orderIsoOfFin rfl
    let N := inducedOrdStruct g M S h2
    ∀ {m : ℕ} (ψ : (Ordered.language L_tgt).BoundedFormula α m)
      (vt : α → N) (xs : Fin m → N),
      (relBoundedFO g φP φRank ψ).Realize LFP.interpretation Operator.RelEnv.empty
          (fun o ↦ Option.elim o p (Sum.elim (fun a ↦ (e (vt a)).val) (fun j ↦ (e (xs j)).val))) ↔
        ψ.Realize (M := N) vt xs := by
  intro S e N m ψ
  induction ψ with
  | falsum => intro _ _; simp [relBoundedFO, BoundedFormula.Realize]
  | equal t₁ t₂ =>
    intro vt xs
    simp only [relBoundedFO, Operator.Formula.realize_ex, Operator.Formula.realize_conj,
      Operator.Formula.realize_relabel, BoundedFormula.Realize]
    have ht : ∀ (t : (Ordered.language L_tgt).Term _) (x : M),
        (termValLFP φP t).Realize LFP.interpretation Operator.RelEnv.empty
          ((fun o ↦ Option.elim o x (fun o' ↦ Option.elim o' p
            (Sum.elim (fun a ↦ (e (vt a)).val) (fun j ↦ (e (xs j)).val)))) ∘
              Sum.elim some (fun _ ↦ none)) ↔
          x = (e (@Term.realize (Ordered.language L_tgt) N _ _ (Sum.elim vt xs) t)).val := by
      intro t x
      have harg : ((fun o ↦ Option.elim o x (fun o' ↦ Option.elim o' p
            (Sum.elim (fun a ↦ (e (vt a)).val) (fun j ↦ (e (xs j)).val)))) ∘
              Sum.elim some (fun _ : Unit ↦ none)) =
          Sum.elim (fun o ↦ Option.elim o p (fun ab ↦ (e (Sum.elim vt xs ab)).val))
            (fun _ : Unit ↦ x) := by
        funext u
        cases u with
        | inl o => cases o with | none => rfl | some ab => cases ab <;> rfl
        | inr u => cases u; rfl
      rw [harg]
      exact realize_termValLFP g P hφP M p h2 t (Sum.elim vt xs) x
    simp_rw [ht]
    constructor
    · rintro ⟨x, rfl, h2'⟩; exact e.injective (Subtype.ext h2')
    · intro h; exact ⟨_, rfl, by rw [h]⟩
  | rel R ts =>
    intro vt xs
    have hts : ∀ (k : ℕ) (ys : Fin k → M) (j : Fin k) (t : (Ordered.language L_tgt).Term _),
        (termValLFP φP t).Realize LFP.interpretation Operator.RelEnv.empty
          (Sum.elim (fun o ↦ Option.elim o p
            (Sum.elim (fun a ↦ (e (vt a)).val) (fun i ↦ (e (xs i)).val))) ys ∘
              Sum.elim Sum.inl (fun _ : Unit ↦ Sum.inr j)) ↔
          ys j = (e (@Term.realize (Ordered.language L_tgt) N _ _ (Sum.elim vt xs) t)).val := by
      intro k ys j t
      have harg : (Sum.elim (fun o ↦ Option.elim o p
            (Sum.elim (fun a ↦ (e (vt a)).val) (fun i ↦ (e (xs i)).val))) ys ∘
              Sum.elim Sum.inl (fun _ : Unit ↦ Sum.inr j)) =
          Sum.elim (fun o ↦ Option.elim o p (fun ab ↦ (e (Sum.elim vt xs ab)).val))
            (fun _ : Unit ↦ ys j) := by
        funext u
        cases u with
        | inl o => cases o with | none => rfl | some ab => cases ab <;> rfl
        | inr u => cases u; rfl
      rw [harg]
      exact realize_termValLFP g P hφP M p h2 t (Sum.elim vt xs) (ys j)
    cases R with
    | inl Rt =>
      simp only [relBoundedFO, Operator.Formula.realize_exs, Operator.Formula.realize_conj,
        realize_conjFinLFP, Operator.Formula.realize_relabel, Operator.Formula.realize_ofFO]
      simp_rw [hts]
      constructor
      · rintro ⟨ys, hys, hrel⟩
        have hys' : ys = fun j ↦ (e ((ts j).realize (M := N) (Sum.elim vt xs))).val := funext hys
        simp only [Relations.formula, Formula.Realize] at hrel
        change RelMap (M := M) (g.onRelation Rt) (fun j ↦ ys j) at hrel
        rw [hys'] at hrel; exact hrel
      · intro hrel
        refine ⟨fun j ↦ (e ((ts j).realize (M := N) (Sum.elim vt xs))).val, fun _ ↦ rfl, ?_⟩
        simp only [Relations.formula, Formula.Realize]
        exact hrel
    | inr nr =>
      cases nr with
      | le =>
        simp only [relBoundedFO, Operator.Formula.realize_exs, Operator.Formula.realize_conj,
          Operator.Formula.realize_relabel, Operator.Formula.realize_ofFO, Ordered.realize_le,
          Term.realize_var]
        simp_rw [hts]
        constructor
        · rintro ⟨ys, hy0, hy1, hle⟩
          dsimp only [Sum.elim_inr] at hle
          rw [hy0, hy1] at hle
          exact e.le_iff_le.mp hle
        · intro hle
          refine ⟨![(e ((ts 0).realize (M := N) (Sum.elim vt xs))).val,
            (e ((ts 1).realize (M := N) (Sum.elim vt xs))).val], rfl, rfl, ?_⟩
          exact e.le_iff_le.mpr hle
      | bit =>
        simp only [relBoundedFO, Operator.Formula.realize_exs, Operator.Formula.realize_conj,
          Operator.Formula.realize_relabel, hφRank, Operator.Formula.realize_ofFO,
          Ordered.realize_bit, Term.realize_var]
        simp_rw [hts]
        have hcard_le : S.card ≤ M.size := by
          have := Finset.card_le_univ S; simpa using this
        constructor
        · rintro ⟨ys, hy0, hy1, ⟨hP0, hr0⟩, ⟨hP1, hr1⟩, hbit⟩
          dsimp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val, Sum.elim_inl, Sum.elim_inr] at hP0 hr0 hP1 hr1
          have hv2 : (ys 2).val = ((ts 0).realize (M := N) (Sum.elim vt xs)).val := by
            rw [hr0]
            have h0 : (⟨ys 0, mem_setFinset.mpr hP0⟩ : S) =
                e ((ts 0).realize (M := N) (Sum.elim vt xs)) := Subtype.ext hy0
            change (e.symm ⟨ys 0, mem_setFinset.mpr hP0⟩).val = _
            rw [h0]
            exact congrArg Fin.val (e.symm_apply_apply _)
          have hv3 : (ys 3).val = ((ts 1).realize (M := N) (Sum.elim vt xs)).val := by
            rw [hr1]
            have h1 : (⟨ys 1, mem_setFinset.mpr hP1⟩ : S) =
                e ((ts 1).realize (M := N) (Sum.elim vt xs)) := Subtype.ext hy1
            change (e.symm ⟨ys 1, mem_setFinset.mpr hP1⟩).val = _
            rw [h1]
            exact congrArg Fin.val (e.symm_apply_apply _)
          change (((ts 0).realize (M := N) (Sum.elim vt xs)).val.testBit
            ((ts 1).realize (M := N) (Sum.elim vt xs)).val = true)
          rwa [← hv2, ← hv3]
        · intro hbit
          let a0 := (ts 0).realize (M := N) (Sum.elim vt xs)
          let a1 := (ts 1).realize (M := N) (Sum.elim vt xs)
          let ys : Fin 4 → M :=
            ![(e a0).val, (e a1).val, ⟨a0.val, lt_of_lt_of_le a0.2 hcard_le⟩,
              ⟨a1.val, lt_of_lt_of_le a1.2 hcard_le⟩]
          refine ⟨ys, rfl, rfl,
            ⟨mem_setFinset.mp (e a0).2, congrArg Fin.val (e.symm_apply_apply a0).symm⟩,
            ⟨mem_setFinset.mp (e a1).2, congrArg Fin.val (e.symm_apply_apply a1).symm⟩, ?_⟩
          exact hbit
  | imp ψ₁ ψ₂ ih₁ ih₂ =>
    intro vt xs
    simp only [relBoundedFO, Operator.Formula.realize_disj, Operator.Formula.realize_neg,
      ih₁, ih₂, BoundedFormula.realize_imp, or_iff_not_imp_left, not_not]
  | all ψ ih =>
    intro vt xs
    simp only [relBoundedFO, Operator.Formula.realize_all, Operator.Formula.realize_disj,
      Operator.Formula.realize_neg, Operator.Formula.realize_relabel, hφP,
      BoundedFormula.realize_all, or_iff_not_imp_left, not_not]
    constructor
    · intro h a
      have ha := h (e a).val (mem_setFinset.mp (e a).2)
      have harg : ((fun o ↦ Option.elim o (e a).val (fun o' ↦ Option.elim o' p
            (Sum.elim (fun b ↦ (e (vt b)).val) (fun j ↦ (e (xs j)).val)))) ∘
            fun o ↦ match o with
              | none => some none
              | some (.inl b) => some (some (.inl b))
              | some (.inr j) => Fin.lastCases none (fun k ↦ some (some (.inr k))) j) =
          (fun o ↦ Option.elim o p (Sum.elim (fun b ↦ (e (vt b)).val)
            (fun j ↦ (e (Fin.snoc (α := fun _ ↦ N) xs a j)).val))) := by
        funext o
        cases o with
        | none => rfl
        | some bj =>
          cases bj with
          | inl b => rfl
          | inr j => refine Fin.lastCases ?_ (fun k ↦ ?_) j <;> simp
      rw [harg] at ha
      exact (ih vt (Fin.snoc xs a)).mp ha
    · intro h x hx
      let a : N := e.symm ⟨x, mem_setFinset.mpr hx⟩
      have hxa : (e a).val = x :=
        congrArg Subtype.val (e.apply_symm_apply ⟨x, mem_setFinset.mpr hx⟩)
      have ha := (ih vt (Fin.snoc xs a)).mpr (h a)
      have harg : ((fun o ↦ Option.elim o x (fun o' ↦ Option.elim o' p
            (Sum.elim (fun b ↦ (e (vt b)).val) (fun j ↦ (e (xs j)).val)))) ∘
            fun o ↦ match o with
              | none => some none
              | some (.inl b) => some (some (.inl b))
              | some (.inr j) => Fin.lastCases none (fun k ↦ some (some (.inr k))) j) =
          (fun o ↦ Option.elim o p (Sum.elim (fun b ↦ (e (vt b)).val)
            (fun j ↦ (e (Fin.snoc (α := fun _ ↦ N) xs a j)).val))) := by
        funext o
        cases o with
        | none => rfl
        | some bj =>
          cases bj with
          | inl b => rfl
          | inr j => refine Fin.lastCases ?_ (fun k ↦ ?_) j <;> simp [hxa]
      rwa [harg]

private noncomputable def relativizeLFP {L_src L_tgt : Language.{0, 0}} [L_tgt.IsRelational]
    (g : L_tgt →ᴸ L_src)
    (φP : LFP.RawFormula (Ordered.language L_src) [] (Fin 2))
    (φRank : LFP.RawFormula (Ordered.language L_src) [] (Fin 3)) :
    {Γ : List ℕ} → {α : Type} → LFP.RawFormula (Ordered.language L_tgt) Γ α →
      LFP.RawFormula (Ordered.language L_src) Γ (Option α)
  | Γ, _, .ofFO ψ =>
    liftEmptyLFP (Γ := Γ)
      ((relBoundedFO g φP φRank ψ).relabel (Option.map (Sum.elim id Fin.elim0)))
  | Γ, _, .rel r args =>
    Operator.Formula.exs _ (.conj
      (conjFinLFP _ fun j ↦
        liftEmptyLFP (Γ := Γ)
          ((termValLFP φP (args j)).relabel (Sum.elim Sum.inl (fun _ ↦ Sum.inr j))))
      (.rel r (fun j ↦ .var (.inr j))))
  | _, _, .neg φ => .neg (relativizeLFP g φP φRank φ)
  | _, _, .conj φ ψ => .conj (relativizeLFP g φP φRank φ) (relativizeLFP g φP φRank ψ)
  | Γ, _, .ex φ =>
    .ex (.conj (liftEmptyLFP (Γ := Γ) (φP.relabel ![some none, none]))
      ((relativizeLFP g φP φRank φ).relabel fun o ↦
        match o with
        | none => some none
        | some none => none
        | some (some a) => some (some a)))
  | Γ, α, .op k body args =>
    let bBody : LFP.RawFormula (Ordered.language L_src) (k :: Γ) ((Option α ⊕ Fin k) ⊕ Fin k) :=
      .conj
        (conjFinLFP k fun j ↦
          liftEmptyLFP (Γ := k :: Γ) (φP.relabel ![.inl (.inl none), .inr j]))
        ((relativizeLFP g φP φRank (body 0)).relabel fun o ↦
          match o with
          | none => .inl (.inl none)
          | some (.inl a) => .inl (.inl (some a))
          | some (.inr j) => .inr j)
    Operator.Formula.exs k (.conj
      (conjFinLFP k fun j ↦
        liftEmptyLFP (Γ := Γ)
          ((termValLFP φP (args j)).relabel (Sum.elim Sum.inl (fun _ ↦ Sum.inr j))))
      (LFP.lfp bBody (fun j ↦ .var (.inr j))))

private theorem checkPolarity_relativizeLFP {L_src L_tgt : Language.{0, 0}} [L_tgt.IsRelational]
    (g : L_tgt →ᴸ L_src)
    (φP : LFP.RawFormula (Ordered.language L_src) [] (Fin 2))
    (φRank : LFP.RawFormula (Ordered.language L_src) [] (Fin 3))
    {Γ : List ℕ} {α : Type} (φ : LFP.RawFormula (Ordered.language L_tgt) Γ α)
    (sign : Bool) (mark : Operator.Marking Γ) :
    (relativizeLFP g φP φRank φ).checkPolarity LFP.policy.variance sign mark =
      φ.checkPolarity LFP.policy.variance sign mark := by
  induction φ generalizing sign with
  | ofFO _ => exact checkPolarity_liftEmptyLFP _ _ _
  | rel r args =>
    simp only [relativizeLFP, Operator.Formula.checkPolarity_exs, Operator.Formula.checkPolarity]
    rw [checkPolarity_conjFinLFP _ _ _ (fun _ ↦ checkPolarity_liftEmptyLFP _ _ _), Bool.true_and]
  | neg _ ih => exact ih (!sign) mark
  | conj _ _ ih₁ ih₂ =>
    simp only [relativizeLFP, Operator.Formula.checkPolarity, ih₁, ih₂]
  | ex _ ih =>
    simp only [relativizeLFP, Operator.Formula.checkPolarity, checkPolarity_liftEmptyLFP,
      Bool.true_and, Operator.Formula.checkPolarity_relabel, ih]
  | op k body args ih =>
    simp only [relativizeLFP, Operator.Formula.checkPolarity_exs, Operator.Formula.checkPolarity]
    rw [checkPolarity_conjFinLFP _ _ _ (fun _ ↦ checkPolarity_liftEmptyLFP _ _ _), Bool.true_and]
    change decide (∀ i : Fin 1,
      ((conjFinLFP k _).checkPolarity LFP.policy.variance sign (mark.outer [k]) &&
        ((relativizeLFP g φP φRank (body 0)).relabel _).checkPolarity LFP.policy.variance sign
          (mark.outer [k])) = true) =
      decide (∀ i : Fin 1, (body i).checkPolarity LFP.policy.variance sign
        (mark.outer [k]) = true)
    simp only [checkPolarity_conjFinLFP _ _ _ (fun _ ↦ checkPolarity_liftEmptyLFP _ _ _),
      Bool.true_and, Operator.Formula.checkPolarity_relabel, ih, Fin.forall_fin_one]

private theorem wellFormed_relativizeLFP {L_src L_tgt : Language.{0, 0}} [L_tgt.IsRelational]
    (g : L_tgt →ᴸ L_src)
    {φP : LFP.RawFormula (Ordered.language L_src) [] (Fin 2)}
    {φRank : LFP.RawFormula (Ordered.language L_src) [] (Fin 3)}
    (hwfP : φP.wellFormed LFP.policy = true)
    (hwfR : φRank.wellFormed LFP.policy = true)
    {Γ : List ℕ} {α : Type} (φ : LFP.RawFormula (Ordered.language L_tgt) Γ α) :
    (relativizeLFP g φP φRank φ).wellFormed LFP.policy = φ.wellFormed LFP.policy := by
  induction φ with
  | ofFO ψ =>
    rw [relativizeLFP, wellFormed_liftEmptyLFP, Operator.Formula.wellFormed_relabel,
      wellFormed_relBoundedFO g hwfP hwfR ψ]
    rfl
  | rel r args =>
    simp only [relativizeLFP, Operator.Formula.wellFormed_exs, Operator.Formula.wellFormed,
      Bool.and_true]
    exact wellFormed_conjFinLFP _ fun j ↦ by
      rw [wellFormed_liftEmptyLFP, Operator.Formula.wellFormed_relabel]
      exact wellFormed_termValLFP hwfP _
  | neg _ ih => exact ih
  | conj _ _ ih₁ ih₂ => simp only [relativizeLFP, Operator.Formula.wellFormed, ih₁, ih₂]
  | ex _ ih =>
    simp only [relativizeLFP, Operator.Formula.wellFormed, wellFormed_liftEmptyLFP,
      Operator.Formula.wellFormed_relabel, hwfP, Bool.true_and, ih]
  | op k body args ih =>
    apply Bool.eq_iff_iff.mpr
    simp only [relativizeLFP, Operator.Formula.wellFormed_exs, Operator.Formula.wellFormed]
    rw [wellFormed_conjFinLFP _ (fun j ↦ by
      rw [wellFormed_liftEmptyLFP, Operator.Formula.wellFormed_relabel]
      exact wellFormed_termValLFP hwfP _), Bool.true_and]
    rw [LFP.wellFormed_lfp]
    simp only [Operator.Formula.wellFormed, LFP.Positive, Operator.Formula.checkPolarity,
      Operator.Formula.wellFormed_relabel, Operator.Formula.checkPolarity_relabel,
      checkPolarity_relativizeLFP, ih, decide_eq_true_eq, Fin.forall_fin_one,
      LFP.inner_positive_eq_headMark]
    rw [wellFormed_conjFinLFP _ (fun j ↦ by
      rw [wellFormed_liftEmptyLFP, Operator.Formula.wellFormed_relabel]; exact hwfP),
      checkPolarity_conjFinLFP _ _ _ (fun _ ↦ checkPolarity_liftEmptyLFP _ _ _),
      Bool.true_and, Bool.true_and]

private theorem realize_relativizeLFP {L_src L_tgt : Language.{0, 0}} [L_tgt.IsRelational]
    (g : L_tgt →ᴸ L_src)
    (P : ∀ M : Ordered.Structure L_src, M → Set M)
    {φP : LFP.RawFormula (Ordered.language L_src) [] (Fin 2)}
    {φRank : LFP.RawFormula (Ordered.language L_src) [] (Fin 3)}
    (hφP : ∀ (M : Ordered.Structure L_src) (v : Fin 2 → M),
      φP.Realize LFP.interpretation Operator.RelEnv.empty v ↔ v 1 ∈ P M (v 0))
    (hφRank : ∀ (M : Ordered.Structure L_src) (v : Fin 3 → M),
      φRank.Realize LFP.interpretation Operator.RelEnv.empty v ↔
        ∃ hu : v 1 ∈ P M (v 0),
          (v 2).val = (((setFinset (P M (v 0))).orderIsoOfFin rfl).symm
            ⟨v 1, mem_setFinset.mpr hu⟩).val)
    (M : Ordered.Structure L_src) (p : M)
    (h2 : 2 ≤ (setFinset (P M p)).card)
    {Γ : List ℕ} {α : Type} (φ : LFP.RawFormula (Ordered.language L_tgt) Γ α) :
    let S := setFinset (P M p)
    let e : Fin S.card ≃o S := S.orderIsoOfFin rfl
    let N := inducedOrdStruct g M S h2
    ∀ (ρs : Operator.RelEnv Γ M) (ρt : Operator.RelEnv Γ N),
      (∀ {k} (r : Operator.RelVar Γ k) (zs : Fin k → N),
        (fun j ↦ (e (zs j)).val) ∈ ρs r ↔ zs ∈ ρt r) →
      ∀ (vt : α → N),
        (relativizeLFP g φP φRank φ).Realize LFP.interpretation ρs
            (fun o ↦ Option.elim o p (fun a ↦ (e (vt a)).val)) ↔
          φ.Realize LFP.interpretation ρt vt := by
  intro S e N
  induction φ with
  | ofFO ψ =>
    intro ρs ρt _ vt
    simp only [relativizeLFP, realize_liftEmptyLFP, Operator.Formula.realize_relabel,
      Operator.Formula.realize_ofFO]
    have harg : ((fun o ↦ Option.elim o p (fun a ↦ (e (vt a)).val)) ∘
          Option.map (Sum.elim id Fin.elim0)) =
        (fun o ↦ Option.elim o p (Sum.elim (fun a ↦ (e (vt a)).val)
          (fun j : Fin 0 ↦ (e (Fin.elim0 j)).val))) := by
      funext o
      cases o with
      | none => rfl
      | some aj =>
        cases aj with
        | inl a => rfl
        | inr j => exact j.elim0
    rw [harg]
    exact realize_relBoundedFO g P hφP hφRank M p h2 ψ vt Fin.elim0
  | rel r args =>
    intro ρs ρt hρ vt
    simp only [relativizeLFP, Operator.Formula.realize_exs, Operator.Formula.realize_conj,
      realize_conjFinLFP, realize_liftEmptyLFP, Operator.Formula.realize_relabel,
      Operator.Formula.realize_rel, Term.realize_var]
    have ht : ∀ (ys : Fin _ → M) (j),
        (termValLFP φP (args j)).Realize LFP.interpretation Operator.RelEnv.empty
          (Sum.elim (fun o ↦ Option.elim o p (fun a ↦ (e (vt a)).val)) ys ∘
            Sum.elim Sum.inl (fun _ : Unit ↦ Sum.inr j)) ↔
          ys j = (e ((args j).realize (M := N) vt)).val := by
      intro ys j
      have harg : (Sum.elim (fun o ↦ Option.elim o p (fun a ↦ (e (vt a)).val)) ys ∘
            Sum.elim Sum.inl (fun _ : Unit ↦ Sum.inr j)) =
          Sum.elim (fun o ↦ Option.elim o p (fun a ↦ (e (vt a)).val)) (fun _ : Unit ↦ ys j) := by
        funext u
        cases u with
        | inl o => cases o <;> rfl
        | inr u => cases u; rfl
      rw [harg]
      exact realize_termValLFP g P hφP M p h2 (args j) vt (ys j)
    simp_rw [ht]
    constructor
    · rintro ⟨ys, hys, hmem⟩
      have hys' : ys = fun j ↦ (e ((args j).realize (M := N) vt)).val := funext hys
      rw [hys'] at hmem
      exact (hρ r _).mp hmem
    · intro hmem
      exact ⟨fun j ↦ (e ((args j).realize (M := N) vt)).val, fun _ ↦ rfl, (hρ r _).mpr hmem⟩
  | neg _ ih => intro ρs ρt hρ vt; exact not_congr (ih ρs ρt hρ vt)
  | conj _ _ ih₁ ih₂ => intro ρs ρt hρ vt; exact and_congr (ih₁ ρs ρt hρ vt) (ih₂ ρs ρt hρ vt)
  | ex _ ih =>
    intro ρs ρt hρ vt
    simp only [relativizeLFP, Operator.Formula.realize_ex, Operator.Formula.realize_conj,
      realize_liftEmptyLFP, Operator.Formula.realize_relabel, hφP]
    constructor
    · rintro ⟨x, hxP, hbody⟩
      let a : N := e.symm ⟨x, mem_setFinset.mpr hxP⟩
      have hxa : (e a).val = x :=
        congrArg Subtype.val (e.apply_symm_apply ⟨x, mem_setFinset.mpr hxP⟩)
      refine ⟨a, (ih ρs ρt hρ (fun o ↦ Option.elim o a vt)).mp ?_⟩
      convert hbody using 1
      funext o
      cases o with
      | none => rfl
      | some o' => cases o' with | none => exact hxa | some b => rfl
    · rintro ⟨a, hbody⟩
      refine ⟨(e a).val, mem_setFinset.mp (e a).2, ?_⟩
      have h1 := (ih ρs ρt hρ (fun o ↦ Option.elim o a vt)).mpr hbody
      convert h1 using 1
      funext o
      cases o with
      | none => rfl
      | some o' => cases o' <;> rfl
  | op k body args ih =>
    intro ρs ρt hρ vt
    simp only [relativizeLFP, Operator.Formula.realize_exs, Operator.Formula.realize_conj,
      realize_conjFinLFP, realize_liftEmptyLFP, Operator.Formula.realize_relabel]
    have ht : ∀ (ys : Fin k → M) (j : Fin k),
        (termValLFP φP (args j)).Realize LFP.interpretation Operator.RelEnv.empty
          (Sum.elim (fun o ↦ Option.elim o p (fun a ↦ (e (vt a)).val)) ys ∘
            Sum.elim Sum.inl (fun _ : Unit ↦ Sum.inr j)) ↔
          ys j = (e ((args j).realize (M := N) vt)).val := by
      intro ys j
      have harg : (Sum.elim (fun o ↦ Option.elim o p (fun a ↦ (e (vt a)).val)) ys ∘
            Sum.elim Sum.inl (fun _ : Unit ↦ Sum.inr j)) =
          Sum.elim (fun o ↦ Option.elim o p (fun a ↦ (e (vt a)).val)) (fun _ : Unit ↦ ys j) := by
        funext u
        cases u with
        | inl o => cases o <;> rfl
        | inr u => cases u; rfl
      rw [harg]
      exact realize_termValLFP g P hφP M p h2 (args j) vt (ys j)
    simp_rw [ht]
    let z0 : Fin k → N := fun j ↦ (args j).realize (M := N) vt
    let x0 : Fin k → M := fun j ↦ (e (z0 j)).val
    have hcons : ∀ {A : Type} {Γ' : List ℕ} (R : Set (Fin k → A)) (ρ : Operator.RelEnv Γ' A),
        @Operator.RelEnv.append Γ' [k] A (@Operator.RelEnv.cons [] A k R Operator.RelEnv.empty) ρ =
          @Operator.RelEnv.cons Γ' A k R ρ := fun R ρ ↦ by
      funext n r
      cases r with
      | here => rfl
      | there r => rfl
    change (∃ ys, (∀ j, ys j = x0 j) ∧
        ∀ Rs : Set (Fin k → M),
          (∀ ws,
            ((conjFinLFP k (fun j ↦
                liftEmptyLFP (φP.relabel ![Sum.inl (Sum.inl none), Sum.inr j]))).Realize
                LFP.interpretation
                (Operator.RelEnv.append (Operator.RelEnv.cons Rs Operator.RelEnv.empty) ρs)
                (Sum.elim (Sum.elim (fun o ↦ Option.elim o p (fun a ↦ (e (vt a)).val)) ys) ws) ∧
              ((relativizeLFP g φP φRank (body 0)).relabel (fun o ↦
                match o with
                | none => Sum.inl (Sum.inl none)
                | some (.inl a) => Sum.inl (Sum.inl (some a))
                | some (.inr j) => Sum.inr j)).Realize
                LFP.interpretation
                (Operator.RelEnv.append (Operator.RelEnv.cons Rs Operator.RelEnv.empty) ρs)
                (Sum.elim (Sum.elim (fun o ↦ Option.elim o p (fun a ↦ (e (vt a)).val)) ys) ws)) →
            ws ∈ Rs) → ys ∈ Rs) ↔
      ∀ Rt : Set (Fin k → N),
        (∀ zs, (body 0).Realize LFP.interpretation
          (Operator.RelEnv.append (Operator.RelEnv.cons Rt Operator.RelEnv.empty) ρt)
          (Sum.elim vt zs) → zs ∈ Rt) → z0 ∈ Rt
    simp_rw [hcons]
    constructor
    · rintro ⟨ys, hys, hS⟩ Rt hRt
      have hys' : ys = x0 := funext hys
      rw [hys'] at hS
      have he_inv : ∀ u : N, e.symm (e u) = u := e.symm_apply_apply
      let Rs : Set (Fin k → M) :=
        {ws | ∃ hPws : ∀ j, ws j ∈ P M p,
          (fun j ↦ e.symm ⟨ws j, mem_setFinset.mpr (hPws j)⟩) ∈ Rt}
      have hRs : x0 ∈ Rs := hS Rs fun ws hws ↦ by
        rcases hws with ⟨hwsP, hbody⟩
        have hPws : ∀ j, ws j ∈ P M p := by
          intro j
          have hj := (realize_conjFinLFP _ _ _).mp hwsP j
          rw [realize_liftEmptyLFP, Operator.Formula.realize_relabel, hφP] at hj
          exact hj
        refine ⟨hPws, hRt _ ?_⟩
        let zs : Fin k → N := fun j ↦ e.symm ⟨ws j, mem_setFinset.mpr (hPws j)⟩
        have hws_eq : ∀ j, (e (zs j)).val = ws j := fun j ↦
          congrArg Subtype.val (e.apply_symm_apply ⟨ws j, mem_setFinset.mpr (hPws j)⟩)
        refine (ih 0 (Operator.RelEnv.cons Rs ρs) (Operator.RelEnv.cons Rt ρt)
          (fun {_} r us ↦ by
            cases r with
            | here =>
              simp only [Operator.RelEnv.cons, Rs, Set.mem_ofPred_eq]
              have hfun : (fun j ↦ e.symm ⟨(e (us j)).val, (e (us j)).2⟩) = us :=
                funext fun j ↦ he_inv (us j)
              exact ⟨fun ⟨_, hus⟩ ↦ hfun ▸ hus,
                fun hus ↦ ⟨fun j ↦ mem_setFinset.mp (e (us j)).2, hfun.symm ▸ hus⟩⟩
            | there r => exact hρ r us) (Sum.elim vt zs)).mp ?_
        rw [Operator.Formula.realize_relabel] at hbody
        convert hbody using 1
        funext o
        cases o with
        | none => rfl
        | some aj => cases aj with | inl a => rfl | inr j => exact hws_eq j
      obtain ⟨_, hz0⟩ := hRs
      have hfun : (fun j ↦ e.symm ⟨(e (z0 j)).val, (e (z0 j)).2⟩) = z0 :=
        funext fun j ↦ he_inv (z0 j)
      exact hfun ▸ hz0
    · intro hT
      refine ⟨x0, fun _ ↦ rfl, fun Rs hRs ↦ ?_⟩
      let Rt : Set (Fin k → N) := {zs | (fun j ↦ (e (zs j)).val) ∈ Rs}
      refine hT Rt fun zs hbody ↦ hRs (fun j ↦ (e (zs j)).val) ⟨?_, ?_⟩
      · rw [realize_conjFinLFP]
        intro j
        rw [realize_liftEmptyLFP, Operator.Formula.realize_relabel, hφP]
        exact mem_setFinset.mp (e (zs j)).2
      · rw [Operator.Formula.realize_relabel]
        have h1 := (ih 0 (Operator.RelEnv.cons Rs ρs) (Operator.RelEnv.cons Rt ρt)
          (fun {_} r us ↦ by
            cases r with
            | here => rfl
            | there r => exact hρ r us) (Sum.elim vt zs)).mpr hbody
        convert h1 using 1
        funext o
        cases o with
        | none => rfl
        | some aj => cases aj <;> rfl

/-- Relativization of an `FO(LFP)`-definable query `K` on `L_tgt` to an `FO(LFP)`-definable
parameterized subset `P M p ⊆ M` of cardinality at least `2`. -/
theorem lfpDefinable_subset_relativize {L_src L_tgt : Language.{0, 0}} [L_tgt.IsRelational]
    (g : L_tgt →ᴸ L_src)
    (P : ∀ M : Ordered.Structure L_src, M → Set M)
    (hP : Operator.Definable (L := Ordered.language L_src) LFP.policy
      (fun M : Ordered.Structure L_src ↦ (M : Type)) (fun _ ↦ LFP.interpretation)
      (fun _ ↦ Operator.RelEnv.empty) (fun M (v : Fin 2 → M) ↦ v 1 ∈ P M (v 0)))
    {K : Ordered.Query L_tgt} (hK : Ordered.LFPDefinable K) :
    Operator.Definable (L := Ordered.language L_src) LFP.policy
      (fun M : Ordered.Structure L_src ↦ (M : Type)) (fun _ ↦ LFP.interpretation)
      (fun _ ↦ Operator.RelEnv.empty)
      (fun M (v : Fin 1 → M) ↦
        ∃ h2 : 2 ≤ (setFinset (P M (v 0))).card,
          inducedOrdStruct g M (setFinset (P M (v 0))) h2 ∈ K) := by
  obtain ⟨φP, hwfP, hφP⟩ := hP
  obtain ⟨φRank, hwfR, hφRank⟩ := rank_lfp_definable P ⟨φP, hwfP, hφP⟩
  obtain ⟨φK, hφK⟩ := hK
  have hge2 : Operator.Definable (L := Ordered.language L_src) LFP.policy
      (fun M : Ordered.Structure L_src ↦ (M : Type)) (fun _ ↦ LFP.interpretation)
      (fun _ ↦ Operator.RelEnv.empty)
      (fun M (v : Fin 1 → M) ↦ 2 ≤ (setFinset (P M (v 0))).card) := by
    have hP1 : Operator.Definable (L := Ordered.language L_src) LFP.policy
        (fun M : Ordered.Structure L_src ↦ (M : Type)) (fun _ ↦ LFP.interpretation)
        (fun _ ↦ Operator.RelEnv.empty)
        (fun M (v : Option (Option (Fin 1)) → M) ↦
          v (some none) ∈ P M (v (some (some 0))) ∧
          v none ∈ P M (v (some (some 0))) ∧ v (some none) ≠ v none) := by
      refine Operator.Definable.conj
        ⟨φP.relabel ![some (some 0), some none], by simp [hwfP],
          fun M v ↦ by rw [Operator.Formula.realize_relabel, hφP]; rfl⟩
        (Operator.Definable.conj
          ⟨φP.relabel ![some (some 0), none], by simp [hwfP],
            fun M v ↦ by rw [Operator.Formula.realize_relabel, hφP]; rfl⟩
          (Operator.Definable.var_eq (some none) none).neg)
    have hP2 : Operator.Definable (L := Ordered.language L_src) LFP.policy
        (fun M : Ordered.Structure L_src ↦ (M : Type)) (fun _ ↦ LFP.interpretation)
        (fun _ ↦ Operator.RelEnv.empty)
        (fun M (v : Option (Fin 1) → M) ↦
          ∃ b : M, v none ∈ P M (v (some 0)) ∧ b ∈ P M (v (some 0)) ∧ v none ≠ b) :=
      Operator.Definable.ex hP1
    refine (Operator.Definable.ex
        (P := fun (M : Ordered.Structure L_src) (a : M) (v : Fin 1 → M) ↦
          ∃ b : M, a ∈ P M (v 0) ∧ b ∈ P M (v 0) ∧ a ≠ b) hP2).congr fun M v ↦ ?_
    rw [show (2 ≤ (setFinset (P M (v 0))).card) ↔ (1 < (setFinset (P M (v 0))).card) by omega,
      Finset.one_lt_card_iff]
    simp only [mem_setFinset]
  let φRel : LFP.RawFormula (Ordered.language L_src) [] (Fin 1) :=
    (relativizeLFP g φP φRank φK.val).relabel (fun _ ↦ (0 : Fin 1))
  have hwfRel : φRel.wellFormed LFP.policy = true := by
    rw [Operator.Formula.wellFormed_relabel, wellFormed_relativizeLFP g hwfP hwfR]
    exact φK.property
  obtain ⟨φ2, hwf2, hφ2⟩ := hge2
  refine ⟨.conj φ2 φRel, by simp [Operator.Formula.wellFormed, hwf2, hwfRel], fun M v ↦ ?_⟩
  rw [Operator.Formula.realize_conj, hφ2 M v]
  let S := setFinset (P M (v 0))
  let e : Fin S.card ≃o S := S.orderIsoOfFin rfl
  constructor
  · rintro ⟨h2, hrel⟩
    refine ⟨h2, (hφK _).mpr ?_⟩
    rw [Operator.Formula.realize_relabel] at hrel
    have hv : (v ∘ fun _ : Option Empty ↦ (0 : Fin 1)) =
        (fun o ↦ Option.elim o (v 0) (fun a : Empty ↦ (e (Empty.elim a)).val)) := by
      funext o; cases o with | none => rfl | some a => exact a.elim
    rw [hv] at hrel
    exact (realize_relativizeLFP g P hφP hφRank M (v 0) h2 φK.val
      Operator.RelEnv.empty Operator.RelEnv.empty (fun r ↦ nomatch r) Empty.elim).mp hrel
  · rintro ⟨h2, hmem⟩
    refine ⟨h2, ?_⟩
    rw [Operator.Formula.realize_relabel]
    have hv : (v ∘ fun _ : Option Empty ↦ (0 : Fin 1)) =
        (fun o ↦ Option.elim o (v 0) (fun a : Empty ↦ (e (Empty.elim a)).val)) := by
      funext o; cases o with | none => rfl | some a => exact a.elim
    rw [hv]
    exact (realize_relativizeLFP g P hφP hφRank M (v 0) h2 φK.val
      Operator.RelEnv.empty Operator.RelEnv.empty (fun r ↦ nomatch r) Empty.elim).mpr
      ((hφK _).mp hmem)

end LFPRelativization

end Papers.arxiv_2407_09097
