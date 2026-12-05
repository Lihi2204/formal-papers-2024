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
import Papers.arxiv_2408_11651.Representations

import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.FinCases

/-!
# Exponential Succinctness Gap in Reflexive Modal Logic `T`

Exponential lower bound for translating the witness family `phiSeq` into `ML[deMorganBasis]` over
reflexive pointed Kripke structures `classT`, and non-existence of sub-exponential (hence
polynomial) translations from `ML[G]` into `ML[deMorganBasis]` over `classT` and `classK` whenever
`G` is complete and contains a non-locally-monotone operation, formalized under standard Lean
axioms.

## Main declarations
* `Papers.arxiv_2408_11651.phiSeq`, `Papers.arxiv_2408_11651.size_phiSeq`,
  `Papers.arxiv_2408_11651.phiSeq_entails_parity`
* `Papers.arxiv_2408_11651.evenOddModalList`, `Papers.arxiv_2408_11651.evenModalList`,
  `Papers.arxiv_2408_11651.oddModalList`, `Papers.arxiv_2408_11651.diaCount_sum_even_odd_le`,
  `Papers.arxiv_2408_11651.satisfies_of_evenModal_oddModal`
* `Papers.arxiv_2408_11651.two_pow_le_diaCount_of_equivIn_classT`,
  `Papers.arxiv_2408_11651.two_pow_le_size_of_equivIn_classT`
* `Papers.arxiv_2408_11651.not_hasSubexpTranslations_classT`,
  `Papers.arxiv_2408_11651.not_hasPolyTranslations_classT`,
  `Papers.arxiv_2408_11651.not_hasSubexpTranslations_classK`,
  `Papers.arxiv_2408_11651.not_hasPolyTranslations_classK`,
  `Papers.arxiv_2408_11651.not_hasSubexpTranslations_extDeMorgan_deMorgan_classT`,
  `Papers.arxiv_2408_11651.not_hasSubexpTranslations_extDeMorgan_deMorgan_classK`,
  `Papers.arxiv_2408_11651.not_equallySuccinct_extDeMorgan_deMorgan_classT`,
  `Papers.arxiv_2408_11651.not_equallySuccinct_extDeMorgan_deMorgan_classK`

## Source correspondence
* `final.tex` (`arXiv:2408.11651v2`): Section 4.1
  (`Two distinct succinctness classes`, lines 1807–2225) and Appendix (`Section A`,
  lines 2694–2892), including `phiSeq` (lines 1815–1820), `evenModalList` / `oddModalList`
  (lines 1832–1855), Lemma 4.1 (`\label{L-E-and-O}`, lines 1859–1871), Lemma 4.2
  (`\label{L-psi-large}`, lines 1882–2156 and Appendix lines 2694–2892), and Theorem 4.3
  (`\label{T:exp-gap-in-MLT/K4}`, lines 2158–2225).

## Formalization Notes
None.
-/

public section

universe w w₁ w₂ u

namespace Papers.arxiv_2408_11651

open BooleanOp PointedKripke
open ModalBasisFormula hiding verum falsum neg conj disj biimp

/-! ### Witness Formula Sequence -/

/-- Witness formula sequence `φ_n` in `ML[extDeMorganBasis]` given by `φ₀ = p₀ ∧ ◇¬p₀` and
`φ_{n+1} = p_{(n+1) mod 2} ∧ (p ↔ ◇φ_n)`. -/
def phiSeq {V : Type u} (p₀ p₁ p : V) : ℕ → ModalBasisFormula extDeMorganBasis V
  | 0 =>
      let hc := deMorganBasis_subset_extDeMorganBasis conj_mem_deMorganBasis
      let hn := deMorganBasis_subset_extDeMorganBasis neg_mem_deMorganBasis
      ModalBasisFormula.conj hc (.var p₀) (.dia (ModalBasisFormula.neg hn (.var p₀)))
  | n + 1 =>
      let hc := deMorganBasis_subset_extDeMorganBasis conj_mem_deMorganBasis
      let q := if (n + 1) % 2 = 0 then p₀ else p₁
      ModalBasisFormula.conj hc (.var q)
        (ModalBasisFormula.biimp biimp_mem_extDeMorganBasis (.var p) (.dia (phiSeq p₀ p₁ p n)))

@[simp]
theorem phiSeq_zero {V : Type u} (p₀ p₁ p : V) :
    phiSeq p₀ p₁ p 0 =
      ModalBasisFormula.conj (deMorganBasis_subset_extDeMorganBasis conj_mem_deMorganBasis)
        (.var p₀)
        (.dia (ModalBasisFormula.neg (deMorganBasis_subset_extDeMorganBasis neg_mem_deMorganBasis)
          (.var p₀))) := by
  rfl

@[simp]
theorem phiSeq_succ {V : Type u} (p₀ p₁ p : V) (n : ℕ) :
    phiSeq p₀ p₁ p (n + 1) =
      ModalBasisFormula.conj (deMorganBasis_subset_extDeMorganBasis conj_mem_deMorganBasis)
        (.var (if (n + 1) % 2 = 0 then p₀ else p₁))
        (ModalBasisFormula.biimp biimp_mem_extDeMorganBasis
          (.var p) (.dia (phiSeq p₀ p₁ p n))) := by
  rfl

/-- Exact syntax-tree size `|φ_n| = 5 * n + 5`. -/
theorem size_phiSeq {V : Type u} (p₀ p₁ p : V) (n : ℕ) : (phiSeq p₀ p₁ p n).size = 5 * n + 5 := by
  induction n with
  | zero => simp
  | succ n ih => simp only [phiSeq_succ, size_conj, size_var, size_biimp, size_dia, ih]; omega

/-- World satisfaction of `φ_n` implies the parity variable `p_{n mod 2}`. -/
theorem phiSeq_entails_parity {V : Type u} {p₀ p₁ p : V} {S : PointedKripke.{w, u} V}
    {v : S.World} {n : ℕ} (h : S.SatisfiesAt v (phiSeq p₀ p₁ p n)) :
    v ∈ S.val (if n % 2 = 0 then p₀ else p₁) := by
  cases n with
  | zero => simp only [phiSeq_zero, satisfiesAt_conj, satisfiesAt_var] at h; simpa using h.1
  | succ n => simp only [phiSeq_succ, satisfiesAt_conj, satisfiesAt_var] at h; exact h.1

/-! ### Even and Odd Negation-Depth Modal Subformulas -/

/-- Pair `(E_ψ, O_ψ)` of modal subformula lists occurring at even and odd negation depth in
`ψ : ML[deMorganBasis]`. -/
def evenOddModalList {V : Type u} :
    ModalBasisFormula deMorganBasis V →
      List (ModalBasisFormula deMorganBasis V) × List (ModalBasisFormula deMorganBasis V)
  | .var _ => ([], [])
  | .dia lam => ([lam], [])
  | .app f _ args =>
      if h : f = neg then
        let p := evenOddModalList (args ⟨0, by rw [h]; decide⟩)
        (p.2, p.1)
      else if h : f = conj then
        let p₀ := evenOddModalList (args ⟨0, by rw [h]; decide⟩)
        let p₁ := evenOddModalList (args ⟨1, by rw [h]; decide⟩)
        (p₀.1 ++ p₁.1, p₀.2 ++ p₁.2)
      else if h : f = disj then
        let p₀ := evenOddModalList (args ⟨0, by rw [h]; decide⟩)
        let p₁ := evenOddModalList (args ⟨1, by rw [h]; decide⟩)
        (p₀.1 ++ p₁.1, p₀.2 ++ p₁.2)
      else ([], [])

section ModalLists
variable {V : Type u}

/-- List `E_ψ` of modal subformulas `λ` such that `◇λ` occurs at even negation depth in `ψ`. -/
def evenModalList (ψ : ModalBasisFormula deMorganBasis V) :
    List (ModalBasisFormula deMorganBasis V) := (evenOddModalList ψ).1

/-- List `O_ψ` of modal subformulas `λ` such that `◇λ` occurs at odd negation depth in `ψ`. -/
def oddModalList (ψ : ModalBasisFormula deMorganBasis V) :
    List (ModalBasisFormula deMorganBasis V) := (evenOddModalList ψ).2

theorem evenModalList_def (ψ : ModalBasisFormula deMorganBasis V) :
    evenModalList ψ = (evenOddModalList ψ).1 := by rfl
theorem oddModalList_def (ψ : ModalBasisFormula deMorganBasis V) :
    oddModalList ψ = (evenOddModalList ψ).2 := by rfl

@[simp] theorem evenModalList_var (p : V) :
    evenModalList (.var p : ModalBasisFormula deMorganBasis V) = [] := by rfl
@[simp] theorem oddModalList_var (p : V) :
    oddModalList (.var p : ModalBasisFormula deMorganBasis V) = [] := by rfl
@[simp] theorem evenModalList_dia (lam : ModalBasisFormula deMorganBasis V) :
    evenModalList (.dia lam) = [lam] := by rfl
@[simp] theorem oddModalList_dia (lam : ModalBasisFormula deMorganBasis V) :
    oddModalList (.dia lam) = [] := by rfl
private lemma evenOddModalList_verum (h : verum ∈ deMorganBasis) :
    evenOddModalList (ModalBasisFormula.verum h : ModalBasisFormula deMorganBasis V) =
      ([], []) := by
  change evenOddModalList (.app verum h Fin.elim0) = ([], [])
  simp [evenOddModalList, show verum ≠ neg by decide, show verum ≠ conj by decide,
    show verum ≠ disj by decide]
private lemma evenOddModalList_falsum (h : falsum ∈ deMorganBasis) :
    evenOddModalList (ModalBasisFormula.falsum h : ModalBasisFormula deMorganBasis V) =
      ([], []) := by
  change evenOddModalList (.app falsum h Fin.elim0) = ([], [])
  simp [evenOddModalList, show falsum ≠ neg by decide, show falsum ≠ conj by decide,
    show falsum ≠ disj by decide]
private lemma evenOddModalList_neg (h : neg ∈ deMorganBasis)
    (α : ModalBasisFormula deMorganBasis V) :
    evenOddModalList (ModalBasisFormula.neg h α) =
      ((evenOddModalList α).2, (evenOddModalList α).1) := by
  change evenOddModalList (.app neg h (fun _ ↦ α)) = _
  simp [evenOddModalList]
private lemma evenOddModalList_conj (h : conj ∈ deMorganBasis)
    (α β : ModalBasisFormula deMorganBasis V) :
    evenOddModalList (ModalBasisFormula.conj h α β) =
      ((evenOddModalList α).1 ++ (evenOddModalList β).1,
       (evenOddModalList α).2 ++ (evenOddModalList β).2) := by
  change evenOddModalList (.app conj h (Fin.cons α (fun _ ↦ β))) = _
  simp [evenOddModalList, show conj ≠ neg by decide]
private lemma evenOddModalList_disj (h : disj ∈ deMorganBasis)
    (α β : ModalBasisFormula deMorganBasis V) :
    evenOddModalList (ModalBasisFormula.disj h α β) =
      ((evenOddModalList α).1 ++ (evenOddModalList β).1,
       (evenOddModalList α).2 ++ (evenOddModalList β).2) := by
  change evenOddModalList (.app disj h (Fin.cons α (fun _ ↦ β))) = _
  simp [evenOddModalList, show disj ≠ neg by decide, show disj ≠ conj by decide]

@[simp] theorem evenModalList_verum (h : verum ∈ deMorganBasis) :
    evenModalList (ModalBasisFormula.verum h : ModalBasisFormula deMorganBasis V) = [] :=
  congrArg Prod.fst (evenOddModalList_verum h)
@[simp] theorem oddModalList_verum (h : verum ∈ deMorganBasis) :
    oddModalList (ModalBasisFormula.verum h : ModalBasisFormula deMorganBasis V) = [] :=
  congrArg Prod.snd (evenOddModalList_verum h)
@[simp] theorem evenModalList_falsum (h : falsum ∈ deMorganBasis) :
    evenModalList (ModalBasisFormula.falsum h : ModalBasisFormula deMorganBasis V) = [] :=
  congrArg Prod.fst (evenOddModalList_falsum h)
@[simp] theorem oddModalList_falsum (h : falsum ∈ deMorganBasis) :
    oddModalList (ModalBasisFormula.falsum h : ModalBasisFormula deMorganBasis V) = [] :=
  congrArg Prod.snd (evenOddModalList_falsum h)
@[simp] theorem evenModalList_neg (h : neg ∈ deMorganBasis)
    (α : ModalBasisFormula deMorganBasis V) :
    evenModalList (ModalBasisFormula.neg h α) = oddModalList α :=
  congrArg Prod.fst (evenOddModalList_neg h α)
@[simp] theorem oddModalList_neg (h : neg ∈ deMorganBasis)
    (α : ModalBasisFormula deMorganBasis V) :
    oddModalList (ModalBasisFormula.neg h α) = evenModalList α :=
  congrArg Prod.snd (evenOddModalList_neg h α)
@[simp] theorem evenModalList_conj (h : conj ∈ deMorganBasis)
    (α β : ModalBasisFormula deMorganBasis V) :
    evenModalList (ModalBasisFormula.conj h α β) = evenModalList α ++ evenModalList β :=
  congrArg Prod.fst (evenOddModalList_conj h α β)
@[simp] theorem oddModalList_conj (h : conj ∈ deMorganBasis)
    (α β : ModalBasisFormula deMorganBasis V) :
    oddModalList (ModalBasisFormula.conj h α β) = oddModalList α ++ oddModalList β :=
  congrArg Prod.snd (evenOddModalList_conj h α β)
@[simp] theorem evenModalList_disj (h : disj ∈ deMorganBasis)
    (α β : ModalBasisFormula deMorganBasis V) :
    evenModalList (ModalBasisFormula.disj h α β) = evenModalList α ++ evenModalList β :=
  congrArg Prod.fst (evenOddModalList_disj h α β)
@[simp] theorem oddModalList_disj (h : disj ∈ deMorganBasis)
    (α β : ModalBasisFormula deMorganBasis V) :
    oddModalList (ModalBasisFormula.disj h α β) = oddModalList α ++ oddModalList β :=
  congrArg Prod.snd (evenOddModalList_disj h α β)

end ModalLists

private lemma app_neg_eq {F : Set BooleanOp} {V : Type u} (hf : neg ∈ F)
    (a : Fin neg.arity → ModalBasisFormula F V) :
    ModalBasisFormula.app neg hf a = ModalBasisFormula.neg hf (a ⟨0, by decide⟩) :=
  congrArg _ (funext fun i ↦ by fin_cases i; rfl)
private lemma app_conj_eq {F : Set BooleanOp} {V : Type u} (hf : conj ∈ F)
    (a : Fin conj.arity → ModalBasisFormula F V) :
    ModalBasisFormula.app conj hf a =
      ModalBasisFormula.conj hf (a ⟨0, by decide⟩) (a ⟨1, by decide⟩) :=
  congrArg _ (funext fun i ↦ by fin_cases i <;> rfl)
private lemma app_disj_eq {F : Set BooleanOp} {V : Type u} (hf : disj ∈ F)
    (a : Fin disj.arity → ModalBasisFormula F V) :
    ModalBasisFormula.app disj hf a =
      ModalBasisFormula.disj hf (a ⟨0, by decide⟩) (a ⟨1, by decide⟩) :=
  congrArg _ (funext fun i ↦ by fin_cases i <;> rfl)
private lemma app_verum_eq {F : Set BooleanOp} {V : Type u} (hf : verum ∈ F)
    (a : Fin verum.arity → ModalBasisFormula F V) :
    ModalBasisFormula.app verum hf a = ModalBasisFormula.verum hf :=
  congrArg _ (funext fun i ↦ Fin.elim0 i)
private lemma app_falsum_eq {F : Set BooleanOp} {V : Type u} (hf : falsum ∈ F)
    (a : Fin falsum.arity → ModalBasisFormula F V) :
    ModalBasisFormula.app falsum hf a = ModalBasisFormula.falsum hf :=
  congrArg _ (funext fun i ↦ Fin.elim0 i)

/-- The sum of `◇`-counts over `evenModalList ψ` and `oddModalList ψ` is at most
`ψ.diaCount`. -/
theorem diaCount_sum_even_odd_le {V : Type u} (ψ : ModalBasisFormula deMorganBasis V) :
    ((evenModalList ψ).map diaCount).sum + ((oddModalList ψ).map diaCount).sum ≤ ψ.diaCount := by
  induction ψ with
  | var _ => simp
  | dia _ => simp
  | app f hf a ih =>
    rcases mem_deMorganBasis_iff.mp hf with rfl | rfl | rfl | rfl | rfl
    · rw [app_neg_eq]
      have h0 := ih ⟨0, by decide⟩
      simp only [evenModalList_neg, oddModalList_neg, diaCount_neg]; omega
    · rw [app_conj_eq]
      have h0 := ih ⟨0, by decide⟩; have h1 := ih ⟨1, by decide⟩
      simp only [evenModalList_conj, oddModalList_conj, List.map_append, List.sum_append,
        diaCount_conj]; omega
    · rw [app_disj_eq]
      have h0 := ih ⟨0, by decide⟩; have h1 := ih ⟨1, by decide⟩
      simp only [evenModalList_disj, oddModalList_disj, List.map_append, List.sum_append,
        diaCount_disj]; omega
    · rw [app_verum_eq]; simp
    · rw [app_falsum_eq]; simp

/-- Satisfaction preservation for `ML[deMorganBasis]` under atomic equivalence, forward
`evenModalList` preservation, and backward `oddModalList` preservation. -/
theorem satisfies_of_evenModal_oddModal {V : Type u}
    {S : PointedKripke.{w₁, u} V} {T : PointedKripke.{w₂, u} V}
    {ψ : ModalBasisFormula deMorganBasis V}
    (hvar : ∀ q : V, S.init ∈ S.val q ↔ T.init ∈ T.val q)
    (heven : ∀ lam ∈ evenModalList ψ, S.Models (.dia lam) → T.Models (.dia lam))
    (hodd : ∀ lam ∈ oddModalList ψ, T.Models (.dia lam) → S.Models (.dia lam)) :
    S.Models ψ → T.Models ψ := by
  suffices h :
      ((∀ lam ∈ evenModalList ψ, S.Models (.dia lam) → T.Models (.dia lam)) →
       (∀ lam ∈ oddModalList ψ, T.Models (.dia lam) → S.Models (.dia lam)) →
       S.Models ψ → T.Models ψ) ∧
      ((∀ lam ∈ evenModalList ψ, T.Models (.dia lam) → S.Models (.dia lam)) →
       (∀ lam ∈ oddModalList ψ, S.Models (.dia lam) → T.Models (.dia lam)) →
       T.Models ψ → S.Models ψ) from
    h.1 heven hodd
  clear heven hodd
  induction ψ with
  | var q => exact ⟨fun _ _ ↦ (hvar q).mp, fun _ _ ↦ (hvar q).mpr⟩
  | dia lam => exact ⟨fun he _ ↦ he lam (by simp), fun he _ ↦ he lam (by simp)⟩
  | app f hf a ih =>
    rcases mem_deMorganBasis_iff.mp hf with rfl | rfl | rfl | rfl | rfl
    · rw [app_neg_eq]; obtain ⟨ih1, ih2⟩ := ih ⟨0, by decide⟩
      refine ⟨fun he ho hS ↦ (models_neg T hf _).mpr fun hT ↦ ?_,
          fun he ho hT ↦ (models_neg S hf _).mpr fun hS ↦ ?_⟩ <;>
        simp only [evenModalList_neg, oddModalList_neg] at he ho
      · exact (models_neg S hf _).mp hS (ih2 ho he hT)
      · exact (models_neg T hf _).mp hT (ih1 ho he hS)
    · rw [app_conj_eq]
      obtain ⟨ih01, ih02⟩ := ih ⟨0, by decide⟩; obtain ⟨ih11, ih12⟩ := ih ⟨1, by decide⟩
      refine ⟨fun he ho hS ↦ ?_, fun he ho hT ↦ ?_⟩ <;>
        simp only [evenModalList_conj, oddModalList_conj, List.mem_append] at he ho
      · exact (models_conj T hf _ _).mpr
          ⟨ih01 (fun x hx ↦ he x (.inl hx)) (fun x hx ↦ ho x (.inl hx))
            ((models_conj S hf _ _).mp hS).1,
           ih11 (fun x hx ↦ he x (.inr hx)) (fun x hx ↦ ho x (.inr hx))
            ((models_conj S hf _ _).mp hS).2⟩
      · exact (models_conj S hf _ _).mpr
          ⟨ih02 (fun x hx ↦ he x (.inl hx)) (fun x hx ↦ ho x (.inl hx))
            ((models_conj T hf _ _).mp hT).1,
           ih12 (fun x hx ↦ he x (.inr hx)) (fun x hx ↦ ho x (.inr hx))
            ((models_conj T hf _ _).mp hT).2⟩
    · rw [app_disj_eq]
      obtain ⟨ih01, ih02⟩ := ih ⟨0, by decide⟩; obtain ⟨ih11, ih12⟩ := ih ⟨1, by decide⟩
      refine ⟨fun he ho hS ↦ ?_, fun he ho hT ↦ ?_⟩ <;>
        simp only [evenModalList_disj, oddModalList_disj, List.mem_append] at he ho
      · exact ((models_disj S hf _ _).mp hS).elim
          (fun h0 ↦ (models_disj T hf _ _).mpr (.inl
            (ih01 (fun x hx ↦ he x (.inl hx)) (fun x hx ↦ ho x (.inl hx)) h0)))
          (fun h1 ↦ (models_disj T hf _ _).mpr (.inr
            (ih11 (fun x hx ↦ he x (.inr hx)) (fun x hx ↦ ho x (.inr hx)) h1)))
      · exact ((models_disj T hf _ _).mp hT).elim
          (fun h0 ↦ (models_disj S hf _ _).mpr (.inl
            (ih02 (fun x hx ↦ he x (.inl hx)) (fun x hx ↦ ho x (.inl hx)) h0)))
          (fun h1 ↦ (models_disj S hf _ _).mpr (.inr
            (ih12 (fun x hx ↦ he x (.inr hx)) (fun x hx ↦ ho x (.inr hx)) h1)))
    · rw [app_verum_eq]; exact ⟨fun _ _ h ↦ h, fun _ _ h ↦ h⟩
    · rw [app_falsum_eq]; exact ⟨fun _ _ h ↦ h, fun _ _ h ↦ h⟩

/-! ### Exponential Lower Bound in `classT` -/

private lemma models_iff_of_diaCount_eq_zero {V : Type u}
    {S : PointedKripke.{w₁, u} V} {T : PointedKripke.{w₂, u} V}
    (hvar : ∀ q : V, S.init ∈ S.val q ↔ T.init ∈ T.val q)
    {F : Set BooleanOp} (ψ : ModalBasisFormula F V) (hdia : ψ.diaCount = 0) :
    S.Models ψ ↔ T.Models ψ := by
  induction ψ with
  | var q => exact hvar q
  | dia _ => simp at hdia
  | app f _ a ih =>
    simp only [diaCount_app, Finset.sum_eq_zero_iff, Finset.mem_univ, true_implies] at hdia
    classical
    simp only [models_app]
    exact iff_of_eq (congrArg (f · = true)
      (funext fun i ↦ decide_eq_decide.mpr (ih i (hdia i))))

private lemma sum_map_filter_le {α : Type*} (l : List α) (f : α → ℕ) (p : α → Bool) :
    ((l.filter p).map f).sum ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [List.filter_cons]; split_ifs <;> simp <;> omega

private lemma exists_glued_structure {V : Type u} {p₀ p₁ p : V}
    (hp01 : p₀ ≠ p₁) (hp0 : p₀ ≠ p) (hp1 : p₁ ≠ p) {n : ℕ}
    (ih : ∀ χ : ModalBasisFormula deMorganBasis V,
      EquivIn (classT : Set (PointedKripke.{w, u} V)) χ (phiSeq p₀ p₁ p n) →
      2 ^ n ≤ χ.diaCount)
    (L : List (ModalBasisFormula deMorganBasis V)) (hL_sum : (L.map diaCount).sum < 2 ^ n)
    (pAtRoots : Bool) :
    ∃ (S : PointedKripke.{w, u} V) (κ ι : S.World),
      S.rel.IsRefl ∧ (∀ q : V, ι ∈ S.val q ↔ κ ∈ S.val q) ∧
      (if pAtRoots then
          S.SatisfiesAt ι (phiSeq p₀ p₁ p (n + 1)) ∧ ¬ S.SatisfiesAt κ (phiSeq p₀ p₁ p (n + 1))
        else
          ¬ S.SatisfiesAt ι (phiSeq p₀ p₁ p (n + 1)) ∧ S.SatisfiesAt κ (phiSeq p₀ p₁ p (n + 1))) ∧
      (∀ lam : ModalBasisFormula deMorganBasis V,
        S.SatisfiesAt κ (.dia lam) → S.SatisfiesAt ι (.dia lam)) ∧
      (∀ lam ∈ L, S.SatisfiesAt ι (.dia lam) → S.SatisfiesAt κ (.dia lam)) := by
  classical
  let Lstar := L.filter
    (fun lam ↦ decide (EntailsIn (classT : Set (PointedKripke.{w, u} V)) lam (phiSeq p₀ p₁ p n)))
  let δ : ModalBasisFormula deMorganBasis V :=
    disjList falsum_mem_deMorganBasis disj_mem_deMorganBasis Lstar
  have hδ_lt : δ.diaCount < 2 ^ n := by
    rw [diaCount_disjList_eq_sum]
    exact (sum_map_filter_le L diaCount _).trans_lt hL_sum
  have hnot_eq : ¬ EquivIn (classT : Set (PointedKripke.{w, u} V)) δ (phiSeq p₀ p₁ p n) :=
    fun h ↦ absurd (ih δ h) (Nat.not_le.mpr hδ_lt)
  have hδ_ent : EntailsIn (classT : Set (PointedKripke.{w, u} V)) δ (phiSeq p₀ p₁ p n) := by
    intro T hT hmod
    obtain ⟨lam, hmem, hlam⟩ := (models_disjList T _ _ Lstar).mp hmod
    simp only [Lstar, List.mem_filter, decide_eq_true_eq] at hmem
    exact hmem.2 T hT hlam
  have hnot_ent : ¬ EntailsIn (classT : Set (PointedKripke.{w, u} V)) (phiSeq p₀ p₁ p n) δ :=
    fun h ↦ hnot_eq ⟨hδ_ent, h⟩
  simp only [entailsIn_iff] at hnot_ent; push Not at hnot_ent
  obtain ⟨Sα, hSα_T, hSα_phi, hSα_not_δ⟩ := hnot_ent
  have hSα_not_lam : ∀ lam ∈ Lstar, ¬ Sα.Models lam := fun lam hmem hmod ↦
    hSα_not_δ ((models_disjList Sα _ _ Lstar).mpr ⟨lam, hmem, hmod⟩)
  let I : Type := {i : Fin L.length //
    ¬ EntailsIn (classT : Set (PointedKripke.{w, u} V)) L[i.val] (phiSeq p₀ p₁ p n)}
  have hI_ex : ∀ i : I, ∃ T ∈ (classT : Set (PointedKripke.{w, u} V)),
      T.Models L[i.1.val] ∧ ¬ T.Models (phiSeq p₀ p₁ p n) := fun i ↦ by
    have hnot := i.2; simp only [entailsIn_iff] at hnot; push Not at hnot; exact hnot
  let Sβ : I → PointedKripke.{w, u} V := fun i ↦ (hI_ex i).choose
  have hSβ_T : ∀ i, Sβ i ∈ (classT : Set (PointedKripke.{w, u} V)) :=
    fun i ↦ (hI_ex i).choose_spec.1
  have hSβ_mod : ∀ i, (Sβ i).Models L[i.1.val] := fun i ↦ (hI_ex i).choose_spec.2.1
  have hSβ_not : ∀ i, ¬ (Sβ i).Models (phiSeq p₀ p₁ p n) := fun i ↦ (hI_ex i).choose_spec.2.2
  let W : Type w := ULift.{w} Bool ⊕ Sα.World ⊕ (Σ i : I, (Sβ i).World)
  let R : SetRel W W := {e | match e.1, e.2 with
    | .inl a, .inl b => a = b ∨ (a.down = false ∧ b.down = true)
    | .inl a, .inr (.inl y) => a.down = false ∧ y = Sα.init
    | .inl _, .inr (.inr ⟨i, y⟩) => y = (Sβ i).init
    | .inr (.inl x), .inr (.inl y) => (x, y) ∈ Sα.rel
    | .inr (.inr p'), .inr (.inr q') => ∃ h : p'.1 = q'.1, (h ▸ p'.2, q'.2) ∈ (Sβ q'.1).rel
    | _, _ => False}
  let sPar : V := if (n + 1) % 2 = 0 then p₀ else p₁
  let val : V → Set W := fun q ↦ {w | match w with
    | .inl _ => q = sPar ∨ (pAtRoots = true ∧ q = p)
    | .inr (.inl x) => x ∈ Sα.val q
    | .inr (.inr ⟨i, x⟩) => x ∈ (Sβ i).val q}
  let ι : W := .inl ⟨false⟩; let κ : W := .inl ⟨true⟩
  let S : PointedKripke.{w, u} V := ⟨W, R, val, ι⟩
  have hS_refl : S.rel.IsRefl := ⟨fun x ↦ by
    rcases x with a | x | ⟨i, x⟩
    · exact Or.inl rfl
    · exact (mem_classT.mp hSα_T).refl x
    · exact ⟨rfl, (mem_classT.mp (hSβ_T i)).refl x⟩⟩
  have hmα : Sα.rel.IsBoundedMorphism Sα.val S.rel S.val (fun x ↦ .inr (.inl x)) := by
    refine ⟨fun _ _ ↦ Iff.rfl, fun _ _ h ↦ h, fun x u hu ↦ ?_⟩
    rcases u with b | y | ⟨j, y⟩ <;> [exact False.elim hu; exact ⟨y, hu, rfl⟩; exact False.elim hu]
  have hmβ : ∀ i : I,
      (Sβ i).rel.IsBoundedMorphism (Sβ i).val S.rel S.val (fun x ↦ .inr (.inr ⟨i, x⟩)) := by
    intro i; refine ⟨fun _ _ ↦ Iff.rfl, fun _ _ h ↦ ⟨rfl, h⟩, fun x u hu ↦ ?_⟩
    rcases u with b | y | ⟨j, y⟩ <;> [exact False.elim hu; exact False.elim hu;
      (rcases hu with ⟨h, hy⟩; dsimp only at h hy; cases h; exact ⟨y, hy, rfl⟩)]
  have hrPar_ne_s : (if n % 2 = 0 then p₀ else p₁) ≠ sPar := by
    dsimp only [sPar]
    rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
    · simp [h0, show (n + 1) % 2 ≠ 0 by omega, hp01]
    · simp [h1, show (n + 1) % 2 = 0 by omega, hp01.symm]
  have hrPar_ne_p : (if n % 2 = 0 then p₀ else p₁) ≠ p := by split_ifs <;> [exact hp0; exact hp1]
  have hroot_not_rPar : ∀ b : ULift.{w} Bool,
      (.inl b : W) ∉ S.val (if n % 2 = 0 then p₀ else p₁) := by
    rintro b (h | ⟨_, h⟩) <;> [exact hrPar_ne_s h; exact hrPar_ne_p h]
  have hι_dia : S.SatisfiesAt ι (.dia (phiSeq p₀ p₁ p n)) :=
    ⟨.inr (.inl Sα.init), ⟨rfl, rfl⟩, (hmα.satisfiesAt_iff Sα.init _).mp hSα_phi⟩
  have hκ_not_dia : ¬ S.SatisfiesAt κ (.dia (phiSeq p₀ p₁ p n)) := by
    rintro ⟨w, hκw, hw⟩
    rcases w with b | y | ⟨i, y⟩
    · exact hroot_not_rPar b (phiSeq_entails_parity hw)
    · cases hκw.1
    · have hy : y = (Sβ i).init := hκw; subst hy
      exact hSβ_not i ((hmβ i).satisfiesAt_iff (Sβ i).init _ |>.mpr hw)
  have hι_sPar : ι ∈ S.val sPar := Or.inl rfl; have hκ_sPar : κ ∈ S.val sPar := Or.inl rfl
  have hroots_phi : if pAtRoots then
      S.SatisfiesAt ι (phiSeq p₀ p₁ p (n + 1)) ∧ ¬ S.SatisfiesAt κ (phiSeq p₀ p₁ p (n + 1))
    else
      ¬ S.SatisfiesAt ι (phiSeq p₀ p₁ p (n + 1)) ∧ S.SatisfiesAt κ (phiSeq p₀ p₁ p (n + 1)) := by
    cases hpat : pAtRoots <;>
      simp only [phiSeq_succ, satisfiesAt_conj, satisfiesAt_var, satisfiesAt_biimp]
    · have hroot_not_p : ∀ b : ULift.{w} Bool, (.inl b : W) ∉ S.val p := by
        rintro b (h | ⟨hfalse, _⟩)
        · exact absurd h (by dsimp only [sPar]; split_ifs <;> [exact hp0.symm; exact hp1.symm])
        · simp [hpat] at hfalse
      refine ⟨fun ⟨_, hiff⟩ ↦ hroot_not_p ⟨false⟩ (hiff.mpr hι_dia), hκ_sPar, ?_⟩
      exact ⟨fun h ↦ absurd h (hroot_not_p ⟨true⟩), fun h ↦ absurd h hκ_not_dia⟩
    · have hι_p : ι ∈ S.val p := Or.inr ⟨hpat, rfl⟩; have hκ_p : κ ∈ S.val p := Or.inr ⟨hpat, rfl⟩
      refine ⟨⟨hι_sPar, ⟨fun _ ↦ hι_dia, fun _ ↦ hι_p⟩⟩, fun ⟨_, hiff⟩ ↦ ?_⟩
      exact hκ_not_dia (hiff.mp hκ_p)
  have hκ_to_ι : ∀ lam : ModalBasisFormula deMorganBasis V,
      S.SatisfiesAt κ (.dia lam) → S.SatisfiesAt ι (.dia lam) := by
    rintro lam ⟨w, hκw, hw⟩
    rcases w with b | y | ⟨i, y⟩
    · rcases hκw with rfl | ⟨hf, _⟩ <;> [exact ⟨κ, Or.inr ⟨rfl, rfl⟩, hw⟩; cases hf]
    · cases hκw.1
    · have hy : y = (Sβ i).init := hκw; subst hy; exact ⟨.inr (.inr ⟨i, (Sβ i).init⟩), rfl, hw⟩
  have hι_to_κ : ∀ lam ∈ L, S.SatisfiesAt ι (.dia lam) → S.SatisfiesAt κ (.dia lam) := by
    intro lam hmem ⟨w, hιw, hw⟩
    by_cases hent : EntailsIn (classT : Set (PointedKripke.{w, u} V)) lam (phiSeq p₀ p₁ p n)
    · have hmem_star : lam ∈ Lstar := List.mem_filter.mpr ⟨hmem, decide_eq_true hent⟩
      exfalso
      rcases w with b | y | ⟨i, y⟩
      · have hmod : (S.withInit (.inl b)).Models lam := (models_withInit S (.inl b) _).mpr hw
        have hphi := (models_withInit S (.inl b) _).mp (hent (S.withInit (.inl b)) hS_refl hmod)
        exact hroot_not_rPar b (phiSeq_entails_parity hphi)
      · obtain ⟨_, rfl⟩ := hιw
        exact hSα_not_lam lam hmem_star ((hmα.satisfiesAt_iff Sα.init _).mpr hw)
      · have hy : y = (Sβ i).init := hιw; subst hy
        exact hSβ_not i (hent (Sβ i) (hSβ_T i) ((hmβ i).satisfiesAt_iff (Sβ i).init _ |>.mpr hw))
    · obtain ⟨k, hlt, hk⟩ := List.mem_iff_getElem.mp hmem
      let i : I := ⟨⟨k, hlt⟩, hk ▸ hent⟩
      have hmod : (Sβ i).Models lam := by simpa [i, hk] using hSβ_mod i
      exact ⟨.inr (.inr ⟨i, (Sβ i).init⟩), rfl, ((hmβ i).satisfiesAt_iff (Sβ i).init _).mp hmod⟩
  exact ⟨S, κ, ι, hS_refl, fun _ ↦ Iff.rfl, hroots_phi, hκ_to_ι, hι_to_κ⟩

/-- For pairwise distinct `p₀, p₁, p`, any `ML[deMorganBasis]`-formula equivalent to `φ_n` over
`classT` contains at least `2 ^ n` occurrences of `◇`. -/
theorem two_pow_le_diaCount_of_equivIn_classT {V : Type u} {p₀ p₁ p : V}
    (hp01 : p₀ ≠ p₁) (hp0 : p₀ ≠ p) (hp1 : p₁ ≠ p) :
    ∀ (n : ℕ) (ψ : ModalBasisFormula deMorganBasis V),
      EquivIn (classT : Set (PointedKripke.{w, u} V)) ψ (phiSeq p₀ p₁ p n) →
      2 ^ n ≤ ψ.diaCount
  | 0, ψ, heq => by
    classical
    by_contra hlt
    have hdia0 : ψ.diaCount = 0 := by omega
    let R₀ : SetRel (ULift.{w} (Fin 3)) (ULift.{w} (Fin 3)) :=
      {e | e.1 = e.2 ∨ (e.1.down = 0 ∧ e.2.down = 1)}
    let V₀ : V → Set (ULift.{w} (Fin 3)) := fun q ↦ if q = p₀ then {⟨0⟩, ⟨2⟩} else ∅
    let S₀ : PointedKripke.{w, u} V := ⟨ULift.{w} (Fin 3), R₀, V₀, ⟨0⟩⟩
    have hS₀_refl : S₀.rel.IsRefl := ⟨fun _ ↦ Or.inl rfl⟩
    have h0_phi : (S₀.withInit ⟨0⟩).Models (phiSeq p₀ p₁ p 0) := by
      simp only [models_withInit, phiSeq_zero, satisfiesAt_conj, satisfiesAt_var, satisfiesAt_dia,
        satisfiesAt_neg]
      refine ⟨by simp [S₀, V₀], ⟨1⟩, Or.inr ⟨rfl, rfl⟩, by simp [S₀, V₀]⟩
    have h2_not_phi : ¬ (S₀.withInit ⟨2⟩).Models (phiSeq p₀ p₁ p 0) := by
      simp only [models_withInit, phiSeq_zero, satisfiesAt_conj, satisfiesAt_var, satisfiesAt_dia,
        satisfiesAt_neg]
      rintro ⟨_, ⟨w, hwrel, hwnot⟩⟩
      rcases hwrel with h | ⟨h0, _⟩ <;>
        [exact hwnot (by dsimp only at h; rw [← h]; simp [S₀, V₀]); simp at h0]
    have h0_ψ : (S₀.withInit ⟨0⟩).Models ψ :=
      (equivIn_iff.mp heq (S₀.withInit ⟨0⟩) hS₀_refl).mpr h0_phi
    have hvar : ∀ q : V, (S₀.withInit ⟨0⟩).init ∈ (S₀.withInit ⟨0⟩).val q ↔
        (S₀.withInit ⟨2⟩).init ∈ (S₀.withInit ⟨2⟩).val q := fun q ↦ by
      simp only [withInit_init, withInit_val, S₀, V₀]
      split_ifs <;> [exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ Or.inl rfl⟩; rfl]
    exact h2_not_phi ((equivIn_iff.mp heq (S₀.withInit ⟨2⟩) hS₀_refl).mp
      ((models_iff_of_diaCount_eq_zero hvar ψ hdia0).mp h0_ψ))
  | n + 1, ψ, heq => by
    by_contra hlt
    have hlt' : ψ.diaCount < 2 ^ (n + 1) := Nat.lt_of_not_ge hlt
    have hsum := diaCount_sum_even_odd_le ψ
    have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [pow_succ, Nat.mul_two]
    have hcases : ((oddModalList ψ).map diaCount).sum < 2 ^ n ∨
        ((evenModalList ψ).map diaCount).sum < 2 ^ n := by omega
    have ih : ∀ χ : ModalBasisFormula deMorganBasis V,
        EquivIn (classT : Set (PointedKripke.{w, u} V)) χ (phiSeq p₀ p₁ p n) →
        2 ^ n ≤ χ.diaCount := fun χ hχ ↦ two_pow_le_diaCount_of_equivIn_classT hp01 hp0 hp1 n χ hχ
    rcases hcases with hodd_lt | heven_lt
    · obtain ⟨S, κ, ι, hS_T, hvar, hroots, hκ_to_ι, hι_to_κ⟩ :=
        exists_glued_structure hp01 hp0 hp1 ih (oddModalList ψ) hodd_lt false
      simp only [Bool.false_eq_true, ↓reduceIte] at hroots
      have hκ_ψ := (equivIn_iff.mp heq (S.withInit κ) hS_T).mpr
        ((models_withInit S κ _).mpr hroots.2)
      have hι_ψ : (S.withInit ι).Models ψ :=
        satisfies_of_evenModal_oddModal (fun q ↦ (hvar q).symm)
          (fun lam _ hlam ↦ (models_withInit S ι _).mpr
            (hκ_to_ι lam ((models_withInit S κ _).mp hlam)))
          (fun lam hmem hlam ↦ (models_withInit S κ _).mpr
            (hι_to_κ lam hmem ((models_withInit S ι _).mp hlam))) hκ_ψ
      exact hroots.1 ((models_withInit S ι _).mp ((equivIn_iff.mp heq (S.withInit ι) hS_T).mp hι_ψ))
    · obtain ⟨S, κ, ι, hS_T, hvar, hroots, hκ_to_ι, hι_to_κ⟩ :=
        exists_glued_structure hp01 hp0 hp1 ih (evenModalList ψ) heven_lt true
      simp only [↓reduceIte] at hroots
      have hι_ψ := (equivIn_iff.mp heq (S.withInit ι) hS_T).mpr
        ((models_withInit S ι _).mpr hroots.1)
      have hκ_ψ : (S.withInit κ).Models ψ :=
        satisfies_of_evenModal_oddModal hvar
          (fun lam hmem hlam ↦ (models_withInit S κ _).mpr
            (hι_to_κ lam hmem ((models_withInit S ι _).mp hlam)))
          (fun lam _ hlam ↦ (models_withInit S ι _).mpr
            (hκ_to_ι lam ((models_withInit S κ _).mp hlam))) hι_ψ
      exact hroots.2 ((models_withInit S κ _).mp ((equivIn_iff.mp heq (S.withInit κ) hS_T).mp hκ_ψ))

/-- For pairwise distinct `p₀, p₁, p`, any `ML[deMorganBasis]`-formula equivalent to `φ_n` over
`classT` has syntax-tree size at least `2 ^ n`. -/
theorem two_pow_le_size_of_equivIn_classT {V : Type u} {p₀ p₁ p : V}
    (hp01 : p₀ ≠ p₁) (hp0 : p₀ ≠ p) (hp1 : p₁ ≠ p) (n : ℕ)
    (ψ : ModalBasisFormula deMorganBasis V)
    (heq : EquivIn (classT : Set (PointedKripke.{w, u} V)) ψ (phiSeq p₀ p₁ p n)) :
    2 ^ n ≤ ψ.size :=
  (two_pow_le_diaCount_of_equivIn_classT hp01 hp0 hp1 n ψ heq).trans ψ.diaCount_le_size

/-! ### Non-Existence of Sub-Exponential and Polynomial Translations -/

private lemma varCount_eq_one_of_isPLRepresentationAt {V : Type u} {G : Set BooleanOp}
    {f : BooleanOp} {i : Fin f.arity} {q : Fin f.arity → V} {ω : PropBasisFormula G V}
    (h : IsPLRepresentationAt G f i q ω)
    (hdep : ∃ a : Fin f.arity → Bool,
      f (Function.update a i false) ≠ f (Function.update a i true)) :
    ω.varCount (q i) = 1 := by
  classical
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h.2.2.2 with h0 | h1
  · exfalso
    have hnot : q i ∉ ω.vars := PropBasisFormula.varCount_eq_zero_iff.mp h0
    obtain ⟨a, hne⟩ := hdep
    let base := PropBasisFormula.tupleVal q a
    have hev : ω.eval (Function.update base (q i) false) =
        ω.eval (Function.update base (q i) true) :=
      PropBasisFormula.eval_congr fun r hr ↦ by
        simp [Function.update_of_ne (fun hEq : r = q i ↦ hnot (hEq ▸ hr))]
    have hcomp : ∀ b : Bool, (Function.update base (q i) b) ∘ q = Function.update a i b := by
      intro b; ext j; by_cases hji : j = i
      · subst hji; simp
      · simp [Function.update_of_ne hji, Function.update_of_ne (h.1.ne hji), base,
          PropBasisFormula.tupleVal_apply h.1]
    rw [h.eval_eq, h.eval_eq, hcomp false, hcomp true] at hev
    exact hne hev
  · exact h1

private noncomputable def tildePhiSeq {V : Type u} {G : Set BooleanOp}
    (ωNeg ωAnd ωIff : PropBasisFormula G V) (p₀ p₁ p : V)
    (q₁ : Fin 1 → V) (q₂ : Fin 2 → V) : ℕ → ModalBasisFormula G V
  | 0 => substTemplate ωAnd q₂
      (Fin.cons (.var p₀) (fun _ ↦ .dia (substTemplate ωNeg q₁ (fun _ ↦ .var p₀))))
  | n + 1 => substTemplate ωAnd q₂
      (Fin.cons (.var (if (n + 1) % 2 = 0 then p₀ else p₁))
        (fun _ ↦ substTemplate ωIff q₂
          (Fin.cons (.var p) (fun _ ↦ .dia (tildePhiSeq ωNeg ωAnd ωIff p₀ p₁ p q₁ q₂ n)))))

private lemma tildePhiSeq_equiv {V : Type u} {G : Set BooleanOp}
    {ωNeg ωAnd ωIff : PropBasisFormula G V} (p₀ p₁ p : V)
    {q₁ : Fin 1 → V} {q₂ : Fin 2 → V}
    (hNeg : IsPLRepresentationAt G neg ⟨0, by decide⟩ q₁ ωNeg)
    (hAnd : IsPLRepresentationAt G conj ⟨1, by decide⟩ q₂ ωAnd)
    (hIff : IsPLRepresentationAt G biimp ⟨1, by decide⟩ q₂ ωIff) :
    ∀ n : ℕ, EquivIn (classK : Set (PointedKripke.{w, u} V))
      (tildePhiSeq ωNeg ωAnd ωIff p₀ p₁ p q₁ q₂ n) (phiSeq p₀ p₁ p n)
  | 0 => by
    have hneg_eq : EquivIn (classK : Set (PointedKripke.{w, u} V))
        (substTemplate ωNeg q₁ (fun _ ↦ .var p₀))
        (ModalBasisFormula.neg
          (deMorganBasis_subset_extDeMorganBasis neg_mem_deMorganBasis) (.var p₀)) :=
      equivIn_substTemplate_app_of_semFun_eq isWorldClosed_classK
        (deMorganBasis_subset_extDeMorganBasis neg_mem_deMorganBasis) hNeg.1 hNeg.2.1 hNeg.2.2.1
        fun i ↦ by fin_cases i; exact EquivIn.refl _ _
    refine equivIn_substTemplate_app_of_semFun_eq isWorldClosed_classK
      (deMorganBasis_subset_extDeMorganBasis conj_mem_deMorganBasis) hAnd.1 hAnd.2.1 hAnd.2.2.1 ?_
    intro i; fin_cases i <;>
      [exact EquivIn.refl _ _; exact EquivIn.dia isWorldClosed_classK hneg_eq]
  | n + 1 => by
    have ih := tildePhiSeq_equiv p₀ p₁ p hNeg hAnd hIff n
    have hiff_eq : EquivIn (classK : Set (PointedKripke.{w, u} V))
        (substTemplate ωIff q₂
          (Fin.cons (.var p) (fun _ ↦ .dia (tildePhiSeq ωNeg ωAnd ωIff p₀ p₁ p q₁ q₂ n))))
        (ModalBasisFormula.biimp biimp_mem_extDeMorganBasis (.var p) (.dia (phiSeq p₀ p₁ p n))) :=
      equivIn_substTemplate_app_of_semFun_eq isWorldClosed_classK
        biimp_mem_extDeMorganBasis hIff.1 hIff.2.1 hIff.2.2.1
        fun i ↦ by fin_cases i <;>
          [exact EquivIn.refl _ _; exact EquivIn.dia isWorldClosed_classK ih]
    refine equivIn_substTemplate_app_of_semFun_eq isWorldClosed_classK
      (deMorganBasis_subset_extDeMorganBasis conj_mem_deMorganBasis) hAnd.1 hAnd.2.1 hAnd.2.2.1 ?_
    intro i; fin_cases i <;> [exact EquivIn.refl _ _; exact hiff_eq]

private lemma tildePhiSeq_size_le {V : Type u} {G : Set BooleanOp}
    (ωNeg ωAnd ωIff : PropBasisFormula G V) (p₀ p₁ p : V)
    (q₁ : Fin 1 → V) (q₂ : Fin 2 → V)
    (hAnd_cnt : ωAnd.varCount (q₂ 1) ≤ 1) (hIff_cnt : ωIff.varCount (q₂ 1) ≤ 1) :
    ∀ n : ℕ, (tildePhiSeq ωNeg ωAnd ωIff p₀ p₁ p q₁ q₂ n).size ≤
      (2 * ωAnd.size + 2 * ωIff.size + 1) * n +
        (tildePhiSeq ωNeg ωAnd ωIff p₀ p₁ p q₁ q₂ 0).size
  | 0 => by simp
  | n + 1 => by
    have ih := tildePhiSeq_size_le ωNeg ωAnd ωIff p₀ p₁ p q₁ q₂ hAnd_cnt hIff_cnt n
    have herase : Finset.univ.erase (1 : Fin 2) = {0} := by decide
    let inner := substTemplate ωIff q₂
      (Fin.cons (.var p) (fun _ ↦ .dia (tildePhiSeq ωNeg ωAnd ωIff p₀ p₁ p q₁ q₂ n)))
    have h1 := size_substTemplate_le ωIff q₂
      (Fin.cons (.var p) (fun _ ↦ .dia (tildePhiSeq ωNeg ωAnd ωIff p₀ p₁ p q₁ q₂ n))) hIff_cnt
    rw [herase, Finset.sum_singleton] at h1
    simp only [Fin.cons_one, Fin.cons_zero, size_dia, size_var] at h1
    have h2 := size_substTemplate_le ωAnd q₂
      (Fin.cons (.var (if (n + 1) % 2 = 0 then p₀ else p₁)) (fun _ ↦ inner)) hAnd_cnt
    rw [herase, Finset.sum_singleton] at h2
    simp only [Fin.cons_one, Fin.cons_zero, size_var] at h2
    change (tildePhiSeq ωNeg ωAnd ωIff p₀ p₁ p q₁ q₂ (n + 1)).size ≤ _ at h2
    change inner.size ≤ _ at h1; rw [Nat.mul_add, Nat.mul_one]; omega

private lemma tildePhiSeq_diaCount {V : Type u} {G : Set BooleanOp}
    (ωNeg ωAnd ωIff : PropBasisFormula G V) (p₀ p₁ p : V)
    {q₁ : Fin 1 → V} {q₂ : Fin 2 → V}
    (hq₁ : Function.Injective q₁) (hq₂ : Function.Injective q₂)
    (hAnd_cnt : ωAnd.varCount (q₂ 1) = 1) (hIff_cnt : ωIff.varCount (q₂ 1) = 1) :
    ∀ n : ℕ, (tildePhiSeq ωNeg ωAnd ωIff p₀ p₁ p q₁ q₂ n).diaCount = n + 1
  | 0 => by
    rw [tildePhiSeq, diaCount_substTemplate _ hq₂, Fin.sum_univ_two]
    simp only [Fin.cons_zero, Fin.cons_one, diaCount_var, Nat.mul_zero, Nat.zero_add,
      diaCount_dia, hAnd_cnt, Nat.one_mul]
    rw [diaCount_substTemplate _ hq₁]; simp
  | n + 1 => by
    have ih := tildePhiSeq_diaCount ωNeg ωAnd ωIff p₀ p₁ p hq₁ hq₂ hAnd_cnt hIff_cnt n
    rw [tildePhiSeq, diaCount_substTemplate _ hq₂, Fin.sum_univ_two]
    simp only [Fin.cons_zero, Fin.cons_one, diaCount_var, Nat.mul_zero, Nat.zero_add,
      hAnd_cnt, Nat.one_mul]
    rw [diaCount_substTemplate _ hq₂, Fin.sum_univ_two]
    simp only [Fin.cons_zero, Fin.cons_one, diaCount_var, Nat.mul_zero, Nat.zero_add,
      diaCount_dia, hIff_cnt, Nat.one_mul, ih]; omega

/-- For an infinite variable type `V` and a complete Boolean basis `G` containing at least one
non-locally-monotone operation, `ML[G]` has no sub-exponential translations in `ML[deMorganBasis]`
over reflexive Kripke structures `classT`. -/
theorem not_hasSubexpTranslations_classT {V : Type u} [Infinite V] {G : Set BooleanOp}
    (hG : IsComplete V G) (hnon : ∃ g ∈ G, ¬ g.IsLocallyMonotone) :
    ¬ HasSubexpTranslations V (classT : Set (PointedKripke.{w, u} V)) G deMorganBasis := by
  intro hsubexp; obtain ⟨κ, hsub, htr⟩ := hasSubexpTranslations_iff.mp hsubexp
  let emb := Infinite.natEmbedding V
  let p₀ : V := emb 0; let p₁ : V := emb 1; let p : V := emb 2
  have hp01 : p₀ ≠ p₁ := emb.injective.ne (by decide)
  have hp0 : p₀ ≠ p := emb.injective.ne (by decide)
  have hp1 : p₁ ≠ p := emb.injective.ne (by decide)
  let q₁ : Fin 1 → V := fun _ ↦ p₀; let q₂ : Fin 2 → V := Fin.cons p₀ (fun _ ↦ p₁)
  have hq₁ : Function.Injective q₁ := Function.injective_of_subsingleton _
  have hq₂ : Function.Injective q₂ := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [q₂, hp01.symm]
  let Gplus : Set BooleanOp := G ∪ {verum, falsum}
  have hGplus : IsComplete V Gplus := hG.mono Set.subset_union_left
  have hver : verum ∈ Gplus := .inr (.inl rfl); have hfals : falsum ∈ Gplus := .inr (.inr rfl)
  have hnonplus : ∃ g ∈ Gplus, ¬ g.IsLocallyMonotone :=
    let ⟨g, hg, hgn⟩ := hnon; ⟨g, Or.inl hg, hgn⟩
  obtain ⟨ωNeg, hωNeg⟩ := hasOpRepresentations_neg hGplus hfals hver ⟨0, by decide⟩ q₁ hq₁
  obtain ⟨ωAnd, hωAnd⟩ := hasOpRepresentations_conj hGplus hver hfals ⟨1, by decide⟩ q₂ hq₂
  obtain ⟨ωIff, hωIff⟩ :=
    hasOpRepresentations_biimp hGplus hver hfals hnonplus ⟨1, by decide⟩ q₂ hq₂
  have hAnd_cnt : ωAnd.varCount (q₂ 1) = 1 :=
    varCount_eq_one_of_isPLRepresentationAt hωAnd ⟨Fin.cons true (fun _ ↦ false), by decide⟩
  have hIff_cnt : ωIff.varCount (q₂ 1) = 1 :=
    varCount_eq_one_of_isPLRepresentationAt hωIff ⟨Fin.cons false (fun _ ↦ false), by decide⟩
  obtain ⟨c, hc, helim⟩ := exists_linear_elimConstants_diaCount.{w, u} hG
  let tSeq := tildePhiSeq ωNeg ωAnd ωIff p₀ p₁ p q₁ q₂
  let barPhi : ℕ → ModalBasisFormula G V := fun n ↦ (helim (tSeq n)).choose
  have hbar_spec : ∀ n, EquivIn (classK : Set (PointedKripke.{w, u} V)) (tSeq n) (barPhi n) ∧
      (barPhi n).size ≤ c * (tSeq n).size ∧ (barPhi n).diaCount = (tSeq n).diaCount :=
    fun n ↦ (helim (tSeq n)).choose_spec
  let s : ℕ → ℕ := fun n ↦ (barPhi n).size
  let A : ℕ := 2 * ωAnd.size + 2 * ωIff.size + 1; let B : ℕ := (tSeq 0).size
  have hs_ge : ∀ n : ℕ, n + 1 ≤ s n := fun n ↦ by
    calc n + 1 = (tSeq n).diaCount :=
          (tildePhiSeq_diaCount ωNeg ωAnd ωIff p₀ p₁ p hq₁ hq₂ hAnd_cnt hIff_cnt n).symm
      _ = (barPhi n).diaCount := (hbar_spec n).2.2.symm
      _ ≤ s n := (barPhi n).diaCount_le_size
  have hs_top : Filter.Tendsto s Filter.atTop Filter.atTop := Filter.tendsto_atTop.mpr fun b ↦
    Filter.eventually_atTop.mpr ⟨b, fun n hn ↦ by have := hs_ge n; omega⟩
  have hs_le : ∀ n : ℕ, s n ≤ (c * A) * n + (c * B) := fun n ↦ by
    calc s n ≤ c * (tSeq n).size := (hbar_spec n).2.1
      _ ≤ c * (A * n + B) := Nat.mul_le_mul_left c
          (tildePhiSeq_size_le ωNeg ωAnd ωIff p₀ p₁ p q₁ q₂ hωAnd.2.2.2 hωIff.2.2.2 n)
      _ = (c * A) * n + (c * B) := by rw [Nat.mul_add, Nat.mul_assoc]
  have hbound : ∀ n : ℕ, 2 ^ n ≤ κ (s n) := fun n ↦ by
    obtain ⟨ψ, hψ_eq, hψ_sz⟩ := (hasKappaTranslations_iff.mp htr) (barPhi n)
    have h_eq_phi : EquivIn (classT : Set (PointedKripke.{w, u} V)) ψ (phiSeq p₀ p₁ p n) :=
      hψ_eq.symm.trans (((hbar_spec n).1.anti_class classT_subset_classK).symm.trans
        ((tildePhiSeq_equiv p₀ p₁ p hωNeg hωAnd hωIff n).anti_class classT_subset_classK))
    exact (two_pow_le_size_of_equivIn_classT hp01 hp0 hp1 n ψ h_eq_phi).trans hψ_sz
  exact not_isSubexponential_of_exp_lower_seq (Nat.mul_pos hc (by omega)) hs_top hs_le hbound hsub

/-- Over infinite `V`, if `G` is complete and contains a non-locally-monotone operation, then
`ML[G]` has no polynomial translations in `ML[deMorganBasis]` over `classT`. -/
theorem not_hasPolyTranslations_classT {V : Type u} [Infinite V] {G : Set BooleanOp}
    (hG : IsComplete V G) (hnon : ∃ g ∈ G, ¬ g.IsLocallyMonotone) :
    ¬ HasPolyTranslations V (classT : Set (PointedKripke.{w, u} V)) G deMorganBasis :=
  fun hpoly ↦ not_hasSubexpTranslations_classT hG hnon hpoly.toSubexp

/-- Over infinite `V`, if `G` is complete and contains a non-locally-monotone operation, then
`ML[G]` has no sub-exponential translations in `ML[deMorganBasis]` over `classK`. -/
theorem not_hasSubexpTranslations_classK {V : Type u} [Infinite V] {G : Set BooleanOp}
    (hG : IsComplete V G) (hnon : ∃ g ∈ G, ¬ g.IsLocallyMonotone) :
    ¬ HasSubexpTranslations V (classK : Set (PointedKripke.{w, u} V)) G deMorganBasis :=
  fun hsub ↦ not_hasSubexpTranslations_classT hG hnon (hsub.anti_class classT_subset_classK)

/-- Over infinite `V`, if `G` is complete and contains a non-locally-monotone operation, then
`ML[G]` has no polynomial translations in `ML[deMorganBasis]` over `classK`. -/
theorem not_hasPolyTranslations_classK {V : Type u} [Infinite V] {G : Set BooleanOp}
    (hG : IsComplete V G) (hnon : ∃ g ∈ G, ¬ g.IsLocallyMonotone) :
    ¬ HasPolyTranslations V (classK : Set (PointedKripke.{w, u} V)) G deMorganBasis :=
  fun hpoly ↦ not_hasSubexpTranslations_classK hG hnon hpoly.toSubexp

/-- Over infinite `V`, `ML[extDeMorganBasis]` has no sub-exponential translations in
`ML[deMorganBasis]` over `classT`. -/
theorem not_hasSubexpTranslations_extDeMorgan_deMorgan_classT (V : Type u) [Infinite V] :
    ¬ HasSubexpTranslations V (classT : Set (PointedKripke.{w, u} V))
      extDeMorganBasis deMorganBasis :=
  not_hasSubexpTranslations_classT (isComplete_extDeMorganBasis V)
    exists_mem_extDeMorganBasis_not_isLocallyMonotone

/-- Over infinite `V`, `ML[extDeMorganBasis]` has no sub-exponential translations in
`ML[deMorganBasis]` over `classK`. -/
theorem not_hasSubexpTranslations_extDeMorgan_deMorgan_classK (V : Type u) [Infinite V] :
    ¬ HasSubexpTranslations V (classK : Set (PointedKripke.{w, u} V))
      extDeMorganBasis deMorganBasis :=
  not_hasSubexpTranslations_classK (isComplete_extDeMorganBasis V)
    exists_mem_extDeMorganBasis_not_isLocallyMonotone

/-- Over infinite `V`, `ML[extDeMorganBasis]` and `ML[deMorganBasis]` are not equally succinct
over `classT`. -/
theorem not_equallySuccinct_extDeMorgan_deMorgan_classT (V : Type u) [Infinite V] :
    ¬ EquallySuccinct V (classT : Set (PointedKripke.{w, u} V)) extDeMorganBasis deMorganBasis :=
  fun heq ↦ not_hasPolyTranslations_classT (isComplete_extDeMorganBasis V)
    exists_mem_extDeMorganBasis_not_isLocallyMonotone (equallySuccinct_iff.mp heq).1

/-- Over infinite `V`, `ML[extDeMorganBasis]` and `ML[deMorganBasis]` are not equally succinct
over `classK`. -/
theorem not_equallySuccinct_extDeMorgan_deMorgan_classK (V : Type u) [Infinite V] :
    ¬ EquallySuccinct V (classK : Set (PointedKripke.{w, u} V)) extDeMorganBasis deMorganBasis :=
  fun heq ↦ not_hasPolyTranslations_classK (isComplete_extDeMorganBasis V)
    exists_mem_extDeMorganBasis_not_isLocallyMonotone (equallySuccinct_iff.mp heq).1

end Papers.arxiv_2408_11651
