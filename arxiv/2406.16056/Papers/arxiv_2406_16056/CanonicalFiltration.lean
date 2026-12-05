module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nick Bezhanishvili, Laura Bussi, Vincenzo
   Ciancia, David Fernández-Duque, David Gabelaia, "Logics of polyhedral reachability",
   arXiv:2406.16056, https://arxiv.org/abs/2406.16056. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_16056.Semantics
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Zorn

/-!
# Canonical Model, Filtration, and Alexandroff Completeness of `ALR`

This module formalizes Section 6 of *Logics of polyhedral reachability* (`arXiv:2406.16056`):
maximal `Λ`-consistent sets (`Theory Λ α`, `W_c`) for `Λ ∈ {ALR, PLR}`, the canonical model
`canonicalModel Λ` (`main.tex:661-664`), the diamond witnessing Lemma `l:diam-witnessing`
(`main.tex:668-670`), adequate formula sets (`IsAdequate`) and finiteness of the smallest adequate
closure (Lemma `l:adequate-finite`, `main.tex:676-684`), the filtrated model `ℳ_Δ`
(`filtratedModel`, `main.tex:686-710`), Lemma `sound` (`main.tex:712-728`), characteristic formulas
`χ(T_Δ)` and the Characteristic Formula Lemma (`main.tex:732-768`), Lemma `l:compl`
(`main.tex:771-792`), the Filtration / Truth Lemma `lem:quotient` (`main.tex:796-801`), and
completeness plus the finite model property for `ALR` (`main.tex:803-809`).

## Main definitions

- `Consistent` and `Theory`: `Λ`-consistent sets and maximal `Λ`-consistent theories `W_c`.
- `canonicalModel`: the canonical Alexandroff model `ℳ_c = (W_c, ≼_c, ⟦·⟧_c)`.
- `IsAdequate` and `smallestAdequate`: adequate sets of formulas and smallest adequate closures.
- `FiltratedWorld`, `filtratedModel`, `filtratedReachRel`: the quotient filtration `ℳ_Δ` and
  syntactic reachability relation `R^φ_Δ`.
- `charWorld` and `charReach`: characteristic formulas `χ(T_Δ)` and `χ`.

## Main results

- `Theory.diamond_mem_iff`: Lemma `l:diam-witnessing` (`main.tex:668-670`).
- `smallestAdequate_finite`: Lemma `l:adequate-finite` (`main.tex:676-678`).
- `filtrated_sound`: Lemma `sound` (`main.tex:712-714`).
- `charReach_provable`: Characteristic Formula Lemma (`main.tex:738-748`).
- `filtrated_compl`: Lemma `l:compl` (`main.tex:771-773`).
- `filtratedModel_sat_iff`: Lemma `lem:quotient` (`main.tex:796-798`).
- `alr_complete_tfae`: Theorem (`main.tex:803-805`), completeness and FMP of `ALR`.
-/

public section

namespace Papers.arxiv_2406_16056

open Set

/-! ### Consistency, Lindenbaum's Lemma, and Maximal `Λ`-Consistent Theories -/

section Theories

variable {α : Type*}

/-- A set of formulas `Γ` is `Λ`-consistent if no nonempty finite conjunction of elements of `Γ`
has provable negation in `Λ`. -/
def Consistent (Λ : Logic) (Γ : Set (Formula α)) : Prop :=
  ∀ (l : List (Formula α)) (hl : l ≠ []),
    (∀ φ ∈ l, φ ∈ Γ) → ¬ Provable Λ (Formula.conjList (l.head hl) l).neg

theorem consistent_iff {Λ : Logic} {Γ : Set (Formula α)} :
    Consistent Λ Γ ↔
      ∀ (l : List (Formula α)) (hl : l ≠ []),
        (∀ φ ∈ l, φ ∈ Γ) → ¬ Provable Λ (Formula.conjList (l.head hl) l).neg := by
  rfl

/-- A singleton `{φ}` is `Λ`-consistent iff `Λ ⊬ ¬ φ`. -/
theorem consistent_singleton_iff {Λ : Logic} {φ : Formula α} :
    Consistent Λ {φ} ↔ ¬ Provable Λ φ.neg := by
  constructor
  · intro h
    have h1 := h [φ] (List.cons_ne_nil _ _) (by simp)
    simpa only [Formula.conjList_singleton] using h1
  · intro hnp l hl hsub hprov
    apply hnp
    have ht : Provable Λ (φ.imp (Formula.conjList (l.head hl) l)) := .taut_of_eval fun v hn ha => by
      simp only [Formula.bool_eval_imp hn ha]
      cases hv : v φ
      · rfl
      · have hall : ∀ ψ ∈ l, v ψ = true := fun ψ hψ => by
          have : ψ = φ := hsub ψ hψ
          exact this ▸ hv
        have hconj := (Formula.bool_eval_conjList ha (l.head hl) l hl).2 hall
        simp [hconj]
    exact .mp (Provable.contrapose ht) hprov

/-- Lindenbaum's lemma: every `Λ`-consistent set extends to a maximal `Λ`-consistent set. -/
theorem exists_maximal_consistent_superset {Λ : Logic} {Γ : Set (Formula α)}
    (hΓ : Consistent Λ Γ) :
    ∃ T : Set (Formula α), Γ ⊆ T ∧ Consistent Λ T ∧
      ∀ Δ : Set (Formula α), Consistent Λ Δ → T ⊆ Δ → Δ = T := by
  obtain ⟨T, hΓT, hmax⟩ := zorn_subset_nonempty {Δ : Set (Formula α) | Consistent Λ Δ}
    (fun C hC hchain hne => by
      refine ⟨⋃₀ C, ?_, fun s hs => Set.subset_sUnion_of_mem hs⟩
      intro l hl hlmem hprov
      have hfin_in : ∀ (m : List (Formula α)), m ≠ [] → (∀ φ ∈ m, φ ∈ ⋃₀ C) →
          ∃ s ∈ C, ∀ φ ∈ m, φ ∈ s := by
        intro m
        induction m with
        | nil => intro h; exact absurd rfl h
        | cons φ rest ih =>
          intro _ hmem
          obtain ⟨s₁, hs₁C, hφs₁⟩ := hmem φ (by simp)
          rcases rest with _ | ⟨ψ, rest'⟩
          · refine ⟨s₁, hs₁C, fun x hx => ?_⟩
            simp only [List.mem_singleton] at hx
            exact hx ▸ hφs₁
          · obtain ⟨s₂, hs₂C, hrest⟩ :=
              ih (List.cons_ne_nil _ _) (fun x hx => hmem x (List.mem_cons_of_mem _ hx))
            rcases hchain.total hs₁C hs₂C with h12 | h21
            · refine ⟨s₂, hs₂C, fun x hx => ?_⟩
              rcases List.mem_cons.1 hx with rfl | hx
              · exact h12 hφs₁
              · exact hrest x hx
            · refine ⟨s₁, hs₁C, fun x hx => ?_⟩
              rcases List.mem_cons.1 hx with rfl | hx
              · exact hφs₁
              · exact h21 (hrest x hx)
      obtain ⟨s, hsC, hls⟩ := hfin_in l hl hlmem
      exact hC hsC l hl hls hprov)
    Γ hΓ
  exact ⟨T, hΓT, hmax.prop, fun Δ hΔ hTΔ => (hmax.eq_of_le hΔ hTΔ).symm⟩

/-- A maximal `Λ`-consistent set (`Λ`-theory, `T ∈ W_c`, `main.tex:663`). -/
@[ext]
structure Theory (Λ : Logic) (α : Type*) where
  /-- The underlying set of formulas belonging to the theory. -/
  carrier : Set (Formula α)
  /-- Consistency of `carrier` in `Λ`. -/
  consistent : Consistent Λ carrier
  /-- Maximality among `Λ`-consistent sets. -/
  maximal : ∀ Δ : Set (Formula α), Consistent Λ Δ → carrier ⊆ Δ → Δ = carrier

namespace Theory

variable {Λ : Logic}

/-- Any formula `φ` with `Λ ⊬ ¬ φ` belongs to some `Λ`-theory `T ∈ W_c`. -/
theorem exists_mem_of_not_provable_neg {φ : Formula α} (h : ¬ Provable Λ φ.neg) :
    ∃ T : Theory Λ α, φ ∈ T.carrier := by
  obtain ⟨M, hsub, hcons, hmax⟩ :=
    exists_maximal_consistent_superset (consistent_singleton_iff.2 h)
  exact ⟨⟨M, hcons, hmax⟩, hsub rfl⟩

/-- If `insert φ T` is consistent, then `φ ∈ T`. -/
theorem mem_of_consistent_insert (T : Theory Λ α) {φ : Formula α}
    (h : Consistent Λ (insert φ T.carrier)) : φ ∈ T.carrier := by
  have heq : insert φ T.carrier = T.carrier := T.maximal _ h (Set.subset_insert _ _)
  rw [← heq]
  exact Set.mem_insert _ _

/-- If `T` does not contain `φ`, then some finite conjunction of elements of `T` implies `¬ φ`. -/
private lemma exists_conj_imp_neg_of_not_mem (T : Theory Λ α) {φ : Formula α}
    (hφ : φ ∉ T.carrier) :
    ∃ l : List (Formula α), (∀ ψ ∈ l, ψ ∈ T.carrier) ∧
      ((l = [] ∧ Provable Λ φ.neg) ∨
        ∃ hl : l ≠ [], Provable Λ ((Formula.conjList (l.head hl) l).imp φ.neg)) := by
  classical
  have hincons : ¬ Consistent Λ (insert φ T.carrier) := fun h => hφ (T.mem_of_consistent_insert h)
  simp only [Consistent, not_forall, not_not] at hincons
  obtain ⟨l, hl, hsub, hprov⟩ := hincons
  let rest : List (Formula α) := l.filter (fun ψ => decide (ψ ≠ φ))
  have hrest_sub : ∀ ψ ∈ rest, ψ ∈ T.carrier := by
    intro ψ hψ
    simp only [rest, List.mem_filter, decide_eq_true_eq] at hψ
    exact (hsub ψ hψ.1).resolve_left hψ.2
  by_cases hnil : rest = []
  · refine ⟨[], by simp, Or.inl ⟨rfl, ?_⟩⟩
    have ht : Provable Λ ((Formula.conjList (l.head hl) l).neg.imp φ.neg) :=
      .taut_of_eval fun v hn ha => by
        simp only [Formula.bool_eval_imp hn ha, hn]
        cases hv : v φ
        · simp
        · have hall : ∀ ψ ∈ l, v ψ = true := fun ψ hψ => by
            by_cases hψφ : ψ = φ
            · exact hψφ ▸ hv
            · exfalso
              have : ψ ∈ rest := by simp [rest, hψ, hψφ]
              simp [hnil] at this
          have hc := (Formula.bool_eval_conjList ha (l.head hl) l hl).2 hall
          simp [hc]
    exact .mp ht hprov
  · refine ⟨rest, hrest_sub, Or.inr ⟨hnil, ?_⟩⟩
    have ht : Provable Λ ((Formula.conjList (l.head hl) l).neg.imp
        ((Formula.conjList (rest.head hnil) rest).imp φ.neg)) := .taut_of_eval fun v hn ha => by
      simp only [Formula.bool_eval_imp hn ha, hn]
      cases hvr : v (Formula.conjList (rest.head hnil) rest)
      · simp
      · cases hvφ : v φ
        · simp
        · have hrest_true : ∀ ψ ∈ rest, v ψ = true :=
            (Formula.bool_eval_conjList ha (rest.head hnil) rest hnil).1 hvr
          have hall : ∀ ψ ∈ l, v ψ = true := fun ψ hψ => by
            by_cases hψφ : ψ = φ
            · exact hψφ ▸ hvφ
            · exact hrest_true ψ (by simp [rest, hψ, hψφ])
          have hc := (Formula.bool_eval_conjList ha (l.head hl) l hl).2 hall
          simp [hc]
    exact .mp ht hprov

/-- Every `Λ`-theorem belongs to every `Λ`-theory `T ∈ W_c`. -/
theorem mem_of_provable (T : Theory Λ α) {φ : Formula α} (h : Provable Λ φ) :
    φ ∈ T.carrier := by
  by_contra hnot
  obtain ⟨l, hsub, ⟨rfl, hneg⟩ | ⟨hl, himp⟩⟩ := T.exists_conj_imp_neg_of_not_mem hnot
  · let M : AlexandroffModel Unit α := ⟨fun _ => Set.univ⟩
    have h1 : M.Sat () φ := (M.valid_iff φ).1 (match Λ, h with
      | .ALR, h => alr_sound h M
      | .PLR, h => plr_sound h M) ()
    have h2 : M.Sat () φ.neg := (M.valid_iff φ.neg).1 (match Λ, hneg with
      | .ALR, h => alr_sound h M
      | .PLR, h => plr_sound h M) ()
    exact (M.sat_neg () φ).1 h2 h1
  · have hneg : Provable Λ (Formula.conjList (l.head hl) l).neg := by
      have ht : Provable Λ (((Formula.conjList (l.head hl) l).imp φ.neg).imp
          (φ.imp (Formula.conjList (l.head hl) l).neg)) := .taut_of_eval fun v hn ha => by
        simp only [Formula.bool_eval_imp hn ha, hn]
        cases v (Formula.conjList (l.head hl) l) <;> cases v φ <;> rfl
      exact .mp (.mp ht himp) h
    exact T.consistent l hl hsub hneg

/-- Every `Λ`-theory is closed under finite conjunctions and deduction from finitely many
premises. -/
theorem mem_of_provable_conj_imp (T : Theory Λ α) {l : List (Formula α)} (hl : l ≠ [])
    (hsub : ∀ ψ ∈ l, ψ ∈ T.carrier) {φ : Formula α}
    (himp : Provable Λ ((Formula.conjList (l.head hl) l).imp φ)) :
    φ ∈ T.carrier := by
  by_contra hnot
  obtain ⟨m, hmsub, ⟨rfl, hneg⟩ | ⟨hm, himp'⟩⟩ := T.exists_conj_imp_neg_of_not_mem hnot
  · have hbot : Provable Λ (Formula.conjList (l.head hl) l).neg := by
      have ht : Provable Λ (((Formula.conjList (l.head hl) l).imp φ).imp
          (φ.neg.imp (Formula.conjList (l.head hl) l).neg)) := .taut_of_eval fun v hn ha => by
        simp only [Formula.bool_eval_imp hn ha, hn]
        cases v (Formula.conjList (l.head hl) l) <;> cases v φ <;> rfl
      exact .mp (.mp ht himp) hneg
    exact T.consistent l hl hsub hbot
  · let lm : List (Formula α) := l ++ m
    have hlm : lm ≠ [] := List.append_ne_nil_of_left_ne_nil hl m
    have hlm_sub : ∀ ψ ∈ lm, ψ ∈ T.carrier := by
      intro ψ hψ
      rcases List.mem_append.1 hψ with h1 | h2
      · exact hsub ψ h1
      · exact hmsub ψ h2
    have hbot : Provable Λ (Formula.conjList (lm.head hlm) lm).neg := by
      have ht : Provable Λ (((Formula.conjList (l.head hl) l).imp φ).imp
          (((Formula.conjList (m.head hm) m).imp φ.neg).imp
            (Formula.conjList (lm.head hlm) lm).neg)) := .taut_of_eval fun v hn ha => by
        simp only [Formula.bool_eval_imp hn ha, hn]
        cases hlmv : v (Formula.conjList (lm.head hlm) lm)
        · simp
        · have hall := (Formula.bool_eval_conjList ha (lm.head hlm) lm hlm).1 hlmv
          have hlv := (Formula.bool_eval_conjList ha (l.head hl) l hl).2
            (fun ψ hψ => hall ψ (List.mem_append_left m hψ))
          have hmv := (Formula.bool_eval_conjList ha (m.head hm) m hm).2
            (fun ψ hψ => hall ψ (List.mem_append_right l hψ))
          cases v φ <;> simp [hlv, hmv]
      exact .mp (.mp ht himp) himp'
    exact T.consistent lm hlm hlm_sub hbot

/-- Negation completeness: `¬ φ ∈ T ↔ φ ∉ T`. -/
theorem neg_mem_iff (T : Theory Λ α) (φ : Formula α) :
    φ.neg ∈ T.carrier ↔ φ ∉ T.carrier := by
  constructor
  · intro hneg hpos
    have hbot : Provable Λ (Formula.conjList φ [φ, φ.neg]).neg := .taut_of_eval fun v hn ha => by
      simp only [Formula.conjList_cons_cons, Formula.conjList_singleton, hn, ha]
      cases v φ <;> rfl
    exact T.consistent [φ, φ.neg] (List.cons_ne_nil _ _)
      (by intro ψ hψ; simp only [List.mem_cons, List.not_mem_nil, or_false] at hψ
          rcases hψ with rfl | rfl <;> assumption) hbot
  · intro hnot
    obtain ⟨l, hsub, ⟨rfl, hneg⟩ | ⟨hl, himp⟩⟩ := T.exists_conj_imp_neg_of_not_mem hnot
    · exact T.mem_of_provable hneg
    · exact T.mem_of_provable_conj_imp hl hsub himp

/-- Closure under Modus Ponens inside `T`. -/
theorem mem_of_imp (T : Theory Λ α) {φ ψ : Formula α}
    (himp : φ.imp ψ ∈ T.carrier) (hφ : φ ∈ T.carrier) : ψ ∈ T.carrier := by
  refine T.mem_of_provable_conj_imp (l := [φ.imp ψ, φ]) (List.cons_ne_nil _ _)
    (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> assumption) ?_
  exact .taut_of_eval fun v hn ha => by
    simp only [Formula.conjList_cons_cons, Formula.conjList_singleton,
      Formula.bool_eval_imp hn ha, ha]
    cases v φ <;> cases v ψ <;> rfl

/-- Closure under provable implications inside `T`. -/
theorem mem_of_provable_imp (T : Theory Λ α) {φ ψ : Formula α}
    (himp : Provable Λ (φ.imp ψ)) (hφ : φ ∈ T.carrier) : ψ ∈ T.carrier :=
  T.mem_of_imp (T.mem_of_provable himp) hφ

/-- Conjunction characterization: `φ ∧ ψ ∈ T ↔ φ ∈ T ∧ ψ ∈ T`. -/
theorem and_mem_iff (T : Theory Λ α) (φ ψ : Formula α) :
    φ.and ψ ∈ T.carrier ↔ φ ∈ T.carrier ∧ ψ ∈ T.carrier := by
  constructor
  · intro h
    refine ⟨T.mem_of_provable_imp (.taut_of_eval fun v hn ha => by
        simp only [Formula.bool_eval_imp hn ha, ha]; cases v φ <;> cases v ψ <;> rfl) h,
      T.mem_of_provable_imp (.taut_of_eval fun v hn ha => by
        simp only [Formula.bool_eval_imp hn ha, ha]; cases v φ <;> cases v ψ <;> rfl) h⟩
  · rintro ⟨hφ, hψ⟩
    refine T.mem_of_provable_conj_imp (l := [φ, ψ]) (List.cons_ne_nil _ _)
      (by intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl <;> assumption) ?_
    exact .taut_of_eval fun v hn ha => by
      simp only [Formula.conjList_cons_cons, Formula.conjList_singleton,
        Formula.bool_eval_imp hn ha, ha]
      cases v φ <;> cases v ψ <;> rfl

/-- Disjunction characterization: `φ ∨ ψ ∈ T ↔ φ ∈ T ∨ ψ ∈ T`. -/
theorem or_mem_iff (T : Theory Λ α) (φ ψ : Formula α) :
    φ.or ψ ∈ T.carrier ↔ φ ∈ T.carrier ∨ ψ ∈ T.carrier := by
  change (φ.neg.and ψ.neg).neg ∈ T.carrier ↔ _
  rw [T.neg_mem_iff, T.and_mem_iff, T.neg_mem_iff, T.neg_mem_iff]
  tauto

/-- Implication characterization: `(φ → ψ) ∈ T ↔ (φ ∈ T → ψ ∈ T)`. -/
theorem imp_mem_iff (T : Theory Λ α) (φ ψ : Formula α) :
    φ.imp ψ ∈ T.carrier ↔ (φ ∈ T.carrier → ψ ∈ T.carrier) := by
  change (φ.and ψ.neg).neg ∈ T.carrier ↔ _
  rw [T.neg_mem_iff, T.and_mem_iff, T.neg_mem_iff]
  tauto

/-- Duality between `◇` and `□` in a maximal theory: `◇ φ ∈ T ↔ □ ¬ φ ∉ T`. -/
theorem diamond_mem_iff_not_box_neg (T : Theory Λ α) (φ : Formula α) :
    φ.diamond ∈ T.carrier ↔ φ.neg.box ∉ T.carrier :=
  T.neg_mem_iff φ.neg.box

/-- List conjunction membership in a theory `T`. -/
theorem conjList_mem_iff (T : Theory Λ α) (d : Formula α) {l : List (Formula α)} (hl : l ≠ []) :
    Formula.conjList d l ∈ T.carrier ↔ ∀ φ ∈ l, φ ∈ T.carrier := by
  match l with
  | [] => exact absurd rfl hl
  | [φ] => simp
  | φ :: ψ :: rest =>
    rw [Formula.conjList_cons_cons, T.and_mem_iff,
      T.conjList_mem_iff d (List.cons_ne_nil _ _)]
    simp

/-- List disjunction membership in a theory `T`. -/
theorem disjList_mem_iff (T : Theory Λ α) (d : Formula α) {l : List (Formula α)} (hl : l ≠ []) :
    Formula.disjList d l ∈ T.carrier ↔ ∃ φ ∈ l, φ ∈ T.carrier := by
  match l with
  | [] => exact absurd rfl hl
  | [φ] => simp
  | φ :: ψ :: rest =>
    rw [Formula.disjList_cons_cons, T.or_mem_iff,
      T.disjList_mem_iff d (List.cons_ne_nil _ _)]
    simp

/-- A formula is provable in `Λ` iff it belongs to every `Λ`-theory `T ∈ W_c`. -/
theorem provable_iff_forall_mem {φ : Formula α} :
    Provable Λ φ ↔ ∀ T : Theory Λ α, φ ∈ T.carrier := by
  constructor
  · exact fun h T => T.mem_of_provable h
  · intro hall
    by_contra hnot
    have hnn : ¬ Provable Λ φ.neg.neg := fun h => by
      have ht : Provable Λ (φ.neg.neg.imp φ) := .taut_of_eval fun v hn ha => by
        simp only [Formula.bool_eval_imp hn ha, hn]; cases v φ <;> rfl
      exact hnot (.mp ht h)
    obtain ⟨T, hT⟩ := exists_mem_of_not_provable_neg hnn
    exact (T.neg_mem_iff φ).1 hT (hall T)

/-- Canonical preorder `T ≼_c S` on `Λ`-theories (`main.tex:663`):
`T ≼_c S ↔ ∀ φ, □ φ ∈ T → □ φ ∈ S`. -/
instance : Preorder (Theory Λ α) where
  le T S := ∀ φ : Formula α, φ.box ∈ T.carrier → φ.box ∈ S.carrier
  le_refl _ _ h := h
  le_trans _ _ _ h1 h2 φ h := h2 φ (h1 φ h)

theorem le_iff {T S : Theory Λ α} :
    T ≤ S ↔ ∀ φ : Formula α, φ.box ∈ T.carrier → φ.box ∈ S.carrier := Iff.rfl

/-- **Lemma `l:diam-witnessing`** (`main.tex:668-670`): `◇ φ ∈ T ↔ ∃ S ≥_c T, φ ∈ S`. -/
theorem diamond_mem_iff (T : Theory Λ α) (φ : Formula α) :
    φ.diamond ∈ T.carrier ↔ ∃ S : Theory Λ α, T ≤ S ∧ φ ∈ S.carrier := by
  constructor
  · intro hdiam
    let Γ : Set (Formula α) :=
      insert φ {ψ | ∃ χ : Formula α, ψ = χ.box ∧ χ.box ∈ T.carrier}
    have hcons : Consistent Λ Γ := by
      intro l hl hsub hprov
      classical
      let boxes : List (Formula α) := l.filter (fun ψ => decide (ψ ≠ φ))
      have hboxes_mem : ∀ ψ ∈ boxes, ∃ χ : Formula α, ψ = χ.box ∧ χ.box ∈ T.carrier := by
        intro ψ hψ
        simp only [boxes, List.mem_filter, decide_eq_true_eq] at hψ
        exact (hsub ψ hψ.1).resolve_left hψ.2
      by_cases hbnil : boxes = []
      · have hnegφ : Provable Λ φ.neg := by
          have ht : Provable Λ ((Formula.conjList (l.head hl) l).neg.imp φ.neg) :=
            .taut_of_eval fun v hn ha => by
              simp only [Formula.bool_eval_imp hn ha, hn]
              cases hv : v φ
              · simp
              · have hall : ∀ ψ ∈ l, v ψ = true := fun ψ hψ => by
                  by_cases hψφ : ψ = φ
                  · exact hψφ ▸ hv
                  · exfalso
                    have : ψ ∈ boxes := by simp [boxes, hψ, hψφ]
                    simp [hbnil] at this
                have hc := (Formula.bool_eval_conjList ha (l.head hl) l hl).2 hall
                simp [hc]
          exact .mp ht hprov
        have hbox : φ.neg.box ∈ T.carrier := T.mem_of_provable (.nec hnegφ)
        exact (T.neg_mem_iff φ.neg.box).1 hdiam hbox
      · have himp : Provable Λ ((Formula.conjList (boxes.head hbnil) boxes).imp φ.neg) := by
          have ht : Provable Λ ((Formula.conjList (l.head hl) l).neg.imp
              ((Formula.conjList (boxes.head hbnil) boxes).imp φ.neg)) :=
            .taut_of_eval fun v hn ha => by
              simp only [Formula.bool_eval_imp hn ha, hn]
              cases hvb : v (Formula.conjList (boxes.head hbnil) boxes)
              · simp
              · cases hvφ : v φ
                · simp
                · have hbt := (Formula.bool_eval_conjList ha (boxes.head hbnil) boxes hbnil).1 hvb
                  have hall : ∀ ψ ∈ l, v ψ = true := fun ψ hψ => by
                    by_cases hψφ : ψ = φ
                    · exact hψφ ▸ hvφ
                    · exact hbt ψ (by simp [boxes, hψ, hψφ])
                  have hc := (Formula.bool_eval_conjList ha (l.head hl) l hl).2 hall
                  simp [hc]
          exact .mp ht hprov
        have hbox_imp := Provable.box_conjList_imp_box hbnil himp
        have hmap_in : ∀ ψ ∈ boxes.map Formula.box, ψ ∈ T.carrier := by
          intro ψ hψ
          obtain ⟨θ, hθb, rfl⟩ := List.mem_map.1 hψ
          obtain ⟨χ, rfl, hχT⟩ := hboxes_mem θ hθb
          exact T.mem_of_provable_imp (.ax4 χ) hχT
        have hconj_in : Formula.conjList (boxes.head hbnil).box (boxes.map Formula.box) ∈
            T.carrier :=
          (T.conjList_mem_iff _ (by simp [hbnil])).2 hmap_in
        have hbox_neg : φ.neg.box ∈ T.carrier := T.mem_of_provable_imp hbox_imp hconj_in
        exact (T.neg_mem_iff φ.neg.box).1 hdiam hbox_neg
    obtain ⟨M, hsub, hMcons, hMmax⟩ := exists_maximal_consistent_superset hcons
    refine ⟨⟨M, hMcons, hMmax⟩, ?_, hsub (Set.mem_insert _ _)⟩
    intro χ hχ
    exact hsub (Set.mem_insert_of_mem _ ⟨χ, rfl, hχ⟩)
  · rintro ⟨S, hTS, hφS⟩
    rw [T.diamond_mem_iff_not_box_neg]
    intro hboxT
    have hboxS : φ.neg.box ∈ S.carrier := hTS φ.neg hboxT
    have hnegS : φ.neg ∈ S.carrier := S.mem_of_provable_imp (.axT φ.neg) hboxS
    exact (S.neg_mem_iff φ).1 hnegS hφS

end Theory

/-- The **canonical model** `ℳ_c = (W_c, ≼_c, ⟦·⟧_c)` for `Λ ∈ {ALR, PLR}` (`main.tex:661-664`). -/
def canonicalModel (Λ : Logic) (α : Type*) : AlexandroffModel (Theory Λ α) α where
  val p := {T : Theory Λ α | .atom p ∈ T.carrier}

end Theories

/-! ### Adequate Sets and Lemma `l:adequate-finite` (`main.tex:674-685`) -/

section Adequate

variable {α : Type*}

/-- A set of formulas `Δ` is *adequate* (`main.tex:674`) if it is closed under subformulas and
single negations, and whenever `γ(φ, ψ) ∈ Δ`, both `□ (φ → γ(φ, ψ)) ∈ Δ` and
`◇ (φ ∧ γ(φ, ψ)) ∈ Δ`. -/
structure IsAdequate (Δ : Set (Formula α)) : Prop where
  /-- Closure under subformulas. -/
  sub_closed : ∀ ⦃φ : Formula α⦄, φ ∈ Δ → φ.subformulas ⊆ Δ
  /-- Closure under single negations (`φ ≠ ¬ ψ → ¬ φ ∈ Δ`). -/
  neg_closed : ∀ ⦃φ : Formula α⦄, φ ∈ Δ → φ.IsNotNeg → φ.neg ∈ Δ
  /-- Reachability box closure. -/
  reach_box : ∀ ⦃φ ψ : Formula α⦄, φ.reach ψ ∈ Δ → (φ.imp (φ.reach ψ)).box ∈ Δ
  /-- Reachability diamond closure. -/
  reach_diam : ∀ ⦃φ ψ : Formula α⦄, φ.reach ψ ∈ Δ → (φ.and (φ.reach ψ)).diamond ∈ Δ

/-- The smallest adequate set containing `Γ`, constructed as in `main.tex:680-684`. -/
def smallestAdequate (Γ : Set (Formula α)) : Set (Formula α) :=
  let Γ₀ := ⋃ φ ∈ Γ, φ.subformulas
  let Γ₁ := Γ₀ ∪
    {θ | ∃ (φ ψ : Formula α), φ.reach ψ ∈ Γ₀ ∧
      (θ = (φ.imp (φ.reach ψ)).box ∨ θ = (φ.and (φ.reach ψ)).diamond)}
  let S₁ := ⋃ φ ∈ Γ₁, φ.subformulas
  S₁ ∪ {θ | ∃ φ ∈ S₁, φ.IsNotNeg ∧ θ = φ.neg}

theorem subset_smallestAdequate (Γ : Set (Formula α)) : Γ ⊆ smallestAdequate Γ := by
  intro φ hφ
  unfold smallestAdequate
  left
  exact mem_iUnion₂.2 ⟨φ, Or.inl (mem_iUnion₂.2 ⟨φ, hφ, φ.self_mem_subformulas⟩),
    φ.self_mem_subformulas⟩

private lemma reach_mem_subformulas_box_imp {φ ψ χ₁ χ₂ : Formula α}
    (h : χ₁.reach χ₂ ∈ (φ.imp (φ.reach ψ)).box.subformulas) :
    χ₁.reach χ₂ ∈ (φ.reach ψ).subformulas := by
  rw [Formula.subformulas_box, Formula.subformulas_imp] at h
  simp only [Set.mem_insert_iff, Set.mem_union] at h
  rcases h with h | h | h | h | h | h
  · cases h
  · cases h
  · cases h
  · rw [Formula.subformulas_reach]
    exact Set.mem_insert_of_mem _ (Or.inl h)
  · cases h
  · exact h

private lemma reach_mem_subformulas_diam_and {φ ψ χ₁ χ₂ : Formula α}
    (h : χ₁.reach χ₂ ∈ (φ.and (φ.reach ψ)).diamond.subformulas) :
    χ₁.reach χ₂ ∈ (φ.reach ψ).subformulas := by
  rw [Formula.subformulas_diamond, Formula.subformulas_and] at h
  simp only [Set.mem_insert_iff, Set.mem_union] at h
  rcases h with h | h | h | h | h | h
  · cases h
  · cases h
  · cases h
  · cases h
  · rw [Formula.subformulas_reach]
    exact Set.mem_insert_of_mem _ (Or.inl h)
  · exact h

/-- `smallestAdequate Γ` is indeed adequate (`main.tex:683`). -/
theorem isAdequate_smallestAdequate (Γ : Set (Formula α)) : IsAdequate (smallestAdequate Γ) := by
  let Γ₀ := ⋃ φ ∈ Γ, φ.subformulas
  let Γ₁ := Γ₀ ∪
    {θ | ∃ (φ ψ : Formula α), φ.reach ψ ∈ Γ₀ ∧
      (θ = (φ.imp (φ.reach ψ)).box ∨ θ = (φ.and (φ.reach ψ)).diamond)}
  let S₁ := ⋃ φ ∈ Γ₁, φ.subformulas
  have hS₁_sub : ∀ {φ : Formula α}, φ ∈ S₁ → φ.subformulas ⊆ S₁ := by
    intro φ hφ ψ hψ
    obtain ⟨θ, hθ₁, hφθ⟩ := mem_iUnion₂.1 hφ
    exact mem_iUnion₂.2 ⟨θ, hθ₁, Formula.subformulas_subset_of_mem hφθ hψ⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro φ hφ ψ hψ
    rcases hφ with hφS₁ | ⟨χ, hχS₁, hχnn, rfl⟩
    · exact Or.inl (hS₁_sub hφS₁ hψ)
    · rw [Formula.subformulas_neg] at hψ
      rcases hψ with rfl | hψχ
      · exact Or.inr ⟨χ, hχS₁, hχnn, rfl⟩
      · exact Or.inl (hS₁_sub hχS₁ hψχ)
  · intro φ hφ hnotneg
    rcases hφ with hφS₁ | ⟨χ, _, _, rfl⟩
    · exact Or.inr ⟨φ, hφS₁, hnotneg, rfl⟩
    · exact absurd hnotneg (Formula.isNotNeg_neg χ)
  · intro φ ψ hmem
    have hS₁ : φ.reach ψ ∈ S₁ := by
      rcases hmem with h | ⟨_, _, _, heq⟩
      · exact h
      · cases heq
    have hΓ₀ : φ.reach ψ ∈ Γ₀ := by
      obtain ⟨θ, hθ₁, hsub⟩ := mem_iUnion₂.1 hS₁
      rcases hθ₁ with hθ₀ | ⟨a, b, hab₀, rfl | rfl⟩
      · obtain ⟨γ, hγΓ, hθγ⟩ := mem_iUnion₂.1 hθ₀
        exact mem_iUnion₂.2 ⟨γ, hγΓ, Formula.subformulas_subset_of_mem hθγ hsub⟩
      · have hr := reach_mem_subformulas_box_imp hsub
        obtain ⟨γ, hγΓ, habγ⟩ := mem_iUnion₂.1 hab₀
        exact mem_iUnion₂.2 ⟨γ, hγΓ, Formula.subformulas_subset_of_mem habγ hr⟩
      · have hr := reach_mem_subformulas_diam_and hsub
        obtain ⟨γ, hγΓ, habγ⟩ := mem_iUnion₂.1 hab₀
        exact mem_iUnion₂.2 ⟨γ, hγΓ, Formula.subformulas_subset_of_mem habγ hr⟩
    exact Or.inl (mem_iUnion₂.2 ⟨(φ.imp (φ.reach ψ)).box,
      Or.inr ⟨φ, ψ, hΓ₀, Or.inl rfl⟩, Formula.self_mem_subformulas _⟩)
  · intro φ ψ hmem
    have hS₁ : φ.reach ψ ∈ S₁ := by
      rcases hmem with h | ⟨_, _, _, heq⟩
      · exact h
      · cases heq
    have hΓ₀ : φ.reach ψ ∈ Γ₀ := by
      obtain ⟨θ, hθ₁, hsub⟩ := mem_iUnion₂.1 hS₁
      rcases hθ₁ with hθ₀ | ⟨a, b, hab₀, rfl | rfl⟩
      · obtain ⟨γ, hγΓ, hθγ⟩ := mem_iUnion₂.1 hθ₀
        exact mem_iUnion₂.2 ⟨γ, hγΓ, Formula.subformulas_subset_of_mem hθγ hsub⟩
      · have hr := reach_mem_subformulas_box_imp hsub
        obtain ⟨γ, hγΓ, habγ⟩ := mem_iUnion₂.1 hab₀
        exact mem_iUnion₂.2 ⟨γ, hγΓ, Formula.subformulas_subset_of_mem habγ hr⟩
      · have hr := reach_mem_subformulas_diam_and hsub
        obtain ⟨γ, hγΓ, habγ⟩ := mem_iUnion₂.1 hab₀
        exact mem_iUnion₂.2 ⟨γ, hγΓ, Formula.subformulas_subset_of_mem habγ hr⟩
    exact Or.inl (mem_iUnion₂.2 ⟨(φ.and (φ.reach ψ)).diamond,
      Or.inr ⟨φ, ψ, hΓ₀, Or.inr rfl⟩, Formula.self_mem_subformulas _⟩)

/-- `smallestAdequate Γ` is the *smallest* adequate set containing `Γ`. -/
theorem smallestAdequate_minimal {Γ Δ : Set (Formula α)}
    (hΔ : IsAdequate Δ) (hΓΔ : Γ ⊆ Δ) :
    smallestAdequate Γ ⊆ Δ := by
  have hΓ₀ : (⋃ φ ∈ Γ, φ.subformulas) ⊆ Δ := by
    intro ψ hψ
    obtain ⟨φ, hφΓ, hψφ⟩ := mem_iUnion₂.1 hψ
    exact hΔ.sub_closed (hΓΔ hφΓ) hψφ
  have hΓ₁ : (⋃ φ ∈ Γ, φ.subformulas) ∪
      {θ | ∃ (φ ψ : Formula α), φ.reach ψ ∈ (⋃ χ ∈ Γ, χ.subformulas) ∧
        (θ = (φ.imp (φ.reach ψ)).box ∨ θ = (φ.and (φ.reach ψ)).diamond)} ⊆ Δ := by
    rintro θ (h | ⟨φ, ψ, hreach, rfl | rfl⟩)
    · exact hΓ₀ h
    · exact hΔ.reach_box (hΓ₀ hreach)
    · exact hΔ.reach_diam (hΓ₀ hreach)
  have hS₁ : (⋃ φ ∈ (⋃ χ ∈ Γ, χ.subformulas) ∪
      {θ | ∃ (φ ψ : Formula α), φ.reach ψ ∈ (⋃ χ ∈ Γ, χ.subformulas) ∧
        (θ = (φ.imp (φ.reach ψ)).box ∨ θ = (φ.and (φ.reach ψ)).diamond)},
      φ.subformulas) ⊆ Δ := by
    intro ψ hψ
    obtain ⟨φ, hφ₁, hψφ⟩ := mem_iUnion₂.1 hψ
    exact hΔ.sub_closed (hΓ₁ hφ₁) hψφ
  rintro θ (h | ⟨φ, hφS₁, hnotneg, rfl⟩)
  · exact hS₁ h
  · exact hΔ.neg_closed (hS₁ hφS₁) hnotneg

/-- **Lemma `l:adequate-finite`** (`main.tex:676-684`): if `Γ` is finite, then `smallestAdequate Γ`
is finite. -/
theorem smallestAdequate_finite {Γ : Set (Formula α)} (hΓ : Γ.Finite) :
    (smallestAdequate Γ).Finite := by
  let Γ₀ := ⋃ φ ∈ Γ, φ.subformulas
  have hΓ₀ : Γ₀.Finite := hΓ.biUnion fun φ _ => φ.subformulas_finite
  let f₁ : Formula α → Formula α := fun θ =>
    match θ with
    | .reach φ ψ => (φ.imp (φ.reach ψ)).box
    | _ => θ
  let f₂ : Formula α → Formula α := fun θ =>
    match θ with
    | .reach φ ψ => (φ.and (φ.reach ψ)).diamond
    | _ => θ
  have hΓ₁ : (Γ₀ ∪ {θ | ∃ (φ ψ : Formula α), φ.reach ψ ∈ Γ₀ ∧
      (θ = (φ.imp (φ.reach ψ)).box ∨ θ = (φ.and (φ.reach ψ)).diamond)}).Finite := by
    refine hΓ₀.union (((hΓ₀.image f₁).union (hΓ₀.image f₂)).subset ?_)
    rintro θ ⟨φ, ψ, hmem, rfl | rfl⟩
    · exact Or.inl ⟨φ.reach ψ, hmem, rfl⟩
    · exact Or.inr ⟨φ.reach ψ, hmem, rfl⟩
  have hS₁ : (⋃ φ ∈ Γ₀ ∪ {θ | ∃ (φ ψ : Formula α), φ.reach ψ ∈ Γ₀ ∧
      (θ = (φ.imp (φ.reach ψ)).box ∨ θ = (φ.and (φ.reach ψ)).diamond)},
      φ.subformulas).Finite :=
    hΓ₁.biUnion fun φ _ => φ.subformulas_finite
  refine hS₁.union ((hS₁.image Formula.neg).subset ?_)
  rintro θ ⟨φ, hφ, _, rfl⟩
  exact ⟨φ, hφ, rfl⟩

end Adequate

/-! ### Filtration `ℳ_Δ`, Characteristic Formulas, and `ALR` Completeness (`main.tex:686-809`) -/

section Filtration

variable {α : Type*}

/-- Filtration equivalence `T ∼_Δ S` iff `T ∩ Δ = S ∩ Δ` (`main.tex:688`). -/
def filtrationSetoid (Λ : Logic) (Δ : Set (Formula α)) : Setoid (Theory Λ α) where
  r T S := T.carrier ∩ Δ = S.carrier ∩ Δ
  iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩

/-- Worlds `W_Δ = W_c / ∼_Δ` of the filtrated model `ℳ_Δ` (`main.tex:692`). -/
@[ext]
structure FiltratedWorld (Λ : Logic) (Δ : Set (Formula α)) where ofQuot ::
  /-- Underlying equivalence class modulo `T ∩ Δ = S ∩ Δ`. -/
  toQuot : Quotient (filtrationSetoid Λ Δ)

namespace FiltratedWorld

variable {Λ : Logic} {Δ : Set (Formula α)}

/-- Equivalence class `T_Δ ∈ W_Δ` of a `Λ`-theory `T ∈ W_c`. -/
def mk (T : Theory Λ α) : FiltratedWorld Λ Δ :=
  ⟨Quotient.mk (filtrationSetoid Λ Δ) T⟩

theorem mk_surjective : Function.Surjective (@mk α Λ Δ) := by
  rintro ⟨q⟩
  obtain ⟨T, rfl⟩ := Quotient.mk_surjective q
  exact ⟨T, rfl⟩

theorem mk_eq_iff {T S : Theory Λ α} :
    (mk T : FiltratedWorld Λ Δ) = mk S ↔ T.carrier ∩ Δ = S.carrier ∩ Δ := by
  rw [FiltratedWorld.ext_iff]
  exact Quotient.eq (r := filtrationSetoid Λ Δ)

/-- If `T_Δ = S_Δ` and `φ ∈ Δ`, then `φ ∈ T ↔ φ ∈ S`. -/
theorem mem_iff_of_mk_eq {T S : Theory Λ α} (h : (mk T : FiltratedWorld Λ Δ) = mk S)
    {φ : Formula α} (hφ : φ ∈ Δ) : φ ∈ T.carrier ↔ φ ∈ S.carrier := by
  have heq : T.carrier ∩ Δ = S.carrier ∩ Δ := mk_eq_iff.1 h
  constructor
  · intro hT; exact ((Set.ext_iff.1 heq φ).1 ⟨hT, hφ⟩).1
  · intro hS; exact ((Set.ext_iff.1 heq φ).2 ⟨hS, hφ⟩).1

/-- Filtration preorder `T_Δ ≼_Δ S_Δ` (`main.tex:694`):
`∀ φ, □ φ ∈ T ∩ Δ → □ φ ∈ S`. -/
instance : Preorder (FiltratedWorld Λ Δ) where
  le w₁ w₂ := Quotient.lift₂
    (fun T S : Theory Λ α => ∀ φ : Formula α, φ.box ∈ T.carrier ∩ Δ → φ.box ∈ S.carrier)
    (fun T₁ S₁ T₂ S₂ hT hS => propext <| by
      change T₁.carrier ∩ Δ = T₂.carrier ∩ Δ at hT
      change S₁.carrier ∩ Δ = S₂.carrier ∩ Δ at hS
      constructor
      · intro h φ ⟨hφT₂, hφΔ⟩
        have hφT₁ : φ.box ∈ T₁.carrier := ((Set.ext_iff.1 hT φ.box).2 ⟨hφT₂, hφΔ⟩).1
        have hφS₁ : φ.box ∈ S₁.carrier := h φ ⟨hφT₁, hφΔ⟩
        exact ((Set.ext_iff.1 hS φ.box).1 ⟨hφS₁, hφΔ⟩).1
      · intro h φ ⟨hφT₁, hφΔ⟩
        have hφT₂ : φ.box ∈ T₂.carrier := ((Set.ext_iff.1 hT φ.box).1 ⟨hφT₁, hφΔ⟩).1
        have hφS₂ : φ.box ∈ S₂.carrier := h φ ⟨hφT₂, hφΔ⟩
        exact ((Set.ext_iff.1 hS φ.box).2 ⟨hφS₂, hφΔ⟩).1)
    w₁.toQuot w₂.toQuot
  le_refl w := Quotient.inductionOn w.toQuot fun _ _ h => h.1
  le_trans w₁ w₂ w₃ := Quotient.inductionOn₃ w₁.toQuot w₂.toQuot w₃.toQuot
    fun _ _ _ h12 h23 φ ⟨hφ1, hφΔ⟩ => h23 φ ⟨h12 φ ⟨hφ1, hφΔ⟩, hφΔ⟩

theorem mk_le_iff {T S : Theory Λ α} :
    (mk T : FiltratedWorld Λ Δ) ≤ mk S ↔
      ∀ φ : Formula α, φ.box ∈ T.carrier ∩ Δ → φ.box ∈ S.carrier := by rfl

/-- Canonical projection `T ↦ T_Δ` is monotone (`main.tex:700`). -/
theorem mk_mono {T S : Theory Λ α} (h : T ≤ S) :
    (mk T : FiltratedWorld Λ Δ) ≤ mk S :=
  mk_le_iff.2 fun φ hφ => h φ hφ.1

/-- `W_Δ` is finite whenever `Δ` is finite (`main.tex:808`). -/
theorem finite (hΔ : Δ.Finite) : Finite (FiltratedWorld Λ Δ) := by
  have : Finite Δ := hΔ.to_subtype
  let f : FiltratedWorld Λ Δ → (Δ → Prop) := fun w =>
    Quotient.lift (fun T (x : Δ) => x.1 ∈ T.carrier) (fun T₁ T₂ h => by
      change T₁.carrier ∩ Δ = T₂.carrier ∩ Δ at h
      funext x
      exact propext ⟨fun h1 => ((Set.ext_iff.1 h x.1).1 ⟨h1, x.2⟩).1,
        fun h2 => ((Set.ext_iff.1 h x.1).2 ⟨h2, x.2⟩).1⟩) w.toQuot
  have hf : Function.Injective f := by
    rintro ⟨q₁⟩ ⟨q₂⟩ h
    refine Quotient.inductionOn₂ q₁ q₂ (fun T₁ T₂ h => ?_) h
    apply FiltratedWorld.ext
    rw [Quotient.eq (r := filtrationSetoid Λ Δ)]
    change T₁.carrier ∩ Δ = T₂.carrier ∩ Δ
    ext φ
    constructor
    · rintro ⟨h1, hφΔ⟩
      have hEq : (φ ∈ T₁.carrier) = (φ ∈ T₂.carrier) := congrFun h ⟨φ, hφΔ⟩
      exact ⟨Eq.mp hEq h1, hφΔ⟩
    · rintro ⟨h2, hφΔ⟩
      have hEq : (φ ∈ T₁.carrier) = (φ ∈ T₂.carrier) := congrFun h ⟨φ, hφΔ⟩
      exact ⟨Eq.mpr hEq h2, hφΔ⟩
  exact Finite.of_injective f hf

end FiltratedWorld

/-- The filtrated Alexandroff model `ℳ_Δ = (W_Δ, ≼_Δ, ⟦·⟧_Δ)` (`main.tex:689-698`). -/
def filtratedModel (Λ : Logic) (Δ : Set (Formula α)) :
    AlexandroffModel (FiltratedWorld Λ Δ) α where
  val p := {w | ∃ T : Theory Λ α, FiltratedWorld.mk T = w ∧ .atom p ∈ T.carrier ∩ Δ}

theorem mem_filtratedModel_val_iff {Λ : Logic} {Δ : Set (Formula α)}
    (T : Theory Λ α) (p : α) :
    FiltratedWorld.mk T ∈ (filtratedModel Λ Δ).val p ↔ .atom p ∈ T.carrier ∩ Δ := by
  constructor
  · rintro ⟨S, hST, hSp, hpΔ⟩
    exact ⟨(FiltratedWorld.mem_iff_of_mk_eq hST hpΔ).1 hSp, hpΔ⟩
  · intro h
    exact ⟨T, rfl, h⟩

/-- Syntactic reachability relation `R^φ_Δ` on `ℳ_Δ` (`main.tex:702-708`). -/
def filtratedReachRel (Λ : Logic) (Δ : Set (Formula α)) (φ : Formula α) :
    FiltratedWorld Λ Δ → FiltratedWorld Λ Δ → Prop :=
  PreorderReachRel {w : FiltratedWorld Λ Δ |
    ∃ U : Theory Λ α, FiltratedWorld.mk U = w ∧ φ ∈ U.carrier}

/-- **Lemma `sound`** (`main.tex:712-728`): if `Δ` is adequate, `γ(φ, ψ) ∈ Δ`,
`T_Δ R^φ_Δ S_Δ`, and `ψ ∈ S ∨ (φ ∧ γ(φ, ψ)) ∈ S`, then `γ(φ, ψ) ∈ T`. -/
theorem filtrated_sound {Λ : Logic} {Δ : Set (Formula α)} (hΔ : IsAdequate Δ)
    {φ ψ : Formula α} (hγ : φ.reach ψ ∈ Δ)
    {T S : Theory Λ α} (hrel : filtratedReachRel Λ Δ φ (.mk T) (.mk S))
    (hS : ψ ∈ S.carrier ∨ φ.and (φ.reach ψ) ∈ S.carrier) :
    φ.reach ψ ∈ T.carrier := by
  suffices ∀ {w₁ w₂ : FiltratedWorld Λ Δ}, filtratedReachRel Λ Δ φ w₁ w₂ →
      ∀ (T S : Theory Λ α), .mk T = w₁ → .mk S = w₂ →
        (ψ ∈ S.carrier ∨ φ.and (φ.reach ψ) ∈ S.carrier) → φ.reach ψ ∈ T.carrier from
    this hrel T S rfl rfl hS
  intro w₁ w₂ hrel
  induction hrel with
  | @base w₁ u w₂ hu h1u h2u =>
    intro T S hT hS hdisj
    rcases hu with ⟨U, rfl, hφU⟩
    subst hT; subst hS
    have horS : ψ.or (φ.and (φ.reach ψ)) ∈ S.carrier := (S.or_mem_iff _ _).2 hdisj
    have hboxS : (φ.imp (φ.reach ψ)).box ∈ S.carrier :=
      S.mem_of_provable_imp (.ax1 φ ψ) horS
    have hboxΔ : (φ.imp (φ.reach ψ)).box ∈ Δ := hΔ.reach_box hγ
    have hboxU : (φ.imp (φ.reach ψ)).box ∈ U.carrier :=
      (FiltratedWorld.mk_le_iff.1 h2u) _ ⟨hboxS, hboxΔ⟩
    have himpU : φ.imp (φ.reach ψ) ∈ U.carrier := U.mem_of_provable_imp (.axT _) hboxU
    have hγU : φ.reach ψ ∈ U.carrier := U.mem_of_imp himpU hφU
    have handU : φ.and (φ.reach ψ) ∈ U.carrier := (U.and_mem_iff _ _).2 ⟨hφU, hγU⟩
    have hdiamΔ : (φ.and (φ.reach ψ)).diamond ∈ Δ := hΔ.reach_diam hγ
    have hboxNegΔ : (φ.and (φ.reach ψ)).neg.box ∈ Δ :=
      hΔ.sub_closed hdiamΔ (Formula.box_neg_mem_subformulas_diamond _)
    have hdiamT : (φ.and (φ.reach ψ)).diamond ∈ T.carrier := by
      rw [T.diamond_mem_iff_not_box_neg]
      intro hboxT
      have hboxU' : (φ.and (φ.reach ψ)).neg.box ∈ U.carrier :=
        (FiltratedWorld.mk_le_iff.1 h1u) _ ⟨hboxT, hboxNegΔ⟩
      have hnegU : (φ.and (φ.reach ψ)).neg ∈ U.carrier := U.mem_of_provable_imp (.axT _) hboxU'
      exact (U.neg_mem_iff _).1 hnegU handU
    exact T.mem_of_provable_imp (.ax2 φ ψ) hdiamT
  | @trans w₁ u w₂ hu _ _ ih₁ ih₂ =>
    intro T S hT hS hdisj
    rcases hu with ⟨U, rfl, hφU⟩
    have hγU : φ.reach ψ ∈ U.carrier := ih₂ U S rfl hS hdisj
    exact ih₁ T U hT rfl (Or.inr ((U.and_mem_iff _ _).2 ⟨hφU, hγU⟩))

/-- Characteristic formula `χ(T_Δ) = ⋀ (T ∩ Δ)` of a filtrated world (`main.tex:732-734`). -/
noncomputable def charWorld {Λ : Logic} {Δ : Set (Formula α)} (hΔ : Δ.Finite)
    (d : Formula α) (w : FiltratedWorld Λ Δ) : Formula α :=
  let T : Theory Λ α := Quotient.out w.toQuot
  Formula.conjList d ((hΔ.subset (t := T.carrier ∩ Δ) Set.inter_subset_right).toFinset.toList)

/-- `χ(T_Δ) ∈ S ↔ S_Δ = T_Δ` when `Δ` is adequate, finite, and nonempty (`φ ∈ Δ`). -/
theorem charWorld_mem_iff {Λ : Logic} {Δ : Set (Formula α)}
    (hΔ : IsAdequate Δ) (hΔ_fin : Δ.Finite) {φ : Formula α} (hφ : φ ∈ Δ)
    (w : FiltratedWorld Λ Δ) (S : Theory Λ α) :
    charWorld hΔ_fin φ.topOf w ∈ S.carrier ↔ FiltratedWorld.mk S = w := by
  let T : Theory Λ α := Quotient.out w.toQuot
  have hw : FiltratedWorld.mk T = w := FiltratedWorld.ext (Quotient.out_eq w.toQuot)
  let l : List (Formula α) :=
    (hΔ_fin.subset (t := T.carrier ∩ Δ) Set.inter_subset_right).toFinset.toList
  have hl_mem : ∀ θ, θ ∈ l ↔ θ ∈ T.carrier ∩ Δ := fun θ => by
    simp [l, Set.Finite.mem_toFinset]
  have hne : l ≠ [] := by
    intro hnil
    cases hφ_eq : φ with
    | neg ψ =>
      have hψΔ : ψ ∈ Δ := hΔ.sub_closed hφ (by
        rw [hφ_eq, Formula.subformulas_neg]; exact Set.mem_insert_of_mem _ ψ.self_mem_subformulas)
      by_cases hψT : ψ ∈ T.carrier
      · have : ψ ∈ l := (hl_mem ψ).2 ⟨hψT, hψΔ⟩
        simp [hnil] at this
      · have : φ ∈ l := (hl_mem φ).2 ⟨by rw [hφ_eq, T.neg_mem_iff]; exact hψT, hφ⟩
        simp [hnil] at this
    | atom p | and _ _ | box _ | reach _ _ =>
      have hnn : φ.IsNotNeg := by rw [hφ_eq]; simp
      by_cases hφT : φ ∈ T.carrier
      · have : φ ∈ l := (hl_mem φ).2 ⟨hφT, hφ⟩
        simp [hnil] at this
      · have : φ.neg ∈ l := (hl_mem φ.neg).2 ⟨(T.neg_mem_iff φ).2 hφT, hΔ.neg_closed hφ hnn⟩
        simp [hnil] at this
  change Formula.conjList φ.topOf l ∈ S.carrier ↔ FiltratedWorld.mk S = w
  rw [S.conjList_mem_iff φ.topOf hne, ← hw, FiltratedWorld.mk_eq_iff]
  constructor
  · intro hall
    ext θ
    constructor
    · rintro ⟨hθS, hθΔ⟩
      refine ⟨?_, hθΔ⟩
      by_contra hθT
      cases hθ_eq : θ with
      | neg ψ =>
        have hψΔ : ψ ∈ Δ := hΔ.sub_closed hθΔ (by
          rw [hθ_eq, Formula.subformulas_neg]; exact Set.mem_insert_of_mem _ ψ.self_mem_subformulas)
        have hψT : ψ ∈ T.carrier := by
          by_contra hψnot
          exact hθT (by rw [hθ_eq, T.neg_mem_iff]; exact hψnot)
        have hψS : ψ ∈ S.carrier := hall ψ ((hl_mem ψ).2 ⟨hψT, hψΔ⟩)
        rw [hθ_eq, S.neg_mem_iff] at hθS
        exact hθS hψS
      | atom p | and _ _ | box _ | reach _ _ =>
        have hnn : θ.IsNotNeg := by rw [hθ_eq]; simp
        have hnegT : θ.neg ∈ T.carrier := (T.neg_mem_iff θ).2 hθT
        have hnegS : θ.neg ∈ S.carrier :=
          hall θ.neg ((hl_mem θ.neg).2 ⟨hnegT, hΔ.neg_closed hθΔ hnn⟩)
        exact (S.neg_mem_iff θ).1 hnegS hθS
    · rintro ⟨hθT, hθΔ⟩
      exact ⟨hall θ ((hl_mem θ).2 ⟨hθT, hθΔ⟩), hθΔ⟩
  · intro heq θ hθl
    have ⟨hθT, hθΔ⟩ := (hl_mem θ).1 hθl
    exact ((Set.ext_iff.1 heq θ).2 ⟨hθT, hθΔ⟩).1

/-- Disjunction `χ = ⋁ {χ(s) | s ∈ R^φ_Δ(U_Δ)}` of characteristic formulas of worlds `φ`-reachable
from `U_Δ` (`main.tex:739`). -/
noncomputable def charReach {Λ : Logic} {Δ : Set (Formula α)} (hΔ_fin : Δ.Finite)
    (φ : Formula α) (u : FiltratedWorld Λ Δ) : Formula α :=
  have : Finite (FiltratedWorld Λ Δ) := FiltratedWorld.finite hΔ_fin
  let Rset : Set (FiltratedWorld Λ Δ) := {s | filtratedReachRel Λ Δ φ u s}
  let l : List (Formula α) := (Set.toFinite Rset).toFinset.toList.map (charWorld hΔ_fin φ.topOf)
  Formula.disjList φ.botOf l

/-- Key property (`main.tex:752`): `χ ∈ S ↔ U_Δ R^φ_Δ S_Δ`. -/
theorem charReach_mem_iff {Λ : Logic} {Δ : Set (Formula α)}
    (hΔ : IsAdequate Δ) (hΔ_fin : Δ.Finite) {φ : Formula α} (hφ : φ ∈ Δ)
    (u : FiltratedWorld Λ Δ) (S : Theory Λ α) :
    charReach hΔ_fin φ u ∈ S.carrier ↔ filtratedReachRel Λ Δ φ u (.mk S) := by
  have : Finite (FiltratedWorld Λ Δ) := FiltratedWorld.finite hΔ_fin
  let Rset : Set (FiltratedWorld Λ Δ) := {s | filtratedReachRel Λ Δ φ u s}
  let worlds : List (FiltratedWorld Λ Δ) := (Set.toFinite Rset).toFinset.toList
  have hw_mem : ∀ s, s ∈ worlds ↔ filtratedReachRel Λ Δ φ u s := fun s => by
    simp [worlds, Rset, Set.Finite.mem_toFinset]
  let l : List (Formula α) := worlds.map (charWorld hΔ_fin φ.topOf)
  change Formula.disjList φ.botOf l ∈ S.carrier ↔ filtratedReachRel Λ Δ φ u (.mk S)
  by_cases hnil : l = []
  · rw [hnil, Formula.disjList_nil]
    constructor
    · intro hbot
      have ⟨h1, h2⟩ := (S.and_mem_iff φ φ.neg).1 hbot
      exact absurd h1 ((S.neg_mem_iff φ).1 h2)
    · intro hrel
      have hmem : FiltratedWorld.mk S ∈ worlds := (hw_mem _).2 hrel
      have : charWorld hΔ_fin φ.topOf (.mk S) ∈ l := List.mem_map_of_mem hmem
      simp [hnil] at this
  · rw [S.disjList_mem_iff φ.botOf hnil]
    constructor
    · rintro ⟨ψ, hψl, hψS⟩
      obtain ⟨s, hsw, rfl⟩ := List.mem_map.1 hψl
      have hsEq : FiltratedWorld.mk S = s := (charWorld_mem_iff hΔ hΔ_fin hφ s S).1 hψS
      rw [hsEq]
      exact (hw_mem s).1 hsw
    · intro hrel
      refine ⟨charWorld hΔ_fin φ.topOf (.mk S),
        List.mem_map_of_mem ((hw_mem _).2 hrel),
        (charWorld_mem_iff hΔ hΔ_fin hφ (.mk S) S).2 rfl⟩

/-- **Characteristic Formula Lemma** (`main.tex:738-767`): for `Δ` adequate and finite,
`U_Δ ∈ W_Δ`, `φ ∈ Δ`, and `χ = charReach hΔ_fin φ U_Δ`, both
(1) `Λ ⊢ ◇ (φ ∧ χ) → χ` and (2) `Λ ⊢ φ ∧ χ → □ (φ → χ)`. -/
theorem charReach_provable {Λ : Logic} {Δ : Set (Formula α)}
    (hΔ : IsAdequate Δ) (hΔ_fin : Δ.Finite) {φ : Formula α} (hφ : φ ∈ Δ)
    (u : FiltratedWorld Λ Δ) :
    Provable Λ ((φ.and (charReach hΔ_fin φ u)).diamond.imp (charReach hΔ_fin φ u)) ∧
    Provable Λ ((φ.and (charReach hΔ_fin φ u)).imp (φ.imp (charReach hΔ_fin φ u)).box) := by
  set χ := charReach hΔ_fin φ u
  constructor
  · rw [Theory.provable_iff_forall_mem]
    intro T
    rw [T.imp_mem_iff]
    intro hdiam
    obtain ⟨S, hTS, handS⟩ := (T.diamond_mem_iff _).1 hdiam
    obtain ⟨hφS, hχS⟩ := (S.and_mem_iff _ _).1 handS
    have huS : filtratedReachRel Λ Δ φ u (.mk S) := (charReach_mem_iff hΔ hΔ_fin hφ u S).1 hχS
    have hTS_rel : filtratedReachRel Λ Δ φ (.mk T) (.mk S) :=
      .base ⟨S, rfl, hφS⟩ (FiltratedWorld.mk_mono hTS) le_rfl
    have huT : filtratedReachRel Λ Δ φ u (.mk T) :=
      .trans ⟨S, rfl, hφS⟩ huS hTS_rel.symm
    exact (charReach_mem_iff hΔ hΔ_fin hφ u T).2 huT
  · rw [Theory.provable_iff_forall_mem]
    intro T
    rw [T.imp_mem_iff, T.and_mem_iff]
    rintro ⟨hφT, hχT⟩
    by_contra hnotbox
    have hdiam : (φ.and χ.neg).diamond ∈ T.carrier := by
      have ht : Provable Λ ((φ.imp χ).box.neg.imp (φ.and χ.neg).diamond) :=
        Provable.contrapose (Provable.box_mono (.taut_of_eval fun v hn ha => by
          simp only [Formula.bool_eval_imp hn ha, hn, ha]; cases v φ <;> cases v χ <;> rfl))
      exact T.mem_of_provable_imp ht ((T.neg_mem_iff _).2 hnotbox)
    obtain ⟨S, hTS, handS⟩ := (T.diamond_mem_iff _).1 hdiam
    obtain ⟨hφS, hnegχS⟩ := (S.and_mem_iff _ _).1 handS
    have huT : filtratedReachRel Λ Δ φ u (.mk T) := (charReach_mem_iff hΔ hΔ_fin hφ u T).1 hχT
    have hTS_rel : filtratedReachRel Λ Δ φ (.mk T) (.mk S) :=
      .base ⟨S, rfl, hφS⟩ (FiltratedWorld.mk_mono hTS) le_rfl
    have huS : filtratedReachRel Λ Δ φ u (.mk S) :=
      .trans ⟨T, rfl, hφT⟩ huT hTS_rel
    exact (S.neg_mem_iff χ).1 hnegχS ((charReach_mem_iff hΔ hΔ_fin hφ u S).2 huS)

/-- **Lemma `l:compl`** (`main.tex:771-792`): if `Δ` is adequate and finite and `γ(φ, ψ) ∈ T ∩ Δ`,
then there exists `S ∈ W_c` such that `T_Δ R^φ_Δ S_Δ` and `ψ ∈ S`. -/
theorem filtrated_compl {Λ : Logic} {Δ : Set (Formula α)}
    (hΔ : IsAdequate Δ) (hΔ_fin : Δ.Finite)
    {φ ψ : Formula α} {T : Theory Λ α} (hmem : φ.reach ψ ∈ T.carrier ∩ Δ) :
    ∃ S : Theory Λ α, filtratedReachRel Λ Δ φ (.mk T) (.mk S) ∧ ψ ∈ S.carrier := by
  by_contra hnone
  push Not at hnone
  have hφΔ : φ ∈ Δ := hΔ.sub_closed hmem.2 (by
    rw [Formula.subformulas_reach]; exact Set.mem_insert_of_mem _ (Or.inl φ.self_mem_subformulas))
  set χ := charReach hΔ_fin φ (.mk T)
  obtain ⟨h1, h2⟩ := charReach_provable hΔ hΔ_fin hφΔ (.mk T)
  have hr2_prem1 : Provable Λ (χ.neg.imp (φ.imp χ.neg).box) := by
    have hcontra : Provable Λ (χ.neg.imp (φ.and χ).diamond.neg) := Provable.contrapose h1
    have hbox_eq : Provable Λ ((φ.and χ).diamond.neg.imp (φ.imp χ.neg).box) := by
      have ht1 : Provable Λ ((φ.and χ).neg.imp (φ.imp χ.neg)) := .taut_of_eval fun v hn ha => by
        simp only [Formula.bool_eval_imp hn ha, hn, ha]; cases v φ <;> cases v χ <;> rfl
      have hbm : Provable Λ ((φ.and χ).neg.box.imp (φ.imp χ.neg).box) := Provable.box_mono ht1
      have hdneg : Provable Λ ((φ.and χ).diamond.neg.imp (φ.and χ).neg.box) :=
        .taut_of_eval fun v hn ha => by
          simp only [Formula.bool_eval_imp hn ha, hn, Formula.bool_eval_diamond hn]
          cases v (φ.and χ).neg.box <;> rfl
      exact Provable.imp_trans hdneg hbm
    exact Provable.imp_trans hcontra hbox_eq
  have hr2_prem2 : Provable Λ ((φ.and (φ.and χ.neg).diamond).imp χ.neg) := by
    have hcontra : Provable Λ ((φ.imp χ).box.neg.imp (φ.and χ).neg) := Provable.contrapose h2
    have hdiam_imp : Provable Λ ((φ.and χ.neg).diamond.imp (φ.imp χ).box.neg) :=
      Provable.contrapose (Provable.box_mono (.taut_of_eval fun v hn ha => by
        simp only [Formula.bool_eval_imp hn ha, hn, ha]; cases v φ <;> cases v χ <;> rfl))
    have hcomb := Provable.imp_trans hdiam_imp hcontra
    have ht : Provable Λ (((φ.and χ.neg).diamond.imp (φ.and χ).neg).imp
        ((φ.and (φ.and χ.neg).diamond).imp χ.neg)) := .taut_of_eval fun v hn ha => by
      simp only [Formula.bool_eval_imp hn ha, hn, ha]
      cases v φ <;> cases v χ <;> cases v (φ.and χ.neg).diamond <;> rfl
    exact .mp ht hcomb
  have hrule2 : Provable Λ ((φ.reach χ.neg).imp (φ.and χ.neg).diamond) :=
    .rule2 hr2_prem1 hr2_prem2
  have hψ_negχ : Provable Λ (ψ.imp χ.neg) := by
    rw [Theory.provable_iff_forall_mem]
    intro S
    rw [S.imp_mem_iff, S.neg_mem_iff]
    intro hψS hχS
    exact hnone S ((charReach_mem_iff hΔ hΔ_fin hφΔ (.mk T) S).1 hχS) hψS
  have hrule1 : Provable Λ ((φ.reach ψ).imp (φ.reach χ.neg)) :=
    .rule1 (Provable.imp_refl φ) hψ_negχ
  have hdiamT : (φ.and χ.neg).diamond ∈ T.carrier :=
    T.mem_of_provable_imp (Provable.imp_trans hrule1 hrule2) hmem.1
  obtain ⟨S, hTS, handS⟩ := (T.diamond_mem_iff _).1 hdiamT
  obtain ⟨hφS, hnegχS⟩ := (S.and_mem_iff _ _).1 handS
  have hrelTS : filtratedReachRel Λ Δ φ (.mk T) (.mk S) :=
    .base ⟨S, rfl, hφS⟩ (FiltratedWorld.mk_mono hTS) le_rfl
  exact (S.neg_mem_iff χ).1 hnegχS ((charReach_mem_iff hΔ hΔ_fin hφΔ (.mk T) S).2 hrelTS)

/-- **Lemma `lem:quotient`** (`main.tex:796-801`): for any finite adequate set `Δ` and `φ ∈ Δ`,
membership in a `Λ`-theory `T ∈ W_c` coincides with satisfaction at `T_Δ` in `ℳ_Δ`. -/
theorem filtratedModel_sat_iff {Λ : Logic} {Δ : Set (Formula α)}
    (hΔ : IsAdequate Δ) (hΔ_fin : Δ.Finite) :
    ∀ {φ : Formula α}, φ ∈ Δ → ∀ T : Theory Λ α,
      φ ∈ T.carrier ↔ (filtratedModel Λ Δ).Sat (.mk T) φ := by
  intro φ
  induction φ with
  | atom p =>
    intro hpΔ T
    rw [AlexandroffModel.sat_atom, mem_filtratedModel_val_iff]
    exact ⟨fun h => ⟨h, hpΔ⟩, fun h => h.1⟩
  | neg φ ih =>
    intro hnegΔ T
    have hφΔ : φ ∈ Δ := hΔ.sub_closed hnegΔ (by
      rw [Formula.subformulas_neg]; exact Set.mem_insert_of_mem _ φ.self_mem_subformulas)
    rw [T.neg_mem_iff, AlexandroffModel.sat_neg]
    exact not_congr (ih hφΔ T)
  | and φ ψ ih₁ ih₂ =>
    intro handΔ T
    have hφΔ : φ ∈ Δ := hΔ.sub_closed handΔ (by
      rw [Formula.subformulas_and]; exact Set.mem_insert_of_mem _ (Or.inl φ.self_mem_subformulas))
    have hψΔ : ψ ∈ Δ := hΔ.sub_closed handΔ (by
      rw [Formula.subformulas_and]; exact Set.mem_insert_of_mem _ (Or.inr ψ.self_mem_subformulas))
    rw [T.and_mem_iff, AlexandroffModel.sat_and]
    exact and_congr (ih₁ hφΔ T) (ih₂ hψΔ T)
  | box φ ih =>
    intro hboxΔ T
    have hφΔ : φ ∈ Δ := hΔ.sub_closed hboxΔ (by
      rw [Formula.subformulas_box]; exact Set.mem_insert_of_mem _ φ.self_mem_subformulas)
    rw [AlexandroffModel.sat_box]
    constructor
    · intro hboxT w hTw
      obtain ⟨S, rfl⟩ := FiltratedWorld.mk_surjective w
      have hboxS : φ.box ∈ S.carrier := (FiltratedWorld.mk_le_iff.1 hTw) φ ⟨hboxT, hboxΔ⟩
      exact (ih hφΔ S).1 (S.mem_of_provable_imp (.axT φ) hboxS)
    · intro hall
      by_contra hnotbox
      have hdiamT : φ.neg.diamond ∈ T.carrier := by
        have ht : Provable Λ (φ.box.neg.imp φ.neg.diamond) :=
          Provable.contrapose (Provable.box_mono (.taut_of_eval fun v hn ha => by
            simp only [Formula.bool_eval_imp hn ha, hn]; cases v φ <;> rfl))
        exact T.mem_of_provable_imp ht ((T.neg_mem_iff _).2 hnotbox)
      obtain ⟨S, hTS, hnegφS⟩ := (T.diamond_mem_iff _).1 hdiamT
      have hφS : φ ∈ S.carrier := (ih hφΔ S).2 (hall (.mk S) (FiltratedWorld.mk_mono hTS))
      exact (S.neg_mem_iff φ).1 hnegφS hφS
  | reach φ ψ ih₁ ih₂ =>
    intro hγΔ T
    have hφΔ : φ ∈ Δ := hΔ.sub_closed hγΔ (by
      rw [Formula.subformulas_reach]; exact Set.mem_insert_of_mem _ (Or.inl φ.self_mem_subformulas))
    have hψΔ : ψ ∈ Δ := hΔ.sub_closed hγΔ (by
      rw [Formula.subformulas_reach]; exact Set.mem_insert_of_mem _ (Or.inr ψ.self_mem_subformulas))
    have hset_eq : (filtratedModel Λ Δ).eval φ =
        {w : FiltratedWorld Λ Δ | ∃ U : Theory Λ α, FiltratedWorld.mk U = w ∧ φ ∈ U.carrier} := by
      ext w
      obtain ⟨U, rfl⟩ := FiltratedWorld.mk_surjective w
      rw [AlexandroffModel.mem_eval, Set.mem_ofPred_eq, ← ih₁ hφΔ U]
      constructor
      · intro h; exact ⟨U, rfl, h⟩
      · rintro ⟨V, hVU, hφV⟩
        exact (FiltratedWorld.mem_iff_of_mk_eq hVU hφΔ).1 hφV
    rw [AlexandroffModel.sat_reach]
    constructor
    · intro hγT
      obtain ⟨S, hrel, hψS⟩ := filtrated_compl hΔ hΔ_fin ⟨hγT, hγΔ⟩
      refine ⟨.mk S, ?_, (ih₂ hψΔ S).1 hψS⟩
      rw [AlexandroffModel.reachRel_iff_preorderReachRel, hset_eq]
      exact hrel
    · rintro ⟨w, hrel, hwψ⟩
      obtain ⟨S, rfl⟩ := FiltratedWorld.mk_surjective w
      rw [AlexandroffModel.reachRel_iff_preorderReachRel, hset_eq] at hrel
      exact filtrated_sound hΔ hγΔ hrel (Or.inl ((ih₂ hψΔ S).2 hwψ))

private structure WorldCopy.{v} (k : ℕ) : Type v where
  idx : Fin k

/-- **Theorem (Alexandroff Completeness & FMP of `ALR`)** (`main.tex:803-809`):
for any formula `φ ∈ ℒ_γ`, `ALR ⊢ φ` iff `φ` is valid over all Alexandroff models iff `φ` is valid
over all finite Alexandroff models. -/
theorem alr_complete_tfae.{u, v} {α : Type u} (φ : Formula α) :
    List.TFAE [
      Provable .ALR φ,
      ∀ (W : Type v) [Preorder W] (M : AlexandroffModel W α), M.Valid φ,
      ∀ (W : Type v) [Preorder W] [Finite W] (M : AlexandroffModel W α), M.Valid φ
    ] := by
  tfae_have 1 → 2 := fun h W _ M => alr_sound h M
  tfae_have 2 → 3 := fun h W _ _ M => h W M
  tfae_have 3 → 1 := by
    intro hvalid
    by_contra hnot
    have hnn : ¬ Provable .ALR φ.neg.neg := fun h => by
      have ht : Provable .ALR (φ.neg.neg.imp φ) := .taut_of_eval fun v hn ha => by
        simp only [Formula.bool_eval_imp hn ha, hn]; cases v φ <;> rfl
      exact hnot (.mp ht h)
    obtain ⟨T, hnegT⟩ := Theory.exists_mem_of_not_provable_neg (Λ := .ALR) hnn
    let Δ : Set (Formula α) := smallestAdequate {φ.neg}
    have hΔ : IsAdequate Δ := isAdequate_smallestAdequate {φ.neg}
    have hΔ_fin : Δ.Finite := smallestAdequate_finite (Set.finite_singleton φ.neg)
    have hmem : φ.neg ∈ Δ := subset_smallestAdequate {φ.neg} rfl
    have hsat : (filtratedModel .ALR Δ).Sat (.mk T) φ.neg :=
      (filtratedModel_sat_iff hΔ hΔ_fin hmem T).1 hnegT
    have hfin : Finite (FiltratedWorld .ALR Δ) := FiltratedWorld.finite hΔ_fin
    obtain ⟨k, ⟨e₀⟩⟩ := Finite.exists_equiv_fin (FiltratedWorld .ALR Δ)
    let e : FiltratedWorld .ALR Δ ≃ WorldCopy.{v} k :=
      e₀.trans ⟨WorldCopy.mk, WorldCopy.idx, fun _ => rfl, fun _ => rfl⟩
    let _ : Preorder (WorldCopy.{v} k) := Preorder.lift e.symm
    let _ : Finite (WorldCopy.{v} k) :=
      Finite.of_equiv (Fin k) ⟨WorldCopy.mk, WorldCopy.idx, fun _ => rfl, fun _ => rfl⟩
    let eOrd : FiltratedWorld .ALR Δ ≃o WorldCopy.{v} k :=
      { toEquiv := e
        map_rel_iff' := fun {a b} => by change e.symm (e a) ≤ e.symm (e b) ↔ a ≤ b; simp }
    let M' : AlexandroffModel (WorldCopy.{v} k) α :=
      ⟨fun p => e '' (filtratedModel .ALR Δ).val p⟩
    have hval : ∀ p w, w ∈ (filtratedModel .ALR Δ).val p ↔ eOrd w ∈ M'.val p := fun p w => by
      simp [M', eOrd]
    have hvalid_M' : M'.Valid φ := hvalid (WorldCopy.{v} k) M'
    have hsat_pos' : M'.Sat (eOrd (.mk T)) φ := (M'.valid_iff φ).1 hvalid_M' (eOrd (.mk T))
    have hsat_pos : (filtratedModel .ALR Δ).Sat (.mk T) φ :=
      (AlexandroffModel.sat_of_orderIso (filtratedModel .ALR Δ) M' eOrd hval φ (.mk T)).2 hsat_pos'
    exact ((filtratedModel .ALR Δ).sat_neg (.mk T) φ).1 hsat hsat_pos
  tfae_finish

end Filtration

end Papers.arxiv_2406_16056
